module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Parsimonious Learning-Augmented Approximations for Dense Instances of
   $\mathcal{NP}$-hard Problems", arXiv:2402.02062, https://arxiv.org/abs/2402.02062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson
public import Papers.arxiv_2402_02062.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Section 3: `\textsc{LA-PTAS-Cut}` for Dense `Max-CUT` (`arXiv:2402.02062`)

This module formalizes Sections 3.1–3.4 (`\label{Max-cut_1}`–`\label{maxcut_proof}`,
`main.tex:188-352`) of `arXiv:2402.02062`: the quadratic formulation of `Max-CUT`, the
balanced-cut density lower bound, sampling-based coefficient estimation with predictions, the LP
relaxation `(LP)` and its randomized rounding, and Theorem `ptas_0` (`\textsc{LA-PTAS-Cut}`).
Section 3.5 (`\textsc{LAA-Cut}`, Theorem `MaxcutTime`) is formalized in
`Papers.arxiv_2402_02062.LaaCut`.

## Main definitions

* `Papers.arxiv_2402_02062.maxCutVal`, `Papers.arxiv_2402_02062.maxCutCutVal`,
  `Papers.arxiv_2402_02062.maxCutPoly`, `Papers.arxiv_2402_02062.maxCutOpt`:
  the quadratic objective, polynomial representation, and maximum cut value (`main.tex:194-206`).
* `Papers.arxiv_2402_02062.maxCutLPFeasible`, `Papers.arxiv_2402_02062.maxCutLPObj`:
  the LP relaxation `(LP)` (`main.tex:272-278`).
* `Papers.arxiv_2402_02062.laPtasCutPMF`: the full randomized algorithm `\textsc{LA-PTAS-Cut}`
  with `error`-guessing over `{0, ..., s}` (`main.tex:217-228`).

## Main results

* `Papers.arxiv_2402_02062.isSmooth_maxCutPoly`: `maxCutPoly G` is `2`-smooth of degree `2`
  (`main.tex:199`).
* `Papers.arxiv_2402_02062.maxCutOpt_ge_balanced`,
  `Papers.arxiv_2402_02062.maxCutOpt_ge_even`,
  `Papers.arxiv_2402_02062.maxCutOpt_complete_three_lt`: balanced-cut lower bounds
  (`|OPT| ≥ δ (n^2 - 1) / 4`, sharp for even `n`, with odd-`n` counterexample on `K_3` to the
  literal `|OPT| ≥ δ n^2 / 4` step in `main.tex:347`).
* `Papers.arxiv_2402_02062.laPtasCut_approx`, `Papers.arxiv_2402_02062.laPtasCut_runtime`:
  Theorem `ptas_0` (`main.tex:336-352`).
-/

public section

namespace Papers.arxiv_2402_02062

open Cslib.Probability Cslib.Probability.PMF Cslib.Algorithms.Lean.MaxCut
open scoped BigOperators ENNReal

/-! ### Max-CUT Objective, Polynomial Representation, and Balanced-Cut Bound -/

/-- Degree `|N(i)|` of vertex `i` in `G` as a real number. -/
noncomputable def vertexDeg {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℝ :=
  neighborSum G (fun _ ↦ 1) i

/-- Quadratic `Max-CUT` objective `p(x) = ∑_i x_i (|N(i)| - ∑_{j ∈ N(i)} x_j)`
(`main.tex:195, 205`). -/
noncomputable def maxCutVal {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * (vertexDeg G i - neighborSum G x i)

/-- Cut value of a Boolean bipartition `a : Fin n → Bool`. -/
noncomputable def maxCutCutVal {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Bool) : ℝ :=
  maxCutVal G (vecToReal a)

/-- Maximum cut value `|OPT|` of `G` over all binary assignments `Fin n → Bool`. -/
noncomputable def maxCutOpt {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (maxCutCutVal G)

/-- Every cut has value at most `maxCutOpt G`. -/
theorem maxCutCutVal_le_maxCutOpt {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Bool) :
    maxCutCutVal G a ≤ maxCutOpt G :=
  Finset.le_sup' (maxCutCutVal G) (Finset.mem_univ a)

/-- Some binary cut attains `maxCutOpt G`. -/
theorem exists_maxCutOpt {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ a : Fin n → Bool, maxCutCutVal G a = maxCutOpt G := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (maxCutCutVal G) Finset.univ_nonempty
  refine ⟨a, le_antisymm (maxCutCutVal_le_maxCutOpt G a) ?_⟩
  exact Finset.sup'_le Finset.univ_nonempty (maxCutCutVal G) fun b hb ↦ ha b hb

/-- `neighborSum G x i` lies in `[0, |N(i)|]` whenever `x ∈ [0, 1]^n`. -/
theorem neighborSum_mem_Icc {n : ℕ} (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    neighborSum G x i ∈ Set.Icc (0 : ℝ) (vertexDeg G i) := by
  classical
  rw [vertexDeg, neighborSum_eq, neighborSum_eq]
  constructor
  · refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact (hx j).1
    · exact le_rfl
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · exact (hx j).2
    · exact le_rfl

/-- `vertexDeg G i ≤ n`. -/
theorem vertexDeg_le_card {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    vertexDeg G i ≤ (n : ℝ) := by
  classical
  rw [vertexDeg, neighborSum_eq]
  calc
    ∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0)
      ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
    _ = (n : ℝ) := by simp

/-- Every binary cut has nonnegative cut value. -/
theorem maxCutCutVal_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Bool) :
    0 ≤ maxCutCutVal G a := by
  rw [maxCutCutVal, maxCutVal]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hmem := neighborSum_mem_Icc G (vecToReal_mem_Icc a) i
  exact mul_nonneg (boolToReal_nonneg (a i)) (sub_nonneg.mpr hmem.2)

/-- `maxCutOpt G` is nonnegative. -/
theorem maxCutOpt_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) : 0 ≤ maxCutOpt G :=
  (maxCutCutVal_nonneg G (fun _ ↦ false)).trans (maxCutCutVal_le_maxCutOpt G _)

/-- `maxCutCutVal G a` equals the number of edges crossing the cut `a` (half the ordered crossing
pairs). -/
theorem maxCutCutVal_eq_sum_pairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n → Bool) :
    maxCutCutVal G a =
      (∑ i : Fin n, ∑ j : Fin n,
        if G.Adj i j ∧ a i ≠ a j then (1 : ℝ) else 0) / 2 := by
  have h1 : maxCutCutVal G a =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ a i = true ∧ a j = false then (1 : ℝ) else 0 := by
    simp only [maxCutCutVal, maxCutVal, vertexDeg, neighborSum_eq, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.Adj i j
    · cases hi : a i <;> cases hj : a j <;> simp [hadj, vecToReal_apply, hi, hj]
    · simp [hadj]
  have h2 : maxCutCutVal G a =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ a i = false ∧ a j = true then (1 : ℝ) else 0 := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.Adj i j
    · have hadj' : G.Adj j i := hadj.symm
      cases hi : a i <;> cases hj : a j <;> simp [hadj, hadj']
    · have hadj' : ¬G.Adj j i := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  have hsum : 2 * maxCutCutVal G a =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ a i ≠ a j then (1 : ℝ) else 0 := by
    calc
      2 * maxCutCutVal G a = maxCutCutVal G a + maxCutCutVal G a := two_mul _
      _ = (∑ i : Fin n, ∑ j : Fin n,
            if G.Adj i j ∧ a i = true ∧ a j = false then (1 : ℝ) else 0) +
          (∑ i : Fin n, ∑ j : Fin n,
            if G.Adj i j ∧ a i = false ∧ a j = true then (1 : ℝ) else 0) := by
            rw [← h1, ← h2]
      _ = ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ a i ≠ a j then (1 : ℝ) else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hadj : G.Adj i j
            · cases hi : a i <;> cases hj : a j <;> simp [hadj]
            · simp [hadj]
  linarith

/-- Endpoint extractor for an unordered edge `e : Sym2 (Fin n)` via `Quot.out`. -/
noncomputable def edgeEndpoints {n : ℕ} (e : Sym2 (Fin n)) : Fin n × Fin n :=
  e.out

/-- Reconstructing an unordered edge `e : Sym2 (Fin n)` from `edgeEndpoints e`. -/
theorem mk_edgeEndpoints {n : ℕ} (e : Sym2 (Fin n)) :
    s((edgeEndpoints e).1, (edgeEndpoints e).2) = e := by
  change Quot.mk _ (Quot.out e) = e
  exact Quot.out_eq e

/-- `maxCutCutVal G a` equals `Cslib.Algorithms.Lean.MaxCut.cutValue` on the unit-weight edge set
of `G`, connecting directly to the Goemans–Williamson formalization in `CslibFrontier`. -/
theorem maxCutCutVal_eq_cslibCutValue {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n → Bool) :
    maxCutCutVal G a =
      Cslib.Algorithms.Lean.MaxCut.cutValue
        (fun e : G.edgeFinset ↦ edgeEndpoints e.1) (fun _ ↦ (1 : ℝ)) a := by
  classical
  rw [maxCutCutVal_eq_sum_pairs, Cslib.Algorithms.Lean.MaxCut.cutValue]
  have hpairs :
      (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ a i ≠ a j then (1 : ℝ) else 0) =
      2 * ∑ e : G.edgeFinset,
        if a (edgeEndpoints e.1).1 ≠ a (edgeEndpoints e.1).2 then (1 : ℝ) else 0 := by
    have hdiag :
        (∑ p : Fin n × Fin n, if G.Adj p.1 p.2 ∧ a p.1 ≠ a p.2 then (1 : ℝ) else 0) =
        ∑ e ∈ G.edgeFinset,
          ∑ p : Fin n × Fin n with s(p.1, p.2) = e,
            if G.Adj p.1 p.2 ∧ a p.1 ≠ a p.2 then (1 : ℝ) else 0 := by
      rw [← Finset.sum_biUnion]
      · refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and] at hp
        by_cases hadj : G.Adj p.1 p.2
        · exfalso
          exact hp s(p.1, p.2) (SimpleGraph.mem_edgeFinset.mpr hadj) rfl
        · simp [hadj]
      · intro e₁ _ e₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rw [Finset.mem_filter] at hp₁ hp₂
        exact hne (hp₁.2.symm.trans hp₂.2)
    have hcoe :
        ∑ e : G.edgeFinset,
          (if a (edgeEndpoints e.1).1 ≠ a (edgeEndpoints e.1).2 then (1 : ℝ) else 0) =
        ∑ e ∈ G.edgeFinset,
          (if a (edgeEndpoints e).1 ≠ a (edgeEndpoints e).2 then (1 : ℝ) else 0) :=
      Finset.sum_coe_sort G.edgeFinset
        (fun e ↦ if a (edgeEndpoints e).1 ≠ a (edgeEndpoints e).2 then (1 : ℝ) else 0)
    rw [← Fintype.sum_prod_type', hdiag, hcoe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he_mem : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    have hout : s((edgeEndpoints e).1, (edgeEndpoints e).2) = e := Quot.out_eq e
    set u := (edgeEndpoints e).1
    set v := (edgeEndpoints e).2
    have huv : G.Adj u v := by
      have : s(u, v) ∈ G.edgeSet := hout.symm ▸ he_mem
      exact this
    have hne : u ≠ v := G.ne_of_adj huv
    have hfiber : (Finset.univ.filter fun p : Fin n × Fin n ↦ s(p.1, p.2) = e) =
        {(u, v), (v, u)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, ← hout, Sym2.eq_iff]
    rw [hfiber, Finset.sum_pair (by intro h; exact hne (Prod.mk.inj h).1)]
    have hvu : G.Adj v u := huv.symm
    by_cases hcut : a u ≠ a v
    · simp [huv, hvu, hcut, Ne.symm hcut]; norm_num
    · have hcut' : ¬(a v ≠ a u) := fun h ↦ hcut h.symm
      simp [huv, hvu, hcut, hcut']
  linarith

/-- Multivariate polynomial formulation of `Max-CUT`:
`p(x) = ∑_i x_i (|N(i)| - ∑_{j ∈ N(i)} x_j)` (`main.tex:195, 205`). -/
noncomputable def maxCutPoly {n : ℕ} (G : SimpleGraph (Fin n)) : MvPolynomial (Fin n) ℝ := by
  classical
  exact ∑ i : Fin n,
    MvPolynomial.X i *
      (MvPolynomial.C (vertexDeg G i) - ∑ j : Fin n with G.Adj i j, MvPolynomial.X j)

/-- Evaluating `maxCutPoly G` at `x` reproduces `maxCutVal G x`. -/
theorem eval_maxCutPoly {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    MvPolynomial.eval x (maxCutPoly G) = maxCutVal G x := by
  classical
  simp only [maxCutPoly, maxCutVal, map_sum, map_mul, MvPolynomial.eval_X, map_sub,
    MvPolynomial.eval_C, neighborSum_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : G.Adj i j <;> simp [h]

/-- `maxCutPoly G` is a `2`-smooth degree-`2` polynomial (`main.tex:199`). -/
theorem isSmooth_maxCutPoly {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsSmooth 2 2 (maxCutPoly G) := by
  classical
  have hdeg : (maxCutPoly G).totalDegree ≤ 2 := by
    rw [maxCutPoly]
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hx : (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree_X]
    have hsub : (MvPolynomial.C (vertexDeg G i) -
        ∑ j : Fin n with G.Adj i j, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ)).totalDegree ≤
        1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
      rw [MvPolynomial.totalDegree_X]
    omega
  rw [isSmooth_iff]
  refine ⟨hdeg, fun m ↦ ?_⟩
  rw [maxCutPoly, MvPolynomial.coeff_sum]
  have hcoeff : ∀ i : Fin n,
      (MvPolynomial.X i *
        (MvPolynomial.C (vertexDeg G i) -
          ∑ j : Fin n with G.Adj i j, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ))).coeff m =
        (if m = Finsupp.single i 1 then vertexDeg G i else 0) -
          ∑ j : Fin n with G.Adj i j,
            if m = Finsupp.single i 1 + Finsupp.single j 1 then (1 : ℝ) else 0 := by
    intro i
    rw [mul_sub, MvPolynomial.coeff_sub, Finset.mul_sum, MvPolynomial.coeff_sum]
    congr 1
    · rw [mul_comm, MvPolynomial.C_mul', MvPolynomial.coeff_smul, MvPolynomial.coeff_X]
      by_cases h : m = Finsupp.single i 1 <;> simp [h, eq_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 <;> simp_all [eq_comm]
  simp_rw [hcoeff]
  rw [Finset.sum_sub_distrib]
  rcases eq_or_ne (monomialDeg m) 0 with h0 | hne0
  · have hm0 : m = 0 := by
      ext k
      by_cases hk : k ∈ m.support
      · have hle : m k ≤ monomialDeg m :=
          Finset.single_le_sum (f := fun x ↦ m x) (fun _ _ ↦ Nat.zero_le _) hk
        simp only [Finsupp.zero_apply]
        omega
      · simpa using Finsupp.notMem_support_iff.mp hk
    subst hm0
    have h1 : ∀ i : Fin n, (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := fun i h ↦ by
      have := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h
      simp at this
    have h2 : ∀ i j : Fin n, (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 + Finsupp.single j 1 :=
      fun i j h ↦ by
        have := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h
        simp at this
        omega
    simp only [h1, h2, ↓reduceIte, Finset.sum_const_zero, sub_zero, abs_zero]
    positivity
  · rcases eq_or_ne (monomialDeg m) 1 with h1 | hne1
    · have h2 : ∀ i j : Fin n, m ≠ Finsupp.single i 1 + Finsupp.single j 1 := fun i j h ↦ by
        have hd : monomialDeg m = 2 := by
          rw [h, monomialDeg_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
        omega
      simp only [h2, ↓reduceIte, Finset.sum_const_zero, sub_zero]
      have hex : ∃ i₀ : Fin n, m = Finsupp.single i₀ 1 := by
        have hsupp : m.support.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have : monomialDeg m = 0 := by simp [monomialDeg_eq, Finsupp.sum, hemp]
          omega
        obtain ⟨i₀, hi₀⟩ := hsupp
        refine ⟨i₀, ?_⟩
        ext k
        by_cases hk : k = i₀
        · rw [hk]
          have hpos : 0 < m i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
          have hle : m i₀ ≤ monomialDeg m :=
            Finset.single_le_sum (f := fun x ↦ m x) (fun _ _ ↦ Nat.zero_le _) hi₀
          simp only [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hk]
          by_contra hkn
          have hmem : k ∈ m.support := Finsupp.mem_support_iff.mpr hkn
          have hsum : m i₀ + m k ≤ monomialDeg m := by
            have hsub : {i₀, k} ⊆ m.support := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ m x) hsub
              (fun _ _ _ ↦ Nat.zero_le _)
            rw [Finset.sum_pair (Ne.symm hk)] at hle
            exact hle
          have hpos1 : 0 < m i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
          have hpos2 : 0 < m k := Nat.pos_of_ne_zero hkn
          omega
      obtain ⟨i₀, rfl⟩ := hex
      have huniq : ∑ i : Fin n,
          (if Finsupp.single i₀ 1 = Finsupp.single i 1 then vertexDeg G i else 0) =
          vertexDeg G i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hine
          have hneq : Finsupp.single i₀ 1 ≠ Finsupp.single i 1 := fun h ↦ by
            have := congrArg (fun f : Fin n →₀ ℕ ↦ f i₀) h
            simp [Ne.symm hine] at this
          simp [hneq]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [huniq, h1]
      have hv0 : 0 ≤ vertexDeg G i₀ := (neighborSum_mem_Icc G (fun _ ↦ ⟨zero_le_one, le_rfl⟩) i₀).1
      rw [abs_of_nonneg hv0]
      have hle := vertexDeg_le_card G i₀
      simp only [show 2 - 1 = 1 from rfl, pow_one]
      linarith
    · have hnot1 : ∀ i : Fin n, m ≠ Finsupp.single i 1 := fun i h ↦ by
        have : monomialDeg m = 1 := by
          rw [h, monomialDeg_eq, Finsupp.sum_single_index rfl]
        exact hne1 this
      simp only [hnot1, ↓reduceIte, Finset.sum_const_zero, zero_sub, abs_neg]
      rcases eq_or_ne (monomialDeg m) 2 with h2 | hne2
      · rw [h2]
        simp only [Nat.sub_self, pow_zero, mul_one]
        have hcount :
            ∑ i : Fin n, ∑ j : Fin n with G.Adj i j,
              (if m = Finsupp.single i 1 + Finsupp.single j 1 then (1 : ℝ) else 0) ≤ 2 := by
          by_cases hex : ∃ i₀ j₀ : Fin n, G.Adj i₀ j₀ ∧
              m = Finsupp.single i₀ 1 + Finsupp.single j₀ 1
          · obtain ⟨i₀, j₀, hadj0, rfl⟩ := hex
            have hij : i₀ ≠ j₀ := G.ne_of_adj hadj0
            have hle_ind : ∀ i j : Fin n,
                (if Finsupp.single i₀ 1 + Finsupp.single j₀ 1 =
                    Finsupp.single i 1 + Finsupp.single j 1 then (1 : ℝ) else 0) ≤
                if (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀) then (1 : ℝ) else 0 := by
              intro i j
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso
                have heval_i := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h1
                have heval_j := congrArg (fun f : Fin n →₀ ℕ ↦ f j) h1
                have heval_i0 := congrArg (fun f : Fin n →₀ ℕ ↦ f i₀) h1
                simp only [Finsupp.add_apply, Finsupp.single_apply] at heval_i heval_j heval_i0
                by_cases hii0 : i = i₀
                · subst hii0
                  by_cases hjj0 : j = j₀
                  · exact h2 (Or.inl ⟨rfl, hjj0⟩)
                  · by_cases hji0 : j = i
                    · subst hji0; simp [Ne.symm hij] at heval_i0
                    · simp [Ne.symm hjj0, Ne.symm hji0] at heval_j
                · by_cases hij0 : i = j₀
                  · subst hij0
                    by_cases hji0 : j = i₀
                    · exact h2 (Or.inr ⟨rfl, hji0⟩)
                    · by_cases hjj0 : j = i
                      · subst hjj0; simp [Ne.symm hij] at heval_i0
                      · simp [Ne.symm hji0, Ne.symm hjj0] at heval_j
                  · simp [Ne.symm hii0, Ne.symm hij0] at heval_i
                    omega
              · norm_num
              · exact le_rfl
            calc
              ∑ i : Fin n, ∑ j : Fin n with G.Adj i j,
                  (if Finsupp.single i₀ 1 + Finsupp.single j₀ 1 =
                      Finsupp.single i 1 + Finsupp.single j 1 then (1 : ℝ) else 0)
                ≤ ∑ i : Fin n, ∑ j : Fin n,
                    if (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀) then (1 : ℝ) else 0 := by
                    refine Finset.sum_le_sum fun i _ ↦ ?_
                    rw [Finset.sum_filter]
                    refine Finset.sum_le_sum fun j _ ↦ ?_
                    by_cases hadj : G.Adj i j
                    · simp only [hadj, ↓reduceIte]
                      exact hle_ind i j
                    · simp only [hadj, ↓reduceIte]
                      split_ifs <;> norm_num
              _ = 2 := by
                    rw [← Fintype.sum_prod_type']
                    have hset : (Finset.univ.filter fun p : Fin n × Fin n ↦
                        (p.1 = i₀ ∧ p.2 = j₀) ∨ (p.1 = j₀ ∧ p.2 = i₀)) = {(i₀, j₀), (j₀, i₀)} := by
                      ext ⟨x, y⟩
                      simp
                    rw [← Finset.sum_filter, hset,
                      Finset.sum_pair (by intro h; exact hij (Prod.mk.inj h).1)]
                    norm_num
          · push Not at hex
            have hzero : ∀ i : Fin n, ∀ j : Fin n, G.Adj i j →
                m ≠ Finsupp.single i 1 + Finsupp.single j 1 := hex
            have : ∑ i : Fin n, ∑ j : Fin n with G.Adj i j,
                (if m = Finsupp.single i 1 + Finsupp.single j 1 then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
              simp [hzero i j (Finset.mem_filter.mp hj).2]
            rw [this]
            norm_num
        have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n with G.Adj i j,
            (if m = Finsupp.single i 1 + Finsupp.single j 1 then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        rwa [abs_of_nonneg hnonneg]
      · have hnot2 : ∀ i j : Fin n, m ≠ Finsupp.single i 1 + Finsupp.single j 1 := fun i j h ↦ by
          have : monomialDeg m = 2 := by
            rw [h, monomialDeg_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
          exact hne2 this
        simp only [hnot2, ↓reduceIte, Finset.sum_const_zero, abs_zero]
        positivity

/-- Combinatorial identity for balanced bipartitions:
`n * (n - 1) * (n - 2).choose (m - 1) = m * (n - m) * n.choose m` for `1 ≤ m < n`. -/
private theorem mul_choose_sub_two {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    n * (n - 1) * (n - 2).choose (m - 1) = m * (n - m) * n.choose m := by
  have h1 : n * (n - 1).choose (m - 1) = m * n.choose m := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have h := Nat.add_one_mul_choose_eq n' m'
    simp only [Nat.succ_eq_add_one, add_tsub_cancel_right]
    linarith
  have h2 : (n - 1) * (n - 2).choose (m - 1) = (n - m) * (n - 1).choose (m - 1) := by
    have hsym := Nat.choose_symm (by omega : m - 1 ≤ n - 2)
    have hsym' := Nat.choose_symm (by omega : m - 1 ≤ n - 1)
    have heq1 : n - 2 - (m - 1) = n - m - 1 := by omega
    have heq2 : n - 1 - (m - 1) = n - m := by omega
    rw [← hsym, ← hsym', heq1, heq2]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - m ≠ 0)
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
    have hrr : n - 2 = r := by omega
    have hkk : n - m - 1 = k := by omega
    rw [hr, hrr, hkk, hk]
    have h := Nat.add_one_mul_choose_eq r k
    simp only [Nat.succ_eq_add_one]
    linarith
  calc
    n * (n - 1) * (n - 2).choose (m - 1)
      = n * ((n - 1) * (n - 2).choose (m - 1)) := by ring
    _ = n * ((n - m) * (n - 1).choose (m - 1)) := by rw [h2]
    _ = (n - m) * (n * (n - 1).choose (m - 1)) := by ring
    _ = (n - m) * (m * n.choose m) := by rw [h1]
    _ = m * (n - m) * n.choose m := by ring

/-- Exact balanced-cut averaging lower bound: for any simple graph `G` on `n ≥ 2` vertices and
any `1 ≤ m < n`, there exists a cut of size `m` crossing at least
`2 * m * (n - m) * |E| / (n * (n - 1))` edges. -/
theorem maxCutOpt_ge_balanced_general {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (G : SimpleGraph (Fin n)) :
    (2 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) * (graphEdgeCount G : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      maxCutOpt G := by
  classical
  let cuts := (Finset.univ : Finset (Fin n)).powersetCard m
  have hcuts_card : cuts.card = n.choose m := by simp [cuts]
  have hcuts_pos : 0 < cuts.card := by
    rw [hcuts_card]
    exact Nat.choose_pos (by omega)
  have hsum_le : ∑ T ∈ cuts, maxCutCutVal G (fun v ↦ decide (v ∈ T)) ≤
      (cuts.card : ℝ) * maxCutOpt G := by
    calc
      ∑ T ∈ cuts, maxCutCutVal G (fun v ↦ decide (v ∈ T))
        ≤ ∑ _T ∈ cuts, maxCutOpt G :=
          Finset.sum_le_sum fun T _ ↦ maxCutCutVal_le_maxCutOpt G _
      _ = (cuts.card : ℝ) * maxCutOpt G := by simp
  have hsum_eq : ∑ T ∈ cuts, maxCutCutVal G (fun v ↦ decide (v ∈ T)) =
      ((2 * (n - 2).choose (m - 1) : ℕ) : ℝ) * (graphEdgeCount G : ℝ) := by
    have hedge_ind : ∀ T : Finset (Fin n),
        maxCutCutVal G (fun v ↦ decide (v ∈ T)) =
          ∑ e ∈ G.edgeFinset,
            if decide ((edgeEndpoints e).1 ∈ T) ≠ decide ((edgeEndpoints e).2 ∈ T)
            then (1 : ℝ) else 0 := by
      intro T
      rw [maxCutCutVal_eq_cslibCutValue, Cslib.Algorithms.Lean.MaxCut.cutValue]
      exact Finset.sum_coe_sort G.edgeFinset
        (fun e ↦ if decide ((edgeEndpoints e).1 ∈ T) ≠ decide ((edgeEndpoints e).2 ∈ T)
          then (1 : ℝ) else 0)
    simp_rw [hedge_ind]
    rw [Finset.sum_comm, graphEdgeCount_eq_card_edgeFinset]
    have heach : ∀ e ∈ G.edgeFinset,
        (∑ T ∈ cuts,
          if decide ((edgeEndpoints e).1 ∈ T) ≠ decide ((edgeEndpoints e).2 ∈ T)
          then (1 : ℝ) else 0) = ((2 * (n - 2).choose (m - 1) : ℕ) : ℝ) := by
      intro e he
      set u := (edgeEndpoints e).1
      set v := (edgeEndpoints e).2
      have huv : G.Adj u v := by
        have hout : s(u, v) = e := by
          change Quot.mk _ (Quot.out e) = e
          exact Quot.out_eq e
        have : s(u, v) ∈ G.edgeSet := hout.symm ▸ SimpleGraph.mem_edgeFinset.mp he
        exact this
      have hne : u ≠ v := G.ne_of_adj huv
      have hpart : (cuts.filter fun T ↦ decide (u ∈ T) ≠ decide (v ∈ T)) =
          (cuts.filter fun T ↦ u ∈ T ∧ v ∉ T) ∪ (cuts.filter fun T ↦ v ∈ T ∧ u ∉ T) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_union]
        by_cases hu : u ∈ T <;> by_cases hv : v ∈ T <;> simp [hu, hv]
      have hdisj : Disjoint (cuts.filter fun T ↦ u ∈ T ∧ v ∉ T)
          (cuts.filter fun T ↦ v ∈ T ∧ u ∉ T) := by
        rw [Finset.disjoint_left]
        intro T h1 h2
        exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
      have hcount_one : ∀ a b : Fin n, a ≠ b →
          (cuts.filter fun T ↦ a ∈ T ∧ b ∉ T).card = (n - 2).choose (m - 1) := by
        intro a b hab
        let base := ((Finset.univ : Finset (Fin n)).erase a).erase b
        have hbase_card : base.card = n - 2 := by
          have hb_mem : b ∈ (Finset.univ : Finset (Fin n)).erase a :=
            Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
          rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, Fintype.card_fin]
          omega
        have hbij : (cuts.filter fun T ↦ a ∈ T ∧ b ∉ T).card =
            (base.powersetCard (m - 1)).card := by
          refine Finset.card_bij (fun T _ ↦ T.erase a) ?_ ?_ ?_
          · intro T hT
            rw [Finset.mem_filter] at hT
            rw [Finset.mem_powersetCard]
            refine ⟨?_, ?_⟩
            · intro x hx
              have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
              have hxT : x ∈ T := (Finset.mem_erase.mp hx).2
              have hxb : x ≠ b := fun h ↦ hT.2.2 (h ▸ hxT)
              exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩
            · have hcardT : T.card = m := (Finset.mem_powersetCard.mp hT.1).2
              rw [Finset.card_erase_of_mem hT.2.1, hcardT]
          · intro T₁ hT₁ T₂ hT₂ heq
            have ha1 : a ∈ T₁ := (Finset.mem_filter.mp hT₁).2.1
            have ha2 : a ∈ T₂ := (Finset.mem_filter.mp hT₂).2.1
            rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, heq]
          · intro S hS
            rw [Finset.mem_powersetCard] at hS
            have haS : a ∉ S := fun h ↦ by
              have := hS.1 h
              simp [base] at this
            have hbS : b ∉ S := fun h ↦ by
              have := hS.1 h
              simp [base] at this
            refine ⟨insert a S, ?_, Finset.erase_insert haS⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
              Finset.mem_insert_self a S, ?_⟩
            · rw [Finset.card_insert_of_notMem haS, hS.2]
              omega
            · simp [hab.symm, hbS]
        rw [hbij, Finset.card_powersetCard, hbase_card]
      rw [Finset.sum_boole, hpart, Finset.card_union_of_disjoint hdisj,
        hcount_one u v hne, hcount_one v u hne.symm, two_mul]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith
  have hcuts_posR : (0 : ℝ) < cuts.card := Nat.cast_pos.mpr hcuts_pos
  have hcomb : ((n : ℝ) * ((n : ℝ) - 1)) * ((2 * (n - 2).choose (m - 1) : ℕ) : ℝ) =
      (2 * (m : ℝ) * ((n : ℝ) - (m : ℝ))) * (cuts.card : ℝ) := by
    rw [hcuts_card]
    have hnat := mul_choose_sub_two hm hmn
    have hnat2 : n * (n - 1) * (2 * (n - 2).choose (m - 1)) =
        2 * m * (n - m) * n.choose m := by linarith
    have hcast : ((n * (n - 1) * (2 * (n - 2).choose (m - 1)) : ℕ) : ℝ) =
        ((2 * m * (n - m) * n.choose m : ℕ) : ℝ) := congrArg Nat.cast hnat2
    have h1n : (1 : ℕ) ≤ n := by omega
    have hmn_le : m ≤ n := by omega
    push_cast [Nat.cast_sub h1n, Nat.cast_sub hmn_le] at hcast ⊢
    exact hcast
  rw [div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_left (hsum_eq ▸ hsum_le) hden_pos.le
  have hcalc : (n : ℝ) * ((n : ℝ) - 1) *
      (((2 * (n - 2).choose (m - 1) : ℕ) : ℝ) * (graphEdgeCount G : ℝ)) =
      (cuts.card : ℝ) * (2 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) * (graphEdgeCount G : ℝ)) := by
    linarith [congrArg (· * (graphEdgeCount G : ℝ)) hcomb]
  nlinarith

/-- Balanced-cut density lower bound for ALL `n ≥ 2` (even or odd):
if `G` is `δ`-dense on `n ≥ 2` vertices, then `|OPT| ≥ δ (n^2 - 1) / 4`. -/
theorem maxCutOpt_ge_balanced {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} {δ : ℝ}
    (hδ : IsDenseGraph G δ) :
    δ * ((n : ℝ) ^ 2 - 1) / 4 ≤ maxCutOpt G := by
  have hgen := maxCutOpt_ge_balanced_general (n := n) (m := n / 2) (by omega) (by omega) G
  have hedge := graphEdgeCount_eq_of_isDenseGraph hn hδ
  have hδ0 : 0 ≤ δ := (isDenseGraph_mem_Icc hn hδ).1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hprod : ((n : ℝ) ^ 2 - 1) / 4 ≤ (n / 2 : ℕ) * ((n : ℝ) - (n / 2 : ℕ)) := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 2 * k / 2 = k := by omega
      rw [hk]
      push_cast
      nlinarith
    · have hk : (2 * k + 1) / 2 = k := by omega
      rw [hk]
      push_cast
      nlinarith
  refine le_trans ?_ hgen
  rw [hedge]
  have hsimp :
      2 * ((n / 2 : ℕ) : ℝ) * ((n : ℝ) - ((n / 2 : ℕ) : ℝ)) *
        (δ * (n : ℝ) * ((n : ℝ) - 1) / 2) / ((n : ℝ) * ((n : ℝ) - 1)) =
      δ * (((n / 2 : ℕ) : ℝ) * ((n : ℝ) - ((n / 2 : ℕ) : ℝ))) := by
    field_simp
  rw [hsimp]
  nlinarith

/-- Sharp balanced-cut density lower bound for EVEN `n ≥ 2`: `|OPT| ≥ δ n^2 / 4`. -/
theorem maxCutOpt_ge_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {G : SimpleGraph (Fin n)} {δ : ℝ}
    (hδ : IsDenseGraph G δ) :
    δ * (n : ℝ) ^ 2 / 4 ≤ maxCutOpt G := by
  have hgen := maxCutOpt_ge_balanced_general (n := n) (m := n / 2) (by omega) (by omega) G
  have hedge := graphEdgeCount_eq_of_isDenseGraph hn hδ
  obtain ⟨k, rfl⟩ := heven
  have hk : (k + k) / 2 = k := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  rw [hk, hedge] at hgen
  refine le_trans ?_ hgen
  have hsimp :
      2 * (k : ℝ) * (((k + k : ℕ) : ℝ) - (k : ℝ)) *
        (δ * ((k + k : ℕ) : ℝ) * (((k + k : ℕ) : ℝ) - 1) / 2) /
        (((k + k : ℕ) : ℝ) * (((k + k : ℕ) : ℝ) - 1)) =
      δ * (((k + k : ℕ) : ℝ) ^ 2) / 4 := by
    push_cast
    rw [show (k : ℝ) + (k : ℝ) = 2 * (k : ℝ) by ring]
    have h2k : (2 : ℝ) * (k : ℝ) ≠ 0 := by linarith
    have h2k1 : (2 : ℝ) * (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  exact hsimp.ge

/-- Counterexample to the literal `|OPT| ≥ δ n^2 / 4` claim (`main.tex:347`) for odd `n`:
the complete graph `K_3` has density `δ = 1` and `|OPT| = 2 < 9 / 4 = δ * 3^2 / 4`. -/
theorem maxCutOpt_complete_three_lt :
    IsDenseGraph (⊤ : SimpleGraph (Fin 3)) 1 ∧
      maxCutOpt (⊤ : SimpleGraph (Fin 3)) < 1 * (3 : ℝ) ^ 2 / 4 := by
  classical
  have hdense : IsDenseGraph (⊤ : SimpleGraph (Fin 3)) 1 := by
    rw [isDenseGraph_iff, graphEdgeCount_eq_card_edgeFinset]
    have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin 3), Fintype.card_fin]
      rfl
    rw [hcard]
    norm_num
  refine ⟨hdense, ?_⟩
  obtain ⟨a, ha⟩ := exists_maxCutOpt (⊤ : SimpleGraph (Fin 3))
  rw [← ha]
  have hle2 : maxCutCutVal (⊤ : SimpleGraph (Fin 3)) a ≤ 2 := by
    simp only [maxCutCutVal, maxCutVal, vertexDeg, neighborSum_eq, SimpleGraph.top_adj,
      Fin.sum_univ_three, vecToReal_apply]
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> norm_num
  linarith

/-! ### Estimation, LP Relaxation, and Randomized Rounding for `Max-CUT` (`main.tex:230-331`) -/

/-- Good sampling event `eq_2` (`main.tex:243-246`): `|e_i - ρ_i| ≤ 2 ε n` for all `i ∈ V`. -/
def maxCutGoodSample {n s : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Bool) (ε : ℝ) :
    Set (Fin s → Fin n) :=
  {S | ∀ i : Fin n,
    |sampleNeighborEst G S (vecToReal a) i - neighborSum G (vecToReal a) i| ≤ 2 * ε * (n : ℝ)}

/-- Simultaneous sampling bound (`main.tex:246`): `maxCutGoodSample G a ε` fails with probability
at most `2 / n^2`. -/
theorem maxCutGoodSample_compl_prob {n s : ℕ} [NeZero n] (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (a : Fin n → Bool) {δ ε : ℝ}
    (hδ_dense : IsDenseGraph G δ) (hδ : 0 < δ) (hε : 0 < ε)
    (hs : 36 * Real.log n / (min ε 1 ^ 2 * δ) ≤ (s : ℝ)) :
    ((samplePMF n s).toOuterMeasure (maxCutGoodSample G a ε)ᶜ).toReal ≤ 2 / (n : ℝ) ^ 2 := by
  have hδ1 : δ ≤ 1 := (isDenseGraph_mem_Icc hn hδ_dense).2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hs_pos : (0 : ℝ) < s := by
    have : 0 < 36 * Real.log n / (min ε 1 ^ 2 * δ) := by
      have : 0 < min ε 1 := lt_min hε zero_lt_one
      positivity
    exact this.trans_le hs
  let badAt (i : Fin n) : Set (Fin s → Fin n) :=
    {S | ¬((1 - ε) * sampleNeighborEst G S (vecToReal a) i - ε * δ * n ≤
            neighborSum G (vecToReal a) i ∧
          neighborSum G (vecToReal a) i ≤
            (1 + ε) * sampleNeighborEst G S (vecToReal a) i + ε * δ * n)}
  have hsub : (maxCutGoodSample G a ε)ᶜ ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)), badAt i := by
    intro S hS
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, not_exists] at hnot
    apply hS
    intro i
    have hi := not_not.mp (hnot i trivial)
    have he_le : sampleNeighborEst G S (vecToReal a) i ≤ (n : ℝ) := by
      classical
      rw [sampleNeighborEst_eq]
      simp only [vecToReal_apply]
      have hsum : ∑ k : Fin s, (if G.Adj i (S k) then boolToReal (a (S k)) else 0) ≤ (s : ℝ) := by
        calc
          ∑ k : Fin s, (if G.Adj i (S k) then boolToReal (a (S k)) else 0)
            ≤ ∑ _k : Fin s, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ by
                split_ifs
                · exact boolToReal_le_one _
                · norm_num
          _ = (s : ℝ) := by simp
      calc
        ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, (if G.Adj i (S k) then boolToReal (a (S k)) else 0)
          ≤ ((n : ℝ) / (s : ℝ)) * (s : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (n : ℝ) := div_mul_cancel₀ _ hs_pos.ne'
    have he_nonneg : 0 ≤ sampleNeighborEst G S (vecToReal a) i := by
      classical
      rw [sampleNeighborEst_eq]
      simp only [vecToReal_apply]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
      split_ifs
      · exact boolToReal_nonneg _
      · exact le_rfl
    rw [abs_le]
    constructor <;> nlinarith
  have hbad_i : ∀ i : Fin n, ((samplePMF n s).toOuterMeasure (badAt i)).toReal ≤
      2 / (n : ℝ) ^ 3 := by
    intro i
    have hlem := sampling_lemma_1 hn G a i hδ hε hs
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (samplePMF n s)
      {S | let e := sampleNeighborEst G S (vecToReal a) i
           let ρ := neighborSum G (vecToReal a) i
           (1 - ε) * e - ε * δ * n ≤ ρ ∧ ρ ≤ (1 + ε) * e + ε * δ * n}
    have heq : badAt i =
        {S | let e := sampleNeighborEst G S (vecToReal a) i
             let ρ := neighborSum G (vecToReal a) i
             (1 - ε) * e - ε * δ * n ≤ ρ ∧ ρ ≤ (1 + ε) * e + ε * δ * n}ᶜ := rfl
    rw [heq]
    linarith
  have hunion : (samplePMF n s).toOuterMeasure (maxCutGoodSample G a ε)ᶜ ≤
      ∑ i : Fin n, (samplePMF n s).toOuterMeasure (badAt i) :=
    (MeasureTheory.measure_mono hsub).trans
      (MeasureTheory.measure_biUnion_finset_le (μ := (samplePMF n s).toOuterMeasure) Finset.univ
        badAt)
  have htoReal : ((samplePMF n s).toOuterMeasure (maxCutGoodSample G a ε)ᶜ).toReal ≤
      ∑ i : Fin n, ((samplePMF n s).toOuterMeasure (badAt i)).toReal := by
    have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (samplePMF n s).toOuterMeasure (badAt i) ≠ ⊤ :=
      fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    rw [← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hunion
  calc
    ((samplePMF n s).toOuterMeasure (maxCutGoodSample G a ε)ᶜ).toReal
      ≤ ∑ i : Fin n, ((samplePMF n s).toOuterMeasure (badAt i)).toReal := htoReal
    _ ≤ ∑ _i : Fin n, (2 / (n : ℝ) ^ 3) := Finset.sum_le_sum fun i _ ↦ hbad_i i
    _ = (n : ℝ) * (2 / (n : ℝ) ^ 3) := by simp
    _ = 2 / (n : ℝ) ^ 2 := by field_simp

/-- Prediction-error perturbation of the empirical neighbor estimate (`maxcut_3`,
`main.tex:250-255`). -/
theorem sampleNeighborEst_pred_diff {n s : ℕ} (G : SimpleGraph (Fin n))
    (S : Fin s → Fin n) (a aHat : Fin n → Bool) (i : Fin n) :
    |sampleNeighborEst G S (vecToReal aHat) i - sampleNeighborEst G S (vecToReal a) i| ≤
      ((n : ℝ) / (s : ℝ)) * predictionError S a aHat := by
  classical
  rw [sampleNeighborEst_eq, sampleNeighborEst_eq]
  simp only [predictionError_eq, vecToReal_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  have hfac : |((n : ℝ) / (s : ℝ))| = (n : ℝ) / (s : ℝ) := abs_of_nonneg (by positivity)
  rw [hfac]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  split_ifs
  · exact le_rfl
  · simp [abs_nonneg]

/-- Combined sampling and prediction-error bound (`eq_4`, `main.tex:258`). -/
theorem maxCutPredEst_bound {n s : ℕ} {G : SimpleGraph (Fin n)} {a aHat : Fin n → Bool}
    {ε : ℝ} {S : Fin s → Fin n} (hgood : S ∈ maxCutGoodSample G a ε) (i : Fin n) :
    |sampleNeighborEst G S (vecToReal aHat) i - neighborSum G (vecToReal a) i| ≤
      (2 * ε + predictionError S a aHat / (s : ℝ)) * (n : ℝ) := by
  have h1 := sampleNeighborEst_pred_diff G S a aHat i
  have h2 := hgood i
  calc
    |sampleNeighborEst G S (vecToReal aHat) i - neighborSum G (vecToReal a) i|
      = |(sampleNeighborEst G S (vecToReal aHat) i - sampleNeighborEst G S (vecToReal a) i) +
          (sampleNeighborEst G S (vecToReal a) i - neighborSum G (vecToReal a) i)| := by
          ring_nf
    _ ≤ |sampleNeighborEst G S (vecToReal aHat) i - sampleNeighborEst G S (vecToReal a) i| +
          |sampleNeighborEst G S (vecToReal a) i - neighborSum G (vecToReal a) i| := abs_add_le _ _
    _ ≤ ((n : ℝ) / (s : ℝ)) * predictionError S a aHat + 2 * ε * (n : ℝ) := add_le_add h1 h2
    _ = (2 * ε + predictionError S a aHat / (s : ℝ)) * (n : ℝ) := by ring

/-- Feasible polytope of the `Max-CUT` LP relaxation `(LP)` (`main.tex:272-278`):
`x ∈ [0, 1]^n` and `|r_i(x) - eHat_i| ≤ Δ n` for all `i ∈ V`. -/
def maxCutLPFeasible {n : ℕ} (G : SimpleGraph (Fin n)) (eHat : Fin n → ℝ) (Δ : ℝ) :
    Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ i : Fin n, |neighborSum G x i - eHat i| ≤ Δ * (n : ℝ)}

/-- Linear objective of `(LP)`: `∑_i x_i (|N(i)| - eHat_i)` (`main.tex:273`). -/
noncomputable def maxCutLPObj {n : ℕ} (G : SimpleGraph (Fin n)) (eHat : Fin n → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * (vertexDeg G i - eHat i)

/-- Continuity of `neighborSum G · i`. -/
private theorem continuous_neighborSum {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    Continuous (fun x : Fin n → ℝ ↦ neighborSum G x i) := by
  classical
  have heq : (fun x : Fin n → ℝ ↦ neighborSum G x i) =
      fun x ↦ ∑ j : Fin n, if G.Adj i j then x j else 0 :=
    funext fun x ↦ neighborSum_eq G x i
  rw [heq]
  have hterm : ∀ j : Fin n, Continuous (fun x : Fin n → ℝ ↦ if G.Adj i j then x j else 0) := by
    intro j
    by_cases h : G.Adj i j
    · simp only [h, ↓reduceIte]; fun_prop
    · simp only [h, ↓reduceIte]; fun_prop
  fun_prop

/-- Continuity of `maxCutLPObj G eHat`. -/
private theorem continuous_maxCutLPObj {n : ℕ} (G : SimpleGraph (Fin n)) (eHat : Fin n → ℝ) :
    Continuous (maxCutLPObj G eHat) := by
  unfold maxCutLPObj
  fun_prop

/-- The feasible polytope `maxCutLPFeasible G eHat Δ` is compact. -/
theorem isCompact_maxCutLPFeasible {n : ℕ} (G : SimpleGraph (Fin n)) (eHat : Fin n → ℝ) (Δ : ℝ) :
    IsCompact (maxCutLPFeasible G eHat Δ) := by
  have hcube : IsCompact (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : maxCutLPFeasible G eHat Δ ⊆ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 :=
    fun _ hx i _ ↦ hx.1 i
  have hclosed : IsClosed (maxCutLPFeasible G eHat Δ) := by
    have heq : maxCutLPFeasible G eHat Δ =
        (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) ∩
        ⋂ i : Fin n, {x : Fin n → ℝ | |neighborSum G x i - eHat i| ≤ Δ * (n : ℝ)} := by
      ext x
      simp only [maxCutLPFeasible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi,
        Set.mem_iInter]
    rw [heq]
    refine (isClosed_set_pi fun _ _ ↦ isClosed_Icc).inter (isClosed_iInter fun i ↦ ?_)
    exact isClosed_le (((continuous_neighborSum G i).sub continuous_const).abs) continuous_const
  exact hcube.of_isClosed_subset hclosed hsub

/-- Whenever `maxCutLPFeasible G eHat Δ` is nonempty, `(LP)` attains its maximum at some
fractional vector `y ∈ maxCutLPFeasible G eHat Δ`. -/
theorem exists_maxCutLPOpt {n : ℕ} (G : SimpleGraph (Fin n)) (eHat : Fin n → ℝ) (Δ : ℝ)
    (hne : (maxCutLPFeasible G eHat Δ).Nonempty) :
    ∃ y ∈ maxCutLPFeasible G eHat Δ,
      IsMaxOn (maxCutLPObj G eHat) (maxCutLPFeasible G eHat Δ) y :=
  (isCompact_maxCutLPFeasible G eHat Δ).exists_isMaxOn hne
    (continuous_maxCutLPObj G eHat).continuousOn

/-- Value comparison for `(LP)` (`maxcut_opt`, `main.tex:284-298`): if `a` is feasible for `(LP)`
and `y` maximizes `maxCutLPObj G eHat` on `maxCutLPFeasible G eHat Δ`, then
`maxCutVal G y ≥ maxCutCutVal G a - 2 Δ n^2`. -/
theorem maxCutLPOpt_bound {n : ℕ} (G : SimpleGraph (Fin n)) (eHat : Fin n → ℝ) (Δ : ℝ)
    {a : Fin n → Bool} {y : Fin n → ℝ}
    (ha_feas : vecToReal a ∈ maxCutLPFeasible G eHat Δ)
    (hy_feas : y ∈ maxCutLPFeasible G eHat Δ)
    (hy_max : IsMaxOn (maxCutLPObj G eHat) (maxCutLPFeasible G eHat Δ) y) :
    maxCutCutVal G a - 2 * Δ * (n : ℝ) ^ 2 ≤ maxCutVal G y := by
  have hΔ0 : 0 ≤ Δ * (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (abs_nonneg _).trans (ha_feas.2 ⟨0, hn⟩)
  have hstep1 : maxCutLPObj G eHat y - Δ * (n : ℝ) ^ 2 ≤ maxCutVal G y := by
    have hsum : ∑ i : Fin n, y i * (vertexDeg G i - eHat i - Δ * (n : ℝ)) ≤ maxCutVal G y := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := (abs_le.mp (hy_feas.2 i)).2
      exact mul_le_mul_of_nonneg_left (by linarith) (hy_feas.1 i).1
    have hsum_y : ∑ i : Fin n, y i ≤ (n : ℝ) := by
      calc
        ∑ i : Fin n, y i ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hy_feas.1 i).2
        _ = (n : ℝ) := by simp
    have hexp : ∑ i : Fin n, y i * (vertexDeg G i - eHat i - Δ * (n : ℝ)) =
        maxCutLPObj G eHat y - (∑ i : Fin n, y i) * (Δ * (n : ℝ)) := by
      simp only [maxCutLPObj, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    have hle : (∑ i : Fin n, y i) * (Δ * (n : ℝ)) ≤ (n : ℝ) * (Δ * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hsum_y hΔ0
    linarith
  have hstep2 : maxCutLPObj G eHat (vecToReal a) ≤ maxCutLPObj G eHat y :=
    isMaxOn_iff.mp hy_max (vecToReal a) ha_feas
  have hstep3 : maxCutCutVal G a - Δ * (n : ℝ) ^ 2 ≤ maxCutLPObj G eHat (vecToReal a) := by
    have hsum : ∑ i : Fin n, vecToReal a i * (vertexDeg G i - neighborSum G (vecToReal a) i -
        Δ * (n : ℝ)) ≤ maxCutLPObj G eHat (vecToReal a) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := (abs_le.mp (ha_feas.2 i)).1
      exact mul_le_mul_of_nonneg_left (by linarith) (vecToReal_mem_Icc a i).1
    have hsum_a : ∑ i : Fin n, vecToReal a i ≤ (n : ℝ) := by
      calc
        ∑ i : Fin n, vecToReal a i ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (vecToReal_mem_Icc a i).2
        _ = (n : ℝ) := by simp
    have hexp : ∑ i : Fin n, vecToReal a i *
        (vertexDeg G i - neighborSum G (vecToReal a) i - Δ * (n : ℝ)) =
        maxCutCutVal G a - (∑ i : Fin n, vecToReal a i) * (Δ * (n : ℝ)) := by
      simp only [maxCutCutVal, maxCutVal, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    have hle : (∑ i : Fin n, vecToReal a i) * (Δ * (n : ℝ)) ≤ (n : ℝ) * (Δ * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hsum_a hΔ0
    linarith
  linarith

/-- Good randomized-rounding event for `Max-CUT` (`maxcut_4` & `maxcut_5`, `main.tex:311-317`). -/
def maxCutRoundGood {n : ℕ} (G : SimpleGraph (Fin n)) (y : Fin n → ℝ) (f : ℕ) :
    Set (Fin n → Bool) :=
  {z | (∀ i : Fin n,
          |neighborSum G (vecToReal z) i - neighborSum G y i| ≤
            Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n)) ∧
       |∑ i : Fin n, boolToReal (z i) * (vertexDeg G i - neighborSum G y i) - maxCutVal G y| ≤
         (n : ℝ) * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n)}

/-- On `maxCutRoundGood G y f`, the rounded cut satisfies
`maxCutCutVal G z ≥ maxCutVal G y - 2 n √(f n ln n)` (`main.tex:321-327`). -/
theorem maxCutCutVal_ge_of_roundGood {n f : ℕ} (G : SimpleGraph (Fin n)) {y : Fin n → ℝ}
    {z : Fin n → Bool} (hz : z ∈ maxCutRoundGood G y f) :
    maxCutVal G y - 2 * (n : ℝ) * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) ≤
      maxCutCutVal G z := by
  set R : ℝ := Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have h1 : (∑ i : Fin n, boolToReal (z i) * (vertexDeg G i - neighborSum G y i)) -
      (n : ℝ) * R ≤ maxCutCutVal G z := by
    have hpt : ∑ i : Fin n, boolToReal (z i) * (vertexDeg G i - neighborSum G y i - R) ≤
        maxCutCutVal G z := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := (abs_le.mp (hz.1 i)).2
      exact mul_le_mul_of_nonneg_left (by linarith) (boolToReal_nonneg (z i))
    have hsum_z : ∑ i : Fin n, boolToReal (z i) ≤ (n : ℝ) := by
      calc
        ∑ i : Fin n, boolToReal (z i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ boolToReal_le_one (z i)
        _ = (n : ℝ) := by simp
    have hexp : ∑ i : Fin n, boolToReal (z i) * (vertexDeg G i - neighborSum G y i - R) =
        (∑ i : Fin n, boolToReal (z i) * (vertexDeg G i - neighborSum G y i)) -
        (∑ i : Fin n, boolToReal (z i)) * R := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    nlinarith
  have h2 := (abs_le.mp hz.2).1
  linarith

/-- Randomized-rounding failure probability for `Max-CUT` with `f = 3`:
for every `n ≥ 2` and `y ∈ [0, 1]^n`, `maxCutRoundGood G y 3` fails with probability at most
`1 / n^2` (`main.tex:318, 330, 341`). -/
theorem maxCutRoundGood_compl_prob {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (y : Fin n → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    ((roundingPMF y hy).toOuterMeasure (maxCutRoundGood G y 3)ᶜ).toReal ≤ 1 / (n : ℝ) ^ 2 := by
  classical
  let badDeg (i : Fin n) : Set (Fin n → Bool) :=
    {z | (1 : ℝ) * Real.sqrt ((3 : ℝ) * (n : ℝ) * Real.log n) <
          |∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) * boolToReal (z j) -
            ∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) * y j|}
  let badObj : Set (Fin n → Bool) :=
    {z | (n : ℝ) * Real.sqrt ((3 : ℝ) * (n : ℝ) * Real.log n) <
          |∑ i : Fin n, (vertexDeg G i - neighborSum G y i) * boolToReal (z i) -
            ∑ i : Fin n, (vertexDeg G i - neighborSum G y i) * y i|}
  have hsub : (maxCutRoundGood G y 3)ᶜ ⊆
      (⋃ i ∈ (Finset.univ : Finset (Fin n)), badDeg i) ∪ badObj := by
    intro z hz
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, not_or, not_exists] at hnot
    apply hz
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi : |∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) * boolToReal (z j) -
            ∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) * y j| ≤
            Real.sqrt ((3 : ℝ) * (n : ℝ) * Real.log n) := by
        simpa only [badDeg, Set.mem_ofPred_eq, one_mul, not_lt] using hnot.1 i trivial
      rw [neighborSum_eq, neighborSum_eq]
      simp only [vecToReal_apply]
      have h1 : ∑ j : Fin n, (if G.Adj i j then boolToReal (z j) else 0) =
          ∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) * boolToReal (z j) :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      have h2 : ∑ j : Fin n, (if G.Adj i j then y j else 0) =
          ∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) * y j :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      simpa only [Nat.cast_ofNat, h1, h2] using hi
    · have ho : |∑ i : Fin n, (vertexDeg G i - neighborSum G y i) * boolToReal (z i) -
            ∑ i : Fin n, (vertexDeg G i - neighborSum G y i) * y i| ≤
            (n : ℝ) * Real.sqrt ((3 : ℝ) * (n : ℝ) * Real.log n) := by
        simpa only [badObj, Set.mem_ofPred_eq, not_lt] using hnot.2
      have h1 : ∑ i : Fin n, boolToReal (z i) * (vertexDeg G i - neighborSum G y i) =
          ∑ i : Fin n, (vertexDeg G i - neighborSum G y i) * boolToReal (z i) :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have h2 : maxCutVal G y = ∑ i : Fin n, (vertexDeg G i - neighborSum G y i) * y i := by
        simp only [maxCutVal]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      simpa only [Nat.cast_ofNat, h1, h2] using ho
  have hdeg_i : ∀ i : Fin n, ((roundingPMF y hy).toOuterMeasure (badDeg i)).toReal ≤
      2 / (n : ℝ) ^ 6 := by
    intro i
    simpa only [show 2 * 3 = 6 from rfl, Nat.cast_ofNat] using
      randomized_rounding_linear_tight (f := 3) hn zero_le_one
        (fun j ↦ if G.Adj i j then (1 : ℝ) else 0) y hy (fun j ↦ by split_ifs <;> norm_num)
  have hobj : ((roundingPMF y hy).toOuterMeasure badObj).toReal ≤ 2 / (n : ℝ) ^ 6 := by
    have hcoeff : ∀ i : Fin n, |vertexDeg G i - neighborSum G y i| ≤ (n : ℝ) := fun i ↦ by
      have hm := neighborSum_mem_Icc G hy i
      have hv := vertexDeg_le_card G i
      rw [abs_of_nonneg (sub_nonneg.mpr hm.2)]
      linarith [hm.1]
    simpa only [show 2 * 3 = 6 from rfl, Nat.cast_ofNat] using
      randomized_rounding_linear_tight (f := 3) hn (Nat.cast_nonneg n)
        (fun i ↦ vertexDeg G i - neighborSum G y i) y hy hcoeff
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (roundingPMF y hy).toOuterMeasure (badDeg i) ≠ ⊤ :=
    fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have hunion : (roundingPMF y hy).toOuterMeasure (maxCutRoundGood G y 3)ᶜ ≤
      (∑ i : Fin n, (roundingPMF y hy).toOuterMeasure (badDeg i)) +
        (roundingPMF y hy).toOuterMeasure badObj := by
    refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans ?_)
    gcongr
    exact MeasureTheory.measure_biUnion_finset_le (μ := (roundingPMF y hy).toOuterMeasure)
      Finset.univ badDeg
  have htoReal : ((roundingPMF y hy).toOuterMeasure (maxCutRoundGood G y 3)ᶜ).toReal ≤
      (∑ i : Fin n, ((roundingPMF y hy).toOuterMeasure (badDeg i)).toReal) +
        ((roundingPMF y hy).toOuterMeasure badObj).toReal := by
    have h1 := ENNReal.toReal_le_add hunion (ENNReal.sum_ne_top.mpr hfin)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    rwa [ENNReal.toReal_sum hfin] at h1
  have hbound : ((n : ℝ) + 1) * (2 / (n : ℝ) ^ 6) ≤ 1 / (n : ℝ) ^ 2 := by
    have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hpos6 : (0 : ℝ) < (n : ℝ) ^ 6 := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [show ((n : ℝ) + 1) * (2 / (n : ℝ) ^ 6) = (2 * ((n : ℝ) + 1)) / (n : ℝ) ^ 6 by ring]
    rw [div_le_div_iff₀ hpos6 hpos2]
    nlinarith [sq_nonneg ((n : ℝ) - 2), show (n : ℝ) ^ 6 = (n : ℝ) ^ 2 * (n : ℝ) ^ 4 by ring,
      show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring]
  have hsum_le : ∑ i : Fin n, ((roundingPMF y hy).toOuterMeasure (badDeg i)).toReal ≤
      (n : ℝ) * (2 / (n : ℝ) ^ 6) := by
    calc
      ∑ i : Fin n, ((roundingPMF y hy).toOuterMeasure (badDeg i)).toReal
        ≤ ∑ _i : Fin n, (2 / (n : ℝ) ^ 6) := Finset.sum_le_sum fun i _ ↦ hdeg_i i
      _ = (n : ℝ) * (2 / (n : ℝ) ^ 6) := by simp
  linarith

/-! ### Algorithm `\textsc{LA-PTAS-Cut}` and Theorem `ptas_0` (`main.tex:217-228, 336-352`) -/

/-- Pick an optimal fractional solution of `(LP)` when feasible, or the zero vector otherwise. -/
noncomputable def maxCutLPSolve {n : ℕ} (G : SimpleGraph (Fin n)) (eHat : Fin n → ℝ) (Δ : ℝ) :
    Fin n → ℝ := by
  classical
  exact if h : (maxCutLPFeasible G eHat Δ).Nonempty then
    (exists_maxCutLPOpt G eHat Δ h).choose
  else fun _ ↦ 0

/-- Every coordinate of `maxCutLPSolve G eHat Δ` lies in `[0, 1]`. -/
theorem maxCutLPSolve_mem_Icc {n : ℕ} (G : SimpleGraph (Fin n)) (eHat : Fin n → ℝ) (Δ : ℝ)
    (i : Fin n) : maxCutLPSolve G eHat Δ i ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  simp only [maxCutLPSolve]
  split_ifs with h
  · exact (exists_maxCutLPOpt G eHat Δ h).choose_spec.1.1 i
  · exact ⟨le_rfl, zero_le_one⟩

/-- When `(LP)` is feasible, `maxCutLPSolve` returns an optimal feasible solution. -/
theorem maxCutLPSolve_spec {n : ℕ} (G : SimpleGraph (Fin n)) (eHat : Fin n → ℝ) (Δ : ℝ)
    (hne : (maxCutLPFeasible G eHat Δ).Nonempty) :
    maxCutLPSolve G eHat Δ ∈ maxCutLPFeasible G eHat Δ ∧
      IsMaxOn (maxCutLPObj G eHat) (maxCutLPFeasible G eHat Δ) (maxCutLPSolve G eHat Δ) := by
  classical
  simp only [maxCutLPSolve, dite_eq_left_of_eq_true (eq_true hne)]
  exact (exists_maxCutLPOpt G eHat Δ hne).choose_spec

/-- Pick the cut with maximum value from a family of `m + 1` candidate cuts. -/
noncomputable def bestCutOf {n m : ℕ} (G : SimpleGraph (Fin n))
    (cand : Fin (m + 1) → (Fin n → Bool)) : Fin n → Bool :=
  cand ((Finset.exists_max_image Finset.univ (fun e ↦ maxCutCutVal G (cand e))
    Finset.univ_nonempty).choose)

/-- `bestCutOf` has cut value at least that of every candidate `cand e`. -/
theorem maxCutCutVal_le_bestCutOf {n m : ℕ} (G : SimpleGraph (Fin n))
    (cand : Fin (m + 1) → (Fin n → Bool)) (e : Fin (m + 1)) :
    maxCutCutVal G (cand e) ≤ maxCutCutVal G (bestCutOf G cand) :=
  (Finset.exists_max_image Finset.univ (fun k ↦ maxCutCutVal G (cand k))
    Finset.univ_nonempty).choose_spec.2 e (Finset.mem_univ e)

/-- Rounding stage of `\textsc{LA-PTAS-Cut}` for a fixed sample `S`: for every integer guess
`e ∈ {0, ..., s}` of `error`, solves `(LP)` with tolerance `2 ε' + e / s`, rounds independently,
and outputs the best cut (`main.tex:221-227`). -/
noncomputable def laPtasCutRoundPMF {n s : ℕ} (G : SimpleGraph (Fin n))
    (S : Fin s → Fin n) (aHat : Fin n → Bool) (ε' : ℝ) : PMF (Fin n → Bool) :=
  let eHat : Fin n → ℝ := fun i ↦ sampleNeighborEst G S (vecToReal aHat) i
  let y (e : Fin (s + 1)) : Fin n → ℝ := maxCutLPSolve G eHat (2 * ε' + (e : ℝ) / (s : ℝ))
  let hy (e : Fin (s + 1)) : ∀ i, y e i ∈ Set.Icc (0 : ℝ) 1 :=
    maxCutLPSolve_mem_Icc G eHat (2 * ε' + (e : ℝ) / (s : ℝ))
  (Cslib.Probability.PMF.pi fun e : Fin (s + 1) ↦ roundingPMF (y e) (hy e)).map (bestCutOf G)

/-- Joint distribution of `(sample S, output cut z)` produced by `\textsc{LA-PTAS-Cut}`
(`main.tex:217-228`). -/
noncomputable def laPtasCutPMF {n s : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (aHat : Fin n → Bool) (ε' : ℝ) : PMF ((Fin s → Fin n) × (Fin n → Bool)) :=
  (samplePMF n s).bind fun S ↦ (laPtasCutRoundPMF G S aHat ε').map (S, ·)

/-- **Theorem `ptas_0`** (`main.tex:336-352`): for a `δ`-dense graph `G` on `n ≥ 2` vertices
(`δ > 0`), any `ε > 0`, internal accuracy `ε' = min ε 1 * δ / 64`, sample size
`s ≥ 36 * Real.log n / (min ε' 1 ^ 2 * δ)` (which is `Θ(ln n / (ε³ δ⁴))` for `0 < ε ≤ 1`),
and `n` sufficiently large that the `O(n^{3/2} √(ln n))` rounding term and `O(1)` odd-`n` parity
term fit inside the `ε`-budget (`2 * √(3 n ln n) ≤ min ε 1 * δ * n / 16` and
`32 ≤ min ε 1 * δ * n^2`), `\textsc{LA-PTAS-Cut}` achieves a
`(1 - ε - 8 * error / (δ * s))`-approximation with probability at least `1 - 3 / n^2` against any
optimal cut `a`. -/
theorem laPtasCut_approx {n s : ℕ} [NeZero n] (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) {δ ε : ℝ} (hδ_dense : IsDenseGraph G δ) (hδ : 0 < δ) (hε : 0 < ε)
    (a aHat : Fin n → Bool) (ha_opt : maxCutCutVal G a = maxCutOpt G)
    (hs : 36 * Real.log n / (min (min ε 1 * δ / 64) 1 ^ 2 * δ) ≤ (s : ℝ))
    (hn_round : 2 * Real.sqrt (3 * (n : ℝ) * Real.log n) ≤ min ε 1 * δ * (n : ℝ) / 16)
    (hn_parity : 32 ≤ min ε 1 * δ * (n : ℝ) ^ 2) :
    1 - 3 / (n : ℝ) ^ 2 ≤
      ((laPtasCutPMF (s := s) G aHat (min ε 1 * δ / 64)).toOuterMeasure
        {p | (1 - ε - 8 * predictionError p.1 a aHat / (δ * (s : ℝ))) * maxCutOpt G ≤
              maxCutCutVal G p.2}).toReal := by
  set ε' : ℝ := min ε 1 * δ / 64
  have hε1_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hε'_pos : 0 < ε' := by positivity
  have hδ1 : δ ≤ 1 := (isDenseGraph_mem_Icc hn hδ_dense).2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hs_pos : (0 : ℝ) < s := by
    have : 0 < 36 * Real.log n / (min ε' 1 ^ 2 * δ) := by
      have : 0 < min ε' 1 := lt_min hε'_pos zero_lt_one
      positivity
    exact this.trans_le hs
  let goodOut : Set ((Fin s → Fin n) × (Fin n → Bool)) :=
    {p | (1 - ε - 8 * predictionError p.1 a aHat / (δ * (s : ℝ))) * maxCutOpt G ≤
          maxCutCutVal G p.2}
  have hstep : ∀ S ∈ (samplePMF n s).support, S ∈ maxCutGoodSample G a ε' →
      (((laPtasCutRoundPMF G S aHat ε').map (S, ·)).toOuterMeasure goodOutᶜ).toReal ≤
        1 / (n : ℝ) ^ 2 := by
    intro S _ hSgood
    let eHat : Fin n → ℝ := fun i ↦ sampleNeighborEst G S (vecToReal aHat) i
    let eIdx : Fin (s + 1) := ⟨predictionErrorNat S a aHat,
      Nat.lt_succ_of_le (predictionErrorNat_le S a aHat)⟩
    set Δ : ℝ := 2 * ε' + (eIdx : ℝ) / (s : ℝ)
    have hΔ_eq : Δ = 2 * ε' + predictionError S a aHat / (s : ℝ) := by
      dsimp only [Δ, eIdx]
      rw [predictionError_eq_natCast]
    have ha_feas : vecToReal a ∈ maxCutLPFeasible G eHat Δ := by
      refine ⟨vecToReal_mem_Icc a, fun i ↦ ?_⟩
      rw [hΔ_eq, abs_sub_comm]
      exact maxCutPredEst_bound hSgood i
    have hne : (maxCutLPFeasible G eHat Δ).Nonempty := ⟨vecToReal a, ha_feas⟩
    have hy_spec := maxCutLPSolve_spec G eHat Δ hne
    set y := maxCutLPSolve G eHat Δ
    have hy_Icc : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := maxCutLPSolve_mem_Icc G eHat Δ
    have hlp := maxCutLPOpt_bound G eHat Δ ha_feas hy_spec.1 hy_spec.2
    have hopt_lb := maxCutOpt_ge_balanced hn hδ_dense
    have hratio : ∀ z : Fin n → Bool, z ∈ maxCutRoundGood G y 3 →
        (1 - ε - 8 * predictionError S a aHat / (δ * (s : ℝ))) * maxCutOpt G ≤
          maxCutCutVal G z := by
      intro z hz
      have hround : maxCutVal G y - 2 * (n : ℝ) * Real.sqrt (3 * (n : ℝ) * Real.log n) ≤
          maxCutCutVal G z := by
        simpa only [Nat.cast_ofNat] using maxCutCutVal_ge_of_roundGood G hz
      have hcut_lb : maxCutOpt G -
          (4 * ε' * (n : ℝ) ^ 2 + 2 * (predictionError S a aHat / (s : ℝ)) * (n : ℝ) ^ 2 +
            2 * (n : ℝ) * Real.sqrt (3 * (n : ℝ) * Real.log n)) ≤ maxCutCutVal G z := by
        have : 2 * Δ * (n : ℝ) ^ 2 =
            4 * ε' * (n : ℝ) ^ 2 + 2 * (predictionError S a aHat / (s : ℝ)) * (n : ℝ) ^ 2 := by
          rw [hΔ_eq]; ring
        linarith
      rcases le_or_gt 1 ε with hε1 | hε1
      · have herr0 : 0 ≤ 8 * predictionError S a aHat / (δ * (s : ℝ)) :=
          div_nonneg (mul_nonneg (by norm_num) (predictionError_nonneg S a aHat)) (by positivity)
        have hneg : 1 - ε - 8 * predictionError S a aHat / (δ * (s : ℝ)) ≤ 0 := by linarith
        exact (mul_nonpos_of_nonpos_of_nonneg hneg (maxCutOpt_nonneg G)).trans
          (maxCutCutVal_nonneg G z)
      · have hmin_eq : min ε 1 = ε := min_eq_left hε1.le
        rw [hmin_eq] at hn_round hn_parity
        have hε'_eq : ε' = ε * δ / 64 := by dsimp only [ε']; rw [hmin_eq]
        have herr_le1 : predictionError S a aHat / (s : ℝ) ≤ 1 :=
          predictionError_div_le_one S a aHat
        have hround_n2 : 2 * (n : ℝ) * Real.sqrt (3 * (n : ℝ) * Real.log n) ≤
            ε * δ * (n : ℝ) ^ 2 / 16 := by
          have := mul_le_mul_of_nonneg_left hn_round hn_pos.le
          linarith
        have h34 : 3 * (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) ^ 2 - 1) := by
          have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
          nlinarith
        have hloss_le : 4 * ε' * (n : ℝ) ^ 2 +
            2 * (predictionError S a aHat / (s : ℝ)) * (n : ℝ) ^ 2 +
            2 * (n : ℝ) * Real.sqrt (3 * (n : ℝ) * Real.log n) ≤
            (ε + 8 * predictionError S a aHat / (δ * (s : ℝ))) * (δ * ((n : ℝ) ^ 2 - 1) / 4) := by
          have hrhs : (ε + 8 * predictionError S a aHat / (δ * (s : ℝ))) *
              (δ * ((n : ℝ) ^ 2 - 1) / 4) =
              ε * δ * ((n : ℝ) ^ 2 - 1) / 4 +
              2 * (predictionError S a aHat / (s : ℝ)) * ((n : ℝ) ^ 2 - 1) := by
            field_simp
            ring
          rw [hrhs, hε'_eq]
          nlinarith
        have hcoeff_nonneg : 0 ≤ ε + 8 * predictionError S a aHat / (δ * (s : ℝ)) := by
          have : 0 ≤ predictionError S a aHat := predictionError_nonneg S a aHat
          positivity
        have hloss_opt : 4 * ε' * (n : ℝ) ^ 2 +
            2 * (predictionError S a aHat / (s : ℝ)) * (n : ℝ) ^ 2 +
            2 * (n : ℝ) * Real.sqrt (3 * (n : ℝ) * Real.log n) ≤
            (ε + 8 * predictionError S a aHat / (δ * (s : ℝ))) * maxCutOpt G :=
          hloss_le.trans (mul_le_mul_of_nonneg_left hopt_lb hcoeff_nonneg)
        linarith
    let yFam (e : Fin (s + 1)) : Fin n → ℝ := maxCutLPSolve G eHat (2 * ε' + (e : ℝ) / (s : ℝ))
    let hyFam (e : Fin (s + 1)) : ∀ i, yFam e i ∈ Set.Icc (0 : ℝ) 1 :=
      maxCutLPSolve_mem_Icc G eHat (2 * ε' + (e : ℝ) / (s : ℝ))
    let piRound : PMF (Fin (s + 1) → (Fin n → Bool)) :=
      Cslib.Probability.PMF.pi fun e : Fin (s + 1) ↦ roundingPMF (yFam e) (hyFam e)
    have hmap_eq : (laPtasCutRoundPMF G S aHat ε').map (S, ·) =
        piRound.map (fun cand ↦ (S, bestCutOf G cand)) := by
      rw [laPtasCutRoundPMF, PMF.map_comp]
      rfl
    rw [hmap_eq, PMF.toOuterMeasure_map_apply]
    have hpre_sub : (fun cand ↦ (S, bestCutOf G cand)) ⁻¹' goodOutᶜ ⊆
        (fun cand : Fin (s + 1) → (Fin n → Bool) ↦ cand eIdx) ⁻¹' (maxCutRoundGood G y 3)ᶜ := by
      intro cand hcand hgoodz
      apply hcand
      exact (hratio (cand eIdx) hgoodz).trans (maxCutCutVal_le_bestCutOf G cand eIdx)
    have hmono : piRound.toOuterMeasure ((fun cand ↦ (S, bestCutOf G cand)) ⁻¹' goodOutᶜ) ≤
        (piRound.map (fun cand ↦ cand eIdx)).toOuterMeasure (maxCutRoundGood G y 3)ᶜ := by
      rw [PMF.toOuterMeasure_map_apply]
      exact MeasureTheory.measure_mono hpre_sub
    have hmarg : piRound.map (fun cand ↦ cand eIdx) = roundingPMF y hy_Icc :=
      Cslib.Probability.PMF.pi_map_eval (fun e ↦ roundingPMF (yFam e) (hyFam e)) eIdx
    rw [hmarg] at hmono
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hmono).trans
      (maxCutRoundGood_compl_prob hn G y hy_Icc)
  have hfail := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (samplePMF n s) (fun S ↦ (laPtasCutRoundPMF G S aHat ε').map (S, ·))
    (maxCutGoodSample G a ε') goodOutᶜ (by positivity) hstep
  have hsample := maxCutGoodSample_compl_prob hn G a hδ_dense hδ hε'_pos hs
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (laPtasCutPMF (s := s) G aHat ε') goodOut
  have hfail' : ((laPtasCutPMF (s := s) G aHat ε').toOuterMeasure goodOutᶜ).toReal ≤
      ((samplePMF n s).toOuterMeasure (maxCutGoodSample G a ε')ᶜ).toReal + 1 / (n : ℝ) ^ 2 :=
    hfail
  change 1 - 3 / (n : ℝ) ^ 2 ≤ ((laPtasCutPMF (s := s) G aHat ε').toOuterMeasure goodOut).toReal
  have hsum3 : 2 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 = 3 / (n : ℝ) ^ 2 := by ring
  linarith

/-- Running-time bound for `\textsc{LA-PTAS-Cut}` (`main.tex:351`): solving `(s + 1)` linear
programs with `n` variables and `2 n` constraints (`s ≤ n`) using an LP solver of cost at most
`C_LP * (max vars constrs)^(5/2)` takes time `≤ 12 * C_LP * n^(7/2)` (`O(n^{3.5})`). -/
theorem laPtasCut_runtime {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n)
    (T_LP : ℕ → ℕ → ℝ) {C_LP : ℝ} (hC : 0 ≤ C_LP)
    (hLP : ∀ v c : ℕ, T_LP v c ≤ C_LP * (max v c : ℝ) ^ ((5 : ℝ) / 2)) :
    ((s + 1 : ℕ) : ℝ) * T_LP n (2 * n) ≤ 12 * C_LP * (n : ℝ) ^ ((7 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmax : max (n : ℝ) (2 * (n : ℝ)) = 2 * (n : ℝ) := max_eq_right (by linarith)
  have h2pow : (2 : ℝ) ^ ((5 : ℝ) / 2) ≤ 6 := by
    have hsq : ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 ≤ (6 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((5 : ℝ) / 2)]
  have hLP' : T_LP n (2 * n) ≤ C_LP * (2 * (n : ℝ)) ^ ((5 : ℝ) / 2) := by
    have h0 := hLP n (2 * n)
    rw [Nat.cast_mul, Nat.cast_ofNat, hmax] at h0
    exact h0
  have hstep : T_LP n (2 * n) ≤ 6 * C_LP * (n : ℝ) ^ ((5 : ℝ) / 2) := by
    calc
      T_LP n (2 * n) ≤ C_LP * (2 * (n : ℝ)) ^ ((5 : ℝ) / 2) := hLP'
      _ = C_LP * ((2 : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((5 : ℝ) / 2)) := by
          rw [Real.mul_rpow (by norm_num) hn_pos.le]
      _ ≤ C_LP * (6 * (n : ℝ) ^ ((5 : ℝ) / 2)) := by gcongr
      _ = 6 * C_LP * (n : ℝ) ^ ((5 : ℝ) / 2) := by ring
  have hs1 : ((s + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : s + 1 ≤ 2 * n := by omega
    exact_mod_cast this
  calc
    ((s + 1 : ℕ) : ℝ) * T_LP n (2 * n)
      ≤ (2 * (n : ℝ)) * (6 * C_LP * (n : ℝ) ^ ((5 : ℝ) / 2)) := by
        have hnonneg : 0 ≤ 6 * C_LP * (n : ℝ) ^ ((5 : ℝ) / 2) := by positivity
        rcases le_or_gt 0 (T_LP n (2 * n)) with hT | hT
        · exact mul_le_mul hs1 hstep hT (by positivity)
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hT.le).trans (by positivity)
    _ = 12 * C_LP * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 2)) := by
        rw [Real.rpow_one]; ring
    _ = 12 * C_LP * (n : ℝ) ^ ((7 : ℝ) / 2) := by
        rw [← Real.rpow_add hn_pos]
        norm_num

end Papers.arxiv_2402_02062
