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

public import CslibFrontier.Algorithms.Lean.MaxDicut.GoemansWilliamson
public import Papers.arxiv_2402_02062.Applications
public import Papers.arxiv_2402_02062.MaxCut
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B: `Max-DICUT` and `k`-Densest Subgraph (`arXiv:2402.02062`)

This module formalizes the two graph applications in Appendix B (`\label{appsec:app}`,
`main.tex:694-707, 713-725`) of `arXiv:2402.02062`:

## Main definitions

* `Papers.arxiv_2402_02062.maxDicutPoly`, `Papers.arxiv_2402_02062.maxDicutPIP`,
  `Papers.arxiv_2402_02062.maxDicutVal`, `Papers.arxiv_2402_02062.maxDicutOpt`:
  `Max-DICUT` polynomial integer program (`main.tex:696-700`).
* `Papers.arxiv_2402_02062.densestSubgraphObj`, `Papers.arxiv_2402_02062.cardConstrPoly`,
  `Papers.arxiv_2402_02062.densestSubgraphPIP`, `Papers.arxiv_2402_02062.densestSubgraphVal`,
  `Papers.arxiv_2402_02062.densestSubgraphOpt`: `k`-Densest Subgraph PIP (`main.tex:716-721`).

## Main results

* `Papers.arxiv_2402_02062.maxDicutPoly_not_one_smooth_complete_two`: counterexample showing
  general loopless digraphs allowing antiparallel arcs are `2`-smooth rather than `1`-smooth.
* `Papers.arxiv_2402_02062.isSmooth_maxDicutPoly_oriented`,
  `Papers.arxiv_2402_02062.isSmooth_maxDicutPoly`: `1`-smoothness (oriented) and `2`-smoothness
  (general loopless).
* `Papers.arxiv_2402_02062.maxDicutOpt_complete_three_lt`,
  `Papers.arxiv_2402_02062.maxDicutOpt_ge_balanced`,
  `Papers.arxiv_2402_02062.laPtas_maxDicut_approx`,
  `Papers.arxiv_2402_02062.maxDicutVal_eq_cslibDicutValue`.
* `Papers.arxiv_2402_02062.isSmoothPIP_densestSubgraphPIP`,
  `Papers.arxiv_2402_02062.densestSubgraphOpt_complete_four_lt`,
  `Papers.arxiv_2402_02062.densestSubgraphOpt_ge`,
  `Papers.arxiv_2402_02062.densestSubgraph_repair`,
  `Papers.arxiv_2402_02062.laPtas_densestSubgraph_approx`.
-/

public section

namespace Papers.arxiv_2402_02062

open scoped BigOperators

/-! ### Application 2: `Max-DICUT` (`main.tex:694-707`) -/

/-- Objective polynomial of `Max-DICUT` on a digraph `D`:
`∑_{(u, v) ∈ E} (1 - X u) * X v` (`main.tex:698`). -/
noncomputable def maxDicutPoly {n : ℕ} (D : Digraph (Fin n)) : MvPolynomial (Fin n) ℝ := by
  classical
  exact ∑ u : Fin n, ∑ v : Fin n with D.Adj u v,
    (1 - MvPolynomial.X u) * MvPolynomial.X v

/-- Unconstrained PIP representation of `Max-DICUT`. -/
noncomputable def maxDicutPIP {n : ℕ} (D : Digraph (Fin n)) : PolynomialIntegerProgram n 0 where
  obj := maxDicutPoly D
  constr := Fin.elim0
  lower := Fin.elim0
  upper := Fin.elim0

/-- Directed cut value of a binary vector `a : Fin n → Bool`:
number of arcs `(u, v)` with `a u = false` and `a v = true` (`main.tex:698`). -/
noncomputable def maxDicutVal {n : ℕ} (D : Digraph (Fin n)) (a : Fin n → Bool) : ℝ := by
  classical
  exact ∑ u : Fin n, ∑ v : Fin n with D.Adj u v,
    if a u = false ∧ a v = true then (1 : ℝ) else 0

/-- Optimal `Max-DICUT` value of digraph `D`. -/
noncomputable def maxDicutOpt {n : ℕ} (D : Digraph (Fin n)) : ℝ :=
  (maxDicutPIP D).optValue

/-- `maxDicutOpt D` equals `(maxDicutPIP D).optValue`. -/
theorem maxDicutOpt_eq {n : ℕ} (D : Digraph (Fin n)) :
    maxDicutOpt D = (maxDicutPIP D).optValue := by
  rfl

/-- Every binary vector is feasible for `maxDicutPIP D`. -/
theorem isFeasibleSol_maxDicutPIP {n : ℕ} (D : Digraph (Fin n)) (a : Fin n → Bool) :
    (maxDicutPIP D).IsFeasibleSol a :=
  (PolynomialIntegerProgram.isFeasibleSol_iff _ _).mpr fun j ↦ Fin.elim0 j

/-- `maxDicutPIP D` is always feasible. -/
theorem isFeasible_maxDicutPIP {n : ℕ} (D : Digraph (Fin n)) : (maxDicutPIP D).IsFeasible :=
  (PolynomialIntegerProgram.isFeasible_iff _).mpr ⟨fun _ ↦ false, isFeasibleSol_maxDicutPIP D _⟩

/-- `maxDicutPIP D` agrees with `maxDicutVal D` on every binary assignment. -/
theorem evalObj_maxDicutPIP {n : ℕ} (D : Digraph (Fin n)) (a : Fin n → Bool) :
    (maxDicutPIP D).evalObj a = maxDicutVal D a := by
  classical
  rw [PolynomialIntegerProgram.evalObj_eq, maxDicutPIP, maxDicutPoly, maxDicutVal]
  simp only [map_sum, map_mul, map_sub, map_one, MvPolynomial.eval_X, vecToReal_apply]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  cases a u <;> cases a v <;> norm_num

/-- Equivalence between `maxDicutVal D (fun v ↦ !S v)` and
`Cslib.Algorithms.Lean.MaxDicut.dicutValue` on the finite arc index set `{(u, v) | D.Adj u v}`. -/
theorem maxDicutVal_eq_cslibDicutValue {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (S : Fin n → Bool) :
    maxDicutVal D (fun v ↦ !S v) =
      Cslib.Algorithms.Lean.MaxDicut.dicutValue
        (ι := {p : Fin n × Fin n // D.Adj p.1 p.2}) (fun e ↦ e.1) (fun _ ↦ (1 : ℝ)) S := by
  classical
  unfold maxDicutVal Cslib.Algorithms.Lean.MaxDicut.dicutValue
  dsimp only
  simp_rw [Finset.sum_filter]
  trans ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ D.Adj p.1 p.2),
      if S p.1 = true ∧ S p.2 = false then (1 : ℝ) else 0
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> cases S u <;> cases S v <;> simp_all
  · refine Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ _ p₂ _ h ↦ congrArg Subtype.val h)
      (fun ⟨p, hp⟩ _ ↦ ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩, rfl⟩)
      (fun _ _ ↦ rfl)

/-- Helper: coefficient formula for a single arc `(1 - X u) * X v`. -/
private theorem coeff_arc_poly {n : ℕ} (u v : Fin n) (m : Fin n →₀ ℕ) :
    ((1 - (MvPolynomial.X u : MvPolynomial (Fin n) ℝ)) * MvPolynomial.X v).coeff m =
      (if m = Finsupp.single v 1 then (1 : ℝ) else 0) -
        (if m = Finsupp.single u 1 + Finsupp.single v 1 then (1 : ℝ) else 0) := by
  rw [sub_mul, one_mul, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, MvPolynomial.X, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial]
  have h1 : (Finsupp.single v 1 = m) ↔ (m = Finsupp.single v 1) := eq_comm
  have h2 : (Finsupp.single u 1 + Finsupp.single v 1 = m) ↔
      (m = Finsupp.single u 1 + Finsupp.single v 1) := eq_comm
  simp [h1, h2, sub_eq_add_neg]

/-- Counterexample to the literal `1`-smoothness claim for general directed graphs (`main.tex:696`):
on the complete loopless digraph `D` on `Fin 2` (which has both `(0, 1)` and `(1, 0)`),
`maxDicutPoly D = X 0 + X 1 - 2 X 0 X 1` has degree-`2` coefficient `-2`, so `¬IsSmooth 1 2`. -/
theorem maxDicutPoly_not_one_smooth_complete_two :
    let D : Digraph (Fin 2) := ⟨fun u v ↦ u ≠ v⟩
    IsDenseDigraph D 1 ∧ ¬IsSmooth 1 2 (maxDicutPoly D) := by
  classical
  intro D
  have hdense : IsDenseDigraph D 1 := by
    rw [isDenseDigraph_iff]
    refine ⟨fun v h ↦ h rfl, ?_⟩
    rw [digraphArcCount_eq_card_filter]
    have hcard :
        ((Finset.univ : Finset (Fin 2 × Fin 2)).filter fun p ↦ D.Adj p.1 p.2).card = 2 := by
      decide
    rw [hcard]
    norm_num
  refine ⟨hdense, fun hsm ↦ ?_⟩
  have hbound := ((isSmooth_iff 1 2 (maxDicutPoly D)).mp hsm).2
    (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
  have hdeg : monomialDeg (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) = 2 := by
    rw [monomialDeg_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  rw [hdeg] at hbound
  have hcoeff :
      (maxDicutPoly D).coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) = -2 := by
    unfold maxDicutPoly
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_sum, Finset.sum_filter, coeff_arc_poly, Fin.sum_univ_two]
    have hcomm : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 =
        Finsupp.single 1 1 + Finsupp.single 0 1 := add_comm _ _
    simp [D, hcomm]
    norm_num
  rw [hcoeff] at hbound
  norm_num at hbound

/-- Unified smoothness proof for `maxDicutPoly D`: if every unordered pair `{u, v}` contributes at
most `C_pair` directed arcs (`C_pair = 1` for oriented digraphs, `C_pair = 2` for general loopless
digraphs) and `1 ≤ C_pair`, then `maxDicutPoly D` is `C_pair`-smooth of degree `2`. -/
private theorem isSmooth_maxDicutPoly_gen {n : ℕ} (D : Digraph (Fin n)) (hloop : ∀ v, ¬D.Adj v v)
    {C_pair : ℝ} (hC1 : 1 ≤ C_pair)
    (hpair : ∀ u v : Fin n, u ≠ v →
      (if Classical.dec (D.Adj u v) |>.decide then (1 : ℝ) else 0) +
      (if Classical.dec (D.Adj v u) |>.decide then (1 : ℝ) else 0) ≤ C_pair) :
    IsSmooth C_pair 2 (maxDicutPoly D) := by
  classical
  rw [isSmooth_iff]
  have hdeg : (maxDicutPoly D).totalDegree ≤ 2 := by
    unfold maxDicutPoly
    refine MvPolynomial.totalDegree_finsetSum_le fun u _ ↦
      MvPolynomial.totalDegree_finsetSum_le fun v _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (1 - (MvPolynomial.X u : MvPolynomial (Fin n) ℝ)).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ (MvPolynomial.X u)]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_smul_le _ _).trans (by rw [MvPolynomial.totalDegree_X])
    have h2 : (MvPolynomial.X v : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree_X]
    omega
  refine ⟨hdeg, fun m ↦ ?_⟩
  unfold maxDicutPoly
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum]
  have hrew : (∑ u : Fin n, ∑ v : Fin n with D.Adj u v,
      ((1 - (MvPolynomial.X u : MvPolynomial (Fin n) ℝ)) * MvPolynomial.X v).coeff m) =
      (∑ u : Fin n, ∑ v : Fin n with D.Adj u v, if m = Finsupp.single v 1 then (1 : ℝ) else 0) -
      (∑ u : Fin n, ∑ v : Fin n with D.Adj u v,
        if m = Finsupp.single u 1 + Finsupp.single v 1 then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ coeff_arc_poly u v m
  rw [hrew]
  by_cases h1 : monomialDeg m = 1
  · have hnot2 : ∀ u v : Fin n, m ≠ Finsupp.single u 1 + Finsupp.single v 1 := fun u v h ↦ by
      have : monomialDeg m = 2 := by
        rw [h, monomialDeg_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
      omega
    simp only [hnot2, ↓reduceIte, Finset.sum_const_zero, sub_zero, h1]
    have hnn : 0 ≤ ∑ u : Fin n, ∑ v : Fin n with D.Adj u v,
        if m = Finsupp.single v 1 then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    rw [abs_of_nonneg hnn]
    have hle_n : ∑ u : Fin n, ∑ v : Fin n with D.Adj u v,
        (if m = Finsupp.single v 1 then (1 : ℝ) else 0) ≤ (n : ℝ) := by
      calc
        ∑ u : Fin n, ∑ v : Fin n with D.Adj u v, (if m = Finsupp.single v 1 then (1 : ℝ) else 0)
          ≤ ∑ u : Fin n, ∑ v : Fin n, if m = Finsupp.single v 1 then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by split_ifs <;> norm_num
        _ ≤ ∑ _u : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun _ _ ↦ ?_
            by_cases hex : ∃ v₀ : Fin n, m = Finsupp.single v₀ 1
            · obtain ⟨v₀, rfl⟩ := hex
              rw [Finset.sum_eq_single v₀]
              · simp
              · intro v _ hne
                have hne' : Finsupp.single v₀ (1 : ℕ) ≠ Finsupp.single v 1 := fun h ↦ by
                  have := congrArg (fun f : Fin n →₀ ℕ ↦ f v₀) h
                  simp [Finsupp.single_eq_of_ne hne.symm] at this
                simp [hne']
              · intro h; exact absurd (Finset.mem_univ v₀) h
            · push Not at hex
              simp [hex]
        _ = (n : ℝ) := by simp
    have h1n : (n : ℝ) ≤ C_pair * (n : ℝ) ^ (2 - 1) := by
      simp only [Nat.reduceSub, pow_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact hle_n.trans h1n
  · have hnot1 : ∀ v : Fin n, m ≠ Finsupp.single v 1 := fun v h ↦ by
      have : monomialDeg m = 1 := by
        rw [h, monomialDeg_eq, Finsupp.sum_single_index rfl]
      exact h1 this
    simp only [hnot1, ↓reduceIte, Finset.sum_const_zero, zero_sub, abs_neg]
    by_cases h2 : monomialDeg m = 2
    · rw [h2, Nat.sub_self, pow_zero, mul_one]
      have hnn : 0 ≤ ∑ u : Fin n, ∑ v : Fin n with D.Adj u v,
          if m = Finsupp.single u 1 + Finsupp.single v 1 then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      rw [abs_of_nonneg hnn]
      by_cases hex : ∃ u₀ v₀ : Fin n, u₀ ≠ v₀ ∧ m = Finsupp.single u₀ 1 + Finsupp.single v₀ 1
      · obtain ⟨u₀, v₀, huv0, rfl⟩ := hex
        have hle_ind : ∀ u v : Fin n, u ≠ v →
            (if Finsupp.single u₀ 1 + Finsupp.single v₀ 1 =
                Finsupp.single u 1 + Finsupp.single v 1 then (1 : ℝ) else 0) ≤
              if (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀) then 1 else 0 := by
          intro u v huv
          split_ifs with heq hpair'
          · exact le_rfl
          · exfalso
            have heval := fun x : Fin n ↦ congrArg (fun f : Fin n →₀ ℕ ↦ f x) heq
            by_cases hu1 : u = u₀
            · subst hu1
              by_cases hv1 : v = v₀
              · exact hpair' (Or.inl ⟨rfl, hv1⟩)
              · have := heval v
                simp [Finsupp.single_eq_of_ne huv.symm, Finsupp.single_eq_of_ne hv1] at this
            · by_cases hu2 : u = v₀
              · subst hu2
                by_cases hv2 : v = u₀
                · exact hpair' (Or.inr ⟨rfl, hv2⟩)
                · have := heval v
                  simp [Finsupp.single_eq_of_ne huv.symm, Finsupp.single_eq_of_ne hv2] at this
              · have := heval u
                simp [Finsupp.single_eq_of_ne hu1, Finsupp.single_eq_of_ne hu2,
                  Finsupp.single_eq_of_ne huv] at this
          · norm_num
          · exact le_rfl
        have hp_uv : (if D.Adj u₀ v₀ then (1 : ℝ) else 0) +
            (if D.Adj v₀ u₀ then (1 : ℝ) else 0) ≤ C_pair := by
          have h := hpair u₀ v₀ huv0
          by_cases h1' : D.Adj u₀ v₀ <;> by_cases h2' : D.Adj v₀ u₀ <;> simp_all
        calc
          ∑ u : Fin n, ∑ v : Fin n with D.Adj u v,
              (if Finsupp.single u₀ 1 + Finsupp.single v₀ 1 =
                  Finsupp.single u 1 + Finsupp.single v 1 then (1 : ℝ) else 0)
            ≤ ∑ u : Fin n, ∑ v : Fin n,
                if D.Adj u v ∧ ((u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀)) then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun v _ ↦ ?_
              by_cases hadj : D.Adj u v
              · have huv : u ≠ v := fun h ↦ hloop u (h ▸ hadj)
                have hle := hle_ind u v huv
                simp only [hadj, true_and, ↓reduceIte]
                exact hle
              · simp [hadj]
          _ = (if D.Adj u₀ v₀ then (1 : ℝ) else 0) + (if D.Adj v₀ u₀ then (1 : ℝ) else 0) := by
              rw [← Fintype.sum_prod_type']
              have hsub : ∀ p : Fin n × Fin n, p ∉ ({(u₀, v₀), (v₀, u₀)} : Finset _) →
                  (if D.Adj p.1 p.2 ∧ ((p.1 = u₀ ∧ p.2 = v₀) ∨ (p.1 = v₀ ∧ p.2 = u₀))
                    then (1 : ℝ) else 0) = 0 := by
                intro ⟨x, y⟩ hp
                simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hp
                simp [hp.1, hp.2]
              rw [← Finset.sum_subset (Finset.subset_univ {(u₀, v₀), (v₀, u₀)})
                fun p _ hp ↦ hsub p hp, Finset.sum_pair (fun h ↦ huv0 (Prod.mk.inj h).1)]
              simp
          _ ≤ C_pair := hp_uv
      · push Not at hex
        have hzero : ∑ u : Fin n, ∑ v : Fin n with D.Adj u v,
            (if m = Finsupp.single u 1 + Finsupp.single v 1 then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v hv ↦ ?_
          have huv : u ≠ v := fun h ↦ hloop u (h ▸ (Finset.mem_filter.mp hv).2)
          simp [hex u v huv]
        rw [hzero]
        linarith
    · have hnot2 : ∀ u v : Fin n, m ≠ Finsupp.single u 1 + Finsupp.single v 1 := fun u v h ↦ by
        have : monomialDeg m = 2 := by
          rw [h, monomialDeg_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
        exact h2 this
      simp only [hnot2, ↓reduceIte, Finset.sum_const_zero, abs_zero]
      positivity

/-- For oriented (asymmetric) digraphs, `maxDicutPoly D` is `1`-smooth of degree `2`
(`main.tex:696`). -/
theorem isSmooth_maxDicutPoly_oriented {n : ℕ} (D : Digraph (Fin n))
    (hasym : ∀ u v, D.Adj u v → ¬D.Adj v u) :
    IsSmooth 1 2 (maxDicutPoly D) :=
  isSmooth_maxDicutPoly_gen D (fun v h ↦ hasym v v h h) le_rfl fun u v _ ↦ by
    by_cases h1 : D.Adj u v
    · have h2 : ¬D.Adj v u := hasym u v h1
      simp [h1, h2]
    · by_cases h2 : D.Adj v u <;> simp [h1, h2]

/-- For general loopless directed graphs (allowing antiparallel arcs), `maxDicutPoly D` is
`2`-smooth of degree `2`. -/
theorem isSmooth_maxDicutPoly {n : ℕ} (D : Digraph (Fin n)) (hloop : ∀ v, ¬D.Adj v v) :
    IsSmooth 2 2 (maxDicutPoly D) :=
  isSmooth_maxDicutPoly_gen D hloop (by norm_num) fun u v _ ↦ by
    by_cases h1 : D.Adj u v <;> by_cases h2 : D.Adj v u <;> simp [h1, h2] ; norm_num

/-- Counterexample to `|OPT| ≥ δ n^2 / 4` (`main.tex:701`) for odd `n`:
on the complete loopless digraph on `Fin 3`, `δ = 1` yet `maxDicutOpt D = 2 < 9 / 4`. -/
theorem maxDicutOpt_complete_three_lt :
    let D : Digraph (Fin 3) := ⟨fun u v ↦ u ≠ v⟩
    IsDenseDigraph D 1 ∧ maxDicutOpt D < 1 * (3 : ℝ) ^ 2 / 4 := by
  classical
  intro D
  have hdense : IsDenseDigraph D 1 := by
    rw [isDenseDigraph_iff]
    refine ⟨fun v h ↦ h rfl, ?_⟩
    rw [digraphArcCount_eq_card_filter]
    have hcard :
        ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p ↦ D.Adj p.1 p.2).card = 6 := by
      decide
    rw [hcard]
    norm_num
  refine ⟨hdense, ?_⟩
  obtain ⟨a, _, ha⟩ := (maxDicutPIP D).exists_optSol (isFeasible_maxDicutPIP D)
  rw [maxDicutOpt, ← ha, evalObj_maxDicutPIP]
  have hle2 : maxDicutVal D a ≤ 2 := by
    unfold maxDicutVal
    simp only [Finset.sum_filter, Fin.sum_univ_three]
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> norm_num [D]
  linarith

/-- Exact balanced-cut averaging lower bound for `Max-DICUT` on any loopless `δ`-dense digraph
on `n ≥ 2` vertices: `|OPT| ≥ δ (n^2 - 1) / 4` (`main.tex:701`). -/
theorem maxDicutOpt_ge_balanced {n : ℕ} (hn : 2 ≤ n) (D : Digraph (Fin n)) {δ : ℝ}
    (hδ : IsDenseDigraph D δ) :
    δ * ((n : ℝ) ^ 2 - 1) / 4 ≤ maxDicutOpt D := by
  classical
  set m : ℕ := n / 2
  have hm : 1 ≤ m := by omega
  have hmn : m < n := by omega
  let cuts := (Finset.univ : Finset (Fin n)).powersetCard m
  have hcuts_card : cuts.card = n.choose m := by simp [cuts]
  have hcuts_pos : 0 < cuts.card := by rw [hcuts_card]; exact Nat.choose_pos (by omega)
  have hsum_le : ∑ T ∈ cuts, maxDicutVal D (fun v ↦ decide (v ∈ T)) ≤
      (cuts.card : ℝ) * maxDicutOpt D := by
    calc
      ∑ T ∈ cuts, maxDicutVal D (fun v ↦ decide (v ∈ T))
        ≤ ∑ _T ∈ cuts, maxDicutOpt D := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          rw [← evalObj_maxDicutPIP]
          exact (maxDicutPIP D).evalObj_le_optValue (isFeasibleSol_maxDicutPIP D _)
      _ = (cuts.card : ℝ) * maxDicutOpt D := by simp
  have hsum_eq : ∑ T ∈ cuts, maxDicutVal D (fun v ↦ decide (v ∈ T)) =
      (((n - 2).choose (m - 1) : ℕ) : ℝ) * (digraphArcCount D : ℝ) := by
    have hrew : ∀ T : Finset (Fin n),
        maxDicutVal D (fun v ↦ decide (v ∈ T)) =
          ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ D.Adj p.1 p.2),
            if p.1 ∉ T ∧ p.2 ∈ T then (1 : ℝ) else 0 := by
      intro T
      unfold maxDicutVal
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp_all
    simp_rw [hrew]
    rw [Finset.sum_comm, digraphArcCount_eq_card_filter]
    have heach : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ D.Adj p.1 p.2),
        (∑ T ∈ cuts, if p.1 ∉ T ∧ p.2 ∈ T then (1 : ℝ) else 0) =
          (((n - 2).choose (m - 1) : ℕ) : ℝ) := by
      intro ⟨u, v⟩ hp
      have huv : u ≠ v := fun h ↦ ((isDenseDigraph_iff D δ).mp hδ).1 u
        (h ▸ (Finset.mem_filter.mp hp).2)
      let base := ((Finset.univ : Finset (Fin n)).erase u).erase v
      have hbase_card : base.card = n - 2 := by
        have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hbij : (cuts.filter fun T ↦ u ∉ T ∧ v ∈ T).card = (base.powersetCard (m - 1)).card := by
        refine Finset.card_bij (fun T _ ↦ T.erase v) ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
          rw [Finset.mem_powersetCard]
          refine ⟨fun x hx ↦ ?_, ?_⟩
          · have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
            have hxT : x ∈ T := (Finset.mem_erase.mp hx).2
            have hxu : x ≠ u := fun h ↦ hT.2.1 (h ▸ hxT)
            exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩
          · rw [Finset.card_erase_of_mem hT.2.2, hT.1.2]
        · intro T₁ hT₁ T₂ hT₂ heq
          rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2.2,
            ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2.2, heq]
        · intro S hS
          rw [Finset.mem_powersetCard] at hS
          have huS : u ∉ S := fun h ↦ by have := hS.1 h; simp [base] at this
          have hvS : v ∉ S := fun h ↦ by have := hS.1 h; simp [base] at this
          refine ⟨insert v S, ?_, Finset.erase_insert hvS⟩
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, by simp [huv, huS], Finset.mem_insert_self v S⟩
          rw [Finset.card_insert_of_notMem hvS, hS.2]
          omega
      rw [Finset.sum_boole, hbij, Finset.card_powersetCard, hbase_card]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcomb_nat : n * (n - 1) * (n - 2).choose (m - 1) = m * (n - m) * n.choose m := by
    have h1 : n * (n - 1).choose (m - 1) = m * n.choose m := by
      obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [hn', hm']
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
      n * (n - 1) * (n - 2).choose (m - 1) = n * ((n - 1) * (n - 2).choose (m - 1)) := by ring
      _ = n * ((n - m) * (n - 1).choose (m - 1)) := by rw [h2]
      _ = (n - m) * (n * (n - 1).choose (m - 1)) := by ring
      _ = (n - m) * (m * n.choose m) := by rw [h1]
      _ = m * (n - m) * n.choose m := by ring
  have h1n : (1 : ℕ) ≤ n := by omega
  have hmn_le : m ≤ n := by omega
  have hcomb : ((n : ℝ) * ((n : ℝ) - 1)) * (((n - 2).choose (m - 1) : ℕ) : ℝ) =
      ((m : ℝ) * ((n : ℝ) - (m : ℝ))) * (cuts.card : ℝ) := by
    rw [hcuts_card]
    have hcast : ((n * (n - 1) * (n - 2).choose (m - 1) : ℕ) : ℝ) =
        ((m * (n - m) * n.choose m : ℕ) : ℝ) := congrArg Nat.cast hcomb_nat
    push_cast [Nat.cast_sub h1n, Nat.cast_sub hmn_le] at hcast ⊢
    exact hcast
  have harcs := digraphArcCount_eq_of_isDenseDigraph hn hδ
  have hδ0 : 0 ≤ δ := (isDenseDigraph_mem_Icc hn hδ).1
  have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    nlinarith
  have hcuts_posR : (0 : ℝ) < cuts.card := Nat.cast_pos.mpr hcuts_pos
  have hopt_m : δ * ((m : ℝ) * ((n : ℝ) - (m : ℝ))) ≤ maxDicutOpt D := by
    have hmul := mul_le_mul_of_nonneg_left (hsum_eq ▸ hsum_le) hden_pos.le
    have hcalc : (n : ℝ) * ((n : ℝ) - 1) *
        ((((n - 2).choose (m - 1) : ℕ) : ℝ) * (digraphArcCount D : ℝ)) =
        (cuts.card : ℝ) * (δ * ((m : ℝ) * ((n : ℝ) - (m : ℝ))) * ((n : ℝ) * ((n : ℝ) - 1))) := by
      have h1 := congrArg (· * (digraphArcCount D : ℝ)) hcomb
      rw [harcs] at h1 ⊢
      linarith
    have hden_cuts : 0 < (cuts.card : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) := mul_pos hcuts_posR hden_pos
    nlinarith
  have hprod : ((n : ℝ) ^ 2 - 1) / 4 ≤ (m : ℝ) * ((n : ℝ) - (m : ℝ)) := by
    dsimp only [m]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 2 * k / 2 = k := by omega
      rw [hk]; push_cast; nlinarith
    · have hk : (2 * k + 1) / 2 = k := by omega
      rw [hk]; push_cast; nlinarith
  have hmul := mul_le_mul_of_nonneg_left hprod hδ0
  linarith

/-- Multiplicative `\textsc{LA-PTAS}` guarantee for `Max-DICUT` (`main.tex:701-706`):
works uniformly for both oriented digraphs (`c = 1`, giving the exact constant `32 e` of
`main.tex:704`) and general loopless digraphs (`c = 2`, giving `64 e`). -/
theorem laPtas_maxDicut_approx {n s f T : ℕ} [NeZero n] (hn : 2 ≤ n) (hf : 1 ≤ f) (hs1 : 1 ≤ s)
    (D : Digraph (Fin n)) {c δ ε β : ℝ} (hc : 0 ≤ c) (hsm : IsSmooth c 2 (maxDicutPoly D))
    (hδ_dense : IsDenseDigraph D δ) (hδ : 0 < δ) (hε : 0 < ε)
    (a aHat : Fin n → Bool) (ha_opt : maxDicutVal D a = maxDicutOpt D)
    (hβ1 : 1 ≤ β) (hβc : 2 * c * Real.exp 1 ≤ β)
    (hf_bound : 2 * ((0 : ℝ) + 1) * ((n : ℝ) + 4) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (f + 1))
    (hs : 6 * ((f : ℝ) + 1) * (2 : ℝ) * β * Real.log n /
      min (laPtasEps c (δ * ε / 8) 2) (laPtasEps c (δ * ε / 8) 2 ^ 2) ≤ (s : ℝ))
    (hT : 4 * c * Real.exp 1 * (n : ℝ) ^ 2 / (2 : ℝ) ^ T ≤ (δ * ε / 8) * (n : ℝ) ^ 2 / 4)
    (hn_round : (2 * c * Real.exp 1 * Real.sqrt f) * (2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / 2) *
      Real.sqrt (Real.log n) ≤ (δ * ε / 8) * (n : ℝ) ^ 2 / 4)
    (hn_parity : 128 * c * Real.exp 1 ≤ ε * δ * (n : ℝ) ^ 2) :
    (1 : ℝ) / 2 ≤
      ((laPtasPMF (s := s) (maxDicutPIP D) c (laPtasEps c (δ * ε / 8) 2) 2 T f aHat).toOuterMeasure
        {q | (1 - ε - 32 * c * Real.exp 1 * (predictionError q.1 a aHat / (δ * (s : ℝ)))) *
              maxDicutOpt D ≤ maxDicutVal D q.2}).toReal := by
  have hε_pip : 0 < δ * ε / 8 := by positivity
  have hbase := laPtas_approx hn hf hs1 hc hβ1 hβc hε_pip (maxDicutPIP D)
    ((isSmoothPIP_iff c 2 (maxDicutPIP D)).mpr ⟨hsm, fun j ↦ Fin.elim0 j⟩) a aHat
    (isFeasibleSol_maxDicutPIP D a) (by rw [evalObj_maxDicutPIP]; exact ha_opt)
    (by simpa using hf_bound) hs hT hn_round
  have hopt_lb : δ * ((n : ℝ) ^ 2 - 1) / 4 ≤ (maxDicutPIP D).optValue :=
    maxDicutOpt_ge_balanced hn D hδ_dense
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  refine hbase.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun q hq ↦ ?_))
  have hq1 := hq.1
  rw [evalObj_maxDicutPIP] at hq1
  change (maxDicutPIP D).optValue - _ ≤ maxDicutVal D q.2 at hq1
  change (1 - ε - 32 * c * Real.exp 1 * (predictionError q.1 a aHat / (δ * (s : ℝ)))) *
    (maxDicutPIP D).optValue ≤ maxDicutVal D q.2
  have herr_nn : 0 ≤ predictionError q.1 a aHat := predictionError_nonneg q.1 a aHat
  have herr_le1 : predictionError q.1 a aHat / (s : ℝ) ≤ 1 := predictionError_div_le_one q.1 a aHat
  have hcoeff_nn : 0 ≤ ε + 32 * c * Real.exp 1 * (predictionError q.1 a aHat / (δ * (s : ℝ))) := by
    positivity
  have hloss_le : (δ * ε / 8 + 4 * c * Real.exp 1 * (2 : ℝ) * ((2 : ℝ) - 1) *
      (predictionError q.1 a aHat / (s : ℝ))) * (n : ℝ) ^ 2 ≤
      (ε + 32 * c * Real.exp 1 * (predictionError q.1 a aHat / (δ * (s : ℝ)))) *
        (δ * ((n : ℝ) ^ 2 - 1) / 4) := by
    have hrhs : (ε + 32 * c * Real.exp 1 * (predictionError q.1 a aHat / (δ * (s : ℝ)))) *
        (δ * ((n : ℝ) ^ 2 - 1) / 4) =
        ε * δ * ((n : ℝ) ^ 2 - 1) / 4 +
        8 * c * Real.exp 1 * (predictionError q.1 a aHat / (s : ℝ)) * ((n : ℝ) ^ 2 - 1) := by
      field_simp
      ring
    rw [hrhs]
    have h1 : 8 * c * Real.exp 1 * (predictionError q.1 a aHat / (s : ℝ)) ≤ 8 * c * Real.exp 1 := by
      have hmul := mul_le_mul_of_nonneg_left herr_le1 (show 0 ≤ 8 * c * Real.exp 1 by positivity)
      linarith
    have hε_le : ε * δ / 4 ≤ ε * δ * (n : ℝ) ^ 2 / 16 := by
      have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
      have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_pos hε hδ]
    linarith
  have hloss_opt := hloss_le.trans (mul_le_mul_of_nonneg_left hopt_lb hcoeff_nn)
  linarith

/-! ### Application 4: `k`-Densest Subgraph (`main.tex:713-725`) -/

/-- Objective polynomial of `k`-Densest Subgraph: `∑_{{u, v} ∈ E} X u * X v` (`main.tex:718`). -/
noncomputable def densestSubgraphObj {n : ℕ} (G : SimpleGraph (Fin n)) :
    MvPolynomial (Fin n) ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset,
    MvPolynomial.X (edgeEndpoints e).1 * MvPolynomial.X (edgeEndpoints e).2

/-- Linear cardinality polynomial `∑_i X i` (`main.tex:719`). -/
noncomputable def cardConstrPoly (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.X i

/-- PIP representation of `k`-Densest Subgraph (`main.tex:718-720`). -/
noncomputable def densestSubgraphPIP {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    PolynomialIntegerProgram n 1 where
  obj := densestSubgraphObj G
  constr := fun _ ↦ cardConstrPoly n
  lower := fun _ ↦ (k : ℝ)
  upper := fun _ ↦ (k : ℝ)

/-- Number of edges induced by the vertex subset `{i | a i = true}`. -/
noncomputable def densestSubgraphVal {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Bool) : ℝ := by
  classical
  exact ((G.edgeFinset.filter fun e ↦
    a (edgeEndpoints e).1 = true ∧ a (edgeEndpoints e).2 = true).card : ℝ)

/-- Optimal `k`-Densest Subgraph value of `G`. -/
noncomputable def densestSubgraphOpt {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  (densestSubgraphPIP G k).optValue

/-- `densestSubgraphOpt G k` equals `(densestSubgraphPIP G k).optValue`. -/
theorem densestSubgraphOpt_eq {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    densestSubgraphOpt G k = (densestSubgraphPIP G k).optValue := by
  rfl

/-- `densestSubgraphPIP G k` agrees with `densestSubgraphVal G` on binary vectors. -/
theorem evalObj_densestSubgraphPIP {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (a : Fin n → Bool) :
    (densestSubgraphPIP G k).evalObj a = densestSubgraphVal G a := by
  classical
  rw [PolynomialIntegerProgram.evalObj_eq, densestSubgraphPIP, densestSubgraphObj,
    densestSubgraphVal, map_sum, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [map_mul, MvPolynomial.eval_X, vecToReal_apply]
  cases a (edgeEndpoints e).1 <;> cases a (edgeEndpoints e).2 <;> norm_num

/-- `cardConstrPoly n` evaluates on `vecToReal a` to the number of `true` entries of `a`. -/
theorem eval_cardConstrPoly {n : ℕ} (a : Fin n → Bool) :
    MvPolynomial.eval (vecToReal a) (cardConstrPoly n) =
      ((Finset.univ.filter fun i : Fin n ↦ a i = true).card : ℝ) := by
  rw [cardConstrPoly, map_sum, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [MvPolynomial.eval_X, vecToReal_apply]
  cases a i <;> simp

/-- Feasibility characterization for `densestSubgraphPIP G k`: `a` selects exactly `k` vertices. -/
theorem isFeasibleSol_densestSubgraphPIP_iff {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (a : Fin n → Bool) :
    (densestSubgraphPIP G k).IsFeasibleSol a ↔
      (Finset.univ.filter fun i : Fin n ↦ a i = true).card = k := by
  rw [PolynomialIntegerProgram.isFeasibleSol_iff]
  simp only [densestSubgraphPIP, Fin.forall_fin_one, eval_cardConstrPoly]
  exact ⟨fun ⟨h1, h2⟩ ↦ Nat.cast_injective (le_antisymm h2 h1),
    fun h ↦ by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩

/-- `densestSubgraphPIP G k` is feasible whenever `k ≤ n`. -/
theorem isFeasible_densestSubgraphPIP {n : ℕ} (G : SimpleGraph (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (densestSubgraphPIP G k).IsFeasible := by
  rw [PolynomialIntegerProgram.isFeasible_iff]
  refine ⟨fun i ↦ decide (i.val < k), ?_⟩
  rw [isFeasibleSol_densestSubgraphPIP_iff]
  have hbij : (Finset.univ.filter fun i : Fin n ↦ decide (i.val < k) = true).card =
      (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, of_decide_eq_true (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := k)) h))
      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt], rfl⟩)
  simpa using hbij

/-- Degree and linear-coefficient bound of `cardConstrPoly n`:
`totalDegree ≤ 1` and `linCoeffMax (cardConstrPoly n) ≤ 1`. -/
theorem cardConstrPoly_deg_and_linCoeffMax (n : ℕ) :
    (cardConstrPoly n).totalDegree ≤ 1 ∧ linCoeffMax (cardConstrPoly n) ≤ 1 := by
  refine ⟨?_, ?_⟩
  · unfold cardConstrPoly
    exact MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ by rw [MvPolynomial.totalDegree_X]
  · rw [linCoeffMax_le_iff]
    refine ⟨zero_le_one, fun i ↦ ?_⟩
    rw [coeff_decompTerm]
    simp only [Finsupp.support_zero, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      ↓reduceIte, zero_add, cardConstrPoly, MvPolynomial.coeff_sum]
    have hsum : ∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ).coeff
        (Finsupp.single i 1) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [MvPolynomial.coeff_X]
      · intro j _ hji
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := fun h ↦ by
          have := congrArg (fun f : Fin n →₀ ℕ ↦ f j) h
          simp [Finsupp.single_eq_of_ne hji] at this
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum, abs_one]

/-- `densestSubgraphPIP G k` is a `1`-smooth degree-`2` PIP (`n ≥ 1`) (`main.tex:716-720`). -/
theorem isSmoothPIP_densestSubgraphPIP {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (k : ℕ) :
    IsSmoothPIP 1 2 (densestSubgraphPIP G k) := by
  classical
  rw [isSmoothPIP_iff]
  refine ⟨?_, fun _ ↦ ?_⟩
  · rw [isSmooth_iff]
    change (densestSubgraphObj G).totalDegree ≤ 2 ∧
      ∀ m : Fin n →₀ ℕ, |(densestSubgraphObj G).coeff m| ≤ 1 * (n : ℝ) ^ (2 - monomialDeg m)
    refine ⟨?_, fun m ↦ ?_⟩
    · unfold densestSubgraphObj
      refine MvPolynomial.totalDegree_finsetSum_le fun e _ ↦ ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    · unfold densestSubgraphObj
      rw [MvPolynomial.coeff_sum]
      have hterm : ∀ e ∈ G.edgeFinset,
          (MvPolynomial.X (edgeEndpoints e).1 * MvPolynomial.X (edgeEndpoints e).2 :
            MvPolynomial (Fin n) ℝ).coeff m =
          if Finsupp.single (edgeEndpoints e).1 1 + Finsupp.single (edgeEndpoints e).2 1 = m
          then (1 : ℝ) else 0 := fun e _ ↦ by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
          MvPolynomial.coeff_monomial]
      rw [Finset.sum_congr rfl hterm]
      by_cases h2 : monomialDeg m = 2
      · rw [h2, Nat.sub_self, pow_zero, mul_one]
        have hnn : 0 ≤ ∑ e ∈ G.edgeFinset,
            if Finsupp.single (edgeEndpoints e).1 1 + Finsupp.single (edgeEndpoints e).2 1 = m
            then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        rw [abs_of_nonneg hnn]
        by_cases hex : ∃ e₀ ∈ G.edgeFinset,
            Finsupp.single (edgeEndpoints e₀).1 1 + Finsupp.single (edgeEndpoints e₀).2 1 = m
        · obtain ⟨e₀, he₀, hm_eq⟩ := hex
          rw [Finset.sum_eq_single e₀]
          · simp [hm_eq]
          · intro e he hne
            have hneq : Finsupp.single (edgeEndpoints e).1 1 +
                Finsupp.single (edgeEndpoints e).2 1 ≠ m := by
              intro h
              apply hne
              have heq_f : Finsupp.single (edgeEndpoints e).1 1 +
                  Finsupp.single (edgeEndpoints e).2 1 =
                  Finsupp.single (edgeEndpoints e₀).1 1 +
                  Finsupp.single (edgeEndpoints e₀).2 1 := h.trans hm_eq.symm
              have hout1 := mk_edgeEndpoints e
              have hout0 := mk_edgeEndpoints e₀
              have hadj_e : G.Adj (edgeEndpoints e).1 (edgeEndpoints e).2 := by
                have hm : s((edgeEndpoints e).1, (edgeEndpoints e).2) ∈ G.edgeSet := by
                  rw [hout1]; exact SimpleGraph.mem_edgeFinset.mp he
                exact hm
              have hadj_e0 : G.Adj (edgeEndpoints e₀).1 (edgeEndpoints e₀).2 := by
                have hm : s((edgeEndpoints e₀).1, (edgeEndpoints e₀).2) ∈ G.edgeSet := by
                  rw [hout0]; exact SimpleGraph.mem_edgeFinset.mp he₀
                exact hm
              have hne_e : (edgeEndpoints e).1 ≠ (edgeEndpoints e).2 := G.ne_of_adj hadj_e
              have heval := fun x : Fin n ↦ congrArg (fun f : Fin n →₀ ℕ ↦ f x) heq_f
              have h1 := heval (edgeEndpoints e).1
              have h2 := heval (edgeEndpoints e).2
              rw [← hout1, ← hout0, Sym2.eq_iff]
              by_cases ha : (edgeEndpoints e).1 = (edgeEndpoints e₀).1
              · by_cases hb : (edgeEndpoints e).2 = (edgeEndpoints e₀).2
                · exact Or.inl ⟨ha, hb⟩
                · simp [ha, Finsupp.single_eq_of_ne hb] at h2
              · by_cases ha2 : (edgeEndpoints e).1 = (edgeEndpoints e₀).2
                · by_cases hb2 : (edgeEndpoints e).2 = (edgeEndpoints e₀).1
                  · exact Or.inr ⟨ha2, hb2⟩
                  · simp [ha2, Finsupp.single_eq_of_ne hb2] at h2
                · simp [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne ha2,
                    Finsupp.single_eq_of_ne hne_e] at h1
            simp [hneq]
          · intro h; exact absurd he₀ h
        · push Not at hex
          have h0 : ∑ e ∈ G.edgeFinset,
              (if Finsupp.single (edgeEndpoints e).1 1 + Finsupp.single (edgeEndpoints e).2 1 = m
              then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun e he ↦ by simp [hex e he]
          rw [h0]
          norm_num
      · have h0 : ∑ e ∈ G.edgeFinset,
            (if Finsupp.single (edgeEndpoints e).1 1 + Finsupp.single (edgeEndpoints e).2 1 = m
            then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          have hne : Finsupp.single (edgeEndpoints e).1 1 +
              Finsupp.single (edgeEndpoints e).2 1 ≠ m := fun h ↦ by
            have : monomialDeg m = 2 := by
              rw [← h, monomialDeg_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
            exact h2 this
          simp [hne]
        rw [h0, abs_zero]
        positivity
  · rw [isSmooth_iff]
    change (cardConstrPoly n).totalDegree ≤ 2 ∧
      ∀ m : Fin n →₀ ℕ, |(cardConstrPoly n).coeff m| ≤ 1 * (n : ℝ) ^ (2 - monomialDeg m)
    refine ⟨(cardConstrPoly_deg_and_linCoeffMax n).1.trans (by omega), fun m ↦ ?_⟩
    rw [cardConstrPoly, MvPolynomial.coeff_sum]
    by_cases h1 : monomialDeg m = 1
    · rw [h1, show 2 - 1 = 1 by norm_num, pow_one, one_mul]
      have hle1 : |∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).coeff m| ≤ 1 := by
        by_cases hex : ∃ i₀ : Fin n, m = Finsupp.single i₀ 1
        · obtain ⟨i₀, rfl⟩ := hex
          rw [Finset.sum_eq_single i₀]
          · simp [MvPolynomial.coeff_X]
          · intro j _ hne
            rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
            have hne' : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i₀ 1 := fun h ↦ by
              have := congrArg (fun f : Fin n →₀ ℕ ↦ f j) h
              simp [Finsupp.single_eq_of_ne hne] at this
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ i₀) h
        · push Not at hex
          have h0 : ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).coeff m = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
            simp [Ne.symm (hex i)]
          rw [h0, abs_zero]
          exact zero_le_one
      exact hle1.trans (by exact_mod_cast hn)
    · have h0 : ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).coeff m = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single i (1 : ℕ) ≠ m := fun h ↦ by
          have : monomialDeg m = 1 := by rw [← h, monomialDeg_eq, Finsupp.sum_single_index rfl]
          exact h1 this
        simp [hne]
      rw [h0, abs_zero]
      positivity

/-- Counterexample to the literal `|OPT| ≥ γ^2 δ n^2 / 2` bound (`main.tex:716`):
on `K_4` (`δ = 1`) with `k = 2` (`γ = 1/2`), every `2`-vertex subgraph has `1` edge, so
`densestSubgraphOpt (⊤ : SimpleGraph (Fin 4)) 2 = 1 < 2 = (1/2)^2 * 1 * 4^2 / 2`. -/
theorem densestSubgraphOpt_complete_four_lt :
    IsDenseGraph (⊤ : SimpleGraph (Fin 4)) 1 ∧
      (1 / 2 : ℝ) * 4 ≤ 2 ∧
      densestSubgraphOpt (⊤ : SimpleGraph (Fin 4)) 2 < (1 / 2 : ℝ) ^ 2 * 1 * (4 : ℝ) ^ 2 / 2 := by
  classical
  have hdense : IsDenseGraph (⊤ : SimpleGraph (Fin 4)) 1 := by
    rw [isDenseGraph_iff, graphEdgeCount_eq_card_edgeFinset]
    have hcard : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin 4), Fintype.card_fin]
      rfl
    rw [hcard]
    norm_num
  refine ⟨hdense, by norm_num, ?_⟩
  obtain ⟨a, ha_feas, ha_opt⟩ := (densestSubgraphPIP (⊤ : SimpleGraph (Fin 4)) 2).exists_optSol
    (isFeasible_densestSubgraphPIP _ (by omega))
  rw [densestSubgraphOpt, ← ha_opt, evalObj_densestSubgraphPIP]
  have hcard2 : (Finset.univ.filter fun i : Fin 4 ↦ a i = true).card = 2 :=
    (isFeasibleSol_densestSubgraphPIP_iff _ 2 a).mp ha_feas
  have hle1 : densestSubgraphVal (⊤ : SimpleGraph (Fin 4)) a ≤ 1 := by
    unfold densestSubgraphVal
    norm_cast
    let T := Finset.univ.filter fun i : Fin 4 ↦ a i = true
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    have hm1 := Finset.mem_filter.mp he₁
    have hm2 := Finset.mem_filter.mp he₂
    have hout1 := mk_edgeEndpoints e₁
    have hout2 := mk_edgeEndpoints e₂
    have hmem_of : ∀ {F : Fintype (⊤ : SimpleGraph (Fin 4)).edgeSet} {e : Sym2 (Fin 4)},
        e ∈ @SimpleGraph.edgeFinset (Fin 4) ⊤ F → e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet :=
      fun {F} _ h ↦ @Set.mem_toFinset _ _ F _ |>.mp h
    have hne1 : (edgeEndpoints e₁).1 ≠ (edgeEndpoints e₁).2 :=
      (⊤ : SimpleGraph (Fin 4)).ne_of_adj (by
        have hmem := hmem_of hm1.1
        rwa [← hout1] at hmem)
    have hne2 : (edgeEndpoints e₂).1 ≠ (edgeEndpoints e₂).2 :=
      (⊤ : SimpleGraph (Fin 4)).ne_of_adj (by
        have hmem := hmem_of hm2.1
        rwa [← hout2] at hmem)
    have hsub1 : ({(edgeEndpoints e₁).1, (edgeEndpoints e₁).2} : Finset (Fin 4)) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩
    have hsub2 : ({(edgeEndpoints e₂).1, (edgeEndpoints e₂).2} : Finset (Fin 4)) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩
    have heq1 : ({(edgeEndpoints e₁).1, (edgeEndpoints e₁).2} : Finset (Fin 4)) = T :=
      Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_pair hne1, hcard2])
    have heq2 : ({(edgeEndpoints e₂).1, (edgeEndpoints e₂).2} : Finset (Fin 4)) = T :=
      Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hne2, hcard2])
    have hpair_eq : ({(edgeEndpoints e₁).1, (edgeEndpoints e₁).2} : Finset (Fin 4)) =
        {(edgeEndpoints e₂).1, (edgeEndpoints e₂).2} := heq1.trans heq2.symm
    have h1mem : (edgeEndpoints e₁).1 ∈
        ({(edgeEndpoints e₂).1, (edgeEndpoints e₂).2} : Finset (Fin 4)) := by
      rw [← hpair_eq]; exact Finset.mem_insert_self _ _
    have h2mem : (edgeEndpoints e₁).2 ∈
        ({(edgeEndpoints e₂).1, (edgeEndpoints e₂).2} : Finset (Fin 4)) := by
      rw [← hpair_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
    rw [← hout1, ← hout2, Sym2.eq_iff]
    rcases h1mem with h1a | h1b <;> rcases h2mem with h2a | h2b
    · exact absurd (h1a.trans h2a.symm) hne1
    · exact Or.inl ⟨h1a, h2b⟩
    · exact Or.inr ⟨h1b, h2a⟩
    · exact absurd (h1b.trans h2b.symm) hne1
  linarith

/-- Sharp averaging lower bound for `k`-Densest Subgraph on any `δ`-dense graph on `n ≥ 2`
vertices (`2 ≤ k ≤ n`): `|OPT| ≥ δ k (k - 1) / 2` (`main.tex:716`). -/
theorem densestSubgraphOpt_ge {n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (G : SimpleGraph (Fin n)) {δ : ℝ} (hδ : IsDenseGraph G δ) :
    δ * (k : ℝ) * ((k : ℝ) - 1) / 2 ≤ densestSubgraphOpt G k := by
  classical
  let subs := (Finset.univ : Finset (Fin n)).powersetCard k
  have hsubs_card : subs.card = n.choose k := by simp [subs]
  have hsubs_pos : 0 < subs.card := by rw [hsubs_card]; exact Nat.choose_pos hkn
  have hsum_le : ∑ T ∈ subs, densestSubgraphVal G (fun v ↦ decide (v ∈ T)) ≤
      (subs.card : ℝ) * densestSubgraphOpt G k := by
    calc
      ∑ T ∈ subs, densestSubgraphVal G (fun v ↦ decide (v ∈ T))
        ≤ ∑ _T ∈ subs, densestSubgraphOpt G k := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          rw [← evalObj_densestSubgraphPIP G k]
          refine (densestSubgraphPIP G k).evalObj_le_optValue ?_
          rw [isFeasibleSol_densestSubgraphPIP_iff]
          have hfilt : (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ T) = true) = T := by
            ext i; simp
          rw [hfilt]
          exact (Finset.mem_powersetCard.mp hT).2
      _ = (subs.card : ℝ) * densestSubgraphOpt G k := by simp
  have hsum_eq : ∑ T ∈ subs, densestSubgraphVal G (fun v ↦ decide (v ∈ T)) =
      (((n - 2).choose (k - 2) : ℕ) : ℝ) * (graphEdgeCount G : ℝ) := by
    have hrew : ∀ T : Finset (Fin n),
        densestSubgraphVal G (fun v ↦ decide (v ∈ T)) =
          ∑ e ∈ G.edgeFinset,
            if (edgeEndpoints e).1 ∈ T ∧ (edgeEndpoints e).2 ∈ T then (1 : ℝ) else 0 := by
      intro T
      unfold densestSubgraphVal
      rw [Finset.sum_boole]
      exact congrArg Nat.cast (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ by simp))
    simp_rw [hrew]
    rw [Finset.sum_comm, graphEdgeCount_eq_card_edgeFinset]
    have heach : ∀ e ∈ G.edgeFinset,
        (∑ T ∈ subs, if (edgeEndpoints e).1 ∈ T ∧ (edgeEndpoints e).2 ∈ T then (1 : ℝ) else 0) =
          (((n - 2).choose (k - 2) : ℕ) : ℝ) := by
      intro e he
      set u := (edgeEndpoints e).1
      set v := (edgeEndpoints e).2
      have hout : s(u, v) = e := mk_edgeEndpoints e
      have hadj : G.Adj u v := by
        have hm : s(u, v) ∈ G.edgeSet := by rw [hout]; exact SimpleGraph.mem_edgeFinset.mp he
        exact hm
      have hne : u ≠ v := G.ne_of_adj hadj
      have hcard2 : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair hne
      have hfilt_eq : (subs.filter fun T ↦ u ∈ T ∧ v ∈ T) =
          subs.filter fun T ↦ ({u, v} : Finset (Fin n)) ⊆ T := by
        ext T
        simp [Finset.insert_subset_iff]
      rw [Finset.sum_boole, hfilt_eq, card_superset_powersetCard {u, v} (by omega), hcard2]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcomb_nat : n * (n - 1) * (n - 2).choose (k - 2) = k * (k - 1) * n.choose k := by
    have hstep : ∀ a b : ℕ, 1 ≤ b → b ≤ a → a * (a - 1).choose (b - 1) = b * a.choose b := by
      intro a b hb hba
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      have h := Nat.add_one_mul_choose_eq a' b'
      simp only [Nat.succ_eq_add_one, add_tsub_cancel_right]
      linarith
    have h1 := hstep n k (by omega) hkn
    have h2 := hstep (n - 1) (k - 1) (by omega) (by omega)
    have hsub1 : n - 1 - 1 = n - 2 := by omega
    have hsub2 : k - 1 - 1 = k - 2 := by omega
    rw [hsub1, hsub2] at h2
    calc
      n * (n - 1) * (n - 2).choose (k - 2) = n * ((n - 1) * (n - 2).choose (k - 2)) := by ring
      _ = n * ((k - 1) * (n - 1).choose (k - 1)) := by rw [h2]
      _ = (k - 1) * (n * (n - 1).choose (k - 1)) := by ring
      _ = (k - 1) * (k * n.choose k) := by rw [h1]
      _ = k * (k - 1) * n.choose k := by ring
  have h1n : (1 : ℕ) ≤ n := by omega
  have h1k : (1 : ℕ) ≤ k := by omega
  have hcomb : ((n : ℝ) * ((n : ℝ) - 1)) * (((n - 2).choose (k - 2) : ℕ) : ℝ) =
      ((k : ℝ) * ((k : ℝ) - 1)) * (subs.card : ℝ) := by
    rw [hsubs_card]
    have hcast : ((n * (n - 1) * (n - 2).choose (k - 2) : ℕ) : ℝ) =
        ((k * (k - 1) * n.choose k : ℕ) : ℝ) := congrArg Nat.cast hcomb_nat
    push_cast [Nat.cast_sub h1n, Nat.cast_sub h1k] at hcast ⊢
    exact hcast
  have hedge := graphEdgeCount_eq_of_isDenseGraph hn hδ
  have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    nlinarith
  have hsubs_posR : (0 : ℝ) < subs.card := Nat.cast_pos.mpr hsubs_pos
  have hmul := mul_le_mul_of_nonneg_left (hsum_eq ▸ hsum_le) hden_pos.le
  have hcalc : (n : ℝ) * ((n : ℝ) - 1) *
      ((((n - 2).choose (k - 2) : ℕ) : ℝ) * (graphEdgeCount G : ℝ)) =
      (subs.card : ℝ) * (δ * (k : ℝ) * ((k : ℝ) - 1) / 2 * ((n : ℝ) * ((n : ℝ) - 1))) := by
    have h1 := congrArg (· * (graphEdgeCount G : ℝ)) hcomb
    rw [hedge] at h1 ⊢
    linarith
  have hden_subs : 0 < (subs.card : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) := mul_pos hsubs_posR hden_pos
  nlinarith

/-- One-vertex removal loses at most `n` induced edges in `densestSubgraphVal G`. -/
private theorem densestSubgraphVal_flip_false_ge {n : ℕ} (G : SimpleGraph (Fin n))
    (z : Fin n → Bool) (v : Fin n) :
    densestSubgraphVal G z - (n : ℝ) ≤
      densestSubgraphVal G (Function.update z v false) := by
  classical
  unfold densestSubgraphVal
  let A := G.edgeFinset.filter fun e ↦ z (edgeEndpoints e).1 = true ∧ z (edgeEndpoints e).2 = true
  let B := G.edgeFinset.filter fun e ↦
    Function.update z v false (edgeEndpoints e).1 = true ∧
    Function.update z v false (edgeEndpoints e).2 = true
  have hdiff_sub : A \ B ⊆ (Finset.univ : Finset (Fin n)).image fun u ↦ s(v, u) := by
    intro e he
    rw [Finset.mem_sdiff] at he
    have heA := Finset.mem_filter.mp he.1
    have hout := mk_edgeEndpoints e
    have hv_in : (edgeEndpoints e).1 = v ∨ (edgeEndpoints e).2 = v := by
      by_contra hnot
      push Not at hnot
      apply he.2
      rw [Finset.mem_filter]
      refine ⟨heA.1, ?_, ?_⟩
      · simpa [Function.update_of_ne hnot.1] using heA.2.1
      · simpa [Function.update_of_ne hnot.2] using heA.2.2
    rw [Finset.mem_image]
    rcases hv_in with h1 | h2
    · exact ⟨(edgeEndpoints e).2, Finset.mem_univ _, by rw [← h1, hout]⟩
    · exact ⟨(edgeEndpoints e).1, Finset.mem_univ _, by rw [Sym2.eq_swap, ← h2, hout]⟩
  have hcard_diff : (A \ B).card ≤ n := by
    calc
      (A \ B).card ≤ ((Finset.univ : Finset (Fin n)).image fun u ↦ s(v, u)).card :=
        Finset.card_le_card hdiff_sub
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have hcard_A : A.card ≤ B.card + (A \ B).card := by
    have hsub : A ⊆ B ∪ (A \ B) := fun x hx ↦ by
      by_cases hxB : x ∈ B
      · exact Finset.mem_union_left _ hxB
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcast : (A.card : ℝ) ≤ (B.card : ℝ) + (n : ℝ) := by
    have : A.card ≤ B.card + n := hcard_A.trans (Nat.add_le_add_left hcard_diff _)
    exact_mod_cast this
  linarith

/-- One-vertex addition never decreases `densestSubgraphVal G`. -/
private theorem densestSubgraphVal_flip_true_ge {n : ℕ} (G : SimpleGraph (Fin n))
    (z : Fin n → Bool) (v : Fin n) :
    densestSubgraphVal G z ≤ densestSubgraphVal G (Function.update z v true) := by
  classical
  unfold densestSubgraphVal
  have hsub : (G.edgeFinset.filter fun e ↦
      z (edgeEndpoints e).1 = true ∧ z (edgeEndpoints e).2 = true) ⊆
      G.edgeFinset.filter fun e ↦
        Function.update z v true (edgeEndpoints e).1 = true ∧
        Function.update z v true (edgeEndpoints e).2 = true := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨he.1, ?_, ?_⟩
    · by_cases h1 : (edgeEndpoints e).1 = v
      · simp [h1]
      · simpa [Function.update_of_ne h1] using he.2.1
    · by_cases h2 : (edgeEndpoints e).2 = v
      · simp [h2]
      · simpa [Function.update_of_ne h2] using he.2.2
  exact Nat.cast_le.mpr (Finset.card_le_card hsub)

/-- Constructive cardinality-repair lemma for `k`-Densest Subgraph (`main.tex:722`):
given any `z : Fin n → Bool` whose vertex count differs from `k` (`k ≤ n`) by at most `r : ℕ`,
there exists an exact `k`-subset `z'` (`(densestSubgraphPIP G k).IsFeasibleSol z'`) losing at most
`r * n` induced edges: `densestSubgraphVal G z - r * n ≤ densestSubgraphVal G z'`. -/
theorem densestSubgraph_repair {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n)) :
    ∀ (r : ℕ) (z : Fin n → Bool),
      let c := (Finset.univ.filter fun i : Fin n ↦ z i = true).card
      (c ≤ k + r ∧ k ≤ c + r) →
      ∃ z' : Fin n → Bool,
        (densestSubgraphPIP G k).IsFeasibleSol z' ∧
        densestSubgraphVal G z - (r : ℝ) * (n : ℝ) ≤ densestSubgraphVal G z'
  | 0, z, h => by
      have hc : (Finset.univ.filter fun i : Fin n ↦ z i = true).card = k := by omega
      exact ⟨z, (isFeasibleSol_densestSubgraphPIP_iff G k z).mpr hc, by simp⟩
  | r + 1, z, h => by
      set S := Finset.univ.filter fun i : Fin n ↦ z i = true
      by_cases heq : S.card = k
      · refine ⟨z, (isFeasibleSol_densestSubgraphPIP_iff G k z).mpr heq, ?_⟩
        have : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (n : ℝ) := by positivity
        linarith
      · by_cases hlt : S.card < k
        · have hnotuniv : S ≠ Finset.univ := fun hu ↦ by
            have := congrArg Finset.card hu
            simp at this
            omega
          have hex : ∃ v : Fin n, z v = false := by
            by_contra hall
            push Not at hall
            apply hnotuniv
            ext v
            have hv : z v = true := by
              cases hzv : z v
              · exact absurd hzv (hall v)
              · rfl
            simp [S, hv]
          obtain ⟨v, hv⟩ := hex
          let z1 := Function.update z v true
          have hS1 : (Finset.univ.filter fun i : Fin n ↦ z1 i = true) = insert v S := by
            ext i
            by_cases hiv : i = v
            · subst hiv; simp [z1, S]
            · simp [z1, S, hiv]
          have hvS : v ∉ S := by simp [S, hv]
          have hcard1 : (Finset.univ.filter fun i : Fin n ↦ z1 i = true).card = S.card + 1 := by
            rw [hS1, Finset.card_insert_of_notMem hvS]
          obtain ⟨z', hz'_feas, hz'_val⟩ := densestSubgraph_repair hk G r z1 ⟨by omega, by omega⟩
          have hstep := densestSubgraphVal_flip_true_ge G z v
          refine ⟨z', hz'_feas, ?_⟩
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        · have hgt : k < S.card := by omega
          have hne : S.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨v, hv⟩ := hne
          let z1 := Function.update z v false
          have hS1 : (Finset.univ.filter fun i : Fin n ↦ z1 i = true) = S.erase v := by
            ext i
            by_cases hiv : i = v
            · subst hiv; simp [z1, S]
            · simp [z1, S, hiv]
          have hcard1 : (Finset.univ.filter fun i : Fin n ↦ z1 i = true).card = S.card - 1 := by
            rw [hS1, Finset.card_erase_of_mem hv]
          obtain ⟨z', hz'_feas, hz'_val⟩ := densestSubgraph_repair hk G r z1 ⟨by omega, by omega⟩
          have hstep := densestSubgraphVal_flip_false_ge G z v
          refine ⟨z', hz'_feas, ?_⟩
          push_cast
          linarith

/-- Pure real-arithmetic helper for `laPtas_densestSubgraph_approx` (kept context-free for fast
kernel elaboration). -/
private theorem densestSubgraph_algebra_step {γ δ ε n err s r opt val zval : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hn : 0 < n) (hs : 0 < s) (herr_nn : 0 ≤ err) (herr_le1 : err / s ≤ 1)
    (hr_loss : r * n ≤ γ ^ 2 * δ * ε * n ^ 2 / 8)
    (hopt_γ : δ * (γ * n) * (γ * n - 1) / 2 ≤ opt)
    (hn_parity : 2 * γ + 32 * Real.exp 1 / γ ≤ γ ^ 2 * δ * ε * n)
    (hq1 : opt - (γ ^ 2 * δ * ε / 8 + 4 * 1 * Real.exp 1 * (2 : ℝ) * ((2 : ℝ) - 1) *
      (err / s)) * n ^ 2 ≤ val)
    (hz : val - r * n ≤ zval) :
    (1 - ε - 16 * Real.exp 1 * (err / (γ ^ 2 * δ * s))) * opt ≤ zval := by
  have hcoeff_nn : 0 ≤ ε + 16 * Real.exp 1 * (err / (γ ^ 2 * δ * s)) := by positivity
  have hrhs : (ε + 16 * Real.exp 1 * (err / (γ ^ 2 * δ * s))) *
      (δ * (γ * n) * (γ * n - 1) / 2) =
      ε * γ ^ 2 * δ * n ^ 2 / 2 - ε * γ * δ * n / 2 +
      8 * Real.exp 1 * (err / s) * n ^ 2 -
      8 * Real.exp 1 * (err / s) * n / γ := by
    field_simp
    ring
  have hpar' : (2 * γ + 32 * Real.exp 1 / γ) * (n / 4) ≤ (γ ^ 2 * δ * ε * n) * (n / 4) :=
    mul_le_mul_of_nonneg_right hn_parity (by positivity)
  have hrew_l : (2 * γ + 32 * Real.exp 1 / γ) * (n / 4) =
      γ * n / 2 + 8 * Real.exp 1 * n / γ := by ring
  have hrew_r : (γ ^ 2 * δ * ε * n) * (n / 4) = γ ^ 2 * δ * ε * n ^ 2 / 4 := by ring
  rw [hrew_l, hrew_r] at hpar'
  have hεδ1 : ε * δ ≤ 1 := by nlinarith
  have ht1 : ε * γ * δ * n / 2 ≤ γ * n / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hεδ1 (show 0 ≤ γ * n / 2 by positivity)
    linarith
  have ht2 : 8 * Real.exp 1 * (err / s) * n / γ ≤ 8 * Real.exp 1 * n / γ := by
    have hmul := mul_le_mul_of_nonneg_left herr_le1 (show 0 ≤ 8 * Real.exp 1 * n / γ by positivity)
    linarith [show 8 * Real.exp 1 * (err / s) * n / γ =
      (8 * Real.exp 1 * n / γ) * (err / s) by ring]
  have hloss_le : (γ ^ 2 * δ * ε / 8 + 4 * 1 * Real.exp 1 * (2 : ℝ) * ((2 : ℝ) - 1) *
      (err / s)) * n ^ 2 + r * n ≤
      (ε + 16 * Real.exp 1 * (err / (γ ^ 2 * δ * s))) * (δ * (γ * n) * (γ * n - 1) / 2) := by
    rw [hrhs]
    linarith
  have hloss_opt := hloss_le.trans (mul_le_mul_of_nonneg_left hopt_γ hcoeff_nn)
  linarith

/-- Multiplicative `\textsc{LA-PTAS}` guarantee for `k`-Densest Subgraph (`main.tex:713-723`):
when `G` is `δ`-dense (`δ > 0`) and `k ≥ γ n` (`γ > 0`, `2 ≤ k ≤ n`), with probability at least
`1 / 2`, `\textsc{LA-PTAS}` produces a binary vector `z` that repairs via `densestSubgraph_repair`
to an exact `k`-vertex subgraph `z'` with
`densestSubgraphVal G z' ≥ |OPT| * (1 - ε - 16 e * error / (γ^2 δ s))`. -/
theorem laPtas_densestSubgraph_approx {n k s f T : ℕ} [NeZero n] (hn : 2 ≤ n) (hk2 : 2 ≤ k)
    (hkn : k ≤ n) (hf : 1 ≤ f) (hs1 : 1 ≤ s) (G : SimpleGraph (Fin n)) {γ δ ε β : ℝ}
    (hγ : 0 < γ) (hγk : γ * (n : ℝ) ≤ (k : ℝ)) (hδ_dense : IsDenseGraph G δ) (hδ : 0 < δ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (a aHat : Fin n → Bool)
    (ha_feas : (densestSubgraphPIP G k).IsFeasibleSol a)
    (ha_opt : densestSubgraphVal G a = densestSubgraphOpt G k)
    (hβ1 : 1 ≤ β) (hβc : 2 * Real.exp 1 ≤ β)
    (hf_bound : 2 * ((1 : ℝ) + 1) * ((n : ℝ) + 4) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (f + 1))
    (hs : 6 * ((f : ℝ) + 1) * (2 : ℝ) * β * Real.log n /
      min (laPtasEps 1 (γ ^ 2 * δ * ε / 8) 2) (laPtasEps 1 (γ ^ 2 * δ * ε / 8) 2 ^ 2) ≤ (s : ℝ))
    (hT : 4 * Real.exp 1 * (n : ℝ) ^ 2 / (2 : ℝ) ^ T ≤ (γ ^ 2 * δ * ε / 8) * (n : ℝ) ^ 2 / 4)
    (hn_round : (2 * Real.exp 1 * Real.sqrt f) * (2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / 2) *
      Real.sqrt (Real.log n) ≤ (γ ^ 2 * δ * ε / 8) * (n : ℝ) ^ 2 / 4)
    (hn_repair : (Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) + 1) * (n : ℝ) ≤
      γ ^ 2 * δ * ε * (n : ℝ) ^ 2 / 8)
    (hn_parity : 2 * γ + 32 * Real.exp 1 / γ ≤ γ ^ 2 * δ * ε * (n : ℝ)) :
    (1 : ℝ) / 2 ≤
      ((laPtasPMF (s := s) (densestSubgraphPIP G k) 1 (laPtasEps 1 (γ ^ 2 * δ * ε / 8) 2) 2 T f
        aHat).toOuterMeasure
        {q | ∃ z' : Fin n → Bool,
              (densestSubgraphPIP G k).IsFeasibleSol z' ∧
              (1 - ε - 16 * Real.exp 1 *
                (predictionError q.1 a aHat / (γ ^ 2 * δ * (s : ℝ)))) *
                densestSubgraphOpt G k ≤ densestSubgraphVal G z'}).toReal := by
  have hε_pip : 0 < γ ^ 2 * δ * ε / 8 := by positivity
  have hT' : 4 * (1 : ℝ) * Real.exp 1 * (n : ℝ) ^ 2 / (2 : ℝ) ^ T ≤
      (γ ^ 2 * δ * ε / 8) * (n : ℝ) ^ 2 / 4 := by linarith
  have hround' : (2 * (1 : ℝ) * Real.exp 1 * Real.sqrt f) * (2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / 2) *
      Real.sqrt (Real.log n) ≤ (γ ^ 2 * δ * ε / 8) * (n : ℝ) ^ 2 / 4 := by linarith
  have hβc' : 2 * (1 : ℝ) * Real.exp 1 ≤ β := by linarith
  have hbase := laPtas_approx hn hf hs1 zero_le_one hβ1 hβc' hε_pip (densestSubgraphPIP G k)
    (isSmoothPIP_densestSubgraphPIP (by omega) G k) a aHat ha_feas
    (by rw [evalObj_densestSubgraphPIP]; exact ha_opt) (by simpa using hf_bound) hs hT' hround'
  have hopt_lb := densestSubgraphOpt_ge hn hk2 hkn G hδ_dense
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hδ1 : δ ≤ 1 := (isDenseGraph_mem_Icc hn hδ_dense).2
  refine hbase.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun q hq ↦ ?_))
  have hq1 := hq.1
  have hq2 := (pipLinCheck_iff _ _ _).mp hq.2
  rw [evalObj_densestSubgraphPIP] at hq1
  have hdeg1 := (cardConstrPoly_deg_and_linCoeffMax n).1
  have hlin1 := (cardConstrPoly_deg_and_linCoeffMax n).2
  have hcheck := hq2 ⟨0, by norm_num⟩ hdeg1
  simp only [densestSubgraphPIP, eval_cardConstrPoly] at hcheck
  set cNat : ℕ := (Finset.univ.filter fun i : Fin n ↦ q.2 i = true).card
  set rad : ℝ := Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n)
  have hrad_nn : 0 ≤ rad := Real.sqrt_nonneg _
  have hcheck' : (k : ℝ) - rad ≤ (cNat : ℝ) ∧ (cNat : ℝ) ≤ (k : ℝ) + rad := by
    have hmul : linCoeffMax (cardConstrPoly n) * rad ≤ rad := by
      simpa using mul_le_mul_of_nonneg_right hlin1 hrad_nn
    exact ⟨by linarith [hcheck.1], by linarith [hcheck.2]⟩
  let r : ℕ := Nat.floor rad
  have hr_le : (r : ℝ) ≤ rad := Nat.floor_le hrad_nn
  have hlt_r1 : rad < (r : ℝ) + 1 := Nat.lt_floor_add_one rad
  have hc_le : cNat ≤ k + r := by
    have : (cNat : ℝ) < ((k + r + 1 : ℕ) : ℝ) := by push_cast; linarith [hcheck'.2]
    have hnat : cNat < k + r + 1 := by exact_mod_cast this
    omega
  have hk_le : k ≤ cNat + r := by
    have : (k : ℝ) < ((cNat + r + 1 : ℕ) : ℝ) := by push_cast; linarith [hcheck'.1]
    have hnat : k < cNat + r + 1 := by exact_mod_cast this
    omega
  obtain ⟨z', hz'_feas, hz'_val⟩ := densestSubgraph_repair hkn G r q.2 ⟨hc_le, hk_le⟩
  refine ⟨z', hz'_feas, ?_⟩
  have hr_loss : (r : ℝ) * (n : ℝ) ≤ γ ^ 2 * δ * ε * (n : ℝ) ^ 2 / 8 := by
    have : (r : ℝ) * (n : ℝ) ≤ (rad + 1) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    exact this.trans hn_repair
  have hopt_γ : δ * (γ * (n : ℝ)) * (γ * (n : ℝ) - 1) / 2 ≤ densestSubgraphOpt G k := by
    have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
    have hmono : (γ * (n : ℝ)) * (γ * (n : ℝ) - 1) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      nlinarith [show 0 ≤ γ * (n : ℝ) by positivity]
    have h1 : δ * (γ * (n : ℝ)) * (γ * (n : ℝ) - 1) / 2 ≤ δ * (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      have := mul_le_mul_of_nonneg_left hmono hδ.le
      linarith
    exact h1.trans hopt_lb
  exact densestSubgraph_algebra_step hγ hδ hδ1 hε hε1 hn_pos hs_pos
    (predictionError_nonneg q.1 a aHat) (predictionError_div_le_one q.1 a aHat)
    hr_loss hopt_γ hn_parity hq1 hz'_val

end Papers.arxiv_2402_02062
