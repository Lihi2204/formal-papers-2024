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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2402_02062.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Polynomial Decomposition, `Evaluate`, `Linearize`, and Rounding (`arXiv:2402.02062`)

This module formalizes the polynomial machinery from Section 4 and Appendix A
(`\label{general}`, `main.tex:382-392, 470-662`)
of `arXiv:2402.02062`:

## Main definitions

* `Papers.arxiv_2402_02062.decompConst`, `Papers.arxiv_2402_02062.decompTerm`:
  canonical decomposition `p(x) = t + ∑_i x_i p_i(x_i, ..., x_n)` (`main.tex:386-392`).
* `Papers.arxiv_2402_02062.evaluate`: recursive algorithm `\textsc{Evaluate}`
  (`main.tex:480-498`).
* `Papers.arxiv_2402_02062.EvaluateGood`: recursive good-sampling event across the
  decomposition tree of `p`.
* `Papers.arxiv_2402_02062.LinearConstraint`, `Papers.arxiv_2402_02062.linearize`:
  recursive algorithm `\textsc{Linearize}` (`main.tex:579-606`).

## Main results

* `Papers.arxiv_2402_02062.smoothPoly_decomp_unique`: Lemma `form` (`main.tex:386-392`).
* `Papers.arxiv_2402_02062.literal_smooth_def_counterexample`: counterexample confirming that
  the literal `c * n ^ (d - 1)` in `main.tex:157` is a typo for `c * n ^ (d - i)`.
* `Papers.arxiv_2402_02062.abs_eval_le_two_mul_c_mul_e_mul_pow`: smooth polynomial evaluation
  bound `|p(x)| ≤ 2 c e n ^ d` for `x ∈ [-1, 1]^n` and `n ≥ 2` (`main.tex:382`).
* `Papers.arxiv_2402_02062.evaluate_approx`: Lemma `general_estimation` (`main.tex:502-572`).
* `Papers.arxiv_2402_02062.linearize_length_le`,
  `Papers.arxiv_2402_02062.linearize_feasible_of_evaluateGood`: constraint count (`≤ 2 n^(d-1)`)
  and feasibility of the optimal solution under `EvaluateGood` (`main.tex:609`).
* `Papers.arxiv_2402_02062.linearize_error_dependence`: Lemma `error_dependence`
  (`main.tex:614-650`).
* `Papers.arxiv_2402_02062.randomized_rounding_smooth_poly`: Lemma `general_round`
  (`main.tex:655-661`).
-/

public section

namespace Papers.arxiv_2402_02062

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Canonical Decomposition of Smooth Polynomials (`Lemma form`, `main.tex:386-392`) -/

/-- Constant term `t = p(0)` in the decomposition `p(x) = t + ∑_i x_i p_i(x_i, ..., x_n)`. -/
noncomputable def decompConst {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  p.coeff 0

/-- The `i`-th factor `p_i(x_i, ..., x_n)` in the canonical decomposition
`p(x) = t + ∑_i x_i p_i(x_i, ..., x_n)`, collecting all monomials whose minimum active variable
index is `i` and dividing by `X_i` (`main.tex:386-392`). -/
noncomputable def decompTerm {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    MvPolynomial (Fin n) ℝ := by
  classical
  exact ∑ m ∈ p.support.filter (fun m ↦ ∃ h : m.support.Nonempty, m.support.min' h = i),
    MvPolynomial.monomial (m - Finsupp.single i 1) (p.coeff m)

/-- Coefficient formula for `decompTerm p i`: it keeps monomials supported on `{j | i ≤ j}` with
coefficient `p.coeff (m' + Finsupp.single i 1)` and vanishes elsewhere. -/
theorem coeff_decompTerm {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (m' : Fin n →₀ ℕ) :
    (decompTerm p i).coeff m' =
      if ∀ j ∈ m'.support, i ≤ j then p.coeff (m' + Finsupp.single i 1) else 0 := by
  classical
  rw [decompTerm, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  split_ifs with hge
  · set m₀ : Fin n →₀ ℕ := m' + Finsupp.single i 1
    have hi_mem : i ∈ m₀.support := by
      rw [Finsupp.mem_support_iff]
      simp [m₀]
    have hne : m₀.support.Nonempty := ⟨i, hi_mem⟩
    have hmin : m₀.support.min' hne = i := by
      refine le_antisymm (Finset.min'_le _ i hi_mem) (Finset.le_min' _ _ _ fun j hj ↦ ?_)
      rw [Finsupp.mem_support_iff] at hj
      by_cases hji : j = i
      · exact hji.ge
      · have hjm' : j ∈ m'.support := by
          rw [Finsupp.mem_support_iff]
          simpa [m₀, Finsupp.single_eq_of_ne hji] using hj
        exact hge j hjm'
    have hsub : m₀ - Finsupp.single i 1 = m' := add_tsub_cancel_right m' (Finsupp.single i 1)
    by_cases hm₀ : m₀ ∈ p.support
    · rw [Finset.sum_eq_single m₀]
      · simp [hsub]
      · intro m hm hmne
        rw [Finset.mem_filter] at hm
        obtain ⟨hne_m, hmin_m⟩ := hm.2
        have hi_m : i ∈ m.support := hmin_m ▸ Finset.min'_mem _ hne_m
        have hpos_i : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi_m)
        have hneq : m - Finsupp.single i 1 ≠ m' := by
          intro heq
          apply hmne
          ext k
          have hk := congrArg (fun f : Fin n →₀ ℕ ↦ f k) heq
          simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hk
          by_cases hki : k = i
          · subst hki
            simp only [↓reduceIte] at hk
            simp only [m₀, Finsupp.add_apply, Finsupp.single_eq_same]
            omega
          · simp only [Ne.symm hki, ↓reduceIte, tsub_zero] at hk
            simp only [m₀, Finsupp.add_apply, Finsupp.single_eq_of_ne hki, add_zero]
            exact hk
        simp [hneq]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨hm₀, hne, hmin⟩)
    · have hp0 : p.coeff m₀ = 0 := MvPolynomial.notMem_support_iff.mp hm₀
      rw [hp0]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_filter] at hm
      obtain ⟨hne_m, hmin_m⟩ := hm.2
      have hi_m : i ∈ m.support := hmin_m ▸ Finset.min'_mem _ hne_m
      have hpos_i : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi_m)
      split_ifs with heq
      · exfalso
        apply hm₀
        have : m = m₀ := by
          ext k
          have hk := congrArg (fun f : Fin n →₀ ℕ ↦ f k) heq
          simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hk
          by_cases hki : k = i
          · subst hki
            simp only [↓reduceIte] at hk
            simp only [m₀, Finsupp.add_apply, Finsupp.single_eq_same]
            omega
          · simp only [Ne.symm hki, ↓reduceIte, tsub_zero] at hk
            simp only [m₀, Finsupp.add_apply, Finsupp.single_eq_of_ne hki, add_zero]
            exact hk
        exact this ▸ hm.1
      · rfl
  · push Not at hge
    obtain ⟨j₀, hj₀_mem, hj₀_lt⟩ := hge
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_filter] at hm
    obtain ⟨hne_m, hmin_m⟩ := hm.2
    split_ifs with heq
    · exfalso
      have hj₀_ne : j₀ ≠ i := ne_of_lt hj₀_lt
      have hm_j0 : m j₀ = m' j₀ := by
        have hk := congrArg (fun f : Fin n →₀ ℕ ↦ f j₀) heq
        simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj₀_ne] using hk
      have hj₀_m : j₀ ∈ m.support := by
        rw [Finsupp.mem_support_iff, hm_j0]
        exact Finsupp.mem_support_iff.mp hj₀_mem
      have hle : i ≤ j₀ := hmin_m ▸ Finset.min'_le _ j₀ hj₀_m
      exact not_lt_of_ge hle hj₀_lt
    · rfl

/-- `decompTerm p i` only involves variables with index `≥ i`. -/
theorem decompTerm_vars_ge {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n)
    {m' : Fin n →₀ ℕ} (hm' : m' ∈ (decompTerm p i).support) {j : Fin n} (hj : j ∈ m'.support) :
    i ≤ j := by
  have hne : (decompTerm p i).coeff m' ≠ 0 := MvPolynomial.mem_support_iff.mp hm'
  rw [coeff_decompTerm] at hne
  by_contra hnot
  have hfalse : ¬(∀ k ∈ m'.support, i ≤ k) := fun h ↦ hnot (h j hj)
  simp only [hfalse, ↓reduceIte] at hne
  exact hne rfl

/-- `decompTerm 0 i = 0`. -/
@[simp] theorem decompTerm_zero {n : ℕ} (i : Fin n) :
    decompTerm (0 : MvPolynomial (Fin n) ℝ) i = 0 := by
  ext m'
  rw [coeff_decompTerm]
  split_ifs <;> simp

/-- `decompTerm (C t) i = 0`. -/
@[simp] theorem decompTerm_C {n : ℕ} (t : ℝ) (i : Fin n) :
    decompTerm (MvPolynomial.C t : MvPolynomial (Fin n) ℝ) i = 0 := by
  ext m'
  rw [coeff_decompTerm]
  split_ifs
  · have hne0 : (0 : Fin n →₀ ℕ) ≠ m' + Finsupp.single i 1 := by
      intro h
      have := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h
      simp at this
    rw [MvPolynomial.coeff_C]
    simp [hne0]
  · simp

/-- Total degree drops by at least `1` under `decompTerm`. -/
theorem totalDegree_decompTerm_le {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d + 1) (i : Fin n) :
    (decompTerm p i).totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m' hm' ↦ ?_
  have hne : (decompTerm p i).coeff m' ≠ 0 := MvPolynomial.mem_support_iff.mp hm'
  rw [coeff_decompTerm] at hne
  split_ifs at hne with hge
  · have hmem : m' + Finsupp.single i 1 ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
    have hle := MvPolynomial.le_totalDegree hmem
    have hsum : (m' + Finsupp.single i 1).sum (fun _ e ↦ e) = (m'.sum fun _ e ↦ e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    omega
  · exact absurd rfl hne

/-- `decompTerm p i` is `c`-smooth of degree `d` whenever `p` is `c`-smooth of degree `d + 1`
(`main.tex:391`). -/
theorem isSmooth_decompTerm {n d : ℕ} {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial (Fin n) ℝ}
    (hp : IsSmooth c (d + 1) p) (i : Fin n) :
    IsSmooth c d (decompTerm p i) := by
  rw [isSmooth_iff] at hp ⊢
  refine ⟨totalDegree_decompTerm_le hp.1 i, fun m' ↦ ?_⟩
  rw [coeff_decompTerm]
  split_ifs with hge
  · have hmd : monomialDeg (m' + Finsupp.single i 1) = monomialDeg m' + 1 := by
      rw [monomialDeg_eq, monomialDeg_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl]
    have h := hp.2 (m' + Finsupp.single i 1)
    rw [hmd, Nat.succ_sub_succ_eq_sub] at h
    exact h
  · rw [abs_zero]
    positivity

/-- Coefficient of `X i * q` at monomial `m`. -/
private theorem coeff_X_mul {n : ℕ} (i : Fin n) (q : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ) :
    (MvPolynomial.X i * q).coeff m =
      if 1 ≤ m i then q.coeff (m - Finsupp.single i 1) else 0 := by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
  by_cases h2 : 1 ≤ m i
  · have h1 : Finsupp.single i 1 ≤ m := by
      intro k
      by_cases hki : k = i
      · subst hki; simpa using h2
      · simp [Finsupp.single_eq_of_ne hki]
    simp only [h1, h2, ↓reduceIte, one_mul]
  · have h1 : ¬Finsupp.single i 1 ≤ m := fun h ↦ by
      have := h i
      simp only [Finsupp.single_eq_same] at this
      exact h2 this
    simp only [h1, h2, ↓reduceIte]

/-- Reconstruction identity: `p = C (decompConst p) + ∑ i, X i * decompTerm p i`. -/
theorem decompTerm_eq {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    p = MvPolynomial.C (decompConst p) + ∑ i : Fin n, MvPolynomial.X i * decompTerm p i := by
  classical
  ext m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [↓reduceIte, decompConst]
    have hzero : ∀ i : Fin n, (MvPolynomial.X i * decompTerm p i).coeff 0 = 0 := fun i ↦ by
      rw [coeff_X_mul]
      simp
    simp [hzero]
  · simp only [hm0.symm, ↓reduceIte, zero_add]
    have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm0
    set i₀ := m.support.min' hne
    have hi₀_mem : i₀ ∈ m.support := Finset.min'_mem _ hne
    have hi₀_pos : 1 ≤ m i₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi₀_mem)
    rw [Finset.sum_eq_single i₀]
    · rw [coeff_X_mul, coeff_decompTerm]
      have hge : ∀ j ∈ (m - Finsupp.single i₀ 1).support, i₀ ≤ j := fun j hj ↦ by
        have hjm : j ∈ m.support := by
          rw [Finsupp.mem_support_iff] at hj ⊢
          intro h0
          apply hj
          simp [h0]
        exact Finset.min'_le _ j hjm
      simp only [hi₀_pos, ↓reduceIte]
      split_ifs
      congr 1
      ext k
      by_cases hki : k = i₀
      · subst hki
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_eq_of_ne hki]
    · intro i _ hine
      rw [coeff_X_mul]
      split_ifs with hi_pos
      · rw [coeff_decompTerm]
        have hnotge : ¬(∀ j ∈ (m - Finsupp.single i 1).support, i ≤ j) := by
          intro hge
          have hi₀_in : i₀ ∈ (m - Finsupp.single i 1).support := by
            rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hine.symm]
            simpa using Finsupp.mem_support_iff.mp hi₀_mem
          have hle1 : i ≤ i₀ := hge i₀ hi₀_in
          have hi_mem : i ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
          have hle2 : i₀ ≤ i := Finset.min'_le _ i hi_mem
          exact hine (le_antisymm hle1 hle2)
        simp only [hnotge, ↓reduceIte]
      · rfl
    · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Evaluation form of `decompTerm_eq`:
`eval x p = decompConst p + ∑ i, x i * eval x (decompTerm p i)`. -/
theorem eval_decompTerm_eq {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x p =
      decompConst p + ∑ i : Fin n, x i * MvPolynomial.eval x (decompTerm p i) := by
  conv_lhs => rw [decompTerm_eq p]
  simp only [map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X]

/-- **Lemma `form`** (`main.tex:386-392`): every `c`-smooth degree-`(d + 1)` polynomial `p` can be
written uniquely as `p(x) = t + ∑_i x_i p_i(x_i, ..., x_n)` where `t` is a constant and each `p_i`
is `c`-smooth of degree `d` and depends only on variables with index `≥ i`. -/
theorem smoothPoly_decomp_unique {n d : ℕ} {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial (Fin n) ℝ}
    (hp : IsSmooth c (d + 1) p) :
    ∃! pair : ℝ × (Fin n → MvPolynomial (Fin n) ℝ),
      p = MvPolynomial.C pair.1 + ∑ i : Fin n, MvPolynomial.X i * pair.2 i ∧
      (∀ i : Fin n, IsSmooth c d (pair.2 i)) ∧
      (∀ i : Fin n, ∀ m' ∈ (pair.2 i).support, ∀ j ∈ m'.support, i ≤ j) := by
  refine ⟨⟨decompConst p, decompTerm p⟩,
    ⟨decompTerm_eq p, fun i ↦ isSmooth_decompTerm hc hp i, fun i _ hm' _ hj ↦
      decompTerm_vars_ge p i hm' hj⟩, ?_⟩
  rintro ⟨t, q⟩ ⟨heq, _, hvars⟩
  have ht : t = decompConst p := by
    have h0 := congrArg (fun f : MvPolynomial (Fin n) ℝ ↦ f.coeff 0) heq
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
      MvPolynomial.coeff_sum] at h0
    simp only [↓reduceIte] at h0
    have hsum0 : ∑ i : Fin n, (MvPolynomial.X i * q i).coeff 0 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [coeff_X_mul]; simp
    rw [hsum0, add_zero] at h0
    exact h0.symm
  have hq : q = decompTerm p := by
    funext i
    ext m'
    rw [coeff_decompTerm]
    split_ifs with hge
    · set m : Fin n →₀ ℕ := m' + Finsupp.single i 1
      have hm := congrArg (fun f : MvPolynomial (Fin n) ℝ ↦ f.coeff m) heq
      have hm0 : m ≠ 0 := by
        intro h
        have := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h
        simp [m] at this
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
        MvPolynomial.coeff_sum] at hm
      simp only [hm0.symm, ↓reduceIte, zero_add] at hm
      rw [Finset.sum_eq_single i] at hm
      · have h1m : 1 ≤ m i := by simp [m]
        rw [coeff_X_mul] at hm
        simp only [h1m, ↓reduceIte] at hm
        rw [show m - Finsupp.single i 1 = m' from add_tsub_cancel_right m' (Finsupp.single i 1)]
          at hm
        exact hm.symm
      · intro k _ hki
        rw [coeff_X_mul]
        split_ifs with hk1
        · by_contra hqne
          have hmem : m - Finsupp.single k 1 ∈ (q k).support :=
            MvPolynomial.mem_support_iff.mpr hqne
          have hi_in : i ∈ (m - Finsupp.single k 1).support := by
            rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hki.symm]
            simp [m]
          have hki_le : k ≤ i := hvars k _ hmem i hi_in
          have hk_m' : k ∈ m'.support := by
            rw [Finsupp.mem_support_iff]
            have : m k = m' k := by simp [m, Finsupp.single_eq_of_ne hki]
            omega
          have hik_le : i ≤ k := hge k hk_m'
          exact hki (le_antisymm hki_le hik_le)
        · rfl
      · intro h; exact absurd (Finset.mem_univ i) h
    · by_contra hqne
      exact hge fun j hj ↦ hvars i _ (MvPolynomial.mem_support_iff.mpr hqne) j hj
  exact Prod.ext ht hq

/-- Counterexample to the literal smoothness condition `|coeff m| ≤ c * n ^ (d - 1)` in
`main.tex:157`: `p(x_0, x_1, x_2, x_3) = 4 x_0 x_1` satisfies `|coeff m| ≤ 1 * 4 ^ (2 - 1)` for
every monomial, yet its degree-`1` decomposition factor `decompTerm p 0 = 4 x_1` fails
`|coeff m| ≤ 1 * 4 ^ (1 - 1) = 1`. -/
theorem literal_smooth_def_counterexample :
    let p : MvPolynomial (Fin 4) ℝ :=
      MvPolynomial.C 4 * (MvPolynomial.X 0 * MvPolynomial.X 1)
    p.totalDegree ≤ 2 ∧
    (∀ m : Fin 4 →₀ ℕ, |p.coeff m| ≤ 1 * (4 : ℝ) ^ (2 - 1)) ∧
    ¬(∀ m : Fin 4 →₀ ℕ, |(decompTerm p 0).coeff m| ≤ 1 * (4 : ℝ) ^ (1 - 1)) := by
  intro p
  have hp_eq : p = MvPolynomial.monomial (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1) 4 := by
    simp [p, MvPolynomial.X, MvPolynomial.C_mul_monomial]
  refine ⟨?_, ?_, ?_⟩
  · rw [hp_eq]
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    simp [Finsupp.sum_add_index']
  · intro m
    rw [hp_eq, MvPolynomial.coeff_monomial]
    split_ifs <;> norm_num
  · intro h
    have h1 := h (Finsupp.single (1 : Fin 4) 1)
    have hcomm : Finsupp.single (0 : Fin 4) 1 + Finsupp.single (1 : Fin 4) 1 =
        Finsupp.single (1 : Fin 4) 1 + Finsupp.single (0 : Fin 4) 1 := add_comm _ _
    rw [coeff_decompTerm, hp_eq, MvPolynomial.coeff_monomial] at h1
    simp only [hcomm, ↓reduceIte] at h1
    split_ifs at h1 with hge
    · norm_num at h1
    · exact hge fun j _ ↦ Fin.zero_le j

/-! ### Evaluation Bound `|p(x)| ≤ 2 c e n ^ d` (`main.tex:382`) -/

/-- For every `n ≥ 2`, `(1 - 1 / n) ^ (-n) ≤ 2 e`. -/
private theorem inv_one_sub_inv_pow_le_two_mul_exp {n : ℕ} (hn : 2 ≤ n) :
    ((1 - (1 : ℝ) / (n : ℝ))⁻¹) ^ n ≤ 2 * Real.exp 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hrew : (1 - (1 : ℝ) / (n : ℝ))⁻¹ = 1 + 1 / ((n : ℝ) - 1) := by
    field_simp
    ring
  rw [hrew]
  have h1 : (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) ≤ Real.exp 1 := by
    have hbase : 1 + 1 / ((n : ℝ) - 1) ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp (1 / ((n : ℝ) - 1))]
    calc
      (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1)
        ≤ (Real.exp (1 / ((n : ℝ) - 1))) ^ (n - 1) :=
          pow_le_pow_left₀ (by positivity) hbase (n - 1)
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * (1 / ((n : ℝ) - 1))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
          congr 1
          have h1n : (1 : ℕ) ≤ n := by omega
          rw [Nat.cast_sub h1n, Nat.cast_one]
          field_simp
  have h2 : 1 + 1 / ((n : ℝ) - 1) ≤ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have hinv : 1 / ((n : ℝ) - 1) ≤ 1 := (div_le_one hn1_pos).mpr this
    linarith
  calc
    (1 + 1 / ((n : ℝ) - 1)) ^ n
      = (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) * (1 + 1 / ((n : ℝ) - 1)) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    _ ≤ Real.exp 1 * 2 :=
          mul_le_mul h1 h2 (by positivity) (Real.exp_pos 1).le
    _ = 2 * Real.exp 1 := mul_comm _ _

/-- Sum of `|p.coeff m|` over all monomials of a `c`-smooth degree-`d` polynomial is at most
`2 c e n ^ d` (`n ≥ 2`, `c ≥ 0`). -/
theorem sum_abs_coeff_le_two_mul_c_mul_e_mul_pow {n d : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    {p : MvPolynomial (Fin n) ℝ} (hp : IsSmooth c d p) :
    ∑ m ∈ p.support, |p.coeff m| ≤ 2 * c * Real.exp 1 * (n : ℝ) ^ d := by
  classical
  rw [isSmooth_iff] at hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ m ∈ p.support,
      |p.coeff m| ≤ c * (n : ℝ) ^ d * ((1 / (n : ℝ)) ^ monomialDeg m) := by
    intro m hm
    have hdeg : monomialDeg m ≤ d := (MvPolynomial.le_totalDegree hm).trans hp.1
    calc
      |p.coeff m| ≤ c * (n : ℝ) ^ (d - monomialDeg m) := hp.2 m
      _ = c * (n : ℝ) ^ d * ((1 / (n : ℝ)) ^ monomialDeg m) := by
          rw [one_div, inv_pow, mul_assoc, pow_sub₀ _ hn_pos.ne' hdeg]
  have hsum1 : ∑ m ∈ p.support, |p.coeff m| ≤
      c * (n : ℝ) ^ d * ∑ m ∈ p.support, ((1 / (n : ℝ)) ^ monomialDeg m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hlt : ∀ m ∈ p.support, ∀ j : Fin n, m j < d + 1 := fun m hm j ↦ by
    have hle : m j ≤ monomialDeg m := by
      by_cases hj : j ∈ m.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
      · simp [Finsupp.notMem_support_iff.mp hj]
    have hdeg : monomialDeg m ≤ d := (MvPolynomial.le_totalDegree hm).trans hp.1
    omega
  let emb (m : {m : Fin n →₀ ℕ // m ∈ p.support}) : Fin n → Fin (d + 1) :=
    fun j ↦ ⟨m.1 j, hlt m.1 m.2 j⟩
  have hemb_inj : Function.Injective emb := by
    intro m₁ m₂ heq
    apply Subtype.ext
    ext j
    exact congrArg Fin.val (congrFun heq j)
  let g (f : Fin n → Fin (d + 1)) : ℝ := ∏ j : Fin n, ((1 / (n : ℝ)) ^ (f j : ℕ))
  have hsum_box : ∑ m ∈ p.support, ((1 / (n : ℝ)) ^ monomialDeg m) ≤
      ∑ f : Fin n → Fin (d + 1), g f := by
    have hval : ∀ m : {m : Fin n →₀ ℕ // m ∈ p.support},
        (1 / (n : ℝ)) ^ monomialDeg m.1 = g (emb m) := by
      intro m
      dsimp only [g, emb]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      simp only [monomialDeg_eq, Finsupp.sum]
      exact Finset.sum_subset (Finset.subset_univ m.1.support) fun j _ hj ↦
        Finsupp.notMem_support_iff.mp hj
    calc
      ∑ m ∈ p.support, ((1 / (n : ℝ)) ^ monomialDeg m)
        = ∑ m ∈ p.support.attach, g (emb m) := by
            rw [← Finset.sum_attach p.support]
            exact Finset.sum_congr rfl fun m _ ↦ hval m
      _ = ∑ f ∈ p.support.attach.image emb, g f :=
            (Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h).symm
      _ ≤ ∑ f ∈ (Finset.univ : Finset (Fin n → Fin (d + 1))), g f :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  have hprod_sum : ∑ f : Fin n → Fin (d + 1), g f =
      (∑ e : Fin (d + 1), ((1 / (n : ℝ)) ^ (e : ℕ))) ^ n := by
    dsimp only [g]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (e : Fin (d + 1)) ↦ ((1 : ℝ) / (n : ℝ)) ^ (e : ℕ)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hgeom : ∑ e : Fin (d + 1), ((1 / (n : ℝ)) ^ (e : ℕ)) ≤ (1 - (1 : ℝ) / (n : ℝ))⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun e : ℕ ↦ ((1 : ℝ) / (n : ℝ)) ^ e)]
    have hr_lt1 : (1 : ℝ) / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]
      exact_mod_cast (show 1 < n by omega)
    rw [geom_sum_eq hr_lt1.ne]
    have hneg : (1 : ℝ) / (n : ℝ) - 1 = -(1 - (1 : ℝ) / (n : ℝ)) := by ring
    have hnum : ((1 : ℝ) / (n : ℝ)) ^ (d + 1) - 1 = -(1 - ((1 : ℝ) / (n : ℝ)) ^ (d + 1)) := by ring
    rw [hnum, hneg, neg_div_neg_eq, div_eq_mul_inv]
    have hinv_pos : 0 < (1 - (1 : ℝ) / (n : ℝ))⁻¹ := inv_pos.mpr (by linarith)
    have hle1 : 1 - ((1 : ℝ) / (n : ℝ)) ^ (d + 1) ≤ 1 := by
      have : (0 : ℝ) ≤ ((1 : ℝ) / (n : ℝ)) ^ (d + 1) := by positivity
      linarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 hinv_pos.le
  have hpow_le : (∑ e : Fin (d + 1), ((1 / (n : ℝ)) ^ (e : ℕ))) ^ n ≤ 2 * Real.exp 1 := by
    calc
      (∑ e : Fin (d + 1), ((1 / (n : ℝ)) ^ (e : ℕ))) ^ n
        ≤ ((1 - (1 : ℝ) / (n : ℝ))⁻¹) ^ n :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hgeom n
      _ ≤ 2 * Real.exp 1 := inv_one_sub_inv_pow_le_two_mul_exp hn
  have hfinal : ∑ m ∈ p.support, ((1 / (n : ℝ)) ^ monomialDeg m) ≤ 2 * Real.exp 1 :=
    hsum_box.trans (hprod_sum ▸ hpow_le)
  calc
    ∑ m ∈ p.support, |p.coeff m|
      ≤ c * (n : ℝ) ^ d * ∑ m ∈ p.support, ((1 / (n : ℝ)) ^ monomialDeg m) := hsum1
    _ ≤ c * (n : ℝ) ^ d * (2 * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = 2 * c * Real.exp 1 * (n : ℝ) ^ d := by ring

/-- **Evaluation bound for smooth polynomials** (`main.tex:382`, Arora–Karger–Karpinski):
for `n ≥ 2`, `c ≥ 0`, any `c`-smooth degree-`d` polynomial `p`, and any `x ∈ [-1, 1]^n`,
`|p(x)| ≤ 2 c e n ^ d`. -/
theorem abs_eval_le_two_mul_c_mul_e_mul_pow {n d : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    {p : MvPolynomial (Fin n) ℝ} (hp : IsSmooth c d p) {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    |MvPolynomial.eval x p| ≤ 2 * c * Real.exp 1 * (n : ℝ) ^ d := by
  rw [MvPolynomial.eval_eq']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ m ∈ p.support, |p.coeff m * ∏ i : Fin n, x i ^ m i|
      ≤ ∑ m ∈ p.support, |p.coeff m| := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        have hprod : ∀ s : Finset (Fin n), ∏ i ∈ s, |x i ^ m i| ≤ 1 := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, abs_pow]
            exact (mul_le_mul_of_nonneg_left ih (pow_nonneg (abs_nonneg _) _)).trans
              (by simpa using pow_le_one₀ (abs_nonneg _) (hx a))
        exact mul_le_of_le_one_right (abs_nonneg _) (hprod Finset.univ)
    _ ≤ 2 * c * Real.exp 1 * (n : ℝ) ^ d := sum_abs_coeff_le_two_mul_c_mul_e_mul_pow hn hc hp

/-! ### Algorithm `\textsc{Evaluate}` and Lemma `general_estimation` (`main.tex:480-572`) -/

/-- Recursive algorithm `\textsc{Evaluate}(p, S, {aHat_i : i ∈ S})` (`main.tex:480-498`),
structurally recursive on the degree bound `d`. -/
noncomputable def evaluate {n s : ℕ} :
    (d : ℕ) → MvPolynomial (Fin n) ℝ → (Fin s → Fin n) → (Fin n → Bool) → ℝ
  | 0, p, _, _ => p.coeff 0
  | d + 1, p, S, aHat =>
      decompConst p +
        ((n : ℝ) / (s : ℝ)) *
          ∑ k : Fin s, boolToReal (aHat (S k)) * evaluate d (decompTerm p (S k)) S aHat

/-- `evaluate d 0 S aHat = 0` for all `d`. -/
@[simp] theorem evaluate_zero {n s : ℕ} :
    ∀ (d : ℕ) (S : Fin s → Fin n) (aHat : Fin n → Bool),
      evaluate d (0 : MvPolynomial (Fin n) ℝ) S aHat = 0
  | 0, _, _ => by simp [evaluate]
  | d + 1, S, aHat => by simp [evaluate, decompConst, evaluate_zero d S aHat]

/-- `evaluate d (C t) S aHat = t` for all `d`, confirming exact agreement with the `deg(p) = 0`
early return in `Algorithm Evaluate` (`main.tex:488-489`). -/
@[simp] theorem evaluate_C {n s : ℕ} :
    ∀ (d : ℕ) (t : ℝ) (S : Fin s → Fin n) (aHat : Fin n → Bool),
      evaluate d (MvPolynomial.C t : MvPolynomial (Fin n) ℝ) S aHat = t
  | 0, t, _, _ => by simp [evaluate]
  | d + 1, t, S, aHat => by simp [evaluate, decompConst, evaluate_zero d S aHat]

/-- Error radius of `\textsc{Evaluate}` at degree `d`:
`((2 c e + 1) d ε + 2 c e d (errVal / s)) n ^ d` (`main.tex:505`). -/
noncomputable def evalErrRadius (n s : ℕ) (c ε errVal : ℝ) (d : ℕ) : ℝ :=
  ((2 * c * Real.exp 1 + 1) * (d : ℝ) * ε +
    2 * c * Real.exp 1 * (d : ℝ) * (errVal / (s : ℝ))) * (n : ℝ) ^ d

/-- Recursive good-sampling event across the entire decomposition tree of `p` (`main.tex:518-547`):
at each node `p` of degree `d + 1`, the top-level sampling estimate for `ρ_i = p_i(a)` is accurate
within `ε (2 c e + 1) n ^ (d + 1)`, and recursively `EvaluateGood` holds for every
`decompTerm p i`. -/
def EvaluateGood {n s : ℕ} :
    (d : ℕ) → MvPolynomial (Fin n) ℝ → (Fin n → Bool) → ℝ → ℝ → (Fin s → Fin n) → Prop
  | 0, _, _, _, _, _ => True
  | d + 1, p, a, c, ε, S =>
      |((n : ℝ) / (s : ℝ)) *
          ∑ k : Fin s, MvPolynomial.eval (vecToReal a) (decompTerm p (S k)) *
            boolToReal (a (S k)) -
        ∑ i : Fin n, MvPolynomial.eval (vecToReal a) (decompTerm p i) * boolToReal (a i)| ≤
        ε * (2 * c * Real.exp 1 + 1) * (n : ℝ) ^ (d + 1) ∧
      ∀ i : Fin n, EvaluateGood d (decompTerm p i) a c ε S

/-- Exact failure probability of `EvaluateGood d p a c ε` across the decomposition tree:
at most `4 (n ^ d - 1) / ((n - 1) n ^ (f + 1))` (`≤ 4 / n ^ (f + 1 - d)`). -/
theorem evaluateGood_compl_prob {n s f : ℕ} [NeZero n] (hn : 2 ≤ n)
    {c β ε : ℝ} (hc : 0 ≤ c) (hβ1 : 1 ≤ β) (hβc : 2 * c * Real.exp 1 ≤ β) (hε : 0 < ε)
    (a : Fin n → Bool) :
    ∀ (d : ℕ) (p : MvPolynomial (Fin n) ℝ),
      IsSmooth c d p →
      6 * ((f : ℝ) + 1) * (d : ℝ) * β * Real.log n / min ε (ε ^ 2) ≤ (s : ℝ) →
      ((samplePMF n s).toOuterMeasure {S | ¬EvaluateGood d p a c ε S}).toReal ≤
        4 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (f + 1))
  | 0, p, _, _ => by
      have hempty : {S : Fin s → Fin n | ¬EvaluateGood 0 p a c ε S} = ∅ := by
        ext S; simp [EvaluateGood]
      rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      simp
  | d + 1, p, hp, hs => by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      let ρ : Fin n → ℝ := fun i ↦ MvPolynomial.eval (vecToReal a) (decompTerm p i)
      have hρ_smooth : ∀ i : Fin n, IsSmooth c d (decompTerm p i) :=
        fun i ↦ isSmooth_decompTerm hc hp i
      have hρ_bound : ∀ i : Fin n, |ρ i| ≤ 2 * c * Real.exp 1 * (n : ℝ) ^ d := fun i ↦
        abs_eval_le_two_mul_c_mul_e_mul_pow hn hc (hρ_smooth i)
          (fun j ↦ abs_boolToReal_le_one (a j))
      have hρ_gen : ∀ i : Fin n, |ρ i| ≤ ((d : ℝ) + 1) * β * (n : ℝ) ^ d := fun i ↦ by
        refine (hρ_bound i).trans ?_
        have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
        have hβ0 : 0 ≤ β := by linarith
        have h2 : 2 * c * Real.exp 1 ≤ ((d : ℝ) + 1) * β := by nlinarith
        exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hn_pos.le d)
      have hs_top :
          6 * ((f : ℝ) + 1) * ((d : ℝ) + 1) * β * Real.log n / min ε (ε ^ 2) ≤ (s : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hs
      have htop := general_sampling (f := f) hn a ρ hβ1 hρ_gen hε hs_top
      let badTop : Set (Fin s → Fin n) :=
        {S | ¬(|((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, ρ (S k) * boolToReal (a (S k)) -
                ∑ i : Fin n, ρ i * boolToReal (a i)| ≤
              ε * (2 * c * Real.exp 1 + 1) * (n : ℝ) ^ (d + 1))}
      let badRec (i : Fin n) : Set (Fin s → Fin n) :=
        {S | ¬EvaluateGood d (decompTerm p i) a c ε S}
      have hbadTop_le : ((samplePMF n s).toOuterMeasure badTop).toReal ≤
          4 / (n : ℝ) ^ (f + 1) := by
        let goodGen : Set (Fin s → Fin n) :=
          {S | |((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, ρ (S k) * boolToReal (a (S k)) -
                  ∑ i : Fin n, ρ i * boolToReal (a i)| ≤
                ε * (∑ i : Fin n, |ρ i|) + ε * (n : ℝ) ^ (d + 1)}
        have hsub : badTop ⊆ goodGenᶜ := by
          intro S hS hG
          apply hS
          have hsum_ρ : ∑ i : Fin n, |ρ i| ≤ 2 * c * Real.exp 1 * (n : ℝ) ^ (d + 1) := by
            calc
              ∑ i : Fin n, |ρ i| ≤ ∑ _i : Fin n, (2 * c * Real.exp 1 * (n : ℝ) ^ d) :=
                Finset.sum_le_sum fun i _ ↦ hρ_bound i
              _ = (n : ℝ) * (2 * c * Real.exp 1 * (n : ℝ) ^ d) := by simp
              _ = 2 * c * Real.exp 1 * (n : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
          have hle : ε * (∑ i : Fin n, |ρ i|) + ε * (n : ℝ) ^ (d + 1) ≤
              ε * (2 * c * Real.exp 1 + 1) * (n : ℝ) ^ (d + 1) := by
            nlinarith
          exact hG.trans hle
        have hmono : ((samplePMF n s).toOuterMeasure badTop).toReal ≤
            ((samplePMF n s).toOuterMeasure goodGenᶜ).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono hsub)
        have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (samplePMF n s) goodGen
        linarith
      have hs_rec : 6 * ((f : ℝ) + 1) * (d : ℝ) * β * Real.log n / min ε (ε ^ 2) ≤ (s : ℝ) := by
        have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
        have hmin_pos : 0 < min ε (ε ^ 2) := lt_min hε (sq_pos_of_pos hε)
        have hβ0 : 0 ≤ β := by linarith
        refine le_trans ?_ hs_top
        gcongr
        linarith
      have hbadRec_le : ∀ i : Fin n, ((samplePMF n s).toOuterMeasure (badRec i)).toReal ≤
          4 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (f + 1)) := fun i ↦
        evaluateGood_compl_prob hn hc hβ1 hβc hε a d (decompTerm p i) (hρ_smooth i) hs_rec
      have hsub : {S : Fin s → Fin n | ¬EvaluateGood (d + 1) p a c ε S} ⊆
          badTop ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)), badRec i := by
        intro S hS
        by_contra hnot
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, not_or, not_exists] at hnot
        apply hS
        exact ⟨not_not.mp hnot.1, fun i ↦ not_not.mp (hnot.2 i trivial)⟩
      have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          (samplePMF n s).toOuterMeasure (badRec i) ≠ ⊤ :=
        fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      have hunion : (samplePMF n s).toOuterMeasure {S | ¬EvaluateGood (d + 1) p a c ε S} ≤
          (samplePMF n s).toOuterMeasure badTop +
            ∑ i : Fin n, (samplePMF n s).toOuterMeasure (badRec i) := by
        refine (MeasureTheory.measure_mono hsub).trans
          ((MeasureTheory.measure_union_le _ _).trans ?_)
        gcongr
        exact MeasureTheory.measure_biUnion_finset_le (μ := (samplePMF n s).toOuterMeasure)
          Finset.univ badRec
      have htoReal : ((samplePMF n s).toOuterMeasure {S | ¬EvaluateGood (d + 1) p a c ε S}).toReal ≤
          ((samplePMF n s).toOuterMeasure badTop).toReal +
            ∑ i : Fin n, ((samplePMF n s).toOuterMeasure (badRec i)).toReal := by
        have h1 := ENNReal.toReal_le_add hunion
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (ENNReal.sum_ne_top.mpr hfin)
        rwa [ENNReal.toReal_sum hfin] at h1
      have hsum_rec : ∑ i : Fin n, ((samplePMF n s).toOuterMeasure (badRec i)).toReal ≤
          (n : ℝ) * (4 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (f + 1))) := by
        calc
          ∑ i : Fin n, ((samplePMF n s).toOuterMeasure (badRec i)).toReal
            ≤ ∑ _i : Fin n, (4 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (f + 1))) :=
              Finset.sum_le_sum fun i _ ↦ hbadRec_le i
          _ = (n : ℝ) * (4 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (f + 1))) := by simp
      have halg : 4 / (n : ℝ) ^ (f + 1) +
          (n : ℝ) * (4 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (f + 1))) =
          4 * ((n : ℝ) ^ (d + 1) - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (f + 1)) := by
        rw [pow_succ]
        field_simp
        ring
      linarith

/-- Deterministic accuracy of `\textsc{Evaluate}` on the event `EvaluateGood d p a c ε S`
(`main.tex:509-572`). -/
theorem evaluate_approx_of_good {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s)
    {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) (a aHat : Fin n → Bool) (S : Fin s → Fin n) :
    ∀ (d : ℕ) (p : MvPolynomial (Fin n) ℝ),
      IsSmooth c d p →
      EvaluateGood d p a c ε S →
      |evaluate d p S aHat - MvPolynomial.eval (vecToReal a) p| ≤
        evalErrRadius n s c ε (predictionError S a aHat) d
  | 0, p, hp, _ => by
      have hp0 : p.totalDegree = 0 := Nat.eq_zero_of_le_zero ((isSmooth_iff c 0 p).mp hp).1
      have hpc : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp0
      conv_lhs => rw [hpc]
      simp [evaluate_C, evalErrRadius]
  | d + 1, p, hp, hgood => by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
      let ρ : Fin n → ℝ := fun i ↦ MvPolynomial.eval (vecToReal a) (decompTerm p i)
      let eHat : Fin n → ℝ := fun i ↦ evaluate d (decompTerm p i) S aHat
      have hρ_smooth : ∀ i : Fin n, IsSmooth c d (decompTerm p i) :=
        fun i ↦ isSmooth_decompTerm hc hp i
      have hρ_bound : ∀ i : Fin n, |ρ i| ≤ 2 * c * Real.exp 1 * (n : ℝ) ^ d := fun i ↦
        abs_eval_le_two_mul_c_mul_e_mul_pow hn hc (hρ_smooth i)
          (fun j ↦ abs_boolToReal_le_one (a j))
      have hih : ∀ i : Fin n, |eHat i - ρ i| ≤ evalErrRadius n s c ε (predictionError S a aHat) d :=
        fun i ↦ evaluate_approx_of_good hn hs hc hε a aHat S d (decompTerm p i) (hρ_smooth i)
          (hgood.2 i)
      have hstep1 :
          |((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (aHat (S k)) * eHat (S k) -
           ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (aHat (S k)) * ρ (S k)| ≤
            (n : ℝ) * evalErrRadius n s c ε (predictionError S a aHat) d := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (div_pos hn_pos hs_pos)]
        have hsum : |∑ k : Fin s, (boolToReal (aHat (S k)) * eHat (S k) -
            boolToReal (aHat (S k)) * ρ (S k))| ≤
            (s : ℝ) * evalErrRadius n s c ε (predictionError S a aHat) d := by
          calc
            |∑ k : Fin s, (boolToReal (aHat (S k)) * eHat (S k) -
                boolToReal (aHat (S k)) * ρ (S k))|
              ≤ ∑ k : Fin s, |boolToReal (aHat (S k)) * (eHat (S k) - ρ (S k))| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
                rw [mul_sub]
            _ ≤ ∑ _k : Fin s, evalErrRadius n s c ε (predictionError S a aHat) d := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (boolToReal_nonneg _)]
                exact (mul_le_of_le_one_left (abs_nonneg _) (boolToReal_le_one _)).trans (hih (S k))
            _ = (s : ℝ) * evalErrRadius n s c ε (predictionError S a aHat) d := by simp
        calc
          ((n : ℝ) / (s : ℝ)) *
              |∑ k : Fin s, (boolToReal (aHat (S k)) * eHat (S k) -
                boolToReal (aHat (S k)) * ρ (S k))|
            ≤ ((n : ℝ) / (s : ℝ)) *
                ((s : ℝ) * evalErrRadius n s c ε (predictionError S a aHat) d) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = (n : ℝ) * evalErrRadius n s c ε (predictionError S a aHat) d := by
              field_simp
      have hstep2 :
          |((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (aHat (S k)) * ρ (S k) -
           ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (a (S k)) * ρ (S k)| ≤
            2 * c * Real.exp 1 * (predictionError S a aHat / (s : ℝ)) * (n : ℝ) ^ (d + 1) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (div_pos hn_pos hs_pos)]
        have hsum : |∑ k : Fin s, (boolToReal (aHat (S k)) * ρ (S k) -
            boolToReal (a (S k)) * ρ (S k))| ≤
            2 * c * Real.exp 1 * (n : ℝ) ^ d * predictionError S a aHat := by
          rw [predictionError_eq, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [← sub_mul, abs_mul, mul_comm (2 * c * Real.exp 1 * (n : ℝ) ^ d)]
          exact mul_le_mul_of_nonneg_left (hρ_bound (S k)) (abs_nonneg _)
        calc
          ((n : ℝ) / (s : ℝ)) *
              |∑ k : Fin s, (boolToReal (aHat (S k)) * ρ (S k) -
                boolToReal (a (S k)) * ρ (S k))|
            ≤ ((n : ℝ) / (s : ℝ)) *
                (2 * c * Real.exp 1 * (n : ℝ) ^ d * predictionError S a aHat) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 2 * c * Real.exp 1 * (predictionError S a aHat / (s : ℝ)) * (n : ℝ) ^ (d + 1) := by
              rw [pow_succ]; ring
      have hstep3 :
          |((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (a (S k)) * ρ (S k) -
           ∑ i : Fin n, boolToReal (a i) * ρ i| ≤
            ε * (2 * c * Real.exp 1 + 1) * (n : ℝ) ^ (d + 1) := by
        have hcomm1 : ∑ k : Fin s, boolToReal (a (S k)) * ρ (S k) =
            ∑ k : Fin s, ρ (S k) * boolToReal (a (S k)) :=
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        have hcomm2 : ∑ i : Fin n, boolToReal (a i) * ρ i =
            ∑ i : Fin n, ρ i * boolToReal (a i) :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hcomm1, hcomm2]
        exact hgood.1
      have hdiff : evaluate (d + 1) p S aHat - MvPolynomial.eval (vecToReal a) p =
          (((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (aHat (S k)) * eHat (S k) -
            ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (aHat (S k)) * ρ (S k)) +
          (((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (aHat (S k)) * ρ (S k) -
            ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (a (S k)) * ρ (S k)) +
          (((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (a (S k)) * ρ (S k) -
            ∑ i : Fin n, boolToReal (a i) * ρ i) := by
        rw [evaluate, eval_decompTerm_eq p (vecToReal a)]
        simp only [eHat, ρ, vecToReal_apply]
        ring
      have htri : |evaluate (d + 1) p S aHat - MvPolynomial.eval (vecToReal a) p| ≤
          (n : ℝ) * evalErrRadius n s c ε (predictionError S a aHat) d +
          2 * c * Real.exp 1 * (predictionError S a aHat / (s : ℝ)) * (n : ℝ) ^ (d + 1) +
          ε * (2 * c * Real.exp 1 + 1) * (n : ℝ) ^ (d + 1) := by
        rw [hdiff]
        have h12 := abs_add_le
          ((((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (aHat (S k)) * eHat (S k) -
            ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (aHat (S k)) * ρ (S k)) +
           (((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (aHat (S k)) * ρ (S k) -
            ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (a (S k)) * ρ (S k)))
          (((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (a (S k)) * ρ (S k) -
            ∑ i : Fin n, boolToReal (a i) * ρ i)
        have h1 := abs_add_le
          (((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (aHat (S k)) * eHat (S k) -
            ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (aHat (S k)) * ρ (S k))
          (((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (aHat (S k)) * ρ (S k) -
            ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, boolToReal (a (S k)) * ρ (S k))
        linarith
      refine htri.trans_eq ?_
      simp only [evalErrRadius, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

/-- **Lemma `general_estimation`** (`main.tex:502-572`):
for a `c`-smooth degree-`d` polynomial `p`, `n ≥ 2`, `f ≥ 1`, `c ≥ 0`, `β ≥ max 1 (2 c e)`,
`ε > 0`, and sample size `s ≥ 6 (f + 1) d β ln n / min ε ε²`, `\textsc{Evaluate}` returns a value
within `p(a) ± ((2 c e + 1) d ε + 2 c e d (error / |S|)) n ^ d` with probability at least
`1 - 4 / n ^ (f + 1 - d)` (in `zpow` form `1 - 4 * n ^ (d - f - 1)`). -/
theorem evaluate_approx {n s d f : ℕ} [NeZero n] (hn : 2 ≤ n) (hs1 : 1 ≤ s)
    {c β ε : ℝ} (hc : 0 ≤ c) (hβ1 : 1 ≤ β) (hβc : 2 * c * Real.exp 1 ≤ β) (hε : 0 < ε)
    (p : MvPolynomial (Fin n) ℝ) (hp : IsSmooth c d p) (a aHat : Fin n → Bool)
    (hs : 6 * ((f : ℝ) + 1) * (d : ℝ) * β * Real.log n / min ε (ε ^ 2) ≤ (s : ℝ)) :
    1 - 4 * (n : ℝ) ^ ((d : ℤ) - ((f : ℤ) + 1)) ≤
      ((samplePMF n s).toOuterMeasure
        {S | |evaluate d p S aHat - MvPolynomial.eval (vecToReal a) p| ≤
              evalErrRadius n s c ε (predictionError S a aHat) d}).toReal := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hprob := evaluateGood_compl_prob (f := f) hn hc hβ1 hβc hε a d p hp hs
  have hbound : 4 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (f + 1)) ≤
      4 * (n : ℝ) ^ ((d : ℤ) - ((f : ℤ) + 1)) := by
    have hpow : 4 * (n : ℝ) ^ ((d : ℤ) - ((f : ℤ) + 1)) = 4 * (n : ℝ) ^ d / (n : ℝ) ^ (f + 1) := by
      have hf1 : ((f : ℤ) + 1) = ((f + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [zpow_sub₀ hn_pos.ne', zpow_natCast, hf1, zpow_natCast, mul_div_assoc]
    rw [hpow]
    have hden_pos : (0 : ℝ) < (n : ℝ) ^ (f + 1) := by positivity
    have hnum_le : 4 * ((n : ℝ) ^ d - 1) ≤ 4 * (n : ℝ) ^ d := by linarith
    calc
      4 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (f + 1))
        ≤ 4 * (n : ℝ) ^ d / (((n : ℝ) - 1) * (n : ℝ) ^ (f + 1)) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ 4 * (n : ℝ) ^ d / (1 * (n : ℝ) ^ (f + 1)) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact mul_le_mul_of_nonneg_right hn1 hden_pos.le
      _ = 4 * (n : ℝ) ^ d / (n : ℝ) ^ (f + 1) := by rw [one_mul]
  let good : Set (Fin s → Fin n) :=
    {S | |evaluate d p S aHat - MvPolynomial.eval (vecToReal a) p| ≤
          evalErrRadius n s c ε (predictionError S a aHat) d}
  have hsub : goodᶜ ⊆ {S | ¬EvaluateGood d p a c ε S} := fun S hS hG ↦
    hS (evaluate_approx_of_good hn hs1 hc hε.le a aHat S d p hp hG)
  have hmono : ((samplePMF n s).toOuterMeasure goodᶜ).toReal ≤
      ((samplePMF n s).toOuterMeasure {S | ¬EvaluateGood d p a c ε S}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (samplePMF n s) good
  linarith

/-! ### Algorithm `\textsc{Linearize}` and Lemma `error_dependence` (`main.tex:574-650`) -/

/-- Error radius of `\textsc{Linearize}` at degree `d`:
`((4 c e + 2) d (d - 1) ε + 4 c e d (d - 1) (errVal / s)) n ^ d` (`main.tex:617`). -/
noncomputable def linErrRadius (n s : ℕ) (c ε errVal : ℝ) (d : ℕ) : ℝ :=
  ((4 * c * Real.exp 1 + 2) * (d : ℝ) * ((d : ℝ) - 1) * ε +
    4 * c * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) * (errVal / (s : ℝ))) * (n : ℝ) ^ d

/-- Explicit formula for `linErrRadius`. -/
theorem linErrRadius_eq (n s : ℕ) (c ε errVal : ℝ) (d : ℕ) :
    linErrRadius n s c ε errVal d =
      ((4 * c * Real.exp 1 + 2) * (d : ℝ) * ((d : ℝ) - 1) * ε +
        4 * c * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) * (errVal / (s : ℝ))) * (n : ℝ) ^ d := by
  rfl

/-- Recursive algorithm `\textsc{Linearize}(L ≤ p(x) ≤ U, S, {aHat_i : i ∈ S}, ε)`
(`main.tex:579-606`), outputting a finite list of two-sided linear
constraints. -/
noncomputable def linearize {n s : ℕ} (c ε errVal : ℝ) :
    (d : ℕ) → MvPolynomial (Fin n) ℝ → ℝ → ℝ → (Fin s → Fin n) → (Fin n → Bool) →
      List (LinearConstraint n)
  | 0, p, L, U, _, _ =>
      [⟨p.coeff 0, fun _ ↦ 0, L, U⟩]
  | 1, p, L, U, _, _ =>
      [⟨decompConst p, fun i ↦ (decompTerm p i).coeff 0, L, U⟩]
  | d + 2, p, L, U, S, aHat =>
      let eHat (i : Fin n) : ℝ := evaluate (d + 1) (decompTerm p i) S aHat
      let Δsub : ℝ := evalErrRadius n s c ε errVal (d + 1)
      let Δtop : ℝ := evalErrRadius n s c ε errVal (d + 2)
      let top : LinearConstraint n := ⟨decompConst p, eHat, L - Δtop, U + Δtop⟩
      top :: (List.finRange n).flatMap fun i ↦
        linearize c ε errVal (d + 1) (decompTerm p i) (eHat i - Δsub) (eHat i + Δsub) S aHat

/-- Base equation for `linearize` at degree `0`. -/
theorem linearize_zero {n s : ℕ} (c ε errVal : ℝ) (p : MvPolynomial (Fin n) ℝ) (L U : ℝ)
    (S : Fin s → Fin n) (aHat : Fin n → Bool) :
    linearize c ε errVal 0 p L U S aHat = [⟨p.coeff 0, fun _ ↦ 0, L, U⟩] := by rfl

/-- Base equation for `linearize` at degree `1`. -/
theorem linearize_one {n s : ℕ} (c ε errVal : ℝ) (p : MvPolynomial (Fin n) ℝ) (L U : ℝ)
    (S : Fin s → Fin n) (aHat : Fin n → Bool) :
    linearize c ε errVal 1 p L U S aHat =
      [⟨decompConst p, fun i ↦ (decompTerm p i).coeff 0, L, U⟩] := by rfl

/-- Monotonicity of `linearize` in the lower bound `L`. -/
theorem linearize_mono_lower {n s : ℕ} (c ε errVal : ℝ) (S : Fin s → Fin n) (aHat : Fin n → Bool)
    (y : Fin n → ℝ) :
    ∀ (d : ℕ) (p : MvPolynomial (Fin n) ℝ) {L₁ L₂ U : ℝ},
      L₁ ≤ L₂ →
      (∀ lc ∈ linearize c ε errVal d p L₂ U S aHat, lc.Satisfies y) →
      ∀ lc ∈ linearize c ε errVal d p L₁ U S aHat, lc.Satisfies y
  | 0, p, L₁, L₂, U, hL, hsat, lc, hlc => by
      simp only [linearize, List.mem_singleton] at hlc
      subst hlc
      have h2 := hsat ⟨p.coeff 0, fun _ ↦ 0, L₂, U⟩ (by simp [linearize])
      exact ⟨by linarith [h2.1], h2.2⟩
  | 1, p, L₁, L₂, U, hL, hsat, lc, hlc => by
      simp only [linearize, List.mem_singleton] at hlc
      subst hlc
      have h2 := hsat ⟨decompConst p, fun i ↦ (decompTerm p i).coeff 0, L₂, U⟩
        (by simp [linearize])
      exact ⟨by linarith [h2.1], h2.2⟩
  | d + 2, p, L₁, L₂, U, hL, hsat, lc, hlc => by
      simp only [linearize, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hlc
      rcases hlc with rfl | ⟨i, hlc_i⟩
      · have h2 := hsat
          ⟨decompConst p, fun i ↦ evaluate (d + 1) (decompTerm p i) S aHat,
            L₂ - evalErrRadius n s c ε errVal (d + 2),
            U + evalErrRadius n s c ε errVal (d + 2)⟩ (by simp [linearize])
        exact ⟨by linarith [h2.1], h2.2⟩
      · exact hsat lc (by
          simp only [linearize, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
          exact Or.inr ⟨i, hlc_i⟩)

/-- Exact length formula for `linearize`: `(linearize ... d ...).length = ∑_{k < d} n ^ k`
(`d ≥ 1`). -/
private theorem linearize_length_rec {n s : ℕ} (c ε errVal : ℝ) (S : Fin s → Fin n)
    (aHat : Fin n → Bool) :
    ∀ (d : ℕ) (p : MvPolynomial (Fin n) ℝ) (L U : ℝ),
      (linearize c ε errVal (d + 1) p L U S aHat).length =
        ∑ k ∈ Finset.range (d + 1), n ^ k
  | 0, p, L, U => by simp [linearize]
  | d + 1, p, L, U => by
      simp only [linearize, List.length_cons, List.length_flatMap]
      have hmap : ((List.finRange n).map fun i ↦
          (linearize c ε errVal (d + 1) (decompTerm p i)
            (evaluate (d + 1) (decompTerm p i) S aHat - evalErrRadius n s c ε errVal (d + 1))
            (evaluate (d + 1) (decompTerm p i) S aHat + evalErrRadius n s c ε errVal (d + 1))
            S aHat).length) =
          List.replicate n (∑ k ∈ Finset.range (d + 1), n ^ k) := by
        refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
        simp only [List.getElem_map, List.getElem_replicate]
        exact linearize_length_rec c ε errVal S aHat d _ _ _
      rw [hmap, List.sum_replicate, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_range_succ' (fun k ↦ n ^ k) (d + 1)]
      simp only [pow_zero, pow_succ']

/-- Constraint count bound (`main.tex:609`): for `n ≥ 2` and `d ≥ 1`, `\textsc{Linearize}` outputs
at most `2 n ^ (d - 1)` two-sided linear constraints (i.e., `≤ 4 n ^ (d - 1)` one-sided
inequalities). -/
theorem linearize_length_le {n s d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (c ε errVal : ℝ) (p : MvPolynomial (Fin n) ℝ) (L U : ℝ)
    (S : Fin s → Fin n) (aHat : Fin n → Bool) :
    (linearize c ε errVal d p L U S aHat).length ≤ 2 * n ^ (d - 1) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [linearize_length_rec]
  simp only [Nat.succ_sub_one]
  have hgeo_all : ∀ m : ℕ, (n - 1) * ∑ k ∈ Finset.range (m + 1), n ^ k = n ^ (m + 1) - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ n ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : (n - 1) * n ^ (k + 1) = n ^ (k + 1 + 1) - n ^ (k + 1) := by
        rw [Nat.sub_mul, one_mul,
          show n * n ^ (k + 1) = n ^ (k + 1 + 1) from (pow_succ' n (k + 1)).symm]
      rw [h2]
      have hle : n ^ (k + 1) ≤ n ^ (k + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hgeo := hgeo_all d'
  have h1 : ∑ k ∈ Finset.range (d' + 1), n ^ k ≤ (n - 1) * ∑ k ∈ Finset.range (d' + 1), n ^ k :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h2 : n ^ (d' + 1) - 1 ≤ n * n ^ d' := by
    rw [pow_succ']
    omega
  have hbetter : (n - 1) * ∑ k ∈ Finset.range (d' + 1), n ^ k ≤ (n - 1) * (2 * n ^ d') := by
    rw [hgeo]
    have hpow_le : n ^ (d' + 1) ≤ (n - 1) * (2 * n ^ d') := by
      have : n ≤ (n - 1) * 2 := by omega
      calc
        n ^ (d' + 1) = n * n ^ d' := pow_succ' n d'
        _ ≤ ((n - 1) * 2) * n ^ d' := Nat.mul_le_mul_right _ this
        _ = (n - 1) * (2 * n ^ d') := by ring
    omega
  exact Nat.le_of_mul_le_mul_left hbetter (by omega : 0 < n - 1)

/-- Feasibility of the true binary vector `a` for `\textsc{Linearize}` under `EvaluateGood`
(`main.tex:609`): if `L ≤ p(a) ≤ U` and `EvaluateGood d p a c ε S` holds, then `vecToReal a`
satisfies every linear constraint output by `linearize` at `predictionError S a aHat`. -/
theorem linearize_feasible_of_evaluateGood {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s)
    {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) (a aHat : Fin n → Bool) (S : Fin s → Fin n) :
    ∀ (d : ℕ) (p : MvPolynomial (Fin n) ℝ) (L U : ℝ),
      IsSmooth c d p →
      EvaluateGood d p a c ε S →
      L ≤ MvPolynomial.eval (vecToReal a) p →
      MvPolynomial.eval (vecToReal a) p ≤ U →
      ∀ lc ∈ linearize c ε (predictionError S a aHat) d p L U S aHat,
        lc.Satisfies (vecToReal a)
  | 0, p, L, U, hp, _, hL, hU, lc, hlc => by
      simp only [linearize, List.mem_singleton] at hlc
      subst hlc
      have hp0 : p.totalDegree = 0 := Nat.eq_zero_of_le_zero ((isSmooth_iff c 0 p).mp hp).1
      have hpc : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp0
      have heval : MvPolynomial.eval (vecToReal a) p = p.coeff 0 := by
        conv_lhs => rw [hpc]; simp
      simp only [LinearConstraint.satisfies_iff, mul_zero, Finset.sum_const_zero, add_zero]
      rw [← heval]
      exact ⟨hL, hU⟩
  | 1, p, L, U, hp, _, hL, hU, lc, hlc => by
      simp only [linearize, List.mem_singleton] at hlc
      subst hlc
      have hlin : MvPolynomial.eval (vecToReal a) p =
          decompConst p + ∑ i : Fin n, vecToReal a i * (decompTerm p i).coeff 0 := by
        rw [eval_decompTerm_eq p (vecToReal a)]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdi : (decompTerm p i).totalDegree = 0 :=
          Nat.eq_zero_of_le_zero (totalDegree_decompTerm_le ((isSmooth_iff c 1 p).mp hp).1 i)
        have hci : decompTerm p i = MvPolynomial.C ((decompTerm p i).coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdi
        conv_lhs => rw [hci]; simp
      simp only [LinearConstraint.satisfies_iff]
      rw [← hlin]
      exact ⟨hL, hU⟩
  | d + 2, p, L, U, hp, hgood, hL, hU, lc, hlc => by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
      simp only [linearize, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hlc
      have hsub_smooth : ∀ i : Fin n, IsSmooth c (d + 1) (decompTerm p i) :=
        fun i ↦ isSmooth_decompTerm hc hp i
      have hsub_est : ∀ i : Fin n,
          |evaluate (d + 1) (decompTerm p i) S aHat -
              MvPolynomial.eval (vecToReal a) (decompTerm p i)| ≤
            evalErrRadius n s c ε (predictionError S a aHat) (d + 1) := fun i ↦
        evaluate_approx_of_good hn hs hc hε a aHat S (d + 1) (decompTerm p i) (hsub_smooth i)
          (hgood.2 i)
      rcases hlc with rfl | ⟨i, hlc_i⟩
      · simp only [LinearConstraint.satisfies_iff]
        have hdiff : |(decompConst p +
            ∑ i : Fin n, vecToReal a i * evaluate (d + 1) (decompTerm p i) S aHat) -
            MvPolynomial.eval (vecToReal a) p| ≤
            evalErrRadius n s c ε (predictionError S a aHat) (d + 2) := by
          rw [eval_decompTerm_eq p (vecToReal a)]
          have hrew : (decompConst p +
              ∑ i : Fin n, vecToReal a i * evaluate (d + 1) (decompTerm p i) S aHat) -
              (decompConst p +
              ∑ i : Fin n, vecToReal a i * MvPolynomial.eval (vecToReal a) (decompTerm p i)) =
              ∑ i : Fin n, vecToReal a i *
                (evaluate (d + 1) (decompTerm p i) S aHat -
                  MvPolynomial.eval (vecToReal a) (decompTerm p i)) := by
            rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm
          rw [hrew]
          calc
            |∑ i : Fin n, vecToReal a i *
                (evaluate (d + 1) (decompTerm p i) S aHat -
                  MvPolynomial.eval (vecToReal a) (decompTerm p i))|
              ≤ ∑ i : Fin n, |vecToReal a i *
                  (evaluate (d + 1) (decompTerm p i) S aHat -
                    MvPolynomial.eval (vecToReal a) (decompTerm p i))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin n, evalErrRadius n s c ε (predictionError S a aHat) (d + 1) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                simp only [vecToReal_apply]
                rw [abs_mul, abs_of_nonneg (boolToReal_nonneg _)]
                exact (mul_le_of_le_one_left (abs_nonneg _) (boolToReal_le_one _)).trans
                  (hsub_est i)
            _ = (n : ℝ) * evalErrRadius n s c ε (predictionError S a aHat) (d + 1) := by simp
            _ ≤ evalErrRadius n s c ε (predictionError S a aHat) (d + 2) := by
                have herr0 : 0 ≤ predictionError S a aHat / (s : ℝ) :=
                  div_nonneg (predictionError_nonneg S a aHat) hs_pos.le
                have h1 : 0 ≤ (2 * c * Real.exp 1 + 1) * ε := by positivity
                have h2 : 0 ≤ 2 * c * Real.exp 1 * (predictionError S a aHat / (s : ℝ)) := by
                  positivity
                have hrew1 : (n : ℝ) * evalErrRadius n s c ε (predictionError S a aHat) (d + 1) =
                    ((2 * c * Real.exp 1 + 1) * ((d : ℝ) + 1) * ε +
                      2 * c * Real.exp 1 * ((d : ℝ) + 1) * (predictionError S a aHat / (s : ℝ))) *
                      (n : ℝ) ^ (d + 2) := by
                  dsimp only [evalErrRadius]
                  rw [pow_succ (n : ℝ) (d + 1)]
                  push_cast
                  ring
                have hrew2 : evalErrRadius n s c ε (predictionError S a aHat) (d + 2) =
                    ((2 * c * Real.exp 1 + 1) * ((d : ℝ) + 2) * ε +
                      2 * c * Real.exp 1 * ((d : ℝ) + 2) * (predictionError S a aHat / (s : ℝ))) *
                      (n : ℝ) ^ (d + 2) := by
                  dsimp only [evalErrRadius]
                  push_cast
                  ring
                rw [hrew1, hrew2]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                nlinarith
        have habs := abs_le.mp hdiff
        constructor <;> linarith
      · have hbi := abs_le.mp (hsub_est i)
        exact linearize_feasible_of_evaluateGood hn hs hc hε a aHat S (d + 1) (decompTerm p i)
          _ _ (hsub_smooth i) (hgood.2 i) (by linarith) (by linarith) lc hlc_i

/-- **Lemma `error_dependence`** (`main.tex:614-650`):
WITHOUT any assumption on the sampling set `S`, every fractional vector `y ∈ [0, 1]^n` satisfying
all linear constraints output by `\textsc{Linearize}` satisfies
`p(y) ∈ [L, U] ± ((4 c e + 2) d (d - 1) ε + 4 c e d (d - 1) (errVal / |S|)) n ^ d`. -/
theorem linearize_error_dependence {n s : ℕ} {c ε errVal : ℝ}
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (herr : 0 ≤ errVal) (S : Fin s → Fin n) (aHat : Fin n → Bool)
    {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (d : ℕ) (p : MvPolynomial (Fin n) ℝ) (L U : ℝ),
      p.totalDegree ≤ d →
      (∀ lc ∈ linearize c ε errVal d p L U S aHat, lc.Satisfies y) →
      L - linErrRadius n s c ε errVal d ≤ MvPolynomial.eval y p ∧
        MvPolynomial.eval y p ≤ U + linErrRadius n s c ε errVal d
  | 0, p, L, U, hdeg, hsat => by
      have hp0 : p.totalDegree = 0 := Nat.eq_zero_of_le_zero hdeg
      have hpc : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp0
      have htop := hsat ⟨p.coeff 0, fun _ ↦ 0, L, U⟩ (by simp [linearize])
      simp only [LinearConstraint.satisfies_iff, mul_zero, Finset.sum_const_zero, add_zero] at htop
      have heval : MvPolynomial.eval y p = p.coeff 0 := by conv_lhs => rw [hpc]; simp
      simp only [linErrRadius, Nat.cast_zero, mul_zero, zero_mul, add_zero, sub_zero, add_zero]
      rw [heval]
      exact htop
  | 1, p, L, U, hdeg, hsat => by
      have htop := hsat ⟨decompConst p, fun i ↦ (decompTerm p i).coeff 0, L, U⟩
        (by simp [linearize])
      simp only [LinearConstraint.satisfies_iff] at htop
      have hlin : MvPolynomial.eval y p =
          decompConst p + ∑ i : Fin n, y i * (decompTerm p i).coeff 0 := by
        rw [eval_decompTerm_eq p y]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdi : (decompTerm p i).totalDegree = 0 :=
          Nat.eq_zero_of_le_zero (totalDegree_decompTerm_le hdeg i)
        have hci : decompTerm p i = MvPolynomial.C ((decompTerm p i).coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdi
        conv_lhs => rw [hci]; simp
      simp only [linErrRadius, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero, sub_zero]
      rw [hlin]
      exact htop
  | d + 2, p, L, U, hdeg, hsat => by
      let eHat (i : Fin n) : ℝ := evaluate (d + 1) (decompTerm p i) S aHat
      let Δsub : ℝ := evalErrRadius n s c ε errVal (d + 1)
      let Δtop : ℝ := evalErrRadius n s c ε errVal (d + 2)
      have htop : L - Δtop ≤ decompConst p + ∑ i : Fin n, y i * eHat i ∧
          decompConst p + ∑ i : Fin n, y i * eHat i ≤ U + Δtop := by
        simpa only [LinearConstraint.satisfies_iff] using
          hsat ⟨decompConst p, eHat, L - Δtop, U + Δtop⟩ (by simp [linearize, eHat, Δtop])
      have hsub_err : ∀ i : Fin n,
          |MvPolynomial.eval y (decompTerm p i) - eHat i| ≤
            Δsub + linErrRadius n s c ε errVal (d + 1) := fun i ↦ by
        have hsat_i : ∀ lc ∈ linearize c ε errVal (d + 1) (decompTerm p i)
            (eHat i - Δsub) (eHat i + Δsub) S aHat, lc.Satisfies y := fun lc hlc ↦
          hsat lc (by
            simp only [linearize, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
            exact Or.inr ⟨i, hlc⟩)
        have hih := linearize_error_dependence hc hε herr S aHat hy (d + 1) (decompTerm p i)
          (eHat i - Δsub) (eHat i + Δsub) (totalDegree_decompTerm_le hdeg i) hsat_i
        rw [abs_le]
        constructor <;> linarith
      have hdiff : |MvPolynomial.eval y p - (decompConst p + ∑ i : Fin n, y i * eHat i)| ≤
          (n : ℝ) * (Δsub + linErrRadius n s c ε errVal (d + 1)) := by
        rw [eval_decompTerm_eq p y]
        have hrew : (decompConst p + ∑ i : Fin n, y i * MvPolynomial.eval y (decompTerm p i)) -
            (decompConst p + ∑ i : Fin n, y i * eHat i) =
            ∑ i : Fin n, y i * (MvPolynomial.eval y (decompTerm p i) - eHat i) := by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm
        rw [hrew]
        calc
          |∑ i : Fin n, y i * (MvPolynomial.eval y (decompTerm p i) - eHat i)|
            ≤ ∑ i : Fin n, |y i * (MvPolynomial.eval y (decompTerm p i) - eHat i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, (Δsub + linErrRadius n s c ε errVal (d + 1)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hy i).1]
              exact (mul_le_of_le_one_left (abs_nonneg _) (hy i).2).trans (hsub_err i)
          _ = (n : ℝ) * (Δsub + linErrRadius n s c ε errVal (d + 1)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hrad : Δtop + (n : ℝ) * (Δsub + linErrRadius n s c ε errVal (d + 1)) ≤
          linErrRadius n s c ε errVal (d + 2) := by
        have hcomb : Δtop + (n : ℝ) * (Δsub + linErrRadius n s c ε errVal (d + 1)) =
            ((2 * c * Real.exp 1 + 1) * ε * (2 * ((d : ℝ) + 2) ^ 2 - 4 * ((d : ℝ) + 2) + 3) +
              2 * c * Real.exp 1 * (errVal / (s : ℝ)) *
                (2 * ((d : ℝ) + 2) ^ 2 - 4 * ((d : ℝ) + 2) + 3)) * (n : ℝ) ^ (d + 2) := by
          dsimp only [Δtop, Δsub, evalErrRadius, linErrRadius]
          rw [pow_succ (n : ℝ) (d + 1)]
          push_cast
          ring
        have hrhs : linErrRadius n s c ε errVal (d + 2) =
            ((2 * c * Real.exp 1 + 1) * ε * (2 * ((d : ℝ) + 2) * (((d : ℝ) + 2) - 1)) +
              2 * c * Real.exp 1 * (errVal / (s : ℝ)) *
                (2 * ((d : ℝ) + 2) * (((d : ℝ) + 2) - 1))) * (n : ℝ) ^ (d + 2) := by
          dsimp only [linErrRadius]
          push_cast
          ring
        rw [hcomb, hrhs]
        have hpoly : 2 * ((d : ℝ) + 2) ^ 2 - 4 * ((d : ℝ) + 2) + 3 ≤
            2 * ((d : ℝ) + 2) * (((d : ℝ) + 2) - 1) := by
          have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith
        have hcoeff1 : 0 ≤ (2 * c * Real.exp 1 + 1) * ε := by positivity
        have hcoeff2 : 0 ≤ 2 * c * Real.exp 1 * (errVal / (s : ℝ)) := by positivity
        have hnd0 : 0 ≤ (n : ℝ) ^ (d + 2) := by positivity
        have hmul1 := mul_le_mul_of_nonneg_left hpoly hcoeff1
        have hmul2 := mul_le_mul_of_nonneg_left hpoly hcoeff2
        exact mul_le_mul_of_nonneg_right (by linarith) hnd0
      have hdiff_le := abs_le.mp hdiff
      constructor <;> linarith

/-! ### Lemma `general_round`: Randomized Rounding for Smooth Polynomials (`main.tex:655-661`) -/

/-- Tight failure bound for randomized rounding of a `c`-smooth degree-`d` polynomial:
the event `|p(z) - p(y)| > (2 c e √f) d n ^ (d - 1/2) √(ln n)` has probability at most
`2 (n ^ d - 1) / ((n - 1) n ^ (2 f))` (`n ≥ 2`, `c ≥ 0`). -/
theorem randomized_rounding_smooth_poly_tight {n f : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : 0 ≤ c) (y : Fin n → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (d : ℕ) (p : MvPolynomial (Fin n) ℝ),
      IsSmooth c d p →
      ((roundingPMF y hy).toOuterMeasure
        {z | (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
              Real.sqrt (Real.log n) <
            |MvPolynomial.eval (vecToReal z) p - MvPolynomial.eval y p|}).toReal ≤
        2 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (2 * f))
  | 0, p, hp => by
      have hp0 : p.totalDegree = 0 := Nat.eq_zero_of_le_zero ((isSmooth_iff c 0 p).mp hp).1
      have hpc : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp0
      have hempty : {z : Fin n → Bool |
          (2 * c * Real.exp 1 * Real.sqrt f) * (0 : ℝ) * (n : ℝ) ^ ((0 : ℝ) - 1 / 2) *
            Real.sqrt (Real.log n) <
          |MvPolynomial.eval (vecToReal z) p - MvPolynomial.eval y p|} = ∅ := by
        ext z
        rw [hpc]
        simp
      simp only [Nat.cast_zero]
      rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      simp
  | d + 1, p, hp => by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      set g : ℝ := 2 * c * Real.exp 1 * Real.sqrt f
      have hg0 : 0 ≤ g := by positivity
      let a : Fin n → ℝ := fun i ↦ MvPolynomial.eval y (decompTerm p i)
      have hsub_smooth : ∀ i : Fin n, IsSmooth c d (decompTerm p i) :=
        fun i ↦ isSmooth_decompTerm hc hp i
      have ha_bound : ∀ i : Fin n, |a i| ≤ 2 * c * Real.exp 1 * (n : ℝ) ^ d := fun i ↦
        abs_eval_le_two_mul_c_mul_e_mul_pow hn hc (hsub_smooth i)
          (fun j ↦ abs_le.mpr ⟨by linarith [(hy j).1], (hy j).2⟩)
      let badLin : Set (Fin n → Bool) :=
        {z | (2 * c * Real.exp 1 * (n : ℝ) ^ d) * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) <
              |∑ i : Fin n, a i * boolToReal (z i) - ∑ i : Fin n, a i * y i|}
      let badSub (i : Fin n) : Set (Fin n → Bool) :=
        {z | g * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) * Real.sqrt (Real.log n) <
              |MvPolynomial.eval (vecToReal z) (decompTerm p i) - a i|}
      have hpow_step : (n : ℝ) ^ ((d : ℝ) + 1 - 1 / 2) = (n : ℝ) ^ d * Real.sqrt n := by
        rw [show (d : ℝ) + 1 - 1 / 2 = (d : ℝ) + 1 / 2 by ring, Real.rpow_add hn_pos,
          Real.rpow_natCast, Real.sqrt_eq_rpow]
      have hpow_mul : (n : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) = (n : ℝ) ^ ((d : ℝ) + 1 - 1 / 2) := by
        rw [show (d : ℝ) + 1 - 1 / 2 = 1 + ((d : ℝ) - 1 / 2) by ring, Real.rpow_add hn_pos,
          Real.rpow_one]
      have hlin_rad : (2 * c * Real.exp 1 * (n : ℝ) ^ d) *
          Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) =
          g * (n : ℝ) ^ ((d : ℝ) + 1 - 1 / 2) * Real.sqrt (Real.log n) := by
        dsimp only [g]
        rw [hpow_step, Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg f)]
        ring
      have hsub : {z : Fin n → Bool |
            g * ((d + 1 : ℕ) : ℝ) * (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) - 1 / 2) *
              Real.sqrt (Real.log n) <
            |MvPolynomial.eval (vecToReal z) p - MvPolynomial.eval y p|} ⊆
          badLin ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)), badSub i := by
        intro z hz
        by_contra hnot
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, not_or, not_exists] at hnot
        have hlin_ok : |∑ i : Fin n, a i * boolToReal (z i) - ∑ i : Fin n, a i * y i| ≤
            g * (n : ℝ) ^ ((d : ℝ) + 1 - 1 / 2) * Real.sqrt (Real.log n) := by
          rw [← hlin_rad]
          simpa only [badLin, Set.mem_ofPred_eq, not_lt] using hnot.1
        have hsub_ok : ∀ i : Fin n, |MvPolynomial.eval (vecToReal z) (decompTerm p i) - a i| ≤
            g * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) * Real.sqrt (Real.log n) := fun i ↦ by
          simpa only [badSub, Set.mem_ofPred_eq, not_lt] using hnot.2 i trivial
        have hdecomp : MvPolynomial.eval (vecToReal z) p - MvPolynomial.eval y p =
            (∑ i : Fin n, a i * boolToReal (z i) - ∑ i : Fin n, a i * y i) +
            ∑ i : Fin n, boolToReal (z i) *
              (MvPolynomial.eval (vecToReal z) (decompTerm p i) - a i) := by
          rw [eval_decompTerm_eq p (vecToReal z), eval_decompTerm_eq p y]
          simp only [a, vecToReal_apply, mul_sub, Finset.sum_sub_distrib]
          have hcomm1 : ∑ i : Fin n, boolToReal (z i) * MvPolynomial.eval y (decompTerm p i) =
              ∑ i : Fin n, MvPolynomial.eval y (decompTerm p i) * boolToReal (z i) :=
            Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          have hcomm2 : ∑ i : Fin n, y i * MvPolynomial.eval y (decompTerm p i) =
              ∑ i : Fin n, MvPolynomial.eval y (decompTerm p i) * y i :=
            Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          linarith
        have hsecond : |∑ i : Fin n, boolToReal (z i) *
            (MvPolynomial.eval (vecToReal z) (decompTerm p i) - a i)| ≤
            g * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) + 1 - 1 / 2) * Real.sqrt (Real.log n) := by
          calc
            |∑ i : Fin n, boolToReal (z i) *
                (MvPolynomial.eval (vecToReal z) (decompTerm p i) - a i)|
              ≤ ∑ i : Fin n, |boolToReal (z i) *
                  (MvPolynomial.eval (vecToReal z) (decompTerm p i) - a i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin n,
                  (g * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) * Real.sqrt (Real.log n)) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (boolToReal_nonneg _)]
                exact (mul_le_of_le_one_left (abs_nonneg _) (boolToReal_le_one _)).trans
                  (hsub_ok i)
            _ = (n : ℝ) * (g * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) * Real.sqrt (Real.log n)) := by
                simp
            _ = g * (d : ℝ) * ((n : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2)) * Real.sqrt (Real.log n) := by
                ring
            _ = g * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) + 1 - 1 / 2) * Real.sqrt (Real.log n) := by
                rw [hpow_mul]
        have htotal : |MvPolynomial.eval (vecToReal z) p - MvPolynomial.eval y p| ≤
            g * ((d + 1 : ℕ) : ℝ) * (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) - 1 / 2) *
              Real.sqrt (Real.log n) := by
          rw [hdecomp]
          have htri := abs_add_le
            (∑ i : Fin n, a i * boolToReal (z i) - ∑ i : Fin n, a i * y i)
            (∑ i : Fin n, boolToReal (z i) *
              (MvPolynomial.eval (vecToReal z) (decompTerm p i) - a i))
          have hsum_eq :
              g * (n : ℝ) ^ ((d : ℝ) + 1 - 1 / 2) * Real.sqrt (Real.log n) +
                g * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) + 1 - 1 / 2) * Real.sqrt (Real.log n) =
              g * ((d + 1 : ℕ) : ℝ) * (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) - 1 / 2) *
                Real.sqrt (Real.log n) := by
            push_cast
            ring
          linarith
        exact not_lt_of_ge htotal hz
      have hbadLin : ((roundingPMF y hy).toOuterMeasure badLin).toReal ≤ 2 / (n : ℝ) ^ (2 * f) :=
        randomized_rounding_linear_tight (f := f) hn (by positivity) a y hy ha_bound
      have hbadSub : ∀ i : Fin n, ((roundingPMF y hy).toOuterMeasure (badSub i)).toReal ≤
          2 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (2 * f)) := fun i ↦
        randomized_rounding_smooth_poly_tight hn hc y hy d (decompTerm p i) (hsub_smooth i)
      have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          (roundingPMF y hy).toOuterMeasure (badSub i) ≠ ⊤ :=
        fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      have hunion : (roundingPMF y hy).toOuterMeasure
          {z | g * ((d + 1 : ℕ) : ℝ) * (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) - 1 / 2) *
            Real.sqrt (Real.log n) < |MvPolynomial.eval (vecToReal z) p - MvPolynomial.eval y p|} ≤
          (roundingPMF y hy).toOuterMeasure badLin +
            ∑ i : Fin n, (roundingPMF y hy).toOuterMeasure (badSub i) := by
        refine (MeasureTheory.measure_mono hsub).trans
          ((MeasureTheory.measure_union_le _ _).trans ?_)
        gcongr
        exact MeasureTheory.measure_biUnion_finset_le (μ := (roundingPMF y hy).toOuterMeasure)
          Finset.univ badSub
      have htoReal : ((roundingPMF y hy).toOuterMeasure
          {z | g * ((d + 1 : ℕ) : ℝ) * (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) - 1 / 2) *
            Real.sqrt (Real.log n) <
            |MvPolynomial.eval (vecToReal z) p - MvPolynomial.eval y p|}).toReal ≤
          ((roundingPMF y hy).toOuterMeasure badLin).toReal +
            ∑ i : Fin n, ((roundingPMF y hy).toOuterMeasure (badSub i)).toReal := by
        have h1 := ENNReal.toReal_le_add hunion
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (ENNReal.sum_ne_top.mpr hfin)
        rwa [ENNReal.toReal_sum hfin] at h1
      have hsum_sub : ∑ i : Fin n, ((roundingPMF y hy).toOuterMeasure (badSub i)).toReal ≤
          (n : ℝ) * (2 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (2 * f))) := by
        calc
          ∑ i : Fin n, ((roundingPMF y hy).toOuterMeasure (badSub i)).toReal
            ≤ ∑ _i : Fin n, (2 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (2 * f))) :=
              Finset.sum_le_sum fun i _ ↦ hbadSub i
          _ = (n : ℝ) * (2 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (2 * f))) := by simp
      have halg : 2 / (n : ℝ) ^ (2 * f) +
          (n : ℝ) * (2 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (2 * f))) =
          2 * ((n : ℝ) ^ (d + 1) - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (2 * f)) := by
        rw [pow_succ]
        field_simp
        ring
      linarith

/-- **Lemma `general_round`** (`main.tex:655-661`,
Arora–Karger–Karpinski): for a `c`-smooth degree-`d` polynomial `p`, `n ≥ 2`, `f ≥ 1`, `c ≥ 0`,
and `y ∈ [0, 1]^n`, independent Bernoulli randomized rounding `z` satisfies
`|p(z) - p(y)| ≤ g * d * n ^ (d - 1/2) * √(ln n)` (where `g = 2 c e √f`) with probability at least
`1 - n ^ (d - f)`. -/
theorem randomized_rounding_smooth_poly {n d f : ℕ} (hn : 2 ≤ n) (hf : 1 ≤ f)
    {c : ℝ} (hc : 0 ≤ c) (p : MvPolynomial (Fin n) ℝ) (hp : IsSmooth c d p)
    (y : Fin n → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    1 - (n : ℝ) ^ ((d : ℤ) - (f : ℤ)) ≤
      ((roundingPMF y hy).toOuterMeasure
        {z | |MvPolynomial.eval (vecToReal z) p - MvPolynomial.eval y p| ≤
              (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
                Real.sqrt (Real.log n)}).toReal := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have htight := randomized_rounding_smooth_poly_tight (f := f) hn hc y hy d p hp
  have h2le : (2 : ℝ) ≤ (n : ℝ) ^ f := by
    have h1 : (2 : ℕ) ≤ n ^ f :=
      calc
        2 ≤ n := hn
        _ = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ f := Nat.pow_le_pow_right (by omega) hf
    exact_mod_cast h1
  have hbound : 2 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (2 * f)) ≤
      (n : ℝ) ^ ((d : ℤ) - (f : ℤ)) := by
    rw [zpow_sub₀ hn_pos.ne', zpow_natCast, zpow_natCast]
    have hpow2f : (n : ℝ) ^ (2 * f) = (n : ℝ) ^ f * (n : ℝ) ^ f := by rw [two_mul, pow_add]
    have hpos_f : (0 : ℝ) < (n : ℝ) ^ f := by positivity
    have hnum_le : 2 * ((n : ℝ) ^ d - 1) ≤ (n : ℝ) ^ f * (n : ℝ) ^ d := by
      have : 2 * ((n : ℝ) ^ d - 1) ≤ 2 * (n : ℝ) ^ d := by linarith
      nlinarith [pow_nonneg hn_pos.le d]
    calc
      2 * ((n : ℝ) ^ d - 1) / (((n : ℝ) - 1) * (n : ℝ) ^ (2 * f))
        ≤ ((n : ℝ) ^ f * (n : ℝ) ^ d) / (((n : ℝ) - 1) * (n : ℝ) ^ (2 * f)) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ ((n : ℝ) ^ f * (n : ℝ) ^ d) / (1 * (n : ℝ) ^ (2 * f)) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact mul_le_mul_of_nonneg_right hn1 (by positivity)
      _ = (n : ℝ) ^ d / (n : ℝ) ^ f := by
          rw [one_mul, hpow2f]
          field_simp
  let good : Set (Fin n → Bool) :=
    {z | |MvPolynomial.eval (vecToReal z) p - MvPolynomial.eval y p| ≤
          (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
            Real.sqrt (Real.log n)}
  have hcompl : goodᶜ =
      {z | (2 * c * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
            Real.sqrt (Real.log n) <
          |MvPolynomial.eval (vecToReal z) p - MvPolynomial.eval y p|} := by
    ext z
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (roundingPMF y hy) good
  rw [hcompl] at hadd
  linarith

end Papers.arxiv_2402_02062
