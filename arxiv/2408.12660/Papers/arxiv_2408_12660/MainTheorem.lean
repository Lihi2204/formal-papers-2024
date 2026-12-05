module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, Bruce Fang, Pico Gilman, Raul
   Marquez, Steven J. Miller, Beni Prapashtica, Daeyoung Son, Saad Waheed, Janine Wang, "A
   closed formula for linear recurrences with constant coefficients", arXiv:2408.12660v2,
   https://arxiv.org/abs/2408.12660v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12660.Defs
public import Papers.arxiv_2408_12660.KappaRecurrence
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Main Closed Formula for Linear Recurrences with Constant Coefficients

This module proves `Theorem \ref{main_theorem}` of the paper (`\eqref{subset_formula_kappa}`),
combining the generalized Binet decomposition from `PaperLib.Algebra.LinearRecurrence.Basic`
and `TauCeti.Algebra.LinearRecurrence.ClosedForm` with `coeff_eval_mul_pow_recurrence` from
`KappaRecurrence`.

We establish:
* `binet_closed_formula_ge_rootMultiplicity_zero`: general formula over any characteristic-zero
  field where `E.charPoly` splits, valid for all `n ≥ E.charPoly.rootMultiplicity 0` without
  assuming `E.charPoly.coeff 0 ≠ 0`.
* `binet_closed_formula_of_splits`: full formula for all `n : ℕ` when `E.charPoly.Splits` and
  `E.charPoly.coeff 0 ≠ 0`.
* `main_theorem`: `Theorem \ref{main_theorem}` over `ℂ` assuming `E.charPoly.coeff 0 ≠ 0`
  (equivalently `a_j ≠ 0` when `0 < E.order`).
* `errata_zero_coeff_counterexample`: explicit counterexample showing why the nonzero
  constant-term hypothesis `E.charPoly.coeff 0 ≠ 0` (omitted in the preprint) is necessary for
  the formula and for any generalized Binet expansion at all `n ≥ 0`.

## Main declarations

* `Papers.«arxiv-2408.12660».binet_closed_formula_ge_rootMultiplicity_zero`
* `Papers.«arxiv-2408.12660».binet_closed_formula_of_splits`
* `Papers.«arxiv-2408.12660».eq_sum_binetPoly_eval_mul_pow`,
  `Papers.«arxiv-2408.12660».eq_binetPoly_of_sum_eval_mul_pow`
* `Papers.«arxiv-2408.12660».main_theorem`
* `Papers.«arxiv-2408.12660».errata_zero_coeff_counterexample`

## Source correspondence

* `main_theorem`: `Papers.«arxiv-2408.12660».main_theorem`,
  `Papers.«arxiv-2408.12660».main_theorem_of_paperCoeff_ne_zero`
* `subset_formula_kappa`: `Papers.«arxiv-2408.12660».main_theorem`,
  `Papers.«arxiv-2408.12660».binet_closed_formula_of_splits`,
  `Papers.«arxiv-2408.12660».eq_sum_binetPoly_eval_mul_pow`,
  `Papers.«arxiv-2408.12660».eq_binetPoly_of_sum_eval_mul_pow`
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2408_12660

section PolynomialEvalHelper

private lemma poly_eval_eq_sum_Icc {K : Type*} [CommRing K] {P : K[X]} {m : ℕ}
    (hm : 0 < m) (hdeg : P.degree < m) (x : K) :
    P.eval x = ∑ i ∈ Finset.Icc 1 m, P.coeff (m - i) * x ^ (m - i) := by
  have hnat : P.natDegree < m := by
    by_cases hP : P = 0
    · simpa [hP] using hm
    · exact Polynomial.natDegree_lt_iff_degree_lt hP |>.mpr (by exact_mod_cast hdeg)
  have hsum : P = ∑ d ∈ Finset.range m, Polynomial.monomial d (P.coeff d) := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < m
    · rw [Finset.sum_eq_single k]
      · simp
      · intro d _ hdk
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hdk.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr hk))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [Finset.mem_range] at hd
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
  conv_lhs => rw [hsum]
  rw [Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_monomial]
  refine Finset.sum_bij (fun d _ ↦ m - d) ?_ ?_ ?_ ?_
  · intro d hd
    have hd' := Finset.mem_range.mp hd
    rw [Finset.mem_Icc]
    omega
  · intro d₁ hd₁ d₂ hd₂ heq
    have h₁ := Finset.mem_range.mp hd₁
    have h₂ := Finset.mem_range.mp hd₂
    omega
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    exact ⟨m - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro d hd
    have hd' := Finset.mem_range.mp hd
    rw [Nat.sub_sub_self hd'.le]

end PolynomialEvalHelper

section GeneralField

/-- For `0 < E.order`, the constant coefficient of `E.charPoly` is nonzero if and only if
`paperCoeff E E.order ≠ 0` (`a_j ≠ 0`). -/
theorem charPoly_coeff_zero_ne_zero_iff_paperCoeff_ne_zero {R : Type*} [CommRing R]
    (E : LinearRecurrence R) (h : 0 < E.order) :
    E.charPoly.coeff 0 ≠ 0 ↔ paperCoeff E E.order ≠ 0 := by
  rw [E.charPoly_coeff_zero_of_order_pos h, coeffs_eq_paperCoeff, Nat.sub_zero, neg_ne_zero]

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Over any characteristic-zero field `K` where `E.charPoly` splits, every solution `c` of `E`
satisfies the closed formula over the nonzero characteristic roots for all
`n ≥ E.charPoly.rootMultiplicity 0`, without requiring `E.charPoly.coeff 0 ≠ 0`. -/
theorem binet_closed_formula_ge_rootMultiplicity_zero (E : LinearRecurrence K)
    (hsplit : E.charPoly.Splits) {c : ℕ → K} (hc : E.IsSolution c) {n : ℕ}
    (hn : E.charPoly.rootMultiplicity 0 ≤ n) :
    c n = ∑ r ∈ E.charPoly.roots.toFinset.erase 0,
      ∑ i ∈ Finset.Icc 1 (E.charPoly.rootMultiplicity r),
        closedKappa E c r i * (n : K) ^ (E.charPoly.rootMultiplicity r - i) * r ^ n := by
  obtain ⟨P, hPdeg, hPeq⟩ :=
    (E.isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero hsplit).mp hc
  rw [hPeq n hn]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_ne0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
  have hr_roots : r ∈ E.charPoly.roots := Multiset.mem_toFinset.mp (Finset.mem_erase.mp hr).2
  have hm_pos : 0 < E.charPoly.rootMultiplicity r :=
    (Polynomial.rootMultiplicity_pos E.charPoly_monic.ne_zero).mpr
      ((Polynomial.mem_roots E.charPoly_monic.ne_zero).mp hr_roots)
  rw [poly_eval_eq_sum_Icc hm_pos (hPdeg r hr_roots hr_ne0) (n : K), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_Icc.mp hi
  rw [coeff_eval_mul_pow_recurrence E c P hPdeg hPeq hr hi'.1 hi'.2]

/-- Closed formula over a splitting field of characteristic zero: when `E.charPoly.Splits` and
`E.charPoly.coeff 0 ≠ 0`, `c n` equals the explicit closed sum over all characteristic roots for
every `n : ℕ`. -/
theorem binet_closed_formula_of_splits (E : LinearRecurrence K) (hsplit : E.charPoly.Splits)
    (h0 : E.charPoly.coeff 0 ≠ 0) {c : ℕ → K} (hc : E.IsSolution c) (n : ℕ) :
    c n = ∑ r ∈ E.charPoly.roots.toFinset,
      ∑ i ∈ Finset.Icc 1 (E.charPoly.rootMultiplicity r),
        closedKappa E c r i * (n : K) ^ (E.charPoly.rootMultiplicity r - i) * r ^ n := by
  have hm0 : E.charPoly.rootMultiplicity 0 = 0 := by
    refine Polynomial.rootMultiplicity_eq_zero ?_
    rwa [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]
  have hnot : (0 : K) ∉ E.charPoly.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots E.charPoly_monic.ne_zero,
      Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]
    exact h0
  rw [← Finset.erase_eq_of_notMem hnot]
  exact binet_closed_formula_ge_rootMultiplicity_zero E hsplit hc (hm0 ▸ Nat.zero_le n)

/-- Generalized Binet polynomial expansion: when `E.charPoly.Splits` and `E.charPoly.coeff 0 ≠ 0`,
every solution `c` of `E` satisfies `c n = ∑ r ∈ roots.toFinset, (binetPoly E c r).eval n * r^n`
for all `n : ℕ`. -/
theorem eq_sum_binetPoly_eval_mul_pow (E : LinearRecurrence K) (hsplit : E.charPoly.Splits)
    (h0 : E.charPoly.coeff 0 ≠ 0) {c : ℕ → K} (hc : E.IsSolution c) (n : ℕ) :
    c n = ∑ r ∈ E.charPoly.roots.toFinset, (binetPoly E c r).eval (n : K) * r ^ n := by
  rw [binet_closed_formula_of_splits E hsplit h0 hc n]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [binetPoly_eval, Finset.sum_mul]

/-- Uniqueness of the characteristic-root polynomial `binetPoly E c r`: if `E.charPoly.Splits` and
`E.charPoly.coeff 0 ≠ 0`, any family `P : K → K[X]` satisfying
`∀ n, c n = ∑ r ∈ E.charPoly.roots.toFinset, (P r).eval n * r ^ n` agrees with `binetPoly E c r`
at every characteristic root `r ∈ E.charPoly.roots.toFinset`. -/
theorem eq_binetPoly_of_sum_eval_mul_pow (E : LinearRecurrence K) (hsplit : E.charPoly.Splits)
    (h0 : E.charPoly.coeff 0 ≠ 0) {c : ℕ → K} (hc : E.IsSolution c) {P : K → K[X]}
    (hP : ∀ n : ℕ, c n = ∑ r ∈ E.charPoly.roots.toFinset, (P r).eval (n : K) * r ^ n)
    {r : K} (hr : r ∈ E.charPoly.roots.toFinset) :
    P r = binetPoly E c r := by
  have hs : ∀ θ ∈ E.charPoly.roots.toFinset, θ ≠ 0 := by
    intro θ hθ hzero
    subst hzero
    have hroot := (Polynomial.mem_roots E.charPoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hθ)
    exact h0 (Polynomial.coeff_zero_eq_eval_zero E.charPoly ▸ hroot)
  have heq : ∀ n : ℕ,
      ∑ θ ∈ E.charPoly.roots.toFinset, (P θ).eval (n : K) * θ ^ n =
        ∑ θ ∈ E.charPoly.roots.toFinset, (binetPoly E c θ).eval (n : K) * θ ^ n :=
    fun n ↦ (hP n).symm.trans (eq_sum_binetPoly_eval_mul_pow E hsplit h0 hc n)
  exact (TauCeti.sum_eval_mul_pow_eq_iff hs).mp heq r hr

end GeneralField

section ComplexMainTheorem

/-- Closed-form generalized Binet formula over `ℂ`: for any linear recurrence `E` over `ℂ` with
nonzero constant term `E.charPoly.coeff 0 ≠ 0` (equivalently `a_j ≠ 0` when `0 < E.order`), and
any solution `c : ℕ → ℂ` of `E`,
`c n = ∑ r ∈ E.charPoly.roots.toFinset, ∑ i ∈ Icc 1 m_r, closedKappa E c r i * n^(m_r - i) * r^n`
for every `n : ℕ`. -/
theorem main_theorem (E : LinearRecurrence ℂ) (h0 : E.charPoly.coeff 0 ≠ 0) {c : ℕ → ℂ}
    (hc : E.IsSolution c) (n : ℕ) :
    c n = ∑ r ∈ E.charPoly.roots.toFinset,
      ∑ i ∈ Finset.Icc 1 (E.charPoly.rootMultiplicity r),
        closedKappa E c r i * (n : ℂ) ^ (E.charPoly.rootMultiplicity r - i) * r ^ n :=
  binet_closed_formula_of_splits E (IsAlgClosed.splits E.charPoly) h0 hc n

/-- Closed-form generalized Binet formula over `ℂ` phrased with `0 < E.order` and
`paperCoeff E E.order ≠ 0` (`a_j ≠ 0`). -/
theorem main_theorem_of_paperCoeff_ne_zero (E : LinearRecurrence ℂ) (hord : 0 < E.order)
    (haj : paperCoeff E E.order ≠ 0) {c : ℕ → ℂ} (hc : E.IsSolution c) (n : ℕ) :
    c n = ∑ r ∈ E.charPoly.roots.toFinset,
      ∑ i ∈ Finset.Icc 1 (E.charPoly.rootMultiplicity r),
        closedKappa E c r i * (n : ℂ) ^ (E.charPoly.rootMultiplicity r - i) * r ^ n :=
  main_theorem E ((charPoly_coeff_zero_ne_zero_iff_paperCoeff_ne_zero E hord).mpr haj) hc n

end ComplexMainTheorem

section CounterexampleAndWitness

/-- Counterexample when `a_j = 0`: for the order-`2` linear recurrence
`c_n = 0 * c_{n-1} + 0 * c_{n-2}` with `c_0 = 0, c_1 = 1` (`c_n = 0` for `n ≥ 2`), `0 < E.order`
and `E.IsSolution c` hold, yet `E.charPoly.coeff 0 = 0`, no generalized Binet expansion
`c_n = ∑_r P_r(n) r^n` exists for all `n ≥ 0`, and the closed sum evaluates to `0 ≠ 1 = c 1` at
`n = 1`. -/
theorem errata_zero_coeff_counterexample :
    let E : LinearRecurrence ℂ := ⟨2, ![0, 0]⟩
    let c : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0
    0 < E.order ∧ E.IsSolution c ∧ E.charPoly.coeff 0 = 0 ∧
      (¬ ∃ P : ℂ → ℂ[X], ∀ n : ℕ,
        c n = ∑ r ∈ E.charPoly.roots.toFinset, (P r).eval (n : ℂ) * r ^ n) ∧
      (∑ r ∈ E.charPoly.roots.toFinset,
        ∑ i ∈ Finset.Icc 1 (E.charPoly.rootMultiplicity r),
          closedKappa E c r i * (1 : ℂ) ^ (E.charPoly.rootMultiplicity r - i) * r ^ 1) ≠ c 1 := by
  let E : LinearRecurrence ℂ := ⟨2, ![0, 0]⟩
  let c : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0
  have hord : 0 < E.order := by decide
  have hsol : E.IsSolution c := by
    intro n
    have hneq : n + 2 ≠ 1 := by omega
    simp [E, c, hneq]
  have hchar : E.charPoly = Polynomial.X ^ 2 := by
    simp [E, LinearRecurrence.charPoly, Fin.sum_univ_two, Polynomial.monomial_one_right_eq_X_pow]
  have hc0 : E.charPoly.coeff 0 = 0 := by
    simp [hchar]
  have hroots : E.charPoly.roots.toFinset = {0} := by
    ext r
    simp [hchar]
  have hno_binet : ¬ ∃ P : ℂ → ℂ[X], ∀ n : ℕ,
      c n = ∑ r ∈ E.charPoly.roots.toFinset, (P r).eval (n : ℂ) * r ^ n := by
    rintro ⟨P, hP⟩
    have h1 := hP 1
    rw [hroots, Finset.sum_singleton, pow_one, mul_zero] at h1
    simp [c] at h1
  have hformula_ne : (∑ r ∈ E.charPoly.roots.toFinset,
      ∑ i ∈ Finset.Icc 1 (E.charPoly.rootMultiplicity r),
        closedKappa E c r i * (1 : ℂ) ^ (E.charPoly.rootMultiplicity r - i) * r ^ 1) ≠ c 1 := by
    rw [hroots, Finset.sum_singleton]
    simp [c]
  exact ⟨hord, hsol, hc0, hno_binet, hformula_ne⟩

end CounterexampleAndWitness

end Papers.arxiv_2408_12660
