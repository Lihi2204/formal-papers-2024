

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "A Picard
   little theorem for entire functions of matrices", arXiv:2412.08678,
   https://arxiv.org/abs/2412.08678, DOI: https://doi.org/10.4171/EM/562. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.AttainedRamification
public import PaperLib.Analysis.Nevanlinna.ExponentialPolynomial
public import PaperLib.Analysis.Nevanlinna.SineClassification
public import Papers.arxiv_2412_08678.Auxiliary

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 4 Examples: Polynomials, Sinusoidal Functions, and Exponential Polynomials

This module formalizes Section 4 (`Examples`) of Oleg Mushkarov and Nikolai Nikolov, *"A Picard
little theorem for entire functions of matrices"* (`Elem. Math.` 81 (2026), 34–39,
`arXiv:2412.08678`, DOI `10.4171/EM/562`), under standard Lean axioms:

1. **Example 1 (`main.tex:331-342`)**:
   - **(i)** Every quadratic complex polynomial `P : ℂ[X]` (`P.natDegree = 2`) has a unique
     attained totally ramified value `P.eval (-P.coeff 1 / (2 * P.coeff 2))`.
   - **(ii)** For every integer `k ≥ 2`, the polynomial `P(z) = z ^ k * (z - 1)` has no attained
     totally ramified values (`Complex.attainedTotallyRamifiedValues P.eval = ∅`), proved via
     derivative root analysis and `deriv (deriv P.eval)` at the nonzero critical point
     `k / (k + 1)`.
   - **(iii)** For any non-constant polynomial `P : ℂ[X]` (`1 ≤ P.natDegree`) and any attained
     totally ramified value `a`, the roots of `P - C a` contribute at least `P.natDegree / 2` to
     the zeros of `P.derivative` counted with multiplicity, from which
     `(Complex.attainedTotallyRamifiedValues P.eval).Subsingleton` and `.ncard ≤ 1` follow
     directly.
2. **Example 2 (`main.tex:345-354`)**:
   - The sinusoidal entire function `f(z) = ((a - b) / 2) * sin (c * z + d) + (a + b) / 2`
     (`a ≠ b`, `c ≠ 0`) has derivative `0` iff `sin (c * z + d) = ±1`, has attained totally
     ramified values `{a, b}`, and has order at most `1`.
   - Conversely, every entire function of order at most `1` with
     `attainedTotallyRamifiedValues f = {a, b}` (`a ≠ b`) has this sinusoidal form.
3. **Example 3 (`main.tex:356-367`)**:
   - Picard's great theorem corollary: a transcendental entire function has at most one finite
     fiber, and in that case admits the normal form `f = a + P * exp g` (`P` monic, `g`
     non-constant entire).
   - Characterization of attained totally ramified values of `a + P * exp g`, and deduction of
     Fact 7 (any non-constant entire function omitting a value has no attained totally ramified
     values) from Example 3 (`P = 1` in the transcendental case, Fundamental Theorem of Algebra in
     the polynomial case).

## Main declarations

* `Papers.arxiv_2412_08678.example1_quadratic_deriv_eq_zero_iff`
* `Papers.arxiv_2412_08678.example1_quadratic_sub_eval_eq`
* `Papers.arxiv_2412_08678.example1_quadratic_attainedTotallyRamifiedValues`
* `Papers.arxiv_2412_08678.example1_quadratic_ncard_attainedTotallyRamifiedValues`
* `Papers.arxiv_2412_08678.example1_pow_sub_one_deriv`
* `Papers.arxiv_2412_08678.example1_pow_sub_one_attainedTotallyRamifiedValues`
* `Papers.arxiv_2412_08678.example1_poly_derivative_multiplicity_sum_nat`
* `Papers.arxiv_2412_08678.example1_poly_derivative_multiplicity_sum`
* `Papers.arxiv_2412_08678.example1_poly_attainedTotallyRamifiedValues_subsingleton`
* `Papers.arxiv_2412_08678.example1_poly_ncard_attainedTotallyRamifiedValues_le_one`
* `Papers.arxiv_2412_08678.example2_sin_deriv_eq`
* `Papers.arxiv_2412_08678.example2_sin_deriv_iff`
* `Papers.arxiv_2412_08678.example2_sin_attainedTotallyRamifiedValues`
* `Papers.arxiv_2412_08678.example2_sin_order_le_one`
* `Papers.arxiv_2412_08678.example2_order_le_one_classification`
* `Papers.arxiv_2412_08678.example2_order_le_one_iff`
* `Papers.arxiv_2412_08678.example3_subsingleton_finite_fiber`
* `Papers.arxiv_2412_08678.example3_factorization_of_finite_fiber`
* `Papers.arxiv_2412_08678.example3_attainedTotallyRamified_add_poly_mul_exp`
* `Papers.arxiv_2412_08678.example3_attainedTotallyRamifiedValues_add_poly_mul_exp_eq_singleton`
* `Papers.arxiv_2412_08678.example3_attainedTotallyRamifiedValues_add_poly_mul_exp_eq_empty`
* `Papers.arxiv_2412_08678.example3_fact7_deduction`
* `Papers.arxiv_2412_08678.example3_fact7_attainedTotallyRamifiedValues_eq_empty`
-/

public section

namespace Papers.arxiv_2412_08678

open Polynomial

/-! ### Example 1: Polynomials (`main.tex:331-342`) -/

section Example1

private lemma quadratic_coeff_two_ne_zero {P : ℂ[X]} (hdeg : P.natDegree = 2) :
    P.coeff 2 ≠ 0 := by
  have hne : P ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hlc : P.leadingCoeff ≠ 0 := P.leadingCoeff_ne_zero.mpr hne
  rwa [Polynomial.leadingCoeff, hdeg] at hlc

private lemma quadratic_eq_coeffs {P : ℂ[X]} (hdeg : P.natDegree = 2) :
    P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X +
      Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 := by
  have hsum := P.as_sum_range_C_mul_X_pow
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  simpa [pow_zero, pow_one, mul_one, add_assoc] using hsum

private lemma quadratic_eval_eq {P : ℂ[X]} (hdeg : P.natDegree = 2) (w : ℂ) :
    P.eval w = P.coeff 0 + P.coeff 1 * w + P.coeff 2 * w ^ 2 := by
  conv_lhs => rw [quadratic_eq_coeffs hdeg]
  simp

/-- **Example 1(i), critical point (`main.tex:331-332`)**: for any quadratic complex polynomial
`P : ℂ[X]` (`P.natDegree = 2`), the derivative vanishes at `z` if and only if
`z = -P.coeff 1 / (2 * P.coeff 2)`. -/
theorem example1_quadratic_deriv_eq_zero_iff {P : ℂ[X]} (hdeg : P.natDegree = 2) (z : ℂ) :
    P.derivative.eval z = 0 ↔ z = -P.coeff 1 / (2 * P.coeff 2) := by
  have hc2 : P.coeff 2 ≠ 0 := quadratic_coeff_two_ne_zero hdeg
  have hP := quadratic_eq_coeffs hdeg
  have hderiv : P.derivative.eval z = P.coeff 1 + 2 * P.coeff 2 * z := by
    have hP' : P.derivative = Polynomial.C (P.coeff 1) + Polynomial.C (2 * P.coeff 2) *
        Polynomial.X := by
      conv_lhs => rw [hP]
      simp [map_ofNat]
      ring
    rw [hP']
    simp
  rw [hderiv]
  have h2c2 : 2 * P.coeff 2 ≠ 0 := mul_ne_zero two_ne_zero hc2
  constructor
  · intro hz
    have hmul : z * (2 * P.coeff 2) = -P.coeff 1 := by linear_combination hz
    exact eq_div_of_mul_eq h2c2 hmul
  · intro hz
    rw [hz]
    field_simp [h2c2]
    ring

/-- **Example 1(i), completing the square (`main.tex:331-332`)**: for any quadratic polynomial
`P : ℂ[X]`, `P.eval z - P.eval z₀ = P.coeff 2 * (z - z₀) ^ 2` where
`z₀ = -P.coeff 1 / (2 * P.coeff 2)`. -/
theorem example1_quadratic_sub_eval_eq {P : ℂ[X]} (hdeg : P.natDegree = 2) (z : ℂ) :
    P.eval z - P.eval (-P.coeff 1 / (2 * P.coeff 2)) =
      P.coeff 2 * (z - -P.coeff 1 / (2 * P.coeff 2)) ^ 2 := by
  have hc2 : P.coeff 2 ≠ 0 := quadratic_coeff_two_ne_zero hdeg
  rw [quadratic_eval_eq hdeg z, quadratic_eval_eq hdeg (-P.coeff 1 / (2 * P.coeff 2))]
  field_simp [hc2]
  ring

/-- **Example 1(i) (`main.tex:331-332`)**: any quadratic complex polynomial `P : ℂ[X]` has
precisely one attained totally ramified value, namely `P.eval (-P.coeff 1 / (2 * P.coeff 2))`. -/
theorem example1_quadratic_attainedTotallyRamifiedValues {P : ℂ[X]} (hdeg : P.natDegree = 2) :
    Complex.attainedTotallyRamifiedValues P.eval =
      {P.eval (-P.coeff 1 / (2 * P.coeff 2))} := by
  set z₀ : ℂ := -P.coeff 1 / (2 * P.coeff 2)
  have hc2 : P.coeff 2 ≠ 0 := quadratic_coeff_two_ne_zero hdeg
  ext a
  rw [Complex.mem_attainedTotallyRamifiedValues, Complex.isAttainedTotallyRamified_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨z, hza⟩, hram⟩
    have hdz : deriv P.eval z = 0 := hram z hza
    rw [P.deriv, example1_quadratic_deriv_eq_zero_iff hdeg] at hdz
    rw [← hza, hdz]
  · rintro rfl
    refine ⟨⟨z₀, rfl⟩, fun z hz ↦ ?_⟩
    have hsq : P.coeff 2 * (z - z₀) ^ 2 = 0 := by
      rw [← example1_quadratic_sub_eval_eq hdeg z, hz, sub_self]
    have hzz₀ : z = z₀ :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left hc2))
    rw [P.deriv, example1_quadratic_deriv_eq_zero_iff hdeg]
    exact hzz₀

/-- **Example 1(i), cardinality (`main.tex:331-332`)**: any quadratic complex polynomial
`P : ℂ[X]` has exactly one attained totally ramified value (`ncard = 1`). -/
theorem example1_quadratic_ncard_attainedTotallyRamifiedValues {P : ℂ[X]}
    (hdeg : P.natDegree = 2) :
    (Complex.attainedTotallyRamifiedValues P.eval).ncard = 1 := by
  rw [example1_quadratic_attainedTotallyRamifiedValues hdeg, Set.ncard_singleton]

/-- **Example 1(ii), derivative formula (`main.tex:334-335`)**: for `k ≥ 2`, the derivative of
`P(z) = z ^ k * (z - 1)` is `z ^ (k - 1) * (((k : ℂ) + 1) * z - k)`. -/
theorem example1_pow_sub_one_deriv {k : ℕ} (hk : 2 ≤ k) (z : ℂ) :
    deriv (fun w : ℂ ↦ w ^ k * (w - 1)) z = z ^ (k - 1) * (((k : ℂ) + 1) * z - (k : ℂ)) := by
  have hd : HasDerivAt (fun w : ℂ ↦ w ^ k * (w - 1))
      (((k : ℂ) * z ^ (k - 1)) * (z - 1) + z ^ k * 1) z :=
    (hasDerivAt_pow k z).fun_mul ((hasDerivAt_id z).sub_const 1)
  rw [hd.deriv]
  have hpow : z ^ k = z ^ (k - 1) * z := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
  rw [hpow]
  ring

private lemma example1_pow_sub_one_second_deriv_crit {k : ℕ} (hk : 2 ≤ k) :
    deriv (deriv (fun w : ℂ ↦ w ^ k * (w - 1))) ((k : ℂ) / ((k : ℂ) + 1)) ≠ 0 := by
  set z₀ : ℂ := (k : ℂ) / ((k : ℂ) + 1)
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : (k : ℂ) + 1 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_add_one_ne_zero k
  have hz₀_ne : z₀ ≠ 0 := div_ne_zero hk_ne hk1_ne
  have hcrit : ((k : ℂ) + 1) * z₀ - (k : ℂ) = 0 := by
    dsimp only [z₀]
    field_simp [hk1_ne]
    ring
  have hderiv_eq : deriv (fun w : ℂ ↦ w ^ k * (w - 1)) =
      fun w : ℂ ↦ w ^ (k - 1) * (((k : ℂ) + 1) * w - (k : ℂ)) :=
    funext (example1_pow_sub_one_deriv hk)
  have hd2 : HasDerivAt (fun w : ℂ ↦ w ^ (k - 1) * (((k : ℂ) + 1) * w - (k : ℂ)))
      ((((k - 1 : ℕ) : ℂ) * z₀ ^ (k - 1 - 1)) * (((k : ℂ) + 1) * z₀ - (k : ℂ)) +
        z₀ ^ (k - 1) * ((k : ℂ) + 1)) z₀ := by
    refine (hasDerivAt_pow (k - 1) z₀).fun_mul ?_
    simpa using ((hasDerivAt_id z₀).const_mul ((k : ℂ) + 1)).sub_const (k : ℂ)
  rw [hderiv_eq, hd2.deriv, hcrit, mul_zero, zero_add]
  exact mul_ne_zero (pow_ne_zero _ hz₀_ne) hk1_ne

/-- **Example 1(ii) (`main.tex:334-335`)**: for every `k ≥ 2`, the polynomial
`P(z) = z ^ k * (z - 1)` has no attained totally ramified values. -/
theorem example1_pow_sub_one_attainedTotallyRamifiedValues {k : ℕ} (hk : 2 ≤ k) :
    Complex.attainedTotallyRamifiedValues
      ((Polynomial.X ^ k * (Polynomial.X - 1) : ℂ[X]).eval) = ∅ := by
  classical
  let P : ℂ[X] := Polynomial.X ^ k * (Polynomial.X - 1)
  have hP_eval : ∀ w : ℂ, P.eval w = w ^ k * (w - 1) := fun w ↦ by simp [P]
  have hP_fun : P.eval = fun w : ℂ ↦ w ^ k * (w - 1) := funext hP_eval
  have hP_deg : P.natDegree = k + 1 := by
    have hXk_ne : (Polynomial.X ^ k : ℂ[X]) ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
    have hX1_ne : (Polynomial.X - 1 : ℂ[X]) ≠ 0 := (Polynomial.monic_X_sub_C 1).ne_zero
    rw [show P = Polynomial.X ^ k * (Polynomial.X - 1) from rfl,
      Polynomial.natDegree_mul hXk_ne hX1_ne, Polynomial.natDegree_X_pow,
      show (Polynomial.X - 1 : ℂ[X]) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.natDegree_X_sub_C]
  ext a
  simp only [Set.mem_empty_iff_false, iff_false, Complex.mem_attainedTotallyRamifiedValues]
  intro ha
  have hram := (Complex.isAttainedTotallyRamified_iff.mp ha).2
  have ha_ne0 : a ≠ 0 := by
    rintro rfl
    have h1_eval : P.eval 1 = 0 := by rw [hP_eval 1]; ring
    have h1_deriv : deriv P.eval 1 = 0 := hram 1 h1_eval
    rw [hP_fun, example1_pow_sub_one_deriv hk] at h1_deriv
    norm_num at h1_deriv
  let Q : ℂ[X] := P - Polynomial.C a
  have hQ_deg : Q.natDegree = k + 1 := by
    dsimp only [Q]
    rw [Polynomial.natDegree_sub_C, hP_deg]
  have hQ_ne0 : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ_deg
  have hk1_ne : (k : ℂ) + 1 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_add_one_ne_zero k
  set z₀ : ℂ := (k : ℂ) / ((k : ℂ) + 1)
  have hQ_roots_eq : ∀ w ∈ Q.roots, w = z₀ := by
    intro w hw
    have hQw : Q.IsRoot w := (Polynomial.mem_roots hQ_ne0).mp hw
    have hPw : P.eval w = a := sub_eq_zero.mp (by simpa [Q] using hQw)
    have hw_ne0 : w ≠ 0 := by
      rintro rfl
      rw [hP_eval 0] at hPw
      simp [show k ≠ 0 by omega] at hPw
      exact ha_ne0 hPw.symm
    have hdw : deriv P.eval w = 0 := hram w hPw
    rw [hP_fun, example1_pow_sub_one_deriv hk] at hdw
    have hlin : ((k : ℂ) + 1) * w - (k : ℂ) = 0 :=
      (mul_eq_zero.mp hdw).resolve_left (pow_ne_zero _ hw_ne0)
    have hmul : w * ((k : ℂ) + 1) = (k : ℂ) := by linear_combination hlin
    exact eq_div_of_mul_eq hk1_ne hmul
  have hQ'_eq : Q.derivative = P.derivative := by simp [Q]
  have hQ''_eval : Q.derivative.derivative.eval z₀ ≠ 0 := by
    rw [hQ'_eq, ← P.derivative.deriv]
    have hP'_eq : P.derivative.eval = deriv P.eval := funext fun w ↦ (P.deriv (x := w)).symm
    rw [hP'_eq, hP_fun]
    exact example1_pow_sub_one_second_deriv_crit hk
  have hQ'_ne0 : Q.derivative ≠ 0 := by
    intro h0
    rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero] at hQ''_eval
    exact hQ''_eval rfl
  have hQ''_ne0 : Q.derivative.derivative ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hQ''_eval
    exact hQ''_eval rfl
  have hmult1 : Q.rootMultiplicity z₀ - 1 ≤ Q.derivative.rootMultiplicity z₀ :=
    Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Q z₀ hQ'_ne0
  have hmult2 :
      Q.derivative.rootMultiplicity z₀ - 1 ≤ Q.derivative.derivative.rootMultiplicity z₀ :=
    Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
      Q.derivative z₀ hQ''_ne0
  have hmult_second0 : Q.derivative.derivative.rootMultiplicity z₀ = 0 :=
    Polynomial.rootMultiplicity_eq_zero hQ''_eval
  have hmult_le2 : Q.rootMultiplicity z₀ ≤ 2 := by omega
  have hQ_cards : Q.roots.card = k + 1 := IsAlgClosed.card_roots_eq_natDegree.trans hQ_deg
  have hQ_count : Q.roots.card = Q.roots.count z₀ := by
    rw [Multiset.eq_replicate_of_mem hQ_roots_eq, Multiset.card_replicate,
      Multiset.count_replicate]
    simp
  rw [Polynomial.count_roots] at hQ_count
  omega

/-- **Example 1(ii), function-form corollary (`main.tex:334-335`)**: for `k ≥ 2`, the function
`fun z : ℂ ↦ z ^ k * (z - 1)` has no attained totally ramified values. -/
theorem example1_pow_sub_one_eval_attainedTotallyRamifiedValues {k : ℕ} (hk : 2 ≤ k) :
    Complex.attainedTotallyRamifiedValues (fun z : ℂ ↦ z ^ k * (z - 1)) = ∅ := by
  have heq : (fun z : ℂ ↦ z ^ k * (z - 1)) =
      (Polynomial.X ^ k * (Polynomial.X - 1) : ℂ[X]).eval := by
    ext z
    simp
  rw [heq]
  exact example1_pow_sub_one_attainedTotallyRamifiedValues hk

/-- **Example 1(iii), natural-number root-multiplicity sum inequality (`main.tex:337-342`)**: if
`P : ℂ[X]` is non-constant (`1 ≤ P.natDegree`) and `a` is an attained totally ramified value of
`P.eval`, then the zeros of `P - C a` contribute at least `P.natDegree / 2` to the zeros of
`P.derivative` counted with multiplicity. -/
theorem example1_poly_derivative_multiplicity_sum_nat {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree)
    {a : ℂ} (ha : Complex.IsAttainedTotallyRamified P.eval a) :
    P.natDegree ≤
      2 * ∑ z ∈ (P - Polynomial.C a).roots.toFinset, P.derivative.rootMultiplicity z := by
  classical
  let Q : ℂ[X] := P - Polynomial.C a
  have hQ_deg : Q.natDegree = P.natDegree := Polynomial.natDegree_sub_C
  have hQ_ne0 : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ_deg; omega
  have hP'_ne0 : P.derivative ≠ 0 := by
    intro h0
    have hd0 := Polynomial.derivative_eq_zero.mp h0
    omega
  have hQ'_eq : Q.derivative = P.derivative := by simp [Q]
  have hQ_cards : Q.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree.trans hQ_deg
  have hsum_Q : ∑ z ∈ Q.roots.toFinset, Q.rootMultiplicity z = P.natDegree := by
    simpa [Polynomial.count_roots, hQ_cards] using Multiset.toFinset_sum_count_eq Q.roots
  have hterm : ∀ z ∈ Q.roots.toFinset,
      Q.rootMultiplicity z ≤ 2 * P.derivative.rootMultiplicity z := by
    intro z hz
    have hQz : Q.IsRoot z := (Polynomial.mem_roots hQ_ne0).mp (Multiset.mem_toFinset.mp hz)
    have hPz : P.eval z = a := sub_eq_zero.mp (by simpa [Q] using hQz)
    have hdPz : P.derivative.eval z = 0 := by
      have hd := (Complex.isAttainedTotallyRamified_iff.mp ha).2 z hPz
      rwa [P.deriv] at hd
    have hdQz : Q.derivative.eval z = 0 := by rwa [hQ'_eq]
    have hm2 : 2 ≤ Q.rootMultiplicity z :=
      (Polynomial.one_lt_rootMultiplicity_iff_isRoot hQ_ne0).mpr ⟨hQz, hdQz⟩
    have hsub1 : Q.rootMultiplicity z - 1 ≤ P.derivative.rootMultiplicity z := by
      rw [← hQ'_eq]
      exact Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Q z
        (hQ'_eq ▸ hP'_ne0)
    omega
  calc P.natDegree = ∑ z ∈ Q.roots.toFinset, Q.rootMultiplicity z := hsum_Q.symm
    _ ≤ ∑ z ∈ Q.roots.toFinset, 2 * P.derivative.rootMultiplicity z := Finset.sum_le_sum hterm
    _ = 2 * ∑ z ∈ Q.roots.toFinset, P.derivative.rootMultiplicity z := (Finset.mul_sum _ _ _).symm

/-- **Example 1(iii), real root-multiplicity sum inequality (`main.tex:337-342`)**: if `P : ℂ[X]`
is non-constant (`1 ≤ P.natDegree`) and `a` is an attained totally ramified value of `P.eval`,
then `(P.natDegree : ℝ) / 2 ≤
∑ z ∈ (P - Polynomial.C a).roots.toFinset, (P.derivative.rootMultiplicity z : ℝ)`. -/
theorem example1_poly_derivative_multiplicity_sum {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree)
    {a : ℂ} (ha : Complex.IsAttainedTotallyRamified P.eval a) :
    (P.natDegree : ℝ) / 2 ≤
      ∑ z ∈ (P - Polynomial.C a).roots.toFinset, (P.derivative.rootMultiplicity z : ℝ) := by
  have hnat := example1_poly_derivative_multiplicity_sum_nat hdeg ha
  have hreal : (P.natDegree : ℝ) ≤
      2 * ∑ z ∈ (P - Polynomial.C a).roots.toFinset, (P.derivative.rootMultiplicity z : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Example 1(iii) (`main.tex:337-342`)**: any non-constant polynomial `P : ℂ[X]` has at most
one attained totally ramified value, deduced directly from the root-multiplicity sum inequality
`example1_poly_derivative_multiplicity_sum`. -/
theorem example1_poly_attainedTotallyRamifiedValues_subsingleton {P : ℂ[X]}
    (hdeg : 1 ≤ P.natDegree) :
    (Complex.attainedTotallyRamifiedValues P.eval).Subsingleton := by
  classical
  intro a ha b hb
  by_contra hab
  have ha' : Complex.IsAttainedTotallyRamified P.eval a :=
    Complex.mem_attainedTotallyRamifiedValues.mp ha
  have hb' : Complex.IsAttainedTotallyRamified P.eval b :=
    Complex.mem_attainedTotallyRamifiedValues.mp hb
  let Q₁ : ℂ[X] := P - Polynomial.C a
  let Q₂ : ℂ[X] := P - Polynomial.C b
  let S₁ : Finset ℂ := Q₁.roots.toFinset
  let S₂ : Finset ℂ := Q₂.roots.toFinset
  let R' : Finset ℂ := P.derivative.roots.toFinset
  have hQ₁_ne0 : Q₁ ≠ 0 := fun h0 ↦ by
    have hd : Q₁.natDegree = P.natDegree := Polynomial.natDegree_sub_C
    simp [h0] at hd; omega
  have hQ₂_ne0 : Q₂ ≠ 0 := fun h0 ↦ by
    have hd : Q₂.natDegree = P.natDegree := Polynomial.natDegree_sub_C
    simp [h0] at hd; omega
  have hP'_ne0 : P.derivative ≠ 0 := fun h0 ↦ by
    have hd0 := Polynomial.derivative_eq_zero.mp h0
    omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hPa : P.eval z = a := sub_eq_zero.mp (by
      simpa [Q₁] using (Polynomial.mem_roots hQ₁_ne0).mp (Multiset.mem_toFinset.mp hz₁))
    have hPb : P.eval z = b := sub_eq_zero.mp (by
      simpa [Q₂] using (Polynomial.mem_roots hQ₂_ne0).mp (Multiset.mem_toFinset.mp hz₂))
    exact hab (hPa.symm.trans hPb)
  have hsub₁ : S₁ ⊆ R' := by
    intro z hz
    have hPa : P.eval z = a := sub_eq_zero.mp (by
      simpa [Q₁] using (Polynomial.mem_roots hQ₁_ne0).mp (Multiset.mem_toFinset.mp hz))
    have hdPz : P.derivative.eval z = 0 := by
      have hd := (Complex.isAttainedTotallyRamified_iff.mp ha').2 z hPa
      rwa [P.deriv] at hd
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP'_ne0).mpr hdPz)
  have hsub₂ : S₂ ⊆ R' := by
    intro z hz
    have hPb : P.eval z = b := sub_eq_zero.mp (by
      simpa [Q₂] using (Polynomial.mem_roots hQ₂_ne0).mp (Multiset.mem_toFinset.mp hz))
    have hdPz : P.derivative.eval z = 0 := by
      have hd := (Complex.isAttainedTotallyRamified_iff.mp hb').2 z hPb
      rwa [P.deriv] at hd
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP'_ne0).mpr hdPz)
  have hsum_a := example1_poly_derivative_multiplicity_sum hdeg ha'
  have hsum_b := example1_poly_derivative_multiplicity_sum hdeg hb'
  have hsum_R' : ∑ z ∈ R', (P.derivative.rootMultiplicity z : ℝ) =
      (P.derivative.roots.card : ℝ) := by
    exact_mod_cast (by
      simpa [R', Polynomial.count_roots] using Multiset.toFinset_sum_count_eq P.derivative.roots)
  have hunion_le :
      (∑ z ∈ S₁, (P.derivative.rootMultiplicity z : ℝ)) +
        (∑ z ∈ S₂, (P.derivative.rootMultiplicity z : ℝ)) ≤
        (P.natDegree : ℝ) - 1 := by
    rw [← Finset.sum_union hdisj]
    have hle_R' :
        ∑ z ∈ S₁ ∪ S₂, (P.derivative.rootMultiplicity z : ℝ) ≤
          ∑ z ∈ R', (P.derivative.rootMultiplicity z : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub₁ hsub₂)
        fun _ _ _ ↦ Nat.cast_nonneg _
    have hcard_le : (P.derivative.roots.card : ℝ) ≤ (P.natDegree : ℝ) - 1 := by
      have hcard_nat : P.derivative.roots.card ≤ P.natDegree - 1 :=
        (Polynomial.card_roots' P.derivative).trans (Polynomial.natDegree_derivative_le P)
      have h1_le : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hdeg
      have hcard_r : (P.derivative.roots.card : ℝ) ≤ ((P.natDegree - 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      rwa [Nat.cast_sub hdeg, Nat.cast_one] at hcard_r
    exact hle_R'.trans (hsum_R' ▸ hcard_le)
  dsimp only [S₁, S₂, Q₁, Q₂] at hunion_le
  linarith

/-- **Example 1(iii), cardinality bound (`main.tex:337-342`)**: any non-constant polynomial
`P : ℂ[X]` satisfies `(Complex.attainedTotallyRamifiedValues P.eval).ncard ≤ 1`. -/
theorem example1_poly_ncard_attainedTotallyRamifiedValues_le_one {P : ℂ[X]}
    (hdeg : 1 ≤ P.natDegree) :
    (Complex.attainedTotallyRamifiedValues P.eval).ncard ≤ 1 := by
  rcases (example1_poly_attainedTotallyRamifiedValues_subsingleton hdeg).eq_empty_or_singleton
      with h | ⟨a, h⟩ <;> simp [h]

end Example1

/-! ### Example 2: Sinusoidal Functions (`main.tex:345-354`) -/

section Example2

/-- **Example 2, derivative formula (`main.tex:345-349`)**: for
`f(z) = ((a - b) / 2) * sin (c * z + d) + (a + b) / 2`,
`deriv f z = (a - b) * c / 2 * Complex.cos (c * z + d)`. -/
theorem example2_sin_deriv_eq (a b c d z : ℂ) :
    deriv (fun w ↦ (a - b) / 2 * Complex.sin (c * w + d) + (a + b) / 2) z =
      (a - b) * c / 2 * Complex.cos (c * z + d) := by
  have hlin : HasDerivAt (fun w : ℂ ↦ c * w + d) (c * 1) z :=
    ((hasDerivAt_id z).const_mul c).add_const d
  have hsin : HasDerivAt (fun w : ℂ ↦ Complex.sin (c * w + d))
      (Complex.cos (c * z + d) * (c * 1)) z :=
    hlin.csin
  have hf : HasDerivAt (fun w ↦ (a - b) / 2 * Complex.sin (c * w + d) + (a + b) / 2)
      ((a - b) / 2 * (Complex.cos (c * z + d) * (c * 1))) z :=
    (hsin.const_mul ((a - b) / 2)).add_const ((a + b) / 2)
  rw [hf.deriv]
  ring

/-- **Example 2, critical-point equivalence (`main.tex:347-349`)**: when `a ≠ b` and `c ≠ 0`,
`deriv f z = 0` holds if and only if
`Complex.sin (c * z + d) = 1 ∨ Complex.sin (c * z + d) = -1`. -/
theorem example2_sin_deriv_iff {a b c : ℂ} (hab : a ≠ b) (hc : c ≠ 0) (d z : ℂ) :
    deriv (fun w ↦ (a - b) / 2 * Complex.sin (c * w + d) + (a + b) / 2) z = 0 ↔
      Complex.sin (c * z + d) = 1 ∨ Complex.sin (c * z + d) = -1 := by
  rw [example2_sin_deriv_eq]
  have hcoeff : (a - b) * c / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) hc) two_ne_zero
  rw [mul_eq_zero, or_iff_right hcoeff]
  have hpyth := Complex.sin_sq_add_cos_sq (c * z + d)
  constructor
  · intro hcos
    rw [hcos] at hpyth
    norm_num at hpyth
    exact hpyth
  · intro hsin
    have hsq1 : Complex.sin (c * z + d) ^ 2 = 1 := by
      rcases hsin with h | h <;> rw [h] <;> norm_num
    rw [hsq1] at hpyth
    exact sq_eq_zero_iff.mp (by linear_combination hpyth)

/-- **Example 2 (`main.tex:345-350`)**: for `a ≠ b` and `c ≠ 0`, the function
`f(z) = ((a - b) / 2) * sin (c * z + d) + (a + b) / 2` has attained totally ramified values
precisely `{a, b}`. -/
theorem example2_sin_attainedTotallyRamifiedValues {a b c : ℂ} (hab : a ≠ b) (hc : c ≠ 0)
    (d : ℂ) :
    Complex.attainedTotallyRamifiedValues
        (fun w ↦ (a - b) / 2 * Complex.sin (c * w + d) + (a + b) / 2) =
      {a, b} := by
  have hab_sub : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hcoeff : (a - b) / 2 ≠ 0 := div_ne_zero hab_sub two_ne_zero
  ext v
  rw [Complex.mem_attainedTotallyRamifiedValues, Complex.isAttainedTotallyRamified_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨z, hfz⟩, hram⟩
    have hdz : deriv (fun w ↦ (a - b) / 2 * Complex.sin (c * w + d) + (a + b) / 2) z = 0 :=
      hram z hfz
    rw [example2_sin_deriv_iff hab hc d z] at hdz
    rcases hdz with h1 | hm1
    · left
      rw [← hfz, h1]
      ring
    · right
      rw [← hfz, hm1]
      ring
  · rintro (hva | hvb)
    · rw [hva]
      refine ⟨⟨((Real.pi / 2 : ℂ) - d) / c, ?_⟩, fun z hfz ↦ ?_⟩
      · have harg : c * (((Real.pi / 2 : ℂ) - d) / c) + d = (Real.pi / 2 : ℂ) := by
          field_simp [hc]
          ring
        rw [harg, Complex.sin_pi_div_two]
        ring
      · have hdiff : (a - b) / 2 * (Complex.sin (c * z + d) - 1) = 0 := by
          linear_combination hfz
        have hsin1 : Complex.sin (c * z + d) = 1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcoeff)
        exact (example2_sin_deriv_iff hab hc d z).mpr (Or.inl hsin1)
    · rw [hvb]
      refine ⟨⟨(-(Real.pi / 2 : ℂ) - d) / c, ?_⟩, fun z hfz ↦ ?_⟩
      · have harg : c * ((-(Real.pi / 2 : ℂ) - d) / c) + d = -(Real.pi / 2 : ℂ) := by
          field_simp [hc]
          ring
        rw [harg, Complex.sin_neg, Complex.sin_pi_div_two]
        ring
      · have hdiff : (a - b) / 2 * (Complex.sin (c * z + d) + 1) = 0 := by
          linear_combination hfz
        have hsinm1 : Complex.sin (c * z + d) = -1 :=
          add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hdiff).resolve_left hcoeff)
        exact (example2_sin_deriv_iff hab hc d z).mpr (Or.inr hsinm1)

/-- **Example 2, entirety (`main.tex:345-353`)**: the sinusoidal function
`fun w ↦ (a - b) / 2 * Complex.sin (c * w + d) + (a + b) / 2` is entire. -/
theorem example2_sin_differentiable (a b c d : ℂ) :
    Differentiable ℂ (fun w ↦ (a - b) / 2 * Complex.sin (c * w + d) + (a + b) / 2) :=
  (((((differentiable_id.const_mul c).add_const d).csin).const_mul ((a - b) / 2)).add_const
    ((a + b) / 2))

/-- **Example 2, order bound (`main.tex:350-353`)**: every sinusoidal function
`fun w ↦ (a - b) / 2 * Complex.sin (c * w + d) + (a + b) / 2` has order at most `1`
(`TauCeti.OrderLE _ 1`). -/
theorem example2_sin_order_le_one (a b c d : ℂ) :
    TauCeti.OrderLE
      (fun z ↦ (a - b) / 2 * Complex.sin (c * z + d) + (a + b) / 2) 1 := by
  have hsin_eq :
      (fun z : ℂ ↦ (a - b) / 2 * Complex.sin (c * z + d) + (a + b) / 2) =
        fun z : ℂ ↦
          ((a - b) / 2 * (Complex.I / 2) * Complex.exp (-d * Complex.I)) *
              Complex.exp (-(c * Complex.I) * z) +
            (-((a - b) / 2 * (Complex.I / 2) * Complex.exp (d * Complex.I))) *
              Complex.exp ((c * Complex.I) * z) +
            (a + b) / 2 := by
    ext z
    rw [Complex.sin]
    have h1 : Complex.exp (-(c * z + d) * Complex.I) =
        Complex.exp (-d * Complex.I) * Complex.exp (-(c * Complex.I) * z) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have h2 : Complex.exp ((c * z + d) * Complex.I) =
        Complex.exp (d * Complex.I) * Complex.exp ((c * Complex.I) * z) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [h1, h2]
    ring
  rw [hsin_eq]
  exact (((TauCeti.orderLE_cexp_mul (-(c * Complex.I))).const_mul _).add
    ((TauCeti.orderLE_cexp_mul (c * Complex.I)).const_mul _)).add
    (TauCeti.orderLE_const _ 1)

/-- **Example 2, order-`≤ 1` classification (`main.tex:350-353`)**: if `f : ℂ → ℂ` is entire of
order at most `1` (`TauCeti.OrderLE f 1`) and has attained totally ramified values `{a, b}`
(`a ≠ b`), then `f(z) = ((a - b) / 2) * sin (c * z + d) + (a + b) / 2` for some `c ≠ 0` and
`d : ℂ`. -/
theorem example2_order_le_one_classification {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hord : TauCeti.OrderLE f 1) {a b : ℂ} (hab : a ≠ b)
    (hatr : Complex.attainedTotallyRamifiedValues f = {a, b}) :
    ∃ c d : ℂ, c ≠ 0 ∧ ∀ z : ℂ, f z = (a - b) / 2 * Complex.sin (c * z + d) + (a + b) / 2 := by
  have ha : Complex.IsAttainedTotallyRamified f a := by
    rw [← Complex.mem_attainedTotallyRamifiedValues, hatr]
    exact Set.mem_insert a {b}
  have hb : Complex.IsAttainedTotallyRamified f b := by
    rw [← Complex.mem_attainedTotallyRamifiedValues, hatr]
    exact Set.mem_insert_of_mem a (Set.mem_singleton b)
  exact Complex.exists_eq_sin_of_orderLE_one_of_two_attainedTotallyRamified hf hord hab ha hb

/-- **Example 2, order-`≤ 1` characterization (`main.tex:345-354`)**: among entire functions `f`
of order at most `1` (`TauCeti.OrderLE f 1`), `Complex.attainedTotallyRamifiedValues f = {a, b}`
(`a ≠ b`) holds if and only if `f` has the sinusoidal form
`((a - b) / 2) * sin (c * z + d) + (a + b) / 2` with `c ≠ 0`. -/
theorem example2_order_le_one_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hord : TauCeti.OrderLE f 1) {a b : ℂ} (hab : a ≠ b) :
    Complex.attainedTotallyRamifiedValues f = {a, b} ↔
      ∃ c d : ℂ, c ≠ 0 ∧ ∀ z : ℂ, f z = (a - b) / 2 * Complex.sin (c * z + d) + (a + b) / 2 := by
  constructor
  · exact example2_order_le_one_classification hf hord hab
  · rintro ⟨c, d, hc, hfeq⟩
    have hfun : f = fun w ↦ (a - b) / 2 * Complex.sin (c * w + d) + (a + b) / 2 := funext hfeq
    rw [hfun]
    exact example2_sin_attainedTotallyRamifiedValues hab hc d

end Example2

/-! ### Example 3: Transcendental Entire Functions and Fact 7 (`main.tex:356-367`) -/

section Example3

/-- **Example 3, Picard's Great Theorem (`main.tex:356-359`)**: for any transcendental entire
function `f` (`Complex.IsTranscendentalEntire f`), there is at most one `a : ℂ` such that the
equation `f z = a` has finitely many roots. -/
theorem example3_subsingleton_finite_fiber {f : ℂ → ℂ} (hf : Complex.IsTranscendentalEntire f) :
    {a : ℂ | {z : ℂ | f z = a}.Finite}.Subsingleton :=
  Complex.subsingleton_finite_fiber_of_transcendental hf.differentiable hf.isTranscendental

/-- **Example 3, exponential-polynomial normal form (`main.tex:359-360`)**: if a transcendental
entire function `f` takes `a : ℂ` only finitely many times, then `f z = a + P.eval z * exp (g z)`
for a monic polynomial `P : ℂ[X]` and a non-constant entire function `g : ℂ → ℂ`. -/
theorem example3_factorization_of_finite_fiber {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f) {a : ℂ} (hfin : {z : ℂ | f z = a}.Finite) :
    ∃ (P : ℂ[X]) (g : ℂ → ℂ),
      P.Monic ∧ Differentiable ℂ g ∧ (¬ ∃ c, ∀ z, g z = c) ∧
        ∀ z, f z = a + P.eval z * Complex.exp (g z) :=
  Complex.exists_poly_mul_exp_of_finite_fiber hf.differentiable hf.isTranscendental hfin

/-- **Example 3, characterization of totally ramified values (`main.tex:360-364`)**: for monic
`P : ℂ[X]` and non-constant entire `g : ℂ → ℂ`, `b` is an attained totally ramified value of
`fun z ↦ a + P.eval z * Complex.exp (g z)` iff `b = a`, `1 ≤ P.natDegree`, and every zero of `P`
has multiplicity at least `2`. -/
theorem example3_attainedTotallyRamified_add_poly_mul_exp {a : ℂ} {P : ℂ[X]} (hP : P.Monic)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg_nc : ¬ ∃ c, ∀ z, g z = c) (b : ℂ) :
    Complex.IsAttainedTotallyRamified (fun z ↦ a + P.eval z * Complex.exp (g z)) b ↔
      b = a ∧ 1 ≤ P.natDegree ∧ ∀ z, P.eval z = 0 → 2 ≤ P.rootMultiplicity z :=
  Complex.isAttainedTotallyRamified_add_poly_mul_exp_iff hP hg hg_nc b

/-- **Example 3, singleton attained ramified set (`main.tex:360-364`)**: for monic `P : ℂ[X]`
with `1 ≤ P.natDegree` and all roots of multiplicity `≥ 2`, and non-constant entire `g : ℂ → ℂ`,
`Complex.attainedTotallyRamifiedValues (fun z ↦ a + P.eval z * Complex.exp (g z)) = {a}`. -/
theorem example3_attainedTotallyRamifiedValues_add_poly_mul_exp_eq_singleton {a : ℂ} {P : ℂ[X]}
    (hP : P.Monic) {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg_nc : ¬ ∃ c, ∀ z, g z = c)
    (hdeg : 1 ≤ P.natDegree) (hmult : ∀ z, P.eval z = 0 → 2 ≤ P.rootMultiplicity z) :
    Complex.attainedTotallyRamifiedValues (fun z ↦ a + P.eval z * Complex.exp (g z)) = {a} := by
  ext b
  rw [Complex.mem_attainedTotallyRamifiedValues,
    example3_attainedTotallyRamified_add_poly_mul_exp hP hg hg_nc b, Set.mem_singleton_iff]
  exact ⟨fun ⟨hb, _⟩ ↦ hb, fun hb ↦ ⟨hb, hdeg, hmult⟩⟩

/-- **Example 3, empty attained ramified set (`main.tex:360-364`)**: for monic `P : ℂ[X]`
failing either `1 ≤ P.natDegree` or multiplicity `≥ 2` at all roots, and non-constant entire
`g : ℂ → ℂ`,
`Complex.attainedTotallyRamifiedValues (fun z ↦ a + P.eval z * Complex.exp (g z)) = ∅`. -/
theorem example3_attainedTotallyRamifiedValues_add_poly_mul_exp_eq_empty {a : ℂ} {P : ℂ[X]}
    (hP : P.Monic) {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg_nc : ¬ ∃ c, ∀ z, g z = c)
    (hnot : ¬ (1 ≤ P.natDegree ∧ ∀ z, P.eval z = 0 → 2 ≤ P.rootMultiplicity z)) :
    Complex.attainedTotallyRamifiedValues (fun z ↦ a + P.eval z * Complex.exp (g z)) = ∅ := by
  ext b
  rw [Complex.mem_attainedTotallyRamifiedValues,
    example3_attainedTotallyRamified_add_poly_mul_exp hP hg hg_nc b, Set.mem_empty_iff_false,
    iff_false]
  intro ⟨_, hcond⟩
  exact hnot hcond

/-- **Example 3, deduction of Fact 7 (`main.tex:364-366` and `main.tex:269`)**: if a non-constant
entire function `f : ℂ → ℂ` omits a value `a`, then `f` has no attained totally ramified values
(deduced via `P = 1` in the `a + P * exp g` normal form when `f` is transcendental, and via the
Fundamental Theorem of Algebra when `f` is a polynomial). -/
theorem example3_fact7_deduction {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ¬ ∃ c : ℂ, ∀ z, f z = c) {a : ℂ} (ha : ∀ z, f z ≠ a) :
    ∀ b : ℂ, ¬ Complex.IsAttainedTotallyRamified f b := by
  intro b hb
  by_cases hpoly : ∃ P : ℂ[X], f = P.eval
  · obtain ⟨P, rfl⟩ := hpoly
    have hdeg1 : 1 ≤ P.natDegree := by
      by_contra! hlt
      have h0 : P.natDegree = 0 := by omega
      exact hnc ⟨P.coeff 0, fun z ↦ by rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp⟩
    have hdeg_sub : 0 < (P - Polynomial.C a).degree := by
      have hdegP : 0 < P.degree := by
        have hP_ne0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)
        rw [Polynomial.degree_eq_natDegree hP_ne0]
        exact_mod_cast hdeg1
      rwa [Polynomial.degree_sub_C hdegP]
    obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg_sub
    exact ha z₀ (sub_eq_zero.mp (by simpa using hz₀))
  · have hf_trans : Complex.IsTranscendentalEntire f :=
      Complex.isTranscendentalEntire_iff.mpr ⟨hf, fun P hP ↦ hpoly ⟨P, hP⟩⟩
    have hfin : {z : ℂ | f z = a}.Finite := by
      have hemp : {z : ℂ | f z = a} = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦ ha z hz
      rw [hemp]
      exact Set.finite_empty
    obtain ⟨P, g, hP, hg, hg_nc, hfac⟩ := example3_factorization_of_finite_fiber hf_trans hfin
    have hP_deg0 : P.natDegree = 0 := by
      by_contra! hpos
      have hdegP : 0 < P.degree := by
        rw [Polynomial.degree_eq_natDegree hP.ne_zero]
        exact_mod_cast Nat.pos_of_ne_zero hpos
      obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdegP
      have hPz₀ : P.eval z₀ = 0 := by simpa using hz₀
      exact ha z₀ (by rw [hfac z₀, hPz₀, zero_mul, add_zero])
    have hP1 : P = 1 := by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hP_deg0
      have hlc : P.coeff 0 = 1 := by
        have h1 : P.leadingCoeff = 1 := hP
        rwa [Polynomial.leadingCoeff, hP_deg0] at h1
      rw [hC, hlc, map_one]
    have hfeq : f = fun z ↦ a + (1 : ℂ[X]).eval z * Complex.exp (g z) := funext fun z ↦ by
      rw [hfac z, hP1]
    rw [hfeq] at hb
    have hchar := (example3_attainedTotallyRamified_add_poly_mul_exp
      (Polynomial.monic_one : (1 : ℂ[X]).Monic) hg hg_nc b).mp hb
    have hdeg_one : (1 : ℂ[X]).natDegree = 0 := Polynomial.natDegree_one
    omega

/-- **Example 3, set-equality form of Fact 7 (`main.tex:364-366`)**: if a non-constant entire
function `f : ℂ → ℂ` omits a value `a`, then `Complex.attainedTotallyRamifiedValues f = ∅`. -/
theorem example3_fact7_attainedTotallyRamifiedValues_eq_empty {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hnc : ¬ ∃ c : ℂ, ∀ z, f z = c) {a : ℂ} (ha : ∀ z, f z ≠ a) :
    Complex.attainedTotallyRamifiedValues f = ∅ := by
  ext b
  simp only [Complex.mem_attainedTotallyRamifiedValues, Set.mem_empty_iff_false, iff_false]
  exact example3_fact7_deduction hf hnc ha b

end Example3

end Papers.arxiv_2412_08678
