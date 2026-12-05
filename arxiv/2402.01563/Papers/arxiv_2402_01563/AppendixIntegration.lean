module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Appendix Trigonometric and Unit-Circle Rational Integrals

This module formalizes the trigonometric and unit-circle rational integral evaluations from
Section 8.3 (Lemmas 8, 9, and 10) of Sergiy Shklyar, *First-order planar autoregressive model*
(`arXiv:2402.01563v1`).

## Main declarations

* `integral_inv_add_cos_add_sin`: evaluation of
  `∫_{-1/2}^{1/2} (A + B cos(2π t) + C sin(2π t))⁻¹ dt = (√(A² - B² - C²))⁻¹` for `0 < A` and
  `B² + C² < A²`.
* `neg_div_add_sqrt_sub_sq_eq_ite`: algebraic equivalence for the autoregressive root
  `α = -B / (A + √(A² - B²))` when `|B| < A`.
* `abs_neg_div_add_sqrt_sub_sq_lt_one`: strict unit-disk bound `|α| < 1` for
  `α = -B / (A + √(A² - B²))` when `|B| < A`.
* `integral_exp_div_add_cos`: Fourier integral evaluation
  `∫_{-1/2}^{1/2} exp(2π i n t) / (A + B cos(2π t)) dt = α^{|n|} / √(A² - B²)` for `|B| < A`.
* `integral_cos_div_add_cos`: real cosine specialization of `integral_exp_div_add_cos`.
* `integral_exp_div_sub_mul_exp`: unit-circle rational Fourier integral
  `∫_{-1/2}^{1/2} exp(2π i n ν) / (A - B exp(2π i ν)) dν` for `‖A‖ ≠ ‖B‖`.
* `integral_exp_div_one_sub_mul_exp_pow`: higher-pole unit-circle Fourier integral
  `∫_{-1/2}^{1/2} exp(2π i (k - n₂) ν) / (1 - b exp(2π i ν))^{k + 1} dν` for `|b| < 1`.
* `integral_add_mul_exp_pow_mul_exp_div_one_sub_mul_exp_pow`: evaluation of
  `∫_{-1/2}^{1/2} (a + c exp(2π i ν))^{n₁} exp(-2π i n₂ ν) / (1 - b exp(2π i ν))^{n₁ + 1} dν`
  as a finite binomial sum under the four linear stability inequalities.

## Source correspondence

* Section 8.3, Lemma 8:
  `integral_inv_add_cos_add_sin`, `neg_div_add_sqrt_sub_sq_eq_ite`,
  `abs_neg_div_add_sqrt_sub_sq_lt_one`, `integral_exp_div_add_cos`, `integral_cos_div_add_cos`.
* Section 8.3, Lemma 9:
  `integral_exp_div_sub_mul_exp`.
* Section 8.3, Lemma 10:
  `integral_exp_div_one_sub_mul_exp_pow`,
  `integral_add_mul_exp_pow_mul_exp_div_one_sub_mul_exp_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01563

open MeasureTheory

/-! ### Common exponential helpers on `[0, 1]` and `[-1/2, 1/2]` -/

private lemma cexp_two_pi_I_int_periodic (n : ℤ) :
    Function.Periodic (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * x)) 1 := by
  intro x; dsimp only
  have hsplit : (2 * Real.pi * Complex.I * n * (((x + 1 : ℝ) : ℂ))) =
      2 * Real.pi * Complex.I * n * (x : ℂ) + n * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma cexp_two_pi_I_int_one (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * n * ((1 : ℝ) : ℂ)) = 1 := by
  have h := cexp_two_pi_I_int_periodic n 0
  dsimp only at h; rw [zero_add] at h; simpa using h

private lemma cexp_two_pi_I_int_half_eq (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * n * ((1 / 2 : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * n * ((-1 / 2 : ℝ) : ℂ)) := by
  have h := cexp_two_pi_I_int_periodic n (-1 / 2)
  dsimp only at h
  have hnum : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rwa [hnum] at h

private lemma norm_cexp_two_pi_I_mul_real (c : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (c : ℂ))‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * (c : ℂ)) = ((2 * Real.pi * c : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * c)

private lemma hasDerivAt_cexp_two_pi_I_int (n : ℤ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * t))
      (2 * Real.pi * Complex.I * n * Complex.exp (2 * Real.pi * Complex.I * n * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * Complex.I * n : ℂ) * t)
      (2 * Real.pi * Complex.I * n) x := by
    simpa [mul_one] using ((hasDerivAt_id x).ofReal_comp).const_mul
      (2 * Real.pi * Complex.I * n : ℂ)
  simpa [mul_comm] using hlin.cexp

private lemma two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma integral_cexp_unit (n : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * n * x) =
      if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hc : (2 * Real.pi * Complex.I * n : ℂ) ≠ 0 :=
      mul_ne_zero two_pi_I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * t) /
            (2 * Real.pi * Complex.I * n))
          (Complex.exp (2 * Real.pi * Complex.I * n * x)) x := fun x _ ↦ by
      simpa [mul_div_cancel_left₀ _ hc] using
        (hasDerivAt_cexp_two_pi_I_int n x).div_const (2 * Real.pi * Complex.I * n)
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * t)) volume 0 1 :=
      (by fun_prop : Continuous (fun t : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * n * t))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, cexp_two_pi_I_int_one]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private lemma integral_cexp_symm (n : ℤ) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (2 * Real.pi * Complex.I * n * x) =
      if n = 0 then 1 else 0 := by
  have hshift := (cexp_two_pi_I_int_periodic n).intervalIntegral_add_eq (-1 / 2) 0
  have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have h2 : (0 : ℝ) + 1 = 1 := by norm_num
  rw [h1, h2] at hshift
  rw [hshift, integral_cexp_unit]


/-! ### Section 8.3: Lemma 9 (unit-circle rational Fourier integral) -/

private lemma sub_mul_cexp_ne_zero {A B : ℂ} (hAB : ‖A‖ ≠ ‖B‖) (ν : ℝ) :
    A - B * Complex.exp (2 * Real.pi * Complex.I * ν) ≠ 0 := by
  intro h0
  have hn : ‖A‖ = ‖B‖ := by
    rw [sub_eq_zero.mp h0, norm_mul, norm_cexp_two_pi_I_mul_real, mul_one]
  exact hAB hn

private lemma norm_sub_mul_cexp_ge (A B : ℂ) (ν : ℝ) :
    ‖A‖ - ‖B‖ ≤ ‖A - B * Complex.exp (2 * Real.pi * Complex.I * ν)‖ := by
  simpa [norm_mul, norm_cexp_two_pi_I_mul_real] using
    norm_sub_norm_le A (B * Complex.exp (2 * Real.pi * Complex.I * ν))

private lemma integral_exp_div_sub_mul_exp_of_norm_lt {A B : ℂ} (hBA : ‖B‖ < ‖A‖) :
    ∀ n : ℤ,
      ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * n * ν) /
          (A - B * Complex.exp (2 * Real.pi * Complex.I * ν)) =
        if n ≤ 0 then A ^ (n - 1) * B ^ (-n) else 0 := by
  have hA0 : A ≠ 0 := fun h ↦ not_lt_of_ge (norm_nonneg B) (by simpa [h] using hBA)
  have hAB_ne : ‖A‖ ≠ ‖B‖ := ne_of_gt hBA
  have hdiff_pos : 0 < ‖A‖ - ‖B‖ := sub_pos.mpr hBA
  have hr_lt : ‖B / A‖ < 1 := by
    rw [norm_div]; exact (div_lt_one (lt_of_le_of_lt (norm_nonneg B) hBA)).mpr hBA
  have hgeom_bound : ∀ (m N : ℕ),
      (∫ ν in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * (m : ℤ) * ν) /
          (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))) =
        (∑ k ∈ Finset.range N,
          A⁻¹ * (B / A) ^ k * (if (m + k : ℕ) = 0 then (1 : ℂ) else 0)) +
        (B / A) ^ N * ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * ((m + N : ℕ) : ℤ) * ν) /
            (A - B * Complex.exp (2 * Real.pi * Complex.I * ν)) := by
    intro m N
    have hpt : ∀ ν : ℝ,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℤ) * ν) /
          (A - B * Complex.exp (2 * Real.pi * Complex.I * ν)) =
        (∑ k ∈ Finset.range N,
          A⁻¹ * (B / A) ^ k *
            Complex.exp (2 * Real.pi * Complex.I * ((m + k : ℕ) : ℤ) * ν)) +
        (B / A) ^ N *
          (Complex.exp (2 * Real.pi * Complex.I * ((m + N : ℕ) : ℤ) * ν) /
            (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))) := by
      intro ν
      let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ν)
      let r : ℂ := B / A * z
      have hden_ne : A - B * z ≠ 0 := sub_mul_cexp_ne_zero hAB_ne ν
      have h1mr : 1 - r = (A - B * z) / A := by dsimp [r]; field_simp [hA0]
      have h1mr_ne : 1 - r ≠ 0 := by rw [h1mr]; exact div_ne_zero hden_ne hA0
      have hdiv : (∑ k ∈ Finset.range N, r ^ k) + r ^ N / (1 - r) = (1 - r)⁻¹ := by
        apply mul_right_cancel₀ h1mr_ne
        rw [add_mul, div_mul_cancel₀ _ h1mr_ne, inv_mul_cancel₀ h1mr_ne]
        linear_combination geom_sum_mul_neg r N
      have hexp_add : ∀ k : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * (m : ℤ) * ν) * z ^ k =
            Complex.exp (2 * Real.pi * Complex.I * ((m + k : ℕ) : ℤ) * ν) := fun k ↦ by
        dsimp [z]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      have hinv : (A - B * z)⁻¹ = A⁻¹ * (1 - r)⁻¹ := by
        rw [h1mr, inv_div]; field_simp [hA0, hden_ne]
      change Complex.exp (2 * Real.pi * Complex.I * (m : ℤ) * ν) / (A - B * z) =
        (∑ k ∈ Finset.range N, A⁻¹ * (B / A) ^ k *
          Complex.exp (2 * Real.pi * Complex.I * ((m + k : ℕ) : ℤ) * ν)) +
        (B / A) ^ N * (Complex.exp (2 * Real.pi * Complex.I * ((m + N : ℕ) : ℤ) * ν) / (A - B * z))
      calc Complex.exp (2 * Real.pi * Complex.I * (m : ℤ) * ν) / (A - B * z)
          = Complex.exp (2 * Real.pi * Complex.I * (m : ℤ) * ν) *
              (A⁻¹ * ((∑ k ∈ Finset.range N, r ^ k) + r ^ N / (1 - r))) := by
            rw [div_eq_mul_inv, hinv, hdiv]
        _ = (∑ k ∈ Finset.range N,
              A⁻¹ * (B / A) ^ k *
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℤ) * ν) * z ^ k)) +
            (B / A) ^ N *
              ((Complex.exp (2 * Real.pi * Complex.I * (m : ℤ) * ν) * z ^ N) / (A - B * z)) := by
            dsimp [r]
            rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [mul_pow]; ring
            · rw [mul_pow, h1mr]; field_simp [hA0, hden_ne]
        _ = _ := by simp_rw [hexp_add]
    simp_rw [hpt]
    have hi1 : IntervalIntegrable
        (fun ν : ℝ ↦ ∑ k ∈ Finset.range N,
          A⁻¹ * (B / A) ^ k *
            Complex.exp (2 * Real.pi * Complex.I * ((m + k : ℕ) : ℤ) * ν))
        volume (-1 / 2) (1 / 2) :=
      (continuous_finsetSum _ fun k _ ↦ by fun_prop).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun ν : ℝ ↦ (B / A) ^ N *
          (Complex.exp (2 * Real.pi * Complex.I * ((m + N : ℕ) : ℤ) * ν) /
            (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))))
        volume (-1 / 2) (1 / 2) :=
      (Continuous.mul continuous_const
        (Continuous.div (by fun_prop) (by fun_prop)
          (sub_mul_cexp_ne_zero hAB_ne))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_cexp_symm]
      norm_cast
    · intro k _
      exact (by fun_prop : Continuous (fun ν : ℝ ↦ A⁻¹ * (B / A) ^ k *
        Complex.exp (2 * Real.pi * Complex.I * ((m + k : ℕ) : ℤ) * ν))).intervalIntegrable _ _
  have hrem_norm : ∀ (m N : ℕ),
      ‖(B / A) ^ N * ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * ((m + N : ℕ) : ℤ) * ν) /
          (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))‖ ≤
        ‖B / A‖ ^ N * (‖A‖ - ‖B‖)⁻¹ := by
    intro m N
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
    have hbound : ∀ ν ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2),
        ‖Complex.exp (2 * Real.pi * Complex.I * ((m + N : ℕ) : ℤ) * ν) /
          (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))‖ ≤ (‖A‖ - ‖B‖)⁻¹ := by
      intro ν _
      rw [norm_div]
      have hn1 : ‖Complex.exp (2 * Real.pi * Complex.I * ((m + N : ℕ) : ℤ) * (ν : ℂ))‖ = 1 := by
        have heq : (2 * Real.pi * Complex.I * ((m + N : ℕ) : ℤ) * (ν : ℂ)) =
            2 * Real.pi * Complex.I * ((((m + N : ℕ) : ℝ) * ν : ℝ) : ℂ) := by push_cast; ring
        rw [heq, norm_cexp_two_pi_I_mul_real]
      rw [hn1, one_div]
      exact inv_anti₀ hdiff_pos (norm_sub_mul_cexp_ge A B ν)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hlen : |(1 / 2 : ℝ) - (-1 / 2)| = 1 := by norm_num
    rwa [hlen, mul_one] at hle
  have hpos_zero : ∀ m : ℕ, 1 ≤ m →
      (∫ ν in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (2 * Real.pi * Complex.I * (m : ℤ) * ν) /
        (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))) = 0 := fun m hm ↦ by
    let L := ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * (m : ℤ) * ν) /
        (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))
    have hnorm_le : ∀ N : ℕ, ‖L‖ ≤ ‖B / A‖ ^ N * (‖A‖ - ‖B‖)⁻¹ := fun N ↦ by
      have hg := hgeom_bound m N
      have hsum0 : (∑ k ∈ Finset.range N,
          A⁻¹ * (B / A) ^ k * (if (m + k : ℕ) = 0 then (1 : ℂ) else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp only [show m + k ≠ 0 by omega, ↓reduceIte, mul_zero]
      rw [hsum0, zero_add] at hg
      exact (congrArg norm hg).le.trans (hrem_norm m N)
    have htend : Filter.Tendsto (fun N : ℕ ↦ ‖B / A‖ ^ N * (‖A‖ - ‖B‖)⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hr_lt).mul_const
        (‖A‖ - ‖B‖)⁻¹
    exact norm_eq_zero.mp (le_antisymm
      (ge_of_tendsto htend (Filter.Eventually.of_forall hnorm_le)) (norm_nonneg _))
  have hzero_val :
      (∫ ν in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (2 * Real.pi * Complex.I * (0 : ℤ) * ν) /
        (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))) = A⁻¹ := by
    let L := ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * (0 : ℤ) * ν) /
        (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))
    have hnorm_le : ∀ N : ℕ, ‖L - A⁻¹‖ ≤ ‖B / A‖ ^ (N + 1) * (‖A‖ - ‖B‖)⁻¹ := fun N ↦ by
      have hg := hgeom_bound 0 (N + 1)
      have hsumA : (∑ k ∈ Finset.range (N + 1),
          A⁻¹ * (B / A) ^ k * (if (0 + k : ℕ) = 0 then (1 : ℂ) else 0)) = A⁻¹ := by
        rw [Finset.sum_range_succ']
        rw [Finset.sum_eq_zero (s := Finset.range N) (fun k _ ↦ by simp)]; simp
      rw [hsumA] at hg
      exact (congrArg norm (sub_eq_of_eq_add' hg)).le.trans (hrem_norm 0 (N + 1))
    have htend : Filter.Tendsto (fun N : ℕ ↦ ‖B / A‖ ^ (N + 1) * (‖A‖ - ‖B‖)⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hr_lt).comp
        (Filter.tendsto_add_atTop_nat 1)).mul_const (‖A‖ - ‖B‖)⁻¹
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (ge_of_tendsto htend (Filter.Eventually.of_forall hnorm_le)) (norm_nonneg _)))
  have hneg_val : ∀ m : ℕ,
      (∫ ν in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (2 * Real.pi * Complex.I * (-(m : ℤ)) * ν) /
        (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))) =
        A ^ (-(m : ℤ) - 1) * B ^ (m : ℤ) := by
    intro m; induction m with
    | zero => simpa [zpow_neg_one] using hzero_val
    | succ m ih =>
      let n₁ : ℤ := -((m + 1 : ℕ) : ℤ)
      let n₀ : ℤ := -(m : ℤ)
      have hrel_pt : ∀ ν : ℝ,
          A * (Complex.exp (2 * Real.pi * Complex.I * n₁ * ν) /
              (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))) -
            B * (Complex.exp (2 * Real.pi * Complex.I * n₀ * ν) /
              (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))) =
            Complex.exp (2 * Real.pi * Complex.I * n₁ * ν) := fun ν ↦ by
        have hden := sub_mul_cexp_ne_zero hAB_ne ν
        have hexp : Complex.exp (2 * Real.pi * Complex.I * n₀ * (ν : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * n₁ * (ν : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; dsimp [n₀, n₁]; push_cast; ring
        rw [hexp]; field_simp [hden]
      have hi1 : IntervalIntegrable
          (fun ν : ℝ ↦ A * (Complex.exp (2 * Real.pi * Complex.I * n₁ * ν) /
            (A - B * Complex.exp (2 * Real.pi * Complex.I * ν)))) volume (-1 / 2) (1 / 2) :=
        (Continuous.mul continuous_const (Continuous.div (by fun_prop) (by fun_prop)
          (sub_mul_cexp_ne_zero hAB_ne))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun ν : ℝ ↦ B * (Complex.exp (2 * Real.pi * Complex.I * n₀ * ν) /
            (A - B * Complex.exp (2 * Real.pi * Complex.I * ν)))) volume (-1 / 2) (1 / 2) :=
        (Continuous.mul continuous_const (Continuous.div (by fun_prop) (by fun_prop)
          (sub_mul_cexp_ne_zero hAB_ne))).intervalIntegrable _ _
      have hint_eq : A * (∫ ν in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * n₁ * ν) /
            (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))) -
          B * (∫ ν in (-1 / 2 : ℝ)..(1 / 2),
            Complex.exp (2 * Real.pi * Complex.I * n₀ * ν) /
              (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))) = 0 := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub hi1 hi2]
        simp_rw [hrel_pt]; rw [integral_cexp_symm]; simp [show n₁ ≠ 0 by dsimp [n₁]; omega]
      rw [show (∫ ν in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (2 * Real.pi * Complex.I * n₀ * ν) /
          (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))) =
          A ^ (-(m : ℤ) - 1) * B ^ (m : ℤ) by simpa [n₀] using ih] at hint_eq
      rw [show (∫ ν in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * (-((m + 1 : ℕ) : ℤ)) * ν) /
            (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))) =
          ∫ ν in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (2 * Real.pi * Complex.I * n₁ * ν) /
            (A - B * Complex.exp (2 * Real.pi * Complex.I * ν)) from
          intervalIntegral.integral_congr fun ν _ ↦ by dsimp [n₁]; push_cast; rfl]
      apply mul_left_cancel₀ hA0; rw [sub_eq_zero.mp hint_eq]
      have hApow : A * A ^ (-((m + 1 : ℕ) : ℤ) - 1) = A ^ (-(m : ℤ) - 1) := by
        rw [← zpow_one_add₀ hA0]; congr 1; push_cast; ring
      have hBpow : B * B ^ (m : ℤ) = B ^ ((m + 1 : ℕ) : ℤ) := by norm_cast; rw [pow_succ']
      calc B * (A ^ (-(m : ℤ) - 1) * B ^ (m : ℤ))
          = A ^ (-(m : ℤ) - 1) * (B * B ^ (m : ℤ)) := by ring
        _ = (A * A ^ (-((m + 1 : ℕ) : ℤ) - 1)) * B ^ ((m + 1 : ℕ) : ℤ) := by rw [hApow, hBpow]
        _ = A * (A ^ (-((m + 1 : ℕ) : ℤ) - 1) * B ^ ((m + 1 : ℕ) : ℤ)) := by ring
  intro n; by_cases hn : n ≤ 0
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    simp only [hn, ↓reduceIte]; simpa using hneg_val m
  · push Not at hn
    obtain ⟨m, rfl, hm1⟩ : ∃ m : ℕ, n = (m : ℤ) ∧ 1 ≤ m := ⟨n.toNat, by omega, by omega⟩
    simp only [show ¬ ((m : ℤ) ≤ 0) by omega, ↓reduceIte]; exact hpos_zero m hm1

/-- For complex numbers `A` and `B` with `‖A‖ ≠ ‖B‖` and any integer `n`, the integral
`∫_{-1/2}^{1/2} exp(2π i n ν) / (A - B exp(2π i ν)) dν` equals `A^{n - 1} B^{-n}` when `n ≤ 0`
and `‖B‖ < ‖A‖`, `-A^{n - 1} B^{-n}` when `1 ≤ n` and `‖A‖ < ‖B‖`, and `0` otherwise. -/
theorem integral_exp_div_sub_mul_exp {A B : ℂ} (hAB : ‖A‖ ≠ ‖B‖) (n : ℤ) :
    ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * n * ν) /
        (A - B * Complex.exp (2 * Real.pi * Complex.I * ν)) =
      if n ≤ 0 then (if ‖B‖ < ‖A‖ then A ^ (n - 1) * B ^ (-n) else 0)
      else (if ‖B‖ < ‖A‖ then 0 else -(A ^ (n - 1) * B ^ (-n))) := by
  rcases lt_or_gt_of_ne hAB with hAB_lt | hBA_lt
  · have hnot : ¬ ‖B‖ < ‖A‖ := not_lt_of_ge hAB_lt.le
    have hflip :
        (∫ ν in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * n * ν) /
            (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))) =
        -(∫ ν in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * ((1 - n : ℤ)) * ν) /
            (B - A * Complex.exp (2 * Real.pi * Complex.I * ν))) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun ν : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * ν) /
          (A - B * Complex.exp (2 * Real.pi * Complex.I * ν))) (a := -1 / 2) (b := 1 / 2)
      have hb : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
      have ha : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
      rw [hb, ha] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun ν _ ↦ ?_
      have hden1 : A - B * Complex.exp (2 * Real.pi * Complex.I * ((-ν : ℝ) : ℂ)) ≠ 0 :=
        sub_mul_cexp_ne_zero hAB (-ν)
      have hden2 : B - A * Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ)) ≠ 0 :=
        sub_mul_cexp_ne_zero hAB.symm ν
      have hz_inv : Complex.exp (2 * Real.pi * Complex.I * ((-ν : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have h0 : 2 * Real.pi * Complex.I * ((-ν : ℝ) : ℂ) +
            2 * Real.pi * Complex.I * (ν : ℂ) = 0 := by push_cast; ring
        rw [h0, Complex.exp_zero]
      have hnum : Complex.exp (2 * Real.pi * Complex.I * n * ((-ν : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * ((1 - n : ℤ)) * (ν : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [div_eq_iff hden1]
      apply mul_right_cancel₀ (Complex.exp_ne_zero (2 * Real.pi * Complex.I * (ν : ℂ)))
      have hcalc : (A - B * Complex.exp (2 * Real.pi * Complex.I * ((-ν : ℝ) : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ)) =
            -(B - A * Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ))) := by
        calc (A - B * Complex.exp (2 * Real.pi * Complex.I * ((-ν : ℝ) : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ))
            = A * Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ)) -
                B * (Complex.exp (2 * Real.pi * Complex.I * ((-ν : ℝ) : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ))) := by ring
          _ = -(B - A * Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ))) := by rw [hz_inv]; ring
      rw [hnum]; symm
      calc -(Complex.exp (2 * Real.pi * Complex.I * ((1 - n : ℤ)) * (ν : ℂ)) /
              (B - A * Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ)))) *
            (A - B * Complex.exp (2 * Real.pi * Complex.I * ((-ν : ℝ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ))
          = -(Complex.exp (2 * Real.pi * Complex.I * ((1 - n : ℤ)) * (ν : ℂ)) /
              (B - A * Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ)))) *
            ((A - B * Complex.exp (2 * Real.pi * Complex.I * ((-ν : ℝ) : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ))) := by ring
        _ = Complex.exp (2 * Real.pi * Complex.I * ((1 - n : ℤ)) * (ν : ℂ)) := by
          rw [hcalc, neg_mul_neg, div_mul_cancel₀ _ hden2]
    rw [hflip, integral_exp_div_sub_mul_exp_of_norm_lt hAB_lt (1 - n)]
    by_cases hn : n ≤ 0
    · have h1n : ¬ (1 - n ≤ 0) := by omega
      simp [hn, hnot, h1n]
    · have h1n : 1 - n ≤ 0 := by omega
      have hexp1 : (1 - n) - 1 = -n := by omega
      have hexp2 : -(1 - n) = n - 1 := by omega
      simp [hn, hnot, h1n, hexp1, hexp2, mul_comm]
  · rw [integral_exp_div_sub_mul_exp_of_norm_lt hBA_lt n]
    by_cases hn : n ≤ 0 <;> simp [hn, hBA_lt]

/-! ### Section 8.3: Lemma 8 (Poisson / trigonometric rational integrals) -/

/-- When `|B| < A`, the root `α = -B / (A + √(A² - B²))` satisfies
`α = (-A + √(A² - B²)) / B` for `B ≠ 0` and `0` for `B = 0`. -/
theorem neg_div_add_sqrt_sub_sq_eq_ite {A B : ℝ} (hAB : |B| < A) :
    -B / (A + Real.sqrt (A ^ 2 - B ^ 2)) =
      if B = 0 then 0 else (-A + Real.sqrt (A ^ 2 - B ^ 2)) / B := by
  have hA : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  have hsq : 0 ≤ A ^ 2 - B ^ 2 := by
    have : B ^ 2 < A ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hA])
    linarith
  have hden : A + Real.sqrt (A ^ 2 - B ^ 2) ≠ 0 := by positivity
  split_ifs with hB
  · simp [hB]
  · rw [div_eq_div_iff hden hB]
    have hS : Real.sqrt (A ^ 2 - B ^ 2) ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt hsq
    nlinarith

/-- When `|B| < A`, the root `α = -B / (A + √(A² - B²))` lies strictly inside `(-1, 1)`. -/
theorem abs_neg_div_add_sqrt_sub_sq_lt_one {A B : ℝ} (hAB : |B| < A) :
    |-B / (A + Real.sqrt (A ^ 2 - B ^ 2))| < 1 := by
  have hA : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  have hden_pos : 0 < A + Real.sqrt (A ^ 2 - B ^ 2) := by
    have := Real.sqrt_nonneg (A ^ 2 - B ^ 2); linarith
  rw [abs_div, abs_neg, abs_of_pos hden_pos, div_lt_one hden_pos]
  have := Real.sqrt_nonneg (A ^ 2 - B ^ 2)
  linarith

/-- For real `A` and `B` with `|B| < A` and any integer `n`,
`∫_{-1/2}^{1/2} exp(2π i n t) / (A + B cos(2π t)) dt = α^{|n|} / √(A² - B²)` where
`α = -B / (A + √(A² - B²))`. -/
theorem integral_exp_div_add_cos {A B : ℝ} (hAB : |B| < A) (n : ℤ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * n * t) /
        ((A + B * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) =
      ((((-B / (A + Real.sqrt (A ^ 2 - B ^ 2))) ^ n.natAbs /
        Real.sqrt (A ^ 2 - B ^ 2) : ℝ) : ℂ)) := by
  let S : ℝ := Real.sqrt (A ^ 2 - B ^ 2)
  let α : ℝ := -B / (A + S)
  have hA : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  have hB2A2 : B ^ 2 < A ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hA])
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (sub_pos.mpr hB2A2)
  have hS_sq : S ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hB2A2.le)
  have hAS_pos : 0 < A + S := add_pos hA hS_pos
  have hα_abs : |α| < 1 := abs_neg_div_add_sqrt_sub_sq_lt_one hAB
  have h1pα2 : 1 + α ^ 2 = 2 * A / (A + S) := by
    dsimp [α]; field_simp [hAS_pos.ne']; nlinarith
  have h1mα2 : 1 - α ^ 2 = 2 * S / (A + S) := by
    dsimp [α]; field_simp [hAS_pos.ne']; nlinarith
  have h2α : -2 * α = 2 * B / (A + S) := by dsimp [α]; field_simp [hAS_pos.ne']
  have hpf_pt : ∀ t : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * n * t) /
          ((A + B * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) =
        (((1 : ℝ) / S : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * n * t) /
              (1 - (α : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) -
            (α : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * n * t) /
              ((α : ℂ) - Complex.exp (2 * Real.pi * Complex.I * t)))) := by
    intro t
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hz_inv : z⁻¹ = Complex.exp (-2 * Real.pi * Complex.I * t) := by
      dsimp [z]; rw [← Complex.exp_neg]; congr 1; ring
    have hcos : ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) = (z + z⁻¹) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, hz_inv]
      have h1 : ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I * t := by
        push_cast; ring
      have h2 : -((2 * Real.pi * t : ℝ) : ℂ) * Complex.I = -2 * Real.pi * Complex.I * t := by
        push_cast; ring
      rw [h1, h2]
    have hnorm_lt1 : ‖(α : ℂ)‖ < ‖(1 : ℂ)‖ := by simpa [Complex.norm_real] using hα_abs
    have hden1 : (1 : ℂ) - (α : ℂ) * z ≠ 0 := sub_mul_cexp_ne_zero hnorm_lt1.ne' t
    have hden2 : (α : ℂ) - z ≠ 0 := by simpa using sub_mul_cexp_ne_zero hnorm_lt1.ne t
    have hfactor : ((A + B * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) =
        (((A + S) / 2 : ℝ) : ℂ) * ((1 - (α : ℂ) * z) * (1 - (α : ℂ) * z⁻¹)) := by
      have hexp : (1 - (α : ℂ) * z) * (1 - (α : ℂ) * z⁻¹) =
          ((1 + α ^ 2 : ℝ) : ℂ) + ((-2 * α : ℝ) : ℂ) * ((z + z⁻¹) / 2) := by
        have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz_ne
        push_cast
        calc (1 - (α : ℂ) * z) * (1 - (α : ℂ) * z⁻¹)
            = 1 + (α : ℂ) ^ 2 * (z * z⁻¹) - (α : ℂ) * (z + z⁻¹) := by ring
          _ = 1 + (α : ℂ) ^ 2 + -2 * (α : ℂ) * ((z + z⁻¹) / 2) := by rw [hzz]; ring
      rw [hexp, ← hcos, h1pα2, h2α]
      have hreal : (A + S) / 2 * (2 * A / (A + S) + 2 * B / (A + S) * Real.cos (2 * Real.pi * t)) =
          A + B * Real.cos (2 * Real.pi * t) := by field_simp [hAS_pos.ne']
      exact_mod_cast hreal.symm
    have h1m_inv : 1 - (α : ℂ) * z⁻¹ = -z⁻¹ * ((α : ℂ) - z) := by field_simp [hz_ne]; ring
    have hS_ne : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
    have hAS_ne_C : (A : ℂ) + (S : ℂ) ≠ 0 := by exact_mod_cast hAS_pos.ne'
    have h1mα2_mul : ((1 : ℂ) - (α : ℂ) ^ 2) * ((A : ℂ) + (S : ℂ)) = 2 * (S : ℂ) := by
      have hr : (1 - α ^ 2) * (A + S) = 2 * S := by rw [h1mα2]; field_simp [hAS_pos.ne']
      exact_mod_cast hr
    have hinv_pf : ((A + B * Real.cos (2 * Real.pi * t) : ℝ) : ℂ)⁻¹ =
        (((1 : ℝ) / S : ℝ) : ℂ) * ((1 - (α : ℂ) * z)⁻¹ - (α : ℂ) * ((α : ℂ) - z)⁻¹) := by
      rw [hfactor, h1m_inv]; push_cast
      field_simp [hS_ne, hAS_ne_C, hden1, hden2, hz_ne]
      linear_combination z * h1mα2_mul
    change Complex.exp (2 * Real.pi * Complex.I * n * t) *
        ((A + B * Real.cos (2 * Real.pi * t) : ℝ) : ℂ)⁻¹ =
      (((1 : ℝ) / S : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * n * t) / (1 - (α : ℂ) * z) -
          (α : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * n * t) / ((α : ℂ) - z)))
    rw [hinv_pf]; simp only [div_eq_mul_inv]; ring
  simp_rw [hpf_pt]
  have hnorm_lt : ‖(α : ℂ)‖ < ‖(1 : ℂ)‖ := by simpa [Complex.norm_real] using hα_abs
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * t) /
        (1 - (α : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)))
      volume (-1 / 2) (1 / 2) :=
    (Continuous.div (by fun_prop) (by fun_prop)
      (sub_mul_cexp_ne_zero hnorm_lt.ne')).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * t) /
        ((α : ℂ) - Complex.exp (2 * Real.pi * Complex.I * t)))
      volume (-1 / 2) (1 / 2) :=
    (Continuous.div (by fun_prop) (by fun_prop)
      (fun t ↦ by simpa using sub_mul_cexp_ne_zero hnorm_lt.ne t)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi1 (hi2.const_mul (α : ℂ)),
    intervalIntegral.integral_const_mul]
  have hI1 := integral_exp_div_sub_mul_exp (A := 1) (B := (α : ℂ)) hnorm_lt.ne' n
  have hI2 := integral_exp_div_sub_mul_exp (A := (α : ℂ)) (B := 1) hnorm_lt.ne n
  simp only [one_mul] at hI2
  rw [hI1, hI2]
  have hnot_lt : ¬ ‖(1 : ℂ)‖ < ‖(α : ℂ)‖ := not_lt_of_ge hnorm_lt.le
  change (((1 : ℝ) / S : ℝ) : ℂ) * _ = ((α ^ n.natAbs / S : ℝ) : ℂ)
  by_cases hn : n ≤ 0
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    simp only [hn, ↓reduceIte, hnorm_lt, hnot_lt, one_zpow, one_mul, neg_neg, zpow_natCast,
      mul_zero, sub_zero, Int.natAbs_neg, Int.natAbs_natCast]
    push_cast; ring
  · push Not at hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    have hn' : ¬ (((m + 1 : ℕ) : ℤ) ≤ 0) := by omega
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    simp only [hn', ↓reduceIte, hnorm_lt, hnot_lt, hsub, zpow_natCast, one_zpow, mul_one,
      mul_neg, zero_sub, neg_neg, Int.natAbs_natCast, pow_succ']
    push_cast; ring

/-- Real cosine version of `integral_exp_div_add_cos`: for real `A` and `B` with `|B| < A` and
any integer `n`,
`∫_{-1/2}^{1/2} cos(2π n t) / (A + B cos(2π t)) dt = α^{|n|} / √(A² - B²)` where
`α = -B / (A + √(A² - B²))`. -/
theorem integral_cos_div_add_cos {A B : ℝ} (hAB : |B| < A) (n : ℤ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2),
      Real.cos (2 * Real.pi * n * t) / (A + B * Real.cos (2 * Real.pi * t)) =
      (-B / (A + Real.sqrt (A ^ 2 - B ^ 2))) ^ n.natAbs / Real.sqrt (A ^ 2 - B ^ 2) := by
  have hden_pos : ∀ t : ℝ, 0 < A + B * Real.cos (2 * Real.pi * t) := fun t ↦ by
    have hcos_le : |B * Real.cos (2 * Real.pi * t)| ≤ |B| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg B) (Real.abs_cos_le_one _)
    linarith [neg_abs_le (B * Real.cos (2 * Real.pi * t))]
  have hcont : Continuous (fun t : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * n * t) /
        ((A + B * Real.cos (2 * Real.pi * t) : ℝ) : ℂ)) :=
    Continuous.div (by fun_prop) (by fun_prop)
      (fun t ↦ Complex.ofReal_ne_zero.mpr (hden_pos t).ne')
  have hre := congrArg Complex.re (integral_exp_div_add_cos hAB n)
  rw [Complex.ofReal_re] at hre
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))
  dsimp only [Function.comp_def, Complex.reCLM_apply] at hcomm
  rw [← hre, ← hcomm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hexp : Complex.exp (2 * Real.pi * Complex.I * n * t) =
      Complex.exp (((2 * Real.pi * n * t : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  have hinv_re : ∀ z : ℂ, ∀ r : ℝ, (z / (r : ℂ)).re = z.re / r := fun z r ↦ by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul,
      mul_comm, ← div_eq_mul_inv]
  rw [hexp, hinv_re, Complex.exp_ofReal_mul_I_re]

/-- For real `A`, `B`, `C` with `0 < A` and `B² + C² < A²`,
`∫_{-1/2}^{1/2} (A + B cos(2π t) + C sin(2π t))⁻¹ dt = (√(A² - B² - C²))⁻¹`. -/
theorem integral_inv_add_cos_add_sin {A B C : ℝ} (hA : 0 < A)
    (hABC : B ^ 2 + C ^ 2 < A ^ 2) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2),
      (A + B * Real.cos (2 * Real.pi * t) + C * Real.sin (2 * Real.pi * t))⁻¹ =
      (Real.sqrt (A ^ 2 - B ^ 2 - C ^ 2))⁻¹ := by
  let R : ℝ := Real.sqrt (B ^ 2 + C ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = B ^ 2 + C ^ 2 := Real.sq_sqrt (by positivity)
  have hRA : |R| < A := by rw [abs_of_nonneg hR_nonneg]; nlinarith [sq_nonneg (A - R)]
  have hsub_eq : A ^ 2 - R ^ 2 = A ^ 2 - B ^ 2 - C ^ 2 := by linarith
  by_cases hR0 : R = 0
  · have hB0 : B = 0 := by nlinarith [sq_nonneg B, sq_nonneg C]
    have hC0 : C = 0 := by nlinarith [sq_nonneg B, sq_nonneg C]
    subst hB0 hC0
    have h0 : |(0 : ℝ)| < A := by simpa using hA
    simpa [one_div] using integral_cos_div_add_cos h0 0
  · let w : ℂ := ⟨B, C⟩
    have hw_norm : ‖w‖ = R := by rw [Complex.norm_def, Complex.normSq_mk]; simp [R, sq]
    have hw_ne : w ≠ 0 := fun h ↦ hR0 (by simpa [h] using hw_norm.symm)
    let φ : ℝ := Complex.arg w
    have hB_eq : B = R * Real.cos φ := by
      have hc := Complex.cos_arg hw_ne
      rw [hw_norm] at hc; change Real.cos φ = B / R at hc; field_simp [hR0] at hc; linarith
    have hC_eq : C = R * Real.sin φ := by
      have hs := Complex.sin_arg w
      rw [hw_norm] at hs; change Real.sin φ = C / R at hs; field_simp [hR0] at hs; linarith
    let t₀ : ℝ := φ / (2 * Real.pi)
    let g : ℝ → ℝ := fun u ↦ (A + R * Real.cos (2 * Real.pi * u))⁻¹
    have hg_per : Function.Periodic g 1 := fun u ↦ by
      dsimp [g]
      have h2pi : 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi := by ring
      rw [h2pi, Real.cos_add_two_pi]
    have hpt : ∀ t : ℝ,
        (A + B * Real.cos (2 * Real.pi * t) + C * Real.sin (2 * Real.pi * t))⁻¹ = g (t - t₀) := by
      intro t; dsimp [g, t₀]
      have hangle : 2 * Real.pi * (t - φ / (2 * Real.pi)) = 2 * Real.pi * t - φ := by
        field_simp [Real.pi_ne_zero]
      rw [hangle, Real.cos_sub, hB_eq, hC_eq]; ring_nf
    simp_rw [hpt]
    rw [intervalIntegral.integral_comp_sub_right g t₀]
    have hshift := hg_per.intervalIntegral_add_eq (-1 / 2 - t₀) (-1 / 2)
    have h1 : (-1 / 2 - t₀) + 1 = 1 / 2 - t₀ := by ring
    have h2 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [h1, h2] at hshift
    rw [hshift]
    simpa [g, hsub_eq, one_div] using integral_cos_div_add_cos hRA 0

/-! ### Section 8.3: Lemma 10 (higher-pole unit-circle binomial integral) -/

/-- For real `b` with `|b| < 1` and natural numbers `k` and `n₂`,
`∫_{-1/2}^{1/2} exp(2π i (k - n₂) ν) / (1 - b exp(2π i ν))^{k + 1} dν` equals
`(n₂.choose k) b^{n₂ - k}` if `k ≤ n₂` and `0` otherwise. -/
theorem integral_exp_div_one_sub_mul_exp_pow {b : ℝ} (hb : |b| < 1) (k n₂ : ℕ) :
    ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (n₂ : ℤ)) * ν) /
        (1 - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν)) ^ (k + 1) =
      if k ≤ n₂ then (Nat.choose n₂ k : ℂ) * (b : ℂ) ^ (n₂ - k) else 0 := by
  by_cases hb0 : b = 0
  · subst hb0
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, one_pow, div_one]
    have hcongr : (∫ ν in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (n₂ : ℤ)) * ν)) =
        ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * (((k : ℤ) - (n₂ : ℤ) : ℤ) : ℂ) * ν) :=
      intervalIntegral.integral_congr fun ν _ ↦ by push_cast; rfl
    rw [hcongr, integral_cexp_symm]
    have hiff : ((k : ℤ) - (n₂ : ℤ) = 0) ↔ k = n₂ := by omega
    rw [if_congr hiff rfl rfl]
    by_cases hk : k ≤ n₂
    · by_cases heq : k = n₂
      · subst heq; simp
      · simp [hk, heq, zero_pow (show n₂ - k ≠ 0 by omega)]
    · simp [hk, show k ≠ n₂ by omega]
  · have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0
    have hnorm_b : ‖(b : ℂ)‖ < ‖(1 : ℂ)‖ := by simpa [Complex.norm_real] using hb
    have hden_ne : ∀ ν : ℝ, 1 - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν) ≠ 0 :=
      sub_mul_cexp_ne_zero hnorm_b.ne'
    induction k with
    | zero =>
      have h0 := integral_exp_div_sub_mul_exp (A := 1) (B := (b : ℂ)) hnorm_b.ne' (-(n₂ : ℤ))
      have hle : (-(n₂ : ℤ)) ≤ 0 := by omega
      simp only [hle, hnorm_b, ↓reduceIte] at h0
      simpa using h0
    | succ k ih =>
      let m : ℤ := (k : ℤ) - (n₂ : ℤ)
      let m₁ : ℤ := ((k + 1 : ℕ) : ℤ) - (n₂ : ℤ)
      let F : ℝ → ℂ := fun ν ↦
        Complex.exp (2 * Real.pi * Complex.I * m * ν) *
          ((1 - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν)) ^ (k + 1))⁻¹
      let G₁ : ℝ → ℂ := fun ν ↦
        Complex.exp (2 * Real.pi * Complex.I * m * ν) /
          (1 - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν)) ^ (k + 1)
      let G₂ : ℝ → ℂ := fun ν ↦
        Complex.exp (2 * Real.pi * Complex.I * m₁ * ν) /
          (1 - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν)) ^ (k + 2)
      have hF_deriv : ∀ ν ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt F
            ((2 * Real.pi * Complex.I * m) * G₁ ν +
              (2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * (b : ℂ)) * G₂ ν) ν := by
        intro ν _
        have h1 := hasDerivAt_cexp_two_pi_I_int m ν
        have hexp1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * t))
            (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * ν)) ν := by
          simpa using hasDerivAt_cexp_two_pi_I_int 1 ν
        have hbase : HasDerivAt
            (fun t : ℝ ↦ 1 - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t))
            (-(b : ℂ) * (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * ν)))
            ν := by simpa using (hexp1.const_mul (b : ℂ)).const_sub 1
        have hinv := (hbase.pow (k + 1)).inv (pow_ne_zero (k + 1) (hden_ne ν))
        refine (h1.mul hinv).congr_deriv ?_
        dsimp only [G₁, G₂, Pi.pow_apply, Pi.inv_apply]
        have hm1 : Complex.exp (2 * Real.pi * Complex.I * m * (ν : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I * m₁ * (ν : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; dsimp [m, m₁]; push_cast; ring
        let w : ℂ := 1 - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ))
        have hw : w ≠ 0 := hden_ne ν
        rw [Nat.add_sub_cancel k 1]
        change 2 * Real.pi * Complex.I * m * Complex.exp (2 * Real.pi * Complex.I * m * ν) *
              (w ^ (k + 1))⁻¹ +
            Complex.exp (2 * Real.pi * Complex.I * m * ν) *
              (-(((k + 1 : ℕ) : ℂ) * w ^ k *
                (-(b : ℂ) * (2 * Real.pi * Complex.I *
                  Complex.exp (2 * Real.pi * Complex.I * ν)))) /
                (w ^ (k + 1)) ^ 2) =
          2 * Real.pi * Complex.I * m *
              (Complex.exp (2 * Real.pi * Complex.I * m * ν) / w ^ (k + 1)) +
            2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * (b : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I * m₁ * ν) / w ^ (k + 2))
        rw [← hm1, pow_succ w k, show w ^ (k + 2) = w ^ k * w ^ 2 from pow_add w k 2]
        have hwk : w ^ k ≠ 0 := pow_ne_zero k hw
        field_simp [hw, hwk]
      have hi1 : IntervalIntegrable
          (fun ν : ℝ ↦ (2 * Real.pi * Complex.I * m) * G₁ ν) volume (-1 / 2) (1 / 2) :=
        (Continuous.mul continuous_const
          (Continuous.div (by fun_prop) (by fun_prop)
            (fun ν ↦ pow_ne_zero (k + 1) (hden_ne ν)))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun ν : ℝ ↦ (2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * (b : ℂ)) * G₂ ν)
          volume (-1 / 2) (1 / 2) :=
        (Continuous.mul continuous_const
          (Continuous.div (by fun_prop) (by fun_prop)
            (fun ν ↦ pow_ne_zero (k + 2) (hden_ne ν)))).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hi1.add hi2)
      have hF_end : F (1 / 2) - F (-1 / 2) = 0 := by
        dsimp [F]
        have he1 := cexp_two_pi_I_int_half_eq m
        have he2 := cexp_two_pi_I_int_half_eq 1
        simp only [Int.cast_one, mul_one] at he2
        rw [he1, he2, sub_self]
      rw [hF_end, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
      have hG1_val : ∫ ν in (-1 / 2 : ℝ)..(1 / 2), G₁ ν =
          if k ≤ n₂ then (Nat.choose n₂ k : ℂ) * (b : ℂ) ^ (n₂ - k) else 0 := by
        simpa [G₁, m] using ih
      have hG2_eq : (∫ ν in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * (((k + 1 : ℕ) : ℤ) - (n₂ : ℤ)) * ν) /
            (1 - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν)) ^ (k + 2)) =
          ∫ ν in (-1 / 2 : ℝ)..(1 / 2), G₂ ν :=
        intervalIntegral.integral_congr fun ν _ ↦ by dsimp [G₂, m₁]; push_cast; rfl
      rw [hG2_eq]; rw [hG1_val] at hftc
      have hc_ne : (2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * (b : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_pi_I_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))) hbC
      apply mul_left_cancel₀ hc_ne
      by_cases hk1 : k + 1 ≤ n₂
      · have hk_le : k ≤ n₂ := by omega
        simp only [hk_le, ↓reduceIte] at hftc
        simp only [hk1, ↓reduceIte]
        have hchoose_C : ((Nat.choose n₂ (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ)) =
            (Nat.choose n₂ k : ℂ) * ((n₂ - k : ℕ) : ℂ) := by
          exact_mod_cast Nat.choose_succ_right_eq n₂ k
        have hm_eq : (m : ℂ) = -(((n₂ - k : ℕ) : ℂ)) := by
          dsimp [m]
          have : (k : ℤ) - (n₂ : ℤ) = -(((n₂ - k : ℕ) : ℤ)) := by omega
          exact_mod_cast this
        have hpow_b : (b : ℂ) ^ (n₂ - k) = (b : ℂ) * (b : ℂ) ^ (n₂ - (k + 1)) := by
          have : n₂ - k = (n₂ - (k + 1)) + 1 := by omega
          rw [this, pow_succ']
        rw [hm_eq, hpow_b] at hftc
        linear_combination hftc -
          (2 * Real.pi * Complex.I) * (b : ℂ) * (b : ℂ) ^ (n₂ - (k + 1)) * hchoose_C
      · simp only [hk1, ↓reduceIte, mul_zero]
        by_cases hk_le : k ≤ n₂
        · have hkeq : k = n₂ := by omega
          subst hkeq
          have hm0 : (m : ℂ) = 0 := by simp [m]
          rw [hm0] at hftc; linear_combination hftc
        · simp only [hk_le, ↓reduceIte] at hftc; linear_combination hftc

/-- Under the four linear stability inequalities `0 < 1 - a - b - c`, `0 < 1 - a + b + c`,
`0 < 1 + a - b + c`, and `0 < 1 + a + b - c`, for all `n₁, n₂ : ℕ`,
`∫_{-1/2}^{1/2} (a + c exp(2π i ν))^{n₁} exp(-2π i n₂ ν) / (1 - b exp(2π i ν))^{n₁ + 1} dν`
equals `∑_{k = 0}^{min(n₁, n₂)} (n₁.choose k) (n₂.choose k) a^{n₁ - k} b^{n₂ - k} (a b + c)^k`. -/
theorem integral_add_mul_exp_pow_mul_exp_div_one_sub_mul_exp_pow
    {a b c : ℝ}
    (h₁ : 0 < 1 - a - b - c)
    (h₂ : 0 < 1 - a + b + c)
    (h₃ : 0 < 1 + a - b + c)
    (h₄ : 0 < 1 + a + b - c)
    (n₁ n₂ : ℕ) :
    ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
      ((a : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν)) ^ n₁ *
        Complex.exp (-2 * Real.pi * Complex.I * n₂ * ν) /
        (1 - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν)) ^ (n₁ + 1) =
      ((∑ k ∈ Finset.range (min n₁ n₂ + 1),
        (Nat.choose n₁ k : ℝ) * (Nat.choose n₂ k : ℝ) *
          a ^ (n₁ - k) * b ^ (n₂ - k) * (a * b + c) ^ k : ℝ) : ℂ) := by
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hnorm_b : ‖(b : ℂ)‖ < ‖(1 : ℂ)‖ := by simpa [Complex.norm_real] using hb
  have hden_ne : ∀ ν : ℝ, 1 - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν) ≠ 0 :=
    sub_mul_cexp_ne_zero hnorm_b.ne'
  have hpt : ∀ ν : ℝ,
      ((a : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν)) ^ n₁ *
        Complex.exp (-2 * Real.pi * Complex.I * n₂ * ν) /
        (1 - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν)) ^ (n₁ + 1) =
      ∑ k ∈ Finset.range (n₁ + 1),
        (Nat.choose n₁ k : ℂ) * (a : ℂ) ^ (n₁ - k) * ((a * b + c : ℝ) : ℂ) ^ k *
          (Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (n₂ : ℤ)) * ν) /
            (1 - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν)) ^ (k + 1)) := by
    intro ν
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ν)
    have hsplit : (a : ℂ) + (c : ℂ) * z =
        ((a * b + c : ℝ) : ℂ) * z + (a : ℂ) * (1 - (b : ℂ) * z) := by push_cast; ring
    change ((a : ℂ) + (c : ℂ) * z) ^ n₁ *
        Complex.exp (-2 * Real.pi * Complex.I * n₂ * ν) / (1 - (b : ℂ) * z) ^ (n₁ + 1) = _
    rw [hsplit, add_pow, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_split : (1 - (b : ℂ) * z) ^ (n₁ + 1) =
        (1 - (b : ℂ) * z) ^ (n₁ - k) * (1 - (b : ℂ) * z) ^ (k + 1) := by
      rw [← pow_add]; congr 1; omega
    have hexp : z ^ k * Complex.exp (-2 * Real.pi * Complex.I * n₂ * (ν : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (n₂ : ℤ)) * (ν : ℂ)) := by
      dsimp [z]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have hd1 : (1 - (b : ℂ) * z) ^ (n₁ - k) ≠ 0 := pow_ne_zero _ (hden_ne ν)
    rw [mul_pow, mul_pow, hpow_split]
    calc ((a * b + c : ℝ) : ℂ) ^ k * z ^ k * ((a : ℂ) ^ (n₁ - k) * (1 - (b : ℂ) * z) ^ (n₁ - k)) *
            (Nat.choose n₁ k : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n₂ * (ν : ℂ)) /
            ((1 - (b : ℂ) * z) ^ (n₁ - k) * (1 - (b : ℂ) * z) ^ (k + 1))
        = (Nat.choose n₁ k : ℂ) * (a : ℂ) ^ (n₁ - k) * ((a * b + c : ℝ) : ℂ) ^ k *
            ((1 - (b : ℂ) * z) ^ (n₁ - k) *
              (z ^ k * Complex.exp (-2 * Real.pi * Complex.I * n₂ * (ν : ℂ))) /
              ((1 - (b : ℂ) * z) ^ (n₁ - k) * (1 - (b : ℂ) * z) ^ (k + 1))) := by ring
      _ = (Nat.choose n₁ k : ℂ) * (a : ℂ) ^ (n₁ - k) * ((a * b + c : ℝ) : ℂ) ^ k *
            (Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (n₂ : ℤ)) * (ν : ℂ)) /
              (1 - (b : ℂ) * z) ^ (k + 1)) := by
          rw [hexp, mul_div_mul_left _ _ hd1]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_exp_div_one_sub_mul_exp_pow hb]
    have hsub : Finset.range (min n₁ n₂ + 1) ⊆ Finset.range (n₁ + 1) :=
      Finset.range_mono (Nat.succ_le_succ (min_le_left n₁ n₂))
    rw [← Finset.sum_subset hsub]
    · push_cast
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_min : k ≤ min n₁ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk2 : k ≤ n₂ := le_trans hk_min (min_le_right n₁ n₂)
      simp only [hk2, ↓reduceIte]; ring
    · intro k hk hnot
      have hk_gt : ¬ k ≤ n₂ := by
        have hk1 : k ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hnm : ¬ k < min n₁ n₂ + 1 := Finset.mem_range.not.mp hnot
        omega
      simp [hk_gt]
  · intro k _
    exact (Continuous.mul continuous_const
      (Continuous.div (by fun_prop) (by fun_prop)
        (fun ν ↦ pow_ne_zero (k + 1) (hden_ne ν)))).intervalIntegrable _ _


end Papers.arxiv_2402_01563
