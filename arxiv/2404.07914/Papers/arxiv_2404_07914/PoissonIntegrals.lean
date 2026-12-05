module

/- Source paper attribution (adapted work):
   Adapted from: Georgios D. Kolezas, George Fikioris, and John A. Roumeliotis,
   "Convergence, divergence, and inherent oscillations in MFS solutions of
   two-dimensional Laplace-Neumann problems", arXiv:2404.07914 (2024-04-11),
   https://arxiv.org/abs/2404.07914. Copyright (c) 2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Preliminary Poisson Integrals and Logarithmic Fourier Series

This module formalizes the definite integrals, Poisson-kernel circle integrals, and logarithmic
and Poisson Fourier series from Section 2, Appendix A, and Appendix C eq. `\eqref{identity}` of
Georgios D. Kolezas,
George Fikioris, and John A. Roumeliotis, *Convergence, divergence, and inherent oscillations in
MFS solutions of two-dimensional Laplace-Neumann problems* (`arXiv:2404.07914v1`).

## Main declarations

- `Papers.arxiv_2404_07914.mfsIntegral`, `Papers.arxiv_2404_07914.mfsIntegral_def`,
  `Papers.arxiv_2404_07914.mfsIntegral_eq_integral_zero_two_pi`: the parametric elliptic-Neumann
  definite integral `J(m, x, y)` on `[-π, π]` and its `2π`-periodic counterpart on `[0, 2π]`.
- `Papers.arxiv_2404_07914.mfsIntegral_eq`: closed-form evaluation of `J(m, x, y)` for
  `0 < y ≤ 1 < x` via unit-circle contour integration (for `0 < y < 1`) and dominated
  convergence as `y → 1⁻`.
- `Papers.arxiv_2404_07914.mfsIntegral_one_add_inv`: reflection identity
  `J(m, x, 1) + J(m, x⁻¹, 1) = if m = 0 then 2 * π else 0` for `0 < x`, `x ≠ 1`.
- `Papers.arxiv_2404_07914.poissonKernelIntegral_zero_of_one_lt`,
  `Papers.arxiv_2404_07914.poissonKernelIntegral_zero_of_lt_one`,
  `Papers.arxiv_2404_07914.poissonKernelIntegral_pos_of_one_lt`,
  `Papers.arxiv_2404_07914.poissonKernelIntegral_pos_of_lt_one` (together with their `[0, 2π]`
  forms `poissonKernelIntegral_zero_zero_two_pi_of_one_lt`,
  `poissonKernelIntegral_zero_zero_two_pi_of_lt_one`,
  `poissonKernelIntegral_pos_zero_two_pi_of_one_lt`,
  `poissonKernelIntegral_pos_zero_two_pi_of_lt_one`): closed-form Poisson-kernel cosine
  integrals for `m = 0` and `m ≥ 1` in both `x > 1` and `0 ≤ x < 1`.
- `Papers.arxiv_2404_07914.hasSum_log_one_sub_mul_cos`: Fourier cosine expansion of
  `-log √(1 - 2 * w * cos η + w ^ 2)` for `|w| < 1`.
- `Papers.arxiv_2404_07914.hasSum_radialLog`,
    `Papers.arxiv_2404_07914.hasSum_radialLog_complex`:
  Fourier cosine and bilateral complex-exponential expansions of
  `log (√(ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * cos θ) / ρ₃)` for `0 ≤ ρ₁ < ρ₂`, `0 < ρ₃`.
- `Papers.arxiv_2404_07914.hasSum_poissonRatio_lt_of_nonneg`,
  `Papers.arxiv_2404_07914.hasSum_poissonRatio_lt`,
  `Papers.arxiv_2404_07914.hasSum_mul_poissonRatio_lt`,
  `Papers.arxiv_2404_07914.hasSum_poissonRatio_gt`: bilateral Fourier expansions of
  `(ρ₁ - ρ₂ * cos θ) / (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * cos θ)` in the regimes `0 ≤ ρ₁ < ρ₂`
  and `0 ≤ ρ₂ < ρ₁`.

## Source correspondence

- `\eqref{idefinition}` (Section 2): `mfsIntegral`, `mfsIntegral_def`.
- `\eqref{ievaluated}` and Appendix A (`\eqref{parameter-tau}`--`\eqref{ievaluation-10}`):
  `mfsIntegral_eq`.
- `\eqref{ievaluated-circle-m-equals-zero}`: `poissonKernelIntegral_zero_of_one_lt`,
  `poissonKernelIntegral_zero_of_lt_one`, and `[0, 2π]` variants.
- `\eqref{ievaluated-circle-m-notequal-zero}` and line 186 reflection identity:
  `mfsIntegral_one_add_inv`, `poissonKernelIntegral_pos_of_one_lt`,
  `poissonKernelIntegral_pos_of_lt_one`, and `[0, 2π]` variants.
- `\eqref{identity1}`: `hasSum_poissonRatio_lt`, `hasSum_poissonRatio_lt_of_nonneg`,
  `hasSum_mul_poissonRatio_lt`.
- `\eqref{identity2}`: `hasSum_poissonRatio_gt`.
- `\eqref{identity3}`: `hasSum_radialLog`, `hasSum_radialLog_complex`.
- `\eqref{identity}` (Appendix C): `hasSum_log_one_sub_mul_cos`.

## Formalization Notes

- In `\eqref{identity1}` (`arXiv:2404.07914v1`, Section 2), the side condition is written
  `0 ≤ ρ₁ < ρ₂` alongside the uncancelled prefactor `-1 / (2 * ρ₁)` outside the sum, which
  produces an indeterminate `0 / 0` form at `ρ₁ = 0`. Cancelling one factor of `ρ₁ / ρ₂` yields
  the pole-free factorized series `-1 / (2 * ρ₂) * ∑_{n ≠ 0} (ρ₁ / ρ₂) ^ (|n| - 1) * e ^ (i n θ)`
  (`hasSum_poissonRatio_lt_of_nonneg`), which holds for all `0 ≤ ρ₁ < ρ₂` (including `ρ₁ = 0`,
  where both sides equal `-cos θ / ρ₂`), while the uncancelled expression
  (`hasSum_poissonRatio_lt`) holds for `0 < ρ₁ < ρ₂`.
- In line 186, the bottom integrals of `\eqref{ievaluated-circle-m-equals-zero}` and
  `\eqref{ievaluated-circle-m-notequal-zero}` for `0 ≤ x < 1` are deduced from
  `J(m, x, 1) + J(m, 1 / x, 1)`, which requires `x ≠ 0`; the endpoint `x = 0` is immediate by
  integrating `cos (m * θ)` directly.
-/

@[expose] public section

namespace Papers.arxiv_2404_07914

open scoped Real Topology

open Complex MeasureTheory

/-- Definite integral `J(m, x, y)` from Section 2 (`\eqref{idefinition}`):
`∫ θ in (-π)..π, ((1 - x * cos θ) * cos (m * θ)) /`
`(y ^ 2 + (1 - y ^ 2) * cos θ ^ 2 - 2 * x * cos θ + x ^ 2)`. -/
noncomputable def mfsIntegral (m : ℕ) (x y : ℝ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi,
    ((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) /
      (y ^ 2 + (1 - y ^ 2) * (Real.cos θ) ^ 2 - 2 * x * Real.cos θ + x ^ 2)

/-- Definitional unfolding lemma for `mfsIntegral`. -/
theorem mfsIntegral_def (m : ℕ) (x y : ℝ) :
    mfsIntegral m x y =
      ∫ θ in (-Real.pi)..Real.pi,
        ((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) /
          (y ^ 2 + (1 - y ^ 2) * (Real.cos θ) ^ 2 - 2 * x * Real.cos θ + x ^ 2) := rfl

private noncomputable def mfsDenom (x y θ : ℝ) : ℝ :=
  y ^ 2 + (1 - y ^ 2) * (Real.cos θ) ^ 2 - 2 * x * Real.cos θ + x ^ 2

private lemma mfsDenom_eq_cos_sin (x y θ : ℝ) :
    mfsDenom x y θ = (1 - x * Real.cos θ) ^ 2 + (x ^ 2 + y ^ 2 - 1) * Real.sin θ ^ 2 := by
  unfold mfsDenom; have hcs := Real.sin_sq_add_cos_sq θ; nlinarith

private lemma mfsDenom_eq_sub_sq (x y θ : ℝ) :
    mfsDenom x y θ = (x - Real.cos θ) ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by
  unfold mfsDenom; have hcs := Real.sin_sq_add_cos_sq θ; nlinarith

private lemma mfsDenom_ge_of_one_lt {x : ℝ} (hx : 1 < x) (y θ : ℝ) :
    (x - 1) ^ 2 ≤ mfsDenom x y θ := by
  rw [mfsDenom_eq_sub_sq]
  have h1 : x - 1 ≤ x - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h2 : 0 ≤ x - 1 := sub_nonneg.mpr hx.le
  have h3 : (x - 1) ^ 2 ≤ (x - Real.cos θ) ^ 2 := by nlinarith
  have h4 : 0 ≤ y ^ 2 * Real.sin θ ^ 2 := by positivity
  linarith

private lemma mfsDenom_pos_of_one_lt {x : ℝ} (hx : 1 < x) (y θ : ℝ) : 0 < mfsDenom x y θ :=
  lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hx)) (mfsDenom_ge_of_one_lt hx y θ)

private lemma mfsDenom_one_eq (x θ : ℝ) : mfsDenom x 1 θ = x ^ 2 - 2 * x * Real.cos θ + 1 := by
  unfold mfsDenom; ring

private lemma mfsDenom_one_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≠ 1) (θ : ℝ) :
    0 < x ^ 2 - 2 * x * Real.cos θ + 1 := by
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsq : 0 < (1 - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx1.symm)
  nlinarith

private lemma cos_nat_mul_add_two_pi (m : ℕ) (θ : ℝ) :
    Real.cos ((m : ℝ) * (θ + 2 * Real.pi)) = Real.cos ((m : ℝ) * θ) := by
  rw [mul_add]
  convert Real.cos_add_nat_mul_two_pi ((m : ℝ) * θ) m using 2

private lemma intervalIntegral_negpi_pi_eq_zero_two_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Function.Periodic f (2 * Real.pi)) :
    ∫ θ in (-Real.pi)..Real.pi, f θ = ∫ θ in 0..2 * Real.pi, f θ := by
  have hp := hf.intervalIntegral_add_eq (-Real.pi) 0
  rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hp

/-- The integral `mfsIntegral m x y` equals the corresponding integral over `[0, 2π]`. -/
theorem mfsIntegral_eq_integral_zero_two_pi (m : ℕ) (x y : ℝ) :
    mfsIntegral m x y =
      ∫ θ in 0..2 * Real.pi,
        ((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) /
          (y ^ 2 + (1 - y ^ 2) * (Real.cos θ) ^ 2 - 2 * x * Real.cos θ + x ^ 2) := by
  rw [mfsIntegral_def]
  exact intervalIntegral_negpi_pi_eq_zero_two_pi fun θ ↦ by
    simp [Real.cos_add_two_pi, cos_nat_mul_add_two_pi]

private lemma intervalIntegral_odd_eq_zero {f : ℝ → ℝ} (hf : ∀ θ, f (-θ) = -f θ) (a : ℝ) :
    ∫ θ in (-a)..a, f θ = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
  simp only [neg_neg] at h
  have hneg : ∫ θ in (-a)..a, f (-θ) = -∫ θ in (-a)..a, f θ := by
    simp_rw [hf, intervalIntegral.integral_neg]
  linarith

private lemma zpow_mul_sub_inv_decomp {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0) (hzw : z ≠ w) (m : ℕ) :
    (z ^ m)⁻¹ * (z - w)⁻¹ =
      -(∑ n ∈ Finset.range m, w ^ (-(n + 1 : ℤ)) * z ^ ((n : ℤ) - m)) +
        w ^ (-(m : ℤ)) * (z - w)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ']
      have hsub : z - w ≠ 0 := sub_ne_zero.mpr hzw
      have hterm : w ^ (-((0 : ℕ) + 1 : ℤ)) * z ^ (((0 : ℕ) : ℤ) - ↑(m + 1)) =
          w⁻¹ * (z ^ m * z)⁻¹ := by
        simp only [Nat.cast_zero, zero_add, zero_sub, zpow_neg, zpow_one, zpow_natCast, pow_succ]
      have htail :
          ∑ k ∈ Finset.range m, w ^ (-((k + 1 : ℕ) + 1 : ℤ)) * z ^ (((k + 1 : ℕ) : ℤ) - ↑(m + 1)) =
            w⁻¹ * ∑ k ∈ Finset.range m, w ^ (-(k + 1 : ℤ)) * z ^ ((k : ℤ) - m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : (((k + 1 : ℕ) : ℤ) - ↑(m + 1)) = (k : ℤ) - m := by push_cast; ring
        have hwk : (-((k + 1 : ℕ) + 1 : ℤ)) = -1 + -(k + 1 : ℤ) := by push_cast; ring
        rw [hk, hwk, zpow_add₀ hw, zpow_neg_one, mul_assoc]
      have hwm : w ^ (-(↑(m + 1) : ℤ)) = w⁻¹ * w ^ (-(m : ℤ)) := by
        rw [show (-(↑(m + 1) : ℤ)) = -1 + -(m : ℤ) by push_cast; ring, zpow_add₀ hw, zpow_neg_one]
      rw [hterm, htail, hwm]
      calc
        (z ^ (m + 1))⁻¹ * (z - w)⁻¹
          = w⁻¹ * (w * ((z ^ m * z)⁻¹ * (z - w)⁻¹)) := by rw [pow_succ]; field_simp
        _ = w⁻¹ * ((z ^ m)⁻¹ * (z - w)⁻¹ - (z ^ m * z)⁻¹) := by congr 1; field_simp; ring
        _ = w⁻¹ * (-(∑ n ∈ Finset.range m, w ^ (-(n + 1 : ℤ)) * z ^ ((n : ℤ) - m)) +
              w ^ (-(m : ℤ)) * (z - w)⁻¹ - (z ^ m * z)⁻¹) := by rw [← ih]
        _ = -(w⁻¹ * ∑ k ∈ Finset.range m, w ^ (-(k + 1 : ℤ)) * z ^ ((k : ℤ) - m) +
              w⁻¹ * (z ^ m * z)⁻¹) + w⁻¹ * w ^ (-(m : ℤ)) * (z - w)⁻¹ := by
              rw [add_comm (w⁻¹ * ∑ _ ∈ _, _)]; ring

private lemma continuousOn_zpow_sphere (k : ℤ) :
    ContinuousOn (fun z : ℂ ↦ z ^ k) (Metric.sphere 0 1) :=
  continuousOn_id.zpow₀ _ fun z hz ↦ Or.inl (norm_pos_iff.mp (by
    have hzn : ‖id z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    linarith))

private lemma continuousOn_inv_pow_sphere (m : ℕ) :
    ContinuousOn (fun z : ℂ ↦ (z ^ m)⁻¹) (Metric.sphere 0 1) :=
  ContinuousOn.inv₀ (continuousOn_id.pow m) fun z hz ↦ pow_ne_zero m (norm_pos_iff.mp (by
    have hzn : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    linarith))

private lemma continuousOn_inv_sub_sphere {w : ℂ} (hw : 1 < ‖w‖) :
    ContinuousOn (fun z : ℂ ↦ (z - w)⁻¹) (Metric.sphere 0 1) :=
  ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 ↦ by
    have hzn : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    rw [sub_eq_zero] at h0; rw [h0] at hzn; linarith

private lemma circleIntegral_inv_pow_mul_inv_sub {w : ℂ} (hw : 1 < ‖w‖) (m : ℕ) :
    (∮ z in C(0, 1), (z ^ m)⁻¹ * (z - w)⁻¹) =
      if m = 0 then 0 else -(2 * Real.pi * I) * w ^ (-(m : ℤ)) := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hw)
  have hdiff_inv : DiffContOnCl ℂ (fun z : ℂ ↦ (z - w)⁻¹) (Metric.ball 0 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball (0 : ℂ) one_ne_zero]
    refine DifferentiableOn.inv (differentiableOn_id.sub (differentiableOn_const w)) fun z hz h ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz; rw [sub_eq_zero] at h; subst h; linarith
  have hrem_zero : ∀ c : ℂ, (∮ z in C(0, 1), c * (z - w)⁻¹) = 0 := fun c ↦ by
    rw [circleIntegral.integral_const_mul, hdiff_inv.circleIntegral_eq_zero zero_le_one, mul_zero]
  cases m with
  | zero => simpa using hrem_zero 1
  | succ k =>
      have h_eq : Set.EqOn (fun z : ℂ ↦ (z ^ (k + 1))⁻¹ * (z - w)⁻¹)
          (fun z : ℂ ↦
            -(∑ n ∈ Finset.range (k + 1), w ^ (-(n + 1 : ℤ)) * z ^ ((n : ℤ) - ↑(k + 1))) +
              w ^ (-(↑(k + 1) : ℤ)) * (z - w)⁻¹) (Metric.sphere 0 1) := fun z hz ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hz
        have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact zero_lt_one)
        exact zpow_mul_sub_inv_decomp hw0 hz0 (fun h ↦ by subst h; linarith) (k + 1)
      have h_int_term : ∀ n ∈ Finset.range (k + 1),
          CircleIntegrable (fun z : ℂ ↦ w ^ (-(n + 1 : ℤ)) * z ^ ((n : ℤ) - ↑(k + 1))) 0 1 :=
        fun n _ ↦ ContinuousOn.circleIntegrable zero_le_one
          (continuousOn_const.mul (continuousOn_zpow_sphere _))
      have h_int_sum : CircleIntegrable (fun z : ℂ ↦
          -(∑ n ∈ Finset.range (k + 1), w ^ (-(n + 1 : ℤ)) * z ^ ((n : ℤ) - ↑(k + 1)))) 0 1 :=
        (CircleIntegrable.sum _ h_int_term).neg.congr_codiscreteWithin
          (Filter.Eventually.of_forall fun _ ↦ by simp [Finset.sum_apply])
      have h_int_rem : CircleIntegrable (fun z : ℂ ↦ w ^ (-(↑(k + 1) : ℤ)) * (z - w)⁻¹) 0 1 :=
        ContinuousOn.circleIntegrable zero_le_one
          (continuousOn_const.mul (continuousOn_inv_sub_sphere hw))
      rw [circleIntegral.integral_congr zero_le_one h_eq,
        circleIntegral.integral_add h_int_sum h_int_rem, hrem_zero, add_zero]
      have h_neg : (∮ z in C(0, 1), -(∑ n ∈ Finset.range (k + 1),
            w ^ (-(n + 1 : ℤ)) * z ^ ((n : ℤ) - ↑(k + 1)))) =
          -(∮ z in C(0, 1), ∑ n ∈ Finset.range (k + 1),
            (fun z ↦ w ^ (-(n + 1 : ℤ)) * z ^ ((n : ℤ) - ↑(k + 1))) z) := by
        simp [circleIntegral, intervalIntegral.integral_neg]
      change (∮ z in C(0, 1), -(∑ n ∈ Finset.range (k + 1),
          w ^ (-(n + 1 : ℤ)) * z ^ ((n : ℤ) - ↑(k + 1)))) = _
      rw [h_neg, circleIntegral.integral_fun_sum h_int_term]
      have h_sum_eval :
          ∑ n ∈ Finset.range (k + 1),
              (∮ z in C(0, 1), w ^ (-(n + 1 : ℤ)) * z ^ ((n : ℤ) - ↑(k + 1))) =
            w ^ (-(↑(k + 1) : ℤ)) * (2 * Real.pi * I) := by
        rw [Finset.sum_eq_single k]
        · have hkexp : ((k : ℤ) - ↑(k + 1)) = -1 := by push_cast; ring
          simp only [hkexp, zpow_neg_one, circleIntegral.integral_const_mul]
          simpa using congrArg (w ^ (-(↑(k + 1) : ℤ)) * ·)
            (circleIntegral.integral_sub_center_inv (0 : ℂ) one_ne_zero)
        · intro n _ hnk
          have hne : ((n : ℤ) - ↑(k + 1)) ≠ -1 := fun h ↦ hnk (by omega)
          rw [circleIntegral.integral_const_mul]
          have h0 : (∮ z in C(0, 1), (z - 0) ^ ((n : ℤ) - ↑(k + 1))) = 0 :=
            circleIntegral.integral_sub_zpow_of_ne hne 0 0 1
          simp only [sub_zero] at h0; rw [h0, mul_zero]
        · simp
      rw [h_sum_eval]; simp [mul_comm]

private lemma intervalIntegrable_ofReal_div_mfsDenom {x y : ℝ} (hx : 1 < x) {f : ℝ → ℝ}
    (hf : Continuous f) :
    IntervalIntegrable (fun θ ↦ ((f θ / mfsDenom x y θ : ℝ) : ℂ)) volume (-Real.pi) Real.pi :=
  (Complex.continuous_ofReal.comp (hf.div (by unfold mfsDenom; fun_prop)
    fun θ ↦ (mfsDenom_pos_of_one_lt hx y θ).ne')).intervalIntegrable (-Real.pi) Real.pi

private lemma mfsIntegral_eq_of_lt_one {m : ℕ} {x y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hx : 1 < x) :
    mfsIntegral m x y =
      Real.pi * ((1 - y) ^ m - (1 + y) ^ m) /
        (y * (x + Real.sqrt (x ^ 2 + y ^ 2 - 1)) ^ m) := by
  set τ : ℝ := Real.sqrt (x ^ 2 + y ^ 2 - 1)
  have hτ_sq_arg : 0 < x ^ 2 + y ^ 2 - 1 := by nlinarith
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hτ_sq_arg
  have hτ_sq : τ ^ 2 = x ^ 2 + y ^ 2 - 1 := Real.sq_sqrt hτ_sq_arg.le
  have hτ_lt_x : τ < x := by nlinarith [sq_nonneg (x - τ)]
  have hx_sub_τ_pos : 0 < x - τ := sub_pos.mpr hτ_lt_x
  have hx_add_τ_pos : 0 < x + τ := by linarith
  have hdiff_sq : (x - τ) * (x + τ) = 1 - y ^ 2 := by nlinarith
  have hτ_gt : x + y - 1 < τ := by
    have hxy_pos : 0 < x + y - 1 := by linarith
    have hsq : (x + y - 1) ^ 2 < τ ^ 2 := by rw [hτ_sq]; nlinarith
    nlinarith
  set z₁ : ℝ := (1 - y) / (x - τ)
  set z₂ : ℝ := (1 + y) / (x - τ)
  have hz₁_gt_one : 1 < z₁ := by rw [one_lt_div hx_sub_τ_pos]; linarith
  have hz₁_lt_z₂ : z₁ < z₂ := by rw [div_lt_div_iff_of_pos_right hx_sub_τ_pos]; linarith
  have hz₂_gt_one : 1 < z₂ := lt_trans hz₁_gt_one hz₁_lt_z₂
  have hz₁_norm : 1 < ‖(z₁ : ℂ)‖ := by
    simpa [Real.norm_of_nonneg (zero_le_one.trans hz₁_gt_one.le)] using hz₁_gt_one
  have hz₂_norm : 1 < ‖(z₂ : ℂ)‖ := by
    simpa [Real.norm_of_nonneg (zero_le_one.trans hz₂_gt_one.le)] using hz₂_gt_one
  have hz₁₂_ne : (z₂ : ℂ) - (z₁ : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne hz₁_lt_z₂.ne')
  have hD_pos : ∀ θ : ℝ, 0 < mfsDenom x y θ := fun θ ↦ mfsDenom_pos_of_one_lt hx y θ
  have h_odd : ∫ θ in (-Real.pi)..Real.pi,
      -(τ * Real.sin θ * Real.cos ((m : ℝ) * θ)) / mfsDenom x y θ = 0 := by
    refine intervalIntegral_odd_eq_zero (fun θ ↦ ?_) Real.pi
    have hD_even : mfsDenom x y (-θ) = mfsDenom x y θ := by simp [mfsDenom, Real.cos_neg]
    simp [Real.sin_neg, Real.cos_neg, hD_even, neg_div]
  have h_int_re := intervalIntegrable_ofReal_div_mfsDenom (x := x) (y := y) hx
    (f := fun θ ↦ (1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) (by fun_prop)
  have h_int_im := intervalIntegrable_ofReal_div_mfsDenom (x := x) (y := y) hx
    (f := fun θ ↦ -(τ * Real.sin θ * Real.cos ((m : ℝ) * θ))) (by fun_prop)
  have h_complex_negpi_pi : (mfsIntegral m x y : ℂ) = ∫ θ in (-Real.pi)..Real.pi,
      (Real.cos ((m : ℝ) * θ) : ℂ) / (1 - (x : ℂ) * Real.cos θ + I * τ * Real.sin θ) := by
    have h1 : (mfsIntegral m x y : ℂ) = ∫ θ in (-Real.pi)..Real.pi,
        (((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ) / mfsDenom x y θ : ℝ) : ℂ) := by
      rw [mfsIntegral_def, intervalIntegral.integral_ofReal]; rfl
    have h2 : ∫ θ in (-Real.pi)..Real.pi,
        ((-(τ * Real.sin θ * Real.cos ((m : ℝ) * θ)) / mfsDenom x y θ : ℝ) : ℂ) = 0 := by
      rw [intervalIntegral.integral_ofReal, h_odd, Complex.ofReal_zero]
    have h_sum : (mfsIntegral m x y : ℂ) =
        (∫ θ in (-Real.pi)..Real.pi,
          (((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ) / mfsDenom x y θ : ℝ) : ℂ)) +
          I * (∫ θ in (-Real.pi)..Real.pi,
            ((-(τ * Real.sin θ * Real.cos ((m : ℝ) * θ)) / mfsDenom x y θ : ℝ) : ℂ)) := by
      rw [h1, h2, mul_zero, add_zero]
    have h_int_im_mul : IntervalIntegrable (fun θ : ℝ ↦
        I * ((-(τ * Real.sin θ * Real.cos ((m : ℝ) * θ)) / mfsDenom x y θ : ℝ) : ℂ))
        volume (-Real.pi) Real.pi := by
      simpa [smul_eq_mul] using h_int_im.const_mul (I : ℂ)
    rw [h_sum, ← intervalIntegral.integral_const_mul I,
      ← intervalIntegral.integral_add h_int_re h_int_im_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hDne : (mfsDenom x y θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hD_pos θ).ne'
    have hdenom_fac : (1 - (x : ℂ) * Real.cos θ + I * τ * Real.sin θ) *
        (1 - (x : ℂ) * Real.cos θ - I * τ * Real.sin θ) = (mfsDenom x y θ : ℂ) := by
      rw [mfsDenom_eq_cos_sin, ← hτ_sq]; push_cast; ring_nf; rw [I_sq]; ring
    have hden_ne : (1 - (x : ℂ) * Real.cos θ + I * τ * Real.sin θ) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hdenom_fac; exact hDne hdenom_fac.symm
    change ((↑((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ) / mfsDenom x y θ) : ℂ) +
        I * ↑(-(τ * Real.sin θ * Real.cos ((m : ℝ) * θ)) / mfsDenom x y θ)) = _
    rw [eq_div_iff hden_ne]
    calc ((↑(((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) / mfsDenom x y θ) : ℂ) +
            I * (↑(-(τ * Real.sin θ * Real.cos ((m : ℝ) * θ)) / mfsDenom x y θ) : ℂ)) *
          (1 - (x : ℂ) * Real.cos θ + I * τ * Real.sin θ)
        = (Real.cos ((m : ℝ) * θ) : ℂ) * (((1 - (x : ℂ) * Real.cos θ - I * τ * Real.sin θ) *
            (1 - (x : ℂ) * Real.cos θ + I * τ * Real.sin θ)) / (mfsDenom x y θ : ℂ)) := by
            push_cast; ring
      _ = (Real.cos ((m : ℝ) * θ) : ℂ) := by
            rw [mul_comm (1 - (x : ℂ) * Real.cos θ - I * τ * Real.sin θ), hdenom_fac,
              div_self hDne, mul_one]
  have h_zero_two_pi : (mfsIntegral m x y : ℂ) = ∫ θ in 0..2 * Real.pi,
      (Real.cos ((m : ℝ) * θ) : ℂ) / (1 - (x : ℂ) * Real.cos θ + I * τ * Real.sin θ) := by
    rw [h_complex_negpi_pi]
    exact intervalIntegral_negpi_pi_eq_zero_two_pi fun θ ↦ by
      simp [Real.cos_add_two_pi, Real.sin_add_two_pi, cos_nat_mul_add_two_pi]
  have h_circle_eq : (mfsIntegral m x y : ℂ) = (I / ((x - τ : ℝ) : ℂ)) *
      ∮ z in C(0, 1), (z ^ (2 * m) + 1) / (z ^ m * (z - (z₁ : ℂ)) * (z - (z₂ : ℂ))) := by
    rw [h_zero_two_pi, ← circleIntegral.integral_const_mul]
    unfold circleIntegral; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set z : ℂ := circleMap 0 1 θ
    have hz_def : z = exp (θ * I) := by simp [z, circleMap]
    have hz_ne : z ≠ 0 := by rw [hz_def]; exact exp_ne_zero _
    have hz_norm : ‖z‖ = 1 := by rw [hz_def]; exact norm_exp_ofReal_mul_I θ
    have hz_z₁ : z - (z₁ : ℂ) ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero] at h0; have := congrArg norm h0; rw [hz_norm] at this; linarith [hz₁_norm]
    have hz_z₂ : z - (z₂ : ℂ) ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero] at h0; have := congrArg norm h0; rw [hz_norm] at this; linarith [hz₂_norm]
    have hquad : ((x - τ : ℝ) : ℂ) * (z - (z₁ : ℂ)) * (z - (z₂ : ℂ)) =
        ((x - τ : ℝ) : ℂ) * z ^ 2 - 2 * z + ((x + τ : ℝ) : ℂ) := by
      have hz₁₂_prod : ((x - τ : ℝ) : ℂ) * (z₁ : ℂ) * (z₂ : ℂ) = ((x + τ : ℝ) : ℂ) := by
        exact_mod_cast (by
          calc (x - τ) * z₁ * z₂ = (1 - y ^ 2) / (x - τ) := by simp [z₁, z₂]; field_simp; ring
          _ = x + τ := by rw [← hdiff_sq]; field_simp)
      have hz₁₂_sum : ((x - τ : ℝ) : ℂ) * ((z₁ : ℂ) + (z₂ : ℂ)) = 2 := by
        exact_mod_cast (by simp [z₁, z₂]; field_simp; ring)
      calc ((x - τ : ℝ) : ℂ) * (z - (z₁ : ℂ)) * (z - (z₂ : ℂ))
          = ((x - τ : ℝ) : ℂ) * z ^ 2 - (((x - τ : ℝ) : ℂ) * ((z₁ : ℂ) + (z₂ : ℂ))) * z +
              ((x - τ : ℝ) : ℂ) * (z₁ : ℂ) * (z₂ : ℂ) := by ring
        _ = ((x - τ : ℝ) : ℂ) * z ^ 2 - 2 * z + ((x + τ : ℝ) : ℂ) := by rw [hz₁₂_sum, hz₁₂_prod]
    have hexp_inv : z⁻¹ = Real.cos θ - Real.sin θ * I := by
      rw [hz_def, ← exp_neg, show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
    have hexp_pos : z = Real.cos θ + Real.sin θ * I := by rw [hz_def, exp_ofReal_mul_I]
    have hcos_θ : (Real.cos θ : ℂ) = (z + z⁻¹) / 2 := by rw [hexp_inv, hexp_pos]; ring
    have hsin_θ : (Real.sin θ : ℂ) = (z - z⁻¹) / (2 * I) := by
      rw [hexp_inv, hexp_pos]; have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
      field_simp; ring
    have hcos_mθ : (Real.cos ((m : ℝ) * θ) : ℂ) = (z ^ (2 * m) + 1) / (2 * z ^ m) := by
      have hzm : z ^ m = exp ((((m : ℝ) * θ : ℝ) : ℂ) * I) := by
        rw [hz_def, ← exp_nat_mul]; congr 1; push_cast; ring
      have h1 : z ^ m = Real.cos ((m : ℝ) * θ) + Real.sin ((m : ℝ) * θ) * I := by
        rw [hzm, exp_ofReal_mul_I]
      have h2 : (z ^ m)⁻¹ = Real.cos ((m : ℝ) * θ) - Real.sin ((m : ℝ) * θ) * I := by
        rw [hzm, ← exp_neg,
          show -((((m : ℝ) * θ : ℝ) : ℂ) * I) = ((-((m : ℝ) * θ) : ℝ) : ℂ) * I by push_cast; ring,
          exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
      have hcs : (Real.cos ((m : ℝ) * θ) : ℂ) = (z ^ m + (z ^ m)⁻¹) / 2 := by rw [h2, h1]; ring
      rw [hcs, Nat.two_mul, pow_add]; field_simp [pow_ne_zero m hz_ne]
    have h_lin_trig : 1 - (x : ℂ) * Real.cos θ + I * τ * Real.sin θ =
        -(((x - τ : ℝ) : ℂ) * z ^ 2 - 2 * z + ((x + τ : ℝ) : ℂ)) / (2 * z) := by
      rw [hcos_θ, hsin_θ]; push_cast; field_simp [hz_ne, I_ne_zero]; ring
    have h_deriv : deriv (circleMap 0 1) θ = z * I := by simp [z, circleMap_zero, deriv_circleMap]
    rw [h_lin_trig, ← hquad, hcos_mθ, h_deriv, smul_eq_mul]
    have hxτ_ne : ((x - τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_sub_τ_pos.ne'
    field_simp [hz_ne, pow_ne_zero m hz_ne, hxτ_ne, hz_z₁, hz_z₂]; rw [I_sq]; ring
  have hsplit_eq :
      Set.EqOn (fun z : ℂ ↦ (z ^ (2 * m) + 1) / (z ^ m * (z - (z₁ : ℂ)) * (z - (z₂ : ℂ))))
        (fun z : ℂ ↦
          z ^ m / ((z - (z₁ : ℂ)) * (z - (z₂ : ℂ))) +
            ((z₂ : ℂ) - (z₁ : ℂ))⁻¹ *
              ((z ^ m)⁻¹ * (z - (z₂ : ℂ))⁻¹ - (z ^ m)⁻¹ * (z - (z₁ : ℂ))⁻¹))
        (Metric.sphere 0 1) := by
    intro z hz; dsimp only; rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact zero_lt_one)
    have hz₁ : z - (z₁ : ℂ) ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero] at h0; have := congrArg norm h0; rw [hz] at this; linarith [hz₁_norm]
    have hz₂ : z - (z₂ : ℂ) ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero] at h0; have := congrArg norm h0; rw [hz] at this; linarith [hz₂_norm]
    rw [Nat.two_mul, pow_add]; field_simp [pow_ne_zero m hz0, hz₁, hz₂, hz₁₂_ne]; ring
  have hholo : (∮ z in C(0, 1), z ^ m / ((z - (z₁ : ℂ)) * (z - (z₂ : ℂ)))) = 0 := by
    refine DiffContOnCl.circleIntegral_eq_zero zero_le_one (DifferentiableOn.diffContOnCl ?_)
    rw [closure_ball (0 : ℂ) one_ne_zero]
    refine DifferentiableOn.div (differentiableOn_id.pow m)
      ((differentiableOn_id.sub (differentiableOn_const _)).mul
        (differentiableOn_id.sub (differentiableOn_const _))) fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    refine mul_ne_zero ?_ ?_ <;> (intro h0; rw [sub_eq_zero] at h0; subst h0)
    · linarith [hz₁_norm]
    · linarith [hz₂_norm]
  have h_ci_1 : CircleIntegrable (fun z : ℂ ↦ z ^ m / ((z - (z₁ : ℂ)) * (z - (z₂ : ℂ)))) 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one (ContinuousOn.div (continuousOn_id.pow m)
      ((continuousOn_id.sub continuousOn_const).mul (continuousOn_id.sub continuousOn_const))
      fun z hz ↦ ?_)
    rw [Metric.mem_sphere, dist_zero_right] at hz
    refine mul_ne_zero ?_ ?_ <;> (intro h0; rw [sub_eq_zero] at h0; subst h0)
    · linarith [hz₁_norm]
    · linarith [hz₂_norm]
  have h_ci_p2 : CircleIntegrable (fun z : ℂ ↦ (z ^ m)⁻¹ * (z - (z₂ : ℂ))⁻¹) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one
      ((continuousOn_inv_pow_sphere m).mul (continuousOn_inv_sub_sphere hz₂_norm))
  have h_ci_p1 : CircleIntegrable (fun z : ℂ ↦ (z ^ m)⁻¹ * (z - (z₁ : ℂ))⁻¹) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one
      ((continuousOn_inv_pow_sphere m).mul (continuousOn_inv_sub_sphere hz₁_norm))
  have h_ci_2 : CircleIntegrable (fun z : ℂ ↦ ((z₂ : ℂ) - (z₁ : ℂ))⁻¹ *
      ((z ^ m)⁻¹ * (z - (z₂ : ℂ))⁻¹ - (z ^ m)⁻¹ * (z - (z₁ : ℂ))⁻¹)) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one (continuousOn_const.mul
      (((continuousOn_inv_pow_sphere m).mul (continuousOn_inv_sub_sphere hz₂_norm)).sub
        ((continuousOn_inv_pow_sphere m).mul (continuousOn_inv_sub_sphere hz₁_norm))))
  rw [circleIntegral.integral_congr zero_le_one hsplit_eq,
    circleIntegral.integral_add h_ci_1 h_ci_2, hholo, zero_add,
    circleIntegral.integral_const_mul, circleIntegral.integral_sub h_ci_p2 h_ci_p1,
    circleIntegral_inv_pow_mul_inv_sub hz₂_norm m,
    circleIntegral_inv_pow_mul_inv_sub hz₁_norm m] at h_circle_eq
  cases m with
  | zero =>
      simp only [↓reduceIte, sub_self, mul_zero, pow_zero] at h_circle_eq ⊢
      exact Complex.ofReal_injective (by simpa using h_circle_eq)
  | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h_circle_eq
      have hz₁_inv : (z₁ : ℂ)⁻¹ = (((1 + y) / (x + τ) : ℝ) : ℂ) := by
        exact_mod_cast (by simp only [z₁]; rw [inv_div,
          div_eq_div_iff (sub_ne_zero.mpr hy1.ne') hx_add_τ_pos.ne']; linarith [hdiff_sq])
      have hz₂_inv : (z₂ : ℂ)⁻¹ = (((1 - y) / (x + τ) : ℝ) : ℂ) := by
        exact_mod_cast (by simp only [z₂]; rw [inv_div,
          div_eq_div_iff (by linarith) hx_add_τ_pos.ne']; linarith [hdiff_sq])
      have hz_diff_prod : ((x - τ : ℝ) : ℂ) * ((z₂ : ℂ) - (z₁ : ℂ)) = ((2 * y : ℝ) : ℂ) := by
        exact_mod_cast (by simp [z₁, z₂]; field_simp; ring)
      have hpow₁ :
          (z₁ : ℂ) ^ (-(↑(k + 1) : ℤ)) = (((1 + y) ^ (k + 1) / (x + τ) ^ (k + 1) : ℝ) : ℂ) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, hz₁_inv]; push_cast; rw [div_pow]
      have hpow₂ :
          (z₂ : ℂ) ^ (-(↑(k + 1) : ℤ)) = (((1 - y) ^ (k + 1) / (x + τ) ^ (k + 1) : ℝ) : ℂ) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, hz₂_inv]; push_cast; rw [div_pow]
      have hxτ_ne : ((x - τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_sub_τ_pos.ne'
      have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
      have hxτ_add_ne : ((x + τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_add_τ_pos.ne'
      have h_simp_c : (I / ((x - τ : ℝ) : ℂ)) * (((z₂ : ℂ) - (z₁ : ℂ))⁻¹ *
            (-(2 * Real.pi * I) * (z₂ : ℂ) ^ (-(↑(k + 1) : ℤ)) -
              -(2 * Real.pi * I) * (z₁ : ℂ) ^ (-(↑(k + 1) : ℤ)))) =
          ((Real.pi * ((1 - y) ^ (k + 1) - (1 + y) ^ (k + 1)) /
              (y * (x + τ) ^ (k + 1)) : ℝ) : ℂ) := by
        rw [hpow₁, hpow₂]
        have hstep1 : (I / ((x - τ : ℝ) : ℂ)) * (((z₂ : ℂ) - (z₁ : ℂ))⁻¹ *
              (-(2 * Real.pi * I) * (((1 - y) ^ (k + 1) / (x + τ) ^ (k + 1) : ℝ) : ℂ) -
                -(2 * Real.pi * I) * (((1 + y) ^ (k + 1) / (x + τ) ^ (k + 1) : ℝ) : ℂ))) =
            (2 * (I ^ 2) * Real.pi *
              ((((1 + y) ^ (k + 1) - (1 - y) ^ (k + 1)) / (x + τ) ^ (k + 1) : ℝ) : ℂ)) /
              (((x - τ : ℝ) : ℂ) * ((z₂ : ℂ) - (z₁ : ℂ))) := by
          push_cast; field_simp [hxτ_ne, hz₁₂_ne]; ring
        rw [hstep1, I_sq, hz_diff_prod]; push_cast; field_simp [hy_ne, hxτ_add_ne]; ring
      rw [h_simp_c] at h_circle_eq; exact Complex.ofReal_injective h_circle_eq

/-- Closed-form evaluation of `mfsIntegral m x y` (`\eqref{ievaluated}`) for `0 < y ≤ 1 < x`,
proved by unit-circle contour integration for `y < 1` and dominated convergence as `y → 1⁻`. -/
theorem mfsIntegral_eq {m : ℕ} {x y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (hx : 1 < x) :
    mfsIntegral m x y =
      Real.pi * ((1 - y) ^ m - (1 + y) ^ m) /
        (y * (x + Real.sqrt (x ^ 2 + y ^ 2 - 1)) ^ m) := by
  rcases lt_or_eq_of_le hy1 with hy_lt | rfl
  · exact mfsIntegral_eq_of_lt_one hy0 hy_lt hx
  · let l : Filter ℝ := nhdsWithin (1 : ℝ) (Set.Ioo 0 1)
    have hl_ne : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
    let g : ℝ → ℝ := fun t ↦
      Real.pi * ((1 - t) ^ m - (1 + t) ^ m) / (t * (x + Real.sqrt (x ^ 2 + t ^ 2 - 1)) ^ m)
    have hF_lim : Filter.Tendsto (fun t ↦ mfsIntegral m x t) l (𝓝 (mfsIntegral m x 1)) := by
      simp only [mfsIntegral_def]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (1 + x) / (x - 1) ^ 2) ?_ ?_ intervalIntegrable_const ?_
      · exact Filter.Eventually.of_forall fun t ↦ (Continuous.div (by fun_prop)
          (by unfold mfsDenom; fun_prop) fun θ ↦
            (mfsDenom_pos_of_one_lt hx t θ).ne').aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun θ _ ↦ ?_
        have h1 : |1 - x * Real.cos θ| ≤ 1 + x := calc
          |1 - x * Real.cos θ| ≤ |1| + |x * Real.cos θ| := abs_sub 1 (x * Real.cos θ)
          _ = 1 + x * |Real.cos θ| := by rw [abs_one, abs_mul, abs_of_pos (lt_trans zero_lt_one hx)]
          _ ≤ 1 + x * 1 := by gcongr; exact Real.abs_cos_le_one θ
          _ = 1 + x := by ring
        have hnum : |(1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)| ≤ 1 + x := by
          rw [abs_mul]
          exact (mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans
            (by ring_nf; rfl)
        change |(1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ) / mfsDenom x t θ| ≤
          (1 + x) / (x - 1) ^ 2
        rw [abs_div, abs_of_pos (mfsDenom_pos_of_one_lt hx t θ)]
        exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos (sub_pos.mpr hx))
          (mfsDenom_ge_of_one_lt hx t θ)
      · exact Filter.Eventually.of_forall fun θ _ ↦
          (Continuous.div (by fun_prop) (by unfold mfsDenom; fun_prop)
            fun t ↦ (mfsDenom_pos_of_one_lt hx t θ).ne').continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
    have hg_eq : ∀ᶠ t in l, mfsIntegral m x t = g t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mfsIntegral_eq_of_lt_one ht.1 ht.2 hx
    have hg_cont : ContinuousAt g 1 := by
      refine ContinuousAt.div (by fun_prop) (continuousAt_id.mul
        ((continuousAt_const.add (Continuous.continuousAt (by fun_prop))).pow m)) ?_
      rw [show Real.sqrt (x ^ 2 + (1 : ℝ) ^ 2 - 1) = x by
        rw [one_pow, add_sub_cancel_right, Real.sqrt_sq (by linarith)], one_mul]
      exact pow_ne_zero m (by linarith)
    exact tendsto_nhds_unique (hF_lim.congr' hg_eq)
      (hg_cont.tendsto.mono_left nhdsWithin_le_nhds)

private lemma intervalIntegral_cos_mul_negpi_pi (m : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) = if m = 0 then 2 * Real.pi else 0 := by
  cases m with
  | zero => simp [two_mul]
  | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun t : ℝ ↦ Real.sin (((k : ℝ) + 1) * t) / ((k : ℝ) + 1))
            (Real.cos (((k : ℝ) + 1) * θ)) θ := fun θ _ ↦ by
        have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (((k : ℝ) + 1) * t))
            (Real.cos (((k : ℝ) + 1) * θ) * ((k : ℝ) + 1)) θ :=
          (Real.hasDerivAt_sin (((k : ℝ) + 1) * θ)).comp θ
            (by simpa using (hasDerivAt_id θ).const_mul ((k : ℝ) + 1))
        simpa [mul_div_cancel_right₀ _ (by positivity : (k : ℝ) + 1 ≠ 0)] using
          hsin.div_const ((k : ℝ) + 1)
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (((k : ℝ) + 1) * θ)).intervalIntegrable
          (-Real.pi) Real.pi)
      have hs1 : Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := by
        simpa [mul_comm, Nat.cast_add_one] using Real.sin_nat_mul_pi (k + 1)
      have hs2 : Real.sin (((k : ℝ) + 1) * (-Real.pi)) = 0 := by
        rw [mul_neg, Real.sin_neg, hs1, neg_zero]
      rw [hs1, hs2] at hint_eq; push_cast; simpa using hint_eq

private lemma intervalIntegrable_mfsDenom_one (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≠ 1) :
    IntervalIntegrable (fun θ ↦ ((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) /
      mfsDenom x 1 θ) volume (-Real.pi) Real.pi :=
  (Continuous.div (by fun_prop) (by unfold mfsDenom; fun_prop) fun θ ↦ by
    rw [mfsDenom_one_eq]; exact (mfsDenom_one_pos hx0 hx1 θ).ne').intervalIntegrable _ _

/-- Reflection identity on the unit circle (`y = 1`):
`mfsIntegral m x 1 + mfsIntegral m x⁻¹ 1 = 2 * π` if `m = 0` and `0` if `m ≥ 1`,
for `0 < x` with `x ≠ 1`. -/
theorem mfsIntegral_one_add_inv {m : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    mfsIntegral m x 1 + mfsIntegral m x⁻¹ 1 = if m = 0 then 2 * Real.pi else 0 := by
  have hxinv0 : 0 < x⁻¹ := inv_pos.mpr hx0
  have hxinv1 : x⁻¹ ≠ 1 := fun h ↦ hx1 (inv_eq_one.mp h)
  rw [mfsIntegral_def, mfsIntegral_def]
  change (∫ θ in (-Real.pi)..Real.pi,
      ((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) / mfsDenom x 1 θ) +
    (∫ θ in (-Real.pi)..Real.pi,
      ((1 - x⁻¹ * Real.cos θ) * Real.cos ((m : ℝ) * θ)) / mfsDenom x⁻¹ 1 θ) = _
  rw [← intervalIntegral.integral_add (intervalIntegrable_mfsDenom_one m hx0.le hx1)
      (intervalIntegrable_mfsDenom_one m hxinv0.le hxinv1),
    ← intervalIntegral_cos_mul_negpi_pi m]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [mfsDenom_one_eq, mfsDenom_one_eq]
  have hd1 : x ^ 2 - 2 * x * Real.cos θ + 1 ≠ 0 := (mfsDenom_one_pos hx0.le hx1 θ).ne'
  have hd2 : x⁻¹ ^ 2 - 2 * x⁻¹ * Real.cos θ + 1 ≠ 0 := (mfsDenom_one_pos hxinv0.le hxinv1 θ).ne'
  have h1 : (1 - x * Real.cos θ) / (x ^ 2 - 2 * x * Real.cos θ + 1) +
      (1 - x⁻¹ * Real.cos θ) / (x⁻¹ ^ 2 - 2 * x⁻¹ * Real.cos θ + 1) = 1 := by
    rw [div_add_div _ _ hd1 hd2, div_eq_one_iff_eq (mul_ne_zero hd1 hd2)]
    field_simp [hx0.ne']; ring
  rw [show ((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) / (x ^ 2 - 2 * x * Real.cos θ + 1) +
      ((1 - x⁻¹ * Real.cos θ) * Real.cos ((m : ℝ) * θ)) / (x⁻¹ ^ 2 - 2 * x⁻¹ * Real.cos θ + 1) =
    ((1 - x * Real.cos θ) / (x ^ 2 - 2 * x * Real.cos θ + 1) +
      (1 - x⁻¹ * Real.cos θ) / (x⁻¹ ^ 2 - 2 * x⁻¹ * Real.cos θ + 1)) *
      Real.cos ((m : ℝ) * θ) by ring, h1, one_mul]

private lemma mfsIntegral_one_eq_poisson (m : ℕ) (x : ℝ) :
    mfsIntegral m x 1 =
      ∫ θ in (-Real.pi)..Real.pi,
        ((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) / (x ^ 2 - 2 * x * Real.cos θ + 1) := by
  rw [mfsIntegral_def]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_; ring

/-- Evaluation of the Poisson-kernel integral `\eqref{ievaluated-circle-m-equals-zero}` on
`[-π, π]` for `1 < x`. -/
theorem poissonKernelIntegral_zero_of_one_lt {x : ℝ} (hx : 1 < x) :
    ∫ θ in (-Real.pi)..Real.pi, (1 - x * Real.cos θ) / (x ^ 2 - 2 * x * Real.cos θ + 1) = 0 := by
  have h := mfsIntegral_eq (m := 0) (x := x) (y := 1) zero_lt_one le_rfl hx
  rw [mfsIntegral_one_eq_poisson] at h; simpa using h

/-- Evaluation of the Poisson-kernel integral `\eqref{ievaluated-circle-m-equals-zero}` on
`[-π, π]` for `0 ≤ x < 1`. -/
theorem poissonKernelIntegral_zero_of_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∫ θ in (-Real.pi)..Real.pi,
      (1 - x * Real.cos θ) / (x ^ 2 - 2 * x * Real.cos θ + 1) = 2 * Real.pi := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [two_mul]
  · have hadd := mfsIntegral_one_add_inv (m := 0) hx_pos hx1.ne
    have hinv_gt : 1 < x⁻¹ := one_lt_inv₀ hx_pos |>.mpr hx1
    have hinv_val : mfsIntegral 0 x⁻¹ 1 = 0 := by
      simpa using mfsIntegral_eq (m := 0) (x := x⁻¹) (y := 1) zero_lt_one le_rfl hinv_gt
    rw [hinv_val, add_zero, mfsIntegral_one_eq_poisson] at hadd; simpa using hadd

/-- Evaluation of the Poisson-kernel cosine integral `\eqref{ievaluated-circle-m-notequal-zero}`
on `[-π, π]` for `1 ≤ m` and `1 < x`. -/
theorem poissonKernelIntegral_pos_of_one_lt {m : ℕ} {x : ℝ} (hm : 1 ≤ m) (hx : 1 < x) :
    ∫ θ in (-Real.pi)..Real.pi,
      ((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) /
        (x ^ 2 - 2 * x * Real.cos θ + 1) = -Real.pi / x ^ m := by
  have hm0 : m ≠ 0 := by omega
  have h := mfsIntegral_eq (m := m) (x := x) (y := 1) zero_lt_one le_rfl hx
  have hsqrt : Real.sqrt (x ^ 2 + (1 : ℝ) ^ 2 - 1) = x := by
    rw [one_pow, add_sub_cancel_right, Real.sqrt_sq (by linarith)]
  rw [mfsIntegral_one_eq_poisson, hsqrt, sub_self, zero_pow hm0, zero_sub, one_mul,
    show (1 : ℝ) + 1 = 2 by norm_num, show x + x = 2 * x by ring, mul_pow] at h
  rw [h]; field_simp [pow_ne_zero m (two_ne_zero' ℝ), pow_ne_zero m (by linarith : x ≠ 0)]

/-- Evaluation of the Poisson-kernel cosine integral `\eqref{ievaluated-circle-m-notequal-zero}`
on `[-π, π]` for `1 ≤ m` and `0 ≤ x < 1`. -/
theorem poissonKernelIntegral_pos_of_lt_one {m : ℕ} {x : ℝ}
    (hm : 1 ≤ m) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∫ θ in (-Real.pi)..Real.pi,
      ((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) /
        (x ^ 2 - 2 * x * Real.cos θ + 1) = Real.pi * x ^ m := by
  have hm0 : m ≠ 0 := by omega
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [hm0, intervalIntegral_cos_mul_negpi_pi m]
  · have hadd := mfsIntegral_one_add_inv (m := m) hx_pos hx1.ne
    simp only [hm0, ↓reduceIte] at hadd
    have hinv_val : mfsIntegral m x⁻¹ 1 = -Real.pi * x ^ m := by
      rw [mfsIntegral_one_eq_poisson,
        poissonKernelIntegral_pos_of_one_lt hm ((one_lt_inv₀ hx_pos).mpr hx1),
        inv_pow, div_inv_eq_mul]
    rw [mfsIntegral_one_eq_poisson, hinv_val] at hadd; linarith

/-- Evaluation of the Poisson-kernel integral `\eqref{ievaluated-circle-m-equals-zero}` on
`[0, 2π]` for `1 < x`. -/
theorem poissonKernelIntegral_zero_zero_two_pi_of_one_lt {x : ℝ} (hx : 1 < x) :
    ∫ θ in 0..2 * Real.pi, (1 - x * Real.cos θ) / (x ^ 2 - 2 * x * Real.cos θ + 1) = 0 := by
  rw [← intervalIntegral_negpi_pi_eq_zero_two_pi
    (f := fun θ ↦ (1 - x * Real.cos θ) / (x ^ 2 - 2 * x * Real.cos θ + 1))
    fun θ ↦ by simp [Real.cos_add_two_pi]]
  exact poissonKernelIntegral_zero_of_one_lt hx

/-- Evaluation of the Poisson-kernel integral `\eqref{ievaluated-circle-m-equals-zero}` on
`[0, 2π]` for `0 ≤ x < 1`. -/
theorem poissonKernelIntegral_zero_zero_two_pi_of_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∫ θ in 0..2 * Real.pi,
      (1 - x * Real.cos θ) / (x ^ 2 - 2 * x * Real.cos θ + 1) = 2 * Real.pi := by
  rw [← intervalIntegral_negpi_pi_eq_zero_two_pi
    (f := fun θ ↦ (1 - x * Real.cos θ) / (x ^ 2 - 2 * x * Real.cos θ + 1))
    fun θ ↦ by simp [Real.cos_add_two_pi]]
  exact poissonKernelIntegral_zero_of_lt_one hx0 hx1

/-- Evaluation of the Poisson-kernel cosine integral `\eqref{ievaluated-circle-m-notequal-zero}`
on `[0, 2π]` for `1 ≤ m` and `1 < x`. -/
theorem poissonKernelIntegral_pos_zero_two_pi_of_one_lt {m : ℕ} {x : ℝ}
    (hm : 1 ≤ m) (hx : 1 < x) :
    ∫ θ in 0..2 * Real.pi,
      ((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) /
        (x ^ 2 - 2 * x * Real.cos θ + 1) = -Real.pi / x ^ m := by
  rw [← intervalIntegral_negpi_pi_eq_zero_two_pi
    (f := fun θ ↦ ((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) /
      (x ^ 2 - 2 * x * Real.cos θ + 1))
    fun θ ↦ by simp [Real.cos_add_two_pi, cos_nat_mul_add_two_pi]]
  exact poissonKernelIntegral_pos_of_one_lt hm hx

/-- Evaluation of the Poisson-kernel cosine integral `\eqref{ievaluated-circle-m-notequal-zero}`
on `[0, 2π]` for `1 ≤ m` and `0 ≤ x < 1`. -/
theorem poissonKernelIntegral_pos_zero_two_pi_of_lt_one {m : ℕ} {x : ℝ}
    (hm : 1 ≤ m) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∫ θ in 0..2 * Real.pi,
      ((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) /
        (x ^ 2 - 2 * x * Real.cos θ + 1) = Real.pi * x ^ m := by
  rw [← intervalIntegral_negpi_pi_eq_zero_two_pi
    (f := fun θ ↦ ((1 - x * Real.cos θ) * Real.cos ((m : ℝ) * θ)) /
      (x ^ 2 - 2 * x * Real.cos θ + 1))
    fun θ ↦ by simp [Real.cos_add_two_pi, cos_nat_mul_add_two_pi]]
  exact poissonKernelIntegral_pos_of_lt_one hm hx0 hx1

private lemma normSq_one_sub_mul_exp (w η : ℝ) :
    Complex.normSq (1 - (w : ℂ) * exp ((η : ℂ) * I)) = 1 - 2 * w * Real.cos η + w ^ 2 := by
  simp only [Complex.normSq_apply, sub_re, one_re, mul_re, ofReal_re, ofReal_im, sub_im, one_im,
    mul_im, exp_ofReal_mul_I, add_re, add_im, mul_zero, sub_zero, zero_add, I_re, I_im, mul_one,
    zero_sub]
  have hcs := Real.sin_sq_add_cos_sq η; nlinarith

/-- Fourier cosine expansion of `-log √(1 - 2 * w * cos η + w ^ 2)` (`\eqref{identity}`,
Appendix C) for `|w| < 1` and arbitrary `η : ℝ`. -/
theorem hasSum_log_one_sub_mul_cos {w η : ℝ} (hw : |w| < 1) :
    HasSum (fun m : ℕ ↦ w ^ (m + 1) / ((m : ℝ) + 1) * Real.cos (((m : ℝ) + 1) * η))
      (-Real.log (Real.sqrt (1 - 2 * w * Real.cos η + w ^ 2))) := by
  let z : ℂ := (w : ℂ) * exp ((η : ℂ) * I)
  have hz : ‖z‖ < 1 := by
    simpa [z, Complex.norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I] using hw
  have hsum := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log' hz)
  have hnorm : ‖1 - z‖ = Real.sqrt (1 - 2 * w * Real.cos η + w ^ 2) := by
    rw [Complex.norm_def, normSq_one_sub_mul_exp]
  rw [show Complex.reCLM (-Complex.log (1 - z)) =
      -Real.log (Real.sqrt (1 - 2 * w * Real.cos η + w ^ 2)) by simp [Complex.log_re, hnorm]]
    at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hpow : z ^ (m + 1) = (w ^ (m + 1) : ℝ) * exp (((((m : ℝ) + 1) * η : ℝ) : ℂ) * I) := by
    simp only [z, mul_pow, ← Complex.ofReal_pow, ← exp_nat_mul]; congr 2; push_cast; ring
  have hre : (z ^ (m + 1) / (((m : ℝ) + 1 : ℝ) : ℂ)).re = (z ^ (m + 1)).re / ((m : ℝ) + 1) :=
    Complex.div_ofReal_re _ _
  simp only [Complex.reCLM_apply]
  rw [show (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, hre, hpow, exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]; ring

private lemma radial_dist_pos {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (θ : ℝ) :
    0 < ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ := by
  have hρ₂ : 0 < ρ₂ := lt_of_le_of_lt hρ₁ hρ₁₂
  have hcos : 2 * ρ₁ * ρ₂ * Real.cos θ ≤ 2 * ρ₁ * ρ₂ * 1 :=
    mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (by positivity)
  nlinarith [sq_pos_of_pos (sub_pos.mpr hρ₁₂)]

private lemma radial_sqrt_ratio {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (θ : ℝ) :
    Real.sqrt (1 - 2 * (ρ₁ / ρ₂) * Real.cos θ + (ρ₁ / ρ₂) ^ 2) =
      Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ) / ρ₂ := by
  have hρ₂ : 0 < ρ₂ := lt_of_le_of_lt hρ₁ hρ₁₂
  have hsq : (Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ) / ρ₂) ^ 2 =
      1 - 2 * (ρ₁ / ρ₂) * Real.cos θ + (ρ₁ / ρ₂) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (radial_dist_pos hρ₁ hρ₁₂ θ).le]; field_simp [hρ₂.ne']; ring
  rw [← hsq, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hρ₂.le)]

/-- Real Fourier cosine expansion of the radial logarithmic kernel (`\eqref{identity3}`,
Section 2) for `0 ≤ ρ₁ < ρ₂` and `0 < ρ₃`. -/
theorem hasSum_radialLog {ρ₁ ρ₂ ρ₃ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₃ : 0 < ρ₃)
    (θ : ℝ) :
    HasSum
      (fun m : ℕ ↦ (ρ₁ / ρ₂) ^ (m + 1) / ((m : ℝ) + 1) * Real.cos (((m : ℝ) + 1) * θ))
      (Real.log (ρ₂ / ρ₃) -
        Real.log (Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ) / ρ₃)) := by
  have hρ₂ : 0 < ρ₂ := lt_of_le_of_lt hρ₁ hρ₁₂
  have h := hasSum_log_one_sub_mul_cos (w := ρ₁ / ρ₂) (η := θ)
    (by rw [abs_of_nonneg (div_nonneg hρ₁ hρ₂.le), div_lt_one hρ₂]; exact hρ₁₂)
  rw [radial_sqrt_ratio hρ₁ hρ₁₂ θ] at h
  have hdist_pos : 0 < Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ) :=
    Real.sqrt_pos.mpr (radial_dist_pos hρ₁ hρ₁₂ θ)
  have hlog : -Real.log (Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ) / ρ₂) =
      Real.log (ρ₂ / ρ₃) -
        Real.log (Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ) / ρ₃) := by
    rw [Real.log_div hdist_pos.ne' hρ₂.ne', Real.log_div hρ₂.ne' hρ₃.ne',
      Real.log_div hdist_pos.ne' hρ₃.ne']; ring
  rwa [hlog] at h

private def equivSumNatNat : ℕ ⊕ ℕ ≃ {n : ℤ // n ≠ 0} where
  toFun := Sum.elim (fun m ↦ ⟨(m : ℤ) + 1, by omega⟩) (fun m ↦ ⟨-((m : ℤ) + 1), by omega⟩)
  invFun n := if 0 < n.1 then Sum.inl (n.1.natAbs - 1) else Sum.inr (n.1.natAbs - 1)
  left_inv x := by
    cases x with
    | inl m => dsimp; split_ifs <;> [congr 1; omega]
    | inr m => dsimp; split_ifs <;> [omega; congr 1]
  right_inv n := by
    ext; rcases n with ⟨n, hn⟩; dsimp
    split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega

private lemma hasSum_bilateral_of_nat (f : {n : ℤ // n ≠ 0} → ℂ) {L : ℂ}
    (hf_pos : HasSum (fun m : ℕ ↦ f ⟨(m : ℤ) + 1, by omega⟩) L)
    (hf_neg : ∀ m : ℕ, f ⟨-((m : ℤ) + 1), by omega⟩ = star (f ⟨(m : ℤ) + 1, by omega⟩)) :
    HasSum f ((2 * L.re : ℝ) : ℂ) := by
  have hf_neg_sum : HasSum (fun m : ℕ ↦ f ⟨-((m : ℤ) + 1), by omega⟩) (star L) := by
    have hstar : HasSum (fun m : ℕ ↦ star (f ⟨(m : ℤ) + 1, by omega⟩)) (star L) := by
      simpa [HasSum, Function.comp_def, star_sum] using (continuous_star.tendsto L).comp hf_pos
    exact hstar.congr_fun fun m ↦ hf_neg m
  have hsum : HasSum f (L + star L) :=
    equivSumNatNat.hasSum_iff.mp (HasSum.sum (f := f ∘ equivSumNatNat) hf_pos hf_neg_sum)
  have hre : L + star L = ((2 * L.re : ℝ) : ℂ) := by simpa [two_mul] using Complex.add_conj L
  rwa [hre] at hsum

private lemma exp_neg_nat_add_one_eq_star (m : ℕ) (θ : ℝ) :
    exp (-(((m : ℂ) + 1) * (θ : ℂ) * I)) =
      (starRingEnd ℂ) (exp (((m : ℂ) + 1) * (θ : ℂ) * I)) := by rw [← exp_conj]; simp

/-- Bilateral complex Fourier expansion of the radial logarithmic kernel (`\eqref{identity3}`,
Section 2) for `0 ≤ ρ₁ < ρ₂` and `0 < ρ₃`. -/
theorem hasSum_radialLog_complex {ρ₁ ρ₂ ρ₃ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (hρ₃ : 0 < ρ₃) (θ : ℝ) :
    HasSum
      (fun n : {n : ℤ // n ≠ 0} ↦
        (1 / 2 : ℂ) * ((1 / (n.1.natAbs : ℂ)) * (((ρ₁ / ρ₂ : ℝ) : ℂ) ^ n.1.natAbs)) *
          exp ((n.1 : ℂ) * θ * I))
      ((Real.log (ρ₂ / ρ₃) -
          Real.log (Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ) / ρ₃) : ℝ) : ℂ) := by
  have hρ₂ : 0 < ρ₂ := lt_of_le_of_lt hρ₁ hρ₁₂
  set z : ℂ := ((ρ₁ / ρ₂ : ℝ) : ℂ) * exp ((θ : ℂ) * I)
  have hz : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one,
      abs_of_nonneg (div_nonneg hρ₁ hρ₂.le), div_lt_one hρ₂]; exact hρ₁₂
  let f : {n : ℤ // n ≠ 0} → ℂ := fun n ↦
    (1 / 2 : ℂ) * ((1 / (n.1.natAbs : ℂ)) * (((ρ₁ / ρ₂ : ℝ) : ℂ) ^ n.1.natAbs)) *
      exp ((n.1 : ℂ) * θ * I)
  have hpos : HasSum (fun m : ℕ ↦ f ⟨(m : ℤ) + 1, by omega⟩)
      ((1 / 2 : ℂ) * (-Complex.log (1 - z))) := by
    refine ((Complex.hasSum_taylorSeries_neg_log' hz).mul_left (1 / 2 : ℂ)).congr_fun fun m ↦ ?_
    have hnat : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    have hexp : z ^ (m + 1) = ((ρ₁ / ρ₂ : ℝ) : ℂ) ^ (m + 1) * exp (((m : ℤ) + 1 : ℂ) * θ * I) := by
      simp only [z, mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring
    dsimp only [f]; rw [hnat, hexp]; push_cast; ring
  have hbi := hasSum_bilateral_of_nat f hpos fun m ↦ by
    dsimp only [f]
    rw [show (-((m : ℤ) + 1)).natAbs = m + 1 by omega,
      show ((m : ℤ) + 1).natAbs = m + 1 by omega]
    simp only [star_mul, star_div₀, star_one, Complex.star_def, conj_ofReal, map_natCast,
      map_pow, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_mul]
    rw [map_ofNat, exp_neg_nat_add_one_eq_star m θ]; ring
  have hnorm : ‖1 - z‖ = Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ) / ρ₂ := by
    rw [Complex.norm_def, normSq_one_sub_mul_exp, radial_sqrt_ratio hρ₁ hρ₁₂ θ]
  have hdist_pos := Real.sqrt_pos.mpr (radial_dist_pos hρ₁ hρ₁₂ θ)
  have hlim_re : 2 * ((1 / 2 : ℂ) * (-Complex.log (1 - z))).re = Real.log (ρ₂ / ρ₃) -
      Real.log (Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ) / ρ₃) := by
    have hre : ((1 / 2 : ℂ) * (-Complex.log (1 - z))).re = (1 / 2 : ℝ) * (-Real.log ‖1 - z‖) := by
      simp [Complex.log_re]
    rw [hre, hnorm, Real.log_div hdist_pos.ne' hρ₂.ne', Real.log_div hρ₂.ne' hρ₃.ne',
      Real.log_div hdist_pos.ne' hρ₃.ne']; ring
  rw [hlim_re] at hbi; exact hbi

private lemma hasSum_bilateral_geom (a : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasSum (fun n : {n : ℤ // n ≠ 0} ↦
        (a : ℂ) * ((r : ℂ) ^ (n.1.natAbs - 1)) * exp ((n.1 : ℂ) * θ * I))
      ((2 * a * (Real.cos θ - r) / (1 - 2 * r * Real.cos θ + r ^ 2) : ℝ) : ℂ) := by
  set z : ℂ := (r : ℂ) * exp ((θ : ℂ) * I)
  have hz : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one,
      abs_of_nonneg hr0]; exact hr1
  let f : {n : ℤ // n ≠ 0} → ℂ := fun n ↦
    (a : ℂ) * ((r : ℂ) ^ (n.1.natAbs - 1)) * exp ((n.1 : ℂ) * θ * I)
  have hpos : HasSum (fun m : ℕ ↦ f ⟨(m : ℤ) + 1, by omega⟩)
      ((a : ℂ) * exp ((θ : ℂ) * I) * (1 - z)⁻¹) := by
    refine ((hasSum_geometric_of_norm_lt_one hz).mul_left
      ((a : ℂ) * exp ((θ : ℂ) * I))).congr_fun fun m ↦ ?_
    have hexp : exp ((θ : ℂ) * I) * z ^ m = (r : ℂ) ^ m * exp (((m : ℂ) + 1) * θ * I) := by
      simp only [z, mul_pow, ← exp_nat_mul]
      calc exp ((θ : ℂ) * I) * ((r : ℂ) ^ m * exp ((m : ℂ) * ((θ : ℂ) * I)))
          = (r : ℂ) ^ m * (exp ((m : ℂ) * ((θ : ℂ) * I)) * exp ((θ : ℂ) * I)) := by ring
        _ = (r : ℂ) ^ m * exp (((m : ℂ) + 1) * θ * I) := by
              rw [← Complex.exp_add]; congr 2; ring
    dsimp only [f]; push_cast
    rw [show ((m : ℤ) + 1).natAbs - 1 = m by omega,
      mul_assoc (a : ℂ) (exp ((θ : ℂ) * I)) (z ^ m), hexp, ← mul_assoc]
  have hbi := hasSum_bilateral_of_nat f hpos fun m ↦ by
    dsimp only [f]
    rw [show (-((m : ℤ) + 1)).natAbs - 1 = m by omega,
      show ((m : ℤ) + 1).natAbs - 1 = m by omega]
    simp only [star_mul, Complex.star_def, conj_ofReal, map_pow, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one, neg_mul]
    rw [exp_neg_nat_add_one_eq_star m θ]; ring
  have hlim_re : 2 * ((a : ℂ) * exp ((θ : ℂ) * I) * (1 - z)⁻¹).re =
      2 * a * (Real.cos θ - r) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
    have hconj : (starRingEnd ℂ) (exp ((θ : ℂ) * I)) = Real.cos θ - Real.sin θ * I := by
      rw [← exp_conj]; simp only [map_mul, conj_ofReal, conj_I, mul_neg]
      rw [show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I,
        Real.cos_neg, Real.sin_neg]; push_cast; ring
    have hnum_re : (exp ((θ : ℂ) * I) * (starRingEnd ℂ) (1 - z)).re = Real.cos θ - r := by
      rw [show z = (r : ℂ) * exp ((θ : ℂ) * I) from rfl, map_sub, map_one, map_mul, conj_ofReal,
        hconj, exp_ofReal_mul_I]
      simp only [sub_re, mul_re, mul_one, one_re, one_im, ofReal_re, ofReal_im, add_re, add_im,
        mul_zero, sub_zero, zero_add, I_re, I_im, zero_sub, sub_im, mul_im]
      have hcs := Real.sin_sq_add_cos_sq θ; nlinarith
    have hre_div : (exp ((θ : ℂ) * I) * (1 - z)⁻¹).re =
        (Real.cos θ - r) / Complex.normSq (1 - z) := by
      rw [show (1 - z)⁻¹ = (starRingEnd ℂ) (1 - z) / ((Complex.normSq (1 - z) : ℝ) : ℂ) from by
        rw [Complex.inv_def, div_eq_mul_inv, Complex.ofReal_inv], ← mul_div_assoc,
        Complex.div_ofReal_re, hnum_re]
    rw [mul_assoc, Complex.re_ofReal_mul, hre_div, normSq_one_sub_mul_exp]; ring
  rw [hlim_re] at hbi; exact hbi

/-- Pole-free factorized bilateral Fourier expansion of `\eqref{identity1}` on `0 ≤ ρ₁ < ρ₂`,
cancelling one factor of `ρ₁ / ρ₂` so the endpoint `ρ₁ = 0` holds without division by zero. -/
theorem hasSum_poissonRatio_lt_of_nonneg {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (θ : ℝ) :
    HasSum
      (fun n : {n : ℤ // n ≠ 0} ↦
        (-(1 / (2 * ρ₂) : ℝ) : ℂ) * (((ρ₁ / ρ₂ : ℝ) : ℂ) ^ (n.1.natAbs - 1)) *
          exp ((n.1 : ℂ) * θ * I))
      (((ρ₁ - ρ₂ * Real.cos θ) /
          (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ) : ℝ) : ℂ) := by
  have hρ₂ : 0 < ρ₂ := lt_of_le_of_lt hρ₁ hρ₁₂
  have h := hasSum_bilateral_geom (-(1 / (2 * ρ₂)))
    (div_nonneg hρ₁ hρ₂.le) ((div_lt_one hρ₂).mpr hρ₁₂) θ
  have hden_pos : 0 < ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ := radial_dist_pos hρ₁ hρ₁₂ θ
  have hval : 2 * -(1 / (2 * ρ₂)) * (Real.cos θ - ρ₁ / ρ₂) /
        (1 - 2 * (ρ₁ / ρ₂) * Real.cos θ + (ρ₁ / ρ₂) ^ 2) =
      (ρ₁ - ρ₂ * Real.cos θ) / (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ) := by
    field_simp [hρ₂.ne', hden_pos.ne']; ring
  rw [hval] at h; simpa only [Complex.ofReal_neg] using h

private lemma ofReal_pow_natAbs (r : ℝ) {n : ℤ} (hn : n ≠ 0) :
    ((r : ℝ) : ℂ) ^ n.natAbs = (r : ℂ) * ((r : ℝ) : ℂ) ^ (n.natAbs - 1) := by
  have hna : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
  nth_rw 1 [← Nat.sub_add_cancel hna]; rw [pow_succ']

/-- Uncancelled bilateral Fourier expansion of `\eqref{identity1}` on `0 < ρ₁ < ρ₂`. -/
theorem hasSum_poissonRatio_lt {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (θ : ℝ) :
    HasSum
      (fun n : {n : ℤ // n ≠ 0} ↦
        (-(1 / (2 * ρ₁) : ℝ) : ℂ) * (((ρ₁ / ρ₂ : ℝ) : ℂ) ^ n.1.natAbs) *
          exp ((n.1 : ℂ) * θ * I))
      (((ρ₁ - ρ₂ * Real.cos θ) /
          (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ) : ℝ) : ℂ) := by
  have hρ₂ : 0 < ρ₂ := lt_trans hρ₁ hρ₁₂
  refine (hasSum_poissonRatio_lt_of_nonneg hρ₁.le hρ₁₂ θ).congr_fun fun n ↦ ?_
  have hpref : (-(1 / (2 * ρ₁) : ℝ) : ℂ) * ((ρ₁ / ρ₂ : ℝ) : ℂ) = (-(1 / (2 * ρ₂) : ℝ) : ℂ) := by
    exact_mod_cast (by field_simp [hρ₁.ne', hρ₂.ne'])
  rw [ofReal_pow_natAbs (ρ₁ / ρ₂) n.2, ← mul_assoc (-(1 / (2 * ρ₁) : ℝ) : ℂ), hpref]

/-- Factorized `ρ₁`-cleared bilateral Fourier expansion of `\eqref{identity1}` on
`0 ≤ ρ₁ < ρ₂`. -/
theorem hasSum_mul_poissonRatio_lt {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (θ : ℝ) :
    HasSum
      (fun n : {n : ℤ // n ≠ 0} ↦
        (-(1 / 2 : ℝ) : ℂ) * (((ρ₁ / ρ₂ : ℝ) : ℂ) ^ n.1.natAbs) *
          exp ((n.1 : ℂ) * θ * I))
      ((ρ₁ * ((ρ₁ - ρ₂ * Real.cos θ) /
          (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ)) : ℝ) : ℂ) := by
  have hρ₂ : 0 < ρ₂ := lt_of_le_of_lt hρ₁ hρ₁₂
  have h := (hasSum_poissonRatio_lt_of_nonneg hρ₁ hρ₁₂ θ).mul_left (ρ₁ : ℂ)
  rw [← Complex.ofReal_mul] at h
  refine h.congr_fun fun n ↦ ?_
  have hpref :
      (ρ₁ : ℂ) * ((-(1 / (2 * ρ₂)) : ℝ) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) * ((ρ₁ / ρ₂ : ℝ) : ℂ) := by
    exact_mod_cast (by field_simp [hρ₂.ne'])
  rw [ofReal_pow_natAbs (ρ₁ / ρ₂) n.2]; push_cast at hpref ⊢
  rw [show (-(1 / 2 : ℂ)) * (((ρ₁ : ℂ) / (ρ₂ : ℂ)) * ((ρ₁ : ℂ) / (ρ₂ : ℂ)) ^ (n.1.natAbs - 1)) *
      exp ((n.1 : ℂ) * θ * I) =
    (((-(1 / 2 : ℂ)) * ((ρ₁ : ℂ) / (ρ₂ : ℂ))) * ((ρ₁ : ℂ) / (ρ₂ : ℂ)) ^ (n.1.natAbs - 1)) *
      exp ((n.1 : ℂ) * θ * I) by ring, ← hpref]
  ring

/-- Bilateral Fourier expansion of `\eqref{identity2}` on `0 ≤ ρ₂ < ρ₁`. -/
theorem hasSum_poissonRatio_gt {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 ≤ ρ₂) (hρ₂₁ : ρ₂ < ρ₁) (θ : ℝ) :
    HasSum
      (fun n : {n : ℤ // n ≠ 0} ↦
        ((1 / (2 * ρ₁) : ℝ) : ℂ) * (((ρ₂ / ρ₁ : ℝ) : ℂ) ^ n.1.natAbs) *
          exp ((n.1 : ℂ) * θ * I))
      (((ρ₁ - ρ₂ * Real.cos θ) /
          (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ) - 1 / ρ₁ : ℝ) : ℂ) := by
  have hρ₁ : 0 < ρ₁ := lt_of_le_of_lt hρ₂ hρ₂₁
  have hr1 : ρ₂ / ρ₁ < 1 := (div_lt_one hρ₁).mpr hρ₂₁
  have h := hasSum_bilateral_geom ((1 / (2 * ρ₁)) * (ρ₂ / ρ₁)) (div_nonneg hρ₂ hρ₁.le) hr1 θ
  have hden_pos : 0 < ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ := by
    simpa only [add_comm (ρ₂ ^ 2), mul_comm ρ₂ ρ₁, mul_assoc] using radial_dist_pos hρ₂ hρ₂₁ θ
  have hden1 : 0 < 1 - 2 * (ρ₂ / ρ₁) * Real.cos θ + (ρ₂ / ρ₁) ^ 2 := by
    have hcos : 2 * (ρ₂ / ρ₁) * Real.cos θ ≤ 2 * (ρ₂ / ρ₁) * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (by positivity)
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
  have hval : 2 * ((1 / (2 * ρ₁)) * (ρ₂ / ρ₁)) * (Real.cos θ - ρ₂ / ρ₁) /
        (1 - 2 * (ρ₂ / ρ₁) * Real.cos θ + (ρ₂ / ρ₁) ^ 2) =
      (ρ₁ - ρ₂ * Real.cos θ) / (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos θ) - 1 / ρ₁ := by
    rw [div_sub_div _ _ hden_pos.ne' hρ₁.ne',
      div_eq_div_iff hden1.ne' (mul_ne_zero hden_pos.ne' hρ₁.ne')]
    field_simp [hρ₁.ne']; ring
  rw [hval] at h
  refine h.congr_fun fun n ↦ ?_
  rw [ofReal_pow_natAbs (ρ₂ / ρ₁) n.2]; push_cast; ring

end Papers.arxiv_2404_07914
