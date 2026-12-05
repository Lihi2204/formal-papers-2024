module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "Some remarks on regularized Shannon sampling formulas", arXiv:2407.16401,
   https://arxiv.org/abs/2407.16401, DOI: https://doi.org/10.1007/s10543-025-01081-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16401.ApproxError

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Regularization with the Gaussian and Modified Gaussian Windows

Formalizes Section 3 (`Theorem:approxerrorGauss`, `Remark:opt_Gauss`, `Conjecture:conj:opt_Gauss`,
`Example:ex:opt_params_Gauss`, and `Remark` `eq:modGaussfunction`) of Kircheis, Potts, and Tasche
(*Some remarks on regularized Shannon sampling formulas*, `arXiv:2407.16401`).

## Main declarations

* Gaussian transform & error bounds: `integrable_gaussWindow_complex`,
  `bochnerFourier_gaussWindow`, `integrable_bochnerFourier_gaussWindow`,
  `bochnerFourier_gaussWindow_nonneg`, `integral_exp_neg_sq_Ioi_le`,
  `abs_one_sub_c0_gaussWindow_le`, `errorConstE1_gaussWindow_le`, `errorConstE2_gaussWindow_le`,
  `approxerrorGauss`, `approxerrorGauss_sqrt`.
* Optimality & test function: `IsWeaklyOptimalGaussVariance`, `isWeaklyOptimalGaussVariance_opt`,
  `OptGaussVarianceConjecture`, `approxerrorGauss_decay_rate`, `gauss_testFunction_error_le`,
  `gauss_testFunction_Icc_error_le`.
* Modified Gaussian: `integrable_modGaussWindow_complex`, `bochnerFourier_modGaussWindow`,
  `integrable_bochnerFourier_modGaussWindow`, `bochnerFourier_modGaussWindow_nonneg`,
  `errorConstE1_modGaussWindow_le`, `modGauss_error_le`, `gauss_strictly_better_than_modGauss`.

## Source correspondence

* `arxiv.tex`, Section 3 (lines 420–599):
  `Theorem:approxerrorGauss`, `eq:GaussE1`, `eq:GaussE2`, `eq:optvariance`, `eq:err_Gauss`,
  `Remark:opt_Gauss`, `Conjecture:conj:opt_Gauss`, `Example:ex:opt_params_Gauss`,
  `eq:testfunction`, `eq:modGaussfunction`.

## Formalization Notes

In `Example:ex:opt_params_Gauss` (line 558), the prose writes
$\sigma = \alpha \cdot m / (\pi - \delta)$ whereas `fig:error_Gauss` and its caption (line 579)
use $\sigma^2 \in \{m / (4(\pi - \delta)), m / (\pi - \delta), 4m / (\pi - \delta)\}$.
The Section 3 bounds (`Theorem:approxerrorGauss`, `eq:modGaussfunction`) hold literally under
`approxerror_repaired_nonneg_fourier` via `abs_one_sub_c0_gaussWindow_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_16401

open Filter MeasureTheory Set
open scoped Topology FourierTransform InnerProductSpace

/-! ### Gaussian Fourier transform and integrability -/

/-- The complexified Gaussian window `t ↦ (gaussWindow σ t : ℂ)` is integrable on `ℝ` for every
`σ > 0`. -/
theorem integrable_gaussWindow_complex {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ ↦ (gaussWindow σ t : ℂ)) volume := by
  rw [show (fun t : ℝ ↦ (gaussWindow σ t : ℂ)) =
      fun t ↦ ((Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2) : ℝ) : ℂ) by
    ext t; rw [gaussWindow_apply]; congr 2; ring]
  exact Complex.ofRealCLM.integrable_comp (integrable_exp_neg_mul_sq (by positivity))

/-- Exact Bochner–Fourier transform of `gaussWindow σ` (`σ > 0`):
`σ * exp (-τ^2 * σ^2 / 2)`. -/
theorem bochnerFourier_gaussWindow {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    bochnerFourier (fun t : ℝ ↦ (gaussWindow σ t : ℂ)) τ =
      ((σ * Real.exp (-(τ ^ 2) * σ ^ 2 / 2) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-(⟪t, τ⟫_ℝ : ℂ) * Complex.I) • (gaussWindow σ t : ℂ)
  have hcomp := Measure.integral_comp_mul_left g σ
  rw [abs_of_pos (inv_pos.mpr hσ)] at hcomp
  have hint : ∫ t : ℝ, g t = σ • ∫ u : ℝ, g (σ * u) := by
    rw [hcomp, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  have harg : (fun u : ℝ ↦ g (σ * u)) = fun u : ℝ ↦
      Complex.exp (-(⟪u, σ * τ⟫_ℝ : ℂ) * Complex.I) • (Real.exp (-(u ^ 2) / 2) • (1 : ℂ)) := by
    ext u; dsimp only [g]
    rw [gaussWindow_apply, smul_eq_mul, smul_eq_mul, Complex.real_smul, mul_one,
      show (⟪σ * u, τ⟫_ℝ : ℂ) = (⟪u, σ * τ⟫_ℝ : ℂ) by
        simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring,
      show -(σ * u) ^ 2 / (2 * σ ^ 2) = -(u ^ 2) / 2 by field_simp [hσ.ne']]
  rw [bochnerFourier_def]
  change ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) • ∫ t : ℝ, g t = _
  rw [hint, smul_comm, harg,
    ← bochnerFourier_def (fun u : ℝ ↦ Real.exp (-(u ^ 2) / 2) • (1 : ℂ)) (σ * τ),
    MeasureTheory.bochnerFourier_gaussian_real (1 : ℂ) (σ * τ), Complex.real_smul,
    Complex.real_smul, mul_one, ← Complex.ofReal_mul]
  congr 2; ring_nf

/-- Integrability of `bochnerFourier (fun t : ℝ ↦ (gaussWindow σ t : ℂ))` on `ℝ` for `σ > 0`. -/
theorem integrable_bochnerFourier_gaussWindow {σ : ℝ} (hσ : 0 < σ) :
    Integrable (bochnerFourier (fun t : ℝ ↦ (gaussWindow σ t : ℂ))) volume := by
  rw [funext (bochnerFourier_gaussWindow hσ),
    show (fun τ : ℝ ↦ ((σ * Real.exp (-(τ ^ 2) * σ ^ 2 / 2) : ℝ) : ℂ)) =
      fun τ ↦ ((σ * Real.exp (-(σ ^ 2 / 2) * τ ^ 2) : ℝ) : ℂ) by ext τ; congr 3; ring]
  exact Complex.ofRealCLM.integrable_comp
    ((integrable_exp_neg_mul_sq (by positivity)).const_mul σ)

/-- The Bochner–Fourier transform of `gaussWindow σ` (`σ > 0`) is real and nonnegative. -/
theorem bochnerFourier_gaussWindow_nonneg {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    0 ≤ (bochnerFourier (fun t : ℝ ↦ (gaussWindow σ t : ℂ)) τ).re ∧
      (bochnerFourier (fun t : ℝ ↦ (gaussWindow σ t : ℂ)) τ).im = 0 := by
  rw [bochnerFourier_gaussWindow hσ τ]
  exact ⟨mul_nonneg hσ.le (Real.exp_pos _).le, rfl⟩

/-! ### Gaussian tail estimate, `E₁`, `E₂`, and `Theorem:approxerrorGauss` -/

/-- Upper tail bound for the Gaussian integral:
`∫_{a}^{∞} exp (-s^2) ds ≤ exp (-a^2) / (2 a)` for all `a > 0`. -/
theorem integral_exp_neg_sq_Ioi_le {a : ℝ} (ha : 0 < a) :
    ∫ s in Set.Ioi a, Real.exp (-s ^ 2) ≤ Real.exp (-a ^ 2) / (2 * a) := by
  have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s ^ 2)) (Set.Ioi a) volume := by
    simpa using (integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).integrableOn
  have h2 : IntegrableOn (fun s : ℝ ↦ Real.exp (a ^ 2) * Real.exp ((-2 * a) * s))
      (Set.Ioi a) volume := (integrableOn_exp_mul_Ioi (by linarith) a).const_mul _
  calc ∫ s in Set.Ioi a, Real.exp (-s ^ 2)
      ≤ ∫ s in Set.Ioi a, Real.exp (a ^ 2) * Real.exp ((-2 * a) * s) :=
        setIntegral_mono_on h1 h2 measurableSet_Ioi fun s _ ↦ by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s - a)])
    _ = Real.exp (a ^ 2) * (-Real.exp ((-2 * a) * a) / (-2 * a)) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) a]
    _ = Real.exp (-a ^ 2) / (2 * a) := by
        rw [show (-2 * a) * a = -2 * a ^ 2 by ring, show (-2 * a) = -(2 * a) by ring,
          neg_div_neg_eq, ← mul_div_assoc, ← Real.exp_add]; congr 2; ring

private lemma one_sub_aliasingCoeff_gaussWindow_eq {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    1 - aliasingCoeff (gaussWindow σ) ω 0 =
      (((Real.sqrt Real.pi)⁻¹ *
        ((∫ s in Set.Ioi ((Real.pi - ω) * σ / Real.sqrt 2), Real.exp (-s ^ 2)) +
          (∫ s in Set.Ioi ((Real.pi + ω) * σ / Real.sqrt 2), Real.exp (-s ^ 2))) : ℝ) : ℂ) := by
  let c : ℝ := σ / Real.sqrt 2
  let a : ℝ := (ω - Real.pi) * σ / Real.sqrt 2
  let b : ℝ := (ω + Real.pi) * σ / Real.sqrt 2
  have hc_pos : 0 < c := by positivity
  have hab : a ≤ b := by dsimp [a, b]; gcongr; linarith [Real.pi_pos]
  have h_int : Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
  have hsplit1 : (∫ s in Set.Iic b, Real.exp (-s ^ 2)) +
      (∫ s in Set.Ioi b, Real.exp (-s ^ 2)) = Real.sqrt Real.pi := by
    rw [← show ∫ s : ℝ, Real.exp (-s ^ 2) = Real.sqrt Real.pi by simpa using integral_gaussian 1,
      ← Set.compl_Iic]; exact integral_add_compl measurableSet_Iic h_int
  have hsplit2 : ∫ s in Set.Iic b, Real.exp (-s ^ 2) =
      (∫ s in Set.Iic a, Real.exp (-s ^ 2)) + (∫ s in a..b, Real.exp (-s ^ 2)) := by
    rw [intervalIntegral.integral_of_le hab, ← Set.Iic_union_Ioc_eq_Iic hab]
    exact setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      h_int.integrableOn h_int.integrableOn
  have hrefl : ∫ s in Set.Iic a, Real.exp (-s ^ 2) = ∫ s in Set.Ioi (-a), Real.exp (-s ^ 2) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_Ici_eq_integral_Ioi,
      ← integral_indicator measurableSet_Ici]
    have hcomp := Measure.integral_comp_mul_left
      (Set.indicator (Set.Iic a) (fun s : ℝ ↦ Real.exp (-s ^ 2))) (-1 : ℝ)
    simp only [abs_inv, abs_neg, abs_one, inv_one, one_smul] at hcomp
    rw [← hcomp]; refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, neg_one_mul, neg_sq]
    split_ifs <;> first | rfl | linarith
  have hreal_sub : 1 - (Real.sqrt Real.pi)⁻¹ * ∫ s in a..b, Real.exp (-s ^ 2) =
      (Real.sqrt Real.pi)⁻¹ *
        ((∫ s in Set.Ioi (-a), Real.exp (-s ^ 2)) + (∫ s in Set.Ioi b, Real.exp (-s ^ 2))) := by
    rw [← show Real.sqrt Real.pi - ∫ s in a..b, Real.exp (-s ^ 2) =
        (∫ s in Set.Ioi (-a), Real.exp (-s ^ 2)) + (∫ s in Set.Ioi b, Real.exp (-s ^ 2)) by
      linarith [hsplit1, hsplit2, hrefl],
      mul_sub, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hsub_int : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
      ∫ τ in (ω - Real.pi)..(ω + Real.pi), σ * Real.exp (-(τ ^ 2) * σ ^ 2 / 2) =
      (Real.sqrt Real.pi)⁻¹ * ∫ s in a..b, Real.exp (-s ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_mul_left (a := ω - Real.pi) (b := ω + Real.pi)
      (fun s : ℝ ↦ Real.exp (-s ^ 2)) hc_pos.ne'
    rw [show (fun τ : ℝ ↦ Real.exp (-((c * τ) ^ 2))) = fun τ ↦ Real.exp (-(τ ^ 2) * σ ^ 2 / 2) by
        ext τ; congr 1; dsimp [c]; rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]; ring,
      show c * (ω - Real.pi) = a by dsimp [c, a]; ring,
      show c * (ω + Real.pi) = b by dsimp [c, b]; ring, smul_eq_mul] at hcomp
    rw [intervalIntegral.integral_const_mul, hcomp, two_pi_rpow_neg_half_eq_inv_sqrt,
      Real.sqrt_mul zero_le_two, mul_inv]
    have hcoef : (Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹ * σ * c⁻¹ = (Real.sqrt Real.pi)⁻¹ := by
      dsimp [c]
      field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', hσ.ne']
    linear_combination (∫ s in a..b, Real.exp (-s ^ 2)) * hcoef
  rw [aliasingCoeff_def]; simp only [Int.cast_zero, mul_zero, add_zero]
  rw [funext (bochnerFourier_gaussWindow hσ), intervalIntegral.integral_ofReal,
    ← Complex.ofReal_mul, hsub_int, ← Complex.ofReal_one, ← Complex.ofReal_sub, hreal_sub,
    show -a = (Real.pi - ω) * σ / Real.sqrt 2 by dsimp [a]; ring,
    show b = (Real.pi + ω) * σ / Real.sqrt 2 by dsimp [b]; ring]

private lemma gauss_tail_sum_le {σ δ x y : ℝ} (hσ : 0 < σ) (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    (hx : Real.pi - δ ≤ x) (hy : Real.pi ≤ y) :
    (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-x ^ 2 * σ ^ 2 / 2) / (x * σ) + Real.exp (-y ^ 2 * σ ^ 2 / 2) / (y * σ)) ≤
      ((2 - δ / Real.pi) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(Real.pi - δ) ^ 2 * σ ^ 2 / 2) / ((Real.pi - δ) * σ) := by
  have hpi_sub : 0 < Real.pi - δ := sub_pos.mpr hδpi
  have hexp_le : ∀ z : ℝ, Real.pi - δ ≤ z →
      Real.exp (-z ^ 2 * σ ^ 2 / 2) ≤ Real.exp (-(Real.pi - δ) ^ 2 * σ ^ 2 / 2) := fun z hz ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg σ)) zero_le_two)
  have hterm_x := div_le_div₀ (Real.exp_pos _).le (hexp_le x hx) (mul_pos hpi_sub hσ)
    (mul_le_mul_of_nonneg_right hx hσ.le)
  have hterm_y : Real.exp (-y ^ 2 * σ ^ 2 / 2) / (y * σ) ≤ ((Real.pi - δ) / Real.pi) *
      (Real.exp (-(Real.pi - δ) ^ 2 * σ ^ 2 / 2) / ((Real.pi - δ) * σ)) := by
    refine (div_le_div₀ (Real.exp_pos _).le (hexp_le y (by linarith)) (mul_pos Real.pi_pos hσ)
      (mul_le_mul_of_nonneg_right hy hσ.le)).trans_eq ?_
    field_simp [Real.pi_ne_zero, hpi_sub.ne', hσ.ne']
  have hsum : Real.exp (-x ^ 2 * σ ^ 2 / 2) / (x * σ) + Real.exp (-y ^ 2 * σ ^ 2 / 2) / (y * σ) ≤
      (2 - δ / Real.pi) * (Real.exp (-(Real.pi - δ) ^ 2 * σ ^ 2 / 2) / ((Real.pi - δ) * σ)) := by
    rw [show 2 - δ / Real.pi = 1 + (Real.pi - δ) / Real.pi by
      field_simp [Real.pi_ne_zero]; ring, add_mul, one_mul]; exact add_le_add hterm_x hterm_y
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by ring)

/-- Sharpened pointwise bound on `‖1 - aliasingCoeff (gaussWindow σ) ω 0‖` for `ω ∈ [-δ, δ]`,
retaining the improved factor `(2 - δ / π)` from `π + |ω| ≥ π`. -/
theorem abs_one_sub_c0_gaussWindow_le {σ δ ω : ℝ} (hσ : 0 < σ) (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi) (hω : ω ∈ Set.Icc (-δ) δ) :
    ‖1 - aliasingCoeff (gaussWindow σ) ω 0‖ ≤
      ((2 - δ / Real.pi) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(Real.pi - δ) ^ 2 * σ ^ 2 / 2) / ((Real.pi - δ) * σ) := by
  rw [one_sub_aliasingCoeff_gaussWindow_eq hσ ω, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (add_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)
        (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)))]
  have heq_term : ∀ {u : ℝ}, 0 < u →
      (Real.sqrt Real.pi)⁻¹ *
          (Real.exp (-(u * σ / Real.sqrt 2) ^ 2) / (2 * (u * σ / Real.sqrt 2))) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-u ^ 2 * σ ^ 2 / 2) / (u * σ)) := fun {u} hu ↦ by
    rw [show -(u * σ / Real.sqrt 2) ^ 2 = -u ^ 2 * σ ^ 2 / 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring, Real.sqrt_mul zero_le_two, mul_inv]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      hu.ne', hσ.ne']; rw [Real.sq_sqrt zero_le_two]
  have hpim : 0 < Real.pi - ω := by linarith [hω.2]
  have hpip : 0 < Real.pi + ω := by linarith [hω.1]
  refine ((mul_le_mul_of_nonneg_left
    (add_le_add (integral_exp_neg_sq_Ioi_le (by positivity))
      (integral_exp_neg_sq_Ioi_le (by positivity)))
    (inv_nonneg.mpr (Real.sqrt_nonneg Real.pi))).trans_eq
    (by rw [mul_add, heq_term hpim, heq_term hpip, ← mul_add])).trans ?_
  rcases le_total 0 ω with hω0 | hω0
  · exact gauss_tail_sum_le hσ hδ0 hδpi (by linarith [hω.2]) (by linarith)
  · rw [add_comm (Real.exp (-(Real.pi - ω) ^ 2 * σ ^ 2 / 2) / ((Real.pi - ω) * σ))]
    exact gauss_tail_sum_le hσ hδ0 hδpi (by linarith [hω.1]) (by linarith)

private lemma errorConstE1_le_of_forall_c0 {φ : ℝ → ℝ} {δ B : ℝ} (hδ0 : 0 < δ)
    (hB : ∀ ω ∈ Set.Icc (-δ) δ, ‖1 - aliasingCoeff φ ω 0‖ ≤ B) : errorConstE1 φ δ ≤ B := by
  rw [errorConstE1_def]
  refine csSup_le ⟨_, 0, ⟨by linarith, by linarith⟩, rfl⟩ ?_
  rintro _ ⟨ω, hω, rfl⟩; dsimp only
  rw [show (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ∫ τ in (ω - Real.pi)..(ω + Real.pi), bochnerFourier (fun t : ℝ ↦ (φ t : ℂ)) τ =
      aliasingCoeff φ ω 0 by simp [aliasingCoeff_def]]; exact hB ω hω

private lemma two_sub_div_sqrt_two_pi_le {δ : ℝ} (hδ0 : 0 < δ) :
    (2 - δ / Real.pi) / Real.sqrt (2 * Real.pi) ≤ Real.sqrt (2 / Real.pi) := by
  have h2 : 2 - δ / Real.pi ≤ 2 := by linarith [div_nonneg hδ0.le Real.pi_pos.le]
  refine (div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [Real.sq_sqrt zero_le_two]

private lemma errorConstE1_gaussWindow_sharp_le {σ δ : ℝ} (hσ : 0 < σ) (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi) :
    errorConstE1 (gaussWindow σ) δ ≤ ((2 - δ / Real.pi) / Real.sqrt (2 * Real.pi)) *
      Real.exp (-(Real.pi - δ) ^ 2 * σ ^ 2 / 2) / ((Real.pi - δ) * σ) :=
  errorConstE1_le_of_forall_c0 hδ0 fun _ hω ↦ abs_one_sub_c0_gaussWindow_le hσ hδ0 hδpi hω

/-- Regularization error constant bound `eq:GaussE1` for the Gaussian window `gaussWindow σ`:
`errorConstE1 (gaussWindow σ) δ ≤ √(2 / π) * exp (-(π - δ)^2 σ^2 / 2) / ((π - δ) σ)`. -/
theorem errorConstE1_gaussWindow_le {σ δ : ℝ} (hσ : 0 < σ) (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi) :
    errorConstE1 (gaussWindow σ) δ ≤
      Real.sqrt (2 / Real.pi) * Real.exp (-(Real.pi - δ) ^ 2 * σ ^ 2 / 2) /
        ((Real.pi - δ) * σ) :=
  (errorConstE1_gaussWindow_sharp_le hσ hδ0 hδpi).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (two_sub_div_sqrt_two_pi_le hδ0) (Real.exp_pos _).le)
    (mul_pos (sub_pos.mpr hδpi) hσ).le)

/-- Truncation error constant bound `eq:GaussE2` for the Gaussian window `gaussWindow σ`:
`errorConstE2 (gaussWindow σ) m ≤ √2 / (π m) * √(1 + σ^2 / (2m)) * exp (-m^2 / (2 σ^2))`. -/
theorem errorConstE2_gaussWindow_le {σ : ℝ} (hσ : 0 < σ) {m : ℕ} (hm : 1 ≤ m) :
    errorConstE2 (gaussWindow σ) m ≤
      Real.sqrt 2 / (Real.pi * (m : ℝ)) * Real.sqrt (1 + σ ^ 2 / (2 * (m : ℝ))) *
        Real.exp (-((m : ℝ) ^ 2) / (2 * σ ^ 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsq_val : gaussWindow σ (m : ℝ) ^ 2 = Real.exp (-((m : ℝ) ^ 2) / σ ^ 2) := by
    rw [gaussWindow_apply, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hint_le : ∫ t in Set.Ioi (m : ℝ), gaussWindow σ t ^ 2 ≤
      (σ ^ 2 / (2 * (m : ℝ))) * Real.exp (-((m : ℝ) ^ 2) / σ ^ 2) := by
    have heq : (fun t : ℝ ↦ gaussWindow σ t ^ 2) = fun t ↦ Real.exp (-((σ⁻¹ * t) ^ 2)) := by
      ext t; rw [gaussWindow_apply, ← Real.exp_nat_mul]; congr 1; push_cast; field_simp [hσ.ne']
    rw [heq, integral_comp_mul_left_Ioi (fun s : ℝ ↦ Real.exp (-s ^ 2)) (m : ℝ)
      (inv_pos.mpr hσ), inv_inv, smul_eq_mul, inv_mul_eq_div]
    refine (mul_le_mul_of_nonneg_left (integral_exp_neg_sq_Ioi_le (div_pos hm_pos hσ))
      hσ.le).trans_eq ?_
    rw [show -((m : ℝ) / σ) ^ 2 = -((m : ℝ) ^ 2) / σ ^ 2 by ring]; field_simp [hσ.ne', hm_pos.ne']
  have hinner : gaussWindow σ (m : ℝ) ^ 2 + ∫ t in Set.Ioi (m : ℝ), gaussWindow σ t ^ 2 ≤
      (1 + σ ^ 2 / (2 * (m : ℝ))) * Real.exp (-((m : ℝ) ^ 2) / σ ^ 2) := by linarith [hsq_val]
  have hsqrt_exp : Real.sqrt (Real.exp (-((m : ℝ) ^ 2) / σ ^ 2)) =
      Real.exp (-((m : ℝ) ^ 2) / (2 * σ ^ 2)) := by
    rw [← Real.sqrt_sq (Real.exp_pos (-((m : ℝ) ^ 2) / (2 * σ ^ 2))).le, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [errorConstE2_def]
  refine (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hinner).trans_eq (by
    rw [Real.sqrt_mul (by positivity), hsqrt_exp])) (by positivity)).trans_eq (by ring)

private lemma gauss_combine_E1_E2_le {φ ψ : ℝ → ℝ} {δ ε σ : ℝ} {m : ℕ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hδε : ε ≤ Real.pi - δ) (hm : 2 ≤ m)
    (hσ : 0 < σ) (hσ_sq : σ ^ 2 = (m : ℝ) / ε)
    (hE1 : errorConstE1 φ δ ≤
      ((2 - δ / Real.pi) / Real.sqrt (2 * Real.pi)) * Real.exp (-ε ^ 2 * σ ^ 2 / 2) / (ε * σ))
    (hE2 : errorConstE2 ψ m ≤
      Real.sqrt 2 / (Real.pi * (m : ℝ)) * Real.sqrt (1 + σ ^ 2 / (2 * (m : ℝ))) *
        Real.exp (-((m : ℝ) ^ 2) / (2 * σ ^ 2))) :
    Real.sqrt (δ / Real.pi) * (2 * errorConstE1 φ δ) + errorConstE2 ψ m ≤
      (2 * Real.sqrt 2 / Real.sqrt (Real.pi * (m : ℝ) * ε)) *
        Real.exp (-((m : ℝ) * ε) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hδpi : δ < Real.pi := by linarith
  have hεσ : ε * σ = Real.sqrt ((m : ℝ) * ε) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ε * σ), mul_pow, hσ_sq]; congr 1; field_simp [hε0.ne']
  have hexp1 : -ε ^ 2 * σ ^ 2 / 2 = -((m : ℝ) * ε) / 2 := by rw [hσ_sq]; field_simp [hε0.ne']
  have hexp2 : -((m : ℝ) ^ 2) / (2 * σ ^ 2) = -((m : ℝ) * ε) / 2 := by
    rw [hσ_sq]; field_simp [hε0.ne', hm_pos.ne']
  have hσ2m : σ ^ 2 / (2 * (m : ℝ)) = 1 / (2 * ε) := by
    rw [hσ_sq]; field_simp [hε0.ne', hm_pos.ne']
  let B : ℝ := Real.sqrt 2 / Real.sqrt (Real.pi * (m : ℝ) * ε) * Real.exp (-((m : ℝ) * ε) / 2)
  have hbase_pos : 0 < B := by positivity
  have hE1_scaled : Real.sqrt (δ / Real.pi) * (2 * errorConstE1 φ δ) ≤ (11 / 10 : ℝ) * B := by
    have h2 : Real.sqrt (δ / Real.pi) * (2 * (((2 - δ / Real.pi) / Real.sqrt (2 * Real.pi)) *
          Real.exp (-ε ^ 2 * σ ^ 2 / 2) / (ε * σ))) =
        (Real.sqrt (δ / Real.pi) * (2 - δ / Real.pi)) * B := by
      dsimp [B]
      rw [hεσ, hexp1, Real.sqrt_mul zero_le_two,
        Real.sqrt_mul (mul_nonneg Real.pi_pos.le hm_pos.le),
        Real.sqrt_mul hm_pos.le, Real.sqrt_mul Real.pi_pos.le]
      field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hε0).ne']
      rw [Real.sq_sqrt zero_le_two]; ring
    have hc1 : Real.sqrt (δ / Real.pi) * (2 - δ / Real.pi) < 11 / 10 := by
      let u := δ / Real.pi
      have hu0 : 0 < u := div_pos hδ0 Real.pi_pos
      have hu1 : u < 1 := (div_lt_one Real.pi_pos).mpr hδpi
      have hsq : (Real.sqrt u * (2 - u)) ^ 2 < (11 / 10 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hu0.le]
        nlinarith [mul_nonneg (sq_nonneg (3 * u - 2)) (by linarith : 0 ≤ 8 - 3 * u)]
      nlinarith [mul_nonneg (Real.sqrt_nonneg u) (by linarith : 0 ≤ 2 - u)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE1 zero_le_two)
      (Real.sqrt_nonneg (δ / Real.pi))).trans
      (h2 ▸ mul_le_mul_of_nonneg_right hc1.le hbase_pos.le)
  have hE2_scaled : errorConstE2 ψ m ≤ (4 / 5 : ℝ) * B := by
    have h2 : Real.sqrt 2 / (Real.pi * (m : ℝ)) * Real.sqrt (1 + σ ^ 2 / (2 * (m : ℝ))) *
        Real.exp (-((m : ℝ) ^ 2) / (2 * σ ^ 2)) =
        Real.sqrt ((2 * ε + 1) / (2 * Real.pi * (m : ℝ))) * B := by
      dsimp [B]
      rw [hσ2m, hexp2, show 1 + 1 / (2 * ε) = ((2 * ε + 1) / (2 * Real.pi * (m : ℝ))) *
          ((Real.pi * (m : ℝ)) ^ 2 / (Real.pi * (m : ℝ) * ε)) by
        field_simp [hε0.ne', Real.pi_ne_zero, hm_pos.ne'],
        Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg Real.pi_pos.le hm_pos.le)]
      field_simp [Real.pi_ne_zero, hm_pos.ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < Real.pi * (m : ℝ) * ε)).ne']
    have hle1 : (2 * ε + 1) / (2 * Real.pi * (m : ℝ)) ≤ (2 * Real.pi + 1) / (4 * Real.pi) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith [Real.pi_pos])
    have hlt2 : (2 * Real.pi + 1) / (4 * Real.pi) < (4 / 5 : ℝ) ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
    have hc2 : Real.sqrt ((2 * ε + 1) / (2 * Real.pi * (m : ℝ))) < 4 / 5 := by
      have hsq : Real.sqrt ((2 * ε + 1) / (2 * Real.pi * (m : ℝ))) ^ 2 < (4 / 5 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; exact hle1.trans_lt hlt2
      nlinarith [Real.sqrt_nonneg ((2 * ε + 1) / (2 * Real.pi * (m : ℝ)))]
    exact hE2.trans (h2 ▸ mul_le_mul_of_nonneg_right hc2.le hbase_pos.le)
  have hsum : (11 / 10 : ℝ) * B + (4 / 5 : ℝ) * B ≤ 2 * B := by linarith
  exact (add_le_add hE1_scaled hE2_scaled).trans (hsum.trans_eq (by dsimp [B]; ring))

/-- Uniform error estimate for `gaussWindow σ` (`eq:err_Gauss`): for `0 < δ < π`, `m ≥ 2`,
`σ > 0` with `σ^2 = m / (π - δ)`, and `f ∈ L²(ℝ) ∩ C(ℝ)` `δ`-bandlimited. -/
theorem approxerrorGauss {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {m : ℕ} (hm : 2 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (hσ_sq : σ ^ 2 = (m : ℝ) / (Real.pi - δ))
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) :
    ‖approxErrorC0 (gaussWindow σ) (continuous_gaussWindow σ) (Nat.le_of_succ_le hm)
        f hf_cont hf_bl‖ ≤
      (2 * Real.sqrt 2 / Real.sqrt (Real.pi * (m : ℝ) * (Real.pi - δ))) *
        Real.exp (-((m : ℝ) * (Real.pi - δ)) / 2) * ‖hf_bl.memLp_two.toLp f‖ :=
  (approxerror_repaired_nonneg_fourier (isWindowFunction_gaussWindow hσ)
    (integrable_gaussWindow_complex hσ) (integrable_bochnerFourier_gaussWindow hσ)
    (bochnerFourier_gaussWindow_nonneg hσ) hδ0 hδpi hf_cont hf_bl (Nat.le_of_succ_le hm)).trans
    (mul_le_mul_of_nonneg_right (gauss_combine_E1_E2_le hδ0 (sub_pos.mpr hδpi) le_rfl hm hσ hσ_sq
      (errorConstE1_gaussWindow_sharp_le hσ hδ0 hδpi)
      (errorConstE2_gaussWindow_le hσ (Nat.le_of_succ_le hm))) (norm_nonneg _))

/-- Specialization of `approxerrorGauss` at `σ = √(m / (π - δ))`. -/
theorem approxerrorGauss_sqrt {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {m : ℕ} (hm : 2 ≤ m) {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) :
    ‖approxErrorC0 (gaussWindow (Real.sqrt ((m : ℝ) / (Real.pi - δ))))
        (continuous_gaussWindow (Real.sqrt ((m : ℝ) / (Real.pi - δ))))
        (Nat.le_of_succ_le hm) f hf_cont hf_bl‖ ≤
      (2 * Real.sqrt 2 / Real.sqrt (Real.pi * (m : ℝ) * (Real.pi - δ))) *
        Real.exp (-((m : ℝ) * (Real.pi - δ)) / 2) * ‖hf_bl.memLp_two.toLp f‖ := by
  exact approxerrorGauss hδ0 hδpi hm
    (Real.sqrt_pos.mpr (div_pos (by positivity) (sub_pos.mpr hδpi)))
    (Real.sq_sqrt (div_nonneg (Nat.cast_nonneg m) (sub_pos.mpr hδpi).le)) hf_cont hf_bl

/-! ### Weak variance optimality, optimality conjecture, and two-sinc test function -/

/-- Weak optimality of a Gaussian variance schedule `σ : ℕ → ℝ` at bandwidth `δ`: both `E₁` and
`E₂` decay exponentially with rate `(π - δ) / 2` in `m ≥ 2`. -/
def IsWeaklyOptimalGaussVariance (δ : ℝ) (σ : ℕ → ℝ) : Prop :=
  (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ m : ℕ, 2 ≤ m →
    errorConstE1 (gaussWindow (σ m)) δ ≤ C₁ * Real.exp (-((Real.pi - δ) / 2) * (m : ℝ))) ∧
  (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ m : ℕ, 2 ≤ m →
    errorConstE2 (gaussWindow (σ m)) m ≤ C₂ * Real.exp (-((Real.pi - δ) / 2) * (m : ℝ)))

/-- Definitional unfolding of `IsWeaklyOptimalGaussVariance`. -/
theorem isWeaklyOptimalGaussVariance_def (δ : ℝ) (σ : ℕ → ℝ) :
    IsWeaklyOptimalGaussVariance δ σ =
      ((∃ C₁ : ℝ, 0 < C₁ ∧ ∀ m : ℕ, 2 ≤ m →
        errorConstE1 (gaussWindow (σ m)) δ ≤ C₁ * Real.exp (-((Real.pi - δ) / 2) * (m : ℝ))) ∧
      (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ m : ℕ, 2 ≤ m →
        errorConstE2 (gaussWindow (σ m)) m ≤ C₂ * Real.exp (-((Real.pi - δ) / 2) * (m : ℝ)))) :=
  by unfold IsWeaklyOptimalGaussVariance; rfl

/-- Characterization of `IsWeaklyOptimalGaussVariance`. -/
theorem isWeaklyOptimalGaussVariance_iff (δ : ℝ) (σ : ℕ → ℝ) :
    IsWeaklyOptimalGaussVariance δ σ ↔
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ m : ℕ, 2 ≤ m →
        errorConstE1 (gaussWindow (σ m)) δ ≤ C₁ * Real.exp (-((Real.pi - δ) / 2) * (m : ℝ))) ∧
      (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ m : ℕ, 2 ≤ m →
        errorConstE2 (gaussWindow (σ m)) m ≤ C₂ * Real.exp (-((Real.pi - δ) / 2) * (m : ℝ))) :=
  by unfold IsWeaklyOptimalGaussVariance; rfl

/-- The variance schedule `σ m = √(m / (π - δ))` is weakly optimal for every `0 < δ < π`. -/
theorem isWeaklyOptimalGaussVariance_opt {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    IsWeaklyOptimalGaussVariance δ (fun m : ℕ ↦ Real.sqrt ((m : ℝ) / (Real.pi - δ))) := by
  have hpi_sub : 0 < Real.pi - δ := sub_pos.mpr hδpi
  have hsetup : ∀ {m : ℕ}, 2 ≤ m → (0 : ℝ) < (m : ℝ) ∧ (2 : ℝ) ≤ (m : ℝ) ∧
      0 < Real.sqrt ((m : ℝ) / (Real.pi - δ)) ∧
      Real.sqrt ((m : ℝ) / (Real.pi - δ)) ^ 2 = (m : ℝ) / (Real.pi - δ) := fun {m} hm ↦
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    ⟨hm_pos, by exact_mod_cast hm, Real.sqrt_pos.mpr (div_pos hm_pos hpi_sub),
      Real.sq_sqrt (div_nonneg hm_pos.le hpi_sub.le)⟩
  rw [isWeaklyOptimalGaussVariance_iff]
  refine ⟨⟨Real.sqrt (2 / Real.pi) / Real.sqrt (2 * (Real.pi - δ)), by positivity, fun m hm ↦ ?_⟩,
    ⟨Real.sqrt 2 / (Real.pi * 2) * Real.sqrt (1 + 1 / (2 * (Real.pi - δ))), by positivity,
      fun m hm ↦ ?_⟩⟩
  · obtain ⟨_, hm_ge, hσ, hσ_sq⟩ := hsetup hm
    have hE1 := errorConstE1_gaussWindow_le hσ hδ0 hδpi
    rw [show (Real.pi - δ) * Real.sqrt ((m : ℝ) / (Real.pi - δ)) =
          Real.sqrt ((m : ℝ) * (Real.pi - δ)) by
          rw [← Real.sqrt_sq (mul_nonneg hpi_sub.le hσ.le), mul_pow, hσ_sq]
          congr 1; field_simp [hpi_sub.ne'],
      show -(Real.pi - δ) ^ 2 * Real.sqrt ((m : ℝ) / (Real.pi - δ)) ^ 2 / 2 =
          -((Real.pi - δ) / 2) * (m : ℝ) by rw [hσ_sq]; field_simp [hpi_sub.ne']] at hE1
    refine hE1.trans ?_; rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
      (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hm_ge hpi_sub.le))) (Real.exp_pos _).le
  · obtain ⟨hm_pos, hm_ge, hσ, hσ_sq⟩ := hsetup hm
    have hE2 := errorConstE2_gaussWindow_le hσ (Nat.le_of_succ_le hm)
    rw [show Real.sqrt ((m : ℝ) / (Real.pi - δ)) ^ 2 / (2 * (m : ℝ)) = 1 / (2 * (Real.pi - δ)) by
          rw [hσ_sq]; field_simp [hpi_sub.ne', hm_pos.ne'],
      show -((m : ℝ) ^ 2) / (2 * Real.sqrt ((m : ℝ) / (Real.pi - δ)) ^ 2) =
          -((Real.pi - δ) / 2) * (m : ℝ) by
          rw [hσ_sq]; field_simp [hpi_sub.ne', hm_pos.ne']] at hE2
    exact hE2.trans (by gcongr)

/-- Open optimality conjecture for the Gaussian variance schedule (`conj:opt_Gauss`): no positive
variance schedule can achieve uniform decay rate `r > (π - δ) / 2` across `δ`-bandlimited
functions in `L²(ℝ) ∩ C(ℝ)`. -/
def OptGaussVarianceConjecture : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < Real.pi → ∀ (σ : ℕ → ℝ), (∀ m : ℕ, 0 < σ m) → ∀ (C r : ℝ),
    (∀ᶠ m : ℕ in atTop, ∀ (hm : 2 ≤ m) (f : ℝ → ℂ) (hf_cont : Continuous f)
      (hf_bl : IsBandLimited δ f),
      ‖approxErrorC0 (gaussWindow (σ m)) (continuous_gaussWindow (σ m))
          (Nat.le_of_succ_le hm) f hf_cont hf_bl‖ ≤
        C * Real.exp (-r * (m : ℝ)) * ‖hf_bl.memLp_two.toLp f‖) →
    r ≤ (Real.pi - δ) / 2

/-- Definitional unfolding of `OptGaussVarianceConjecture`. -/
theorem optGaussVarianceConjecture_def :
    OptGaussVarianceConjecture =
      (∀ (δ : ℝ), 0 < δ → δ < Real.pi → ∀ (σ : ℕ → ℝ), (∀ m : ℕ, 0 < σ m) → ∀ (C r : ℝ),
        (∀ᶠ m : ℕ in atTop, ∀ (hm : 2 ≤ m) (f : ℝ → ℂ) (hf_cont : Continuous f)
          (hf_bl : IsBandLimited δ f),
          ‖approxErrorC0 (gaussWindow (σ m)) (continuous_gaussWindow (σ m))
              (Nat.le_of_succ_le hm) f hf_cont hf_bl‖ ≤
            C * Real.exp (-r * (m : ℝ)) * ‖hf_bl.memLp_two.toLp f‖) →
        r ≤ (Real.pi - δ) / 2) := by unfold OptGaussVarianceConjecture; rfl

/-- Characterization of `OptGaussVarianceConjecture`. -/
theorem optGaussVarianceConjecture_iff :
    OptGaussVarianceConjecture ↔
      ∀ (δ : ℝ), 0 < δ → δ < Real.pi → ∀ (σ : ℕ → ℝ), (∀ m : ℕ, 0 < σ m) → ∀ (C r : ℝ),
        (∀ᶠ m : ℕ in atTop, ∀ (hm : 2 ≤ m) (f : ℝ → ℂ) (hf_cont : Continuous f)
          (hf_bl : IsBandLimited δ f),
          ‖approxErrorC0 (gaussWindow (σ m)) (continuous_gaussWindow (σ m))
              (Nat.le_of_succ_le hm) f hf_cont hf_bl‖ ≤
            C * Real.exp (-r * (m : ℝ)) * ‖hf_bl.memLp_two.toLp f‖) →
        r ≤ (Real.pi - δ) / 2 := by unfold OptGaussVarianceConjecture; rfl

/-- Achievability direction for `OptGaussVarianceConjecture`: `σ m = √(m / (π - δ))` achieves
uniform exponential decay rate `(π - δ) / 2` with a constant independent of `m ≥ 2` and `f`. -/
theorem approxerrorGauss_decay_rate {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (hm : 2 ≤ m) (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f),
        ‖approxErrorC0 (gaussWindow (Real.sqrt ((m : ℝ) / (Real.pi - δ))))
            (continuous_gaussWindow (Real.sqrt ((m : ℝ) / (Real.pi - δ))))
            (Nat.le_of_succ_le hm) f hf_cont hf_bl‖ ≤
          C * Real.exp (-((Real.pi - δ) / 2) * (m : ℝ)) * ‖hf_bl.memLp_two.toLp f‖ := by
  have hpi_sub : 0 < Real.pi - δ := sub_pos.mpr hδpi
  refine ⟨2 / Real.sqrt (Real.pi * (Real.pi - δ)), by positivity, fun m hm f hf_cont hf_bl ↦ ?_⟩
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcoef : 2 * Real.sqrt 2 / Real.sqrt (Real.pi * (m : ℝ) * (Real.pi - δ)) ≤
      2 / Real.sqrt (Real.pi * (Real.pi - δ)) := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)),
      mul_assoc, ← Real.sqrt_mul zero_le_two]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by nlinarith [mul_pos Real.pi_pos hpi_sub])) zero_le_two
  refine (approxerrorGauss_sqrt hδ0 hδpi hm hf_cont hf_bl).trans ?_
  rw [show -((m : ℝ) * (Real.pi - δ)) / 2 = -((Real.pi - δ) / 2) * (m : ℝ) by ring]
  gcongr

/-- Instantiation of `approxerrorGauss` on `testFunction δ` (`‖testFunction δ‖_{L²} = 1`) for
`0 < δ < π`. -/
theorem gauss_testFunction_error_le {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {m : ℕ} (hm : 2 ≤ m) {σ : ℝ} (hσ : 0 < σ) (hσ_sq : σ ^ 2 = (m : ℝ) / (Real.pi - δ)) :
    ‖approxErrorC0 (gaussWindow σ) (continuous_gaussWindow σ) (Nat.le_of_succ_le hm)
        (testFunction δ) (continuous_testFunction δ) (isBandLimited_testFunction hδ0)‖ ≤
      (2 * Real.sqrt 2 / Real.sqrt (Real.pi * (m : ℝ) * (Real.pi - δ))) *
        Real.exp (-((m : ℝ) * (Real.pi - δ)) / 2) := by
  simpa [norm_toLp_testFunction hδ0 hδpi.le] using
    approxerrorGauss hδ0 hδpi hm hσ hσ_sq (continuous_testFunction δ)
      (isBandLimited_testFunction hδ0)

/-- Localized uniform error estimate on `[-1, 1]` for `testFunction δ` using the finite
`(2m + 3)`-term regularized Shannon sampling sum. -/
theorem gauss_testFunction_Icc_error_le {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {m : ℕ} (hm : 2 ≤ m) {σ : ℝ} (hσ : 0 < σ) (hσ_sq : σ ^ 2 = (m : ℝ) / (Real.pi - δ))
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖testFunction δ t -
        ∑ k ∈ Finset.Icc (-(m : ℤ) - 1) ((m : ℤ) + 1),
          testFunction δ k *
            (((Real.sincPi (t - k) * gaussWindow σ (t - k) *
              Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ)) (t - k)) : ℝ) :
              ℂ)‖ ≤
      (2 * Real.sqrt 2 / Real.sqrt (Real.pi * (m : ℝ) * (Real.pi - δ))) *
        Real.exp (-((m : ℝ) * (Real.pi - δ)) / 2) := by
  rw [← regShannon_eq_sum_Icc_neg_one_one (gaussWindow σ) m (testFunction δ) ht]
  exact (norm_sub_regShannon_le_norm_approxErrorC0 (continuous_gaussWindow σ)
    (Nat.le_of_succ_le hm) (continuous_testFunction δ) (isBandLimited_testFunction hδ0) t).trans
    (gauss_testFunction_error_le hδ0 hδpi hm hσ hσ_sq)

/-! ### Modified Gaussian window (`eq:modGaussfunction`) -/

private lemma norm_modGaussWindow_le_norm_gaussWindow (σ lam t : ℝ) :
    ‖(modGaussWindow σ lam t : ℂ)‖ ≤ ‖(gaussWindow σ t : ℂ)‖ := by
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (abs_modGaussWindow_le_gaussWindow σ lam t).trans_eq
    (abs_of_pos (by rw [gaussWindow_apply]; exact Real.exp_pos _)).symm

/-- The complexified modified Gaussian window `t ↦ (modGaussWindow σ lam t : ℂ)` is integrable
on `ℝ` for every `σ > 0` and `lam : ℝ`. -/
theorem integrable_modGaussWindow_complex {σ : ℝ} (hσ : 0 < σ) (lam : ℝ) :
    Integrable (fun t : ℝ ↦ (modGaussWindow σ lam t : ℂ)) volume :=
  (integrable_gaussWindow_complex hσ).mono
    ((Complex.continuous_ofReal.comp (continuous_modGaussWindow σ lam)).aestronglyMeasurable)
    (.of_forall (norm_modGaussWindow_le_norm_gaussWindow σ lam))

private lemma memLp_two_modGaussWindow_complex {σ : ℝ} (hσ : 0 < σ) (lam : ℝ) :
    MemLp (fun t : ℝ ↦ (modGaussWindow σ lam t : ℂ)) 2 volume :=
  (isWindowFunction_gaussWindow hσ).memLp_two_ofReal.mono
    ((Complex.continuous_ofReal.comp (continuous_modGaussWindow σ lam)).aestronglyMeasurable)
    (.of_forall (norm_modGaussWindow_le_norm_gaussWindow σ lam))

/-- Exact Bochner–Fourier transform of `modGaussWindow σ lam` (`σ > 0`):
`(σ / 2) * (exp (-(τ - lam)^2 σ^2 / 2) + exp (-(τ + lam)^2 σ^2 / 2))`. -/
theorem bochnerFourier_modGaussWindow {σ : ℝ} (hσ : 0 < σ) (lam τ : ℝ) :
    bochnerFourier (fun t : ℝ ↦ (modGaussWindow σ lam t : ℂ)) τ =
      (((σ / 2) * (Real.exp (-((τ - lam) ^ 2) * σ ^ 2 / 2) +
        Real.exp (-((τ + lam) ^ 2) * σ ^ 2 / 2)) : ℝ) : ℂ) := by
  have hint_shift : ∀ ω : ℝ, Integrable
      (fun t : ℝ ↦ Complex.exp (-(⟪t, ω⟫_ℝ : ℂ) * Complex.I) • (gaussWindow σ t : ℂ))
      volume := fun ω ↦
    (integrable_gaussWindow_complex hσ).mono
      (((Complex.continuous_exp.comp (by fun_prop)).mul
        (Complex.continuous_ofReal.comp (continuous_gaussWindow σ))).aestronglyMeasurable)
      (.of_forall fun t ↦ by
        rw [smul_eq_mul, norm_mul, RCLike.inner_apply, conj_trivial,
          show -((ω * t : ℝ) : ℂ) * Complex.I = ((-(ω * t) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hsplit : (fun t : ℝ ↦ Complex.exp (-(⟪t, τ⟫_ℝ : ℂ) * Complex.I) •
      (modGaussWindow σ lam t : ℂ)) = fun t : ℝ ↦ (1 / 2 : ℂ) *
      (Complex.exp (-(⟪t, τ - lam⟫_ℝ : ℂ) * Complex.I) • (gaussWindow σ t : ℂ) +
        Complex.exp (-(⟪t, τ + lam⟫_ℝ : ℂ) * Complex.I) • (gaussWindow σ t : ℂ)) := by
    ext t
    rw [modGaussWindow_apply, ← gaussWindow_apply, Complex.ofReal_mul, Complex.ofReal_cos,
      Complex.cos, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hexp : ∀ s : ℝ, Complex.exp (-(⟪t, τ⟫_ℝ : ℂ) * Complex.I) *
        Complex.exp ((s : ℂ) * ((lam * t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(⟪t, τ - s * lam⟫_ℝ : ℂ) * Complex.I) := fun s ↦ by
      rw [← Complex.exp_add]; congr 1
      simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    have hl := by simpa only [Complex.ofReal_one, one_mul] using hexp 1
    have hr := by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
      sub_neg_eq_add] using hexp (-1)
    linear_combination (gaussWindow σ t : ℂ) * (1 / 2 : ℂ) * (hl + hr)
  rw [bochnerFourier_def, hsplit, integral_const_mul, integral_add (hint_shift _) (hint_shift _),
    Complex.real_smul, show (((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) *
      ((1 / 2 : ℂ) * _) = (1 / 2 : ℂ) *
        (bochnerFourier (fun t : ℝ ↦ (gaussWindow σ t : ℂ)) (τ - lam) +
          bochnerFourier (fun t : ℝ ↦ (gaussWindow σ t : ℂ)) (τ + lam)) by
      rw [bochnerFourier_def, bochnerFourier_def, Complex.real_smul, Complex.real_smul]; ring,
    bochnerFourier_gaussWindow hσ (τ - lam), bochnerFourier_gaussWindow hσ (τ + lam)]
  push_cast; ring

/-- Integrability of `bochnerFourier` of `modGaussWindow σ lam` on `ℝ` (`σ > 0`). -/
theorem integrable_bochnerFourier_modGaussWindow {σ : ℝ} (hσ : 0 < σ) (lam : ℝ) :
    Integrable (bochnerFourier (fun t : ℝ ↦ (modGaussWindow σ lam t : ℂ))) volume := by
  rw [funext (bochnerFourier_modGaussWindow hσ lam)]
  have hexp : ∀ s : ℝ, Integrable (fun τ : ℝ ↦ Real.exp (-((τ + s) ^ 2) * σ ^ 2 / 2)) volume :=
    fun s ↦ (show (fun τ : ℝ ↦ Real.exp (-((τ + s) ^ 2) * σ ^ 2 / 2)) =
        fun τ ↦ Real.exp (-(σ ^ 2 / 2) * (τ + s) ^ 2) by ext τ; congr 1; ring) ▸
      (integrable_exp_neg_mul_sq (by positivity)).comp_add_right s
  exact Complex.ofRealCLM.integrable_comp
    ((((hexp (-lam)).congr (.of_forall fun τ ↦ by ring_nf)).add (hexp lam)).const_mul (σ / 2))

/-- The Bochner–Fourier transform of `modGaussWindow σ lam` (`σ > 0`) is real and nonnegative. -/
theorem bochnerFourier_modGaussWindow_nonneg {σ : ℝ} (hσ : 0 < σ) (lam τ : ℝ) :
    0 ≤ (bochnerFourier (fun t : ℝ ↦ (modGaussWindow σ lam t : ℂ)) τ).re ∧
      (bochnerFourier (fun t : ℝ ↦ (modGaussWindow σ lam t : ℂ)) τ).im = 0 := by
  rw [bochnerFourier_modGaussWindow hσ lam τ]
  exact ⟨mul_nonneg (by positivity) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le), rfl⟩

private lemma aliasingCoeff_modGaussWindow_zero {σ : ℝ} (hσ : 0 < σ) (lam ω : ℝ) :
    aliasingCoeff (modGaussWindow σ lam) ω 0 = (1 / 2 : ℂ) *
      (aliasingCoeff (gaussWindow σ) (ω - lam) 0 +
        aliasingCoeff (gaussWindow σ) (ω + lam) 0) := by
  let f : ℝ → ℂ := fun τ ↦ ((σ * Real.exp (-(τ ^ 2) * σ ^ 2 / 2) : ℝ) : ℂ)
  rw [aliasingCoeff_def, aliasingCoeff_def, aliasingCoeff_def]
  simp only [Int.cast_zero, mul_zero, add_zero]
  rw [show (fun τ : ℝ ↦ bochnerFourier (fun t : ℝ ↦ (modGaussWindow σ lam t : ℂ)) τ) =
      fun τ : ℝ ↦ (1 / 2 : ℂ) * (f (τ - lam) + f (τ + lam)) by
      ext τ; rw [bochnerFourier_modGaussWindow hσ lam τ]; dsimp [f]; push_cast; ring,
    funext (bochnerFourier_gaussWindow hσ), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_comp_sub_right f lam,
    intervalIntegral.integral_comp_add_right f lam]
  dsimp only [f]; simp only [sub_add_eq_add_sub]; ring_nf

private lemma errorConstE1_modGaussWindow_sharp_le {σ δ lam : ℝ} (hσ : 0 < σ) (hδ0 : 0 < δ)
    (hlam0 : 0 ≤ lam) (hlam : lam < Real.pi - δ) :
    errorConstE1 (modGaussWindow σ lam) δ ≤
      ((2 - δ / Real.pi) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(Real.pi - lam - δ) ^ 2 * σ ^ 2 / 2) / ((Real.pi - lam - δ) * σ) := by
  have hfac_le : (2 - (δ + lam) / Real.pi) / Real.sqrt (2 * Real.pi) ≤
      (2 - δ / Real.pi) / Real.sqrt (2 * Real.pi) :=
    div_le_div_of_nonneg_right (by gcongr; linarith) (Real.sqrt_nonneg _)
  refine errorConstE1_le_of_forall_c0 hδ0 fun ω hω ↦ ?_
  rw [aliasingCoeff_modGaussWindow_zero hσ lam ω, show (1 : ℂ) - (1 / 2 : ℂ) *
      (aliasingCoeff (gaussWindow σ) (ω - lam) 0 + aliasingCoeff (gaussWindow σ) (ω + lam) 0) =
      (1 / 2 : ℂ) * ((1 - aliasingCoeff (gaussWindow σ) (ω - lam) 0) +
        (1 - aliasingCoeff (gaussWindow σ) (ω + lam) 0)) by ring,
    norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have hb1 := abs_one_sub_c0_gaussWindow_le hσ (by linarith : 0 < δ + lam)
    (by linarith : δ + lam < Real.pi)
    (⟨by linarith [hω.1], by linarith [hω.2]⟩ : ω - lam ∈ Set.Icc (-(δ + lam)) (δ + lam))
  have hb2 := abs_one_sub_c0_gaussWindow_le hσ (by linarith : 0 < δ + lam)
    (by linarith : δ + lam < Real.pi)
    (⟨by linarith [hω.1], by linarith [hω.2]⟩ : ω + lam ∈ Set.Icc (-(δ + lam)) (δ + lam))
  rw [show Real.pi - (δ + lam) = Real.pi - lam - δ by ring] at hb1 hb2
  have hsum : ‖1 - aliasingCoeff (gaussWindow σ) (ω - lam) 0 +
      (1 - aliasingCoeff (gaussWindow σ) (ω + lam) 0)‖ ≤
      2 * (((2 - (δ + lam) / Real.pi) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(Real.pi - lam - δ) ^ 2 * σ ^ 2 / 2) / ((Real.pi - lam - δ) * σ)) := by
    linarith [norm_add_le (1 - aliasingCoeff (gaussWindow σ) (ω - lam) 0)
      (1 - aliasingCoeff (gaussWindow σ) (ω + lam) 0)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfac_le (Real.exp_pos _).le) (mul_nonneg (by linarith) hσ.le)

/-- Regularization error constant bound for `modGaussWindow σ lam` (`σ > 0`, `δ > 0`,
`0 ≤ lam < π - δ`): `E₁ ≤ √(2 / π) * exp (-(π - lam - δ)^2 σ^2 / 2) / ((π - lam - δ) σ)`. -/
theorem errorConstE1_modGaussWindow_le {σ δ lam : ℝ} (hσ : 0 < σ) (hδ0 : 0 < δ)
    (hlam0 : 0 ≤ lam) (hlam : lam < Real.pi - δ) :
    errorConstE1 (modGaussWindow σ lam) δ ≤
      Real.sqrt (2 / Real.pi) * Real.exp (-(Real.pi - lam - δ) ^ 2 * σ ^ 2 / 2) /
        ((Real.pi - lam - δ) * σ) :=
  (errorConstE1_modGaussWindow_sharp_le hσ hδ0 hlam0 hlam).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (two_sub_div_sqrt_two_pi_le hδ0) (Real.exp_pos _).le)
    (mul_nonneg (by linarith) hσ.le))

/-- Uniform error estimate for `modGaussWindow σ lam` with `0 < δ`, `0 ≤ lam < π - δ`, `m ≥ 2`,
and `σ^2 = m / (π - lam - δ)`. -/
theorem modGauss_error_le {δ lam : ℝ} (hδ0 : 0 < δ) (hlam0 : 0 ≤ lam)
    (hlam : lam < Real.pi - δ) {m : ℕ} (hm : 2 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (hσ_sq : σ ^ 2 = (m : ℝ) / (Real.pi - lam - δ))
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) :
    ‖approxErrorC0 (modGaussWindow σ lam) (continuous_modGaussWindow σ lam)
        (Nat.le_of_succ_le hm) f hf_cont hf_bl‖ ≤
      (2 * Real.sqrt 2 / Real.sqrt (Real.pi * (m : ℝ) * (Real.pi - lam - δ))) *
        Real.exp (-((m : ℝ) * (Real.pi - lam - δ)) / 2) * ‖hf_bl.memLp_two.toLp f‖ :=
  (approxerror_repaired_nonneg_fourier_of_dom (even_modGaussWindow σ lam)
    (continuous_modGaussWindow σ lam) (modGaussWindow_zero σ lam)
    (memLp_two_modGaussWindow_complex hσ lam) (integrable_modGaussWindow_complex hσ lam)
    (integrable_bochnerFourier_modGaussWindow hσ lam) (isWindowFunction_gaussWindow hσ)
    (integrable_gaussWindow_complex hσ) (abs_modGaussWindow_le_gaussWindow σ lam)
    (bochnerFourier_modGaussWindow_nonneg hσ lam) hδ0 (by linarith) hf_cont hf_bl
    (Nat.le_of_succ_le hm)).trans
    (mul_le_mul_of_nonneg_right (gauss_combine_E1_E2_le hδ0 (by linarith : 0 < Real.pi - lam - δ)
      (by linarith) hm hσ hσ_sq (errorConstE1_modGaussWindow_sharp_le hσ hδ0 hlam0 hlam)
      (errorConstE2_gaussWindow_le hσ (Nat.le_of_succ_le hm))) (norm_nonneg _))

/-- For `0 < δ`, `0 < lam < π - δ`, and `m ≥ 1`, both the exponential decay factor and the full
bound coefficient for `gaussWindow` are strictly smaller than those for `modGaussWindow`. -/
theorem gauss_strictly_better_than_modGauss {δ lam : ℝ} (_hδ0 : 0 < δ) (hlam0 : 0 < lam)
    (hlam : lam < Real.pi - δ) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-((m : ℝ) * (Real.pi - δ)) / 2) <
        Real.exp (-((m : ℝ) * (Real.pi - lam - δ)) / 2) ∧
      (2 * Real.sqrt 2 / Real.sqrt (Real.pi * (m : ℝ) * (Real.pi - δ))) *
          Real.exp (-((m : ℝ) * (Real.pi - δ)) / 2) <
        (2 * Real.sqrt 2 / Real.sqrt (Real.pi * (m : ℝ) * (Real.pi - lam - δ))) *
          Real.exp (-((m : ℝ) * (Real.pi - lam - δ)) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hε_pos : 0 < Real.pi - lam - δ := by linarith
  have hexp_lt : Real.exp (-((m : ℝ) * (Real.pi - δ)) / 2) <
      Real.exp (-((m : ℝ) * (Real.pi - lam - δ)) / 2) := Real.exp_lt_exp.mpr (by nlinarith)
  exact ⟨hexp_lt, mul_lt_mul'' (div_lt_div_of_pos_left (by positivity)
    (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_lt_sqrt (by positivity) (by nlinarith [mul_pos Real.pi_pos hm_pos])))
    hexp_lt (by positivity) (Real.exp_pos _).le⟩

end Papers.arxiv_2407_16401
