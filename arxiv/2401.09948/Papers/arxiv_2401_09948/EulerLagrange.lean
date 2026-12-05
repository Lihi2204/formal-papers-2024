module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaogao Feng, Ruyue Tang, Ting Peng,
   "The extremal problem for weighted combined energy and the generalization of Nitsche inequality",
   arXiv:2401.09948 (staged source, 2024-01-18), https://arxiv.org/abs/2401.09948.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09948.Defs

import PaperLib.Analysis.Complex.PlanarPolar.Integral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Energy Reduction, Euler–Lagrange Equation, and Extremal 2D Energies

This module formalizes the polar reduction of the planar weighted combined energy for radial
annulus mappings, the variational derivation of the second-order radial Euler–Lagrange ODE, its
logarithmic substitution and first-integral conservation law, the integral representation of
positive strictly increasing radial solutions, and the exact 2D weighted combined energies from
Section 2 of Xiaogao Feng, Ruyue Tang, and Ting Peng, *The extremal problem for weighted combined
energy and the generalization of Nitsche inequality* (`arXiv:2401.09948`, staged source 2024-01-18).

## Main declarations

* `Papers.arxiv_2401_09948.radialEnergyLagrangian`,
`Papers.arxiv_2401_09948.weightedCombinedEnergy_radial_map`: 1D Lagrangian and
  polar reduction of `𝔼_λ[h]`.
* `Papers.arxiv_2401_09948.hasDerivAt_radialEnergyLagrangian_y`,
`Papers.arxiv_2401_09948.hasDerivAt_radialEnergyLagrangian_dy`,
  `Papers.arxiv_2401_09948.hasDerivAt_partial_dy_radialEnergyLagrangian`,
  `Papers.arxiv_2401_09948.eulerLagrange_radialEnergyLagrangian_iff`: variational derivatives
  and radial ODE.
* `Papers.arxiv_2401_09948.deriv_comp_exp`, `Papers.arxiv_2401_09948.deriv_deriv_comp_exp`,
`Papers.arxiv_2401_09948.eulerLagrange_comp_exp_iff`,
  `Papers.arxiv_2401_09948.hasDerivAt_eulerLagrange_firstIntegral_Ioo`,
  `Papers.arxiv_2401_09948.exists_alpha_eulerLagrange_firstIntegral`,
  `Papers.arxiv_2401_09948.exists_alpha_radial_eulerLagrange_firstIntegral`,
  `Papers.arxiv_2401_09948.log_eq_integral_of_radial_firstIntegral`,
  `Papers.arxiv_2401_09948.eq_exp_integral_of_radial_firstIntegral`: logarithmic ODE, first
  integral, and
  exponential-integral representation.
* `Papers.arxiv_2401_09948.eulerLagrange_ode_radialExtremalProfile`,
`Papers.arxiv_2401_09948.eulerLagrange_ode_logPowerProfile`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergy_radialExtremal`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergyENNReal_radialExtremal`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergyENNReal_radialExtremal_lt_top`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergy_logPowerExtremal`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergyENNReal_logPowerExtremal`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergyENNReal_logPowerExtremal_lt_top`: extremal ODE
  verification and
  exact 2D weighted combined energies in `ℝ` and `ℝ≥0∞`.

## Source correspondence

* Equation `(2.1)` (`main.tex`): `Papers.arxiv_2401_09948.radialEnergyLagrangian`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergy_radial_map`.
* Equations `(2.2)`–`(2.3)` & lines 225–229 (`main.tex`):
  `Papers.arxiv_2401_09948.hasDerivAt_radialEnergyLagrangian_y`,
  `Papers.arxiv_2401_09948.hasDerivAt_radialEnergyLagrangian_dy`,
  `Papers.arxiv_2401_09948.hasDerivAt_partial_dy_radialEnergyLagrangian`,
  `Papers.arxiv_2401_09948.eulerLagrange_radialEnergyLagrangian_iff`,
  `Papers.arxiv_2401_09948.eulerLagrange_ode_radialExtremalProfile`,
  `Papers.arxiv_2401_09948.eulerLagrange_ode_logPowerProfile`.
* Equations `(2.4)`–`(2.15)` (`main.tex`): `Papers.arxiv_2401_09948.deriv_comp_exp`,
`Papers.arxiv_2401_09948.deriv_deriv_comp_exp`,
  `Papers.arxiv_2401_09948.eulerLagrange_comp_exp_iff`,
  `Papers.arxiv_2401_09948.hasDerivAt_eulerLagrange_firstIntegral_Ioo`,
  `Papers.arxiv_2401_09948.exists_alpha_eulerLagrange_firstIntegral`,
  `Papers.arxiv_2401_09948.log_eq_integral_of_radial_firstIntegral`,
  `Papers.arxiv_2401_09948.eq_exp_integral_of_radial_firstIntegral`.
* Equations `(2.25)` & `(2.30)` (`main.tex`):
  `Papers.arxiv_2401_09948.weightedCombinedEnergy_radialExtremal`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergyENNReal_radialExtremal`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergy_logPowerExtremal`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergyENNReal_logPowerExtremal`.

## Formalization Notes

None in this module (see `Papers/arxiv_2401_09948/ParameterAlpha.lean` and
`README.md#formalization-notes` for source notes on `(1.18)`, `(2.19)`, and `(2.26)`).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set intervalIntegral
open scoped ENNReal Real Topology

namespace Papers.arxiv_2401_09948

open Complex PaperLib.Complex

/-! ### 1. Radial energy Lagrangian and 2D-to-1D polar reduction -/

/-- The one-dimensional radial energy Lagrangian
`F(t, y, dy) = (a ^ 2 * t ^ 2 * dy ^ 2 + b ^ 2 * y ^ 2) / (t * y ^ (2 * lam))`. -/
noncomputable def radialEnergyLagrangian (a b lam t y dy : ℝ) : ℝ :=
  (a ^ 2 * t ^ 2 * dy ^ 2 + b ^ 2 * y ^ 2) / (t * y ^ (2 * lam))

lemma radialEnergyLagrangian_def (a b lam t y dy : ℝ) :
    radialEnergyLagrangian a b lam t y dy =
      (a ^ 2 * t ^ 2 * dy ^ 2 + b ^ 2 * y ^ 2) / (t * y ^ (2 * lam)) := rfl

@[simp, grind =] lemma radialEnergyLagrangian_zero_t (a b lam y dy : ℝ) :
    radialEnergyLagrangian a b lam 0 y dy = 0 := by simp [radialEnergyLagrangian_def]

@[simp, grind =] lemma radialEnergyLagrangian_neg_dy (a b lam t y dy : ℝ) :
    radialEnergyLagrangian a b lam t y (-dy) = radialEnergyLagrangian a b lam t y dy := by
  simp [radialEnergyLagrangian_def]

/-- Nonnegativity of `radialEnergyLagrangian a b lam t y dy` for `0 ≤ t` and `0 ≤ y`. -/
theorem radialEnergyLagrangian_nonneg (a b lam : ℝ) {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (dy : ℝ) :
    0 ≤ radialEnergyLagrangian a b lam t y dy :=
  radialEnergyLagrangian_def a b lam t y dy ▸
    div_nonneg (by positivity) (mul_nonneg ht (Real.rpow_nonneg hy _))

private lemma unitDir_norm_eq_one {z : ℂ} (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hz)]

/-- Pointwise relation between `weightedCombinedEnergyDensity` of a radial mapping
`w ↦ (H ‖w‖ : ℂ) * (w / ‖w‖)` at `z ≠ 0` and `radialEnergyLagrangian`. -/
theorem weightedCombinedEnergyDensity_radial_eq_lagrangian_div (a b lam : ℝ) {H : ℝ → ℝ} {z : ℂ}
    (hz : z ≠ 0) (hHd : HasDerivAt H (deriv H ‖z‖) ‖z‖) (hHpos : 0 < H ‖z‖) :
    weightedCombinedEnergyDensity a b lam (fun w : ℂ ↦ (H ‖w‖ : ℂ) * (w / ‖w‖)) z =
      radialEnergyLagrangian a b lam ‖z‖ (H ‖z‖) (deriv H ‖z‖) / ‖z‖ := by
  rw [weightedCombinedEnergyDensity_apply, radialEnergyLagrangian_def,
    polarNormalDeriv_ofReal_norm_mul_div_norm hz hHd,
    polarTangentialDeriv_ofReal_norm_mul_div_norm hz hHd, norm_mul, unitDir_norm_eq_one hz, mul_one,
    norm_real, Real.norm_eq_abs, sq_abs, norm_mul, norm_mul, norm_I, one_mul,
    unitDir_norm_eq_one hz, mul_one, norm_real, Real.norm_eq_abs, sq_abs, norm_mul,
    unitDir_norm_eq_one hz, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
  field_simp [norm_ne_zero_iff.mpr hz, (Real.rpow_pos_of_pos hHpos (2 * lam)).ne']

private lemma continuousOn_radial_lagrangian_div (a b lam : ℝ) {r : ℝ} {H : ℝ → ℝ} (hr : 1 < r)
    (hH : ContDiffOn ℝ 1 H (Icc 1 r)) (hHpos : ∀ t ∈ Icc 1 r, 0 < H t) :
    ContinuousOn (fun t ↦ radialEnergyLagrangian a b lam t (H t) (derivWithin H (Icc 1 r) t) / t)
      (Icc 1 r) := by
  have hd_cont := hH.continuousOn_derivWithin (uniqueDiffOn_Icc hr) le_rfl
  have hH_rpow : ContinuousOn (fun t ↦ H t ^ (2 * lam)) (Icc 1 r) :=
    hH.continuousOn.rpow_const fun t ht ↦ Or.inl (hHpos t ht).ne'
  have hnum : ContinuousOn
      (fun t ↦ a ^ 2 * t ^ 2 * derivWithin H (Icc 1 r) t ^ 2 + b ^ 2 * H t ^ 2) (Icc 1 r) :=
    ((continuousOn_const.mul (continuousOn_id.pow 2)).mul (hd_cont.pow 2)).add
      (continuousOn_const.mul (hH.continuousOn.pow 2))
  have hlag : ContinuousOn
      (fun t ↦ radialEnergyLagrangian a b lam t (H t) (derivWithin H (Icc 1 r) t)) (Icc 1 r) := by
    simp_rw [radialEnergyLagrangian_def]
    exact hnum.div (continuousOn_id.mul hH_rpow) fun t ht ↦
      (mul_pos (zero_lt_one.trans_le ht.1) (Real.rpow_pos_of_pos (hHpos t ht) _)).ne'
  exact hlag.div continuousOn_id fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'

private lemma eqOn_radial_lagrangian_div (a b lam : ℝ) {r : ℝ} {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 H (Icc 1 r)) (hHpos : ∀ t ∈ Icc 1 r, 0 < H t) :
    EqOn (fun z : ℂ ↦
        radialEnergyLagrangian a b lam ‖z‖ (H ‖z‖) (derivWithin H (Icc 1 r) ‖z‖) / ‖z‖)
      (weightedCombinedEnergyDensity a b lam (fun w : ℂ ↦ (H ‖w‖ : ℂ) * (w / ‖w‖)))
      (openAnnulusZero 1 r) := fun z hz ↦ by
  have ht : ‖z‖ ∈ Ioo 1 r := mem_openAnnulusZero_iff.mp hz
  have hnhds : Icc 1 r ∈ 𝓝 ‖z‖ := Icc_mem_nhds ht.1 ht.2
  dsimp only
  rw [derivWithin_of_mem_nhds hnhds, weightedCombinedEnergyDensity_radial_eq_lagrangian_div a b lam
    (norm_pos_iff.mp (zero_lt_one.trans ht.1))
    ((hH.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
    (hHpos ‖z‖ (Ioo_subset_Icc_self ht))]

/-- Integrability of `weightedCombinedEnergyDensity` on `openAnnulusZero 1 r` (`1 < r`) for radial
mappings with `ContDiffOn ℝ 1 H (Icc 1 r)` and `0 < H` on `Icc 1 r`. -/
theorem integrableOn_weightedCombinedEnergyDensity_radial_map (a b lam : ℝ) {r : ℝ} {H : ℝ → ℝ}
    (hr : 1 < r) (hH : ContDiffOn ℝ 1 H (Icc 1 r)) (hHpos : ∀ t ∈ Icc 1 r, 0 < H t) :
    IntegrableOn (weightedCombinedEnergyDensity a b lam (fun z : ℂ ↦ (H ‖z‖ : ℂ) * (z / ‖z‖)))
      (openAnnulusZero 1 r) volume :=
  (integrableOn_openAnnulusZero_radial_of_continuousOn zero_le_one hr.le
    (continuousOn_radial_lagrangian_div a b lam hr hH hHpos)).congr_fun
    (eqOn_radial_lagrangian_div a b lam hH hHpos) (measurableSet_openAnnulusZero 1 r)

/-- Polar reduction of the 2D weighted combined energy for radial annulus mappings (`1 < r`). -/
theorem weightedCombinedEnergy_radial_map (a b lam : ℝ) {r : ℝ} {H : ℝ → ℝ} (hr : 1 < r)
    (hH : ContDiffOn ℝ 1 H (Icc 1 r)) (hHpos : ∀ t ∈ Icc 1 r, 0 < H t) :
    weightedCombinedEnergy a b lam r (fun z : ℂ ↦ (H ‖z‖ : ℂ) * (z / ‖z‖)) =
      2 * Real.pi * ∫ t in (1 : ℝ)..r, radialEnergyLagrangian a b lam t (H t) (deriv H t) := by
  rw [weightedCombinedEnergy_def, setIntegral_congr_fun (measurableSet_openAnnulusZero 1 r)
      (eqOn_radial_lagrangian_div a b lam hH hHpos).symm,
    setIntegral_openAnnulusZero_radial_of_continuousOn zero_le_one hr.le
      (continuousOn_radial_lagrangian_div a b lam hr hH hHpos)]
  congr 1; rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [mul_div_cancel₀ _ (zero_lt_one.trans ht.1).ne',
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-! ### 2. Variational derivatives and the radial Euler–Lagrange ODE -/

private lemma rpow_two_mul_splits {y : ℝ} (hy : 0 < y) (lam : ℝ) :
    y ^ (2 * lam) = y ^ (2 * lam - 1) * y ∧ y ^ (2 * lam + 1) = y ^ (2 * lam - 1) * y ^ 2 :=
  ⟨(by congr 1; ring : y ^ (2 * lam) = y ^ ((2 * lam - 1) + 1)).trans
      (by rw [Real.rpow_add hy, Real.rpow_one]),
    (by push_cast; congr 1; ring : y ^ (2 * lam + 1) = y ^ ((2 * lam - 1) + (2 : ℕ))).trans
      (by rw [Real.rpow_add hy, Real.rpow_natCast])⟩

/-- Partial derivative of `radialEnergyLagrangian a b lam t y dy` with respect to `y` (`t ≠ 0`,
`0 < y`). -/
theorem hasDerivAt_radialEnergyLagrangian_y (a b lam : ℝ) {t y : ℝ} (ht : t ≠ 0) (hy : 0 < y)
    (dy : ℝ) :
    HasDerivAt (fun u ↦ radialEnergyLagrangian a b lam t u dy)
      (-(2 * lam * a ^ 2 * t * dy ^ 2 / y ^ (2 * lam + 1)) -
        (2 * lam - 2) * b ^ 2 / (t * y ^ (2 * lam - 1))) y := by
  have hnum : HasDerivAt (fun u : ℝ ↦ a ^ 2 * t ^ 2 * dy ^ 2 + b ^ 2 * u ^ 2) (2 * b ^ 2 * y) y :=
    (((hasDerivAt_pow 2 y).const_mul (b ^ 2)).const_add (a ^ 2 * t ^ 2 * dy ^ 2)).congr_deriv
      (by ring)
  have hden : HasDerivAt (fun u : ℝ ↦ t * u ^ (2 * lam))
      (t * (1 * (2 * lam) * y ^ (2 * lam - 1))) y :=
    ((hasDerivAt_id y).rpow_const (p := 2 * lam) (Or.inl hy.ne')).const_mul t
  have hy_m1_pos : 0 < y ^ (2 * lam - 1) := Real.rpow_pos_of_pos hy _
  have hquot := hnum.div hden (mul_ne_zero ht (Real.rpow_pos_of_pos hy _).ne')
  change HasDerivAt (fun u ↦ radialEnergyLagrangian a b lam t u dy) _ y at hquot
  refine hquot.congr_deriv ?_; obtain ⟨hp0, hp1⟩ := rpow_two_mul_splits hy lam
  rw [hp0, hp1]; generalize y ^ (2 * lam - 1) = p at hy_m1_pos
  field_simp [ht, hy.ne', hy_m1_pos.ne']; ring

/-- Scalar `deriv` form of `hasDerivAt_radialEnergyLagrangian_y` for `t ≠ 0` and `0 < y`. -/
theorem deriv_radialEnergyLagrangian_y (a b lam : ℝ) {t y : ℝ} (ht : t ≠ 0) (hy : 0 < y)
    (dy : ℝ) :
    deriv (fun u ↦ radialEnergyLagrangian a b lam t u dy) y =
      -(2 * lam * a ^ 2 * t * dy ^ 2 / y ^ (2 * lam + 1)) -
        (2 * lam - 2) * b ^ 2 / (t * y ^ (2 * lam - 1)) :=
  (hasDerivAt_radialEnergyLagrangian_y a b lam ht hy dy).deriv

/-- Partial derivative of `radialEnergyLagrangian a b lam t y dy` with respect to `dy`. -/
theorem hasDerivAt_radialEnergyLagrangian_dy (a b lam t y dy : ℝ) :
    HasDerivAt (radialEnergyLagrangian a b lam t y) (2 * a ^ 2 * t * dy / y ^ (2 * lam)) dy := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [funext (radialEnergyLagrangian_zero_t a b lam y)]; simpa using hasDerivAt_const dy (0 : ℝ)
  · have hnum : HasDerivAt (fun w : ℝ ↦ a ^ 2 * t ^ 2 * w ^ 2 + b ^ 2 * y ^ 2)
        (2 * a ^ 2 * t ^ 2 * dy) dy :=
      (((hasDerivAt_pow 2 dy).const_mul (a ^ 2 * t ^ 2)).add_const (b ^ 2 * y ^ 2)).congr_deriv
        (by ring)
    have hdiv := hnum.div_const (t * y ^ (2 * lam))
    change HasDerivAt (radialEnergyLagrangian a b lam t y) _ dy at hdiv
    exact hdiv.congr_deriv (by
      rw [show 2 * a ^ 2 * t ^ 2 * dy = t * (2 * a ^ 2 * t * dy) by ring, mul_div_mul_left _ _ ht])

@[simp, grind =] theorem deriv_radialEnergyLagrangian_dy (a b lam t y dy : ℝ) :
    deriv (radialEnergyLagrangian a b lam t y) dy = 2 * a ^ 2 * t * dy / y ^ (2 * lam) :=
  (hasDerivAt_radialEnergyLagrangian_dy a b lam t y dy).deriv

/-- Total `t`-derivative of `s ↦ ∂_{dy} F(s, H s, deriv H s)` at `t`. -/
theorem hasDerivAt_partial_dy_radialEnergyLagrangian (a b lam : ℝ) {H : ℝ → ℝ} {t : ℝ}
    (hHt : 0 < H t) (hH₁ : DifferentiableAt ℝ H t) (hH₂ : DifferentiableAt ℝ (deriv H) t) :
    HasDerivAt (fun s ↦ deriv (radialEnergyLagrangian a b lam s (H s)) (deriv H s))
      (2 * a ^ 2 * deriv H t / H t ^ (2 * lam) + 2 * a ^ 2 * t * deriv (deriv H) t / H t ^ (2 * lam)
        - 4 * lam * a ^ 2 * t * deriv H t ^ 2 / H t ^ (2 * lam + 1)) t := by
  rw [show (fun s ↦ deriv (radialEnergyLagrangian a b lam s (H s)) (deriv H s)) =
      fun s ↦ 2 * a ^ 2 * s * deriv H s / H s ^ (2 * lam) from
    funext fun s ↦ deriv_radialEnergyLagrangian_dy a b lam s (H s) (deriv H s)]
  have hnum : HasDerivAt (fun s ↦ (2 * a ^ 2 * s) * deriv H s)
      ((2 * a ^ 2 * 1) * deriv H t + (2 * a ^ 2 * t) * deriv (deriv H) t) t :=
    ((hasDerivAt_id t).const_mul (2 * a ^ 2)).mul hH₂.hasDerivAt
  have hden : HasDerivAt (fun s ↦ H s ^ (2 * lam))
      (deriv H t * (2 * lam) * H t ^ (2 * lam - 1)) t :=
    hH₁.hasDerivAt.rpow_const (p := 2 * lam) (Or.inl hHt.ne')
  have hH_m1_pos : 0 < H t ^ (2 * lam - 1) := Real.rpow_pos_of_pos hHt _
  refine (hnum.div hden (Real.rpow_pos_of_pos hHt _).ne').congr_deriv ?_
  obtain ⟨hp0, hp1⟩ := rpow_two_mul_splits hHt lam
  rw [hp0, hp1]; generalize H t ^ (2 * lam - 1) = p at hH_m1_pos
  field_simp [hHt.ne', hH_m1_pos.ne']; ring

/-- Scalar `deriv` form of `hasDerivAt_partial_dy_radialEnergyLagrangian`. -/
theorem deriv_partial_dy_radialEnergyLagrangian (a b lam : ℝ) {H : ℝ → ℝ} {t : ℝ}
    (hHt : 0 < H t) (hH₁ : DifferentiableAt ℝ H t) (hH₂ : DifferentiableAt ℝ (deriv H) t) :
    deriv (fun s ↦ deriv (radialEnergyLagrangian a b lam s (H s)) (deriv H s)) t =
      2 * a ^ 2 * deriv H t / H t ^ (2 * lam) + 2 * a ^ 2 * t * deriv (deriv H) t / H t ^ (2 * lam)
        - 4 * lam * a ^ 2 * t * deriv H t ^ 2 / H t ^ (2 * lam + 1) :=
  (hasDerivAt_partial_dy_radialEnergyLagrangian a b lam hHt hH₁ hH₂).deriv

/-- Equivalence between the variational Euler–Lagrange equation and the expanded second-order
radial ODE for `0 < t`, `0 < H t`, `DifferentiableAt ℝ H t`, and
`DifferentiableAt ℝ (deriv H) t`. -/
theorem eulerLagrange_radialEnergyLagrangian_iff (a b lam : ℝ) {H : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hHt : 0 < H t) (hH₁ : DifferentiableAt ℝ H t)
    (hH₂ : DifferentiableAt ℝ (deriv H) t) :
    deriv (fun y ↦ radialEnergyLagrangian a b lam t y (deriv H t)) (H t) =
        deriv (fun s ↦ deriv (radialEnergyLagrangian a b lam s (H s)) (deriv H s)) t ↔
      a ^ 2 * t ^ 2 * H t * deriv (deriv H) t + a ^ 2 * t * H t * deriv H t +
          (lam - 1) * b ^ 2 * H t ^ 2 = lam * a ^ 2 * t ^ 2 * deriv H t ^ 2 := by
  rw [deriv_radialEnergyLagrangian_y a b lam ht.ne' hHt (deriv H t),
    deriv_partial_dy_radialEnergyLagrangian a b lam hHt hH₁ hH₂]
  have hH_m1_pos : 0 < H t ^ (2 * lam - 1) := Real.rpow_pos_of_pos hHt _
  obtain ⟨hp0, hp1⟩ := rpow_two_mul_splits hHt lam
  rw [hp0, hp1]; generalize H t ^ (2 * lam - 1) = p at hH_m1_pos
  set y := H t; set dy := deriv H t; set d2y := deriv (deriv H) t
  have hclear : t * p * y ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero ht.ne' hH_m1_pos.ne') (sq_pos_of_pos hHt).ne'
  have hlhs_eq : -(2 * lam * a ^ 2 * t * dy ^ 2 / (p * y ^ 2)) - (2 * lam - 2) * b ^ 2 / (t * p) =
      (-(2 * lam * a ^ 2 * t ^ 2 * dy ^ 2) - (2 * lam - 2) * b ^ 2 * y ^ 2) / (t * p * y ^ 2) := by
    field_simp [ht.ne', hH_m1_pos.ne', hHt.ne']
  have hrhs_eq : 2 * a ^ 2 * dy / (p * y) + 2 * a ^ 2 * t * d2y / (p * y) -
        4 * lam * a ^ 2 * t * dy ^ 2 / (p * y ^ 2) =
      (2 * a ^ 2 * t * y * dy + 2 * a ^ 2 * t ^ 2 * y * d2y - 4 * lam * a ^ 2 * t ^ 2 * dy ^ 2) /
        (t * p * y ^ 2) := by field_simp [ht.ne', hH_m1_pos.ne', hHt.ne']
  rw [hlhs_eq, hrhs_eq, div_left_inj₀ hclear]; constructor <;> intro h <;> linarith

/-! ### 3. Logarithmic substitution, first integral, and integral representation -/

/-- Unconditional first-derivative chain rule under `t = exp x`. -/
theorem deriv_comp_exp (H : ℝ → ℝ) (x : ℝ) :
    deriv (fun u ↦ H (Real.exp u)) x = deriv H (Real.exp x) * Real.exp x := by
  by_cases hH : DifferentiableAt ℝ H (Real.exp x)
  · exact (hH.hasDerivAt.comp x (Real.hasDerivAt_exp x)).deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun u ↦ H (Real.exp u)) x := fun hy ↦ hH <| by
      have hev : (fun s ↦ H (Real.exp (Real.log s))) =ᶠ[𝓝 (Real.exp x)] H := by
        filter_upwards [Ioi_mem_nhds (Real.exp_pos x)] with s hs; rw [Real.exp_log hs]
      have hcomp : DifferentiableAt ℝ (fun s ↦ H (Real.exp (Real.log s))) (Real.exp x) :=
        DifferentiableAt.comp (g := fun u ↦ H (Real.exp u)) (Real.exp x)
          (by rwa [Real.log_exp]) (Real.differentiableAt_log (Real.exp_pos x).ne')
      exact hcomp.congr_of_eventuallyEq hev.symm
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hH, zero_mul]

/-- Second-derivative identity under `t = exp x`. -/
theorem deriv_deriv_comp_exp {H : ℝ → ℝ} {x : ℝ}
    (hH₂ : DifferentiableAt ℝ (deriv H) (Real.exp x)) :
    deriv (deriv (fun u ↦ H (Real.exp u))) x =
      deriv (deriv H) (Real.exp x) * Real.exp x ^ 2 + deriv H (Real.exp x) * Real.exp x := by
  rw [funext (deriv_comp_exp H)]
  have hd : HasDerivAt (fun u ↦ deriv H (Real.exp u) * Real.exp u)
      ((deriv (deriv H) (Real.exp x) * Real.exp x) * Real.exp x +
        deriv H (Real.exp x) * Real.exp x) x :=
    (hH₂.hasDerivAt.comp x (Real.hasDerivAt_exp x)).mul (Real.hasDerivAt_exp x)
  exact hd.deriv.trans (by ring)

/-- Equivalence of the radial Euler–Lagrange ODE at `t = Real.exp x` with the autonomous
logarithmic ODE `a ^ 2 * y x * deriv (deriv y) x + (lam - 1) * b ^ 2 * y x ^ 2 =
lam * a ^ 2 * deriv y x ^ 2` for `y := fun u ↦ H (Real.exp u)`. -/
theorem eulerLagrange_comp_exp_iff (a b lam : ℝ) {H : ℝ → ℝ} {x : ℝ}
    (hH₂ : DifferentiableAt ℝ (deriv H) (Real.exp x)) :
    a ^ 2 * Real.exp x ^ 2 * H (Real.exp x) * deriv (deriv H) (Real.exp x) +
        a ^ 2 * Real.exp x * H (Real.exp x) * deriv H (Real.exp x) +
        (lam - 1) * b ^ 2 * H (Real.exp x) ^ 2 =
      lam * a ^ 2 * Real.exp x ^ 2 * deriv H (Real.exp x) ^ 2 ↔
    a ^ 2 * H (Real.exp x) * deriv (deriv (fun u ↦ H (Real.exp u))) x +
        (lam - 1) * b ^ 2 * H (Real.exp x) ^ 2 =
      lam * a ^ 2 * deriv (fun u ↦ H (Real.exp u)) x ^ 2 := by
  rw [deriv_comp_exp H x, deriv_deriv_comp_exp hH₂]
  constructor <;> intro h <;> linear_combination h

/-- Pointwise first-integral conservation identity: if `0 < y x`, `DifferentiableAt ℝ y x`,
`DifferentiableAt ℝ (deriv y) x`, and `y` satisfies the autonomous Euler–Lagrange ODE at `x`, then
`(a ^ 2 * deriv y u ^ 2 - b ^ 2 * y u ^ 2) / y u ^ (2 * lam)` has derivative `0` at `x`. -/
theorem hasDerivAt_eulerLagrange_firstIntegral (a b lam : ℝ) {y : ℝ → ℝ} {x : ℝ}
    (hy_pos : 0 < y x) (hy₁ : DifferentiableAt ℝ y x) (hy₂ : DifferentiableAt ℝ (deriv y) x)
    (hode : a ^ 2 * y x * deriv (deriv y) x + (lam - 1) * b ^ 2 * y x ^ 2 =
      lam * a ^ 2 * deriv y x ^ 2) :
    HasDerivAt (fun u ↦ (a ^ 2 * deriv y u ^ 2 - b ^ 2 * y u ^ 2) / y u ^ (2 * lam)) 0 x := by
  have hd_dy2 : HasDerivAt (fun u ↦ a ^ 2 * deriv y u ^ 2)
      (2 * a ^ 2 * deriv y x * deriv (deriv y) x) x :=
    (((hasDerivAt_pow 2 (deriv y x)).comp x hy₂.hasDerivAt).const_mul (a ^ 2)).congr_deriv (by ring)
  have hd_y2 : HasDerivAt (fun u ↦ b ^ 2 * y u ^ 2) (2 * b ^ 2 * y x * deriv y x) x :=
    (((hasDerivAt_pow 2 (y x)).comp x hy₁.hasDerivAt).const_mul (b ^ 2)).congr_deriv (by ring)
  have hden : HasDerivAt (fun u ↦ y u ^ (2 * lam))
      (deriv y x * (2 * lam) * y x ^ (2 * lam - 1)) x :=
    hy₁.hasDerivAt.rpow_const (p := 2 * lam) (Or.inl hy_pos.ne')
  have hquot := (hd_dy2.sub hd_y2).div hden (Real.rpow_pos_of_pos hy_pos _).ne'
  change HasDerivAt (fun u ↦ (a ^ 2 * deriv y u ^ 2 - b ^ 2 * y u ^ 2) / y u ^ (2 * lam)) _ x
    at hquot
  refine hquot.congr_deriv ?_; dsimp only [Pi.sub_apply]
  rw [show (2 * a ^ 2 * deriv y x * deriv (deriv y) x - 2 * b ^ 2 * y x * deriv y x) *
      y x ^ (2 * lam) - (a ^ 2 * deriv y x ^ 2 - b ^ 2 * y x ^ 2) *
      (deriv y x * (2 * lam) * y x ^ (2 * lam - 1)) = 0 by
    rw [(rpow_two_mul_splits hy_pos lam).1]
    linear_combination 2 * deriv y x * y x ^ (2 * lam - 1) * hode, zero_div]

/-- Interval form of the first-integral conservation law on `Ioo 0 (Real.log r)`. -/
theorem hasDerivAt_eulerLagrange_firstIntegral_Ioo (a b lam : ℝ) {r : ℝ} {y : ℝ → ℝ}
    (hy_pos : ∀ x ∈ Ioo 0 (Real.log r), 0 < y x)
    (hy₁ : ∀ x ∈ Ioo 0 (Real.log r), DifferentiableAt ℝ y x)
    (hy₂ : ∀ x ∈ Ioo 0 (Real.log r), DifferentiableAt ℝ (deriv y) x)
    (hode : ∀ x ∈ Ioo 0 (Real.log r), a ^ 2 * y x * deriv (deriv y) x +
      (lam - 1) * b ^ 2 * y x ^ 2 = lam * a ^ 2 * deriv y x ^ 2) :
    ∀ x ∈ Ioo 0 (Real.log r),
      HasDerivAt (fun u ↦ (a ^ 2 * deriv y u ^ 2 - b ^ 2 * y u ^ 2) / y u ^ (2 * lam)) 0 x :=
  fun x hx ↦ hasDerivAt_eulerLagrange_firstIntegral a b lam (hy_pos x hx) (hy₁ x hx) (hy₂ x hx)
    (hode x hx)

/-- Existence of the first-integral constant `alpha : ℝ` on `Ioo 0 (Real.log r)` (`1 < r`). -/
theorem exists_alpha_eulerLagrange_firstIntegral (a b lam : ℝ) {r : ℝ} {y : ℝ → ℝ} (hr : 1 < r)
    (hy_pos : ∀ x ∈ Ioo 0 (Real.log r), 0 < y x)
    (hy₁ : ∀ x ∈ Ioo 0 (Real.log r), DifferentiableAt ℝ y x)
    (hy₂ : ∀ x ∈ Ioo 0 (Real.log r), DifferentiableAt ℝ (deriv y) x)
    (hode : ∀ x ∈ Ioo 0 (Real.log r), a ^ 2 * y x * deriv (deriv y) x +
      (lam - 1) * b ^ 2 * y x ^ 2 = lam * a ^ 2 * deriv y x ^ 2) :
    ∃ alpha : ℝ, ∀ x ∈ Ioo 0 (Real.log r),
      a ^ 2 * deriv y x ^ 2 - b ^ 2 * y x ^ 2 = alpha * y x ^ (2 * lam) := by
  set Q : ℝ → ℝ := fun u ↦ (a ^ 2 * deriv y u ^ 2 - b ^ 2 * y u ^ 2) / y u ^ (2 * lam)
  have hQ_deriv := hasDerivAt_eulerLagrange_firstIntegral_Ioo a b lam hy_pos hy₁ hy₂ hode
  have hlog : 0 < Real.log r := Real.log_pos hr
  refine ⟨Q (Real.log r / 2), fun x hx ↦ (div_eq_iff
    (Real.rpow_pos_of_pos (hy_pos x hx) _).ne').mp <|
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hQ_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hQ_deriv u hu).deriv) hx ⟨half_pos hlog, half_lt_self hlog⟩⟩

/-- Radial `t`-variable first integral on `Ioo 1 r` (`1 < r`) for positive twice-differentiable
solutions `H` of the variational Euler–Lagrange equation. -/
theorem exists_alpha_radial_eulerLagrange_firstIntegral (a b lam : ℝ) {r : ℝ} {H : ℝ → ℝ}
    (hr : 1 < r) (hH_pos : ∀ t ∈ Ioo 1 r, 0 < H t)
    (hH₁ : ∀ t ∈ Ioo 1 r, DifferentiableAt ℝ H t)
    (hH₂ : ∀ t ∈ Ioo 1 r, DifferentiableAt ℝ (deriv H) t)
    (hEL : ∀ t ∈ Ioo 1 r,
      deriv (fun y ↦ radialEnergyLagrangian a b lam t y (deriv H t)) (H t) =
        deriv (fun s ↦ deriv (radialEnergyLagrangian a b lam s (H s)) (deriv H s)) t) :
    ∃ alpha : ℝ, ∀ t ∈ Ioo 1 r,
      a ^ 2 * t ^ 2 * deriv H t ^ 2 - b ^ 2 * H t ^ 2 = alpha * H t ^ (2 * lam) := by
  have hexp_mem : ∀ x ∈ Ioo 0 (Real.log r), Real.exp x ∈ Ioo 1 r := fun x hx ↦
    ⟨by simpa using Real.exp_lt_exp.mpr hx.1,
      by simpa [Real.exp_log (zero_lt_one.trans hr)] using Real.exp_lt_exp.mpr hx.2⟩
  set y : ℝ → ℝ := fun u ↦ H (Real.exp u)
  have hy₂ : ∀ x ∈ Ioo 0 (Real.log r), DifferentiableAt ℝ (deriv y) x := fun x hx ↦ by
    rw [funext (deriv_comp_exp H)]
    exact ((hH₂ _ (hexp_mem x hx)).comp x Real.differentiableAt_exp).mul Real.differentiableAt_exp
  obtain ⟨alpha, hα⟩ := exists_alpha_eulerLagrange_firstIntegral a b lam hr
    (fun x hx ↦ hH_pos _ (hexp_mem x hx))
    (fun x hx ↦ (hH₁ _ (hexp_mem x hx)).comp x Real.differentiableAt_exp) hy₂ fun x hx ↦
      (eulerLagrange_comp_exp_iff a b lam (hH₂ _ (hexp_mem x hx))).mp <|
        (eulerLagrange_radialEnergyLagrangian_iff a b lam (Real.exp_pos x)
          (hH_pos _ (hexp_mem x hx)) (hH₁ _ (hexp_mem x hx)) (hH₂ _ (hexp_mem x hx))).mp
          (hEL _ (hexp_mem x hx))
  refine ⟨alpha, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans ht.1
  have hspec := hα (Real.log t) ⟨Real.log_pos ht.1, Real.log_lt_log ht_pos ht.2⟩
  change a ^ 2 * deriv y (Real.log t) ^ 2 - b ^ 2 * H (Real.exp (Real.log t)) ^ 2 =
    alpha * H (Real.exp (Real.log t)) ^ (2 * lam) at hspec
  rw [deriv_comp_exp H (Real.log t), Real.exp_log ht_pos] at hspec; linear_combination hspec

/-- Logarithmic integral representation of solutions to the separated radial first-integral ODE. -/
theorem log_eq_integral_of_radial_firstIntegral (a b lam alpha : ℝ) {r t : ℝ} {H : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc 1 r)) (hH_diff : ∀ u ∈ Ioo 1 r, DifferentiableAt ℝ H u)
    (hH_pos : ∀ u ∈ Ioo 1 r, 0 < deriv H u) (hH1 : H 1 = 1) (ht : t ∈ Icc 1 r)
    (hode : ∀ u ∈ Ioo 1 r, a * u * deriv H u = √(alpha * H u ^ (2 * lam) + b ^ 2 * H u ^ 2))
    (hrad : ∀ s ∈ Icc 1 (H t), 0 < alpha * s ^ (2 * lam) + b ^ 2 * s ^ 2) :
    Real.log t = ∫ s in (1 : ℝ)..(H t), a / √(alpha * s ^ (2 * lam) + b ^ 2 * s ^ 2) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
  · rw [hH1, Real.log_one, intervalIntegral.integral_same]
  · have hr : 1 < r := ht_gt.trans_le ht.2
    have hmono : StrictMonoOn H (Icc 1 r) :=
      strictMonoOn_of_deriv_pos (convex_Icc 1 r) hH_cont (interior_Icc (a := 1) (b := r) ▸ hH_pos)
    have h1_lt_Ht : 1 < H t := hH1 ▸ hmono (left_mem_Icc.mpr hr.le) ht ht_gt
    set g : ℝ → ℝ := fun s ↦ a / √(alpha * s ^ (2 * lam) + b ^ 2 * s ^ 2)
    have hg_cont : ContinuousOn g (Icc 1 (H t)) := by
      have hs_rpow : ContinuousOn (fun s : ℝ ↦ s ^ (2 * lam)) (Icc 1 (H t)) :=
        continuousOn_id.rpow_const fun s hs ↦ Or.inl (zero_lt_one.trans_le hs.1).ne'
      exact continuousOn_const.div
        ((continuousOn_const.mul hs_rpow).add (continuousOn_const.mul (continuousOn_id.pow 2))).sqrt
        fun s hs ↦ (Real.sqrt_pos.mpr (hrad s hs)).ne'
    let g_ext : ℝ → ℝ := fun y ↦ g (max 1 (min (H t) y))
    have hg_ext_eq : ∀ y ∈ Icc 1 (H t), g_ext y = g y := fun y hy ↦ by
      dsimp only [g_ext]; rw [min_eq_right hy.2, max_eq_right hy.1]
    have hg_ext_cont : Continuous g_ext :=
      hg_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun y ↦ ⟨le_max_left _ _, max_le h1_lt_Ht.le (min_le_left _ _)⟩
    let Φ : ℝ → ℝ := fun y ↦ ∫ s in (1 : ℝ)..y, g_ext s
    have hΦ_deriv : ∀ y : ℝ, HasDerivAt Φ (g_ext y) y := fun y ↦
      (hg_ext_cont.integral_hasStrictDerivAt 1 y).hasDerivAt
    have hΦ_cont : Continuous Φ := Differentiable.continuous fun y ↦ (hΦ_deriv y).differentiableAt
    set Ψ : ℝ → ℝ := fun u ↦ Φ (H u) - Real.log u
    have hΨ_cont : ContinuousOn Ψ (Icc 1 t) :=
      (hΦ_cont.comp_continuousOn (hH_cont.mono (Icc_subset_Icc_right ht.2))).sub
        (Real.continuousOn_log.mono fun u hu ↦ (zero_lt_one.trans_le hu.1).ne')
    have hΨ_deriv : ∀ u ∈ Ioo 1 t, HasDerivAt Ψ 0 u := fun u hu ↦ by
      have hu_r : u ∈ Ioo 1 r := ⟨hu.1, hu.2.trans_le ht.2⟩
      have hu_cc : u ∈ Icc 1 r := Ioo_subset_Icc_self hu_r
      have hu_pos : 0 < u := zero_lt_one.trans hu.1
      have hHu_mem : H u ∈ Icc 1 (H t) :=
        ⟨hH1 ▸ hmono.monotoneOn (left_mem_Icc.mpr hr.le) hu_cc hu_cc.1,
          hmono.monotoneOn hu_cc ht hu.2.le⟩
      have hsub := ((hΦ_deriv (H u)).comp u (hH_diff u hu_r).hasDerivAt).sub
        (Real.hasDerivAt_log hu_pos.ne')
      change HasDerivAt Ψ _ u at hsub
      refine hsub.congr_deriv ?_
      rw [hg_ext_eq (H u) hHu_mem]; dsimp only [g]
      have hS_pos := Real.sqrt_pos.mpr (hrad (H u) hHu_mem)
      field_simp [hS_pos.ne', hu_pos.ne']; linarith [hode u hu_r]
    have hint0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_gt.le hΨ_cont hΨ_deriv
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint0
    have hΨ1 : Ψ 1 = 0 := by
      dsimp only [Ψ, Φ]; rw [hH1, intervalIntegral.integral_same, Real.log_one, sub_zero]
    have hΦ_Ht : Φ (H t) = Real.log t := by dsimp only [Ψ] at hint0; linarith
    rw [← hΦ_Ht]
    exact intervalIntegral.integral_congr fun s hs ↦ hg_ext_eq s (Set.uIcc_of_le h1_lt_Ht.le ▸ hs)

/-- Exponential-integral representation of solutions to the separated radial first-integral ODE. -/
theorem eq_exp_integral_of_radial_firstIntegral (a b lam alpha : ℝ) {r t : ℝ} {H : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc 1 r)) (hH_diff : ∀ u ∈ Ioo 1 r, DifferentiableAt ℝ H u)
    (hH_pos : ∀ u ∈ Ioo 1 r, 0 < deriv H u) (hH1 : H 1 = 1) (ht : t ∈ Icc 1 r)
    (hode : ∀ u ∈ Ioo 1 r, a * u * deriv H u = √(alpha * H u ^ (2 * lam) + b ^ 2 * H u ^ 2))
    (hrad : ∀ s ∈ Icc 1 (H t), 0 < alpha * s ^ (2 * lam) + b ^ 2 * s ^ 2) :
    t = Real.exp (∫ s in (1 : ℝ)..(H t), a / √(alpha * s ^ (2 * lam) + b ^ 2 * s ^ 2)) := by
  rw [← log_eq_integral_of_radial_firstIntegral a b lam alpha hH_cont hH_diff hH_pos hH1 ht hode
      hrad, Real.exp_log (zero_lt_one.trans_le ht.1)]

/-! ### 4. Euler–Lagrange verification and exact 2D energies of extremal mappings -/

private lemma differentiableAt_deriv_radialExtremalProfile {a b lam r R t : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) (ht : t ∈ Ioo 1 r) :
    DifferentiableAt ℝ
      (deriv (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R))) t := by
  set α := nitscheAlphaParam a b lam r R; set H := radialExtremalProfile a b lam α
  have ht_cc : t ∈ Icc 1 r := Ioo_subset_Icc_self ht
  have hHt_pos := radialExtremalProfile_pos ha hb hlam hr hR hN ht_cc
  have hHd := (hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN ht_cc).differentiableAt
  have hrad_diff : DifferentiableAt ℝ (fun u ↦ b ^ 2 + α * H u ^ (2 * lam - 2)) t :=
    (differentiableAt_const _).add
      ((hHd.rpow_const (p := 2 * lam - 2) (Or.inl hHt_pos.ne')).const_mul α)
  have hev : deriv H =ᶠ[𝓝 t] fun u ↦ H u / (a * u) * √(b ^ 2 + α * H u ^ (2 * lam - 2)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact (hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN (Ioo_subset_Icc_self hu)).deriv
  exact ((hHd.div (differentiableAt_id.const_mul a) (mul_pos ha (zero_lt_one.trans ht.1)).ne').mul
    (hrad_diff.sqrt (radialExtremalProfile_ode_radicand_pos ha hb hlam hr hR hN
      ht).ne')).congr_of_eventuallyEq hev

/-- On `Ioo 1 r`, `radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)` satisfies the
second-order radial Euler–Lagrange ODE. -/
theorem eulerLagrange_ode_radialExtremalProfile {a b lam r R t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R)
    (ht : t ∈ Ioo 1 r) :
    let H := radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)
    a ^ 2 * t ^ 2 * H t * deriv (deriv H) t + a ^ 2 * t * H t * deriv H t +
      (lam - 1) * b ^ 2 * H t ^ 2 = lam * a ^ 2 * t ^ 2 * deriv H t ^ 2 := by
  set α := nitscheAlphaParam a b lam r R; set H := radialExtremalProfile a b lam α; dsimp only
  have ht_cc : t ∈ Icc 1 r := Ioo_subset_Icc_self ht
  have ht_pos : 0 < t := zero_lt_one.trans ht.1
  have hHt_pos : 0 < H t := radialExtremalProfile_pos ha hb hlam hr hR hN ht_cc
  have hHd := hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN ht_cc
  have hH₂ := differentiableAt_deriv_radialExtremalProfile ha hb hlam hr hR hN ht
  have hfirst : ∀ u ∈ Icc 1 r,
      a ^ 2 * u ^ 2 * deriv H u ^ 2 - b ^ 2 * H u ^ 2 - α * H u ^ (2 * lam) = 0 := fun u hu ↦ by
    have hpow : H u ^ 2 * H u ^ (2 * lam - 2) = H u ^ (2 * lam) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (radialExtremalProfile_pos ha hb hlam hr hR hN hu)]
      congr 1; ring
    rw [(hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN hu).deriv, mul_pow, div_pow, mul_pow,
      Real.sq_sqrt (radialExtremalProfile_ode_radicand_nonneg ha hb hlam hr hR hN hu),
      show a ^ 2 * u ^ 2 * (H u ^ 2 / (a ^ 2 * u ^ 2) * (b ^ 2 + α * H u ^ (2 * lam - 2))) =
        H u ^ 2 * (b ^ 2 + α * H u ^ (2 * lam - 2)) by
          field_simp [ha.ne', (zero_lt_one.trans_le hu.1).ne']]
    linear_combination α * hpow
  set Φ : ℝ → ℝ := fun u ↦ a ^ 2 * u ^ 2 * deriv H u ^ 2 - b ^ 2 * H u ^ 2 - α * H u ^ (2 * lam)
  have hΦ_zero : HasDerivAt Φ 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu; exact hfirst u (Ioo_subset_Icc_self hu)
  have ht2 : HasDerivAt (fun u : ℝ ↦ a ^ 2 * u ^ 2) (2 * a ^ 2 * t) t :=
    ((hasDerivAt_pow 2 t).const_mul (a ^ 2)).congr_deriv (by ring)
  have hdy2 : HasDerivAt (fun u : ℝ ↦ deriv H u ^ 2) (2 * deriv H t * deriv (deriv H) t) t :=
    ((hasDerivAt_pow 2 (deriv H t)).comp t hH₂.hasDerivAt).congr_deriv (by ring)
  have hΦ_d2 : HasDerivAt (fun u ↦ b ^ 2 * H u ^ 2) (2 * b ^ 2 * H t * deriv H t) t :=
    (((hasDerivAt_pow 2 (H t)).comp t hHd.differentiableAt.hasDerivAt).const_mul
      (b ^ 2)).congr_deriv (by ring)
  have hΦ_d3 : HasDerivAt (fun u ↦ α * H u ^ (2 * lam))
      (α * (deriv H t * (2 * lam) * H t ^ (2 * lam - 1))) t :=
    (hHd.differentiableAt.hasDerivAt.rpow_const (p := 2 * lam) (Or.inl hHt_pos.ne')).const_mul α
  have hΦ_eq0 : ((2 * a ^ 2 * t) * deriv H t ^ 2 +
        (a ^ 2 * t ^ 2) * (2 * deriv H t * deriv (deriv H) t)) -
      2 * b ^ 2 * H t * deriv H t - α * (deriv H t * (2 * lam) * H t ^ (2 * lam - 1)) = 0 :=
    (((ht2.mul hdy2).sub hΦ_d2).sub hΦ_d3).unique hΦ_zero
  have hd_pos : 0 < deriv H t := hHd.deriv ▸ mul_pos (div_pos hHt_pos (mul_pos ha ht_pos))
    (Real.sqrt_pos.mpr (radialExtremalProfile_ode_radicand_pos ha hb hlam hr hR hN ht))
  have hprod0 : deriv H t * (2 * (a ^ 2 * t ^ 2 * H t * deriv (deriv H) t +
      a ^ 2 * t * H t * deriv H t + (lam - 1) * b ^ 2 * H t ^ 2 -
      lam * a ^ 2 * t ^ 2 * deriv H t ^ 2)) = 0 := by
    linear_combination H t * hΦ_eq0 - 2 * lam * deriv H t * hfirst t ht_cc +
      2 * lam * α * deriv H t * (rpow_two_mul_splits hHt_pos lam).1.symm
  exact (mul_eq_zero.mp hprod0).elim (fun hd0 ↦ absurd hd0 hd_pos.ne') fun h0 ↦ by linarith

/-- On `Ioo 1 r`, `radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)` satisfies the
variational Euler–Lagrange equation for `radialEnergyLagrangian`. -/
theorem eulerLagrange_radialEnergyLagrangian_radialExtremalProfile {a b lam r R t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) (ht : t ∈ Ioo 1 r) :
    let H := radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)
    deriv (fun y ↦ radialEnergyLagrangian a b lam t y (deriv H t)) (H t) =
      deriv (fun s ↦ deriv (radialEnergyLagrangian a b lam s (H s)) (deriv H s)) t := by
  have ht_cc : t ∈ Icc 1 r := Ioo_subset_Icc_self ht
  exact (eulerLagrange_radialEnergyLagrangian_iff a b lam (zero_lt_one.trans ht.1)
    (radialExtremalProfile_pos ha hb hlam hr hR hN ht_cc)
    (hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN ht_cc).differentiableAt
    (differentiableAt_deriv_radialExtremalProfile ha hb hlam hr hR hN ht)).mpr
    (eulerLagrange_ode_radialExtremalProfile ha hb hlam hr hR hN ht)

private lemma hasDerivAt_deriv_logPowerProfile {r R t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (logPowerProfile r R))
      ((Real.log R / Real.log r) * (Real.log R / Real.log r - 1) *
        t ^ (Real.log R / Real.log r - 2)) t := by
  set c := Real.log R / Real.log r
  have hev : deriv (logPowerProfile r R) =ᶠ[𝓝 t] fun u ↦ c * u ^ (c - 1) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact (hasDerivAt_logPowerProfile (r := r) (R := R) hu).deriv
  have hd : HasDerivAt (fun u : ℝ ↦ c * u ^ (c - 1))
      (c * (1 * (c - 1) * t ^ (c - 1 - 1))) t :=
    ((hasDerivAt_id t).rpow_const (p := c - 1) (Or.inl ht.ne')).const_mul c
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show c - 1 - 1 = c - 2 by ring]; ring

/-- For `t > 0`, `logPowerProfile r R` satisfies the `lam = 1` radial Euler–Lagrange ODE. -/
theorem eulerLagrange_ode_logPowerProfile (a b r R : ℝ) {t : ℝ} (ht : 0 < t) :
    let H := logPowerProfile r R
    a ^ 2 * t ^ 2 * H t * deriv (deriv H) t + a ^ 2 * t * H t * deriv H t +
      ((1 : ℝ) - 1) * b ^ 2 * H t ^ 2 = (1 : ℝ) * a ^ 2 * t ^ 2 * deriv H t ^ 2 := by
  dsimp only; set c := Real.log R / Real.log r
  rw [(hasDerivAt_logPowerProfile (r := r) (R := R) ht).deriv,
    (hasDerivAt_deriv_logPowerProfile (r := r) (R := R) ht).deriv, logPowerProfile_def]
  have hp1 : t ^ c * t ^ (c - 2) = (t ^ (c - 1)) ^ 2 := by
    rw [← Real.rpow_add ht, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring
  have hp2 : t ^ c * t ^ (c - 1) = t * (t ^ (c - 1)) ^ 2 := by
    calc t ^ c * t ^ (c - 1) = t ^ (1 + (c - 1) * (2 : ℕ)) := by
          rw [← Real.rpow_add ht]; push_cast; congr 1; ring
      _ = t * (t ^ (c - 1)) ^ 2 := by
          rw [Real.rpow_add ht, Real.rpow_one, Real.rpow_mul ht.le, Real.rpow_natCast]
  linear_combination a ^ 2 * t ^ 2 * c * (c - 1) * hp1 + a ^ 2 * t * c * hp2

/-- For `t > 0`, `logPowerProfile r R` satisfies the variational Euler–Lagrange equation for
`radialEnergyLagrangian a b 1`. -/
theorem eulerLagrange_radialEnergyLagrangian_logPowerProfile (a b r R : ℝ) {t : ℝ} (ht : 0 < t) :
    let H := logPowerProfile r R
    deriv (fun y ↦ radialEnergyLagrangian a b 1 t y (deriv H t)) (H t) =
      deriv (fun s ↦ deriv (radialEnergyLagrangian a b 1 s (H s)) (deriv H s)) t :=
  (eulerLagrange_radialEnergyLagrangian_iff a b 1 ht (logPowerProfile_pos ht)
    (hasDerivAt_logPowerProfile ht).differentiableAt
    (hasDerivAt_deriv_logPowerProfile ht).differentiableAt).mpr
    (eulerLagrange_ode_logPowerProfile a b r R ht)

/-- Exact 2D weighted combined energy evaluation for `radialExtremal a b lam r R` (`lam ≠ 1`) under
`SatisfiesNitsche a b lam r R`. -/
theorem weightedCombinedEnergy_radialExtremal {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    weightedCombinedEnergy a b lam r (radialExtremal a b lam r R) =
      (2 * Real.pi * a * b / (lam - 1)) * (√(1 + nitscheAlphaParam a b lam r R / b ^ 2) -
        R ^ (1 - lam) * √(R ^ (2 - 2 * lam) + nitscheAlphaParam a b lam r R / b ^ 2)) := by
  rw [funext (radialExtremal_eq a b lam r R), weightedCombinedEnergy_radial_map a b lam hr
    (contDiffOn_radialExtremalProfile (n := 1) ha hb hlam hr hR hN)
    (fun _ ht ↦ radialExtremalProfile_pos ha hb hlam hr hR hN ht)]
  simp_rw [radialEnergyLagrangian_def]
  exact integral_radialExtremalProfile_energy ha hb hlam hr hR hN

/-- Extended-nonnegative (`ℝ≥0∞`) weighted combined energy of `radialExtremal a b lam r R`. -/
theorem weightedCombinedEnergyENNReal_radialExtremal {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    weightedCombinedEnergyENNReal a b lam r (radialExtremal a b lam r R) =
      ENNReal.ofReal ((2 * Real.pi * a * b / (lam - 1)) *
        (√(1 + nitscheAlphaParam a b lam r R / b ^ 2) -
          R ^ (1 - lam) * √(R ^ (2 - 2 * lam) + nitscheAlphaParam a b lam r R / b ^ 2))) := by
  rw [← ofReal_weightedCombinedEnergy_eq
      (integrableOn_weightedCombinedEnergyDensity_radialExtremal ha hb hlam hr hR hN),
    weightedCombinedEnergy_radialExtremal ha hb hlam hr hR hN]

/-- Finiteness (`< ⊤`) of `weightedCombinedEnergyENNReal` for `radialExtremal a b lam r R`. -/
theorem weightedCombinedEnergyENNReal_radialExtremal_lt_top {a b lam r R : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    weightedCombinedEnergyENNReal a b lam r (radialExtremal a b lam r R) < ⊤ :=
  weightedCombinedEnergyENNReal_radialExtremal ha hb hlam hr hR hN ▸ ENNReal.ofReal_lt_top

/-- Exact 2D weighted combined energy evaluation at `lam = 1` for `logPowerExtremal r R`. -/
theorem weightedCombinedEnergy_logPowerExtremal (a b : ℝ) {r R : ℝ} (hr : 1 < r) (hR : 1 < R) :
    weightedCombinedEnergy a b 1 r (logPowerExtremal r R) = 2 * Real.pi * Real.log R *
      (a ^ 2 * (Real.log R / Real.log r) + b ^ 2 * (Real.log r / Real.log R)) := by
  rw [funext (logPowerExtremal_def r R),
    weightedCombinedEnergy_radial_map a b 1 hr (contDiffOn_logPowerProfile (n := 1))
      (fun _ ht ↦ logPowerProfile_pos (zero_lt_one.trans_le ht.1))]
  have hcongr : (∫ t in (1 : ℝ)..r, radialEnergyLagrangian a b 1 t (logPowerProfile r R t)
      (deriv (logPowerProfile r R) t)) = ∫ t in (1 : ℝ)..r,
      (a ^ 2 * t ^ 2 * deriv (logPowerProfile r R) t ^ 2 + b ^ 2 * logPowerProfile r R t ^ 2) /
        (t * logPowerProfile r R t ^ 2) := intervalIntegral.integral_congr fun t _ ↦ by
    rw [radialEnergyLagrangian_def, mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl,
      Real.rpow_natCast]
  rw [hcongr]; exact integral_logPowerProfile_energy a b hr hR

/-- Extended-nonnegative (`ℝ≥0∞`) weighted combined energy at `lam = 1` for
`logPowerExtremal r R`. -/
theorem weightedCombinedEnergyENNReal_logPowerExtremal (a b : ℝ) {r R : ℝ} (hr : 1 < r)
    (hR : 1 < R) :
    weightedCombinedEnergyENNReal a b 1 r (logPowerExtremal r R) =
      ENNReal.ofReal (2 * Real.pi * Real.log R *
        (a ^ 2 * (Real.log R / Real.log r) + b ^ 2 * (Real.log r / Real.log R))) := by
  rw [← ofReal_weightedCombinedEnergy_eq
      (integrableOn_weightedCombinedEnergyDensity_logPowerExtremal a b 1 hr),
    weightedCombinedEnergy_logPowerExtremal a b hr hR]

/-- Finiteness (`< ⊤`) of `weightedCombinedEnergyENNReal` for `logPowerExtremal r R` (`1 < r`). -/
theorem weightedCombinedEnergyENNReal_logPowerExtremal_lt_top (a b lam : ℝ) {r R : ℝ} (hr : 1 < r) :
    weightedCombinedEnergyENNReal a b lam r (logPowerExtremal r R) < ⊤ :=
  ofReal_weightedCombinedEnergy_eq
    (integrableOn_weightedCombinedEnergyDensity_logPowerExtremal a b lam hr) ▸ ENNReal.ofReal_lt_top

end Papers.arxiv_2401_09948
