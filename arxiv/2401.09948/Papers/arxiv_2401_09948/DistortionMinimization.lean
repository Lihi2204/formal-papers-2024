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

public import Papers.arxiv_2401_09948.EulerLagrange

import PaperLib.Analysis.Complex.PlanarPolar.Integral

/-!
# Energy–Distortion Duality and Inverse Extremal Annulus Mappings

This module formalizes Section 4 of Xiaogao Feng, Ruyue Tang, and Ting Peng,
*The extremal problem for weighted combined energy and the generalization of Nitsche inequality*
(`arXiv:2401.09948`, staged source 2024-01-18): germ and open-annulus congruence for energy and
distortion, change-of-variables duality between `𝔼_λ[f]` and `𝕂_λ[h]` under inversion, the inverse
extremal radial mappings `f*_λ = (h*_λ)⁻¹` and `f*_1 = (h*_1)⁻¹` with their admissibility,
integrability, and exact distortions, and rotation/inversion equivalences for extremal distortion.

## Main declarations

* `Papers.arxiv_2401_09948.eventuallyEq_complexJacobian`,
`Papers.arxiv_2401_09948.eventuallyEq_normGradNormSq`,
  `Papers.arxiv_2401_09948.eventuallyEq_targetAngularGradSq`,
  `Papers.arxiv_2401_09948.eventuallyEq_weightedCombinedEnergyDensity`,
  `Papers.arxiv_2401_09948.eventuallyEq_weightedCombinedDistortionDensity`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergy_congr`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortion_congr`,
  `Papers.arxiv_2401_09948.IsAnnulusHomeo.eqOn_invFunOn_invFunOn`,
  `Papers.arxiv_2401_09948.IsAnnulusHomeo.congr`,
  `Papers.arxiv_2401_09948.IsAnnulusDiffeo.congr`: germ invariance, open-annulus
  congruence, and double inversion on `closedAnnulusZero`.
* `Papers.arxiv_2401_09948.weightedCombinedEnergyDensity_invFunOn_mul_complexJacobian`,
  `Papers.arxiv_2401_09948.integrableOn_weightedCombinedDistortionDensity_iff_invFunOn`,
  `weightedCombinedEnergyENNReal_invFunOn_eq_weightedCombinedDistortionENNReal`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergy_invFunOn_eq_weightedCombinedDistortion`,
  `weightedCombinedDistortionENNReal_invFunOn_eq_weightedCombinedEnergyENNReal`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortion_invFunOn_eq_weightedCombinedEnergy`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergy_eq_weightedCombinedDistortion_of_leftInvOn`:
  pointwise, integrability, `ℝ≥0∞`, and `ℝ` duality between weighted combined energy and
  distortion.
* `Papers.arxiv_2401_09948.invRadialExtremal`,
  `Papers.arxiv_2401_09948.isAnnulusDiffeo_invRadialExtremal`,
  `Papers.arxiv_2401_09948.invRadialExtremal_eq_radial`,
  `Papers.arxiv_2401_09948.integrableOn_weightedCombinedDistortionDensity_invRadialExtremal`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortion_invRadialExtremal`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortionENNReal_invRadialExtremal`: `f*_λ =
  (h*_λ)⁻¹` (`λ ≠ 1`) and
  its exact distortion under `Papers.arxiv_2401_09948.SatisfiesNitsche`.
* `Papers.arxiv_2401_09948.invLogPowerExtremal`,
  `Papers.arxiv_2401_09948.eqOn_invLogPowerExtremal_logPowerExtremal`,
  `Papers.arxiv_2401_09948.isAnnulusDiffeo_invLogPowerExtremal`,
  `Papers.arxiv_2401_09948.integrableOn_weightedCombinedDistortionDensity_invLogPowerExtremal`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortion_invLogPowerExtremal`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortion_logPowerExtremal`: `f*_1 = (h*_1)⁻¹` (`λ =
  1`), agreement
  with `Papers.arxiv_2401_09948.logPowerExtremal R r`, and exact distortion.
* `Papers.arxiv_2401_09948.radialExtremal_mul_exp`,
  `Papers.arxiv_2401_09948.logPowerExtremal_mul_exp`,
  `Papers.arxiv_2401_09948.invRadialExtremal_mul_exp`,
  `Papers.arxiv_2401_09948.invFunOn_eq_rotate_radialExtremal_iff`,
  `Papers.arxiv_2401_09948.invFunOn_eq_rotate_logPowerExtremal_iff`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortion_invRadialExtremal_le_iff`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortion_invLogPowerExtremal_le_iff`: rotation
  equivariance and
  inversion equivalences for extremal distortion minimization and uniqueness up to rotation.

## Source correspondence

* Equations `(4.1)`–`(4.3)` and Lemma 4.1 (`main.tex`, Section 4):
  `Papers.arxiv_2401_09948.weightedCombinedEnergyDensity_invFunOn_mul_complexJacobian`,
  `Papers.arxiv_2401_09948.integrableOn_weightedCombinedDistortionDensity_iff_invFunOn`,
  `weightedCombinedEnergyENNReal_invFunOn_eq_weightedCombinedDistortionENNReal`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergy_invFunOn_eq_weightedCombinedDistortion`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergy_eq_weightedCombinedDistortion_of_leftInvOn`.
* Inverse extremal mappings and reduction for Theorem 4.2 (`main.tex`, Section 4):
  `Papers.arxiv_2401_09948.invRadialExtremal`, `Papers.arxiv_2401_09948.invLogPowerExtremal`,
  `Papers.arxiv_2401_09948.isAnnulusDiffeo_invRadialExtremal`,
  `Papers.arxiv_2401_09948.isAnnulusDiffeo_invLogPowerExtremal`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortion_invRadialExtremal`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortion_invLogPowerExtremal`,
  `Papers.arxiv_2401_09948.invFunOn_eq_rotate_radialExtremal_iff`,
  `Papers.arxiv_2401_09948.invFunOn_eq_rotate_logPowerExtremal_iff`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortion_invRadialExtremal_le_iff`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortion_invLogPowerExtremal_le_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Real Topology

namespace Papers.arxiv_2401_09948

open Complex PaperLib.Complex

/-! ### 1. Germ invariance, open-annulus congruence, and double inversion -/

section GermAndCongr

private lemma unitDir_norm_eq_one {z : ℂ} (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hz)]
private lemma ne_zero_of_mem_closedAnnulusZero_one {r : ℝ} {z : ℂ}
    (hz : z ∈ closedAnnulusZero 1 r) : z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (mem_closedAnnulusZero_iff.mp hz).1)
private lemma sphere_one_subset_closedAnnulusZero {r : ℝ} (hr : 1 ≤ r) :
    sphere (0 : ℂ) 1 ⊆ closedAnnulusZero 1 r := fun _ hz ↦
  mem_closedAnnulusZero_iff.mpr
    ⟨(mem_sphere_zero_iff_norm.mp hz).ge, (mem_sphere_zero_iff_norm.mp hz).le.trans hr⟩
private lemma sphere_outer_subset_closedAnnulusZero {r : ℝ} (hr : 1 ≤ r) :
    sphere (0 : ℂ) r ⊆ closedAnnulusZero 1 r := fun _ hz ↦
  mem_closedAnnulusZero_iff.mpr
    ⟨hr.trans (mem_sphere_zero_iff_norm.mp hz).ge, (mem_sphere_zero_iff_norm.mp hz).le⟩
private lemma eqOn_invFunOn_of_bijOn_congr {K L : Set ℂ} {h₁ h₂ : ℂ → ℂ}
    (hbij : BijOn h₁ K L) (heq : EqOn h₁ h₂ K) : EqOn (invFunOn h₁ K) (invFunOn h₂ K) L :=
  fun _ hw ↦ (hbij.congr heq).injOn (hbij.surjOn.mapsTo_invFunOn hw)
    ((hbij.congr heq).surjOn.mapsTo_invFunOn hw)
    ((heq (hbij.surjOn.mapsTo_invFunOn hw)).symm.trans
      ((hbij.invOn_invFunOn.2 hw).trans ((hbij.congr heq).invOn_invFunOn.2 hw).symm))

/-- Germ invariance of `Complex.complexJacobian`. -/
theorem eventuallyEq_complexJacobian {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    complexJacobian f₁ z = complexJacobian f₂ z := by
  rw [complexJacobian_apply, complexJacobian_apply, h.planarWirtingerDeriv,
    h.planarWirtingerDerivBar]
/-- Germ invariance of `Complex.normGradNormSq`. -/
theorem eventuallyEq_normGradNormSq {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    normGradNormSq f₁ z = normGradNormSq f₂ z := by
  rw [normGradNormSq_apply, normGradNormSq_apply, h.eq_of_nhds, h.fderiv_eq]
/-- Germ invariance of `Complex.targetAngularGradSq`. -/
theorem eventuallyEq_targetAngularGradSq {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h : f₁ =ᶠ[𝓝 z] f₂) : targetAngularGradSq f₁ z = targetAngularGradSq f₂ z := by
  rw [targetAngularGradSq_apply, targetAngularGradSq_apply, h.eq_of_nhds, h.fderiv_eq]
/-- Germ invariance of `Papers.arxiv_2401_09948.weightedCombinedEnergyDensity`. -/
theorem eventuallyEq_weightedCombinedEnergyDensity (a b lam : ℝ) {f₁ f₂ : ℂ → ℂ}
    {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    weightedCombinedEnergyDensity a b lam f₁ z = weightedCombinedEnergyDensity a b lam f₂ z := by
  rw [weightedCombinedEnergyDensity_apply, weightedCombinedEnergyDensity_apply,
    h.polarNormalDeriv, h.polarTangentialDeriv, h.eq_of_nhds]
/-- Germ invariance of `Papers.arxiv_2401_09948.weightedCombinedDistortionDensity`. -/
theorem eventuallyEq_weightedCombinedDistortionDensity (a b lam : ℝ)
    {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    weightedCombinedDistortionDensity a b lam f₁ z =
      weightedCombinedDistortionDensity a b lam f₂ z := by
  rw [weightedCombinedDistortionDensity_apply, weightedCombinedDistortionDensity_apply,
    eventuallyEq_targetAngularGradSq h, eventuallyEq_normGradNormSq h,
    eventuallyEq_complexJacobian h]

/-- Open-annulus pointwise congruence for `weightedCombinedEnergyDensity`. -/
theorem eqOn_weightedCombinedEnergyDensity_of_eqOn (a b lam : ℝ) {r : ℝ} {f₁ f₂ : ℂ → ℂ}
    (h : EqOn f₁ f₂ (openAnnulusZero 1 r)) :
    EqOn (weightedCombinedEnergyDensity a b lam f₁)
      (weightedCombinedEnergyDensity a b lam f₂) (openAnnulusZero 1 r) := fun _ hz ↦
  eventuallyEq_weightedCombinedEnergyDensity a b lam
    (eventuallyEq_of_mem ((isOpen_openAnnulusZero 1 r).mem_nhds hz) h)
/-- Open-annulus pointwise congruence for `weightedCombinedDistortionDensity`. -/
theorem eqOn_weightedCombinedDistortionDensity_of_eqOn (a b lam : ℝ) {r : ℝ} {f₁ f₂ : ℂ → ℂ}
    (h : EqOn f₁ f₂ (openAnnulusZero 1 r)) :
    EqOn (weightedCombinedDistortionDensity a b lam f₁)
      (weightedCombinedDistortionDensity a b lam f₂) (openAnnulusZero 1 r) := fun _ hz ↦
  eventuallyEq_weightedCombinedDistortionDensity a b lam
    (eventuallyEq_of_mem ((isOpen_openAnnulusZero 1 r).mem_nhds hz) h)
/-- Open-annulus congruence for `IntegrableOn` of `weightedCombinedEnergyDensity`. -/
theorem integrableOn_weightedCombinedEnergyDensity_congr (a b lam : ℝ) {r : ℝ} {f₁ f₂ : ℂ → ℂ}
    (h : EqOn f₁ f₂ (openAnnulusZero 1 r)) :
    IntegrableOn (weightedCombinedEnergyDensity a b lam f₁) (openAnnulusZero 1 r) volume ↔
      IntegrableOn (weightedCombinedEnergyDensity a b lam f₂) (openAnnulusZero 1 r) volume :=
  integrableOn_congr_fun (eqOn_weightedCombinedEnergyDensity_of_eqOn a b lam h)
    (measurableSet_openAnnulusZero 1 r)
/-- Open-annulus congruence for `IntegrableOn` of `weightedCombinedDistortionDensity`. -/
theorem integrableOn_weightedCombinedDistortionDensity_congr (a b lam : ℝ) {r : ℝ}
    {f₁ f₂ : ℂ → ℂ} (h : EqOn f₁ f₂ (openAnnulusZero 1 r)) :
    IntegrableOn (weightedCombinedDistortionDensity a b lam f₁) (openAnnulusZero 1 r) volume ↔
      IntegrableOn (weightedCombinedDistortionDensity a b lam f₂) (openAnnulusZero 1 r) volume :=
  integrableOn_congr_fun (eqOn_weightedCombinedDistortionDensity_of_eqOn a b lam h)
    (measurableSet_openAnnulusZero 1 r)
/-- Open-annulus congruence for `weightedCombinedEnergy`. -/
theorem weightedCombinedEnergy_congr (a b lam : ℝ) {r : ℝ} {f₁ f₂ : ℂ → ℂ}
    (h : EqOn f₁ f₂ (openAnnulusZero 1 r)) :
    weightedCombinedEnergy a b lam r f₁ = weightedCombinedEnergy a b lam r f₂ := by
  rw [weightedCombinedEnergy_def, weightedCombinedEnergy_def]
  exact setIntegral_congr_fun (measurableSet_openAnnulusZero 1 r)
    (eqOn_weightedCombinedEnergyDensity_of_eqOn a b lam h)
/-- Open-annulus congruence for `weightedCombinedEnergyENNReal`. -/
theorem weightedCombinedEnergyENNReal_congr (a b lam : ℝ) {r : ℝ} {f₁ f₂ : ℂ → ℂ}
    (h : EqOn f₁ f₂ (openAnnulusZero 1 r)) :
    weightedCombinedEnergyENNReal a b lam r f₁ = weightedCombinedEnergyENNReal a b lam r f₂ := by
  rw [weightedCombinedEnergyENNReal_def, weightedCombinedEnergyENNReal_def]
  exact setLIntegral_congr_fun (measurableSet_openAnnulusZero 1 r) fun _ hz ↦
    congrArg ENNReal.ofReal (eqOn_weightedCombinedEnergyDensity_of_eqOn a b lam h hz)
/-- Open-annulus congruence for `weightedCombinedDistortion`. -/
theorem weightedCombinedDistortion_congr (a b lam : ℝ) {r : ℝ} {f₁ f₂ : ℂ → ℂ}
    (h : EqOn f₁ f₂ (openAnnulusZero 1 r)) :
    weightedCombinedDistortion a b lam r f₁ = weightedCombinedDistortion a b lam r f₂ := by
  rw [weightedCombinedDistortion_def, weightedCombinedDistortion_def]
  exact setIntegral_congr_fun (measurableSet_openAnnulusZero 1 r)
    (eqOn_weightedCombinedDistortionDensity_of_eqOn a b lam h)
/-- Open-annulus congruence for `weightedCombinedDistortionENNReal`. -/
theorem weightedCombinedDistortionENNReal_congr (a b lam : ℝ) {r : ℝ} {f₁ f₂ : ℂ → ℂ}
    (h : EqOn f₁ f₂ (openAnnulusZero 1 r)) :
    weightedCombinedDistortionENNReal a b lam r f₁ =
      weightedCombinedDistortionENNReal a b lam r f₂ := by
  rw [weightedCombinedDistortionENNReal_def, weightedCombinedDistortionENNReal_def]
  exact setLIntegral_congr_fun (measurableSet_openAnnulusZero 1 r) fun _ hz ↦
    congrArg ENNReal.ofReal (eqOn_weightedCombinedDistortionDensity_of_eqOn a b lam h hz)

/-- Double-inversion identity on `closedAnnulusZero 1 r₁` for `IsAnnulusHomeo r₁ r₂ h`. -/
theorem IsAnnulusHomeo.eqOn_invFunOn_invFunOn {r₁ r₂ : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r₁ r₂ h) :
    EqOn (invFunOn (invFunOn h (closedAnnulusZero 1 r₁)) (closedAnnulusZero 1 r₂)) h
      (closedAnnulusZero 1 r₁) := fun z hz ↦ by
  have hinv_hz := hh.bijOn_closedAnnulusZero.invOn_invFunOn.1 hz
  calc invFunOn (invFunOn h (closedAnnulusZero 1 r₁)) (closedAnnulusZero 1 r₂) z
      = invFunOn (invFunOn h (closedAnnulusZero 1 r₁)) (closedAnnulusZero 1 r₂)
          (invFunOn h (closedAnnulusZero 1 r₁) (h z)) := by rw [hinv_hz]
    _ = h z :=
        hh.bijOn_invFunOn_closedAnnulusZero.invOn_invFunOn.1 (hh.bijOn_closedAnnulusZero.mapsTo hz)
/-- Transfer of `IsAnnulusHomeo r₁ r₂` across `EqOn` on `closedAnnulusZero 1 r₁`. -/
theorem IsAnnulusHomeo.congr {r₁ r₂ : ℝ} {h₁ h₂ : ℂ → ℂ} (hh : IsAnnulusHomeo r₁ r₂ h₁)
    (heq : EqOn h₁ h₂ (closedAnnulusZero 1 r₁)) : IsAnnulusHomeo r₁ r₂ h₂ := by
  have heq_op := heq.mono (openAnnulusZero_subset_closedAnnulusZero 1 r₁)
  refine ⟨hh.one_lt_left, hh.one_lt_right, hh.bijOn_closedAnnulusZero.congr heq,
    hh.continuousOn.congr heq.symm,
    hh.continuousOn_invFunOn.congr
      (eqOn_invFunOn_of_bijOn_congr hh.bijOn_closedAnnulusZero heq).symm,
    hh.mapsTo_sphere_one.congr (heq.mono (sphere_one_subset_closedAnnulusZero hh.one_lt_left.le)),
    hh.mapsTo_sphere.congr (heq.mono (sphere_outer_subset_closedAnnulusZero hh.one_lt_left.le)),
    hh.contDiffOn_openAnnulusZero.congr heq_op.symm, fun z hz ↦ ?_⟩
  rw [← eventuallyEq_complexJacobian
    (eventuallyEq_of_mem ((isOpen_openAnnulusZero 1 r₁).mem_nhds hz) heq_op)]
  exact hh.complexJacobian_nonneg z hz
/-- Transfer of `IsAnnulusDiffeo r₁ r₂` across `EqOn` on `closedAnnulusZero 1 r₁`. -/
theorem IsAnnulusDiffeo.congr {r₁ r₂ : ℝ} {h₁ h₂ : ℂ → ℂ} (hd : IsAnnulusDiffeo r₁ r₂ h₁)
    (heq : EqOn h₁ h₂ (closedAnnulusZero 1 r₁)) : IsAnnulusDiffeo r₁ r₂ h₂ := by
  have heq_op := heq.mono (openAnnulusZero_subset_closedAnnulusZero 1 r₁)
  refine ⟨hd.isAnnulusHomeo.congr heq, fun z hz ↦ ?_⟩
  rw [← eventuallyEq_complexJacobian
    (eventuallyEq_of_mem ((isOpen_openAnnulusZero 1 r₁).mem_nhds hz) heq_op)]
  exact hd.complexJacobian_pos z hz

end GermAndCongr

/-! ### 2. Duality between weighted combined energy and weighted combined distortion -/

section EnergyDistortionDuality

variable (a b lam : ℝ) {r₁ r₂ : ℝ} {h f : ℂ → ℂ}

/-- Pointwise Jacobian-pullback identity on `openAnnulusZero 1 r₁` for `IsAnnulusDiffeo r₁ r₂ h`. -/
theorem weightedCombinedEnergyDensity_invFunOn_mul_complexJacobian
    (hd : IsAnnulusDiffeo r₁ r₂ h) {z : ℂ} (hz : z ∈ openAnnulusZero 1 r₁) :
    weightedCombinedEnergyDensity a b lam (invFunOn h (closedAnnulusZero 1 r₁)) (h z) *
        complexJacobian h z = weightedCombinedDistortionDensity a b lam h z :=
  weightedCombinedEnergyDensity_inv_mul_complexJacobian_eq a b lam
    (hd.isAnnulusHomeo.eventuallyEq_invFunOn_comp hz) (hd.isAnnulusHomeo.differentiableAt hz)
    (hd.invFunOn.isAnnulusHomeo.differentiableAt (hd.isAnnulusHomeo.mapsTo_openAnnulusZero hz))
    (hd.complexJacobian_pos z hz)

/-- Integrability equivalence between `weightedCombinedDistortionDensity` of `h` and
`weightedCombinedEnergyDensity` of `invFunOn h`. -/
theorem integrableOn_weightedCombinedDistortionDensity_iff_invFunOn (hd : IsAnnulusDiffeo r₁ r₂ h) :
    IntegrableOn (weightedCombinedDistortionDensity a b lam h) (openAnnulusZero 1 r₁) volume ↔
      IntegrableOn (weightedCombinedEnergyDensity a b lam (invFunOn h (closedAnnulusZero 1 r₁)))
        (openAnnulusZero 1 r₂) volume := by
  rw [← integrableOn_openAnnulusZero_comp_mul_complexJacobian_iff
    hd.isAnnulusHomeo.bijOn_openAnnulusZero hd.isAnnulusHomeo.differentiableOn_openAnnulusZero
    hd.isAnnulusHomeo.complexJacobian_nonneg]
  refine integrableOn_congr_fun (fun z hz ↦ ?_) (measurableSet_openAnnulusZero 1 r₁)
  rw [smul_eq_mul, mul_comm, weightedCombinedEnergyDensity_invFunOn_mul_complexJacobian _ _ _ hd hz]
/-- Extended-nonnegative (`ℝ≥0∞`) change-of-variables duality `𝔼_λ[h⁻¹] = 𝕂_λ[h]`. -/
theorem weightedCombinedEnergyENNReal_invFunOn_eq_weightedCombinedDistortionENNReal
    (hd : IsAnnulusDiffeo r₁ r₂ h) :
    weightedCombinedEnergyENNReal a b lam r₂ (invFunOn h (closedAnnulusZero 1 r₁)) =
      weightedCombinedDistortionENNReal a b lam r₁ h := by
  rw [weightedCombinedEnergyENNReal_def, weightedCombinedDistortionENNReal_def,
    ← setLIntegral_openAnnulusZero_comp_mul_complexJacobian
      hd.isAnnulusHomeo.bijOn_openAnnulusZero hd.isAnnulusHomeo.differentiableOn_openAnnulusZero
      hd.isAnnulusHomeo.complexJacobian_nonneg]
  refine setLIntegral_congr_fun (measurableSet_openAnnulusZero 1 r₁) fun z hz ↦ ?_
  rw [← ENNReal.ofReal_mul (weightedCombinedEnergyDensity_nonneg a b lam _ _),
    weightedCombinedEnergyDensity_invFunOn_mul_complexJacobian a b lam hd hz]
/-- Real Bochner (`ℝ`) change-of-variables duality `𝔼_λ[h⁻¹] = 𝕂_λ[h]` (`(4.3)`). -/
theorem weightedCombinedEnergy_invFunOn_eq_weightedCombinedDistortion
    (hd : IsAnnulusDiffeo r₁ r₂ h) :
    weightedCombinedEnergy a b lam r₂ (invFunOn h (closedAnnulusZero 1 r₁)) =
      weightedCombinedDistortion a b lam r₁ h := by
  rw [weightedCombinedEnergy_def, weightedCombinedDistortion_def,
    ← setIntegral_openAnnulusZero_comp_mul_complexJacobian
      hd.isAnnulusHomeo.bijOn_openAnnulusZero hd.isAnnulusHomeo.differentiableOn_openAnnulusZero
      hd.isAnnulusHomeo.complexJacobian_nonneg]
  refine setIntegral_congr_fun (measurableSet_openAnnulusZero 1 r₁) fun z hz ↦ ?_
  rw [smul_eq_mul, mul_comm, weightedCombinedEnergyDensity_invFunOn_mul_complexJacobian _ _ _ hd hz]
/-- Dual integrability equivalence between `weightedCombinedDistortionDensity` of `invFunOn h` and
`weightedCombinedEnergyDensity` of `h`. -/
theorem integrableOn_weightedCombinedDistortionDensity_invFunOn_iff (hd : IsAnnulusDiffeo r₁ r₂ h) :
    IntegrableOn (weightedCombinedDistortionDensity a b lam (invFunOn h (closedAnnulusZero 1 r₁)))
        (openAnnulusZero 1 r₂) volume ↔
      IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r₁) volume :=
  (integrableOn_weightedCombinedDistortionDensity_iff_invFunOn a b lam hd.invFunOn).trans
    (integrableOn_weightedCombinedEnergyDensity_congr a b lam <|
      hd.isAnnulusHomeo.eqOn_invFunOn_invFunOn.mono (openAnnulusZero_subset_closedAnnulusZero _ _))
/-- Dual `ℝ≥0∞` identity `𝕂_λ[h⁻¹] = 𝔼_λ[h]`. -/
theorem weightedCombinedDistortionENNReal_invFunOn_eq_weightedCombinedEnergyENNReal
    (hd : IsAnnulusDiffeo r₁ r₂ h) :
    weightedCombinedDistortionENNReal a b lam r₂ (invFunOn h (closedAnnulusZero 1 r₁)) =
      weightedCombinedEnergyENNReal a b lam r₁ h :=
  (weightedCombinedEnergyENNReal_invFunOn_eq_weightedCombinedDistortionENNReal a b lam
    hd.invFunOn).symm.trans (weightedCombinedEnergyENNReal_congr a b lam <|
      hd.isAnnulusHomeo.eqOn_invFunOn_invFunOn.mono (openAnnulusZero_subset_closedAnnulusZero _ _))
/-- Dual real Bochner (`ℝ`) identity `𝕂_λ[h⁻¹] = 𝔼_λ[h]`. -/
theorem weightedCombinedDistortion_invFunOn_eq_weightedCombinedEnergy
    (hd : IsAnnulusDiffeo r₁ r₂ h) :
    weightedCombinedDistortion a b lam r₂ (invFunOn h (closedAnnulusZero 1 r₁)) =
      weightedCombinedEnergy a b lam r₁ h :=
  (weightedCombinedEnergy_invFunOn_eq_weightedCombinedDistortion a b lam hd.invFunOn).symm.trans
    (weightedCombinedEnergy_congr a b lam <|
      hd.isAnnulusHomeo.eqOn_invFunOn_invFunOn.mono (openAnnulusZero_subset_closedAnnulusZero _ _))

private lemma eqOn_invFunOn_of_leftInvOn (hh : IsAnnulusHomeo r₁ r₂ h)
    (hleft : LeftInvOn f h (openAnnulusZero 1 r₁)) :
    EqOn f (invFunOn h (closedAnnulusZero 1 r₁)) (openAnnulusZero 1 r₂) := fun w hw ↦ by
  obtain ⟨z, hz, rfl⟩ := hh.bijOn_openAnnulusZero.surjOn hw
  rw [hleft hz,
    hh.bijOn_closedAnnulusZero.invOn_invFunOn.1 (openAnnulusZero_subset_closedAnnulusZero 1 r₁ hz)]
/-- General inverse-map integrability equivalence under `LeftInvOn f h (openAnnulusZero 1 r₁)`. -/
theorem integrableOn_weightedCombinedDistortionDensity_iff_of_leftInvOn
    (hd : IsAnnulusDiffeo r₁ r₂ h) (hleft : LeftInvOn f h (openAnnulusZero 1 r₁)) :
    IntegrableOn (weightedCombinedDistortionDensity a b lam h) (openAnnulusZero 1 r₁) volume ↔
      IntegrableOn (weightedCombinedEnergyDensity a b lam f) (openAnnulusZero 1 r₂) volume :=
  (integrableOn_weightedCombinedDistortionDensity_iff_invFunOn a b lam hd).trans
    (integrableOn_weightedCombinedEnergyDensity_congr a b lam
      (eqOn_invFunOn_of_leftInvOn hd.isAnnulusHomeo hleft)).symm
/-- General inverse-map `ℝ≥0∞` identity `𝔼_λ[f] = 𝕂_λ[h]` under `LeftInvOn`. -/
theorem weightedCombinedEnergyENNReal_eq_weightedCombinedDistortionENNReal_of_leftInvOn
    (hd : IsAnnulusDiffeo r₁ r₂ h) (hleft : LeftInvOn f h (openAnnulusZero 1 r₁)) :
    weightedCombinedEnergyENNReal a b lam r₂ f = weightedCombinedDistortionENNReal a b lam r₁ h :=
  (weightedCombinedEnergyENNReal_congr _ _ _
    (eqOn_invFunOn_of_leftInvOn hd.isAnnulusHomeo hleft)).trans
    (weightedCombinedEnergyENNReal_invFunOn_eq_weightedCombinedDistortionENNReal a b lam hd)
/-- General inverse-map real Bochner (`ℝ`) identity `𝔼_λ[f] = 𝕂_λ[h]` (`(4.3)`) under
`LeftInvOn`. -/
theorem weightedCombinedEnergy_eq_weightedCombinedDistortion_of_leftInvOn
    (hd : IsAnnulusDiffeo r₁ r₂ h) (hleft : LeftInvOn f h (openAnnulusZero 1 r₁)) :
    weightedCombinedEnergy a b lam r₂ f = weightedCombinedDistortion a b lam r₁ h :=
  (weightedCombinedEnergy_congr a b lam (eqOn_invFunOn_of_leftInvOn hd.isAnnulusHomeo hleft)).trans
    (weightedCombinedEnergy_invFunOn_eq_weightedCombinedDistortion a b lam hd)
end EnergyDistortionDuality

/-! ### 3. Inverse extremal radial mappings (`f*_λ` and `f*_1`) and exact distortions -/

section InverseExtremalMappings

/-- The inverse planar radial extremal mapping `f*_λ = (h*_λ)⁻¹` from `closedAnnulusZero 1 R` onto
`closedAnnulusZero 1 r` (`λ ≠ 1`), defined via `Function.invFunOn` on `closedAnnulusZero 1 r`. -/
noncomputable def invRadialExtremal (a b lam r R : ℝ) (w : ℂ) : ℂ :=
  invFunOn (radialExtremal a b lam r R) (closedAnnulusZero 1 r) w
lemma invRadialExtremal_def (a b lam r R : ℝ) :
    invRadialExtremal a b lam r R =
      invFunOn (radialExtremal a b lam r R) (closedAnnulusZero 1 r) := rfl
@[grind =] lemma invRadialExtremal_apply (a b lam r R : ℝ) (w : ℂ) :
    invRadialExtremal a b lam r R w =
      invFunOn (radialExtremal a b lam r R) (closedAnnulusZero 1 r) w := rfl

/-- The inverse logarithmic-power radial extremal mapping `f*_1 = (h*_1)⁻¹` from
`closedAnnulusZero 1 R` onto `closedAnnulusZero 1 r` (`λ = 1`), defined via `Function.invFunOn` on
`closedAnnulusZero 1 r`. -/
noncomputable def invLogPowerExtremal (r R : ℝ) (w : ℂ) : ℂ :=
  invFunOn (logPowerExtremal r R) (closedAnnulusZero 1 r) w
lemma invLogPowerExtremal_def (r R : ℝ) :
    invLogPowerExtremal r R = invFunOn (logPowerExtremal r R) (closedAnnulusZero 1 r) := rfl
@[grind =] lemma invLogPowerExtremal_apply (r R : ℝ) (w : ℂ) :
    invLogPowerExtremal r R w = invFunOn (logPowerExtremal r R) (closedAnnulusZero 1 r) w := rfl

private lemma invFunOn_radial_map_eq {H : ℝ → ℝ} {r R : ℝ}
    (hbij_H : BijOn H (Icc 1 r) (Icc 1 R))
    (hbij_plan : BijOn (fun z : ℂ ↦ (H ‖z‖ : ℂ) * (z / ‖z‖))
      (closedAnnulusZero 1 r) (closedAnnulusZero 1 R))
    {w : ℂ} (hw : w ∈ closedAnnulusZero 1 R) :
    invFunOn (fun z : ℂ ↦ (H ‖z‖ : ℂ) * (z / ‖z‖)) (closedAnnulusZero 1 r) w =
      ((invFunOn H (Icc 1 r) ‖w‖ : ℝ) : ℂ) * (w / ‖w‖) := by
  have hw0 : w ≠ 0 := ne_zero_of_mem_closedAnnulusZero_one hw
  have hwn_mem : ‖w‖ ∈ Icc 1 R := mem_closedAnnulusZero_iff.mp hw
  set t := invFunOn H (Icc 1 r) ‖w‖
  have ht_pos : 0 < t := zero_lt_one.trans_le (hbij_H.surjOn.mapsTo_invFunOn hwn_mem).1
  set z : ℂ := (t : ℂ) * (w / ‖w‖)
  have hz_norm : ‖z‖ = t := by
    rw [norm_mul, unitDir_norm_eq_one hw0, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
  have hz_mem : z ∈ closedAnnulusZero 1 r :=
    (mem_closedAnnulusZero_iff.trans (hz_norm ▸ Iff.rfl)).mpr
      (hbij_H.surjOn.mapsTo_invFunOn hwn_mem)
  have h_apply : (H ‖z‖ : ℂ) * (z / ‖z‖) = w := by
    rw [show z / (‖z‖ : ℂ) = w / ‖w‖ by
        rw [hz_norm]; exact mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr ht_pos.ne'),
      hz_norm, hbij_H.invOn_invFunOn.2 hwn_mem,
      mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))]
  exact (congrArg (invFunOn (fun u : ℂ ↦ (H ‖u‖ : ℂ) * (u / ‖u‖)) (closedAnnulusZero 1 r))
    h_apply.symm).trans (hbij_plan.invOn_invFunOn.1 hz_mem)

section NitscheInverseExtremal

variable {a b lam r R : ℝ}

/-- Admissible diffeomorphism property `IsAnnulusDiffeo R r (invRadialExtremal a b lam r R)`. -/
theorem isAnnulusDiffeo_invRadialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r)
    (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    IsAnnulusDiffeo R r (invRadialExtremal a b lam r R) :=
  (isAnnulusDiffeo_radialExtremal ha hb hlam hr hR hN).invFunOn
/-- Admissible homeomorphism property `IsAnnulusHomeo R r (invRadialExtremal a b lam r R)`. -/
theorem isAnnulusHomeo_invRadialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r)
    (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    IsAnnulusHomeo R r (invRadialExtremal a b lam r R) :=
  (isAnnulusDiffeo_invRadialExtremal ha hb hlam hr hR hN).isAnnulusHomeo

/-- Two-sided inverse relation between `invRadialExtremal` and `radialExtremal` on closed annuli. -/
theorem invOn_invRadialExtremal_radialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1)
    (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    InvOn (invRadialExtremal a b lam r R) (radialExtremal a b lam r R)
      (closedAnnulusZero 1 r) (closedAnnulusZero 1 R) :=
  (isAnnulusHomeo_radialExtremal ha hb hlam hr hR hN).bijOn_closedAnnulusZero.invOn_invFunOn
/-- Left-inverse identity `invRadialExtremal (radialExtremal z) = z` on `closedAnnulusZero 1 r`. -/
theorem invRadialExtremal_radialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r)
    (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) {z : ℂ} (hz : z ∈ closedAnnulusZero 1 r) :
    invRadialExtremal a b lam r R (radialExtremal a b lam r R z) = z :=
  (invOn_invRadialExtremal_radialExtremal ha hb hlam hr hR hN).1 hz
/-- Right-inverse identity `radialExtremal (invRadialExtremal w) = w` on `closedAnnulusZero 1 R`. -/
theorem radialExtremal_invRadialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r)
    (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) {w : ℂ} (hw : w ∈ closedAnnulusZero 1 R) :
    radialExtremal a b lam r R (invRadialExtremal a b lam r R w) = w :=
  (invOn_invRadialExtremal_radialExtremal ha hb hlam hr hR hN).2 hw
/-- Inverting `invRadialExtremal` on `closedAnnulusZero 1 R` recovers `radialExtremal` on
`closedAnnulusZero 1 r`. -/
theorem eqOn_invFunOn_invRadialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r)
    (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    EqOn (invFunOn (invRadialExtremal a b lam r R) (closedAnnulusZero 1 R))
      (radialExtremal a b lam r R) (closedAnnulusZero 1 r) :=
  (isAnnulusHomeo_radialExtremal ha hb hlam hr hR hN).eqOn_invFunOn_invFunOn

/-- Explicit radial representation of `invRadialExtremal a b lam r R` on `closedAnnulusZero 1 R`. -/
theorem invRadialExtremal_eq_radial (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r)
    (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) {w : ℂ} (hw : w ∈ closedAnnulusZero 1 R) :
    invRadialExtremal a b lam r R w =
      ((invFunOn (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)) (Icc 1 r) ‖w‖ :
        ℝ) : ℂ) * (w / ‖w‖) := by
  rw [invRadialExtremal_apply, funext (radialExtremal_eq a b lam r R)]
  exact invFunOn_radial_map_eq (bijOn_radialExtremalProfile_Icc ha hb hlam hr hR hN)
    ((funext (radialExtremal_eq a b lam r R)) ▸
      (isAnnulusHomeo_radialExtremal ha hb hlam hr hR hN).bijOn_closedAnnulusZero) hw
/-- Norm of `invRadialExtremal a b lam r R w` on `closedAnnulusZero 1 R`. -/
theorem norm_invRadialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r)
    (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) {w : ℂ} (hw : w ∈ closedAnnulusZero 1 R) :
    ‖invRadialExtremal a b lam r R w‖ =
      invFunOn (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)) (Icc 1 r) ‖w‖ := by
  have ht_mem := (bijOn_radialExtremalProfile_Icc ha hb hlam hr hR hN).surjOn.mapsTo_invFunOn
    (mem_closedAnnulusZero_iff.mp hw)
  rw [invRadialExtremal_eq_radial ha hb hlam hr hR hN hw, norm_mul,
    unitDir_norm_eq_one (ne_zero_of_mem_closedAnnulusZero_one hw), mul_one, norm_real,
    Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le ht_mem.1)]
/-- On the inner unit circle `sphere 0 1`, `radialExtremal a b lam r R` is the identity. -/
theorem radialExtremal_of_mem_sphere_one (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r)
    (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    radialExtremal a b lam r R z = z := by
  have hα_ge := (neg_sq_le_alphaLowerBound hR.le).trans (nitscheAlphaParam_ge ha hb hlam hr hR hN)
  rw [radialExtremal_eq, mem_sphere_zero_iff_norm.mp hz, radialExtremalProfile_one hb hα_ge,
    ofReal_one, one_mul, div_one]
/-- On the inner unit circle `sphere 0 1`, `invRadialExtremal a b lam r R` is the identity. -/
theorem invRadialExtremal_of_mem_sphere_one (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1)
    (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) : invRadialExtremal a b lam r R w = w :=
  (congrArg (invRadialExtremal a b lam r R)
    (radialExtremal_of_mem_sphere_one ha hb hlam hr hR hN hw).symm).trans
    (invRadialExtremal_radialExtremal ha hb hlam hr hR hN
      (sphere_one_subset_closedAnnulusZero hr.le hw))

/-- Integrability of `weightedCombinedDistortionDensity` for `invRadialExtremal a b lam r R`. -/
theorem integrableOn_weightedCombinedDistortionDensity_invRadialExtremal (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    IntegrableOn (weightedCombinedDistortionDensity a b lam (invRadialExtremal a b lam r R))
      (openAnnulusZero 1 R) volume :=
  (integrableOn_weightedCombinedDistortionDensity_invFunOn_iff a b lam
    (isAnnulusDiffeo_radialExtremal ha hb hlam hr hR hN)).mpr
    (integrableOn_weightedCombinedEnergyDensity_radialExtremal ha hb hlam hr hR hN)
/-- Identity `𝕂_λ[f*_λ] = 𝔼_λ[h*_λ]` in `ℝ`. -/
theorem weightedCombinedDistortion_invRadialExtremal_eq_energy (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    weightedCombinedDistortion a b lam R (invRadialExtremal a b lam r R) =
      weightedCombinedEnergy a b lam r (radialExtremal a b lam r R) :=
  weightedCombinedDistortion_invFunOn_eq_weightedCombinedEnergy a b lam
    (isAnnulusDiffeo_radialExtremal ha hb hlam hr hR hN)
/-- Identity `𝕂_λ[f*_λ] = 𝔼_λ[h*_λ]` in `ℝ≥0∞`. -/
theorem weightedCombinedDistortionENNReal_invRadialExtremal_eq_energy (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    weightedCombinedDistortionENNReal a b lam R (invRadialExtremal a b lam r R) =
      weightedCombinedEnergyENNReal a b lam r (radialExtremal a b lam r R) :=
  weightedCombinedDistortionENNReal_invFunOn_eq_weightedCombinedEnergyENNReal a b lam
    (isAnnulusDiffeo_radialExtremal ha hb hlam hr hR hN)
/-- Closed-form weighted combined distortion of `invRadialExtremal a b lam r R` (`λ ≠ 1`). -/
theorem weightedCombinedDistortion_invRadialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1)
    (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    weightedCombinedDistortion a b lam R (invRadialExtremal a b lam r R) =
      (2 * Real.pi * a * b / (lam - 1)) * (√(1 + nitscheAlphaParam a b lam r R / b ^ 2) -
        R ^ (1 - lam) * √(R ^ (2 - 2 * lam) + nitscheAlphaParam a b lam r R / b ^ 2)) :=
  (weightedCombinedDistortion_invRadialExtremal_eq_energy ha hb hlam hr hR hN).trans
    (weightedCombinedEnergy_radialExtremal ha hb hlam hr hR hN)
/-- Closed-form `ℝ≥0∞` weighted combined distortion of `invRadialExtremal a b lam r R` (`λ ≠ 1`). -/
theorem weightedCombinedDistortionENNReal_invRadialExtremal (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    weightedCombinedDistortionENNReal a b lam R (invRadialExtremal a b lam r R) =
      ENNReal.ofReal ((2 * Real.pi * a * b / (lam - 1)) *
        (√(1 + nitscheAlphaParam a b lam r R / b ^ 2) -
          R ^ (1 - lam) * √(R ^ (2 - 2 * lam) + nitscheAlphaParam a b lam r R / b ^ 2))) :=
  (weightedCombinedDistortionENNReal_invRadialExtremal_eq_energy ha hb hlam hr hR hN).trans
    (weightedCombinedEnergyENNReal_radialExtremal ha hb hlam hr hR hN)
/-- Finiteness (`< ⊤`) of `weightedCombinedDistortionENNReal` for `invRadialExtremal`. -/
theorem weightedCombinedDistortionENNReal_invRadialExtremal_lt_top (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    weightedCombinedDistortionENNReal a b lam R (invRadialExtremal a b lam r R) < ⊤ :=
  weightedCombinedDistortionENNReal_invRadialExtremal ha hb hlam hr hR hN ▸ ENNReal.ofReal_lt_top

end NitscheInverseExtremal

section LogPowerInverseExtremal

/-- Unconditional value `logPowerExtremal r R 1 = 1`. -/
@[simp, grind =] theorem logPowerExtremal_one (r R : ℝ) : logPowerExtremal r R 1 = 1 := by
  simp [logPowerExtremal_def]
/-- For `1 < r`, `1 < R`, and `z ≠ 0`, `logPowerExtremal R r (logPowerExtremal r R z) = z`. -/
theorem logPowerExtremal_comp_logPowerExtremal {r R : ℝ} (hr : 1 < r) (hR : 1 < R) {z : ℂ}
    (hz : z ≠ 0) : logPowerExtremal R r (logPowerExtremal r R z) = z := by
  have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hlogr : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  have hlogR : Real.log R ≠ 0 := (Real.log_pos hR).ne'
  set w := logPowerExtremal r R z
  have hw_norm : ‖w‖ = logPowerProfile r R ‖z‖ := norm_logPowerExtremal r R hz
  have hw_dir : w / (‖w‖ : ℂ) = z / ‖z‖ := by
    dsimp only [w]; rw [hw_norm, logPowerExtremal_def,
      mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr (logPowerProfile_pos hzn_pos).ne')]
  have hprof : logPowerProfile R r ‖w‖ = ‖z‖ := by
    rw [hw_norm, logPowerProfile_def, logPowerProfile_def, ← Real.rpow_mul hzn_pos.le,
      show Real.log R / Real.log r * (Real.log r / Real.log R) = 1 by field_simp [hlogr, hlogR],
      Real.rpow_one]
  rw [logPowerExtremal_def, hw_dir, hprof, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hzn_pos.ne')]
/-- Two-sided inverse relation between `logPowerExtremal R r` and `logPowerExtremal r R`. -/
theorem invOn_logPowerExtremal {r R : ℝ} (hr : 1 < r) (hR : 1 < R) :
    InvOn (logPowerExtremal R r) (logPowerExtremal r R)
      (closedAnnulusZero 1 r) (closedAnnulusZero 1 R) :=
  ⟨fun _ hz ↦ logPowerExtremal_comp_logPowerExtremal hr hR
      (ne_zero_of_mem_closedAnnulusZero_one hz),
    fun _ hw ↦ logPowerExtremal_comp_logPowerExtremal hR hr
      (ne_zero_of_mem_closedAnnulusZero_one hw)⟩
/-- Pointwise agreement of `invLogPowerExtremal r R` and `logPowerExtremal R r` on
`closedAnnulusZero 1 R` (`1 < r`, `1 < R`). -/
theorem eqOn_invLogPowerExtremal_logPowerExtremal {r R : ℝ} (hr : 1 < r) (hR : 1 < R) :
    EqOn (invLogPowerExtremal r R) (logPowerExtremal R r) (closedAnnulusZero 1 R) := fun w hw ↦ by
  have hbij := (isAnnulusHomeo_logPowerExtremal hr hR).bijOn_closedAnnulusZero
  exact hbij.injOn (hbij.surjOn.mapsTo_invFunOn hw)
    ((isAnnulusHomeo_logPowerExtremal hR hr).bijOn_closedAnnulusZero.mapsTo hw)
    ((hbij.invOn_invFunOn.2 hw).trans ((invOn_logPowerExtremal hr hR).2 hw).symm)
/-- Pointwise evaluation `invLogPowerExtremal r R w = logPowerExtremal R r w` on
`closedAnnulusZero 1 R`. -/
theorem invLogPowerExtremal_eq_logPowerExtremal {r R : ℝ} (hr : 1 < r) (hR : 1 < R) {w : ℂ}
    (hw : w ∈ closedAnnulusZero 1 R) : invLogPowerExtremal r R w = logPowerExtremal R r w :=
  eqOn_invLogPowerExtremal_logPowerExtremal hr hR hw
/-- Two-sided inverse relation between `invLogPowerExtremal r R` and `logPowerExtremal r R`. -/
theorem invOn_invLogPowerExtremal_logPowerExtremal {r R : ℝ} (hr : 1 < r) (hR : 1 < R) :
    InvOn (invLogPowerExtremal r R) (logPowerExtremal r R)
      (closedAnnulusZero 1 r) (closedAnnulusZero 1 R) :=
  (isAnnulusHomeo_logPowerExtremal hr hR).bijOn_closedAnnulusZero.invOn_invFunOn
/-- For `1 < r` and `1 < R`, `invLogPowerExtremal r R` belongs to `IsAnnulusDiffeo R r`. -/
theorem isAnnulusDiffeo_invLogPowerExtremal {r R : ℝ} (hr : 1 < r) (hR : 1 < R) :
    IsAnnulusDiffeo R r (invLogPowerExtremal r R) :=
  (isAnnulusDiffeo_logPowerExtremal hr hR).invFunOn
/-- For `1 < r` and `1 < R`, `invLogPowerExtremal r R` belongs to `IsAnnulusHomeo R r`. -/
theorem isAnnulusHomeo_invLogPowerExtremal {r R : ℝ} (hr : 1 < r) (hR : 1 < R) :
    IsAnnulusHomeo R r (invLogPowerExtremal r R) :=
  (isAnnulusDiffeo_invLogPowerExtremal hr hR).isAnnulusHomeo
/-- Integrability of `weightedCombinedDistortionDensity` for `invLogPowerExtremal r R`. -/
theorem integrableOn_weightedCombinedDistortionDensity_invLogPowerExtremal (a b lam : ℝ)
    {r R : ℝ} (hr : 1 < r) (hR : 1 < R) :
    IntegrableOn (weightedCombinedDistortionDensity a b lam (invLogPowerExtremal r R))
      (openAnnulusZero 1 R) volume :=
  (integrableOn_weightedCombinedDistortionDensity_invFunOn_iff a b lam
    (isAnnulusDiffeo_logPowerExtremal hr hR)).mpr
    (integrableOn_weightedCombinedEnergyDensity_logPowerExtremal a b lam hr)
/-- Integrability of `weightedCombinedDistortionDensity` for `logPowerExtremal r R`. -/
theorem integrableOn_weightedCombinedDistortionDensity_logPowerExtremal (a b lam : ℝ) {r R : ℝ}
    (hr : 1 < r) (hR : 1 < R) :
    IntegrableOn (weightedCombinedDistortionDensity a b lam (logPowerExtremal r R))
      (openAnnulusZero 1 r) volume :=
  (integrableOn_weightedCombinedDistortionDensity_congr a b lam
    ((eqOn_invLogPowerExtremal_logPowerExtremal hR hr).mono
      (openAnnulusZero_subset_closedAnnulusZero 1 r))).mp
    (integrableOn_weightedCombinedDistortionDensity_invLogPowerExtremal a b lam hR hr)

/-- Closed-form weighted combined distortion at `lam = 1` for `invLogPowerExtremal r R`. -/
theorem weightedCombinedDistortion_invLogPowerExtremal (a b : ℝ) {r R : ℝ} (hr : 1 < r)
    (hR : 1 < R) :
    weightedCombinedDistortion a b 1 R (invLogPowerExtremal r R) = 2 * Real.pi * Real.log R *
      (a ^ 2 * (Real.log R / Real.log r) + b ^ 2 * (Real.log r / Real.log R)) :=
  (weightedCombinedDistortion_invFunOn_eq_weightedCombinedEnergy a b 1
    (isAnnulusDiffeo_logPowerExtremal hr hR)).trans
    (weightedCombinedEnergy_logPowerExtremal a b hr hR)
/-- Closed-form `ℝ≥0∞` weighted combined distortion at `lam = 1` for `invLogPowerExtremal r R`. -/
theorem weightedCombinedDistortionENNReal_invLogPowerExtremal (a b : ℝ) {r R : ℝ} (hr : 1 < r)
    (hR : 1 < R) :
    weightedCombinedDistortionENNReal a b 1 R (invLogPowerExtremal r R) =
      ENNReal.ofReal (2 * Real.pi * Real.log R *
        (a ^ 2 * (Real.log R / Real.log r) + b ^ 2 * (Real.log r / Real.log R))) :=
  (weightedCombinedDistortionENNReal_invFunOn_eq_weightedCombinedEnergyENNReal a b 1
    (isAnnulusDiffeo_logPowerExtremal hr hR)).trans
    (weightedCombinedEnergyENNReal_logPowerExtremal a b hr hR)
/-- Finiteness (`< ⊤`) of `weightedCombinedDistortionENNReal` for `invLogPowerExtremal r R`. -/
theorem weightedCombinedDistortionENNReal_invLogPowerExtremal_lt_top (a b lam : ℝ) {r R : ℝ}
    (hr : 1 < r) (hR : 1 < R) :
    weightedCombinedDistortionENNReal a b lam R (invLogPowerExtremal r R) < ⊤ :=
  (weightedCombinedDistortionENNReal_invFunOn_eq_weightedCombinedEnergyENNReal a b lam
    (isAnnulusDiffeo_logPowerExtremal hr hR)).trans_lt
    (weightedCombinedEnergyENNReal_logPowerExtremal_lt_top a b lam hr)

/-- Closed-form weighted combined distortion at `lam = 1` for `logPowerExtremal r R`. -/
theorem weightedCombinedDistortion_logPowerExtremal (a b : ℝ) {r R : ℝ} (hr : 1 < r)
    (hR : 1 < R) :
    weightedCombinedDistortion a b 1 r (logPowerExtremal r R) = 2 * Real.pi * Real.log r *
      (a ^ 2 * (Real.log r / Real.log R) + b ^ 2 * (Real.log R / Real.log r)) :=
  (weightedCombinedDistortion_congr a b 1
    ((eqOn_invLogPowerExtremal_logPowerExtremal hR hr).mono
      (openAnnulusZero_subset_closedAnnulusZero 1 r))).symm.trans
    (weightedCombinedDistortion_invLogPowerExtremal a b hR hr)
/-- Closed-form `ℝ≥0∞` weighted combined distortion at `lam = 1` for `logPowerExtremal r R`. -/
theorem weightedCombinedDistortionENNReal_logPowerExtremal (a b : ℝ) {r R : ℝ} (hr : 1 < r)
    (hR : 1 < R) :
    weightedCombinedDistortionENNReal a b 1 r (logPowerExtremal r R) =
      ENNReal.ofReal (2 * Real.pi * Real.log r *
        (a ^ 2 * (Real.log r / Real.log R) + b ^ 2 * (Real.log R / Real.log r))) :=
  (weightedCombinedDistortionENNReal_congr a b 1
    ((eqOn_invLogPowerExtremal_logPowerExtremal hR hr).mono
      (openAnnulusZero_subset_closedAnnulusZero 1 r))).symm.trans
    (weightedCombinedDistortionENNReal_invLogPowerExtremal a b hR hr)
/-- Finiteness (`< ⊤`) of `weightedCombinedDistortionENNReal` for `logPowerExtremal r R`. -/
theorem weightedCombinedDistortionENNReal_logPowerExtremal_lt_top (a b lam : ℝ) {r R : ℝ}
    (hr : 1 < r) (hR : 1 < R) :
    weightedCombinedDistortionENNReal a b lam r (logPowerExtremal r R) < ⊤ :=
  (weightedCombinedDistortionENNReal_congr a b lam
    ((eqOn_invLogPowerExtremal_logPowerExtremal hR hr).mono
      (openAnnulusZero_subset_closedAnnulusZero 1 r))).symm.trans_lt
    (weightedCombinedDistortionENNReal_invLogPowerExtremal_lt_top a b lam hR hr)

end LogPowerInverseExtremal

end InverseExtremalMappings

/-! ### 4. Rotation equivariance and inversion equivalences for extremal distortion -/

section RotationAndReduction

private lemma radial_map_mul_unit {H : ℝ → ℝ} {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    (H ‖u * z‖ : ℂ) * ((u * z) / ‖u * z‖) = u * ((H ‖z‖ : ℂ) * (z / ‖z‖)) := by
  rw [norm_mul, hu, one_mul]; ring

private lemma invFunOn_mul_unit_of_equivariant {K L : Set ℂ} {g : ℂ → ℂ} {u : ℂ}
    (hbij : BijOn g K L) (hK : ∀ z ∈ K, u * z ∈ K) (hequiv : ∀ z ∈ K, g (u * z) = u * g z)
    {w : ℂ} (hw : w ∈ L) : invFunOn g K (u * w) = u * invFunOn g K w := by
  have hz : invFunOn g K w ∈ K := hbij.surjOn.mapsTo_invFunOn hw
  calc invFunOn g K (u * w)
      = invFunOn g K (g (u * invFunOn g K w)) := by rw [hequiv _ hz, hbij.invOn_invFunOn.2 hw]
    _ = u * invFunOn g K w := hbij.invOn_invFunOn.1 (hK _ hz)

private lemma unit_mul_helpers {r₁ r₂ : ℝ} {f g : ℂ → ℂ}
    (hf : BijOn f (closedAnnulusZero 1 r₁) (closedAnnulusZero 1 r₂))
    (hg : BijOn g (closedAnnulusZero 1 r₂) (closedAnnulusZero 1 r₁))
    (hge : ∀ β : ℝ, ∀ z ∈ closedAnnulusZero 1 r₂,
      g (exp ((β : ℂ) * I) * z) = exp ((β : ℂ) * I) * g z) (β : ℝ) :
    EqOn (invFunOn f (closedAnnulusZero 1 r₁)) (fun z ↦ exp ((β : ℂ) * I) * g z)
        (closedAnnulusZero 1 r₂) ↔
      EqOn f (fun w ↦ exp (((-β : ℝ) : ℂ) * I) * invFunOn g (closedAnnulusZero 1 r₂) w)
        (closedAnnulusZero 1 r₁) := by
  set u : ℂ := exp ((β : ℂ) * I); set v : ℂ := exp (((-β : ℝ) : ℂ) * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I β; have hv : ‖v‖ = 1 := norm_exp_ofReal_mul_I (-β)
  have hvu : v * u = 1 := by
    dsimp only [u, v]; rw [← exp_add, ofReal_neg, neg_mul, neg_add_cancel, exp_zero]
  have hv_mem₂ : ∀ z ∈ closedAnnulusZero 1 r₂, v * z ∈ closedAnnulusZero 1 r₂ :=
    fun _ hz ↦ by simpa [hv] using hz
  have hu_mem₂ : ∀ z ∈ closedAnnulusZero 1 r₂, u * z ∈ closedAnnulusZero 1 r₂ :=
    fun _ hz ↦ by simpa [hu] using hz
  constructor
  · intro heq w hw
    have hz : f w ∈ closedAnnulusZero 1 r₂ := hf.mapsTo hw
    have hw_eq : w = u * g (f w) := (hf.invOn_invFunOn.1 hw).symm.trans (heq hz)
    have hvw : v * w = g (f w) := by nth_rw 1 [hw_eq]; rw [← mul_assoc, hvu, one_mul]
    exact (hg.invOn_invFunOn.1 hz).symm.trans <| (congrArg (invFunOn g _) hvw.symm).trans <|
      invFunOn_mul_unit_of_equivariant hg hv_mem₂ (hge (-β)) hw
  · intro heq z hz
    have hgz : g z ∈ closedAnnulusZero 1 r₁ := hg.mapsTo hz
    have hw : u * g z ∈ closedAnnulusZero 1 r₁ := by simpa [hu] using hgz
    have hfw : f (u * g z) = z := by
      rw [heq hw]; dsimp only
      rw [invFunOn_mul_unit_of_equivariant hg hu_mem₂ (hge β) hgz, hg.invOn_invFunOn.1 hz,
        ← mul_assoc, hvu, one_mul]
    exact (congrArg (invFunOn f (closedAnnulusZero 1 r₁)) hfw.symm).trans (hf.invOn_invFunOn.1 hw)

/-- Rotation equivariance of `radialExtremalMap` under unit-circle multiplication. -/
@[simp] theorem radialExtremalMap_mul_exp (a b lam alpha β : ℝ) (z : ℂ) :
    radialExtremalMap a b lam alpha (exp ((β : ℂ) * I) * z) =
      exp ((β : ℂ) * I) * radialExtremalMap a b lam alpha z :=
  radial_map_mul_unit (norm_exp_ofReal_mul_I β) z
/-- Rotation equivariance of `radialExtremal`: pre-rotation and post-rotation coincide on `ℂ`. -/
@[simp] theorem radialExtremal_mul_exp (a b lam r R β : ℝ) (z : ℂ) :
    radialExtremal a b lam r R (exp ((β : ℂ) * I) * z) =
      exp ((β : ℂ) * I) * radialExtremal a b lam r R z :=
  radialExtremalMap_mul_exp a b lam (nitscheAlphaParam a b lam r R) β z
/-- Rotation equivariance of `logPowerExtremal`: pre-rotation and post-rotation coincide on `ℂ`. -/
@[simp] theorem logPowerExtremal_mul_exp (r R β : ℝ) (z : ℂ) :
    logPowerExtremal r R (exp ((β : ℂ) * I) * z) = exp ((β : ℂ) * I) * logPowerExtremal r R z :=
  radial_map_mul_unit (norm_exp_ofReal_mul_I β) z

/-- Rotation equivariance of `invRadialExtremal` on `closedAnnulusZero 1 R`. -/
theorem invRadialExtremal_mul_exp {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1)
    (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) (β : ℝ) {w : ℂ}
    (hw : w ∈ closedAnnulusZero 1 R) :
    invRadialExtremal a b lam r R (exp ((β : ℂ) * I) * w) =
      exp ((β : ℂ) * I) * invRadialExtremal a b lam r R w :=
  invFunOn_mul_unit_of_equivariant
    (isAnnulusHomeo_radialExtremal ha hb hlam hr hR hN).bijOn_closedAnnulusZero
    (fun _ hz ↦ by simpa [norm_exp_ofReal_mul_I β] using hz)
    (fun z _ ↦ radialExtremal_mul_exp a b lam r R β z) hw
/-- Rotation equivariance of `invLogPowerExtremal` on `closedAnnulusZero 1 R` (`1 < r`, `1 < R`). -/
theorem invLogPowerExtremal_mul_exp {r R : ℝ} (hr : 1 < r) (hR : 1 < R) (β : ℝ) {w : ℂ}
    (hw : w ∈ closedAnnulusZero 1 R) :
    invLogPowerExtremal r R (exp ((β : ℂ) * I) * w) =
      exp ((β : ℂ) * I) * invLogPowerExtremal r R w :=
  invFunOn_mul_unit_of_equivariant (isAnnulusHomeo_logPowerExtremal hr hR).bijOn_closedAnnulusZero
    (fun _ hz ↦ by simpa [norm_exp_ofReal_mul_I β] using hz)
    (fun z _ ↦ logPowerExtremal_mul_exp r R β z) hw

/-- Fixed-angle rotation equivalence under inversion for `radialExtremal` (`λ ≠ 1`). -/
theorem eqOn_invFunOn_rotate_radialExtremal_iff {a b lam r R : ℝ} {f : ℂ → ℂ} (ha : 0 < a)
    (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R)
    (hf : BijOn f (closedAnnulusZero 1 R) (closedAnnulusZero 1 r)) (β : ℝ) :
    EqOn (invFunOn f (closedAnnulusZero 1 R))
        (fun z ↦ exp ((β : ℂ) * I) * radialExtremal a b lam r R z) (closedAnnulusZero 1 r) ↔
      EqOn f (fun w ↦ exp (((-β : ℝ) : ℂ) * I) * invRadialExtremal a b lam r R w)
        (closedAnnulusZero 1 R) :=
  unit_mul_helpers hf (isAnnulusHomeo_radialExtremal ha hb hlam hr hR hN).bijOn_closedAnnulusZero
    (fun γ z _ ↦ radialExtremal_mul_exp a b lam r R γ z) β
/-- Existential rotation-uniqueness equivalence under inversion for `radialExtremal` (`λ ≠ 1`). -/
theorem invFunOn_eq_rotate_radialExtremal_iff {a b lam r R : ℝ} {f : ℂ → ℂ} (ha : 0 < a)
    (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R)
    (hf : BijOn f (closedAnnulusZero 1 R) (closedAnnulusZero 1 r)) :
    (∃ β : ℝ, EqOn (invFunOn f (closedAnnulusZero 1 R))
        (fun z ↦ exp ((β : ℂ) * I) * radialExtremal a b lam r R z) (closedAnnulusZero 1 r)) ↔
      ∃ γ : ℝ, EqOn f (fun w ↦ exp ((γ : ℂ) * I) * invRadialExtremal a b lam r R w)
        (closedAnnulusZero 1 R) :=
  ⟨fun ⟨β, hβ⟩ ↦ ⟨-β, (eqOn_invFunOn_rotate_radialExtremal_iff ha hb hlam hr hR hN hf β).mp hβ⟩,
    fun ⟨γ, hγ⟩ ↦ ⟨-γ, (eqOn_invFunOn_rotate_radialExtremal_iff ha hb hlam hr hR hN hf (-γ)).mpr
      (by simpa only [neg_neg] using hγ)⟩⟩
/-- Fixed-angle rotation equivalence under inversion for `logPowerExtremal` (`λ = 1`). -/
theorem eqOn_invFunOn_rotate_logPowerExtremal_iff {r R : ℝ} {f : ℂ → ℂ} (hr : 1 < r) (hR : 1 < R)
    (hf : BijOn f (closedAnnulusZero 1 R) (closedAnnulusZero 1 r)) (β : ℝ) :
    EqOn (invFunOn f (closedAnnulusZero 1 R))
        (fun z ↦ exp ((β : ℂ) * I) * logPowerExtremal r R z) (closedAnnulusZero 1 r) ↔
      EqOn f (fun w ↦ exp (((-β : ℝ) : ℂ) * I) * invLogPowerExtremal r R w)
        (closedAnnulusZero 1 R) :=
  unit_mul_helpers hf (isAnnulusHomeo_logPowerExtremal hr hR).bijOn_closedAnnulusZero
    (fun γ z _ ↦ logPowerExtremal_mul_exp r R γ z) β
/-- Existential rotation-uniqueness equivalence under inversion for `logPowerExtremal` (`λ = 1`). -/
theorem invFunOn_eq_rotate_logPowerExtremal_iff {r R : ℝ} {f : ℂ → ℂ} (hr : 1 < r) (hR : 1 < R)
    (hf : BijOn f (closedAnnulusZero 1 R) (closedAnnulusZero 1 r)) :
    (∃ β : ℝ, EqOn (invFunOn f (closedAnnulusZero 1 R))
        (fun z ↦ exp ((β : ℂ) * I) * logPowerExtremal r R z) (closedAnnulusZero 1 r)) ↔
      ∃ γ : ℝ, EqOn f (fun w ↦ exp ((γ : ℂ) * I) * invLogPowerExtremal r R w)
        (closedAnnulusZero 1 R) :=
  ⟨fun ⟨β, hβ⟩ ↦ ⟨-β, (eqOn_invFunOn_rotate_logPowerExtremal_iff hr hR hf β).mp hβ⟩,
    fun ⟨γ, hγ⟩ ↦ ⟨-γ, (eqOn_invFunOn_rotate_logPowerExtremal_iff hr hR hf (-γ)).mpr
      (by simpa only [neg_neg] using hγ)⟩⟩

/-- Duality equivalence `𝕂_λ[f*_λ] ≤ 𝕂_λ[f] ↔ 𝔼_λ[h*_λ] ≤ 𝔼_λ[f⁻¹]` (`λ ≠ 1`, in `ℝ`). -/
theorem weightedCombinedDistortion_invRadialExtremal_le_iff {a b lam r R : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) (hd : IsAnnulusDiffeo R r f) :
    weightedCombinedDistortion a b lam R (invRadialExtremal a b lam r R) ≤
        weightedCombinedDistortion a b lam R f ↔
      weightedCombinedEnergy a b lam r (radialExtremal a b lam r R) ≤
        weightedCombinedEnergy a b lam r (invFunOn f (closedAnnulusZero 1 R)) := by
  rw [weightedCombinedDistortion_invRadialExtremal_eq_energy ha hb hlam hr hR hN,
    weightedCombinedEnergy_invFunOn_eq_weightedCombinedDistortion a b lam hd]
/-- Duality equivalence `𝕂_λ[f*_λ] ≤ 𝕂_λ[f] ↔ 𝔼_λ[h*_λ] ≤ 𝔼_λ[f⁻¹]` (`λ ≠ 1`, in `ℝ≥0∞`). -/
theorem weightedCombinedDistortionENNReal_invRadialExtremal_le_iff {a b lam r R : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) (hd : IsAnnulusDiffeo R r f) :
    weightedCombinedDistortionENNReal a b lam R (invRadialExtremal a b lam r R) ≤
        weightedCombinedDistortionENNReal a b lam R f ↔
      weightedCombinedEnergyENNReal a b lam r (radialExtremal a b lam r R) ≤
        weightedCombinedEnergyENNReal a b lam r (invFunOn f (closedAnnulusZero 1 R)) := by
  rw [weightedCombinedDistortionENNReal_invRadialExtremal_eq_energy ha hb hlam hr hR hN,
    weightedCombinedEnergyENNReal_invFunOn_eq_weightedCombinedDistortionENNReal a b lam hd]
/-- Duality equivalence `𝕂_λ[f] = 𝕂_λ[f*_λ] ↔ 𝔼_λ[f⁻¹] = 𝔼_λ[h*_λ]` (`λ ≠ 1`, in `ℝ`). -/
theorem weightedCombinedDistortion_eq_invRadialExtremal_iff {a b lam r R : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) (hd : IsAnnulusDiffeo R r f) :
    weightedCombinedDistortion a b lam R f =
        weightedCombinedDistortion a b lam R (invRadialExtremal a b lam r R) ↔
      weightedCombinedEnergy a b lam r (invFunOn f (closedAnnulusZero 1 R)) =
        weightedCombinedEnergy a b lam r (radialExtremal a b lam r R) := by
  rw [weightedCombinedDistortion_invRadialExtremal_eq_energy ha hb hlam hr hR hN,
    weightedCombinedEnergy_invFunOn_eq_weightedCombinedDistortion a b lam hd]
/-- Duality equivalence `𝕂_λ[f] = 𝕂_λ[f*_λ] ↔ 𝔼_λ[f⁻¹] = 𝔼_λ[h*_λ]` (`λ ≠ 1`, in `ℝ≥0∞`). -/
theorem weightedCombinedDistortionENNReal_eq_invRadialExtremal_iff {a b lam r R : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) (hd : IsAnnulusDiffeo R r f) :
    weightedCombinedDistortionENNReal a b lam R f =
        weightedCombinedDistortionENNReal a b lam R (invRadialExtremal a b lam r R) ↔
      weightedCombinedEnergyENNReal a b lam r (invFunOn f (closedAnnulusZero 1 R)) =
        weightedCombinedEnergyENNReal a b lam r (radialExtremal a b lam r R) := by
  rw [weightedCombinedDistortionENNReal_invRadialExtremal_eq_energy ha hb hlam hr hR hN,
    weightedCombinedEnergyENNReal_invFunOn_eq_weightedCombinedDistortionENNReal a b lam hd]

/-- Duality equivalence `𝕂_1[f*_1] ≤ 𝕂_1[f] ↔ 𝔼_1[h*_1] ≤ 𝔼_1[f⁻¹]` (`λ = 1`, in `ℝ`). -/
theorem weightedCombinedDistortion_invLogPowerExtremal_le_iff (a b : ℝ) {r R : ℝ} {f : ℂ → ℂ}
    (hr : 1 < r) (hR : 1 < R) (hd : IsAnnulusDiffeo R r f) :
    weightedCombinedDistortion a b 1 R (invLogPowerExtremal r R) ≤
        weightedCombinedDistortion a b 1 R f ↔
      weightedCombinedEnergy a b 1 r (logPowerExtremal r R) ≤
        weightedCombinedEnergy a b 1 r (invFunOn f (closedAnnulusZero 1 R)) := by
  rw [invLogPowerExtremal_def, weightedCombinedDistortion_invFunOn_eq_weightedCombinedEnergy a b 1
    (isAnnulusDiffeo_logPowerExtremal hr hR),
    weightedCombinedEnergy_invFunOn_eq_weightedCombinedDistortion a b 1 hd]
/-- Duality equivalence `𝕂_1[f*_1] ≤ 𝕂_1[f] ↔ 𝔼_1[h*_1] ≤ 𝔼_1[f⁻¹]` (`λ = 1`, in `ℝ≥0∞`). -/
theorem weightedCombinedDistortionENNReal_invLogPowerExtremal_le_iff (a b : ℝ) {r R : ℝ}
    {f : ℂ → ℂ} (hr : 1 < r) (hR : 1 < R) (hd : IsAnnulusDiffeo R r f) :
    weightedCombinedDistortionENNReal a b 1 R (invLogPowerExtremal r R) ≤
        weightedCombinedDistortionENNReal a b 1 R f ↔
      weightedCombinedEnergyENNReal a b 1 r (logPowerExtremal r R) ≤
        weightedCombinedEnergyENNReal a b 1 r (invFunOn f (closedAnnulusZero 1 R)) := by
  rw [invLogPowerExtremal_def,
    weightedCombinedDistortionENNReal_invFunOn_eq_weightedCombinedEnergyENNReal a b 1
      (isAnnulusDiffeo_logPowerExtremal hr hR),
    weightedCombinedEnergyENNReal_invFunOn_eq_weightedCombinedDistortionENNReal a b 1 hd]
/-- Duality equivalence `𝕂_1[f] = 𝕂_1[f*_1] ↔ 𝔼_1[f⁻¹] = 𝔼_1[h*_1]` (`λ = 1`, in `ℝ`). -/
theorem weightedCombinedDistortion_eq_invLogPowerExtremal_iff (a b : ℝ) {r R : ℝ} {f : ℂ → ℂ}
    (hr : 1 < r) (hR : 1 < R) (hd : IsAnnulusDiffeo R r f) :
    weightedCombinedDistortion a b 1 R f =
        weightedCombinedDistortion a b 1 R (invLogPowerExtremal r R) ↔
      weightedCombinedEnergy a b 1 r (invFunOn f (closedAnnulusZero 1 R)) =
        weightedCombinedEnergy a b 1 r (logPowerExtremal r R) := by
  rw [invLogPowerExtremal_def, weightedCombinedDistortion_invFunOn_eq_weightedCombinedEnergy a b 1
    (isAnnulusDiffeo_logPowerExtremal hr hR),
    weightedCombinedEnergy_invFunOn_eq_weightedCombinedDistortion a b 1 hd]
/-- Duality equivalence `𝕂_1[f] = 𝕂_1[f*_1] ↔ 𝔼_1[f⁻¹] = 𝔼_1[h*_1]` (`λ = 1`, in `ℝ≥0∞`). -/
theorem weightedCombinedDistortionENNReal_eq_invLogPowerExtremal_iff (a b : ℝ) {r R : ℝ}
    {f : ℂ → ℂ} (hr : 1 < r) (hR : 1 < R) (hd : IsAnnulusDiffeo R r f) :
    weightedCombinedDistortionENNReal a b 1 R f =
        weightedCombinedDistortionENNReal a b 1 R (invLogPowerExtremal r R) ↔
      weightedCombinedEnergyENNReal a b 1 r (invFunOn f (closedAnnulusZero 1 R)) =
        weightedCombinedEnergyENNReal a b 1 r (logPowerExtremal r R) := by
  rw [invLogPowerExtremal_def,
    weightedCombinedDistortionENNReal_invFunOn_eq_weightedCombinedEnergyENNReal a b 1
      (isAnnulusDiffeo_logPowerExtremal hr hR),
    weightedCombinedEnergyENNReal_invFunOn_eq_weightedCombinedDistortionENNReal a b 1 hd]
end RotationAndReduction

/-! ### 5. Concrete non-vacuity and benchmark evaluations -/

section Benchmarks

/-- When `1 < R`, `invLogPowerExtremal R R` agrees with `id` on `closedAnnulusZero 1 R`. -/
theorem eqOn_invLogPowerExtremal_self_id {R : ℝ} (hR : 1 < R) :
    EqOn (invLogPowerExtremal R R) id (closedAnnulusZero 1 R) := fun w hw ↦ by
  rw [invLogPowerExtremal_eq_logPowerExtremal hR hR hw, logPowerExtremal_def, logPowerProfile_def,
    div_self (Real.log_pos hR).ne', Real.rpow_one, mul_div_cancel₀ _ (ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (ne_zero_of_mem_closedAnnulusZero_one hw))), id_eq]
/-- Concrete benchmark at the Nitsche boundary `r = nitscheBound a b lam R` (`0 < a`, `0 < b`,
`lam ≠ 1`, `1 < R`): `invRadialExtremal` is an admissible diffeomorphism with integrable weighted
combined distortion density on `openAnnulusZero 1 R`. -/
theorem isAnnulusDiffeo_and_integrableOn_invRadialExtremal_nitscheBound {a b lam R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hR : 1 < R) :
    IsAnnulusDiffeo R (nitscheBound a b lam R)
        (invRadialExtremal a b lam (nitscheBound a b lam R) R) ∧
      IntegrableOn (weightedCombinedDistortionDensity a b lam
        (invRadialExtremal a b lam (nitscheBound a b lam R) R)) (openAnnulusZero 1 R) volume :=
  ⟨isAnnulusDiffeo_invRadialExtremal ha hb hlam (one_lt_nitscheBound ha hb hlam hR) hR
      (satisfiesNitsche_iff.mpr le_rfl),
    integrableOn_weightedCombinedDistortionDensity_invRadialExtremal ha hb hlam
      (one_lt_nitscheBound ha hb hlam hR) hR (satisfiesNitsche_iff.mpr le_rfl)⟩
/-- Concrete numerical benchmark on `{1 ≤ |w| ≤ 2}` at `a = 1`, `b = 1`, `lam = 2`, `r = 2`,
`R = 2`: `SatisfiesNitsche 1 1 2 2 2`, `nitscheAlphaParam 1 1 2 2 2 = 0`, and
`weightedCombinedDistortion 1 1 2 2 (invRadialExtremal 1 1 2 2 2) = 3 * π / 2`. -/
theorem weightedCombinedDistortion_invRadialExtremal_one_one_two_two_two :
    SatisfiesNitsche 1 1 2 2 2 ∧ nitscheAlphaParam 1 1 2 2 2 = 0 ∧
      weightedCombinedDistortion 1 1 2 2 (invRadialExtremal 1 1 2 2 2) = 3 * Real.pi / 2 := by
  have hN : SatisfiesNitsche 1 1 2 2 2 := by
    rw [satisfiesNitsche_iff, nitscheBound_def, show |(2 : ℝ) - 1| = 1 by norm_num]; norm_num
  have hα : nitscheAlphaParam 1 1 2 2 2 = 0 := le_antisymm (not_lt.mp fun hpos ↦ by
      have hlt := (nitscheAlphaParam_pos_iff zero_lt_one zero_lt_one (by norm_num) one_lt_two
        one_lt_two hN).mp hpos; norm_num at hlt)
    ((nitscheAlphaParam_nonneg_iff zero_lt_one zero_lt_one (by norm_num) one_lt_two
      one_lt_two hN).mpr (by norm_num))
  refine ⟨hN, hα, ?_⟩
  rw [weightedCombinedDistortion_invRadialExtremal zero_lt_one zero_lt_one (by norm_num) one_lt_two
    one_lt_two hN, hα]; norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; ring
end Benchmarks
end Papers.arxiv_2401_09948
