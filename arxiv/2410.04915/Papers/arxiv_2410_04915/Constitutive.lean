module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirasek, Martin Horak, Emma La Malfa
   Ribolla, Chiara Bonvissuto, "Shear-flexible geometrically exact beam element based on finite
   differences", arXiv:2410.04915 (v2), https://arxiv.org/abs/2410.04915v2, DOI:
   https://doi.org/10.1016/j.cma.2024.117671. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04915.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Curve Kinematics, Sectional Constitutive Laws, and Integrated Internal Forces

Curve-level kinematics along `[0, L]`, quadratic elastic strain energy densities, work-conjugate
sectional constitutive laws, Kirchhoff zero-shear energy coincidence, distributed-load resultants,
and integrated internal force and bending-moment identities under standard Lean axioms for
Milan Jirásek, Martin Horák, Emma La Malfa Ribolla, and Chiara Bonvissuto,
*Shear-flexible geometrically exact beam element based on finite differences*
(`arXiv:2410.04915v2`).

## Main declarations

* **Curve kinematics on `[0, L]`**:
  `Papers.arxiv_2410_04915.curvatureOn`,
  `Papers.arxiv_2410_04915.centerlineStretchOn`,
  `Papers.arxiv_2410_04915.biotStrainOn`,
  `Papers.arxiv_2410_04915.shearAngleOn`,
  `Papers.arxiv_2410_04915.reissnerAxialStrainOn`,
  `Papers.arxiv_2410_04915.reissnerShearStrainOn`,
  `Papers.arxiv_2410_04915.undeformed_beam_strains`.
* **Strain energy densities and sectional constitutive laws**:
  `Papers.arxiv_2410_04915.reissnerEnergyDensity`,
  `Papers.arxiv_2410_04915.reissnerSecNormal`,
  `Papers.arxiv_2410_04915.reissnerSecShear`,
  `Papers.arxiv_2410_04915.secMoment`,
  `Papers.arxiv_2410_04915.zieglerEnergyDensity`,
  `Papers.arxiv_2410_04915.zieglerSecNormal`,
  `Papers.arxiv_2410_04915.zieglerSecShearConj`,
  `Papers.arxiv_2410_04915.zieglerTrueShearForce`,
  `Papers.arxiv_2410_04915.reissnerEnergyDensity_eq_zieglerEnergyDensity_of_shearAngle_eq_zero`.
* **Distributed load resultants and integrated internal forces**:
  `Papers.arxiv_2410_04915.loadResultant`,
  `Papers.arxiv_2410_04915.distMomentResultant`,
  `Papers.arxiv_2410_04915.reissnerIntNormal`,
  `Papers.arxiv_2410_04915.reissnerIntShear`,
  `Papers.arxiv_2410_04915.intBendingMoment`,
  `Papers.arxiv_2410_04915.zieglerIntNormal`,
  `Papers.arxiv_2410_04915.zieglerIntTrueShear`.

## Source correspondence

* Section 2.1: bending curvature and curve-level strain fields along `[0, L]`
  (`curvatureOn`, `centerlineStretchOn`, `biotStrainOn`, `shearAngleOn`, `reissnerAxialStrainOn`,
  `reissnerShearStrainOn`, `undeformed_beam_strains`).
* Section 2.2 & Appendix A.1:
  Reissner strain energy density, work-conjugate sectional forces, inverted sectional laws,
  distributed-load resultants, and integrated equilibrium forces.
* Section 2.3 & Appendix A.2: Ziegler strain energy density, conjugate and true shear forces,
  inverted
  sectional laws, integrated equilibrium forces, and Kirchhoff zero-shear energy coincidence.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04915

open MeasureTheory Set Filter Topology

/-- Right-endpoint derivative within `[0, L]` of a primitive `y ↦ ∫ s in 0..y, g s` for a
continuous integrand `g` on `[0, L]` when `0 < L`. -/
theorem intervalIntegral_hasDerivWithinAt_right_Icc {g : ℝ → ℝ} {L ξ : ℝ}
    (hL : 0 < L) (hg : ContinuousOn g (Icc 0 L)) (hξ : ξ ∈ Icc 0 L) :
    HasDerivWithinAt (fun y ↦ ∫ s in (0 : ℝ)..y, g s) (g ξ) (Icc 0 L) ξ := by
  have hint : IntervalIntegrable g volume 0 ξ :=
    (hg.mono (by rw [uIcc_of_le hξ.1]; exact Icc_subset_Icc_right hξ.2)).intervalIntegrable
  rcases hξ.1.eq_or_lt with h0 | h0
  · subst h0
    have hmem : Ioo 0 L ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hL)
    exact (intervalIntegral.integral_hasDerivWithinAt_right hint
      ⟨Ioo 0 L, hmem, (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      ((hg 0 ⟨le_rfl, hL.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem Ioo_subset_Icc_self))).mono Icc_subset_Ici_self
  · rcases hξ.2.eq_or_lt with hR | hR
    · subst hR
      have hmem : Ioc 0 ξ ∈ 𝓝[≤] ξ := by
        rw [← Ioi_inter_Iic, Set.inter_comm]
        exact inter_mem_nhdsWithin (Iic ξ) (Ioi_mem_nhds h0)
      exact (intervalIntegral.integral_hasDerivWithinAt_right hint
        ⟨Ioc 0 ξ, hmem, (hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc⟩
        ((hg ξ ⟨h0.le, le_rfl⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset hmem Ioc_subset_Icc_self))).mono Icc_subset_Iic_self
    · exact (intervalIntegral.integral_hasDerivAt_right hint
        ⟨Ioo 0 L, Ioo_mem_nhds h0 hR,
          (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        (hg.continuousAt (Icc_mem_nhds h0 hR))).hasDerivWithinAt

/-- Continuity on `[0, L]` (`0 ≤ L`) of the primitive `y ↦ ∫ s in 0..y, g s` of a continuous
integrand `g`. -/
theorem continuousOn_intervalIntegral_Icc {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ContinuousOn g (Icc 0 L)) :
    ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..y, g s) (Icc 0 L) := by
  have hint : IntegrableOn g (uIcc 0 L) volume := by rw [uIcc_of_le hL]; exact hg.integrableOn_Icc
  simpa only [uIcc_of_le hL] using intervalIntegral.continuousOn_primitive_interval hint

/-! ### Curve kinematics on `[0, L]` -/

/-- Bending curvature `κ(ξ) = φ'(ξ)` along the reference interval `[0, L]`. -/
def curvatureOn (L : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) : ℝ := derivWithin φ (Icc 0 L) ξ
theorem curvatureOn_def (L : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) :
    curvatureOn L φ ξ = derivWithin φ (Icc 0 L) ξ := by rfl
@[simp] theorem curvatureOn_const (L c ξ : ℝ) : curvatureOn L (fun _ ↦ c) ξ = 0 := by
  simp [curvatureOn_def]

/-- Centerline stretch `λ_s(ξ) = √(x_s'(ξ)^2 + z_s'(ξ)^2)` along `[0, L]`. -/
def centerlineStretchOn (L : ℝ) (xs zs : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  centerlineStretch (derivWithin xs (Icc 0 L) ξ) (derivWithin zs (Icc 0 L) ξ)
theorem centerlineStretchOn_def (L : ℝ) (xs zs : ℝ → ℝ) (ξ : ℝ) :
    centerlineStretchOn L xs zs ξ =
      centerlineStretch (derivWithin xs (Icc 0 L) ξ) (derivWithin zs (Icc 0 L) ξ) := by rfl

/-- Biot axial strain `ε_s(ξ) = λ_s(ξ) - 1` along `[0, L]`. -/
def biotStrainOn (L : ℝ) (xs zs : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  biotStrain (derivWithin xs (Icc 0 L) ξ) (derivWithin zs (Icc 0 L) ξ)
theorem biotStrainOn_def (L : ℝ) (xs zs : ℝ → ℝ) (ξ : ℝ) :
    biotStrainOn L xs zs ξ =
      biotStrain (derivWithin xs (Icc 0 L) ξ) (derivWithin zs (Icc 0 L) ξ) := by rfl

/-- Shear distortion angle `χ(ξ) = φ(ξ) + arctan(z_s'(ξ) / x_s'(ξ))` along `[0, L]`. -/
def shearAngleOn (L : ℝ) (xs zs φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  shearAngle (derivWithin xs (Icc 0 L) ξ) (derivWithin zs (Icc 0 L) ξ) (φ ξ)
theorem shearAngleOn_def (L : ℝ) (xs zs φ : ℝ → ℝ) (ξ : ℝ) :
    shearAngleOn L xs zs φ ξ =
      shearAngle (derivWithin xs (Icc 0 L) ξ) (derivWithin zs (Icc 0 L) ξ) (φ ξ) := by rfl

/-- Reissner generalized axial strain `ε(ξ)` along `[0, L]`. -/
def reissnerAxialStrainOn (L : ℝ) (xs zs φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  reissnerAxialStrain (derivWithin xs (Icc 0 L) ξ) (derivWithin zs (Icc 0 L) ξ) (φ ξ)
theorem reissnerAxialStrainOn_def (L : ℝ) (xs zs φ : ℝ → ℝ) (ξ : ℝ) :
    reissnerAxialStrainOn L xs zs φ ξ =
      reissnerAxialStrain (derivWithin xs (Icc 0 L) ξ) (derivWithin zs (Icc 0 L) ξ) (φ ξ) := by rfl

/-- Reissner generalized shear strain `γ(ξ)` along `[0, L]`. -/
def reissnerShearStrainOn (L : ℝ) (xs zs φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  reissnerShearStrain (derivWithin xs (Icc 0 L) ξ) (derivWithin zs (Icc 0 L) ξ) (φ ξ)
theorem reissnerShearStrainOn_def (L : ℝ) (xs zs φ : ℝ → ℝ) (ξ : ℝ) :
    reissnerShearStrainOn L xs zs φ ξ =
      reissnerShearStrain (derivWithin xs (Icc 0 L) ξ) (derivWithin zs (Icc 0 L) ξ) (φ ξ) := by rfl

/-- Evaluation of `curvatureOn L φ ξ` from `HasDerivWithinAt` on `[0, L]` when `0 < L`. -/
theorem curvatureOn_of_hasDerivWithinAt {L ξ κ : ℝ} {φ : ℝ → ℝ}
    (hL : 0 < L) (hξ : ξ ∈ Icc 0 L) (hφ : HasDerivWithinAt φ κ (Icc 0 L) ξ) :
    curvatureOn L φ ξ = κ := by
  rw [curvatureOn_def]; exact hφ.derivWithin (uniqueDiffOn_Icc hL ξ hξ)

/-- Evaluation of `centerlineStretchOn L xs zs ξ` from `HasDerivWithinAt` on `[0, L]` (`0 < L`). -/
theorem centerlineStretchOn_of_hasDerivWithinAt {L ξ vx vz : ℝ} {xs zs : ℝ → ℝ}
    (hL : 0 < L) (hξ : ξ ∈ Icc 0 L)
    (hx : HasDerivWithinAt xs vx (Icc 0 L) ξ) (hz : HasDerivWithinAt zs vz (Icc 0 L) ξ) :
    centerlineStretchOn L xs zs ξ = centerlineStretch vx vz := by
  have hud := uniqueDiffOn_Icc hL ξ hξ
  rw [centerlineStretchOn_def, hx.derivWithin hud, hz.derivWithin hud]

/-- Evaluation of `biotStrainOn L xs zs ξ` from `HasDerivWithinAt` on `[0, L]` when `0 < L`. -/
theorem biotStrainOn_of_hasDerivWithinAt {L ξ vx vz : ℝ} {xs zs : ℝ → ℝ}
    (hL : 0 < L) (hξ : ξ ∈ Icc 0 L)
    (hx : HasDerivWithinAt xs vx (Icc 0 L) ξ) (hz : HasDerivWithinAt zs vz (Icc 0 L) ξ) :
    biotStrainOn L xs zs ξ = biotStrain vx vz := by
  have hud := uniqueDiffOn_Icc hL ξ hξ
  rw [biotStrainOn_def, hx.derivWithin hud, hz.derivWithin hud]

/-- Evaluation of `shearAngleOn L xs zs φ ξ` from `HasDerivWithinAt` on `[0, L]` when `0 < L`. -/
theorem shearAngleOn_of_hasDerivWithinAt {L ξ vx vz : ℝ} {xs zs φ : ℝ → ℝ}
    (hL : 0 < L) (hξ : ξ ∈ Icc 0 L)
    (hx : HasDerivWithinAt xs vx (Icc 0 L) ξ) (hz : HasDerivWithinAt zs vz (Icc 0 L) ξ) :
    shearAngleOn L xs zs φ ξ = shearAngle vx vz (φ ξ) := by
  have hud := uniqueDiffOn_Icc hL ξ hξ
  rw [shearAngleOn_def, hx.derivWithin hud, hz.derivWithin hud]

/-- Evaluation of `reissnerAxialStrainOn L xs zs φ ξ` from `HasDerivWithinAt` on `[0, L]`
(`0 < L`). -/
theorem reissnerAxialStrainOn_of_hasDerivWithinAt {L ξ vx vz : ℝ} {xs zs φ : ℝ → ℝ}
    (hL : 0 < L) (hξ : ξ ∈ Icc 0 L)
    (hx : HasDerivWithinAt xs vx (Icc 0 L) ξ) (hz : HasDerivWithinAt zs vz (Icc 0 L) ξ) :
    reissnerAxialStrainOn L xs zs φ ξ = reissnerAxialStrain vx vz (φ ξ) := by
  have hud := uniqueDiffOn_Icc hL ξ hξ
  rw [reissnerAxialStrainOn_def, hx.derivWithin hud, hz.derivWithin hud]

/-- Evaluation of `reissnerShearStrainOn L xs zs φ ξ` from `HasDerivWithinAt` on `[0, L]`
(`0 < L`). -/
theorem reissnerShearStrainOn_of_hasDerivWithinAt {L ξ vx vz : ℝ} {xs zs φ : ℝ → ℝ}
    (hL : 0 < L) (hξ : ξ ∈ Icc 0 L)
    (hx : HasDerivWithinAt xs vx (Icc 0 L) ξ) (hz : HasDerivWithinAt zs vz (Icc 0 L) ξ) :
    reissnerShearStrainOn L xs zs φ ξ = reissnerShearStrain vx vz (φ ξ) := by
  have hud := uniqueDiffOn_Icc hL ξ hξ
  rw [reissnerShearStrainOn_def, hx.derivWithin hud, hz.derivWithin hud]

/-- Continuity of `curvatureOn L φ` on `[0, L]` for a `C^1` inclination field `φ` when `0 < L`. -/
theorem continuousOn_curvatureOn {L : ℝ} {φ : ℝ → ℝ}
    (hL : 0 < L) (hφ : ContDiffOn ℝ 1 φ (Icc 0 L)) :
    ContinuousOn (curvatureOn L φ) (Icc 0 L) := by
  exact hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hL) le_rfl

/-- Continuity of `reissnerAxialStrainOn L xs zs φ` on `[0, L]` for `C^1` centerline coordinates
and continuous inclination `φ` when `0 < L`. -/
theorem continuousOn_reissnerAxialStrainOn {L : ℝ} {xs zs φ : ℝ → ℝ}
    (hL : 0 < L) (hx : ContDiffOn ℝ 1 xs (Icc 0 L)) (hz : ContDiffOn ℝ 1 zs (Icc 0 L))
    (hφ : ContinuousOn φ (Icc 0 L)) :
    ContinuousOn (reissnerAxialStrainOn L xs zs φ) (Icc 0 L) := by
  have hud := uniqueDiffOn_Icc hL
  have hEq : reissnerAxialStrainOn L xs zs φ =
      fun ξ ↦ derivWithin xs (Icc 0 L) ξ * Real.cos (φ ξ) -
        derivWithin zs (Icc 0 L) ξ * Real.sin (φ ξ) - 1 :=
    funext fun ξ ↦ by rw [reissnerAxialStrainOn_def, reissnerAxialStrain_def]
  rw [hEq]
  exact (((hx.continuousOn_derivWithin hud le_rfl).mul
    (Real.continuous_cos.comp_continuousOn hφ)).sub
    ((hz.continuousOn_derivWithin hud le_rfl).mul
    (Real.continuous_sin.comp_continuousOn hφ))).sub continuousOn_const

/-- Continuity of `reissnerShearStrainOn L xs zs φ` on `[0, L]` for `C^1` centerline coordinates
and continuous inclination `φ` when `0 < L`. -/
theorem continuousOn_reissnerShearStrainOn {L : ℝ} {xs zs φ : ℝ → ℝ}
    (hL : 0 < L) (hx : ContDiffOn ℝ 1 xs (Icc 0 L)) (hz : ContDiffOn ℝ 1 zs (Icc 0 L))
    (hφ : ContinuousOn φ (Icc 0 L)) :
    ContinuousOn (reissnerShearStrainOn L xs zs φ) (Icc 0 L) := by
  have hud := uniqueDiffOn_Icc hL
  have hEq : reissnerShearStrainOn L xs zs φ =
      fun ξ ↦ derivWithin xs (Icc 0 L) ξ * Real.sin (φ ξ) +
        derivWithin zs (Icc 0 L) ξ * Real.cos (φ ξ) :=
    funext fun ξ ↦ by rw [reissnerShearStrainOn_def, reissnerShearStrain_def]
  rw [hEq]
  exact ((hx.continuousOn_derivWithin hud le_rfl).mul
    (Real.continuous_sin.comp_continuousOn hφ)).add
    ((hz.continuousOn_derivWithin hud le_rfl).mul (Real.continuous_cos.comp_continuousOn hφ))

/-- An undeformed horizontal beam `x_s(ξ) = ξ, z_s(ξ) = 0` on `[0, L]` (`0 < L`) has unit
centerline stretch `λ_s(ξ) = 1`. -/
theorem centerlineStretchOn_undeformed {L ξ : ℝ} (hL : 0 < L) (hξ : ξ ∈ Icc 0 L) :
    centerlineStretchOn L (fun s ↦ s) (fun _ ↦ 0) ξ = 1 := by
  have hid : HasDerivWithinAt (fun s : ℝ ↦ s) 1 (Icc 0 L) ξ := hasDerivWithinAt_id ξ (Icc 0 L)
  rw [centerlineStretchOn_of_hasDerivWithinAt hL hξ hid (hasDerivWithinAt_const ξ (Icc 0 L) 0),
    centerlineStretch_one_zero]

/-- An undeformed horizontal beam `x_s(ξ) = ξ, z_s(ξ) = 0` on `[0, L]` (`0 < L`) has zero Biot
strain `ε_s(ξ) = 0`. -/
theorem biotStrainOn_undeformed {L ξ : ℝ} (hL : 0 < L) (hξ : ξ ∈ Icc 0 L) :
    biotStrainOn L (fun s ↦ s) (fun _ ↦ 0) ξ = 0 := by
  have hid : HasDerivWithinAt (fun s : ℝ ↦ s) 1 (Icc 0 L) ξ := hasDerivWithinAt_id ξ (Icc 0 L)
  rw [biotStrainOn_of_hasDerivWithinAt hL hξ hid (hasDerivWithinAt_const ξ (Icc 0 L) 0),
    biotStrain_one_zero]

/-- An undeformed horizontal beam `x_s(ξ) = ξ, z_s(ξ) = 0, φ(ξ) = 0` on `[0, L]` (`0 < L`) has
zero Reissner axial strain `ε(ξ) = 0`. -/
theorem reissnerAxialStrainOn_undeformed {L ξ : ℝ} (hL : 0 < L) (hξ : ξ ∈ Icc 0 L) :
    reissnerAxialStrainOn L (fun s ↦ s) (fun _ ↦ 0) (fun _ ↦ 0) ξ = 0 := by
  have hid : HasDerivWithinAt (fun s : ℝ ↦ s) 1 (Icc 0 L) ξ := hasDerivWithinAt_id ξ (Icc 0 L)
  rw [reissnerAxialStrainOn_of_hasDerivWithinAt hL hξ hid (hasDerivWithinAt_const ξ (Icc 0 L) 0),
    reissnerAxialStrain_undeformed]

@[simp, grind =] theorem reissnerShearStrainOn_undeformed (L ξ : ℝ) :
    reissnerShearStrainOn L (fun s ↦ s) (fun _ ↦ 0) (fun _ ↦ 0) ξ = 0 := by
  simp [reissnerShearStrainOn_def, reissnerShearStrain_def]
@[simp, grind =] theorem shearAngleOn_undeformed (L ξ : ℝ) :
    shearAngleOn L (fun s ↦ s) (fun _ ↦ 0) (fun _ ↦ 0) ξ = 0 := by simp [shearAngleOn_def]

/-- Complete kinematic benchmark for the undeformed horizontal beam
`x_s(ξ) = ξ, z_s(ξ) = 0, φ(ξ) = 0` on `[0, L]` (`0 < L`):
`λ_s = 1`, `ε = 0`, `ε_s = 0`, `γ = 0`, `χ = 0`, and `κ = 0`. -/
theorem undeformed_beam_strains {L ξ : ℝ} (hL : 0 < L) (hξ : ξ ∈ Icc 0 L) :
    centerlineStretchOn L (fun s ↦ s) (fun _ ↦ 0) ξ = 1 ∧
      reissnerAxialStrainOn L (fun s ↦ s) (fun _ ↦ 0) (fun _ ↦ 0) ξ = 0 ∧
      biotStrainOn L (fun s ↦ s) (fun _ ↦ 0) ξ = 0 ∧
      reissnerShearStrainOn L (fun s ↦ s) (fun _ ↦ 0) (fun _ ↦ 0) ξ = 0 ∧
      shearAngleOn L (fun s ↦ s) (fun _ ↦ 0) (fun _ ↦ 0) ξ = 0 ∧
      curvatureOn L (fun _ ↦ 0) ξ = 0 :=
  ⟨centerlineStretchOn_undeformed hL hξ, reissnerAxialStrainOn_undeformed hL hξ,
    biotStrainOn_undeformed hL hξ, reissnerShearStrainOn_undeformed L ξ,
    shearAngleOn_undeformed L ξ, curvatureOn_const L 0 ξ⟩

/-! ### Strain energy densities and sectional constitutive laws -/

/-- Quadratic elastic strain energy density per unit undeformed length in the Reissner model:
`E_int = (1 / 2) EA ε^2 + (1 / 2) GA_s γ^2 + (1 / 2) EI κ^2`. -/
def reissnerEnergyDensity (S : SectionStiffness) (ε γ κ : ℝ) : ℝ :=
  (1 / 2) * S.axial * ε ^ 2 + (1 / 2) * S.shear * γ ^ 2 + (1 / 2) * S.bending * κ ^ 2
theorem reissnerEnergyDensity_def (S : SectionStiffness) (ε γ κ : ℝ) :
    reissnerEnergyDensity S ε γ κ =
      (1 / 2) * S.axial * ε ^ 2 + (1 / 2) * S.shear * γ ^ 2 + (1 / 2) * S.bending * κ ^ 2 := by rfl
@[simp, grind =] theorem reissnerEnergyDensity_zero (S : SectionStiffness) :
    reissnerEnergyDensity S 0 0 0 = 0 := by simp [reissnerEnergyDensity_def]

/-- Reissner sectional normal force `N = EA ε` perpendicular to the deformed cross section. -/
def reissnerSecNormal (S : SectionStiffness) (ε : ℝ) : ℝ := S.axial * ε
theorem reissnerSecNormal_def (S : SectionStiffness) (ε : ℝ) :
    reissnerSecNormal S ε = S.axial * ε := by rfl
@[simp, grind =] theorem reissnerSecNormal_zero (S : SectionStiffness) :
    reissnerSecNormal S 0 = 0 := by simp [reissnerSecNormal_def]

/-- Reissner sectional shear force `Q = GA_s γ` parallel to the deformed cross section. -/
def reissnerSecShear (S : SectionStiffness) (γ : ℝ) : ℝ := S.shear * γ
theorem reissnerSecShear_def (S : SectionStiffness) (γ : ℝ) :
    reissnerSecShear S γ = S.shear * γ := by rfl
@[simp, grind =] theorem reissnerSecShear_zero (S : SectionStiffness) :
    reissnerSecShear S 0 = 0 := by simp [reissnerSecShear_def]

/-- Sectional bending moment `M = EI κ`, shared by the Reissner and Ziegler formulations. -/
def secMoment (S : SectionStiffness) (κ : ℝ) : ℝ := S.bending * κ
theorem secMoment_def (S : SectionStiffness) (κ : ℝ) : secMoment S κ = S.bending * κ := by rfl
@[simp, grind =] theorem secMoment_zero (S : SectionStiffness) : secMoment S 0 = 0 := by
  simp [secMoment_def]

/-- Work-conjugacy `∂E_int / ∂ε = N = EA ε` for the Reissner strain energy density. -/
theorem hasDerivAt_reissnerEnergyDensity_axial (S : SectionStiffness) (ε γ κ : ℝ) :
    HasDerivAt (fun e ↦ reissnerEnergyDensity S e γ κ) (reissnerSecNormal S ε) ε := by
  have h1 : HasDerivAt (fun e : ℝ ↦ (1 / 2) * S.axial * e ^ 2) (S.axial * ε) ε :=
    ((hasDerivAt_pow 2 ε).const_mul ((1 / 2) * S.axial)).congr_deriv (by ring)
  simpa [reissnerEnergyDensity_def, reissnerSecNormal_def] using
    (h1.add_const ((1 / 2) * S.shear * γ ^ 2)).add_const ((1 / 2) * S.bending * κ ^ 2)

/-- Work-conjugacy `∂E_int / ∂γ = Q = GA_s γ` for the Reissner strain energy density. -/
theorem hasDerivAt_reissnerEnergyDensity_shear (S : SectionStiffness) (ε γ κ : ℝ) :
    HasDerivAt (fun g ↦ reissnerEnergyDensity S ε g κ) (reissnerSecShear S γ) γ := by
  have h1 : HasDerivAt (fun g : ℝ ↦ (1 / 2) * S.shear * g ^ 2) (S.shear * γ) γ :=
    ((hasDerivAt_pow 2 γ).const_mul ((1 / 2) * S.shear)).congr_deriv (by ring)
  simpa [reissnerEnergyDensity_def, reissnerSecShear_def] using
    (h1.const_add ((1 / 2) * S.axial * ε ^ 2)).add_const ((1 / 2) * S.bending * κ ^ 2)

/-- Work-conjugacy `∂E_int / ∂κ = M = EI κ` for the Reissner strain energy density. -/
theorem hasDerivAt_reissnerEnergyDensity_bending (S : SectionStiffness) (ε γ κ : ℝ) :
    HasDerivAt (fun k ↦ reissnerEnergyDensity S ε γ k) (secMoment S κ) κ := by
  have h1 : HasDerivAt (fun k : ℝ ↦ (1 / 2) * S.bending * k ^ 2) (S.bending * κ) κ :=
    ((hasDerivAt_pow 2 κ).const_mul ((1 / 2) * S.bending)).congr_deriv (by ring)
  simpa [reissnerEnergyDensity_def, secMoment_def] using
    h1.const_add ((1 / 2) * S.axial * ε ^ 2 + (1 / 2) * S.shear * γ ^ 2)

/-- Reissner strain energy density is nonnegative for a positive section. -/
theorem reissnerEnergyDensity_nonneg {S : SectionStiffness} (hS : S.IsPositive) (ε γ κ : ℝ) :
    0 ≤ reissnerEnergyDensity S ε γ κ := by
  have ha := S.axial_pos hS; have hs := S.shear_pos hS; have hb := S.bending_pos hS
  rw [reissnerEnergyDensity_def]; positivity

/-- For a positive section, Reissner strain energy density vanishes iff `(ε, γ, κ) = 0`. -/
theorem reissnerEnergyDensity_eq_zero_iff {S : SectionStiffness} (hS : S.IsPositive)
    (ε γ κ : ℝ) :
    reissnerEnergyDensity S ε γ κ = 0 ↔ ε = 0 ∧ γ = 0 ∧ κ = 0 := by
  have ha := S.axial_pos hS; have hs := S.shear_pos hS; have hb := S.bending_pos hS
  constructor
  · intro h0
    rw [reissnerEnergyDensity_def] at h0
    have hε2 : ε ^ 2 ≤ 0 := by nlinarith [sq_nonneg γ, sq_nonneg κ]
    have hγ2 : γ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ε, sq_nonneg κ]
    have hκ2 : κ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ε, sq_nonneg γ]
    exact ⟨sq_eq_zero_iff.mp (le_antisymm hε2 (sq_nonneg ε)),
      sq_eq_zero_iff.mp (le_antisymm hγ2 (sq_nonneg γ)),
      sq_eq_zero_iff.mp (le_antisymm hκ2 (sq_nonneg κ))⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact reissnerEnergyDensity_zero S

/-- For a positive section, Reissner strain energy density is strictly positive iff `(ε, γ, κ)` is
nonzero. -/
theorem reissnerEnergyDensity_pos_iff {S : SectionStiffness} (hS : S.IsPositive) (ε γ κ : ℝ) :
    0 < reissnerEnergyDensity S ε γ κ ↔ ε ≠ 0 ∨ γ ≠ 0 ∨ κ ≠ 0 := by
  rw [(reissnerEnergyDensity_nonneg hS ε γ κ).lt_iff_ne', Ne, reissnerEnergyDensity_eq_zero_iff hS]
  tauto

/-- Inversion of the Reissner normal sectional law `N = EA ε ↔ ε = N / EA` when `EA ≠ 0`. -/
theorem reissnerSecNormal_eq_iff_div {S : SectionStiffness} (ha : S.axial ≠ 0) (ε N : ℝ) :
    reissnerSecNormal S ε = N ↔ ε = N / S.axial := by
  rw [reissnerSecNormal_def, eq_comm, eq_div_iff ha, mul_comm, eq_comm]
/-- Inversion of the Reissner shear sectional law `Q = GA_s γ ↔ γ = Q / GA_s` when `GA_s ≠ 0`. -/
theorem reissnerSecShear_eq_iff_div {S : SectionStiffness} (hs : S.shear ≠ 0) (γ Q : ℝ) :
    reissnerSecShear S γ = Q ↔ γ = Q / S.shear := by
  rw [reissnerSecShear_def, eq_comm, eq_div_iff hs, mul_comm, eq_comm]
/-- Inversion of the bending sectional law `M = EI κ ↔ κ = M / EI` when `EI ≠ 0`. -/
theorem secMoment_eq_iff_div {S : SectionStiffness} (hb : S.bending ≠ 0) (κ M : ℝ) :
    secMoment S κ = M ↔ κ = M / S.bending := by
  rw [secMoment_def, eq_comm, eq_div_iff hb, mul_comm, eq_comm]

/-- Quadratic elastic strain energy density per unit undeformed length in the Ziegler model:
`E_int = (1 / 2) EA ε_s^2 + (1 / 2) GA_s χ^2 + (1 / 2) EI κ^2`. -/
def zieglerEnergyDensity (S : SectionStiffness) (εs χ κ : ℝ) : ℝ :=
  (1 / 2) * S.axial * εs ^ 2 + (1 / 2) * S.shear * χ ^ 2 + (1 / 2) * S.bending * κ ^ 2
theorem zieglerEnergyDensity_def (S : SectionStiffness) (εs χ κ : ℝ) :
    zieglerEnergyDensity S εs χ κ =
      (1 / 2) * S.axial * εs ^ 2 + (1 / 2) * S.shear * χ ^ 2 + (1 / 2) * S.bending * κ ^ 2 := by
  rfl
@[simp, grind =] theorem zieglerEnergyDensity_zero (S : SectionStiffness) :
    zieglerEnergyDensity S 0 0 0 = 0 := by simp [zieglerEnergyDensity_def]

/-- Ziegler sectional normal force `Ñ = EA ε_s` tangent to the deformed centerline. -/
def zieglerSecNormal (S : SectionStiffness) (εs : ℝ) : ℝ := S.axial * εs
theorem zieglerSecNormal_def (S : SectionStiffness) (εs : ℝ) :
    zieglerSecNormal S εs = S.axial * εs := by rfl
@[simp, grind =] theorem zieglerSecNormal_zero (S : SectionStiffness) :
    zieglerSecNormal S 0 = 0 := by simp [zieglerSecNormal_def]

/-- Ziegler shear-angle work-conjugate generalized force `Q̃ = GA_s χ`. -/
def zieglerSecShearConj (S : SectionStiffness) (χ : ℝ) : ℝ := S.shear * χ
theorem zieglerSecShearConj_def (S : SectionStiffness) (χ : ℝ) :
    zieglerSecShearConj S χ = S.shear * χ := by rfl
@[simp, grind =] theorem zieglerSecShearConj_zero (S : SectionStiffness) :
    zieglerSecShearConj S 0 = 0 := by simp [zieglerSecShearConj_def]

/-- Ziegler true shear force `Q^* = GA_s χ / λ_s` acting perpendicular to the deformed
centerline. -/
def zieglerTrueShearForce (S : SectionStiffness) (χ lam : ℝ) : ℝ := S.shear * χ / lam
theorem zieglerTrueShearForce_def (S : SectionStiffness) (χ lam : ℝ) :
    zieglerTrueShearForce S χ lam = S.shear * χ / lam := by rfl
@[simp, grind =] theorem zieglerTrueShearForce_zero_left (S : SectionStiffness) (lam : ℝ) :
    zieglerTrueShearForce S 0 lam = 0 := by simp [zieglerTrueShearForce_def]
/-- Relation `Q^* = Q̃ / λ_s` between the true shear force and the shear-angle conjugate force. -/
theorem zieglerTrueShearForce_eq_div (S : SectionStiffness) (χ lam : ℝ) :
    zieglerTrueShearForce S χ lam = zieglerSecShearConj S χ / lam := by rfl

/-- Work-conjugacy `∂E_int / ∂ε_s = Ñ = EA ε_s` for the Ziegler strain energy density. -/
theorem hasDerivAt_zieglerEnergyDensity_axial (S : SectionStiffness) (εs χ κ : ℝ) :
    HasDerivAt (fun e ↦ zieglerEnergyDensity S e χ κ) (zieglerSecNormal S εs) εs := by
  exact hasDerivAt_reissnerEnergyDensity_axial S εs χ κ
/-- Work-conjugacy `∂E_int / ∂χ = Q̃ = GA_s χ` for the Ziegler strain energy density. -/
theorem hasDerivAt_zieglerEnergyDensity_shear (S : SectionStiffness) (εs χ κ : ℝ) :
    HasDerivAt (fun c ↦ zieglerEnergyDensity S εs c κ) (zieglerSecShearConj S χ) χ := by
  exact hasDerivAt_reissnerEnergyDensity_shear S εs χ κ
/-- Work-conjugacy `∂E_int / ∂κ = M = EI κ` for the Ziegler strain energy density. -/
theorem hasDerivAt_zieglerEnergyDensity_bending (S : SectionStiffness) (εs χ κ : ℝ) :
    HasDerivAt (fun k ↦ zieglerEnergyDensity S εs χ k) (secMoment S κ) κ := by
  exact hasDerivAt_reissnerEnergyDensity_bending S εs χ κ

/-- Ziegler strain energy density is nonnegative for a positive section. -/
theorem zieglerEnergyDensity_nonneg {S : SectionStiffness} (hS : S.IsPositive) (εs χ κ : ℝ) :
    0 ≤ zieglerEnergyDensity S εs χ κ := by exact reissnerEnergyDensity_nonneg hS εs χ κ
/-- For a positive section, Ziegler strain energy density vanishes iff `(ε_s, χ, κ) = 0`. -/
theorem zieglerEnergyDensity_eq_zero_iff {S : SectionStiffness} (hS : S.IsPositive)
    (εs χ κ : ℝ) :
    zieglerEnergyDensity S εs χ κ = 0 ↔ εs = 0 ∧ χ = 0 ∧ κ = 0 := by
  exact reissnerEnergyDensity_eq_zero_iff hS εs χ κ
/-- For a positive section, Ziegler strain energy density is strictly positive iff `(ε_s, χ, κ)` is
nonzero. -/
theorem zieglerEnergyDensity_pos_iff {S : SectionStiffness} (hS : S.IsPositive) (εs χ κ : ℝ) :
    0 < zieglerEnergyDensity S εs χ κ ↔ εs ≠ 0 ∨ χ ≠ 0 ∨ κ ≠ 0 := by
  exact reissnerEnergyDensity_pos_iff hS εs χ κ

/-- Inversion of the Ziegler normal sectional law `Ñ = EA ε_s ↔ ε_s = Ñ / EA` when `EA ≠ 0`. -/
theorem zieglerSecNormal_eq_iff_div {S : SectionStiffness} (ha : S.axial ≠ 0) (εs Nt : ℝ) :
    zieglerSecNormal S εs = Nt ↔ εs = Nt / S.axial := by
  exact reissnerSecNormal_eq_iff_div ha εs Nt
/-- Inversion of the Ziegler conjugate shear law `Q̃ = GA_s χ ↔ χ = Q̃ / GA_s` when `GA_s ≠ 0`. -/
theorem zieglerSecShearConj_eq_iff_div {S : SectionStiffness} (hs : S.shear ≠ 0) (χ Qt : ℝ) :
    zieglerSecShearConj S χ = Qt ↔ χ = Qt / S.shear := by
  exact reissnerSecShear_eq_iff_div hs χ Qt
/-- Inversion of the Ziegler true shear law `Q^* = GA_s χ / λ_s ↔ χ = λ_s Q^* / GA_s` when
`GA_s ≠ 0` and `λ_s ≠ 0`. -/
theorem zieglerTrueShearForce_eq_iff {S : SectionStiffness} (hs : S.shear ≠ 0)
    {lam : ℝ} (hlam : lam ≠ 0) (χ Qstar : ℝ) :
    zieglerTrueShearForce S χ lam = Qstar ↔ χ = lam * Qstar / S.shear := by
  rw [zieglerTrueShearForce_def, div_eq_iff hlam]
  constructor
  · intro h; rw [eq_div_iff hs]; linarith
  · intro h; rw [h, mul_div_cancel₀ _ hs]; ring

/-- Kirchhoff coincidence of strain energy densities: when `0 < vx` and `shearAngle vx vz φ = 0`
(sections normal to the deformed centerline), the Reissner and Ziegler strain energy densities
coincide identically. -/
theorem reissnerEnergyDensity_eq_zieglerEnergyDensity_of_shearAngle_eq_zero
    (S : SectionStiffness) {vx : ℝ} (hvx : 0 < vx) {vz φ : ℝ} (κ : ℝ)
    (hχ : shearAngle vx vz φ = 0) :
    reissnerEnergyDensity S (reissnerAxialStrain vx vz φ) (reissnerShearStrain vx vz φ) κ =
      zieglerEnergyDensity S (biotStrain vx vz) (shearAngle vx vz φ) κ := by
  rw [reissnerAxialStrain_eq_biotStrain_of_shearAngle_eq_zero hvx hχ,
    reissnerShearStrain_eq_zero_of_shearAngle_eq_zero hvx hχ, hχ,
    reissnerEnergyDensity_def, zieglerEnergyDensity_def]

/-! ### Distributed load resultants and integrated internal forces -/

/-- Partial distributed-load resultant `P(ξ) = ∫_0^ξ p(s) ds` from the left beam end `0` to `ξ`. -/
def loadResultant (p : ℝ → ℝ) (ξ : ℝ) : ℝ := ∫ s in (0 : ℝ)..ξ, p s
theorem loadResultant_def (p : ℝ → ℝ) (ξ : ℝ) :
    loadResultant p ξ = ∫ s in (0 : ℝ)..ξ, p s := by rfl
@[simp, grind =] theorem loadResultant_zero (p : ℝ → ℝ) : loadResultant p 0 = 0 := by
  simp [loadResultant_def]
@[simp, grind =] theorem loadResultant_zero_fn (ξ : ℝ) : loadResultant (fun _ ↦ 0) ξ = 0 := by
  simp [loadResultant_def]
@[simp] theorem loadResultant_const (c ξ : ℝ) : loadResultant (fun _ ↦ c) ξ = c * ξ := by
  rw [loadResultant_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- Fundamental theorem of calculus for `loadResultant p` on `[0, L]` (`0 < L`) when `p` is
continuous on `[0, L]`. -/
theorem hasDerivWithinAt_loadResultant_Icc {L ξ : ℝ} {p : ℝ → ℝ}
    (hL : 0 < L) (hp : ContinuousOn p (Icc 0 L)) (hξ : ξ ∈ Icc 0 L) :
    HasDerivWithinAt (loadResultant p) (p ξ) (Icc 0 L) ξ := by
  exact intervalIntegral_hasDerivWithinAt_right_Icc hL hp hξ

/-- Derivative `P'(ξ) = p(ξ)` of `loadResultant p` within `[0, L]` (`0 < L`). -/
theorem derivWithin_loadResultant_Icc {L ξ : ℝ} {p : ℝ → ℝ}
    (hL : 0 < L) (hp : ContinuousOn p (Icc 0 L)) (hξ : ξ ∈ Icc 0 L) :
    derivWithin (loadResultant p) (Icc 0 L) ξ = p ξ :=
  (hasDerivWithinAt_loadResultant_Icc hL hp hξ).derivWithin (uniqueDiffOn_Icc hL ξ hξ)

/-- Distributed-load contribution `M_p(ξ)` to the internal bending moment along `[0, L]`:
`M_p(ξ) = -∫_0^ξ m(s) ds + ∫_0^ξ P_x(s) z_s'(s) ds - ∫_0^ξ P_z(s) x_s'(s) ds`. -/
def distMomentResultant (L : ℝ) (px pz m xs zs : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -(∫ s in (0 : ℝ)..ξ, m s) +
    (∫ s in (0 : ℝ)..ξ, loadResultant px s * derivWithin zs (Icc 0 L) s) -
    (∫ s in (0 : ℝ)..ξ, loadResultant pz s * derivWithin xs (Icc 0 L) s)
theorem distMomentResultant_def (L : ℝ) (px pz m xs zs : ℝ → ℝ) (ξ : ℝ) :
    distMomentResultant L px pz m xs zs ξ =
      -(∫ s in (0 : ℝ)..ξ, m s) +
        (∫ s in (0 : ℝ)..ξ, loadResultant px s * derivWithin zs (Icc 0 L) s) -
        (∫ s in (0 : ℝ)..ξ, loadResultant pz s * derivWithin xs (Icc 0 L) s) := by rfl
@[simp, grind =] theorem distMomentResultant_zero (L : ℝ) (px pz m xs zs : ℝ → ℝ) :
    distMomentResultant L px pz m xs zs 0 = 0 := by simp [distMomentResultant_def]
/-- When all distributed load intensities vanish, `distMomentResultant` vanishes identically. -/
@[grind =] theorem distMomentResultant_zero_loads (L : ℝ) (xs zs : ℝ → ℝ) (ξ : ℝ) :
    distMomentResultant L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) xs zs ξ = 0 := by
  simp [distMomentResultant_def]
@[simp, grind =] theorem distMomentResultant_pure_moment (L : ℝ) (m xs zs : ℝ → ℝ) (ξ : ℝ) :
    distMomentResultant L (fun _ ↦ 0) (fun _ ↦ 0) m xs zs ξ = -loadResultant m ξ := by
  simp [distMomentResultant_def, loadResultant_def]

/-- Differentiation of `distMomentResultant` within `[0, L]` (`0 < L`) for continuous
distributed loads `(px, pz, m)` and `C^1` centerline coordinates `(xs, zs)`:
`M_p'(ξ) = -m(ξ) + P_x(ξ) z_s'(ξ) - P_z(ξ) x_s'(ξ)`. -/
theorem hasDerivWithinAt_distMomentResultant_Icc {L ξ : ℝ} {px pz m xs zs : ℝ → ℝ}
    (hL : 0 < L) (hpx : ContinuousOn px (Icc 0 L)) (hpz : ContinuousOn pz (Icc 0 L))
    (hm : ContinuousOn m (Icc 0 L)) (hxs : ContDiffOn ℝ 1 xs (Icc 0 L))
    (hzs : ContDiffOn ℝ 1 zs (Icc 0 L)) (hξ : ξ ∈ Icc 0 L) :
    HasDerivWithinAt (distMomentResultant L px pz m xs zs)
      (-m ξ + loadResultant px ξ * derivWithin zs (Icc 0 L) ξ -
        loadResultant pz ξ * derivWithin xs (Icc 0 L) ξ) (Icc 0 L) ξ := by
  have hud := uniqueDiffOn_Icc hL
  have hcPx : ContinuousOn (loadResultant px) (Icc 0 L) :=
    continuousOn_intervalIntegral_Icc hL.le hpx
  have hcPz : ContinuousOn (loadResultant pz) (Icc 0 L) :=
    continuousOn_intervalIntegral_Icc hL.le hpz
  have hdm := (intervalIntegral_hasDerivWithinAt_right_Icc hL hm hξ).neg
  have hdx := intervalIntegral_hasDerivWithinAt_right_Icc hL
    (hcPx.mul (hzs.continuousOn_derivWithin hud le_rfl)) hξ
  have hdz := intervalIntegral_hasDerivWithinAt_right_Icc hL
    (hcPz.mul (hxs.continuousOn_derivWithin hud le_rfl)) hξ
  exact (hdm.add hdx).sub hdz

/-- Integrated Reissner internal normal force `N = -(X_ab + P_x) cos φ + (Z_ab + P_z) sin φ`. -/
def reissnerIntNormal (Xab Zab Px Pz φ : ℝ) : ℝ :=
  -(Xab + Px) * Real.cos φ + (Zab + Pz) * Real.sin φ
theorem reissnerIntNormal_def (Xab Zab Px Pz φ : ℝ) :
    reissnerIntNormal Xab Zab Px Pz φ =
      -(Xab + Px) * Real.cos φ + (Zab + Pz) * Real.sin φ := by rfl

/-- Integrated Reissner internal shear force `Q = -(X_ab + P_x) sin φ - (Z_ab + P_z) cos φ`. -/
def reissnerIntShear (Xab Zab Px Pz φ : ℝ) : ℝ :=
  -(Xab + Px) * Real.sin φ - (Zab + Pz) * Real.cos φ
theorem reissnerIntShear_def (Xab Zab Px Pz φ : ℝ) :
    reissnerIntShear Xab Zab Px Pz φ =
      -(Xab + Px) * Real.sin φ - (Zab + Pz) * Real.cos φ := by rfl

/-- Integrated internal bending moment
`M = -M_ab + X_ab (z - z_a) - Z_ab (x - x_a) + M_p`, shared by the Reissner and Ziegler
formulations. -/
def intBendingMoment (Xab Zab Mab xa za x z Mp : ℝ) : ℝ :=
  -Mab + Xab * (z - za) - Zab * (x - xa) + Mp
theorem intBendingMoment_def (Xab Zab Mab xa za x z Mp : ℝ) :
    intBendingMoment Xab Zab Mab xa za x z Mp =
      -Mab + Xab * (z - za) - Zab * (x - xa) + Mp := by rfl
@[simp, grind =] theorem intBendingMoment_left_end (Xab Zab Mab xa za : ℝ) :
    intBendingMoment Xab Zab Mab xa za xa za 0 = -Mab := by simp [intBendingMoment_def]

/-- Integrated Ziegler centerline-tangent normal force
`Ñ = -(X_ab + P_x) cos(φ - χ) + (Z_ab + P_z) sin(φ - χ)`. -/
def zieglerIntNormal (Xab Zab Px Pz φ χ : ℝ) : ℝ :=
  -(Xab + Px) * Real.cos (φ - χ) + (Zab + Pz) * Real.sin (φ - χ)
theorem zieglerIntNormal_def (Xab Zab Px Pz φ χ : ℝ) :
    zieglerIntNormal Xab Zab Px Pz φ χ =
      -(Xab + Px) * Real.cos (φ - χ) + (Zab + Pz) * Real.sin (φ - χ) := by rfl

/-- Integrated Ziegler true shear force perpendicular to the centerline:
`Q^* = -(X_ab + P_x) sin(φ - χ) - (Z_ab + P_z) cos(φ - χ)`. -/
def zieglerIntTrueShear (Xab Zab Px Pz φ χ : ℝ) : ℝ :=
  -(Xab + Px) * Real.sin (φ - χ) - (Zab + Pz) * Real.cos (φ - χ)
theorem zieglerIntTrueShear_def (Xab Zab Px Pz φ χ : ℝ) :
    zieglerIntTrueShear Xab Zab Px Pz φ χ =
      -(Xab + Px) * Real.sin (φ - χ) - (Zab + Pz) * Real.cos (φ - χ) := by rfl

/-- Horizontal global force reconstruction `N cos φ + Q sin φ = -(X_ab + P_x)`. -/
@[simp, grind =] theorem reissnerIntNormal_cos_add_shear_sin (Xab Zab Px Pz φ : ℝ) :
    reissnerIntNormal Xab Zab Px Pz φ * Real.cos φ +
      reissnerIntShear Xab Zab Px Pz φ * Real.sin φ = -(Xab + Px) := by
  rw [reissnerIntNormal_def, reissnerIntShear_def]
  calc (-(Xab + Px) * Real.cos φ + (Zab + Pz) * Real.sin φ) * Real.cos φ +
        (-(Xab + Px) * Real.sin φ - (Zab + Pz) * Real.cos φ) * Real.sin φ
      = -(Xab + Px) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = -(Xab + Px) := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Vertical global force projection `-(N sin φ) + Q cos φ = -(Z_ab + P_z)`. -/
@[simp, grind =] theorem neg_reissnerIntNormal_sin_add_shear_cos (Xab Zab Px Pz φ : ℝ) :
    -(reissnerIntNormal Xab Zab Px Pz φ * Real.sin φ) +
      reissnerIntShear Xab Zab Px Pz φ * Real.cos φ = -(Zab + Pz) := by
  rw [reissnerIntNormal_def, reissnerIntShear_def]
  calc -((-(Xab + Px) * Real.cos φ + (Zab + Pz) * Real.sin φ) * Real.sin φ) +
        (-(Xab + Px) * Real.sin φ - (Zab + Pz) * Real.cos φ) * Real.cos φ
      = -(Zab + Pz) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = -(Zab + Pz) := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Opposite-sign vertical global force projection `N sin φ - Q cos φ = Z_ab + P_z` matching
`(N sin φ - Q cos φ)' = p_z`. -/
@[simp, grind =] theorem reissnerIntNormal_sin_sub_shear_cos (Xab Zab Px Pz φ : ℝ) :
    reissnerIntNormal Xab Zab Px Pz φ * Real.sin φ -
      reissnerIntShear Xab Zab Px Pz φ * Real.cos φ = Zab + Pz := by
  linarith [neg_reissnerIntNormal_sin_add_shear_cos Xab Zab Px Pz φ]

/-- Euclidean norm invariance `N^2 + Q^2 = (X_ab + P_x)^2 + (Z_ab + P_z)^2` of the integrated
Reissner internal forces. -/
@[simp, grind =] theorem reissnerIntNormal_sq_add_shear_sq (Xab Zab Px Pz φ : ℝ) :
    reissnerIntNormal Xab Zab Px Pz φ ^ 2 + reissnerIntShear Xab Zab Px Pz φ ^ 2 =
      (Xab + Px) ^ 2 + (Zab + Pz) ^ 2 := by
  rw [reissnerIntNormal_def, reissnerIntShear_def]
  calc (-(Xab + Px) * Real.cos φ + (Zab + Pz) * Real.sin φ) ^ 2 +
        (-(Xab + Px) * Real.sin φ - (Zab + Pz) * Real.cos φ) ^ 2
      = ((Xab + Px) ^ 2 + (Zab + Pz) ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = (Xab + Px) ^ 2 + (Zab + Pz) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- The Ziegler integrated normal force `Ñ` equals the Reissner integrated normal force
evaluated at the centerline inclination angle `φ - χ`. -/
@[grind =] theorem zieglerIntNormal_eq_reissnerIntNormal_sub (Xab Zab Px Pz φ χ : ℝ) :
    zieglerIntNormal Xab Zab Px Pz φ χ = reissnerIntNormal Xab Zab Px Pz (φ - χ) := by rfl

/-- The Ziegler integrated true shear force `Q^*` equals the Reissner integrated shear force
evaluated at the centerline inclination angle `φ - χ`. -/
@[grind =] theorem zieglerIntTrueShear_eq_reissnerIntShear_sub (Xab Zab Px Pz φ χ : ℝ) :
    zieglerIntTrueShear Xab Zab Px Pz φ χ = reissnerIntShear Xab Zab Px Pz (φ - χ) := by rfl

/-- Horizontal global force reconstruction `Ñ cos(φ - χ) + Q^* sin(φ - χ) = -(X_ab + P_x)`. -/
@[simp, grind =] theorem zieglerIntNormal_cos_add_trueShear_sin (Xab Zab Px Pz φ χ : ℝ) :
    zieglerIntNormal Xab Zab Px Pz φ χ * Real.cos (φ - χ) +
      zieglerIntTrueShear Xab Zab Px Pz φ χ * Real.sin (φ - χ) = -(Xab + Px) := by
  exact reissnerIntNormal_cos_add_shear_sin Xab Zab Px Pz (φ - χ)

/-- Vertical global force projection `-(Ñ sin(φ - χ)) + Q^* cos(φ - χ) = -(Z_ab + P_z)`. -/
@[simp, grind =] theorem neg_zieglerIntNormal_sin_add_trueShear_cos (Xab Zab Px Pz φ χ : ℝ) :
    -(zieglerIntNormal Xab Zab Px Pz φ χ * Real.sin (φ - χ)) +
      zieglerIntTrueShear Xab Zab Px Pz φ χ * Real.cos (φ - χ) = -(Zab + Pz) := by
  exact neg_reissnerIntNormal_sin_add_shear_cos Xab Zab Px Pz (φ - χ)

/-- Opposite-sign vertical global force projection `Ñ sin(φ - χ) - Q^* cos(φ - χ) = Z_ab + P_z`. -/
@[simp, grind =] theorem zieglerIntNormal_sin_sub_trueShear_cos (Xab Zab Px Pz φ χ : ℝ) :
    zieglerIntNormal Xab Zab Px Pz φ χ * Real.sin (φ - χ) -
      zieglerIntTrueShear Xab Zab Px Pz φ χ * Real.cos (φ - χ) = Zab + Pz := by
  exact reissnerIntNormal_sin_sub_shear_cos Xab Zab Px Pz (φ - χ)

/-- Euclidean norm invariance `Ñ^2 + (Q^*)^2 = (X_ab + P_x)^2 + (Z_ab + P_z)^2` of the
integrated Ziegler internal forces. -/
@[simp, grind =] theorem zieglerIntNormal_sq_add_trueShear_sq (Xab Zab Px Pz φ χ : ℝ) :
    zieglerIntNormal Xab Zab Px Pz φ χ ^ 2 + zieglerIntTrueShear Xab Zab Px Pz φ χ ^ 2 =
      (Xab + Px) ^ 2 + (Zab + Pz) ^ 2 := by
  exact reissnerIntNormal_sq_add_shear_sq Xab Zab Px Pz (φ - χ)

end Papers.arxiv_2410_04915
