module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirasek, Martin Horak, Emma La Malfa
   Ribolla, Chiara Bonvissuto, "Shear-flexible geometrically exact beam element based on finite
   differences", arXiv:2410.04915 (v3), https://arxiv.org/abs/2410.04915v3, DOI:
   https://doi.org/10.1016/j.cma.2024.117671. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04915.Constitutive

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ziegler Beam Variational Derivation and Differential Equilibrium

Variational formulation, virtual-strain derivatives, integration-by-parts first variation, and
differential and static boundary equilibrium equivalences under standard Lean axioms for Milan
Jirásek, Martin Horák, Emma La Malfa Ribolla, and Chiara Bonvissuto, *Shear-flexible geometrically
exact beam element based on finite differences* (`arXiv:2410.04915v3`, Section 2.3 and Appendix
A.2: `\label{eq94}`, `\label{ee16x}`–`\label{ee16y}`, `\label{ee80}`–`\label{ee82}`,
`\label{em1}`–`\label{em3}`, `\label{ee86}`–`\label{ee88}`).

## Main declarations

* `Papers.arxiv_2410_04915.zieglerInternalEnergy`,
  `Papers.arxiv_2410_04915.zieglerTotalPotential`,
  `Papers.arxiv_2410_04915.zieglerAugmentedPotential`
* `Papers.arxiv_2410_04915.hasDerivAt_biotStrainOn_variation`,
  `Papers.arxiv_2410_04915.hasDerivAt_shearAngleOn_variation`,
  `Papers.arxiv_2410_04915.hasDerivAt_zieglerInternalEnergy_ibp`
* `Papers.arxiv_2410_04915.ZieglerDiffEquilibrium`,
  `Papers.arxiv_2410_04915.ZieglerTrueShearDiffEquilibrium`,
  `Papers.arxiv_2410_04915.ZieglerLeftEndBC`,
  `Papers.arxiv_2410_04915.ZieglerRightEndBC`
* `Papers.arxiv_2410_04915.zieglerTotalPotential_stationary_fixed_ends_iff`,
  `Papers.arxiv_2410_04915.zieglerAugmentedPotential_stationary_free_ends_iff`

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_04915

open MeasureTheory Set Filter Topology
open Real (cos sin sqrt arctan)

private lemma ii_of_contOn {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 L)) :
    IntervalIntegrable g volume 0 L := (hg.mono (by rw [uIcc_of_le hL])).intervalIntegrable

private lemma hasDerivAt_affine (a b t : ℝ) : HasDerivAt (fun τ : ℝ ↦ a + τ * b) b t :=
  (((hasDerivAt_id' t).mul_const b).const_add a).congr_deriv (by ring)

private lemma hasDerivAt_Ioo {L ξ : ℝ} {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Icc 0 L))
    (hξ : ξ ∈ Ioo 0 L) : HasDerivAt u (derivWithin u (Icc 0 L) ξ) ξ :=
  (hu.differentiableOn one_ne_zero ξ (Ioo_subset_Icc_self hξ)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hξ.1 hξ.2)

private lemma derivWithin_add_smul {L ξ : ℝ} (hL : 0 < L) (hξ : ξ ∈ Icc 0 L) {f g : ℝ → ℝ}
    (hf : DifferentiableWithinAt ℝ f (Icc 0 L) ξ)
    (hg : DifferentiableWithinAt ℝ g (Icc 0 L) ξ) (t : ℝ) :
    derivWithin (f + t • g) (Icc 0 L) ξ =
      derivWithin f (Icc 0 L) ξ + t * derivWithin g (Icc 0 L) ξ :=
  (hf.hasDerivWithinAt.add (hg.hasDerivWithinAt.const_mul t)).derivWithin
    (uniqueDiffOn_Icc hL ξ hξ)

private lemma integral_eq_sub_add_of_hasDerivWithinAt {L : ℝ} (hL : 0 < L) {B f g : ℝ → ℝ}
    (hB : ContinuousOn B (Icc 0 L)) (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    (hderiv : ∀ ξ ∈ Ioo 0 L, HasDerivAt B (f ξ - g ξ) ξ) :
    ∫ ξ in (0 : ℝ)..L, f ξ = B L - B 0 + ∫ ξ in (0 : ℝ)..L, g ξ := by
  have hif := ii_of_contOn hL.le hf; have hig := ii_of_contOn hL.le hg
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hB hderiv (hif.sub hig)
  rw [intervalIntegral.integral_sub hif hig] at hsub; linarith

/-! ### Curve-level Ziegler forces and potential energy functionals -/

section CurveForces
variable (S : SectionStiffness) (L : ℝ) (xs zs φ : ℝ → ℝ) (ξ : ℝ)

/-- Curve-level Ziegler axial normal force `Ñ(ξ) = EA ε_s(ξ)` along `[0, L]`. -/
def zieglerNormalForceOn : ℝ := zieglerSecNormal S (biotStrainOn L xs zs ξ)
theorem zieglerNormalForceOn_def :
    zieglerNormalForceOn S L xs zs ξ = zieglerSecNormal S (biotStrainOn L xs zs ξ) := by rfl

/-- Curve-level Ziegler conjugate shear force `Q̃(ξ) = GA_s χ(ξ)` along `[0, L]`. -/
def zieglerShearConjForceOn : ℝ := zieglerSecShearConj S (shearAngleOn L xs zs φ ξ)
theorem zieglerShearConjForceOn_def :
    zieglerShearConjForceOn S L xs zs φ ξ =
      zieglerSecShearConj S (shearAngleOn L xs zs φ ξ) := by rfl

/-- Curve-level Ziegler true shear force `Q^*(ξ) = GA_s χ(ξ) / λ_s(ξ)` along `[0, L]`. -/
def zieglerTrueShearForceOn : ℝ :=
  zieglerTrueShearForce S (shearAngleOn L xs zs φ ξ) (centerlineStretchOn L xs zs ξ)
theorem zieglerTrueShearForceOn_def :
    zieglerTrueShearForceOn S L xs zs φ ξ =
      zieglerTrueShearForce S (shearAngleOn L xs zs φ ξ) (centerlineStretchOn L xs zs ξ) := by rfl

/-- Relation `Q^*(ξ) = Q̃(ξ) / λ_s(ξ)` along `[0, L]`. -/
theorem zieglerTrueShearForceOn_eq_div :
    zieglerTrueShearForceOn S L xs zs φ ξ =
      zieglerShearConjForceOn S L xs zs φ ξ / centerlineStretchOn L xs zs ξ := by
  rw [zieglerTrueShearForceOn_def, zieglerShearConjForceOn_def, zieglerTrueShearForce_eq_div]

/-- Curve-level Ziegler sectional bending moment `M(ξ) = EI κ(ξ)` along `[0, L]`. -/
def zieglerMomentOn : ℝ := secMoment S (curvatureOn L φ ξ)
theorem zieglerMomentOn_def : zieglerMomentOn S L φ ξ = secMoment S (curvatureOn L φ ξ) := by rfl

end CurveForces

section Potentials
variable (S : SectionStiffness) (Xab Zab Mab Xba Zba Mba L : ℝ) (px pz m xs zs φ : ℝ → ℝ)

/-- Total Ziegler elastic strain energy along `[0, L]`. -/
def zieglerInternalEnergy : ℝ :=
  ∫ ξ in (0 : ℝ)..L, zieglerEnergyDensity S
    (biotStrainOn L xs zs ξ) (shearAngleOn L xs zs φ ξ) (curvatureOn L φ ξ)
theorem zieglerInternalEnergy_def :
    zieglerInternalEnergy S L xs zs φ = ∫ ξ in (0 : ℝ)..L, zieglerEnergyDensity S
      (biotStrainOn L xs zs ξ) (shearAngleOn L xs zs φ ξ) (curvatureOn L φ ξ) := by rfl

@[simp, grind =] theorem zieglerInternalEnergy_zero_length :
    zieglerInternalEnergy S 0 xs zs φ = 0 := by simp [zieglerInternalEnergy_def]

/-- Total Ziegler elastic strain energy is nonnegative when `0 ≤ L` and `S.IsPositive`. -/
theorem zieglerInternalEnergy_nonneg {S : SectionStiffness} (hS : S.IsPositive) {L : ℝ}
    (hL : 0 ≤ L) (xs zs φ : ℝ → ℝ) : 0 ≤ zieglerInternalEnergy S L xs zs φ :=
  zieglerInternalEnergy_def S L xs zs φ ▸
    intervalIntegral.integral_nonneg hL fun _ _ ↦ zieglerEnergyDensity_nonneg hS _ _ _

/-- Total Ziegler elastic strain energy vanishes in the undeformed horizontal beam (`0 ≤ L`). -/
theorem zieglerInternalEnergy_undeformed {L : ℝ} (hL : 0 ≤ L) :
    zieglerInternalEnergy S L (fun s ↦ s) (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  rcases hL.eq_or_lt with rfl | hLpos; · simp
  rw [zieglerInternalEnergy_def]
  refine (intervalIntegral.integral_congr fun ξ hξ ↦ ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le hLpos.le] at hξ
  rw [biotStrainOn_undeformed hLpos hξ, shearAngleOn_undeformed, curvatureOn_const,
    zieglerEnergyDensity_zero]

/-- Distributed external load potential `E_ext = -∫_0^L (p_x x_s + p_z z_s + m φ) dξ`. -/
def zieglerDistLoadPotential : ℝ :=
  -∫ ξ in (0 : ℝ)..L, (px ξ * xs ξ + pz ξ * zs ξ + m ξ * φ ξ)
theorem zieglerDistLoadPotential_def :
    zieglerDistLoadPotential L px pz m xs zs φ =
      -∫ ξ in (0 : ℝ)..L, (px ξ * xs ξ + pz ξ * zs ξ + m ξ * φ ξ) := by rfl

/-- Concentrated end-load potential at `ξ = 0` and `ξ = L`. -/
def zieglerEndLoadPotential : ℝ :=
  -(Xab * xs 0 + Zab * zs 0 + Mab * φ 0) - (Xba * xs L + Zba * zs L + Mba * φ L)
theorem zieglerEndLoadPotential_def :
    zieglerEndLoadPotential Xab Zab Mab Xba Zba Mba L xs zs φ =
      -(Xab * xs 0 + Zab * zs 0 + Mab * φ 0) - (Xba * xs L + Zba * zs L + Mba * φ L) := by rfl

/-- Total Ziegler potential energy `E = E_int + E_ext` under distributed loads. -/
def zieglerTotalPotential : ℝ :=
  zieglerInternalEnergy S L xs zs φ + zieglerDistLoadPotential L px pz m xs zs φ
theorem zieglerTotalPotential_def :
    zieglerTotalPotential S L px pz m xs zs φ =
      zieglerInternalEnergy S L xs zs φ + zieglerDistLoadPotential L px pz m xs zs φ := by rfl

/-- Augmented Ziegler total potential energy including concentrated end loads. -/
def zieglerAugmentedPotential : ℝ :=
  zieglerTotalPotential S L px pz m xs zs φ +
    zieglerEndLoadPotential Xab Zab Mab Xba Zba Mba L xs zs φ
theorem zieglerAugmentedPotential_def :
    zieglerAugmentedPotential S Xab Zab Mab Xba Zba Mba L px pz m xs zs φ =
      zieglerTotalPotential S L px pz m xs zs φ +
        zieglerEndLoadPotential Xab Zab Mab Xba Zba Mba L xs zs φ := by rfl

@[simp, grind =] theorem zieglerAugmentedPotential_zero_ends :
    zieglerAugmentedPotential S 0 0 0 0 0 0 L px pz m xs zs φ =
      zieglerTotalPotential S L px pz m xs zs φ := by
  simp [zieglerAugmentedPotential_def, zieglerEndLoadPotential_def]

end Potentials

/-! ### Regularity, virtual strains, and integration-by-parts first variation -/

/-- `C^1` regularity of `centerlineStretchOn` and `shearAngleOn` on `[0, L]` (`0 < L`) for `C^2`
centerline coordinates with `0 < x_s'` and `C^1` inclination `φ`. -/
theorem contDiffOn_zieglerAux {L : ℝ} (hL : 0 < L) {xs zs φ : ℝ → ℝ}
    (hxs : ContDiffOn ℝ 2 xs (Icc 0 L)) (hzs : ContDiffOn ℝ 2 zs (Icc 0 L))
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 L)) (hvx : ∀ ξ ∈ Icc 0 L, 0 < derivWithin xs (Icc 0 L) ξ) :
    ContDiffOn ℝ 1 (centerlineStretchOn L xs zs) (Icc 0 L) ∧
      ContDiffOn ℝ 1 (shearAngleOn L xs zs φ) (Icc 0 L) := by
  have hud := uniqueDiffOn_Icc hL
  have hdx := hxs.derivWithin hud (m := 1) le_rfl; have hdz := hzs.derivWithin hud (m := 1) le_rfl
  exact ⟨(((hdx.pow 2).add (hdz.pow 2)).sqrt fun ξ hξ ↦
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hvx ξ hξ).ne') (sq_nonneg _)).ne').congr
      fun _ _ ↦ by rw [centerlineStretchOn_def, centerlineStretch_def],
    (hφ.add ((hdz.div hdx fun ξ hξ ↦ (hvx ξ hξ).ne').arctan)).congr
      fun _ _ ↦ by rw [shearAngleOn_def, shearAngle_def]; dsimp⟩

/-- `C^1` regularity of the curve-level Ziegler internal forces `(Ñ, Q̃, Q^*, M)` on `[0, L]`
(`0 < L`) for `C^2` fields `(xs, zs, φ)` with `0 < x_s'`. -/
theorem contDiffOn_zieglerForces (S : SectionStiffness) {L : ℝ} (hL : 0 < L)
    {xs zs φ : ℝ → ℝ} (hxs : ContDiffOn ℝ 2 xs (Icc 0 L)) (hzs : ContDiffOn ℝ 2 zs (Icc 0 L))
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 L)) (hvx : ∀ ξ ∈ Icc 0 L, 0 < derivWithin xs (Icc 0 L) ξ) :
    ContDiffOn ℝ 1 (zieglerNormalForceOn S L xs zs) (Icc 0 L) ∧
      ContDiffOn ℝ 1 (zieglerShearConjForceOn S L xs zs φ) (Icc 0 L) ∧
      ContDiffOn ℝ 1 (zieglerTrueShearForceOn S L xs zs φ) (Icc 0 L) ∧
      ContDiffOn ℝ 1 (zieglerMomentOn S L φ) (Icc 0 L) := by
  obtain ⟨hlam, hχ⟩ := contDiffOn_zieglerAux hL hxs hzs (hφ.of_le (by norm_num)) hvx
  refine ⟨(contDiffOn_const.mul (hlam.sub contDiffOn_const)).congr fun _ _ ↦ by
      rw [zieglerNormalForceOn_def, zieglerSecNormal_def, biotStrainOn_def, biotStrain_def,
        centerlineStretchOn_def],
    (contDiffOn_const.mul hχ).congr fun _ _ ↦ by
      rw [zieglerShearConjForceOn_def, zieglerSecShearConj_def],
    ((contDiffOn_const.mul hχ).div hlam fun ξ hξ ↦ by
      rw [centerlineStretchOn_def]
      exact (centerlineStretch_pos_of_vx_pos (hvx ξ hξ) _).ne').congr
      fun _ _ ↦ by rw [zieglerTrueShearForceOn_def, zieglerTrueShearForce_def]; dsimp,
    (contDiffOn_const.mul (hφ.derivWithin (uniqueDiffOn_Icc hL) (m := 1) le_rfl)).congr
      fun _ _ ↦ by rw [zieglerMomentOn_def, secMoment_def, curvatureOn_def]⟩

section Variations
variable {L ξ : ℝ} {xs zs φ δxs δzs δφ : ℝ → ℝ}

/-- Virtual Biot axial strain `δε_s = cos(φ - χ) δx_s' - sin(φ - χ) δz_s'` along `[0, L]`. -/
def zieglerVirtualBiotStrainOn (L : ℝ) (xs zs φ δxs δzs : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  cos (φ ξ - shearAngleOn L xs zs φ ξ) * derivWithin δxs (Icc 0 L) ξ -
    sin (φ ξ - shearAngleOn L xs zs φ ξ) * derivWithin δzs (Icc 0 L) ξ
theorem zieglerVirtualBiotStrainOn_def (L : ℝ) (xs zs φ δxs δzs : ℝ → ℝ) (ξ : ℝ) :
    zieglerVirtualBiotStrainOn L xs zs φ δxs δzs ξ =
      cos (φ ξ - shearAngleOn L xs zs φ ξ) * derivWithin δxs (Icc 0 L) ξ -
        sin (φ ξ - shearAngleOn L xs zs φ ξ) * derivWithin δzs (Icc 0 L) ξ := by rfl

/-- Virtual shear angle `δχ = δφ + (cos(φ - χ) δz_s' + sin(φ - χ) δx_s') / λ_s`. -/
def zieglerVirtualShearAngleOn (L : ℝ) (xs zs φ δxs δzs δφ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  δφ ξ + (cos (φ ξ - shearAngleOn L xs zs φ ξ) * derivWithin δzs (Icc 0 L) ξ +
    sin (φ ξ - shearAngleOn L xs zs φ ξ) * derivWithin δxs (Icc 0 L) ξ) /
    centerlineStretchOn L xs zs ξ
theorem zieglerVirtualShearAngleOn_def (L : ℝ) (xs zs φ δxs δzs δφ : ℝ → ℝ) (ξ : ℝ) :
    zieglerVirtualShearAngleOn L xs zs φ δxs δzs δφ ξ =
      δφ ξ + (cos (φ ξ - shearAngleOn L xs zs φ ξ) * derivWithin δzs (Icc 0 L) ξ +
        sin (φ ξ - shearAngleOn L xs zs φ ξ) * derivWithin δxs (Icc 0 L) ξ) /
        centerlineStretchOn L xs zs ξ := by rfl

/-- Equivalence `(x_s' δx_s' + z_s' δz_s') / λ_s = cos(φ - χ) δx_s' - sin(φ - χ) δz_s'`. -/
theorem zieglerVirtualBiotStrainOn_eq_quot (hvx : 0 < derivWithin xs (Icc 0 L) ξ) :
    (derivWithin xs (Icc 0 L) ξ * derivWithin δxs (Icc 0 L) ξ +
        derivWithin zs (Icc 0 L) ξ * derivWithin δzs (Icc 0 L) ξ) /
        centerlineStretchOn L xs zs ξ =
      zieglerVirtualBiotStrainOn L xs zs φ δxs δzs ξ := by
  rw [zieglerVirtualBiotStrainOn_def, shearAngleOn_def, centerlineStretchOn_def,
    cos_sub_shearAngle hvx, sin_sub_shearAngle hvx]; ring

/-- Equivalence `δφ + (x_s' δz_s' - z_s' δx_s') / λ_s^2 = zieglerVirtualShearAngleOn`. -/
theorem zieglerVirtualShearAngleOn_eq_quot (hvx : 0 < derivWithin xs (Icc 0 L) ξ) :
    δφ ξ + (derivWithin xs (Icc 0 L) ξ * derivWithin δzs (Icc 0 L) ξ -
        derivWithin zs (Icc 0 L) ξ * derivWithin δxs (Icc 0 L) ξ) /
        centerlineStretchOn L xs zs ξ ^ 2 =
      zieglerVirtualShearAngleOn L xs zs φ δxs δzs δφ ξ := by
  have hlam : centerlineStretchOn L xs zs ξ ≠ 0 := by
    rw [centerlineStretchOn_def]; exact (centerlineStretch_pos_of_vx_pos hvx _).ne'
  rw [zieglerVirtualShearAngleOn_def, shearAngleOn_def, cos_sub_shearAngle hvx,
    sin_sub_shearAngle hvx, centerlineStretchOn_def]; field_simp; ring

private lemma hasDerivAt_zieglerStrains_line {vx vz φ0 δvx δvz δφ0 t : ℝ}
    (hvx_t : 0 < vx + t * δvx) :
    HasDerivAt (fun τ : ℝ ↦ sqrt ((vx + τ * δvx) ^ 2 + (vz + τ * δvz) ^ 2) - 1)
      (((vx + t * δvx) * δvx + (vz + t * δvz) * δvz) /
        sqrt ((vx + t * δvx) ^ 2 + (vz + t * δvz) ^ 2)) t ∧
    HasDerivAt (fun τ : ℝ ↦ φ0 + τ * δφ0 + arctan ((vz + τ * δvz) / (vx + τ * δvx)))
      (δφ0 + ((vx + t * δvx) * δvz - (vz + t * δvz) * δvx) /
        ((vx + t * δvx) ^ 2 + (vz + t * δvz) ^ 2)) t := by
  have hsq : (vx + t * δvx) ^ 2 + (vz + t * δvz) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hvx_t.ne') (sq_nonneg _)).ne'
  have hlam : sqrt ((vx + t * δvx) ^ 2 + (vz + t * δvz) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hsq.symm)).ne'
  have h1 := ((hasDerivAt_affine vx δvx t).pow 2).fun_add ((hasDerivAt_affine vz δvz t).pow 2)
  have h2 := ((hasDerivAt_affine vz δvz t).div (hasDerivAt_affine vx δvx t) hvx_t.ne').arctan
  have hv := hvx_t.ne'
  exact ⟨((h1.sqrt hsq).sub_const 1).congr_deriv (by dsimp; field_simp),
    ((hasDerivAt_affine φ0 δφ0 t).fun_add h2).congr_deriv (by dsimp; field_simp)⟩

/-- First variation `δε_s` (`HasDerivAt` at `t = 0`) of Biot strain `biotStrainOn` (`0 < x_s'`). -/
theorem hasDerivAt_biotStrainOn_variation (hL : 0 < L) (hξ : ξ ∈ Icc 0 L)
    (hxs : DifferentiableWithinAt ℝ xs (Icc 0 L) ξ)
    (hzs : DifferentiableWithinAt ℝ zs (Icc 0 L) ξ)
    (hδxs : DifferentiableWithinAt ℝ δxs (Icc 0 L) ξ)
    (hδzs : DifferentiableWithinAt ℝ δzs (Icc 0 L) ξ) (hvx : 0 < derivWithin xs (Icc 0 L) ξ) :
    HasDerivAt (fun t : ℝ ↦ biotStrainOn L (xs + t • δxs) (zs + t • δzs) ξ)
      (zieglerVirtualBiotStrainOn L xs zs φ δxs δzs ξ) 0 := by
  refine ((hasDerivAt_zieglerStrains_line (vz := derivWithin zs (Icc 0 L) ξ) (φ0 := φ ξ)
    (δvx := derivWithin δxs (Icc 0 L) ξ) (δvz := derivWithin δzs (Icc 0 L) ξ) (δφ0 := 0)
    (by simpa using hvx)).1.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [biotStrainOn_def, biotStrain_def, centerlineStretch_def,
      derivWithin_add_smul hL hξ hxs hδxs t, derivWithin_add_smul hL hξ hzs hδzs t]
  · simp only [zero_mul, add_zero]
    rw [← zieglerVirtualBiotStrainOn_eq_quot hvx, centerlineStretchOn_def, centerlineStretch_def]

/-- First variation `δχ` (`HasDerivAt` at `t = 0`) of shear angle `shearAngleOn` (`0 < x_s'`). -/
theorem hasDerivAt_shearAngleOn_variation (hL : 0 < L) (hξ : ξ ∈ Icc 0 L)
    (hxs : DifferentiableWithinAt ℝ xs (Icc 0 L) ξ)
    (hzs : DifferentiableWithinAt ℝ zs (Icc 0 L) ξ)
    (hδxs : DifferentiableWithinAt ℝ δxs (Icc 0 L) ξ)
    (hδzs : DifferentiableWithinAt ℝ δzs (Icc 0 L) ξ) (hvx : 0 < derivWithin xs (Icc 0 L) ξ) :
    HasDerivAt (fun t : ℝ ↦ shearAngleOn L (xs + t • δxs) (zs + t • δzs) (φ + t • δφ) ξ)
      (zieglerVirtualShearAngleOn L xs zs φ δxs δzs δφ ξ) 0 := by
  refine ((hasDerivAt_zieglerStrains_line (vz := derivWithin zs (Icc 0 L) ξ) (φ0 := φ ξ)
    (δvx := derivWithin δxs (Icc 0 L) ξ) (δvz := derivWithin δzs (Icc 0 L) ξ) (δφ0 := δφ ξ)
    (by simpa using hvx)).2.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [shearAngleOn_def, shearAngle_def, derivWithin_add_smul hL hξ hxs hδxs t,
      derivWithin_add_smul hL hξ hzs hδzs t]; rfl
  · simp only [zero_mul, add_zero]
    rw [← sq_centerlineStretch (derivWithin xs (Icc 0 L) ξ) (derivWithin zs (Icc 0 L) ξ),
      ← centerlineStretchOn_def]; exact zieglerVirtualShearAngleOn_eq_quot hvx

private lemma hasDerivAt_intervalIntegral_ball {r : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    {F Ft : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc (-r) r ×ˢ Icc 0 L))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc (-r) r ×ˢ Icc 0 L))
    (hd : ∀ ξ ∈ Icc 0 L, ∀ t ∈ Icc (-r) r, HasDerivAt (fun τ ↦ F τ ξ) (Ft t ξ) t) :
    HasDerivAt (fun t ↦ ∫ ξ in (0 : ℝ)..L, F t ξ) (∫ ξ in (0 : ℝ)..L, Ft 0 ξ) 0 := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 L)
  have hr0 : (0 : ℝ) ∈ Icc (-r) r := by constructor <;> linarith
  obtain ⟨_, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), hr0, ⟨le_rfl, hL⟩⟩ (continuous_norm.comp_continuousOn hFt)
  have hFi {G : ℝ → ℝ → ℝ} (hG : ContinuousOn (Function.uncurry G) (Icc (-r) r ×ˢ Icc 0 L)) {t}
      (ht : t ∈ Icc (-r) r) : Integrable (G t) μ :=
    ((hG.comp (continuousOn_const.prodMk continuousOn_id) fun _ hξ ↦ ⟨ht, hξ⟩).integrableOn_Icc
      ).mono_set Ioc_subset_Icc_self
  have hs : Icc (-r) r ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  simpa only [μ, intervalIntegral.integral_of_le hL] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Filter.Eventually.mono hs fun t ht ↦ (hFi hF ht).aestronglyMeasurable) (hFi hF hr0)
      (hFi hFt hr0).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun ξ hξ t ht ↦
        isMaxOn_iff.mp hp₀ (t, ξ) ⟨ht, Ioc_subset_Icc_self hξ⟩)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((ae_restrict_mem measurableSet_Ioc).mono fun ξ hξ t ht ↦
        hd ξ (Ioc_subset_Icc_self hξ) t ht)).2

/-- Boundary virtual work of the Ziegler beam at section `ξ`. -/
def zieglerBoundaryVirtualWork (L : ℝ) (xs zs φ Nt Qt M δxs δzs δφ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (Nt ξ * cos (φ ξ - shearAngleOn L xs zs φ ξ) +
      (Qt ξ / centerlineStretchOn L xs zs ξ) * sin (φ ξ - shearAngleOn L xs zs φ ξ)) * δxs ξ +
    (-Nt ξ * sin (φ ξ - shearAngleOn L xs zs φ ξ) +
      (Qt ξ / centerlineStretchOn L xs zs ξ) * cos (φ ξ - shearAngleOn L xs zs φ ξ)) * δzs ξ +
    M ξ * δφ ξ
theorem zieglerBoundaryVirtualWork_def (L : ℝ) (xs zs φ Nt Qt M δxs δzs δφ : ℝ → ℝ) (ξ : ℝ) :
    zieglerBoundaryVirtualWork L xs zs φ Nt Qt M δxs δzs δφ ξ =
      (Nt ξ * cos (φ ξ - shearAngleOn L xs zs φ ξ) +
          (Qt ξ / centerlineStretchOn L xs zs ξ) * sin (φ ξ - shearAngleOn L xs zs φ ξ)) *
          δxs ξ + (-Nt ξ * sin (φ ξ - shearAngleOn L xs zs φ ξ) +
          (Qt ξ / centerlineStretchOn L xs zs ξ) * cos (φ ξ - shearAngleOn L xs zs φ ξ)) *
          δzs ξ + M ξ * δφ ξ := by rfl

private lemma zieglerVirtualWork_aux (S : SectionStiffness) (hL : 0 < L)
    (hxs : ContDiffOn ℝ 1 xs (Icc 0 L)) (hzs : ContDiffOn ℝ 1 zs (Icc 0 L))
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 L)) (hδxs : ContDiffOn ℝ 1 δxs (Icc 0 L))
    (hδzs : ContDiffOn ℝ 1 δzs (Icc 0 L)) (hδφ : ContDiffOn ℝ 1 δφ (Icc 0 L))
    (hvx : ∀ ξ ∈ Icc 0 L, 0 < derivWithin xs (Icc 0 L) ξ) :
    let w := fun ξ ↦
      zieglerNormalForceOn S L xs zs ξ * zieglerVirtualBiotStrainOn L xs zs φ δxs δzs ξ +
        zieglerShearConjForceOn S L xs zs φ ξ *
          zieglerVirtualShearAngleOn L xs zs φ δxs δzs δφ ξ +
        zieglerMomentOn S L φ ξ * curvatureOn L δφ ξ
    HasDerivAt
        (fun t : ℝ ↦ zieglerInternalEnergy S L (xs + t • δxs) (zs + t • δzs) (φ + t • δφ))
        (∫ ξ in (0 : ℝ)..L, w ξ) 0 ∧ ContinuousOn w (Icc 0 L) := by
  intro w; have hud := uniqueDiffOn_Icc hL
  let vx := derivWithin xs (Icc 0 L); let vz := derivWithin zs (Icc 0 L)
  let κ := derivWithin φ (Icc 0 L); let δvx := derivWithin δxs (Icc 0 L)
  let δvz := derivWithin δzs (Icc 0 L); let δκ := derivWithin δφ (Icc 0 L)
  obtain ⟨ξ₀, hξ₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hL.le⟩
    (hxs.continuousOn_derivWithin hud le_rfl)
  obtain ⟨ξ₁, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hL.le⟩
    (continuous_abs.comp_continuousOn (hδxs.continuousOn_derivWithin hud le_rfl))
  let Mvx := |δvx ξ₁| + 1; let r := vx ξ₀ / (2 * Mvx)
  have hr : 0 < r := div_pos (hvx ξ₀ hξ₀) (by positivity)
  have hvx_pos (t) (ht : t ∈ Icc (-r) r) (ξ) (hξ : ξ ∈ Icc 0 L) : 0 < vx ξ + t * δvx ξ := by
    have hξ1 : |δvx ξ| ≤ Mvx := by
      have hm := isMaxOn_iff.mp hmax ξ hξ; dsimp [Function.comp_apply, δvx, Mvx] at hm ⊢; linarith
    have habs : |t * δvx ξ| ≤ vx ξ₀ / 2 := by
      have hM0 : Mvx ≠ 0 := by dsimp [Mvx]; positivity
      rw [abs_mul]
      calc |t| * |δvx ξ| ≤ r * Mvx := mul_le_mul (abs_le.mpr ht) hξ1 (abs_nonneg _) hr.le
        _ = vx ξ₀ / 2 := by dsimp only [r]; field_simp
    have h0 := hvx ξ₀ hξ₀; have hle := isMinOn_iff.mp hmin ξ hξ
    linarith [neg_abs_le (t * δvx ξ)]
  let vxF (t ξ : ℝ) := vx ξ + t * δvx ξ; let vzF (t ξ : ℝ) := vz ξ + t * δvz ξ
  let radF (t ξ : ℝ) := vxF t ξ ^ 2 + vzF t ξ ^ 2; let lamF (t ξ : ℝ) := sqrt (radF t ξ)
  let εF (t ξ : ℝ) := lamF t ξ - 1; let κF (t ξ : ℝ) := κ ξ + t * δκ ξ
  let χF (t ξ : ℝ) := φ ξ + t * δφ ξ + arctan (vzF t ξ / vxF t ξ)
  let εFt (t ξ : ℝ) := (vxF t ξ * δvx ξ + vzF t ξ * δvz ξ) / lamF t ξ
  let χFt (t ξ : ℝ) := δφ ξ + (vxF t ξ * δvz ξ - vzF t ξ * δvx ξ) / radF t ξ
  let F (t ξ : ℝ) := zieglerEnergyDensity S (εF t ξ) (χF t ξ) (κF t ξ)
  let Ft (t ξ : ℝ) :=
    S.axial * εF t ξ * εFt t ξ + S.shear * χF t ξ * χFt t ξ + S.bending * κF t ξ * δκ ξ
  set K := Icc (-r) r ×ˢ Icc 0 L
  have hp {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 L)) : ContinuousOn (fun p : ℝ × ℝ ↦ g p.2) K :=
    hg.comp continuousOn_snd fun _ h ↦ h.2
  have hd1 {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 L)) :=
    hp (hg.continuousOn_derivWithin hud le_rfl)
  have hvxK := (hd1 hxs).add (continuousOn_fst.mul (hd1 hδxs))
  have hvzK := (hd1 hzs).add (continuousOn_fst.mul (hd1 hδzs))
  have hradK := (hvxK.pow 2).add (hvzK.pow 2)
  have hrad_ne (p : ℝ × ℝ) (hp' : p ∈ K) : radF p.1 p.2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hvx_pos p.1 hp'.1 p.2 hp'.2).ne')
      (sq_nonneg _)).ne'
  have hεK := hradK.sqrt.sub (continuousOn_const (c := (1 : ℝ)))
  have hχK := ((hp hφ.continuousOn).add (continuousOn_fst.mul (hp hδφ.continuousOn))).add
    (Real.continuous_arctan.comp_continuousOn
      (hvzK.div hvxK fun p hp' ↦ (hvx_pos p.1 hp'.1 p.2 hp'.2).ne'))
  have hκK := (hd1 hφ).add (continuousOn_fst.mul (hd1 hδφ))
  have hFK : ContinuousOn (Function.uncurry F) K :=
    (((continuousOn_const.mul (hεK.pow 2)).add (continuousOn_const.mul (hχK.pow 2))).add
      (continuousOn_const.mul (hκK.pow 2))).congr fun _ _ ↦ zieglerEnergyDensity_def S _ _ _
  have hFtK : ContinuousOn (Function.uncurry Ft) K :=
    ((((continuousOn_const.mul hεK).mul (((hvxK.mul (hd1 hδxs)).add (hvzK.mul (hd1 hδzs))).div
      hradK.sqrt fun p hp' ↦ (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity)
        (hrad_ne p hp').symm)).ne')).add ((continuousOn_const.mul hχK).mul
      ((hp hδφ.continuousOn).add (((hvxK.mul (hd1 hδzs)).sub
        (hvzK.mul (hd1 hδxs))).div hradK hrad_ne)))).add
      ((continuousOn_const.mul hκK).mul (hd1 hδφ)))
  have hw_eq {ξ : ℝ} (hξ : ξ ∈ Icc 0 L) : w ξ = Ft 0 ξ := by
    have hε' : εFt 0 ξ = zieglerVirtualBiotStrainOn L xs zs φ δxs δzs ξ := by
      simp only [εFt, lamF, radF, vxF, vzF, vx, vz, δvx, δvz, zero_mul, add_zero]
      rw [← zieglerVirtualBiotStrainOn_eq_quot (hvx ξ hξ), centerlineStretchOn_def,
        centerlineStretch_def]
    have hχ' : χFt 0 ξ = zieglerVirtualShearAngleOn L xs zs φ δxs δzs δφ ξ := by
      simp only [χFt, radF, vxF, vzF, vx, vz, δvx, δvz, zero_mul, add_zero]
      rw [← sq_centerlineStretch (derivWithin xs (Icc 0 L) ξ) (derivWithin zs (Icc 0 L) ξ),
        ← centerlineStretchOn_def]; exact zieglerVirtualShearAngleOn_eq_quot (hvx ξ hξ)
    simp only [Ft, hε', hχ', εF, χF, κF, lamF, radF, vxF, vzF, vx, vz, κ, δκ, zero_mul, add_zero,
      w, zieglerNormalForceOn_def, zieglerSecNormal_def, biotStrainOn_def, biotStrain_def,
      centerlineStretch_def, zieglerShearConjForceOn_def, zieglerSecShearConj_def,
      shearAngleOn_def, shearAngle_def, zieglerMomentOn_def, secMoment_def, curvatureOn_def]
  have hd (ξ) (hξ : ξ ∈ Icc 0 L) (t) (ht : t ∈ Icc (-r) r) :
      HasDerivAt (fun τ ↦ F τ ξ) (Ft t ξ) t :=
    let ⟨hdε, hdχ⟩ := hasDerivAt_zieglerStrains_line (vz := vz ξ) (φ0 := φ ξ) (δvx := δvx ξ)
      (δvz := δvz ξ) (δφ0 := δφ ξ) (hvx_pos t ht ξ hξ)
    (((((hdε.pow 2).const_mul ((1 / 2) * S.axial)).fun_add
      ((hdχ.pow 2).const_mul ((1 / 2) * S.shear))).fun_add (((hasDerivAt_affine (κ ξ) (δκ ξ)
      t).pow 2).const_mul ((1 / 2) * S.bending))).congr_deriv
      (by dsimp [Ft, εFt, χFt, εF, χF, lamF, radF, vxF, vzF]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ zieglerEnergyDensity_def S _ _ _)
  refine ⟨?_, (hFtK.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hξ ↦ ⟨⟨by linarith, by linarith⟩, hξ⟩).congr fun ξ hξ ↦ hw_eq hξ⟩
  rw [show (fun t : ℝ ↦ zieglerInternalEnergy S L (xs + t • δxs) (zs + t • δzs) (φ + t • δφ)) =
      fun t : ℝ ↦ ∫ ξ in (0 : ℝ)..L, F t ξ from funext fun t ↦ by
    rw [zieglerInternalEnergy_def]; refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hL.le] at hξ
    simp only [F, εF, χF, κF, lamF, radF, vxF, vzF, biotStrainOn_def, biotStrain_def,
      centerlineStretch_def, shearAngleOn_def, shearAngle_def, curvatureOn_def,
      derivWithin_add_smul hL hξ (hxs.differentiableOn one_ne_zero ξ hξ)
        (hδxs.differentiableOn one_ne_zero ξ hξ) t,
      derivWithin_add_smul hL hξ (hzs.differentiableOn one_ne_zero ξ hξ)
        (hδzs.differentiableOn one_ne_zero ξ hξ) t,
      derivWithin_add_smul hL hξ (hφ.differentiableOn one_ne_zero ξ hξ)
        (hδφ.differentiableOn one_ne_zero ξ hξ) t]; rfl]
  exact (hasDerivAt_intervalIntegral_ball hL.le hr hFK hFtK hd).congr_deriv
    (intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [uIcc_of_le hL.le] at hξ; exact (hw_eq hξ).symm)

/-- Internal virtual work theorem for the Ziegler elastic strain energy (`0 < L`, `C^1` fields,
`0 < x_s'` on `[0, L]`). -/
theorem hasDerivAt_zieglerInternalEnergy_virtualWork (S : SectionStiffness) (hL : 0 < L)
    (hxs : ContDiffOn ℝ 1 xs (Icc 0 L)) (hzs : ContDiffOn ℝ 1 zs (Icc 0 L))
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 L)) (hδxs : ContDiffOn ℝ 1 δxs (Icc 0 L))
    (hδzs : ContDiffOn ℝ 1 δzs (Icc 0 L)) (hδφ : ContDiffOn ℝ 1 δφ (Icc 0 L))
    (hvx : ∀ ξ ∈ Icc 0 L, 0 < derivWithin xs (Icc 0 L) ξ) :
    HasDerivAt
      (fun t : ℝ ↦ zieglerInternalEnergy S L (xs + t • δxs) (zs + t • δzs) (φ + t • δφ))
      (∫ ξ in (0 : ℝ)..L,
        (zieglerNormalForceOn S L xs zs ξ * zieglerVirtualBiotStrainOn L xs zs φ δxs δzs ξ +
          zieglerShearConjForceOn S L xs zs φ ξ *
            zieglerVirtualShearAngleOn L xs zs φ δxs δzs δφ ξ +
          zieglerMomentOn S L φ ξ * curvatureOn L δφ ξ)) 0 :=
  (zieglerVirtualWork_aux S hL hxs hzs hφ hδxs hδzs hδφ hvx).1

private lemma zieglerFluxReg (S : SectionStiffness) (hL : 0 < L) (hxs : ContDiffOn ℝ 2 xs (Icc 0 L))
    (hzs : ContDiffOn ℝ 2 zs (Icc 0 L)) (hφ : ContDiffOn ℝ 2 φ (Icc 0 L))
    (hvx : ∀ ξ ∈ Icc 0 L, 0 < derivWithin xs (Icc 0 L) ξ) :
    let Nt := zieglerNormalForceOn S L xs zs; let Qt := zieglerShearConjForceOn S L xs zs φ
    let lam := centerlineStretchOn L xs zs
    ContDiffOn ℝ 1 (fun s ↦ Nt s * cos (φ s - shearAngleOn L xs zs φ s) +
        (Qt s / lam s) * sin (φ s - shearAngleOn L xs zs φ s)) (Icc 0 L) ∧
      ContDiffOn ℝ 1 (fun s ↦ Nt s * sin (φ s - shearAngleOn L xs zs φ s) -
        (Qt s / lam s) * cos (φ s - shearAngleOn L xs zs φ s)) (Icc 0 L) ∧
      ContDiffOn ℝ 1 (fun s ↦ -Nt s * cos (φ s - shearAngleOn L xs zs φ s) -
        (Qt s / lam s) * sin (φ s - shearAngleOn L xs zs φ s)) (Icc 0 L) := by
  intro Nt Qt lam; obtain ⟨hNt1, _, hQs1, _⟩ := contDiffOn_zieglerForces S hL hxs hzs hφ hvx
  have hθ := (hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).sub
    (contDiffOn_zieglerAux hL hxs hzs (hφ.of_le (by norm_num)) hvx).2
  have hQs1' : ContDiffOn ℝ 1 (fun s ↦ Qt s / lam s) (Icc 0 L) :=
    hQs1.congr fun s _ ↦ (zieglerTrueShearForceOn_eq_div S L xs zs φ s).symm
  have hFx := ((hNt1.mul (Real.contDiff_cos.comp_contDiffOn hθ)).add
    (hQs1'.mul (Real.contDiff_sin.comp_contDiffOn hθ))).congr fun _ _ ↦ rfl
  exact ⟨hFx, ((hNt1.mul (Real.contDiff_sin.comp_contDiffOn hθ)).sub
    (hQs1'.mul (Real.contDiff_cos.comp_contDiffOn hθ))).congr fun _ _ ↦ rfl,
    hFx.neg.congr fun _ _ ↦ by dsimp; ring⟩

/-- Integration-by-parts first variation of the Ziegler internal elastic energy. -/
theorem hasDerivAt_zieglerInternalEnergy_ibp (S : SectionStiffness) (hL : 0 < L)
    (hxs : ContDiffOn ℝ 2 xs (Icc 0 L)) (hzs : ContDiffOn ℝ 2 zs (Icc 0 L))
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 L)) (hδxs : ContDiffOn ℝ 1 δxs (Icc 0 L))
    (hδzs : ContDiffOn ℝ 1 δzs (Icc 0 L)) (hδφ : ContDiffOn ℝ 1 δφ (Icc 0 L))
    (hvx : ∀ ξ ∈ Icc 0 L, 0 < derivWithin xs (Icc 0 L) ξ) :
    let Nt := zieglerNormalForceOn S L xs zs; let Qt := zieglerShearConjForceOn S L xs zs φ
    let M := zieglerMomentOn S L φ; let lam := centerlineStretchOn L xs zs
    HasDerivAt (fun t : ℝ ↦ zieglerInternalEnergy S L (xs + t • δxs) (zs + t • δzs) (φ + t • δφ))
      (zieglerBoundaryVirtualWork L xs zs φ Nt Qt M δxs δzs δφ L -
        zieglerBoundaryVirtualWork L xs zs φ Nt Qt M δxs δzs δφ 0 + ∫ ξ in (0 : ℝ)..L,
          (derivWithin (fun s ↦ -Nt s * cos (φ s - shearAngleOn L xs zs φ s) -
              (Qt s / lam s) * sin (φ s - shearAngleOn L xs zs φ s)) (Icc 0 L) ξ * δxs ξ +
            derivWithin (fun s ↦ Nt s * sin (φ s - shearAngleOn L xs zs φ s) -
              (Qt s / lam s) * cos (φ s - shearAngleOn L xs zs φ s)) (Icc 0 L) ξ * δzs ξ +
            (Qt ξ - derivWithin M (Icc 0 L) ξ) * δφ ξ)) 0 := by
  intro Nt Qt M lam; have hud := uniqueDiffOn_Icc hL
  obtain ⟨hvw, hc_vw⟩ := zieglerVirtualWork_aux S hL (hxs.of_le (by norm_num))
    (hzs.of_le (by norm_num)) (hφ.of_le (by norm_num)) hδxs hδzs hδφ hvx
  obtain ⟨_, hQt1, _, hM1⟩ := contDiffOn_zieglerForces S hL hxs hzs hφ hvx
  obtain ⟨_, hnFz1, hnFx1⟩ := zieglerFluxReg S hL hxs hzs hφ hvx
  refine hvw.congr_deriv (integral_eq_sub_add_of_hasDerivWithinAt hL
    ((((hnFx1.neg.continuousOn.mul hδxs.continuousOn).add
      (hnFz1.neg.continuousOn.mul hδzs.continuousOn)).add
      (hM1.continuousOn.mul hδφ.continuousOn)).congr fun s _ ↦ by
        rw [zieglerBoundaryVirtualWork_def]
        dsimp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Nt, Qt, M, lam]; ring)
    hc_vw
    ((((hnFx1.continuousOn_derivWithin hud le_rfl).mul hδxs.continuousOn).add
      ((hnFz1.continuousOn_derivWithin hud le_rfl).mul hδzs.continuousOn)).add
      ((hQt1.continuousOn.sub (hM1.continuousOn_derivWithin hud le_rfl)).mul hδφ.continuousOn))
    fun ξ hξ ↦ (((((hasDerivAt_Ioo hnFx1 hξ).neg.mul (hasDerivAt_Ioo hδxs hξ)).fun_add
      ((hasDerivAt_Ioo hnFz1 hξ).neg.mul (hasDerivAt_Ioo hδzs hξ))).fun_add
      ((hasDerivAt_Ioo hM1 hξ).mul (hasDerivAt_Ioo hδφ hξ))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        rw [zieglerBoundaryVirtualWork_def]
        dsimp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Nt, Qt, M, lam]; ring)).congr_deriv
      (by rw [zieglerVirtualBiotStrainOn_def, zieglerVirtualShearAngleOn_def, curvatureOn_def]
          dsimp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Nt, Qt, M, lam]; ring))

end Variations

section LoadVariations
variable {L : ℝ} {px pz m xs zs φ δxs δzs δφ : ℝ → ℝ}

/-- First variation (`HasDerivAt` at `t = 0`) of `zieglerDistLoadPotential` (`0 ≤ L`). -/
theorem hasDerivAt_zieglerDistLoadPotential (hL : 0 ≤ L) (hpx : ContinuousOn px (Icc 0 L))
    (hpz : ContinuousOn pz (Icc 0 L)) (hm : ContinuousOn m (Icc 0 L))
    (hxs : ContinuousOn xs (Icc 0 L)) (hzs : ContinuousOn zs (Icc 0 L))
    (hφ : ContinuousOn φ (Icc 0 L)) (hδxs : ContinuousOn δxs (Icc 0 L))
    (hδzs : ContinuousOn δzs (Icc 0 L)) (hδφ : ContinuousOn δφ (Icc 0 L)) :
    HasDerivAt
      (fun t : ℝ ↦ zieglerDistLoadPotential L px pz m (xs + t • δxs) (zs + t • δzs) (φ + t • δφ))
      (-∫ ξ in (0 : ℝ)..L, (px ξ * δxs ξ + pz ξ * δzs ξ + m ξ * δφ ξ)) 0 := by
  have hi0 : IntervalIntegrable (fun ξ ↦ px ξ * xs ξ + pz ξ * zs ξ + m ξ * φ ξ) volume 0 L :=
    ii_of_contOn hL (((hpx.mul hxs).add (hpz.mul hzs)).add (hm.mul hφ))
  have hi1 : IntervalIntegrable (fun ξ ↦ px ξ * δxs ξ + pz ξ * δzs ξ + m ξ * δφ ξ) volume 0 L :=
    ii_of_contOn hL (((hpx.mul hδxs).add (hpz.mul hδzs)).add (hm.mul hδφ))
  refine (hasDerivAt_affine (zieglerDistLoadPotential L px pz m xs zs φ)
    (-∫ ξ in (0 : ℝ)..L, (px ξ * δxs ξ + pz ξ * δzs ξ + m ξ * δφ ξ)) 0).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [zieglerDistLoadPotential_def, zieglerDistLoadPotential_def,
    show (fun ξ ↦ px ξ * (xs + t • δxs) ξ + pz ξ * (zs + t • δzs) ξ + m ξ * (φ + t • δφ) ξ) =
      fun ξ ↦ (px ξ * xs ξ + pz ξ * zs ξ + m ξ * φ ξ) +
        t * (px ξ * δxs ξ + pz ξ * δzs ξ + m ξ * δφ ξ) from funext fun _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
    intervalIntegral.integral_add hi0 (hi1.const_mul t), intervalIntegral.integral_const_mul]; ring

/-- First variation (`HasDerivAt` at `t = 0`) of `zieglerEndLoadPotential`. -/
theorem hasDerivAt_zieglerEndLoadPotential (Xab Zab Mab Xba Zba Mba L : ℝ)
    (xs zs φ δxs δzs δφ : ℝ → ℝ) :
    HasDerivAt (fun t : ℝ ↦ zieglerEndLoadPotential Xab Zab Mab Xba Zba Mba L
        (xs + t • δxs) (zs + t • δzs) (φ + t • δφ))
      (-(Xab * δxs 0 + Zab * δzs 0 + Mab * δφ 0) -
        (Xba * δxs L + Zba * δzs L + Mba * δφ L)) 0 :=
  (hasDerivAt_affine (zieglerEndLoadPotential Xab Zab Mab Xba Zba Mba L xs zs φ)
    (-(Xab * δxs 0 + Zab * δzs 0 + Mab * δφ 0) - (Xba * δxs L + Zba * δzs L + Mba * δφ L))
    0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp only [zieglerEndLoadPotential_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)

end LoadVariations

/-! ### Variational stationarity, differential equilibrium, and static boundary conditions -/

private lemma eq_zero_on_Icc_of_integral_mul_smooth_zero {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) (hvan : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → η 0 = 0 →
      η L = 0 → ∫ ξ in (0 : ℝ)..L, g ξ * η ξ = 0) : ∀ ξ ∈ Icc 0 L, g ξ = 0 := by
  have hIoo (c) (hc : c ∈ Ioo 0 L) : g c = 0 := by
    by_contra hne; let h (x : ℝ) := g c * g x
    have hhc : 0 < h c := mul_self_pos.mpr hne
    have hh : ContinuousOn h (Icc 0 L) := continuousOn_const.mul hg
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hh.continuousAt (Icc_mem_nhds hc.1 hc.2)).eventually (Ioi_mem_nhds (half_lt_self hhc)))
    set r : ℝ := min (min δ c) (L - c) / 3 with hr_def
    have hr : 0 < r := div_pos (lt_min (lt_min hδ hc.1) (sub_pos.mpr hc.2)) (by norm_num)
    have hr1 : 2 * r < δ := by
      linarith [hr_def, (min_le_left (min δ c) (L - c)).trans (min_le_left δ c)]
    have hr2 : 2 * r < c := by
      linarith [hr_def, (min_le_left (min δ c) (L - c)).trans (min_le_right δ c)]
    have hr3 : 2 * r < L - c := by linarith [hr_def, min_le_right (min δ c) (L - c)]
    let B : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩
    have hB0 : B 0 = 0 := B.zero_of_le_dist (by simp [Real.dist_eq, abs_of_pos hc.1]; linarith)
    have hBL : B L = 0 := B.zero_of_le_dist (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.2)]; linarith)
    have hae : 0 ≤ᵐ[volume.restrict (Ioc 0 L)] fun x ↦ h x * B x :=
      (ae_restrict_mem measurableSet_Ioc).mono fun x _ ↦ by
        dsimp only [Pi.zero_apply]; by_cases hx : dist x c < 2 * r
        · exact mul_nonneg (le_trans (half_pos hhc).le (hball (hx.trans hr1)).le) (B.nonneg' x)
        · rw [B.zero_of_le_dist (not_lt.mp hx), mul_zero]
    have hsub : Ioo (c - r) (c + r) ⊆ Function.support (fun x ↦ h x * B x) ∩ Ioc 0 L :=
      fun x hx ↦ by
        have hd : dist x c ≤ r := by
          rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact ⟨mul_ne_zero (by linarith [hball (lt_of_le_of_lt hd (by linarith)), half_pos hhc])
          (by rw [B.one_of_mem_closedBall (Metric.mem_closedBall.mpr hd)]; exact one_ne_zero),
          by linarith [hx.1], by linarith [hx.2]⟩
    have hipos : 0 < ∫ x in (0 : ℝ)..L, h x * B x := by
      rw [intervalIntegral.integral_of_le hL.le]
      exact (setIntegral_pos_iff_support_of_nonneg_ae hae
        (((hh.mul B.continuous.continuousOn).integrableOn_Icc).mono_set Ioc_subset_Icc_self)).mpr
        (lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
          (measure_mono hsub))
    have hzero : ∫ x in (0 : ℝ)..L, h x * B x = 0 := by
      simp only [h, mul_assoc, intervalIntegral.integral_const_mul, hvan B B.contDiff hB0 hBL,
        mul_zero]
    linarith
  intro ξ hξ
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp ((closure_Ioo hL.ne).symm ▸ hξ)
  have hlim := (hg ξ hξ).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hu_lim, Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hu_mem n)⟩)
  rw [show (g ∘ u) = fun _ ↦ 0 from funext fun n ↦ hIoo (u n) (hu_mem n)] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Differential equilibrium equations of a Ziegler beam in `(Ñ, Q̃, M)` form (`\label{ee80}`–
`\label{ee82}`). -/
def ZieglerDiffEquilibrium (L : ℝ) (px pz m xs zs φ Nt Qt M : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ Icc 0 L,
    -derivWithin (fun s ↦ Nt s * cos (φ s - shearAngleOn L xs zs φ s) +
        (Qt s / centerlineStretchOn L xs zs s) * sin (φ s - shearAngleOn L xs zs φ s))
      (Icc 0 L) ξ = px ξ ∧
    derivWithin (fun s ↦ Nt s * sin (φ s - shearAngleOn L xs zs φ s) -
        (Qt s / centerlineStretchOn L xs zs s) * cos (φ s - shearAngleOn L xs zs φ s))
      (Icc 0 L) ξ = pz ξ ∧
    Qt ξ - derivWithin M (Icc 0 L) ξ = m ξ
theorem ZieglerDiffEquilibrium_def (L : ℝ) (px pz m xs zs φ Nt Qt M : ℝ → ℝ) :
    ZieglerDiffEquilibrium L px pz m xs zs φ Nt Qt M = (∀ ξ ∈ Icc 0 L,
      -derivWithin (fun s ↦ Nt s * cos (φ s - shearAngleOn L xs zs φ s) +
          (Qt s / centerlineStretchOn L xs zs s) * sin (φ s - shearAngleOn L xs zs φ s))
        (Icc 0 L) ξ = px ξ ∧
      derivWithin (fun s ↦ Nt s * sin (φ s - shearAngleOn L xs zs φ s) -
          (Qt s / centerlineStretchOn L xs zs s) * cos (φ s - shearAngleOn L xs zs φ s))
        (Icc 0 L) ξ = pz ξ ∧
      Qt ξ - derivWithin M (Icc 0 L) ξ = m ξ) := by rfl

/-- Differential equilibrium equations of a Ziegler beam in true-shear `(Ñ, Q^*, M)` form
(`\label{em1}`–`\label{em3}`). -/
def ZieglerTrueShearDiffEquilibrium (L : ℝ) (px pz m xs zs φ Nt Qs M : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ Icc 0 L,
    -derivWithin (fun s ↦ Nt s * cos (φ s - shearAngleOn L xs zs φ s) +
        Qs s * sin (φ s - shearAngleOn L xs zs φ s)) (Icc 0 L) ξ = px ξ ∧
    derivWithin (fun s ↦ Nt s * sin (φ s - shearAngleOn L xs zs φ s) -
        Qs s * cos (φ s - shearAngleOn L xs zs φ s)) (Icc 0 L) ξ = pz ξ ∧
    centerlineStretchOn L xs zs ξ * Qs ξ - derivWithin M (Icc 0 L) ξ = m ξ
theorem ZieglerTrueShearDiffEquilibrium_def (L : ℝ) (px pz m xs zs φ Nt Qs M : ℝ → ℝ) :
    ZieglerTrueShearDiffEquilibrium L px pz m xs zs φ Nt Qs M = (∀ ξ ∈ Icc 0 L,
      -derivWithin (fun s ↦ Nt s * cos (φ s - shearAngleOn L xs zs φ s) +
          Qs s * sin (φ s - shearAngleOn L xs zs φ s)) (Icc 0 L) ξ = px ξ ∧
      derivWithin (fun s ↦ Nt s * sin (φ s - shearAngleOn L xs zs φ s) -
          Qs s * cos (φ s - shearAngleOn L xs zs φ s)) (Icc 0 L) ξ = pz ξ ∧
      centerlineStretchOn L xs zs ξ * Qs ξ - derivWithin M (Icc 0 L) ξ = m ξ) := by rfl

/-- Equivalence between `(Ñ, Q̃, M)` differential equilibrium (`\label{ee80}`–`\label{ee82}`) and
true-shear `(Ñ, Q^*, M)` equilibrium (`\label{em1}`–`\label{em3}`) when `0 < x_s'`. -/
theorem zieglerDiffEquilibrium_iff_trueShear (S : SectionStiffness)
    {L : ℝ} {px pz m xs zs φ : ℝ → ℝ} (hvx : ∀ ξ ∈ Icc 0 L, 0 < derivWithin xs (Icc 0 L) ξ) :
    ZieglerDiffEquilibrium L px pz m xs zs φ (zieglerNormalForceOn S L xs zs)
        (zieglerShearConjForceOn S L xs zs φ) (zieglerMomentOn S L φ) ↔
      ZieglerTrueShearDiffEquilibrium L px pz m xs zs φ (zieglerNormalForceOn S L xs zs)
        (zieglerTrueShearForceOn S L xs zs φ) (zieglerMomentOn S L φ) := by
  refine forall₂_congr fun ξ hξ ↦ ?_
  have hlam : centerlineStretchOn L xs zs ξ ≠ 0 := by
    rw [centerlineStretchOn_def]; exact (centerlineStretch_pos_of_vx_pos (hvx ξ hξ) _).ne'
  simp only [← zieglerTrueShearForceOn_eq_div]
  rw [zieglerTrueShearForceOn_eq_div, mul_div_cancel₀ _ hlam]

/-- Static boundary conditions at the left beam end `ξ = 0` (`\label{ee86}`–`\label{ee88}`). -/
def ZieglerLeftEndBC (Xab Zab Mab L : ℝ) (xs zs φ Nt Qs M : ℝ → ℝ) : Prop :=
  -Nt 0 * cos (φ 0 - shearAngleOn L xs zs φ 0) -
      Qs 0 * sin (φ 0 - shearAngleOn L xs zs φ 0) = Xab ∧
    Nt 0 * sin (φ 0 - shearAngleOn L xs zs φ 0) -
      Qs 0 * cos (φ 0 - shearAngleOn L xs zs φ 0) = Zab ∧ -M 0 = Mab
theorem ZieglerLeftEndBC_def (Xab Zab Mab L : ℝ) (xs zs φ Nt Qs M : ℝ → ℝ) :
    ZieglerLeftEndBC Xab Zab Mab L xs zs φ Nt Qs M =
      (-Nt 0 * cos (φ 0 - shearAngleOn L xs zs φ 0) -
          Qs 0 * sin (φ 0 - shearAngleOn L xs zs φ 0) = Xab ∧
        Nt 0 * sin (φ 0 - shearAngleOn L xs zs φ 0) -
          Qs 0 * cos (φ 0 - shearAngleOn L xs zs φ 0) = Zab ∧ -M 0 = Mab) := by rfl

/-- Static boundary conditions at the right beam end `ξ = L` (lines 2731–2733). -/
def ZieglerRightEndBC (Xba Zba Mba L : ℝ) (xs zs φ Nt Qs M : ℝ → ℝ) : Prop :=
  Nt L * cos (φ L - shearAngleOn L xs zs φ L) +
      Qs L * sin (φ L - shearAngleOn L xs zs φ L) = Xba ∧
    -Nt L * sin (φ L - shearAngleOn L xs zs φ L) +
      Qs L * cos (φ L - shearAngleOn L xs zs φ L) = Zba ∧ M L = Mba
theorem ZieglerRightEndBC_def (Xba Zba Mba L : ℝ) (xs zs φ Nt Qs M : ℝ → ℝ) :
    ZieglerRightEndBC Xba Zba Mba L xs zs φ Nt Qs M =
      (Nt L * cos (φ L - shearAngleOn L xs zs φ L) +
          Qs L * sin (φ L - shearAngleOn L xs zs φ L) = Xba ∧
        -Nt L * sin (φ L - shearAngleOn L xs zs φ L) +
          Qs L * cos (φ L - shearAngleOn L xs zs φ L) = Zba ∧ M L = Mba) := by rfl

private def zResX (L : ℝ) (px xs zs φ Nt Qt : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -derivWithin (fun s ↦ Nt s * cos (φ s - shearAngleOn L xs zs φ s) +
    (Qt s / centerlineStretchOn L xs zs s) * sin (φ s - shearAngleOn L xs zs φ s))
    (Icc 0 L) ξ - px ξ
private def zResZ (L : ℝ) (pz xs zs φ Nt Qt : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  derivWithin (fun s ↦ Nt s * sin (φ s - shearAngleOn L xs zs φ s) -
    (Qt s / centerlineStretchOn L xs zs s) * cos (φ s - shearAngleOn L xs zs φ s))
    (Icc 0 L) ξ - pz ξ
private def zResPhi (L : ℝ) (m Qt M : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Qt ξ - derivWithin M (Icc 0 L) ξ - m ξ

section Stationarity
variable {L : ℝ} {px pz m xs zs φ δxs δzs δφ : ℝ → ℝ}

private lemma hasDerivAt_zieglerTotalPotential_ibp (S : SectionStiffness) (hL : 0 < L)
    (hpx : ContinuousOn px (Icc 0 L)) (hpz : ContinuousOn pz (Icc 0 L))
    (hm : ContinuousOn m (Icc 0 L)) (hxs : ContDiffOn ℝ 2 xs (Icc 0 L))
    (hzs : ContDiffOn ℝ 2 zs (Icc 0 L)) (hφ : ContDiffOn ℝ 2 φ (Icc 0 L))
    (hδxs : ContDiffOn ℝ 1 δxs (Icc 0 L)) (hδzs : ContDiffOn ℝ 1 δzs (Icc 0 L))
    (hδφ : ContDiffOn ℝ 1 δφ (Icc 0 L)) (hvx : ∀ ξ ∈ Icc 0 L, 0 < derivWithin xs (Icc 0 L) ξ) :
    let Nt := zieglerNormalForceOn S L xs zs; let Qt := zieglerShearConjForceOn S L xs zs φ
    let M := zieglerMomentOn S L φ
    HasDerivAt
      (fun t : ℝ ↦ zieglerTotalPotential S L px pz m (xs + t • δxs) (zs + t • δzs) (φ + t • δφ))
      (zieglerBoundaryVirtualWork L xs zs φ Nt Qt M δxs δzs δφ L -
        zieglerBoundaryVirtualWork L xs zs φ Nt Qt M δxs δzs δφ 0 + ∫ ξ in (0 : ℝ)..L,
          (zResX L px xs zs φ Nt Qt ξ * δxs ξ + zResZ L pz xs zs φ Nt Qt ξ * δzs ξ +
            zResPhi L m Qt M ξ * δφ ξ)) 0 := by
  intro Nt Qt M; have hud := uniqueDiffOn_Icc hL
  obtain ⟨_, hQt1, _, hM1⟩ := contDiffOn_zieglerForces S hL hxs hzs hφ hvx
  obtain ⟨hFx, hFz, hnFx⟩ := zieglerFluxReg S hL hxs hzs hφ hvx
  have hiA : IntervalIntegrable
      (fun ξ ↦ derivWithin (fun s ↦ -Nt s * cos (φ s - shearAngleOn L xs zs φ s) -
          (Qt s / centerlineStretchOn L xs zs s) * sin (φ s - shearAngleOn L xs zs φ s))
          (Icc 0 L) ξ * δxs ξ +
        derivWithin (fun s ↦ Nt s * sin (φ s - shearAngleOn L xs zs φ s) -
          (Qt s / centerlineStretchOn L xs zs s) * cos (φ s - shearAngleOn L xs zs φ s))
          (Icc 0 L) ξ * δzs ξ + (Qt ξ - derivWithin M (Icc 0 L) ξ) * δφ ξ) volume 0 L :=
    ii_of_contOn hL.le
      ((((hnFx.continuousOn_derivWithin hud le_rfl).mul hδxs.continuousOn).add
        ((hFz.continuousOn_derivWithin hud le_rfl).mul hδzs.continuousOn)).add
        ((hQt1.continuousOn.sub (hM1.continuousOn_derivWithin hud le_rfl)).mul hδφ.continuousOn))
  have hiB : IntervalIntegrable (fun ξ ↦ px ξ * δxs ξ + pz ξ * δzs ξ + m ξ * δφ ξ) volume 0 L :=
    ii_of_contOn hL.le
      (((hpx.mul hδxs.continuousOn).add (hpz.mul hδzs.continuousOn)).add (hm.mul hδφ.continuousOn))
  refine ((hasDerivAt_zieglerInternalEnergy_ibp S hL hxs hzs hφ hδxs hδzs hδφ hvx).fun_add
    (hasDerivAt_zieglerDistLoadPotential hL.le hpx hpz hm hxs.continuousOn hzs.continuousOn
      hφ.continuousOn hδxs.continuousOn hδzs.continuousOn hδφ.continuousOn)).congr_deriv ?_
  rw [add_assoc, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hiA hiB]; congr 1
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_; rw [uIcc_of_le hL.le] at hξ
  have hdneg : derivWithin (fun s ↦ -Nt s * cos (φ s - shearAngleOn L xs zs φ s) -
      (Qt s / centerlineStretchOn L xs zs s) * sin (φ s - shearAngleOn L xs zs φ s))
      (Icc 0 L) ξ = -derivWithin (fun s ↦ Nt s * cos (φ s - shearAngleOn L xs zs φ s) +
        (Qt s / centerlineStretchOn L xs zs s) * sin (φ s - shearAngleOn L xs zs φ s))
        (Icc 0 L) ξ := by
    rw [show (fun s ↦ -Nt s * cos (φ s - shearAngleOn L xs zs φ s) -
        (Qt s / centerlineStretchOn L xs zs s) * sin (φ s - shearAngleOn L xs zs φ s)) =
      fun s ↦ -(Nt s * cos (φ s - shearAngleOn L xs zs φ s) +
        (Qt s / centerlineStretchOn L xs zs s) * sin (φ s - shearAngleOn L xs zs φ s)) from
      funext fun _ ↦ by ring]
    exact (hFx.differentiableOn one_ne_zero ξ hξ).hasDerivWithinAt.neg.derivWithin (hud ξ hξ)
  rw [hdneg]; dsimp only [zResX, zResZ, zResPhi]; ring

private lemma integral_zRes_zero (hL : 0 < L) {Nt Qt M : ℝ → ℝ}
    (heq : ZieglerDiffEquilibrium L px pz m xs zs φ Nt Qt M) (δxs δzs δφ : ℝ → ℝ) :
    (∫ ξ in (0 : ℝ)..L, (zResX L px xs zs φ Nt Qt ξ * δxs ξ +
      zResZ L pz xs zs φ Nt Qt ξ * δzs ξ + zResPhi L m Qt M ξ * δφ ξ)) = 0 := by
  refine (intervalIntegral.integral_congr fun ξ hξ ↦ ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le hL.le] at hξ; obtain ⟨h1, h2, h3⟩ := heq ξ hξ
  simp [zResX, zResZ, zResPhi, sub_eq_zero.mpr h1, sub_eq_zero.mpr h2, sub_eq_zero.mpr h3]

/-- **Fixed-end variational stationarity theorem**: vanishing first variation of
`zieglerTotalPotential` for all `C^2` fixed-end perturbations is equivalent to
`ZieglerDiffEquilibrium` on `[0, L]`. -/
theorem zieglerTotalPotential_stationary_fixed_ends_iff (S : SectionStiffness) (hL : 0 < L)
    (hpx : ContinuousOn px (Icc 0 L)) (hpz : ContinuousOn pz (Icc 0 L))
    (hm : ContinuousOn m (Icc 0 L)) (hxs : ContDiffOn ℝ 2 xs (Icc 0 L))
    (hzs : ContDiffOn ℝ 2 zs (Icc 0 L)) (hφ : ContDiffOn ℝ 2 φ (Icc 0 L))
    (hvx : ∀ ξ ∈ Icc 0 L, 0 < derivWithin xs (Icc 0 L) ξ) :
    (∀ δxs δzs δφ : ℝ → ℝ, ContDiffOn ℝ 2 δxs (Icc 0 L) → ContDiffOn ℝ 2 δzs (Icc 0 L) →
        ContDiffOn ℝ 2 δφ (Icc 0 L) → δxs 0 = 0 → δxs L = 0 → δzs 0 = 0 → δzs L = 0 →
        δφ 0 = 0 → δφ L = 0 → HasDerivAt (fun t : ℝ ↦
          zieglerTotalPotential S L px pz m (xs + t • δxs) (zs + t • δzs) (φ + t • δφ)) 0 0) ↔
      ZieglerDiffEquilibrium L px pz m xs zs φ (zieglerNormalForceOn S L xs zs)
        (zieglerShearConjForceOn S L xs zs φ) (zieglerMomentOn S L φ) := by
  have hud := uniqueDiffOn_Icc hL
  set Nt := zieglerNormalForceOn S L xs zs; set Qt := zieglerShearConjForceOn S L xs zs φ
  set M := zieglerMomentOn S L φ
  obtain ⟨_, hQt1, _, hM1⟩ := contDiffOn_zieglerForces S hL hxs hzs hφ hvx
  obtain ⟨hFx, hFz, _⟩ := zieglerFluxReg S hL hxs hzs hφ hvx
  have hc02 : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 L) := contDiffOn_const
  constructor
  · intro hstat
    have hibp0 {d1 d2 d3} (h1 : ContDiffOn ℝ 2 d1 (Icc 0 L)) (h2 : ContDiffOn ℝ 2 d2 (Icc 0 L))
        (h3 : ContDiffOn ℝ 2 d3 (Icc 0 L)) (x0 : d1 0 = 0) (xL : d1 L = 0) (z0 : d2 0 = 0)
        (zL : d2 L = 0) (p0 : d3 0 = 0) (pL : d3 L = 0) :
        (∫ ξ in (0 : ℝ)..L, (zResX L px xs zs φ Nt Qt ξ * d1 ξ +
          zResZ L pz xs zs φ Nt Qt ξ * d2 ξ + zResPhi L m Qt M ξ * d3 ξ)) = 0 := by
      simpa [zieglerBoundaryVirtualWork_def, x0, xL, z0, zL, p0, pL] using
        (hasDerivAt_zieglerTotalPotential_ibp S hL hpx hpz hm hxs hzs hφ (h1.of_le (by norm_num))
          (h2.of_le (by norm_num)) (h3.of_le (by norm_num)) hvx).unique
          (hstat d1 d2 d3 h1 h2 h3 x0 xL z0 zL p0 pL)
    have hrx0 := eq_zero_on_Icc_of_integral_mul_smooth_zero hL
      ((hFx.continuousOn_derivWithin hud le_rfl).neg.sub hpx) fun η hη h0 hL0 ↦ by
        simpa [zResX] using
          hibp0 (hη.contDiffOn.of_le (by norm_num)) hc02 hc02 h0 hL0 rfl rfl rfl rfl
    have hrz0 := eq_zero_on_Icc_of_integral_mul_smooth_zero hL
      ((hFz.continuousOn_derivWithin hud le_rfl).sub hpz) fun η hη h0 hL0 ↦ by
        simpa [zResZ] using
          hibp0 hc02 (hη.contDiffOn.of_le (by norm_num)) hc02 rfl rfl h0 hL0 rfl rfl
    have hrφ0 := eq_zero_on_Icc_of_integral_mul_smooth_zero hL
      ((hQt1.continuousOn.sub (hM1.continuousOn_derivWithin hud le_rfl)).sub hm)
      fun η hη h0 hL0 ↦ by
        simpa [zResPhi] using
          hibp0 hc02 hc02 (hη.contDiffOn.of_le (by norm_num)) rfl rfl rfl rfl h0 hL0
    exact fun ξ hξ ↦ ⟨sub_eq_zero.mp (hrx0 ξ hξ), sub_eq_zero.mp (hrz0 ξ hξ),
      sub_eq_zero.mp (hrφ0 ξ hξ)⟩
  · intro heq d1 d2 d3 h1 h2 h3 x0 xL z0 zL p0 pL
    refine (hasDerivAt_zieglerTotalPotential_ibp S hL hpx hpz hm hxs hzs hφ
      (h1.of_le (by norm_num)) (h2.of_le (by norm_num)) (h3.of_le (by norm_num))
      hvx).congr_deriv ?_
    rw [integral_zRes_zero hL heq]
    simp [zieglerBoundaryVirtualWork_def, x0, xL, z0, zL, p0, pL]

/-- **Free-end variational stationarity theorem**: vanishing first variation of
`zieglerAugmentedPotential` for arbitrary `C^2` variations is equivalent to true-shear differential
equilibrium on `[0, L]` (`\label{em1}`–`\label{em3}`) together with left-end (`\label{ee86}`–
`\label{ee88}`) and right-end static boundary conditions. -/
theorem zieglerAugmentedPotential_stationary_free_ends_iff (S : SectionStiffness)
    (Xab Zab Mab Xba Zba Mba : ℝ) (hL : 0 < L) (hpx : ContinuousOn px (Icc 0 L))
    (hpz : ContinuousOn pz (Icc 0 L)) (hm : ContinuousOn m (Icc 0 L))
    (hxs : ContDiffOn ℝ 2 xs (Icc 0 L)) (hzs : ContDiffOn ℝ 2 zs (Icc 0 L))
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 L)) (hvx : ∀ ξ ∈ Icc 0 L, 0 < derivWithin xs (Icc 0 L) ξ) :
    (∀ δxs δzs δφ : ℝ → ℝ, ContDiffOn ℝ 2 δxs (Icc 0 L) → ContDiffOn ℝ 2 δzs (Icc 0 L) →
        ContDiffOn ℝ 2 δφ (Icc 0 L) → HasDerivAt (fun t : ℝ ↦
          zieglerAugmentedPotential S Xab Zab Mab Xba Zba Mba L px pz m
            (xs + t • δxs) (zs + t • δzs) (φ + t • δφ)) 0 0) ↔
      (ZieglerTrueShearDiffEquilibrium L px pz m xs zs φ (zieglerNormalForceOn S L xs zs)
          (zieglerTrueShearForceOn S L xs zs φ) (zieglerMomentOn S L φ) ∧
        ZieglerLeftEndBC Xab Zab Mab L xs zs φ (zieglerNormalForceOn S L xs zs)
          (zieglerTrueShearForceOn S L xs zs φ) (zieglerMomentOn S L φ) ∧
        ZieglerRightEndBC Xba Zba Mba L xs zs φ (zieglerNormalForceOn S L xs zs)
          (zieglerTrueShearForceOn S L xs zs φ) (zieglerMomentOn S L φ)) := by
  set Nt := zieglerNormalForceOn S L xs zs; set Qt := zieglerShearConjForceOn S L xs zs φ
  set Qs := zieglerTrueShearForceOn S L xs zs φ; set M := zieglerMomentOn S L φ
  have hc02 : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 L) := contDiffOn_const
  have cancelL {a b : ℝ} (h : (a - b) * L = 0) : a = b :=
    sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hL.ne')
  have haug {d1 d2 d3 : ℝ → ℝ} (h1 : ContDiffOn ℝ 2 d1 (Icc 0 L))
      (h2 : ContDiffOn ℝ 2 d2 (Icc 0 L)) (h3 : ContDiffOn ℝ 2 d3 (Icc 0 L))
      (heq : ZieglerDiffEquilibrium L px pz m xs zs φ Nt Qt M) :
      HasDerivAt (fun t : ℝ ↦ zieglerAugmentedPotential S Xab Zab Mab Xba Zba Mba L px pz m
          (xs + t • d1) (zs + t • d2) (φ + t • d3))
        (zieglerBoundaryVirtualWork L xs zs φ Nt Qt M d1 d2 d3 L -
          zieglerBoundaryVirtualWork L xs zs φ Nt Qt M d1 d2 d3 0 +
          (-(Xab * d1 0 + Zab * d2 0 + Mab * d3 0) -
            (Xba * d1 L + Zba * d2 L + Mba * d3 L))) 0 :=
    ((hasDerivAt_zieglerTotalPotential_ibp S hL hpx hpz hm hxs hzs hφ (h1.of_le (by norm_num))
      (h2.of_le (by norm_num)) (h3.of_le (by norm_num)) hvx).fun_add
      (hasDerivAt_zieglerEndLoadPotential Xab Zab Mab Xba Zba Mba L xs zs φ d1 d2 d3)).congr_deriv
      (by rw [integral_zRes_zero hL heq, add_zero])
  constructor
  · intro hstat
    have heq := (zieglerTotalPotential_stationary_fixed_ends_iff S hL hpx hpz hm hxs hzs hφ
      hvx).mp fun d1 d2 d3 h1 h2 h3 x0 xL z0 zL p0 pL ↦
        (((hstat d1 d2 d3 h1 h2 h3).fun_sub (by
          simpa [x0, xL, z0, zL, p0, pL] using
            hasDerivAt_zieglerEndLoadPotential Xab Zab Mab Xba Zba Mba L xs zs φ d1 d2 d3)
          ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
            dsimp only; rw [zieglerAugmentedPotential_def]; ring)).congr_deriv (sub_zero 0)
    set η0 : ℝ → ℝ := fun s ↦ L - s; set ηL : ℝ → ℝ := fun s ↦ s
    have hη0 : ContDiffOn ℝ 2 η0 (Icc 0 L) := contDiffOn_const.sub contDiffOn_id
    have hηL : ContDiffOn ℝ 2 ηL (Icc 0 L) := contDiffOn_id
    have hb {d1 d2 d3} h1 h2 h3 := (haug h1 h2 h3 heq).unique (hstat d1 d2 d3 h1 h2 h3)
    have hLx := hb hη0 hc02 hc02; have hLz := hb hc02 hη0 hc02; have hLp := hb hc02 hc02 hη0
    have hRx := hb hηL hc02 hc02; have hRz := hb hc02 hηL hc02; have hRp := hb hc02 hc02 hηL
    simp only [zieglerBoundaryVirtualWork_def, η0, ηL, sub_self, sub_zero, mul_zero,
      add_zero, zero_add] at hLx hLz hLp hRx hRz hRp
    refine ⟨(zieglerDiffEquilibrium_iff_trueShear S hvx).mp heq, ?_, ?_⟩
    · rw [ZieglerLeftEndBC_def]; dsimp only [Nt, Qs, M]
      rw [zieglerTrueShearForceOn_eq_div S L xs zs φ 0]
      exact ⟨cancelL (by linarith), cancelL (by linarith), cancelL (by linarith)⟩
    · rw [ZieglerRightEndBC_def]; dsimp only [Nt, Qs, M]
      rw [zieglerTrueShearForceOn_eq_div S L xs zs φ L]
      exact ⟨cancelL (by linarith), cancelL (by linarith), cancelL (by linarith)⟩
  · rintro ⟨hts, hl, hr⟩ d1 d2 d3 h1 h2 h3
    have heq := (zieglerDiffEquilibrium_iff_trueShear S hvx).mpr hts
    rw [ZieglerLeftEndBC_def] at hl; rw [ZieglerRightEndBC_def] at hr
    dsimp only [Nt, Qs, M] at hl hr; rw [zieglerTrueShearForceOn_eq_div] at hl hr
    refine (haug h1 h2 h3 heq).congr_deriv ?_
    rw [zieglerBoundaryVirtualWork_def, zieglerBoundaryVirtualWork_def]
    linarith [congrArg (· * d1 0) hl.1, congrArg (· * d2 0) hl.2.1, congrArg (· * d3 0) hl.2.2,
      congrArg (· * d1 L) hr.1, congrArg (· * d2 L) hr.2.1, congrArg (· * d3 L) hr.2.2]

end Stationarity

end Papers.arxiv_2410_04915
