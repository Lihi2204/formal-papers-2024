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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reissner Beam Variational Derivation, Equilibrium, and First-Order ODE System

Variational formulation, integration-by-parts first variation, differential and static boundary
equilibrium equivalences, analytical integration to the first-order Reissner ordinary differential
equations, and shear-rigid Kirchhoff local-displacement reduction under standard Lean axioms for
Milan Jirásek, Martin Horák, Emma La Malfa Ribolla, and Chiara Bonvissuto (`arXiv:2410.04915v3`,
Section 2.2 and Appendix A.1).
-/

public section
noncomputable section
namespace Papers.arxiv_2410_04915
open MeasureTheory Set Filter Topology
open Real (cos sin contDiff_cos contDiff_sin continuous_cos continuous_sin hasDerivAt_cos
  hasDerivAt_sin sin_sq_add_cos_sq)
open intervalIntegral (integral_congr integral_add integral_sub integral_zero integral_nonneg
  integral_pos)
local notation:max "I0" => Icc (0 : ℝ)
local notation:max "∂[" L "](" f ")" => derivWithin f (Icc (0 : ℝ) L)
private lemma ii_of_contOn {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ} (hg : ContinuousOn g (I0 L)) :
    IntervalIntegrable g volume 0 L := (hg.mono (by rw [uIcc_of_le hL])).intervalIntegrable
private lemma c2_to_c1 {s : Set ℝ} {g : ℝ → ℝ} (h : ContDiffOn ℝ 2 g s) : ContDiffOn ℝ 1 g s :=
  h.of_le (by norm_num)
/-! ### Sectional internal forces and potential energy functionals -/
/-- Curve-level Reissner sectional normal force `N(ξ) = EA ε(ξ)` along `[0, L]`. -/
def reissnerNormalForceOn (S : SectionStiffness) (L : ℝ) (xs zs φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  reissnerSecNormal S (reissnerAxialStrainOn L xs zs φ ξ)
theorem reissnerNormalForceOn_def (S L xs zs φ ξ) : reissnerNormalForceOn S L xs zs φ ξ =
    reissnerSecNormal S (reissnerAxialStrainOn L xs zs φ ξ) := by rfl
/-- Curve-level Reissner sectional shear force `Q(ξ) = GA_s γ(ξ)` along `[0, L]`. -/
def reissnerShearForceOn (S : SectionStiffness) (L : ℝ) (xs zs φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  reissnerSecShear S (reissnerShearStrainOn L xs zs φ ξ)
theorem reissnerShearForceOn_def (S L xs zs φ ξ) : reissnerShearForceOn S L xs zs φ ξ =
    reissnerSecShear S (reissnerShearStrainOn L xs zs φ ξ) := by rfl
/-- Curve-level sectional bending moment `M(ξ) = EI κ(ξ)` along `[0, L]`. -/
def bendingMomentOn (S : SectionStiffness) (L : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  secMoment S (curvatureOn L φ ξ)
theorem bendingMomentOn_def (S L φ ξ) :
    bendingMomentOn S L φ ξ = secMoment S (curvatureOn L φ ξ) := by rfl
private lemma reissnerForceReg (S : SectionStiffness) {L : ℝ} (hL : 0 < L) {xs zs φ : ℝ → ℝ}
    (hx : ContDiffOn ℝ 2 xs (I0 L)) (hz : ContDiffOn ℝ 2 zs (I0 L))
    (hφ : ContDiffOn ℝ 2 φ (I0 L)) :
    let N := reissnerNormalForceOn S L xs zs φ; let Q := reissnerShearForceOn S L xs zs φ
    let M := bendingMomentOn S L φ
    ContDiffOn ℝ 1 N (I0 L) ∧ ContDiffOn ℝ 1 Q (I0 L) ∧ ContDiffOn ℝ 1 M (I0 L) ∧
      ContDiffOn ℝ 1 (fun s ↦ N s * cos (φ s) + Q s * sin (φ s)) (I0 L) ∧
      ContDiffOn ℝ 1 (fun s ↦ N s * sin (φ s) - Q s * cos (φ s)) (I0 L) ∧
      ContinuousOn (fun ξ ↦ -reissnerShearStrainOn L xs zs φ ξ * N ξ +
        (1 + reissnerAxialStrainOn L xs zs φ ξ) * Q ξ - ∂[L](M) ξ) (I0 L) := by
  intro N Q M; have hud := uniqueDiffOn_Icc hL; have hφ1 := c2_to_c1 hφ
  have hdx := hx.derivWithin hud (m := 1) le_rfl; have hdz := hz.derivWithin hud (m := 1) le_rfl
  have hc := contDiff_cos.comp_contDiffOn hφ1; have hs := contDiff_sin.comp_contDiffOn hφ1
  have hε : ContDiffOn ℝ 1 (reissnerAxialStrainOn L xs zs φ) (I0 L) := (((hdx.mul hc).sub
    (hdz.mul hs)).sub contDiffOn_const).congr fun _ _ ↦ by
      rw [reissnerAxialStrainOn_def, reissnerAxialStrain_def]; rfl
  have hγ : ContDiffOn ℝ 1 (reissnerShearStrainOn L xs zs φ) (I0 L) := ((hdx.mul hs).add
    (hdz.mul hc)).congr fun _ _ ↦ by rw [reissnerShearStrainOn_def, reissnerShearStrain_def]; rfl
  have hN : ContDiffOn ℝ 1 N (I0 L) := (contDiffOn_const.mul hε).congr fun _ _ ↦ by
    dsimp only [N]; rw [reissnerNormalForceOn_def, reissnerSecNormal_def]
  have hQ : ContDiffOn ℝ 1 Q (I0 L) := (contDiffOn_const.mul hγ).congr fun _ _ ↦ by
    dsimp only [Q]; rw [reissnerShearForceOn_def, reissnerSecShear_def]
  have hM : ContDiffOn ℝ 1 M (I0 L) := (contDiffOn_const.mul (hφ.derivWithin hud (m := 1) le_rfl)
    ).congr fun _ _ ↦ by dsimp [M]; rw [bendingMomentOn_def, secMoment_def, curvatureOn_def]
  exact ⟨hN, hQ, hM, (hN.mul hc).add (hQ.mul hs), (hN.mul hs).sub (hQ.mul hc),
    ((hγ.continuousOn.neg.mul hN.continuousOn).add ((continuousOn_const.add hε.continuousOn).mul
      hQ.continuousOn)).sub (hM.continuousOn_derivWithin hud le_rfl)⟩
/-- Total elastic strain energy stored in a planar Reissner beam along `[0, L]`. -/
def reissnerInternalEnergy (S : SectionStiffness) (L : ℝ) (xs zs φ : ℝ → ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..L, reissnerEnergyDensity S (reissnerAxialStrainOn L xs zs φ ξ)
    (reissnerShearStrainOn L xs zs φ ξ) (curvatureOn L φ ξ)
theorem reissnerInternalEnergy_def (S L xs zs φ) : reissnerInternalEnergy S L xs zs φ =
    ∫ ξ in (0 : ℝ)..L, reissnerEnergyDensity S (reissnerAxialStrainOn L xs zs φ ξ)
      (reissnerShearStrainOn L xs zs φ ξ) (curvatureOn L φ ξ) := by rfl
/-- Total Reissner elastic strain energy is nonnegative when `0 ≤ L` and `S.IsPositive`. -/
theorem reissnerInternalEnergy_nonneg {S : SectionStiffness} (hS : S.IsPositive) {L : ℝ}
    (hL : 0 ≤ L) (xs zs φ : ℝ → ℝ) : 0 ≤ reissnerInternalEnergy S L xs zs φ :=
  reissnerInternalEnergy_def S L xs zs φ ▸
    integral_nonneg hL fun _ _ ↦ reissnerEnergyDensity_nonneg hS _ _ _
/-- Total Reissner elastic strain energy vanishes in the undeformed horizontal beam (`0 ≤ L`). -/
theorem reissnerInternalEnergy_undeformed (S : SectionStiffness) {L : ℝ} (hL : 0 ≤ L) :
    reissnerInternalEnergy S L (fun s ↦ s) (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  rcases hL.eq_or_lt with rfl | hp; · simp [reissnerInternalEnergy_def]
  rw [reissnerInternalEnergy_def]; refine (integral_congr fun ξ hξ ↦ ?_).trans integral_zero
  rw [uIcc_of_le hp.le] at hξ; rw [reissnerAxialStrainOn_undeformed hp hξ,
    reissnerShearStrainOn_undeformed, curvatureOn_const, reissnerEnergyDensity_zero]
/-- External potential energy `E_ext = -∫_0^L (p_x x_s + p_z z_s + m φ) dξ` of loads. -/
def externalLoadPotential (L : ℝ) (px pz m xs zs φ : ℝ → ℝ) : ℝ :=
  -∫ ξ in (0 : ℝ)..L, (px ξ * xs ξ + pz ξ * zs ξ + m ξ * φ ξ)
theorem externalLoadPotential_def (L px pz m xs zs φ) : externalLoadPotential L px pz m xs zs φ =
    -∫ ξ in (0 : ℝ)..L, (px ξ * xs ξ + pz ξ * zs ξ + m ξ * φ ξ) := by rfl
/-- External potential energy of concentrated forces and moments at `ξ = 0` and `ξ = L`. -/
def endLoadPotential (Xab Zab Mab Xba Zba Mba L : ℝ) (xs zs φ : ℝ → ℝ) : ℝ :=
  -(Xab * xs 0 + Zab * zs 0 + Mab * φ 0) - (Xba * xs L + Zba * zs L + Mba * φ L)
theorem endLoadPotential_def (Xab Zab Mab Xba Zba Mba L xs zs φ) :
    endLoadPotential Xab Zab Mab Xba Zba Mba L xs zs φ =
      -(Xab * xs 0 + Zab * zs 0 + Mab * φ 0) - (Xba * xs L + Zba * zs L + Mba * φ L) := by rfl
/-- Total potential energy `E = E_int + E_ext` of a Reissner beam under distributed loads. -/
def reissnerTotalPotential (S : SectionStiffness) (L : ℝ) (px pz m xs zs φ : ℝ → ℝ) : ℝ :=
  reissnerInternalEnergy S L xs zs φ + externalLoadPotential L px pz m xs zs φ
theorem reissnerTotalPotential_def (S L px pz m xs zs φ) :
    reissnerTotalPotential S L px pz m xs zs φ =
      reissnerInternalEnergy S L xs zs φ + externalLoadPotential L px pz m xs zs φ := by rfl
/-- Augmented total potential energy `E_aug = E_int + E_ext + E_ext,ends` including end loads. -/
def reissnerAugmentedPotential (S : SectionStiffness) (Xab Zab Mab Xba Zba Mba L : ℝ)
    (px pz m xs zs φ : ℝ → ℝ) : ℝ :=
  reissnerTotalPotential S L px pz m xs zs φ + endLoadPotential Xab Zab Mab Xba Zba Mba L xs zs φ
theorem reissnerAugmentedPotential_def (S Xab Zab Mab Xba Zba Mba L px pz m xs zs φ) :
    reissnerAugmentedPotential S Xab Zab Mab Xba Zba Mba L px pz m xs zs φ =
      reissnerTotalPotential S L px pz m xs zs φ +
        endLoadPotential Xab Zab Mab Xba Zba Mba L xs zs φ := by rfl
/-! ### Virtual strain identities and integration-by-parts first variation -/
section Variations
variable {L ξ : ℝ} {px pz m xs zs φ δxs δzs δφ N Q M : ℝ → ℝ}
private lemma dw_add_smul (hL : 0 < L) (hξ : ξ ∈ I0 L) {f g : ℝ → ℝ}
    (hf : DifferentiableWithinAt ℝ f (I0 L) ξ) (hg : DifferentiableWithinAt ℝ g (I0 L) ξ)
    (t : ℝ) : ∂[L](f + t • g) ξ = ∂[L](f) ξ + t * ∂[L](g) ξ :=
  (hf.hasDerivWithinAt.add (hg.hasDerivWithinAt.const_mul t)).derivWithin
    (uniqueDiffOn_Icc hL ξ hξ)
private lemma hasDerivAt_affine (a b t : ℝ) : HasDerivAt (fun τ : ℝ ↦ a + τ * b) b t :=
  (((hasDerivAt_id' t).mul_const b).const_add a).congr_deriv (by ring)
private lemma hasDerivAt_strains_line (a b c da db dc t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (a + τ * da) * cos (c + τ * dc) - (b + τ * db) * sin (c + τ * dc) - 1)
      (cos (c + t * dc) * da - sin (c + t * dc) * db -
        ((a + t * da) * sin (c + t * dc) + (b + t * db) * cos (c + t * dc)) * dc) t ∧
    HasDerivAt (fun τ : ℝ ↦ (a + τ * da) * sin (c + τ * dc) + (b + τ * db) * cos (c + τ * dc))
      (sin (c + t * dc) * da + cos (c + t * dc) * db +
        ((a + t * da) * cos (c + t * dc) - (b + t * db) * sin (c + t * dc)) * dc) t := by
  let lin := hasDerivAt_affine; have hc := (hasDerivAt_cos (c + t * dc)).comp t (lin c dc t)
  have hs := (hasDerivAt_sin (c + t * dc)).comp t (lin c dc t)
  exact ⟨((((lin a da t).mul hc).sub ((lin b db t).mul hs)).sub_const 1).congr_deriv
    (by dsimp; ring), (((lin a da t).mul hs).add ((lin b db t).mul hc)).congr_deriv
    (by dsimp; ring)⟩
/-- First variation `δε = cos φ δx_s' - sin φ δz_s' - γ δφ` of `reissnerAxialStrainOn` at `0`. -/
theorem hasDerivAt_reissnerAxialStrainOn_variation (hL : 0 < L) (hξ : ξ ∈ Icc 0 L)
    (hx : DifferentiableWithinAt ℝ xs (Icc 0 L) ξ) (hz : DifferentiableWithinAt ℝ zs (Icc 0 L) ξ)
    (hdx : DifferentiableWithinAt ℝ δxs (Icc 0 L) ξ)
    (hdz : DifferentiableWithinAt ℝ δzs (Icc 0 L) ξ) :
    HasDerivAt (fun t : ℝ ↦ reissnerAxialStrainOn L (xs + t • δxs) (zs + t • δzs) (φ + t • δφ) ξ)
      (cos (φ ξ) * derivWithin δxs (Icc 0 L) ξ - sin (φ ξ) * derivWithin δzs (Icc 0 L) ξ -
        reissnerShearStrainOn L xs zs φ ξ * δφ ξ) 0 :=
  ((hasDerivAt_strains_line (∂[L](xs) ξ) (∂[L](zs) ξ) (φ ξ) (∂[L](δxs) ξ) (∂[L](δzs) ξ) (δφ ξ) 0
    ).1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by rw [reissnerAxialStrainOn_def,
      reissnerAxialStrain_def, dw_add_smul hL hξ hx hdx t, dw_add_smul hL hξ hz hdz t]; rfl)
    ).congr_deriv (by simp [reissnerShearStrainOn_def, reissnerShearStrain_def])
/-- Geometric first variation `δε = cos φ δx_s' - sin φ δz_s' - λ_s sin χ δφ` (`0 < x_s'(ξ)`). -/
theorem hasDerivAt_reissnerAxialStrainOn_variation_geometric (hL : 0 < L) (hξ : ξ ∈ Icc 0 L)
    (hx : DifferentiableWithinAt ℝ xs (Icc 0 L) ξ) (hz : DifferentiableWithinAt ℝ zs (Icc 0 L) ξ)
    (hdx : DifferentiableWithinAt ℝ δxs (Icc 0 L) ξ)
    (hdz : DifferentiableWithinAt ℝ δzs (Icc 0 L) ξ) (hvx : 0 < derivWithin xs (Icc 0 L) ξ) :
    HasDerivAt (fun t : ℝ ↦ reissnerAxialStrainOn L (xs + t • δxs) (zs + t • δzs) (φ + t • δφ) ξ)
      (cos (φ ξ) * derivWithin δxs (Icc 0 L) ξ - sin (φ ξ) * derivWithin δzs (Icc 0 L) ξ -
        centerlineStretchOn L xs zs ξ * sin (shearAngleOn L xs zs φ ξ) * δφ ξ) 0 :=
  (hasDerivAt_reissnerAxialStrainOn_variation hL hξ hx hz hdx hdz).congr_deriv <| by
    rw [reissnerShearStrainOn_def,
      reissnerShearStrain_eq_centerlineStretch_mul_sin_shearAngle hvx, centerlineStretchOn_def,
      shearAngleOn_def]
/-- First variation `δγ = sin φ δx_s' + cos φ δz_s' + (1 + ε) δφ` of `reissnerShearStrainOn`. -/
theorem hasDerivAt_reissnerShearStrainOn_variation (hL : 0 < L) (hξ : ξ ∈ Icc 0 L)
    (hx : DifferentiableWithinAt ℝ xs (Icc 0 L) ξ) (hz : DifferentiableWithinAt ℝ zs (Icc 0 L) ξ)
    (hdx : DifferentiableWithinAt ℝ δxs (Icc 0 L) ξ)
    (hdz : DifferentiableWithinAt ℝ δzs (Icc 0 L) ξ) :
    HasDerivAt (fun t : ℝ ↦ reissnerShearStrainOn L (xs + t • δxs) (zs + t • δzs) (φ + t • δφ) ξ)
      (sin (φ ξ) * derivWithin δxs (Icc 0 L) ξ + cos (φ ξ) * derivWithin δzs (Icc 0 L) ξ +
        (1 + reissnerAxialStrainOn L xs zs φ ξ) * δφ ξ) 0 :=
  ((hasDerivAt_strains_line (∂[L](xs) ξ) (∂[L](zs) ξ) (φ ξ) (∂[L](δxs) ξ) (∂[L](δzs) ξ) (δφ ξ) 0
    ).2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by rw [reissnerShearStrainOn_def,
      reissnerShearStrain_def, dw_add_smul hL hξ hx hdx t, dw_add_smul hL hξ hz hdz t]; rfl)
    ).congr_deriv (by simp [reissnerAxialStrainOn_def, reissnerAxialStrain_def])
/-- Geometric first variation `δγ = sin φ δx_s' + cos φ δz_s' + λ_s cos χ δφ` (`0 < x_s'(ξ)`). -/
theorem hasDerivAt_reissnerShearStrainOn_variation_geometric (hL : 0 < L) (hξ : ξ ∈ Icc 0 L)
    (hx : DifferentiableWithinAt ℝ xs (Icc 0 L) ξ) (hz : DifferentiableWithinAt ℝ zs (Icc 0 L) ξ)
    (hdx : DifferentiableWithinAt ℝ δxs (Icc 0 L) ξ)
    (hdz : DifferentiableWithinAt ℝ δzs (Icc 0 L) ξ) (hvx : 0 < derivWithin xs (Icc 0 L) ξ) :
    HasDerivAt (fun t : ℝ ↦ reissnerShearStrainOn L (xs + t • δxs) (zs + t • δzs) (φ + t • δφ) ξ)
      (sin (φ ξ) * derivWithin δxs (Icc 0 L) ξ + cos (φ ξ) * derivWithin δzs (Icc 0 L) ξ +
        centerlineStretchOn L xs zs ξ * cos (shearAngleOn L xs zs φ ξ) * δφ ξ) 0 :=
  (hasDerivAt_reissnerShearStrainOn_variation hL hξ hx hz hdx hdz).congr_deriv <| by
    rw [reissnerAxialStrainOn_def,
      reissnerAxialStrain_eq_centerlineStretch_mul_cos_shearAngle hvx, centerlineStretchOn_def,
      shearAngleOn_def]; ring
/-- First variation `δκ = δφ'` (`HasDerivAt` at `t = 0`) of bending curvature along `[0, L]`. -/
theorem hasDerivAt_curvatureOn_variation (hL : 0 < L) (hξ : ξ ∈ Icc 0 L)
    (hφ : DifferentiableWithinAt ℝ φ (Icc 0 L) ξ)
    (hδφ : DifferentiableWithinAt ℝ δφ (Icc 0 L) ξ) :
    HasDerivAt (fun t : ℝ ↦ curvatureOn L (φ + t • δφ) ξ) (curvatureOn L δφ ξ) 0 :=
  ((hasDerivAt_affine (∂[L](φ) ξ) (∂[L](δφ) ξ) 0).congr_of_eventuallyEq (Eventually.of_forall
    fun t ↦ by rw [curvatureOn_def, dw_add_smul hL hξ hφ hδφ t])).congr_deriv
    (curvatureOn_def L δφ ξ).symm
/-- Internal virtual work theorem for the Reissner elastic strain energy (`0 < L`, `C^1`). -/
theorem hasDerivAt_reissnerInternalEnergy_virtualWork (S : SectionStiffness) (hL : 0 < L)
    (hx : ContDiffOn ℝ 1 xs (Icc 0 L)) (hz : ContDiffOn ℝ 1 zs (Icc 0 L))
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 L)) (hdx : ContDiffOn ℝ 1 δxs (Icc 0 L))
    (hdz : ContDiffOn ℝ 1 δzs (Icc 0 L)) (hdφ : ContDiffOn ℝ 1 δφ (Icc 0 L)) :
    let N := reissnerNormalForceOn S L xs zs φ; let Q := reissnerShearForceOn S L xs zs φ
    let M := bendingMomentOn S L φ; HasDerivAt (fun t : ℝ ↦
        reissnerInternalEnergy S L (xs + t • δxs) (zs + t • δzs) (φ + t • δφ))
      (∫ ξ in (0 : ℝ)..L, (N ξ * (cos (φ ξ) * derivWithin δxs (Icc 0 L) ξ -
          sin (φ ξ) * derivWithin δzs (Icc 0 L) ξ - reissnerShearStrainOn L xs zs φ ξ * δφ ξ) +
        Q ξ * (sin (φ ξ) * derivWithin δxs (Icc 0 L) ξ + cos (φ ξ) * derivWithin δzs (Icc 0 L) ξ +
          (1 + reissnerAxialStrainOn L xs zs φ ξ) * δφ ξ) + M ξ * curvatureOn L δφ ξ)) 0 := by
  intro N Q M; have hud := uniqueDiffOn_Icc hL
  let vx := ∂[L](xs); let vz := ∂[L](zs); let κ := ∂[L](φ); let dx := ∂[L](δxs)
  let dz := ∂[L](δzs); let dκ := ∂[L](δφ); let φF (t ξ : ℝ) := φ ξ + t * δφ ξ
  let κF (t ξ : ℝ) := κ ξ + t * dκ ξ; set K := Icc (-1 : ℝ) 1 ×ˢ I0 L
  let εF (t ξ : ℝ) := (vx ξ + t * dx ξ) * cos (φF t ξ) - (vz ξ + t * dz ξ) * sin (φF t ξ) - 1
  let γF (t ξ : ℝ) := (vx ξ + t * dx ξ) * sin (φF t ξ) + (vz ξ + t * dz ξ) * cos (φF t ξ)
  let F (t ξ : ℝ) := reissnerEnergyDensity S (εF t ξ) (γF t ξ) (κF t ξ)
  let Ft (t ξ : ℝ) := S.axial * εF t ξ * (cos (φF t ξ) * dx ξ - sin (φF t ξ) * dz ξ -
      γF t ξ * δφ ξ) + S.shear * γF t ξ * (sin (φF t ξ) * dx ξ + cos (φF t ξ) * dz ξ +
      (1 + εF t ξ) * δφ ξ) + S.bending * κF t ξ * dκ ξ
  have c0 {x : ℝ} : ContinuousOn (fun _ : ℝ × ℝ ↦ x) K := continuousOn_const
  have hp {g : ℝ → ℝ} (hg : ContinuousOn g (I0 L)) : ContinuousOn (fun p : ℝ × ℝ ↦ g p.2) K :=
    hg.comp continuousOn_snd fun _ h ↦ h.2
  have hd1 {g} (hg : ContDiffOn ℝ 1 g (I0 L)) := hp (hg.continuousOn_derivWithin hud le_rfl)
  have hL1 {a b : ℝ → ℝ} (ha : ContinuousOn (fun p : ℝ × ℝ ↦ a p.2) K)
      (hb : ContinuousOn (fun p : ℝ × ℝ ↦ b p.2) K) :
      ContinuousOn (fun p : ℝ × ℝ ↦ a p.2 + p.1 * b p.2) K := ha.add (continuousOn_fst.mul hb)
  have cdx := hd1 hdx; have cdz := hd1 hdz; have cdφ := hp hdφ.continuousOn
  have cx := hL1 (hd1 hx) cdx; have cz := hL1 (hd1 hz) cdz; have hκ := hL1 (hd1 hφ) (hd1 hdφ)
  have hc := continuous_cos.comp_continuousOn (hL1 (hp hφ.continuousOn) cdφ)
  have hs := continuous_sin.comp_continuousOn (hL1 (hp hφ.continuousOn) cdφ)
  have hε : ContinuousOn (Function.uncurry εF) K := ((cx.mul hc).sub (cz.mul hs)).sub c0
  have hγ : ContinuousOn (Function.uncurry γF) K := (cx.mul hs).add (cz.mul hc)
  have hFK : ContinuousOn (Function.uncurry F) K := (((c0.mul (hε.pow 2)).add
    (c0.mul (hγ.pow 2))).add (c0.mul (hκ.pow 2))).congr fun _ _ ↦
      reissnerEnergyDensity_def S _ _ _
  have hFtK : ContinuousOn (Function.uncurry Ft) K := (((c0.mul hε).mul (((hc.mul cdx).sub
    (hs.mul cdz)).sub (hγ.mul cdφ))).add ((c0.mul hγ).mul (((hs.mul cdx).add (hc.mul cdz)).add
    ((c0.add hε).mul cdφ)))).add ((c0.mul hκ).mul (hd1 hdφ))
  have hd (ξ) (_ : ξ ∈ I0 L) (t) (_ : t ∈ Icc (-1 : ℝ) 1) : HasDerivAt (F · ξ) (Ft t ξ) t := by
    obtain ⟨hdε, hdγ⟩ := hasDerivAt_strains_line (vx ξ) (vz ξ) (φ ξ) (dx ξ) (dz ξ) (δφ ξ) t
    exact (((((hdε.pow 2).const_mul ((1 / 2) * S.axial)).fun_add ((hdγ.pow 2).const_mul
      ((1 / 2) * S.shear))).fun_add (((hasDerivAt_affine (κ ξ) (dκ ξ) t).pow 2).const_mul
      ((1 / 2) * S.bending))).congr_deriv (by dsimp [Ft, εF, γF, φF]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ reissnerEnergyDensity_def S _ _ _)
  set μ := volume.restrict (Ioc 0 L); have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hnh : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨_, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), h0, ⟨le_rfl, hL.le⟩⟩ (continuous_norm.comp_continuousOn hFtK)
  have hFi {G : ℝ → ℝ → ℝ} (hG : ContinuousOn (Function.uncurry G) K) {t}
      (ht : t ∈ Icc (-1 : ℝ) 1) : Integrable (G t) μ :=
    ((hG.comp (continuousOn_const.prodMk continuousOn_id) fun _ hξ ↦ ⟨ht, hξ⟩).integrableOn_Icc
      ).mono_set Ioc_subset_Icc_self
  have hmain : HasDerivAt (fun t ↦ ∫ ξ in (0 : ℝ)..L, F t ξ) (∫ ξ in (0 : ℝ)..L, Ft 0 ξ) 0 := by
    simpa only [μ, intervalIntegral.integral_of_le hL.le] using
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnh (Filter.mem_of_superset hnh fun _ ht ↦
        (hFi hFK ht).aestronglyMeasurable) (hFi hFK h0) (hFi hFtK h0).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun ξ hξ t ht ↦ isMaxOn_iff.mp hp₀ (t, ξ)
          ⟨ht, Ioc_subset_Icc_self hξ⟩) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((ae_restrict_mem measurableSet_Ioc).mono fun ξ hξ t ht ↦
          hd ξ (Ioc_subset_Icc_self hξ) t ht)).2
  have hdw {u du} (hu : ContDiffOn ℝ 1 u (I0 L)) (hdu : ContDiffOn ℝ 1 du (I0 L)) {ξ}
      (hξ : ξ ∈ I0 L) (t) := dw_add_smul hL hξ (hu.differentiableOn (by simp) ξ hξ)
    (hdu.differentiableOn (by simp) ξ hξ) t
  refine (hmain.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    dsimp only; rw [reissnerInternalEnergy_def]; exact integral_congr fun ξ hξ ↦ (by
      rw [uIcc_of_le hL.le] at hξ; simp only [F, εF, γF, κF, φF, reissnerAxialStrainOn_def,
        reissnerAxialStrain_def, reissnerShearStrainOn_def, reissnerShearStrain_def,
        curvatureOn_def, hdw hx hdx hξ t, hdw hz hdz hξ t, hdw hφ hdφ hξ t]; rfl))).congr_deriv
    (integral_congr fun _ _ ↦ by simp only [Ft, εF, γF, κF, φF, vx, vz, κ, dx, dz, dκ, N, Q, M,
      zero_mul, add_zero, reissnerNormalForceOn_def, reissnerSecNormal_def,
      reissnerAxialStrainOn_def, reissnerAxialStrain_def, reissnerShearForceOn_def,
      reissnerSecShear_def, reissnerShearStrainOn_def, reissnerShearStrain_def,
      bendingMomentOn_def, secMoment_def, curvatureOn_def])
/-- Boundary virtual work `(N cos φ + Q sin φ) δx_s + (-N sin φ + Q cos φ) δz_s + M δφ` at `ξ`. -/
def reissnerBoundaryVirtualWork (φ N Q M δxs δzs δφ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (N ξ * cos (φ ξ) + Q ξ * sin (φ ξ)) * δxs ξ + (-N ξ * sin (φ ξ) + Q ξ * cos (φ ξ)) * δzs ξ +
    M ξ * δφ ξ
theorem reissnerBoundaryVirtualWork_def (φ N Q M δxs δzs δφ ξ) :
    reissnerBoundaryVirtualWork φ N Q M δxs δzs δφ ξ = (N ξ * cos (φ ξ) + Q ξ * sin (φ ξ)) *
      δxs ξ + (-N ξ * sin (φ ξ) + Q ξ * cos (φ ξ)) * δzs ξ + M ξ * δφ ξ := by rfl
private lemma integral_eq_sub_add_of_hasDerivWithinAt (hL : 0 < L) {B f g : ℝ → ℝ}
    (hB : ContDiffOn ℝ 1 B (I0 L)) (hg : ContinuousOn g (I0 L))
    (hd : ∀ ξ ∈ I0 L, HasDerivWithinAt B (f ξ - g ξ) (I0 L) ξ) :
    ∫ ξ in (0 : ℝ)..L, f ξ = B L - B 0 + ∫ ξ in (0 : ℝ)..L, g ξ := by
  have hud := uniqueDiffOn_Icc hL; have hfg : ContinuousOn (fun ξ ↦ f ξ - g ξ) (I0 L) :=
    (hB.continuousOn_derivWithin hud le_rfl).congr fun ξ hξ ↦
      ((hd ξ hξ).derivWithin (hud ξ hξ)).symm
  have hf : ContinuousOn f (I0 L) := (ContinuousOn.add hfg hg).congr fun _ _ ↦ by dsimp; ring
  have hif := ii_of_contOn hL.le hf; have hig := ii_of_contOn hL.le hg
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hB.continuousOn
    (fun ξ hξ ↦ (hd ξ (Ioo_subset_Icc_self hξ)).hasDerivAt (Icc_mem_nhds hξ.1 hξ.2)) (hif.sub hig)
  rw [integral_sub hif hig] at hsub; linarith
/-- Integration-by-parts first variation of `reissnerInternalEnergy` (`0 < L`, `C^2` state). -/
theorem hasDerivAt_reissnerInternalEnergy_ibp (S : SectionStiffness) (hL : 0 < L)
    (hx : ContDiffOn ℝ 2 xs (Icc 0 L)) (hz : ContDiffOn ℝ 2 zs (Icc 0 L))
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 L)) (hdx : ContDiffOn ℝ 1 δxs (Icc 0 L))
    (hdz : ContDiffOn ℝ 1 δzs (Icc 0 L)) (hdφ : ContDiffOn ℝ 1 δφ (Icc 0 L)) :
    let N := reissnerNormalForceOn S L xs zs φ; let Q := reissnerShearForceOn S L xs zs φ
    let M := bendingMomentOn S L φ; HasDerivAt (fun t : ℝ ↦
        reissnerInternalEnergy S L (xs + t • δxs) (zs + t • δzs) (φ + t • δφ))
      (reissnerBoundaryVirtualWork φ N Q M δxs δzs δφ L -
        reissnerBoundaryVirtualWork φ N Q M δxs δzs δφ 0 +
        ∫ ξ in (0 : ℝ)..L, (-derivWithin (fun s ↦ N s * cos (φ s) + Q s * sin (φ s)) (Icc 0 L) ξ *
          δxs ξ + derivWithin (fun s ↦ N s * sin (φ s) - Q s * cos (φ s)) (Icc 0 L) ξ * δzs ξ +
          (-reissnerShearStrainOn L xs zs φ ξ * N ξ + (1 + reissnerAxialStrainOn L xs zs φ ξ) *
            Q ξ - derivWithin M (Icc 0 L) ξ) * δφ ξ)) 0 := by
  intro N Q M; have hud := uniqueDiffOn_Icc hL
  obtain ⟨_, _, hM1, hFx1, hFz1, hcMom⟩ := reissnerForceReg S hL hx hz hφ
  refine (hasDerivAt_reissnerInternalEnergy_virtualWork S hL (c2_to_c1 hx) (c2_to_c1 hz)
    (c2_to_c1 hφ) hdx hdz hdφ).congr_deriv (integral_eq_sub_add_of_hasDerivWithinAt hL
      ((((hFx1.mul hdx).sub (hFz1.mul hdz)).add (hM1.mul hdφ)).congr fun _ _ ↦ by
        rw [reissnerBoundaryVirtualWork_def]; ring)
      ((((hFx1.continuousOn_derivWithin hud le_rfl).neg.mul hdx.continuousOn).add
        ((hFz1.continuousOn_derivWithin hud le_rfl).mul hdz.continuousOn)).add
        (hcMom.mul hdφ.continuousOn)) fun ξ hξ ↦ ?_)
  have hdu {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (I0 L)) :=
    (hu.differentiableOn (by simp) ξ hξ).hasDerivWithinAt
  exact (((((hdu hFx1).mul (hdu hdx)).fun_sub ((hdu hFz1).mul (hdu hdz))).fun_add
    ((hdu hM1).mul (hdu hdφ))).congr (fun _ _ ↦ by
      rw [reissnerBoundaryVirtualWork_def]; dsimp; ring)
    (by simp only [reissnerBoundaryVirtualWork_def, Pi.mul_apply]; ring)).congr_deriv
    (by rw [curvatureOn_def]; ring)
/-- First variation (`HasDerivAt` at `t = 0`) of `externalLoadPotential` (`0 ≤ L`). -/
theorem hasDerivAt_externalLoadPotential (hL : 0 ≤ L) (hpx : ContinuousOn px (Icc 0 L))
    (hpz : ContinuousOn pz (Icc 0 L)) (hm : ContinuousOn m (Icc 0 L))
    (hx : ContinuousOn xs (Icc 0 L)) (hz : ContinuousOn zs (Icc 0 L))
    (hφ : ContinuousOn φ (Icc 0 L)) (hdx : ContinuousOn δxs (Icc 0 L))
    (hdz : ContinuousOn δzs (Icc 0 L)) (hdφ : ContinuousOn δφ (Icc 0 L)) :
    HasDerivAt
      (fun t : ℝ ↦ externalLoadPotential L px pz m (xs + t • δxs) (zs + t • δzs) (φ + t • δφ))
      (-∫ ξ in (0 : ℝ)..L, (px ξ * δxs ξ + pz ξ * δzs ξ + m ξ * δφ ξ)) 0 := by
  let w0 (ξ : ℝ) := px ξ * xs ξ + pz ξ * zs ξ + m ξ * φ ξ
  let w1 (ξ : ℝ) := px ξ * δxs ξ + pz ξ * δzs ξ + m ξ * δφ ξ
  have hi0 : IntervalIntegrable w0 volume 0 L :=
    ii_of_contOn hL (((hpx.mul hx).add (hpz.mul hz)).add (hm.mul hφ))
  have hi1 : IntervalIntegrable w1 volume 0 L :=
    ii_of_contOn hL (((hpx.mul hdx).add (hpz.mul hdz)).add (hm.mul hdφ))
  refine (hasDerivAt_affine (externalLoadPotential L px pz m xs zs φ) (-∫ ξ in (0 : ℝ)..L, w1 ξ)
    0).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [externalLoadPotential_def, externalLoadPotential_def,
    show (fun ξ ↦ px ξ * (xs + t • δxs) ξ + pz ξ * (zs + t • δzs) ξ + m ξ * (φ + t • δφ) ξ) =
      fun ξ ↦ w0 ξ + t * w1 ξ from funext fun _ ↦ by simp [w0, w1]; ring,
    integral_add hi0 (hi1.const_mul t), intervalIntegral.integral_const_mul]; ring
end Variations
/-- First variation (`HasDerivAt` at `t = 0`) of `endLoadPotential`. -/
theorem hasDerivAt_endLoadPotential (Xab Zab Mab Xba Zba Mba L : ℝ) (xs zs φ δxs δzs δφ : ℝ → ℝ) :
    HasDerivAt (fun t : ℝ ↦ endLoadPotential Xab Zab Mab Xba Zba Mba L
        (xs + t • δxs) (zs + t • δzs) (φ + t • δφ))
      (-(Xab * δxs 0 + Zab * δzs 0 + Mab * δφ 0) - (Xba * δxs L + Zba * δzs L + Mba * δφ L)) 0 :=
  (hasDerivAt_affine (endLoadPotential Xab Zab Mab Xba Zba Mba L xs zs φ)
    (-(Xab * δxs 0 + Zab * δzs 0 + Mab * δφ 0) - (Xba * δxs L + Zba * δzs L + Mba * δφ L))
    0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp only [endLoadPotential_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
/-! ### Variational stationarity, differential equilibrium, and static boundary conditions -/
private lemma eq_zero_on_Icc_of_integral_mul_smooth_zero {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (I0 L)) (hvan : ∀ η : ℝ → ℝ, ContDiffOn ℝ 2 η (I0 L) → η 0 = 0 →
      η L = 0 → ∫ ξ in (0 : ℝ)..L, g ξ * η ξ = 0) : ∀ ξ ∈ I0 L, g ξ = 0 := by
  refine EqOn.of_subset_closure (fun c hc ↦ ?_) hg continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hL.ne])
  by_contra hne; let h (x : ℝ) := g c * g x; have hhc : 0 < h c := mul_self_pos.mpr hne
  have hh : ContinuousOn h (I0 L) := continuousOn_const.mul hg
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp
    ((hh.continuousAt (Icc_mem_nhds hc.1 hc.2)).eventually (Ioi_mem_nhds hhc))
  set r : ℝ := min (min δ c) (L - c) / 3 with hr_def; have hm1 := min_le_left (min δ c) (L - c)
  have hr : 0 < r := div_pos (lt_min (lt_min hδ hc.1) (sub_pos.mpr hc.2)) (by norm_num)
  let B : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩; let f (x : ℝ) := h x * B x
  have hf : ContinuousOn f (I0 L) := hh.mul B.continuous.continuousOn
  have hB0 : B 0 = 0 := B.zero_of_le_dist
    (by simp [B, Real.dist_eq, abs_of_pos hc.1]; linarith [hm1.trans (min_le_right δ c)])
  have hBL : B L = 0 := B.zero_of_le_dist (by
    dsimp [B]; rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.2)]
    linarith [min_le_right (min δ c) (L - c)])
  refine (integral_pos hL hf (fun x _ ↦ ?_) ⟨c, Ioo_subset_Icc_self hc, ?_⟩).ne' ?_
  · by_cases hx : dist x c < 2 * r
    · exact mul_nonneg (hb (hx.trans (by linarith [hm1.trans (min_le_left δ c)]))).le
        (B.nonneg' x)
    · dsimp only [f]; rw [B.zero_of_le_dist (not_lt.mp hx), mul_zero]
  · dsimp only [f]; rwa [B.one_of_mem_closedBall (Metric.mem_closedBall_self hr.le), mul_one]
  · rw [show f = fun x ↦ g c * (g x * B x) from funext fun _ ↦ by dsimp [f, h]; ring,
      intervalIntegral.integral_const_mul, hvan B (B.contDiff (n := 2)).contDiffOn hB0 hBL,
      mul_zero]
/-- Differential equilibrium equations of a planar Reissner beam along `[0, L]`. -/
def ReissnerDiffEquilibrium (L : ℝ) (px pz m xs zs φ N Q M : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ Icc 0 L, -derivWithin (fun s ↦ N s * cos (φ s) + Q s * sin (φ s)) (Icc 0 L) ξ = px ξ ∧
    derivWithin (fun s ↦ N s * sin (φ s) - Q s * cos (φ s)) (Icc 0 L) ξ = pz ξ ∧
    -(derivWithin xs (Icc 0 L) ξ * sin (φ ξ) + derivWithin zs (Icc 0 L) ξ * cos (φ ξ)) * N ξ +
      (derivWithin xs (Icc 0 L) ξ * cos (φ ξ) - derivWithin zs (Icc 0 L) ξ * sin (φ ξ)) * Q ξ -
      derivWithin M (Icc 0 L) ξ = m ξ
theorem ReissnerDiffEquilibrium_def (L px pz m xs zs φ N Q M) :
    ReissnerDiffEquilibrium L px pz m xs zs φ N Q M = ∀ ξ ∈ Icc 0 L,
      -derivWithin (fun s ↦ N s * cos (φ s) + Q s * sin (φ s)) (Icc 0 L) ξ = px ξ ∧
      derivWithin (fun s ↦ N s * sin (φ s) - Q s * cos (φ s)) (Icc 0 L) ξ = pz ξ ∧
      -(derivWithin xs (Icc 0 L) ξ * sin (φ ξ) + derivWithin zs (Icc 0 L) ξ * cos (φ ξ)) * N ξ +
        (derivWithin xs (Icc 0 L) ξ * cos (φ ξ) - derivWithin zs (Icc 0 L) ξ * sin (φ ξ)) * Q ξ -
        derivWithin M (Icc 0 L) ξ = m ξ := by rfl
/-- Geometric form `-N λ_s sin χ + Q λ_s cos χ - M' = m` of moment balance (`0 < x_s'`). -/
theorem reissnerMomentBalance_iff_geometric {L ξ : ℝ} {m xs zs φ N Q M : ℝ → ℝ}
    (hvx : 0 < derivWithin xs (Icc 0 L) ξ) :
    (-(derivWithin xs (Icc 0 L) ξ * sin (φ ξ) + derivWithin zs (Icc 0 L) ξ * cos (φ ξ)) * N ξ +
        (derivWithin xs (Icc 0 L) ξ * cos (φ ξ) - derivWithin zs (Icc 0 L) ξ * sin (φ ξ)) * Q ξ -
        derivWithin M (Icc 0 L) ξ = m ξ) ↔
      (-N ξ * centerlineStretchOn L xs zs ξ * sin (shearAngleOn L xs zs φ ξ) +
        Q ξ * centerlineStretchOn L xs zs ξ * cos (shearAngleOn L xs zs φ ξ) -
        derivWithin M (Icc 0 L) ξ = m ξ) := by
  have h1 := reissnerShearStrain_eq_centerlineStretch_mul_sin_shearAngle hvx (∂[L](zs) ξ) (φ ξ)
  have h2 := reissnerAxialStrain_eq_centerlineStretch_mul_cos_shearAngle hvx (∂[L](zs) ξ) (φ ξ)
  rw [reissnerShearStrain_def] at h1; rw [reissnerAxialStrain_def] at h2
  rw [centerlineStretchOn_def, shearAngleOn_def]
  constructor <;> intro h <;> linarith [congrArg (· * N ξ) h1, congrArg (· * Q ξ) h2]
/-- Static (natural) boundary conditions at the left beam end `ξ = 0`. -/
def ReissnerLeftEndBC (Xab Zab Mab : ℝ) (φ N Q M : ℝ → ℝ) : Prop :=
  -N 0 * cos (φ 0) - Q 0 * sin (φ 0) = Xab ∧ N 0 * sin (φ 0) - Q 0 * cos (φ 0) = Zab ∧ -M 0 = Mab
theorem ReissnerLeftEndBC_def (Xab Zab Mab φ N Q M) : ReissnerLeftEndBC Xab Zab Mab φ N Q M =
    (-N 0 * cos (φ 0) - Q 0 * sin (φ 0) = Xab ∧ N 0 * sin (φ 0) - Q 0 * cos (φ 0) = Zab ∧
      -M 0 = Mab) := by rfl
/-- Static (natural) boundary conditions at the right beam end `ξ = L`. -/
def ReissnerRightEndBC (Xba Zba Mba L : ℝ) (φ N Q M : ℝ → ℝ) : Prop :=
  N L * cos (φ L) + Q L * sin (φ L) = Xba ∧ -N L * sin (φ L) + Q L * cos (φ L) = Zba ∧ M L = Mba
theorem ReissnerRightEndBC_def (Xba Zba Mba L φ N Q M) :
    ReissnerRightEndBC Xba Zba Mba L φ N Q M = (N L * cos (φ L) + Q L * sin (φ L) = Xba ∧
      -N L * sin (φ L) + Q L * cos (φ L) = Zba ∧ M L = Mba) := by rfl
private def resX (L : ℝ) (px φ N Q : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -∂[L](fun s ↦ N s * cos (φ s) + Q s * sin (φ s)) ξ - px ξ
private def resZ (L : ℝ) (pz φ N Q : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∂[L](fun s ↦ N s * sin (φ s) - Q s * cos (φ s)) ξ - pz ξ
private def resPhi (L : ℝ) (m xs zs φ N Q M : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -reissnerShearStrainOn L xs zs φ ξ * N ξ + (1 + reissnerAxialStrainOn L xs zs φ ξ) * Q ξ -
    ∂[L](M) ξ - m ξ
private def resWork (L : ℝ) (px pz m xs zs φ N Q M d1 d2 d3 : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  resX L px φ N Q ξ * d1 ξ + resZ L pz φ N Q ξ * d2 ξ + resPhi L m xs zs φ N Q M ξ * d3 ξ
section StationarityAndODE
variable {L : ℝ} {px pz m xs zs φ δxs δzs δφ N Q M : ℝ → ℝ}
private lemma reissnerDiffEquilibrium_iff_res :
    ReissnerDiffEquilibrium L px pz m xs zs φ N Q M ↔ ∀ ξ ∈ I0 L,
      resX L px φ N Q ξ = 0 ∧ resZ L pz φ N Q ξ = 0 ∧ resPhi L m xs zs φ N Q M ξ = 0 :=
  forall₂_congr fun _ _ ↦ by
    dsimp only [resX, resZ, resPhi]; rw [sub_eq_zero, sub_eq_zero, reissnerShearStrainOn_def,
      reissnerShearStrain_def, reissnerAxialStrainOn_def, reissnerAxialStrain_def]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by constructor <;> intro <;> linarith
private lemma hasDerivAt_reissnerTotalPotential_ibp (S : SectionStiffness) (hL : 0 < L)
    (hpx : ContinuousOn px (I0 L)) (hpz : ContinuousOn pz (I0 L)) (hm : ContinuousOn m (I0 L))
    (hx : ContDiffOn ℝ 2 xs (I0 L)) (hz : ContDiffOn ℝ 2 zs (I0 L)) (hφ : ContDiffOn ℝ 2 φ (I0 L))
    (hdx : ContDiffOn ℝ 1 δxs (I0 L)) (hdz : ContDiffOn ℝ 1 δzs (I0 L))
    (hdφ : ContDiffOn ℝ 1 δφ (I0 L)) :
    let N := reissnerNormalForceOn S L xs zs φ; let Q := reissnerShearForceOn S L xs zs φ
    let M := bendingMomentOn S L φ; HasDerivAt
      (fun t : ℝ ↦ reissnerTotalPotential S L px pz m (xs + t • δxs) (zs + t • δzs) (φ + t • δφ))
      (reissnerBoundaryVirtualWork φ N Q M δxs δzs δφ L -
        reissnerBoundaryVirtualWork φ N Q M δxs δzs δφ 0 +
        ∫ ξ in (0 : ℝ)..L, resWork L px pz m xs zs φ N Q M δxs δzs δφ ξ) 0 := by
  intro N Q M; have hud := uniqueDiffOn_Icc hL
  obtain ⟨_, _, _, hFx1, hFz1, hcMom⟩ := reissnerForceReg S hL hx hz hφ
  refine ((hasDerivAt_reissnerInternalEnergy_ibp S hL hx hz hφ hdx hdz hdφ).fun_add
    (hasDerivAt_externalLoadPotential hL.le hpx hpz hm hx.continuousOn hz.continuousOn
      hφ.continuousOn hdx.continuousOn hdz.continuousOn hdφ.continuousOn)).congr_deriv ?_
  have hiA := ii_of_contOn hL.le ((((hFx1.continuousOn_derivWithin hud le_rfl).neg.mul
    hdx.continuousOn).add ((hFz1.continuousOn_derivWithin hud le_rfl).mul hdz.continuousOn)).add
    (hcMom.mul hdφ.continuousOn))
  have hiB := ii_of_contOn hL.le
    (((hpx.mul hdx.continuousOn).add (hpz.mul hdz.continuousOn)).add (hm.mul hdφ.continuousOn))
  have hsub := (integral_sub hiA hiB).symm
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply] at hsub
  rw [add_assoc, ← sub_eq_add_neg, hsub]
  exact congrArg _ (integral_congr fun _ _ ↦ by dsimp [resWork, resX, resZ, resPhi]; ring)
private lemma integral_res_eq_zero (hL : 0 < L)
    (heq : ReissnerDiffEquilibrium L px pz m xs zs φ N Q M) (d1 d2 d3 : ℝ → ℝ) :
    (∫ ξ in (0 : ℝ)..L, resWork L px pz m xs zs φ N Q M d1 d2 d3 ξ) = 0 :=
  (integral_congr fun ξ hξ ↦ by
    obtain ⟨a, b, c⟩ := reissnerDiffEquilibrium_iff_res.mp heq ξ (uIcc_of_le hL.le ▸ hξ)
    simp [resWork, a, b, c]).trans integral_zero
/-- Fixed-end stationarity of `reissnerTotalPotential` iff `ReissnerDiffEquilibrium`. -/
theorem reissnerTotalPotential_stationary_fixed_ends_iff (S : SectionStiffness) (hL : 0 < L)
    (hpx : ContinuousOn px (Icc 0 L)) (hpz : ContinuousOn pz (Icc 0 L))
    (hm : ContinuousOn m (Icc 0 L)) (hx : ContDiffOn ℝ 2 xs (Icc 0 L))
    (hz : ContDiffOn ℝ 2 zs (Icc 0 L)) (hφ : ContDiffOn ℝ 2 φ (Icc 0 L)) :
    (∀ δxs δzs δφ : ℝ → ℝ, ContDiffOn ℝ 2 δxs (Icc 0 L) → ContDiffOn ℝ 2 δzs (Icc 0 L) →
        ContDiffOn ℝ 2 δφ (Icc 0 L) → δxs 0 = 0 → δxs L = 0 → δzs 0 = 0 → δzs L = 0 →
        δφ 0 = 0 → δφ L = 0 → HasDerivAt (fun t : ℝ ↦
          reissnerTotalPotential S L px pz m (xs + t • δxs) (zs + t • δzs) (φ + t • δφ)) 0 0) ↔
      ReissnerDiffEquilibrium L px pz m xs zs φ (reissnerNormalForceOn S L xs zs φ)
        (reissnerShearForceOn S L xs zs φ) (bendingMomentOn S L φ) := by
  have hud := uniqueDiffOn_Icc hL; set M := bendingMomentOn S L φ
  set N := reissnerNormalForceOn S L xs zs φ; set Q := reissnerShearForceOn S L xs zs φ
  have z2 : ContDiffOn ℝ 2 (fun _ ↦ (0 : ℝ)) (I0 L) := contDiffOn_const
  obtain ⟨_, _, _, hFx1, hFz1, hcMom⟩ := reissnerForceReg S hL hx hz hφ
  have hcrx : ContinuousOn (resX L px φ N Q) (I0 L) :=
    (hFx1.continuousOn_derivWithin hud le_rfl).neg.sub hpx
  have hcrz : ContinuousOn (resZ L pz φ N Q) (I0 L) :=
    (hFz1.continuousOn_derivWithin hud le_rfl).sub hpz
  have hcrp : ContinuousOn (resPhi L m xs zs φ N Q M) (I0 L) := hcMom.sub hm
  refine ⟨fun hstat ↦ ?_, fun heq d1 d2 d3 h1 h2 h3 x0 xL z0 zL p0 pL ↦ ?_⟩
  · have hi0 {d1 d2 d3} (h1 : ContDiffOn ℝ 2 d1 (I0 L)) (h2 : ContDiffOn ℝ 2 d2 (I0 L))
        (h3 : ContDiffOn ℝ 2 d3 (I0 L)) (x0 : d1 0 = 0) (xL : d1 L = 0) (z0 : d2 0 = 0)
        (zL : d2 L = 0) (p0 : d3 0 = 0) (pL : d3 L = 0) :
        (∫ ξ in (0 : ℝ)..L, resWork L px pz m xs zs φ N Q M d1 d2 d3 ξ) = 0 := by
      simpa [reissnerBoundaryVirtualWork_def, x0, xL, z0, zL, p0, pL] using
        (hasDerivAt_reissnerTotalPotential_ibp S hL hpx hpz hm hx hz hφ (c2_to_c1 h1)
          (c2_to_c1 h2) (c2_to_c1 h3)).unique (hstat d1 d2 d3 h1 h2 h3 x0 xL z0 zL p0 pL)
    let f0 {g} := eq_zero_on_Icc_of_integral_mul_smooth_zero (g := g) hL
    have hx0 := f0 hcrx fun η hη a b ↦ by simpa [resWork] using hi0 hη z2 z2 a b rfl rfl rfl rfl
    have hz0 := f0 hcrz fun η hη a b ↦ by simpa [resWork] using hi0 z2 hη z2 rfl rfl a b rfl rfl
    have hp0 := f0 hcrp fun η hη a b ↦ by simpa [resWork] using hi0 z2 z2 hη rfl rfl rfl rfl a b
    exact reissnerDiffEquilibrium_iff_res.mpr fun ξ hξ ↦ ⟨hx0 ξ hξ, hz0 ξ hξ, hp0 ξ hξ⟩
  · refine (hasDerivAt_reissnerTotalPotential_ibp S hL hpx hpz hm hx hz hφ (c2_to_c1 h1)
      (c2_to_c1 h2) (c2_to_c1 h3)).congr_deriv ?_
    rw [integral_res_eq_zero hL heq]; simp_all [reissnerBoundaryVirtualWork_def]
/-- Free-end stationarity of `reissnerAugmentedPotential` iff differential equilibrium and static
boundary conditions at both beam ends. -/
theorem reissnerAugmentedPotential_stationary_free_ends_iff (S : SectionStiffness)
    (Xab Zab Mab Xba Zba Mba : ℝ) (hL : 0 < L) (hpx : ContinuousOn px (Icc 0 L))
    (hpz : ContinuousOn pz (Icc 0 L)) (hm : ContinuousOn m (Icc 0 L))
    (hx : ContDiffOn ℝ 2 xs (Icc 0 L)) (hz : ContDiffOn ℝ 2 zs (Icc 0 L))
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 L)) :
    let N := reissnerNormalForceOn S L xs zs φ; let Q := reissnerShearForceOn S L xs zs φ
    let M := bendingMomentOn S L φ; (∀ δxs δzs δφ : ℝ → ℝ, ContDiffOn ℝ 2 δxs (Icc 0 L) →
        ContDiffOn ℝ 2 δzs (Icc 0 L) → ContDiffOn ℝ 2 δφ (Icc 0 L) → HasDerivAt (fun t : ℝ ↦
          reissnerAugmentedPotential S Xab Zab Mab Xba Zba Mba L px pz m
            (xs + t • δxs) (zs + t • δzs) (φ + t • δφ)) 0 0) ↔
      (ReissnerDiffEquilibrium L px pz m xs zs φ N Q M ∧ ReissnerLeftEndBC Xab Zab Mab φ N Q M ∧
        ReissnerRightEndBC Xba Zba Mba L φ N Q M) := by
  intro N Q M; have z2 : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) (I0 L) := contDiffOn_const
  have cancelL {a b : ℝ} (h : (a - b) * L = 0) : a = b :=
    eq_of_sub_eq_zero ((mul_eq_zero.mp h).resolve_right hL.ne')
  have hd_aug {d1 d2 d3} (h1 : ContDiffOn ℝ 2 d1 (I0 L)) (h2 : ContDiffOn ℝ 2 d2 (I0 L))
      (h3 : ContDiffOn ℝ 2 d3 (I0 L)) :=
    (hasDerivAt_reissnerTotalPotential_ibp S hL hpx hpz hm hx hz hφ (c2_to_c1 h1) (c2_to_c1 h2)
      (c2_to_c1 h3)).fun_add
      (hasDerivAt_endLoadPotential Xab Zab Mab Xba Zba Mba L xs zs φ d1 d2 d3)
  refine ⟨fun hstat ↦ ?_, fun ⟨heq, ⟨hl1, hl2, hl3⟩, ⟨hr1, hr2, hr3⟩⟩ d1 d2 d3 h1 h2 h3 ↦ ?_⟩
  · have heq := (reissnerTotalPotential_stationary_fixed_ends_iff S hL hpx hpz hm hx hz hφ).mp
      fun d1 d2 d3 h1 h2 h3 x0 xL z0 zL p0 pL ↦ ((hstat d1 d2 d3 h1 h2 h3).sub_const
        (endLoadPotential Xab Zab Mab Xba Zba Mba L xs zs φ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by
          simp [reissnerAugmentedPotential_def, endLoadPotential_def, x0, xL, z0, zL, p0, pL])
    have hη0 : ContDiffOn ℝ 2 (fun s ↦ L - s) (I0 L) := contDiffOn_const.sub contDiffOn_id
    let id2 : ContDiffOn ℝ 2 id (I0 L) := contDiffOn_id
    have hb {d1 d2 d3} h1 h2 h3 := ((hd_aug h1 h2 h3).congr_deriv <| by
      rw [integral_res_eq_zero hL heq, add_zero]).unique (hstat d1 d2 d3 h1 h2 h3)
    have hLx := hb hη0 z2 z2; have hLz := hb z2 hη0 z2; have hLp := hb z2 z2 hη0
    have hRx := hb id2 z2 z2; have hRz := hb z2 id2 z2; have hRp := hb z2 z2 id2
    simp only [reissnerBoundaryVirtualWork_def, id_eq, sub_self, sub_zero, mul_zero, add_zero,
      zero_add] at hLx hLz hLp hRx hRz hRp
    exact ⟨heq, ⟨cancelL (by linarith), cancelL (by linarith), cancelL (by linarith)⟩,
      ⟨cancelL (by linarith), cancelL (by linarith), cancelL (by linarith)⟩⟩
  · refine (hd_aug h1 h2 h3).congr_deriv ?_; rw [integral_res_eq_zero hL heq, add_zero,
      reissnerBoundaryVirtualWork_def, reissnerBoundaryVirtualWork_def]
    linarith [congrArg (· * d1 0) hl1, congrArg (· * d2 0) hl2, congrArg (· * d3 0) hl3,
      congrArg (· * d1 L) hr1, congrArg (· * d2 L) hr2, congrArg (· * d3 L) hr3]
/-! ### Analytical integration to first-order Reissner ODEs and Kirchhoff reduction -/
private lemma derivWithin_and_zero_iff_eqOn (hL : 0 < L) {f G g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (I0 L)) (hG : ∀ ξ ∈ I0 L, HasDerivWithinAt G (g ξ) (I0 L) ξ) :
    ((∀ ξ ∈ I0 L, ∂[L](f) ξ = g ξ) ∧ f 0 = G 0) ↔ EqOn f G (I0 L) := by
  have hud := uniqueDiffOn_Icc hL; have hdf := hf.differentiableOn (by simp)
  refine ⟨fun ⟨hd, h0⟩ ξ hξ ↦ (convex_Icc 0 L).eqOn_of_fderivWithin_eq hdf
    (fun s hs ↦ (hG s hs).differentiableWithinAt) hud (fun s hs ↦ by
      rw [(hdf s hs).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (hud s hs),
        (hG s hs).hasFDerivWithinAt.fderivWithin (hud s hs), hd s hs]) ⟨le_rfl, hL.le⟩ h0 hξ,
    fun heq ↦ ⟨fun ξ hξ ↦ ((hG ξ hξ).congr heq (heq hξ)).derivWithin (hud ξ hξ),
      heq ⟨le_rfl, hL.le⟩⟩⟩
/-- Integrated internal force equilibrium equations of the Reissner beam along `[0, L]`. -/
def ReissnerIntEquilibrium (Xab Zab Mab L : ℝ) (px pz m xs zs φ N Q M : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ Icc 0 L, N ξ = reissnerIntNormal Xab Zab (loadResultant px ξ) (loadResultant pz ξ) (φ ξ) ∧
    Q ξ = reissnerIntShear Xab Zab (loadResultant px ξ) (loadResultant pz ξ) (φ ξ) ∧
    M ξ = intBendingMoment Xab Zab Mab (xs 0) (zs 0) (xs ξ) (zs ξ)
      (distMomentResultant L px pz m xs zs ξ)
theorem ReissnerIntEquilibrium_def (Xab Zab Mab L px pz m xs zs φ N Q M) :
    ReissnerIntEquilibrium Xab Zab Mab L px pz m xs zs φ N Q M = ∀ ξ ∈ Icc 0 L,
      N ξ = reissnerIntNormal Xab Zab (loadResultant px ξ) (loadResultant pz ξ) (φ ξ) ∧
      Q ξ = reissnerIntShear Xab Zab (loadResultant px ξ) (loadResultant pz ξ) (φ ξ) ∧
      M ξ = intBendingMoment Xab Zab Mab (xs 0) (zs 0) (xs ξ) (zs ξ)
        (distMomentResultant L px pz m xs zs ξ) := by rfl
/-- Differential + left-end static equilibrium iff integrated internal forces on `[0, L]`. -/
theorem reissnerDiffEquilibrium_and_leftEndBC_iff_intEquilibrium (Xab Zab Mab : ℝ) (hL : 0 < L)
    (hpx : ContinuousOn px (Icc 0 L)) (hpz : ContinuousOn pz (Icc 0 L))
    (hm : ContinuousOn m (Icc 0 L)) (hx : ContDiffOn ℝ 1 xs (Icc 0 L))
    (hz : ContDiffOn ℝ 1 zs (Icc 0 L)) (hφ : ContDiffOn ℝ 1 φ (Icc 0 L))
    (hN : ContDiffOn ℝ 1 N (Icc 0 L)) (hQ : ContDiffOn ℝ 1 Q (Icc 0 L))
    (hM : ContDiffOn ℝ 1 M (Icc 0 L)) :
    (ReissnerDiffEquilibrium L px pz m xs zs φ N Q M ∧ ReissnerLeftEndBC Xab Zab Mab φ N Q M) ↔
      ReissnerIntEquilibrium Xab Zab Mab L px pz m xs zs φ N Q M := by
  let Fx (s) := N s * cos (φ s) + Q s * sin (φ s); let Fz (s) := N s * sin (φ s) - Q s * cos (φ s)
  let Rx (s) := -(Xab + loadResultant px s); let Rz (s) := Zab + loadResultant pz s
  let RM (s) := intBendingMoment Xab Zab Mab (xs 0) (zs 0) (xs s) (zs s)
    (distMomentResultant L px pz m xs zs s)
  have hc := contDiff_cos.comp_contDiffOn hφ; have hs := contDiff_sin.comp_contDiffOn hφ
  have halg (ξ) : -(∂[L](xs) ξ * sin (φ ξ) + ∂[L](zs) ξ * cos (φ ξ)) * N ξ +
      (∂[L](xs) ξ * cos (φ ξ) - ∂[L](zs) ξ * sin (φ ξ)) * Q ξ =
      -∂[L](zs) ξ * Fx ξ - ∂[L](xs) ξ * Fz ξ := by dsimp [Fx, Fz]; ring
  have hFxI := derivWithin_and_zero_iff_eqOn hL (f := Fx) ((hN.mul hc).add (hQ.mul hs))
    fun _ hξ ↦ ((hasDerivWithinAt_loadResultant_Icc hL hpx hξ).const_add Xab).neg
  have hFzI := derivWithin_and_zero_iff_eqOn hL (f := Fz) ((hN.mul hs).sub (hQ.mul hc))
    fun _ hξ ↦ (hasDerivWithinAt_loadResultant_Icc hL hpz hξ).const_add Zab
  have hMI := derivWithin_and_zero_iff_eqOn hL (f := M) (G := RM)
    (g := fun ξ ↦ -m ξ - Rx ξ * ∂[L](zs) ξ - Rz ξ * ∂[L](xs) ξ) hM fun ξ hξ ↦
      ((((((hz.differentiableOn (by simp) ξ hξ).hasDerivWithinAt.sub_const (zs 0)).const_mul
        Xab).const_add (-Mab)).fun_sub (((hx.differentiableOn (by simp) ξ hξ
        ).hasDerivWithinAt.sub_const (xs 0)).const_mul Zab)).fun_add
        (hasDerivWithinAt_distMomentResultant_Icc hL hpx hpz hm hx hz hξ)).congr
        (fun _ _ ↦ intBendingMoment_def _ _ _ _ _ _ _ _) (intBendingMoment_def _ _ _ _ _ _ _ _)
        |>.congr_deriv (by dsimp [Rx, Rz]; ring)
  refine ⟨fun ⟨hdiff, ⟨hl1, hl2, hl3⟩⟩ ↦ ?_, fun hint ↦ ?_⟩
  · have hFx : EqOn Fx Rx (I0 L) := hFxI.mp ⟨fun ξ hξ ↦ by linarith [(hdiff ξ hξ).1],
      by dsimp [Fx, Rx]; rw [loadResultant_zero]; linarith⟩
    have hFz : EqOn Fz Rz (I0 L) := hFzI.mp ⟨fun ξ hξ ↦ (hdiff ξ hξ).2.1,
      by dsimp [Fz, Rz]; rw [loadResultant_zero]; linarith⟩
    have hMeq : EqOn M RM (I0 L) := hMI.mp ⟨fun ξ hξ ↦ by
      have hm_eq := (hdiff ξ hξ).2.2; rw [halg ξ, hFx hξ, hFz hξ] at hm_eq; linarith,
      by dsimp [RM]; rw [distMomentResultant_zero, intBendingMoment_left_end]; linarith⟩
    intro ξ hξ; have hsc := sin_sq_add_cos_sq (φ ξ); have h1 := hFx hξ; have h2 := hFz hξ
    dsimp only [Fx, Fz, Rx, Rz] at h1 h2; refine ⟨?_, ?_, hMeq hξ⟩
    · rw [← mul_one (N ξ), ← hsc, reissnerIntNormal_def, ← h1, ← h2]; ring
    · rw [← mul_one (Q ξ), ← hsc, reissnerIntShear_def, ← h1, ← h2]; ring
  · have hFx : EqOn Fx Rx (I0 L) := fun s hs ↦ by
      dsimp [Fx, Rx]; rw [(hint s hs).1, (hint s hs).2.1, reissnerIntNormal_cos_add_shear_sin]
    have hFz : EqOn Fz Rz (I0 L) := fun s hs ↦ by
      dsimp [Fz, Rz]; rw [(hint s hs).1, (hint s hs).2.1, reissnerIntNormal_sin_sub_shear_cos]
    obtain ⟨hdFx, hFx0⟩ := hFxI.mpr hFx; obtain ⟨hdFz, hFz0⟩ := hFzI.mpr hFz
    obtain ⟨hdM, hM0⟩ := hMI.mpr fun s hs ↦ (hint s hs).2.2
    simp only [Fx, Fz, RM, Pi.neg_apply, loadResultant_zero, distMomentResultant_zero,
      intBendingMoment_left_end] at hFx0 hFz0 hM0
    exact ⟨fun ξ hξ ↦ ⟨by linarith [hdFx ξ hξ], hdFz ξ hξ,
      by rw [halg ξ, hFx hξ, hFz hξ, hdM ξ hξ]; ring⟩, ⟨by linarith, by linarith, by linarith⟩⟩
end StationarityAndODE
/-- First-order system of ordinary differential equations for `(xs, zs, φ)` in the Reissner
model. -/
def ReissnerFirstOrderODE (S : SectionStiffness) (Xab Zab Mab L : ℝ)
    (px pz m xs zs φ : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ Icc 0 L, let Rx := Xab + loadResultant px ξ; let Rz := Zab + loadResultant pz ξ
    derivWithin xs (Icc 0 L) ξ = (1 + (-Rx * cos (φ ξ) + Rz * sin (φ ξ)) / S.axial) * cos (φ ξ) -
      (Rx * sin (φ ξ) + Rz * cos (φ ξ)) / S.shear * sin (φ ξ) ∧
    derivWithin zs (Icc 0 L) ξ = -(Rx * sin (φ ξ) + Rz * cos (φ ξ)) / S.shear * cos (φ ξ) -
      (1 + (-Rx * cos (φ ξ) + Rz * sin (φ ξ)) / S.axial) * sin (φ ξ) ∧
    derivWithin φ (Icc 0 L) ξ = (-Mab + Xab * (zs ξ - zs 0) - Zab * (xs ξ - xs 0) +
      distMomentResultant L px pz m xs zs ξ) / S.bending
theorem ReissnerFirstOrderODE_def (S Xab Zab Mab L px pz m xs zs φ) :
    ReissnerFirstOrderODE S Xab Zab Mab L px pz m xs zs φ = ∀ ξ ∈ Icc 0 L,
      let Rx := Xab + loadResultant px ξ; let Rz := Zab + loadResultant pz ξ
      derivWithin xs (Icc 0 L) ξ =
        (1 + (-Rx * cos (φ ξ) + Rz * sin (φ ξ)) / S.axial) * cos (φ ξ) -
          (Rx * sin (φ ξ) + Rz * cos (φ ξ)) / S.shear * sin (φ ξ) ∧
      derivWithin zs (Icc 0 L) ξ = -(Rx * sin (φ ξ) + Rz * cos (φ ξ)) / S.shear * cos (φ ξ) -
        (1 + (-Rx * cos (φ ξ) + Rz * sin (φ ξ)) / S.axial) * sin (φ ξ) ∧
      derivWithin φ (Icc 0 L) ξ = (-Mab + Xab * (zs ξ - zs 0) - Zab * (xs ξ - xs 0) +
        distMomentResultant L px pz m xs zs ξ) / S.bending := by rfl
/-- For `S.IsPositive`, integrated sectional equilibrium iff `ReissnerFirstOrderODE`. -/
theorem reissnerIntEquilibrium_iff_firstOrderODE {S : SectionStiffness} (hS : S.IsPositive)
    (Xab Zab Mab L : ℝ) (px pz m xs zs φ : ℝ → ℝ) :
    ReissnerIntEquilibrium Xab Zab Mab L px pz m xs zs φ (reissnerNormalForceOn S L xs zs φ)
      (reissnerShearForceOn S L xs zs φ) (bendingMomentOn S L φ) ↔
      ReissnerFirstOrderODE S Xab Zab Mab L px pz m xs zs φ := by
  refine forall₂_congr fun ξ _ ↦ ?_; dsimp only
  set Rx := Xab + loadResultant px ξ; set Rz := Zab + loadResultant pz ξ
  set N0 := reissnerIntNormal Xab Zab (loadResultant px ξ) (loadResultant pz ξ) (φ ξ)
  set Q0 := reissnerIntShear Xab Zab (loadResultant px ξ) (loadResultant pz ξ) (φ ξ)
  have hN0 : -Rx * cos (φ ξ) + Rz * sin (φ ξ) = N0 := by simp [Rx, Rz, N0, reissnerIntNormal_def]
  have hQ0 : Rx * sin (φ ξ) + Rz * cos (φ ξ) = -Q0 := by
    dsimp [Rx, Rz, Q0]; rw [reissnerIntShear_def]; ring
  rw [reissnerNormalForceOn_def, reissnerShearForceOn_def, bendingMomentOn_def,
    reissnerAxialStrainOn_def, reissnerShearStrainOn_def, curvatureOn_def,
    reissnerSecNormal_eq_iff_div (S.axial_ne_zero hS),
    reissnerSecShear_eq_iff_div (S.shear_ne_zero hS),
    secMoment_eq_iff_div (S.bending_ne_zero hS), hN0, hQ0, neg_neg, ← intBendingMoment_def,
    show (1 + N0 / S.axial) * cos (φ ξ) - -Q0 / S.shear * sin (φ ξ) =
      reissnerVelX (N0 / S.axial) (Q0 / S.shear) (φ ξ) by rw [reissnerVelX_def]; ring,
    show Q0 / S.shear * cos (φ ξ) - (1 + N0 / S.axial) * sin (φ ξ) =
      reissnerVelZ (N0 / S.axial) (Q0 / S.shear) (φ ξ) by rw [reissnerVelZ_def]]
  exact ⟨fun ⟨hε, hγ, hκ⟩ ↦ ⟨by rw [← hε, ← hγ, reissnerVelX_strains],
      by rw [← hε, ← hγ, reissnerVelZ_strains], hκ⟩,
    fun ⟨hvx, hvz, hκ⟩ ↦ ⟨by rw [hvx, hvz, reissnerAxialStrain_vel],
      by rw [hvx, hvz, reissnerShearStrain_vel], hκ⟩⟩
/-- Shear-rigid Kirchhoff local-displacement first-order ODE (`x_s = ξ + u_s`, `z_s = w_s`). -/
def KirchhoffLocalODE (EA EI Xab Zab Mab L : ℝ) (us ws φ : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ Icc 0 L,
    derivWithin us (Icc 0 L) ξ = (1 + (-Xab * cos (φ ξ) + Zab * sin (φ ξ)) / EA) * cos (φ ξ) - 1 ∧
    derivWithin ws (Icc 0 L) ξ = -(1 + (-Xab * cos (φ ξ) + Zab * sin (φ ξ)) / EA) * sin (φ ξ) ∧
    derivWithin φ (Icc 0 L) ξ = (-Mab + Xab * (ws ξ - ws 0) - Zab * (ξ + us ξ - us 0)) / EI
theorem KirchhoffLocalODE_def (EA EI Xab Zab Mab L us ws φ) :
    KirchhoffLocalODE EA EI Xab Zab Mab L us ws φ = ∀ ξ ∈ Icc 0 L,
      derivWithin us (Icc 0 L) ξ =
        (1 + (-Xab * cos (φ ξ) + Zab * sin (φ ξ)) / EA) * cos (φ ξ) - 1 ∧
      derivWithin ws (Icc 0 L) ξ = -(1 + (-Xab * cos (φ ξ) + Zab * sin (φ ξ)) / EA) * sin (φ ξ) ∧
      derivWithin φ (Icc 0 L) ξ =
        (-Mab + Xab * (ws ξ - ws 0) - Zab * (ξ + us ξ - us 0)) / EI := by rfl
/-- Kirchhoff local-displacement reduction under `kirchhoffCompliance EA EI` and zero loads. -/
theorem reissnerKirchhoffCompliance_iff (EA EI Xab Zab Mab : ℝ) {L : ℝ} (hL : 0 < L)
    {us ws φ : ℝ → ℝ} (hus : DifferentiableOn ℝ us (Icc 0 L)) :
    (let C := kirchhoffCompliance EA EI; let xs := fun s ↦ s + us s; let z0 : ℝ → ℝ := fun _ ↦ 0
      ∀ ξ ∈ Icc 0 L,
        let N0 := reissnerIntNormal Xab Zab (loadResultant z0 ξ) (loadResultant z0 ξ) (φ ξ)
        let Q0 := reissnerIntShear Xab Zab (loadResultant z0 ξ) (loadResultant z0 ξ) (φ ξ)
        derivWithin xs (Icc 0 L) ξ = reissnerVelX (C.axial * N0) (C.shear * Q0) (φ ξ) ∧
        derivWithin ws (Icc 0 L) ξ = reissnerVelZ (C.axial * N0) (C.shear * Q0) (φ ξ) ∧
        derivWithin φ (Icc 0 L) ξ = C.bending * intBendingMoment Xab Zab Mab (xs 0) (ws 0)
          (xs ξ) (ws ξ) (distMomentResultant L z0 z0 z0 xs ws ξ)) ↔
      KirchhoffLocalODE EA EI Xab Zab Mab L us ws φ := by
  have hud := uniqueDiffOn_Icc hL; refine forall₂_congr fun ξ hξ ↦ ?_
  have hdx : ∂[L](fun s ↦ s + us s) ξ = 1 + ∂[L](us) ξ :=
    ((hasDerivWithinAt_id ξ (I0 L)).fun_add (hus ξ hξ).hasDerivWithinAt).derivWithin (hud ξ hξ)
  dsimp only; rw [hdx, kirchhoffCompliance_axial, kirchhoffCompliance_shear,
    kirchhoffCompliance_bending, loadResultant_zero_fn, distMomentResultant_zero_loads,
    reissnerVelX_def, reissnerVelZ_def, reissnerIntNormal_def, reissnerIntShear_def,
    intBendingMoment_def]; simp only [add_zero, zero_add, zero_mul, zero_sub, one_div_mul_eq_div]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, h3⟩
/-- Shear-rigid limit (`GA_s → ∞`) of the zero-load Reissner local-displacement ODE velocities. -/
theorem tendsto_reissnerODE_shearRigid_kirchhoff (EA Xab Zab φ0 : ℝ) :
    let N0 := -Xab * cos φ0 + Zab * sin φ0; let Q0 := Xab * sin φ0 + Zab * cos φ0
    Tendsto (fun GAs : ℝ ↦ ((1 + N0 / EA) * cos φ0 - Q0 / GAs * sin φ0 - 1,
        -Q0 / GAs * cos φ0 - (1 + N0 / EA) * sin φ0)) atTop
      (𝓝 ((1 + N0 / EA) * cos φ0 - 1, -(1 + N0 / EA) * sin φ0)) := by
  intro N0 Q0; let tc (x : ℝ) : Tendsto (fun _ : ℝ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
  have h0 (c : ℝ) : Tendsto (fun GAs : ℝ ↦ c / GAs) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tc c).mul tendsto_inv_atTop_zero
  have hp := (((tc ((1 + N0 / EA) * cos φ0)).sub ((h0 Q0).mul (tc (sin φ0)))).sub (tc 1)
    ).prodMk_nhds (((h0 (-Q0)).mul (tc (cos φ0))).sub (tc ((1 + N0 / EA) * sin φ0)))
  rwa [show ((1 + N0 / EA) * cos φ0 - 0 * sin φ0 - 1, 0 * cos φ0 - (1 + N0 / EA) * sin φ0) =
    ((1 + N0 / EA) * cos φ0 - 1, -(1 + N0 / EA) * sin φ0) from Prod.ext (by ring) (by ring)] at hp
/-! ### Non-degenerate intended-domain witness: pure large-rotation circular bending -/
/-- Non-degenerate physical witness: pure large-rotation circular bending on a positive isotropic
rectangular section satisfies strictly positive energy, variational stationarity, differential and
integrated equilibrium, static boundary conditions, and `ReissnerFirstOrderODE`. -/
theorem circularBending_reissner_witness {E ν b h L Mab : ℝ}
    (hE : 0 < E) (hν : -1 < ν) (hb : 0 < b) (hh : 0 < h) (hL : 0 < L) (hMab : Mab ≠ 0) :
    let S := SectionStiffness.isotropicRectangular E ν b h; let κ0 := -Mab / S.bending
    let xs := fun ξ ↦ sin (κ0 * ξ) / κ0; let z0 : ℝ → ℝ := fun _ ↦ 0
    let zs := fun ξ ↦ (cos (κ0 * ξ) - 1) / κ0; let φ := fun ξ ↦ κ0 * ξ
    let N := reissnerNormalForceOn S L xs zs φ; let Q := reissnerShearForceOn S L xs zs φ
    let M := bendingMomentOn S L φ; S.IsPositive ∧ 0 < reissnerInternalEnergy S L xs zs φ ∧
      ReissnerFirstOrderODE S 0 0 Mab L z0 z0 z0 xs zs φ ∧
      ReissnerIntEquilibrium 0 0 Mab L z0 z0 z0 xs zs φ N Q M ∧
      ReissnerDiffEquilibrium L z0 z0 z0 xs zs φ N Q M ∧
      ReissnerLeftEndBC 0 0 Mab φ N Q M ∧ ReissnerRightEndBC 0 0 (-Mab) L φ N Q M ∧
      (∀ δxs δzs δφ : ℝ → ℝ, ContDiffOn ℝ 2 δxs (Icc 0 L) → ContDiffOn ℝ 2 δzs (Icc 0 L) →
        ContDiffOn ℝ 2 δφ (Icc 0 L) → HasDerivAt (fun t : ℝ ↦ reissnerAugmentedPotential S
          0 0 Mab 0 0 (-Mab) L z0 z0 z0 (xs + t • δxs) (zs + t • δzs) (φ + t • δφ)) 0 0) := by
  intro S κ0 xs z0 zs φ N Q M; have hud := uniqueDiffOn_Icc hL
  have hS := SectionStiffness.isPositive_isotropicRectangular hE hν hb hh
  have hEI := S.bending_pos hS; have hκ0 : κ0 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hMab) hEI.ne'
  have hp2 : ContDiffOn ℝ 2 φ (I0 L) := contDiffOn_const.mul contDiffOn_id
  have hx2 : ContDiffOn ℝ 2 xs (I0 L) := (contDiff_sin.comp_contDiffOn hp2).div_const κ0
  have hz2 : ContDiffOn ℝ 2 zs (I0 L) :=
    ((contDiff_cos.comp_contDiffOn hp2).sub contDiffOn_const).div_const κ0
  have hlin (ξ) := ((hasDerivAt_id' ξ).const_mul κ0).congr_deriv (mul_one κ0)
  have hdφ (ξ) (hξ) : ∂[L](φ) ξ = κ0 := (hlin ξ).hasDerivWithinAt.derivWithin (hud ξ hξ)
  have hdxs (ξ) (hξ : ξ ∈ I0 L) : ∂[L](xs) ξ = cos (φ ξ) := ((((hasDerivAt_sin (φ ξ)).comp ξ
    (hlin ξ)).div_const κ0).congr_deriv (by field_simp)).hasDerivWithinAt.derivWithin (hud ξ hξ)
  have hdzs (ξ) (hξ : ξ ∈ I0 L) : ∂[L](zs) ξ = -sin (φ ξ) := (((((hasDerivAt_cos (φ ξ)).comp ξ
    (hlin ξ)).sub_const 1).div_const κ0).congr_deriv (by field_simp)).hasDerivWithinAt.derivWithin
    (hud ξ hξ)
  have hε0 (ξ) (hξ : ξ ∈ I0 L) : reissnerAxialStrainOn L xs zs φ ξ = 0 := by
    rw [reissnerAxialStrainOn_def, reissnerAxialStrain_def, hdxs ξ hξ, hdzs ξ hξ]
    linarith [sin_sq_add_cos_sq (φ ξ)]
  have hγ0 (ξ) (hξ : ξ ∈ I0 L) : reissnerShearStrainOn L xs zs φ ξ = 0 := by
    rw [reissnerShearStrainOn_def, reissnerShearStrain_def, hdxs ξ hξ, hdzs ξ hξ]; ring
  have hNQM (ξ) (hξ : ξ ∈ I0 L) : N ξ = 0 ∧ Q ξ = 0 ∧ M ξ = -Mab := by
    dsimp only [N, Q, M]; rw [reissnerNormalForceOn_def, reissnerShearForceOn_def,
      bendingMomentOn_def, hε0 ξ hξ, hγ0 ξ hξ, curvatureOn_def, hdφ ξ hξ, reissnerSecNormal_def,
      reissnerSecShear_def, secMoment_def]
    exact ⟨mul_zero _, mul_zero _, by dsimp [κ0]; field_simp⟩
  have hint : ReissnerIntEquilibrium 0 0 Mab L z0 z0 z0 xs zs φ N Q M := fun ξ hξ ↦ by
    obtain ⟨a, b, c⟩ := hNQM ξ hξ
    simp [a, b, c, z0, loadResultant_zero_fn, reissnerIntNormal_def, reissnerIntShear_def,
      intBendingMoment_def]
  obtain ⟨hN1, hQ1, hM1, _, _, _⟩ := reissnerForceReg S hL hx2 hz2 hp2
  have hdbc := (reissnerDiffEquilibrium_and_leftEndBC_iff_intEquilibrium 0 0 Mab hL
    continuousOn_const continuousOn_const continuousOn_const (c2_to_c1 hx2) (c2_to_c1 hz2)
    (c2_to_c1 hp2) hN1 hQ1 hM1).mpr hint
  have hright : ReissnerRightEndBC 0 0 (-Mab) L φ N Q M := by
    obtain ⟨a, b, c⟩ := hNQM L ⟨hL.le, le_rfl⟩; simp [ReissnerRightEndBC_def, a, b, c]
  have henergy : 0 < reissnerInternalEnergy S L xs zs φ := by
    rw [reissnerInternalEnergy_def, integral_congr fun ξ hξ ↦ (by
      rw [uIcc_of_le hL.le] at hξ; rw [hε0 ξ hξ, hγ0 ξ hξ, curvatureOn_def, hdφ ξ hξ,
        reissnerEnergyDensity_def]; ring : _ = (1 / 2) * S.bending * κ0 ^ 2),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; positivity
  exact ⟨hS, henergy, (reissnerIntEquilibrium_iff_firstOrderODE hS 0 0 Mab L z0 z0 z0 xs zs φ).mp
    hint, hint, hdbc.1, hdbc.2, hright, (reissnerAugmentedPotential_stationary_free_ends_iff S
      0 0 Mab 0 0 (-Mab) hL continuousOn_const continuousOn_const continuousOn_const hx2 hz2
      hp2).mpr ⟨hdbc.1, hdbc.2, hright⟩⟩
end Papers.arxiv_2410_04915
