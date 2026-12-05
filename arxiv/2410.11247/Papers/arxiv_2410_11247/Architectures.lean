module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, Medha Sawhney, Arka Daw,
   Youzuo Lin, Anuj Karpatne, "A Unified Framework for Forward and Inverse Problems in
   Subsurface Imaging using Latent Space Translations", arXiv:2410.11247 (v1),
   https://arxiv.org/abs/2410.11247v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11247.GfiFramework
public import Papers.arxiv_2410_11247.WaveEquation
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# GFI Architectural Specializations, Residual Skip Connections, and Invertible X-Net

Formalization of the architectural specializations of the Generalized Forward-Inverse (GFI)
framework under standard Lean axioms: bottleneck identity-translation baselines, cross-dimensional
continuous linear latent translation, residual skip connections and manifold-regularized Latent
U-Net objectives, and bijective Invertible X-Net with cycle-consistency risks and bounds.

## Main declarations

* `Papers.arxiv_2410_11247.inversionNetPair`, `Papers.arxiv_2410_11247.velocityGANPair`,
  `Papers.arxiv_2410_11247.waveformNetPair`: bottleneck identity-translation specializations.
* `Papers.arxiv_2410_11247.not_exists_linearEquiv_of_finrank_ne`,
  `Papers.arxiv_2410_11247.not_exists_continuousLinearEquiv_of_finrank_ne`: dimensional
  obstructions for distinct-dimension latent and ambient spaces.
* `Papers.arxiv_2410_11247.AutoLinearBridge`: cross-dimensional continuous linear latent
  translation architecture with operator-norm Lipschitz stability and two-stage error bounds.
* `Papers.arxiv_2410_11247.skipResidualOp`, `Papers.arxiv_2410_11247.unetSkipStage`,
  `Papers.arxiv_2410_11247.LatentUNetBridge`,
  `Papers.arxiv_2410_11247.latentUNetManifoldForwardRisk`,
  `Papers.arxiv_2410_11247.latentUNetManifoldInverseRisk`: residual skip connections, Latent U-Net
  bridge, and manifold-regularized training objectives.
* `Papers.arxiv_2410_11247.InvertibleXNetBridge`,
  `Papers.arxiv_2410_11247.InvertibleXNetBridge.cycleWaveform`,
  `Papers.arxiv_2410_11247.InvertibleXNetBridge.cycleVelocity`,
  `Papers.arxiv_2410_11247.cycleConsistencyRisk`, `Papers.arxiv_2410_11247.xnetCycleJointRisk`:
  bijective IU-Net translation, cycle-consistency reductions, and distortion bounds.

## Source correspondence

* `arXiv:2410.11247v1`, Section 3.2, Table 1, and Appendix Section C: `inversionNetPair`,
  `velocityGANPair`, `waveformNetPair`, `not_exists_linearEquiv_of_finrank_ne`, and
  `AutoLinearBridge`.
* `arXiv:2410.11247v1`, Section 3.3, Sections 5.1.2–5.1.3, and Appendix Sections D.3, F.2, and
  F.3: `skipResidualOp`, `unetSkipStage`, `LatentUNetBridge`, `latentUNetManifoldForwardRisk`, and
  `latentUNetManifoldInverseRisk`.
* `arXiv:2410.11247v1`, Section 3.4, Eqs. (6)–(9), and Appendix Sections D.1 and D.3:
  `InvertibleXNetBridge`,
  `cycleWaveform`, `cycleVelocity`, `cycleConsistencyRisk`, `xnetCycleJointRisk`, and cycle
  consistency and distortion theorems.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2410_11247

open MeasureTheory

@[expose] public section

/-! ### Bottleneck Identity-Translation Specializations and Dimensional Obstruction -/

section BottleneckIdentityAndDimension

/-- Bottleneck identity-translation specialization for InversionNet in inverse mode. -/
def inversionNetPair {V P Z : Type*} (velAE : AutoencoderPair V Z) (waveAE : AutoencoderPair P Z)
    (fwdDummy : Z → Z := id) : LatentTranslationPair V P Z Z := ⟨velAE, waveAE, fwdDummy, id⟩

theorem inversionNetPair_inverseOp {V P Z : Type*} (velAE : AutoencoderPair V Z)
    (waveAE : AutoencoderPair P Z) (fwdDummy : Z → Z := id) (p : P) :
    (inversionNetPair velAE waveAE fwdDummy).inverseOp p = velAE.decode (waveAE.encode p) := by
  rw [LatentTranslationPair.inverseOp_apply]; rfl

theorem inversionNetPair_expectedInverseRisk {V P Z : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (velAE : AutoencoderPair V Z) (waveAE : AutoencoderPair P Z)
    (fwdDummy : Z → Z := id) (lossV : V → V → ℝ) (q : Measure (V × P)) :
    expectedInverseRisk (inversionNetPair velAE waveAE fwdDummy) lossV q =
      ∫ vp, lossV (velAE.decode (waveAE.encode vp.2)) vp.1 ∂q := by
  rw [expectedInverseRisk_def]; simp only [inversionNetPair_inverseOp]

/-- Bottleneck identity-translation specialization for VelocityGAN in inverse mode. -/
def velocityGANPair {V P Z : Type*} (velAE : AutoencoderPair V Z) (waveAE : AutoencoderPair P Z)
    (fwdDummy : Z → Z := id) : LatentTranslationPair V P Z Z :=
  inversionNetPair velAE waveAE fwdDummy

theorem velocityGANPair_inverseOp {V P Z : Type*} (velAE : AutoencoderPair V Z)
    (waveAE : AutoencoderPair P Z) (fwdDummy : Z → Z := id) (p : P) :
    (velocityGANPair velAE waveAE fwdDummy).inverseOp p = velAE.decode (waveAE.encode p) :=
  inversionNetPair_inverseOp velAE waveAE fwdDummy p

/-- Bottleneck identity-translation specialization for WaveformNet in forward mode. -/
def waveformNetPair {V P Z : Type*} (velAE : AutoencoderPair V Z) (waveAE : AutoencoderPair P Z)
    (invDummy : Z → Z := id) : LatentTranslationPair V P Z Z := ⟨velAE, waveAE, id, invDummy⟩

theorem waveformNetPair_forwardOp {V P Z : Type*} (velAE : AutoencoderPair V Z)
    (waveAE : AutoencoderPair P Z) (invDummy : Z → Z := id) (v : V) :
    (waveformNetPair velAE waveAE invDummy).forwardOp v = waveAE.decode (velAE.encode v) := by
  rw [LatentTranslationPair.forwardOp_apply]; rfl

theorem waveformNetPair_expectedForwardRisk {V P Z : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (velAE : AutoencoderPair V Z) (waveAE : AutoencoderPair P Z)
    (invDummy : Z → Z := id) (lossP : P → P → ℝ) (q : Measure (V × P)) :
    expectedForwardRisk (waveformNetPair velAE waveAE invDummy) lossP q =
      ∫ vp, lossP (waveAE.decode (velAE.encode vp.1)) vp.2 ∂q := by
  rw [expectedForwardRisk_def]; simp only [waveformNetPair_forwardOp]

/-- Real vector spaces of unequal dimension admit no linear isomorphism. -/
theorem not_exists_linearEquiv_of_finrank_ne (Vtilde Ptilde : Type*) [AddCommGroup Vtilde]
    [Module ℝ Vtilde] [AddCommGroup Ptilde] [Module ℝ Ptilde]
    (hdim : Module.finrank ℝ Vtilde ≠ Module.finrank ℝ Ptilde) :
    IsEmpty (Vtilde ≃ₗ[ℝ] Ptilde) := ⟨fun e ↦ hdim e.finrank_eq⟩

/-- Normed real vector spaces of unequal dimension admit no continuous linear isomorphism. -/
theorem not_exists_continuousLinearEquiv_of_finrank_ne (Vtilde Ptilde : Type*)
    [NormedAddCommGroup Vtilde] [NormedSpace ℝ Vtilde]
    [NormedAddCommGroup Ptilde] [NormedSpace ℝ Ptilde]
    (hdim : Module.finrank ℝ Vtilde ≠ Module.finrank ℝ Ptilde) :
    IsEmpty (Vtilde ≃L[ℝ] Ptilde) := ⟨fun e ↦ hdim e.toLinearEquiv.finrank_eq⟩

/-- OpenFWI velocity and waveform spaces admit no linear isomorphism. -/
theorem openFwi_velocity_waveform_not_linearEquiv :
    IsEmpty (openFwiVelocitySpace ≃ₗ[ℝ] openFwiWaveformSpace) :=
  not_exists_linearEquiv_of_finrank_ne _ _
    (by rw [finrank_openFwiVelocitySpace, finrank_openFwiWaveformSpace]; decide)

/-- OpenFWI spatial and bottleneck latent spaces admit no linear isomorphism. -/
theorem openFwi_latent_bottleneck_not_linearEquiv :
    IsEmpty (openFwiLatentSpace ≃ₗ[ℝ] bottleneckLatentSpace) :=
  not_exists_linearEquiv_of_finrank_ne _ _
    (by rw [finrank_openFwiLatentSpace, finrank_bottleneckLatentSpace]; decide)

end BottleneckIdentityAndDimension

/-! ### Auto-Linear Cross-Dimensional Continuous Linear Translation -/

section AutoLinearArchitecture

/-- Auto-Linear GFI architecture coupling velocity and waveform autoencoders across distinct
normed latent spaces via continuous linear translation operators. -/
@[ext]
structure AutoLinearBridge (V P Vtilde Ptilde : Type*) [NormedAddCommGroup Vtilde]
    [NormedSpace ℝ Vtilde] [NormedAddCommGroup Ptilde] [NormedSpace ℝ Ptilde] where
  /-- Velocity autoencoder mapping between `V` and velocity latent space `Vtilde`. -/
  velAE : AutoencoderPair V Vtilde
  /-- Seismic waveform autoencoder mapping between `P` and waveform latent space `Ptilde`. -/
  waveAE : AutoencoderPair P Ptilde
  /-- Continuous linear operator translating velocity latent codes to waveform latent codes. -/
  fwdLinear : Vtilde →L[ℝ] Ptilde
  /-- Continuous linear operator translating waveform latent codes to velocity latent codes. -/
  invLinear : Ptilde →L[ℝ] Vtilde

namespace AutoLinearBridge

variable {V P Vtilde Ptilde : Type*} [NormedAddCommGroup Vtilde] [NormedSpace ℝ Vtilde]
  [NormedAddCommGroup Ptilde] [NormedSpace ℝ Ptilde]

/-- View an `AutoLinearBridge` as a `LatentTranslationPair`. -/
def toLatentTranslationPair (B : AutoLinearBridge V P Vtilde Ptilde) :
    LatentTranslationPair V P Vtilde Ptilde := ⟨B.velAE, B.waveAE, B.fwdLinear, B.invLinear⟩

theorem toLatentTranslationPair_def (B : AutoLinearBridge V P Vtilde Ptilde) :
    B.toLatentTranslationPair = ⟨B.velAE, B.waveAE, B.fwdLinear, B.invLinear⟩ := rfl

theorem forwardOp_apply (B : AutoLinearBridge V P Vtilde Ptilde) (v : V) :
    B.toLatentTranslationPair.forwardOp v = B.waveAE.decode (B.fwdLinear (B.velAE.encode v)) := by
  rw [LatentTranslationPair.forwardOp_apply]; rfl

theorem inverseOp_apply (B : AutoLinearBridge V P Vtilde Ptilde) (p : P) :
    B.toLatentTranslationPair.inverseOp p = B.velAE.decode (B.invLinear (B.waveAE.encode p)) := by
  rw [LatentTranslationPair.inverseOp_apply]; rfl

/-- The forward continuous linear latent translator is Lipschitz with constant `‖B.fwdLinear‖₊`. -/
theorem lipschitzWith_fwdLinear (B : AutoLinearBridge V P Vtilde Ptilde) :
    LipschitzWith ‖B.fwdLinear‖₊ B.fwdLinear := B.fwdLinear.lipschitzWith

/-- The inverse continuous linear latent translator is Lipschitz with constant `‖B.invLinear‖₊`. -/
theorem lipschitzWith_invLinear (B : AutoLinearBridge V P Vtilde Ptilde) :
    LipschitzWith ‖B.invLinear‖₊ B.invLinear := B.invLinear.lipschitzWith

/-- Quantitative Lipschitz stability bound for the Auto-Linear forward operator in terms of
`‖B.fwdLinear‖`. -/
theorem dist_forwardOp_le [PseudoMetricSpace V] [PseudoMetricSpace P]
    (B : AutoLinearBridge V P Vtilde Ptilde) {Ke Kd : NNReal}
    (hEnc : LipschitzWith Ke B.velAE.encode) (hDec : LipschitzWith Kd B.waveAE.decode) (v₁ v₂ : V) :
    dist (B.toLatentTranslationPair.forwardOp v₁) (B.toLatentTranslationPair.forwardOp v₂) ≤
      (Kd : ℝ) * ‖B.fwdLinear‖ * (Ke : ℝ) * dist v₁ v₂ := by
  have hLip := (hDec.comp (B.lipschitzWith_fwdLinear.comp hEnc)).weaken
    (by simp [mul_assoc] : Kd * (‖B.fwdLinear‖₊ * Ke) ≤ Kd * ‖B.fwdLinear‖₊ * Ke)
  rw [B.forwardOp_apply, B.forwardOp_apply]
  simpa [NNReal.coe_mul, coe_nnNorm] using hLip.dist_le_mul v₁ v₂

/-- Quantitative Lipschitz stability bound for the Auto-Linear inverse operator in terms of
`‖B.invLinear‖`. -/
theorem dist_inverseOp_le [PseudoMetricSpace V] [PseudoMetricSpace P]
    (B : AutoLinearBridge V P Vtilde Ptilde) {Ke Kd : NNReal}
    (hEnc : LipschitzWith Ke B.waveAE.encode) (hDec : LipschitzWith Kd B.velAE.decode) (p₁ p₂ : P) :
    dist (B.toLatentTranslationPair.inverseOp p₁) (B.toLatentTranslationPair.inverseOp p₂) ≤
      (Kd : ℝ) * ‖B.invLinear‖ * (Ke : ℝ) * dist p₁ p₂ := by
  have hLip := (hDec.comp (B.lipschitzWith_invLinear.comp hEnc)).weaken
    (by simp [mul_assoc] : Kd * (‖B.invLinear‖₊ * Ke) ≤ Kd * ‖B.invLinear‖₊ * Ke)
  rw [B.inverseOp_apply, B.inverseOp_apply]
  simpa [NNReal.coe_mul, coe_nnNorm] using hLip.dist_le_mul p₁ p₂

/-- Two-stage Auto-Linear forward error bound decomposing prediction error into waveform
reconstruction error and latent linear translation error. -/
theorem dist_forwardOp_sub_target_le [PseudoMetricSpace P]
    (B : AutoLinearBridge V P Vtilde Ptilde) {Kd : NNReal} {εP : ℝ}
    (hDec : LipschitzWith Kd B.waveAE.decode) (hRecon : B.waveAE.HasMetricReconBound εP)
    (v : V) (p : P) :
    dist (B.toLatentTranslationPair.forwardOp v) p ≤
      (Kd : ℝ) * dist (B.fwdLinear (B.velAE.encode v)) (B.waveAE.encode p) + εP := by
  rw [B.forwardOp_apply]; refine (dist_triangle _ (B.waveAE.reconstruct p) p).trans ?_
  rw [B.waveAE.reconstruct_apply]
  exact add_le_add (hDec.dist_le_mul _ _)
    ((AutoencoderPair.hasMetricReconBound_iff _ _).mp hRecon p)

/-- Two-stage Auto-Linear inverse error bound decomposing prediction error into velocity
reconstruction error and latent linear translation error. -/
theorem dist_inverseOp_sub_target_le [PseudoMetricSpace V]
    (B : AutoLinearBridge V P Vtilde Ptilde) {Kd : NNReal} {εV : ℝ}
    (hDec : LipschitzWith Kd B.velAE.decode) (hRecon : B.velAE.HasMetricReconBound εV)
    (p : P) (v : V) :
    dist (B.toLatentTranslationPair.inverseOp p) v ≤
      (Kd : ℝ) * dist (B.invLinear (B.waveAE.encode p)) (B.velAE.encode v) + εV := by
  rw [B.inverseOp_apply]; refine (dist_triangle _ (B.velAE.reconstruct v) v).trans ?_
  rw [B.velAE.reconstruct_apply]
  exact add_le_add (hDec.dist_le_mul _ _)
    ((AutoencoderPair.hasMetricReconBound_iff _ _).mp hRecon v)

end AutoLinearBridge

end AutoLinearArchitecture

/-! ### Residual Skip Connections and Latent U-Net -/

section ResidualSkipAndLatentUNet

/-- Residual skip-connection operator `z ↦ z + residualBlock z` preserving identity features. -/
def skipResidualOp {Z : Type*} [Add Z] (residualBlock : Z → Z) (z : Z) : Z := z + residualBlock z

theorem skipResidualOp_def {Z : Type*} [Add Z] (residualBlock : Z → Z) (z : Z) :
    skipResidualOp residualBlock z = z + residualBlock z := rfl

@[simp, grind =] theorem skipResidualOp_apply {Z : Type*} [Add Z] (residualBlock : Z → Z) (z : Z) :
    skipResidualOp residualBlock z = z + residualBlock z := rfl

theorem skipResidualOp_zero {Z : Type*} [AddZeroClass Z] (z : Z) :
    skipResidualOp (0 : Z → Z) z = z := by simp

/-- A residual skip connection around a `K`-Lipschitz block on a normed additive commutative group
is `(1 + K)`-Lipschitz. -/
theorem lipschitzWith_skipResidualOp {Z : Type*} [NormedAddCommGroup Z] {F : Z → Z} {K : NNReal}
    (hF : LipschitzWith K F) : LipschitzWith (1 + K) (skipResidualOp F) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro z₁ z₂
  rw [skipResidualOp_apply, skipResidualOp_apply, dist_eq_norm, dist_eq_norm]
  have hsub : (z₁ + F z₁) - (z₂ + F z₂) = (z₁ - z₂) + (F z₁ - F z₂) := by abel
  have h1 : ‖(z₁ - z₂) + (F z₁ - F z₂)‖ ≤ ‖z₁ - z₂‖ + ‖F z₁ - F z₂‖ := norm_add_le _ _
  have h2 : ‖F z₁ - F z₂‖ ≤ (K : ℝ) * ‖z₁ - z₂‖ := by
    simpa only [dist_eq_norm] using hF.dist_le_mul z₁ z₂
  rw [hsub]; push_cast; linarith

theorem dist_skipResidualOp_le {Z : Type*} [NormedAddCommGroup Z] {F : Z → Z} {K : NNReal}
    (hF : LipschitzWith K F) (z₁ z₂ : Z) :
    dist (skipResidualOp F z₁) (skipResidualOp F z₂) ≤ (1 + (K : ℝ)) * dist z₁ z₂ := by
  simpa only [NNReal.coe_add, NNReal.coe_one] using
    (lipschitzWith_skipResidualOp hF).dist_le_mul z₁ z₂

/-- Single U-Net skip-connection stage `z ↦ z + up (bottleneck (down z))`. -/
def unetSkipStage {Z W : Type*} [Add Z] (down : Z → W) (bottleneck : W → W) (up : W → Z)
    (z : Z) : Z := skipResidualOp (up ∘ bottleneck ∘ down) z

theorem unetSkipStage_apply {Z W : Type*} [Add Z] (down : Z → W) (bottleneck : W → W)
    (up : W → Z) (z : Z) : unetSkipStage down bottleneck up z = z + up (bottleneck (down z)) := rfl

theorem lipschitzWith_unetSkipStage {Z W : Type*} [NormedAddCommGroup Z] [PseudoMetricSpace W]
    {down : Z → W} {bottleneck : W → W} {up : W → Z} {Kd Kb Ku : NNReal}
    (hDown : LipschitzWith Kd down) (hBot : LipschitzWith Kb bottleneck)
    (hUp : LipschitzWith Ku up) :
    LipschitzWith (1 + Ku * Kb * Kd) (unetSkipStage down bottleneck up) := by
  have hcomp : unetSkipStage down bottleneck up = skipResidualOp (up ∘ bottleneck ∘ down) := rfl
  rw [hcomp]
  exact lipschitzWith_skipResidualOp ((hUp.comp (hBot.comp hDown)).weaken (by simp [mul_assoc]))

/-- Latent U-Net GFI architecture coupling velocity and waveform autoencoders over a common
latent space `Z` with separate forward and inverse U-Net translation operators. -/
@[ext]
structure LatentUNetBridge (V P Z : Type*) where
  /-- Velocity autoencoder pair mapping between `V` and latent space `Z`. -/
  velAE : AutoencoderPair V Z
  /-- Seismic waveform autoencoder pair mapping between `P` and latent space `Z`. -/
  waveAE : AutoencoderPair P Z
  /-- Forward U-Net translator on latent space `Z`. -/
  fwdUNet : Z → Z
  /-- Inverse U-Net translator on latent space `Z`. -/
  invUNet : Z → Z

namespace LatentUNetBridge

/-- View a `LatentUNetBridge` as a `LatentTranslationPair`. -/
def toLatentTranslationPair {V P Z : Type*} (U : LatentUNetBridge V P Z) :
    LatentTranslationPair V P Z Z := ⟨U.velAE, U.waveAE, U.fwdUNet, U.invUNet⟩

theorem toLatentTranslationPair_def {V P Z : Type*} (U : LatentUNetBridge V P Z) :
    U.toLatentTranslationPair = ⟨U.velAE, U.waveAE, U.fwdUNet, U.invUNet⟩ := rfl

theorem forwardOp_apply {V P Z : Type*} (U : LatentUNetBridge V P Z) (v : V) :
    U.toLatentTranslationPair.forwardOp v = U.waveAE.decode (U.fwdUNet (U.velAE.encode v)) := by
  rw [LatentTranslationPair.forwardOp_apply]; rfl

theorem inverseOp_apply {V P Z : Type*} (U : LatentUNetBridge V P Z) (p : P) :
    U.toLatentTranslationPair.inverseOp p = U.velAE.decode (U.invUNet (U.waveAE.encode p)) := by
  rw [LatentTranslationPair.inverseOp_apply]; rfl

end LatentUNetBridge

/-- Manifold-regularized forward objective for Latent U-Net augmenting expected forward
translation risk with `lam`-weighted velocity and waveform reconstruction risks. -/
noncomputable def latentUNetManifoldForwardRisk {V P Z : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (U : LatentUNetBridge V P Z) (lossP : P → P → ℝ) (lossV : V → V → ℝ)
    (lam : ℝ) (q : Measure (V × P)) : ℝ :=
  expectedForwardRisk U.toLatentTranslationPair lossP q +
    lam * (expectedVelReconRisk U.toLatentTranslationPair lossV q +
      expectedWaveReconRisk U.toLatentTranslationPair lossP q)

theorem latentUNetManifoldForwardRisk_def {V P Z : Type*} [MeasurableSpace V] [MeasurableSpace P]
    (U : LatentUNetBridge V P Z) (lossP : P → P → ℝ) (lossV : V → V → ℝ) (lam : ℝ)
    (q : Measure (V × P)) :
    latentUNetManifoldForwardRisk U lossP lossV lam q =
      expectedForwardRisk U.toLatentTranslationPair lossP q +
        lam * (expectedVelReconRisk U.toLatentTranslationPair lossV q +
          expectedWaveReconRisk U.toLatentTranslationPair lossP q) := rfl

/-- Manifold-regularized inverse objective for Latent U-Net augmenting expected inverse
translation risk with `lam`-weighted velocity and waveform reconstruction risks. -/
noncomputable def latentUNetManifoldInverseRisk {V P Z : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (U : LatentUNetBridge V P Z) (lossP : P → P → ℝ) (lossV : V → V → ℝ)
    (lam : ℝ) (q : Measure (V × P)) : ℝ :=
  expectedInverseRisk U.toLatentTranslationPair lossV q +
    lam * (expectedVelReconRisk U.toLatentTranslationPair lossV q +
      expectedWaveReconRisk U.toLatentTranslationPair lossP q)

theorem latentUNetManifoldInverseRisk_def {V P Z : Type*} [MeasurableSpace V] [MeasurableSpace P]
    (U : LatentUNetBridge V P Z) (lossP : P → P → ℝ) (lossV : V → V → ℝ) (lam : ℝ)
    (q : Measure (V × P)) :
    latentUNetManifoldInverseRisk U lossP lossV lam q =
      expectedInverseRisk U.toLatentTranslationPair lossV q +
        lam * (expectedVelReconRisk U.toLatentTranslationPair lossV q +
          expectedWaveReconRisk U.toLatentTranslationPair lossP q) := rfl

theorem latentUNetManifoldForwardRisk_nonneg {V P Z : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (U : LatentUNetBridge V P Z) (lossP : P → P → ℝ) (lossV : V → V → ℝ)
    (hP : ∀ y₁ y₂, 0 ≤ lossP y₁ y₂) (hV : ∀ y₁ y₂, 0 ≤ lossV y₁ y₂) {lam : ℝ}
    (hlam : 0 ≤ lam) (q : Measure (V × P)) :
    0 ≤ latentUNetManifoldForwardRisk U lossP lossV lam q :=
  add_nonneg (expectedForwardRisk_nonneg U.toLatentTranslationPair lossP hP q)
    (mul_nonneg hlam (add_nonneg (expectedVelReconRisk_nonneg U.toLatentTranslationPair lossV hV q)
      (expectedWaveReconRisk_nonneg U.toLatentTranslationPair lossP hP q)))

theorem latentUNetManifoldInverseRisk_nonneg {V P Z : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (U : LatentUNetBridge V P Z) (lossP : P → P → ℝ) (lossV : V → V → ℝ)
    (hP : ∀ y₁ y₂, 0 ≤ lossP y₁ y₂) (hV : ∀ y₁ y₂, 0 ≤ lossV y₁ y₂) {lam : ℝ}
    (hlam : 0 ≤ lam) (q : Measure (V × P)) :
    0 ≤ latentUNetManifoldInverseRisk U lossP lossV lam q :=
  add_nonneg (expectedInverseRisk_nonneg U.toLatentTranslationPair lossV hV q)
    (mul_nonneg hlam (add_nonneg (expectedVelReconRisk_nonneg U.toLatentTranslationPair lossV hV q)
      (expectedWaveReconRisk_nonneg U.toLatentTranslationPair lossP hP q)))

@[simp] theorem latentUNetManifoldForwardRisk_zero {V P Z : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (U : LatentUNetBridge V P Z) (lossP : P → P → ℝ) (lossV : V → V → ℝ)
    (q : Measure (V × P)) :
    latentUNetManifoldForwardRisk U lossP lossV 0 q =
      expectedForwardRisk U.toLatentTranslationPair lossP q := by
  rw [latentUNetManifoldForwardRisk_def, zero_mul, add_zero]

@[simp] theorem latentUNetManifoldInverseRisk_zero {V P Z : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (U : LatentUNetBridge V P Z) (lossP : P → P → ℝ) (lossV : V → V → ℝ)
    (q : Measure (V × P)) :
    latentUNetManifoldInverseRisk U lossP lossV 0 q =
      expectedInverseRisk U.toLatentTranslationPair lossV q := by
  rw [latentUNetManifoldInverseRisk_def, zero_mul, add_zero]

end ResidualSkipAndLatentUNet

/-! ### Invertible X-Net and Cycle-Loss Consistency -/

section InvertibleXNetArchitecture

/-- Invertible X-Net GFI architecture coupling velocity and waveform autoencoders over a shared
topological latent space `Z` via a single bijective IU-Net homeomorphism `iuNet : Z ≃ₜ Z`. -/
@[ext]
structure InvertibleXNetBridge (V P Z : Type*) [TopologicalSpace Z] where
  /-- Velocity autoencoder pair mapping between `V` and latent space `Z`. -/
  velAE : AutoencoderPair V Z
  /-- Seismic waveform autoencoder pair mapping between `P` and latent space `Z`. -/
  waveAE : AutoencoderPair P Z
  /-- Bijective IU-Net homeomorphism mediating forward and inverse latent translations. -/
  iuNet : Z ≃ₜ Z

namespace InvertibleXNetBridge

variable {V P Z : Type*} [TopologicalSpace Z]

/-- View an `InvertibleXNetBridge` as a `LatentTranslationPair` using `iuNet` and `iuNet.symm`. -/
def toLatentTranslationPair (X : InvertibleXNetBridge V P Z) : LatentTranslationPair V P Z Z :=
  ⟨X.velAE, X.waveAE, X.iuNet, X.iuNet.symm⟩

theorem toLatentTranslationPair_def (X : InvertibleXNetBridge V P Z) :
    X.toLatentTranslationPair = ⟨X.velAE, X.waveAE, X.iuNet, X.iuNet.symm⟩ := rfl

theorem iuNet_symm_apply (X : InvertibleXNetBridge V P Z) (z : Z) :
    X.iuNet.symm (X.iuNet z) = z := X.iuNet.symm_apply_apply z
theorem iuNet_apply_symm (X : InvertibleXNetBridge V P Z) (z : Z) :
    X.iuNet (X.iuNet.symm z) = z := X.iuNet.apply_symm_apply z

theorem forwardOp_apply (X : InvertibleXNetBridge V P Z) (v : V) :
    X.toLatentTranslationPair.forwardOp v = X.waveAE.decode (X.iuNet (X.velAE.encode v)) := by
  rw [LatentTranslationPair.forwardOp_apply]; rfl

theorem inverseOp_apply (X : InvertibleXNetBridge V P Z) (p : P) :
    X.toLatentTranslationPair.inverseOp p =
      X.velAE.decode (X.iuNet.symm (X.waveAE.encode p)) := by
  rw [LatentTranslationPair.inverseOp_apply]; rfl

/-- Waveform cycle composition `p ↦ forwardOp (inverseOp p)` for Invertible X-Net. -/
def cycleWaveform (X : InvertibleXNetBridge V P Z) (p : P) : P :=
  X.toLatentTranslationPair.forwardOp (X.toLatentTranslationPair.inverseOp p)

theorem cycleWaveform_def (X : InvertibleXNetBridge V P Z) (p : P) :
    X.cycleWaveform p =
      X.toLatentTranslationPair.forwardOp (X.toLatentTranslationPair.inverseOp p) := rfl

@[simp, grind =] theorem cycleWaveform_apply (X : InvertibleXNetBridge V P Z) (p : P) :
    X.cycleWaveform p = X.waveAE.decode
      (X.iuNet (X.velAE.encode (X.velAE.decode (X.iuNet.symm (X.waveAE.encode p))))) := by
  rw [cycleWaveform_def, X.forwardOp_apply, X.inverseOp_apply]

/-- Velocity cycle composition `v ↦ inverseOp (forwardOp v)` for Invertible X-Net. -/
def cycleVelocity (X : InvertibleXNetBridge V P Z) (v : V) : V :=
  X.toLatentTranslationPair.inverseOp (X.toLatentTranslationPair.forwardOp v)

theorem cycleVelocity_def (X : InvertibleXNetBridge V P Z) (v : V) :
    X.cycleVelocity v =
      X.toLatentTranslationPair.inverseOp (X.toLatentTranslationPair.forwardOp v) := rfl

@[simp, grind =] theorem cycleVelocity_apply (X : InvertibleXNetBridge V P Z) (v : V) :
    X.cycleVelocity v = X.velAE.decode
      (X.iuNet.symm (X.waveAE.encode (X.waveAE.decode (X.iuNet (X.velAE.encode v))))) := by
  rw [cycleVelocity_def, X.inverseOp_apply, X.forwardOp_apply]

/-- When `velAE` is a latent right-inverse, `cycleWaveform` equals `waveAE.reconstruct`. -/
theorem cycleWaveform_eq_waveRecon (X : InvertibleXNetBridge V P Z)
    (hVel : X.velAE.IsLatentRightInverse) (p : P) : X.cycleWaveform p = X.waveAE.reconstruct p := by
  rw [X.cycleWaveform_apply, (AutoencoderPair.isLatentRightInverse_iff X.velAE).mp hVel,
    X.iuNet_apply_symm, ← X.waveAE.reconstruct_apply]

/-- When `waveAE` is a latent right-inverse, `cycleVelocity` equals `velAE.reconstruct`. -/
theorem cycleVelocity_eq_velRecon (X : InvertibleXNetBridge V P Z)
    (hWave : X.waveAE.IsLatentRightInverse) (v : V) :
    X.cycleVelocity v = X.velAE.reconstruct v := by
  rw [X.cycleVelocity_apply, (AutoencoderPair.isLatentRightInverse_iff X.waveAE).mp hWave,
    X.iuNet_symm_apply, ← X.velAE.reconstruct_apply]

/-- Waveform cycle-consistency identity when `velAE` is a latent right-inverse and `waveAE` has
exact reconstruction. -/
theorem cycleWaveform_eq_id (X : InvertibleXNetBridge V P Z) (hVel : X.velAE.IsLatentRightInverse)
    (hWave : X.waveAE.IsExactReconstruction) (p : P) : X.cycleWaveform p = p := by
  rw [X.cycleWaveform_eq_waveRecon hVel p, X.waveAE.reconstruct_apply,
    (AutoencoderPair.isExactReconstruction_iff X.waveAE).mp hWave]

/-- Velocity cycle-consistency identity when `waveAE` is a latent right-inverse and `velAE` has
exact reconstruction. -/
theorem cycleVelocity_eq_id (X : InvertibleXNetBridge V P Z) (hWave : X.waveAE.IsLatentRightInverse)
    (hVel : X.velAE.IsExactReconstruction) (v : V) : X.cycleVelocity v = v := by
  rw [X.cycleVelocity_eq_velRecon hWave v, X.velAE.reconstruct_apply,
    (AutoencoderPair.isExactReconstruction_iff X.velAE).mp hVel]

/-- Under exact reconstruction and latent right-inverse hypotheses on both autoencoders, the
induced Invertible X-Net forward and inverse operators are mutual inverses. -/
theorem forwardOp_eq_iff_inverseOp_eq (X : InvertibleXNetBridge V P Z)
    (hVelExact : X.velAE.IsExactReconstruction) (hVelRight : X.velAE.IsLatentRightInverse)
    (hWaveExact : X.waveAE.IsExactReconstruction) (hWaveRight : X.waveAE.IsLatentRightInverse)
    (v : V) (p : P) :
    X.toLatentTranslationPair.forwardOp v = p ↔ X.toLatentTranslationPair.inverseOp p = v := by
  constructor <;> intro h
  · have hc := congrArg X.toLatentTranslationPair.inverseOp h
    rw [← X.cycleVelocity_def, X.cycleVelocity_eq_id hWaveRight hVelExact v] at hc; exact hc.symm
  · have hc := congrArg X.toLatentTranslationPair.forwardOp h
    rw [← X.cycleWaveform_def, X.cycleWaveform_eq_id hVelRight hWaveExact p] at hc; exact hc.symm

end InvertibleXNetBridge

/-- Expected cycle-consistency risk summing waveform and velocity cycle discrepancies over `q`. -/
noncomputable def cycleConsistencyRisk {V P Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace V] [MeasurableSpace P] (X : InvertibleXNetBridge V P Z)
    (lossP : P → P → ℝ) (lossV : V → V → ℝ) (q : Measure (V × P)) : ℝ :=
  ∫ vp, (lossP vp.2 (X.cycleWaveform vp.2) + lossV vp.1 (X.cycleVelocity vp.1)) ∂q

theorem cycleConsistencyRisk_def {V P Z : Type*} [TopologicalSpace Z] [MeasurableSpace V]
    [MeasurableSpace P] (X : InvertibleXNetBridge V P Z) (lossP : P → P → ℝ) (lossV : V → V → ℝ)
    (q : Measure (V × P)) :
    cycleConsistencyRisk X lossP lossV q =
      ∫ vp, (lossP vp.2 (X.cycleWaveform vp.2) + lossV vp.1 (X.cycleVelocity vp.1)) ∂q := rfl

/-- Total Invertible X-Net (Cycle) objective summing bidirectional supervised risk and
cycle-consistency risk over `q`. -/
noncomputable def xnetCycleJointRisk {V P Z : Type*} [TopologicalSpace Z] [MeasurableSpace V]
    [MeasurableSpace P] (X : InvertibleXNetBridge V P Z) (lossP : P → P → ℝ) (lossV : V → V → ℝ)
    (q : Measure (V × P)) : ℝ :=
  expectedJointRisk X.toLatentTranslationPair lossP lossV q + cycleConsistencyRisk X lossP lossV q

theorem xnetCycleJointRisk_def {V P Z : Type*} [TopologicalSpace Z] [MeasurableSpace V]
    [MeasurableSpace P] (X : InvertibleXNetBridge V P Z) (lossP : P → P → ℝ) (lossV : V → V → ℝ)
    (q : Measure (V × P)) :
    xnetCycleJointRisk X lossP lossV q =
      expectedJointRisk X.toLatentTranslationPair lossP lossV q +
        cycleConsistencyRisk X lossP lossV q := rfl

theorem cycleConsistencyRisk_nonneg {V P Z : Type*} [TopologicalSpace Z] [MeasurableSpace V]
    [MeasurableSpace P] (X : InvertibleXNetBridge V P Z) (lossP : P → P → ℝ) (lossV : V → V → ℝ)
    (hP : ∀ y₁ y₂, 0 ≤ lossP y₁ y₂) (hV : ∀ y₁ y₂, 0 ≤ lossV y₁ y₂) (q : Measure (V × P)) :
    0 ≤ cycleConsistencyRisk X lossP lossV q :=
  integral_nonneg fun _ ↦ add_nonneg (hP _ _) (hV _ _)

theorem xnetCycleJointRisk_nonneg {V P Z : Type*} [TopologicalSpace Z] [MeasurableSpace V]
    [MeasurableSpace P] (X : InvertibleXNetBridge V P Z) (lossP : P → P → ℝ) (lossV : V → V → ℝ)
    (hP : ∀ y₁ y₂, 0 ≤ lossP y₁ y₂) (hV : ∀ y₁ y₂, 0 ≤ lossV y₁ y₂) (q : Measure (V × P)) :
    0 ≤ xnetCycleJointRisk X lossP lossV q :=
  add_nonneg (expectedJointRisk_nonneg X.toLatentTranslationPair lossP lossV hP hV q)
    (cycleConsistencyRisk_nonneg X lossP lossV hP hV q)

/-- Under optimal autoencoders and diagonal-vanishing losses, expected cycle-consistency risk
vanishes identically. -/
theorem cycleConsistencyRisk_eq_zero_of_optimal {V P Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace V] [MeasurableSpace P] (X : InvertibleXNetBridge V P Z)
    (lossP : P → P → ℝ) (lossV : V → V → ℝ) (hVelEx : X.velAE.IsExactReconstruction)
    (hVelRt : X.velAE.IsLatentRightInverse) (hWaveEx : X.waveAE.IsExactReconstruction)
    (hWaveRt : X.waveAE.IsLatentRightInverse) (hZeroP : ∀ p, lossP p p = 0)
    (hZeroV : ∀ v, lossV v v = 0) (q : Measure (V × P)) :
    cycleConsistencyRisk X lossP lossV q = 0 := by
  rw [cycleConsistencyRisk_def]
  simp only [X.cycleWaveform_eq_id hVelRt hWaveEx, X.cycleVelocity_eq_id hWaveRt hVelEx,
    hZeroP, hZeroV, add_zero, integral_zero]

/-- Under optimal autoencoders and diagonal-vanishing losses, the Invertible X-Net (Cycle)
objective reduces identically to the bidirectional supervised joint risk. -/
theorem xnetCycleJointRisk_eq_jointRisk_of_optimal {V P Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace V] [MeasurableSpace P] (X : InvertibleXNetBridge V P Z)
    (lossP : P → P → ℝ) (lossV : V → V → ℝ) (hVelEx : X.velAE.IsExactReconstruction)
    (hVelRt : X.velAE.IsLatentRightInverse) (hWaveEx : X.waveAE.IsExactReconstruction)
    (hWaveRt : X.waveAE.IsLatentRightInverse) (hZeroP : ∀ p, lossP p p = 0)
    (hZeroV : ∀ v, lossV v v = 0) (q : Measure (V × P)) :
    xnetCycleJointRisk X lossP lossV q =
      expectedJointRisk X.toLatentTranslationPair lossP lossV q := by
  rw [xnetCycleJointRisk_def, cycleConsistencyRisk_eq_zero_of_optimal X lossP lossV
    hVelEx hVelRt hWaveEx hWaveRt hZeroP hZeroV q, add_zero]

/-- When both autoencoders satisfy the latent right-inverse property and losses are symmetric and
integrable, cycle-consistency risk equals the sum of waveform and velocity reconstruction risks. -/
theorem cycleConsistencyRisk_eq_reconRisk {V P Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace V] [MeasurableSpace P] (X : InvertibleXNetBridge V P Z)
    (lossP : P → P → ℝ) (lossV : V → V → ℝ) (hVelRt : X.velAE.IsLatentRightInverse)
    (hWaveRt : X.waveAE.IsLatentRightInverse) (hSymmP : ∀ p₁ p₂, lossP p₁ p₂ = lossP p₂ p₁)
    (hSymmV : ∀ v₁ v₂, lossV v₁ v₂ = lossV v₂ v₁) (q : Measure (V × P))
    (hintP : Integrable (fun vp : V × P ↦
      lossP (X.toLatentTranslationPair.waveAE.reconstruct vp.2) vp.2) q)
    (hintV : Integrable (fun vp : V × P ↦
      lossV (X.toLatentTranslationPair.velAE.reconstruct vp.1) vp.1) q) :
    cycleConsistencyRisk X lossP lossV q =
      expectedWaveReconRisk X.toLatentTranslationPair lossP q +
        expectedVelReconRisk X.toLatentTranslationPair lossV q := by
  rw [cycleConsistencyRisk_def, expectedWaveReconRisk_def, expectedVelReconRisk_def,
    ← integral_add hintP hintV]
  congr 1; ext vp
  have h1 : X.toLatentTranslationPair.waveAE = X.waveAE := rfl
  have h2 : X.toLatentTranslationPair.velAE = X.velAE := rfl
  rw [h1, h2, X.cycleWaveform_eq_waveRecon hVelRt vp.2,
    X.cycleVelocity_eq_velRecon hWaveRt vp.1, hSymmP vp.2 _, hSymmV vp.1 _]

private lemma dist_cycle_aux {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]
    (aeX : AutoencoderPair X Z) (aeY : AutoencoderPair Y Z) (f g : Z → Z)
    (hfg : ∀ z, f (g z) = z) {Kd Kf : NNReal} {δ ε : ℝ} (hDec : LipschitzWith Kd aeX.decode)
    (hF : LipschitzWith Kf f) (hLat : ∀ z, dist (aeY.latentRoundTrip z) z ≤ δ)
    (hRecon : aeX.HasMetricReconBound ε) (x : X) :
    dist (aeX.decode (f (aeY.encode (aeY.decode (g (aeX.encode x)))))) x ≤
      (Kd : ℝ) * (Kf : ℝ) * δ + ε := by
  refine (dist_triangle _ (aeX.reconstruct x) x).trans ?_
  have h1 : dist (aeX.decode (f (aeY.encode (aeY.decode (g (aeX.encode x))))))
      (aeX.reconstruct x) ≤ (Kd : ℝ) * (Kf : ℝ) * δ := by
    have hrecon : aeX.reconstruct x = aeX.decode (f (g (aeX.encode x))) := by
      rw [aeX.reconstruct_apply, hfg]
    rw [hrecon]; refine (hDec.dist_le_mul _ _).trans ?_; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hF.dist_le_mul _ _).trans ?_) Kd.coe_nonneg
    rw [← aeY.latentRoundTrip_apply]; exact mul_le_mul_of_nonneg_left (hLat _) Kf.coe_nonneg
  exact add_le_add h1 ((AutoencoderPair.hasMetricReconBound_iff aeX ε).mp hRecon x)

/-- Quantitative waveform cycle distortion bound without exact autoencoders. -/
theorem dist_cycleWaveform_le {V P Z : Type*} [PseudoMetricSpace P] [MetricSpace Z]
    (X : InvertibleXNetBridge V P Z) {KdP Kfwd : NNReal} {δV εP : ℝ}
    (hDecP : LipschitzWith KdP X.waveAE.decode) (hFwd : LipschitzWith Kfwd X.iuNet)
    (hLatV : ∀ z, dist (X.velAE.latentRoundTrip z) z ≤ δV)
    (hReconP : X.waveAE.HasMetricReconBound εP) (p : P) :
    dist (X.cycleWaveform p) p ≤ (KdP : ℝ) * (Kfwd : ℝ) * δV + εP := by
  rw [X.cycleWaveform_apply]
  exact dist_cycle_aux _ _ _ _ X.iuNet_apply_symm hDecP hFwd hLatV hReconP p

/-- Quantitative velocity cycle distortion bound without exact autoencoders. -/
theorem dist_cycleVelocity_le {V P Z : Type*} [PseudoMetricSpace V] [MetricSpace Z]
    (X : InvertibleXNetBridge V P Z) {KdV Kinv : NNReal} {δP εV : ℝ}
    (hDecV : LipschitzWith KdV X.velAE.decode) (hInv : LipschitzWith Kinv X.iuNet.symm)
    (hLatP : ∀ z, dist (X.waveAE.latentRoundTrip z) z ≤ δP)
    (hReconV : X.velAE.HasMetricReconBound εV) (v : V) :
    dist (X.cycleVelocity v) v ≤ (KdV : ℝ) * (Kinv : ℝ) * δP + εV := by
  rw [X.cycleVelocity_apply]
  exact dist_cycle_aux _ _ _ _ X.iuNet_symm_apply hDecV hInv hLatP hReconV v

/-- Expected cycle-consistency MAE risk bound over any finite joint measure `q` on `V × P`. -/
theorem cycleConsistencyRisk_absError_le {V P Z : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup P] [MetricSpace Z] [MeasurableSpace V] [MeasurableSpace P]
    (X : InvertibleXNetBridge V P Z) {KdP Kfwd KdV Kinv : NNReal} {δV εP δP εV : ℝ}
    (hDecP : LipschitzWith KdP X.waveAE.decode) (hFwd : LipschitzWith Kfwd X.iuNet)
    (hLatV : ∀ z, dist (X.velAE.latentRoundTrip z) z ≤ δV)
    (hReconP : X.waveAE.HasMetricReconBound εP) (hDecV : LipschitzWith KdV X.velAE.decode)
    (hInv : LipschitzWith Kinv X.iuNet.symm)
    (hLatP : ∀ z, dist (X.waveAE.latentRoundTrip z) z ≤ δP)
    (hReconV : X.velAE.HasMetricReconBound εV) (q : Measure (V × P)) [IsFiniteMeasure q] :
    cycleConsistencyRisk X absErrorLoss absErrorLoss q ≤
      ((KdP : ℝ) * (Kfwd : ℝ) * δV + εP + ((KdV : ℝ) * (Kinv : ℝ) * δP + εV)) *
        q.real Set.univ := by
  let c : ℝ := (KdP : ℝ) * (Kfwd : ℝ) * δV + εP + ((KdV : ℝ) * (Kinv : ℝ) * δP + εV)
  rw [cycleConsistencyRisk_def]
  have hle : ∀ vp : V × P,
      absErrorLoss vp.2 (X.cycleWaveform vp.2) + absErrorLoss vp.1 (X.cycleVelocity vp.1) ≤ c := by
    intro vp; rw [absErrorLoss_def, absErrorLoss_def, ← dist_eq_norm, ← dist_eq_norm,
      dist_comm vp.2, dist_comm vp.1]
    exact add_le_add (dist_cycleWaveform_le X hDecP hFwd hLatV hReconP vp.2)
      (dist_cycleVelocity_le X hDecV hInv hLatP hReconV vp.1)
  have hmono : (∫ vp, (absErrorLoss vp.2 (X.cycleWaveform vp.2) +
      absErrorLoss vp.1 (X.cycleVelocity vp.1)) ∂q) ≤ ∫ _ : V × P, c ∂q :=
    integral_mono_of_nonneg (ae_of_all q fun vp ↦ add_nonneg
      (absErrorLoss_nonneg vp.2 (X.cycleWaveform vp.2))
      (absErrorLoss_nonneg vp.1 (X.cycleVelocity vp.1))) (integrable_const c) (ae_of_all q hle)
  simpa [c, integral_const, smul_eq_mul, mul_comm] using hmono

/-- Expected cycle-consistency MAE risk bound over a probability measure `q` on `V × P`. -/
theorem cycleConsistencyRisk_absError_prob_le {V P Z : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup P] [MetricSpace Z] [MeasurableSpace V] [MeasurableSpace P]
    (X : InvertibleXNetBridge V P Z) {KdP Kfwd KdV Kinv : NNReal} {δV εP δP εV : ℝ}
    (hDecP : LipschitzWith KdP X.waveAE.decode) (hFwd : LipschitzWith Kfwd X.iuNet)
    (hLatV : ∀ z, dist (X.velAE.latentRoundTrip z) z ≤ δV)
    (hReconP : X.waveAE.HasMetricReconBound εP) (hDecV : LipschitzWith KdV X.velAE.decode)
    (hInv : LipschitzWith Kinv X.iuNet.symm)
    (hLatP : ∀ z, dist (X.waveAE.latentRoundTrip z) z ≤ δP)
    (hReconV : X.velAE.HasMetricReconBound εV) (q : Measure (V × P)) [IsProbabilityMeasure q] :
    cycleConsistencyRisk X absErrorLoss absErrorLoss q ≤
      (KdP : ℝ) * (Kfwd : ℝ) * δV + εP + ((KdV : ℝ) * (Kinv : ℝ) * δP + εV) := by
  have h := cycleConsistencyRisk_absError_le X hDecP hFwd hLatV hReconP hDecV hInv hLatP hReconV q
  rwa [Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one] at h

end InvertibleXNetArchitecture

/-! ### Concrete OpenFWI Architectural Instantiations -/

section ConcreteOpenFwiBenchmarks

/-- Nonzero scalar scaling homeomorphism `z ↦ c • z` on a real normed space for `c ≠ 0`. -/
noncomputable def scaleLatentHomeomorph {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (c : ℝ) (hc : c ≠ 0) : Z ≃ₜ Z where
  toFun z := c • z
  invFun z := c⁻¹ • z
  left_inv z := by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  right_inv z := by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

/-- Nontrivial Auto-Linear bridge on OpenFWI Hilbert spaces `(1, 70, 70)`, `(5, 1000, 70)`,
`(128, 70, 70)`, and `(512, 1, 1)`. -/
noncomputable def openFwiAutoLinearSample :
    AutoLinearBridge openFwiVelocitySpace openFwiWaveformSpace
      openFwiLatentSpace bottleneckLatentSpace where
  velAE := ⟨fun v ↦ WithLp.toLp 2 (fun i ↦ v (0, i.2.1, i.2.2)),
    fun z ↦ WithLp.toLp 2 (fun i ↦ z (0, i.2.1, i.2.2))⟩
  waveAE := ⟨fun p ↦ WithLp.toLp 2 (fun _ ↦ p (0, 0, 0)),
    fun b ↦ WithLp.toLp 2 (fun _ ↦ b (0, 0, 0))⟩
  fwdLinear := ContinuousLinearMap.smulRight
    (EuclideanSpace.proj (0, 0, 0) : openFwiLatentSpace →L[ℝ] ℝ)
    (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) : bottleneckLatentSpace)
  invLinear := ContinuousLinearMap.smulRight
    (EuclideanSpace.proj (0, 0, 0) : bottleneckLatentSpace →L[ℝ] ℝ)
    (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) : openFwiLatentSpace)

/-- Nontrivial Latent U-Net and Invertible X-Net bridges on OpenFWI Hilbert spaces. -/
noncomputable def openFwiLatentUNetSample :
    LatentUNetBridge openFwiVelocitySpace openFwiWaveformSpace openFwiLatentSpace where
  velAE := openFwiAutoLinearSample.velAE
  waveAE := ⟨fun p ↦ WithLp.toLp 2 (fun i ↦ p (0, 0, i.2.2)),
    fun z ↦ WithLp.toLp 2 (fun i ↦ z (0, 0, i.2.2))⟩
  fwdUNet := skipResidualOp fun z : openFwiLatentSpace ↦ (1 / 2 : ℝ) • z
  invUNet := skipResidualOp fun z : openFwiLatentSpace ↦ (1 / 3 : ℝ) • z

/-- Nontrivial Invertible X-Net bridge on OpenFWI spatial latent space `(128, 70, 70)`. -/
noncomputable def openFwiInvertibleXNetSample :
    InvertibleXNetBridge openFwiLatentSpace openFwiLatentSpace openFwiLatentSpace where
  velAE := AutoencoderPair.ofHomeomorph (scaleLatentHomeomorph 3 three_ne_zero)
  waveAE := AutoencoderPair.ofHomeomorph (scaleLatentHomeomorph 5 (by norm_num))
  iuNet := scaleLatentHomeomorph 2 two_ne_zero

/-- Non-degeneracy, bidirectional equivalence, and zero cycle-consistency risk of the OpenFWI
architectural benchmark instantiations. -/
theorem openFwiBenchmarks_nondegenerate :
    openFwiAutoLinearSample.fwdLinear ≠ 0 ∧ openFwiAutoLinearSample.invLinear ≠ 0 ∧
    (openFwiLatentUNetSample.toLatentTranslationPair.forwardOp
      (WithLp.toLp 2 (fun _ ↦ 1))) (0, 0, 0) = (3 / 2 : ℝ) ∧
    (∀ v p : openFwiLatentSpace,
      openFwiInvertibleXNetSample.toLatentTranslationPair.forwardOp v = p ↔
        openFwiInvertibleXNetSample.toLatentTranslationPair.inverseOp p = v) ∧
    (cycleConsistencyRisk
      (⟨AutoencoderPair.ofHomeomorph (scaleLatentHomeomorph 3 three_ne_zero),
        AutoencoderPair.ofHomeomorph (scaleLatentHomeomorph 5 (by norm_num)),
        scaleLatentHomeomorph 2 two_ne_zero⟩ : InvertibleXNetBridge (Fin 4 → ℝ) _ _)
      absErrorLoss absErrorLoss (Measure.dirac (0, 0)) = 0) := by
  have hEx := fun {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (e : X ≃ₜ Z) ↦
    AutoencoderPair.isExactReconstruction_ofHomeomorph e
  have hRt := fun {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (e : X ≃ₜ Z) ↦
    AutoencoderPair.isLatentRightInverse_ofHomeomorph e
  refine ⟨?_, ?_, ?_, openFwiInvertibleXNetSample.forwardOp_eq_iff_inverseOp_eq
      (hEx _) (hRt _) (hEx _) (hRt _),
    cycleConsistencyRisk_eq_zero_of_optimal _ absErrorLoss absErrorLoss
      (hEx _) (hRt _) (hEx _) (hRt _) absErrorLoss_self absErrorLoss_self (Measure.dirac (0, 0))⟩
  · intro h; exact absurd (congrArg (fun T ↦ (T (WithLp.toLp 2 (fun _ ↦ 1))) (0, 0, 0)) h)
      (by simp [openFwiAutoLinearSample])
  · intro h; exact absurd (congrArg (fun T ↦ (T (WithLp.toLp 2 (fun _ ↦ 1))) (0, 0, 0)) h)
      (by simp [openFwiAutoLinearSample])
  · rw [openFwiLatentUNetSample.forwardOp_apply]
    simp [openFwiLatentUNetSample, openFwiAutoLinearSample]
    norm_num

end ConcreteOpenFwiBenchmarks

end

end Papers.arxiv_2410_11247
