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

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Generalized Forward-Inverse (GFI) Framework, Supervised Risks, and Normalization

Formalization of the Generalized Forward-Inverse (GFI) framework, supervised risk functionals
over joint probability measures, and domain normalization homeomorphisms for subsurface imaging.

## Main declarations

* `Papers.arxiv_2410_11247.AutoencoderPair`: encoder-decoder pair `encode : X → Z` and
  `decode : Z → X`, with `reconstruct`, `latentRoundTrip`, `IsExactReconstruction`,
  `IsLatentRightInverse`, `HasMetricReconBound`,
  `isExactReconstruction_iff_hasMetricReconBound_zero`, and `ofEquiv`.
* `Papers.arxiv_2410_11247.LatentTranslationPair`: coupled velocity/waveform autoencoders and
  bidirectional latent translations with induced operators `forwardOp` and `inverseOp`.
* `Papers.arxiv_2410_11247.squaredErrorLoss`, `Papers.arxiv_2410_11247.absErrorLoss`:
  pointwise squared-error and absolute-error losses on normed additive commutative groups.
* `Papers.arxiv_2410_11247.expectedForwardRisk`, `Papers.arxiv_2410_11247.expectedInverseRisk`,
  `Papers.arxiv_2410_11247.expectedVelReconRisk`,
  `Papers.arxiv_2410_11247.expectedWaveReconRisk`, `Papers.arxiv_2410_11247.expectedJointRisk`:
  Bochner-integral supervised and reconstruction risk functionals over joint measures `q` on
  `V × P`, with nonnegativity, `q`-a.e. zero-risk characterizations
  (`expectedForwardRisk_eq_zero_iff_ae`, `expectedInverseRisk_eq_zero_iff_ae`), and
  triangle-inequality risk bounds (`expectedForwardRisk_absError_le`,
  `expectedInverseRisk_absError_le`).
* `Papers.arxiv_2410_11247.minMaxNormHomeomorph`,
  `Papers.arxiv_2410_11247.standardScaleHomeomorph`,
  `Papers.arxiv_2410_11247.signedLogNorm`, `Papers.arxiv_2410_11247.signedLogDenorm`,
  `Papers.arxiv_2410_11247.signedLogNormHomeomorph`: min-max scaling, standard-score scaling,
  and signed logarithmic normalization homeomorphisms `ℝ ≃ₜ ℝ`.

## Source correspondence

* Section 3.1, Figure 1, and Eqs. (2)–(3): `AutoencoderPair`, `LatentTranslationPair`,
  `LatentTranslationPair.forwardOp`, and `LatentTranslationPair.inverseOp`.
* Section 3.1, Eqs. (4)–(5): `squaredErrorLoss`, `absErrorLoss`, `expectedForwardRisk`,
  `expectedInverseRisk`, `expectedVelReconRisk`, `expectedWaveReconRisk`, and risk bounds.
* Section 3.4, Eqs. (8)–(9): `expectedJointRisk`.
* Section 4.2 and Appendix Section D.2: `minMaxNormHomeomorph`, `standardScaleHomeomorph`,
  `signedLogNorm`, `signedLogDenorm`, and `signedLogNormHomeomorph`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2410_11247

open MeasureTheory

@[expose] public section

/-! ### Autoencoder Pairs -/

/-- An encoder-decoder pair mapping between an original space `X` and a latent space `Z`. -/
@[ext]
structure AutoencoderPair (X Z : Type*) where
  /-- Encoder mapping original-domain elements to latent representations. -/
  encode : X → Z
  /-- Decoder mapping latent representations back to the original domain. -/
  decode : Z → X

namespace AutoencoderPair

/-- Reconstruction map `x ↦ decode (encode x)` on the original domain. -/
def reconstruct {X Z : Type*} (ae : AutoencoderPair X Z) (x : X) : X := ae.decode (ae.encode x)

theorem reconstruct_def {X Z : Type*} (ae : AutoencoderPair X Z) (x : X) :
    ae.reconstruct x = ae.decode (ae.encode x) := rfl

@[simp, grind =]
theorem reconstruct_apply {X Z : Type*} (ae : AutoencoderPair X Z) (x : X) :
    ae.reconstruct x = ae.decode (ae.encode x) := rfl

theorem reconstruct_eq_comp {X Z : Type*} (ae : AutoencoderPair X Z) :
    ae.reconstruct = ae.decode ∘ ae.encode := rfl

/-- Latent-space round-trip map `z ↦ encode (decode z)`. -/
def latentRoundTrip {X Z : Type*} (ae : AutoencoderPair X Z) (z : Z) : Z := ae.encode (ae.decode z)

theorem latentRoundTrip_def {X Z : Type*} (ae : AutoencoderPair X Z) (z : Z) :
    ae.latentRoundTrip z = ae.encode (ae.decode z) := rfl

@[simp, grind =]
theorem latentRoundTrip_apply {X Z : Type*} (ae : AutoencoderPair X Z) (z : Z) :
    ae.latentRoundTrip z = ae.encode (ae.decode z) := rfl

theorem latentRoundTrip_eq_comp {X Z : Type*} (ae : AutoencoderPair X Z) :
    ae.latentRoundTrip = ae.encode ∘ ae.decode := rfl

/-- Exact reconstruction property: decoding after encoding recovers every original element. -/
def IsExactReconstruction {X Z : Type*} (ae : AutoencoderPair X Z) : Prop :=
  ∀ x, ae.decode (ae.encode x) = x

theorem isExactReconstruction_def {X Z : Type*} (ae : AutoencoderPair X Z) :
    ae.IsExactReconstruction = (∀ x, ae.decode (ae.encode x) = x) := rfl

@[simp, grind =]
theorem isExactReconstruction_iff {X Z : Type*} (ae : AutoencoderPair X Z) :
    ae.IsExactReconstruction ↔ ∀ x, ae.decode (ae.encode x) = x := Iff.rfl

/-- Right-inverse property in latent space: encoding after decoding fixes every latent code. -/
def IsLatentRightInverse {X Z : Type*} (ae : AutoencoderPair X Z) : Prop :=
  ∀ z, ae.encode (ae.decode z) = z

theorem isLatentRightInverse_def {X Z : Type*} (ae : AutoencoderPair X Z) :
    ae.IsLatentRightInverse = (∀ z, ae.encode (ae.decode z) = z) := rfl

@[simp, grind =]
theorem isLatentRightInverse_iff {X Z : Type*} (ae : AutoencoderPair X Z) :
    ae.IsLatentRightInverse ↔ ∀ z, ae.encode (ae.decode z) = z := Iff.rfl

/-- Uniform metric reconstruction error bound `dist (decode (encode x)) x ≤ ε`. -/
def HasMetricReconBound {X Z : Type*} [PseudoMetricSpace X]
    (ae : AutoencoderPair X Z) (ε : ℝ) : Prop :=
  ∀ x, dist (ae.decode (ae.encode x)) x ≤ ε

theorem hasMetricReconBound_def {X Z : Type*} [PseudoMetricSpace X]
    (ae : AutoencoderPair X Z) (ε : ℝ) :
    ae.HasMetricReconBound ε = (∀ x, dist (ae.decode (ae.encode x)) x ≤ ε) := rfl

@[simp, grind =]
theorem hasMetricReconBound_iff {X Z : Type*} [PseudoMetricSpace X]
    (ae : AutoencoderPair X Z) (ε : ℝ) :
    ae.HasMetricReconBound ε ↔ ∀ x, dist (ae.decode (ae.encode x)) x ≤ ε := Iff.rfl

/-- On a metric space, exact reconstruction is equivalent to zero metric reconstruction bound. -/
theorem isExactReconstruction_iff_hasMetricReconBound_zero {X Z : Type*} [MetricSpace X]
    (ae : AutoencoderPair X Z) : ae.IsExactReconstruction ↔ ae.HasMetricReconBound 0 := by
  simp only [isExactReconstruction_iff, hasMetricReconBound_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← dist_eq_zero]
  exact ⟨le_of_eq, fun h ↦ le_antisymm h dist_nonneg⟩

/-- Construct an autoencoder pair from an equivalence `e : X ≃ Z`. -/
def ofEquiv {X Z : Type*} (e : X ≃ Z) : AutoencoderPair X Z := ⟨e, e.symm⟩

@[simp] theorem ofEquiv_encode {X Z : Type*} (e : X ≃ Z) : (ofEquiv e).encode = e := rfl
@[simp] theorem ofEquiv_decode {X Z : Type*} (e : X ≃ Z) : (ofEquiv e).decode = e.symm := rfl

theorem isExactReconstruction_ofEquiv {X Z : Type*} (e : X ≃ Z) :
    (ofEquiv e).IsExactReconstruction := e.symm_apply_apply

theorem isLatentRightInverse_ofEquiv {X Z : Type*} (e : X ≃ Z) :
    (ofEquiv e).IsLatentRightInverse := e.apply_symm_apply

/-- Construct an autoencoder pair from a homeomorphism `e : X ≃ₜ Z`. -/
def ofHomeomorph {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] (e : X ≃ₜ Z) :
    AutoencoderPair X Z := ofEquiv e.toEquiv

theorem isExactReconstruction_ofHomeomorph {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (e : X ≃ₜ Z) : (ofHomeomorph e).IsExactReconstruction :=
  isExactReconstruction_ofEquiv e.toEquiv

theorem isLatentRightInverse_ofHomeomorph {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (e : X ≃ₜ Z) : (ofHomeomorph e).IsLatentRightInverse :=
  isLatentRightInverse_ofEquiv e.toEquiv

end AutoencoderPair

/-! ### Generalized Forward-Inverse Latent Translation Architecture -/

/-- Generalized Forward-Inverse (GFI) architecture coupling velocity and waveform autoencoders
with bidirectional latent-space translation operators. -/
@[ext]
structure LatentTranslationPair (V P Vtilde Ptilde : Type*) where
  /-- Encoder-decoder pair for velocity maps. -/
  velAE : AutoencoderPair V Vtilde
  /-- Encoder-decoder pair for seismic waveforms. -/
  waveAE : AutoencoderPair P Ptilde
  /-- Forward latent translation from velocity latent codes to waveform latent codes. -/
  fwdLatent : Vtilde → Ptilde
  /-- Inverse latent translation from waveform latent codes to velocity latent codes. -/
  invLatent : Ptilde → Vtilde

namespace LatentTranslationPair

/-- Induced forward operator mapping velocity maps to predicted seismic waveforms. -/
def forwardOp {V P Vtilde Ptilde : Type*}
    (G : LatentTranslationPair V P Vtilde Ptilde) (v : V) : P :=
  G.waveAE.decode (G.fwdLatent (G.velAE.encode v))

theorem forwardOp_def {V P Vtilde Ptilde : Type*}
    (G : LatentTranslationPair V P Vtilde Ptilde) (v : V) :
    G.forwardOp v = G.waveAE.decode (G.fwdLatent (G.velAE.encode v)) := rfl

@[simp, grind =]
theorem forwardOp_apply {V P Vtilde Ptilde : Type*}
    (G : LatentTranslationPair V P Vtilde Ptilde) (v : V) :
    G.forwardOp v = G.waveAE.decode (G.fwdLatent (G.velAE.encode v)) := rfl

theorem forwardOp_eq_comp {V P Vtilde Ptilde : Type*}
    (G : LatentTranslationPair V P Vtilde Ptilde) :
    G.forwardOp = G.waveAE.decode ∘ G.fwdLatent ∘ G.velAE.encode := rfl

/-- Induced inverse operator mapping seismic waveforms to predicted velocity maps. -/
def inverseOp {V P Vtilde Ptilde : Type*}
    (G : LatentTranslationPair V P Vtilde Ptilde) (p : P) : V :=
  G.velAE.decode (G.invLatent (G.waveAE.encode p))

theorem inverseOp_def {V P Vtilde Ptilde : Type*}
    (G : LatentTranslationPair V P Vtilde Ptilde) (p : P) :
    G.inverseOp p = G.velAE.decode (G.invLatent (G.waveAE.encode p)) := rfl

@[simp, grind =]
theorem inverseOp_apply {V P Vtilde Ptilde : Type*}
    (G : LatentTranslationPair V P Vtilde Ptilde) (p : P) :
    G.inverseOp p = G.velAE.decode (G.invLatent (G.waveAE.encode p)) := rfl

theorem inverseOp_eq_comp {V P Vtilde Ptilde : Type*}
    (G : LatentTranslationPair V P Vtilde Ptilde) :
    G.inverseOp = G.velAE.decode ∘ G.invLatent ∘ G.waveAE.encode := rfl

end LatentTranslationPair

/-! ### Pointwise Losses and Expected Supervised Risks -/

/-- Squared-error pointwise loss `‖y₁ - y₂‖ ^ 2` on a normed additive commutative group. -/
def squaredErrorLoss {Y : Type*} [NormedAddCommGroup Y] (y₁ y₂ : Y) : ℝ := ‖y₁ - y₂‖ ^ 2

theorem squaredErrorLoss_def {Y : Type*} [NormedAddCommGroup Y] (y₁ y₂ : Y) :
    squaredErrorLoss y₁ y₂ = ‖y₁ - y₂‖ ^ 2 := rfl

theorem squaredErrorLoss_nonneg {Y : Type*} [NormedAddCommGroup Y] (y₁ y₂ : Y) :
    0 ≤ squaredErrorLoss y₁ y₂ := sq_nonneg ‖y₁ - y₂‖

@[simp, grind =]
theorem squaredErrorLoss_self {Y : Type*} [NormedAddCommGroup Y] (y : Y) :
    squaredErrorLoss y y = 0 := by simp [squaredErrorLoss_def]

theorem squaredErrorLoss_comm {Y : Type*} [NormedAddCommGroup Y] (y₁ y₂ : Y) :
    squaredErrorLoss y₁ y₂ = squaredErrorLoss y₂ y₁ := by
  simp only [squaredErrorLoss_def, norm_sub_rev]

theorem squaredErrorLoss_eq_zero_iff {Y : Type*} [NormedAddCommGroup Y] (y₁ y₂ : Y) :
    squaredErrorLoss y₁ y₂ = 0 ↔ y₁ = y₂ := by
  simp only [squaredErrorLoss_def, sq_eq_zero_iff, norm_sub_eq_zero_iff]

theorem squaredErrorLoss_triangle_sq {Y : Type*} [NormedAddCommGroup Y] (y₁ y₂ y₃ : Y) :
    squaredErrorLoss y₁ y₃ ≤ 2 * squaredErrorLoss y₁ y₂ + 2 * squaredErrorLoss y₂ y₃ := by
  simp only [squaredErrorLoss_def]
  have hsq : ‖y₁ - y₃‖ ^ 2 ≤ (‖y₁ - y₂‖ + ‖y₂ - y₃‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub y₁ y₂ y₃) 2
  nlinarith [sq_nonneg (‖y₁ - y₂‖ - ‖y₂ - y₃‖)]

/-- Absolute-error pointwise loss `‖y₁ - y₂‖` on a normed additive commutative group. -/
def absErrorLoss {Y : Type*} [NormedAddCommGroup Y] (y₁ y₂ : Y) : ℝ := ‖y₁ - y₂‖

theorem absErrorLoss_def {Y : Type*} [NormedAddCommGroup Y] (y₁ y₂ : Y) :
    absErrorLoss y₁ y₂ = ‖y₁ - y₂‖ := rfl

theorem absErrorLoss_nonneg {Y : Type*} [NormedAddCommGroup Y] (y₁ y₂ : Y) :
    0 ≤ absErrorLoss y₁ y₂ := norm_nonneg (y₁ - y₂)

@[simp, grind =]
theorem absErrorLoss_self {Y : Type*} [NormedAddCommGroup Y] (y : Y) :
    absErrorLoss y y = 0 := by simp [absErrorLoss_def]

theorem absErrorLoss_comm {Y : Type*} [NormedAddCommGroup Y] (y₁ y₂ : Y) :
    absErrorLoss y₁ y₂ = absErrorLoss y₂ y₁ := norm_sub_rev y₁ y₂

theorem absErrorLoss_triangle {Y : Type*} [NormedAddCommGroup Y] (y₁ y₂ y₃ : Y) :
    absErrorLoss y₁ y₃ ≤ absErrorLoss y₁ y₂ + absErrorLoss y₂ y₃ :=
  norm_sub_le_norm_sub_add_norm_sub y₁ y₂ y₃

theorem absErrorLoss_eq_zero_iff {Y : Type*} [NormedAddCommGroup Y] (y₁ y₂ : Y) :
    absErrorLoss y₁ y₂ = 0 ↔ y₁ = y₂ := norm_sub_eq_zero_iff

/-- Expected forward supervised risk over a joint measure `q` on `V × P`. -/
noncomputable def expectedForwardRisk {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossP : P → P → ℝ)
    (q : Measure (V × P)) : ℝ :=
  ∫ vp, lossP (G.forwardOp vp.1) vp.2 ∂q

theorem expectedForwardRisk_def {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossP : P → P → ℝ)
    (q : Measure (V × P)) :
    expectedForwardRisk G lossP q = ∫ vp, lossP (G.forwardOp vp.1) vp.2 ∂q := rfl

/-- Expected inverse supervised risk over a joint measure `q` on `V × P`. -/
noncomputable def expectedInverseRisk {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossV : V → V → ℝ)
    (q : Measure (V × P)) : ℝ :=
  ∫ vp, lossV (G.inverseOp vp.2) vp.1 ∂q

theorem expectedInverseRisk_def {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossV : V → V → ℝ)
    (q : Measure (V × P)) :
    expectedInverseRisk G lossV q = ∫ vp, lossV (G.inverseOp vp.2) vp.1 ∂q := rfl

/-- Expected velocity autoencoder reconstruction risk over a joint measure `q` on `V × P`. -/
noncomputable def expectedVelReconRisk {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossV : V → V → ℝ)
    (q : Measure (V × P)) : ℝ :=
  ∫ vp, lossV (G.velAE.reconstruct vp.1) vp.1 ∂q

theorem expectedVelReconRisk_def {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossV : V → V → ℝ)
    (q : Measure (V × P)) :
    expectedVelReconRisk G lossV q = ∫ vp, lossV (G.velAE.reconstruct vp.1) vp.1 ∂q := rfl

/-- Expected waveform autoencoder reconstruction risk over a joint measure `q` on `V × P`. -/
noncomputable def expectedWaveReconRisk {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossP : P → P → ℝ)
    (q : Measure (V × P)) : ℝ :=
  ∫ vp, lossP (G.waveAE.reconstruct vp.2) vp.2 ∂q

theorem expectedWaveReconRisk_def {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossP : P → P → ℝ)
    (q : Measure (V × P)) :
    expectedWaveReconRisk G lossP q = ∫ vp, lossP (G.waveAE.reconstruct vp.2) vp.2 ∂q := rfl

/-- Combined bidirectional supervised risk summing forward and inverse expected risks. -/
noncomputable def expectedJointRisk {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossP : P → P → ℝ)
    (lossV : V → V → ℝ) (q : Measure (V × P)) : ℝ :=
  expectedForwardRisk G lossP q + expectedInverseRisk G lossV q

theorem expectedJointRisk_def {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossP : P → P → ℝ)
    (lossV : V → V → ℝ) (q : Measure (V × P)) :
    expectedJointRisk G lossP lossV q =
      expectedForwardRisk G lossP q + expectedInverseRisk G lossV q := rfl

theorem expectedForwardRisk_nonneg {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossP : P → P → ℝ)
    (hloss : ∀ y₁ y₂, 0 ≤ lossP y₁ y₂) (q : Measure (V × P)) :
    0 ≤ expectedForwardRisk G lossP q :=
  integral_nonneg fun vp ↦ hloss (G.forwardOp vp.1) vp.2

theorem expectedInverseRisk_nonneg {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossV : V → V → ℝ)
    (hloss : ∀ y₁ y₂, 0 ≤ lossV y₁ y₂) (q : Measure (V × P)) :
    0 ≤ expectedInverseRisk G lossV q :=
  integral_nonneg fun vp ↦ hloss (G.inverseOp vp.2) vp.1

theorem expectedVelReconRisk_nonneg {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossV : V → V → ℝ)
    (hloss : ∀ y₁ y₂, 0 ≤ lossV y₁ y₂) (q : Measure (V × P)) :
    0 ≤ expectedVelReconRisk G lossV q :=
  integral_nonneg fun vp ↦ hloss (G.velAE.reconstruct vp.1) vp.1

theorem expectedWaveReconRisk_nonneg {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossP : P → P → ℝ)
    (hloss : ∀ y₁ y₂, 0 ≤ lossP y₁ y₂) (q : Measure (V × P)) :
    0 ≤ expectedWaveReconRisk G lossP q :=
  integral_nonneg fun vp ↦ hloss (G.waveAE.reconstruct vp.2) vp.2

theorem expectedJointRisk_nonneg {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossP : P → P → ℝ)
    (lossV : V → V → ℝ) (hlossP : ∀ y₁ y₂, 0 ≤ lossP y₁ y₂)
    (hlossV : ∀ y₁ y₂, 0 ≤ lossV y₁ y₂) (q : Measure (V × P)) :
    0 ≤ expectedJointRisk G lossP lossV q :=
  add_nonneg (expectedForwardRisk_nonneg G lossP hlossP q)
    (expectedInverseRisk_nonneg G lossV hlossV q)

private lemma integral_loss_eq_zero_iff_ae {Ω Y : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g h : Ω → Y} {loss : Y → Y → ℝ}
    (hnonneg : ∀ y₁ y₂, 0 ≤ loss y₁ y₂) (hzero : ∀ y₁ y₂, loss y₁ y₂ = 0 ↔ y₁ = y₂)
    (hint : Integrable (fun ω ↦ loss (g ω) (h ω)) μ) :
    (∫ ω, loss (g ω) (h ω) ∂μ = 0) ↔ ∀ᵐ ω ∂μ, g ω = h ω := by
  rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun ω ↦ hnonneg (g ω) (h ω)) hint]
  refine ⟨fun h_ae ↦ h_ae.mono fun ω hω ↦ (hzero (g ω) (h ω)).mp hω,
    fun h_ae ↦ h_ae.mono fun ω hω ↦ (hzero (g ω) (h ω)).mpr hω⟩

/-- For an integrable nonnegative loss vanishing only on the diagonal, expected forward risk is
zero if and only if the induced forward operator agrees with the target `q`-almost everywhere. -/
theorem expectedForwardRisk_eq_zero_iff_ae {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossP : P → P → ℝ)
    (hnonneg : ∀ y₁ y₂, 0 ≤ lossP y₁ y₂) (hzero : ∀ y₁ y₂, lossP y₁ y₂ = 0 ↔ y₁ = y₂)
    (q : Measure (V × P))
    (hint : Integrable (fun vp : V × P ↦ lossP (G.forwardOp vp.1) vp.2) q) :
    expectedForwardRisk G lossP q = 0 ↔ ∀ᵐ vp ∂q, G.forwardOp vp.1 = vp.2 :=
  integral_loss_eq_zero_iff_ae hnonneg hzero hint

/-- For an integrable nonnegative loss vanishing only on the diagonal, expected inverse risk is
zero if and only if the induced inverse operator agrees with the target `q`-almost everywhere. -/
theorem expectedInverseRisk_eq_zero_iff_ae {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] (G : LatentTranslationPair V P Vtilde Ptilde) (lossV : V → V → ℝ)
    (hnonneg : ∀ y₁ y₂, 0 ≤ lossV y₁ y₂) (hzero : ∀ y₁ y₂, lossV y₁ y₂ = 0 ↔ y₁ = y₂)
    (q : Measure (V × P))
    (hint : Integrable (fun vp : V × P ↦ lossV (G.inverseOp vp.2) vp.1) q) :
    expectedInverseRisk G lossV q = 0 ↔ ∀ᵐ vp ∂q, G.inverseOp vp.2 = vp.1 :=
  integral_loss_eq_zero_iff_ae hnonneg hzero hint

theorem expectedForwardRisk_squaredError_eq_zero_iff_ae {V P Vtilde Ptilde : Type*}
    [MeasurableSpace V] [MeasurableSpace P] [NormedAddCommGroup P]
    (G : LatentTranslationPair V P Vtilde Ptilde) (q : Measure (V × P))
    (hint : Integrable (fun vp : V × P ↦ squaredErrorLoss (G.forwardOp vp.1) vp.2) q) :
    expectedForwardRisk G squaredErrorLoss q = 0 ↔ ∀ᵐ vp ∂q, G.forwardOp vp.1 = vp.2 :=
  expectedForwardRisk_eq_zero_iff_ae G squaredErrorLoss
    squaredErrorLoss_nonneg squaredErrorLoss_eq_zero_iff q hint

theorem expectedForwardRisk_absError_eq_zero_iff_ae {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] [NormedAddCommGroup P] (G : LatentTranslationPair V P Vtilde Ptilde)
    (q : Measure (V × P))
    (hint : Integrable (fun vp : V × P ↦ absErrorLoss (G.forwardOp vp.1) vp.2) q) :
    expectedForwardRisk G absErrorLoss q = 0 ↔ ∀ᵐ vp ∂q, G.forwardOp vp.1 = vp.2 :=
  expectedForwardRisk_eq_zero_iff_ae G absErrorLoss
    absErrorLoss_nonneg absErrorLoss_eq_zero_iff q hint

theorem expectedInverseRisk_squaredError_eq_zero_iff_ae {V P Vtilde Ptilde : Type*}
    [MeasurableSpace V] [MeasurableSpace P] [NormedAddCommGroup V]
    (G : LatentTranslationPair V P Vtilde Ptilde) (q : Measure (V × P))
    (hint : Integrable (fun vp : V × P ↦ squaredErrorLoss (G.inverseOp vp.2) vp.1) q) :
    expectedInverseRisk G squaredErrorLoss q = 0 ↔ ∀ᵐ vp ∂q, G.inverseOp vp.2 = vp.1 :=
  expectedInverseRisk_eq_zero_iff_ae G squaredErrorLoss
    squaredErrorLoss_nonneg squaredErrorLoss_eq_zero_iff q hint

theorem expectedInverseRisk_absError_eq_zero_iff_ae {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] [NormedAddCommGroup V] (G : LatentTranslationPair V P Vtilde Ptilde)
    (q : Measure (V × P))
    (hint : Integrable (fun vp : V × P ↦ absErrorLoss (G.inverseOp vp.2) vp.1) q) :
    expectedInverseRisk G absErrorLoss q = 0 ↔ ∀ᵐ vp ∂q, G.inverseOp vp.2 = vp.1 :=
  expectedInverseRisk_eq_zero_iff_ae G absErrorLoss
    absErrorLoss_nonneg absErrorLoss_eq_zero_iff q hint

private lemma integral_loss_quasi_triangle_le {Ω Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ f₃ : Ω → Y} {loss : Y → Y → ℝ} (c : ℝ)
    (hnonneg : ∀ y₁ y₂, 0 ≤ loss y₁ y₂)
    (htri : ∀ y₁ y₂ y₃, loss y₁ y₃ ≤ c * loss y₁ y₂ + c * loss y₂ y₃)
    (h₁ : Integrable (fun ω ↦ loss (f₁ ω) (f₂ ω)) μ)
    (h₂ : Integrable (fun ω ↦ loss (f₂ ω) (f₃ ω)) μ) :
    ∫ ω, loss (f₁ ω) (f₃ ω) ∂μ ≤
      c * (∫ ω, loss (f₁ ω) (f₂ ω) ∂μ) + c * (∫ ω, loss (f₂ ω) (f₃ ω) ∂μ) := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h₁.const_mul c) (h₂.const_mul c)]
  exact integral_mono_of_nonneg (ae_of_all μ fun ω ↦ hnonneg _ _)
    ((h₁.const_mul c).add (h₂.const_mul c))
    (ae_of_all μ fun ω ↦ htri (f₁ ω) (f₂ ω) (f₃ ω))

/-- Triangle-inequality bound decomposing forward expected MAE risk via a reference operator `f`. -/
theorem expectedForwardRisk_absError_le {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] [NormedAddCommGroup P] (G : LatentTranslationPair V P Vtilde Ptilde)
    (f : V → P) (q : Measure (V × P))
    (h₁ : Integrable (fun vp : V × P ↦ absErrorLoss (G.forwardOp vp.1) (f vp.1)) q)
    (h₂ : Integrable (fun vp : V × P ↦ absErrorLoss (f vp.1) vp.2) q) :
    expectedForwardRisk G absErrorLoss q ≤
      (∫ vp, absErrorLoss (G.forwardOp vp.1) (f vp.1) ∂q) +
        (∫ vp, absErrorLoss (f vp.1) vp.2 ∂q) := by
  rw [expectedForwardRisk_def]
  simpa only [one_mul] using integral_loss_quasi_triangle_le 1 absErrorLoss_nonneg
    (fun a b d ↦ by simpa only [one_mul] using absErrorLoss_triangle a b d) h₁ h₂

/-- Triangle-inequality bound decomposing inverse expected MAE risk via a reference operator `g`. -/
theorem expectedInverseRisk_absError_le {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] [NormedAddCommGroup V] (G : LatentTranslationPair V P Vtilde Ptilde)
    (g : P → V) (q : Measure (V × P))
    (h₁ : Integrable (fun vp : V × P ↦ absErrorLoss (G.inverseOp vp.2) (g vp.2)) q)
    (h₂ : Integrable (fun vp : V × P ↦ absErrorLoss (g vp.2) vp.1) q) :
    expectedInverseRisk G absErrorLoss q ≤
      (∫ vp, absErrorLoss (G.inverseOp vp.2) (g vp.2) ∂q) +
        (∫ vp, absErrorLoss (g vp.2) vp.1 ∂q) := by
  rw [expectedInverseRisk_def]
  simpa only [one_mul] using integral_loss_quasi_triangle_le 1 absErrorLoss_nonneg
    (fun a b d ↦ by simpa only [one_mul] using absErrorLoss_triangle a b d) h₁ h₂

/-- Quadratic bound decomposing forward expected MSE risk via a reference operator `f`. -/
theorem expectedForwardRisk_squaredError_le {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] [NormedAddCommGroup P] (G : LatentTranslationPair V P Vtilde Ptilde)
    (f : V → P) (q : Measure (V × P))
    (h₁ : Integrable (fun vp : V × P ↦ squaredErrorLoss (G.forwardOp vp.1) (f vp.1)) q)
    (h₂ : Integrable (fun vp : V × P ↦ squaredErrorLoss (f vp.1) vp.2) q) :
    expectedForwardRisk G squaredErrorLoss q ≤
      2 * (∫ vp, squaredErrorLoss (G.forwardOp vp.1) (f vp.1) ∂q) +
        2 * (∫ vp, squaredErrorLoss (f vp.1) vp.2 ∂q) :=
  integral_loss_quasi_triangle_le 2 squaredErrorLoss_nonneg squaredErrorLoss_triangle_sq h₁ h₂

/-- Quadratic bound decomposing inverse expected MSE risk via a reference operator `g`. -/
theorem expectedInverseRisk_squaredError_le {V P Vtilde Ptilde : Type*} [MeasurableSpace V]
    [MeasurableSpace P] [NormedAddCommGroup V] (G : LatentTranslationPair V P Vtilde Ptilde)
    (g : P → V) (q : Measure (V × P))
    (h₁ : Integrable (fun vp : V × P ↦ squaredErrorLoss (G.inverseOp vp.2) (g vp.2)) q)
    (h₂ : Integrable (fun vp : V × P ↦ squaredErrorLoss (g vp.2) vp.1) q) :
    expectedInverseRisk G squaredErrorLoss q ≤
      2 * (∫ vp, squaredErrorLoss (G.inverseOp vp.2) (g vp.2) ∂q) +
        2 * (∫ vp, squaredErrorLoss (g vp.2) vp.1 ∂q) :=
  integral_loss_quasi_triangle_le 2 squaredErrorLoss_nonneg squaredErrorLoss_triangle_sq h₁ h₂

/-! ### Data Normalization and Signed Log-Normalization Homeomorphisms -/

/-- Min-max normalization homeomorphism `x ↦ (x - xmin) / (xmax - xmin)` for `xmin < xmax`. -/
noncomputable def minMaxNormHomeomorph (xmin xmax : ℝ) (h : xmin < xmax) : ℝ ≃ₜ ℝ where
  toFun x := (x - xmin) / (xmax - xmin)
  invFun y := xmin + (xmax - xmin) * y
  left_inv x := by dsimp only; rw [mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne'), add_sub_cancel]
  right_inv y := by
    dsimp only; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr h.ne')]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem minMaxNormHomeomorph_apply (xmin xmax : ℝ) (h : xmin < xmax) (x : ℝ) :
    minMaxNormHomeomorph xmin xmax h x = (x - xmin) / (xmax - xmin) := rfl

@[simp]
theorem minMaxNormHomeomorph_symm_apply (xmin xmax : ℝ) (h : xmin < xmax) (y : ℝ) :
    (minMaxNormHomeomorph xmin xmax h).symm y = xmin + (xmax - xmin) * y := rfl

theorem minMaxNormHomeomorph_mem_Icc {xmin xmax x : ℝ} (h : xmin < xmax)
    (hx : x ∈ Set.Icc xmin xmax) : minMaxNormHomeomorph xmin xmax h x ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < xmax - xmin := sub_pos.mpr h
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le,
    by rw [minMaxNormHomeomorph_apply, div_le_one hpos]; linarith [hx.2]⟩

theorem minMaxNormHomeomorph_symm_mem_Icc {xmin xmax y : ℝ} (h : xmin < xmax)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (minMaxNormHomeomorph xmin xmax h).symm y ∈ Set.Icc xmin xmax := by
  have hpos : 0 ≤ xmax - xmin := sub_nonneg.mpr h.le
  exact ⟨by dsimp; nlinarith [hy.1], by dsimp; nlinarith [hy.2]⟩

/-- Standard-score normalization homeomorphism `x ↦ (x - μ) / σ` for positive scale `σ > 0`. -/
noncomputable def standardScaleHomeomorph (μ σ : ℝ) (hσ : 0 < σ) : ℝ ≃ₜ ℝ where
  toFun x := (x - μ) / σ
  invFun y := μ + σ * y
  left_inv x := by dsimp only; rw [mul_div_cancel₀ _ hσ.ne', add_sub_cancel]
  right_inv y := by dsimp only; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hσ.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem standardScaleHomeomorph_apply (μ σ : ℝ) (hσ : 0 < σ) (x : ℝ) :
    standardScaleHomeomorph μ σ hσ x = (x - μ) / σ := rfl

@[simp]
theorem standardScaleHomeomorph_symm_apply (μ σ : ℝ) (hσ : 0 < σ) (y : ℝ) :
    (standardScaleHomeomorph μ σ hσ).symm y = μ + σ * y := rfl

/-- Signed logarithmic normalization `x ↦ log (1 + |x|) * sign x`. -/
noncomputable def signedLogNorm (x : ℝ) : ℝ := Real.log (1 + |x|) * Real.sign x

theorem signedLogNorm_def (x : ℝ) : signedLogNorm x = Real.log (1 + |x|) * Real.sign x := rfl

/-- Signed exponential denormalization `y ↦ (exp |y| - 1) * sign y`. -/
noncomputable def signedLogDenorm (y : ℝ) : ℝ := (Real.exp |y| - 1) * Real.sign y

theorem signedLogDenorm_def (y : ℝ) : signedLogDenorm y = (Real.exp |y| - 1) * Real.sign y := rfl

@[simp] theorem signedLogNorm_zero : signedLogNorm 0 = 0 := by simp [signedLogNorm_def]
@[simp] theorem signedLogDenorm_zero : signedLogDenorm 0 = 0 := by simp [signedLogDenorm_def]

theorem signedLogNorm_neg (x : ℝ) : signedLogNorm (-x) = -signedLogNorm x := by
  simp only [signedLogNorm_def, abs_neg, Real.sign_neg, mul_neg]

theorem signedLogDenorm_neg (y : ℝ) : signedLogDenorm (-y) = -signedLogDenorm y := by
  simp only [signedLogDenorm_def, abs_neg, Real.sign_neg, mul_neg]

private lemma signedLogDenorm_signedLogNorm_of_pos {x : ℝ} (hx : 0 < x) :
    signedLogDenorm (signedLogNorm x) = x := by
  have h1 : signedLogNorm x = Real.log (1 + x) := by
    rw [signedLogNorm_def, abs_of_pos hx, Real.sign_of_pos hx, mul_one]
  have hpos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  rw [h1, signedLogDenorm_def, abs_of_pos hpos, Real.sign_of_pos hpos, mul_one,
    Real.exp_log (by linarith), add_sub_cancel_left]

/-- Signed exponential denormalization is a left inverse to signed log-normalization on `ℝ`. -/
@[simp]
theorem signedLogDenorm_signedLogNorm (x : ℝ) : signedLogDenorm (signedLogNorm x) = x := by
  obtain hx | rfl | hx := lt_trichotomy x 0
  · rw [← neg_neg x, signedLogNorm_neg, signedLogDenorm_neg,
      signedLogDenorm_signedLogNorm_of_pos (neg_pos.mpr hx)]
  · simp
  · exact signedLogDenorm_signedLogNorm_of_pos hx

private lemma signedLogNorm_signedLogDenorm_of_pos {y : ℝ} (hy : 0 < y) :
    signedLogNorm (signedLogDenorm y) = y := by
  have h1 : signedLogDenorm y = Real.exp y - 1 := by
    rw [signedLogDenorm_def, abs_of_pos hy, Real.sign_of_pos hy, mul_one]
  have hpos : 0 < Real.exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
  rw [h1, signedLogNorm_def, abs_of_pos hpos, Real.sign_of_pos hpos, mul_one,
    add_sub_cancel, Real.log_exp]

/-- Signed log-normalization is a left inverse to signed exponential denormalization on `ℝ`. -/
@[simp]
theorem signedLogNorm_signedLogDenorm (y : ℝ) : signedLogNorm (signedLogDenorm y) = y := by
  obtain hy | rfl | hy := lt_trichotomy y 0
  · rw [← neg_neg y, signedLogDenorm_neg, signedLogNorm_neg,
      signedLogNorm_signedLogDenorm_of_pos (neg_pos.mpr hy)]
  · simp
  · exact signedLogNorm_signedLogDenorm_of_pos hy

private lemma continuous_mul_sign {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) :
    Continuous fun x ↦ g x * Real.sign x := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain hx₀ | rfl | hx₀ := lt_trichotomy x₀ 0
  · refine (hg.neg.continuousAt).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx₀] with x hx
    rw [Real.sign_of_neg hx, mul_neg_one]; rfl
  · rw [ContinuousAt, hg0, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
      (by simpa [hg0] using (hg.continuousAt (x := 0)).norm.tendsto)
    rw [Real.norm_eq_abs, abs_mul]
    obtain h | h | h := Real.sign_apply_eq x <;> rw [h] <;> simp
  · refine hg.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx₀] with x hx
    rw [Real.sign_of_pos hx, mul_one]

/-- Continuity of signed logarithmic normalization `x ↦ Real.log (1 + |x|) * Real.sign x` on `ℝ`. -/
theorem continuous_signedLogNorm : Continuous signedLogNorm :=
  continuous_mul_sign (Continuous.log (by fun_prop) fun x ↦ by linarith [abs_nonneg x])
    (by simp)

/-- Continuity of signed logarithmic unnormalization
`y ↦ (Real.exp |y| - 1) * Real.sign y` on `ℝ`. -/
theorem continuous_signedLogDenorm : Continuous signedLogDenorm :=
  continuous_mul_sign (by fun_prop) (by simp)

/-- Signed logarithmic normalization homeomorphism `ℝ ≃ₜ ℝ`. -/
noncomputable def signedLogNormHomeomorph : ℝ ≃ₜ ℝ where
  toFun := signedLogNorm
  invFun := signedLogDenorm
  left_inv := signedLogDenorm_signedLogNorm
  right_inv := signedLogNorm_signedLogDenorm
  continuous_toFun := continuous_signedLogNorm
  continuous_invFun := continuous_signedLogDenorm

@[simp]
theorem signedLogNormHomeomorph_apply (x : ℝ) :
    signedLogNormHomeomorph x = signedLogNorm x := rfl

@[simp]
theorem signedLogNormHomeomorph_symm_apply (y : ℝ) :
    signedLogNormHomeomorph.symm y = signedLogDenorm y := rfl

end

end Papers.arxiv_2410_11247
