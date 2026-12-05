module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Bo, Shuo Shao, Meixia Tao, "Deep
   Learning Based Superposition Coded Modulation for Hierarchical Semantic Communications over
   Broadcast Channels", arXiv:2401.01564 (v2), https://arxiv.org/abs/2401.01564. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.Conditional

/-!
# Core Definitions for Deep Learning Based Superposition Coded Modulation

Mathematical definitions for the hierarchical semantic broadcast framework of Yufei Bo, Shuo Shao,
and Meixia Tao, *Deep Learning Based Superposition Coded Modulation for Hierarchical Semantic
Communications over Broadcast Channels* (`arXiv:2401.01564v2`).

## Main declarations

- **Hierarchical semantic source and degraded Gaussian broadcast channel** (Section II):
  - `Papers.arxiv_2401_01564.IsHierarchicalMarkovChain`: Markov chain `S₁ → S₂ → X` between
    coarse-grained semantics, fine-grained semantics, and the observable source.
  - `Papers.arxiv_2401_01564.superposeSignal`, `Papers.arxiv_2401_01564.IsValidPAF`,
    `Papers.arxiv_2401_01564.avgTransmitPower`, `Papers.arxiv_2401_01564.channelSNR`,
    `Papers.arxiv_2401_01564.IsDegradedGaussianBroadcast`: superposition-coded constellation
    sequence `Y = √a Y₁ + √(1 - a) Y₂`, power allocation factor `a ∈ (0.5, 1)`, average transmit
    power, and Gaussian degraded broadcast SNR model.
- **Probabilistic modulation factorization** (Section III-A):
  - `Papers.arxiv_2401_01564.factorizedTransitionProb`: elementwise conditionally independent
    constellation transition probability `∏ i, q i (y i)`.
- **LMMSE decorrelator and successive refinement** (Section III-B):
  - `Papers.arxiv_2401_01564.lmmseResidual`: linear decorrelation residual `U₂ - W U₁ - b`.
  - `Papers.arxiv_2401_01564.lmmseOptimalWeight`,
    `Papers.arxiv_2401_01564.lmmseOptimalBias`,
    `Papers.arxiv_2401_01564.optimalRefinement`: global LMMSE weight
    `W* = Cov[U₂, U₁] Var[U₁]⁻¹`, bias `b* = E[U₂] - W* E[U₁]`, and optimal successive refinement
    vector `R* = U₂ - W* U₁ - b*`.
- **Three-stage training loss objectives** (Section III-C):
  - `Papers.arxiv_2401_01564.crossEntropyLoss`, `Papers.arxiv_2401_01564.mseLoss`,
    `Papers.arxiv_2401_01564.stageOneLoss`, `Papers.arxiv_2401_01564.stageTwoLoss`,
    `Papers.arxiv_2401_01564.stageThreeLoss`.

## Source correspondence

- Section II (`scm_journal.tex`): `IsHierarchicalMarkovChain`,
  `superposeSignal`, `IsValidPAF`, `avgTransmitPower`, `channelSNR`, `IsDegradedGaussianBroadcast`.
- Section III-A (`scm_journal.tex`): `factorizedTransitionProb`.
- Section III-B (`scm_journal.tex`): `lmmseResidual`,
  `lmmseOptimalWeight`, `lmmseOptimalBias`, `optimalRefinement`.
- Section III-C (`scm_journal.tex`): `crossEntropyLoss`, `mseLoss`,
  `stageOneLoss`, `stageTwoLoss`, `stageThreeLoss`.
-/

@[expose] public section

open scoped BigOperators ENNReal MatrixOrder
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2401_01564

/-! ### 1. Hierarchical Semantic Source and Superposition Broadcast Channel (Section II) -/

section BroadcastChannel

/-- **Hierarchical semantic Markov chain** `S₁ → S₂ → X`: coarse-grained semantic label `S₁` and
observable source `X` are conditionally independent given fine-grained semantic label `S₂` under
probability measure `μ`. -/
def IsHierarchicalMarkovChain {Ω α₁ α₂ β : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S₁ : Ω → α₁) (S₂ : Ω → α₂) (X : Ω → β)
    (hS₂ : Measurable S₂) : Prop :=
  ProbabilityTheory.CondIndepFun
    (MeasurableSpace.comap S₂ inferInstance) hS₂.comap_le S₁ X μ

/-- Definitional unfolding of `IsHierarchicalMarkovChain`. -/
theorem isHierarchicalMarkovChain_def {Ω α₁ α₂ β : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S₁ : Ω → α₁) (S₂ : Ω → α₂) (X : Ω → β)
    (hS₂ : Measurable S₂) :
    IsHierarchicalMarkovChain μ S₁ S₂ X hS₂ ↔
      ProbabilityTheory.CondIndepFun
        (MeasurableSpace.comap S₂ inferInstance) hS₂.comap_le S₁ X μ :=
  Iff.rfl

/-- **Superposition-coded constellation sequence**: `Y = √a Y₁ + √(1 - a) Y₂ ∈ ℂⁿ` combining the
inner constellation sequence `Y₁` and outer constellation sequence `Y₂` with power allocation
factor `a`. -/
noncomputable def superposeSignal {n : ℕ} (a : ℝ)
    (Y₁ Y₂ : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  Real.sqrt a • Y₁ + Real.sqrt (1 - a) • Y₂

/-- Definitional unfolding of `superposeSignal`. -/
theorem superposeSignal_def {n : ℕ} (a : ℝ) (Y₁ Y₂ : EuclideanSpace ℂ (Fin n)) :
    superposeSignal a Y₁ Y₂ = Real.sqrt a • Y₁ + Real.sqrt (1 - a) • Y₂ := rfl

/-- Coordinatewise evaluation of `superposeSignal`. -/
@[simp, grind =]
theorem superposeSignal_apply {n : ℕ} (a : ℝ) (Y₁ Y₂ : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    superposeSignal a Y₁ Y₂ i = Real.sqrt a * Y₁ i + Real.sqrt (1 - a) * Y₂ i := by
  simp [superposeSignal_def, Complex.real_smul]

/-- **Valid power allocation factor (PAF)** `a ∈ (0.5, 1)` ensuring that the inner constellation
carries strictly more power than the outer constellation. -/
def IsValidPAF (a : ℝ) : Prop :=
  1 / 2 < a ∧ a < 1

/-- Definitional characterization of `IsValidPAF`. -/
@[simp, grind =]
theorem isValidPAF_iff (a : ℝ) : IsValidPAF a ↔ 1 / 2 < a ∧ a < 1 := Iff.rfl

/-- Positivity of a valid power allocation factor `a`. -/
theorem IsValidPAF.pos {a : ℝ} (ha : IsValidPAF a) : 0 < a := by
  linarith [ha.1]

/-- Positivity of `1 - a` for a valid power allocation factor `a`. -/
theorem IsValidPAF.one_sub_pos {a : ℝ} (ha : IsValidPAF a) : 0 < 1 - a := by
  linarith [ha.2]

/-- **Average transmit power per channel use** `‖Y‖² / n` of an `n`-symbol complex sequence `Y`. -/
noncomputable def avgTransmitPower (n : ℕ) (Y : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ‖Y‖ ^ 2 / (n : ℝ)

/-- Definitional unfolding of `avgTransmitPower`. -/
theorem avgTransmitPower_def (n : ℕ) (Y : EuclideanSpace ℂ (Fin n)) :
    avgTransmitPower n Y = ‖Y‖ ^ 2 / (n : ℝ) := rfl

/-- Average transmit power is always nonnegative. -/
theorem avgTransmitPower_nonneg (n : ℕ) (Y : EuclideanSpace ℂ (Fin n)) :
    0 ≤ avgTransmitPower n Y := by
  rw [avgTransmitPower_def]
  positivity

/-- **Channel signal-to-noise ratio (SNR)** `P / σ²` for transmit power `P` and noise variance
`σ²`. -/
noncomputable def channelSNR (P σ : ℝ) : ℝ :=
  P / σ ^ 2

/-- Definitional unfolding of `channelSNR`. -/
theorem channelSNR_def (P σ : ℝ) : channelSNR P σ = P / σ ^ 2 := rfl

/-- Channel SNR is nonnegative whenever `0 ≤ P`. -/
theorem channelSNR_nonneg {P : ℝ} (hP : 0 ≤ P) (σ : ℝ) : 0 ≤ channelSNR P σ := by
  rw [channelSNR_def]
  positivity

/-- **Degraded two-user AWGN broadcast channel noise ordering**: Receiver 2 has strictly smaller
positive noise standard deviation than Receiver 1 (`0 < σ₂ < σ₁`). -/
def IsDegradedGaussianBroadcast (σ₁ σ₂ : ℝ) : Prop :=
  0 < σ₂ ∧ σ₂ < σ₁

/-- Definitional characterization of `IsDegradedGaussianBroadcast`. -/
@[simp, grind =]
theorem isDegradedGaussianBroadcast_iff (σ₁ σ₂ : ℝ) :
    IsDegradedGaussianBroadcast σ₁ σ₂ ↔ 0 < σ₂ ∧ σ₂ < σ₁ := Iff.rfl

end BroadcastChannel

/-! ### 2. Elementwise Conditionally Independent Modulation Factorization (Section III-A) -/

section ModulationFactorization

/-- **Factorized constellation transition probability** `∏ i, q i (y i)` under elementwise
conditional independence across `n` channel uses. -/
def factorizedTransitionProb {n : ℕ} {α : Type*} (q : Fin n → α → ℝ) (y : Fin n → α) : ℝ :=
  ∏ i : Fin n, q i (y i)

/-- Definitional unfolding of `factorizedTransitionProb`. -/
theorem factorizedTransitionProb_def {n : ℕ} {α : Type*} (q : Fin n → α → ℝ) (y : Fin n → α) :
    factorizedTransitionProb q y = ∏ i : Fin n, q i (y i) := rfl

/-- Nonnegativity of `factorizedTransitionProb` when each per-symbol distribution is
nonnegative. -/
theorem factorizedTransitionProb_nonneg {n : ℕ} {α : Type*} {q : Fin n → α → ℝ}
    (hq : ∀ i x, 0 ≤ q i x) (y : Fin n → α) :
    0 ≤ factorizedTransitionProb q y :=
  Finset.prod_nonneg fun i _ ↦ hq i (y i)

/-- Normalization of `factorizedTransitionProb`: if each per-symbol distribution sums to `1` over
constellation `α`, then the product distribution sums to `1` over `Fin n → α`. -/
theorem sum_factorizedTransitionProb_eq_one {n : ℕ} {α : Type*} [Fintype α]
    {q : Fin n → α → ℝ} (hq : ∀ i, ∑ x : α, q i x = 1) :
    ∑ y : Fin n → α, factorizedTransitionProb q y = 1 := by
  simp only [factorizedTransitionProb_def]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ hq i

end ModulationFactorization

/-! ### 3. LMMSE Decorrelator and Successive Refinement Vector (Section III-B) -/

section LMMSEDefs

variable {Ω : Type*}

/-- **Linear decorrelation residual (successive refinement vector)**
`R(W, b) = U₂ - W U₁ - b` obtained by subtracting the affine prediction `W U₁ + b` of the
enhanced encoded feature vector `U₂` from `U₁`. -/
noncomputable def lmmseResidual {d₁ d₂ : ℕ}
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin d₂))
    (U₁ : Ω → EuclideanSpace ℝ (Fin d₁)) (U₂ : Ω → EuclideanSpace ℝ (Fin d₂))
    (ω : Ω) : EuclideanSpace ℝ (Fin d₂) :=
  U₂ ω - W.toEuclideanLin (U₁ ω) - b

/-- Definitional unfolding of `lmmseResidual`. -/
theorem lmmseResidual_def {d₁ d₂ : ℕ}
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin d₂))
    (U₁ : Ω → EuclideanSpace ℝ (Fin d₁)) (U₂ : Ω → EuclideanSpace ℝ (Fin d₂))
    (ω : Ω) :
    lmmseResidual W b U₁ U₂ ω = U₂ ω - W.toEuclideanLin (U₁ ω) - b := rfl

/-- Coordinatewise evaluation of `lmmseResidual`. -/
@[simp, grind =]
theorem lmmseResidual_apply {d₁ d₂ : ℕ}
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin d₂))
    (U₁ : Ω → EuclideanSpace ℝ (Fin d₁)) (U₂ : Ω → EuclideanSpace ℝ (Fin d₂))
    (ω : Ω) (i : Fin d₂) :
    lmmseResidual W b U₁ U₂ ω i = U₂ ω i - (∑ j : Fin d₁, W i j * U₁ ω j) - b i := by
  simp [lmmseResidual_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

variable [MeasurableSpace Ω]

/-- Square-integrability of `lmmseResidual W b U₁ U₂` when `U₁` and `U₂` are square-integrable
under a finite measure `μ`. -/
theorem memLp_lmmseResidual {d₁ d₂ : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin d₂))
    {U₁ : Ω → EuclideanSpace ℝ (Fin d₁)} {U₂ : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU₁ : MemLp U₁ 2 μ) (hU₂ : MemLp U₂ 2 μ) :
    MemLp (lmmseResidual W b U₁ U₂) 2 μ := by
  have hlin : MemLp (fun ω ↦ W.toEuclideanLin (U₁ ω)) 2 μ :=
    W.toEuclideanLin.toContinuousLinearMap.comp_memLp' hU₁
  exact (hU₂.sub hlin).sub (memLp_const b)

/-- **Optimal LMMSE weight matrix** `W* = Cov[U₂, U₁] Var[U₁]⁻¹`. -/
noncomputable def lmmseOptimalWeight {d₁ d₂ : ℕ} (μ : Measure Ω)
    (U₁ : Ω → EuclideanSpace ℝ (Fin d₁)) (U₂ : Ω → EuclideanSpace ℝ (Fin d₂)) :
    Matrix (Fin d₂) (Fin d₁) ℝ :=
  ProbabilityTheory.crossCovMatrix μ U₂ U₁ * (ProbabilityTheory.crossCovMatrix μ U₁ U₁)⁻¹

/-- Definitional unfolding of `lmmseOptimalWeight`. -/
theorem lmmseOptimalWeight_def {d₁ d₂ : ℕ} (μ : Measure Ω)
    (U₁ : Ω → EuclideanSpace ℝ (Fin d₁)) (U₂ : Ω → EuclideanSpace ℝ (Fin d₂)) :
    lmmseOptimalWeight μ U₁ U₂ =
      ProbabilityTheory.crossCovMatrix μ U₂ U₁ *
        (ProbabilityTheory.crossCovMatrix μ U₁ U₁)⁻¹ := rfl

/-- **Optimal LMMSE bias vector** `b* = E[U₂] - W* E[U₁]`. -/
noncomputable def lmmseOptimalBias {d₁ d₂ : ℕ} (μ : Measure Ω)
    (U₁ : Ω → EuclideanSpace ℝ (Fin d₁)) (U₂ : Ω → EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin d₂) :=
  (∫ ω, U₂ ω ∂μ) - (lmmseOptimalWeight μ U₁ U₂).toEuclideanLin (∫ ω, U₁ ω ∂μ)

/-- Definitional unfolding of `lmmseOptimalBias`. -/
theorem lmmseOptimalBias_def {d₁ d₂ : ℕ} (μ : Measure Ω)
    (U₁ : Ω → EuclideanSpace ℝ (Fin d₁)) (U₂ : Ω → EuclideanSpace ℝ (Fin d₂)) :
    lmmseOptimalBias μ U₁ U₂ =
      (∫ ω, U₂ ω ∂μ) - (lmmseOptimalWeight μ U₁ U₂).toEuclideanLin (∫ ω, U₁ ω ∂μ) := rfl

/-- **Optimal LMMSE successive refinement vector** `R* = U₂ - W* U₁ - b*`. -/
noncomputable def optimalRefinement {d₁ d₂ : ℕ} (μ : Measure Ω)
    (U₁ : Ω → EuclideanSpace ℝ (Fin d₁)) (U₂ : Ω → EuclideanSpace ℝ (Fin d₂))
    (ω : Ω) : EuclideanSpace ℝ (Fin d₂) :=
  lmmseResidual (lmmseOptimalWeight μ U₁ U₂) (lmmseOptimalBias μ U₁ U₂) U₁ U₂ ω

/-- Definitional unfolding of `optimalRefinement`. -/
theorem optimalRefinement_def {d₁ d₂ : ℕ} (μ : Measure Ω)
    (U₁ : Ω → EuclideanSpace ℝ (Fin d₁)) (U₂ : Ω → EuclideanSpace ℝ (Fin d₂))
    (ω : Ω) :
    optimalRefinement μ U₁ U₂ ω =
      lmmseResidual (lmmseOptimalWeight μ U₁ U₂) (lmmseOptimalBias μ U₁ U₂) U₁ U₂ ω := rfl

end LMMSEDefs

/-! ### 4. Three-Stage Training Loss Objectives (Section III-C) -/

section TrainingLosses

/-- **Classification cross-entropy loss** `-log (p s)` for true class `s` and predicted class
probability vector `p`. -/
noncomputable def crossEntropyLoss {ι : Type*} (s : ι) (p : ι → ℝ) : ℝ :=
  -Real.log (p s)

/-- Definitional unfolding of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {ι : Type*} (s : ι) (p : ι → ℝ) :
    crossEntropyLoss s p = -Real.log (p s) := rfl

/-- Nonnegativity of `crossEntropyLoss` for valid predicted probabilities `p s ∈ (0, 1]`. -/
theorem crossEntropyLoss_nonneg {ι : Type*} {s : ι} {p : ι → ℝ}
    (hpos : 0 < p s) (hle : p s ≤ 1) :
    0 ≤ crossEntropyLoss s p := by
  rw [crossEntropyLoss_def, Left.nonneg_neg_iff]
  exact Real.log_nonpos hpos.le hle

/-- **Image recovery mean-squared error (MSE) distortion** `‖x - xHat‖² / k`. -/
noncomputable def mseLoss (k : ℕ) (x xHat : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ‖x - xHat‖ ^ 2 / (k : ℝ)

/-- Definitional unfolding of `mseLoss`. -/
theorem mseLoss_def (k : ℕ) (x xHat : EuclideanSpace ℝ (Fin k)) :
    mseLoss k x xHat = ‖x - xHat‖ ^ 2 / (k : ℝ) := rfl

/-- Nonnegativity of `mseLoss`. -/
theorem mseLoss_nonneg (k : ℕ) (x xHat : EuclideanSpace ℝ (Fin k)) :
    0 ≤ mseLoss k x xHat := by
  rw [mseLoss_def]
  positivity

/-- **Stage 1 training loss** `L₁ = CE(S₁, Ŝ₁) + λ₁ · MSE(X, X̂₁)`. -/
noncomputable def stageOneLoss {ι₁ : Type*} (k : ℕ) (lam₁ : ℝ)
    (s₁ : ι₁) (p₁ : ι₁ → ℝ) (x xHat₁ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  crossEntropyLoss s₁ p₁ + lam₁ * mseLoss k x xHat₁

/-- Definitional unfolding of `stageOneLoss`. -/
theorem stageOneLoss_def {ι₁ : Type*} (k : ℕ) (lam₁ : ℝ)
    (s₁ : ι₁) (p₁ : ι₁ → ℝ) (x xHat₁ : EuclideanSpace ℝ (Fin k)) :
    stageOneLoss k lam₁ s₁ p₁ x xHat₁ =
      crossEntropyLoss s₁ p₁ + lam₁ * mseLoss k x xHat₁ := rfl

/-- **Stage 2 training loss** `L₂ = CE(S₂, Ŝ₂) + λ₂ · MSE(X, X̂₂) + λ₃ · ‖R‖₂²`. -/
noncomputable def stageTwoLoss {ι₂ : Type*} (k d : ℕ) (lam₂ lam₃ : ℝ)
    (s₂ : ι₂) (p₂ : ι₂ → ℝ) (x xHat₂ : EuclideanSpace ℝ (Fin k))
    (R : EuclideanSpace ℝ (Fin d)) : ℝ :=
  crossEntropyLoss s₂ p₂ + lam₂ * mseLoss k x xHat₂ + lam₃ * ‖R‖ ^ 2

/-- Definitional unfolding of `stageTwoLoss`. -/
theorem stageTwoLoss_def {ι₂ : Type*} (k d : ℕ) (lam₂ lam₃ : ℝ)
    (s₂ : ι₂) (p₂ : ι₂ → ℝ) (x xHat₂ : EuclideanSpace ℝ (Fin k))
    (R : EuclideanSpace ℝ (Fin d)) :
    stageTwoLoss k d lam₂ lam₃ s₂ p₂ x xHat₂ R =
      crossEntropyLoss s₂ p₂ + lam₂ * mseLoss k x xHat₂ + lam₃ * ‖R‖ ^ 2 := rfl

/-- **Stage 3 fine-tuning loss** `L₃ = L₁ + β · L₂`. -/
def stageThreeLoss (beta L₁ L₂ : ℝ) : ℝ :=
  L₁ + beta * L₂

/-- Definitional unfolding of `stageThreeLoss`. -/
theorem stageThreeLoss_def (beta L₁ L₂ : ℝ) :
    stageThreeLoss beta L₁ L₂ = L₁ + beta * L₂ := rfl

/-- Nonnegativity of `stageThreeLoss` when `0 ≤ L₁`, `0 ≤ L₂`, and `0 ≤ beta`. -/
theorem stageThreeLoss_nonneg {beta L₁ L₂ : ℝ} (hbeta : 0 ≤ beta) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    0 ≤ stageThreeLoss beta L₁ L₂ := by
  rw [stageThreeLoss_def]
  positivity

end TrainingLosses

end Papers.arxiv_2401_01564
