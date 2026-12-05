module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Probability Tools for
   Sequential Random Projection", arXiv:2402.14026, https://arxiv.org/abs/2402.14026. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Probability.Process.Stopping

/-!
# Definitions for Sequential Random Projection

This module defines the probabilistic formalism, good concentration events, stopping times,
stopped difference processes, exponential supermartingales, matrix-vector projection notation,
and sequential dependence models for `arXiv:2402.14026` (*Probability Tools for Sequential Random
Projection*, Yingru Li).

## Main declarations

- `Papers.arxiv_2402_14026.IsAdaptedFrom`: adaptation of a discrete-time process on `{t ≥ t₀}`.
- `Papers.arxiv_2402_14026.IsSubgaussianScalar`,
  `Papers.arxiv_2402_14026.IsCondSubgaussianScalar`,
  `Papers.arxiv_2402_14026.IsSubgaussianVector`,
  `Papers.arxiv_2402_14026.IsCondSubgaussianVector`: unconditional and filtration-conditional
  `σ`-sub-Gaussianity for scalar and inner-product-space processes.
- `Papers.arxiv_2402_14026.IsAlmostSureUnitNorm`,
  `Papers.arxiv_2402_14026.IsSquareBoundedFrom`: almost-sure unit norm and square-boundedness.
- `Papers.arxiv_2402_14026.projSum`, `Papers.arxiv_2402_14026.sqSum`,
  `Papers.arxiv_2402_14026.centeredProjSq`: sequential random projection sum, cumulative
  squared scalar norm, and centered squared projection norm `Y_t`.
- `Papers.arxiv_2402_14026.goodEvent`, `Papers.arxiv_2402_14026.firstViolationNat`,
  `Papers.arxiv_2402_14026.firstViolation`: relative-error concentration event `E_t(ε)` and
  first-violation stopping time `τ(ε)`.
- `Papers.arxiv_2402_14026.stoppedDiff`, `Papers.arxiv_2402_14026.stoppedSum`,
  `Papers.arxiv_2402_14026.stoppedVarStepSq`, `Papers.arxiv_2402_14026.stoppedVarSumSq`,
  `Papers.arxiv_2402_14026.stoppedVarNorm`,
  `Papers.arxiv_2402_14026.stoppedExpMartingale`: stopped increment process `X_t^τ`, cumulative
  martingale `A_t^τ`, predictable quadratic bound `(B_t^τ)^2`, and exponential supermartingale
  `M_t^τ(λ)`.
- `Papers.arxiv_2402_14026.projMatrix`, `Papers.arxiv_2402_14026.dataVec`: matrix-vector
  representation `Π_t` and `x_t`.
- `Papers.arxiv_2402_14026.seqDecisionFiltration`,
  `Papers.arxiv_2402_14026.measurable_seqDecisionFiltration_proj`,
  `Papers.arxiv_2402_14026.measurable_seqDecisionFiltration_decision`: generated filtration
  for sequentially adaptive decisions.

## Source correspondence

Corresponds to `arXiv:2402.14026`:
- `sections/intro.tex:6-51`:
  `seqDecisionFiltration`, `measurable_seqDecisionFiltration_proj`,
  `measurable_seqDecisionFiltration_decision`.
- `sections/tools.tex:6-8` (Definition: Adapted process): `IsAdaptedFrom`.
- `sections/tools.tex:9-24`: `IsSubgaussianScalar`,
  `IsCondSubgaussianScalar`, `IsSubgaussianVector`, `IsCondSubgaussianVector`.
- `sections/tools.tex:28-31`: `IsAlmostSureUnitNorm`.
- `sections/tools.tex:51-54`: `IsSquareBoundedFrom`.
- `sections/tools.tex:79-89`: `projMatrix`, `dataVec`.
- `sections/proofs.tex:4` (`Y_t`, `S_t`): `projSum`, `sqSum`, `centeredProjSq`.
- `sections/proofs.tex:28-48`:
  `goodEvent`, `firstViolationNat`, `firstViolation`.
- `sections/proofs.tex:51-71`:
  `stoppedDiff`, `stoppedSum`, `stoppedVarStepSq`, `stoppedVarSumSq`, `stoppedVarNorm`,
  `stoppedExpMartingale`.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2402_14026

/-! ### 1. Probabilistic Formalism (`sections/tools.tex`) -/

section Formalism

/-- A stochastic process `(X_t)_{t ≥ t₀}` is adapted to `(ℱ_t)_{t ≥ t₀}` if each `X_t` (`t ≥ t₀`)
is strongly `ℱ_t`-measurable. -/
def IsAdaptedFrom {Ω β : Type*} {m₀ : MeasurableSpace Ω} [TopologicalSpace β]
    (ℱ : Filtration ℕ m₀) (t₀ : ℕ) (X : ℕ → Ω → β) : Prop :=
  ∀ t ≥ t₀, StronglyMeasurable[ℱ t] (X t)

/-- Unfolding of `IsAdaptedFrom`. -/
theorem isAdaptedFrom_def {Ω β : Type*} {m₀ : MeasurableSpace Ω} [TopologicalSpace β]
    (ℱ : Filtration ℕ m₀) (t₀ : ℕ) (X : ℕ → Ω → β) :
    IsAdaptedFrom ℱ t₀ X ↔ ∀ t ≥ t₀, StronglyMeasurable[ℱ t] (X t) :=
  Iff.rfl

/-- At `t₀ = 0`, `IsAdaptedFrom` coincides with `MeasureTheory.StronglyAdapted`. -/
@[simp]
theorem isAdaptedFrom_zero_iff {Ω β : Type*} {m₀ : MeasurableSpace Ω} [TopologicalSpace β]
    (ℱ : Filtration ℕ m₀) (X : ℕ → Ω → β) :
    IsAdaptedFrom ℱ 0 X ↔ StronglyAdapted ℱ X :=
  ⟨fun h t ↦ h t (Nat.zero_le t), fun h t _ ↦ h t⟩

/-- A real random variable `X` is `σ`-sub-Gaussian (`0 ≤ σ`) under `P` if `X` is
`σ ^ 2`-sub-Gaussian in the sense of `ProbabilityTheory.HasSubgaussianMGF`. -/
def IsSubgaussianScalar {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (σ : ℝ) (P : Measure Ω) : Prop :=
  0 ≤ σ ∧ HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ P

/-- Unfolding of `IsSubgaussianScalar`. -/
theorem isSubgaussianScalar_iff {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (σ : ℝ) (P : Measure Ω) :
    IsSubgaussianScalar X σ P ↔
      0 ≤ σ ∧ (∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * X ω)) P) ∧
        ∀ lam : ℝ, ∫ ω, Real.exp (lam * X ω) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2) := by
  constructor
  · rintro ⟨hσ, hmgf⟩
    refine ⟨hσ, hmgf.integrable_exp_mul, fun lam ↦ ?_⟩
    have h := hmgf.mgf_le lam
    dsimp only [mgf] at h
    convert h using 2
    change lam ^ 2 * σ ^ 2 / 2 = σ ^ 2 * lam ^ 2 / 2
    ring
  · rintro ⟨hσ, hint, hle⟩
    refine ⟨hσ, ⟨hint, fun lam ↦ ?_⟩⟩
    dsimp only [mgf]
    convert hle lam using 2
    change σ ^ 2 * lam ^ 2 / 2 = lam ^ 2 * σ ^ 2 / 2
    ring

/-- A real process `(X_t)_{t ≥ 1}` is conditionally `σ`-sub-Gaussian with respect to `(ℱ_t)_{t ≥ 0}`
and `(ℱ_t)_{t ≥ 0}`-adapted `(σ_t)_{t ≥ 0}` if `X_t` is `ℱ_t`-measurable, `0 ≤ σ_t`,
`exp(λ X_t)` is integrable, and `P[exp(λ X_t) | ℱ_{t-1}] ≤ᵐ[P] exp(λ^2 σ_{t-1}^2 / 2)` for all
`t ≥ 1` and `λ ∈ ℝ`. -/
def IsCondSubgaussianScalar {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (X : ℕ → Ω → ℝ) (σ : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsAdaptedFrom ℱ 1 X ∧
  StronglyAdapted ℱ σ ∧
  (∀ t ω, 0 ≤ σ t ω) ∧
  (∀ t ≥ 1, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * X t ω)) P) ∧
  ∀ t ≥ 1, ∀ lam : ℝ,
    P[fun ω ↦ Real.exp (lam * X t ω) | ℱ (t - 1)] ≤ᵐ[P]
      fun ω ↦ Real.exp (lam ^ 2 * (σ (t - 1) ω) ^ 2 / 2)

/-- Unfolding of `IsCondSubgaussianScalar`. -/
theorem isCondSubgaussianScalar_def {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (X : ℕ → Ω → ℝ) (σ : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsCondSubgaussianScalar ℱ X σ P ↔
      IsAdaptedFrom ℱ 1 X ∧
      StronglyAdapted ℱ σ ∧
      (∀ t ω, 0 ≤ σ t ω) ∧
      (∀ t ≥ 1, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * X t ω)) P) ∧
      ∀ t ≥ 1, ∀ lam : ℝ,
        P[fun ω ↦ Real.exp (lam * X t ω) | ℱ (t - 1)] ≤ᵐ[P]
          fun ω ↦ Real.exp (lam ^ 2 * (σ (t - 1) ω) ^ 2 / 2) :=
  Iff.rfl

/-- A vector random variable `Z : Ω → E` in a real inner product space is `σ`-sub-Gaussian
(`0 ≤ σ`) if `⟪v, Z⟫_ℝ` is `σ`-sub-Gaussian for every unit vector `v ∈ Metric.sphere (0 : E) 1`. -/
def IsSubgaussianVector {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z : Ω → E) (σ : ℝ) (P : Measure Ω) : Prop :=
  0 ≤ σ ∧ ∀ v ∈ Metric.sphere (0 : E) 1, IsSubgaussianScalar (fun ω ↦ inner ℝ v (Z ω)) σ P

/-- Unfolding of `IsSubgaussianVector`. -/
theorem isSubgaussianVector_def {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z : Ω → E) (σ : ℝ) (P : Measure Ω) :
    IsSubgaussianVector Z σ P ↔
      0 ≤ σ ∧ ∀ v ∈ Metric.sphere (0 : E) 1,
        IsSubgaussianScalar (fun ω ↦ inner ℝ v (Z ω)) σ P :=
  Iff.rfl

/-- A vector process `(Z_t)_{t ≥ 1}` in a real inner product space `E` is conditionally
`σ`-sub-Gaussian (`0 ≤ σ`) with respect to `(ℱ_t)_{t ≥ 0}` if it is adapted on `{t ≥ 1}` and every
unit projection `(⟪v, Z_t⟫_ℝ)_{t ≥ 1}` (`v ∈ Metric.sphere (0 : E) 1`) is conditionally
`σ`-sub-Gaussian. -/
def IsCondSubgaussianVector {Ω E : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℱ : Filtration ℕ m₀) (Z : ℕ → Ω → E) (σ : ℝ) (P : Measure Ω) : Prop :=
  0 ≤ σ ∧
  IsAdaptedFrom ℱ 1 Z ∧
  ∀ v ∈ Metric.sphere (0 : E) 1,
    IsCondSubgaussianScalar ℱ (fun t ω ↦ inner ℝ v (Z t ω)) (fun _ _ ↦ σ) P

/-- Unfolding of `IsCondSubgaussianVector`. -/
theorem isCondSubgaussianVector_def {Ω E : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℱ : Filtration ℕ m₀) (Z : ℕ → Ω → E) (σ : ℝ) (P : Measure Ω) :
    IsCondSubgaussianVector ℱ Z σ P ↔
      0 ≤ σ ∧
      IsAdaptedFrom ℱ 1 Z ∧
      ∀ v ∈ Metric.sphere (0 : E) 1,
        IsCondSubgaussianScalar ℱ (fun t ω ↦ inner ℝ v (Z t ω)) (fun _ _ ↦ σ) P :=
  Iff.rfl

/-- A random vector `X` is almost surely unit-norm under `P` if `‖X ω‖ = 1` for `P`-almost every
`ω`. -/
def IsAlmostSureUnitNorm {Ω E : Type*} [MeasurableSpace Ω] [Norm E]
    (X : Ω → E) (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, ‖X ω‖ = 1

/-- Unfolding of `IsAlmostSureUnitNorm`. -/
theorem isAlmostSureUnitNorm_def {Ω E : Type*} [MeasurableSpace Ω] [Norm E]
    (X : Ω → E) (P : Measure Ω) :
    IsAlmostSureUnitNorm X P ↔ ∀ᵐ ω ∂P, ‖X ω‖ = 1 :=
  Iff.rfl

/-- A real stochastic process `(X_t)_{t ≥ t₀}` is `c`-square-bounded under `P` if
`(X t ω) ^ 2 ≤ c` almost surely for all `t ≥ t₀`. -/
def IsSquareBoundedFrom {Ω : Type*} [MeasurableSpace Ω]
    (t₀ : ℕ) (X : ℕ → Ω → ℝ) (c : ℝ) (P : Measure Ω) : Prop :=
  ∀ t ≥ t₀, ∀ᵐ ω ∂P, (X t ω) ^ 2 ≤ c

/-- Unfolding of `IsSquareBoundedFrom`. -/
theorem isSquareBoundedFrom_def {Ω : Type*} [MeasurableSpace Ω]
    (t₀ : ℕ) (X : ℕ → Ω → ℝ) (c : ℝ) (P : Measure Ω) :
    IsSquareBoundedFrom t₀ X c P ↔ ∀ t ≥ t₀, ∀ᵐ ω ∂P, (X t ω) ^ 2 ≤ c :=
  Iff.rfl

end Formalism

/-! ### 2. Partial Sums, Good Events, Stopping Time & Stopped Process (`sections/proofs.tex`) -/

section StoppedProcess

/-- Sequential random projection sum `∑_{i=0}^t x_i z_i`. -/
def projSum {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (t : ℕ) (ω : Ω) : E :=
  ∑ i ∈ Finset.range (t + 1), x i ω • z i ω

/-- Evaluation lemma for `projSum`. -/
theorem projSum_def {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    projSum x z t ω = ∑ i ∈ Finset.range (t + 1), x i ω • z i ω :=
  rfl

@[simp]
theorem projSum_zero {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ω : Ω) :
    projSum x z 0 ω = x 0 ω • z 0 ω := by
  simp [projSum]

@[simp]
theorem projSum_succ {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    projSum x z (t + 1) ω = projSum x z t ω + x (t + 1) ω • z (t + 1) ω := by
  simp [projSum, Finset.sum_range_succ]

/-- Cumulative squared scalar norm `S_t = ∑_{i=0}^t x_i^2`. -/
def sqSum {Ω : Type*} (x : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (t + 1), (x i ω) ^ 2

/-- Evaluation lemma for `sqSum`. -/
theorem sqSum_def {Ω : Type*} (x : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    sqSum x t ω = ∑ i ∈ Finset.range (t + 1), (x i ω) ^ 2 :=
  rfl

@[simp]
theorem sqSum_zero {Ω : Type*} (x : ℕ → Ω → ℝ) (ω : Ω) :
    sqSum x 0 ω = (x 0 ω) ^ 2 := by
  simp [sqSum]

@[simp]
theorem sqSum_succ {Ω : Type*} (x : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    sqSum x (t + 1) ω = sqSum x t ω + (x (t + 1) ω) ^ 2 := by
  simp [sqSum, Finset.sum_range_succ]

theorem sqSum_nonneg {Ω : Type*} (x : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ sqSum x t ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sqSum_mono {Ω : Type*} (x : ℕ → Ω → ℝ) {s t : ℕ} (hst : s ≤ t) (ω : Ω) :
    sqSum x s ω ≤ sqSum x t ω := by
  induction hst with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (by simp [sq_nonneg])

theorem sqSum_zero_le {Ω : Type*} (x : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    (x 0 ω) ^ 2 ≤ sqSum x t ω := by
  simpa using sqSum_mono x (Nat.zero_le t) ω

/-- Centered squared norm process `Y_t = ‖∑_{i=0}^t x_i z_i‖^2 - ∑_{i=0}^t x_i^2`. -/
noncomputable def centeredProjSq {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (t : ℕ) (ω : Ω) : ℝ :=
  ‖projSum x z t ω‖ ^ 2 - sqSum x t ω

/-- Evaluation lemma for `centeredProjSq`. -/
theorem centeredProjSq_def {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    centeredProjSq x z t ω = ‖projSum x z t ω‖ ^ 2 - sqSum x t ω :=
  rfl

@[simp]
theorem centeredProjSq_zero {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ω : Ω) :
    centeredProjSq x z 0 ω = (x 0 ω) ^ 2 * (‖z 0 ω‖ ^ 2 - 1) := by
  rw [centeredProjSq_def, projSum_zero, sqSum_zero, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

/-- Relative-error concentration good event `E_t(ε)` at time `t`. -/
def goodEvent {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (t : ℕ) : Set Ω :=
  {ω | (1 - ε) * sqSum x t ω ≤ ‖projSum x z t ω‖ ^ 2 ∧
       ‖projSum x z t ω‖ ^ 2 ≤ (1 + ε) * sqSum x t ω}

@[simp]
theorem mem_goodEvent_iff {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (t : ℕ) (ω : Ω) :
    ω ∈ goodEvent x z ε t ↔
      (1 - ε) * sqSum x t ω ≤ ‖projSum x z t ω‖ ^ 2 ∧
      ‖projSum x z t ω‖ ^ 2 ≤ (1 + ε) * sqSum x t ω :=
  Iff.rfl

/-- Equivalence `ω ∈ E_t(ε) ↔ |Y_t(ω)| ≤ ε S_t(ω)`. -/
theorem mem_goodEvent_iff_abs_le {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (t : ℕ) (ω : Ω) :
    ω ∈ goodEvent x z ε t ↔ |centeredProjSq x z t ω| ≤ ε * sqSum x t ω := by
  rw [mem_goodEvent_iff, centeredProjSq_def, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩; constructor <;> linarith
  · rintro ⟨hlo, hhi⟩; constructor <;> linarith

/-- Natural-valued first violation time `τ(ω) = min { t ∈ {0, ..., T} : ω ∉ E_t }`, defaulting to
`T + 1` when `ω ∈ E_t` for all `t ≤ T`. -/
noncomputable def firstViolationNat {Ω : Type*} (E : ℕ → Set Ω) (T : ℕ) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ t ≤ T, ω ∉ E t then Nat.find h else T + 1

/-- `WithTop ℕ`-valued first violation stopping time. -/
noncomputable def firstViolation {Ω : Type*} (E : ℕ → Set Ω) (T : ℕ) (ω : Ω) : WithTop ℕ :=
  (firstViolationNat E T ω : WithTop ℕ)

theorem firstViolationNat_le_iff {Ω : Type*} (E : ℕ → Set Ω) (T t : ℕ) (ht : t ≤ T) (ω : Ω) :
    firstViolationNat E T ω ≤ t ↔ ∃ s ≤ t, ω ∉ E s := by
  classical
  dsimp only [firstViolationNat]
  split_ifs with h
  · rw [Nat.find_le_iff]
    exact ⟨fun ⟨s, hs, _, hnot⟩ ↦ ⟨s, hs, hnot⟩,
      fun ⟨s, hs, hnot⟩ ↦ ⟨s, hs, hs.trans ht, hnot⟩⟩
  · constructor
    · intro hle; omega
    · rintro ⟨s, hs, hnot⟩; exact absurd ⟨s, hs.trans ht, hnot⟩ h

theorem notMem_of_firstViolationNat_le {Ω : Type*} {E : ℕ → Set Ω} {T : ℕ} {ω : Ω}
    (h : firstViolationNat E T ω ≤ T) :
    ω ∉ E (firstViolationNat E T ω) := by
  classical
  dsimp only [firstViolationNat] at h ⊢
  split_ifs at h ⊢ with hex
  · exact (Nat.find_spec hex).2
  · omega

theorem mem_of_lt_firstViolationNat {Ω : Type*} {E : ℕ → Set Ω} {T s : ℕ} {ω : Ω}
    (hs : s ≤ T) (hlt : s < firstViolationNat E T ω) :
    ω ∈ E s := by
  by_contra hnot
  have hle : firstViolationNat E T ω ≤ s :=
    (firstViolationNat_le_iff E T s hs ω).mpr ⟨s, le_rfl, hnot⟩
  omega

/-- `firstViolation E T` is a stopping time with respect to `ℱ` whenever each `E t` (`t ≤ T`) is
`ℱ t`-measurable. -/
theorem isStoppingTime_firstViolation {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m₀} {E : ℕ → Set Ω} {T : ℕ}
    (hE : ∀ t ≤ T, MeasurableSet[ℱ t] (E t)) :
    IsStoppingTime ℱ (firstViolation E T) := by
  intro n
  change MeasurableSet[ℱ n] {ω | (firstViolationNat E T ω : WithTop ℕ) ≤ (n : WithTop ℕ)}
  have hset : {ω | (firstViolationNat E T ω : WithTop ℕ) ≤ (n : WithTop ℕ)} =
      {ω | firstViolationNat E T ω ≤ n} := by
    ext ω; simp
  rw [hset]
  by_cases hn : n ≤ T
  · have hdecomp : {ω | firstViolationNat E T ω ≤ n} =
        ⋃ s ∈ Finset.range (n + 1), (E s)ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, firstViolationNat_le_iff E T n hn ω, Finset.mem_range,
        Nat.lt_succ_iff, Set.mem_iUnion, Set.mem_compl_iff, exists_prop]
    rw [hdecomp]
    refine Finset.measurableSet_biUnion (Finset.range (n + 1)) fun s hs ↦ ?_
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    exact ℱ.mono hsn _ (hE s (hsn.trans hn)).compl
  · have huniv : {ω | firstViolationNat E T ω ≤ n} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      classical
      dsimp only [firstViolationNat]
      split_ifs with hex
      · have := (Nat.find_spec hex).1; omega
      · omega
    rw [huniv]
    exact MeasurableSet.univ

/-- Stopped difference process `X_t^τ = (Y_t - Y_{t-1}) 1_{t ≤ τ}` for `t ≥ 1` (`0` at `t = 0`). -/
noncomputable def stoppedDiff {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T t : ℕ) (ω : Ω) : ℝ :=
  if t = 0 then 0
  else (centeredProjSq x z t ω - centeredProjSq x z (t - 1) ω) *
    if t ≤ firstViolationNat (goodEvent x z ε) T ω then 1 else 0

@[simp]
theorem stoppedDiff_zero {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T : ℕ) (ω : Ω) :
    stoppedDiff x z ε T 0 ω = 0 := by
  simp [stoppedDiff]

theorem stoppedDiff_succ {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T k : ℕ) (ω : Ω) :
    stoppedDiff x z ε T (k + 1) ω =
      (centeredProjSq x z (k + 1) ω - centeredProjSq x z k ω) *
        if k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω then 1 else 0 := by
  simp [stoppedDiff]

/-- Cumulative stopped process `A_t^τ = ∑_{i=1}^t X_i^τ`. -/
noncomputable def stoppedSum {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, stoppedDiff x z ε T i ω

@[simp]
theorem stoppedSum_zero {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T : ℕ) (ω : Ω) :
    stoppedSum x z ε T 0 ω = 0 := by
  simp [stoppedSum]

theorem stoppedSum_succ {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T t : ℕ) (ω : Ω) :
    stoppedSum x z ε T (t + 1) ω =
      stoppedSum x z ε T t ω + stoppedDiff x z ε T (t + 1) ω := by
  simp [stoppedSum, Finset.sum_Icc_succ_top (Nat.succ_pos t)]

/-- Stepwise variance increment `(C_t^τ)^2 = (4 c_0 / M) x_t^2 (1 + ε) S_{t-1} 1_{t ≤ τ}` for
`t ≥ 1` (`0` at `t = 0`). -/
noncomputable def stoppedVarStepSq {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (c₀ : ℝ) (M : ℕ) (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T t : ℕ) (ω : Ω) : ℝ :=
  if t = 0 then 0
  else (4 * c₀ / (M : ℝ)) * (x t ω) ^ 2 * (1 + ε) * sqSum x (t - 1) ω *
    if t ≤ firstViolationNat (goodEvent x z ε) T ω then 1 else 0

@[simp]
theorem stoppedVarStepSq_zero {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (c₀ : ℝ) (M : ℕ) (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T : ℕ) (ω : Ω) :
    stoppedVarStepSq c₀ M x z ε T 0 ω = 0 := by
  simp [stoppedVarStepSq]

theorem stoppedVarStepSq_succ {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (c₀ : ℝ) (M : ℕ) (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T k : ℕ) (ω : Ω) :
    stoppedVarStepSq c₀ M x z ε T (k + 1) ω =
      (4 * c₀ / (M : ℝ)) * (x (k + 1) ω) ^ 2 * (1 + ε) * sqSum x k ω *
        if k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω then 1 else 0 := by
  simp [stoppedVarStepSq]

theorem stoppedVarStepSq_nonneg {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {c₀ ε : ℝ} (hc₀ : 0 ≤ c₀) (hε : -1 ≤ ε) (M : ℕ)
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (T t : ℕ) (ω : Ω) :
    0 ≤ stoppedVarStepSq c₀ M x z ε T t ω := by
  dsimp only [stoppedVarStepSq]
  split_ifs
  · exact le_rfl
  · have h1 : (0 : ℝ) ≤ 4 * c₀ / (M : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ 1 + ε := by linarith
    have h3 : (0 : ℝ) ≤ sqSum x (t - 1) ω := sqSum_nonneg x (t - 1) ω
    apply mul_nonneg _ (zero_le_one : (0 : ℝ) ≤ 1)
    apply mul_nonneg _ h3
    apply mul_nonneg _ h2
    exact mul_nonneg h1 (sq_nonneg (x t ω))
  · simp only [mul_zero, le_rfl]

/-- Cumulative variance bound `(B_t^τ)^2 = ∑_{i=1}^t (C_i^τ)^2`. -/
noncomputable def stoppedVarSumSq {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (c₀ : ℝ) (M : ℕ) (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, stoppedVarStepSq c₀ M x z ε T i ω

@[simp]
theorem stoppedVarSumSq_zero {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (c₀ : ℝ) (M : ℕ) (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T : ℕ) (ω : Ω) :
    stoppedVarSumSq c₀ M x z ε T 0 ω = 0 := by
  simp [stoppedVarSumSq]

theorem stoppedVarSumSq_succ {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (c₀ : ℝ) (M : ℕ) (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T t : ℕ) (ω : Ω) :
    stoppedVarSumSq c₀ M x z ε T (t + 1) ω =
      stoppedVarSumSq c₀ M x z ε T t ω + stoppedVarStepSq c₀ M x z ε T (t + 1) ω := by
  simp [stoppedVarSumSq, Finset.sum_Icc_succ_top (Nat.succ_pos t)]

theorem stoppedVarSumSq_nonneg {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {c₀ ε : ℝ} (hc₀ : 0 ≤ c₀) (hε : -1 ≤ ε) (M : ℕ)
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (T t : ℕ) (ω : Ω) :
    0 ≤ stoppedVarSumSq c₀ M x z ε T t ω :=
  Finset.sum_nonneg fun i _ ↦ stoppedVarStepSq_nonneg hc₀ hε M x z T i ω

/-- Nonnegative square-root process `B_t^τ = √((B_t^τ)^2)`. -/
noncomputable def stoppedVarNorm {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (c₀ : ℝ) (M : ℕ) (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T t : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (stoppedVarSumSq c₀ M x z ε T t ω)

@[simp]
theorem sq_stoppedVarNorm {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {c₀ ε : ℝ} (hc₀ : 0 ≤ c₀) (hε : -1 ≤ ε) (M : ℕ)
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (T t : ℕ) (ω : Ω) :
    (stoppedVarNorm c₀ M x z ε T t ω) ^ 2 = stoppedVarSumSq c₀ M x z ε T t ω :=
  Real.sq_sqrt (stoppedVarSumSq_nonneg hc₀ hε M x z T t ω)

/-- Exponential supermartingale `M_t^τ(λ) = exp(λ A_t^τ - (λ^2 / 2) (B_t^τ)^2)`. -/
noncomputable def stoppedExpMartingale {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (c₀ : ℝ) (M : ℕ) (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T : ℕ)
    (lam : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  Real.exp (lam * stoppedSum x z ε T t ω - lam ^ 2 / 2 * stoppedVarSumSq c₀ M x z ε T t ω)

@[simp]
theorem stoppedExpMartingale_zero {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (c₀ : ℝ) (M : ℕ) (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T : ℕ)
    (lam : ℝ) (ω : Ω) :
    stoppedExpMartingale c₀ M x z ε T lam 0 ω = 1 := by
  simp [stoppedExpMartingale]

theorem stoppedExpMartingale_succ {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (c₀ : ℝ) (M : ℕ) (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T : ℕ)
    (lam : ℝ) (t : ℕ) (ω : Ω) :
    stoppedExpMartingale c₀ M x z ε T lam (t + 1) ω =
      stoppedExpMartingale c₀ M x z ε T lam t ω *
        Real.exp (lam * stoppedDiff x z ε T (t + 1) ω -
          lam ^ 2 / 2 * stoppedVarStepSq c₀ M x z ε T (t + 1) ω) := by
  dsimp only [stoppedExpMartingale]
  rw [stoppedSum_succ, stoppedVarSumSq_succ, ← Real.exp_add]
  congr 1
  ring

theorem stoppedExpMartingale_pos {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (c₀ : ℝ) (M : ℕ) (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T : ℕ)
    (lam : ℝ) (t : ℕ) (ω : Ω) :
    0 < stoppedExpMartingale c₀ M x z ε T lam t ω :=
  Real.exp_pos _

end StoppedProcess

/-! ### 3. Matrix-Vector Notation & Sequential Dependence Graph (`sections/intro.tex`,
`sections/tools.tex`) -/

section MatrixAndGraph

/-- Random projection matrix `Π_t = (z_0, ..., z_t) ∈ ℝ^{M × (t + 1)}` whose `i`-th column is
`z_i`. -/
def projMatrix {M : ℕ} (z : ℕ → EuclideanSpace ℝ (Fin M)) (t : ℕ) :
    Matrix (Fin M) (Fin (t + 1)) ℝ :=
  Matrix.of fun m i ↦ z i.1 m

@[simp]
theorem projMatrix_apply {M : ℕ} (z : ℕ → EuclideanSpace ℝ (Fin M)) (t : ℕ)
    (m : Fin M) (i : Fin (t + 1)) :
    projMatrix z t m i = z i.1 m :=
  rfl

/-- Adaptive decision vector `x_t = (x_0, ..., x_t)^⊤ ∈ ℝ^{t + 1}`. -/
noncomputable def dataVec (x : ℕ → ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin (t + 1)) :=
  WithLp.toLp 2 fun i : Fin (t + 1) ↦ x i.1

@[simp]
theorem dataVec_apply (x : ℕ → ℝ) (t : ℕ) (i : Fin (t + 1)) :
    dataVec x t i = x i.1 :=
  rfl

/-- Generated filtration `ℱ_t = σ(z_0, x_1, z_1, ..., x_t, z_t, x_{t+1})` of a sequential
random projection process. -/
def seqDecisionFiltration {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (z : ℕ → Ω → E) (x : ℕ → Ω → ℝ)
    (hz : ∀ s, Measurable (z s)) (hx : ∀ s, Measurable (x s)) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq t :=
    (⨆ s ∈ Finset.range (t + 1), MeasurableSpace.comap (z s) ‹MeasurableSpace E›) ⊔
    (⨆ s ∈ Finset.Icc 1 (t + 1), MeasurableSpace.comap (x s) inferInstance)
  mono' i j hij := by
    refine sup_le ?_ ?_
    · refine le_sup_of_le_left (iSup₂_le fun s hs ↦ ?_)
      have hs' : s ∈ Finset.range (j + 1) := by
        simp only [Finset.mem_range] at hs ⊢; omega
      exact le_iSup₂_of_le s hs' le_rfl
    · refine le_sup_of_le_right (iSup₂_le fun s hs ↦ ?_)
      have hs' : s ∈ Finset.Icc 1 (j + 1) := by
        simp only [Finset.mem_Icc] at hs ⊢; omega
      exact le_iSup₂_of_le s hs' le_rfl
  le' t := sup_le
    (iSup₂_le fun s _ ↦ (hz s).comap_le)
    (iSup₂_le fun s _ ↦ (hx s).comap_le)

theorem measurable_seqDecisionFiltration_proj {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (z : ℕ → Ω → E) (x : ℕ → Ω → ℝ)
    (hz : ∀ s, Measurable (z s)) (hx : ∀ s, Measurable (x s))
    {s t : ℕ} (hst : s ≤ t) :
    Measurable[seqDecisionFiltration z x hz hx t] (z s) := by
  refine Measurable.mono (comap_measurable (z s)) ?_ le_rfl
  refine le_sup_of_le_left (le_iSup₂_of_le s ?_ le_rfl)
  simp only [Finset.mem_range]; omega

theorem measurable_seqDecisionFiltration_decision {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (z : ℕ → Ω → E) (x : ℕ → Ω → ℝ)
    (hz : ∀ s, Measurable (z s)) (hx : ∀ s, Measurable (x s))
    {s t : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t + 1) :
    Measurable[seqDecisionFiltration z x hz hx t] (x s) := by
  refine Measurable.mono (comap_measurable (x s)) ?_ le_rfl
  refine le_sup_of_le_right (le_iSup₂_of_le s ?_ le_rfl)
  simp only [Finset.mem_Icc]; omega

end MatrixAndGraph

end Papers.arxiv_2402_14026
