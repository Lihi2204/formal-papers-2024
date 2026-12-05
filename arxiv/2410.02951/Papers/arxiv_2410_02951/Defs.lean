module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators with $L$-mixing Time-series Data",
   arXiv:2410.02951, https://arxiv.org/abs/2410.02951v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Core Definitions for Spectrum Estimators with $L$-Mixing Data

Defines continuous-time and discrete-time $L$-mixing processes in finite-dimensional normed and
inner-product spaces, the piecewise-constant continuous-time embedding, power spectral density,
Bartlett and Welch spectrum estimators (batch and iterative forms), and the bounding constants
from `arXiv:2410.02951`.

## Main declarations

- `Papers.arxiv_2410_02951.lpNorm`: real-valued $L^q(\mu)$ norm
  `(eLpNorm f (ENNReal.ofReal q) μ).toReal`.
- `Papers.arxiv_2410_02951.IsContPastFuture`, `Papers.arxiv_2410_02951.IsContLMixing`:
  continuous-time past/future $\sigma$-algebra pairs and $L$-mixing processes.
- `Papers.arxiv_2410_02951.IsDiscPastFuture`, `Papers.arxiv_2410_02951.IsDiscLMixing`:
  discrete-time past/future $\sigma$-algebra pairs, $L$-mixing processes, and continuous-time
  embedding.
- `Papers.arxiv_2410_02951.spectralVec`, `Papers.arxiv_2410_02951.spectralMatrix`,
  `Papers.arxiv_2410_02951.spectralEstimator`,
  `Papers.arxiv_2410_02951.iterSpectralEstimator`:
  Bartlett/Welch spectral estimators in batch and recursive forms.
- `Papers.arxiv_2410_02951.paperBq`, `Papers.arxiv_2410_02951.repairedBq`:
  literal `arXiv:2410.02951v2` convergence bound constant and sharper auxiliary constant.

## Source correspondence

Corresponds to Section 2, Section 3, and
Section 4.2 of `main.tex`
(`arXiv:2410.02951v2`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ComplexOrder

namespace Papers.arxiv_2410_02951

/-! ### Section 1: Real-valued $L^q$ norm and continuous-time $L$-mixing -/

section ContinuousLMixing

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]

/-- Real-valued $L^q(\mu)$ norm `‖f‖_{L^q(μ)} = (eLpNorm f (ENNReal.ofReal q) μ).toReal`. -/
noncomputable def lpNorm [NormedAddCommGroup E] (μ : Measure Ω) (q : ℝ) (f : Ω → E) : ℝ :=
  (eLpNorm f (ENNReal.ofReal q) μ).toReal

/-- Definitional unfolding of `lpNorm`. -/
lemma lpNorm_def [NormedAddCommGroup E] (μ : Measure Ω) (q : ℝ) (f : Ω → E) :
    lpNorm μ q f = (eLpNorm f (ENNReal.ofReal q) μ).toReal := by rfl

/-- Nonnegativity of `lpNorm`. -/
lemma lpNorm_nonneg [NormedAddCommGroup E] (μ : Measure Ω) (q : ℝ) (f : Ω → E) :
    0 ≤ lpNorm μ q f := by
  rw [lpNorm_def]
  exact ENNReal.toReal_nonneg

/-- Past/future $\sigma$-algebra pair `(ℱ, ℱplus)` on `[0, ∞)` with `ℱplus t = ℱplus 0` for
`t ≤ 0`, increasing `ℱ`, decreasing `ℱplus`, and independence of `ℱ t` and `ℱplus t`. -/
structure IsContPastFuture (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
    (ℱ ℱplus : ℝ → MeasurableSpace Ω) : Prop where
  le_past : ∀ t : ℝ, 0 ≤ t → ℱ t ≤ mΩ
  le_future : ∀ t : ℝ, 0 ≤ t → ℱplus t ≤ mΩ
  mono_past : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ℱ s ≤ ℱ t
  anti_future : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ℱplus t ≤ ℱplus s
  indep : ∀ t : ℝ, 0 ≤ t → Indep (ℱ t) (ℱplus t) μ
  future_nonpos : ∀ t : ℝ, t ≤ 0 → ℱplus t = ℱplus 0

/-- Continuous-time $M_q(y) = \sup_{t \ge 0} ‖y_t‖_{L^q}$ in `ℝ≥0∞`. -/
noncomputable def contMomentBoundENN [NormedAddCommGroup E]
    (μ : Measure Ω) (y : ℝ → Ω → E) (q : ℝ) : ℝ≥0∞ :=
  ⨆ t : Set.Ici (0 : ℝ), eLpNorm (y t.1) (ENNReal.ofReal q) μ

/-- Definitional unfolding of `contMomentBoundENN`. -/
lemma contMomentBoundENN_def [NormedAddCommGroup E] (μ : Measure Ω) (y : ℝ → Ω → E) (q : ℝ) :
    contMomentBoundENN μ y q = ⨆ t : Set.Ici (0 : ℝ), eLpNorm (y t.1) (ENNReal.ofReal q) μ := by
  rfl

/-- Real-valued continuous-time $M_q(y)$. -/
noncomputable def contMomentBound [NormedAddCommGroup E]
    (μ : Measure Ω) (y : ℝ → Ω → E) (q : ℝ) : ℝ :=
  (contMomentBoundENN μ y q).toReal

/-- Definitional unfolding of `contMomentBound`. -/
lemma contMomentBound_def [NormedAddCommGroup E] (μ : Measure Ω) (y : ℝ → Ω → E) (q : ℝ) :
    contMomentBound μ y q = (contMomentBoundENN μ y q).toReal := by rfl

/-- Continuous-time $M$-boundedness: uniform $L^q(\mu)$ bounds for all `q ≥ 1`. -/
def IsContMBounded [NormedAddCommGroup E] (μ : Measure Ω) (y : ℝ → Ω → E) : Prop :=
  ∀ q : ℝ, 1 ≤ q → contMomentBoundENN μ y q < ⊤

/-- Unfolding equivalence for `IsContMBounded`. -/
lemma isContMBounded_iff [NormedAddCommGroup E] {μ : Measure Ω} {y : ℝ → Ω → E} :
    IsContMBounded μ y ↔ ∀ q : ℝ, 1 ≤ q → contMomentBoundENN μ y q < ⊤ := by rfl

/-- Continuous-time lag-$\tau$ mixing coefficient
`γ_q(τ, y) = \sup_{t \ge \tau} ‖y_t - \mathbb{E}[y_t \mid ℱplus(t - τ)]‖_{L^q}` in `ℝ≥0∞`. -/
noncomputable def contMixingCoeffENN [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℝ → MeasurableSpace Ω)
    (y : ℝ → Ω → E) (q τ : ℝ) : ℝ≥0∞ :=
  ⨆ t : Set.Ici τ, eLpNorm (fun ω ↦ y t.1 ω - (μ[y t.1 | ℱplus (t.1 - τ)]) ω)
    (ENNReal.ofReal q) μ

/-- Definitional unfolding of `contMixingCoeffENN`. -/
lemma contMixingCoeffENN_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℝ → MeasurableSpace Ω) (y : ℝ → Ω → E) (q τ : ℝ) :
    contMixingCoeffENN μ ℱplus y q τ =
      ⨆ t : Set.Ici τ, eLpNorm (fun ω ↦ y t.1 ω - (μ[y t.1 | ℱplus (t.1 - τ)]) ω)
        (ENNReal.ofReal q) μ := by rfl

/-- Real-valued continuous-time lag-$\tau$ mixing coefficient `γ_q(τ, y)`. -/
noncomputable def contMixingCoeff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℝ → MeasurableSpace Ω)
    (y : ℝ → Ω → E) (q τ : ℝ) : ℝ :=
  (contMixingCoeffENN μ ℱplus y q τ).toReal

/-- Definitional unfolding of `contMixingCoeff`. -/
lemma contMixingCoeff_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℝ → MeasurableSpace Ω) (y : ℝ → Ω → E) (q τ : ℝ) :
    contMixingCoeff μ ℱplus y q τ = (contMixingCoeffENN μ ℱplus y q τ).toReal := by rfl

/-- Continuous-time total mixing constant `Γ_q(y) = \int_0^\infty γ_q(τ, y) dτ`. -/
noncomputable def contMixingSum [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℝ → MeasurableSpace Ω) (y : ℝ → Ω → E) (q : ℝ) : ℝ :=
  ∫ τ in Set.Ici (0 : ℝ), contMixingCoeff μ ℱplus y q τ

/-- Definitional unfolding of `contMixingSum`. -/
lemma contMixingSum_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℝ → MeasurableSpace Ω) (y : ℝ → Ω → E) (q : ℝ) :
    contMixingSum μ ℱplus y q =
      ∫ τ in Set.Ici (0 : ℝ), contMixingCoeff μ ℱplus y q τ := by rfl

/-- Continuous-time $L$-mixing process with respect to `(ℱ, ℱplus)`. -/
structure IsContLMixing [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱ ℱplus : ℝ → MeasurableSpace Ω) (y : ℝ → Ω → E) : Prop where
  pastFuture : IsContPastFuture mΩ μ ℱ ℱplus
  adapted : ∀ t : ℝ, 0 ≤ t → StronglyMeasurable[ℱ t] (y t)
  jointMeasurable : AEStronglyMeasurable (Function.uncurry y)
    ((volume.restrict (Set.Ici 0)).prod μ)
  mBounded : IsContMBounded μ y
  gammaIntegrable : ∀ q : ℝ, 1 ≤ q → IntegrableOn (contMixingCoeff μ ℱplus y q) (Set.Ici 0)

/-- Zero-mean property for a continuous-time process on `[0, ∞)`. -/
def IsZeroMeanCont [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (y : ℝ → Ω → E) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∫ ω, y t ω ∂μ = 0

/-- Unfolding equivalence for `IsZeroMeanCont`. -/
lemma isZeroMeanCont_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {y : ℝ → Ω → E} :
    IsZeroMeanCont μ y ↔ ∀ t : ℝ, 0 ≤ t → ∫ ω, y t ω ∂μ = 0 := by rfl

/-- `0 ≤ contMomentBound μ y q`. -/
lemma contMomentBound_nonneg [NormedAddCommGroup E] (μ : Measure Ω) (y : ℝ → Ω → E) (q : ℝ) :
    0 ≤ contMomentBound μ y q := by
  rw [contMomentBound_def]
  exact ENNReal.toReal_nonneg

/-- `0 ≤ contMixingCoeff μ ℱplus y q τ`. -/
lemma contMixingCoeff_nonneg [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℝ → MeasurableSpace Ω) (y : ℝ → Ω → E) (q τ : ℝ) :
    0 ≤ contMixingCoeff μ ℱplus y q τ := by
  rw [contMixingCoeff_def]
  exact ENNReal.toReal_nonneg

/-- `0 ≤ contMixingSum μ ℱplus y q`. -/
lemma contMixingSum_nonneg [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℝ → MeasurableSpace Ω) (y : ℝ → Ω → E) (q : ℝ) :
    0 ≤ contMixingSum μ ℱplus y q := by
  rw [contMixingSum_def]
  exact setIntegral_nonneg measurableSet_Ici fun τ _ ↦ contMixingCoeff_nonneg μ ℱplus y q τ

/-- Pointwise $L^q$ bound `lpNorm μ q (y t) ≤ contMomentBound μ y q` for `t ≥ 0`. -/
lemma lpNorm_le_contMomentBound [NormedAddCommGroup E] {μ : Measure Ω} {y : ℝ → Ω → E}
    (hy : IsContMBounded μ y) {q : ℝ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    lpNorm μ q (y t) ≤ contMomentBound μ y q := by
  rw [lpNorm_def, contMomentBound_def]
  refine ENNReal.toReal_mono (hy q hq).ne ?_
  exact le_iSup (fun s : Set.Ici (0 : ℝ) ↦ eLpNorm (y s.1) (ENNReal.ofReal q) μ) ⟨t, ht⟩

/-- Pointwise conditional-expectation error bound `lpNorm ≤ contMixingCoeff` for `t ≥ τ`. -/
lemma lpNorm_sub_condExp_le_contMixingCoeff [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} {ℱ ℱplus : ℝ → MeasurableSpace Ω} {y : ℝ → Ω → E}
    (hy : IsContLMixing μ ℱ ℱplus y) {q : ℝ} (hq : 1 ≤ q) {τ t : ℝ} (hτ : 0 ≤ τ)
    (htτ : τ ≤ t) :
    lpNorm μ q (fun ω ↦ y t ω - (μ[y t | ℱplus (t - τ)]) ω) ≤
      contMixingCoeff μ ℱplus y q τ := by
  rw [lpNorm_def, contMixingCoeff_def]
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hfin : contMixingCoeffENN μ ℱplus y q τ ≠ ⊤ := by
    refine (iSup_le fun s ↦ ?_).trans_lt
      (ENNReal.mul_lt_top (ENNReal.ofNat_lt_top (n := 2)) (hy.mBounded q hq)) |>.ne
    rw [show (fun ω ↦ y s.1 ω - (μ[y s.1 | ℱplus (s.1 - τ)]) ω) =
      y s.1 + -(μ[y s.1 | ℱplus (s.1 - τ)]) from funext fun _ ↦ sub_eq_add_neg _ _]
    refine (eLpNorm_add_le hq1).trans ?_
    have hsm : eLpNorm (y s.1) (ENNReal.ofReal q) μ ≤ contMomentBoundENN μ y q :=
      le_iSup (fun r : Set.Ici (0 : ℝ) ↦ eLpNorm (y r.1) (ENNReal.ofReal q) μ)
        ⟨s.1, hτ.trans s.2⟩
    rw [eLpNorm_neg, two_mul]
    exact add_le_add hsm ((eLpNorm_condExp_le_eLpNorm _ hq1).trans hsm)
  exact ENNReal.toReal_mono hfin (le_iSup
    (fun s : Set.Ici τ ↦ eLpNorm (fun ω ↦ y s.1 ω - (μ[y s.1 | ℱplus (s.1 - τ)]) ω)
      (ENNReal.ofReal q) μ) ⟨t, htτ⟩)

end ContinuousLMixing

/-! ### Section 2: Discrete-time $L$-mixing and piecewise-constant embedding -/

section DiscreteLMixing

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]

/-- Discrete-time past/future $\sigma$-algebra pair `(ℱ, ℱplus)` on `ℕ`. -/
structure IsDiscPastFuture (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
    (ℱ ℱplus : ℕ → MeasurableSpace Ω) : Prop where
  le_past : ∀ k : ℕ, ℱ k ≤ mΩ
  le_future : ∀ k : ℕ, ℱplus k ≤ mΩ
  mono_past : Monotone ℱ
  anti_future : Antitone ℱplus
  indep : ∀ k : ℕ, Indep (ℱ k) (ℱplus k) μ

/-- Discrete-time $M_q(y) = \sup_{k \in \mathbb{N}} ‖y_k‖_{L^q}$ in `ℝ≥0∞`. -/
noncomputable def discMomentBoundENN [NormedAddCommGroup E]
    (μ : Measure Ω) (y : ℕ → Ω → E) (q : ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, eLpNorm (y k) (ENNReal.ofReal q) μ

/-- Definitional unfolding of `discMomentBoundENN`. -/
lemma discMomentBoundENN_def [NormedAddCommGroup E] (μ : Measure Ω) (y : ℕ → Ω → E) (q : ℝ) :
    discMomentBoundENN μ y q = ⨆ k : ℕ, eLpNorm (y k) (ENNReal.ofReal q) μ := by rfl

/-- Real-valued discrete-time $M_q(y)$. -/
noncomputable def discMomentBound [NormedAddCommGroup E]
    (μ : Measure Ω) (y : ℕ → Ω → E) (q : ℝ) : ℝ :=
  (discMomentBoundENN μ y q).toReal

/-- Definitional unfolding of `discMomentBound`. -/
lemma discMomentBound_def [NormedAddCommGroup E] (μ : Measure Ω) (y : ℕ → Ω → E) (q : ℝ) :
    discMomentBound μ y q = (discMomentBoundENN μ y q).toReal := by rfl

/-- Discrete-time $M$-boundedness: uniform $L^q(\mu)$ bounds for all `q ≥ 1`. -/
def IsDiscMBounded [NormedAddCommGroup E] (μ : Measure Ω) (y : ℕ → Ω → E) : Prop :=
  ∀ q : ℝ, 1 ≤ q → discMomentBoundENN μ y q < ⊤

/-- Unfolding equivalence for `IsDiscMBounded`. -/
lemma isDiscMBounded_iff [NormedAddCommGroup E] {μ : Measure Ω} {y : ℕ → Ω → E} :
    IsDiscMBounded μ y ↔ ∀ q : ℝ, 1 ≤ q → discMomentBoundENN μ y q < ⊤ := by rfl

/-- Discrete-time lag-$\tau$ mixing coefficient
`γ_q(τ, y) = \sup_{k \ge \tau} ‖y_k - \mathbb{E}[y_k \mid ℱplus(k - τ)]‖_{L^q}` in `ℝ≥0∞`. -/
noncomputable def discMixingCoeffENN [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℕ → MeasurableSpace Ω)
    (y : ℕ → Ω → E) (q : ℝ) (τ : ℕ) : ℝ≥0∞ :=
  ⨆ k : {k : ℕ // τ ≤ k}, eLpNorm (fun ω ↦ y k.1 ω - (μ[y k.1 | ℱplus (k.1 - τ)]) ω)
    (ENNReal.ofReal q) μ

/-- Definitional unfolding of `discMixingCoeffENN`. -/
lemma discMixingCoeffENN_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℕ → MeasurableSpace Ω) (y : ℕ → Ω → E) (q : ℝ) (τ : ℕ) :
    discMixingCoeffENN μ ℱplus y q τ =
      ⨆ k : {k : ℕ // τ ≤ k}, eLpNorm (fun ω ↦ y k.1 ω - (μ[y k.1 | ℱplus (k.1 - τ)]) ω)
        (ENNReal.ofReal q) μ := by rfl

/-- Real-valued discrete-time lag-$\tau$ mixing coefficient `γ_q(τ, y)`. -/
noncomputable def discMixingCoeff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℕ → MeasurableSpace Ω)
    (y : ℕ → Ω → E) (q : ℝ) (τ : ℕ) : ℝ :=
  (discMixingCoeffENN μ ℱplus y q τ).toReal

/-- Definitional unfolding of `discMixingCoeff`. -/
lemma discMixingCoeff_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℕ → MeasurableSpace Ω) (y : ℕ → Ω → E) (q : ℝ) (τ : ℕ) :
    discMixingCoeff μ ℱplus y q τ = (discMixingCoeffENN μ ℱplus y q τ).toReal := by rfl

/-- Discrete-time mixing sum `Γ_{d,q}(y) = \sum_{\tau = 0}^\infty γ_q(\tau, y)`. -/
noncomputable def discMixingSum [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℕ → MeasurableSpace Ω) (y : ℕ → Ω → E) (q : ℝ) : ℝ :=
  ∑' τ : ℕ, discMixingCoeff μ ℱplus y q τ

/-- Definitional unfolding of `discMixingSum`. -/
lemma discMixingSum_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℕ → MeasurableSpace Ω) (y : ℕ → Ω → E) (q : ℝ) :
    discMixingSum μ ℱplus y q = ∑' τ : ℕ, discMixingCoeff μ ℱplus y q τ := by rfl

/-- Discrete-time $L$-mixing process with respect to `(ℱ, ℱplus)`. -/
structure IsDiscLMixing [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱ ℱplus : ℕ → MeasurableSpace Ω) (y : ℕ → Ω → E) : Prop where
  pastFuture : IsDiscPastFuture mΩ μ ℱ ℱplus
  adapted : ∀ k : ℕ, StronglyMeasurable[ℱ k] (y k)
  mBounded : IsDiscMBounded μ y
  gammaSummable : ∀ q : ℝ, 1 ≤ q → Summable (discMixingCoeff μ ℱplus y q)

/-- Zero-mean property for a discrete-time process on `ℕ`. -/
def IsZeroMeanDisc [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (y : ℕ → Ω → E) : Prop :=
  ∀ k : ℕ, ∫ ω, y k ω ∂μ = 0

/-- Unfolding equivalence for `IsZeroMeanDisc`. -/
lemma isZeroMeanDisc_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {y : ℕ → Ω → E} :
    IsZeroMeanDisc μ y ↔ ∀ k : ℕ, ∫ ω, y k ω ∂μ = 0 := by rfl

/-- Piecewise-constant continuous-time embedding `t ↦ f ⌊t⌋₊`. -/
noncomputable def floorEmbed {α : Type*} (f : ℕ → α) (t : ℝ) : α := f ⌊t⌋₊

/-- Definitional unfolding of `floorEmbed`. -/
@[simp] lemma floorEmbed_apply {α : Type*} (f : ℕ → α) (t : ℝ) :
    floorEmbed f t = f ⌊t⌋₊ := by rfl

/-- Embedding of a discrete-time past/future pair into continuous time preserves
`IsContPastFuture`. -/
lemma isContPastFuture_floorEmbed {μ : Measure Ω} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    (hpf : IsDiscPastFuture mΩ μ ℱ ℱplus) :
    IsContPastFuture mΩ μ (floorEmbed ℱ) (floorEmbed ℱplus) where
  le_past t _ := hpf.le_past ⌊t⌋₊
  le_future t _ := hpf.le_future ⌊t⌋₊
  mono_past s t hs hst := hpf.mono_past (Nat.floor_mono hst)
  anti_future s t hs hst := hpf.anti_future (Nat.floor_mono hst)
  indep t _ := hpf.indep ⌊t⌋₊
  future_nonpos t ht := by simp [Nat.floor_of_nonpos ht]

/-- `0 ≤ discMomentBound μ y q`. -/
lemma discMomentBound_nonneg [NormedAddCommGroup E] (μ : Measure Ω) (y : ℕ → Ω → E) (q : ℝ) :
    0 ≤ discMomentBound μ y q := by
  rw [discMomentBound_def]
  exact ENNReal.toReal_nonneg

/-- `0 ≤ discMixingCoeff μ ℱplus y q τ`. -/
lemma discMixingCoeff_nonneg [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℕ → MeasurableSpace Ω) (y : ℕ → Ω → E) (q : ℝ) (τ : ℕ) :
    0 ≤ discMixingCoeff μ ℱplus y q τ := by
  rw [discMixingCoeff_def]
  exact ENNReal.toReal_nonneg

/-- `0 ≤ discMixingSum μ ℱplus y q`. -/
lemma discMixingSum_nonneg [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱplus : ℕ → MeasurableSpace Ω) (y : ℕ → Ω → E) (q : ℝ) :
    0 ≤ discMixingSum μ ℱplus y q := by
  rw [discMixingSum_def]
  exact tsum_nonneg fun _ ↦ discMixingCoeff_nonneg μ ℱplus y q _

/-- Pointwise $L^q$ bound `lpNorm μ q (y k) ≤ discMomentBound μ y q`. -/
lemma lpNorm_le_discMomentBound [NormedAddCommGroup E] {μ : Measure Ω} {y : ℕ → Ω → E}
    (hy : IsDiscMBounded μ y) {q : ℝ} (hq : 1 ≤ q) (k : ℕ) :
    lpNorm μ q (y k) ≤ discMomentBound μ y q := by
  rw [lpNorm_def, discMomentBound_def]
  refine ENNReal.toReal_mono (hy q hq).ne ?_
  exact le_iSup (fun n : ℕ ↦ eLpNorm (y n) (ENNReal.ofReal q) μ) k

/-- `discMixingCoeffENN` is finite under `IsDiscMBounded`. -/
lemma discMixingCoeffENN_ne_top [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {q : ℝ} (hq : 1 ≤ q) (τ : ℕ) :
    discMixingCoeffENN μ ℱplus y q τ ≠ ⊤ := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  refine (iSup_le fun k ↦ ?_).trans_lt
    (ENNReal.mul_lt_top (ENNReal.ofNat_lt_top (n := 2)) (hy.mBounded q hq)) |>.ne
  have hle : eLpNorm (y k.1) (ENNReal.ofReal q) μ ≤ discMomentBoundENN μ y q :=
    le_iSup (fun n : ℕ ↦ eLpNorm (y n) (ENNReal.ofReal q) μ) k.1
  rw [show (fun ω ↦ y k.1 ω - (μ[y k.1 | ℱplus (k.1 - τ)]) ω) =
    y k.1 + -(μ[y k.1 | ℱplus (k.1 - τ)]) from funext fun _ ↦ sub_eq_add_neg _ _]
  refine (eLpNorm_add_le hq1).trans ?_
  rw [eLpNorm_neg, two_mul]
  exact add_le_add hle ((eLpNorm_condExp_le_eLpNorm _ hq1).trans hle)

/-- Pointwise conditional-expectation error bound `lpNorm ≤ discMixingCoeff` for `τ ≤ k`. -/
lemma lpNorm_sub_condExp_le_discMixingCoeff [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {q : ℝ} (hq : 1 ≤ q) {τ k : ℕ} (hτk : τ ≤ k) :
    lpNorm μ q (fun ω ↦ y k ω - (μ[y k | ℱplus (k - τ)]) ω) ≤
      discMixingCoeff μ ℱplus y q τ := by
  rw [lpNorm_def, discMixingCoeff_def]
  exact ENNReal.toReal_mono (discMixingCoeffENN_ne_top hy hq τ) <|
    le_iSup (fun s : {n : ℕ // τ ≤ n} ↦
      eLpNorm (fun ω ↦ y s.1 ω - (μ[y s.1 | ℱplus (s.1 - τ)]) ω) (ENNReal.ofReal q) μ)
      ⟨k, hτk⟩

/-- Moment bound equality `contMomentBoundENN μ (floorEmbed y) q = discMomentBoundENN μ y q`. -/
lemma contMomentBoundENN_floorEmbed [NormedAddCommGroup E] (μ : Measure Ω) (y : ℕ → Ω → E)
    (q : ℝ) :
    contMomentBoundENN μ (floorEmbed y) q = discMomentBoundENN μ y q := by
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun k ↦ ?_)
  · exact le_iSup (fun n : ℕ ↦ eLpNorm (y n) (ENNReal.ofReal q) μ) ⌊t.1⌋₊
  · refine (le_iSup (fun t : Set.Ici (0 : ℝ) ↦
      eLpNorm (floorEmbed y t.1) (ENNReal.ofReal q) μ) ⟨k, Nat.cast_nonneg k⟩).trans_eq' ?_
    simp [floorEmbed_apply]

/-- Moment bound equality `contMomentBound μ (floorEmbed y) q = discMomentBound μ y q`. -/
@[simp] lemma contMomentBound_floorEmbed [NormedAddCommGroup E] (μ : Measure Ω) (y : ℕ → Ω → E)
    (q : ℝ) :
    contMomentBound μ (floorEmbed y) q = discMomentBound μ y q := by
  rw [contMomentBound_def, discMomentBound_def, contMomentBoundENN_floorEmbed]

private lemma contMixingCoeffENN_floorEmbed_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    {q τ : ℝ} (hτ : 0 ≤ τ) :
    contMixingCoeffENN μ (floorEmbed ℱplus) (floorEmbed y) q τ ≤
      max (discMixingCoeffENN μ ℱplus y q ⌊τ⌋₊)
        (discMixingCoeffENN μ ℱplus y q (⌊τ⌋₊ + 1)) := by
  refine iSup_le fun t ↦ ?_
  have hfloor_le : ⌊τ⌋₊ ≤ ⌊t.1⌋₊ := Nat.floor_mono t.2
  have hlt1 : (⌊t.1⌋₊ : ℝ) ≤ t.1 := Nat.floor_le (hτ.trans t.2)
  have hlt2 : t.1 < (⌊t.1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hτ1 : (⌊τ⌋₊ : ℝ) ≤ τ := Nat.floor_le hτ
  have hτ2 : τ < (⌊τ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rcases le_or_gt ((⌊t.1⌋₊ : ℝ) - (⌊τ⌋₊ : ℝ)) (t.1 - τ) with hge | hlt
  · have hsub : ⌊t.1 - τ⌋₊ = ⌊t.1⌋₊ - ⌊τ⌋₊ := by
      refine (Nat.floor_eq_iff (sub_nonneg.mpr t.2)).mpr ⟨?_, ?_⟩
      · rw [Nat.cast_sub hfloor_le]; linarith
      · rw [Nat.cast_sub hfloor_le]; linarith
    refine le_trans ?_ (le_max_left _ _)
    refine (le_iSup (fun s : {k : ℕ // ⌊τ⌋₊ ≤ k} ↦
      eLpNorm (fun ω ↦ y s.1 ω - (μ[y s.1 | ℱplus (s.1 - ⌊τ⌋₊)]) ω) (ENNReal.ofReal q) μ)
      ⟨⌊t.1⌋₊, hfloor_le⟩).trans_eq' ?_
    simp [floorEmbed_apply, hsub]
  · have hge1 : ⌊τ⌋₊ + 1 ≤ ⌊t.1⌋₊ := by
      by_contra! hle
      have heq : ⌊t.1⌋₊ = ⌊τ⌋₊ := by omega
      rw [heq, sub_self] at hlt
      linarith [sub_nonneg.mpr t.2]
    have hsub : ⌊t.1 - τ⌋₊ = ⌊t.1⌋₊ - (⌊τ⌋₊ + 1) := by
      refine (Nat.floor_eq_iff (sub_nonneg.mpr t.2)).mpr ⟨?_, ?_⟩
      · rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one]; linarith
      · rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one]; linarith
    refine le_trans ?_ (le_max_right _ _)
    refine (le_iSup (fun s : {k : ℕ // ⌊τ⌋₊ + 1 ≤ k} ↦
      eLpNorm (fun ω ↦ y s.1 ω - (μ[y s.1 | ℱplus (s.1 - (⌊τ⌋₊ + 1))]) ω)
        (ENNReal.ofReal q) μ) ⟨⌊t.1⌋₊, hge1⟩).trans_eq' ?_
    simp [floorEmbed_apply, hsub]

/-- Upper bound on the continuous-time mixing coefficient of `floorEmbed y` for all `τ ≥ 0`. -/
lemma contMixingCoeff_floorEmbed_le [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {q : ℝ} (hq : 1 ≤ q) {τ : ℝ} (hτ : 0 ≤ τ) :
    contMixingCoeff μ (floorEmbed ℱplus) (floorEmbed y) q τ ≤
      max (discMixingCoeff μ ℱplus y q ⌊τ⌋₊) (discMixingCoeff μ ℱplus y q (⌊τ⌋₊ + 1)) := by
  rw [contMixingCoeff_def, discMixingCoeff_def, discMixingCoeff_def]
  have hfin : max (discMixingCoeffENN μ ℱplus y q ⌊τ⌋₊)
      (discMixingCoeffENN μ ℱplus y q (⌊τ⌋₊ + 1)) ≠ ⊤ :=
    max_ne_top (discMixingCoeffENN_ne_top hy hq _) (discMixingCoeffENN_ne_top hy hq _)
  refine (ENNReal.toReal_mono hfin (contMixingCoeffENN_floorEmbed_le hτ)).trans_eq ?_
  rcases le_total (discMixingCoeffENN μ ℱplus y q ⌊τ⌋₊)
      (discMixingCoeffENN μ ℱplus y q (⌊τ⌋₊ + 1)) with hle | hle
  · rw [max_eq_right hle,
      max_eq_right (ENNReal.toReal_mono (discMixingCoeffENN_ne_top hy hq _) hle)]
  · rw [max_eq_left hle,
      max_eq_left (ENNReal.toReal_mono (discMixingCoeffENN_ne_top hy hq _) hle)]

/-- Lower bound on the continuous-time mixing coefficient of `floorEmbed y` for all `τ ≥ 0`. -/
lemma discMixingCoeff_le_contMixingCoeff_floorEmbed [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {q : ℝ} (hq : 1 ≤ q) {τ : ℝ} (hτ : 0 ≤ τ) :
    discMixingCoeff μ ℱplus y q ⌊τ⌋₊ ≤
      contMixingCoeff μ (floorEmbed ℱplus) (floorEmbed y) q τ := by
  rw [discMixingCoeff_def, contMixingCoeff_def]
  have h_enn : discMixingCoeffENN μ ℱplus y q ⌊τ⌋₊ ≤
      contMixingCoeffENN μ (floorEmbed ℱplus) (floorEmbed y) q τ := by
    refine iSup_le fun k ↦ ?_
    have ht_ge : τ ≤ (k.1 : ℝ) + (τ - (⌊τ⌋₊ : ℝ)) := by
      have : (⌊τ⌋₊ : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast k.2
      linarith [Nat.floor_le hτ]
    have hfloor_t : ⌊(k.1 : ℝ) + (τ - (⌊τ⌋₊ : ℝ))⌋₊ = k.1 := by
      refine (Nat.floor_eq_iff (by linarith [Nat.floor_le hτ])).mpr ⟨?_, ?_⟩
      · linarith [Nat.floor_le hτ]
      · linarith [Nat.lt_floor_add_one τ]
    have hfloor_sub : ⌊(k.1 : ℝ) + (τ - (⌊τ⌋₊ : ℝ)) - τ⌋₊ = k.1 - ⌊τ⌋₊ := by
      rw [show (k.1 : ℝ) + (τ - (⌊τ⌋₊ : ℝ)) - τ = ((k.1 - ⌊τ⌋₊ : ℕ) : ℝ) by
        rw [Nat.cast_sub k.2]; ring, Nat.floor_natCast]
    refine (le_iSup (fun t : Set.Ici τ ↦
      eLpNorm (fun ω ↦ floorEmbed y t.1 ω - (μ[floorEmbed y t.1 | floorEmbed ℱplus (t.1 - τ)]) ω)
        (ENNReal.ofReal q) μ) ⟨(k.1 : ℝ) + (τ - (⌊τ⌋₊ : ℝ)), ht_ge⟩).trans_eq' ?_
    simp [floorEmbed_apply, hfloor_t, hfloor_sub]
  have hfin : contMixingCoeffENN μ (floorEmbed ℱplus) (floorEmbed y) q τ ≠ ⊤ :=
    (lt_of_le_of_lt (contMixingCoeffENN_floorEmbed_le hτ)
      (max_lt (discMixingCoeffENN_ne_top hy hq _).lt_top
        (discMixingCoeffENN_ne_top hy hq _).lt_top)).ne
  exact ENNReal.toReal_mono hfin h_enn

private lemma discMixingCoeff_succ_le_contMixingCoeff_floorEmbed_of_not_nat [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → E} (hy : IsDiscLMixing μ ℱ ℱplus y) {q : ℝ} (hq : 1 ≤ q) {τ : ℝ}
    (hτ : 0 ≤ τ) (hnot : (⌊τ⌋₊ : ℝ) < τ) :
    discMixingCoeff μ ℱplus y q (⌊τ⌋₊ + 1) ≤
      contMixingCoeff μ (floorEmbed ℱplus) (floorEmbed y) q τ := by
  rw [discMixingCoeff_def, contMixingCoeff_def]
  have h_enn : discMixingCoeffENN μ ℱplus y q (⌊τ⌋₊ + 1) ≤
      contMixingCoeffENN μ (floorEmbed ℱplus) (floorEmbed y) q τ := by
    refine iSup_le fun k ↦ ?_
    have hk_ge : (⌊τ⌋₊ + 1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast k.2
    have hτ_lt : τ < (⌊τ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one τ
    have ht_ge : τ ≤ (k.1 : ℝ) := by linarith
    have hfloor_sub : ⌊(k.1 : ℝ) - τ⌋₊ = k.1 - (⌊τ⌋₊ + 1) := by
      refine (Nat.floor_eq_iff (sub_nonneg.mpr ht_ge)).mpr ⟨?_, ?_⟩
      · rw [Nat.cast_sub k.2, Nat.cast_add, Nat.cast_one]; linarith
      · rw [Nat.cast_sub k.2, Nat.cast_add, Nat.cast_one]; linarith
    refine (le_iSup (fun t : Set.Ici τ ↦
      eLpNorm (fun ω ↦ floorEmbed y t.1 ω - (μ[floorEmbed y t.1 | floorEmbed ℱplus (t.1 - τ)]) ω)
        (ENNReal.ofReal q) μ) ⟨(k.1 : ℝ), ht_ge⟩).trans_eq' ?_
    simp [floorEmbed_apply, Nat.floor_natCast, hfloor_sub]
  have hfin : contMixingCoeffENN μ (floorEmbed ℱplus) (floorEmbed y) q τ ≠ ⊤ :=
    (lt_of_le_of_lt (contMixingCoeffENN_floorEmbed_le hτ)
      (max_lt (discMixingCoeffENN_ne_top hy hq _).lt_top
        (discMixingCoeffENN_ne_top hy hq _).lt_top)).ne
  exact ENNReal.toReal_mono hfin h_enn

private lemma contMixingCoeff_floorEmbed_ae_eq [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {q : ℝ} (hq : 1 ≤ q) :
    (fun τ : ℝ ↦ contMixingCoeff μ (floorEmbed ℱplus) (floorEmbed y) q τ) =ᵐ[
      volume.restrict (Set.Ici 0)]
      fun τ : ℝ ↦ max (discMixingCoeff μ ℱplus y q ⌊τ⌋₊)
        (discMixingCoeff μ ℱplus y q (⌊τ⌋₊ + 1)) := by
  have hnot_nat : ∀ᵐ τ : ℝ ∂volume, τ ∉ Set.range ((↑) : ℕ → ℝ) :=
    (Set.countable_range ((↑) : ℕ → ℝ)).ae_notMem volume
  filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_of_ae hnot_nat] with τ hτ0 hnot
  have hτ_le : 0 ≤ τ := hτ0
  have hfloor_lt : (⌊τ⌋₊ : ℝ) < τ := lt_of_le_of_ne (Nat.floor_le hτ_le) fun heq ↦
    hnot ⟨⌊τ⌋₊, heq⟩
  refine le_antisymm (contMixingCoeff_floorEmbed_le hy hq hτ_le) (max_le ?_ ?_)
  · exact discMixingCoeff_le_contMixingCoeff_floorEmbed hy hq hτ_le
  · exact discMixingCoeff_succ_le_contMixingCoeff_floorEmbed_of_not_nat hy hq hτ_le hfloor_lt

private lemma ici_zero_eq_iUnion_Ico :
    Set.Ici (0 : ℝ) = ⋃ k : ℕ, Set.Ico (k : ℝ) (k + 1) := by
  ext τ; constructor
  · intro hτ; exact Set.mem_iUnion.mpr ⟨⌊τ⌋₊, Nat.floor_le hτ, Nat.lt_floor_add_one τ⟩
  · rintro ⟨_, ⟨k, rfl⟩, hk, _⟩; exact (Nat.cast_nonneg (α := ℝ) k).trans hk

private lemma pairwise_disjoint_Ico_nat :
    Pairwise (Function.onFun Disjoint fun k : ℕ ↦ Set.Ico (k : ℝ) (k + 1)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_iff]
  intro τ ⟨hi, hj⟩
  have hi' : ⌊τ⌋₊ = i := (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans hi.1)).mpr hi
  have hj' : ⌊τ⌋₊ = j := (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans hj.1)).mpr hj
  exact hij (hi'.symm.trans hj')

private lemma setIntegral_Ico_max_floor (a : ℕ → ℝ) (k : ℕ) :
    ∫ τ in Set.Ico (k : ℝ) (k + 1), max (a ⌊τ⌋₊) (a (⌊τ⌋₊ + 1)) =
      max (a k) (a (k + 1)) := by
  have hcongr : Set.EqOn (fun τ : ℝ ↦ max (a ⌊τ⌋₊) (a (⌊τ⌋₊ + 1)))
      (fun _ ↦ max (a k) (a (k + 1))) (Set.Ico (k : ℝ) (k + 1)) := by
    intro τ hτ
    have hfl : ⌊τ⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hτ.1)).mpr hτ
    dsimp only
    rw [hfl]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_const,
    Real.volume_real_Ico_of_le (by linarith : (k : ℝ) ≤ k + 1), smul_eq_mul]
  ring

private lemma setIntegral_Ico_norm_max_floor {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (k : ℕ) :
    ∫ τ in Set.Ico (k : ℝ) (k + 1), ‖max (a ⌊τ⌋₊) (a (⌊τ⌋₊ + 1))‖ =
      max (a k) (a (k + 1)) := by
  have hnonneg : ∀ τ : ℝ, 0 ≤ max (a ⌊τ⌋₊) (a (⌊τ⌋₊ + 1)) := fun τ ↦
    le_max_of_le_left (ha ⌊τ⌋₊)
  simp_rw [Real.norm_of_nonneg (hnonneg _)]
  exact setIntegral_Ico_max_floor a k

private lemma summable_max_succ {a : ℕ → ℝ} (ha_nonneg : ∀ k, 0 ≤ a k) (ha : Summable a) :
    Summable fun k : ℕ ↦ max (a k) (a (k + 1)) := by
  have ha1 : Summable (fun k : ℕ ↦ a (k + 1)) := ha.comp_injective Nat.succ_injective
  exact Summable.of_nonneg_of_le (fun k ↦ le_max_of_le_left (ha_nonneg k))
    (fun k ↦ max_le_add_of_nonneg (ha_nonneg k) (ha_nonneg (k + 1))) (ha.add ha1)

private lemma integrableOn_max_floor {a : ℕ → ℝ} (ha_nonneg : ∀ k, 0 ≤ a k) (ha : Summable a) :
    IntegrableOn (fun τ : ℝ ↦ max (a ⌊τ⌋₊) (a (⌊τ⌋₊ + 1))) (Set.Ici 0) := by
  rw [ici_zero_eq_iUnion_Ico]
  refine integrableOn_iUnion_of_summable_integral_norm (fun k : ℕ ↦ ?_) ?_
  · have hcongr : Set.EqOn (fun τ : ℝ ↦ max (a ⌊τ⌋₊) (a (⌊τ⌋₊ + 1)))
        (fun _ ↦ max (a k) (a (k + 1))) (Set.Ico (k : ℝ) (k + 1)) := by
      intro τ hτ
      have hfl : ⌊τ⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hτ.1)).mpr hτ
      dsimp only; rw [hfl]
    exact (integrableOn_const (hs := measure_Ico_lt_top.ne)).congr_fun hcongr.symm
      measurableSet_Ico
  · exact (summable_max_succ ha_nonneg ha).congr fun k ↦
      (setIntegral_Ico_norm_max_floor ha_nonneg k).symm

private lemma integral_max_floor_eq_tsum {a : ℕ → ℝ} (ha_nonneg : ∀ k, 0 ≤ a k) (ha : Summable a) :
    ∫ τ in Set.Ici (0 : ℝ), max (a ⌊τ⌋₊) (a (⌊τ⌋₊ + 1)) =
      ∑' k : ℕ, max (a k) (a (k + 1)) := by
  have hint := integrableOn_max_floor ha_nonneg ha
  rw [ici_zero_eq_iUnion_Ico, integral_iUnion (fun _ ↦ measurableSet_Ico) pairwise_disjoint_Ico_nat
    (ici_zero_eq_iUnion_Ico ▸ hint)]
  exact tsum_congr (setIntegral_Ico_max_floor a)

private lemma tsum_succ_le_self {a : ℕ → ℝ} (ha_nonneg : ∀ k, 0 ≤ a k) (ha : Summable a) :
    ∑' k : ℕ, a (k + 1) ≤ ∑' k : ℕ, a k := by
  have ha1 : Summable (fun k : ℕ ↦ a (k + 1)) := ha.comp_injective Nat.succ_injective
  exact ha1.tsum_le_tsum_of_inj Nat.succ Nat.succ_injective
    (fun k _ ↦ ha_nonneg k) (fun _ ↦ le_rfl) ha

/-- Integrability of `contMixingCoeff` on `[0, ∞)` for the piecewise-constant embedding. -/
lemma integrableOn_contMixingCoeff_floorEmbed [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {q : ℝ} (hq : 1 ≤ q) :
    IntegrableOn (contMixingCoeff μ (floorEmbed ℱplus) (floorEmbed y) q) (Set.Ici 0) :=
  MeasureTheory.Integrable.congr
    (integrableOn_max_floor (fun n ↦ discMixingCoeff_nonneg μ ℱplus y q n) (hy.gammaSummable q hq))
    (contMixingCoeff_floorEmbed_ae_eq hy hq).symm

/-- Discrete-to-continuous mixing sum inequality `Γ_{d,q}(y) ≤ Γ_q(floorEmbed y)`. -/
lemma discMixingSum_le_contMixingSum_floorEmbed [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {q : ℝ} (hq : 1 ≤ q) :
    discMixingSum μ ℱplus y q ≤
      contMixingSum μ (floorEmbed ℱplus) (floorEmbed y) q := by
  have h1 := hy.gammaSummable q hq
  have hnn : ∀ k, 0 ≤ discMixingCoeff μ ℱplus y q k := discMixingCoeff_nonneg μ ℱplus y q
  rw [discMixingSum_def, contMixingSum_def,
    MeasureTheory.integral_congr_ae (contMixingCoeff_floorEmbed_ae_eq hy hq),
    integral_max_floor_eq_tsum hnn h1]
  exact h1.tsum_le_tsum (fun _ ↦ le_max_left _ _) (summable_max_succ hnn h1)

/-- Continuous-to-discrete mixing sum inequality `Γ_q(floorEmbed y) ≤ 2 * Γ_{d,q}(y)`. -/
lemma contMixingSum_floorEmbed_le [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {q : ℝ} (hq : 1 ≤ q) :
    contMixingSum μ (floorEmbed ℱplus) (floorEmbed y) q ≤
      2 * discMixingSum μ ℱplus y q := by
  have h1 := hy.gammaSummable q hq
  have h2 : Summable (fun k : ℕ ↦ discMixingCoeff μ ℱplus y q (k + 1)) :=
    h1.comp_injective Nat.succ_injective
  have hnn : ∀ k, 0 ≤ discMixingCoeff μ ℱplus y q k := discMixingCoeff_nonneg μ ℱplus y q
  rw [contMixingSum_def, discMixingSum_def,
    MeasureTheory.integral_congr_ae (contMixingCoeff_floorEmbed_ae_eq hy hq),
    integral_max_floor_eq_tsum hnn h1]
  calc ∑' k : ℕ, max (discMixingCoeff μ ℱplus y q k) (discMixingCoeff μ ℱplus y q (k + 1))
      ≤ ∑' k : ℕ, (discMixingCoeff μ ℱplus y q k + discMixingCoeff μ ℱplus y q (k + 1)) :=
        (summable_max_succ hnn h1).tsum_le_tsum
          (fun k ↦ max_le_add_of_nonneg (hnn k) (hnn (k + 1))) (h1.add h2)
    _ = (∑' k : ℕ, discMixingCoeff μ ℱplus y q k) +
          ∑' k : ℕ, discMixingCoeff μ ℱplus y q (k + 1) := h1.tsum_add h2
    _ ≤ 2 * ∑' k : ℕ, discMixingCoeff μ ℱplus y q k := by
        rw [two_mul]; exact add_le_add le_rfl (tsum_succ_le_self hnn h1)

/-- Joint strong measurability of `(t, ω) ↦ floorEmbed y t ω`. -/
lemma stronglyMeasurable_uncurry_floorEmbed [NormedAddCommGroup E]
    {ℱ : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hℱ : ∀ k : ℕ, ℱ k ≤ mΩ) (hy : ∀ k : ℕ, StronglyMeasurable[ℱ k] (y k)) :
    StronglyMeasurable (Function.uncurry (floorEmbed y)) := by
  let S0 : Set (ℝ × Ω) := Set.Iio (0 : ℝ) ×ˢ Set.univ
  let S : ℕ → Set (ℝ × Ω) := fun k ↦ Set.Ico (k : ℝ) (k + 1) ×ˢ Set.univ
  have hS0 : MeasurableSet S0 := measurableSet_Iio.prod MeasurableSet.univ
  have hS : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦ measurableSet_Ico.prod MeasurableSet.univ
  let f : ℕ → (ℝ × Ω → E) := fun N p ↦
    S0.indicator (fun q ↦ y 0 q.2) p +
      ∑ k ∈ Finset.range N, (S k).indicator (fun q ↦ y k q.2) p
  refine stronglyMeasurable_of_tendsto atTop (f := f) (fun N ↦ ?_)
    (tendsto_pi_nhds.mpr fun ⟨t, ω⟩ ↦ ?_)
  · refine StronglyMeasurable.add ?_ (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_)
    · exact ((hy 0).mono (hℱ 0) |>.comp_measurable measurable_snd).indicator hS0
    · exact ((hy k).mono (hℱ k) |>.comp_measurable measurable_snd).indicator (hS k)
  · rcases lt_or_ge t 0 with ht0 | ht0
    · have hf_const : ∀ N : ℕ, f N (t, ω) = floorEmbed y t ω := fun N ↦ by
        simp only [f, S0, S]
        rw [Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_Iio.mpr ht0) (Set.mem_univ ω))]
        have hsum0 : ∑ k ∈ Finset.range N,
            (Set.Ico (k : ℝ) (k + 1) ×ˢ Set.univ).indicator (fun q ↦ y k q.2) (t, ω) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem ?_ _
          rintro ⟨⟨hk, _⟩, _⟩
          linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [hsum0, add_zero, floorEmbed_apply, Nat.floor_of_nonpos ht0.le]
      exact tendsto_const_nhds.congr fun N ↦ (hf_const N).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (⌊t⌋₊ + 1)] with N hN
      simp only [f, S0, S]
      have h0 : (t, ω) ∉ Set.Iio (0 : ℝ) ×ˢ Set.univ := by
        rintro ⟨ht', _⟩; exact (not_lt_of_ge ht0) ht'
      rw [Set.indicator_of_notMem h0, zero_add]
      rw [Finset.sum_eq_single ⌊t⌋₊]
      · rw [Set.indicator_of_mem (Set.mk_mem_prod
          (Set.mem_Ico.mpr ⟨Nat.floor_le ht0, Nat.lt_floor_add_one t⟩) (Set.mem_univ ω))]
        rfl
      · intro k _ hkne
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨⟨hk1, hk2⟩, _⟩
        exact hkne ((Nat.floor_eq_iff ht0).mpr ⟨hk1, hk2⟩).symm
      · intro hnotmem
        exfalso
        exact hnotmem (Finset.mem_range.mpr (by omega))

/-- Embedding of a discrete-time $L$-mixing process into continuous time via `floorEmbed` is
continuous-time $L$-mixing. -/
lemma isContLMixing_floorEmbed [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) :
    IsContLMixing μ (floorEmbed ℱ) (floorEmbed ℱplus) (floorEmbed y) where
  pastFuture := isContPastFuture_floorEmbed hy.pastFuture
  adapted t _ := hy.adapted ⌊t⌋₊
  jointMeasurable :=
    (stronglyMeasurable_uncurry_floorEmbed hy.pastFuture.le_past hy.adapted).aestronglyMeasurable
  mBounded q hq := by
    rw [contMomentBoundENN_floorEmbed]
    exact hy.mBounded q hq
  gammaIntegrable q hq := integrableOn_contMixingCoeff_floorEmbed hy hq

/-- Zero-mean property is preserved under `floorEmbed`. -/
lemma isZeroMeanCont_floorEmbed [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {y : ℕ → Ω → E} (hy : IsZeroMeanDisc μ y) :
    IsZeroMeanCont μ (floorEmbed y) := by
  intro t _
  exact hy ⌊t⌋₊

end DiscreteLMixing

/-! ### Section 3: Spectral Estimators, Norms, and Convergence Constants -/

section SpectralEstimators

/-- Complexification of a real Euclidean vector in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def toComplexVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (v i : ℂ))

/-- Pointwise evaluation of `toComplexVec`. -/
@[simp] lemma toComplexVec_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    toComplexVec v i = (v i : ℂ) := by rfl

/-- `toComplexVec` is norm-preserving. -/
@[simp] lemma norm_toComplexVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖toComplexVec v‖ = ‖v‖ := by
  simp only [EuclideanSpace.norm_eq, toComplexVec, Complex.norm_real]

/-- `ℝ`-linear isometry bundling `toComplexVec`. -/
noncomputable def toComplexVecₗᵢ (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun := toComplexVec
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp [Complex.real_smul]
  norm_map' := norm_toComplexVec

/-- Evaluation of `toComplexVecₗᵢ`. -/
@[simp] lemma toComplexVecₗᵢ_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    toComplexVecₗᵢ n v = toComplexVec v := by rfl

/-- Outer product `x y^*` of two vectors in `EuclideanSpace ℂ (Fin n)`. -/
def outerProd {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ x i * star (y j)

/-- Pointwise entry of `outerProd`. -/
@[simp] lemma outerProd_apply {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    outerProd x y i j = x i * star (y j) := by rfl

/-- Spectral ($L^2$ operator) norm of a matrix over `ℝ` or `ℂ`. -/
noncomputable def spectralNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) : ℝ :=
  ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) A).toContinuousLinearMap‖

/-- Definitional unfolding of `spectralNorm`. -/
lemma spectralNorm_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    spectralNorm A = ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) A).toContinuousLinearMap‖ := by rfl

open scoped Matrix.Norms.L2Operator in
/-- `spectralNorm` coincides with Mathlib's `Matrix.Norms.L2Operator` norm. -/
lemma spectralNorm_eq_l2OpNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : spectralNorm A = ‖A‖ := by
  rw [spectralNorm_def, Matrix.l2_opNorm_def]
  rfl

/-- Nonnegativity of `spectralNorm`. -/
lemma spectralNorm_nonneg {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : 0 ≤ spectralNorm A := by
  rw [spectralNorm_def]
  exact norm_nonneg _

/-- Triangle inequality for `spectralNorm`. -/
lemma spectralNorm_add_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n 𝕜) : spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  have hadd : (Matrix.toEuclideanLin (𝕜 := 𝕜) (A + B)).toContinuousLinearMap =
      (Matrix.toEuclideanLin (𝕜 := 𝕜) A).toContinuousLinearMap +
        (Matrix.toEuclideanLin (𝕜 := 𝕜) B).toContinuousLinearMap := by
    ext1 x; simp [map_add]
  rw [spectralNorm_def, spectralNorm_def, spectralNorm_def, hadd]
  exact norm_add_le _ _

/-- Homogeneity of `spectralNorm`. -/
lemma spectralNorm_smul {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (c : 𝕜) (A : Matrix m n 𝕜) : spectralNorm (c • A) = ‖c‖ * spectralNorm A := by
  have hsmul : (Matrix.toEuclideanLin (𝕜 := 𝕜) (c • A)).toContinuousLinearMap =
      c • (Matrix.toEuclideanLin (𝕜 := 𝕜) A).toContinuousLinearMap := by
    ext1 x; simp [map_smul]
  rw [spectralNorm_def, spectralNorm_def, hsmul, norm_smul]

section FrobeniusBridge

open scoped Matrix.Norms.Frobenius

/-- Spectral norm is bounded above by the Frobenius norm. -/
lemma spectralNorm_le_frobeniusNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) : spectralNorm A ≤ ‖A‖ := by
  rw [spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', ← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (norm_nonneg A) (norm_nonneg x)), mul_pow,
    EuclideanSpace.norm_sq_eq]
  have hfro_sq : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def]
    simp_rw [Real.rpow_two]
    rw [← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hfro_sq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  gcongr with i
  have hrow : ((Matrix.toEuclideanLin (𝕜 := 𝕜) A) x) i = ∑ j : n, A i j * x j := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hrow]
  have hmul : ‖∑ j : n, A i j * x j‖ ^ 2 ≤
      (∑ j : n, ‖A i j‖ ^ 2) * ∑ j : n, ‖x j‖ ^ 2 := by
    calc ‖∑ j : n, A i j * x j‖ ^ 2
        ≤ (∑ j : n, ‖A i j * x j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ j : n, ‖A i j‖ * ‖x j‖) ^ 2 := by simp_rw [norm_mul]
      _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * ∑ j : n, ‖x j‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x j‖)
  simpa using hmul

/-- Frobenius norm of an outer product: `‖outerProd x y‖ = ‖x‖ * ‖y‖`. -/
@[simp] lemma norm_outerProd_frobenius {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    ‖outerProd x y‖ = ‖x‖ * ‖y‖ := by
  rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp_rw [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  congr 1
  simp only [outerProd_apply, norm_mul, norm_star, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

/-- Isometric `ℂ`-linear equivalence between Frobenius matrices `Matrix (Fin n) (Fin n) ℂ` and
`EuclideanSpace ℂ (Fin n × Fin n)`. -/
noncomputable def matrixFrobeniusEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × Fin n) where
  toFun A := WithLp.toLp 2 fun p ↦ A p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv A := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' A B := by ext ⟨i, j⟩; rfl
  map_smul' c A := by ext ⟨i, j⟩; rfl
  norm_map' A := by
    change ‖WithLp.toLp 2 (fun p : Fin n × Fin n ↦ A p.1 p.2)‖ = ‖A‖
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    simp [Fintype.sum_prod_type]

/-- Forward evaluation of `matrixFrobeniusEquiv`. -/
@[simp] lemma matrixFrobeniusEquiv_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin n × Fin n) :
    matrixFrobeniusEquiv n A p = A p.1 p.2 := by rfl

/-- Inverse evaluation of `matrixFrobeniusEquiv`. -/
@[simp] lemma matrixFrobeniusEquiv_symm_apply {n : ℕ}
    (v : EuclideanSpace ℂ (Fin n × Fin n)) (i j : Fin n) :
    (matrixFrobeniusEquiv n).symm v i j = v (i, j) := by rfl

end FrobeniusBridge

/-- Bartlett complex Fourier weights `w_k(s) = M^{-1/2} e^{-2π i k s}`. -/
noncomputable def bartlettFourierWeight (M : ℕ) (s : ℝ) (k : Fin M) : ℂ :=
  ((Real.sqrt M : ℝ)⁻¹ : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * s * (k : ℕ)))

/-- Definitional unfolding of `bartlettFourierWeight`. -/
lemma bartlettFourierWeight_def (M : ℕ) (s : ℝ) (k : Fin M) :
    bartlettFourierWeight M s k =
      ((Real.sqrt M : ℝ)⁻¹ : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * s * (k : ℕ))) := by
  rfl

/-- Bartlett weights have unit Euclidean norm when `1 ≤ M`. -/
lemma sum_norm_sq_bartlettFourierWeight {M : ℕ} (hM : 1 ≤ M) (s : ℝ) :
    ∑ k : Fin M, ‖bartlettFourierWeight M s k‖ ^ 2 = 1 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hexp : ∀ k : Fin M,
      ‖Complex.exp (-Complex.I * (2 * Real.pi * s * (k : ℕ)))‖ = 1 := by
    intro k
    rw [show -Complex.I * (2 * Real.pi * s * (k : ℕ)) =
        (-(2 * Real.pi * s * (k : ℕ)) : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hterm : ∀ k : Fin M, ‖bartlettFourierWeight M s k‖ ^ 2 = (M : ℝ)⁻¹ := by
    intro k
    rw [bartlettFourierWeight_def, norm_mul, hexp k, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg M), inv_pow, Real.sq_sqrt hM0.le]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hM0.ne']

/-- Welch complex Fourier weights `w_k(s) = (v_k / ‖v‖_2) e^{-2π i k s}`. -/
noncomputable def welchFourierWeight {M : ℕ} (v : Fin M → ℝ) (s : ℝ) (k : Fin M) : ℂ :=
  ((v k / ‖WithLp.toLp 2 v‖ : ℝ) : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * s * (k : ℕ)))

/-- Definitional unfolding of `welchFourierWeight`. -/
lemma welchFourierWeight_def {M : ℕ} (v : Fin M → ℝ) (s : ℝ) (k : Fin M) :
    welchFourierWeight v s k =
      ((v k / ‖WithLp.toLp 2 v‖ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (2 * Real.pi * s * (k : ℕ))) := by rfl

/-- Welch weights have unit Euclidean norm when `v ≠ 0`. -/
lemma sum_norm_sq_welchFourierWeight {M : ℕ} {v : Fin M → ℝ} (hv : v ≠ 0) (s : ℝ) :
    ∑ k : Fin M, ‖welchFourierWeight v s k‖ ^ 2 = 1 := by
  have hv_norm : ‖WithLp.toLp 2 v‖ ≠ 0 := by
    intro h0
    apply hv
    ext k
    have : WithLp.toLp 2 v = 0 := norm_eq_zero.mp h0
    simpa using congr_fun (congrArg WithLp.ofLp this) k
  have hsum_ne : ∑ i : Fin M, v i ^ 2 ≠ 0 := by
    simpa [EuclideanSpace.norm_sq_eq] using pow_ne_zero 2 hv_norm
  have hexp : ∀ k : Fin M,
      ‖Complex.exp (-Complex.I * (2 * Real.pi * s * (k : ℕ)))‖ = 1 := by
    intro k
    rw [show -Complex.I * (2 * Real.pi * s * (k : ℕ)) =
        (-(2 * Real.pi * s * (k : ℕ)) : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hterm : ∀ k : Fin M, ‖welchFourierWeight v s k‖ ^ 2 = v k ^ 2 / ‖WithLp.toLp 2 v‖ ^ 2 := by
    intro k
    rw [welchFourierWeight_def, norm_mul, hexp k, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, div_pow]
  simp_rw [hterm, ← Finset.sum_div, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    div_self hsum_ne]

/-- Windowed Fourier vector `ŷ_i = ∑_{k=0}^{M-1} w_k y[iK + k]` in `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def spectralVec {Ω : Type*} {n : ℕ}
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (w : Fin M → ℂ) (i : ℕ) (ω : Ω) :
    EuclideanSpace ℂ (Fin n) :=
  ∑ k : Fin M, w k • toComplexVec (y (i * K + k) ω)

/-- Definitional unfolding of `spectralVec`. -/
lemma spectralVec_def {Ω : Type*} {n : ℕ}
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (w : Fin M → ℂ) (i : ℕ) (ω : Ω) :
    spectralVec y M K w i ω = ∑ k : Fin M, w k • toComplexVec (y (i * K + k) ω) := by rfl

/-- Outer-product spectral data matrix `z_i = ŷ_i ŷ_i^*`. -/
noncomputable def spectralMatrix {Ω : Type*} {n : ℕ}
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (w : Fin M → ℂ) (i : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℂ :=
  outerProd (spectralVec y M K w i ω) (spectralVec y M K w i ω)

/-- Definitional unfolding of `spectralMatrix`. -/
lemma spectralMatrix_def {Ω : Type*} {n : ℕ}
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (w : Fin M → ℂ) (i : ℕ) (ω : Ω) :
    spectralMatrix y M K w i ω =
      outerProd (spectralVec y M K w i ω) (spectralVec y M K w i ω) := by rfl

/-- Batch spectrum estimator `Φ̂_L = L⁻¹ ∑_{i=0}^{L-1} z_i` (with `Φ̂_0 = 0`). -/
noncomputable def spectralEstimator {Ω : Type*} {n : ℕ}
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (w : Fin M → ℂ) (L : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((L : ℂ)⁻¹) • ∑ i ∈ Finset.range L, spectralMatrix y M K w i ω

/-- Definitional unfolding of `spectralEstimator`. -/
lemma spectralEstimator_def {Ω : Type*} {n : ℕ}
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (w : Fin M → ℂ) (L : ℕ) (ω : Ω) :
    spectralEstimator y M K w L ω =
      ((L : ℂ)⁻¹) • ∑ i ∈ Finset.range L, spectralMatrix y M K w i ω := by rfl

/-- Iterative estimator update `x_{k+1} = x_k + (k + 1)⁻¹ (z_k - x_k)` with `x_0 = 0`. -/
noncomputable def iterSpectralEstimator {n : ℕ} (z : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => 0
  | k + 1 => iterSpectralEstimator z k + (((k + 1 : ℂ)⁻¹) • (z k - iterSpectralEstimator z k))

/-- Base case of `iterSpectralEstimator`. -/
@[simp] lemma iterSpectralEstimator_zero {n : ℕ} (z : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    iterSpectralEstimator z 0 = 0 := by rfl

/-- Recursive step of `iterSpectralEstimator`. -/
@[simp] lemma iterSpectralEstimator_succ {n : ℕ} (z : ℕ → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    iterSpectralEstimator z (k + 1) =
      iterSpectralEstimator z k + (((k + 1 : ℂ)⁻¹) • (z k - iterSpectralEstimator z k)) := by
  rfl

/-- Equivalence of iterative and batch forms: `iterSpectralEstimator z k = k⁻¹ ∑_{i<k} z i`. -/
theorem iterSpectralEstimator_eq_avg {n : ℕ} (z : ℕ → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    iterSpectralEstimator z k = ((k : ℂ)⁻¹) • ∑ i ∈ Finset.range k, z i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterSpectralEstimator_succ, ih, Finset.sum_range_succ, smul_add]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      have hk1C : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp [hkC, hk1C]
      ring

/-- Second-order stationarity of `y` with autocovariance sequence
`R : ℤ → Matrix (Fin n) (Fin n) ℝ`. -/
def IsSecondOrderStationary {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (R : ℤ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (i j : ℕ) (a b : Fin n), ∫ ω, y i ω a * y j ω b ∂μ = R ((i : ℤ) - (j : ℤ)) a b

/-- Unfolding equivalence for `IsSecondOrderStationary`. -/
lemma isSecondOrderStationary_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {R : ℤ → Matrix (Fin n) (Fin n) ℝ} :
    IsSecondOrderStationary μ y R ↔
      ∀ (i j : ℕ) (a b : Fin n), ∫ ω, y i ω a * y j ω b ∂μ = R ((i : ℤ) - (j : ℤ)) a b := by
  rfl

/-- Power spectral density `Φ(s) = ∑'_{k : ℤ} e^{-2π i s k} R[k]`. -/
noncomputable def powerSpectralDensity {n : ℕ} (R : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑' k : ℤ, Complex.exp (-Complex.I * (2 * Real.pi * s * k)) • (R k).map Complex.ofReal

/-- Definitional unfolding of `powerSpectralDensity`. -/
lemma powerSpectralDensity_def {n : ℕ} (R : ℤ → Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    powerSpectralDensity R s =
      ∑' k : ℤ, Complex.exp (-Complex.I * (2 * Real.pi * s * k)) • (R k).map Complex.ofReal := by
  rfl

/-- Under `IsSecondOrderStationary`, the expected outer-product matrix `𝔼[z_i]` is independent of
`i` and equals `∑ k₁ k₂, w k₁ * star (w k₂) * R[k₁ - k₂]`. -/
lemma IsSecondOrderStationary.integral_spectralMatrix_apply {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ} (hstat : IsSecondOrderStationary μ y R)
    (hy_int : ∀ i j a b, Integrable (fun ω ↦ y i ω a * y j ω b) μ)
    (M K : ℕ) (w : Fin M → ℂ) (i : ℕ) (a b : Fin n) :
    ∫ ω, spectralMatrix y M K w i ω a b ∂μ =
      ∑ k₁ : Fin M, ∑ k₂ : Fin M,
        (w k₁ * star (w k₂)) * (R ((k₁ : ℤ) - (k₂ : ℤ)) a b : ℂ) := by
  have hexp : ∀ ω, spectralMatrix y M K w i ω a b =
      ∑ k₁ : Fin M, ∑ k₂ : Fin M,
        (w k₁ * star (w k₂)) * ((y (i * K + k₁) ω a * y (i * K + k₂) ω b : ℝ) : ℂ) := by
    intro ω
    rw [spectralMatrix_def, outerProd_apply, spectralVec_def]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      toComplexVec_apply, star_sum, star_mul']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum _ fun k₁ _ ↦
    MeasureTheory.integrable_finsetSum _ fun k₂ _ ↦ ((hy_int _ _ a b).ofReal.const_mul _)]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun k₂ _ ↦ ((hy_int _ _ a b).ofReal.const_mul _)]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [integral_const_mul, integral_complex_ofReal, hstat,
    show ((i * K + (k₁ : ℕ) : ℕ) : ℤ) - ((i * K + (k₂ : ℕ) : ℕ) : ℤ) =
      (k₁ : ℤ) - (k₂ : ℤ) by push_cast; ring]

/-- Under `IsSecondOrderStationary`, `𝔼[z_i] = 𝔼[z_0]` for all `i`. -/
lemma IsSecondOrderStationary.integral_spectralMatrix_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ} (hstat : IsSecondOrderStationary μ y R)
    (hy_int : ∀ i j a b, Integrable (fun ω ↦ y i ω a * y j ω b) μ)
    (M K : ℕ) (w : Fin M → ℂ) (i : ℕ) :
    (Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w i ω a b ∂μ) =
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ := by
  ext a b
  simp only [Matrix.of_apply, hstat.integral_spectralMatrix_apply hy_int]

/-- Constant `b_q` from Theorem 1 of `arXiv:2410.02951v2`. -/
noncomputable def paperBq (M K : ℕ) (q M4q G4q : ℝ) : ℝ :=
  3 * (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.sqrt (3 * (2 * q - 1)) *
    ((4 * q - 1) * M4q * G4q) ^ ((3 : ℝ) / 4) *
    Real.sqrt (4 * ((M : ℝ) / K) * Real.sqrt (2 * (4 * q - 1) * M4q * G4q) + 2 * G4q) +
    32 * (4 * q - 1) * M4q * G4q

/-- Definitional unfolding of `paperBq`. -/
lemma paperBq_def (M K : ℕ) (q M4q G4q : ℝ) :
    paperBq M K q M4q G4q =
      3 * (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.sqrt (3 * (2 * q - 1)) *
        ((4 * q - 1) * M4q * G4q) ^ ((3 : ℝ) / 4) *
        Real.sqrt (4 * ((M : ℝ) / K) * Real.sqrt (2 * (4 * q - 1) * M4q * G4q) + 2 * G4q) +
        32 * (4 * q - 1) * M4q * G4q := by rfl

/-- Nonnegativity of `paperBq` when `1 ≤ q`, `0 ≤ M4q`, and `0 ≤ G4q`. -/
lemma paperBq_nonneg {M K : ℕ} {q M4q G4q : ℝ} (hq : 1 ≤ q) (hM : 0 ≤ M4q) (hG : 0 ≤ G4q) :
    0 ≤ paperBq M K q M4q G4q := by
  rw [paperBq_def]
  have h4q : 0 ≤ 4 * q - 1 := by linarith
  have hprod : 0 ≤ (4 * q - 1) * M4q * G4q := mul_nonneg (mul_nonneg h4q hM) hG
  positivity

/-- Repaired constant `b_q` fixing the Welch overlap factor and mixing-sum homogeneity. -/
noncomputable def repairedBq (M K : ℕ) (q M4q G4q : ℝ) : ℝ :=
  16 * Real.sqrt (3 * (2 * q - 1) * (4 * q - 1)) *
    Real.sqrt (M4q * G4q * Real.sqrt (2 * (4 * q - 1) * M4q * G4q) *
      (4 * ((Nat.ceil (((M : ℝ) - 1) / K) : ℕ) : ℝ) *
        Real.sqrt (2 * (4 * q - 1) * M4q * G4q) +
        ((Nat.ceil ((M : ℝ) / K) : ℕ) : ℝ) * G4q))

/-- Definitional unfolding of `repairedBq`. -/
lemma repairedBq_def (M K : ℕ) (q M4q G4q : ℝ) :
    repairedBq M K q M4q G4q =
      16 * Real.sqrt (3 * (2 * q - 1) * (4 * q - 1)) *
        Real.sqrt (M4q * G4q * Real.sqrt (2 * (4 * q - 1) * M4q * G4q) *
          (4 * ((Nat.ceil (((M : ℝ) - 1) / K) : ℕ) : ℝ) *
            Real.sqrt (2 * (4 * q - 1) * M4q * G4q) +
            ((Nat.ceil ((M : ℝ) / K) : ℕ) : ℝ) * G4q)) := by rfl

end SpectralEstimators

end Papers.arxiv_2410_02951
