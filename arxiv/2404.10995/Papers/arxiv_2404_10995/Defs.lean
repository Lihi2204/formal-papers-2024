module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, Hoi-To Wai,
"Clipped SGD Algorithms for Performative Prediction: Tight Bounds for Clipping Bias and Remedies",
arXiv:2404.10995 (v2), https://arxiv.org/abs/2404.10995. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.Performative.Clipped
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.MonteCarlo.Ergodicity
import TauCeti.Analysis.Convex.Strong

/-!
# Problem Setup and Standing Assumptions (A1–A8)

Problem setup, decoupled expected performative objectives, performative stability bridges
(Definitions 1 & 2), and standing assumptions A1–A8 for *Clipped SGD Algorithms for Performative
Prediction: Tight Bounds for Clipping Bias and Remedies* (Qiang Li, Michal Yemini, and Hoi-To Wai,
`arXiv:2404.10995v2`).

## Main declarations

- **Expected performative objectives and stability (`eq:convention`, Definitions 1 & 2)**:
  `expectedLoss`, `expectedGrad`, `isPerformativeStable_iff_expectedLoss`,
  `isStationaryPerformativeStable_iff_expectedGrad`,
  `isPerformativeStable_of_isStationaryPerformativeStable_of_univ`,
  `isPerformativeStable_iff_isStationaryPerformativeStable_of_univ`.
- **Assumptions A1–A8 (`ass:scvx`, `assu:lips`, `assu:bndgrd`, `assu:var-ncvx`, `assu:w1`,
  `assu:tv`, `assu:bd_loss`, `assu:et`)**:
  `IsExpectedStronglyConvex`, `isExpectedStronglyConvex_of_pointwise`,
  `HasLipschitzLossGrad`, `HasBoundedLossGrad`, `HasCoupledBoundedLossGrad`,
  `HasBoundedLossGrad.hasCoupledBoundedLossGrad`, `norm_expectedGrad_le_of_hasBoundedLossGrad`,
  `norm_expectedGrad_diag_le_of_hasCoupledBoundedLossGrad`, `norm_sub_performativeStable_le`,
  `HasAffineGradVariance`, `integral_norm_sq_grad_le_of_hasAffineGradVariance`,
  `IsW1SensitiveOn`, `isW1SensitiveOn_univ_iff`,
  `IsTVSensitiveOn`, `isTVSensitiveOn_univ_iff_isTVSensitive`,
  `abs_expectedLoss_sub_expectedLoss_le_of_isTVSensitiveOn`,
  `HasBoundedLoss`, `HasBoundedErrorSecondMoment`.
-/

@[expose] public section

namespace Papers.arxiv_2404_10995

open Filter MeasureTheory Performative ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Expected decoupled performative loss, gradient, and stability bridges -/

section ExpectedObjectives

/-- Expected decoupled performative loss `f(θ₁, θ₂) := 𝔼_{Z ~ D(θ₂)} [ℓ(θ₁; Z)]`
(`eq:convention`). -/
noncomputable def expectedLoss {E Z : Type*} [MeasurableSpace Z] (D : E → Measure Z)
    (ℓ : E → Z → ℝ) (θ₁ θ₂ : E) : ℝ :=
  ∫ z, ℓ θ₁ z ∂(D θ₂)

/-- Function-level unfolding of `expectedLoss`. -/
theorem expectedLoss_def {E Z : Type*} [MeasurableSpace Z] (D : E → Measure Z)
    (ℓ : E → Z → ℝ) :
    expectedLoss D ℓ = fun θ₁ θ₂ ↦ ∫ z, ℓ θ₁ z ∂(D θ₂) :=
  rfl

/-- Pointwise evaluation of `expectedLoss`. -/
@[simp, grind =]
theorem expectedLoss_apply {E Z : Type*} [MeasurableSpace Z] (D : E → Measure Z)
    (ℓ : E → Z → ℝ) (θ₁ θ₂ : E) :
    expectedLoss D ℓ θ₁ θ₂ = ∫ z, ℓ θ₁ z ∂(D θ₂) :=
  rfl

/-- Expected decoupled performative gradient `∇f(θ₁; θ₂) := 𝔼_{Z ~ D(θ₂)} [g(θ₁; Z)]`. -/
noncomputable def expectedGrad {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (D : E → Measure Z) (g : E → Z → E) (θ₁ θ₂ : E) : E :=
  ∫ z, g θ₁ z ∂(D θ₂)

/-- Function-level unfolding of `expectedGrad`. -/
theorem expectedGrad_def {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (D : E → Measure Z) (g : E → Z → E) :
    expectedGrad D g = fun θ₁ θ₂ ↦ ∫ z, g θ₁ z ∂(D θ₂) :=
  rfl

/-- Pointwise evaluation of `expectedGrad`. -/
@[simp, grind =]
theorem expectedGrad_apply {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (D : E → Measure Z) (g : E → Z → E) (θ₁ θ₂ : E) :
    expectedGrad D g θ₁ θ₂ = ∫ z, g θ₁ z ∂(D θ₂) :=
  rfl

/-- **Definition 1 (`def:ps`)**: characterization of `Performative.IsPerformativeStableOn` in terms
of `expectedLoss`. -/
theorem isPerformativeStable_iff_expectedLoss {E Z : Type*} [MeasurableSpace Z] (X : Set E)
    (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ : E) :
    IsPerformativeStableOn X D ℓ θ ↔ θ ∈ X ∧ IsMinOn (fun x ↦ expectedLoss D ℓ x θ) X θ := by
  simp only [isPerformativeStableOn_iff, decoupledRisk_def, expectedLoss_apply]

/-- **Definition 2 (`def:sps`)**: characterization of
`Performative.IsStationaryPerformativeStable` in terms of `expectedGrad`. -/
theorem isStationaryPerformativeStable_iff_expectedGrad {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Z] (X : Set E) (D : E → Measure Z) (g : E → Z → E)
    (θ : E) :
    IsStationaryPerformativeStable X D g θ ↔ θ ∈ X ∧ expectedGrad D g θ θ = 0 := by
  simp only [isStationaryPerformativeStable_iff, expectedGrad_apply]

/-- A stationary performatively stable point on `Set.univ` recovers performative stability under
`μ`-strong convexity (`0 ≤ μ`) of `expectedLoss D ℓ · θ` with Fréchet gradient
`expectedGrad D g θ θ` (`main_arxiv.tex` line 229). -/
theorem isPerformativeStable_of_isStationaryPerformativeStable_of_univ {E Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Z] {D : E → Measure Z}
    {ℓ : E → Z → ℝ} {g : E → Z → E} {μ : ℝ} {θ : E} (hμ : 0 ≤ μ)
    (hconv : StrongConvexOn Set.univ μ (fun x ↦ expectedLoss D ℓ x θ))
    (hf : HasFDerivAt (fun x ↦ expectedLoss D ℓ x θ) (innerSL ℝ (expectedGrad D g θ θ)) θ)
    (hsps : IsStationaryPerformativeStable Set.univ D g θ) :
    IsPerformativeStableOn Set.univ D ℓ θ := by
  rw [isStationaryPerformativeStable_iff_expectedGrad] at hsps
  rw [isPerformativeStable_iff_expectedLoss]
  refine ⟨mem_univ θ, isMinOn_of_isFirstOrderOptimalOn hμ hconv hf ?_⟩
  rw [isFirstOrderOptimalOn_iff]
  refine ⟨mem_univ θ, fun y _ ↦ ?_⟩
  rw [hsps.2, inner_zero_left]

/-- Equivalence between performative stability and stationary performative stability on `Set.univ`
under convexity (`0 ≤ μ`). -/
theorem isPerformativeStable_iff_isStationaryPerformativeStable_of_univ {E Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Z] {D : E → Measure Z}
    {ℓ : E → Z → ℝ} {g : E → Z → E} {μ : ℝ} {θ : E} (hμ : 0 ≤ μ)
    (hconv : StrongConvexOn Set.univ μ (fun x ↦ expectedLoss D ℓ x θ))
    (hf : HasFDerivAt (fun x ↦ expectedLoss D ℓ x θ) (innerSL ℝ (expectedGrad D g θ θ)) θ) :
    IsPerformativeStableOn Set.univ D ℓ θ ↔ IsStationaryPerformativeStable Set.univ D g θ :=
  ⟨fun hps ↦ hps.isStationaryPerformativeStable_of_univ hf,
    isPerformativeStable_of_isStationaryPerformativeStable_of_univ hμ hconv hf⟩

end ExpectedObjectives

/-! ### Standing Assumptions A1–A8 -/

section Assumptions

/-- **Assumption A1 (`ass:scvx`)**: `0 < μ`, `X` is convex, and for every `θ_bar ∈ X`, the
decoupled expected loss `θ ↦ expectedLoss D ℓ θ θ_bar` is `μ`-strongly convex on `X` with
Fréchet gradient `expectedGrad D g θ θ_bar` at every `θ ∈ X`. -/
def IsExpectedStronglyConvex {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Z] (X : Set E) (D : E → Measure Z) (ℓ : E → Z → ℝ) (g : E → Z → E)
    (μ : ℝ) : Prop :=
  0 < μ ∧ Convex ℝ X ∧
    ∀ θ_bar ∈ X,
      StrongConvexOn X μ (fun θ ↦ expectedLoss D ℓ θ θ_bar) ∧
      ∀ θ ∈ X,
        HasFDerivAt (fun x ↦ expectedLoss D ℓ x θ_bar) (innerSL ℝ (expectedGrad D g θ θ_bar)) θ

/-- Definitional unfolding of `IsExpectedStronglyConvex`. -/
theorem isExpectedStronglyConvex_def {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Z] (X : Set E) (D : E → Measure Z) (ℓ : E → Z → ℝ) (g : E → Z → E)
    (μ : ℝ) :
    IsExpectedStronglyConvex X D ℓ g μ ↔
      0 < μ ∧ Convex ℝ X ∧
        ∀ θ_bar ∈ X,
          StrongConvexOn X μ (fun θ ↦ expectedLoss D ℓ θ θ_bar) ∧
          ∀ θ ∈ X,
            HasFDerivAt (fun x ↦ expectedLoss D ℓ x θ_bar)
              (innerSL ℝ (expectedGrad D g θ θ_bar)) θ :=
  Iff.rfl

@[simp, grind =]
theorem isExpectedStronglyConvex_iff {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Z] {X : Set E} {D : E → Measure Z} {ℓ : E → Z → ℝ} {g : E → Z → E}
    {μ : ℝ} :
    IsExpectedStronglyConvex X D ℓ g μ ↔
      0 < μ ∧ Convex ℝ X ∧
        ∀ θ_bar ∈ X,
          StrongConvexOn X μ (fun θ ↦ expectedLoss D ℓ θ θ_bar) ∧
          ∀ θ ∈ X,
            HasFDerivAt (fun x ↦ expectedLoss D ℓ x θ_bar)
              (innerSL ℝ (expectedGrad D g θ θ_bar)) θ :=
  Iff.rfl

theorem IsExpectedStronglyConvex.pos {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Z] {X : Set E} {D : E → Measure Z} {ℓ : E → Z → ℝ} {g : E → Z → E}
    {μ : ℝ} (h : IsExpectedStronglyConvex X D ℓ g μ) : 0 < μ :=
  h.1

theorem IsExpectedStronglyConvex.convex {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Z] {X : Set E} {D : E → Measure Z} {ℓ : E → Z → ℝ}
    {g : E → Z → E} {μ : ℝ} (h : IsExpectedStronglyConvex X D ℓ g μ) : Convex ℝ X :=
  h.2.1

theorem IsExpectedStronglyConvex.strongConvexOn {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Z] {X : Set E} {D : E → Measure Z} {ℓ : E → Z → ℝ}
    {g : E → Z → E} {μ : ℝ} (h : IsExpectedStronglyConvex X D ℓ g μ) {θ_bar : E}
    (hθ_bar : θ_bar ∈ X) :
    StrongConvexOn X μ (fun θ ↦ expectedLoss D ℓ θ θ_bar) :=
  (h.2.2 θ_bar hθ_bar).1

theorem IsExpectedStronglyConvex.hasFDerivAt {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Z] {X : Set E} {D : E → Measure Z} {ℓ : E → Z → ℝ}
    {g : E → Z → E} {μ : ℝ} (h : IsExpectedStronglyConvex X D ℓ g μ) {θ_bar θ : E}
    (hθ_bar : θ_bar ∈ X) (hθ : θ ∈ X) :
    HasFDerivAt (fun x ↦ expectedLoss D ℓ x θ_bar) (innerSL ℝ (expectedGrad D g θ θ_bar)) θ :=
  (h.2.2 θ_bar hθ_bar).2 θ hθ

/-- Tangent lower bound from A1: for `θ_bar, θ, θ' ∈ X`,
`expectedLoss D ℓ θ θ_bar + ⟪expectedGrad D g θ θ_bar, θ' - θ⟫_ℝ + (μ / 2) * ‖θ' - θ‖ ^ 2 ≤
expectedLoss D ℓ θ' θ_bar`. -/
theorem IsExpectedStronglyConvex.tangent_le {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Z] {X : Set E} {D : E → Measure Z} {ℓ : E → Z → ℝ}
    {g : E → Z → E} {μ : ℝ} (h : IsExpectedStronglyConvex X D ℓ g μ) {θ_bar θ θ' : E}
    (hθ_bar : θ_bar ∈ X) (hθ : θ ∈ X) (hθ' : θ' ∈ X) :
    expectedLoss D ℓ θ θ_bar + ⟪expectedGrad D g θ θ_bar, θ' - θ⟫_ℝ + (μ / 2) * ‖θ' - θ‖ ^ 2 ≤
      expectedLoss D ℓ θ' θ_bar := by
  simpa only [innerSL_apply_apply] using
    (h.strongConvexOn hθ_bar).add_add_le_of_hasFDerivWithinAt hθ hθ'
      (h.hasFDerivAt hθ_bar hθ).hasFDerivWithinAt

/-- Monotonicity of expected gradients from A1:
`μ * ‖θ₁ - θ₂‖ ^ 2 ≤ ⟪expectedGrad D g θ₁ θ_bar - expectedGrad D g θ₂ θ_bar, θ₁ - θ₂⟫_ℝ`. -/
theorem IsExpectedStronglyConvex.grad_inner_le {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Z] {X : Set E} {D : E → Measure Z} {ℓ : E → Z → ℝ}
    {g : E → Z → E} {μ : ℝ} (h : IsExpectedStronglyConvex X D ℓ g μ) {θ_bar θ₁ θ₂ : E}
    (hθ_bar : θ_bar ∈ X) (hθ₁ : θ₁ ∈ X) (hθ₂ : θ₂ ∈ X) :
    μ * ‖θ₁ - θ₂‖ ^ 2 ≤
      ⟪expectedGrad D g θ₁ θ_bar - expectedGrad D g θ₂ θ_bar, θ₁ - θ₂⟫_ℝ :=
  strongConvexOn_grad_inner_le (h.strongConvexOn hθ_bar) hθ₁ hθ₂
    (h.hasFDerivAt hθ_bar hθ₁) (h.hasFDerivAt hθ_bar hθ₂)

/-- Constructor for `IsExpectedStronglyConvex` from pointwise `StrongConvexOn` of `ℓ · z` via
`Performative.strongConvexOn_integral` and Fréchet differentiability of expected loss. -/
theorem isExpectedStronglyConvex_of_pointwise {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Z] {X : Set E} {D : E → Measure Z}
    {ℓ : E → Z → ℝ} {g : E → Z → E} {μ : ℝ} (hμ : 0 < μ) (hX : Convex ℝ X)
    [∀ θ_bar, IsProbabilityMeasure (D θ_bar)]
    (hℓ_sc : ∀ z : Z, StrongConvexOn X μ (fun θ ↦ ℓ θ z))
    (hintℓ : ∀ θ_bar ∈ X, ∀ θ ∈ X, Integrable (ℓ θ) (D θ_bar))
    (hfderiv : ∀ θ_bar ∈ X, ∀ θ ∈ X,
      HasFDerivAt (fun x ↦ expectedLoss D ℓ x θ_bar) (innerSL ℝ (expectedGrad D g θ θ_bar)) θ) :
    IsExpectedStronglyConvex X D ℓ g μ := by
  refine ⟨hμ, hX, fun θ_bar hθ_bar ↦ ⟨?_, hfderiv θ_bar hθ_bar⟩⟩
  simpa only [expectedLoss_def] using
    strongConvexOn_integral hX hℓ_sc fun θ hθ ↦ hintℓ θ_bar hθ_bar θ hθ

/-- **Assumption A2 (`assu:lips`)**: `0 ≤ L`, `ℓ · z` has Fréchet gradient `g θ z` everywhere,
`‖g θ₁ z₁ - g θ₂ z₂‖ ≤ L * (‖θ₁ - θ₂‖ + dist z₁ z₂)` on `X × Z`, and `ℓ_star ≤ ℓ θ z` on
`X × Z`. -/
def HasLipschitzLossGrad {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace Z] (X : Set E) (ℓ : E → Z → ℝ) (g : E → Z → E) (L ℓ_star : ℝ) : Prop :=
  0 ≤ L ∧
    (∀ θ : E, ∀ z : Z, HasFDerivAt (fun x ↦ ℓ x z) (innerSL ℝ (g θ z)) θ) ∧
    (∀ θ₁ ∈ X, ∀ θ₂ ∈ X, ∀ z₁ z₂ : Z, ‖g θ₁ z₁ - g θ₂ z₂‖ ≤ L * (‖θ₁ - θ₂‖ + dist z₁ z₂)) ∧
    (∀ θ ∈ X, ∀ z : Z, ℓ_star ≤ ℓ θ z)

/-- Definitional unfolding of `HasLipschitzLossGrad`. -/
theorem hasLipschitzLossGrad_def {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace Z] (X : Set E) (ℓ : E → Z → ℝ) (g : E → Z → E) (L ℓ_star : ℝ) :
    HasLipschitzLossGrad X ℓ g L ℓ_star ↔
      0 ≤ L ∧
        (∀ θ : E, ∀ z : Z, HasFDerivAt (fun x ↦ ℓ x z) (innerSL ℝ (g θ z)) θ) ∧
        (∀ θ₁ ∈ X, ∀ θ₂ ∈ X, ∀ z₁ z₂ : Z, ‖g θ₁ z₁ - g θ₂ z₂‖ ≤ L * (‖θ₁ - θ₂‖ + dist z₁ z₂)) ∧
        (∀ θ ∈ X, ∀ z : Z, ℓ_star ≤ ℓ θ z) :=
  Iff.rfl

@[simp, grind =]
theorem hasLipschitzLossGrad_iff {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace Z] {X : Set E} {ℓ : E → Z → ℝ} {g : E → Z → E} {L ℓ_star : ℝ} :
    HasLipschitzLossGrad X ℓ g L ℓ_star ↔
      0 ≤ L ∧
        (∀ θ : E, ∀ z : Z, HasFDerivAt (fun x ↦ ℓ x z) (innerSL ℝ (g θ z)) θ) ∧
        (∀ θ₁ ∈ X, ∀ θ₂ ∈ X, ∀ z₁ z₂ : Z, ‖g θ₁ z₁ - g θ₂ z₂‖ ≤ L * (‖θ₁ - θ₂‖ + dist z₁ z₂)) ∧
        (∀ θ ∈ X, ∀ z : Z, ℓ_star ≤ ℓ θ z) :=
  Iff.rfl

theorem HasLipschitzLossGrad.nonneg {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace Z] {X : Set E} {ℓ : E → Z → ℝ} {g : E → Z → E} {L ℓ_star : ℝ}
    (h : HasLipschitzLossGrad X ℓ g L ℓ_star) : 0 ≤ L :=
  h.1

theorem HasLipschitzLossGrad.hasFDerivAt {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [PseudoMetricSpace Z] {X : Set E} {ℓ : E → Z → ℝ} {g : E → Z → E}
    {L ℓ_star : ℝ} (h : HasLipschitzLossGrad X ℓ g L ℓ_star) (θ : E) (z : Z) :
    HasFDerivAt (fun x ↦ ℓ x z) (innerSL ℝ (g θ z)) θ :=
  h.2.1 θ z

theorem HasLipschitzLossGrad.grad_sub_le {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [PseudoMetricSpace Z] {X : Set E} {ℓ : E → Z → ℝ} {g : E → Z → E}
    {L ℓ_star : ℝ} (h : HasLipschitzLossGrad X ℓ g L ℓ_star) {θ₁ θ₂ : E} (h₁ : θ₁ ∈ X)
    (h₂ : θ₂ ∈ X) (z₁ z₂ : Z) :
    ‖g θ₁ z₁ - g θ₂ z₂‖ ≤ L * (‖θ₁ - θ₂‖ + dist z₁ z₂) :=
  h.2.2.1 θ₁ h₁ θ₂ h₂ z₁ z₂

theorem HasLipschitzLossGrad.loss_ge {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [PseudoMetricSpace Z] {X : Set E} {ℓ : E → Z → ℝ} {g : E → Z → E}
    {L ℓ_star : ℝ} (h : HasLipschitzLossGrad X ℓ g L ℓ_star) {θ : E} (hθ : θ ∈ X) (z : Z) :
    ℓ_star ≤ ℓ θ z :=
  h.2.2.2 θ hθ z

/-- Smoothness quadratic upper bound for `ℓ · z` when `X = Set.univ` under A2. -/
theorem HasLipschitzLossGrad.loss_le_tangent {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [PseudoMetricSpace Z] {ℓ : E → Z → ℝ} {g : E → Z → E}
    {L ℓ_star : ℝ} (h : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star) (θ₁ θ₂ : E) (z : Z) :
    ℓ θ₂ z ≤ ℓ θ₁ z + ⟪g θ₁ z, θ₂ - θ₁⟫_ℝ + (L / 2) * ‖θ₂ - θ₁‖ ^ 2 :=
  smooth_quadratic_upper_bound (fun x ↦ h.hasFDerivAt x z)
    (fun x y ↦ by
      have hxy := h.grad_sub_le (mem_univ x) (mem_univ y) z z
      simpa only [dist_self, add_zero] using hxy)
    θ₁ θ₂

/-- Smoothness quadratic upper bound for `expectedLoss` when `X = Set.univ` under A2. -/
theorem HasLipschitzLossGrad.expectedLoss_le_tangent {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Z] [PseudoMetricSpace Z]
    {D : E → Measure Z} {ℓ : E → Z → ℝ} {g : E → Z → E} {L ℓ_star : ℝ}
    (h : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star) (θ₁ θ₂ θ_bar : E)
    [IsProbabilityMeasure (D θ_bar)] (hℓ₁ : Integrable (ℓ θ₁) (D θ_bar))
    (hℓ₂ : Integrable (ℓ θ₂) (D θ_bar)) (hg₁ : Integrable (g θ₁) (D θ_bar)) :
    expectedLoss D ℓ θ₂ θ_bar ≤
      expectedLoss D ℓ θ₁ θ_bar + ⟪expectedGrad D g θ₁ θ_bar, θ₂ - θ₁⟫_ℝ +
        (L / 2) * ‖θ₂ - θ₁‖ ^ 2 := by
  have hinner_int : Integrable (fun z ↦ ⟪g θ₁ z, θ₂ - θ₁⟫_ℝ) (D θ_bar) :=
    ((innerSL ℝ (θ₂ - θ₁)).integrable_comp hg₁).congr
      (ae_of_all _ fun z ↦ by
        dsimp only [Function.comp_def]
        rw [innerSL_apply_apply, real_inner_comm])
  have hmono : ∫ z, ℓ θ₂ z ∂(D θ_bar) ≤
      ∫ z, (ℓ θ₁ z + ⟪g θ₁ z, θ₂ - θ₁⟫_ℝ + (L / 2) * ‖θ₂ - θ₁‖ ^ 2) ∂(D θ_bar) :=
    integral_mono hℓ₂ ((hℓ₁.add hinner_int).add (integrable_const _))
      (h.loss_le_tangent θ₁ θ₂)
  have hcomm : ∫ z, ⟪g θ₁ z, θ₂ - θ₁⟫_ℝ ∂(D θ_bar) =
      ⟪expectedGrad D g θ₁ θ_bar, θ₂ - θ₁⟫_ℝ := by
    have heq : (fun z ↦ ⟪g θ₁ z, θ₂ - θ₁⟫_ℝ) = fun z ↦ (innerSL ℝ (θ₂ - θ₁)) (g θ₁ z) := by
      ext z
      rw [innerSL_apply_apply, real_inner_comm]
    rw [heq, (innerSL ℝ (θ₂ - θ₁)).integral_comp_comm hg₁, innerSL_apply_apply,
      real_inner_comm, expectedGrad_apply]
  have hrhs : ∫ z, (ℓ θ₁ z + ⟪g θ₁ z, θ₂ - θ₁⟫_ℝ + (L / 2) * ‖θ₂ - θ₁‖ ^ 2) ∂(D θ_bar) =
      expectedLoss D ℓ θ₁ θ_bar + ⟪expectedGrad D g θ₁ θ_bar, θ₂ - θ₁⟫_ℝ +
        (L / 2) * ‖θ₂ - θ₁‖ ^ 2 := by
    rw [integral_add (f := fun z ↦ ℓ θ₁ z + ⟪g θ₁ z, θ₂ - θ₁⟫_ℝ)
        (g := fun _ ↦ (L / 2) * ‖θ₂ - θ₁‖ ^ 2) (hℓ₁.add hinner_int) (integrable_const _),
      integral_add (f := ℓ θ₁) (g := fun z ↦ ⟪g θ₁ z, θ₂ - θ₁⟫_ℝ) hℓ₁ hinner_int,
      hcomm, integral_const, probReal_univ, one_smul, expectedLoss_apply]
  rw [expectedLoss_apply, ← hrhs]
  exact hmono

/-- **Assumption A3 (`assu:bndgrd`)**: literal uncoupled uniform gradient bound `0 ≤ G` and
`‖g θ z‖ ≤ G` for all `θ ∈ X` and `z : Z`. -/
def HasBoundedLossGrad {E Z : Type*} [NormedAddCommGroup E] (X : Set E) (g : E → Z → E) (G : ℝ) :
    Prop :=
  0 ≤ G ∧ ∀ θ ∈ X, ∀ z : Z, ‖g θ z‖ ≤ G

/-- Definitional unfolding of `HasBoundedLossGrad`. -/
theorem hasBoundedLossGrad_def {E Z : Type*} [NormedAddCommGroup E] (X : Set E) (g : E → Z → E)
    (G : ℝ) :
    HasBoundedLossGrad X g G ↔ 0 ≤ G ∧ ∀ θ ∈ X, ∀ z : Z, ‖g θ z‖ ≤ G :=
  Iff.rfl

@[simp, grind =]
theorem hasBoundedLossGrad_iff {E Z : Type*} [NormedAddCommGroup E] {X : Set E} {g : E → Z → E}
    {G : ℝ} :
    HasBoundedLossGrad X g G ↔ 0 ≤ G ∧ ∀ θ ∈ X, ∀ z : Z, ‖g θ z‖ ≤ G :=
  Iff.rfl

/-- **Decision-coupled Assumption A3**: `0 ≤ G` and for every `θ ∈ X`, `‖g θ z‖ ≤ G` holds
`(D θ)`-almost everywhere (matching the support-restricted gradient bound used in Appendix C). -/
def HasCoupledBoundedLossGrad {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    (X : Set E) (D : E → Measure Z) (g : E → Z → E) (G : ℝ) : Prop :=
  0 ≤ G ∧ ∀ θ ∈ X, ∀ᵐ z ∂(D θ), ‖g θ z‖ ≤ G

/-- Definitional unfolding of `HasCoupledBoundedLossGrad`. -/
theorem hasCoupledBoundedLossGrad_def {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    (X : Set E) (D : E → Measure Z) (g : E → Z → E) (G : ℝ) :
    HasCoupledBoundedLossGrad X D g G ↔ 0 ≤ G ∧ ∀ θ ∈ X, ∀ᵐ z ∂(D θ), ‖g θ z‖ ≤ G :=
  Iff.rfl

@[simp, grind =]
theorem hasCoupledBoundedLossGrad_iff {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    {X : Set E} {D : E → Measure Z} {g : E → Z → E} {G : ℝ} :
    HasCoupledBoundedLossGrad X D g G ↔ 0 ≤ G ∧ ∀ θ ∈ X, ∀ᵐ z ∂(D θ), ‖g θ z‖ ≤ G :=
  Iff.rfl

/-- Literal uncoupled A3 (`HasBoundedLossGrad`) implies coupled A3 (`HasCoupledBoundedLossGrad`)
for every distribution map `D`. -/
theorem HasBoundedLossGrad.hasCoupledBoundedLossGrad {E Z : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Z] {X : Set E} {g : E → Z → E} {G : ℝ} (hG : HasBoundedLossGrad X g G)
    (D : E → Measure Z) :
    HasCoupledBoundedLossGrad X D g G :=
  ⟨hG.1, fun θ hθ ↦ ae_of_all _ (hG.2 θ hθ)⟩

/-- Under literal A3, any probability-measure expectation `expectedGrad D g θ₁ θ₂` for `θ₁ ∈ X`
has norm at most `G`. -/
theorem norm_expectedGrad_le_of_hasBoundedLossGrad {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Z] {X : Set E} {D : E → Measure Z} {g : E → Z → E}
    {G : ℝ} (hG : HasBoundedLossGrad X g G) {θ₁ θ₂ : E} (hθ₁ : θ₁ ∈ X)
    [IsProbabilityMeasure (D θ₂)] :
    ‖expectedGrad D g θ₁ θ₂‖ ≤ G := by
  rw [expectedGrad_apply]
  by_cases hint : Integrable (g θ₁) (D θ₂)
  · calc
      ‖∫ z, g θ₁ z ∂(D θ₂)‖ ≤ ∫ z, ‖g θ₁ z‖ ∂(D θ₂) := norm_integral_le_integral_norm _
      _ ≤ ∫ _z, G ∂(D θ₂) := integral_mono hint.norm (integrable_const _) (hG.2 θ₁ hθ₁)
      _ = G := by rw [integral_const, probReal_univ, one_smul]
  · rw [integral_undef hint, norm_zero]
    exact hG.1

/-- Under decision-coupled A3, the diagonal expected gradient `expectedGrad D g θ θ` for `θ ∈ X`
has norm at most `G`. -/
theorem norm_expectedGrad_diag_le_of_hasCoupledBoundedLossGrad {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Z] {X : Set E} {D : E → Measure Z}
    {g : E → Z → E} {G : ℝ} (hG : HasCoupledBoundedLossGrad X D g G) {θ : E} (hθ : θ ∈ X)
    [IsProbabilityMeasure (D θ)] :
    ‖expectedGrad D g θ θ‖ ≤ G := by
  rw [expectedGrad_apply]
  by_cases hint : Integrable (g θ) (D θ)
  · calc
      ‖∫ z, g θ z ∂(D θ)‖ ≤ ∫ z, ‖g θ z‖ ∂(D θ) := norm_integral_le_integral_norm _
      _ ≤ ∫ _z, G ∂(D θ) := integral_mono_ae hint.norm (integrable_const _) (hG.2 θ hθ)
      _ = G := by rw [integral_const, probReal_univ, one_smul]
  · rw [integral_undef hint, norm_zero]
    exact hG.1

/-- Distance to a performatively stable point under literal A1 and A3: `‖θ - θ_PS‖ ≤ G / μ` for
every `θ ∈ X` (sensitivity-independent diameter bound refuting literal uncoupled Theorem 4 as
`β ↑ μ / L`). -/
theorem norm_sub_performativeStable_le {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Z] {X : Set E} {D : E → Measure Z} {ℓ : E → Z → ℝ} {g : E → Z → E}
    {μ G : ℝ} (hμ : IsExpectedStronglyConvex X D ℓ g μ) (hG : HasBoundedLossGrad X g G)
    {θ θ_PS : E} (hθ : θ ∈ X) (hps : IsPerformativeStableOn X D ℓ θ_PS)
    [IsProbabilityMeasure (D θ_PS)] :
    ‖θ - θ_PS‖ ≤ G / μ := by
  have hps' := (isPerformativeStable_iff_expectedLoss X D ℓ θ_PS).mp hps
  have hopt_ps : IsFirstOrderOptimalOn X (fun x ↦ expectedGrad D g x θ_PS) θ_PS :=
    isFirstOrderOptimalOn_of_isMinOn hμ.convex hps'.1 hps'.2
      (hμ.hasFDerivAt hps'.1 hps'.1)
  have hmono : μ * ‖θ - θ_PS‖ ^ 2 ≤
      ⟪expectedGrad D g θ θ_PS - expectedGrad D g θ_PS θ_PS, θ - θ_PS⟫_ℝ :=
    hμ.grad_inner_le hps'.1 hθ hps'.1
  have hps_ineq : 0 ≤ ⟪expectedGrad D g θ_PS θ_PS, θ - θ_PS⟫_ℝ := hopt_ps.2 θ hθ
  have hbound : μ * ‖θ - θ_PS‖ ^ 2 ≤ G * ‖θ - θ_PS‖ := by
    rw [inner_sub_left] at hmono
    have h1 : μ * ‖θ - θ_PS‖ ^ 2 ≤ ⟪expectedGrad D g θ θ_PS, θ - θ_PS⟫_ℝ := by linarith
    have h2 : ⟪expectedGrad D g θ θ_PS, θ - θ_PS⟫_ℝ ≤
        ‖expectedGrad D g θ θ_PS‖ * ‖θ - θ_PS‖ := real_inner_le_norm _ _
    have h3 : ‖expectedGrad D g θ θ_PS‖ ≤ G := norm_expectedGrad_le_of_hasBoundedLossGrad hG hθ
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
  rcases eq_or_lt_of_le (norm_nonneg (θ - θ_PS)) with h0 | hpos
  · rw [← h0]
    exact div_nonneg hG.1 hμ.pos.le
  · rw [le_div_iff₀ hμ.pos]
    have hmul : (‖θ - θ_PS‖ * μ) * ‖θ - θ_PS‖ ≤ G * ‖θ - θ_PS‖ := by
      linarith [sq (‖θ - θ_PS‖)]
    exact le_of_mul_le_mul_right hmul hpos

/-- **Assumption A4 (`assu:var-ncvx`)**: affine stochastic gradient variance bound
`𝔼_{Z ~ D(θ₂)} [‖g(θ₁; Z) - ∇f(θ₁; θ₂)‖²] ≤ σ₀² + σ₁² ‖∇f(θ₁; θ₂)‖²` on `X × X`. -/
def HasAffineGradVariance {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (X : Set E) (D : E → Measure Z) (g : E → Z → E) (σ₀ σ₁ : ℝ) : Prop :=
  0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧
    ∀ θ₁ ∈ X, ∀ θ₂ ∈ X,
      Integrable (fun z ↦ ‖g θ₁ z - expectedGrad D g θ₁ θ₂‖ ^ 2) (D θ₂) ∧
      ∫ z, ‖g θ₁ z - expectedGrad D g θ₁ θ₂‖ ^ 2 ∂(D θ₂) ≤
        σ₀ ^ 2 + σ₁ ^ 2 * ‖expectedGrad D g θ₁ θ₂‖ ^ 2

/-- Definitional unfolding of `HasAffineGradVariance`. -/
theorem hasAffineGradVariance_def {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (X : Set E) (D : E → Measure Z) (g : E → Z → E) (σ₀ σ₁ : ℝ) :
    HasAffineGradVariance X D g σ₀ σ₁ ↔
      0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧
        ∀ θ₁ ∈ X, ∀ θ₂ ∈ X,
          Integrable (fun z ↦ ‖g θ₁ z - expectedGrad D g θ₁ θ₂‖ ^ 2) (D θ₂) ∧
          ∫ z, ‖g θ₁ z - expectedGrad D g θ₁ θ₂‖ ^ 2 ∂(D θ₂) ≤
            σ₀ ^ 2 + σ₁ ^ 2 * ‖expectedGrad D g θ₁ θ₂‖ ^ 2 :=
  Iff.rfl

@[simp, grind =]
theorem hasAffineGradVariance_iff {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] {X : Set E} {D : E → Measure Z} {g : E → Z → E} {σ₀ σ₁ : ℝ} :
    HasAffineGradVariance X D g σ₀ σ₁ ↔
      0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧
        ∀ θ₁ ∈ X, ∀ θ₂ ∈ X,
          Integrable (fun z ↦ ‖g θ₁ z - expectedGrad D g θ₁ θ₂‖ ^ 2) (D θ₂) ∧
          ∫ z, ‖g θ₁ z - expectedGrad D g θ₁ θ₂‖ ^ 2 ∂(D θ₂) ≤
            σ₀ ^ 2 + σ₁ ^ 2 * ‖expectedGrad D g θ₁ θ₂‖ ^ 2 :=
  Iff.rfl

/-- Second-moment consequence of A4 on a real inner product space:
`𝔼_{Z ~ D(θ₂)} [‖g(θ₁; Z)‖²] ≤ σ₀² + (1 + σ₁²) ‖expectedGrad D g θ₁ θ₂‖²`. -/
theorem integral_norm_sq_grad_le_of_hasAffineGradVariance {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Z] {X : Set E} {D : E → Measure Z}
    {g : E → Z → E} {σ₀ σ₁ : ℝ} (hvar : HasAffineGradVariance X D g σ₀ σ₁) {θ₁ θ₂ : E}
    (h₁ : θ₁ ∈ X) (h₂ : θ₂ ∈ X) [IsProbabilityMeasure (D θ₂)] (hint : Integrable (g θ₁) (D θ₂)) :
    Integrable (fun z ↦ ‖g θ₁ z‖ ^ 2) (D θ₂) ∧
      ∫ z, ‖g θ₁ z‖ ^ 2 ∂(D θ₂) ≤
        σ₀ ^ 2 + (1 + σ₁ ^ 2) * ‖expectedGrad D g θ₁ θ₂‖ ^ 2 := by
  set m : E := expectedGrad D g θ₁ θ₂
  have hvar_pt := hvar.2.2 θ₁ h₁ θ₂ h₂
  have hid : ∀ z : Z, ‖g θ₁ z‖ ^ 2 =
      ‖g θ₁ z - m‖ ^ 2 + 2 * ⟪g θ₁ z, m⟫_ℝ - ‖m‖ ^ 2 := fun z ↦ by
    rw [norm_sub_sq_real]
    ring
  have hinner_int : Integrable (fun z ↦ 2 * ⟪g θ₁ z, m⟫_ℝ) (D θ₂) :=
    (((innerSL ℝ m).integrable_comp hint).congr
      (ae_of_all _ fun z ↦ by
        dsimp only [Function.comp_def]
        rw [innerSL_apply_apply, real_inner_comm])).const_mul 2
  have hsq_int : Integrable (fun z ↦ ‖g θ₁ z‖ ^ 2) (D θ₂) := by
    simp_rw [hid]
    exact (hvar_pt.1.add hinner_int).sub (integrable_const _)
  refine ⟨hsq_int, ?_⟩
  have hinner_eq : ∫ z, 2 * ⟪g θ₁ z, m⟫_ℝ ∂(D θ₂) = 2 * ‖m‖ ^ 2 := by
    rw [integral_const_mul]
    have hcomm : ∫ z, ⟪g θ₁ z, m⟫_ℝ ∂(D θ₂) = ⟪∫ z, g θ₁ z ∂(D θ₂), m⟫_ℝ := by
      have h1 : (fun z ↦ ⟪g θ₁ z, m⟫_ℝ) = fun z ↦ (innerSL ℝ m) (g θ₁ z) := by
        ext z
        rw [innerSL_apply_apply, real_inner_comm]
      rw [h1, (innerSL ℝ m).integral_comp_comm hint, innerSL_apply_apply, real_inner_comm]
    rw [hcomm, ← expectedGrad_apply (D := D) (g := g) θ₁ θ₂, real_inner_self_eq_norm_sq]
  have heval : ∫ z, ‖g θ₁ z‖ ^ 2 ∂(D θ₂) =
      ∫ z, ‖g θ₁ z - m‖ ^ 2 ∂(D θ₂) + ‖m‖ ^ 2 := by
    simp_rw [hid]
    rw [integral_sub (f := fun z ↦ ‖g θ₁ z - m‖ ^ 2 + 2 * ⟪g θ₁ z, m⟫_ℝ)
        (g := fun _ ↦ ‖m‖ ^ 2) (hvar_pt.1.add hinner_int) (integrable_const _),
      integral_add (f := fun z ↦ ‖g θ₁ z - m‖ ^ 2) (g := fun z ↦ 2 * ⟪g θ₁ z, m⟫_ℝ)
        hvar_pt.1 hinner_int,
      hinner_eq, integral_const, probReal_univ, one_smul]
    ring
  linarith [hvar_pt.2]

/-- **Assumption A5 (`assu:w1`)**: `β`-sensitivity of `D` in `1`-Wasserstein distance on `X`. -/
def IsW1SensitiveOn {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    [PseudoEMetricSpace Z] (X : Set E) (D : E → Measure Z) (β : ℝ) : Prop :=
  0 ≤ β ∧
    ∀ θ ∈ X, ∀ θ' ∈ X, TauCeti.wassersteinEDist 1 (D θ) (D θ') ≤ ENNReal.ofReal (β * ‖θ - θ'‖)

/-- Definitional unfolding of `IsW1SensitiveOn`. -/
theorem isW1SensitiveOn_def {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    [PseudoEMetricSpace Z] (X : Set E) (D : E → Measure Z) (β : ℝ) :
    IsW1SensitiveOn X D β ↔
      0 ≤ β ∧
        ∀ θ ∈ X, ∀ θ' ∈ X,
          TauCeti.wassersteinEDist 1 (D θ) (D θ') ≤ ENNReal.ofReal (β * ‖θ - θ'‖) :=
  Iff.rfl

@[simp, grind =]
theorem isW1SensitiveOn_iff {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    [PseudoEMetricSpace Z] {X : Set E} {D : E → Measure Z} {β : ℝ} :
    IsW1SensitiveOn X D β ↔
      0 ≤ β ∧
        ∀ θ ∈ X, ∀ θ' ∈ X,
          TauCeti.wassersteinEDist 1 (D θ) (D θ') ≤ ENNReal.ofReal (β * ‖θ - θ'‖) :=
  Iff.rfl

/-- On `Set.univ`, `IsW1SensitiveOn Set.univ D β` coincides with `Performative.IsEpsilonSensitive`.
-/
theorem isW1SensitiveOn_univ_iff {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    [PseudoEMetricSpace Z] (D : E → Measure Z) (β : ℝ) :
    IsW1SensitiveOn Set.univ D β ↔ IsEpsilonSensitive D β := by
  simp [isW1SensitiveOn_iff, isEpsilonSensitive_iff, dist_eq_norm]

/-- **Assumption A6 (`assu:tv`)**: `β`-sensitivity of `D` on `X` with respect to the `L¹`
total-variation distance `MeasureTheory.tvDist` (`∫ |dD(θ) - dD(θ')| ≤ β ‖θ - θ'‖`, matching the
normalization used in `main_arxiv.tex` lines 393, 412, 1602, and 1654). -/
def IsTVSensitiveOn {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    (X : Set E) (D : E → Measure Z) (β : ℝ) : Prop :=
  0 ≤ β ∧
    ∀ θ ∈ X, ∀ θ' ∈ X, MeasureTheory.tvDist (D θ) (D θ') ≤ β * ‖θ - θ'‖

/-- Definitional unfolding of `IsTVSensitiveOn`. -/
theorem isTVSensitiveOn_def {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    (X : Set E) (D : E → Measure Z) (β : ℝ) :
    IsTVSensitiveOn X D β ↔
      0 ≤ β ∧
        ∀ θ ∈ X, ∀ θ' ∈ X, MeasureTheory.tvDist (D θ) (D θ') ≤ β * ‖θ - θ'‖ :=
  Iff.rfl

@[simp, grind =]
theorem isTVSensitiveOn_iff {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    {X : Set E} {D : E → Measure Z} {β : ℝ} :
    IsTVSensitiveOn X D β ↔
      0 ≤ β ∧
        ∀ θ ∈ X, ∀ θ' ∈ X, MeasureTheory.tvDist (D θ) (D θ') ≤ β * ‖θ - θ'‖ :=
  Iff.rfl

/-- Exact conversion on `Set.univ` between `IsTVSensitiveOn` (`tvDist ≤ (2 * β) * ‖·‖`) and
`Performative.IsTVSensitive` (`(1 / 2) * tvDist ≤ β * dist`). -/
theorem isTVSensitiveOn_univ_iff_isTVSensitive {E Z : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Z] (D : E → Measure Z) (β : ℝ) :
    IsTVSensitiveOn Set.univ D (2 * β) ↔ IsTVSensitive D β := by
  rw [isTVSensitiveOn_iff, isTVSensitive_iff]
  constructor
  · rintro ⟨hβ, h⟩
    refine ⟨by linarith, fun x x' ↦ ?_⟩
    rw [dist_eq_norm]
    linarith [h x (mem_univ x) x' (mem_univ x')]
  · rintro ⟨hβ, h⟩
    refine ⟨by linarith, fun x _ x' _ ↦ ?_⟩
    have hx := h x x'
    rw [dist_eq_norm] at hx
    linarith

/-- **Assumption A7 (`assu:bd_loss`)**: `0 ≤ ℓ_max` and `|ℓ θ z| ≤ ℓ_max` for all `θ, z`. -/
def HasBoundedLoss {E Z : Type*} (ℓ : E → Z → ℝ) (ℓ_max : ℝ) : Prop :=
  0 ≤ ℓ_max ∧ ∀ θ : E, ∀ z : Z, |ℓ θ z| ≤ ℓ_max

/-- Definitional unfolding of `HasBoundedLoss`. -/
theorem hasBoundedLoss_def {E Z : Type*} (ℓ : E → Z → ℝ) (ℓ_max : ℝ) :
    HasBoundedLoss ℓ ℓ_max ↔ 0 ≤ ℓ_max ∧ ∀ θ : E, ∀ z : Z, |ℓ θ z| ≤ ℓ_max :=
  Iff.rfl

@[simp, grind =]
theorem hasBoundedLoss_iff {E Z : Type*} {ℓ : E → Z → ℝ} {ℓ_max : ℝ} :
    HasBoundedLoss ℓ ℓ_max ↔ 0 ≤ ℓ_max ∧ ∀ θ : E, ∀ z : Z, |ℓ θ z| ≤ ℓ_max :=
  Iff.rfl

/-- Expected-loss distribution-shift bound under A6 and A7 (`eq:ft-ft1`, lines 1190 & 1654):
`|expectedLoss D ℓ θ θ₁ - expectedLoss D ℓ θ θ₂| ≤ ℓ_max * β * ‖θ₁ - θ₂‖`. -/
theorem abs_expectedLoss_sub_expectedLoss_le_of_isTVSensitiveOn {E Z : Type*}
    [NormedAddCommGroup E] [MeasurableSpace Z] {X : Set E} {D : E → Measure Z} {ℓ : E → Z → ℝ}
    {β ℓ_max : ℝ} (hTV : IsTVSensitiveOn X D β) (hbd : HasBoundedLoss ℓ ℓ_max) {θ θ₁ θ₂ : E}
    (h₁ : θ₁ ∈ X) (h₂ : θ₂ ∈ X) [IsFiniteMeasure (D θ₁)] [IsFiniteMeasure (D θ₂)]
    (hℓ : Measurable (ℓ θ)) :
    |expectedLoss D ℓ θ θ₁ - expectedLoss D ℓ θ θ₂| ≤ ℓ_max * β * ‖θ₁ - θ₂‖ := by
  rw [expectedLoss_apply, expectedLoss_apply]
  have h1 := ProbabilityTheory.abs_integral_sub_integral_le_mul_tvDist hℓ (hbd.2 θ)
    (α := D θ₁) (β := D θ₂)
  have h2 := mul_le_mul_of_nonneg_left (hTV.2 θ₁ h₁ θ₂ h₂) hbd.1
  calc
    |∫ z, ℓ θ z ∂(D θ₁) - ∫ z, ℓ θ z ∂(D θ₂)| ≤ ℓ_max * MeasureTheory.tvDist (D θ₁) (D θ₂) :=
      h1
    _ ≤ ℓ_max * (β * ‖θ₁ - θ₂‖) := h2
    _ = ℓ_max * β * ‖θ₁ - θ₂‖ := by ring

/-- **Assumption A8 (`assu:et`)**: `0 ≤ M` and the error-feedback second moment satisfies
`𝔼 [‖e_t‖²] ≤ M²` for all `t`. -/
def HasBoundedErrorSecondMoment {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (e : ℕ → Ω → E) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ t : ℕ, Integrable (fun ω ↦ ‖e t ω‖ ^ 2) P ∧ ∫ ω, ‖e t ω‖ ^ 2 ∂P ≤ M ^ 2

/-- Definitional unfolding of `HasBoundedErrorSecondMoment`. -/
theorem hasBoundedErrorSecondMoment_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (e : ℕ → Ω → E) (M : ℝ) :
    HasBoundedErrorSecondMoment P e M ↔
      0 ≤ M ∧ ∀ t : ℕ, Integrable (fun ω ↦ ‖e t ω‖ ^ 2) P ∧ ∫ ω, ‖e t ω‖ ^ 2 ∂P ≤ M ^ 2 :=
  Iff.rfl

@[simp, grind =]
theorem hasBoundedErrorSecondMoment_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {e : ℕ → Ω → E} {M : ℝ} :
    HasBoundedErrorSecondMoment P e M ↔
      0 ≤ M ∧ ∀ t : ℕ, Integrable (fun ω ↦ ‖e t ω‖ ^ 2) P ∧ ∫ ω, ‖e t ω‖ ^ 2 ∂P ≤ M ^ 2 :=
  Iff.rfl

end Assumptions

end Papers.arxiv_2404_10995
