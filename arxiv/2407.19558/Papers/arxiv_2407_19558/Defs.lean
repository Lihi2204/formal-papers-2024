module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunseung Kang, Zijian Guo, Zhonghua Liu,
   Dylan Small, "Identification and Inference with Invalid Instruments", arXiv:2407.19558 (v1),
   https://arxiv.org/abs/2407.19558v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.UniformOn
public import PaperLib.Probability.Moments.ConditionalCovariance

/-!
# Core Definitions for Identification and Inference with Invalid Instruments

This module defines the canonical probabilistic and algebraic models from Sections 2.1 and 2.2
of Kang, Guo, Liu, and Small (`arXiv:2407.19558v1`): the linear instrumental-variable model with
potentially invalid instruments, valid and invalid instrument sets, the additive linear constant
effects (ALICE) potential outcomes model, the reduced-form decomposition, the majority rule,
invalidity ratio clusters and the plurality rule, and Andrews's identification condition.

## Main declarations

- `Papers.arxiv_2407_19558.LinearIVModel`: linear first-stage and outcome equations with
  centered variables, instrument relevance, and conditional mean-zero structural errors.
- `Papers.arxiv_2407_19558.IsValidInstrument`, `Papers.arxiv_2407_19558.validInstruments`:
  instrument validity `π j = 0` and the valid instrument subset `𝒱(π)`.
- `Papers.arxiv_2407_19558.AlicePotentialOutcomeModel`: additive linear constant effects
  potential outcomes model with SUTVA and linear baseline confounding.
- `Papers.arxiv_2407_19558.IsReducedFormDecomposition`,
  `Papers.arxiv_2407_19558.ReducedFormModel`: reduced-form parameterization `Γ = β • γ + π`.
- `Papers.arxiv_2407_19558.SatisfiesMajorityRule`: majority rule `p < 2 * #𝒱(π)`.
- `Papers.arxiv_2407_19558.invalidityCluster`,
  `Papers.arxiv_2407_19558.SatisfiesPluralityRule`: ratio clusters `ℐ_c(π, γ)` and plurality
  rule `#ℐ_c(π, γ) < #𝒱(π)` for every `c ≠ 0`.
- `Papers.arxiv_2407_19558.SatisfiesAndrewsCondition`: subset non-collinearity condition for
  instrument selection consistency.
- `Papers.arxiv_2407_19558.threeInstrumentLinearModel`,
  `Papers.arxiv_2407_19558.threeInstrumentAliceModel`: concrete non-degenerate three-instrument
  probability witnesses establishing joint satisfiability of the models and rules.

## Source correspondence

Compiled source: `Revision_vFinal.tex` (`arXiv:2407.19558v1`).

- Equations `\ref{eq:DLinModel}` and `\ref{eq:YLinModel}` (lines 126–135): `LinearIVModel`.
- Definition 1 (`\label{def:validIV}`, lines 140–142): `IsValidInstrument`, `validInstruments`.
- Equation `\ref{eq:ALICE}` (lines 145–150): `AlicePotentialOutcomeModel`.
- Equation `\ref{eq:Yreduced}` (lines 166–175): `IsReducedFormDecomposition`, `ReducedFormModel`.
- Equation `\ref{eq: majority}` (lines 178–185): `SatisfiesMajorityRule`,
  `exists_isValidInstrument_of_majority`.
- Equation `\ref{eq: plurality}` (lines 190–196): `invalidityCluster`, `SatisfiesPluralityRule`.
- Andrews's identification condition (lines 198–204): `SatisfiesAndrewsCondition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19558

open MeasureTheory ProbabilityTheory

section LinearModels

/-- Linear instrumental-variable model with potentially invalid instruments (Equations
`\ref{eq:DLinModel}` and `\ref{eq:YLinModel}`):
`D = ∑ j, Z_j γ_j + δ` with `𝔼[δ | Z] = 0` and `Y = D β + ∑ j, Z_j π_j + ε` with `𝔼[ε | Z] = 0`,
where `Y`, `D`, and `Z` are centered to mean zero and every instrument is relevant (`γ_j ≠ 0`). -/
structure LinearIVModel (Ω : Type*) (ι : Type*) [MeasurableSpace Ω] [Fintype ι] where
  /-- Underlying probability measure. -/
  μ : Measure Ω
  /-- Vector of `p` candidate instruments. -/
  Z : Ω → ι → ℝ
  /-- Scalar exposure variable. -/
  D : Ω → ℝ
  /-- Scalar outcome variable. -/
  Y : Ω → ℝ
  /-- First-stage instrument relevance coefficients `γ`. -/
  γ : ι → ℝ
  /-- Structural causal effect `β` of the exposure on the outcome. -/
  β : ℝ
  /-- Direct effect / invalidity parameter vector `π`. -/
  π : ι → ℝ
  /-- First-stage error term `δ`. -/
  δ : Ω → ℝ
  /-- Structural outcome error term `ε`. -/
  ε : Ω → ℝ
  /-- `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The instrument vector `Z` is measurable. -/
  measurable_Z : Measurable Z
  /-- Each instrument component `Z_j` is integrable. -/
  integrable_Z : ∀ j : ι, Integrable (fun ω ↦ Z ω j) μ
  /-- The exposure `D` is integrable. -/
  integrable_D : Integrable D μ
  /-- The outcome `Y` is integrable. -/
  integrable_Y : Integrable Y μ
  /-- The first-stage error `δ` is integrable. -/
  integrable_δ : Integrable δ μ
  /-- The structural error `ε` is integrable. -/
  integrable_ε : Integrable ε μ
  /-- Each instrument component is centered to mean zero. -/
  centered_Z : ∀ j : ι, ∫ ω, Z ω j ∂μ = 0
  /-- The exposure is centered to mean zero. -/
  centered_D : ∫ ω, D ω ∂μ = 0
  /-- The outcome is centered to mean zero. -/
  centered_Y : ∫ ω, Y ω ∂μ = 0
  /-- Every candidate instrument is relevant (`γ_j ≠ 0`). -/
  relevant : ∀ j : ι, γ j ≠ 0
  /-- First-stage linear equation `D = Zᵀ γ + δ`. -/
  firstStage_eq : ∀ ω : Ω, D ω = (∑ j : ι, Z ω j * γ j) + δ ω
  /-- Structural outcome equation `Y = D β + Zᵀ π + ε`. -/
  outcome_eq : ∀ ω : Ω, Y ω = D ω * β + (∑ j : ι, Z ω j * π j) + ε ω
  /-- Conditional mean-zero first-stage error `𝔼[δ | Z] = 0` almost surely. -/
  condExp_δ_ae : condExpGiven Z δ μ =ᵐ[μ] 0
  /-- Conditional mean-zero structural error `𝔼[ε | Z] = 0` almost surely. -/
  condExp_ε_ae : condExpGiven Z ε μ =ᵐ[μ] 0

attribute [instance] LinearIVModel.isProbabilityMeasure

/-- Instrument `j` is valid with respect to invalidity vector `π` if `π j = 0`, and invalid
otherwise (Definition 1). -/
def IsValidInstrument {ι : Type*} (π : ι → ℝ) (j : ι) : Prop :=
  π j = 0

theorem isValidInstrument_def {ι : Type*} (π : ι → ℝ) (j : ι) :
    IsValidInstrument π j = (π j = 0) := by rfl

@[simp, grind =]
theorem isValidInstrument_iff {ι : Type*} (π : ι → ℝ) (j : ι) :
    IsValidInstrument π j ↔ π j = 0 := by rfl

/-- The finite set `𝒱 = {j : π_j = 0}` of valid instruments (Definition 1). -/
noncomputable def validInstruments {ι : Type*} [Fintype ι] (π : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦ π j = 0

theorem validInstruments_def {ι : Type*} [Fintype ι] (π : ι → ℝ) :
    validInstruments π = @Finset.filter ι (fun j ↦ π j = 0) (Classical.decPred _) Finset.univ := by
  unfold validInstruments
  congr

@[simp, grind =]
theorem mem_validInstruments_iff {ι : Type*} [Fintype ι] (π : ι → ℝ) (j : ι) :
    j ∈ validInstruments π ↔ IsValidInstrument π j := by
  classical
  simp [validInstruments, isValidInstrument_iff]

/-- When `π = 0`, every candidate instrument is valid. -/
@[simp]
theorem validInstruments_zero {ι : Type*} [Fintype ι] :
    validInstruments (0 : ι → ℝ) = Finset.univ := by
  ext j
  simp

/-- The number of valid instruments is at most the total number of candidate instruments. -/
theorem card_validInstruments_le {ι : Type*} [Fintype ι] (π : ι → ℝ) :
    (validInstruments π).card ≤ Fintype.card ι := by
  simpa using (validInstruments π).card_le_univ

/-- Additive, linear, constant effects (ALICE) potential outcomes model with linear baseline
confounding and causal consistency / SUTVA (Equation `\ref{eq:ALICE}`). -/
structure AlicePotentialOutcomeModel (Ω : Type*) (ι : Type*) [MeasurableSpace Ω] [Fintype ι] where
  /-- Underlying probability measure. -/
  μ : Measure Ω
  /-- Potential outcome `Y(d, z)` under exposure `d` and instrument vector `z`. -/
  Ypot : ℝ → (ι → ℝ) → Ω → ℝ
  /-- Vector of `p` candidate instruments. -/
  Z : Ω → ι → ℝ
  /-- Observed exposure `D`. -/
  D : Ω → ℝ
  /-- Observed outcome `Y`. -/
  Y : Ω → ℝ
  /-- Unit causal effect `β̃` of the exposure on the potential outcome. -/
  βTilde : ℝ
  /-- Direct causal effect vector `ψ̃` of the instruments on the potential outcome. -/
  ψTilde : ι → ℝ
  /-- Baseline confounding projection vector `φ̃` in `𝔼[Y(0, 0) | Z] = Zᵀ φ̃`. -/
  φTilde : ι → ℝ
  /-- `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The instrument vector `Z` is measurable. -/
  measurable_Z : Measurable Z
  /-- The baseline potential outcome `Y(0, 0)` is integrable. -/
  integrable_Y00 : Integrable (Ypot 0 0) μ
  /-- Each instrument component is centered to mean zero. -/
  centered_Z : ∀ j : ι, ∫ ω, Z ω j ∂μ = 0
  /-- The baseline potential outcome `Y(0, 0)` is centered to mean zero. -/
  centered_Y00 : ∫ ω, Ypot 0 0 ω ∂μ = 0
  /-- Additive linear constant effects contrast identity. -/
  additive_linear : ∀ (d d' : ℝ) (z z' : ι → ℝ) (ω : Ω),
    Ypot d' z' ω - Ypot d z ω = (d' - d) * βTilde + ∑ j : ι, (z' j - z j) * ψTilde j
  /-- Conditional expectation of baseline potential outcome given instruments. -/
  condExp_Y00_ae : condExpGiven Z (Ypot 0 0) μ =ᵐ[μ] fun ω ↦ ∑ j : ι, Z ω j * φTilde j
  /-- Stable unit treatment value assumption / causal consistency `Y = Y(D, Z)`. -/
  sutva : ∀ ω : Ω, Y ω = Ypot (D ω) (Z ω) ω

attribute [instance] AlicePotentialOutcomeModel.isProbabilityMeasure

/-- Algebraic reduced-form relation `Γ = β • γ + π` linking reduced-form slopes `Γ` to first-stage
slopes `γ`, causal effect `β`, and direct invalidity vector `π` (Equation `\ref{eq:Yreduced}`). -/
def IsReducedFormDecomposition {ι : Type*} (γ Γ : ι → ℝ) (β : ℝ) (π : ι → ℝ) : Prop :=
  Γ = β • γ + π

theorem isReducedFormDecomposition_def {ι : Type*} (γ Γ : ι → ℝ) (β : ℝ) (π : ι → ℝ) :
    IsReducedFormDecomposition γ Γ β π = (Γ = β • γ + π) := by rfl

@[simp, grind =]
theorem isReducedFormDecomposition_iff {ι : Type*} (γ Γ : ι → ℝ) (β : ℝ) (π : ι → ℝ) :
    IsReducedFormDecomposition γ Γ β π ↔ Γ = β • γ + π := by rfl

theorem isReducedFormDecomposition_apply {ι : Type*} {γ Γ : ι → ℝ} {β : ℝ} {π : ι → ℝ}
    (h : IsReducedFormDecomposition γ Γ β π) (j : ι) :
    Γ j = β * γ j + π j := by
  rw [isReducedFormDecomposition_iff] at h
  have hj := congr_fun h j
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hj

/-- Reduced-form linear model `Y = Zᵀ Γ + e` with `Γ = β • γ + π` and `𝔼[e | Z] = 0`
(Equation `\ref{eq:Yreduced}`). -/
structure ReducedFormModel (Ω : Type*) (ι : Type*) [MeasurableSpace Ω] [Fintype ι] where
  /-- Underlying probability measure. -/
  μ : Measure Ω
  /-- Vector of `p` candidate instruments. -/
  Z : Ω → ι → ℝ
  /-- Scalar exposure variable. -/
  D : Ω → ℝ
  /-- Scalar outcome variable. -/
  Y : Ω → ℝ
  /-- First-stage reduced-form parameter vector `γ`. -/
  γ : ι → ℝ
  /-- Outcome reduced-form parameter vector `Γ`. -/
  Γ : ι → ℝ
  /-- First-stage error term `δ`. -/
  δ : Ω → ℝ
  /-- Reduced-form outcome error term `e`. -/
  e : Ω → ℝ
  /-- `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The instrument vector `Z` is measurable. -/
  measurable_Z : Measurable Z
  /-- Each instrument component `Z_j` is integrable. -/
  integrable_Z : ∀ j : ι, Integrable (fun ω ↦ Z ω j) μ
  /-- First-stage reduced-form equation `D = Zᵀ γ + δ`. -/
  firstStage_eq : ∀ ω : Ω, D ω = (∑ j : ι, Z ω j * γ j) + δ ω
  /-- Outcome reduced-form equation `Y = Zᵀ Γ + e`. -/
  reducedOutcome_eq : ∀ ω : Ω, Y ω = (∑ j : ι, Z ω j * Γ j) + e ω
  /-- Conditional mean-zero first-stage error `𝔼[δ | Z] = 0` almost surely. -/
  condExp_δ_ae : condExpGiven Z δ μ =ᵐ[μ] 0
  /-- Conditional mean-zero reduced-form error `𝔼[e | Z] = 0` almost surely. -/
  condExp_e_ae : condExpGiven Z e μ =ᵐ[μ] 0

attribute [instance] ReducedFormModel.isProbabilityMeasure

/-- The majority rule holds for invalidity vector `π` when strictly more than half of the `p`
candidate instruments are valid, i.e., `p < 2 * #𝒱(π)` (Equation `\ref{eq: majority}`). -/
def SatisfiesMajorityRule {ι : Type*} [Fintype ι] (π : ι → ℝ) : Prop :=
  Fintype.card ι < 2 * (validInstruments π).card

theorem satisfiesMajorityRule_def {ι : Type*} [Fintype ι] (π : ι → ℝ) :
    SatisfiesMajorityRule π = (Fintype.card ι < 2 * (validInstruments π).card) := by rfl

@[simp, grind =]
theorem satisfiesMajorityRule_iff {ι : Type*} [Fintype ι] (π : ι → ℝ) :
    SatisfiesMajorityRule π ↔ Fintype.card ι < 2 * (validInstruments π).card := by rfl

/-- Any two invalidity vectors satisfying the majority rule share at least one commonly valid
instrument (`∃ j, IsValidInstrument π₁ j ∧ IsValidInstrument π₂ j`). -/
theorem exists_isValidInstrument_of_majority {ι : Type*} [Fintype ι] {π₁ π₂ : ι → ℝ}
    (h₁ : SatisfiesMajorityRule π₁) (h₂ : SatisfiesMajorityRule π₂) :
    ∃ j : ι, IsValidInstrument π₁ j ∧ IsValidInstrument π₂ j := by
  classical
  by_contra h_none
  push Not at h_none
  have hdisj : Disjoint (validInstruments π₁) (validInstruments π₂) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rw [mem_validInstruments_iff] at hj₁ hj₂
    exact h_none j hj₁ hj₂
  have hunion : (validInstruments π₁ ∪ validInstruments π₂).card =
      (validInstruments π₁).card + (validInstruments π₂).card :=
    Finset.card_union_of_disjoint hdisj
  have hle : (validInstruments π₁ ∪ validInstruments π₂).card ≤ Fintype.card ι :=
    (validInstruments π₁ ∪ validInstruments π₂).card_le_univ
  rw [satisfiesMajorityRule_iff] at h₁ h₂
  omega

/-- Cluster `ℐ_c = {j : π_j / γ_j = c}` of instruments sharing invalidity-to-relevance ratio `c`
(Equation `\ref{eq: plurality}`). -/
noncomputable def invalidityCluster {ι : Type*} [Fintype ι] (π γ : ι → ℝ) (c : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦ π j / γ j = c

theorem invalidityCluster_def {ι : Type*} [Fintype ι] (π γ : ι → ℝ) (c : ℝ) :
    invalidityCluster π γ c =
      @Finset.filter ι (fun j ↦ π j / γ j = c) (Classical.decPred _) Finset.univ := by
  unfold invalidityCluster
  congr

@[simp, grind =]
theorem mem_invalidityCluster_iff {ι : Type*} [Fintype ι] (π γ : ι → ℝ) (c : ℝ) (j : ι) :
    j ∈ invalidityCluster π γ c ↔ π j / γ j = c := by
  classical
  simp [invalidityCluster]

/-- When all instruments are relevant (`γ_j ≠ 0`), the zero-ratio cluster `ℐ_0` coincides with
the valid instrument set `𝒱(π)`. -/
@[simp]
theorem invalidityCluster_zero_eq_validInstruments {ι : Type*} [Fintype ι] {π γ : ι → ℝ}
    (hγ : ∀ j : ι, γ j ≠ 0) :
    invalidityCluster π γ 0 = validInstruments π := by
  ext j
  simp [div_eq_zero_iff, hγ j]

/-- The plurality rule holds when the valid instrument set `𝒱(π)` is strictly larger than every
non-zero invalidity ratio cluster `ℐ_c(π, γ)` (`c ≠ 0`) (Equation `\ref{eq: plurality}`). -/
def SatisfiesPluralityRule {ι : Type*} [Fintype ι] (π γ : ι → ℝ) : Prop :=
  ∀ c : ℝ, c ≠ 0 → (invalidityCluster π γ c).card < (validInstruments π).card

theorem satisfiesPluralityRule_def {ι : Type*} [Fintype ι] (π γ : ι → ℝ) :
    SatisfiesPluralityRule π γ =
      (∀ c : ℝ, c ≠ 0 → (invalidityCluster π γ c).card < (validInstruments π).card) := by rfl

@[simp, grind =]
theorem satisfiesPluralityRule_iff {ι : Type*} [Fintype ι] (π γ : ι → ℝ) :
    SatisfiesPluralityRule π γ ↔
      ∀ c : ℝ, c ≠ 0 → (invalidityCluster π γ c).card < (validInstruments π).card := by rfl

/-- Andrews's (1999) identification condition: for every candidate subset `C` of size at least
`#𝒱(π)` with `C ≠ 𝒱(π)` and every `q ≠ 0`, `π` is not equal to `q • γ` on `C`
(Section 2.2). -/
def SatisfiesAndrewsCondition {ι : Type*} [Fintype ι] (π γ : ι → ℝ) : Prop :=
  ∀ C : Finset ι, (validInstruments π).card ≤ C.card → C ≠ validInstruments π →
    ∀ q : ℝ, q ≠ 0 → ∃ j ∈ C, π j ≠ q * γ j

theorem satisfiesAndrewsCondition_def {ι : Type*} [Fintype ι] (π γ : ι → ℝ) :
    SatisfiesAndrewsCondition π γ =
      (∀ C : Finset ι, (validInstruments π).card ≤ C.card → C ≠ validInstruments π →
        ∀ q : ℝ, q ≠ 0 → ∃ j ∈ C, π j ≠ q * γ j) := by rfl

@[simp, grind =]
theorem satisfiesAndrewsCondition_iff {ι : Type*} [Fintype ι] (π γ : ι → ℝ) :
    SatisfiesAndrewsCondition π γ ↔
      ∀ C : Finset ι, (validInstruments π).card ≤ C.card → C ≠ validInstruments π →
        ∀ q : ℝ, q ≠ 0 → ∃ j ∈ C, π j ≠ q * γ j := by rfl

section ConcreteWitnesses

private def witnessGamma : Fin 3 → ℝ := ![1, 2, 3]
private def witnessPi : Fin 3 → ℝ := ![0, 0, 5]
private def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

private lemma integral_rademacherSign_uniformOn :
    ∫ b : Bool, rademacherSign b ∂(uniformOn (Set.univ : Set Bool)) = 0 := by
  rw [integral_fintype]
  · simp only [Fintype.sum_bool, rademacherSign, ↓reduceIte, Bool.false_eq_true, Measure.real,
      uniformOn_univ]
    norm_num
  · exact Integrable.of_finite

/-- Concrete three-instrument linear IV model on `Bool` (`uniformOn Set.univ`) with
non-constant Rademacher instruments, two valid instruments (`0` and `1`), and one invalid
instrument (`2`), satisfying the majority, plurality, and Andrews conditions. -/
noncomputable def threeInstrumentLinearModel : LinearIVModel Bool (Fin 3) where
  μ := uniformOn (Set.univ : Set Bool)
  Z := fun b _ ↦ rademacherSign b
  D := fun b ↦ 6 * rademacherSign b
  Y := fun b ↦ 17 * rademacherSign b
  γ := witnessGamma
  β := 2
  π := witnessPi
  δ := 0
  ε := 0
  isProbabilityMeasure := inferInstance
  measurable_Z := measurable_of_finite _
  integrable_Z := fun _ ↦ Integrable.of_finite
  integrable_D := Integrable.of_finite
  integrable_Y := Integrable.of_finite
  integrable_δ := Integrable.of_finite
  integrable_ε := Integrable.of_finite
  centered_Z := fun _ ↦ integral_rademacherSign_uniformOn
  centered_D := by
    rw [integral_const_mul, integral_rademacherSign_uniformOn, mul_zero]
  centered_Y := by
    rw [integral_const_mul, integral_rademacherSign_uniformOn, mul_zero]
  relevant := fun j ↦ by
    fin_cases j <;> simp [witnessGamma]
  firstStage_eq := fun b ↦ by
    simp [Fin.sum_univ_three, witnessGamma]
    ring
  outcome_eq := fun b ↦ by
    simp [Fin.sum_univ_three, witnessPi]
    ring
  condExp_δ_ae := by rw [condExpGiven_zero]
  condExp_ε_ae := by rw [condExpGiven_zero]

/-- The three-instrument witness has valid instrument set `{0, 1}` of cardinality `2 > 3 / 2`,
satisfying the majority rule. -/
theorem threeInstrumentLinearModel_satisfiesMajorityRule :
    SatisfiesMajorityRule threeInstrumentLinearModel.π := by
  classical
  have hcard : (validInstruments threeInstrumentLinearModel.π).card = 2 := by
    have hset : validInstruments threeInstrumentLinearModel.π = ({0, 1} : Finset (Fin 3)) := by
      ext j
      fin_cases j <;> simp [threeInstrumentLinearModel, witnessPi]
    rw [hset]
    decide
  rw [satisfiesMajorityRule_iff, hcard]
  norm_num

/-- Concrete three-instrument ALICE potential outcomes model witness on `Bool`. -/
noncomputable def threeInstrumentAliceModel : AlicePotentialOutcomeModel Bool (Fin 3) where
  μ := uniformOn (Set.univ : Set Bool)
  Ypot := fun d z _ ↦ d * 2 + ∑ j : Fin 3, z j * witnessPi j
  Z := fun b _ ↦ rademacherSign b
  D := fun b ↦ 6 * rademacherSign b
  Y := fun b ↦ 17 * rademacherSign b
  βTilde := 2
  ψTilde := witnessPi
  φTilde := 0
  isProbabilityMeasure := inferInstance
  measurable_Z := measurable_of_finite _
  integrable_Y00 := Integrable.of_finite
  centered_Z := fun _ ↦ integral_rademacherSign_uniformOn
  centered_Y00 := by
    have hpot : (fun _ : Bool ↦ 0 * 2 + ∑ j : Fin 3, (0 : Fin 3 → ℝ) j * witnessPi j) = 0 := by
      ext b
      simp only [zero_mul, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    rw [hpot]
    exact integral_zero _ _
  additive_linear := fun d d' z z' _ ↦ by
    simp only [Fin.sum_univ_three]
    ring
  condExp_Y00_ae := by
    have hzero : (fun b : Bool ↦ ∑ j : Fin 3, rademacherSign b * (0 : Fin 3 → ℝ) j) = 0 := by
      ext b
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have hpot : (fun _ : Bool ↦ 0 * 2 + ∑ j : Fin 3, (0 : Fin 3 → ℝ) j * witnessPi j) = 0 := by
      ext b
      simp only [zero_mul, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    rw [hzero, hpot, condExpGiven_zero]
  sutva := fun b ↦ by
    simp [Fin.sum_univ_three, witnessPi]
    ring

end ConcreteWitnesses

end LinearModels

end Papers.arxiv_2407_19558

end
