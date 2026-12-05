module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Pic, Clément Dombry, Philippe
   Naveau, Maxime Taillardat, "Proper Scoring Rules for Multivariate Probabilistic Forecasts
   based on Aggregation and Transformation", arXiv:2407.00650 (v1),
   https://arxiv.org/abs/2407.00650v1, DOI: https://doi.org/10.5194/ascmo-11-23-2025. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GoodnessOfFit.ContinuousCrps
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.Covariance

/-!
# Proper Scoring Rules Based on Aggregation and Transformation

This module formalizes the core mathematical framework of Pic, Dombry, Naveau, and Taillardat,
*Proper Scoring Rules for Multivariate Probabilistic Forecasts based on Aggregation and
Transformation* (`arXiv:2407.00650v1`), under standard Lean axioms.

It covers the scoring rule interface (expected score, entropy, divergence, propriety, strict
propriety, and forecast efficiency), the transformation principle and its measure-theoretic
change-of-variables proof, the aggregation principle, the homogeneous and heterogeneous combined
aggregation-and-transformation corollaries, and the baseline univariate scoring rules (squared
error and threshold Brier score, using `Statistics.crps` and `ProbabilityTheory.variance`).

## Main declarations

* `Papers.arxiv_2407_00650.ScoringRule`: a scoring rule `Measure E → E → ℝ` assigning a real
  penalty to a predictive measure and an observation.
* `Papers.arxiv_2407_00650.expectedScore`, `Papers.arxiv_2407_00650.scoreEntropy`, and
  `Papers.arxiv_2407_00650.scoreDivergence`: expected score $\mathbb{E}_G[\mathrm{S}(F, Y)]$,
  entropy $e_{\mathrm{S}}(F) = \mathbb{E}_F[\mathrm{S}(F, Y)]$, and divergence
  $d_{\mathrm{S}}(F, G) = \mathbb{E}_G[\mathrm{S}(F, Y)] - e_{\mathrm{S}}(G)$.
* `Papers.arxiv_2407_00650.IsProperScoringRule`,
  `Papers.arxiv_2407_00650.IsStrictlyProperScoringRule`, and
  `Papers.arxiv_2407_00650.IsEfficientForecast`: negative-oriented propriety, strict propriety,
  and forecast efficiency relative to a class $\mathcal{F}$ of measures.
* `Papers.arxiv_2407_00650.pushforwardClass`,
  `Papers.arxiv_2407_00650.transformScoringRule`,
  `Papers.arxiv_2407_00650.isProperScoringRule_transformScoringRule`, and
  `Papers.arxiv_2407_00650.isStrictlyProperScoringRule_transformScoringRule`: pushforward
  forecast class $T(\mathcal{F})$, transformed scoring rule $\mathrm{S}_T(F, y) =
  \mathrm{S}(T(F), T(y))$, and preservation of propriety and strict propriety.
* `Papers.arxiv_2407_00650.aggregateScoringRule`,
  `Papers.arxiv_2407_00650.isProperScoringRule_aggregateScoringRule`, and
  `Papers.arxiv_2407_00650.isStrictlyProperScoringRule_aggregateScoringRule`: weighted
  aggregation of scoring rules and preservation of propriety and strict propriety.
* `Papers.arxiv_2407_00650.aggregateTransformScoringRule` and
  `Papers.arxiv_2407_00650.heterogeneousAggregateTransformScoringRule`: homogeneous and
  heterogeneous combined aggregation-and-transformation scoring rules and their propriety
  theorems.
* `Papers.arxiv_2407_00650.probClass` and `Papers.arxiv_2407_00650.probMomentClass`: classes
  $\mathcal{P}(E)$ of probability measures and $\mathcal{P}_p(E)$ of probability measures with
  finite $p$-th moment.
* `Papers.arxiv_2407_00650.mean1D`, `Papers.arxiv_2407_00650.stdDev1D`,
  `Papers.arxiv_2407_00650.univariateSE`, and `Papers.arxiv_2407_00650.brierThresholdScore`:
  baseline univariate moments, squared error, and threshold Brier score, together with their
  closed-form expected score decompositions and propriety theorems (and the bridge
  `crps_eq_integral_brierThresholdScore` to `Statistics.crps`).

## Source correspondence

* Section 2.1, Eq. (1) (`\label{eq:proper}`, lines 120–127): `expectedScore`, `scoreEntropy`,
  `scoreDivergence`, `IsProperScoringRule`, `IsStrictlyProperScoringRule`, `IsEfficientForecast`.
* Section 2.2, Eq. (2) (`\label{eq:SE}`, lines 132–136) and Appendix A.1 (lines 766–784):
  `mean1D`, `stdDev1D`, `univariateSE`, `expectedScore_univariateSE`,
  `isProperScoringRule_univariateSE`, `not_isStrictlyProperScoringRule_univariateSE`.
* Section 2.2, Eq. (5) (`\label{eq:BS}`, lines 148–152) and Appendix A.4 (lines 825–840):
  `brierThresholdScore`, `brierThresholdScore_eq_exceedance_sq`,
  `expectedScore_brierThresholdScore`, `isProperScoringRule_brierThresholdScore`,
  `not_isStrictlyProperScoringRule_brierThresholdScore`.
* Section 2.2, Eq. (7) (`\label{eq:CRPS_bs}`, line 163): `Statistics.crps`,
  `crps_eq_integral_brierThresholdScore`.
* Section 3, Proposition 1 (`\label{prop:transformation_SR}`, lines 292–298) and Appendix C.1
  (`\label{appendix:aggregation-transformation}`, lines 1043–1068): `pushforwardClass`,
  `transformScoringRule`, `expectedScore_transformScoringRule`,
  `expectedScore_transformScoringRule_le_iff`, `isProperScoringRule_transformScoringRule`,
  `isStrictlyProperScoringRule_transformScoringRule`,
  `isProperScoringRule_transformScoringRule_euclidean`,
  `isStrictlyProperScoringRule_transformScoringRule_euclidean`.
* Section 3, Proposition 2 (`\label{prop:aggregation_SR}`, lines 304–310):
  `aggregateScoringRule`, `expectedScore_aggregateScoringRule`,
  `isProperScoringRule_aggregateScoringRule`, `isStrictlyProperScoringRule_aggregateScoringRule`.
* Section 3, Corollary 1 (`\label{cor:agg+transform_SR}`, lines 318–326):
  `aggregateTransformScoringRule`, `isProperScoringRule_aggregateTransformScoringRule`,
  `isStrictlyProperScoringRule_aggregateTransformScoringRule`.
* Appendix D, Corollary 2 (`\label{appendix:general_cor}`, lines 1144–1152):
  `heterogeneousAggregateTransformScoringRule`,
  `isProperScoringRule_heterogeneousAggregateTransformScoringRule`,
  `isStrictlyProperScoringRule_heterogeneousAggregateTransformScoringRule`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_00650

/-!
### Section 2.1: Calibration, Sharpness, and Propriety of Scoring Rules

Formalization of scoring rules, expected scores, entropy, divergence, negative-oriented propriety
(Eq. (1)), strict propriety, and forecast efficiency (lines 120–127).
-/

section CoreInterface

/-- A scoring rule on a measurable observation space `E` assigns a real value `S F y` to each
predictive measure `F : Measure E` and observation `y : E`. -/
abbrev ScoringRule (E : Type*) [MeasurableSpace E] := Measure E → E → ℝ

variable {E : Type*} [MeasurableSpace E]

/-- The expected score $\mathbb{E}_G[\mathrm{S}(F, Y)] = \int \mathrm{S}(F, y)\,G(\mathrm{d}y)$ of
a predictive distribution `F` evaluated under a true distribution `G`. -/
noncomputable def expectedScore (S : Measure E → E → ℝ) (F G : Measure E) : ℝ := ∫ y, S F y ∂G

/-- Unfolding lemma for `expectedScore`. -/
theorem expectedScore_def (S : Measure E → E → ℝ) (F G : Measure E) :
    expectedScore S F G = ∫ y, S F y ∂G := rfl

/-- The entropy $e_{\mathrm{S}}(F) = \mathbb{E}_F[\mathrm{S}(F, Y)]$ associated with a scoring rule
`S`, measuring the sharpness of a predictive distribution `F`. -/
noncomputable def scoreEntropy (S : Measure E → E → ℝ) (F : Measure E) : ℝ := expectedScore S F F

/-- Unfolding lemma for `scoreEntropy`. -/
theorem scoreEntropy_def (S : Measure E → E → ℝ) (F : Measure E) :
    scoreEntropy S F = expectedScore S F F := rfl

/-- The divergence $d_{\mathrm{S}}(F, G) = \mathbb{E}_G[\mathrm{S}(F, Y)] - e_{\mathrm{S}}(G)$ of a
forecast `F` from a true distribution `G` under a scoring rule `S`. -/
noncomputable def scoreDivergence (S : Measure E → E → ℝ) (F G : Measure E) : ℝ :=
  expectedScore S F G - scoreEntropy S G

/-- Unfolding lemma for `scoreDivergence`. -/
theorem scoreDivergence_def (S : Measure E → E → ℝ) (F G : Measure E) :
    scoreDivergence S F G = expectedScore S F G - scoreEntropy S G := rfl

/-- A scoring rule `S` is proper relative to a class `ℱ` of measures (in the negative-oriented
convention) if `S F` is `G`-integrable for all `F, G ∈ ℱ` and
$\mathbb{E}_G[\mathrm{S}(G, Y)] \le \mathbb{E}_G[\mathrm{S}(F, Y)]$ for all `F, G ∈ ℱ`. -/
def IsProperScoringRule (S : Measure E → E → ℝ) (ℱ : Set (Measure E)) : Prop :=
  (∀ F ∈ ℱ, ∀ G ∈ ℱ, Integrable (S F) G) ∧
    ∀ F ∈ ℱ, ∀ G ∈ ℱ, expectedScore S G G ≤ expectedScore S F G

/-- Unfolding lemma for `IsProperScoringRule`. -/
theorem isProperScoringRule_def (S : Measure E → E → ℝ) (ℱ : Set (Measure E)) :
    IsProperScoringRule S ℱ = ((∀ F ∈ ℱ, ∀ G ∈ ℱ, Integrable (S F) G) ∧
      ∀ F ∈ ℱ, ∀ G ∈ ℱ, expectedScore S G G ≤ expectedScore S F G) := rfl

/-- Characterization of `IsProperScoringRule`. -/
@[simp, grind =]
theorem isProperScoringRule_iff (S : Measure E → E → ℝ) (ℱ : Set (Measure E)) :
    IsProperScoringRule S ℱ ↔ (∀ F ∈ ℱ, ∀ G ∈ ℱ, Integrable (S F) G) ∧
      ∀ F ∈ ℱ, ∀ G ∈ ℱ, expectedScore S G G ≤ expectedScore S F G := Iff.rfl

/-- Under a proper scoring rule on `ℱ`, `S F` is `G`-integrable for all `F, G ∈ ℱ`. -/
theorem IsProperScoringRule.integrable {S : Measure E → E → ℝ} {ℱ : Set (Measure E)}
    (hS : IsProperScoringRule S ℱ) {F G : Measure E} (hF : F ∈ ℱ) (hG : G ∈ ℱ) :
    Integrable (S F) G := hS.1 F hF G hG

/-- Fundamental propriety inequality $\mathbb{E}_G[\mathrm{S}(G, Y)] \le
\mathbb{E}_G[\mathrm{S}(F, Y)]$ for `F, G ∈ ℱ`. -/
theorem IsProperScoringRule.expectedScore_self_le {S : Measure E → E → ℝ} {ℱ : Set (Measure E)}
    (hS : IsProperScoringRule S ℱ) {F G : Measure E} (hF : F ∈ ℱ) (hG : G ∈ ℱ) :
    expectedScore S G G ≤ expectedScore S F G := hS.2 F hF G hG

/-- For a proper scoring rule, the divergence $d_{\mathrm{S}}(F, G)$ is nonnegative for all
`F, G ∈ ℱ`. -/
theorem IsProperScoringRule.scoreDivergence_nonneg {S : Measure E → E → ℝ} {ℱ : Set (Measure E)}
    (hS : IsProperScoringRule S ℱ) {F G : Measure E} (hF : F ∈ ℱ) (hG : G ∈ ℱ) :
    0 ≤ scoreDivergence S F G := sub_nonneg.mpr (hS.2 F hF G hG)

/-- Propriety is monotone with respect to restriction to a subclass `ℱ' ⊆ ℱ`. -/
theorem IsProperScoringRule.mono {S : Measure E → E → ℝ} {ℱ ℱ' : Set (Measure E)}
    (hS : IsProperScoringRule S ℱ) (hsub : ℱ' ⊆ ℱ) : IsProperScoringRule S ℱ' :=
  ⟨fun _ hF _ hG ↦ hS.1 _ (hsub hF) _ (hsub hG), fun _ hF _ hG ↦ hS.2 _ (hsub hF) _ (hsub hG)⟩

/-- A scoring rule `S` is strictly proper relative to a class `ℱ` of measures if it is proper
relative to `ℱ` and equality $\mathbb{E}_G[\mathrm{S}(G, Y)] = \mathbb{E}_G[\mathrm{S}(F, Y)]$
holds for `F, G ∈ ℱ` if and only if `F = G`. -/
def IsStrictlyProperScoringRule (S : Measure E → E → ℝ) (ℱ : Set (Measure E)) : Prop :=
  IsProperScoringRule S ℱ ∧ ∀ F ∈ ℱ, ∀ G ∈ ℱ, expectedScore S G G = expectedScore S F G ↔ F = G

/-- Unfolding lemma for `IsStrictlyProperScoringRule`. -/
theorem isStrictlyProperScoringRule_def (S : Measure E → E → ℝ) (ℱ : Set (Measure E)) :
    IsStrictlyProperScoringRule S ℱ = (IsProperScoringRule S ℱ ∧
      ∀ F ∈ ℱ, ∀ G ∈ ℱ, expectedScore S G G = expectedScore S F G ↔ F = G) := rfl

/-- Characterization of `IsStrictlyProperScoringRule`. -/
@[simp, grind =]
theorem isStrictlyProperScoringRule_iff (S : Measure E → E → ℝ) (ℱ : Set (Measure E)) :
    IsStrictlyProperScoringRule S ℱ ↔ IsProperScoringRule S ℱ ∧
      ∀ F ∈ ℱ, ∀ G ∈ ℱ, expectedScore S G G = expectedScore S F G ↔ F = G := Iff.rfl

/-- A strictly proper scoring rule is proper. -/
theorem IsStrictlyProperScoringRule.isProperScoringRule {S : Measure E → E → ℝ}
    {ℱ : Set (Measure E)} (hS : IsStrictlyProperScoringRule S ℱ) : IsProperScoringRule S ℱ := hS.1

/-- Under a strictly proper scoring rule on `ℱ`, the expected score attains the entropy
$\mathbb{E}_G[\mathrm{S}(G, Y)]$ if and only if `F = G`. -/
theorem IsStrictlyProperScoringRule.expectedScore_eq_iff {S : Measure E → E → ℝ}
    {ℱ : Set (Measure E)} (hS : IsStrictlyProperScoringRule S ℱ) {F G : Measure E}
    (hF : F ∈ ℱ) (hG : G ∈ ℱ) : expectedScore S G G = expectedScore S F G ↔ F = G := hS.2 F hF G hG

/-- Under a strictly proper scoring rule on `ℱ`, any forecast `F ∈ ℱ` distinct from the true
distribution `G ∈ ℱ` has strictly larger expected score. -/
theorem IsStrictlyProperScoringRule.expectedScore_self_lt_of_ne {S : Measure E → E → ℝ}
    {ℱ : Set (Measure E)} (hS : IsStrictlyProperScoringRule S ℱ) {F G : Measure E}
    (hF : F ∈ ℱ) (hG : G ∈ ℱ) (hne : F ≠ G) : expectedScore S G G < expectedScore S F G :=
  lt_of_le_of_ne (hS.1.expectedScore_self_le hF hG)
    (fun h ↦ hne ((hS.expectedScore_eq_iff hF hG).mp h))

/-- Under a strictly proper scoring rule on `ℱ`, the score divergence vanishes if and only if
`F = G`. -/
theorem IsStrictlyProperScoringRule.scoreDivergence_eq_zero_iff {S : Measure E → E → ℝ}
    {ℱ : Set (Measure E)} (hS : IsStrictlyProperScoringRule S ℱ) {F G : Measure E}
    (hF : F ∈ ℱ) (hG : G ∈ ℱ) : scoreDivergence S F G = 0 ↔ F = G := by
  rw [scoreDivergence, sub_eq_zero, scoreEntropy, eq_comm]
  exact hS.expectedScore_eq_iff hF hG

/-- Strict propriety is monotone with respect to restriction to a subclass `ℱ' ⊆ ℱ`. -/
theorem IsStrictlyProperScoringRule.mono {S : Measure E → E → ℝ} {ℱ ℱ' : Set (Measure E)}
    (hS : IsStrictlyProperScoringRule S ℱ) (hsub : ℱ' ⊆ ℱ) : IsStrictlyProperScoringRule S ℱ' :=
  ⟨hS.1.mono hsub, fun _ hF _ hG ↦ hS.2 _ (hsub hF) _ (hsub hG)⟩

/-- A forecast `F` is efficient relative to a scoring rule `S`, a class `ℱ`, and a true
distribution `G` if `F ∈ ℱ` and `F` minimizes the expected score `expectedScore S · G` over `ℱ`. -/
def IsEfficientForecast (S : Measure E → E → ℝ) (ℱ : Set (Measure E)) (G F : Measure E) : Prop :=
  F ∈ ℱ ∧ ∀ H ∈ ℱ, expectedScore S F G ≤ expectedScore S H G

/-- Unfolding lemma for `IsEfficientForecast`. -/
theorem isEfficientForecast_def (S : Measure E → E → ℝ) (ℱ : Set (Measure E)) (G F : Measure E) :
    IsEfficientForecast S ℱ G F = (F ∈ ℱ ∧ ∀ H ∈ ℱ, expectedScore S F G ≤ expectedScore S H G) :=
  rfl

/-- Characterization of `IsEfficientForecast`. -/
@[simp, grind =]
theorem isEfficientForecast_iff (S : Measure E → E → ℝ) (ℱ : Set (Measure E)) (G F : Measure E) :
    IsEfficientForecast S ℱ G F ↔ F ∈ ℱ ∧ ∀ H ∈ ℱ, expectedScore S F G ≤ expectedScore S H G :=
  Iff.rfl

/-- Under a proper scoring rule on `ℱ`, the true distribution `G ∈ ℱ` is always an efficient
forecast. -/
theorem IsProperScoringRule.isEfficientForecast_self {S : Measure E → E → ℝ}
    {ℱ : Set (Measure E)} (hS : IsProperScoringRule S ℱ) {G : Measure E} (hG : G ∈ ℱ) :
    IsEfficientForecast S ℱ G G := ⟨hG, fun _ hH ↦ hS.expectedScore_self_le hH hG⟩

/-- Under a proper scoring rule on `ℱ` and `G ∈ ℱ`, a forecast `F` is efficient if and only if
`F ∈ ℱ` and its expected score under `G` equals the entropy $\mathbb{E}_G[\mathrm{S}(G, Y)]$. -/
theorem IsProperScoringRule.isEfficientForecast_iff_expectedScore_eq {S : Measure E → E → ℝ}
    {ℱ : Set (Measure E)} (hS : IsProperScoringRule S ℱ) {G F : Measure E} (hG : G ∈ ℱ) :
    IsEfficientForecast S ℱ G F ↔ F ∈ ℱ ∧ expectedScore S G G = expectedScore S F G := by
  refine ⟨fun h ↦ ⟨h.1, le_antisymm (hS.expectedScore_self_le h.1 hG) (h.2 G hG)⟩, ?_⟩
  rintro ⟨hF, heq⟩
  exact ⟨hF, fun H hH ↦ heq ▸ hS.expectedScore_self_le hH hG⟩

/-- Under a strictly proper scoring rule on `ℱ`, the true distribution `G ∈ ℱ` is the unique
efficient forecast in `ℱ`. -/
theorem IsStrictlyProperScoringRule.isEfficientForecast_iff_eq {S : Measure E → E → ℝ}
    {ℱ : Set (Measure E)} (hS : IsStrictlyProperScoringRule S ℱ) {G F : Measure E} (hG : G ∈ ℱ) :
    IsEfficientForecast S ℱ G F ↔ F = G := by
  rw [hS.1.isEfficientForecast_iff_expectedScore_eq hG]
  refine ⟨fun ⟨hF, heq⟩ ↦ (hS.expectedScore_eq_iff hF hG).mp heq, ?_⟩
  rintro rfl
  exact ⟨hG, rfl⟩

end CoreInterface

/-!
### Section 3 & Appendix C.1: The Transformation Principle (Proposition 1)

Formalization of `pushforwardClass`, `transformScoringRule`, the change-of-variables identity
(Appendix C.1, lines 1048–1055), and Proposition 1 (`\label{prop:transformation_SR}`, lines
292–298, Appendix C.1 lines 1058–1068).
-/

section TransformationPrinciple

variable {E E' E'' : Type*} [MeasurableSpace E] [MeasurableSpace E'] [MeasurableSpace E'']

/-- The pushforward class $T(\mathcal{F}) = \{F \circ T^{-1} : F \in \mathcal{F}\}$ of predictive
measures under a transformation `T : E → E'`. -/
noncomputable def pushforwardClass (T : E → E') (ℱ : Set (Measure E)) : Set (Measure E') :=
  Measure.map T '' ℱ

/-- Unfolding lemma for `pushforwardClass`. -/
theorem pushforwardClass_def (T : E → E') (ℱ : Set (Measure E)) :
    pushforwardClass T ℱ = Measure.map T '' ℱ := rfl

/-- Membership in `pushforwardClass T ℱ`. -/
@[simp, grind =]
theorem mem_pushforwardClass_iff {T : E → E'} {ℱ : Set (Measure E)} {F' : Measure E'} :
    F' ∈ pushforwardClass T ℱ ↔ ∃ F ∈ ℱ, F.map T = F' := Iff.rfl

/-- If `F ∈ ℱ`, then `F.map T ∈ pushforwardClass T ℱ`. -/
theorem map_mem_pushforwardClass {T : E → E'} {ℱ : Set (Measure E)} {F : Measure E} (hF : F ∈ ℱ) :
    F.map T ∈ pushforwardClass T ℱ := ⟨F, hF, rfl⟩

/-- The transformed scoring rule $\mathrm{S}_T(F, y) = \mathrm{S}(T(F), T(y))$ obtained by pulling
back a scoring rule `S` on `E'` along a transformation `T : E → E'`. -/
noncomputable def transformScoringRule (S : Measure E' → E' → ℝ) (T : E → E')
    (F : Measure E) (y : E) : ℝ := S (F.map T) (T y)

/-- Unfolding lemma for `transformScoringRule`. -/
theorem transformScoringRule_def (S : Measure E' → E' → ℝ) (T : E → E') (F : Measure E) (y : E) :
    transformScoringRule S T F y = S (F.map T) (T y) := rfl

/-- Evaluation of `transformScoringRule`. -/
@[simp, grind =]
theorem transformScoringRule_apply (S : Measure E' → E' → ℝ) (T : E → E') (F : Measure E) (y : E) :
    transformScoringRule S T F y = S (F.map T) (T y) := rfl

/-- Transforming a scoring rule by the identity map yields the original scoring rule. -/
@[simp, grind =]
theorem transformScoringRule_id (S : Measure E → E → ℝ) :
    transformScoringRule S (id : E → E) = S := by ext F y; simp [transformScoringRule]

/-- Transforming a scoring rule along a composition `T₂ ∘ T₁` of measurable transformations equals
iterated transformation. -/
theorem transformScoringRule_comp (S : Measure E'' → E'' → ℝ) {T₂ : E' → E''} {T₁ : E → E'}
    (hT₂ : Measurable T₂) (hT₁ : Measurable T₁) :
    transformScoringRule S (T₂ ∘ T₁) = transformScoringRule (transformScoringRule S T₂) T₁ := by
  ext F y; simp [transformScoringRule, Measure.map_map hT₂ hT₁]

/-- If `T : E → E'` is measurable and `S (F.map T)` is integrable under `G.map T`, then
`transformScoringRule S T F` is integrable under `G`. -/
theorem integrable_transformScoringRule {S : Measure E' → E' → ℝ} {T : E → E'}
    (hT : Measurable T) {F G : Measure E} (hS : Integrable (S (F.map T)) (G.map T)) :
    Integrable (transformScoringRule S T F) G := hS.comp_measurable hT

/-- Change-of-variables identity for the expected score of a transformed scoring rule when
`S (F.map T)` is integrable under `G.map T`:
$\mathbb{E}_G[\mathrm{S}_T(F, Y)] = \mathbb{E}_{T(G)}[\mathrm{S}(T(F), Y')]$. -/
theorem expectedScore_transformScoringRule {S : Measure E' → E' → ℝ} {T : E → E'}
    (hT : Measurable T) {F G : Measure E} (hS : Integrable (S (F.map T)) (G.map T)) :
    expectedScore (transformScoringRule S T) F G = expectedScore S (F.map T) (G.map T) :=
  (MeasureTheory.integral_map hT.aemeasurable hS.aestronglyMeasurable).symm

/-- Equivalence between the propriety inequality for `S` on the pushforward measures `(F.map T)` and
`(G.map T)` and the propriety inequality for `transformScoringRule S T` on `F` and `G`. -/
theorem expectedScore_transformScoringRule_le_iff {S : Measure E' → E' → ℝ} {T : E → E'}
    (hT : Measurable T) {F G : Measure E}
    (hFG : Integrable (S (F.map T)) (G.map T)) (hGG : Integrable (S (G.map T)) (G.map T)) :
    expectedScore S (G.map T) (G.map T) ≤ expectedScore S (F.map T) (G.map T) ↔
      expectedScore (transformScoringRule S T) G G ≤
        expectedScore (transformScoringRule S T) F G := by
  rw [expectedScore_transformScoringRule hT hFG, expectedScore_transformScoringRule hT hGG]

/-- **Transformation Principle (Propriety)**: If `T : E → E'` is measurable and `S` is a proper
scoring rule relative to the pushforward class `pushforwardClass T ℱ`, then the transformed
scoring rule `transformScoringRule S T` is proper relative to `ℱ`. -/
theorem isProperScoringRule_transformScoringRule {S : Measure E' → E' → ℝ} {T : E → E'}
    {ℱ : Set (Measure E)} (hT : Measurable T)
    (hS : IsProperScoringRule S (pushforwardClass T ℱ)) :
    IsProperScoringRule (transformScoringRule S T) ℱ := by
  refine ⟨fun F hF G hG ↦ ?_, fun F hF G hG ↦ ?_⟩
  · exact integrable_transformScoringRule hT
      (hS.integrable (map_mem_pushforwardClass hF) (map_mem_pushforwardClass hG))
  · have hFG := hS.integrable (map_mem_pushforwardClass hF) (map_mem_pushforwardClass hG)
    have hGG := hS.integrable (map_mem_pushforwardClass hG) (map_mem_pushforwardClass hG)
    rw [← expectedScore_transformScoringRule_le_iff hT hFG hGG]
    exact hS.expectedScore_self_le (map_mem_pushforwardClass hF) (map_mem_pushforwardClass hG)

/-- **Transformation Principle (Strict Propriety)**: If `T : E → E'` is an injective measurable
transformation between standard Borel spaces and `S` is strictly proper relative to
`pushforwardClass T ℱ`, then `transformScoringRule S T` is strictly proper relative to `ℱ`. -/
theorem isStrictlyProperScoringRule_transformScoringRule
    [StandardBorelSpace E] [StandardBorelSpace E']
    {S : Measure E' → E' → ℝ} {T : E → E'} {ℱ : Set (Measure E)}
    (hT_meas : Measurable T) (hT_inj : Function.Injective T)
    (hS : IsStrictlyProperScoringRule S (pushforwardClass T ℱ)) :
    IsStrictlyProperScoringRule (transformScoringRule S T) ℱ := by
  refine ⟨isProperScoringRule_transformScoringRule hT_meas hS.1, fun F hF G hG ↦ ?_⟩
  have hFG := hS.1.integrable (map_mem_pushforwardClass hF) (map_mem_pushforwardClass hG)
  have hGG := hS.1.integrable (map_mem_pushforwardClass hG) (map_mem_pushforwardClass hG)
  rw [expectedScore_transformScoringRule hT_meas hGG,
    expectedScore_transformScoringRule hT_meas hFG,
    hS.expectedScore_eq_iff (map_mem_pushforwardClass hF) (map_mem_pushforwardClass hG)]
  exact (hT_meas.measurableEmbedding hT_inj).map_injective.eq_iff

/-- Euclidean specialization of the transformation principle for propriety: a measurable map
$T : \mathbb{R}^d \to \mathbb{R}^k$ pulls back any scoring rule proper on $T(\mathcal{F})$ to a
scoring rule proper on $\mathcal{F}$. -/
theorem isProperScoringRule_transformScoringRule_euclidean {d k : ℕ}
    {S : Measure (EuclideanSpace ℝ (Fin k)) → EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {ℱ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (hT : Measurable T) (hS : IsProperScoringRule S (pushforwardClass T ℱ)) :
    IsProperScoringRule (transformScoringRule S T) ℱ :=
  isProperScoringRule_transformScoringRule hT hS

/-- Euclidean specialization of the transformation principle for strict propriety: an injective
measurable map $T : \mathbb{R}^d \to \mathbb{R}^k$ pulls back any scoring rule strictly proper on
$T(\mathcal{F})$ to a scoring rule strictly proper on $\mathcal{F}$. -/
theorem isStrictlyProperScoringRule_transformScoringRule_euclidean {d k : ℕ}
    {S : Measure (EuclideanSpace ℝ (Fin k)) → EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {ℱ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (hT_meas : Measurable T) (hT_inj : Function.Injective T)
    (hS : IsStrictlyProperScoringRule S (pushforwardClass T ℱ)) :
    IsStrictlyProperScoringRule (transformScoringRule S T) ℱ :=
  isStrictlyProperScoringRule_transformScoringRule hT_meas hT_inj hS

end TransformationPrinciple

/-!
### Section 3: The Aggregation Principle (Proposition 2)

Formalization of weighted finite sums of scoring rules `aggregateScoringRule` and Proposition 2
(`\label{prop:aggregation_SR}`, lines 304–310).
-/

section AggregationPrinciple

variable {ι E : Type*} [MeasurableSpace E]

/-- The aggregated scoring rule $\mathrm{S}_{\mathcal{S}, \bm{w}}(F, y) = \sum_{i \in s} w_i
\mathrm{S}_i(F, y)$ formed by a weighted finite sum of scoring rules `S i` with weights `w i`. -/
noncomputable def aggregateScoringRule (s : Finset ι) (w : ι → ℝ)
    (S : ι → Measure E → E → ℝ) (F : Measure E) (y : E) : ℝ := ∑ i ∈ s, w i * S i F y

/-- Unfolding lemma for `aggregateScoringRule`. -/
theorem aggregateScoringRule_def (s : Finset ι) (w : ι → ℝ)
    (S : ι → Measure E → E → ℝ) (F : Measure E) (y : E) :
    aggregateScoringRule s w S F y = ∑ i ∈ s, w i * S i F y := rfl

/-- Pointwise evaluation of `aggregateScoringRule`. -/
@[simp, grind =]
theorem aggregateScoringRule_apply (s : Finset ι) (w : ι → ℝ)
    (S : ι → Measure E → E → ℝ) (F : Measure E) (y : E) :
    aggregateScoringRule s w S F y = ∑ i ∈ s, w i * S i F y := rfl

/-- Aggregating over the empty index set yields the zero scoring rule. -/
theorem aggregateScoringRule_empty (w : ι → ℝ) (S : ι → Measure E → E → ℝ)
    (F : Measure E) (y : E) : aggregateScoringRule ∅ w S F y = 0 := Finset.sum_empty

/-- Aggregating over a singleton index set `{i}` yields `w i * S i F y`. -/
theorem aggregateScoringRule_singleton (i : ι) (w : ι → ℝ) (S : ι → Measure E → E → ℝ)
    (F : Measure E) (y : E) : aggregateScoringRule {i} w S F y = w i * S i F y := by
  simp [aggregateScoringRule]

/-- If each component scoring rule `S i F` is `G`-integrable for `i ∈ s`, then the aggregated
scoring rule `aggregateScoringRule s w S F` is `G`-integrable. -/
theorem integrable_aggregateScoringRule {s : Finset ι} {w : ι → ℝ}
    {S : ι → Measure E → E → ℝ} {F G : Measure E} (hS : ∀ i ∈ s, Integrable (S i F) G) :
    Integrable (aggregateScoringRule s w S F) G :=
  integrable_finsetSum s (fun i hi ↦ (hS i hi).const_mul (w i))

/-- Linearity of the expected score for an aggregated scoring rule:
$\mathbb{E}_G[\mathrm{S}_{\mathcal{S}, \bm{w}}(F, Y)] =
\sum_{i \in s} w_i \mathbb{E}_G[\mathrm{S}_i(F, Y)]$. -/
theorem expectedScore_aggregateScoringRule {s : Finset ι} {w : ι → ℝ}
    {S : ι → Measure E → E → ℝ} {F G : Measure E} (hS : ∀ i ∈ s, Integrable (S i F) G) :
    expectedScore (aggregateScoringRule s w S) F G =
      ∑ i ∈ s, w i * expectedScore (S i) F G := by
  unfold expectedScore aggregateScoringRule
  rw [integral_finsetSum s (fun i hi ↦ (hS i hi).const_mul (w i))]
  exact Finset.sum_congr rfl (fun i _ ↦ integral_const_mul (w i) (S i F))

/-- **Aggregation Principle (Propriety)**: If `S i` is proper relative to `ℱ` and `0 ≤ w i` for
every `i ∈ s`, then `aggregateScoringRule s w S` is proper relative to `ℱ`. -/
theorem isProperScoringRule_aggregateScoringRule {s : Finset ι} {w : ι → ℝ}
    {S : ι → Measure E → E → ℝ} {ℱ : Set (Measure E)}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hS : ∀ i ∈ s, IsProperScoringRule (S i) ℱ) :
    IsProperScoringRule (aggregateScoringRule s w S) ℱ := by
  refine ⟨fun F hF G hG ↦ integrable_aggregateScoringRule (fun i hi ↦ (hS i hi).integrable hF hG),
    fun F hF G hG ↦ ?_⟩
  rw [expectedScore_aggregateScoringRule (fun i hi ↦ (hS i hi).integrable hG hG),
    expectedScore_aggregateScoringRule (fun i hi ↦ (hS i hi).integrable hF hG)]
  exact Finset.sum_le_sum (fun i hi ↦
    mul_le_mul_of_nonneg_left ((hS i hi).expectedScore_self_le hF hG) (hw i hi))

/-- **Aggregation Principle (Strict Propriety)**: If `S i` is proper relative to `ℱ` and `0 ≤ w i`
for all `i ∈ s`, and there exists `i₀ ∈ s` with `0 < w i₀` such that `S i₀` is strictly proper
relative to `ℱ`, then `aggregateScoringRule s w S` is strictly proper relative to `ℱ`. -/
theorem isStrictlyProperScoringRule_aggregateScoringRule {s : Finset ι} {w : ι → ℝ}
    {S : ι → Measure E → E → ℝ} {ℱ : Set (Measure E)}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hS : ∀ i ∈ s, IsProperScoringRule (S i) ℱ)
    (hstrict : ∃ i₀ ∈ s, 0 < w i₀ ∧ IsStrictlyProperScoringRule (S i₀) ℱ) :
    IsStrictlyProperScoringRule (aggregateScoringRule s w S) ℱ := by
  refine ⟨isProperScoringRule_aggregateScoringRule hw hS, fun F hF G hG ↦ ?_⟩
  refine ⟨fun heq ↦ ?_, fun hFG ↦ by rw [hFG]⟩
  obtain ⟨i₀, hi₀, hw₀, hS₀⟩ := hstrict
  have hsum_eq :
      ∑ i ∈ s, w i * expectedScore (S i) G G = ∑ i ∈ s, w i * expectedScore (S i) F G := by
    rwa [← expectedScore_aggregateScoringRule (fun i hi ↦ (hS i hi).integrable hG hG),
      ← expectedScore_aggregateScoringRule (fun i hi ↦ (hS i hi).integrable hF hG)]
  have hle : ∀ i ∈ s, w i * expectedScore (S i) G G ≤ w i * expectedScore (S i) F G :=
    fun i hi ↦ mul_le_mul_of_nonneg_left ((hS i hi).expectedScore_self_le hF hG) (hw i hi)
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
  have hi₀_eq : expectedScore (S i₀) G G = expectedScore (S i₀) F G :=
    mul_left_cancel₀ hw₀.ne' (hall i₀ hi₀)
  exact (hS₀.expectedScore_eq_iff hF hG).mp hi₀_eq

end AggregationPrinciple

/-!
### Section 3 (Corollary 1) & Appendix D (Corollary 2): Combined Aggregation and Transformation

Formalization of `aggregateTransformScoringRule` (Corollary 1,
lines 318–326) and `heterogeneousAggregateTransformScoringRule` (Appendix D, Corollary 2, lines
1144–1152).
-/

section CombinedAggregationTransformation

variable {ι E E' : Type*} [MeasurableSpace E] [MeasurableSpace E']

/-- Homogeneous aggregation-and-transformation scoring rule
$\mathrm{S}_{\mathcal{S}_{\mathcal{T}}, \bm{w}}(F, y) = \sum_{i \in s} w_i \mathrm{S}(T_i(F),
T_i(y))$ combining transformations `T : ι → E → E'` into a common target space `E'` with a common
base scoring rule `S`. -/
noncomputable def aggregateTransformScoringRule (s : Finset ι) (w : ι → ℝ)
    (T : ι → E → E') (S : Measure E' → E' → ℝ) (F : Measure E) (y : E) : ℝ :=
  aggregateScoringRule s w (fun i ↦ transformScoringRule S (T i)) F y

/-- Unfolding lemma for `aggregateTransformScoringRule`. -/
theorem aggregateTransformScoringRule_def (s : Finset ι) (w : ι → ℝ)
    (T : ι → E → E') (S : Measure E' → E' → ℝ) (F : Measure E) (y : E) :
    aggregateTransformScoringRule s w T S F y =
      aggregateScoringRule s w (fun i ↦ transformScoringRule S (T i)) F y := rfl

/-- Explicit sum formula for `aggregateTransformScoringRule`. -/
@[simp, grind =]
theorem aggregateTransformScoringRule_apply (s : Finset ι) (w : ι → ℝ)
    (T : ι → E → E') (S : Measure E' → E' → ℝ) (F : Measure E) (y : E) :
    aggregateTransformScoringRule s w T S F y = ∑ i ∈ s, w i * S (F.map (T i)) (T i y) := rfl

/-- Expected score of a homogeneous aggregation-and-transformation scoring rule. -/
theorem expectedScore_aggregateTransformScoringRule {s : Finset ι} {w : ι → ℝ}
    {T : ι → E → E'} {S : Measure E' → E' → ℝ} {F G : Measure E}
    (hT : ∀ i ∈ s, Measurable (T i))
    (hS : ∀ i ∈ s, Integrable (S (F.map (T i))) (G.map (T i))) :
    expectedScore (aggregateTransformScoringRule s w T S) F G =
      ∑ i ∈ s, w i * expectedScore S (F.map (T i)) (G.map (T i)) := by
  unfold aggregateTransformScoringRule
  rw [expectedScore_aggregateScoringRule
    (fun i hi ↦ integrable_transformScoringRule (hT i hi) (hS i hi))]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [expectedScore_transformScoringRule (hT i hi) (hS i hi)]

/-- **Combined Aggregation and Transformation (Propriety)**: If each transformation `T i` is
measurable, `0 ≤ w i`, and `S` is proper relative to `pushforwardClass (T i) ℱ` for all `i ∈ s`,
then `aggregateTransformScoringRule s w T S` is proper relative to `ℱ`. -/
theorem isProperScoringRule_aggregateTransformScoringRule {s : Finset ι} {w : ι → ℝ}
    {T : ι → E → E'} {S : Measure E' → E' → ℝ} {ℱ : Set (Measure E)}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hT : ∀ i ∈ s, Measurable (T i))
    (hS : ∀ i ∈ s, IsProperScoringRule S (pushforwardClass (T i) ℱ)) :
    IsProperScoringRule (aggregateTransformScoringRule s w T S) ℱ :=
  isProperScoringRule_aggregateScoringRule hw
    (fun i hi ↦ isProperScoringRule_transformScoringRule (hT i hi) (hS i hi))

/-- **Combined Aggregation and Transformation (Strict Propriety)**: If `E` and `E'` are standard
Borel spaces, `0 ≤ w i`, `T i` is measurable, and `S` is proper on `pushforwardClass (T i) ℱ` for
all `i ∈ s`, and there exists `i₀ ∈ s` with `0 < w i₀`, `T i₀` injective, and `S` strictly proper
on `pushforwardClass (T i₀) ℱ`, then `aggregateTransformScoringRule s w T S` is strictly proper
relative to `ℱ`. -/
theorem isStrictlyProperScoringRule_aggregateTransformScoringRule
    [StandardBorelSpace E] [StandardBorelSpace E']
    {s : Finset ι} {w : ι → ℝ} {T : ι → E → E'} {S : Measure E' → E' → ℝ} {ℱ : Set (Measure E)}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hT : ∀ i ∈ s, Measurable (T i))
    (hS : ∀ i ∈ s, IsProperScoringRule S (pushforwardClass (T i) ℱ))
    (hstrict : ∃ i₀ ∈ s, 0 < w i₀ ∧ Function.Injective (T i₀) ∧
      IsStrictlyProperScoringRule S (pushforwardClass (T i₀) ℱ)) :
    IsStrictlyProperScoringRule (aggregateTransformScoringRule s w T S) ℱ := by
  obtain ⟨i₀, hi₀, hw₀, hinj₀, hS₀⟩ := hstrict
  exact isStrictlyProperScoringRule_aggregateScoringRule hw
    (fun i hi ↦ isProperScoringRule_transformScoringRule (hT i hi) (hS i hi))
    ⟨i₀, hi₀, hw₀, isStrictlyProperScoringRule_transformScoringRule (hT i₀ hi₀) hinj₀ hS₀⟩

variable {E_i : ι → Type*} [∀ i, MeasurableSpace (E_i i)]

/-- Heterogeneous aggregation-and-transformation scoring rule
$\mathrm{S}_{\mathcal{S}_{\mathcal{T}}, \bm{w}}(F, y) = \sum_{i \in s} w_i \mathrm{S}_i(T_i(F),
T_i(y))$ allowing distinct target measurable spaces `E_i i` and distinct scoring rules `S i` for
each index `i`. -/
noncomputable def heterogeneousAggregateTransformScoringRule (s : Finset ι) (w : ι → ℝ)
    (T : ∀ i, E → E_i i) (S : ∀ i, Measure (E_i i) → E_i i → ℝ) (F : Measure E) (y : E) : ℝ :=
  aggregateScoringRule s w (fun i ↦ transformScoringRule (S i) (T i)) F y

/-- Unfolding lemma for `heterogeneousAggregateTransformScoringRule`. -/
theorem heterogeneousAggregateTransformScoringRule_def (s : Finset ι) (w : ι → ℝ)
    (T : ∀ i, E → E_i i) (S : ∀ i, Measure (E_i i) → E_i i → ℝ) (F : Measure E) (y : E) :
    heterogeneousAggregateTransformScoringRule s w T S F y =
      aggregateScoringRule s w (fun i ↦ transformScoringRule (S i) (T i)) F y := rfl

/-- Explicit sum formula for `heterogeneousAggregateTransformScoringRule`. -/
@[simp, grind =]
theorem heterogeneousAggregateTransformScoringRule_apply (s : Finset ι) (w : ι → ℝ)
    (T : ∀ i, E → E_i i) (S : ∀ i, Measure (E_i i) → E_i i → ℝ) (F : Measure E) (y : E) :
    heterogeneousAggregateTransformScoringRule s w T S F y =
      ∑ i ∈ s, w i * S i (F.map (T i)) (T i y) := rfl

/-- Expected score of a heterogeneous aggregation-and-transformation scoring rule. -/
theorem expectedScore_heterogeneousAggregateTransformScoringRule {s : Finset ι} {w : ι → ℝ}
    {T : ∀ i, E → E_i i} {S : ∀ i, Measure (E_i i) → E_i i → ℝ} {F G : Measure E}
    (hT : ∀ i ∈ s, Measurable (T i))
    (hS : ∀ i ∈ s, Integrable (S i (F.map (T i))) (G.map (T i))) :
    expectedScore (heterogeneousAggregateTransformScoringRule s w T S) F G =
      ∑ i ∈ s, w i * expectedScore (S i) (F.map (T i)) (G.map (T i)) := by
  unfold heterogeneousAggregateTransformScoringRule
  rw [expectedScore_aggregateScoringRule
    (fun i hi ↦ integrable_transformScoringRule (hT i hi) (hS i hi))]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [expectedScore_transformScoringRule (hT i hi) (hS i hi)]

/-- **Heterogeneous Combined Aggregation and Transformation (Propriety)**: If each `T i : E → E_i i`
is measurable, `0 ≤ w i`, and each scoring rule `S i` is proper relative to
`pushforwardClass (T i) ℱ` for `i ∈ s`, then `heterogeneousAggregateTransformScoringRule s w T S`
is proper relative to `ℱ`. -/
theorem isProperScoringRule_heterogeneousAggregateTransformScoringRule {s : Finset ι} {w : ι → ℝ}
    {T : ∀ i, E → E_i i} {S : ∀ i, Measure (E_i i) → E_i i → ℝ} {ℱ : Set (Measure E)}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hT : ∀ i ∈ s, Measurable (T i))
    (hS : ∀ i ∈ s, IsProperScoringRule (S i) (pushforwardClass (T i) ℱ)) :
    IsProperScoringRule (heterogeneousAggregateTransformScoringRule s w T S) ℱ :=
  isProperScoringRule_aggregateScoringRule hw
    (fun i hi ↦ isProperScoringRule_transformScoringRule (hT i hi) (hS i hi))

/-- **Heterogeneous Combined Aggregation and Transformation (Strict Propriety)**: If `E` and each
`E_i i` are standard Borel spaces, `0 ≤ w i`, `T i` is measurable, and `S i` is proper on
`pushforwardClass (T i) ℱ` for all `i ∈ s`, and there exists `i₀ ∈ s` with `0 < w i₀`, `T i₀`
injective, and `S i₀` strictly proper on `pushforwardClass (T i₀) ℱ`, then
`heterogeneousAggregateTransformScoringRule s w T S` is strictly proper relative to `ℱ`. -/
theorem isStrictlyProperScoringRule_heterogeneousAggregateTransformScoringRule
    [StandardBorelSpace E] [∀ i, StandardBorelSpace (E_i i)]
    {s : Finset ι} {w : ι → ℝ} {T : ∀ i, E → E_i i}
    {S : ∀ i, Measure (E_i i) → E_i i → ℝ} {ℱ : Set (Measure E)}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hT : ∀ i ∈ s, Measurable (T i))
    (hS : ∀ i ∈ s, IsProperScoringRule (S i) (pushforwardClass (T i) ℱ))
    (hstrict : ∃ i₀ ∈ s, 0 < w i₀ ∧ Function.Injective (T i₀) ∧
      IsStrictlyProperScoringRule (S i₀) (pushforwardClass (T i₀) ℱ)) :
    IsStrictlyProperScoringRule (heterogeneousAggregateTransformScoringRule s w T S) ℱ := by
  obtain ⟨i₀, hi₀, hw₀, hinj₀, hS₀⟩ := hstrict
  exact isStrictlyProperScoringRule_aggregateScoringRule hw
    (fun i hi ↦ isProperScoringRule_transformScoringRule (hT i hi) (hS i hi))
    ⟨i₀, hi₀, hw₀, isStrictlyProperScoringRule_transformScoringRule (hT i₀ hi₀) hinj₀ hS₀⟩

end CombinedAggregationTransformation

/-!
### Section 2.2 & Appendix A.1, A.4: Probability Measure Classes and Univariate Primitives

Formalization of `probClass` ($\mathcal{P}(E)$), `probMomentClass` ($\mathcal{P}_p(E)$), univariate
moments (`mean1D`, `ProbabilityTheory.variance`, `stdDev1D`), univariate squared error
`univariateSE` (Eq. (2) `\label{eq:SE}` and Appendix A.1), threshold Brier score
`brierThresholdScore` (Eq. (5) `\label{eq:BS}` and Appendix A.4), and the Brier-integral bridge
for `Statistics.crps` (Eq. (6b) `\label{eq:CRPS_bs}`).
-/

section ProbabilityClasses

/-- The class $\mathcal{P}(E)$ of all probability measures on a measurable space `E`. -/
def probClass (E : Type*) [MeasurableSpace E] : Set (Measure E) := {F | IsProbabilityMeasure F}

/-- Unfolding lemma for `probClass`. -/
theorem probClass_def (E : Type*) [MeasurableSpace E] :
    probClass E = {F | IsProbabilityMeasure F} := rfl

/-- Membership in `probClass E`. -/
@[simp, grind =]
theorem mem_probClass_iff {E : Type*} [MeasurableSpace E] (F : Measure E) :
    F ∈ probClass E ↔ IsProbabilityMeasure F := Iff.rfl

/-- Every Dirac measure belongs to `probClass E`. -/
theorem dirac_mem_probClass {E : Type*} [MeasurableSpace E] (x : E) :
    Measure.dirac x ∈ probClass E := Measure.dirac.isProbabilityMeasure

/-- Pushing forward a probability measure along a map yields a probability measure. -/
theorem map_mem_probClass {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E']
    (T : E → E') {F : Measure E} (hF : F ∈ probClass E) : F.map T ∈ probClass E' := by
  have : IsProbabilityMeasure F := hF
  rw [mem_probClass_iff]
  infer_instance

/-- The pushforward of `probClass E` along any map `T : E → E'` is contained in `probClass E'`. -/
theorem pushforwardClass_probClass_subset {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E']
    (T : E → E') : pushforwardClass T (probClass E) ⊆ probClass E' := by
  rintro _ ⟨F, hF, rfl⟩
  exact map_mem_probClass T hF

/-- The class $\mathcal{P}_p(E)$ of probability measures on a normed space `E` with finite $p$-th
moment (`MemLp id p F`). -/
def probMomentClass (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] :
    Set (Measure E) := {F | IsProbabilityMeasure F ∧ MemLp id p F}

/-- Unfolding lemma for `probMomentClass`. -/
theorem probMomentClass_def (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] :
    probMomentClass p E = {F | IsProbabilityMeasure F ∧ MemLp id p F} := rfl

/-- Membership in `probMomentClass p E`. -/
@[simp, grind =]
theorem mem_probMomentClass_iff {p : ℝ≥0∞} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (F : Measure E) : F ∈ probMomentClass p E ↔ IsProbabilityMeasure F ∧ MemLp id p F := Iff.rfl

/-- Every measure in $\mathcal{P}_p(E)$ is a probability measure in $\mathcal{P}(E)$. -/
theorem probMomentClass_subset_probClass (p : ℝ≥0∞) (E : Type*)
    [NormedAddCommGroup E] [MeasurableSpace E] : probMomentClass p E ⊆ probClass E :=
  fun _ hF ↦ hF.1

/-- For `p ≤ q`, the moment class $\mathcal{P}_q(E)$ is contained in $\mathcal{P}_p(E)$. -/
theorem probMomentClass_anti {p q : ℝ≥0∞} (E : Type*)
    [NormedAddCommGroup E] [MeasurableSpace E] (hpq : p ≤ q) :
    probMomentClass q E ⊆ probMomentClass p E := by
  intro F hF
  have : IsProbabilityMeasure F := hF.1
  exact ⟨hF.1, hF.2.mono_exponent hpq⟩

/-- Every real Gaussian measure `gaussianReal μ v` belongs to $\mathcal{P}_p(\mathbb{R})$ for any
finite exponent `p ≠ ∞`. -/
theorem gaussianReal_mem_probMomentClass {p : ℝ≥0∞} (hp : p ≠ ∞) (μ : ℝ) (v : ℝ≥0) :
    gaussianReal μ v ∈ probMomentClass p ℝ := ⟨inferInstance, memLp_id_gaussianReal' p hp⟩

/-- Every Dirac measure on `ℝ` belongs to $\mathcal{P}_p(\mathbb{R})$ for any finite exponent
`p ≠ ∞`. -/
theorem dirac_mem_probMomentClass_real {p : ℝ≥0∞} (hp : p ≠ ∞) (x : ℝ) :
    Measure.dirac x ∈ probMomentClass p ℝ := by
  rw [← gaussianReal_zero_var x]
  exact gaussianReal_mem_probMomentClass hp x 0

end ProbabilityClasses

section UnivariateMomentsAndSE

/-- The mean $\mu_F = \int x\,F(\mathrm{d}x)$ of a measure `F` on `ℝ`. -/
noncomputable def mean1D (F : Measure ℝ) : ℝ := ∫ x, x ∂F

/-- Unfolding lemma for `mean1D`. -/
theorem mean1D_def (F : Measure ℝ) : mean1D F = ∫ x, x ∂F := rfl

/-- The mean of a Dirac measure at `x` is `x`. -/
@[simp, grind =]
theorem mean1D_dirac (x : ℝ) : mean1D (Measure.dirac x) = x := integral_dirac _ x

/-- The mean of a Gaussian distribution `gaussianReal μ v` is `μ`. -/
@[simp, grind =]
theorem mean1D_gaussianReal (μ : ℝ) (v : ℝ≥0) : mean1D (gaussianReal μ v) = μ :=
  integral_id_gaussianReal

/-- The standard deviation $\sigma_F = \sqrt{\mathrm{Var}(F)}$ of a measure `F` on `ℝ`. -/
noncomputable def stdDev1D (F : Measure ℝ) : ℝ := Real.sqrt (variance id F)

/-- Unfolding lemma for `stdDev1D`. -/
theorem stdDev1D_def (F : Measure ℝ) : stdDev1D F = Real.sqrt (variance id F) := rfl

/-- The standard deviation `stdDev1D F` is always nonnegative. -/
theorem stdDev1D_nonneg (F : Measure ℝ) : 0 ≤ stdDev1D F := Real.sqrt_nonneg _

/-- The square of `stdDev1D F` equals `variance id F`. -/
@[simp, grind =]
theorem sq_stdDev1D (F : Measure ℝ) : stdDev1D F ^ 2 = variance id F :=
  Real.sq_sqrt (variance_nonneg id F)

/-- The standard deviation of a Dirac measure is `0`. -/
@[simp, grind =]
theorem stdDev1D_dirac (x : ℝ) : stdDev1D (Measure.dirac x) = 0 := by simp [stdDev1D]

/-- The standard deviation of `gaussianReal μ v` is `√v`. -/
@[simp, grind =]
theorem stdDev1D_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    stdDev1D (gaussianReal μ v) = Real.sqrt v := by
  simp [stdDev1D, variance_id_gaussianReal]

/-- The univariate squared error scoring rule $\mathrm{SE}(F, y) = (\mu_F - y)^2$. -/
noncomputable def univariateSE (F : Measure ℝ) (y : ℝ) : ℝ := (mean1D F - y) ^ 2

/-- Unfolding lemma for `univariateSE`. -/
theorem univariateSE_def (F : Measure ℝ) (y : ℝ) : univariateSE F y = (mean1D F - y) ^ 2 := rfl

/-- Pointwise evaluation of `univariateSE`. -/
@[simp, grind =]
theorem univariateSE_apply (F : Measure ℝ) (y : ℝ) : univariateSE F y = (mean1D F - y) ^ 2 := rfl

/-- The univariate squared error is nonnegative everywhere. -/
theorem univariateSE_nonneg (F : Measure ℝ) (y : ℝ) : 0 ≤ univariateSE F y := sq_nonneg _

/-- For any forecast `F` and any probability measure `G` with finite second moment, `univariateSE F`
is `G`-integrable. -/
theorem integrable_univariateSE (F : Measure ℝ) {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : MemLp id 2 G) : Integrable (univariateSE F) G :=
  ((memLp_const (mean1D F)).sub hG).integrable_sq

/-- Closed-form expected univariate squared error:
$\mathbb{E}_G[\mathrm{SE}(F, Y)] = (\mu_F - \mu_G)^2 + \sigma_G^2$ for any forecast `F` and any
probability measure `G` with finite second moment. -/
theorem expectedScore_univariateSE (F : Measure ℝ) {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : MemLp id 2 G) :
    expectedScore univariateSE F G = (mean1D F - mean1D G) ^ 2 + variance id G := by
  have hG1 : Integrable (fun y : ℝ ↦ y) G := hG.integrable one_le_two
  have hsub : Integrable (fun y : ℝ ↦ y - mean1D G) G := hG1.sub (integrable_const _)
  have h1 : Integrable (fun _ : ℝ ↦ (mean1D F - mean1D G) ^ 2) G := integrable_const _
  have h2 : Integrable (fun y : ℝ ↦ 2 * (mean1D F - mean1D G) * (y - mean1D G)) G :=
    hsub.const_mul _
  have h12 : Integrable (fun y : ℝ ↦
      (mean1D F - mean1D G) ^ 2 - 2 * (mean1D F - mean1D G) * (y - mean1D G)) G := h1.sub h2
  have hsub_sq : Integrable (fun y : ℝ ↦ (y - mean1D G) ^ 2) G :=
    (hG.sub (memLp_const (mean1D G))).integrable_sq
  have hdecomp : ∀ y : ℝ, univariateSE F y =
      ((mean1D F - mean1D G) ^ 2 - 2 * (mean1D F - mean1D G) * (y - mean1D G)) +
        (y - mean1D G) ^ 2 := fun y ↦ by unfold univariateSE; ring
  have hvar : ∫ y, (y - mean1D G) ^ 2 ∂G = variance id G := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    rfl
  unfold expectedScore
  simp_rw [hdecomp]
  rw [integral_add h12 hsub_sq, integral_sub h1 h2,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    integral_const_mul, integral_sub hG1 (integrable_const _),
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hvar]
  change (mean1D F - mean1D G) ^ 2 - 2 * (mean1D F - mean1D G) * (mean1D G - mean1D G) +
    variance id G = (mean1D F - mean1D G) ^ 2 + variance id G
  ring

/-- The entropy of the univariate squared error is the variance:
$e_{\mathrm{SE}}(G) = \sigma_G^2$. -/
@[simp, grind =]
theorem scoreEntropy_univariateSE (G : Measure ℝ) :
    scoreEntropy univariateSE G = variance id G := by
  unfold scoreEntropy expectedScore univariateSE
  rw [variance_eq_integral measurable_id.aemeasurable]
  congr 1 with y
  change (mean1D G - y) ^ 2 = (y - mean1D G) ^ 2
  ring

/-- The score divergence of the univariate squared error is the squared mean difference:
$d_{\mathrm{SE}}(F, G) = (\mu_F - \mu_G)^2$. -/
theorem scoreDivergence_univariateSE (F : Measure ℝ) {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : MemLp id 2 G) : scoreDivergence univariateSE F G = (mean1D F - mean1D G) ^ 2 := by
  rw [scoreDivergence, expectedScore_univariateSE F hG, scoreEntropy_univariateSE,
    add_sub_cancel_right]

/-- The univariate squared error `univariateSE` is a proper scoring rule relative to
$\mathcal{P}_2(\mathbb{R})$. -/
theorem isProperScoringRule_univariateSE :
    IsProperScoringRule univariateSE (probMomentClass 2 ℝ) := by
  refine ⟨fun F _ G hG ↦ ?_, fun F _ G hG ↦ ?_⟩
  · have : IsProbabilityMeasure G := hG.1
    exact integrable_univariateSE F hG.2
  · have : IsProbabilityMeasure G := hG.1
    rw [expectedScore_univariateSE G hG.2, expectedScore_univariateSE F hG.2]
    linarith [sq_nonneg (mean1D F - mean1D G)]

/-- Under a true distribution `G` with finite second moment, `univariateSE` assigns the minimal
expected score to `F` if and only if $\mu_F = \mu_G$. -/
theorem expectedScore_univariateSE_eq_self_iff (F : Measure ℝ) {G : Measure ℝ}
    [IsProbabilityMeasure G] (hG : MemLp id 2 G) :
    expectedScore univariateSE G G = expectedScore univariateSE F G ↔ mean1D F = mean1D G := by
  rw [expectedScore_univariateSE G hG, expectedScore_univariateSE F hG]
  constructor
  · intro h
    have hsq : (mean1D F - mean1D G) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    rw [h]

/-- Efficient forecasts for `univariateSE` on $\mathcal{P}_2(\mathbb{R})$ are precisely the
distributions in $\mathcal{P}_2(\mathbb{R})$ matching the mean of the true distribution. -/
theorem isEfficientForecast_univariateSE_iff {F G : Measure ℝ} (hG : G ∈ probMomentClass 2 ℝ) :
    IsEfficientForecast univariateSE (probMomentClass 2 ℝ) G F ↔
      F ∈ probMomentClass 2 ℝ ∧ mean1D F = mean1D G := by
  have : IsProbabilityMeasure G := hG.1
  rw [isProperScoringRule_univariateSE.isEfficientForecast_iff_expectedScore_eq hG,
    expectedScore_univariateSE_eq_self_iff F hG.2]

/-- The univariate squared error is not strictly proper on $\mathcal{P}_2(\mathbb{R})$, since
distinct distributions in $\mathcal{P}_2(\mathbb{R})$ can share the same mean (for instance,
$\delta_0 = \mathcal{N}(0, 0)$ and $\mathcal{N}(0, 1)$). -/
theorem not_isStrictlyProperScoringRule_univariateSE :
    ¬ IsStrictlyProperScoringRule univariateSE (probMomentClass 2 ℝ) := by
  intro hstrict
  let F : Measure ℝ := gaussianReal 0 0
  let G : Measure ℝ := gaussianReal 0 1
  have hF : F ∈ probMomentClass 2 ℝ := gaussianReal_mem_probMomentClass ENNReal.ofNat_ne_top 0 0
  have hG : G ∈ probMomentClass 2 ℝ := gaussianReal_mem_probMomentClass ENNReal.ofNat_ne_top 0 1
  have hmean : mean1D F = mean1D G := by simp [F, G]
  have heq : expectedScore univariateSE G G = expectedScore univariateSE F G :=
    (expectedScore_univariateSE_eq_self_iff F hG.2).mpr hmean
  have hFG : F = G := (hstrict.expectedScore_eq_iff hF hG).mp heq
  exact zero_ne_one (gaussianReal_ext_iff.mp hFG).2

end UnivariateMomentsAndSE

/-!
### Section 2.2 (Eqs. (5), (6b)) & Appendix A.4: Brier Score and CRPS Bridge
-/

section BrierAndCRPS

/-- The threshold Brier score $\mathrm{BS}_t(F, y) = (F(t) - \mathbf{1}_{y \le t})^2$ at threshold
`t : ℝ`, where $F(t) = \mathrm{cdf}(F, t)$ is the cumulative distribution function of `F`. -/
noncomputable def brierThresholdScore (t : ℝ) (F : Measure ℝ) (y : ℝ) : ℝ :=
  (cdf F t - (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y) ^ 2

/-- Unfolding lemma for `brierThresholdScore`. -/
theorem brierThresholdScore_def (t : ℝ) (F : Measure ℝ) (y : ℝ) :
    brierThresholdScore t F y = (cdf F t - (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 := rfl

/-- Pointwise evaluation of `brierThresholdScore`. -/
@[simp, grind =]
theorem brierThresholdScore_apply (t : ℝ) (F : Measure ℝ) (y : ℝ) :
    brierThresholdScore t F y = (cdf F t - (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 := rfl

/-- The threshold Brier score is always nonnegative. -/
theorem brierThresholdScore_nonneg (t : ℝ) (F : Measure ℝ) (y : ℝ) :
    0 ≤ brierThresholdScore t F y := sq_nonneg _

/-- Evaluation of `brierThresholdScore t F y` when `y ≤ t`. -/
theorem brierThresholdScore_of_le {t : ℝ} (F : Measure ℝ) {y : ℝ} (hy : y ≤ t) :
    brierThresholdScore t F y = (cdf F t - 1) ^ 2 := by
  simp [brierThresholdScore, Set.indicator_of_mem (Set.mem_Iic.mpr hy)]

/-- Evaluation of `brierThresholdScore t F y` when `t < y`. -/
theorem brierThresholdScore_of_gt {t : ℝ} (F : Measure ℝ) {y : ℝ} (hy : t < y) :
    brierThresholdScore t F y = cdf F t ^ 2 := by
  simp [brierThresholdScore, Set.indicator_of_notMem (Set.notMem_Iic.mpr hy)]

/-- Equivalence of the cumulative-probability and exceedance-probability forms of the threshold
Brier score: $((1 - F(t)) - \mathbf{1}_{y > t})^2 = (F(t) - \mathbf{1}_{y \le t})^2$. -/
theorem brierThresholdScore_eq_exceedance_sq (t : ℝ) (F : Measure ℝ) (y : ℝ) :
    brierThresholdScore t F y =
      ((1 - cdf F t) - (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 := by
  rcases le_or_gt y t with hy | hy
  · rw [brierThresholdScore_of_le F hy, Set.indicator_of_notMem (Set.notMem_Ioi.mpr hy)]; ring
  · rw [brierThresholdScore_of_gt F hy, Set.indicator_of_mem (Set.mem_Ioi.mpr hy)]; ring

/-- The indicator function $\mathbf{1}_{y \le t}$ is idempotent: $(\mathbf{1}_{y \le t})^2 =
\mathbf{1}_{y \le t}$. -/
private theorem indicator_Iic_one_sq (t y : ℝ) :
    ((Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 =
      (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y := by
  by_cases hy : y ∈ Set.Iic t <;> simp [hy]

/-- The integral of $\mathbf{1}_{y \le t}$ under a probability measure `G` on `ℝ` equals
`cdf G t`. -/
private theorem integral_indicator_Iic_one_eq_cdf (t : ℝ) (G : Measure ℝ)
    [IsProbabilityMeasure G] :
    ∫ y, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y ∂G = cdf G t := by
  rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, cdf_eq_real]

/-- Pointwise expansion of `brierThresholdScore t F y` in powers of the indicator
$\mathbf{1}_{y \le t}$. -/
private theorem brierThresholdScore_eq_add_sub (t : ℝ) (F : Measure ℝ) (y : ℝ) :
    brierThresholdScore t F y =
      (cdf F t ^ 2 - 2 * cdf F t * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y) +
        (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y := by
  calc
    brierThresholdScore t F y =
        (cdf F t ^ 2 - 2 * cdf F t * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y) +
          ((Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 := by unfold brierThresholdScore; ring
    _ = (cdf F t ^ 2 - 2 * cdf F t * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y) +
          (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y := by rw [indicator_Iic_one_sq]

/-- The threshold Brier score `brierThresholdScore t F` is integrable under any finite measure `G`
on `ℝ`. -/
theorem integrable_brierThresholdScore (t : ℝ) (F G : Measure ℝ) [IsFiniteMeasure G] :
    Integrable (brierThresholdScore t F) G := by
  have hind : Integrable ((Set.Iic t).indicator (fun _ ↦ (1 : ℝ))) G :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have h1 : Integrable (fun _ : ℝ ↦ cdf F t ^ 2) G := integrable_const _
  have h2 : Integrable (fun y : ℝ ↦ 2 * cdf F t * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y) G :=
    hind.const_mul _
  have h12 : Integrable (fun y : ℝ ↦
      cdf F t ^ 2 - 2 * cdf F t * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y) G := h1.sub h2
  rw [funext (brierThresholdScore_eq_add_sub t F)]
  exact h12.add hind

/-- Closed-form expected threshold Brier score:
$\mathbb{E}_G[\mathrm{BS}_t(F, Y)] = (F(t) - G(t))^2 + G(t)(1 - G(t))$ for any forecast `F` and
any probability measure `G` on `ℝ`. -/
theorem expectedScore_brierThresholdScore (t : ℝ) (F G : Measure ℝ) [IsProbabilityMeasure G] :
    expectedScore (brierThresholdScore t) F G =
      (cdf F t - cdf G t) ^ 2 + cdf G t * (1 - cdf G t) := by
  have hind : Integrable ((Set.Iic t).indicator (fun _ ↦ (1 : ℝ))) G :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have h1 : Integrable (fun _ : ℝ ↦ cdf F t ^ 2) G := integrable_const _
  have h2 : Integrable (fun y : ℝ ↦ 2 * cdf F t * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y) G :=
    hind.const_mul _
  have h12 : Integrable (fun y : ℝ ↦
      cdf F t ^ 2 - 2 * cdf F t * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) y) G := h1.sub h2
  unfold expectedScore
  simp_rw [brierThresholdScore_eq_add_sub]
  rw [integral_add h12 hind, integral_sub h1 h2,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    integral_const_mul, integral_indicator_Iic_one_eq_cdf]
  ring

/-- The entropy of the threshold Brier score under a probability measure `G` is the Bernoulli
variance $e_{\mathrm{BS}_t}(G) = G(t)(1 - G(t))$. -/
@[simp, grind =]
theorem scoreEntropy_brierThresholdScore (t : ℝ) (G : Measure ℝ) [IsProbabilityMeasure G] :
    scoreEntropy (brierThresholdScore t) G = cdf G t * (1 - cdf G t) := by
  rw [scoreEntropy, expectedScore_brierThresholdScore]; ring

/-- The score divergence of the threshold Brier score under a probability measure `G` is
$d_{\mathrm{BS}_t}(F, G) = (F(t) - G(t))^2$. -/
theorem scoreDivergence_brierThresholdScore (t : ℝ) (F G : Measure ℝ) [IsProbabilityMeasure G] :
    scoreDivergence (brierThresholdScore t) F G = (cdf F t - cdf G t) ^ 2 := by
  rw [scoreDivergence, expectedScore_brierThresholdScore, scoreEntropy_brierThresholdScore,
    add_sub_cancel_right]

/-- The threshold Brier score `brierThresholdScore t` is a proper scoring rule relative to the class
$\mathcal{P}(\mathbb{R})$ of all Borel probability measures on `ℝ`. -/
theorem isProperScoringRule_brierThresholdScore (t : ℝ) :
    IsProperScoringRule (brierThresholdScore t) (probClass ℝ) := by
  refine ⟨fun F _ G hG ↦ ?_, fun F _ G hG ↦ ?_⟩
  · have : IsProbabilityMeasure G := hG
    exact integrable_brierThresholdScore t F G
  · have : IsProbabilityMeasure G := hG
    rw [expectedScore_brierThresholdScore, expectedScore_brierThresholdScore]
    linarith [sq_nonneg (cdf F t - cdf G t)]

/-- Under a probability measure `G`, the expected Brier score at threshold `t` equals the entropy of
`G` if and only if `cdf F t = cdf G t`. -/
theorem expectedScore_brierThresholdScore_eq_self_iff (t : ℝ) (F G : Measure ℝ)
    [IsProbabilityMeasure G] :
    expectedScore (brierThresholdScore t) G G =
      expectedScore (brierThresholdScore t) F G ↔ cdf F t = cdf G t := by
  rw [expectedScore_brierThresholdScore, expectedScore_brierThresholdScore]
  constructor
  · intro h
    have hsq : (cdf F t - cdf G t) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro h
    rw [h]

/-- The threshold Brier score at a single threshold `t` is not strictly proper on
$\mathcal{P}(\mathbb{R})$, because distinct probability measures can share the same cumulative
probability at `t` (for example, $\delta_{t+1}$ and $\delta_{t+2}$ both have $\mathrm{cdf}$ equal
to `0` at `t`). -/
theorem not_isStrictlyProperScoringRule_brierThresholdScore (t : ℝ) :
    ¬ IsStrictlyProperScoringRule (brierThresholdScore t) (probClass ℝ) := by
  intro hstrict
  let F : Measure ℝ := Measure.dirac (t + 1)
  let G : Measure ℝ := Measure.dirac (t + 2)
  have hF : F ∈ probClass ℝ := dirac_mem_probClass (t + 1)
  have hG : G ∈ probClass ℝ := dirac_mem_probClass (t + 2)
  have hcdfF : cdf F t = 0 := by
    have : IsProbabilityMeasure F := hF
    have hnot : t + 1 ∉ Set.Iic t := Set.notMem_Iic.mpr (by linarith)
    rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
  have hcdfG : cdf G t = 0 := by
    have : IsProbabilityMeasure G := hG
    have hnot : t + 2 ∉ Set.Iic t := Set.notMem_Iic.mpr (by linarith)
    rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
  have heq : expectedScore (brierThresholdScore t) G G =
      expectedScore (brierThresholdScore t) F G := by
    have : IsProbabilityMeasure G := hG
    exact (expectedScore_brierThresholdScore_eq_self_iff t F G).mpr (hcdfF.trans hcdfG.symm)
  have hFG : F = G := (hstrict.expectedScore_eq_iff hF hG).mp heq
  have hmean := congr_arg mean1D hFG
  simp [F, G] at hmean

/-- Bridge expressing `Statistics.crps` as the integral of `brierThresholdScore`:
$\mathrm{CRPS}(F, y) = \int_{\mathbb{R}} \mathrm{BS}_z(F, y)\,\mathrm{d}z$. -/
theorem crps_eq_integral_brierThresholdScore (F : Measure ℝ) (y : ℝ) :
    Statistics.crps F y = ∫ z, brierThresholdScore z F y := by
  rw [Statistics.crps_def]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [brierThresholdScore_def]
  by_cases hy : y ≤ z
  · rw [ite_eq_left hy, Set.indicator_of_mem (Set.mem_Iic.mpr hy)]
  · rw [ite_eq_right hy, Set.indicator_of_notMem (Set.notMem_Iic.mpr (not_le.mp hy))]

/-- Exceedance-probability integral representation of `Statistics.crps`:
$\mathrm{CRPS}(F, y) = \int_{\mathbb{R}} ((1 - F(z)) - \mathbf{1}_{y > z})^2\,\mathrm{d}z$. -/
theorem crps_eq_integral_exceedance_sq (F : Measure ℝ) (y : ℝ) :
    Statistics.crps F y =
      ∫ z, ((1 - cdf F z) - (Set.Ioi z).indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 := by
  rw [crps_eq_integral_brierThresholdScore]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  exact brierThresholdScore_eq_exceedance_sq z F y

end BrierAndCRPS

end Papers.arxiv_2407_00650
