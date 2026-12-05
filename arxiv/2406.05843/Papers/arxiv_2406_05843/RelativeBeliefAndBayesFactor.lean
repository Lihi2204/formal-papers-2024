module

/- Source paper attribution (adapted work):
Authors: Michael Evans.
Title: The Concept of Statistical Evidence: Historical Roots and Current Developments.
Source: https://arxiv.org/abs/2406.05843v1 (arXiv:2406.05843v1, source dated 2024-06-09).
Copyright © 2024 Michael Evans.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer: provided as-is without warranties (CC BY 4.0 Section 5).
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the original author or arXiv is implied. -/

public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import TauCeti.Probability.Distributions.FoldedNormal.Basic

import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Bayes Factors, Relative Belief, and Bayesian Measures of Statistical Evidence

Lean 4 formalization of Section 3.4 (*Bayes Factors and Bayesian Measures of Statistical
Evidence*) of Michael Evans, *The Concept of Statistical Evidence: Historical Roots and Current
Developments* (`arXiv:2406.05843`, 2024-06-09).

## Main declarations

- Event-level Principle of Evidence & Bayes factors: `EvidenceInFavor`, `EvidenceAgainst`,
  `NoEvidence`, `evidence_trichotomy`, `evidenceInFavor_symm`, `evidenceInFavor_compl_iff`,
  `relBeliefEventPair`, `bayesFactorEventPair`, `relBeliefEvent`, `bayesFactorEvent`,
  `bayesFactorEvent_gt_one_iff`, `bayesFactorEvent_eq_div_relBeliefEvent`,
  `relBeliefEvent_gt_one_iff_compl_lt_one`, `relBeliefEvent_lt_bayesFactorEvent`,
  `bayesFactorEvent_le_relBeliefEvent`, `bayesFactorEvent_lt_relBeliefEvent`.
- Example 7 (finite uniform counting): `uniformFin_relBeliefEvent`, `example7_uniformFin_concrete`.
- Bayesian inference base, marginalization (`post`), Savage–Dickey (`rb1`), credible regions,
  and strength: `priorPredictive`, `condPredictive`, `bayesPosterior`,
  `isProbabilityMeasure_bayesPosterior`, `relBeliefRatio`, `map_bayesPosterior`,
  `rnDeriv_map_bayesPosterior`, `savageDickey_density_ratio`, `plausibleRegion`,
  `implausibleRegion`, `credibleCutoff`, `credibleRegion`, `evidenceStrength`,
  `measureReal_credibleRegion_ge`, `credibleRegion_subset_plausibleRegion`,
  `measureReal_plausibleRegion_posterior_ge_prior`.
- Mixture priors and shrinking-neighborhood limits: `mixturePrior`,
  `isProbabilityMeasure_mixturePrior`, `bayesFactorEventPair_mixturePrior`,
  `tendsto_bayesFactorEventPair_withDensity`, `tendsto_bayesFactorEventPair_ball`.
- Pereira–Stern tail measure and counterexamples: `pereiraSternEv`, `pereiraSternEvSet`,
  `pereiraSternEv_not_principle_of_evidence`, `pereiraSternEv_no_cutoff`.
- Example 6 (conjugate location-normal model): `normalPostVar`, `normalPostMean`,
  `priorPredictive_gaussianReal_sampleMean`, `bayesPosterior_gaussianReal_sampleMean`,
  `posteriorDensity_gaussianReal_sampleMean`, `bayesPosterior_gaussianReal_sample`,
  `map_abs_bayesPosterior_gaussianReal`, `relBeliefRatio_foldedNormal_eq`.

## Source correspondence

Corresponds to `Evansarticle.tex`, Section 3.4 (lines 695–1000):

- Lines 705–732, 890–905: Principle of Evidence, `relBeliefEvent`, `bayesFactorEvent`, and
  ordering inequalities.
- Lines 917–931: Example 7 (`uniformFin_relBeliefEvent`, `example7_uniformFin_concrete`).
- Lines 697–807: Bayesian inference base, `bayesPosterior`, marginalization `\label{post}`,
  Savage–Dickey `\label{rb1}`, `plausibleRegion`, `credibleRegion`, and `evidenceStrength`.
- Lines 954–985: Mixture prior (`bayesFactorEventPair_mixturePrior`) and shrinking-neighborhood
  limit (`tendsto_bayesFactorEventPair_withDensity`, `tendsto_bayesFactorEventPair_ball`).
- Lines 987–999: Pereira–Stern `pereiraSternEv` and counterexample to the Principle of Evidence.
- Lines 818–868: Example 6 (conjugate location normal and `ψ = |μ|` folded-normal relative
  belief).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_05843

/-! ### 1. Principle of Evidence, Relative Belief, and Bayes Factors for Events -/

section PrincipleOfEvidence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Evidence in favor of event `A` given observed event `C`: `P(A | C) > P(A)`. -/
def EvidenceInFavor (P : Measure Ω) (A C : Set Ω) : Prop :=
  P.real A < (P[|C]).real A

/-- Evidence against event `A` given observed event `C`: `P(A | C) < P(A)`. -/
def EvidenceAgainst (P : Measure Ω) (A C : Set Ω) : Prop :=
  (P[|C]).real A < P.real A

/-- No evidence either way for event `A` given observed event `C`: `P(A | C) = P(A)`. -/
def NoEvidence (P : Measure Ω) (A C : Set Ω) : Prop :=
  (P[|C]).real A = P.real A

@[simp, grind =]
theorem evidenceInFavor_iff (P : Measure Ω) (A C : Set Ω) :
    EvidenceInFavor P A C ↔ P.real A < (P[|C]).real A := Iff.rfl

@[simp, grind =]
theorem evidenceAgainst_iff (P : Measure Ω) (A C : Set Ω) :
    EvidenceAgainst P A C ↔ (P[|C]).real A < P.real A := Iff.rfl

@[simp, grind =]
theorem noEvidence_iff (P : Measure Ω) (A C : Set Ω) :
    NoEvidence P A C ↔ (P[|C]).real A = P.real A := Iff.rfl

/-- Evidence classification trichotomy: either evidence in favor, against, or no evidence. -/
theorem evidence_trichotomy (P : Measure Ω) (A C : Set Ω) :
    EvidenceInFavor P A C ∨ EvidenceAgainst P A C ∨ NoEvidence P A C := by
  rcases lt_trichotomy (P.real A) ((P[|C]).real A) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)
  · exact Or.inr (Or.inl h)

/-- Evidence invariance under almost-everywhere equivalence of conditioning events. -/
theorem evidenceInFavor_congr_ae {P : Measure Ω} {A C₁ C₂ : Set Ω} (h : C₁ =ᵐ[P] C₂) :
    EvidenceInFavor P A C₁ ↔ EvidenceInFavor P A C₂ := by
  simp only [evidenceInFavor_iff, cond_congr_ae h]

private lemma cond_real_eq_div {P : Measure Ω} {X Y : Set Ω}
    (hY : MeasurableSet Y) : (P[|Y]).real X = P.real (Y ∩ X) / P.real Y := by
  simp only [measureReal_def, cond_apply hY, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]

/-- Symmetry of evidence in favor: `P(A | C) > P(A)` if and only if `P(C | A) > P(C)`. -/
theorem evidenceInFavor_symm {P : Measure Ω} [IsProbabilityMeasure P] {A C : Set Ω}
    (hA : MeasurableSet A) (hC : MeasurableSet C) :
    EvidenceInFavor P A C ↔ EvidenceInFavor P C A := by
  have key : ∀ {X Y : Set Ω}, MeasurableSet X → MeasurableSet Y →
      EvidenceInFavor P X Y → EvidenceInFavor P Y X := by
    intro X Y hX hY hXY
    rw [evidenceInFavor_iff, cond_real_eq_div hY] at hXY
    have hYpos : 0 < P.real Y := by
      by_contra h0
      have hY0 : P.real Y = 0 := le_antisymm (not_lt.mp h0) measureReal_nonneg
      rw [hY0, div_zero] at hXY
      exact hXY.not_ge measureReal_nonneg
    have hXpos : 0 < P.real X := by
      by_contra h0
      have hX0 : P.real X = 0 := le_antisymm (not_lt.mp h0) measureReal_nonneg
      have hsub : P.real (Y ∩ X) = 0 :=
        le_antisymm ((measureReal_mono inter_subset_right).trans_eq hX0) measureReal_nonneg
      rw [hsub, zero_div] at hXY
      linarith
    rw [evidenceInFavor_iff, cond_real_eq_div hX, lt_div_iff₀ hXpos, mul_comm, inter_comm]
    exact (lt_div_iff₀ hYpos).mp hXY
  exact ⟨key hA hC, key hC hA⟩

/-- Symmetry of evidence against when both events have positive probability. -/
theorem evidenceAgainst_symm {P : Measure Ω} [IsProbabilityMeasure P] {A C : Set Ω}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hA0 : P A ≠ 0) (hC0 : P C ≠ 0) :
    EvidenceAgainst P A C ↔ EvidenceAgainst P C A := by
  have hApos : 0 < P.real A := ENNReal.toReal_pos hA0 (measure_ne_top P A)
  have hCpos : 0 < P.real C := ENNReal.toReal_pos hC0 (measure_ne_top P C)
  simp only [evidenceAgainst_iff, cond_real_eq_div hC, cond_real_eq_div hA,
    div_lt_iff₀ hCpos, div_lt_iff₀ hApos, inter_comm A C, mul_comm (P.real A) (P.real C)]

/-- Symmetry of no evidence when both events have positive probability. -/
theorem noEvidence_symm {P : Measure Ω} [IsProbabilityMeasure P] {A C : Set Ω}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hA0 : P A ≠ 0) (hC0 : P C ≠ 0) :
    NoEvidence P A C ↔ NoEvidence P C A := by
  have hApos : 0 < P.real A := ENNReal.toReal_pos hA0 (measure_ne_top P A)
  have hCpos : 0 < P.real C := ENNReal.toReal_pos hC0 (measure_ne_top P C)
  simp only [noEvidence_iff, cond_real_eq_div hC, cond_real_eq_div hA,
    div_eq_iff hCpos.ne', div_eq_iff hApos.ne', inter_comm A C, mul_comm (P.real A) (P.real C)]

/-- Complementation: when `P C ≠ 0`, evidence in favor of `A` given `C` is equivalent to
evidence against `Aᶜ` given `C`. -/
theorem evidenceInFavor_compl_iff {P : Measure Ω} [IsProbabilityMeasure P] {A C : Set Ω}
    (hA : MeasurableSet A) (hC0 : P C ≠ 0) :
    EvidenceInFavor P A C ↔ EvidenceAgainst P Aᶜ C := by
  let _ : IsProbabilityMeasure P[|C] := cond_isProbabilityMeasure hC0
  simp only [evidenceInFavor_iff, evidenceAgainst_iff,
    probReal_compl_eq_one_sub (μ := P) hA, probReal_compl_eq_one_sub (μ := P[|C]) hA]
  constructor <;> intro h <;> linarith

/-- Event-level relative belief ratio between `(μ₀, μ₁)`: `μ₁.real A / μ₀.real A`. -/
def relBeliefEventPair (μ₀ μ₁ : Measure Ω) (A : Set Ω) : ℝ := μ₁.real A / μ₀.real A

/-- Unfolding formula for `Papers.arxiv_2406_05843.relBeliefEventPair`. -/
lemma relBeliefEventPair_def (μ₀ μ₁ : Measure Ω) (A : Set Ω) :
    relBeliefEventPair μ₀ μ₁ A = μ₁.real A / μ₀.real A := rfl

@[simp, grind =]
lemma relBeliefEventPair_apply (μ₀ μ₁ : Measure Ω) (A : Set Ω) :
    relBeliefEventPair μ₀ μ₁ A = μ₁.real A / μ₀.real A := rfl

/-- Event-level Bayes factor between `(μ₀, μ₁)`:
`(μ₁.real A / μ₁.real Aᶜ) / (μ₀.real A / μ₀.real Aᶜ)`. -/
def bayesFactorEventPair (μ₀ μ₁ : Measure Ω) (A : Set Ω) : ℝ :=
  (μ₁.real A / μ₁.real Aᶜ) / (μ₀.real A / μ₀.real Aᶜ)

/-- Unfolding formula for `Papers.arxiv_2406_05843.bayesFactorEventPair`. -/
lemma bayesFactorEventPair_def (μ₀ μ₁ : Measure Ω) (A : Set Ω) :
    bayesFactorEventPair μ₀ μ₁ A = (μ₁.real A / μ₁.real Aᶜ) / (μ₀.real A / μ₀.real Aᶜ) := rfl

@[simp, grind =]
lemma bayesFactorEventPair_apply (μ₀ μ₁ : Measure Ω) (A : Set Ω) :
    bayesFactorEventPair μ₀ μ₁ A = (μ₁.real A / μ₁.real Aᶜ) / (μ₀.real A / μ₀.real Aᶜ) := rfl

/-- Event-level relative belief ratio of `A` given `C`: `P(A | C) / P(A)`. -/
def relBeliefEvent (P : Measure Ω) (A C : Set Ω) : ℝ := (P[|C]).real A / P.real A

/-- Unfolding formula for `Papers.arxiv_2406_05843.relBeliefEvent`. -/
lemma relBeliefEvent_def (P : Measure Ω) (A C : Set Ω) :
    relBeliefEvent P A C = (P[|C]).real A / P.real A := rfl

@[simp, grind =]
lemma relBeliefEvent_apply (P : Measure Ω) (A C : Set Ω) :
    relBeliefEvent P A C = (P[|C]).real A / P.real A := rfl

/-- Express `relBeliefEvent P A C` as `relBeliefEventPair P P[|C] A`. -/
lemma relBeliefEvent_eq_pair (P : Measure Ω) (A C : Set Ω) :
    relBeliefEvent P A C = relBeliefEventPair P P[|C] A := rfl

/-- Event-level Bayes factor in favor of `A` given `C`:
`(P(A | C) / P(Aᶜ | C)) / (P(A) / P(Aᶜ))`. -/
def bayesFactorEvent (P : Measure Ω) (A C : Set Ω) : ℝ :=
  ((P[|C]).real A / (P[|C]).real Aᶜ) / (P.real A / P.real Aᶜ)

/-- Unfolding formula for `Papers.arxiv_2406_05843.bayesFactorEvent`. -/
lemma bayesFactorEvent_def (P : Measure Ω) (A C : Set Ω) :
    bayesFactorEvent P A C = ((P[|C]).real A / (P[|C]).real Aᶜ) / (P.real A / P.real Aᶜ) := rfl

@[simp, grind =]
lemma bayesFactorEvent_apply (P : Measure Ω) (A C : Set Ω) :
    bayesFactorEvent P A C = ((P[|C]).real A / (P[|C]).real Aᶜ) / (P.real A / P.real Aᶜ) := rfl

/-- Express `bayesFactorEvent P A C` as `bayesFactorEventPair P P[|C] A`. -/
lemma bayesFactorEvent_eq_pair (P : Measure Ω) (A C : Set Ω) :
    bayesFactorEvent P A C = bayesFactorEventPair P P[|C] A := rfl

/-- `BF(A | C) = RB(A | C) / RB(Aᶜ | C)`. -/
theorem bayesFactorEventPair_eq_div_relBeliefEventPair (μ₀ μ₁ : Measure Ω) (A : Set Ω) :
    bayesFactorEventPair μ₀ μ₁ A =
      relBeliefEventPair μ₀ μ₁ A / relBeliefEventPair μ₀ μ₁ Aᶜ :=
  div_div_div_comm (μ₁.real A) (μ₁.real Aᶜ) (μ₀.real A) (μ₀.real Aᶜ)

/-- `BF(A | C) = RB(A | C) / RB(Aᶜ | C)`. -/
theorem bayesFactorEvent_eq_div_relBeliefEvent (P : Measure Ω) (A C : Set Ω) :
    bayesFactorEvent P A C = relBeliefEvent P A C / relBeliefEvent P Aᶜ C :=
  bayesFactorEventPair_eq_div_relBeliefEventPair P P[|C] A

/-- `BF(A | C) > 1` if and only if `P(A | C) > P(A)`, when all odds denominators are positive. -/
theorem bayesFactorEventPair_gt_one_iff {μ₀ μ₁ : Measure Ω}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {A : Set Ω} (hA : MeasurableSet A)
    (hA0 : 0 < μ₀.real A) (hA1 : μ₀.real A < 1) (hA1' : 0 < μ₁.real Aᶜ) :
    1 < bayesFactorEventPair μ₀ μ₁ A ↔ μ₀.real A < μ₁.real A := by
  have hAc0 : 0 < μ₀.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
  have hodds0 : 0 < μ₀.real A / μ₀.real Aᶜ := div_pos hA0 hAc0
  rw [bayesFactorEventPair_apply, one_lt_div hodds0, lt_div_iff₀ hA1', div_mul_eq_mul_div,
    div_lt_iff₀ hAc0, probReal_compl_eq_one_sub (μ := μ₀) hA,
    probReal_compl_eq_one_sub (μ := μ₁) hA]
  constructor <;> intro h <;> nlinarith

/-- `BF(A | C) > 1` if and only if `P(A | C) > P(A)` (evidence in favor). -/
theorem bayesFactorEvent_gt_one_iff {P : Measure Ω} [IsProbabilityMeasure P] {A C : Set Ω}
    (hA : MeasurableSet A) (hC0 : P C ≠ 0)
    (hA0 : 0 < P.real A) (hA1 : P.real A < 1) (hAc : 0 < (P[|C]).real Aᶜ) :
    1 < bayesFactorEvent P A C ↔ (P[|C]).real A > P.real A := by
  let _ : IsProbabilityMeasure P[|C] := cond_isProbabilityMeasure hC0
  exact bayesFactorEventPair_gt_one_iff hA hA0 hA1 hAc

/-- `RB(A | C) > 1` if and only if `RB(Aᶜ | C) < 1`. -/
theorem relBeliefEventPair_gt_one_iff_compl_lt_one {μ₀ μ₁ : Measure Ω}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {A : Set Ω} (hA : MeasurableSet A)
    (hA0 : 0 < μ₀.real A) (hA1 : μ₀.real A < 1) :
    1 < relBeliefEventPair μ₀ μ₁ A ↔ relBeliefEventPair μ₀ μ₁ Aᶜ < 1 := by
  have hAc0 : 0 < μ₀.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
  rw [relBeliefEventPair_apply, relBeliefEventPair_apply, one_lt_div hA0, div_lt_one hAc0,
    probReal_compl_eq_one_sub (μ := μ₀) hA, probReal_compl_eq_one_sub (μ := μ₁) hA]
  constructor <;> intro h <;> linarith

/-- `RB(A | C) > 1` if and only if `RB(Aᶜ | C) < 1`. -/
theorem relBeliefEvent_gt_one_iff_compl_lt_one {P : Measure Ω} [IsProbabilityMeasure P]
    {A C : Set Ω} (hA : MeasurableSet A) (hC0 : P C ≠ 0)
    (hA0 : 0 < P.real A) (hA1 : P.real A < 1) :
    1 < relBeliefEvent P A C ↔ relBeliefEvent P Aᶜ C < 1 := by
  let _ : IsProbabilityMeasure P[|C] := cond_isProbabilityMeasure hC0
  exact relBeliefEventPair_gt_one_iff_compl_lt_one hA hA0 hA1

/-- When there is evidence in favor (`RB(A | C) > 1`) and `P(Aᶜ | C) > 0`, the Bayes factor
strictly exceeds the relative belief ratio: `RB(A | C) < BF(A | C)`. -/
theorem relBeliefEvent_lt_bayesFactorEvent {P : Measure Ω} [IsProbabilityMeasure P]
    {A C : Set Ω} (hA : MeasurableSet A) (hC0 : P C ≠ 0)
    (hA0 : 0 < P.real A) (hA1 : P.real A < 1) (hAc : 0 < (P[|C]).real Aᶜ)
    (hrb : 1 < relBeliefEvent P A C) :
    relBeliefEvent P A C < bayesFactorEvent P A C := by
  let _ : IsProbabilityMeasure P[|C] := cond_isProbabilityMeasure hC0
  have hAc0 : 0 < P.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
  have hcomp_pos : 0 < relBeliefEvent P Aᶜ C := div_pos hAc hAc0
  have hcomp_lt : relBeliefEvent P Aᶜ C < 1 :=
    (relBeliefEvent_gt_one_iff_compl_lt_one hA hC0 hA0 hA1).mp hrb
  rw [bayesFactorEvent_eq_div_relBeliefEvent, lt_div_iff₀ hcomp_pos]
  exact mul_lt_of_lt_one_right (zero_lt_one.trans hrb) hcomp_lt

/-- When `RB(A | C) ≤ 1`, the Bayes factor is at most the relative belief ratio:
`BF(A | C) ≤ RB(A | C)`. -/
theorem bayesFactorEvent_le_relBeliefEvent {P : Measure Ω} [IsProbabilityMeasure P]
    {A C : Set Ω} (hA : MeasurableSet A) (hC0 : P C ≠ 0)
    (hA0 : 0 < P.real A) (hA1 : P.real A < 1)
    (hrb : relBeliefEvent P A C ≤ 1) :
    bayesFactorEvent P A C ≤ relBeliefEvent P A C := by
  let _ : IsProbabilityMeasure P[|C] := cond_isProbabilityMeasure hC0
  have hAc0 : 0 < P.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
  have h1 : (P[|C]).real A ≤ P.real A := by rwa [relBeliefEvent_apply, div_le_one hA0] at hrb
  have hcomp_ge : 1 ≤ relBeliefEvent P Aᶜ C := by
    rw [relBeliefEvent_apply, one_le_div hAc0, probReal_compl_eq_one_sub (μ := P) hA,
      probReal_compl_eq_one_sub (μ := P[|C]) hA]
    linarith
  rw [bayesFactorEvent_eq_div_relBeliefEvent]
  exact div_le_self (div_nonneg measureReal_nonneg hA0.le) hcomp_ge

/-- When there is evidence against (`RB(A | C) < 1`) and `P(A | C) > 0`, the Bayes factor is
strictly smaller than the relative belief ratio: `BF(A | C) < RB(A | C)`. -/
theorem bayesFactorEvent_lt_relBeliefEvent {P : Measure Ω} [IsProbabilityMeasure P]
    {A C : Set Ω} (hA : MeasurableSet A) (hC0 : P C ≠ 0)
    (hA0 : 0 < P.real A) (hA1 : P.real A < 1) (hA_post : 0 < (P[|C]).real A)
    (hrb : relBeliefEvent P A C < 1) :
    bayesFactorEvent P A C < relBeliefEvent P A C := by
  let _ : IsProbabilityMeasure P[|C] := cond_isProbabilityMeasure hC0
  have hAc0 : 0 < P.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
  have h1 : (P[|C]).real A < P.real A := by rwa [relBeliefEvent_apply, div_lt_one hA0] at hrb
  have hcomp_gt : 1 < relBeliefEvent P Aᶜ C := by
    rw [relBeliefEvent_apply, one_lt_div hAc0, probReal_compl_eq_one_sub (μ := P) hA,
      probReal_compl_eq_one_sub (μ := P[|C]) hA]
    linarith
  rw [bayesFactorEvent_eq_div_relBeliefEvent]
  exact div_lt_self (div_pos hA_post hA0) hcomp_gt

end PrincipleOfEvidence

/-! ### 2. Example 7: Finite Uniform Counting Example -/

section Example7UniformCounting

private lemma uniformOn_fin_real {N : ℕ} [MeasurableSpace (Fin N)]
    [MeasurableSingletonClass (Fin N)] (hN : 0 < N) (S : Finset (Fin N)) :
    (uniformOn (Set.univ : Set (Fin N))).real (S : Set (Fin N)) = (S.card : ℝ) / (N : ℝ) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [measureReal_def, uniformOn_univ, Measure.count_apply_finset' S.measurableSet,
    Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- **Example 7 (general finite uniform model)**: on `Fin N` with the uniform probability measure
(`0 < N`), if `A ⊆ C`, `C.card = n`, `A.card = 1`, and `0 < n < N`, then `P(A) = 1 / N`,
`P(A | C) = 1 / n`, and `RB(A | C) = N / n > 1`. -/
theorem uniformFin_relBeliefEvent {N n : ℕ} [MeasurableSpace (Fin N)]
    [MeasurableSingletonClass (Fin N)] (hn : 0 < n) (hnN : n < N) {A C : Finset (Fin N)}
    (hAC : A ⊆ C) (hAcard : A.card = 1) (hCcard : C.card = n) :
    let P : Measure (Fin N) := uniformOn Set.univ
    P.real (A : Set (Fin N)) = 1 / (N : ℝ) ∧
      (P[|(C : Set (Fin N))]).real (A : Set (Fin N)) = 1 / (n : ℝ) ∧
      relBeliefEvent P (A : Set (Fin N)) (C : Set (Fin N)) = (N : ℝ) / (n : ℝ) ∧
      1 < relBeliefEvent P (A : Set (Fin N)) (C : Set (Fin N)) := by
  intro P
  have hN : 0 < N := hn.trans hnN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hPA : P.real (A : Set (Fin N)) = 1 / (N : ℝ) := by
    rw [uniformOn_fin_real hN A, hAcard, Nat.cast_one]
  have hPC : P.real (C : Set (Fin N)) = (n : ℝ) / (N : ℝ) := by
    rw [uniformOn_fin_real hN C, hCcard]
  have hPAC : (P[|(C : Set (Fin N))]).real (A : Set (Fin N)) = 1 / (n : ℝ) := by
    rw [cond_real_of_subset A.measurableSet (Finset.coe_subset.mpr hAC), hPA, hPC]
    field_simp [hNpos.ne', hnpos.ne']
  have hRB : relBeliefEvent P (A : Set (Fin N)) (C : Set (Fin N)) = (N : ℝ) / (n : ℝ) := by
    rw [relBeliefEvent_apply, hPAC, hPA]; field_simp [hNpos.ne', hnpos.ne']
  have hRB_gt : 1 < relBeliefEvent P (A : Set (Fin N)) (C : Set (Fin N)) := by
    rw [hRB, one_lt_div hnpos]; exact Nat.cast_lt.mpr hnN
  exact ⟨hPA, hPAC, hRB, hRB_gt⟩

/-- **Example 7 concrete instantiation (`N = 10 ^ 6`, `n = 10 ^ 3`)**. -/
theorem example7_uniformFin_concrete :
    ∃ A C : Finset (Fin (10 ^ 6)),
      A ⊆ C ∧ A.card = 1 ∧ C.card = 10 ^ 3 ∧
        let P : Measure (Fin (10 ^ 6)) := uniformOn Set.univ
        P.real (A : Set (Fin (10 ^ 6))) = 1 / (10 : ℝ) ^ 6 ∧
          (P[|(C : Set (Fin (10 ^ 6)))]).real (A : Set (Fin (10 ^ 6))) = 1 / (10 : ℝ) ^ 3 ∧
          relBeliefEvent P (A : Set (Fin (10 ^ 6))) (C : Set (Fin (10 ^ 6))) = (10 : ℝ) ^ 3 ∧
          1 < relBeliefEvent P (A : Set (Fin (10 ^ 6))) (C : Set (Fin (10 ^ 6))) := by
  let emb : Fin (10 ^ 3) ↪ Fin (10 ^ 6) := Fin.castLEEmb (by norm_num : 10 ^ 3 ≤ 10 ^ 6)
  let C : Finset (Fin (10 ^ 6)) := Finset.univ.map emb
  let z : Fin (10 ^ 6) := ⟨0, by positivity⟩
  let A : Finset (Fin (10 ^ 6)) := {z}
  have hzC : z ∈ C := Finset.mem_map.mpr ⟨⟨0, by positivity⟩, Finset.mem_univ _, by ext; rfl⟩
  have hAC : A ⊆ C := Finset.singleton_subset_iff.mpr hzC
  have hAcard : A.card = 1 := Finset.card_singleton z
  have hCcard : C.card = 10 ^ 3 := by simp [C]
  obtain ⟨hPA, hPAC, hRB, hRB_gt⟩ :=
    uniformFin_relBeliefEvent (N := 10 ^ 6) (n := 10 ^ 3) (by positivity) (by norm_num)
      hAC hAcard hCcard
  refine ⟨A, C, hAC, hAcard, hCcard, ?_, ?_, ?_, hRB_gt⟩
  · rw [hPA]; norm_num
  · rw [hPAC]; norm_num
  · rw [hRB]; norm_num

end Example7UniformCounting

/-! ### 3. Bayesian Inference Base, Marginalization (`post`), Savage–Dickey (`rb1`),
    Plausible/Credible Regions, and Strength of Evidence -/

section BayesianInference

variable {Θ 𝒳 ΨSpace : Type*}

/-- Prior predictive density `m(x) = ∫ θ, f θ x ∂prior`. -/
def priorPredictive [MeasurableSpace Θ] (prior : Measure Θ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  ∫ θ, f θ x ∂prior

/-- Unfolding formula for `Papers.arxiv_2406_05843.priorPredictive`. -/
lemma priorPredictive_def [MeasurableSpace Θ] (prior : Measure Θ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    priorPredictive prior f x = ∫ θ, f θ x ∂prior := rfl

@[simp, grind =]
lemma priorPredictive_apply [MeasurableSpace Θ] (prior : Measure Θ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    priorPredictive prior f x = ∫ θ, f θ x ∂prior := rfl

/-- Conditional predictive (integrated likelihood) `m(x | ψ) = ∫ θ, f θ x ∂(condPrior ψ)`. -/
def condPredictive [MeasurableSpace Θ] (condPrior : ΨSpace → Measure Θ) (f : Θ → 𝒳 → ℝ)
    (x : 𝒳) (ψ : ΨSpace) : ℝ :=
  ∫ θ, f θ x ∂(condPrior ψ)

/-- Unfolding formula for `Papers.arxiv_2406_05843.condPredictive`. -/
lemma condPredictive_def [MeasurableSpace Θ] (condPrior : ΨSpace → Measure Θ)
    (f : Θ → 𝒳 → ℝ) (x : 𝒳) (ψ : ΨSpace) :
    condPredictive condPrior f x ψ = ∫ θ, f θ x ∂(condPrior ψ) := rfl

@[simp, grind =]
lemma condPredictive_apply [MeasurableSpace Θ] (condPrior : ΨSpace → Measure Θ)
    (f : Θ → 𝒳 → ℝ) (x : 𝒳) (ψ : ΨSpace) :
    condPredictive condPrior f x ψ = ∫ θ, f θ x ∂(condPrior ψ) := rfl

/-- Bayesian posterior measure `prior.withDensity (fun θ ↦ ENNReal.ofReal (f θ x / m(x)))`. -/
def bayesPosterior [MeasurableSpace Θ] (prior : Measure Θ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    Measure Θ :=
  prior.withDensity (fun θ ↦ ENNReal.ofReal (f θ x / priorPredictive prior f x))

/-- Unfolding formula for `Papers.arxiv_2406_05843.bayesPosterior`. -/
lemma bayesPosterior_def [MeasurableSpace Θ] (prior : Measure Θ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    bayesPosterior prior f x =
      prior.withDensity (fun θ ↦ ENNReal.ofReal (f θ x / priorPredictive prior f x)) := rfl

/-- When the likelihood is `prior`-a.e. nonnegative and `0 < priorPredictive prior f x`,
`bayesPosterior prior f x` is a probability measure. -/
theorem isProbabilityMeasure_bayesPosterior [MeasurableSpace Θ] {prior : Measure Θ}
    {f : Θ → 𝒳 → ℝ} {x : 𝒳} (hf_nn : 0 ≤ᵐ[prior] fun θ ↦ f θ x)
    (hm_pos : 0 < priorPredictive prior f x) :
    IsProbabilityMeasure (bayesPosterior prior f x) := by
  have hf_int : Integrable (fun θ ↦ f θ x) prior :=
    Integrable.of_integral_ne_zero (by simpa [priorPredictive_apply] using hm_pos.ne')
  have hw_int : Integrable (fun θ ↦ f θ x / priorPredictive prior f x) prior :=
    hf_int.div_const (priorPredictive prior f x)
  have hw_nn : 0 ≤ᵐ[prior] fun θ ↦ f θ x / priorPredictive prior f x :=
    hf_nn.mono fun θ hθ ↦ div_nonneg hθ hm_pos.le
  refine ⟨?_⟩
  rw [bayesPosterior_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw_int hw_nn, integral_div, ← priorPredictive_def,
    div_self hm_pos.ne', ENNReal.ofReal_one]

/-- Relative belief ratio `RB_Ψ(ψ | x) = m(x | ψ) / m(x)` via integrated likelihood. -/
def relBeliefRatio [MeasurableSpace Θ] (condPrior : ΨSpace → Measure Θ) (prior : Measure Θ)
    (f : Θ → 𝒳 → ℝ) (x : 𝒳) (ψ : ΨSpace) : ℝ :=
  condPredictive condPrior f x ψ / priorPredictive prior f x

/-- Unfolding formula for `Papers.arxiv_2406_05843.relBeliefRatio`. -/
lemma relBeliefRatio_def [MeasurableSpace Θ] (condPrior : ΨSpace → Measure Θ) (prior : Measure Θ)
    (f : Θ → 𝒳 → ℝ) (x : 𝒳) (ψ : ΨSpace) :
    relBeliefRatio condPrior prior f x ψ =
      condPredictive condPrior f x ψ / priorPredictive prior f x := rfl

@[simp, grind =]
lemma relBeliefRatio_apply [MeasurableSpace Θ] (condPrior : ΨSpace → Measure Θ)
    (prior : Measure Θ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) (ψ : ΨSpace) :
    relBeliefRatio condPrior prior f x ψ =
      condPredictive condPrior f x ψ / priorPredictive prior f x := rfl

/-- **Marginalization and Savage–Dickey identity**: if `prior` disintegrates along
`Ψ : Θ → ΨSpace` via conditional priors `condPrior : ΨSpace → Measure Θ` concentrated on the
fibers `Ψ ⁻¹' {ψ}`, then `(bayesPosterior prior f x).map Ψ` equals
`(prior.map Ψ).withDensity (fun ψ ↦ ENNReal.ofReal (relBeliefRatio condPrior prior f x ψ))`. -/
theorem map_bayesPosterior [MeasurableSpace Θ] [MeasurableSpace ΨSpace]
    {prior : Measure Θ} {condPrior : ΨSpace → Measure Θ} {Ψ : Θ → ΨSpace}
    {f : Θ → 𝒳 → ℝ} {x : 𝒳} (hΨ : Measurable Ψ) (hcond_meas : Measurable condPrior)
    (hcond_prob : ∀ ψ, IsProbabilityMeasure (condPrior ψ))
    (hf_meas : Measurable (fun θ ↦ f θ x)) (hf_nn : ∀ θ, 0 ≤ f θ x)
    (hm_pos : 0 < priorPredictive prior f x)
    (hfiber : ∀ᵐ ψ ∂(prior.map Ψ), ∀ᵐ θ ∂(condPrior ψ), Ψ θ = ψ)
    (hdisint : ∀ {g : Θ → ℝ≥0∞}, Measurable g →
      ∫⁻ θ, g θ ∂prior = ∫⁻ ψ, (∫⁻ θ, g θ ∂(condPrior ψ)) ∂(prior.map Ψ)) :
    (bayesPosterior prior f x).map Ψ =
      (prior.map Ψ).withDensity
        (fun ψ ↦ ENNReal.ofReal (relBeliefRatio condPrior prior f x ψ)) := by
  let κ : Kernel ΨSpace Θ := ⟨condPrior, hcond_meas⟩
  have hκ : IsMarkovKernel κ := ⟨hcond_prob⟩
  have hf_int_prior : Integrable (fun θ ↦ f θ x) prior :=
    Integrable.of_integral_ne_zero (by simpa [priorPredictive_apply] using hm_pos.ne')
  have hlint_lt_top : ∫⁻ θ, ENNReal.ofReal (f θ x) ∂prior < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int_prior (ae_of_all _ hf_nn)]
    exact ENNReal.ofReal_lt_top
  have hmeas_lint : Measurable fun ψ ↦ ∫⁻ θ, ENNReal.ofReal (f θ x) ∂(condPrior ψ) :=
    Measurable.lintegral_kernel_prod_right (κ := κ)
      (f := fun _ θ ↦ ENNReal.ofReal (f θ x)) (hf_meas.ennreal_ofReal.comp measurable_snd)
  have hdis_f : ∫⁻ ψ, (∫⁻ θ, ENNReal.ofReal (f θ x) ∂(condPrior ψ)) ∂(prior.map Ψ) =
      ∫⁻ θ, ENNReal.ofReal (f θ x) ∂prior := (hdisint hf_meas.ennreal_ofReal).symm
  have hcond_lt_top : ∀ᵐ ψ ∂(prior.map Ψ),
      ∫⁻ θ, ENNReal.ofReal (f θ x) ∂(condPrior ψ) < ⊤ :=
    ae_lt_top hmeas_lint (hdis_f.trans_lt hlint_lt_top).ne
  have hcond_int_eq : ∀ᵐ ψ ∂(prior.map Ψ),
      ENNReal.ofReal (condPredictive condPrior f x ψ) =
        ∫⁻ θ, ENNReal.ofReal (f θ x) ∂(condPrior ψ) := by
    filter_upwards [hcond_lt_top] with ψ hlt
    have hint : Integrable (fun θ ↦ f θ x) (condPrior ψ) :=
      ⟨hf_meas.aestronglyMeasurable, by
        simpa [HasFiniteIntegral, lintegral_eNorm_of_nonneg hf_nn] using hlt⟩
    rw [condPredictive_apply, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn)]
  ext B hB
  rw [Measure.map_apply hΨ hB, bayesPosterior_def, withDensity_apply _ (hΨ hB),
    withDensity_apply _ hB, ← lintegral_indicator (hΨ hB), ← lintegral_indicator hB]
  let g : Θ → ℝ≥0∞ :=
    (Ψ ⁻¹' B).indicator fun θ ↦ ENNReal.ofReal (f θ x / priorPredictive prior f x)
  have hg_meas : Measurable g :=
    (hf_meas.div_const (priorPredictive prior f x)).ennreal_ofReal.indicator (hΨ hB)
  rw [hdisint hg_meas]
  refine lintegral_congr_ae ?_
  filter_upwards [hfiber, hcond_int_eq] with ψ hψ_fib hψ_eq
  by_cases hψB : ψ ∈ B
  · have hnn_c : 0 ≤ condPredictive condPrior f x ψ := integral_nonneg hf_nn
    rw [Set.indicator_of_mem hψB, relBeliefRatio_apply, div_eq_mul_inv,
      ENNReal.ofReal_mul hnn_c, hψ_eq, ← lintegral_mul_const _ hf_meas.ennreal_ofReal]
    refine lintegral_congr_ae ?_
    filter_upwards [hψ_fib] with θ hθ
    have hθB : θ ∈ Ψ ⁻¹' B := by simpa [hθ] using hψB
    simp only [g, Set.indicator_of_mem hθB, div_eq_mul_inv]
    rw [ENNReal.ofReal_mul (hf_nn θ)]
  · rw [Set.indicator_of_notMem hψB, lintegral_eq_zero_iff' hg_meas.aemeasurable]
    filter_upwards [hψ_fib] with θ hθ
    have hθB : θ ∉ Ψ ⁻¹' B := by simpa [hθ] using hψB
    simp [g, Set.indicator_of_notMem hθB]

private lemma measurable_relBeliefRatio [MeasurableSpace Θ] [MeasurableSpace ΨSpace]
    {prior : Measure Θ} {condPrior : ΨSpace → Measure Θ}
    {f : Θ → 𝒳 → ℝ} {x : 𝒳} (hcond_meas : Measurable condPrior)
    (hcond_prob : ∀ ψ, IsProbabilityMeasure (condPrior ψ))
    (hf_meas : Measurable (fun θ ↦ f θ x)) (hf_nn : ∀ θ, 0 ≤ f θ x) :
    Measurable fun ψ ↦ ENNReal.ofReal (relBeliefRatio condPrior prior f x ψ) := by
  let κ : Kernel ΨSpace Θ := ⟨condPrior, hcond_meas⟩
  have hκ : IsMarkovKernel κ := ⟨hcond_prob⟩
  have hm : Measurable fun ψ ↦ ∫⁻ θ, ENNReal.ofReal (f θ x) ∂(condPrior ψ) :=
    Measurable.lintegral_kernel_prod_right (κ := κ)
      (f := fun _ θ ↦ ENNReal.ofReal (f θ x)) (hf_meas.ennreal_ofReal.comp measurable_snd)
  have hm_real : Measurable fun ψ ↦ condPredictive condPrior f x ψ := by
    have heq : (fun ψ ↦ condPredictive condPrior f x ψ) =
        fun ψ ↦ if (∫⁻ θ, ENNReal.ofReal (f θ x) ∂(condPrior ψ)) = ⊤ then 0 else
          (∫⁻ θ, ENNReal.ofReal (f θ x) ∂(condPrior ψ)).toReal := by
      funext ψ
      by_cases htop : (∫⁻ θ, ENNReal.ofReal (f θ x) ∂(condPrior ψ)) = ⊤
      · simp only [htop, ↓reduceIte, condPredictive_apply]
        exact integral_undef (fun hint ↦ by
          have h := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn)
          rw [htop] at h
          exact ENNReal.ofReal_ne_top h)
      · simp only [htop, ↓reduceIte, condPredictive_apply]
        have hint : Integrable (fun θ ↦ f θ x) (condPrior ψ) :=
          ⟨hf_meas.aestronglyMeasurable, by
            simpa [HasFiniteIntegral, lintegral_eNorm_of_nonneg hf_nn] using
              lt_top_iff_ne_top.mpr htop⟩
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn),
          ENNReal.toReal_ofReal (integral_nonneg hf_nn)]
    rw [heq]
    exact Measurable.ite (hm (measurableSet_singleton ⊤)) measurable_const hm.ennreal_toReal
  exact (hm_real.div_const (priorPredictive prior f x)).ennreal_ofReal

/-- Radon–Nikodym derivative form of the Savage–Dickey identity. -/
theorem rnDeriv_map_bayesPosterior [MeasurableSpace Θ] [MeasurableSpace ΨSpace]
    {prior : Measure Θ} {condPrior : ΨSpace → Measure Θ} {Ψ : Θ → ΨSpace}
    {f : Θ → 𝒳 → ℝ} {x : 𝒳} (hΨ : Measurable Ψ) (hcond_meas : Measurable condPrior)
    (hcond_prob : ∀ ψ, IsProbabilityMeasure (condPrior ψ))
    (hf_meas : Measurable (fun θ ↦ f θ x)) (hf_nn : ∀ θ, 0 ≤ f θ x)
    (hm_pos : 0 < priorPredictive prior f x)
    (hfiber : ∀ᵐ ψ ∂(prior.map Ψ), ∀ᵐ θ ∂(condPrior ψ), Ψ θ = ψ)
    (hdisint : ∀ {g : Θ → ℝ≥0∞}, Measurable g →
      ∫⁻ θ, g θ ∂prior = ∫⁻ ψ, (∫⁻ θ, g θ ∂(condPrior ψ)) ∂(prior.map Ψ))
    [SigmaFinite (prior.map Ψ)] :
    ((bayesPosterior prior f x).map Ψ).rnDeriv (prior.map Ψ) =ᵐ[prior.map Ψ]
      fun ψ ↦ ENNReal.ofReal (relBeliefRatio condPrior prior f x ψ) := by
  rw [map_bayesPosterior hΨ hcond_meas hcond_prob hf_meas hf_nn hm_pos hfiber hdisint]
  exact Measure.rnDeriv_withDensity (prior.map Ψ)
    (measurable_relBeliefRatio hcond_meas hcond_prob hf_meas hf_nn)

/-- **Marginal density factorization and Savage–Dickey density ratio**. -/
theorem savageDickey_density_ratio [MeasurableSpace Θ] [TopologicalSpace ΨSpace]
    [MeasurableSpace ΨSpace] [OpensMeasurableSpace ΨSpace]
    {prior : Measure Θ} {condPrior : ΨSpace → Measure Θ} {Ψ : Θ → ΨSpace}
    {f : Θ → 𝒳 → ℝ} {x : 𝒳} {ν : Measure ΨSpace} [SigmaFinite ν] [ν.IsOpenPosMeasure]
    {π_Ψ π_post : ΨSpace → ℝ} (hπ_Ψ_cont : Continuous π_Ψ) (hπ_post_cont : Continuous π_post)
    (hπ_Ψ_nn : 0 ≤ π_Ψ) (hπ_post_nn : 0 ≤ π_post)
    (hμΨ : prior.map Ψ = ν.withDensity fun ψ ↦ ENNReal.ofReal (π_Ψ ψ))
    (hμPost :
      (bayesPosterior prior f x).map Ψ = ν.withDensity fun ψ ↦ ENNReal.ofReal (π_post ψ))
    (hΨ : Measurable Ψ) (hcond_meas : Measurable condPrior)
    (hcond_prob : ∀ ψ, IsProbabilityMeasure (condPrior ψ))
    (hf_meas : Measurable (fun θ ↦ f θ x)) (hf_nn : ∀ θ, 0 ≤ f θ x)
    (hm_pos : 0 < priorPredictive prior f x)
    (hfiber : ∀ᵐ ψ ∂(prior.map Ψ), ∀ᵐ θ ∂(condPrior ψ), Ψ θ = ψ)
    (hdisint : ∀ {g : Θ → ℝ≥0∞}, Measurable g →
      ∫⁻ θ, g θ ∂prior = ∫⁻ ψ, (∫⁻ θ, g θ ∂(condPrior ψ)) ∂(prior.map Ψ))
    (hrb_cont : Continuous (relBeliefRatio condPrior prior f x)) :
    (∀ ψ, π_post ψ = π_Ψ ψ * relBeliefRatio condPrior prior f x ψ) ∧
      (∀ ψ, π_Ψ ψ ≠ 0 → π_post ψ / π_Ψ ψ = relBeliefRatio condPrior prior f x ψ) := by
  have hmap := map_bayesPosterior hΨ hcond_meas hcond_prob hf_meas hf_nn hm_pos hfiber hdisint
  have hrb_meas := measurable_relBeliefRatio (prior := prior) hcond_meas hcond_prob hf_meas hf_nn
  rw [hμPost, hμΨ, ← withDensity_mul ν hπ_Ψ_cont.measurable.ennreal_ofReal hrb_meas] at hmap
  have hprod_eq : ν.withDensity (fun ψ ↦ ENNReal.ofReal (π_post ψ)) =
      ν.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ ψ * relBeliefRatio condPrior prior f x ψ)) := by
    rw [hmap]
    refine withDensity_congr_ae (.of_forall fun ψ ↦ ?_)
    dsimp only
    rw [Pi.mul_apply, ENNReal.ofReal_mul (hπ_Ψ_nn ψ)]
  have hfun_eq : π_post = fun ψ ↦ π_Ψ ψ * relBeliefRatio condPrior prior f x ψ :=
    continuous_eq_of_withDensity_ofReal_eq hπ_post_cont (hπ_Ψ_cont.mul hrb_cont) hπ_post_nn
      (fun ψ ↦ mul_nonneg (hπ_Ψ_nn ψ) (div_nonneg (integral_nonneg hf_nn) hm_pos.le)) hprod_eq
  refine ⟨fun ψ ↦ congrFun hfun_eq ψ, fun ψ hne ↦ ?_⟩
  rw [congrFun hfun_eq ψ, mul_div_cancel_left₀ _ hne]

/-- **Plausible region** `{ψ : RB(ψ) > 1}`: parameter values with evidence in their favor. -/
def plausibleRegion (RB : ΨSpace → ℝ) : Set ΨSpace := {ψ | 1 < RB ψ}

@[simp, grind =]
lemma mem_plausibleRegion_iff (RB : ΨSpace → ℝ) (ψ : ΨSpace) :
    ψ ∈ plausibleRegion RB ↔ 1 < RB ψ := Iff.rfl

/-- **Implausible region** `{ψ : RB(ψ) < 1}`: parameter values with evidence against them. -/
def implausibleRegion (RB : ΨSpace → ℝ) : Set ΨSpace := {ψ | RB ψ < 1}

@[simp, grind =]
lemma mem_implausibleRegion_iff (RB : ΨSpace → ℝ) (ψ : ΨSpace) :
    ψ ∈ implausibleRegion RB ↔ RB ψ < 1 := Iff.rfl

/-- Relative-belief `γ`-credible cutoff `inf {c : μPost {ψ | RB ψ ≤ c} ≥ 1 - γ}`. -/
def credibleCutoff [MeasurableSpace ΨSpace] (μPost : Measure ΨSpace) (RB : ΨSpace → ℝ)
    (γ : ℝ) : ℝ :=
  sInf {c : ℝ | 1 - γ ≤ μPost.real {ψ | RB ψ ≤ c}}

/-- Unfolding formula for `Papers.arxiv_2406_05843.credibleCutoff`. -/
lemma credibleCutoff_def [MeasurableSpace ΨSpace] (μPost : Measure ΨSpace) (RB : ΨSpace → ℝ)
    (γ : ℝ) :
    credibleCutoff μPost RB γ = sInf {c : ℝ | 1 - γ ≤ μPost.real {ψ | RB ψ ≤ c}} := rfl

/-- Relative-belief `γ`-credible region `{ψ : RB(ψ) ≥ credibleCutoff μPost RB γ}`. -/
def credibleRegion [MeasurableSpace ΨSpace] (μPost : Measure ΨSpace) (RB : ΨSpace → ℝ)
    (γ : ℝ) : Set ΨSpace :=
  {ψ | credibleCutoff μPost RB γ ≤ RB ψ}

@[simp, grind =]
lemma mem_credibleRegion_iff [MeasurableSpace ΨSpace] (μPost : Measure ΨSpace)
    (RB : ΨSpace → ℝ) (γ : ℝ) (ψ : ΨSpace) :
    ψ ∈ credibleRegion μPost RB γ ↔ credibleCutoff μPost RB γ ≤ RB ψ := Iff.rfl

/-- Relative-belief strength of evidence for `ψ₀`: `μPost {ψ | RB ψ ≤ RB ψ₀}`. -/
def evidenceStrength [MeasurableSpace ΨSpace] (μPost : Measure ΨSpace) (RB : ΨSpace → ℝ)
    (ψ₀ : ΨSpace) : ℝ :=
  μPost.real {ψ | RB ψ ≤ RB ψ₀}

/-- Unfolding formula for `Papers.arxiv_2406_05843.evidenceStrength`. -/
lemma evidenceStrength_def [MeasurableSpace ΨSpace] (μPost : Measure ΨSpace) (RB : ΨSpace → ℝ)
    (ψ₀ : ΨSpace) :
    evidenceStrength μPost RB ψ₀ = μPost.real {ψ | RB ψ ≤ RB ψ₀} := rfl

/-- Express `credibleCutoff μPost RB γ` as the `(1 - γ)`-quantile of `μPost.map RB` when `RB` is
measurable and `μPost` is a probability measure. -/
lemma credibleCutoff_eq_quantile [MeasurableSpace ΨSpace] (μPost : Measure ΨSpace)
    [IsProbabilityMeasure μPost] {RB : ΨSpace → ℝ} (hRB : Measurable RB) (γ : ℝ) :
    credibleCutoff μPost RB γ = (μPost.map RB).quantile (1 - γ) := by
  rw [credibleCutoff_def, Measure.quantile_def]
  congr 1
  ext c
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, cdf_eq_real,
    map_measureReal_apply hRB measurableSet_Iic]
  rfl

/-- The `γ`-credible region has posterior probability at least `γ` for every `γ < 1`. -/
theorem measureReal_credibleRegion_ge [MeasurableSpace ΨSpace] (μPost : Measure ΨSpace)
    [IsProbabilityMeasure μPost] {RB : ΨSpace → ℝ} (hRB : Measurable RB)
    {γ : ℝ} (hγ : γ < 1) :
    γ ≤ μPost.real (credibleRegion μPost RB γ) := by
  rcases le_or_gt γ 0 with hγ0 | _
  · exact hγ0.trans measureReal_nonneg
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hq := (μPost.map RB).measureReal_Iio_quantile_le h1γ
  rw [← credibleCutoff_eq_quantile μPost hRB γ, map_measureReal_apply hRB measurableSet_Iio] at hq
  have hcompl : (RB ⁻¹' Iio (credibleCutoff μPost RB γ))ᶜ = credibleRegion μPost RB γ := by
    ext ψ; simp [credibleRegion]
  have hmeas : MeasurableSet (RB ⁻¹' Iio (credibleCutoff μPost RB γ)) :=
    hRB measurableSet_Iio
  have hprob := probReal_compl_eq_one_sub (μ := μPost) hmeas
  rw [hcompl] at hprob
  linarith

/-- Whenever `0 < γ < μPost (plausibleRegion RB)`, the `γ`-credible region lies inside
`plausibleRegion RB`. -/
theorem credibleRegion_subset_plausibleRegion [MeasurableSpace ΨSpace] (μPost : Measure ΨSpace)
    [IsProbabilityMeasure μPost] {RB : ΨSpace → ℝ} (hRB : Measurable RB)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < μPost.real (plausibleRegion RB)) :
    credibleRegion μPost RB γ ⊆ plausibleRegion RB := by
  have h1γ0 : 0 < 1 - γ := sub_pos.mpr (hγ.trans_le measureReal_le_one)
  have h1γ1 : 1 - γ < 1 := sub_lt_self 1 hγ0
  have hpl_meas : MeasurableSet (plausibleRegion RB) := hRB measurableSet_Ioi
  have hcompl : (plausibleRegion RB)ᶜ = RB ⁻¹' Iic 1 := by ext ψ; simp [plausibleRegion]
  have hcdf_lt : cdf (μPost.map RB) 1 < 1 - γ := by
    rw [cdf_eq_real, map_measureReal_apply hRB measurableSet_Iic, ← hcompl,
      probReal_compl_eq_one_sub hpl_meas]
    linarith
  have hcut : 1 < credibleCutoff μPost RB γ := by
    rw [credibleCutoff_eq_quantile μPost hRB γ, Measure.lt_quantile_iff _ h1γ0 h1γ1]
    exact hcdf_lt
  intro ψ hψ
  exact hcut.trans_le hψ

/-- Posterior probability of the plausible region is at least its prior probability. -/
theorem measureReal_plausibleRegion_posterior_ge_prior [MeasurableSpace ΨSpace]
    {μΨ μPost : Measure ΨSpace} [IsFiniteMeasure μPost] {RB : ΨSpace → ℝ}
    (hRB : Measurable RB) (hpost : μPost = μΨ.withDensity (fun ψ ↦ ENNReal.ofReal (RB ψ))) :
    μΨ.real (plausibleRegion RB) ≤ μPost.real (plausibleRegion RB) := by
  have hpl : MeasurableSet (plausibleRegion RB) := hRB measurableSet_Ioi
  have hle : μΨ (plausibleRegion RB) ≤ μPost (plausibleRegion RB) := by
    calc
      μΨ (plausibleRegion RB) = ∫⁻ _ in plausibleRegion RB, (1 : ℝ≥0∞) ∂μΨ :=
        (setLIntegral_one _).symm
      _ ≤ ∫⁻ ψ in plausibleRegion RB, ENNReal.ofReal (RB ψ) ∂μΨ :=
        setLIntegral_mono' hpl fun ψ hψ ↦
          ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ((mem_plausibleRegion_iff RB ψ).mp hψ).le
      _ = μPost (plausibleRegion RB) := by rw [hpost, withDensity_apply _ hpl]
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top μPost _) hle

/-- Posterior probability of the implausible region is at most its prior probability. -/
theorem measureReal_implausibleRegion_posterior_le_prior [MeasurableSpace ΨSpace]
    {μΨ μPost : Measure ΨSpace} [IsFiniteMeasure μΨ] {RB : ΨSpace → ℝ}
    (hRB : Measurable RB) (hpost : μPost = μΨ.withDensity (fun ψ ↦ ENNReal.ofReal (RB ψ))) :
    μPost.real (implausibleRegion RB) ≤ μΨ.real (implausibleRegion RB) := by
  have himpl : MeasurableSet (implausibleRegion RB) := hRB measurableSet_Iio
  have hle : μPost (implausibleRegion RB) ≤ μΨ (implausibleRegion RB) := by
    calc
      μPost (implausibleRegion RB) = ∫⁻ ψ in implausibleRegion RB, ENNReal.ofReal (RB ψ) ∂μΨ := by
        rw [hpost, withDensity_apply _ himpl]
      _ ≤ ∫⁻ _ in implausibleRegion RB, (1 : ℝ≥0∞) ∂μΨ :=
        setLIntegral_mono_ae' himpl (ae_of_all _ fun ψ hψ ↦
          ENNReal.ofReal_le_one.mpr ((mem_implausibleRegion_iff RB ψ).mp hψ).le)
      _ = μΨ (implausibleRegion RB) := setLIntegral_one _
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top μΨ _) hle

/-- Monotonicity of evidence strength in the relative belief value. -/
theorem evidenceStrength_mono [MeasurableSpace ΨSpace] (μPost : Measure ΨSpace)
    [IsFiniteMeasure μPost] {RB : ΨSpace → ℝ} {ψ₁ ψ₂ : ΨSpace} (h : RB ψ₁ ≤ RB ψ₂) :
    evidenceStrength μPost RB ψ₁ ≤ evidenceStrength μPost RB ψ₂ :=
  measureReal_mono fun _ hψ ↦ le_trans hψ h

end BayesianInference

/-! ### 4. Mixture Prior and Shrinking-Neighborhood Limit (`BF_Ψ = RB_Ψ`) -/

section MixtureAndNeighborhoodLimit

variable {Θ 𝒳 ΨSpace : Type*}

/-- Spike-and-slab / mixture prior `p • μH0 + (1 - p) • prior`. -/
def mixturePrior [MeasurableSpace Θ] (p : ℝ) (μH0 prior : Measure Θ) : Measure Θ :=
  ENNReal.ofReal p • μH0 + ENNReal.ofReal (1 - p) • prior

/-- Unfolding formula for `Papers.arxiv_2406_05843.mixturePrior`. -/
lemma mixturePrior_def [MeasurableSpace Θ] (p : ℝ) (μH0 prior : Measure Θ) :
    mixturePrior p μH0 prior = ENNReal.ofReal p • μH0 + ENNReal.ofReal (1 - p) • prior := rfl

/-- For `p ∈ [0, 1]` and probability measures `μH0` and `prior`, `mixturePrior p μH0 prior` is
a probability measure. -/
theorem isProbabilityMeasure_mixturePrior [MeasurableSpace Θ] {p : ℝ} (hp : p ∈ Icc 0 1)
    (μH0 prior : Measure Θ) [IsProbabilityMeasure μH0] [IsProbabilityMeasure prior] :
    IsProbabilityMeasure (mixturePrior p μH0 prior) := by
  refine ⟨?_⟩
  rw [mixturePrior_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]
  simp

private lemma integral_mixturePrior [MeasurableSpace Θ] {p : ℝ} (hp : p ∈ Ioo 0 1)
    {μH0 prior : Measure Θ} {g : Θ → ℝ} (hg0 : Integrable g μH0) (hg : Integrable g prior) :
    ∫ θ, g θ ∂(mixturePrior p μH0 prior) = p * ∫ θ, g θ ∂μH0 + (1 - p) * ∫ θ, g θ ∂prior := by
  rw [mixturePrior_def,
    integral_add_measure (hg0.smul_measure ENNReal.ofReal_ne_top)
      (hg.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hp.1.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le)]

/-- **Mixture-prior Bayes factor equals the relative belief ratio**. -/
theorem bayesFactorEventPair_mixturePrior [MeasurableSpace Θ]
    {prior : Measure Θ} [IsProbabilityMeasure prior] {condPrior : ΨSpace → Measure Θ}
    {Ψ : Θ → ΨSpace} {f : Θ → 𝒳 → ℝ} {x : 𝒳} {ψ₀ : ΨSpace}
    [IsProbabilityMeasure (condPrior ψ₀)] (hH0 : MeasurableSet (Ψ ⁻¹' {ψ₀}))
    {p : ℝ} (hp : p ∈ Ioo 0 1) (hprior_null : prior (Ψ ⁻¹' {ψ₀}) = 0)
    (hcond_one : (condPrior ψ₀) (Ψ ⁻¹' {ψ₀}) = 1)
    (hf_nn_prior : 0 ≤ᵐ[prior] fun θ ↦ f θ x)
    (hf_nn_cond : 0 ≤ᵐ[condPrior ψ₀] fun θ ↦ f θ x)
    (hf_int_cond : Integrable (fun θ ↦ f θ x) (condPrior ψ₀))
    (hm_pos : 0 < priorPredictive prior f x) :
    bayesFactorEventPair (mixturePrior p (condPrior ψ₀) prior)
        (bayesPosterior (mixturePrior p (condPrior ψ₀) prior) f x) (Ψ ⁻¹' {ψ₀}) =
      relBeliefRatio condPrior prior f x ψ₀ := by
  let H₀ : Set Θ := Ψ ⁻¹' {ψ₀}
  let μ₀ := condPrior ψ₀
  let μMix := mixturePrior p μ₀ prior
  have : IsProbabilityMeasure μMix :=
    isProbabilityMeasure_mixturePrior ⟨hp.1.le, hp.2.le⟩ μ₀ prior
  have hf_int_prior : Integrable (fun θ ↦ f θ x) prior :=
    Integrable.of_integral_ne_zero (by simpa [priorPredictive_apply] using hm_pos.ne')
  have hm_mix_eq : priorPredictive μMix f x =
      p * condPredictive condPrior f x ψ₀ + (1 - p) * priorPredictive prior f x := by
    simpa [priorPredictive_apply, condPredictive_apply] using
      integral_mixturePrior hp hf_int_cond hf_int_prior
  have hm₀_nn : 0 ≤ condPredictive condPrior f x ψ₀ := integral_nonneg_of_ae hf_nn_cond
  have hm_mix_pos : 0 < priorPredictive μMix f x := by
    rw [hm_mix_eq]; nlinarith [hp.1, sub_pos.mpr hp.2, hm₀_nn, hm_pos]
  have hf_nn_mix : 0 ≤ᵐ[μMix] fun θ ↦ f θ x := by
    have h1 : μ₀ {θ | ¬ 0 ≤ f θ x} = 0 := ae_iff.mp hf_nn_cond
    have h2 : prior {θ | ¬ 0 ≤ f θ x} = 0 := ae_iff.mp hf_nn_prior
    change ∀ᵐ θ ∂μMix, 0 ≤ f θ x
    rw [ae_iff, show μMix = mixturePrior p μ₀ prior from rfl, mixturePrior_def, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, h1, h2]
    simp
  have : IsProbabilityMeasure (bayesPosterior μMix f x) :=
    isProbabilityMeasure_bayesPosterior hf_nn_mix hm_mix_pos
  have hcond_compl : μ₀ H₀ᶜ = 0 := by
    have h := prob_compl_eq_one_sub (μ := μ₀) hH0
    rwa [hcond_one, tsub_self] at h
  have hprior_H0 : μMix.real H₀ = p := by
    rw [measureReal_def, show μMix = mixturePrior p μ₀ prior from rfl, mixturePrior_def,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hcond_one, hprior_null,
      mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal hp.1.le]
  have hprior_H0c : μMix.real H₀ᶜ = 1 - p := by
    rw [probReal_compl_eq_one_sub hH0, hprior_H0]
  have hset_int0 :
      ∫⁻ θ in H₀, ENNReal.ofReal (f θ x / priorPredictive μMix f x) ∂μ₀ =
        ENNReal.ofReal (condPredictive condPrior f x ψ₀ / priorPredictive μMix f x) := by
    have hcongr : H₀ =ᵐ[μ₀] Set.univ := by
      rw [ae_eq_set, Set.sdiff_univ, measure_empty, ← Set.compl_eq_univ_sdiff, hcond_compl]; simp
    rw [Measure.restrict_congr_set hcongr, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf_int_cond.div_const _)
        (hf_nn_cond.mono fun _ h ↦ div_nonneg h hm_mix_pos.le),
      integral_div, condPredictive_apply]
  have hset_int_prior :
      ∫⁻ θ in H₀ᶜ, ENNReal.ofReal (f θ x / priorPredictive μMix f x) ∂prior =
        ENNReal.ofReal (priorPredictive prior f x / priorPredictive μMix f x) := by
    have hcongr : H₀ᶜ =ᵐ[prior] Set.univ := by
      rw [ae_eq_set, Set.sdiff_univ, measure_empty, ← Set.compl_eq_univ_sdiff, compl_compl,
        hprior_null]; simp
    rw [Measure.restrict_congr_set hcongr, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf_int_prior.div_const _)
        (hf_nn_prior.mono fun _ h ↦ div_nonneg h hm_mix_pos.le),
      integral_div, ← priorPredictive_apply]
  have hpost_H0 :
      (bayesPosterior μMix f x).real H₀ =
        p * (condPredictive condPrior f x ψ₀ / priorPredictive μMix f x) := by
    rw [measureReal_def, bayesPosterior_def, withDensity_apply _ hH0,
      show μMix.restrict H₀ = (ENNReal.ofReal p • μ₀ + ENNReal.ofReal (1 - p) • prior).restrict H₀
        from rfl,
      Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      Measure.restrict_eq_zero.mpr hprior_null, smul_zero, add_zero, lintegral_smul_measure,
      smul_eq_mul, hset_int0, ← ENNReal.ofReal_mul hp.1.le,
      ENNReal.toReal_ofReal (mul_nonneg hp.1.le (div_nonneg hm₀_nn hm_mix_pos.le))]
  have hpost_H0c :
      (bayesPosterior μMix f x).real H₀ᶜ =
        (1 - p) * (priorPredictive prior f x / priorPredictive μMix f x) := by
    rw [measureReal_def, bayesPosterior_def, withDensity_apply _ hH0.compl,
      show μMix.restrict H₀ᶜ =
          (ENNReal.ofReal p • μ₀ + ENNReal.ofReal (1 - p) • prior).restrict H₀ᶜ from rfl,
      Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      Measure.restrict_eq_zero.mpr hcond_compl, smul_zero, zero_add, lintegral_smul_measure,
      smul_eq_mul, hset_int_prior, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp.2.le),
      ENNReal.toReal_ofReal
        (mul_nonneg (sub_nonneg.mpr hp.2.le) (div_nonneg hm_pos.le hm_mix_pos.le))]
  rw [bayesFactorEventPair_apply, hprior_H0, hprior_H0c, hpost_H0, hpost_H0c,
    relBeliefRatio_apply]
  have h1p_ne : (1 - p) ≠ 0 := (sub_pos.mpr hp.2).ne'
  field_simp [hp.1.ne', h1p_ne, hm_pos.ne', hm_mix_pos.ne']

private theorem tendsto_div_measureReal_withDensity [TopologicalSpace ΨSpace]
    [MeasurableSpace ΨSpace] {ι : Type*} {l : Filter ι} {ν : Measure ΨSpace}
    {ρ : ΨSpace → ℝ} {ψ₀ : ΨSpace} {N : ι → Set ΨSpace}
    (hρ_cont : ContinuousAt ρ ψ₀) (hρ_nn : 0 ≤ ρ ψ₀)
    (hN_meas : ∀ᶠ i in l, MeasurableSet (N i))
    (hN_pos : ∀ᶠ i in l, 0 < ν.real (N i))
    (hN_lt_top : ∀ᶠ i in l, ν (N i) < ⊤)
    (hN_shrink : ∀ U ∈ 𝓝 ψ₀, ∀ᶠ i in l, N i ⊆ U) :
    Tendsto (fun i ↦ (ν.withDensity (ENNReal.ofReal ∘ ρ)).real (N i) / ν.real (N i))
      l (𝓝 (ρ ψ₀)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hU_mem : {ψ | ρ ψ₀ - δ / 2 < ρ ψ ∧ ρ ψ < ρ ψ₀ + δ / 2} ∈ 𝓝 ψ₀ :=
    hρ_cont.preimage_mem_nhds (Ioo_mem_nhds (sub_lt_self _ hδ2) (lt_add_of_pos_right _ hδ2))
  filter_upwards [hN_meas, hN_pos, hN_lt_top, hN_shrink _ hU_mem] with i hi_m hi_pos hi_top hi_sub
  have hlow : ENNReal.ofReal (ρ ψ₀ - δ / 2) * ν (N i) ≤
      (ν.withDensity (ENNReal.ofReal ∘ ρ)) (N i) := by
    rw [withDensity_apply _ hi_m, ← setLIntegral_const (N i) (ENNReal.ofReal (ρ ψ₀ - δ / 2))]
    exact setLIntegral_mono' hi_m fun ψ hψ ↦ ENNReal.ofReal_le_ofReal (hi_sub hψ).1.le
  have hupp : (ν.withDensity (ENNReal.ofReal ∘ ρ)) (N i) ≤
      ENNReal.ofReal (ρ ψ₀ + δ / 2) * ν (N i) := by
    rw [withDensity_apply _ hi_m, ← setLIntegral_const (N i) (ENNReal.ofReal (ρ ψ₀ + δ / 2))]
    exact setLIntegral_mono' hi_m fun ψ hψ ↦ ENNReal.ofReal_le_ofReal (hi_sub hψ).2.le
  have htop_rhs : ENNReal.ofReal (ρ ψ₀ + δ / 2) * ν (N i) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi_top
  have hreal_low : (ENNReal.ofReal (ρ ψ₀ - δ / 2)).toReal * ν.real (N i) ≤
      (ν.withDensity (ENNReal.ofReal ∘ ρ)).real (N i) := by
    simpa [measureReal_def, ENNReal.toReal_mul] using
      ENNReal.toReal_mono (lt_of_le_of_lt hupp htop_rhs).ne hlow
  have hreal_upp : (ν.withDensity (ENNReal.ofReal ∘ ρ)).real (N i) ≤
      (ENNReal.ofReal (ρ ψ₀ + δ / 2)).toReal * ν.real (N i) := by
    simpa [measureReal_def, ENNReal.toReal_mul] using ENNReal.toReal_mono htop_rhs.ne hupp
  have hdiv_low : ρ ψ₀ - δ / 2 ≤
      (ν.withDensity (ENNReal.ofReal ∘ ρ)).real (N i) / ν.real (N i) :=
    le_trans (by simp [ENNReal.toReal_ofReal']) ((le_div_iff₀ hi_pos).mpr hreal_low)
  have hdiv_upp :
      (ν.withDensity (ENNReal.ofReal ∘ ρ)).real (N i) / ν.real (N i) ≤ ρ ψ₀ + δ / 2 := by
    refine le_trans ((div_le_iff₀ hi_pos).mpr hreal_upp) ?_
    rw [ENNReal.toReal_ofReal (by linarith)]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma tendsto_measureReal_compl_one [MeasurableSpace ΨSpace] {ι : Type*}
    {l : Filter ι} {ν μ : Measure ΨSpace} [IsProbabilityMeasure μ] {N : ι → Set ΨSpace} {c : ℝ}
    (havg : Tendsto (fun i ↦ μ.real (N i) / ν.real (N i)) l (𝓝 c))
    (hvol : Tendsto (fun i ↦ ν.real (N i)) l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < ν.real (N i)) (hmeas : ∀ᶠ i in l, MeasurableSet (N i)) :
    Tendsto (fun i ↦ μ.real (N i)ᶜ) l (𝓝 1) := by
  have hzero : Tendsto (fun i ↦ μ.real (N i)) l (𝓝 0) := by
    have hmul := havg.mul hvol; rw [mul_zero] at hmul
    exact hmul.congr' (by filter_upwards [hpos] with i hi; rw [div_mul_cancel₀ _ hi.ne'])
  have hsub : Tendsto (fun i ↦ (1 : ℝ) - μ.real (N i)) l (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hzero
  rw [sub_zero] at hsub
  exact hsub.congr' (by filter_upwards [hmeas] with i hi; exact (probReal_compl_eq_one_sub hi).symm)

/-- **General shrinking-neighborhood Bayes factor limit (`BF_Ψ = RB_Ψ`)**. -/
theorem tendsto_bayesFactorEventPair_withDensity [TopologicalSpace ΨSpace]
    [MeasurableSpace ΨSpace] {ι : Type*} {l : Filter ι} {ν : Measure ΨSpace}
    {π_Ψ π_post : ΨSpace → ℝ} {ψ₀ : ΨSpace} {N : ι → Set ΨSpace}
    [IsProbabilityMeasure (ν.withDensity (ENNReal.ofReal ∘ π_Ψ))]
    [IsProbabilityMeasure (ν.withDensity (ENNReal.ofReal ∘ π_post))]
    (hπ_Ψ_cont : ContinuousAt π_Ψ ψ₀) (hπ_post_cont : ContinuousAt π_post ψ₀)
    (hπ_Ψ_pos : 0 < π_Ψ ψ₀) (hπ_post_nn : 0 ≤ π_post ψ₀)
    (hN_meas : ∀ᶠ i in l, MeasurableSet (N i)) (hN_pos : ∀ᶠ i in l, 0 < ν.real (N i))
    (hN_lt_top : ∀ᶠ i in l, ν (N i) < ⊤) (hN_vol_zero : Tendsto (fun i ↦ ν.real (N i)) l (𝓝 0))
    (hN_shrink : ∀ U ∈ 𝓝 ψ₀, ∀ᶠ i in l, N i ⊆ U) :
    Tendsto (fun i ↦ bayesFactorEventPair (ν.withDensity (ENNReal.ofReal ∘ π_Ψ))
      (ν.withDensity (ENNReal.ofReal ∘ π_post)) (N i)) l (𝓝 (π_post ψ₀ / π_Ψ ψ₀)) := by
  let μΨ := ν.withDensity (ENNReal.ofReal ∘ π_Ψ)
  let μPost := ν.withDensity (ENNReal.ofReal ∘ π_post)
  have havg_Ψ : Tendsto (fun i ↦ μΨ.real (N i) / ν.real (N i)) l (𝓝 (π_Ψ ψ₀)) :=
    tendsto_div_measureReal_withDensity hπ_Ψ_cont hπ_Ψ_pos.le hN_meas hN_pos hN_lt_top hN_shrink
  have havg_post : Tendsto (fun i ↦ μPost.real (N i) / ν.real (N i)) l (𝓝 (π_post ψ₀)) :=
    tendsto_div_measureReal_withDensity hπ_post_cont hπ_post_nn hN_meas hN_pos hN_lt_top hN_shrink
  have hcompl_Ψ := tendsto_measureReal_compl_one havg_Ψ hN_vol_zero hN_pos hN_meas
  have hcompl_post := tendsto_measureReal_compl_one havg_post hN_vol_zero hN_pos hN_meas
  have hlim : Tendsto (fun i ↦ ((μPost.real (N i) / ν.real (N i)) /
      (μΨ.real (N i) / ν.real (N i))) * (μΨ.real (N i)ᶜ / μPost.real (N i)ᶜ))
      l (𝓝 ((π_post ψ₀ / π_Ψ ψ₀) * (1 / 1))) :=
    (havg_post.div havg_Ψ hπ_Ψ_pos.ne').mul (hcompl_Ψ.div hcompl_post one_ne_zero)
  rw [div_one, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hN_pos] with i hi
  dsimp only [μΨ, μPost]; rw [bayesFactorEventPair_apply]; field_simp [hi.ne']

/-- **Shrinking-neighborhood limit on `ℝ`**: as `ε → 0⁺` along `Metric.ball ψ₀ ε`, the Bayes
factor converges to `π_post ψ₀ / π_Ψ ψ₀`. -/
theorem tendsto_bayesFactorEventPair_ball {π_Ψ π_post : ℝ → ℝ} {ψ₀ : ℝ}
    [IsProbabilityMeasure (volume.withDensity (ENNReal.ofReal ∘ π_Ψ))]
    [IsProbabilityMeasure (volume.withDensity (ENNReal.ofReal ∘ π_post))]
    (hπ_Ψ_cont : ContinuousAt π_Ψ ψ₀) (hπ_post_cont : ContinuousAt π_post ψ₀)
    (hπ_Ψ_pos : 0 < π_Ψ ψ₀) (hπ_post_nn : 0 ≤ π_post ψ₀) :
    Tendsto
      (fun ε ↦ bayesFactorEventPair (volume.withDensity (ENNReal.ofReal ∘ π_Ψ))
        (volume.withDensity (ENNReal.ofReal ∘ π_post)) (Metric.ball ψ₀ ε))
      (𝓝[>] 0) (𝓝 (π_post ψ₀ / π_Ψ ψ₀)) := by
  refine tendsto_bayesFactorEventPair_withDensity hπ_Ψ_cont hπ_post_cont hπ_Ψ_pos hπ_post_nn
    (Eventually.of_forall fun _ ↦ measurableSet_ball) ?_
    (Eventually.of_forall fun _ ↦ measure_ball_lt_top) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    rw [measureReal_def, Real.volume_ball, ENNReal.toReal_ofReal (by positivity)]
    positivity
  · have h2 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝 (0 : ℝ)) (𝓝 (2 * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at h
      exact h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    rw [measureReal_def, Real.volume_ball, ENNReal.toReal_ofReal (by positivity)]
  · intro U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    exact (Metric.ball_subset_ball hε.2.le).trans hrU

end MixtureAndNeighborhoodLimit

/-! ### 5. Pereira–Stern `ev(H₀ | x)` and Counterexample to the Principle of Evidence -/

section PereiraStern

variable {Θ 𝒳 : Type*}

/-- Pereira–Stern posterior tail measure `ev(H₀ | x) = μPost {θ | π_post θ ≤ π_post θ_star}`. -/
def pereiraSternEv [MeasurableSpace Θ] (μPost : Measure Θ) (π_post : Θ → ℝ)
    (θ_star : Θ) : ℝ :=
  μPost.real {θ | π_post θ ≤ π_post θ_star}

/-- Unfolding formula for `Papers.arxiv_2406_05843.pereiraSternEv`. -/
lemma pereiraSternEv_def [MeasurableSpace Θ] (μPost : Measure Θ) (π_post : Θ → ℝ)
    (θ_star : Θ) :
    pereiraSternEv μPost π_post θ_star = μPost.real {θ | π_post θ ≤ π_post θ_star} := rfl

/-- Set-indexed Pereira–Stern tail measure `μPost {θ | π_post θ ≤ sSup (π_post '' H₀)}`. -/
def pereiraSternEvSet [MeasurableSpace Θ] (μPost : Measure Θ) (π_post : Θ → ℝ)
    (H₀ : Set Θ) : ℝ :=
  μPost.real {θ | π_post θ ≤ sSup (π_post '' H₀)}

/-- Unfolding formula for `Papers.arxiv_2406_05843.pereiraSternEvSet`. -/
lemma pereiraSternEvSet_def [MeasurableSpace Θ] (μPost : Measure Θ) (π_post : Θ → ℝ)
    (H₀ : Set Θ) :
    pereiraSternEvSet μPost π_post H₀ = μPost.real {θ | π_post θ ≤ sSup (π_post '' H₀)} := rfl

/-- When `θ_star` maximizes `π_post` on `H₀`, `pereiraSternEvSet` coincides with
`pereiraSternEv`. -/
theorem pereiraSternEvSet_eq_of_isMaxOn [MeasurableSpace Θ] (μPost : Measure Θ)
    (π_post : Θ → ℝ) {H₀ : Set Θ} {θ_star : Θ} (hmem : θ_star ∈ H₀)
    (hmax : IsMaxOn π_post H₀ θ_star) :
    pereiraSternEvSet μPost π_post H₀ = pereiraSternEv μPost π_post θ_star := by
  have hne : (π_post '' H₀).Nonempty := ⟨π_post θ_star, θ_star, hmem, rfl⟩
  have hupp : ∀ y ∈ π_post '' H₀, y ≤ π_post θ_star := by rintro y ⟨θ, hθ, rfl⟩; exact hmax hθ
  have hsup : sSup (π_post '' H₀) = π_post θ_star :=
    le_antisymm (csSup_le hne hupp) (le_csSup ⟨π_post θ_star, hupp⟩ ⟨θ_star, hmem, rfl⟩)
  rw [pereiraSternEvSet_def, pereiraSternEv_def, hsup]

private lemma count_withDensity_ofReal_fin3_real {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (S : Set (Fin 3)) [DecidablePred (· ∈ S)] :
    (Measure.count.withDensity (fun i ↦ ENNReal.ofReal (w i))).real S =
      ∑ i : Fin 3, if i ∈ S then w i else 0 := by
  have hS : MeasurableSet S := (Set.toFinite S).measurableSet
  rw [measureReal_def, withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_count,
    tsum_fintype, ENNReal.toReal_sum fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> simp [hi, hw i]

private lemma isProbabilityMeasure_count_withDensity_fin3 {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i : Fin 3, w i = 1) :
    IsProbabilityMeasure (Measure.count.withDensity (fun i ↦ ENNReal.ofReal (w i))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count, tsum_fintype,
    Fin.sum_univ_three, ← ENNReal.ofReal_add (hw 0) (hw 1),
    ← ENNReal.ofReal_add (add_nonneg (hw 0) (hw 1)) (hw 2)]
  rw [Fin.sum_univ_three] at hsum
  rw [hsum, ENNReal.ofReal_one]

private lemma priorPredictive_fin3_count {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : Fin 3 → Bool → ℝ) (b : Bool) :
    priorPredictive (Measure.count.withDensity fun i ↦ ENNReal.ofReal (w i)) f b =
      ∑ i : Fin 3, w i * f i b := by
  rw [priorPredictive_apply,
    integral_withDensity_ofReal (measurable_of_countable _).aemeasurable (ae_of_all _ hw)]
  simp [smul_eq_mul]

private lemma bayesPosterior_fin3_count {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : Fin 3 → Bool → ℝ) (b : Bool) :
    bayesPosterior (Measure.count.withDensity fun i ↦ ENNReal.ofReal (w i)) f b =
      Measure.count.withDensity fun i ↦
        ENNReal.ofReal (w i * f i b /
          priorPredictive (Measure.count.withDensity fun j ↦ ENNReal.ofReal (w j)) f b) := by
  rw [bayesPosterior_def,
    ← withDensity_mul Measure.count (measurable_of_countable _).ennreal_ofReal
      (measurable_of_countable _).ennreal_ofReal]
  refine withDensity_congr_ae (.of_forall fun i ↦ ?_)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hw i), mul_div_assoc']

/-- **Counterexample to the Principle of Evidence for Pereira–Stern `ev(H₀ | x)`**: there exist
genuine Bayesian models on `Fin 3` such that `ev₁(0) < ev₁(1) < ev₂(0)` while `θ = 0` in model 1
and `θ = 0` in model 2 have evidence in favor (`π < π_post`) whereas `θ = 1` in model 1 has
evidence against (`π_post < π`). -/
theorem pereiraSternEv_not_principle_of_evidence :
    ∃ (prior₁ prior₂ : Measure (Fin 3)) (w₁ w₂ : Fin 3 → ℝ)
      (f₁ f₂ : Fin 3 → Bool → ℝ),
      IsProbabilityMeasure prior₁ ∧ IsProbabilityMeasure prior₂ ∧
      (prior₁ = Measure.count.withDensity fun θ ↦ ENNReal.ofReal (w₁ θ)) ∧
      (prior₂ = Measure.count.withDensity fun θ ↦ ENNReal.ofReal (w₂ θ)) ∧
      (∀ θ, 0 ≤ w₁ θ) ∧ (∀ θ, 0 ≤ w₂ θ) ∧
      (∀ θ b, 0 ≤ f₁ θ b) ∧ (∀ θ, f₁ θ true + f₁ θ false = 1) ∧
      (∀ θ b, 0 ≤ f₂ θ b) ∧ (∀ θ, f₂ θ true + f₂ θ false = 1) ∧
      let π_post₁ := fun θ ↦ w₁ θ * f₁ θ true / priorPredictive prior₁ f₁ true
      let π_post₂ := fun θ ↦ w₂ θ * f₂ θ true / priorPredictive prior₂ f₂ true
      (pereiraSternEv (bayesPosterior prior₁ f₁ true) π_post₁ 0 <
        pereiraSternEv (bayesPosterior prior₁ f₁ true) π_post₁ 1) ∧
      (pereiraSternEv (bayesPosterior prior₁ f₁ true) π_post₁ 1 <
        pereiraSternEv (bayesPosterior prior₂ f₂ true) π_post₂ 0) ∧
      (w₁ 0 < π_post₁ 0) ∧ (π_post₁ 1 < w₁ 1) ∧ (w₂ 0 < π_post₂ 0) := by
  classical
  let w₁ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 10 else if i = 1 then 4 / 10 else 5 / 10
  let w₂ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 10 else if i = 1 then 9 / 20 else 9 / 20
  let p₁ : Fin 3 → ℝ := fun i ↦ if i = 0 then 2 / 5 else if i = 1 then 3 / 20 else 1 / 5
  let p₂ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 2 else if i = 1 then 1 / 10 else 1 / 10
  let f₁ : Fin 3 → Bool → ℝ := fun i b ↦ if b then p₁ i else 1 - p₁ i
  let f₂ : Fin 3 → Bool → ℝ := fun i b ↦ if b then p₂ i else 1 - p₂ i
  let prior₁ : Measure (Fin 3) := Measure.count.withDensity fun θ ↦ ENNReal.ofReal (w₁ θ)
  let prior₂ : Measure (Fin 3) := Measure.count.withDensity fun θ ↦ ENNReal.ofReal (w₂ θ)
  have hw₁_nn : ∀ θ, 0 ≤ w₁ θ := fun θ ↦ by fin_cases θ <;> norm_num [w₁]
  have hw₂_nn : ∀ θ, 0 ≤ w₂ θ := fun θ ↦ by fin_cases θ <;> norm_num [w₂]
  have hf₁_nn : ∀ θ b, 0 ≤ f₁ θ b := fun θ b ↦ by fin_cases θ <;> cases b <;> norm_num [f₁, p₁]
  have hf₂_nn : ∀ θ b, 0 ≤ f₂ θ b := fun θ b ↦ by fin_cases θ <;> cases b <;> norm_num [f₂, p₂]
  have hprob₁ : IsProbabilityMeasure prior₁ :=
    isProbabilityMeasure_count_withDensity_fin3 hw₁_nn (by simp [Fin.sum_univ_three, w₁]; norm_num)
  have hprob₂ : IsProbabilityMeasure prior₂ :=
    isProbabilityMeasure_count_withDensity_fin3 hw₂_nn (by simp [Fin.sum_univ_three, w₂]; norm_num)
  have hm₁ : priorPredictive prior₁ f₁ true = 1 / 5 := by
    rw [priorPredictive_fin3_count hw₁_nn]; simp [Fin.sum_univ_three, w₁, f₁, p₁]; norm_num
  have hm₂ : priorPredictive prior₂ f₂ true = 7 / 50 := by
    rw [priorPredictive_fin3_count hw₂_nn]; simp [Fin.sum_univ_three, w₂, f₂, p₂]; norm_num
  let π_post₁ := fun θ ↦ w₁ θ * f₁ θ true / priorPredictive prior₁ f₁ true
  let π_post₂ := fun θ ↦ w₂ θ * f₂ θ true / priorPredictive prior₂ f₂ true
  have hpost₁_eq : ∀ θ, π_post₁ θ = 5 * (w₁ θ * f₁ θ true) := fun θ ↦ by
    change w₁ θ * f₁ θ true / priorPredictive prior₁ f₁ true = _; rw [hm₁]; ring
  have hpost₂_eq : ∀ θ, π_post₂ θ = (50 / 7) * (w₂ θ * f₂ θ true) := fun θ ↦ by
    change w₂ θ * f₂ θ true / priorPredictive prior₂ f₂ true = _; rw [hm₂]; ring
  have hpost₁_nn : ∀ θ, 0 ≤ π_post₁ θ := fun θ ↦ by
    rw [hpost₁_eq θ]; exact mul_nonneg (by norm_num) (mul_nonneg (hw₁_nn θ) (hf₁_nn θ true))
  have hpost₂_nn : ∀ θ, 0 ≤ π_post₂ θ := fun θ ↦ by
    rw [hpost₂_eq θ]; exact mul_nonneg (by norm_num) (mul_nonneg (hw₂_nn θ) (hf₂_nn θ true))
  have hb₁ := bayesPosterior_fin3_count hw₁_nn f₁ true
  have hb₂ := bayesPosterior_fin3_count hw₂_nn f₂ true
  have hev10 : pereiraSternEv (bayesPosterior prior₁ f₁ true) π_post₁ 0 = 1 / 5 := by
    rw [pereiraSternEv_def, hb₁, count_withDensity_ofReal_fin3_real hpost₁_nn, Fin.sum_univ_three]
    simp only [Set.mem_ofPred_eq, hpost₁_eq, w₁, f₁, p₁]; norm_num
  have hev11 : pereiraSternEv (bayesPosterior prior₁ f₁ true) π_post₁ 1 = 1 / 2 := by
    rw [pereiraSternEv_def, hb₁, count_withDensity_ofReal_fin3_real hpost₁_nn, Fin.sum_univ_three]
    simp only [Set.mem_ofPred_eq, hpost₁_eq, w₁, f₁, p₁]; norm_num
  have hev20 : pereiraSternEv (bayesPosterior prior₂ f₂ true) π_post₂ 0 = 1 := by
    rw [pereiraSternEv_def, hb₂, count_withDensity_ofReal_fin3_real hpost₂_nn, Fin.sum_univ_three]
    simp only [Set.mem_ofPred_eq, hpost₂_eq, w₂, f₂, p₂]; norm_num
  refine ⟨prior₁, prior₂, w₁, w₂, f₁, f₂, hprob₁, hprob₂, rfl, rfl, hw₁_nn, hw₂_nn, hf₁_nn,
    fun θ ↦ by simp [f₁], hf₂_nn, fun θ ↦ by simp [f₂], by rw [hev10, hev11]; norm_num,
    by rw [hev11, hev20]; norm_num, ?_, ?_, ?_⟩
  · change w₁ 0 < π_post₁ 0; rw [hpost₁_eq 0]; norm_num [w₁, f₁, p₁]
  · change π_post₁ 1 < w₁ 1; rw [hpost₁_eq 1]; norm_num [w₁, f₁, p₁]
  · change w₂ 0 < π_post₂ 0; rw [hpost₂_eq 0]; norm_num [w₂, f₂, p₂]

/-- No real threshold `c` separates evidence in favor from evidence against in terms of
`pereiraSternEv` in either global ordering direction (`ev < c` or `c < ev`). -/
theorem pereiraSternEv_no_cutoff :
    (¬ ∃ c : ℝ,
      ∀ (prior : Measure (Fin 3)) (w : Fin 3 → ℝ) (f : Fin 3 → Bool → ℝ) (θ₀ : Fin 3),
        IsProbabilityMeasure prior →
        prior = (Measure.count.withDensity fun θ ↦ ENNReal.ofReal (w θ)) →
        (∀ θ, 0 ≤ w θ) → (∀ θ b, 0 ≤ f θ b) → (∀ θ, f θ true + f θ false = 1) →
        let π_post := fun θ ↦ w θ * f θ true / priorPredictive prior f true
        (pereiraSternEv (bayesPosterior prior f true) π_post θ₀ < c ↔ w θ₀ < π_post θ₀)) ∧
    (¬ ∃ c : ℝ,
      ∀ (prior : Measure (Fin 3)) (w : Fin 3 → ℝ) (f : Fin 3 → Bool → ℝ) (θ₀ : Fin 3),
        IsProbabilityMeasure prior →
        prior = (Measure.count.withDensity fun θ ↦ ENNReal.ofReal (w θ)) →
        (∀ θ, 0 ≤ w θ) → (∀ θ b, 0 ≤ f θ b) → (∀ θ, f θ true + f θ false = 1) →
        let π_post := fun θ ↦ w θ * f θ true / priorPredictive prior f true
        (c < pereiraSternEv (bayesPosterior prior f true) π_post θ₀ ↔ w θ₀ < π_post θ₀)) := by
  obtain ⟨prior₁, prior₂, w₁, w₂, f₁, f₂, hp1, hp2, r1, r2, hn1, hn2, hf1, hs1, hf2, hs2,
    h10_11, h11_20, hfav10, hag11, hfav20⟩ := pereiraSternEv_not_principle_of_evidence
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h11 := hc prior₁ w₁ f₁ 1 hp1 r1 hn1 hf1 hs1
    have h20 := hc prior₂ w₂ f₂ 0 hp2 r2 hn2 hf2 hs2
    linarith [mt h11.mp hag11.not_gt, h20.mpr hfav20, h11_20]
  · rintro ⟨c, hc⟩
    have h10 := hc prior₁ w₁ f₁ 0 hp1 r1 hn1 hf1 hs1
    have h11 := hc prior₁ w₁ f₁ 1 hp1 r1 hn1 hf1 hs1
    linarith [h10.mpr hfav10, mt h11.mp hag11.not_gt, h10_11]

end PereiraStern

/-! ### 6. Example 6: Conjugate Location-Normal Model -/

section Example6NormalNormal

private lemma nnreal_mk_ne_zero {r : ℝ} (hr : 0 < r) : NNReal.mk r hr.le ≠ 0 := by
  intro h
  have hc : r = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
  exact hr.ne' hc

/-- Conjugate posterior variance `v_post = (n / σ₀² + 1 / τ₀²)⁻¹` for `n` i.i.d. `N(μ, σ₀²)`
observations under a `N(μ₀, τ₀²)` prior. -/
def normalPostVar (n : ℕ) (σ₀ τ₀ : ℝ) : ℝ :=
  ((n : ℝ) / σ₀ ^ 2 + 1 / τ₀ ^ 2)⁻¹

/-- Unfolding formula for `Papers.arxiv_2406_05843.normalPostVar`. -/
lemma normalPostVar_def (n : ℕ) (σ₀ τ₀ : ℝ) :
    normalPostVar n σ₀ τ₀ = ((n : ℝ) / σ₀ ^ 2 + 1 / τ₀ ^ 2)⁻¹ := rfl

/-- Positivity of `normalPostVar` when `0 < n`, `0 < σ₀`, and `0 < τ₀`. -/
lemma normalPostVar_pos {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀) :
    0 < normalPostVar n σ₀ τ₀ := by
  rw [normalPostVar_def]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity

/-- Conjugate posterior mean `m_post = v_post * (n * xbar / σ₀² + μ₀ / τ₀²)`. -/
def normalPostMean (n : ℕ) (σ₀ μ₀ τ₀ xbar : ℝ) : ℝ :=
  normalPostVar n σ₀ τ₀ * ((n : ℝ) * xbar / σ₀ ^ 2 + μ₀ / τ₀ ^ 2)

/-- Unfolding formula for `Papers.arxiv_2406_05843.normalPostMean`. -/
lemma normalPostMean_def (n : ℕ) (σ₀ μ₀ τ₀ xbar : ℝ) :
    normalPostMean n σ₀ μ₀ τ₀ xbar =
      normalPostVar n σ₀ τ₀ * ((n : ℝ) * xbar / σ₀ ^ 2 + μ₀ / τ₀ ^ 2) := rfl

/-- Pointwise Gaussian completing-the-square factorization:
`N(μ₀, τ₀²)(μ) * N(μ, σ₀² / n)(xbar) = N(μ₀, σ₀² / n + τ₀²)(xbar) * N(m_post, v_post)(μ)`. -/
theorem gaussianPDFReal_mul_gaussianPDFReal_eq {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ}
    (hσ : 0 < σ₀) (hτ : 0 < τ₀) (μ₀ μ xbar : ℝ) :
    gaussianPDFReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)) μ *
        gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2 / n) (by positivity)) xbar =
      gaussianPDFReal μ₀ (NNReal.mk (σ₀ ^ 2 / n + τ₀ ^ 2) (by positivity)) xbar *
        gaussianPDFReal (normalPostMean n σ₀ μ₀ τ₀ xbar)
          (NNReal.mk (normalPostVar n σ₀ τ₀) (normalPostVar_pos hn hσ hτ).le) μ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hvp_pos : 0 < normalPostVar n σ₀ τ₀ := normalPostVar_pos hn hσ hτ
  have hden_pos : 0 < (n : ℝ) / σ₀ ^ 2 + 1 / τ₀ ^ 2 := by positivity
  have hrad_eq :
      2 * π * τ₀ ^ 2 * (2 * π * (σ₀ ^ 2 / n)) =
        2 * π * (σ₀ ^ 2 / n + τ₀ ^ 2) * (2 * π * normalPostVar n σ₀ τ₀) := by
    rw [normalPostVar_def]; field_simp [hσ.ne', hτ.ne', hn_pos.ne']; ring
  have hpref :
      (√(2 * π * τ₀ ^ 2))⁻¹ * (√(2 * π * (σ₀ ^ 2 / n)))⁻¹ =
        (√(2 * π * (σ₀ ^ 2 / n + τ₀ ^ 2)))⁻¹ * (√(2 * π * normalPostVar n σ₀ τ₀))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      hrad_eq]
  have hexp :
      -(μ - μ₀) ^ 2 / (2 * τ₀ ^ 2) + -(xbar - μ) ^ 2 / (2 * (σ₀ ^ 2 / n)) =
        -(xbar - μ₀) ^ 2 / (2 * (σ₀ ^ 2 / n + τ₀ ^ 2)) +
          -(μ - normalPostMean n σ₀ μ₀ τ₀ xbar) ^ 2 / (2 * normalPostVar n σ₀ τ₀) := by
    rw [normalPostMean_def, normalPostVar_def]
    field_simp [hσ.ne', hτ.ne', hn_pos.ne', hden_pos.ne']; ring
  rw [gaussianPDFReal_def]
  change (√(2 * π * τ₀ ^ 2))⁻¹ * rexp (-(μ - μ₀) ^ 2 / (2 * τ₀ ^ 2)) *
      ((√(2 * π * (σ₀ ^ 2 / n)))⁻¹ * rexp (-(xbar - μ) ^ 2 / (2 * (σ₀ ^ 2 / n)))) =
    (√(2 * π * (σ₀ ^ 2 / n + τ₀ ^ 2)))⁻¹ * rexp (-(xbar - μ₀) ^ 2 / (2 * (σ₀ ^ 2 / n + τ₀ ^ 2))) *
      ((√(2 * π * normalPostVar n σ₀ τ₀))⁻¹ *
        rexp (-(μ - normalPostMean n σ₀ μ₀ τ₀ xbar) ^ 2 / (2 * normalPostVar n σ₀ τ₀)))
  calc (√(2 * π * τ₀ ^ 2))⁻¹ * rexp (-(μ - μ₀) ^ 2 / (2 * τ₀ ^ 2)) *
        ((√(2 * π * (σ₀ ^ 2 / n)))⁻¹ * rexp (-(xbar - μ) ^ 2 / (2 * (σ₀ ^ 2 / n))))
      = ((√(2 * π * τ₀ ^ 2))⁻¹ * (√(2 * π * (σ₀ ^ 2 / n)))⁻¹) *
          rexp (-(μ - μ₀) ^ 2 / (2 * τ₀ ^ 2) + -(xbar - μ) ^ 2 / (2 * (σ₀ ^ 2 / n))) := by
        rw [Real.exp_add]; ring
    _ = ((√(2 * π * (σ₀ ^ 2 / n + τ₀ ^ 2)))⁻¹ * (√(2 * π * normalPostVar n σ₀ τ₀))⁻¹) *
          rexp (-(xbar - μ₀) ^ 2 / (2 * (σ₀ ^ 2 / n + τ₀ ^ 2)) +
            -(μ - normalPostMean n σ₀ μ₀ τ₀ xbar) ^ 2 / (2 * normalPostVar n σ₀ τ₀)) := by
        rw [hpref, hexp]
    _ = _ := by rw [Real.exp_add]; ring

/-- **Exact prior predictive density for the sample mean**. -/
theorem priorPredictive_gaussianReal_sampleMean {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ}
    (hσ : 0 < σ₀) (hτ : 0 < τ₀) (μ₀ xbar : ℝ) :
    priorPredictive (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)))
        (fun μ u ↦ gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2 / n) (by positivity)) u) xbar =
      gaussianPDFReal μ₀ (NNReal.mk (σ₀ ^ 2 / n + τ₀ ^ 2) (by positivity)) xbar := by
  have hv₀ := nnreal_mk_ne_zero (pow_pos hτ 2)
  have hvp_ne := nnreal_mk_ne_zero (normalPostVar_pos hn hσ hτ)
  rw [priorPredictive_apply, integral_gaussianReal_eq_integral_smul hv₀]
  simp_rw [smul_eq_mul, gaussianPDFReal_mul_gaussianPDFReal_eq hn hσ hτ μ₀ _ xbar]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hvp_ne, mul_one]

/-- **Exact conjugate posterior for the sample mean**. -/
theorem bayesPosterior_gaussianReal_sampleMean {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ}
    (hσ : 0 < σ₀) (hτ : 0 < τ₀) (μ₀ xbar : ℝ) :
    bayesPosterior (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)))
        (fun μ u ↦ gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2 / n) (by positivity)) u) xbar =
      gaussianReal (normalPostMean n σ₀ μ₀ τ₀ xbar)
        (NNReal.mk (normalPostVar n σ₀ τ₀) (normalPostVar_pos hn hσ hτ).le) := by
  let v₀ : ℝ≥0 := NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)
  let vp : ℝ≥0 := NNReal.mk (normalPostVar n σ₀ τ₀) (normalPostVar_pos hn hσ hτ).le
  let vm : ℝ≥0 := NNReal.mk (σ₀ ^ 2 / n + τ₀ ^ 2) (by positivity)
  have hv₀ : v₀ ≠ 0 := nnreal_mk_ne_zero (pow_pos hτ 2)
  have hvp : vp ≠ 0 := nnreal_mk_ne_zero (normalPostVar_pos hn hσ hτ)
  have hvm : vm ≠ 0 := nnreal_mk_ne_zero (by positivity : (0 : ℝ) < σ₀ ^ 2 / n + τ₀ ^ 2)
  have hm_pos : 0 < gaussianPDFReal μ₀ vm xbar := gaussianPDFReal_pos μ₀ vm xbar hvm
  rw [bayesPosterior_def, priorPredictive_gaussianReal_sampleMean hn hσ hτ μ₀ xbar,
    gaussianReal_of_var_ne_zero μ₀ hv₀, gaussianReal_of_var_ne_zero _ hvp,
    ← withDensity_mul volume (measurable_gaussianPDF μ₀ v₀) (by fun_prop)]
  refine withDensity_congr_ae (.of_forall fun μ ↦ ?_)
  rw [Pi.mul_apply, gaussianPDF_def, gaussianPDF_def,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg μ₀ v₀ μ),
    mul_div_assoc', gaussianPDFReal_mul_gaussianPDFReal_eq hn hσ hτ μ₀ μ xbar,
    mul_div_cancel_left₀ _ hm_pos.ne']

/-- **Exact posterior density identity for the sample mean**. -/
theorem posteriorDensity_gaussianReal_sampleMean {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ}
    (hσ : 0 < σ₀) (hτ : 0 < τ₀) (μ₀ μ xbar : ℝ) :
    gaussianPDFReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)) μ *
        gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2 / n) (by positivity)) xbar /
      priorPredictive (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)))
        (fun θ u ↦ gaussianPDFReal θ (NNReal.mk (σ₀ ^ 2 / n) (by positivity)) u) xbar =
      gaussianPDFReal (normalPostMean n σ₀ μ₀ τ₀ xbar)
        (NNReal.mk (normalPostVar n σ₀ τ₀) (normalPostVar_pos hn hσ hτ).le) μ := by
  let vm : ℝ≥0 := NNReal.mk (σ₀ ^ 2 / n + τ₀ ^ 2) (by positivity)
  have hvm : vm ≠ 0 := nnreal_mk_ne_zero (by positivity : (0 : ℝ) < σ₀ ^ 2 / n + τ₀ ^ 2)
  rw [priorPredictive_gaussianReal_sampleMean hn hσ hτ μ₀ xbar,
    gaussianPDFReal_mul_gaussianPDFReal_eq hn hσ hτ μ₀ μ xbar,
    mul_div_cancel_left₀ _ (gaussianPDFReal_pos μ₀ vm xbar hvm).ne']

/-- Residual-sum-of-squares proportionality factor linking the full $n$-sample normal product
likelihood to the sample-mean likelihood. -/
def normalSampleResidConst (n : ℕ) (σ₀ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (√(2 * π * σ₀ ^ 2))⁻¹ ^ n * √(2 * π * (σ₀ ^ 2 / n)) *
    rexp (-sampleSumSqDev x / (2 * σ₀ ^ 2))

/-- Positivity of `normalSampleResidConst` when `0 < n` and `0 < σ₀`. -/
lemma normalSampleResidConst_pos {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀) (x : Fin n → ℝ) :
    0 < normalSampleResidConst n σ₀ x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; rw [normalSampleResidConst]; positivity

/-- **Exact $n$-sample normal likelihood factorization** via Cochran's parallel-axis
decomposition. -/
theorem prod_gaussianPDFReal_eq_normalSampleResidConst_mul {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ : 0 < σ₀) (μ : ℝ) (x : Fin n → ℝ) :
    (∏ i : Fin n, gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) (x i)) =
      normalSampleResidConst n σ₀ x *
        gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2 / n) (by positivity)) (sampleMean x) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ i : Fin n, (x i - μ) ^ 2 = sampleSumSqDev x + (n : ℝ) * (sampleMean x - μ) ^ 2 := by
    simpa [Fintype.card_fin] using sum_sq_sub_const_eq_sampleSumSqDev_add x μ
  have hexp : -(sampleSumSqDev x + (n : ℝ) * (sampleMean x - μ) ^ 2) / (2 * σ₀ ^ 2) =
      -sampleSumSqDev x / (2 * σ₀ ^ 2) + -(sampleMean x - μ) ^ 2 / (2 * (σ₀ ^ 2 / n)) := by
    field_simp [hσ.ne', hn_pos.ne']; ring
  have hsqrt_ne : √(2 * π * (σ₀ ^ 2 / n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [gaussianPDFReal_def]
  change (∏ i : Fin n, (√(2 * π * σ₀ ^ 2))⁻¹ * rexp (-(x i - μ) ^ 2 / (2 * σ₀ ^ 2))) =
    normalSampleResidConst n σ₀ x *
      ((√(2 * π * (σ₀ ^ 2 / n)))⁻¹ * rexp (-(sampleMean x - μ) ^ 2 / (2 * (σ₀ ^ 2 / n))))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, neg_div, hsum, ← neg_div,
    hexp, Real.exp_add, normalSampleResidConst]
  field_simp [hsqrt_ne]

/-- **Exact $n$-sample conjugate posterior**. -/
theorem bayesPosterior_gaussianReal_sample {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ}
    (hσ : 0 < σ₀) (hτ : 0 < τ₀) (μ₀ : ℝ) (x : Fin n → ℝ) :
    bayesPosterior (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)))
        (fun μ (y : Fin n → ℝ) ↦
          ∏ i : Fin n, gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) (y i)) x =
      gaussianReal (normalPostMean n σ₀ μ₀ τ₀ (sampleMean x))
        (NNReal.mk (normalPostVar n σ₀ τ₀) (normalPostVar_pos hn hσ hτ).le) := by
  let f_bar : ℝ → ℝ → ℝ := fun μ u ↦ gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2 / n) (by positivity)) u
  let C : ℝ := normalSampleResidConst n σ₀ x
  have hC : 0 < C := normalSampleResidConst_pos hn hσ x
  have hm : priorPredictive (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)))
      (fun μ (y : Fin n → ℝ) ↦
        ∏ i : Fin n, gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) (y i)) x =
      C * priorPredictive (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)))
        f_bar (sampleMean x) := by
    simp_rw [priorPredictive_apply, prod_gaussianPDFReal_eq_normalSampleResidConst_mul hn hσ]
    exact integral_const_mul C _
  rw [bayesPosterior_def]
  have heq : (fun μ ↦ ENNReal.ofReal
      ((∏ i : Fin n, gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) (x i)) /
        priorPredictive (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)))
          (fun μ (y : Fin n → ℝ) ↦
            ∏ i : Fin n, gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) (y i)) x)) =
      fun μ ↦ ENNReal.ofReal (f_bar μ (sampleMean x) / priorPredictive
        (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀))) f_bar (sampleMean x)) := by
    funext μ
    rw [prod_gaussianPDFReal_eq_normalSampleResidConst_mul hn hσ, hm, mul_div_mul_left _ _ hC.ne']
  rw [heq]
  exact bayesPosterior_gaussianReal_sampleMean hn hσ hτ μ₀ (sampleMean x)

/-- Marginal prior and posterior of `ψ = |μ|` in the conjugate location-normal model are folded
normal laws. -/
theorem map_abs_bayesPosterior_gaussianReal {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ}
    (hσ : 0 < σ₀) (hτ : 0 < τ₀) (μ₀ : ℝ) (x : Fin n → ℝ) :
    ((gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀))).map (|·|) =
        foldedNormalMeasure μ₀ τ₀) ∧
      ((bayesPosterior (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)))
          (fun μ (y : Fin n → ℝ) ↦
            ∏ i : Fin n, gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) (y i))
          x).map (|·|) =
        foldedNormalMeasure (normalPostMean n σ₀ μ₀ τ₀ (sampleMean x))
          √(normalPostVar n σ₀ τ₀)) := by
  have hv₀ := nnreal_mk_ne_zero (pow_pos hτ 2)
  have hvp := nnreal_mk_ne_zero (normalPostVar_pos hn hσ hτ)
  constructor
  · rw [gaussianReal_map_abs_eq_foldedNormalMeasure μ₀ hv₀]; congr 2; exact Real.sqrt_sq hτ.le
  · rw [bayesPosterior_gaussianReal_sample hn hσ hτ μ₀ x,
      gaussianReal_map_abs_eq_foldedNormalMeasure _ hvp]; rfl

/-- Symmetric two-point conditional prior on `|μ| = ψ`: `(1/2) • δ_ψ + (1/2) • δ_{-ψ}`. -/
def symmAbsCondPrior (ψ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac ψ + ENNReal.ofReal (1 / 2) • Measure.dirac (-ψ)

/-- Unfolding formula for `Papers.arxiv_2406_05843.symmAbsCondPrior`. -/
lemma symmAbsCondPrior_def (ψ : ℝ) :
    symmAbsCondPrior ψ =
      ENNReal.ofReal (1 / 2) • Measure.dirac ψ + ENNReal.ofReal (1 / 2) • Measure.dirac (-ψ) := rfl

/-- For every `ψ : ℝ`, `symmAbsCondPrior ψ` is a probability measure. -/
lemma isProbabilityMeasure_symmAbsCondPrior (ψ : ℝ) :
    IsProbabilityMeasure (symmAbsCondPrior ψ) := by
  refine ⟨?_⟩
  rw [symmAbsCondPrior_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **Folded-normal relative belief ratio for `ψ = |μ|`** (zero-mean normal prior
`μ ~ N(0, τ₀²)`). -/
theorem relBeliefRatio_foldedNormal_eq {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ}
    (hσ : 0 < σ₀) (hτ : 0 < τ₀) (x : Fin n → ℝ) {ψ : ℝ} (hψ : 0 < ψ) :
    let prior := gaussianReal (0 : ℝ) (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀))
    let f : ℝ → (Fin n → ℝ) → ℝ :=
      fun μ y ↦ ∏ i : Fin n, gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) (y i)
    relBeliefRatio symmAbsCondPrior prior f x ψ =
      foldedNormalPDFReal (normalPostMean n σ₀ 0 τ₀ (sampleMean x))
          √(normalPostVar n σ₀ τ₀) ψ /
        foldedNormalPDFReal 0 τ₀ ψ := by
  intro prior f
  let v₀ : ℝ≥0 := NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)
  let vp : ℝ≥0 := NNReal.mk (normalPostVar n σ₀ τ₀) (normalPostVar_pos hn hσ hτ).le
  let vm : ℝ≥0 := NNReal.mk (σ₀ ^ 2 / n + τ₀ ^ 2) (by positivity)
  let mp : ℝ := normalPostMean n σ₀ 0 τ₀ (sampleMean x)
  have hvp_pos : 0 < normalPostVar n σ₀ τ₀ := normalPostVar_pos hn hσ hτ
  have hs_post : 0 < √(normalPostVar n σ₀ τ₀) := Real.sqrt_pos.mpr hvp_pos
  have hv₀ : v₀ ≠ 0 := nnreal_mk_ne_zero (pow_pos hτ 2)
  have hvm : vm ≠ 0 := nnreal_mk_ne_zero (by positivity : (0 : ℝ) < σ₀ ^ 2 / n + τ₀ ^ 2)
  have hC : 0 < normalSampleResidConst n σ₀ x := normalSampleResidConst_pos hn hσ x
  have hm_eq : priorPredictive prior f x =
      normalSampleResidConst n σ₀ x * gaussianPDFReal 0 vm (sampleMean x) := by
    simp_rw [priorPredictive_apply, f, prod_gaussianPDFReal_eq_normalSampleResidConst_mul hn hσ]
    rw [integral_const_mul, ← priorPredictive_apply]
    dsimp only [prior, vm]; rw [priorPredictive_gaussianReal_sampleMean hn hσ hτ 0 (sampleMean x)]
  have hcond_eq : condPredictive symmAbsCondPrior f x ψ = (1 / 2 : ℝ) * (f ψ x + f (-ψ) x) := by
    rw [condPredictive_apply, symmAbsCondPrior_def,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num), integral_dirac, integral_dirac]
    ring
  have hprior_symm : gaussianPDFReal 0 v₀ (-ψ) = gaussianPDFReal 0 v₀ ψ :=
    gaussianPDFReal_zero_neg v₀ ψ
  have hprior_pos : 0 < gaussianPDFReal 0 v₀ ψ := gaussianPDFReal_pos 0 v₀ ψ hv₀
  have hm_val_pos : 0 < gaussianPDFReal 0 vm (sampleMean x) :=
    gaussianPDFReal_pos 0 vm (sampleMean x) hvm
  have hfold_prior : foldedNormalPDFReal 0 τ₀ ψ = 2 * gaussianPDFReal 0 v₀ ψ := by
    rw [foldedNormalPDFReal_eq_add_gaussianPDFReal hτ hψ]
    have hv_eq : (τ₀ ^ 2).toNNReal = v₀ := by ext; exact Real.coe_toNNReal (τ₀ ^ 2) (sq_nonneg τ₀)
    rw [hv_eq, hprior_symm, two_mul]
  have hfold_post : foldedNormalPDFReal mp √(normalPostVar n σ₀ τ₀) ψ =
      gaussianPDFReal mp vp ψ + gaussianPDFReal mp vp (-ψ) := by
    rw [foldedNormalPDFReal_eq_add_gaussianPDFReal hs_post hψ]
    have hvp_eq : ((√(normalPostVar n σ₀ τ₀)) ^ 2).toNNReal = vp := by
      ext; rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sq_sqrt hvp_pos.le]; rfl
    rw [hvp_eq]
  have hnum_plus : gaussianPDFReal 0 v₀ ψ * f ψ x =
      normalSampleResidConst n σ₀ x * gaussianPDFReal 0 vm (sampleMean x) *
        gaussianPDFReal mp vp ψ := by
    dsimp [f]; rw [prod_gaussianPDFReal_eq_normalSampleResidConst_mul hn hσ, ← mul_assoc,
      mul_comm (gaussianPDFReal 0 v₀ ψ), mul_assoc]
    dsimp only [v₀, vm, mp, vp]
    rw [gaussianPDFReal_mul_gaussianPDFReal_eq hn hσ hτ 0 ψ (sampleMean x)]; ac_rfl
  have hnum_minus : gaussianPDFReal 0 v₀ ψ * f (-ψ) x =
      normalSampleResidConst n σ₀ x * gaussianPDFReal 0 vm (sampleMean x) *
        gaussianPDFReal mp vp (-ψ) := by
    dsimp [f]; rw [prod_gaussianPDFReal_eq_normalSampleResidConst_mul hn hσ, ← mul_assoc,
      mul_comm (gaussianPDFReal 0 v₀ ψ), mul_assoc, ← hprior_symm]
    dsimp only [v₀, vm, mp, vp]
    rw [gaussianPDFReal_mul_gaussianPDFReal_eq hn hσ hτ 0 (-ψ) (sampleMean x)]; ac_rfl
  rw [relBeliefRatio_apply, hcond_eq, hm_eq, hfold_post, hfold_prior,
    div_eq_div_iff (by positivity) (by positivity)]
  calc (1 / 2 : ℝ) * (f ψ x + f (-ψ) x) * (2 * gaussianPDFReal 0 v₀ ψ)
      = gaussianPDFReal 0 v₀ ψ * f ψ x + gaussianPDFReal 0 v₀ ψ * f (-ψ) x := by ring
    _ = normalSampleResidConst n σ₀ x * gaussianPDFReal 0 vm (sampleMean x) *
          (gaussianPDFReal mp vp ψ + gaussianPDFReal mp vp (-ψ)) := by
        rw [hnum_plus, hnum_minus, mul_add]
    _ = (gaussianPDFReal mp vp ψ + gaussianPDFReal mp vp (-ψ)) *
          (normalSampleResidConst n σ₀ x * gaussianPDFReal 0 vm (sampleMean x)) := by ring

end Example6NormalNormal

end Papers.arxiv_2406_05843
