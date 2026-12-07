module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flora C. Shi, Stephen Bates, Martin J.
   Wainwright, "Sharp Results for Hypothesis Testing with Risk-Sensitive Agents",
   arXiv:2412.16452 (v1), https://arxiv.org/abs/2412.16452. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16452.PriorElicitationAndFDR

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.FieldSimp

/-!
# Staircase Sharpness with a Mixture of Agents

This module formalizes Section 3.3 and Appendix A.4 of Shi, Bates, and Wainwright
(`arXiv:2412.16452v1`),
establishing that for any `K` thresholds, there exists a `K`-component mixture of agent types
whose exact mixture Bayes FDR equals the known-`β` upper bound `Ψ(τ)` at the first threshold and
stays within `ε` of `Ψ(τ)` at the remaining `K - 1` thresholds.

## Main declarations

* `Papers.arxiv_2412_16452.agentOptInIndicator`: binary indicator `I(q₀; τ)` tracking whether
  an agent with prior null probability `q₀` opts in at threshold `τ`.
* `Papers.arxiv_2412_16452.agentFDR`: single-agent Bayes FDR `fdr(q₀; τ)`.
* `Papers.arxiv_2412_16452.mixtureAgentFDR`: opt-in weighted Bayes FDR `\overline{FDR}(τ)` over
  a `K`-type mixture of agents.
* `Papers.arxiv_2412_16452.simplePsi`: simple-versus-simple known-`β` upper bound `Ψ(τ)`.
* `Papers.arxiv_2412_16452.worstCasePriorNull`: worst-case opt-in prior null probability
  `q₀^i` at threshold `τ`.
* `Papers.arxiv_2412_16452.mixtureAgentFDR_le_simplePsi`,
  `Papers.arxiv_2412_16452.optsIn_mixturePrior_dirac_iff`,
  `Papers.arxiv_2412_16452.worstCasePriorNull_mono`,
  `Papers.arxiv_2412_16452.agentFDR_worstCasePriorNull_eq_simplePsi`: structural lemmas for the
  mixture FDR bound, opt-in threshold characterization, and monotonicity.
* `Papers.arxiv_2412_16452.thmStaircase`, `Papers.arxiv_2412_16452.thmStaircase_strictMono`:
  Staircase Sharpness Theorem.

## Source correspondence

* `main.tex:1175-1239`:
  `agentOptInIndicator`, `agentFDR`, `mixtureAgentFDR`, `simplePsi`,
  `mixtureAgentFDR_le_simplePsi`.
* `main.tex:1248-1262`: `thmStaircase`,
  `thmStaircase_strictMono`.
* `main.tex:2347-2487`: `worstCasePriorNull`,
  `optsIn_mixturePrior_dirac_iff`, `worstCasePriorNull_mono`,
  `agentFDR_worstCasePriorNull_eq_simplePsi`, and the recursive weight construction in
  `thmStaircase`.

## Formalization Notes

Theorem 2 requires the ideal-agent participation hypothesis
`hideal : denyUtilityLoss U W₀ C ≤ approvalProb P X θ₁ (τ ⟨0, hK⟩) *`
`pointwiseUtilityGain P U W₀ C R θ₁` at the smallest threshold so that the worst-case prior null
probabilities lie in `[0, 1]`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2412_16452

universe u v

/-! ### Mixture-of-agents definitions and basic properties -/

/-- Binary opt-in indicator for a simple-versus-simple agent with prior null probability `q₀` at
threshold `τ`: equals `1` if the agent opts in and `0` otherwise. -/
def agentOptInIndicator {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (θ₀ θ₁ : Θ) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ) (q₀ τ : ℝ) : ℝ := by
  classical
  exact if OptsIn P (mixturePrior q₀ (Measure.dirac θ₀) (Measure.dirac θ₁)) U W₀ C X R τ then
    (1 : ℝ)
  else 0

theorem agentOptInIndicator_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (θ₀ θ₁ : Θ) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ) (q₀ τ : ℝ)
    [d : Decidable
      (OptsIn P (mixturePrior q₀ (Measure.dirac θ₀) (Measure.dirac θ₁)) U W₀ C X R τ)] :
    agentOptInIndicator P θ₀ θ₁ U W₀ C X R q₀ τ =
      if OptsIn P (mixturePrior q₀ (Measure.dirac θ₀) (Measure.dirac θ₁)) U W₀ C X R τ then
        (1 : ℝ)
      else 0 := by
  dsimp [agentOptInIndicator]
  congr 1

theorem agentOptInIndicator_nonneg {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (θ₀ θ₁ : Θ) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ)
    (q₀ τ : ℝ) :
    0 ≤ agentOptInIndicator P θ₀ θ₁ U W₀ C X R q₀ τ := by
  classical
  rw [agentOptInIndicator_def]
  split_ifs <;> norm_num

theorem agentOptInIndicator_le_one {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (θ₀ θ₁ : Θ) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ)
    (q₀ τ : ℝ) :
    agentOptInIndicator P θ₀ θ₁ U W₀ C X R q₀ τ ≤ 1 := by
  classical
  rw [agentOptInIndicator_def]
  split_ifs <;> norm_num

@[simp]
theorem agentOptInIndicator_eq_one_iff {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {P : Kernel Θ Ω} {θ₀ θ₁ : Θ} {U : ℝ → ℝ} {W₀ C : ℝ} {X R : Ω → ℝ}
    {q₀ τ : ℝ} :
    agentOptInIndicator P θ₀ θ₁ U W₀ C X R q₀ τ = 1 ↔
      OptsIn P (mixturePrior q₀ (Measure.dirac θ₀) (Measure.dirac θ₁)) U W₀ C X R τ := by
  classical
  rw [agentOptInIndicator_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

@[simp]
theorem agentOptInIndicator_eq_zero_iff {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {P : Kernel Θ Ω} {θ₀ θ₁ : Θ} {U : ℝ → ℝ} {W₀ C : ℝ} {X R : Ω → ℝ}
    {q₀ τ : ℝ} :
    agentOptInIndicator P θ₀ θ₁ U W₀ C X R q₀ τ = 0 ↔
      ¬ OptsIn P (mixturePrior q₀ (Measure.dirac θ₀) (Measure.dirac θ₁)) U W₀ C X R τ := by
  classical
  rw [agentOptInIndicator_def]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Bayes FDR induced by an agent with simple-versus-simple mixture prior
`q₀ δ_{θ₀} + (1 - q₀) δ_{θ₁}` at threshold `τ`. -/
def agentFDR {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (θ₀ θ₁ : Θ) (X : Ω → ℝ) (q₀ τ : ℝ) : ℝ :=
  bayesFDR H P (mixturePrior q₀ (Measure.dirac θ₀) (Measure.dirac θ₁)) X τ

theorem agentFDR_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (θ₀ θ₁ : Θ) (X : Ω → ℝ) (q₀ τ : ℝ) :
    agentFDR H P θ₀ θ₁ X q₀ τ =
      bayesFDR H P (mixturePrior q₀ (Measure.dirac θ₀) (Measure.dirac θ₁)) X τ := by rfl

theorem agentFDR_nonneg {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (θ₀ θ₁ : Θ) (X : Ω → ℝ) (q₀ τ : ℝ) :
    0 ≤ agentFDR H P θ₀ θ₁ X q₀ τ := by
  rw [agentFDR_def]
  exact bayesFDR_nonneg H P _ X τ

theorem agentFDR_le_one {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (θ₀ θ₁ : Θ) (X : Ω → ℝ) (q₀ τ : ℝ) :
    agentFDR H P θ₀ θ₁ X q₀ τ ≤ 1 := by
  rw [agentFDR_def]
  exact bayesFDR_le_one H P _ X τ

/-- Rational Bayes FDR curve formula for `agentFDR` under simple-versus-simple hypotheses. -/
theorem agentFDR_eq_fdrCurve {Θ : Type u} [MeasurableSpace Θ]
    {Ω : Type v} [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω)
    [IsMarkovKernel P] {θ₀ θ₁ : Θ} (h₀ : H.nullSet = {θ₀}) (h₁ : H.altSet = {θ₁})
    {X : Ω → ℝ} (hX : Measurable X) {q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 1) (τ : ℝ) :
    agentFDR H P θ₀ θ₁ X q₀ τ =
      fdrCurve (approvalProb P X θ₀ τ) (approvalProb P X θ₁ τ) q₀ := by
  let instSing : MeasurableSingletonClass Θ := H.measurableSingletonClass_of_singletons h₀ h₁
  have hQ₀ : (Measure.dirac θ₀) H.nullSet = 1 := by simp [h₀]
  have hQ₁ : (Measure.dirac θ₁) H.altSet = 1 := by simp [h₁]
  rw [agentFDR_def,
    bayesFDR_mixturePrior_eq_fdrCurve H P hq₀ (Measure.dirac θ₀) (Measure.dirac θ₁) hQ₀ hQ₁ hX τ,
    @compositeApprovalProb_dirac Θ _ instSing, @compositeApprovalProb_dirac Θ _ instSing]

/-- Opt-in weighted Bayes FDR across a finite mixture of agent types with prior null probabilities
`q₀` and mixture proportions `π`, defined as `0` when the total opt-in weight vanishes. -/
def mixtureAgentFDR {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ)
    (θ₀ θ₁ : Θ) {K : ℕ} (q₀ π : Fin K → ℝ) (τ : ℝ) : ℝ :=
  let denom := ∑ i : Fin K, π i * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ i) τ
  if denom = 0 then 0
  else ∑ i : Fin K,
    (π i * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ i) τ / denom) *
      agentFDR H P θ₀ θ₁ X (q₀ i) τ

theorem mixtureAgentFDR_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ)
    (θ₀ θ₁ : Θ) {K : ℕ} (q₀ π : Fin K → ℝ) (τ : ℝ) :
    mixtureAgentFDR H P U W₀ C X R θ₀ θ₁ q₀ π τ =
      let denom := ∑ i : Fin K, π i * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ i) τ
      if denom = 0 then 0
      else ∑ i : Fin K,
        (π i * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ i) τ / denom) *
          agentFDR H P θ₀ θ₁ X (q₀ i) τ := by rfl

theorem mixtureAgentFDR_of_denom_eq_zero {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ)
    (X R : Ω → ℝ) (θ₀ θ₁ : Θ) {K : ℕ} {q₀ π : Fin K → ℝ} {τ : ℝ}
    (hdenom : (∑ i : Fin K, π i * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ i) τ) = 0) :
    mixtureAgentFDR H P U W₀ C X R θ₀ θ₁ q₀ π τ = 0 := by
  rw [mixtureAgentFDR_def H P U W₀ C X R θ₀ θ₁ q₀ π τ]
  simp [hdenom]

theorem mixtureAgentFDR_eq_sum_div {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ)
    (X R : Ω → ℝ) (θ₀ θ₁ : Θ) {K : ℕ} {q₀ π : Fin K → ℝ} {τ : ℝ}
    (hdenom : (∑ i : Fin K, π i * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ i) τ) ≠ 0) :
    mixtureAgentFDR H P U W₀ C X R θ₀ θ₁ q₀ π τ =
      (∑ i : Fin K,
        π i * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ i) τ * agentFDR H P θ₀ θ₁ X (q₀ i) τ) /
        (∑ i : Fin K, π i * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ i) τ) := by
  rw [mixtureAgentFDR_def H P U W₀ C X R θ₀ θ₁ q₀ π τ]
  dsimp
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdenom), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem mixtureAgentFDR_nonneg {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ)
    (θ₀ θ₁ : Θ) {K : ℕ} (q₀ : Fin K → ℝ) {π : Fin K → ℝ} (hπ : ∀ i : Fin K, 0 ≤ π i)
    (τ : ℝ) :
    0 ≤ mixtureAgentFDR H P U W₀ C X R θ₀ θ₁ q₀ π τ := by
  by_cases hdenom : (∑ i : Fin K, π i * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ i) τ) = 0
  · rw [mixtureAgentFDR_of_denom_eq_zero H P U W₀ C X R θ₀ θ₁ hdenom]
  · rw [mixtureAgentFDR_eq_sum_div H P U W₀ C X R θ₀ θ₁ hdenom]
    refine div_nonneg ?_ ?_
    · refine Finset.sum_nonneg fun i _ ↦ ?_
      exact mul_nonneg
        (mul_nonneg (hπ i) (agentOptInIndicator_nonneg P θ₀ θ₁ U W₀ C X R (q₀ i) τ))
        (agentFDR_nonneg H P θ₀ θ₁ X (q₀ i) τ)
    · refine Finset.sum_nonneg fun i _ ↦ ?_
      exact mul_nonneg (hπ i) (agentOptInIndicator_nonneg P θ₀ θ₁ U W₀ C X R (q₀ i) τ)

/-- Simple-versus-simple known-`β` Bayes FDR upper-bound function `Ψ(τ)`. -/
def simplePsi {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ) (θ₀ θ₁ : Θ) (τ : ℝ) : ℝ :=
  knownBetaBound (approvalProb P X θ₀ τ) (approvalProb P X θ₁ τ)
    (pointwiseUtilityGain P U W₀ C R θ₀) (pointwiseUtilityGain P U W₀ C R θ₁)
    (denyUtilityLoss U W₀ C)

theorem simplePsi_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ) (θ₀ θ₁ : Θ) (τ : ℝ) :
    simplePsi P U W₀ C X R θ₀ θ₁ τ =
      knownBetaBound (approvalProb P X θ₀ τ) (approvalProb P X θ₁ τ)
        (pointwiseUtilityGain P U W₀ C R θ₀) (pointwiseUtilityGain P U W₀ C R θ₁)
        (denyUtilityLoss U W₀ C) := by rfl

theorem simplePsi_nonneg {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {P : Kernel Θ Ω} {U : ℝ → ℝ} {W₀ C : ℝ} {X R : Ω → ℝ} {θ₀ θ₁ : Θ} {τ : ℝ}
    (hΔle : pointwiseUtilityGain P U W₀ C R θ₀ ≤ pointwiseUtilityGain P U W₀ C R θ₁)
    (hΔdeny : 0 ≤ denyUtilityLoss U W₀ C)
    (hpow : approvalProb P X θ₀ τ < approvalProb P X θ₁ τ)
    (hideal : denyUtilityLoss U W₀ C ≤
      approvalProb P X θ₁ τ * pointwiseUtilityGain P U W₀ C R θ₁) :
    0 ≤ simplePsi P U W₀ C X R θ₀ θ₁ τ := by
  rw [simplePsi_def, knownBetaBound_def]
  have hβ₀ : 0 ≤ approvalProb P X θ₀ τ := approvalProb_nonneg P X θ₀ τ
  have hβ₁ : 0 ≤ approvalProb P X θ₁ τ := le_of_lt (lt_of_le_of_lt hβ₀ hpow)
  have hden : 0 ≤ (approvalProb P X θ₁ τ - approvalProb P X θ₀ τ) * denyUtilityLoss U W₀ C +
      approvalProb P X θ₀ τ * approvalProb P X θ₁ τ *
        (pointwiseUtilityGain P U W₀ C R θ₁ - pointwiseUtilityGain P U W₀ C R θ₀) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_lt hpow)) hΔdeny)
      (mul_nonneg (mul_nonneg hβ₀ hβ₁) (sub_nonneg.mpr hΔle))
  exact mul_nonneg hβ₀ (div_nonneg (sub_nonneg.mpr hideal) hden)

/-- Worst-case prior null probability `q₀^*` making an agent indifferent to opting in at
threshold `τ`. -/
def worstCasePriorNull {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ) (θ₀ θ₁ : Θ) (τ : ℝ) : ℝ :=
  priorNullBound (approvalProb P X θ₀ τ) (approvalProb P X θ₁ τ)
    (pointwiseUtilityGain P U W₀ C R θ₀) (pointwiseUtilityGain P U W₀ C R θ₁)
    (denyUtilityLoss U W₀ C)

theorem worstCasePriorNull_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ) (θ₀ θ₁ : Θ) (τ : ℝ) :
    worstCasePriorNull P U W₀ C X R θ₀ θ₁ τ =
      priorNullBound (approvalProb P X θ₀ τ) (approvalProb P X θ₁ τ)
        (pointwiseUtilityGain P U W₀ C R θ₀) (pointwiseUtilityGain P U W₀ C R θ₁)
        (denyUtilityLoss U W₀ C) := by rfl

theorem worstCasePriorNull_mem_Icc {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    {θ₀ θ₁ : Θ} (h₀ : H.nullSet = {θ₀}) (h₁ : H.altSet = {θ₁})
    {X R : Ω → ℝ} (hR : Measurable R) (hStoch : IsStochasticallyMonotoneReward H P R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    {τ : ℝ} (hpow : approvalProb P X θ₀ τ < approvalProb P X θ₁ τ)
    (hΔ₁_pos : 0 < pointwiseUtilityGain P U W₀ C R θ₁)
    (hideal : denyUtilityLoss U W₀ C ≤
      approvalProb P X θ₁ τ * pointwiseUtilityGain P U W₀ C R θ₁)
    (hnondeg : approvalProb P X θ₀ τ * pointwiseUtilityGain P U W₀ C R θ₀ ≤
      denyUtilityLoss U W₀ C) :
    worstCasePriorNull P U W₀ C X R θ₀ θ₁ τ ∈ Icc (0 : ℝ) 1 := by
  have hθ₀ : θ₀ ∈ H.nullSet := by simp [h₀]
  have hθ₁ : θ₁ ∈ H.altSet := by simp [h₁]
  have hΔle := hStoch.pointwiseUtilityGain_le hR hU hR_nn hint hθ₀ hθ₁
  have hsub_pos := altGain_mul_sub_nullGain_pos (approvalProb_nonneg P X θ₀ τ) hpow hΔle hΔ₁_pos
  rw [worstCasePriorNull_def]
  exact priorNullBound_mem_Icc hsub_pos hideal hnondeg

/-! ### Core structural lemmas for mixture FDR and worst-case priors -/

private lemma integrable_compProd_dirac {Θ : Type u} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {Ω : Type v} [MeasurableSpace Ω] {P : Kernel Θ Ω}
    [IsMarkovKernel P] {R : Ω → ℝ} (hR : Measurable R) {U : ℝ → ℝ} {W₀ C : ℝ}
    (hU : MonotoneOn U (Ici (W₀ - C))) (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ)) (θ : Θ) :
    Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Measure.dirac θ ⊗ₘ P) := by
  let Uext : ℝ → ℝ := fun w ↦ if w < W₀ - C then U (W₀ - C) else U w
  have hUext_mono : Monotone Uext := by
    intro a b hab
    dsimp [Uext]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact hU (le_rfl : W₀ - C ∈ Ici (W₀ - C)) (not_lt.mp hb) (not_lt.mp hb)
    · linarith
    · exact hU (not_lt.mp ha) (not_lt.mp hb) hab
  have hm : MeasurableSet {z : Θ × Ω | 0 ≤ R z.2} :=
    measurableSet_le measurable_const (hR.comp measurable_snd)
  have hR_nn_prod : ∀ᵐ z ∂(Measure.dirac θ ⊗ₘ P), 0 ≤ R z.2 :=
    Measure.ae_compProd_of_ae_ae hm (Filter.Eventually.of_forall hR_nn)
  have hae : (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) =ᵐ[Measure.dirac θ ⊗ₘ P]
      fun z ↦ Uext (W₀ + R z.2 - C) := by
    filter_upwards [hR_nn_prod] with z hz
    have hge : ¬ (W₀ + R z.2 - C < W₀ - C) := by linarith
    dsimp [Uext]
    simp [hge]
  have haesm : AEStronglyMeasurable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C))
      (Measure.dirac θ ⊗ₘ P) := by
    have hm_ext : Measurable (fun z : Θ × Ω ↦ Uext (W₀ + R z.2 - C)) :=
      hUext_mono.measurable.comp
        ((measurable_const.add (hR.comp measurable_snd)).sub measurable_const)
    exact hm_ext.aestronglyMeasurable.congr hae.symm
  rw [Measure.integrable_compProd_iff haesm]
  exact ⟨Filter.Eventually.of_forall hint, integrable_dirac (by simp)⟩

/-- Convex-combination bound showing that the mixture Bayes FDR at any threshold never exceeds
`simplePsi`. -/
theorem mixtureAgentFDR_le_simplePsi {Θ : Type u} [MeasurableSpace Θ]
    {Ω : Type v} [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω}
    [IsMarkovKernel P] {θ₀ θ₁ : Θ} (h₀ : H.nullSet = {θ₀}) (h₁ : H.altSet = {θ₁})
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hStoch : IsStochasticallyMonotoneReward H P R) (hIndep : HasCondIndepEvidenceReward P X R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    {K : ℕ} (q₀ π : Fin K → ℝ) (hq₀ : ∀ i : Fin K, q₀ i ∈ Icc (0 : ℝ) 1)
    (hπ : ∀ i : Fin K, 0 ≤ π i) (τ : ℝ)
    (hpow : approvalProb P X θ₀ τ < approvalProb P X θ₁ τ)
    (hΔ₁_pos : 0 < pointwiseUtilityGain P U W₀ C R θ₁)
    (hnondeg : approvalProb P X θ₀ τ * pointwiseUtilityGain P U W₀ C R θ₀ ≤
      denyUtilityLoss U W₀ C)
    (hideal : denyUtilityLoss U W₀ C ≤
      approvalProb P X θ₁ τ * pointwiseUtilityGain P U W₀ C R θ₁) :
    mixtureAgentFDR H P U W₀ C X R θ₀ θ₁ q₀ π τ ≤ simplePsi P U W₀ C X R θ₀ θ₁ τ := by
  let instSing : MeasurableSingletonClass Θ := H.measurableSingletonClass_of_singletons h₀ h₁
  have hθ₀ : θ₀ ∈ H.nullSet := by simp [h₀]
  have hθ₁ : θ₁ ∈ H.altSet := by simp [h₁]
  have hΔle := hStoch.pointwiseUtilityGain_le hR hU hR_nn hint hθ₀ hθ₁
  have hΔ₀_nn := pointwiseUtilityGain_nonneg P hU θ₀ (hR_nn θ₀) (hint θ₀)
  have hΔdeny_nn : 0 ≤ denyUtilityLoss U W₀ C :=
    le_trans (mul_nonneg (approvalProb_nonneg P X θ₀ τ) hΔ₀_nn) hnondeg
  have hpsi_nn : 0 ≤ simplePsi P U W₀ C X R θ₀ θ₁ τ :=
    simplePsi_nonneg hΔle hΔdeny_nn hpow hideal
  by_cases hdenom : (∑ i : Fin K, π i * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ i) τ) = 0
  · rw [mixtureAgentFDR_of_denom_eq_zero H P U W₀ C X R θ₀ θ₁ hdenom]
    exact hpsi_nn
  · have hQ₀ : (Measure.dirac θ₀) H.nullSet = 1 := by simp [h₀]
    have hQ₁ : (Measure.dirac θ₁) H.altSet = 1 := by simp [h₁]
    have hint₀ := @integrable_compProd_dirac Θ _ instSing _ _ P _ R hR U W₀ C hU hR_nn hint θ₀
    have hint₁ := @integrable_compProd_dirac Θ _ instSing _ _ P _ R hR U W₀ C hU hR_nn hint θ₁
    have hcov₀ := @hasUncorrelatedRegimeGain_dirac Θ _ instSing _ _ P U W₀ C X R θ₀ τ
    have hcov₁ := @hasUncorrelatedRegimeGain_dirac Θ _ instSing _ _ P U W₀ C X R θ₁ τ
    have hβ₀_eq := @compositeApprovalProb_dirac Θ _ instSing _ _ P X θ₀ τ
    have hβ₁_eq := @compositeApprovalProb_dirac Θ _ instSing _ _ P X θ₁ τ
    have hΔ₀_eq := @compositeUtilityGain_dirac Θ _ instSing _ _ P U W₀ C R θ₀
    have hΔ₁_eq := @compositeUtilityGain_dirac Θ _ instSing _ _ P U W₀ C R θ₁
    have hdenom_pos :
        0 < ∑ i : Fin K, π i * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ i) τ := by
      refine lt_of_le_of_ne ?_ (Ne.symm hdenom)
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hπ i) (agentOptInIndicator_nonneg P θ₀ θ₁ U W₀ C X R (q₀ i) τ)
    rw [mixtureAgentFDR_eq_sum_div H P U W₀ C X R θ₀ θ₁ hdenom, div_le_iff₀ hdenom_pos,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hopt : OptsIn P (mixturePrior (q₀ i) (Measure.dirac θ₀) (Measure.dirac θ₁))
        U W₀ C X R τ
    · have hind : agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ i) τ = 1 :=
        agentOptInIndicator_eq_one_iff.mpr hopt
      have hbound := thmBound_upper hQ₀ hQ₁ hX hR hStoch hIndep hU τ hR_nn hint hint₀ hint₁
        hcov₀ hcov₁ (by simpa [hβ₀_eq, hβ₁_eq] using hpow)
        (by simpa [hΔ₁_eq] using hΔ₁_pos)
        (by simpa [hβ₀_eq, hΔ₀_eq] using hnondeg)
        (hq₀ i) hopt
      rw [hβ₀_eq, hβ₁_eq, hΔ₀_eq, hΔ₁_eq, ← agentFDR_def, ← simplePsi_def] at hbound
      rw [hind, mul_one, mul_comm (simplePsi P U W₀ C X R θ₀ θ₁ τ)]
      exact mul_le_mul_of_nonneg_left hbound (hπ i)
    · have hind : agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ i) τ = 0 :=
        agentOptInIndicator_eq_zero_iff.mpr hopt
      simp [hind]

/-- Opt-in characterization for a simple-versus-simple agent: an agent with prior null
probability `q₀ ∈ [0, 1]` opts in at threshold `τ` iff `q₀ ≤ worstCasePriorNull ... τ`. -/
theorem optsIn_mixturePrior_dirac_iff {Θ : Type u} [MeasurableSpace Θ]
    {Ω : Type v} [MeasurableSpace Ω] {H : HypothesisPartition Θ}
    {P : Kernel Θ Ω} [IsMarkovKernel P] {θ₀ θ₁ : Θ} (h₀ : H.nullSet = {θ₀})
    (h₁ : H.altSet = {θ₁}) {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hStoch : IsStochasticallyMonotoneReward H P R) (hIndep : HasCondIndepEvidenceReward P X R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    {q₀ : ℝ} (hq₀ : q₀ ∈ Icc (0 : ℝ) 1) (τ : ℝ)
    (hpow : approvalProb P X θ₀ τ < approvalProb P X θ₁ τ)
    (hΔ₁_pos : 0 < pointwiseUtilityGain P U W₀ C R θ₁) :
    OptsIn P (mixturePrior q₀ (Measure.dirac θ₀) (Measure.dirac θ₁)) U W₀ C X R τ ↔
      q₀ ≤ worstCasePriorNull P U W₀ C X R θ₀ θ₁ τ := by
  let instSing : MeasurableSingletonClass Θ := H.measurableSingletonClass_of_singletons h₀ h₁
  have hθ₀ : θ₀ ∈ H.nullSet := by simp [h₀]
  have hθ₁ : θ₁ ∈ H.altSet := by simp [h₁]
  have hΔle := hStoch.pointwiseUtilityGain_le hR hU hR_nn hint hθ₀ hθ₁
  have hsub_pos := altGain_mul_sub_nullGain_pos (approvalProb_nonneg P X θ₀ τ) hpow hΔle hΔ₁_pos
  have hint₀ := @integrable_compProd_dirac Θ _ instSing _ _ P _ R hR U W₀ C hU hR_nn hint θ₀
  have hint₁ := @integrable_compProd_dirac Θ _ instSing _ _ P _ R hR U W₀ C hU hR_nn hint θ₁
  have hcov₀ := @hasUncorrelatedRegimeGain_dirac Θ _ instSing _ _ P U W₀ C X R θ₀ τ
  have hcov₁ := @hasUncorrelatedRegimeGain_dirac Θ _ instSing _ _ P U W₀ C X R θ₁ τ
  have hβ₀_eq := @compositeApprovalProb_dirac Θ _ instSing _ _ P X θ₀ τ
  have hβ₁_eq := @compositeApprovalProb_dirac Θ _ instSing _ _ P X θ₁ τ
  have hΔ₀_eq := @compositeUtilityGain_dirac Θ _ instSing _ _ P U W₀ C R θ₀
  have hΔ₁_eq := @compositeUtilityGain_dirac Θ _ instSing _ _ P U W₀ C R θ₁
  have hexp := expectedOptInUtility_mixturePrior_of_uncorrelated hq₀ (Measure.dirac θ₀)
    (Measure.dirac θ₁) hX hR hIndep hU τ hR_nn hint₀ hint₁ hcov₀ hcov₁
  rw [hβ₀_eq, hβ₁_eq, hΔ₀_eq, hΔ₁_eq] at hexp
  rw [optsIn_iff, hexp, optInLinearFun_def, worstCasePriorNull_def, priorNullBound_def,
    le_div_iff₀ hsub_pos, denyUtilityLoss_def]
  constructor <;> intro h <;> linarith

/-- Monotonicity of `worstCasePriorNull` in the approval threshold `τ`. -/
theorem worstCasePriorNull_mono {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P] {θ₀ θ₁ : Θ}
    (h₀ : H.nullSet = {θ₀}) (h₁ : H.altSet = {θ₁}) {X R : Ω → ℝ} (hR : Measurable R)
    (hStoch : IsStochasticallyMonotoneReward H P R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (hpow₁ : approvalProb P X θ₀ τ₁ < approvalProb P X θ₁ τ₁)
    (hpow₂ : approvalProb P X θ₀ τ₂ < approvalProb P X θ₁ τ₂)
    (hΔ₁_pos : 0 < pointwiseUtilityGain P U W₀ C R θ₁)
    (hideal₁ : denyUtilityLoss U W₀ C ≤
      approvalProb P X θ₁ τ₁ * pointwiseUtilityGain P U W₀ C R θ₁)
    (hnondeg₂ : approvalProb P X θ₀ τ₂ * pointwiseUtilityGain P U W₀ C R θ₀ ≤
      denyUtilityLoss U W₀ C) :
    worstCasePriorNull P U W₀ C X R θ₀ θ₁ τ₁ ≤ worstCasePriorNull P U W₀ C X R θ₀ θ₁ τ₂ := by
  have hθ₀ : θ₀ ∈ H.nullSet := by simp [h₀]
  have hθ₁ : θ₁ ∈ H.altSet := by simp [h₁]
  have hΔ₀_nn := pointwiseUtilityGain_nonneg P hU θ₀ (hR_nn θ₀) (hint θ₀)
  have hΔle := hStoch.pointwiseUtilityGain_le hR hU hR_nn hint hθ₀ hθ₁
  have hsub₁ := altGain_mul_sub_nullGain_pos (approvalProb_nonneg P X θ₀ τ₁) hpow₁ hΔle hΔ₁_pos
  have hsub₂ := altGain_mul_sub_nullGain_pos (approvalProb_nonneg P X θ₀ τ₂) hpow₂ hΔle hΔ₁_pos
  rw [worstCasePriorNull_def, worstCasePriorNull_def]
  exact priorNullBound_mono (approvalProb_nonneg P X θ₀ τ₁) (approvalProb_mono P X θ₀ hτ)
    (approvalProb_mono P X θ₁ hτ) hΔ₀_nn le_rfl (le_of_lt hΔ₁_pos) le_rfl hsub₁ hsub₂ hideal₁
    hnondeg₂

/-- Exact equality `agentFDR ... (worstCasePriorNull ... τ) τ = simplePsi ... τ` when the
worst-case prior null probability lies in `[0, 1]`. -/
theorem agentFDR_worstCasePriorNull_eq_simplePsi {Θ : Type u} [MeasurableSpace Θ]
    {Ω : Type v} [MeasurableSpace Ω] {H : HypothesisPartition Θ}
    {P : Kernel Θ Ω} [IsMarkovKernel P] {θ₀ θ₁ : Θ} (h₀ : H.nullSet = {θ₀})
    (h₁ : H.altSet = {θ₁}) {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hStoch : IsStochasticallyMonotoneReward H P R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ)) (τ : ℝ)
    (hpow : approvalProb P X θ₀ τ < approvalProb P X θ₁ τ)
    (hΔ₁_pos : 0 < pointwiseUtilityGain P U W₀ C R θ₁)
    (hideal : denyUtilityLoss U W₀ C ≤
      approvalProb P X θ₁ τ * pointwiseUtilityGain P U W₀ C R θ₁)
    (hnondeg : approvalProb P X θ₀ τ * pointwiseUtilityGain P U W₀ C R θ₀ ≤
      denyUtilityLoss U W₀ C) :
    agentFDR H P θ₀ θ₁ X (worstCasePriorNull P U W₀ C X R θ₀ θ₁ τ) τ =
      simplePsi P U W₀ C X R θ₀ θ₁ τ := by
  have hθ₀ : θ₀ ∈ H.nullSet := by simp [h₀]
  have hθ₁ : θ₁ ∈ H.altSet := by simp [h₁]
  have hΔle := hStoch.pointwiseUtilityGain_le hR hU hR_nn hint hθ₀ hθ₁
  have hsub_pos := altGain_mul_sub_nullGain_pos (approvalProb_nonneg P X θ₀ τ) hpow hΔle hΔ₁_pos
  have hq_mem := worstCasePriorNull_mem_Icc h₀ h₁ hR hStoch hU hR_nn hint hpow hΔ₁_pos hideal
    hnondeg
  rw [agentFDR_eq_fdrCurve H P h₀ h₁ hX hq_mem τ, worstCasePriorNull_def, simplePsi_def,
    fdrCurve_priorNullBound (ne_of_gt hsub_pos)]

/-! ### Staircase sharpness theorem -/

/-- Recursive pair `(w n, ∑ j ≤ n, w j)` producing unnormalized agent-type weights. -/
private def staircaseWeightPair (ψ : ℕ → ℝ) (ε : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | n + 1 =>
    let prev := (staircaseWeightPair ψ ε n).2
    let wn := if ψ (n + 1) ≤ ε then 1 else prev * ((ψ (n + 1) - ε) / ε)
    (wn, prev + wn)

private lemma staircaseWeightPair_pos (ψ : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    0 < (staircaseWeightPair ψ ε n).1 ∧ 0 < (staircaseWeightPair ψ ε n).2 := by
  induction n with
  | zero => simp [staircaseWeightPair]
  | succ n ih =>
    dsimp [staircaseWeightPair]
    split_ifs with hle
    · refine ⟨zero_lt_one, add_pos ih.2 zero_lt_one⟩
    · have hlt : ε < ψ (n + 1) := not_le.mp hle
      have hwn : 0 < (staircaseWeightPair ψ ε n).2 * ((ψ (n + 1) - ε) / ε) :=
        mul_pos ih.2 (div_pos (sub_pos.mpr hlt) hε)
      exact ⟨hwn, add_pos ih.2 hwn⟩

private lemma staircaseWeightPair_snd_eq_sum (ψ : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    (staircaseWeightPair ψ ε n).2 =
      ∑ m ∈ Finset.range (n + 1), (staircaseWeightPair ψ ε m).1 := by
  induction n with
  | zero => simp [staircaseWeightPair]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

private lemma sum_filter_lt_eq_sum_range {K : ℕ} (f : ℕ → ℝ) (i : Fin K) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < i), f j.val) =
      ∑ m ∈ Finset.range i.val, f m := by
  refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro m hm
    have hm_lt : m < i.val := Finset.mem_range.mp hm
    exact ⟨⟨m, lt_trans hm_lt i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩, rfl⟩
  · intro _ _; rfl

private lemma sum_filter_le_eq_sum_range {K : ℕ} (f : ℕ → ℝ) (i : Fin K) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ i), f j.val) =
      ∑ m ∈ Finset.range (i.val + 1), f m := by
  refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro m hm
    have hm_le : m ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact ⟨⟨m, lt_of_le_of_lt hm_le i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_le⟩,
      rfl⟩
  · intro _ _; rfl

/-- Staircase sharpness for simple-versus-simple hypothesis tests (`H.nullSet = {θ₀}`,
`H.altSet = {θ₁}`): given measurable `X`, `R`, stochastic monotonicity `hStoch`, conditional
independence `hIndep`, `MonotoneOn U (Ici (W₀ - C))`, `0 < denyUtilityLoss U W₀ C`, `0 ≤ R` a.e.,
integrability `hint`, `0 < pointwiseUtilityGain P U W₀ C R θ₁`, a non-decreasing sequence
`τ : Fin K → ℝ` (`0 < K`) with `approvalProb P X θ₀ (τ i) < approvalProb P X θ₁ (τ i)`,
`approvalProb P X θ₀ (τ i) * Δ₀ < denyUtilityLoss U W₀ C`, first-threshold ideal opt-in
`denyUtilityLoss U W₀ C ≤ approvalProb P X θ₁ (τ ⟨0, hK⟩) * Δ₁`, and `0 < ε`, there exist priors
and weights `q₀ π : Fin K → ℝ` in `[0, 1]` with `∑ i, π i = 1` matching
`simplePsi ... (τ ⟨0, hK⟩) = mixtureAgentFDR ... (τ ⟨0, hK⟩)` and
`simplePsi ... (τ i) ≤ mixtureAgentFDR ... (τ i) + ε` for `0 < i.val`. -/
theorem thmStaircase {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    {θ₀ θ₁ : Θ} (h₀ : H.nullSet = {θ₀}) (h₁ : H.altSet = {θ₁})
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hStoch : IsStochasticallyMonotoneReward H P R) (hIndep : HasCondIndepEvidenceReward P X R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    (hΔdeny_pos : 0 < denyUtilityLoss U W₀ C)
    (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    (hΔ₁_pos : 0 < pointwiseUtilityGain P U W₀ C R θ₁)
    {K : ℕ} (hK : 0 < K) (τ : Fin K → ℝ) (hτ_mono : Monotone τ)
    (hpow : ∀ i : Fin K, approvalProb P X θ₀ (τ i) < approvalProb P X θ₁ (τ i))
    (hnondeg : ∀ i : Fin K,
      approvalProb P X θ₀ (τ i) * pointwiseUtilityGain P U W₀ C R θ₀ < denyUtilityLoss U W₀ C)
    (hideal : denyUtilityLoss U W₀ C ≤
      approvalProb P X θ₁ (τ ⟨0, hK⟩) * pointwiseUtilityGain P U W₀ C R θ₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (q₀ π : Fin K → ℝ),
      (∀ i, q₀ i ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, π i ∈ Icc (0 : ℝ) 1) ∧
      (∑ i : Fin K, π i = 1) ∧
      simplePsi P U W₀ C X R θ₀ θ₁ (τ ⟨0, hK⟩) =
        mixtureAgentFDR H P U W₀ C X R θ₀ θ₁ q₀ π (τ ⟨0, hK⟩) ∧
      ∀ i : Fin K, 0 < i.val →
        simplePsi P U W₀ C X R θ₀ θ₁ (τ i) ≤
          mixtureAgentFDR H P U W₀ C X R θ₀ θ₁ q₀ π (τ i) + ε := by
  let i₀ : Fin K := ⟨0, hK⟩
  have hθ₀ : θ₀ ∈ H.nullSet := by simp [h₀]
  have hθ₁ : θ₁ ∈ H.altSet := by simp [h₁]
  have hΔle : pointwiseUtilityGain P U W₀ C R θ₀ ≤ pointwiseUtilityGain P U W₀ C R θ₁ :=
    hStoch.pointwiseUtilityGain_le hR hU hR_nn hint hθ₀ hθ₁
  have hideal_all : ∀ i : Fin K, denyUtilityLoss U W₀ C ≤
      approvalProb P X θ₁ (τ i) * pointwiseUtilityGain P U W₀ C R θ₁ := fun i ↦ by
    have hτ_le : τ i₀ ≤ τ i := hτ_mono (Fin.le_def.mpr (Nat.zero_le i.val))
    have hβ₁_le : approvalProb P X θ₁ (τ i₀) ≤ approvalProb P X θ₁ (τ i) :=
      approvalProb_mono P X θ₁ hτ_le
    exact le_trans hideal (mul_le_mul_of_nonneg_right hβ₁_le (le_of_lt hΔ₁_pos))
  let q₀ : Fin K → ℝ := fun i ↦ worstCasePriorNull P U W₀ C X R θ₀ θ₁ (τ i)
  have hq₀_mem : ∀ i : Fin K, q₀ i ∈ Icc (0 : ℝ) 1 := fun i ↦
    worstCasePriorNull_mem_Icc h₀ h₁ hR hStoch hU hR_nn hint (hpow i) hΔ₁_pos (hideal_all i)
      (le_of_lt (hnondeg i))
  have hq₀_mono : Monotone q₀ := fun i j hij ↦
    worstCasePriorNull_mono h₀ h₁ hR hStoch hU hR_nn hint (hτ_mono hij) (hpow i) (hpow j)
      hΔ₁_pos (hideal_all i) (le_of_lt (hnondeg j))
  let ψ : ℕ → ℝ := fun n ↦
    if hn : n < K then simplePsi P U W₀ C X R θ₀ θ₁ (τ ⟨n, hn⟩) else 0
  let w : ℕ → ℝ := fun n ↦ (staircaseWeightPair ψ ε n).1
  let Z : ℝ := ∑ k : Fin K, w k.val
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ (staircaseWeightPair_pos ψ hε n).1
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun k _ ↦ hw_pos k.val) ⟨i₀, Finset.mem_univ i₀⟩
  let π : Fin K → ℝ := fun i ↦ w i.val / Z
  have hπ_pos : ∀ i : Fin K, 0 < π i := fun i ↦ div_pos (hw_pos i.val) hZ_pos
  have hπ_sum : ∑ i : Fin K, π i = 1 := by
    simp only [π, ← Finset.sum_div]
    exact div_self (ne_of_gt hZ_pos)
  have hπ_mem : ∀ i : Fin K, π i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    refine ⟨le_of_lt (hπ_pos i), ?_⟩
    rw [← hπ_sum]
    exact Finset.single_le_sum (fun j _ ↦ le_of_lt (hπ_pos j)) (Finset.mem_univ i)
  have hopt_iff : ∀ j i : Fin K,
      agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i) = 1 ↔ q₀ j ≤ q₀ i := fun j i ↦ by
    rw [agentOptInIndicator_eq_one_iff]
    exact optsIn_mixturePrior_dirac_iff h₀ h₁ hX hR hStoch hIndep hU hR_nn hint (hq₀_mem j)
      (τ i) (hpow i) hΔ₁_pos
  have hind_le : ∀ {j i : Fin K}, j ≤ i →
      agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i) = 1 := fun {j i} hji ↦
    (hopt_iff j i).mpr (hq₀_mono hji)
  have hfdr_eq : ∀ i : Fin K,
      agentFDR H P θ₀ θ₁ X (q₀ i) (τ i) = simplePsi P U W₀ C X R θ₀ θ₁ (τ i) := fun i ↦
    agentFDR_worstCasePriorNull_eq_simplePsi h₀ h₁ hX hR hStoch hU hR_nn hint (τ i) (hpow i)
      hΔ₁_pos (hideal_all i) (le_of_lt (hnondeg i))
  have hdenom_ge : ∀ i : Fin K,
      (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ i), π j) ≤
        ∑ j : Fin K, π j * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i) := fun i ↦ by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hji
    · rw [hind_le hji, mul_one]
    · exact mul_nonneg (le_of_lt (hπ_pos j))
        (agentOptInIndicator_nonneg P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i))
  have hdenom_pos : ∀ i : Fin K,
      0 < ∑ j : Fin K, π j * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i) := fun i ↦ by
    have hterm : π i * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ i) (τ i) ≤
        ∑ j : Fin K, π j * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i) :=
      Finset.single_le_sum (fun j _ ↦
        mul_nonneg (le_of_lt (hπ_pos j))
          (agentOptInIndicator_nonneg P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i))) (Finset.mem_univ i)
    rw [hind_le le_rfl, mul_one] at hterm
    exact lt_of_lt_of_le (hπ_pos i) hterm
  refine ⟨q₀, π, hq₀_mem, hπ_mem, hπ_sum, ?_, ?_⟩
  · have hden_ne := ne_of_gt (hdenom_pos i₀)
    rw [mixtureAgentFDR_eq_sum_div H P U W₀ C X R θ₀ θ₁ hden_ne]
    symm
    rw [div_eq_iff hden_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hopt : OptsIn P (mixturePrior (q₀ j) (Measure.dirac θ₀) (Measure.dirac θ₁))
        U W₀ C X R (τ i₀)
    · have hind : agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i₀) = 1 :=
        agentOptInIndicator_eq_one_iff.mpr hopt
      have hle : q₀ j ≤ q₀ i₀ := (hopt_iff j i₀).mp hind
      have hge : q₀ i₀ ≤ q₀ j := hq₀_mono (Fin.le_def.mpr (Nat.zero_le j.val))
      have heq : q₀ j = q₀ i₀ := le_antisymm hle hge
      rw [hind, mul_one, heq, hfdr_eq i₀]
      ring
    · have hind : agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i₀) = 0 :=
        agentOptInIndicator_eq_zero_iff.mpr hopt
      simp [hind]
  · intro i hi_pos
    have hpsi_nn : 0 ≤ simplePsi P U W₀ C X R θ₀ θ₁ (τ i) :=
      simplePsi_nonneg hΔle (le_of_lt hΔdeny_pos) (hpow i) (hideal_all i)
    by_cases hpsi_le : simplePsi P U W₀ C X R θ₀ θ₁ (τ i) ≤ ε
    · have hfdr_nn :=
        mixtureAgentFDR_nonneg H P U W₀ C X R θ₀ θ₁ q₀ (fun j ↦ le_of_lt (hπ_pos j)) (τ i)
      linarith
    · have hpsi_gt : ε < simplePsi P U W₀ C X R θ₀ θ₁ (τ i) := not_le.mp hpsi_le
      have hden_pos_i := hdenom_pos i
      have hden_ne_i := ne_of_gt hden_pos_i
      rw [← sub_le_iff_le_add']
      rw [mixtureAgentFDR_eq_sum_div H P U W₀ C X R θ₀ θ₁ hden_ne_i]
      have hgap_eq :
          simplePsi P U W₀ C X R θ₀ θ₁ (τ i) -
            (∑ j : Fin K, π j * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i) *
              agentFDR H P θ₀ θ₁ X (q₀ j) (τ i)) /
              (∑ j : Fin K, π j * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i)) =
            (∑ j : Fin K, π j * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i) *
              (simplePsi P U W₀ C X R θ₀ θ₁ (τ i) - agentFDR H P θ₀ θ₁ X (q₀ j) (τ i))) /
              (∑ j : Fin K, π j * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i)) := by
        rw [eq_div_iff hden_ne_i, sub_mul, div_mul_cancel₀ _ hden_ne_i, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hgap_eq]
      have hnum_le :
          (∑ j : Fin K, π j * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i) *
            (simplePsi P U W₀ C X R θ₀ θ₁ (τ i) - agentFDR H P θ₀ θ₁ X (q₀ j) (τ i))) ≤
          (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < i), π j) *
            simplePsi P U W₀ C X R θ₀ θ₁ (τ i) := by
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with hlt
        · rw [hind_le (le_of_lt hlt), mul_one]
          exact mul_le_mul_of_nonneg_left
            (sub_le_self _ (agentFDR_nonneg H P θ₀ θ₁ X (q₀ j) (τ i))) (le_of_lt (hπ_pos j))
        · have hij : i ≤ j := not_lt.mp hlt
          by_cases hopt : OptsIn P (mixturePrior (q₀ j) (Measure.dirac θ₀) (Measure.dirac θ₁))
              U W₀ C X R (τ i)
          · have hind : agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i) = 1 :=
              agentOptInIndicator_eq_one_iff.mpr hopt
            have heq : q₀ j = q₀ i := le_antisymm ((hopt_iff j i).mp hind) (hq₀_mono hij)
            rw [heq, hfdr_eq i, sub_self, mul_zero, zero_mul]
          · have hind : agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i) = 0 :=
              agentOptInIndicator_eq_zero_iff.mpr hopt
            simp [hind]
      have hfilt_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ i), π j :=
        Finset.sum_pos (fun j _ ↦ hπ_pos j)
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
      have hfrac_le :
          (∑ j : Fin K, π j * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i) *
            (simplePsi P U W₀ C X R θ₀ θ₁ (τ i) - agentFDR H P θ₀ θ₁ X (q₀ j) (τ i))) /
            (∑ j : Fin K, π j * agentOptInIndicator P θ₀ θ₁ U W₀ C X R (q₀ j) (τ i)) ≤
          ((∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < i), π j) *
            simplePsi P U W₀ C X R θ₀ θ₁ (τ i)) /
            (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ i), π j) := by
        have hrhs_nn : 0 ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < i), π j) *
            simplePsi P U W₀ C X R θ₀ θ₁ (τ i) :=
          mul_nonneg (Finset.sum_nonneg fun j _ ↦ le_of_lt (hπ_pos j)) hpsi_nn
        exact div_le_div₀ hrhs_nn hnum_le hfilt_pos (hdenom_ge i)
      refine le_trans hfrac_le ?_
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi_pos)
      rw [Nat.succ_eq_add_one] at hn
      have hlt_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < i), π j) =
          (staircaseWeightPair ψ ε n).2 / Z := by
        simp only [π, ← Finset.sum_div]
        congr 1
        rw [sum_filter_lt_eq_sum_range w i, hn, staircaseWeightPair_snd_eq_sum]
      have hψ_val : ψ (n + 1) = simplePsi P U W₀ C X R θ₀ θ₁ (τ i) := by
        have hlt_K : n + 1 < K := hn ▸ i.isLt
        have hi_eq : (⟨n + 1, hlt_K⟩ : Fin K) = i := Fin.ext hn.symm
        simp [ψ, hlt_K, hi_eq]
      have hw_succ : w (n + 1) =
          (staircaseWeightPair ψ ε n).2 * ((simplePsi P U W₀ C X R θ₀ θ₁ (τ i) - ε) / ε) := by
        change (staircaseWeightPair ψ ε (n + 1)).1 = _
        dsimp [staircaseWeightPair]
        rw [hψ_val, ite_eq_right_iff.mpr fun h ↦ absurd h hpsi_le]
      have hle_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ i), π j) =
          ((staircaseWeightPair ψ ε n).2 + w (n + 1)) / Z := by
        simp only [π, ← Finset.sum_div]
        congr 1
        rw [sum_filter_le_eq_sum_range w i, hn, Finset.sum_range_succ,
          ← staircaseWeightPair_snd_eq_sum]
      rw [hlt_eq, hle_eq, hw_succ]
      have hS_ne : (staircaseWeightPair ψ ε n).2 ≠ 0 :=
        ne_of_gt (staircaseWeightPair_pos ψ hε n).2
      have hZ_ne : Z ≠ 0 := ne_of_gt hZ_pos
      have hpsi_ne : simplePsi P U W₀ C X R θ₀ θ₁ (τ i) ≠ 0 :=
        ne_of_gt (lt_trans hε hpsi_gt)
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      have hden_sum_ne : (staircaseWeightPair ψ ε n).2 +
          (staircaseWeightPair ψ ε n).2 * ((simplePsi P U W₀ C X R θ₀ θ₁ (τ i) - ε) / ε) ≠ 0 := by
        have hpos : 0 < (staircaseWeightPair ψ ε n).2 +
            (staircaseWeightPair ψ ε n).2 * ((simplePsi P U W₀ C X R θ₀ θ₁ (τ i) - ε) / ε) :=
          add_pos (staircaseWeightPair_pos ψ hε n).2
            (mul_pos (staircaseWeightPair_pos ψ hε n).2 (div_pos (sub_pos.mpr hpsi_gt) hε))
        exact ne_of_gt hpos
      have heq_eps :
          ((staircaseWeightPair ψ ε n).2 / Z * simplePsi P U W₀ C X R θ₀ θ₁ (τ i)) /
            (((staircaseWeightPair ψ ε n).2 +
              (staircaseWeightPair ψ ε n).2 *
                ((simplePsi P U W₀ C X R θ₀ θ₁ (τ i) - ε) / ε)) / Z) = ε := by
        field_simp [hS_ne, hZ_ne, hpsi_ne, hε_ne, hden_sum_ne]
        ring
      exact le_of_eq heq_eps

/-- Staircase sharpness for a strictly increasing threshold sequence `τ : Fin K → ℝ` (`0 < K`):
under simple-versus-simple partition (`H.nullSet = {θ₀}`, `H.altSet = {θ₁}`), measurable `X` and
`R`, `IsStochasticallyMonotoneReward H P R`, `HasCondIndepEvidenceReward P X R`,
`MonotoneOn U (Ici (W₀ - C))`, `0 < denyUtilityLoss U W₀ C`, `0 ≤ R` a.e., integrability `hint`,
`0 < pointwiseUtilityGain P U W₀ C R θ₁`, `approvalProb P X θ₀ (τ i) < approvalProb P X θ₁ (τ i)`,
`approvalProb P X θ₀ (τ i) * Δ₀ < denyUtilityLoss U W₀ C`, first-threshold ideal opt-in
`denyUtilityLoss U W₀ C ≤ approvalProb P X θ₁ (τ ⟨0, hK⟩) * Δ₁`, and `0 < ε`, yields a `K`-mixture
matching `simplePsi` at `τ ⟨0, hK⟩` and within `ε` at every `i > 0`. -/
theorem thmStaircase_strictMono {Θ : Type u} [MeasurableSpace Θ]
    {Ω : Type v} [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω}
    [IsMarkovKernel P] {θ₀ θ₁ : Θ} (h₀ : H.nullSet = {θ₀}) (h₁ : H.altSet = {θ₁})
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hStoch : IsStochasticallyMonotoneReward H P R) (hIndep : HasCondIndepEvidenceReward P X R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    (hΔdeny_pos : 0 < denyUtilityLoss U W₀ C)
    (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    (hΔ₁_pos : 0 < pointwiseUtilityGain P U W₀ C R θ₁)
    {K : ℕ} (hK : 0 < K) (τ : Fin K → ℝ) (hτ_strict : StrictMono τ)
    (hpow : ∀ i : Fin K, approvalProb P X θ₀ (τ i) < approvalProb P X θ₁ (τ i))
    (hnondeg : ∀ i : Fin K,
      approvalProb P X θ₀ (τ i) * pointwiseUtilityGain P U W₀ C R θ₀ < denyUtilityLoss U W₀ C)
    (hideal : denyUtilityLoss U W₀ C ≤
      approvalProb P X θ₁ (τ ⟨0, hK⟩) * pointwiseUtilityGain P U W₀ C R θ₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (q₀ π : Fin K → ℝ),
      (∀ i, q₀ i ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, π i ∈ Icc (0 : ℝ) 1) ∧
      (∑ i : Fin K, π i = 1) ∧
      simplePsi P U W₀ C X R θ₀ θ₁ (τ ⟨0, hK⟩) =
        mixtureAgentFDR H P U W₀ C X R θ₀ θ₁ q₀ π (τ ⟨0, hK⟩) ∧
      ∀ i : Fin K, 0 < i.val →
        simplePsi P U W₀ C X R θ₀ θ₁ (τ i) ≤
          mixtureAgentFDR H P U W₀ C X R θ₀ θ₁ q₀ π (τ i) + ε :=
  thmStaircase h₀ h₁ hX hR hStoch hIndep hU hΔdeny_pos hR_nn hint hΔ₁_pos hK τ hτ_strict.monotone
    hpow hnondeg hideal hε

end Papers.arxiv_2412_16452
