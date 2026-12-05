module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Evans, Gun Ho Jang, "Relative
   belief inferences from decision theory", arXiv:2406.08732v1, https://arxiv.org/abs/2406.08732.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08732.RelativeBelief
public import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Classification Examples: Diagnostic Testing and Beta–Bernoulli Prediction

Formalization of the two classification models in Section 3 (Example 1) of `arXiv:2406.08732v1`:
1. Known-prevalence two-population Bernoulli diagnostic classification, comparing MAP and relative
   belief classifiers, proving unconditional optimality of relative belief for the sum of
   conditional misclassification probabilities (and prior error optimality of MAP), proving MAP
   degeneration for rare diseases, and verifying the diagnostic benchmark.
2. Unknown-prevalence Beta–Bernoulli predictive classification, deriving the Beta–Gamma prior and
   posterior predictive distributions via Euler's beta integral, comparing the MAP and relative
   belief classifiers across parameter regimes, proving pointwise predictive error-sum dominance of
   relative belief, and disproving and repairing the printed inequality in Eq. (7).

All theorems in this module are proved under standard Lean axioms.

## Main declarations

- **Known-prevalence diagnostic model**: `diagPrior`, `diagSampling`,
  `priorPredictiveDensity_diag_true`, `priorPredictiveDensity_diag_false`,
  `posteriorDensity_diag_false_true`, `posteriorDensity_diag_true_true`,
  `posteriorDensity_diag_false_false`, `posteriorDensity_diag_true_false`, `diagMAPClassifier`,
  `isMAPEstimate_diagMAPClassifier`, `isUniqueMAPEstimate_diag_pos_false`,
  `isUniqueMAPEstimate_diag_pos_true`, `isUniqueMAPEstimate_diag_neg_false`,
  `isUniqueMAPEstimate_diag_neg_true`, `diagRBClassifier`,
  `isRelativeBeliefEstimate_diagRBClassifier`, `isUniqueRelativeBeliefEstimate_diag_pos_true`,
  `isUniqueRelativeBeliefEstimate_diag_neg_false`,
  `isUniqueRelativeBeliefEstimate_diagRBClassifier`, `diagCondErrorProb`, `diagPriorErrorProb`,
  `diagErrorSum`, `diagPriorErrorProb_diagMAPClassifier_le`, `diagErrorSum_diagRBClassifier_le`,
  `diagMAPClassifier_eq_false_of_lt`, `diagErrorSum_diagMAP_eq_one`, `diagErrorSum_diagRB_eq`,
  `diagBenchmark_sharp`, `exists_diagBenchmark_boundary_pos_class`.
- **Beta–Bernoulli predictive model**: `samplePositiveCount`, `sampleMean`,
  `prod_sample_bernoulli_density`, `betaBernoulliPriorPred`, `betaBernoulliPriorPred_true`,
  `betaBernoulliPriorPred_false`, `betaBernoulliUnnormPost`, `betaBernoulliUnnormPost_eq_gamma`,
  `betaBernoulliPostPred`, `betaBernoulliPostPred_eq_of_sample`, `mapPredRatio`, `rbPredRatio`,
  `one_lt_mapPredRatio_iff`, `one_lt_rbPredRatio_iff_lt`,
  `one_lt_rbPredRatio_iff_one_lt_rb_true`, `mapPredClassifier`, `rbPredClassifierRepaired`,
  `rbPredClassifierPrinted`, `isMAPEstimate_mapPredClassifier`,
  `isRelativeBeliefEstimate_rbPredClassifierRepaired`, `rbPredClassifierRepaired_eq_map_of_eq`,
  `mapPredClassifier_le_rbPredClassifierRepaired_of_le`,
  `mapPredClassifier_le_rbPredClassifierRepaired_of_alpha_one`,
  `mapPredClassifier_le_rbPredClassifierRepaired_of_beta_one`,
  `exists_printed_predclass_not_rb_and_ne_map`, `betaBernoulliPredErrorRisk`,
  `betaBernoulliPredErrorRisk_rb_le`, `betaBernoulliPredErrorRisk_rb_le_map`.

## Source correspondence

- Section 3, Example 1, Part 1 (`arXiv:2406.08732v1`, lines 607–675): Bernoulli diagnostic model,
  posterior formulas, MAP vs relative belief classifiers, error sums, and benchmark
  `ψ₀ = 0.05, ψ₁ = 0.80`.
- Section 3, Example 1, Part 2 (`arXiv:2406.08732v1`, lines 676–767, Eq. (7) `\label{predclass}`):
  Beta–Bernoulli predictive model, prior/posterior predictive formulas, repaired `c_RB`, agreement
  when `α = β`, domination `c_MAP ≤ c_RB` when `0 < α ≤ β` (including `α = 1 ≤ β`) or
  `0 < α < 1, β = 1`, and error-sum dominance.

## Formalization Notes

1. **Eq. (7), line 710 of `arXiv:2406.08732v1`**: the relative belief
   predictive classifier $c_{RB}$ is printed with `< 1` instead of `> 1`. Because
   $RB(1 \mid \mathrm{data}, x_{n+1}) / RB(0 \mid \mathrm{data}, x_{n+1})$ equals the left-hand
   side ratio, maximizing $RB$ requires `> 1`. Under the printed `< 1` rule, $c_{RB}$ neither
   maximizes $RB$ nor agrees with $c_{MAP}$ when $\alpha = \beta$
   (`exists_printed_predclass_not_rb_and_ne_map`). Replacing `< 1` with `> 1`
   (`rbPredClassifierRepaired`) restores $RB$-maximization and all stated monotonicity claims.
2. **Diagnostic benchmark threshold, line 656 of `arXiv:2406.08732v1`**: for $\psi_0 = 0.05$ and
   $\psi_1 = 0.80$, the text writes $\epsilon < 0.0625$ for MAP degeneration. Since
   $\psi_0 / \psi_1 = 0.0625$, the actual condition $\psi_0 / \psi_1 > \epsilon / (1 - \epsilon)$ is
   $\epsilon / (1 - \epsilon) < 0.0625$, i.e., $\epsilon < 1 / 17 \approx 0.05882$. At
   $\epsilon = 0.06 < 0.0625$, `diagMAPClassifier` classifies a positive test to `true` and gives
   error sum $0.25$ (`exists_diagBenchmark_boundary_pos_class`), whereas all degeneration claims
   hold sharply for $0 < \epsilon < 1 / 17$ (`diagBenchmark_sharp`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_08732

/-! ### Helper Lemmas on `Bool` -/

section BoolHelpers

private lemma isFiniteMeasure_count_bool : IsFiniteMeasure (Measure.count : Measure Bool) :=
  ⟨by simp⟩

private lemma integral_bool_count (g : Bool → ℝ) :
    ∫ b : Bool, g b ∂Measure.count = g false + g true := by
  let _ : IsFiniteMeasure (Measure.count : Measure Bool) := isFiniteMeasure_count_bool
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.real, add_comm]

private lemma densityMeasure_real_count_bool {f : Bool → ℝ} (hf : ∀ b, 0 ≤ f b)
    (p : Bool → Prop) [DecidablePred p] :
    (densityMeasure Measure.count f).real {x | p x} =
      (if p false then f false else 0) + (if p true then f true else 0) := by
  let _ : IsFiniteMeasure (Measure.count : Measure Bool) := isFiniteMeasure_count_bool
  rw [densityMeasure_real_apply MeasurableSet.of_discrete (Eventually.of_forall hf)
    Integrable.of_finite.integrableOn,
    ← integral_indicator MeasurableSet.of_discrete, integral_bool_count]
  simp [Set.indicator_apply]

private lemma isMAPEstimate_bool_false {g : Bool → ℝ} (h : g true ≤ g false) :
    IsMAPEstimate g false :=
  isMAPEstimate_iff.mpr fun c ↦ by cases c <;> simp [h]

private lemma isMAPEstimate_bool_true {g : Bool → ℝ} (h : g false ≤ g true) :
    IsMAPEstimate g true :=
  isMAPEstimate_iff.mpr fun c ↦ by cases c <;> simp [h]

private lemma isUniqueMAPEstimate_bool_false {g : Bool → ℝ} (h : g true < g false) :
    IsUniqueMAPEstimate g false :=
  isUniqueMAPEstimate_iff.mpr ⟨isMAPEstimate_bool_false h.le,
    fun c _ ↦ by cases c <;> [contradiction; exact h]⟩

private lemma isUniqueMAPEstimate_bool_true {g : Bool → ℝ} (h : g false < g true) :
    IsUniqueMAPEstimate g true :=
  isUniqueMAPEstimate_iff.mpr ⟨isMAPEstimate_bool_true h.le,
    fun c _ ↦ by cases c <;> [exact h; contradiction]⟩

private lemma min_bool_weighted_loss (a b : ℝ) (c : Bool) :
    (if (if b < a then false else true) ≠ false then a else 0) +
      (if (if b < a then false else true) ≠ true then b else 0) ≤
    (if c ≠ false then a else 0) + (if c ≠ true then b else 0) := by
  by_cases h : b < a <;> cases c <;> simp [h] <;> linarith

end BoolHelpers

/-! ### Part 1: Known-Prevalence Bernoulli Diagnostic Classification -/

section DiagnosticClassification

/-- Two-class prior density on `Bool` (`false` = nondiseased, `true` = diseased). -/
def diagPrior (ε : ℝ) (c : Bool) : ℝ := if c then ε else 1 - ε

/-- Definitional unfolding of `diagPrior`. -/
lemma diagPrior_def (ε : ℝ) : diagPrior ε = fun c ↦ if c then ε else 1 - ε := by rfl

/-- Evaluation of `diagPrior` at `false` (nondiseased). -/
@[simp, grind =] lemma diagPrior_false (ε : ℝ) : diagPrior ε false = 1 - ε := by rfl

/-- Evaluation of `diagPrior` at `true` (diseased). -/
@[simp, grind =] lemma diagPrior_true (ε : ℝ) : diagPrior ε true = ε := by rfl

/-- Strict positivity of `diagPrior` for $\epsilon \in (0, 1)$. -/
lemma diagPrior_pos {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (c : Bool) : 0 < diagPrior ε c := by
  cases c <;> simp <;> linarith [hε.1, hε.2]

/-- Nonnegativity of `diagPrior` for $\epsilon \in (0, 1)$. -/
lemma diagPrior_nonneg {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (c : Bool) : 0 ≤ diagPrior ε c :=
  (diagPrior_pos hε c).le

/-- Total counting integral of `diagPrior` equals $1$. -/
lemma integral_diagPrior (ε : ℝ) : ∫ c : Bool, diagPrior ε c ∂Measure.count = 1 := by
  rw [integral_bool_count]; simp

/-- Probability measure induced by `diagPrior` for $\epsilon \in (0, 1)$. -/
lemma isProbabilityMeasure_diagPrior {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    IsProbabilityMeasure (densityMeasure Measure.count (diagPrior ε)) :=
  isProbabilityMeasure_densityMeasure (diagPrior_nonneg hε) (integral_diagPrior ε)

/-- Bernoulli diagnostic sampling density $M(x \mid \psi_c)$ on `Bool`. -/
def diagSampling (ψ₀ ψ₁ : ℝ) (c x : Bool) : ℝ :=
  if c then (if x then ψ₁ else 1 - ψ₁) else (if x then ψ₀ else 1 - ψ₀)

/-- Definitional unfolding of `diagSampling`. -/
lemma diagSampling_def (ψ₀ ψ₁ : ℝ) :
    diagSampling ψ₀ ψ₁ =
      fun c x ↦ if c then (if x then ψ₁ else 1 - ψ₁) else (if x then ψ₀ else 1 - ψ₀) := by rfl

/-- Sampling probability of a positive test (`true`) in population `false`. -/
@[simp, grind =] lemma diagSampling_false_true (ψ₀ ψ₁ : ℝ) :
    diagSampling ψ₀ ψ₁ false true = ψ₀ := by rfl

/-- Sampling probability of a negative test (`false`) in population `false`. -/
@[simp, grind =] lemma diagSampling_false_false (ψ₀ ψ₁ : ℝ) :
    diagSampling ψ₀ ψ₁ false false = 1 - ψ₀ := by rfl

/-- Sampling probability of a positive test (`true`) in population `true`. -/
@[simp, grind =] lemma diagSampling_true_true (ψ₀ ψ₁ : ℝ) :
    diagSampling ψ₀ ψ₁ true true = ψ₁ := by rfl

/-- Sampling probability of a negative test (`false`) in population `true`. -/
@[simp, grind =] lemma diagSampling_true_false (ψ₀ ψ₁ : ℝ) :
    diagSampling ψ₀ ψ₁ true false = 1 - ψ₁ := by rfl

/-- Strict positivity of `diagSampling` for $\psi_0, \psi_1 \in (0, 1)$. -/
lemma diagSampling_pos {ψ₀ ψ₁ : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1) (hψ₁ : ψ₁ ∈ Set.Ioo 0 1)
    (c x : Bool) : 0 < diagSampling ψ₀ ψ₁ c x := by
  cases c <;> cases x <;> simp <;> linarith [hψ₀.1, hψ₀.2, hψ₁.1, hψ₁.2]

/-- Nonnegativity of `diagSampling` for $\psi_0, \psi_1 \in (0, 1)$. -/
lemma diagSampling_nonneg {ψ₀ ψ₁ : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1) (hψ₁ : ψ₁ ∈ Set.Ioo 0 1)
    (c x : Bool) : 0 ≤ diagSampling ψ₀ ψ₁ c x :=
  (diagSampling_pos hψ₀ hψ₁ c x).le

/-- Normalization of `diagSampling` over `Bool` for every population `c`. -/
lemma integral_diagSampling (ψ₀ ψ₁ : ℝ) (c : Bool) :
    ∫ x : Bool, diagSampling ψ₀ ψ₁ c x ∂Measure.count = 1 := by
  rw [integral_bool_count]; cases c <;> simp

/-- The diagnostic sampling family forms a Markov kernel on `Bool`. -/
lemma isMarkovKernel_diagSampling {ψ₀ ψ₁ : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1)
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 1) :
    IsMarkovKernel (samplingKernel Measure.count (diagSampling ψ₀ ψ₁) Measurable.of_discrete) :=
  isMarkovKernel_samplingKernel Measure.count Measurable.of_discrete
    (diagSampling_nonneg hψ₀ hψ₁) (integral_diagSampling ψ₀ ψ₁)

/-- Prior predictive density at a positive test (`x = true`). -/
@[grind =]
lemma priorPredictiveDensity_diag_true (ψ₀ ψ₁ ε : ℝ) :
    priorPredictiveDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) true =
      ψ₀ * (1 - ε) + ψ₁ * ε := by
  rw [priorPredictiveDensity_apply, integral_bool_count]; simp [mul_comm]

/-- Prior predictive density at a negative test (`x = false`). -/
@[grind =]
lemma priorPredictiveDensity_diag_false (ψ₀ ψ₁ ε : ℝ) :
    priorPredictiveDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) false =
      (1 - ψ₀) * (1 - ε) + (1 - ψ₁) * ε := by
  rw [priorPredictiveDensity_apply, integral_bool_count]; simp [mul_comm]

/-- Positivity of the diagnostic prior predictive density for $\psi_0, \psi_1, \epsilon \in (0, 1)$.
-/
lemma priorPredictiveDensity_diag_pos {ψ₀ ψ₁ ε : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1)
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (x : Bool) :
    0 < priorPredictiveDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) x := by
  cases x
  · rw [priorPredictiveDensity_diag_false]; nlinarith [hψ₀.1, hψ₀.2, hψ₁.1, hψ₁.2, hε.1, hε.2]
  · rw [priorPredictiveDensity_diag_true]; nlinarith [hψ₀.1, hψ₀.2, hψ₁.1, hψ₁.2, hε.1, hε.2]

/-- Posterior probability of the nondiseased population given a positive test. -/
theorem posteriorDensity_diag_false_true (ψ₀ ψ₁ ε : ℝ) :
    posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) false true =
      ψ₀ * (1 - ε) / (ψ₀ * (1 - ε) + ψ₁ * ε) := by
  rw [posteriorDensity_apply, diagPrior_false, diagSampling_false_true,
    priorPredictiveDensity_diag_true, mul_comm (1 - ε) ψ₀]

/-- Posterior probability of the diseased population given a positive test. -/
theorem posteriorDensity_diag_true_true (ψ₀ ψ₁ ε : ℝ) :
    posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) true true =
      ψ₁ * ε / (ψ₀ * (1 - ε) + ψ₁ * ε) := by
  rw [posteriorDensity_apply, diagPrior_true, diagSampling_true_true,
    priorPredictiveDensity_diag_true, mul_comm ε ψ₁]

/-- Posterior probability of the nondiseased population given a negative test. -/
theorem posteriorDensity_diag_false_false (ψ₀ ψ₁ ε : ℝ) :
    posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) false false =
      (1 - ψ₀) * (1 - ε) / ((1 - ψ₀) * (1 - ε) + (1 - ψ₁) * ε) := by
  rw [posteriorDensity_apply, diagPrior_false, diagSampling_false_false,
    priorPredictiveDensity_diag_false, mul_comm (1 - ε) (1 - ψ₀)]

/-- Posterior probability of the diseased population given a negative test. -/
theorem posteriorDensity_diag_true_false (ψ₀ ψ₁ ε : ℝ) :
    posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) true false =
      (1 - ψ₁) * ε / ((1 - ψ₀) * (1 - ε) + (1 - ψ₁) * ε) := by
  rw [posteriorDensity_apply, diagPrior_true, diagSampling_true_false,
    priorPredictiveDensity_diag_false, mul_comm ε (1 - ψ₁)]

/-- The diagnostic posterior density defines a probability measure on `Bool`. -/
lemma isProbabilityMeasure_posteriorDensity_diag {ψ₀ ψ₁ ε : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1)
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (x : Bool) :
    IsProbabilityMeasure (densityMeasure Measure.count
      (fun c ↦ posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) c x)) :=
  isProbabilityMeasure_posteriorDensity (priorPredictiveDensity_diag_pos hψ₀ hψ₁ hε x)
    (diagPrior_nonneg hε) (fun c ↦ diagSampling_nonneg hψ₀ hψ₁ c x)

/-- Diagnostic MAP classifier on `Bool`. -/
noncomputable def diagMAPClassifier (ψ₀ ψ₁ ε : ℝ) (x : Bool) : Bool :=
  if x then (if ε / (1 - ε) < ψ₀ / ψ₁ then false else true)
  else (if ε / (1 - ε) < (1 - ψ₀) / (1 - ψ₁) then false else true)

/-- Definitional unfolding of `diagMAPClassifier`. -/
lemma diagMAPClassifier_def (ψ₀ ψ₁ ε : ℝ) :
    diagMAPClassifier ψ₀ ψ₁ ε = fun x ↦
      if x then (if ε / (1 - ε) < ψ₀ / ψ₁ then false else true)
      else (if ε / (1 - ε) < (1 - ψ₀) / (1 - ψ₁) then false else true) := by rfl

/-- Evaluation of `diagMAPClassifier` on a positive test. -/
lemma diagMAPClassifier_true (ψ₀ ψ₁ ε : ℝ) :
    diagMAPClassifier ψ₀ ψ₁ ε true = if ψ₀ / ψ₁ > ε / (1 - ε) then false else true := by rfl

/-- Evaluation of `diagMAPClassifier` on a negative test. -/
lemma diagMAPClassifier_false (ψ₀ ψ₁ ε : ℝ) :
    diagMAPClassifier ψ₀ ψ₁ ε false =
      if (1 - ψ₀) / (1 - ψ₁) > ε / (1 - ε) then false else true := by rfl

/-- `diagMAPClassifier` is a MAP estimate for every test outcome $x \in \mathrm{Bool}$. -/
theorem isMAPEstimate_diagMAPClassifier {ψ₀ ψ₁ ε : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1)
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (x : Bool) :
    IsMAPEstimate (fun c ↦ posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) c x)
      (diagMAPClassifier ψ₀ ψ₁ ε x) := by
  have hm := priorPredictiveDensity_diag_pos hψ₀ hψ₁ hε x
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1ψ₁ : 0 < 1 - ψ₁ := sub_pos.mpr hψ₁.2
  cases x
  · rw [priorPredictiveDensity_diag_false] at hm; rw [diagMAPClassifier_false]
    split_ifs with hcond
    · rw [gt_iff_lt, div_lt_div_iff₀ h1ε h1ψ₁] at hcond
      refine isMAPEstimate_bool_false ?_
      rw [posteriorDensity_diag_true_false, posteriorDensity_diag_false_false]
      exact div_le_div_of_nonneg_right (by linarith) hm.le
    · rw [gt_iff_lt, not_lt, div_le_div_iff₀ h1ψ₁ h1ε] at hcond
      refine isMAPEstimate_bool_true ?_
      rw [posteriorDensity_diag_false_false, posteriorDensity_diag_true_false]
      exact div_le_div_of_nonneg_right (by linarith) hm.le
  · rw [priorPredictiveDensity_diag_true] at hm; rw [diagMAPClassifier_true]
    split_ifs with hcond
    · rw [gt_iff_lt, div_lt_div_iff₀ h1ε hψ₁.1] at hcond
      refine isMAPEstimate_bool_false ?_
      rw [posteriorDensity_diag_true_true, posteriorDensity_diag_false_true]
      exact div_le_div_of_nonneg_right (by linarith) hm.le
    · rw [gt_iff_lt, not_lt, div_le_div_iff₀ hψ₁.1 h1ε] at hcond
      refine isMAPEstimate_bool_true ?_
      rw [posteriorDensity_diag_false_true, posteriorDensity_diag_true_true]
      exact div_le_div_of_nonneg_right (by linarith) hm.le

/-- Strict MAP rule for a positive test when $\psi_0 / \psi_1 > \epsilon / (1 - \epsilon)$. -/
theorem isUniqueMAPEstimate_diag_pos_false {ψ₀ ψ₁ ε : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1)
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hgt : ψ₀ / ψ₁ > ε / (1 - ε)) :
    IsUniqueMAPEstimate
      (fun c ↦ posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) c true)
      false := by
  have hm := priorPredictiveDensity_diag_pos hψ₀ hψ₁ hε true
  rw [priorPredictiveDensity_diag_true] at hm
  rw [gt_iff_lt, div_lt_div_iff₀ (sub_pos.mpr hε.2) hψ₁.1] at hgt
  refine isUniqueMAPEstimate_bool_false ?_
  rw [posteriorDensity_diag_true_true, posteriorDensity_diag_false_true]
  exact div_lt_div_of_pos_right (by linarith) hm

/-- Strict MAP rule for a positive test when $\psi_0 / \psi_1 < \epsilon / (1 - \epsilon)$. -/
theorem isUniqueMAPEstimate_diag_pos_true {ψ₀ ψ₁ ε : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1)
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hlt : ψ₀ / ψ₁ < ε / (1 - ε)) :
    IsUniqueMAPEstimate
      (fun c ↦ posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) c true)
      true := by
  have hm := priorPredictiveDensity_diag_pos hψ₀ hψ₁ hε true
  rw [priorPredictiveDensity_diag_true] at hm
  rw [div_lt_div_iff₀ hψ₁.1 (sub_pos.mpr hε.2)] at hlt
  refine isUniqueMAPEstimate_bool_true ?_
  rw [posteriorDensity_diag_false_true, posteriorDensity_diag_true_true]
  exact div_lt_div_of_pos_right (by linarith) hm

/-- Strict MAP rule for a negative test when $(1 - \psi_0)/(1 - \psi_1) > \epsilon/(1 - \epsilon)$.
-/
theorem isUniqueMAPEstimate_diag_neg_false {ψ₀ ψ₁ ε : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1)
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hgt : (1 - ψ₀) / (1 - ψ₁) > ε / (1 - ε)) :
    IsUniqueMAPEstimate
      (fun c ↦ posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) c false)
      false := by
  have hm := priorPredictiveDensity_diag_pos hψ₀ hψ₁ hε false
  rw [priorPredictiveDensity_diag_false] at hm
  rw [gt_iff_lt, div_lt_div_iff₀ (sub_pos.mpr hε.2) (sub_pos.mpr hψ₁.2)] at hgt
  refine isUniqueMAPEstimate_bool_false ?_
  rw [posteriorDensity_diag_true_false, posteriorDensity_diag_false_false]
  exact div_lt_div_of_pos_right (by linarith) hm

/-- Strict MAP rule for a negative test when $(1 - \psi_0)/(1 - \psi_1) < \epsilon/(1 - \epsilon)$.
-/
theorem isUniqueMAPEstimate_diag_neg_true {ψ₀ ψ₁ ε : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1)
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hlt : (1 - ψ₀) / (1 - ψ₁) < ε / (1 - ε)) :
    IsUniqueMAPEstimate
      (fun c ↦ posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) c false)
      true := by
  have hm := priorPredictiveDensity_diag_pos hψ₀ hψ₁ hε false
  rw [priorPredictiveDensity_diag_false] at hm
  rw [div_lt_div_iff₀ (sub_pos.mpr hψ₁.2) (sub_pos.mpr hε.2)] at hlt
  refine isUniqueMAPEstimate_bool_true ?_
  rw [posteriorDensity_diag_false_false, posteriorDensity_diag_true_false]
  exact div_lt_div_of_pos_right (by linarith) hm

/-- Diagnostic relative belief classifier: when $\psi_0 < \psi_1$, returns `x`, independent of
$\epsilon$. -/
noncomputable def diagRBClassifier (ψ₀ ψ₁ : ℝ) (x : Bool) : Bool :=
  if ψ₀ < ψ₁ then x else !x

/-- Definitional unfolding of `diagRBClassifier`. -/
lemma diagRBClassifier_def (ψ₀ ψ₁ : ℝ) :
    diagRBClassifier ψ₀ ψ₁ = fun x ↦ if ψ₀ < ψ₁ then x else !x := by rfl

/-- Evaluation of `diagRBClassifier`. -/
@[simp, grind =] lemma diagRBClassifier_apply (ψ₀ ψ₁ : ℝ) (x : Bool) :
    diagRBClassifier ψ₀ ψ₁ x = if ψ₀ < ψ₁ then x else !x := by rfl

/-- When $\psi_0 < \psi_1$, `diagRBClassifier` is the identity on `Bool`. -/
@[simp] lemma diagRBClassifier_eq_id {ψ₀ ψ₁ : ℝ} (hlt : ψ₀ < ψ₁) :
    diagRBClassifier ψ₀ ψ₁ = id := by ext x; simp [hlt]

/-- Relative belief ratio in the diagnostic test model equals $M(x \mid \psi_c) / m(x)$. -/
lemma relativeBeliefRatio_diag_apply {ψ₀ ψ₁ ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (c x : Bool) :
    relativeBeliefRatio (diagPrior ε)
        (fun ζ ↦ posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) ζ x) c =
      diagSampling ψ₀ ψ₁ c x /
        priorPredictiveDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) x :=
  relativeBeliefRatio_posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) x
    (diagPrior_pos hε c)

/-- When $\psi_0 < \psi_1$, a positive test is uniquely classified to `true` by relative belief for
every $\epsilon \in (0, 1)$. -/
theorem isUniqueRelativeBeliefEstimate_diag_pos_true {ψ₀ ψ₁ ε : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1)
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 1) (hlt : ψ₀ < ψ₁) (hε : ε ∈ Set.Ioo 0 1) :
    IsUniqueRelativeBeliefEstimate (diagPrior ε)
      (fun c ↦ posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) c true)
      true := by
  have hm := priorPredictiveDensity_diag_pos hψ₀ hψ₁ hε true
  rw [isUniqueRelativeBeliefEstimate_iff, isRelativeBeliefEstimate_iff]
  refine ⟨fun c ↦ ?_, fun c _ ↦ ?_⟩
  · rw [relativeBeliefRatio_diag_apply hε, relativeBeliefRatio_diag_apply hε]
    cases c <;> [exact div_le_div_of_nonneg_right (by simpa using hlt.le) hm.le; exact le_rfl]
  · rw [relativeBeliefRatio_diag_apply hε, relativeBeliefRatio_diag_apply hε]
    cases c <;> [exact div_lt_div_of_pos_right (by simpa using hlt) hm; contradiction]

/-- When $\psi_0 < \psi_1$, a negative test is uniquely classified to `false` by relative belief for
every $\epsilon \in (0, 1)$. -/
theorem isUniqueRelativeBeliefEstimate_diag_neg_false {ψ₀ ψ₁ ε : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1)
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 1) (hlt : ψ₀ < ψ₁) (hε : ε ∈ Set.Ioo 0 1) :
    IsUniqueRelativeBeliefEstimate (diagPrior ε)
      (fun c ↦ posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) c false)
      false := by
  have hm := priorPredictiveDensity_diag_pos hψ₀ hψ₁ hε false
  rw [isUniqueRelativeBeliefEstimate_iff, isRelativeBeliefEstimate_iff]
  refine ⟨fun c ↦ ?_, fun c _ ↦ ?_⟩
  · rw [relativeBeliefRatio_diag_apply hε, relativeBeliefRatio_diag_apply hε]
    cases c <;> [exact le_rfl; exact div_le_div_of_nonneg_right (by simp; linarith) hm.le]
  · rw [relativeBeliefRatio_diag_apply hε, relativeBeliefRatio_diag_apply hε]
    cases c <;> [contradiction; exact div_lt_div_of_pos_right (by simp; linarith) hm]

/-- `diagRBClassifier` is a relative belief estimate for every $\psi_0, \psi_1, \epsilon \in (0, 1)$
and every test result $x \in \mathrm{Bool}$. -/
theorem isRelativeBeliefEstimate_diagRBClassifier {ψ₀ ψ₁ ε : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1)
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (x : Bool) :
    IsRelativeBeliefEstimate (diagPrior ε)
      (fun c ↦ posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) c x)
      (diagRBClassifier ψ₀ ψ₁ x) := by
  have hm := priorPredictiveDensity_diag_pos hψ₀ hψ₁ hε x
  rw [isRelativeBeliefEstimate_iff]; intro c
  rw [relativeBeliefRatio_diag_apply hε, relativeBeliefRatio_diag_apply hε]
  refine div_le_div_of_nonneg_right ?_ hm.le
  by_cases hlt : ψ₀ < ψ₁ <;> cases x <;> cases c <;> simp [hlt] <;> linarith

/-- When $\psi_0 \ne \psi_1$, `diagRBClassifier` is the unique relative belief estimate. -/
theorem isUniqueRelativeBeliefEstimate_diagRBClassifier {ψ₀ ψ₁ ε : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1)
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 1) (hne : ψ₀ ≠ ψ₁) (hε : ε ∈ Set.Ioo 0 1) (x : Bool) :
    IsUniqueRelativeBeliefEstimate (diagPrior ε)
      (fun c ↦ posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) c x)
      (diagRBClassifier ψ₀ ψ₁ x) := by
  rw [isUniqueRelativeBeliefEstimate_iff]
  refine ⟨isRelativeBeliefEstimate_diagRBClassifier hψ₀ hψ₁ hε x, fun c hc ↦ ?_⟩
  have hm := priorPredictiveDensity_diag_pos hψ₀ hψ₁ hε x
  rw [relativeBeliefRatio_diag_apply hε, relativeBeliefRatio_diag_apply hε]
  refine div_lt_div_of_pos_right ?_ hm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [diagRBClassifier_apply, ite_eq_left hlt] at hc ⊢
    cases x <;> cases c <;> simp_all
  · rw [diagRBClassifier_apply, ite_eq_right (not_lt.mpr hgt.le)] at hc ⊢
    cases x <;> cases c <;> simp_all

/-- Conditional misclassification probability $M(\delta(x) \ne \psi_c \mid \psi_c)$. -/
noncomputable def diagCondErrorProb (ψ₀ ψ₁ : ℝ) (δ : Bool → Bool) (c : Bool) : ℝ :=
  (densityMeasure Measure.count (diagSampling ψ₀ ψ₁ c)).real {x | δ x ≠ c}

/-- Definitional unfolding of `diagCondErrorProb`. -/
lemma diagCondErrorProb_def (ψ₀ ψ₁ : ℝ) (δ : Bool → Bool) (c : Bool) :
    diagCondErrorProb ψ₀ ψ₁ δ c =
      (densityMeasure Measure.count (diagSampling ψ₀ ψ₁ c)).real {x | δ x ≠ c} := by rfl

/-- Explicit sum formula for `diagCondErrorProb` when $\psi_0, \psi_1 \in (0, 1)$. -/
lemma diagCondErrorProb_apply {ψ₀ ψ₁ : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1) (hψ₁ : ψ₁ ∈ Set.Ioo 0 1)
    (δ : Bool → Bool) (c : Bool) :
    diagCondErrorProb ψ₀ ψ₁ δ c =
      (if δ false ≠ c then diagSampling ψ₀ ψ₁ c false else 0) +
        (if δ true ≠ c then diagSampling ψ₀ ψ₁ c true else 0) :=
  densityMeasure_real_count_bool (diagSampling_nonneg hψ₀ hψ₁ c) (fun x ↦ δ x ≠ c)

/-- Prior misclassification probability $(1 - \epsilon) M(\delta \ne 0 \mid 0) + \epsilon M(\delta
\ne 1 \mid 1)$. -/
noncomputable def diagPriorErrorProb (ψ₀ ψ₁ ε : ℝ) (δ : Bool → Bool) : ℝ :=
  (1 - ε) * diagCondErrorProb ψ₀ ψ₁ δ false + ε * diagCondErrorProb ψ₀ ψ₁ δ true

/-- Definitional unfolding of `diagPriorErrorProb`. -/
lemma diagPriorErrorProb_def (ψ₀ ψ₁ ε : ℝ) (δ : Bool → Bool) :
    diagPriorErrorProb ψ₀ ψ₁ ε δ =
      (1 - ε) * diagCondErrorProb ψ₀ ψ₁ δ false + ε * diagCondErrorProb ψ₀ ψ₁ δ true := by rfl

/-- Sum of conditional misclassification probabilities
$M(\delta \ne 0 \mid 0) + M(\delta \ne 1 \mid 1)$. -/
noncomputable def diagErrorSum (ψ₀ ψ₁ : ℝ) (δ : Bool → Bool) : ℝ :=
  diagCondErrorProb ψ₀ ψ₁ δ false + diagCondErrorProb ψ₀ ψ₁ δ true

/-- Definitional unfolding of `diagErrorSum`. -/
lemma diagErrorSum_def (ψ₀ ψ₁ : ℝ) (δ : Bool → Bool) :
    diagErrorSum ψ₀ ψ₁ δ =
      diagCondErrorProb ψ₀ ψ₁ δ false + diagCondErrorProb ψ₀ ψ₁ δ true := by rfl

/-- `diagMAPClassifier` minimizes the prior misclassification probability over all classifiers. -/
theorem diagPriorErrorProb_diagMAPClassifier_le {ψ₀ ψ₁ ε : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1)
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (δ : Bool → Bool) :
    diagPriorErrorProb ψ₀ ψ₁ ε (diagMAPClassifier ψ₀ ψ₁ ε) ≤
      diagPriorErrorProb ψ₀ ψ₁ ε δ := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1ψ₁ : 0 < 1 - ψ₁ := sub_pos.mpr hψ₁.2
  have hiff0 : ε * (1 - ψ₁) < (1 - ε) * (1 - ψ₀) ↔ ε / (1 - ε) < (1 - ψ₀) / (1 - ψ₁) := by
    rw [div_lt_div_iff₀ h1ε h1ψ₁]; constructor <;> intro <;> linarith
  have hiff1 : ε * ψ₁ < (1 - ε) * ψ₀ ↔ ε / (1 - ε) < ψ₀ / ψ₁ := by
    rw [div_lt_div_iff₀ h1ε hψ₁.1]; constructor <;> intro <;> linarith
  have h0 := min_bool_weighted_loss ((1 - ε) * (1 - ψ₀)) (ε * (1 - ψ₁)) (δ false)
  have h1 := min_bool_weighted_loss ((1 - ε) * ψ₀) (ε * ψ₁) (δ true)
  simp only [hiff0, hiff1] at h0 h1
  have hdecomp : ∀ γ : Bool → Bool,
      diagPriorErrorProb ψ₀ ψ₁ ε γ =
        ((if γ false ≠ false then (1 - ε) * (1 - ψ₀) else 0) +
          (if γ false ≠ true then ε * (1 - ψ₁) else 0)) +
        ((if γ true ≠ false then (1 - ε) * ψ₀ else 0) +
          (if γ true ≠ true then ε * ψ₁ else 0)) := fun γ ↦ by
    rw [diagPriorErrorProb_def, diagCondErrorProb_apply hψ₀ hψ₁ γ false,
      diagCondErrorProb_apply hψ₀ hψ₁ γ true]
    simp only [diagSampling_false_false, diagSampling_false_true, diagSampling_true_false,
      diagSampling_true_true]
    split_ifs <;> ring
  rw [hdecomp _, hdecomp δ, diagMAPClassifier_def]
  exact add_le_add h0 h1

/-- `diagRBClassifier` minimizes the sum of conditional misclassification probabilities. -/
theorem diagErrorSum_diagRBClassifier_le {ψ₀ ψ₁ : ℝ} (hψ₀ : ψ₀ ∈ Set.Ioo 0 1)
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 1) (δ : Bool → Bool) :
    diagErrorSum ψ₀ ψ₁ (diagRBClassifier ψ₀ ψ₁) ≤ diagErrorSum ψ₀ ψ₁ δ := by
  rw [diagErrorSum_def, diagErrorSum_def, diagCondErrorProb_apply hψ₀ hψ₁ _ false,
    diagCondErrorProb_apply hψ₀ hψ₁ _ true, diagCondErrorProb_apply hψ₀ hψ₁ δ false,
    diagCondErrorProb_apply hψ₀ hψ₁ δ true]
  simp only [diagSampling_false_false, diagSampling_false_true, diagSampling_true_false,
    diagSampling_true_true, diagRBClassifier_apply]
  by_cases hlt : ψ₀ < ψ₁ <;> cases h0 : δ false <;> cases h1 : δ true <;> simp [hlt] <;> linarith

/-- Rare-disease MAP degeneration: when $0 < \psi_0 < \psi_1 < 1$ and $\epsilon <
\psi_0 / (\psi_0 + \psi_1)$, `diagMAPClassifier` classifies every test result to `false`. -/
theorem diagMAPClassifier_eq_false_of_lt {ψ₀ ψ₁ ε : ℝ} (hψ₀ : 0 < ψ₀) (hlt : ψ₀ < ψ₁)
    (hψ₁ : ψ₁ < 1) (hε_lt : ε < ψ₀ / (ψ₀ + ψ₁)) (x : Bool) :
    diagMAPClassifier ψ₀ ψ₁ ε x = false := by
  have hsum_pos : 0 < ψ₀ + ψ₁ := by linarith
  have hε₁ : ε < 1 := hε_lt.trans (div_lt_one hsum_pos |>.mpr (by linarith))
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have h1ψ₁ : 0 < 1 - ψ₁ := sub_pos.mpr hψ₁
  have hpos_cond : ε / (1 - ε) < ψ₀ / ψ₁ := by
    rw [div_lt_div_iff₀ h1ε (hψ₀.trans hlt)]
    have hmul : ε * (ψ₀ + ψ₁) < ψ₀ := (lt_div_iff₀ hsum_pos).mp hε_lt
    linarith
  have hneg_cond : ε / (1 - ε) < (1 - ψ₀) / (1 - ψ₁) := by
    refine hpos_cond.trans ?_
    rw [div_lt_div_iff₀ (hψ₀.trans hlt) h1ψ₁]
    nlinarith [hψ₀, hlt, hψ₁]
  cases x
  · rw [diagMAPClassifier_def]; simp [hneg_cond]
  · rw [diagMAPClassifier_def]; simp [hpos_cond]

/-- Sum of conditional error probabilities equals $1$ when MAP degenerates to `false`. -/
theorem diagErrorSum_diagMAP_eq_one {ψ₀ ψ₁ ε : ℝ} (hψ₀ : 0 < ψ₀) (hlt : ψ₀ < ψ₁) (hψ₁ : ψ₁ < 1)
    (hε_lt : ε < ψ₀ / (ψ₀ + ψ₁)) :
    diagCondErrorProb ψ₀ ψ₁ (diagMAPClassifier ψ₀ ψ₁ ε) false = 0 ∧
      diagCondErrorProb ψ₀ ψ₁ (diagMAPClassifier ψ₀ ψ₁ ε) true = 1 ∧
      diagErrorSum ψ₀ ψ₁ (diagMAPClassifier ψ₀ ψ₁ ε) = 1 := by
  have hψ₀_mem : ψ₀ ∈ Set.Ioo 0 1 := ⟨hψ₀, hlt.trans hψ₁⟩
  have hψ₁_mem : ψ₁ ∈ Set.Ioo 0 1 := ⟨hψ₀.trans hlt, hψ₁⟩
  have hconst := diagMAPClassifier_eq_false_of_lt hψ₀ hlt hψ₁ hε_lt
  rw [diagErrorSum_def, diagCondErrorProb_apply hψ₀_mem hψ₁_mem _ false,
    diagCondErrorProb_apply hψ₀_mem hψ₁_mem _ true]
  simp [hconst]

/-- Sum of conditional error probabilities for `diagRBClassifier` equals $\psi_0 + (1 - \psi_1)$.
-/
theorem diagErrorSum_diagRB_eq {ψ₀ ψ₁ : ℝ} (hψ₀ : 0 < ψ₀) (hlt : ψ₀ < ψ₁) (hψ₁ : ψ₁ < 1) :
    diagCondErrorProb ψ₀ ψ₁ (diagRBClassifier ψ₀ ψ₁) false = ψ₀ ∧
      diagCondErrorProb ψ₀ ψ₁ (diagRBClassifier ψ₀ ψ₁) true = 1 - ψ₁ ∧
      diagErrorSum ψ₀ ψ₁ (diagRBClassifier ψ₀ ψ₁) = ψ₀ + (1 - ψ₁) := by
  have hψ₀_mem : ψ₀ ∈ Set.Ioo 0 1 := ⟨hψ₀, hlt.trans hψ₁⟩
  have hψ₁_mem : ψ₁ ∈ Set.Ioo 0 1 := ⟨hψ₀.trans hlt, hψ₁⟩
  rw [diagErrorSum_def, diagCondErrorProb_apply hψ₀_mem hψ₁_mem _ false,
    diagCondErrorProb_apply hψ₀_mem hψ₁_mem _ true]
  simp [hlt]

/-- Sharp numerical benchmark for $\psi_0 = 0.05$, $\psi_1 = 0.80$: for all
$0 < \epsilon < 1 / 17$ (equivalently $\epsilon / (1 - \epsilon) < 0.0625$), MAP degenerates with
error sum $1$ while relative belief achieves $0.25$. -/
theorem diagBenchmark_sharp {ε : ℝ} (hε₀ : 0 < ε) (hε_lt : ε < 1 / 17) :
    ε ∈ Set.Ioo 0 1 ∧ ε / (1 - ε) < 0.0625 ∧
      (∀ x, diagMAPClassifier 0.05 0.80 ε x = false) ∧
      diagErrorSum 0.05 0.80 (diagMAPClassifier 0.05 0.80 ε) = 1 ∧
      diagErrorSum 0.05 0.80 (diagRBClassifier 0.05 0.80) = 0.25 := by
  have hε₁ : ε < 1 := lt_trans hε_lt (by norm_num)
  have h_thresh : ε < (0.05 : ℝ) / (0.05 + 0.80) := by norm_num; exact hε_lt
  have hmap := diagMAPClassifier_eq_false_of_lt (by norm_num) (by norm_num) (by norm_num) h_thresh
  have hsum_map := diagErrorSum_diagMAP_eq_one (by norm_num) (by norm_num) (by norm_num) h_thresh
  have hsum_rb := diagErrorSum_diagRB_eq (ψ₀ := 0.05) (ψ₁ := 0.80) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨⟨hε₀, hε₁⟩, ?_, hmap, hsum_map.2.2, ?_⟩
  · rw [div_lt_iff₀ (sub_pos.mpr hε₁)]; linarith
  · linarith [hsum_rb.2.2]

/-- Boundary counterexample at $\psi_0 = 0.05$, $\psi_1 = 0.80$, $\epsilon = 0.06$: although
$\epsilon < 0.0625$, `diagMAPClassifier` classifies a positive test to `true` and gives error sum
$0.25$ rather than $1$. -/
theorem exists_diagBenchmark_boundary_pos_class :
    let ψ₀ : ℝ := 0.05
    let ψ₁ : ℝ := 0.80
    let ε : ℝ := 0.06
    ε ∈ Set.Ioo 0 1 ∧ ψ₀ ∈ Set.Ioo 0 1 ∧ ψ₁ ∈ Set.Ioo 0 1 ∧ ψ₀ < ψ₁ ∧
      ε < 0.0625 ∧ ψ₀ / ψ₁ < ε / (1 - ε) ∧
      IsUniqueMAPEstimate
        (fun c ↦ posteriorDensity Measure.count (diagPrior ε) (diagSampling ψ₀ ψ₁) c true)
        true ∧
      diagMAPClassifier ψ₀ ψ₁ ε true = true ∧
      diagErrorSum ψ₀ ψ₁ (diagMAPClassifier ψ₀ ψ₁ ε) = 0.25 := by
  dsimp only
  have hψ₀ : (0.05 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hψ₁ : (0.80 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hε : (0.06 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hpos_lt : (0.05 : ℝ) / 0.80 < 0.06 / (1 - 0.06) := by norm_num
  have huniq := isUniqueMAPEstimate_diag_pos_true hψ₀ hψ₁ hε hpos_lt
  have ht : diagMAPClassifier 0.05 0.80 0.06 true = true := by
    dsimp only [diagMAPClassifier]; norm_num
  have hf : diagMAPClassifier 0.05 0.80 0.06 false = false := by
    dsimp only [diagMAPClassifier]; norm_num
  have hsum : diagErrorSum 0.05 0.80 (diagMAPClassifier 0.05 0.80 0.06) = 0.25 := by
    rw [diagErrorSum_def, diagCondErrorProb_apply hψ₀ hψ₁ _ false,
      diagCondErrorProb_apply hψ₀ hψ₁ _ true, ht, hf]
    norm_num
  exact ⟨hε, hψ₀, hψ₁, by norm_num, by norm_num, hpos_lt, huniq, ht, hsum⟩

end DiagnosticClassification

/-! ### Part 2: Beta–Bernoulli Predictive Classification and Repaired Classifier -/

section BetaBernoulliPrediction

/-- Number of positive class labels $S = \sum_{i=1}^n c_i$ in a labeled sample. -/
def samplePositiveCount {n : ℕ} (c : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if c i then 1 else 0

/-- Definitional unfolding of `samplePositiveCount`. -/
lemma samplePositiveCount_def {n : ℕ} (c : Fin n → Bool) :
    samplePositiveCount c = ∑ i : Fin n, if c i then 1 else 0 := by rfl

/-- `samplePositiveCount c` never exceeds the sample size $n$. -/
lemma samplePositiveCount_le {n : ℕ} (c : Fin n → Bool) : samplePositiveCount c ≤ n := by
  calc
    samplePositiveCount c = ∑ i : Fin n, (if c i then 1 else 0) := rfl
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
    _ = n := by simp

/-- Sample proportion $\bar{c} = n^{-1} \sum_{i=1}^n c_i$. -/
noncomputable def sampleMean {n : ℕ} (c : Fin n → Bool) : ℝ :=
  (n : ℝ)⁻¹ * (samplePositiveCount c : ℝ)

/-- Definitional unfolding of `sampleMean`. -/
lemma sampleMean_def {n : ℕ} (c : Fin n → Bool) :
    sampleMean c = (n : ℝ)⁻¹ * (samplePositiveCount c : ℝ) := by rfl

/-- When $n \ne 0$, $n \bar{c} = S$. -/
lemma mul_sampleMean {n : ℕ} (hn : n ≠ 0) (c : Fin n → Bool) :
    (n : ℝ) * sampleMean c = (samplePositiveCount c : ℝ) := by
  rw [sampleMean_def, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn)]

/-- When $n \ne 0$, $n (1 - \bar{c}) = n - S$. -/
lemma mul_one_sub_sampleMean {n : ℕ} (hn : n ≠ 0) (c : Fin n → Bool) :
    (n : ℝ) * (1 - sampleMean c) = ((n - samplePositiveCount c : ℕ) : ℝ) := by
  rw [mul_sub, mul_one, mul_sampleMean hn c, Nat.cast_sub (samplePositiveCount_le c)]

/-- Factorization of the i.i.d. sample likelihood into feature product and sufficient statistic
powers of $\epsilon$ and $1 - \epsilon$. -/
lemma prod_sample_bernoulli_density {𝓧 : Type*} {n : ℕ} (f₀ f₁ : 𝓧 → ℝ) (x : Fin n → 𝓧)
    (c : Fin n → Bool) (ε : ℝ) :
    (∏ i : Fin n, if c i then f₁ (x i) * ε else f₀ (x i) * (1 - ε)) =
      (∏ i : Fin n, if c i then f₁ (x i) else f₀ (x i)) *
        (ε ^ samplePositiveCount c * (1 - ε) ^ (n - samplePositiveCount c)) := by
  have hsplit : ∀ i : Fin n,
      (if c i then f₁ (x i) * ε else f₀ (x i) * (1 - ε)) =
        (if c i then f₁ (x i) else f₀ (x i)) *
          (ε ^ (if c i then 1 else 0) * (1 - ε) ^ (if c i then 0 else 1)) := fun i ↦ by
    cases c i <;> simp
  simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hadd : (∑ i : Fin n, if c i then 1 else 0) + (∑ i : Fin n, if c i then 0 else 1) = n := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ i : Fin n, ((if c i then 1 else 0) + (if c i then 0 else 1)) = ∑ _i : Fin n, 1 :=
        Finset.sum_congr rfl fun i _ ↦ by cases c i <;> rfl
      _ = n := by simp
  rw [← samplePositiveCount_def] at hadd ⊢
  rw [Nat.eq_sub_of_add_eq' hadd]

/-- Prior predictive distribution $q(c) = \int (1 - \epsilon)^{1 - c}\epsilon^c\,
\mathrm{d}\mathrm{Beta}(\alpha, \beta)(\epsilon)$. -/
noncomputable def betaBernoulliPriorPred (α β : ℝ) (c : Bool) : ℝ :=
  ∫ ε, (if c then ε else 1 - ε) ∂betaMeasure α β

/-- Definitional unfolding of `betaBernoulliPriorPred`. -/
lemma betaBernoulliPriorPred_def (α β : ℝ) :
    betaBernoulliPriorPred α β = fun c ↦ ∫ ε, (if c then ε else 1 - ε) ∂betaMeasure α β := by
  rfl

/-- Evaluation of `betaBernoulliPriorPred` at $c$. -/
@[simp, grind =] lemma betaBernoulliPriorPred_apply (α β : ℝ) (c : Bool) :
    betaBernoulliPriorPred α β c = ∫ ε, (if c then ε else 1 - ε) ∂betaMeasure α β := by rfl

private lemma integral_betaMeasure_eq_setIntegral_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (g : ℝ → ℝ) :
    ∫ ε, g ε ∂betaMeasure α β = ∫ ε in Set.Ioo (0 : ℝ) 1, g ε * betaPDFReal α β ε := by
  rw [TauCeti.Probability.integral_betaMeasure_eq hα hβ]
  have hind : (fun ε ↦ betaPDFReal α β ε • g ε) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun ε ↦ g ε * betaPDFReal α β ε) := by
    ext ε
    by_cases hε : ε ∈ Set.Ioo (0 : ℝ) 1
    · simp [hε, smul_eq_mul, mul_comm]
    · have h0 : betaPDFReal α β ε = 0 := by
        unfold betaPDFReal; split_ifs with hx
        · exact (hε hx).elim
        · rfl
      simp [hε, h0, smul_eq_mul]
  rw [hind, integral_indicator measurableSet_Ioo]

/-- Density-integral presentation of `betaBernoulliPriorPred` on $(0, 1)$. -/
lemma betaBernoulliPriorPred_eq_setIntegral {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (c : Bool) :
    betaBernoulliPriorPred α β c =
      ∫ ε in Set.Ioo (0 : ℝ) 1, (if c then ε else 1 - ε) * betaPDFReal α β ε :=
  integral_betaMeasure_eq_setIntegral_Ioo hα hβ _

/-- Under $\mathrm{Beta}(\alpha, \beta)$, the prior predictive probability of `true` is
$\alpha / (\alpha + \beta)$. -/
lemma betaBernoulliPriorPred_true {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaBernoulliPriorPred α β true = α / (α + β) := by
  simpa [betaBernoulliPriorPred] using TauCeti.Probability.integral_id_betaMeasure hα hβ

/-- Under $\mathrm{Beta}(\alpha, \beta)$, the prior predictive probability of `false` is
$\beta / (\alpha + \beta)$. -/
lemma betaBernoulliPriorPred_false {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaBernoulliPriorPred α β false = β / (α + β) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hint1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (betaMeasure α β) := integrable_const 1
  have hint_id : Integrable (fun ε : ℝ ↦ ε) (betaMeasure α β) := by
    simpa using TauCeti.Probability.integrable_pow_betaMeasure hα hβ 1
  have hmean := TauCeti.Probability.integral_id_betaMeasure hα hβ
  rw [betaBernoulliPriorPred_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [integral_sub hint1 hint_id, integral_const, probReal_univ, smul_eq_mul, mul_one, hmean]
  field_simp [(add_pos hα hβ).ne']; ring

/-- Strict positivity of `betaBernoulliPriorPred` for $\alpha, \beta > 0$. -/
lemma betaBernoulliPriorPred_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (c : Bool) :
    0 < betaBernoulliPriorPred α β c := by
  cases c
  · rw [betaBernoulliPriorPred_false hα hβ]; positivity
  · rw [betaBernoulliPriorPred_true hα hβ]; positivity

/-- Normalization of `betaBernoulliPriorPred` over `Bool`. -/
lemma betaBernoulliPriorPred_sum_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaBernoulliPriorPred α β false + betaBernoulliPriorPred α β true = 1 := by
  rw [betaBernoulliPriorPred_false hα hβ, betaBernoulliPriorPred_true hα hβ]
  field_simp [(add_pos hα hβ).ne']; ring

/-- `betaBernoulliPriorPred` defines a probability measure on `Bool`. -/
lemma isProbabilityMeasure_betaBernoulliPriorPred {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (densityMeasure Measure.count (betaBernoulliPriorPred α β)) :=
  isProbabilityMeasure_densityMeasure (fun c ↦ (betaBernoulliPriorPred_pos hα hβ c).le)
    (by rw [integral_bool_count]; exact betaBernoulliPriorPred_sum_eq_one hα hβ)

/-- Unnormalized posterior predictive weight of label $c \in \mathrm{Bool}$ given $S$ positives out
of $n$ observations and new feature $x_{\mathrm{new}}$. -/
noncomputable def betaBernoulliUnnormPost {𝓧 : Type*} (α β : ℝ) (n S : ℕ)
    (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) (c : Bool) : ℝ :=
  (if c then f₁ xNew else f₀ xNew) *
    ∫ ε in Set.Ioo (0 : ℝ) 1,
      ε ^ ((S + if c then 1 else 0 : ℕ) : ℝ) *
        (1 - ε) ^ ((n - S + if c then 0 else 1 : ℕ) : ℝ) * betaPDFReal α β ε

/-- Definitional unfolding of `betaBernoulliUnnormPost`. -/
lemma betaBernoulliUnnormPost_def {𝓧 : Type*} (α β : ℝ) (n S : ℕ)
    (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) :
    betaBernoulliUnnormPost α β n S f₀ f₁ xNew = fun c ↦
      (if c then f₁ xNew else f₀ xNew) *
        ∫ ε in Set.Ioo (0 : ℝ) 1,
          ε ^ ((S + if c then 1 else 0 : ℕ) : ℝ) *
            (1 - ε) ^ ((n - S + if c then 0 else 1 : ℕ) : ℝ) * betaPDFReal α β ε := by rfl

/-- Evaluation of `betaBernoulliUnnormPost` at $c$. -/
@[simp, grind =] lemma betaBernoulliUnnormPost_apply {𝓧 : Type*} (α β : ℝ) (n S : ℕ)
    (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) (c : Bool) :
    betaBernoulliUnnormPost α β n S f₀ f₁ xNew c =
      (if c then f₁ xNew else f₀ xNew) *
        ∫ ε in Set.Ioo (0 : ℝ) 1,
          ε ^ ((S + if c then 1 else 0 : ℕ) : ℝ) *
            (1 - ε) ^ ((n - S + if c then 0 else 1 : ℕ) : ℝ) * betaPDFReal α β ε := by rfl

/-- Equivalence between `betaBernoulliUnnormPost` and its `betaMeasure` expectation form. -/
lemma betaBernoulliUnnormPost_eq_integral_betaMeasure {𝓧 : Type*} {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) (c : Bool) :
    betaBernoulliUnnormPost α β n S f₀ f₁ xNew c =
      (if c then f₁ xNew else f₀ xNew) *
        ∫ ε, ε ^ ((S + if c then 1 else 0 : ℕ) : ℝ) *
          (1 - ε) ^ ((n - S + if c then 0 else 1 : ℕ) : ℝ) ∂betaMeasure α β := by
  rw [betaBernoulliUnnormPost_apply, integral_betaMeasure_eq_setIntegral_Ioo hα hβ]

/-- Natural-exponent form of `betaBernoulliUnnormPost` on $(0, 1)$. -/
lemma betaBernoulliUnnormPost_eq_natPow {𝓧 : Type*} (α β : ℝ) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ)
    (xNew : 𝓧) (c : Bool) :
    betaBernoulliUnnormPost α β n S f₀ f₁ xNew c =
      (if c then f₁ xNew else f₀ xNew) *
        ∫ ε in Set.Ioo (0 : ℝ) 1,
          ε ^ (S + if c then 1 else 0) * (1 - ε) ^ (n - S + if c then 0 else 1) *
            betaPDFReal α β ε := by
  rw [betaBernoulliUnnormPost_apply]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun ε _ ↦ by
    rw [Real.rpow_natCast, Real.rpow_natCast]

/-- Euler beta-quotient evaluation of `betaBernoulliUnnormPost`. -/
lemma betaBernoulliUnnormPost_eq_beta_div {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) (c : Bool) :
    betaBernoulliUnnormPost α β n S f₀ f₁ xNew c =
      (if c then f₁ xNew else f₀ xNew) *
        (ProbabilityTheory.beta (α + ((S + if c then 1 else 0 : ℕ) : ℝ))
          (β + ((n - S + if c then 0 else 1 : ℕ) : ℝ)) / ProbabilityTheory.beta α β) := by
  rw [betaBernoulliUnnormPost_eq_integral_betaMeasure hα hβ]
  exact congrArg _ (TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hα hβ
    (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg _))
    (add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)))

/-- Exact Gamma-function formula for `betaBernoulliUnnormPost`. -/
theorem betaBernoulliUnnormPost_eq_gamma {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n S : ℕ} (hS : S ≤ n) (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) (c : Bool) :
    betaBernoulliUnnormPost α β n S f₀ f₁ xNew c =
      (Real.Gamma (α + β) /
          (Real.Gamma α * Real.Gamma β * Real.Gamma (α + β + (n : ℝ) + 1))) *
        ((if c then f₁ xNew else f₀ xNew) *
          Real.Gamma (α + (S : ℝ) + if c then 1 else 0) *
          Real.Gamma (β + ((n - S : ℕ) : ℝ) + if c then 0 else 1)) := by
  rw [betaBernoulliUnnormPost_eq_beta_div hα hβ, ProbabilityTheory.beta, ProbabilityTheory.beta]
  have hsum_nat : (S + if c then 1 else 0) + (n - S + if c then 0 else 1) = n + 1 := by
    cases c <;> simp <;> omega
  have hsum_real : ((S + if c then 1 else 0 : ℕ) : ℝ) +
      ((n - S + if c then 0 else 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hsum_nat
  have harg_sum : α + ((S + if c then 1 else 0 : ℕ) : ℝ) +
      (β + ((n - S + if c then 0 else 1 : ℕ) : ℝ)) = α + β + (n : ℝ) + 1 := by linarith
  have harg_a : α + ((S + if c then 1 else 0 : ℕ) : ℝ) =
      α + (S : ℝ) + if c then 1 else 0 := by
    cases c
    · simp
    · simp; ring
  have harg_b : β + ((n - S + if c then 0 else 1 : ℕ) : ℝ) =
      β + ((n - S : ℕ) : ℝ) + if c then 0 else 1 := by
    cases c
    · simp; ring
    · simp
  rw [harg_sum, harg_a, harg_b]
  have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hΓβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hΓαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  have hΓn : Real.Gamma (α + β + (n : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp

/-- Positivity of `betaBernoulliUnnormPost` for positive shapes and feature densities. -/
lemma betaBernoulliUnnormPost_pos {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n S : ℕ} (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew)
    (c : Bool) : 0 < betaBernoulliUnnormPost α β n S f₀ f₁ xNew c := by
  rw [betaBernoulliUnnormPost_eq_gamma hα hβ hS]
  have hΓα := Real.Gamma_pos_of_pos hα
  have hΓβ := Real.Gamma_pos_of_pos hβ
  have hΓαβ := Real.Gamma_pos_of_pos (add_pos hα hβ)
  have hΓn := Real.Gamma_pos_of_pos (by positivity : 0 < α + β + (n : ℝ) + 1)
  have hΓ1 : 0 < Real.Gamma (α + (S : ℝ) + if c then 1 else 0) :=
    Real.Gamma_pos_of_pos (by cases c <;> simp only [↓reduceIte, Bool.false_eq_true] <;> positivity)
  have hΓ2 : 0 < Real.Gamma (β + ((n - S : ℕ) : ℝ) + if c then 0 else 1) :=
    Real.Gamma_pos_of_pos (by cases c <;> simp only [↓reduceIte, Bool.false_eq_true] <;> positivity)
  have hf : 0 < (if c then f₁ xNew else f₀ xNew) := by cases c <;> simp [hf₀, hf₁]
  positivity

/-- Normalized Beta–Bernoulli posterior predictive distribution on `Bool`. -/
noncomputable def betaBernoulliPostPred {𝓧 : Type*} (α β : ℝ) (n S : ℕ)
    (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) (c : Bool) : ℝ :=
  betaBernoulliUnnormPost α β n S f₀ f₁ xNew c /
    (betaBernoulliUnnormPost α β n S f₀ f₁ xNew false +
      betaBernoulliUnnormPost α β n S f₀ f₁ xNew true)

/-- Definitional unfolding of `betaBernoulliPostPred`. -/
lemma betaBernoulliPostPred_def {𝓧 : Type*} (α β : ℝ) (n S : ℕ)
    (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) :
    betaBernoulliPostPred α β n S f₀ f₁ xNew = fun c ↦
      betaBernoulliUnnormPost α β n S f₀ f₁ xNew c /
        (betaBernoulliUnnormPost α β n S f₀ f₁ xNew false +
          betaBernoulliUnnormPost α β n S f₀ f₁ xNew true) := by rfl

/-- Evaluation of `betaBernoulliPostPred` at $c$. -/
@[simp, grind =] lemma betaBernoulliPostPred_apply {𝓧 : Type*} (α β : ℝ) (n S : ℕ)
    (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) (c : Bool) :
    betaBernoulliPostPred α β n S f₀ f₁ xNew c =
      betaBernoulliUnnormPost α β n S f₀ f₁ xNew c /
        (betaBernoulliUnnormPost α β n S f₀ f₁ xNew false +
          betaBernoulliUnnormPost α β n S f₀ f₁ xNew true) := by rfl

/-- Strict positivity of `betaBernoulliPostPred`. -/
lemma betaBernoulliPostPred_pos {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n S : ℕ} (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew)
    (c : Bool) : 0 < betaBernoulliPostPred α β n S f₀ f₁ xNew c :=
  div_pos (betaBernoulliUnnormPost_pos hα hβ hS hf₀ hf₁ c)
    (add_pos (betaBernoulliUnnormPost_pos hα hβ hS hf₀ hf₁ false)
      (betaBernoulliUnnormPost_pos hα hβ hS hf₀ hf₁ true))

/-- Nonnegativity of `betaBernoulliPostPred`. -/
lemma betaBernoulliPostPred_nonneg {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n S : ℕ} (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew)
    (c : Bool) : 0 ≤ betaBernoulliPostPred α β n S f₀ f₁ xNew c :=
  (betaBernoulliPostPred_pos hα hβ hS hf₀ hf₁ c).le

/-- Normalization of `betaBernoulliPostPred` over `Bool`. -/
lemma betaBernoulliPostPred_sum_eq_one {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n S : ℕ} (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew)
    (hf₁ : 0 < f₁ xNew) :
    betaBernoulliPostPred α β n S f₀ f₁ xNew false +
      betaBernoulliPostPred α β n S f₀ f₁ xNew true = 1 := by
  have hden : betaBernoulliUnnormPost α β n S f₀ f₁ xNew false +
      betaBernoulliUnnormPost α β n S f₀ f₁ xNew true ≠ 0 :=
    (add_pos (betaBernoulliUnnormPost_pos hα hβ hS hf₀ hf₁ false)
      (betaBernoulliUnnormPost_pos hα hβ hS hf₀ hf₁ true)).ne'
  simp only [betaBernoulliPostPred_apply]; rw [← add_div, div_self hden]

/-- `betaBernoulliPostPred` induces a probability measure on `Bool`. -/
lemma isProbabilityMeasure_betaBernoulliPostPred {𝓧 : Type*} {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {n S : ℕ} (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew)
    (hf₁ : 0 < f₁ xNew) :
    IsProbabilityMeasure
      (densityMeasure Measure.count (betaBernoulliPostPred α β n S f₀ f₁ xNew)) :=
  isProbabilityMeasure_densityMeasure (betaBernoulliPostPred_nonneg hα hβ hS hf₀ hf₁)
    (by rw [integral_bool_count]; exact betaBernoulliPostPred_sum_eq_one hα hβ hS hf₀ hf₁)

/-- Derivation from a labeled sample `(xData, cData)`: normalizing the integrated full sample
likelihood yields `betaBernoulliPostPred` with $S = \mathrm{samplePositiveCount}(cData)$. -/
theorem betaBernoulliPostPred_eq_of_sample {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n : ℕ} (f₀ f₁ : 𝓧 → ℝ) (xData : Fin n → 𝓧) (cData : Fin n → Bool) (xNew : 𝓧)
    (hfData₀ : ∀ i, 0 < f₀ (xData i)) (hfData₁ : ∀ i, 0 < f₁ (xData i)) (c : Bool) :
    let jointWeight : Bool → ℝ := fun c' ↦
      ∫ ε, (∏ i : Fin n, if cData i then f₁ (xData i) * ε else f₀ (xData i) * (1 - ε)) *
        (if c' then f₁ xNew * ε else f₀ xNew * (1 - ε)) ∂betaMeasure α β
    jointWeight c / (jointWeight false + jointWeight true) =
      betaBernoulliPostPred α β n (samplePositiveCount cData) f₀ f₁ xNew c := by
  dsimp only
  let L : ℝ := ∏ i : Fin n, if cData i then f₁ (xData i) else f₀ (xData i)
  have hL_pos : 0 < L := Finset.prod_pos fun i _ ↦ by
    cases cData i <;> simp [hfData₀ i, hfData₁ i]
  have hjoint : ∀ c' : Bool,
      (∫ ε, (∏ i : Fin n, if cData i then f₁ (xData i) * ε else f₀ (xData i) * (1 - ε)) *
          (if c' then f₁ xNew * ε else f₀ xNew * (1 - ε)) ∂betaMeasure α β) =
        L * betaBernoulliUnnormPost α β n (samplePositiveCount cData) f₀ f₁ xNew c' := by
    intro c'
    rw [betaBernoulliUnnormPost_eq_integral_betaMeasure hα hβ, ← integral_const_mul,
      ← integral_const_mul]
    congr 1; ext ε
    rw [prod_sample_bernoulli_density]
    have hc' : (if c' then f₁ xNew * ε else f₀ xNew * (1 - ε)) =
        (if c' then f₁ xNew else f₀ xNew) *
          (ε ^ (if c' then 1 else 0) * (1 - ε) ^ (if c' then 0 else 1)) := by
      cases c' <;> simp
    rw [hc', Real.rpow_natCast, Real.rpow_natCast, pow_add, pow_add]
    ring
  rw [hjoint c, hjoint false, hjoint true, ← mul_add, betaBernoulliPostPred_apply,
    mul_div_mul_left _ _ hL_pos.ne']

/-- Posterior predictive odds ratio determining the MAP classifier. -/
noncomputable def mapPredRatio {𝓧 : Type*} (α β : ℝ) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ)
    (xNew : 𝓧) : ℝ :=
  (f₁ xNew / f₀ xNew) * ((α + (S : ℝ)) / (β + ((n - S : ℕ) : ℝ)))

/-- Definitional unfolding of `mapPredRatio`. -/
lemma mapPredRatio_def {𝓧 : Type*} (α β : ℝ) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) :
    mapPredRatio α β n S f₀ f₁ xNew =
      (f₁ xNew / f₀ xNew) * ((α + (S : ℝ)) / (β + ((n - S : ℕ) : ℝ))) := by rfl

/-- Positivity of `mapPredRatio`. -/
lemma mapPredRatio_pos {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n S : ℕ)
    {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew) :
    0 < mapPredRatio α β n S f₀ f₁ xNew := by unfold mapPredRatio; positivity

/-- Relative belief odds ratio determining the relative belief classifier. -/
noncomputable def rbPredRatio {𝓧 : Type*} (α β : ℝ) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ)
    (xNew : 𝓧) : ℝ :=
  (f₁ xNew / f₀ xNew) * (β * (α + (S : ℝ)) / (α * (β + ((n - S : ℕ) : ℝ))))

/-- Definitional unfolding of `rbPredRatio`. -/
lemma rbPredRatio_def {𝓧 : Type*} (α β : ℝ) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) :
    rbPredRatio α β n S f₀ f₁ xNew =
      (f₁ xNew / f₀ xNew) * (β * (α + (S : ℝ)) / (α * (β + ((n - S : ℕ) : ℝ)))) := by rfl

/-- Positivity of `rbPredRatio`. -/
lemma rbPredRatio_pos {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n S : ℕ)
    {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew) :
    0 < rbPredRatio α β n S f₀ f₁ xNew := by unfold rbPredRatio; positivity

/-- Relation `rbPredRatio = (β / α) * mapPredRatio`. -/
lemma rbPredRatio_eq_div_mul_mapPredRatio {𝓧 : Type*} (α β : ℝ) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ)
    (xNew : 𝓧) :
    rbPredRatio α β n S f₀ f₁ xNew = (β / α) * mapPredRatio α β n S f₀ f₁ xNew := by
  rw [rbPredRatio_def, mapPredRatio_def, div_eq_mul_inv (β * _), mul_inv_rev]; ring

/-- Exact quotient of `betaBernoulliPostPred` at `true` over `false` equals `mapPredRatio`. -/
theorem betaBernoulliPostPred_true_div_false {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n S : ℕ} (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew) :
    betaBernoulliPostPred α β n S f₀ f₁ xNew true /
        betaBernoulliPostPred α β n S f₀ f₁ xNew false =
      mapPredRatio α β n S f₀ f₁ xNew := by
  have hden_pos := add_pos (betaBernoulliUnnormPost_pos hα hβ hS hf₀ hf₁ false)
    (betaBernoulliUnnormPost_pos hα hβ hS hf₀ hf₁ true)
  rw [betaBernoulliPostPred_apply, betaBernoulliPostPred_apply,
    div_div_div_cancel_right₀ hden_pos.ne', betaBernoulliUnnormPost_eq_gamma hα hβ hS,
    betaBernoulliUnnormPost_eq_gamma hα hβ hS]
  have hΓα := Real.Gamma_pos_of_pos hα
  have hΓβ := Real.Gamma_pos_of_pos hβ
  have hΓαβ := Real.Gamma_pos_of_pos (add_pos hα hβ)
  have hΓn := Real.Gamma_pos_of_pos (by positivity : 0 < α + β + (n : ℝ) + 1)
  have hC_pos : 0 < Real.Gamma (α + β) /
      (Real.Gamma α * Real.Gamma β * Real.Gamma (α + β + (n : ℝ) + 1)) := by positivity
  rw [mul_div_mul_left _ _ hC_pos.ne']
  simp only [↓reduceIte, add_zero, Bool.false_eq_true]
  have hαS : 0 < α + (S : ℝ) := by positivity
  have hβnS : 0 < β + ((n - S : ℕ) : ℝ) := by positivity
  rw [Real.Gamma_add_one hαS.ne', Real.Gamma_add_one hβnS.ne']
  have hΓ1 : Real.Gamma (α + (S : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hαS).ne'
  have hΓ2 : Real.Gamma (β + ((n - S : ℕ) : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hβnS).ne'
  rw [mapPredRatio_def]; field_simp

/-- Exact quotient of relative belief ratios at `true` over `false` equals `rbPredRatio`. -/
theorem relativeBeliefRatio_betaBernoulli_true_div_false {𝓧 : Type*} {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {n S : ℕ} (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew)
    (hf₁ : 0 < f₁ xNew) :
    relativeBeliefRatio (betaBernoulliPriorPred α β)
        (betaBernoulliPostPred α β n S f₀ f₁ xNew) true /
      relativeBeliefRatio (betaBernoulliPriorPred α β)
        (betaBernoulliPostPred α β n S f₀ f₁ xNew) false =
      rbPredRatio α β n S f₀ f₁ xNew := by
  have hq0 := (betaBernoulliPostPred_pos hα hβ hS hf₀ hf₁ false).ne'
  have hαβ : α + β ≠ 0 := (add_pos hα hβ).ne'
  rw [relativeBeliefRatio_apply, relativeBeliefRatio_apply, betaBernoulliPriorPred_true hα hβ,
    betaBernoulliPriorPred_false hα hβ, rbPredRatio_eq_div_mul_mapPredRatio,
    ← betaBernoulliPostPred_true_div_false hα hβ hS hf₀ hf₁]
  field_simp

/-- Equivalence between `1 < mapPredRatio` and `postPred false < postPred true`. -/
theorem one_lt_mapPredRatio_iff {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {n S : ℕ}
    (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew) :
    1 < mapPredRatio α β n S f₀ f₁ xNew ↔
      betaBernoulliPostPred α β n S f₀ f₁ xNew false <
        betaBernoulliPostPred α β n S f₀ f₁ xNew true := by
  rw [← betaBernoulliPostPred_true_div_false hα hβ hS hf₀ hf₁,
    one_lt_div (betaBernoulliPostPred_pos hα hβ hS hf₀ hf₁ false)]

/-- Equivalence between `mapPredRatio < 1` and `postPred true < postPred false`. -/
theorem mapPredRatio_lt_one_iff {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {n S : ℕ}
    (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew) :
    mapPredRatio α β n S f₀ f₁ xNew < 1 ↔
      betaBernoulliPostPred α β n S f₀ f₁ xNew true <
        betaBernoulliPostPred α β n S f₀ f₁ xNew false := by
  rw [← betaBernoulliPostPred_true_div_false hα hβ hS hf₀ hf₁,
    div_lt_one (betaBernoulliPostPred_pos hα hβ hS hf₀ hf₁ false)]

private lemma rb_false_pos {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {n S : ℕ}
    (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew) :
    0 < relativeBeliefRatio (betaBernoulliPriorPred α β)
      (betaBernoulliPostPred α β n S f₀ f₁ xNew) false := by
  rw [relativeBeliefRatio_apply]
  exact div_pos (betaBernoulliPostPred_pos hα hβ hS hf₀ hf₁ false)
    (betaBernoulliPriorPred_pos hα hβ false)

/-- Equivalence between `1 < rbPredRatio` and `RB(false) < RB(true)`. -/
theorem one_lt_rbPredRatio_iff_lt {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {n S : ℕ}
    (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew) :
    1 < rbPredRatio α β n S f₀ f₁ xNew ↔
      relativeBeliefRatio (betaBernoulliPriorPred α β)
        (betaBernoulliPostPred α β n S f₀ f₁ xNew) false <
      relativeBeliefRatio (betaBernoulliPriorPred α β)
        (betaBernoulliPostPred α β n S f₀ f₁ xNew) true := by
  rw [← relativeBeliefRatio_betaBernoulli_true_div_false hα hβ hS hf₀ hf₁,
    one_lt_div (rb_false_pos hα hβ hS hf₀ hf₁)]

/-- Equivalence between `rbPredRatio < 1` and `RB(true) < RB(false)`. -/
theorem rbPredRatio_lt_one_iff_lt {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {n S : ℕ}
    (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew) :
    rbPredRatio α β n S f₀ f₁ xNew < 1 ↔
      relativeBeliefRatio (betaBernoulliPriorPred α β)
        (betaBernoulliPostPred α β n S f₀ f₁ xNew) true <
      relativeBeliefRatio (betaBernoulliPriorPred α β)
        (betaBernoulliPostPred α β n S f₀ f₁ xNew) false := by
  rw [← relativeBeliefRatio_betaBernoulli_true_div_false hα hβ hS hf₀ hf₁,
    div_lt_one (rb_false_pos hα hβ hS hf₀ hf₁)]

/-- Equivalence between `1 < rbPredRatio` and `1 < RB(true)`. -/
theorem one_lt_rbPredRatio_iff_one_lt_rb_true {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n S : ℕ} (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew) :
    1 < rbPredRatio α β n S f₀ f₁ xNew ↔
      1 < relativeBeliefRatio (betaBernoulliPriorPred α β)
        (betaBernoulliPostPred α β n S f₀ f₁ xNew) true := by
  rw [one_lt_rbPredRatio_iff_lt hα hβ hS hf₀ hf₁]
  have hp0 := betaBernoulliPriorPred_pos hα hβ false
  have hp1 := betaBernoulliPriorPred_pos hα hβ true
  have hpsum := betaBernoulliPriorPred_sum_eq_one hα hβ
  have hqsum := betaBernoulliPostPred_sum_eq_one hα hβ hS hf₀ hf₁
  have hp0_eq : betaBernoulliPriorPred α β false = 1 - betaBernoulliPriorPred α β true := by
    linarith
  have hq0_eq : betaBernoulliPostPred α β n S f₀ f₁ xNew false =
      1 - betaBernoulliPostPred α β n S f₀ f₁ xNew true := by linarith
  simp only [relativeBeliefRatio_apply]
  rw [div_lt_div_iff₀ hp0 hp1, one_lt_div hp1, hp0_eq, hq0_eq]
  constructor <;> intro <;> linarith

/-- MAP predictive classifier $c_{MAP}$ (`true` iff `mapPredRatio > 1`). -/
noncomputable def mapPredClassifier {𝓧 : Type*} (α β : ℝ) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ)
    (xNew : 𝓧) : Bool :=
  if 1 < mapPredRatio α β n S f₀ f₁ xNew then true else false

/-- Definitional unfolding of `mapPredClassifier`. -/
lemma mapPredClassifier_def {𝓧 : Type*} (α β : ℝ) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) :
    mapPredClassifier α β n S f₀ f₁ xNew =
      if 1 < mapPredRatio α β n S f₀ f₁ xNew then true else false := by rfl

/-- Repaired relative belief predictive classifier $c_{RB}$ (`true` iff `rbPredRatio > 1`). -/
noncomputable def rbPredClassifierRepaired {𝓧 : Type*} (α β : ℝ) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ)
    (xNew : 𝓧) : Bool :=
  if 1 < rbPredRatio α β n S f₀ f₁ xNew then true else false

/-- Definitional unfolding of `rbPredClassifierRepaired`. -/
lemma rbPredClassifierRepaired_def {𝓧 : Type*} (α β : ℝ) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ)
    (xNew : 𝓧) :
    rbPredClassifierRepaired α β n S f₀ f₁ xNew =
      if 1 < rbPredRatio α β n S f₀ f₁ xNew then true else false := by rfl

/-- Printed relative belief predictive classifier with reversed inequality (`rbPredRatio < 1`). -/
noncomputable def rbPredClassifierPrinted {𝓧 : Type*} (α β : ℝ) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ)
    (xNew : 𝓧) : Bool :=
  if rbPredRatio α β n S f₀ f₁ xNew < 1 then true else false

/-- Definitional unfolding of `rbPredClassifierPrinted`. -/
lemma rbPredClassifierPrinted_def {𝓧 : Type*} (α β : ℝ) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ)
    (xNew : 𝓧) :
    rbPredClassifierPrinted α β n S f₀ f₁ xNew =
      if rbPredRatio α β n S f₀ f₁ xNew < 1 then true else false := by rfl

/-- `mapPredClassifier` maximizes the Beta–Bernoulli posterior predictive probability. -/
theorem isMAPEstimate_mapPredClassifier {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n S : ℕ} (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew) :
    IsMAPEstimate (betaBernoulliPostPred α β n S f₀ f₁ xNew)
      (mapPredClassifier α β n S f₀ f₁ xNew) := by
  rw [mapPredClassifier_def]; split_ifs with hgt
  · exact isMAPEstimate_bool_true ((one_lt_mapPredRatio_iff hα hβ hS hf₀ hf₁).mp hgt).le
  · have hle : mapPredRatio α β n S f₀ f₁ xNew ≤ 1 := not_lt.mp hgt
    rw [← betaBernoulliPostPred_true_div_false hα hβ hS hf₀ hf₁,
      div_le_one (betaBernoulliPostPred_pos hα hβ hS hf₀ hf₁ false)] at hle
    exact isMAPEstimate_bool_false hle

/-- Away from exact ties (`mapPredRatio ≠ 1`), `mapPredClassifier` is the unique MAP estimate. -/
theorem isUniqueMAPEstimate_mapPredClassifier {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n S : ℕ} (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew)
    (hne : mapPredRatio α β n S f₀ f₁ xNew ≠ 1) :
    IsUniqueMAPEstimate (betaBernoulliPostPred α β n S f₀ f₁ xNew)
      (mapPredClassifier α β n S f₀ f₁ xNew) := by
  rw [mapPredClassifier_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_right (not_lt.mpr hlt.le)]
    exact isUniqueMAPEstimate_bool_false ((mapPredRatio_lt_one_iff hα hβ hS hf₀ hf₁).mp hlt)
  · rw [ite_eq_left hgt]
    exact isUniqueMAPEstimate_bool_true ((one_lt_mapPredRatio_iff hα hβ hS hf₀ hf₁).mp hgt)

/-- `rbPredClassifierRepaired` maximizes the Beta–Bernoulli relative belief ratio. -/
theorem isRelativeBeliefEstimate_rbPredClassifierRepaired {𝓧 : Type*} {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {n S : ℕ} (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew)
    (hf₁ : 0 < f₁ xNew) :
    IsRelativeBeliefEstimate (betaBernoulliPriorPred α β)
      (betaBernoulliPostPred α β n S f₀ f₁ xNew)
      (rbPredClassifierRepaired α β n S f₀ f₁ xNew) := by
  rw [isRelativeBeliefEstimate_iff, rbPredClassifierRepaired_def]
  intro c; split_ifs with hgt
  · cases c <;> [exact ((one_lt_rbPredRatio_iff_lt hα hβ hS hf₀ hf₁).mp hgt).le; exact le_rfl]
  · have hle : rbPredRatio α β n S f₀ f₁ xNew ≤ 1 := not_lt.mp hgt
    rw [← relativeBeliefRatio_betaBernoulli_true_div_false hα hβ hS hf₀ hf₁,
      div_le_one (rb_false_pos hα hβ hS hf₀ hf₁)] at hle
    cases c <;> [exact le_rfl; exact hle]

/-- Away from exact ties (`rbPredRatio ≠ 1`), `rbPredClassifierRepaired` is the unique relative
belief estimate. -/
theorem isUniqueRelativeBeliefEstimate_rbPredClassifierRepaired {𝓧 : Type*} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {n S : ℕ} (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧}
    (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew) (hne : rbPredRatio α β n S f₀ f₁ xNew ≠ 1) :
    IsUniqueRelativeBeliefEstimate (betaBernoulliPriorPred α β)
      (betaBernoulliPostPred α β n S f₀ f₁ xNew)
      (rbPredClassifierRepaired α β n S f₀ f₁ xNew) := by
  rw [isUniqueRelativeBeliefEstimate_iff]
  refine ⟨isRelativeBeliefEstimate_rbPredClassifierRepaired hα hβ hS hf₀ hf₁, fun c hc ↦ ?_⟩
  rw [rbPredClassifierRepaired_def] at hc ⊢
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ 1 < rbPredRatio α β n S f₀ f₁ xNew := not_lt.mpr hlt.le
    rw [ite_eq_right hnot] at hc ⊢
    cases c <;> [contradiction; exact (rbPredRatio_lt_one_iff_lt hα hβ hS hf₀ hf₁).mp hlt]
  · rw [ite_eq_left hgt] at hc ⊢
    cases c <;> [exact (one_lt_rbPredRatio_iff_lt hα hβ hS hf₀ hf₁).mp hgt; contradiction]

/-- Under $\alpha = \beta > 0$, `rbPredClassifierRepaired` and `mapPredClassifier` are identical.
-/
theorem rbPredClassifierRepaired_eq_map_of_eq {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hαβ : α = β)
    (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) :
    rbPredClassifierRepaired α β n S f₀ f₁ xNew = mapPredClassifier α β n S f₀ f₁ xNew := by
  have hratio : rbPredRatio α β n S f₀ f₁ xNew = mapPredRatio α β n S f₀ f₁ xNew := by
    rw [rbPredRatio_eq_div_mul_mapPredRatio, ← hαβ, div_self hα.ne', one_mul]
  rw [rbPredClassifierRepaired_def, mapPredClassifier_def, hratio]

/-- Whenever $0 < \alpha \le \beta$, $c_{MAP} \le c_{RB}$. -/
theorem mapPredClassifier_le_rbPredClassifierRepaired_of_le {𝓧 : Type*} {α β : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) :
    mapPredClassifier α β n S f₀ f₁ xNew ≤ rbPredClassifierRepaired α β n S f₀ f₁ xNew := by
  rw [mapPredClassifier_def, rbPredClassifierRepaired_def]
  split_ifs with hm hr
  · exact le_rfl
  · exfalso; apply hr
    rw [rbPredRatio_eq_div_mul_mapPredRatio]
    have h1 : 1 ≤ β / α := (one_le_div hα).mpr hαβ
    have hpos : 0 < mapPredRatio α β n S f₀ f₁ xNew := by linarith
    nlinarith
  · simp
  · exact le_rfl

/-- Special case $\alpha = 1 \le \beta$: $c_{MAP} \le c_{RB}$. -/
theorem mapPredClassifier_le_rbPredClassifierRepaired_of_alpha_one {𝓧 : Type*} {β : ℝ}
    (hβ : 1 ≤ β) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) :
    mapPredClassifier 1 β n S f₀ f₁ xNew ≤ rbPredClassifierRepaired 1 β n S f₀ f₁ xNew :=
  mapPredClassifier_le_rbPredClassifierRepaired_of_le one_pos hβ n S f₀ f₁ xNew

/-- Symmetric special case $0 < \alpha < 1$ and $\beta = 1$: $c_{MAP} \le c_{RB}$. -/
theorem mapPredClassifier_le_rbPredClassifierRepaired_of_beta_one {𝓧 : Type*} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (n S : ℕ) (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) :
    mapPredClassifier α 1 n S f₀ f₁ xNew ≤ rbPredClassifierRepaired α 1 n S f₀ f₁ xNew :=
  mapPredClassifier_le_rbPredClassifierRepaired_of_le hα hα1.le n S f₀ f₁ xNew

/-- Concrete counterexample disproving the printed `< 1` classification rule: on positive
normalized densities with $\alpha = \beta = 1, n = S = 1$, and $f_1(x_{\mathrm{new}}) /
f_0(x_{\mathrm{new}}) = 2$, `rbPredClassifierPrinted` neither maximizes the relative belief ratio
nor agrees with `mapPredClassifier`. -/
theorem exists_printed_predclass_not_rb_and_ne_map :
    ∃ (α β : ℝ) (n S : ℕ) (f₀ f₁ : Bool → ℝ) (xNew : Bool),
      0 < α ∧ 0 < β ∧ S ≤ n ∧ α = β ∧
      (∀ x, 0 < f₀ x) ∧ (∀ x, 0 < f₁ x) ∧
      (∫ x, f₀ x ∂Measure.count = 1) ∧ (∫ x, f₁ x ∂Measure.count = 1) ∧
      ¬ IsRelativeBeliefEstimate (betaBernoulliPriorPred α β)
          (betaBernoulliPostPred α β n S f₀ f₁ xNew)
          (rbPredClassifierPrinted α β n S f₀ f₁ xNew) ∧
      rbPredClassifierPrinted α β n S f₀ f₁ xNew ≠
        mapPredClassifier α β n S f₀ f₁ xNew := by
  let f₀ : Bool → ℝ := fun x ↦ if x then 1 / 3 else 2 / 3
  let f₁ : Bool → ℝ := fun x ↦ if x then 2 / 3 else 1 / 3
  refine ⟨1, 1, 1, 1, f₀, f₁, true, one_pos, one_pos, le_rfl, rfl,
    fun x ↦ by cases x <;> norm_num [f₀], fun x ↦ by cases x <;> norm_num [f₁],
    by rw [integral_bool_count]; norm_num [f₀],
    by rw [integral_bool_count]; norm_num [f₁], ?_, ?_⟩
  · have hratio : rbPredRatio 1 1 1 1 f₀ f₁ true = 4 := by
      rw [rbPredRatio_def]; norm_num [f₀, f₁]
    have hpr : rbPredClassifierPrinted 1 1 1 1 f₀ f₁ true = false := by
      rw [rbPredClassifierPrinted_def, hratio]; norm_num
    intro hrb
    have hcmp := isRelativeBeliefEstimate_iff.mp hrb true
    have hlt := (one_lt_rbPredRatio_iff_lt one_pos one_pos le_rfl
      (by norm_num [f₀] : 0 < f₀ true) (by norm_num [f₁] : 0 < f₁ true)).mp (by linarith)
    rw [hpr] at hcmp
    linarith
  · have hm : mapPredRatio 1 1 1 1 f₀ f₁ true = 4 := by
      rw [mapPredRatio_def]; norm_num [f₀, f₁]
    have hr : rbPredRatio 1 1 1 1 f₀ f₁ true = 4 := by
      rw [rbPredRatio_def]; norm_num [f₀, f₁]
    rw [rbPredClassifierPrinted_def, mapPredClassifier_def, hm, hr]
    norm_num

/-- Normalized pointwise conditional error-sum integrand for a predictive decision $d \in
\mathrm{Bool}$. -/
noncomputable def betaBernoulliPredErrorRisk {𝓧 : Type*} (α β : ℝ) (n S : ℕ)
    (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) (d : Bool) : ℝ :=
  (if d ≠ false then
    relativeBeliefRatio (betaBernoulliPriorPred α β)
      (betaBernoulliPostPred α β n S f₀ f₁ xNew) false else 0) +
  (if d ≠ true then
    relativeBeliefRatio (betaBernoulliPriorPred α β)
      (betaBernoulliPostPred α β n S f₀ f₁ xNew) true else 0)

/-- Definitional unfolding of `betaBernoulliPredErrorRisk`. -/
lemma betaBernoulliPredErrorRisk_def {𝓧 : Type*} (α β : ℝ) (n S : ℕ)
    (f₀ f₁ : 𝓧 → ℝ) (xNew : 𝓧) (d : Bool) :
    betaBernoulliPredErrorRisk α β n S f₀ f₁ xNew d =
      (if d ≠ false then
        relativeBeliefRatio (betaBernoulliPriorPred α β)
          (betaBernoulliPostPred α β n S f₀ f₁ xNew) false else 0) +
      (if d ≠ true then
        relativeBeliefRatio (betaBernoulliPriorPred α β)
          (betaBernoulliPostPred α β n S f₀ f₁ xNew) true else 0) := by rfl

/-- `rbPredClassifierRepaired` minimizes `betaBernoulliPredErrorRisk` over all $d \in
\mathrm{Bool}$. -/
theorem betaBernoulliPredErrorRisk_rb_le {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n S : ℕ} (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew)
    (d : Bool) :
    betaBernoulliPredErrorRisk α β n S f₀ f₁ xNew (rbPredClassifierRepaired α β n S f₀ f₁ xNew) ≤
      betaBernoulliPredErrorRisk α β n S f₀ f₁ xNew d := by
  have hrb := isRelativeBeliefEstimate_iff.mp
    (isRelativeBeliefEstimate_rbPredClassifierRepaired hα hβ hS hf₀ hf₁) d
  have hid : ∀ b : Bool,
      betaBernoulliPredErrorRisk α β n S f₀ f₁ xNew b =
        relativeBeliefRatio (betaBernoulliPriorPred α β)
          (betaBernoulliPostPred α β n S f₀ f₁ xNew) false +
        relativeBeliefRatio (betaBernoulliPriorPred α β)
          (betaBernoulliPostPred α β n S f₀ f₁ xNew) true -
        relativeBeliefRatio (betaBernoulliPriorPred α β)
          (betaBernoulliPostPred α β n S f₀ f₁ xNew) b := fun b ↦ by
    cases b <;> simp [betaBernoulliPredErrorRisk_def]
  rw [hid, hid]
  linarith

/-- Pointwise dominance of `rbPredClassifierRepaired` over `mapPredClassifier` in predictive
conditional error sum risk. -/
theorem betaBernoulliPredErrorRisk_rb_le_map {𝓧 : Type*} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n S : ℕ} (hS : S ≤ n) {f₀ f₁ : 𝓧 → ℝ} {xNew : 𝓧} (hf₀ : 0 < f₀ xNew) (hf₁ : 0 < f₁ xNew) :
    betaBernoulliPredErrorRisk α β n S f₀ f₁ xNew (rbPredClassifierRepaired α β n S f₀ f₁ xNew) ≤
      betaBernoulliPredErrorRisk α β n S f₀ f₁ xNew (mapPredClassifier α β n S f₀ f₁ xNew) :=
  betaBernoulliPredErrorRisk_rb_le hα hβ hS hf₀ hf₁ _

end BetaBernoulliPrediction

end Papers.arxiv_2406_08732
