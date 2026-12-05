module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stef Baas, Aleida Braaksma, Richard J.
   Boucherie, "Constrained Markov decision processes for response-adaptive procedures in
   clinical trials with binary outcomes", arXiv:2401.15694 (v1),
   https://arxiv.org/abs/2401.15694. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15694.Defs
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Bayesian Beta-Binomial Marginal Likelihoods and CMDP Change-of-Measure Reformulation

This module formalizes the Bayesian prior predictive model, marginal data likelihood
factorization, closed-form Beta-Binomial integral bridge, prior support characterization, and
change-of-measure Constrained Markov Decision Process (CMDP) reformulation for
`arXiv:2401.15694v1`. All results are proved unconditionally from standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15694.BetaPrior`, `Papers.arxiv_2401_15694.IsPosBetaPrior`,
  `Papers.arxiv_2401_15694.uniformBetaPrior`, `Papers.arxiv_2401_15694.betaPriorMeasure`:
  Arm-wise Beta prior hyperparameter pairs $(\tilde{s}_{a,0}, \tilde{f}_{a,0})$, positivity
  condition, uniform $\mathrm{Beta}(1, 1)$ prior, and canonical independent product measure
  $\Pi = \bigotimes_{a \in \{\mathrm{C}, \mathrm{D}\}} \mathrm{Beta}(\tilde{s}_{a,0},
  \tilde{f}_{a,0})$ on $\mathrm{Param}$.
* `Papers.arxiv_2401_15694.posteriorSuccesses`, `Papers.arxiv_2401_15694.posteriorFailures`,
  `Papers.arxiv_2401_15694.posteriorTrials`, `Papers.arxiv_2401_15694.posteriorSuccessProb`,
  `Papers.arxiv_2401_15694.betaPredictiveTransition`,
  `Papers.arxiv_2401_15694.predictiveStateProb`,
  `Papers.arxiv_2401_15694.posteriorMeanReward`:
  Conjugate posterior counts, predictive arm success probabilities, predictive state transitions
  and state distributions, and action-affine posterior mean step rewards.
* `Papers.arxiv_2401_15694.priorMarginalLikelihood`,
  `Papers.arxiv_2401_15694.priorStateProb`,
  `Papers.arxiv_2401_15694.priorStateProb_eq_pathWeight_mul_priorMarginalLikelihood`,
  `Papers.arxiv_2401_15694.isMarginalLikelihood_priorMarginalLikelihood`:
  Measure-integrated marginal data likelihood $q(\boldsymbol{x})$ and state distribution
  $\mathbb{P}^\pi(\boldsymbol{X}_t = \boldsymbol{x})$, their factorization through policy path
  weights $g_t^\pi(\boldsymbol{x})$, and the induced marginal likelihood conservation law.
* `Papers.arxiv_2401_15694.betaBinomialMarginalLikelihood`,
  `Papers.arxiv_2401_15694.priorMarginalLikelihood_betaPriorMeasure_eq`,
  `Papers.arxiv_2401_15694.priorStateProb_betaPriorMeasure_eq_predictiveStateProb`:
  Closed-form rising-factorial Beta-Binomial marginal likelihood and its exact equality with the
  Bochner integral against `betaPriorMeasure`, identifying measure-integrated state probabilities
  with recursive predictive state probabilities.
* `Papers.arxiv_2401_15694.priorExpectedTotalReward`,
  `Papers.arxiv_2401_15694.IsFeasibleMeasureCMDP`,
  `Papers.arxiv_2401_15694.IsOptimalMeasureCMDP`,
  `Papers.arxiv_2401_15694.measureCmdpOptimalValue`,
  `Papers.arxiv_2401_15694.isOptimalCMDP_iff_transformed`,
  `Papers.arxiv_2401_15694.isOptimalMeasureCMDP_iff_transformed`:
  Measure-level multi-prior CMDP problem and its single-prior change-of-measure equivalence under
  transformed constraint rewards $\tilde{r}_c$.

## Source correspondence

* Section 3.1 (`CMDP_for_RA_binary_arxiv.tex`,
  lines 294–323): `BetaPrior`, `betaPriorMeasure`, `posteriorSuccessProb`,
  `betaPredictiveTransition`, `predictiveStateProb`, `posteriorMeanReward`,
  `priorExpectedTotalReward`, `IsFeasibleMeasureCMDP`, `IsOptimalMeasureCMDP`,
  `measureCmdpOptimalValue`.
* Section 3.2, Lemma 4 (`\label{lemma:datalikelihood_Bernoulli_RA}`, lines 439–465):
  `priorMarginalLikelihood`, `priorStateProb`,
  `priorStateProb_eq_pathWeight_mul_priorMarginalLikelihood`,
  `constraintStateProb_eq_pathWeight_mul_constraintMarginalLikelihood`,
  `priorMarginalLikelihood_betaPriorMeasure_eq`.
* Section 3.2, Theorem 5 (`\label{thm:CMDP_reformulated}`, lines 469–488)
  and prior support remark (line 506): `expectedTotalReward_eq_transformedReward`,
  `isFeasibleCMDP_iff_transformed`, `isOptimalCMDP_iff_transformed`,
  `cmdpOptimalValue_eq_transformed`, `priorExpectedTotalReward_eq_transformedReward`,
  `isFeasibleMeasureCMDP_iff_transformed`, `isOptimalMeasureCMDP_iff_transformed`,
  `measureCmdpOptimalValue_eq_transformed`, `priorMarginalLikelihood_eq_zero_iff_ae_eq_zero`,
  `priorMarginalLikelihood_betaPriorMeasure_pos`, `abs_cont_betaPriorMeasure`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2401_15694

/-! ### 1. Beta Priors, Product Measure, and Predictive Transition Dynamics -/

/-- Independent arm-wise Beta prior hyperparameters $(\tilde{s}_{a,0}, \tilde{f}_{a,0})$
recording prior numbers of successes and failures for each treatment arm $a \in
\{\mathrm{C}, \mathrm{D}\}$. -/
@[ext]
structure BetaPrior where
  /-- Prior number of successes $\tilde{s}_{a,0}$ for treatment arm $a$. -/
  s0 : Arm → ℝ
  /-- Prior number of failures $\tilde{f}_{a,0}$ for treatment arm $a$. -/
  f0 : Arm → ℝ

/-- Positivity condition $\tilde{s}_{a,0} > 0$ and $\tilde{f}_{a,0} > 0$ for both treatment arms
$a \in \{\mathrm{C}, \mathrm{D}\}$, ensuring proper $\mathrm{Beta}(\tilde{s}_{a,0},
\tilde{f}_{a,0})$ prior distributions. -/
def IsPosBetaPrior (prior : BetaPrior) : Prop :=
  ∀ a : Arm, 0 < prior.s0 a ∧ 0 < prior.f0 a

theorem isPosBetaPrior_def (prior : BetaPrior) :
    IsPosBetaPrior prior ↔ ∀ a : Arm, 0 < prior.s0 a ∧ 0 < prior.f0 a := by rfl

@[simp, grind =]
theorem isPosBetaPrior_iff (prior : BetaPrior) :
    IsPosBetaPrior prior ↔
      (0 < prior.s0 .C ∧ 0 < prior.f0 .C) ∧ (0 < prior.s0 .D ∧ 0 < prior.f0 .D) := by
  rw [isPosBetaPrior_def]
  refine ⟨fun h ↦ ⟨h .C, h .D⟩, fun ⟨hC, hD⟩ a ↦ ?_⟩
  cases a
  · exact hC
  · exact hD

/-- Under `IsPosBetaPrior`, the prior success count $\tilde{s}_{a,0}$ is strictly positive. -/
theorem IsPosBetaPrior.s0_pos {prior : BetaPrior} (hprior : IsPosBetaPrior prior) (a : Arm) :
    0 < prior.s0 a := (isPosBetaPrior_def prior |>.mp hprior a).1

/-- Under `IsPosBetaPrior`, the prior failure count $\tilde{f}_{a,0}$ is strictly positive. -/
theorem IsPosBetaPrior.f0_pos {prior : BetaPrior} (hprior : IsPosBetaPrior prior) (a : Arm) :
    0 < prior.f0 a := (isPosBetaPrior_def prior |>.mp hprior a).2

/-- The uniform $\mathrm{Beta}(1, 1)$ prior assigning $\tilde{s}_{a,0} = \tilde{f}_{a,0} = 1$ to
both treatment arms. -/
def uniformBetaPrior : BetaPrior := ⟨fun _ ↦ 1, fun _ ↦ 1⟩

theorem uniformBetaPrior_def : uniformBetaPrior = ⟨fun _ ↦ 1, fun _ ↦ 1⟩ := by rfl

@[simp, grind =] theorem uniformBetaPrior_s0 (a : Arm) : uniformBetaPrior.s0 a = 1 := by rfl
@[simp, grind =] theorem uniformBetaPrior_f0 (a : Arm) : uniformBetaPrior.f0 a = 1 := by rfl

/-- The uniform $\mathrm{Beta}(1, 1)$ prior satisfies `IsPosBetaPrior`. -/
theorem isPosBetaPrior_uniformBetaPrior : IsPosBetaPrior uniformBetaPrior := by simp

/-- Canonical independent product measure $\Pi = \bigotimes_{a \in \{\mathrm{C}, \mathrm{D}\}}
\mathrm{Beta}(\tilde{s}_{a,0}, \tilde{f}_{a,0})$ on $\mathrm{Param} = \mathrm{Arm} \to
\mathbb{R}$. -/
noncomputable def betaPriorMeasure (prior : BetaPrior) : MeasureTheory.Measure Param :=
  MeasureTheory.Measure.pi (fun a : Arm ↦
    ProbabilityTheory.betaMeasure (prior.s0 a) (prior.f0 a))

theorem betaPriorMeasure_def (prior : BetaPrior) :
    betaPriorMeasure prior =
      MeasureTheory.Measure.pi (fun a : Arm ↦
        ProbabilityTheory.betaMeasure (prior.s0 a) (prior.f0 a)) := by rfl

private theorem sigmaFinite_betaMeasure_all (α β : ℝ) :
    MeasureTheory.SigmaFinite (ProbabilityTheory.betaMeasure α β) := by
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
  exact MeasureTheory.SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ENNReal.ofReal_ne_top)

/-- Under `IsPosBetaPrior`, `betaPriorMeasure prior` is a probability measure on `Param`. -/
theorem isProbabilityMeasure_betaPriorMeasure {prior : BetaPrior}
    (hprior : IsPosBetaPrior prior) :
    MeasureTheory.IsProbabilityMeasure (betaPriorMeasure prior) := by
  have _ : ∀ a : Arm, MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.betaMeasure (prior.s0 a) (prior.f0 a)) :=
    fun a ↦ ProbabilityTheory.isProbabilityMeasureBeta (hprior.s0_pos a) (hprior.f0_pos a)
  rw [betaPriorMeasure_def]; infer_instance

/-- Almost every parameter vector drawn from `betaPriorMeasure prior` lies in $(0, 1)^2$. -/
theorem ae_mem_Ioo_betaPriorMeasure (prior : BetaPrior) :
    ∀ᵐ θ ∂betaPriorMeasure prior, ∀ a : Arm, θ a ∈ Set.Ioo (0 : ℝ) 1 := by
  let μ : Arm → MeasureTheory.Measure ℝ :=
    fun a ↦ ProbabilityTheory.betaMeasure (prior.s0 a) (prior.f0 a)
  have _ : ∀ a : Arm, MeasureTheory.SigmaFinite (μ a) :=
    fun a ↦ sigmaFinite_betaMeasure_all (prior.s0 a) (prior.f0 a)
  rw [betaPriorMeasure_def]
  have hcoord : ∀ a : Arm, ∀ᵐ θ ∂MeasureTheory.Measure.pi μ, θ a ∈ Set.Ioo (0 : ℝ) 1 := fun a ↦
    (MeasureTheory.Measure.tendsto_eval_ae_ae (μ := μ) (i := a)).eventually
      (TauCeti.Probability.ae_mem_Ioo_betaMeasure (prior.s0 a) (prior.f0 a))
  filter_upwards [hcoord .C, hcoord .D] with θ hC hD a
  cases a
  · exact hC
  · exact hD

/-- Almost every parameter vector under `betaPriorMeasure prior` belongs to $[0, 1]^2$. -/
theorem ae_isArmProb_betaPriorMeasure (prior : BetaPrior) :
    ∀ᵐ θ ∂betaPriorMeasure prior, IsArmProb θ := by
  filter_upwards [ae_mem_Ioo_betaPriorMeasure prior] with θ hθ
  exact isArmProb_def θ |>.mpr fun a ↦ ⟨(hθ a).1.le, (hθ a).2.le⟩

/-- Posterior effective success count $\tilde{s}_a(\boldsymbol{x}) = s_a(\boldsymbol{x}) +
\tilde{s}_{a,0}$ for arm $a$ in state $\boldsymbol{x}$. -/
def posteriorSuccesses (prior : BetaPrior) (x : ArmCounts) (a : Arm) : ℝ :=
  (x.s a : ℝ) + prior.s0 a

theorem posteriorSuccesses_def (prior : BetaPrior) (x : ArmCounts) (a : Arm) :
    posteriorSuccesses prior x a = (x.s a : ℝ) + prior.s0 a := by rfl

@[simp]
theorem posteriorSuccesses_initialCounts (prior : BetaPrior) (a : Arm) :
    posteriorSuccesses prior initialCounts a = prior.s0 a := by
  cases a <;> simp [posteriorSuccesses_def]

/-- Under `IsPosBetaPrior`, `posteriorSuccesses` is strictly positive at every state. -/
theorem posteriorSuccesses_pos {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    (x : ArmCounts) (a : Arm) : 0 < posteriorSuccesses prior x a := by
  rw [posteriorSuccesses_def]
  linarith [Nat.cast_nonneg (α := ℝ) (x.s a), hprior.s0_pos a]

/-- Posterior effective failure count $\tilde{f}_a(\boldsymbol{x}) = n_a(\boldsymbol{x}) -
s_a(\boldsymbol{x}) + \tilde{f}_{a,0}$ for arm $a$ in state $\boldsymbol{x}$. -/
def posteriorFailures (prior : BetaPrior) (x : ArmCounts) (a : Arm) : ℝ :=
  (x.n a : ℝ) - (x.s a : ℝ) + prior.f0 a

theorem posteriorFailures_def (prior : BetaPrior) (x : ArmCounts) (a : Arm) :
    posteriorFailures prior x a = (x.n a : ℝ) - (x.s a : ℝ) + prior.f0 a := by rfl

@[simp]
theorem posteriorFailures_initialCounts (prior : BetaPrior) (a : Arm) :
    posteriorFailures prior initialCounts a = prior.f0 a := by
  cases a <;> simp [posteriorFailures_def]

/-- Under `IsPosBetaPrior` and $s_a(\boldsymbol{x}) \le n_a(\boldsymbol{x})$,
`posteriorFailures` is strictly positive. -/
theorem posteriorFailures_pos {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    {x : ArmCounts} {a : Arm} (hs : x.s a ≤ x.n a) :
    0 < posteriorFailures prior x a := by
  rw [posteriorFailures_def]
  linarith [show (x.s a : ℝ) ≤ (x.n a : ℝ) from Nat.cast_le.mpr hs, hprior.f0_pos a]

/-- Posterior effective trial count $\tilde{n}_a(\boldsymbol{x}) = n_a(\boldsymbol{x}) +
\tilde{s}_{a,0} + \tilde{f}_{a,0}$ for arm $a$ in state $\boldsymbol{x}$. -/
def posteriorTrials (prior : BetaPrior) (x : ArmCounts) (a : Arm) : ℝ :=
  (x.n a : ℝ) + prior.s0 a + prior.f0 a

theorem posteriorTrials_def (prior : BetaPrior) (x : ArmCounts) (a : Arm) :
    posteriorTrials prior x a = (x.n a : ℝ) + prior.s0 a + prior.f0 a := by rfl

@[simp]
theorem posteriorTrials_initialCounts (prior : BetaPrior) (a : Arm) :
    posteriorTrials prior initialCounts a = prior.s0 a + prior.f0 a := by
  cases a <;> simp [posteriorTrials_def]

/-- Under `IsPosBetaPrior`, `posteriorTrials` is strictly positive at every state. -/
theorem posteriorTrials_pos {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    (x : ArmCounts) (a : Arm) : 0 < posteriorTrials prior x a := by
  rw [posteriorTrials_def]
  linarith [Nat.cast_nonneg (α := ℝ) (x.n a), hprior.s0_pos a, hprior.f0_pos a]

/-- Posterior successes and failures sum to `posteriorTrials`. -/
theorem posteriorSuccesses_add_posteriorFailures (prior : BetaPrior) (x : ArmCounts) (a : Arm) :
    posteriorSuccesses prior x a + posteriorFailures prior x a =
      posteriorTrials prior x a := by
  rw [posteriorSuccesses_def, posteriorFailures_def, posteriorTrials_def]; ring

/-- Posterior mean success probability $\tilde{s}_a(\boldsymbol{x}) /
\tilde{n}_a(\boldsymbol{x})$ for arm $a$ in state $\boldsymbol{x}$ under a conjugate Beta
prior. -/
noncomputable def posteriorSuccessProb (prior : BetaPrior) (x : ArmCounts) (a : Arm) : ℝ :=
  posteriorSuccesses prior x a / posteriorTrials prior x a

theorem posteriorSuccessProb_def (prior : BetaPrior) (x : ArmCounts) (a : Arm) :
    posteriorSuccessProb prior x a =
      posteriorSuccesses prior x a / posteriorTrials prior x a := by rfl

/-- Under `IsPosBetaPrior`, `posteriorSuccessProb` is strictly positive at every state. -/
theorem posteriorSuccessProb_pos {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    (x : ArmCounts) (a : Arm) : 0 < posteriorSuccessProb prior x a :=
  div_pos (posteriorSuccesses_pos hprior x a) (posteriorTrials_pos hprior x a)

/-- Under `IsPosBetaPrior`, `posteriorSuccessProb` is nonnegative at every state. -/
theorem posteriorSuccessProb_nonneg {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    (x : ArmCounts) (a : Arm) : 0 ≤ posteriorSuccessProb prior x a :=
  (posteriorSuccessProb_pos hprior x a).le

/-- Complement identity $1 - \tilde{s}_a(\boldsymbol{x}) / \tilde{n}_a(\boldsymbol{x}) =
\tilde{f}_a(\boldsymbol{x}) / \tilde{n}_a(\boldsymbol{x})$ under `IsPosBetaPrior`. -/
theorem one_sub_posteriorSuccessProb_eq {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    (x : ArmCounts) (a : Arm) :
    1 - posteriorSuccessProb prior x a =
      posteriorFailures prior x a / posteriorTrials prior x a := by
  have hne : posteriorTrials prior x a ≠ 0 := ne_of_gt (posteriorTrials_pos hprior x a)
  rw [posteriorSuccessProb_def, one_sub_div hne,
    ← posteriorSuccesses_add_posteriorFailures prior x a]
  ring

/-- Whenever $s_a(\boldsymbol{x}) \le n_a(\boldsymbol{x})$ and `IsPosBetaPrior` holds,
`posteriorSuccessProb` is strictly less than $1$. -/
theorem posteriorSuccessProb_lt_one {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    {x : ArmCounts} {a : Arm} (hs : x.s a ≤ x.n a) :
    posteriorSuccessProb prior x a < 1 := by
  have hpos : 0 < 1 - posteriorSuccessProb prior x a := by
    rw [one_sub_posteriorSuccessProb_eq hprior x a]
    exact div_pos (posteriorFailures_pos hprior hs) (posteriorTrials_pos hprior x a)
  linarith

/-- On any epoch state space $\mathcal{X}_t$, `posteriorSuccessProb` is at most $1$ under
`IsPosBetaPrior`. -/
theorem posteriorSuccessProb_le_one_of_mem_stateSpaceAt {prior : BetaPrior}
    (hprior : IsPosBetaPrior prior) {t : ℕ} {x : ArmCounts} (hx : x ∈ stateSpaceAt t) (a : Arm) :
    posteriorSuccessProb prior x a ≤ 1 :=
  (posteriorSuccessProb_lt_one hprior (ArmCounts.s_le_n_of_mem_stateSpaceAt hx a)).le

/-- Prior predictive one-step state transition probability $q(\boldsymbol{x}_{t+1},
\boldsymbol{x}_t, \delta_t)$ obtained by integrating the Bernoulli transition kernel against the
independent Beta prior. -/
noncomputable def betaPredictiveTransition (prior : BetaPrior)
    (xNext x : ArmCounts) (δ : ℝ) : ℝ :=
  if xNext = x + deltaSuccess .C then δ * posteriorSuccessProb prior x .C
  else if xNext = x + deltaFailure .C then δ * (1 - posteriorSuccessProb prior x .C)
  else if xNext = x + deltaSuccess .D then (1 - δ) * posteriorSuccessProb prior x .D
  else if xNext = x + deltaFailure .D then (1 - δ) * (1 - posteriorSuccessProb prior x .D)
  else 0

theorem betaPredictiveTransition_def (prior : BetaPrior) (xNext x : ArmCounts) (δ : ℝ) :
    betaPredictiveTransition prior xNext x δ =
      if xNext = x + deltaSuccess .C then δ * posteriorSuccessProb prior x .C
      else if xNext = x + deltaFailure .C then δ * (1 - posteriorSuccessProb prior x .C)
      else if xNext = x + deltaSuccess .D then (1 - δ) * posteriorSuccessProb prior x .D
      else if xNext = x + deltaFailure .D then (1 - δ) * (1 - posteriorSuccessProb prior x .D)
      else 0 := by rfl

private lemma increments_distinct (x : ArmCounts) :
    (x + deltaSuccess .C ≠ x + deltaFailure .C) ∧
    (x + deltaSuccess .C ≠ x + deltaSuccess .D) ∧
    (x + deltaSuccess .C ≠ x + deltaFailure .D) ∧
    (x + deltaFailure .C ≠ x + deltaSuccess .D) ∧
    (x + deltaFailure .C ≠ x + deltaFailure .D) ∧
    (x + deltaSuccess .D ≠ x + deltaFailure .D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [ArmCounts.ext_iff] at h

/-- `betaPredictiveTransition` vanishes when transitioning from $\boldsymbol{x} \in
\mathcal{X}_t$ outside $\mathcal{X}_{t+1}$. -/
theorem betaPredictiveTransition_eq_zero_of_not_mem (prior : BetaPrior)
    {t : ℕ} {x xNext : ArmCounts} (hx : x ∈ stateSpaceAt t)
    (hxNext : xNext ∉ stateSpaceAt (t + 1)) (δ : ℝ) :
    betaPredictiveTransition prior xNext x δ = 0 := by
  have hsC : xNext ≠ x + deltaSuccess .C :=
    fun h ↦ hxNext (h ▸ add_deltaSuccess_mem_stateSpaceAt hx .C)
  have hfC : xNext ≠ x + deltaFailure .C :=
    fun h ↦ hxNext (h ▸ add_deltaFailure_mem_stateSpaceAt hx .C)
  have hsD : xNext ≠ x + deltaSuccess .D :=
    fun h ↦ hxNext (h ▸ add_deltaSuccess_mem_stateSpaceAt hx .D)
  have hfD : xNext ≠ x + deltaFailure .D :=
    fun h ↦ hxNext (h ▸ add_deltaFailure_mem_stateSpaceAt hx .D)
  simp only [betaPredictiveTransition_def, hsC, hfC, hsD, hfD, ↓reduceIte]

/-- Nonnegativity of `betaPredictiveTransition` for $\boldsymbol{x} \in \mathcal{X}_t$ and
$\delta \in [0, 1]$ under `IsPosBetaPrior`. -/
theorem betaPredictiveTransition_nonneg {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    {t : ℕ} {x : ArmCounts} (hx : x ∈ stateSpaceAt t) (xNext : ArmCounts)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ betaPredictiveTransition prior xNext x δ := by
  rw [betaPredictiveTransition_def]
  split_ifs
  · exact mul_nonneg hδ.1 (posteriorSuccessProb_nonneg hprior x .C)
  · exact mul_nonneg hδ.1
      (sub_nonneg.mpr (posteriorSuccessProb_le_one_of_mem_stateSpaceAt hprior hx .C))
  · exact mul_nonneg (sub_nonneg.mpr hδ.2) (posteriorSuccessProb_nonneg hprior x .D)
  · exact mul_nonneg (sub_nonneg.mpr hδ.2)
      (sub_nonneg.mpr (posteriorSuccessProb_le_one_of_mem_stateSpaceAt hprior hx .D))
  · exact le_rfl

/-- One-step conditional expectation formula under `betaPredictiveTransition` from
$\boldsymbol{x} \in \mathcal{X}_t$. -/
theorem sum_betaPredictiveTransition_mul (prior : BetaPrior)
    {t : ℕ} {x : ArmCounts} (hx : x ∈ stateSpaceAt t) (δ : ℝ) (f : ArmCounts → ℝ) :
    ∑ xNext ∈ stateSpaceAt (t + 1), betaPredictiveTransition prior xNext x δ * f xNext =
      δ * posteriorSuccessProb prior x .C * f (x + deltaSuccess .C) +
      δ * (1 - posteriorSuccessProb prior x .C) * f (x + deltaFailure .C) +
      (1 - δ) * posteriorSuccessProb prior x .D * f (x + deltaSuccess .D) +
      (1 - δ) * (1 - posteriorSuccessProb prior x .D) * f (x + deltaFailure .D) := by
  have hsplit : ∀ xNext ∈ stateSpaceAt (t + 1),
      betaPredictiveTransition prior xNext x δ * f xNext =
        (if xNext = x + deltaSuccess .C then
          δ * posteriorSuccessProb prior x .C * f xNext else 0) +
        (if xNext = x + deltaFailure .C then
          δ * (1 - posteriorSuccessProb prior x .C) * f xNext else 0) +
        (if xNext = x + deltaSuccess .D then
          (1 - δ) * posteriorSuccessProb prior x .D * f xNext else 0) +
        (if xNext = x + deltaFailure .D then
          (1 - δ) * (1 - posteriorSuccessProb prior x .D) * f xNext else 0) := by
    intro xNext _
    rw [betaPredictiveTransition_def]
    by_cases c1 : xNext = x + deltaSuccess .C
    · subst c1; rcases increments_distinct x with ⟨h12, h13, h14, _, _, _⟩
      simp only [↓reduceIte, h12, h13, h14, add_zero]
    · by_cases c2 : xNext = x + deltaFailure .C
      · subst c2; rcases increments_distinct x with ⟨_, _, _, h23, h24, _⟩
        simp only [c1, ↓reduceIte, h23, h24, zero_add, add_zero]
      · by_cases c3 : xNext = x + deltaSuccess .D
        · subst c3; rcases increments_distinct x with ⟨_, _, _, _, _, h34⟩
          simp only [c1, c2, ↓reduceIte, h34, zero_add, add_zero]
        · by_cases c4 : xNext = x + deltaFailure .D
          · subst c4; simp only [c1, c2, c3, ↓reduceIte, zero_add]
          · simp only [c1, c2, c3, c4, ↓reduceIte, zero_mul, add_zero]
  rw [Finset.sum_congr rfl hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq',
    add_deltaSuccess_mem_stateSpaceAt hx .C, add_deltaFailure_mem_stateSpaceAt hx .C,
    add_deltaSuccess_mem_stateSpaceAt hx .D, add_deltaFailure_mem_stateSpaceAt hx .D, ↓reduceIte]

/-- `betaPredictiveTransition` sums to $1$ over $\mathcal{X}_{t+1}$ for every $\boldsymbol{x}
\in \mathcal{X}_t$. -/
theorem sum_betaPredictiveTransition_eq_one (prior : BetaPrior)
    {t : ℕ} {x : ArmCounts} (hx : x ∈ stateSpaceAt t) (δ : ℝ) :
    ∑ xNext ∈ stateSpaceAt (t + 1), betaPredictiveTransition prior xNext x δ = 1 := by
  have h := sum_betaPredictiveTransition_mul prior hx δ (fun _ ↦ 1)
  simp only [mul_one] at h; linarith

/-- Recursive prior predictive state probability distribution over decision epochs under Beta
prior `prior` and Markov policy $\pi$. -/
noncomputable def predictiveStateProb (prior : BetaPrior) (π : MarkovPolicy) :
    ℕ → ArmCounts → ℝ
  | 0, x => if x = initialCounts then 1 else 0
  | t + 1, xNext =>
    ∑ x ∈ stateSpaceAt t,
      predictiveStateProb prior π t x * betaPredictiveTransition prior xNext x (π x)

@[simp]
theorem predictiveStateProb_zero (prior : BetaPrior) (π : MarkovPolicy) (x : ArmCounts) :
    predictiveStateProb prior π 0 x = if x = initialCounts then 1 else 0 := by rfl

theorem predictiveStateProb_succ (prior : BetaPrior) (π : MarkovPolicy)
    (t : ℕ) (xNext : ArmCounts) :
    predictiveStateProb prior π (t + 1) xNext =
      ∑ x ∈ stateSpaceAt t,
        predictiveStateProb prior π t x * betaPredictiveTransition prior xNext x (π x) := by rfl

/-- `predictiveStateProb` vanishes outside $\mathcal{X}_t$. -/
theorem predictiveStateProb_eq_zero_of_not_mem (prior : BetaPrior) (π : MarkovPolicy)
    {t : ℕ} {x : ArmCounts} (hx : x ∉ stateSpaceAt t) :
    predictiveStateProb prior π t x = 0 := by
  cases t with
  | zero => rw [stateSpaceAt_zero, Finset.mem_singleton] at hx; simp [hx]
  | succ t =>
    rw [predictiveStateProb_succ]
    refine Finset.sum_eq_zero (fun xPrev hxPrev ↦ ?_)
    rw [betaPredictiveTransition_eq_zero_of_not_mem prior hxPrev hx, mul_zero]

/-- Nonnegativity of `predictiveStateProb` under `IsPosBetaPrior` and admissible $\pi$ with
$p \le 1$. -/
theorem predictiveStateProb_nonneg {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    {p : ℝ} {π : MarkovPolicy} (hp : p ≤ 1) (hπ : IsAdmissiblePolicy p π)
    (t : ℕ) (x : ArmCounts) : 0 ≤ predictiveStateProb prior π t x := by
  induction t generalizing x with
  | zero => simp only [predictiveStateProb_zero]; split_ifs <;> linarith
  | succ t ih =>
    rw [predictiveStateProb_succ]
    exact Finset.sum_nonneg fun xPrev hxPrev ↦ mul_nonneg (ih xPrev)
      (betaPredictiveTransition_nonneg hprior hxPrev x ⟨hπ.nonneg hp xPrev, hπ.le_one hp xPrev⟩)

/-- At every epoch $t$, `predictiveStateProb` sums to $1$ over $\mathcal{X}_t$. -/
theorem sum_predictiveStateProb_eq_one (prior : BetaPrior) (π : MarkovPolicy) (t : ℕ) :
    ∑ x ∈ stateSpaceAt t, predictiveStateProb prior π t x = 1 := by
  induction t with
  | zero => simp [stateSpaceAt_zero]
  | succ t ih =>
    simp_rw [predictiveStateProb_succ]; rw [Finset.sum_comm]
    have h1 : ∀ x ∈ stateSpaceAt t,
        ∑ xNext ∈ stateSpaceAt (t + 1),
          predictiveStateProb prior π t x * betaPredictiveTransition prior xNext x (π x) =
        predictiveStateProb prior π t x := fun x hx ↦ by
      rw [← Finset.mul_sum, sum_betaPredictiveTransition_eq_one prior hx (π x), mul_one]
    rw [Finset.sum_congr rfl h1, ih]

/-- Posterior mean step reward $r(\boldsymbol{x}_t, \delta_t) =
\delta_t \tilde{s}_{\mathrm{C}}(\boldsymbol{x}_t) / \tilde{n}_{\mathrm{C}}(\boldsymbol{x}_t) +
(1 - \delta_t) \tilde{s}_{\mathrm{D}}(\boldsymbol{x}_t) /
\tilde{n}_{\mathrm{D}}(\boldsymbol{x}_t)$ for non-terminal epochs $n(\boldsymbol{x}_t) < n$, and
$0$ at and beyond horizon $n$. -/
noncomputable def posteriorMeanReward (n : ℕ) (prior : BetaPrior)
    (x : ArmCounts) (δ : ℝ) : ℝ :=
  if x.totalAllocations < n then
    δ * posteriorSuccessProb prior x .C + (1 - δ) * posteriorSuccessProb prior x .D
  else 0

theorem posteriorMeanReward_def (n : ℕ) (prior : BetaPrior) (x : ArmCounts) (δ : ℝ) :
    posteriorMeanReward n prior x δ =
      if x.totalAllocations < n then
        δ * posteriorSuccessProb prior x .C + (1 - δ) * posteriorSuccessProb prior x .D
      else 0 := by rfl

theorem posteriorMeanReward_of_lt {n : ℕ} (prior : BetaPrior) {x : ArmCounts}
    (hx : x.totalAllocations < n) (δ : ℝ) :
    posteriorMeanReward n prior x δ =
      δ * posteriorSuccessProb prior x .C + (1 - δ) * posteriorSuccessProb prior x .D := by
  simp only [posteriorMeanReward_def, hx, ↓reduceIte]

theorem posteriorMeanReward_of_ge {n : ℕ} (prior : BetaPrior) {x : ArmCounts}
    (hx : n ≤ x.totalAllocations) (δ : ℝ) :
    posteriorMeanReward n prior x δ = 0 := by
  simp only [posteriorMeanReward_def, not_lt_of_ge hx, ↓reduceIte]

/-- At terminal horizon $\boldsymbol{x} \in \mathcal{X}_n$, `posteriorMeanReward` vanishes. -/
@[simp]
theorem posteriorMeanReward_of_mem_stateSpaceAt_self {n : ℕ} (prior : BetaPrior)
    {x : ArmCounts} (hx : x ∈ stateSpaceAt n) (δ : ℝ) :
    posteriorMeanReward n prior x δ = 0 :=
  posteriorMeanReward_of_ge prior
    (le_of_eq (ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx).symm) δ

/-- Nonnegativity of `posteriorMeanReward` under `IsPosBetaPrior` and $\delta \in [0, 1]$. -/
theorem posteriorMeanReward_nonneg {n : ℕ} {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    (x : ArmCounts) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ posteriorMeanReward n prior x δ := by
  rw [posteriorMeanReward_def]
  split_ifs
  · exact add_nonneg (mul_nonneg hδ.1 (posteriorSuccessProb_nonneg hprior x .C))
      (mul_nonneg (sub_nonneg.mpr hδ.2) (posteriorSuccessProb_nonneg hprior x .D))
  · exact le_rfl

/-- `posteriorMeanReward` is action-affine at every state and action-independent on
$\mathcal{X}_n$. -/
theorem isActionAffine_posteriorMeanReward (n : ℕ) (prior : BetaPrior) :
    IsActionAffine n (posteriorMeanReward n prior) := by
  rw [isActionAffine_def]
  refine ⟨fun x ↦ ?_, fun x hx δ₁ δ₂ ↦ ?_⟩
  · by_cases hlt : x.totalAllocations < n
    · refine ⟨posteriorSuccessProb prior x .C - posteriorSuccessProb prior x .D,
        posteriorSuccessProb prior x .D, fun δ ↦ ?_⟩
      rw [posteriorMeanReward_of_lt prior hlt]; ring
    · exact ⟨0, 0, fun δ ↦ by simp [posteriorMeanReward_of_ge prior (le_of_not_gt hlt)]⟩
  · simp [hx]

/-! ### 2. Marginal Likelihood Factorization and Exact Beta-Binomial Integral Bridge -/

/-- Prior marginal data likelihood $q(\boldsymbol{x}) = \int \prod_{a \in \{\mathrm{C},
\mathrm{D}\}} \theta_a^{s_a(\boldsymbol{x})} (1 - \theta_a)^{n_a(\boldsymbol{x}) -
s_a(\boldsymbol{x})} \, \Pi(d\boldsymbol{\theta})$ integrated against a measure $\mu$ on
`Param`. -/
noncomputable def priorMarginalLikelihood (μ : MeasureTheory.Measure Param)
    (x : ArmCounts) : ℝ :=
  ∫ θ, bernoulliLikelihood θ x ∂μ

theorem priorMarginalLikelihood_def (μ : MeasureTheory.Measure Param) (x : ArmCounts) :
    priorMarginalLikelihood μ x = ∫ θ, bernoulliLikelihood θ x ∂μ := by rfl

/-- Under any probability measure $\mu$ on `Param`, the marginal likelihood at $\boldsymbol{X}_0$
equals $1$. -/
@[simp]
theorem priorMarginalLikelihood_initialCounts (μ : MeasureTheory.Measure Param)
    [MeasureTheory.IsProbabilityMeasure μ] :
    priorMarginalLikelihood μ initialCounts = 1 := by
  simp [priorMarginalLikelihood_def]

/-- For any measure $\mu$ supported a.e. on $[0, 1]^2$, `priorMarginalLikelihood` is
nonnegative. -/
theorem priorMarginalLikelihood_nonneg {μ : MeasureTheory.Measure Param}
    (hμ : ∀ᵐ θ ∂μ, IsArmProb θ) (x : ArmCounts) :
    0 ≤ priorMarginalLikelihood μ x := by
  rw [priorMarginalLikelihood_def]
  refine MeasureTheory.integral_nonneg_of_ae ?_
  filter_upwards [hμ] with θ hθ using bernoulliLikelihood_nonneg hθ x

/-- Prior-integrated state probability $\mathbb{P}^\pi(\boldsymbol{X}_t = \boldsymbol{x}) =
\int \mathbb{P}^\pi_{\boldsymbol{\theta}}(\boldsymbol{X}_t = \boldsymbol{x}) \,
\Pi(d\boldsymbol{\theta})$ under prior measure $\mu$ and Markov policy $\pi$. -/
noncomputable def priorStateProb (μ : MeasureTheory.Measure Param) (π : MarkovPolicy)
    (t : ℕ) (x : ArmCounts) : ℝ :=
  ∫ θ, stateProb θ π t x ∂μ

theorem priorStateProb_def (μ : MeasureTheory.Measure Param) (π : MarkovPolicy)
    (t : ℕ) (x : ArmCounts) :
    priorStateProb μ π t x = ∫ θ, stateProb θ π t x ∂μ := by rfl

@[simp]
theorem priorStateProb_zero (μ : MeasureTheory.Measure Param)
    [MeasureTheory.IsProbabilityMeasure μ] (π : MarkovPolicy) (x : ArmCounts) :
    priorStateProb μ π 0 x = if x = initialCounts then 1 else 0 := by
  rw [priorStateProb_def]; simp only [stateProb_zero]; split_ifs <;> simp

/-- Bayesian data likelihood factorization: $\mathbb{P}^\pi(\boldsymbol{X}_t = \boldsymbol{x}) =
g_t^\pi(\boldsymbol{x}) q(\boldsymbol{x})$ for every measure $\mu$ on `Param`. -/
theorem priorStateProb_eq_pathWeight_mul_priorMarginalLikelihood
    (μ : MeasureTheory.Measure Param) (π : MarkovPolicy) (t : ℕ) (x : ArmCounts) :
    priorStateProb μ π t x = pathWeight π t x * priorMarginalLikelihood μ x := by
  rw [priorStateProb_def, priorMarginalLikelihood_def]
  simp_rw [stateProb_eq_pathWeight_mul_bernoulliLikelihood]
  exact MeasureTheory.integral_const_mul (pathWeight π t x) (fun θ ↦ bernoulliLikelihood θ x)

/-- Constraint-prior data likelihood factorization: $\mathbb{P}_c^\pi(\boldsymbol{X}_t =
\boldsymbol{x}) = g_t^\pi(\boldsymbol{x}) q_c(\boldsymbol{x})$ for every constraint prior
$\mu_c$. -/
theorem constraintStateProb_eq_pathWeight_mul_constraintMarginalLikelihood {C : Type*}
    (μc : C → MeasureTheory.Measure Param) (c : C) (π : MarkovPolicy) (t : ℕ)
    (x : ArmCounts) :
    priorStateProb (μc c) π t x = pathWeight π t x * priorMarginalLikelihood (μc c) x :=
  priorStateProb_eq_pathWeight_mul_priorMarginalLikelihood (μc c) π t x

private theorem measurable_bernoulliLikelihood (x : ArmCounts) :
    Measurable (fun θ : Param ↦ bernoulliLikelihood θ x) := by
  simp only [bernoulliLikelihood_def]
  refine Finset.measurable_prod Finset.univ fun a _ ↦ ?_
  exact ((measurable_pi_apply a).pow_const (x.s a)).mul
    ((measurable_const.sub (measurable_pi_apply a)).pow_const (x.n a - x.s a))

private theorem bernoulliLikelihood_le_one {θ : Param} (hθ : IsArmProb θ) (x : ArmCounts) :
    bernoulliLikelihood θ x ≤ 1 := by
  rw [bernoulliLikelihood_def, prod_arm]
  have hf : ∀ a : Arm, (θ a) ^ (x.s a) * (1 - θ a) ^ (x.n a - x.s a) ≤ 1 := fun a ↦ by
    calc (θ a) ^ (x.s a) * (1 - θ a) ^ (x.n a - x.s a)
        ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (hθ.nonneg a) (hθ.le_one a))
            (pow_le_one₀ (hθ.one_sub_nonneg a) (sub_le_self 1 (hθ.nonneg a)))
            (pow_nonneg (hθ.one_sub_nonneg a) _) zero_le_one
      _ = 1 := one_mul 1
  calc ((θ .C) ^ (x.s .C) * (1 - θ .C) ^ (x.n .C - x.s .C)) *
         ((θ .D) ^ (x.s .D) * (1 - θ .D) ^ (x.n .D - x.s .D))
      ≤ 1 * 1 := mul_le_mul (hf .C) (hf .D)
          (mul_nonneg (pow_nonneg (hθ.nonneg .D) _) (pow_nonneg (hθ.one_sub_nonneg .D) _))
          zero_le_one
    _ = 1 := one_mul 1

/-- Under any finite measure $\mu$ supported a.e. on $[0, 1]^2$, `bernoulliLikelihood · x` is
Bochner integrable. -/
theorem bernoulliLikelihood_integrable {μ : MeasureTheory.Measure Param}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : ∀ᵐ θ ∂μ, IsArmProb θ) (x : ArmCounts) :
    MeasureTheory.Integrable (fun θ ↦ bernoulliLikelihood θ x) μ := by
  refine MeasureTheory.Integrable.of_bound
    (measurable_bernoulliLikelihood x).aestronglyMeasurable 1 ?_
  filter_upwards [hμ] with θ hθ
  rw [Real.norm_of_nonneg (bernoulliLikelihood_nonneg hθ x)]
  exact bernoulliLikelihood_le_one hθ x

/-- Every probability measure $\mu$ on `Param` supported a.e. on $[0, 1]^2$ induces a marginal
likelihood satisfying `IsMarginalLikelihood n (priorMarginalLikelihood μ)`. -/
theorem isMarginalLikelihood_priorMarginalLikelihood (n : ℕ)
    (μ : MeasureTheory.Measure Param) [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : ∀ᵐ θ ∂μ, IsArmProb θ) :
    IsMarginalLikelihood n (priorMarginalLikelihood μ) := by
  rw [isMarginalLikelihood_def]
  refine ⟨priorMarginalLikelihood_initialCounts μ,
    fun x _ ↦ priorMarginalLikelihood_nonneg hμ x, fun x hx a ↦ ?_⟩
  rcases mem_nonTerminalStateSpace.mp hx with ⟨hsC, hsD, _⟩
  rw [priorMarginalLikelihood_def, priorMarginalLikelihood_def, priorMarginalLikelihood_def,
    ← MeasureTheory.integral_add (bernoulliLikelihood_integrable hμ (x + deltaSuccess a))
      (bernoulliLikelihood_integrable hμ (x + deltaFailure a))]
  refine congrArg (fun f : Param → ℝ ↦ ∫ θ, f θ ∂μ) (funext fun θ ↦ ?_)
  rw [bernoulliLikelihood_add_deltaSuccess, bernoulliLikelihood_add_deltaFailure θ a hsC hsD]
  ring

/-- Closed-form Beta-Binomial prior marginal likelihood given by the product over both arms of
rising-factorial Beta ratios. -/
noncomputable def betaBinomialMarginalLikelihood (prior : BetaPrior) (x : ArmCounts) : ℝ :=
  ∏ a : Arm,
    ((∏ i ∈ Finset.range (x.s a), (prior.s0 a + (i : ℝ))) *
      (∏ j ∈ Finset.range (x.n a - x.s a), (prior.f0 a + (j : ℝ)))) /
    (∏ k ∈ Finset.range (x.n a), (prior.s0 a + prior.f0 a + (k : ℝ)))

theorem betaBinomialMarginalLikelihood_def (prior : BetaPrior) (x : ArmCounts) :
    betaBinomialMarginalLikelihood prior x =
      ∏ a : Arm,
        ((∏ i ∈ Finset.range (x.s a), (prior.s0 a + (i : ℝ))) *
          (∏ j ∈ Finset.range (x.n a - x.s a), (prior.f0 a + (j : ℝ)))) /
        (∏ k ∈ Finset.range (x.n a), (prior.s0 a + prior.f0 a + (k : ℝ))) := by rfl

@[simp]
theorem betaBinomialMarginalLikelihood_initialCounts (prior : BetaPrior) :
    betaBinomialMarginalLikelihood prior initialCounts = 1 := by
  rw [betaBinomialMarginalLikelihood_def, prod_arm]; simp

/-- Under `IsPosBetaPrior`, `betaBinomialMarginalLikelihood` is strictly positive everywhere. -/
theorem betaBinomialMarginalLikelihood_pos {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    (x : ArmCounts) : 0 < betaBinomialMarginalLikelihood prior x := by
  rw [betaBinomialMarginalLikelihood_def]
  refine Finset.prod_pos fun a _ ↦ div_pos (mul_pos ?_ ?_) ?_
  · exact Finset.prod_pos fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i, hprior.s0_pos a]
  · exact Finset.prod_pos fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j, hprior.f0_pos a]
  · exact Finset.prod_pos fun k _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k, hprior.s0_pos a, hprior.f0_pos a]

private lemma div_mul_helper₁ (a b c d e : ℝ) :
    (a * b * c) / (d * e) = (a * c / d) * (b / e) := by
  rw [div_mul_div_comm]; congr 1; ring

private lemma div_mul_helper₂ (a b c d e : ℝ) :
    (a * (b * c)) / (d * e) = (a * b / d) * (c / e) := by
  rw [div_mul_div_comm, mul_assoc]

/-- Adding $\partial\boldsymbol{s}_a$ multiplies `betaBinomialMarginalLikelihood` by
`posteriorSuccessProb prior x a`. -/
theorem betaBinomialMarginalLikelihood_add_deltaSuccess (prior : BetaPrior)
    (x : ArmCounts) (a : Arm) :
    betaBinomialMarginalLikelihood prior (x + deltaSuccess a) =
      betaBinomialMarginalLikelihood prior x * posteriorSuccessProb prior x a := by
  rw [betaBinomialMarginalLikelihood_def, betaBinomialMarginalLikelihood_def,
    prod_arm, prod_arm, posteriorSuccessProb_def, posteriorSuccesses_def, posteriorTrials_def]
  cases a
  · simp only [ArmCounts.s_C, ArmCounts.n_C, ArmCounts.s_D, ArmCounts.n_D,
      deltaSuccess_C, add_sC, add_nC, add_sD, add_nD, add_zero, Nat.succ_sub_succ_eq_sub,
      Finset.prod_range_succ]
    rw [div_mul_helper₁, show (x.sC : ℝ) + prior.s0 .C = prior.s0 .C + (x.sC : ℝ) by ring]; ring
  · simp only [ArmCounts.s_C, ArmCounts.n_C, ArmCounts.s_D, ArmCounts.n_D,
      deltaSuccess_D, add_sC, add_nC, add_sD, add_nD, add_zero, Nat.succ_sub_succ_eq_sub,
      Finset.prod_range_succ]
    rw [div_mul_helper₁, show (x.sD : ℝ) + prior.s0 .D = prior.s0 .D + (x.sD : ℝ) by ring]; ring

/-- Adding $\partial\boldsymbol{f}_a$ multiplies `betaBinomialMarginalLikelihood` by
$1 - \mathrm{posteriorSuccessProb}(\mathrm{prior}, \boldsymbol{x}, a)$ under `IsPosBetaPrior`
when $s_{\mathrm{C}} \le n_{\mathrm{C}}$ and $s_{\mathrm{D}} \le n_{\mathrm{D}}$. -/
theorem betaBinomialMarginalLikelihood_add_deltaFailure {prior : BetaPrior}
    (hprior : IsPosBetaPrior prior) {x : ArmCounts} (a : Arm)
    (hsC : x.sC ≤ x.nC) (hsD : x.sD ≤ x.nD) :
    betaBinomialMarginalLikelihood prior (x + deltaFailure a) =
      betaBinomialMarginalLikelihood prior x * (1 - posteriorSuccessProb prior x a) := by
  rw [one_sub_posteriorSuccessProb_eq hprior x a,
    betaBinomialMarginalLikelihood_def, betaBinomialMarginalLikelihood_def,
    prod_arm, prod_arm, posteriorFailures_def, posteriorTrials_def]
  cases a
  · have hsub : x.nC + 1 - x.sC = x.nC - x.sC + 1 := by omega
    have hcast : ((x.nC - x.sC : ℕ) : ℝ) = (x.nC : ℝ) - (x.sC : ℝ) := Nat.cast_sub hsC
    have hcomm : (x.nC : ℝ) - (x.sC : ℝ) + prior.f0 .C =
        prior.f0 .C + ((x.nC : ℝ) - (x.sC : ℝ)) := by ring
    simp only [ArmCounts.s_C, ArmCounts.n_C, ArmCounts.s_D, ArmCounts.n_D,
      deltaFailure_C, add_sC, add_nC, add_sD, add_nD, add_zero, hsub,
      Finset.prod_range_succ, hcast]
    rw [div_mul_helper₂, hcomm]; ring
  · have hsub : x.nD + 1 - x.sD = x.nD - x.sD + 1 := by omega
    have hcast : ((x.nD - x.sD : ℕ) : ℝ) = (x.nD : ℝ) - (x.sD : ℝ) := Nat.cast_sub hsD
    have hcomm : (x.nD : ℝ) - (x.sD : ℝ) + prior.f0 .D =
        prior.f0 .D + ((x.nD : ℝ) - (x.sD : ℝ)) := by ring
    simp only [ArmCounts.s_C, ArmCounts.n_C, ArmCounts.s_D, ArmCounts.n_D,
      deltaFailure_D, add_sC, add_nC, add_sD, add_nD, add_zero, hsub,
      Finset.prod_range_succ, hcast]
    rw [div_mul_helper₂, hcomm]; ring

/-- Under `IsPosBetaPrior`, `betaBinomialMarginalLikelihood prior` satisfies
`IsMarginalLikelihood n`. -/
theorem isMarginalLikelihood_betaBinomialMarginalLikelihood {prior : BetaPrior}
    (hprior : IsPosBetaPrior prior) (n : ℕ) :
    IsMarginalLikelihood n (betaBinomialMarginalLikelihood prior) := by
  rw [isMarginalLikelihood_def]
  refine ⟨betaBinomialMarginalLikelihood_initialCounts prior,
    fun x _ ↦ (betaBinomialMarginalLikelihood_pos hprior x).le, fun x hx a ↦ ?_⟩
  rcases mem_nonTerminalStateSpace.mp hx with ⟨hsC, hsD, _⟩
  rw [betaBinomialMarginalLikelihood_add_deltaSuccess,
    betaBinomialMarginalLikelihood_add_deltaFailure hprior a hsC hsD]
  ring

private theorem beta_add_nat_left_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (s : ℕ) :
    ProbabilityTheory.beta (α + (s : ℝ)) β / ProbabilityTheory.beta α β =
      (∏ i ∈ Finset.range s, (α + (i : ℝ))) /
        (∏ k ∈ Finset.range s, (α + β + (k : ℝ))) := by
  induction s with
  | zero => simp [div_self (ne_of_gt (ProbabilityTheory.beta_pos hα hβ))]
  | succ s ih =>
    have hαs : α + (s : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have hαsβ : α + (s : ℝ) + β ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have hstep : α + ((s + 1 : ℕ) : ℝ) = α + (s : ℝ) + 1 := by push_cast; ring
    rw [hstep, ProbabilityTheory.beta_add_one_left hαs hαsβ,
      mul_div_assoc, ih, Finset.prod_range_succ, Finset.prod_range_succ, div_mul_div_comm]
    congr 1 <;> ring

private theorem beta_add_nat_div_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (s f : ℕ) :
    ProbabilityTheory.beta (α + (s : ℝ)) (β + (f : ℝ)) / ProbabilityTheory.beta α β =
      ((∏ i ∈ Finset.range s, (α + (i : ℝ))) *
        (∏ j ∈ Finset.range f, (β + (j : ℝ)))) /
      (∏ k ∈ Finset.range (s + f), (α + β + (k : ℝ))) := by
  induction f with
  | zero => simpa using beta_add_nat_left_div hα hβ s
  | succ f ih =>
    have hβf : β + (f : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) f]
    have hsum : β + (f : ℝ) + (α + (s : ℝ)) ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) f]
    have hstep : β + ((f + 1 : ℕ) : ℝ) = β + (f : ℝ) + 1 := by push_cast; ring
    have hcomm : ProbabilityTheory.beta (α + (s : ℝ)) (β + (f : ℝ) + 1) =
        (β + (f : ℝ)) / (α + β + ((s + f : ℕ) : ℝ)) *
          ProbabilityTheory.beta (α + (s : ℝ)) (β + (f : ℝ)) := by
      rw [ProbabilityTheory.beta_comm, ProbabilityTheory.beta_add_one_left hβf hsum,
        ProbabilityTheory.beta_comm (β + (f : ℝ))]
      congr 2; push_cast; ring
    rw [hstep, hcomm, mul_div_assoc, ih, show s + (f + 1) = (s + f) + 1 by omega,
      Finset.prod_range_succ (fun j ↦ β + (j : ℝ)) f,
      Finset.prod_range_succ (fun k ↦ α + β + (k : ℝ)) (s + f), div_mul_div_comm]
    congr 1 <;> ring

/-- Exact Beta-Binomial integral bridge: under any positive Beta prior `prior` and count vector
$\boldsymbol{x}$ with $s_{\mathrm{C}} \le n_{\mathrm{C}}$ and $s_{\mathrm{D}} \le n_{\mathrm{D}}$,
the Bochner integral `priorMarginalLikelihood (betaPriorMeasure prior) x` equals the closed-form
`betaBinomialMarginalLikelihood prior x`. -/
theorem priorMarginalLikelihood_betaPriorMeasure_eq {prior : BetaPrior}
    (hprior : IsPosBetaPrior prior) {x : ArmCounts} (hsC : x.sC ≤ x.nC) (hsD : x.sD ≤ x.nD) :
    priorMarginalLikelihood (betaPriorMeasure prior) x =
      betaBinomialMarginalLikelihood prior x := by
  let μ : Arm → MeasureTheory.Measure ℝ :=
    fun a ↦ ProbabilityTheory.betaMeasure (prior.s0 a) (prior.f0 a)
  have _ : ∀ a : Arm, MeasureTheory.SigmaFinite (μ a) :=
    fun a ↦ sigmaFinite_betaMeasure_all (prior.s0 a) (prior.f0 a)
  rw [priorMarginalLikelihood_def, betaPriorMeasure_def, betaBinomialMarginalLikelihood_def]
  simp_rw [bernoulliLikelihood_def]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun a (u : ℝ) ↦ u ^ (x.s a) * (1 - u) ^ (x.n a - x.s a)) (μ := μ)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hsa : x.s a ≤ x.n a := by cases a <;> simp [hsC, hsD]
  have hs0 : 0 < prior.s0 a := hprior.s0_pos a
  have hf0 : 0 < prior.f0 a := hprior.f0_pos a
  simp_rw [← Real.rpow_natCast]
  rw [TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hs0 hf0
      (by positivity) (by positivity),
    beta_add_nat_div_beta hs0 hf0 (x.s a) (x.n a - x.s a), Nat.add_sub_of_le hsa]

/-- On $\mathcal{X}_{<n}$, `marginalPredictiveTransition` associated with
`betaBinomialMarginalLikelihood prior` coincides with `betaPredictiveTransition prior`. -/
theorem marginalPredictiveTransition_betaBinomial_eq_betaPredictiveTransition
    {n : ℕ} {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    {x : ArmCounts} (hx : x ∈ nonTerminalStateSpace n) (xNext : ArmCounts) (δ : ℝ) :
    marginalPredictiveTransition (betaBinomialMarginalLikelihood prior) xNext x δ =
      betaPredictiveTransition prior xNext x δ := by
  rcases mem_nonTerminalStateSpace.mp hx with ⟨hsC, hsD, _⟩
  have hpos : 0 < betaBinomialMarginalLikelihood prior x :=
    betaBinomialMarginalLikelihood_pos hprior x
  rw [marginalPredictiveTransition_def, betaPredictiveTransition_def]
  simp only [hpos, ↓reduceIte, betaBinomialMarginalLikelihood_add_deltaSuccess,
    betaBinomialMarginalLikelihood_add_deltaFailure hprior _ hsC hsD,
    mul_div_cancel_left₀ _ (ne_of_gt hpos)]

/-- On $\mathcal{X}_{<n}$, `marginalPredictiveTransition` associated with
`priorMarginalLikelihood (betaPriorMeasure prior)` coincides with
`betaPredictiveTransition prior`. -/
theorem marginalPredictiveTransition_betaPriorMeasure_eq_betaPredictiveTransition
    {n : ℕ} {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    {x : ArmCounts} (hx : x ∈ nonTerminalStateSpace n) (xNext : ArmCounts) (δ : ℝ) :
    marginalPredictiveTransition (priorMarginalLikelihood (betaPriorMeasure prior)) xNext x δ =
      betaPredictiveTransition prior xNext x δ := by
  rcases mem_nonTerminalStateSpace.mp hx with ⟨hsC, hsD, _⟩
  rw [marginalPredictiveTransition_def,
    priorMarginalLikelihood_betaPriorMeasure_eq hprior hsC hsD,
    priorMarginalLikelihood_betaPriorMeasure_eq hprior (by simp; omega) (by simp; omega),
    priorMarginalLikelihood_betaPriorMeasure_eq hprior (by simp; omega) (by simp; omega),
    priorMarginalLikelihood_betaPriorMeasure_eq hprior (by simp; omega) (by simp; omega),
    priorMarginalLikelihood_betaPriorMeasure_eq hprior (by simp; omega) (by simp; omega),
    ← marginalPredictiveTransition_def,
    marginalPredictiveTransition_betaBinomial_eq_betaPredictiveTransition hprior hx]

/-- Under `IsPosBetaPrior`, `priorStateProb (betaPriorMeasure prior) π t x` coincides at every
epoch $t$ and state $\boldsymbol{x}$ with the recursive `predictiveStateProb prior π t x`. -/
theorem priorStateProb_betaPriorMeasure_eq_predictiveStateProb
    {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    (π : MarkovPolicy) (t : ℕ) (x : ArmCounts) :
    priorStateProb (betaPriorMeasure prior) π t x = predictiveStateProb prior π t x := by
  have _ : MeasureTheory.IsProbabilityMeasure (betaPriorMeasure prior) :=
    isProbabilityMeasure_betaPriorMeasure hprior
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    by_cases hx : x ∈ stateSpaceAt (t + 1)
    · rw [predictiveStateProb_succ]
      have hterm : ∀ xPrev ∈ stateSpaceAt t,
          predictiveStateProb prior π t xPrev * betaPredictiveTransition prior x xPrev (π xPrev) =
            (pathWeight π t xPrev * betaBinomialMarginalLikelihood prior xPrev) *
              marginalPredictiveTransition (betaBinomialMarginalLikelihood prior) x xPrev
                (π xPrev) := by
        intro xPrev hxPrev
        rcases mem_stateSpaceAt.mp hxPrev with ⟨hsC, hsD, _⟩
        have hxnt : xPrev ∈ nonTerminalStateSpace (t + 1) :=
          mem_nonTerminalStateSpace.mpr ⟨hsC, hsD, by omega⟩
        rw [← ih xPrev, priorStateProb_eq_pathWeight_mul_priorMarginalLikelihood,
          priorMarginalLikelihood_betaPriorMeasure_eq hprior hsC hsD,
          marginalPredictiveTransition_betaBinomial_eq_betaPredictiveTransition hprior hxnt]
      rw [Finset.sum_congr rfl hterm,
        sum_pathWeight_mul_marginalPredictiveTransition
          (isMarginalLikelihood_betaBinomialMarginalLikelihood hprior (t + 1))
          (Nat.lt_succ_self t) π x]
      rcases mem_stateSpaceAt.mp hx with ⟨hsCx, hsDx, _⟩
      rw [priorStateProb_eq_pathWeight_mul_priorMarginalLikelihood,
        priorMarginalLikelihood_betaPriorMeasure_eq hprior hsCx hsDx]
    · rw [priorStateProb_eq_pathWeight_mul_priorMarginalLikelihood,
        pathWeight_eq_zero_of_not_mem π hx, zero_mul,
        predictiveStateProb_eq_zero_of_not_mem prior π hx]

/-- Support characterization of `priorMarginalLikelihood`: for any finite measure $\mu$ supported
a.e. on $[0, 1]^2$, $q(\boldsymbol{x}) = 0$ if and only if `bernoulliLikelihood θ x = 0` holds
$\mu$-almost everywhere. -/
theorem priorMarginalLikelihood_eq_zero_iff_ae_eq_zero
    {μ : MeasureTheory.Measure Param} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : ∀ᵐ θ ∂μ, IsArmProb θ) (x : ArmCounts) :
    priorMarginalLikelihood μ x = 0 ↔ ∀ᵐ θ ∂μ, bernoulliLikelihood θ x = 0 := by
  rw [priorMarginalLikelihood_def]
  have hnn : 0 ≤ᵐ[μ] fun θ ↦ bernoulliLikelihood θ x := by
    filter_upwards [hμ] with θ hθ using bernoulliLikelihood_nonneg hθ x
  exact MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn (bernoulliLikelihood_integrable hμ x)

/-- Factor-level support characterization: $q(\boldsymbol{x}) = 0$ if and only if for
$\mu$-almost every $\boldsymbol{\theta}$, at least one of the four arm power factors vanishes. -/
theorem priorMarginalLikelihood_eq_zero_iff_ae_factor_eq_zero
    {μ : MeasureTheory.Measure Param} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : ∀ᵐ θ ∂μ, IsArmProb θ) (x : ArmCounts) :
    priorMarginalLikelihood μ x = 0 ↔
      ∀ᵐ θ ∂μ, (θ .C) ^ x.sC = 0 ∨ (1 - θ .C) ^ (x.nC - x.sC) = 0 ∨
        (θ .D) ^ x.sD = 0 ∨ (1 - θ .D) ^ (x.nD - x.sD) = 0 := by
  rw [priorMarginalLikelihood_eq_zero_iff_ae_eq_zero hμ x]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [bernoulliLikelihood_def, prod_arm, ArmCounts.s_C, ArmCounts.n_C,
    ArmCounts.s_D, ArmCounts.n_D, mul_eq_zero, mul_eq_zero, mul_eq_zero]
  tauto

/-- Under `IsPosBetaPrior`, `priorMarginalLikelihood (betaPriorMeasure prior) x` is strictly
positive for every state $\boldsymbol{x} \in \mathcal{X}$. -/
theorem priorMarginalLikelihood_betaPriorMeasure_pos
    {n : ℕ} {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    {x : ArmCounts} (hx : x ∈ stateSpace n) :
    0 < priorMarginalLikelihood (betaPriorMeasure prior) x := by
  rcases mem_stateSpace.mp hx with ⟨hsC, hsD, _⟩
  rw [priorMarginalLikelihood_betaPriorMeasure_eq hprior hsC hsD]
  exact betaBinomialMarginalLikelihood_pos hprior x

/-! ### 3. Measure-Level CMDP Problem and Change-of-Measure Reformulation -/

/-- Additivity of `expectedTotalReward` in the step reward function. -/
theorem expectedTotalReward_add_reward (n : ℕ) (q : ArmCounts → ℝ)
    (r₁ r₂ : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) :
    expectedTotalReward n q (fun x δ ↦ r₁ x δ + r₂ x δ) π =
      expectedTotalReward n q r₁ π + expectedTotalReward n q r₂ π := by
  simp_rw [expectedTotalReward_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `expectedTotalReward` in the step reward function. -/
theorem expectedTotalReward_const_mul (n : ℕ) (q : ArmCounts → ℝ)
    (α : ℝ) (r : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) :
    expectedTotalReward n q (fun x δ ↦ α * r x δ) π =
      α * expectedTotalReward n q r π := by
  rw [expectedTotalReward_def, expectedTotalReward_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negation of the step reward negates `expectedTotalReward`. -/
theorem expectedTotalReward_neg_reward (n : ℕ) (q : ArmCounts → ℝ)
    (r : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) :
    expectedTotalReward n q (fun x δ ↦ -r x δ) π =
      -expectedTotalReward n q r π := by
  simpa using expectedTotalReward_const_mul n q (-1) r π

/-- For a reward that vanishes on $\mathcal{X}_{<n}$ under $\pi$, `expectedTotalReward` reduces
to the terminal expectation over $\mathcal{X}_n$. -/
theorem expectedTotalReward_of_terminal {n : ℕ} (q : ArmCounts → ℝ)
    {r : ArmCounts → ℝ → ℝ} {π : MarkovPolicy}
    (hr : ∀ x ∈ nonTerminalStateSpace n, r x (π x) = 0) :
    expectedTotalReward n q r π =
      ∑ x ∈ stateSpaceAt n, pathWeight π n x * q x * r x (π x) := by
  rw [expectedTotalReward_def, Finset.sum_range_succ]
  have hzero : ∑ t ∈ Finset.range n,
      ∑ x ∈ stateSpaceAt t, pathWeight π t x * q x * r x (π x) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_range] at ht
    rcases mem_stateSpaceAt.mp hx with ⟨hsC, hsD, _⟩
    rw [hr x (mem_nonTerminalStateSpace.mpr ⟨hsC, hsD, by omega⟩), mul_zero]
  rw [hzero, zero_add]

/-- Measure-level total expected reward $\mathbb{E}^\pi\left[\sum_{t=0}^n r(\boldsymbol{X}_t,
\pi(\boldsymbol{X}_t))\right] = \sum_{t=0}^n \sum_{\boldsymbol{x}_t \in \mathcal{X}_t}
\mathbb{P}^\pi(\boldsymbol{X}_t = \boldsymbol{x}_t) r(\boldsymbol{x}_t, \pi(\boldsymbol{x}_t))$
under prior measure $\mu$ on `Param`, defined directly via `priorStateProb`. -/
noncomputable def priorExpectedTotalReward (n : ℕ) (μ : MeasureTheory.Measure Param)
    (r : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) : ℝ :=
  ∑ t ∈ Finset.range (n + 1), ∑ x ∈ stateSpaceAt t, priorStateProb μ π t x * r x (π x)

theorem priorExpectedTotalReward_def (n : ℕ) (μ : MeasureTheory.Measure Param)
    (r : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) :
    priorExpectedTotalReward n μ r π =
      ∑ t ∈ Finset.range (n + 1), ∑ x ∈ stateSpaceAt t, priorStateProb μ π t x * r x (π x) := by
  rfl

/-- Feasibility of a Markov policy $\pi$ for the measure-level multi-prior CMDP problem with
constraint priors $\mu_c$, constraint step rewards $r_c$, and bounds $V_c$. -/
def IsFeasibleMeasureCMDP {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (μc : C → MeasureTheory.Measure Param) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (π : MarkovPolicy) : Prop :=
  IsAdmissiblePolicy p π ∧
    ∀ c ∈ Cset, priorExpectedTotalReward n (μc c) (rc c) π ≤ Vc c

theorem isFeasibleMeasureCMDP_def {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (μc : C → MeasureTheory.Measure Param) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (π : MarkovPolicy) :
    IsFeasibleMeasureCMDP Cset n p μc rc Vc π ↔
      IsAdmissiblePolicy p π ∧
        ∀ c ∈ Cset, priorExpectedTotalReward n (μc c) (rc c) π ≤ Vc c := by rfl

/-- Optimality of a Markov policy $\pi$ for the measure-level multi-prior CMDP problem. -/
def IsOptimalMeasureCMDP {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (μ : MeasureTheory.Measure Param) (r : ArmCounts → ℝ → ℝ)
    (μc : C → MeasureTheory.Measure Param) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (π : MarkovPolicy) : Prop :=
  IsFeasibleMeasureCMDP Cset n p μc rc Vc π ∧
    ∀ π' : MarkovPolicy, IsFeasibleMeasureCMDP Cset n p μc rc Vc π' →
      priorExpectedTotalReward n μ r π' ≤ priorExpectedTotalReward n μ r π

theorem isOptimalMeasureCMDP_def {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (μ : MeasureTheory.Measure Param) (r : ArmCounts → ℝ → ℝ)
    (μc : C → MeasureTheory.Measure Param) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (π : MarkovPolicy) :
    IsOptimalMeasureCMDP Cset n p μ r μc rc Vc π ↔
      IsFeasibleMeasureCMDP Cset n p μc rc Vc π ∧
        ∀ π' : MarkovPolicy, IsFeasibleMeasureCMDP Cset n p μc rc Vc π' →
          priorExpectedTotalReward n μ r π' ≤ priorExpectedTotalReward n μ r π := by rfl

/-- Optimal value $\sup_{\pi \text{ feasible}} \mathbb{E}^\pi\left[\sum_{t=0}^n
r(\boldsymbol{X}_t, \pi(\boldsymbol{X}_t))\right]$ of the measure-level multi-prior CMDP
problem. -/
noncomputable def measureCmdpOptimalValue {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (μ : MeasureTheory.Measure Param) (r : ArmCounts → ℝ → ℝ)
    (μc : C → MeasureTheory.Measure Param) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) : ℝ :=
  sSup (priorExpectedTotalReward n μ r ''
    {π : MarkovPolicy | IsFeasibleMeasureCMDP Cset n p μc rc Vc π})

theorem measureCmdpOptimalValue_def {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (μ : MeasureTheory.Measure Param) (r : ArmCounts → ℝ → ℝ)
    (μc : C → MeasureTheory.Measure Param) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) :
    measureCmdpOptimalValue Cset n p μ r μc rc Vc =
      sSup (priorExpectedTotalReward n μ r ''
        {π : MarkovPolicy | IsFeasibleMeasureCMDP Cset n p μc rc Vc π}) := by rfl

/-- By marginal likelihood factorization, `priorExpectedTotalReward` under $\mu$ coincides with
`expectedTotalReward` under `priorMarginalLikelihood μ`. -/
theorem priorExpectedTotalReward_eq_expectedTotalReward (n : ℕ)
    (μ : MeasureTheory.Measure Param) (r : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) :
    priorExpectedTotalReward n μ r π =
      expectedTotalReward n (priorMarginalLikelihood μ) r π := by
  rw [priorExpectedTotalReward_def, expectedTotalReward_def]
  simp_rw [priorStateProb_eq_pathWeight_mul_priorMarginalLikelihood]

/-- For a reward vanishing on $\mathcal{X}_{<n}$ under $\pi$, `priorExpectedTotalReward` reduces
to the terminal expectation over $\mathcal{X}_n$. -/
theorem priorExpectedTotalReward_of_terminal {n : ℕ} (μ : MeasureTheory.Measure Param)
    {r : ArmCounts → ℝ → ℝ} {π : MarkovPolicy}
    (hr : ∀ x ∈ nonTerminalStateSpace n, r x (π x) = 0) :
    priorExpectedTotalReward n μ r π =
      ∑ x ∈ stateSpaceAt n, priorStateProb μ π n x * r x (π x) := by
  rw [priorExpectedTotalReward_eq_expectedTotalReward,
    expectedTotalReward_of_terminal (priorMarginalLikelihood μ) hr]
  simp_rw [← priorStateProb_eq_pathWeight_mul_priorMarginalLikelihood]

/-- Under `IsPosBetaPrior`, `priorExpectedTotalReward` against `betaPriorMeasure prior` coincides
with the recursive predictive expectation over `predictiveStateProb`. -/
theorem priorExpectedTotalReward_betaPriorMeasure_eq_predictive {prior : BetaPrior}
    (hprior : IsPosBetaPrior prior) (n : ℕ) (r : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) :
    priorExpectedTotalReward n (betaPriorMeasure prior) r π =
      ∑ t ∈ Finset.range (n + 1),
        ∑ x ∈ stateSpaceAt t, predictiveStateProb prior π t x * r x (π x) := by
  rw [priorExpectedTotalReward_def]
  simp_rw [priorStateProb_betaPriorMeasure_eq_predictiveStateProb hprior]

/-- Equivalence between measure-level CMDP feasibility and marginal-likelihood CMDP
feasibility. -/
theorem isFeasibleMeasureCMDP_iff_isFeasibleCMDP {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (μc : C → MeasureTheory.Measure Param) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (π : MarkovPolicy) :
    IsFeasibleMeasureCMDP Cset n p μc rc Vc π ↔
      IsFeasibleCMDP Cset n p (fun c ↦ priorMarginalLikelihood (μc c)) rc Vc π := by
  rw [isFeasibleMeasureCMDP_def, isFeasibleCMDP_def]
  simp_rw [priorExpectedTotalReward_eq_expectedTotalReward]

/-- Equivalence between measure-level CMDP optimality and marginal-likelihood CMDP optimality. -/
theorem isOptimalMeasureCMDP_iff_isOptimalCMDP {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (μ : MeasureTheory.Measure Param) (r : ArmCounts → ℝ → ℝ)
    (μc : C → MeasureTheory.Measure Param) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (π : MarkovPolicy) :
    IsOptimalMeasureCMDP Cset n p μ r μc rc Vc π ↔
      IsOptimalCMDP Cset n p (priorMarginalLikelihood μ) r
        (fun c ↦ priorMarginalLikelihood (μc c)) rc Vc π := by
  rw [isOptimalMeasureCMDP_def, isOptimalCMDP_def]
  simp_rw [isFeasibleMeasureCMDP_iff_isFeasibleCMDP,
    priorExpectedTotalReward_eq_expectedTotalReward]

/-- Equality of the measure-level CMDP optimal value and the marginal-likelihood CMDP optimal
value. -/
theorem measureCmdpOptimalValue_eq_cmdpOptimalValue {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (μ : MeasureTheory.Measure Param) (r : ArmCounts → ℝ → ℝ)
    (μc : C → MeasureTheory.Measure Param) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) :
    measureCmdpOptimalValue Cset n p μ r μc rc Vc =
      cmdpOptimalValue Cset n p (priorMarginalLikelihood μ) r
        (fun c ↦ priorMarginalLikelihood (μc c)) rc Vc := by
  rw [measureCmdpOptimalValue_def, cmdpOptimalValue_def]
  have hfun : priorExpectedTotalReward n μ r =
      expectedTotalReward n (priorMarginalLikelihood μ) r :=
    funext (priorExpectedTotalReward_eq_expectedTotalReward n μ r)
  have hset : {π : MarkovPolicy | IsFeasibleMeasureCMDP Cset n p μc rc Vc π} =
      {π : MarkovPolicy |
        IsFeasibleCMDP Cset n p (fun c ↦ priorMarginalLikelihood (μc c)) rc Vc π} := by
    ext π; exact isFeasibleMeasureCMDP_iff_isFeasibleCMDP Cset n p μc rc Vc π
  rw [hfun, hset]

/-- Change-of-measure identity for `expectedTotalReward`: whenever $q \ge 0$ on $\mathcal{X}$ and
$q(\boldsymbol{x}) = 0 \implies q_c(\boldsymbol{x}) = 0$ for all $\boldsymbol{x} \in \mathcal{X}$,
the expected total reward under $(q_c, r_c)$ equals that under $(q, \tilde{r}_c)$. -/
theorem expectedTotalReward_eq_transformedReward {n : ℕ} {q qc : ArmCounts → ℝ}
    (hq : ∀ x ∈ stateSpace n, 0 ≤ q x)
    (habs : ∀ x ∈ stateSpace n, q x = 0 → qc x = 0)
    (rc : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) :
    expectedTotalReward n qc rc π =
      expectedTotalReward n q (transformedReward q qc rc) π := by
  rw [expectedTotalReward_def, expectedTotalReward_def]
  refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  have hmem : x ∈ stateSpace n := by
    rw [Finset.mem_range] at ht
    rcases mem_stateSpaceAt.mp hx with ⟨hsC, hsD, _⟩
    exact mem_stateSpace.mpr ⟨hsC, hsD, by omega⟩
  by_cases hpos : 0 < q x
  · have hne : q x ≠ 0 := ne_of_gt hpos
    rw [transformedReward_of_pos rc hpos]; field_simp
  · have hq0 : q x = 0 := le_antisymm (le_of_not_gt hpos) (hq x hmem)
    rw [transformedReward_of_nonpos rc (le_of_eq hq0), habs x hmem hq0]; ring

/-- Multi-prior CMDP feasibility is equivalent to single-prior CMDP feasibility under transformed
constraint rewards $\tilde{r}_c$. -/
theorem isFeasibleCMDP_iff_transformed {C : Type*} (Cset : Finset C) {n : ℕ} (p : ℝ)
    {q : ArmCounts → ℝ} {qc : C → ArmCounts → ℝ}
    (hq : ∀ x ∈ stateSpace n, 0 ≤ q x)
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) (π : MarkovPolicy) :
    IsFeasibleCMDP Cset n p qc rc Vc π ↔
      IsFeasibleCMDP Cset n p (fun _ ↦ q)
        (fun c ↦ transformedReward q (qc c) (rc c)) Vc π := by
  rw [isFeasibleCMDP_def, isFeasibleCMDP_def]
  refine and_congr_right' (forall₂_congr fun c hc ↦ ?_)
  rw [expectedTotalReward_eq_transformedReward hq (habs c hc) (rc c) π]

/-- Multi-prior CMDP policy optimality is equivalent to single-prior CMDP optimality under
transformed constraint rewards $\tilde{r}_c$. -/
theorem isOptimalCMDP_iff_transformed {C : Type*} (Cset : Finset C) {n : ℕ} (p : ℝ)
    {q : ArmCounts → ℝ} (r : ArmCounts → ℝ → ℝ) {qc : C → ArmCounts → ℝ}
    (hq : ∀ x ∈ stateSpace n, 0 ≤ q x)
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) (π : MarkovPolicy) :
    IsOptimalCMDP Cset n p q r qc rc Vc π ↔
      IsOptimalCMDP Cset n p q r (fun _ ↦ q)
        (fun c ↦ transformedReward q (qc c) (rc c)) Vc π := by
  rw [isOptimalCMDP_def, isOptimalCMDP_def]
  simp_rw [isFeasibleCMDP_iff_transformed Cset p hq habs rc Vc]

/-- Equality of the multi-prior CMDP optimal value and the single-prior transformed CMDP optimal
value. -/
theorem cmdpOptimalValue_eq_transformed {C : Type*} (Cset : Finset C) {n : ℕ} (p : ℝ)
    {q : ArmCounts → ℝ} (r : ArmCounts → ℝ → ℝ) {qc : C → ArmCounts → ℝ}
    (hq : ∀ x ∈ stateSpace n, 0 ≤ q x)
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) :
    cmdpOptimalValue Cset n p q r qc rc Vc =
      cmdpOptimalValue Cset n p q r (fun _ ↦ q)
        (fun c ↦ transformedReward q (qc c) (rc c)) Vc := by
  rw [cmdpOptimalValue_def, cmdpOptimalValue_def]
  congr 2; ext π
  exact isFeasibleCMDP_iff_transformed Cset p hq habs rc Vc π

/-- Measure-level change-of-measure identity: for any objective prior $\mu$ supported a.e. on
$[0, 1]^2$ and constraint prior $\mu_c$ whose marginal likelihood vanishes on $\mathcal{X}$
whenever `priorMarginalLikelihood μ` vanishes, `priorExpectedTotalReward` under $(\mu_c, r_c)$
equals `priorExpectedTotalReward` under $(\mu, \tilde{r}_c)$. -/
theorem priorExpectedTotalReward_eq_transformedReward {n : ℕ}
    {μ μc : MeasureTheory.Measure Param} (hμ : ∀ᵐ θ ∂μ, IsArmProb θ)
    (habs : ∀ x ∈ stateSpace n,
      priorMarginalLikelihood μ x = 0 → priorMarginalLikelihood μc x = 0)
    (rc : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) :
    priorExpectedTotalReward n μc rc π =
      priorExpectedTotalReward n μ
        (transformedReward (priorMarginalLikelihood μ) (priorMarginalLikelihood μc) rc) π := by
  rw [priorExpectedTotalReward_eq_expectedTotalReward,
    priorExpectedTotalReward_eq_expectedTotalReward]
  exact expectedTotalReward_eq_transformedReward
    (fun x _ ↦ priorMarginalLikelihood_nonneg hμ x) habs rc π

/-- Measure-level multi-prior CMDP feasibility is equivalent to single-prior feasibility under
$\mu$ with transformed constraint rewards $\tilde{r}_c$. -/
theorem isFeasibleMeasureCMDP_iff_transformed {C : Type*} (Cset : Finset C) {n : ℕ} (p : ℝ)
    {μ : MeasureTheory.Measure Param} {μc : C → MeasureTheory.Measure Param}
    (hμ : ∀ᵐ θ ∂μ, IsArmProb θ)
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n,
      priorMarginalLikelihood μ x = 0 → priorMarginalLikelihood (μc c) x = 0)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) (π : MarkovPolicy) :
    IsFeasibleMeasureCMDP Cset n p μc rc Vc π ↔
      IsFeasibleMeasureCMDP Cset n p (fun _ ↦ μ)
        (fun c ↦ transformedReward (priorMarginalLikelihood μ)
          (priorMarginalLikelihood (μc c)) (rc c)) Vc π := by
  rw [isFeasibleMeasureCMDP_iff_isFeasibleCMDP, isFeasibleMeasureCMDP_iff_isFeasibleCMDP]
  exact isFeasibleCMDP_iff_transformed Cset p
    (fun x _ ↦ priorMarginalLikelihood_nonneg hμ x) habs rc Vc π

/-- Measure-level multi-prior CMDP optimality is equivalent to single-prior CMDP optimality under
$\mu$ with transformed constraint rewards $\tilde{r}_c$. -/
theorem isOptimalMeasureCMDP_iff_transformed {C : Type*} (Cset : Finset C) {n : ℕ} (p : ℝ)
    {μ : MeasureTheory.Measure Param} (r : ArmCounts → ℝ → ℝ)
    {μc : C → MeasureTheory.Measure Param} (hμ : ∀ᵐ θ ∂μ, IsArmProb θ)
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n,
      priorMarginalLikelihood μ x = 0 → priorMarginalLikelihood (μc c) x = 0)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) (π : MarkovPolicy) :
    IsOptimalMeasureCMDP Cset n p μ r μc rc Vc π ↔
      IsOptimalMeasureCMDP Cset n p μ r (fun _ ↦ μ)
        (fun c ↦ transformedReward (priorMarginalLikelihood μ)
          (priorMarginalLikelihood (μc c)) (rc c)) Vc π := by
  rw [isOptimalMeasureCMDP_iff_isOptimalCMDP, isOptimalMeasureCMDP_iff_isOptimalCMDP]
  exact isOptimalCMDP_iff_transformed Cset p r
    (fun x _ ↦ priorMarginalLikelihood_nonneg hμ x) habs rc Vc π

/-- Measure-level multi-prior CMDP optimal value equals the single-prior transformed CMDP optimal
value under $\mu$. -/
theorem measureCmdpOptimalValue_eq_transformed {C : Type*} (Cset : Finset C) {n : ℕ} (p : ℝ)
    {μ : MeasureTheory.Measure Param} (r : ArmCounts → ℝ → ℝ)
    {μc : C → MeasureTheory.Measure Param} (hμ : ∀ᵐ θ ∂μ, IsArmProb θ)
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n,
      priorMarginalLikelihood μ x = 0 → priorMarginalLikelihood (μc c) x = 0)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) :
    measureCmdpOptimalValue Cset n p μ r μc rc Vc =
      measureCmdpOptimalValue Cset n p μ r (fun _ ↦ μ)
        (fun c ↦ transformedReward (priorMarginalLikelihood μ)
          (priorMarginalLikelihood (μc c)) (rc c)) Vc := by
  rw [measureCmdpOptimalValue_eq_cmdpOptimalValue, measureCmdpOptimalValue_eq_cmdpOptimalValue]
  exact cmdpOptimalValue_eq_transformed Cset p r
    (fun x _ ↦ priorMarginalLikelihood_nonneg hμ x) habs rc Vc

/-- Under any positive Beta prior `prior`, the discrete marginal-likelihood domination condition
$q(\boldsymbol{x}) = 0 \implies q_c(\boldsymbol{x}) = 0$ on $\mathcal{X}$ holds automatically for
any family of constraint priors $\mu_c$, including singular lower-dimensional priors such as the
null-hypothesis diagonal prior on $\{\theta_{\mathrm{C}} = \theta_{\mathrm{D}}\}$. -/
theorem abs_cont_betaPriorMeasure {C : Type*} (Cset : Finset C) (n : ℕ)
    {prior : BetaPrior} (hprior : IsPosBetaPrior prior)
    (μc : C → MeasureTheory.Measure Param) :
    ∀ c ∈ Cset, ∀ x ∈ stateSpace n,
      priorMarginalLikelihood (betaPriorMeasure prior) x = 0 →
        priorMarginalLikelihood (μc c) x = 0 := by
  intro _ _ x hx h0
  exact absurd h0 (ne_of_gt (priorMarginalLikelihood_betaPriorMeasure_pos hprior hx))

end Papers.arxiv_2401_15694
