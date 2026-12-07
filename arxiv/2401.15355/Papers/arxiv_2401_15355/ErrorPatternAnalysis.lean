module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mudit Aggarwal, Manuj Mukherjee, "Improved
   bounds on the interactive capacity via error pattern analysis", arXiv:2401.15355 (v2),
   https://arxiv.org/abs/2401.15355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.EdgeHoeffding
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Papers.arxiv_2401_15355.ErrorPatternChain

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Probability.ConditionalProbability
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Error-Pattern Reward Analysis, Recurrence, Concentration, and Theorem 5 (arXiv:2401.15355)

Formalization of the reward-on-edges analysis for the three-state error-pattern Markov chain
$(Z_i, R_i)$ from Section 4.2 (`\label{sec:errorpattern}`) of Aggarwal and Mukherjee
(`arXiv:2401.15355v2`), culminating in Theorem 5 (`\label{th:choice}`): for every integer
$k > \frac{2}{(1 - \varepsilon)^2} - 1$, running Algorithm 1 for $N = k n_0$ rounds over
$\mathrm{BEC}(\varepsilon)$ drives the simulation failure probability to $0$ exponentially fast
as $n_0 \to \infty$.

## Main declarations

- **Time-homogeneity (`Lemma \ref{lem:timehomogeneity}`)**:
  `Papers.«arxiv-2401.15355».edgeRewardSum`,
  `Papers.«arxiv-2401.15355».markovChainLaw_cond_map_shift_iterate`,
  `Papers.«arxiv-2401.15355».expectedEdgeReward_cond_eq_of_le`.
- **Expected reward recurrence (`Lemma \ref{lem:recurrence}`)**:
  `Papers.«arxiv-2401.15355».expectedEdgeRewardFrom`,
  `Papers.«arxiv-2401.15355».expectedRewardS1`,
  `Papers.«arxiv-2401.15355».expectedEdgeRewardFrom_s1_succ`,
  `Papers.«arxiv-2401.15355».expectedEdgeRewardFrom_s2_succ`,
  `Papers.«arxiv-2401.15355».expectedEdgeRewardFrom_s3_succ`,
  `Papers.«arxiv-2401.15355».expectedRewardS1_zero`,
  `Papers.«arxiv-2401.15355».expectedRewardS1_one`,
  `Papers.«arxiv-2401.15355».expectedRewardS1_succ_succ`.
- **Binomial series (`Lemma \ref{lem:binom}`)**:
  `Papers.«arxiv-2401.15355».powerSeries_binomial_coeff`,
  `Papers.«arxiv-2401.15355».hasSum_real_binomialSeries`,
  `Papers.«arxiv-2401.15355».real_binomialSeries_eq`.
- **Closed-form expected reward (`Lemma \ref{lem:expectation}`)**:
  `Papers.«arxiv-2401.15355».expectedRewardS1_eq`,
  `Papers.«arxiv-2401.15355».expectedRewardS1_eq_paper_add_correction`,
  `Papers.«arxiv-2401.15355».expectedRewardS1_two_sub_one`,
  `Papers.«arxiv-2401.15355».expectedRewardS1_two_sub_recurrence_zero`,
  `Papers.«arxiv-2401.15355».expectedRewardS1_two_sub_paper`,
  `Papers.«arxiv-2401.15355».expectedRewardS1_gt`.
- **Markov edge-reward concentration (`Lemma \ref{lem:conc}`)**:
  `Papers.«arxiv-2401.15355».errorPattern_edgeReward_concentration`,
  `Papers.«arxiv-2401.15355».errorPattern_edgeReward_sum_concentration`.
- **Choice of $k$ (`Theorem \ref{th:choice}`)**:
  `Papers.«arxiv-2401.15355».becNoisePMF_real_sumTranscriptLengths_lt_le_exp`,
  `Papers.«arxiv-2401.15355».tendsto_becNoisePMF_real_sumTranscriptLengths_lt_zero`,
  `Papers.«arxiv-2401.15355».tendsto_sSup_becNoisePMF_real_error_zero`,
  `Papers.«arxiv-2401.15355».tendsto_sSup_all_protocols_becNoisePMF_real_error_zero`,
  `Papers.«arxiv-2401.15355».tendsto_sSup_becNoisePMF_real_error_ceil_zero`.

## Source correspondence

Corresponds to the second half of Section `\label{sec:errorpattern}` of Mudit Aggarwal and Manuj
Mukherjee, *Improved bounds on the interactive capacity via error pattern analysis*
(`arXiv:2401.15355v2`, `Output.tex` lines 436–593):

- `Lemma 6` (`\label{lem:timehomogeneity}`): `edgeRewardSum`,
  `markovChainLaw_cond_map_shift_iterate`, `expectedEdgeReward_cond_eq_of_le`.
- `Lemma 7` (`\label{lem:recurrence}`) and Equations `\eqref{eq:rec:1}`, `\eqref{eq:rec:2}`,
  `\eqref{eq:ref:3}`: `expectedEdgeRewardFrom`, `expectedRewardS1`,
  `expectedEdgeRewardFrom_s1_succ`, `expectedEdgeRewardFrom_s2_succ`,
  `expectedEdgeRewardFrom_s3_succ`, `expectedRewardS1_zero`, `expectedRewardS1_one`,
  `expectedRewardS1_two`, `expectedRewardS1_succ_succ`.
- `Lemma 8` (`\label{lem:binom}`): `powerSeries_binomial_coeff`, `hasSum_real_binomialSeries`,
  `real_binomialSeries_eq`.
- `Lemma 9` (`\label{lem:expectation}`) and unnumbered generating-function partial-fraction
  identities (`Output.tex` lines 528–530): `partialFraction_sq_one_add_mul`,
  `partialFraction_one_add_mul`, `partialFraction_coeff_combination`, `expectedRewardS1_eq`,
  `expectedRewardS1_eq_paper_add_correction`, `expectedRewardS1_gt` (`\eqref{eq:proofchoice:2}`).
- `Lemma 11` (`\label{lem:conc}`): `errorPattern_edgeReward_concentration`,
  `errorPattern_edgeReward_sum_concentration`.
- `Theorem 5` (`\label{th:choice}`): `becNoisePMF_real_sumTranscriptLengths_lt_le_exp`,
  `tendsto_becNoisePMF_real_sumTranscriptLengths_lt_zero`,
  `tendsto_sSup_becNoisePMF_real_error_zero`,
  `tendsto_sSup_all_protocols_becNoisePMF_real_error_zero`,
  `tendsto_sSup_becNoisePMF_real_error_ceil_zero`.
-/

public section

noncomputable section

open Finset Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2401_15355

/-! ### Time-Homogeneity of Cumulative Edge Rewards -/

section TimeHomogeneity

/-- Cumulative edge reward $\sum_{i=n_1}^{n_2 - 1} g(Z_{i+1}, Z_i)$ over the $n_2 - n_1$
transitions starting at time $n_1$. -/
@[expose] def edgeRewardSum (n₁ n₂ : ℕ) (ω : ℕ → StateClass) : ℝ :=
  ∑ i ∈ Finset.Ico n₁ n₂, edgeReward (ω (i + 1), ω i)

/-- Definitional unfolding of `edgeRewardSum`. -/
lemma edgeRewardSum_def (n₁ n₂ : ℕ) (ω : ℕ → StateClass) :
    edgeRewardSum n₁ n₂ ω = ∑ i ∈ Finset.Ico n₁ n₂, edgeReward (ω (i + 1), ω i) := rfl

/-- Over an empty interval $[n, n)$, the cumulative edge reward is $0$. -/
@[simp] theorem edgeRewardSum_self (n : ℕ) (ω : ℕ → StateClass) :
    edgeRewardSum n n ω = 0 := by
  simp [edgeRewardSum_def]

/-- Cumulative edge reward on $[0, n)$ expressed as a sum over `Finset.range n`. -/
theorem edgeRewardSum_zero_eq_range (n : ℕ) (ω : ℕ → StateClass) :
    edgeRewardSum 0 n ω = ∑ i ∈ Finset.range n, edgeReward (ω (i + 1), ω i) := by
  rw [edgeRewardSum_def, Nat.Ico_zero_eq_range]

/-- One-step decomposition of `edgeRewardSum 0 (n + 1)` into the first transition reward plus the
shifted $n$-step reward sum. -/
theorem edgeRewardSum_zero_succ (n : ℕ) (ω : ℕ → StateClass) :
    edgeRewardSum 0 (n + 1) ω =
      edgeReward (ω 1, ω 0) + edgeRewardSum 0 n ((shift StateClass)^[1] ω) := by
  rw [edgeRewardSum_zero_eq_range, Finset.sum_range_succ', edgeRewardSum_zero_eq_range, add_comm]
  congr 1

/-- Shift invariance of `edgeRewardSum`: for $n_1 \le n_2$, summing over $[n_1, n_2)$ along $\omega$
equals summing over $[0, n_2 - n_1)$ along the $n_1$-shifted trajectory. -/
theorem edgeRewardSum_eq_edgeRewardSum_shift_iterate {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (ω : ℕ → StateClass) :
    edgeRewardSum n₁ n₂ ω = edgeRewardSum 0 (n₂ - n₁) ((shift StateClass)^[n₁] ω) := by
  rw [edgeRewardSum_def, edgeRewardSum_def]
  have hshift :
      ∑ j ∈ Finset.Ico 0 (n₂ - n₁),
        edgeReward (((shift StateClass)^[n₁] ω) (j + 1), ((shift StateClass)^[n₁] ω) j) =
      ∑ j ∈ Finset.Ico 0 (n₂ - n₁),
        edgeReward (ω (n₁ + j + 1), ω (n₁ + j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [shift_iterate_apply]
    exact congrArg edgeReward
      (Prod.ext (by rw [Nat.add_comm, Nat.add_assoc]) (congrArg ω (Nat.add_comm j n₁)))
  rw [hshift, Finset.sum_Ico_add (fun i ↦ edgeReward (ω (i + 1), ω i)) 0 (n₂ - n₁) n₁,
    zero_add, Nat.sub_add_cancel h]

private lemma measurable_edgeRewardSum (n₁ n₂ : ℕ) :
    Measurable (edgeRewardSum n₁ n₂) := by
  unfold edgeRewardSum
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (measurable_of_countable edgeReward).comp
    ((measurable_pi_apply (i + 1)).prodMk (measurable_pi_apply i))

private lemma abs_edgeRewardSum_le (n₁ n₂ : ℕ) (ω : ℕ → StateClass) :
    |edgeRewardSum n₁ n₂ ω| ≤ 2 * (n₂ - n₁ : ℕ) := by
  rw [edgeRewardSum_def]
  calc
    |∑ i ∈ Finset.Ico n₁ n₂, edgeReward (ω (i + 1), ω i)|
      ≤ ∑ i ∈ Finset.Ico n₁ n₂, |edgeReward (ω (i + 1), ω i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.Ico n₁ n₂, (2 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hmem := edgeReward_mem_Icc (ω (i + 1)) (ω i)
        rw [abs_of_nonneg hmem.1]
        exact hmem.2
    _ = 2 * (n₂ - n₁ : ℕ) := by
        simp [Nat.card_Ico, mul_comm]

private lemma integrable_edgeRewardSum (n₁ n₂ : ℕ) (μ : Measure (ℕ → StateClass))
    [IsFiniteMeasure μ] :
    Integrable (edgeRewardSum n₁ n₂) μ := by
  refine Integrable.of_bound (measurable_edgeRewardSum n₁ n₂).aestronglyMeasurable
    (2 * (n₂ - n₁ : ℕ)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_edgeRewardSum_le n₁ n₂ ω

/-- **Conditional time-homogeneity of the error-pattern Markov chain**: conditioning on
$Z_{n_1} = s$ (when this event has positive probability) and shifting the trajectory by $n_1$ steps
yields the path law of the chain initialized at $\delta_s$. -/
theorem markovChainLaw_cond_map_shift_iterate
    (ν : Measure StateClass) [IsProbabilityMeasure ν]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : StateClass) (n₁ : ℕ)
    (hne : markovChainLaw ν (errorPatternKernel p hp0 hp1) {ω | ω n₁ = s} ≠ 0) :
    ((markovChainLaw ν (errorPatternKernel p hp0 hp1))[| {ω | ω n₁ = s}]).map
        (shift StateClass)^[n₁] =
      markovChainLaw (Measure.dirac s) (errorPatternKernel p hp0 hp1) := by
  let κ := errorPatternKernel p hp0 hp1
  let P := markovChainLaw ν κ
  let E : Set (ℕ → StateClass) := {ω | ω n₁ = s}
  let A : Set (Fin (n₁ + 1) → StateClass) := {w | w (Fin.last n₁) = s}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hE_eq : (fun (ω : ℕ → StateClass) (i : Fin (n₁ + 1)) ↦ ω i.1) ⁻¹' A = E := by
    ext ω
    simp [A, E, Fin.last]
  have hE_meas : MeasurableSet E :=
    show MeasurableSet ((fun ω : ℕ → StateClass ↦ ω n₁) ⁻¹' {s}) from
      measurable_pi_apply n₁ (measurableSet_singleton s)
  have hmap_eval :
      (P.restrict E).map (fun ω : ℕ → StateClass ↦ ω n₁) = (P E) • Measure.dirac s := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.map_apply (measurable_pi_apply n₁) (measurableSet_singleton y),
      Measure.restrict_apply ((measurable_pi_apply n₁) (measurableSet_singleton y)),
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hys : y = s
    · subst hys
      have hinter : ((fun ω : ℕ → StateClass ↦ ω n₁) ⁻¹' {y}) ∩ E = E := by
        ext ω; simp [E]
      rw [hinter]
      simp
    · have hinter : ((fun ω : ℕ → StateClass ↦ ω n₁) ⁻¹' {y}) ∩ E = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and, E]
        intro hy hs
        exact hys (hy.symm.trans hs)
      rw [hinter]
      simp [hys]
  have hshift : (P.restrict E).map (shift StateClass)^[n₁] =
      (P E) • markovChainLaw (Measure.dirac s) κ := by
    have hrest := Measure.markovChainLaw_restrict_map_shift_iterate ν κ n₁ hA
    rw [hE_eq, hmap_eval] at hrest
    rw [hrest, Measure.markovChainLaw_eq_comp, Measure.comp_smul,
      Measure.markovChainLaw_eq_comp]
  rw [ProbabilityTheory.cond, Measure.map_smul _ (measurable_shift_iterate n₁).aemeasurable,
    hshift, smul_smul, ENNReal.inv_mul_cancel hne (measure_ne_top P E), one_smul]

/-- **Time-homogeneity of expected cumulative edge rewards**: for $n_1 \le n_2$ and
$\mathbb{P}(Z_{n_1} = s) > 0$, the conditional expectation of $\sum_{i=n_1}^{n_2 - 1} R_i$ given
$Z_{n_1} = s$ equals the unconditional expectation of $\sum_{i=0}^{n_2 - n_1 - 1} R_i$ when
started at $s$. -/
theorem expectedEdgeReward_cond_eq_of_le
    (ν : Measure StateClass) [IsProbabilityMeasure ν]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : StateClass) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (hne : markovChainLaw ν (errorPatternKernel p hp0 hp1) {ω | ω n₁ = s} ≠ 0) :
    ∫ ω, edgeRewardSum n₁ n₂ ω
        ∂((markovChainLaw ν (errorPatternKernel p hp0 hp1))[| {ω | ω n₁ = s}]) =
      ∫ ω, edgeRewardSum 0 (n₂ - n₁) ω
        ∂markovChainLaw (Measure.dirac s) (errorPatternKernel p hp0 hp1) := by
  have hcongr :
      ∫ ω, edgeRewardSum n₁ n₂ ω
          ∂((markovChainLaw ν (errorPatternKernel p hp0 hp1))[| {ω | ω n₁ = s}]) =
        ∫ ω, edgeRewardSum 0 (n₂ - n₁) ((shift StateClass)^[n₁] ω)
          ∂((markovChainLaw ν (errorPatternKernel p hp0 hp1))[| {ω | ω n₁ = s}]) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact edgeRewardSum_eq_edgeRewardSum_shift_iterate h ω
  rw [hcongr,
    ← integral_map (measurable_shift_iterate n₁).aemeasurable
      (integrable_edgeRewardSum 0 (n₂ - n₁) _).aestronglyMeasurable,
    markovChainLaw_cond_map_shift_iterate ν p hp0 hp1 s n₁ hne]

end TimeHomogeneity

/-! ### Coupled and Second-Order Recurrences -/

section RecurrenceRelation

/-- Expected cumulative reward $g(n, s) = \mathbb{E}[\sum_{i=0}^{n-1} R_i \mid Z_0 = s]$ over $n$
transitions starting from state $s \in \{s_1, s_2, s_3\}$. -/
@[expose] def expectedEdgeRewardFrom (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : StateClass) (n : ℕ) : ℝ :=
  ∫ ω, edgeRewardSum 0 n ω ∂markovChainLaw (Measure.dirac s) (errorPatternKernel p hp0 hp1)

/-- Expected cumulative reward $f(n) = \mathbb{E}[\sum_{i=0}^{n-1} R_i \mid Z_0 = s_1]$ starting
from $s_1$. -/
@[expose] def expectedRewardS1 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) : ℝ :=
  expectedEdgeRewardFrom p hp0 hp1 StateClass.s1 n

/-- Definitional unfolding of `expectedEdgeRewardFrom`. -/
lemma expectedEdgeRewardFrom_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : StateClass) (n : ℕ) :
    expectedEdgeRewardFrom p hp0 hp1 s n =
      ∫ ω, edgeRewardSum 0 n ω ∂markovChainLaw (Measure.dirac s) (errorPatternKernel p hp0 hp1) :=
  rfl

/-- Definitional unfolding of `expectedRewardS1`. -/
lemma expectedRewardS1_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    expectedRewardS1 p hp0 hp1 n = expectedEdgeRewardFrom p hp0 hp1 StateClass.s1 n := rfl

/-- Over $0$ steps, the expected cumulative reward from any state $s$ is $0$. -/
@[simp] theorem expectedEdgeRewardFrom_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : StateClass) :
    expectedEdgeRewardFrom p hp0 hp1 s 0 = 0 := by
  simp [expectedEdgeRewardFrom_def]

private lemma measure_stateClass_eq_sum_dirac (μ : Measure StateClass) :
    μ = μ {.s1} • Measure.dirac .s1 + μ {.s2} • Measure.dirac .s2 +
      μ {.s3} • Measure.dirac .s3 := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton y)]
  cases y <;> simp

private lemma integral_stateClass (μ : Measure StateClass) [IsFiniteMeasure μ]
    (f : StateClass → ℝ) :
    ∫ s, f s ∂μ = (μ {.s1}).toReal * f .s1 + (μ {.s2}).toReal * f .s2 +
      (μ {.s3}).toReal * f .s3 := by
  conv_lhs => rw [measure_stateClass_eq_sum_dirac μ]
  have hi1 : Integrable f (μ {.s1} • Measure.dirac .s1) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (measure_ne_top μ {.s1})
  have hi2 : Integrable f (μ {.s2} • Measure.dirac .s2) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (measure_ne_top μ {.s2})
  have hi3 : Integrable f (μ {.s3} • Measure.dirac .s3) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (measure_ne_top μ {.s3})
  rw [integral_add_measure (hi1.add_measure hi2) hi3, integral_add_measure hi1 hi2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, smul_eq_mul]

private lemma expectedEdgeRewardFrom_succ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : StateClass) (n : ℕ) :
    expectedEdgeRewardFrom p hp0 hp1 s (n + 1) =
      (errorPatternKernel p hp0 hp1 s {.s1}).toReal *
        (edgeReward (.s1, s) + expectedEdgeRewardFrom p hp0 hp1 .s1 n) +
      (errorPatternKernel p hp0 hp1 s {.s2}).toReal *
        (edgeReward (.s2, s) + expectedEdgeRewardFrom p hp0 hp1 .s2 n) +
      (errorPatternKernel p hp0 hp1 s {.s3}).toReal *
        (edgeReward (.s3, s) + expectedEdgeRewardFrom p hp0 hp1 .s3 n) := by
  let κ := errorPatternKernel p hp0 hp1
  let P := markovChainLaw (Measure.dirac s) κ
  have h1_int : Integrable (fun ω : ℕ → StateClass ↦ edgeReward (ω 1, ω 0)) P := by
    refine Integrable.of_bound
      ((measurable_of_countable edgeReward).comp
        ((measurable_pi_apply 1).prodMk (measurable_pi_apply 0))).aestronglyMeasurable
      2 (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hmem := edgeReward_mem_Icc (ω 1) (ω 0)
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
    exact hmem.2
  have h2_int :
      Integrable (fun ω : ℕ → StateClass ↦ edgeRewardSum 0 n ((shift StateClass)^[1] ω)) P :=
    (integrable_edgeRewardSum 0 n (P.map (shift StateClass)^[1])).comp_measurable
      (measurable_shift_iterate 1)
  have hsplit : expectedEdgeRewardFrom p hp0 hp1 s (n + 1) =
      (∫ ω, edgeReward (ω 1, ω 0) ∂P) +
        (∫ ω, edgeRewardSum 0 n ((shift StateClass)^[1] ω) ∂P) := by
    rw [expectedEdgeRewardFrom_def]
    have hcongr : ∫ ω, edgeRewardSum 0 (n + 1) ω ∂P =
        ∫ ω, (edgeReward (ω 1, ω 0) + edgeRewardSum 0 n ((shift StateClass)^[1] ω)) ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ edgeRewardSum_zero_succ n ω)
    rw [hcongr, integral_add h1_int h2_int]
  have hterm1 : ∫ ω, edgeReward (ω 1, ω 0) ∂P =
      (κ s {.s1}).toReal * edgeReward (.s1, s) +
      (κ s {.s2}).toReal * edgeReward (.s2, s) +
      (κ s {.s3}).toReal * edgeReward (.s3, s) := by
    have hae : ∫ ω, edgeReward (ω 1, ω 0) ∂P = ∫ ω, edgeReward (ω 1, s) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [markovChainLaw_dirac_ae_apply_zero κ s] with ω hω0
      rw [hω0]
    have hmap1 : P.map (fun ω : ℕ → StateClass ↦ ω 1) = κ s := by
      rw [Measure.markovChainLaw_map_eval (Measure.dirac s) κ 1, pow_one,
        Measure.dirac_bind (Kernel.measurable κ)]
    have him := integral_map (μ := P) (φ := fun ω : ℕ → StateClass ↦ ω 1)
      (f := fun s' : StateClass ↦ edgeReward (s', s)) (measurable_pi_apply 1).aemeasurable
      (measurable_of_countable (fun s' : StateClass ↦ edgeReward (s', s))).aestronglyMeasurable
    rw [hae, ← him, hmap1, integral_stateClass]
  have hterm2 : ∫ ω, edgeRewardSum 0 n ((shift StateClass)^[1] ω) ∂P =
      (κ s {.s1}).toReal * expectedEdgeRewardFrom p hp0 hp1 .s1 n +
      (κ s {.s2}).toReal * expectedEdgeRewardFrom p hp0 hp1 .s2 n +
      (κ s {.s3}).toReal * expectedEdgeRewardFrom p hp0 hp1 .s3 n := by
    have hmap_shift : P.map (shift StateClass)^[1] =
        (κ s {.s1}) • markovChainLaw (Measure.dirac .s1) κ +
        (κ s {.s2}) • markovChainLaw (Measure.dirac .s2) κ +
        (κ s {.s3}) • markovChainLaw (Measure.dirac .s3) κ := by
      rw [Measure.markovChainLaw_map_shift_iterate (Measure.dirac s) κ 1, pow_one,
        Measure.dirac_bind (Kernel.measurable κ), Measure.markovChainLaw_eq_comp]
      conv_lhs => rw [measure_stateClass_eq_sum_dirac (κ s)]
      rw [Measure.comp_add, Measure.comp_add, Measure.comp_smul, Measure.comp_smul,
        Measure.comp_smul, Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp,
        Measure.markovChainLaw_eq_comp]
    have hi_s1 : Integrable (edgeRewardSum 0 n)
        ((κ s {.s1}) • markovChainLaw (Measure.dirac .s1) κ) :=
      Integrable.smul_measure (integrable_edgeRewardSum 0 n _) (measure_ne_top (κ s) {.s1})
    have hi_s2 : Integrable (edgeRewardSum 0 n)
        ((κ s {.s2}) • markovChainLaw (Measure.dirac .s2) κ) :=
      Integrable.smul_measure (integrable_edgeRewardSum 0 n _) (measure_ne_top (κ s) {.s2})
    have hi_s3 : Integrable (edgeRewardSum 0 n)
        ((κ s {.s3}) • markovChainLaw (Measure.dirac .s3) κ) :=
      Integrable.smul_measure (integrable_edgeRewardSum 0 n _) (measure_ne_top (κ s) {.s3})
    have him2 := integral_map (μ := P) (φ := (shift StateClass)^[1])
      (f := edgeRewardSum 0 n) (measurable_shift_iterate 1).aemeasurable
      (integrable_edgeRewardSum 0 n (P.map (shift StateClass)^[1])).aestronglyMeasurable
    rw [← him2, hmap_shift, integral_add_measure (hi_s1.add_measure hi_s2) hi_s3,
      integral_add_measure hi_s1 hi_s2, integral_smul_measure, integral_smul_measure,
      integral_smul_measure, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      expectedEdgeRewardFrom_def, expectedEdgeRewardFrom_def, expectedEdgeRewardFrom_def]
  rw [hsplit, hterm1, hterm2]
  ring

/-- One-step recurrence from state $s_1$:
$g(n + 1, s_1) = (2 - p) + (1 - p) g(n, s_1) + p g(n, s_2)$. -/
theorem expectedEdgeRewardFrom_s1_succ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    expectedEdgeRewardFrom p hp0 hp1 .s1 (n + 1) =
      (2 - p) + (1 - p) * expectedEdgeRewardFrom p hp0 hp1 .s1 n +
        p * expectedEdgeRewardFrom p hp0 hp1 .s2 n := by
  rw [expectedEdgeRewardFrom_succ]
  simp only [errorPatternKernel_s1_s1, errorPatternKernel_s1_s2, errorPatternKernel_s1_s3,
    edgeReward_s1_s1, edgeReward_s2_s1, edgeReward_s3_s1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0, ENNReal.toReal_zero]
  ring

/-- One-step recurrence from state $s_2$:
$g(n + 1, s_2) = g(n, s_3)$. -/
theorem expectedEdgeRewardFrom_s2_succ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    expectedEdgeRewardFrom p hp0 hp1 .s2 (n + 1) =
      expectedEdgeRewardFrom p hp0 hp1 .s3 n := by
  rw [expectedEdgeRewardFrom_succ]
  simp only [errorPatternKernel_s2_s1, errorPatternKernel_s2_s2, errorPatternKernel_s2_s3,
    edgeReward_s1_s2, edgeReward_s2_s2, edgeReward_s3_s2,
    ENNReal.toReal_zero, ENNReal.toReal_one]
  ring

/-- One-step recurrence from state $s_3$:
$g(n + 1, s_3) = (1 - p) + (1 - p) g(n, s_1) + p g(n, s_2)$. -/
theorem expectedEdgeRewardFrom_s3_succ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    expectedEdgeRewardFrom p hp0 hp1 .s3 (n + 1) =
      (1 - p) + (1 - p) * expectedEdgeRewardFrom p hp0 hp1 .s1 n +
        p * expectedEdgeRewardFrom p hp0 hp1 .s2 n := by
  rw [expectedEdgeRewardFrom_succ]
  simp only [errorPatternKernel_s3_s1, errorPatternKernel_s3_s2, errorPatternKernel_s3_s3,
    edgeReward_s1_s3, edgeReward_s2_s3, edgeReward_s3_s3,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0, ENNReal.toReal_zero]
  ring

/-- Initial condition $f(0) = 0$. -/
@[simp] theorem expectedRewardS1_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedRewardS1 p hp0 hp1 0 = 0 := by
  simp [expectedRewardS1_def]

/-- Initial condition $f(1) = 2 - p$. -/
@[simp] theorem expectedRewardS1_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedRewardS1 p hp0 hp1 1 = 2 - p := by
  rw [expectedRewardS1_def, expectedEdgeRewardFrom_s1_succ]
  simp

/-- Two-step value $f(2) = (2 - p)^2 = 4 - 4p + p^2$. -/
@[simp] theorem expectedRewardS1_two (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedRewardS1 p hp0 hp1 2 = (2 - p) ^ 2 := by
  rw [expectedRewardS1_def, expectedEdgeRewardFrom_s1_succ, expectedEdgeRewardFrom_s1_succ,
    expectedEdgeRewardFrom_s2_succ, expectedEdgeRewardFrom_zero, expectedEdgeRewardFrom_zero,
    expectedEdgeRewardFrom_zero]
  ring

/-- **Second-order linear recurrence for $f(n)$**:
$f(n + 2) = (1 - p) f(n + 1) + p f(n) + 2(1 - p)$ for all $n \ge 1$. -/
theorem expectedRewardS1_succ_succ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    expectedRewardS1 p hp0 hp1 (n + 2) =
      (1 - p) * expectedRewardS1 p hp0 hp1 (n + 1) +
        p * expectedRewardS1 p hp0 hp1 n + 2 * (1 - p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [expectedRewardS1_def, expectedRewardS1_def, expectedRewardS1_def,
    expectedEdgeRewardFrom_s1_succ p hp0 hp1 (m.succ + 1),
    expectedEdgeRewardFrom_s2_succ p hp0 hp1 m.succ]
  have h1 := expectedEdgeRewardFrom_s1_succ p hp0 hp1 m
  have h3 := expectedEdgeRewardFrom_s3_succ p hp0 hp1 m
  have hm1 : m.succ = m + 1 := rfl
  rw [hm1] at *
  rw [h1, h3]
  ring

end RecurrenceRelation

/-! ### Generalized Binomial Series -/

section BinomialSeries

/-- Coefficient extraction for the formal binomial power series $(1 + X)^m$. -/
theorem powerSeries_binomial_coeff (m : ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.binomialSeries ℝ m) = Ring.choose m n := by
  simp [PowerSeries.binomialSeries_coeff]

/-- Summability of the generalized binomial series $\sum_{n \ge 0} \binom{m}{n} x^n$ to
$(1 + x)^m$ for $\|x\| < 1$. -/
theorem hasSum_real_binomialSeries (m x : ℝ) (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose m n * x ^ n) ((1 + x) ^ m) := by
  have hx' : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    exact ENNReal.ofReal_lt_one.mpr hx
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := m)).hasSum hx'
  simp only [binomialSeries_apply, zero_add, smul_eq_mul] at hs
  have hfn : (fun n : ℕ ↦ Ring.choose m n * x ^ n) =
      fun n : ℕ ↦ Ring.choose m n * (List.ofFn fun _ : Fin n ↦ x).prod := by
    ext n
    simp
  rwa [hfn]

/-- Real binomial series expansion $(1 + x)^m = \sum_{n=0}^{\infty} \binom{m}{n} x^n$ for
$\|x\| < 1$. -/
theorem real_binomialSeries_eq (m x : ℝ) (hx : ‖x‖ < 1) :
    (1 + x) ^ m = ∑' n : ℕ, Ring.choose m n * x ^ n :=
  (hasSum_real_binomialSeries m x hx).tsum_eq.symm

end BinomialSeries

/-! ### Closed-Form Expected Reward -/

section ClosedFormExpectation

/-- Partial-fraction identity for the first generating-function summand:
$\frac{1}{(1 - x)^2 (1 + p x)} =
  \frac{p / (1 + p)^2}{1 - x} + \frac{p^2 / (1 + p)^2}{1 + p x} + \frac{1 / (1 + p)}{(1 - x)^2}$. -/
theorem partialFraction_sq_one_add_mul {p x : ℝ} (hp : 1 + p ≠ 0) (hx1 : 1 - x ≠ 0)
    (hx2 : 1 + p * x ≠ 0) :
    1 / ((1 - x) ^ 2 * (1 + p * x)) =
      (p / (1 + p) ^ 2) / (1 - x) +
        (p ^ 2 / (1 + p) ^ 2) / (1 + p * x) +
        (1 / (1 + p)) / (1 - x) ^ 2 := by
  have hp2 : (1 + p) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have hx1_2 : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 hx1
  rw [div_add_div _ _ hx1 hx2, div_add_div _ _ (mul_ne_zero hx1 hx2) hx1_2,
    div_eq_div_iff (mul_ne_zero hx1_2 hx2) (mul_ne_zero (mul_ne_zero hx1 hx2) hx1_2)]
  field_simp [hp, hp2]
  ring

/-- Partial-fraction identity for the second generating-function summand:
$\frac{1}{(1 - x)(1 + p x)} = \frac{1 / (1 + p)}{1 - x} + \frac{p / (1 + p)}{1 + p x}$. -/
theorem partialFraction_one_add_mul {p x : ℝ} (hp : 1 + p ≠ 0) (hx1 : 1 - x ≠ 0)
    (hx2 : 1 + p * x ≠ 0) :
    1 / ((1 - x) * (1 + p * x)) =
      (1 / (1 + p)) / (1 - x) + (p / (1 + p)) / (1 + p * x) := by
  rw [div_add_div _ _ hx1 hx2,
    div_eq_div_iff (mul_ne_zero hx1 hx2) (mul_ne_zero hx1 hx2)]
  field_simp [hp]
  ring

/-- Coefficient combination identity combining the $[x^{n-2}]$ coefficient of $a(x)$ and
$[x^{n-1}]$ coefficient of $b(x)$ into the generating-function rational coefficient expression for
$n = m + 2 \ge 2$. -/
theorem partialFraction_coeff_combination {p : ℝ} (hp : 1 + p ≠ 0) (m : ℕ) :
    2 * (1 - p) * (p / (1 + p) ^ 2 + p ^ 2 * (-p) ^ m / (1 + p) ^ 2 + ((m : ℝ) + 1) / (1 + p)) +
      (2 - p) * (p * (-p) ^ (m + 1) / (1 + p) + 1 / (1 + p)) =
      (2 * ((m + 2 : ℕ) : ℝ) * (1 - p ^ 2) + p * (3 - p) * (1 - (-p) ^ (m + 2))) /
        (1 + p) ^ 2 := by
  have hp2 : (1 + p) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  push_cast
  field_simp [hp, hp2]
  ring

private def closedFormRewardS1 (p : ℝ) (n : ℕ) : ℝ :=
  (2 * (n : ℝ) * (1 - p ^ 2) + p * (4 - (1 - p) ^ 2 * (-p) ^ (n - 1))) / (1 + p) ^ 2

private lemma closedFormRewardS1_succ_succ {p : ℝ} (hp : 1 + p ≠ 0) (m : ℕ) :
    closedFormRewardS1 p (m + 3) =
      (1 - p) * closedFormRewardS1 p (m + 2) +
        p * closedFormRewardS1 p (m + 1) + 2 * (1 - p) := by
  have hp2 : (1 + p) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  unfold closedFormRewardS1
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp [hp, hp2]
  ring

/-- **Closed-form expected reward**: for all $p \in [0, 1]$ and $n \ge 1$,
$$f(n) = \mathbb{E}\biggl[\sum_{i=0}^{n-1} R_i \,\Big|\, Z_0 = s_1\biggr] =
  \frac{2 n (1 - p^2) + p \bigl(4 - (1 - p)^2 (-p)^{n-1}\bigr)}{(1 + p)^2}.$$ -/
theorem expectedRewardS1_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    expectedRewardS1 p hp0 hp1 n =
      (2 * (n : ℝ) * (1 - p ^ 2) + p * (4 - (1 - p) ^ 2 * (-p) ^ (n - 1))) /
        (1 + p) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  have hp_ne : 1 + p ≠ 0 := by linarith
  have hp2_ne : (1 + p) ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
  change expectedRewardS1 p hp0 hp1 (m + 1) = closedFormRewardS1 p (m + 1)
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [expectedRewardS1_one]
    unfold closedFormRewardS1
    simp only [Nat.zero_add, Nat.sub_self, pow_zero, mul_one, Nat.cast_one]
    field_simp [hp_ne, hp2_ne]
    ring
  | one =>
    rw [expectedRewardS1_two]
    unfold closedFormRewardS1
    simp only [Nat.reduceAdd, Nat.cast_ofNat]
    field_simp [hp_ne, hp2_ne]
    ring
  | more k ih0 ih1 =>
    rw [expectedRewardS1_succ_succ p hp0 hp1 (by omega : 1 ≤ k + 1), ih1, ih0,
      closedFormRewardS1_succ_succ hp_ne k]

/-- Decomposition of $f(n)$ ($n \ge 1$) into the expression omitting the $n = 0$ boundary term
plus the boundary correction $\frac{p(1 - (-p)^{n-1})}{1 + p}$. -/
theorem expectedRewardS1_eq_paper_add_correction (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    expectedRewardS1 p hp0 hp1 n =
      (2 * (n : ℝ) * (1 - p ^ 2) + p * (3 - p) * (1 - (-p) ^ n)) / (1 + p) ^ 2 +
        p * (1 - (-p) ^ (n - 1)) / (1 + p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hp_ne : 1 + p ≠ 0 := by linarith
  have hp2_ne : (1 + p) ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
  rw [expectedRewardS1_eq p hp0 hp1 hn]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
  field_simp [hp_ne, hp2_ne]
  ring

/-- Counterexample witnessing the one-summand shift discrepancy in expected cumulative reward:
$\sum_{i=0}^{1} R_i$ has $2$ terms (`expectedRewardS1 p ... 2 = (2 - p)^2`) while
$\sum_{i=0}^{0} R_i$ has $1$ term (`expectedRewardS1 p ... 1 = 2 - p`), differing by
$(2 - p)(1 - p) > 0$ for all $p \in [0, 1)$. -/
theorem expectedRewardS1_two_sub_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedRewardS1 p hp0 hp1 2 - expectedRewardS1 p hp0 hp1 1 = (2 - p) * (1 - p) := by
  rw [expectedRewardS1_two, expectedRewardS1_one]
  ring

/-- Counterexample witnessing the $n = 0$ boundary failure of the second-order reward recurrence:
$f(2) = (2 - p)^2$ exceeds $(1 - p) f(1) + p f(0) + 2(1 - p) = (1 - p)(4 - p)$ by $p > 0$ for all
$p \in (0, 1)$. -/
theorem expectedRewardS1_two_sub_recurrence_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedRewardS1 p hp0 hp1 2 -
      ((1 - p) * expectedRewardS1 p hp0 hp1 1 + p * expectedRewardS1 p hp0 hp1 0 + 2 * (1 - p)) =
      p := by
  rw [expectedRewardS1_two, expectedRewardS1_one, expectedRewardS1_zero]
  ring

/-- Counterexample witnessing the omitted $n = 0$ boundary term at $n = 2$: $f(2) = (2 - p)^2$
exceeds $\frac{4(1 - p^2) + p(3 - p)(1 - (-p)^2)}{(1 + p)^2} = (1 - p)(4 - p)$ by $p > 0$ for all
$p \in (0, 1)$. -/
theorem expectedRewardS1_two_sub_paper (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedRewardS1 p hp0 hp1 2 -
      (2 * 2 * (1 - p ^ 2) + p * (3 - p) * (1 - (-p) ^ 2)) / (1 + p) ^ 2 = p := by
  have hp_ne : 1 + p ≠ 0 := by linarith
  have hp2_ne : (1 + p) ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
  rw [expectedRewardS1_two]
  field_simp [hp_ne, hp2_ne]
  ring

/-- **Strict lower bound on expected reward**: for $0 < p < 1$ and $n \ge 1$,
$$f(n) > 2 n \frac{1 - p}{1 + p}.$$ -/
theorem expectedRewardS1_gt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) * ((1 - p) / (1 + p)) < expectedRewardS1 p hp0.le hp1.le n := by
  rw [expectedRewardS1_eq p hp0.le hp1.le hn]
  have h1p_pos : 0 < 1 + p := by linarith
  have h1p2_pos : 0 < (1 + p) ^ 2 := sq_pos_of_pos h1p_pos
  have hpow_le : (-p) ^ (n - 1) ≤ 1 := by
    calc
      (-p) ^ (n - 1) ≤ |(-p) ^ (n - 1)| := le_abs_self _
      _ = |p| ^ (n - 1) := by rw [abs_pow, abs_neg]
      _ = p ^ (n - 1) := by rw [abs_of_pos hp0]
      _ ≤ 1 := pow_le_one₀ hp0.le hp1.le
  have hsq_lt : (1 - p) ^ 2 < 1 := by
    have : 0 < 1 - p := sub_pos.mpr hp1
    nlinarith
  have hrem_pos : 0 < p * (4 - (1 - p) ^ 2 * (-p) ^ (n - 1)) := by
    have hprod_le : (1 - p) ^ 2 * (-p) ^ (n - 1) ≤ 1 := by
      calc
        (1 - p) ^ 2 * (-p) ^ (n - 1) ≤ (1 - p) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
        _ = (1 - p) ^ 2 := mul_one _
        _ ≤ 1 := hsq_lt.le
    have h4 : 0 < 4 - (1 - p) ^ 2 * (-p) ^ (n - 1) := by linarith
    positivity
  have hrew : 2 * (n : ℝ) * ((1 - p) / (1 + p)) =
      (2 * (n : ℝ) * (1 - p ^ 2)) / (1 + p) ^ 2 := by
    field_simp [h1p_pos.ne', h1p2_pos.ne']
    ring
  rw [hrew]
  exact div_lt_div_of_pos_right (lt_add_of_pos_right _ hrem_pos) h1p2_pos

end ClosedFormExpectation

/-! ### Concentration Inequality for Edge Rewards -/

section ConcentrationInequality

/-- **Moulos's edge-reward concentration inequality** specialized to the three-state error-pattern
Markov chain `errorPatternKernel p` started at $s_1$ with edge reward $g \in [0, 2]$. -/
theorem errorPattern_edgeReward_concentration {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    (markovChainLaw (Measure.dirac StateClass.s1)
        (errorPatternKernel p hp0.le hp1.le)).real
      {ω : ℕ → StateClass |
        t ≤ |∑ i ∈ Finset.range n,
          (edgeReward (ω (i + 1), ω i) -
            ∫ ω', edgeReward (ω' (i + 1), ω' i) ∂markovChainLaw (Measure.dirac StateClass.s1)
              (errorPatternKernel p hp0.le hp1.le))|} ≤
    2 * Real.exp (-t ^ 2 /
      (2 * ((1 / 4 : ℝ) * (n : ℝ) * (2 - 0) ^ 2 *
        (errorPatternHittingTime p hp0.le hp1.le) ^ 2))) := by
  have _ : Kernel.IsIrreducible Measure.count (errorPatternKernel p hp0.le hp1.le) :=
    isIrreducible_errorPatternKernel hp0 hp1
  exact markovChainLaw_measureReal_abs_sum_edge_sub_ge_le
    (errorPatternKernel p hp0.le hp1.le) (Measure.dirac StateClass.s1)
    edgeReward_mem_Icc ht hn

/-- Simplified form of `errorPattern_edgeReward_concentration` rewriting the centered sum in terms
of `expectedRewardS1` and simplifying the variance proxy
$\frac{1}{4} n (2 - 0)^2 \mathrm{Hit}_{\mathrm{tr}}^2 = n \, \mathrm{Hit}_{\mathrm{tr}}^2$. -/
theorem errorPattern_edgeReward_sum_concentration {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    (markovChainLaw (Measure.dirac StateClass.s1)
        (errorPatternKernel p hp0.le hp1.le)).real
      {ω : ℕ → StateClass |
        t ≤ |(∑ i ∈ Finset.range n, edgeReward (ω (i + 1), ω i)) -
          expectedRewardS1 p hp0.le hp1.le n|} ≤
    2 * Real.exp (-t ^ 2 / (2 * (n : ℝ) * (errorPatternHittingTime p hp0.le hp1.le) ^ 2)) := by
  let P := markovChainLaw (Measure.dirac StateClass.s1) (errorPatternKernel p hp0.le hp1.le)
  have hint : ∀ i : ℕ,
      Integrable (fun ω : ℕ → StateClass ↦ edgeReward (ω (i + 1), ω i)) P := by
    intro i
    refine Integrable.of_bound
      ((measurable_of_countable edgeReward).comp
        ((measurable_pi_apply (i + 1)).prodMk (measurable_pi_apply i))).aestronglyMeasurable
      2 (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hmem := edgeReward_mem_Icc (ω (i + 1)) (ω i)
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
    exact hmem.2
  have hsum_int : ∀ m : ℕ,
      Integrable
        (fun ω : ℕ → StateClass ↦ ∑ i ∈ Finset.range m, edgeReward (ω (i + 1), ω i)) P := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have heq :
          (fun ω : ℕ → StateClass ↦
            ∑ i ∈ Finset.range (k + 1), edgeReward (ω (i + 1), ω i)) =
          fun ω ↦ (∑ i ∈ Finset.range k, edgeReward (ω (i + 1), ω i)) +
            edgeReward (ω (k + 1), ω k) := by
        ext ω
        rw [Finset.sum_range_succ]
      rw [heq]
      exact ih.add (hint k)
  have hsum_exp :
      (∑ i ∈ Finset.range n, ∫ ω', edgeReward (ω' (i + 1), ω' i) ∂P) =
        expectedRewardS1 p hp0.le hp1.le n := by
    clear hn
    simp only [expectedRewardS1_def, expectedEdgeRewardFrom_def, edgeRewardSum_zero_eq_range]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← integral_add (hsum_int k) (hint k)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω' ↦ ?_)
      simp only [Finset.sum_range_succ]
  have hset :
      {ω : ℕ → StateClass |
        t ≤ |(∑ i ∈ Finset.range n, edgeReward (ω (i + 1), ω i)) -
          expectedRewardS1 p hp0.le hp1.le n|} =
      {ω : ℕ → StateClass |
        t ≤ |∑ i ∈ Finset.range n,
          (edgeReward (ω (i + 1), ω i) -
            ∫ ω', edgeReward (ω' (i + 1), ω' i) ∂P)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, hsum_exp]
  have hdenom :
      2 * ((1 / 4 : ℝ) * (n : ℝ) * (2 - 0) ^ 2 *
        (errorPatternHittingTime p hp0.le hp1.le) ^ 2) =
      2 * (n : ℝ) * (errorPatternHittingTime p hp0.le hp1.le) ^ 2 := by
    ring
  rw [hset, ← hdenom]
  exact errorPattern_edgeReward_concentration hp0 hp1 ht hn

end ConcentrationInequality

/-! ### Choice of $k$ and Exponential Decay of Simulation Error -/

section ChoiceOfK

private lemma sumTranscriptLengths_eq_add_lengths {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) (N : ℕ) :
    sumTranscriptLengths π xA xB e (N + 1) =
      (roundState π xA xB e (N + 1)).tmA.length + (roundState π xA xB e (N + 1)).tmB.length := by
  have hinv : ∀ k : ℕ,
      let i := k + 1
      let st := roundState π xA xB e i
      (roundStateClass π xA xB e i = .s1 ↔ st.tmA.length = st.tmB.length) ∧
      (roundStateClass π xA xB e i = .s2 ↔
        (st.tmA.length = st.tmB.length + 1 ∧ i % 2 = 0) ∨
        (st.tmB.length = st.tmA.length + 1 ∧ i % 2 = 1)) ∧
      (roundStateClass π xA xB e i = .s3 ↔
        (st.tmA.length = st.tmB.length + 1 ∧ i % 2 = 1) ∨
        (st.tmB.length = st.tmA.length + 1 ∧ i % 2 = 0)) ∧
      sumTranscriptLengths π xA xB e i = st.tmA.length + st.tmB.length := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
    | succ m ih =>
      obtain ⟨ih1, ih2, ih3, ihsum⟩ := ih
      have hi : 1 ≤ m + 1 := by omega
      have hnext := roundStateClass_succ π xA xB e hi
      have hsub := sumTranscriptLengths_succ_sub_eq_edgeReward π xA xB e hi
      cases hz : roundStateClass π xA xB e (m + 1)
      · rw [hz] at hnext hsub
        have heq := ih1.mp hz
        cases her : e (m + 1 - 1)
        · rw [her] at hnext
          obtain ⟨hA, hB⟩ := roundState_succ_of_eq_noErase π xA xB e hi heq her
          rw [hnext] at hsub
          simp only [edgeReward_s1_s1] at hsub
          have hsum' : sumTranscriptLengths π xA xB e (m + 1 + 1) =
              sumTranscriptLengths π xA xB e (m + 1) + 2 := by exact_mod_cast (by linarith :
            (sumTranscriptLengths π xA xB e (m + 1 + 1) : ℝ) =
              (sumTranscriptLengths π xA xB e (m + 1) : ℝ) + 2)
          refine ⟨by simp [hnext]; omega, by simp [hnext]; omega,
            by simp [hnext]; omega, by omega⟩
        · rw [her] at hnext
          rcases Nat.even_or_odd (m + 1) with hev | hodd
          · obtain ⟨hB, hA⟩ := roundState_succ_of_eq_even_erase π xA xB e hi heq hev her
            rw [hnext] at hsub
            simp only [edgeReward_s2_s1] at hsub
            have hmod : (m + 1) % 2 = 0 := Nat.even_iff.mp hev
            have hsum' : sumTranscriptLengths π xA xB e (m + 1 + 1) =
                sumTranscriptLengths π xA xB e (m + 1) + 1 := by exact_mod_cast (by linarith :
              (sumTranscriptLengths π xA xB e (m + 1 + 1) : ℝ) =
                (sumTranscriptLengths π xA xB e (m + 1) : ℝ) + 1)
            refine ⟨by simp [hnext]; omega, by simp [hnext]; omega,
              by simp [hnext]; omega, by omega⟩
          · obtain ⟨hA, hB⟩ := roundState_succ_of_eq_odd_erase π xA xB e hi heq hodd her
            rw [hnext] at hsub
            simp only [edgeReward_s2_s1] at hsub
            have hmod : (m + 1) % 2 = 1 := Nat.odd_iff.mp hodd
            have hsum' : sumTranscriptLengths π xA xB e (m + 1 + 1) =
                sumTranscriptLengths π xA xB e (m + 1) + 1 := by exact_mod_cast (by linarith :
              (sumTranscriptLengths π xA xB e (m + 1 + 1) : ℝ) =
                (sumTranscriptLengths π xA xB e (m + 1) : ℝ) + 1)
            refine ⟨by simp [hnext]; omega, by simp [hnext]; omega,
              by simp [hnext]; omega, by omega⟩
      · rw [hz] at hnext hsub
        rcases ih2.mp hz with ⟨hg, hi0⟩ | ⟨hg, hi1⟩
        · have hev : Even (m + 1) := Nat.even_iff.mpr hi0
          obtain ⟨hA, hB⟩ := roundState_succ_of_tmA_eq_tmB_add_one_even π xA xB e hi hg hev
          rw [hnext] at hsub
          simp only [edgeReward_s3_s2] at hsub
          have hsum' : sumTranscriptLengths π xA xB e (m + 1 + 1) =
              sumTranscriptLengths π xA xB e (m + 1) := by exact_mod_cast (by linarith :
            (sumTranscriptLengths π xA xB e (m + 1 + 1) : ℝ) =
              (sumTranscriptLengths π xA xB e (m + 1) : ℝ))
          refine ⟨by simp [hnext, hA, hB]; omega, by simp [hnext, hA, hB]; omega,
            by simp [hnext, hA, hB]; omega, by simp [hA, hB]; omega⟩
        · have hodd : Odd (m + 1) := Nat.odd_iff.mpr hi1
          obtain ⟨hA, hB⟩ := roundState_succ_of_tmB_eq_tmA_add_one_odd π xA xB e hi hg hodd
          rw [hnext] at hsub
          simp only [edgeReward_s3_s2] at hsub
          have hsum' : sumTranscriptLengths π xA xB e (m + 1 + 1) =
              sumTranscriptLengths π xA xB e (m + 1) := by exact_mod_cast (by linarith :
            (sumTranscriptLengths π xA xB e (m + 1 + 1) : ℝ) =
              (sumTranscriptLengths π xA xB e (m + 1) : ℝ))
          refine ⟨by simp [hnext, hA, hB]; omega, by simp [hnext, hA, hB]; omega,
            by simp [hnext, hA, hB]; omega, by simp [hA, hB]; omega⟩
      · rw [hz] at hnext hsub
        rcases ih3.mp hz with ⟨hg, hi1⟩ | ⟨hg, hi0⟩
        · have hodd : Odd (m + 1) := Nat.odd_iff.mpr hi1
          cases her : e (m + 1 - 1)
          · rw [her] at hnext
            obtain ⟨hA, hB⟩ :=
              (roundState_succ_of_tmA_eq_tmB_add_one_odd π xA xB e hi hg hodd).1 her
            rw [hnext] at hsub
            simp only [edgeReward_s1_s3] at hsub
            have hsum' : sumTranscriptLengths π xA xB e (m + 1 + 1) =
                sumTranscriptLengths π xA xB e (m + 1) + 1 := by exact_mod_cast (by linarith :
              (sumTranscriptLengths π xA xB e (m + 1 + 1) : ℝ) =
                (sumTranscriptLengths π xA xB e (m + 1) : ℝ) + 1)
            refine ⟨by simp [hnext]; omega, by simp [hnext]; omega,
              by simp [hnext]; omega, by omega⟩
          · rw [her] at hnext
            obtain ⟨hA, hB⟩ :=
              (roundState_succ_of_tmA_eq_tmB_add_one_odd π xA xB e hi hg hodd).2 her
            rw [hnext] at hsub
            simp only [edgeReward_s2_s3] at hsub
            have hsum' : sumTranscriptLengths π xA xB e (m + 1 + 1) =
                sumTranscriptLengths π xA xB e (m + 1) := by exact_mod_cast (by linarith :
              (sumTranscriptLengths π xA xB e (m + 1 + 1) : ℝ) =
                (sumTranscriptLengths π xA xB e (m + 1) : ℝ))
            refine ⟨by simp [hnext]; omega, by simp [hnext]; omega,
              by simp [hnext]; omega, by omega⟩
        · have hev : Even (m + 1) := Nat.even_iff.mpr hi0
          cases her : e (m + 1 - 1)
          · rw [her] at hnext
            obtain ⟨hB, hA⟩ :=
              (roundState_succ_of_tmB_eq_tmA_add_one_even π xA xB e hi hg hev).1 her
            rw [hnext] at hsub
            simp only [edgeReward_s1_s3] at hsub
            have hsum' : sumTranscriptLengths π xA xB e (m + 1 + 1) =
                sumTranscriptLengths π xA xB e (m + 1) + 1 := by exact_mod_cast (by linarith :
              (sumTranscriptLengths π xA xB e (m + 1 + 1) : ℝ) =
                (sumTranscriptLengths π xA xB e (m + 1) : ℝ) + 1)
            refine ⟨by simp [hnext]; omega, by simp [hnext]; omega,
              by simp [hnext]; omega, by omega⟩
          · rw [her] at hnext
            obtain ⟨hB, hA⟩ :=
              (roundState_succ_of_tmB_eq_tmA_add_one_even π xA xB e hi hg hev).2 her
            rw [hnext] at hsub
            simp only [edgeReward_s2_s3] at hsub
            have hsum' : sumTranscriptLengths π xA xB e (m + 1 + 1) =
                sumTranscriptLengths π xA xB e (m + 1) := by exact_mod_cast (by linarith :
              (sumTranscriptLengths π xA xB e (m + 1 + 1) : ℝ) =
                (sumTranscriptLengths π xA xB e (m + 1) : ℝ))
            refine ⟨by simp [hnext]; omega, by simp [hnext]; omega,
              by simp [hnext]; omega, by omega⟩
  exact (hinv N).2.2.2

private lemma choice_one_sub_p_gt {ε : ℝ} (hε1 : ε < 1)
    {k : ℕ} (hk : (2 / (1 - ε) ^ 2 - 1 : ℝ) < k) :
    2 / ((k : ℝ) + 1) < 1 - twoUseErasureProb ε := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hsq_pos : 0 < (1 - ε) ^ 2 := sq_pos_of_pos h1ε_pos
  have hk_gt : 2 / (1 - ε) ^ 2 < (k : ℝ) + 1 := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := lt_trans (by positivity) hk_gt
  rw [twoUseErasureProb_def]
  have hrew : 1 - (1 - (1 - ε) ^ 2) = (1 - ε) ^ 2 := by ring
  rw [hrew, div_lt_iff₀ hk1_pos]
  have hmul : 2 < ((k : ℝ) + 1) * (1 - ε) ^ 2 := (div_lt_iff₀ hsq_pos).mp hk_gt
  linarith

private lemma choice_drift_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : (2 / (1 - ε) ^ 2 - 1 : ℝ) < k) :
    0 < (1 - twoUseErasureProb ε) / (1 + twoUseErasureProb ε) - 1 / (k : ℝ) := by
  set p := twoUseErasureProb ε
  have hp0 : 0 < p := twoUseErasureProb_pos hε0 hε1
  have h1p_gt := choice_one_sub_p_gt hε1 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have h1p_pos : 0 < 1 + p := by linarith
  have hmul : 2 < (1 - p) * ((k : ℝ) + 1) := (div_lt_iff₀ hk1_pos).mp h1p_gt
  have hcross : 1 + p < (1 - p) * (k : ℝ) := by linarith
  rw [sub_pos, div_lt_div_iff₀ hk_pos h1p_pos]
  linarith

private lemma errorPatternHittingTime_twoUse_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < errorPatternHittingTime (twoUseErasureProb ε)
      (twoUseErasureProb_nonneg hε0.le hε1.le) (twoUseErasureProb_le_one ε) :=
  errorPatternHittingTime_pos (twoUseErasureProb_pos hε0 hε1) (twoUseErasureProb_lt_one hε1)

/-- **Finite-$n_0$ exponential bound on insufficient transcript progress**: for
$0 < \varepsilon < 1$, $k \ge 1$ with $k > \frac{2}{(1 - \varepsilon)^2} - 1$, and $n_0 \ge 1$,
$$\Pr\bigl(T_{k n_0 + 1} < 2 n_0\bigr) \le
  2 \exp\biggl(-\frac{2 k n_0}{\mathrm{Hit}_{\mathrm{tr}}^2}
    \Bigl(\frac{1 - p}{1 + p} - \frac{1}{k}\Bigr)^2\biggr).$$ -/
theorem becNoisePMF_real_sumTranscriptLengths_lt_le_exp
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {k n₀ : ℕ} (hk1 : 1 ≤ k) (hn₀ : 1 ≤ n₀)
    (hk : (2 / (1 - ε) ^ 2 - 1 : ℝ) < k)
    {X_A X_B : Type*} (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) :
    let p := twoUseErasureProb ε
    let H := errorPatternHittingTime p
      (twoUseErasureProb_nonneg hε0.le hε1.le) (twoUseErasureProb_le_one ε)
    (becNoisePMF (2 * (k * n₀)) ε hε0.le hε1.le).toMeasure.real
      {u : Fin (2 * (k * n₀)) → Bool |
        sumTranscriptLengths π xA xB (extendRoundMask (k * n₀) (roundErased (k * n₀) u))
          (k * n₀ + 1) < 2 * n₀} ≤
    2 * Real.exp (-(2 * ((k * n₀ : ℕ) : ℝ) / H ^ 2) *
      ((1 - p) / (1 + p) - 1 / (k : ℝ)) ^ 2) := by
  dsimp only
  have hH_pos := errorPatternHittingTime_twoUse_pos hε0 hε1
  set p := twoUseErasureProb ε
  have hp0 : 0 < p := twoUseErasureProb_pos hε0 hε1
  have hp1 : p < 1 := twoUseErasureProb_lt_one hε1
  set H := errorPatternHittingTime p (twoUseErasureProb_nonneg hε0.le hε1.le)
    (twoUseErasureProb_le_one ε)
  set N := k * n₀
  have hN1 : 1 ≤ N := Nat.mul_pos hk1 hn₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hdrift : 0 < (1 - p) / (1 + p) - 1 / (k : ℝ) := choice_drift_pos hε0 hε1 hk1 hk
  let t : ℝ := 2 * (N : ℝ) * ((1 - p) / (1 + p)) - 2 * (n₀ : ℝ)
  have ht_eq : t = 2 * (N : ℝ) * ((1 - p) / (1 + p) - 1 / (k : ℝ)) := by
    dsimp only [t, N]
    push_cast
    field_simp [hk_pos.ne']
  have ht_pos : 0 < t := by
    rw [ht_eq]
    positivity
  rw [becNoisePMF_real_sumTranscriptLengths_lt_eq N n₀ ε hε0.le hε1.le π xA xB]
  let P := markovChainLaw (Measure.dirac StateClass.s1)
    (errorPatternKernel p (twoUseErasureProb_nonneg hε0.le hε1.le) (twoUseErasureProb_le_one ε))
  have hsub :
      {ω : ℕ → StateClass |
        (∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r)) < 2 * (n₀ : ℝ)} ⊆
      {ω : ℕ → StateClass |
        t ≤ |(∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r)) -
          expectedRewardS1 p (twoUseErasureProb_nonneg hε0.le hε1.le)
            (twoUseErasureProb_le_one ε) N|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hexp_gt : 2 * (N : ℝ) * ((1 - p) / (1 + p)) <
        expectedRewardS1 p (twoUseErasureProb_nonneg hε0.le hε1.le)
          (twoUseErasureProb_le_one ε) N :=
      expectedRewardS1_gt hp0 hp1 hN1
    have hdiff : t ≤ expectedRewardS1 p (twoUseErasureProb_nonneg hε0.le hε1.le)
        (twoUseErasureProb_le_one ε) N -
        (∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r)) := by
      dsimp only [t]
      linarith
    exact hdiff.trans (by rw [← neg_sub]; exact neg_le_abs _)
  have hmono :
      P.real {ω : ℕ → StateClass |
        (∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r)) < 2 * (n₀ : ℝ)} ≤
      P.real {ω : ℕ → StateClass |
        t ≤ |(∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r)) -
          expectedRewardS1 p (twoUseErasureProb_nonneg hε0.le hε1.le)
            (twoUseErasureProb_le_one ε) N|} :=
    measureReal_mono hsub
  have hconc := errorPattern_edgeReward_sum_concentration hp0 hp1 ht_pos hN1
  have hexp_simp :
      -t ^ 2 / (2 * (N : ℝ) * H ^ 2) =
        -(2 * (N : ℝ) / H ^ 2) * ((1 - p) / (1 + p) - 1 / (k : ℝ)) ^ 2 := by
    rw [ht_eq]
    field_simp [hN_pos.ne', (sq_pos_of_pos hH_pos).ne']
  calc
    P.real {ω : ℕ → StateClass |
        (∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r)) < 2 * (n₀ : ℝ)}
      ≤ P.real {ω : ℕ → StateClass |
          t ≤ |(∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r)) -
            expectedRewardS1 p (twoUseErasureProb_nonneg hε0.le hε1.le)
              (twoUseErasureProb_le_one ε) N|} := hmono
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (N : ℝ) * H ^ 2)) := hconc
    _ = 2 * Real.exp (-(2 * (N : ℝ) / H ^ 2) * ((1 - p) / (1 + p) - 1 / (k : ℝ)) ^ 2) := by
          rw [hexp_simp]

/-- **Exponential decay of the error bound as $n_0 \to \infty$**: for $0 < \varepsilon < 1$ and
$k \ge 1$ with $k > \frac{2}{(1 - \varepsilon)^2} - 1$,
$$2 \exp\biggl(-\frac{2 k n_0}{\mathrm{Hit}_{\mathrm{tr}}^2}
  \Bigl(\frac{1 - p}{1 + p} - \frac{1}{k}\Bigr)^2\biggr) \longrightarrow 0
  \quad (n_0 \to \infty).$$ -/
theorem tendsto_becNoisePMF_real_sumTranscriptLengths_lt_zero
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : (2 / (1 - ε) ^ 2 - 1 : ℝ) < k) :
    let p := twoUseErasureProb ε
    let H := errorPatternHittingTime p
      (twoUseErasureProb_nonneg hε0.le hε1.le) (twoUseErasureProb_le_one ε)
    Tendsto (fun n₀ : ℕ ↦
      2 * Real.exp (-(2 * ((k * n₀ : ℕ) : ℝ) / H ^ 2) *
        ((1 - p) / (1 + p) - 1 / (k : ℝ)) ^ 2)) atTop (nhds 0) := by
  dsimp only
  have hH_pos := errorPatternHittingTime_twoUse_pos hε0 hε1
  set p := twoUseErasureProb ε
  set H := errorPatternHittingTime p (twoUseErasureProb_nonneg hε0.le hε1.le)
    (twoUseErasureProb_le_one ε)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hdrift : 0 < (1 - p) / (1 + p) - 1 / (k : ℝ) := choice_drift_pos hε0 hε1 hk1 hk
  let c : ℝ := (2 * (k : ℝ) / H ^ 2) * ((1 - p) / (1 + p) - 1 / (k : ℝ)) ^ 2
  have hc_pos : 0 < c := by
    dsimp only [c]
    positivity
  have hfn : (fun n₀ : ℕ ↦
      2 * Real.exp (-(2 * ((k * n₀ : ℕ) : ℝ) / H ^ 2) *
        ((1 - p) / (1 + p) - 1 / (k : ℝ)) ^ 2)) =
      fun n₀ : ℕ ↦ 2 * Real.exp (-(c * (n₀ : ℝ))) := by
    funext n₀
    congr 2
    dsimp only [c]
    push_cast
    ring
  rw [hfn]
  have hmul : Tendsto (fun n₀ : ℕ ↦ c * (n₀ : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop
  have hneg : Tendsto (fun n₀ : ℕ ↦ -(c * (n₀ : ℝ))) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hmul
  have hexp : Tendsto (fun n₀ : ℕ ↦ Real.exp (-(c * (n₀ : ℝ)))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  simpa using hexp.const_mul 2

private lemma becNoisePMF_real_sim_error_le_exp
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {k n₀ : ℕ} (hk1 : 1 ≤ k) (hn₀ : 1 ≤ n₀)
    (hk : (2 / (1 - ε) ^ 2 - 1 : ℝ) < k)
    {X_A X_B : Type*} (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) :
    let p := twoUseErasureProb ε
    let H := errorPatternHittingTime p
      (twoUseErasureProb_nonneg hε0.le hε1.le) (twoUseErasureProb_le_one ε)
    (becNoisePMF (2 * (k * n₀)) ε hε0.le hε1.le).toMeasure.real
      {u : Fin (2 * (k * n₀)) → Bool |
        simEstimateA n₀
          (roundState π xA xB (extendRoundMask (k * n₀) (roundErased (k * n₀) u))
            (k * n₀ + 1)) ≠ π.transcript xA xB ∨
        simEstimateB n₀
          (roundState π xA xB (extendRoundMask (k * n₀) (roundErased (k * n₀) u))
            (k * n₀ + 1)) ≠ π.transcript xA xB} ≤
    2 * Real.exp (-(2 * ((k * n₀ : ℕ) : ℝ) / H ^ 2) *
      ((1 - p) / (1 + p) - 1 / (k : ℝ)) ^ 2) := by
  dsimp only
  have hsub :
      {u : Fin (2 * (k * n₀)) → Bool |
        simEstimateA n₀
          (roundState π xA xB (extendRoundMask (k * n₀) (roundErased (k * n₀) u))
            (k * n₀ + 1)) ≠ π.transcript xA xB ∨
        simEstimateB n₀
          (roundState π xA xB (extendRoundMask (k * n₀) (roundErased (k * n₀) u))
            (k * n₀ + 1)) ≠ π.transcript xA xB} ⊆
      {u : Fin (2 * (k * n₀)) → Bool |
        sumTranscriptLengths π xA xB (extendRoundMask (k * n₀) (roundErased (k * n₀) u))
          (k * n₀ + 1) < 2 * n₀} := by
    intro u hu
    simp only [Set.mem_ofPred_eq] at hu ⊢
    by_contra hnot
    push Not at hnot
    rw [sumTranscriptLengths_eq_add_lengths] at hnot
    obtain ⟨hA, hB⟩ := sim_correct_of_sum_length_ge π xA xB
      (extendRoundMask (k * n₀) (roundErased (k * n₀) u)) (N := k * n₀) hnot
    rcases hu with hneA | hneB
    · exact hneA hA
    · exact hneB hB
  exact (measureReal_mono hsub).trans
    (becNoisePMF_real_sumTranscriptLengths_lt_le_exp hε0 hε1 hk1 hn₀ hk π xA xB)

/-- **Uniform worst-case simulation error limit over inputs $(x_A, x_B)$**: for any sequence
of alternating protocols $\pi_{n_0}$ on input types $X_{A,n_0}, X_{B,n_0}$ and
$k > \frac{2}{(1 - \varepsilon)^2} - 1$, the worst-case failure probability over
$(x_A, x_B) \in X_{A,n_0} \times X_{B,n_0}$ tends to $0$ as $n_0 \to \infty$. -/
theorem tendsto_sSup_becNoisePMF_real_error_zero
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : (2 / (1 - ε) ^ 2 - 1 : ℝ) < k)
    {X_A X_B : ℕ → Type*}
    (π : ∀ n₀ : ℕ, AlternatingProtocol (X_A n₀) (X_B n₀) n₀) :
    Tendsto (fun n₀ : ℕ ↦
      sSup (Set.range fun q : X_A n₀ × X_B n₀ ↦
        (becNoisePMF (2 * (k * n₀)) ε hε0.le hε1.le).toMeasure.real
          {u : Fin (2 * (k * n₀)) → Bool |
            simEstimateA n₀
              (roundState (π n₀) q.1 q.2 (extendRoundMask (k * n₀) (roundErased (k * n₀) u))
                (k * n₀ + 1)) ≠ (π n₀).transcript q.1 q.2 ∨
            simEstimateB n₀
              (roundState (π n₀) q.1 q.2 (extendRoundMask (k * n₀) (roundErased (k * n₀) u))
                (k * n₀ + 1)) ≠ (π n₀).transcript q.1 q.2})) atTop (nhds 0) := by
  let p := twoUseErasureProb ε
  let H := errorPatternHittingTime p
    (twoUseErasureProb_nonneg hε0.le hε1.le) (twoUseErasureProb_le_one ε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_becNoisePMF_real_sumTranscriptLengths_lt_zero hε0 hε1 hk1 hk) ?_ ?_
  · refine Filter.Eventually.of_forall fun n₀ ↦ ?_
    exact Real.sSup_nonneg (by rintro _ ⟨q, rfl⟩; exact measureReal_nonneg)
  · filter_upwards [eventually_ge_atTop 1] with n₀ hn₀
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨q, rfl⟩
    exact becNoisePMF_real_sim_error_le_exp hε0 hε1 hk1 hn₀ hk (π n₀) q.1 q.2

/-- **Uniform worst-case simulation error limit across all protocols and inputs**: for
$0 < \varepsilon < 1$ and $k > \frac{2}{(1 - \varepsilon)^2} - 1$, the supremum of the
simulation failure probability over all $n_0$-round alternating protocols $\pi$ on input spaces
$X_A, X_B$ and all $(x_A, x_B) \in X_A \times X_B$ tends to $0$ as $n_0 \to \infty$. -/
theorem tendsto_sSup_all_protocols_becNoisePMF_real_error_zero
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : (2 / (1 - ε) ^ 2 - 1 : ℝ) < k)
    (X_A X_B : Type*) :
    Tendsto (fun n₀ : ℕ ↦
      sSup (Set.range fun q : AlternatingProtocol X_A X_B n₀ × X_A × X_B ↦
        (becNoisePMF (2 * (k * n₀)) ε hε0.le hε1.le).toMeasure.real
          {u : Fin (2 * (k * n₀)) → Bool |
            simEstimateA n₀
              (roundState q.1 q.2.1 q.2.2 (extendRoundMask (k * n₀) (roundErased (k * n₀) u))
                (k * n₀ + 1)) ≠ q.1.transcript q.2.1 q.2.2 ∨
            simEstimateB n₀
              (roundState q.1 q.2.1 q.2.2 (extendRoundMask (k * n₀) (roundErased (k * n₀) u))
                (k * n₀ + 1)) ≠ q.1.transcript q.2.1 q.2.2})) atTop (nhds 0) := by
  let p := twoUseErasureProb ε
  let H := errorPatternHittingTime p
    (twoUseErasureProb_nonneg hε0.le hε1.le) (twoUseErasureProb_le_one ε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_becNoisePMF_real_sumTranscriptLengths_lt_zero hε0 hε1 hk1 hk) ?_ ?_
  · refine Filter.Eventually.of_forall fun n₀ ↦ ?_
    exact Real.sSup_nonneg (by rintro _ ⟨q, rfl⟩; exact measureReal_nonneg)
  · filter_upwards [eventually_ge_atTop 1] with n₀ hn₀
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨q, rfl⟩
    exact becNoisePMF_real_sim_error_le_exp hε0 hε1 hk1 hn₀ hk q.1 q.2.1 q.2.2

private lemma real_kappa_drift_pos {ε κ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hκ : (2 / (1 - ε) ^ 2 - 1 : ℝ) < κ) :
    1 < κ ∧ 0 < (1 - twoUseErasureProb ε) / (1 + twoUseErasureProb ε) - 1 / κ := by
  set p := twoUseErasureProb ε
  have hp0 : 0 < p := twoUseErasureProb_pos hε0 hε1
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hsq_pos : 0 < (1 - ε) ^ 2 := sq_pos_of_pos h1ε_pos
  have hsq_le : (1 - ε) ^ 2 ≤ 1 := pow_le_one₀ h1ε_pos.le (by linarith)
  have h2div : 2 ≤ 2 / (1 - ε) ^ 2 := (le_div_iff₀ hsq_pos).mpr (by linarith)
  have hκ1 : 1 < κ := by linarith
  have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ1
  have h1p_pos : 0 < 1 + p := by linarith
  have h1p_eq : 1 - p = (1 - ε) ^ 2 := by
    dsimp only [p]
    rw [twoUseErasureProb_def]
    ring
  have hmul : 2 < (κ + 1) * (1 - ε) ^ 2 := (div_lt_iff₀ hsq_pos).mp (by linarith)
  have hcross : 1 + p < (1 - p) * κ := by
    rw [h1p_eq]
    have : 1 + p = 2 - (1 - ε) ^ 2 := by
      dsimp only [p]
      rw [twoUseErasureProb_def]
      ring
    linarith
  refine ⟨hκ1, ?_⟩
  rw [sub_pos, div_lt_div_iff₀ hκ_pos h1p_pos]
  linarith

/-- **Real-parameter ceiling exponential error decay**: for $0 < \varepsilon < 1$, real
$\kappa > \frac{2}{(1 - \varepsilon)^2} - 1$, and $N = \lceil \kappa n_0 \rceil$ rounds, the
worst-case simulation failure probability over inputs $(x_A, x_B)$ tends to $0$ as
$n_0 \to \infty$. -/
theorem tendsto_sSup_becNoisePMF_real_error_ceil_zero
    {ε κ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hκ : (2 / (1 - ε) ^ 2 - 1 : ℝ) < κ)
    {X_A X_B : ℕ → Type*}
    (π : ∀ n₀ : ℕ, AlternatingProtocol (X_A n₀) (X_B n₀) n₀) :
    Tendsto (fun n₀ : ℕ ↦
      let N := Nat.ceil (κ * (n₀ : ℝ))
      sSup (Set.range fun q : X_A n₀ × X_B n₀ ↦
        (becNoisePMF (2 * N) ε hε0.le hε1.le).toMeasure.real
          {u : Fin (2 * N) → Bool |
            simEstimateA n₀
              (roundState (π n₀) q.1 q.2 (extendRoundMask N (roundErased N u))
                (N + 1)) ≠ (π n₀).transcript q.1 q.2 ∨
            simEstimateB n₀
              (roundState (π n₀) q.1 q.2 (extendRoundMask N (roundErased N u))
                (N + 1)) ≠ (π n₀).transcript q.1 q.2})) atTop (nhds 0) := by
  have hH_pos := errorPatternHittingTime_twoUse_pos hε0 hε1
  set p := twoUseErasureProb ε
  have hp0 : 0 < p := twoUseErasureProb_pos hε0 hε1
  have hp1 : p < 1 := twoUseErasureProb_lt_one hε1
  set H := errorPatternHittingTime p (twoUseErasureProb_nonneg hε0.le hε1.le)
    (twoUseErasureProb_le_one ε)
  have hH_pos : 0 < H := errorPatternHittingTime_pos hp0 hp1
  obtain ⟨hκ1, hdrift⟩ := real_kappa_drift_pos hε0 hε1 hκ
  have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ1
  let δ : ℝ := (1 - p) / (1 + p) - 1 / κ
  let c : ℝ := (2 * κ / H ^ 2) * δ ^ 2
  have hc_pos : 0 < c := by dsimp only [c, δ]; positivity
  have hlim_env : Tendsto (fun n₀ : ℕ ↦ 2 * Real.exp (-(c * (n₀ : ℝ)))) atTop (nhds 0) := by
    have hmul : Tendsto (fun n₀ : ℕ ↦ c * (n₀ : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun n₀ : ℕ ↦ -(c * (n₀ : ℝ))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hmul
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_env ?_ ?_
  · refine Filter.Eventually.of_forall fun n₀ ↦ ?_
    exact Real.sSup_nonneg (by rintro _ ⟨q, rfl⟩; exact measureReal_nonneg)
  · filter_upwards [eventually_ge_atTop 1] with n₀ hn₀
    dsimp only
    set N := Nat.ceil (κ * (n₀ : ℝ))
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
    have hN_ge_real : κ * (n₀ : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
    have hN1 : 1 ≤ N := by
      have : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (mul_pos hκ_pos hn₀_pos) hN_ge_real
      exact Nat.cast_pos.mp this
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨q, rfl⟩
    dsimp only
    have hsub :
        {u : Fin (2 * N) → Bool |
          simEstimateA n₀
            (roundState (π n₀) q.1 q.2 (extendRoundMask N (roundErased N u))
              (N + 1)) ≠ (π n₀).transcript q.1 q.2 ∨
          simEstimateB n₀
            (roundState (π n₀) q.1 q.2 (extendRoundMask N (roundErased N u))
              (N + 1)) ≠ (π n₀).transcript q.1 q.2} ⊆
        {u : Fin (2 * N) → Bool |
          sumTranscriptLengths (π n₀) q.1 q.2 (extendRoundMask N (roundErased N u))
            (N + 1) < 2 * n₀} := by
      intro u hu
      simp only [Set.mem_ofPred_eq] at hu ⊢
      by_contra hnot
      push Not at hnot
      rw [sumTranscriptLengths_eq_add_lengths] at hnot
      obtain ⟨hA, hB⟩ := sim_correct_of_sum_length_ge (π n₀) q.1 q.2
        (extendRoundMask N (roundErased N u)) (N := N) hnot
      rcases hu with hneA | hneB
      · exact hneA hA
      · exact hneB hB
    let t : ℝ := 2 * (N : ℝ) * ((1 - p) / (1 + p)) - 2 * (n₀ : ℝ)
    have hn₀_div_le : (n₀ : ℝ) / (N : ℝ) ≤ 1 / κ := by
      rw [div_le_div_iff₀ hN_pos hκ_pos]
      linarith
    have ht_ge : 2 * (N : ℝ) * δ ≤ t := by
      have h1 : t = 2 * (N : ℝ) * ((1 - p) / (1 + p) - (n₀ : ℝ) / (N : ℝ)) := by
        dsimp only [t]; field_simp [hN_pos.ne']
      rw [h1]
      dsimp only [δ]
      nlinarith
    have ht_pos : 0 < t := lt_of_lt_of_le (by dsimp only [δ]; positivity) ht_ge
    have hcouple := becNoisePMF_real_sumTranscriptLengths_lt_eq N n₀ ε hε0.le hε1.le (π n₀) q.1 q.2
    let P := markovChainLaw (Measure.dirac StateClass.s1)
      (errorPatternKernel p (twoUseErasureProb_nonneg hε0.le hε1.le) (twoUseErasureProb_le_one ε))
    have hsub_mc :
        {ω : ℕ → StateClass |
          (∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r)) < 2 * (n₀ : ℝ)} ⊆
        {ω : ℕ → StateClass |
          t ≤ |(∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r)) -
            expectedRewardS1 p (twoUseErasureProb_nonneg hε0.le hε1.le)
              (twoUseErasureProb_le_one ε) N|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hexp_gt := expectedRewardS1_gt hp0 hp1 hN1
      have hdiff : t ≤ expectedRewardS1 p (twoUseErasureProb_nonneg hε0.le hε1.le)
          (twoUseErasureProb_le_one ε) N -
          (∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r)) := by
        dsimp only [t]; linarith
      exact hdiff.trans (by rw [← neg_sub]; exact neg_le_abs _)
    have hconc := errorPattern_edgeReward_sum_concentration hp0 hp1 ht_pos hN1
    have hexp_bound :
        -t ^ 2 / (2 * (N : ℝ) * H ^ 2) ≤ -(c * (n₀ : ℝ)) := by
      have ht_sq : (2 * (N : ℝ) * δ) ^ 2 ≤ t ^ 2 := by
        nlinarith [show 0 ≤ 2 * (N : ℝ) * δ by dsimp only [δ]; positivity]
      have hN_sq : κ * (n₀ : ℝ) * δ ^ 2 ≤ (N : ℝ) * δ ^ 2 :=
        mul_le_mul_of_nonneg_right hN_ge_real (sq_nonneg δ)
      have hnum : 2 * (κ * (n₀ : ℝ)) * δ ^ 2 ≤ 2 * (N : ℝ) * δ ^ 2 := by linarith
      have hstep1 :
          -(2 * (N : ℝ) * δ ^ 2 / H ^ 2) ≤ -(c * (n₀ : ℝ)) := by
        dsimp only [c]
        rw [neg_le_neg_iff]
        calc (2 * κ / H ^ 2) * δ ^ 2 * (n₀ : ℝ)
            = (2 * (κ * (n₀ : ℝ)) * δ ^ 2) / H ^ 2 := by ring
          _ ≤ (2 * (N : ℝ) * δ ^ 2) / H ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg H)
      have hstep2 :
          -t ^ 2 / (2 * (N : ℝ) * H ^ 2) ≤ -(2 * (N : ℝ) * δ ^ 2 / H ^ 2) := by
        have hden_pos : 0 < 2 * (N : ℝ) * H ^ 2 := by positivity
        have hH2_pos : 0 < H ^ 2 := sq_pos_of_pos hH_pos
        rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hH2_pos hden_pos]
        nlinarith
      exact hstep2.trans hstep1
    calc
      (becNoisePMF (2 * N) ε hε0.le hε1.le).toMeasure.real
          {u : Fin (2 * N) → Bool |
            simEstimateA n₀
              (roundState (π n₀) q.1 q.2 (extendRoundMask N (roundErased N u))
                (N + 1)) ≠ (π n₀).transcript q.1 q.2 ∨
            simEstimateB n₀
              (roundState (π n₀) q.1 q.2 (extendRoundMask N (roundErased N u))
                (N + 1)) ≠ (π n₀).transcript q.1 q.2}
        ≤ (becNoisePMF (2 * N) ε hε0.le hε1.le).toMeasure.real
            {u : Fin (2 * N) → Bool |
              sumTranscriptLengths (π n₀) q.1 q.2 (extendRoundMask N (roundErased N u))
                (N + 1) < 2 * n₀} := measureReal_mono hsub
      _ = P.real {ω : ℕ → StateClass |
            (∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r)) < 2 * (n₀ : ℝ)} := hcouple
      _ ≤ P.real {ω : ℕ → StateClass |
            t ≤ |(∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r)) -
              expectedRewardS1 p (twoUseErasureProb_nonneg hε0.le hε1.le)
                (twoUseErasureProb_le_one ε) N|} := measureReal_mono hsub_mc
      _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (N : ℝ) * H ^ 2)) := hconc
      _ ≤ 2 * Real.exp (-(c * (n₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (by norm_num)

end ChoiceOfK

end Papers.arxiv_2401_15355

end
