module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "A probabilistic analysis on
   general probabilistic scheduling problems", arXiv:2401.15677 (v1),
   https://arxiv.org/abs/2401.15677, DOI: https://doi.org/10.1109/ISIT57864.2024.10619582.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Scheduling.UniformMachine
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# General Probabilistic Scheduling Problems: Core Definitions and Spectral Rates

This module defines the general $m$-machine probabilistic scheduling problem
$\mathcal{S}_m = (\mathcal{J}, T, \mathcal{V}, \mathcal{P})$, extremal job and speed parameters,
normalized total processing time, schedule makespan, optimal makespan, worst-case
discarded-set cost, the upper and lower spectral rates $\bar{E}(\mathcal{S}_m)$ and
$\underline{E}(\mathcal{S}_m)$, rate achievability, the optimal achievable rate $R(\mathcal{S}_m)$,
and a concrete heterogeneous i.i.d. benchmark instance.

## Main declarations

- **Problem model & i.i.d. constructor**: `Papers.«arxiv-2401.15677».ProbSchedulingProblem`,
  `Papers.«arxiv-2401.15677».instIsProbabilityMeasureDist`, and
  `Papers.«arxiv-2401.15677».ProbSchedulingProblem.ofIID`.
- **Speed and processing-time aggregates**: `ProbSchedulingProblem.vSum`,
  `ProbSchedulingProblem.vMin`, `ProbSchedulingProblem.vMax`, `ProbSchedulingProblem.tMin`,
  `ProbSchedulingProblem.tMax`, `ProbSchedulingProblem.totalProcTime`, and
  `ProbSchedulingProblem.normTotalProcTime`, together with `_def`/`_apply` equations and extremal
  bounds.
- **Makespan, optimal scheduler, and discarded-set cost**: `ProbSchedulingProblem.span`,
  `ProbSchedulingProblem.optSpan`, `ProbSchedulingProblem.optScheduler`, and
  `ProbSchedulingProblem.cost`, together with optimality, monotonicity, boundedness, and
  coboundedness lemmas.
- **Spectral rates and optimal achievable rate**: `ProbSchedulingProblem.upperSpecRate`,
  `ProbSchedulingProblem.lowerSpecRate`, `ProbSchedulingProblem.IsAchievableRate`, and
  `ProbSchedulingProblem.optRate`, together with tail-convergence characterizations,
  `ProbSchedulingProblem.lowerSpecRate_le_upperSpecRate`, and interval bounds.
- **Benchmark witness**: `Papers.«arxiv-2401.15677».exampleProbSchedulingProblem` on `Fin 3` jobs
  and `Fin 2` heterogeneous machines with positive optimal achievable rate.

## Source correspondence

Corresponds to `arXiv:2401.15677v1` Section 2 (`Preliminaries.tex`), Section 3 (`Lemmas.tex`),
Section 5 (`Characterization_E.tex`), and Appendix A (`Converse.tex`):
- Definition of $\mathcal{S}_m = (\mathcal{J}, T, \mathcal{V}, \mathcal{P})$, schedules
  $(\phi_n, S_n)$, $\mathrm{SPAN}(\phi_n, j^n)$, and $\mathrm{COST}(\phi_n, S_n)$
  (`Preliminaries.tex`, lines 2–19): `ProbSchedulingProblem`, `ProbSchedulingProblem.span`,
  `ProbSchedulingProblem.optSpan`, `ProbSchedulingProblem.optScheduler`, and
  `ProbSchedulingProblem.cost`.
- Extremal parameters $T_{\min}, T_{\max}, v_{\min}, v_{\max}, v_{\mathrm{sum}}$ and total work
  $T_n(j^n)$ (`Preliminaries.tex`, line 24; `Lemmas.tex`, lines 10–11):
  `ProbSchedulingProblem.vSum`, `ProbSchedulingProblem.vMin`, `ProbSchedulingProblem.vMax`,
  `ProbSchedulingProblem.tMin`, `ProbSchedulingProblem.tMax`,
  `ProbSchedulingProblem.totalProcTime`, and `ProbSchedulingProblem.normTotalProcTime`.
- Upper spectral rate $\bar{E}(\mathcal{S}_m)$, achievable rate $R$, and optimal rate
  $R(\mathcal{S}_m)$ (`Preliminaries.tex`, Definitions 3–5): `ProbSchedulingProblem.upperSpecRate`,
  `ProbSchedulingProblem.IsAchievableRate`, and `ProbSchedulingProblem.optRate`.
- Lower spectral rate $\underline{E}(\mathcal{S}_m)$ and $\underline{E}(\mathcal{S}_m) \le
  \bar{E}(\mathcal{S}_m)$ (`Converse.tex`, Theorem 3 and Remark 1):
  `ProbSchedulingProblem.lowerSpecRate` and `ProbSchedulingProblem.lowerSpecRate_le_upperSpecRate`.
-/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

namespace Papers.arxiv_2401_15677

/-! ### 1. Core Probabilistic Scheduling Problem Structure -/

/-- A general $m$-machine probabilistic scheduling problem $\mathcal{S}_m = (\mathcal{J}, T,
\mathcal{V}, \mathcal{P})$ consisting of a nonempty finite set of job types `J` with unit-speed
processing times `procTime : J → ℕ`, a nonempty finite set of parallel machines `M` with positive
speeds `speed : M → ℝ`, and a sequence `dist n` of probability measures on $n$-job lists
`Fin n → J`. -/
@[ext] structure ProbSchedulingProblem (J M : Type*) [Fintype J] [Nonempty J]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype M] [Nonempty M] where
  /-- Unit-speed processing time of each job type. -/
  procTime : J → ℕ
  /-- Processing speed of each parallel machine. -/
  speed : M → ℝ
  /-- Every parallel machine has strictly positive speed. -/
  speed_pos : ∀ i : M, 0 < speed i
  /-- Probability distribution on lists of `n` jobs. -/
  dist : (n : ℕ) → Measure (Fin n → J)
  /-- Each `n`-job distribution is a probability measure. -/
  isProbabilityMeasure_dist : ∀ n : ℕ, IsProbabilityMeasure (dist n)

section Core

variable {J M : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J]
  [MeasurableSingletonClass J] [Fintype M] [Nonempty M]

/-- Each `n`-job distribution `S.dist n` of a `ProbSchedulingProblem` is a probability measure. -/
instance instIsProbabilityMeasureDist (S : ProbSchedulingProblem J M) (n : ℕ) :
    IsProbabilityMeasure (S.dist n) :=
  S.isProbabilityMeasure_dist n

/-- Constructs an i.i.d. probabilistic scheduling problem with `n`-job law
`Measure.pi (fun _ : Fin n ↦ μ)` from a single-job marginal probability measure `μ`. -/
noncomputable def ProbSchedulingProblem.ofIID (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (μ : Measure J) [IsProbabilityMeasure μ] :
    ProbSchedulingProblem J M where
  procTime := procTime
  speed := speed
  speed_pos := speed_pos
  dist := fun n ↦ Measure.pi (fun _ : Fin n ↦ μ)
  isProbabilityMeasure_dist := fun _ ↦ inferInstance

@[simp] lemma ProbSchedulingProblem.ofIID_procTime (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (μ : Measure J) [IsProbabilityMeasure μ] :
    (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).procTime = procTime := rfl

@[simp] lemma ProbSchedulingProblem.ofIID_speed (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (μ : Measure J) [IsProbabilityMeasure μ] :
    (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).speed = speed := rfl

@[simp] lemma ProbSchedulingProblem.ofIID_dist (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (μ : Measure J) [IsProbabilityMeasure μ] (n : ℕ) :
    (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).dist n =
      Measure.pi (fun _ : Fin n ↦ μ) := rfl

namespace ProbSchedulingProblem

/-! ### 2. Aggregates and Normalized Total Processing Time -/

/-- Aggregate machine processing speed $v_{\mathrm{sum}} = \sum_{i \in M} v_i$. -/
def vSum (S : ProbSchedulingProblem J M) : ℝ :=
  ∑ i : M, S.speed i

lemma vSum_def (S : ProbSchedulingProblem J M) :
    S.vSum = ∑ i : M, S.speed i := rfl

@[simp, grind =] lemma vSum_apply (S : ProbSchedulingProblem J M) :
    S.vSum = ∑ i : M, S.speed i := rfl

/-- Aggregate machine speed `S.vSum` is strictly positive. -/
theorem vSum_pos (S : ProbSchedulingProblem J M) : 0 < S.vSum :=
  Finset.sum_pos (fun i _ ↦ S.speed_pos i) Finset.univ_nonempty

/-- Minimum machine speed $v_{\min} = \min_{i \in M} v_i$. -/
def vMin (S : ProbSchedulingProblem J M) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty S.speed

lemma vMin_def (S : ProbSchedulingProblem J M) :
    S.vMin = Finset.univ.inf' Finset.univ_nonempty S.speed := rfl

@[simp, grind =] lemma vMin_apply (S : ProbSchedulingProblem J M) :
    S.vMin = Finset.univ.inf' Finset.univ_nonempty S.speed := rfl

/-- Minimum speed `S.vMin` bounds every machine's speed from below. -/
theorem vMin_le (S : ProbSchedulingProblem J M) (i : M) : S.vMin ≤ S.speed i :=
  Finset.inf'_le S.speed (Finset.mem_univ i)

/-- Minimum machine speed `S.vMin` is strictly positive. -/
theorem vMin_pos (S : ProbSchedulingProblem J M) : 0 < S.vMin :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ S.speed_pos i

/-- Maximum machine speed $v_{\max} = \max_{i \in M} v_i$. -/
def vMax (S : ProbSchedulingProblem J M) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty S.speed

lemma vMax_def (S : ProbSchedulingProblem J M) :
    S.vMax = Finset.univ.sup' Finset.univ_nonempty S.speed := rfl

@[simp, grind =] lemma vMax_apply (S : ProbSchedulingProblem J M) :
    S.vMax = Finset.univ.sup' Finset.univ_nonempty S.speed := rfl

/-- Maximum speed `S.vMax` bounds every machine's speed from above. -/
theorem le_vMax (S : ProbSchedulingProblem J M) (i : M) : S.speed i ≤ S.vMax :=
  Finset.le_sup' S.speed (Finset.mem_univ i)

/-- Minimum machine speed does not exceed maximum machine speed. -/
theorem vMin_le_vMax (S : ProbSchedulingProblem J M) : S.vMin ≤ S.vMax :=
  (S.vMin_le (Classical.arbitrary M)).trans (S.le_vMax _)

/-- Maximum machine speed `S.vMax` is strictly positive. -/
theorem vMax_pos (S : ProbSchedulingProblem J M) : 0 < S.vMax :=
  S.vMin_pos.trans_le S.vMin_le_vMax

/-- Minimum unit-speed job processing time $T_{\min} = \min_{j \in \mathcal{J}} T(j)$. -/
def tMin (S : ProbSchedulingProblem J M) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty S.procTime

lemma tMin_def (S : ProbSchedulingProblem J M) :
    S.tMin = Finset.univ.inf' Finset.univ_nonempty S.procTime := rfl

@[simp, grind =] lemma tMin_apply (S : ProbSchedulingProblem J M) :
    S.tMin = Finset.univ.inf' Finset.univ_nonempty S.procTime := rfl

/-- Minimum processing time `S.tMin` bounds every job's processing time from below. -/
theorem tMin_le (S : ProbSchedulingProblem J M) (j : J) : S.tMin ≤ S.procTime j :=
  Finset.inf'_le S.procTime (Finset.mem_univ j)

/-- Some job type attains the minimum processing time `S.tMin`. -/
theorem exists_procTime_eq_tMin (S : ProbSchedulingProblem J M) :
    ∃ j : J, S.procTime j = S.tMin := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty S.procTime
  exact ⟨j, hj.symm⟩

/-- Maximum unit-speed job processing time $T_{\max} = \max_{j \in \mathcal{J}} T(j)$. -/
def tMax (S : ProbSchedulingProblem J M) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty S.procTime

lemma tMax_def (S : ProbSchedulingProblem J M) :
    S.tMax = Finset.univ.sup' Finset.univ_nonempty S.procTime := rfl

@[simp, grind =] lemma tMax_apply (S : ProbSchedulingProblem J M) :
    S.tMax = Finset.univ.sup' Finset.univ_nonempty S.procTime := rfl

/-- Maximum processing time `S.tMax` bounds every job's processing time from above. -/
theorem le_tMax (S : ProbSchedulingProblem J M) (j : J) : S.procTime j ≤ S.tMax :=
  Finset.le_sup' S.procTime (Finset.mem_univ j)

/-- Some job type attains the maximum processing time `S.tMax`. -/
theorem exists_procTime_eq_tMax (S : ProbSchedulingProblem J M) :
    ∃ j : J, S.procTime j = S.tMax := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty S.procTime
  exact ⟨j, hj.symm⟩

/-- Minimum job processing time does not exceed maximum job processing time. -/
theorem tMin_le_tMax (S : ProbSchedulingProblem J M) : S.tMin ≤ S.tMax :=
  (S.tMin_le (Classical.arbitrary J)).trans (S.le_tMax _)

/-- Total unit-speed processing time $T_n(j^n) = \sum_{k=1}^n T(j_k)$ of an $n$-job list `js`. -/
def totalProcTime (S : ProbSchedulingProblem J M) {n : ℕ} (js : Fin n → J) : ℕ :=
  ∑ k : Fin n, S.procTime (js k)

lemma totalProcTime_def (S : ProbSchedulingProblem J M) {n : ℕ} (js : Fin n → J) :
    S.totalProcTime js = ∑ k : Fin n, S.procTime (js k) := rfl

@[simp, grind =] lemma totalProcTime_apply (S : ProbSchedulingProblem J M) {n : ℕ}
    (js : Fin n → J) :
    S.totalProcTime js = ∑ k : Fin n, S.procTime (js k) := rfl

/-- Total processing time of `n` jobs is at least `n * S.tMin`. -/
theorem mul_tMin_le_totalProcTime (S : ProbSchedulingProblem J M) {n : ℕ} (js : Fin n → J) :
    n * S.tMin ≤ S.totalProcTime js := by
  calc
    n * S.tMin = ∑ _k : Fin n, S.tMin := by simp
    _ ≤ ∑ k : Fin n, S.procTime (js k) := Finset.sum_le_sum fun k _ ↦ S.tMin_le (js k)

/-- Total processing time of `n` jobs is at most `n * S.tMax`. -/
theorem totalProcTime_le_mul_tMax (S : ProbSchedulingProblem J M) {n : ℕ} (js : Fin n → J) :
    S.totalProcTime js ≤ n * S.tMax := by
  calc
    ∑ k : Fin n, S.procTime (js k) ≤ ∑ _k : Fin n, S.tMax :=
      Finset.sum_le_sum fun k _ ↦ S.le_tMax (js k)
    _ = n * S.tMax := by simp

/-- Total processing time of `n` identical jobs of type `j` equals `n * S.procTime j`. -/
theorem totalProcTime_const (S : ProbSchedulingProblem J M) (n : ℕ) (j : J) :
    S.totalProcTime (fun _ : Fin n ↦ j) = n * S.procTime j := by
  simp

/-- Normalized total processing time $T_n(j^n) / (n \cdot v_{\mathrm{sum}})$ of an $n$-job list
`js`. -/
noncomputable def normTotalProcTime (S : ProbSchedulingProblem J M) {n : ℕ} (js : Fin n → J) :
    ℝ :=
  (S.totalProcTime js : ℝ) / ((n : ℝ) * S.vSum)

lemma normTotalProcTime_def (S : ProbSchedulingProblem J M) {n : ℕ} (js : Fin n → J) :
    S.normTotalProcTime js = (S.totalProcTime js : ℝ) / ((n : ℝ) * S.vSum) := rfl

@[simp, grind =] lemma normTotalProcTime_apply (S : ProbSchedulingProblem J M) {n : ℕ}
    (js : Fin n → J) :
    S.normTotalProcTime js = (S.totalProcTime js : ℝ) / ((n : ℝ) * S.vSum) := rfl

/-- Normalized total processing time is always nonnegative. -/
theorem normTotalProcTime_nonneg (S : ProbSchedulingProblem J M) {n : ℕ} (js : Fin n → J) :
    0 ≤ S.normTotalProcTime js :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) S.vSum_pos.le)

/-- For `1 ≤ n`, normalized total processing time is bounded below by `S.tMin / S.vSum`. -/
theorem tMin_div_vSum_le_normTotalProcTime (S : ProbSchedulingProblem J M) {n : ℕ}
    (hn : 1 ≤ n) (js : Fin n → J) :
    (S.tMin : ℝ) / S.vSum ≤ S.normTotalProcTime js := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcast : (n : ℝ) * (S.tMin : ℝ) ≤ (S.totalProcTime js : ℝ) := by
    exact_mod_cast S.mul_tMin_le_totalProcTime js
  rw [normTotalProcTime_def, ← mul_div_mul_left (S.tMin : ℝ) S.vSum hn_pos.ne']
  exact div_le_div_of_nonneg_right hcast (mul_nonneg hn_pos.le S.vSum_pos.le)

/-- For `1 ≤ n`, normalized total processing time is bounded above by `S.tMax / S.vSum`. -/
theorem normTotalProcTime_le_tMax_div_vSum (S : ProbSchedulingProblem J M) {n : ℕ}
    (hn : 1 ≤ n) (js : Fin n → J) :
    S.normTotalProcTime js ≤ (S.tMax : ℝ) / S.vSum := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcast : (S.totalProcTime js : ℝ) ≤ (n : ℝ) * (S.tMax : ℝ) := by
    exact_mod_cast S.totalProcTime_le_mul_tMax js
  rw [normTotalProcTime_def, ← mul_div_mul_left (S.tMax : ℝ) S.vSum hn_pos.ne']
  exact div_le_div_of_nonneg_right hcast (mul_nonneg hn_pos.le S.vSum_pos.le)

/-! ### 3. Makespan, Optimal Scheduler, and Worst-Case Cost -/

/-- Makespan $\mathrm{SPAN}(\phi, j^n)$ of scheduler `φ : (Fin n → J) → (Fin n → M)` on job list
`js : Fin n → J`. -/
noncomputable def span (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) (js : Fin n → J) : ℝ :=
  Scheduling.uniformMakespan S.speed (fun k : Fin n ↦ (S.procTime (js k) : ℝ)) (φ js)

lemma span_def (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) (js : Fin n → J) :
    S.span φ js =
      Scheduling.uniformMakespan S.speed (fun k : Fin n ↦ (S.procTime (js k) : ℝ)) (φ js) :=
  rfl

@[simp, grind =] lemma span_apply (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) (js : Fin n → J) :
    S.span φ js =
      Scheduling.uniformMakespan S.speed (fun k : Fin n ↦ (S.procTime (js k) : ℝ)) (φ js) :=
  rfl

/-- Makespan `S.span φ js` is always nonnegative. -/
theorem span_nonneg (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) (js : Fin n → J) :
    0 ≤ S.span φ js :=
  Scheduling.uniformMakespan_nonneg (fun i ↦ (S.speed_pos i).le)
    (fun _ ↦ Nat.cast_nonneg _) (φ js)

/-- Every scheduler's makespan on `n` jobs is at most `n * (S.tMax / S.vMin)`. -/
theorem span_le_mul_tMax_div_vMin (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) (js : Fin n → J) :
    S.span φ js ≤ (n : ℝ) * ((S.tMax : ℝ) / S.vMin) := by
  classical
  rw [span_def, Scheduling.uniformMakespan_le_iff]
  intro i
  rw [Scheduling.uniformMachineLoad_eq_filter]
  have hsum_le :
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ φ js k = i), (S.procTime (js k) : ℝ) ≤
        ∑ k : Fin n, (S.procTime (js k) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      Nat.cast_nonneg _
  have htotal : ∑ k : Fin n, (S.procTime (js k) : ℝ) ≤ (n : ℝ) * (S.tMax : ℝ) := by
    have hnat : (S.totalProcTime js : ℝ) ≤ ((n * S.tMax : ℕ) : ℝ) :=
      Nat.cast_le.mpr (S.totalProcTime_le_mul_tMax js)
    simpa [totalProcTime_def, Nat.cast_mul] using hnat
  have hnn : 0 ≤ (n : ℝ) * (S.tMax : ℝ) := by positivity
  calc
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ φ js k = i), (S.procTime (js k) : ℝ)) / S.speed i
      ≤ ((n : ℝ) * (S.tMax : ℝ)) / S.speed i :=
        div_le_div_of_nonneg_right (hsum_le.trans htotal) (S.speed_pos i).le
    _ ≤ ((n : ℝ) * (S.tMax : ℝ)) / S.vMin :=
        div_le_div_of_nonneg_left hnn S.vMin_pos (S.vMin_le i)
    _ = (n : ℝ) * ((S.tMax : ℝ) / S.vMin) := mul_div_assoc _ _ _

/-- Minimum achievable makespan $\min_{\phi} \mathrm{SPAN}(\phi, j^n)$ on job list `js`. -/
noncomputable def optSpan (S : ProbSchedulingProblem J M) {n : ℕ} (js : Fin n → J) : ℝ :=
  Scheduling.optimalUniformMakespan S.speed (fun k : Fin n ↦ (S.procTime (js k) : ℝ))

lemma optSpan_def (S : ProbSchedulingProblem J M) {n : ℕ} (js : Fin n → J) :
    S.optSpan js =
      Scheduling.optimalUniformMakespan S.speed (fun k : Fin n ↦ (S.procTime (js k) : ℝ)) :=
  rfl

/-- Optimal makespan bounds every scheduler's makespan on `js` from below. -/
theorem optSpan_le_span (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) (js : Fin n → J) :
    S.optSpan js ≤ S.span φ js :=
  Scheduling.optimalUniformMakespan_le S.speed (fun k ↦ (S.procTime (js k) : ℝ)) (φ js)

/-- A threshold `B` bounds `S.optSpan js` from below if and only if every job-to-machine
assignment on `js` has makespan at least `B`. -/
theorem le_optSpan_iff (S : ProbSchedulingProblem J M) {n : ℕ} (js : Fin n → J) (B : ℝ) :
    B ≤ S.optSpan js ↔
      ∀ ψ : Fin n → M,
        B ≤ Scheduling.uniformMakespan S.speed (fun k : Fin n ↦ (S.procTime (js k) : ℝ)) ψ :=
  Scheduling.le_optimalUniformMakespan_iff S.speed (fun k ↦ (S.procTime (js k) : ℝ)) B

/-- Optimal makespan `S.optSpan js` is always nonnegative. -/
theorem optSpan_nonneg (S : ProbSchedulingProblem J M) {n : ℕ} (js : Fin n → J) :
    0 ≤ S.optSpan js :=
  Scheduling.optimalUniformMakespan_nonneg (fun i ↦ (S.speed_pos i).le)
    (fun _ ↦ Nat.cast_nonneg _)

/-- Optimal makespan on `n` jobs is at most `n * (S.tMax / S.vMin)`. -/
theorem optSpan_le_mul_tMax_div_vMin (S : ProbSchedulingProblem J M) {n : ℕ} (js : Fin n → J) :
    S.optSpan js ≤ (n : ℝ) * ((S.tMax : ℝ) / S.vMin) :=
  (S.optSpan_le_span (fun _ _ ↦ Classical.arbitrary M) js).trans
    (S.span_le_mul_tMax_div_vMin _ js)

/-- Pointwise optimal scheduler $\phi_n^{\mathrm{opt}}$ selecting a makespan-minimizing machine
allocation for each $n$-job list `js : Fin n → J`. -/
noncomputable def optScheduler (S : ProbSchedulingProblem J M) (n : ℕ) :
    (Fin n → J) → (Fin n → M) :=
  fun js ↦ Classical.choose
    (Scheduling.exists_isOptimalUniformAlloc S.speed (fun k : Fin n ↦ (S.procTime (js k) : ℝ)))

/-- For every job list `js`, `S.optScheduler n js` is an optimal uniform-machine allocation. -/
theorem isOptimalUniformAlloc_optScheduler (S : ProbSchedulingProblem J M) (n : ℕ)
    (js : Fin n → J) :
    Scheduling.IsOptimalUniformAlloc S.speed (fun k : Fin n ↦ (S.procTime (js k) : ℝ))
      (S.optScheduler n js) :=
  Classical.choose_spec
    (Scheduling.exists_isOptimalUniformAlloc S.speed (fun k : Fin n ↦ (S.procTime (js k) : ℝ)))

/-- The optimal scheduler `S.optScheduler n` attains `S.optSpan js` on every job list `js`. -/
theorem span_optScheduler (S : ProbSchedulingProblem J M) (n : ℕ) (js : Fin n → J) :
    S.span (S.optScheduler n) js = S.optSpan js :=
  (S.isOptimalUniformAlloc_optScheduler n js).uniformMakespan_eq

/-- There exists a scheduler attaining `S.optSpan js` on all `n`-job lists simultaneously. -/
theorem exists_span_eq_optSpan (S : ProbSchedulingProblem J M) (n : ℕ) :
    ∃ φ : (Fin n → J) → (Fin n → M), ∀ js : Fin n → J, S.span φ js = S.optSpan js :=
  ⟨S.optScheduler n, S.span_optScheduler n⟩

/-- Worst-case cost $\mathrm{COST}(\phi, S_n) = \sup_{j^n \in \mathcal{J}^n \setminus S_n}
\mathrm{SPAN}(\phi, j^n)$ of schedule `(φ, discard)`. -/
noncomputable def cost (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J)) : ℝ :=
  sSup (S.span φ '' discardᶜ)

lemma cost_def (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J)) :
    S.cost φ discard = sSup (S.span φ '' discardᶜ) := rfl

private lemma bddAbove_span_image (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J)) :
    BddAbove (S.span φ '' discardᶜ) := by
  refine ⟨(n : ℝ) * ((S.tMax : ℝ) / S.vMin), ?_⟩
  rintro _ ⟨js, _, rfl⟩
  exact S.span_le_mul_tMax_div_vMin φ js

/-- Any non-discarded job list `js ∉ discard` has makespan bounded above by `S.cost φ discard`. -/
theorem span_le_cost (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) {discard : Set (Fin n → J)} {js : Fin n → J}
    (hjs : js ∉ discard) :
    S.span φ js ≤ S.cost φ discard :=
  le_csSup (S.bddAbove_span_image φ discard) ⟨js, hjs, rfl⟩

/-- When `discardᶜ` is nonempty, `S.cost φ discard ≤ B` holds if and only if every non-discarded
job list has makespan at most `B`. -/
theorem cost_le_iff (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) {discard : Set (Fin n → J)}
    (hne : discardᶜ.Nonempty) (B : ℝ) :
    S.cost φ discard ≤ B ↔ ∀ js : Fin n → J, js ∉ discard → S.span φ js ≤ B := by
  rw [cost_def]
  refine ⟨fun hB js hjs ↦ (le_csSup (S.bddAbove_span_image φ discard) ⟨js, hjs, rfl⟩).trans hB,
    fun hB ↦ csSup_le (hne.image (S.span φ)) ?_⟩
  rintro _ ⟨js, hjs, rfl⟩
  exact hB js hjs

/-- When `discardᶜ` is nonempty, some non-discarded job list attains `S.cost φ discard`. -/
theorem exists_notMem_span_eq_cost (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) {discard : Set (Fin n → J)}
    (hne : discardᶜ.Nonempty) :
    ∃ js : Fin n → J, js ∉ discard ∧ S.span φ js = S.cost φ discard := by
  classical
  let s : Finset (Fin n → J) := Finset.univ.filter (fun js ↦ js ∉ discard)
  have hs_ne : s.Nonempty := by
    obtain ⟨js, hjs⟩ := hne
    exact ⟨js, Finset.mem_filter.mpr ⟨Finset.mem_univ js, hjs⟩⟩
  obtain ⟨js₀, hjs₀_mem, hmax⟩ := Finset.exists_max_image s (S.span φ) hs_ne
  have hjs₀ : js₀ ∉ discard := (Finset.mem_filter.mp hjs₀_mem).2
  refine ⟨js₀, hjs₀, le_antisymm (S.span_le_cost φ hjs₀) ?_⟩
  refine (S.cost_le_iff φ hne _).mpr fun js hjs ↦ ?_
  exact hmax js (Finset.mem_filter.mpr ⟨Finset.mem_univ js, hjs⟩)

/-- Worst-case cost `S.cost φ discard` is always nonnegative. -/
theorem cost_nonneg (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J)) :
    0 ≤ S.cost φ discard := by
  rcases Set.eq_empty_or_nonempty discardᶜ with hemp | hne
  · rw [cost_def, hemp, Set.image_empty, Real.sSup_empty]
  · obtain ⟨js, hjs⟩ := hne
    exact (S.span_nonneg φ js).trans (S.span_le_cost φ hjs)

/-- Replacing any scheduler `φ` by `S.optScheduler n` does not increase worst-case cost. -/
theorem cost_optScheduler_le (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J)) :
    S.cost (S.optScheduler n) discard ≤ S.cost φ discard := by
  rcases Set.eq_empty_or_nonempty discardᶜ with hemp | hne
  · rw [cost_def, hemp, Set.image_empty, Real.sSup_empty]
    exact S.cost_nonneg φ discard
  · refine (S.cost_le_iff (S.optScheduler n) hne _).mpr fun js hjs ↦ ?_
    rw [S.span_optScheduler n js]
    exact (S.optSpan_le_span φ js).trans (S.span_le_cost φ hjs)

/-- Enlarging the discarded set cannot increase worst-case cost. -/
theorem cost_mono_discard (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) {discard₁ discard₂ : Set (Fin n → J)}
    (h : discard₁ ⊆ discard₂) :
    S.cost φ discard₂ ≤ S.cost φ discard₁ := by
  rcases Set.eq_empty_or_nonempty discard₂ᶜ with hemp | hne₂
  · rw [cost_def, hemp, Set.image_empty, Real.sSup_empty]
    exact S.cost_nonneg φ discard₁
  · exact csSup_le_csSup (S.bddAbove_span_image φ discard₁) (hne₂.image (S.span φ))
      (Set.image_mono (Set.compl_subset_compl.mpr h))

/-- Worst-case cost on `n` jobs is at most `n * (S.tMax / S.vMin)`. -/
theorem cost_le_mul_tMax_div_vMin (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J)) :
    S.cost φ discard ≤ (n : ℝ) * ((S.tMax : ℝ) / S.vMin) := by
  rcases Set.eq_empty_or_nonempty discardᶜ with hemp | hne
  · rw [cost_def, hemp, Set.image_empty, Real.sSup_empty]
    exact mul_nonneg (Nat.cast_nonneg n) (div_nonneg (Nat.cast_nonneg _) S.vMin_pos.le)
  · exact (S.cost_le_iff φ hne _).mpr fun js _ ↦ S.span_le_mul_tMax_div_vMin φ js

/-- Normalized worst-case cost `(n : ℝ)⁻¹ * S.cost φ discard` is uniformly bounded above by
`S.tMax / S.vMin` for all `n : ℕ`. -/
theorem inv_mul_cost_le_tMax_div_vMin (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J)) :
    (n : ℝ)⁻¹ * S.cost φ discard ≤ (S.tMax : ℝ) / S.vMin := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, inv_zero, zero_mul]
    exact div_nonneg (Nat.cast_nonneg _) S.vMin_pos.le
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc
      (n : ℝ)⁻¹ * S.cost φ discard
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((S.tMax : ℝ) / S.vMin)) :=
          mul_le_mul_of_nonneg_left (S.cost_le_mul_tMax_div_vMin φ discard)
            (inv_nonneg.mpr hn_pos.le)
      _ = (S.tMax : ℝ) / S.vMin := inv_mul_cancel_left₀ hn_pos.ne' _

/-- Normalized worst-case cost is bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_inv_mul_cost (S : ProbSchedulingProblem J M)
    (φ : (n : ℕ) → (Fin n → J) → (Fin n → M)) (discard : (n : ℕ) → Set (Fin n → J)) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (n : ℝ)⁻¹ * S.cost (φ n) (discard n)) :=
  ⟨(S.tMax : ℝ) / S.vMin,
    Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ S.inv_mul_cost_le_tMax_div_vMin (φ n) (discard n)⟩⟩

/-- Normalized worst-case cost is cobounded above along `Filter.atTop` (being nonnegative). -/
theorem isCoboundedUnder_inv_mul_cost (S : ProbSchedulingProblem J M)
    (φ : (n : ℕ) → (Fin n → J) → (Fin n → M)) (discard : (n : ℕ) → Set (Fin n → J)) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * S.cost (φ n) (discard n)) :=
  Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0)
    (Eventually.of_forall fun n : ℕ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (S.cost_nonneg (φ n) (discard n)))

/-! ### 4. Spectral Rates, Rate Achievability, and Optimal Rate -/

/-- Upper spectral rate $\bar{E}(\mathcal{S}_m) = \inf \{ \alpha \ge 0 \mid
\lim_{n \to \infty} P_{\mathcal{J}^n}\{j^n \mid T_n(j^n)/(n v_{\mathrm{sum}}) > \alpha\} = 0 \}$. -/
noncomputable def upperSpecRate (S : ProbSchedulingProblem J M) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧
    Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | α < S.normTotalProcTime js})
      atTop (𝓝 0)}

lemma upperSpecRate_def (S : ProbSchedulingProblem J M) :
    S.upperSpecRate =
      sInf {α : ℝ | 0 ≤ α ∧
        Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | α < S.normTotalProcTime js})
          atTop (𝓝 0)} := rfl

/-- The defining set of `S.upperSpecRate` is bounded below by `0`. -/
theorem bddBelow_upperSpecRate_set (S : ProbSchedulingProblem J M) :
    BddBelow {α : ℝ | 0 ≤ α ∧
      Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | α < S.normTotalProcTime js})
        atTop (𝓝 0)} :=
  ⟨0, fun _ hα ↦ hα.1⟩

private lemma tMax_div_vSum_mem_upperSpecRate_set (S : ProbSchedulingProblem J M) :
    (S.tMax : ℝ) / S.vSum ∈ {α : ℝ | 0 ≤ α ∧
      Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | α < S.normTotalProcTime js})
        atTop (𝓝 0)} := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) S.vSum_pos.le, ?_⟩
  have hemp : ∀ n : ℕ,
      {js : Fin n → J | (S.tMax : ℝ) / S.vSum < S.normTotalProcTime js} = ∅ := by
    intro n
    ext js
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [normTotalProcTime_def, Nat.cast_zero, zero_mul, div_zero]
      exact div_nonneg (Nat.cast_nonneg _) S.vSum_pos.le
    · exact S.normTotalProcTime_le_tMax_div_vSum (Nat.pos_of_ne_zero hn) js
  simp_rw [hemp, measureReal_empty]
  exact tendsto_const_nhds

/-- The defining set of `S.upperSpecRate` is nonempty, witnessed by `(S.tMax : ℝ) / S.vSum + 1`. -/
theorem nonempty_upperSpecRate_set (S : ProbSchedulingProblem J M) :
    {α : ℝ | 0 ≤ α ∧
      Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | α < S.normTotalProcTime js})
        atTop (𝓝 0)}.Nonempty := by
  refine ⟨(S.tMax : ℝ) / S.vSum + 1, ?_, ?_⟩
  · exact add_nonneg (div_nonneg (Nat.cast_nonneg _) S.vSum_pos.le) zero_le_one
  · have hemp : ∀ n : ℕ,
        {js : Fin n → J | (S.tMax : ℝ) / S.vSum + 1 < S.normTotalProcTime js} = ∅ := by
      intro n
      ext js
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [normTotalProcTime_def, Nat.cast_zero, zero_mul, div_zero]
        exact add_nonneg (div_nonneg (Nat.cast_nonneg _) S.vSum_pos.le) zero_le_one
      · exact (S.normTotalProcTime_le_tMax_div_vSum (Nat.pos_of_ne_zero hn) js).trans
          (le_add_of_nonneg_right zero_le_one)
    simp_rw [hemp, measureReal_empty]
    exact tendsto_const_nhds

/-- Upper spectral rate `S.upperSpecRate` is nonnegative. -/
theorem upperSpecRate_nonneg (S : ProbSchedulingProblem J M) : 0 ≤ S.upperSpecRate :=
  Real.sInf_nonneg fun _ hα ↦ hα.1

/-- Upper spectral rate `S.upperSpecRate` is bounded above by `(S.tMax : ℝ) / S.vSum`. -/
theorem upperSpecRate_le_tMax_div_vSum (S : ProbSchedulingProblem J M) :
    S.upperSpecRate ≤ (S.tMax : ℝ) / S.vSum :=
  csInf_le S.bddBelow_upperSpecRate_set S.tMax_div_vSum_mem_upperSpecRate_set

/-- Any `α ≥ 0` with vanishing upper-tail probability bounds `S.upperSpecRate` from above. -/
theorem upperSpecRate_le_of_tendsto (S : ProbSchedulingProblem J M) {α : ℝ} (hα : 0 ≤ α)
    (htend : Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | α < S.normTotalProcTime js})
      atTop (𝓝 0)) :
    S.upperSpecRate ≤ α :=
  csInf_le S.bddBelow_upperSpecRate_set ⟨hα, htend⟩

/-- For every `α > S.upperSpecRate`, the upper-tail probability of `S.normTotalProcTime` above
`α` converges to `0`. -/
theorem tendsto_prob_normTotalProcTime_gt_of_gt_upperSpecRate (S : ProbSchedulingProblem J M)
    {α : ℝ} (hα : S.upperSpecRate < α) :
    Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | α < S.normTotalProcTime js})
      atTop (𝓝 0) := by
  obtain ⟨α₀, ⟨_, htend₀⟩, hα₀⟩ := exists_lt_of_csInf_lt S.nonempty_upperSpecRate_set hα
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend₀
    (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono ?_
  intro js hjs
  exact hα₀.trans hjs

/-- For `0 ≤ α < S.upperSpecRate`, the upper-tail probability of `S.normTotalProcTime` above `α`
does not converge to `0`. -/
theorem not_tendsto_prob_normTotalProcTime_gt_of_lt_upperSpecRate (S : ProbSchedulingProblem J M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < S.upperSpecRate) :
    ¬ Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | α < S.normTotalProcTime js})
      atTop (𝓝 0) :=
  fun htend ↦ hα.not_ge (S.upperSpecRate_le_of_tendsto hα0 htend)

/-- For `0 ≤ α < S.upperSpecRate`, there exists `ε₀ > 0` such that arbitrarily large `n` have
upper-tail probability at least `ε₀`. -/
theorem frequently_prob_normTotalProcTime_gt_of_lt_upperSpecRate (S : ProbSchedulingProblem J M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < S.upperSpecRate) :
    ∃ ε₀ > 0, ∀ N : ℕ, ∃ n ≥ N,
      ε₀ ≤ (S.dist n).real {js : Fin n → J | α < S.normTotalProcTime js} := by
  have hnot := S.not_tendsto_prob_normTotalProcTime_gt_of_lt_upperSpecRate hα0 hα
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  refine ⟨ε₀, hε₀, fun N ↦ ?_⟩
  obtain ⟨n, hn, hdist⟩ := hfreq N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
  exact ⟨n, hn, hdist⟩

/-- Lower spectral rate $\underline{E}(\mathcal{S}_m) = \sup \{ \beta \ge 0 \mid
\lim_{n \to \infty} P_{\mathcal{J}^n}\{j^n \mid T_n(j^n)/(n v_{\mathrm{sum}}) < \beta\} = 0 \}$. -/
noncomputable def lowerSpecRate (S : ProbSchedulingProblem J M) : ℝ :=
  sSup {β : ℝ | 0 ≤ β ∧
    Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β})
      atTop (𝓝 0)}

lemma lowerSpecRate_def (S : ProbSchedulingProblem J M) :
    S.lowerSpecRate =
      sSup {β : ℝ | 0 ≤ β ∧
        Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β})
          atTop (𝓝 0)} := rfl

private lemma zero_mem_lowerSpecRate_set (S : ProbSchedulingProblem J M) :
    (0 : ℝ) ∈ {β : ℝ | 0 ≤ β ∧
      Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β})
        atTop (𝓝 0)} := by
  refine ⟨le_rfl, ?_⟩
  have hemp : ∀ n : ℕ, {js : Fin n → J | S.normTotalProcTime js < 0} = ∅ := by
    intro n
    ext js
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact S.normTotalProcTime_nonneg js
  simp_rw [hemp, measureReal_empty]
  exact tendsto_const_nhds

/-- The defining set of `S.lowerSpecRate` is nonempty, containing `0`. -/
theorem nonempty_lowerSpecRate_set (S : ProbSchedulingProblem J M) :
    {β : ℝ | 0 ≤ β ∧
      Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β})
        atTop (𝓝 0)}.Nonempty :=
  ⟨0, S.zero_mem_lowerSpecRate_set⟩

/-- The defining set of `S.lowerSpecRate` is bounded above by `(S.tMax : ℝ) / S.vSum + 1`. -/
theorem bddAbove_lowerSpecRate_set (S : ProbSchedulingProblem J M) :
    BddAbove {β : ℝ | 0 ≤ β ∧
      Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β})
        atTop (𝓝 0)} := by
  refine ⟨(S.tMax : ℝ) / S.vSum + 1, ?_⟩
  rintro β ⟨_, htend⟩
  by_contra! hgt
  have huniv : ∀ n : ℕ, 1 ≤ n →
      (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β} = 1 := by
    intro n hn
    have hset : {js : Fin n → J | S.normTotalProcTime js < β} = univ := by
      ext js
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact (S.normTotalProcTime_le_tMax_div_vSum hn js).trans_lt
        ((lt_add_of_pos_right _ zero_lt_one).trans hgt)
    rw [hset, probReal_univ]
  have htend1 : Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β})
      atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (huniv n hn).symm⟩)
  exact one_ne_zero (tendsto_nhds_unique htend1 htend)

/-- Lower spectral rate `S.lowerSpecRate` is nonnegative. -/
theorem lowerSpecRate_nonneg (S : ProbSchedulingProblem J M) : 0 ≤ S.lowerSpecRate :=
  le_csSup S.bddAbove_lowerSpecRate_set S.zero_mem_lowerSpecRate_set

/-- Any `β ≥ 0` with vanishing lower-tail probability bounds `S.lowerSpecRate` from below. -/
theorem le_lowerSpecRate_of_tendsto (S : ProbSchedulingProblem J M) {β : ℝ} (hβ : 0 ≤ β)
    (htend : Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β})
      atTop (𝓝 0)) :
    β ≤ S.lowerSpecRate :=
  le_csSup S.bddAbove_lowerSpecRate_set ⟨hβ, htend⟩

/-- For `0 ≤ β < S.lowerSpecRate`, the lower-tail probability of `S.normTotalProcTime` below `β`
converges to `0`. -/
theorem tendsto_prob_normTotalProcTime_lt_of_lt_lowerSpecRate (S : ProbSchedulingProblem J M)
    {β : ℝ} (_hβ0 : 0 ≤ β) (hβ : β < S.lowerSpecRate) :
    Tendsto (fun n ↦ (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β})
      atTop (𝓝 0) := by
  obtain ⟨β₀, ⟨_, htend₀⟩, hβ₀⟩ := exists_lt_of_lt_csSup S.nonempty_lowerSpecRate_set hβ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend₀
    (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono ?_
  intro js hjs
  exact hjs.trans hβ₀

/-- Lower spectral rate never exceeds upper spectral rate: `S.lowerSpecRate ≤ S.upperSpecRate`. -/
theorem lowerSpecRate_le_upperSpecRate (S : ProbSchedulingProblem J M) :
    S.lowerSpecRate ≤ S.upperSpecRate := by
  refine csSup_le S.nonempty_lowerSpecRate_set fun β ⟨_, htend_β⟩ ↦ ?_
  refine le_csInf S.nonempty_upperSpecRate_set fun α ⟨_, htend_α⟩ ↦ ?_
  by_contra! hαβ
  have h1 : ∀ n : ℕ, (1 : ℝ) ≤
      (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β} +
        (S.dist n).real {js : Fin n → J | α < S.normTotalProcTime js} := by
    intro n
    have huniv : (univ : Set (Fin n → J)) ⊆
        {js : Fin n → J | S.normTotalProcTime js < β} ∪
          {js : Fin n → J | α < S.normTotalProcTime js} := by
      intro js _
      rcases lt_or_ge (S.normTotalProcTime js) β with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr (hαβ.trans_le hge)
    calc
      (1 : ℝ) = (S.dist n).real univ := probReal_univ.symm
      _ ≤ (S.dist n).real ({js | S.normTotalProcTime js < β} ∪
            {js | α < S.normTotalProcTime js}) := measureReal_mono huniv
      _ ≤ (S.dist n).real {js | S.normTotalProcTime js < β} +
            (S.dist n).real {js | α < S.normTotalProcTime js} := measureReal_union_le _ _
  have hsum_tend := htend_β.add htend_α
  rw [add_zero] at hsum_tend
  have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds hsum_tend (Eventually.of_forall h1)
  linarith

/-- A rate `R ≥ 0` is achievable if there exists a sequence of schedules `(φ n, discard n)` with
`discard n ≠ Set.univ`, vanishing discard probability `(S.dist n).real (discard n) → 0`, and
asymptotic normalized worst-case cost `limsup_{n → ∞} n⁻¹ * S.cost (φ n) (discard n) ≤ R`. -/
def IsAchievableRate (S : ProbSchedulingProblem J M) (R : ℝ) : Prop :=
  0 ≤ R ∧
    ∃ (φ : (n : ℕ) → (Fin n → J) → (Fin n → M)) (discard : (n : ℕ) → Set (Fin n → J)),
      (∀ n, discard n ≠ Set.univ) ∧
        Tendsto (fun n ↦ (S.dist n).real (discard n)) atTop (𝓝 0) ∧
        Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * S.cost (φ n) (discard n)) atTop ≤ R

lemma isAchievableRate_def (S : ProbSchedulingProblem J M) (R : ℝ) :
    S.IsAchievableRate R =
      (0 ≤ R ∧
        ∃ (φ : (n : ℕ) → (Fin n → J) → (Fin n → M)) (discard : (n : ℕ) → Set (Fin n → J)),
          (∀ n, discard n ≠ Set.univ) ∧
            Tendsto (fun n ↦ (S.dist n).real (discard n)) atTop (𝓝 0) ∧
            Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * S.cost (φ n) (discard n)) atTop ≤ R) :=
  rfl

/-- Characterization of `S.IsAchievableRate R` in terms of eventual upper bounds `R + ε` for every
`ε > 0`. -/
theorem isAchievableRate_iff_eventually (S : ProbSchedulingProblem J M) (R : ℝ) :
    S.IsAchievableRate R ↔
      0 ≤ R ∧
        ∃ (φ : (n : ℕ) → (Fin n → J) → (Fin n → M)) (discard : (n : ℕ) → Set (Fin n → J)),
          (∀ n, discard n ≠ Set.univ) ∧
            Tendsto (fun n ↦ (S.dist n).real (discard n)) atTop (𝓝 0) ∧
            ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
              (n : ℝ)⁻¹ * S.cost (φ n) (discard n) ≤ R + ε := by
  rw [isAchievableRate_def]
  refine and_congr_right fun _ ↦ exists_congr fun φ ↦ exists_congr fun discard ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Filter.limsup_le_iff' (S.isCoboundedUnder_inv_mul_cost φ discard)
    (S.isBoundedUnder_inv_mul_cost φ discard)]
  refine ⟨fun h ε hε ↦ h (R + ε) (lt_add_of_pos_right R hε), fun h y hy ↦ ?_⟩
  have hsub : y - R > 0 := sub_pos.mpr hy
  simpa only [add_sub_cancel] using h (y - R) hsub

/-- Rate achievability is upward-closed: if `R ≤ R'` and `R` is achievable, then `R'` is
achievable. -/
theorem IsAchievableRate.mono {S : ProbSchedulingProblem J M} {R R' : ℝ}
    (hRR' : R ≤ R') (hR : S.IsAchievableRate R) :
    S.IsAchievableRate R' := by
  rcases hR with ⟨hR0, φ, discard, hne, htend, hlimsup⟩
  exact ⟨hR0.trans hRR', φ, discard, hne, htend, hlimsup.trans hRR'⟩

/-- The trivial upper-bound rate `(S.tMax : ℝ) / S.vMin` is always achievable (with empty discard
sets). -/
theorem isAchievableRate_tMax_div_vMin (S : ProbSchedulingProblem J M) :
    S.IsAchievableRate ((S.tMax : ℝ) / S.vMin) := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) S.vMin_pos.le,
    fun n ↦ S.optScheduler n, fun _ ↦ ∅, ?_, ?_, ?_⟩
  · intro n hemp
    have hmem : (fun _ : Fin n ↦ Classical.arbitrary J) ∈ (univ : Set (Fin n → J)) := mem_univ _
    rw [← hemp] at hmem
    exact hmem
  · simp_rw [measureReal_empty]
    exact tendsto_const_nhds
  · exact limsup_le_of_le
      (S.isCoboundedUnder_inv_mul_cost (fun n ↦ S.optScheduler n) (fun _ ↦ ∅))
      (Eventually.of_forall fun n : ℕ ↦ S.inv_mul_cost_le_tMax_div_vMin (S.optScheduler n) ∅)

/-- Optimal achievable rate $R(\mathcal{S}_m) = \inf \{ R \mid R \text{ is achievable} \}$. -/
noncomputable def optRate (S : ProbSchedulingProblem J M) : ℝ :=
  sInf {R : ℝ | S.IsAchievableRate R}

lemma optRate_def (S : ProbSchedulingProblem J M) :
    S.optRate = sInf {R : ℝ | S.IsAchievableRate R} := rfl

/-- The set of achievable rates is bounded below by `0`. -/
theorem bddBelow_isAchievableRate (S : ProbSchedulingProblem J M) :
    BddBelow {R : ℝ | S.IsAchievableRate R} :=
  ⟨0, fun _ hR ↦ hR.1⟩

/-- The set of achievable rates is nonempty, containing `(S.tMax : ℝ) / S.vMin`. -/
theorem nonempty_isAchievableRate (S : ProbSchedulingProblem J M) :
    {R : ℝ | S.IsAchievableRate R}.Nonempty :=
  ⟨(S.tMax : ℝ) / S.vMin, S.isAchievableRate_tMax_div_vMin⟩

/-- Optimal achievable rate `S.optRate` is nonnegative. -/
theorem optRate_nonneg (S : ProbSchedulingProblem J M) : 0 ≤ S.optRate :=
  Real.sInf_nonneg fun _ hR ↦ hR.1

/-- Every achievable rate `R` bounds `S.optRate` from above. -/
theorem optRate_le_of_isAchievableRate (S : ProbSchedulingProblem J M) {R : ℝ}
    (hR : S.IsAchievableRate R) :
    S.optRate ≤ R :=
  csInf_le S.bddBelow_isAchievableRate hR

/-- Every rate `R` strictly larger than `S.optRate` is achievable. -/
theorem isAchievableRate_of_gt_optRate (S : ProbSchedulingProblem J M) {R : ℝ}
    (hR : S.optRate < R) :
    S.IsAchievableRate R := by
  obtain ⟨R₀, hR₀, hlt⟩ := exists_lt_of_csInf_lt S.nonempty_isAchievableRate hR
  exact hR₀.mono hlt.le

/-- Optimal achievable rate `S.optRate` is at most `(S.tMax : ℝ) / S.vMin`. -/
theorem optRate_le_tMax_div_vMin (S : ProbSchedulingProblem J M) :
    S.optRate ≤ (S.tMax : ℝ) / S.vMin :=
  S.optRate_le_of_isAchievableRate S.isAchievableRate_tMax_div_vMin

/-- Optimal achievable rate `S.optRate` is bounded below by `(S.tMin : ℝ) / S.vSum`. -/
theorem tMin_div_vSum_le_optRate (S : ProbSchedulingProblem J M) :
    (S.tMin : ℝ) / S.vSum ≤ S.optRate := by
  refine le_csInf S.nonempty_isAchievableRate ?_
  rintro R ⟨_, φ, discard, hne, _, hlimsup⟩
  have hev : ∀ᶠ n : ℕ in atTop,
      (S.tMin : ℝ) / S.vSum ≤ (n : ℝ)⁻¹ * S.cost (φ n) (discard n) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hex : ∃ js : Fin n → J, js ∉ discard n := by
      by_contra! hall
      apply hne n
      ext js
      simp [hall js]
    obtain ⟨js, hjs⟩ := hex
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hwork : ((S.totalProcTime js : ℝ) / S.vSum) ≤ S.span (φ n) js := by
      have h := Scheduling.sum_div_sum_le_uniformMakespan (fun i ↦ S.speed_pos i)
        (fun k : Fin n ↦ (S.procTime (js k) : ℝ)) (φ n js)
      have hcast : ∑ k : Fin n, (S.procTime (js k) : ℝ) = (S.totalProcTime js : ℝ) := by
        simp
      rwa [hcast, ← vSum_def] at h
    have hmin_le : (n : ℝ) * ((S.tMin : ℝ) / S.vSum) ≤ (S.totalProcTime js : ℝ) / S.vSum := by
      have hnat : (n : ℝ) * (S.tMin : ℝ) ≤ (S.totalProcTime js : ℝ) := by
        exact_mod_cast S.mul_tMin_le_totalProcTime js
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnat S.vSum_pos.le
    calc
      (S.tMin : ℝ) / S.vSum
        = (n : ℝ)⁻¹ * ((n : ℝ) * ((S.tMin : ℝ) / S.vSum)) :=
          (inv_mul_cancel_left₀ hn_pos.ne' _).symm
      _ ≤ (n : ℝ)⁻¹ * S.span (φ n) js :=
          mul_le_mul_of_nonneg_left (hmin_le.trans hwork) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * S.cost (φ n) (discard n) :=
          mul_le_mul_of_nonneg_left (S.span_le_cost (φ n) hjs) (inv_nonneg.mpr hn_pos.le)
  exact (le_limsup_of_frequently_le hev.frequently
    (S.isBoundedUnder_inv_mul_cost φ discard)).trans hlimsup

end ProbSchedulingProblem

export ProbSchedulingProblem (
  vSum vSum_def vSum_apply vSum_pos
  vMin vMin_def vMin_apply vMin_le vMin_pos
  vMax vMax_def vMax_apply le_vMax vMax_pos vMin_le_vMax
  tMin tMin_def tMin_apply tMin_le exists_procTime_eq_tMin
  tMax tMax_def tMax_apply le_tMax exists_procTime_eq_tMax tMin_le_tMax
  totalProcTime totalProcTime_def totalProcTime_apply
  mul_tMin_le_totalProcTime totalProcTime_le_mul_tMax totalProcTime_const
  normTotalProcTime normTotalProcTime_def normTotalProcTime_apply
  normTotalProcTime_nonneg tMin_div_vSum_le_normTotalProcTime
  normTotalProcTime_le_tMax_div_vSum
  span span_def span_apply span_nonneg span_le_mul_tMax_div_vMin
  optSpan optSpan_def optSpan_le_span le_optSpan_iff
  optSpan_nonneg optSpan_le_mul_tMax_div_vMin exists_span_eq_optSpan
  optScheduler span_optScheduler isOptimalUniformAlloc_optScheduler
  cost cost_def span_le_cost cost_le_iff exists_notMem_span_eq_cost
  cost_nonneg cost_optScheduler_le cost_mono_discard cost_le_mul_tMax_div_vMin
  inv_mul_cost_le_tMax_div_vMin isBoundedUnder_inv_mul_cost isCoboundedUnder_inv_mul_cost
  upperSpecRate upperSpecRate_def bddBelow_upperSpecRate_set nonempty_upperSpecRate_set
  upperSpecRate_nonneg upperSpecRate_le_tMax_div_vSum upperSpecRate_le_of_tendsto
  tendsto_prob_normTotalProcTime_gt_of_gt_upperSpecRate
  not_tendsto_prob_normTotalProcTime_gt_of_lt_upperSpecRate
  frequently_prob_normTotalProcTime_gt_of_lt_upperSpecRate
  lowerSpecRate lowerSpecRate_def nonempty_lowerSpecRate_set bddAbove_lowerSpecRate_set
  lowerSpecRate_nonneg le_lowerSpecRate_of_tendsto
  tendsto_prob_normTotalProcTime_lt_of_lt_lowerSpecRate lowerSpecRate_le_upperSpecRate
  IsAchievableRate isAchievableRate_def isAchievableRate_iff_eventually
  isAchievableRate_tMax_div_vMin
  optRate optRate_def bddBelow_isAchievableRate nonempty_isAchievableRate
  optRate_nonneg optRate_le_of_isAchievableRate isAchievableRate_of_gt_optRate
  optRate_le_tMax_div_vMin tMin_div_vSum_le_optRate
)

end Core

/-! ### 5. Active Non-Vacuity and Benchmark Witness -/

section BenchmarkWitness

private lemma isProbabilityMeasure_uniformFin3 :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 3))) where
  measure_univ := by
    rw [Measure.uniformOfFinset, Fin.sum_univ_three]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply, mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    rw [← two_mul, ← add_one_mul]
    norm_num
    exact ENNReal.mul_inv_cancel (a := 3) (by norm_num) (by norm_num)

/-- Concrete heterogeneous-machine, multi-job i.i.d. benchmark scheduling problem with three job
types of unit-speed processing times `![2, 3, 4]` drawn uniformly at random and two parallel
machines of speeds `![1, 2]`. -/
noncomputable def exampleProbSchedulingProblem : ProbSchedulingProblem (Fin 3) (Fin 2) :=
  @ProbSchedulingProblem.ofIID (Fin 3) (Fin 2) _ _ _ _ _ _ ![2, 3, 4] ![1, 2]
    (by intro i; fin_cases i <;> norm_num)
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin 3)))
    (by exact isProbabilityMeasure_uniformFin3)

/-- Processing times of the benchmark problem equal `![2, 3, 4]`. -/
theorem exampleProbSchedulingProblem_procTime :
    exampleProbSchedulingProblem.procTime = ![2, 3, 4] := rfl

/-- Machine speeds of the benchmark problem equal `![1, 2]`. -/
theorem exampleProbSchedulingProblem_speed :
    exampleProbSchedulingProblem.speed = ![1, 2] := rfl

/-- The `n`-job distribution of the benchmark problem is the `n`-fold i.i.d. product of the
uniform distribution on `Fin 3`. -/
theorem exampleProbSchedulingProblem_dist (n : ℕ) :
    exampleProbSchedulingProblem.dist n =
      Measure.pi (fun _ : Fin n ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 3))) := rfl

/-- The benchmark problem has aggregate machine speed `vSum = 3`. -/
theorem exampleProbSchedulingProblem_vSum : exampleProbSchedulingProblem.vSum = 3 := by
  rw [ProbSchedulingProblem.vSum_def, exampleProbSchedulingProblem_speed, Fin.sum_univ_two]
  norm_num

/-- The benchmark problem has minimum machine speed `vMin = 1`. -/
theorem exampleProbSchedulingProblem_vMin : exampleProbSchedulingProblem.vMin = 1 := by
  rw [ProbSchedulingProblem.vMin_def, exampleProbSchedulingProblem,
    ProbSchedulingProblem.ofIID_speed]
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le (![1, 2] : Fin 2 → ℝ) (Finset.mem_univ (0 : Fin 2))).trans (by norm_num)
  · refine Finset.le_inf' Finset.univ_nonempty (![1, 2] : Fin 2 → ℝ) fun i _ ↦ ?_
    fin_cases i <;> norm_num

/-- The benchmark problem has maximum machine speed `vMax = 2`. -/
theorem exampleProbSchedulingProblem_vMax : exampleProbSchedulingProblem.vMax = 2 := by
  rw [ProbSchedulingProblem.vMax_def, exampleProbSchedulingProblem,
    ProbSchedulingProblem.ofIID_speed]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty (![1, 2] : Fin 2 → ℝ) fun i _ ↦ ?_
    fin_cases i <;> norm_num
  · exact (le_refl (2 : ℝ)).trans
      (Finset.le_sup' (![1, 2] : Fin 2 → ℝ) (Finset.mem_univ (1 : Fin 2)))

/-- The benchmark problem has minimum unit-speed job processing time `tMin = 2`. -/
theorem exampleProbSchedulingProblem_tMin : exampleProbSchedulingProblem.tMin = 2 := by
  rw [ProbSchedulingProblem.tMin_def, exampleProbSchedulingProblem,
    ProbSchedulingProblem.ofIID_procTime]
  refine le_antisymm ?_ ?_
  · exact Finset.inf'_le (![2, 3, 4] : Fin 3 → ℕ) (Finset.mem_univ (0 : Fin 3))
  · refine Finset.le_inf' Finset.univ_nonempty (![2, 3, 4] : Fin 3 → ℕ) fun j _ ↦ ?_
    fin_cases j <;> decide

/-- The benchmark problem has maximum unit-speed job processing time `tMax = 4`. -/
theorem exampleProbSchedulingProblem_tMax : exampleProbSchedulingProblem.tMax = 4 := by
  rw [ProbSchedulingProblem.tMax_def, exampleProbSchedulingProblem,
    ProbSchedulingProblem.ofIID_procTime]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty (![2, 3, 4] : Fin 3 → ℕ) fun j _ ↦ ?_
    fin_cases j <;> decide
  · exact Finset.le_sup' (![2, 3, 4] : Fin 3 → ℕ) (Finset.mem_univ (2 : Fin 3))

/-- The benchmark problem has strictly positive optimal achievable rate `optRate > 0`. -/
theorem exampleProbSchedulingProblem_optRate_pos : 0 < exampleProbSchedulingProblem.optRate := by
  have hlb := exampleProbSchedulingProblem.tMin_div_vSum_le_optRate
  rw [exampleProbSchedulingProblem_tMin, exampleProbSchedulingProblem_vSum] at hlb
  linarith

end BenchmarkWitness

end Papers.arxiv_2401_15677

end
