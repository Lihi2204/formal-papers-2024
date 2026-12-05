module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Online busy time scheduling with flexible jobs", arXiv:2405.08595,
   https://arxiv.org/abs/2405.08595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Busy Time Scheduling with Flexible Jobs — Core Definitions

Core definitions and interval-measure infrastructure for
"Online Busy Time Scheduling with Flexible Jobs" by Susanne Albers and
G. Wessel van der Heijden (`arXiv:2405.08595`, Section 1).

## Main definitions

- `Job`, `JobInstance`, `Job.IsRigid`, `IsRigidInstance`, `IsUniform`, `IsAgreeable`,
  `IsStrictlyAgreeable`, `MaxProcLe`, `totalLoad`.
- `Schedule`, `jobInterval`, `runningOn`, `IsFeasible`, `IsTrack`.
- `span`, `machineBusySet`, `machineSpan`, `usedMachines`, `busyTime`, `optBusyTime`.
- `OnlineAlgorithm`, `OnlineAlgorithm.IsCompetitive`.
- `scaleJob`, `scaleInstance`, `scaleSchedule` (uniform processing time rescaling).

## Main results

- Elementary cell decomposition of finite unions of half-open real intervals `Set.Ico`
  (`span_biUnion_Ico_eq_sum_cells`) and connected-component decomposition
  (`exists_interval_components`).
- Pointwise-to-integral charging lemma (`sum_span_le_of_pointwise_cells`) and the
  load lower bound `totalLoad_le_mul_busyTime`.
- Equivalence between `OnlineAlgorithm.IsCompetitive` and `optBusyTime`
  (`isCompetitive_iff_optBusyTime`), plus single-machine reduction for unbounded parallelism
  (`optBusyTime_unbounded_le_single`, `busyTime_collapseToSingle_le`).
- Uniform scaling invariance (`busyTime_scale`, `isFeasible_scale_iff`).
-/

public section

namespace Papers.arxiv_2405_08595

open MeasureTheory Set

/-! ### Jobs and Instances -/

/-- A flexible job `j` with release time `release`, deadline `deadline`, and strictly
positive processing time `proc` satisfying `release + proc ≤ deadline`. -/
@[ext]
public structure Job where
  /-- Release time `r_j`. -/
  release : ℝ
  /-- Deadline `d_j`. -/
  deadline : ℝ
  /-- Processing time `p_j`. -/
  proc : ℝ
  /-- Processing time is strictly positive. -/
  proc_pos : 0 < proc
  /-- Flexibility: the job can complete within `[r_j, d_j)`. -/
  flexible : release + proc ≤ deadline

/-- The latest feasible start time `d_j - p_j` of a job. -/
public def Job.startDeadline (j : Job) : ℝ := j.deadline - j.proc

public lemma Job.startDeadline_eq (j : Job) : j.startDeadline = j.deadline - j.proc := by rfl

/-- A job is rigid iff `p_j = d_j - r_j`. -/
public def Job.IsRigid (j : Job) : Prop := j.proc = j.deadline - j.release

public lemma Job.release_le_startDeadline (j : Job) : j.release ≤ j.startDeadline := by
  have := j.flexible
  unfold Job.startDeadline
  linarith

public lemma Job.release_lt_deadline (j : Job) : j.release < j.deadline := by
  have h1 := j.proc_pos
  have h2 := j.flexible
  linarith

public lemma Job.isRigid_iff (j : Job) : j.IsRigid ↔ j.release + j.proc = j.deadline := by
  unfold Job.IsRigid
  constructor <;> intro h <;> linarith

public lemma Job.startDeadline_eq_release_of_isRigid {j : Job} (h : j.IsRigid) :
    j.startDeadline = j.release := by
  unfold Job.startDeadline
  rw [Job.isRigid_iff] at h
  linarith

/-- A finite instance of `n` jobs indexed by `Fin n`. -/
public abbrev JobInstance (n : ℕ) : Type := Fin n → Job

/-- Every job in the instance is rigid. -/
public def IsRigidInstance {n : ℕ} (J : JobInstance n) : Prop :=
  ∀ j : Fin n, (J j).IsRigid

public lemma isRigidInstance_iff {n : ℕ} {J : JobInstance n} :
    IsRigidInstance J ↔ ∀ j : Fin n, (J j).IsRigid := by rfl

public lemma IsRigidInstance.isRigid {n : ℕ} {J : JobInstance n}
    (h : IsRigidInstance J) (j : Fin n) : (J j).IsRigid := by exact h j

/-- All jobs have uniform processing time `p`. -/
public def IsUniform (p : ℝ) {n : ℕ} (J : JobInstance n) : Prop :=
  ∀ j : Fin n, (J j).proc = p

public lemma isUniform_iff {p : ℝ} {n : ℕ} {J : JobInstance n} :
    IsUniform p J ↔ ∀ j : Fin n, (J j).proc = p := by rfl

public lemma IsUniform.proc_eq {p : ℝ} {n : ℕ} {J : JobInstance n}
    (h : IsUniform p J) (j : Fin n) : (J j).proc = p := by exact h j

/-- Agreeable deadlines: earlier release times have no later deadlines. -/
public def IsAgreeable {n : ℕ} (J : JobInstance n) : Prop :=
  ∀ i j : Fin n, (J i).release < (J j).release → (J i).deadline ≤ (J j).deadline

public lemma isAgreeable_iff {n : ℕ} {J : JobInstance n} :
    IsAgreeable J ↔
      ∀ i j : Fin n, (J i).release < (J j).release → (J i).deadline ≤ (J j).deadline := by
  rfl

public lemma IsAgreeable.deadline_le {n : ℕ} {J : JobInstance n}
    (h : IsAgreeable J) {i j : Fin n} (hij : (J i).release < (J j).release) :
    (J i).deadline ≤ (J j).deadline := by exact h i j hij

/-- Strict (`↔`) agreeable deadlines as written in Section 2.2 of the paper:
`r_i ≤ r_j ↔ d_i ≤ d_j`. -/
public def IsStrictlyAgreeable {n : ℕ} (J : JobInstance n) : Prop :=
  ∀ i j : Fin n, (J i).release ≤ (J j).release ↔ (J i).deadline ≤ (J j).deadline

public lemma isStrictlyAgreeable_iff {n : ℕ} {J : JobInstance n} :
    IsStrictlyAgreeable J ↔
      ∀ i j : Fin n, (J i).release ≤ (J j).release ↔ (J i).deadline ≤ (J j).deadline := by rfl

public lemma IsStrictlyAgreeable.le_iff {n : ℕ} {J : JobInstance n}
    (h : IsStrictlyAgreeable J) (i j : Fin n) :
    (J i).release ≤ (J j).release ↔ (J i).deadline ≤ (J j).deadline := by exact h i j

public lemma IsStrictlyAgreeable.isAgreeable {n : ℕ} {J : JobInstance n}
    (h : IsStrictlyAgreeable J) : IsAgreeable J := by
  intro i j hij
  exact (h i j).mp (le_of_lt hij)

/-- Every job has processing time at most `P`. -/
public def MaxProcLe (P : ℝ) {n : ℕ} (J : JobInstance n) : Prop :=
  ∀ j : Fin n, (J j).proc ≤ P

public lemma maxProcLe_iff {P : ℝ} {n : ℕ} {J : JobInstance n} :
    MaxProcLe P J ↔ ∀ j : Fin n, (J j).proc ≤ P := by rfl

public lemma MaxProcLe.proc_le {P : ℝ} {n : ℕ} {J : JobInstance n}
    (h : MaxProcLe P J) (j : Fin n) : (J j).proc ≤ P := by exact h j

/-- Total load `ℓ(J) = ∑_{j ∈ J} p_j`. -/
public def totalLoad {n : ℕ} (J : JobInstance n) : ℝ :=
  ∑ j : Fin n, (J j).proc

public lemma totalLoad_eq_sum {n : ℕ} (J : JobInstance n) :
    totalLoad J = ∑ j : Fin n, (J j).proc := by rfl

public lemma totalLoad_nonneg {n : ℕ} (J : JobInstance n) : 0 ≤ totalLoad J := by
  unfold totalLoad
  exact Finset.sum_nonneg fun j _ ↦ le_of_lt (J j).proc_pos

/-! ### Schedules, Feasibility, Span, and Busy Time -/

/-- A non-preemptive schedule assigning each job `j : Fin n` a start time and a machine index. -/
@[ext]
public structure Schedule (n : ℕ) where
  /-- Start time `s_j`. -/
  start : Fin n → ℝ
  /-- Machine assignment `m_j`. -/
  machine : Fin n → ℕ

/-- The half-open execution interval `[s_j, s_j + p_j)` of job `j`. -/
public def jobInterval {n : ℕ} (J : JobInstance n) (S : Schedule n) (j : Fin n) : Set ℝ :=
  Ico (S.start j) (S.start j + (J j).proc)

public lemma jobInterval_eq_Ico {n : ℕ} (J : JobInstance n) (S : Schedule n) (j : Fin n) :
    jobInterval J S j = Ico (S.start j) (S.start j + (J j).proc) := by rfl

public lemma mem_jobInterval {n : ℕ} {J : JobInstance n} {S : Schedule n} {j : Fin n} {x : ℝ} :
    x ∈ jobInterval J S j ↔ S.start j ≤ x ∧ x < S.start j + (J j).proc := by rfl

/-- The finite set of jobs running on machine `m` at time `t`. -/
public noncomputable def runningOn {n : ℕ} (J : JobInstance n) (S : Schedule n)
    (m : ℕ) (t : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦
    S.machine j = m ∧ S.start j ≤ t ∧ t < S.start j + (J j).proc

public lemma mem_runningOn {n : ℕ} {J : JobInstance n} {S : Schedule n} {m : ℕ} {t : ℝ}
    {j : Fin n} :
    j ∈ runningOn J S m t ↔ S.machine j = m ∧ t ∈ jobInterval J S j := by
  classical
  simp [runningOn, jobInterval, Set.mem_Ico]

/-- A schedule is feasible for parallelism bound `g : ℕ∞` (`⊤` for unbounded parallelism)
when every job runs within its window `[r_j, d_j)` and at most `g` jobs run simultaneously
on any machine. -/
public structure IsFeasible (g : ℕ∞) {n : ℕ} (J : JobInstance n) (S : Schedule n) : Prop where
  /-- Every job starts no earlier than its release time. -/
  release_le : ∀ j : Fin n, (J j).release ≤ S.start j
  /-- Every job completes no later than its deadline. -/
  end_le_deadline : ∀ j : Fin n, S.start j + (J j).proc ≤ (J j).deadline
  /-- Parallelism bound on every machine at every time instant. -/
  parallelism_le : ∀ (m : ℕ) (t : ℝ), ((runningOn J S m t).card : ℕ∞) ≤ g

public lemma IsFeasible.start_le_startDeadline {g : ℕ∞} {n : ℕ} {J : JobInstance n}
    {S : Schedule n} (hS : IsFeasible g J S) (j : Fin n) :
    S.start j ≤ (J j).startDeadline := by
  have := hS.end_le_deadline j
  unfold Job.startDeadline
  linarith

public lemma IsFeasible.start_eq_release_of_isRigid {g : ℕ∞} {n : ℕ} {J : JobInstance n}
    {S : Schedule n} (hS : IsFeasible g J S) {j : Fin n} (hrig : (J j).IsRigid) :
    S.start j = (J j).release := by
  have h1 := hS.release_le j
  have h2 := hS.start_le_startDeadline j
  rw [Job.startDeadline_eq_release_of_isRigid hrig] at h2
  linarith

public lemma isFeasible_top_iff {n : ℕ} {J : JobInstance n} {S : Schedule n} :
    IsFeasible ⊤ J S ↔
      (∀ j, (J j).release ≤ S.start j) ∧ (∀ j, S.start j + (J j).proc ≤ (J j).deadline) := by
  constructor
  · intro h
    exact ⟨h.release_le, h.end_le_deadline⟩
  · intro ⟨h1, h2⟩
    exact ⟨h1, h2, fun _ _ ↦ le_top⟩

public lemma IsFeasible.mono_parallelism {g₁ g₂ : ℕ∞} {n : ℕ} {J : JobInstance n}
    {S : Schedule n} (h : g₁ ≤ g₂) (hS : IsFeasible g₁ J S) : IsFeasible g₂ J S :=
  ⟨hS.release_le, hS.end_le_deadline, fun m t ↦ (hS.parallelism_le m t).trans h⟩

/-- A track (Chang et al., 2017; `main.tex:482-484`) is a set of pairwise disjoint rigid jobs. -/
public def IsTrack {n : ℕ} (J : JobInstance n) (T : Finset (Fin n)) : Prop :=
  (∀ j ∈ T, (J j).IsRigid) ∧
    (T : Set (Fin n)).PairwiseDisjoint fun j ↦ Ico (J j).release (J j).deadline

public lemma isTrack_iff {n : ℕ} {J : JobInstance n} {T : Finset (Fin n)} :
    IsTrack J T ↔ (∀ j ∈ T, (J j).IsRigid) ∧
      (T : Set (Fin n)).PairwiseDisjoint fun j ↦ Ico (J j).release (J j).deadline := by rfl

/-- The span `Sp(A)` of a set of reals is its Lebesgue measure (in `ℝ`). -/
public noncomputable def span (A : Set ℝ) : ℝ :=
  (volume A).toReal

/-- The busy set of machine `m` under schedule `S`: the union of execution intervals of all
jobs assigned to machine `m`. -/
public def machineBusySet {n : ℕ} (J : JobInstance n) (S : Schedule n) (m : ℕ) : Set ℝ :=
  ⋃ j ∈ Finset.univ.filter (fun j ↦ S.machine j = m), jobInterval J S j

/-- The span of machine `m` under schedule `S`. -/
public noncomputable def machineSpan {n : ℕ} (J : JobInstance n) (S : Schedule n) (m : ℕ) : ℝ :=
  span (machineBusySet J S m)

/-- The finite set of machines that receive at least one job under `S`. -/
public def usedMachines {n : ℕ} (S : Schedule n) : Finset ℕ :=
  Finset.univ.image S.machine

/-- The total busy time of schedule `S`: sum of machine spans over all used machines. -/
public noncomputable def busyTime {n : ℕ} (J : JobInstance n) (S : Schedule n) : ℝ :=
  ∑ m ∈ usedMachines S, machineSpan J S m

/-- The optimal busy time `OPT_g(J)` over all feasible schedules with parallelism bound `g`. -/
public noncomputable def optBusyTime (g : ℕ∞) {n : ℕ} (J : JobInstance n) : ℝ :=
  sInf { c : ℝ | ∃ S : Schedule n, IsFeasible g J S ∧ busyTime J S = c }

/-! ### Basic Measure & Span Lemmas -/

public lemma span_nonneg (A : Set ℝ) : 0 ≤ span A :=
  ENNReal.toReal_nonneg

@[simp]
public lemma span_empty : span ∅ = 0 := by
  simp [span]

public lemma span_Ico (a b : ℝ) : span (Ico a b) = max (b - a) 0 := by
  simp [span, Real.volume_Ico, ENNReal.toReal_ofReal']

public lemma span_Ico_of_le {a b : ℝ} (h : a ≤ b) : span (Ico a b) = b - a := by
  rw [span_Ico, max_eq_left (sub_nonneg.mpr h)]

public lemma volume_biUnion_Ico_ne_top {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    volume (⋃ i ∈ s, Ico (a i) (b i)) ≠ ⊤ := by
  refine ne_of_lt (measure_biUnion_lt_top s.finite_toSet fun i _ ↦ ?_)
  rw [Real.volume_Ico]
  exact ENNReal.ofReal_lt_top

public lemma volume_jobInterval_ne_top {n : ℕ} (J : JobInstance n) (S : Schedule n) (j : Fin n) :
    volume (jobInterval J S j) ≠ ⊤ := by
  rw [jobInterval_eq_Ico, Real.volume_Ico]; exact ENNReal.ofReal_ne_top

public lemma volume_iUnion_jobInterval_ne_top {n : ℕ} (J : JobInstance n) (S : Schedule n) :
    volume (⋃ j : Fin n, jobInterval J S j) ≠ ⊤ := by
  have h : (⋃ j : Fin n, jobInterval J S j) =
      ⋃ j ∈ (Finset.univ : Finset (Fin n)), jobInterval J S j := by simp
  rw [h]
  exact volume_biUnion_Ico_ne_top Finset.univ S.start (fun j ↦ S.start j + (J j).proc)

public lemma span_mono_of_ne_top {A B : Set ℝ} (hAB : A ⊆ B) (hB : volume B ≠ ⊤) :
    span A ≤ span B :=
  ENNReal.toReal_mono hB (measure_mono hAB)

public lemma span_union_le {A B : Set ℝ} (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤) :
    span (A ∪ B) ≤ span A + span B := by
  unfold span
  calc (volume (A ∪ B)).toReal
      ≤ (volume A + volume B).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA, hB⟩) (measure_union_le A B)
    _ = (volume A).toReal + (volume B).toReal := ENNReal.toReal_add hA hB

public lemma span_biUnion_finset_le {ι : Type*} (s : Finset ι) (f : ι → Set ℝ)
    (hf : ∀ i ∈ s, volume (f i) ≠ ⊤) :
    span (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, span (f i) := by
  unfold span
  have hsum : (∑ i ∈ s, volume (f i)) ≠ ⊤ := ENNReal.sum_ne_top.mpr hf
  calc (volume (⋃ i ∈ s, f i)).toReal
      ≤ (∑ i ∈ s, volume (f i)).toReal :=
        ENNReal.toReal_mono hsum (measure_biUnion_finset_le s f)
    _ = ∑ i ∈ s, (volume (f i)).toReal := ENNReal.toReal_sum hf

public lemma span_biUnion_finset_eq {ι : Type*} (s : Finset ι) (f : ι → Set ℝ)
    (hd : (s : Set ι).PairwiseDisjoint f)
    (hm : ∀ i ∈ s, MeasurableSet (f i))
    (hf : ∀ i ∈ s, volume (f i) ≠ ⊤) :
    span (⋃ i ∈ s, f i) = ∑ i ∈ s, span (f i) := by
  unfold span
  rw [measure_biUnion_finset hd hm, ENNReal.toReal_sum hf]

public lemma volume_machineBusySet_ne_top {n : ℕ} (J : JobInstance n) (S : Schedule n) (m : ℕ) :
    volume (machineBusySet J S m) ≠ ⊤ :=
  volume_biUnion_Ico_ne_top _ _ _

public lemma mem_machineBusySet {n : ℕ} {J : JobInstance n} {S : Schedule n} {m : ℕ} {x : ℝ} :
    x ∈ machineBusySet J S m ↔ ∃ j : Fin n, S.machine j = m ∧ x ∈ jobInterval J S j := by
  simp [machineBusySet]

public lemma machineSpan_eq {n : ℕ} (J : JobInstance n) (S : Schedule n) (m : ℕ) :
    machineSpan J S m = span (machineBusySet J S m) := by rfl

public lemma mem_usedMachines {n : ℕ} {S : Schedule n} {m : ℕ} :
    m ∈ usedMachines S ↔ ∃ j : Fin n, S.machine j = m := by
  simp [usedMachines]

public lemma busyTime_eq_sum {n : ℕ} (J : JobInstance n) (S : Schedule n) :
    busyTime J S = ∑ m ∈ usedMachines S, machineSpan J S m := by rfl

public lemma machineSpan_nonneg {n : ℕ} (J : JobInstance n) (S : Schedule n) (m : ℕ) :
    0 ≤ machineSpan J S m :=
  span_nonneg _

public lemma machineSpan_eq_zero_of_not_mem {n : ℕ} (J : JobInstance n) (S : Schedule n)
    {m : ℕ} (hm : m ∉ usedMachines S) : machineSpan J S m = 0 := by
  have hemp : Finset.univ.filter (fun j : Fin n ↦ S.machine j = m) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _ hjm
    exact hm (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hjm⟩)
  simp [machineSpan, machineBusySet, hemp]

public lemma busyTime_eq_sum_of_subset {n : ℕ} (J : JobInstance n) (S : Schedule n)
    {M : Finset ℕ} (hM : usedMachines S ⊆ M) :
    busyTime J S = ∑ m ∈ M, machineSpan J S m := by
  unfold busyTime
  exact Finset.sum_subset hM fun m _ hm ↦ machineSpan_eq_zero_of_not_mem J S hm

public lemma busyTime_nonneg {n : ℕ} (J : JobInstance n) (S : Schedule n) :
    0 ≤ busyTime J S :=
  Finset.sum_nonneg fun m _ ↦ machineSpan_nonneg J S m

public lemma busyTime_single_machine {n : ℕ} (J : JobInstance n) (S : Schedule n)
    (m₀ : ℕ) (hm : ∀ j, S.machine j = m₀) :
    busyTime J S = span (⋃ j : Fin n, jobInterval J S j) := by
  have hsub : usedMachines S ⊆ {m₀} := by
    intro m hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, rfl⟩
    simp [hm j]
  rw [busyTime_eq_sum_of_subset J S hsub, Finset.sum_singleton]
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ S.machine j = m₀) = Finset.univ := by
    ext j
    simp [hm j]
  simp [machineSpan, machineBusySet, hfilt]

/-- Collapsing all jobs onto machine `0` preserves start times. -/
public def Schedule.collapseToSingle {n : ℕ} (S : Schedule n) : Schedule n where
  start := S.start
  machine := fun _ ↦ 0

public lemma Schedule.collapseToSingle_start {n : ℕ} (S : Schedule n) (j : Fin n) :
    S.collapseToSingle.start j = S.start j := by rfl

public lemma Schedule.collapseToSingle_machine {n : ℕ} (S : Schedule n) (j : Fin n) :
    S.collapseToSingle.machine j = 0 := by rfl

public lemma IsFeasible.collapseToSingle {g : ℕ∞} {n : ℕ} {J : JobInstance n}
    {S : Schedule n} (hS : IsFeasible g J S) :
    IsFeasible ⊤ J S.collapseToSingle :=
  isFeasible_top_iff.mpr ⟨hS.release_le, hS.end_le_deadline⟩

public lemma busyTime_collapseToSingle_le {n : ℕ} (J : JobInstance n) (S : Schedule n) :
    busyTime J S.collapseToSingle ≤ busyTime J S := by
  rw [busyTime_single_machine J S.collapseToSingle 0 (fun _ ↦ rfl)]
  have hunion :
      (⋃ j : Fin n, jobInterval J S.collapseToSingle j) ⊆
      ⋃ m ∈ usedMachines S, machineBusySet J S m := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
    refine Set.mem_iUnion₂.mpr ⟨S.machine j, Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨j, ?_, hj⟩
    simp
  have hne : volume (⋃ m ∈ usedMachines S, machineBusySet J S m) ≠ ⊤ := by
    refine ne_of_lt (measure_biUnion_lt_top (usedMachines S).finite_toSet fun m _ ↦ ?_)
    exact lt_top_iff_ne_top.mpr (volume_machineBusySet_ne_top J S m)
  calc span (⋃ j : Fin n, jobInterval J S.collapseToSingle j)
      ≤ span (⋃ m ∈ usedMachines S, machineBusySet J S m) := span_mono_of_ne_top hunion hne
    _ ≤ ∑ m ∈ usedMachines S, span (machineBusySet J S m) :=
        span_biUnion_finset_le _ _ fun m _ ↦ volume_machineBusySet_ne_top J S m
    _ = busyTime J S := rfl

/-- The trivial feasible schedule placing every job `j` on its own machine `j.val` at its
release time `r_j`. Feasible for any parallelism bound `g ≥ 1`. -/
public def trivialSchedule {n : ℕ} (J : JobInstance n) : Schedule n where
  start := fun j ↦ (J j).release
  machine := fun j ↦ j.val

public lemma isFeasible_trivialSchedule {g : ℕ∞} (hg : 1 ≤ g) {n : ℕ} (J : JobInstance n) :
    IsFeasible g J (trivialSchedule J) where
  release_le j := le_rfl
  end_le_deadline j := (J j).flexible
  parallelism_le m t := by
    have hcard : (runningOn J (trivialSchedule J) m t).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [mem_runningOn] at ha hb
      have hval : a.val = b.val := ha.1.trans hb.1.symm
      exact Fin.ext hval
    exact (Nat.cast_le.mpr hcard).trans (by simpa using hg)

public lemma optBusyTime_le {g : ℕ∞} {n : ℕ} {J : JobInstance n} {S : Schedule n}
    (hS : IsFeasible g J S) : optBusyTime g J ≤ busyTime J S := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨S', _, rfl⟩
    exact busyTime_nonneg J S'
  · exact ⟨S, hS, rfl⟩

public lemma le_optBusyTime {g : ℕ∞} (hg : 1 ≤ g) {n : ℕ} {J : JobInstance n} {c : ℝ}
    (h : ∀ S : Schedule n, IsFeasible g J S → c ≤ busyTime J S) :
    c ≤ optBusyTime g J := by
  apply le_csInf
  · exact ⟨busyTime J (trivialSchedule J), trivialSchedule J, isFeasible_trivialSchedule hg J, rfl⟩
  · rintro x ⟨S, hS, rfl⟩
    exact h S hS

public lemma optBusyTime_nonneg {g : ℕ∞} (hg : 1 ≤ g) {n : ℕ} (J : JobInstance n) :
    0 ≤ optBusyTime g J :=
  le_optBusyTime hg fun S _ ↦ busyTime_nonneg J S

public lemma optBusyTime_top_le {g : ℕ∞} (hg : 1 ≤ g) {n : ℕ} (J : JobInstance n) :
    optBusyTime ⊤ J ≤ optBusyTime g J := by
  apply le_csInf
  · exact ⟨busyTime J (trivialSchedule J), trivialSchedule J, isFeasible_trivialSchedule hg J, rfl⟩
  · rintro c ⟨S, hS, rfl⟩
    exact optBusyTime_le (hS.mono_parallelism le_top)

/-! ### Online Algorithms and Competitive Ratio -/

/-- A deterministic online algorithm with parallelism bound `g`, lookahead `ℓ`, and input
domain `Dom`. Extending a prefix instance `J₁` to `J₂` solely with jobs whose release times
exceed `t + ℓ` preserves both whether any prefix job starts at or before `t` and, when it
does, its exact start time and machine assignment. -/
public structure OnlineAlgorithm (g : ℕ∞) (ℓ : ℝ)
    (Dom : ∀ {n : ℕ}, JobInstance n → Prop) where
  /-- Schedule produced on a valid instance. -/
  run : ∀ {n : ℕ} (J : JobInstance n), Dom J → Schedule n
  /-- Output schedule is feasible. -/
  feasible : ∀ {n : ℕ} (J : JobInstance n) (hJ : Dom J), IsFeasible g J (run J hJ)
  /-- Causal prefix-consistency with lookahead `ℓ`. -/
  causal : ∀ {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (J₁ : JobInstance n₁) (J₂ : JobInstance n₂)
    (hJ₁ : Dom J₁) (hJ₂ : Dom J₂) (t : ℝ),
    (∀ i : Fin n₁, J₂ (Fin.castLE h i) = J₁ i) →
    (∀ j : Fin n₂, n₁ ≤ j.val → t + ℓ < (J₂ j).release) →
    ∀ i : Fin n₁,
      ((run J₁ hJ₁).start i ≤ t ↔ (run J₂ hJ₂).start (Fin.castLE h i) ≤ t) ∧
      ((run J₁ hJ₁).start i ≤ t →
        (run J₂ hJ₂).start (Fin.castLE h i) = (run J₁ hJ₁).start i ∧
        (run J₂ hJ₂).machine (Fin.castLE h i) = (run J₁ hJ₁).machine i)

/-- An online algorithm `A` is `c`-competitive if on every valid instance `J` and every
feasible schedule `S`, `busyTime J (A.run J hJ) ≤ c * busyTime J S`. -/
public def OnlineAlgorithm.IsCompetitive {g : ℕ∞} {ℓ : ℝ}
    {Dom : ∀ {n : ℕ}, JobInstance n → Prop}
    (A : OnlineAlgorithm g ℓ Dom) (c : ℝ) : Prop :=
  ∀ {n : ℕ} (J : JobInstance n) (hJ : Dom J) (S : Schedule n),
    IsFeasible g J S → busyTime J (A.run J hJ) ≤ c * busyTime J S

public lemma OnlineAlgorithm.isCompetitive_iff {g : ℕ∞} {ℓ : ℝ}
    {Dom : ∀ {n : ℕ}, JobInstance n → Prop}
    (A : OnlineAlgorithm g ℓ Dom) (c : ℝ) :
    A.IsCompetitive c ↔
      ∀ {n : ℕ} (J : JobInstance n) (hJ : Dom J) (S : Schedule n),
        IsFeasible g J S → busyTime J (A.run J hJ) ≤ c * busyTime J S := by rfl

public lemma OnlineAlgorithm.IsCompetitive.bound {g : ℕ∞} {ℓ : ℝ}
    {Dom : ∀ {n : ℕ}, JobInstance n → Prop}
    {A : OnlineAlgorithm g ℓ Dom} {c : ℝ} (hA : A.IsCompetitive c)
    {n : ℕ} (J : JobInstance n) (hJ : Dom J) (S : Schedule n) (hS : IsFeasible g J S) :
    busyTime J (A.run J hJ) ≤ c * busyTime J S := by exact hA J hJ S hS

public lemma OnlineAlgorithm.isCompetitive_iff_optBusyTime {g : ℕ∞} (hg : 1 ≤ g) {ℓ : ℝ}
    {Dom : ∀ {n : ℕ}, JobInstance n → Prop} (A : OnlineAlgorithm g ℓ Dom) {c : ℝ}
    (hc : 0 ≤ c) :
    A.IsCompetitive c ↔
      ∀ {n : ℕ} (J : JobInstance n) (hJ : Dom J),
        busyTime J (A.run J hJ) ≤ c * optBusyTime g J := by
  constructor
  · intro hcomp n J hJ
    by_cases hc0 : c = 0
    · subst hc0
      have h0 := hcomp J hJ (trivialSchedule J) (isFeasible_trivialSchedule hg J)
      simpa using h0
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [← div_le_iff₀' hcpos]
      exact le_optBusyTime hg fun S hS ↦ (div_le_iff₀' hcpos).mpr (hcomp J hJ S hS)
  · intro hopt n J hJ S hS
    exact (hopt J hJ).trans (mul_le_mul_of_nonneg_left (optBusyTime_le hS) hc)

/-! ### Elementary Cell Decomposition for Finite Unions of Intervals -/

/-- The list of adjacent pairs `(e_k, e_{k+1})` from a list of reals. -/
public def adjPairs : List ℝ → List (ℝ × ℝ)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: adjPairs (b :: rest)

private lemma adjPairs_subset_sorted {L : List ℝ} (hL : L.Pairwise (· < ·)) :
    ∀ p ∈ adjPairs L, p.1 < p.2 := by
  induction L with
  | nil => simp [adjPairs]
  | cons a t ih =>
    cases t with
    | nil => simp [adjPairs]
    | cons b rest =>
      simp only [adjPairs, List.mem_cons]
      rintro p (rfl | hp)
      · exact (List.pairwise_cons.mp hL).1 b (List.mem_cons_self ..)
      · exact ih (List.pairwise_cons.mp hL).2 p hp

private lemma adjPairs_head_le_fst {b : ℝ} {rest : List ℝ}
    (hL : (b :: rest).Pairwise (· < ·)) :
    ∀ p ∈ adjPairs (b :: rest), b ≤ p.1 := by
  induction rest generalizing b with
  | nil => simp [adjPairs]
  | cons c rs ih =>
    intro p hp
    simp only [adjPairs, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact le_rfl
    · have hbc : b < c := (List.pairwise_cons.mp hL).1 c (List.mem_cons_self ..)
      exact le_trans (le_of_lt hbc) (ih (List.pairwise_cons.mp hL).2 p hp')

private lemma mem_Ico_iff_exists_cell {L : List ℝ} (hL : L.Pairwise (· < ·))
    {u v : ℝ} (hu : u ∈ L) (hv : v ∈ L) (x : ℝ) :
    x ∈ Ico u v ↔ ∃ p ∈ adjPairs L, u ≤ p.1 ∧ p.2 ≤ v ∧ x ∈ Ico p.1 p.2 := by
  induction L generalizing u v with
  | nil => simp at hu
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hu hv
      subst hu; subst hv
      simp [adjPairs]
    | cons b rest =>
      have hab : a < b := (List.pairwise_cons.mp hL).1 b (List.mem_cons_self ..)
      have hrest : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hL).2
      have hmem_gt : ∀ z ∈ b :: rest, a < z := (List.pairwise_cons.mp hL).1
      have hmem_ge : ∀ z ∈ b :: rest, b ≤ z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hrest).1 z hz')
      simp only [adjPairs, List.mem_cons, exists_eq_or_imp]
      rcases List.mem_cons.mp hu with hua | hu'
      · subst hua
        rcases List.mem_cons.mp hv with hva | hv'
        · subst hva
          simp only [Ico_self, mem_empty_iff_false, false_iff, not_or, not_and]
          refine ⟨fun _ hba _ ↦ not_lt_of_ge hba hab, ?_⟩
          rintro ⟨p, hp, hap, hpa, _⟩
          have hp_lt := adjPairs_subset_sorted hrest p hp
          linarith
        · have hbv : b ≤ v := hmem_ge v hv'
          constructor
          · intro hx
            by_cases hxb : x < b
            · left
              exact ⟨le_rfl, hbv, hx.1, hxb⟩
            · right
              have hbx : b ≤ x := le_of_not_gt hxb
              have hxbv : x ∈ Ico b v := ⟨hbx, hx.2⟩
              rcases (ih hrest (List.mem_cons_self ..) hv').mp hxbv with ⟨p, hp, hbp, hpv, hxp⟩
              exact ⟨p, hp, le_trans (le_of_lt hab) hbp, hpv, hxp⟩
          · rintro (⟨_, _, hx1, hx2⟩ | ⟨p, hp, hap, hpv, hx1, hx2⟩)
            · exact ⟨hx1, lt_of_lt_of_le hx2 hbv⟩
            · exact ⟨le_trans hap hx1, lt_of_lt_of_le hx2 hpv⟩
      · rcases List.mem_cons.mp hv with hva | hv'
        · subst hva
          have hau : v < u := hmem_gt u hu'
          simp only [mem_Ico]
          constructor
          · intro ⟨hux, hxv⟩; linarith
          · rintro (⟨huv, _, _, _⟩ | ⟨p, hp, hup, hpv, _⟩)
            · linarith
            · have hp_lt := adjPairs_subset_sorted hrest p hp
              have hbp : b ≤ p.1 := adjPairs_head_le_fst hrest p hp
              linarith
        · have hbu : b ≤ u := hmem_ge u hu'
          constructor
          · intro hx
            right
            exact (ih hrest hu' hv').mp hx
          · rintro (⟨hua, _, _, _⟩ | ⟨p, hp, hup, hpv, hx1, hx2⟩)
            · linarith
            · exact ⟨le_trans hup hx1, lt_of_lt_of_le hx2 hpv⟩

private lemma adjPairs_pairwise_disjoint {L : List ℝ} (hL : L.Pairwise (· < ·)) :
    (adjPairs L).Pairwise fun p q ↦ Disjoint (Ico p.1 p.2) (Ico q.1 q.2) := by
  induction L with
  | nil => simp [adjPairs]
  | cons a t ih =>
    cases t with
    | nil => simp [adjPairs]
    | cons b rest =>
      simp only [adjPairs, List.pairwise_cons]
      have hrest : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hL).2
      refine ⟨fun q hq ↦ ?_, ih hrest⟩
      have hbq : b ≤ q.1 := adjPairs_head_le_fst hrest q hq
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact not_lt_of_ge (le_trans hbq hx2.1) hx1.2

private lemma pairwise_symm_of_pairwise {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {x y}, R x y → R y x) {xs : List α} (hxs : xs.Pairwise R) :
    ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → R u v := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    intro u hu v hv huv
    simp only [List.mem_cons] at hu hv
    rcases List.pairwise_cons.mp hxs with ⟨hx, htl⟩
    rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
    · exact absurd rfl huv
    · exact hx v hv'
    · exact hsym (hx u hu')
    · exact ih htl u hu' v hv' huv

private lemma adjPairs_nodup {L : List ℝ} (hL : L.Pairwise (· < ·)) : (adjPairs L).Nodup := by
  have hdisj := adjPairs_pairwise_disjoint hL
  have hlt := adjPairs_subset_sorted hL
  rw [List.nodup_iff_pairwise_ne]
  refine List.Pairwise.imp_of_mem ?_ hdisj
  intro p q hp _ hdj hEq
  subst hEq
  have hne : (Ico p.1 p.2).Nonempty := ⟨p.1, left_mem_Ico.mpr (hlt p hp)⟩
  exact Set.not_disjoint_iff_nonempty_inter.mpr (by simpa using hne) hdj

/-- Every finite union of half-open intervals `Ico (a i) (b i)` whose endpoints lie in `E`
has span equal to the sum of cell lengths over all elementary cells `(p.1, p.2)` in
`E.sort` whose midpoint lies in the union. -/
public theorem span_biUnion_Ico_eq_sum_cells {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (E : Finset ℝ) (hE : ∀ i ∈ s, a i ∈ E ∧ b i ∈ E) :
    span (⋃ i ∈ s, Ico (a i) (b i)) =
      ((adjPairs (E.sort (· ≤ ·))).map fun p ↦
        (⋃ i ∈ s, Ico (a i) (b i)).indicator (fun _ ↦ p.2 - p.1) ((p.1 + p.2) / 2)).sum := by
  set L := E.sort (· ≤ ·)
  have hL : L.Pairwise (· < ·) := (Finset.sortedLT_sort E).pairwise
  have hmemL : ∀ x, x ∈ L ↔ x ∈ E := fun x ↦ Finset.mem_sort (s := E) (r := (· ≤ ·)) (a := x)
  have hcell_equiv : ∀ p ∈ adjPairs L,
      ((p.1 + p.2) / 2 ∈ (⋃ i ∈ s, Ico (a i) (b i))) ↔
      (∃ i ∈ s, a i ≤ p.1 ∧ p.2 ≤ b i) := by
    intro p hp
    have hlt : p.1 < p.2 := adjPairs_subset_sorted hL p hp
    have hmid : (p.1 + p.2) / 2 ∈ Ico p.1 p.2 := ⟨by linarith, by linarith⟩
    constructor
    · intro h
      rcases Set.mem_iUnion₂.mp h with ⟨i, hi, him⟩
      have haL : a i ∈ L := (hmemL _).mpr (hE i hi).1
      have hbL : b i ∈ L := (hmemL _).mpr (hE i hi).2
      rcases (mem_Ico_iff_exists_cell hL haL hbL _).mp him with ⟨q, hq, haq, hqb, hmq⟩
      have hpq : p = q := by
        by_contra hne
        have hdisj : Disjoint (Ico p.1 p.2) (Ico q.1 q.2) :=
          pairwise_symm_of_pairwise (fun h ↦ h.symm) (adjPairs_pairwise_disjoint hL) p hp q hq hne
        exact Set.disjoint_left.mp hdisj hmid hmq
      subst hpq
      exact ⟨i, hi, haq, hqb⟩
    · rintro ⟨i, hi, hai, hbi⟩
      exact Set.mem_iUnion₂.mpr ⟨i, hi, le_trans hai hmid.1, lt_of_lt_of_le hmid.2 hbi⟩
  classical
  let active : Finset (ℝ × ℝ) :=
    (adjPairs L).toFinset.filter fun p ↦ (p.1 + p.2) / 2 ∈ (⋃ i ∈ s, Ico (a i) (b i))
  have hunion : (⋃ i ∈ s, Ico (a i) (b i)) = ⋃ p ∈ active, Ico p.1 p.2 := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
      have haL : a i ∈ L := (hmemL _).mpr (hE i hi).1
      have hbL : b i ∈ L := (hmemL _).mpr (hE i hi).2
      rcases (mem_Ico_iff_exists_cell hL haL hbL x).mp hxi with ⟨p, hp, hap, hpb, hxp⟩
      refine Set.mem_iUnion₂.mpr ⟨p, ?_, hxp⟩
      simp only [active, Finset.mem_filter, List.mem_toFinset]
      exact ⟨hp, (hcell_equiv p hp).mpr ⟨i, hi, hap, hpb⟩⟩
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
      simp only [active, Finset.mem_filter, List.mem_toFinset] at hp
      rcases (hcell_equiv p hp.1).mp hp.2 with ⟨i, hi, hap, hpb⟩
      exact Set.mem_iUnion₂.mpr ⟨i, hi, le_trans hap hxp.1, lt_of_lt_of_le hxp.2 hpb⟩
  have hdisj_active : (active : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Ico p.1 p.2 := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, active, Finset.mem_filter, List.mem_toFinset] at hp hq
    exact pairwise_symm_of_pairwise (fun h ↦ h.symm)
      (adjPairs_pairwise_disjoint hL) p hp.1 q hq.1 hpq
  have hspan_active :
      span (⋃ i ∈ s, Ico (a i) (b i)) = ∑ p ∈ active, span (Ico p.1 p.2) := by
    rw [hunion]
    exact span_biUnion_finset_eq active (fun p ↦ Ico p.1 p.2) hdisj_active
      (fun _ _ ↦ measurableSet_Ico) (fun p _ ↦ by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  rw [hspan_active]
  have hsum_eq :
      ∑ p ∈ active, span (Ico p.1 p.2) =
      ∑ p ∈ (adjPairs L).toFinset,
        (⋃ i ∈ s, Ico (a i) (b i)).indicator (fun _ ↦ p.2 - p.1) ((p.1 + p.2) / 2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    by_cases h : (p.1 + p.2) / 2 ∈ (⋃ i ∈ s, Ico (a i) (b i))
    · simp only [h, ↓reduceIte, Set.indicator_of_mem]
      exact span_Ico_of_le (le_of_lt (adjPairs_subset_sorted hL p (List.mem_toFinset.mp hp)))
    · simp only [h, ↓reduceIte, Set.indicator_of_notMem, not_false_eq_true]
  rw [hsum_eq, ← List.sum_toFinset _ (adjPairs_nodup hL)]

/-- Pointwise-to-integral charging across a finite family of interval unions: if a linear
combination of membership indicators is bounded pointwise at every real `x` by `c` times
the job coverage count, then the same bound holds for the weighted sum of spans against `c` times
the sum of interval lengths. -/
public theorem sum_span_le_of_pointwise {ι κ : Type*}
    (s : Finset ι) (a b : ι → ℝ) (hab : ∀ i ∈ s, a i ≤ b i)
    (B : Finset κ) (sub : κ → Finset ι) (hsub : ∀ k ∈ B, sub k ⊆ s)
    (w : κ → ℝ) (c : ℝ)
    (hpt : ∀ x : ℝ,
      (∑ k ∈ B, (⋃ i ∈ sub k, Ico (a i) (b i)).indicator (fun _ ↦ w k) x) ≤
        c * ∑ i ∈ s, (Ico (a i) (b i)).indicator (fun _ ↦ (1 : ℝ)) x) :
    (∑ k ∈ B, w k * span (⋃ i ∈ sub k, Ico (a i) (b i))) ≤
      c * ∑ i ∈ s, (b i - a i) := by
  classical
  let E : Finset ℝ := s.image a ∪ s.image b
  have hE : ∀ i ∈ s, a i ∈ E ∧ b i ∈ E := fun i hi ↦
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem a hi),
     Finset.mem_union_right _ (Finset.mem_image_of_mem b hi)⟩
  let L := E.sort (· ≤ ·)
  have hL : L.Pairwise (· < ·) := (Finset.sortedLT_sort E).pairwise
  have hnd : (adjPairs L).Nodup := adjPairs_nodup hL
  have hBk : ∀ k ∈ B,
      span (⋃ i ∈ sub k, Ico (a i) (b i)) =
        ∑ p ∈ (adjPairs L).toFinset,
          (⋃ i ∈ sub k, Ico (a i) (b i)).indicator (fun _ ↦ p.2 - p.1) ((p.1 + p.2) / 2) := by
    intro k hk
    have hEk : ∀ i ∈ sub k, a i ∈ E ∧ b i ∈ E := fun i hi ↦ hE i (hsub k hk hi)
    rw [span_biUnion_Ico_eq_sum_cells (sub k) a b E hEk, ← List.sum_toFinset _ hnd]
  have hJi : ∀ i ∈ s,
      b i - a i =
        ∑ p ∈ (adjPairs L).toFinset,
          (Ico (a i) (b i)).indicator (fun _ ↦ p.2 - p.1) ((p.1 + p.2) / 2) := by
    intro i hi
    have h1 := span_biUnion_Ico_eq_sum_cells ({i} : Finset ι) a b E
      (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact hE i hi)
    rw [Finset.set_biUnion_singleton, span_Ico_of_le (hab i hi), ← List.sum_toFinset _ hnd] at h1
    exact h1
  calc ∑ k ∈ B, w k * span (⋃ i ∈ sub k, Ico (a i) (b i))
      = ∑ k ∈ B, w k * ∑ p ∈ (adjPairs L).toFinset,
          (⋃ i ∈ sub k, Ico (a i) (b i)).indicator (fun _ ↦ p.2 - p.1) ((p.1 + p.2) / 2) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hBk k hk]
    _ = ∑ p ∈ (adjPairs L).toFinset,
          (∑ k ∈ B, (⋃ i ∈ sub k, Ico (a i) (b i)).indicator (fun _ ↦ w k) ((p.1 + p.2) / 2)) *
            (p.2 - p.1) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h : (p.1 + p.2) / 2 ∈ (⋃ i ∈ sub k, Ico (a i) (b i))
        · simp [h]
        · simp [h]
    _ ≤ ∑ p ∈ (adjPairs L).toFinset,
          (c * ∑ i ∈ s, (Ico (a i) (b i)).indicator (fun _ ↦ (1 : ℝ)) ((p.1 + p.2) / 2)) *
            (p.2 - p.1) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hlen : 0 ≤ p.2 - p.1 :=
          sub_nonneg.mpr (le_of_lt (adjPairs_subset_sorted hL p (List.mem_toFinset.mp hp)))
        exact mul_le_mul_of_nonneg_right (hpt ((p.1 + p.2) / 2)) hlen
    _ = c * ∑ i ∈ s, ∑ p ∈ (adjPairs L).toFinset,
          (Ico (a i) (b i)).indicator (fun _ ↦ p.2 - p.1) ((p.1 + p.2) / 2) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : (p.1 + p.2) / 2 ∈ Ico (a i) (b i)
        · simp [h]
        · simp [h]
    _ = c * ∑ i ∈ s, (b i - a i) := by
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ (hJi i hi).symm

/-- Load lower bound: for any feasible schedule `S` with finite parallelism `g : ℕ`,
`totalLoad J ≤ g * busyTime J S`. -/
public theorem totalLoad_le_mul_busyTime {g : ℕ} {n : ℕ} (J : JobInstance n) (S : Schedule n)
    (hS : IsFeasible (g : ℕ∞) J S) :
    totalLoad J ≤ (g : ℝ) * busyTime J S := by
  classical
  let E : Finset ℝ :=
    Finset.univ.image S.start ∪ Finset.univ.image (fun j ↦ S.start j + (J j).proc)
  have hE : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      S.start j ∈ E ∧ S.start j + (J j).proc ∈ E := fun j _ ↦
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
     Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  let L := E.sort (· ≤ ·)
  have hL : L.Pairwise (· < ·) := (Finset.sortedLT_sort E).pairwise
  have hnd : (adjPairs L).Nodup := adjPairs_nodup hL
  have hcell_job : ∀ j : Fin n,
      (J j).proc = ∑ p ∈ (adjPairs L).toFinset,
        (jobInterval J S j).indicator (fun _ ↦ p.2 - p.1) ((p.1 + p.2) / 2) := by
    intro j
    have h1 := span_biUnion_Ico_eq_sum_cells ({j} : Finset (Fin n)) S.start
      (fun k ↦ S.start k + (J k).proc) E
      (fun k hk ↦ by rw [Finset.mem_singleton.mp hk]; exact hE j (Finset.mem_univ j))
    rw [Finset.set_biUnion_singleton, span_Ico_of_le (by linarith [(J j).proc_pos]),
      add_sub_cancel_left, ← List.sum_toFinset _ hnd] at h1
    exact h1
  have hcell_mach : ∀ m ∈ usedMachines S,
      machineSpan J S m = ∑ p ∈ (adjPairs L).toFinset,
        (machineBusySet J S m).indicator (fun _ ↦ p.2 - p.1) ((p.1 + p.2) / 2) := by
    intro m _
    have h1 := span_biUnion_Ico_eq_sum_cells
      (Finset.univ.filter fun j : Fin n ↦ S.machine j = m)
      S.start (fun k ↦ S.start k + (J k).proc) E (fun j _ ↦ hE j (Finset.mem_univ j))
    rw [← List.sum_toFinset _ hnd] at h1
    exact h1
  calc totalLoad J
      = ∑ j : Fin n, ∑ p ∈ (adjPairs L).toFinset,
          (jobInterval J S j).indicator (fun _ ↦ p.2 - p.1) ((p.1 + p.2) / 2) :=
        Finset.sum_congr rfl fun j _ ↦ hcell_job j
    _ = ∑ p ∈ (adjPairs L).toFinset,
          ((Finset.univ.filter fun j : Fin n ↦ (p.1 + p.2) / 2 ∈ jobInterval J S j).card : ℝ) *
            (p.2 - p.1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have : ∑ j : Fin n, (jobInterval J S j).indicator (fun _ ↦ p.2 - p.1) ((p.1 + p.2) / 2) =
            ∑ j : Fin n, if (p.1 + p.2) / 2 ∈ jobInterval J S j then p.2 - p.1 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            by_cases h : (p.1 + p.2) / 2 ∈ jobInterval J S j <;> simp [h]
        rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ (adjPairs L).toFinset,
          ((g : ℝ) * ∑ m ∈ usedMachines S,
            (machineBusySet J S m).indicator (fun _ ↦ (1 : ℝ)) ((p.1 + p.2) / 2)) *
            (p.2 - p.1) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hlen : 0 ≤ p.2 - p.1 :=
          sub_nonneg.mpr (le_of_lt (adjPairs_subset_sorted hL p (List.mem_toFinset.mp hp)))
        refine mul_le_mul_of_nonneg_right ?_ hlen
        set x := (p.1 + p.2) / 2
        have hpart :
            (Finset.univ.filter fun j : Fin n ↦ x ∈ jobInterval J S j).card =
              ∑ m ∈ usedMachines S, (runningOn J S m x).card := by
          have hbi :
              (Finset.univ.filter fun j : Fin n ↦ x ∈ jobInterval J S j) =
                (usedMachines S).biUnion (fun m ↦ runningOn J S m x) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              mem_runningOn]
            constructor
            · intro hx
              exact ⟨S.machine j, Finset.mem_image_of_mem _ (Finset.mem_univ j), rfl, hx⟩
            · rintro ⟨_, _, _, hx⟩; exact hx
          rw [hbi, Finset.card_biUnion]
          intro m₁ _ m₂ _ hne
          change Disjoint (runningOn J S m₁ x) (runningOn J S m₂ x)
          rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          rw [mem_runningOn] at hj₁ hj₂
          exact hne (hj₁.1.symm.trans hj₂.1)
        rw [hpart, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        by_cases hm : x ∈ machineBusySet J S m
        · simp only [Set.indicator_of_mem hm, mul_one]
          exact Nat.cast_le.mpr (Nat.cast_le.mp (hS.parallelism_le m x))
        · simp only [Set.indicator_of_notMem hm, mul_zero]
          have hemp : runningOn J S m x = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro j hj
            rw [mem_runningOn] at hj
            exact hm (Set.mem_iUnion₂.mpr ⟨j, by simp [hj.1], hj.2⟩)
          simp [hemp]
    _ = (g : ℝ) * busyTime J S := by
        unfold busyTime
        rw [Finset.mul_sum]
        have hrew :
            ∑ m ∈ usedMachines S, (g : ℝ) * machineSpan J S m =
              ∑ m ∈ usedMachines S, (g : ℝ) * ∑ p ∈ (adjPairs L).toFinset,
                (machineBusySet J S m).indicator (fun _ ↦ p.2 - p.1) ((p.1 + p.2) / 2) :=
          Finset.sum_congr rfl fun m hm ↦ by rw [hcell_mach m hm]
        rw [hrew]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : (p.1 + p.2) / 2 ∈ machineBusySet J S m <;> simp [hm]

/-! ### Connected Components of a Finite Union of Intervals -/

/-- Insert `(a, b)` (with `a < b` and `a ≤ c` for all `(c, d) ∈ cs`) into a separated
component list `cs`. -/
private noncomputable def insertLeftInterval (a b : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [(a, b)]
  | (c, d) :: tl =>
    if b < c then (a, b) :: (c, d) :: tl
    else insertLeftInterval a (max b d) tl

private lemma insertLeftInterval_spec (a b : ℝ) (cs : List (ℝ × ℝ))
    (hab : a < b)
    (hcs_lt : ∀ p ∈ cs, p.1 < p.2)
    (hcs_sep : cs.Pairwise (fun p q ↦ p.2 < q.1))
    (ha_le : ∀ p ∈ cs, a ≤ p.1) :
    let res := insertLeftInterval a b cs
    (∀ p ∈ res, p.1 < p.2) ∧
    res.Pairwise (fun p q ↦ p.2 < q.1) ∧
    (∀ x : ℝ, (x ∈ Ico a b ∨ ∃ p ∈ cs, x ∈ Ico p.1 p.2) ↔
      ∃ p ∈ res, x ∈ Ico p.1 p.2) ∧
    (∃ p ∈ res, p.1 ≤ a ∧ b ≤ p.2) ∧
    (∀ q ∈ cs, ∃ p ∈ res, p.1 ≤ q.1 ∧ q.2 ≤ p.2) := by
  induction cs generalizing b with
  | nil =>
    refine ⟨by simp [insertLeftInterval, hab], by simp [insertLeftInterval],
      by simp [insertLeftInterval], ⟨(a, b), by simp [insertLeftInterval], le_rfl, le_rfl⟩,
      by simp⟩
  | cons cd tl ih =>
    rcases cd with ⟨c, d⟩
    have hcd : c < d := hcs_lt (c, d) (List.mem_cons_self ..)
    have htl_lt : ∀ p ∈ tl, p.1 < p.2 := fun p hp ↦ hcs_lt p (List.mem_cons_of_mem _ hp)
    have hsep_d : ∀ p ∈ tl, d < p.1 := (List.pairwise_cons.mp hcs_sep).1
    have htl_sep : tl.Pairwise (fun p q ↦ p.2 < q.1) := (List.pairwise_cons.mp hcs_sep).2
    have hac : a ≤ c := ha_le (c, d) (List.mem_cons_self ..)
    have ha_tl : ∀ p ∈ tl, a ≤ p.1 := fun p hp ↦ ha_le p (List.mem_cons_of_mem _ hp)
    simp only [insertLeftInterval]
    split_ifs with hbc
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hab
        · exact hcs_lt p hp'
      · rw [List.pairwise_cons]
        refine ⟨fun p hp ↦ ?_, hcs_sep⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hbc
        · exact lt_trans hbc (lt_trans hcd (hsep_d p hp'))
      · intro x
        simp only [List.mem_cons, exists_eq_or_imp]
      · exact ⟨(a, b), List.mem_cons_self .., le_rfl, le_rfl⟩
      · intro q hq
        exact ⟨q, List.mem_cons_of_mem _ hq, le_rfl, le_rfl⟩
    · have hcb : c ≤ b := le_of_not_gt hbc
      have hab' : a < max b d := lt_of_lt_of_le hab (le_max_left b d)
      rcases ih (max b d) hab' htl_lt htl_sep ha_tl with
        ⟨ih_lt, ih_sep, ih_mem, ih_ab, ih_tl⟩
      refine ⟨ih_lt, ih_sep, ?_, ?_, ?_⟩
      · intro x
        rw [← ih_mem x]
        simp only [List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro (hx | hx | hx)
          · left; exact ⟨hx.1, lt_of_lt_of_le hx.2 (le_max_left b d)⟩
          · left; exact ⟨le_trans hac hx.1, lt_of_lt_of_le hx.2 (le_max_right b d)⟩
          · right; exact hx
        · rintro (hx | hx)
          · by_cases hxb : x < b
            · left; exact ⟨hx.1, hxb⟩
            · right; left
              have hcx : c ≤ x := le_trans hcb (le_of_not_gt hxb)
              have hxd : x < d := by
                rcases max_cases b d with ⟨hm, _⟩ | ⟨hm, _⟩
                · rw [hm] at hx; exact absurd hx.2 hxb
                · rw [hm] at hx; exact hx.2
              exact ⟨hcx, hxd⟩
          · right; right; exact hx
      · rcases ih_ab with ⟨p, hp, h1, h2⟩
        exact ⟨p, hp, h1, le_trans (le_max_left b d) h2⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · rcases ih_ab with ⟨p, hp, h1, h2⟩
          exact ⟨p, hp, le_trans h1 hac, le_trans (le_max_right b d) h2⟩
        · exact ih_tl q hq'

/-- Merge a list of intervals sorted by non-decreasing left endpoint into pairwise separated
connected components. -/
private noncomputable def mergeSortedIntervals : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (a, b) :: rest => insertLeftInterval a b (mergeSortedIntervals rest)

private lemma mergeSortedIntervals_spec :
    ∀ (xs : List (ℝ × ℝ)),
      (∀ p ∈ xs, p.1 < p.2) →
      xs.Pairwise (fun p q ↦ p.1 ≤ q.1) →
      let cs := mergeSortedIntervals xs
      (∀ c ∈ cs, c.1 < c.2) ∧
      cs.Pairwise (fun c₁ c₂ ↦ c₁.2 < c₂.1) ∧
      (∀ x : ℝ, (∃ p ∈ xs, x ∈ Ico p.1 p.2) ↔ (∃ c ∈ cs, x ∈ Ico c.1 c.2)) ∧
      (∀ p ∈ xs, ∃ c ∈ cs, c.1 ≤ p.1 ∧ p.2 ≤ c.2) ∧
      (∀ c ∈ cs, ∃ p ∈ xs, p.1 = c.1) := by
  intro xs
  induction xs with
  | nil =>
    intro _ _
    simp [mergeSortedIntervals]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro hlt hpw
    have hab : a < b := hlt (a, b) (List.mem_cons_self ..)
    have hlt' : ∀ q ∈ rest, q.1 < q.2 := fun q hq ↦ hlt q (List.mem_cons_of_mem _ hq)
    have hpw' : rest.Pairwise (fun q₁ q₂ ↦ q₁.1 ≤ q₂.1) := (List.pairwise_cons.mp hpw).2
    have ha_le : ∀ q ∈ rest, a ≤ q.1 := (List.pairwise_cons.mp hpw).1
    rcases ih hlt' hpw' with ⟨ih_lt, ih_sep, ih_mem, ih_sub, ih_l⟩
    have ha_cs : ∀ c ∈ mergeSortedIntervals rest, a ≤ c.1 := by
      intro c hc
      rcases ih_l c hc with ⟨q, hq, hqc⟩
      rw [← hqc]
      exact ha_le q hq
    rcases insertLeftInterval_spec a b (mergeSortedIntervals rest) hab ih_lt ih_sep ha_cs with
      ⟨r_lt, r_sep, r_mem, r_ab, r_rest⟩
    refine ⟨r_lt, r_sep, ?_, ?_, ?_⟩
    · intro x
      simp only [mergeSortedIntervals]
      rw [← r_mem x, ← ih_mem x]
      simp only [List.mem_cons, exists_eq_or_imp]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact r_ab
      · rcases ih_sub q hq' with ⟨c, hc, h1, h2⟩
        rcases r_rest c hc with ⟨c', hc', h3, h4⟩
        exact ⟨c', hc', le_trans h3 h1, le_trans h2 h4⟩
    · intro c hc
      -- Every left endpoint in `insertLeftInterval a b cs` is either `a` or a left endpoint of `cs`
      have hleft : ∀ (b' : ℝ) (cs' : List (ℝ × ℝ)),
          ∀ e ∈ insertLeftInterval a b' cs', e.1 = a ∨ ∃ d ∈ cs', d.1 = e.1 := by
        intro b' cs'
        induction cs' generalizing b' with
        | nil =>
          intro e he
          simp only [insertLeftInterval, List.mem_singleton] at he
          subst he; left; rfl
        | cons xy tl' iht =>
          rcases xy with ⟨u, v⟩
          intro e he
          simp only [insertLeftInterval] at he
          split_ifs at he with hbu
          · rcases List.mem_cons.mp he with rfl | he'
            · left; rfl
            · right; exact ⟨e, he', rfl⟩
          · rcases iht (max b' v) e he with h | ⟨d, hd, hde⟩
            · left; exact h
            · right; exact ⟨d, List.mem_cons_of_mem _ hd, hde⟩
      rcases hleft b (mergeSortedIntervals rest) c hc with hca | ⟨d, hd, hdc⟩
      · exact ⟨(a, b), List.mem_cons_self .., hca.symm⟩
      · rcases ih_l d hd with ⟨q, hq, hqd⟩
        exact ⟨q, List.mem_cons_of_mem _ hq, hqd.trans hdc⟩

/-- Connected component of a finite union of positive-length half-open intervals. -/
@[ext]
public structure IntervalComponent where
  /-- Left endpoint `inf(C)`. -/
  lo : ℝ
  /-- Right endpoint `sup(C)`. -/
  hi : ℝ
  /-- Component has strictly positive length. -/
  lo_lt_hi : lo < hi

/-- Length `hi - lo` of an `IntervalComponent`. -/
public def IntervalComponent.length (c : IntervalComponent) : ℝ := c.hi - c.lo

public lemma IntervalComponent.length_eq (c : IntervalComponent) : c.length = c.hi - c.lo := by rfl

public lemma IntervalComponent.length_pos (c : IntervalComponent) : 0 < c.length :=
  sub_pos.mpr c.lo_lt_hi

/-- Every finite family of positive-length half-open intervals `Ico (a i) (b i)` decomposes
into a list of strictly separated connected components `[c.lo, c.hi)` whose union equals
the family union, whose lengths sum to the span, and each interval lies in a unique component. -/
public theorem exists_interval_components {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hab : ∀ i ∈ s, a i < b i) :
    ∃ (cs : List IntervalComponent),
      cs.Pairwise (fun c₁ c₂ ↦ c₁.hi < c₂.lo) ∧
      (⋃ i ∈ s, Ico (a i) (b i)) = ⋃ c ∈ cs, Ico c.lo c.hi ∧
      (∀ i ∈ s, ∃ c ∈ cs, c.lo ≤ a i ∧ b i ≤ c.hi) ∧
      span (⋃ i ∈ s, Ico (a i) (b i)) = (cs.map IntervalComponent.length).sum := by
  classical
  let raw : List (ℝ × ℝ) :=
    (s.toList.map fun i ↦ (a i, b i)).mergeSort (fun p q ↦ decide (p.1 ≤ q.1))
  have hperm : raw.Perm (s.toList.map fun i ↦ (a i, b i)) := List.mergeSort_perm _ _
  have hraw_lt : ∀ p ∈ raw, p.1 < p.2 := by
    intro p hp
    rw [hperm.mem_iff] at hp
    rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
    exact hab i (Finset.mem_toList.mp hi)
  have hraw_pw : raw.Pairwise (fun p q ↦ p.1 ≤ q.1) := by
    have hsorted := List.pairwise_mergeSort (le := fun p q : ℝ × ℝ ↦ decide (p.1 ≤ q.1))
      (l := s.toList.map fun i ↦ (a i, b i))
      (fun x y z h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun x y ↦ by
        rcases le_total x.1 y.1 with h | h <;> simp [h])
    exact hsorted.imp fun h ↦ of_decide_eq_true h
  rcases mergeSortedIntervals_spec raw hraw_lt hraw_pw with
    ⟨h_lt, h_sep, h_mem, h_sub, _⟩
  let cs : List IntervalComponent :=
    (mergeSortedIntervals raw).attach.map fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, h_lt p hp⟩
  have hcs_sep : cs.Pairwise (fun c₁ c₂ ↦ c₁.hi < c₂.lo) := by
    rw [List.pairwise_map]
    have h1 := (List.pairwise_map (R := fun x y : ℝ × ℝ ↦ x.2 < y.1)
      (f := Subtype.val) (l := (mergeSortedIntervals raw).attach)).mp
      (by simpa [List.map_attach_eq_pmap] using h_sep)
    exact h1
  refine ⟨cs, hcs_sep, ?_, ?_, ?_⟩
  · -- Union equality
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi, hxi⟩
      have hraw_mem : (a i, b i) ∈ raw :=
        hperm.mem_iff.mpr (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
      rcases (h_mem x).mp ⟨(a i, b i), hraw_mem, hxi⟩ with ⟨p, hp, hxp⟩
      exact ⟨⟨p.1, p.2, h_lt p hp⟩, List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩, hxp⟩
    · rintro ⟨c, hc, hxc⟩
      rcases List.mem_map.mp hc with ⟨⟨p, hp⟩, _, rfl⟩
      rcases (h_mem x).mpr ⟨p, hp, hxc⟩ with ⟨q, hq, hxq⟩
      rw [hperm.mem_iff] at hq
      rcases List.mem_map.mp hq with ⟨i, hi, hqi⟩
      rw [← hqi] at hxq
      exact ⟨i, Finset.mem_toList.mp hi, hxq⟩
  · -- Each interval lies in a component
    intro i hi
    have hraw_mem : (a i, b i) ∈ raw :=
      hperm.mem_iff.mpr (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
    rcases h_sub (a i, b i) hraw_mem with ⟨p, hp, h1, h2⟩
    exact ⟨⟨p.1, p.2, h_lt p hp⟩, List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩, h1, h2⟩
  · -- Span equals sum of component lengths
    have hunion : (⋃ i ∈ s, Ico (a i) (b i)) = ⋃ c ∈ cs.toFinset, Ico c.lo c.hi := by
      ext x
      simp only [Set.mem_iUnion, List.mem_toFinset]
      constructor
      · rintro ⟨i, hi, hxi⟩
        have hraw_mem : (a i, b i) ∈ raw :=
          hperm.mem_iff.mpr (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
        rcases (h_mem x).mp ⟨(a i, b i), hraw_mem, hxi⟩ with ⟨p, hp, hxp⟩
        exact ⟨⟨p.1, p.2, h_lt p hp⟩, List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩, hxp⟩
      · rintro ⟨c, hc, hxc⟩
        rcases List.mem_map.mp hc with ⟨⟨p, hp⟩, _, rfl⟩
        rcases (h_mem x).mpr ⟨p, hp, hxc⟩ with ⟨q, hq, hxq⟩
        rw [hperm.mem_iff] at hq
        rcases List.mem_map.mp hq with ⟨i, hi, hqi⟩
        rw [← hqi] at hxq
        exact ⟨i, Finset.mem_toList.mp hi, hxq⟩
    have hcs_nodup : cs.Nodup := by
      rw [List.nodup_iff_pairwise_ne]
      refine hcs_sep.imp fun {c₁ c₂} hlt hEq ↦ ?_
      subst hEq
      exact lt_asymm c₁.lo_lt_hi hlt
    have hcs_disj : (cs.toFinset : Set IntervalComponent).PairwiseDisjoint
        (fun c ↦ Ico c.lo c.hi) := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Finset.mem_coe, List.mem_toFinset] at hc₁ hc₂
      have hpw_disj : cs.Pairwise (fun u v ↦ Disjoint (Ico u.lo u.hi) (Ico v.lo v.hi)) := by
        refine hcs_sep.imp fun {u v} hlt ↦ Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        exact not_lt_of_ge (le_trans (le_of_lt hlt) hx2.1) hx1.2
      exact pairwise_symm_of_pairwise (fun h ↦ h.symm) hpw_disj c₁ hc₁ c₂ hc₂ hne
    rw [hunion, span_biUnion_finset_eq cs.toFinset (fun c ↦ Ico c.lo c.hi) hcs_disj
      (fun _ _ ↦ measurableSet_Ico)
      (fun c _ ↦ by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)]
    have hlen : ∑ c ∈ cs.toFinset, span (Ico c.lo c.hi) =
        ∑ c ∈ cs.toFinset, c.length :=
      Finset.sum_congr rfl fun c _ ↦ span_Ico_of_le (le_of_lt c.lo_lt_hi)
    rw [hlen, List.sum_toFinset _ hcs_nodup]

/-- Shifting a single interval `[a, a + p)` to `[b, b + p)` changes the span of any finite
union by at most `2 * |a - b|`. -/
public lemma abs_span_union_Ico_sub_le (A : Set ℝ) (hA : volume A ≠ ⊤) (a b p : ℝ) :
    |span (A ∪ Ico a (a + p)) - span (A ∪ Ico b (b + p))| ≤ 2 * |a - b| := by
  have h1 : ∀ u v : ℝ, span (A ∪ Ico u (u + p)) - span (A ∪ Ico v (v + p)) ≤ 2 * |u - v| := by
    intro u v
    have hsub : A ∪ Ico u (u + p) ⊆ (A ∪ Ico v (v + p)) ∪
        (Ico (min u v) (max u v) ∪ Ico (min (u + p) (v + p)) (max (u + p) (v + p))) := by
      intro x hx
      rcases hx with hxA | ⟨hxu1, hxu2⟩
      · exact Or.inl (Or.inl hxA)
      · by_cases hxv1 : v ≤ x
        · by_cases hxv2 : x < v + p
          · exact Or.inl (Or.inr ⟨hxv1, hxv2⟩)
          · right; right
            refine ⟨le_trans (min_le_right _ _) (le_of_not_gt hxv2),
              lt_of_lt_of_le hxu2 (le_max_left _ _)⟩
        · right; left
          refine ⟨le_trans (min_le_left _ _) hxu1,
            lt_of_lt_of_le (lt_of_not_ge hxv1) (le_max_right _ _)⟩
    have hv1 : volume (A ∪ Ico v (v + p)) ≠ ⊤ :=
      ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨hA, by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top⟩)
        (measure_union_le _ _)
    have hv2 : volume (Ico (min u v) (max u v)) ≠ ⊤ := by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
    have hv3 : volume (Ico (min (u + p) (v + p)) (max (u + p) (v + p))) ≠ ⊤ := by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
    have hv23 :
        volume (Ico (min u v) (max u v) ∪ Ico (min (u + p) (v + p)) (max (u + p) (v + p))) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hv2, hv3⟩) (measure_union_le _ _)
    have hle := span_mono_of_ne_top hsub
      (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hv1, hv23⟩) (measure_union_le _ _))
    have hu1 := span_union_le hv1 hv23
    have hu2 := span_union_le hv2 hv3
    have hs1 : span (Ico (min u v) (max u v)) = |u - v| := by
      rw [span_Ico_of_le min_le_max, max_sub_min_eq_abs, abs_sub_comm]
    have hs2 : span (Ico (min (u + p) (v + p)) (max (u + p) (v + p))) = |u - v| := by
      rw [span_Ico_of_le min_le_max, max_sub_min_eq_abs, abs_sub_comm]
      congr 1; ring
    linarith
  rw [abs_sub_le_iff]
  exact ⟨h1 a b, by rw [abs_sub_comm]; exact h1 b a⟩

/-! ### Uniform Scaling Invariance -/

/-- Scale a job's release time, deadline, and processing time by a positive factor `α > 0`. -/
public def scaleJob {α : ℝ} (hα : 0 < α) (j : Job) : Job where
  release := α * j.release
  deadline := α * j.deadline
  proc := α * j.proc
  proc_pos := mul_pos hα j.proc_pos
  flexible := by
    have h := j.flexible
    nlinarith

public lemma scaleJob_release {α : ℝ} (hα : 0 < α) (j : Job) :
    (scaleJob hα j).release = α * j.release := by rfl

public lemma scaleJob_deadline {α : ℝ} (hα : 0 < α) (j : Job) :
    (scaleJob hα j).deadline = α * j.deadline := by rfl

public lemma scaleJob_proc {α : ℝ} (hα : 0 < α) (j : Job) :
    (scaleJob hα j).proc = α * j.proc := by rfl

/-- Scale every job in an instance by `α > 0`. -/
public def scaleInstance {α : ℝ} (hα : 0 < α) {n : ℕ} (J : JobInstance n) : JobInstance n :=
  fun j ↦ scaleJob hα (J j)

public lemma scaleInstance_apply {α : ℝ} (hα : 0 < α) {n : ℕ} (J : JobInstance n) (j : Fin n) :
    scaleInstance hα J j = scaleJob hα (J j) := by rfl

public lemma scaleInstance_inv {α : ℝ} (hα : 0 < α) {n : ℕ} (J : JobInstance n) :
    scaleInstance (inv_pos.mpr hα) (scaleInstance hα J) = J := by
  ext j <;> simp [scaleInstance, scaleJob, inv_mul_cancel_left₀ (ne_of_gt hα)]

public lemma scaleInstance_mul_inv {α : ℝ} (hα : 0 < α) {n : ℕ} (J : JobInstance n) :
    scaleInstance hα (scaleInstance (inv_pos.mpr hα) J) = J := by
  ext j <;> simp [scaleInstance, scaleJob, mul_inv_cancel_left₀ (ne_of_gt hα)]

/-- Scale every start time in a schedule by `α > 0`, keeping machines unchanged. -/
public def scaleSchedule (α : ℝ) {n : ℕ} (S : Schedule n) : Schedule n where
  start := fun j ↦ α * S.start j
  machine := S.machine

public lemma scaleSchedule_start (α : ℝ) {n : ℕ} (S : Schedule n) (j : Fin n) :
    (scaleSchedule α S).start j = α * S.start j := by rfl

public lemma scaleSchedule_machine (α : ℝ) {n : ℕ} (S : Schedule n) (j : Fin n) :
    (scaleSchedule α S).machine j = S.machine j := by rfl

public lemma isUniform_scaleInstance {p : ℝ} (hp : 0 < p) {n : ℕ} {J : JobInstance n}
    (hJ : IsUniform p J) : IsUniform 1 (scaleInstance (inv_pos.mpr hp) J) := by
  intro j
  simp [scaleInstance, scaleJob, hJ j, inv_mul_cancel₀ (ne_of_gt hp)]

public lemma isFeasible_scale_iff {g : ℕ∞} {α : ℝ} (hα : 0 < α) {n : ℕ}
    (J : JobInstance n) (S : Schedule n) :
    IsFeasible g (scaleInstance hα J) (scaleSchedule α S) ↔ IsFeasible g J S := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have := h.release_le j
      simp only [scaleInstance, scaleJob, scaleSchedule] at this
      exact le_of_mul_le_mul_left this hα
    · intro j
      have := h.end_le_deadline j
      simp only [scaleInstance, scaleJob, scaleSchedule] at this
      nlinarith
    · intro m t
      have hcard : runningOn J S m t =
          runningOn (scaleInstance hα J) (scaleSchedule α S) m (α * t) := by
        ext j
        simp only [mem_runningOn, jobInterval, Set.mem_Ico, scaleInstance, scaleJob, scaleSchedule]
        constructor
        · rintro ⟨hm, h1, h2⟩
          exact ⟨hm, mul_le_mul_of_nonneg_left h1 (le_of_lt hα), by nlinarith⟩
        · rintro ⟨hm, h1, h2⟩
          exact ⟨hm, le_of_mul_le_mul_left h1 hα, by nlinarith⟩
      rw [hcard]
      exact h.parallelism_le m (α * t)
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro j
      simp only [scaleInstance, scaleJob, scaleSchedule]
      exact mul_le_mul_of_nonneg_left (h.release_le j) (le_of_lt hα)
    · intro j
      simp only [scaleInstance, scaleJob, scaleSchedule]
      have := h.end_le_deadline j
      nlinarith
    · intro m t
      have hcard : runningOn (scaleInstance hα J) (scaleSchedule α S) m t =
          runningOn J S m (α⁻¹ * t) := by
        ext j
        simp only [mem_runningOn, jobInterval, Set.mem_Ico, scaleInstance, scaleJob, scaleSchedule]
        have hα0 : α ≠ 0 := ne_of_gt hα
        constructor
        · rintro ⟨hm, h1, h2⟩
          refine ⟨hm, ?_, ?_⟩
          · rw [← mul_le_mul_iff_right₀ hα]
            simpa [mul_inv_cancel_left₀ hα0] using h1
          · rw [← mul_lt_mul_iff_right₀ hα]
            have : α * (S.start j + (J j).proc) = α * S.start j + α * (J j).proc := by ring
            rw [mul_inv_cancel_left₀ hα0, this]
            exact h2
        · rintro ⟨hm, h1, h2⟩
          refine ⟨hm, ?_, ?_⟩
          · have h1' := mul_le_mul_of_nonneg_left h1 (le_of_lt hα)
            simpa [mul_inv_cancel_left₀ hα0] using h1'
          · have h2' := mul_lt_mul_of_pos_left h2 hα
            rw [mul_inv_cancel_left₀ hα0, mul_add] at h2'
            exact h2'
      rw [hcard]
      exact h.parallelism_le m (α⁻¹ * t)

public lemma span_biUnion_Ico_scale {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hab : ∀ i ∈ s, a i < b i) {α : ℝ} (hα : 0 < α) :
    span (⋃ i ∈ s, Ico (α * a i) (α * b i)) = α * span (⋃ i ∈ s, Ico (a i) (b i)) := by
  classical
  rcases exists_interval_components s a b hab with ⟨cs, hsep, hunion, _, hspan⟩
  have hdisj : (cs.toFinset : Set IntervalComponent).PairwiseDisjoint
      (fun c ↦ Ico (α * c.lo) (α * c.hi)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, List.mem_toFinset] at hc₁ hc₂
    have hpw_disj :
        cs.Pairwise
          (fun u v ↦ Disjoint (Ico (α * u.lo) (α * u.hi)) (Ico (α * v.lo) (α * v.hi))) := by
      refine hsep.imp fun {u v} hlt ↦ Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      exact not_lt_of_ge
        (le_trans (mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt hα)) hx2.1) hx1.2
    exact pairwise_symm_of_pairwise (fun h ↦ h.symm) hpw_disj c₁ hc₁ c₂ hc₂ hne
  have hunion_sc : (⋃ i ∈ s, Ico (α * a i) (α * b i)) =
      ⋃ c ∈ cs.toFinset, Ico (α * c.lo) (α * c.hi) := by
    ext y
    have hmem : α⁻¹ * y ∈ (⋃ i ∈ s, Ico (a i) (b i)) ↔
        α⁻¹ * y ∈ (⋃ c ∈ cs, Ico c.lo c.hi) := by rw [hunion]
    have hα0 : α ≠ 0 := ne_of_gt hα
    simp only [Set.mem_iUnion, Set.mem_Ico, exists_prop, List.mem_toFinset] at hmem ⊢
    have hiff : ∀ u v : ℝ, (α * u ≤ y ∧ y < α * v) ↔ (u ≤ α⁻¹ * y ∧ α⁻¹ * y < v) := by
      intro u v
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [← mul_le_mul_iff_right₀ hα, mul_inv_cancel_left₀ hα0]; exact h1,
               by rw [← mul_lt_mul_iff_right₀ hα, mul_inv_cancel_left₀ hα0]; exact h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by simpa [mul_inv_cancel_left₀ hα0] using mul_le_mul_of_nonneg_left h1 (le_of_lt hα),
               by simpa [mul_inv_cancel_left₀ hα0] using mul_lt_mul_of_pos_left h2 hα⟩
    calc (∃ i ∈ s, α * a i ≤ y ∧ y < α * b i)
        ↔ (∃ i ∈ s, a i ≤ α⁻¹ * y ∧ α⁻¹ * y < b i) := by
          simp_rw [hiff]
      _ ↔ (∃ c ∈ cs, c.lo ≤ α⁻¹ * y ∧ α⁻¹ * y < c.hi) := hmem
      _ ↔ (∃ c ∈ cs, α * c.lo ≤ y ∧ y < α * c.hi) := by
          simp_rw [← hiff]
  have hnodup : cs.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    refine hsep.imp fun {c₁ c₂} hlt hEq ↦ ?_
    subst hEq
    exact lt_asymm c₁.lo_lt_hi hlt
  rw [hunion_sc, span_biUnion_finset_eq cs.toFinset (fun c ↦ Ico (α * c.lo) (α * c.hi)) hdisj
    (fun _ _ ↦ measurableSet_Ico) (fun c _ ↦ by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top),
    hspan, ← List.sum_toFinset _ hnodup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [span_Ico_of_le (mul_le_mul_of_nonneg_left (le_of_lt c.lo_lt_hi) (le_of_lt hα))]
  unfold IntervalComponent.length
  ring

public lemma busyTime_scale {α : ℝ} (hα : 0 < α) {n : ℕ}
    (J : JobInstance n) (S : Schedule n) :
    busyTime (scaleInstance hα J) (scaleSchedule α S) = α * busyTime J S := by
  unfold busyTime
  have hused : usedMachines (scaleSchedule α S) = usedMachines S := rfl
  rw [hused, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  unfold machineSpan machineBusySet jobInterval
  have hfilt :
      Finset.univ.filter (fun j : Fin n ↦ (scaleSchedule α S).machine j = m) =
        Finset.univ.filter (fun j : Fin n ↦ S.machine j = m) := rfl
  rw [hfilt]
  have hEq :
      (⋃ j ∈ Finset.univ.filter (fun j : Fin n ↦ S.machine j = m),
        Ico ((scaleSchedule α S).start j)
          ((scaleSchedule α S).start j + (scaleInstance hα J j).proc)) =
      (⋃ j ∈ Finset.univ.filter (fun j : Fin n ↦ S.machine j = m),
        Ico (α * S.start j) (α * (S.start j + (J j).proc))) := by
    refine Set.iUnion₂_congr fun j _ ↦ ?_
    simp only [scaleInstance, scaleJob, scaleSchedule]
    congr 1
    ring
  rw [hEq]
  exact span_biUnion_Ico_scale _ S.start (fun j ↦ S.start j + (J j).proc)
    (fun j _ ↦ by linarith [(J j).proc_pos]) hα

end Papers.arxiv_2405_08595
