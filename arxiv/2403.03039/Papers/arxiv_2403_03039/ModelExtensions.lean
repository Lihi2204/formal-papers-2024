module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roel Brouwer, Marjan van den Akker, Han
   Hoogeveen, "A hybrid optimization framework for the General Continuous Energy-Constrained
   Scheduling Problem", arXiv:2403.03039 (v1), https://arxiv.org/abs/2403.03039v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2403_03039.ObjectiveVariants

/-!
# Order-Determined Objectives, Job Properties, and Resource Extensions for the GCECSP

This module formalizes order-determined parallel job counts, the fixed-processing-rate Cumulative
Scheduling Problem (CuSP) specialization, job-property extensions (explicit and implicit precedence,
synchronization, and zero-lower-bound preemption), resource extensions (time-varying availability
and multiple renewable resources), and concrete instantiations on the three-job benchmark instance
for the General Continuous Energy-Constrained Scheduling Problem (GCECSP) studied by Brouwer, van
den Akker, and Hoogeveen (`arXiv:2403.03039v1`) under standard Lean axioms.

## Main declarations

- `parallelActiveCount`, `orderIntervalActiveCount`, `maxOrderActiveCount`,
  `parallelActiveCount_le_maxOrderActiveCount`,
  `exists_parallelActiveCount_eq_maxOrderActiveCount`: order-determined parallel active job count.
- `completion_sub_start_eq_of_lowerRate_eq_upperRate`,
  `profile_eq_of_lowerRate_eq_upperRate`,
  `isConstantOnResourceIntervals_of_lowerRate_eq_upperRate`: fixed processing rate (CuSP
  specialization) forcing exact processing duration `E_j / P_j^+` and constant active rate `P_j^+`.
- `RespectsPrecedence`, `OrderRespectsPrecedence`, `ImplicitJobPrecedence`, `RespectsSync`,
  `exists_constantOnResourceIntervals_precedence_sync`, `mkPreemptiveWindowSchedule`,
  `isFeasibleSchedule_mkPreemptiveWindowSchedule`, `exists_feasibleSchedule_iff_preemptiveWindow`:
  explicit and implicit precedence, event synchronization, and zero-lower-bound preemptive windows.
- `RespectsVariableCapacity`, `exists_constantOnFullEventIntervals_variableCapacity`,
  `exists_constantOnResourceIntervals_multiResource`: variable resource availability and
  synchronized multi-resource extensions.
- `figure1EfficiencyInstance`, `isLinearEfficiencyFeasible_figure1RampSchedule`,
  `totalProcessingTimeObj_bounds_figure1`, `isLeast_makespanEpigraph_figure1`,
  `exists_constant_makespan_figure1`, `parallelActiveCount_le_figure1`,
  `exists_constantOnFullEventIntervals_figure1`, `respectsImplicitJobPrecedence_figure1`: concrete
  instantiations on `figure1Instance` and `figure1RampSchedule`.

## Source correspondence

- `gcecsp-paper.tex`, `\label{sec:gcecsp-sub-objectives}`:
  `parallelActiveCount`, `orderIntervalActiveCount`, `maxOrderActiveCount`,
  `parallelActiveCount_le_maxOrderActiveCount`, and
  `exists_parallelActiveCount_eq_maxOrderActiveCount`.
- `gcecsp-paper.tex`, `\label{sec:gcecsp-intro}` and
  `\label{sec:gcecsp-sub-job-props}`: `completion_sub_start_eq_of_lowerRate_eq_upperRate`,
  `profile_eq_of_lowerRate_eq_upperRate`,
  `isConstantOnResourceIntervals_of_lowerRate_eq_upperRate`, `RespectsPrecedence`,
  `OrderRespectsPrecedence`, `ImplicitJobPrecedence`, `RespectsSync`,
  `exists_constantOnResourceIntervals_precedence_sync`, `mkPreemptiveWindowSchedule`,
  `isFeasibleSchedule_mkPreemptiveWindowSchedule`, `exists_feasibleSchedule_iff_preemptiveWindow`,
  and `figure1EfficiencyInstance`.
- `gcecsp-paper.tex`, `\label{sec:gcecsp-sub-resources}`:
  `RespectsVariableCapacity`, `exists_constantOnFullEventIntervals_variableCapacity`, and
  `exists_constantOnResourceIntervals_multiResource`.
- `gcecsp-paper.tex`, `\label{fig:gcecsp-example-instance}`:
  `isLinearEfficiencyFeasible_figure1RampSchedule`, `totalProcessingTimeObj_bounds_figure1`,
  `isLeast_makespanEpigraph_figure1`, `exists_constant_makespan_figure1`,
  `parallelActiveCount_le_figure1`, `exists_constantOnFullEventIntervals_figure1`, and
  `respectsImplicitJobPrecedence_figure1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_03039

/-! ### Order-Determined Parallel Active Job Count -/

/-- Instantaneous number of active jobs `|\{j \mid t \in [S_j, C_j)\}|` at time `t` in schedule
`S`. -/
noncomputable def parallelActiveCount {n : ℕ} (S : ContinuousSchedule n) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ t ∈ Set.Ico (S.startTime j) (S.completionTime j)).card
theorem parallelActiveCount_def {n : ℕ} (S : ContinuousSchedule n) (t : ℝ) :
    parallelActiveCount S t =
      (Finset.univ.filter fun j : Fin n ↦
        t ∈ Set.Ico (S.startTime j) (S.completionTime j)).card := by rfl

/-- Combinatorial count of jobs active in resource interval `r` determined purely by `ord`. -/
def orderIntervalActiveCount {n k : ℕ} (ord : EventOrder n k) (r : Fin (2 * n - 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ JobActiveInInterval ord j r).card
theorem orderIntervalActiveCount_def {n k : ℕ} (ord : EventOrder n k) (r : Fin (2 * n - 1)) :
    orderIntervalActiveCount ord r =
      (Finset.univ.filter fun j : Fin n ↦ JobActiveInInterval ord j r).card := by rfl

/-- Order-determined maximum parallel active job count across all `2 * n - 1` resource intervals
of `ord`. -/
def maxOrderActiveCount {n k : ℕ} (ord : EventOrder n k) : ℕ :=
  Finset.univ.sup (orderIntervalActiveCount ord)
theorem maxOrderActiveCount_def {n k : ℕ} (ord : EventOrder n k) :
    maxOrderActiveCount ord = Finset.univ.sup (orderIntervalActiveCount ord) := by rfl
/-- Every interval's active count is bounded above by `maxOrderActiveCount ord`. -/
theorem orderIntervalActiveCount_le_maxOrderActiveCount {n k : ℕ} (ord : EventOrder n k)
    (r : Fin (2 * n - 1)) : orderIntervalActiveCount ord r ≤ maxOrderActiveCount ord :=
  Finset.le_sup (f := orderIntervalActiveCount ord) (Finset.mem_univ r)

/-- Inside resource interval `r`, continuous membership `t ∈ [S_j, C_j)` coincides with the
combinatorial predicate `JobActiveInInterval ord j r` under monotone plannable event times. -/
theorem mem_active_iff_jobActiveInInterval {n k : ℕ} {ord : EventOrder n k}
    {S : ContinuousSchedule n}
    (hmono : Monotone (fun a : Fin (2 * n) ↦ plannableTime S (plannableOrder ord a)))
    {r : Fin (2 * n - 1)} {t : ℝ} (ht : t ∈ resourceInterval ord S r) (j : Fin n) :
    t ∈ Set.Ico (S.startTime j) (S.completionTime j) ↔ JobActiveInInterval ord j r := by
  refine ⟨fun hmem ↦ ?_, fun hact ↦ hact.subset_Ico hmono ht⟩
  by_contra hnot
  exact Set.disjoint_left.mp
    (disjoint_resourceInterval_of_not_jobActiveInInterval hmono hnot) ht hmem

/-- At every point `t` of resource interval `r`, `parallelActiveCount S t` equals
`orderIntervalActiveCount ord r`. -/
theorem parallelActiveCount_eq_orderIntervalActiveCount {n k : ℕ} {ord : EventOrder n k}
    {S : ContinuousSchedule n}
    (hmono : Monotone (fun a : Fin (2 * n) ↦ plannableTime S (plannableOrder ord a)))
    {r : Fin (2 * n - 1)} {t : ℝ} (ht : t ∈ resourceInterval ord S r) :
    parallelActiveCount S t = orderIntervalActiveCount ord r := by
  rw [parallelActiveCount_def, orderIntervalActiveCount_def]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    mem_active_iff_jobActiveInInterval hmono ht j]

/-- For every schedule `S` compatible with `ord`, `parallelActiveCount S t` is bounded above by
`maxOrderActiveCount ord` at all times `t : ℝ`. -/
theorem parallelActiveCount_le_maxOrderActiveCount {n k : ℕ} {cost : StepwiseCostParams n k}
    {ord : EventOrder n k} {S : ContinuousSchedule n} (hord : FollowsEventOrder cost ord S)
    (t : ℝ) : parallelActiveCount S t ≤ maxOrderActiveCount ord := by
  have hmono := hord.plannableTime_mono
  by_cases hmem : ∃ r : Fin (2 * n - 1), t ∈ resourceInterval ord S r
  · rcases hmem with ⟨r, hr⟩
    rw [parallelActiveCount_eq_orderIntervalActiveCount hmono hr]
    exact orderIntervalActiveCount_le_maxOrderActiveCount ord r
  · push Not at hmem
    suffices parallelActiveCount S t = 0 by rw [this]; exact Nat.zero_le _
    rw [parallelActiveCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ht_j
    have hn : 1 ≤ n := Nat.one_le_of_lt ((Nat.zero_le j.1).trans_lt j.2)
    have hs : plannableTime S (plannableOrder ord ⟨0, by omega⟩) ≤ S.startTime j := by
      have hm : plannableTime S (plannableOrder ord ⟨0, by omega⟩) ≤
          plannableTime S (plannableOrder ord ((plannableOrder ord).symm (.start j))) :=
        hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
      rwa [Equiv.apply_symm_apply, plannableTime_start] at hm
    have hc : S.completionTime j ≤ plannableTime S (plannableOrder ord ⟨2 * n - 1, by omega⟩) := by
      let a_c := (plannableOrder ord).symm (.completion j)
      have hm : plannableTime S (plannableOrder ord ((plannableOrder ord).symm (.completion j))) ≤
          plannableTime S (plannableOrder ord ⟨2 * n - 1, by omega⟩) :=
        hmono (Fin.le_iff_val_le_val.mpr (by dsimp only; have := a_c.2; omega))
      rwa [Equiv.apply_symm_apply, plannableTime_completion] at hm
    have hiu : t ∈ ⋃ r : Fin (2 * n - 1), resourceInterval ord S r := by
      rw [iUnion_resourceInterval_eq_Ico hn hmono]; exact ⟨hs.trans ht_j.1, ht_j.2.trans_le hc⟩
    rcases Set.mem_iUnion.mp hiu with ⟨r, hr⟩; exact hmem r hr

/-- When consecutive plannable event times are strictly increasing, `parallelActiveCount S` attains
`maxOrderActiveCount ord` at some real time `t`. -/
theorem exists_parallelActiveCount_eq_maxOrderActiveCount {n k : ℕ}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {S : ContinuousSchedule n}
    (hord : FollowsEventOrder cost ord S)
    (hstrict : ∀ r : Fin (2 * n - 1),
      resourceIntervalLeft ord S r < resourceIntervalRight ord S r) :
    ∃ t : ℝ, parallelActiveCount S t = maxOrderActiveCount ord := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [maxOrderActiveCount_def, parallelActiveCount_def]⟩
  · have hne : (Finset.univ : Finset (Fin (2 * n - 1))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rcases Finset.exists_mem_eq_sup Finset.univ hne (orderIntervalActiveCount ord) with
      ⟨r, _, hr_eq⟩
    refine ⟨resourceIntervalLeft ord S r, ?_⟩
    have ht : resourceIntervalLeft ord S r ∈ resourceInterval ord S r := by
      rw [resourceInterval_def]; exact ⟨le_rfl, hstrict r⟩
    rw [parallelActiveCount_eq_orderIntervalActiveCount hord.plannableTime_mono ht,
      maxOrderActiveCount_def, hr_eq]

/-! ### Fixed Processing Rate (Cumulative Scheduling Specialization) -/

/-- Fixed processing rate (CuSP specialization): when job `j` has equal lower and upper rate
bounds `inst.lowerRate j = inst.upperRate j` with `0 < inst.upperRate j`, every feasible schedule
processes job `j` for the exact fixed duration `inst.energyReq j / inst.upperRate j`. -/
theorem completion_sub_start_eq_of_lowerRate_eq_upperRate {n : ℕ}
    {inst : GCECSPInstance n} {S : ContinuousSchedule n} (hfeas : IsFeasibleSchedule inst S)
    {j : Fin n} (heq : inst.lowerRate j = inst.upperRate j) (hu : 0 < inst.upperRate j) :
    S.completionTime j - S.startTime j = inst.energyReq j / inst.upperRate j :=
  le_antisymm (heq ▸ hfeas.completion_sub_start_le_div_lowerRate (heq.symm ▸ hu))
    (hfeas.div_upperRate_le_completion_sub_start hu)

/-- Fixed processing rate (CuSP specialization): when job `j` has equal lower and upper rate
bounds `inst.lowerRate j = inst.upperRate j`, every feasible schedule processes job `j` at the
constant rate `inst.upperRate j` throughout `[S.startTime j, S.completionTime j)`. -/
theorem profile_eq_of_lowerRate_eq_upperRate {n : ℕ}
    {inst : GCECSPInstance n} {S : ContinuousSchedule n} (hfeas : IsFeasibleSchedule inst S)
    {j : Fin n} (heq : inst.lowerRate j = inst.upperRate j) :
    ∀ t ∈ Set.Ico (S.startTime j) (S.completionTime j), S.profile j t = inst.upperRate j :=
  fun _ ht ↦ le_antisymm (hfeas.profile_le_upperRate j ht) (heq ▸ hfeas.lowerRate_le_profile j ht)

/-- When every job has fixed processing rate `inst.lowerRate j = inst.upperRate j`, every feasible
schedule following `ord` is already constant on all resource intervals of `ord`. -/
theorem isConstantOnResourceIntervals_of_lowerRate_eq_upperRate {n k : ℕ}
    {inst : GCECSPInstance n} {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    {S : ContinuousSchedule n} (hfeas : IsFeasibleSchedule inst S)
    (hord : FollowsEventOrder cost ord S)
    (heq : ∀ j : Fin n, inst.lowerRate j = inst.upperRate j) :
    IsConstantOnResourceIntervals ord S := by
  rw [isConstantOnResourceIntervals_iff]
  intro j r
  by_cases hact : JobActiveInInterval ord j r
  · exact ⟨inst.upperRate j, fun t ht ↦
      profile_eq_of_lowerRate_eq_upperRate hfeas (heq j) t
        (hact.subset_Ico hord.plannableTime_mono ht)⟩
  · exact ⟨0, fun t ht ↦ hfeas.zero_of_notMem_Ico j <|
      Set.disjoint_left.mp
        (disjoint_resourceInterval_of_not_jobActiveInInterval hord.plannableTime_mono hact) ht⟩

/-! ### Explicit Precedence, Synchronization, and Preemption -/

/-- Continuous-time satisfaction of an explicit binary precedence relation `rel` on events. -/
def RespectsPrecedence {n k : ℕ} (rel : Event n k → Event n k → Prop)
    (cost : StepwiseCostParams n k) (S : ContinuousSchedule n) : Prop :=
  ∀ u v : Event n k, rel u v → eventTime cost S u ≤ eventTime cost S v
theorem respectsPrecedence_def {n k : ℕ} (rel : Event n k → Event n k → Prop)
    (cost : StepwiseCostParams n k) (S : ContinuousSchedule n) :
    RespectsPrecedence rel cost S =
      (∀ u v : Event n k, rel u v → eventTime cost S u ≤ eventTime cost S v) := by rfl
@[simp, grind =] theorem respectsPrecedence_iff {n k : ℕ} {rel : Event n k → Event n k → Prop}
    {cost : StepwiseCostParams n k} {S : ContinuousSchedule n} :
    RespectsPrecedence rel cost S ↔
      ∀ u v : Event n k, rel u v → eventTime cost S u ≤ eventTime cost S v := Iff.rfl

/-- `RespectsPrecedence` depends only on `startTime` and `completionTime`. -/
theorem RespectsPrecedence.of_eq_times {n k : ℕ} {rel : Event n k → Event n k → Prop}
    {cost : StepwiseCostParams n k} {S S' : ContinuousSchedule n}
    (h : RespectsPrecedence rel cost S) (hs : S'.startTime = S.startTime)
    (hc : S'.completionTime = S.completionTime) : RespectsPrecedence rel cost S' := by
  have hev : ∀ ev, eventTime cost S' ev = eventTime cost S ev := fun ev ↦ by
    cases ev <;> simp [hs, hc]
  intro u v huv; rw [hev u, hev v]; exact h u v huv

/-- Satisfaction of `rel` is equivalent to satisfaction of `Relation.TransGen rel`. -/
theorem respectsPrecedence_transGen_iff {n k : ℕ} {rel : Event n k → Event n k → Prop}
    {cost : StepwiseCostParams n k} {S : ContinuousSchedule n} :
    RespectsPrecedence (Relation.TransGen rel) cost S ↔ RespectsPrecedence rel cost S := by
  refine ⟨fun h u v huv ↦ h u v (.single huv), fun h u v huv ↦ ?_⟩
  induction huv with
  | single h₁ => exact h _ _ h₁
  | tail _ h₂ ih => exact ih.trans (h _ _ h₂)

/-- Combinatorial compatibility of an `EventOrder` with a binary precedence relation `rel`. -/
def OrderRespectsPrecedence {n k : ℕ} (rel : Event n k → Event n k → Prop)
    (ord : EventOrder n k) : Prop :=
  ∀ u v : Event n k, rel u v → posOf ord u ≤ posOf ord v
theorem orderRespectsPrecedence_def {n k : ℕ} (rel : Event n k → Event n k → Prop)
    (ord : EventOrder n k) : OrderRespectsPrecedence rel ord =
      (∀ u v : Event n k, rel u v → posOf ord u ≤ posOf ord v) := by rfl
@[simp, grind =] theorem orderRespectsPrecedence_iff {n k : ℕ} {rel : Event n k → Event n k → Prop}
    {ord : EventOrder n k} : OrderRespectsPrecedence rel ord ↔
      ∀ u v : Event n k, rel u v → posOf ord u ≤ posOf ord v := Iff.rfl

/-- Any schedule following `ord` automatically satisfies every precedence relation respected by
`ord`. -/
theorem OrderRespectsPrecedence.respectsPrecedence_of_followsEventOrder {n k : ℕ}
    {rel : Event n k → Event n k → Prop} {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    {S : ContinuousSchedule n} (hrel : OrderRespectsPrecedence rel ord)
    (hord : FollowsEventOrder cost ord S) : RespectsPrecedence rel cost S :=
  fun u v huv ↦ hord.eventTime_le_of_posOf_le (hrel u v huv)

/-- Implicit precedence relation induced by job windows: `.start j` precedes `.completion j`, and
`.completion j₁` precedes `.start j₂` whenever `\bar{d}_{j₁} ≤ r_{j₂}`. -/
def ImplicitJobPrecedence {n : ℕ} (inst : GCECSPInstance n) (k : ℕ) :
    Event n k → Event n k → Prop
  | .start j₁, .completion j₂ => j₁ = j₂
  | .completion j₁, .start j₂ => inst.deadline j₁ ≤ inst.releaseTime j₂
  | _, _ => False

/-- Every feasible schedule respects `ImplicitJobPrecedence`. -/
theorem IsFeasibleSchedule.respectsPrecedence_implicitJobPrecedence {n k : ℕ}
    {inst : GCECSPInstance n} {S : ContinuousSchedule n} (hfeas : IsFeasibleSchedule inst S)
    (cost : StepwiseCostParams n k) :
    RespectsPrecedence (ImplicitJobPrecedence inst k) cost S := by
  rw [respectsPrecedence_iff]; intro u v huv
  cases u <;> cases v <;> simp only [ImplicitJobPrecedence] at huv
  · subst huv; simp only [eventTime_start, eventTime_completion]
    exact hfeas.start_le_completion _
  · simp only [eventTime_completion, eventTime_start]
    exact (hfeas.completion_le_deadline _).trans (huv.trans (hfeas.release_le_start _))

/-- Synchronization constraint requiring events `u` and `v` to occur simultaneously. -/
def RespectsSync {n k : ℕ} (u v : Event n k) (cost : StepwiseCostParams n k)
    (S : ContinuousSchedule n) : Prop :=
  eventTime cost S u = eventTime cost S v
theorem respectsSync_def {n k : ℕ} (u v : Event n k) (cost : StepwiseCostParams n k)
    (S : ContinuousSchedule n) :
    RespectsSync u v cost S = (eventTime cost S u = eventTime cost S v) := by rfl
@[simp, grind =] theorem respectsSync_iff {n k : ℕ} {u v : Event n k}
    {cost : StepwiseCostParams n k} {S : ContinuousSchedule n} :
    RespectsSync u v cost S ↔ eventTime cost S u = eventTime cost S v := Iff.rfl
/-- `RespectsSync u v` is equivalent to mutual weak precedence between `u` and `v`. -/
theorem respectsSync_iff_le_and_ge {n k : ℕ} {u v : Event n k} {cost : StepwiseCostParams n k}
    {S : ContinuousSchedule n} :
    RespectsSync u v cost S ↔
      eventTime cost S u ≤ eventTime cost S v ∧ eventTime cost S v ≤ eventTime cost S u :=
  ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂⟩
/-- `RespectsSync` depends only on `startTime` and `completionTime`. -/
theorem RespectsSync.of_eq_times {n k : ℕ} {u v : Event n k} {cost : StepwiseCostParams n k}
    {S S' : ContinuousSchedule n} (h : RespectsSync u v cost S)
    (hs : S'.startTime = S.startTime) (hc : S'.completionTime = S.completionTime) :
    RespectsSync u v cost S' := by
  have hev : ∀ ev, eventTime cost S' ev = eventTime cost S ev := fun ev ↦ by
    cases ev <;> simp [hs, hc]
  rw [respectsSync_iff, hev u, hev v]; exact h

/-- Resource-interval averaging preserves both explicit precedence and synchronization
constraints. -/
theorem exists_constantOnResourceIntervals_precedence_sync {n k : ℕ}
    (inst : GCECSPInstance n) (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (rel : Event n k → Event n k → Prop) (sync : Event n k → Event n k → Prop)
    (S : ContinuousSchedule n) (W : ℝ)
    (hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S)
    (hprec : RespectsPrecedence rel cost S)
    (hsync : ∀ u v, sync u v → RespectsSync u v cost S)
    (hcost : totalStepCost cost S = W) :
    ∃ S' : ContinuousSchedule n, IsFeasibleSchedule inst S' ∧ FollowsEventOrder cost ord S' ∧
      RespectsPrecedence rel cost S' ∧ (∀ u v, sync u v → RespectsSync u v cost S') ∧
      totalStepCost cost S' = W ∧ IsConstantOnResourceIntervals ord S' := by
  rcases exists_constantOnResourceIntervals_stepCost inst cost ord S W hfeas hord hcost with
    ⟨S', hfeas', hord', hcost', hconst', hs', hc'⟩
  exact ⟨S', hfeas', hord', hprec.of_eq_times hs' hc',
    fun u v huv ↦ (hsync u v huv).of_eq_times hs' hc', hcost', hconst'⟩

/-- Schedule with fixed processing windows `[r_j, \bar{d}_j)` for the preemptive zero-lower-bound
relaxation (`lowerRate = 0`). -/
def mkPreemptiveWindowSchedule {n : ℕ} (inst : GCECSPInstance n)
    (p : Fin n → ℝ → ℝ) : ContinuousSchedule n :=
  ⟨inst.releaseTime, inst.deadline, p⟩
@[simp] theorem mkPreemptiveWindowSchedule_startTime {n : ℕ} (inst : GCECSPInstance n)
    (p : Fin n → ℝ → ℝ) : (mkPreemptiveWindowSchedule inst p).startTime = inst.releaseTime := by
  rfl
@[simp] theorem mkPreemptiveWindowSchedule_completionTime {n : ℕ} (inst : GCECSPInstance n)
    (p : Fin n → ℝ → ℝ) : (mkPreemptiveWindowSchedule inst p).completionTime = inst.deadline := by
  rfl
@[simp] theorem mkPreemptiveWindowSchedule_profile {n : ℕ} (inst : GCECSPInstance n)
    (p : Fin n → ℝ → ℝ) : (mkPreemptiveWindowSchedule inst p).profile = p := by rfl

/-- Preemptive zero-lower-bound relaxation: when `inst.lowerRate = 0` and `r_j ≤ \bar{d}_j`, any
nonnegative integrable profiles `p j` supported on `[r_j, \bar{d}_j)` with `\int p_j = E_j`,
`p_j ≤ P_j^+`, and `\sum_j p_j ≤ P` immediately form a feasible schedule with fixed windows
`startTime = inst.releaseTime` and `completionTime = inst.deadline`. -/
theorem isFeasibleSchedule_mkPreemptiveWindowSchedule {n : ℕ} {inst : GCECSPInstance n}
    {p : Fin n → ℝ → ℝ} (hlo : inst.lowerRate = 0)
    (hwin : ∀ j, inst.releaseTime j ≤ inst.deadline j)
    (hint : ∀ j, MeasureTheory.Integrable (p j))
    (henergy : ∀ j, (∫ t, p j t) = inst.energyReq j)
    (hsupp : ∀ j t, t ∉ Set.Ico (inst.releaseTime j) (inst.deadline j) → p j t = 0)
    (hnn : ∀ j t, 0 ≤ p j t)
    (hup : ∀ j t, t ∈ Set.Ico (inst.releaseTime j) (inst.deadline j) → p j t ≤ inst.upperRate j)
    (hcap : ∀ t, (∑ j, p j t) ≤ inst.capacity) :
    IsFeasibleSchedule inst (mkPreemptiveWindowSchedule inst p) := by
  rw [isFeasibleSchedule_iff]
  refine ⟨hwin, hint, henergy, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun j t hout ↦ ?_,
    fun j t ht ↦ ?_, hcap⟩
  · simp only [mkPreemptiveWindowSchedule_startTime,
      mkPreemptiveWindowSchedule_completionTime] at hout
    exact hsupp j t fun hmem ↦ by rcases hout with h1 | h2 <;> linarith [hmem.1, hmem.2]
  · simp only [mkPreemptiveWindowSchedule_startTime,
      mkPreemptiveWindowSchedule_completionTime] at ht
    rw [hlo, Pi.zero_apply]; exact ⟨hnn j t, hup j t ht⟩

/-- Window canonicalization under `inst.lowerRate = 0`: any feasible schedule `S` remains feasible
when its job windows are expanded to `[inst.releaseTime j, inst.deadline j)` without changing
`S.profile`. -/
theorem exists_feasibleSchedule_iff_preemptiveWindow {n : ℕ} {inst : GCECSPInstance n}
    (hlo : inst.lowerRate = 0) (hup_nn : ∀ j, 0 ≤ inst.upperRate j) :
    (∃ S : ContinuousSchedule n, IsFeasibleSchedule inst S) ↔
      ∃ p : Fin n → ℝ → ℝ, IsFeasibleSchedule inst (mkPreemptiveWindowSchedule inst p) := by
  refine ⟨fun ⟨S, hfeas⟩ ↦ ⟨S.profile, ?_⟩, fun ⟨_, hp⟩ ↦ ⟨_, hp⟩⟩
  refine isFeasibleSchedule_mkPreemptiveWindowSchedule hlo
    (fun j ↦ (hfeas.release_le_start j).trans
      ((hfeas.start_le_completion j).trans (hfeas.completion_le_deadline j)))
    hfeas.integrable_profile hfeas.total_energy (fun j t hnot ↦ ?_)
    (fun j t ↦ hfeas.profile_nonneg (by simp [hlo]) t) (fun j t _ ↦ ?_)
    hfeas.sum_profile_le_capacity
  · exact hfeas.zero_of_notMem_Ico j fun hmem ↦ hnot
      ⟨(hfeas.release_le_start j).trans hmem.1, hmem.2.trans_le (hfeas.completion_le_deadline j)⟩
  · by_cases hmem : t ∈ Set.Ico (S.startTime j) (S.completionTime j)
    · exact hfeas.profile_le_upperRate j hmem
    · rw [hfeas.zero_of_notMem_Ico j hmem]; exact hup_nn j

/-! ### Variable Resource Availability and Multi-Resource Extensions -/

/-- Pointwise time-varying resource availability constraint `\sum_j p_j(t) ≤ capFn t`. -/
def RespectsVariableCapacity {n : ℕ} (capFn : ℝ → ℝ) (S : ContinuousSchedule n) : Prop :=
  ∀ t : ℝ, (∑ j, S.profile j t) ≤ capFn t
theorem respectsVariableCapacity_def {n : ℕ} (capFn : ℝ → ℝ) (S : ContinuousSchedule n) :
    RespectsVariableCapacity capFn S = (∀ t : ℝ, (∑ j, S.profile j t) ≤ capFn t) := by rfl
@[simp, grind =] theorem respectsVariableCapacity_iff {n : ℕ} {capFn : ℝ → ℝ}
    {S : ContinuousSchedule n} :
    RespectsVariableCapacity capFn S ↔ ∀ t : ℝ, (∑ j, S.profile j t) ≤ capFn t := Iff.rfl

/-- Full-event-interval averaging preserves time-varying resource availability `capFn` whenever
`capFn` is nonnegative and constant on each `fullEventInterval cost ord S e`. -/
theorem exists_constantOnFullEventIntervals_variableCapacity {n k : ℕ}
    (inst : GCECSPInstance n) (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (capFn : ℝ → ℝ) (S : ContinuousSchedule n)
    (hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S)
    (hcap_nn : ∀ t, 0 ≤ capFn t)
    (hcap_const : ∀ e : Fin (2 * n + n * (k - 1) - 1),
      ∃ c : ℝ, ∀ t ∈ fullEventInterval cost ord S e, capFn t = c)
    (hcap : RespectsVariableCapacity capFn S) :
    ∃ S'' : ContinuousSchedule n, IsFeasibleSchedule inst S'' ∧
      FollowsEventOrder cost ord S'' ∧ IsConstantOnFullEventIntervals cost ord S'' ∧
      RespectsVariableCapacity capFn S'' ∧
      S''.startTime = S.startTime ∧ S''.completionTime = S.completionTime := by
  rcases exists_fullIntervalAveragedSchedule hfeas hord with
    ⟨S'', hfeas'', hord'', hconst'', hs'', hc'', _, hout0, hsum_mem⟩
  refine ⟨S'', hfeas'', hord'', hconst'', fun t ↦ ?_, hs'', hc''⟩
  by_cases hmem : ∃ e, t ∈ fullEventInterval cost ord S e
  · rcases hmem with ⟨e, heS⟩
    have heIco : t ∈ Set.Ico (fullEventIntervalLeft cost ord S e)
        (fullEventIntervalRight cost ord S e) := fullEventInterval_def cost ord S e ▸ heS
    rcases hcap_const e with ⟨c, hc_eq⟩
    have hint_le : (∑ j, ∫ τ in fullEventInterval cost ord S e, S.profile j τ) ≤
        c * (fullEventIntervalRight cost ord S e - fullEventIntervalLeft cost ord S e) := by
      rw [← MeasureTheory.integral_finsetSum Finset.univ
          fun j _ ↦ (hfeas.integrable_profile j).integrableOn,
        fullEventInterval_def]
      have hfin : MeasureTheory.volume (Set.Ico (fullEventIntervalLeft cost ord S e)
          (fullEventIntervalRight cost ord S e)) ≠ ⊤ := by simp [Real.volume_Ico]
      have hm := MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrable_finsetSum Finset.univ
          fun j _ ↦ (hfeas.integrable_profile j).integrableOn)
        (MeasureTheory.integrableOn_const hfin (by simp)) measurableSet_Ico
        fun τ hτ ↦ hc_eq τ (fullEventInterval_def cost ord S e ▸ hτ) ▸ hcap τ
      rwa [MeasureTheory.setIntegral_const, smul_eq_mul,
        Real.volume_real_Ico_of_le (fullEventIntervalLeft_le_right hord e), mul_comm] at hm
    rw [hsum_mem e t heS, hc_eq t heS]
    exact (div_le_iff₀ (sub_pos.mpr (heIco.1.trans_lt heIco.2))).mpr hint_le
  · push Not at hmem
    rw [Finset.sum_eq_zero fun j _ ↦ hout0 t hmem j]; exact hcap_nn t

/-- Simultaneous resource-interval averaging across `m` renewable resources for synchronized
multi-resource schedules `S : Fin m → ContinuousSchedule n` sharing job start and completion
windows. -/
theorem exists_constantOnResourceIntervals_multiResource {m n k : ℕ}
    (insts : Fin m → GCECSPInstance n) (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (S : Fin m → ContinuousSchedule n) (hfeas : ∀ res, IsFeasibleSchedule (insts res) (S res))
    (hord : ∀ res, FollowsEventOrder cost ord (S res)) :
    ∃ S' : Fin m → ContinuousSchedule n,
      (∀ res, IsFeasibleSchedule (insts res) (S' res)) ∧
      (∀ res, FollowsEventOrder cost ord (S' res)) ∧
      (∀ res, IsConstantOnResourceIntervals ord (S' res)) ∧
      (∀ res, (S' res).startTime = (S res).startTime ∧
        (S' res).completionTime = (S res).completionTime) := by
  classical
  have hex : ∀ res : Fin m, ∃ Sr : ContinuousSchedule n,
      IsFeasibleSchedule (insts res) Sr ∧ FollowsEventOrder cost ord Sr ∧
        IsConstantOnResourceIntervals ord Sr ∧
        Sr.startTime = (S res).startTime ∧
        Sr.completionTime = (S res).completionTime := fun res ↦ by
    rcases exists_constantOnResourceIntervals_schedule (insts res) cost ord (fun _ _ ↦ 0)
        (S res) 0 (hfeas res) (hord res) rfl with
      ⟨Sr, hfr, hor, _, hcr, hsr, hcmpr⟩
    exact ⟨Sr, hfr, hor, hcr, hsr, hcmpr⟩
  exact ⟨fun res ↦ (hex res).choose, fun res ↦ (hex res).choose_spec.1,
    fun res ↦ (hex res).choose_spec.2.1, fun res ↦ (hex res).choose_spec.2.2.1,
    fun res ↦ (hex res).choose_spec.2.2.2⟩

/-! ### Instantiation on the Three-Job Benchmark Instance -/

/-- Three-job `LinearEfficiencyInstance` scaling `figure1Instance` by heterogeneous conversion
efficiencies `2`, `1 / 2`, and `4 / 3`. -/
noncomputable def figure1EfficiencyInstance : LinearEfficiencyInstance 3 where
  base :=
    { capacity := figure1Instance.capacity
      energyReq := fun j ↦
        (match j.1 with | 0 => (2 : ℝ) | 1 => 1 / 2 | _ => 4 / 3) * figure1Instance.energyReq j
      releaseTime := figure1Instance.releaseTime
      deadline := figure1Instance.deadline
      lowerRate := figure1Instance.lowerRate
      upperRate := figure1Instance.upperRate }
  efficiency j := match j.1 with | 0 => 2 | 1 => 1 / 2 | _ => 4 / 3

/-- `figure1RampSchedule` satisfies `IsLinearEfficiencyFeasible` on `figure1EfficiencyInstance`. -/
theorem isLinearEfficiencyFeasible_figure1RampSchedule :
    IsLinearEfficiencyFeasible figure1EfficiencyInstance figure1RampSchedule := by
  have heff : ∀ j : Fin 3, 0 < figure1EfficiencyInstance.efficiency j := fun j ↦ by
    fin_cases j <;> norm_num [figure1EfficiencyInstance]
  rw [isLinearEfficiencyFeasible_iff_isFeasibleSchedule_toScaledInstance heff]
  have hsc : figure1EfficiencyInstance.toScaledInstance = figure1Instance := by
    refine GCECSPInstance.ext (by simp [figure1EfficiencyInstance]) ?_
      (by simp [figure1EfficiencyInstance]) (by simp [figure1EfficiencyInstance])
      (by simp [figure1EfficiencyInstance]) (by simp [figure1EfficiencyInstance])
    ext j; fin_cases j <;> simp [figure1EfficiencyInstance]; ring
  rw [hsc]
  exact isFeasibleSchedule_figure1RampSchedule

/-- Two-sided processing-window duration bounds verified on `figure1Instance` and
`figure1RampSchedule`. -/
theorem totalProcessingTimeObj_bounds_figure1 :
    (∑ j, figure1Instance.energyReq j / figure1Instance.upperRate j) ≤
        totalProcessingTimeObj figure1RampSchedule ∧
      totalProcessingTimeObj figure1RampSchedule ≤
        ∑ j, figure1Instance.energyReq j / figure1Instance.lowerRate j :=
  totalProcessingTimeObj_bounds_of_isWellFormed isStrictlyWellFormed_figure1Instance.isWellFormed
    isFeasibleSchedule_figure1RampSchedule

/-- Epigraph attainment for makespan on `figure1RampSchedule`. -/
theorem isLeast_makespanEpigraph_figure1 :
    IsLeast {w : ℝ | IsMakespanEpigraph figure1RampSchedule w} (makespan figure1RampSchedule) :=
  isLeast_makespanEpigraph figure1RampSchedule

/-- Resource-interval-constant dominance for `makespan` on `figure1Instance`. -/
theorem exists_constant_makespan_figure1 :
    ∃ S' : ContinuousSchedule 3, IsFeasibleSchedule figure1Instance S' ∧
      FollowsEventOrder figure1CostParams figure1EventOrder S' ∧
      makespan S' = makespan figure1RampSchedule ∧
      IsConstantOnResourceIntervals figure1EventOrder S' := by
  rcases exists_constantOnResourceIntervals_makespan figure1Instance figure1CostParams
      figure1EventOrder figure1RampSchedule (makespan figure1RampSchedule)
      isFeasibleSchedule_figure1RampSchedule followsEventOrder_figure1RampSchedule rfl with
    ⟨S', hfeas', hord', hms', hconst', _, _⟩
  exact ⟨S', hfeas', hord', hms', hconst'⟩

/-- Parallel active job count bound on `figure1RampSchedule` from `figure1EventOrder`. -/
theorem parallelActiveCount_le_figure1 (t : ℝ) :
    parallelActiveCount figure1RampSchedule t ≤ maxOrderActiveCount figure1EventOrder :=
  parallelActiveCount_le_maxOrderActiveCount followsEventOrder_figure1RampSchedule t

/-- Full-event-interval averaging dominance instantiated on `figure1RampSchedule` for any
fluctuating unit resource cost constant on full event intervals of `figure1EventOrder`. -/
theorem exists_constantOnFullEventIntervals_figure1 (unitCost : Fin 3 → ℝ → ℝ)
    (hunit : ∀ (j : Fin 3) (e : Fin (2 * 3 + 3 * (3 - 1) - 1)),
      ∃ c : ℝ, ∀ t ∈ fullEventInterval figure1CostParams figure1EventOrder figure1RampSchedule e,
        unitCost j t = c) :
    ∃ S'' : ContinuousSchedule 3, IsFeasibleSchedule figure1Instance S'' ∧
      FollowsEventOrder figure1CostParams figure1EventOrder S'' ∧
      IsConstantOnFullEventIntervals figure1CostParams figure1EventOrder S'' ∧
      (∑ j, ∫ t, unitCost j t * S''.profile j t) =
        ∑ j, ∫ t, unitCost j t * figure1RampSchedule.profile j t := by
  rcases exists_constantOnFullEventIntervals_fluctuatingCost figure1Instance figure1CostParams
      figure1EventOrder unitCost figure1RampSchedule isFeasibleSchedule_figure1RampSchedule
      followsEventOrder_figure1RampSchedule hunit with
    ⟨S'', hfeas'', hord'', hconst'', _, _, hcost''⟩
  exact ⟨S'', hfeas'', hord'', hconst'', hcost''⟩

/-- `figure1RampSchedule` satisfies all implicit precedence relations of `figure1Instance`. -/
theorem respectsImplicitJobPrecedence_figure1 :
    RespectsPrecedence (ImplicitJobPrecedence figure1Instance 3)
      figure1CostParams figure1RampSchedule :=
  isFeasibleSchedule_figure1RampSchedule.respectsPrecedence_implicitJobPrecedence figure1CostParams

end Papers.arxiv_2403_03039
