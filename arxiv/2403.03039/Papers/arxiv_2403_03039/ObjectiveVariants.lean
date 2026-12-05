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

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2403_03039.ContinuousModel

/-!
# Objective Variants and Full-Event-Interval Averaging for the GCECSP Framework

This module formalizes the objective-function taxonomy and interval-averaging dominance theorems for
the General Continuous Energy-Constrained Scheduling Problem (GCECSP) studied by Brouwer, van den
Akker, and Hoogeveen (`arXiv:2403.03039v1`) under standard Lean axioms.

## Main declarations

- `weightedCompletionObj`, `totalProcessingTimeObj`,
  `exists_constantOnResourceIntervals_weightedCompletion`,
  `exists_constantOnResourceIntervals_totalProcessingTime`,
  `totalProcessingTimeObj_bounds_of_isWellFormed`: linear event-time objectives and window bounds.
- `makespan`, `maxLateness`, `IsMakespanEpigraph`, `IsMaxLatenessEpigraph`,
  `isMakespanEpigraph_iff_makespan_le`, `isLeast_makespanEpigraph`,
  `isMaxLatenessEpigraph_iff_maxLateness_le`, `isLeast_maxLatenessEpigraph`: minmax criteria and
  linear epigraph characterizations.
- `weightedTardyObj`, `tardyStepwiseCost`, `totalStepCost_tardyStepwiseCost_eq`: reduction of
  weighted number of tardy jobs to two-piece step-wise completion cost functions.
- `LinearEfficiencyInstance`, `IsLinearEfficiencyFeasible`,
  `LinearEfficiencyInstance.toScaledInstance`, `totalResourceConsumed`,
  `isLinearEfficiencyFeasible_iff_isFeasibleSchedule_toScaledInstance`,
  `exists_constantOnResourceIntervals_linearEfficiency`: linear efficiency conversion and raw
  resource consumption dominance.
- `fullEventIntervalLeft`, `fullEventIntervalRight`, `fullEventInterval`,
  `IsConstantOnFullEventIntervals`, `followsEventOrder_iff_adjacent`,
  `exists_fullIntervalAveragedSchedule`,
  `exists_constantOnFullEventIntervals_fluctuatingCost`,
  `exists_resourceIntervalAveraging_changes_fluctuatingCost`: full-event-interval averaging for
  fluctuating resource costs and sharpness witness against resource-interval-only averaging.

## Source correspondence

- `gcecsp-paper.tex`, `\label{sec:gcecsp-variants}` and
  `\label{sec:gcecsp-sub-objectives}`: `weightedCompletionObj`, `totalProcessingTimeObj`,
  `makespan`, `maxLateness`, `IsMakespanEpigraph`, `IsMaxLatenessEpigraph`, `weightedTardyObj`,
  `tardyStepwiseCost`, `totalResourceConsumed`, `fullEventInterval`,
  `IsConstantOnFullEventIntervals`, `exists_fullIntervalAveragedSchedule`,
  `exists_constantOnFullEventIntervals_fluctuatingCost`, and
  `exists_resourceIntervalAveraging_changes_fluctuatingCost`.
- `gcecsp-paper.tex`, `\label{sec:gcecsp-sub-job-props}`:
  `LinearEfficiencyInstance`, `IsLinearEfficiencyFeasible`,
  `LinearEfficiencyInstance.toScaledInstance`, and
  `isLinearEfficiencyFeasible_iff_isFeasibleSchedule_toScaledInstance`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_03039

open scoped Function

private lemma mul_sub_le_setIntegral_Ico_aux {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : MeasureTheory.IntegrableOn f (Set.Ico a b)) (hlo : ∀ t ∈ Set.Ico a b, c ≤ f t) :
    c * (b - a) ≤ ∫ t in Set.Ico a b, f t := by
  have hfin : MeasureTheory.volume (Set.Ico a b) ≠ ⊤ := by simp [Real.volume_Ico]
  have hm := MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const hfin (by simp))
    hf measurableSet_Ico hlo
  rwa [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hab, mul_comm] at hm

private lemma setIntegral_Ico_le_mul_sub_aux {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : MeasureTheory.IntegrableOn f (Set.Ico a b)) (hhi : ∀ t ∈ Set.Ico a b, f t ≤ c) :
    (∫ t in Set.Ico a b, f t) ≤ c * (b - a) := by
  have hfin : MeasureTheory.volume (Set.Ico a b) ≠ ⊤ := by simp [Real.volume_Ico]
  have hm := MeasureTheory.setIntegral_mono_on hf (MeasureTheory.integrableOn_const hfin (by simp))
    measurableSet_Ico hhi
  rwa [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hab, mul_comm] at hm

private lemma biUnion_Ico_fin_aux {m : ℕ} (u : Fin (m + 1) → ℝ) (hu : Monotone u) :
    ∀ d : ℕ, (hd : d ≤ m) →
      (⋃ (r : Fin m) (_ : r.1 < d), Set.Ico (u ⟨r.1, by omega⟩) (u ⟨r.1 + 1, by omega⟩)) =
        Set.Ico (u ⟨0, by omega⟩) (u ⟨d, by omega⟩)
  | 0, _ => by simp
  | d + 1, hd => by
    ext t; simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨r, hr, ht⟩ ↦ ?_, fun ⟨ht₀, htd⟩ ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
      · have hmem : t ∈ Set.Ico (u ⟨0, by omega⟩) (u ⟨d, by omega⟩) := by
          rw [← biUnion_Ico_fin_aux u hu d (by omega)]; exact Set.mem_iUnion₂.mpr ⟨r, hlt, ht⟩
        exact ⟨hmem.1, hmem.2.trans_le (hu (by change d ≤ d + 1; omega))⟩
      · have hfin : (⟨r.1 + 1, by omega⟩ : Fin (m + 1)) = ⟨d + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        exact ⟨(hu (by change 0 ≤ r.1; omega)).trans ht.1, hfin ▸ ht.2⟩
    · by_cases hmid : t < u ⟨d, by omega⟩
      · have hmem : t ∈ Set.Ico (u ⟨0, by omega⟩) (u ⟨d, by omega⟩) := ⟨ht₀, hmid⟩
        rw [← biUnion_Ico_fin_aux u hu d (by omega)] at hmem
        rcases Set.mem_iUnion₂.mp hmem with ⟨r, hr, htr⟩; exact ⟨r, Nat.lt_succ_of_lt hr, htr⟩
      · exact ⟨⟨d, by omega⟩, Nat.lt_succ_self d, ⟨not_lt.mp hmid, htd⟩⟩

private lemma integrable_indicator_Ico_const_aux (a b c : ℝ) :
    MeasureTheory.Integrable (Set.indicator (Set.Ico a b) (fun _ ↦ c)) :=
  (MeasureTheory.integrable_indicator_iff measurableSet_Ico).mpr <|
    MeasureTheory.integrableOn_const (by simp [Real.volume_Ico]) (by simp)

private lemma integral_two_Ico_const (a b : ℝ) :
    (∫ t, (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ a) t +
      Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ ↦ b) t)) = a + b := by
  rw [MeasureTheory.integral_add (integrable_indicator_Ico_const_aux 0 1 a)
    (integrable_indicator_Ico_const_aux 1 2 b),
    MeasureTheory.integral_indicator_const a measurableSet_Ico,
    MeasureTheory.integral_indicator_const b measurableSet_Ico, smul_eq_mul, smul_eq_mul,
    Real.volume_real_Ico_of_le (by norm_num), Real.volume_real_Ico_of_le (by norm_num)]
  ring

private lemma eventTime_congr {n k : ℕ} (cost : StepwiseCostParams n k)
    {S₁ S₂ : ContinuousSchedule n} (hs : S₁.startTime = S₂.startTime)
    (hc : S₁.completionTime = S₂.completionTime) (ev : Event n k) :
    eventTime cost S₁ ev = eventTime cost S₂ ev := by
  cases ev <;> simp only [eventTime_start, eventTime_completion, eventTime_jump, hs, hc]

private lemma eventAtPos_time_mono {n k : ℕ} {cost : StepwiseCostParams n k}
    {ord : EventOrder n k} {S : ContinuousSchedule n} (hord : FollowsEventOrder cost ord S)
    {a b : Fin (2 * n + n * (k - 1))} (hab : a ≤ b) :
    eventTime cost S (eventAtPos ord a) ≤ eventTime cost S (eventAtPos ord b) :=
  hord.eventAtPos_mono hab

/-! ### Linear Event-Time Objectives -/

/-- Weighted completion-time objective `\sum_j w_j C_j` of a continuous schedule `S`. -/
def weightedCompletionObj {n : ℕ} (w : Fin n → ℝ) (S : ContinuousSchedule n) : ℝ :=
  ∑ j : Fin n, w j * S.completionTime j
theorem weightedCompletionObj_def {n : ℕ} (w : Fin n → ℝ) (S : ContinuousSchedule n) :
    weightedCompletionObj w S = ∑ j : Fin n, w j * S.completionTime j := by rfl
@[simp] theorem weightedCompletionObj_mk {n : ℕ} (w s c : Fin n → ℝ) (p : Fin n → ℝ → ℝ) :
    weightedCompletionObj w ⟨s, c, p⟩ = ∑ j, w j * c j := by rfl

/-- Under nonnegative weights, pointwise earlier completion times yield lower or equal
`weightedCompletionObj`. -/
theorem weightedCompletionObj_mono {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    {S₁ S₂ : ContinuousSchedule n} (hc : ∀ j, S₁.completionTime j ≤ S₂.completionTime j) :
    weightedCompletionObj w S₁ ≤ weightedCompletionObj w S₂ :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hc j) (hw j)

/-- A priori lower and upper bounds on `weightedCompletionObj` for any feasible schedule on a
well-formed instance under nonnegative job weights. -/
theorem weightedCompletionObj_bounds_of_isWellFormed {n : ℕ} {inst : GCECSPInstance n}
    {S : ContinuousSchedule n} {w : Fin n → ℝ} (hwf : IsWellFormed inst)
    (hfeas : IsFeasibleSchedule inst S) (hw : ∀ j, 0 ≤ w j) :
    (∑ j, w j * (inst.releaseTime j + inst.energyReq j / inst.upperRate j)) ≤
        weightedCompletionObj w S ∧
      weightedCompletionObj w S ≤ ∑ j, w j * inst.deadline j := by
  rw [weightedCompletionObj_def]
  refine ⟨Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw j),
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hfeas.completion_le_deadline j) (hw j)⟩
  linarith [hfeas.release_le_start j,
    hfeas.div_upperRate_le_completion_sub_start (hwf.upperRate_pos j)]

/-- Piecewise-constant dominance for `weightedCompletionObj`. -/
theorem exists_constantOnResourceIntervals_weightedCompletion {n k : ℕ}
    (inst : GCECSPInstance n) (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (w : Fin n → ℝ) (S : ContinuousSchedule n) (W : ℝ)
    (hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S)
    (hobj : weightedCompletionObj w S = W) :
    ∃ S' : ContinuousSchedule n, IsFeasibleSchedule inst S' ∧ FollowsEventOrder cost ord S' ∧
      weightedCompletionObj w S' = W ∧ IsConstantOnResourceIntervals ord S' ∧
      S'.startTime = S.startTime ∧ S'.completionTime = S.completionTime :=
  exists_constantOnResourceIntervals_schedule inst cost ord
    (fun _ c ↦ ∑ j, w j * c j) S W hfeas hord hobj

/-- Total processing-time objective `\sum_j (C_j - S_j)` of a continuous schedule `S`. -/
def totalProcessingTimeObj {n : ℕ} (S : ContinuousSchedule n) : ℝ :=
  ∑ j : Fin n, (S.completionTime j - S.startTime j)
theorem totalProcessingTimeObj_def {n : ℕ} (S : ContinuousSchedule n) :
    totalProcessingTimeObj S = ∑ j : Fin n, (S.completionTime j - S.startTime j) := by rfl
@[simp] theorem totalProcessingTimeObj_mk {n : ℕ} (s c : Fin n → ℝ) (p : Fin n → ℝ → ℝ) :
    totalProcessingTimeObj ⟨s, c, p⟩ = ∑ j, (c j - s j) := by rfl

/-- Lower bound `\sum_j E_j / P_j^+ ≤ totalProcessingTimeObj S` for feasible schedules with
positive upper rate bounds. -/
theorem sum_div_upperRate_le_totalProcessingTimeObj {n : ℕ} {inst : GCECSPInstance n}
    {S : ContinuousSchedule n} (hfeas : IsFeasibleSchedule inst S)
    (hu : ∀ j, 0 < inst.upperRate j) :
    (∑ j, inst.energyReq j / inst.upperRate j) ≤ totalProcessingTimeObj S :=
  Finset.sum_le_sum fun j _ ↦ hfeas.div_upperRate_le_completion_sub_start (hu j)

/-- Upper bound `totalProcessingTimeObj S ≤ \sum_j E_j / P_j^-` for feasible schedules with
positive lower rate bounds. -/
theorem totalProcessingTimeObj_le_sum_div_lowerRate {n : ℕ} {inst : GCECSPInstance n}
    {S : ContinuousSchedule n} (hfeas : IsFeasibleSchedule inst S)
    (hl : ∀ j, 0 < inst.lowerRate j) :
    totalProcessingTimeObj S ≤ ∑ j, inst.energyReq j / inst.lowerRate j :=
  Finset.sum_le_sum fun j _ ↦ hfeas.completion_sub_start_le_div_lowerRate (hl j)

/-- Two-sided processing-window duration bounds
`\sum_j E_j / P_j^+ ≤ totalProcessingTimeObj S ≤ \sum_j E_j / P_j^-` for any feasible schedule on
a well-formed GCECSP instance. -/
theorem totalProcessingTimeObj_bounds_of_isWellFormed {n : ℕ} {inst : GCECSPInstance n}
    {S : ContinuousSchedule n} (hwf : IsWellFormed inst) (hfeas : IsFeasibleSchedule inst S) :
    (∑ j, inst.energyReq j / inst.upperRate j) ≤ totalProcessingTimeObj S ∧
      totalProcessingTimeObj S ≤ ∑ j, inst.energyReq j / inst.lowerRate j :=
  ⟨sum_div_upperRate_le_totalProcessingTimeObj hfeas hwf.upperRate_pos,
    totalProcessingTimeObj_le_sum_div_lowerRate hfeas hwf.lowerRate_pos⟩

/-- Piecewise-constant dominance for `totalProcessingTimeObj`. -/
theorem exists_constantOnResourceIntervals_totalProcessingTime {n k : ℕ}
    (inst : GCECSPInstance n) (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (S : ContinuousSchedule n) (W : ℝ)
    (hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S)
    (hobj : totalProcessingTimeObj S = W) :
    ∃ S' : ContinuousSchedule n, IsFeasibleSchedule inst S' ∧ FollowsEventOrder cost ord S' ∧
      totalProcessingTimeObj S' = W ∧ IsConstantOnResourceIntervals ord S' ∧
      S'.startTime = S.startTime ∧ S'.completionTime = S.completionTime :=
  exists_constantOnResourceIntervals_schedule inst cost ord
    (fun s c ↦ ∑ j, (c j - s j)) S W hfeas hord hobj

/-! ### Minmax Objectives and Linear Epigraph Reformulations -/

/-- Makespan `\max_j C_j` of a continuous schedule for `n` jobs (`n ≠ 0`). -/
def makespan {n : ℕ} [NeZero n] (S : ContinuousSchedule n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty S.completionTime
theorem makespan_def {n : ℕ} [NeZero n] (S : ContinuousSchedule n) :
    makespan S = Finset.univ.sup' Finset.univ_nonempty S.completionTime := by rfl
@[simp] theorem makespan_mk {n : ℕ} [NeZero n] (s c : Fin n → ℝ) (p : Fin n → ℝ → ℝ) :
    makespan ⟨s, c, p⟩ = Finset.univ.sup' Finset.univ_nonempty c := by rfl
/-- Every job's completion time is bounded above by `makespan S`. -/
theorem completionTime_le_makespan {n : ℕ} [NeZero n] (S : ContinuousSchedule n) (j : Fin n) :
    S.completionTime j ≤ makespan S := Finset.le_sup' S.completionTime (Finset.mem_univ j)
/-- `makespan S ≤ w` iff every job completes at or before `w`. -/
theorem makespan_le_iff {n : ℕ} [NeZero n] {S : ContinuousSchedule n} {w : ℝ} :
    makespan S ≤ w ↔ ∀ j : Fin n, S.completionTime j ≤ w := by simp [makespan_def]
/-- For `n ≠ 0`, at least one job attains `makespan S`. -/
theorem exists_completionTime_eq_makespan {n : ℕ} [NeZero n] (S : ContinuousSchedule n) :
    ∃ j : Fin n, S.completionTime j = makespan S := by
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty S.completionTime with ⟨j, _, hj⟩
  exact ⟨j, hj.symm⟩

/-- Maximum lateness `\max_j (C_j - d_j)` of a continuous schedule for `n` jobs (`n ≠ 0`) with
respect to due dates `dueDate`. -/
def maxLateness {n : ℕ} [NeZero n] (dueDate : Fin n → ℝ) (S : ContinuousSchedule n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ S.completionTime j - dueDate j)
theorem maxLateness_def {n : ℕ} [NeZero n] (dueDate : Fin n → ℝ) (S : ContinuousSchedule n) :
    maxLateness dueDate S =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ S.completionTime j - dueDate j) := by rfl
@[simp] theorem maxLateness_mk {n : ℕ} [NeZero n] (dueDate s c : Fin n → ℝ) (p : Fin n → ℝ → ℝ) :
    maxLateness dueDate ⟨s, c, p⟩ =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ c j - dueDate j) := by rfl
/-- Every job's lateness `C_j - d_j` is bounded above by `maxLateness dueDate S`. -/
theorem lateness_le_maxLateness {n : ℕ} [NeZero n] (dueDate : Fin n → ℝ)
    (S : ContinuousSchedule n) (j : Fin n) :
    S.completionTime j - dueDate j ≤ maxLateness dueDate S :=
  Finset.le_sup' (fun i ↦ S.completionTime i - dueDate i) (Finset.mem_univ j)
/-- `maxLateness dueDate S ≤ w` iff every job's lateness is at most `w`. -/
theorem maxLateness_le_iff {n : ℕ} [NeZero n] {dueDate : Fin n → ℝ} {S : ContinuousSchedule n}
    {w : ℝ} : maxLateness dueDate S ≤ w ↔ ∀ j : Fin n, S.completionTime j - dueDate j ≤ w := by
  simp [maxLateness_def]
/-- For `n ≠ 0`, at least one job attains `maxLateness dueDate S`. -/
theorem exists_lateness_eq_maxLateness {n : ℕ} [NeZero n] (dueDate : Fin n → ℝ)
    (S : ContinuousSchedule n) :
    ∃ j : Fin n, S.completionTime j - dueDate j = maxLateness dueDate S := by
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j ↦ S.completionTime j - dueDate j) with ⟨j, _, hj⟩
  exact ⟨j, hj.symm⟩
/-- With zero due dates, `maxLateness` reduces to `makespan`. -/
theorem maxLateness_zero {n : ℕ} [NeZero n] (S : ContinuousSchedule n) :
    maxLateness 0 S = makespan S := by simp [maxLateness_def, makespan_def]

/-- Linear epigraph constraint `\forall j, C_j ≤ w` for makespan minimization. -/
def IsMakespanEpigraph {n : ℕ} (S : ContinuousSchedule n) (w : ℝ) : Prop :=
  ∀ j : Fin n, S.completionTime j ≤ w
theorem isMakespanEpigraph_def {n : ℕ} (S : ContinuousSchedule n) (w : ℝ) :
    IsMakespanEpigraph S w = (∀ j : Fin n, S.completionTime j ≤ w) := by rfl
@[simp, grind =] theorem isMakespanEpigraph_iff {n : ℕ} {S : ContinuousSchedule n} {w : ℝ} :
    IsMakespanEpigraph S w ↔ ∀ j : Fin n, S.completionTime j ≤ w := Iff.rfl
theorem IsMakespanEpigraph.completionTime_le {n : ℕ} {S : ContinuousSchedule n} {w : ℝ}
    (h : IsMakespanEpigraph S w) (j : Fin n) : S.completionTime j ≤ w := h j
/-- Exact equivalence between `IsMakespanEpigraph S w` and `makespan S ≤ w`. -/
theorem isMakespanEpigraph_iff_makespan_le {n : ℕ} [NeZero n] {S : ContinuousSchedule n} {w : ℝ} :
    IsMakespanEpigraph S w ↔ makespan S ≤ w := makespan_le_iff.symm
/-- Minimizing `w` subject to `IsMakespanEpigraph S w` attains its minimum at `makespan S`. -/
theorem isLeast_makespanEpigraph {n : ℕ} [NeZero n] (S : ContinuousSchedule n) :
    IsLeast {w : ℝ | IsMakespanEpigraph S w} (makespan S) :=
  ⟨isMakespanEpigraph_iff_makespan_le.mpr le_rfl,
    fun _ hw ↦ isMakespanEpigraph_iff_makespan_le.mp hw⟩

/-- Linear epigraph constraint `\forall j, C_j - d_j ≤ w` for maximum-lateness minimization. -/
def IsMaxLatenessEpigraph {n : ℕ} (dueDate : Fin n → ℝ) (S : ContinuousSchedule n) (w : ℝ) : Prop :=
  ∀ j : Fin n, S.completionTime j - dueDate j ≤ w
theorem isMaxLatenessEpigraph_def {n : ℕ} (dueDate : Fin n → ℝ) (S : ContinuousSchedule n)
    (w : ℝ) :
    IsMaxLatenessEpigraph dueDate S w = (∀ j : Fin n, S.completionTime j - dueDate j ≤ w) := by rfl
@[simp, grind =] theorem isMaxLatenessEpigraph_iff {n : ℕ} {dueDate : Fin n → ℝ}
    {S : ContinuousSchedule n} {w : ℝ} :
    IsMaxLatenessEpigraph dueDate S w ↔ ∀ j : Fin n, S.completionTime j - dueDate j ≤ w := Iff.rfl
theorem IsMaxLatenessEpigraph.lateness_le {n : ℕ} {dueDate : Fin n → ℝ} {S : ContinuousSchedule n}
    {w : ℝ} (h : IsMaxLatenessEpigraph dueDate S w) (j : Fin n) :
    S.completionTime j - dueDate j ≤ w := h j
/-- Exact equivalence between `IsMaxLatenessEpigraph dueDate S w` and
`maxLateness dueDate S ≤ w`. -/
theorem isMaxLatenessEpigraph_iff_maxLateness_le {n : ℕ} [NeZero n] {dueDate : Fin n → ℝ}
    {S : ContinuousSchedule n} {w : ℝ} :
    IsMaxLatenessEpigraph dueDate S w ↔ maxLateness dueDate S ≤ w := maxLateness_le_iff.symm
/-- Minimizing `w` subject to `IsMaxLatenessEpigraph dueDate S w` attains
`maxLateness dueDate S`. -/
theorem isLeast_maxLatenessEpigraph {n : ℕ} [NeZero n] (dueDate : Fin n → ℝ)
    (S : ContinuousSchedule n) :
    IsLeast {w : ℝ | IsMaxLatenessEpigraph dueDate S w} (maxLateness dueDate S) :=
  ⟨isMaxLatenessEpigraph_iff_maxLateness_le.mpr le_rfl,
    fun _ hw ↦ isMaxLatenessEpigraph_iff_maxLateness_le.mp hw⟩

/-- Piecewise-constant dominance for `makespan`. -/
theorem exists_constantOnResourceIntervals_makespan {n k : ℕ} [NeZero n]
    (inst : GCECSPInstance n) (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (S : ContinuousSchedule n) (W : ℝ)
    (hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S)
    (hobj : makespan S = W) :
    ∃ S' : ContinuousSchedule n, IsFeasibleSchedule inst S' ∧ FollowsEventOrder cost ord S' ∧
      makespan S' = W ∧ IsConstantOnResourceIntervals ord S' ∧
      S'.startTime = S.startTime ∧ S'.completionTime = S.completionTime :=
  exists_constantOnResourceIntervals_schedule inst cost ord
    (fun _ c ↦ Finset.univ.sup' Finset.univ_nonempty c) S W hfeas hord hobj

/-- Piecewise-constant dominance for `maxLateness`. -/
theorem exists_constantOnResourceIntervals_maxLateness {n k : ℕ} [NeZero n]
    (inst : GCECSPInstance n) (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (dueDate : Fin n → ℝ) (S : ContinuousSchedule n) (W : ℝ)
    (hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S)
    (hobj : maxLateness dueDate S = W) :
    ∃ S' : ContinuousSchedule n, IsFeasibleSchedule inst S' ∧ FollowsEventOrder cost ord S' ∧
      maxLateness dueDate S' = W ∧ IsConstantOnResourceIntervals ord S' ∧
      S'.startTime = S.startTime ∧ S'.completionTime = S.completionTime :=
  exists_constantOnResourceIntervals_schedule inst cost ord
    (fun _ c ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ c j - dueDate j)) S W hfeas hord hobj

/-! ### Weighted Number of Tardy Jobs via Two-Piece Step-Wise Costs -/

/-- Weighted tardy-job objective `\sum_j w_j U_j`, where `U_j = 0` if `C_j ≤ d_j` and `U_j = 1`
otherwise. -/
noncomputable def weightedTardyObj {n : ℕ} (w dueDate : Fin n → ℝ) (S : ContinuousSchedule n) : ℝ :=
  ∑ j : Fin n, if S.completionTime j ≤ dueDate j then 0 else w j
theorem weightedTardyObj_def {n : ℕ} (w dueDate : Fin n → ℝ) (S : ContinuousSchedule n) :
    weightedTardyObj w dueDate S =
      ∑ j : Fin n, if S.completionTime j ≤ dueDate j then 0 else w j := by rfl
@[simp] theorem weightedTardyObj_mk {n : ℕ} (w dueDate s c : Fin n → ℝ) (p : Fin n → ℝ → ℝ) :
    weightedTardyObj w dueDate ⟨s, c, p⟩ = ∑ j, if c j ≤ dueDate j then 0 else w j := by rfl

/-- Two-piece step-wise cost parameters (`k = 2`) encoding weighted tardiness with single jump
point `d_j`, base cost `0`, and tardiness penalty `w_j`. -/
def tardyStepwiseCost {n : ℕ} (w dueDate : Fin n → ℝ) : StepwiseCostParams n 2 where
  jumpPoint j _ := dueDate j
  weight j l := if l.1 = 0 then 0 else w j
@[simp] theorem tardyStepwiseCost_jumpPoint {n : ℕ} (w dueDate : Fin n → ℝ) (j : Fin n)
    (m : Fin 1) : (tardyStepwiseCost w dueDate).jumpPoint j m = dueDate j := by rfl
@[simp] theorem tardyStepwiseCost_weight_zero {n : ℕ} (w dueDate : Fin n → ℝ) (j : Fin n) :
    (tardyStepwiseCost w dueDate).weight j 0 = 0 := by rfl
@[simp] theorem tardyStepwiseCost_weight_one {n : ℕ} (w dueDate : Fin n → ℝ) (j : Fin n) :
    (tardyStepwiseCost w dueDate).weight j 1 = w j := by rfl

/-- `tardyStepwiseCost w dueDate` satisfies `IsWellFormedCost` whenever weights are nonnegative and
each due date lies strictly inside `(r_j + E_j / P_j^+, \bar{d}_j)`. -/
theorem isWellFormedCost_tardyStepwiseCost {n : ℕ} {inst : GCECSPInstance n}
    {w dueDate : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hd : ∀ j, inst.releaseTime j + inst.energyReq j / inst.upperRate j < dueDate j ∧
      dueDate j < inst.deadline j) :
    IsWellFormedCost inst (tardyStepwiseCost w dueDate) := by
  rw [isWellFormedCost_iff]
  refine ⟨by omega, fun j l ↦ ?_, fun _ a b hab ↦ by omega, fun j _ ↦ hd j⟩
  fin_cases l <;> simp [hw j]

/-- Per-job identity reducing tardiness indicator cost to `jobStepCost` of `tardyStepwiseCost`. -/
theorem jobStepCost_tardyStepwiseCost_eq {n : ℕ} (w dueDate : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    jobStepCost (tardyStepwiseCost w dueDate) j t = if t ≤ dueDate j then 0 else w j := by
  rw [jobStepCost_eq_weight_zero_add (tardyStepwiseCost w dueDate) (by omega) j t]
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h1 : (⟨(0 : Fin (2 - 1)).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
  rw [h0, tardyStepwiseCost_weight_zero, zero_add, Fin.sum_univ_one, h1,
    tardyStepwiseCost_jumpPoint, tardyStepwiseCost_weight_one]
  split_ifs with hlt hle <;> first | rfl | linarith

/-- Exact reduction of `weightedTardyObj` to `totalStepCost` under `tardyStepwiseCost`. -/
theorem totalStepCost_tardyStepwiseCost_eq {n : ℕ} (w dueDate : Fin n → ℝ)
    (S : ContinuousSchedule n) :
    totalStepCost (tardyStepwiseCost w dueDate) S = weightedTardyObj w dueDate S := by
  rw [totalStepCost_def, weightedTardyObj_def]
  exact Finset.sum_congr rfl fun j _ ↦
    jobStepCost_tardyStepwiseCost_eq w dueDate j (S.completionTime j)

/-- Order-determined evaluation of `weightedTardyObj` from an `EventOrder n 2`. -/
theorem weightedTardyObj_eq_of_followsEventOrder {n : ℕ} {w dueDate : Fin n → ℝ}
    {ord : EventOrder n 2} {S : ContinuousSchedule n}
    (hord : FollowsEventOrder (tardyStepwiseCost w dueDate) ord S)
    (hstrict : StrictlyFollowsJumps (tardyStepwiseCost w dueDate) ord S) :
    weightedTardyObj w dueDate S = ∑ j : Fin n,
      if posOf ord (.jump j 0) < posOf ord (.completion j) then w j else 0 := by
  rw [← totalStepCost_tardyStepwiseCost_eq, totalStepCost_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [jobStepCost_eq_of_followsEventOrder (by omega) hord hstrict j]
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  rw [h0, tardyStepwiseCost_weight_zero, zero_add, Fin.sum_univ_one]; rfl

/-- Piecewise-constant dominance for `weightedTardyObj`. -/
theorem exists_constantOnResourceIntervals_weightedTardy {n k : ℕ}
    (inst : GCECSPInstance n) (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (w dueDate : Fin n → ℝ) (S : ContinuousSchedule n) (W : ℝ)
    (hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S)
    (hobj : weightedTardyObj w dueDate S = W) :
    ∃ S' : ContinuousSchedule n, IsFeasibleSchedule inst S' ∧ FollowsEventOrder cost ord S' ∧
      weightedTardyObj w dueDate S' = W ∧ IsConstantOnResourceIntervals ord S' ∧
      S'.startTime = S.startTime ∧ S'.completionTime = S.completionTime :=
  exists_constantOnResourceIntervals_schedule inst cost ord
    (fun _ c ↦ ∑ j, if c j ≤ dueDate j then 0 else w j) S W hfeas hord hobj

/-! ### Linear Efficiency Conversion and Total Resource Consumption -/

/-- GCECSP variant in which each job `j` converts raw resource consumption `p_j(t)` into effective
requirement progress at linear rate `efficiency j * p_j(t)`. -/
@[ext]
structure LinearEfficiencyInstance (n : ℕ) where
  /-- Underlying GCECSP parameters giving capacity, effective energy requirement, time windows,
  and bounds on raw resource consumption rate. -/
  base : GCECSPInstance n
  /-- Linear conversion efficiency `\eta_j` of job `j`. -/
  efficiency : Fin n → ℝ

/-- Feasibility of a continuous schedule `S` for a `LinearEfficiencyInstance`: effective progress
`\int \eta_j p_j(t) dt = E_j` meets requirement while raw rates satisfy `P_j^- ≤ p_j(t) ≤ P_j^+`
and `\sum_j p_j(t) ≤ P`. -/
def IsLinearEfficiencyFeasible {n : ℕ} (einst : LinearEfficiencyInstance n)
    (S : ContinuousSchedule n) : Prop :=
  (∀ j, S.startTime j ≤ S.completionTime j) ∧ (∀ j, MeasureTheory.Integrable (S.profile j)) ∧
  (∀ j, (∫ t, einst.efficiency j * S.profile j t) = einst.base.energyReq j) ∧
  (∀ j, einst.base.releaseTime j ≤ S.startTime j) ∧
  (∀ j, S.completionTime j ≤ einst.base.deadline j) ∧
  (∀ j t, (t < S.startTime j ∨ S.completionTime j ≤ t) → S.profile j t = 0) ∧
  (∀ j t, t ∈ Set.Ico (S.startTime j) (S.completionTime j) →
    einst.base.lowerRate j ≤ S.profile j t ∧ S.profile j t ≤ einst.base.upperRate j) ∧
  (∀ t, (∑ j, S.profile j t) ≤ einst.base.capacity)
theorem isLinearEfficiencyFeasible_def {n : ℕ} (einst : LinearEfficiencyInstance n)
    (S : ContinuousSchedule n) : IsLinearEfficiencyFeasible einst S =
      ((∀ j, S.startTime j ≤ S.completionTime j) ∧ (∀ j, MeasureTheory.Integrable (S.profile j)) ∧
      (∀ j, (∫ t, einst.efficiency j * S.profile j t) = einst.base.energyReq j) ∧
      (∀ j, einst.base.releaseTime j ≤ S.startTime j) ∧
      (∀ j, S.completionTime j ≤ einst.base.deadline j) ∧
      (∀ j t, (t < S.startTime j ∨ S.completionTime j ≤ t) → S.profile j t = 0) ∧
      (∀ j t, t ∈ Set.Ico (S.startTime j) (S.completionTime j) →
        einst.base.lowerRate j ≤ S.profile j t ∧ S.profile j t ≤ einst.base.upperRate j) ∧
      (∀ t, (∑ j, S.profile j t) ≤ einst.base.capacity)) := by rfl
@[simp, grind =] theorem isLinearEfficiencyFeasible_iff {n : ℕ}
    {einst : LinearEfficiencyInstance n} {S : ContinuousSchedule n} :
    IsLinearEfficiencyFeasible einst S ↔
      (∀ j, S.startTime j ≤ S.completionTime j) ∧ (∀ j, MeasureTheory.Integrable (S.profile j)) ∧
      (∀ j, (∫ t, einst.efficiency j * S.profile j t) = einst.base.energyReq j) ∧
      (∀ j, einst.base.releaseTime j ≤ S.startTime j) ∧
      (∀ j, S.completionTime j ≤ einst.base.deadline j) ∧
      (∀ j t, (t < S.startTime j ∨ S.completionTime j ≤ t) → S.profile j t = 0) ∧
      (∀ j t, t ∈ Set.Ico (S.startTime j) (S.completionTime j) →
        einst.base.lowerRate j ≤ S.profile j t ∧ S.profile j t ≤ einst.base.upperRate j) ∧
      (∀ t, (∑ j, S.profile j t) ≤ einst.base.capacity) := Iff.rfl

/-- Equivalent standard `GCECSPInstance` obtained by scaling each job's cumulative requirement by
`1 / efficiency j`. -/
noncomputable def LinearEfficiencyInstance.toScaledInstance {n : ℕ}
    (einst : LinearEfficiencyInstance n) : GCECSPInstance n where
  capacity := einst.base.capacity
  energyReq j := einst.base.energyReq j / einst.efficiency j
  releaseTime := einst.base.releaseTime
  deadline := einst.base.deadline
  lowerRate := einst.base.lowerRate
  upperRate := einst.base.upperRate
namespace LinearEfficiencyInstance
@[simp] theorem toScaledInstance_capacity {n : ℕ} (einst : LinearEfficiencyInstance n) :
    einst.toScaledInstance.capacity = einst.base.capacity := by rfl
@[simp] theorem toScaledInstance_energyReq {n : ℕ} (einst : LinearEfficiencyInstance n)
    (j : Fin n) :
    einst.toScaledInstance.energyReq j = einst.base.energyReq j / einst.efficiency j := by rfl
@[simp] theorem toScaledInstance_releaseTime {n : ℕ} (einst : LinearEfficiencyInstance n) :
    einst.toScaledInstance.releaseTime = einst.base.releaseTime := by rfl
@[simp] theorem toScaledInstance_deadline {n : ℕ} (einst : LinearEfficiencyInstance n) :
    einst.toScaledInstance.deadline = einst.base.deadline := by rfl
@[simp] theorem toScaledInstance_lowerRate {n : ℕ} (einst : LinearEfficiencyInstance n) :
    einst.toScaledInstance.lowerRate = einst.base.lowerRate := by rfl
@[simp] theorem toScaledInstance_upperRate {n : ℕ} (einst : LinearEfficiencyInstance n) :
    einst.toScaledInstance.upperRate = einst.base.upperRate := by rfl
end LinearEfficiencyInstance

/-- When all job efficiencies are strictly positive, `IsLinearEfficiencyFeasible einst S` is
equivalent to standard GCECSP feasibility `IsFeasibleSchedule einst.toScaledInstance S`. -/
theorem isLinearEfficiencyFeasible_iff_isFeasibleSchedule_toScaledInstance {n : ℕ}
    {einst : LinearEfficiencyInstance n} (heff : ∀ j, 0 < einst.efficiency j)
    (S : ContinuousSchedule n) :
    IsLinearEfficiencyFeasible einst S ↔ IsFeasibleSchedule einst.toScaledInstance S := by
  rw [isLinearEfficiencyFeasible_iff, isFeasibleSchedule_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left' (forall_congr' fun j ↦ ?_)
  rw [MeasureTheory.integral_const_mul, LinearEfficiencyInstance.toScaledInstance_energyReq,
    eq_div_iff (heff j).ne', mul_comm]

/-- Total raw resource consumed `\sum_j \int p_j(t) dt` across all jobs in a schedule `S`. -/
noncomputable def totalResourceConsumed {n : ℕ} (S : ContinuousSchedule n) : ℝ :=
  ∑ j : Fin n, ∫ t, S.profile j t
theorem totalResourceConsumed_def {n : ℕ} (S : ContinuousSchedule n) :
    totalResourceConsumed S = ∑ j : Fin n, ∫ t, S.profile j t := by rfl
@[simp] theorem totalResourceConsumed_mk {n : ℕ} (s c : Fin n → ℝ) (p : Fin n → ℝ → ℝ) :
    totalResourceConsumed ⟨s, c, p⟩ = ∑ j, ∫ t, p j t := by rfl

/-- Every feasible schedule of `inst` consumes total raw resource `\sum_j E_j`. -/
theorem IsFeasibleSchedule.totalResourceConsumed_eq {n : ℕ} {inst : GCECSPInstance n}
    {S : ContinuousSchedule n} (hfeas : IsFeasibleSchedule inst S) :
    totalResourceConsumed S = ∑ j, inst.energyReq j := by
  rw [totalResourceConsumed_def]; exact Finset.sum_congr rfl fun j _ ↦ hfeas.total_energy j

/-- Under positive linear efficiencies, every feasible schedule of `einst` consumes total raw
resource `\sum_j E_j / \eta_j`. -/
theorem IsLinearEfficiencyFeasible.totalResourceConsumed_eq {n : ℕ}
    {einst : LinearEfficiencyInstance n} {S : ContinuousSchedule n}
    (heff : ∀ j, 0 < einst.efficiency j) (hfeas : IsLinearEfficiencyFeasible einst S) :
    totalResourceConsumed S = ∑ j, einst.base.energyReq j / einst.efficiency j :=
  ((isLinearEfficiencyFeasible_iff_isFeasibleSchedule_toScaledInstance heff S).mp
    hfeas).totalResourceConsumed_eq

/-- Resource-interval averaging preserves `IsLinearEfficiencyFeasible`, event times, `ord`, and
`totalResourceConsumed`. -/
theorem exists_constantOnResourceIntervals_linearEfficiency {n k : ℕ}
    (einst : LinearEfficiencyInstance n) (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (S : ContinuousSchedule n) (heff : ∀ j, 0 < einst.efficiency j)
    (hfeas : IsLinearEfficiencyFeasible einst S) (hord : FollowsEventOrder cost ord S) :
    ∃ S' : ContinuousSchedule n, IsLinearEfficiencyFeasible einst S' ∧
      FollowsEventOrder cost ord S' ∧ IsConstantOnResourceIntervals ord S' ∧
      S'.startTime = S.startTime ∧ S'.completionTime = S.completionTime ∧
      totalResourceConsumed S' = totalResourceConsumed S := by
  have hfeas_scaled :=
    (isLinearEfficiencyFeasible_iff_isFeasibleSchedule_toScaledInstance heff S).mp hfeas
  rcases exists_constantOnResourceIntervals_schedule einst.toScaledInstance cost ord
      (fun _ _ ↦ 0) S 0 hfeas_scaled hord rfl with
    ⟨S', hfeas', hord', _, hconst', hs', hc'⟩
  exact ⟨S', (isLinearEfficiencyFeasible_iff_isFeasibleSchedule_toScaledInstance heff S').mpr
    hfeas', hord', hconst', hs', hc', by
      rw [hfeas'.totalResourceConsumed_eq, hfeas_scaled.totalResourceConsumed_eq]⟩

/-! ### Full-Event-Interval Averaging and Fluctuating Resource Costs -/

section FullEventIntervals
variable {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
  (S : ContinuousSchedule n)

/-- Left endpoint of the `e`-th full consecutive event interval in `ord`. -/
def fullEventIntervalLeft (e : Fin (2 * n + n * (k - 1) - 1)) : ℝ :=
  eventTime cost S (eventAtPos ord ⟨e.1, by omega⟩)
/-- Right endpoint of the `e`-th full consecutive event interval in `ord`. -/
def fullEventIntervalRight (e : Fin (2 * n + n * (k - 1) - 1)) : ℝ :=
  eventTime cost S (eventAtPos ord ⟨e.1 + 1, by omega⟩)
/-- Half-open interval `[t_{I(e)}, t_{I(e+1)})` between consecutive events of any type in `ord`. -/
def fullEventInterval (e : Fin (2 * n + n * (k - 1) - 1)) : Set ℝ :=
  Set.Ico (eventTime cost S (eventAtPos ord ⟨e.1, by omega⟩))
    (eventTime cost S (eventAtPos ord ⟨e.1 + 1, by omega⟩))
theorem fullEventIntervalLeft_def (e : Fin (2 * n + n * (k - 1) - 1)) :
    fullEventIntervalLeft cost ord S e = eventTime cost S (eventAtPos ord ⟨e.1, by omega⟩) := by rfl
theorem fullEventIntervalRight_def (e : Fin (2 * n + n * (k - 1) - 1)) :
    fullEventIntervalRight cost ord S e =
      eventTime cost S (eventAtPos ord ⟨e.1 + 1, by omega⟩) := by rfl
theorem fullEventInterval_def (e : Fin (2 * n + n * (k - 1) - 1)) :
    fullEventInterval cost ord S e =
      Set.Ico (fullEventIntervalLeft cost ord S e) (fullEventIntervalRight cost ord S e) := by rfl
/-- Measurability of every `fullEventInterval`. -/
theorem measurableSet_fullEventInterval (e : Fin (2 * n + n * (k - 1) - 1)) :
    MeasurableSet (fullEventInterval cost ord S e) := measurableSet_Ico

/-- Predicate stating that every job's consumption profile is constant on each full consecutive
event interval `fullEventInterval cost ord S e`. -/
def IsConstantOnFullEventIntervals : Prop :=
  ∀ (j : Fin n) (e : Fin (2 * n + n * (k - 1) - 1)),
    ∃ c : ℝ, ∀ t ∈ fullEventInterval cost ord S e, S.profile j t = c
theorem isConstantOnFullEventIntervals_def : IsConstantOnFullEventIntervals cost ord S =
    (∀ (j : Fin n) (e : Fin (2 * n + n * (k - 1) - 1)),
      ∃ c : ℝ, ∀ t ∈ fullEventInterval cost ord S e, S.profile j t = c) := by rfl
end FullEventIntervals

@[simp, grind =] theorem isConstantOnFullEventIntervals_iff {n k : ℕ}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {S : ContinuousSchedule n} :
    IsConstantOnFullEventIntervals cost ord S ↔
      ∀ (j : Fin n) (e : Fin (2 * n + n * (k - 1) - 1)),
        ∃ c : ℝ, ∀ t ∈ fullEventInterval cost ord S e, S.profile j t = c := Iff.rfl

section FullIntervalOrderProps
variable {n k : ℕ} {cost : StepwiseCostParams n k} {ord : EventOrder n k}
  {S : ContinuousSchedule n}

/-- Transitive reduction of `FollowsEventOrder` along `ord`: all pairwise order constraints reduce
to consecutive-position successor inequalities `t_{I(e)} ≤ t_{I(e+1)}`. -/
theorem followsEventOrder_iff_adjacent :
    FollowsEventOrder cost ord S ↔ ∀ e : Fin (2 * n + n * (k - 1) - 1),
      eventTime cost S (eventAtPos ord ⟨e.1, by omega⟩) ≤
        eventTime cost S (eventAtPos ord ⟨e.1 + 1, by omega⟩) := by
  refine ⟨fun h e ↦ eventAtPos_time_mono h (by change e.1 ≤ e.1 + 1; omega), fun hadj ↦ ?_⟩
  rw [followsEventOrder_iff]
  have hstep : ∀ (a d : ℕ) (hbd : a + d < 2 * n + n * (k - 1)),
      eventTime cost S (eventAtPos ord ⟨a, by omega⟩) ≤
        eventTime cost S (eventAtPos ord ⟨a + d, hbd⟩) := by
    intro a d; induction d with
    | zero => intro _; exact le_rfl
    | succ d ih => intro hbd; exact (ih (by omega)).trans (hadj ⟨a + d, by omega⟩)
  intro u v huv
  have hle := hstep (posOf ord u).1 ((posOf ord v).1 - (posOf ord u).1) (by omega)
  have hu : (⟨(posOf ord u).1, by omega⟩ : Fin (2 * n + n * (k - 1))) = posOf ord u := Fin.ext rfl
  have hv : (⟨(posOf ord u).1 + ((posOf ord v).1 - (posOf ord u).1), by omega⟩ :
      Fin (2 * n + n * (k - 1))) = posOf ord v := Fin.ext (by dsimp only; omega)
  rwa [hu, hv, eventAtPos_posOf, eventAtPos_posOf] at hle

/-- Under `FollowsEventOrder`, `fullEventIntervalLeft ≤ fullEventIntervalRight`. -/
theorem fullEventIntervalLeft_le_right (hord : FollowsEventOrder cost ord S)
    (e : Fin (2 * n + n * (k - 1) - 1)) :
    fullEventIntervalLeft cost ord S e ≤ fullEventIntervalRight cost ord S e :=
  eventAtPos_time_mono hord (by change e.1 ≤ e.1 + 1; omega)

/-- Distinct full event intervals are pairwise disjoint under `FollowsEventOrder`. -/
theorem pairwise_disjoint_fullEventInterval (hord : FollowsEventOrder cost ord S) :
    Pairwise (Disjoint on fullEventInterval cost ord S) := by
  intro e₁ e₂ hne
  change Disjoint (fullEventInterval cost ord S e₁) (fullEventInterval cost ord S e₂)
  rw [Set.disjoint_iff]; intro t ⟨ht₁, ht₂⟩
  rw [fullEventInterval_def, fullEventIntervalLeft_def, fullEventIntervalRight_def,
    Set.mem_Ico] at ht₁ ht₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hm : eventTime cost S (eventAtPos ord ⟨e₁.1 + 1, by omega⟩) ≤
        eventTime cost S (eventAtPos ord ⟨e₂.1, by omega⟩) :=
      eventAtPos_time_mono hord (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    linarith [ht₁.2, ht₂.1, hm]
  · have hm : eventTime cost S (eventAtPos ord ⟨e₂.1 + 1, by omega⟩) ≤
        eventTime cost S (eventAtPos ord ⟨e₁.1, by omega⟩) :=
      eventAtPos_time_mono hord (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    linarith [ht₂.2, ht₁.1, hm]

/-- For `1 ≤ n`, the union of all full event intervals equals the half-open span from the first
event to the last event in `ord`. -/
theorem iUnion_fullEventInterval_eq_Ico (hn : 1 ≤ n) (hord : FollowsEventOrder cost ord S) :
    (⋃ e : Fin (2 * n + n * (k - 1) - 1), fullEventInterval cost ord S e) =
      Set.Ico (eventTime cost S (eventAtPos ord ⟨0, by omega⟩))
        (eventTime cost S (eventAtPos ord ⟨2 * n + n * (k - 1) - 1, by omega⟩)) := by
  let m := 2 * n + n * (k - 1) - 1
  let u : Fin (m + 1) → ℝ := fun a ↦ eventTime cost S (eventAtPos ord ⟨a.1, by omega⟩)
  have hiu := biUnion_Ico_fin_aux u
    (fun a b hab ↦ eventAtPos_time_mono hord (by change a.1 ≤ b.1; exact hab)) m le_rfl
  ext t; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ht ↦ ?_⟩
  · have hmem : t ∈ ⋃ (e' : Fin m) (_ : e'.1 < m),
        Set.Ico (u ⟨e'.1, by omega⟩) (u ⟨e'.1 + 1, by omega⟩) := Set.mem_iUnion₂.mpr ⟨e, e.2, he⟩
    rwa [hiu] at hmem
  · have hmem : t ∈ Set.Ico (u ⟨0, by omega⟩) (u ⟨m, by omega⟩) := ht
    rw [← hiu] at hmem; rcases Set.mem_iUnion₂.mp hmem with ⟨e, _, he⟩; exact ⟨e, he⟩

private lemma active_Ico_subset_iUnion_fullEventInterval (hord : FollowsEventOrder cost ord S)
    (j : Fin n) :
    Set.Ico (S.startTime j) (S.completionTime j) ⊆ ⋃ e, fullEventInterval cost ord S e := by
  have hn : 1 ≤ n := Nat.one_le_of_lt ((Nat.zero_le j.1).trans_lt j.2)
  rw [iUnion_fullEventInterval_eq_Ico hn hord]; intro τ hτ
  have hs : eventTime cost S (eventAtPos ord ⟨0, by omega⟩) ≤ S.startTime j := by
    have hm := eventAtPos_time_mono hord
      (show (⟨0, by omega⟩ : Fin (2 * n + n * (k - 1))) ≤ posOf ord (.start j) from
        Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    rwa [eventAtPos_posOf, eventTime_start] at hm
  have hc : S.completionTime j ≤
      eventTime cost S (eventAtPos ord ⟨2 * n + n * (k - 1) - 1, by omega⟩) := by
    let p_c := posOf ord (.completion j)
    have hm := eventAtPos_time_mono hord
      (show p_c ≤ (⟨2 * n + n * (k - 1) - 1, by omega⟩ : Fin (2 * n + n * (k - 1))) from
        Fin.le_iff_val_le_val.mpr (by dsimp only; have := p_c.2; omega))
    rwa [eventAtPos_posOf, eventTime_completion] at hm
  exact ⟨hs.trans hτ.1, hτ.2.trans_le hc⟩
end FullIntervalOrderProps

private def JobActiveInFullInterval {n k : ℕ} (ord : EventOrder n k) (j : Fin n)
    (e : Fin (2 * n + n * (k - 1) - 1)) : Prop :=
  (posOf ord (.start j)).1 ≤ e.1 ∧ e.1 + 1 ≤ (posOf ord (.completion j)).1

private lemma jobActiveInFullInterval_subset_Ico {n k : ℕ} {cost : StepwiseCostParams n k}
    {ord : EventOrder n k} {S : ContinuousSchedule n} (hord : FollowsEventOrder cost ord S)
    {j : Fin n} {e : Fin (2 * n + n * (k - 1) - 1)} (hact : JobActiveInFullInterval ord j e) :
    fullEventInterval cost ord S e ⊆ Set.Ico (S.startTime j) (S.completionTime j) := by
  intro t ⟨ht₁, ht₂⟩
  have hs : S.startTime j ≤ fullEventIntervalLeft cost ord S e := by
    have hm := eventAtPos_time_mono hord
      (show posOf ord (.start j) ≤ ⟨e.1, by omega⟩ from Fin.le_iff_val_le_val.mpr hact.1)
    rwa [eventAtPos_posOf, eventTime_start, ← fullEventIntervalLeft_def] at hm
  have hc : fullEventIntervalRight cost ord S e ≤ S.completionTime j := by
    have hm := eventAtPos_time_mono hord
      (show (⟨e.1 + 1, by omega⟩ : Fin (2 * n + n * (k - 1))) ≤ posOf ord (.completion j) from
        Fin.le_iff_val_le_val.mpr hact.2)
    rwa [eventAtPos_posOf, eventTime_completion, ← fullEventIntervalRight_def] at hm
  exact ⟨hs.trans ht₁, ht₂.trans_le hc⟩

private lemma disjoint_fullEventInterval_of_not_active {n k : ℕ}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {S : ContinuousSchedule n}
    (hord : FollowsEventOrder cost ord S) {j : Fin n} {e : Fin (2 * n + n * (k - 1) - 1)}
    (hnot : ¬ JobActiveInFullInterval ord j e) :
    Disjoint (fullEventInterval cost ord S e) (Set.Ico (S.startTime j) (S.completionTime j)) := by
  rw [Set.disjoint_iff]; intro t ⟨⟨ht₁, ht₂⟩, ⟨hs, hc⟩⟩
  change ¬ ((posOf ord (.start j)).1 ≤ e.1 ∧ e.1 + 1 ≤ (posOf ord (.completion j)).1) at hnot
  by_cases h1 : (posOf ord (.start j)).1 ≤ e.1
  · have h2 : ¬ (e.1 + 1 ≤ (posOf ord (.completion j)).1) := fun h2 ↦ hnot ⟨h1, h2⟩
    have hm := eventAtPos_time_mono hord
      (show posOf ord (.completion j) ≤ ⟨e.1, by omega⟩ from
        Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    rw [eventAtPos_posOf, eventTime_completion] at hm; linarith
  · have hm := eventAtPos_time_mono hord
      (show (⟨e.1 + 1, by omega⟩ : Fin (2 * n + n * (k - 1))) ≤ posOf ord (.start j) from
        Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    rw [eventAtPos_posOf, eventTime_start] at hm; linarith

private def eventTimeAux {n k : ℕ} (cost : StepwiseCostParams n k) (s c : Fin n → ℝ) :
    Event n k → ℝ
  | .start j => s j | .completion j => c j | .jump j m => cost.jumpPoint j m

private noncomputable def mkFullIntervalScheduleAux {n k : ℕ} (cost : StepwiseCostParams n k)
    (s c : Fin n → ℝ) (ord : EventOrder n k)
    (q : Fin n → Fin (2 * n + n * (k - 1) - 1) → ℝ) : ContinuousSchedule n where
  startTime := s
  completionTime := c
  profile j t := ∑ e : Fin (2 * n + n * (k - 1) - 1),
    Set.indicator
      (Set.Ico (eventTimeAux cost s c (eventAtPos ord ⟨e.1, by omega⟩))
        (eventTimeAux cost s c (eventAtPos ord ⟨e.1 + 1, by omega⟩)))
      (fun _ ↦ q j e / (eventTimeAux cost s c (eventAtPos ord ⟨e.1 + 1, by omega⟩) -
        eventTimeAux cost s c (eventAtPos ord ⟨e.1, by omega⟩))) t

private lemma mkFullIntervalScheduleAux_profile_eq {n k : ℕ} (cost : StepwiseCostParams n k)
    (s c : Fin n → ℝ) (ord : EventOrder n k)
    (q : Fin n → Fin (2 * n + n * (k - 1) - 1) → ℝ) (j : Fin n) (t : ℝ) :
    (mkFullIntervalScheduleAux cost s c ord q).profile j t =
      ∑ e : Fin (2 * n + n * (k - 1) - 1),
        Set.indicator (fullEventInterval cost ord (mkFullIntervalScheduleAux cost s c ord q) e)
          (fun _ ↦ q j e /
            (fullEventIntervalRight cost ord (mkFullIntervalScheduleAux cost s c ord q) e -
              fullEventIntervalLeft cost ord (mkFullIntervalScheduleAux cost s c ord q) e)) t := by
  have haux : ∀ ev, eventTimeAux cost s c ev =
      eventTime cost (mkFullIntervalScheduleAux cost s c ord q) ev := fun ev ↦ by
    cases ev <;> simp [eventTimeAux, mkFullIntervalScheduleAux]
  conv_lhs => dsimp only [mkFullIntervalScheduleAux]
  simp only [haux, fullEventInterval_def, fullEventIntervalLeft_def, fullEventIntervalRight_def]

private lemma mkFullIntervalScheduleAux_profile_of_notMem {n k : ℕ}
    (cost : StepwiseCostParams n k) (s c : Fin n → ℝ) (ord : EventOrder n k)
    (q : Fin n → Fin (2 * n + n * (k - 1) - 1) → ℝ) (j : Fin n) {t : ℝ}
    (ht : ∀ e, t ∉ fullEventInterval cost ord (mkFullIntervalScheduleAux cost s c ord q) e) :
    (mkFullIntervalScheduleAux cost s c ord q).profile j t = 0 := by
  rw [mkFullIntervalScheduleAux_profile_eq]
  exact Finset.sum_eq_zero fun e _ ↦ Set.indicator_of_notMem (ht e) _

private lemma mkFullIntervalScheduleAux_profile_of_mem {n k : ℕ}
    (cost : StepwiseCostParams n k) (s c : Fin n → ℝ) (ord : EventOrder n k)
    (q : Fin n → Fin (2 * n + n * (k - 1) - 1) → ℝ)
    (hord : FollowsEventOrder cost ord (mkFullIntervalScheduleAux cost s c ord q))
    (j : Fin n) {e : Fin (2 * n + n * (k - 1) - 1)} {t : ℝ}
    (ht : t ∈ fullEventInterval cost ord (mkFullIntervalScheduleAux cost s c ord q) e) :
    (mkFullIntervalScheduleAux cost s c ord q).profile j t = q j e /
      (fullEventIntervalRight cost ord (mkFullIntervalScheduleAux cost s c ord q) e -
        fullEventIntervalLeft cost ord (mkFullIntervalScheduleAux cost s c ord q) e) := by
  rw [mkFullIntervalScheduleAux_profile_eq, Finset.sum_eq_single e]
  · exact Set.indicator_of_mem ht _
  · exact fun e' _ hne ↦ Set.indicator_of_notMem
      (Set.disjoint_left.mp (pairwise_disjoint_fullEventInterval hord hne.symm) ht) _
  · exact fun he ↦ absurd (Finset.mem_univ e) he

private lemma integral_unitCost_mul_profile_eq {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {S : ContinuousSchedule n}
    (hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S)
    {j : Fin n} {u : ℝ → ℝ} (c : Fin (2 * n + n * (k - 1) - 1) → ℝ)
    (hc : ∀ e, ∀ t ∈ fullEventInterval cost ord S e, u t = c e) :
    (∫ t, u t * S.profile j t) =
      ∑ e : Fin (2 * n + n * (k - 1) - 1), c e * ∫ t in fullEventInterval cost ord S e,
        S.profile j t := by
  have hpt : (fun t ↦ u t * S.profile j t) = fun t ↦
      ∑ e ∈ Finset.univ, Set.indicator (fullEventInterval cost ord S e)
        (fun τ ↦ c e * S.profile j τ) t := by
    funext t
    by_cases hmem : ∃ e, t ∈ fullEventInterval cost ord S e
    · rcases hmem with ⟨e, he⟩
      rw [Finset.sum_eq_single e]
      · rw [Set.indicator_of_mem he, hc e t he]
      · exact fun e' _ hne ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (pairwise_disjoint_fullEventInterval hord hne.symm) he) _
      · exact fun h ↦ absurd (Finset.mem_univ e) h
    · push Not at hmem
      have hnot : t ∉ Set.Ico (S.startTime j) (S.completionTime j) := fun ht ↦ by
        rcases Set.mem_iUnion.mp (active_Ico_subset_iUnion_fullEventInterval hord j ht) with ⟨e, he⟩
        exact hmem e he
      rw [hfeas.zero_of_notMem_Ico j hnot, mul_zero,
        Finset.sum_eq_zero fun e _ ↦ Set.indicator_of_notMem (hmem e) _]
  have hint : ∀ e ∈ (Finset.univ : Finset (Fin (2 * n + n * (k - 1) - 1))),
      MeasureTheory.Integrable (Set.indicator (fullEventInterval cost ord S e)
        (fun τ ↦ c e * S.profile j τ)) := fun e _ ↦
    (MeasureTheory.integrable_indicator_iff (measurableSet_fullEventInterval cost ord S e)).mpr
      ((hfeas.integrable_profile j).const_mul (c e)).integrableOn
  rw [hpt, MeasureTheory.integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MeasureTheory.integral_indicator (measurableSet_fullEventInterval cost ord S e),
    MeasureTheory.integral_const_mul]

/-- Full-event-interval schedule averaging: for any feasible schedule `S` following `ord`,
averaging each job's profile on every `fullEventInterval cost ord S e` yields a feasible schedule
`S''` following `ord` that is constant on all full event intervals, preserves start and completion
times and per-interval integrals, vanishes outside the union of full event intervals, and has
aggregate rate on each full event interval equal to the interval-averaged aggregate consumption. -/
theorem exists_fullIntervalAveragedSchedule {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {S : ContinuousSchedule n}
    (hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S) :
    ∃ S'' : ContinuousSchedule n, IsFeasibleSchedule inst S'' ∧
      FollowsEventOrder cost ord S'' ∧ IsConstantOnFullEventIntervals cost ord S'' ∧
      S''.startTime = S.startTime ∧ S''.completionTime = S.completionTime ∧
      (∀ (j : Fin n) (e : Fin (2 * n + n * (k - 1) - 1)),
        (∫ t in fullEventInterval cost ord S e, S''.profile j t) =
          ∫ t in fullEventInterval cost ord S e, S.profile j t) ∧
      (∀ t, (∀ e, t ∉ fullEventInterval cost ord S e) → ∀ j, S''.profile j t = 0) ∧
      (∀ e, ∀ t ∈ fullEventInterval cost ord S e,
        (∑ j, S''.profile j t) =
          (∑ j, ∫ τ in fullEventInterval cost ord S e, S.profile j τ) /
            (fullEventIntervalRight cost ord S e - fullEventIntervalLeft cost ord S e)) := by
  let q : Fin n → Fin (2 * n + n * (k - 1) - 1) → ℝ :=
    fun j e ↦ ∫ τ in fullEventInterval cost ord S e, S.profile j τ
  let S'' := mkFullIntervalScheduleAux cost S.startTime S.completionTime ord q
  have hord'' : FollowsEventOrder cost ord S'' := hord.of_eq_times rfl rfl
  have hev : ∀ ev, eventTime cost S'' ev = eventTime cost S ev := eventTime_congr cost rfl rfl
  have hleft : fullEventIntervalLeft cost ord S'' = fullEventIntervalLeft cost ord S := by
    funext e; simp only [fullEventIntervalLeft_def, hev]
  have hright : fullEventIntervalRight cost ord S'' = fullEventIntervalRight cost ord S := by
    funext e; simp only [fullEventIntervalRight_def, hev]
  have hintv : fullEventInterval cost ord S'' = fullEventInterval cost ord S := by
    funext e; simp only [fullEventInterval_def, hleft, hright]
  have hdeg : ∀ j e, fullEventIntervalRight cost ord S'' e ≤
      fullEventIntervalLeft cost ord S'' e → q j e = 0 := by
    intro j e hle; rw [hleft, hright] at hle; dsimp only [q]
    rw [fullEventInterval_def, Set.Ico_eq_empty (not_lt_of_ge hle), MeasureTheory.setIntegral_empty]
  have hsetInt : ∀ j e, (∫ t in fullEventInterval cost ord S e, S''.profile j t) = q j e := by
    intro j e; rw [← hintv]
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_fullEventInterval cost ord S'' e)
        (fun _ ht ↦ mkFullIntervalScheduleAux_profile_of_mem cost S.startTime S.completionTime
          ord q hord'' j ht),
      MeasureTheory.setIntegral_const, smul_eq_mul, fullEventInterval_def,
      Real.volume_real_Ico_of_le (fullEventIntervalLeft_le_right hord'' e)]
    rcases (fullEventIntervalLeft_le_right hord'' e).lt_or_eq with hlt | heq
    · exact mul_div_cancel₀ (q j e) (sub_ne_zero.mpr hlt.ne')
    · rw [heq, sub_self, zero_mul, hdeg j e (le_of_eq heq.symm)]
  have hout0 : ∀ t, (∀ e, t ∉ fullEventInterval cost ord S e) → ∀ j, S''.profile j t = 0 := by
    intro t ht j; rw [← hintv] at ht
    exact mkFullIntervalScheduleAux_profile_of_notMem cost S.startTime S.completionTime ord q j ht
  have hsum_mem : ∀ e, ∀ t ∈ fullEventInterval cost ord S e,
      (∑ j, S''.profile j t) =
        (∑ j, q j e) / (fullEventIntervalRight cost ord S e - fullEventIntervalLeft cost ord S e) :=
    fun e t ht ↦ by
      have ht'' : t ∈ fullEventInterval cost ord S'' e := hintv.symm ▸ ht
      rw [Finset.sum_div, ← hleft, ← hright]
      exact Finset.sum_congr rfl fun j _ ↦
        mkFullIntervalScheduleAux_profile_of_mem cost S.startTime S.completionTime
          ord q hord'' j ht''
  have hint_ind : ∀ j, ∀ e ∈ (Finset.univ : Finset (Fin (2 * n + n * (k - 1) - 1))),
      MeasureTheory.Integrable (Set.indicator (fullEventInterval cost ord S'' e)
        (fun _ ↦ q j e /
          (fullEventIntervalRight cost ord S'' e - fullEventIntervalLeft cost ord S'' e))) :=
    fun _ _ _ ↦ integrable_indicator_Ico_const_aux _ _ _
  have hint_prof : ∀ j, MeasureTheory.Integrable (S''.profile j) := fun j ↦ by
    have heq : S''.profile j = fun t ↦ ∑ e ∈ Finset.univ,
        Set.indicator (fullEventInterval cost ord S'' e)
          (fun _ ↦ q j e /
            (fullEventIntervalRight cost ord S'' e - fullEventIntervalLeft cost ord S'' e)) t :=
      funext fun t ↦ mkFullIntervalScheduleAux_profile_eq cost S.startTime S.completionTime
        ord q j t
    rw [heq]; exact MeasureTheory.integrable_finsetSum Finset.univ (hint_ind j)
  refine ⟨S'', ?_, hord'', fun j e ↦ ⟨q j e /
      (fullEventIntervalRight cost ord S'' e - fullEventIntervalLeft cost ord S'' e),
    fun _ ht ↦ mkFullIntervalScheduleAux_profile_of_mem cost S.startTime S.completionTime
      ord q hord'' j ht⟩, rfl, rfl, hsetInt, hout0, hsum_mem⟩
  rw [isFeasibleSchedule_iff]
  refine ⟨hfeas.start_le_completion, hint_prof, fun j ↦ ?_, hfeas.release_le_start,
    hfeas.completion_le_deadline, fun j t hout ↦ ?_, fun j t ht ↦ ?_, fun t ↦ ?_⟩
  · have hn : 1 ≤ n := Nat.one_le_of_lt ((Nat.zero_le j.1).trans_lt j.2)
    have hsum_q : (∫ t, S''.profile j t) = ∑ e, q j e := by
      have heq : S''.profile j = fun t ↦ ∑ e ∈ Finset.univ,
          Set.indicator (fullEventInterval cost ord S'' e)
            (fun _ ↦ q j e /
              (fullEventIntervalRight cost ord S'' e - fullEventIntervalLeft cost ord S'' e)) t :=
        funext fun t ↦ mkFullIntervalScheduleAux_profile_eq cost S.startTime S.completionTime
          ord q j t
      change (∫ t, S''.profile j t) = _
      rw [heq, MeasureTheory.integral_finsetSum Finset.univ (hint_ind j)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [MeasureTheory.integral_indicator_const _ (measurableSet_fullEventInterval cost ord S'' e),
        smul_eq_mul, fullEventInterval_def, Real.volume_real_Ico]
      rcases le_or_gt (fullEventIntervalRight cost ord S'' e)
          (fullEventIntervalLeft cost ord S'' e) with hle | hlt
      · rw [max_eq_right (sub_nonpos.mpr hle), zero_mul, hdeg j e hle]
      · rw [max_eq_left (sub_pos.mpr hlt).le, mul_div_cancel₀ (q j e) (sub_ne_zero.mpr hlt.ne')]
    have hunion : (∑ e, q j e) = ∫ τ in ⋃ e, fullEventInterval cost ord S e, S.profile j τ :=
      (MeasureTheory.integral_iUnion_fintype (measurableSet_fullEventInterval cost ord S)
        (pairwise_disjoint_fullEventInterval hord)
        fun _ ↦ (hfeas.integrable_profile j).integrableOn).symm
    have hsub := active_Ico_subset_iUnion_fullEventInterval hord j
    rw [hsum_q, hunion, iUnion_fullEventInterval_eq_Ico hn hord]
    rw [iUnion_fullEventInterval_eq_Ico hn hord] at hsub
    let big := Set.Ico (eventTime cost S (eventAtPos ord ⟨0, by omega⟩))
      (eventTime cost S (eventAtPos ord ⟨2 * n + n * (k - 1) - 1, by omega⟩))
    have hbig_compl : (∫ τ in bigᶜ, S.profile j τ) = 0 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico.compl
        fun τ hτ ↦ hfeas.zero_of_notMem_Ico j fun hm ↦ hτ (hsub hm)]; simp
    have hadd := MeasureTheory.integral_add_compl (s := big) measurableSet_Ico
      (hfeas.integrable_profile j)
    rwa [hbig_compl, add_zero, hfeas.total_energy j] at hadd
  · change t < S.startTime j ∨ S.completionTime j ≤ t at hout
    by_cases hmem : ∃ e, t ∈ fullEventInterval cost ord S'' e
    · rcases hmem with ⟨e, he⟩
      have heS : t ∈ fullEventInterval cost ord S e := hintv ▸ he
      have hnot : ¬ JobActiveInFullInterval ord j e := fun hact ↦ by
        have hsub := jobActiveInFullInterval_subset_Ico hord hact heS
        rcases hout with h1 | h2 <;> linarith [hsub.1, hsub.2]
      have hq0 : q j e = 0 := by
        dsimp only [q]
        rw [MeasureTheory.setIntegral_congr_fun (measurableSet_fullEventInterval cost ord S e)
          fun τ hτ ↦ hfeas.zero_of_notMem_Ico j <| Set.disjoint_left.mp
            (disjoint_fullEventInterval_of_not_active hord hnot) hτ]; simp
      rw [mkFullIntervalScheduleAux_profile_of_mem cost S.startTime S.completionTime
        ord q hord'' j he, hq0, zero_div]
    · push Not at hmem
      exact mkFullIntervalScheduleAux_profile_of_notMem cost S.startTime S.completionTime
        ord q j hmem
  · change t ∈ Set.Ico (S.startTime j) (S.completionTime j) at ht
    rcases Set.mem_iUnion.mp (active_Ico_subset_iUnion_fullEventInterval hord j ht) with ⟨e, heS⟩
    have he : t ∈ fullEventInterval cost ord S'' e := hintv.symm ▸ heS
    have hact : JobActiveInFullInterval ord j e := by
      by_contra hnot
      exact Set.disjoint_left.mp (disjoint_fullEventInterval_of_not_active hord hnot) heS ht
    have hsub := jobActiveInFullInterval_subset_Ico hord hact
    have hlo : inst.lowerRate j *
        (fullEventIntervalRight cost ord S e - fullEventIntervalLeft cost ord S e) ≤ q j e :=
      mul_sub_le_setIntegral_Ico_aux (fullEventIntervalLeft_le_right hord e)
        (hfeas.integrable_profile j).integrableOn fun _ hτ ↦ hfeas.lowerRate_le_profile j (hsub hτ)
    have hhi : q j e ≤ inst.upperRate j *
        (fullEventIntervalRight cost ord S e - fullEventIntervalLeft cost ord S e) :=
      setIntegral_Ico_le_mul_sub_aux (fullEventIntervalLeft_le_right hord e)
        (hfeas.integrable_profile j).integrableOn fun _ hτ ↦ hfeas.profile_le_upperRate j (hsub hτ)
    have hpos : 0 < fullEventIntervalRight cost ord S e - fullEventIntervalLeft cost ord S e :=
      sub_pos.mpr (heS.1.trans_lt heS.2)
    rw [mkFullIntervalScheduleAux_profile_of_mem cost S.startTime S.completionTime
      ord q hord'' j he, hleft, hright]
    exact ⟨(le_div_iff₀ hpos).mpr hlo, (div_le_iff₀ hpos).mpr hhi⟩
  · by_cases hmem : ∃ e, t ∈ fullEventInterval cost ord S e
    · rcases hmem with ⟨e, heS⟩
      have hcap : (∑ j, q j e) ≤ inst.capacity *
          (fullEventIntervalRight cost ord S e - fullEventIntervalLeft cost ord S e) := by
        dsimp only [q]
        rw [← MeasureTheory.integral_finsetSum Finset.univ
          fun j _ ↦ (hfeas.integrable_profile j).integrableOn]
        exact setIntegral_Ico_le_mul_sub_aux (fullEventIntervalLeft_le_right hord e)
          (MeasureTheory.integrable_finsetSum Finset.univ
            fun j _ ↦ (hfeas.integrable_profile j).integrableOn)
          fun τ _ ↦ hfeas.sum_profile_le_capacity τ
      rw [hsum_mem e t heS]
      exact (div_le_iff₀ (sub_pos.mpr (heS.1.trans_lt heS.2))).mpr hcap
    · push Not at hmem
      rw [Finset.sum_eq_zero fun j _ ↦ hout0 t hmem j]; exact hfeas.capacity_nonneg

/-- Full-event-interval averaging dominance for fluctuating resource costs: for any feasible
schedule `S` following `ord` and any per-job time-varying unit cost functions `unitCost` that are
constant on each `fullEventInterval cost ord S e`, averaging `S.profile` on every full consecutive
event interval yields a feasible schedule `S''` following `ord`, constant on full event intervals,
with identical start and completion times and identical fluctuating resource cost
`\sum_j \int unitCost_j(t) p_j(t) dt`. -/
theorem exists_constantOnFullEventIntervals_fluctuatingCost {n k : ℕ}
    (inst : GCECSPInstance n) (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (unitCost : Fin n → ℝ → ℝ) (S : ContinuousSchedule n)
    (hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S)
    (hunit : ∀ (j : Fin n) (e : Fin (2 * n + n * (k - 1) - 1)),
      ∃ c : ℝ, ∀ t ∈ fullEventInterval cost ord S e, unitCost j t = c) :
    ∃ S'' : ContinuousSchedule n, IsFeasibleSchedule inst S'' ∧
      FollowsEventOrder cost ord S'' ∧ IsConstantOnFullEventIntervals cost ord S'' ∧
      S''.startTime = S.startTime ∧ S''.completionTime = S.completionTime ∧
      (∑ j, ∫ t, unitCost j t * S''.profile j t) = ∑ j, ∫ t, unitCost j t * S.profile j t := by
  classical
  rcases exists_fullIntervalAveragedSchedule hfeas hord with
    ⟨S'', hfeas'', hord'', hconst'', hs'', hc'', hsetInt, _, _⟩
  have hintv : fullEventInterval cost ord S'' = fullEventInterval cost ord S := by
    funext e; simp only [fullEventInterval_def, fullEventIntervalLeft_def,
      fullEventIntervalRight_def, eventTime_congr cost hs'' hc'']
  refine ⟨S'', hfeas'', hord'', hconst'', hs'', hc'', Finset.sum_congr rfl fun j _ ↦ ?_⟩
  let c : Fin (2 * n + n * (k - 1) - 1) → ℝ := fun e ↦ (hunit j e).choose
  have hcS : ∀ e, ∀ t ∈ fullEventInterval cost ord S e, unitCost j t = c e :=
    fun e ↦ (hunit j e).choose_spec
  have hcS'' : ∀ e, ∀ t ∈ fullEventInterval cost ord S'' e, unitCost j t = c e :=
    fun e t ht ↦ hcS e t (hintv ▸ ht)
  rw [integral_unitCost_mul_profile_eq hfeas'' hord'' c hcS'',
    integral_unitCost_mul_profile_eq hfeas hord c hcS]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [hintv, hsetInt j e]

/-! #### Sharpness Witness: Resource-Interval Averaging Changes Fluctuating Cost -/

private noncomputable def jumpCostCounterInst : GCECSPInstance 1 :=
  ⟨10, fun _ ↦ 4, fun _ ↦ 0, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 5⟩
private noncomputable def jumpCostCounterParams : StepwiseCostParams 1 2 :=
  ⟨fun _ _ ↦ 1, fun _ l ↦ if l.1 = 0 then 0 else 1⟩
private def jumpCostCounterOrder : EventOrder 1 2 where
  toFun e := match e.1 with | 0 => .start 0 | 1 => .jump 0 0 | _ => .completion 0
  invFun | .start _ => 0 | .jump _ _ => 1 | .completion _ => 2
  left_inv e := by fin_cases e <;> rfl
  right_inv ev := by
    rcases ev with j | j | ⟨j, m⟩
    · obtain rfl : j = 0 := Fin.ext (by omega); rfl
    · obtain rfl : j = 0 := Fin.ext (by omega); rfl
    · obtain rfl : j = 0 := Fin.ext (by omega); obtain rfl : m = 0 := Fin.ext (by omega); rfl
private noncomputable def jumpCostCounterSchedule : ContinuousSchedule 1 :=
  ⟨fun _ ↦ 0, fun _ ↦ 2, fun _ t ↦
    Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (3 : ℝ)) t +
      Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ ↦ (1 : ℝ)) t⟩
private noncomputable def jumpCostCounterUnitCost : Fin 1 → ℝ → ℝ :=
  fun _ t ↦ Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) t +
    Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ ↦ (5 : ℝ)) t

/-- Sharpness witness demonstrating why fluctuating resource costs require full consecutive event
intervals rather than resource intervals alone: there exist a strictly well-formed instance,
well-formed cost parameters with a fixed-time event inside `[S_0, C_0)`, an event order `ord`, a
feasible schedule `S` following `ord`, and unit costs `unitCost` constant on every
`fullEventInterval cost ord S e` such that every feasible schedule `S'` with the same start and
completion times that is constant on `resourceInterval ord S'` incurs a strictly larger
fluctuating resource cost. -/
theorem exists_resourceIntervalAveraging_changes_fluctuatingCost :
    ∃ (inst : GCECSPInstance 1) (cost : StepwiseCostParams 1 2) (ord : EventOrder 1 2)
      (unitCost : Fin 1 → ℝ → ℝ) (S : ContinuousSchedule 1),
      IsStrictlyWellFormed inst ∧ IsWellFormedCost inst cost ∧
      IsFeasibleSchedule inst S ∧ FollowsEventOrder cost ord S ∧
      (∀ (j : Fin 1) (e : Fin (2 * 1 + 1 * (2 - 1) - 1)),
        ∃ c : ℝ, ∀ t ∈ fullEventInterval cost ord S e, unitCost j t = c) ∧
      ∀ S' : ContinuousSchedule 1,
        IsFeasibleSchedule inst S' → S'.startTime = S.startTime →
        S'.completionTime = S.completionTime → IsConstantOnResourceIntervals ord S' →
        (∑ j, ∫ t, unitCost j t * S.profile j t) < ∑ j, ∫ t, unitCost j t * S'.profile j t := by
  refine ⟨jumpCostCounterInst, jumpCostCounterParams, jumpCostCounterOrder,
    jumpCostCounterUnitCost, jumpCostCounterSchedule, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isStrictlyWellFormed_iff]
    refine ⟨by norm_num [jumpCostCounterInst], fun j ↦ ?_⟩
    fin_cases j; norm_num [jumpCostCounterInst]
  · rw [isWellFormedCost_iff]
    refine ⟨by omega, fun j l ↦ ?_, fun _ a b hab ↦ by omega,
      fun j m ↦ by fin_cases j; fin_cases m; norm_num [jumpCostCounterInst, jumpCostCounterParams]⟩
    fin_cases j; fin_cases l <;> norm_num [jumpCostCounterParams]
  · rw [isFeasibleSchedule_iff]
    refine ⟨fun _ ↦ by norm_num [jumpCostCounterSchedule],
      fun _ ↦ (integrable_indicator_Ico_const_aux 0 1 3).add
        (integrable_indicator_Ico_const_aux 1 2 1),
      fun _ ↦ by simpa [jumpCostCounterSchedule, jumpCostCounterInst] using
        (integral_two_Ico_const 3 1).trans (by norm_num),
      fun _ ↦ by norm_num [jumpCostCounterInst, jumpCostCounterSchedule],
      fun _ ↦ by norm_num [jumpCostCounterInst, jumpCostCounterSchedule],
      fun _ t hout ↦ ?_, fun _ t ht ↦ ?_, fun t ↦ ?_⟩
    · simp only [jumpCostCounterSchedule, Set.indicator_apply, Set.mem_Ico] at hout ⊢
      split_ifs <;> rcases hout with h | h <;> linarith
    · simp only [jumpCostCounterInst, jumpCostCounterSchedule, Set.mem_Ico,
        Set.indicator_apply] at ht ⊢
      rcases lt_or_ge t 1 with h1 | h1 <;> split_ifs <;>
        first | tauto | exact ⟨by norm_num, by norm_num⟩
    · rw [Fin.sum_univ_one]
      simp only [jumpCostCounterInst, jumpCostCounterSchedule, Set.indicator_apply, Set.mem_Ico]
      split_ifs <;> norm_num
  · rw [followsEventOrder_iff_adjacent]; intro e; fin_cases e
    · rw [eventAtPos_def, eventAtPos_def]
      change eventTime _ _ (.start 0) ≤ eventTime _ _ (.jump 0 0)
      norm_num [jumpCostCounterParams, jumpCostCounterSchedule]
    · rw [eventAtPos_def, eventAtPos_def]
      change eventTime _ _ (.jump 0 0) ≤ eventTime _ _ (.completion 0)
      norm_num [jumpCostCounterParams, jumpCostCounterSchedule]
  · intro j e; fin_cases j; fin_cases e
    · refine ⟨1, fun t ht ↦ ?_⟩
      rw [fullEventInterval_def, fullEventIntervalLeft_def, fullEventIntervalRight_def,
        eventAtPos_def, eventAtPos_def] at ht
      change t ∈ Set.Ico (eventTime _ _ (.start 0)) (eventTime _ _ (.jump 0 0)) at ht
      simp only [eventTime_start, eventTime_jump, jumpCostCounterSchedule,
        jumpCostCounterParams, Set.mem_Ico] at ht
      simp only [jumpCostCounterUnitCost, Set.indicator_apply, Set.mem_Ico]
      split_ifs <;> linarith [ht.1, ht.2]
    · refine ⟨5, fun t ht ↦ ?_⟩
      rw [fullEventInterval_def, fullEventIntervalLeft_def, fullEventIntervalRight_def,
        eventAtPos_def, eventAtPos_def] at ht
      change t ∈ Set.Ico (eventTime _ _ (.jump 0 0)) (eventTime _ _ (.completion 0)) at ht
      simp only [eventTime_jump, eventTime_completion, jumpCostCounterSchedule,
        jumpCostCounterParams, Set.mem_Ico] at ht
      simp only [jumpCostCounterUnitCost, Set.indicator_apply, Set.mem_Ico]
      split_ifs <;> linarith [ht.1, ht.2]
  · intro S' hfeas' hs' hc' hconst'
    have hcost_S : (∑ j : Fin 1, ∫ t, jumpCostCounterUnitCost j t *
        jumpCostCounterSchedule.profile j t) = 8 := by
      rw [Fin.sum_univ_one]
      have hfun : (fun t ↦ jumpCostCounterUnitCost 0 t * jumpCostCounterSchedule.profile 0 t) =
          fun t ↦ Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (3 : ℝ)) t +
            Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ ↦ (5 : ℝ)) t := by
        funext t
        simp only [jumpCostCounterUnitCost, jumpCostCounterSchedule, Set.indicator_apply,
          Set.mem_Ico]
        split_ifs <;> linarith
      rw [hfun, integral_two_Ico_const 3 5]; norm_num
    let peq : Fin (2 * 1) ≃ PlannableEvent 1 :=
      { toFun := fun a ↦ if a.1 = 0 then .start 0 else .completion 0
        invFun := fun | .start _ => 0 | .completion _ => 1
        left_inv := fun a ↦ by fin_cases a <;> rfl
        right_inv := fun u ↦ by
          rcases u with j | j <;> (obtain rfl : j = 0 := Fin.ext (by omega); rfl) }
    have hpord : plannableOrder jumpCostCounterOrder = peq := by
      refine (plannableOrder_unique jumpCostCounterOrder peq fun a b hab ↦ ?_).symm
      fin_cases a <;> fin_cases b
      · exact absurd hab (lt_irrefl _)
      · change posOf jumpCostCounterOrder (.ofPlannable (.start 0)) <
          posOf jumpCostCounterOrder (.ofPlannable (.completion 0))
        rw [Event.ofPlannable_start, Event.ofPlannable_completion, posOf_def, posOf_def]; decide
      · exact absurd hab (by decide)
      · exact absurd hab (lt_irrefl _)
    have hres : resourceInterval jumpCostCounterOrder S' 0 = Set.Ico (0 : ℝ) 2 := by
      rw [resourceInterval_def, resourceIntervalLeft_def, resourceIntervalRight_def, hpord]
      change Set.Ico (plannableTime S' (.start 0)) (plannableTime S' (.completion 0)) = _
      simp [plannableTime_start, plannableTime_completion, hs', hc', jumpCostCounterSchedule]
    rcases hconst'.exists_const 0 0 with ⟨c, hc_val⟩
    rw [hres] at hc_val
    have hc_eq : c = 2 := by
      have hint := hfeas'.setIntegral_Ico_eq_energyReq 0
      rw [congrFun hs' 0, congrFun hc' 0] at hint
      change (∫ t in Set.Ico (0 : ℝ) 2, S'.profile 0 t) = 4 at hint
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico hc_val,
        MeasureTheory.setIntegral_const, smul_eq_mul,
        Real.volume_real_Ico_of_le (by norm_num)] at hint
      linarith
    have hcost_S' : (∑ j : Fin 1, ∫ t, jumpCostCounterUnitCost j t * S'.profile j t) = 12 := by
      rw [Fin.sum_univ_one]
      have hfun : (fun t ↦ jumpCostCounterUnitCost 0 t * S'.profile 0 t) =
          fun t ↦ Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (2 : ℝ)) t +
            Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ ↦ (10 : ℝ)) t := by
        funext t
        by_cases ht01 : t ∈ Set.Ico (0 : ℝ) 1
        · have ht02 : t ∈ Set.Ico (0 : ℝ) 2 := ⟨ht01.1, ht01.2.trans_le (by norm_num)⟩
          have hnot12 : t ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ by linarith [ht01.2, h.1]
          simp [jumpCostCounterUnitCost, ht01, hnot12, hc_val t ht02, hc_eq]
        · by_cases ht12 : t ∈ Set.Ico (1 : ℝ) 2
          · have ht02 : t ∈ Set.Ico (0 : ℝ) 2 := ⟨(by norm_num : (0 : ℝ) ≤ 1).trans ht12.1, ht12.2⟩
            simp [jumpCostCounterUnitCost, ht01, ht12, hc_val t ht02, hc_eq]; norm_num
          · simp [jumpCostCounterUnitCost, ht01, ht12]
      rw [hfun, integral_two_Ico_const 2 10]; norm_num
    rw [hcost_S, hcost_S']; norm_num

end Papers.arxiv_2403_03039
