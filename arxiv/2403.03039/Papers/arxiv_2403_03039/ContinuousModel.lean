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

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuous-Time Model and Piecewise-Constant Dominance for the GCECSP

This module formalizes the continuous-time scheduling model, step-wise completion cost functions,
event-based decomposition, resource-interval averaging theorem, and three-job benchmark instance
for the General Continuous Energy-Constrained Scheduling Problem (GCECSP) from Brouwer, van den
Akker, and Hoogeveen (`arXiv:2403.03039v1`) under standard Lean axioms.

## Main declarations

- `GCECSPInstance`, `IsWellFormed`, `IsStrictlyWellFormed`: problem instances and regularity.
- `ContinuousSchedule`, `IsFeasibleSchedule`: continuous schedules and Lebesgue feasibility.
- `StepwiseCostParams`, `IsWellFormedCost`, `jobStepCost`, `totalStepCost`: step-wise costs.
- `PlannableEvent`, `Event`, `EventOrder`, `plannableOrder`, `FollowsEventOrder`,
  `StrictlyFollowsJumps`: event alphabet, index bijections, and induced plannable order.
- `resourceInterval`, `IsConstantOnResourceIntervals`, `mkPiecewiseConstantSchedule`: resource
  intervals and piecewise-constant schedule constructor with discrete feasibility API.
- `exists_constantOnResourceIntervals_schedule`, `exists_constantOnResourceIntervals_stepCost`:
  dominance of resource-interval-constant schedules.
- `figure1Instance`, `figure1CostParams`, `figure1RampSchedule`, `figure1EventOrder`,
  `exists_constant_schedule_figure1`: concrete three-job benchmark witness.

## Source correspondence

- `gcecsp-paper.tex`, `\label{sec:gcecsp-prob-desc}`:
  `GCECSPInstance`, `ContinuousSchedule`, `IsFeasibleSchedule`,
  `IsFeasibleSchedule.completion_sub_start_le_div_lowerRate`, and
  `IsFeasibleSchedule.div_upperRate_le_completion_sub_start`.
- `gcecsp-paper.tex`, `\label{fig:gcecsp-example-instance}`:
  `figure1Instance`, `figure1CostParams`, `figure1RampSchedule`, `figure1EventOrder`, and
  `exists_constant_schedule_figure1`.
- `gcecsp-paper.tex`, `\label{sec:gcecsp-hybrid-alg}` and
  `\label{sec:gcecsp-sub-model}`: `StepwiseCostParams`, `jobStepCost`, `totalStepCost`,
  `PlannableEvent`, `Event`, `EventOrder`, `plannableOrder`, `resourceInterval`, and
  `mkPiecewiseConstantSchedule`.
- `gcecsp-paper.tex`, `\label{theorem:gcecsp-constant}`:
  `exists_constantOnResourceIntervals_schedule` and `exists_constantOnResourceIntervals_stepCost`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_03039

open scoped Function

private lemma mul_sub_le_setIntegral_Ico {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : MeasureTheory.IntegrableOn f (Set.Ico a b)) (hlo : ∀ t ∈ Set.Ico a b, c ≤ f t) :
    c * (b - a) ≤ ∫ t in Set.Ico a b, f t := by
  have hfin : MeasureTheory.volume (Set.Ico a b) ≠ ⊤ := by simp [Real.volume_Ico]
  have hm := MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const hfin (by simp))
    hf measurableSet_Ico hlo
  rwa [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hab, mul_comm] at hm

private lemma setIntegral_Ico_le_mul_sub {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : MeasureTheory.IntegrableOn f (Set.Ico a b)) (hhi : ∀ t ∈ Set.Ico a b, f t ≤ c) :
    (∫ t in Set.Ico a b, f t) ≤ c * (b - a) := by
  have hfin : MeasureTheory.volume (Set.Ico a b) ≠ ⊤ := by simp [Real.volume_Ico]
  have hm := MeasureTheory.setIntegral_mono_on hf (MeasureTheory.integrableOn_const hfin (by simp))
    measurableSet_Ico hhi
  rwa [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hab, mul_comm] at hm

/-! ### Problem Instances and Continuous-Time Schedules -/

/-- Instance parameters for the General Continuous Energy-Constrained Scheduling Problem (GCECSP)
with `n` jobs sharing a single continuous resource of constant capacity. -/
@[ext]
structure GCECSPInstance (n : ℕ) where
  /-- Constant available capacity `P` of the shared continuous resource. -/
  capacity : ℝ
  /-- Cumulative resource requirement `E_j` of each job `j`. -/
  energyReq : Fin n → ℝ
  /-- Earliest allowable start time (release time) `r_j` of each job `j`. -/
  releaseTime : Fin n → ℝ
  /-- Latest allowable completion time (deadline) `\bar{d}_j` of each job `j`. -/
  deadline : Fin n → ℝ
  /-- Minimum instantaneous resource consumption rate `P_j^-` while job `j` is active. -/
  lowerRate : Fin n → ℝ
  /-- Maximum instantaneous resource consumption rate `P_j^+` while job `j` is active. -/
  upperRate : Fin n → ℝ

/-- Standing regularity assumptions on a `GCECSPInstance`: positive shared capacity, positive job
energy requirements and lower rates, nonnegative release times, ordered rate bounds within
capacity, and individually feasible time windows `r_j + E_j / P_j^+ ≤ \bar{d}_j`. -/
def IsWellFormed {n : ℕ} (inst : GCECSPInstance n) : Prop :=
  0 < inst.capacity ∧ ∀ j : Fin n,
    0 < inst.energyReq j ∧ 0 ≤ inst.releaseTime j ∧ 0 < inst.lowerRate j ∧
    inst.lowerRate j ≤ inst.upperRate j ∧ inst.upperRate j ≤ inst.capacity ∧
    inst.releaseTime j + inst.energyReq j / inst.upperRate j ≤ inst.deadline j

theorem isWellFormed_def {n : ℕ} (inst : GCECSPInstance n) :
    IsWellFormed inst = (0 < inst.capacity ∧ ∀ j : Fin n,
      0 < inst.energyReq j ∧ 0 ≤ inst.releaseTime j ∧ 0 < inst.lowerRate j ∧
      inst.lowerRate j ≤ inst.upperRate j ∧ inst.upperRate j ≤ inst.capacity ∧
      inst.releaseTime j + inst.energyReq j / inst.upperRate j ≤ inst.deadline j) := by rfl

@[simp, grind =] theorem isWellFormed_iff {n : ℕ} {inst : GCECSPInstance n} :
    IsWellFormed inst ↔ 0 < inst.capacity ∧ ∀ j : Fin n,
      0 < inst.energyReq j ∧ 0 ≤ inst.releaseTime j ∧ 0 < inst.lowerRate j ∧
      inst.lowerRate j ≤ inst.upperRate j ∧ inst.upperRate j ≤ inst.capacity ∧
      inst.releaseTime j + inst.energyReq j / inst.upperRate j ≤ inst.deadline j := Iff.rfl

section InstanceAPI
variable {n : ℕ} {inst : GCECSPInstance n}
theorem IsWellFormed.capacity_pos (h : IsWellFormed inst) : 0 < inst.capacity := h.1
theorem IsWellFormed.capacity_nonneg (h : IsWellFormed inst) : 0 ≤ inst.capacity := h.1.le
theorem IsWellFormed.energyReq_pos (h : IsWellFormed inst) (j : Fin n) : 0 < inst.energyReq j :=
  (h.2 j).1
theorem IsWellFormed.releaseTime_nonneg (h : IsWellFormed inst) (j : Fin n) :
    0 ≤ inst.releaseTime j := (h.2 j).2.1
theorem IsWellFormed.lowerRate_pos (h : IsWellFormed inst) (j : Fin n) : 0 < inst.lowerRate j :=
  (h.2 j).2.2.1
theorem IsWellFormed.lowerRate_nonneg (h : IsWellFormed inst) (j : Fin n) :
    0 ≤ inst.lowerRate j := (h.lowerRate_pos j).le
theorem IsWellFormed.lowerRate_le_upperRate (h : IsWellFormed inst) (j : Fin n) :
    inst.lowerRate j ≤ inst.upperRate j := (h.2 j).2.2.2.1
theorem IsWellFormed.upperRate_pos (h : IsWellFormed inst) (j : Fin n) : 0 < inst.upperRate j :=
  (h.lowerRate_pos j).trans_le (h.lowerRate_le_upperRate j)
theorem IsWellFormed.upperRate_le_capacity (h : IsWellFormed inst) (j : Fin n) :
    inst.upperRate j ≤ inst.capacity := (h.2 j).2.2.2.2.1
theorem IsWellFormed.releaseTime_add_div_upperRate_le_deadline (h : IsWellFormed inst) (j : Fin n) :
    inst.releaseTime j + inst.energyReq j / inst.upperRate j ≤ inst.deadline j := (h.2 j).2.2.2.2.2
/-- Strict inequality `r_j < \bar{d}_j` for every job in a well-formed instance. -/
theorem IsWellFormed.releaseTime_lt_deadline (h : IsWellFormed inst) (j : Fin n) :
    inst.releaseTime j < inst.deadline j := by
  linarith [div_pos (h.energyReq_pos j) (h.upperRate_pos j),
    h.releaseTime_add_div_upperRate_le_deadline j]
end InstanceAPI

/-- Strengthened instance regularity with strict rate flexibility `P_j^- < P_j^+` and non-empty
open due-date window `(r_j + E_j / P_j^+, \bar{d}_j)`. -/
def IsStrictlyWellFormed {n : ℕ} (inst : GCECSPInstance n) : Prop :=
  0 < inst.capacity ∧ ∀ j : Fin n,
    0 < inst.energyReq j ∧ 0 ≤ inst.releaseTime j ∧ 0 < inst.lowerRate j ∧
    inst.lowerRate j < inst.upperRate j ∧ inst.upperRate j ≤ inst.capacity ∧
    inst.releaseTime j + inst.energyReq j / inst.upperRate j < inst.deadline j
theorem isStrictlyWellFormed_def {n : ℕ} (inst : GCECSPInstance n) :
    IsStrictlyWellFormed inst = (0 < inst.capacity ∧ ∀ j : Fin n,
      0 < inst.energyReq j ∧ 0 ≤ inst.releaseTime j ∧ 0 < inst.lowerRate j ∧
      inst.lowerRate j < inst.upperRate j ∧ inst.upperRate j ≤ inst.capacity ∧
      inst.releaseTime j + inst.energyReq j / inst.upperRate j < inst.deadline j) := by rfl
@[simp, grind =] theorem isStrictlyWellFormed_iff {n : ℕ} {inst : GCECSPInstance n} :
    IsStrictlyWellFormed inst ↔ 0 < inst.capacity ∧ ∀ j : Fin n,
      0 < inst.energyReq j ∧ 0 ≤ inst.releaseTime j ∧ 0 < inst.lowerRate j ∧
      inst.lowerRate j < inst.upperRate j ∧ inst.upperRate j ≤ inst.capacity ∧
      inst.releaseTime j + inst.energyReq j / inst.upperRate j < inst.deadline j := Iff.rfl
/-- Every strictly well-formed GCECSP instance is well-formed. -/
theorem IsStrictlyWellFormed.isWellFormed {n : ℕ} {inst : GCECSPInstance n}
    (h : IsStrictlyWellFormed inst) : IsWellFormed inst :=
  ⟨h.1, fun j ↦ ⟨(h.2 j).1, (h.2 j).2.1, (h.2 j).2.2.1, (h.2 j).2.2.2.1.le,
    (h.2 j).2.2.2.2.1, (h.2 j).2.2.2.2.2.le⟩⟩
theorem IsStrictlyWellFormed.lowerRate_lt_upperRate {n : ℕ} {inst : GCECSPInstance n}
    (h : IsStrictlyWellFormed inst) (j : Fin n) : inst.lowerRate j < inst.upperRate j :=
  (h.2 j).2.2.2.1
theorem IsStrictlyWellFormed.releaseTime_add_div_upperRate_lt_deadline {n : ℕ}
    {inst : GCECSPInstance n} (h : IsStrictlyWellFormed inst) (j : Fin n) :
    inst.releaseTime j + inst.energyReq j / inst.upperRate j < inst.deadline j := (h.2 j).2.2.2.2.2

/-- Continuous-time schedule for `n` jobs specifying start times, completion times, and
real-valued instantaneous resource consumption profiles over `ℝ`. -/
@[ext]
structure ContinuousSchedule (n : ℕ) where
  /-- Start time `S_j` of each job `j`. -/
  startTime : Fin n → ℝ
  /-- Completion time `C_j` of each job `j`. -/
  completionTime : Fin n → ℝ
  /-- Instantaneous resource consumption profile `p_j(t)` of job `j` at time `t`. -/
  profile : Fin n → ℝ → ℝ

/-- Continuous-time feasibility of a schedule `S` for `inst`: ordered start and completion times,
Lebesgue integrability, exact cumulative energy consumption, release-time and deadline bounds,
zero consumption outside `[S_j, C_j)`, active rate bounds on `[S_j, C_j)`, and capacity bound. -/
def IsFeasibleSchedule {n : ℕ} (inst : GCECSPInstance n) (S : ContinuousSchedule n) : Prop :=
  (∀ j, S.startTime j ≤ S.completionTime j) ∧ (∀ j, MeasureTheory.Integrable (S.profile j)) ∧
  (∀ j, (∫ t, S.profile j t) = inst.energyReq j) ∧ (∀ j, inst.releaseTime j ≤ S.startTime j) ∧
  (∀ j, S.completionTime j ≤ inst.deadline j) ∧
  (∀ j t, (t < S.startTime j ∨ S.completionTime j ≤ t) → S.profile j t = 0) ∧
  (∀ j t, t ∈ Set.Ico (S.startTime j) (S.completionTime j) →
    inst.lowerRate j ≤ S.profile j t ∧ S.profile j t ≤ inst.upperRate j) ∧
  (∀ t, (∑ j, S.profile j t) ≤ inst.capacity)
theorem isFeasibleSchedule_def {n : ℕ} (inst : GCECSPInstance n) (S : ContinuousSchedule n) :
    IsFeasibleSchedule inst S =
      ((∀ j, S.startTime j ≤ S.completionTime j) ∧ (∀ j, MeasureTheory.Integrable (S.profile j)) ∧
      (∀ j, (∫ t, S.profile j t) = inst.energyReq j) ∧ (∀ j, inst.releaseTime j ≤ S.startTime j) ∧
      (∀ j, S.completionTime j ≤ inst.deadline j) ∧
      (∀ j t, (t < S.startTime j ∨ S.completionTime j ≤ t) → S.profile j t = 0) ∧
      (∀ j t, t ∈ Set.Ico (S.startTime j) (S.completionTime j) →
        inst.lowerRate j ≤ S.profile j t ∧ S.profile j t ≤ inst.upperRate j) ∧
      (∀ t, (∑ j, S.profile j t) ≤ inst.capacity)) := by rfl
@[simp, grind =] theorem isFeasibleSchedule_iff {n : ℕ} {inst : GCECSPInstance n}
    {S : ContinuousSchedule n} : IsFeasibleSchedule inst S ↔
      (∀ j, S.startTime j ≤ S.completionTime j) ∧ (∀ j, MeasureTheory.Integrable (S.profile j)) ∧
      (∀ j, (∫ t, S.profile j t) = inst.energyReq j) ∧ (∀ j, inst.releaseTime j ≤ S.startTime j) ∧
      (∀ j, S.completionTime j ≤ inst.deadline j) ∧
      (∀ j t, (t < S.startTime j ∨ S.completionTime j ≤ t) → S.profile j t = 0) ∧
      (∀ j t, t ∈ Set.Ico (S.startTime j) (S.completionTime j) →
        inst.lowerRate j ≤ S.profile j t ∧ S.profile j t ≤ inst.upperRate j) ∧
      (∀ t, (∑ j, S.profile j t) ≤ inst.capacity) := Iff.rfl

section FeasibleConsequences
variable {n : ℕ} {inst : GCECSPInstance n} {S : ContinuousSchedule n}
theorem IsFeasibleSchedule.start_le_completion (h : IsFeasibleSchedule inst S) (j : Fin n) :
    S.startTime j ≤ S.completionTime j := h.1 j
theorem IsFeasibleSchedule.integrable_profile (h : IsFeasibleSchedule inst S) (j : Fin n) :
    MeasureTheory.Integrable (S.profile j) := h.2.1 j
theorem IsFeasibleSchedule.total_energy (h : IsFeasibleSchedule inst S) (j : Fin n) :
    (∫ t, S.profile j t) = inst.energyReq j := h.2.2.1 j
theorem IsFeasibleSchedule.release_le_start (h : IsFeasibleSchedule inst S) (j : Fin n) :
    inst.releaseTime j ≤ S.startTime j := h.2.2.2.1 j
theorem IsFeasibleSchedule.completion_le_deadline (h : IsFeasibleSchedule inst S) (j : Fin n) :
    S.completionTime j ≤ inst.deadline j := h.2.2.2.2.1 j
theorem IsFeasibleSchedule.zero_outside (h : IsFeasibleSchedule inst S) (j : Fin n) {t : ℝ}
    (ht : t < S.startTime j ∨ S.completionTime j ≤ t) : S.profile j t = 0 := h.2.2.2.2.2.1 j t ht
theorem IsFeasibleSchedule.zero_of_lt_start (h : IsFeasibleSchedule inst S) (j : Fin n) {t : ℝ}
    (ht : t < S.startTime j) : S.profile j t = 0 := h.zero_outside j (Or.inl ht)
theorem IsFeasibleSchedule.zero_of_completion_le (h : IsFeasibleSchedule inst S) (j : Fin n)
    {t : ℝ} (ht : S.completionTime j ≤ t) : S.profile j t = 0 := h.zero_outside j (Or.inr ht)
theorem IsFeasibleSchedule.bounds_on_Ico (h : IsFeasibleSchedule inst S) (j : Fin n) {t : ℝ}
    (ht : t ∈ Set.Ico (S.startTime j) (S.completionTime j)) :
    inst.lowerRate j ≤ S.profile j t ∧ S.profile j t ≤ inst.upperRate j := h.2.2.2.2.2.2.1 j t ht
theorem IsFeasibleSchedule.lowerRate_le_profile (h : IsFeasibleSchedule inst S) (j : Fin n)
    {t : ℝ} (ht : t ∈ Set.Ico (S.startTime j) (S.completionTime j)) :
    inst.lowerRate j ≤ S.profile j t := (h.bounds_on_Ico j ht).1
theorem IsFeasibleSchedule.profile_le_upperRate (h : IsFeasibleSchedule inst S) (j : Fin n)
    {t : ℝ} (ht : t ∈ Set.Ico (S.startTime j) (S.completionTime j)) :
    S.profile j t ≤ inst.upperRate j := (h.bounds_on_Ico j ht).2
theorem IsFeasibleSchedule.sum_profile_le_capacity (h : IsFeasibleSchedule inst S) (t : ℝ) :
    (∑ j, S.profile j t) ≤ inst.capacity := h.2.2.2.2.2.2.2 t

/-- Outside the active half-open interval `[S_j, C_j)`, a feasible profile vanishes. -/
theorem IsFeasibleSchedule.zero_of_notMem_Ico (h : IsFeasibleSchedule inst S) (j : Fin n) {t : ℝ}
    (ht : t ∉ Set.Ico (S.startTime j) (S.completionTime j)) : S.profile j t = 0 :=
  h.zero_outside j <| (lt_or_ge t (S.startTime j)).imp id fun hge ↦
    not_lt.mp fun hlt ↦ ht ⟨hge, hlt⟩

/-- The integral of `S.profile j` restricted to `[S_j, C_j)` equals `inst.energyReq j`. -/
theorem IsFeasibleSchedule.setIntegral_Ico_eq_energyReq (h : IsFeasibleSchedule inst S)
    (j : Fin n) :
    (∫ t in Set.Ico (S.startTime j) (S.completionTime j), S.profile j t) = inst.energyReq j := by
  let s := Set.Ico (S.startTime j) (S.completionTime j)
  have hadd := MeasureTheory.integral_add_compl (s := s) measurableSet_Ico (h.integrable_profile j)
  have hcompl : (∫ t in sᶜ, S.profile j t) = 0 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico.compl
      fun t ht ↦ h.zero_of_notMem_Ico j ht]; simp
  rwa [hcompl, add_zero, h.total_energy j] at hadd

/-- If `0 ≤ P_j^-`, then job `j`'s feasible consumption profile is nonnegative everywhere. -/
theorem IsFeasibleSchedule.profile_nonneg (h : IsFeasibleSchedule inst S) {j : Fin n}
    (hl : 0 ≤ inst.lowerRate j) (t : ℝ) : 0 ≤ S.profile j t := by
  by_cases ht : t ∈ Set.Ico (S.startTime j) (S.completionTime j)
  · exact hl.trans (h.lowerRate_le_profile j ht)
  · rw [h.zero_of_notMem_Ico j ht]

/-- Existence of any feasible schedule forces the shared resource capacity `P` to be nonnegative. -/
theorem IsFeasibleSchedule.capacity_nonneg (h : IsFeasibleSchedule inst S) :
    0 ≤ inst.capacity := by
  by_cases hn : n = 0
  · subst hn; simpa using h.sum_profile_le_capacity 0
  · have hne : (Finset.univ.image S.completionTime).Nonempty :=
      let _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      Finset.univ_nonempty.image S.completionTime
    let T := (Finset.univ.image S.completionTime).max' hne
    have hT : ∀ j, S.profile j T = 0 := fun j ↦
      h.zero_of_completion_le j (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    simpa [hT] using h.sum_profile_le_capacity T

/-- Positive cumulative energy requirement forces a strictly positive window `S_j < C_j`. -/
theorem IsFeasibleSchedule.start_lt_completion_of_energyReq_pos (h : IsFeasibleSchedule inst S)
    {j : Fin n} (he : 0 < inst.energyReq j) : S.startTime j < S.completionTime j := by
  rcases (h.start_le_completion j).lt_or_eq with hlt | heq
  · exact hlt
  · have hint := h.setIntegral_Ico_eq_energyReq j
    rw [heq, Set.Ico_self, MeasureTheory.setIntegral_empty] at hint; linarith

/-- Lower rate times processing duration never exceeds cumulative energy requirement. -/
theorem IsFeasibleSchedule.lowerRate_mul_duration_le (h : IsFeasibleSchedule inst S)
    (j : Fin n) : inst.lowerRate j * (S.completionTime j - S.startTime j) ≤ inst.energyReq j :=
  (mul_sub_le_setIntegral_Ico (h.start_le_completion j) (h.integrable_profile j).integrableOn
    fun _ ht ↦ h.lowerRate_le_profile j ht).trans_eq (h.setIntegral_Ico_eq_energyReq j)

/-- Maximum processing-window duration bound `C_j - S_j ≤ E_j / P_j^-` when `0 < P_j^-`. -/
theorem IsFeasibleSchedule.completion_sub_start_le_div_lowerRate (h : IsFeasibleSchedule inst S)
    {j : Fin n} (hl : 0 < inst.lowerRate j) :
    S.completionTime j - S.startTime j ≤ inst.energyReq j / inst.lowerRate j :=
  (le_div_iff₀' hl).mpr (h.lowerRate_mul_duration_le j)

/-- Cumulative energy requirement never exceeds upper rate times processing duration. -/
theorem IsFeasibleSchedule.le_upperRate_mul_duration (h : IsFeasibleSchedule inst S)
    (j : Fin n) : inst.energyReq j ≤ inst.upperRate j * (S.completionTime j - S.startTime j) :=
  (h.setIntegral_Ico_eq_energyReq j).symm.trans_le <|
    setIntegral_Ico_le_mul_sub (h.start_le_completion j) (h.integrable_profile j).integrableOn
      fun _ ht ↦ h.profile_le_upperRate j ht

/-- Minimum processing-window duration bound `E_j / P_j^+ ≤ C_j - S_j` when `0 < P_j^+`. -/
theorem IsFeasibleSchedule.div_upperRate_le_completion_sub_start (h : IsFeasibleSchedule inst S)
    {j : Fin n} (hu : 0 < inst.upperRate j) :
    inst.energyReq j / inst.upperRate j ≤ S.completionTime j - S.startTime j :=
  (div_le_iff₀' hu).mpr (h.le_upperRate_mul_duration j)

/-- Implicit precedence: if `\bar{d}_{j₁} < r_{j₂}`, then `j₁` completes before `j₂` starts. -/
theorem IsFeasibleSchedule.completion_lt_start_of_deadline_lt_release
    (h : IsFeasibleSchedule inst S) {j₁ j₂ : Fin n}
    (hd : inst.deadline j₁ < inst.releaseTime j₂) : S.completionTime j₁ < S.startTime j₂ :=
  (h.completion_le_deadline j₁).trans_lt (hd.trans_le (h.release_le_start j₂))
end FeasibleConsequences

/-! ### Step-Wise Completion Cost Functions -/

/-- Parameters of a `k`-piece step-wise completion cost objective for `n` jobs, consisting of
`k - 1` jump points and `k` incremental weights per job. -/
@[ext]
structure StepwiseCostParams (n k : ℕ) where
  /-- Due-date jump points `K_j^1, \dots, K_j^{k-1}` of each job `j`. -/
  jumpPoint : Fin n → Fin (k - 1) → ℝ
  /-- Base cost `w_{j, 0}` and incremental jump penalties `w_{j, 1}, \dots, w_{j, k-1}`. -/
  weight : Fin n → Fin k → ℝ

/-- Well-formedness of step-wise cost parameters with respect to `inst`: `1 ≤ k`, nonnegative
weights, strictly increasing jump points per job, and jump points inside
`(r_j + E_j / P_j^+, \bar{d}_j)`. -/
def IsWellFormedCost {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k) : Prop :=
  1 ≤ k ∧ (∀ (j : Fin n) (l : Fin k), 0 ≤ cost.weight j l) ∧
  (∀ j : Fin n, StrictMono (cost.jumpPoint j)) ∧
  (∀ (j : Fin n) (m : Fin (k - 1)),
    inst.releaseTime j + inst.energyReq j / inst.upperRate j < cost.jumpPoint j m ∧
    cost.jumpPoint j m < inst.deadline j)
theorem isWellFormedCost_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k) :
    IsWellFormedCost inst cost = (1 ≤ k ∧ (∀ (j : Fin n) (l : Fin k), 0 ≤ cost.weight j l) ∧
      (∀ j : Fin n, StrictMono (cost.jumpPoint j)) ∧
      (∀ (j : Fin n) (m : Fin (k - 1)),
        inst.releaseTime j + inst.energyReq j / inst.upperRate j < cost.jumpPoint j m ∧
        cost.jumpPoint j m < inst.deadline j)) := by rfl
@[simp, grind =] theorem isWellFormedCost_iff {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} : IsWellFormedCost inst cost ↔
      1 ≤ k ∧ (∀ (j : Fin n) (l : Fin k), 0 ≤ cost.weight j l) ∧
      (∀ j : Fin n, StrictMono (cost.jumpPoint j)) ∧
      (∀ (j : Fin n) (m : Fin (k - 1)),
        inst.releaseTime j + inst.energyReq j / inst.upperRate j < cost.jumpPoint j m ∧
        cost.jumpPoint j m < inst.deadline j) := Iff.rfl

section CostAPI
variable {n k : ℕ} {inst : GCECSPInstance n} {cost : StepwiseCostParams n k}
theorem IsWellFormedCost.one_le (h : IsWellFormedCost inst cost) : 1 ≤ k := h.1
theorem IsWellFormedCost.weight_nonneg (h : IsWellFormedCost inst cost) (j : Fin n) (l : Fin k) :
    0 ≤ cost.weight j l := h.2.1 j l
theorem IsWellFormedCost.strictMono_jumpPoint (h : IsWellFormedCost inst cost) (j : Fin n) :
    StrictMono (cost.jumpPoint j) := h.2.2.1 j
theorem IsWellFormedCost.minCompletion_lt_jumpPoint (h : IsWellFormedCost inst cost) (j : Fin n)
    (m : Fin (k - 1)) :
    inst.releaseTime j + inst.energyReq j / inst.upperRate j < cost.jumpPoint j m := (h.2.2.2 j m).1
theorem IsWellFormedCost.jumpPoint_lt_deadline (h : IsWellFormedCost inst cost) (j : Fin n)
    (m : Fin (k - 1)) : cost.jumpPoint j m < inst.deadline j := (h.2.2.2 j m).2
end CostAPI

/-- Step-wise completion cost `\bar{f}_j(t)` of completing job `j` at time `t`, accumulating the
base weight `w_{j, 0}` and each incremental penalty `w_{j, m+1}` with `K_j^m < t`. -/
noncomputable def jobStepCost {n k : ℕ} (cost : StepwiseCostParams n k) (j : Fin n) (t : ℝ) : ℝ :=
  ∑ l : Fin k, if h : l.1 = 0 then cost.weight j l
    else if cost.jumpPoint j ⟨l.1 - 1, by omega⟩ < t then cost.weight j l else 0
theorem jobStepCost_def {n k : ℕ} (cost : StepwiseCostParams n k) (j : Fin n) (t : ℝ) :
    jobStepCost cost j t = ∑ l : Fin k, if h : l.1 = 0 then cost.weight j l
      else if cost.jumpPoint j ⟨l.1 - 1, by omega⟩ < t then cost.weight j l else 0 := by rfl
@[simp] theorem jobStepCost_zero_pieces {n : ℕ} (cost : StepwiseCostParams n 0) (j : Fin n)
    (t : ℝ) : jobStepCost cost j t = 0 := by simp [jobStepCost]
@[simp] theorem jobStepCost_one_piece {n : ℕ} (cost : StepwiseCostParams n 1) (j : Fin n) (t : ℝ) :
    jobStepCost cost j t = cost.weight j ⟨0, Nat.zero_lt_one⟩ := by simp [jobStepCost]

/-- Decomposition of `jobStepCost` into base cost `w_{j, 0}` plus sum over jump points. -/
theorem jobStepCost_eq_weight_zero_add {n k : ℕ} (cost : StepwiseCostParams n k) (hk : 1 ≤ k)
    (j : Fin n) (t : ℝ) :
    jobStepCost cost j t = cost.weight j ⟨0, hk⟩ + ∑ m : Fin (k - 1),
      if cost.jumpPoint j m < t then cost.weight j ⟨m.1 + 1, by omega⟩ else 0 := by
  cases k with
  | zero => omega
  | succ _ =>
    rw [jobStepCost_def, Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]; rfl

/-- Completing job `j` at or before its first jump point incurs only the base weight `w_{j, 0}`. -/
@[simp] theorem jobStepCost_of_le_first_jump {n k : ℕ} (cost : StepwiseCostParams n k) (hk : 2 ≤ k)
    {j : Fin n} (hmono : Monotone (cost.jumpPoint j)) {t : ℝ}
    (ht : t ≤ cost.jumpPoint j ⟨0, by omega⟩) :
    jobStepCost cost j t = cost.weight j ⟨0, by omega⟩ := by
  rw [jobStepCost_eq_weight_zero_add cost (by omega) j t]
  suffices (∑ m : Fin (k - 1),
      if cost.jumpPoint j m < t then cost.weight j ⟨m.1 + 1, by omega⟩ else 0) = 0 by simp [this]
  refine Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun hlt ↦ ?_
  linarith [hmono (by change 0 ≤ m.1; omega : (⟨0, by omega⟩ : Fin (k - 1)) ≤ m)]

/-- Completing job `j` strictly after its last jump point incurs the full sum of weights. -/
@[simp] theorem jobStepCost_of_last_jump_lt {n k : ℕ} (cost : StepwiseCostParams n k) (hk : 2 ≤ k)
    {j : Fin n} (hmono : Monotone (cost.jumpPoint j)) {t : ℝ}
    (ht : cost.jumpPoint j ⟨k - 2, by omega⟩ < t) :
    jobStepCost cost j t = ∑ l : Fin k, cost.weight j l := by
  rw [jobStepCost_def]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs with hl hlt
  · rfl
  · rfl
  · exact absurd (lt_of_le_of_lt (hmono (by change l.1 - 1 ≤ k - 2; omega)) ht) hlt

/-- When all incremental weights of job `j` are nonnegative, `jobStepCost cost j` is monotone. -/
theorem jobStepCost_mono {n k : ℕ} (cost : StepwiseCostParams n k) {j : Fin n}
    (hw : ∀ l : Fin k, 0 ≤ cost.weight j l) : Monotone (jobStepCost cost j) := by
  intro t₁ t₂ ht; rw [jobStepCost_def, jobStepCost_def]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  split_ifs with hl h₁ h₂
  · exact le_rfl
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h₁ ht) h₂
  · exact hw l
  · exact le_rfl

/-- Total step-wise completion cost `∑_j \bar{f}_j(C_j)` of a schedule `S`. -/
noncomputable def totalStepCost {n k : ℕ} (cost : StepwiseCostParams n k)
    (S : ContinuousSchedule n) : ℝ := ∑ j : Fin n, jobStepCost cost j (S.completionTime j)
theorem totalStepCost_def {n k : ℕ} (cost : StepwiseCostParams n k) (S : ContinuousSchedule n) :
    totalStepCost cost S = ∑ j : Fin n, jobStepCost cost j (S.completionTime j) := by rfl
@[simp] theorem totalStepCost_mk {n k : ℕ} (cost : StepwiseCostParams n k) (s c : Fin n → ℝ)
    (p : Fin n → ℝ → ℝ) : totalStepCost cost ⟨s, c, p⟩ = ∑ j, jobStepCost cost j (c j) := by rfl
@[simp] theorem totalStepCost_zero_jobs {k : ℕ} (cost : StepwiseCostParams 0 k)
    (S : ContinuousSchedule 0) : totalStepCost cost S = 0 := by simp [totalStepCost]
/-- Two schedules with identical completion times have identical `totalStepCost`. -/
theorem totalStepCost_congr_completionTime {n k : ℕ} (cost : StepwiseCostParams n k)
    {S₁ S₂ : ContinuousSchedule n} (hc : S₁.completionTime = S₂.completionTime) :
    totalStepCost cost S₁ = totalStepCost cost S₂ := by simp [totalStepCost_def, hc]
/-- Pointwise earlier or equal completion times yield lower or equal `totalStepCost`. -/
theorem totalStepCost_mono {n k : ℕ} (cost : StepwiseCostParams n k)
    (hw : ∀ (j : Fin n) (l : Fin k), 0 ≤ cost.weight j l)
    {S₁ S₂ : ContinuousSchedule n} (hc : ∀ j, S₁.completionTime j ≤ S₂.completionTime j) :
    totalStepCost cost S₁ ≤ totalStepCost cost S₂ :=
  Finset.sum_le_sum fun j _ ↦ jobStepCost_mono cost (hw j) (hc j)

/-! ### Event-Based Model and Induced Plannable Event Order -/

/-- Plannable scheduling events for `n` jobs: job start events and job completion events. -/
inductive PlannableEvent (n : ℕ) where
  /-- Start event of job `j`. -/
  | start (j : Fin n)
  /-- Completion event of job `j`. -/
  | completion (j : Fin n)
  deriving DecidableEq

/-- Canonical bijection `PlannableEvent n ≃ Fin (2 * n)` sending `start j` to `2 * j` and
`completion j` to `2 * j + 1`. -/
def plannableEquivFin (n : ℕ) : PlannableEvent n ≃ Fin (2 * n) where
  toFun | .start j => ⟨2 * j.1, by omega⟩ | .completion j => ⟨2 * j.1 + 1, by omega⟩
  invFun i := if i.1 % 2 = 0 then .start ⟨i.1 / 2, by omega⟩ else .completion ⟨i.1 / 2, by omega⟩
  left_inv
    | .start j => by
      simp only [Nat.mul_mod_right, ↓reduceIte]
      exact congrArg PlannableEvent.start (Fin.ext (by dsimp only; omega))
    | .completion j => by
      have hm : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceIte]
      exact congrArg PlannableEvent.completion (Fin.ext (by dsimp only; omega))
  right_inv i := by
    by_cases h : i.1 % 2 = 0 <;> simp only [h, ↓reduceIte] <;> exact Fin.ext (by dsimp only; omega)
@[simp] theorem plannableEquivFin_start {n : ℕ} (j : Fin n) :
    plannableEquivFin n (.start j) = ⟨2 * j.1, by omega⟩ := by rfl
@[simp] theorem plannableEquivFin_completion {n : ℕ} (j : Fin n) :
    plannableEquivFin n (.completion j) = ⟨2 * j.1 + 1, by omega⟩ := by rfl
@[simp] theorem plannableEquivFin_symm_even {n : ℕ} (j : Fin n) :
    (plannableEquivFin n).symm ⟨2 * j.1, by omega⟩ = .start j :=
  (plannableEquivFin n).symm_apply_apply (.start j)
@[simp] theorem plannableEquivFin_symm_odd {n : ℕ} (j : Fin n) :
    (plannableEquivFin n).symm ⟨2 * j.1 + 1, by omega⟩ = .completion j :=
  (plannableEquivFin n).symm_apply_apply (.completion j)
/-- Finite-type instance on `PlannableEvent n` induced by `plannableEquivFin n`. -/
instance instFintypePlannableEvent (n : ℕ) : Fintype (PlannableEvent n) :=
  Fintype.ofEquiv (Fin (2 * n)) (plannableEquivFin n).symm
/-- There are `2 * n` plannable events for `n` jobs. -/
@[simp] theorem card_plannableEvent (n : ℕ) : Fintype.card (PlannableEvent n) = 2 * n := by
  simpa using Fintype.card_congr (plannableEquivFin n)

/-- Full event alphabet for `n` jobs and `k`-piece step-wise cost functions. -/
inductive Event (n k : ℕ) where
  /-- Plannable start event of job `j`. -/
  | start (j : Fin n)
  /-- Plannable completion event of job `j`. -/
  | completion (j : Fin n)
  /-- Fixed-time jump-point event `m` of job `j`. -/
  | jump (j : Fin n) (m : Fin (k - 1))
  deriving DecidableEq

section EventBasicAPI
variable {n k : ℕ}

/-- Embedding of `PlannableEvent n` into `Event n k`. -/
def Event.ofPlannable : PlannableEvent n → Event n k
  | .start j => .start j | .completion j => .completion j
@[simp] theorem Event.ofPlannable_start (j : Fin n) :
    Event.ofPlannable (k := k) (.start j) = .start j := by rfl
@[simp] theorem Event.ofPlannable_completion (j : Fin n) :
    Event.ofPlannable (k := k) (.completion j) = .completion j := by rfl
/-- `Event.ofPlannable` is injective. -/
theorem Event.ofPlannable_injective : Function.Injective (Event.ofPlannable (n := n) (k := k)) := by
  intro u v h; cases u <;> cases v <;> cases h <;> rfl
@[simp] theorem Event.ofPlannable_inj {u v : PlannableEvent n} :
    Event.ofPlannable (k := k) u = Event.ofPlannable v ↔ u = v := Event.ofPlannable_injective.eq_iff

/-- Boolean indicator testing whether an `Event` is plannable (`start` or `completion`). -/
def Event.isPlannable : Event n k → Bool
  | .start _ => true | .completion _ => true | .jump _ _ => false
@[simp] theorem Event.isPlannable_start (j : Fin n) :
    Event.isPlannable (k := k) (.start j) = true := by rfl
@[simp] theorem Event.isPlannable_completion (j : Fin n) :
    Event.isPlannable (k := k) (.completion j) = true := by rfl
@[simp] theorem Event.isPlannable_jump (j : Fin n) (m : Fin (k - 1)) :
    Event.isPlannable (.jump j m) = false := by rfl
@[simp] theorem Event.isPlannable_ofPlannable (u : PlannableEvent n) :
    Event.isPlannable (Event.ofPlannable (k := k) u) = true := by cases u <;> rfl

/-- Boolean indicator testing whether an `Event` is a fixed-time jump event. -/
def Event.isFixedTime : Event n k → Bool
  | .start _ => false | .completion _ => false | .jump _ _ => true
@[simp] theorem Event.isFixedTime_start (j : Fin n) :
    Event.isFixedTime (k := k) (.start j) = false := by rfl
@[simp] theorem Event.isFixedTime_completion (j : Fin n) :
    Event.isFixedTime (k := k) (.completion j) = false := by rfl
@[simp] theorem Event.isFixedTime_jump (j : Fin n) (m : Fin (k - 1)) :
    Event.isFixedTime (.jump j m) = true := by rfl
/-- Boolean negation identity relating `Event.isFixedTime` and `Event.isPlannable`. -/
theorem Event.isFixedTime_eq_not_isPlannable (ev : Event n k) :
    ev.isFixedTime = !ev.isPlannable := by cases ev <;> rfl

/-- Partial projection extracting the underlying `PlannableEvent` when `ev` is plannable. -/
def Event.toPlannable? : Event n k → Option (PlannableEvent n)
  | .start j => some (.start j) | .completion j => some (.completion j) | .jump _ _ => none
@[simp] theorem Event.toPlannable?_start (j : Fin n) :
    Event.toPlannable? (k := k) (.start j) = some (.start j) := by rfl
@[simp] theorem Event.toPlannable?_completion (j : Fin n) :
    Event.toPlannable? (k := k) (.completion j) = some (.completion j) := by rfl
@[simp] theorem Event.toPlannable?_jump (j : Fin n) (m : Fin (k - 1)) :
    Event.toPlannable? (.jump j m) = none := by rfl
@[simp] theorem Event.toPlannable?_ofPlannable (u : PlannableEvent n) :
    Event.toPlannable? (Event.ofPlannable (k := k) u) = some u := by cases u <;> rfl
@[simp] theorem Event.toPlannable?_eq_some_iff {ev : Event n k} {u : PlannableEvent n} :
    ev.toPlannable? = some u ↔ ev = .ofPlannable u := by cases ev <;> cases u <;> simp

end EventBasicAPI

/-- Canonical bijection `Event n k ≃ Fin (2 * n + n * (k - 1))` mapping `start j ↦ 2j`,
`completion j ↦ 2j + 1`, and `jump j m ↦ 2n + (k - 1) j + m`. -/
def eventEquivFin (n k : ℕ) : Event n k ≃ Fin (2 * n + n * (k - 1)) where
  toFun
    | .start j => ⟨2 * j.1, by have := j.2; omega⟩
    | .completion j => ⟨2 * j.1 + 1, by have := j.2; omega⟩
    | .jump j m => ⟨2 * n + (k - 1) * j.1 + m.1, by
        have hj := Nat.mul_le_mul_left (k - 1) j.2
        rw [Nat.mul_succ, Nat.mul_comm (k - 1) n] at hj; have := m.2; omega⟩
  invFun i :=
    if hi : i.1 < 2 * n then
      if i.1 % 2 = 0 then .start ⟨i.1 / 2, by omega⟩ else .completion ⟨i.1 / 2, by omega⟩
    else
      have hk : 0 < k - 1 := by
        rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
        · exfalso; have hmul : n * (k - 1) = 0 := by rw [h0, Nat.mul_zero]
          have := i.2; omega
        · exact hpos
      .jump ⟨(i.1 - 2 * n) / (k - 1), (Nat.div_lt_iff_lt_mul hk).mpr (by omega)⟩
        ⟨(i.1 - 2 * n) % (k - 1), Nat.mod_lt _ hk⟩
  left_inv
    | .start j => by
      have hlt : 2 * j.1 < 2 * n := by have := j.2; omega
      simp only [hlt, ↓reduceDIte, Nat.mul_mod_right, ↓reduceIte]
      exact congrArg Event.start (Fin.ext (by dsimp only; omega))
    | .completion j => by
      have hlt : 2 * j.1 + 1 < 2 * n := by have := j.2; omega
      have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      simp only [hlt, ↓reduceDIte, hmod, ↓reduceIte]
      exact congrArg Event.completion (Fin.ext (by dsimp only; omega))
    | .jump j m => by
      have hlt : ¬ (2 * n + (k - 1) * j.1 + m.1 < 2 * n) := by omega
      have hsub : 2 * n + (k - 1) * j.1 + m.1 - 2 * n = m.1 + (k - 1) * j.1 := by omega
      have hk : 0 < k - 1 := (Nat.zero_le _).trans_lt m.2
      simp only [hlt, ↓reduceDIte]; congr 1
      · exact Fin.ext (by
          dsimp only; rw [hsub, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt m.2, Nat.zero_add])
      · exact Fin.ext (by
          dsimp only; rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.2])
  right_inv i := by
    by_cases hi : i.1 < 2 * n
    · by_cases hm : i.1 % 2 = 0 <;> simp only [hi, ↓reduceDIte, hm, ↓reduceIte] <;>
        exact Fin.ext (by dsimp only; omega)
    · simp only [hi, ↓reduceDIte]; refine Fin.ext ?_; dsimp only
      have := Nat.div_add_mod (i.1 - 2 * n) (k - 1); omega

@[simp] theorem eventEquivFin_start {n k : ℕ} (j : Fin n) :
    eventEquivFin n k (.start j) = ⟨2 * j.1, by have := j.2; omega⟩ := by rfl
@[simp] theorem eventEquivFin_completion {n k : ℕ} (j : Fin n) :
    eventEquivFin n k (.completion j) = ⟨2 * j.1 + 1, by have := j.2; omega⟩ := by rfl
@[simp] theorem eventEquivFin_jump {n k : ℕ} (j : Fin n) (m : Fin (k - 1)) :
    eventEquivFin n k (.jump j m) = ⟨2 * n + (k - 1) * j.1 + m.1, by
      have hj := Nat.mul_le_mul_left (k - 1) j.2
      rw [Nat.mul_succ, Nat.mul_comm (k - 1) n] at hj; have := m.2; omega⟩ := by rfl
@[simp] theorem val_eventEquivFin_ofPlannable {n k : ℕ} (u : PlannableEvent n) :
    (eventEquivFin n k (.ofPlannable u)).1 = (plannableEquivFin n u).1 := by cases u <;> rfl

/-- Finite-type instance on `Event n k` induced by `eventEquivFin n k`. -/
instance instFintypeEvent (n k : ℕ) : Fintype (Event n k) :=
  Fintype.ofEquiv (Fin (2 * n + n * (k - 1))) (eventEquivFin n k).symm

/-- Cardinality of `Event n k` is `2 * n + n * (k - 1)`. -/
@[simp] theorem card_event_eq (n k : ℕ) : Fintype.card (Event n k) = 2 * n + n * (k - 1) := by
  simpa using Fintype.card_congr (eventEquivFin n k)

/-- When `1 ≤ k`, the total number of events is `n * (k + 1)`. -/
theorem card_event_eq_of_one_le {n k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Event n k) = n * (k + 1) := by
  rw [card_event_eq, Nat.mul_comm 2 n, ← Nat.mul_add]; congr 1; omega

/-- Total ordering of all `2 * n + n * (k - 1)` events represented as a bijection. -/
abbrev EventOrder (n k : ℕ) := Fin (2 * n + n * (k - 1)) ≃ Event n k

section PlannableOrderAPI
variable {n k : ℕ} (ord : EventOrder n k)

/-- Event occurring at position `e` in an `EventOrder`. -/
def eventAtPos (e : Fin (2 * n + n * (k - 1))) : Event n k := ord e
/-- Position index of event `ev` in an `EventOrder`. -/
def posOf (ev : Event n k) : Fin (2 * n + n * (k - 1)) := ord.symm ev

theorem eventAtPos_def (e : Fin (2 * n + n * (k - 1))) : eventAtPos ord e = ord e := by rfl
theorem posOf_def (ev : Event n k) : posOf ord ev = ord.symm ev := by rfl
@[simp] theorem eventAtPos_posOf (ev : Event n k) :
    eventAtPos ord (posOf ord ev) = ev := ord.apply_symm_apply ev
@[simp] theorem posOf_eventAtPos (e : Fin (2 * n + n * (k - 1))) :
    posOf ord (eventAtPos ord e) = e := ord.symm_apply_apply e
/-- `posOf ord` is injective. -/
theorem posOf_injective : Function.Injective (posOf ord) := ord.symm.injective
/-- `eventAtPos ord` is injective. -/
theorem eventAtPos_injective : Function.Injective (eventAtPos ord) := ord.injective
@[simp] theorem posOf_inj {ord : EventOrder n k} {u v : Event n k} :
    posOf ord u = posOf ord v ↔ u = v := (posOf_injective ord).eq_iff
@[simp] theorem eventAtPos_inj {ord : EventOrder n k} {e₁ e₂ : Fin (2 * n + n * (k - 1))} :
    eventAtPos ord e₁ = eventAtPos ord e₂ ↔ e₁ = e₂ := (eventAtPos_injective ord).eq_iff

/-- Unique order-preserving bijection `Fin (2 * n) ≃ PlannableEvent n` enumerating the plannable
events in increasing order of their positions inside `ord`. -/
def plannableOrder : Fin (2 * n) ≃ PlannableEvent n :=
  (Tuple.sort (fun i ↦ posOf ord (.ofPlannable ((plannableEquivFin n).symm i)))).trans
    (plannableEquivFin n).symm

/-- Positions of `plannableOrder ord` in `ord` are strictly monotone. -/
theorem strictMono_posOf_plannableOrder :
    StrictMono (fun a : Fin (2 * n) ↦ posOf ord (.ofPlannable (plannableOrder ord a))) := by
  let f : Fin (2 * n) → Fin (2 * n + n * (k - 1)) :=
    fun i ↦ posOf ord (.ofPlannable ((plannableEquivFin n).symm i))
  exact (Tuple.monotone_sort f).strictMono_of_injective <|
    ((posOf_injective ord).comp
      (Event.ofPlannable_injective.comp (plannableEquivFin n).symm.injective)).comp
      (Tuple.sort f).injective

@[simp] theorem posOf_plannableOrder_lt_iff {a b : Fin (2 * n)} :
    posOf ord (.ofPlannable (plannableOrder ord a)) <
      posOf ord (.ofPlannable (plannableOrder ord b)) ↔ a < b :=
  (strictMono_posOf_plannableOrder ord).lt_iff_lt
@[simp] theorem posOf_plannableOrder_le_iff {a b : Fin (2 * n)} :
    posOf ord (.ofPlannable (plannableOrder ord a)) ≤
      posOf ord (.ofPlannable (plannableOrder ord b)) ↔ a ≤ b :=
  (strictMono_posOf_plannableOrder ord).le_iff_le

/-- Uniqueness of `plannableOrder` among order-preserving bijections to `PlannableEvent n`. -/
theorem plannableOrder_unique (e : Fin (2 * n) ≃ PlannableEvent n)
    (hmono : StrictMono (fun a : Fin (2 * n) ↦ posOf ord (.ofPlannable (e a)))) :
    e = plannableOrder ord := by
  let g : Fin (2 * n) ≃ Fin (2 * n) := e.trans (plannableOrder ord).symm
  have hg : StrictMono g := fun a b hab ↦ by
    rw [← posOf_plannableOrder_lt_iff ord]
    change posOf ord (.ofPlannable (plannableOrder ord ((plannableOrder ord).symm (e a)))) <
      posOf ord (.ofPlannable (plannableOrder ord ((plannableOrder ord).symm (e b))))
    simpa using hmono hab
  have hiso : hg.orderIsoOfSurjective g g.surjective = OrderIso.refl (Fin (2 * n)) :=
    Subsingleton.elim _ _
  ext a
  have ha : (plannableOrder ord).symm (e a) = a := congr($hiso a)
  simpa using congrArg (plannableOrder ord) ha
end PlannableOrderAPI

/-! ### Event Times, Order Compatibility, and Resource Intervals -/

/-- Time of occurrence of a `PlannableEvent` in a continuous schedule `S`. -/
def plannableTime {n : ℕ} (S : ContinuousSchedule n) : PlannableEvent n → ℝ
  | .start j => S.startTime j | .completion j => S.completionTime j
@[simp] theorem plannableTime_start {n : ℕ} (S : ContinuousSchedule n) (j : Fin n) :
    plannableTime S (.start j) = S.startTime j := by rfl
@[simp] theorem plannableTime_completion {n : ℕ} (S : ContinuousSchedule n) (j : Fin n) :
    plannableTime S (.completion j) = S.completionTime j := by rfl

/-- Time of occurrence of any `Event` under cost parameters `cost` and schedule `S`. -/
def eventTime {n k : ℕ} (cost : StepwiseCostParams n k) (S : ContinuousSchedule n) : Event n k → ℝ
  | .start j => S.startTime j
  | .completion j => S.completionTime j
  | .jump j m => cost.jumpPoint j m
@[simp] theorem eventTime_start {n k : ℕ} (cost : StepwiseCostParams n k)
    (S : ContinuousSchedule n) (j : Fin n) : eventTime cost S (.start j) = S.startTime j := by rfl
@[simp] theorem eventTime_completion {n k : ℕ} (cost : StepwiseCostParams n k)
    (S : ContinuousSchedule n) (j : Fin n) :
    eventTime cost S (.completion j) = S.completionTime j := by rfl
@[simp] theorem eventTime_jump {n k : ℕ} (cost : StepwiseCostParams n k)
    (S : ContinuousSchedule n) (j : Fin n) (m : Fin (k - 1)) :
    eventTime cost S (.jump j m) = cost.jumpPoint j m := by rfl
@[simp] theorem eventTime_ofPlannable {n k : ℕ} (cost : StepwiseCostParams n k)
    (S : ContinuousSchedule n) (u : PlannableEvent n) :
    eventTime cost S (.ofPlannable u) = plannableTime S u := by cases u <;> rfl

/-- Compatibility of `S` with `ord`: earlier events in `ord` occur at weakly earlier times. -/
def FollowsEventOrder {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (S : ContinuousSchedule n) : Prop :=
  ∀ u v : Event n k, posOf ord u < posOf ord v → eventTime cost S u ≤ eventTime cost S v

theorem followsEventOrder_def {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (S : ContinuousSchedule n) : FollowsEventOrder cost ord S =
      (∀ u v : Event n k, posOf ord u < posOf ord v →
        eventTime cost S u ≤ eventTime cost S v) := by rfl
@[simp, grind =] theorem followsEventOrder_iff {n k : ℕ} {cost : StepwiseCostParams n k}
    {ord : EventOrder n k} {S : ContinuousSchedule n} : FollowsEventOrder cost ord S ↔
      ∀ u v : Event n k, posOf ord u < posOf ord v →
        eventTime cost S u ≤ eventTime cost S v := Iff.rfl

section EventOrderAPI
variable {n k : ℕ} {cost : StepwiseCostParams n k} {ord : EventOrder n k} {S : ContinuousSchedule n}
/-- Weak position inequality implies weak `eventTime` inequality under `FollowsEventOrder`. -/
theorem FollowsEventOrder.eventTime_le_of_posOf_le (h : FollowsEventOrder cost ord S)
    {u v : Event n k} (hpos : posOf ord u ≤ posOf ord v) :
    eventTime cost S u ≤ eventTime cost S v :=
  hpos.lt_or_eq.elim (h u v) fun heq ↦ by rw [posOf_inj.mp heq]
/-- Under `FollowsEventOrder`, event times along `eventAtPos ord` are monotone. -/
theorem FollowsEventOrder.eventAtPos_mono (h : FollowsEventOrder cost ord S) :
    Monotone (fun e ↦ eventTime cost S (eventAtPos ord e)) :=
  fun _ _ he ↦ h.eventTime_le_of_posOf_le (by simpa using he)
/-- Under `FollowsEventOrder`, plannable event times are monotone along `plannableOrder ord`. -/
theorem FollowsEventOrder.plannableTime_mono (h : FollowsEventOrder cost ord S) :
    Monotone (fun a : Fin (2 * n) ↦ plannableTime S (plannableOrder ord a)) :=
  fun _ _ hab ↦ by
    simpa using h.eventTime_le_of_posOf_le ((posOf_plannableOrder_le_iff ord).mpr hab)
/-- `FollowsEventOrder` depends only on `startTime` and `completionTime`, not on `profile`. -/
theorem FollowsEventOrder.of_eq_times {S' : ContinuousSchedule n}
    (h : FollowsEventOrder cost ord S) (hs : S'.startTime = S.startTime)
    (hc : S'.completionTime = S.completionTime) : FollowsEventOrder cost ord S' := by
  have hev : ∀ ev, eventTime cost S' ev = eventTime cost S ev := fun ev ↦ by
    cases ev <;> simp [hs, hc]
  intro u v huv; rw [hev u, hev v]; exact h u v huv
end EventOrderAPI

/-- Strict jump-point tie-breaking condition: if `.jump j m` precedes `.completion j` in `ord`,
then job `j` completes strictly after `K_j^m`. -/
def StrictlyFollowsJumps {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (S : ContinuousSchedule n) : Prop :=
  ∀ (j : Fin n) (m : Fin (k - 1)),
    posOf ord (.jump j m) < posOf ord (.completion j) → cost.jumpPoint j m < S.completionTime j

theorem strictlyFollowsJumps_def {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (S : ContinuousSchedule n) : StrictlyFollowsJumps cost ord S = (∀ (j : Fin n) (m : Fin (k - 1)),
      posOf ord (.jump j m) < posOf ord (.completion j) →
        cost.jumpPoint j m < S.completionTime j) := by rfl
@[simp, grind =] theorem strictlyFollowsJumps_iff {n k : ℕ} {cost : StepwiseCostParams n k}
    {ord : EventOrder n k} {S : ContinuousSchedule n} :
    StrictlyFollowsJumps cost ord S ↔ ∀ (j : Fin n) (m : Fin (k - 1)),
      posOf ord (.jump j m) < posOf ord (.completion j) →
        cost.jumpPoint j m < S.completionTime j := Iff.rfl
theorem StrictlyFollowsJumps.jumpPoint_lt_completionTime {n k : ℕ} {cost : StepwiseCostParams n k}
    {ord : EventOrder n k} {S : ContinuousSchedule n} (h : StrictlyFollowsJumps cost ord S)
    {j : Fin n} {m : Fin (k - 1)} (hpos : posOf ord (.jump j m) < posOf ord (.completion j)) :
    cost.jumpPoint j m < S.completionTime j := h j m hpos

/-- Under `FollowsEventOrder` and `StrictlyFollowsJumps`, `K_j^m < C_j` iff `.jump j m` precedes
`.completion j` in `ord`. -/
theorem jumpPoint_lt_completionTime_iff_posOf_lt {n k : ℕ} {cost : StepwiseCostParams n k}
    {ord : EventOrder n k} {S : ContinuousSchedule n} (hord : FollowsEventOrder cost ord S)
    (hstrict : StrictlyFollowsJumps cost ord S) (j : Fin n) (m : Fin (k - 1)) :
    cost.jumpPoint j m < S.completionTime j ↔
      posOf ord (.jump j m) < posOf ord (.completion j) := by
  refine ⟨fun hlt ↦ ?_, fun hpos ↦ hstrict.jumpPoint_lt_completionTime hpos⟩
  by_contra hnot
  have hle := hord (.completion j) (.jump j m) (lt_of_le_of_ne (not_lt.mp hnot) (by simp))
  simp only [eventTime_completion, eventTime_jump] at hle; linarith

/-- Under `FollowsEventOrder` and `StrictlyFollowsJumps` with `1 ≤ k`, `jobStepCost` is
completely determined by the discrete event order `ord`. -/
theorem jobStepCost_eq_of_followsEventOrder {n k : ℕ} {cost : StepwiseCostParams n k}
    {ord : EventOrder n k} {S : ContinuousSchedule n} (hk : 1 ≤ k)
    (hord : FollowsEventOrder cost ord S) (hstrict : StrictlyFollowsJumps cost ord S) (j : Fin n) :
    jobStepCost cost j (S.completionTime j) = cost.weight j ⟨0, hk⟩ + ∑ m : Fin (k - 1),
      if posOf ord (.jump j m) < posOf ord (.completion j) then
        cost.weight j ⟨m.1 + 1, by omega⟩ else 0 := by
  rw [jobStepCost_eq_weight_zero_add cost hk j (S.completionTime j)]
  exact congrArg _ <| Finset.sum_congr rfl fun m _ ↦ by
    simp only [jumpPoint_lt_completionTime_iff_posOf_lt hord hstrict j m]

/-- Left endpoint of the `r`-th resource interval. -/
def resourceIntervalLeft {n k : ℕ} (ord : EventOrder n k) (S : ContinuousSchedule n)
    (r : Fin (2 * n - 1)) : ℝ := plannableTime S (plannableOrder ord ⟨r.1, by omega⟩)
/-- Right endpoint of the `r`-th resource interval. -/
def resourceIntervalRight {n k : ℕ} (ord : EventOrder n k) (S : ContinuousSchedule n)
    (r : Fin (2 * n - 1)) : ℝ := plannableTime S (plannableOrder ord ⟨r.1 + 1, by omega⟩)
/-- Half-open `r`-th resource interval `[t_{(r)}, t_{(r+1)})` between consecutive plannable
events. -/
def resourceInterval {n k : ℕ} (ord : EventOrder n k) (S : ContinuousSchedule n)
    (r : Fin (2 * n - 1)) : Set ℝ :=
  Set.Ico (resourceIntervalLeft ord S r) (resourceIntervalRight ord S r)
theorem resourceIntervalLeft_def {n k : ℕ} (ord : EventOrder n k) (S : ContinuousSchedule n)
    (r : Fin (2 * n - 1)) :
    resourceIntervalLeft ord S r = plannableTime S (plannableOrder ord ⟨r.1, by omega⟩) := by rfl
theorem resourceIntervalRight_def {n k : ℕ} (ord : EventOrder n k) (S : ContinuousSchedule n)
    (r : Fin (2 * n - 1)) : resourceIntervalRight ord S r =
      plannableTime S (plannableOrder ord ⟨r.1 + 1, by omega⟩) := by rfl
theorem resourceInterval_def {n k : ℕ} (ord : EventOrder n k) (S : ContinuousSchedule n)
    (r : Fin (2 * n - 1)) : resourceInterval ord S r =
      Set.Ico (resourceIntervalLeft ord S r) (resourceIntervalRight ord S r) := by rfl
/-- Measurability of every `resourceInterval`. -/
theorem measurableSet_resourceInterval {n k : ℕ} (ord : EventOrder n k) (S : ContinuousSchedule n)
    (r : Fin (2 * n - 1)) : MeasurableSet (resourceInterval ord S r) := measurableSet_Ico
/-- Monotonicity of plannable event times gives `resourceIntervalLeft ≤ resourceIntervalRight`. -/
theorem resourceIntervalLeft_le_right_of_mono {n k : ℕ} {ord : EventOrder n k}
    {S : ContinuousSchedule n}
    (hmono : Monotone (fun a : Fin (2 * n) ↦ plannableTime S (plannableOrder ord a)))
    (r : Fin (2 * n - 1)) : resourceIntervalLeft ord S r ≤ resourceIntervalRight ord S r :=
  hmono (by change r.1 ≤ r.1 + 1; omega)

/-- Distinct resource intervals are pairwise disjoint when plannable event times are monotone. -/
theorem pairwise_disjoint_resourceInterval {n k : ℕ} {ord : EventOrder n k}
    {S : ContinuousSchedule n}
    (hmono : Monotone (fun a : Fin (2 * n) ↦ plannableTime S (plannableOrder ord a))) :
    Pairwise (Disjoint on resourceInterval ord S) := by
  intro r₁ r₂ hne
  change Disjoint (resourceInterval ord S r₁) (resourceInterval ord S r₂); rw [Set.disjoint_iff]
  intro t ⟨ht₁, ht₂⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · linarith [ht₁.2, ht₂.1, show resourceIntervalRight ord S r₁ ≤ resourceIntervalLeft ord S r₂
      from hmono (by change r₁.1 + 1 ≤ r₂.1; omega)]
  · linarith [ht₂.2, ht₁.1, show resourceIntervalRight ord S r₂ ≤ resourceIntervalLeft ord S r₁
      from hmono (by change r₂.1 + 1 ≤ r₁.1; omega)]

private lemma biUnion_Ico_fin {m : ℕ} (u : Fin (m + 1) → ℝ) (hu : Monotone u) :
    ∀ d : ℕ, (hd : d ≤ m) →
      (⋃ (r : Fin m) (_ : r.1 < d), Set.Ico (u ⟨r.1, by omega⟩) (u ⟨r.1 + 1, by omega⟩)) =
        Set.Ico (u ⟨0, by omega⟩) (u ⟨d, by omega⟩)
  | 0, _ => by simp
  | d + 1, hd => by
    ext t; simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨r, hr, ht⟩ ↦ ?_, fun ⟨ht₀, htd⟩ ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
      · have hmem : t ∈ Set.Ico (u ⟨0, by omega⟩) (u ⟨d, by omega⟩) := by
          rw [← biUnion_Ico_fin u hu d (by omega)]; exact Set.mem_iUnion₂.mpr ⟨r, hlt, ht⟩
        exact ⟨hmem.1, hmem.2.trans_le (hu (by change d ≤ d + 1; omega))⟩
      · have hfin : (⟨r.1 + 1, by omega⟩ : Fin (m + 1)) = ⟨d + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        exact ⟨(hu (by change 0 ≤ r.1; omega)).trans ht.1, hfin ▸ ht.2⟩
    · by_cases hmid : t < u ⟨d, by omega⟩
      · have hmem : t ∈ Set.Ico (u ⟨0, by omega⟩) (u ⟨d, by omega⟩) := ⟨ht₀, hmid⟩
        rw [← biUnion_Ico_fin u hu d (by omega)] at hmem
        simp only [Set.mem_iUnion, exists_prop] at hmem
        rcases hmem with ⟨r, hr, htr⟩; exact ⟨r, Nat.lt_succ_of_lt hr, htr⟩
      · exact ⟨⟨d, by omega⟩, Nat.lt_succ_self d, ⟨not_lt.mp hmid, htd⟩⟩

/-- For `1 ≤ n`, the union of all `2 * n - 1` resource intervals equals `[t_{(0)}, t_{(2n-1)})`. -/
theorem iUnion_resourceInterval_eq_Ico {n k : ℕ} {ord : EventOrder n k} {S : ContinuousSchedule n}
    (hn : 1 ≤ n) (hmono : Monotone (fun a : Fin (2 * n) ↦ plannableTime S (plannableOrder ord a))) :
    (⋃ r : Fin (2 * n - 1), resourceInterval ord S r) =
      Set.Ico (plannableTime S (plannableOrder ord ⟨0, by omega⟩))
        (plannableTime S (plannableOrder ord ⟨2 * n - 1, by omega⟩)) := by
  let m := 2 * n - 1
  let u : Fin (m + 1) → ℝ := fun a ↦ plannableTime S (plannableOrder ord ⟨a.1, by omega⟩)
  have hiu := biUnion_Ico_fin u (fun a b hab ↦ hmono (by change a.1 ≤ b.1; exact hab)) m le_rfl
  ext t; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ht ↦ ?_⟩
  · have hmem : t ∈ ⋃ (r' : Fin m) (_ : r'.1 < m),
        Set.Ico (u ⟨r'.1, by omega⟩) (u ⟨r'.1 + 1, by omega⟩) := Set.mem_iUnion₂.mpr ⟨r, r.2, hr⟩
    rwa [hiu] at hmem
  · have hmem : t ∈ Set.Ico (u ⟨0, by omega⟩) (u ⟨m, by omega⟩) := ht
    rw [← hiu] at hmem; simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨r, _, hr⟩; exact ⟨r, hr⟩

private lemma active_Ico_subset_iUnion_resourceInterval {n k : ℕ} {ord : EventOrder n k}
    {S : ContinuousSchedule n}
    (hmono : Monotone (fun a : Fin (2 * n) ↦ plannableTime S (plannableOrder ord a))) (j : Fin n) :
    Set.Ico (S.startTime j) (S.completionTime j) ⊆ ⋃ r, resourceInterval ord S r := by
  have hn : 1 ≤ n := Nat.one_le_of_lt ((Nat.zero_le j.1).trans_lt j.2)
  rw [iUnion_resourceInterval_eq_Ico hn hmono]; intro τ hτ
  let a_s := (plannableOrder ord).symm (.start j)
  let a_c := (plannableOrder ord).symm (.completion j)
  have hs : plannableTime S (plannableOrder ord ⟨0, by omega⟩) ≤ S.startTime j := by
    have hm : plannableTime S (plannableOrder ord ⟨0, by omega⟩) ≤
        plannableTime S (plannableOrder ord a_s) :=
      hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    rwa [Equiv.apply_symm_apply, plannableTime_start] at hm
  have hc : S.completionTime j ≤ plannableTime S (plannableOrder ord ⟨2 * n - 1, by omega⟩) := by
    have hm : plannableTime S (plannableOrder ord a_c) ≤
        plannableTime S (plannableOrder ord ⟨2 * n - 1, by omega⟩) :=
      hmono (Fin.le_iff_val_le_val.mpr (by dsimp only; have := a_c.2; omega))
    rwa [Equiv.apply_symm_apply, plannableTime_completion] at hm
  exact ⟨hs.trans hτ.1, hτ.2.trans_le hc⟩

/-- Predicate stating that every job's consumption profile is constant on each resource interval. -/
def IsConstantOnResourceIntervals {n k : ℕ} (ord : EventOrder n k)
    (S : ContinuousSchedule n) : Prop :=
  ∀ (j : Fin n) (r : Fin (2 * n - 1)), ∃ c : ℝ, ∀ t ∈ resourceInterval ord S r, S.profile j t = c
theorem isConstantOnResourceIntervals_def {n k : ℕ} (ord : EventOrder n k)
    (S : ContinuousSchedule n) : IsConstantOnResourceIntervals ord S =
      (∀ (j : Fin n) (r : Fin (2 * n - 1)),
        ∃ c : ℝ, ∀ t ∈ resourceInterval ord S r, S.profile j t = c) := by rfl
@[simp, grind =] theorem isConstantOnResourceIntervals_iff {n k : ℕ} {ord : EventOrder n k}
    {S : ContinuousSchedule n} : IsConstantOnResourceIntervals ord S ↔
      ∀ (j : Fin n) (r : Fin (2 * n - 1)),
        ∃ c : ℝ, ∀ t ∈ resourceInterval ord S r, S.profile j t = c := Iff.rfl
theorem IsConstantOnResourceIntervals.exists_const {n k : ℕ} {ord : EventOrder n k}
    {S : ContinuousSchedule n} (h : IsConstantOnResourceIntervals ord S)
    (j : Fin n) (r : Fin (2 * n - 1)) :
    ∃ c : ℝ, ∀ t ∈ resourceInterval ord S r, S.profile j t = c := h j r

/-- Combinatorial activity predicate indicating whether resource interval `r` lies between the
plannable start position and completion position of job `j` in `plannableOrder ord`. -/
def JobActiveInInterval {n k : ℕ} (ord : EventOrder n k) (j : Fin n)
    (r : Fin (2 * n - 1)) : Prop :=
  ((plannableOrder ord).symm (.start j)).1 ≤ r.1 ∧
    r.1 + 1 ≤ ((plannableOrder ord).symm (.completion j)).1
theorem jobActiveInInterval_def {n k : ℕ} (ord : EventOrder n k) (j : Fin n)
    (r : Fin (2 * n - 1)) : JobActiveInInterval ord j r =
      (((plannableOrder ord).symm (.start j)).1 ≤ r.1 ∧
        r.1 + 1 ≤ ((plannableOrder ord).symm (.completion j)).1) := by rfl
@[simp, grind =] theorem jobActiveInInterval_iff {n k : ℕ} {ord : EventOrder n k} {j : Fin n}
    {r : Fin (2 * n - 1)} : JobActiveInInterval ord j r ↔
      ((plannableOrder ord).symm (.start j)).1 ≤ r.1 ∧
        r.1 + 1 ≤ ((plannableOrder ord).symm (.completion j)).1 := Iff.rfl
/-- Decidability of `JobActiveInInterval`. -/
instance instDecidableJobActiveInInterval {n k : ℕ} (ord : EventOrder n k) (j : Fin n)
    (r : Fin (2 * n - 1)) : Decidable (JobActiveInInterval ord j r) :=
  decidable_of_iff _ jobActiveInInterval_iff.symm

/-- Active resource intervals lie inside `[S_j, C_j)` when plannable event times are monotone. -/
theorem JobActiveInInterval.subset_Ico {n k : ℕ} {ord : EventOrder n k} {S : ContinuousSchedule n}
    (hmono : Monotone (fun a : Fin (2 * n) ↦ plannableTime S (plannableOrder ord a)))
    {j : Fin n} {r : Fin (2 * n - 1)} (hact : JobActiveInInterval ord j r) :
    resourceInterval ord S r ⊆ Set.Ico (S.startTime j) (S.completionTime j) := by
  intro t ⟨ht₁, ht₂⟩
  let a_s := (plannableOrder ord).symm (.start j)
  let a_c := (plannableOrder ord).symm (.completion j)
  have hs : S.startTime j ≤ resourceIntervalLeft ord S r := by
    rw [resourceIntervalLeft_def]
    have hm : plannableTime S (plannableOrder ord a_s) ≤
        plannableTime S (plannableOrder ord ⟨r.1, by omega⟩) :=
      hmono (Fin.le_iff_val_le_val.mpr hact.1)
    rwa [Equiv.apply_symm_apply, plannableTime_start] at hm
  have hc : resourceIntervalRight ord S r ≤ S.completionTime j := by
    rw [resourceIntervalRight_def]
    have hm : plannableTime S (plannableOrder ord ⟨r.1 + 1, by omega⟩) ≤
        plannableTime S (plannableOrder ord a_c) :=
      hmono (Fin.le_iff_val_le_val.mpr hact.2)
    rwa [Equiv.apply_symm_apply, plannableTime_completion] at hm
  exact ⟨hs.trans ht₁, ht₂.trans_le hc⟩

/-- Inactive resource intervals are disjoint from `[S_j, C_j)` under monotone plannable times. -/
theorem disjoint_resourceInterval_of_not_jobActiveInInterval {n k : ℕ} {ord : EventOrder n k}
    {S : ContinuousSchedule n}
    (hmono : Monotone (fun a : Fin (2 * n) ↦ plannableTime S (plannableOrder ord a)))
    {j : Fin n} {r : Fin (2 * n - 1)} (hnot : ¬ JobActiveInInterval ord j r) :
    Disjoint (resourceInterval ord S r) (Set.Ico (S.startTime j) (S.completionTime j)) := by
  rw [Set.disjoint_iff]; intro t ⟨⟨ht₁, ht₂⟩, ⟨hs, hc⟩⟩
  let a_s := (plannableOrder ord).symm (.start j)
  let a_c := (plannableOrder ord).symm (.completion j)
  rw [jobActiveInInterval_iff] at hnot
  by_cases h1 : a_s.1 ≤ r.1
  · have h2 : ¬ (r.1 + 1 ≤ a_c.1) := fun h2 ↦ hnot ⟨h1, h2⟩
    have hm : plannableTime S (plannableOrder ord a_c) ≤
        plannableTime S (plannableOrder ord ⟨r.1, by omega⟩) :=
      hmono (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    rw [Equiv.apply_symm_apply, plannableTime_completion, ← resourceIntervalLeft_def] at hm
    linarith
  · have hm : plannableTime S (plannableOrder ord ⟨r.1 + 1, by omega⟩) ≤
        plannableTime S (plannableOrder ord a_s) :=
      hmono (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    rw [Equiv.apply_symm_apply, plannableTime_start, ← resourceIntervalRight_def] at hm
    linarith

/-! ### Piecewise-Constant Schedule Constructor and Feasibility API -/

private def plannableTimeAux {n : ℕ} (s c : Fin n → ℝ) : PlannableEvent n → ℝ
  | .start j => s j
  | .completion j => c j

/-- Construct a `ContinuousSchedule n` from start times `s`, completion times `c`, event order
`ord`, and interval energy amounts `p`, setting `profile j` to `p j r / (right r - left r)` on
each non-empty `resourceInterval` and `0` outside. -/
noncomputable def mkPiecewiseConstantSchedule {n k : ℕ} (s c : Fin n → ℝ) (ord : EventOrder n k)
    (p : Fin n → Fin (2 * n - 1) → ℝ) : ContinuousSchedule n where
  startTime := s
  completionTime := c
  profile j t := ∑ r : Fin (2 * n - 1),
    Set.indicator
      (Set.Ico (plannableTimeAux s c (plannableOrder ord ⟨r.1, by omega⟩))
        (plannableTimeAux s c (plannableOrder ord ⟨r.1 + 1, by omega⟩)))
      (fun _ ↦ p j r / (plannableTimeAux s c (plannableOrder ord ⟨r.1 + 1, by omega⟩) -
        plannableTimeAux s c (plannableOrder ord ⟨r.1, by omega⟩))) t

section PiecewiseConstantAPI
variable {n k : ℕ} (s c : Fin n → ℝ) (ord : EventOrder n k) (p : Fin n → Fin (2 * n - 1) → ℝ)

@[simp] theorem mkPiecewiseConstantSchedule_startTime :
    (mkPiecewiseConstantSchedule s c ord p).startTime = s := by rfl
@[simp] theorem mkPiecewiseConstantSchedule_completionTime :
    (mkPiecewiseConstantSchedule s c ord p).completionTime = c := by rfl

/-- Indicator-sum formula for `(mkPiecewiseConstantSchedule s c ord p).profile`. -/
theorem mkPiecewiseConstantSchedule_profile_eq (j : Fin n) (t : ℝ) :
    (mkPiecewiseConstantSchedule s c ord p).profile j t = ∑ r : Fin (2 * n - 1),
      Set.indicator (resourceInterval ord (mkPiecewiseConstantSchedule s c ord p) r)
        (fun _ ↦ p j r / (resourceIntervalRight ord (mkPiecewiseConstantSchedule s c ord p) r -
          resourceIntervalLeft ord (mkPiecewiseConstantSchedule s c ord p) r)) t := by
  have haux : ∀ u, plannableTimeAux s c u =
      plannableTime (mkPiecewiseConstantSchedule s c ord p) u := fun u ↦ by cases u <;> rfl
  conv_lhs => dsimp only [mkPiecewiseConstantSchedule]
  simp only [haux, resourceInterval_def, resourceIntervalLeft_def, resourceIntervalRight_def]

/-- Outside all resource intervals, `mkPiecewiseConstantSchedule` has zero profile. -/
theorem mkPiecewiseConstantSchedule_profile_of_notMem (j : Fin n) {t : ℝ}
    (ht : ∀ r, t ∉ resourceInterval ord (mkPiecewiseConstantSchedule s c ord p) r) :
    (mkPiecewiseConstantSchedule s c ord p).profile j t = 0 := by
  rw [mkPiecewiseConstantSchedule_profile_eq]
  exact Finset.sum_eq_zero fun r _ ↦ Set.indicator_of_notMem (ht r) _

/-- On any `resourceInterval` containing `t`, `(mkPiecewiseConstantSchedule s c ord p).profile j t`
equals `p j r / (right r - left r)` under monotone plannable times. -/
theorem mkPiecewiseConstantSchedule_profile_of_mem
    (hmono : Monotone (fun a : Fin (2 * n) ↦
      plannableTime (mkPiecewiseConstantSchedule s c ord p) (plannableOrder ord a)))
    (j : Fin n) {r : Fin (2 * n - 1)} {t : ℝ}
    (ht : t ∈ resourceInterval ord (mkPiecewiseConstantSchedule s c ord p) r) :
    (mkPiecewiseConstantSchedule s c ord p).profile j t = p j r /
      (resourceIntervalRight ord (mkPiecewiseConstantSchedule s c ord p) r -
        resourceIntervalLeft ord (mkPiecewiseConstantSchedule s c ord p) r) := by
  rw [mkPiecewiseConstantSchedule_profile_eq, Finset.sum_eq_single r]
  · exact Set.indicator_of_mem ht _
  · exact fun r' _ hne ↦ Set.indicator_of_notMem
      (Set.disjoint_left.mp (pairwise_disjoint_resourceInterval hmono hne.symm) ht) _
  · exact fun hr ↦ absurd (Finset.mem_univ r) hr

/-- `mkPiecewiseConstantSchedule` is constant on each resource interval under monotone times. -/
theorem isConstantOnResourceIntervals_mkPiecewiseConstantSchedule
    (hmono : Monotone (fun a : Fin (2 * n) ↦
      plannableTime (mkPiecewiseConstantSchedule s c ord p) (plannableOrder ord a))) :
    IsConstantOnResourceIntervals ord (mkPiecewiseConstantSchedule s c ord p) := by
  let S := mkPiecewiseConstantSchedule s c ord p
  intro j r
  exact ⟨p j r / (resourceIntervalRight ord S r - resourceIntervalLeft ord S r),
    fun _ ht ↦ mkPiecewiseConstantSchedule_profile_of_mem s c ord p hmono j ht⟩

/-- Every profile produced by `mkPiecewiseConstantSchedule` is Lebesgue integrable on `ℝ`. -/
theorem integrable_mkPiecewiseConstantSchedule (j : Fin n) :
    MeasureTheory.Integrable ((mkPiecewiseConstantSchedule s c ord p).profile j) := by
  let S := mkPiecewiseConstantSchedule s c ord p
  have heq : S.profile j = fun t ↦ ∑ r : Fin (2 * n - 1), Set.indicator (resourceInterval ord S r)
      (fun _ ↦ p j r / (resourceIntervalRight ord S r - resourceIntervalLeft ord S r)) t :=
    funext fun t ↦ mkPiecewiseConstantSchedule_profile_eq s c ord p j t
  change MeasureTheory.Integrable (S.profile j); rw [heq]
  refine MeasureTheory.integrable_finsetSum Finset.univ fun r _ ↦ ?_
  rw [MeasureTheory.integrable_indicator_iff (measurableSet_resourceInterval ord S r)]
  exact MeasureTheory.integrableOn_const (by simp [resourceInterval_def, Real.volume_Ico]) (by simp)

/-- Set integral of `mkPiecewiseConstantSchedule` over resource interval `r` equals `p j r`. -/
theorem setIntegral_mkPiecewiseConstantSchedule_resourceInterval
    (hmono : Monotone (fun a : Fin (2 * n) ↦
      plannableTime (mkPiecewiseConstantSchedule s c ord p) (plannableOrder ord a)))
    (j : Fin n) (r : Fin (2 * n - 1))
    (hdeg : resourceIntervalRight ord (mkPiecewiseConstantSchedule s c ord p) r ≤
      resourceIntervalLeft ord (mkPiecewiseConstantSchedule s c ord p) r → p j r = 0) :
    (∫ t in resourceInterval ord (mkPiecewiseConstantSchedule s c ord p) r,
      (mkPiecewiseConstantSchedule s c ord p).profile j t) = p j r := by
  let S := mkPiecewiseConstantSchedule s c ord p
  change (∫ t in resourceInterval ord S r, S.profile j t) = p j r
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_resourceInterval ord S r)
      (fun _ ht ↦ mkPiecewiseConstantSchedule_profile_of_mem s c ord p hmono j ht),
    MeasureTheory.setIntegral_const, smul_eq_mul, resourceInterval_def,
    Real.volume_real_Ico_of_le (resourceIntervalLeft_le_right_of_mono hmono r)]
  rcases (resourceIntervalLeft_le_right_of_mono hmono r).lt_or_eq with hlt | heq
  · exact mul_div_cancel₀ (p j r) (sub_ne_zero.mpr hlt.ne')
  · rw [heq, sub_self, zero_mul, hdeg (le_of_eq heq.symm)]

/-- Total integral of `(mkPiecewiseConstantSchedule s c ord p).profile j` equals `∑ r, p j r`. -/
theorem integral_mkPiecewiseConstantSchedule (j : Fin n)
    (hdeg : ∀ r, resourceIntervalRight ord (mkPiecewiseConstantSchedule s c ord p) r ≤
      resourceIntervalLeft ord (mkPiecewiseConstantSchedule s c ord p) r → p j r = 0) :
    (∫ t, (mkPiecewiseConstantSchedule s c ord p).profile j t) = ∑ r, p j r := by
  let S := mkPiecewiseConstantSchedule s c ord p
  have hint : ∀ r ∈ (Finset.univ : Finset (Fin (2 * n - 1))), MeasureTheory.Integrable
      (Set.indicator (resourceInterval ord S r)
        (fun _ ↦ p j r / (resourceIntervalRight ord S r - resourceIntervalLeft ord S r))) := by
    intro r _; rw [MeasureTheory.integrable_indicator_iff (measurableSet_resourceInterval ord S r)]
    exact MeasureTheory.integrableOn_const
      (by simp [resourceInterval_def, Real.volume_Ico]) (by simp)
  have heq : S.profile j = fun t ↦ ∑ r ∈ Finset.univ, Set.indicator (resourceInterval ord S r)
      (fun _ ↦ p j r / (resourceIntervalRight ord S r - resourceIntervalLeft ord S r)) t :=
    funext fun t ↦ mkPiecewiseConstantSchedule_profile_eq s c ord p j t
  change (∫ t, S.profile j t) = _; rw [heq, MeasureTheory.integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [MeasureTheory.integral_indicator_const _ (measurableSet_resourceInterval ord S r),
    smul_eq_mul, resourceInterval_def, Real.volume_real_Ico]
  rcases le_or_gt (resourceIntervalRight ord S r) (resourceIntervalLeft ord S r) with hle | hlt
  · rw [max_eq_right (sub_nonpos.mpr hle), zero_mul, hdeg r hle]
  · rw [max_eq_left (sub_pos.mpr hlt).le, mul_div_cancel₀ (p j r) (sub_ne_zero.mpr hlt.ne')]

end PiecewiseConstantAPI

/-- Discrete interval characterization of `IsFeasibleSchedule` for `mkPiecewiseConstantSchedule`. -/
theorem isFeasibleSchedule_mkPiecewiseConstantSchedule_iff {n k : ℕ} (inst : GCECSPInstance n)
    (s c : Fin n → ℝ) (ord : EventOrder n k) (p : Fin n → Fin (2 * n - 1) → ℝ)
    (hmono : Monotone (fun a : Fin (2 * n) ↦
      plannableTime (mkPiecewiseConstantSchedule s c ord p) (plannableOrder ord a)))
    (hdeg : ∀ j r, resourceIntervalRight ord (mkPiecewiseConstantSchedule s c ord p) r ≤
      resourceIntervalLeft ord (mkPiecewiseConstantSchedule s c ord p) r → p j r = 0) :
    IsFeasibleSchedule inst (mkPiecewiseConstantSchedule s c ord p) ↔
      0 ≤ inst.capacity ∧ (∀ j, s j ≤ c j) ∧ (∀ j, inst.releaseTime j ≤ s j) ∧
      (∀ j, c j ≤ inst.deadline j) ∧ (∀ j, (∑ r, p j r) = inst.energyReq j) ∧
      (∀ j r, resourceIntervalLeft ord (mkPiecewiseConstantSchedule s c ord p) r <
          resourceIntervalRight ord (mkPiecewiseConstantSchedule s c ord p) r →
        ¬ JobActiveInInterval ord j r → p j r = 0) ∧
      (∀ j r, resourceIntervalLeft ord (mkPiecewiseConstantSchedule s c ord p) r <
          resourceIntervalRight ord (mkPiecewiseConstantSchedule s c ord p) r →
        JobActiveInInterval ord j r →
          inst.lowerRate j * (resourceIntervalRight ord (mkPiecewiseConstantSchedule s c ord p) r -
            resourceIntervalLeft ord (mkPiecewiseConstantSchedule s c ord p) r) ≤ p j r ∧
          p j r ≤ inst.upperRate j *
            (resourceIntervalRight ord (mkPiecewiseConstantSchedule s c ord p) r -
              resourceIntervalLeft ord (mkPiecewiseConstantSchedule s c ord p) r)) ∧
      (∀ r, (∑ j, p j r) ≤ inst.capacity *
        (resourceIntervalRight ord (mkPiecewiseConstantSchedule s c ord p) r -
          resourceIntervalLeft ord (mkPiecewiseConstantSchedule s c ord p) r)) := by
  let S := mkPiecewiseConstantSchedule s c ord p
  constructor
  · intro hfeas
    refine ⟨hfeas.capacity_nonneg, hfeas.start_le_completion, hfeas.release_le_start,
      hfeas.completion_le_deadline, fun j ↦ ?_, fun j r hlt hnot ↦ ?_, fun j r hlt hact ↦ ?_,
      fun r ↦ ?_⟩
    · rw [← integral_mkPiecewiseConstantSchedule s c ord p j (hdeg j)]; exact hfeas.total_energy j
    · have ht : resourceIntervalLeft ord S r ∈ resourceInterval ord S r := ⟨le_rfl, hlt⟩
      have hzero := hfeas.zero_of_notMem_Ico j <| Set.disjoint_left.mp
        (disjoint_resourceInterval_of_not_jobActiveInInterval hmono hnot) ht
      rw [mkPiecewiseConstantSchedule_profile_of_mem s c ord p hmono j ht] at hzero
      exact (div_eq_zero_iff.mp hzero).resolve_right (sub_ne_zero.mpr hlt.ne')
    · have ht : resourceIntervalLeft ord S r ∈ resourceInterval ord S r := ⟨le_rfl, hlt⟩
      have hb := hfeas.bounds_on_Ico j (hact.subset_Ico hmono ht)
      rw [mkPiecewiseConstantSchedule_profile_of_mem s c ord p hmono j ht] at hb
      exact ⟨(le_div_iff₀ (sub_pos.mpr hlt)).mp hb.1, (div_le_iff₀ (sub_pos.mpr hlt)).mp hb.2⟩
    · rcases (resourceIntervalLeft_le_right_of_mono hmono r).lt_or_eq with hlt | heq
      · have ht : resourceIntervalLeft ord S r ∈ resourceInterval ord S r := ⟨le_rfl, hlt⟩
        have hcap := hfeas.sum_profile_le_capacity (resourceIntervalLeft ord S r)
        have hsum : (∑ j, S.profile j (resourceIntervalLeft ord S r)) =
            (∑ j, p j r) / (resourceIntervalRight ord S r - resourceIntervalLeft ord S r) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦
            mkPiecewiseConstantSchedule_profile_of_mem s c ord p hmono j ht
        rw [hsum] at hcap; exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hcap
      · rw [Finset.sum_eq_zero fun j _ ↦ hdeg j r (le_of_eq heq.symm), heq, sub_self, mul_zero]
  · rintro ⟨hcap_nn, hsc, hrel, hdead, henergy, hinact, hact_bds, hcap⟩
    refine ⟨hsc, integrable_mkPiecewiseConstantSchedule s c ord p, fun j ↦ ?_, hrel, hdead,
      fun j t hout ↦ ?_, fun j t ht ↦ ?_, fun t ↦ ?_⟩
    · rw [integral_mkPiecewiseConstantSchedule s c ord p j (hdeg j), henergy j]
    · by_cases hmem : ∃ r, t ∈ resourceInterval ord S r
      · rcases hmem with ⟨r, hr⟩
        have hnot : ¬ JobActiveInInterval ord j r := fun hact ↦ by
          have hsub := hact.subset_Ico hmono hr
          rcases hout with h1 | h2 <;> linarith [hsub.1, hsub.2]
        rw [mkPiecewiseConstantSchedule_profile_of_mem s c ord p hmono j hr,
          hinact j r (hr.1.trans_lt hr.2) hnot, zero_div]
      · push Not at hmem; exact mkPiecewiseConstantSchedule_profile_of_notMem s c ord p j hmem
    · rcases Set.mem_iUnion.mp (active_Ico_subset_iUnion_resourceInterval hmono j ht) with ⟨r, hr⟩
      have hact : JobActiveInInterval ord j r := by
        by_contra hnot
        exact Set.disjoint_left.mp
          (disjoint_resourceInterval_of_not_jobActiveInInterval hmono hnot) hr ht
      have hb := hact_bds j r (hr.1.trans_lt hr.2) hact
      have hpos := sub_pos.mpr (hr.1.trans_lt hr.2)
      rw [mkPiecewiseConstantSchedule_profile_of_mem s c ord p hmono j hr]
      exact ⟨(le_div_iff₀ hpos).mpr hb.1, (div_le_iff₀ hpos).mpr hb.2⟩
    · by_cases hmem : ∃ r, t ∈ resourceInterval ord S r
      · rcases hmem with ⟨r, hr⟩
        have hsum : (∑ j, S.profile j t) =
            (∑ j, p j r) / (resourceIntervalRight ord S r - resourceIntervalLeft ord S r) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦
            mkPiecewiseConstantSchedule_profile_of_mem s c ord p hmono j hr
        rw [hsum]; exact (div_le_iff₀ (sub_pos.mpr (hr.1.trans_lt hr.2))).mpr (hcap r)
      · push Not at hmem
        rw [Finset.sum_eq_zero fun j _ ↦
          mkPiecewiseConstantSchedule_profile_of_notMem s c ord p j hmem]
        exact hcap_nn

/-! ### Interval-Averaging Piecewise-Constant Dominance -/

/-- For any feasible schedule `S` compatible with `ord` and attaining value `W` under any objective
`obj` of start and completion times, there exists a feasible schedule `S'` with identical start and
completion times, following `ord`, attaining `W`, and constant on every resource interval. -/
theorem exists_constantOnResourceIntervals_schedule {n k : ℕ}
    (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (obj : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (S : ContinuousSchedule n) (W : ℝ)
    (hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S)
    (hobj : obj S.startTime S.completionTime = W) :
    ∃ S' : ContinuousSchedule n, IsFeasibleSchedule inst S' ∧ FollowsEventOrder cost ord S' ∧
      obj S'.startTime S'.completionTime = W ∧ IsConstantOnResourceIntervals ord S' ∧
      S'.startTime = S.startTime ∧ S'.completionTime = S.completionTime := by
  let p : Fin n → Fin (2 * n - 1) → ℝ := fun j r ↦ ∫ τ in resourceInterval ord S r, S.profile j τ
  let S' := mkPiecewiseConstantSchedule S.startTime S.completionTime ord p
  have hord' : FollowsEventOrder cost ord S' := hord.of_eq_times rfl rfl
  have hmono' := hord'.plannableTime_mono
  have hmono := hord.plannableTime_mono
  have hptime : plannableTime S' = plannableTime S := by funext u; cases u <;> rfl
  have hleft : resourceIntervalLeft ord S' = resourceIntervalLeft ord S := by
    funext r; simp only [resourceIntervalLeft_def, hptime]
  have hright : resourceIntervalRight ord S' = resourceIntervalRight ord S := by
    funext r; simp only [resourceIntervalRight_def, hptime]
  have hdeg : ∀ j r,
      resourceIntervalRight ord S' r ≤ resourceIntervalLeft ord S' r → p j r = 0 := by
    intro j r hle; rw [hleft, hright] at hle; dsimp only [p]
    rw [resourceInterval_def, Set.Ico_eq_empty (not_lt_of_ge hle), MeasureTheory.setIntegral_empty]
  refine ⟨S', ?_, hord', hobj, isConstantOnResourceIntervals_mkPiecewiseConstantSchedule
    S.startTime S.completionTime ord p hmono', rfl, rfl⟩
  rw [isFeasibleSchedule_mkPiecewiseConstantSchedule_iff inst S.startTime S.completionTime
    ord p hmono' hdeg]
  refine ⟨hfeas.capacity_nonneg, hfeas.start_le_completion, hfeas.release_le_start,
    hfeas.completion_le_deadline, fun j ↦ ?_, fun j r _ hnot ↦ ?_, fun j r _ hact ↦ ?_, fun r ↦ ?_⟩
  · have hn : 1 ≤ n := Nat.one_le_of_lt ((Nat.zero_le j.1).trans_lt j.2)
    have hunion : (∑ r, p j r) = ∫ τ in ⋃ r, resourceInterval ord S r, S.profile j τ :=
      (MeasureTheory.integral_iUnion_fintype (measurableSet_resourceInterval ord S)
        (pairwise_disjoint_resourceInterval hmono)
        fun _ ↦ (hfeas.integrable_profile j).integrableOn).symm
    have hsub := active_Ico_subset_iUnion_resourceInterval hmono j
    rw [hunion, iUnion_resourceInterval_eq_Ico hn hmono]
    rw [iUnion_resourceInterval_eq_Ico hn hmono] at hsub
    let big := Set.Ico (plannableTime S (plannableOrder ord ⟨0, by omega⟩))
      (plannableTime S (plannableOrder ord ⟨2 * n - 1, by omega⟩))
    have hbig_compl : (∫ τ in bigᶜ, S.profile j τ) = 0 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico.compl
        fun τ hτ ↦ hfeas.zero_of_notMem_Ico j fun hm ↦ hτ (hsub hm)]; simp
    have hadd := MeasureTheory.integral_add_compl (s := big) measurableSet_Ico
      (hfeas.integrable_profile j)
    rwa [hbig_compl, add_zero, hfeas.total_energy j] at hadd
  · change (∫ τ in resourceInterval ord S r, S.profile j τ) = 0
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_resourceInterval ord S r) fun τ hτ ↦
      hfeas.zero_of_notMem_Ico j <| Set.disjoint_left.mp
        (disjoint_resourceInterval_of_not_jobActiveInInterval hmono hnot) hτ]; simp
  · change inst.lowerRate j * (resourceIntervalRight ord S' r - resourceIntervalLeft ord S' r) ≤
        p j r ∧
      p j r ≤ inst.upperRate j * (resourceIntervalRight ord S' r - resourceIntervalLeft ord S' r)
    rw [hleft, hright]; have hsub := hact.subset_Ico hmono
    exact ⟨mul_sub_le_setIntegral_Ico (resourceIntervalLeft_le_right_of_mono hmono r)
        (hfeas.integrable_profile j).integrableOn fun _ hτ ↦ hfeas.lowerRate_le_profile j (hsub hτ),
      setIntegral_Ico_le_mul_sub (resourceIntervalLeft_le_right_of_mono hmono r)
        (hfeas.integrable_profile j).integrableOn fun _ hτ ↦ hfeas.profile_le_upperRate j (hsub hτ)⟩
  · change (∑ j, p j r) ≤
      inst.capacity * (resourceIntervalRight ord S' r - resourceIntervalLeft ord S' r)
    rw [hleft, hright, ← MeasureTheory.integral_finsetSum Finset.univ
      fun j _ ↦ (hfeas.integrable_profile j).integrableOn]
    exact setIntegral_Ico_le_mul_sub (resourceIntervalLeft_le_right_of_mono hmono r)
      (MeasureTheory.integrable_finsetSum Finset.univ
        fun j _ ↦ (hfeas.integrable_profile j).integrableOn)
      fun τ _ ↦ hfeas.sum_profile_le_capacity τ

/-- Piecewise-constant dominance specialized to `totalStepCost`. -/
theorem exists_constantOnResourceIntervals_stepCost {n k : ℕ}
    (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (S : ContinuousSchedule n) (W : ℝ)
    (hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S)
    (hcost : totalStepCost cost S = W) :
    ∃ S' : ContinuousSchedule n, IsFeasibleSchedule inst S' ∧ FollowsEventOrder cost ord S' ∧
      totalStepCost cost S' = W ∧ IsConstantOnResourceIntervals ord S' ∧
      S'.startTime = S.startTime ∧ S'.completionTime = S.completionTime :=
  exists_constantOnResourceIntervals_schedule inst cost ord
    (fun _ c ↦ ∑ j, jobStepCost cost j (c j)) S W hfeas hord hcost

/-! ### Three-Job Benchmark Instance and Non-Constant Ramp Schedule -/

/-- Three-job benchmark `GCECSPInstance` with shared resource capacity `50` and job parameters
`(70, 0, 3, 10, 30)`, `(20, 1, 3, 10, 40)`, and `(45, 2.5, 4, 10, 50)`. -/
noncomputable def figure1Instance : GCECSPInstance 3 where
  capacity := 50
  energyReq j := match j.1 with | 0 => 70 | 1 => 20 | _ => 45
  releaseTime j := match j.1 with | 0 => 0 | 1 => 1 | _ => 5 / 2
  deadline j := match j.1 with | 0 => 3 | 1 => 3 | _ => 4
  lowerRate _ := 10
  upperRate j := match j.1 with | 0 => 30 | 1 => 40 | _ => 50

/-- Three-piece step-wise cost parameters (`k = 3`, two jump points per job) for
`figure1Instance`. -/
noncomputable def figure1CostParams : StepwiseCostParams 3 3 where
  jumpPoint j m := match j.1, m.1 with
    | 0, 0 => 5 / 2 | 0, _ => 14 / 5 | 1, 0 => 2 | 1, _ => 5 / 2 | _, 0 => 7 / 2 | _, _ => 19 / 5
  weight j l := match j.1, l.1 with
    | 0, 0 => 1 | 0, 1 => 2 | 0, _ => 3 | 1, 0 => 1 | 1, 1 => 2 | 1, _ => 2
    | _, 0 => 2 | _, 1 => 1 | _, _ => 3

/-- Continuous-time schedule on `figure1Instance` where job `0` follows a linear ramp `20 + 6 * t`
on `[0, 1)` and `23.5` on `[1, 3)`, job `1` consumes `20` on `[1, 2)`, and job `2` consumes `25`
on `[2.5, 3)` and `32.5` on `[3, 4)`. -/
noncomputable def figure1RampSchedule : ContinuousSchedule 3 where
  startTime j := match j.1 with | 0 => 0 | 1 => 1 | _ => 5 / 2
  completionTime j := match j.1 with | 0 => 3 | 1 => 2 | _ => 4
  profile j := match j.1 with
    | 0 => fun t ↦ Set.indicator (Set.Ico (0 : ℝ) 1) (fun τ ↦ 20 + 6 * τ) t +
        Set.indicator (Set.Ico (1 : ℝ) 3) (fun _ ↦ (47 : ℝ) / 2) t
    | 1 => Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ ↦ (20 : ℝ))
    | _ => fun t ↦ Set.indicator (Set.Ico (5 / 2 : ℝ) 3) (fun _ ↦ (25 : ℝ)) t +
        Set.indicator (Set.Ico (3 : ℝ) 4) (fun _ ↦ (65 : ℝ) / 2) t

/-- Event order of `Event 3 3` compatible with `figure1CostParams` and `figure1RampSchedule`. -/
def figure1EventOrder : EventOrder 3 3 where
  toFun e := match e.1 with
    | 0 => .start 0 | 1 => .start 1 | 2 => .completion 1 | 3 => .jump 1 0
    | 4 => .jump 0 0 | 5 => .jump 1 1 | 6 => .start 2 | 7 => .jump 0 1
    | 8 => .completion 0 | 9 => .jump 2 0 | 10 => .jump 2 1 | _ => .completion 2
  invFun ev := match ev with
    | .start ⟨0, _⟩ => 0 | .start ⟨1, _⟩ => 1 | .start _ => 6
    | .completion ⟨0, _⟩ => 8 | .completion ⟨1, _⟩ => 2 | .completion _ => 11
    | .jump ⟨0, _⟩ ⟨0, _⟩ => 4 | .jump ⟨0, _⟩ _ => 7 | .jump ⟨1, _⟩ ⟨0, _⟩ => 3
    | .jump ⟨1, _⟩ _ => 5 | .jump _ ⟨0, _⟩ => 9 | .jump _ _ => 10
  left_inv e := by fin_cases e <;> rfl
  right_inv ev := by
    rcases ev with j | j | ⟨j, m⟩
    · fin_cases j <;> rfl
    · fin_cases j <;> rfl
    · fin_cases j <;> fin_cases m <;> rfl

/-- `figure1Instance` satisfies `IsStrictlyWellFormed`. -/
theorem isStrictlyWellFormed_figure1Instance : IsStrictlyWellFormed figure1Instance := by
  rw [isStrictlyWellFormed_iff]
  refine ⟨by norm_num [figure1Instance], fun j ↦ ?_⟩
  fin_cases j <;> norm_num [figure1Instance]

/-- `figure1CostParams` satisfies `IsWellFormedCost` with respect to `figure1Instance`. -/
theorem isWellFormedCost_figure1CostParams :
    IsWellFormedCost figure1Instance figure1CostParams := by
  rw [isWellFormedCost_iff]
  refine ⟨by omega, fun j l ↦ ?_, fun j a b hab ↦ ?_, fun j m ↦ ?_⟩
  · fin_cases j <;> fin_cases l <;> norm_num [figure1CostParams]
  · fin_cases j <;> fin_cases a <;> fin_cases b <;>
      first | (exfalso; revert hab; decide) | norm_num [figure1CostParams]
  · fin_cases j <;> fin_cases m <;> norm_num [figure1Instance, figure1CostParams]

private lemma integrable_indicator_Ico_const (a b c : ℝ) :
    MeasureTheory.Integrable (Set.indicator (Set.Ico a b) (fun _ ↦ c)) :=
  (MeasureTheory.integrable_indicator_iff measurableSet_Ico).mpr <|
    MeasureTheory.integrableOn_const (by simp [Real.volume_Ico]) (by simp)

private lemma integral_indicator_Ico_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ t, Set.indicator (Set.Ico a b) (fun _ ↦ c) t) = (b - a) * c := by
  rw [MeasureTheory.integral_indicator_const c measurableSet_Ico, smul_eq_mul,
    Real.volume_real_Ico_of_le hab]

private lemma integrable_ramp_piece :
    MeasureTheory.Integrable (Set.indicator (Set.Ico (0 : ℝ) 1) (fun τ ↦ 20 + 6 * τ)) :=
  (MeasureTheory.integrable_indicator_iff measurableSet_Ico).mpr <|
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ico_subset_Icc_self

private lemma integral_ramp_piece :
    (∫ t, Set.indicator (Set.Ico (0 : ℝ) 1) (fun τ ↦ 20 + 6 * τ) t) = 23 := by
  have hint : IntervalIntegrable (fun τ : ℝ ↦ (6 : ℝ) * τ) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add intervalIntegrable_const hint,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]; norm_num

/-- `figure1RampSchedule` is a feasible continuous-time schedule for `figure1Instance`. -/
theorem isFeasibleSchedule_figure1RampSchedule :
    IsFeasibleSchedule figure1Instance figure1RampSchedule := by
  rw [isFeasibleSchedule_iff]
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [figure1RampSchedule], fun j ↦ ?_, fun j ↦ ?_,
    fun j ↦ by fin_cases j <;> norm_num [figure1Instance, figure1RampSchedule],
    fun j ↦ by fin_cases j <;> norm_num [figure1Instance, figure1RampSchedule],
    fun j t hout ↦ ?_, fun j t ht ↦ ?_, fun t ↦ ?_⟩
  · fin_cases j
    · exact integrable_ramp_piece.add (integrable_indicator_Ico_const 1 3 (47 / 2))
    · exact integrable_indicator_Ico_const 1 2 20
    · exact (integrable_indicator_Ico_const (5 / 2) 3 25).add
        (integrable_indicator_Ico_const 3 4 (65 / 2))
  · fin_cases j
    · change (∫ t, (Set.indicator (Set.Ico (0 : ℝ) 1) (fun τ ↦ 20 + 6 * τ) t +
          Set.indicator (Set.Ico (1 : ℝ) 3) (fun _ ↦ (47 : ℝ) / 2) t)) = 70
      rw [MeasureTheory.integral_add integrable_ramp_piece
        (integrable_indicator_Ico_const 1 3 (47 / 2)),
        integral_ramp_piece, integral_indicator_Ico_const (by norm_num) (47 / 2)]; norm_num
    · change (∫ t, Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ ↦ (20 : ℝ)) t) = 20
      rw [integral_indicator_Ico_const (by norm_num) 20]; norm_num
    · change (∫ t, (Set.indicator (Set.Ico (5 / 2 : ℝ) 3) (fun _ ↦ (25 : ℝ)) t +
          Set.indicator (Set.Ico (3 : ℝ) 4) (fun _ ↦ (65 : ℝ) / 2) t)) = 45
      rw [MeasureTheory.integral_add (integrable_indicator_Ico_const (5 / 2) 3 25)
        (integrable_indicator_Ico_const 3 4 (65 / 2)),
        integral_indicator_Ico_const (by norm_num) 25,
        integral_indicator_Ico_const (by norm_num) (65 / 2)]; norm_num
  · fin_cases j <;>
      simp only [figure1RampSchedule, Set.indicator_apply, Set.mem_Ico] at hout ⊢ <;>
      split_ifs <;> rcases hout with h | h <;> linarith
  · fin_cases j <;>
      simp only [figure1Instance, figure1RampSchedule, Set.mem_Ico, Set.indicator_apply] at ht ⊢
    · rcases lt_or_ge t 1 with h1 | h1 <;> split_ifs <;>
        first | tauto | exact ⟨by linarith, by linarith⟩
    · split_ifs; norm_num
    · rcases lt_or_ge t 3 with h3 | h3 <;> split_ifs <;>
        first | tauto | exact ⟨by linarith, by linarith⟩
  · rw [Fin.sum_univ_three]; simp only [figure1Instance, figure1RampSchedule, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, Set.indicator_apply, Set.mem_Ico]
    split_ifs <;> linarith

private lemma eventAtPos_time_figure1 (e : Fin 12) :
    eventTime figure1CostParams figure1RampSchedule (eventAtPos figure1EventOrder e) =
      match e.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 5 / 2 | 5 => 5 / 2 | 6 => 5 / 2
      | 7 => 14 / 5 | 8 => 3 | 9 => 7 / 2 | 10 => 19 / 5 | _ => 4 := by fin_cases e <;> rfl

/-- `figure1RampSchedule` follows `figure1EventOrder` under `figure1CostParams`. -/
theorem followsEventOrder_figure1RampSchedule :
    FollowsEventOrder figure1CostParams figure1EventOrder figure1RampSchedule := by
  have hmono : Monotone (fun e : Fin 12 ↦
      eventTime figure1CostParams figure1RampSchedule (eventAtPos figure1EventOrder e)) := by
    intro a b hab; dsimp only; rw [eventAtPos_time_figure1 a, eventAtPos_time_figure1 b]
    fin_cases a <;> fin_cases b <;> first | (exfalso; revert hab; decide) | norm_num
  intro u v huv; simpa using hmono huv.le

/-- `figure1RampSchedule` strictly respects all jump points in `figure1EventOrder`. -/
theorem strictlyFollowsJumps_figure1RampSchedule :
    StrictlyFollowsJumps figure1CostParams figure1EventOrder figure1RampSchedule := by
  intro j m hpos; fin_cases j <;> fin_cases m <;>
    first | (exfalso; revert hpos; decide) | norm_num [figure1CostParams, figure1RampSchedule]

private def figure1PlannableEquiv : Fin (2 * 3) ≃ PlannableEvent 3 where
  toFun a := match a.1 with
    | 0 => .start 0 | 1 => .start 1 | 2 => .completion 1
    | 3 => .start 2 | 4 => .completion 0 | _ => .completion 2
  invFun
    | .start ⟨0, _⟩ => 0 | .start ⟨1, _⟩ => 1 | .start _ => 3
    | .completion ⟨0, _⟩ => 4 | .completion ⟨1, _⟩ => 2 | .completion _ => 5
  left_inv a := by fin_cases a <;> rfl
  right_inv u := by rcases u with j | j <;> fin_cases j <;> rfl

private lemma plannableOrder_figure1 : plannableOrder figure1EventOrder = figure1PlannableEquiv :=
  (plannableOrder_unique figure1EventOrder figure1PlannableEquiv fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | (exfalso; revert hab; decide) | decide).symm

/-- `figure1RampSchedule` is genuinely non-constant on resource intervals: its consumption rate
for job `0` varies strictly along the first resource interval `[0, 1)`. -/
theorem not_isConstantOnResourceIntervals_figure1RampSchedule :
    ¬ IsConstantOnResourceIntervals figure1EventOrder figure1RampSchedule := by
  intro hconst; rcases hconst 0 0 with ⟨c, hc⟩
  have hint : resourceInterval figure1EventOrder figure1RampSchedule 0 = Set.Ico (0 : ℝ) 1 := by
    simp only [resourceInterval_def, resourceIntervalLeft_def, resourceIntervalRight_def,
      plannableOrder_figure1]; rfl
  have h0 := hc 0 (by rw [hint]; norm_num)
  have hhalf := hc (1 / 2) (by rw [hint]; norm_num)
  simp only [figure1RampSchedule, Fin.isValue, Fin.val_zero,
    Set.indicator_apply, Set.mem_Ico] at h0 hhalf
  norm_num at h0 hhalf; linarith

/-- Concrete realization of interval-averaging dominance on `figure1Instance`: there exists a
feasible schedule `S'` following `figure1EventOrder` with constant consumption rates on all
resource intervals and identical `totalStepCost` to `figure1RampSchedule`. -/
theorem exists_constant_schedule_figure1 :
    ∃ S' : ContinuousSchedule 3, IsFeasibleSchedule figure1Instance S' ∧
      FollowsEventOrder figure1CostParams figure1EventOrder S' ∧
      totalStepCost figure1CostParams S' = totalStepCost figure1CostParams figure1RampSchedule ∧
      IsConstantOnResourceIntervals figure1EventOrder S' := by
  rcases exists_constantOnResourceIntervals_stepCost figure1Instance figure1CostParams
      figure1EventOrder figure1RampSchedule (totalStepCost figure1CostParams figure1RampSchedule)
      isFeasibleSchedule_figure1RampSchedule followsEventOrder_figure1RampSchedule rfl with
    ⟨S', hfeas', hord', hcost', hconst', _, _⟩
  exact ⟨S', hfeas', hord', hcost', hconst'⟩

end Papers.arxiv_2403_03039
