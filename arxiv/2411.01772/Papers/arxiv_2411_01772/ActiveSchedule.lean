module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilan Shen, Boyang Li, Xi Zhang, "Joint
   optimization for production operations considering reworking", arXiv:2411.01772,
   https://arxiv.org/abs/2411.01772v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01772.Model
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Evaluation Fitness and Zero-Idle Active Schedule Dominance

Formalizes Section 5.2 and Appendix C of *Joint optimization for production operations considering
reworking* (`arXiv:2411.01772`):

1. **Online evaluation module fitness (`evalFitness`)**:
   Defines `f^{(eva)} = 1 / ((∑ l ∈ L, C_l^{m,o}) * (∑ l ∈ L, T_l^o) * d^o)` from Equation
   `(36)`, together with nonnegativity, positivity, and guarded antitonicity lemmas.
2. **Parallel-machine active schedule model**:
   Models an unrelated parallel-machine system (`ParallelSystem`) with nominal processing times
   `O > 0`, deterioration sensitivity `η ≥ 0`, initial machine degradation `W0 k ≥ 0`, nonnegative
   monotone job-processing degradation increments `degStep` on `[0, ∞)`, and nonnegative monotone
   idle-time environmental drift `idleDrift` on `[0, ∞)` satisfying `idleDrift k 0 = 0`.
   Schedules (`ParallelSchedule`) specify per-machine finite `List`s of job steps with nonnegative
   idle gaps and optional nonnegative maintenance durations.
3. **Lemma 1 (zero-idle active schedule dominance)**:
   Defines `toActiveSchedule` (setting all idle gaps to `0` while preserving job sequences and
   maintenance durations) and proves under standard Lean axioms that:
   - every job's start time (`active_startTime_le`), pre-job degradation (`active_degBefore_le`),
     actual processing time (`active_procTime_le`), and completion time (`active_compTime_le`) are
     non-increasing under `toActiveSchedule`;
   - machine final degradation (`active_finalDeg_le`) and global makespan (`active_makespan_le`)
     are non-increasing under `toActiveSchedule`;
   - any set of schedules closed under `toActiveSchedule` that attains a minimum makespan attains
     it at a zero-idle schedule (`exists_zeroIdle_isMinOn_makespan`), and on fixed job/maintenance
     sequences `toActiveSchedule` is unconditionally optimal (`toActiveSchedule_isMinOn_fixedSeq`).
4. **Bridge to `QRPSchedule` and concrete 2-machine, 4-job witness**:
   Connects the MILP disjunctive timing constraint `timing_seq` in `IsFeasibleQRPSchedule` to the
   tight zero-idle start-time recurrence (`qrp_timing_seq_tight_gap`, `qrpChainTightStart_le`), and
   instantiates a concrete 2-machine, 4-job schedule demonstrating strict improvement in both
   makespan and final degradation when positive inter-job idle time is removed
   (`exists_strict_makespan_improvement_zeroIdle`).

## Main declarations

- `Papers.arxiv_2411_01772.evalFitness`, `Papers.arxiv_2411_01772.evalFitness_nonneg`,
  `Papers.arxiv_2411_01772.evalFitness_antitone`.
- `Papers.arxiv_2411_01772.ParallelSystem`, `Papers.arxiv_2411_01772.JobStep`,
  `Papers.arxiv_2411_01772.ParallelSchedule`, `Papers.arxiv_2411_01772.IsZeroIdle`,
  `Papers.arxiv_2411_01772.toActiveSchedule`.
- `Papers.arxiv_2411_01772.startTimeAt`, `Papers.arxiv_2411_01772.degBeforeAt`,
  `Papers.arxiv_2411_01772.procTimeAt`, `Papers.arxiv_2411_01772.compTimeAt`,
  `Papers.arxiv_2411_01772.machineCompTime`, `Papers.arxiv_2411_01772.machineFinalDeg`,
  `Papers.arxiv_2411_01772.scheduleMakespan`.
- `Papers.arxiv_2411_01772.active_startTime_le`,
  `Papers.arxiv_2411_01772.active_degBefore_le`,
  `Papers.arxiv_2411_01772.active_procTime_le`, `Papers.arxiv_2411_01772.active_compTime_le`,
  `Papers.arxiv_2411_01772.active_finalDeg_le`, `Papers.arxiv_2411_01772.active_makespan_le`,
  `Papers.arxiv_2411_01772.exists_zeroIdle_isMinOn_makespan`,
  `Papers.arxiv_2411_01772.toActiveSchedule_isMinOn_fixedSeq`.
- `Papers.arxiv_2411_01772.qrpMaintDur`,
  `Papers.arxiv_2411_01772.qrp_timing_seq_tight_gap`,
  `Papers.arxiv_2411_01772.qrpChainTightStart`,
  `Papers.arxiv_2411_01772.qrpChainTightStart_le`,
  `Papers.arxiv_2411_01772.exists_strict_makespan_improvement_zeroIdle`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_01772

open scoped BigOperators

/-! ### Online Evaluation Module Fitness -/

/-- Evaluation module fitness `1 / ((∑ l ∈ L, Cmo l) * (∑ l ∈ L, To l) * dev)` measuring
inverse cumulative maintenance cost, time cost, and schedule deviation over rescheduling rounds
`L`. -/
def evalFitness {ι : Type*} (L : Finset ι) (Cmo To : ι → ℝ) (dev : ℝ) : ℝ :=
  1 / ((∑ l ∈ L, Cmo l) * (∑ l ∈ L, To l) * dev)

lemma evalFitness_def {ι : Type*} (L : Finset ι) (Cmo To : ι → ℝ) (dev : ℝ) :
    evalFitness L Cmo To dev = 1 / ((∑ l ∈ L, Cmo l) * (∑ l ∈ L, To l) * dev) := rfl

@[simp]
lemma evalFitness_dev_zero {ι : Type*} (L : Finset ι) (Cmo To : ι → ℝ) :
    evalFitness L Cmo To 0 = 0 := by
  simp [evalFitness]

@[simp]
lemma evalFitness_empty {ι : Type*} (Cmo To : ι → ℝ) (dev : ℝ) :
    evalFitness (∅ : Finset ι) Cmo To dev = 0 := by
  simp [evalFitness]

lemma evalFitness_nonneg {ι : Type*} {L : Finset ι} {Cmo To : ι → ℝ} {dev : ℝ}
    (hC : 0 ≤ ∑ l ∈ L, Cmo l) (hT : 0 ≤ ∑ l ∈ L, To l) (hdev : 0 ≤ dev) :
    0 ≤ evalFitness L Cmo To dev := by
  rw [evalFitness_def]
  positivity

lemma evalFitness_nonneg_of_mem {ι : Type*} {L : Finset ι} {Cmo To : ι → ℝ} {dev : ℝ}
    (hC : ∀ l ∈ L, 0 ≤ Cmo l) (hT : ∀ l ∈ L, 0 ≤ To l) (hdev : 0 ≤ dev) :
    0 ≤ evalFitness L Cmo To dev :=
  evalFitness_nonneg (Finset.sum_nonneg hC) (Finset.sum_nonneg hT) hdev

lemma evalFitness_pos {ι : Type*} {L : Finset ι} {Cmo To : ι → ℝ} {dev : ℝ}
    (hC : 0 < ∑ l ∈ L, Cmo l) (hT : 0 < ∑ l ∈ L, To l) (hdev : 0 < dev) :
    0 < evalFitness L Cmo To dev := by
  rw [evalFitness_def]
  exact one_div_pos.mpr (mul_pos (mul_pos hC hT) hdev)

/-- Antitonicity of `evalFitness` with respect to round-wise maintenance costs, time costs, and
schedule deviation when the baseline denominator factors are strictly positive. -/
lemma evalFitness_antitone {ι : Type*} {L : Finset ι}
    {Cmo₁ Cmo₂ To₁ To₂ : ι → ℝ} {dev₁ dev₂ : ℝ}
    (hC₁ : 0 < ∑ l ∈ L, Cmo₁ l) (hT₁ : 0 < ∑ l ∈ L, To₁ l) (hdev₁ : 0 < dev₁)
    (hC : ∀ l ∈ L, Cmo₁ l ≤ Cmo₂ l) (hT : ∀ l ∈ L, To₁ l ≤ To₂ l) (hdev : dev₁ ≤ dev₂) :
    evalFitness L Cmo₂ To₂ dev₂ ≤ evalFitness L Cmo₁ To₁ dev₁ := by
  rw [evalFitness_def, evalFitness_def]
  have hsumC : ∑ l ∈ L, Cmo₁ l ≤ ∑ l ∈ L, Cmo₂ l := Finset.sum_le_sum hC
  have hsumT : ∑ l ∈ L, To₁ l ≤ ∑ l ∈ L, To₂ l := Finset.sum_le_sum hT
  have hC₂ : 0 ≤ ∑ l ∈ L, Cmo₂ l := hC₁.le.trans hsumC
  have hT₂ : 0 ≤ ∑ l ∈ L, To₂ l := hT₁.le.trans hsumT
  have hden₁ : 0 < (∑ l ∈ L, Cmo₁ l) * (∑ l ∈ L, To₁ l) * dev₁ := by positivity
  have hden_le : (∑ l ∈ L, Cmo₁ l) * (∑ l ∈ L, To₁ l) * dev₁ ≤
      (∑ l ∈ L, Cmo₂ l) * (∑ l ∈ L, To₂ l) * dev₂ :=
    mul_le_mul (mul_le_mul hsumC hsumT hT₁.le hC₂) hdev hdev₁.le (mul_nonneg hC₂ hT₂)
  exact one_div_le_one_div_of_le hden₁ hden_le

/-- Antitonicity of `evalFitness` in the schedule deviation `dev` on `(0, ∞)`. -/
lemma evalFitness_antitoneOn_dev {ι : Type*} (L : Finset ι) (Cmo To : ι → ℝ)
    (hC : 0 < ∑ l ∈ L, Cmo l) (hT : 0 < ∑ l ∈ L, To l) :
    AntitoneOn (evalFitness L Cmo To) (Set.Ioi 0) :=
  fun _ hd₁ _ _ hle ↦
    evalFitness_antitone hC hT hd₁ (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hle

/-! ### Parallel-Machine Active Schedule Model -/

/-- Unrelated parallel-machine system with state-dependent processing times, nonnegative monotone
job-processing degradation increments on `[0, ∞)`, and nonnegative monotone environmental drift on
`[0, ∞)` during idle intervals. -/
structure ParallelSystem (J K : Type*) where
  /-- Nominal processing time `O_{i,k} > 0` of job `i` on machine `k`. -/
  O : J → K → ℝ
  O_pos : ∀ i k, 0 < O i k
  /-- Deterioration sensitivity `η ≥ 0` in `O_{i,k} (1 + η W)`. -/
  η : ℝ
  η_nonneg : 0 ≤ η
  /-- Initial machine degradation state `W_k^0 ≥ 0`. -/
  W0 : K → ℝ
  W0_nonneg : ∀ k, 0 ≤ W0 k
  /-- Machine degradation increment caused by processing job `i` on machine `k` for duration
  `p ≥ 0`. -/
  degStep : J → K → ℝ → ℝ
  degStep_nonneg : ∀ i k p, 0 ≤ p → 0 ≤ degStep i k p
  degStep_mono : ∀ i k, MonotoneOn (degStep i k) (Set.Ici 0)
  /-- Environmental degradation drift on machine `k` over an idle gap `g ≥ 0`. -/
  idleDrift : K → ℝ → ℝ
  idleDrift_zero : ∀ k, idleDrift k 0 = 0
  idleDrift_nonneg : ∀ k g, 0 ≤ g → 0 ≤ idleDrift k g
  idleDrift_mono : ∀ k, MonotoneOn (idleDrift k) (Set.Ici 0)

/-- A single scheduled job slot on a machine, specifying the job index, the idle gap immediately
before starting the job, and the optional maintenance duration immediately after completion. -/
@[ext]
structure JobStep (J : Type*) where
  /-- Job identifier. -/
  job : J
  /-- Idle time inserted immediately before starting this job. -/
  gapBefore : ℝ
  /-- Maintenance duration performed immediately after completing this job. -/
  maintAfter : ℝ

/-- Parallel-machine schedule assigning to each machine `k : K` a finite ordered `List` of job
steps with nonnegative idle gaps and maintenance durations. -/
@[ext]
structure ParallelSchedule (J K : Type*) where
  /-- Ordered list of scheduled job steps on machine `k`. -/
  steps : K → List (JobStep J)
  gapBefore_nonneg : ∀ k, ∀ s ∈ steps k, 0 ≤ s.gapBefore
  maintAfter_nonneg : ∀ k, ∀ s ∈ steps k, 0 ≤ s.maintAfter

/-- Ordered sequence of job identifiers assigned to machine `k`. -/
def jobSeq {J K : Type*} (sch : ParallelSchedule J K) (k : K) : List J :=
  (sch.steps k).map JobStep.job

/-- Ordered sequence of post-job maintenance durations on machine `k`. -/
def maintSeq {J K : Type*} (sch : ParallelSchedule J K) (k : K) : List ℝ :=
  (sch.steps k).map JobStep.maintAfter

/-- Ordered sequence of `(job, maintAfter)` pairs on machine `k`. -/
def jobMaintSeq {J K : Type*} (sch : ParallelSchedule J K) (k : K) : List (J × ℝ) :=
  (sch.steps k).map fun s ↦ (s.job, s.maintAfter)

/-- Predicate stating that a parallel schedule inserts zero idle gaps on every machine. -/
def IsZeroIdle {J K : Type*} (sch : ParallelSchedule J K) : Prop :=
  ∀ k, ∀ s ∈ sch.steps k, s.gapBefore = 0

lemma isZeroIdle_def {J K : Type*} (sch : ParallelSchedule J K) :
    IsZeroIdle sch ↔ ∀ k, ∀ s ∈ sch.steps k, s.gapBefore = 0 := Iff.rfl

/-- Active (zero-idle) transformation replacing every idle gap `gapBefore` with `0` while
preserving all machine assignments, job sequences, and maintenance durations. -/
def toActiveSchedule {J K : Type*} (sch : ParallelSchedule J K) : ParallelSchedule J K where
  steps k := (sch.steps k).map fun s ↦ { s with gapBefore := 0 }
  gapBefore_nonneg k s hs := by
    rcases List.mem_map.mp hs with ⟨s₀, _, rfl⟩
    exact le_rfl
  maintAfter_nonneg k s hs := by
    rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
    exact sch.maintAfter_nonneg k s₀ hs₀

@[simp]
lemma toActiveSchedule_steps_length {J K : Type*} (sch : ParallelSchedule J K) (k : K) :
    ((toActiveSchedule sch).steps k).length = (sch.steps k).length := by
  simp [toActiveSchedule]

@[simp]
lemma jobSeq_toActiveSchedule {J K : Type*} (sch : ParallelSchedule J K) (k : K) :
    jobSeq (toActiveSchedule sch) k = jobSeq sch k := by
  simp [jobSeq, toActiveSchedule, List.map_map, Function.comp_def]

@[simp]
lemma maintSeq_toActiveSchedule {J K : Type*} (sch : ParallelSchedule J K) (k : K) :
    maintSeq (toActiveSchedule sch) k = maintSeq sch k := by
  simp [maintSeq, toActiveSchedule, List.map_map, Function.comp_def]

@[simp]
lemma jobMaintSeq_toActiveSchedule {J K : Type*} (sch : ParallelSchedule J K) (k : K) :
    jobMaintSeq (toActiveSchedule sch) k = jobMaintSeq sch k := by
  simp [jobMaintSeq, toActiveSchedule, List.map_map, Function.comp_def]

@[simp]
lemma isZeroIdle_toActiveSchedule {J K : Type*} (sch : ParallelSchedule J K) :
    IsZeroIdle (toActiveSchedule sch) := by
  intro k s hs
  rcases List.mem_map.mp hs with ⟨s₀, _, rfl⟩
  rfl

@[simp]
lemma toActiveSchedule_idempotent {J K : Type*} (sch : ParallelSchedule J K) :
    toActiveSchedule (toActiveSchedule sch) = toActiveSchedule sch := by
  refine ParallelSchedule.ext (funext fun k ↦ ?_)
  simp [toActiveSchedule, List.map_map, Function.comp_def]

lemma toActiveSchedule_eq_self_of_isZeroIdle {J K : Type*} {sch : ParallelSchedule J K}
    (hz : IsZeroIdle sch) : toActiveSchedule sch = sch := by
  refine ParallelSchedule.ext (funext fun k ↦ ?_)
  refine List.ext_getElem (toActiveSchedule_steps_length sch k) fun i hi _ ↦ ?_
  have hi' : i < (sch.steps k).length := by simpa using hi
  simp only [toActiveSchedule, List.getElem_map]
  ext
  · rfl
  · exact (hz k _ (List.getElem_mem hi')).symm
  · rfl

lemma toActiveSchedule_eq_of_jobMaintSeq_eq {J K : Type*} {sch₁ sch₂ : ParallelSchedule J K}
    (hseq : ∀ k, jobMaintSeq sch₁ k = jobMaintSeq sch₂ k) :
    toActiveSchedule sch₁ = toActiveSchedule sch₂ := by
  refine ParallelSchedule.ext (funext fun k ↦ ?_)
  have hlen : (sch₁.steps k).length = (sch₂.steps k).length := by
    simpa [jobMaintSeq] using congrArg List.length (hseq k)
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · simp [hlen]
  · have hi₁' : i < (sch₁.steps k).length := by simpa [toActiveSchedule] using hi₁
    have hi₂' : i < (sch₂.steps k).length := by simpa [toActiveSchedule] using hi₂
    have hel := congrArg (fun l ↦ l[i]?) (hseq k)
    simp only [jobMaintSeq, List.getElem?_map, List.getElem?_eq_getElem hi₁',
      List.getElem?_eq_getElem hi₂', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hel
    simp only [toActiveSchedule, List.getElem_map]
    ext
    · exact hel.1
    · rfl
    · exact hel.2

/-! ### Recursive Schedule Timing, Degradation, and Makespan -/

/-- Single-step state transition `(time, deg) ↦ (nextAvailableTime, degAfter)` for executing step
`s` on machine `k`. -/
def stepAdvance {J K : Type*} (sys : ParallelSystem J K) (k : K)
    (state : ℝ × ℝ) (s : JobStep J) : ℝ × ℝ :=
  let start := state.1 + s.gapBefore
  let degBefore := state.2 + sys.idleDrift k s.gapBefore
  let proc := procTimeOfState (sys.O s.job k) sys.η degBefore
  let comp := start + proc
  let degAfter := degBefore + sys.degStep s.job k proc
  (comp + s.maintAfter, degAfter)

lemma stepAdvance_def {J K : Type*} (sys : ParallelSystem J K) (k : K)
    (state : ℝ × ℝ) (s : JobStep J) :
    stepAdvance sys k state s =
      (state.1 + s.gapBefore +
          procTimeOfState (sys.O s.job k) sys.η (state.2 + sys.idleDrift k s.gapBefore) +
          s.maintAfter,
        state.2 + sys.idleDrift k s.gapBefore +
          sys.degStep s.job k
            (procTimeOfState (sys.O s.job k) sys.η (state.2 + sys.idleDrift k s.gapBefore))) :=
  rfl

/-- Machine clock and degradation state `(availTime, degState)` immediately before step `idx` (or
at completion of all steps once `idx ≥ steps.length`), starting from `(0, sys.W0 k)`. -/
def machineClock {J K : Type*} (sys : ParallelSystem J K) (k : K)
    (steps : List (JobStep J)) : ℕ → ℝ × ℝ
  | 0 => (0, sys.W0 k)
  | idx + 1 =>
    match steps[idx]? with
    | none => machineClock sys k steps idx
    | some s => stepAdvance sys k (machineClock sys k steps idx) s

@[simp]
lemma machineClock_zero {J K : Type*} (sys : ParallelSystem J K) (k : K)
    (steps : List (JobStep J)) : machineClock sys k steps 0 = (0, sys.W0 k) := rfl

lemma machineClock_succ {J K : Type*} (sys : ParallelSystem J K) (k : K)
    (steps : List (JobStep J)) (idx : ℕ) :
    machineClock sys k steps (idx + 1) =
      match steps[idx]? with
      | none => machineClock sys k steps idx
      | some s => stepAdvance sys k (machineClock sys k steps idx) s := rfl

/-- Start time of the job at position `idx` on machine `k`. -/
def startTimeAt {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) (idx : ℕ) : ℝ :=
  (machineClock sys k (sch.steps k) idx).1 +
    match (sch.steps k)[idx]? with
    | some s => s.gapBefore
    | none => 0

lemma startTimeAt_def {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) (idx : ℕ) :
    startTimeAt sys sch k idx =
      (machineClock sys k (sch.steps k) idx).1 +
        match (sch.steps k)[idx]? with
        | some s => s.gapBefore
        | none => 0 := rfl

/-- Pre-job machine degradation state right before processing the job at position `idx` on
machine `k`, incorporating idle-time environmental drift over `gapBefore`. -/
def degBeforeAt {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) (idx : ℕ) : ℝ :=
  (machineClock sys k (sch.steps k) idx).2 +
    match (sch.steps k)[idx]? with
    | some s => sys.idleDrift k s.gapBefore
    | none => 0

lemma degBeforeAt_def {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) (idx : ℕ) :
    degBeforeAt sys sch k idx =
      (machineClock sys k (sch.steps k) idx).2 +
        match (sch.steps k)[idx]? with
        | some s => sys.idleDrift k s.gapBefore
        | none => 0 := rfl

/-- Actual processing time of the job at position `idx` on machine `k`, using the pre-job
degradation state `degBeforeAt`. -/
def procTimeAt {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) (idx : ℕ) : ℝ :=
  match (sch.steps k)[idx]? with
  | some s => procTimeOfState (sys.O s.job k) sys.η (degBeforeAt sys sch k idx)
  | none => 0

lemma procTimeAt_def {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) (idx : ℕ) :
    procTimeAt sys sch k idx =
      match (sch.steps k)[idx]? with
      | some s => procTimeOfState (sys.O s.job k) sys.η (degBeforeAt sys sch k idx)
      | none => 0 := rfl

/-- Completion time of the job at position `idx` on machine `k`. -/
def compTimeAt {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) (idx : ℕ) : ℝ :=
  startTimeAt sys sch k idx + procTimeAt sys sch k idx

lemma compTimeAt_def {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) (idx : ℕ) :
    compTimeAt sys sch k idx = startTimeAt sys sch k idx + procTimeAt sys sch k idx := rfl

/-- Completion time of the last job processed on machine `k` (`0` if machine `k` has no jobs). -/
def machineCompTime {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) : ℝ :=
  match (sch.steps k).length with
  | 0 => 0
  | n + 1 => compTimeAt sys sch k n

lemma machineCompTime_def {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) :
    machineCompTime sys sch k =
      match (sch.steps k).length with
      | 0 => 0
      | n + 1 => compTimeAt sys sch k n := rfl

/-- Final degradation state of machine `k` after processing all scheduled jobs. -/
def machineFinalDeg {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) : ℝ :=
  (machineClock sys k (sch.steps k) (sch.steps k).length).2

lemma machineFinalDeg_def {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) :
    machineFinalDeg sys sch k = (machineClock sys k (sch.steps k) (sch.steps k).length).2 := rfl

/-- Global makespan across all parallel machines. -/
def scheduleMakespan {J K : Type*} [Fintype K] [Nonempty K]
    (sys : ParallelSystem J K) (sch : ParallelSchedule J K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (machineCompTime sys sch)

lemma scheduleMakespan_def {J K : Type*} [Fintype K] [Nonempty K]
    (sys : ParallelSystem J K) (sch : ParallelSchedule J K) :
    scheduleMakespan sys sch = Finset.univ.sup' Finset.univ_nonempty (machineCompTime sys sch) :=
  rfl

lemma machineCompTime_le_scheduleMakespan {J K : Type*} [Fintype K] [Nonempty K]
    (sys : ParallelSystem J K) (sch : ParallelSchedule J K) (k : K) :
    machineCompTime sys sch k ≤ scheduleMakespan sys sch :=
  Finset.le_sup' (machineCompTime sys sch) (Finset.mem_univ k)

lemma scheduleMakespan_le_iff {J K : Type*} [Fintype K] [Nonempty K]
    (sys : ParallelSystem J K) (sch : ParallelSchedule J K) {M : ℝ} :
    scheduleMakespan sys sch ≤ M ↔ ∀ k : K, machineCompTime sys sch k ≤ M := by
  rw [scheduleMakespan_def, Finset.sup'_le_iff]
  simp

/-! ### Nonnegativity, Positivity, and Recurrence Lemmas -/

lemma machineClock_nonneg {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) :
    ∀ idx : ℕ, 0 ≤ (machineClock sys k (sch.steps k) idx).1 ∧
      0 ≤ (machineClock sys k (sch.steps k) idx).2
  | 0 => ⟨le_rfl, sys.W0_nonneg k⟩
  | idx + 1 => by
    obtain ⟨ht, hw⟩ := machineClock_nonneg sys sch k idx
    rw [machineClock_succ]
    cases hs : (sch.steps k)[idx]? with
    | none => exact ⟨ht, hw⟩
    | some s =>
      have hmem : s ∈ sch.steps k := List.mem_of_getElem? hs
      have hgap : 0 ≤ s.gapBefore := sch.gapBefore_nonneg k s hmem
      have hmaint : 0 ≤ s.maintAfter := sch.maintAfter_nonneg k s hmem
      have hdrift : 0 ≤ sys.idleDrift k s.gapBefore := sys.idleDrift_nonneg k s.gapBefore hgap
      have hdegB : 0 ≤ (machineClock sys k (sch.steps k) idx).2 + sys.idleDrift k s.gapBefore :=
        add_nonneg hw hdrift
      have hproc : 0 ≤ procTimeOfState (sys.O s.job k) sys.η
          ((machineClock sys k (sch.steps k) idx).2 + sys.idleDrift k s.gapBefore) :=
        (procTimeOfState_pos (sys.O_pos s.job k) sys.η_nonneg hdegB).le
      have hstep : 0 ≤ sys.degStep s.job k (procTimeOfState (sys.O s.job k) sys.η
          ((machineClock sys k (sch.steps k) idx).2 + sys.idleDrift k s.gapBefore)) :=
        sys.degStep_nonneg s.job k _ hproc
      dsimp only
      rw [stepAdvance_def]
      exact ⟨by linarith, add_nonneg hdegB hstep⟩

lemma startTimeAt_nonneg {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) (idx : ℕ) : 0 ≤ startTimeAt sys sch k idx := by
  rw [startTimeAt_def]
  have ht := (machineClock_nonneg sys sch k idx).1
  cases hs : (sch.steps k)[idx]? with
  | none => simpa using ht
  | some s =>
    exact add_nonneg ht (sch.gapBefore_nonneg k s (List.mem_of_getElem? hs))

lemma degBeforeAt_nonneg {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) (idx : ℕ) : 0 ≤ degBeforeAt sys sch k idx := by
  rw [degBeforeAt_def]
  have hw := (machineClock_nonneg sys sch k idx).2
  cases hs : (sch.steps k)[idx]? with
  | none => simpa using hw
  | some s =>
    exact add_nonneg hw
      (sys.idleDrift_nonneg k s.gapBefore (sch.gapBefore_nonneg k s (List.mem_of_getElem? hs)))

lemma procTimeAt_nonneg {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) (idx : ℕ) : 0 ≤ procTimeAt sys sch k idx := by
  rw [procTimeAt_def]
  cases hs : (sch.steps k)[idx]? with
  | none => exact le_rfl
  | some s =>
    exact (procTimeOfState_pos (sys.O_pos s.job k) sys.η_nonneg
      (degBeforeAt_nonneg sys sch k idx)).le

lemma procTimeAt_pos {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) {idx : ℕ} (hidx : idx < (sch.steps k).length) : 0 < procTimeAt sys sch k idx := by
  rw [procTimeAt_def, List.getElem?_eq_getElem hidx]
  exact procTimeOfState_pos (sys.O_pos _ k) sys.η_nonneg (degBeforeAt_nonneg sys sch k idx)

lemma compTimeAt_nonneg {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) (idx : ℕ) : 0 ≤ compTimeAt sys sch k idx :=
  add_nonneg (startTimeAt_nonneg sys sch k idx) (procTimeAt_nonneg sys sch k idx)

lemma machineClock_fst_succ_eq {J K : Type*} (sys : ParallelSystem J K)
    (sch : ParallelSchedule J K) (k : K) {idx : ℕ} {s : JobStep J}
    (hs : (sch.steps k)[idx]? = some s) :
    (machineClock sys k (sch.steps k) (idx + 1)).1 = compTimeAt sys sch k idx + s.maintAfter := by
  rw [machineClock_succ, hs]
  dsimp only
  rw [stepAdvance_def, compTimeAt_def, startTimeAt_def, procTimeAt_def, degBeforeAt_def, hs]

lemma machineClock_fst_step_le {J K : Type*} (sys : ParallelSystem J K)
    (sch : ParallelSchedule J K) (k : K) (idx : ℕ) :
    (machineClock sys k (sch.steps k) idx).1 ≤ (machineClock sys k (sch.steps k) (idx + 1)).1 := by
  rw [machineClock_succ]
  cases hs : (sch.steps k)[idx]? with
  | none => exact le_rfl
  | some s =>
    have hmem : s ∈ sch.steps k := List.mem_of_getElem? hs
    have hgap : 0 ≤ s.gapBefore := sch.gapBefore_nonneg k s hmem
    have hmaint : 0 ≤ s.maintAfter := sch.maintAfter_nonneg k s hmem
    have hdegB : 0 ≤ (machineClock sys k (sch.steps k) idx).2 + sys.idleDrift k s.gapBefore :=
      add_nonneg (machineClock_nonneg sys sch k idx).2 (sys.idleDrift_nonneg k s.gapBefore hgap)
    have hproc : 0 ≤ procTimeOfState (sys.O s.job k) sys.η
        ((machineClock sys k (sch.steps k) idx).2 + sys.idleDrift k s.gapBefore) :=
      (procTimeOfState_pos (sys.O_pos s.job k) sys.η_nonneg hdegB).le
    dsimp only
    rw [stepAdvance_def]
    linarith

lemma machineClock_fst_mono {J K : Type*} (sys : ParallelSystem J K)
    (sch : ParallelSchedule J K) (k : K) {a b : ℕ} (hab : a ≤ b) :
    (machineClock sys k (sch.steps k) a).1 ≤ (machineClock sys k (sch.steps k) b).1 := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha
    exact le_rfl
  | succ n ih =>
    rcases Nat.le_succ_iff.mp hab with hle | rfl
    · exact (ih hle).trans (machineClock_fst_step_le sys sch k n)
    · exact le_rfl

lemma machineClock_fst_le_compTimeAt {J K : Type*} (sys : ParallelSystem J K)
    (sch : ParallelSchedule J K) (k : K) (idx : ℕ) :
    (machineClock sys k (sch.steps k) idx).1 ≤ compTimeAt sys sch k idx := by
  rw [compTimeAt_def, startTimeAt_def]
  have hproc : 0 ≤ procTimeAt sys sch k idx := procTimeAt_nonneg sys sch k idx
  cases hs : (sch.steps k)[idx]? with
  | none => linarith
  | some s =>
    have hgap : 0 ≤ s.gapBefore := sch.gapBefore_nonneg k s (List.mem_of_getElem? hs)
    linarith

lemma compTimeAt_le_machineCompTime {J K : Type*} (sys : ParallelSystem J K)
    (sch : ParallelSchedule J K) (k : K) {idx : ℕ} (hidx : idx < (sch.steps k).length) :
    compTimeAt sys sch k idx ≤ machineCompTime sys sch k := by
  rw [machineCompTime_def]
  cases hlen : (sch.steps k).length with
  | zero => omega
  | succ n =>
    have hle : idx ≤ n := by omega
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hs : (sch.steps k)[idx]? = some (sch.steps k)[idx] := List.getElem?_eq_getElem hidx
      have hmaint : 0 ≤ (sch.steps k)[idx].maintAfter :=
        sch.maintAfter_nonneg k _ (List.getElem_mem hidx)
      calc
        compTimeAt sys sch k idx ≤ compTimeAt sys sch k idx + (sch.steps k)[idx].maintAfter :=
          le_add_of_nonneg_right hmaint
        _ = (machineClock sys k (sch.steps k) (idx + 1)).1 :=
          (machineClock_fst_succ_eq sys sch k hs).symm
        _ ≤ (machineClock sys k (sch.steps k) n).1 :=
          machineClock_fst_mono sys sch k hlt
        _ ≤ compTimeAt sys sch k n := machineClock_fst_le_compTimeAt sys sch k n

lemma compTimeAt_le_scheduleMakespan {J K : Type*} [Fintype K] [Nonempty K]
    (sys : ParallelSystem J K) (sch : ParallelSchedule J K) (k : K)
    {idx : ℕ} (hidx : idx < (sch.steps k).length) :
    compTimeAt sys sch k idx ≤ scheduleMakespan sys sch :=
  (compTimeAt_le_machineCompTime sys sch k hidx).trans
    (machineCompTime_le_scheduleMakespan sys sch k)

lemma machineCompTime_nonneg {J K : Type*} (sys : ParallelSystem J K)
    (sch : ParallelSchedule J K) (k : K) : 0 ≤ machineCompTime sys sch k := by
  rw [machineCompTime_def]
  cases (sch.steps k).length with
  | zero => exact le_rfl
  | succ n => exact compTimeAt_nonneg sys sch k n

lemma scheduleMakespan_nonneg {J K : Type*} [Fintype K] [Nonempty K]
    (sys : ParallelSystem J K) (sch : ParallelSchedule J K) : 0 ≤ scheduleMakespan sys sch :=
  (machineCompTime_nonneg sys sch (Classical.arbitrary K)).trans
    (machineCompTime_le_scheduleMakespan sys sch _)

/-- Exact inter-job start-time recurrence for consecutive jobs on machine `k`. -/
lemma startTimeAt_succ {J K : Type*} (sys : ParallelSystem J K) (sch : ParallelSchedule J K)
    (k : K) {idx : ℕ} {sPrev sCur : JobStep J}
    (hsPrev : (sch.steps k)[idx]? = some sPrev)
    (hsCur : (sch.steps k)[idx + 1]? = some sCur) :
    startTimeAt sys sch k (idx + 1) =
      compTimeAt sys sch k idx + sPrev.maintAfter + sCur.gapBefore := by
  rw [startTimeAt_def, hsCur, machineClock_fst_succ_eq sys sch k hsPrev]

/-- Under a zero-idle schedule, every consecutive job starts immediately at the completion of its
predecessor plus that predecessor's maintenance duration. -/
lemma zeroIdle_startTimeAt_succ {J K : Type*} (sys : ParallelSystem J K)
    {sch : ParallelSchedule J K} (hz : IsZeroIdle sch) (k : K) {idx : ℕ} {sPrev sCur : JobStep J}
    (hsPrev : (sch.steps k)[idx]? = some sPrev)
    (hsCur : (sch.steps k)[idx + 1]? = some sCur) :
    startTimeAt sys sch k (idx + 1) =
      startTimeAt sys sch k idx + procTimeAt sys sch k idx + sPrev.maintAfter := by
  rw [startTimeAt_succ sys sch k hsPrev hsCur, compTimeAt_def,
    hz k sCur (List.mem_of_getElem? hsCur), add_zero]

/-! ### Lemma 1: Zero-Idle Active Schedule Dominance -/

/-- Simultaneous induction comparing the active (zero-idle) clock and degradation state against the
original schedule at every step index on machine `k`. -/
lemma machineClock_toActiveSchedule_le {J K : Type*} (sys : ParallelSystem J K)
    (sch : ParallelSchedule J K) (k : K) :
    ∀ idx : ℕ,
      (machineClock sys k ((toActiveSchedule sch).steps k) idx).1 ≤
        (machineClock sys k (sch.steps k) idx).1 ∧
      (machineClock sys k ((toActiveSchedule sch).steps k) idx).2 ≤
        (machineClock sys k (sch.steps k) idx).2
  | 0 => ⟨le_rfl, le_rfl⟩
  | idx + 1 => by
    obtain ⟨ht, hw⟩ := machineClock_toActiveSchedule_le sys sch k idx
    rw [machineClock_succ, machineClock_succ]
    have hmap : ((toActiveSchedule sch).steps k)[idx]? =
        ((sch.steps k)[idx]?).map (fun s ↦ { s with gapBefore := 0 }) := by
      simp [toActiveSchedule]
    rw [hmap]
    cases hs : (sch.steps k)[idx]? with
    | none => exact ⟨ht, hw⟩
    | some s =>
      have hmem : s ∈ sch.steps k := List.mem_of_getElem? hs
      have hgap : 0 ≤ s.gapBefore := sch.gapBefore_nonneg k s hmem
      have hw1 : 0 ≤ (machineClock sys k ((toActiveSchedule sch).steps k) idx).2 :=
        (machineClock_nonneg sys (toActiveSchedule sch) k idx).2
      have hw2 : 0 ≤ (machineClock sys k (sch.steps k) idx).2 :=
        (machineClock_nonneg sys sch k idx).2
      have hdrift : 0 ≤ sys.idleDrift k s.gapBefore := sys.idleDrift_nonneg k s.gapBefore hgap
      have hdegB : (machineClock sys k ((toActiveSchedule sch).steps k) idx).2 +
          sys.idleDrift k 0 ≤
          (machineClock sys k (sch.steps k) idx).2 + sys.idleDrift k s.gapBefore := by
        rw [sys.idleDrift_zero, add_zero]
        linarith
      have hproc_le : procTimeOfState (sys.O s.job k) sys.η
            ((machineClock sys k ((toActiveSchedule sch).steps k) idx).2 + sys.idleDrift k 0) ≤
          procTimeOfState (sys.O s.job k) sys.η
            ((machineClock sys k (sch.steps k) idx).2 + sys.idleDrift k s.gapBefore) :=
        procTimeOfState_mono (sys.O_pos s.job k).le sys.η_nonneg hdegB
      have hproc1_nonneg : 0 ≤ procTimeOfState (sys.O s.job k) sys.η
          ((machineClock sys k ((toActiveSchedule sch).steps k) idx).2 + sys.idleDrift k 0) :=
        (procTimeOfState_pos (sys.O_pos s.job k) sys.η_nonneg
          (by rw [sys.idleDrift_zero, add_zero]; exact hw1)).le
      have hproc2_nonneg : 0 ≤ procTimeOfState (sys.O s.job k) sys.η
          ((machineClock sys k (sch.steps k) idx).2 + sys.idleDrift k s.gapBefore) :=
        le_trans hproc1_nonneg hproc_le
      have hstep_le : sys.degStep s.job k (procTimeOfState (sys.O s.job k) sys.η
            ((machineClock sys k ((toActiveSchedule sch).steps k) idx).2 + sys.idleDrift k 0)) ≤
          sys.degStep s.job k (procTimeOfState (sys.O s.job k) sys.η
            ((machineClock sys k (sch.steps k) idx).2 + sys.idleDrift k s.gapBefore)) :=
        sys.degStep_mono s.job k hproc1_nonneg hproc2_nonneg hproc_le
      simp only [Option.map_some, stepAdvance_def]
      exact ⟨by linarith, add_le_add hdegB hstep_le⟩

/-- Removing idle gaps cannot increase the start time of any scheduled job. -/
theorem active_startTime_le {J K : Type*} (sys : ParallelSystem J K)
    (sch : ParallelSchedule J K) (k : K) (idx : ℕ) :
    startTimeAt sys (toActiveSchedule sch) k idx ≤ startTimeAt sys sch k idx := by
  have ht := (machineClock_toActiveSchedule_le sys sch k idx).1
  rw [startTimeAt_def, startTimeAt_def]
  have hmap : ((toActiveSchedule sch).steps k)[idx]? =
      ((sch.steps k)[idx]?).map (fun s ↦ { s with gapBefore := 0 }) := by
    simp [toActiveSchedule]
  rw [hmap]
  cases hs : (sch.steps k)[idx]? with
  | none => simpa using ht
  | some s =>
    have hgap : 0 ≤ s.gapBefore := sch.gapBefore_nonneg k s (List.mem_of_getElem? hs)
    simp only [Option.map_some]
    linarith

/-- Removing idle gaps cannot increase the pre-job degradation state before any scheduled job. -/
theorem active_degBefore_le {J K : Type*} (sys : ParallelSystem J K)
    (sch : ParallelSchedule J K) (k : K) (idx : ℕ) :
    degBeforeAt sys (toActiveSchedule sch) k idx ≤ degBeforeAt sys sch k idx := by
  have hw := (machineClock_toActiveSchedule_le sys sch k idx).2
  rw [degBeforeAt_def, degBeforeAt_def]
  have hmap : ((toActiveSchedule sch).steps k)[idx]? =
      ((sch.steps k)[idx]?).map (fun s ↦ { s with gapBefore := 0 }) := by
    simp [toActiveSchedule]
  rw [hmap]
  cases hs : (sch.steps k)[idx]? with
  | none => simpa using hw
  | some s =>
    have hgap : 0 ≤ s.gapBefore := sch.gapBefore_nonneg k s (List.mem_of_getElem? hs)
    have hdrift : 0 ≤ sys.idleDrift k s.gapBefore := sys.idleDrift_nonneg k s.gapBefore hgap
    simp only [Option.map_some, sys.idleDrift_zero, add_zero]
    linarith

/-- Removing idle gaps cannot increase the actual processing time of any scheduled job. -/
theorem active_procTime_le {J K : Type*} (sys : ParallelSystem J K)
    (sch : ParallelSchedule J K) (k : K) (idx : ℕ) :
    procTimeAt sys (toActiveSchedule sch) k idx ≤ procTimeAt sys sch k idx := by
  have hdeg := active_degBefore_le sys sch k idx
  rw [procTimeAt_def, procTimeAt_def]
  have hmap : ((toActiveSchedule sch).steps k)[idx]? =
      ((sch.steps k)[idx]?).map (fun s ↦ { s with gapBefore := 0 }) := by
    simp [toActiveSchedule]
  rw [hmap]
  cases hs : (sch.steps k)[idx]? with
  | none => exact le_rfl
  | some s =>
    simp only [Option.map_some]
    exact procTimeOfState_mono (sys.O_pos s.job k).le sys.η_nonneg hdeg

/-- Removing idle gaps cannot increase the completion time of any scheduled job. -/
theorem active_compTime_le {J K : Type*} (sys : ParallelSystem J K)
    (sch : ParallelSchedule J K) (k : K) (idx : ℕ) :
    compTimeAt sys (toActiveSchedule sch) k idx ≤ compTimeAt sys sch k idx :=
  add_le_add (active_startTime_le sys sch k idx) (active_procTime_le sys sch k idx)

/-- Removing idle gaps cannot increase the completion time of any machine. -/
theorem active_machineCompTime_le {J K : Type*} (sys : ParallelSystem J K)
    (sch : ParallelSchedule J K) (k : K) :
    machineCompTime sys (toActiveSchedule sch) k ≤ machineCompTime sys sch k := by
  rw [machineCompTime_def, machineCompTime_def, toActiveSchedule_steps_length]
  cases (sch.steps k).length with
  | zero => exact le_rfl
  | succ n => exact active_compTime_le sys sch k n

/-- Removing idle gaps cannot increase the final degradation state of any machine. -/
theorem active_finalDeg_le {J K : Type*} (sys : ParallelSystem J K)
    (sch : ParallelSchedule J K) (k : K) :
    machineFinalDeg sys (toActiveSchedule sch) k ≤ machineFinalDeg sys sch k := by
  rw [machineFinalDeg_def, machineFinalDeg_def, toActiveSchedule_steps_length]
  exact (machineClock_toActiveSchedule_le sys sch k (sch.steps k).length).2

/-- Removing idle gaps cannot increase the global makespan across all machines. -/
theorem active_makespan_le {J K : Type*} [Fintype K] [Nonempty K]
    (sys : ParallelSystem J K) (sch : ParallelSchedule J K) :
    scheduleMakespan sys (toActiveSchedule sch) ≤ scheduleMakespan sys sch := by
  rw [scheduleMakespan_le_iff]
  intro k
  exact (active_machineCompTime_le sys sch k).trans
    (machineCompTime_le_scheduleMakespan sys sch k)

/-- If a set of parallel schedules is closed under `toActiveSchedule` and attains a minimum
makespan, then there exists a zero-idle optimal schedule in that set. -/
theorem exists_zeroIdle_isMinOn_makespan {J K : Type*} [Fintype K] [Nonempty K]
    (sys : ParallelSystem J K) (S : Set (ParallelSchedule J K))
    (hclosed : ∀ sch ∈ S, toActiveSchedule sch ∈ S)
    (hopt : ∃ sch ∈ S, IsMinOn (scheduleMakespan sys) S sch) :
    ∃ schAct ∈ S, IsZeroIdle schAct ∧ IsMinOn (scheduleMakespan sys) S schAct := by
  rcases hopt with ⟨schOpt, hmem, hmin⟩
  refine ⟨toActiveSchedule schOpt, hclosed schOpt hmem, isZeroIdle_toActiveSchedule schOpt, ?_⟩
  intro sch hsch
  exact (active_makespan_le sys schOpt).trans (hmin hsch)

/-- Among all schedules sharing the same per-machine job and maintenance sequences as `sch₀`, the
zero-idle transformation `toActiveSchedule sch₀` unconditionally minimizes makespan. -/
theorem toActiveSchedule_isMinOn_fixedSeq {J K : Type*} [Fintype K] [Nonempty K]
    (sys : ParallelSystem J K) (sch₀ : ParallelSchedule J K) :
    IsZeroIdle (toActiveSchedule sch₀) ∧
      (∀ k, jobMaintSeq (toActiveSchedule sch₀) k = jobMaintSeq sch₀ k) ∧
      IsMinOn (scheduleMakespan sys)
        {sch | ∀ k, jobMaintSeq sch k = jobMaintSeq sch₀ k}
        (toActiveSchedule sch₀) := by
  refine ⟨isZeroIdle_toActiveSchedule sch₀, fun k ↦ jobMaintSeq_toActiveSchedule sch₀ k, ?_⟩
  intro sch hsch
  have heq : toActiveSchedule sch₀ = toActiveSchedule sch :=
    toActiveSchedule_eq_of_jobMaintSeq_eq (fun k ↦ (hsch k).symm)
  rw [heq]
  exact active_makespan_le sys sch

/-- Specialization of zero-idle optimality to any set of schedules sharing fixed per-machine job and
maintenance sequences. -/
theorem exists_zeroIdle_isMinOn_makespan_fixedSeq {J K : Type*} [Fintype K] [Nonempty K]
    (sys : ParallelSystem J K) (baseSeq : K → List (J × ℝ))
    (hopt : ∃ sch ∈ {sch : ParallelSchedule J K | ∀ k, jobMaintSeq sch k = baseSeq k},
      IsMinOn (scheduleMakespan sys)
        {sch : ParallelSchedule J K | ∀ k, jobMaintSeq sch k = baseSeq k} sch) :
    ∃ schAct ∈ {sch : ParallelSchedule J K | ∀ k, jobMaintSeq sch k = baseSeq k},
      IsZeroIdle schAct ∧
      IsMinOn (scheduleMakespan sys)
        {sch : ParallelSchedule J K | ∀ k, jobMaintSeq sch k = baseSeq k} schAct :=
  exists_zeroIdle_isMinOn_makespan sys
    {sch | ∀ k, jobMaintSeq sch k = baseSeq k}
    (fun _ h k ↦ by simpa using h k)
    hopt

/-! ### Direct Bridge to `QRPSchedule` and `IsFeasibleQRPSchedule` -/

/-- Constructs a `ParallelSystem` directly from `QRPParams` together with monotone nonnegative
job-processing degradation and idle-time environmental drift laws. -/
def toParallelSystem {J K G : Type*} (P : QRPParams J K G)
    (degStep : J → K → ℝ → ℝ)
    (hdeg_nonneg : ∀ i k p, 0 ≤ p → 0 ≤ degStep i k p)
    (hdeg_mono : ∀ i k, MonotoneOn (degStep i k) (Set.Ici 0))
    (idleDrift : K → ℝ → ℝ)
    (hidle_zero : ∀ k, idleDrift k 0 = 0)
    (hidle_nonneg : ∀ k g, 0 ≤ g → 0 ≤ idleDrift k g)
    (hidle_mono : ∀ k, MonotoneOn (idleDrift k) (Set.Ici 0)) :
    ParallelSystem J K where
  O := P.O
  O_pos := P.O_pos
  η := P.η
  η_nonneg := P.η_nonneg
  W0 := P.W0
  W0_nonneg := P.W0_nonneg
  degStep := degStep
  degStep_nonneg := hdeg_nonneg
  degStep_mono := hdeg_mono
  idleDrift := idleDrift
  idleDrift_zero := hidle_zero
  idleDrift_nonneg := hidle_nonneg
  idleDrift_mono := hidle_mono

/-- Total maintenance duration performed immediately after job `i'` in a `QRPSchedule`. -/
def qrpMaintDur {J K G : Type*} [Fintype K] [Fintype G]
    (P : QRPParams J K G) (sch : QRPSchedule J K G) (i' : J) : ℝ :=
  ∑ g : G, sch.pm i' g * sch.pmDur g + ∑ k : K, sch.assign i' k * (sch.cm i' * P.Tcm k)

lemma qrpMaintDur_def {J K G : Type*} [Fintype K] [Fintype G]
    (P : QRPParams J K G) (sch : QRPSchedule J K G) (i' : J) :
    qrpMaintDur P sch i' =
      ∑ g : G, sch.pm i' g * sch.pmDur g + ∑ k : K, sch.assign i' k * (sch.cm i' * P.Tcm k) :=
  rfl

lemma qrpMaintDur_nonneg {J K G : Type*} [Fintype J] [Fintype K] [Fintype G]
    {P : QRPParams J K G} {sch : QRPSchedule J K G} (hfeas : IsFeasibleQRPSchedule P sch)
    (i' : J) : 0 ≤ qrpMaintDur P sch i' := by
  rw [qrpMaintDur_def]
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun g _ ↦
      mul_nonneg (hfeas.pm_binary i' g).nonneg (hfeas.pmDur_nonneg g)
  · refine Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hfeas.assign_binary i' k).nonneg
        (mul_nonneg (hfeas.cm_binary i').nonneg (P.Tcm_nonneg k))

/-- Direct bridge to `IsFeasibleQRPSchedule.timing_seq`: whenever job `i` immediately follows job
`i'` on a machine (`sch.seq (some i') i = 1`), the start time of `i` is bounded below by
`sch.startTime i' + sch.procTime i' + qrpMaintDur P sch i'` (the right-hand side of `timing_seq`),
and attains equality if and only if the inter-job idle gap vanishes. -/
theorem qrp_timing_seq_tight_gap {J K G : Type*} [Fintype J] [Fintype K] [Fintype G]
    {P : QRPParams J K G} {sch : QRPSchedule J K G} (hfeas : IsFeasibleQRPSchedule P sch)
    {i' i : J} (hseq : sch.seq (some i') i = 1) :
    sch.startTime i' + sch.procTime i' + qrpMaintDur P sch i' ≤ sch.startTime i ∧
      (sch.startTime i = sch.startTime i' + sch.procTime i' + qrpMaintDur P sch i' ↔
        sch.startTime i - (sch.startTime i' + sch.procTime i' + qrpMaintDur P sch i') = 0) := by
  have hts := hfeas.timing_seq i' i
  rw [hseq, sub_self, zero_mul, sub_zero] at hts
  rw [qrpMaintDur_def]
  constructor
  · linarith
  · exact sub_eq_zero.symm

/-- Tight zero-idle start-time recurrence along a job chain in a `QRPSchedule`, starting from
initial start time `t0` and advancing at each job by `sch.procTime` plus `qrpMaintDur`. -/
def qrpChainTightStart {J K G : Type*} [Fintype K] [Fintype G]
    (P : QRPParams J K G) (sch : QRPSchedule J K G)
    (t0 : ℝ) (chain : List J) : ℕ → ℝ
  | 0 => t0
  | idx + 1 =>
    match chain[idx]? with
    | none => qrpChainTightStart P sch t0 chain idx
    | some i' => qrpChainTightStart P sch t0 chain idx + sch.procTime i' + qrpMaintDur P sch i'

/-- Along any consecutive job chain in a feasible `QRPSchedule`, the tight zero-idle start-time
recurrence lower-bounds every job's scheduled start time, and agrees with it throughout the chain if
and only if `t0` matches the first start time and all inter-job idle gaps are zero. -/
theorem qrpChainTightStart_le {J K G : Type*} [Fintype J] [Fintype K] [Fintype G]
    {P : QRPParams J K G} {sch : QRPSchedule J K G} (hfeas : IsFeasibleQRPSchedule P sch)
    {t0 : ℝ} {chain : List J}
    (h0 : ∀ (hne : 0 < chain.length), t0 ≤ sch.startTime chain[0])
    (hchain : ∀ (idx : ℕ) (hi : idx + 1 < chain.length),
      sch.seq (some chain[idx]) chain[idx + 1] = 1) :
    (∀ (idx : ℕ) (hi : idx < chain.length),
      qrpChainTightStart P sch t0 chain idx ≤ sch.startTime chain[idx]) ∧
    ((∀ (idx : ℕ) (hi : idx < chain.length),
      qrpChainTightStart P sch t0 chain idx = sch.startTime chain[idx]) ↔
      (∀ (hne : 0 < chain.length), t0 = sch.startTime chain[0]) ∧
      ∀ (idx : ℕ) (hi : idx + 1 < chain.length),
        sch.startTime chain[idx + 1] -
          (sch.startTime chain[idx] + sch.procTime chain[idx] +
            qrpMaintDur P sch chain[idx]) = 0) := by
  have hle : ∀ (idx : ℕ) (hi : idx < chain.length),
      qrpChainTightStart P sch t0 chain idx ≤ sch.startTime chain[idx] := by
    intro idx
    induction idx with
    | zero =>
      intro hi
      exact h0 hi
    | succ n ih =>
      intro hi
      have hn : n < chain.length := Nat.lt_of_succ_lt hi
      have hprev := ih hn
      have htight := (qrp_timing_seq_tight_gap hfeas (hchain n hi)).1
      change qrpChainTightStart P sch t0 chain (n + 1) ≤ sch.startTime chain[n + 1]
      rw [qrpChainTightStart, List.getElem?_eq_getElem hn]
      linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    refine ⟨fun hne ↦ heq 0 hne, fun idx hi ↦ ?_⟩
    have hidx : idx < chain.length := Nat.lt_of_succ_lt hi
    have h1 := heq idx hidx
    have h2 := heq (idx + 1) hi
    rw [qrpChainTightStart, List.getElem?_eq_getElem hidx] at h2
    linarith
  · rintro ⟨h0eq, hgaps⟩ idx
    induction idx with
    | zero =>
      intro hi
      exact h0eq hi
    | succ n ih =>
      intro hi
      have hn : n < chain.length := Nat.lt_of_succ_lt hi
      have hprev := ih hn
      have hgap := hgaps n hi
      rw [qrpChainTightStart, List.getElem?_eq_getElem hn]
      linarith

/-! ### Non-Degenerate 2-Machine, 4-Job Strict Improvement Witness -/

/-- Concrete 2-machine, 4-job parallel system with positive nominal processing times, positive
deterioration sensitivity `η = 0.2`, positive initial machine states, positive monotone workload
degradation `0.1 * p`, and positive monotone idle drift `0.05 * g`. -/
def witnessSystem2x4 : ParallelSystem (Fin 4) (Fin 2) where
  O i k := if k.1 = 0 then ![2, 3, 2.5, 2.5] i else ![2.5, 2.5, 2, 2] i
  O_pos i k := by
    fin_cases i <;> fin_cases k <;> norm_num
  η := 0.2
  η_nonneg := by norm_num
  W0 k := ![0.1, 0.2] k
  W0_nonneg k := by fin_cases k <;> norm_num
  degStep _ _ p := 0.1 * p
  degStep_nonneg _ _ p hp := by positivity
  degStep_mono _ _ _ _ _ _ hab := by linarith
  idleDrift _ g := 0.05 * g
  idleDrift_zero _ := by norm_num
  idleDrift_nonneg _ g hg := by positivity
  idleDrift_mono _ _ _ _ _ hab := by linarith

/-- Concrete 2-machine, 4-job schedule assigning jobs `[0, 1]` to machine `0` (with maintenance `1`
and an inter-job idle gap `2` before job `1`) and jobs `[2, 3]` to machine `1`. -/
def witnessSchedule2x4 : ParallelSchedule (Fin 4) (Fin 2) where
  steps k := ![[⟨0, 0, 1⟩, ⟨1, 2, 0⟩], [⟨2, 0, 0⟩, ⟨3, 0, 0⟩]] k
  gapBefore_nonneg k s hs := by
    fin_cases k
    · have hs' : s = ⟨0, 0, 1⟩ ∨ s = ⟨1, 2, 0⟩ := by simpa using hs
      rcases hs' with rfl | rfl <;> norm_num
    · have hs' : s = ⟨2, 0, 0⟩ ∨ s = ⟨3, 0, 0⟩ := by simpa using hs
      rcases hs' with rfl | rfl <;> norm_num
  maintAfter_nonneg k s hs := by
    fin_cases k
    · have hs' : s = ⟨0, 0, 1⟩ ∨ s = ⟨1, 2, 0⟩ := by simpa using hs
      rcases hs' with rfl | rfl <;> norm_num
    · have hs' : s = ⟨2, 0, 0⟩ ∨ s = ⟨3, 0, 0⟩ := by simpa using hs
      rcases hs' with rfl | rfl <;> norm_num

private lemma witnessSystem2x4_O00 : witnessSystem2x4.O 0 0 = 2 := by
  simp [witnessSystem2x4]

private lemma witnessSystem2x4_O10 : witnessSystem2x4.O 1 0 = 3 := by
  simp [witnessSystem2x4]

private lemma witnessSystem2x4_O21 : witnessSystem2x4.O 2 1 = 2 := by
  simp [witnessSystem2x4]

private lemma witnessSystem2x4_O31 : witnessSystem2x4.O 3 1 = 2 := by
  simp [witnessSystem2x4]

private lemma witnessSystem2x4_η : witnessSystem2x4.η = 0.2 := rfl

private lemma witnessSystem2x4_W0_0 : witnessSystem2x4.W0 0 = 0.1 := by
  simp [witnessSystem2x4]

private lemma witnessSystem2x4_W0_1 : witnessSystem2x4.W0 1 = 0.2 := by
  simp [witnessSystem2x4]

private lemma witnessSystem2x4_degStep (i : Fin 4) (k : Fin 2) (p : ℝ) :
    witnessSystem2x4.degStep i k p = 0.1 * p := rfl

private lemma witnessSystem2x4_idleDrift (k : Fin 2) (g : ℝ) :
    witnessSystem2x4.idleDrift k g = 0.05 * g := rfl

private lemma witnessSchedule2x4_steps0 :
    witnessSchedule2x4.steps 0 = [⟨0, 0, 1⟩, ⟨1, 2, 0⟩] := rfl

private lemma witnessSchedule2x4_steps1 :
    witnessSchedule2x4.steps 1 = [⟨2, 0, 0⟩, ⟨3, 0, 0⟩] := rfl

private lemma witness_machineCompTime0 :
    machineCompTime witnessSystem2x4 witnessSchedule2x4 0 = 8.2824 := by
  rw [machineCompTime_def, witnessSchedule2x4_steps0]
  simp [witnessSchedule2x4_steps0, compTimeAt, startTimeAt, procTimeAt, degBeforeAt, machineClock,
    stepAdvance, procTimeOfState_def, witnessSystem2x4_O00, witnessSystem2x4_O10,
    witnessSystem2x4_η, witnessSystem2x4_W0_0, witnessSystem2x4_degStep, witnessSystem2x4_idleDrift]
  norm_num

private lemma witness_machineCompTime1 :
    machineCompTime witnessSystem2x4 witnessSchedule2x4 1 = 4.2432 := by
  rw [machineCompTime_def, witnessSchedule2x4_steps1]
  simp [witnessSchedule2x4_steps1, compTimeAt, startTimeAt, procTimeAt, degBeforeAt, machineClock,
    stepAdvance, procTimeOfState_def, witnessSystem2x4_O21, witnessSystem2x4_O31,
    witnessSystem2x4_η, witnessSystem2x4_W0_1, witnessSystem2x4_degStep, witnessSystem2x4_idleDrift]
  norm_num

private lemma witness_active_machineCompTime0 :
    machineCompTime witnessSystem2x4 (toActiveSchedule witnessSchedule2x4) 0 = 6.2224 := by
  rw [machineCompTime_def, toActiveSchedule_steps_length, witnessSchedule2x4_steps0]
  simp [toActiveSchedule, witnessSchedule2x4_steps0, compTimeAt, startTimeAt, procTimeAt,
    degBeforeAt, machineClock, stepAdvance, procTimeOfState_def, witnessSystem2x4_O00,
    witnessSystem2x4_O10, witnessSystem2x4_η, witnessSystem2x4_W0_0, witnessSystem2x4_degStep,
    witnessSystem2x4_idleDrift]
  norm_num

private lemma witness_active_machineCompTime1 :
    machineCompTime witnessSystem2x4 (toActiveSchedule witnessSchedule2x4) 1 = 4.2432 := by
  rw [machineCompTime_def, toActiveSchedule_steps_length, witnessSchedule2x4_steps1]
  simp [toActiveSchedule, witnessSchedule2x4_steps1, compTimeAt, startTimeAt, procTimeAt,
    degBeforeAt, machineClock, stepAdvance, procTimeOfState_def, witnessSystem2x4_O21,
    witnessSystem2x4_O31, witnessSystem2x4_η, witnessSystem2x4_W0_1, witnessSystem2x4_degStep,
    witnessSystem2x4_idleDrift]
  norm_num

private lemma witness_finalDeg0 :
    machineFinalDeg witnessSystem2x4 witnessSchedule2x4 0 = 0.72824 := by
  rw [machineFinalDeg_def, witnessSchedule2x4_steps0]
  simp [machineClock, stepAdvance, procTimeOfState_def, witnessSystem2x4_O00,
    witnessSystem2x4_O10, witnessSystem2x4_η, witnessSystem2x4_W0_0, witnessSystem2x4_degStep,
    witnessSystem2x4_idleDrift]
  norm_num

private lemma witness_active_finalDeg0 :
    machineFinalDeg witnessSystem2x4 (toActiveSchedule witnessSchedule2x4) 0 = 0.62224 := by
  rw [machineFinalDeg_def, toActiveSchedule_steps_length, witnessSchedule2x4_steps0]
  simp [toActiveSchedule, witnessSchedule2x4_steps0, machineClock, stepAdvance,
    procTimeOfState_def, witnessSystem2x4_O00, witnessSystem2x4_O10, witnessSystem2x4_η,
    witnessSystem2x4_W0_0, witnessSystem2x4_degStep, witnessSystem2x4_idleDrift]
  norm_num

/-- Non-degenerate 2-machine, 4-job witness showing that removing positive inter-job idle time
strictly reduces both the global makespan (`8.2824 ↦ 6.2224`) and final machine degradation
(`0.72824 ↦ 0.62224`). -/
theorem exists_strict_makespan_improvement_zeroIdle :
    ∃ (sys : ParallelSystem (Fin 4) (Fin 2)) (sch : ParallelSchedule (Fin 4) (Fin 2)),
      (∀ k : Fin 2, jobSeq sch k = if k = 0 then [0, 1] else [2, 3]) ∧
      ¬ IsZeroIdle sch ∧
      IsZeroIdle (toActiveSchedule sch) ∧
      scheduleMakespan sys (toActiveSchedule sch) < scheduleMakespan sys sch ∧
      machineFinalDeg sys (toActiveSchedule sch) 0 < machineFinalDeg sys sch 0 := by
  refine ⟨witnessSystem2x4, witnessSchedule2x4, ?_, ?_,
    isZeroIdle_toActiveSchedule witnessSchedule2x4, ?_, ?_⟩
  · intro k
    fin_cases k
    · simp [jobSeq, witnessSchedule2x4_steps0]
    · simp [jobSeq, witnessSchedule2x4_steps1]
  · intro hz
    have hgap := hz 0 ⟨1, 2, 0⟩ (by simp [witnessSchedule2x4_steps0])
    norm_num at hgap
  · have hm1 :
        scheduleMakespan witnessSystem2x4 (toActiveSchedule witnessSchedule2x4) ≤ 6.2224 := by
      rw [scheduleMakespan_le_iff]
      intro k
      fin_cases k
      · change machineCompTime witnessSystem2x4 (toActiveSchedule witnessSchedule2x4) 0 ≤ 6.2224
        rw [witness_active_machineCompTime0]
      · change machineCompTime witnessSystem2x4 (toActiveSchedule witnessSchedule2x4) 1 ≤ 6.2224
        rw [witness_active_machineCompTime1]
        norm_num
    have hm2 : 8.2824 ≤ scheduleMakespan witnessSystem2x4 witnessSchedule2x4 := by
      rw [← witness_machineCompTime0]
      exact machineCompTime_le_scheduleMakespan witnessSystem2x4 witnessSchedule2x4 0
    linarith
  · rw [witness_active_finalDeg0, witness_finalDeg0]
    norm_num

end Papers.arxiv_2411_01772
