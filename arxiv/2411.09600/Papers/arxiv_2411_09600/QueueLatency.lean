module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Zhang, Ye Hu, Minchae Jung,
   "Latency Optimization in LEO Satellite Communications with Hybrid Beam Pattern and
   Interference Control", arXiv:2411.09600 (v1), https://arxiv.org/abs/2411.09600v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Find
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Downlink Buffer Queue Dynamics and Latency

Formalization of the discrete-time first-in-first-out (FIFO) downlink buffer traffic and queueing
latency equations from Zhang, Hu, and Jung, *Latency Optimization in LEO Satellite Communications
with Hybrid Beam Pattern and Interference Control* (`arXiv:2411.09600v1`).

## Main declarations

- **Single-slot FIFO buffer dynamics**: `Papers.arxiv_2411_09600.transmittedLoad`,
  `Papers.arxiv_2411_09600.remainingQueue`, nonnegativity, upper bounds, single-slot
  conservation (`Papers.arxiv_2411_09600.transmittedLoad_add_remainingQueue`), depletion
  characterization (`Papers.arxiv_2411_09600.remainingQueue_eq_zero_iff`), and active-service
  subtraction (`Papers.arxiv_2411_09600.remainingQueue_eq_sub_of_le`).
- **Multi-slot buffer trajectory and conservation**: `Papers.arxiv_2411_09600.queueTrajectory`,
  nonnegativity (`Papers.arxiv_2411_09600.queueTrajectory_nonneg`), antitone decay
  (`Papers.arxiv_2411_09600.antitone_queueTrajectory`), absorbing zero state
  (`Papers.arxiv_2411_09600.queueTrajectory_eq_zero_of_le`), cumulative load conservation
  (`Papers.arxiv_2411_09600.sum_transmittedLoad_add_queueTrajectory`), monotonicity in initial
  backlog (`Papers.arxiv_2411_09600.queueTrajectory_mono_init`), antitonicity in downlink rate
  (`Papers.arxiv_2411_09600.queueTrajectory_anti_rate`), and finite-time buffer depletion under a
  uniform positive rate lower bound
  (`Papers.arxiv_2411_09600.exists_queueTrajectory_eq_zero_of_pos_rate`).
- **Soft handover transfer and TTL compliance**: `Papers.arxiv_2411_09600.handoverTransfer`,
  `Papers.arxiv_2411_09600.handoverTransfer_sum`, `Papers.arxiv_2411_09600.WithinTTL`, and
  `Papers.arxiv_2411_09600.withinTTL_mono`.
- **Waiting clocks, completion slots, and total downlink latency**:
  `Papers.arxiv_2411_09600.waitingClock`, `Papers.arxiv_2411_09600.preSlotWaitingClock`,
  `Papers.arxiv_2411_09600.waitingClock_eq_pred_mul`,
  `Papers.arxiv_2411_09600.preSlotWaitingClock_eq_mul`,
  `Papers.arxiv_2411_09600.completionSlot`, `Papers.arxiv_2411_09600.bufferLatency`, and
  `Papers.arxiv_2411_09600.totalBufferLatency`, together with monotonicity in initial backlog and
  antitonicity in downlink rate.

## Source correspondence

Corresponds to the downlink traffic and latency equations and total latency objective in
`LEO_satellite_multi-beam.tex` (`arXiv:2411.09600v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_09600

/-! ### Single-Slot FIFO Buffer Transmission and Remaining Queue -/

section SingleSlot

/-- Amount of downlink data transmitted during a single time slot of duration `slotLen` at rate
`rate` when `queue` data is present in the buffer: `min queue (rate * slotLen)`. -/
def transmittedLoad (queue rate slotLen : ℝ) : ℝ :=
  min queue (rate * slotLen)

lemma transmittedLoad_def (queue rate slotLen : ℝ) :
    transmittedLoad queue rate slotLen = min queue (rate * slotLen) := rfl

@[simp, grind =]
lemma transmittedLoad_apply (queue rate slotLen : ℝ) :
    transmittedLoad queue rate slotLen = min queue (rate * slotLen) := rfl

/-- Transmitted data in a slot is nonnegative when queue backlog, rate, and slot duration are
nonnegative. -/
theorem transmittedLoad_nonneg {queue rate slotLen : ℝ}
    (hq : 0 ≤ queue) (hr : 0 ≤ rate) (hΔ : 0 ≤ slotLen) :
    0 ≤ transmittedLoad queue rate slotLen :=
  le_min hq (mul_nonneg hr hΔ)

/-- Transmitted data never exceeds the available buffer queue. -/
theorem transmittedLoad_le_queue (queue rate slotLen : ℝ) :
    transmittedLoad queue rate slotLen ≤ queue :=
  min_le_left queue (rate * slotLen)

/-- Transmitted data never exceeds the link slot capacity `rate * slotLen`. -/
theorem transmittedLoad_le_capacity (queue rate slotLen : ℝ) :
    transmittedLoad queue rate slotLen ≤ rate * slotLen :=
  min_le_right queue (rate * slotLen)

/-- Remaining buffer queue after a single time slot: `queue - transmittedLoad queue rate slotLen`.
-/
def remainingQueue (queue rate slotLen : ℝ) : ℝ :=
  queue - transmittedLoad queue rate slotLen

lemma remainingQueue_def (queue rate slotLen : ℝ) :
    remainingQueue queue rate slotLen = queue - transmittedLoad queue rate slotLen := rfl

@[simp, grind =]
lemma remainingQueue_apply (queue rate slotLen : ℝ) :
    remainingQueue queue rate slotLen = queue - min queue (rate * slotLen) := rfl

/-- Equivalent positive-part expression `max 0 (queue - rate * slotLen)` for the remaining buffer
queue after a single slot. -/
theorem remainingQueue_eq_max_sub (queue rate slotLen : ℝ) :
    remainingQueue queue rate slotLen = max 0 (queue - rate * slotLen) := by
  rw [remainingQueue_apply]
  rcases le_total queue (rate * slotLen) with h | h
  · rw [min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]

/-- Remaining buffer queue after a slot is always nonnegative. -/
theorem remainingQueue_nonneg (queue rate slotLen : ℝ) :
    0 ≤ remainingQueue queue rate slotLen :=
  sub_nonneg.mpr (min_le_left queue (rate * slotLen))

/-- Remaining buffer queue does not exceed the pre-slot queue when backlog, rate, and slot
duration are nonnegative. -/
theorem remainingQueue_le {queue rate slotLen : ℝ}
    (hq : 0 ≤ queue) (hr : 0 ≤ rate) (hΔ : 0 ≤ slotLen) :
    remainingQueue queue rate slotLen ≤ queue :=
  sub_le_self queue (transmittedLoad_nonneg hq hr hΔ)

/-- Single-slot buffer conservation: transmitted load plus remaining queue equals the initial
queue. -/
theorem transmittedLoad_add_remainingQueue (queue rate slotLen : ℝ) :
    transmittedLoad queue rate slotLen + remainingQueue queue rate slotLen = queue := by
  rw [remainingQueue_def, add_sub_cancel]

/-- The post-slot remaining queue vanishes if and only if the pre-slot queue is bounded above
by the slot transmission capacity `rate * slotLen`. -/
theorem remainingQueue_eq_zero_iff (queue rate slotLen : ℝ) :
    remainingQueue queue rate slotLen = 0 ↔ queue ≤ rate * slotLen := by
  rw [remainingQueue_eq_max_sub, max_eq_left_iff, sub_nonpos]

/-- When the slot capacity `rate * slotLen` does not exceed `queue`, the remaining queue equals
`queue - rate * slotLen`. -/
theorem remainingQueue_eq_sub_of_le {queue rate slotLen : ℝ} (h : rate * slotLen ≤ queue) :
    remainingQueue queue rate slotLen = queue - rate * slotLen := by
  rw [remainingQueue_apply, min_eq_right h]

/-- Remaining queue is monotone in the pre-slot queue backlog. -/
theorem remainingQueue_mono_left {q q' : ℝ} (hq : q ≤ q') (rate slotLen : ℝ) :
    remainingQueue q rate slotLen ≤ remainingQueue q' rate slotLen := by
  rw [remainingQueue_eq_max_sub, remainingQueue_eq_max_sub]
  exact max_le_max_left 0 (sub_le_sub_right hq (rate * slotLen))

/-- Remaining queue is antitone in the transmission rate when slot duration is nonnegative. -/
theorem remainingQueue_anti_rate (queue : ℝ) {r r' : ℝ} (hr : r ≤ r')
    {slotLen : ℝ} (hΔ : 0 ≤ slotLen) :
    remainingQueue queue r' slotLen ≤ remainingQueue queue r slotLen := by
  rw [remainingQueue_eq_max_sub, remainingQueue_eq_max_sub]
  exact max_le_max_left 0 (sub_le_sub_left (mul_le_mul_of_nonneg_right hr hΔ) queue)

end SingleSlot

/-! ### Multi-Slot Buffer Trajectory and Conservation Laws -/

section Trajectory

/-- Discrete-time buffer queue trajectory `queueTrajectory q0 rate slotLen t` starting from
initial backlog `q0` at slot `0` and evolving via `remainingQueue` under rate sequence `rate` and
slot duration `slotLen`. -/
def queueTrajectory (q0 : ℝ) (rate : ℕ → ℝ) (slotLen : ℝ) : ℕ → ℝ
  | 0 => q0
  | t + 1 => remainingQueue (queueTrajectory q0 rate slotLen t) (rate t) slotLen

lemma queueTrajectory_def (q0 : ℝ) (rate : ℕ → ℝ) (slotLen : ℝ) (t : ℕ) :
    queueTrajectory q0 rate slotLen t =
      match t with
      | 0 => q0
      | s + 1 => remainingQueue (queueTrajectory q0 rate slotLen s) (rate s) slotLen := by
  cases t <;> rfl

@[simp, grind =]
lemma queueTrajectory_zero (q0 : ℝ) (rate : ℕ → ℝ) (slotLen : ℝ) :
    queueTrajectory q0 rate slotLen 0 = q0 := rfl

@[simp, grind =]
lemma queueTrajectory_succ (q0 : ℝ) (rate : ℕ → ℝ) (slotLen : ℝ) (t : ℕ) :
    queueTrajectory q0 rate slotLen (t + 1) =
      remainingQueue (queueTrajectory q0 rate slotLen t) (rate t) slotLen := rfl

/-- Buffer queue levels along a trajectory are nonnegative at every slot when `0 ≤ q0`. -/
theorem queueTrajectory_nonneg {q0 : ℝ} (hq0 : 0 ≤ q0) (rate : ℕ → ℝ) (slotLen : ℝ) (t : ℕ) :
    0 ≤ queueTrajectory q0 rate slotLen t := by
  cases t with
  | zero => exact hq0
  | succ t => exact remainingQueue_nonneg _ _ _

/-- Buffer queue trajectories are antitone in the slot index when initial backlog, transmission
rates, and slot duration are nonnegative. -/
theorem antitone_queueTrajectory {q0 : ℝ} (hq0 : 0 ≤ q0)
    {rate : ℕ → ℝ} (hr : ∀ t, 0 ≤ rate t) {slotLen : ℝ} (hΔ : 0 ≤ slotLen) :
    Antitone (queueTrajectory q0 rate slotLen) :=
  antitone_nat_of_succ_le fun t ↦
    remainingQueue_le (queueTrajectory_nonneg hq0 rate slotLen t) (hr t) hΔ

/-- Once a buffer trajectory reaches `0` at slot `t0`, it remains `0` at all subsequent slots
`t ≥ t0` under nonnegative rates and slot duration. -/
theorem queueTrajectory_eq_zero_of_le {q0 : ℝ} {rate : ℕ → ℝ} (hr : ∀ s, 0 ≤ rate s)
    {slotLen : ℝ} (hΔ : 0 ≤ slotLen) {t0 t : ℕ}
    (ht0 : queueTrajectory q0 rate slotLen t0 = 0) (hle : t0 ≤ t) :
    queueTrajectory q0 rate slotLen t = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simpa using ht0
  | succ k ih =>
    rw [← add_assoc, queueTrajectory_succ, ih (Nat.le_add_right t0 k),
      remainingQueue_eq_max_sub, zero_sub, max_eq_left]
    exact neg_nonpos.mpr (mul_nonneg (hr (t0 + k)) hΔ)

/-- Cumulative buffer conservation law: over any prefix `0, ..., t - 1`, the sum of transmitted
loads plus the remaining queue at slot `t` equals the initial backlog `q0`. -/
theorem sum_transmittedLoad_add_queueTrajectory (q0 : ℝ) (rate : ℕ → ℝ) (slotLen : ℝ) (t : ℕ) :
    ∑ s ∈ Finset.range t, transmittedLoad (queueTrajectory q0 rate slotLen s) (rate s) slotLen +
      queueTrajectory q0 rate slotLen t = q0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, queueTrajectory_succ, add_assoc,
      transmittedLoad_add_remainingQueue, ih]

/-- Cumulative transmitted data over any prefix `0, ..., t - 1` never exceeds `q0` when `0 ≤ q0`.
-/
theorem sum_transmittedLoad_le {q0 : ℝ} (hq0 : 0 ≤ q0) (rate : ℕ → ℝ) (slotLen : ℝ) (t : ℕ) :
    ∑ s ∈ Finset.range t, transmittedLoad (queueTrajectory q0 rate slotLen s) (rate s) slotLen ≤
      q0 := by
  have hcons := sum_transmittedLoad_add_queueTrajectory q0 rate slotLen t
  have hnonneg := queueTrajectory_nonneg hq0 rate slotLen t
  linarith

/-- Buffer trajectory is monotone in the initial queue size `q0`. -/
theorem queueTrajectory_mono_init {q0 q0' : ℝ} (hq : q0 ≤ q0')
    (rate : ℕ → ℝ) (slotLen : ℝ) (t : ℕ) :
    queueTrajectory q0 rate slotLen t ≤ queueTrajectory q0' rate slotLen t := by
  induction t with
  | zero => exact hq
  | succ t ih =>
    rw [queueTrajectory_succ, queueTrajectory_succ]
    exact remainingQueue_mono_left ih (rate t) slotLen

/-- Buffer trajectory is antitone in the transmission rate sequence when `0 ≤ slotLen`. -/
theorem queueTrajectory_anti_rate (q0 : ℝ) {rate rate' : ℕ → ℝ} (hr : ∀ s, rate s ≤ rate' s)
    {slotLen : ℝ} (hΔ : 0 ≤ slotLen) (t : ℕ) :
    queueTrajectory q0 rate' slotLen t ≤ queueTrajectory q0 rate slotLen t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [queueTrajectory_succ, queueTrajectory_succ]
    exact (remainingQueue_mono_left ih (rate' t) slotLen).trans
      (remainingQueue_anti_rate (queueTrajectory q0 rate slotLen t) (hr t) hΔ)

private lemma queueTrajectory_le_max_sub {q0 : ℝ} {rate : ℕ → ℝ} {rMin : ℝ}
    (hrMin : 0 < rMin) (hr : ∀ t, rMin ≤ rate t) {slotLen : ℝ} (hΔ : 0 < slotLen) (t : ℕ) :
    queueTrajectory q0 rate slotLen t ≤ max 0 (q0 - (t : ℝ) * (rMin * slotLen)) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [queueTrajectory_succ, remainingQueue_eq_max_sub]
    refine max_le (le_max_left _ _) ?_
    have hpos_cap : 0 < rMin * slotLen := mul_pos hrMin hΔ
    have hcap : rMin * slotLen ≤ rate t * slotLen := mul_le_mul_of_nonneg_right (hr t) hΔ.le
    rcases le_total (q0 - (t : ℝ) * (rMin * slotLen)) 0 with hneg | hpos
    · rw [max_eq_left hneg] at ih
      have h1 : queueTrajectory q0 rate slotLen t - rate t * slotLen ≤ 0 := by linarith
      exact h1.trans (le_max_left _ _)
    · rw [max_eq_right hpos] at ih
      have h1 : queueTrajectory q0 rate slotLen t - rate t * slotLen ≤
          q0 - ((t + 1 : ℕ) : ℝ) * (rMin * slotLen) := by
        push_cast
        linarith
      exact h1.trans (le_max_right _ _)

/-- Finite-time buffer depletion: if `0 ≤ q0`, `0 < slotLen`, and the transmission rate is bounded
below by `rMin > 0` in every slot, then the buffer empties at some finite slot `t`. -/
theorem exists_queueTrajectory_eq_zero_of_pos_rate {q0 : ℝ} (hq0 : 0 ≤ q0)
    {rate : ℕ → ℝ} {rMin : ℝ} (hrMin : 0 < rMin) (hr : ∀ t, rMin ≤ rate t)
    {slotLen : ℝ} (hΔ : 0 < slotLen) :
    ∃ t, queueTrajectory q0 rate slotLen t = 0 := by
  obtain ⟨N, hN⟩ := Archimedean.arch q0 (mul_pos hrMin hΔ)
  refine ⟨N, le_antisymm ?_ (queueTrajectory_nonneg hq0 rate slotLen N)⟩
  have hle := queueTrajectory_le_max_sub (q0 := q0) hrMin hr hΔ N
  have hsub : q0 - (N : ℝ) * (rMin * slotLen) ≤ 0 := by
    rw [nsmul_eq_mul] at hN
    linarith
  rwa [max_eq_left hsub] at hle

end Trajectory

/-! ### Soft Handover Conservation and TTL Deadline Compliance -/

section HandoverAndTTL

/-- Soft handover buffer state transfer `(0, remainingQueue queue rate slotLen)`: the departing
satellite's buffer for the user is cleared to `0` and the remaining untransmitted load is
transferred to the next associated satellite. -/
def handoverTransfer (queue rate slotLen : ℝ) : ℝ × ℝ :=
  (0, remainingQueue queue rate slotLen)

lemma handoverTransfer_def (queue rate slotLen : ℝ) :
    handoverTransfer queue rate slotLen = (0, remainingQueue queue rate slotLen) := rfl

@[simp, grind =]
lemma handoverTransfer_apply (queue rate slotLen : ℝ) :
    handoverTransfer queue rate slotLen = (0, remainingQueue queue rate slotLen) := rfl

/-- Total remaining buffer data is conserved across a soft handover transfer. -/
theorem handoverTransfer_sum (q r ΔT : ℝ) :
    (handoverTransfer q r ΔT).1 + (handoverTransfer q r ΔT).2 = remainingQueue q r ΔT := by
  simp [handoverTransfer_apply]

/-- Time-to-live (TTL) deadline compliance predicate: a queue trajectory `q` meets deadline
`ttl` if the remaining buffer queue at slot `ttl` equals `0`. -/
def WithinTTL (ttl : ℕ) (q : ℕ → ℝ) : Prop :=
  q ttl = 0

lemma withinTTL_def (ttl : ℕ) (q : ℕ → ℝ) :
    WithinTTL ttl q ↔ q ttl = 0 := Iff.rfl

@[simp, grind =]
lemma withinTTL_iff (ttl : ℕ) (q : ℕ → ℝ) :
    WithinTTL ttl q ↔ q ttl = 0 := Iff.rfl

/-- TTL deadline compliance is monotone in the deadline `ttl` whenever `q` is nonnegative and
antitone. -/
theorem withinTTL_mono {q : ℕ → ℝ} (hq_nonneg : ∀ t, 0 ≤ q t) (hq_anti : Antitone q)
    {ttl₁ ttl₂ : ℕ} (httl : ttl₁ ≤ ttl₂) :
    WithinTTL ttl₁ q → WithinTTL ttl₂ q := by
  intro h1
  rw [withinTTL_iff] at h1 ⊢
  exact le_antisymm (h1 ▸ hq_anti httl) (hq_nonneg ttl₂)

end HandoverAndTTL

/-! ### Waiting Clock, Completion Slot, and Total Downlink Latency -/

section Latency

/-- Cumulative waiting-clock state at the beginning of slot `t`: initialized to `0` at slot `0`
and incremented by `slotLen` at step `t + 1` whenever `q (t + 1) ≠ 0`. -/
noncomputable def waitingClock (q : ℕ → ℝ) (slotLen : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
      if q (t + 1) ≠ 0 then waitingClock q slotLen t + slotLen else waitingClock q slotLen t

lemma waitingClock_def (q : ℕ → ℝ) (slotLen : ℝ) (t : ℕ) :
    waitingClock q slotLen t =
      match t with
      | 0 => 0
      | s + 1 =>
          if q (s + 1) ≠ 0 then waitingClock q slotLen s + slotLen
          else waitingClock q slotLen s := by
  cases t <;> rfl

@[simp, grind =]
lemma waitingClock_zero (q : ℕ → ℝ) (slotLen : ℝ) :
    waitingClock q slotLen 0 = 0 := rfl

@[simp, grind =]
lemma waitingClock_succ (q : ℕ → ℝ) (slotLen : ℝ) (t : ℕ) :
    waitingClock q slotLen (t + 1) =
      if q (t + 1) ≠ 0 then waitingClock q slotLen t + slotLen else waitingClock q slotLen t := rfl

/-- Pre-slot waiting-clock state at slot `t`: initialized to `0` at slot `0` and incremented by
`slotLen` at step `t + 1` whenever `q t ≠ 0` (measuring total elapsed slot duration while data
remains in the buffer). -/
noncomputable def preSlotWaitingClock (q : ℕ → ℝ) (slotLen : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
      if q t ≠ 0 then preSlotWaitingClock q slotLen t + slotLen
      else preSlotWaitingClock q slotLen t

lemma preSlotWaitingClock_def (q : ℕ → ℝ) (slotLen : ℝ) (t : ℕ) :
    preSlotWaitingClock q slotLen t =
      match t with
      | 0 => 0
      | s + 1 =>
          if q s ≠ 0 then preSlotWaitingClock q slotLen s + slotLen
          else preSlotWaitingClock q slotLen s := by
  cases t <;> rfl

@[simp, grind =]
lemma preSlotWaitingClock_zero (q : ℕ → ℝ) (slotLen : ℝ) :
    preSlotWaitingClock q slotLen 0 = 0 := rfl

@[simp, grind =]
lemma preSlotWaitingClock_succ (q : ℕ → ℝ) (slotLen : ℝ) (t : ℕ) :
    preSlotWaitingClock q slotLen (t + 1) =
      if q t ≠ 0 then preSlotWaitingClock q slotLen t + slotLen
      else preSlotWaitingClock q slotLen t := rfl

/-- Waiting clock is nonnegative at every slot when `0 ≤ slotLen`. -/
theorem waitingClock_nonneg (q : ℕ → ℝ) {slotLen : ℝ} (hΔ : 0 ≤ slotLen) (t : ℕ) :
    0 ≤ waitingClock q slotLen t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [waitingClock_succ]
    split_ifs
    · exact add_nonneg ih hΔ
    · exact ih

/-- Pre-slot waiting clock is nonnegative at every slot when `0 ≤ slotLen`. -/
theorem preSlotWaitingClock_nonneg (q : ℕ → ℝ) {slotLen : ℝ} (hΔ : 0 ≤ slotLen) (t : ℕ) :
    0 ≤ preSlotWaitingClock q slotLen t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [preSlotWaitingClock_succ]
    split_ifs
    · exact add_nonneg ih hΔ
    · exact ih

/-- Waiting clock is monotone in the slot index when `0 ≤ slotLen`. -/
theorem monotone_waitingClock (q : ℕ → ℝ) {slotLen : ℝ} (hΔ : 0 ≤ slotLen) :
    Monotone (waitingClock q slotLen) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [waitingClock_succ]
    split_ifs
    · exact le_add_of_nonneg_right hΔ
    · exact le_rfl

/-- Pre-slot waiting clock is monotone in the slot index when `0 ≤ slotLen`. -/
theorem monotone_preSlotWaitingClock (q : ℕ → ℝ) {slotLen : ℝ} (hΔ : 0 ≤ slotLen) :
    Monotone (preSlotWaitingClock q slotLen) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [preSlotWaitingClock_succ]
    split_ifs
    · exact le_add_of_nonneg_right hΔ
    · exact le_rfl

/-- Once `q s = 0` for all `s ≥ t0`, the waiting clock remains constant from `t0` onwards. -/
theorem waitingClock_eq_of_zero_from {q : ℕ → ℝ} {t0 : ℕ} (hzero : ∀ s, t0 ≤ s → q s = 0)
    (slotLen : ℝ) {t : ℕ} (hle : t0 ≤ t) :
    waitingClock q slotLen t = waitingClock q slotLen t0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, waitingClock_succ,
      ite_eq_right (not_not.mpr (hzero (t0 + k + 1) (by omega)))]
    exact ih (Nat.le_add_right t0 k)

/-- Once `q s = 0` for all `s ≥ t0`, the pre-slot waiting clock remains constant from `t0`
onwards. -/
theorem preSlotWaitingClock_eq_of_zero_from {q : ℕ → ℝ} {t0 : ℕ}
    (hzero : ∀ s, t0 ≤ s → q s = 0) (slotLen : ℝ) {t : ℕ} (hle : t0 ≤ t) :
    preSlotWaitingClock q slotLen t = preSlotWaitingClock q slotLen t0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, preSlotWaitingClock_succ,
      ite_eq_right (not_not.mpr (hzero (t0 + k) (by omega)))]
    exact ih (Nat.le_add_right t0 k)

/-- If the buffer is strictly nonempty for all slots `j < k` and empties at slot `k ≥ 1`, then
`waitingClock q ΔT k = ((k - 1 : ℕ) : ℝ) * ΔT`. -/
theorem waitingClock_eq_pred_mul {q : ℕ → ℝ} (ΔT : ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hpos : ∀ j < k, q j ≠ 0) (hk0 : q k = 0) :
    waitingClock q ΔT k = ((k - 1 : ℕ) : ℝ) * ΔT := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  have hprefix : ∀ i ≤ m, waitingClock q ΔT i = (i : ℝ) * ΔT := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [waitingClock_succ, ite_eq_left (hpos (i + 1) (by omega)), ih (Nat.le_of_succ_le hi)]
      push_cast
      ring
  rw [waitingClock_succ, ite_eq_right (not_not.mpr hk0), hprefix m le_rfl]
  simp

/-- If the buffer is strictly nonempty for all slots `j < k`, then
`preSlotWaitingClock q ΔT k = (k : ℝ) * ΔT`. -/
theorem preSlotWaitingClock_eq_mul {q : ℕ → ℝ} (ΔT : ℝ) {k : ℕ} (hpos : ∀ j < k, q j ≠ 0) :
    preSlotWaitingClock q ΔT k = (k : ℝ) * ΔT := by
  have hprefix : ∀ i ≤ k, preSlotWaitingClock q ΔT i = (i : ℝ) * ΔT := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [preSlotWaitingClock_succ, ite_eq_left (hpos i (by omega)), ih (Nat.le_of_succ_le hi)]
      push_cast
      ring
  exact hprefix k le_rfl

/-- When the buffer is nonempty for all slots `j < k` and empties at slot `k ≥ 1`, the pre-slot
waiting clock at `k` exceeds `waitingClock q ΔT k` by one slot duration `ΔT`. -/
theorem preSlotWaitingClock_eq_waitingClock_add {q : ℕ → ℝ} (ΔT : ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hpos : ∀ j < k, q j ≠ 0) (hk0 : q k = 0) :
    preSlotWaitingClock q ΔT k = waitingClock q ΔT k + ΔT := by
  rw [preSlotWaitingClock_eq_mul ΔT hpos, waitingClock_eq_pred_mul ΔT hk1 hpos hk0]
  have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hk1
  rw [← hk_cast]
  ring

/-- Earliest time slot at which queue trajectory `q` reaches `0`, given an existence witness
`h : ∃ t, q t = 0`. -/
noncomputable def completionSlot (q : ℕ → ℝ) (h : ∃ t, q t = 0) : ℕ :=
  Nat.find h

lemma completionSlot_def (q : ℕ → ℝ) (h : ∃ t, q t = 0) :
    completionSlot q h = Nat.find h := rfl

@[simp, grind =]
lemma completionSlot_apply (q : ℕ → ℝ) (h : ∃ t, q t = 0) :
    completionSlot q h = Nat.find h := rfl

/-- At `completionSlot q h`, the queue equals `0`. -/
theorem completionSlot_spec (q : ℕ → ℝ) (h : ∃ t, q t = 0) :
    q (completionSlot q h) = 0 :=
  Nat.find_spec h

/-- For every slot strictly before `completionSlot q h`, the queue is nonzero. -/
theorem lt_completionSlot_ne {q : ℕ → ℝ} (h : ∃ t, q t = 0) {t : ℕ}
    (ht : t < completionSlot q h) :
    q t ≠ 0 :=
  Nat.find_min h ht

/-- Any slot `t` with `q t = 0` bounds `completionSlot q h` from above. -/
theorem completionSlot_le_of_eq_zero {q : ℕ → ℝ} (h : ∃ t, q t = 0) {t : ℕ} (ht : q t = 0) :
    completionSlot q h ≤ t :=
  Nat.find_le ht

/-- Completion slot is monotone in the initial queue backlog `q0`. -/
theorem completionSlot_mono_init {q0 q0' : ℝ} (hq0 : 0 ≤ q0) (hq : q0 ≤ q0')
    (rate : ℕ → ℝ) (slotLen : ℝ)
    (h : ∃ t, queueTrajectory q0 rate slotLen t = 0)
    (h' : ∃ t, queueTrajectory q0' rate slotLen t = 0) :
    completionSlot (queueTrajectory q0 rate slotLen) h ≤
      completionSlot (queueTrajectory q0' rate slotLen) h' := by
  set t' := completionSlot (queueTrajectory q0' rate slotLen) h'
  have ht' : queueTrajectory q0' rate slotLen t' = 0 := completionSlot_spec _ h'
  have hle : queueTrajectory q0 rate slotLen t' ≤ 0 :=
    (queueTrajectory_mono_init hq rate slotLen t').trans_eq ht'
  have hzero : queueTrajectory q0 rate slotLen t' = 0 :=
    le_antisymm hle (queueTrajectory_nonneg hq0 rate slotLen t')
  exact completionSlot_le_of_eq_zero h hzero

/-- Completion slot is antitone in the transmission rate sequence when `0 ≤ slotLen`. -/
theorem completionSlot_anti_rate {q0 : ℝ} (hq0 : 0 ≤ q0)
    {rate rate' : ℕ → ℝ} (hr : ∀ s, rate s ≤ rate' s) {slotLen : ℝ} (hΔ : 0 ≤ slotLen)
    (h : ∃ t, queueTrajectory q0 rate slotLen t = 0)
    (h' : ∃ t, queueTrajectory q0 rate' slotLen t = 0) :
    completionSlot (queueTrajectory q0 rate' slotLen) h' ≤
      completionSlot (queueTrajectory q0 rate slotLen) h := by
  set t := completionSlot (queueTrajectory q0 rate slotLen) h
  have ht : queueTrajectory q0 rate slotLen t = 0 := completionSlot_spec _ h
  have hle : queueTrajectory q0 rate' slotLen t ≤ 0 :=
    (queueTrajectory_anti_rate q0 hr hΔ t).trans_eq ht
  have hzero : queueTrajectory q0 rate' slotLen t = 0 :=
    le_antisymm hle (queueTrajectory_nonneg hq0 rate' slotLen t)
  exact completionSlot_le_of_eq_zero h' hzero

/-- Overall buffer latency `t* - t0` (in time slots) for data arriving at slot `t0`, where `t*`
is the earliest slot `t ≥ t0` with `q t = 0`. -/
noncomputable def bufferLatency (t0 : ℕ) (q : ℕ → ℝ) (h : ∃ t ≥ t0, q t = 0) : ℕ :=
  Nat.find h - t0

lemma bufferLatency_def (t0 : ℕ) (q : ℕ → ℝ) (h : ∃ t ≥ t0, q t = 0) :
    bufferLatency t0 q h = Nat.find h - t0 := rfl

@[simp, grind =]
lemma bufferLatency_apply (t0 : ℕ) (q : ℕ → ℝ) (h : ∃ t ≥ t0, q t = 0) :
    bufferLatency t0 q h = Nat.find h - t0 := rfl

/-- Adding arrival slot `t0` to `bufferLatency t0 q h` recovers the completion slot `Nat.find h`.
-/
theorem add_bufferLatency_eq_find (t0 : ℕ) (q : ℕ → ℝ) (h : ∃ t ≥ t0, q t = 0) :
    t0 + bufferLatency t0 q h = Nat.find h :=
  Nat.add_sub_of_le (Nat.find_spec h).1

/-- When data arrives at slot `t0 = 0`, `bufferLatency 0 q h` equals `completionSlot q h0`. -/
theorem bufferLatency_eq_completionSlot (q : ℕ → ℝ)
    (h : ∃ t ≥ 0, q t = 0) (h0 : ∃ t, q t = 0) :
    bufferLatency 0 q h = completionSlot q h0 := by
  rw [bufferLatency_apply, Nat.sub_zero, completionSlot_apply]
  exact le_antisymm
    (Nat.find_le ⟨Nat.zero_le _, Nat.find_spec h0⟩)
    (Nat.find_le (Nat.find_spec h).2)

/-- Pointwise monotonicity of `bufferLatency`: if `0 ≤ q t ≤ q' t` for all `t ≥ t0`, then
`bufferLatency t0 q h ≤ bufferLatency t0 q' h'`. -/
theorem bufferLatency_mono {t0 : ℕ} {q q' : ℕ → ℝ}
    (hq_nonneg : ∀ t ≥ t0, 0 ≤ q t) (hq_le : ∀ t ≥ t0, q t ≤ q' t)
    (h : ∃ t ≥ t0, q t = 0) (h' : ∃ t ≥ t0, q' t = 0) :
    bufferLatency t0 q h ≤ bufferLatency t0 q' h' := by
  rw [bufferLatency_apply, bufferLatency_apply]
  obtain ⟨ht0, hq'0⟩ := Nat.find_spec h'
  have hq0 : q (Nat.find h') = 0 :=
    le_antisymm ((hq_le (Nat.find h') ht0).trans_eq hq'0) (hq_nonneg (Nat.find h') ht0)
  exact Nat.sub_le_sub_right (Nat.find_le ⟨ht0, hq0⟩) t0

/-- Total downlink buffer latency summed across `U` active ground user terminals. -/
noncomputable def totalBufferLatency {U : ℕ} (t0 : Fin U → ℕ) (q : Fin U → ℕ → ℝ)
    (h : ∀ u, ∃ t ≥ t0 u, q u t = 0) : ℕ :=
  ∑ u : Fin U, bufferLatency (t0 u) (q u) (h u)

lemma totalBufferLatency_def {U : ℕ} (t0 : Fin U → ℕ) (q : Fin U → ℕ → ℝ)
    (h : ∀ u, ∃ t ≥ t0 u, q u t = 0) :
    totalBufferLatency t0 q h = ∑ u : Fin U, bufferLatency (t0 u) (q u) (h u) := rfl

@[simp, grind =]
lemma totalBufferLatency_apply {U : ℕ} (t0 : Fin U → ℕ) (q : Fin U → ℕ → ℝ)
    (h : ∀ u, ∃ t ≥ t0 u, q u t = 0) :
    totalBufferLatency t0 q h = ∑ u : Fin U, bufferLatency (t0 u) (q u) (h u) := rfl

/-- Total downlink buffer latency is nonnegative. -/
theorem totalBufferLatency_nonneg {U : ℕ} (t0 : Fin U → ℕ) (q : Fin U → ℕ → ℝ)
    (h : ∀ u, ∃ t ≥ t0 u, q u t = 0) :
    0 ≤ totalBufferLatency t0 q h :=
  Nat.zero_le _

/-- Pointwise monotonicity of `totalBufferLatency`: if `0 ≤ q u t ≤ q' u t` for all `u` and
`t ≥ t0 u`, then `totalBufferLatency t0 q h ≤ totalBufferLatency t0 q' h'`. -/
theorem totalBufferLatency_mono {U : ℕ} (t0 : Fin U → ℕ) {q q' : Fin U → ℕ → ℝ}
    (hq_nonneg : ∀ u, ∀ t ≥ t0 u, 0 ≤ q u t) (hq_le : ∀ u, ∀ t ≥ t0 u, q u t ≤ q' u t)
    (h : ∀ u, ∃ t ≥ t0 u, q u t = 0) (h' : ∀ u, ∃ t ≥ t0 u, q' u t = 0) :
    totalBufferLatency t0 q h ≤ totalBufferLatency t0 q' h' :=
  Finset.sum_le_sum fun u _ ↦ bufferLatency_mono (hq_nonneg u) (hq_le u) (h u) (h' u)

/-- Total downlink buffer latency is monotone in the vector of initial queue backlogs `q0`. -/
theorem totalBufferLatency_mono_init {U : ℕ} (t0 : Fin U → ℕ)
    {q0 q0' : Fin U → ℝ} (hq0 : ∀ u, 0 ≤ q0 u) (hq : ∀ u, q0 u ≤ q0' u)
    (rate : Fin U → ℕ → ℝ) (slotLen : ℝ)
    (h : ∀ u, ∃ t ≥ t0 u, queueTrajectory (q0 u) (rate u) slotLen t = 0)
    (h' : ∀ u, ∃ t ≥ t0 u, queueTrajectory (q0' u) (rate u) slotLen t = 0) :
    totalBufferLatency t0 (fun u ↦ queueTrajectory (q0 u) (rate u) slotLen) h ≤
      totalBufferLatency t0 (fun u ↦ queueTrajectory (q0' u) (rate u) slotLen) h' :=
  totalBufferLatency_mono t0
    (fun u t _ ↦ queueTrajectory_nonneg (hq0 u) (rate u) slotLen t)
    (fun u t _ ↦ queueTrajectory_mono_init (hq u) (rate u) slotLen t) h h'

/-- Total downlink buffer latency for arrival-shifted queue trajectories
`t ↦ queueTrajectory (q0 u) (rate u) slotLen (t - t0 u)` is monotone in the initial queue
backlogs `q0`. -/
theorem totalBufferLatency_mono_init_shifted {U : ℕ} (t0 : Fin U → ℕ)
    {q0 q0' : Fin U → ℝ} (hq0 : ∀ u, 0 ≤ q0 u) (hq : ∀ u, q0 u ≤ q0' u)
    (rate : Fin U → ℕ → ℝ) (slotLen : ℝ)
    (h : ∀ u, ∃ t ≥ t0 u, queueTrajectory (q0 u) (rate u) slotLen (t - t0 u) = 0)
    (h' : ∀ u, ∃ t ≥ t0 u, queueTrajectory (q0' u) (rate u) slotLen (t - t0 u) = 0) :
    totalBufferLatency t0 (fun u t ↦ queueTrajectory (q0 u) (rate u) slotLen (t - t0 u)) h ≤
      totalBufferLatency t0 (fun u t ↦ queueTrajectory (q0' u) (rate u) slotLen (t - t0 u)) h' :=
  totalBufferLatency_mono t0
    (fun u t _ ↦ queueTrajectory_nonneg (hq0 u) (rate u) slotLen (t - t0 u))
    (fun u t _ ↦ queueTrajectory_mono_init (hq u) (rate u) slotLen (t - t0 u)) h h'

/-- Total downlink buffer latency is antitone in the per-user transmission rate sequences when
`0 ≤ slotLen`. -/
theorem totalBufferLatency_anti_rate {U : ℕ} (t0 : Fin U → ℕ) {q0 : Fin U → ℝ}
    (hq0 : ∀ u, 0 ≤ q0 u) {rate rate' : Fin U → ℕ → ℝ} (hr : ∀ u s, rate u s ≤ rate' u s)
    {slotLen : ℝ} (hΔ : 0 ≤ slotLen)
    (h : ∀ u, ∃ t ≥ t0 u, queueTrajectory (q0 u) (rate u) slotLen t = 0)
    (h' : ∀ u, ∃ t ≥ t0 u, queueTrajectory (q0 u) (rate' u) slotLen t = 0) :
    totalBufferLatency t0 (fun u ↦ queueTrajectory (q0 u) (rate' u) slotLen) h' ≤
      totalBufferLatency t0 (fun u ↦ queueTrajectory (q0 u) (rate u) slotLen) h :=
  totalBufferLatency_mono t0
    (fun u t _ ↦ queueTrajectory_nonneg (hq0 u) (rate' u) slotLen t)
    (fun u t _ ↦ queueTrajectory_anti_rate (q0 u) (hr u) hΔ t) h' h

end Latency

/-! ### Benchmark Witness -/

section Benchmark

/-- Non-degenerate multi-slot trajectory, waiting clock, completion slot, and TTL benchmark on
`q0 = 7`, `slotLen = 2`, and time-varying positive rates. -/
theorem benchmark_queue_latency_witness :
    let rate : ℕ → ℝ := fun
      | 0 => 2
      | 1 => 3
      | _ => 4
    let q := queueTrajectory 7 rate 2
    q 0 = 7 ∧ q 1 = 3 ∧ q 2 = 0 ∧
    WithinTTL 2 q ∧ ¬ WithinTTL 1 q ∧
    waitingClock q 2 2 = 2 ∧
    preSlotWaitingClock q 2 2 = 4 ∧
    ∃ h : ∃ t, q t = 0, completionSlot q h = 2 := by
  intro rate q
  have h0 : q 0 = 7 := rfl
  have h1 : q 1 = 3 := by
    change remainingQueue 7 (rate 0) 2 = 3
    rw [remainingQueue_apply]
    norm_num [rate]
  have h2 : q 2 = 0 := by
    change remainingQueue (q 1) (rate 1) 2 = 0
    rw [h1, remainingQueue_apply]
    norm_num [rate]
  refine ⟨h0, h1, h2, h2, ?_, ?_, ?_, ⟨2, h2⟩, ?_⟩
  · rw [withinTTL_iff, h1]
    norm_num
  · rw [waitingClock_succ, ite_eq_right (not_not.mpr h2), waitingClock_succ,
      ite_eq_left (by rw [h1]; norm_num), waitingClock_zero]
    norm_num
  · rw [preSlotWaitingClock_succ, ite_eq_left (by rw [h1]; norm_num),
      preSlotWaitingClock_succ, ite_eq_left (by rw [h0]; norm_num), preSlotWaitingClock_zero]
    norm_num
  · refine le_antisymm (completionSlot_le_of_eq_zero ⟨2, h2⟩ h2) ?_
    by_contra hlt
    have hlt2 : completionSlot q ⟨2, h2⟩ < 2 := Nat.lt_of_not_ge hlt
    have hspec := completionSlot_spec q ⟨2, h2⟩
    interval_cases k : completionSlot q ⟨2, h2⟩
    · rw [h0] at hspec; norm_num at hspec
    · rw [h1] at hspec; norm_num at hspec

/-- Two-user downlink buffer latency witness verifying `totalBufferLatency = 3` for distinct
initial queue backlogs `7` and `5` and arrival slots `0` and `1`. -/
theorem benchmark_totalBufferLatency_witness :
    let rate : ℕ → ℝ := fun
      | 0 => 2
      | 1 => 3
      | _ => 4
    let t0 : Fin 2 → ℕ := fun u ↦ if u = 0 then 0 else 1
    let q : Fin 2 → ℕ → ℝ := fun u ↦ queueTrajectory (if u = 0 then 7 else 5) rate 2
    ∃ h : ∀ u, ∃ t ≥ t0 u, q u t = 0, totalBufferLatency t0 q h = 3 := by
  intro rate t0 q
  have hq0_0 : q 0 0 = 7 := rfl
  have hq0_1 : q 0 1 = 3 := by
    change remainingQueue 7 (rate 0) 2 = 3
    rw [remainingQueue_apply]; norm_num [rate]
  have hq0_2 : q 0 2 = 0 := by
    change remainingQueue (q 0 1) (rate 1) 2 = 0
    rw [hq0_1, remainingQueue_apply]; norm_num [rate]
  have hq1_0 : q 1 0 = 5 := rfl
  have hq1_1 : q 1 1 = 1 := by
    change remainingQueue 5 (rate 0) 2 = 1
    rw [remainingQueue_apply]; norm_num [rate]
  have hq1_2 : q 1 2 = 0 := by
    change remainingQueue (q 1 1) (rate 1) 2 = 0
    rw [hq1_1, remainingQueue_apply]; norm_num [rate]
  have hex : ∀ u, ∃ t ≥ t0 u, q u t = 0 := fun u ↦ by
    fin_cases u
    · exact ⟨2, by simp [t0], hq0_2⟩
    · exact ⟨2, by simp [t0], hq1_2⟩
  refine ⟨hex, ?_⟩
  rw [totalBufferLatency_apply, Fin.sum_univ_two, bufferLatency_apply, bufferLatency_apply]
  have hf0 : Nat.find (hex 0) = 2 := by
    refine le_antisymm (Nat.find_le ⟨by simp [t0], hq0_2⟩) ?_
    by_contra hlt
    have hlt2 : Nat.find (hex 0) < 2 := Nat.lt_of_not_ge hlt
    have hspec := (Nat.find_spec (hex 0)).2
    interval_cases k : Nat.find (hex 0)
    · rw [hq0_0] at hspec; norm_num at hspec
    · rw [hq0_1] at hspec; norm_num at hspec
  have hf1 : Nat.find (hex 1) = 2 := by
    refine le_antisymm (Nat.find_le ⟨by simp [t0], hq1_2⟩) ?_
    by_contra hlt
    have hlt2 : Nat.find (hex 1) < 2 := Nat.lt_of_not_ge hlt
    have hspec := (Nat.find_spec (hex 1)).2
    interval_cases k : Nat.find (hex 1)
    · rw [hq1_0] at hspec; norm_num at hspec
    · rw [hq1_1] at hspec; norm_num at hspec
  rw [hf0, hf1]
  simp [t0]

end Benchmark

end Papers.arxiv_2411_09600
