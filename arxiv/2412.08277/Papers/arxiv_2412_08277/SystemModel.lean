module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengchuan Chen, Yi Qu, Nikolaos Pappas,
   Chaowei Tang, Min Wang, Tony Q. S. Quek, "Analysis of Age of Information for A Discrete-Time
   hybrid Dual-Queue System", arXiv:2412.08277 (v1), https://arxiv.org/abs/2412.08277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Evolution and Period Coupling for the Discrete-Time Geo-D System

This module formalizes the deterministic queue dynamics, AoI evolution, period-1 Markovian
coupling, and boundary cases of Chen, Qu, Pappas, Tang, Wang, and Quek
(`arXiv:2412.08277v1`), under standard Lean axioms. Two sensors observe a common physical source
under the zero-wait (ZW) policy over slotted time:

* Sensor A transmits through a wireless block-fading channel modeled as a `ZW/Geo/1` queue whose
  slot-by-slot service completion indicator `finishA : ℕ → Bool` succeeds in slot `t` when
  `finishA t = true`.
* Sensor B transmits over a dedicated deterministic channel modeled as a `ZW/D/1` queue with
  constant service time `T` slots.
* The monitor tracks the Age of Information (AoI) `Δ[t] = t - u(t)` from the most recently
  received update timestamp `u(t)`.

## Main declarations

* `zwGeoStep`, `zwGeoState`, `zwGeoAoI`, `zwGeoIsValid`, `zwGeoPeak`: single-queue `ZW/Geo/1`
  timestamp evolution, instantaneous AoI, valid-update indicator, and peak AoI.
* `zwDStep`, `zwDState`, `zwDAoI`, `zwDIsValid`, `zwDPeak`: single-queue `ZW/D/1` deterministic
  timestamp evolution, instantaneous AoI, valid-update indicator, and peak AoI.
* `geoDStep`, `geoDState`, `geoDAoI`, `geoDIsValid`, `geoDPeak`: parallel `Geo-D` dual-queue
  evolution and performance metrics.
* `geoDState_fst_eq_max` and `geoDAoI_eq_min`: parallel decomposition equating `Geo-D` AoI to
  the pointwise minimum of the constituent `ZW/Geo/1` and `ZW/D/1` AoI processes.
* `geoDAoI_succ_eq` and `geoDIsValid_iff_lt`: slot-by-slot AoI recursion and strict-refresh
  characterization.
* `one_le_geoDAoI` and `two_le_geoDAoI_succ`: pathwise AoI lower bounds.
* `periodBlock`, `twoPeriodSeq`, `blockTrajectory`, and `geoD_period_coupling`: exact one-period
  Markovian coupling showing that every period `m ≥ 1` depends only on the two consecutive
  `T`-slot blocks.
* `geoDAoI_T_one`, `geoDAoI_all_true`, `geoDAoI_all_false`, `zwDAoI_period_sum`,
  `zwD_period_valid_count`, and `zwDPeak_period_sum`: exact boundary and single-queue `ZW/D/1`
  formulas.

## Source correspondence

* Section 2.1 (`Dual-Queue Model`): `zwGeoStep`, `zwDStep`, `geoDStep`.
* Section 2.2 (`Performance Metric`, Eqs. (1)–(2), boundary cases): `geoDAoI`, `geoDIsValid`,
  `geoDPeak`, `geoDAoI_succ_eq`, `geoDIsValid_iff_lt`, `geoDAoI_T_one`, `geoDAoI_all_true`,
  `geoDAoI_all_false`, `zwDAoI_period_sum`.
* Section 3.1 & Section 5.1 (parallel decomposition, period-1 coupling, `ZW/D/1` baseline):
  `geoDAoI_eq_min`, `geoD_period_coupling`, `zwDAoI_period_sum`, `zwD_period_valid_count`,
  `zwDPeak_period_sum`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2412_08277

/-! ### 1. Deterministic Queue Evolution, Parallel Decomposition, and AoI Recursion -/

/-- One-slot state transition `(u, genA)` for a single-server zero-wait queue with Bernoulli
completions. -/
def zwGeoStep (t : ℕ) (st : ℤ × ℤ) (b : Bool) : ℤ × ℤ :=
  (if b then max st.1 st.2 else st.1, if b then (t + 1 : ℤ) else st.2)

lemma zwGeoStep_def (t : ℕ) (st : ℤ × ℤ) (b : Bool) :
    zwGeoStep t st b =
      (if b then max st.1 st.2 else st.1, if b then (t + 1 : ℤ) else st.2) := rfl

@[simp] lemma zwGeoStep_true (t : ℕ) (st : ℤ × ℤ) :
    zwGeoStep t st true = (max st.1 st.2, (t + 1 : ℤ)) := rfl

@[simp] lemma zwGeoStep_false (t : ℕ) (st : ℤ × ℤ) : zwGeoStep t st false = st := rfl

/-- State trajectory `(u(n), genA(n))` of a `ZW/Geo/1` queue driven by `finishA` from `st₀`. -/
def zwGeoState (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => st₀
  | n + 1 => zwGeoStep n (zwGeoState finishA st₀ n) (finishA n)

@[simp] lemma zwGeoState_zero (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) :
    zwGeoState finishA st₀ 0 = st₀ := rfl

@[simp] lemma zwGeoState_succ (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    zwGeoState finishA st₀ (n + 1) = zwGeoStep n (zwGeoState finishA st₀ n) (finishA n) := rfl

/-- One-slot timestamp transition for a deterministic `ZW/D/1` queue with service period `T`. -/
def zwDStep (T : ℕ) (t : ℕ) (u : ℤ) : ℤ :=
  if (t + 1) % T = 0 then max u ((t + 1 : ℤ) - T) else u

lemma zwDStep_def (T : ℕ) (t : ℕ) (u : ℤ) :
    zwDStep T t u = if (t + 1) % T = 0 then max u ((t + 1 : ℤ) - T) else u := rfl

lemma zwDStep_of_mod_eq_zero {T t : ℕ} (h : (t + 1) % T = 0) (u : ℤ) :
    zwDStep T t u = max u ((t + 1 : ℤ) - T) := ite_eq_left h

lemma zwDStep_of_mod_ne_zero {T t : ℕ} (h : (t + 1) % T ≠ 0) (u : ℤ) :
    zwDStep T t u = u := ite_eq_right h

/-- Received-update timestamp trajectory `u(n)` of a `ZW/D/1` queue with service time `T`. -/
def zwDState (T : ℕ) (u₀ : ℤ) : ℕ → ℤ
  | 0 => u₀
  | n + 1 => zwDStep T n (zwDState T u₀ n)

@[simp] lemma zwDState_zero (T : ℕ) (u₀ : ℤ) : zwDState T u₀ 0 = u₀ := rfl

@[simp] lemma zwDState_succ (T : ℕ) (u₀ : ℤ) (n : ℕ) :
    zwDState T u₀ (n + 1) = zwDStep T n (zwDState T u₀ n) := rfl

/-- One-slot state transition for the parallel `Geo-D` dual-queue system with deterministic period
`T` and Sensor A completion indicator `b`. -/
def geoDStep (T : ℕ) (t : ℕ) (st : ℤ × ℤ) (b : Bool) : ℤ × ℤ :=
  let u1 := if b then max st.1 st.2 else st.1
  let u2 := if (t + 1) % T = 0 then max u1 ((t + 1 : ℤ) - T) else u1
  (u2, if b then (t + 1 : ℤ) else st.2)

lemma geoDStep_def (T : ℕ) (t : ℕ) (st : ℤ × ℤ) (b : Bool) :
    geoDStep T t st b =
      let u1 := if b then max st.1 st.2 else st.1
      let u2 := if (t + 1) % T = 0 then max u1 ((t + 1 : ℤ) - T) else u1
      (u2, if b then (t + 1 : ℤ) else st.2) := rfl

@[simp] lemma geoDStep_snd (T : ℕ) (t : ℕ) (st : ℤ × ℤ) (b : Bool) :
    (geoDStep T t st b).2 = if b then (t + 1 : ℤ) else st.2 := rfl

/-- State trajectory `(u(n), genA(n))` of the `Geo-D` dual-queue system starting from `st₀`. -/
def geoDState (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => st₀
  | n + 1 => geoDStep T n (geoDState T finishA st₀ n) (finishA n)

@[simp] lemma geoDState_zero (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) :
    geoDState T finishA st₀ 0 = st₀ := rfl

@[simp] lemma geoDState_succ (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    geoDState T finishA st₀ (n + 1) = geoDStep T n (geoDState T finishA st₀ n) (finishA n) := rfl

/-- Instantaneous Age of Information at slot `n` for the `Geo-D` dual-queue system. -/
def geoDAoI (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) : ℤ :=
  (n + 1 : ℤ) - (geoDState T finishA st₀ n).1

lemma geoDAoI_def (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    geoDAoI T finishA st₀ n = (n + 1 : ℤ) - (geoDState T finishA st₀ n).1 := rfl

/-- Instantaneous Age of Information at slot `n` for the single-queue `ZW/Geo/1` system. -/
def zwGeoAoI (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) : ℤ :=
  (n + 1 : ℤ) - (zwGeoState finishA st₀ n).1

lemma zwGeoAoI_def (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    zwGeoAoI finishA st₀ n = (n + 1 : ℤ) - (zwGeoState finishA st₀ n).1 := rfl

/-- Instantaneous Age of Information at slot `n` for the single-queue `ZW/D/1` system. -/
def zwDAoI (T : ℕ) (u₀ : ℤ) (n : ℕ) : ℤ := (n + 1 : ℤ) - zwDState T u₀ n

lemma zwDAoI_def (T : ℕ) (u₀ : ℤ) (n : ℕ) :
    zwDAoI T u₀ n = (n + 1 : ℤ) - zwDState T u₀ n := rfl

/-- Boolean indicator of whether a fresh update refreshes the monitor AoI at slot `n` in `Geo-D`. -/
def geoDIsValid (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) : Bool :=
  decide ((geoDState T finishA st₀ n).1 < (geoDState T finishA st₀ (n + 1)).1)

lemma geoDIsValid_def (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    geoDIsValid T finishA st₀ n =
      decide ((geoDState T finishA st₀ n).1 < (geoDState T finishA st₀ (n + 1)).1) := rfl

@[simp] lemma geoDIsValid_iff (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    geoDIsValid T finishA st₀ n = true ↔
      (geoDState T finishA st₀ n).1 < (geoDState T finishA st₀ (n + 1)).1 := by
  rw [geoDIsValid_def, decide_eq_true_eq]

/-- Boolean indicator of whether a fresh update refreshes the monitor AoI at slot `n` in
`ZW/Geo/1`. -/
def zwGeoIsValid (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) : Bool :=
  decide ((zwGeoState finishA st₀ n).1 < (zwGeoState finishA st₀ (n + 1)).1)

lemma zwGeoIsValid_def (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    zwGeoIsValid finishA st₀ n =
      decide ((zwGeoState finishA st₀ n).1 < (zwGeoState finishA st₀ (n + 1)).1) := rfl

@[simp] lemma zwGeoIsValid_iff (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    zwGeoIsValid finishA st₀ n = true ↔
      (zwGeoState finishA st₀ n).1 < (zwGeoState finishA st₀ (n + 1)).1 := by
  rw [zwGeoIsValid_def, decide_eq_true_eq]

/-- Boolean indicator of whether a fresh update refreshes the monitor AoI at slot `n` in
`ZW/D/1`. -/
def zwDIsValid (T : ℕ) (u₀ : ℤ) (n : ℕ) : Bool :=
  decide (zwDState T u₀ n < zwDState T u₀ (n + 1))

lemma zwDIsValid_def (T : ℕ) (u₀ : ℤ) (n : ℕ) :
    zwDIsValid T u₀ n = decide (zwDState T u₀ n < zwDState T u₀ (n + 1)) := rfl

@[simp] lemma zwDIsValid_iff (T : ℕ) (u₀ : ℤ) (n : ℕ) :
    zwDIsValid T u₀ n = true ↔ zwDState T u₀ n < zwDState T u₀ (n + 1) := by
  rw [zwDIsValid_def, decide_eq_true_eq]

/-- Peak AoI recorded at slot `n` in `Geo-D` when a valid update completes, and `0` otherwise. -/
def geoDPeak (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) : ℤ :=
  if geoDIsValid T finishA st₀ n then geoDAoI T finishA st₀ n else 0

lemma geoDPeak_def (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    geoDPeak T finishA st₀ n =
      if geoDIsValid T finishA st₀ n then geoDAoI T finishA st₀ n else 0 := rfl

/-- Peak AoI recorded at slot `n` in `ZW/Geo/1` when a valid update completes, and `0` otherwise. -/
def zwGeoPeak (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) : ℤ :=
  if zwGeoIsValid finishA st₀ n then zwGeoAoI finishA st₀ n else 0

lemma zwGeoPeak_def (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    zwGeoPeak finishA st₀ n =
      if zwGeoIsValid finishA st₀ n then zwGeoAoI finishA st₀ n else 0 := rfl

/-- Peak AoI recorded at slot `n` in `ZW/D/1` when a valid update completes, and `0` otherwise. -/
def zwDPeak (T : ℕ) (u₀ : ℤ) (n : ℕ) : ℤ :=
  if zwDIsValid T u₀ n then zwDAoI T u₀ n else 0

lemma zwDPeak_def (T : ℕ) (u₀ : ℤ) (n : ℕ) :
    zwDPeak T u₀ n = if zwDIsValid T u₀ n then zwDAoI T u₀ n else 0 := rfl

/-- Sensor A's in-service packet timestamp in `Geo-D` matches that of `ZW/Geo/1`. -/
theorem geoDState_snd_eq (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    (geoDState T finishA st₀ n).2 = (zwGeoState finishA st₀ n).2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [geoDState_succ, geoDStep_snd, zwGeoState_succ, zwGeoStep_def, ih]

/-- Parallel decomposition of the monitor timestamp: `Geo-D` timestamp equals the pointwise
maximum of the standalone `ZW/Geo/1` and `ZW/D/1` timestamps. -/
theorem geoDState_fst_eq_max (T : ℕ) (finishA : ℕ → Bool) (u₀ genA₀ : ℤ) (n : ℕ) :
    (geoDState T finishA (u₀, genA₀) n).1 =
      max (zwGeoState finishA (u₀, genA₀) n).1 (zwDState T u₀ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsnd := geoDState_snd_eq T finishA (u₀, genA₀) n
    simp only [geoDState_succ, geoDStep_def, zwGeoState_succ, zwGeoStep_def,
      zwDState_succ, zwDStep_def]
    rw [ih, hsnd]; cases finishA n <;> split_ifs <;> omega

/-- Parallel decomposition of instantaneous AoI: `Geo-D` AoI equals the pointwise minimum of the
standalone `ZW/Geo/1` and `ZW/D/1` AoI processes. -/
theorem geoDAoI_eq_min (T : ℕ) (finishA : ℕ → Bool) (u₀ genA₀ : ℤ) (n : ℕ) :
    geoDAoI T finishA (u₀, genA₀) n =
      min (zwGeoAoI finishA (u₀, genA₀) n) (zwDAoI T u₀ n) := by
  simp only [geoDAoI_def, zwGeoAoI_def, zwDAoI_def, geoDState_fst_eq_max]; omega

/-- Monotonicity of the latest received timestamp in `Geo-D`. -/
theorem geoDState_fst_mono (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    (geoDState T finishA st₀ n).1 ≤ (geoDState T finishA st₀ (n + 1)).1 := by
  simp only [geoDState_succ, geoDStep_def]; cases finishA n <;> split_ifs <;> omega

/-- Monotonicity of the latest received timestamp in `ZW/Geo/1`. -/
theorem zwGeoState_fst_mono (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    (zwGeoState finishA st₀ n).1 ≤ (zwGeoState finishA st₀ (n + 1)).1 := by
  simp only [zwGeoState_succ, zwGeoStep_def]; cases finishA n <;> omega

/-- Monotonicity of the latest received timestamp in `ZW/D/1`. -/
theorem zwDState_mono (T : ℕ) (u₀ : ℤ) (n : ℕ) :
    zwDState T u₀ n ≤ zwDState T u₀ (n + 1) := by
  simp only [zwDState_succ, zwDStep_def]; split_ifs <;> omega

/-- One-slot AoI evolution recursion for `Geo-D`, covering no completion, Sensor A completion,
Sensor B completion, and simultaneous completions. -/
theorem geoDAoI_succ_eq (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    geoDAoI T finishA st₀ (n + 1) =
      if finishA n then
        if (n + 1) % T = 0 then
          min (min ((n + 1 : ℤ) - (geoDState T finishA st₀ n).2 + 1) ((T : ℤ) + 1))
            (geoDAoI T finishA st₀ n + 1)
        else
          min ((n + 1 : ℤ) - (geoDState T finishA st₀ n).2 + 1)
            (geoDAoI T finishA st₀ n + 1)
      else
        if (n + 1) % T = 0 then
          min ((T : ℤ) + 1) (geoDAoI T finishA st₀ n + 1)
        else
          geoDAoI T finishA st₀ n + 1 := by
  simp only [geoDAoI_def, geoDState_succ, geoDStep_def]; cases finishA n <;> split_ifs <;> omega

/-- Instantaneous AoI grows by at most `1` per slot in `Geo-D`. -/
theorem geoDAoI_succ_le (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    geoDAoI T finishA st₀ (n + 1) ≤ geoDAoI T finishA st₀ n + 1 := by
  have h := geoDState_fst_mono T finishA st₀ n; simp only [geoDAoI_def]; omega

/-- A slot produces a valid update in `Geo-D` if and only if `Δ[n + 1] < Δ[n] + 1`. -/
theorem geoDIsValid_iff_lt (T : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (n : ℕ) :
    geoDIsValid T finishA st₀ n = true ↔
      geoDAoI T finishA st₀ (n + 1) < geoDAoI T finishA st₀ n + 1 := by
  simp only [geoDIsValid_iff, geoDAoI_def]; omega

/-- Upper bound on Sensor A's in-service timestamp in `Geo-D` under nonpositive initial state. -/
theorem geoDState_snd_le (T : ℕ) (finishA : ℕ → Bool) {st₀ : ℤ × ℤ}
    (h2 : st₀.2 ≤ 0) (n : ℕ) :
    (geoDState T finishA st₀ n).2 ≤ n := by
  induction n with
  | zero => simpa using h2
  | succ n ih =>
    simp only [geoDState_succ, geoDStep_snd]
    cases finishA n <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma geoDState_fst_succ_le {T n : ℕ} {finishA : ℕ → Bool} {st₀ : ℤ × ℤ}
    (h1 : (geoDState T finishA st₀ n).1 ≤ n) (h2 : (geoDState T finishA st₀ n).2 ≤ n) :
    (geoDState T finishA st₀ (n + 1)).1 ≤ n := by
  by_cases hmod : (n + 1) % T = 0 <;> simp only [geoDState_succ, geoDStep_def, hmod, ↓reduceIte]
  · have hT : 0 < T := by
      by_contra h0
      simp [Nat.eq_zero_of_not_pos h0] at hmod
    cases finishA n <;> simp only [Bool.false_eq_true, ↓reduceIte, max_le_iff] <;> omega
  · cases finishA n <;> simp only [Bool.false_eq_true, ↓reduceIte, max_le_iff] <;> omega

/-- Upper bound on the received timestamp in `Geo-D` under nonpositive initial state. -/
theorem geoDState_fst_le (T : ℕ) (finishA : ℕ → Bool) {st₀ : ℤ × ℤ}
    (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) (n : ℕ) :
    (geoDState T finishA st₀ n).1 ≤ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih => have := geoDState_fst_succ_le ih (geoDState_snd_le T finishA h2 n); omega

/-- Instantaneous AoI is at least `1` at every slot `n ≥ 0` under nonpositive initial state. -/
theorem one_le_geoDAoI (T : ℕ) (finishA : ℕ → Bool) {st₀ : ℤ × ℤ}
    (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) (n : ℕ) :
    1 ≤ geoDAoI T finishA st₀ n := by
  have := geoDState_fst_le T finishA h1 h2 n; simp only [geoDAoI_def]; omega

/-- Instantaneous AoI is at least `2` at every positive slot `n + 1` under nonpositive initial
state. -/
theorem two_le_geoDAoI_succ (T : ℕ) (finishA : ℕ → Bool) {st₀ : ℤ × ℤ}
    (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) (n : ℕ) :
    2 ≤ geoDAoI T finishA st₀ (n + 1) := by
  have := geoDState_fst_succ_le
    (geoDState_fst_le T finishA h1 h2 n) (geoDState_snd_le T finishA h2 n)
  simp only [geoDAoI_def]; omega

/-! ### 2. Exact Period-1 Coupling Theorem -/

/-- Extracts the `m`-th period block of length `T` from a slot completion process `finishA`. -/
def periodBlock (T : ℕ) (finishA : ℕ → Bool) (m : ℕ) : Fin T → Bool :=
  fun s ↦ finishA (m * T + s.1)

@[simp] lemma periodBlock_def (T : ℕ) (finishA : ℕ → Bool) (m : ℕ) (s : Fin T) :
    periodBlock T finishA m s = finishA (m * T + s.1) := rfl

/-- Concatenates two `T`-slot completion blocks `bPrev` and `bCur` into a schedule on `ℕ`. -/
def twoPeriodSeq (T : ℕ) (bPrev bCur : Fin T → Bool) (k : ℕ) : Bool :=
  if hk : k < T then bPrev ⟨k, hk⟩
  else if hk2 : k - T < T then bCur ⟨k - T, hk2⟩
  else false

lemma twoPeriodSeq_def (T : ℕ) (bPrev bCur : Fin T → Bool) (k : ℕ) :
    twoPeriodSeq T bPrev bCur k =
      if hk : k < T then bPrev ⟨k, hk⟩
      else if hk2 : k - T < T then bCur ⟨k - T, hk2⟩
      else false := rfl

@[simp] lemma twoPeriodSeq_fst {T : ℕ} (bPrev bCur : Fin T → Bool) {k : ℕ} (hk : k < T) :
    twoPeriodSeq T bPrev bCur k = bPrev ⟨k, hk⟩ := dite_eq_left hk

@[simp] lemma twoPeriodSeq_snd {T : ℕ} (bPrev bCur : Fin T → Bool) (s : Fin T) :
    twoPeriodSeq T bPrev bCur (T + s.1) = bCur s := by
  have h1 : ¬ (T + s.1 < T) := by omega
  have h2 : (T + s.1) - T < T := by omega
  rw [twoPeriodSeq_def, dite_eq_right h1, dite_eq_left h2]
  congr 1; ext; dsimp only; omega

/-- Canonical two-block trajectory `(Δ, isValid)` on period `1` (`T ≤ t < 2 * T`) obtained by
running `bPrev` from `(0, 0)` over `0 ≤ t < T` and then running `bCur` over `T ≤ t < 2 * T`. -/
def blockTrajectory (T : ℕ) (bPrev bCur : Fin T → Bool) : Fin T → ℤ × Bool :=
  fun s ↦
    (geoDAoI T (twoPeriodSeq T bPrev bCur) (0, 0) (T + s.1),
      geoDIsValid T (twoPeriodSeq T bPrev bCur) (0, 0) (T + s.1))

lemma blockTrajectory_def (T : ℕ) (bPrev bCur : Fin T → Bool) (s : Fin T) :
    blockTrajectory T bPrev bCur s =
      (geoDAoI T (twoPeriodSeq T bPrev bCur) (0, 0) (T + s.1),
        geoDIsValid T (twoPeriodSeq T bPrev bCur) (0, 0) (T + s.1)) := rfl

private def shiftState (c : ℤ) (st : ℤ × ℤ) : ℤ × ℤ := (st.1 + c, st.2 + c)

private lemma geoDStep_shift (T m k : ℕ) (st : ℤ × ℤ) (b : Bool) :
    geoDStep T (m * T + k) (shiftState (m * T : ℤ) st) b =
      shiftState (m * T : ℤ) (geoDStep T k st b) := by
  have hmod : (m * T + k + 1) % T = (k + 1) % T := by
    rw [add_assoc, Nat.mul_add_mod']
  simp only [geoDStep_def, shiftState, hmod]
  cases b <;> split_ifs <;> ext <;> simp <;> omega

private lemma geoDState_shift (T m : ℕ) (finishA : ℕ → Bool) (st₀ : ℤ × ℤ) (k : ℕ) :
    geoDState T finishA st₀ (m * T + k) =
      shiftState (m * T : ℤ)
        (geoDState T (fun j ↦ finishA (m * T + j))
          ((geoDState T finishA st₀ (m * T)).1 - (m * T : ℤ),
            (geoDState T finishA st₀ (m * T)).2 - (m * T : ℤ)) k) := by
  induction k with
  | zero => ext <;> simp [shiftState]
  | succ k ih => rw [← add_assoc, geoDState_succ, ih, geoDStep_shift, geoDState_succ]

private def BlockCouplingInv (stA stB : ℤ × ℤ) : Prop :=
  stA.1 ≤ stB.1 ∧ (stB.1 ≤ 0 ∨ stA.1 = stB.1) ∧
    ((stA.2 = stB.2 ∧ 0 ≤ stB.2) ∨ (stA.1 ≤ 0 ∧ stB.1 = 0 ∧ stA.2 ≤ 0 ∧ stB.2 = 0))

private def SameNonposSecond (stA stB : ℤ × ℤ) : Prop :=
  stA = stB ∨ (0 ≤ stA.1 ∧ stA.1 = stB.1 ∧ stA.2 ≤ 0 ∧ stB.2 ≤ 0)

private lemma blockCouplingInv_step {T k : ℕ} (hk : k < T) {stA stB : ℤ × ℤ}
    (h : BlockCouplingInv stA stB) (b : Bool) :
    BlockCouplingInv (geoDStep T k stA b) (geoDStep T k stB b) := by
  rcases h with ⟨h1, h2, h3⟩; simp only [geoDStep_def]
  have hkT : (k + 1 : ℤ) - T ≤ 0 := by omega
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · refine ⟨max_le_max_right _ h1, ?_, ?_⟩
      · rcases h2 with h2 | h2 <;> [exact Or.inl (max_le h2 hkT); exact Or.inr (by rw [h2])]
      · rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b, h3c, h3d⟩
        · exact Or.inl ⟨h3a, h3b⟩
        · exact Or.inr ⟨max_le h3a hkT,
            by rw [h3b]; exact max_eq_left hkT, h3c, h3d⟩
    · exact ⟨h1, h2, h3⟩
  · simp only [↓reduceIte]
    have hu1 : max stA.1 stA.2 ≤ max stB.1 stB.2 ∧
        (max stB.1 stB.2 ≤ 0 ∨ max stA.1 stA.2 = max stB.1 stB.2) := by
      rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b, h3c, h3d⟩
      · rw [h3a]
        rcases h2 with h2 | h2
        · rw [max_eq_right (le_trans h1 (le_trans h2 h3b)), max_eq_right (le_trans h2 h3b)]
          exact ⟨le_rfl, Or.inr rfl⟩
        · rw [h2]; exact ⟨le_rfl, Or.inr rfl⟩
      · rw [h3b, h3d, max_self]; exact ⟨max_le h3a h3c, Or.inl le_rfl⟩
    split_ifs
    · refine ⟨max_le_max_right _ hu1.1, ?_, Or.inl ⟨rfl, by omega⟩⟩
      rcases hu1.2 with h2' | h2' <;> [exact Or.inl (max_le h2' hkT); exact Or.inr (by rw [h2'])]
    · exact ⟨hu1.1, hu1.2, Or.inl ⟨rfl, by omega⟩⟩

private lemma sameNonposSecond_of_blockCouplingInv_T {T : ℕ} (hT : 0 < T)
    {fA fB : ℕ → Bool} (hf : ∀ k < T, fA k = fB k)
    {stA₀ : ℤ × ℤ} (hA1 : stA₀.1 ≤ 0) (hA2 : stA₀.2 ≤ 0) :
    SameNonposSecond (geoDState T fA stA₀ T) (geoDState T fB (0, 0) T) := by
  have hinv : ∀ k ≤ T, BlockCouplingInv (geoDState T fA stA₀ k) (geoDState T fB (0, 0) k) := by
    intro k hk; induction k with
    | zero => exact ⟨hA1, Or.inl le_rfl, Or.inr ⟨hA1, rfl, hA2, rfl⟩⟩
    | succ k ih =>
      rw [geoDState_succ, geoDState_succ, hf k (by omega)]
      exact blockCouplingInv_step (by omega) (ih (by omega)) (fB k)
  obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
  rcases hinv (m + 1) le_rfl with ⟨h1, h2, h3⟩
  have hnonnegA : 0 ≤ (geoDState (m + 1) fA stA₀ (m + 1)).1 := by
    simp only [geoDState_succ, geoDStep_def, Nat.mod_self (m + 1), ↓reduceIte]; omega
  have hfst : (geoDState (m + 1) fA stA₀ (m + 1)).1 =
      (geoDState (m + 1) fB (0, 0) (m + 1)).1 := by rcases h2 with h2 | h2 <;> omega
  rcases h3 with ⟨h3a, _⟩ | ⟨_, _, h3c, _⟩
  · exact Or.inl (Prod.ext hfst h3a)
  · exact Or.inr ⟨hnonnegA, hfst, h3c, by omega⟩

private lemma sameNonposSecond_step (T k : ℕ) {stA stB : ℤ × ℤ}
    (h : SameNonposSecond stA stB) (b : Bool) :
    SameNonposSecond (geoDStep T k stA b) (geoDStep T k stB b) := by
  rcases h with rfl | ⟨hu, hfst, hgA, hgB⟩
  · exact Or.inl rfl
  · rcases stA with ⟨uA, gA⟩; rcases stB with ⟨uB, gB⟩
    dsimp only at hu hfst hgA hgB; subst hfst; simp only [geoDStep_def]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> [exact Or.inr ⟨le_max_of_le_left hu, rfl, hgA, hgB⟩;
        exact Or.inr ⟨hu, rfl, hgA, hgB⟩]
    · simp only [↓reduceIte]
      rw [max_eq_left (le_trans hgA hu), max_eq_left (le_trans hgB hu)]; exact Or.inl rfl

private lemma sameNonposSecond_fst_eq {stA stB : ℤ × ℤ} (h : SameNonposSecond stA stB) :
    stA.1 = stB.1 := by rcases h with rfl | ⟨_, hfst, _, _⟩ <;> [rfl; exact hfst]

/-- Exact one-period Markovian coupling: for `T > 0` and nonpositive initial state `(u₀, genA₀)`,
the instantaneous AoI and valid-update indicator in period `m ≥ 1` depend only on the previous
period block `periodBlock T finishA (m - 1)` and current period block `periodBlock T finishA m`. -/
theorem geoD_period_coupling {T : ℕ} (hT : 0 < T) (finishA : ℕ → Bool)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) (s : Fin T) :
    (geoDAoI T finishA st₀ (m * T + s.1), geoDIsValid T finishA st₀ (m * T + s.1)) =
      blockTrajectory T (periodBlock T finishA (m - 1)) (periodBlock T finishA m) s := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  simp only [Nat.add_sub_cancel]
  let bPrev := periodBlock T finishA m'; let bCur := periodBlock T finishA (m' + 1)
  let seqB := twoPeriodSeq T bPrev bCur; let fA : ℕ → Bool := fun j ↦ finishA (m' * T + j)
  let stStart := geoDState T finishA st₀ (m' * T)
  let stA₀ : ℤ × ℤ := (stStart.1 - (m' * T : ℤ), stStart.2 - (m' * T : ℤ))
  have hA1 : stA₀.1 ≤ 0 := by
    have hle := geoDState_fst_le T finishA h1 h2 (m' * T)
    dsimp only [stA₀, stStart]; omega
  have hA2 : stA₀.2 ≤ 0 := by
    have hle := geoDState_snd_le T finishA h2 (m' * T)
    dsimp only [stA₀, stStart]; omega
  have hSameT : SameNonposSecond (geoDState T fA stA₀ T) (geoDState T seqB (0, 0) T) :=
    sameNonposSecond_of_blockCouplingInv_T hT
      (fun k hk ↦ by dsimp only [fA, seqB, bPrev]; rw [twoPeriodSeq_fst _ _ hk, periodBlock_def])
      hA1 hA2
  have hSameCur : ∀ j ≤ T,
      SameNonposSecond (geoDState T fA stA₀ (T + j)) (geoDState T seqB (0, 0) (T + j)) := by
    intro j hj; induction j with
    | zero => simpa using hSameT
    | succ j ih =>
      rw [← add_assoc, geoDState_succ, geoDState_succ]
      have hf : fA (T + j) = seqB (T + j) := by
        have hlt1 : ¬ (T + j < T) := by omega
        have hlt2 : (T + j) - T < T := by omega
        dsimp only [fA, seqB, bCur]
        rw [twoPeriodSeq_def, dite_eq_right hlt1, dite_eq_left hlt2, periodBlock_def]
        congr 1; dsimp only; rw [Nat.add_sub_cancel_left]; ring
      rw [hf]; exact sameNonposSecond_step T (T + j) (ih (by omega)) (seqB (T + j))
  have hfst0 : (geoDState T fA stA₀ (T + s.1)).1 =
      (geoDState T seqB (0, 0) (T + s.1)).1 := sameNonposSecond_fst_eq (hSameCur s.1 s.2.le)
  have hfst1 :
      (geoDState T fA stA₀ (T + s.1 + 1)).1 = (geoDState T seqB (0, 0) (T + s.1 + 1)).1 := by
    rw [add_assoc]; exact sameNonposSecond_fst_eq (hSameCur (s.1 + 1) s.2)
  have hst0 : (geoDState T finishA st₀ ((m' + 1) * T + s.1)).1 =
      (geoDState T seqB (0, 0) (T + s.1)).1 + (m' * T : ℤ) := by
    rw [show (m' + 1) * T + s.1 = m' * T + (T + s.1) by ring, geoDState_shift]
    dsimp only [shiftState]
    exact congrArg (· + (m' * T : ℤ)) hfst0
  have hst1 : (geoDState T finishA st₀ ((m' + 1) * T + s.1 + 1)).1 =
      (geoDState T seqB (0, 0) (T + s.1 + 1)).1 + (m' * T : ℤ) := by
    rw [show (m' + 1) * T + s.1 + 1 = m' * T + (T + s.1 + 1) by ring, geoDState_shift]
    dsimp only [shiftState]
    exact congrArg (· + (m' * T : ℤ)) hfst1
  ext
  · simp only [geoDAoI_def, blockTrajectory_def, hst0]; push_cast; ring
  · simp only [geoDIsValid_def, blockTrajectory_def, hst0, hst1]
    dsimp only [seqB, bPrev, bCur]; simp

/-- Period coupling projection for instantaneous AoI in period `m ≥ 1`. -/
theorem geoDAoI_period_coupling {T : ℕ} (hT : 0 < T) (finishA : ℕ → Bool)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) (s : Fin T) :
    geoDAoI T finishA st₀ (m * T + s.1) =
      (blockTrajectory T (periodBlock T finishA (m - 1)) (periodBlock T finishA m) s).1 :=
  congrArg Prod.fst (geoD_period_coupling hT finishA h1 h2 hm s)

/-- Period coupling projection for the valid-update indicator in period `m ≥ 1`. -/
theorem geoDIsValid_period_coupling {T : ℕ} (hT : 0 < T) (finishA : ℕ → Bool)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) (s : Fin T) :
    geoDIsValid T finishA st₀ (m * T + s.1) =
      (blockTrajectory T (periodBlock T finishA (m - 1)) (periodBlock T finishA m) s).2 :=
  congrArg Prod.snd (geoD_period_coupling hT finishA h1 h2 hm s)

/-! ### 3. Boundary Cases and Single-Queue Deterministic Identities -/

private lemma geoDState_T_one_of_pos (finishA : ℕ → Bool) {st₀ : ℤ × ℤ}
    (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {n : ℕ} (hn : 1 ≤ n) :
    (geoDState 1 finishA st₀ n).1 = (n : ℤ) - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  induction k with
  | zero =>
    simp only [zero_add, geoDState_succ, geoDState_zero, geoDStep_def, Nat.mod_one, ↓reduceIte]
    cases finishA 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  | succ k ih =>
    have hih : (geoDState 1 finishA st₀ (k + 1)).1 = ((k + 1 : ℕ) : ℤ) - 1 := ih (by omega)
    have hsnd := geoDState_snd_le 1 finishA h2 (k + 1)
    rw [geoDState_succ, geoDStep_def, hih]
    simp only [Nat.mod_one, ↓reduceIte]
    cases finishA (k + 1) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Boundary case `T = 1`: when Sensor B delivers in every slot, the instantaneous AoI is
identically `2` for every slot `n ≥ 1`. -/
theorem geoDAoI_T_one (finishA : ℕ → Bool) {st₀ : ℤ × ℤ}
    (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {n : ℕ} (hn : 1 ≤ n) :
    geoDAoI 1 finishA st₀ n = 2 := by
  rw [geoDAoI_def, geoDState_T_one_of_pos finishA h1 h2 hn]; omega

/-- Boundary case `T = 1`: every slot `n ≥ 1` produces a valid update. -/
theorem geoDIsValid_T_one (finishA : ℕ → Bool) {st₀ : ℤ × ℤ}
    (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {n : ℕ} (hn : 1 ≤ n) :
    geoDIsValid 1 finishA st₀ n = true := by
  rw [geoDIsValid_iff, geoDState_T_one_of_pos finishA h1 h2 hn,
    geoDState_T_one_of_pos finishA h1 h2 (by omega)]; omega

private lemma geoDState_all_true_of_two_le {T : ℕ} (hT : 0 < T) {finishA : ℕ → Bool}
    (hA : ∀ k, finishA k = true) {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0)
    {n : ℕ} (hn : 2 ≤ n) :
    geoDState T finishA st₀ n = ((n : ℤ) - 1, (n : ℤ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  induction k with
  | zero =>
    have hfst1 : (geoDState T finishA st₀ 1).1 ≤ 0 := by
      simpa using geoDState_fst_succ_le (T := T) (n := 0) (finishA := finishA) (st₀ := st₀)
        (by simpa using h1) (by simpa using h2)
    have hsnd1 : (geoDState T finishA st₀ 1).2 = 1 := by
      simp [geoDState_succ, geoDStep_snd, hA 0]
    rw [zero_add, geoDState_succ, geoDStep_def, hA 1, hsnd1]
    simp only [↓reduceIte]
    rw [max_eq_right (le_trans hfst1 (by omega))]
    have hTpos : (0 : ℤ) < T := Int.natCast_pos.mpr hT
    (split_ifs <;> ext <;> simp); omega
  | succ k ih =>
    have hih : geoDState T finishA st₀ (k + 2) = (((k + 2 : ℕ) : ℤ) - 1, ((k + 2 : ℕ) : ℤ)) :=
      ih (by omega)
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, geoDState_succ, hih, geoDStep_def, hA (k + 2)]
    simp only [↓reduceIte]
    have hTpos : (0 : ℤ) < T := Int.natCast_pos.mpr hT
    (split_ifs <;> ext <;> simp); omega

/-- Boundary case `p = 1`: when Sensor A completes an update in every slot (`finishA k = true`),
the instantaneous AoI equals `2` for all `n ≥ 2`. -/
theorem geoDAoI_all_true {T : ℕ} (hT : 0 < T) {finishA : ℕ → Bool}
    (hA : ∀ k, finishA k = true) {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0)
    {n : ℕ} (hn : 2 ≤ n) :
    geoDAoI T finishA st₀ n = 2 := by
  rw [geoDAoI_def, geoDState_all_true_of_two_le hT hA h1 h2 hn]; omega

/-- Boundary case `p = 1`: when Sensor A completes an update in every slot, every slot `n ≥ 2`
produces a valid update. -/
theorem geoDIsValid_all_true {T : ℕ} (hT : 0 < T) {finishA : ℕ → Bool}
    (hA : ∀ k, finishA k = true) {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0)
    {n : ℕ} (hn : 2 ≤ n) :
    geoDIsValid T finishA st₀ n = true := by
  rw [geoDIsValid_iff, geoDState_all_true_of_two_le hT hA h1 h2 hn,
    geoDState_all_true_of_two_le hT hA h1 h2 (by omega)]; omega

private lemma zwDState_lt_T {T : ℕ} (u₀ : ℤ) {k : ℕ} (hk : k < T) : zwDState T u₀ k = u₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmod : (k + 1) % T ≠ 0 := by rw [Nat.mod_eq_of_lt hk]; omega
    rw [zwDState_succ, zwDStep_of_mod_ne_zero hmod, ih (by omega)]

private lemma zwDState_ge_T {T : ℕ} (hT : 0 < T) {u₀ : ℤ} (hu : u₀ ≤ 0)
    {n : ℕ} (hn : T ≤ n) :
    zwDState T u₀ n = (((n / T : ℕ) - 1 : ℕ) * T : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = T + k := ⟨n - T, (Nat.add_sub_cancel' hn).symm⟩
  induction k with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
    rw [add_zero, zwDState_succ, zwDStep_of_mod_eq_zero (Nat.mod_self (m + 1)),
      zwDState_lt_T u₀ (Nat.lt_succ_self m), Nat.div_self hT]
    simpa using max_eq_right hu
  | succ k ih =>
    have hih : zwDState T u₀ (T + k) = (((T + k) / T - 1 : ℕ) : ℤ) * T := ih (by omega)
    rw [← add_assoc, zwDState_succ, hih]
    by_cases hmod : (T + k + 1) % T = 0
    · rw [zwDStep_of_mod_eq_zero hmod]
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hqpos : 1 ≤ q := by
        by_contra hq0
        have hqzero : q = 0 := by omega
        rw [hqzero, mul_zero] at hq
        omega
      have hq2 : 2 ≤ q := by
        by_contra hlt2
        have hq1 : q = 1 := by omega
        rw [hq1, mul_one] at hq
        omega
      have hqmul : T * q = (q - 1) * T + T := by
        calc T * q = q * T := mul_comm T q
          _ = ((q - 1) + 1) * T := by rw [Nat.sub_add_cancel hqpos]
          _ = (q - 1) * T + T := by ring
      have hdiv1 : (T + k) / T = q - 1 := by
        have hTk : T + k = (q - 1) * T + (T - 1) := by omega
        rw [hTk, mul_comm (q - 1) T, Nat.mul_add_div hT, Nat.div_eq_of_lt (by omega), add_zero]
      have hTk1 : ((T + k : ℕ) : ℤ) + 1 = ((T * q : ℕ) : ℤ) := by exact_mod_cast hq
      rw [hdiv1, hTk1]
      have hsub1 : ((q - 1 - 1 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
      have hsub2 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have hTpos : (0 : ℤ) < T := Int.natCast_pos.mpr hT
      have hle : ((q - 1 - 1 : ℕ) : ℤ) * (T : ℤ) ≤ (T * q : ℕ) - (T : ℤ) := by
        push_cast; rw [hsub1]; nlinarith
      rw [hq, Nat.mul_div_cancel_left q hT, max_eq_right hle]; push_cast; rw [hsub2]; ring
    · rw [zwDStep_of_mod_ne_zero hmod]
      have hdiv := Nat.div_add_mod (T + k) T
      have hlt : (T + k) % T + 1 < T := by
        have hlt0 := Nat.mod_lt (T + k) hT
        have hne : (T + k) % T + 1 ≠ T := fun heq ↦ hmod <| by
          have hmul1 : ((T + k) / T + 1) * T = T * ((T + k) / T) + T := by ring
          rw [show T + k + 1 = ((T + k) / T + 1) * T by omega, Nat.mul_mod_left]
        omega
      have hdiv_eq : (T + k + 1) / T = (T + k) / T := by
        rw [show T + k + 1 = T * ((T + k) / T) + ((T + k) % T + 1) by omega,
          Nat.mul_add_div hT, Nat.div_eq_of_lt hlt, add_zero]
      rw [hdiv_eq]

/-- Exact formula for the `ZW/D/1` instantaneous AoI at slot `s` of period `m ≥ 1`. -/
theorem zwDAoI_period_eq {T : ℕ} (hT : 0 < T) {u₀ : ℤ} (hu : u₀ ≤ 0)
    {m : ℕ} (hm : 1 ≤ m) (s : Fin T) :
    zwDAoI T u₀ (m * T + s.1) = (T : ℤ) + s.1 + 1 := by
  have hge : T ≤ m * T + s.1 := by nlinarith
  rw [zwDAoI_def, zwDState_ge_T hT hu hge, mul_comm m T, Nat.mul_add_div hT,
    Nat.div_eq_of_lt s.2, add_zero]
  have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  push_cast; rw [hsub]; ring

/-- Boundary case `p = 0` (`ZW/D/1` baseline): in every period `m ≥ 1`, the period-averaged AoI
equals `(3 * T + 1) / 2`. -/
theorem zwDAoI_period_sum {T : ℕ} (hT : 0 < T) {u₀ : ℤ} (hu : u₀ ≤ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    (∑ s : Fin T, (zwDAoI T u₀ (m * T + s.1) : ℝ)) / T = (3 * (T : ℝ) + 1) / 2 := by
  have hsum : ∑ s : Fin T, (zwDAoI T u₀ (m * T + s.1) : ℝ) =
       ∑ s ∈ Finset.range T, ((T : ℝ) + 1 + (s : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [zwDAoI_period_eq hT hu hm s]; push_cast; ring
  have hid : (∑ s ∈ Finset.range T, (s : ℝ)) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
    have hnat : (2 * ∑ s ∈ Finset.range T, s : ℕ) = T * (T - 1) := by
      rw [mul_comm, Finset.sum_range_id_mul_two]
    have h2 : (2 : ℝ) * ∑ s ∈ Finset.range T, (s : ℝ) = (T : ℝ) * ((T : ℝ) - 1) := by
      exact_mod_cast (by simpa [Nat.cast_sub hT] using congrArg (Nat.cast : ℕ → ℝ) hnat)
    linarith
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hid]
  field_simp; ring

/-- In every period `m ≥ 1`, `ZW/D/1` produces a valid update exclusively at `s = T - 1`. -/
theorem zwDIsValid_period {T : ℕ} (hT : 0 < T) {u₀ : ℤ} (hu : u₀ ≤ 0)
    {m : ℕ} (hm : 1 ≤ m) (s : Fin T) :
    zwDIsValid T u₀ (m * T + s.1) = decide (s.1 + 1 = T) := by
  have hge1 : T ≤ m * T + s.1 := by nlinarith
  have hge2 : T ≤ m * T + s.1 + 1 := by nlinarith
  rw [zwDIsValid_def, zwDState_ge_T hT hu hge1, zwDState_ge_T hT hu hge2,
    mul_comm m T, Nat.mul_add_div hT, Nat.div_eq_of_lt s.2, add_zero]
  by_cases hs : s.1 + 1 = T
  · have hmul : T * m + s.1 + 1 = T * (m + 1) + 0 := by rw [mul_add, mul_one]; omega
    rw [hmul, Nat.mul_add_div hT, Nat.div_eq_of_lt hT, add_zero]
    simp only [hs, decide_true, decide_eq_true_eq, Nat.add_sub_cancel]
    have hsub1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [hsub1]
    have hTpos : (0 : ℤ) < T := Int.natCast_pos.mpr hT; nlinarith
  · rw [show T * m + s.1 + 1 = T * m + (s.1 + 1) by omega, Nat.mul_add_div hT,
      Nat.div_eq_of_lt (by omega : s.1 + 1 < T), add_zero]
    simp [hs]

private lemma sum_fin_eq_last_ite {T : ℕ} (hT : 0 < T) (c : ℝ) :
    (∑ s : Fin T, if s.1 + 1 = T then c else 0) = c := by
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
  have h1 : (∑ s : Fin T, if s.1 + 1 = T then c else 0) =
      ∑ s : Fin T, if s = last then c else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have heq : (s.1 + 1 = T) ↔ s = last := by rw [Fin.ext_iff]; dsimp only [last]; omega
    by_cases h : s.1 + 1 = T
    · rw [ite_eq_left h, ite_eq_left (heq.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt heq.mpr h)]
  rw [h1, Finset.sum_ite_eq' Finset.univ last]; simp

/-- In every period `m ≥ 1`, `ZW/D/1` has exactly `1` valid update. -/
theorem zwD_period_valid_count {T : ℕ} (hT : 0 < T) {u₀ : ℤ} (hu : u₀ ≤ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    (∑ s : Fin T, if zwDIsValid T u₀ (m * T + s.1) then (1 : ℝ) else 0) = 1 := by
  have h1 : (∑ s : Fin T, if zwDIsValid T u₀ (m * T + s.1) then (1 : ℝ) else 0) =
      ∑ s : Fin T, if s.1 + 1 = T then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [zwDIsValid_period hT hu hm s]; by_cases h : s.1 + 1 = T <;> simp [h]
  rw [h1, sum_fin_eq_last_ite hT 1]

/-- In every period `m ≥ 1`, the unique `ZW/D/1` peak AoI equals `2 * T`. -/
theorem zwDPeak_period_eq {T : ℕ} (hT : 0 < T) {u₀ : ℤ} (hu : u₀ ≤ 0)
    {m : ℕ} (hm : 1 ≤ m) (s : Fin T) :
    zwDPeak T u₀ (m * T + s.1) = if s.1 + 1 = T then 2 * (T : ℤ) else 0 := by
  rw [zwDPeak_def, zwDIsValid_period hT hu hm s, zwDAoI_period_eq hT hu hm s]
  by_cases hs : s.1 + 1 = T
  · simp only [hs, decide_true, ↓reduceIte]
    have hs1 : (s.1 : ℤ) + 1 = (T : ℤ) := by exact_mod_cast hs
    omega
  · simp [hs]

/-- Sum of `ZW/D/1` peak AoI values over one period `m ≥ 1` equals `2 * T`. -/
theorem zwDPeak_period_sum {T : ℕ} (hT : 0 < T) {u₀ : ℤ} (hu : u₀ ≤ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    (∑ s : Fin T, (zwDPeak T u₀ (m * T + s.1) : ℝ)) = 2 * (T : ℝ) := by
  have h1 : (∑ s : Fin T, (zwDPeak T u₀ (m * T + s.1) : ℝ)) =
      ∑ s : Fin T, if s.1 + 1 = T then 2 * (T : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [zwDPeak_period_eq hT hu hm s]; by_cases h : s.1 + 1 = T <;> simp [h]
  rw [h1, sum_fin_eq_last_ite hT (2 * (T : ℝ))]

/-- When Sensor A never completes (`p = 0`), `Geo-D` coincides pathwise with `ZW/D/1`. -/
theorem geoDAoI_all_false (T : ℕ) (st₀ : ℤ × ℤ) (n : ℕ) :
    geoDAoI T (fun _ ↦ false) st₀ n = zwDAoI T st₀.1 n := by
  have hst : ∀ k, (geoDState T (fun _ ↦ false) st₀ k).1 = zwDState T st₀.1 k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [geoDState_succ, geoDStep_def, Bool.false_eq_true, ↓reduceIte,
        zwDState_succ, zwDStep_def, ih]
  simp only [geoDAoI_def, zwDAoI_def, hst]

end Papers.arxiv_2412_08277
