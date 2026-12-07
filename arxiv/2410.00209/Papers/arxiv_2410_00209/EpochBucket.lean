module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2410_00209.StaticDict
public import Papers.arxiv_2410_00209.BucketSweep

import Mathlib.Tactic.Ring
import Papers.arxiv_2410_00209.BucketSweepAux

/-!
# Bitmask-Encoded Persistent Epoch Buckets

This module implements `EpochBucket`, the persistent leaf bucket representation used by
`PersistentPred`. Each epoch bucket stores a sorted array `keys` of at most `5 * w` keys and
an ascending-step array `snaps` of at most `w` bitmask snapshots `(step, mask)` with
`mask < 2 ^ keys.size ≤ 2 ^ (5 * w)` (fitting in `5` `w`-bit machine words).

Using binary search over `snaps`, `keys`, and bit positions via `lowerBoundTime`, both
`EpochBucket.pred` and `EpochBucket.maxKey` run in `O(log w)` worst-case time while storing
`keys.size + 6 * snaps.size ≤ 11 * w` words per epoch.

## Main definitions

* `Papers.arxiv_2410_00209.EpochBucket.encodeMask`: little-endian bitmask encoding of an active
  key subset with respect to a sorted key universe.
* `Papers.arxiv_2410_00209.EpochBucket`: persistent bitmask-encoded bucket.
* `Papers.arxiv_2410_00209.EpochBucket.build`: constructs an `EpochBucket` from a
  `BucketSweep.EpochLog`.
* `Papers.arxiv_2410_00209.EpochBucket.pred`: `O(log w)` predecessor query at `(step, b)`.
* `Papers.arxiv_2410_00209.EpochBucket.maxKey`: `O(log w)` maximum active key query at `step`.

## Main results

* `Papers.arxiv_2410_00209.EpochBucket.wordSpace_build_le`: `≤ 11 * w` words per valid epoch.
* `Papers.arxiv_2410_00209.EpochBucket.mask_lt_pow_five_w`: every stored mask is `< 2 ^ (5 * w)`.
* `Papers.arxiv_2410_00209.EpochBucket.pred_time_le`: `O(log w)` worst-case time bound.
* `Papers.arxiv_2410_00209.EpochBucket.maxKey_time_le`: `O(log w)` worst-case time bound.
* `Papers.arxiv_2410_00209.EpochBucket.pred_build_spec`: exact predecessor correctness.
* `Papers.arxiv_2410_00209.EpochBucket.maxKey_build_spec`: exact maximum-key correctness.
-/

public section

namespace Papers.arxiv_2410_00209

open Cslib.Algorithms.Lean
open BucketSweep

/-- Persistent bitmask-encoded epoch bucket: sorted `keys` (`≤ 5 * w`) and ascending-step
snapshots `(step, mask)` (`≤ w`) where bit `j` of `mask` indicates whether `keys[j]` is active. -/
structure EpochBucket where
  /-- Sorted array of keys belonging to this epoch. -/
  keys : Array ℕ
  /-- Ascending-step `(step, bitmask)` snapshots for this epoch. -/
  snaps : Array (ℕ × ℕ)

namespace EpochBucket

/-- Little-endian bitmask of `active` relative to `keys`: bit `j` is `1` iff `keys[j] ∈ active`. -/
@[expose] def encodeMask (active : List ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: rest => (if k ∈ active then 1 else 0) + 2 * encodeMask active rest

theorem encodeMask_lt (active keys : List ℕ) : encodeMask active keys < 2 ^ keys.length := by
  induction keys with
  | nil => simp [encodeMask]
  | cons k rest ih =>
    simp only [encodeMask, List.length_cons, pow_succ]
    split_ifs <;> omega

theorem encodeMask_eq_zero_iff (active keys : List ℕ) :
    encodeMask active keys = 0 ↔ ∀ x ∈ keys, x ∉ active := by
  induction keys with
  | nil => simp [encodeMask]
  | cons k rest ih =>
    simp only [encodeMask, List.mem_cons, forall_eq_or_imp]
    split_ifs with hk
    · constructor
      · intro h; omega
      · intro h; exact absurd hk h.1
    · constructor
      · intro h; exact ⟨hk, ih.mp (by omega)⟩
      · intro h; rw [ih.mpr h.2]

theorem encodeMask_div_pow_two (active keys : List ℕ) (m : ℕ) :
    encodeMask active keys / 2 ^ m = encodeMask active (keys.drop m) := by
  induction m generalizing keys with
  | zero => simp
  | succ m ih =>
    cases keys with
    | nil => simp [encodeMask]
    | cons k rest =>
      simp only [encodeMask, pow_succ', List.drop_succ_cons]
      rw [← Nat.div_div_eq_div_mul]
      have hdiv2 : ((if k ∈ active then 1 else 0) + 2 * encodeMask active rest) / 2 =
          encodeMask active rest := by
        split_ifs <;> omega
      rw [hdiv2, ih rest]

theorem encodeMask_mod_pow_two (active keys : List ℕ) (len : ℕ) :
    encodeMask active keys % 2 ^ len = encodeMask active (keys.take len) := by
  induction len generalizing keys with
  | zero => simp [encodeMask, Nat.mod_one]
  | succ len ih =>
    cases keys with
    | nil => simp [encodeMask]
    | cons k rest =>
      simp only [encodeMask, pow_succ', List.take_succ_cons]
      have hmod : ((if k ∈ active then 1 else 0) + 2 * encodeMask active rest) % (2 * 2 ^ len) =
          (if k ∈ active then 1 else 0) + 2 * (encodeMask active rest % 2 ^ len) := by
        have hlt : encodeMask active rest % 2 ^ len < 2 ^ len :=
          Nat.mod_lt _ (Nat.pow_pos (by omega))
        have hdiv := Nat.div_add_mod (encodeMask active rest) (2 ^ len)
        set q := encodeMask active rest / 2 ^ len
        set r := encodeMask active rest % 2 ^ len
        have hrew : (if k ∈ active then 1 else 0) + 2 * encodeMask active rest =
            (2 * 2 ^ len) * q + ((if k ∈ active then 1 else 0) + 2 * r) := by
          have : 2 * encodeMask active rest = (2 * 2 ^ len) * q + 2 * r := by
            calc 2 * encodeMask active rest = 2 * (2 ^ len * q + r) := by rw [hdiv]
              _ = (2 * 2 ^ len) * q + 2 * r := by ring
          omega
        rw [hrew, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by split_ifs <;> omega)
      rw [hmod, ih rest]

/-- Build an `EpochBucket` from a sweep `EpochLog`, reversing `snaps` so steps are ascending. -/
@[expose] def build (el : EpochLog) : EpochBucket :=
  { keys := el.keys.toArray
    snaps := (el.snaps.reverse.map fun p => (p.1, encodeMask p.2 el.keys)).toArray }

@[simp] theorem keys_build (el : EpochLog) : (build el).keys = el.keys.toArray := rfl

@[simp] theorem snaps_build (el : EpochLog) :
    (build el).snaps =
      (el.snaps.reverse.map fun p => (p.1, encodeMask p.2 el.keys)).toArray := rfl

/-- Word-space charge of an `EpochBucket`: `1` word per key plus `6` words (`step` + `5`-word
bitmask) per snapshot. -/
@[expose] def wordSpace (eb : EpochBucket) : ℕ :=
  eb.keys.size + 6 * eb.snaps.size

theorem wordSpace_build_eq (el : EpochLog) :
    (build el).wordSpace = el.keys.length + 6 * el.snaps.length := by
  rcases el with ⟨keys, snaps⟩
  simp [wordSpace, build]

theorem wordSpace_build_le {w : ℕ} {el : EpochLog}
    (hk : el.keys.length ≤ 5 * w) (hs : el.snaps.length ≤ w) :
    (build el).wordSpace ≤ 11 * w := by
  simp only [wordSpace, build, List.size_toArray, List.length_map, List.length_reverse]
  omega

theorem mask_lt_pow_five_w {w : ℕ} {el : EpochLog} (hk : el.keys.length ≤ 5 * w) :
    ∀ p ∈ (build el).snaps.toList, p.2 < 2 ^ (5 * w) := by
  intro p hp
  simp only [build, List.toList_toArray, List.mem_map, List.mem_reverse] at hp
  obtain ⟨q, _, rfl⟩ := hp
  exact lt_of_lt_of_le (encodeMask_lt q.2 el.keys) (Nat.pow_le_pow_right (by omega) hk)

/-- Find the largest bit index `j < len` with bit `j` of `mask` set, in `O(log len)` time. -/
@[expose] def predBitIdx (mask len : ℕ) : TimeM ℕ (Option ℕ) := do
  let masked := mask % 2 ^ len
  let r ← lowerBoundTime (fun m => ⟨decide (0 < masked / 2 ^ m), 1⟩) 0 len
  if r = 0 then ⟨none, 1⟩ else ⟨some (r - 1), 1⟩

/-- Lookup the bitmask of the latest snapshot at or before `step` in ascending `snaps`. -/
@[expose] def lookupMask (snaps : Array (ℕ × ℕ)) (step : ℕ) : TimeM ℕ (Option ℕ) := do
  let r ← lowerBoundTime
    (fun i => if hi : i < snaps.size then ⟨decide ((snaps[i]'hi).1 ≤ step), 1⟩ else ⟨false, 1⟩)
    0 snaps.size
  if hr : 0 < r ∧ r - 1 < snaps.size then
    ⟨some (snaps[r - 1]'(hr.2)).2, 1⟩
  else
    ⟨none, 1⟩

/-- `O(log w)` predecessor query in an `EpochBucket` at `(step, b)`. -/
@[expose] def pred (eb : EpochBucket) (step b : ℕ) : TimeM ℕ (Option ℕ) := do
  match ← lookupMask eb.snaps step with
  | none => ⟨none, 1⟩
  | some mask =>
    let idx ← lowerBoundTime
      (fun i => if hi : i < eb.keys.size then ⟨decide (eb.keys[i]'hi ≤ b), 1⟩ else ⟨false, 1⟩)
      0 eb.keys.size
    match ← predBitIdx mask idx with
    | none => ⟨none, 1⟩
    | some j =>
      if hj : j < eb.keys.size then ⟨some (eb.keys[j]'hj), 1⟩ else ⟨none, 1⟩

/-- `O(log w)` maximum active key query in an `EpochBucket` at `step`. -/
@[expose] def maxKey (eb : EpochBucket) (step : ℕ) : TimeM ℕ (Option ℕ) := do
  match ← lookupMask eb.snaps step with
  | none => ⟨none, 1⟩
  | some mask =>
    match ← predBitIdx mask eb.keys.size with
    | none => ⟨none, 1⟩
    | some j =>
      if hj : j < eb.keys.size then ⟨some (eb.keys[j]'hj), 1⟩ else ⟨none, 1⟩

/-! ## Worst-Case Time Bounds (`O(log w)`) -/

private theorem predBitIdx_time_le (mask len : ℕ) :
    (predBitIdx mask len).time ≤ 2 * Nat.log 2 len + 4 := by
  unfold predBitIdx
  simp only [TimeM.time_bind]
  have hlb := lowerBoundTime_time_le (fun m => ⟨decide (0 < mask % 2 ^ len / 2 ^ m), 1⟩)
    (lo := 0) (hi := len) (c := 1) (fun _ _ _ => le_rfl)
  simp only [Nat.sub_zero, one_mul] at hlb
  split_ifs at hlb <;> split_ifs <;> (change _ + 1 ≤ _; omega)

private theorem lookupMask_time_le (snaps : Array (ℕ × ℕ)) (step : ℕ) :
    (lookupMask snaps step).time ≤ 2 * Nat.log 2 snaps.size + 4 := by
  unfold lookupMask
  simp only [TimeM.time_bind]
  have hlb := lowerBoundTime_time_le
    (fun i => if hi : i < snaps.size then ⟨decide ((snaps[i]'hi).1 ≤ step), 1⟩ else ⟨false, 1⟩)
    (lo := 0) (hi := snaps.size) (c := 1) (fun i _ _ => by split_ifs; exact le_rfl)
  simp only [Nat.sub_zero, one_mul] at hlb
  split_ifs at hlb <;> split_ifs <;> (change _ + 1 ≤ _; omega)

private theorem log_five_w_le {w n : ℕ} (hw : 1 ≤ w) (hn : n ≤ 5 * w) :
    Nat.log 2 n ≤ Nat.log 2 w + 3 := by
  calc Nat.log 2 n ≤ Nat.log 2 (8 * w) := Nat.log_mono_right (by omega)
    _ = Nat.log 2 (w * 2 * 2 * 2) := by ring_nf
    _ = Nat.log 2 w + 3 := by
      rw [Nat.log_mul_base (by omega) (by omega), Nat.log_mul_base (by omega) (by omega),
        Nat.log_mul_base (by omega) (by omega)]

private theorem lowerBound_le_hi (f : ℕ → Bool) (lo hi : ℕ) (hle : lo ≤ hi) :
    lowerBound f lo hi ≤ hi := by
  fun_induction lowerBound f lo hi with
  | case1 lo hi hlt _ ih => exact ih (by omega)
  | case2 lo hi hlt _ ih => exact le_trans (ih (by omega)) (by omega)
  | case3 lo hi hge => omega

theorem pred_time_le {w : ℕ} (hw : 1 ≤ w) {eb : EpochBucket}
    (hk : eb.keys.size ≤ 5 * w) (hs : eb.snaps.size ≤ w) (step b : ℕ) :
    (eb.pred step b).time ≤ 6 * Nat.log 2 w + 26 := by
  unfold pred
  simp only [TimeM.time_bind]
  have hlm := lookupMask_time_le eb.snaps step
  have hlog_s : Nat.log 2 eb.snaps.size ≤ Nat.log 2 w := Nat.log_mono_right hs
  have hlog_k : Nat.log 2 eb.keys.size ≤ Nat.log 2 w + 3 := log_five_w_le hw hk
  cases (lookupMask eb.snaps step).ret with
  | none => change _ + 1 ≤ _; omega
  | some mask =>
    dsimp only
    simp only [TimeM.time_bind]
    set fK : ℕ → TimeM ℕ Bool :=
      fun i => if hi : i < eb.keys.size then ⟨decide (eb.keys[i]'hi ≤ b), 1⟩ else ⟨false, 1⟩
    have hlb := lowerBoundTime_time_le fK (lo := 0) (hi := eb.keys.size) (c := 1)
      (fun i _ _ => by dsimp only [fK]; split_ifs; exact le_rfl)
    simp only [Nat.sub_zero, one_mul] at hlb
    have hlb' : (lowerBoundTime fK 0 eb.keys.size).time ≤ Nat.log 2 eb.keys.size + 1 := by
      split_ifs at hlb <;> omega
    set idx := (lowerBoundTime fK 0 eb.keys.size).ret
    have hidx_le : idx ≤ eb.keys.size := by
      change (lowerBoundTime fK 0 eb.keys.size).ret ≤ eb.keys.size
      rw [lowerBoundTime_ret]
      exact lowerBound_le_hi (fun i => (fK i).ret) 0 eb.keys.size (Nat.zero_le _)
    have hpb := predBitIdx_time_le mask idx
    have hlog_i : Nat.log 2 idx ≤ Nat.log 2 w + 3 :=
      le_trans (Nat.log_mono_right hidx_le) hlog_k
    cases (predBitIdx mask idx).ret with
    | none => change _ + (_ + (_ + 1)) ≤ _; omega
    | some j =>
      dsimp only
      split_ifs <;> (change _ + (_ + (_ + 1)) ≤ _; omega)

theorem maxKey_time_le {w : ℕ} (hw : 1 ≤ w) {eb : EpochBucket}
    (hk : eb.keys.size ≤ 5 * w) (hs : eb.snaps.size ≤ w) (step : ℕ) :
    (eb.maxKey step).time ≤ 4 * Nat.log 2 w + 16 := by
  unfold maxKey
  simp only [TimeM.time_bind]
  have hlm := lookupMask_time_le eb.snaps step
  have hlog_s : Nat.log 2 eb.snaps.size ≤ Nat.log 2 w := Nat.log_mono_right hs
  have hlog_k : Nat.log 2 eb.keys.size ≤ Nat.log 2 w + 3 := log_five_w_le hw hk
  cases (lookupMask eb.snaps step).ret with
  | none => change _ + 1 ≤ _; omega
  | some mask =>
    dsimp only
    simp only [TimeM.time_bind]
    have hpb := predBitIdx_time_le mask eb.keys.size
    cases (predBitIdx mask eb.keys.size).ret with
    | none => change _ + (_ + 1) ≤ _; omega
    | some j =>
      dsimp only
      split_ifs <;> (change _ + (_ + 1) ≤ _; omega)

/-! ## Exactness Proofs -/

private theorem histLatest_all_spec {α : Type} {l : List (ℕ × α)}
    (hdesc : (l.map Prod.fst).Pairwise (· > ·)) (t : ℕ) :
    (∀ p, histLatest l t = some p ↔
      ∃ q ∈ l, q.1 ≤ t ∧ q.2 = p ∧ ∀ r ∈ l, r.1 ≤ t → r.1 ≤ q.1) ∧
    (histLatest l t = none ↔ ∀ q ∈ l, t < q.1) := by
  induction l with
  | nil => simp [histLatest]
  | cons a rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hdesc
    obtain ⟨ih_some, ih_none⟩ := ih hdesc.2
    have ha_gt : ∀ r ∈ rest, r.1 < a.1 := fun r hr =>
      hdesc.1 r.1 (List.mem_map_of_mem hr)
    by_cases hat : a.1 ≤ t
    · have hhl : histLatest (a :: rest) t = some a.2 := histLatest_cons_of_le hat
      refine ⟨fun p => ?_, ?_⟩
      · rw [hhl]
        constructor
        · intro hp
          obtain rfl := Option.some.inj hp
          refine ⟨a, List.mem_cons_self, hat, rfl, fun r hr _ => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hrest
          · exact le_rfl
          · exact le_of_lt (ha_gt r hrest)
        · rintro ⟨q, hq, _, rfl, hmax⟩
          rcases List.mem_cons.mp hq with rfl | hrest
          · rfl
          · have := hmax a List.mem_cons_self hat
            have := ha_gt q hrest
            omega
      · rw [hhl]
        simp only [reduceCtorEq, false_iff, not_forall, not_lt]
        exact ⟨a, List.mem_cons_self, hat⟩
    · have hgt : t < a.1 := by omega
      have hhl : histLatest (a :: rest) t = histLatest rest t := histLatest_cons_of_gt hgt
      refine ⟨fun p => ?_, ?_⟩
      · rw [hhl, ih_some p]
        constructor
        · rintro ⟨q, hq, hqt, rfl, hmax⟩
          refine ⟨q, List.mem_cons_of_mem _ hq, hqt, rfl, fun r hr hrt => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hrest
          · omega
          · exact hmax r hrest hrt
        · rintro ⟨q, hq, hqt, rfl, hmax⟩
          rcases List.mem_cons.mp hq with rfl | hrest
          · omega
          · exact ⟨q, hrest, hqt, rfl, fun r hr hrt => hmax r (List.mem_cons_of_mem _ hr) hrt⟩
      · rw [hhl, ih_none]
        simp only [List.mem_cons, forall_eq_or_imp, hgt, true_and]

private theorem histLatest_reverse_spec {α : Type} {l : List (ℕ × α)}
    (hdesc : (l.map Prod.fst).Pairwise (· > ·)) (t : ℕ) :
    let rev := l.reverse
    (∀ p, histLatest l t = some p ↔
      ∃ (i : ℕ) (hi : i < rev.length), (rev[i]'hi).1 ≤ t ∧ (rev[i]'hi).2 = p ∧
        ∀ (j : ℕ) (hj : j < rev.length), (rev[j]'hj).1 ≤ t → j ≤ i) ∧
    (histLatest l t = none ↔ ∀ q ∈ rev, t < q.1) := by
  have hspec_all := histLatest_all_spec hdesc t
  have hasc : (l.reverse.map Prod.fst).Pairwise (· < ·) := by
    rw [List.map_reverse, List.pairwise_reverse]
    simpa [gt_iff_lt] using hdesc
  have hrev_mono : ∀ {i j : ℕ} (hi : i < l.reverse.length) (hj : j < l.reverse.length),
      i < j → (l.reverse[i]'hi).1 < (l.reverse[j]'hj).1 := by
    intro i j hi hj hij
    have h := List.pairwise_iff_getElem.mp hasc i j (by simpa using hi) (by simpa using hj) hij
    simpa only [List.getElem_map] using h
  have hmem_l : ∀ x, x ∈ l ↔ x ∈ l.reverse := fun x => List.mem_reverse.symm
  refine ⟨fun p => ?_, ?_⟩
  · rw [hspec_all.1 p]
    constructor
    · rintro ⟨q, hq, hqt, rfl, hmax⟩
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hmem_l q).mp hq)
      refine ⟨i, hi, by rwa [hget], by rw [hget], fun j hj hjt => ?_⟩
      by_contra hlt
      have hij : i < j := by omega
      have h1 := hrev_mono hi hj hij
      have h2 := hmax (l.reverse[j]'hj) ((hmem_l _).mpr (List.getElem_mem hj)) hjt
      rw [hget] at h1
      omega
    · rintro ⟨i, hi, hit, rfl, hmax⟩
      refine ⟨l.reverse[i]'hi, (hmem_l _).mpr (List.getElem_mem hi), hit, rfl, fun r hr hrt => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem_l r).mp hr)
      have hji : j ≤ i := hmax j hj hrt
      rcases eq_or_lt_of_le hji with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hrev_mono hj hi hlt)
  · rw [hspec_all.2]
    exact ⟨fun h q hq => h q ((hmem_l q).mpr hq), fun h q hq => h q ((hmem_l q).mp hq)⟩

private theorem lookupMask_build_eq {el : EpochLog}
    (hdesc : (el.snaps.map Prod.fst).Pairwise (· > ·)) (step : ℕ) :
    (lookupMask (build el).snaps step).ret =
      (histLatest el.snaps step).map (fun act => encodeMask act el.keys) := by
  set rev := el.snaps.reverse
  have hasc : (rev.map Prod.fst).Pairwise (· < ·) := by
    dsimp only [rev]
    rw [List.map_reverse, List.pairwise_reverse]
    simpa [gt_iff_lt] using hdesc
  have hrev_mono : ∀ {i j : ℕ} (hi : i < rev.length) (hj : j < rev.length),
      i < j → (rev[i]'hi).1 < (rev[j]'hj).1 := by
    intro i j hi hj hij
    have h := List.pairwise_iff_getElem.mp hasc i j (by simpa using hi) (by simpa using hj) hij
    simpa only [List.getElem_map] using h
  set snaps := (build el).snaps
  have hsz : snaps.size = rev.length := by simp [snaps, rev]
  have hget : ∀ (i : ℕ) (hi : i < snaps.size),
      snaps[i]'hi = ((rev[i]'(by omega)).1, encodeMask (rev[i]'(by omega)).2 el.keys) := by
    intro i hi
    simp [snaps, rev]
  unfold lookupMask
  simp only [TimeM.ret_bind]
  set f : ℕ → Bool :=
    fun i => if hi : i < snaps.size then decide ((snaps[i]'hi).1 ≤ step) else false
  have hf_eq : (lowerBoundTime
      (fun i => if hi : i < snaps.size then ⟨decide ((snaps[i]'hi).1 ≤ step), 1⟩ else ⟨false, 1⟩)
      0 snaps.size).ret = lowerBound f 0 snaps.size := by
    rw [lowerBoundTime_ret]
    congr 1; funext i; dsimp only [f]; split_ifs <;> rfl
  rw [hf_eq]
  have hanti : ∀ m m', 0 ≤ m → m ≤ m' → m' < snaps.size → f m' = true → f m = true := by
    intro m m' _ hmm' hm' hfm'
    have hm : m < snaps.size := by omega
    simp only [f, hm, hm', ↓reduceDIte, decide_eq_true_eq, hget m hm, hget m' hm'] at hfm' ⊢
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact hfm'
    · exact le_trans (le_of_lt (hrev_mono (by omega) (by omega) hlt)) hfm'
  have hspec := lowerBound_spec f hanti
  set r := lowerBound f 0 snaps.size
  have hr_le : r ≤ snaps.size := by simpa using hspec.2.1
  have hsz_rev : snaps.size = el.snaps.reverse.length := hsz
  have hr_lt : ∀ (i : ℕ) (hi : i < r), (rev[i]'(by omega)).1 ≤ step := fun i hi => by
    have h1 := hspec.2.2.1 i (Nat.zero_le i) hi
    simp only [f, show i < snaps.size by omega, ↓reduceDIte, decide_eq_true_eq,
      hget i (by omega)] at h1
    exact h1
  have hr_ge : ∀ (i : ℕ) (hi : i < snaps.size), r ≤ i → step < (rev[i]'(by omega)).1 := by
    intro i hi hge
    have h1 := hspec.2.2.2 i hge hi
    simp only [f, hi, ↓reduceDIte, decide_eq_false_iff_not, not_le, hget i hi] at h1
    exact h1
  obtain ⟨hhl_some, hhl_none⟩ := histLatest_reverse_spec hdesc step
  by_cases hr0 : r = 0
  · have hcond : ¬ (0 < r ∧ r - 1 < snaps.size) := by omega
    simp only [hcond, ↓reduceDIte]
    have hnone : histLatest el.snaps step = none := by
      rw [hhl_none]
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      exact hr_ge j (by omega) (by omega)
    rw [hnone]; rfl
  · split_ifs with hcond
    · have hget_rm1 := hget (r - 1) hcond.2
      dsimp only
      rw [hget_rm1]
      have hsome : histLatest el.snaps step = some (rev[r - 1]'(by omega)).2 := by
        rw [hhl_some]
        refine ⟨r - 1, by omega, hr_lt (r - 1) (by omega), rfl, fun j hj hjt => ?_⟩
        by_contra hgt
        have : step < (el.snaps.reverse[j]'hj).1 := hr_ge j (by omega) (by omega)
        omega
      rw [hsome]; rfl
    · exfalso; exact hcond ⟨by omega, by omega⟩

private theorem predBitIdx_encodeMask_spec (active keys : List ℕ) {len : ℕ}
    (hlen : len ≤ keys.length) :
    (∀ j, (predBitIdx (encodeMask active keys) len).ret = some j ↔
      ∃ (hj : j < len), keys[j]'(by omega) ∈ active ∧
        ∀ (i : ℕ) (hi : i < len), j < i → keys[i]'(by omega) ∉ active) ∧
    ((predBitIdx (encodeMask active keys) len).ret = (none : Option ℕ) ↔
      ∀ (i : ℕ) (hi : i < len), keys[i]'(by omega) ∉ active) := by
  unfold predBitIdx
  simp only [TimeM.ret_bind]
  set masked := encodeMask active keys % 2 ^ len
  have hmasked : masked = encodeMask active (keys.take len) :=
    encodeMask_mod_pow_two active keys len
  set f : ℕ → Bool := fun m => decide (0 < masked / 2 ^ m)
  have hf_eq : (lowerBoundTime (fun m => ⟨decide (0 < masked / 2 ^ m), 1⟩) 0 len).ret =
      lowerBound f 0 len := lowerBoundTime_ret _ 0 len
  rw [hf_eq]
  have hf_false_iff : ∀ m, f m = false ↔
      ∀ (i : ℕ) (hi : i < len), m ≤ i → keys[i]'(by omega) ∉ active := by
    intro m
    simp only [f, decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero, hmasked,
      encodeMask_div_pow_two, encodeMask_eq_zero_iff]
    constructor
    · intro h i hi hmi
      have hmem : keys[i]'(by omega) ∈ (keys.take len).drop m := by
        have hlen_td : ((keys.take len).drop m).length = len - m := by
          simp [List.length_drop, List.length_take]; omega
        have hget : ((keys.take len).drop m)[i - m]'(by omega) = keys[i]'(by omega) := by
          rw [List.getElem_drop, List.getElem_take]
          congr 1; omega
        rw [← hget]; exact List.getElem_mem _
      exact h _ hmem
    · intro h x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hlen_td : ((keys.take len).drop m).length = len - m := by
        simp [List.length_drop, List.length_take]; omega
      rw [List.getElem_drop, List.getElem_take]
      exact h (m + j) (by omega) (by omega)
  have hanti : ∀ m m', 0 ≤ m → m ≤ m' → m' < len → f m' = true → f m = true := by
    intro m m' _ hmm' _ hfm'
    by_contra hnot
    have hfalse : f m = false := Bool.eq_false_iff.mpr hnot
    have hfalse' : f m' = false := (hf_false_iff m').mpr fun i hi hm'i =>
      (hf_false_iff m).mp hfalse i hi (by omega)
    rw [hfalse'] at hfm'; exact Bool.noConfusion hfm'
  have hspec := lowerBound_spec f hanti
  set r := lowerBound f 0 len
  have hr_le : r ≤ len := by simpa using hspec.2.1
  have hge_all : ∀ (i : ℕ) (hi : i < len), r ≤ i → keys[i]'(by omega) ∉ active := by
    intro i hi hri
    have hrlt : r < len := by omega
    exact (hf_false_iff r).mp (hspec.2.2.2 r le_rfl hrlt) i hi hri
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]
    have hall : ∀ (i : ℕ) (hi : i < len), keys[i]'(by omega) ∉ active :=
      fun i hi => hge_all i hi (by omega)
    refine ⟨fun j => ?_, ⟨fun _ => hall, fun _ => trivial⟩⟩
    simp only [reduceCtorEq, false_iff, not_exists]
    intro hj hmem; exact hall j hj hmem.1
  · simp only [hr0, ↓reduceIte]
    have hrm1_in : keys[r - 1]'(by omega) ∈ active := by
      by_contra hnot
      have hf_rm1 : f (r - 1) = false := (hf_false_iff (r - 1)).mpr fun i hi hge => by
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact hnot
        · exact hge_all i hi (by omega)
      have htrue := hspec.2.2.1 (r - 1) (Nat.zero_le _) (by omega)
      rw [hf_rm1] at htrue; exact Bool.noConfusion htrue
    refine ⟨fun j => ?_, ?_⟩
    · constructor
      · intro h; obtain rfl := Option.some.inj h
        exact ⟨by omega, hrm1_in, fun i hi hlt => hge_all i hi (by omega)⟩
      · rintro ⟨hj, hmem, hmax⟩
        congr 1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hge_all j hj (by omega) hmem
        · exact hmax (r - 1) (by omega) hlt hrm1_in
    · simp only [reduceCtorEq, false_iff, not_forall, not_not]
      exact ⟨r - 1, by omega, hrm1_in⟩

/-- Exact predecessor correctness of `EpochBucket.pred` relative to `histLatest el.snaps step`. -/
theorem pred_build_spec {el : EpochLog}
    (hk_pw : el.keys.Pairwise (· < ·))
    (hdesc : (el.snaps.map Prod.fst).Pairwise (· > ·))
    (hsub : ∀ p ∈ el.snaps, ∀ x ∈ p.2, x ∈ el.keys) (step b : ℕ) :
    match histLatest el.snaps step with
    | none => ((build el).pred step b).ret = (none : Option ℕ)
    | some active =>
      (∀ y, ((build el).pred step b).ret = some y ↔
        y ∈ active ∧ y ≤ b ∧ ∀ z ∈ active, z ≤ b → z ≤ y) ∧
      (((build el).pred step b).ret = (none : Option ℕ) ↔ ∀ z ∈ active, b < z) := by
  have hk_mono : ∀ {i j : ℕ} (hi : i < el.keys.length) (hj : j < el.keys.length),
      i < j → el.keys[i]'hi < el.keys[j]'hj := by
    intro i j hi hj hij
    exact List.pairwise_iff_getElem.mp hk_pw i j hi hj hij
  unfold pred
  simp only [TimeM.ret_bind, lookupMask_build_eq hdesc step]
  cases hhl : histLatest el.snaps step with
  | none => rfl
  | some active =>
    simp only [Option.map_some, TimeM.ret_bind]
    obtain ⟨s0, hs0⟩ := histLatest_mem hhl
    have hact_sub : ∀ x ∈ active, x ∈ el.keys := hsub (s0, active) hs0
    set eb := build el
    have hsz : eb.keys.size = el.keys.length := by simp [eb, build]
    have hget_k : ∀ (i : ℕ) (hi : i < eb.keys.size), eb.keys[i]'hi = el.keys[i]'(by omega) := by
      intro i hi; simp [eb, build]
    set fK : ℕ → Bool :=
      fun i => if hi : i < eb.keys.size then decide (eb.keys[i]'hi ≤ b) else false
    have hfK_eq : (lowerBoundTime
        (fun i => if hi : i < eb.keys.size then ⟨decide (eb.keys[i]'hi ≤ b), 1⟩ else ⟨false, 1⟩)
        0 eb.keys.size).ret = lowerBound fK 0 eb.keys.size := by
      rw [lowerBoundTime_ret]; congr 1; funext i; dsimp only [fK]; split_ifs <;> rfl
    rw [hfK_eq]
    have hantiK : ∀ m m', 0 ≤ m → m ≤ m' → m' < eb.keys.size → fK m' = true → fK m = true := by
      intro m m' _ hmm' hm' hfm'
      have hm : m < eb.keys.size := by omega
      simp only [fK, hm, hm', ↓reduceDIte, decide_eq_true_eq, hget_k m hm, hget_k m' hm'] at hfm' ⊢
      rcases eq_or_lt_of_le hmm' with rfl | hlt
      · exact hfm'
      · exact le_trans (le_of_lt (hk_mono (by omega) (by omega) hlt)) hfm'
    have hspecK := lowerBound_spec fK hantiK
    set idx := lowerBound fK 0 eb.keys.size
    have hidx_le : idx ≤ eb.keys.size := by simpa using hspecK.2.1
    have hlt_le_b : ∀ (i : ℕ) (hi : i < idx), el.keys[i]'(by omega) ≤ b := fun i hi => by
      have h1 := hspecK.2.2.1 i (Nat.zero_le i) hi
      simp only [fK, show i < eb.keys.size by omega, ↓reduceDIte, decide_eq_true_eq,
        hget_k i (by omega)] at h1
      exact h1
    have hge_gt_b : ∀ (i : ℕ) (hi : i < el.keys.length), idx ≤ i → b < el.keys[i]'hi := by
      intro i hi hge
      have h1 := hspecK.2.2.2 i hge (by omega)
      simp only [fK, show i < eb.keys.size by omega, ↓reduceDIte, decide_eq_false_iff_not,
        not_le, hget_k i (by omega)] at h1
      exact h1
    obtain ⟨hpb_some, hpb_none⟩ := predBitIdx_encodeMask_spec active el.keys (by omega : idx ≤ _)
    cases hpb : (predBitIdx (encodeMask active el.keys) idx).ret with
    | none =>
      have hall := hpb_none.mp hpb
      have hno : ∀ z ∈ active, b < z := fun z hz => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hact_sub z hz)
        by_cases hlt : i < idx
        · exact absurd hz (hall i hlt)
        · exact hge_gt_b i hi (by omega)
      refine ⟨fun y => ?_, ⟨fun _ => hno, fun _ => rfl⟩⟩
      simp only [reduceCtorEq, false_iff, not_and]
      intro hy hyb; have := hno y hy; omega
    | some j =>
      obtain ⟨hj_lt, hj_mem, hj_max⟩ := (hpb_some j).mp hpb
      have hj_sz : j < eb.keys.size := by omega
      simp only [hj_sz, ↓reduceDIte, hget_k j hj_sz]
      have hj_le_b : el.keys[j]'(by omega) ≤ b := hlt_le_b j hj_lt
      have hj_best : ∀ z ∈ active, z ≤ b → z ≤ el.keys[j]'(by omega) := by
        intro z hz hzb
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hact_sub z hz)
        have hi_lt : i < idx := by
          by_contra hge; have := hge_gt_b i hi (by omega); omega
        have hij : i ≤ j := by
          by_contra hgt; exact hj_max i hi_lt (by omega) hz
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hk_mono hi (by omega) hlt)
      refine ⟨fun y => ?_, ?_⟩
      · constructor
        · intro hy; obtain rfl := Option.some.inj hy; exact ⟨hj_mem, hj_le_b, hj_best⟩
        · rintro ⟨hy_mem, hy_le, hy_best⟩
          congr 1
          have h1 := hj_best y hy_mem hy_le
          have h2 := hy_best (el.keys[j]'(by omega)) hj_mem hj_le_b
          omega
      · simp only [reduceCtorEq, false_iff, not_forall, not_lt]
        exact ⟨el.keys[j]'(by omega), hj_mem, hj_le_b⟩

/-- Exact maximum-key correctness of `EpochBucket.maxKey` relative to `histLatest el.snaps step`. -/
theorem maxKey_build_spec {el : EpochLog}
    (hk_pw : el.keys.Pairwise (· < ·))
    (hdesc : (el.snaps.map Prod.fst).Pairwise (· > ·))
    (hsub : ∀ p ∈ el.snaps, ∀ x ∈ p.2, x ∈ el.keys) (step : ℕ) :
    match histLatest el.snaps step with
    | none => ((build el).maxKey step).ret = (none : Option ℕ)
    | some active =>
      (∀ y, ((build el).maxKey step).ret = some y ↔ y ∈ active ∧ ∀ z ∈ active, z ≤ y) ∧
      (((build el).maxKey step).ret = (none : Option ℕ) ↔ active = []) := by
  have hk_mono : ∀ {i j : ℕ} (hi : i < el.keys.length) (hj : j < el.keys.length),
      i < j → el.keys[i]'hi < el.keys[j]'hj := by
    intro i j hi hj hij
    exact List.pairwise_iff_getElem.mp hk_pw i j hi hj hij
  unfold maxKey
  simp only [TimeM.ret_bind, lookupMask_build_eq hdesc step]
  cases hhl : histLatest el.snaps step with
  | none => rfl
  | some active =>
    simp only [Option.map_some, TimeM.ret_bind]
    obtain ⟨s0, hs0⟩ := histLatest_mem hhl
    have hact_sub : ∀ x ∈ active, x ∈ el.keys := hsub (s0, active) hs0
    set eb := build el
    have hsz : eb.keys.size = el.keys.length := by simp [eb, build]
    have hget_k : ∀ (i : ℕ) (hi : i < eb.keys.size), eb.keys[i]'hi = el.keys[i]'(by omega) := by
      intro i hi; simp [eb, build]
    have hpb_eq : (predBitIdx (encodeMask active el.keys) eb.keys.size).ret =
        (predBitIdx (encodeMask active el.keys) el.keys.length).ret := by
      rw [hsz]
    rw [hpb_eq]
    obtain ⟨hpb_some, hpb_none⟩ := predBitIdx_encodeMask_spec active el.keys le_rfl
    cases hpb : (predBitIdx (encodeMask active el.keys) el.keys.length).ret with
    | none =>
      have hall := hpb_none.mp hpb
      have hnil : active = [] := by
        cases active with
        | nil => rfl
        | cons x rest =>
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (hact_sub x List.mem_cons_self)
          exact absurd (hget ▸ List.mem_cons_self) (hall i hi)
      refine ⟨fun y => ?_, by simp [hnil]⟩
      simp [hnil]
    | some j =>
      obtain ⟨hj_lt, hj_mem, hj_max⟩ := (hpb_some j).mp hpb
      have hj_sz : j < eb.keys.size := by omega
      simp only [hj_sz, ↓reduceDIte, hget_k j hj_sz]
      have hj_best : ∀ z ∈ active, z ≤ el.keys[j]'hj_lt := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hact_sub z hz)
        have hij : i ≤ j := by
          by_contra hgt; exact hj_max i hi (by omega) hz
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hk_mono hi hj_lt hlt)
      refine ⟨fun y => ?_, ?_⟩
      · constructor
        · intro hy; obtain rfl := Option.some.inj hy; exact ⟨hj_mem, hj_best⟩
        · rintro ⟨hy_mem, hy_best⟩
          congr 1
          have h1 := hj_best y hy_mem
          have h2 := hy_best (el.keys[j]'hj_lt) hj_mem
          omega
      · constructor
        · intro h; cases h
        · intro hnil; rw [hnil] at hj_mem; simp at hj_mem

end EpochBucket

end Papers.arxiv_2410_00209
