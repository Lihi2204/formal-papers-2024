module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2401_02897.Defs

import Mathlib.Tactic.Linarith

/-!
# Real-RAM Primitives, Sorting, and Binary Search

This module provides unit-cost Real-RAM primitives in `Cslib.Algorithms.Lean.TimeM`, keyed
`O(n log n)` merge sort built directly on `Cslib.Algorithms.Lean.TimeM.mergeSort`, and
`O(log n)` binary search matching `Cslib.Algorithms.Lean.lowerBound`.

## Main definitions

- `tick1`, `arrGetM`, `arrSetM`, `arrPushM`: unit-cost RAM array primitives in `TimeM ℕ`.
- `sortByKeyM`: keyed `O(n log n)` merge sort via `Cslib.Algorithms.Lean.TimeM.mergeSort`.
- `binarySearchM`: `O(log n)` binary search matching `Cslib.Algorithms.Lean.lowerBound`.

## Main results

- `sortByKeyM_perm`, `sortByKeyM_sorted`, `sortByKeyM_time_le`.
- `binarySearchM_ret`, `binarySearchM_time_le`, `binarySearchM_spec`.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Unit-Cost RAM Primitives in `TimeM ℕ` -/

/-- A single unit-cost step in `TimeM ℕ`. -/
@[expose]
def tick1 : TimeM ℕ PUnit :=
  TimeM.tick 1

/-- Return value of `tick1`. -/
@[simp]
theorem ret_tick1 : tick1.ret = () := rfl

/-- Step count of `tick1`. -/
@[simp]
theorem time_tick1 : tick1.time = 1 := rfl

/-- Unit-cost `Array` element read in `TimeM ℕ`. -/
@[expose]
def arrGetM {α : Type*} (a : Array α) (i : ℕ) (h : i < a.size) : TimeM ℕ α := do
  tick1
  pure a[i]

/-- Unit-cost `Array` element update in `TimeM ℕ`. -/
@[expose]
def arrSetM {α : Type*} (a : Array α) (i : ℕ) (v : α) : TimeM ℕ (Array α) := do
  tick1
  pure (a.setIfInBounds i v)

/-- Unit-cost `Array` append in `TimeM ℕ`. -/
@[expose]
def arrPushM {α : Type*} (a : Array α) (v : α) : TimeM ℕ (Array α) := do
  tick1
  pure (a.push v)

/-- `TimeM.ret` of `arrGetM`. -/
@[simp]
theorem ret_arrGetM {α : Type*} (a : Array α) (i : ℕ) (h : i < a.size) :
    (arrGetM a i h).ret = a[i] := rfl

/-- `TimeM.time` of `arrGetM`. -/
@[simp]
theorem time_arrGetM {α : Type*} (a : Array α) (i : ℕ) (h : i < a.size) :
    (arrGetM a i h).time = 1 := rfl

/-- `TimeM.ret` of `arrSetM`. -/
@[simp]
theorem ret_arrSetM {α : Type*} (a : Array α) (i : ℕ) (v : α) :
    (arrSetM a i v).ret = a.setIfInBounds i v := rfl

/-- `TimeM.time` of `arrSetM`. -/
@[simp]
theorem time_arrSetM {α : Type*} (a : Array α) (i : ℕ) (v : α) :
    (arrSetM a i v).time = 1 := rfl

/-- `TimeM.ret` of `arrPushM`. -/
@[simp]
theorem ret_arrPushM {α : Type*} (a : Array α) (v : α) :
    (arrPushM a v).ret = a.push v := rfl

/-- `TimeM.time` of `arrPushM`. -/
@[simp]
theorem time_arrPushM {α : Type*} (a : Array α) (v : α) :
    (arrPushM a v).time = 1 := rfl

/-! ### Keyed Merge Sort (`O(n log n)`) -/

private noncomputable def buildKeyPairsM {α : Type} (key : α → ℝ) :
    List α → ℕ → TimeM ℕ (List (ℝ ×ₗ ℕ))
  | [], _ => pure []
  | a :: rest, idx => do
    tick1
    let tail ← buildKeyPairsM key rest (idx + 1)
    pure (toLex (key a, idx) :: tail)

private lemma ret_buildKeyPairsM {α : Type} (key : α → ℝ) (xs : List α) (k : ℕ) :
    (buildKeyPairsM key xs k).ret =
      (xs.zipIdx k).map (fun p ↦ toLex (key p.1, p.2)) := by
  induction xs generalizing k with
  | nil => simp [buildKeyPairsM, TimeM.ret_pure]
  | cons a rest ih =>
    simp only [buildKeyPairsM, TimeM.ret_bind, TimeM.ret_pure, List.zipIdx_cons, List.map_cons, ih]

private lemma time_buildKeyPairsM {α : Type} (key : α → ℝ) (xs : List α) (k : ℕ) :
    (buildKeyPairsM key xs k).time = xs.length := by
  induction xs generalizing k with
  | nil => simp [buildKeyPairsM, TimeM.time_pure]
  | cons a rest ih =>
    simp only [buildKeyPairsM, TimeM.time_bind, tick1, TimeM.time_tick, TimeM.time_pure, add_zero,
      List.length_cons, ih]
    omega

private def gatherByIdxM {α : Type} (arr : Array α) : List (ℝ ×ₗ ℕ) → TimeM ℕ (List α)
  | [] => pure []
  | p :: rest => do
    tick1
    let tail ← gatherByIdxM arr rest
    if h : (ofLex p).2 < arr.size then
      let v ← arrGetM arr (ofLex p).2 h
      pure (v :: tail)
    else
      pure tail

private lemma time_gatherByIdxM_le {α : Type} (arr : Array α) (ps : List (ℝ ×ₗ ℕ)) :
    (gatherByIdxM arr ps).time ≤ 2 * ps.length := by
  induction ps with
  | nil => simp [gatherByIdxM, TimeM.time_pure]
  | cons p rest ih =>
    simp only [gatherByIdxM, TimeM.time_bind, tick1, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp only [TimeM.time_bind, time_arrGetM, TimeM.time_pure, add_zero]
      omega
    · simp only [TimeM.time_pure]
      omega

private lemma ret_gatherByIdxM_of_lt {α : Type} (arr : Array α) (ps : List (ℝ ×ₗ ℕ))
    (hbound : ∀ p ∈ ps, (ofLex p).2 < arr.size) :
    (gatherByIdxM arr ps).ret = ps.pmap (fun p hp ↦ arr[(ofLex p).2]'hp) hbound := by
  induction ps with
  | nil => simp [gatherByIdxM, TimeM.ret_pure]
  | cons p rest ih =>
    have hp : (ofLex p).2 < arr.size := hbound p (by simp)
    have hrest : ∀ q ∈ rest, (ofLex q).2 < arr.size := fun q hq ↦ hbound q (by simp [hq])
    simp only [gatherByIdxM, TimeM.ret_bind, hp, ↓reduceDIte, ret_arrGetM, TimeM.ret_pure,
      List.pmap_cons, ih hrest]

/-- Keyed merge sort in `TimeM ℕ`, built directly on `Cslib.Algorithms.Lean.TimeM.mergeSort`
over the lexicographic linear order `ℝ ×ₗ ℕ`. -/
noncomputable def sortByKeyM {α : Type} (key : α → ℝ) (xs : List α) : TimeM ℕ (List α) := do
  let arr := xs.toArray
  TimeM.tick (xs.length + 1)
  let pairs ← buildKeyPairsM key xs 0
  let sorted ← TimeM.mergeSort pairs
  gatherByIdxM arr sorted

/-- `sortByKeyM` returns a permutation of the input list. -/
theorem sortByKeyM_perm {α : Type} (key : α → ℝ) (xs : List α) :
    (sortByKeyM key xs).ret.Perm xs := by
  simp only [sortByKeyM, TimeM.ret_bind]
  set pairs := (buildKeyPairsM key xs 0).ret
  set sorted := (TimeM.mergeSort pairs).ret
  have hperm : sorted.Perm pairs := TimeM.mergeSort_perm pairs
  have hpairs : pairs = (xs.zipIdx 0).map (fun p ↦ toLex (key p.1, p.2)) :=
    ret_buildKeyPairsM key xs 0
  have hbound : ∀ p ∈ sorted, (ofLex p).2 < xs.toArray.size := by
    intro p hp
    have hmem : p ∈ pairs := hperm.subset hp
    rw [hpairs, List.mem_map] at hmem
    rcases hmem with ⟨⟨a, i⟩, hzi, rfl⟩
    have hi := (List.mem_zipIdx hzi).2.1
    simp only [ofLex_toLex, List.size_toArray]
    omega
  rw [ret_gatherByIdxM_of_lt xs.toArray sorted hbound]
  have hboundP : ∀ p ∈ pairs, (ofLex p).2 < xs.toArray.size := fun p hp ↦
    hbound p (hperm.symm.subset hp)
  have hpmap : (sorted.pmap (fun p hp ↦ xs.toArray[(ofLex p).2]'hp) hbound).Perm
      (pairs.pmap (fun p hp ↦ xs.toArray[(ofLex p).2]'hp) hboundP) :=
    hperm.pmap _
  refine hpmap.trans ?_
  have heq : pairs.pmap (fun p hp ↦ xs.toArray[(ofLex p).2]'hp) hboundP = xs := by
    apply List.ext_getElem
    · simp [hpairs]
    · intro i hi1 hi2
      simp only [List.getElem_pmap]
      have hget : pairs[i]'(by simpa [hpairs] using hi2) = toLex (key xs[i], i) := by
        simp [hpairs]
      simp [hget]
  rw [heq]

/-- `sortByKeyM` preserves list length. -/
theorem sortByKeyM_length {α : Type} (key : α → ℝ) (xs : List α) :
    (sortByKeyM key xs).ret.length = xs.length :=
  (sortByKeyM_perm key xs).length_eq

/-- `sortByKeyM` returns a list sorted in non-decreasing order of `key`. -/
theorem sortByKeyM_sorted {α : Type} (key : α → ℝ) (xs : List α) :
    (sortByKeyM key xs).ret.Pairwise (fun a b ↦ key a ≤ key b) := by
  simp only [sortByKeyM, TimeM.ret_bind]
  set pairs := (buildKeyPairsM key xs 0).ret
  set sorted := (TimeM.mergeSort pairs).ret
  have hperm : sorted.Perm pairs := TimeM.mergeSort_perm pairs
  have hsort : sorted.Pairwise (· ≤ ·) := TimeM.mergeSort_sorted pairs
  have hpairs : pairs = (xs.zipIdx 0).map (fun p ↦ toLex (key p.1, p.2)) :=
    ret_buildKeyPairsM key xs 0
  have hbound : ∀ p ∈ sorted, (ofLex p).2 < xs.toArray.size := by
    intro p hp
    have hmem : p ∈ pairs := hperm.subset hp
    rw [hpairs, List.mem_map] at hmem
    rcases hmem with ⟨⟨a, i⟩, hzi, rfl⟩
    have hi := (List.mem_zipIdx hzi).2.1
    simp only [ofLex_toLex, List.size_toArray]
    omega
  have hkeyEq : ∀ p ∈ sorted, ∀ (hp : (ofLex p).2 < xs.toArray.size),
      key (xs.toArray[(ofLex p).2]'hp) = (ofLex p).1 := by
    intro p hp hlt
    have hmem : p ∈ pairs := hperm.subset hp
    rw [hpairs, List.mem_map] at hmem
    rcases hmem with ⟨⟨a, i⟩, hzi, rfl⟩
    have hget := List.mem_zipIdx hzi
    have hi : i < xs.length := by omega
    have hxi : a = xs[i] := by simpa using hget.2.2
    simpa [List.getElem_toArray] using congrArg key hxi.symm
  rw [ret_gatherByIdxM_of_lt xs.toArray sorted hbound]
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_pmap]
  have hi' : i < sorted.length := by simpa using hi
  have hj' : j < sorted.length := by simpa using hj
  rw [hkeyEq (sorted[i]'hi') (List.getElem_mem hi') _,
      hkeyEq (sorted[j]'hj') (List.getElem_mem hj') _]
  have hle : sorted[i]'hi' ≤ sorted[j]'hj' := (List.pairwise_iff_getElem.mp hsort) i j hi' hj' hij
  rw [Prod.Lex.le_iff] at hle
  rcases hle with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Time complexity of `sortByKeyM`: at most `n * ⌈log₂ n⌉ + 4 * n + 1 = O(n log n)`. -/
theorem sortByKeyM_time_le {α : Type} (key : α → ℝ) (xs : List α) :
    (sortByKeyM key xs).time ≤ xs.length * Nat.clog 2 xs.length + 4 * xs.length + 1 := by
  simp only [sortByKeyM, TimeM.time_bind, TimeM.time_tick]
  have h1 := time_buildKeyPairsM key xs 0
  have hlen : (buildKeyPairsM key xs 0).ret.length = xs.length := by
    rw [ret_buildKeyPairsM]
    simp
  have h2 := TimeM.mergeSort_time (buildKeyPairsM key xs 0).ret
  dsimp only at h2
  rw [hlen] at h2
  have h3 := time_gatherByIdxM_le xs.toArray (TimeM.mergeSort (buildKeyPairsM key xs 0).ret).ret
  have hlen2 : (TimeM.mergeSort (buildKeyPairsM key xs 0).ret).ret.length = xs.length := by
    rw [TimeM.mergeSort_same_length, hlen]
  rw [hlen2] at h3
  omega

/-! ### Binary Search (`O(log n)`) -/

/-- Binary search in `TimeM ℕ`, mirroring `Cslib.Algorithms.Lean.lowerBound` with 1 tick per
probe of the monotone predicate `t`. -/
def binarySearchM (t : ℕ → Bool) (lo hi : ℕ) : TimeM ℕ ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    do
      tick1
      if t mid then binarySearchM t (mid + 1) hi
      else binarySearchM t lo mid
  else
    pure lo
termination_by hi - lo
decreasing_by
  all_goals omega

/-- `binarySearchM` returns the exact `Cslib.Algorithms.Lean.lowerBound` index. -/
theorem binarySearchM_ret (t : ℕ → Bool) (lo hi : ℕ) :
    (binarySearchM t lo hi).ret = Cslib.Algorithms.Lean.lowerBound t lo hi := by
  fun_induction binarySearchM t lo hi with
  | case1 lo hi h mid ih1 ih2 =>
    rw [Cslib.Algorithms.Lean.lowerBound]
    simp only [h, ↓reduceDIte, TimeM.ret_bind]
    split_ifs <;> assumption
  | case2 lo hi h =>
    rw [Cslib.Algorithms.Lean.lowerBound]
    simp only [h, ↓reduceDIte, TimeM.ret_pure]

/-- Time complexity of `binarySearchM`: at most `Nat.log 2 (hi - lo) + 1` ticks. -/
theorem binarySearchM_time_le (t : ℕ → Bool) (lo hi : ℕ) :
    (binarySearchM t lo hi).time ≤ Nat.log 2 (hi - lo) + 1 := by
  fun_induction binarySearchM t lo hi with
  | case1 lo hi h mid ih1 ih2 =>
    simp only [TimeM.time_bind, tick1, TimeM.time_tick]
    split_ifs
    · by_cases h1 : hi - (mid + 1) = 0
      · have hzero : (binarySearchM t (mid + 1) hi).time = 0 := by
          rw [binarySearchM]
          have hnot : ¬ (mid + 1 < hi) := by omega
          simp [hnot, TimeM.time_pure]
        omega
      · have hhalf : hi - (mid + 1) ≤ (hi - lo) / 2 := by omega
        have hpos : 2 ≤ hi - lo := by omega
        have hmono : Nat.log 2 (hi - (mid + 1)) ≤ Nat.log 2 ((hi - lo) / 2) :=
          Nat.log_mono_right hhalf
        have hstep : Nat.log 2 (hi - lo) = Nat.log 2 ((hi - lo) / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by omega) hpos
        omega
    · by_cases h1 : mid - lo = 0
      · have hzero : (binarySearchM t lo mid).time = 0 := by
          rw [binarySearchM]
          have hnot : ¬ (lo < mid) := by omega
          simp [hnot, TimeM.time_pure]
        omega
      · have hhalf : mid - lo ≤ (hi - lo) / 2 := by omega
        have hpos : 2 ≤ hi - lo := by omega
        have hmono : Nat.log 2 (mid - lo) ≤ Nat.log 2 ((hi - lo) / 2) :=
          Nat.log_mono_right hhalf
        have hstep : Nat.log 2 (hi - lo) = Nat.log 2 ((hi - lo) / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by omega) hpos
        omega
  | case2 lo hi h =>
    simp [TimeM.time_pure]

/-- Specification of `binarySearchM` inherited directly from
`Cslib.Algorithms.Lean.lowerBound_spec`. -/
theorem binarySearchM_spec (t : ℕ → Bool) {lo hi : ℕ}
    (hmono : ∀ m m', lo ≤ m → m ≤ m' → m' < hi → t m' = true → t m = true) :
    let idx := (binarySearchM t lo hi).ret
    lo ≤ idx ∧ idx ≤ max lo hi ∧
      (∀ m, lo ≤ m → m < idx → t m = true) ∧
      (∀ m, idx ≤ m → m < hi → t m = false) := by
  rw [binarySearchM_ret]
  exact Cslib.Algorithms.Lean.lowerBound_spec t hmono

end Papers.arxiv_2401_02897
