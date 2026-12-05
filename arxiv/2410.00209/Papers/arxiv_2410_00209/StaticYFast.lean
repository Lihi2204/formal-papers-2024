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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Static Y-Fast Trie (`O(k)` Space, `O(log log U)` Predecessor / Successor)

This internal module implements a static Y-fast trie (`[Willard1983]`) built on top of
`Papers.arxiv_2410_00209.StaticDict` and `Cslib.Algorithms.Lean.lowerBound`, serving as the
`O(k)`-space, `O(log log U)`-time predecessor and successor structure for Section 5, Applications 2
and 3 of Dmitry Kosolobov, "Closed Repeats" (`arXiv:2410.00209`).

## Main definitions

* `Papers.arxiv_2410_00209.StaticYFast`: static Y-fast trie over keys in `[0, 2 ^ w)`.
* `Papers.arxiv_2410_00209.StaticYFast.build`: builds the trie on a sorted list of key-value
  pairs.
* `Papers.arxiv_2410_00209.StaticYFast.pred`, `StaticYFast.succ`: predecessor and successor
  queries in `Cslib.Algorithms.Lean.TimeM ℕ`.
* `Papers.arxiv_2410_00209.StaticYFast.wordSpace`: word-space accounting.

## Main results

* `Papers.arxiv_2410_00209.StaticYFast.pred_time_le`, `StaticYFast.succ_time_le`:
  `O(log w) = O(log log U)` worst-case query time.
* `Papers.arxiv_2410_00209.StaticYFast.wordSpace_build_le`: `O(k)` word-space bound.
* `Papers.arxiv_2410_00209.StaticYFast.pred_build_spec`, `StaticYFast.succ_build_spec`:
  exact predecessor and successor correctness.
-/

public section

namespace Papers.arxiv_2410_00209

open Cslib.Algorithms.Lean
open scoped BigOperators

/-- Static Y-fast trie over a sorted set of `k` distinct keys in `[0, 2 ^ w)` with payloads of
type `V` (`[Willard1983]`).

* Small sets (`k ≤ 2 * w`) are stored in a single sorted array searched by binary search.
* Large sets (`k > 2 * w`) are partitioned into `r = k / w ≥ 2` contiguous blocks of size
  `∈ [w, 2 * w)`, indexed by an X-fast trie of `w + 1` levels of `StaticDict` tables mapping
  each present `ℓ`-bit prefix to its `(minBlockIdx, maxBlockIdx)` range. -/
inductive StaticYFast (V : Type) where
  | small (w : ℕ) (items : Array (ℕ × V))
  | large (w : ℕ) (blocks : Array (Array (ℕ × V))) (levels : Array (StaticDict (ℕ × ℕ)))

namespace StaticYFast

variable {V : Type}

/-- Word space of a `StaticYFast`, charging `vSpace v` words per stored payload value `v`. -/
@[expose] def wordSpace (vSpace : V → ℕ) : StaticYFast V → ℕ
  | .small _ items =>
      1 + items.foldl (fun acc p => acc + 1 + vSpace p.2) 0
  | .large _ blocks levels =>
      1 + blocks.size +
        blocks.foldl (fun acc b =>
          acc + b.foldl (fun s p => s + 1 + vSpace p.2) 0) 0 +
      levels.size +
        levels.foldl (fun acc d => acc + d.wordSpace (fun _ => 2)) 0

/-- Timed binary search for predecessor `max { p ∈ arr | p.1 ≤ x }` on a sorted array `arr`. -/
@[expose] def arrayPred (arr : Array (ℕ × V)) (x : ℕ) : TimeM ℕ (Option (ℕ × V)) := do
  let idx ← lowerBoundTime
    (fun m => ⟨if h : m < arr.size then decide ((arr[m]'h).1 ≤ x) else false, 1⟩)
    0 arr.size
  if h : 0 < idx ∧ idx - 1 < arr.size then
    ⟨some (arr[idx - 1]'h.2), 1⟩
  else
    ⟨none, 1⟩

/-- Timed binary search for successor `min { p ∈ arr | x ≤ p.1 }` on a sorted array `arr`. -/
@[expose] def arraySucc (arr : Array (ℕ × V)) (x : ℕ) : TimeM ℕ (Option (ℕ × V)) := do
  let idx ← lowerBoundTime
    (fun m => ⟨if h : m < arr.size then decide ((arr[m]'h).1 < x) else false, 1⟩)
    0 arr.size
  if h : idx < arr.size then
    ⟨some (arr[idx]'h), 1⟩
  else
    ⟨none, 1⟩

/-- X-fast trie block locator: given `x < 2 ^ w`, finds the index `jStar` of the rightmost block
whose minimum representative key is `≤ x` (`none` if every representative is `> x`), in
`O(log w)` time. -/
@[expose] def xFastPredBlock (w : ℕ) (levels : Array (StaticDict (ℕ × ℕ))) (x : ℕ) :
    TimeM ℕ (Option ℕ) := do
  let ℓ₁ ← lowerBoundTime (fun ℓ =>
    if h : ℓ < levels.size then
      Option.isSome <$> (levels[ℓ]'h).lookup (x / 2 ^ (w - ℓ))
    else
      ⟨false, 1⟩) 0 (w + 1)
  let ℓ₀ := ℓ₁ - 1
  if hℓ : ℓ₀ < levels.size then
    let res ← (levels[ℓ₀]'hℓ).lookup (x / 2 ^ (w - ℓ₀))
    match res with
    | none => ⟨none, 1⟩
    | some (jMin, jMax) =>
      if ℓ₀ = w then
        ⟨some jMin, 1⟩
      else
        let bit := (x / 2 ^ (w - ℓ₀ - 1)) % 2
        if bit = 1 then
          ⟨some jMax, 1⟩
        else if 0 < jMin then
          ⟨some (jMin - 1), 1⟩
        else
          ⟨none, 1⟩
  else
    ⟨none, 1⟩

/-- Predecessor query `max { (k, v) | k ≤ x }` in `O(log w) = O(log log U)` worst-case time. -/
@[expose] def pred : StaticYFast V → ℕ → TimeM ℕ (Option (ℕ × V))
  | .small _ items, x => arrayPred items x
  | .large w blocks levels, x => do
    if x < 2 ^ w then
      let jOpt ← xFastPredBlock w levels x
      match jOpt with
      | none => ⟨none, 1⟩
      | some j =>
        if hj : j < blocks.size then
          arrayPred (blocks[j]'hj) x
        else
          ⟨none, 1⟩
    else
      if hb : 0 < blocks.size then
        let lastBlk := blocks[blocks.size - 1]'(by omega)
        if hl : 0 < lastBlk.size then
          ⟨some (lastBlk[lastBlk.size - 1]'(by omega)), 1⟩
        else
          ⟨none, 1⟩
      else
        ⟨none, 1⟩

/-- Successor query `min { (k, v) | x ≤ k }` in `O(log w) = O(log log U)` worst-case time. -/
@[expose] def succ : StaticYFast V → ℕ → TimeM ℕ (Option (ℕ × V))
  | .small _ items, x => arraySucc items x
  | .large w blocks levels, x => do
    if x < 2 ^ w then
      let jOpt ← xFastPredBlock w levels x
      match jOpt with
      | none =>
        if hb : 0 < blocks.size then
          let b0 := blocks[0]'hb
          if h0 : 0 < b0.size then ⟨some (b0[0]'h0), 1⟩ else ⟨none, 1⟩
        else ⟨none, 1⟩
      | some j =>
        if hj : j < blocks.size then
          let r ← arraySucc (blocks[j]'hj) x
          match r with
          | some ans => ⟨some ans, 1⟩
          | none =>
            if hj1 : j + 1 < blocks.size then
              let bnext := blocks[j + 1]'hj1
              if h0 : 0 < bnext.size then ⟨some (bnext[0]'h0), 1⟩ else ⟨none, 1⟩
            else ⟨none, 1⟩
        else ⟨none, 1⟩
    else
      ⟨none, 1⟩

/-- Partition `items` of length `k > 2 * w` (`1 ≤ w`) into `r = k / w` contiguous blocks, each
of size `∈ [w, 2 * w)`. -/
private def mkBlocks (w : ℕ) (items : List (ℕ × V)) : List (List (ℕ × V)) :=
  let r := items.length / w
  (List.range r).map fun j =>
    if j + 1 < r then (items.drop (j * w)).take w else items.drop (j * w)

/-- Build the `w + 1` X-fast trie levels over `r` block representatives `rep 0, ..., rep (r - 1)`.
-/
private noncomputable def mkXFastLevels (w r : ℕ) (rep : ℕ → ℕ) :
    Array (StaticDict (ℕ × ℕ)) :=
  Array.ofFn fun ℓ : Fin (w + 1) =>
    let prefs := ((List.range r).map fun j => rep j / 2 ^ (w - ℓ.1)).dedup
    let entries : List (ℕ × (ℕ × ℕ)) := prefs.map fun pref =>
      let js := (List.range r).filter fun j => decide (rep j / 2 ^ (w - ℓ.1) = pref)
      (pref, (js.headD 0, js.getLastD 0))
    StaticDict.build (2 ^ w) entries

/-- Representative key of block `j` (`(items[j * w]).1`, totalized to `0` if out of bounds). -/
private def blockRep (w : ℕ) (items : List (ℕ × V)) (j : ℕ) : ℕ :=
  match items[j * w]? with
  | some p => p.1
  | none => 0

/-- Construct a `StaticYFast` over a sorted list `items` with keys `< 2 ^ w`. -/
noncomputable def build (w : ℕ) (items : List (ℕ × V)) : StaticYFast V :=
  if 1 ≤ w ∧ 2 * w < items.length then
    let r := items.length / w
    let blocks : Array (Array (ℕ × V)) := ((mkBlocks w items).map List.toArray).toArray
    let levels := mkXFastLevels w r (blockRep w items)
    .large w blocks levels
  else
    .small w items.toArray

/-! ### Time Bounds -/

private theorem arrayPred_time_le (arr : Array (ℕ × V)) (x : ℕ) :
    (arrayPred arr x).time ≤ Nat.log 2 arr.size + 2 := by
  unfold arrayPred
  simp only [TimeM.time_bind]
  have hlb := lowerBoundTime_time_le (lo := 0) (hi := arr.size) (c := 1)
    (fun m => ⟨if h : m < arr.size then decide ((arr[m]'h).1 ≤ x) else false, 1⟩)
    (fun _ _ _ => le_rfl)
  split_ifs at hlb ⊢ <;> simp_all

private theorem arraySucc_time_le (arr : Array (ℕ × V)) (x : ℕ) :
    (arraySucc arr x).time ≤ Nat.log 2 arr.size + 2 := by
  unfold arraySucc
  simp only [TimeM.time_bind]
  have hlb := lowerBoundTime_time_le (lo := 0) (hi := arr.size) (c := 1)
    (fun m => ⟨if h : m < arr.size then decide ((arr[m]'h).1 < x) else false, 1⟩)
    (fun _ _ _ => le_rfl)
  split_ifs at hlb ⊢ <;> simp_all

private theorem xFastPredBlock_time_le (w : ℕ) (levels : Array (StaticDict (ℕ × ℕ))) (x : ℕ) :
    (xFastPredBlock w levels x).time ≤ 4 * (Nat.log 2 (w + 1) + 1) + 5 := by
  unfold xFastPredBlock
  simp only [TimeM.time_bind]
  have hlb := lowerBoundTime_time_le (lo := 0) (hi := w + 1) (c := 4)
    (fun ℓ => if h : ℓ < levels.size then
      Option.isSome <$> (levels[ℓ]'h).lookup (x / 2 ^ (w - ℓ)) else ⟨false, 1⟩)
    (fun m _ _ => by
      split_ifs with hm
      · exact StaticDict.lookup_time_le _ _
      · decide)
  simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.sub_zero] at hlb
  set ℓ₁ := (lowerBoundTime (fun ℓ => if h : ℓ < levels.size then
      Option.isSome <$> (levels[ℓ]'h).lookup (x / 2 ^ (w - ℓ)) else ⟨false, 1⟩) 0 (w + 1)).ret
  by_cases hℓ : ℓ₁ - 1 < levels.size
  · simp only [hℓ, ↓reduceDIte, TimeM.time_bind]
    have hl2 := StaticDict.lookup_time_le (levels[ℓ₁ - 1]'hℓ) (x / 2 ^ (w - (ℓ₁ - 1)))
    cases ((levels[ℓ₁ - 1]'hℓ).lookup (x / 2 ^ (w - (ℓ₁ - 1)))).ret with
    | none => change _ + (_ + 1) ≤ _; omega
    | some p =>
      dsimp only
      split_ifs <;> (change _ + (_ + 1) ≤ _; omega)
  · simp only [hℓ, ↓reduceDIte]
    change _ + 1 ≤ _
    omega

private theorem mkBlocks_size_lt {w : ℕ} {items : List (ℕ × V)} (hw : 1 ≤ w)
    {b : List (ℕ × V)} (hb : b ∈ mkBlocks w items) :
    b.length < 2 * w := by
  unfold mkBlocks at hb
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  rw [List.mem_range] at hj
  split_ifs with hlast
  · exact lt_of_le_of_lt (List.length_take_le _ _) (by omega)
  · have hjeq : j + 1 = items.length / w := by omega
    rw [List.length_drop]
    have hdiv := Nat.div_add_mod items.length w
    have hmod := Nat.mod_lt items.length (by omega : 0 < w)
    have hmul : w * (j + 1) = j * w + w := by ring
    have : j * w + w + items.length % w = items.length := by rw [← hmul, hjeq]; exact hdiv
    omega

/-- `O(log w) = O(log log U)` worst-case time bound for `StaticYFast.pred`. -/
theorem pred_time_le {w : ℕ} (hw : 1 ≤ w) (items : List (ℕ × V)) (x : ℕ) :
    ((build w items).pred x).time ≤ 5 * Nat.log 2 (w + 1) + 13 := by
  unfold build
  by_cases hgt : 1 ≤ w ∧ 2 * w < items.length
  · simp only [hgt, and_self, ↓reduceIte, pred]
    by_cases hlt : x < 2 ^ w
    · simp only [hlt, ↓reduceIte, TimeM.time_bind]
      set lvls := mkXFastLevels w (items.length / w) (blockRep w items)
      have hxf := xFastPredBlock_time_le w lvls x
      cases (xFastPredBlock w lvls x).ret with
      | none => change _ + 1 ≤ _; omega
      | some j =>
        dsimp only
        by_cases hj : j < ((mkBlocks w items).map List.toArray).toArray.size
        · simp only [hj, ↓reduceDIte]
          have hb_mem : (mkBlocks w items)[j]'(by simpa using hj) ∈ mkBlocks w items :=
            List.getElem_mem _
          have hb_lt : ((mkBlocks w items)[j]'(by simpa using hj)).length < 2 * w :=
            mkBlocks_size_lt hgt.1 hb_mem
          have hap := arrayPred_time_le
            (((mkBlocks w items).map List.toArray).toArray[j]'hj) x
          have hsz : (((mkBlocks w items).map List.toArray).toArray[j]'hj).size < 2 * w := by
            simpa using hb_lt
          have hlog : Nat.log 2 (((mkBlocks w items).map List.toArray).toArray[j]'hj).size ≤
              Nat.log 2 (w + 1) + 1 := by
            calc Nat.log 2 _ ≤ Nat.log 2 (2 * (w + 1)) := Nat.log_mono_right (by omega)
              _ = Nat.log 2 (w + 1) + 1 := by
                  rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)]
          omega
        · simp only [hj, ↓reduceDIte]; change _ + 1 ≤ _; omega
    · simp only [hlt, ↓reduceIte]
      split_ifs <;> (change 1 ≤ _; omega)
  · simp only [hgt, ↓reduceIte, pred]
    have hap := arrayPred_time_le items.toArray x
    have hle : items.length ≤ 2 * w := by omega
    have hlog : Nat.log 2 items.toArray.size ≤ Nat.log 2 (w + 1) + 1 := by
      calc Nat.log 2 items.toArray.size ≤ Nat.log 2 (2 * (w + 1)) :=
            Nat.log_mono_right (by simp; omega)
        _ = Nat.log 2 (w + 1) + 1 := by
            rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)]
    omega

/-- `O(log w) = O(log log U)` worst-case time bound for `StaticYFast.succ`. -/
theorem succ_time_le {w : ℕ} (hw : 1 ≤ w) (items : List (ℕ × V)) (x : ℕ) :
    ((build w items).succ x).time ≤ 5 * Nat.log 2 (w + 1) + 14 := by
  unfold build
  by_cases hgt : 1 ≤ w ∧ 2 * w < items.length
  · simp only [hgt, and_self, ↓reduceIte, succ]
    by_cases hlt : x < 2 ^ w
    · simp only [hlt, ↓reduceIte, TimeM.time_bind]
      set lvls := mkXFastLevels w (items.length / w) (blockRep w items)
      have hxf := xFastPredBlock_time_le w lvls x
      cases (xFastPredBlock w lvls x).ret with
      | none => dsimp only; split_ifs <;> (change _ + 1 ≤ _; omega)
      | some j =>
        dsimp only
        by_cases hj : j < ((mkBlocks w items).map List.toArray).toArray.size
        · simp only [hj, ↓reduceDIte, TimeM.time_bind]
          have hb_mem : (mkBlocks w items)[j]'(by simpa using hj) ∈ mkBlocks w items :=
            List.getElem_mem _
          have hb_lt : ((mkBlocks w items)[j]'(by simpa using hj)).length < 2 * w :=
            mkBlocks_size_lt hgt.1 hb_mem
          have has := arraySucc_time_le
            (((mkBlocks w items).map List.toArray).toArray[j]'hj) x
          have hsz : (((mkBlocks w items).map List.toArray).toArray[j]'hj).size < 2 * w := by
            simpa using hb_lt
          have hlog : Nat.log 2 (((mkBlocks w items).map List.toArray).toArray[j]'hj).size ≤
              Nat.log 2 (w + 1) + 1 := by
            calc Nat.log 2 _ ≤ Nat.log 2 (2 * (w + 1)) := Nat.log_mono_right (by omega)
              _ = Nat.log 2 (w + 1) + 1 := by
                  rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)]
          cases (arraySucc (((mkBlocks w items).map List.toArray).toArray[j]'hj) x).ret with
          | some _ => change _ + (_ + 1) ≤ _; omega
          | none => dsimp only; split_ifs <;> (change _ + (_ + 1) ≤ _; omega)
        · simp only [hj, ↓reduceDIte]; change _ + 1 ≤ _; omega
    · simp only [hlt, ↓reduceIte]; omega
  · simp only [hgt, ↓reduceIte, succ]
    have has := arraySucc_time_le items.toArray x
    have hle : items.length ≤ 2 * w := by omega
    have hlog : Nat.log 2 items.toArray.size ≤ Nat.log 2 (w + 1) + 1 := by
      calc Nat.log 2 items.toArray.size ≤ Nat.log 2 (2 * (w + 1)) :=
            Nat.log_mono_right (by simp; omega)
        _ = Nat.log 2 (w + 1) + 1 := by
            rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)]
    omega

/-! ### Block Partition Properties and `O(k)` Space Bound -/

private theorem flatten_mkBlocks {w : ℕ} {items : List (ℕ × V)} (hw : 1 ≤ w)
    (hgt : 2 * w < items.length) :
    (mkBlocks w items).flatten = items := by
  unfold mkBlocks
  set r := items.length / w
  have hr : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hpref : ∀ k ≤ r - 1,
      (((List.range k).map fun j => (items.drop (j * w)).take w).flatten) ++ items.drop (k * w) =
        items := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, List.append_assoc]
      have hdrop : (items.drop (k * w)).take w ++ items.drop ((k + 1) * w) =
          items.drop (k * w) := by
        have heq : (k + 1) * w = k * w + w := by ring
        rw [heq, ← List.drop_drop, List.take_append_drop]
      rw [hdrop]
      exact ih (by omega)
  have hr_eq : r = (r - 1) + 1 := by omega
  dsimp only
  rw [show List.range r = List.range (r - 1) ++ [r - 1] by conv_lhs => rw [hr_eq, List.range_succ],
    List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
  have hmap : ((List.range (r - 1)).map fun j =>
        if j + 1 < r then (items.drop (j * w)).take w else items.drop (j * w)) =
      (List.range (r - 1)).map fun j => (items.drop (j * w)).take w := by
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    simp [show j + 1 < r by omega]
  rw [hmap]
  simp only [show ¬ ((r - 1) + 1 < r) by omega, ↓reduceIte]
  exact hpref (r - 1) le_rfl

/-- `O(k)` word-space bound for `StaticYFast.build`: for `1 ≤ w`,
`wordSpace vSpace (build w items) ≤ 26 * items.length + 1 + ∑ vSpace`. -/
theorem wordSpace_build_le (vSpace : V → ℕ) {w : ℕ} (hw : 1 ≤ w) (items : List (ℕ × V)) :
    (build w items).wordSpace vSpace ≤
      26 * items.length + 1 + (items.map fun p => vSpace p.2).sum := by
  have hsum_1 : ∀ l : List (ℕ × V), (l.map fun p => 1 + vSpace p.2).sum =
      l.length + (l.map fun p => vSpace p.2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  unfold build
  by_cases hgt : 1 ≤ w ∧ 2 * w < items.length
  · simp only [hgt, and_self, ↓reduceIte, wordSpace]
    set r := items.length / w
    have hr_le : r * w ≤ items.length := Nat.div_mul_le_self items.length w
    have h2w_lt : 2 * w < items.length := hgt.2
    have hblocks_sum :
        ((mkBlocks w items).map List.toArray).toArray.foldl
          (fun acc b => acc + b.foldl (fun s p => s + 1 + vSpace p.2) 0) 0 =
        items.length + (items.map fun p => vSpace p.2).sum := by
      have hassoc : ∀ (arr : Array (ℕ × V)),
          arr.foldl (fun s p => s + 1 + vSpace p.2) 0 =
          arr.foldl (fun s p => s + (1 + vSpace p.2)) 0 := fun arr => by
        congr 1; funext s p; omega
      simp_rw [hassoc]
      rw [array_foldl_add_eq_sum, Nat.zero_add, List.toList_toArray, List.map_map]
      have hmap : (((mkBlocks w items).map
          ((fun b : Array (ℕ × V) => b.foldl (fun s p => s + (1 + vSpace p.2)) 0) ∘
            List.toArray)).sum) =
          (((mkBlocks w items).flatten).map fun p => 1 + vSpace p.2).sum := by
        rw [List.map_flatten, List.sum_flatten, List.map_map]
        congr 1
        refine List.map_congr_left fun blk _ => ?_
        simp only [Function.comp_def, array_foldl_add_eq_sum, Nat.zero_add]
      rw [hmap, flatten_mkBlocks hw h2w_lt, hsum_1 items]
    have hlevels_le :
        (mkXFastLevels w r (blockRep w items)).foldl
          (fun acc d => acc + d.wordSpace (fun _ => 2)) 0 ≤
        (w + 1) * (3 + 10 * r) := by
      unfold mkXFastLevels
      rw [array_foldl_add_eq_sum, Nat.zero_add, Array.toList_ofFn, List.map_ofFn, List.sum_ofFn]
      calc ∑ ℓ : Fin (w + 1),
            (StaticDict.build (2 ^ w)
              ((((List.range r).map fun j => blockRep w items j / 2 ^ (w - ℓ.1)).dedup).map
                fun pref =>
                  let js := (List.range r).filter fun j =>
                    decide (blockRep w items j / 2 ^ (w - ℓ.1) = pref)
                  (pref, (js.headD 0, js.getLastD 0)))).wordSpace (fun _ => 2)
          ≤ ∑ _ℓ : Fin (w + 1), (3 + 10 * r) := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            set prefs := ((List.range r).map fun j => blockRep w items j / 2 ^ (w - ℓ.1)).dedup
            set entries := prefs.map fun pref =>
              let js := (List.range r).filter fun j =>
                decide (blockRep w items j / 2 ^ (w - ℓ.1) = pref)
              (pref, (js.headD 0, js.getLastD 0))
            have hnodup : (entries.map Prod.fst).Nodup := by
              have hmap : entries.map Prod.fst = prefs := by
                simp [entries, List.map_map, Function.comp_def]
              rw [hmap]
              exact List.nodup_dedup _
            have hws := StaticDict.wordSpace_build_le (U := 2 ^ w) (fun _ : ℕ × ℕ => 2) hnodup
            have hlen : entries.length ≤ r := by
              calc entries.length = prefs.length := List.length_map _
                _ ≤ ((List.range r).map fun j => blockRep w items j / 2 ^ (w - ℓ.1)).length :=
                    List.Sublist.length_le (List.dedup_sublist _)
                _ = r := by simp
            have hsum2 : (entries.map fun _ => 2).sum = 2 * entries.length := by
              rw [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
            rw [hsum2] at hws
            omega
        _ = (w + 1) * (3 + 10 * r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hblk_size : ((mkBlocks w items).map List.toArray).toArray.size = r := by
      simp [mkBlocks, r]
    have hlvl_size : (mkXFastLevels w r (blockRep w items)).size = w + 1 := by
      simp [mkXFastLevels]
    have hr_le_k : r ≤ items.length := Nat.div_le_self items.length w
    have hwr_le : (w + 1) * r ≤ 2 * items.length := by
      have : (w + 1) * r = r * w + r := by ring
      omega
    have hw1_le : w + 1 ≤ items.length := by omega
    have hexp : (w + 1) * (3 + 10 * r) = 3 * (w + 1) + 10 * ((w + 1) * r) := by ring
    omega
  · simp only [hgt, ↓reduceIte, wordSpace]
    have hassoc : items.toArray.foldl (fun acc p => acc + 1 + vSpace p.2) 0 =
        items.toArray.foldl (fun acc p => acc + (1 + vSpace p.2)) 0 := by
      congr 1; funext acc p; omega
    rw [hassoc, array_foldl_add_eq_sum, Nat.zero_add, List.toList_toArray, hsum_1 items]
    omega

/-! ### Exact Correctness of `arrayPred`, `arraySucc`, `pred`, and `succ` -/

private theorem arr_fst_lt {arr : Array (ℕ × V)}
    (hsorted : (arr.toList.map Prod.fst).Pairwise (· < ·)) {i j : ℕ}
    (hi : i < arr.size) (hj : j < arr.size) (hij : i < j) :
    (arr[i]'hi).1 < (arr[j]'hj).1 := by
  have h := List.pairwise_iff_getElem.mp hsorted i j (by simpa using hi) (by simpa using hj) hij
  simpa [List.getElem_map] using h

private theorem arrayPred_spec {arr : Array (ℕ × V)}
    (hsorted : (arr.toList.map Prod.fst).Pairwise (· < ·)) (x : ℕ) :
    (∀ p, (arrayPred arr x).ret = some p ↔
        p ∈ arr.toList ∧ p.1 ≤ x ∧ ∀ q ∈ arr.toList, q.1 ≤ x → q.1 ≤ p.1) ∧
      ((arrayPred arr x).ret = none ↔ ∀ q ∈ arr.toList, x < q.1) := by
  have hanti : ∀ m m', 0 ≤ m → m ≤ m' → m' < arr.size →
      (if h : m' < arr.size then decide ((arr[m']'h).1 ≤ x) else false) = true →
      (if h : m < arr.size then decide ((arr[m]'h).1 ≤ x) else false) = true := by
    intro m m' _ hmm' hm' htrue
    have hm : m < arr.size := lt_of_le_of_lt hmm' hm'
    simp only [hm', hm, ↓reduceDIte, decide_eq_true_eq] at htrue ⊢
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact htrue
    · exact le_trans (le_of_lt (arr_fst_lt hsorted hm hm' hlt)) htrue
  have hspec := lowerBound_spec
    (fun m => if h : m < arr.size then decide ((arr[m]'h).1 ≤ x) else false) hanti
  set idx := lowerBound (fun m => if h : m < arr.size then decide ((arr[m]'h).1 ≤ x) else false)
    0 arr.size
  have hidx_le : idx ≤ arr.size := by simpa using hspec.2.1
  have hlt_idx : ∀ m (hm : m < idx), (arr[m]'(lt_of_lt_of_le hm hidx_le)).1 ≤ x := fun m hm => by
    have h := hspec.2.2.1 m (Nat.zero_le m) hm
    simpa [lt_of_lt_of_le hm hidx_le] using h
  have hge_idx : ∀ m (hm : m < arr.size), idx ≤ m → x < (arr[m]'hm).1 := fun m hm hge => by
    have h := hspec.2.2.2 m hge hm
    simpa [hm] using h
  have hret : (arrayPred arr x).ret =
      if h : 0 < idx ∧ idx - 1 < arr.size then some (arr[idx - 1]'h.2) else none := by
    unfold arrayPred; simp only [TimeM.ret_bind, lowerBoundTime_ret]; split_ifs <;> rfl
  rw [hret]
  constructor
  · intro p
    constructor
    · intro hsome
      split_ifs at hsome with h
      obtain rfl := Option.some.inj hsome
      refine ⟨Array.getElem_mem_toList h.2, hlt_idx (idx - 1) (by omega), fun q hq hqx => ?_⟩
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hq
      have hm' : m < arr.size := by simpa using hm
      have hmlt : m < idx := by
        by_contra hge
        have := hge_idx m hm' (Nat.le_of_not_lt hge); simp only [Array.getElem_toList] at hqx; omega
      rcases eq_or_lt_of_le (show m ≤ idx - 1 by omega) with rfl | hlt
      · simp
      · exact le_of_lt (arr_fst_lt hsorted hm' h.2 hlt)
    · rintro ⟨hp_mem, hpx, hmax⟩
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp_mem
      have hm' : m < arr.size := by simpa using hm
      have hmlt : m < idx := by
        by_contra hge
        have := hge_idx m hm' (Nat.le_of_not_lt hge); simp only [Array.getElem_toList] at hpx; omega
      have hpos : 0 < idx ∧ idx - 1 < arr.size := ⟨by omega, by omega⟩
      simp only [hpos, and_self, ↓reduceDIte, Option.some.injEq]
      have hmeq : m = idx - 1 := by
        rcases eq_or_lt_of_le (show m ≤ idx - 1 by omega) with heq | hlt
        · exact heq
        · exfalso
          have h1 := arr_fst_lt hsorted hm' hpos.2 hlt
          have h2 := hmax (arr[idx - 1]'hpos.2) (Array.getElem_mem_toList hpos.2)
            (hlt_idx (idx - 1) (by omega))
          simp only [Array.getElem_toList] at h2; omega
      subst hmeq; simp
  · constructor
    · intro hnone q hq
      split_ifs at hnone with h
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hq
      simpa using hge_idx m (by simpa using hm) (by omega)
    · intro hall
      have hidx0 : idx = 0 := by
        by_contra hne
        have hle := hlt_idx 0 (Nat.pos_of_ne_zero hne)
        have hgt := hall (arr[0]'(by omega)) (Array.getElem_mem_toList (by omega))
        omega
      simp [hidx0]

private theorem arraySucc_spec {arr : Array (ℕ × V)}
    (hsorted : (arr.toList.map Prod.fst).Pairwise (· < ·)) (x : ℕ) :
    (∀ p, (arraySucc arr x).ret = some p ↔
        p ∈ arr.toList ∧ x ≤ p.1 ∧ ∀ q ∈ arr.toList, x ≤ q.1 → p.1 ≤ q.1) ∧
      ((arraySucc arr x).ret = none ↔ ∀ q ∈ arr.toList, q.1 < x) := by
  have hanti : ∀ m m', 0 ≤ m → m ≤ m' → m' < arr.size →
      (if h : m' < arr.size then decide ((arr[m']'h).1 < x) else false) = true →
      (if h : m < arr.size then decide ((arr[m]'h).1 < x) else false) = true := by
    intro m m' _ hmm' hm' htrue
    have hm : m < arr.size := lt_of_le_of_lt hmm' hm'
    simp only [hm', hm, ↓reduceDIte, decide_eq_true_eq] at htrue ⊢
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact htrue
    · exact lt_trans (arr_fst_lt hsorted hm hm' hlt) htrue
  have hspec := lowerBound_spec
    (fun m => if h : m < arr.size then decide ((arr[m]'h).1 < x) else false) hanti
  set idx := lowerBound (fun m => if h : m < arr.size then decide ((arr[m]'h).1 < x) else false)
    0 arr.size
  have hidx_le : idx ≤ arr.size := by simpa using hspec.2.1
  have hlt_idx : ∀ m (hm : m < idx), (arr[m]'(lt_of_lt_of_le hm hidx_le)).1 < x := fun m hm => by
    have h := hspec.2.2.1 m (Nat.zero_le m) hm
    simpa [lt_of_lt_of_le hm hidx_le] using h
  have hge_idx : ∀ m (hm : m < arr.size), idx ≤ m → x ≤ (arr[m]'hm).1 := fun m hm hge => by
    have h := hspec.2.2.2 m hge hm
    simpa [hm] using h
  have hret : (arraySucc arr x).ret =
      if h : idx < arr.size then some (arr[idx]'h) else none := by
    unfold arraySucc; simp only [TimeM.ret_bind, lowerBoundTime_ret]; split_ifs <;> rfl
  rw [hret]
  constructor
  · intro p
    constructor
    · intro hsome
      split_ifs at hsome with h
      obtain rfl := Option.some.inj hsome
      refine ⟨Array.getElem_mem_toList h, hge_idx idx h le_rfl, fun q hq hqx => ?_⟩
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hq
      have hm' : m < arr.size := by simpa using hm
      have hmge : idx ≤ m := by
        by_contra hlt
        have := hlt_idx m (Nat.lt_of_not_le hlt); simp only [Array.getElem_toList] at hqx; omega
      rcases eq_or_lt_of_le hmge with rfl | hlt
      · simp
      · exact le_of_lt (arr_fst_lt hsorted h hm' hlt)
    · rintro ⟨hp_mem, hpx, hmin⟩
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp_mem
      have hm' : m < arr.size := by simpa using hm
      have hmge : idx ≤ m := by
        by_contra hlt
        have := hlt_idx m (Nat.lt_of_not_le hlt); simp only [Array.getElem_toList] at hpx; omega
      have hlt_sz : idx < arr.size := lt_of_le_of_lt hmge hm'
      simp only [hlt_sz, ↓reduceDIte, Option.some.injEq]
      have hmeq : m = idx := by
        rcases eq_or_lt_of_le hmge with heq | hlt
        · exact heq.symm
        · exfalso
          have h1 := arr_fst_lt hsorted hlt_sz hm' hlt
          have h2 := hmin (arr[idx]'hlt_sz) (Array.getElem_mem_toList hlt_sz)
            (hge_idx idx hlt_sz le_rfl)
          simp only [Array.getElem_toList] at h2; omega
      subst hmeq; simp
  · constructor
    · intro hnone q hq
      split_ifs at hnone with h
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hq
      have hm' : m < arr.size := by simpa using hm
      simpa using hlt_idx m (by omega)
    · intro hall
      have hidx_eq : idx = arr.size := by
        by_contra hne
        have hlt : idx < arr.size := by omega
        have hge := hge_idx idx hlt le_rfl
        have hlt' := hall (arr[idx]'hlt) (Array.getElem_mem_toList hlt)
        omega
      simp [hidx_eq]

private theorem lt_of_div_eq_of_bit_lt {a b k : ℕ}
    (hdiv : a / 2 ^ (k + 1) = b / 2 ^ (k + 1))
    (hbit : (a / 2 ^ k) % 2 < (b / 2 ^ k) % 2) : a < b := by
  have h1 : ∀ z, z / 2 ^ k = 2 * (z / 2 ^ (k + 1)) + (z / 2 ^ k) % 2 := fun z => by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]; have := Nat.div_add_mod (z / 2 ^ k) 2; omega
  have hlt_div : a / 2 ^ k < b / 2 ^ k := by have := h1 a; have := h1 b; omega
  have ha := Nat.div_add_mod a (2 ^ k); have hb := Nat.div_add_mod b (2 ^ k)
  have hmod_a := Nat.mod_lt a (Nat.pow_pos (by omega : 0 < 2) (n := k))
  have hmul : 2 ^ k * (a / 2 ^ k + 1) ≤ 2 ^ k * (b / 2 ^ k) := Nat.mul_le_mul_left _ hlt_div
  have hexp : 2 ^ k * (a / 2 ^ k + 1) = 2 ^ k * (a / 2 ^ k) + 2 ^ k := by ring
  omega

/-- Correctness of `xFastPredBlock` on `mkXFastLevels w r rep`. -/
private theorem xFastPredBlock_build_spec {w r : ℕ} (hr : 1 ≤ r)
    (rep : ℕ → ℕ) (hmono : ∀ j₁ j₂, j₁ < j₂ → j₂ < r → rep j₁ < rep j₂)
    (hbd : ∀ j < r, rep j < 2 ^ w) {x : ℕ} (hx : x < 2 ^ w) :
    (∀ jStar, (xFastPredBlock w (mkXFastLevels w r rep) x).ret = some jStar ↔
        jStar < r ∧ rep jStar ≤ x ∧ ∀ j < r, rep j ≤ x → j ≤ jStar) ∧
      ((xFastPredBlock w (mkXFastLevels w r rep) x).ret = none ↔ ∀ j < r, x < rep j) := by
  set levels := mkXFastLevels w r rep
  have hrep_le : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ < r → rep j₁ ≤ rep j₂ := fun j₁ j₂ hle h2 => by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hmono j₁ j₂ hlt h2)
  have hlookup : ∀ ℓ (hℓ : ℓ ≤ w) (pref : ℕ),
      ((levels[ℓ]'(by simp [levels, mkXFastLevels]; omega)).lookup pref).ret =
        if ∃ j < r, rep j / 2 ^ (w - ℓ) = pref then
          let js := (List.range r).filter fun j => decide (rep j / 2 ^ (w - ℓ) = pref)
          some (js.headD 0, js.getLastD 0)
        else none := by
    intro ℓ hℓ pref
    simp only [levels, mkXFastLevels, Array.getElem_ofFn]
    set prefs := ((List.range r).map fun j => rep j / 2 ^ (w - ℓ)).dedup
    set entries := prefs.map fun p =>
      let js := (List.range r).filter fun j => decide (rep j / 2 ^ (w - ℓ) = p)
      (p, (js.headD 0, js.getLastD 0))
    have hnodup : (entries.map Prod.fst).Nodup := by
      have : entries.map Prod.fst = prefs := by simp [entries, List.map_map, Function.comp_def]
      rw [this]; exact List.nodup_dedup _
    have hbd_e : ∀ e ∈ entries, e.1 < 2 ^ w := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hp)
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (hbd j (List.mem_range.mp hj))
    rw [StaticDict.lookup_build_eq hnodup hbd_e pref]
    by_cases hex : ∃ j < r, rep j / 2 ^ (w - ℓ) = pref
    · simp only [hex, ↓reduceIte]
      have hmem : pref ∈ prefs := by
        rw [List.mem_dedup, List.mem_map]
        obtain ⟨j, hj, hjp⟩ := hex
        exact ⟨j, List.mem_range.mpr hj, hjp⟩
      cases hf : entries.find? (fun e => decide (e.1 = pref)) with
      | none =>
        exfalso
        have hno := List.find?_eq_none.mp hf
          (pref, (((List.range r).filter fun j => decide (rep j / 2 ^ (w - ℓ) = pref)).headD 0,
            ((List.range r).filter fun j => decide (rep j / 2 ^ (w - ℓ) = pref)).getLastD 0))
          (List.mem_map.mpr ⟨pref, hmem, rfl⟩)
        simp at hno
      | some e =>
        have he_mem := List.mem_of_find?_eq_some hf
        have he_eq : e.1 = pref := by simpa using List.find?_some hf
        obtain ⟨p', _, rfl⟩ := List.mem_map.mp he_mem
        dsimp only at he_eq
        subst he_eq
        rfl
    · simp only [hex, ↓reduceIte]
      have hno : entries.find? (fun e => decide (e.1 = pref)) = none := by
        rw [List.find?_eq_none]
        intro e he hdec
        have he_eq : e.1 = pref := by simpa using hdec
        obtain ⟨p', hp', rfl⟩ := List.mem_map.mp he
        dsimp only at he_eq
        subst he_eq
        obtain ⟨j, hj, hjp⟩ := List.mem_map.mp (List.mem_dedup.mp hp')
        exact hex ⟨j, List.mem_range.mp hj, hjp⟩
      rw [hno]; rfl
  have hjs_spec : ∀ ℓ (hℓ : ℓ ≤ w) (pref : ℕ) (_hex : ∃ j < r, rep j / 2 ^ (w - ℓ) = pref),
      let js := (List.range r).filter fun j => decide (rep j / 2 ^ (w - ℓ) = pref)
      let jMin := js.headD 0
      let jMax := js.getLastD 0
      jMin < r ∧ jMax < r ∧ jMin ≤ jMax ∧
        rep jMin / 2 ^ (w - ℓ) = pref ∧ rep jMax / 2 ^ (w - ℓ) = pref ∧
        (∀ j < r, rep j / 2 ^ (w - ℓ) = pref ↔ jMin ≤ j ∧ j ≤ jMax) := by
    intro ℓ _ pref hex
    set js := (List.range r).filter fun j => decide (rep j / 2 ^ (w - ℓ) = pref)
    have hjs_pw : js.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hjs_ne : js ≠ [] := by
      obtain ⟨j, hj, hjp⟩ := hex
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [hjp]⟩)
    have hhead_mem : js.headD 0 ∈ js := by
      cases hjs : js with | nil => exact absurd hjs hjs_ne | cons _ _ => simp
    have hlast_mem : js.getLastD 0 ∈ js := by
      have hlast_eq : ∀ (l : List ℕ) (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
        intro l
        induction l with
        | nil => intro hl; exact absurd rfl hl
        | cons a t ih =>
          intro _
          cases t with
          | nil => rfl
          | cons b t' => simpa using ih (List.cons_ne_nil b t')
      rw [hlast_eq js hjs_ne]
      exact List.getLast_mem hjs_ne
    have hhead_le : ∀ j ∈ js, js.headD 0 ≤ j := by
      have hgen : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ j ∈ l, l.headD 0 ≤ j := by
        intro l hpw j hj
        cases l with
        | nil => simp at hj
        | cons a rest =>
          rw [List.pairwise_cons] at hpw
          rcases List.mem_cons.mp hj with rfl | hrest
          · exact le_rfl
          · exact le_of_lt (hpw.1 j hrest)
      exact hgen js hjs_pw
    have hle_last : ∀ j ∈ js, j ≤ js.getLastD 0 := by
      have hgen : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ j ∈ l, j ≤ l.getLastD 0 := by
        intro l hpw j hj
        have hlne : l ≠ [] := List.ne_nil_of_mem hj
        have hlast_idx : l.getLastD 0 = l[l.length - 1]'(by
            cases l with | nil => exact absurd rfl hlne | cons _ _ => simp) := by
          cases l with
          | nil => exact absurd rfl hlne
          | cons a rest => simp [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
        rw [hlast_idx]
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hj
        rcases eq_or_lt_of_le (show idx ≤ l.length - 1 by omega) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (List.pairwise_iff_getElem.mp hpw idx (l.length - 1) hidx (by omega) hlt)
      exact hgen js hjs_pw
    have hmin_lt : js.headD 0 < r := List.mem_range.mp (List.mem_filter.mp hhead_mem).1
    have hmax_lt : js.getLastD 0 < r := List.mem_range.mp (List.mem_filter.mp hlast_mem).1
    have hmin_eq : rep (js.headD 0) / 2 ^ (w - ℓ) = pref := by
      simpa using (List.mem_filter.mp hhead_mem).2
    have hmax_eq : rep (js.getLastD 0) / 2 ^ (w - ℓ) = pref := by
      simpa using (List.mem_filter.mp hlast_mem).2
    refine ⟨hmin_lt, hmax_lt, hhead_le _ hlast_mem, hmin_eq, hmax_eq, fun j hj => ?_⟩
    constructor
    · intro heq
      have hmem : j ∈ js := List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [heq]⟩
      exact ⟨hhead_le j hmem, hle_last j hmem⟩
    · rintro ⟨h1, h2⟩
      have ha : pref ≤ rep j / 2 ^ (w - ℓ) := hmin_eq ▸ Nat.div_le_div_right (hrep_le _ _ h1 hj)
      have hb : rep j / 2 ^ (w - ℓ) ≤ pref :=
        hmax_eq ▸ Nat.div_le_div_right (hrep_le _ _ h2 hmax_lt)
      omega
  let test : ℕ → Bool := fun ℓ =>
    if h : ℓ < levels.size then ((levels[ℓ]'h).lookup (x / 2 ^ (w - ℓ))).ret.isSome else false
  have htest_eq : ∀ ℓ ≤ w, test ℓ = true ↔ ∃ j < r, rep j / 2 ^ (w - ℓ) = x / 2 ^ (w - ℓ) := by
    intro ℓ hℓ
    have hlt : ℓ < levels.size := by simp [levels, mkXFastLevels]; omega
    simp only [test, hlt, ↓reduceDIte, hlookup ℓ hℓ]
    split_ifs with h <;> simp [h]
  have hanti : ∀ m m', 0 ≤ m → m ≤ m' → m' < w + 1 → test m' = true → test m = true := by
    intro m m' _ hmm' hm' htrue
    rw [htest_eq m (by omega)]
    obtain ⟨j, hj, hjm'⟩ := (htest_eq m' (by omega)).mp htrue
    refine ⟨j, hj, ?_⟩
    have hpow : 2 ^ (w - m) = 2 ^ (w - m') * 2 ^ (m' - m) := by rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hjm']
  have hspec := lowerBound_spec test hanti
  set ℓ₁ := lowerBound test 0 (w + 1)
  have h0_true : test 0 = true := by
    rw [htest_eq 0 (Nat.zero_le w)]
    refine ⟨0, hr, ?_⟩
    rw [Nat.sub_zero, Nat.div_eq_of_lt (hbd 0 hr), Nat.div_eq_of_lt hx]
  have hℓ₁_pos : 1 ≤ ℓ₁ := by
    by_contra h0
    have hℓ0 : ℓ₁ = 0 := by omega
    have hf := hspec.2.2.2 0 (by omega) (by omega)
    rw [h0_true] at hf; cases hf
  have hℓ₁_le : ℓ₁ ≤ w + 1 := by simpa using hspec.2.1
  set ℓ₀ := ℓ₁ - 1
  have hℓ₀_le : ℓ₀ ≤ w := by omega
  have hℓ₀_true : ∃ j < r, rep j / 2 ^ (w - ℓ₀) = x / 2 ^ (w - ℓ₀) :=
    (htest_eq ℓ₀ hℓ₀_le).mp (hspec.2.2.1 ℓ₀ (Nat.zero_le _) (by omega))
  have hℓ₀_succ_false : ℓ₀ < w → ∀ j < r, rep j / 2 ^ (w - (ℓ₀ + 1)) ≠ x / 2 ^ (w - (ℓ₀ + 1)) := by
    intro hlt j hj heq
    have ht : test (ℓ₀ + 1) = true := (htest_eq (ℓ₀ + 1) (by omega)).mpr ⟨j, hj, heq⟩
    have hf := hspec.2.2.2 (ℓ₀ + 1) (by omega) (by omega)
    rw [ht] at hf; cases hf
  set js := (List.range r).filter fun j => decide (rep j / 2 ^ (w - ℓ₀) = x / 2 ^ (w - ℓ₀))
  set jMin := js.headD 0
  set jMax := js.getLastD 0
  have hjs0 : jMin < r ∧ jMax < r ∧ jMin ≤ jMax ∧
      rep jMin / 2 ^ (w - ℓ₀) = x / 2 ^ (w - ℓ₀) ∧
      rep jMax / 2 ^ (w - ℓ₀) = x / 2 ^ (w - ℓ₀) ∧
      (∀ j < r, rep j / 2 ^ (w - ℓ₀) = x / 2 ^ (w - ℓ₀) ↔ jMin ≤ j ∧ j ≤ jMax) :=
    hjs_spec ℓ₀ hℓ₀_le (x / 2 ^ (w - ℓ₀)) hℓ₀_true
  obtain ⟨hjMin_lt, hjMax_lt, hjMin_le, hrepMin, hrepMax, hjs_iff⟩ := hjs0
  have hret_eq : (xFastPredBlock w levels x).ret =
      if ℓ₀ = w then some jMin
      else if (x / 2 ^ (w - ℓ₀ - 1)) % 2 = 1 then some jMax
      else if 0 < jMin then some (jMin - 1)
      else none := by
    unfold xFastPredBlock
    have hlb_eq : (lowerBoundTime (fun ℓ =>
        if h : ℓ < levels.size then
          Option.isSome <$> (levels[ℓ]'h).lookup (x / 2 ^ (w - ℓ))
        else ⟨false, 1⟩) 0 (w + 1)).ret = ℓ₁ := by
      rw [lowerBoundTime_ret]
      congr 1; funext ℓ
      dsimp only [test]
      split_ifs with h <;> simp
    have hℓ₀_sz : ℓ₀ < levels.size := by simp [levels, mkXFastLevels]; omega
    simp only [TimeM.ret_bind, hlb_eq]
    have hstep : (if hℓ : ℓ₀ < levels.size then do
        let res ← (levels[ℓ₀]'hℓ).lookup (x / 2 ^ (w - ℓ₀))
        match res with
        | none => ⟨none, 1⟩
        | some (a, b) =>
          if ℓ₀ = w then ⟨some a, 1⟩
          else if (x / 2 ^ (w - ℓ₀ - 1)) % 2 = 1 then ⟨some b, 1⟩
          else if 0 < a then ⟨some (a - 1), 1⟩
          else ⟨none, 1⟩
      else ⟨none, 1⟩).ret =
        if ℓ₀ = w then some jMin
        else if (x / 2 ^ (w - ℓ₀ - 1)) % 2 = 1 then some jMax
        else if 0 < jMin then some (jMin - 1)
        else none := by
      simp only [hℓ₀_sz, ↓reduceDIte, TimeM.ret_bind, hlookup ℓ₀ hℓ₀_le, hℓ₀_true, ↓reduceIte]
      split_ifs <;> rfl
    exact hstep
  rw [hret_eq]
  have hlt_of_j_lt_min : ∀ j < jMin, rep j < x := by
    intro j hj
    have hjr : j < r := lt_trans hj hjMin_lt
    have hle : rep j / 2 ^ (w - ℓ₀) ≤ x / 2 ^ (w - ℓ₀) :=
      hrepMin ▸ Nat.div_le_div_right (le_of_lt (hmono j jMin hj hjMin_lt))
    have hne : rep j / 2 ^ (w - ℓ₀) ≠ x / 2 ^ (w - ℓ₀) := fun heq => by
      have := (hjs_iff j hjr).mp heq; omega
    have hlt_d : rep j / 2 ^ (w - ℓ₀) < x / 2 ^ (w - ℓ₀) := lt_of_le_of_ne hle hne
    have h1 := Nat.div_add_mod (rep j) (2 ^ (w - ℓ₀))
    have h2 := Nat.div_add_mod x (2 ^ (w - ℓ₀))
    have hm1 := Nat.mod_lt (rep j) (Nat.pow_pos (by omega : 0 < 2) (n := w - ℓ₀))
    have hmul : 2 ^ (w - ℓ₀) * (rep j / 2 ^ (w - ℓ₀) + 1) ≤ 2 ^ (w - ℓ₀) * (x / 2 ^ (w - ℓ₀)) :=
      Nat.mul_le_mul_left _ hlt_d
    have hexp : 2 ^ (w - ℓ₀) * (rep j / 2 ^ (w - ℓ₀) + 1) =
        2 ^ (w - ℓ₀) * (rep j / 2 ^ (w - ℓ₀)) + 2 ^ (w - ℓ₀) := by ring
    omega
  have hgt_of_j_gt_max : ∀ j < r, jMax < j → x < rep j := by
    intro j hjr hj
    have hge : x / 2 ^ (w - ℓ₀) ≤ rep j / 2 ^ (w - ℓ₀) :=
      hrepMax ▸ Nat.div_le_div_right (le_of_lt (hmono jMax j hj hjr))
    have hne : rep j / 2 ^ (w - ℓ₀) ≠ x / 2 ^ (w - ℓ₀) := fun heq => by
      have := (hjs_iff j hjr).mp heq; omega
    have hlt_d : x / 2 ^ (w - ℓ₀) < rep j / 2 ^ (w - ℓ₀) := lt_of_le_of_ne hge (Ne.symm hne)
    have h1 := Nat.div_add_mod x (2 ^ (w - ℓ₀))
    have h2 := Nat.div_add_mod (rep j) (2 ^ (w - ℓ₀))
    have hm1 := Nat.mod_lt x (Nat.pow_pos (by omega : 0 < 2) (n := w - ℓ₀))
    have hmul : 2 ^ (w - ℓ₀) * (x / 2 ^ (w - ℓ₀) + 1) ≤ 2 ^ (w - ℓ₀) * (rep j / 2 ^ (w - ℓ₀)) :=
      Nat.mul_le_mul_left _ hlt_d
    have hexp : 2 ^ (w - ℓ₀) * (x / 2 ^ (w - ℓ₀) + 1) =
        2 ^ (w - ℓ₀) * (x / 2 ^ (w - ℓ₀)) + 2 ^ (w - ℓ₀) := by ring
    omega
  by_cases hℓw : ℓ₀ = w
  · simp only [hℓw, ↓reduceIte]
    have hrep_eq : rep jMin = x := by simpa [hℓw] using hrepMin
    constructor
    · intro jStar
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        refine ⟨hjMin_lt, le_of_eq hrep_eq, fun j hjr hjx => ?_⟩
        by_contra hgt
        have := hmono jMin j (Nat.lt_of_not_le hgt) hjr
        omega
      · rintro ⟨hjStar, hle, hmax⟩
        have h1 : jMin ≤ jStar := hmax jMin hjMin_lt (le_of_eq hrep_eq)
        have h2 : jStar ≤ jMin := by
          by_contra hgt
          have := hmono jMin jStar (Nat.lt_of_not_le hgt) hjStar
          omega
        omega
    · simp only [reduceCtorEq, false_iff, not_forall, not_lt]
      exact ⟨jMin, hjMin_lt, le_of_eq hrep_eq⟩
  · simp only [hℓw, ↓reduceIte]
    have hℓ_lt : ℓ₀ < w := by omega
    set k := w - ℓ₀ - 1
    have hk1 : w - ℓ₀ = k + 1 := by omega
    have hk0 : w - (ℓ₀ + 1) = k := by omega
    have hbit_opp : ∀ j, jMin ≤ j → j ≤ jMax → (rep j / 2 ^ k) % 2 ≠ (x / 2 ^ k) % 2 := by
      intro j h1 h2 heq
      have hjr : j < r := lt_of_le_of_lt h2 hjMax_lt
      have hdiv_same : rep j / 2 ^ (k + 1) = x / 2 ^ (k + 1) := by
        rw [← hk1]; exact (hjs_iff j hjr).mpr ⟨h1, h2⟩
      have hdiv_k : rep j / 2 ^ k = x / 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
        have hA := Nat.div_add_mod (rep j / 2 ^ k) 2
        have hB := Nat.div_add_mod (x / 2 ^ k) 2
        rw [Nat.div_div_eq_div_mul, ← hpow] at hA hB
        omega
      exact hℓ₀_succ_false hℓ_lt j hjr (by rw [hk0]; exact hdiv_k)
    by_cases hbit1 : (x / 2 ^ k) % 2 = 1
    · simp only [hbit1, ↓reduceIte]
      have hrepMax_lt : rep jMax < x := by
        have hne := hbit_opp jMax hjMin_le le_rfl
        have hmod2 : (rep jMax / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
        exact lt_of_div_eq_of_bit_lt (by rw [← hk1]; exact hrepMax) (by omega)
      constructor
      · intro jStar
        simp only [Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨hjMax_lt, le_of_lt hrepMax_lt, fun j hjr hjx => ?_⟩
          by_contra hgt
          have := hgt_of_j_gt_max j hjr (Nat.lt_of_not_le hgt)
          omega
        · rintro ⟨hjStar, hle, hmax⟩
          have h1 : jMax ≤ jStar := hmax jMax hjMax_lt (le_of_lt hrepMax_lt)
          have h2 : jStar ≤ jMax := by
            by_contra hgt
            have := hgt_of_j_gt_max jStar hjStar (Nat.lt_of_not_le hgt)
            omega
          omega
      · simp only [reduceCtorEq, false_iff, not_forall, not_lt]
        exact ⟨jMax, hjMax_lt, le_of_lt hrepMax_lt⟩
    · simp only [hbit1, ↓reduceIte]
      have hbit0 : (x / 2 ^ k) % 2 = 0 := by
        have := Nat.mod_lt (x / 2 ^ k) (by omega : 0 < 2); omega
      have hrepMin_gt : x < rep jMin := by
        have hne := hbit_opp jMin le_rfl hjMin_le
        have hmod2 : (rep jMin / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
        exact lt_of_div_eq_of_bit_lt (by rw [← hk1]; exact hrepMin.symm) (by omega)
      by_cases hpos : 0 < jMin
      · simp only [hpos, ↓reduceIte]
        have hprev_lt : rep (jMin - 1) < x := hlt_of_j_lt_min (jMin - 1) (by omega)
        constructor
        · intro jStar
          simp only [Option.some.injEq]
          constructor
          · rintro rfl
            refine ⟨by omega, le_of_lt hprev_lt, fun j hjr hjx => ?_⟩
            by_contra hgt
            have := hrep_le jMin j (by omega) hjr
            omega
          · rintro ⟨hjStar, hle, hmax⟩
            have h1 : jMin - 1 ≤ jStar := hmax (jMin - 1) (by omega) (le_of_lt hprev_lt)
            have h2 : jStar ≤ jMin - 1 := by
              by_contra hgt
              have := hrep_le jMin jStar (by omega) hjStar
              omega
            omega
        · simp only [reduceCtorEq, false_iff, not_forall, not_lt]
          exact ⟨jMin - 1, by omega, le_of_lt hprev_lt⟩
      · simp only [hpos, ↓reduceIte]
        have hmin0 : jMin = 0 := by omega
        have hall_gt : ∀ j < r, x < rep j := fun j hjr =>
          lt_of_lt_of_le hrepMin_gt (hrep_le jMin j (by omega) hjr)
        constructor
        · intro jStar
          simp only [reduceCtorEq, false_iff]
          rintro ⟨hjStar, hle, _⟩
          have := hall_gt jStar hjStar
          omega
        · simp only [true_iff]; exact hall_gt

private structure MkBlocksSpec {V : Type} (blks : List (List (ℕ × V))) (r : ℕ)
    (rep : ℕ → ℕ) : Prop where
  blks_len : blks.length = r
  r_ge_two : 2 ≤ r
  blk_pos : ∀ j (hj : j < r), 0 < (blks[j]'(by omega)).length
  blk_sorted : ∀ j (hj : j < r), ((blks[j]'(by omega)).map Prod.fst).Pairwise (· < ·)
  blk_head : ∀ j (hj : j < r), ∀ h0 : 0 < (blks[j]'(by omega)).length,
    ((blks[j]'(by omega))[0]'h0).1 = rep j
  rep_mono : ∀ j₁ j₂, j₁ < j₂ → j₂ < r → rep j₁ < rep j₂
  blk_bounds : ∀ j (hj : j < r), ∀ p ∈ blks[j]'(by omega),
    rep j ≤ p.1 ∧ (∀ _hlt : j + 1 < r, p.1 < rep (j + 1))

private theorem mkBlocks_props {w : ℕ} {items : List (ℕ × V)} (hw : 1 ≤ w)
    (hgt : 2 * w < items.length) (hsorted : (items.map Prod.fst).Pairwise (· < ·)) :
    MkBlocksSpec (mkBlocks w items) (items.length / w) (blockRep w items) := by
  set blks := mkBlocks w items
  set r := items.length / w
  set rep := blockRep w items
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hrw : r * w ≤ items.length := Nat.div_mul_le_self items.length w
  have hblks_len : blks.length = r := by simp [blks, mkBlocks, r]
  have hpw := List.pairwise_iff_getElem.mp hsorted
  have hmono_items : ∀ a b (ha : a < items.length) (hb : b < items.length),
      a < b → (items[a]'ha).1 < (items[b]'hb).1 := fun a b ha hb hab => by
    have h := hpw a b (by simpa using ha) (by simpa using hb) hab
    rwa [List.getElem_map, List.getElem_map] at h
  have hjw_lt : ∀ j < r, j * w < items.length := fun j hj => by
    have : (j + 1) * w ≤ r * w := Nat.mul_le_mul_right w hj
    nlinarith
  have hrep_eq : ∀ j (hj : j < r), rep j = (items[j * w]'(hjw_lt j hj)).1 := by
    intro j hj
    simp [rep, blockRep, hjw_lt j hj]
  have hblk_pos : ∀ j (hj : j < r), 0 < (blks[j]'(by omega)).length := by
    intro j hj
    simp only [blks, mkBlocks, List.getElem_map, List.getElem_range]
    split_ifs with hlast
    · rw [List.length_take, List.length_drop, lt_min_iff]
      have := hjw_lt j hj
      exact ⟨by omega, by omega⟩
    · rw [List.length_drop]
      have := hjw_lt j hj; omega
  have hblk_sorted : ∀ j (hj : j < r), ((blks[j]'(by omega)).map Prod.fst).Pairwise (· < ·) := by
    intro j hj
    simp only [blks, mkBlocks, List.getElem_map, List.getElem_range]
    split_ifs
    · rw [List.map_take, List.map_drop]
      exact hsorted.drop.take
    · rw [List.map_drop]
      exact hsorted.drop
  have hblk_head : ∀ j (hj : j < r), ∀ h0 : 0 < (blks[j]'(by omega)).length,
      ((blks[j]'(by omega))[0]'h0).1 = rep j := by
    intro j hj h0
    rw [hrep_eq j hj]
    simp only [blks, mkBlocks, List.getElem_map, List.getElem_range]
    split_ifs <;> simp
  have hrep_mono : ∀ j₁ j₂, j₁ < j₂ → j₂ < r → rep j₁ < rep j₂ := by
    intro j₁ j₂ h12 h2
    rw [hrep_eq j₁ (lt_trans h12 h2), hrep_eq j₂ h2]
    exact hmono_items (j₁ * w) (j₂ * w) (hjw_lt j₁ (lt_trans h12 h2)) (hjw_lt j₂ h2)
      (Nat.mul_lt_mul_of_pos_right h12 (by omega))
  have hblk_bounds : ∀ j (hj : j < r), ∀ p ∈ blks[j]'(by omega),
      rep j ≤ p.1 ∧ (∀ _hlt : j + 1 < r, p.1 < rep (j + 1)) := by
    intro j hj p hp
    simp only [blks, mkBlocks, List.getElem_map, List.getElem_range] at hp
    split_ifs at hp with hlast
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      have hkw : k < w := lt_of_lt_of_le hk (List.length_take_le _ _)
      have hidx_lt : j * w + k < items.length := by
        have hlen_d : (items.drop (j * w)).length = items.length - j * w := List.length_drop
        have : k < (items.drop (j * w)).length := by rw [List.length_take] at hk; omega
        omega
      have hget : ((items.drop (j * w)).take w)[k]'hk = items[j * w + k]'hidx_lt := by
        simp [List.getElem_take, List.getElem_drop]
      rw [hget, hrep_eq j hj]
      refine ⟨?_, fun hlt => ?_⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · exact le_of_lt (hmono_items (j * w) (j * w + k) (hjw_lt j hj) hidx_lt (by omega))
      · rw [hrep_eq (j + 1) hlt]
        have hlt_idx : j * w + k < (j + 1) * w := by
          have : (j + 1) * w = j * w + w := by ring
          omega
        exact hmono_items (j * w + k) ((j + 1) * w) hidx_lt (hjw_lt (j + 1) hlt) hlt_idx
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      have hidx_lt : j * w + k < items.length := by rw [List.length_drop] at hk; omega
      have hget : (items.drop (j * w))[k]'hk = items[j * w + k]'hidx_lt := List.getElem_drop
      rw [hget, hrep_eq j hj]
      refine ⟨?_, fun hlt => absurd hlt hlast⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · exact le_of_lt (hmono_items (j * w) (j * w + k) (hjw_lt j hj) hidx_lt (by omega))
  exact ⟨hblks_len, hr2, hblk_pos, hblk_sorted, hblk_head, hrep_mono, hblk_bounds⟩

private theorem mem_mkBlocks_iff {w : ℕ} {items : List (ℕ × V)} (hw : 1 ≤ w)
    (hgt : 2 * w < items.length) (p : ℕ × V) :
    p ∈ items ↔ ∃ (j : ℕ) (hj : j < items.length / w),
      p ∈ (mkBlocks w items)[j]'(by simpa [mkBlocks] using hj) := by
  have hflat : (mkBlocks w items).flatten = items := flatten_mkBlocks hw hgt
  constructor
  · intro hp
    rw [← hflat, List.mem_flatten] at hp
    obtain ⟨b, hb, hpb⟩ := hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact ⟨j, by simpa [mkBlocks] using hj, hpb⟩
  · rintro ⟨j, hj, hpb⟩
    rw [← hflat, List.mem_flatten]
    exact ⟨(mkBlocks w items)[j]'(by simpa [mkBlocks] using hj), List.getElem_mem _, hpb⟩

private theorem pairwise_fst_inj {items : List (ℕ × V)}
    (hsorted : (items.map Prod.fst).Pairwise (· < ·))
    {p₁ p₂ : ℕ × V} (h₁ : p₁ ∈ items) (h₂ : p₂ ∈ items) (hfst : p₁.1 = p₂.1) :
    p₁ = p₂ := by
  obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h₂
  have hi : i₁ = i₂ := by
    have hpw := List.pairwise_iff_getElem.mp hsorted
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hlt' := hpw i₁ i₂ (by simpa using hi₁) (by simpa using hi₂) hlt
      rw [List.getElem_map, List.getElem_map] at hlt'
      exact ne_of_lt hlt' hfst
    · have hlt' := hpw i₂ i₁ (by simpa using hi₂) (by simpa using hi₁) hlt
      rw [List.getElem_map, List.getElem_map] at hlt'
      exact ne_of_lt hlt' hfst.symm
  subst hi; rfl

/-- Exact correctness of `StaticYFast.pred`. -/
theorem pred_build_spec {w : ℕ} (hw : 1 ≤ w) {items : List (ℕ × V)}
    (hsorted : (items.map Prod.fst).Pairwise (· < ·)) (hbound : ∀ p ∈ items, p.1 < 2 ^ w) (x : ℕ) :
    (∀ p, ((build w items).pred x).ret = some p ↔
        p ∈ items ∧ p.1 ≤ x ∧ ∀ q ∈ items, q.1 ≤ x → q.1 ≤ p.1) ∧
      (((build w items).pred x).ret = none ↔ ∀ q ∈ items, x < q.1) := by
  unfold build
  by_cases hgt : 1 ≤ w ∧ 2 * w < items.length
  · simp only [hgt, and_self, ↓reduceIte, pred]
    set blks := mkBlocks w items
    set r := items.length / w
    set rep := blockRep w items
    obtain ⟨hblks_len, hr2, hblk_pos, hblk_sorted, hblk_head, hrep_mono, hblk_bounds⟩ :
        MkBlocksSpec blks r rep := mkBlocks_props hw hgt.2 hsorted
    have hmem_items_iff : ∀ p, p ∈ items ↔ ∃ (j : ℕ) (hj : j < r), p ∈ blks[j]'(by omega) :=
      mem_mkBlocks_iff hw hgt.2
    have hrep_bd : ∀ j < r, rep j < 2 ^ w := fun j hj => by
      have h0 := hblk_head j hj (hblk_pos j hj)
      have hmem : (blks[j]'(by omega))[0]'(hblk_pos j hj) ∈ items :=
        (hmem_items_iff _).mpr ⟨j, hj, List.getElem_mem _⟩
      rw [← h0]; exact hbound _ hmem
    by_cases hx : x < 2 ^ w
    · simp only [hx, ↓reduceIte, TimeM.ret_bind]
      obtain ⟨hxf_some, hxf_none⟩ := xFastPredBlock_build_spec (by omega) rep hrep_mono
        hrep_bd hx
      cases hxf : (xFastPredBlock w (mkXFastLevels w r rep) x).ret with
      | none =>
        have hall_rep : ∀ j < r, x < rep j := hxf_none.mp hxf
        have hall : ∀ q ∈ items, x < q.1 := by
          intro q hq
          obtain ⟨j, hj, hqb⟩ := (hmem_items_iff q).mp hq
          exact lt_of_lt_of_le (hall_rep j hj) (hblk_bounds j hj q hqb).1
        constructor
        · intro p; simp only [reduceCtorEq, false_iff]
          rintro ⟨hp, hpx, _⟩; have := hall p hp; omega
        · simp only [true_iff]; exact hall
      | some jStar =>
        obtain ⟨hjStar, hrep_le, hjStar_max⟩ := (hxf_some jStar).mp hxf
        have hj_sz : jStar < (blks.map List.toArray).toArray.size := by simp [hblks_len, hjStar]
        simp only [hj_sz, ↓reduceDIte]
        have hblk_eq : ((blks.map List.toArray).toArray[jStar]'hj_sz).toList =
            blks[jStar]'(by omega) := by simp
        obtain ⟨hap_some, hap_none⟩ := arrayPred_spec
          (arr := (blks.map List.toArray).toArray[jStar]'hj_sz)
          (by rw [hblk_eq]; exact hblk_sorted jStar hjStar) x
        have hno_above : ∀ q ∈ items, q.1 ≤ x →
            ∀ j' (hj' : j' < r), q ∈ blks[j']'(by omega) → j' ≤ jStar := by
          intro q _ hqx j' hj' hqb
          exact hjStar_max j' hj' (le_trans (hblk_bounds j' hj' q hqb).1 hqx)
        have hlt_below : ∀ j' (hj' : j' < jStar), ∀ q ∈ blks[j']'(by omega), q.1 < rep jStar := by
          intro j' hj' q hqb
          have h1 := (hblk_bounds j' (lt_trans hj' hjStar) q hqb).2 (by omega)
          rcases eq_or_lt_of_le (show j' + 1 ≤ jStar by omega) with heq | hlt
          · exact heq ▸ h1
          · exact lt_trans h1 (hrep_mono (j' + 1) jStar hlt hjStar)
        have hex_in_jStar : ∃ p ∈ blks[jStar]'(by omega), p.1 ≤ x :=
          ⟨(blks[jStar]'(by omega))[0]'(hblk_pos jStar hjStar), List.getElem_mem _,
            by rw [hblk_head jStar hjStar (hblk_pos jStar hjStar)]; exact hrep_le⟩
        constructor
        · intro p
          rw [hap_some p, hblk_eq]
          constructor
          · rintro ⟨hpb, hpx, hmax_b⟩
            refine ⟨(hmem_items_iff p).mpr ⟨jStar, hjStar, hpb⟩, hpx, fun q hq hqx => ?_⟩
            obtain ⟨j', hj', hqb⟩ := (hmem_items_iff q).mp hq
            have hjle := hno_above q hq hqx j' hj' hqb
            rcases eq_or_lt_of_le hjle with rfl | hlt
            · exact hmax_b q hqb hqx
            · exact le_trans (le_of_lt (hlt_below j' hlt q hqb)) (hblk_bounds jStar hjStar p hpb).1
          · rintro ⟨hp, hpx, hmax_all⟩
            obtain ⟨j', hj', hpb⟩ := (hmem_items_iff p).mp hp
            have hjle := hno_above p hp hpx j' hj' hpb
            have hjeq : j' = jStar := by
              rcases eq_or_lt_of_le hjle with heq | hlt
              · exact heq
              · exfalso
                obtain ⟨p0, hp0, hp0x⟩ := hex_in_jStar
                have h1 := hlt_below j' hlt p hpb
                have h2 := hmax_all p0 ((hmem_items_iff p0).mpr ⟨jStar, hjStar, hp0⟩) hp0x
                have h3 := (hblk_bounds jStar hjStar p0 hp0).1
                omega
            rcases hjeq with rfl
            exact ⟨hpb, hpx, fun q hqb hqx =>
              hmax_all q ((hmem_items_iff q).mpr ⟨j', hjStar, hqb⟩) hqx⟩
        · rw [hap_none, hblk_eq]
          constructor
          · intro hall; obtain ⟨p0, hp0, hp0x⟩ := hex_in_jStar; have := hall p0 hp0; omega
          · intro hall
            obtain ⟨p0, hp0, hp0x⟩ := hex_in_jStar
            have := hall p0 ((hmem_items_iff p0).mpr ⟨jStar, hjStar, hp0⟩); omega
    · simp only [hx, ↓reduceIte]
      have hb_pos : 0 < (blks.map List.toArray).toArray.size := by simp [hblks_len]; omega
      simp only [hb_pos, ↓reduceDIte]
      set lastBlk :=
        (blks.map List.toArray).toArray[(blks.map List.toArray).toArray.size - 1]'(by omega)
      have hlast_eq : lastBlk.toList = blks[r - 1]'(by omega) := by simp [lastBlk, hblks_len]
      have hl_pos : 0 < lastBlk.size := by
        rw [← Array.length_toList, hlast_eq]; exact hblk_pos (r - 1) (by omega)
      split_ifs with hl_pos'
      · set pLast := lastBlk[lastBlk.size - 1]'(by omega)
        have hpLast_blk : pLast ∈ blks[r - 1]'(by omega) := by
          rw [← hlast_eq]; exact Array.getElem_mem_toList _
        have hpLast_mem : pLast ∈ items := (hmem_items_iff pLast).mpr ⟨r - 1, by omega, hpLast_blk⟩
        have hpLast_le : pLast.1 ≤ x :=
          le_of_lt (lt_of_lt_of_le (hbound pLast hpLast_mem) (by omega))
        have hpLast_max : ∀ q ∈ items, q.1 ≤ pLast.1 := by
          intro q hq
          obtain ⟨j, hj, hqb⟩ := (hmem_items_iff q).mp hq
          rcases eq_or_lt_of_le (show j ≤ r - 1 by omega) with rfl | hlt
          · rw [← hlast_eq] at hqb
            obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hqb
            have hm' : m < lastBlk.size := by simpa using hm
            rcases eq_or_lt_of_le (show m ≤ lastBlk.size - 1 by omega) with heq | hltm
            · simp [pLast, heq]
            · have hpw := List.pairwise_iff_getElem.mp (hlast_eq ▸ hblk_sorted (r - 1) (by omega))
              have h := hpw m (lastBlk.size - 1) (by simpa using hm') (by simp; omega) hltm
              simpa [List.getElem_map, pLast] using le_of_lt h
          · have h1 := (hblk_bounds j hj q hqb).2 (by omega)
            have h2 : rep (j + 1) ≤ rep (r - 1) := by
              rcases eq_or_lt_of_le (show j + 1 ≤ r - 1 by omega) with heq | hlt'
              · exact le_of_eq (congrArg rep heq)
              · exact le_of_lt (hrep_mono (j + 1) (r - 1) hlt' (by omega))
            exact le_trans (le_of_lt h1)
              (le_trans h2 (hblk_bounds (r - 1) (by omega) pLast hpLast_blk).1)
        constructor
        · intro p
          simp only [Option.some.injEq]
          constructor
          · rintro rfl; exact ⟨hpLast_mem, hpLast_le, fun q hq _ => hpLast_max q hq⟩
          · rintro ⟨hp, _, hmax⟩
            exact (pairwise_fst_inj hsorted hp hpLast_mem
              (le_antisymm (hpLast_max p hp) (hmax pLast hpLast_mem hpLast_le))).symm
        · simp only [false_iff, not_forall, not_lt]
          exact ⟨pLast, hpLast_mem, hpLast_le⟩
      · exact absurd hl_pos hl_pos'
  · simp only [hgt, ↓reduceIte, pred]
    simpa using arrayPred_spec (arr := items.toArray) (by simpa using hsorted) x

/-- Exact correctness of `StaticYFast.succ`. -/
theorem succ_build_spec {w : ℕ} (hw : 1 ≤ w) {items : List (ℕ × V)}
    (hsorted : (items.map Prod.fst).Pairwise (· < ·)) (hbound : ∀ p ∈ items, p.1 < 2 ^ w) (x : ℕ) :
    (∀ p, ((build w items).succ x).ret = some p ↔
        p ∈ items ∧ x ≤ p.1 ∧ ∀ q ∈ items, x ≤ q.1 → p.1 ≤ q.1) ∧
      (((build w items).succ x).ret = none ↔ ∀ q ∈ items, q.1 < x) := by
  unfold build
  by_cases hgt : 1 ≤ w ∧ 2 * w < items.length
  · simp only [hgt, and_self, ↓reduceIte, succ]
    set blks := mkBlocks w items
    set r := items.length / w
    set rep := blockRep w items
    obtain ⟨hblks_len, hr2, hblk_pos, hblk_sorted, hblk_head, hrep_mono, hblk_bounds⟩ :
        MkBlocksSpec blks r rep := mkBlocks_props hw hgt.2 hsorted
    have hmem_items_iff : ∀ p, p ∈ items ↔ ∃ (j : ℕ) (hj : j < r), p ∈ blks[j]'(by omega) :=
      mem_mkBlocks_iff hw hgt.2
    have hrep_bd : ∀ j < r, rep j < 2 ^ w := fun j hj => by
      have h0 := hblk_head j hj (hblk_pos j hj)
      have hmem : (blks[j]'(by omega))[0]'(hblk_pos j hj) ∈ items :=
        (hmem_items_iff _).mpr ⟨j, hj, List.getElem_mem _⟩
      rw [← h0]; exact hbound _ hmem
    have huniq_min : ∀ p₁ ∈ items, ∀ p₂ ∈ items, p₁.1 = p₂.1 → p₁ = p₂ :=
      fun _ h₁ _ h₂ hfst => pairwise_fst_inj hsorted h₁ h₂ hfst
    by_cases hx : x < 2 ^ w
    · simp only [hx, ↓reduceIte, TimeM.ret_bind]
      obtain ⟨hxf_some, hxf_none⟩ := xFastPredBlock_build_spec (by omega) rep hrep_mono
        hrep_bd hx
      cases hxf : (xFastPredBlock w (mkXFastLevels w r rep) x).ret with
      | none =>
        have hall_rep : ∀ j < r, x < rep j := hxf_none.mp hxf
        have hb0 : 0 < (blks.map List.toArray).toArray.size := by simp [hblks_len]; omega
        simp only [hb0, ↓reduceDIte]
        set b0 := (blks.map List.toArray).toArray[0]'hb0
        have hb0_eq : b0.toList = blks[0]'(by omega) := by simp [b0]
        have h0_pos : 0 < b0.size := by
          rw [← Array.length_toList, hb0_eq]; exact hblk_pos 0 (by omega)
        simp only [h0_pos, ↓reduceDIte]
        set p0 := b0[0]'h0_pos
        have hp0_blk : p0 ∈ blks[0]'(by omega) := by rw [← hb0_eq]; exact Array.getElem_mem_toList _
        have hp0_mem : p0 ∈ items := (hmem_items_iff p0).mpr ⟨0, by omega, hp0_blk⟩
        have hp0_fst : p0.1 = rep 0 := by
          have : p0 = (blks[0]'(by omega))[0]'(hblk_pos 0 (by omega)) := by simp [p0, b0]
          rw [this]; exact hblk_head 0 (by omega) (hblk_pos 0 (by omega))
        have hp0_ge : x ≤ p0.1 := le_of_lt (hp0_fst ▸ hall_rep 0 (by omega))
        have hp0_min : ∀ q ∈ items, p0.1 ≤ q.1 := by
          intro q hq
          obtain ⟨j, hj, hqb⟩ := (hmem_items_iff q).mp hq
          have hj0 : rep 0 ≤ rep j := by
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · exact le_rfl
            · exact le_of_lt (hrep_mono 0 j hjpos hj)
          rw [hp0_fst]; exact le_trans hj0 (hblk_bounds j hj q hqb).1
        constructor
        · intro p
          simp only [Option.some.injEq]
          constructor
          · rintro rfl; exact ⟨hp0_mem, hp0_ge, fun q hq _ => hp0_min q hq⟩
          · rintro ⟨hp, _, hmin⟩
            exact (huniq_min p hp p0 hp0_mem
              (le_antisymm (hmin p0 hp0_mem hp0_ge) (hp0_min p hp))).symm
        · simp only [reduceCtorEq, false_iff, not_forall, not_lt]
          exact ⟨p0, hp0_mem, hp0_ge⟩
      | some jStar =>
        obtain ⟨hjStar, hrep_le, hjStar_max⟩ := (hxf_some jStar).mp hxf
        have hj_sz : jStar < (blks.map List.toArray).toArray.size := by simp [hblks_len, hjStar]
        simp only [hj_sz, ↓reduceDIte, TimeM.ret_bind]
        have hblk_eq : ((blks.map List.toArray).toArray[jStar]'hj_sz).toList =
            blks[jStar]'(by omega) := by simp
        obtain ⟨has_some, has_none⟩ := arraySucc_spec
          (arr := (blks.map List.toArray).toArray[jStar]'hj_sz)
          (by rw [hblk_eq]; exact hblk_sorted jStar hjStar) x
        have hbelow_lt : ∀ j' (hj' : j' < jStar), ∀ q ∈ blks[j']'(by omega), q.1 < x := by
          intro j' hj' q hqb
          have h1 := (hblk_bounds j' (lt_trans hj' hjStar) q hqb).2 (by omega)
          have h2 : rep (j' + 1) ≤ rep jStar := by
            rcases eq_or_lt_of_le (show j' + 1 ≤ jStar by omega) with heq | hlt
            · exact le_of_eq (congrArg rep heq)
            · exact le_of_lt (hrep_mono (j' + 1) jStar hlt hjStar)
          exact lt_of_lt_of_le h1 (le_trans h2 hrep_le)
        have habove_gt : ∀ j' (hj' : j' < r), jStar < j' → ∀ q ∈ blks[j']'(by omega),
            rep (jStar + 1) ≤ q.1 ∧ x < q.1 := by
          intro j' hj' hlt q hqb
          have hge1 : rep (jStar + 1) ≤ rep j' := by
            rcases eq_or_lt_of_le (show jStar + 1 ≤ j' by omega) with heq | hlt'
            · exact le_of_eq (congrArg rep heq)
            · exact le_of_lt (hrep_mono (jStar + 1) j' hlt' hj')
          have hrep1_gt : x < rep (jStar + 1) := by
            by_contra hle
            have := hjStar_max (jStar + 1) (by omega) (Nat.le_of_not_lt hle)
            omega
          have hqge := (hblk_bounds j' hj' q hqb).1
          exact ⟨le_trans hge1 hqge, lt_of_lt_of_le hrep1_gt (le_trans hge1 hqge)⟩
        cases hres : (arraySucc ((blks.map List.toArray).toArray[jStar]'hj_sz) x).ret with
        | some ans =>
          obtain ⟨hans_b, hans_x, hans_min⟩ := (has_some ans).mp hres
          rw [hblk_eq] at hans_b hans_min
          have hans_mem : ans ∈ items := (hmem_items_iff ans).mpr ⟨jStar, hjStar, hans_b⟩
          have hans_min_all : ∀ q ∈ items, x ≤ q.1 → ans.1 ≤ q.1 := by
            intro q hq hqx
            obtain ⟨j', hj', hqb⟩ := (hmem_items_iff q).mp hq
            rcases lt_trichotomy j' jStar with hlt | rfl | hgt'
            · exfalso; have := hbelow_lt j' hlt q hqb; omega
            · exact hans_min q hqb hqx
            · exact le_trans (le_of_lt ((hblk_bounds jStar hjStar ans hans_b).2 (by omega)))
                (habove_gt j' hj' hgt' q hqb).1
          constructor
          · intro p
            simp only [Option.some.injEq]
            constructor
            · rintro rfl; exact ⟨hans_mem, hans_x, hans_min_all⟩
            · rintro ⟨hp, hpx, hmin⟩
              exact (huniq_min p hp ans hans_mem
                (le_antisymm (hmin ans hans_mem hans_x) (hans_min_all p hp hpx))).symm
          · simp only [reduceCtorEq, false_iff, not_forall, not_lt]
            exact ⟨ans, hans_mem, hans_x⟩
        | none =>
          have hall_jStar : ∀ q ∈ blks[jStar]'(by omega), q.1 < x := by
            have := has_none.mp hres; rwa [hblk_eq] at this
          by_cases hj1 : jStar + 1 < (blks.map List.toArray).toArray.size
          · simp only [hj1, ↓reduceDIte]
            have hj1r : jStar + 1 < r := by simpa [hblks_len] using hj1
            set bnext := (blks.map List.toArray).toArray[jStar + 1]'hj1
            have hbnext_eq : bnext.toList = blks[jStar + 1]'(by omega) := by simp [bnext]
            have h0_pos : 0 < bnext.size := by
              rw [← Array.length_toList, hbnext_eq]; exact hblk_pos (jStar + 1) hj1r
            simp only [h0_pos, ↓reduceDIte]
            set pNext := bnext[0]'h0_pos
            have hpNext_blk : pNext ∈ blks[jStar + 1]'(by omega) := by
              rw [← hbnext_eq]; exact Array.getElem_mem_toList _
            have hpNext_mem : pNext ∈ items :=
              (hmem_items_iff pNext).mpr ⟨jStar + 1, hj1r, hpNext_blk⟩
            have hpNext_fst : pNext.1 = rep (jStar + 1) := by
              have : pNext = (blks[jStar + 1]'(by omega))[0]'(hblk_pos (jStar + 1) hj1r) := by
                simp [pNext, bnext]
              rw [this]; exact hblk_head (jStar + 1) hj1r (hblk_pos (jStar + 1) hj1r)
            have hpNext_ge : x ≤ pNext.1 :=
              le_of_lt (habove_gt (jStar + 1) hj1r (by omega) pNext hpNext_blk).2
            have hpNext_min : ∀ q ∈ items, x ≤ q.1 → pNext.1 ≤ q.1 := by
              intro q hq hqx
              obtain ⟨j', hj', hqb⟩ := (hmem_items_iff q).mp hq
              rcases lt_trichotomy j' jStar with hlt | rfl | hgt'
              · exfalso; have := hbelow_lt j' hlt q hqb; omega
              · exfalso; have := hall_jStar q hqb; omega
              · rw [hpNext_fst]; exact (habove_gt j' hj' hgt' q hqb).1
            constructor
            · intro p
              simp only [Option.some.injEq]
              constructor
              · rintro rfl; exact ⟨hpNext_mem, hpNext_ge, hpNext_min⟩
              · rintro ⟨hp, hpx, hmin⟩
                exact (huniq_min p hp pNext hpNext_mem
                  (le_antisymm (hmin pNext hpNext_mem hpNext_ge) (hpNext_min p hp hpx))).symm
            · simp only [reduceCtorEq, false_iff, not_forall, not_lt]
              exact ⟨pNext, hpNext_mem, hpNext_ge⟩
          · simp only [hj1, ↓reduceDIte]
            have hj_last : jStar + 1 = r := by simp [hblks_len] at hj1; omega
            have hall_lt : ∀ q ∈ items, q.1 < x := by
              intro q hq
              obtain ⟨j', hj', hqb⟩ := (hmem_items_iff q).mp hq
              rcases eq_or_lt_of_le (show j' ≤ jStar by omega) with rfl | hlt
              · exact hall_jStar q hqb
              · exact hbelow_lt j' hlt q hqb
            constructor
            · intro p; simp only [reduceCtorEq, false_iff]
              rintro ⟨hp, hpx, _⟩; have := hall_lt p hp; omega
            · simp only [true_iff]; exact hall_lt
    · simp only [hx, ↓reduceIte]
      have hall_lt : ∀ q ∈ items, q.1 < x := fun q hq => lt_of_lt_of_le (hbound q hq) (by omega)
      constructor
      · intro p; simp only [reduceCtorEq, false_iff]
        rintro ⟨hp, hpx, _⟩; have := hall_lt p hp; omega
      · simp only [true_iff]; exact hall_lt
  · simp only [hgt, ↓reduceIte, succ]
    simpa using arraySucc_spec (arr := items.toArray) (by simpa using hsorted) x

end StaticYFast

end Papers.arxiv_2410_00209
