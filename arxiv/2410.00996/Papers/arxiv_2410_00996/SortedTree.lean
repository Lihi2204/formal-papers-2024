module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Kasper Green Larsen, André
   Nusser, Eva Rotenberg, Yanheng Wang, "Approximating Klee's Measure Problem and a Lower Bound
   for Union Volume Estimation", arXiv:2410.00996, https://arxiv.org/abs/2410.00996. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00996.Defs

import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Ring

/-!
# Extended-Real Boxes, Merge Sort, and Balanced Endpoint Trees

This module provides the `EReal` box representation, step-counted merge sort, and balanced binary
search tree (`SortedTree`) used by the multi-level segment trees of
`Papers.arxiv_2410_00996.SegmentTree` (Lemmas 1 and 4 of `arXiv:2410.00996`).

## Main definitions

* `Papers.arxiv_2410_00996.ERealBox`: closed axis-aligned box in `EReal^k`.
* `Papers.arxiv_2410_00996.mergeSortEReal`: step-counted `O(L log L)` merge sort on `List EReal`.
* `Papers.arxiv_2410_00996.SortedTree`: balanced endpoint BST supporting `O(log L)` elementary
  interval rank queries (`elemIdx`) with duplicates.
-/

public section

namespace Papers.arxiv_2410_00996

/-! ## Closed boxes in `EReal^k` -/

/-- An axis-aligned closed box in `EReal^k`, allowing `-∞` endpoints as used in Lemma 1
(`O_j^+ = O_j × (-∞, j]`, `main-arxiv.tex:421`). -/
@[ext]
structure ERealBox (k : ℕ) where
  /-- Lower coordinates in `EReal`. -/
  lower : Fin k → EReal
  /-- Upper coordinates in `EReal`. -/
  upper : Fin k → EReal

namespace ERealBox

/-- Membership `x ∈ B` in `EReal^k`. -/
def mem {k : ℕ} (B : ERealBox k) (x : Fin k → EReal) : Prop :=
  ∀ j : Fin k, B.lower j ≤ x j ∧ x j ≤ B.upper j

/-- Coordinatewise characterization of `ERealBox.mem`. -/
theorem mem_iff {k : ℕ} {B : ERealBox k} {x : Fin k → EReal} :
    B.mem x ↔ ∀ j : Fin k, B.lower j ≤ x j ∧ x j ≤ B.upper j := by rfl

/-- Projection of a `(k + 1)`-dimensional box onto its last `k` coordinates. -/
def tail {k : ℕ} (B : ERealBox (k + 1)) : ERealBox k where
  lower j := B.lower j.succ
  upper j := B.upper j.succ

/-- Membership in `B : ERealBox (k + 1)` splits into coordinate `0` and `B.tail`. -/
theorem mem_succ_iff {k : ℕ} {B : ERealBox (k + 1)} {x : Fin (k + 1) → EReal} :
    B.mem x ↔ (B.lower 0 ≤ x 0 ∧ x 0 ≤ B.upper 0) ∧ B.tail.mem (fun j ↦ x j.succ) := by
  constructor
  · intro h; exact ⟨h 0, fun j ↦ h j.succ⟩
  · rintro ⟨h0, ht⟩ j; exact Fin.cases h0 (fun i ↦ ht i) j

end ERealBox

/-! ## Step-counted merge sort on `List EReal` -/

private noncomputable def mergeEReal : List EReal → List EReal → List EReal × ℕ
  | [], ys => (ys, 1)
  | xs, [] => (xs, 1)
  | x :: xs, y :: ys =>
      if x ≤ y then
        let res := mergeEReal xs (y :: ys)
        (x :: res.1, res.2 + 1)
      else
        let res := mergeEReal (x :: xs) ys
        (y :: res.1, res.2 + 1)

private theorem mergeEReal_steps (xs ys : List EReal) :
    (mergeEReal xs ys).2 ≤ xs.length + ys.length + 1 := by
  match xs, ys with
  | [], ys => simp [mergeEReal]
  | x :: xs, [] => simp [mergeEReal]
  | x :: xs, y :: ys =>
      simp only [mergeEReal]
      split_ifs
      · have ih := mergeEReal_steps xs (y :: ys)
        simp only [List.length_cons] at ih ⊢; omega
      · have ih := mergeEReal_steps (x :: xs) ys
        simp only [List.length_cons] at ih ⊢; omega
termination_by xs.length + ys.length

private theorem mergeEReal_perm (xs ys : List EReal) :
    (mergeEReal xs ys).1.Perm (xs ++ ys) := by
  match xs, ys with
  | [], ys => simp [mergeEReal]
  | x :: xs, [] => simp [mergeEReal]
  | x :: xs, y :: ys =>
      simp only [mergeEReal]
      split_ifs
      · exact (mergeEReal_perm xs (y :: ys)).cons x
      · have h1 := (mergeEReal_perm (x :: xs) ys).cons y
        have h2 : (y :: (x :: xs ++ ys)).Perm (x :: xs ++ y :: ys) := by
          simpa [List.cons_append] using (List.perm_middle (l₁ := x :: xs) (a := y) (l₂ := ys)).symm
        exact h1.trans h2
termination_by xs.length + ys.length

private theorem mergeEReal_pairwise {xs ys : List EReal}
    (hxs : xs.Pairwise (· ≤ ·)) (hys : ys.Pairwise (· ≤ ·)) :
    (mergeEReal xs ys).1.Pairwise (· ≤ ·) := by
  match xs, ys with
  | [], ys => simpa [mergeEReal] using hys
  | x :: xs, [] => simpa [mergeEReal] using hxs
  | x :: xs, y :: ys =>
      simp only [mergeEReal]
      split_ifs with hxy
      · have hxs' := List.pairwise_cons.mp hxs
        refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, mergeEReal_pairwise hxs'.2 hys⟩
        rcases List.mem_append.mp ((mergeEReal_perm xs (y :: ys)).subset hz) with hzx | hzy
        · exact hxs'.1 z hzx
        · rcases List.mem_cons.mp hzy with rfl | hzy'
          · exact hxy
          · exact hxy.trans ((List.pairwise_cons.mp hys).1 z hzy')
      · have hyx : y ≤ x := (not_le.mp hxy).le
        have hys' := List.pairwise_cons.mp hys
        refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, mergeEReal_pairwise hxs hys'.2⟩
        rcases List.mem_append.mp ((mergeEReal_perm (x :: xs) ys).subset hz) with hzx | hzy
        · rcases List.mem_cons.mp hzx with rfl | hzx'
          · exact hyx
          · exact hyx.trans ((List.pairwise_cons.mp hxs).1 z hzx')
        · exact hys'.1 z hzy
termination_by xs.length + ys.length

/-- Step-counted merge sort on `List EReal`, returning `(sortedList, steps)`. -/
noncomputable def mergeSortEReal (l : List EReal) : List EReal × ℕ :=
  if l.length ≤ 1 then
    (l, 1)
  else
    let mid := l.length / 2
    let p1 := mergeSortEReal (l.take mid)
    let p2 := mergeSortEReal (l.drop mid)
    let m := mergeEReal p1.1 p2.1
    (m.1, p1.2 + p2.2 + m.2 + l.length)
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-- `mergeSortEReal` returns a permutation of its input list. -/
theorem mergeSortEReal_perm (l : List EReal) :
    (mergeSortEReal l).1.Perm l := by
  unfold mergeSortEReal
  split_ifs with h
  · exact List.Perm.refl l
  · have h1 := mergeSortEReal_perm (l.take (l.length / 2))
    have h2 := mergeSortEReal_perm (l.drop (l.length / 2))
    have hm := mergeEReal_perm (mergeSortEReal (l.take (l.length / 2))).1
      (mergeSortEReal (l.drop (l.length / 2))).1
    exact (hm.trans (h1.append h2)).trans (by rw [List.take_append_drop])
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-- `mergeSortEReal` outputs a sorted (`Pairwise (· ≤ ·)`) list. -/
theorem mergeSortEReal_pairwise (l : List EReal) :
    (mergeSortEReal l).1.Pairwise (· ≤ ·) := by
  unfold mergeSortEReal
  split_ifs with h
  · cases l with
    | nil => simp
    | cons a t => cases t with | nil => simp | cons b u => simp at h
  · exact mergeEReal_pairwise (mergeSortEReal_pairwise _) (mergeSortEReal_pairwise _)
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

private theorem mergeSortEReal_steps_le_clog (l : List EReal) :
    (mergeSortEReal l).2 ≤ 4 * l.length * (Nat.clog 2 l.length + 1) + 1 := by
  unfold mergeSortEReal
  by_cases h : l.length ≤ 1
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]
    let m := l.length / 2
    have hm1 : (l.take m).length = m := by simp [m]; omega
    have hm2 : (l.drop m).length = l.length - m := by simp [m]
    have hrec := Nat.clog_of_one_lt one_lt_two (show 1 < l.length by omega)
    have hcl1 : Nat.clog 2 m + 1 ≤ Nat.clog 2 l.length := by
      rw [hrec]
      exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by dsimp only [m]; omega)) 1
    have hcl2 : Nat.clog 2 (l.length - m) + 1 ≤ Nat.clog 2 l.length := by
      rw [hrec]
      exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by dsimp only [m]; omega)) 1
    have ih1 := mergeSortEReal_steps_le_clog (l.take m)
    have ih2 := mergeSortEReal_steps_le_clog (l.drop m)
    rw [hm1] at ih1
    rw [hm2] at ih2
    have hmp1 : (mergeSortEReal (l.take m)).1.length = m := by
      rw [(mergeSortEReal_perm _).length_eq, hm1]
    have hmp2 : (mergeSortEReal (l.drop m)).1.length = l.length - m := by
      rw [(mergeSortEReal_perm _).length_eq, hm2]
    have hmsteps := mergeEReal_steps (mergeSortEReal (l.take m)).1 (mergeSortEReal (l.drop m)).1
    rw [hmp1, hmp2] at hmsteps
    have hbound1 : (mergeSortEReal (l.take m)).2 ≤ 4 * m * Nat.clog 2 l.length + 1 :=
      ih1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (4 * m) hcl1) 1)
    have hbound2 : (mergeSortEReal (l.drop m)).2 ≤
        4 * (l.length - m) * Nat.clog 2 l.length + 1 :=
      ih2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (4 * (l.length - m)) hcl2) 1)
    have hsum_mul : 4 * m * Nat.clog 2 l.length +
        4 * (l.length - m) * Nat.clog 2 l.length =
        4 * l.length * Nat.clog 2 l.length := by
      have hadd : m + (l.length - m) = l.length := by dsimp only [m]; omega
      calc _ = 4 * (m + (l.length - m)) * Nat.clog 2 l.length := by ring
        _ = 4 * l.length * Nat.clog 2 l.length := by rw [hadd]
    have h4 : 4 * l.length * (Nat.clog 2 l.length + 1) =
        4 * l.length * Nat.clog 2 l.length + 4 * l.length := by ring
    dsimp only [m] at hbound1 hbound2 hmsteps hsum_mul
    omega
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-- `mergeSortEReal` runs in `O(L log L)` steps. -/
theorem mergeSortEReal_steps_le (l : List EReal) :
    (mergeSortEReal l).2 ≤ 4 * l.length * (Nat.clog 2 (l.length + 1) + 1) + 1 :=
  (mergeSortEReal_steps_le_clog l).trans <|
    Nat.add_le_add_right
      (Nat.mul_le_mul_left (4 * l.length)
        (Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.le_succ l.length)) 1)) 1

/-! ## Balanced sorted endpoint trees (`SortedTree`) -/

/-- Balanced binary search tree over a sorted list of `EReal` endpoints, supporting exact
`O(log L)` rank queries (`countLt` and `countLe`) even in the presence of duplicate endpoints. -/
inductive SortedTree : Type
  | empty : SortedTree
  | node (val : EReal) (left right : SortedTree) (size : ℕ) : SortedTree

namespace SortedTree

/-- In-order traversal of `SortedTree`. -/
def toList : SortedTree → List EReal
  | .empty => []
  | .node v l r _ => l.toList ++ [v] ++ r.toList

/-- Stored node count. -/
def sz : SortedTree → ℕ
  | .empty => 0
  | .node _ _ _ s => s

/-- Tree height. -/
def height : SortedTree → ℕ
  | .empty => 0
  | .node _ l r _ => 1 + max l.height r.height

/-- Size invariant: every subtree caches its exact `toList.length`. -/
def ValidSize : SortedTree → Prop
  | .empty => True
  | .node _ l r s => s = l.toList.length + 1 + r.toList.length ∧ l.ValidSize ∧ r.ValidSize

private theorem sz_eq_length {t : SortedTree} (h : t.ValidSize) : t.sz = t.toList.length := by
  cases t with
  | empty => rfl
  | node v l r s => simp only [sz, toList, List.length_append, List.length_singleton]; exact h.1

/-- Build a balanced `SortedTree` from a sorted list of endpoints, returning `(tree, steps)`. -/
def build (l : List EReal) : SortedTree × ℕ :=
  if l.length = 0 then (.empty, 1)
  else
    let mid := l.length / 2
    match hdrop : l.drop mid with
    | [] => (.empty, 1)
    | v :: rs =>
        let pL := build (l.take mid)
        let pR := build rs
        (.node v pL.1 pR.1 l.length, pL.2 + pR.2 + l.length + 1)
termination_by l.length
decreasing_by
  · simp only [List.length_take]; omega
  · have hlen := congrArg List.length hdrop
    simp only [List.length_drop, List.length_cons] at hlen; omega

/-- In-order traversal of `SortedTree.build l` recovers `l`. -/
theorem build_toList (l : List EReal) : (build l).1.toList = l := by
  unfold build
  by_cases h : l.length = 0
  · simp only [h, ↓reduceIte, toList]
    exact (List.eq_nil_of_length_eq_zero h).symm
  · simp only [h, ↓reduceIte]
    cases hdrop : l.drop (l.length / 2) with
    | nil =>
        have hlen := congrArg List.length hdrop
        simp only [List.length_drop, List.length_nil] at hlen; omega
    | cons v rs =>
        simp only [toList]
        rw [build_toList (l.take (l.length / 2)), build_toList rs]
        have hcat := List.take_append_drop (l.length / 2) l
        rw [hdrop] at hcat
        simpa [List.append_assoc] using hcat
termination_by l.length
decreasing_by
  · simp only [List.length_take]; omega
  · have hlen := congrArg List.length hdrop
    simp only [List.length_drop, List.length_cons] at hlen; omega

/-- `SortedTree.build l` satisfies `ValidSize`. -/
theorem build_validSize (l : List EReal) : (build l).1.ValidSize := by
  unfold build
  by_cases h : l.length = 0
  · simp only [h, ↓reduceIte]; trivial
  · simp only [h, ↓reduceIte]
    cases hdrop : l.drop (l.length / 2) with
    | nil => trivial
    | cons v rs =>
        refine ⟨?_, build_validSize _, build_validSize _⟩
        rw [build_toList, build_toList]
        have hlen := congrArg List.length hdrop
        simp only [List.length_drop, List.length_cons] at hlen
        simp only [List.length_take]; omega
termination_by l.length
decreasing_by
  · simp only [List.length_take]; omega
  · have hlen := congrArg List.length hdrop
    simp only [List.length_drop, List.length_cons] at hlen; omega

/-- `SortedTree.build l` has logarithmic height `≤ ⌈log₂(L + 1)⌉`. -/
theorem build_height (l : List EReal) :
    (build l).1.height ≤ Nat.clog 2 (l.length + 1) := by
  unfold build
  by_cases h : l.length = 0
  · simp only [h, ↓reduceIte, height]; omega
  · simp only [h, ↓reduceIte]
    cases hdrop : l.drop (l.length / 2) with
    | nil => simp only [height]; omega
    | cons v rs =>
        have hlen := congrArg List.length hdrop
        simp only [List.length_drop, List.length_cons] at hlen
        have hrec := Nat.clog_of_one_lt one_lt_two (show 1 < l.length + 1 by omega)
        have h1 : (l.take (l.length / 2)).length + 1 ≤ (l.length + 1 + 2 - 1) / 2 := by
          simp only [List.length_take]; omega
        have h2 : rs.length + 1 ≤ (l.length + 1 + 2 - 1) / 2 := by omega
        have ihL := (build_height (l.take (l.length / 2))).trans (Nat.clog_mono_right 2 h1)
        have ihR := (build_height rs).trans (Nat.clog_mono_right 2 h2)
        simp only [height]; rw [hrec]
        have := max_le ihL ihR; omega
termination_by l.length
decreasing_by
  · simp only [List.length_take]; omega
  · have hlen := congrArg List.length hdrop
    simp only [List.length_drop, List.length_cons] at hlen; omega

/-- `SortedTree.build l` runs in `O(L log L)` steps. -/
theorem build_steps (l : List EReal) :
    (build l).2 ≤ 2 * l.length * (Nat.clog 2 (l.length + 1) + 1) + 1 := by
  unfold build
  by_cases h : l.length = 0
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]
    cases hdrop : l.drop (l.length / 2) with
    | nil => dsimp only; omega
    | cons v rs =>
        dsimp only
        have hlen := congrArg List.length hdrop
        simp only [List.length_drop, List.length_cons] at hlen
        let m := l.length / 2
        have htm : (l.take m).length = m := by simp [m]; omega
        have hrec := Nat.clog_of_one_lt one_lt_two (show 1 < l.length + 1 by omega)
        have hcl1 : Nat.clog 2 (m + 1) + 1 ≤ Nat.clog 2 (l.length + 1) := by
          rw [hrec]
          exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by dsimp only [m]; omega)) 1
        have hcl2 : Nat.clog 2 (rs.length + 1) + 1 ≤ Nat.clog 2 (l.length + 1) := by
          rw [hrec]
          exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
        have ihL := build_steps (l.take m)
        have ihR := build_steps rs
        rw [htm] at ihL
        have hL : (build (l.take m)).2 ≤ 2 * m * Nat.clog 2 (l.length + 1) + 1 :=
          ihL.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * m) hcl1) 1)
        have hR : (build rs).2 ≤ 2 * rs.length * Nat.clog 2 (l.length + 1) + 1 :=
          ihR.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * rs.length) hcl2) 1)
        have hsum_len : m + rs.length + 1 = l.length := by dsimp only [m]; omega
        have hmul_sum : 2 * m * Nat.clog 2 (l.length + 1) +
            2 * rs.length * Nat.clog 2 (l.length + 1) + 2 * Nat.clog 2 (l.length + 1) =
            2 * l.length * Nat.clog 2 (l.length + 1) := by
          calc _ = 2 * (m + rs.length + 1) * Nat.clog 2 (l.length + 1) := by ring
            _ = 2 * l.length * Nat.clog 2 (l.length + 1) := by rw [hsum_len]
        have hclog_pos : 1 ≤ Nat.clog 2 (l.length + 1) := by rw [hrec]; omega
        have h2mul : 2 * l.length * (Nat.clog 2 (l.length + 1) + 1) =
            2 * l.length * Nat.clog 2 (l.length + 1) + 2 * l.length := by ring
        dsimp only [m] at hL hmul_sum
        omega
termination_by l.length
decreasing_by
  · simp only [List.length_take]; omega
  · have hlen := congrArg List.length hdrop
    simp only [List.length_drop, List.length_cons] at hlen; omega

/-- Count elements strictly less than `x` in `t`, returning `(count, steps)`. -/
noncomputable def countLt : SortedTree → EReal → ℕ × ℕ
  | .empty, _ => (0, 1)
  | .node v l r _, x =>
      if v < x then
        let res := countLt r x
        (l.sz + 1 + res.1, res.2 + 1)
      else
        let res := countLt l x
        (res.1, res.2 + 1)

/-- Count elements `≤ x` in `t`, returning `(count, steps)`. -/
noncomputable def countLe : SortedTree → EReal → ℕ × ℕ
  | .empty, _ => (0, 1)
  | .node v l r _, x =>
      if v ≤ x then
        let res := countLe r x
        (l.sz + 1 + res.1, res.2 + 1)
      else
        let res := countLe l x
        (res.1, res.2 + 1)

private theorem countLt_steps (t : SortedTree) (x : EReal) :
    (countLt t x).2 ≤ t.height + 1 := by
  induction t with
  | empty => simp [countLt, height]
  | node v l r s ihL ihR => simp only [countLt, height]; split_ifs <;> omega

private theorem countLe_steps (t : SortedTree) (x : EReal) :
    (countLe t x).2 ≤ t.height + 1 := by
  induction t with
  | empty => simp [countLe, height]
  | node v l r s ihL ihR => simp only [countLe, height]; split_ifs <;> omega

/-- `countLt t` is Borel measurable as a map `EReal → ℕ × ℕ`. -/
theorem measurable_countLt (t : SortedTree) :
    Measurable fun x : EReal ↦ countLt t x := by
  induction t with
  | empty => exact measurable_const
  | node v l r _ ihL ihR =>
      unfold countLt
      exact Measurable.ite measurableSet_Ioi
        ((Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ (l.sz + 1 + p.1, p.2 + 1))).comp ihR)
        ((Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ (p.1, p.2 + 1))).comp ihL)

/-- `countLe t` is Borel measurable as a map `EReal → ℕ × ℕ`. -/
theorem measurable_countLe (t : SortedTree) :
    Measurable fun x : EReal ↦ countLe t x := by
  induction t with
  | empty => exact measurable_const
  | node v l r _ ihL ihR =>
      unfold countLe
      exact Measurable.ite measurableSet_Ici
        ((Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ (l.sz + 1 + p.1, p.2 + 1))).comp ihR)
        ((Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ (p.1, p.2 + 1))).comp ihL)

private theorem list_countP_lt_eq_of_pairwise {t : SortedTree}
    (hs : t.ValidSize) (hp : t.toList.Pairwise (· ≤ ·)) (x : EReal) :
    (countLt t x).1 = t.toList.countP (fun y ↦ decide (y < x)) := by
  induction t with
  | empty => simp [countLt, toList]
  | node v l r s ihL ihR =>
      simp only [toList, List.pairwise_append, List.pairwise_cons] at hp
      rcases hp with ⟨⟨hpL, _, hLv⟩, hpR, hLR⟩
      have hlv : ∀ y ∈ l.toList, y ≤ v := fun y hy ↦ hLv y hy v (by simp)
      have hvr : ∀ z ∈ r.toList, v ≤ z := fun z hz ↦ hLR v (by simp) z hz
      simp only [countLt, toList, List.countP_append, List.countP_cons, List.countP_nil]
      by_cases hvx : v < x
      · have hLall : l.toList.countP (fun y ↦ decide (y < x)) = l.toList.length :=
          List.countP_eq_length.mpr fun y hy ↦ decide_eq_true (lt_of_le_of_lt (hlv y hy) hvx)
        simp only [hvx, decide_true, ↓reduceIte, sz_eq_length hs.2.1, hLall, ihR hs.2.2 hpR]
      · have hxv : x ≤ v := not_lt.mp hvx
        have hRzero : r.toList.countP (fun y ↦ decide (y < x)) = 0 :=
          List.countP_eq_zero.mpr fun z hz ↦ by simp [not_lt.mpr (hxv.trans (hvr z hz))]
        simp only [hvx, decide_false, Bool.false_eq_true, ↓reduceIte, ihL hs.2.1 hpL, hRzero]
        omega

private theorem list_countP_le_eq_of_pairwise {t : SortedTree}
    (hs : t.ValidSize) (hp : t.toList.Pairwise (· ≤ ·)) (x : EReal) :
    (countLe t x).1 = t.toList.countP (fun y ↦ decide (y ≤ x)) := by
  induction t with
  | empty => simp [countLe, toList]
  | node v l r s ihL ihR =>
      simp only [toList, List.pairwise_append, List.pairwise_cons] at hp
      rcases hp with ⟨⟨hpL, _, hLv⟩, hpR, hLR⟩
      have hlv : ∀ y ∈ l.toList, y ≤ v := fun y hy ↦ hLv y hy v (by simp)
      have hvr : ∀ z ∈ r.toList, v ≤ z := fun z hz ↦ hLR v (by simp) z hz
      simp only [countLe, toList, List.countP_append, List.countP_cons, List.countP_nil]
      by_cases hvx : v ≤ x
      · have hLall : l.toList.countP (fun y ↦ decide (y ≤ x)) = l.toList.length :=
          List.countP_eq_length.mpr fun y hy ↦ decide_eq_true ((hlv y hy).trans hvx)
        simp only [hvx, decide_true, ↓reduceIte, sz_eq_length hs.2.1, hLall, ihR hs.2.2 hpR]
      · have hxv : x < v := not_le.mp hvx
        have hRzero : r.toList.countP (fun y ↦ decide (y ≤ x)) = 0 :=
          List.countP_eq_zero.mpr fun z hz ↦ by simp [not_le.mpr (lt_of_lt_of_le hxv (hvr z hz))]
        simp only [hvx, decide_false, Bool.false_eq_true, ↓reduceIte, ihL hs.2.1 hpL, hRzero]
        omega

/-- Elementary interval index `countLt t x + countLe t x ∈ [0, 2 * L]` of `x` with respect to
the endpoints stored in `t`, returning `(idx, steps)`. -/
noncomputable def elemIdx (t : SortedTree) (x : EReal) : ℕ × ℕ :=
  let c1 := countLt t x
  let c2 := countLe t x
  (c1.1 + c2.1, c1.2 + c2.2)

/-- `elemIdx t` is Borel measurable as a map `EReal → ℕ × ℕ`. -/
theorem measurable_elemIdx (t : SortedTree) :
    Measurable fun x : EReal ↦ elemIdx t x :=
  (Measurable.of_discrete (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
    (p.1.1 + p.2.1, p.1.2 + p.2.2))).comp
      ((measurable_countLt t).prodMk (measurable_countLe t))

/-- Step bound for `elemIdx`. -/
theorem elemIdx_steps (t : SortedTree) (x : EReal) :
    (elemIdx t x).2 ≤ 2 * t.height + 2 := by
  have h1 := countLt_steps t x
  have h2 := countLe_steps t x
  simp only [elemIdx]; omega

/-- Step count of `elemIdx` on the empty tree. -/
theorem elemIdx_empty_steps (x : EReal) : (elemIdx .empty x).2 = 2 := by
  rfl

/-- Upper range bound for `elemIdx`. -/
theorem elemIdx_le_two_mul_length {t : SortedTree}
    (hs : t.ValidSize) (hp : t.toList.Pairwise (· ≤ ·)) (x : EReal) :
    (elemIdx t x).1 ≤ 2 * t.toList.length := by
  simp only [elemIdx, list_countP_lt_eq_of_pairwise hs hp, list_countP_le_eq_of_pairwise hs hp]
  have h1 := List.countP_le_length (p := fun y ↦ decide (y < x)) (l := t.toList)
  have h2 := List.countP_le_length (p := fun y ↦ decide (y ≤ x)) (l := t.toList)
  omega

private theorem list_countP_mono {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ y ∈ l, p y = true → q y = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.countP_cons]
      have iht := ih fun y hy ↦ h y (List.mem_cons_of_mem a hy)
      have ha := h a List.mem_cons_self
      cases hp : p a <;> cases hq : q a <;> simp_all
      omega

private theorem list_countP_lt_of_strict {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ y ∈ l, p y = true → q y = true)
    {w : α} (hw : w ∈ l) (hpw : p w = false) (hqw : q w = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil => simp at hw
  | cons a t ih =>
      simp only [List.countP_cons]
      rcases List.mem_cons.mp hw with rfl | hwt
      · have hle := list_countP_mono t fun y hy ↦ h y (List.mem_cons_of_mem w hy)
        rw [hpw, hqw]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have iht := ih (fun y hy ↦ h y (List.mem_cons_of_mem a hy)) hwt
        have ha := h a List.mem_cons_self
        cases hpa : p a <;> cases hqa : q a <;> simp_all; omega

private theorem elemIdx_mono {t : SortedTree}
    (hs : t.ValidSize) (hp : t.toList.Pairwise (· ≤ ·)) {u v : EReal} (huv : u ≤ v) :
    (elemIdx t u).1 ≤ (elemIdx t v).1 := by
  simp only [elemIdx, list_countP_lt_eq_of_pairwise hs hp, list_countP_le_eq_of_pairwise hs hp]
  have h1 := list_countP_mono t.toList (p := fun y ↦ decide (y < u))
    (q := fun y ↦ decide (y < v)) fun y _ hy ↦
    decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hy) huv)
  have h2 := list_countP_mono t.toList (p := fun y ↦ decide (y ≤ u))
    (q := fun y ↦ decide (y ≤ v)) fun y _ hy ↦
    decide_eq_true ((of_decide_eq_true hy).trans huv)
  omega

private theorem elemIdx_lt_of_mem_left {t : SortedTree}
    (hs : t.ValidSize) (hp : t.toList.Pairwise (· ≤ ·))
    {u v : EReal} (hu : u ∈ t.toList) (huv : u < v) :
    (elemIdx t u).1 < (elemIdx t v).1 := by
  simp only [elemIdx, list_countP_lt_eq_of_pairwise hs hp, list_countP_le_eq_of_pairwise hs hp]
  have h1 := list_countP_lt_of_strict t.toList (p := fun y ↦ decide (y < u))
    (q := fun y ↦ decide (y < v))
    (fun y _ hy ↦ decide_eq_true ((of_decide_eq_true hy).trans huv))
    hu (by simp) (decide_eq_true huv)
  have h2 := list_countP_mono t.toList (p := fun y ↦ decide (y ≤ u))
    (q := fun y ↦ decide (y ≤ v)) fun y _ hy ↦
    decide_eq_true ((of_decide_eq_true hy).trans huv.le)
  omega

private theorem elemIdx_lt_of_mem_right {t : SortedTree}
    (hs : t.ValidSize) (hp : t.toList.Pairwise (· ≤ ·))
    {u v : EReal} (hv : v ∈ t.toList) (huv : u < v) :
    (elemIdx t u).1 < (elemIdx t v).1 := by
  simp only [elemIdx, list_countP_lt_eq_of_pairwise hs hp, list_countP_le_eq_of_pairwise hs hp]
  have h1 := list_countP_mono t.toList (p := fun y ↦ decide (y < u))
    (q := fun y ↦ decide (y < v)) fun y _ hy ↦
    decide_eq_true ((of_decide_eq_true hy).trans huv)
  have h2 := list_countP_lt_of_strict t.toList (p := fun y ↦ decide (y ≤ u))
    (q := fun y ↦ decide (y ≤ v))
    (fun y _ hy ↦ decide_eq_true ((of_decide_eq_true hy).trans huv.le))
    hv (by simp [not_le.mpr huv]) (by simp)
  omega

/-- Exact equivalence between closed-interval containment in `EReal` and integer containment in
elementary-interval indices whenever both interval endpoints belong to `t`. -/
theorem mem_Icc_iff_elemIdx {t : SortedTree}
    (hs : t.ValidSize) (hp : t.toList.Pairwise (· ≤ ·))
    {a b x : EReal} (ha : a ∈ t.toList) (hb : b ∈ t.toList) :
    (a ≤ x ∧ x ≤ b) ↔
      ((elemIdx t a).1 ≤ (elemIdx t x).1 ∧ (elemIdx t x).1 ≤ (elemIdx t b).1) := by
  constructor
  · rintro ⟨hax, hxb⟩; exact ⟨elemIdx_mono hs hp hax, elemIdx_mono hs hp hxb⟩
  · rintro ⟨hax, hxb⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      exact absurd (elemIdx_lt_of_mem_right hs hp ha (not_le.mp hlt)) (not_lt.mpr hax)
    · by_contra hlt
      exact absurd (elemIdx_lt_of_mem_left hs hp hb (not_le.mp hlt)) (not_lt.mpr hxb)

end SortedTree

end Papers.arxiv_2410_00996
