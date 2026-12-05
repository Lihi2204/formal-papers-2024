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
public import Papers.arxiv_2401_02897.Defs
public import Papers.arxiv_2401_02897.Primitives
public import Papers.arxiv_2401_02897.StripTree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arrangement Sweep Primitives for Strip Optimization

This module implements the crossing-event generator, batch grouper, inverse-permutation arrays,
adjacent crossing-pair merger (`mergePairsM`), swap-and-restore updater (`swapRestorePairsM`),
and paired-sum transfer lemma used by `StripSweep.lean` to prove Theorems 5.2 and 5.3 of
`arXiv:2401.02897`.

## Main definitions

- `crossX`, `BeforeAt`, `AfterAt`: dual crossing coordinates and exact pre/post sweep orders.
- `buildTaggedM`, `genCrossOuterM`, `groupBatchesM`: `O(N^2)` crossing generation and batching.
- `IsPermPair`, `OrderedBy`, `LeavesBase`, `slotY`, `MergedAt`, `InPairSlots`.
- `mergePairsM`, `swapRestorePairsM`: Phase A and Phase C sweep-line updates in `TimeM ℕ`.

## Main results

- `crossing_pair_adjacent`: under general position, crossing pairs at `x` occupy disjoint adjacent
  slots.
- `mergePairsM_spec`, `swapRestorePairsM_spec`, `sum_range_paired_eq`.
- `arr_getD_eq`: safe `Array.getD` in-bounds indexing helper shared with `StripSweep.lean`.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: Dual Crossings and Exact Sweep Orders -/

/-- Dual `x`-coordinate where the dual lines `p*` and `q*` intersect. -/
@[expose]
noncomputable def crossX (p q : ℝ × ℝ) : ℝ :=
  (p.2 - q.2) / (p.1 - q.1)

/-- Quotient formula for `crossX`. -/
theorem crossX_eq_div (p q : ℝ × ℝ) : crossX p q = (p.2 - q.2) / (p.1 - q.1) := rfl

/-- Symmetry of `crossX` for points with distinct `x`-coordinates. -/
theorem crossX_comm {p q : ℝ × ℝ} (hx : p.1 ≠ q.1) : crossX p q = crossX q p := by
  have h1 : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hx
  have h2 : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hx.symm
  simp only [crossX]
  field_simp [h1, h2]
  ring

/-- Difference of dual evaluations factored through `crossX`. -/
theorem dualEval_sub_eq {p q : ℝ × ℝ} (hx : p.1 ≠ q.1) (x : ℝ) :
    dualEval p x - dualEval q x = (p.1 - q.1) * (x - crossX p q) := by
  have hne : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hx
  simp only [dualEval_eq_mul_sub, crossX]
  field_simp [hne]
  ring

/-- Two dual lines meet at `x` iff `x = crossX p q`. -/
theorem dualEval_eq_iff_crossX {p q : ℝ × ℝ} (hx : p.1 ≠ q.1) (x : ℝ) :
    dualEval p x = dualEval q x ↔ x = crossX p q := by
  have hsub := dualEval_sub_eq hx x
  have hne : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hx
  constructor
  · intro heq
    have hmul : (p.1 - q.1) * (x - crossX p q) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h hne
    · linarith
  · intro heq
    subst heq
    rw [sub_self, mul_zero] at hsub
    linarith

/-- Strict vertical order of dual lines immediately before (and at) sweep coordinate `x`,
breaking ties at `x` by decreasing dual slope (`q.1 < p.1`). -/
@[expose]
def BeforeAt (x : ℝ) (p q : ℝ × ℝ) : Prop :=
  dualEval p x < dualEval q x ∨ (dualEval p x = dualEval q x ∧ q.1 < p.1)

/-- Strict vertical order of dual lines immediately after crossing sweep coordinate `x`,
breaking ties at `x` by increasing dual slope (`p.1 < q.1`). -/
@[expose]
def AfterAt (x : ℝ) (p q : ℝ × ℝ) : Prop :=
  dualEval p x < dualEval q x ∨ (dualEval p x = dualEval q x ∧ p.1 < q.1)

/-- `BeforeAt x p q` implies `dualEval p x ≤ dualEval q x`. -/
theorem beforeAt_le_dualEval {x : ℝ} {p q : ℝ × ℝ} (h : BeforeAt x p q) :
    dualEval p x ≤ dualEval q x := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Decreasing `x`-coordinate order agrees with `BeforeAt x₀` at or before every crossing. -/
theorem beforeAt_init {p q : ℝ × ℝ} {x₀ : ℝ} (hgt : q.1 < p.1)
    (hle : x₀ ≤ crossX p q) : BeforeAt x₀ p q := by
  have hx : p.1 ≠ q.1 := ne_of_gt hgt
  have hsub := dualEval_sub_eq hx x₀
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl (by nlinarith)
  · subst heq
    rw [sub_self, mul_zero] at hsub
    exact Or.inr ⟨by linarith, hgt⟩

/-- Advances `AfterAt x₁` to `BeforeAt x₂` when no crossing of `p, q` lies strictly in
`(x₁, x₂)`. -/
theorem afterAt_to_beforeAt {p q : ℝ × ℝ} {x₁ x₂ : ℝ} (hx : p.1 ≠ q.1)
    (hlt : x₁ < x₂) (hno : ¬ (x₁ < crossX p q ∧ crossX p q < x₂))
    (ha : AfterAt x₁ p q) : BeforeAt x₂ p q := by
  have hsub1 := dualEval_sub_eq hx x₁
  have hsub2 := dualEval_sub_eq hx x₂
  rcases le_or_gt (crossX p q) x₁ with hle1 | hgt1
  · rcases lt_or_eq_of_le hle1 with hlt1 | heq1
    · have hd1 : dualEval p x₁ < dualEval q x₁ := by
        rcases ha with h | ⟨he, _⟩
        · exact h
        · exfalso
          have := (dualEval_eq_iff_crossX hx x₁).mp he
          linarith
      have hpq : p.1 < q.1 := by nlinarith
      exact Or.inl (by nlinarith)
    · have hpq : p.1 < q.1 := by
        rcases ha with h | ⟨_, h⟩
        · exfalso
          have hsub1' : dualEval p x₁ - dualEval q x₁ = 0 := by
            rw [← heq1, sub_self, mul_zero] at hsub1
            rw [← heq1]; exact hsub1
          linarith
        · exact h
      exact Or.inl (by nlinarith)
  · have hge2 : x₂ ≤ crossX p q := not_lt.mp (fun h ↦ hno ⟨hgt1, h⟩)
    have hd1 : dualEval p x₁ < dualEval q x₁ := by
      rcases ha with h | ⟨he, _⟩
      · exact h
      · exfalso
        have := (dualEval_eq_iff_crossX hx x₁).mp he
        linarith
    have hpq : q.1 < p.1 := by nlinarith
    rcases lt_or_eq_of_le hge2 with hlt2 | heq2
    · exact Or.inl (by nlinarith)
    · have hsub2' : dualEval p x₂ - dualEval q x₂ = 0 := by
        rw [heq2, sub_self, mul_zero] at hsub2
        rw [heq2]; exact hsub2
      exact Or.inr ⟨by linarith, hpq⟩

/-! ### Section 2: Tagged Points, Pair Generation, and Batch Grouping -/

/-- Default zero-width horizontal strip `y = 0`. -/
@[expose]
def defaultStrip : Strip :=
  ⟨.nonVert 0 0, .nonVert 0 0, ⟨rfl, le_rfl⟩⟩

/-- Safe point lookup from a tagged point array. -/
@[expose]
def ptOf (tagged : Array (Bool × ℝ × ℝ)) (id : ℕ) : ℝ × ℝ :=
  (tagged.getD id (false, 0, 0)).2

/-- Underlying lookup formula for `ptOf`. -/
theorem ptOf_eq_getD (tagged : Array (Bool × ℝ × ℝ)) (id : ℕ) :
    ptOf tagged id = (tagged.getD id (false, 0, 0)).2 := rfl

/-- Safe color lookup from a tagged point array (`true` = blue, `false` = red). -/
@[expose]
def isBlueOf (tagged : Array (Bool × ℝ × ℝ)) (id : ℕ) : Bool :=
  (tagged.getD id (false, 0, 0)).1

/-- Safe `ℕ` lookup from an index array. -/
@[expose]
def atIdx (a : Array ℕ) (i : ℕ) : ℕ :=
  a.getD i 0

/-- Helper: `Array.getD` equals `a[i]` when `i < a.size`. -/
theorem arr_getD_eq {α : Type*} (a : Array α) (i : ℕ) (d : α) (hi : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, hi]

/-- `atIdx` agrees with in-bounds array indexing. -/
theorem atIdx_eq_getElem {a : Array ℕ} {i : ℕ} (hi : i < a.size) :
    atIdx a i = a[i] :=
  arr_getD_eq a i 0 hi

/-- `atIdx` after `Array.setIfInBounds`. -/
theorem atIdx_setIfInBounds {a : Array ℕ} {i j v : ℕ} (hj : j < a.size) :
    atIdx (a.setIfInBounds i v) j = if j = i then v else atIdx a j := by
  have hj' : j < (a.setIfInBounds i v).size := by simpa using hj
  rw [atIdx_eq_getElem hj', Array.getElem_setIfInBounds, atIdx_eq_getElem hj]
  · by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  · exact hj

/-- Builds the tagged array `(B.map (true, ·) ++ R.map (false, ·)).toArray` in linear time. -/
def buildTaggedM (B R : List (ℝ × ℝ)) : TimeM ℕ (Array (Bool × ℝ × ℝ)) := do
  TimeM.tick (B.length + R.length + 1)
  pure (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray

/-- Return value of `buildTaggedM`. -/
theorem ret_buildTaggedM (B R : List (ℝ × ℝ)) :
    (buildTaggedM B R).ret =
      (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray := by
  simp [buildTaggedM]

/-- Time cost of `buildTaggedM`. -/
theorem time_buildTaggedM (B R : List (ℝ × ℝ)) :
    (buildTaggedM B R).time = B.length + R.length + 1 := by
  simp [buildTaggedM]

/-- Helper reading entry `k` of the tagged array for `B` and `R`. -/
private lemma tagged_getD_left {B R : List (ℝ × ℝ)} {k : ℕ} (hk : k < B.length) :
    (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray.getD k (false, 0, 0) =
      (true, B[k]'hk) := by
  set tagged := (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
  have hk_sz : k < tagged.size := by simp [tagged]; omega
  rw [arr_getD_eq tagged k _ hk_sz]
  have hk' : k < (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).length := by
    simpa [tagged] using hk_sz
  have h1 : k < (B.map (fun p ↦ (true, p))).length := by simpa using hk
  have htoA : tagged[k]'hk_sz =
      (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p)))[k]'hk' :=
    List.getElem_toArray hk_sz
  rw [htoA, List.getElem_append_left h1, List.getElem_map]

private lemma tagged_getD_right {B R : List (ℝ × ℝ)} {k : ℕ}
    (hk1 : B.length ≤ k) (hk2 : k < B.length + R.length) :
    (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray.getD k (false, 0, 0) =
      (false, R[k - B.length]'(by omega)) := by
  set tagged := (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
  have hsz : tagged.size = B.length + R.length := by simp [tagged]
  have hk_sz : k < tagged.size := by omega
  rw [arr_getD_eq tagged k _ hk_sz]
  have hk' : k < (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).length := by
    simpa [tagged] using hk_sz
  have h1 : (B.map (fun p ↦ (true, p))).length ≤ k := by simp; omega
  have htoA : tagged[k]'hk_sz =
      (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p)))[k]'hk' :=
    List.getElem_toArray hk_sz
  rw [htoA, List.getElem_append_right h1]
  simp

/-- Every point stored in the tagged array lies in `B ∪ R`. -/
theorem tagged_ptOf_mem_union {B R : List (ℝ × ℝ)} {id : ℕ}
    (h : id < (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray.size) :
    ptOf (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray id ∈
      B.toFinset ∪ R.toFinset := by
  have hsz : (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray.size =
      B.length + R.length := by simp
  by_cases hB : id < B.length
  · have hg := tagged_getD_left (R := R) hB
    simp only [ptOf, hg]
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem hB))
  · have hg := tagged_getD_right (B := B) (R := R) (Nat.le_of_not_lt hB) (by omega)
    simp only [ptOf, hg]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _))

/-- Point lookup `ptOf` is injective when `B` and `R` are nodup and disjoint. -/
theorem tagged_ptOf_inj {B R : List (ℝ × ℝ)} (hBnd : B.Nodup) (hRnd : R.Nodup)
    (hdisj : Disjoint B.toFinset R.toFinset) :
    let tagged := (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
    ∀ i j, i < tagged.size → j < tagged.size → ptOf tagged i = ptOf tagged j → i = j := by
  intro tagged i j hi hj heq
  have hsz : tagged.size = B.length + R.length := by simp [tagged]
  by_cases hiB : i < B.length <;> by_cases hjB : j < B.length
  · have hi' : tagged.getD i (false, 0, 0) = (true, B[i]'hiB) := tagged_getD_left hiB
    have hj' : tagged.getD j (false, 0, 0) = (true, B[j]'hjB) := tagged_getD_left hjB
    have hBeq : B[i]'hiB = B[j]'hjB := by simpa [ptOf, hi', hj'] using heq
    exact (List.Nodup.getElem_inj_iff hBnd).mp hBeq
  · have hi' : tagged.getD i (false, 0, 0) = (true, B[i]'hiB) := tagged_getD_left hiB
    have hj' : tagged.getD j (false, 0, 0) = (false, R[j - B.length]'(by omega)) :=
      tagged_getD_right (Nat.le_of_not_lt hjB) (by omega)
    exfalso
    have hmB : ptOf tagged i ∈ B.toFinset := by
      simp only [ptOf, hi']; exact List.mem_toFinset.mpr (List.getElem_mem hiB)
    have hmR : ptOf tagged i ∈ R.toFinset := by
      rw [heq]; simp only [ptOf, hj']; exact List.mem_toFinset.mpr (List.getElem_mem _)
    exact Finset.disjoint_left.mp hdisj hmB hmR
  · have hi' : tagged.getD i (false, 0, 0) = (false, R[i - B.length]'(by omega)) :=
      tagged_getD_right (Nat.le_of_not_lt hiB) (by omega)
    have hj' : tagged.getD j (false, 0, 0) = (true, B[j]'hjB) := tagged_getD_left hjB
    exfalso
    have hmB : ptOf tagged j ∈ B.toFinset := by
      simp only [ptOf, hj']; exact List.mem_toFinset.mpr (List.getElem_mem hjB)
    have hmR : ptOf tagged j ∈ R.toFinset := by
      rw [← heq]; simp only [ptOf, hi']; exact List.mem_toFinset.mpr (List.getElem_mem _)
    exact Finset.disjoint_left.mp hdisj hmB hmR
  · have hi' : tagged.getD i (false, 0, 0) = (false, R[i - B.length]'(by omega)) :=
      tagged_getD_right (Nat.le_of_not_lt hiB) (by omega)
    have hj' : tagged.getD j (false, 0, 0) = (false, R[j - B.length]'(by omega)) :=
      tagged_getD_right (Nat.le_of_not_lt hjB) (by omega)
    have hReq : R[i - B.length]'(by omega) = R[j - B.length]'(by omega) := by
      simpa [ptOf, hi', hj'] using heq
    have hsub := (List.Nodup.getElem_inj_iff hRnd).mp hReq
    omega

private lemma list_sum_indicator_eq_card {L : List (ℝ × ℝ)} (hnd : L.Nodup) (P : ℝ × ℝ → Prop) :
    (Finset.range L.length).sum (fun k ↦ if decProp (P (L.getD k (0, 0))) then 1 else 0) =
    (L.toFinset.filter (fun p ↦ decProp (P p))).card := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun p ↦ L.idxOf p) (fun k ↦ L.getD k (0, 0)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, List.mem_toFinset, decProp_eq_true] at hp
    have hidx : L.idxOf p < L.length := List.idxOf_lt_length_of_mem hp.1
    have hget : L.getD (L.idxOf p) (0, 0) = p := by
      simp [List.getD, hidx, List.getElem_idxOf hidx]
    simp only [Finset.mem_filter, Finset.mem_range, decProp_eq_true]
    exact ⟨hidx, by rw [hget]; exact hp.2⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, decProp_eq_true] at hk
    have hget : L.getD k (0, 0) = L[k]'hk.1 := by simp [List.getD, hk.1]
    simp only [Finset.mem_filter, List.mem_toFinset, decProp_eq_true]
    exact ⟨by rw [hget]; exact List.getElem_mem hk.1, hk.2⟩
  · intro p hp
    simp only [Finset.mem_filter, List.mem_toFinset] at hp
    have hidx : L.idxOf p < L.length := List.idxOf_lt_length_of_mem hp.1
    simp [List.getD, hidx, List.getElem_idxOf hidx]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hget : L.getD k (0, 0) = L[k]'hk.1 := by simp [List.getD, hk.1]
    rw [hget]
    exact List.Nodup.idxOf_getElem hnd k hk.1
  · intro _ _; rfl

/-- Counting blue indicators over `Finset.range tagged.size` matches `B.toFinset.filter`. -/
theorem tagged_sum_blue_eq_card {B R : List (ℝ × ℝ)} (hBnd : B.Nodup) (P : ℝ × ℝ → Prop) :
    let tagged := (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
    (Finset.range tagged.size).sum (fun k ↦
      if decProp (P (ptOf tagged k)) then (if isBlueOf tagged k then 1 else 0) else 0) =
    (B.toFinset.filter (fun p ↦ decProp (P p))).card := by
  intro tagged
  have hsz : tagged.size = B.length + R.length := by simp [tagged]
  rw [hsz, Finset.sum_range_add]
  have hRzero : (Finset.range R.length).sum (fun k ↦
      if decProp (P (ptOf tagged (B.length + k))) then
        (if isBlueOf tagged (B.length + k) then 1 else 0)
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have hg : tagged.getD (B.length + k) (false, 0, 0) =
        (false, R[B.length + k - B.length]'(by omega)) :=
      tagged_getD_right (Nat.le_add_right B.length k) (by omega)
    simp [isBlueOf, hg]
  rw [hRzero, add_zero]
  have hBsum : (Finset.range B.length).sum (fun k ↦
      if decProp (P (ptOf tagged k)) then (if isBlueOf tagged k then 1 else 0) else 0) =
      (Finset.range B.length).sum (fun k ↦
        if decProp (P (B.getD k (0, 0))) then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hg : tagged.getD k (false, 0, 0) = (true, B[k]'hk) := tagged_getD_left hk
    have hgetD : B.getD k (0, 0) = B[k]'hk := by simp [List.getD, hk]
    have hpt : ptOf tagged k = B.getD k (0, 0) := by rw [hgetD]; simp [ptOf, hg]
    have hbl : isBlueOf tagged k = true := by simp [isBlueOf, hg]
    simp only [hbl, ↓reduceIte]
    exact congrArg (fun x ↦ if decProp (P x) then 1 else 0) hpt
  rw [hBsum]
  exact list_sum_indicator_eq_card hBnd P

/-- Counting red indicators over `Finset.range tagged.size` matches `R.toFinset.filter`. -/
theorem tagged_sum_red_eq_card {B R : List (ℝ × ℝ)} (hRnd : R.Nodup) (P : ℝ × ℝ → Prop) :
    let tagged := (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
    (Finset.range tagged.size).sum (fun k ↦
      if decProp (P (ptOf tagged k)) then (if isBlueOf tagged k then 0 else 1) else 0) =
    (R.toFinset.filter (fun p ↦ decProp (P p))).card := by
  intro tagged
  have hsz : tagged.size = B.length + R.length := by simp [tagged]
  rw [hsz, Finset.sum_range_add]
  have hBzero : (Finset.range B.length).sum (fun k ↦
      if decProp (P (ptOf tagged k)) then (if isBlueOf tagged k then 0 else 1) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have hg : tagged.getD k (false, 0, 0) = (true, B[k]'hk) := tagged_getD_left hk
    simp [isBlueOf, hg]
  rw [hBzero, zero_add]
  have hRsum : (Finset.range R.length).sum (fun k ↦
      if decProp (P (ptOf tagged (B.length + k))) then
        (if isBlueOf tagged (B.length + k) then 0 else 1)
      else 0) =
      (Finset.range R.length).sum (fun k ↦
        if decProp (P (R.getD k (0, 0))) then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hg : tagged.getD (B.length + k) (false, 0, 0) =
        (false, R[B.length + k - B.length]'(by omega)) :=
      tagged_getD_right (Nat.le_add_right B.length k) (by omega)
    have hsub : B.length + k - B.length = k := by omega
    have hgetD : R.getD k (0, 0) = R[k]'hk := by simp [List.getD, hk]
    have hpt : ptOf tagged (B.length + k) = R.getD k (0, 0) := by
      rw [hgetD]; simp [ptOf, hg, hsub]
    have hbl : isBlueOf tagged (B.length + k) = false := by simp [isBlueOf, hg]
    simp only [hbl, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun x ↦ if decProp (P x) then 1 else 0) hpt
  rw [hRsum]
  exact list_sum_indicator_eq_card hRnd P

/-- Inner loop generating crossing events `(crossX p_i p_j, i, j)` for `j0 ≤ j < tagged.size`. -/
private noncomputable def genCrossInnerM (tagged : Array (Bool × ℝ × ℝ)) (i j : ℕ)
    (acc : List (ℝ × ℕ × ℕ)) : TimeM ℕ (List (ℝ × ℕ × ℕ)) :=
  if h : j < tagged.size then
    do
      tick1
      genCrossInnerM tagged i (j + 1)
        ((crossX (ptOf tagged i) (ptOf tagged j), i, j) :: acc)
  else
    pure acc
termination_by tagged.size - j
decreasing_by omega

private lemma genCrossInnerM_spec (tagged : Array (Bool × ℝ × ℝ)) (i j : ℕ)
    (acc : List (ℝ × ℕ × ℕ)) :
    let res := (genCrossInnerM tagged i j acc).ret
    (∀ e, e ∈ res ↔ e ∈ acc ∨
      ∃ k, j ≤ k ∧ k < tagged.size ∧ e = (crossX (ptOf tagged i) (ptOf tagged k), i, k)) ∧
    res.length = acc.length + (tagged.size - j) ∧
    (acc.Nodup → (∀ k, j ≤ k → k < tagged.size →
      (crossX (ptOf tagged i) (ptOf tagged k), i, k) ∉ acc) → res.Nodup) ∧
    (genCrossInnerM tagged i j acc).time = tagged.size - j := by
  fun_induction genCrossInnerM tagged i j acc with
  | case1 j acc h ih =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1]
    obtain ⟨hmem, hlen, hnd, htime⟩ := ih
    refine ⟨fun x ↦ ?_, by simp only [hlen, List.length_cons]; omega, fun hacc hfresh ↦ ?_,
      by omega⟩
    · rw [hmem, List.mem_cons]
      constructor
      · rintro ((rfl | hxa) | ⟨k, hk1, hk2, rfl⟩)
        · exact Or.inr ⟨j, le_rfl, h, rfl⟩
        · exact Or.inl hxa
        · exact Or.inr ⟨k, by omega, hk2, rfl⟩
      · rintro (hxa | ⟨k, hk1, hk2, rfl⟩)
        · exact Or.inl (Or.inr hxa)
        · by_cases hkj : k = j
          · subst hkj; exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨k, by omega, hk2, rfl⟩
    · apply hnd
      · exact List.nodup_cons.mpr ⟨hfresh j le_rfl h, hacc⟩
      · intro k hk1 hk2 hmem_c
        rw [List.mem_cons] at hmem_c
        rcases hmem_c with heq | hma
        · simp only [Prod.mk.injEq] at heq; omega
        · exact hfresh k (by omega) hk2 hma
  | case2 j acc h =>
    dsimp only
    simp only [TimeM.ret_pure, TimeM.time_pure]
    refine ⟨fun x ↦ ⟨fun hx ↦ Or.inl hx, ?_⟩, by omega, fun hnd _ ↦ hnd, by omega⟩
    rintro (hx | ⟨k, hk1, hk2, _⟩)
    · exact hx
    · omega

/-- Outer loop generating all `O(N^2)` crossing events `(crossX p_i p_j, i, j)` for
`i0 ≤ i < j < tagged.size`. -/
noncomputable def genCrossOuterM (tagged : Array (Bool × ℝ × ℝ)) (i : ℕ)
    (acc : List (ℝ × ℕ × ℕ)) : TimeM ℕ (List (ℝ × ℕ × ℕ)) :=
  if h : i < tagged.size then
    do
      tick1
      let acc' ← genCrossInnerM tagged i (i + 1) acc
      genCrossOuterM tagged (i + 1) acc'
  else
    pure acc
termination_by tagged.size - i
decreasing_by omega

/-- Specification and `O(N^2)` time bound of `genCrossOuterM`. -/
theorem genCrossOuterM_spec (tagged : Array (Bool × ℝ × ℝ)) (i : ℕ)
    (acc : List (ℝ × ℕ × ℕ)) :
    let res := (genCrossOuterM tagged i acc).ret
    (∀ e, e ∈ res ↔ e ∈ acc ∨
      ∃ a b, i ≤ a ∧ a < b ∧ b < tagged.size ∧
        e = (crossX (ptOf tagged a) (ptOf tagged b), a, b)) ∧
    res.length ≤ acc.length + (tagged.size - i) * tagged.size ∧
    (acc.Nodup → (∀ a b, i ≤ a → a < b → b < tagged.size →
      (crossX (ptOf tagged a) (ptOf tagged b), a, b) ∉ acc) → res.Nodup) ∧
    (genCrossOuterM tagged i acc).time ≤ (tagged.size - i) * (tagged.size + 1) := by
  fun_induction genCrossOuterM tagged i acc with
  | case1 i acc h ih =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1]
    set acc' := (genCrossInnerM tagged i (i + 1) acc).ret
    obtain ⟨hmem1, hlen1, hnd1, htime1⟩ := genCrossInnerM_spec tagged i (i + 1) acc
    obtain ⟨hmem2, hlen2, hnd2, htime2⟩ := ih acc'
    change acc'.length = acc.length + (tagged.size - (i + 1)) at hlen1
    refine ⟨fun x ↦ ?_, ?_, fun hacc hfresh ↦ ?_, ?_⟩
    · rw [hmem2, hmem1]
      constructor
      · rintro ((hxa | ⟨k, hk1, hk2, rfl⟩) | ⟨a, b, ha1, hab, hb, rfl⟩)
        · exact Or.inl hxa
        · exact Or.inr ⟨i, k, le_rfl, by omega, hk2, rfl⟩
        · exact Or.inr ⟨a, b, by omega, hab, hb, rfl⟩
      · rintro (hxa | ⟨a, b, ha1, hab, hb, rfl⟩)
        · exact Or.inl (Or.inl hxa)
        · by_cases hai : a = i
          · subst hai; exact Or.inl (Or.inr ⟨b, by omega, hb, rfl⟩)
          · exact Or.inr ⟨a, b, by omega, hab, hb, rfl⟩
    · have hmul : (tagged.size - i) * tagged.size =
          tagged.size + (tagged.size - (i + 1)) * tagged.size := by
        have : tagged.size - i = 1 + (tagged.size - (i + 1)) := by omega
        rw [this, add_mul, one_mul]
      omega
    · apply hnd2
      · exact hnd1 hacc (fun k hk1 hk2 ↦ hfresh i k le_rfl (by omega) hk2)
      · intro a b ha1 hab hb hma
        rw [hmem1] at hma
        rcases hma with hma | ⟨k, _, _, heq⟩
        · exact hfresh a b (by omega) hab hb hma
        · simp only [Prod.mk.injEq] at heq; omega
    · have hmul : (tagged.size - i) * (tagged.size + 1) =
          (tagged.size + 1) + (tagged.size - (i + 1)) * (tagged.size + 1) := by
        have : tagged.size - i = 1 + (tagged.size - (i + 1)) := by omega
        rw [this, add_mul, one_mul]
      omega
  | case2 i acc h =>
    dsimp only
    simp only [TimeM.ret_pure, TimeM.time_pure]
    refine ⟨fun x ↦ ⟨fun hx ↦ Or.inl hx, ?_⟩, by omega, fun hnd _ ↦ hnd, by omega⟩
    rintro (hx | ⟨a, b, ha1, hab, hb, _⟩)
    · exact hx
    · omega

/-- Auxiliary linear-time batch grouper for consecutive equal `x`-coordinates. -/
private noncomputable def groupBatchesAuxM (curX : ℝ) (curPairs : List (ℕ × ℕ)) :
    List (ℝ × ℕ × ℕ) → TimeM ℕ (List (ℝ × List (ℕ × ℕ)))
  | [] => do
    tick1
    pure [(curX, curPairs)]
  | (x, p) :: rest => do
    tick1
    if decProp (x = curX) then
      groupBatchesAuxM curX (p :: curPairs) rest
    else
      let tail ← groupBatchesAuxM x [p] rest
      pure ((curX, curPairs) :: tail)

/-- Groups a sorted list of crossing events `(x, i, j)` into strictly increasing batches
`(x_t, pairs_t)` in linear time. -/
noncomputable def groupBatchesM : List (ℝ × ℕ × ℕ) → TimeM ℕ (List (ℝ × List (ℕ × ℕ)))
  | [] => pure []
  | (x, p) :: rest => groupBatchesAuxM x [p] rest

private lemma groupBatchesAuxM_spec (curX : ℝ) (curPairs : List (ℕ × ℕ))
    (rest : List (ℝ × ℕ × ℕ))
    (hsort : rest.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (hle : ∀ e ∈ rest, curX ≤ e.1)
    (hnd_cur : curPairs.Nodup)
    (hnd_rest : rest.Nodup)
    (hdisj : ∀ p ∈ curPairs, (curX, p) ∉ rest) :
    let res := (groupBatchesAuxM curX curPairs rest).ret
    res.Pairwise (fun a b ↦ a.1 < b.1) ∧
    (∀ b ∈ res, curX ≤ b.1) ∧
    (∀ x p, (∃ b ∈ res, b.1 = x ∧ p ∈ b.2) ↔
      (x = curX ∧ p ∈ curPairs) ∨ (x, p) ∈ rest) ∧
    (∀ b ∈ res, b.2.Nodup) ∧
    (res.map (fun b ↦ b.2.length)).sum = curPairs.length + rest.length ∧
    res.length ≤ rest.length + 1 ∧
    (groupBatchesAuxM curX curPairs rest).time = rest.length + 1 := by
  induction rest generalizing curX curPairs with
  | nil =>
    dsimp only
    simp only [groupBatchesAuxM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, time_tick1, add_zero, List.length_nil]
    refine ⟨by simp, by simp, fun x p ↦ ?_, by simpa, by simp, by simp, by simp⟩
    simp [eq_comm]
  | cons hd tl ih =>
    rcases hd with ⟨x, p0⟩
    rw [List.pairwise_cons] at hsort
    rw [List.nodup_cons] at hnd_rest
    dsimp only
    simp only [groupBatchesAuxM, TimeM.ret_bind, TimeM.time_bind, time_tick1]
    by_cases hxeq : x = curX
    · subst hxeq
      simp only [decProp_eq_true, ↓reduceIte]
      have hle_tl : ∀ e ∈ tl, x ≤ e.1 := hsort.1
      have hnd_cur' : (p0 :: curPairs).Nodup :=
        List.nodup_cons.mpr ⟨fun hm ↦ hdisj p0 hm (by simp), hnd_cur⟩
      have hdisj' : ∀ q ∈ p0 :: curPairs, (x, q) ∉ tl := by
        intro q hq hmt
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hnd_rest.1 hmt
        · exact hdisj q hq (List.mem_cons_of_mem _ hmt)
      obtain ⟨hpw, hge, hmem, hndb, hsum, hlen, htime⟩ :=
        ih x (p0 :: curPairs) hsort.2 hle_tl hnd_cur' hnd_rest.2 hdisj'
      refine ⟨hpw, hge, fun y q ↦ ?_, hndb, ?_, by simp only [List.length_cons]; omega,
        by simp only [List.length_cons]; omega⟩
      · rw [hmem]
        simp only [List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl | hm⟩ | hm)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, hm⟩
          · exact Or.inr (Or.inr hm)
        · rintro (⟨rfl, hm⟩ | ⟨rfl, rfl⟩ | hm)
          · exact Or.inl ⟨rfl, Or.inr hm⟩
          · exact Or.inl ⟨rfl, Or.inl rfl⟩
          · exact Or.inr hm
      · simp only [List.length_cons] at hsum ⊢; omega
    · simp only [decProp_eq_true, hxeq, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
        TimeM.time_bind, TimeM.time_pure, add_zero]
      have hlt_x : curX < x := lt_of_le_of_ne (hle (x, p0) (by simp)) (Ne.symm hxeq)
      have hle_tl : ∀ e ∈ tl, x ≤ e.1 := hsort.1
      have hdisj' : ∀ q ∈ [p0], (x, q) ∉ tl := by
        intro q hq hmt
        simp only [List.mem_singleton] at hq
        subst hq
        exact hnd_rest.1 hmt
      obtain ⟨hpw, hge, hmem, hndb, hsum, hlen, htime⟩ :=
        ih x [p0] hsort.2 hle_tl (List.nodup_singleton p0) hnd_rest.2 hdisj'
      refine ⟨List.pairwise_cons.mpr ⟨fun b hb ↦ lt_of_lt_of_le hlt_x (hge b hb), hpw⟩,
        fun b hb ↦ ?_, fun y q ↦ ?_, fun b hb ↦ ?_, ?_,
        by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
      · rw [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact le_rfl
        · exact le_of_lt (lt_of_lt_of_le hlt_x (hge b hb))
      · simp only [List.mem_cons, exists_eq_or_imp, Prod.mk.injEq]
        rw [hmem]
        simp only [List.mem_singleton]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩ | hm)
          · exact Or.inl ⟨h1.symm, h2⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr hm)
        · rintro (⟨rfl, hm⟩ | ⟨rfl, rfl⟩ | hm)
          · exact Or.inl ⟨rfl, hm⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr hm)
      · rw [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hnd_cur
        · exact hndb b hb
      · simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at hsum ⊢
        omega

/-- Specification and linear time bound of `groupBatchesM`. -/
theorem groupBatchesM_spec (es : List (ℝ × ℕ × ℕ))
    (hsort : es.Pairwise (fun a b ↦ a.1 ≤ b.1)) (hnd : es.Nodup) :
    let res := (groupBatchesM es).ret
    res.Pairwise (fun a b ↦ a.1 < b.1) ∧
    (∀ x p, (∃ b ∈ res, b.1 = x ∧ p ∈ b.2) ↔ (x, p) ∈ es) ∧
    (∀ b ∈ res, b.2.Nodup) ∧
    (res.map (fun b ↦ b.2.length)).sum = es.length ∧
    res.length ≤ es.length ∧
    (groupBatchesM es).time ≤ es.length := by
  cases es with
  | nil =>
    simp [groupBatchesM, TimeM.ret_pure, TimeM.time_pure]
  | cons hd tl =>
    rcases hd with ⟨x, p0⟩
    rw [List.pairwise_cons] at hsort
    rw [List.nodup_cons] at hnd
    have hdisj : ∀ q ∈ [p0], (x, q) ∉ tl := by
      intro q hq hmt
      simp only [List.mem_singleton] at hq
      subst hq
      exact hnd.1 hmt
    obtain ⟨hpw, _, hmem, hndb, hsum, hlen, htime⟩ :=
      groupBatchesAuxM_spec x [p0] tl hsort.2 hsort.1 (List.nodup_singleton p0) hnd.2 hdisj
    dsimp only [groupBatchesM]
    refine ⟨hpw, fun y q ↦ ?_, hndb, ?_, ?_, by simp only [List.length_cons]; omega⟩
    · simpa [List.mem_cons, Prod.mk.injEq, and_comm] using hmem y q
    · simp only [List.length_cons, List.length_nil] at hsum ⊢; omega
    · simp only [List.length_cons]; omega

/-! ### Section 3: Permutation Pair, Tree Merging, and Swapping -/

/-- Single-point active `SweepLeaf` for a blue (`true`) or red (`false`) point. -/
@[expose]
def singleLeaf (isBlue : Bool) : SweepLeaf :=
  if isBlue then ⟨true, 1, 0⟩ else ⟨true, 0, 1⟩

/-- Expansion of `singleLeaf`. -/
theorem singleLeaf_eq_ite (isBlue : Bool) :
    singleLeaf isBlue = if isBlue then ⟨true, 1, 0⟩ else ⟨true, 0, 1⟩ := rfl

/-- Inverse permutation invariant on `(order, posOf)` over `0 .. N - 1`. -/
@[expose]
def IsPermPair (N : ℕ) (order posOf : Array ℕ) : Prop :=
  order.size = N ∧ posOf.size = N ∧
  (∀ p, p < N → atIdx order p < N ∧ atIdx posOf (atIdx order p) = p) ∧
  (∀ id, id < N → atIdx posOf id < N ∧ atIdx order (atIdx posOf id) = id)

/-- Strict order invariant on `order` with respect to relation `Rel`. -/
@[expose]
def OrderedBy (tagged : Array (Bool × ℝ × ℝ)) (order : Array ℕ)
    (Rel : ℝ × ℝ → ℝ × ℝ → Prop) : Prop :=
  ∀ p q, p < q → q < tagged.size →
    Rel (ptOf tagged (atIdx order p)) (ptOf tagged (atIdx order q))

/-- Base leaf invariant: slot `p` holds `singleLeaf (isBlueOf tagged (atIdx order p))`. -/
@[expose]
def LeavesBase (tagged : Array (Bool × ℝ × ℝ)) (order : Array ℕ) (t : SweepTree) : Prop :=
  ∀ p, p < tagged.size → t.getLeaf p = singleLeaf (isBlueOf tagged (atIdx order p))

/-- Dual `y`-value of the point currently in slot `p` at sweep coordinate `x`. -/
@[expose]
noncomputable def slotY (tagged : Array (Bool × ℝ × ℝ)) (order : Array ℕ)
    (x : ℝ) (p : ℕ) : ℝ :=
  dualEval (ptOf tagged (atIdx order p)) x

/-- Dual evaluation formula for `slotY`. -/
theorem slotY_eq_dualEval (tagged : Array (Bool × ℝ × ℝ)) (order : Array ℕ)
    (x : ℝ) (p : ℕ) :
    slotY tagged order x p = dualEval (ptOf tagged (atIdx order p)) x := rfl

/-- Two adjacent slots `p` and `p + 1` share the same dual `y`-value at `x`. -/
@[expose]
def MergedAt (tagged : Array (Bool × ℝ × ℝ)) (order : Array ℕ) (x : ℝ) (p : ℕ) : Prop :=
  p + 1 < tagged.size ∧ slotY tagged order x p = slotY tagged order x (p + 1)

/-- Injectivity of `atIdx order` under `IsPermPair`. -/
theorem isPermPair_order_inj {N : ℕ} {order posOf : Array ℕ}
    (hp : IsPermPair N order posOf) {p q : ℕ} (hpN : p < N) (hqN : q < N)
    (heq : atIdx order p = atIdx order q) : p = q := by
  have h1 := (hp.2.2.1 p hpN).2
  have h2 := (hp.2.2.1 q hqN).2
  rw [← h1, ← h2, heq]

/-- Under general position and `BeforeAt x`, no two adjacent `MergedAt` intervals overlap and
every crossing pair at `x` occupies adjacent slots. -/
theorem crossing_pair_adjacent {B R : List (ℝ × ℝ)}
    (hBnd : B.Nodup) (hRnd : R.Nodup) (hgp : GeneralPosition B.toFinset R.toFinset)
    {order posOf : Array ℕ} {x : ℝ}
    (hperm : IsPermPair (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray.size
      order posOf)
    (hord : OrderedBy (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
      order (BeforeAt x)) :
    let tagged := (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
    (∀ k, MergedAt tagged order x k → ¬ MergedAt tagged order x (k + 1)) ∧
    (∀ id1 id2, id1 < id2 → id2 < tagged.size →
      crossX (ptOf tagged id1) (ptOf tagged id2) = x →
      let p1 := atIdx posOf id1
      let p2 := atIdx posOf id2
      let pLo := min p1 p2
      max p1 p2 = pLo + 1 ∧ pLo + 1 < tagged.size ∧
      MergedAt tagged order x pLo ∧
      ((atIdx order pLo = id1 ∧ atIdx order (pLo + 1) = id2) ∨
       (atIdx order pLo = id2 ∧ atIdx order (pLo + 1) = id1))) := by
  intro tagged
  have hinj := tagged_ptOf_inj hBnd hRnd hgp.disjoint
  have hnot3 : ∀ a b c, a < b → b < c → c < tagged.size →
      ¬ (slotY tagged order x a = slotY tagged order x b ∧
         slotY tagged order x b = slotY tagged order x c) := by
    intro a b c hab hbc hc ⟨h1, h2⟩
    have haN : a < tagged.size := by omega
    have hbN : b < tagged.size := by omega
    have hida := (hperm.2.2.1 a haN).1
    have hidb := (hperm.2.2.1 b hbN).1
    have hidc := (hperm.2.2.1 c hc).1
    have hne_ab : ptOf tagged (atIdx order a) ≠ ptOf tagged (atIdx order b) := fun h ↦ by
      have := isPermPair_order_inj hperm haN hbN (hinj _ _ hida hidb h); omega
    have hne_ac : ptOf tagged (atIdx order a) ≠ ptOf tagged (atIdx order c) := fun h ↦ by
      have := isPermPair_order_inj hperm haN hc (hinj _ _ hida hidc h); omega
    have hne_bc : ptOf tagged (atIdx order b) ≠ ptOf tagged (atIdx order c) := fun h ↦ by
      have := isPermPair_order_inj hperm hbN hc (hinj _ _ hidb hidc h); omega
    exact hgp.not_three_dual_concurrent
      (tagged_ptOf_mem_union hida) (tagged_ptOf_mem_union hidb) (tagged_ptOf_mem_union hidc)
      hne_ab hne_ac hne_bc (x, slotY tagged order x b) ⟨h1, rfl, h2.symm⟩
  refine ⟨fun k hm1 hm2 ↦ hnot3 k (k + 1) (k + 2) (by omega) (by omega) hm2.1 ⟨hm1.2, hm2.2⟩,
    fun id1 id2 h12 h2N hcx ↦ ?_⟩
  have h1N : id1 < tagged.size := by omega
  have hp1 := hperm.2.2.2 id1 h1N
  have hp2 := hperm.2.2.2 id2 h2N
  have hne_pt : ptOf tagged id1 ≠ ptOf tagged id2 := fun h ↦ by
    have := hinj id1 id2 h1N h2N h; omega
  have hdx : (ptOf tagged id1).1 ≠ (ptOf tagged id2).1 :=
    hgp.distinctX _ (tagged_ptOf_mem_union h1N) _ (tagged_ptOf_mem_union h2N) hne_pt
  have hy_eq : dualEval (ptOf tagged id1) x = dualEval (ptOf tagged id2) x :=
    (dualEval_eq_iff_crossX hdx x).mpr hcx.symm
  have hpne : atIdx posOf id1 ≠ atIdx posOf id2 := fun h ↦ by
    have heq : id1 = id2 := by rw [← hp1.2, h, hp2.2]
    omega
  rcases lt_or_gt_of_ne hpne with hlt | hgt
  · have hmin : min (atIdx posOf id1) (atIdx posOf id2) = atIdx posOf id1 :=
      min_eq_left (le_of_lt hlt)
    have hmax : max (atIdx posOf id1) (atIdx posOf id2) = atIdx posOf id2 :=
      max_eq_right (le_of_lt hlt)
    have hadj : atIdx posOf id2 = atIdx posOf id1 + 1 := by
      by_contra hne
      have hmid : atIdx posOf id1 + 1 < atIdx posOf id2 := by omega
      have hle1 : slotY tagged order x (atIdx posOf id1) ≤
          slotY tagged order x (atIdx posOf id1 + 1) :=
        beforeAt_le_dualEval (hord (atIdx posOf id1) (atIdx posOf id1 + 1) (by omega) (by omega))
      have hle2 : slotY tagged order x (atIdx posOf id1 + 1) ≤
          slotY tagged order x (atIdx posOf id2) :=
        beforeAt_le_dualEval (hord (atIdx posOf id1 + 1) (atIdx posOf id2) hmid hp2.1)
      have heq1 : slotY tagged order x (atIdx posOf id1) =
          slotY tagged order x (atIdx posOf id2) := by
        simp only [slotY, hp1.2, hp2.2]; exact hy_eq
      exact hnot3 (atIdx posOf id1) (atIdx posOf id1 + 1) (atIdx posOf id2)
        (by omega) hmid hp2.1 ⟨by linarith, by linarith⟩
    refine ⟨by rw [hmax, hmin, hadj], by rw [hmin, ← hadj]; exact hp2.1,
      ⟨by rw [hmin, ← hadj]; exact hp2.1,
        by simp only [slotY, hmin, ← hadj, hp1.2, hp2.2]; exact hy_eq⟩,
      Or.inl ⟨by rw [hmin]; exact hp1.2, by rw [hmin, ← hadj]; exact hp2.2⟩⟩
  · have hmin : min (atIdx posOf id1) (atIdx posOf id2) = atIdx posOf id2 :=
      min_eq_right (le_of_lt hgt)
    have hmax : max (atIdx posOf id1) (atIdx posOf id2) = atIdx posOf id1 :=
      max_eq_left (le_of_lt hgt)
    have hadj : atIdx posOf id1 = atIdx posOf id2 + 1 := by
      by_contra hne
      have hmid : atIdx posOf id2 + 1 < atIdx posOf id1 := by omega
      have hle1 : slotY tagged order x (atIdx posOf id2) ≤
          slotY tagged order x (atIdx posOf id2 + 1) :=
        beforeAt_le_dualEval (hord (atIdx posOf id2) (atIdx posOf id2 + 1) (by omega) (by omega))
      have hle2 : slotY tagged order x (atIdx posOf id2 + 1) ≤
          slotY tagged order x (atIdx posOf id1) :=
        beforeAt_le_dualEval (hord (atIdx posOf id2 + 1) (atIdx posOf id1) hmid hp1.1)
      have heq1 : slotY tagged order x (atIdx posOf id2) =
          slotY tagged order x (atIdx posOf id1) := by
        simp only [slotY, hp1.2, hp2.2]; exact hy_eq.symm
      exact hnot3 (atIdx posOf id2) (atIdx posOf id2 + 1) (atIdx posOf id1)
        (by omega) hmid hp1.1 ⟨by linarith, by linarith⟩
    refine ⟨by rw [hmax, hmin, hadj], by rw [hmin, ← hadj]; exact hp1.1,
      ⟨by rw [hmin, ← hadj]; exact hp1.1,
        by simp only [slotY, hmin, ← hadj, hp1.2, hp2.2]; exact hy_eq.symm⟩,
      Or.inr ⟨by rw [hmin]; exact hp2.2, by rw [hmin, ← hadj]; exact hp1.2⟩⟩

/-- Combined leaf of slots `p` and `p + 1` when merged during Phase A. -/
@[expose]
def mergedLeaf (tagged : Array (Bool × ℝ × ℝ)) (order : Array ℕ) (p : ℕ) : SweepLeaf :=
  let u := atIdx order p
  let v := atIdx order (p + 1)
  let b1 : ℕ := if isBlueOf tagged u then 1 else 0
  let r1 : ℕ := if isBlueOf tagged u then 0 else 1
  let b2 : ℕ := if isBlueOf tagged v then 1 else 0
  let r2 : ℕ := if isBlueOf tagged v then 0 else 1
  ⟨true, b1 + b2, r1 + r2⟩

/-- `mergedLeaf` is always active. -/
theorem mergedLeaf_active (tagged : Array (Bool × ℝ × ℝ)) (order : Array ℕ) (p : ℕ) :
    (mergedLeaf tagged order p).active = true := rfl

/-- Blue weight of `mergedLeaf`. -/
theorem mergedLeaf_nB (tagged : Array (Bool × ℝ × ℝ)) (order : Array ℕ) (p : ℕ) :
    (mergedLeaf tagged order p).nB =
      (if isBlueOf tagged (atIdx order p) then 1 else 0) +
      (if isBlueOf tagged (atIdx order (p + 1)) then 1 else 0) := rfl

/-- Red weight of `mergedLeaf`. -/
theorem mergedLeaf_nR (tagged : Array (Bool × ℝ × ℝ)) (order : Array ℕ) (p : ℕ) :
    (mergedLeaf tagged order p).nR =
      (if isBlueOf tagged (atIdx order p) then 0 else 1) +
      (if isBlueOf tagged (atIdx order (p + 1)) then 0 else 1) := rfl

/-- Predicate stating that `pLo` is the lower slot of some pair in `ps`. -/
@[expose]
def InPairSlots (posOf : Array ℕ) (ps : List (ℕ × ℕ)) (pLo : ℕ) : Prop :=
  ∃ pair ∈ ps, min (atIdx posOf pair.1) (atIdx posOf pair.2) = pLo

/-- Phase A: merges the two adjacent slots of each crossing pair `(id1, id2)` at `x` into `pLo`
and deactivates `pLo + 1`. -/
def mergePairsM (wR : ℕ) (tagged : Array (Bool × ℝ × ℝ)) (order posOf : Array ℕ) :
    List (ℕ × ℕ) → SweepTree → TimeM ℕ SweepTree
  | [], t => pure t
  | (id1, id2) :: rest, t => do
    tick1
    let pLo := min (atIdx posOf id1) (atIdx posOf id2)
    let t1 ← sweepTreeSetM wR pLo (mergedLeaf tagged order pLo) t
    let t2 ← sweepTreeSetM wR (pLo + 1) SweepLeaf.inactive t1
    mergePairsM wR tagged order posOf rest t2

/-- Specification and `O(|ps| log N)` time bound of `mergePairsM`. -/
theorem mergePairsM_spec (wR : ℕ) (tagged : Array (Bool × ℝ × ℝ))
    (order posOf : Array ℕ) (ps : List (ℕ × ℕ)) (t : SweepTree)
    (hv : t.Valid wR 0 tagged.size)
    (hbounds : ∀ pr ∈ ps, min (atIdx posOf pr.1) (atIdx posOf pr.2) + 1 < tagged.size)
    (hsep : ∀ pr1 ∈ ps, ∀ pr2 ∈ ps, pr1 ≠ pr2 →
      let a := min (atIdx posOf pr1.1) (atIdx posOf pr1.2)
      let b := min (atIdx posOf pr2.1) (atIdx posOf pr2.2)
      a + 1 < b ∨ b + 1 < a)
    (hnd : ps.Nodup) :
    let t' := (mergePairsM wR tagged order posOf ps t).ret
    t'.Valid wR 0 tagged.size ∧
    t'.height = t.height ∧
    (∀ p, p < tagged.size →
      t'.getLeaf p =
        if decProp (InPairSlots posOf ps p) then mergedLeaf tagged order p
        else if decProp (0 < p ∧ InPairSlots posOf ps (p - 1)) then SweepLeaf.inactive
        else t.getLeaf p) ∧
    (mergePairsM wR tagged order posOf ps t).time ≤ ps.length * (2 * t.height + 3) := by
  induction ps generalizing t with
  | nil =>
    dsimp only
    simp only [mergePairsM, TimeM.ret_pure, TimeM.time_pure, List.length_nil, zero_mul]
    refine ⟨hv, trivial, fun p _ ↦ ?_, le_rfl⟩
    have h1 : ¬ InPairSlots posOf [] p := by simp [InPairSlots]
    have h2 : ¬ (0 < p ∧ InPairSlots posOf [] (p - 1)) := by simp [InPairSlots]
    simp [h1, h2]
  | cons hd tl ih =>
    rcases hd with ⟨id1, id2⟩
    rw [List.nodup_cons] at hnd
    dsimp only
    simp only [mergePairsM, TimeM.ret_bind, TimeM.time_bind, time_tick1]
    set pLo := min (atIdx posOf id1) (atIdx posOf id2)
    have hpLo_lt : pLo + 1 < tagged.size := hbounds (id1, id2) (by simp)
    have hbounds_tl : ∀ pr ∈ tl, min (atIdx posOf pr.1) (atIdx posOf pr.2) + 1 < tagged.size :=
      fun pr hpr ↦ hbounds pr (List.mem_cons_of_mem _ hpr)
    have hsep_tl : ∀ pr1 ∈ tl, ∀ pr2 ∈ tl, pr1 ≠ pr2 →
        let a := min (atIdx posOf pr1.1) (atIdx posOf pr1.2)
        let b := min (atIdx posOf pr2.1) (atIdx posOf pr2.2)
        a + 1 < b ∨ b + 1 < a :=
      fun pr1 h1 pr2 h2 hne ↦
        hsep pr1 (List.mem_cons_of_mem _ h1) pr2 (List.mem_cons_of_mem _ h2) hne
    have hsep_hd : ∀ pr ∈ tl,
        pLo + 1 < min (atIdx posOf pr.1) (atIdx posOf pr.2) ∨
        min (atIdx posOf pr.1) (atIdx posOf pr.2) + 1 < pLo := by
      intro pr hpr
      have hne : (id1, id2) ≠ pr := fun h ↦ hnd.1 (h ▸ hpr)
      exact hsep (id1, id2) (by simp) pr (List.mem_cons_of_mem _ hpr) hne
    obtain ⟨hv1, hh1, hg1, ht1⟩ :=
      sweepTreeSetM_spec wR pLo (mergedLeaf tagged order pLo) hv (Nat.zero_le _) (by omega)
    set t1 := (sweepTreeSetM wR pLo (mergedLeaf tagged order pLo) t).ret
    obtain ⟨hv2, hh2, hg2, ht2⟩ :=
      sweepTreeSetM_spec wR (pLo + 1) SweepLeaf.inactive hv1 (Nat.zero_le _) hpLo_lt
    set t2 := (sweepTreeSetM wR (pLo + 1) SweepLeaf.inactive t1).ret
    obtain ⟨hv3, hh3, hg3, ht3⟩ := ih t2 hv2 hbounds_tl hsep_tl hnd.2
    refine ⟨hv3, by rw [hh3, hh2, hh1], fun p hp ↦ ?_, ?_⟩
    · rw [hg3 p hp]
      have hnot_in_tl : ¬ InPairSlots posOf tl pLo := by
        rintro ⟨pr, hpr, hmeq⟩; rcases hsep_hd pr hpr with h | h <;> omega
      have hnot_prev_tl : ¬ (0 < pLo ∧ InPairSlots posOf tl (pLo - 1)) := by
        rintro ⟨_, pr, hpr, hmeq⟩; rcases hsep_hd pr hpr with h | h <;> omega
      have hnot_in_tl1 : ¬ InPairSlots posOf tl (pLo + 1) := by
        rintro ⟨pr, hpr, hmeq⟩; rcases hsep_hd pr hpr with h | h <;> omega
      have hnot_prev_tl1 : ¬ (0 < pLo + 1 ∧ InPairSlots posOf tl (pLo + 1 - 1)) := by
        rintro ⟨_, pr, hpr, hmeq⟩; rcases hsep_hd pr hpr with h | h <;> omega
      by_cases hpeq : p = pLo
      · rw [hpeq]
        have hin : InPairSlots posOf ((id1, id2) :: tl) pLo := ⟨(id1, id2), by simp, rfl⟩
        simp only [decProp_eq_true, hnot_in_tl, hnot_prev_tl, hin, ↓reduceIte]
        have hne : pLo ≠ pLo + 1 := by omega
        rw [hg2 pLo (Nat.zero_le _) (by omega)]; simp only [hne, ↓reduceIte]
        rw [hg1 pLo (Nat.zero_le _) (by omega)]; simp
      · by_cases hpeq1 : p = pLo + 1
        · rw [hpeq1]
          have hnin : ¬ InPairSlots posOf ((id1, id2) :: tl) (pLo + 1) := by
            rintro ⟨pr, hpr, hmeq⟩
            rw [List.mem_cons] at hpr
            rcases hpr with rfl | hpr
            · dsimp only [pLo] at hmeq; omega
            · exact hnot_in_tl1 ⟨pr, hpr, hmeq⟩
          have hprev : 0 < pLo + 1 ∧ InPairSlots posOf ((id1, id2) :: tl) (pLo + 1 - 1) :=
            ⟨by omega, ⟨(id1, id2), by simp, by simp [pLo]⟩⟩
          simp only [decProp_eq_true, hnot_in_tl1, hnin, hprev, ↓reduceIte]
          rw [hg2 (pLo + 1) (Nat.zero_le _) hpLo_lt]
          simp
        · have heq_in : InPairSlots posOf ((id1, id2) :: tl) p ↔ InPairSlots posOf tl p := by
            constructor
            · rintro ⟨pr, hpr, hmeq⟩
              rw [List.mem_cons] at hpr
              rcases hpr with rfl | hpr
              · exact absurd hmeq.symm hpeq
              · exact ⟨pr, hpr, hmeq⟩
            · rintro ⟨pr, hpr, hmeq⟩
              exact ⟨pr, List.mem_cons_of_mem _ hpr, hmeq⟩
          have heq_prev : (0 < p ∧ InPairSlots posOf ((id1, id2) :: tl) (p - 1)) ↔
              (0 < p ∧ InPairSlots posOf tl (p - 1)) := by
            constructor
            · rintro ⟨hp0, pr, hpr, hmeq⟩
              rw [List.mem_cons] at hpr
              rcases hpr with rfl | hpr
              · simp only at hmeq; dsimp only [pLo] at hpeq1; omega
              · exact ⟨hp0, pr, hpr, hmeq⟩
            · rintro ⟨hp0, pr, hpr, hmeq⟩
              exact ⟨hp0, pr, List.mem_cons_of_mem _ hpr, hmeq⟩
          have ht2p : t2.getLeaf p = t.getLeaf p := by
            rw [hg2 p (Nat.zero_le _) hp]; simp only [hpeq1, ↓reduceIte]
            rw [hg1 p (Nat.zero_le _) hp]; simp only [hpeq, ↓reduceIte]
          rw [ht2p]
          by_cases h1 : InPairSlots posOf tl p
          · simp [h1, heq_in.mpr h1]
          · by_cases h2 : 0 < p ∧ InPairSlots posOf tl (p - 1)
            · simp [h1, h2, mt heq_in.mp h1, heq_prev.mpr h2]
            · simp [h1, h2, mt heq_in.mp h1, mt heq_prev.mp h2]
    · simp only [List.length_cons]
      have hmul : (tl.length + 1) * (2 * t.height + 3) =
          tl.length * (2 * t.height + 3) + (2 * t.height + 3) := by ring
      rw [hh2, hh1] at ht3
      rw [hh1] at ht2
      omega

/-- Phase C: swaps each crossing pair `(id1, id2)` in `(order, posOf)` and restores both
individual active leaves in `tree`. -/
def swapRestorePairsM (wR : ℕ) (tagged : Array (Bool × ℝ × ℝ)) :
    List (ℕ × ℕ) → Array ℕ → Array ℕ → SweepTree →
      TimeM ℕ (Array ℕ × Array ℕ × SweepTree)
  | [], order, posOf, t => pure (order, posOf, t)
  | (id1, id2) :: rest, order, posOf, t => do
    tick1
    let pLo := min (atIdx posOf id1) (atIdx posOf id2)
    let u := atIdx order pLo
    let v := atIdx order (pLo + 1)
    let order1 ← arrSetM order pLo v
    let order2 ← arrSetM order1 (pLo + 1) u
    let posOf1 ← arrSetM posOf v pLo
    let posOf2 ← arrSetM posOf1 u (pLo + 1)
    let t1 ← sweepTreeSetM wR pLo (singleLeaf (isBlueOf tagged v)) t
    let t2 ← sweepTreeSetM wR (pLo + 1) (singleLeaf (isBlueOf tagged u)) t1
    swapRestorePairsM wR tagged rest order2 posOf2 t2

/-- Specification and `O(|ps| log N)` time bound of `swapRestorePairsM`. -/
theorem swapRestorePairsM_spec (wR : ℕ) (tagged : Array (Bool × ℝ × ℝ))
    (ps : List (ℕ × ℕ)) (order posOf : Array ℕ) (t : SweepTree)
    (hperm : IsPermPair tagged.size order posOf)
    (hv : t.Valid wR 0 tagged.size)
    (hbounds : ∀ pr ∈ ps,
      pr.1 < tagged.size ∧ pr.2 < tagged.size ∧
      min (atIdx posOf pr.1) (atIdx posOf pr.2) + 1 < tagged.size ∧
      max (atIdx posOf pr.1) (atIdx posOf pr.2) =
        min (atIdx posOf pr.1) (atIdx posOf pr.2) + 1)
    (hsep : ∀ pr1 ∈ ps, ∀ pr2 ∈ ps, pr1 ≠ pr2 →
      let a := min (atIdx posOf pr1.1) (atIdx posOf pr1.2)
      let b := min (atIdx posOf pr2.1) (atIdx posOf pr2.2)
      a + 1 < b ∨ b + 1 < a)
    (hnd : ps.Nodup) :
    let res := (swapRestorePairsM wR tagged ps order posOf t).ret
    IsPermPair tagged.size res.1 res.2.1 ∧
    res.2.2.Valid wR 0 tagged.size ∧
    res.2.2.height = t.height ∧
    (∀ p, p < tagged.size →
      atIdx res.1 p =
        if decProp (InPairSlots posOf ps p) then atIdx order (p + 1)
        else if decProp (0 < p ∧ InPairSlots posOf ps (p - 1)) then atIdx order (p - 1)
        else atIdx order p) ∧
    (∀ p, p < tagged.size →
      res.2.2.getLeaf p =
        if decProp (InPairSlots posOf ps p ∨ (0 < p ∧ InPairSlots posOf ps (p - 1))) then
          singleLeaf (isBlueOf tagged (atIdx res.1 p))
        else t.getLeaf p) ∧
    (swapRestorePairsM wR tagged ps order posOf t).time ≤ ps.length * (2 * t.height + 7) := by
  induction ps generalizing order posOf t with
  | nil =>
    dsimp only
    simp only [swapRestorePairsM, TimeM.ret_pure, TimeM.time_pure, List.length_nil, zero_mul]
    refine ⟨hperm, hv, trivial, fun p _ ↦ ?_, fun p _ ↦ ?_, le_rfl⟩
    · have h1 : ¬ InPairSlots posOf [] p := by simp [InPairSlots]
      have h2 : ¬ (0 < p ∧ InPairSlots posOf [] (p - 1)) := by simp [InPairSlots]
      simp [h1, h2]
    · have h1 : ¬ (InPairSlots posOf [] p ∨ (0 < p ∧ InPairSlots posOf [] (p - 1))) := by
        simp [InPairSlots]
      simp [h1]
  | cons hd tl ih =>
    rcases hd with ⟨id1, id2⟩
    rw [List.nodup_cons] at hnd
    dsimp only
    simp only [swapRestorePairsM, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      ret_arrSetM, time_arrSetM]
    set pLo := min (atIdx posOf id1) (atIdx posOf id2)
    have hhd := hbounds (id1, id2) (by simp)
    have hpLo_lt : pLo + 1 < tagged.size := hhd.2.2.1
    set u := atIdx order pLo
    set v := atIdx order (pLo + 1)
    have hu_lt : u < tagged.size := (hperm.2.2.1 pLo (by omega)).1
    have hv_lt : v < tagged.size := (hperm.2.2.1 (pLo + 1) hpLo_lt).1
    have hpos_u : atIdx posOf u = pLo := (hperm.2.2.1 pLo (by omega)).2
    have hpos_v : atIdx posOf v = pLo + 1 := (hperm.2.2.1 (pLo + 1) hpLo_lt).2
    have huv_ne : u ≠ v := fun h ↦ by
      have heq : pLo = pLo + 1 := hpos_u.symm.trans ((congrArg (atIdx posOf) h).trans hpos_v)
      omega
    set order1 := order.setIfInBounds pLo v
    set order2 := order1.setIfInBounds (pLo + 1) u
    set posOf1 := posOf.setIfInBounds v pLo
    set posOf2 := posOf1.setIfInBounds u (pLo + 1)
    have hsz_o : order.size = tagged.size := hperm.1
    have hsz_p : posOf.size = tagged.size := hperm.2.1
    have hsz_o1 : order1.size = tagged.size := by simp [order1, hsz_o]
    have hsz_o2 : order2.size = tagged.size := by simp [order2, hsz_o1]
    have hsz_p1 : posOf1.size = tagged.size := by simp [posOf1, hsz_p]
    have hsz_p2 : posOf2.size = tagged.size := by simp [posOf2, hsz_p1]
    have ho2_at : ∀ p, p < tagged.size →
        atIdx order2 p = if p = pLo then v else if p = pLo + 1 then u else atIdx order p := by
      intro p hp
      rw [atIdx_setIfInBounds (by rw [hsz_o1]; exact hp),
          atIdx_setIfInBounds (by rw [hsz_o]; exact hp)]
      by_cases h1 : p = pLo + 1
      · simp [h1]
      · simp [h1]
    have hp2_at : ∀ id, id < tagged.size →
        atIdx posOf2 id =
          if id = u then pLo + 1 else if id = v then pLo else atIdx posOf id := by
      intro id hid
      rw [atIdx_setIfInBounds (by rw [hsz_p1]; exact hid)]
      by_cases h1 : id = u
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        exact atIdx_setIfInBounds (by rw [hsz_p]; exact hid)
    have hperm2 : IsPermPair tagged.size order2 posOf2 := by
      refine ⟨hsz_o2, hsz_p2, fun p hp ↦ ?_, fun id hid ↦ ?_⟩
      · rw [ho2_at p hp]
        by_cases h1 : p = pLo
        · rw [h1]
          simp only [↓reduceIte, hv_lt, true_and]
          rw [hp2_at v hv_lt]; simp [huv_ne.symm]
        · by_cases h2 : p = pLo + 1
          · rw [h2]
            have hne0 : pLo + 1 ≠ pLo := by omega
            simp only [hne0, ↓reduceIte, hu_lt, true_and]
            rw [hp2_at u hu_lt]; simp
          · simp only [h1, h2, ↓reduceIte]
            have ho_lt := (hperm.2.2.1 p hp).1
            have ho_pos := (hperm.2.2.1 p hp).2
            have hne_u : atIdx order p ≠ u := fun heq ↦ h1 (by rw [← ho_pos, heq, hpos_u])
            have hne_v : atIdx order p ≠ v := fun heq ↦ h2 (by rw [← ho_pos, heq, hpos_v])
            refine ⟨ho_lt, ?_⟩
            rw [hp2_at _ ho_lt]; simp [hne_u, hne_v, ho_pos]
      · rw [hp2_at id hid]
        by_cases h1 : id = u
        · rw [h1]
          simp only [↓reduceIte, hpLo_lt, true_and]
          rw [ho2_at (pLo + 1) hpLo_lt]; simp
        · by_cases h2 : id = v
          · rw [h2]
            simp only [huv_ne.symm, ↓reduceIte]
            refine ⟨by omega, ?_⟩
            rw [ho2_at pLo (by omega)]; simp
          · simp only [h1, h2, ↓reduceIte]
            have hp_lt := (hperm.2.2.2 id hid).1
            have hp_ord := (hperm.2.2.2 id hid).2
            have hne1 : atIdx posOf id ≠ pLo := fun heq ↦ h1 (by rw [← hp_ord, heq])
            have hne2 : atIdx posOf id ≠ pLo + 1 := fun heq ↦ h2 (by rw [← hp_ord, heq])
            refine ⟨hp_lt, ?_⟩
            rw [ho2_at _ hp_lt]; simp [hne1, hne2, hp_ord]
    have hsep_hd : ∀ pr ∈ tl,
        pLo + 1 < min (atIdx posOf pr.1) (atIdx posOf pr.2) ∨
        min (atIdx posOf pr.1) (atIdx posOf pr.2) + 1 < pLo := by
      intro pr hpr
      have hne : (id1, id2) ≠ pr := fun h ↦ hnd.1 (h ▸ hpr)
      exact hsep (id1, id2) (by simp) pr (List.mem_cons_of_mem _ hpr) hne
    have hpos_tl_eq : ∀ pr ∈ tl,
        atIdx posOf2 pr.1 = atIdx posOf pr.1 ∧ atIdx posOf2 pr.2 = atIdx posOf pr.2 := by
      intro pr hpr
      have hb := hbounds pr (List.mem_cons_of_mem _ hpr)
      have hs := hsep_hd pr hpr
      have hne1u : pr.1 ≠ u := fun h ↦ by have : atIdx posOf pr.1 = pLo := h ▸ hpos_u; omega
      have hne1v : pr.1 ≠ v := fun h ↦ by have : atIdx posOf pr.1 = pLo + 1 := h ▸ hpos_v; omega
      have hne2u : pr.2 ≠ u := fun h ↦ by have : atIdx posOf pr.2 = pLo := h ▸ hpos_u; omega
      have hne2v : pr.2 ≠ v := fun h ↦ by have : atIdx posOf pr.2 = pLo + 1 := h ▸ hpos_v; omega
      exact ⟨by rw [hp2_at pr.1 hb.1]; simp [hne1u, hne1v],
             by rw [hp2_at pr.2 hb.2.1]; simp [hne2u, hne2v]⟩
    have hInPair_eq : ∀ q, InPairSlots posOf2 tl q ↔ InPairSlots posOf tl q := by
      intro q
      constructor
      · rintro ⟨pr, hpr, hmeq⟩
        have ⟨h1, h2⟩ := hpos_tl_eq pr hpr
        exact ⟨pr, hpr, by rw [← h1, ← h2]; exact hmeq⟩
      · rintro ⟨pr, hpr, hmeq⟩
        have ⟨h1, h2⟩ := hpos_tl_eq pr hpr
        exact ⟨pr, hpr, by rw [h1, h2]; exact hmeq⟩
    have hbounds_tl : ∀ pr ∈ tl,
        pr.1 < tagged.size ∧ pr.2 < tagged.size ∧
        min (atIdx posOf2 pr.1) (atIdx posOf2 pr.2) + 1 < tagged.size ∧
        max (atIdx posOf2 pr.1) (atIdx posOf2 pr.2) =
          min (atIdx posOf2 pr.1) (atIdx posOf2 pr.2) + 1 := by
      intro pr hpr
      have hb := hbounds pr (List.mem_cons_of_mem _ hpr)
      have ⟨h1, h2⟩ := hpos_tl_eq pr hpr
      rw [h1, h2]; exact hb
    have hsep_tl : ∀ pr1 ∈ tl, ∀ pr2 ∈ tl, pr1 ≠ pr2 →
        let a := min (atIdx posOf2 pr1.1) (atIdx posOf2 pr1.2)
        let b := min (atIdx posOf2 pr2.1) (atIdx posOf2 pr2.2)
        a + 1 < b ∨ b + 1 < a := by
      intro pr1 h1 pr2 h2 hne
      have ⟨e1, e2⟩ := hpos_tl_eq pr1 h1
      have ⟨e3, e4⟩ := hpos_tl_eq pr2 h2
      dsimp only; rw [e1, e2, e3, e4]
      exact hsep pr1 (List.mem_cons_of_mem _ h1) pr2 (List.mem_cons_of_mem _ h2) hne
    obtain ⟨hv1, hh1, hg1, ht1⟩ :=
      sweepTreeSetM_spec wR pLo (singleLeaf (isBlueOf tagged v)) hv (Nat.zero_le _) (by omega)
    set t1 := (sweepTreeSetM wR pLo (singleLeaf (isBlueOf tagged v)) t).ret
    obtain ⟨hv2, hh2, hg2, ht2⟩ :=
      sweepTreeSetM_spec wR (pLo + 1) (singleLeaf (isBlueOf tagged u)) hv1 (Nat.zero_le _) hpLo_lt
    set t2 := (sweepTreeSetM wR (pLo + 1) (singleLeaf (isBlueOf tagged u)) t1).ret
    obtain ⟨hperm3, hv3, hh3, ho3, hg3, ht3⟩ :=
      ih order2 posOf2 t2 hperm2 hv2 hbounds_tl hsep_tl hnd.2
    have hnot_in_tl : ¬ InPairSlots posOf tl pLo := by
      rintro ⟨pr, hpr, hmeq⟩; rcases hsep_hd pr hpr with h | h <;> omega
    have hnot_prev_tl : ¬ (0 < pLo ∧ InPairSlots posOf tl (pLo - 1)) := by
      rintro ⟨_, pr, hpr, hmeq⟩; rcases hsep_hd pr hpr with h | h <;> omega
    have hnot_in_tl1 : ¬ InPairSlots posOf tl (pLo + 1) := by
      rintro ⟨pr, hpr, hmeq⟩; rcases hsep_hd pr hpr with h | h <;> omega
    have hnot_prev_tl1 : ¬ (0 < pLo + 1 ∧ InPairSlots posOf tl (pLo + 1 - 1)) := by
      rintro ⟨_, pr, hpr, hmeq⟩; rcases hsep_hd pr hpr with h | h <;> omega
    have ho3_final : ∀ p, p < tagged.size →
        atIdx (swapRestorePairsM wR tagged tl order2 posOf2 t2).ret.1 p =
          if decProp (InPairSlots posOf ((id1, id2) :: tl) p) then atIdx order (p + 1)
          else if decProp (0 < p ∧ InPairSlots posOf ((id1, id2) :: tl) (p - 1)) then
            atIdx order (p - 1)
          else atIdx order p := by
      intro p hp
      rw [ho3 p hp]
      by_cases hpeq : p = pLo
      · rw [hpeq]
        have hin : InPairSlots posOf ((id1, id2) :: tl) pLo := ⟨(id1, id2), by simp, rfl⟩
        have hn1 : ¬ InPairSlots posOf2 tl pLo := mt (hInPair_eq pLo).mp hnot_in_tl
        have hn2 : ¬ (0 < pLo ∧ InPairSlots posOf2 tl (pLo - 1)) := fun h ↦
          hnot_prev_tl ⟨h.1, (hInPair_eq (pLo - 1)).mp h.2⟩
        simp only [decProp_eq_true, hn1, hn2, hin, ↓reduceIte]
        rw [ho2_at pLo (by omega)]; simp [v]
      · by_cases hpeq1 : p = pLo + 1
        · rw [hpeq1]
          have hnin : ¬ InPairSlots posOf ((id1, id2) :: tl) (pLo + 1) := by
            rintro ⟨pr, hpr, hmeq⟩
            rw [List.mem_cons] at hpr
            rcases hpr with rfl | hpr
            · dsimp only [pLo] at hmeq; omega
            · exact hnot_in_tl1 ⟨pr, hpr, hmeq⟩
          have hin_pLo : InPairSlots posOf ((id1, id2) :: tl) pLo := ⟨(id1, id2), by simp, rfl⟩
          have hn1 : ¬ InPairSlots posOf2 tl (pLo + 1) := mt (hInPair_eq (pLo + 1)).mp hnot_in_tl1
          have hn2 : ¬ InPairSlots posOf2 tl pLo := mt (hInPair_eq pLo).mp hnot_in_tl
          simp only [decProp_eq_true, hn1, hnin, Nat.add_sub_cancel, hn2, hin_pLo, Nat.succ_pos,
            and_false, and_true, ↓reduceIte]
          rw [ho2_at (pLo + 1) hpLo_lt]
          simp [u]
        · have heq_in : InPairSlots posOf ((id1, id2) :: tl) p ↔ InPairSlots posOf2 tl p := by
            rw [hInPair_eq]
            constructor
            · rintro ⟨pr, hpr, hmeq⟩
              rw [List.mem_cons] at hpr
              rcases hpr with rfl | hpr
              · exact absurd hmeq.symm hpeq
              · exact ⟨pr, hpr, hmeq⟩
            · rintro ⟨pr, hpr, hmeq⟩
              exact ⟨pr, List.mem_cons_of_mem _ hpr, hmeq⟩
          have heq_prev : (0 < p ∧ InPairSlots posOf ((id1, id2) :: tl) (p - 1)) ↔
              (0 < p ∧ InPairSlots posOf2 tl (p - 1)) := by
            rw [hInPair_eq]
            constructor
            · rintro ⟨hp0, pr, hpr, hmeq⟩
              rw [List.mem_cons] at hpr
              rcases hpr with rfl | hpr
              · simp only at hmeq; dsimp only [pLo] at hpeq1; omega
              · exact ⟨hp0, pr, hpr, hmeq⟩
            · rintro ⟨hp0, pr, hpr, hmeq⟩
              exact ⟨hp0, pr, List.mem_cons_of_mem _ hpr, hmeq⟩
          by_cases h1 : InPairSlots posOf2 tl p
          · have h1' := (hInPair_eq p).mp h1
            rcases h1' with ⟨pr, hpr, hmeq⟩
            have hlt_p1 : p + 1 < tagged.size := by
              have hb := hbounds pr (List.mem_cons_of_mem _ hpr)
              omega
            have hsep_p := hsep_hd pr hpr
            have hp1_ne1 : p + 1 ≠ pLo := by omega
            simp only [decProp_eq_true, h1, heq_in.mpr h1, ↓reduceIte]
            rw [ho2_at (p + 1) hlt_p1]; simp [hp1_ne1, hpeq]
          · by_cases h2 : 0 < p ∧ InPairSlots posOf2 tl (p - 1)
            · have h2' := (hInPair_eq (p - 1)).mp h2.2
              rcases h2' with ⟨pr, hpr, hmeq⟩
              have hsep_p := hsep_hd pr hpr
              have hpm_ne1 : p - 1 ≠ pLo := by omega
              have hpm_ne2 : p - 1 ≠ pLo + 1 := by omega
              simp only [decProp_eq_true, h1, h2, mt heq_in.mp h1, heq_prev.mpr h2, ↓reduceIte]
              rw [ho2_at (p - 1) (by omega)]; simp [hpm_ne1, hpm_ne2]
            · simp only [decProp_eq_true, h1, h2, mt heq_in.mp h1, mt heq_prev.mp h2, ↓reduceIte]
              rw [ho2_at p hp]; simp [hpeq, hpeq1]
    refine ⟨hperm3, hv3, by rw [hh3, hh2, hh1], ho3_final, fun p hp ↦ ?_, ?_⟩
    · rw [hg3 p hp]
      by_cases hpeq : p = pLo
      · rw [hpeq]
        have hin : InPairSlots posOf ((id1, id2) :: tl) pLo := ⟨(id1, id2), by simp, rfl⟩
        have hn : ¬ (InPairSlots posOf2 tl pLo ∨ (0 < pLo ∧ InPairSlots posOf2 tl (pLo - 1))) := by
          rintro (h | ⟨hp0, h⟩)
          · exact hnot_in_tl ((hInPair_eq pLo).mp h)
          · exact hnot_prev_tl ⟨hp0, (hInPair_eq (pLo - 1)).mp h⟩
        simp only [decProp_eq_true, hn, hin, true_or, ↓reduceIte]
        have hne1 : pLo ≠ pLo + 1 := by omega
        rw [hg2 pLo (Nat.zero_le _) (by omega)]; simp only [hne1, ↓reduceIte]
        rw [hg1 pLo (Nat.zero_le _) (by omega)]; simp only [↓reduceIte]
        have ho_val := ho3_final pLo (by omega)
        simp only [decProp_eq_true, hin, ↓reduceIte] at ho_val
        rw [ho_val]
      · by_cases hpeq1 : p = pLo + 1
        · rw [hpeq1]
          have hin_pLo : InPairSlots posOf ((id1, id2) :: tl) pLo := ⟨(id1, id2), by simp, rfl⟩
          have hn1 : ¬ InPairSlots posOf2 tl (pLo + 1) := mt (hInPair_eq (pLo + 1)).mp hnot_in_tl1
          have hn2 : ¬ InPairSlots posOf2 tl pLo := mt (hInPair_eq pLo).mp hnot_in_tl
          simp only [decProp_eq_true, Nat.add_sub_cancel, Nat.succ_pos, hn1, hn2, hin_pLo,
            and_false, and_true, or_false, or_true, ↓reduceIte]
          rw [hg2 (pLo + 1) (Nat.zero_le _) hpLo_lt]; simp only [↓reduceIte]
          have ho_val := ho3_final (pLo + 1) hpLo_lt
          have hnin : ¬ InPairSlots posOf ((id1, id2) :: tl) (pLo + 1) := by
            rintro ⟨pr, hpr, hmeq⟩
            rw [List.mem_cons] at hpr
            rcases hpr with rfl | hpr
            · dsimp only [pLo] at hmeq; omega
            · exact hnot_in_tl1 ⟨pr, hpr, hmeq⟩
          simp only [decProp_eq_true, Nat.add_sub_cancel, Nat.succ_pos, hnin, hin_pLo,
            and_true, ↓reduceIte] at ho_val
          rw [ho_val]
        · have heq_or : (InPairSlots posOf ((id1, id2) :: tl) p ∨
              (0 < p ∧ InPairSlots posOf ((id1, id2) :: tl) (p - 1))) ↔
              (InPairSlots posOf2 tl p ∨ (0 < p ∧ InPairSlots posOf2 tl (p - 1))) := by
            constructor
            · rintro (⟨pr, hpr, hmeq⟩ | ⟨hp0, pr, hpr, hmeq⟩)
              · rw [List.mem_cons] at hpr
                rcases hpr with rfl | hpr
                · exact absurd hmeq.symm hpeq
                · exact Or.inl ((hInPair_eq p).mpr ⟨pr, hpr, hmeq⟩)
              · rw [List.mem_cons] at hpr
                rcases hpr with rfl | hpr
                · simp only at hmeq; dsimp only [pLo] at hpeq1; omega
                · exact Or.inr ⟨hp0, (hInPair_eq (p - 1)).mpr ⟨pr, hpr, hmeq⟩⟩
            · rintro (h | ⟨hp0, h⟩)
              · rcases (hInPair_eq p).mp h with ⟨pr, hpr, hmeq⟩
                exact Or.inl ⟨pr, List.mem_cons_of_mem _ hpr, hmeq⟩
              · rcases (hInPair_eq (p - 1)).mp h with ⟨pr, hpr, hmeq⟩
                exact Or.inr ⟨hp0, pr, List.mem_cons_of_mem _ hpr, hmeq⟩
          by_cases hcond : InPairSlots posOf2 tl p ∨ (0 < p ∧ InPairSlots posOf2 tl (p - 1))
          · simp only [decProp_eq_true, hcond, heq_or.mpr hcond, ↓reduceIte]
          · simp only [decProp_eq_true, hcond, mt heq_or.mp hcond, ↓reduceIte]
            rw [hg2 p (Nat.zero_le _) hp]; simp only [hpeq1, ↓reduceIte]
            rw [hg1 p (Nat.zero_le _) hp]; simp only [hpeq, ↓reduceIte]
    · simp only [List.length_cons]
      have hmul : (tl.length + 1) * (2 * t.height + 7) =
          tl.length * (2 * t.height + 7) + (2 * t.height + 7) := by ring
      rw [hh2, hh1] at ht3
      rw [hh1] at ht2
      omega

/-- Universal paired sum transfer: if disjoint adjacent pairs `{k, k+1}` satisfy
`g k + g (k+1) = h k + h (k+1)` and all remaining singletons satisfy `g k = h k`,
then `∑ k < N, g k = ∑ k < N, h k`. -/
theorem sum_range_paired_eq (N : ℕ) (M : ℕ → Prop) (g h : ℕ → ℕ)
    (hdisj : ∀ k, M k → ¬ M (k + 1))
    (hbound : ∀ k, M k → k + 1 < N)
    (hpair : ∀ k, M k → g k + g (k + 1) = h k + h (k + 1))
    (hsingle : ∀ k, k < N → ¬ M k → ¬ (0 < k ∧ M (k - 1)) → g k = h k) :
    (Finset.range N).sum g = (Finset.range N).sum h := by
  have haux : ∀ m, m ≤ N → ¬ (0 < m ∧ M (m - 1)) →
      (Finset.range m).sum g = (Finset.range m).sum h := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmN hnotM
      cases m with
      | zero => simp
      | succ k =>
        have hnk : ¬ M k := fun hk ↦ hnotM ⟨Nat.succ_pos k, by simpa using hk⟩
        by_cases hprev : 0 < k ∧ M (k - 1)
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hprev.1)
          have hMj : M j := by simpa using hprev.2
          have hnot_j : ¬ (0 < j ∧ M (j - 1)) := by
            rintro ⟨hj0, hMjm⟩
            have heq : j - 1 + 1 = j := by omega
            exact hdisj (j - 1) hMjm (heq ▸ hMj)
          have hih := ih j (by omega) (by omega) hnot_j
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, hih, add_assoc, add_assoc, hpair j hMj]
        · have hih := ih k (by omega) (by omega) hprev
          rw [Finset.sum_range_succ, Finset.sum_range_succ, hih, hsingle k (by omega) hnk hprev]
  refine haux N le_rfl ?_
  rintro ⟨hN0, hM⟩
  have := hbound (N - 1) hM
  omega

end Papers.arxiv_2401_02897
