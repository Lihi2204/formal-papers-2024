module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted
   run-lengths", arXiv:2410.18458 (v1), https://arxiv.org/abs/2410.18458v1, DOI:
   https://doi.org/10.1007/s40314-024-03055-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18458.BalancedCodes
public import Papers.arxiv_2410_18458.RunLengthCodes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Balanced Non-Overlapping Codes with Restricted Run-Lengths

Formalizes the recursive balanced run-length-restricted partition construction
(`Construction 6`, L489–L518) of Lidija Stanovnik, Miha Moškon, and
Miha Mraz, *"On maximal almost balanced non-overlapping codes and non-overlapping codes with
restricted run-lengths"* (`arXiv:2410.18458v1`), under standard Lean axioms:

- **Combined `ε`-balanced `l`-run-restricted recursive partition (`Construction 6`)**:
  `balRllLeftStep` (`X_i^j`), `balRllRightStep` (`Y_i^j`), `balRllLevelUnion`,
  `BalancedRLLPartition`, canonical embedding `BalancedRLLPartition.toRLLPartition`,
  `BalancedRLLPartition.code_eq_filter`, `BalancedRLLPartition.code_isNonOverlapping`,
  `BalancedRLLPartition.code_isEpsBalanced`, `BalancedRLLPartition.code_hasMaxRun`, pruning
  extraction `FimmelPartition.toBalancedRLLPartition` from `FimmelPartition`, and the concrete
  non-vacuity witness `balancedRllBoolWitness`.

## Main declarations

- `Papers.arxiv_2410_18458.balRllLeftStep`, `Papers.arxiv_2410_18458.balRllRightStep`,
  `Papers.arxiv_2410_18458.balRllLevelUnion`,
  `Papers.arxiv_2410_18458.BalancedRLLPartition`,
  `Papers.arxiv_2410_18458.BalancedRLLPartition.code`,
  `Papers.arxiv_2410_18458.BalancedRLLPartition.toRLLPartition`,
  `Papers.arxiv_2410_18458.BalancedRLLPartition.code_eq_filter`,
  `Papers.arxiv_2410_18458.BalancedRLLPartition.code_isNonOverlapping`,
  `Papers.arxiv_2410_18458.BalancedRLLPartition.code_isEpsBalanced`,
  `Papers.arxiv_2410_18458.BalancedRLLPartition.code_hasMaxRun`,
  `Papers.arxiv_2410_18458.FimmelPartition.toBalancedRLLPartition`,
  `Papers.arxiv_2410_18458.balancedRllBoolWitness`.

## Source correspondence

Corresponds to `main.tex`:
- Construction 6 (`\label{construction:e-balanced-l-run-length}`, L493–L518) —
  `balRllLeftStep`, `balRllRightStep`, `balRllLevelUnion`, `BalancedRLLPartition`,
  `BalancedRLLPartition.toRLLPartition`, `BalancedRLLPartition.code_eq_filter`,
  `FimmelPartition.toBalancedRLLPartition`, `balancedRllBoolWitness`.

## Formalization Notes

None (`README.md#formalization-notes`). Minor typographical normalizations in Construction 6
(`\label{construction:e-balanced-l-run-length}`, L495, L504, L509):
1. Line 495 prints `i` instead of `n` in the code union
   `⋃_{j=j_min}^{j_max} (X_n^j ∪ Y_n^j ∪ ⋃_{k=2}^{n-2} ...)`.
2. Lines 504 and 509 omit the boundary guard `1 ≤ j` on the `L_1^1 R_{i-1}^{j-1}` and
   `L_{i-1}^{j-1} R_1^1` branches of `X_i^j` and `Y_i^j` when `j = 0`.
3. Line 480's bound `1 ≤ l < n - 1` is inherited here so `i ≤ l + 1` and `l + 2 ≤ i` are
   coherent up to `n`.
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Balanced run-length-limited recursive partition construction -/

/-- Filtered prefix-concatenation set `X_i^j` consisting of words `[x] ++ y` with positive-letter
count `j`, where `[x] ∈ leftBal 1 0` and `y ∈ rightBal (i - 1) j`, or (when `1 ≤ j`)
`[x] ∈ leftBal 1 1` and `y ∈ rightBal (i - 1) (j - 1)`, and `y` starts with at most `l - 1`
consecutive copies of `x`. -/
def balRllLeftStep {α : Type*} [DecidableEq α]
    (leftBal rightBal : ℕ → ℕ → Finset (List α)) (l i j : ℕ) : Finset (List α) :=
  (((leftBal 1 0 ×ˢ rightBal (i - 1) j).filter fun p ↦
    if h : p.1.length = 1 then List.leadingRun (p.1[0]'(by omega)) p.2 ≤ l - 1
    else True).image fun p ↦ p.1 ++ p.2) ∪
  if 1 ≤ j then
    ((leftBal 1 1 ×ˢ rightBal (i - 1) (j - 1)).filter fun p ↦
      if h : p.1.length = 1 then List.leadingRun (p.1[0]'(by omega)) p.2 ≤ l - 1
      else True).image fun p ↦ p.1 ++ p.2
  else ∅

lemma balRllLeftStep_def {α : Type*} [DecidableEq α]
    (leftBal rightBal : ℕ → ℕ → Finset (List α)) (l i j : ℕ) :
    balRllLeftStep leftBal rightBal l i j =
      (((leftBal 1 0 ×ˢ rightBal (i - 1) j).filter fun p ↦
        if h : p.1.length = 1 then List.leadingRun (p.1[0]'(by omega)) p.2 ≤ l - 1
        else True).image fun p ↦ p.1 ++ p.2) ∪
      if 1 ≤ j then
        ((leftBal 1 1 ×ˢ rightBal (i - 1) (j - 1)).filter fun p ↦
          if h : p.1.length = 1 then List.leadingRun (p.1[0]'(by omega)) p.2 ≤ l - 1
          else True).image fun p ↦ p.1 ++ p.2
      else ∅ := by rfl

@[simp, grind =] lemma mem_balRllLeftStep_iff {α : Type*} [DecidableEq α]
    {leftBal rightBal : ℕ → ℕ → Finset (List α)} {l i j : ℕ} {w : List α} :
    w ∈ balRllLeftStep leftBal rightBal l i j ↔
      (∃ u ∈ leftBal 1 0, ∃ y ∈ rightBal (i - 1) j,
        (∀ x : α, u = [x] → List.leadingRun x y ≤ l - 1) ∧ u ++ y = w) ∨
      (1 ≤ j ∧ ∃ u ∈ leftBal 1 1, ∃ y ∈ rightBal (i - 1) (j - 1),
        (∀ x : α, u = [x] → List.leadingRun x y ≤ l - 1) ∧ u ++ y = w) := by
  rw [balRllLeftStep_def, Finset.mem_union]
  refine or_congr ?_ ?_
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    refine ⟨fun ⟨u, y, ⟨⟨hu, hy⟩, hrun⟩, h⟩ ↦
        ⟨u, hu, y, hy, fun x hx ↦ by subst hx; simpa using hrun, h⟩,
      fun ⟨u, hu, y, hy, hrun, h⟩ ↦ ⟨u, y, ⟨⟨hu, hy⟩, ?_⟩, h⟩⟩
    split_ifs with hlen
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen; exact hrun x rfl
  · by_cases hj : 1 ≤ j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
      refine ⟨fun ⟨u, y, ⟨⟨hu, hy⟩, hrun⟩, h⟩ ↦
          ⟨hj, u, hu, y, hy, fun x hx ↦ by subst hx; simpa using hrun, h⟩,
        fun ⟨_, u, hu, y, hy, hrun, h⟩ ↦ ⟨u, y, ⟨⟨hu, hy⟩, ?_⟩, h⟩⟩
      split_ifs with hlen
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen; exact hrun x rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      simp [hj]

/-- Filtered suffix-concatenation set `Y_i^j` consisting of words `y ++ [x]` with positive-letter
count `j`, where `y ∈ leftBal (i - 1) j` and `[x] ∈ rightBal 1 0`, or (when `1 ≤ j`)
`y ∈ leftBal (i - 1) (j - 1)` and `[x] ∈ rightBal 1 1`, and `y` ends with at most `l - 1`
consecutive copies of `x`. -/
def balRllRightStep {α : Type*} [DecidableEq α]
    (leftBal rightBal : ℕ → ℕ → Finset (List α)) (l i j : ℕ) : Finset (List α) :=
  (((leftBal (i - 1) j ×ˢ rightBal 1 0).filter fun p ↦
    if h : p.2.length = 1 then List.leadingRun (p.2[0]'(by omega)) p.1.reverse ≤ l - 1
    else True).image fun p ↦ p.1 ++ p.2) ∪
  if 1 ≤ j then
    ((leftBal (i - 1) (j - 1) ×ˢ rightBal 1 1).filter fun p ↦
      if h : p.2.length = 1 then List.leadingRun (p.2[0]'(by omega)) p.1.reverse ≤ l - 1
      else True).image fun p ↦ p.1 ++ p.2
  else ∅

lemma balRllRightStep_def {α : Type*} [DecidableEq α]
    (leftBal rightBal : ℕ → ℕ → Finset (List α)) (l i j : ℕ) :
    balRllRightStep leftBal rightBal l i j =
      (((leftBal (i - 1) j ×ˢ rightBal 1 0).filter fun p ↦
        if h : p.2.length = 1 then List.leadingRun (p.2[0]'(by omega)) p.1.reverse ≤ l - 1
        else True).image fun p ↦ p.1 ++ p.2) ∪
      if 1 ≤ j then
        ((leftBal (i - 1) (j - 1) ×ˢ rightBal 1 1).filter fun p ↦
          if h : p.2.length = 1 then List.leadingRun (p.2[0]'(by omega)) p.1.reverse ≤ l - 1
          else True).image fun p ↦ p.1 ++ p.2
      else ∅ := by rfl

@[simp, grind =] lemma mem_balRllRightStep_iff {α : Type*} [DecidableEq α]
    {leftBal rightBal : ℕ → ℕ → Finset (List α)} {l i j : ℕ} {w : List α} :
    w ∈ balRllRightStep leftBal rightBal l i j ↔
      (∃ y ∈ leftBal (i - 1) j, ∃ v ∈ rightBal 1 0,
        (∀ x : α, v = [x] → List.leadingRun x y.reverse ≤ l - 1) ∧ y ++ v = w) ∨
      (1 ≤ j ∧ ∃ y ∈ leftBal (i - 1) (j - 1), ∃ v ∈ rightBal 1 1,
        (∀ x : α, v = [x] → List.leadingRun x y.reverse ≤ l - 1) ∧ y ++ v = w) := by
  rw [balRllRightStep_def, Finset.mem_union]
  refine or_congr ?_ ?_
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    refine ⟨fun ⟨y, v, ⟨⟨hy, hv⟩, hrun⟩, h⟩ ↦
        ⟨y, hy, v, hv, fun x hx ↦ by subst hx; simpa using hrun, h⟩,
      fun ⟨y, hy, v, hv, hrun, h⟩ ↦ ⟨y, v, ⟨⟨hy, hv⟩, ?_⟩, h⟩⟩
    split_ifs with hlen
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen; exact hrun x rfl
  · by_cases hj : 1 ≤ j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
      refine ⟨fun ⟨y, v, ⟨⟨hy, hv⟩, hrun⟩, h⟩ ↦
          ⟨hj, y, hy, v, hv, fun x hx ↦ by subst hx; simpa using hrun, h⟩,
        fun ⟨_, y, hy, v, hv, hrun, h⟩ ↦ ⟨y, v, ⟨⟨hy, hv⟩, ?_⟩, h⟩⟩
      split_ifs with hlen
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen; exact hrun x rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      simp [hj]

/-- Level union of words of length `i` with `j` positive letters in the balanced `l`-run-limited
recursive partition construction. -/
def balRllLevelUnion {α : Type*} [DecidableEq α]
    (leftBal rightBal : ℕ → ℕ → Finset (List α)) (l i j : ℕ) : Finset (List α) :=
  if i ≤ l + 1 then
    (Finset.Icc 1 (i - 1)).biUnion fun k ↦
      (Finset.Icc (macaulayRamp ((k : ℤ) + j - i)) (min j k)).biUnion fun m ↦
        wordMul (leftBal k m) (rightBal (i - k) (j - m))
  else
    balRllLeftStep leftBal rightBal l i j ∪ balRllRightStep leftBal rightBal l i j ∪
      (Finset.Icc 2 (i - 2)).biUnion fun k ↦
        (Finset.Icc (macaulayRamp ((k : ℤ) + j - i)) (min j k)).biUnion fun m ↦
          wordMul (leftBal k m) (rightBal (i - k) (j - m))

lemma balRllLevelUnion_def {α : Type*} [DecidableEq α]
    (leftBal rightBal : ℕ → ℕ → Finset (List α)) (l i j : ℕ) :
    balRllLevelUnion leftBal rightBal l i j =
      if i ≤ l + 1 then
        (Finset.Icc 1 (i - 1)).biUnion fun k ↦
          (Finset.Icc (macaulayRamp ((k : ℤ) + j - i)) (min j k)).biUnion fun m ↦
            wordMul (leftBal k m) (rightBal (i - k) (j - m))
      else
        balRllLeftStep leftBal rightBal l i j ∪ balRllRightStep leftBal rightBal l i j ∪
          (Finset.Icc 2 (i - 2)).biUnion fun k ↦
            (Finset.Icc (macaulayRamp ((k : ℤ) + j - i)) (min j k)).biUnion fun m ↦
              wordMul (leftBal k m) (rightBal (i - k) (j - m)) := by rfl

lemma balRllLevelUnion_of_le {α : Type*} [DecidableEq α]
    (leftBal rightBal : ℕ → ℕ → Finset (List α)) {l i : ℕ} (j : ℕ) (hi : i ≤ l + 1) :
    balRllLevelUnion leftBal rightBal l i j =
      (Finset.Icc 1 (i - 1)).biUnion fun k ↦
        (Finset.Icc (macaulayRamp ((k : ℤ) + j - i)) (min j k)).biUnion fun m ↦
          wordMul (leftBal k m) (rightBal (i - k) (j - m)) := by
  rw [balRllLevelUnion_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

lemma balRllLevelUnion_of_gt {α : Type*} [DecidableEq α]
    (leftBal rightBal : ℕ → ℕ → Finset (List α)) {l i : ℕ} (j : ℕ) (hi : l + 2 ≤ i) :
    balRllLevelUnion leftBal rightBal l i j =
      balRllLeftStep leftBal rightBal l i j ∪ balRllRightStep leftBal rightBal l i j ∪
        (Finset.Icc 2 (i - 2)).biUnion fun k ↦
          (Finset.Icc (macaulayRamp ((k : ℤ) + j - i)) (min j k)).biUnion fun m ↦
            wordMul (leftBal k m) (rightBal (i - k) (j - m)) := by
  rw [balRllLevelUnion_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Combined `ε`-balanced `l`-run-restricted recursive partition over finite alphabet `α` with
positive alphabet `posSet`, block length `n ≥ 3`, and maximum run length `1 ≤ l < n - 1`. -/
@[ext]
structure BalancedRLLPartition (α : Type*) [Fintype α] [DecidableEq α]
    (posSet : Finset α) (n l : ℕ) where
  /-- Block length is at least `3`. -/
  three_le_n : 3 ≤ n
  /-- Run-length bound is at least `1`. -/
  one_le_l : 1 ≤ l
  /-- Run-length bound satisfies `l < n - 1`. -/
  l_lt_sub_one : l < n - 1
  /-- Refined left prefix set `L_i^j` of words of length `i` with `j` positive letters. -/
  leftBal : ℕ → ℕ → Finset (List α)
  /-- Refined right suffix set `R_i^j` of words of length `i` with `j` positive letters. -/
  rightBal : ℕ → ℕ → Finset (List α)
  /-- `(L_1^0, R_1^0)` partitions negative singleton words over `α \ posSet`. -/
  union_one_zero : leftBal 1 0 ∪ rightBal 1 0 = (Finset.univ \ posSet).image ([·])
  /-- `(L_1^0, R_1^0)` is disjoint. -/
  disjoint_one_zero : Disjoint (leftBal 1 0) (rightBal 1 0)
  /-- `(L_1^1, R_1^1)` partitions positive singleton words over `posSet`. -/
  union_one_one : leftBal 1 1 ∪ rightBal 1 1 = posSet.image ([·])
  /-- `(L_1^1, R_1^1)` is disjoint. -/
  disjoint_one_one : Disjoint (leftBal 1 1) (rightBal 1 1)
  /-- `L_1 = L_1^0 ∪ L_1^1` is nonempty. -/
  left_one_nonempty : (leftBal 1 0 ∪ leftBal 1 1).Nonempty
  /-- `R_1 = R_1^0 ∪ R_1^1` is nonempty. -/
  right_one_nonempty : (rightBal 1 0 ∪ rightBal 1 1).Nonempty
  /-- For `j > i`, both `L_i^j` and `R_i^j` are empty. -/
  outside_j : ∀ {i j : ℕ}, i < j → leftBal i j = ∅ ∧ rightBal i j = ∅
  /-- For `2 ≤ i < n` and `j ≤ i`, `(L_i^j, R_i^j)` is disjoint. -/
  disjoint_step : ∀ {i j : ℕ}, 2 ≤ i → i < n → j ≤ i → Disjoint (leftBal i j) (rightBal i j)
  /-- For `2 ≤ i < n` and `j ≤ i`, `L_i^j ∪ R_i^j` equals `balRllLevelUnion ... l i j`. -/
  union_step : ∀ {i j : ℕ}, 2 ≤ i → i < n → j ≤ i →
    leftBal i j ∪ rightBal i j = balRllLevelUnion leftBal rightBal l i j
  /-- Outside `[1, n - 1]`, both `L_i^j` and `R_i^j` are empty. -/
  outside_i : ∀ {i j : ℕ}, (i = 0 ∨ n ≤ i) → leftBal i j = ∅ ∧ rightBal i j = ∅

namespace BalancedRLLPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {posSet : Finset α} {n l : ℕ}
  (P : BalancedRLLPartition α posSet n l)

/-- The `ε`-balanced `l`-run-restricted non-overlapping code generated by `P`. -/
noncomputable def code (ε : ℝ) : Finset (List α) :=
  (Finset.Icc (epsMinPos n ε) (epsMaxPos n ε)).biUnion fun j ↦
    balRllLevelUnion P.leftBal P.rightBal l n j

lemma code_def (ε : ℝ) :
    P.code ε = (Finset.Icc (epsMinPos n ε) (epsMaxPos n ε)).biUnion fun j ↦
      balRllLevelUnion P.leftBal P.rightBal l n j := by rfl

private lemma mem_leftBal_one_zero_posCount {w : List α} (hw : w ∈ P.leftBal 1 0) :
    w.length = 1 ∧ posCount posSet w = 0 := by
  have hmem : w ∈ (Finset.univ \ posSet).image ([·]) :=
    P.union_one_zero ▸ Finset.mem_union_left _ hw
  rcases Finset.mem_image.mp hmem with ⟨a, ha, rfl⟩
  rw [Finset.mem_sdiff] at ha
  exact ⟨rfl, by simp [ha.2]⟩

private lemma mem_rightBal_one_zero_posCount {w : List α} (hw : w ∈ P.rightBal 1 0) :
    w.length = 1 ∧ posCount posSet w = 0 := by
  have hmem : w ∈ (Finset.univ \ posSet).image ([·]) :=
    P.union_one_zero ▸ Finset.mem_union_right _ hw
  rcases Finset.mem_image.mp hmem with ⟨a, ha, rfl⟩
  rw [Finset.mem_sdiff] at ha
  exact ⟨rfl, by simp [ha.2]⟩

private lemma mem_leftBal_one_one_posCount {w : List α} (hw : w ∈ P.leftBal 1 1) :
    w.length = 1 ∧ posCount posSet w = 1 := by
  have hmem : w ∈ posSet.image ([·]) := P.union_one_one ▸ Finset.mem_union_left _ hw
  rcases Finset.mem_image.mp hmem with ⟨a, ha, rfl⟩
  exact ⟨rfl, by simp [ha]⟩

private lemma mem_rightBal_one_one_posCount {w : List α} (hw : w ∈ P.rightBal 1 1) :
    w.length = 1 ∧ posCount posSet w = 1 := by
  have hmem : w ∈ posSet.image ([·]) := P.union_one_one ▸ Finset.mem_union_right _ hw
  rcases Finset.mem_image.mp hmem with ⟨a, ha, rfl⟩
  exact ⟨rfl, by simp [ha]⟩

private lemma length_and_posCount_of_mem_leftBal_or_rightBal :
    ∀ {i j : ℕ} {w : List α}, w ∈ P.leftBal i j ∪ P.rightBal i j →
      w.length = i ∧ posCount posSet w = j := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro j w hw
    by_cases hi0 : i = 0 ∨ n ≤ i
    · obtain ⟨hL, hR⟩ := P.outside_i (j := j) hi0
      rw [hL, hR] at hw; simp at hw
    · push Not at hi0; rcases hi0 with ⟨hi_pos, hi_lt⟩
      by_cases hij : i < j
      · obtain ⟨hL, hR⟩ := P.outside_j (i := i) (j := j) hij
        rw [hL, hR] at hw; simp at hw
      · push Not at hij
        by_cases hi1 : i = 1
        · subst hi1
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · rcases Finset.mem_union.mp hw with hl | hr
            · exact P.mem_leftBal_one_zero_posCount hl
            · exact P.mem_rightBal_one_zero_posCount hr
          · rcases Finset.mem_union.mp hw with hl | hr
            · exact P.mem_leftBal_one_one_posCount hl
            · exact P.mem_rightBal_one_one_posCount hr
        · have hi2 : 2 ≤ i := by omega
          rw [P.union_step hi2 hi_lt hij, balRllLevelUnion_def] at hw
          split_ifs at hw with hle
          · rcases Finset.mem_biUnion.mp hw with ⟨k, hk, hkm⟩
            rw [Finset.mem_Icc] at hk
            rcases Finset.mem_biUnion.mp hkm with ⟨m, hm, hmul⟩
            rw [Finset.mem_Icc] at hm
            rcases mem_wordMul.mp hmul with ⟨u, hu, v, hv, rfl⟩
            obtain ⟨hul, hup⟩ := ih k (by omega) (Finset.mem_union_left _ hu)
            obtain ⟨hvl, hvp⟩ := ih (i - k) (by omega) (Finset.mem_union_right _ hv)
            have hm_j : m ≤ j := le_trans hm.2 (min_le_left _ _)
            exact ⟨by simp [hul, hvl]; omega, by simp [hup, hvp]; omega⟩
          · rcases Finset.mem_union.mp hw with hxy | hmid
            · rcases Finset.mem_union.mp hxy with hx | hy
              · rcases mem_balRllLeftStep_iff.mp hx with
                  ⟨u, hu, y, hyR, _, rfl⟩ | ⟨hj1, u, hu, y, hyR, _, rfl⟩
                · obtain ⟨hul, hup⟩ := P.mem_leftBal_one_zero_posCount hu
                  obtain ⟨hyl, hyp⟩ := ih (i - 1) (by omega) (Finset.mem_union_right _ hyR)
                  exact ⟨by simp [hul, hyl]; omega, by simp [hup, hyp]⟩
                · obtain ⟨hul, hup⟩ := P.mem_leftBal_one_one_posCount hu
                  obtain ⟨hyl, hyp⟩ := ih (i - 1) (by omega) (Finset.mem_union_right _ hyR)
                  exact ⟨by simp [hul, hyl]; omega, by simp [hup, hyp]; omega⟩
              · rcases mem_balRllRightStep_iff.mp hy with
                  ⟨y, hyL, v, hvR, _, rfl⟩ | ⟨hj1, y, hyL, v, hvR, _, rfl⟩
                · obtain ⟨hyl, hyp⟩ := ih (i - 1) (by omega) (Finset.mem_union_left _ hyL)
                  obtain ⟨hvl, hvp⟩ := P.mem_rightBal_one_zero_posCount hvR
                  exact ⟨by simp [hyl, hvl]; omega, by simp [hyp, hvp]⟩
                · obtain ⟨hyl, hyp⟩ := ih (i - 1) (by omega) (Finset.mem_union_left _ hyL)
                  obtain ⟨hvl, hvp⟩ := P.mem_rightBal_one_one_posCount hvR
                  exact ⟨by simp [hyl, hvl]; omega, by simp [hyp, hvp]; omega⟩
            · rcases Finset.mem_biUnion.mp hmid with ⟨k, hk, hkm⟩
              rw [Finset.mem_Icc] at hk
              rcases Finset.mem_biUnion.mp hkm with ⟨m, hm, hmul⟩
              rw [Finset.mem_Icc] at hm
              rcases mem_wordMul.mp hmul with ⟨u, hu, v, hv, rfl⟩
              obtain ⟨hul, hup⟩ := ih k (by omega) (Finset.mem_union_left _ hu)
              obtain ⟨hvl, hvp⟩ := ih (i - k) (by omega) (Finset.mem_union_right _ hv)
              have hm_j : m ≤ j := le_trans hm.2 (min_le_left _ _)
              exact ⟨by simp [hul, hvl]; omega, by simp [hup, hvp]; omega⟩

lemma length_of_mem_leftBal {i j : ℕ} {w : List α} (hw : w ∈ P.leftBal i j) :
    w.length = i :=
  (P.length_and_posCount_of_mem_leftBal_or_rightBal (Finset.mem_union_left _ hw)).1

lemma posCount_of_mem_leftBal {i j : ℕ} {w : List α} (hw : w ∈ P.leftBal i j) :
    posCount posSet w = j :=
  (P.length_and_posCount_of_mem_leftBal_or_rightBal (Finset.mem_union_left _ hw)).2

lemma length_of_mem_rightBal {i j : ℕ} {w : List α} (hw : w ∈ P.rightBal i j) :
    w.length = i :=
  (P.length_and_posCount_of_mem_leftBal_or_rightBal (Finset.mem_union_right _ hw)).1

lemma posCount_of_mem_rightBal {i j : ℕ} {w : List α} (hw : w ∈ P.rightBal i j) :
    posCount posSet w = j :=
  (P.length_and_posCount_of_mem_leftBal_or_rightBal (Finset.mem_union_right _ hw)).2

private lemma biUnion_balRllLevelUnion_eq_rllLevelUnion {i : ℕ} (hi2 : 2 ≤ i) :
    (Finset.Icc 0 i).biUnion (balRllLevelUnion P.leftBal P.rightBal l i) =
      rllLevelUnion
        (fun t ↦ (Finset.Icc 0 t).biUnion (P.leftBal t))
        (fun t ↦ (Finset.Icc 0 t).biUnion (P.rightBal t)) l i := by
  let L := fun t ↦ (Finset.Icc 0 t).biUnion (P.leftBal t)
  let R := fun t ↦ (Finset.Icc 0 t).biUnion (P.rightBal t)
  change (Finset.Icc 0 i).biUnion (balRllLevelUnion P.leftBal P.rightBal l i) =
    rllLevelUnion L R l i
  have hL_mem : ∀ {t : ℕ} {u : List α}, u ∈ L t ↔
      u ∈ P.leftBal t (posCount posSet u) ∧ posCount posSet u ≤ t := by
    intro t u
    simp only [L, Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and]
    refine ⟨fun ⟨m, hm, hu⟩ ↦ ?_, fun ⟨hu, hle⟩ ↦ ⟨posCount posSet u, hle, hu⟩⟩
    obtain rfl := P.posCount_of_mem_leftBal hu; exact ⟨hu, hm⟩
  have hR_mem : ∀ {t : ℕ} {v : List α}, v ∈ R t ↔
      v ∈ P.rightBal t (posCount posSet v) ∧ posCount posSet v ≤ t := by
    intro t v
    simp only [R, Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and]
    refine ⟨fun ⟨m, hm, hv⟩ ↦ ?_, fun ⟨hv, hle⟩ ↦ ⟨posCount posSet v, hle, hv⟩⟩
    obtain rfl := P.posCount_of_mem_rightBal hv; exact ⟨hv, hm⟩
  have hL1 : ∀ {u : List α}, u ∈ L 1 ↔ u ∈ P.leftBal 1 0 ∨ u ∈ P.leftBal 1 1 := by
    intro u; simp only [L, Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and]
    constructor
    · rintro ⟨m, hm, hu⟩
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · exact Or.inl hu
      · exact Or.inr hu
    · rintro (hu | hu)
      · exact ⟨0, by omega, hu⟩
      · exact ⟨1, by omega, hu⟩
  have hR1 : ∀ {v : List α}, v ∈ R 1 ↔ v ∈ P.rightBal 1 0 ∨ v ∈ P.rightBal 1 1 := by
    intro v; simp only [R, Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and]
    constructor
    · rintro ⟨m, hm, hv⟩
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · exact Or.inl hv
      · exact Or.inr hv
    · rintro (hv | hv)
      · exact ⟨0, by omega, hv⟩
      · exact ⟨1, by omega, hv⟩
  by_cases hil : i ≤ l + 1
  · rw [rllLevelUnion_of_le L R hil]
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and,
      balRllLevelUnion_of_le P.leftBal P.rightBal _ hil, mem_wordMul]
    constructor
    · rintro ⟨j, hj, k, hk, m, hm, u, hu, v, hv, rfl⟩
      have hu_le : m ≤ k := le_trans hm.2 (min_le_right _ _)
      have hm_le_j : m ≤ j := le_trans hm.2 (min_le_left _ _)
      have hv_le : j - m ≤ i - k := by
        have := hm.1
        rw [macaulayRamp_def] at this
        omega
      exact ⟨k, hk, u, Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hu_le⟩, hu⟩,
        v, Finset.mem_biUnion.mpr ⟨j - m, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hv_le⟩, hv⟩, rfl⟩
    · rintro ⟨k, hk, u, hu, v, hv, rfl⟩
      obtain ⟨hu_bal, hup⟩ := hL_mem.mp hu
      obtain ⟨hv_bal, hvp⟩ := hR_mem.mp hv
      refine ⟨posCount posSet u + posCount posSet v, by omega, k, hk, posCount posSet u,
        ⟨?_, le_min (by omega) hup⟩, u, hu_bal, v, ?_, rfl⟩
      · rw [macaulayRamp_def]; omega
      · simpa [Nat.add_sub_cancel_left] using hv_bal
  · have hi_gt : l + 2 ≤ i := by omega
    rw [rllLevelUnion_of_gt L R hi_gt]
    ext w
    rw [Finset.mem_biUnion]
    have hsplit : ∀ j, balRllLevelUnion P.leftBal P.rightBal l i j =
        balRllLeftStep P.leftBal P.rightBal l i j ∪ balRllRightStep P.leftBal P.rightBal l i j ∪
          (Finset.Icc 2 (i - 2)).biUnion fun k ↦
            (Finset.Icc (macaulayRamp ((k : ℤ) + j - i)) (min j k)).biUnion fun m ↦
              wordMul (P.leftBal k m) (P.rightBal (i - k) (j - m)) :=
      fun j ↦ balRllLevelUnion_of_gt P.leftBal P.rightBal j hi_gt
    simp only [hsplit, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and,
      mem_balRllLeftStep_iff, mem_balRllRightStep_iff, mem_rllLeftStep_iff, mem_rllRightStep_iff,
      mem_wordMul]
    constructor
    · rintro ⟨j, hj, ((⟨u, hu, y, hy, hrun, rfl⟩ | ⟨hj1, u, hu, y, hy, hrun, rfl⟩) |
        (⟨y, hy, v, hv, hrun, rfl⟩ | ⟨hj1, y, hy, v, hv, hrun, rfl⟩)) |
        ⟨k, hk, m, hm, u, hu, v, hv, rfl⟩⟩
      · exact Or.inl (Or.inl ⟨u, hL1.mpr (Or.inl hu),
          y, Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le _,
            by have := P.length_of_mem_rightBal hy; have := posCount_le_length posSet y
               rw [← P.posCount_of_mem_rightBal hy]; omega⟩, hy⟩, hrun, rfl⟩)
      · exact Or.inl (Or.inl ⟨u, hL1.mpr (Or.inr hu),
          y, Finset.mem_biUnion.mpr ⟨j - 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _,
            by have := P.length_of_mem_rightBal hy; have := posCount_le_length posSet y
               rw [← P.posCount_of_mem_rightBal hy]; omega⟩, hy⟩, hrun, rfl⟩)
      · exact Or.inl (Or.inr ⟨y, Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le _,
            by have := P.length_of_mem_leftBal hy; have := posCount_le_length posSet y
               rw [← P.posCount_of_mem_leftBal hy]; omega⟩, hy⟩,
          v, hR1.mpr (Or.inl hv), hrun, rfl⟩)
      · exact Or.inl (Or.inr ⟨y, Finset.mem_biUnion.mpr ⟨j - 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _,
            by have := P.length_of_mem_leftBal hy; have := posCount_le_length posSet y
               rw [← P.posCount_of_mem_leftBal hy]; omega⟩, hy⟩,
          v, hR1.mpr (Or.inr hv), hrun, rfl⟩)
      · have hu_le : m ≤ k := le_trans hm.2 (min_le_right _ _)
        have hm_le_j : m ≤ j := le_trans hm.2 (min_le_left _ _)
        have hv_le : j - m ≤ i - k := by
          have := hm.1; rw [macaulayRamp_def] at this; omega
        exact Or.inr ⟨k, hk, u,
          Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hu_le⟩, hu⟩,
          v, Finset.mem_biUnion.mpr ⟨j - m, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hv_le⟩, hv⟩, rfl⟩
    · rintro ((⟨u, hu, y, hy, hrun, rfl⟩ | ⟨y, hy, v, hv, hrun, rfl⟩) |
        ⟨k, hk, u, hu, v, hv, rfl⟩)
      · obtain ⟨hy_bal, hyp⟩ := hR_mem.mp hy
        rcases hL1.mp hu with hu0 | hu1
        · exact ⟨posCount posSet y, by omega,
            Or.inl (Or.inl (Or.inl ⟨u, hu0, y, hy_bal, hrun, rfl⟩))⟩
        · exact ⟨posCount posSet y + 1, by omega,
            Or.inl (Or.inl (Or.inr ⟨by omega, u, hu1, y, by simpa using hy_bal, hrun, rfl⟩))⟩
      · obtain ⟨hy_bal, hyp⟩ := hL_mem.mp hy
        rcases hR1.mp hv with hv0 | hv1
        · exact ⟨posCount posSet y, by omega,
            Or.inl (Or.inr (Or.inl ⟨y, hy_bal, v, hv0, hrun, rfl⟩))⟩
        · exact ⟨posCount posSet y + 1, by omega,
            Or.inl (Or.inr (Or.inr ⟨by omega, y, by simpa using hy_bal, v, hv1, hrun, rfl⟩))⟩
      · obtain ⟨hu_bal, hup⟩ := hL_mem.mp hu
        obtain ⟨hv_bal, hvp⟩ := hR_mem.mp hv
        refine ⟨posCount posSet u + posCount posSet v, by omega,
          Or.inr ⟨k, hk, posCount posSet u, ⟨?_, le_min (by omega) hup⟩,
            u, hu_bal, v, ?_, rfl⟩⟩
        · rw [macaulayRamp_def]; omega
        · simpa [Nat.add_sub_cancel_left] using hv_bal

/-- Canonical forgetful map embedding `P : BalancedRLLPartition α posSet n l` into an
`RLLPartition α n l` by taking `left i = ⋃_{j=0}^i L_i^j` and `right i = ⋃_{j=0}^i R_i^j`. -/
def toRLLPartition : RLLPartition α n l where
  three_le_n := P.three_le_n
  one_le_l := P.one_le_l
  l_lt_sub_one := P.l_lt_sub_one
  left i := (Finset.Icc 0 i).biUnion (P.leftBal i)
  right i := (Finset.Icc 0 i).biUnion (P.rightBal i)
  left_one_nonempty := by
    obtain ⟨w, hw⟩ := P.left_one_nonempty
    rcases Finset.mem_union.mp hw with hw0 | hw1
    · exact ⟨w, Finset.mem_biUnion.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hw0⟩⟩
    · exact ⟨w, Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hw1⟩⟩
  right_one_nonempty := by
    obtain ⟨w, hw⟩ := P.right_one_nonempty
    rcases Finset.mem_union.mp hw with hw0 | hw1
    · exact ⟨w, Finset.mem_biUnion.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hw0⟩⟩
    · exact ⟨w, Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hw1⟩⟩
  disjoint_one := by
    rw [Finset.disjoint_left]
    intro w hl hr
    rcases Finset.mem_biUnion.mp hl with ⟨j₁, hj₁, hw₁⟩
    rcases Finset.mem_biUnion.mp hr with ⟨j₂, hj₂, hw₂⟩
    have hj_eq : j₁ = j₂ :=
      (P.posCount_of_mem_leftBal hw₁).symm.trans (P.posCount_of_mem_rightBal hw₂)
    subst hj_eq
    rw [Finset.mem_Icc] at hj₁
    rcases (show j₁ = 0 ∨ j₁ = 1 by omega) with rfl | rfl
    · exact Finset.disjoint_left.mp P.disjoint_one_zero hw₁ hw₂
    · exact Finset.disjoint_left.mp P.disjoint_one_one hw₁ hw₂
  union_one := by
    ext w
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and,
      List.mem_wordsOfLength]
    constructor
    · rintro (⟨j, _, hw⟩ | ⟨j, _, hw⟩)
      · exact P.length_of_mem_leftBal hw
      · exact P.length_of_mem_rightBal hw
    · intro hlen
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
      by_cases ha : a ∈ posSet
      · have hmem : [a] ∈ P.leftBal 1 1 ∪ P.rightBal 1 1 :=
          P.union_one_one ▸ Finset.mem_image.mpr ⟨a, ha, rfl⟩
        rcases Finset.mem_union.mp hmem with hl | hr
        · exact Or.inl ⟨1, le_rfl, hl⟩
        · exact Or.inr ⟨1, le_rfl, hr⟩
      · have hmem : [a] ∈ P.leftBal 1 0 ∪ P.rightBal 1 0 :=
          P.union_one_zero ▸ Finset.mem_image.mpr
            ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩, rfl⟩
        rcases Finset.mem_union.mp hmem with hl | hr
        · exact Or.inl ⟨0, by omega, hl⟩
        · exact Or.inr ⟨0, by omega, hr⟩
  disjoint_step := fun hi2 hin ↦ by
    rw [Finset.disjoint_left]
    intro w hl hr
    rcases Finset.mem_biUnion.mp hl with ⟨j₁, hj₁, hw₁⟩
    rcases Finset.mem_biUnion.mp hr with ⟨j₂, hj₂, hw₂⟩
    have hj_eq : j₁ = j₂ :=
      (P.posCount_of_mem_leftBal hw₁).symm.trans (P.posCount_of_mem_rightBal hw₂)
    subst hj_eq
    rw [Finset.mem_Icc] at hj₁
    exact Finset.disjoint_left.mp (P.disjoint_step hi2 hin hj₁.2) hw₁ hw₂
  union_step := fun {i} hi2 hin ↦ by
    have hcomm : (Finset.Icc 0 i).biUnion (P.leftBal i) ∪
        (Finset.Icc 0 i).biUnion (P.rightBal i) =
        (Finset.Icc 0 i).biUnion fun j ↦ P.leftBal i j ∪ P.rightBal i j := by
      ext w
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact ⟨by rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩); exacts [⟨a, ha, Or.inl h⟩, ⟨a, ha, Or.inr h⟩],
        by rintro ⟨a, ha, h | h⟩; exacts [Or.inl ⟨a, ha, h⟩, Or.inr ⟨a, ha, h⟩]⟩
    rw [hcomm, Finset.biUnion_congr rfl fun j hj ↦
      P.union_step hi2 hin (Finset.mem_Icc.mp hj).2]
    exact P.biUnion_balRllLevelUnion_eq_rllLevelUnion (by omega)
  outside_empty := fun hi0 ↦ by
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_,
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
    · rcases Finset.mem_biUnion.mp hw with ⟨j, _, hw'⟩
      rw [(P.outside_i hi0).1] at hw'; simp at hw'
    · rcases Finset.mem_biUnion.mp hw with ⟨j, _, hw'⟩
      rw [(P.outside_i hi0).2] at hw'; simp at hw'

lemma leftBal_eq_filter (i j : ℕ) :
    P.leftBal i j = (P.toRLLPartition.left i).filter fun w ↦ posCount posSet w = j := by
  ext w
  simp only [toRLLPartition, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, zero_le,
    true_and]
  constructor
  · intro hw
    have hlen := P.length_of_mem_leftBal hw
    have hpos := P.posCount_of_mem_leftBal hw
    exact ⟨⟨j, hpos ▸ hlen ▸ posCount_le_length posSet w, hw⟩, hpos⟩
  · rintro ⟨⟨k, _, hk⟩, hpos⟩
    rwa [← P.posCount_of_mem_leftBal hk, hpos] at hk

lemma rightBal_eq_filter (i j : ℕ) :
    P.rightBal i j = (P.toRLLPartition.right i).filter fun w ↦ posCount posSet w = j := by
  ext w
  simp only [toRLLPartition, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, zero_le,
    true_and]
  constructor
  · intro hw
    have hlen := P.length_of_mem_rightBal hw
    have hpos := P.posCount_of_mem_rightBal hw
    exact ⟨⟨j, hpos ▸ hlen ▸ posCount_le_length posSet w, hw⟩, hpos⟩
  · rintro ⟨⟨k, _, hk⟩, hpos⟩
    rwa [← P.posCount_of_mem_rightBal hk, hpos] at hk

private lemma length_and_posCount_of_mem_balRllLevelUnion {j : ℕ} {w : List α}
    (hw : w ∈ balRllLevelUnion P.leftBal P.rightBal l n j) :
    w.length = n ∧ posCount posSet w = j := by
  have hn3 := P.three_le_n
  have hln := P.l_lt_sub_one
  rw [balRllLevelUnion_of_gt P.leftBal P.rightBal j (by omega)] at hw
  rcases Finset.mem_union.mp hw with hxy | hmid
  · rcases Finset.mem_union.mp hxy with hx | hy
    · rcases mem_balRllLeftStep_iff.mp hx with
        ⟨u, hu, y, hyR, _, rfl⟩ | ⟨hj1, u, hu, y, hyR, _, rfl⟩
      · obtain ⟨hul, hup⟩ := P.mem_leftBal_one_zero_posCount hu
        have hyl := P.length_of_mem_rightBal hyR
        have hyp := P.posCount_of_mem_rightBal hyR
        exact ⟨by simp [hul, hyl]; omega, by simp [hup, hyp]⟩
      · obtain ⟨hul, hup⟩ := P.mem_leftBal_one_one_posCount hu
        have hyl := P.length_of_mem_rightBal hyR
        have hyp := P.posCount_of_mem_rightBal hyR
        exact ⟨by simp [hul, hyl]; omega, by simp [hup, hyp]; omega⟩
    · rcases mem_balRllRightStep_iff.mp hy with
        ⟨y, hyL, v, hvR, _, rfl⟩ | ⟨hj1, y, hyL, v, hvR, _, rfl⟩
      · have hyl := P.length_of_mem_leftBal hyL
        have hyp := P.posCount_of_mem_leftBal hyL
        obtain ⟨hvl, hvp⟩ := P.mem_rightBal_one_zero_posCount hvR
        exact ⟨by simp [hyl, hvl]; omega, by simp [hyp, hvp]⟩
      · have hyl := P.length_of_mem_leftBal hyL
        have hyp := P.posCount_of_mem_leftBal hyL
        obtain ⟨hvl, hvp⟩ := P.mem_rightBal_one_one_posCount hvR
        exact ⟨by simp [hyl, hvl]; omega, by simp [hyp, hvp]; omega⟩
  · rcases Finset.mem_biUnion.mp hmid with ⟨k, hk, hkm⟩
    rw [Finset.mem_Icc] at hk
    rcases Finset.mem_biUnion.mp hkm with ⟨m, hm, hmul⟩
    rw [Finset.mem_Icc] at hm
    rcases mem_wordMul.mp hmul with ⟨u, hu, v, hv, rfl⟩
    have hul := P.length_of_mem_leftBal hu
    have hup := P.posCount_of_mem_leftBal hu
    have hvl := P.length_of_mem_rightBal hv
    have hvp := P.posCount_of_mem_rightBal hv
    have hm_j : m ≤ j := le_trans hm.2 (min_le_left _ _)
    exact ⟨by simp [hul, hvl]; omega, by simp [hup, hvp]; omega⟩

/-- `P.code ε` equals the exact set of `ε`-balanced codewords in `P.toRLLPartition.code`. -/
theorem code_eq_filter (ε : ℝ) :
    P.code ε = P.toRLLPartition.code.filter (IsEpsBalanced posSet ε) := by
  have hn3 := P.three_le_n
  have hln := P.l_lt_sub_one
  have hcode_eq : P.toRLLPartition.code =
      (Finset.Icc 0 n).biUnion (balRllLevelUnion P.leftBal P.rightBal l n) := by
    rw [P.toRLLPartition.code_eq_rllLevelUnion]
    exact (P.biUnion_balRllLevelUnion_eq_rllLevelUnion (by omega)).symm
  ext w
  rw [code_def, Finset.mem_biUnion, Finset.mem_filter, hcode_eq, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hwj⟩
    obtain ⟨hlen, hpos⟩ := P.length_and_posCount_of_mem_balRllLevelUnion hwj
    have hj_le : j ≤ n := hpos ▸ hlen ▸ posCount_le_length posSet w
    refine ⟨⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj_le⟩, hwj⟩, ?_⟩
    rw [isEpsBalanced_def, hlen, hpos]
    exact Finset.mem_Icc.mp hj
  · rintro ⟨⟨j, _, hwj⟩, hbal⟩
    obtain ⟨hlen, hpos⟩ := P.length_and_posCount_of_mem_balRllLevelUnion hwj
    rw [isEpsBalanced_def, hlen, hpos] at hbal
    exact ⟨j, Finset.mem_Icc.mpr hbal, hwj⟩

/-- Every code generated by `BalancedRLLPartition` is non-overlapping of block length `n`. -/
theorem code_isNonOverlapping (ε : ℝ) : IsNonOverlapping n (P.code ε) := by
  rw [P.code_eq_filter]
  exact P.toRLLPartition.code_isNonOverlapping.subset (Finset.filter_subset _ _)

/-- Every codeword in `P.code ε` is `ε`-balanced relative to `posSet`. -/
theorem code_isEpsBalanced (ε : ℝ) : ∀ w ∈ P.code ε, IsEpsBalanced posSet ε w := by
  intro w hw
  rw [P.code_eq_filter, Finset.mem_filter] at hw
  exact hw.2

/-- Every codeword in `P.code ε` has maximum run length at most `l` for every letter `a : α`. -/
theorem code_hasMaxRun (ε : ℝ) : ∀ w ∈ P.code ε, ∀ a : α, List.HasMaxRun a l w := by
  intro w hw
  rw [P.code_eq_filter, Finset.mem_filter] at hw
  exact P.toRLLPartition.code_hasMaxRun w hw.1

end BalancedRLLPartition

namespace RLLPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {n l : ℕ} (P : RLLPartition α n l)

/-- Refining every partition set `(P.left i, P.right i)` of an `RLLPartition` by positive-letter
count `posCount posSet w = j` yields a `BalancedRLLPartition α posSet n l`. -/
def toBalancedRLLPartition (posSet : Finset α) : BalancedRLLPartition α posSet n l where
  three_le_n := P.three_le_n
  one_le_l := P.one_le_l
  l_lt_sub_one := P.l_lt_sub_one
  leftBal i j := (P.left i).filter fun w ↦ posCount posSet w = j
  rightBal i j := (P.right i).filter fun w ↦ posCount posSet w = j
  union_one_zero := by
    rw [← Finset.filter_union, P.union_one]
    ext w
    simp only [Finset.mem_filter, List.mem_wordsOfLength, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlen, hpos⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
      refine ⟨a, ?_, rfl⟩
      intro ha; simp [ha] at hpos
    · rintro ⟨a, ha, rfl⟩
      exact ⟨rfl, by simp [ha]⟩
  disjoint_one_zero := P.disjoint_one.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  union_one_one := by
    rw [← Finset.filter_union, P.union_one]
    ext w
    simp only [Finset.mem_filter, List.mem_wordsOfLength, Finset.mem_image]
    constructor
    · rintro ⟨hlen, hpos⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
      refine ⟨a, ?_, rfl⟩
      by_contra ha; simp [ha] at hpos
    · rintro ⟨a, ha, rfl⟩
      exact ⟨rfl, by simp [ha]⟩
  disjoint_one_one := P.disjoint_one.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  left_one_nonempty := by
    obtain ⟨w, hw⟩ := P.left_one_nonempty
    have hlen : w.length = 1 := P.length_of_mem_left hw
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    by_cases ha : a ∈ posSet
    · exact ⟨[a], Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, by simp [ha]⟩)⟩
    · exact ⟨[a], Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, by simp [ha]⟩)⟩
  right_one_nonempty := by
    obtain ⟨w, hw⟩ := P.right_one_nonempty
    have hlen : w.length = 1 := P.length_of_mem_right hw
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    by_cases ha : a ∈ posSet
    · exact ⟨[a], Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, by simp [ha]⟩)⟩
    · exact ⟨[a], Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, by simp [ha]⟩)⟩
  outside_j := fun hij ↦ by
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_,
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
    · rcases Finset.mem_filter.mp hw with ⟨hwL, hpos⟩
      have := P.length_of_mem_left hwL
      have := posCount_le_length posSet w
      omega
    · rcases Finset.mem_filter.mp hw with ⟨hwR, hpos⟩
      have := P.length_of_mem_right hwR
      have := posCount_le_length posSet w
      omega
  disjoint_step := fun hi2 hin _ ↦
    (P.disjoint_step hi2 hin).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  union_step := fun {i j} hi2 hin hj ↦ by
    rw [← Finset.filter_union, P.union_step hi2 hin, rllLevelUnion_def]
    split_ifs with hle
    · ext w
      simp only [balRllLevelUnion_of_le _ _ _ hle, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_Icc, mem_wordMul]
      constructor
      · rintro ⟨⟨k, hk, u, hu, v, hv, rfl⟩, hpos⟩
        rw [posCount_append] at hpos
        have hu_le := P.length_of_mem_left hu ▸ posCount_le_length posSet u
        have hv_le := P.length_of_mem_right hv ▸ posCount_le_length posSet v
        refine ⟨k, hk, posCount posSet u,
          ⟨by rw [macaulayRamp_def]; omega, le_min (by omega) hu_le⟩,
          u, ⟨hu, rfl⟩, v, ⟨hv, by omega⟩, rfl⟩
      · rintro ⟨k, hk, m, hm, u, ⟨hu, hu_pos⟩, v, ⟨hv, hv_pos⟩, rfl⟩
        have hm_j : m ≤ j := le_trans hm.2 (min_le_left _ _)
        refine ⟨⟨k, hk, u, hu, v, hv, rfl⟩, ?_⟩
        rw [posCount_append, hu_pos, hv_pos]; omega
    · have hi_gt : l + 2 ≤ i := by omega
      ext w
      rw [balRllLevelUnion_of_gt _ _ _ hi_gt]
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc,
        mem_rllLeftStep_iff, mem_rllRightStep_iff, mem_balRllLeftStep_iff,
        mem_balRllRightStep_iff, mem_wordMul]
      constructor
      · rintro ⟨(⟨u, hu, y, hy, hrun, rfl⟩ | ⟨y, hy, v, hv, hrun, rfl⟩) |
          ⟨k, hk, u, hu, v, hv, rfl⟩, hpos⟩
        · have hul := P.length_of_mem_left hu
          obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hul
          by_cases ha : a ∈ posSet
          · simp only [posCount_append, posCount_cons, posCount_nil, ha, ↓reduceIte,
              zero_add] at hpos
            exact Or.inl (Or.inl (Or.inr ⟨by omega, [a], ⟨hu, by simp [ha]⟩,
              y, ⟨hy, by omega⟩, hrun, rfl⟩))
          · simp only [posCount_append, posCount_cons, posCount_nil, ha, ↓reduceIte,
              add_zero, zero_add] at hpos
            exact Or.inl (Or.inl (Or.inl ⟨[a], ⟨hu, by simp [ha]⟩,
              y, ⟨hy, hpos⟩, hrun, rfl⟩))
        · have hvl := P.length_of_mem_right hv
          obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hvl
          by_cases ha : a ∈ posSet
          · simp only [posCount_append, posCount_cons, posCount_nil, ha, ↓reduceIte,
              zero_add] at hpos
            exact Or.inl (Or.inr (Or.inr ⟨by omega, y, ⟨hy, by omega⟩,
              [a], ⟨hv, by simp [ha]⟩, hrun, rfl⟩))
          · simp only [posCount_append, posCount_cons, posCount_nil, ha, ↓reduceIte,
              add_zero] at hpos
            exact Or.inl (Or.inr (Or.inl ⟨y, ⟨hy, hpos⟩,
              [a], ⟨hv, by simp [ha]⟩, hrun, rfl⟩))
        · rw [posCount_append] at hpos
          have hu_le := P.length_of_mem_left hu ▸ posCount_le_length posSet u
          have hv_le := P.length_of_mem_right hv ▸ posCount_le_length posSet v
          exact Or.inr ⟨k, hk, posCount posSet u,
            ⟨by rw [macaulayRamp_def]; omega, le_min (by omega) hu_le⟩,
            u, ⟨hu, rfl⟩, v, ⟨hv, by omega⟩, rfl⟩
      · rintro (((⟨u, ⟨hu, hup⟩, y, ⟨hy, hyp⟩, hrun, rfl⟩ |
            ⟨hj1, u, ⟨hu, hup⟩, y, ⟨hy, hyp⟩, hrun, rfl⟩) |
          (⟨y, ⟨hy, hyp⟩, v, ⟨hv, hvp⟩, hrun, rfl⟩ |
            ⟨hj1, y, ⟨hy, hyp⟩, v, ⟨hv, hvp⟩, hrun, rfl⟩)) |
          ⟨k, hk, m, hm, u, ⟨hu, hup⟩, v, ⟨hv, hvp⟩, rfl⟩)
        · exact ⟨Or.inl (Or.inl ⟨u, hu, y, hy, hrun, rfl⟩),
            by rw [posCount_append, hup, hyp]; omega⟩
        · exact ⟨Or.inl (Or.inl ⟨u, hu, y, hy, hrun, rfl⟩),
            by rw [posCount_append, hup, hyp]; omega⟩
        · exact ⟨Or.inl (Or.inr ⟨y, hy, v, hv, hrun, rfl⟩),
            by rw [posCount_append, hyp, hvp]; omega⟩
        · exact ⟨Or.inl (Or.inr ⟨y, hy, v, hv, hrun, rfl⟩),
            by rw [posCount_append, hyp, hvp]; omega⟩
        · have hm_j : m ≤ j := le_trans hm.2 (min_le_left _ _)
          exact ⟨Or.inr ⟨k, hk, u, hu, v, hv, rfl⟩, by rw [posCount_append, hup, hvp]; omega⟩
  outside_i := fun hi0 ↦ by obtain ⟨hL, hR⟩ := P.outside_empty hi0; simp [hL, hR]

theorem toBalancedRLLPartition_code_eq_filter (posSet : Finset α) (ε : ℝ) :
    (P.toBalancedRLLPartition posSet).code ε = P.code.filter (IsEpsBalanced posSet ε) := by
  rw [BalancedRLLPartition.code_eq_filter]
  congr 1
  have hlen3 := P.three_le_n
  have hln := P.l_lt_sub_one
  rw [RLLPartition.code_eq_rllLevelUnion, RLLPartition.code_eq_rllLevelUnion]
  have hL_fn : (P.toBalancedRLLPartition posSet).toRLLPartition.left = P.left := funext fun t ↦ by
    ext x
    simp only [BalancedRLLPartition.toRLLPartition, toBalancedRLLPartition, Finset.mem_biUnion,
      Finset.mem_Icc, zero_le, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨posCount posSet x,
      P.length_of_mem_left hx ▸ posCount_le_length posSet x, hx, rfl⟩⟩
  have hR_fn : (P.toBalancedRLLPartition posSet).toRLLPartition.right = P.right := funext fun t ↦ by
    ext x
    simp only [BalancedRLLPartition.toRLLPartition, toBalancedRLLPartition, Finset.mem_biUnion,
      Finset.mem_Icc, zero_le, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨posCount posSet x,
      P.length_of_mem_right hx ▸ posCount_le_length posSet x, hx, rfl⟩⟩
  rw [rllLevelUnion_of_gt _ _ (by omega : l + 2 ≤ n),
    rllLevelUnion_of_gt _ _ (by omega : l + 2 ≤ n), hL_fn, hR_fn]

end RLLPartition

namespace FimmelPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (F : FimmelPartition α n)

/-- Pruning a `FimmelPartition` first to run length `l` (`toRLLPartition`) and then refining by
positive-letter count (`toBalancedRLLPartition`) extracts the largest `ε`-balanced `l`-RLL
subcode of `F.code`. -/
def toBalancedRLLPartition (posSet : Finset α) (hn : 3 ≤ n) {l : ℕ} (hl : 1 ≤ l)
    (hln : l < n - 1) : BalancedRLLPartition α posSet n l :=
  (F.toRLLPartition hn hl hln).toBalancedRLLPartition posSet

theorem toBalancedRLLPartition_code_eq_filter (posSet : Finset α) (hn : 3 ≤ n) {l : ℕ}
    (hl : 1 ≤ l) (hln : l < n - 1) (ε : ℝ) :
    (F.toBalancedRLLPartition posSet hn hl hln).code ε =
      (F.code.filter (IsEpsBalanced posSet ε)).filter fun w ↦ ∀ a : α, List.HasMaxRun a l w := by
  rw [toBalancedRLLPartition, RLLPartition.toBalancedRLLPartition_code_eq_filter,
    F.toRLLPartition_code_eq_filter hn hl hln, Finset.filter_comm]

theorem subset_toBalancedRLLPartition_code (posSet : Finset α) (hn : 3 ≤ n) {l : ℕ}
    (hl : 1 ≤ l) (hln : l < n - 1) (ε : ℝ) {D : Finset (List α)}
    (hsub : D ⊆ F.code) (hbal : ∀ w ∈ D, IsEpsBalanced posSet ε w)
    (hrun : ∀ w ∈ D, ∀ a : α, List.HasMaxRun a l w) :
    D ⊆ (F.toBalancedRLLPartition posSet hn hl hln).code ε := by
  rw [F.toBalancedRLLPartition_code_eq_filter posSet hn hl hln ε]
  exact fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsub hw, hbal w hw⟩, hrun w hw⟩

end FimmelPartition

/-! ### Non-vacuity witness for `BalancedRLLPartition` -/

/-- Explicit `BalancedRLLPartition Bool {true} 5 2` witness extracted from `fimmelBoolFive`. -/
noncomputable def balancedRllBoolWitness : BalancedRLLPartition Bool ({true} : Finset Bool) 5 2 :=
  fimmelBoolFive.toBalancedRLLPartition ({true} : Finset Bool) (by decide) (by decide) (by decide)

/-- At `n = 5`, `l = 2`, `ε = 0.2`, `balancedRllBoolWitness` produces the nonempty `ε`-balanced
`2`-RLL non-overlapping code `{[false, true, false, true, true]}` while discarding the unbalanced
over-run word `[false, false, true, true, true]`. -/
theorem balancedRllBoolWitness_spec :
    balancedRllBoolWitness.code 0.2 = {[false, true, false, true, true]} ∧
      IsNonOverlapping 5 (balancedRllBoolWitness.code 0.2) ∧
      (∀ w ∈ balancedRllBoolWitness.code 0.2, IsEpsBalanced ({true} : Finset Bool) 0.2 w) ∧
      (∀ w ∈ balancedRllBoolWitness.code 0.2, ∀ a : Bool, List.HasMaxRun a 2 w) := by
  have hcode : balancedRllBoolWitness.code 0.2 = {[false, true, false, true, true]} := by
    rw [balancedRllBoolWitness, fimmelBoolFive.toBalancedRLLPartition_code_eq_filter]
    have hf := fimmelBoolFive_code_eq
    rw [hf]
    have hmin : epsMinPos 5 0.2 = 2 := by
      rw [epsMinPos_def, show (0.5 - (0.2 : ℝ)) * ((5 : ℕ) : ℝ) = 1.5 by norm_num]
      rw [Nat.ceil_eq_iff (by norm_num)]
      norm_num
    have hmax : epsMaxPos 5 0.2 = 3 := by
      rw [epsMaxPos_def, show (0.5 + (0.2 : ℝ)) * ((5 : ℕ) : ℝ) = 3.5 by norm_num]
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, isEpsBalanced_def]
    constructor
    · rintro ⟨⟨rfl | rfl, hbal⟩, hrun⟩
      · rfl
      · exfalso
        have hbad := hrun true
        rw [List.hasMaxRun_def] at hbad
        have hl : List.longestRun true [false, false, true, true, true] = 3 := by decide
        omega
    · rintro rfl
      refine ⟨⟨Or.inl rfl, ?_⟩, fun a ↦ ?_⟩
      · have hlen : ([false, true, false, true, true] : List Bool).length = 5 := rfl
        have hpos : posCount ({true} : Finset Bool) [false, true, false, true, true] = 3 := by
          rw [posCount_bool_singleton_true]; decide
        rw [hlen, hpos, hmin, hmax]
        omega
      · cases a <;> rw [List.hasMaxRun_def] <;> decide
  exact ⟨hcode, balancedRllBoolWitness.code_isNonOverlapping 0.2,
    balancedRllBoolWitness.code_isEpsBalanced 0.2, balancedRllBoolWitness.code_hasMaxRun 0.2⟩

end Papers.arxiv_2410_18458
