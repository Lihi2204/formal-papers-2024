module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Minevich, Gabe Cunningham, Aditya
   Karan, Joshua V. Gyllinsky, "Parks: A Doubly Infinite Family of NP-Complete Puzzles and
   Generalizations of A002464", arXiv:2411.02251, https://arxiv.org/abs/2411.02251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02251.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal Grid Size and Shuriken Classification

Formalizes Section 7 of `arXiv:2411.02251`, proving Theorem `\label{thm:smallest_size}`:
for positive integers `c, r`, apart from the trivial `1 × 1` configuration when `c = r = 1`,
every valid `(c, r)`-tree configuration on a nonempty `m × n` board satisfies `4 * c ≤ m` and
`4 * r ≤ n`. Moreover, on a `4 * c × 4 * r` board there are exactly two valid `(c, r)`-tree
configurations — the two disjoint Shuriken arrangements `shuriken1 c r` and `shuriken2 c r`.

## Main definitions

- `Papers.arxiv_2411_02251.BoxType`: the four $2 \times 2$ box types `A`, `B`, `C`, `D`
  from Figure `\label{fig:4boxes}`.
- `Papers.arxiv_2411_02251.shuriken1`, `Papers.arxiv_2411_02251.shuriken2`: the two
  Shuriken tree configurations on a `4 * c × 4 * r` grid.

## Main results

- `Papers.arxiv_2411_02251.trivial_1x1_isValidTreeConfig`: the trivial `1 × 1` valid
  `(1, 1)`-tree configuration.
- `Papers.arxiv_2411_02251.shuriken1_isValidTreeConfig`,
  `Papers.arxiv_2411_02251.shuriken2_isValidTreeConfig`,
  `Papers.arxiv_2411_02251.shuriken1_disjoint_shuriken2`,
  `Papers.arxiv_2411_02251.shuriken1_ne_shuriken2`: validity and disjointness of the two
  Shuriken arrangements.
- `Papers.arxiv_2411_02251.IsValidTreeConfig.min_size`: lower bound `4 * c ≤ m ∧ 4 * r ≤ n`
  for every nontrivial valid `(c, r)`-tree configuration.
- `Papers.arxiv_2411_02251.isValidTreeConfig_4c_4r_iff`: exact two-configuration
  classification on `4 * c × 4 * r` grids.
- `Papers.arxiv_2411_02251.shuriken_unique_of_mem`,
  `Papers.arxiv_2411_02251.shuriken_unique_of_notMem`: forced-solution corollaries for
  `4 * c × 4 * r` puzzles (Section 7, line 964).
-/

public section

namespace Papers.arxiv_2411_02251

/-! ### Four Types of $2 \times 2$ Boxes -/

/-- The four possible single-tree positions inside a $2 \times 2$ box, matching Figure 10: `A` =
top-left `(0, 0)`, `B` = bottom-left `(1, 0)`,
`C` = top-right `(0, 1)`, `D` = bottom-right `(1, 1)`. -/
inductive BoxType where
  | A | B | C | D
  deriving DecidableEq, Repr

/-- Local `(rowOffset, colOffset)` in `Fin 2 × Fin 2` of the tree inside a box of type `t`. -/
@[expose] def BoxType.offset : BoxType → Fin 2 × Fin 2
  | .A => (0, 0)
  | .B => (1, 0)
  | .C => (0, 1)
  | .D => (1, 1)

/-- Construct a `BoxType` from local `(rowOffset, colOffset)` in `Fin 2 × Fin 2`. -/
@[expose] def BoxType.ofOffset : Fin 2 × Fin 2 → BoxType
  | (0, 0) => .A
  | (1, 0) => .B
  | (0, 1) => .C
  | (1, 1) => .D

@[simp]
lemma BoxType.ofOffset_offset (t : BoxType) : BoxType.ofOffset t.offset = t := by
  cases t <;> rfl

@[simp]
lemma BoxType.offset_ofOffset (o : Fin 2 × Fin 2) : (BoxType.ofOffset o).offset = o := by
  rcases o with ⟨u, v⟩; fin_cases u <;> fin_cases v <;> rfl

/-! ### Trivial $1 \times 1$ Configuration and the Two Shuriken Arrangements -/

/-- The trivial $1 \times 1$ valid `(1, 1)`-tree configuration `{(0, 0)}`. -/
theorem trivial_1x1_isValidTreeConfig : IsValidTreeConfig 1 1 1 1 {(0, 0)} := by
  decide

/-- The first Shuriken arrangement on a `4 * c × 4 * r` grid: boxes are Type C (top-left
quadrant), Type D (top-right quadrant), Type A (bottom-left quadrant), and Type B
(bottom-right quadrant). -/
def shuriken1 (c r : ℕ) : Finset (Square (4 * c) (4 * r)) :=
  Finset.univ.filter fun p ↦
    p.1.val % 2 = (if p.2.val < 2 * r then 0 else 1) ∧
    p.2.val % 2 = (if p.1.val < 2 * c then 1 else 0)

/-- The second Shuriken arrangement on a `4 * c × 4 * r` grid: boxes are Type B (top-left
quadrant), Type A (top-right quadrant), Type D (bottom-left quadrant), and Type C
(bottom-right quadrant). -/
def shuriken2 (c r : ℕ) : Finset (Square (4 * c) (4 * r)) :=
  Finset.univ.filter fun p ↦
    p.1.val % 2 = (if p.2.val < 2 * r then 1 else 0) ∧
    p.2.val % 2 = (if p.1.val < 2 * c then 0 else 1)

lemma mem_shuriken1_iff {c r : ℕ} {p : Square (4 * c) (4 * r)} :
    p ∈ shuriken1 c r ↔
      p.1.val % 2 = (if p.2.val < 2 * r then 0 else 1) ∧
      p.2.val % 2 = (if p.1.val < 2 * c then 1 else 0) := by
  simp [shuriken1]

lemma mem_shuriken2_iff {c r : ℕ} {p : Square (4 * c) (4 * r)} :
    p ∈ shuriken2 c r ↔
      p.1.val % 2 = (if p.2.val < 2 * r then 1 else 0) ∧
      p.2.val % 2 = (if p.1.val < 2 * c then 0 else 1) := by
  simp [shuriken2]

/-- The two Shuriken arrangements have no tree placements in common. -/
theorem shuriken1_disjoint_shuriken2 (c r : ℕ) : Disjoint (shuriken1 c r) (shuriken2 c r) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [mem_shuriken1_iff] at hp1
  rw [mem_shuriken2_iff] at hp2
  split_ifs at hp1 hp2 <;> omega

/-- For positive `c, r`, the two Shuriken arrangements are distinct. -/
theorem shuriken1_ne_shuriken2 {c r : ℕ} (hc : 0 < c) (hr : 0 < r) :
    shuriken1 c r ≠ shuriken2 c r := by
  intro heq
  have hmem : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ shuriken1 c r := by
    rw [mem_shuriken1_iff]; dsimp; split_ifs <;> omega
  rw [heq] at hmem
  exact (Finset.disjoint_left.mp (shuriken1_disjoint_shuriken2 c r))
    (by rw [mem_shuriken1_iff]; dsimp; split_ifs <;> omega) hmem

private lemma filter_shuriken_col_card {c r : ℕ} (j : Fin (4 * r)) (b : Bool) (u : ℕ)
    (hu : u < 2) :
    (Finset.univ.filter fun p : Square (4 * c) (4 * r) ↦
      p.2 = j ∧ p.1.val % 2 = u ∧ (if p.1.val < 2 * c then b else !b) = true).card = c := by
  let f : Fin c → Square (4 * c) (4 * r) := fun k ↦
    (⟨(if b then 2 * k.val + u else 2 * c + 2 * k.val + u), by split_ifs <;> omega⟩, j)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hval := congrArg (fun p : Square (4 * c) (4 * r) ↦ p.1.val) h
    simp only [f] at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  have heq : (Finset.univ.filter fun p : Square (4 * c) (4 * r) ↦
      p.2 = j ∧ p.1.val % 2 = u ∧ (if p.1.val < 2 * c then b else !b) = true) =
      Finset.univ.image f := by
    ext ⟨i, j'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · rintro ⟨rfl, hmod, hcond⟩
      cases b
      · have hge : ¬ i.val < 2 * c := by
          intro hlt; simp [hlt] at hcond
        refine ⟨⟨(i.val - 2 * c) / 2, by omega⟩, Prod.ext (Fin.ext ?_) rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have hlt : i.val < 2 * c := by
          by_contra hge; simp [hge] at hcond
        refine ⟨⟨i.val / 2, by omega⟩, Prod.ext (Fin.ext ?_) rfl⟩
        simp only [↓reduceIte]
        omega
    · rintro ⟨k, h⟩
      rcases Prod.mk.inj h with ⟨hi, rfl⟩
      have hival := congrArg Fin.val hi
      refine ⟨rfl, ?_, ?_⟩
      · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hival <;> omega
      · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hival ⊢ <;>
          (split_ifs <;> first | rfl | omega)
  rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma filter_shuriken_row_card {c r : ℕ} (i : Fin (4 * c)) (b : Bool) (u : ℕ)
    (hu : u < 2) :
    (Finset.univ.filter fun p : Square (4 * c) (4 * r) ↦
      p.1 = i ∧ p.2.val % 2 = u ∧ (if p.2.val < 2 * r then b else !b) = true).card = r := by
  let f : Fin r → Square (4 * c) (4 * r) := fun k ↦
    (i, ⟨(if b then 2 * k.val + u else 2 * r + 2 * k.val + u), by split_ifs <;> omega⟩)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hval := congrArg (fun p : Square (4 * c) (4 * r) ↦ p.2.val) h
    simp only [f] at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  have heq : (Finset.univ.filter fun p : Square (4 * c) (4 * r) ↦
      p.1 = i ∧ p.2.val % 2 = u ∧ (if p.2.val < 2 * r then b else !b) = true) =
      Finset.univ.image f := by
    ext ⟨i', j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · rintro ⟨rfl, hmod, hcond⟩
      cases b
      · have hge : ¬ j.val < 2 * r := by
          intro hlt; simp [hlt] at hcond
        refine ⟨⟨(j.val - 2 * r) / 2, by omega⟩, Prod.ext rfl (Fin.ext ?_)⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have hlt : j.val < 2 * r := by
          by_contra hge; simp [hge] at hcond
        refine ⟨⟨j.val / 2, by omega⟩, Prod.ext rfl (Fin.ext ?_)⟩
        simp only [↓reduceIte]
        omega
    · rintro ⟨k, h⟩
      rcases Prod.mk.inj h with ⟨rfl, hj⟩
      have hjval := congrArg Fin.val hj
      refine ⟨rfl, ?_, ?_⟩
      · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hjval <;> omega
      · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hjval ⊢ <;>
          (split_ifs <;> first | rfl | omega)
  rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- `shuriken1 c r` is a valid `(c, r)`-tree configuration on `4 * c × 4 * r`. -/
theorem shuriken1_isValidTreeConfig (c r : ℕ) :
    IsValidTreeConfig c r (4 * c) (4 * r) (shuriken1 c r) := by
  rw [isValidTreeConfig_iff]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun p hp q hq hka ↦ ?_⟩
  · have hfilt : (shuriken1 c r).filter (fun p ↦ p.2 = j) =
        Finset.univ.filter (fun p : Square (4 * c) (4 * r) ↦
          p.2 = j ∧ p.1.val % 2 = (if j.val < 2 * r then 0 else 1) ∧
          (if p.1.val < 2 * c then decide (j.val % 2 = 1) else !decide (j.val % 2 = 1)) =
            true) := by
      ext p
      simp only [Finset.mem_filter, mem_shuriken1_iff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        refine ⟨rfl, h1, ?_⟩
        split_ifs at h2 ⊢ <;> simp_all
      · rintro ⟨rfl, h1, h2⟩
        refine ⟨⟨h1, ?_⟩, rfl⟩
        split_ifs at h2 ⊢ <;> simp_all
    rw [hfilt]
    exact filter_shuriken_col_card j (decide (j.val % 2 = 1))
      (if j.val < 2 * r then 0 else 1) (by split_ifs <;> omega)
  · have hfilt : (shuriken1 c r).filter (fun p ↦ p.1 = i) =
        Finset.univ.filter (fun p : Square (4 * c) (4 * r) ↦
          p.1 = i ∧ p.2.val % 2 = (if i.val < 2 * c then 1 else 0) ∧
          (if p.2.val < 2 * r then decide (i.val % 2 = 0) else !decide (i.val % 2 = 0)) =
            true) := by
      ext p
      simp only [Finset.mem_filter, mem_shuriken1_iff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        refine ⟨rfl, h2, ?_⟩
        split_ifs at h1 ⊢ <;> simp_all
      · rintro ⟨rfl, h2, h1⟩
        refine ⟨⟨?_, h2⟩, rfl⟩
        split_ifs at h1 ⊢ <;> simp_all
    rw [hfilt]
    exact filter_shuriken_row_card i (decide (i.val % 2 = 0))
      (if i.val < 2 * c then 1 else 0) (by split_ifs <;> omega)
  · rw [mem_shuriken1_iff] at hp hq
    rw [isKingAdj_iff] at hka
    rcases hka with ⟨hne, h1, h2, h3, h4⟩
    apply hne
    apply Prod.ext <;> apply Fin.ext
    · split_ifs at hp hq <;> omega
    · split_ifs at hp hq <;> omega

/-- `shuriken2 c r` is a valid `(c, r)`-tree configuration on `4 * c × 4 * r`. -/
theorem shuriken2_isValidTreeConfig (c r : ℕ) :
    IsValidTreeConfig c r (4 * c) (4 * r) (shuriken2 c r) := by
  rw [isValidTreeConfig_iff]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun p hp q hq hka ↦ ?_⟩
  · have hfilt : (shuriken2 c r).filter (fun p ↦ p.2 = j) =
        Finset.univ.filter (fun p : Square (4 * c) (4 * r) ↦
          p.2 = j ∧ p.1.val % 2 = (if j.val < 2 * r then 1 else 0) ∧
          (if p.1.val < 2 * c then decide (j.val % 2 = 0) else !decide (j.val % 2 = 0)) =
            true) := by
      ext p
      simp only [Finset.mem_filter, mem_shuriken2_iff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        refine ⟨rfl, h1, ?_⟩
        split_ifs at h2 ⊢ <;> simp_all
      · rintro ⟨rfl, h1, h2⟩
        refine ⟨⟨h1, ?_⟩, rfl⟩
        split_ifs at h2 ⊢ <;> simp_all
    rw [hfilt]
    exact filter_shuriken_col_card j (decide (j.val % 2 = 0))
      (if j.val < 2 * r then 1 else 0) (by split_ifs <;> omega)
  · have hfilt : (shuriken2 c r).filter (fun p ↦ p.1 = i) =
        Finset.univ.filter (fun p : Square (4 * c) (4 * r) ↦
          p.1 = i ∧ p.2.val % 2 = (if i.val < 2 * c then 0 else 1) ∧
          (if p.2.val < 2 * r then decide (i.val % 2 = 1) else !decide (i.val % 2 = 1)) =
            true) := by
      ext p
      simp only [Finset.mem_filter, mem_shuriken2_iff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        refine ⟨rfl, h2, ?_⟩
        split_ifs at h1 ⊢ <;> simp_all
      · rintro ⟨rfl, h2, h1⟩
        refine ⟨⟨?_, h2⟩, rfl⟩
        split_ifs at h1 ⊢ <;> simp_all
    rw [hfilt]
    exact filter_shuriken_row_card i (decide (i.val % 2 = 1))
      (if i.val < 2 * c then 0 else 1) (by split_ifs <;> omega)
  · rw [mem_shuriken2_iff] at hp hq
    rw [isKingAdj_iff] at hka
    rcases hka with ⟨hne, h1, h2, h3, h4⟩
    apply hne
    apply Prod.ext <;> apply Fin.ext
    · split_ifs at hp hq <;> omega
    · split_ifs at hp hq <;> omega

/-! ### Minimal Grid Size Lower Bound -/

/-- Any two distinct squares inside the same $2 \times 2$ block (same `val / 2` in both
coordinates) are King-adjacent, so any valid tree configuration contains at most one tree per
$2 \times 2$ block. -/
private lemma card_block_le_one {c r m n : ℕ} {T : Finset (Square m n)}
    (hT : IsValidTreeConfig c r m n T) (a b : ℕ) :
    (T.filter fun p ↦ p.1.val / 2 = a ∧ p.2.val / 2 = b).card ≤ 1 := by
  rw [isValidTreeConfig_iff] at hT
  by_contra hgt
  push Not at hgt
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
  rw [Finset.mem_filter] at hp hq
  exact hT.2.2 p hp.1 q hq.1 (isKingAdj_iff.mpr ⟨hpq, by omega, by omega, by omega, by omega⟩)

/-- Lower bound on columns for any valid `(c, r)`-tree configuration with `2 ≤ m`:
`4 * r ≤ n`. -/
private lemma cols_ge_4r {c r m n : ℕ} (hc : 0 < c) (hm : 2 ≤ m)
    {T : Finset (Square m n)} (hT : IsValidTreeConfig c r m n T) :
    4 * r ≤ n := by
  have hT' := isValidTreeConfig_iff.mp hT
  -- Consider rows 0 and 1; every column-pair block `(0, b)` contains at most 1 tree.
  have hrow01 : (T.filter fun p ↦ p.1.val < 2).card = 2 * r := by
    have hdisj : Disjoint (T.filter fun p ↦ p.1 = ⟨0, by omega⟩)
        (T.filter fun p ↦ p.1 = ⟨1, by omega⟩) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter] at hp1 hp2
      have := congrArg Fin.val (hp1.2.symm.trans hp2.2)
      dsimp at this; omega
    have hunion : T.filter (fun p ↦ p.1.val < 2) =
        (T.filter fun p ↦ p.1 = ⟨0, by omega⟩) ∪ (T.filter fun p ↦ p.1 = ⟨1, by omega⟩) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union, Fin.ext_iff]
      constructor
      · rintro ⟨hp, hlt⟩
        by_cases h0 : p.1.val = 0
        · left; exact ⟨hp, h0⟩
        · right; exact ⟨hp, by omega⟩
      · rintro (⟨hp, h0⟩ | ⟨hp, h1⟩) <;> exact ⟨hp, by omega⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hT'.2.1 ⟨0, by omega⟩, hT'.2.1 ⟨1, by omega⟩]
    omega
  have hle_blocks : (T.filter fun p ↦ p.1.val < 2).card ≤ (n + 1) / 2 := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Square m n ↦ p.2.val / 2)
      (s := T.filter fun p ↦ p.1.val < 2) (t := Finset.range ((n + 1) / 2))
      (fun p hp ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp ⊢
        have := p.2.isLt
        omega)
    rw [hpart]
    calc ∑ b ∈ Finset.range ((n + 1) / 2),
          ((T.filter fun p ↦ p.1.val < 2).filter fun p ↦ p.2.val / 2 = b).card
        ≤ ∑ _b ∈ Finset.range ((n + 1) / 2), 1 := by
          apply Finset.sum_le_sum; intro b _
          have hsub : ((T.filter fun p ↦ p.1.val < 2).filter fun p ↦ p.2.val / 2 = b) ⊆
              (T.filter fun p ↦ p.1.val / 2 = 0 ∧ p.2.val / 2 = b) := by
            intro p hp
            simp only [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1.1, by omega, hp.2⟩
          exact (Finset.card_le_card hsub).trans (card_block_le_one hT 0 b)
      _ = (n + 1) / 2 := by simp
  have hn_ge : 4 * r - 1 ≤ n := by omega
  by_cases hne : n = 4 * r - 1
  · by_cases hr0 : r = 0
    · omega
    exfalso
    have hcol_empty : ∀ i : Fin m, (⟨i, i.isLt⟩, ⟨n - 2, by omega⟩) ∉ T := by
      intro i hmem
      let i₀ : ℕ := if i.val + 1 < m then i.val else i.val - 1
      have hi₀_lt : i₀ + 1 < m := by simp only [i₀]; split_ifs <;> omega
      have hpair_card : (T.filter fun p ↦ p.1.val = i₀ ∨ p.1.val = i₀ + 1).card = 2 * r := by
        have hdisj : Disjoint (T.filter fun p ↦ p.1 = ⟨i₀, by omega⟩)
            (T.filter fun p ↦ p.1 = ⟨i₀ + 1, hi₀_lt⟩) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_filter] at hp1 hp2
          have := congrArg Fin.val (hp1.2.symm.trans hp2.2)
          dsimp at this; omega
        have hunion : (T.filter fun p ↦ p.1.val = i₀ ∨ p.1.val = i₀ + 1) =
            (T.filter fun p ↦ p.1 = ⟨i₀, by omega⟩) ∪
            (T.filter fun p ↦ p.1 = ⟨i₀ + 1, hi₀_lt⟩) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_union, Fin.ext_iff]
          tauto
        rw [hunion, Finset.card_union_of_disjoint hdisj,
          hT'.2.1 ⟨i₀, by omega⟩, hT'.2.1 ⟨i₀ + 1, hi₀_lt⟩]
        omega
      have hlast_has : ∃ p ∈ T, (p.1.val = i₀ ∨ p.1.val = i₀ + 1) ∧ p.2.val = n - 1 := by
        by_contra hnone; push Not at hnone
        have hpart := Finset.card_eq_sum_card_fiberwise
          (f := fun p : Square m n ↦ p.2.val / 2)
          (s := T.filter fun p ↦ p.1.val = i₀ ∨ p.1.val = i₀ + 1)
          (t := Finset.range (2 * r - 1))
          (fun p hp ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp ⊢
            have := p.2.isLt
            have hne_last := hnone p hp.1 hp.2
            omega)
        have hle_prev : (T.filter fun p ↦ p.1.val = i₀ ∨ p.1.val = i₀ + 1).card ≤ 2 * r - 1 := by
          rw [hpart]
          calc ∑ b ∈ Finset.range (2 * r - 1),
                ((T.filter fun p ↦ p.1.val = i₀ ∨ p.1.val = i₀ + 1).filter
                  fun p ↦ p.2.val / 2 = b).card
              ≤ ∑ _b ∈ Finset.range (2 * r - 1), 1 := by
                apply Finset.sum_le_sum; intro b _
                by_contra hgt; push Not at hgt
                obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
                simp only [Finset.mem_filter] at hp hq
                exact hT'.2.2 p hp.1.1 q hq.1.1
                  (isKingAdj_iff.mpr ⟨hpq, by omega, by omega, by omega, by omega⟩)
            _ = 2 * r - 1 := by simp
        omega
      rcases hlast_has with ⟨q, hq, hqrow, hqcol⟩
      have hne_pq : (i, ⟨n - 2, by omega⟩) ≠ q := by
        intro heq; have := congrArg (fun p : Square m n ↦ p.2.val) heq; simp at this; omega
      exact hT'.2.2 _ hmem q hq (isKingAdj_iff.mpr
        ⟨hne_pq, by dsimp; simp only [i₀] at hqrow; split_ifs at hqrow <;> omega,
          by dsimp; simp only [i₀] at hqrow; split_ifs at hqrow <;> omega,
          by dsimp; omega, by dsimp; omega⟩)
    have hemp : T.filter (fun p ↦ p.2 = ⟨n - 2, by omega⟩) = ∅ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hmem hj; rw [hj] at hmem; exact hcol_empty i hmem
    have hcard := hT'.1 ⟨n - 2, by omega⟩
    rw [hemp, Finset.card_empty] at hcard
    omega
  · omega

/-- **Minimal grid size** (first part of Theorem `\label{thm:smallest_size}`): for positive
`c, r, m, n`, every valid `(c, r)`-tree configuration on `m × n` is either the trivial
`1 × 1` `(1, 1)`-tree puzzle or satisfies `4 * c ≤ m` and `4 * r ≤ n`. -/
theorem IsValidTreeConfig.min_size {c r m n : ℕ} (hc : 0 < c) (hr : 0 < r)
    (hm : 0 < m) (hn : 0 < n) {T : Finset (Square m n)}
    (hT : IsValidTreeConfig c r m n T) :
    (c = 1 ∧ r = 1 ∧ m = 1 ∧ n = 1) ∨ (4 * c ≤ m ∧ 4 * r ≤ n) := by
  have hT' := isValidTreeConfig_iff.mp hT
  by_cases hm1 : m = 1
  · left
    have hcard_le : T.card ≤ n := by
      calc T.card ≤ Fintype.card (Square m n) := Finset.card_le_univ T
        _ = n := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hm1, one_mul]
    have hcn : c * n = r * 1 := by simpa [hm1] using hT.size_limit
    have hcard_eq : T.card = c * n := hT.card_eq_mul_cols
    have hc1 : c = 1 := by nlinarith
    have hn1 : n = 1 := by
      by_contra hn_ne
      have hn2 : 2 ≤ n := by omega
      have h0 : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ T := by
        have hcol0 := hT'.1 ⟨0, by omega⟩
        obtain ⟨p, hp⟩ :=
          Finset.card_pos.mp (by omega : 0 < (T.filter (fun p ↦ p.2 = ⟨0, by omega⟩)).card)
        rw [Finset.mem_filter] at hp
        have hp0 : p.1 = ⟨0, by omega⟩ := Fin.ext (by have := p.1.isLt; dsimp; omega)
        have : p = (⟨0, by omega⟩, ⟨0, by omega⟩) := Prod.ext hp0 hp.2
        exact this ▸ hp.1
      have h1 : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ T := by
        have hcol1 := hT'.1 ⟨1, by omega⟩
        obtain ⟨p, hp⟩ :=
          Finset.card_pos.mp (by omega : 0 < (T.filter (fun p ↦ p.2 = ⟨1, by omega⟩)).card)
        rw [Finset.mem_filter] at hp
        have hp0 : p.1 = ⟨0, by omega⟩ := Fin.ext (by have := p.1.isLt; dsimp; omega)
        have : p = (⟨0, by omega⟩, ⟨1, by omega⟩) := Prod.ext hp0 hp.2
        exact this ▸ hp.1
      exact hT'.2.2 _ h0 _ h1 (by simp [isKingAdj_iff])
    exact ⟨hc1, by nlinarith, hm1, hn1⟩
  · by_cases hn1 : n = 1
    · left
      have hcard_le : T.card ≤ m := by
        calc T.card ≤ Fintype.card (Square m n) := Finset.card_le_univ T
          _ = m := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hn1, mul_one]
      have hcn : c * 1 = r * m := by simpa [hn1] using hT.size_limit
      have hcard_eq : T.card = r * m := hT.card_eq_mul_rows
      have hr1 : r = 1 := by nlinarith
      have hm_eq : m = 1 := by
        have hT_sw := hT.map_swapSquare
        have hT_sw' := isValidTreeConfig_iff.mp hT_sw
        by_contra hm_ne
        have hm2 : 2 ≤ m := by omega
        have h0 : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ T := by
          have hrow0 := hT'.2.1 ⟨0, by omega⟩
          obtain ⟨p, hp⟩ :=
            Finset.card_pos.mp (by omega : 0 < (T.filter (fun p ↦ p.1 = ⟨0, by omega⟩)).card)
          rw [Finset.mem_filter] at hp
          have hp0 : p.2 = ⟨0, by omega⟩ := Fin.ext (by have := p.2.isLt; dsimp; omega)
          have : p = (⟨0, by omega⟩, ⟨0, by omega⟩) := Prod.ext hp.2 hp0
          exact this ▸ hp.1
        have h1 : (⟨1, by omega⟩, ⟨0, by omega⟩) ∈ T := by
          have hrow1 := hT'.2.1 ⟨1, by omega⟩
          obtain ⟨p, hp⟩ :=
            Finset.card_pos.mp (by omega : 0 < (T.filter (fun p ↦ p.1 = ⟨1, by omega⟩)).card)
          rw [Finset.mem_filter] at hp
          have hp0 : p.2 = ⟨0, by omega⟩ := Fin.ext (by have := p.2.isLt; dsimp; omega)
          have : p = (⟨1, by omega⟩, ⟨0, by omega⟩) := Prod.ext hp.2 hp0
          exact this ▸ hp.1
        exact hT'.2.2 _ h0 _ h1 (by simp [isKingAdj_iff])
      exact absurd hm_eq hm1
    · right
      have hm2 : 2 ≤ m := by omega
      have hn2 : 2 ≤ n := by omega
      exact ⟨cols_ge_4r hr hn2 hT.map_swapSquare, cols_ge_4r hc hm2 hT⟩

/-! ### Exact Classification of `4 * c × 4 * r` Configurations -/

/-- Exact 1-tree-per-box lemma on `4 * c × 4 * r`: every $2 \times 2$ box `(a, b)` contains
a unique tree of `T`. -/
private lemma existsUnique_in_box {c r : ℕ} {T : Finset (Square (4 * c) (4 * r))}
    (hT : IsValidTreeConfig c r (4 * c) (4 * r) T)
    (a : Fin (2 * c)) (b : Fin (2 * r)) :
    ∃! o : Fin 2 × Fin 2,
      (⟨2 * a.val + o.1.val, by omega⟩, ⟨2 * b.val + o.2.val, by omega⟩) ∈ T := by
  let box (a' : Fin (2 * c)) (b' : Fin (2 * r)) : Finset (Square (4 * c) (4 * r)) :=
    T.filter fun p ↦ p.1.val / 2 = a'.val ∧ p.2.val / 2 = b'.val
  have hle : ∀ x : Fin (2 * c) × Fin (2 * r), (box x.1 x.2).card ≤ 1 :=
    fun x ↦ card_block_le_one hT x.1.val x.2.val
  have hsum : ∑ x : Fin (2 * c) × Fin (2 * r), (box x.1 x.2).card = 4 * c * r := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Square (4 * c) (4 * r) ↦
        ((⟨p.1.val / 2, by omega⟩ : Fin (2 * c)), (⟨p.2.val / 2, by omega⟩ : Fin (2 * r))))
      (s := T) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    have hcard : T.card = 4 * c * r := by rw [hT.card_eq_mul_cols]; ring
    rw [← hcard, hpart]
    apply Finset.sum_congr rfl
    rintro ⟨a', b'⟩ _
    congr 1
  have heq1 : (box a b).card = 1 := by
    by_contra hne
    have hlt : (box a b).card < 1 := Nat.lt_of_le_of_ne (hle (a, b)) hne
    have hsum_lt : ∑ x : Fin (2 * c) × Fin (2 * r), (box x.1 x.2).card <
        ∑ _x : Fin (2 * c) × Fin (2 * r), 1 :=
      Finset.sum_lt_sum (fun x _ ↦ hle x) ⟨(a, b), Finset.mem_univ _, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, mul_one] at hsum_lt
    nlinarith
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp heq1
  have hpmem : p ∈ box a b := hp ▸ Finset.mem_singleton_self p
  rw [Finset.mem_filter] at hpmem
  refine ⟨(⟨p.1.val % 2, by omega⟩, ⟨p.2.val % 2, by omega⟩), ?_, ?_⟩
  · convert hpmem.1 using 1
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · intro o ho
    have hob : (⟨2 * a.val + o.1.val, by omega⟩, ⟨2 * b.val + o.2.val, by omega⟩) ∈ box a b :=
      Finset.mem_filter.mpr ⟨ho, by dsimp; omega, by dsimp; omega⟩
    rw [hp, Finset.mem_singleton] at hob
    have h1 := congrArg (fun q : Square (4 * c) (4 * r) ↦ q.1.val) hob
    have h2 := congrArg (fun q : Square (4 * c) (4 * r) ↦ q.2.val) hob
    dsimp at h1 h2
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

/-- **Shuriken classification** (second part of Theorem `\label{thm:smallest_size}`): for
positive integers `c` and `r`, the ONLY valid `(c, r)`-tree configurations on a `4 * c × 4 * r`
grid are `shuriken1 c r` and `shuriken2 c r`. -/
theorem isValidTreeConfig_4c_4r_iff {c r : ℕ} (hc : 0 < c) (hr : 0 < r)
    (T : Finset (Square (4 * c) (4 * r))) :
    IsValidTreeConfig c r (4 * c) (4 * r) T ↔ T = shuriken1 c r ∨ T = shuriken2 c r := by
  constructor
  · intro hT
    have hT' := isValidTreeConfig_iff.mp hT
    -- Extract the unique tree offset `(u(a, b), v(a, b)) : Fin 2 × Fin 2` in every box `(a, b)`.
    let u : Fin (2 * c) → Fin (2 * r) → Fin 2 := fun a b ↦ (existsUnique_in_box hT a b).choose.1
    let v : Fin (2 * c) → Fin (2 * r) → Fin 2 := fun a b ↦ (existsUnique_in_box hT a b).choose.2
    have huv_mem : ∀ a b,
        (⟨2 * a.val + (u a b).val, by omega⟩, ⟨2 * b.val + (v a b).val, by omega⟩) ∈ T :=
      fun a b ↦ (existsUnique_in_box hT a b).choose_spec.1
    have huv_uniq : ∀ (a : Fin (2 * c)) (b : Fin (2 * r)) (o : Fin 2 × Fin 2),
        (⟨2 * a.val + o.1.val, by omega⟩, ⟨2 * b.val + o.2.val, by omega⟩) ∈ T →
        o.1 = u a b ∧ o.2 = v a b := by
      intro a b o ho
      have heq := (existsUnique_in_box hT a b).choose_spec.2 o ho
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    have hT_iff : ∀ p : Square (4 * c) (4 * r), p ∈ T ↔
        p.1.val % 2 = (u ⟨p.1.val / 2, by omega⟩ ⟨p.2.val / 2, by omega⟩).val ∧
        p.2.val % 2 = (v ⟨p.1.val / 2, by omega⟩ ⟨p.2.val / 2, by omega⟩).val := by
      intro p
      constructor
      · intro hp
        have hp' : (⟨2 * (p.1.val / 2) + p.1.val % 2, by omega⟩,
            ⟨2 * (p.2.val / 2) + p.2.val % 2, by omega⟩) ∈ T := by
          convert hp using 1
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        have ⟨h1, h2⟩ := huv_uniq ⟨p.1.val / 2, by omega⟩ ⟨p.2.val / 2, by omega⟩
          (⟨p.1.val % 2, by omega⟩, ⟨p.2.val % 2, by omega⟩) hp'
        exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
      · rintro ⟨h1, h2⟩
        have hm := huv_mem ⟨p.1.val / 2, by omega⟩ ⟨p.2.val / 2, by omega⟩
        convert hm using 1
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    -- Horizontal monotonicity: `v a b = 1` forces `v a (b + 1) = 1`.
    have hv_mono : ∀ (a : Fin (2 * c)) (b : Fin (2 * r)) (hb : b.val + 1 < 2 * r),
        (v a b).val = 1 → (v a ⟨b.val + 1, hb⟩).val = 1 := by
      intro a b hb hv1
      by_contra hne
      have hv0 : (v a ⟨b.val + 1, hb⟩).val = 0 := by have := (v a ⟨b.val + 1, hb⟩).isLt; omega
      have hp := huv_mem a b
      have hq := huv_mem a ⟨b.val + 1, hb⟩
      have hne_pq : (⟨2 * a.val + (u a b).val, by omega⟩ : Fin (4 * c)) ≠
          ⟨2 * a.val + (u a ⟨b.val + 1, hb⟩).val, by omega⟩ ∨
          (⟨2 * b.val + (v a b).val, by omega⟩ : Fin (4 * r)) ≠
          ⟨2 * (b.val + 1) + (v a ⟨b.val + 1, hb⟩).val, by omega⟩ :=
        Or.inr (by simp [Fin.ext_iff]; omega)
      exact hT'.2.2 _ hp _ hq (isKingAdj_iff.mpr ⟨fun h ↦ by
        rcases Prod.mk.inj h with ⟨h1, h2⟩; rcases hne_pq with hne' | hne' <;> exact hne' ‹_›,
        by dsimp; have := (u a b).isLt; have := (u a ⟨b.val + 1, hb⟩).isLt; omega,
        by dsimp; have := (u a b).isLt; have := (u a ⟨b.val + 1, hb⟩).isLt; omega,
        by dsimp; omega, by dsimp; omega⟩)
    have hv_mono_le : ∀ (a : Fin (2 * c)) (b₁ b₂ : Fin (2 * r)),
        b₁.val ≤ b₂.val → (v a b₁).val = 1 → (v a b₂).val = 1 := by
      intro a b₁ b₂ hle h1
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      induction d generalizing b₂ with
      | zero =>
        have : b₁ = b₂ := Fin.ext (by omega)
        exact this ▸ h1
      | succ d ih =>
        have hlt : b₁.val + d < 2 * r := by omega
        have hstep := ih ⟨b₁.val + d, hlt⟩ (by dsimp; omega) rfl
        have hsucc := hv_mono a ⟨b₁.val + d, hlt⟩ (by dsimp; omega) hstep
        have heq : (⟨b₁.val + d + 1, by omega⟩ : Fin (2 * r)) = b₂ :=
          Fin.ext (by dsimp; omega)
        exact heq ▸ hsucc
    -- Column 1 has `c` trees, so `c` box-rows have `v a 0 = 1`; column `4r - 2` has `c` trees,
    -- so `c` box-rows have `v a (2r - 1) = 0`. Since `v` is monotone, every box-row has
    -- constant `v a b = colSide a`!
    have hv_const : ∃ colSide : Fin (2 * c) → Fin 2,
        (∀ a b, v a b = colSide a) ∧
        (Finset.univ.filter fun a ↦ (colSide a).val = 0).card = c ∧
        (Finset.univ.filter fun a ↦ (colSide a).val = 1).card = c := by
      have hcard_right : (Finset.univ.filter fun a : Fin (2 * c) ↦
          (v a ⟨0, by omega⟩).val = 1).card = c := by
        have hcol1 := hT'.1 ⟨1, by omega⟩
        let g : Fin (2 * c) → Square (4 * c) (4 * r) := fun a ↦
          (⟨2 * a.val + (u a ⟨0, by omega⟩).val, by omega⟩, ⟨1, by omega⟩)
        have hg_inj : Function.Injective g := by
          intro a₁ a₂ h
          have h1 := congrArg (fun p : Square (4 * c) (4 * r) ↦ p.1.val) h
          dsimp [g] at h1
          have := (u a₁ ⟨0, by omega⟩).isLt; have := (u a₂ ⟨0, by omega⟩).isLt
          exact Fin.ext (by omega)
        have himg : T.filter (fun p ↦ p.2 = ⟨1, by omega⟩) =
            (Finset.univ.filter fun a : Fin (2 * c) ↦ (v a ⟨0, by omega⟩).val = 1).image g := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, g]
          constructor
          · rintro ⟨hp, hp2⟩
            have hmem := (hT_iff p).mp hp
            have hcol_div : p.2.val / 2 = 0 := by simp [hp2]
            have hcol_mod : p.2.val % 2 = 1 := by simp [hp2]
            refine ⟨⟨p.1.val / 2, by omega⟩, ?_, ?_⟩
            · have : (⟨p.2.val / 2, by omega⟩ : Fin (2 * r)) = ⟨0, by omega⟩ := Fin.ext hcol_div
              rw [← this]; exact hmem.2.symm.trans hcol_mod
            · refine Prod.ext (Fin.ext ?_) hp2.symm
              have : (⟨p.2.val / 2, by omega⟩ : Fin (2 * r)) = ⟨0, by omega⟩ := Fin.ext hcol_div
              dsimp; rw [← this, ← hmem.1]; omega
          · rintro ⟨a, ha, rfl⟩
            refine ⟨?_, rfl⟩
            have hm := huv_mem a ⟨0, by omega⟩
            simpa [ha] using hm
        rw [himg, Finset.card_image_of_injective _ hg_inj] at hcol1
        exact hcol1
      have hcard_left : (Finset.univ.filter fun a : Fin (2 * c) ↦
          (v a ⟨2 * r - 1, by omega⟩).val = 0).card = c := by
        have hcolL := hT'.1 ⟨4 * r - 2, by omega⟩
        let g : Fin (2 * c) → Square (4 * c) (4 * r) := fun a ↦
          (⟨2 * a.val + (u a ⟨2 * r - 1, by omega⟩).val, by omega⟩, ⟨4 * r - 2, by omega⟩)
        have hg_inj : Function.Injective g := by
          intro a₁ a₂ h
          have h1 := congrArg (fun p : Square (4 * c) (4 * r) ↦ p.1.val) h
          dsimp [g] at h1
          have := (u a₁ ⟨2 * r - 1, by omega⟩).isLt; have := (u a₂ ⟨2 * r - 1, by omega⟩).isLt
          exact Fin.ext (by omega)
        have himg : T.filter (fun p ↦ p.2 = ⟨4 * r - 2, by omega⟩) =
            (Finset.univ.filter fun a : Fin (2 * c) ↦
              (v a ⟨2 * r - 1, by omega⟩).val = 0).image g := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, g]
          constructor
          · rintro ⟨hp, hp2⟩
            have hmem := (hT_iff p).mp hp
            have hcol_div : p.2.val / 2 = 2 * r - 1 := by rw [hp2]; dsimp; omega
            have hcol_mod : p.2.val % 2 = 0 := by rw [hp2]; dsimp; omega
            refine ⟨⟨p.1.val / 2, by omega⟩, ?_, ?_⟩
            · have : (⟨p.2.val / 2, by omega⟩ : Fin (2 * r)) = ⟨2 * r - 1, by omega⟩ :=
                Fin.ext hcol_div
              rw [← this]; exact hmem.2.symm.trans hcol_mod
            · refine Prod.ext (Fin.ext ?_) hp2.symm
              have : (⟨p.2.val / 2, by omega⟩ : Fin (2 * r)) = ⟨2 * r - 1, by omega⟩ :=
                Fin.ext hcol_div
              dsimp; rw [← this, ← hmem.1]; omega
          · rintro ⟨a, ha, rfl⟩
            refine ⟨?_, rfl⟩
            have hm := huv_mem a ⟨2 * r - 1, by omega⟩
            convert hm using 1
            refine Prod.ext rfl (Fin.ext ?_)
            dsimp; omega
        rw [himg, Finset.card_image_of_injective _ hg_inj] at hcolL
        exact hcolL
      have hdisj : Disjoint
          (Finset.univ.filter fun a : Fin (2 * c) ↦ (v a ⟨0, by omega⟩).val = 1)
          (Finset.univ.filter fun a : Fin (2 * c) ↦ (v a ⟨2 * r - 1, by omega⟩).val = 0) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha0
        rw [Finset.mem_filter] at ha1 ha0
        have := hv_mono_le a ⟨0, by omega⟩ ⟨2 * r - 1, by omega⟩ (by dsimp; omega) ha1.2
        omega
      have hunion_univ :
          (Finset.univ.filter fun a : Fin (2 * c) ↦ (v a ⟨0, by omega⟩).val = 1) ∪
          (Finset.univ.filter fun a : Fin (2 * c) ↦ (v a ⟨2 * r - 1, by omega⟩).val = 0) =
          Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint hdisj, hcard_right, hcard_left, Fintype.card_fin]
        omega
      refine ⟨fun a ↦ v a ⟨0, by omega⟩, fun a b ↦ ?_, ?_, hcard_right⟩
      · have hmem : a ∈ (Finset.univ.filter fun a : Fin (2 * c) ↦ (v a ⟨0, by omega⟩).val = 1) ∪
            (Finset.univ.filter fun a : Fin (2 * c) ↦ (v a ⟨2 * r - 1, by omega⟩).val = 0) := by
          rw [hunion_univ]; exact Finset.mem_univ a
        rcases Finset.mem_union.mp hmem with ha1 | ha0
        · rw [Finset.mem_filter] at ha1
          apply Fin.ext
          rw [ha1.2]
          exact hv_mono_le a ⟨0, by omega⟩ b (by dsimp; omega) ha1.2
        · rw [Finset.mem_filter] at ha0
          have hv_zero : ∀ b' : Fin (2 * r), (v a b').val = 0 := by
            intro b'
            by_contra hne
            have h1 : (v a b').val = 1 := by have := (v a b').isLt; omega
            have := hv_mono_le a b' ⟨2 * r - 1, by omega⟩ (by have := b'.isLt; dsimp; omega) h1
            omega
          exact Fin.ext ((hv_zero b).trans (hv_zero ⟨0, by omega⟩).symm)
      · have hcompl : (Finset.univ.filter fun a : Fin (2 * c) ↦ (v a ⟨0, by omega⟩).val = 0) =
            (Finset.univ.filter fun a : Fin (2 * c) ↦ (v a ⟨2 * r - 1, by omega⟩).val = 0) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h0
            have hmem : a ∈ (Finset.univ.filter fun a : Fin (2 * c) ↦
                (v a ⟨0, by omega⟩).val = 1) ∪
                (Finset.univ.filter fun a : Fin (2 * c) ↦
                  (v a ⟨2 * r - 1, by omega⟩).val = 0) := by
              rw [hunion_univ]; exact Finset.mem_univ a
            rcases Finset.mem_union.mp hmem with ha1 | ha0
            · rw [Finset.mem_filter] at ha1; omega
            · exact (Finset.mem_filter.mp ha0).2
          · intro h0
            by_contra hne
            have h1 : (v a ⟨0, by omega⟩).val = 1 := by have := (v a ⟨0, by omega⟩).isLt; omega
            have := hv_mono_le a ⟨0, by omega⟩ ⟨2 * r - 1, by omega⟩ (by dsimp; omega) h1
            omega
        rw [hcompl, hcard_left]
    -- Exact vertical dual: every box-column has constant `u a b = rowSide b`.
    have hu_mono : ∀ (a : Fin (2 * c)) (ha : a.val + 1 < 2 * c) (b : Fin (2 * r)),
        (u a b).val = 1 → (u ⟨a.val + 1, ha⟩ b).val = 1 := by
      intro a ha b hu1
      by_contra hne
      have hu0 : (u ⟨a.val + 1, ha⟩ b).val = 0 := by have := (u ⟨a.val + 1, ha⟩ b).isLt; omega
      have hp := huv_mem a b
      have hq := huv_mem ⟨a.val + 1, ha⟩ b
      exact hT'.2.2 _ hp _ hq (isKingAdj_iff.mpr ⟨fun h ↦ by
        have h1 := congrArg (fun p : Square (4 * c) (4 * r) ↦ p.1.val) h
        dsimp at h1; omega,
        by dsimp; omega, by dsimp; omega,
        by dsimp; have := (v a b).isLt; have := (v ⟨a.val + 1, ha⟩ b).isLt; omega,
        by dsimp; have := (v a b).isLt; have := (v ⟨a.val + 1, ha⟩ b).isLt; omega⟩)
    have hu_mono_le : ∀ (a₁ a₂ : Fin (2 * c)) (b : Fin (2 * r)),
        a₁.val ≤ a₂.val → (u a₁ b).val = 1 → (u a₂ b).val = 1 := by
      intro a₁ a₂ b hle h1
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      induction d generalizing a₂ with
      | zero =>
        have : a₁ = a₂ := Fin.ext (by omega)
        exact this ▸ h1
      | succ d ih =>
        have hlt : a₁.val + d < 2 * c := by omega
        have hstep := ih ⟨a₁.val + d, hlt⟩ (by dsimp; omega) rfl
        have hsucc := hu_mono ⟨a₁.val + d, hlt⟩ (by dsimp; omega) b hstep
        have heq : (⟨a₁.val + d + 1, by omega⟩ : Fin (2 * c)) = a₂ :=
          Fin.ext (by dsimp; omega)
        exact heq ▸ hsucc
    have hu_const : ∃ rowSide : Fin (2 * r) → Fin 2,
        (∀ a b, u a b = rowSide b) ∧
        (Finset.univ.filter fun b ↦ (rowSide b).val = 0).card = r ∧
        (Finset.univ.filter fun b ↦ (rowSide b).val = 1).card = r := by
      have hcard_bot : (Finset.univ.filter fun b : Fin (2 * r) ↦
          (u ⟨0, by omega⟩ b).val = 1).card = r := by
        have hrow1 := hT'.2.1 ⟨1, by omega⟩
        let g : Fin (2 * r) → Square (4 * c) (4 * r) := fun b ↦
          (⟨1, by omega⟩, ⟨2 * b.val + (v ⟨0, by omega⟩ b).val, by omega⟩)
        have hg_inj : Function.Injective g := by
          intro b₁ b₂ h
          have h2 := congrArg (fun p : Square (4 * c) (4 * r) ↦ p.2.val) h
          dsimp [g] at h2
          have := (v ⟨0, by omega⟩ b₁).isLt; have := (v ⟨0, by omega⟩ b₂).isLt
          exact Fin.ext (by omega)
        have himg : T.filter (fun p ↦ p.1 = ⟨1, by omega⟩) =
            (Finset.univ.filter fun b : Fin (2 * r) ↦ (u ⟨0, by omega⟩ b).val = 1).image g := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, g]
          constructor
          · rintro ⟨hp, hp1⟩
            have hmem := (hT_iff p).mp hp
            have hrow_div : p.1.val / 2 = 0 := by simp [hp1]
            have hrow_mod : p.1.val % 2 = 1 := by simp [hp1]
            refine ⟨⟨p.2.val / 2, by omega⟩, ?_, ?_⟩
            · have : (⟨p.1.val / 2, by omega⟩ : Fin (2 * c)) = ⟨0, by omega⟩ := Fin.ext hrow_div
              rw [← this]; exact hmem.1.symm.trans hrow_mod
            · refine Prod.ext hp1.symm (Fin.ext ?_)
              have : (⟨p.1.val / 2, by omega⟩ : Fin (2 * c)) = ⟨0, by omega⟩ := Fin.ext hrow_div
              dsimp; rw [← this, ← hmem.2]; omega
          · rintro ⟨b, hb, rfl⟩
            refine ⟨?_, rfl⟩
            have hm := huv_mem ⟨0, by omega⟩ b
            simpa [hb] using hm
        rw [himg, Finset.card_image_of_injective _ hg_inj] at hrow1
        exact hrow1
      have hcard_top : (Finset.univ.filter fun b : Fin (2 * r) ↦
          (u ⟨2 * c - 1, by omega⟩ b).val = 0).card = r := by
        have hrowT := hT'.2.1 ⟨4 * c - 2, by omega⟩
        let g : Fin (2 * r) → Square (4 * c) (4 * r) := fun b ↦
          (⟨4 * c - 2, by omega⟩, ⟨2 * b.val + (v ⟨2 * c - 1, by omega⟩ b).val, by omega⟩)
        have hg_inj : Function.Injective g := by
          intro b₁ b₂ h
          have h2 := congrArg (fun p : Square (4 * c) (4 * r) ↦ p.2.val) h
          dsimp [g] at h2
          have := (v ⟨2 * c - 1, by omega⟩ b₁).isLt; have := (v ⟨2 * c - 1, by omega⟩ b₂).isLt
          exact Fin.ext (by omega)
        have himg : T.filter (fun p ↦ p.1 = ⟨4 * c - 2, by omega⟩) =
            (Finset.univ.filter fun b : Fin (2 * r) ↦
              (u ⟨2 * c - 1, by omega⟩ b).val = 0).image g := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, g]
          constructor
          · rintro ⟨hp, hp1⟩
            have hmem := (hT_iff p).mp hp
            have hrow_div : p.1.val / 2 = 2 * c - 1 := by rw [hp1]; dsimp; omega
            have hrow_mod : p.1.val % 2 = 0 := by rw [hp1]; dsimp; omega
            refine ⟨⟨p.2.val / 2, by omega⟩, ?_, ?_⟩
            · have : (⟨p.1.val / 2, by omega⟩ : Fin (2 * c)) = ⟨2 * c - 1, by omega⟩ :=
                Fin.ext hrow_div
              rw [← this]; exact hmem.1.symm.trans hrow_mod
            · refine Prod.ext hp1.symm (Fin.ext ?_)
              have : (⟨p.1.val / 2, by omega⟩ : Fin (2 * c)) = ⟨2 * c - 1, by omega⟩ :=
                Fin.ext hrow_div
              dsimp; rw [← this, ← hmem.2]; omega
          · rintro ⟨b, hb, rfl⟩
            refine ⟨?_, rfl⟩
            have hm := huv_mem ⟨2 * c - 1, by omega⟩ b
            convert hm using 1
            refine Prod.ext (Fin.ext ?_) rfl
            dsimp; omega
        rw [himg, Finset.card_image_of_injective _ hg_inj] at hrowT
        exact hrowT
      have hdisj : Disjoint
          (Finset.univ.filter fun b : Fin (2 * r) ↦ (u ⟨0, by omega⟩ b).val = 1)
          (Finset.univ.filter fun b : Fin (2 * r) ↦ (u ⟨2 * c - 1, by omega⟩ b).val = 0) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb0
        rw [Finset.mem_filter] at hb1 hb0
        have := hu_mono_le ⟨0, by omega⟩ ⟨2 * c - 1, by omega⟩ b (by dsimp; omega) hb1.2
        omega
      have hunion_univ :
          (Finset.univ.filter fun b : Fin (2 * r) ↦ (u ⟨0, by omega⟩ b).val = 1) ∪
          (Finset.univ.filter fun b : Fin (2 * r) ↦ (u ⟨2 * c - 1, by omega⟩ b).val = 0) =
          Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint hdisj, hcard_bot, hcard_top, Fintype.card_fin]
        omega
      refine ⟨fun b ↦ u ⟨0, by omega⟩ b, fun a b ↦ ?_, ?_, hcard_bot⟩
      · have hmem : b ∈ (Finset.univ.filter fun b : Fin (2 * r) ↦ (u ⟨0, by omega⟩ b).val = 1) ∪
            (Finset.univ.filter fun b : Fin (2 * r) ↦ (u ⟨2 * c - 1, by omega⟩ b).val = 0) := by
          rw [hunion_univ]; exact Finset.mem_univ b
        rcases Finset.mem_union.mp hmem with hb1 | hb0
        · rw [Finset.mem_filter] at hb1
          apply Fin.ext
          rw [hb1.2]
          exact hu_mono_le ⟨0, by omega⟩ a b (by dsimp; omega) hb1.2
        · rw [Finset.mem_filter] at hb0
          have hu_zero : ∀ a' : Fin (2 * c), (u a' b).val = 0 := by
            intro a'
            by_contra hne
            have h1 : (u a' b).val = 1 := by have := (u a' b).isLt; omega
            have := hu_mono_le a' ⟨2 * c - 1, by omega⟩ b (by have := a'.isLt; dsimp; omega) h1
            omega
          exact Fin.ext ((hu_zero a).trans (hu_zero ⟨0, by omega⟩).symm)
      · have hcompl : (Finset.univ.filter fun b : Fin (2 * r) ↦ (u ⟨0, by omega⟩ b).val = 0) =
            (Finset.univ.filter fun b : Fin (2 * r) ↦ (u ⟨2 * c - 1, by omega⟩ b).val = 0) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h0
            have hmem : b ∈ (Finset.univ.filter fun b : Fin (2 * r) ↦
                (u ⟨0, by omega⟩ b).val = 1) ∪
                (Finset.univ.filter fun b : Fin (2 * r) ↦
                  (u ⟨2 * c - 1, by omega⟩ b).val = 0) := by
              rw [hunion_univ]; exact Finset.mem_univ b
            rcases Finset.mem_union.mp hmem with hb1 | hb0
            · rw [Finset.mem_filter] at hb1; omega
            · exact (Finset.mem_filter.mp hb0).2
          · intro h0
            by_contra hne
            have h1 : (u ⟨0, by omega⟩ b).val = 1 := by have := (u ⟨0, by omega⟩ b).isLt; omega
            have := hu_mono_le ⟨0, by omega⟩ ⟨2 * c - 1, by omega⟩ b (by dsimp; omega) h1
            omega
        rw [hcompl, hcard_top]
    rcases hv_const with ⟨colSide, hv_eq, hcol0, hcol1⟩
    rcases hu_const with ⟨rowSide, hu_eq, hrow0, hrow1⟩
    -- Diagonal junction constraints between `colSide` and `rowSide`:
    -- (1) `colSide` transition `1 → 0` and `rowSide` transition `1 → 0` cannot both occur.
    have hno_10 : ∀ (a : Fin (2 * c)) (ha : a.val + 1 < 2 * c)
        (b : Fin (2 * r)) (hb : b.val + 1 < 2 * r),
        (colSide a).val = 1 → (colSide ⟨a.val + 1, ha⟩).val = 0 →
        (rowSide b).val = 1 → (rowSide ⟨b.val + 1, hb⟩).val = 0 → False := by
      intro a ha b hb hca hca' hrb hrb'
      have hp := huv_mem a b
      have hq := huv_mem ⟨a.val + 1, ha⟩ ⟨b.val + 1, hb⟩
      have hvp := congrArg Fin.val (hv_eq a b)
      have hup := congrArg Fin.val (hu_eq a b)
      have hvq := congrArg Fin.val (hv_eq ⟨a.val + 1, ha⟩ ⟨b.val + 1, hb⟩)
      have huq := congrArg Fin.val (hu_eq ⟨a.val + 1, ha⟩ ⟨b.val + 1, hb⟩)
      exact hT'.2.2 _ hp _ hq (isKingAdj_iff.mpr ⟨fun h ↦ by
        have h1 := congrArg (fun p : Square (4 * c) (4 * r) ↦ p.1.val) h
        dsimp at h1; omega,
        by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
    -- (2) `colSide` transition `0 → 1` and `rowSide` transition `0 → 1` cannot both occur.
    have hno_01 : ∀ (a : Fin (2 * c)) (ha : a.val + 1 < 2 * c)
        (b : Fin (2 * r)) (hb : b.val + 1 < 2 * r),
        (colSide a).val = 0 → (colSide ⟨a.val + 1, ha⟩).val = 1 →
        (rowSide b).val = 0 → (rowSide ⟨b.val + 1, hb⟩).val = 1 → False := by
      intro a ha b hb hca hca' hrb hrb'
      have hp := huv_mem a ⟨b.val + 1, hb⟩
      have hq := huv_mem ⟨a.val + 1, ha⟩ b
      have hvp := congrArg Fin.val (hv_eq a ⟨b.val + 1, hb⟩)
      have hup := congrArg Fin.val (hu_eq a ⟨b.val + 1, hb⟩)
      have hvq := congrArg Fin.val (hv_eq ⟨a.val + 1, ha⟩ b)
      have huq := congrArg Fin.val (hu_eq ⟨a.val + 1, ha⟩ b)
      exact hT'.2.2 _ hp _ hq (isKingAdj_iff.mpr ⟨fun h ↦ by
        have h1 := congrArg (fun p : Square (4 * c) (4 * r) ↦ p.1.val) h
        dsimp at h1; omega,
        by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
    -- Any balanced binary sequence on `Fin (2k)` has at least one `0 → 1` or `1 → 0` step.
    have exists_step : ∀ {k : ℕ} (hk : 0 < k) (f : Fin (2 * k) → Fin 2),
        (Finset.univ.filter fun x ↦ (f x).val = 0).card = k →
        (Finset.univ.filter fun x ↦ (f x).val = 1).card = k →
        (∃ (x : Fin (2 * k)) (hx : x.val + 1 < 2 * k),
          (f x).val = 0 ∧ (f ⟨x.val + 1, hx⟩).val = 1) ∨
        (∃ (x : Fin (2 * k)) (hx : x.val + 1 < 2 * k),
          (f x).val = 1 ∧ (f ⟨x.val + 1, hx⟩).val = 0) := by
      intro k hk f hf0 hf1
      by_contra hnone; push Not at hnone
      have hconst : ∀ x : Fin (2 * k), f x = f ⟨0, by omega⟩ := by
        intro x
        have hrec : ∀ (d : ℕ) (hd : d < 2 * k), f ⟨d, hd⟩ = f ⟨0, by omega⟩ := by
          intro d
          induction d with
          | zero => intro _; rfl
          | succ d ih =>
            intro hd
            have hprev := ih (by omega)
            have hne01 := hnone.1 ⟨d, by omega⟩ hd
            have hne10 := hnone.2 ⟨d, by omega⟩ hd
            dsimp at hne01 hne10
            have := (f ⟨d, by omega⟩).isLt; have := (f ⟨d + 1, hd⟩).isLt
            rw [← hprev]
            exact Fin.ext (by
              by_cases h0 : (f ⟨d, by omega⟩).val = 0
              · have := hne01 h0; omega
              · have := hne10 (by omega); omega)
        exact hrec x.val x.isLt
      obtain ⟨x0, hx0⟩ :=
        Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun x ↦ (f x).val = 0).card)
      obtain ⟨x1, hx1⟩ :=
        Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun x ↦ (f x).val = 1).card)
      rw [Finset.mem_filter] at hx0 hx1
      have h0 := congrArg Fin.val (hconst x0)
      have h1 := congrArg Fin.val (hconst x1)
      omega
    -- A binary sequence on `Fin (2k)` with `k` zeros, `k` ones, and no `0 → 1` step has
    -- `f x = 1 ↔ x < k`.
    have step_free_dec : ∀ {k : ℕ} (f : Fin (2 * k) → Fin 2),
        (Finset.univ.filter fun x ↦ (f x).val = 0).card = k →
        (Finset.univ.filter fun x ↦ (f x).val = 1).card = k →
        (∀ (x : Fin (2 * k)) (hx : x.val + 1 < 2 * k),
          (f x).val = 0 → (f ⟨x.val + 1, hx⟩).val = 1 → False) →
        ∀ x : Fin (2 * k), (f x).val = if x.val < k then 1 else 0 := by
      intro k f hf0 hf1 hno
      have hanti : ∀ (x y : Fin (2 * k)), x.val ≤ y.val → (f x).val = 0 → (f y).val = 0 := by
        intro x y hle hx0
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        induction d generalizing y with
        | zero => exact (Fin.ext (by omega) : x = y) ▸ hx0
        | succ d ih =>
          have hlt : x.val + d < 2 * k := by omega
          have hprev := ih ⟨x.val + d, hlt⟩ (by dsimp; omega) rfl
          have := (f y).isLt
          by_contra hne
          have hy1 : (f y).val = 1 := by omega
          have heq : (⟨x.val + d + 1, by omega⟩ : Fin (2 * k)) = y :=
            Fin.ext (by dsimp; omega)
          exact hno ⟨x.val + d, hlt⟩ (by dsimp; omega) hprev (heq ▸ hy1)
      have hge_zero : ∀ x : Fin (2 * k), k ≤ x.val → (f x).val = 0 := by
        intro x hx
        by_contra hne
        have hx1 : (f x).val = 1 := by have := (f x).isLt; omega
        have hsub : (Finset.univ.filter fun y : Fin (2 * k) ↦ (f y).val = 1) ⊇
            Finset.univ.filter (fun y : Fin (2 * k) ↦ y.val ≤ x.val) := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          by_contra hyne
          have hy0 : (f y).val = 0 := by have := (f y).isLt; omega
          have := hanti y x hy hy0; omega
        have hcard_le : (Finset.univ.filter fun y : Fin (2 * k) ↦ y.val ≤ x.val).card =
            x.val + 1 := by
          let emb : Fin (x.val + 1) → Fin (2 * k) := fun t ↦ ⟨t.val, by omega⟩
          have hemb : Function.Injective emb := fun _ _ h ↦
            Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; exact this)
          have himg : (Finset.univ.filter fun y : Fin (2 * k) ↦ y.val ≤ x.val) =
              Finset.univ.image emb := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
            exact ⟨fun hy ↦ ⟨⟨y.val, by omega⟩, Fin.ext rfl⟩,
              fun ⟨t, ht⟩ ↦ by have := congrArg Fin.val ht; dsimp at this; omega⟩
          rw [himg, Finset.card_image_of_injective _ hemb, Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_card hsub
        omega
      have hlt_one : ∀ x : Fin (2 * k), x.val < k → (f x).val = 1 := by
        intro x hx
        have hsub : (Finset.univ.filter fun y : Fin (2 * k) ↦ k ≤ y.val) ⊆
            (Finset.univ.filter fun y : Fin (2 * k) ↦ (f y).val = 0) := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact hge_zero y hy
        have hcard_ge : (Finset.univ.filter fun y : Fin (2 * k) ↦ k ≤ y.val).card = k := by
          let emb : Fin k → Fin (2 * k) := fun t ↦ ⟨k + t.val, by omega⟩
          have hemb : Function.Injective emb := fun _ _ h ↦
            Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
          have himg : (Finset.univ.filter fun y : Fin (2 * k) ↦ k ≤ y.val) =
              Finset.univ.image emb := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
            exact ⟨fun hy ↦ ⟨⟨y.val - k, by omega⟩, Fin.ext (by dsimp; omega)⟩,
              fun ⟨t, ht⟩ ↦ by rw [← ht]; dsimp; omega⟩
          rw [himg, Finset.card_image_of_injective _ hemb, Finset.card_univ, Fintype.card_fin]
        have heq_set := Finset.eq_of_subset_of_card_le hsub (by omega)
        by_contra hne
        have hx0 : (f x).val = 0 := by have := (f x).isLt; omega
        have hxmem : x ∈ Finset.univ.filter fun y : Fin (2 * k) ↦ k ≤ y.val := by
          rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩
        rw [Finset.mem_filter] at hxmem; omega
      intro x
      split_ifs with hx
      · exact hlt_one x hx
      · exact hge_zero x (by omega)
    -- Dual: no `1 → 0` step implies `f x = 0 ↔ x < k`.
    have step_free_inc : ∀ {k : ℕ} (f : Fin (2 * k) → Fin 2),
        (Finset.univ.filter fun x ↦ (f x).val = 0).card = k →
        (Finset.univ.filter fun x ↦ (f x).val = 1).card = k →
        (∀ (x : Fin (2 * k)) (hx : x.val + 1 < 2 * k),
          (f x).val = 1 → (f ⟨x.val + 1, hx⟩).val = 0 → False) →
        ∀ x : Fin (2 * k), (f x).val = if x.val < k then 0 else 1 := by
      intro k f hf0 hf1 hno
      let g : Fin (2 * k) → Fin 2 := fun x ↦ ⟨1 - (f x).val, by omega⟩
      have hg0 : (Finset.univ.filter fun x ↦ (g x).val = 0).card = k := by
        convert hf1 using 2; ext x; simp [g]; have := (f x).isLt; omega
      have hg1 : (Finset.univ.filter fun x ↦ (g x).val = 1).card = k := by
        convert hf0 using 2; ext x; simp [g]; have := (f x).isLt; omega
      have hg_no : ∀ (x : Fin (2 * k)) (hx : x.val + 1 < 2 * k),
          (g x).val = 0 → (g ⟨x.val + 1, hx⟩).val = 1 → False := by
        intro x hx h0 h1
        simp only [g] at h0 h1
        have := (f x).isLt; have := (f ⟨x.val + 1, hx⟩).isLt
        exact hno x hx (by omega) (by omega)
      intro x
      have hgx := step_free_dec g hg0 hg1 hg_no x
      simp only [g] at hgx
      have := (f x).isLt
      split_ifs at hgx ⊢ <;> omega
    rcases exists_step hc colSide hcol0 hcol1 with ⟨a₀, ha₀, hca0, hca1⟩ | ⟨a₀, ha₀, hca1, hca0⟩
    · -- `colSide` has a `0 → 1` step, so `rowSide` has no `0 → 1` step → `rowSide b = 1 ↔ b < r`,
      -- which gives a `1 → 0` step in `rowSide`, forcing `colSide a = 0 ↔ a < c`: `shuriken2`!
      have hrow_eq := step_free_dec rowSide hrow0 hrow1
        (fun b hb h0 h1 ↦ hno_01 a₀ ha₀ b hb hca0 hca1 h0 h1)
      have hcol_eq := step_free_inc colSide hcol0 hcol1
        (fun a ha h1 h0 ↦ hno_10 a ha ⟨r - 1, by omega⟩ (by dsimp; omega) h1 h0
          (by simpa [hr] using hrow_eq ⟨r - 1, by omega⟩)
          (by have := hrow_eq ⟨r, by omega⟩
              have heq : (⟨(⟨r - 1, by omega⟩ : Fin (2 * r)).val +
                1, by dsimp; omega⟩ : Fin (2 * r)) =
                ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq]; simpa using this))
      right
      ext p
      rw [hT_iff p, mem_shuriken2_iff, hu_eq, hv_eq, hrow_eq, hcol_eq]
      have hp1 := p.1.isLt; have hp2 := p.2.isLt
      have hdiv1 : p.1.val / 2 < c ↔ p.1.val < 2 * c := by omega
      have hdiv2 : p.2.val / 2 < r ↔ p.2.val < 2 * r := by omega
      simp only [hdiv1, hdiv2]
    · -- `colSide` has a `1 → 0` step, so `rowSide` has no `1 → 0` step → `rowSide b = 0 ↔ b < r`,
      -- forcing `colSide a = 1 ↔ a < c`: `shuriken1`!
      have hrow_eq := step_free_inc rowSide hrow0 hrow1
        (fun b hb h1 h0 ↦ hno_10 a₀ ha₀ b hb hca1 hca0 h1 h0)
      have hcol_eq := step_free_dec colSide hcol0 hcol1
        (fun a ha h0 h1 ↦ hno_01 a ha ⟨r - 1, by omega⟩ (by dsimp; omega) h0 h1
          (by simpa [hr] using hrow_eq ⟨r - 1, by omega⟩)
          (by have := hrow_eq ⟨r, by omega⟩
              have heq : (⟨(⟨r - 1, by omega⟩ : Fin (2 * r)).val +
                1, by dsimp; omega⟩ : Fin (2 * r)) =
                ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq]; simpa using this))
      left
      ext p
      rw [hT_iff p, mem_shuriken1_iff, hu_eq, hv_eq, hrow_eq, hcol_eq]
      have hp1 := p.1.isLt; have hp2 := p.2.isLt
      have hdiv1 : p.1.val / 2 < c ↔ p.1.val < 2 * c := by omega
      have hdiv2 : p.2.val / 2 < r ↔ p.2.val < 2 * r := by omega
      simp only [hdiv1, hdiv2]
  · rintro (rfl | rfl)
    · exact shuriken1_isValidTreeConfig c r
    · exact shuriken2_isValidTreeConfig c r

/-! ### Forced-Solution Corollaries (Section 7, line 964) -/

/-- If a valid `(c, r)`-tree configuration on `4 * c × 4 * r` contains a tree of `shuriken1 c r`,
it must equal `shuriken1 c r`. -/
theorem shuriken_unique_of_mem {c r : ℕ} (hc : 0 < c) (hr : 0 < r)
    {T : Finset (Square (4 * c) (4 * r))}
    (hT : IsValidTreeConfig c r (4 * c) (4 * r) T)
    {p : Square (4 * c) (4 * r)} (hp1 : p ∈ shuriken1 c r) (hpT : p ∈ T) :
    T = shuriken1 c r := by
  rcases (isValidTreeConfig_4c_4r_iff hc hr T).mp hT with rfl | rfl
  · rfl
  · exact absurd hpT (Finset.disjoint_left.mp (shuriken1_disjoint_shuriken2 c r) hp1)

/-- If a valid `(c, r)`-tree configuration on `4 * c × 4 * r` omits a square of `shuriken1 c r`,
it must equal `shuriken2 c r`. -/
theorem shuriken_unique_of_notMem {c r : ℕ} (hc : 0 < c) (hr : 0 < r)
    {T : Finset (Square (4 * c) (4 * r))}
    (hT : IsValidTreeConfig c r (4 * c) (4 * r) T)
    {p : Square (4 * c) (4 * r)} (hp1 : p ∈ shuriken1 c r) (hpT : p ∉ T) :
    T = shuriken2 c r := by
  rcases (isValidTreeConfig_4c_4r_iff hc hr T).mp hT with rfl | rfl
  · exact absurd hp1 hpT
  · rfl

end Papers.arxiv_2411_02251
