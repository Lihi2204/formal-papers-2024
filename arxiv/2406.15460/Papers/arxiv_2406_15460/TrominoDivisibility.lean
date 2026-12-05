module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Engaging Students Through
   Math Competitions", arXiv:2406.15460 (v1), https://arxiv.org/abs/2406.15460v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15460.TrominoGame

import Mathlib.Data.Finset.SDiff
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-!
# Constructive Sufficiency for 2021 USAMO Problem 3 When $3 \mid n$

This module formalizes the constructive sufficiency direction of 2021 USAMO Problem 3 (created by
Shaunak Kishore and Alex Zhai), as presented in Béla Bajnok's expository article *Engaging
Students Through Math Competitions* (`arXiv:2406.15460v1`).

## Mathematical Overview

When $n \ge 2$ is divisible by $3$, write $n = 3k$ with $k \ge 1$ and partition the $n \times n$
board into $k^2$ disjoint $3 \times 3$ sub-boards indexed by $(a, b) \in \{0, \dots, k-1\}^2$.
On a single $3 \times 3$ board ($k = 1$), the six-move sequence from Figure 3 clears all stones:
1. Place a tromino at $(0, 0)$, occupying $\{(0, 0), (1, 0), (0, 1)\}$.
2. Place a tromino at $(1, 1)$, occupying $\{(1, 1), (2, 1), (1, 2)\}$.
3. Clear full row $1$, leaving $\{(0, 0), (1, 0), (1, 2)\}$.
4. Place a tromino at $(0, 1)$, filling columns $0$ and $1$ completely.
5. Clear full column $0$.
6. Clear full column $1$, returning to the empty board.

For general $n = 3k$ ($k \ge 1$), executing these steps in five global phases across all
$3 \times 3$ blocks $(a, b)$—placing trominoes at $(3a, 3b)$, placing trominoes at
$(3a + 1, 3b + 1)$, clearing rows $3b + 1$, placing trominoes at $(3a, 3b + 1)$, and clearing
columns $3a$ and $3a + 1$—reaches the empty board from the empty board in $3k^2 + 3k > 0$ legal
moves.

## Main declarations

- `Papers.arxiv_2406_15460.figure3Moves`: explicit 6-move clearing sequence on a `3 × 3` board.
- `Papers.arxiv_2406_15460.figure3Moves_length`: length identity `figure3Moves.length = 6`.
- `Papers.arxiv_2406_15460.figure3Moves_reachable`: proof that `figure3Moves` legally transitions
  from `∅` to `∅`.
- `Papers.arxiv_2406_15460.achievableEmpty_three`: proof that `AchievableEmpty 3`.
- `Papers.arxiv_2406_15460.fivePhaseMoves`: explicit five-phase clearing move sequence on a
  `(3 * k) × (3 * k)` board.
- `Papers.arxiv_2406_15460.fivePhaseMoves_length`: length formula
  `(fivePhaseMoves k).length = 3 * k * k + 3 * k`.
- `Papers.arxiv_2406_15460.fivePhaseMoves_one`: specialization identity
  `fivePhaseMoves 1 = figure3Moves`.
- `Papers.arxiv_2406_15460.fivePhaseMoves_reachable`: proof that `fivePhaseMoves k` legally
  transitions from `∅` to `∅`.
- `Papers.arxiv_2406_15460.achievableEmpty_of_three_dvd`: proof that `AchievableEmpty n` holds
  for every `n ≥ 2` with `3 ∣ n`.

## Source correspondence

- `main.tex` (`arXiv:2406.15460v1`), lines 107–222 and Figure 3
  (*Clearing the board when $n$ is divisible by 3*).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_15460

section ThreeByThreeConstruction

/-- The explicit 6-move clearing sequence on a `3 × 3` board: placing trominoes at `(0, 0)` and
`(1, 1)`, clearing row `1`, placing a tromino at `(0, 1)`, and clearing columns `0` and `1`. -/
def figure3Moves : List (Move 3) :=
  [ .placeTromino 0 0 (by omega) (by omega),
    .placeTromino 1 1 (by omega) (by omega),
    .clearRow 1,
    .placeTromino 0 1 (by omega) (by omega),
    .clearCol 0,
    .clearCol 1 ]

/-- The explicit `3 × 3` clearing sequence consists of `6` moves. -/
@[simp]
theorem figure3Moves_length : figure3Moves.length = 6 :=
  rfl

/-- Executing `figure3Moves` on an initially empty `3 × 3` board is legal at every step and
returns to the empty board. -/
theorem figure3Moves_reachable : ReachableFrom 3 ∅ figure3Moves ∅ := by
  simp only [figure3Moves, reachableFrom_cons, reachableFrom_nil,
    Move.isLegal_placeTromino, Move.isLegal_clearRow, Move.isLegal_clearCol,
    Move.apply_placeTromino, Move.apply_clearRow, Move.apply_clearCol]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_empty_right _
  · rw [Finset.disjoint_left]
    intro p h₁ h₂
    simp only [Finset.mem_union, Finset.notMem_empty, mem_trominoCells, false_or] at h₁ h₂
    omega
  · intro p hy
    simp only [mem_rowCells, Fin.ext_iff, Fin.val_one] at hy
    simp only [Finset.mem_union, Finset.notMem_empty, mem_trominoCells, false_or]
    omega
  · rw [Finset.disjoint_left]
    intro p h₁ h₂
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty,
      mem_trominoCells, mem_rowCells, Fin.ext_iff, Fin.val_one, false_or] at h₁ h₂
    omega
  · intro p hx
    simp only [mem_colCells, Fin.ext_iff, Fin.val_zero] at hx
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.notMem_empty,
      mem_trominoCells, mem_rowCells, Fin.ext_iff, Fin.val_one, false_or]
    omega
  · intro p hx
    simp only [mem_colCells, Fin.ext_iff, Fin.val_one] at hx
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty,
      mem_trominoCells, mem_rowCells, mem_colCells, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      false_or]
    omega
  · ext p
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty,
      mem_trominoCells, mem_rowCells, mem_colCells, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      false_or, iff_false]
    omega

/-- A `3 × 3` board can return to the empty board after a nonzero number of legal moves. -/
theorem achievableEmpty_three : AchievableEmpty 3 :=
  (achievableEmpty_def 3).mpr ⟨figure3Moves, by simp, figure3Moves_reachable⟩

end ThreeByThreeConstruction

section BlockDecomposition

/-- The explicit five-phase clearing sequence on a `(3 * k) × (3 * k)` board partitioned into
`k × k` sub-boards of size `3 × 3`: placing trominoes at `(3 * a, 3 * b)` across all `(a, b)`,
placing trominoes at `(3 * a + 1, 3 * b + 1)` across all `(a, b)`, clearing rows `3 * b + 1`
across all `b`, placing trominoes at `(3 * a, 3 * b + 1)` across all `(a, b)`, and clearing
columns `3 * a` and `3 * a + 1` across all `a`. -/
def fivePhaseMoves (k : ℕ) : List (Move (3 * k)) :=
  ((List.finRange k).flatMap fun a ↦ (List.finRange k).map fun b ↦
    Move.placeTromino (3 * a.val) (3 * b.val) (by omega) (by omega)) ++
  ((List.finRange k).flatMap fun a ↦ (List.finRange k).map fun b ↦
    Move.placeTromino (3 * a.val + 1) (3 * b.val + 1) (by omega) (by omega)) ++
  ((List.finRange k).map fun b ↦
    Move.clearRow ⟨3 * b.val + 1, by omega⟩) ++
  ((List.finRange k).flatMap fun a ↦ (List.finRange k).map fun b ↦
    Move.placeTromino (3 * a.val) (3 * b.val + 1) (by omega) (by omega)) ++
  ((List.finRange k).flatMap fun a ↦
    [Move.clearCol ⟨3 * a.val, by omega⟩, Move.clearCol ⟨3 * a.val + 1, by omega⟩])

private lemma sum_map_const_nat {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ ↦ c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs _ => simp [Nat.succ_mul, Nat.add_comm]

/-- The five-phase clearing sequence on a `(3 * k) × (3 * k)` board consists of
`3 * k * k + 3 * k` moves. -/
@[simp]
theorem fivePhaseMoves_length (k : ℕ) :
    (fivePhaseMoves k).length = 3 * k * k + 3 * k := by
  simp only [fivePhaseMoves, List.length_append, List.length_flatMap, List.length_map,
    List.length_finRange, List.length_cons, List.length_nil, sum_map_const_nat]
  ring

/-- On a `3 × 3` board (`k = 1`), the five-phase clearing sequence coincides with
`figure3Moves`. -/
theorem fivePhaseMoves_one : fivePhaseMoves 1 = figure3Moves :=
  rfl

private structure TrominoPlacement (n : ℕ) where
  i : ℕ
  j : ℕ
  hi : i + 1 < n
  hj : j + 1 < n

private def TrominoPlacement.toMove {n : ℕ} (t : TrominoPlacement n) : Move n :=
  .placeTromino t.i t.j t.hi t.hj

private def TrominoPlacement.cells {n : ℕ} (t : TrominoPlacement n) :
    Finset (Fin n × Fin n) :=
  trominoCells n t.i t.j t.hi t.hj

@[simp]
private lemma mem_trominoPlacement_cells {n : ℕ} (t : TrominoPlacement n)
    (p : Fin n × Fin n) :
    p ∈ t.cells ↔
      (p.1.val = t.i ∧ p.2.val = t.j) ∨
      (p.1.val = t.i + 1 ∧ p.2.val = t.j) ∨
      (p.1.val = t.i ∧ p.2.val = t.j + 1) :=
  mem_trominoCells

private lemma reachableFrom_placeTrominoList {n : ℕ}
    (B₀ : Finset (Fin n × Fin n)) (ts : List (TrominoPlacement n))
    (hdisj₀ : ∀ t ∈ ts, Disjoint t.cells B₀)
    (hpw : ts.Pairwise (fun t₁ t₂ ↦ Disjoint t₁.cells t₂.cells)) :
    ∃ B₁, ReachableFrom n B₀ (ts.map TrominoPlacement.toMove) B₁ ∧
      ∀ p, p ∈ B₁ ↔ p ∈ B₀ ∨ ∃ t ∈ ts, p ∈ t.cells := by
  induction ts generalizing B₀ with
  | nil =>
    refine ⟨B₀, (reachableFrom_nil n B₀ B₀).mpr rfl, fun p ↦ by simp⟩
  | cons t rest ih =>
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨htrest, hpw_rest⟩
    have ht₀ : Disjoint t.cells B₀ := hdisj₀ t (by simp)
    have hrest₀ : ∀ x ∈ rest, Disjoint x.cells (B₀ ∪ t.cells) := fun x hx ↦
      Finset.disjoint_union_right.mpr
        ⟨hdisj₀ x (by simp [hx]), (htrest x hx).symm⟩
    rcases ih (B₀ ∪ t.cells) hrest₀ hpw_rest with ⟨B₁, hreach, hmem⟩
    refine ⟨B₁, ?_, fun p ↦ ?_⟩
    · simp only [List.map_cons, reachableFrom_cons]
      refine ⟨(Move.isLegal_placeTromino B₀ t.i t.j t.hi t.hj).mpr ht₀, ?_⟩
      change ReachableFrom n ((Move.placeTromino t.i t.j t.hi t.hj).apply B₀)
        (rest.map TrominoPlacement.toMove) B₁
      rw [Move.apply_placeTromino]
      exact hreach
    · rw [hmem]
      simp only [Finset.mem_union, List.mem_cons, exists_eq_or_imp, or_assoc]

private lemma reachableFrom_clearRowList {n : ℕ}
    (B₀ : Finset (Fin n × Fin n)) (rows : List (Fin n))
    (hnodup : rows.Nodup) (hsub : ∀ j ∈ rows, rowCells n j ⊆ B₀) :
    ∃ B₁, ReachableFrom n B₀ (rows.map Move.clearRow) B₁ ∧
      ∀ p, p ∈ B₁ ↔ p ∈ B₀ ∧ p.2 ∉ rows := by
  induction rows generalizing B₀ with
  | nil =>
    refine ⟨B₀, (reachableFrom_nil n B₀ B₀).mpr rfl, fun p ↦ by simp⟩
  | cons j rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hjnot, hrest⟩
    have hjB₀ : rowCells n j ⊆ B₀ := hsub j (by simp)
    have hrest_sub : ∀ j' ∈ rest, rowCells n j' ⊆ B₀ \ rowCells n j := by
      intro j' hj' p hp
      rw [Finset.mem_sdiff, mem_rowCells]
      refine ⟨hsub j' (by simp [hj']) hp, ?_⟩
      rw [mem_rowCells] at hp
      intro hpj
      exact hjnot (hp.symm.trans hpj ▸ hj')
    rcases ih (B₀ \ rowCells n j) hrest hrest_sub with ⟨B₁, hreach, hmem⟩
    refine ⟨B₁, ?_, fun p ↦ ?_⟩
    · simp only [List.map_cons, reachableFrom_cons, Move.isLegal_clearRow, Move.apply_clearRow]
      exact ⟨hjB₀, hreach⟩
    · rw [hmem, Finset.mem_sdiff, mem_rowCells]
      simp only [List.mem_cons, not_or, and_assoc]

private lemma reachableFrom_clearColList {n : ℕ}
    (B₀ : Finset (Fin n × Fin n)) (cols : List (Fin n))
    (hnodup : cols.Nodup) (hsub : ∀ i ∈ cols, colCells n i ⊆ B₀) :
    ∃ B₁, ReachableFrom n B₀ (cols.map Move.clearCol) B₁ ∧
      ∀ p, p ∈ B₁ ↔ p ∈ B₀ ∧ p.1 ∉ cols := by
  induction cols generalizing B₀ with
  | nil =>
    refine ⟨B₀, (reachableFrom_nil n B₀ B₀).mpr rfl, fun p ↦ by simp⟩
  | cons i rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hinot, hrest⟩
    have hiB₀ : colCells n i ⊆ B₀ := hsub i (by simp)
    have hrest_sub : ∀ i' ∈ rest, colCells n i' ⊆ B₀ \ colCells n i := by
      intro i' hi' p hp
      rw [Finset.mem_sdiff, mem_colCells]
      refine ⟨hsub i' (by simp [hi']) hp, ?_⟩
      rw [mem_colCells] at hp
      intro hpi
      exact hinot (hp.symm.trans hpi ▸ hi')
    rcases ih (B₀ \ colCells n i) hrest hrest_sub with ⟨B₁, hreach, hmem⟩
    refine ⟨B₁, ?_, fun p ↦ ?_⟩
    · simp only [List.map_cons, reachableFrom_cons, Move.isLegal_clearCol, Move.apply_clearCol]
      exact ⟨hiB₀, hreach⟩
    · rw [hmem, Finset.mem_sdiff, mem_colCells]
      simp only [List.mem_cons, not_or, and_assoc]

private def blockPairs (k : ℕ) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun a ↦ (List.finRange k).map fun b ↦ (a, b)

@[simp]
private lemma mem_blockPairs {k : ℕ} (x : Fin k × Fin k) :
    x ∈ blockPairs k := by
  rcases x with ⟨a, b⟩
  simp [blockPairs]

private lemma blockPairs_nodup (k : ℕ) :
    (blockPairs k).Nodup := by
  rw [blockPairs, List.nodup_flatMap]
  refine ⟨fun a _ ↦ (List.nodup_finRange k).map (fun b₁ b₂ h ↦ (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange k).pairwise_of_forall_ne fun a₁ _ a₂ _ hne ↦ ?_
  intro x hx₁ hx₂
  simp only [List.mem_map, List.mem_finRange, true_and] at hx₁ hx₂
  rcases hx₁ with ⟨b₁, rfl⟩
  rcases hx₂ with ⟨b₂, h⟩
  exact hne (Prod.mk.inj h).1.symm

private lemma pairwise_map_of_nodup {α β : Type*} {l : List α} (hl : l.Nodup)
    (f : α → β) {R : β → β → Prop} (hR : ∀ x y, x ≠ y → R (f x) (f y)) :
    (l.map f).Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun y hy ↦ ?_, ih hl.2⟩
    rw [List.mem_map] at hy
    rcases hy with ⟨x', hx', rfl⟩
    exact hR x x' (fun h ↦ hl.1 (h ▸ hx'))

private def phase1Spec (k : ℕ) (q : Fin k × Fin k) : TrominoPlacement (3 * k) :=
  ⟨3 * q.1.val, 3 * q.2.val, by omega, by omega⟩

private def phase2Spec (k : ℕ) (q : Fin k × Fin k) : TrominoPlacement (3 * k) :=
  ⟨3 * q.1.val + 1, 3 * q.2.val + 1, by omega, by omega⟩

private def phase3Rows (k : ℕ) : List (Fin (3 * k)) :=
  (List.finRange k).map fun b ↦ ⟨3 * b.val + 1, by omega⟩

private def phase4Spec (k : ℕ) (q : Fin k × Fin k) : TrominoPlacement (3 * k) :=
  ⟨3 * q.1.val, 3 * q.2.val + 1, by omega, by omega⟩

private def phase5Cols (k : ℕ) : List (Fin (3 * k)) :=
  (List.finRange k).flatMap fun a ↦
    [⟨3 * a.val, by omega⟩, ⟨3 * a.val + 1, by omega⟩]

private lemma fivePhaseMoves_eq_specs (k : ℕ) :
    fivePhaseMoves k =
      ((blockPairs k).map (phase1Spec k)).map TrominoPlacement.toMove ++
      ((blockPairs k).map (phase2Spec k)).map TrominoPlacement.toMove ++
      (phase3Rows k).map Move.clearRow ++
      ((blockPairs k).map (phase4Spec k)).map TrominoPlacement.toMove ++
      (phase5Cols k).map Move.clearCol := by
  simp only [fivePhaseMoves, blockPairs, phase1Spec, phase2Spec, phase3Rows, phase4Spec,
    phase5Cols, TrominoPlacement.toMove, List.map_flatMap, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil]

private lemma mem_phase1Spec_cells {k : ℕ} (q : Fin k × Fin k)
    (p : Fin (3 * k) × Fin (3 * k)) :
    p ∈ (phase1Spec k q).cells ↔
      (p.1.val = 3 * q.1.val ∧ p.2.val = 3 * q.2.val) ∨
      (p.1.val = 3 * q.1.val + 1 ∧ p.2.val = 3 * q.2.val) ∨
      (p.1.val = 3 * q.1.val ∧ p.2.val = 3 * q.2.val + 1) :=
  mem_trominoPlacement_cells (phase1Spec k q) p

private lemma phase1Spec_disjoint {k : ℕ} (q₁ q₂ : Fin k × Fin k) (hne : q₁ ≠ q₂) :
    Disjoint (phase1Spec k q₁).cells (phase1Spec k q₂).cells := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_phase1Spec_cells] at hp₁ hp₂
  apply hne
  ext <;> omega

private lemma exists_phase1Spec_iff {k : ℕ} (p : Fin (3 * k) × Fin (3 * k)) :
    (∃ q ∈ blockPairs k, p ∈ (phase1Spec k q).cells) ↔
      (p.1.val % 3 = 0 ∧ p.2.val % 3 = 0) ∨
      (p.1.val % 3 = 1 ∧ p.2.val % 3 = 0) ∨
      (p.1.val % 3 = 0 ∧ p.2.val % 3 = 1) := by
  constructor
  · rintro ⟨q, _, hq⟩
    rw [mem_phase1Spec_cells] at hq
    omega
  · intro hp
    refine ⟨(⟨p.1.val / 3, by omega⟩, ⟨p.2.val / 3, by omega⟩), mem_blockPairs _, ?_⟩
    rw [mem_phase1Spec_cells]
    dsimp only
    omega

private lemma mem_phase2Spec_cells {k : ℕ} (q : Fin k × Fin k)
    (p : Fin (3 * k) × Fin (3 * k)) :
    p ∈ (phase2Spec k q).cells ↔
      (p.1.val = 3 * q.1.val + 1 ∧ p.2.val = 3 * q.2.val + 1) ∨
      (p.1.val = 3 * q.1.val + 2 ∧ p.2.val = 3 * q.2.val + 1) ∨
      (p.1.val = 3 * q.1.val + 1 ∧ p.2.val = 3 * q.2.val + 2) :=
  mem_trominoPlacement_cells (phase2Spec k q) p

private lemma phase2Spec_disjoint {k : ℕ} (q₁ q₂ : Fin k × Fin k) (hne : q₁ ≠ q₂) :
    Disjoint (phase2Spec k q₁).cells (phase2Spec k q₂).cells := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_phase2Spec_cells] at hp₁ hp₂
  apply hne
  ext <;> omega

private lemma exists_phase2Spec_iff {k : ℕ} (p : Fin (3 * k) × Fin (3 * k)) :
    (∃ q ∈ blockPairs k, p ∈ (phase2Spec k q).cells) ↔
      (p.1.val % 3 = 1 ∧ p.2.val % 3 = 1) ∨
      (p.1.val % 3 = 2 ∧ p.2.val % 3 = 1) ∨
      (p.1.val % 3 = 1 ∧ p.2.val % 3 = 2) := by
  constructor
  · rintro ⟨q, _, hq⟩
    rw [mem_phase2Spec_cells] at hq
    omega
  · intro hp
    refine ⟨(⟨p.1.val / 3, by omega⟩, ⟨p.2.val / 3, by omega⟩), mem_blockPairs _, ?_⟩
    rw [mem_phase2Spec_cells]
    dsimp only
    omega

private lemma phase3Rows_nodup (k : ℕ) : (phase3Rows k).Nodup := by
  refine (List.nodup_finRange k).map fun b₁ b₂ h ↦ ?_
  rw [Fin.ext_iff] at h ⊢
  dsimp only at h
  omega

private lemma mem_phase3Rows_iff {k : ℕ} (j : Fin (3 * k)) :
    j ∈ phase3Rows k ↔ j.val % 3 = 1 := by
  simp only [phase3Rows, List.mem_map, List.mem_finRange, Fin.ext_iff, true_and]
  constructor
  · rintro ⟨b, hb⟩
    omega
  · intro hj
    exact ⟨⟨j.val / 3, by omega⟩, by dsimp only; omega⟩

private lemma mem_phase4Spec_cells {k : ℕ} (q : Fin k × Fin k)
    (p : Fin (3 * k) × Fin (3 * k)) :
    p ∈ (phase4Spec k q).cells ↔
      (p.1.val = 3 * q.1.val ∧ p.2.val = 3 * q.2.val + 1) ∨
      (p.1.val = 3 * q.1.val + 1 ∧ p.2.val = 3 * q.2.val + 1) ∨
      (p.1.val = 3 * q.1.val ∧ p.2.val = 3 * q.2.val + 2) :=
  mem_trominoPlacement_cells (phase4Spec k q) p

private lemma phase4Spec_disjoint {k : ℕ} (q₁ q₂ : Fin k × Fin k) (hne : q₁ ≠ q₂) :
    Disjoint (phase4Spec k q₁).cells (phase4Spec k q₂).cells := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_phase4Spec_cells] at hp₁ hp₂
  apply hne
  ext <;> omega

private lemma exists_phase4Spec_iff {k : ℕ} (p : Fin (3 * k) × Fin (3 * k)) :
    (∃ q ∈ blockPairs k, p ∈ (phase4Spec k q).cells) ↔
      (p.1.val % 3 = 0 ∧ p.2.val % 3 = 1) ∨
      (p.1.val % 3 = 1 ∧ p.2.val % 3 = 1) ∨
      (p.1.val % 3 = 0 ∧ p.2.val % 3 = 2) := by
  constructor
  · rintro ⟨q, _, hq⟩
    rw [mem_phase4Spec_cells] at hq
    omega
  · intro hp
    refine ⟨(⟨p.1.val / 3, by omega⟩, ⟨p.2.val / 3, by omega⟩), mem_blockPairs _, ?_⟩
    rw [mem_phase4Spec_cells]
    dsimp only
    omega

private lemma phase5Cols_nodup (k : ℕ) : (phase5Cols k).Nodup := by
  rw [phase5Cols, List.nodup_flatMap]
  refine ⟨fun a _ ↦ ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_singleton, Fin.ext_iff, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true]
    omega
  · refine (List.nodup_finRange k).pairwise_of_forall_ne fun a₁ _ a₂ _ hne ↦ ?_
    intro i hi₁ hi₂
    simp only [List.mem_cons, Fin.ext_iff, List.not_mem_nil, or_false] at hi₁ hi₂
    apply hne
    ext
    omega

private lemma mem_phase5Cols_iff {k : ℕ} (i : Fin (3 * k)) :
    i ∈ phase5Cols k ↔ i.val % 3 = 0 ∨ i.val % 3 = 1 := by
  simp only [phase5Cols, List.mem_flatMap, List.mem_finRange, List.mem_cons,
    Fin.ext_iff, List.not_mem_nil, or_false, true_and]
  constructor
  · rintro ⟨a, ha⟩
    omega
  · intro hi
    exact ⟨⟨i.val / 3, by omega⟩, by dsimp only; omega⟩

/-- Executing `fivePhaseMoves k` on an initially empty `(3 * k) × (3 * k)` board is legal at
every step and returns to the empty board. -/
theorem fivePhaseMoves_reachable (k : ℕ) :
    ReachableFrom (3 * k) ∅ (fivePhaseMoves k) ∅ := by
  have hpw₁ : ((blockPairs k).map (phase1Spec k)).Pairwise
      (fun t₁ t₂ ↦ Disjoint t₁.cells t₂.cells) :=
    pairwise_map_of_nodup (blockPairs_nodup k) (phase1Spec k) phase1Spec_disjoint
  rcases reachableFrom_placeTrominoList ∅ ((blockPairs k).map (phase1Spec k))
      (fun t _ ↦ Finset.disjoint_empty_right _) hpw₁ with ⟨B₁, hreach₁, hmem₁⟩
  have hB₁ : ∀ p : Fin (3 * k) × Fin (3 * k), p ∈ B₁ ↔
      (p.1.val % 3 = 0 ∧ p.2.val % 3 = 0) ∨
      (p.1.val % 3 = 1 ∧ p.2.val % 3 = 0) ∨
      (p.1.val % 3 = 0 ∧ p.2.val % 3 = 1) := by
    intro p
    rw [hmem₁]
    simp only [Finset.notMem_empty, List.mem_map, exists_exists_and_eq_and, false_or]
    exact exists_phase1Spec_iff p
  have hdisj₂ : ∀ t ∈ (blockPairs k).map (phase2Spec k), Disjoint t.cells B₁ := by
    rintro t ht
    rw [List.mem_map] at ht
    rcases ht with ⟨q, _, rfl⟩
    rw [Finset.disjoint_left]
    intro p hp₂ hp₁
    rw [mem_phase2Spec_cells] at hp₂
    rw [hB₁] at hp₁
    omega
  have hpw₂ : ((blockPairs k).map (phase2Spec k)).Pairwise
      (fun t₁ t₂ ↦ Disjoint t₁.cells t₂.cells) :=
    pairwise_map_of_nodup (blockPairs_nodup k) (phase2Spec k) phase2Spec_disjoint
  rcases reachableFrom_placeTrominoList B₁ ((blockPairs k).map (phase2Spec k))
      hdisj₂ hpw₂ with ⟨B₂, hreach₂, hmem₂⟩
  have hB₂ : ∀ p : Fin (3 * k) × Fin (3 * k), p ∈ B₂ ↔
      (p.1.val % 3 = 0 ∧ p.2.val % 3 = 0) ∨
      (p.1.val % 3 = 1 ∧ p.2.val % 3 = 0) ∨
      (p.1.val % 3 = 0 ∧ p.2.val % 3 = 1) ∨
      (p.1.val % 3 = 1 ∧ p.2.val % 3 = 1) ∨
      (p.1.val % 3 = 2 ∧ p.2.val % 3 = 1) ∨
      (p.1.val % 3 = 1 ∧ p.2.val % 3 = 2) := by
    intro p
    rw [hmem₂, hB₁]
    simp only [List.mem_map, exists_exists_and_eq_and, exists_phase2Spec_iff, or_assoc]
  have hsub₃ : ∀ j ∈ phase3Rows k, rowCells (3 * k) j ⊆ B₂ := by
    intro j hj p hp
    rw [mem_phase3Rows_iff] at hj
    rw [mem_rowCells] at hp
    rw [hB₂]
    omega
  rcases reachableFrom_clearRowList B₂ (phase3Rows k) (phase3Rows_nodup k) hsub₃ with
    ⟨B₃, hreach₃, hmem₃⟩
  have hB₃ : ∀ p : Fin (3 * k) × Fin (3 * k), p ∈ B₃ ↔
      (p.1.val % 3 = 0 ∧ p.2.val % 3 = 0) ∨
      (p.1.val % 3 = 1 ∧ p.2.val % 3 = 0) ∨
      (p.1.val % 3 = 1 ∧ p.2.val % 3 = 2) := by
    intro p
    rw [hmem₃, hB₂, mem_phase3Rows_iff]
    omega
  have hdisj₄ : ∀ t ∈ (blockPairs k).map (phase4Spec k), Disjoint t.cells B₃ := by
    rintro t ht
    rw [List.mem_map] at ht
    rcases ht with ⟨q, _, rfl⟩
    rw [Finset.disjoint_left]
    intro p hp₄ hp₃
    rw [mem_phase4Spec_cells] at hp₄
    rw [hB₃] at hp₃
    omega
  have hpw₄ : ((blockPairs k).map (phase4Spec k)).Pairwise
      (fun t₁ t₂ ↦ Disjoint t₁.cells t₂.cells) :=
    pairwise_map_of_nodup (blockPairs_nodup k) (phase4Spec k) phase4Spec_disjoint
  rcases reachableFrom_placeTrominoList B₃ ((blockPairs k).map (phase4Spec k))
      hdisj₄ hpw₄ with ⟨B₄, hreach₄, hmem₄⟩
  have hB₄ : ∀ p : Fin (3 * k) × Fin (3 * k), p ∈ B₄ ↔
      p.1.val % 3 = 0 ∨ p.1.val % 3 = 1 := by
    intro p
    rw [hmem₄, hB₃]
    simp only [List.mem_map, exists_exists_and_eq_and, exists_phase4Spec_iff]
    omega
  have hsub₅ : ∀ i ∈ phase5Cols k, colCells (3 * k) i ⊆ B₄ := by
    intro i hi p hp
    rw [mem_phase5Cols_iff] at hi
    rw [mem_colCells] at hp
    rw [hB₄]
    omega
  rcases reachableFrom_clearColList B₄ (phase5Cols k) (phase5Cols_nodup k) hsub₅ with
    ⟨B₅, hreach₅, hmem₅⟩
  have hB₅ : B₅ = ∅ := by
    ext p
    rw [hmem₅, hB₄, mem_phase5Cols_iff]
    simp only [Finset.notMem_empty, iff_false]
    omega
  subst hB₅
  rw [fivePhaseMoves_eq_specs]
  exact reachableFrom_trans (3 * k)
    (reachableFrom_trans (3 * k)
      (reachableFrom_trans (3 * k)
        (reachableFrom_trans (3 * k) hreach₁ hreach₂) hreach₃) hreach₄) hreach₅

/-- For every `n ≥ 2` divisible by `3`, the empty `n × n` board can return to the empty board
after a nonzero number of legal moves. -/
theorem achievableEmpty_of_three_dvd {n : ℕ} (hn : 2 ≤ n) (hdvd : 3 ∣ n) :
    AchievableEmpty n := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : 0 < k := by omega
  refine (achievableEmpty_def (3 * k)).mpr ⟨fivePhaseMoves k, ?_, fivePhaseMoves_reachable k⟩
  rw [fivePhaseMoves_length]
  omega

end BlockDecomposition

end Papers.arxiv_2406_15460
