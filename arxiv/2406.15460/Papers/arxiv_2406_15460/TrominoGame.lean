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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Ring

/-!
# Board, Moves, and Bivariate Polynomial Invariant for 2021 USAMO Problem 3

This module formalizes the board geometry, legal stone-placement and line-clearing moves, move
sequences, and bivariate polynomial invariant for 2021 USAMO Problem 3 (created by Shaunak Kishore
and Alex Zhai), as presented in Béla Bajnok's expository article *Engaging Students Through Math
Competitions* (`arXiv:2406.15460v1`).

## Mathematical Overview

On an $n \times n$ grid `Fin n × Fin n`, cells `(i, j)` are indexed by column `i : Fin n` and row
`j : Fin n`:
- An L-shaped tromino with lower-left corner `(i, j)` (`i + 1 < n`, `j + 1 < n`) occupies the
  three cells `(i, j)`, `(i + 1, j)`, and `(i, j + 1)`.
- Starting from the empty board `∅`, each move either places stones on an unoccupied L-shaped
  tromino or clears all stones from a full column or full row.
- Assigning weight $x^i y^j$ to cell `(i, j)` in `MvPolynomial (Fin 2) R` (with $x = X_0$ and
  $y = X_1$) yields the board polynomial `boardPoly R n B`. Along any legal move sequence from
  `B₀` to `B`, `boardPoly R n B` changes by adding $x^i y^j (1 + x + y)$ for each tromino placed
  at `(i, j)` and subtracting $x^i \sum_{j=0}^{n-1} y^j$ or $y^j \sum_{i=0}^{n-1} x^i$ for each
  column or row cleared. In particular, any legal sequence starting and ending at the empty board
  satisfies `trominoPoly R n moves = colClearPoly R n moves + rowClearPoly R n moves`.

## Main declarations

- **Board regions**: `trominoCells`, `mem_trominoCells`, `trominoCells_card`, `colCells`,
  `mem_colCells`, `colCells_card`, `rowCells`, `mem_rowCells`, `rowCells_card`.
- **Moves and reachability**: `Move`, `Move.isLegal`, `Move.apply`, `ReachableFrom`,
  `reachableFrom_nil`, `reachableFrom_cons`, `reachableFrom_append`, `reachableFrom_trans`,
  `AchievableEmpty`.
- **Bivariate polynomial invariant and move counts**: `boardPoly`, `trominoCount`,
  `colClearCount`, `rowClearCount`, `trominoPoly`, `colClearPoly`, `rowClearPoly`,
  `boardPoly_reachable`, `trominoPoly_eq_clearPolys_of_empty`,
  `exists_trominoCount_pos_of_nonempty`.

## Source correspondence

- `main.tex`:
  - Lines 87–104 and Figure 2 (`fig-mo3-prob.pdf`): problem statement, L-shaped tromino
    `trominoCells`, column/row clearing moves `Move`, legality `Move.isLegal`, reachability
    `ReachableFrom`, and emptiness reachability `AchievableEmpty`.
  - Lines 231–295 and Figure 4: monomial cell labeling $x^i y^j$ (`boardPoly`), move-count
    polynomials $T(x,y)$, $C(x,y)$, $R(x,y)$ (`trominoPoly`, `colClearPoly`, `rowClearPoly`),
    and the zero-sum polynomial relation `trominoPoly_eq_clearPolys_of_empty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_15460

section BoardRegions

/-- The three cells of an L-shaped tromino with lower-left corner `(i, j)` on an `n × n` board:
`(i, j)`, `(i + 1, j)`, and `(i, j + 1)`. -/
def trominoCells (n i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    Finset (Fin n × Fin n) :=
  {(⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩),
   (⟨i + 1, hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩),
   (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j + 1, hj⟩)}

/-- A cell `p` belongs to `trominoCells n i j hi hj` iff its coordinates are `(i, j)`,
`(i + 1, j)`, or `(i, j + 1)`. -/
@[simp]
theorem mem_trominoCells {n i j : ℕ} {hi : i + 1 < n} {hj : j + 1 < n}
    {p : Fin n × Fin n} :
    p ∈ trominoCells n i j hi hj ↔
      (p.1.val = i ∧ p.2.val = j) ∨
      (p.1.val = i + 1 ∧ p.2.val = j) ∨
      (p.1.val = i ∧ p.2.val = j + 1) := by
  rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  simp [trominoCells, Fin.ext_iff]

/-- Every L-shaped tromino on an `n × n` board contains exactly `3` cells. -/
@[simp]
theorem trominoCells_card (n i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    (trominoCells n i j hi hj).card = 3 := by
  have hc₂₃ :
      (⟨i + 1, hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) ∉
        ({(⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j + 1, hj⟩)} : Finset (Fin n × Fin n)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    omega
  have hc₁₂₃ :
      (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) ∉
        insert (⟨i + 1, hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩)
          ({(⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j + 1, hj⟩)} : Finset (Fin n × Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    omega
  unfold trominoCells
  rw [Finset.card_insert_of_notMem hc₁₂₃, Finset.card_insert_of_notMem hc₂₃,
    Finset.card_singleton]

/-- The set of all `n` cells in column `i` of an `n × n` board. -/
def colCells (n : ℕ) (i : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ p.1 = i)

/-- The set of all `n` cells in row `j` of an `n × n` board. -/
def rowCells (n : ℕ) (j : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ p.2 = j)

/-- A cell `p` lies in `colCells n i` iff its first coordinate is `i`. -/
@[simp]
theorem mem_colCells {n : ℕ} {i : Fin n} {p : Fin n × Fin n} :
    p ∈ colCells n i ↔ p.1 = i := by
  simp [colCells]

/-- A cell `p` lies in `rowCells n j` iff its second coordinate is `j`. -/
@[simp]
theorem mem_rowCells {n : ℕ} {j : Fin n} {p : Fin n × Fin n} :
    p ∈ rowCells n j ↔ p.2 = j := by
  simp [rowCells]

private def colEmbed (n : ℕ) (i : Fin n) : Fin n ↪ Fin n × Fin n where
  toFun j := (i, j)
  inj' _ _ h := (Prod.mk.inj h).2

@[simp]
private lemma colEmbed_apply (n : ℕ) (i j : Fin n) :
    colEmbed n i j = (i, j) :=
  rfl

private def rowEmbed (n : ℕ) (j : Fin n) : Fin n ↪ Fin n × Fin n where
  toFun i := (i, j)
  inj' _ _ h := (Prod.mk.inj h).1

@[simp]
private lemma rowEmbed_apply (n : ℕ) (j i : Fin n) :
    rowEmbed n j i = (i, j) :=
  rfl

private lemma colCells_eq_map (n : ℕ) (i : Fin n) :
    colCells n i = Finset.univ.map (colEmbed n i) := by
  ext ⟨a, b⟩
  simp [Prod.ext_iff, eq_comm]

private lemma rowCells_eq_map (n : ℕ) (j : Fin n) :
    rowCells n j = Finset.univ.map (rowEmbed n j) := by
  ext ⟨a, b⟩
  simp [Prod.ext_iff, eq_comm]

/-- Each column `colCells n i` on an `n × n` board contains `n` cells. -/
@[simp]
theorem colCells_card (n : ℕ) (i : Fin n) :
    (colCells n i).card = n := by
  rw [colCells_eq_map, Finset.card_map, Finset.card_fin]

/-- Each row `rowCells n j` on an `n × n` board contains `n` cells. -/
@[simp]
theorem rowCells_card (n : ℕ) (j : Fin n) :
    (rowCells n j).card = n := by
  rw [rowCells_eq_map, Finset.card_map, Finset.card_fin]

end BoardRegions

section MovesAndReachability

/-- A single move on an `n × n` board: placing an L-shaped tromino with lower-left corner `(i, j)`,
clearing a full column `i`, or clearing a full row `j`. -/
inductive Move (n : ℕ) : Type
  /-- Place stones on the three cells of the L-shaped tromino at `(i, j)`. -/
  | placeTromino (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) : Move n
  /-- Remove all stones from column `i`. -/
  | clearCol (i : Fin n) : Move n
  /-- Remove all stones from row `j`. -/
  | clearRow (j : Fin n) : Move n
  deriving DecidableEq

/-- Legality predicate for a move `m` on an occupied cell set `B`: a tromino placement requires
all three tromino cells to be unoccupied, while clearing a column or row requires all of its cells
to be occupied. -/
def Move.isLegal {n : ℕ} (B : Finset (Fin n × Fin n)) : Move n → Prop
  | .placeTromino i j hi hj => Disjoint (trominoCells n i j hi hj) B
  | .clearCol i => colCells n i ⊆ B
  | .clearRow j => rowCells n j ⊆ B

/-- Legality of placing a tromino at `(i, j)` on board `B`. -/
@[simp]
theorem Move.isLegal_placeTromino {n : ℕ} (B : Finset (Fin n × Fin n))
    (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    (Move.placeTromino i j hi hj).isLegal B ↔ Disjoint (trominoCells n i j hi hj) B :=
  Iff.rfl

/-- Legality of clearing column `i` on board `B`. -/
@[simp]
theorem Move.isLegal_clearCol {n : ℕ} (B : Finset (Fin n × Fin n)) (i : Fin n) :
    (Move.clearCol i).isLegal B ↔ colCells n i ⊆ B :=
  Iff.rfl

/-- Legality of clearing row `j` on board `B`. -/
@[simp]
theorem Move.isLegal_clearRow {n : ℕ} (B : Finset (Fin n × Fin n)) (j : Fin n) :
    (Move.clearRow j).isLegal B ↔ rowCells n j ⊆ B :=
  Iff.rfl

/-- Transition function updating the occupied cell set `B` after performing move `m`. -/
def Move.apply {n : ℕ} (B : Finset (Fin n × Fin n)) : Move n → Finset (Fin n × Fin n)
  | .placeTromino i j hi hj => B ∪ trominoCells n i j hi hj
  | .clearCol i => B \ colCells n i
  | .clearRow j => B \ rowCells n j

/-- Applying a tromino placement adds its three cells to `B`. -/
@[simp]
theorem Move.apply_placeTromino {n : ℕ} (B : Finset (Fin n × Fin n))
    (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    (Move.placeTromino i j hi hj).apply B = B ∪ trominoCells n i j hi hj :=
  rfl

/-- Applying a column clear removes `colCells n i` from `B`. -/
@[simp]
theorem Move.apply_clearCol {n : ℕ} (B : Finset (Fin n × Fin n)) (i : Fin n) :
    (Move.clearCol i).apply B = B \ colCells n i :=
  rfl

/-- Applying a row clear removes `rowCells n j` from `B`. -/
@[simp]
theorem Move.apply_clearRow {n : ℕ} (B : Finset (Fin n × Fin n)) (j : Fin n) :
    (Move.clearRow j).apply B = B \ rowCells n j :=
  rfl

/-- `ReachableFrom n B moves B'` asserts that every move in `moves` is legal when executed
sequentially starting from board `B`, and the resulting board is `B'`. -/
def ReachableFrom (n : ℕ) :
    Finset (Fin n × Fin n) → List (Move n) → Finset (Fin n × Fin n) → Prop
  | B, [], B' => B = B'
  | B, m :: ms, B' => m.isLegal B ∧ ReachableFrom n (m.apply B) ms B'

/-- The empty move list reaches `B'` from `B` iff `B = B'`. -/
@[simp]
theorem reachableFrom_nil (n : ℕ) (B B' : Finset (Fin n × Fin n)) :
    ReachableFrom n B [] B' ↔ B = B' :=
  Iff.rfl

/-- A nonempty move list `m :: ms` reaches `B'` from `B` iff `m` is legal on `B` and `ms` reaches
`B'` from `m.apply B`. -/
@[simp]
theorem reachableFrom_cons (n : ℕ) (B : Finset (Fin n × Fin n)) (m : Move n)
    (ms : List (Move n)) (B' : Finset (Fin n × Fin n)) :
    ReachableFrom n B (m :: ms) B' ↔
      m.isLegal B ∧ ReachableFrom n (m.apply B) ms B' :=
  Iff.rfl

/-- A single-element move list `[m]` reaches `B'` from `B` iff `m` is legal on `B` and produces
`B'`. -/
theorem reachableFrom_singleton (n : ℕ) (B B' : Finset (Fin n × Fin n)) (m : Move n) :
    ReachableFrom n B [m] B' ↔ m.isLegal B ∧ m.apply B = B' := by
  simp

/-- Reachability along a concatenated move list `ms₁ ++ ms₂` decomposes through an intermediate
board configuration `B₂`. -/
theorem reachableFrom_append (n : ℕ) (B₁ B₃ : Finset (Fin n × Fin n))
    (ms₁ ms₂ : List (Move n)) :
    ReachableFrom n B₁ (ms₁ ++ ms₂) B₃ ↔
      ∃ B₂, ReachableFrom n B₁ ms₁ B₂ ∧ ReachableFrom n B₂ ms₂ B₃ := by
  induction ms₁ generalizing B₁ with
  | nil => simp
  | cons m ms ih =>
    simp only [List.cons_append, reachableFrom_cons, ih]
    exact ⟨fun ⟨hm, B₂, h₁, h₂⟩ ↦ ⟨B₂, ⟨hm, h₁⟩, h₂⟩,
      fun ⟨B₂, ⟨hm, h₁⟩, h₂⟩ ↦ ⟨hm, B₂, h₁, h₂⟩⟩

/-- Transitivity of sequential reachability under list concatenation. -/
theorem reachableFrom_trans (n : ℕ) {B₁ B₂ B₃ : Finset (Fin n × Fin n)}
    {ms₁ ms₂ : List (Move n)}
    (h₁ : ReachableFrom n B₁ ms₁ B₂) (h₂ : ReachableFrom n B₂ ms₂ B₃) :
    ReachableFrom n B₁ (ms₁ ++ ms₂) B₃ :=
  (reachableFrom_append n B₁ B₃ ms₁ ms₂).mpr ⟨B₂, h₁, h₂⟩

/-- `AchievableEmpty n` holds when the empty `n × n` board can return to the empty board after a
nonzero number of legal moves. -/
def AchievableEmpty (n : ℕ) : Prop :=
  ∃ moves : List (Move n), 0 < moves.length ∧ ReachableFrom n ∅ moves ∅

/-- Definitional unfolding of `AchievableEmpty`. -/
theorem achievableEmpty_def (n : ℕ) :
    AchievableEmpty n ↔
      ∃ moves : List (Move n), 0 < moves.length ∧ ReachableFrom n ∅ moves ∅ :=
  Iff.rfl

end MovesAndReachability

section PolynomialInvariant

/-- The bivariate board polynomial $\sum_{(i, j) \in B} X_0^i X_1^j$ associated to an occupied cell
set `B` over a commutative ring `R`. -/
noncomputable def boardPoly (R : Type*) [CommRing R] (n : ℕ) (B : Finset (Fin n × Fin n)) :
    MvPolynomial (Fin 2) R :=
  ∑ p ∈ B, MvPolynomial.X 0 ^ p.1.val * MvPolynomial.X 1 ^ p.2.val

/-- Definitional unfolding of `boardPoly`. -/
theorem boardPoly_def (R : Type*) [CommRing R] (n : ℕ) (B : Finset (Fin n × Fin n)) :
    boardPoly R n B = ∑ p ∈ B, MvPolynomial.X 0 ^ p.1.val * MvPolynomial.X 1 ^ p.2.val :=
  rfl

/-- The empty board has board polynomial `0`. -/
@[simp]
theorem boardPoly_empty (R : Type*) [CommRing R] (n : ℕ) :
    boardPoly R n ∅ = 0 := by
  simp [boardPoly]

/-- Board polynomials are additive on disjoint unions of occupied cell sets. -/
theorem boardPoly_union_of_disjoint (R : Type*) [CommRing R] {n : ℕ}
    {B₁ B₂ : Finset (Fin n × Fin n)} (h : Disjoint B₁ B₂) :
    boardPoly R n (B₁ ∪ B₂) = boardPoly R n B₁ + boardPoly R n B₂ := by
  simp [boardPoly, Finset.sum_union h]

/-- Removing a subset `B₂ ⊆ B₁` subtracts `boardPoly R n B₂` from `boardPoly R n B₁`. -/
theorem boardPoly_sdiff_of_subset (R : Type*) [CommRing R] {n : ℕ}
    {B₁ B₂ : Finset (Fin n × Fin n)} (h : B₂ ⊆ B₁) :
    boardPoly R n (B₁ \ B₂) = boardPoly R n B₁ - boardPoly R n B₂ := by
  simp [boardPoly, Finset.sum_sdiff_eq_sub h]

/-- The board polynomial of an L-shaped tromino at `(i, j)` is $X_0^i X_1^j (1 + X_0 + X_1)$. -/
theorem boardPoly_trominoCells (R : Type*) [CommRing R] (n i j : ℕ)
    (hi : i + 1 < n) (hj : j + 1 < n) :
    boardPoly R n (trominoCells n i j hi hj) =
      MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j *
        (1 + MvPolynomial.X 0 + MvPolynomial.X 1) := by
  have hc₂₃ :
      (⟨i + 1, hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) ∉
        ({(⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j + 1, hj⟩)} : Finset (Fin n × Fin n)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    omega
  have hc₁₂₃ :
      (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) ∉
        insert (⟨i + 1, hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩)
          ({(⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j + 1, hj⟩)} : Finset (Fin n × Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    omega
  unfold boardPoly trominoCells
  rw [Finset.sum_insert hc₁₂₃, Finset.sum_insert hc₂₃, Finset.sum_singleton]
  ring

/-- The board polynomial of column `i` is $X_0^i \sum_{j : \mathrm{Fin}\, n} X_1^j$. -/
theorem boardPoly_colCells (R : Type*) [CommRing R] (n : ℕ) (i : Fin n) :
    boardPoly R n (colCells n i) =
      MvPolynomial.X 0 ^ i.val * ∑ j : Fin n, MvPolynomial.X 1 ^ j.val := by
  rw [boardPoly, colCells_eq_map, Finset.sum_map, Finset.mul_sum]
  rfl

/-- The board polynomial of row `j` is $X_1^j \sum_{i : \mathrm{Fin}\, n} X_0^i$. -/
theorem boardPoly_rowCells (R : Type*) [CommRing R] (n : ℕ) (j : Fin n) :
    boardPoly R n (rowCells n j) =
      MvPolynomial.X 1 ^ j.val * ∑ i : Fin n, MvPolynomial.X 0 ^ i.val := by
  rw [boardPoly, rowCells_eq_map, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Number of times a tromino with lower-left corner `(i, j)` is placed in `moves`. -/
def trominoCount {n : ℕ} : List (Move n) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | .placeTromino i' j' _ _ :: ms, i, j =>
    (if i' = i ∧ j' = j then 1 else 0) + trominoCount ms i j
  | _ :: ms, i, j => trominoCount ms i j

/-- No trominoes are placed in the empty move list. -/
@[simp]
theorem trominoCount_nil {n : ℕ} (i j : ℕ) :
    trominoCount ([] : List (Move n)) i j = 0 :=
  rfl

/-- Unfolding `trominoCount` across a `Move.placeTromino` step. -/
@[simp]
theorem trominoCount_cons_placeTromino {n : ℕ} (i' j' : ℕ)
    (hi : i' + 1 < n) (hj : j' + 1 < n) (ms : List (Move n)) (i j : ℕ) :
    trominoCount (Move.placeTromino i' j' hi hj :: ms) i j =
      (if i' = i ∧ j' = j then 1 else 0) + trominoCount ms i j :=
  rfl

/-- Unfolding `trominoCount` across a `Move.clearCol` step. -/
@[simp]
theorem trominoCount_cons_clearCol {n : ℕ} (k : Fin n) (ms : List (Move n)) (i j : ℕ) :
    trominoCount (Move.clearCol k :: ms) i j = trominoCount ms i j :=
  rfl

/-- Unfolding `trominoCount` across a `Move.clearRow` step. -/
@[simp]
theorem trominoCount_cons_clearRow {n : ℕ} (k : Fin n) (ms : List (Move n)) (i j : ℕ) :
    trominoCount (Move.clearRow k :: ms) i j = trominoCount ms i j :=
  rfl

/-- Number of times column `i` is cleared in `moves`. -/
def colClearCount {n : ℕ} : List (Move n) → Fin n → ℕ
  | [], _ => 0
  | .clearCol i' :: ms, i => (if i' = i then 1 else 0) + colClearCount ms i
  | _ :: ms, i => colClearCount ms i

/-- No columns are cleared in the empty move list. -/
@[simp]
theorem colClearCount_nil {n : ℕ} (i : Fin n) :
    colClearCount ([] : List (Move n)) i = 0 :=
  rfl

/-- Unfolding `colClearCount` across a `Move.placeTromino` step. -/
@[simp]
theorem colClearCount_cons_placeTromino {n : ℕ} (i' j' : ℕ)
    (hi : i' + 1 < n) (hj : j' + 1 < n) (ms : List (Move n)) (i : Fin n) :
    colClearCount (Move.placeTromino i' j' hi hj :: ms) i = colClearCount ms i :=
  rfl

/-- Unfolding `colClearCount` across a `Move.clearCol` step. -/
@[simp]
theorem colClearCount_cons_clearCol {n : ℕ} (i' : Fin n) (ms : List (Move n)) (i : Fin n) :
    colClearCount (Move.clearCol i' :: ms) i =
      (if i' = i then 1 else 0) + colClearCount ms i :=
  rfl

/-- Unfolding `colClearCount` across a `Move.clearRow` step. -/
@[simp]
theorem colClearCount_cons_clearRow {n : ℕ} (j' : Fin n) (ms : List (Move n)) (i : Fin n) :
    colClearCount (Move.clearRow j' :: ms) i = colClearCount ms i :=
  rfl

/-- Number of times row `j` is cleared in `moves`. -/
def rowClearCount {n : ℕ} : List (Move n) → Fin n → ℕ
  | [], _ => 0
  | .clearRow j' :: ms, j => (if j' = j then 1 else 0) + rowClearCount ms j
  | _ :: ms, j => rowClearCount ms j

/-- No rows are cleared in the empty move list. -/
@[simp]
theorem rowClearCount_nil {n : ℕ} (j : Fin n) :
    rowClearCount ([] : List (Move n)) j = 0 :=
  rfl

/-- Unfolding `rowClearCount` across a `Move.placeTromino` step. -/
@[simp]
theorem rowClearCount_cons_placeTromino {n : ℕ} (i' j' : ℕ)
    (hi : i' + 1 < n) (hj : j' + 1 < n) (ms : List (Move n)) (j : Fin n) :
    rowClearCount (Move.placeTromino i' j' hi hj :: ms) j = rowClearCount ms j :=
  rfl

/-- Unfolding `rowClearCount` across a `Move.clearCol` step. -/
@[simp]
theorem rowClearCount_cons_clearCol {n : ℕ} (i' : Fin n) (ms : List (Move n)) (j : Fin n) :
    rowClearCount (Move.clearCol i' :: ms) j = rowClearCount ms j :=
  rfl

/-- Unfolding `rowClearCount` across a `Move.clearRow` step. -/
@[simp]
theorem rowClearCount_cons_clearRow {n : ℕ} (j' : Fin n) (ms : List (Move n)) (j : Fin n) :
    rowClearCount (Move.clearRow j' :: ms) j =
      (if j' = j then 1 else 0) + rowClearCount ms j :=
  rfl

/-- Aggregate polynomial $\sum_{i, j} t_{i,j} X_0^i X_1^j (1 + X_0 + X_1)$ contributed by all
tromino placements in `moves`. -/
noncomputable def trominoPoly (R : Type*) [CommRing R] (n : ℕ) (moves : List (Move n)) :
    MvPolynomial (Fin 2) R :=
  ∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.range (n - 1),
    (trominoCount moves i j : MvPolynomial (Fin 2) R) *
      (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j *
        (1 + MvPolynomial.X 0 + MvPolynomial.X 1))

/-- Aggregate polynomial $\sum_i c_i X_0^i \sum_j X_1^j$ removed by column clears in `moves`. -/
noncomputable def colClearPoly (R : Type*) [CommRing R] (n : ℕ) (moves : List (Move n)) :
    MvPolynomial (Fin 2) R :=
  ∑ i : Fin n, (colClearCount moves i : MvPolynomial (Fin 2) R) *
    (MvPolynomial.X 0 ^ i.val * ∑ j : Fin n, MvPolynomial.X 1 ^ j.val)

/-- Aggregate polynomial $\sum_j r_j X_1^j \sum_i X_0^i$ removed by row clears in `moves`. -/
noncomputable def rowClearPoly (R : Type*) [CommRing R] (n : ℕ) (moves : List (Move n)) :
    MvPolynomial (Fin 2) R :=
  ∑ j : Fin n, (rowClearCount moves j : MvPolynomial (Fin 2) R) *
    (MvPolynomial.X 1 ^ j.val * ∑ i : Fin n, MvPolynomial.X 0 ^ i.val)

/-- Definitional unfolding of `trominoPoly`. -/
theorem trominoPoly_def (R : Type*) [CommRing R] (n : ℕ) (moves : List (Move n)) :
    trominoPoly R n moves =
      ∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.range (n - 1),
        (trominoCount moves i j : MvPolynomial (Fin 2) R) *
          (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j *
            (1 + MvPolynomial.X 0 + MvPolynomial.X 1)) :=
  rfl

/-- Definitional unfolding of `colClearPoly`. -/
theorem colClearPoly_def (R : Type*) [CommRing R] (n : ℕ) (moves : List (Move n)) :
    colClearPoly R n moves =
      ∑ i : Fin n, (colClearCount moves i : MvPolynomial (Fin 2) R) *
        (MvPolynomial.X 0 ^ i.val * ∑ j : Fin n, MvPolynomial.X 1 ^ j.val) :=
  rfl

/-- Definitional unfolding of `rowClearPoly`. -/
theorem rowClearPoly_def (R : Type*) [CommRing R] (n : ℕ) (moves : List (Move n)) :
    rowClearPoly R n moves =
      ∑ j : Fin n, (rowClearCount moves j : MvPolynomial (Fin 2) R) *
        (MvPolynomial.X 1 ^ j.val * ∑ i : Fin n, MvPolynomial.X 0 ^ i.val) :=
  rfl

/-- The tromino polynomial factors out the common tromino factor $1 + X_0 + X_1$. -/
theorem trominoPoly_eq_mul (R : Type*) [CommRing R] (n : ℕ) (moves : List (Move n)) :
    trominoPoly R n moves =
      (∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.range (n - 1),
        (trominoCount moves i j : MvPolynomial (Fin 2) R) *
          (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)) *
        (1 + MvPolynomial.X 0 + MvPolynomial.X 1) := by
  unfold trominoPoly
  simp_rw [Finset.sum_mul, mul_assoc]

/-- The column-clear polynomial factors into the column-count sum and the full-column sum. -/
theorem colClearPoly_eq_mul (R : Type*) [CommRing R] (n : ℕ) (moves : List (Move n)) :
    colClearPoly R n moves =
      (∑ i : Fin n, (colClearCount moves i : MvPolynomial (Fin 2) R) *
        MvPolynomial.X 0 ^ i.val) *
        (∑ j : Fin n, MvPolynomial.X 1 ^ j.val) := by
  unfold colClearPoly
  simp_rw [Finset.sum_mul, mul_assoc]

/-- The row-clear polynomial factors into the row-count sum and the full-row sum. -/
theorem rowClearPoly_eq_mul (R : Type*) [CommRing R] (n : ℕ) (moves : List (Move n)) :
    rowClearPoly R n moves =
      (∑ j : Fin n, (rowClearCount moves j : MvPolynomial (Fin 2) R) *
        MvPolynomial.X 1 ^ j.val) *
        (∑ i : Fin n, MvPolynomial.X 0 ^ i.val) := by
  unfold rowClearPoly
  simp_rw [Finset.sum_mul, mul_assoc]

@[simp]
private lemma trominoPoly_nil (R : Type*) [CommRing R] (n : ℕ) :
    trominoPoly R n [] = 0 := by
  simp [trominoPoly]

@[simp]
private lemma colClearPoly_nil (R : Type*) [CommRing R] (n : ℕ) :
    colClearPoly R n [] = 0 := by
  simp [colClearPoly]

@[simp]
private lemma rowClearPoly_nil (R : Type*) [CommRing R] (n : ℕ) :
    rowClearPoly R n [] = 0 := by
  simp [rowClearPoly]

private lemma trominoPoly_cons_placeTromino (R : Type*) [CommRing R] {n : ℕ}
    (i₀ j₀ : ℕ) (hi : i₀ + 1 < n) (hj : j₀ + 1 < n) (ms : List (Move n)) :
    trominoPoly R n (Move.placeTromino i₀ j₀ hi hj :: ms) =
      boardPoly R n (trominoCells n i₀ j₀ hi hj) + trominoPoly R n ms := by
  have hi₀ : i₀ ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
  have hj₀ : j₀ ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
  let term : ℕ → ℕ → MvPolynomial (Fin 2) R := fun i j ↦
    MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j *
      (1 + MvPolynomial.X 0 + MvPolynomial.X 1)
  have hite : ∀ i j : ℕ,
      ((if i₀ = i ∧ j₀ = j then 1 else 0 : ℕ) : MvPolynomial (Fin 2) R) * term i j =
        if i = i₀ then (if j = j₀ then term i j else 0) else 0 := by
    intro i j
    by_cases hi' : i₀ = i <;> by_cases hj' : j₀ = j <;> simp [hi', hj', eq_comm]
  have hsplit :
      (∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.range (n - 1),
        (trominoCount (Move.placeTromino i₀ j₀ hi hj :: ms) i j : MvPolynomial (Fin 2) R) *
          term i j) =
      (∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.range (n - 1),
        if i = i₀ then (if j = j₀ then term i j else 0) else 0) +
      (∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.range (n - 1),
        (trominoCount ms i j : MvPolynomial (Fin 2) R) * term i j) := by
    simp only [trominoCount_cons_placeTromino, Nat.cast_add, add_mul, Finset.sum_add_distrib,
      hite]
  have hinner : ∀ i : ℕ,
      (∑ j ∈ Finset.range (n - 1),
        if i = i₀ then (if j = j₀ then term i j else 0) else 0) =
      if i = i₀ then term i j₀ else 0 := by
    intro i
    by_cases hi' : i = i₀
    · simp [hi', hj₀]
    · simp [hi']
  change _ = boardPoly R n (trominoCells n i₀ j₀ hi hj) + trominoPoly R n ms
  rw [trominoPoly, hsplit, boardPoly_trominoCells]
  congr 1
  simp_rw [hinner]
  simp [hi₀, term]

private lemma colClearPoly_cons_placeTromino (R : Type*) [CommRing R] {n : ℕ}
    (i₀ j₀ : ℕ) (hi : i₀ + 1 < n) (hj : j₀ + 1 < n) (ms : List (Move n)) :
    colClearPoly R n (Move.placeTromino i₀ j₀ hi hj :: ms) = colClearPoly R n ms := by
  simp [colClearPoly]

private lemma rowClearPoly_cons_placeTromino (R : Type*) [CommRing R] {n : ℕ}
    (i₀ j₀ : ℕ) (hi : i₀ + 1 < n) (hj : j₀ + 1 < n) (ms : List (Move n)) :
    rowClearPoly R n (Move.placeTromino i₀ j₀ hi hj :: ms) = rowClearPoly R n ms := by
  simp [rowClearPoly]

private lemma trominoPoly_cons_clearCol (R : Type*) [CommRing R] {n : ℕ}
    (i₀ : Fin n) (ms : List (Move n)) :
    trominoPoly R n (Move.clearCol i₀ :: ms) = trominoPoly R n ms := by
  simp [trominoPoly]

private lemma colClearPoly_cons_clearCol (R : Type*) [CommRing R] {n : ℕ}
    (i₀ : Fin n) (ms : List (Move n)) :
    colClearPoly R n (Move.clearCol i₀ :: ms) =
      boardPoly R n (colCells n i₀) + colClearPoly R n ms := by
  let colSum : Fin n → MvPolynomial (Fin 2) R := fun i ↦
    MvPolynomial.X 0 ^ i.val * ∑ j : Fin n, MvPolynomial.X 1 ^ j.val
  have hsplit :
      (∑ i : Fin n,
        (colClearCount (Move.clearCol i₀ :: ms) i : MvPolynomial (Fin 2) R) * colSum i) =
      (∑ i : Fin n, if i₀ = i then colSum i else 0) +
      (∑ i : Fin n, (colClearCount ms i : MvPolynomial (Fin 2) R) * colSum i) := by
    simp only [colClearCount_cons_clearCol, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  change _ = boardPoly R n (colCells n i₀) + colClearPoly R n ms
  rw [colClearPoly, hsplit, boardPoly_colCells]
  congr 1
  simp [colSum]

private lemma rowClearPoly_cons_clearCol (R : Type*) [CommRing R] {n : ℕ}
    (i₀ : Fin n) (ms : List (Move n)) :
    rowClearPoly R n (Move.clearCol i₀ :: ms) = rowClearPoly R n ms := by
  simp [rowClearPoly]

private lemma trominoPoly_cons_clearRow (R : Type*) [CommRing R] {n : ℕ}
    (j₀ : Fin n) (ms : List (Move n)) :
    trominoPoly R n (Move.clearRow j₀ :: ms) = trominoPoly R n ms := by
  simp [trominoPoly]

private lemma colClearPoly_cons_clearRow (R : Type*) [CommRing R] {n : ℕ}
    (j₀ : Fin n) (ms : List (Move n)) :
    colClearPoly R n (Move.clearRow j₀ :: ms) = colClearPoly R n ms := by
  simp [colClearPoly]

private lemma rowClearPoly_cons_clearRow (R : Type*) [CommRing R] {n : ℕ}
    (j₀ : Fin n) (ms : List (Move n)) :
    rowClearPoly R n (Move.clearRow j₀ :: ms) =
      boardPoly R n (rowCells n j₀) + rowClearPoly R n ms := by
  let rowSum : Fin n → MvPolynomial (Fin 2) R := fun j ↦
    MvPolynomial.X 1 ^ j.val * ∑ i : Fin n, MvPolynomial.X 0 ^ i.val
  have hsplit :
      (∑ j : Fin n,
        (rowClearCount (Move.clearRow j₀ :: ms) j : MvPolynomial (Fin 2) R) * rowSum j) =
      (∑ j : Fin n, if j₀ = j then rowSum j else 0) +
      (∑ j : Fin n, (rowClearCount ms j : MvPolynomial (Fin 2) R) * rowSum j) := by
    simp only [rowClearCount_cons_clearRow, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  change _ = boardPoly R n (rowCells n j₀) + rowClearPoly R n ms
  rw [rowClearPoly, hsplit, boardPoly_rowCells]
  congr 1
  simp [rowSum]

/-- Along any legal sequence `moves` from `B₀` to `B`, the board polynomial satisfies
`boardPoly R n B = boardPoly R n B₀ + trominoPoly R n moves - colClearPoly R n moves -
rowClearPoly R n moves`. -/
theorem boardPoly_reachable (R : Type*) [CommRing R] {n : ℕ}
    {B₀ B : Finset (Fin n × Fin n)} {moves : List (Move n)}
    (h : ReachableFrom n B₀ moves B) :
    boardPoly R n B =
      boardPoly R n B₀ + trominoPoly R n moves -
        colClearPoly R n moves - rowClearPoly R n moves := by
  induction moves generalizing B₀ with
  | nil =>
    rw [reachableFrom_nil] at h
    subst h
    simp
  | cons m ms ih =>
    rw [reachableFrom_cons] at h
    rcases h with ⟨hm, hms⟩
    have ih' := ih hms
    cases m with
    | placeTromino i j hi hj =>
      rw [Move.isLegal_placeTromino] at hm
      rw [Move.apply_placeTromino, boardPoly_union_of_disjoint R hm.symm] at ih'
      rw [ih', trominoPoly_cons_placeTromino, colClearPoly_cons_placeTromino,
        rowClearPoly_cons_placeTromino]
      ring
    | clearCol i =>
      rw [Move.isLegal_clearCol] at hm
      rw [Move.apply_clearCol, boardPoly_sdiff_of_subset R hm] at ih'
      rw [ih', trominoPoly_cons_clearCol, colClearPoly_cons_clearCol,
        rowClearPoly_cons_clearCol]
      ring
    | clearRow j =>
      rw [Move.isLegal_clearRow] at hm
      rw [Move.apply_clearRow, boardPoly_sdiff_of_subset R hm] at ih'
      rw [ih', trominoPoly_cons_clearRow, colClearPoly_cons_clearRow,
        rowClearPoly_cons_clearRow]
      ring

/-- Any legal move sequence starting and ending at the empty board satisfies the bivariate
polynomial identity `trominoPoly R n moves = colClearPoly R n moves + rowClearPoly R n moves`. -/
theorem trominoPoly_eq_clearPolys_of_empty (R : Type*) [CommRing R] {n : ℕ}
    {moves : List (Move n)} (h : ReachableFrom n ∅ moves ∅) :
    trominoPoly R n moves = colClearPoly R n moves + rowClearPoly R n moves := by
  have hpoly := boardPoly_reachable R h
  rw [boardPoly_empty, zero_add, sub_sub] at hpoly
  exact sub_eq_zero.mp hpoly.symm

/-- On an `n × n` board with `2 ≤ n`, any nonempty legal move sequence starting from the empty
board places at least one tromino. -/
theorem exists_trominoCount_pos_of_nonempty {n : ℕ} (hn : 2 ≤ n)
    {moves : List (Move n)} (hmoves : 0 < moves.length)
    {B : Finset (Fin n × Fin n)} (h : ReachableFrom n ∅ moves B) :
    ∃ i j, i + 1 < n ∧ j + 1 < n ∧ 0 < trominoCount moves i j := by
  cases moves with
  | nil => simp at hmoves
  | cons m ms =>
    rw [reachableFrom_cons] at h
    rcases h with ⟨hm, _⟩
    cases m with
    | placeTromino i j hi hj =>
      refine ⟨i, j, hi, hj, ?_⟩
      simp
    | clearCol i =>
      rw [Move.isLegal_clearCol] at hm
      have hcard := Finset.card_le_card hm
      rw [colCells_card, Finset.card_empty] at hcard
      omega
    | clearRow j =>
      rw [Move.isLegal_clearRow] at hm
      have hcard := Finset.card_le_card hm
      rw [rowCells_card, Finset.card_empty] at hcard
      omega

end PolynomialInvariant

end Papers.arxiv_2406_15460
