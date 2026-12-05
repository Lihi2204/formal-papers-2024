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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.GCD.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Basic Properties of $(c, r)$-Tree Parks Puzzles

Formalizes the rules of the generalized $(c, r)$-tree Parks puzzle on an $m \times n$ board with
$m$ color-indexed parks, park contiguity in the $4$-neighbor grid graph, valid tree configurations
(avoiding $8$-neighbor King adjacency), the size divisibility equation $cn = rm$, $90^\circ$
rotation symmetry, and the worked $6 \times 6$ $1$-tree example from Section 2 of
`arXiv:2411.02251`.

## Main definitions

- `Papers.arxiv_2411_02251.Square`, `Papers.arxiv_2411_02251.isOrthAdj`,
  `Papers.arxiv_2411_02251.isKingAdj`, `Papers.arxiv_2411_02251.gridGraph`: grid coordinates,
  orthogonal $4$-neighbor adjacency, King $8$-neighbor adjacency, and the grid simple graph.
- `Papers.arxiv_2411_02251.ParksPuzzle`, `Papers.arxiv_2411_02251.ParksPuzzle.IsContiguous`,
  `Papers.arxiv_2411_02251.IsValidTreeConfig`,
  `Papers.arxiv_2411_02251.ParksPuzzle.IsValidSolution`,
  `Papers.arxiv_2411_02251.ParksPuzzle.HasSolution`,
  `Papers.arxiv_2411_02251.ParksPuzzle.HasUniqueSolution`: puzzle board, park contiguity, and
  validity predicates.
- `Papers.arxiv_2411_02251.ColParksPuzzle`, `Papers.arxiv_2411_02251.rotate90Square`,
  `Papers.arxiv_2411_02251.ColParksPuzzle.rotate90`: column-indexed ($n$-park, $c$-tree) variant
  and its $90^\circ$ rotation equivalence with `ParksPuzzle`.
- `Papers.arxiv_2411_02251.example1Tree6x6`: the worked $6 \times 6$ $1$-tree example.

## Main results

- `Papers.arxiv_2411_02251.IsValidTreeConfig.size_limit`,
  `Papers.arxiv_2411_02251.size_limit_gcd_iff`: necessary board dimension relation $cn = rm$ and
  its reduced-step parameterization.
- `Papers.arxiv_2411_02251.IsValidTreeConfig.map_swapSquare`,
  `Papers.arxiv_2411_02251.ColParksPuzzle.rotate90_isValidSolution_iff`,
  `Papers.arxiv_2411_02251.ColParksPuzzle.rotate90_isContiguous_iff`: transposition and $90^\circ$
  rotation equivalences.
- `Papers.arxiv_2411_02251.example1Tree6x6_isContiguous`,
  `Papers.arxiv_2411_02251.example1Tree6x6_hasUniqueSolution`: contiguity and unique solvability
  of the worked $6 \times 6$ example.

## Source correspondence

- `main_ieee.tex` (`\label{sec:Rules}`, `arXiv:2411.02251`):
  - `\label{defn:Parks}` (lines 729--739): `ParksPuzzle`, `ParksPuzzle.IsContiguous`,
    `IsValidTreeConfig`, `ParksPuzzle.IsValidSolution`.
  - Line 741 ($90^\circ$ rotation symmetry): `ColParksPuzzle`, `ColParksPuzzle.rotate90`,
    `ColParksPuzzle.rotate90_isValidSolution_iff`, `ColParksPuzzle.rotate90_isContiguous_iff`.
  - `\label{eqn:size_limit}` (lines 744--746) and line 1098: `IsValidTreeConfig.size_limit`,
    `size_limit_gcd_iff`.
  - `\label{fig:1TreeParksEg}` (lines 752--762): `example1Tree6x6`,
    `example1Tree6x6_isContiguous`, `example1Tree6x6_hasUniqueSolution`.
-/

public section

namespace Papers.arxiv_2411_02251

/-! ### Grid Coordinates and Adjacency Relations -/

/-- A square `(row, col)` on an `m × n` Parks board. -/
abbrev Square (m n : ℕ) : Type := Fin m × Fin n

/-- Orthogonal ($4$-neighbor) adjacency on an `m × n` grid, used for park contiguity. -/
def isOrthAdj {m n : ℕ} (p q : Square m n) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

lemma isOrthAdj_iff {m n : ℕ} {p q : Square m n} :
    isOrthAdj p q ↔
      (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
      (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) := Iff.rfl

/-- Decidability of `isOrthAdj`. -/
instance instDecidableIsOrthAdj {m n : ℕ} (p q : Square m n) : Decidable (isOrthAdj p q) :=
  inferInstanceAs (Decidable
    ((p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
     (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))))

/-- `isOrthAdj` is symmetric. -/
lemma isOrthAdj_symm {m n : ℕ} {p q : Square m n} (h : isOrthAdj p q) : isOrthAdj q p := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

/-- `isOrthAdj` is irreflexive. -/
lemma isOrthAdj_irrefl {m n : ℕ} (p : Square m n) : ¬ isOrthAdj p p := by
  intro h; rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega

/-- The $4$-neighbor grid simple graph on `Square m n`. -/
def gridGraph (m n : ℕ) : SimpleGraph (Square m n) where
  Adj := isOrthAdj
  symm := ⟨fun _ _ ↦ isOrthAdj_symm⟩
  loopless := ⟨isOrthAdj_irrefl⟩

lemma gridGraph_adj_iff {m n : ℕ} {p q : Square m n} :
    (gridGraph m n).Adj p q ↔ isOrthAdj p q := Iff.rfl

/-- King ($8$-neighbor, horizontal, vertical, or diagonal) adjacency on an `m × n` grid. -/
def isKingAdj {m n : ℕ} (p q : Square m n) : Prop :=
  p ≠ q ∧ p.1.val ≤ q.1.val + 1 ∧ q.1.val ≤ p.1.val + 1 ∧
  p.2.val ≤ q.2.val + 1 ∧ q.2.val ≤ p.2.val + 1

lemma isKingAdj_iff {m n : ℕ} {p q : Square m n} :
    isKingAdj p q ↔
      p ≠ q ∧ p.1.val ≤ q.1.val + 1 ∧ q.1.val ≤ p.1.val + 1 ∧
      p.2.val ≤ q.2.val + 1 ∧ q.2.val ≤ p.2.val + 1 := Iff.rfl

/-- Decidability of `isKingAdj`. -/
instance instDecidableIsKingAdj {m n : ℕ} (p q : Square m n) : Decidable (isKingAdj p q) :=
  inferInstanceAs (Decidable
    (p ≠ q ∧ p.1.val ≤ q.1.val + 1 ∧ q.1.val ≤ p.1.val + 1 ∧
     p.2.val ≤ q.2.val + 1 ∧ q.2.val ≤ p.2.val + 1))

/-- `isKingAdj` is symmetric. -/
lemma isKingAdj_symm {m n : ℕ} {p q : Square m n} (h : isKingAdj p q) : isKingAdj q p :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-- `isKingAdj` is irreflexive. -/
lemma isKingAdj_irrefl {m n : ℕ} (p : Square m n) : ¬ isKingAdj p p :=
  fun h ↦ h.1 rfl

/-! ### `(c, r)`-Tree Parks Puzzles and Valid Solutions -/

/-- A `(c, r)`-tree Parks puzzle on an `rows × cols` board partitioned into `rows` color-indexed
parks (`parkOf : Square rows cols → Fin rows`). -/
structure ParksPuzzle (c r : ℕ) where
  /-- Number of rows of the board (also the number of parks). -/
  rows : ℕ
  /-- Number of columns of the board. -/
  cols : ℕ
  /-- Park color assignment of each square on the board. -/
  parkOf : Square rows cols → Fin rows
  deriving DecidableEq

/-- Extensionality for `ParksPuzzle`. -/
@[ext]
theorem ParksPuzzle.ext {c r : ℕ} {π₁ π₂ : ParksPuzzle c r}
    (hr : π₁.rows = π₂.rows) (hc : π₁.cols = π₂.cols) (hp : HEq π₁.parkOf π₂.parkOf) :
    π₁ = π₂ := by
  cases π₁; cases π₂; simp only at hr hc hp; subst hr; subst hc; cases hp; rfl

/-- A `(c, r)`-tree Parks puzzle is contiguous if each of its `rows` parks is nonempty and induces a
connected subgraph of the $4$-neighbor grid graph `gridGraph π.rows π.cols`. -/
def ParksPuzzle.IsContiguous {c r : ℕ} (π : ParksPuzzle c r) : Prop :=
  ∀ k : Fin π.rows, ((gridGraph π.rows π.cols).induce {p | π.parkOf p = k}).Connected

lemma ParksPuzzle.isContiguous_iff {c r : ℕ} {π : ParksPuzzle c r} :
    π.IsContiguous ↔
      ∀ k : Fin π.rows, ((gridGraph π.rows π.cols).induce {p | π.parkOf p = k}).Connected :=
  Iff.rfl

/-- A set of squares `T : Finset (Square m n)` is a valid `(c, r)`-tree configuration on an
`m × n` grid if each column contains `c` trees, each row contains `r` trees, and no two trees
are King-adjacent. -/
def IsValidTreeConfig (c r m n : ℕ) (T : Finset (Square m n)) : Prop :=
  (∀ j : Fin n, (T.filter (fun p ↦ p.2 = j)).card = c) ∧
  (∀ i : Fin m, (T.filter (fun p ↦ p.1 = i)).card = r) ∧
  (∀ p ∈ T, ∀ q ∈ T, ¬ isKingAdj p q)

lemma isValidTreeConfig_iff {c r m n : ℕ} {T : Finset (Square m n)} :
    IsValidTreeConfig c r m n T ↔
      (∀ j : Fin n, (T.filter (fun p ↦ p.2 = j)).card = c) ∧
      (∀ i : Fin m, (T.filter (fun p ↦ p.1 = i)).card = r) ∧
      (∀ p ∈ T, ∀ q ∈ T, ¬ isKingAdj p q) := Iff.rfl

/-- Column count of a valid `(c, r)`-tree configuration. -/
lemma IsValidTreeConfig.colCount {c r m n : ℕ} {T : Finset (Square m n)}
    (hT : IsValidTreeConfig c r m n T) (j : Fin n) :
    (T.filter (fun p ↦ p.2 = j)).card = c := hT.1 j

/-- Row count of a valid `(c, r)`-tree configuration. -/
lemma IsValidTreeConfig.rowCount {c r m n : ℕ} {T : Finset (Square m n)}
    (hT : IsValidTreeConfig c r m n T) (i : Fin m) :
    (T.filter (fun p ↦ p.1 = i)).card = r := hT.2.1 i

/-- Non-adjacency of trees in a valid `(c, r)`-tree configuration. -/
lemma IsValidTreeConfig.noKingAdj {c r m n : ℕ} {T : Finset (Square m n)}
    (hT : IsValidTreeConfig c r m n T) :
    ∀ p ∈ T, ∀ q ∈ T, ¬ isKingAdj p q := hT.2.2

/-- Decidability of `IsValidTreeConfig`. -/
instance instDecidableIsValidTreeConfig (c r m n : ℕ) (T : Finset (Square m n)) :
    Decidable (IsValidTreeConfig c r m n T) :=
  inferInstanceAs (Decidable
    ((∀ j : Fin n, (T.filter (fun p ↦ p.2 = j)).card = c) ∧
     (∀ i : Fin m, (T.filter (fun p ↦ p.1 = i)).card = r) ∧
     (∀ p ∈ T, ∀ q ∈ T, ¬ isKingAdj p q)))

/-- A set of squares `T` is a valid solution to a `(c, r)`-tree Parks puzzle `π` if `T` is a valid
`(c, r)`-tree configuration and every park `k : Fin π.rows` contains `r` trees. -/
def ParksPuzzle.IsValidSolution {c r : ℕ} (π : ParksPuzzle c r)
    (T : Finset (Square π.rows π.cols)) : Prop :=
  IsValidTreeConfig c r π.rows π.cols T ∧
  ∀ k : Fin π.rows, (T.filter (fun p ↦ π.parkOf p = k)).card = r

lemma ParksPuzzle.isValidSolution_iff {c r : ℕ} {π : ParksPuzzle c r}
    {T : Finset (Square π.rows π.cols)} :
    π.IsValidSolution T ↔
      IsValidTreeConfig c r π.rows π.cols T ∧
      ∀ k : Fin π.rows, (T.filter (fun p ↦ π.parkOf p = k)).card = r := Iff.rfl

/-- Underlying valid tree configuration of a valid Parks solution. -/
lemma ParksPuzzle.IsValidSolution.isValidTreeConfig {c r : ℕ} {π : ParksPuzzle c r}
    {T : Finset (Square π.rows π.cols)} (hT : π.IsValidSolution T) :
    IsValidTreeConfig c r π.rows π.cols T := hT.1

/-- Column count of a valid Parks solution. -/
lemma ParksPuzzle.IsValidSolution.colCount {c r : ℕ} {π : ParksPuzzle c r}
    {T : Finset (Square π.rows π.cols)} (hT : π.IsValidSolution T) (j : Fin π.cols) :
    (T.filter (fun p ↦ p.2 = j)).card = c := hT.1.1 j

/-- Row count of a valid Parks solution. -/
lemma ParksPuzzle.IsValidSolution.rowCount {c r : ℕ} {π : ParksPuzzle c r}
    {T : Finset (Square π.rows π.cols)} (hT : π.IsValidSolution T) (i : Fin π.rows) :
    (T.filter (fun p ↦ p.1 = i)).card = r := hT.1.2.1 i

/-- Park count of a valid Parks solution. -/
lemma ParksPuzzle.IsValidSolution.parkCount {c r : ℕ} {π : ParksPuzzle c r}
    {T : Finset (Square π.rows π.cols)} (hT : π.IsValidSolution T) (k : Fin π.rows) :
    (T.filter (fun p ↦ π.parkOf p = k)).card = r := hT.2 k

/-- Non-adjacency of trees in a valid Parks solution. -/
lemma ParksPuzzle.IsValidSolution.noKingAdj {c r : ℕ} {π : ParksPuzzle c r}
    {T : Finset (Square π.rows π.cols)} (hT : π.IsValidSolution T) :
    ∀ p ∈ T, ∀ q ∈ T, ¬ isKingAdj p q := hT.1.2.2

/-- Decidability of `ParksPuzzle.IsValidSolution`. -/
instance ParksPuzzle.instDecidableIsValidSolution {c r : ℕ} (π : ParksPuzzle c r)
    (T : Finset (Square π.rows π.cols)) : Decidable (π.IsValidSolution T) :=
  inferInstanceAs (Decidable
    (IsValidTreeConfig c r π.rows π.cols T ∧
     ∀ k : Fin π.rows, (T.filter (fun p ↦ π.parkOf p = k)).card = r))

/-- Solvability of a `(c, r)`-tree Parks puzzle. -/
def ParksPuzzle.HasSolution {c r : ℕ} (π : ParksPuzzle c r) : Prop :=
  ∃ T : Finset (Square π.rows π.cols), π.IsValidSolution T

lemma ParksPuzzle.hasSolution_iff {c r : ℕ} {π : ParksPuzzle c r} :
    π.HasSolution ↔ ∃ T : Finset (Square π.rows π.cols), π.IsValidSolution T := Iff.rfl

/-- Unique solvability of a `(c, r)`-tree Parks puzzle. -/
def ParksPuzzle.HasUniqueSolution {c r : ℕ} (π : ParksPuzzle c r) : Prop :=
  ∃! T : Finset (Square π.rows π.cols), π.IsValidSolution T

lemma ParksPuzzle.hasUniqueSolution_iff {c r : ℕ} {π : ParksPuzzle c r} :
    π.HasUniqueSolution ↔ ∃! T : Finset (Square π.rows π.cols), π.IsValidSolution T := Iff.rfl

/-! ### Board Dimension Equation `c * n = r * m` and $90^\circ$ Rotation Symmetry -/

/-- Total tree count summed over columns: a valid `(c, r)`-tree configuration on an `m × n` board
contains `c * n` trees. -/
theorem IsValidTreeConfig.card_eq_mul_cols {c r m n : ℕ} {T : Finset (Square m n)}
    (hT : IsValidTreeConfig c r m n T) : T.card = c * n := by
  have hpart := Finset.card_eq_sum_card_fiberwise (f := fun p : Square m n ↦ p.2)
    (s := T) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp only [hT.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_comm] at hpart
  exact hpart

/-- Total tree count summed over rows: a valid `(c, r)`-tree configuration on an `m × n` board
contains `r * m` trees. -/
theorem IsValidTreeConfig.card_eq_mul_rows {c r m n : ℕ} {T : Finset (Square m n)}
    (hT : IsValidTreeConfig c r m n T) : T.card = r * m := by
  have hpart := Finset.card_eq_sum_card_fiberwise (f := fun p : Square m n ↦ p.1)
    (s := T) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp only [hT.2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_comm] at hpart
  exact hpart

/-- Equation (1): any `m × n` board admitting a valid `(c, r)`-tree
configuration satisfies `c * n = r * m`. -/
theorem IsValidTreeConfig.size_limit {c r m n : ℕ} {T : Finset (Square m n)}
    (hT : IsValidTreeConfig c r m n T) : c * n = r * m :=
  hT.card_eq_mul_cols.symm.trans hT.card_eq_mul_rows

/-- Arithmetic parameterization of `c * n = r * m` for `0 < c` and `0 < r`: writing
`c' = c / Nat.gcd c r` and `r' = r / Nat.gcd c r`, the valid dimensions `(m, n)` are precisely
`(c' * i, r' * i)` for `i : ℕ`. -/
theorem size_limit_gcd_iff {c r m n : ℕ} (hc : 0 < c) (hr : 0 < r) :
    c * n = r * m ↔
      ∃ i : ℕ, m = (c / Nat.gcd c r) * i ∧ n = (r / Nat.gcd c r) * i := by
  set g := Nat.gcd c r
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right c hr
  have hcg : g ∣ c := Nat.gcd_dvd_left c r
  have hrg : g ∣ r := Nat.gcd_dvd_right c r
  set c' := c / g
  set r' := r / g
  have hc_eq : c = g * c' := (Nat.mul_div_cancel' hcg).symm
  have hr_eq : r = g * r' := (Nat.mul_div_cancel' hrg).symm
  have hcop : Nat.Coprime c' r' := Nat.coprime_div_gcd_div_gcd hg_pos
  constructor
  · intro h
    have h1 : c' * n = r' * m := by
      have h2 : g * (c' * n) = g * (r' * m) := by
        calc g * (c' * n) = (g * c') * n := by ring
          _ = c * n := by rw [← hc_eq]
          _ = r * m := h
          _ = (g * r') * m := by rw [hr_eq]
          _ = g * (r' * m) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos h2
    have hdiv : c' ∣ m := hcop.dvd_of_dvd_mul_left ⟨n, h1.symm⟩
    rcases hdiv with ⟨i, rfl⟩
    have hc'_pos : 0 < c' := Nat.div_pos (Nat.le_of_dvd hc hcg) hg_pos
    have hn_eq : n = r' * i := Nat.eq_of_mul_eq_mul_left hc'_pos (by
      calc c' * n = r' * (c' * i) := h1
        _ = c' * (r' * i) := by ring)
    exact ⟨i, rfl, hn_eq⟩
  · rintro ⟨i, rfl, rfl⟩
    calc c * (r' * i) = (g * c') * (r' * i) := by rw [hc_eq]
      _ = (g * r') * (c' * i) := by ring
      _ = r * (c' * i) := by rw [← hr_eq]

/-- Transposing a grid square `(i, j) ↦ (j, i)`. -/
@[expose] def swapSquare {m n : ℕ} (p : Square m n) : Square n m := (p.2, p.1)

@[simp]
lemma swapSquare_swapSquare {m n : ℕ} (p : Square m n) : swapSquare (swapSquare p) = p := rfl

/-- Embedding of `Square m n` into `Square n m` via transposition. -/
@[expose, simps]
def swapSquareEmb (m n : ℕ) : Square m n ↪ Square n m where
  toFun := swapSquare
  inj' := fun _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- King adjacency is invariant under transposition. -/
lemma isKingAdj_swapSquare_iff {m n : ℕ} {p q : Square m n} :
    isKingAdj (swapSquare p) (swapSquare q) ↔ isKingAdj p q := by
  simp only [isKingAdj_iff, swapSquare, ne_eq, Prod.ext_iff]
  tauto

/-- Transposing a valid `(c, r)`-tree configuration on `m × n` yields a valid `(r, c)`-tree
configuration on `n × m`. -/
theorem IsValidTreeConfig.map_swapSquare {c r m n : ℕ} {T : Finset (Square m n)}
    (hT : IsValidTreeConfig c r m n T) :
    IsValidTreeConfig r c n m (T.map (swapSquareEmb m n)) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun p hp q hq ↦ ?_⟩
  · have hfilt : (T.map (swapSquareEmb m n)).filter (fun p ↦ p.2 = i) =
        (T.filter (fun p ↦ p.1 = i)).map (swapSquareEmb m n) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_map, swapSquareEmb_apply, swapSquare,
        Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨p', hmem, h1, h2⟩, hbi⟩
        exact ⟨p', ⟨hmem, h2.trans hbi⟩, h1, h2⟩
      · rintro ⟨p', ⟨hmem, hai⟩, h1, h2⟩
        exact ⟨⟨p', hmem, h1, h2⟩, h2.symm.trans hai⟩
    rw [hfilt, Finset.card_map]; exact hT.2.1 i
  · have hfilt : (T.map (swapSquareEmb m n)).filter (fun p ↦ p.1 = j) =
        (T.filter (fun p ↦ p.2 = j)).map (swapSquareEmb m n) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_map, swapSquareEmb_apply, swapSquare,
        Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨p', hmem, h1, h2⟩, haj⟩
        exact ⟨p', ⟨hmem, h1.trans haj⟩, h1, h2⟩
      · rintro ⟨p', ⟨hmem, hbj⟩, h1, h2⟩
        exact ⟨⟨p', hmem, h1, h2⟩, h1.symm.trans hbj⟩
    rw [hfilt, Finset.card_map]; exact hT.1 j
  · rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
    simp only [swapSquareEmb_apply, isKingAdj_swapSquare_iff]
    exact hT.2.2 p' hp' q' hq'

/-- Rotating a grid square `(i, j)` by $90^\circ$ clockwise: `(i, j) ↦ (j, m - 1 - i)`. -/
@[expose] def rotate90Square {m n : ℕ} (p : Square m n) : Square n m := (p.2, p.1.rev)

/-- Embedding of `Square m n` into `Square n m` via $90^\circ$ clockwise rotation. -/
@[expose, simps]
def rotate90Emb (m n : ℕ) : Square m n ↪ Square n m where
  toFun := rotate90Square
  inj' := fun _ _ h ↦ Prod.ext (Fin.rev_injective (congrArg Prod.snd h)) (congrArg Prod.fst h)

/-- Orthogonal adjacency is invariant under $90^\circ$ rotation. -/
lemma isOrthAdj_rotate90_iff {m n : ℕ} {p q : Square m n} :
    isOrthAdj (rotate90Square p) (rotate90Square q) ↔ isOrthAdj p q := by
  simp only [isOrthAdj_iff, rotate90Square, Fin.val_rev, Fin.rev_eq_iff, Fin.rev_rev]
  have hp := p.1.isLt; have hq := q.1.isLt
  constructor <;> rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
  · exact Or.inr ⟨h1, Or.inr (by omega)⟩
  · exact Or.inr ⟨h1, Or.inl (by omega)⟩
  · exact Or.inl ⟨h1, Or.inl h2⟩
  · exact Or.inl ⟨h1, Or.inr h2⟩
  · exact Or.inr ⟨h1, Or.inl h2⟩
  · exact Or.inr ⟨h1, Or.inr h2⟩
  · exact Or.inl ⟨h1, Or.inr (by omega)⟩
  · exact Or.inl ⟨h1, Or.inl (by omega)⟩

/-- King adjacency is invariant under $90^\circ$ rotation. -/
lemma isKingAdj_rotate90_iff {m n : ℕ} {p q : Square m n} :
    isKingAdj (rotate90Square p) (rotate90Square q) ↔ isKingAdj p q := by
  have hne : rotate90Square p ≠ rotate90Square q ↔ p ≠ q :=
    (rotate90Emb m n).injective.ne_iff
  simp only [isKingAdj_iff, rotate90Square, Fin.val_rev]
  have hp := p.1.isLt; have hq := q.1.isLt
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hne.mp h1, by omega, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hne.mpr h1, by omega, by omega, by omega, by omega⟩

/-- $90^\circ$ rotation preserves valid tree configurations (swapping `c` and `r`). -/
theorem IsValidTreeConfig.map_rotate90 {c r m n : ℕ} {T : Finset (Square m n)}
    (hT : IsValidTreeConfig c r m n T) :
    IsValidTreeConfig r c n m (T.map (rotate90Emb m n)) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun p hp q hq ↦ ?_⟩
  · have hfilt : (T.map (rotate90Emb m n)).filter (fun p ↦ p.2 = i) =
        (T.filter (fun p ↦ p.1 = i.rev)).map (rotate90Emb m n) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_map, rotate90Emb_apply, rotate90Square,
        Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨p', hmem, h1, h2⟩, hbi⟩
        exact ⟨p', ⟨hmem, Fin.rev_injective (h2.trans (hbi.trans (Fin.rev_rev i).symm))⟩,
          h1, h2⟩
      · rintro ⟨p', ⟨hmem, hai⟩, h1, h2⟩
        exact ⟨⟨p', hmem, h1, h2⟩, h2.symm.trans (by rw [hai, Fin.rev_rev])⟩
    rw [hfilt, Finset.card_map]; exact hT.2.1 i.rev
  · have hfilt : (T.map (rotate90Emb m n)).filter (fun p ↦ p.1 = j) =
        (T.filter (fun p ↦ p.2 = j)).map (rotate90Emb m n) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_map, rotate90Emb_apply, rotate90Square,
        Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨p', hmem, h1, h2⟩, haj⟩
        exact ⟨p', ⟨hmem, h1.trans haj⟩, h1, h2⟩
      · rintro ⟨p', ⟨hmem, hbj⟩, h1, h2⟩
        exact ⟨⟨p', hmem, h1, h2⟩, h1.symm.trans hbj⟩
    rw [hfilt, Finset.card_map]; exact hT.1 j
  · rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
    simp only [rotate90Emb_apply, isKingAdj_rotate90_iff]
    exact hT.2.2 p' hp' q' hq'

/-- Column-indexed variant of a `(c, r)`-tree Parks puzzle with `cols` parks and `c` trees per
park (Section 2, line 741 of `arXiv:2411.02251`). -/
structure ColParksPuzzle (c r : ℕ) where
  /-- Number of rows of the board. -/
  rows : ℕ
  /-- Number of columns of the board (also the number of parks). -/
  cols : ℕ
  /-- Park color assignment of each square on the board. -/
  parkOf : Square rows cols → Fin cols
  deriving DecidableEq

/-- Valid solution to a column-indexed `(c, r)`-tree Parks puzzle: a valid `(c, r)`-tree
configuration with `c` trees in each of the `cols` parks. -/
def ColParksPuzzle.IsValidSolution {c r : ℕ} (π : ColParksPuzzle c r)
    (T : Finset (Square π.rows π.cols)) : Prop :=
  IsValidTreeConfig c r π.rows π.cols T ∧
  ∀ k : Fin π.cols, (T.filter (fun p ↦ π.parkOf p = k)).card = c

/-- Contiguity of a column-indexed Parks puzzle. -/
def ColParksPuzzle.IsContiguous {c r : ℕ} (π : ColParksPuzzle c r) : Prop :=
  ∀ k : Fin π.cols, ((gridGraph π.rows π.cols).induce {p | π.parkOf p = k}).Connected

/-- Rotating a column-indexed `(c, r)`-tree Parks puzzle by $90^\circ$ clockwise yields a standard
row-indexed `(r, c)`-tree `ParksPuzzle`. -/
@[expose]
def ColParksPuzzle.rotate90 {c r : ℕ} (π : ColParksPuzzle c r) : ParksPuzzle r c where
  rows := π.cols
  cols := π.rows
  parkOf := fun p ↦ π.parkOf (p.2.rev, p.1)

/-- $90^\circ$ rotation equivalence on valid solutions (Section 2, line 741): `T` solves the
column-indexed puzzle `π` iff its $90^\circ$ rotation solves `π.rotate90`. -/
theorem ColParksPuzzle.rotate90_isValidSolution_iff {c r : ℕ} (π : ColParksPuzzle c r)
    (T : Finset (Square π.rows π.cols)) :
    π.rotate90.IsValidSolution (T.map (rotate90Emb π.rows π.cols)) ↔ π.IsValidSolution T := by
  have hpark (k : Fin π.cols) :
      ((T.map (rotate90Emb π.rows π.cols)).filter
        (fun p : Square π.cols π.rows ↦ π.parkOf (p.2.rev, p.1) = k)) =
      (T.filter (fun p ↦ π.parkOf p = k)).map (rotate90Emb π.rows π.cols) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_map, rotate90Emb_apply, rotate90Square,
      Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨a', b'⟩, hmem, rfl, rfl⟩, hpk⟩
      rw [Fin.rev_rev] at hpk
      exact ⟨(a', b'), ⟨hmem, hpk⟩, rfl, rfl⟩
    · rintro ⟨⟨a', b'⟩, ⟨hmem, hpk⟩, rfl, rfl⟩
      refine ⟨⟨(a', b'), hmem, rfl, rfl⟩, ?_⟩
      simpa [Fin.rev_rev] using hpk
  constructor
  · rintro ⟨hcfg, hpk⟩
    refine ⟨?_, fun k ↦ ?_⟩
    · have h1 := hcfg.map_rotate90
      have h2 := h1.map_rotate90
      have h3 := h2.map_rotate90
      change IsValidTreeConfig c r π.rows π.cols
        ((((T.map (rotate90Emb π.rows π.cols)).map (rotate90Emb π.cols π.rows)).map
          (rotate90Emb π.rows π.cols)).map (rotate90Emb π.cols π.rows)) at h3
      have heq : (((T.map (rotate90Emb π.rows π.cols)).map (rotate90Emb π.cols π.rows)).map
          (rotate90Emb π.rows π.cols)).map (rotate90Emb π.cols π.rows) = T := by
        ext p
        simp only [Finset.mem_map, rotate90Emb_apply, rotate90Square]
        constructor
        · rintro ⟨_, ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          simpa [Fin.rev_rev] using hq
        · intro hp
          exact ⟨_, ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, by cases p; simp [Fin.rev_rev]⟩
      rwa [heq] at h3
    · have hk := hpk k
      change ((T.map (rotate90Emb π.rows π.cols)).filter
        (fun p : Square π.cols π.rows ↦ π.parkOf (p.2.rev, p.1) = k)).card = c at hk
      rwa [hpark k, Finset.card_map] at hk
  · rintro ⟨hcfg, hpk⟩
    refine ⟨hcfg.map_rotate90, fun (k : Fin π.cols) ↦ ?_⟩
    change ((T.map (rotate90Emb π.rows π.cols)).filter
      (fun p : Square π.cols π.rows ↦ π.parkOf (p.2.rev, p.1) = k)).card = c
    rw [hpark k, Finset.card_map]
    exact hpk k

/-- $90^\circ$ rotation preserves park contiguity. -/
theorem ColParksPuzzle.rotate90_isContiguous_iff {c r : ℕ} (π : ColParksPuzzle c r) :
    π.rotate90.IsContiguous ↔ π.IsContiguous := by
  have iso (k : Fin π.cols) :
      ((gridGraph π.rows π.cols).induce {p | π.parkOf p = k}) ≃g
      ((gridGraph π.cols π.rows).induce {p | π.rotate90.parkOf p = k}) :=
    { toFun := fun x ↦ ⟨rotate90Square x.1, by
        change π.parkOf (x.1.1.rev.rev, x.1.2) = k
        rw [Fin.rev_rev]; exact x.2⟩
      invFun := fun y ↦ ⟨(y.1.2.rev, y.1.1), y.2⟩
      left_inv := fun ⟨⟨a, b⟩, _⟩ ↦ Subtype.ext (Prod.ext (Fin.rev_rev a) rfl)
      right_inv := fun ⟨⟨a, b⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl (Fin.rev_rev b))
      map_rel_iff' := fun {x y} ↦ isOrthAdj_rotate90_iff }
  exact forall_congr' fun k ↦ (iso k).symm.connected_iff

/-! ### Worked $6 \times 6$ $1$-Tree Example -/

/-- Park assignment function for the worked $6 \times 6$ $1$-tree Parks puzzle. -/
def example1TreeParkFn : Square 6 6 → Fin 6
  | (0, _) | (1, 0) | (1, 1) | (1, 2) | (1, 3) | (2, 0) | (3, 0)
  | (4, 0) | (4, 1) | (5, 0) | (5, 1) => 0
  | (1, 5) => 1
  | (1, 4) | (2, 3) | (2, 4) | (2, 5) | (3, 3) | (3, 4) | (3, 5) | (4, 5) | (5, 5) => 2
  | (2, 1) | (2, 2) | (3, 1) | (3, 2) => 3
  | (4, 2) | (4, 3) | (5, 2) | (5, 3) => 4
  | (4, 4) | (5, 4) => 5

/-- The worked $6 \times 6$ $1$-tree Parks puzzle from Figure 1. -/
@[expose]
def example1Tree6x6 : ParksPuzzle 1 1 where
  rows := 6
  cols := 6
  parkOf := example1TreeParkFn

/-- The unique tree placement `{(0, 0), (1, 5), (2, 3), (3, 1), (4, 4), (5, 2)}` (A1, F2, D3, B4,
E5, C6) solving `example1Tree6x6`. -/
def example1Tree6x6Solution : Finset (Square 6 6) :=
  {(0, 0), (1, 5), (2, 3), (3, 1), (4, 4), (5, 2)}

/-- `example1Tree6x6Solution` is a valid solution to `example1Tree6x6`. -/
theorem example1Tree6x6_isValidSolution :
    example1Tree6x6.IsValidSolution example1Tree6x6Solution := by
  dsimp only [ParksPuzzle.IsValidSolution, example1Tree6x6]
  decide

private lemma example1TreeParkFn_unique (T : Finset (Square 6 6))
    (hT : IsValidTreeConfig 1 1 6 6 T ∧
      ∀ k : Fin 6, (T.filter (fun p ↦ example1TreeParkFn p = k)).card = 1) :
    T = example1Tree6x6Solution := by
  have has_row (i : Fin 6) : ∃ j : Fin 6, (i, j) ∈ T := by
    by_contra hnone; push Not at hnone
    have hemp : T.filter (fun p ↦ p.1 = i) = ∅ := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hm ha; rw [ha] at hm; exact hnone b hm
    have hr := hT.1.2.1 i; rw [hemp, Finset.card_empty] at hr; omega
  have has_col (j : Fin 6) : ∃ i : Fin 6, (i, j) ∈ T := by
    by_contra hnone; push Not at hnone
    have hemp : T.filter (fun p ↦ p.2 = j) = ∅ := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hm hb; rw [hb] at hm; exact hnone a hm
    have hc := hT.1.1 j; rw [hemp, Finset.card_empty] at hc; omega
  have not_same_row {r c₁ c₂ : Fin 6} (ha : (r, c₁) ∈ T) (hb : (r, c₂) ∈ T) (hne : c₁ ≠ c₂) :
      False := by
    have hcard2 : 2 ≤ (T.filter (fun p ↦ p.1 = r)).card :=
      Finset.one_lt_card.mpr ⟨(r, c₁), Finset.mem_filter.mpr ⟨ha, rfl⟩,
        (r, c₂), Finset.mem_filter.mpr ⟨hb, rfl⟩, by simp [hne]⟩
    have := hT.1.2.1 r; omega
  have not_same_col {a b c : Fin 6} (ha : (a, c) ∈ T) (hb : (b, c) ∈ T) (hab : a ≠ b) : False := by
    have hcard2 : 2 ≤ (T.filter (fun p ↦ p.2 = c)).card :=
      Finset.one_lt_card.mpr ⟨(a, c), Finset.mem_filter.mpr ⟨ha, rfl⟩,
        (b, c), Finset.mem_filter.mpr ⟨hb, rfl⟩, by simp [hab]⟩
    have := hT.1.1 c; omega
  have not_same_pk {p q : Square 6 6} (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q)
      (heq : example1TreeParkFn p = example1TreeParkFn q) : False := by
    have hcard2 : 2 ≤ (T.filter (fun x ↦ example1TreeParkFn x = example1TreeParkFn p)).card :=
      Finset.one_lt_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩,
        q, Finset.mem_filter.mpr ⟨hq, heq.symm⟩, hpq⟩
    have := hT.2 (example1TreeParkFn p); omega
  have not_ka {p q : Square 6 6} (hp : p ∈ T) (hq : q ∈ T) (hka : isKingAdj p q) : False :=
    hT.1.2.2 p hp q hq hka
  have h15 : (1, 5) ∈ T := by
    have hp := hT.2 1
    have hsub : T.filter (fun p ↦ example1TreeParkFn p = 1) ⊆ {(1, 5)} := by
      intro ⟨i, j⟩ hp'; simp only [Finset.mem_filter] at hp'
      have hpk := hp'.2
      fin_cases i <;> fin_cases j <;> simp [example1TreeParkFn] at hpk
      exact Finset.mem_singleton_self _
    have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hp])
    have hmem : (1, 5) ∈ T.filter (fun p ↦ example1TreeParkFn p = 1) :=
      heq.symm ▸ Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp hmem).1
  have h00 : (0, 0) ∈ T := by
    rcases has_row 0 with ⟨j, hj⟩
    rcases has_col 0 with ⟨i, hi⟩
    have hp0 : example1TreeParkFn (0, j) = 0 := rfl
    have hp0' : example1TreeParkFn (i, 0) = 0 := by fin_cases i <;> rfl
    have heq_sq : (0, j) = (i, 0) := by
      by_contra hne
      exact not_same_pk hj hi hne (hp0.trans hp0'.symm)
    have hi0 : i = 0 := (Prod.mk.inj heq_sq).1.symm
    exact hi0 ▸ hi
  have h44 : (4, 4) ∈ T := by
    have hp5 : ∃ p ∈ T, example1TreeParkFn p = 5 := by
      rcases Finset.card_pos.mp (by rw [hT.2 5]; omega) with ⟨p, hp⟩
      exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    rcases hp5 with ⟨⟨i, j⟩, hij, hpk5⟩
    fin_cases i <;> fin_cases j <;> simp [example1TreeParkFn] at hpk5
    · exact hij
    · exfalso
      have hp4 : ∃ q ∈ T, example1TreeParkFn q = 4 := by
        rcases Finset.card_pos.mp (by rw [hT.2 4]; omega) with ⟨q, hq⟩
        exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
      rcases hp4 with ⟨⟨a, b⟩, hab, hpk4⟩
      fin_cases a <;> fin_cases b <;> simp [example1TreeParkFn] at hpk4
      · -- `(4, 2) ∈ T` and `(5, 4) ∈ T` leave row 3 with zero valid squares
        rcases has_row 3 with ⟨c3, hc3⟩
        fin_cases c3
        · exact not_same_pk h00 hc3 (by decide) rfl
        · exact not_ka hab hc3 (by decide)
        · exact not_ka hab hc3 (by decide)
        · exact not_ka hab hc3 (by decide)
        · exact not_same_col hij hc3 (by decide)
        · exact not_same_col h15 hc3 (by decide)
      · exact not_ka hij hab (by decide)
      · exact not_same_row hij hab (by decide)
      · exact not_ka hij hab (by decide)
  have h23 : (2, 3) ∈ T := by
    have hp2 : ∃ p ∈ T, example1TreeParkFn p = 2 := by
      rcases Finset.card_pos.mp (by rw [hT.2 2]; omega) with ⟨p, hp⟩
      exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    rcases hp2 with ⟨⟨i, j⟩, hij, hpk2⟩
    fin_cases i <;> fin_cases j <;> simp [example1TreeParkFn] at hpk2
    · exact absurd (by decide : isKingAdj (1, 5) (1, 4)) (not_ka h15 hij)
    · exact hij
    · exact absurd (by decide : isKingAdj (1, 5) (2, 4)) (not_ka h15 hij)
    · exact absurd (by decide : isKingAdj (1, 5) (2, 5)) (not_ka h15 hij)
    · exact absurd (by decide : isKingAdj (4, 4) (3, 3)) (not_ka h44 hij)
    · exact absurd (by decide : isKingAdj (4, 4) (3, 4)) (not_ka h44 hij)
    · exact absurd (by decide : isKingAdj (4, 4) (3, 5)) (not_ka h44 hij)
    · exact absurd (by decide : isKingAdj (4, 4) (4, 5)) (not_ka h44 hij)
    · exact False.elim (not_same_col h15 hij (by decide))
  have h31 : (3, 1) ∈ T := by
    have hp3 : ∃ p ∈ T, example1TreeParkFn p = 3 := by
      rcases Finset.card_pos.mp (by rw [hT.2 3]; omega) with ⟨p, hp⟩
      exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    rcases hp3 with ⟨⟨i, j⟩, hij, hpk3⟩
    fin_cases i <;> fin_cases j <;> simp [example1TreeParkFn] at hpk3
    · exact False.elim (not_same_row h23 hij (by decide))
    · exact False.elim (not_same_row h23 hij (by decide))
    · exact hij
    · exact absurd (by decide : isKingAdj (2, 3) (3, 2)) (not_ka h23 hij)
  have h52 : (5, 2) ∈ T := by
    have hp4 : ∃ p ∈ T, example1TreeParkFn p = 4 := by
      rcases Finset.card_pos.mp (by rw [hT.2 4]; omega) with ⟨p, hp⟩
      exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    rcases hp4 with ⟨⟨i, j⟩, hij, hpk4⟩
    fin_cases i <;> fin_cases j <;> simp [example1TreeParkFn] at hpk4
    · exact absurd (by decide : isKingAdj (3, 1) (4, 2)) (not_ka h31 hij)
    · exact absurd (by decide : isKingAdj (4, 4) (4, 3)) (not_ka h44 hij)
    · exact hij
    · exact False.elim (not_same_col h23 hij (by decide))
  have hsub_sol : example1Tree6x6Solution ⊆ T := by
    intro p hp; simp only [example1Tree6x6Solution, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h00
    · exact h15
    · exact h23
    · exact h31
    · exact h44
    · exact h52
  exact (Finset.eq_of_subset_of_card_le hsub_sol
    (by rw [hT.1.card_eq_mul_cols]; decide)).symm

/-- `example1Tree6x6` has a unique solution, namely `example1Tree6x6Solution`. -/
theorem example1Tree6x6_hasUniqueSolution : example1Tree6x6.HasUniqueSolution :=
  ⟨example1Tree6x6Solution, example1Tree6x6_isValidSolution,
    fun T hT ↦ example1TreeParkFn_unique T hT⟩

private lemma induce_step {k : Fin 6} (p q : Square 6 6)
    (hp : example1TreeParkFn p = k) (hq : example1TreeParkFn q = k)
    (hadj : isOrthAdj p q) :
    ((gridGraph 6 6).induce {x | example1TreeParkFn x = k}).Reachable ⟨p, hp⟩ ⟨q, hq⟩ :=
  SimpleGraph.Adj.reachable hadj

private lemma example1TreeParkFn_connected (k : Fin 6) :
    ((gridGraph 6 6).induce {p | example1TreeParkFn p = k}).Connected := by
  fin_cases k
  · change ((gridGraph 6 6).induce {p | example1TreeParkFn p = 0}).Connected
    have hsub0 : ∀ a : {x : Square 6 6 // example1TreeParkFn x = 0},
        ((gridGraph 6 6).induce {x | example1TreeParkFn x = 0}).Reachable ⟨(0, 0), rfl⟩ a := by
      rintro ⟨⟨i, j⟩, ha⟩
      fin_cases i <;> fin_cases j <;> simp [example1TreeParkFn] at ha
      · exact SimpleGraph.Reachable.refl _
      · exact induce_step (0, 0) (0, 1) rfl rfl (by decide)
      · exact (induce_step (0, 0) (0, 1) rfl rfl (by decide)).trans
          (induce_step (0, 1) (0, 2) rfl rfl (by decide))
      · exact ((induce_step (0, 0) (0, 1) rfl rfl (by decide)).trans
          (induce_step (0, 1) (0, 2) rfl rfl (by decide))).trans
          (induce_step (0, 2) (0, 3) rfl rfl (by decide))
      · exact (((induce_step (0, 0) (0, 1) rfl rfl (by decide)).trans
          (induce_step (0, 1) (0, 2) rfl rfl (by decide))).trans
          (induce_step (0, 2) (0, 3) rfl rfl (by decide))).trans
          (induce_step (0, 3) (0, 4) rfl rfl (by decide))
      · exact ((((induce_step (0, 0) (0, 1) rfl rfl (by decide)).trans
          (induce_step (0, 1) (0, 2) rfl rfl (by decide))).trans
          (induce_step (0, 2) (0, 3) rfl rfl (by decide))).trans
          (induce_step (0, 3) (0, 4) rfl rfl (by decide))).trans
          (induce_step (0, 4) (0, 5) rfl rfl (by decide))
      · exact induce_step (0, 0) (1, 0) rfl rfl (by decide)
      · exact (induce_step (0, 0) (1, 0) rfl rfl (by decide)).trans
          (induce_step (1, 0) (1, 1) rfl rfl (by decide))
      · exact ((induce_step (0, 0) (1, 0) rfl rfl (by decide)).trans
          (induce_step (1, 0) (1, 1) rfl rfl (by decide))).trans
          (induce_step (1, 1) (1, 2) rfl rfl (by decide))
      · exact (((induce_step (0, 0) (1, 0) rfl rfl (by decide)).trans
          (induce_step (1, 0) (1, 1) rfl rfl (by decide))).trans
          (induce_step (1, 1) (1, 2) rfl rfl (by decide))).trans
          (induce_step (1, 2) (1, 3) rfl rfl (by decide))
      · exact (induce_step (0, 0) (1, 0) rfl rfl (by decide)).trans
          (induce_step (1, 0) (2, 0) rfl rfl (by decide))
      · exact ((induce_step (0, 0) (1, 0) rfl rfl (by decide)).trans
          (induce_step (1, 0) (2, 0) rfl rfl (by decide))).trans
          (induce_step (2, 0) (3, 0) rfl rfl (by decide))
      · exact (((induce_step (0, 0) (1, 0) rfl rfl (by decide)).trans
          (induce_step (1, 0) (2, 0) rfl rfl (by decide))).trans
          (induce_step (2, 0) (3, 0) rfl rfl (by decide))).trans
          (induce_step (3, 0) (4, 0) rfl rfl (by decide))
      · exact ((((induce_step (0, 0) (1, 0) rfl rfl (by decide)).trans
          (induce_step (1, 0) (2, 0) rfl rfl (by decide))).trans
          (induce_step (2, 0) (3, 0) rfl rfl (by decide))).trans
          (induce_step (3, 0) (4, 0) rfl rfl (by decide))).trans
          (induce_step (4, 0) (4, 1) rfl rfl (by decide))
      · exact ((((induce_step (0, 0) (1, 0) rfl rfl (by decide)).trans
          (induce_step (1, 0) (2, 0) rfl rfl (by decide))).trans
          (induce_step (2, 0) (3, 0) rfl rfl (by decide))).trans
          (induce_step (3, 0) (4, 0) rfl rfl (by decide))).trans
          (induce_step (4, 0) (5, 0) rfl rfl (by decide))
      · exact (((((induce_step (0, 0) (1, 0) rfl rfl (by decide)).trans
          (induce_step (1, 0) (2, 0) rfl rfl (by decide))).trans
          (induce_step (2, 0) (3, 0) rfl rfl (by decide))).trans
          (induce_step (3, 0) (4, 0) rfl rfl (by decide))).trans
          (induce_step (4, 0) (5, 0) rfl rfl (by decide))).trans
          (induce_step (5, 0) (5, 1) rfl rfl (by decide))
    have : Nonempty {x : Square 6 6 // example1TreeParkFn x = 0} := ⟨⟨(0, 0), rfl⟩⟩
    exact ⟨fun p q ↦ (hsub0 p).symm.trans (hsub0 q)⟩
  · change ((gridGraph 6 6).induce {p | example1TreeParkFn p = 1}).Connected
    have hsub1 : ∀ a : {x : Square 6 6 // example1TreeParkFn x = 1},
        ((gridGraph 6 6).induce {x | example1TreeParkFn x = 1}).Reachable ⟨(1, 5), rfl⟩ a := by
      rintro ⟨⟨i, j⟩, ha⟩
      fin_cases i <;> fin_cases j <;> simp [example1TreeParkFn] at ha
      exact SimpleGraph.Reachable.refl _
    have : Nonempty {x : Square 6 6 // example1TreeParkFn x = 1} := ⟨⟨(1, 5), rfl⟩⟩
    exact ⟨fun p q ↦ (hsub1 p).symm.trans (hsub1 q)⟩
  · change ((gridGraph 6 6).induce {p | example1TreeParkFn p = 2}).Connected
    have hsub2 : ∀ a : {x : Square 6 6 // example1TreeParkFn x = 2},
        ((gridGraph 6 6).induce {x | example1TreeParkFn x = 2}).Reachable ⟨(1, 4), rfl⟩ a := by
      rintro ⟨⟨i, j⟩, ha⟩
      fin_cases i <;> fin_cases j <;> simp [example1TreeParkFn] at ha
      · exact SimpleGraph.Reachable.refl _
      · exact (induce_step (1, 4) (2, 4) rfl rfl (by decide)).trans
          (induce_step (2, 4) (2, 3) rfl rfl (by decide))
      · exact induce_step (1, 4) (2, 4) rfl rfl (by decide)
      · exact (induce_step (1, 4) (2, 4) rfl rfl (by decide)).trans
          (induce_step (2, 4) (2, 5) rfl rfl (by decide))
      · exact ((induce_step (1, 4) (2, 4) rfl rfl (by decide)).trans
          (induce_step (2, 4) (3, 4) rfl rfl (by decide))).trans
          (induce_step (3, 4) (3, 3) rfl rfl (by decide))
      · exact (induce_step (1, 4) (2, 4) rfl rfl (by decide)).trans
          (induce_step (2, 4) (3, 4) rfl rfl (by decide))
      · exact ((induce_step (1, 4) (2, 4) rfl rfl (by decide)).trans
          (induce_step (2, 4) (3, 4) rfl rfl (by decide))).trans
          (induce_step (3, 4) (3, 5) rfl rfl (by decide))
      · exact (((induce_step (1, 4) (2, 4) rfl rfl (by decide)).trans
          (induce_step (2, 4) (3, 4) rfl rfl (by decide))).trans
          (induce_step (3, 4) (3, 5) rfl rfl (by decide))).trans
          (induce_step (3, 5) (4, 5) rfl rfl (by decide))
      · exact ((((induce_step (1, 4) (2, 4) rfl rfl (by decide)).trans
          (induce_step (2, 4) (3, 4) rfl rfl (by decide))).trans
          (induce_step (3, 4) (3, 5) rfl rfl (by decide))).trans
          (induce_step (3, 5) (4, 5) rfl rfl (by decide))).trans
          (induce_step (4, 5) (5, 5) rfl rfl (by decide))
    have : Nonempty {x : Square 6 6 // example1TreeParkFn x = 2} := ⟨⟨(1, 4), rfl⟩⟩
    exact ⟨fun p q ↦ (hsub2 p).symm.trans (hsub2 q)⟩
  · change ((gridGraph 6 6).induce {p | example1TreeParkFn p = 3}).Connected
    have hsub3 : ∀ a : {x : Square 6 6 // example1TreeParkFn x = 3},
        ((gridGraph 6 6).induce {x | example1TreeParkFn x = 3}).Reachable ⟨(2, 1), rfl⟩ a := by
      rintro ⟨⟨i, j⟩, ha⟩
      fin_cases i <;> fin_cases j <;> simp [example1TreeParkFn] at ha
      · exact SimpleGraph.Reachable.refl _
      · exact induce_step (2, 1) (2, 2) rfl rfl (by decide)
      · exact induce_step (2, 1) (3, 1) rfl rfl (by decide)
      · exact (induce_step (2, 1) (3, 1) rfl rfl (by decide)).trans
          (induce_step (3, 1) (3, 2) rfl rfl (by decide))
    have : Nonempty {x : Square 6 6 // example1TreeParkFn x = 3} := ⟨⟨(2, 1), rfl⟩⟩
    exact ⟨fun p q ↦ (hsub3 p).symm.trans (hsub3 q)⟩
  · change ((gridGraph 6 6).induce {p | example1TreeParkFn p = 4}).Connected
    have hsub4 : ∀ a : {x : Square 6 6 // example1TreeParkFn x = 4},
        ((gridGraph 6 6).induce {x | example1TreeParkFn x = 4}).Reachable ⟨(4, 2), rfl⟩ a := by
      rintro ⟨⟨i, j⟩, ha⟩
      fin_cases i <;> fin_cases j <;> simp [example1TreeParkFn] at ha
      · exact SimpleGraph.Reachable.refl _
      · exact induce_step (4, 2) (4, 3) rfl rfl (by decide)
      · exact induce_step (4, 2) (5, 2) rfl rfl (by decide)
      · exact (induce_step (4, 2) (5, 2) rfl rfl (by decide)).trans
          (induce_step (5, 2) (5, 3) rfl rfl (by decide))
    have : Nonempty {x : Square 6 6 // example1TreeParkFn x = 4} := ⟨⟨(4, 2), rfl⟩⟩
    exact ⟨fun p q ↦ (hsub4 p).symm.trans (hsub4 q)⟩
  · change ((gridGraph 6 6).induce {p | example1TreeParkFn p = 5}).Connected
    have hsub5 : ∀ a : {x : Square 6 6 // example1TreeParkFn x = 5},
        ((gridGraph 6 6).induce {x | example1TreeParkFn x = 5}).Reachable ⟨(4, 4), rfl⟩ a := by
      rintro ⟨⟨i, j⟩, ha⟩
      fin_cases i <;> fin_cases j <;> simp [example1TreeParkFn] at ha
      · exact SimpleGraph.Reachable.refl _
      · exact induce_step (4, 4) (5, 4) rfl rfl (by decide)
    have : Nonempty {x : Square 6 6 // example1TreeParkFn x = 5} := ⟨⟨(4, 4), rfl⟩⟩
    exact ⟨fun p q ↦ (hsub5 p).symm.trans (hsub5 q)⟩

/-- Every park of `example1Tree6x6` is grid-contiguous. -/
theorem example1Tree6x6_isContiguous : example1Tree6x6.IsContiguous :=
  example1TreeParkFn_connected

end Papers.arxiv_2411_02251
