module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul G. Beckman, Michael O’Neil, "A
   Nonuniform Fast Hankel Transform", arXiv:2411.09583, https://arxiv.org/abs/2411.09583, DOI:
   https://doi.org/10.1137/25m1796758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rectangular Matrix Block Geometry and Space-Frequency Products

Core definitions and disjointness bounds for adaptive rectangular submatrix blocks, subdivision
outputs, space-frequency products, and the positive part of the logarithm (`max 0 (Real.log u)`).

## Main declarations

* `IndexBlock`: Nonempty rectangular index subblock `[rowStart, rowEnd) × [colStart, colEnd)`
  within an `m × n` matrix, with row/column/rectangle disjointness and total size bounds.
* `SplitOutcome`, `SubdivisionResult`: Single-box and level-indexed adaptive subdivision outputs.
* `spaceFreqProduct`, `totalSpaceFreq`, `posLog`: Space-frequency areas and clamped logarithm.

## Source correspondence

* `src/overview.tex` (lines 39–52), `src/methods.tex` (lines 9–43, 96–100, 134–166), and
  `src/subdiv-algo.tex` (lines 1–14) of `arXiv:2411.09583`.
-/

namespace Papers.arxiv_2411_09583

public section

/-! ## Rectangular Submatrix Index Blocks -/

/-- Nonempty rectangular submatrix block `[rowStart, rowEnd) × [colStart, colEnd)` in `m × n`. -/
@[ext]
structure IndexBlock (m n : ℕ) where
  /-- Inclusive lower row bound. -/
  rowStart : ℕ
  /-- Exclusive upper row bound. -/
  rowEnd : ℕ
  /-- Inclusive lower column bound. -/
  colStart : ℕ
  /-- Exclusive upper column bound. -/
  colEnd : ℕ
  /-- Nonemptiness of the row interval. -/
  hRow : rowStart < rowEnd
  /-- Row upper bound within `m`. -/
  hRowMax : rowEnd ≤ m
  /-- Nonemptiness of the column interval. -/
  hCol : colStart < colEnd
  /-- Column upper bound within `n`. -/
  hColMax : colEnd ≤ n
  deriving DecidableEq

namespace IndexBlock

/-- Number of rows in an `IndexBlock`. -/
def numRows {m n : ℕ} (b : IndexBlock m n) : ℕ := b.rowEnd - b.rowStart
@[simp] theorem numRows_def {m n : ℕ} (b : IndexBlock m n) :
    b.numRows = b.rowEnd - b.rowStart := by rfl

/-- Number of columns in an `IndexBlock`. -/
def numCols {m n : ℕ} (b : IndexBlock m n) : ℕ := b.colEnd - b.colStart
@[simp] theorem numCols_def {m n : ℕ} (b : IndexBlock m n) :
    b.numCols = b.colEnd - b.colStart := by rfl

/-- Entry count `numRows * numCols` of an `IndexBlock`. -/
def area {m n : ℕ} (b : IndexBlock m n) : ℕ := b.numRows * b.numCols
@[simp] theorem area_def {m n : ℕ} (b : IndexBlock m n) :
    b.area = b.numRows * b.numCols := by rfl

/-- Every `IndexBlock` has at least one row. -/
theorem numRows_pos {m n : ℕ} (b : IndexBlock m n) : 0 < b.numRows := by
  have := b.hRow; rw [numRows_def]; omega

/-- Every `IndexBlock` has at least one column. -/
theorem numCols_pos {m n : ℕ} (b : IndexBlock m n) : 0 < b.numCols := by
  have := b.hCol; rw [numCols_def]; omega

/-- Every `IndexBlock` has positive entry area. -/
theorem area_pos {m n : ℕ} (b : IndexBlock m n) : 0 < b.area := by
  rw [area_def]; exact Nat.mul_pos b.numRows_pos b.numCols_pos

/-- Smallest row index of `b` in `Fin m`. -/
def firstRow {m n : ℕ} (b : IndexBlock m n) : Fin m :=
  ⟨b.rowStart, lt_of_lt_of_le b.hRow b.hRowMax⟩
@[simp] theorem firstRow_val {m n : ℕ} (b : IndexBlock m n) :
    (b.firstRow : ℕ) = b.rowStart := by rfl

/-- Largest row index of `b` in `Fin m`. -/
def lastRow {m n : ℕ} (b : IndexBlock m n) : Fin m :=
  ⟨b.rowEnd - 1,
    Nat.lt_of_lt_of_le (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) b.hRow) Nat.zero_lt_one)
      b.hRowMax⟩
@[simp] theorem lastRow_val {m n : ℕ} (b : IndexBlock m n) :
    (b.lastRow : ℕ) = b.rowEnd - 1 := by rfl

/-- Smallest column index of `b` in `Fin n`. -/
def firstCol {m n : ℕ} (b : IndexBlock m n) : Fin n :=
  ⟨b.colStart, lt_of_lt_of_le b.hCol b.hColMax⟩
@[simp] theorem firstCol_val {m n : ℕ} (b : IndexBlock m n) :
    (b.firstCol : ℕ) = b.colStart := by rfl

/-- Largest column index of `b` in `Fin n`. -/
def lastCol {m n : ℕ} (b : IndexBlock m n) : Fin n :=
  ⟨b.colEnd - 1,
    Nat.lt_of_lt_of_le (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) b.hCol) Nat.zero_lt_one)
      b.hColMax⟩
@[simp] theorem lastCol_val {m n : ℕ} (b : IndexBlock m n) :
    (b.lastCol : ℕ) = b.colEnd - 1 := by rfl

/-- Row bounds satisfy `firstRow ≤ lastRow`. -/
theorem firstRow_le_lastRow {m n : ℕ} (b : IndexBlock m n) : b.firstRow ≤ b.lastRow := by
  change b.rowStart ≤ b.rowEnd - 1; have := b.hRow; omega

/-- Column bounds satisfy `firstCol ≤ lastCol`. -/
theorem firstCol_le_lastCol {m n : ℕ} (b : IndexBlock m n) : b.firstCol ≤ b.lastCol := by
  change b.colStart ≤ b.colEnd - 1; have := b.hCol; omega

/-- Row membership predicate `b.rowStart ≤ j < b.rowEnd`. -/
def memRow {m n : ℕ} (b : IndexBlock m n) (j : Fin m) : Prop :=
  b.rowStart ≤ (j : ℕ) ∧ (j : ℕ) < b.rowEnd
@[simp] theorem memRow_iff {m n : ℕ} (b : IndexBlock m n) (j : Fin m) :
    b.memRow j ↔ b.rowStart ≤ (j : ℕ) ∧ (j : ℕ) < b.rowEnd := by rfl

/-- Column membership predicate `b.colStart ≤ k < b.colEnd`. -/
def memCol {m n : ℕ} (b : IndexBlock m n) (k : Fin n) : Prop :=
  b.colStart ≤ (k : ℕ) ∧ (k : ℕ) < b.colEnd
@[simp] theorem memCol_iff {m n : ℕ} (b : IndexBlock m n) (k : Fin n) :
    b.memCol k ↔ b.colStart ≤ (k : ℕ) ∧ (k : ℕ) < b.colEnd := by rfl

/-- Matrix-entry membership `(j, k) ∈ b`. -/
def mem {m n : ℕ} (b : IndexBlock m n) (p : Fin m × Fin n) : Prop := b.memRow p.1 ∧ b.memCol p.2

/-- Membership instance for `(Fin m × Fin n)` in `IndexBlock m n`. -/
instance instMembershipIndexBlock {m n : ℕ} :
    Membership (Fin m × Fin n) (IndexBlock m n) where mem := IndexBlock.mem

@[simp] theorem mem_iff {m n : ℕ} (b : IndexBlock m n) (p : Fin m × Fin n) :
    p ∈ b ↔ (b.rowStart ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < b.rowEnd) ∧
      (b.colStart ≤ (p.2 : ℕ) ∧ (p.2 : ℕ) < b.colEnd) := by rfl

/-- Decidable membership on `IndexBlock m n`. -/
instance instDecidableMemIndexBlock {m n : ℕ} (b : IndexBlock m n) (p : Fin m × Fin n) :
    Decidable (p ∈ b) :=
  decidable_of_iff
    ((b.rowStart ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < b.rowEnd) ∧
      (b.colStart ≤ (p.2 : ℕ) ∧ (p.2 : ℕ) < b.colEnd))
    (mem_iff b p).symm

/-- Full `m × n` matrix index block for positive `m` and `n`. -/
def fullBlock {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : IndexBlock m n where
  rowStart := 0; rowEnd := m; colStart := 0; colEnd := n
  hRow := hm; hRowMax := le_rfl; hCol := hn; hColMax := le_rfl

@[simp] theorem rowStart_full {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (fullBlock hm hn).rowStart = 0 := by rfl
@[simp] theorem rowEnd_full {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (fullBlock hm hn).rowEnd = m := by rfl
@[simp] theorem colStart_full {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (fullBlock hm hn).colStart = 0 := by rfl
@[simp] theorem colEnd_full {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (fullBlock hm hn).colEnd = n := by rfl

/-- Row count of `fullBlock` is `m`. -/
theorem numRows_full {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : (fullBlock hm hn).numRows = m := by simp

/-- Column count of `fullBlock` is `n`. -/
theorem numCols_full {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : (fullBlock hm hn).numCols = n := by simp

/-- Every entry belongs to `fullBlock`. -/
theorem mem_fullBlock {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (p : Fin m × Fin n) :
    p ∈ fullBlock hm hn := by simp [p.1.isLt, p.2.isLt]

/-- Containment predicate `b₁ ⊆ b₂` for index blocks. -/
def SubBlock {m n : ℕ} (b₁ b₂ : IndexBlock m n) : Prop :=
  b₂.rowStart ≤ b₁.rowStart ∧ b₁.rowEnd ≤ b₂.rowEnd ∧
    b₂.colStart ≤ b₁.colStart ∧ b₁.colEnd ≤ b₂.colEnd

theorem subBlock_def {m n : ℕ} (b₁ b₂ : IndexBlock m n) : SubBlock b₁ b₂ ↔
    b₂.rowStart ≤ b₁.rowStart ∧ b₁.rowEnd ≤ b₂.rowEnd ∧
      b₂.colStart ≤ b₁.colStart ∧ b₁.colEnd ≤ b₂.colEnd := by rfl

/-- Reflexivity of `SubBlock`. -/
theorem subBlock_refl {m n : ℕ} (b : IndexBlock m n) : SubBlock b b :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- Transitivity of `SubBlock`. -/
theorem subBlock_trans {m n : ℕ} {b₁ b₂ b₃ : IndexBlock m n}
    (h₁ : SubBlock b₁ b₂) (h₂ : SubBlock b₂ b₃) : SubBlock b₁ b₃ :=
  ⟨le_trans h₂.1 h₁.1, le_trans h₁.2.1 h₂.2.1,
    le_trans h₂.2.2.1 h₁.2.2.1, le_trans h₁.2.2.2 h₂.2.2.2⟩

/-- Row-interval disjointness predicate for `IndexBlock`. -/
def RowDisjoint {m n : ℕ} (b₁ b₂ : IndexBlock m n) : Prop :=
  b₁.rowEnd ≤ b₂.rowStart ∨ b₂.rowEnd ≤ b₁.rowStart

theorem rowDisjoint_def {m n : ℕ} (b₁ b₂ : IndexBlock m n) :
    RowDisjoint b₁ b₂ ↔ b₁.rowEnd ≤ b₂.rowStart ∨ b₂.rowEnd ≤ b₁.rowStart := by rfl

/-- Symmetry of `RowDisjoint`. -/
theorem rowDisjoint_symm {m n : ℕ} {b₁ b₂ : IndexBlock m n}
    (h : RowDisjoint b₁ b₂) : RowDisjoint b₂ b₁ := h.symm

/-- Column-interval disjointness predicate for `IndexBlock`. -/
def ColDisjoint {m n : ℕ} (b₁ b₂ : IndexBlock m n) : Prop :=
  b₁.colEnd ≤ b₂.colStart ∨ b₂.colEnd ≤ b₁.colStart

theorem colDisjoint_def {m n : ℕ} (b₁ b₂ : IndexBlock m n) :
    ColDisjoint b₁ b₂ ↔ b₁.colEnd ≤ b₂.colStart ∨ b₂.colEnd ≤ b₁.colStart := by rfl

/-- Symmetry of `ColDisjoint`. -/
theorem colDisjoint_symm {m n : ℕ} {b₁ b₂ : IndexBlock m n}
    (h : ColDisjoint b₁ b₂) : ColDisjoint b₂ b₁ := h.symm

/-- Rectangle disjointness predicate `RowDisjoint ∨ ColDisjoint`. -/
def RectDisjoint {m n : ℕ} (b₁ b₂ : IndexBlock m n) : Prop :=
  RowDisjoint b₁ b₂ ∨ ColDisjoint b₁ b₂

theorem rectDisjoint_def {m n : ℕ} (b₁ b₂ : IndexBlock m n) :
    RectDisjoint b₁ b₂ ↔ RowDisjoint b₁ b₂ ∨ ColDisjoint b₁ b₂ := by rfl

/-- Symmetry of `RectDisjoint`. -/
theorem rectDisjoint_symm {m n : ℕ} {b₁ b₂ : IndexBlock m n}
    (h : RectDisjoint b₁ b₂) : RectDisjoint b₂ b₁ := h.imp rowDisjoint_symm colDisjoint_symm

/-- Disjointness of blocks is equivalent to disjointness of entry sets. -/
theorem rectDisjoint_iff_disjoint_mem {m n : ℕ} (b₁ b₂ : IndexBlock m n) :
    RectDisjoint b₁ b₂ ↔ ∀ p : Fin m × Fin n, ¬ (p ∈ b₁ ∧ p ∈ b₂) := by
  rw [rectDisjoint_def, rowDisjoint_def, colDisjoint_def]; constructor
  · intro h p ⟨hp₁, hp₂⟩; rw [mem_iff] at hp₁ hp₂; rcases h with (h1 | h1) | (h1 | h1) <;> omega
  · intro h; by_contra hnot; simp only [not_or, not_le] at hnot
    have hj : max b₁.rowStart b₂.rowStart < m := by have := b₁.hRowMax; have := b₂.hRowMax; omega
    have hk : max b₁.colStart b₂.colStart < n := by have := b₁.hColMax; have := b₂.hColMax; omega
    have := b₁.hRow; have := b₂.hRow; have := b₁.hCol; have := b₂.hCol
    exact h (⟨max b₁.rowStart b₂.rowStart, hj⟩, ⟨max b₁.colStart b₂.colStart, hk⟩)
      (by simp; omega)

/-- Sub-blocks inherit row disjointness from their containers. -/
theorem rowDisjoint_of_subBlock {m n : ℕ} {a₁ a₂ b₁ b₂ : IndexBlock m n}
    (ha : SubBlock a₁ b₁) (hb : SubBlock a₂ b₂) (h : RowDisjoint b₁ b₂) : RowDisjoint a₁ a₂ :=
  h.elim (fun h12 ↦ Or.inl (le_trans ha.2.1 (le_trans h12 hb.1)))
    fun h21 ↦ Or.inr (le_trans hb.2.1 (le_trans h21 ha.1))

/-- Sub-blocks inherit column disjointness from their containers. -/
theorem colDisjoint_of_subBlock {m n : ℕ} {a₁ a₂ b₁ b₂ : IndexBlock m n}
    (ha : SubBlock a₁ b₁) (hb : SubBlock a₂ b₂) (h : ColDisjoint b₁ b₂) : ColDisjoint a₁ a₂ :=
  h.elim (fun h12 ↦ Or.inl (le_trans ha.2.2.2 (le_trans h12 hb.2.2.1)))
    fun h21 ↦ Or.inr (le_trans hb.2.2.2 (le_trans h21 ha.2.2.1))

/-- Sub-blocks inherit rectangle disjointness from their containers. -/
theorem rectDisjoint_of_subBlock {m n : ℕ} {a₁ a₂ b₁ b₂ : IndexBlock m n}
    (ha : SubBlock a₁ b₁) (hb : SubBlock a₂ b₂) (h : RectDisjoint b₁ b₂) : RectDisjoint a₁ a₂ :=
  h.imp (rowDisjoint_of_subBlock ha hb) (colDisjoint_of_subBlock ha hb)

private lemma sum_ico_card_le {ι : Type*} (lo hi : ι → ℕ) :
    ∀ (L : List ι) (S : Finset ℕ), (∀ x ∈ L, Finset.Ico (lo x) (hi x) ⊆ S) →
      L.Pairwise (fun x y ↦ hi x ≤ lo y ∨ hi y ≤ lo x) →
      (L.map (fun x ↦ hi x - lo x)).sum ≤ S.card
  | [], _, _, _ => Nat.zero_le _
  | x :: L, S, hsub, hpw => by
    rw [List.pairwise_cons] at hpw
    have hL : (L.map (fun y ↦ hi y - lo y)).sum ≤ (S \ Finset.Ico (lo x) (hi x)).card := by
      refine sum_ico_card_le lo hi L _ (fun y hy ↦ Finset.subset_sdiff.mpr
        ⟨hsub y (by simp [hy]), Finset.disjoint_left.mpr fun k hky hkx ↦ ?_⟩) hpw.2
      simp only [Finset.mem_Ico] at hky hkx; rcases hpw.1 y hy with hxy | hyx <;> omega
    have hcard := Finset.card_sdiff_add_card_eq_card (hsub x (by simp))
    rw [Nat.card_Ico] at hcard; simp only [List.map_cons, List.sum_cons]; omega

/-- Pairwise row-disjoint blocks have total row count at most `m`. -/
theorem sum_numRows_le_of_pairwise_rowDisjoint {m n : ℕ} {L : List (IndexBlock m n)}
    (hpw : L.Pairwise RowDisjoint) : (L.map numRows).sum ≤ m := by
  have hcard : L.map numRows = L.map (fun b ↦ b.rowEnd - b.rowStart) := by congr 1
  rw [hcard]; simpa using sum_ico_card_le rowStart rowEnd L (Finset.range m)
    (fun b _ k hk ↦ by
      simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; exact lt_of_lt_of_le hk.2 b.hRowMax)
    (hpw.imp fun h ↦ by rwa [rowDisjoint_def] at h)

/-- Pairwise column-disjoint blocks have total column count at most `n`. -/
theorem sum_numCols_le_of_pairwise_colDisjoint {m n : ℕ} {L : List (IndexBlock m n)}
    (hpw : L.Pairwise ColDisjoint) : (L.map numCols).sum ≤ n := by
  have hcard : L.map numCols = L.map (fun b ↦ b.colEnd - b.colStart) := by congr 1
  rw [hcard]; simpa using sum_ico_card_le colStart colEnd L (Finset.range n)
    (fun b _ k hk ↦ by
      simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; exact lt_of_lt_of_le hk.2 b.hColMax)
    (hpw.imp fun h ↦ by rwa [colDisjoint_def] at h)

private lemma length_le_sum_pos {α : Type*} (f : α → ℕ) (hf : ∀ a, 0 < f a) :
    ∀ L : List α, L.length ≤ (L.map f).sum
  | [] => Nat.zero_le _
  | a :: as => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := hf a; have := length_le_sum_pos f hf as; omega

/-- Pairwise row-and-column-disjoint blocks have count at most `min m n`. -/
theorem length_le_min_of_pairwise_rowColDisjoint {m n : ℕ} {L : List (IndexBlock m n)}
    (hpw : L.Pairwise (fun b₁ b₂ ↦ RowDisjoint b₁ b₂ ∧ ColDisjoint b₁ b₂)) : L.length ≤ min m n :=
  le_min (le_trans (length_le_sum_pos numRows numRows_pos L)
    (sum_numRows_le_of_pairwise_rowDisjoint (hpw.imp fun h ↦ h.1)))
    (le_trans (length_le_sum_pos numCols numCols_pos L)
      (sum_numCols_le_of_pairwise_colDisjoint (hpw.imp fun h ↦ h.2)))

end IndexBlock

/-! ## Subdivision Outcomes and Space-Frequency Products -/

/-- Single-box output of adaptive boundary splitting. -/
structure SplitOutcome (m n : ℕ) where
  /-- Newly certified local blocks. -/
  locs : List (IndexBlock m n)
  /-- Newly certified asymptotic blocks. -/
  asys : List (IndexBlock m n)
  /-- Small off-diagonal mixed blocks assigned to direct evaluation. -/
  directs : List (IndexBlock m n)
  /-- Remaining mixed blocks exceeding `minSize`. -/
  mixed : List (IndexBlock m n)

/-- Complete result of adaptive NUFHT matrix subdivision. -/
structure SubdivisionResult (m n : ℕ) where
  /-- Flat list of all local blocks. -/
  localBlocks : List (IndexBlock m n)
  /-- Flat list of all asymptotic blocks. -/
  asyBlocks : List (IndexBlock m n)
  /-- Flat list of all direct blocks. -/
  directBlocks : List (IndexBlock m n)
  /-- Active mixed blocks processed at level `ℓ`. -/
  activeAtLevel : ℕ → List (IndexBlock m n)
  /-- Local blocks emitted at level `ℓ`. -/
  localAtLevel : ℕ → List (IndexBlock m n)
  /-- Asymptotic blocks emitted at level `ℓ`. -/
  asyAtLevel : ℕ → List (IndexBlock m n)
  /-- Total number of subdivision levels. -/
  numLevels : ℕ

/-- Combined list of all local, asymptotic, and direct blocks in `res`. -/
def SubdivisionResult.allBlocks {m n : ℕ} (res : SubdivisionResult m n) :
    List (IndexBlock m n) :=
  res.localBlocks ++ res.asyBlocks ++ res.directBlocks

theorem SubdivisionResult.allBlocks_def {m n : ℕ} (res : SubdivisionResult m n) :
    res.allBlocks = res.localBlocks ++ res.asyBlocks ++ res.directBlocks := by rfl

/-- Space-frequency product `(ω b.lastRow - ω b.firstRow) * (r b.lastCol - r b.firstCol)`. -/
def spaceFreqProduct {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (b : IndexBlock m n) : ℝ :=
  (ω b.lastRow - ω b.firstRow) * (r b.lastCol - r b.firstCol)

@[simp] theorem spaceFreqProduct_def {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (b : IndexBlock m n) :
    spaceFreqProduct ω r b = (ω b.lastRow - ω b.firstRow) * (r b.lastCol - r b.firstCol) := by
  rfl

/-- Total space-frequency product of the full `m × n` matrix. -/
def totalSpaceFreq {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (hm : 0 < m) (hn : 0 < n) : ℝ :=
  spaceFreqProduct ω r (IndexBlock.fullBlock hm hn)

theorem totalSpaceFreq_def {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (hm : 0 < m) (hn : 0 < n) :
    totalSpaceFreq ω r hm hn = spaceFreqProduct ω r (IndexBlock.fullBlock hm hn) := by rfl

/-- Expanded endpoint formula for `totalSpaceFreq`. -/
theorem totalSpaceFreq_eq {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (hm : 0 < m) (hn : 0 < n) :
    totalSpaceFreq ω r hm hn =
      (ω ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ - ω ⟨0, hm⟩) *
        (r ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ - r ⟨0, hn⟩) := by rfl

/-- Nonnegativity of `spaceFreqProduct` for monotone `ω` and `r`. -/
theorem spaceFreqProduct_nonneg {m n : ℕ} {ω : Fin m → ℝ} {r : Fin n → ℝ}
    (hω : Monotone ω) (hr : Monotone r) (b : IndexBlock m n) : 0 ≤ spaceFreqProduct ω r b :=
  mul_nonneg (sub_nonneg.mpr (hω b.firstRow_le_lastRow))
    (sub_nonneg.mpr (hr b.firstCol_le_lastCol))

/-- Nonnegativity of `totalSpaceFreq` for monotone `ω` and `r`. -/
theorem totalSpaceFreq_nonneg {m n : ℕ} {ω : Fin m → ℝ} {r : Fin n → ℝ}
    (hω : Monotone ω) (hr : Monotone r) (hm : 0 < m) (hn : 0 < n) :
    0 ≤ totalSpaceFreq ω r hm hn := spaceFreqProduct_nonneg hω hr _

/-- Monotonicity of `spaceFreqProduct` under `SubBlock` for monotone `ω` and `r`. -/
theorem spaceFreqProduct_mono {m n : ℕ} {ω : Fin m → ℝ} {r : Fin n → ℝ}
    (hω : Monotone ω) (hr : Monotone r) {c b : IndexBlock m n} (hcb : IndexBlock.SubBlock c b) :
    spaceFreqProduct ω r c ≤ spaceFreqProduct ω r b := by
  rw [IndexBlock.subBlock_def] at hcb; rw [spaceFreqProduct_def, spaceFreqProduct_def]
  exact mul_le_mul (sub_le_sub (hω (Nat.sub_le_sub_right hcb.2.1 1)) (hω hcb.1))
    (sub_le_sub (hr (Nat.sub_le_sub_right hcb.2.2.2 1)) (hr hcb.2.2.1))
    (sub_nonneg.mpr (hr c.firstCol_le_lastCol)) (sub_nonneg.mpr (hω b.firstRow_le_lastRow))

/-- Positive part of the natural logarithm, `max 0 (Real.log u)`. -/
noncomputable def posLog (u : ℝ) : ℝ := max 0 (Real.log u)

@[simp] theorem posLog_def (u : ℝ) : posLog u = max 0 (Real.log u) := by rfl

/-- Nonnegativity of `posLog`. -/
theorem posLog_nonneg (u : ℝ) : 0 ≤ posLog u := by rw [posLog_def]; exact le_max_left 0 _

/-- Monotonicity of `posLog` on `[0, ∞)`. -/
theorem posLog_mono_on {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : posLog x ≤ posLog y := by
  rw [posLog_def, posLog_def]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [Real.log_zero, max_self, le_max_iff, le_rfl, true_or]
  · exact max_le_max_left 0 (Real.log_le_log hx_pos hxy)

/-- Equivalence `posLog u = Real.log (max 1 u)` for `0 ≤ u`. -/
theorem posLog_eq_log_max_one {u : ℝ} (hu : 0 ≤ u) : posLog u = Real.log (max 1 u) := by
  rw [posLog_def]
  by_cases h1 : u ≤ 1
  · rw [max_eq_left h1, Real.log_one, max_eq_left (Real.log_nonpos hu h1)]
  · have h1lt : 1 ≤ u := le_of_not_ge h1
    rw [max_eq_right h1lt, max_eq_right (Real.log_nonneg h1lt)]

end

end Papers.arxiv_2411_09583
