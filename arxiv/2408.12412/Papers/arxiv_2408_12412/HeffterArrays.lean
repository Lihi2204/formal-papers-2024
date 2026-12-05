module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anita Pasotti, "More Heffter
   Spaces via finite fields", arXiv:2408.12412, https://arxiv.org/abs/2408.12412. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Buratti and Anita Pasotti,
"More Heffter Spaces via finite fields", arXiv:2408.12412 (v1),
https://arxiv.org/abs/2408.12412. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_12412/README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2408_12412.Defs

/-!
# Heffter Arrays, Equivalence with Degree-Two Heffter Spaces, and Density-One Characterization

Formalization of Heffter arrays $\mathrm{H}(n; k)$, their equivalence with $(kn, k; 2)$ Heffter
spaces, and the Steiner $2$-design characterization of density $\delta = 1$ from Section 1
(`\section{Introduction}`) of Marco Buratti and Anita Pasotti, *More Heffter Spaces via finite
fields* (`arXiv:2408.12412v1`).

## Main declarations

- **Heffter arrays (`HeffterArray`)**: `HeffterArray`, `HeffterArray.ext_cells`,
  `HeffterArray.transpose`, `HeffterArray.filledCells`, `HeffterArray.filledCellsEquivPoints`,
  `HeffterArray.card_points`, `HeffterArray.natCard_group`, `HeffterArray.le_of_pos`,
  `HeffterArray.rowBlock`, `HeffterArray.colBlock`, `HeffterArray.three_le_of_pos`,
  `HeffterArray.rowSystem`, `HeffterArray.colSystem`,
  `HeffterArray.orthogonal_rowSystem_colSystem`, `HeffterArray.toHeffterSpace`.
- **Equivalence with `(k * n, k; 2)` Heffter spaces**: `HeffterSpace.toHeffterArray`,
  `HeffterSpace.toHeffterArray_cells_eq_none_iff`, `HeffterSpace.toHeffterArray_cells_eq_some_iff`,
  `nonempty_heffterArray_iff_nonempty_heffterSpace_two`.
- **Steiner `2`-design characterization of density `1`**:
  `HeffterSpace.density_eq_one_iff_mul_pred_eq_pred`, `HeffterSpace.density_eq_one_iff`.

## Source correspondence

- Heffter arrays $\mathrm{H}(n; k)$ and equivalence with $(kn, k; 2)$ Heffter spaces, lines
  124–131 of `main.tex` (`arXiv:2408.12412v1`).
- Density $\delta = r(k - 1) / (v - 1)$ and Steiner $2$-design characterization of $\delta = 1$,
  lines 138–143 of `main.tex` (`arXiv:2408.12412v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_12412

open HalfSet IncidenceConfig

/-! ### 1. Heffter arrays `H(n; k)` -/

/-- A *Heffter array* $\mathrm{H}(n; k)$ over an additive abelian group `G` is an `n × n`
partially filled array `cells` with entries from a half-set `points ⊆ G` such that every element
of `points` appears in a unique cell of the array, no row is empty, and every row and every column
contains `k` filled cells whose entries sum to `0` in `G`. -/
@[ext] structure HeffterArray (G : Type*) [AddCommGroup G] (n k : ℕ) where
  /-- Partially filled `n × n` matrix, with `none` for empty cells and `some x` for filled cells. -/
  cells : Matrix (Fin n) (Fin n) (Option G)
  /-- Point set of the Heffter array, forming a half-set of `G`. -/
  points : Finset G
  /-- The point set `points` is a half-set of `G`. -/
  isHalfSet : IsHalfSet points
  /-- Every filled cell contains an element of `points`. -/
  entry_mem_points : ∀ (i j : Fin n) (x : G), cells i j = some x → x ∈ points
  /-- Every element of `G` occurs in at most one cell of `cells`. -/
  cells_inj : ∀ ⦃i₁ j₁ i₂ j₂ : Fin n⦄ ⦃x : G⦄,
    cells i₁ j₁ = some x → cells i₂ j₂ = some x → i₁ = i₂ ∧ j₁ = j₂
  /-- Every element of `points` occurs in some cell of `cells`. -/
  exists_cell_of_mem : ∀ x ∈ points, ∃ i j : Fin n, cells i j = some x
  /-- Every row contains at least one filled cell. -/
  row_nonempty : ∀ i : Fin n, ∃ j : Fin n, (cells i j).isSome
  /-- Every row contains exactly `k` filled cells. -/
  row_card : ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ (cells i j).isSome).card = k
  /-- Every column contains exactly `k` filled cells. -/
  col_card : ∀ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ (cells i j).isSome).card = k
  /-- The filled entries in every row sum to `0` in `G`. -/
  row_sum : ∀ i : Fin n, ∑ j : Fin n, (cells i j).getD 0 = 0
  /-- The filled entries in every column sum to `0` in `G`. -/
  col_sum : ∀ j : Fin n, ∑ i : Fin n, (cells i j).getD 0 = 0

namespace HeffterArray
section BasicAPI
variable {G : Type*} [AddCommGroup G] {n k : ℕ}

/-- Membership in `A.points` is equivalent to appearing as a filled entry of `A.cells`. -/
@[simp, grind =] theorem mem_points_iff (A : HeffterArray G n k) {x : G} :
    x ∈ A.points ↔ ∃ i j : Fin n, A.cells i j = some x :=
  ⟨fun hx ↦ A.exists_cell_of_mem x hx, fun ⟨i, j, hij⟩ ↦ A.entry_mem_points i j x hij⟩

/-- Two Heffter arrays with the same `cells` matrix are equal. -/
theorem ext_cells {A₁ A₂ : HeffterArray G n k} (h : A₁.cells = A₂.cells) : A₁ = A₂ := by
  refine HeffterArray.ext h ?_
  ext x; simp only [mem_points_iff, h]

/-- Zero never occurs in a cell of a Heffter array. -/
@[simp] theorem cells_ne_some_zero (A : HeffterArray G n k) (i j : Fin n) :
    A.cells i j ≠ some 0 :=
  fun h0 ↦ A.isHalfSet.zero_notMem (A.entry_mem_points i j 0 h0)

/-- When `1 ≤ n`, the number of filled cells per row satisfies `1 ≤ k`. -/
theorem one_le_of_pos (A : HeffterArray G n k) (hn : 1 ≤ n) : 1 ≤ k := by
  obtain ⟨j, hj⟩ := A.row_nonempty ⟨0, hn⟩
  rw [← A.row_card ⟨0, hn⟩]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- Every column of a Heffter array contains at least one filled cell. -/
theorem col_nonempty (A : HeffterArray G n k) (j : Fin n) :
    ∃ i : Fin n, (A.cells i j).isSome := by
  have hk : 0 < (Finset.univ.filter fun i : Fin n ↦ (A.cells i j).isSome).card := by
    rw [A.col_card j]
    exact A.one_le_of_pos (Nat.zero_le j.1 |>.trans_lt j.2)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hk
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Transpose of an `H(n; k)` Heffter array, swapping rows and columns on the same point set. -/
def transpose (A : HeffterArray G n k) : HeffterArray G n k where
  cells := A.cells.transpose
  points := A.points
  isHalfSet := A.isHalfSet
  entry_mem_points i j x hx := A.entry_mem_points j i x hx
  cells_inj _ _ _ _ _ h₁ h₂ := (A.cells_inj h₁ h₂).symm
  exists_cell_of_mem x hx := let ⟨i, j, h⟩ := A.exists_cell_of_mem x hx; ⟨j, i, h⟩
  row_nonempty := A.col_nonempty
  row_card := A.col_card
  col_card := A.row_card
  row_sum := A.col_sum
  col_sum := A.row_sum

/-- Cell `(i, j)` of `A.transpose` is `A.cells j i`. -/
@[simp] lemma transpose_cells (A : HeffterArray G n k) (i j : Fin n) :
    A.transpose.cells i j = A.cells j i := by rfl

/-- Point set of `A.transpose` equals `A.points`. -/
@[simp] lemma transpose_points (A : HeffterArray G n k) :
    A.transpose.points = A.points := by rfl

/-- When `1 ≤ n`, the row/column weight `k` of an `H(n; k)` Heffter array satisfies `k ≤ n`. -/
theorem le_of_pos (A : HeffterArray G n k) (hn : 1 ≤ n) : k ≤ n := by
  rw [← A.row_card ⟨0, hn⟩]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- The `Finset` of filled cell coordinates `(i, j)` in a Heffter array `A`. -/
def filledCells (A : HeffterArray G n k) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ (A.cells p.1 p.2).isSome

/-- Unfolded definition of `HeffterArray.filledCells`. -/
lemma filledCells_def (A : HeffterArray G n k) :
    A.filledCells = Finset.univ.filter fun p : Fin n × Fin n ↦ (A.cells p.1 p.2).isSome := by rfl

/-- Membership in `A.filledCells` holds iff the corresponding cell is `isSome`. -/
@[simp, grind =] lemma mem_filledCells_iff (A : HeffterArray G n k) {p : Fin n × Fin n} :
    p ∈ A.filledCells ↔ (A.cells p.1 p.2).isSome := by simp [filledCells_def]

/-- Total number of filled cells in an `H(n; k)` Heffter array is `k * n`. -/
@[simp] theorem card_filledCells (A : HeffterArray G n k) : A.filledCells.card = k * n := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin n × Fin n ↦ p.1) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ i : Fin n,
      (A.filledCells.filter fun p : Fin n × Fin n ↦ p.1 = i).card = k := by
    intro i
    refine (Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      fun j hj ↦ ?_).trans (A.row_card i)
    · obtain ⟨hmem, rfl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.mem_filledCells_iff.mp hmem⟩
    · obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨_, heq₁⟩ := Finset.mem_filter.mp hp₂
      exact Prod.ext heq₁.symm heq
    · exact ⟨(i, j), Finset.mem_filter.mpr ⟨A.mem_filledCells_iff.mpr
        (Finset.mem_filter.mp hj).2, rfl⟩, rfl⟩
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Canonical bijection between the filled cells of `A` and its half-set `A.points`. -/
noncomputable def filledCellsEquivPoints (A : HeffterArray G n k) :
    {p : Fin n × Fin n // (A.cells p.1 p.2).isSome} ≃ ↥A.points where
  toFun p := ⟨Option.get (A.cells p.1.1 p.1.2) p.2,
    A.entry_mem_points p.1.1 p.1.2 _ (Option.some_get p.2).symm⟩
  invFun x :=
    let h := A.exists_cell_of_mem x.1 x.2
    ⟨(h.choose, h.choose_spec.choose), by rw [h.choose_spec.choose_spec]; rfl⟩
  left_inv p := by
    ext1
    let x := Option.get (A.cells p.1.1 p.1.2) p.2
    have hx : x ∈ A.points := A.entry_mem_points p.1.1 p.1.2 x (Option.some_get p.2).symm
    have hinj := A.cells_inj (A.exists_cell_of_mem x hx).choose_spec.choose_spec
      (Option.some_get p.2).symm
    exact Prod.ext hinj.1 hinj.2
  right_inv x := by
    ext1
    exact Option.some.inj ((Option.some_get _).trans
      (A.exists_cell_of_mem x.1 x.2).choose_spec.choose_spec)

/-- Evaluation of `filledCellsEquivPoints` on a filled cell coordinate. -/
@[simp] lemma coe_filledCellsEquivPoints_apply (A : HeffterArray G n k)
    (p : {p : Fin n × Fin n // (A.cells p.1 p.2).isSome}) :
    ((A.filledCellsEquivPoints p) : G) = Option.get (A.cells p.1.1 p.1.2) p.2 := by rfl

/-- The point set of an `H(n; k)` Heffter array has cardinality `k * n`. -/
@[simp] theorem card_points (A : HeffterArray G n k) : A.points.card = k * n := by
  have hcard : Fintype.card ↥A.points =
      Fintype.card {p : Fin n × Fin n // (A.cells p.1 p.2).isSome} :=
    Fintype.card_congr A.filledCellsEquivPoints.symm
  have hsub : Fintype.card {p : Fin n × Fin n // (A.cells p.1 p.2).isSome} =
      Fintype.card ↥A.filledCells :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ A.mem_filledCells_iff.symm)
  rw [Fintype.card_coe] at hcard hsub
  rw [hcard, hsub, A.card_filledCells]

/-- The ambient abelian group of an `H(n; k)` Heffter array has order `2 * (k * n) + 1`. -/
theorem natCard_group (A : HeffterArray G n k) : Nat.card G = 2 * (k * n) + 1 := by
  rw [A.isHalfSet.natCard_eq, A.card_points]

/-! ### 2. Row and column blocks and orthogonal Heffter systems -/

private def rowIndices (A : HeffterArray G n k) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ (A.cells i j).isSome

private def rowEntryEmbedding (A : HeffterArray G n k) (i : Fin n) :
    ↥(rowIndices A i) ↪ G where
  toFun j := Option.get (A.cells i j.1) (Finset.mem_filter.mp j.2).2
  inj' j₁ j₂ h := by
    dsimp only at h
    have h₁ := (Option.some_get (Finset.mem_filter.mp j₁.2).2).symm
    have h₂ := (Option.some_get (Finset.mem_filter.mp j₂.2).2).symm
    rw [← h] at h₂
    exact Subtype.ext (A.cells_inj h₁ h₂).2

/-- The `i`-th row block of a Heffter array `A`, consisting of all entries in row `i`. -/
def rowBlock (A : HeffterArray G n k) (i : Fin n) : Finset G :=
  (rowIndices A i).attach.map (rowEntryEmbedding A i)

/-- The `j`-th column block of a Heffter array `A`, consisting of all entries in column `j`. -/
def colBlock (A : HeffterArray G n k) (j : Fin n) : Finset G :=
  A.transpose.rowBlock j

/-- Unfolded transpose relation for `HeffterArray.colBlock`. -/
lemma colBlock_def (A : HeffterArray G n k) (j : Fin n) :
    A.colBlock j = A.transpose.rowBlock j := by rfl

/-- An element `x` lies in `A.rowBlock i` iff `A.cells i j = some x` for some column `j`. -/
@[simp, grind =] theorem mem_rowBlock_iff (A : HeffterArray G n k) {i : Fin n} {x : G} :
    x ∈ A.rowBlock i ↔ ∃ j : Fin n, A.cells i j = some x := by
  simp only [rowBlock, Finset.mem_map, Finset.mem_attach, true_and, rowEntryEmbedding,
    Subtype.exists, rowIndices, Finset.mem_filter, Finset.mem_univ]
  exact ⟨fun ⟨j, hj, hget⟩ ↦ ⟨j, hget ▸ (Option.some_get hj).symm⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, by rw [hj]; rfl, by simp [hj]⟩⟩

/-- An element `x` lies in `A.colBlock j` iff `A.cells i j = some x` for some row `i`. -/
@[simp, grind =] theorem mem_colBlock_iff (A : HeffterArray G n k) {j : Fin n} {x : G} :
    x ∈ A.colBlock j ↔ ∃ i : Fin n, A.cells i j = some x := by
  rw [colBlock_def, mem_rowBlock_iff]; rfl

/-- An element `x` lies in both `A.rowBlock i` and `A.colBlock j` iff `A.cells i j = some x`. -/
theorem mem_rowBlock_and_mem_colBlock_iff (A : HeffterArray G n k)
    {i j : Fin n} {x : G} :
    (x ∈ A.rowBlock i ∧ x ∈ A.colBlock j) ↔ A.cells i j = some x := by
  rw [mem_rowBlock_iff, mem_colBlock_iff]
  refine ⟨fun ⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩ ↦ ?_, fun h ↦ ⟨⟨j, h⟩, ⟨i, h⟩⟩⟩
  obtain ⟨rfl, rfl⟩ := A.cells_inj hj' hi'
  exact hj'

/-- Row `i` and column `j` blocks are disjoint iff the `(i, j)` cell of `A` is empty. -/
@[simp] theorem disjoint_rowBlock_colBlock_iff (A : HeffterArray G n k) {i j : Fin n} :
    Disjoint (A.rowBlock i) (A.colBlock j) ↔ A.cells i j = none := by
  refine ⟨fun hdisj ↦ ?_, fun hnone ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_⟩
  · cases h : A.cells i j with
    | none => rfl
    | some x =>
      exact False.elim (Finset.disjoint_left.mp hdisj
        (A.mem_rowBlock_iff.mpr ⟨j, h⟩) (A.mem_colBlock_iff.mpr ⟨i, h⟩))
  · have hsome := A.mem_rowBlock_and_mem_colBlock_iff.mp ⟨hxi, hxj⟩
    rw [hnone] at hsome; cases hsome

/-- Every row block of a Heffter array has cardinality `k`. -/
@[simp] theorem card_rowBlock (A : HeffterArray G n k) (i : Fin n) :
    (A.rowBlock i).card = k := by
  rw [rowBlock, Finset.card_map, Finset.card_attach, rowIndices, A.row_card i]

/-- Every column block of a Heffter array has cardinality `k`. -/
@[simp] theorem card_colBlock (A : HeffterArray G n k) (j : Fin n) :
    (A.colBlock j).card = k :=
  A.transpose.card_rowBlock j

/-- Every row block of a Heffter array is nonempty. -/
theorem rowBlock_nonempty (A : HeffterArray G n k) (i : Fin n) :
    (A.rowBlock i).Nonempty := by
  obtain ⟨j, hj⟩ := A.row_nonempty i
  exact ⟨Option.get (A.cells i j) hj, A.mem_rowBlock_iff.mpr ⟨j, (Option.some_get hj).symm⟩⟩

/-- Every column block of a Heffter array is nonempty. -/
theorem colBlock_nonempty (A : HeffterArray G n k) (j : Fin n) :
    (A.colBlock j).Nonempty :=
  A.transpose.rowBlock_nonempty j

/-- Every row block is contained in `A.points`. -/
theorem rowBlock_subset_points (A : HeffterArray G n k) (i : Fin n) :
    (A.rowBlock i : Set G) ⊆ (A.points : Set G) := by
  intro x hx
  obtain ⟨j, hj⟩ := A.mem_rowBlock_iff.mp hx
  exact A.entry_mem_points i j x hj

/-- Every column block is contained in `A.points`. -/
theorem colBlock_subset_points (A : HeffterArray G n k) (j : Fin n) :
    (A.colBlock j : Set G) ⊆ (A.points : Set G) :=
  A.transpose.rowBlock_subset_points j

/-- Every row block of a Heffter array sums to `0` in `G`. -/
@[simp] theorem sum_rowBlock (A : HeffterArray G n k) (i : Fin n) :
    ∑ x ∈ A.rowBlock i, x = 0 := by
  rw [rowBlock, Finset.sum_map]
  have hget : ∀ j : ↥(rowIndices A i),
      rowEntryEmbedding A i j = (A.cells i j.1).getD 0 := fun j ↦ by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp j.2).2
    change Option.get (A.cells i j.1) _ = (A.cells i j.1).getD 0
    simp [hx]
  rw [Finset.sum_congr rfl fun j _ ↦ hget j, Finset.sum_attach (rowIndices A i)
    (fun j ↦ (A.cells i j).getD 0)]
  have hsub : ∑ j ∈ rowIndices A i, (A.cells i j).getD 0 =
      ∑ j : Fin n, (A.cells i j).getD 0 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [rowIndices, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hj
    simp [hj]
  rw [hsub, A.row_sum i]

/-- Every column block of a Heffter array sums to `0` in `G`. -/
@[simp] theorem sum_colBlock (A : HeffterArray G n k) (j : Fin n) :
    ∑ x ∈ A.colBlock j, x = 0 :=
  A.transpose.sum_rowBlock j

/-- Distinct rows of a Heffter array yield disjoint row blocks. -/
theorem disjoint_rowBlock_of_ne (A : HeffterArray G n k) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    Disjoint (A.rowBlock i₁) (A.rowBlock i₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨j₁, hj₁⟩ := A.mem_rowBlock_iff.mp hx₁
  obtain ⟨j₂, hj₂⟩ := A.mem_rowBlock_iff.mp hx₂
  exact hne (A.cells_inj hj₁ hj₂).1

/-- Distinct columns of a Heffter array yield disjoint column blocks. -/
theorem disjoint_colBlock_of_ne (A : HeffterArray G n k) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    Disjoint (A.colBlock j₁) (A.colBlock j₂) :=
  A.transpose.disjoint_rowBlock_of_ne hne

/-- The map `A.rowBlock : Fin n → Finset G` is injective. -/
theorem rowBlock_injective (A : HeffterArray G n k) : Function.Injective A.rowBlock := by
  intro i₁ i₂ heq
  by_contra hne
  obtain ⟨x, hx⟩ := A.rowBlock_nonempty i₁
  exact Finset.disjoint_left.mp (A.disjoint_rowBlock_of_ne hne) hx (heq ▸ hx)

/-- The map `A.colBlock : Fin n → Finset G` is injective. -/
theorem colBlock_injective (A : HeffterArray G n k) : Function.Injective A.colBlock :=
  A.transpose.rowBlock_injective

/-- The `(k * n, k)` Heffter system formed by the row blocks of `A`. -/
def rowSystem (A : HeffterArray G n k) : HeffterSystem G (k * n) k where
  points := A.points
  blocks := Finset.univ.map ⟨A.rowBlock, A.rowBlock_injective⟩
  card_points := A.card_points
  nonempty_blocks B hB := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hB
    exact A.rowBlock_nonempty i
  pairwiseDisjoint B₁ hB₁ B₂ hB₂ hne := by
    rw [Finset.mem_coe, Finset.mem_map] at hB₁ hB₂
    obtain ⟨i₁, -, rfl⟩ := hB₁
    obtain ⟨i₂, -, rfl⟩ := hB₂
    exact Finset.disjoint_coe.mpr (A.disjoint_rowBlock_of_ne fun h ↦ hne (congrArg _ h))
  iUnion_blocks := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and, mem_points_iff]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ⟨i, A.mem_rowBlock_iff.mp hx⟩,
      fun ⟨i, j, h⟩ ↦ ⟨A.rowBlock i, ⟨i, rfl⟩, A.mem_rowBlock_iff.mpr ⟨j, h⟩⟩⟩
  card_block B hB := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hB
    exact A.card_rowBlock i
  zero_sum B hB := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hB
    exact A.sum_rowBlock i
  isHalfSet := A.isHalfSet

/-- Unfolded point set of `A.rowSystem`. -/
@[simp] lemma rowSystem_points (A : HeffterArray G n k) : A.rowSystem.points = A.points := by rfl

/-- Membership in `A.rowSystem.blocks` holds iff the block is `A.rowBlock i` for some `i`. -/
@[simp] lemma mem_rowSystem_blocks_iff (A : HeffterArray G n k) {B : Finset G} :
    B ∈ A.rowSystem.blocks ↔ ∃ i : Fin n, A.rowBlock i = B := by simp [rowSystem]

/-- The `(k * n, k)` Heffter system formed by the column blocks of `A`. -/
def colSystem (A : HeffterArray G n k) : HeffterSystem G (k * n) k :=
  A.transpose.rowSystem

/-- Unfolded point set of `A.colSystem`. -/
@[simp] lemma colSystem_points (A : HeffterArray G n k) : A.colSystem.points = A.points := by rfl

/-- Membership in `A.colSystem.blocks` holds iff the block is `A.colBlock j` for some `j`. -/
@[simp] lemma mem_colSystem_blocks_iff (A : HeffterArray G n k) {B : Finset G} :
    B ∈ A.colSystem.blocks ↔ ∃ j : Fin n, A.colBlock j = B :=
  A.transpose.mem_rowSystem_blocks_iff

/-- When `1 ≤ n`, the row/column weight `k` of an `H(n; k)` Heffter array satisfies `3 ≤ k`. -/
theorem three_le_of_pos (A : HeffterArray G n k) (hn : 1 ≤ n) : 3 ≤ k := by
  have hmem : A.rowBlock ⟨0, hn⟩ ∈ A.rowSystem.blocks :=
    A.mem_rowSystem_blocks_iff.mpr ⟨⟨0, hn⟩, rfl⟩
  simpa only [A.card_rowBlock] using A.rowSystem.three_le_card_block hmem

/-- No `H(n; k)` Heffter array exists when `k < 3` and `1 ≤ n`. -/
theorem isEmpty_of_lt_three (hk : k < 3) (hn : 1 ≤ n) : IsEmpty (HeffterArray G n k) :=
  ⟨fun A ↦ absurd (A.three_le_of_pos hn) (not_le_of_gt hk)⟩

/-- No `H(n; k)` Heffter array exists when `n < k` and `1 ≤ n`. -/
theorem isEmpty_of_gt (hkn : n < k) (hn : 1 ≤ n) : IsEmpty (HeffterArray G n k) :=
  ⟨fun A ↦ absurd (A.le_of_pos hn) (not_le_of_gt hkn)⟩

/-- The row and column Heffter systems of a Heffter array `A` are orthogonal. -/
theorem orthogonal_rowSystem_colSystem (A : HeffterArray G n k) :
    HeffterSystem.Orthogonal A.rowSystem A.colSystem := by
  refine ⟨A.rowSystem_points.trans A.colSystem_points.symm, fun B₁ hB₁ B₂ hB₂ x hx y hy ↦ ?_⟩
  obtain ⟨i, rfl⟩ := A.mem_rowSystem_blocks_iff.mp hB₁
  obtain ⟨j, rfl⟩ := A.mem_colSystem_blocks_iff.mp hB₂
  have hx' := A.mem_rowBlock_and_mem_colBlock_iff.mp hx
  have hy' := A.mem_rowBlock_and_mem_colBlock_iff.mp hy
  exact Option.some.inj (hx'.symm.trans hy')

private lemma exists_heffterSpace_two_of_array (hn : 1 ≤ n) (A : HeffterArray G n k) :
    ∃ H : HeffterSpace G (k * n) k 2, H.points = A.points := by
  classical
  have hk : 3 ≤ k := A.three_le_of_pos hn
  have hv : 1 ≤ k * n := Nat.mul_pos (by omega) hn
  have horth := A.orthogonal_rowSystem_colSystem
  have hne : A.rowSystem ≠ A.colSystem := fun heq ↦
    horth.blocks_ne hv (congrArg HeffterSystem.blocks heq)
  let 𝒮 : Finset (HeffterSystem G (k * n) k) := {A.rowSystem, A.colSystem}
  have hpts : ∀ S ∈ 𝒮, S.points = A.points := fun S hS ↦ by
    rcases Finset.mem_insert.mp hS with rfl | hcol
    · exact A.rowSystem_points
    · rw [Finset.mem_singleton.mp hcol]; exact A.colSystem_points
  have hpair : (𝒮 : Set (HeffterSystem G (k * n) k)).Pairwise HeffterSystem.Orthogonal := by
    intro S₁ h₁ S₂ h₂ hneS
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · exact absurd rfl hneS
    · rw [Finset.mem_singleton.mp h₂']; exact horth
    · rw [Finset.mem_singleton.mp h₁']; exact horth.symm
    · exact absurd ((Finset.mem_singleton.mp h₁').trans (Finset.mem_singleton.mp h₂').symm) hneS
  obtain ⟨H, hHpts, -⟩ :=
    HeffterSystem.exists_heffterSpace_of_pairwise_orthogonal A.card_points A.isHalfSet hv
      (Finset.card_pair hne) hpts hpair
  exact ⟨H, hHpts⟩

/-- Construct a `(k * n, k; 2)` Heffter space from an `H(n; k)` Heffter array when `1 ≤ n`,
with parallel classes given by the row and column systems of `A`. -/
noncomputable def toHeffterSpace (hn : 1 ≤ n) (A : HeffterArray G n k) :
    HeffterSpace G (k * n) k 2 :=
  (exists_heffterSpace_two_of_array hn A).choose

/-- The `(k * n, k; 2)` Heffter space constructed from `A` has point set `A.points`. -/
@[simp] theorem toHeffterSpace_points (hn : 1 ≤ n) (A : HeffterArray G n k) :
    (A.toHeffterSpace hn).points = A.points :=
  (exists_heffterSpace_two_of_array hn A).choose_spec

end BasicAPI
end HeffterArray

/-! ### 3. Constructing a Heffter array from an ordered `(k * n, k; 2)` Heffter space -/

namespace HeffterSpace
section ToHeffterArray
variable {G : Type*} [AddCommGroup G] {n k : ℕ}

private noncomputable def intersectionCell (B₁ B₂ : Finset G) : Option G := by
  classical
  exact if h : ((B₁ : Set G) ∩ (B₂ : Set G)).Nonempty then some h.choose else none

private lemma subsingleton_inter_of_ordered_resolution [DecidableEq G]
    (H : HeffterSpace G (k * n) k 2) {B B' : Fin n → Finset G}
    (hres : H.resolution = {Finset.univ.image B, Finset.univ.image B'}) (i j : Fin n) :
    ((B i : Set G) ∩ (B' j : Set G)).Subsingleton := by
  let C₁ : Finset (Finset G) := Finset.univ.image B
  let C₂ : Finset (Finset G) := Finset.univ.image B'
  have hcard2 : ({C₁, C₂} : Finset (Finset (Finset G))).card = 2 := hres ▸ H.isResolution.1
  have hneC : C₁ ≠ C₂ := fun heq ↦ by
    rw [heq, Finset.pair_eq_singleton, Finset.card_singleton] at hcard2; omega
  have hC₁ : C₁ ∈ H.resolution := by rw [hres]; exact Finset.mem_insert_self C₁ {C₂}
  have hC₂ : C₂ ∈ H.resolution := by
    rw [hres]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self C₂)
  have hBi_mem : B i ∈ C₁ := Finset.mem_image_of_mem B (Finset.mem_univ i)
  have hB'j_mem : B' j ∈ C₂ := Finset.mem_image_of_mem B' (Finset.mem_univ j)
  have hneB : B i ≠ B' j := fun heq ↦
    Set.disjoint_left.mp (H.isResolution.2.2.1 hC₁ hC₂ hneC) hBi_mem (heq ▸ hB'j_mem)
  intro x hx y hy; by_contra hxy
  exact hneB (H.isPartialLinear.eq_of_mem hxy ((H.isResolution.2.1 C₁ hC₁).1.1 hBi_mem)
    ((H.isResolution.2.1 C₂ hC₂).1.1 hB'j_mem) hx.1 hy.1 hx.2 hy.2)

private lemma intersectionCell_eq_some_iff [DecidableEq G] (H : HeffterSpace G (k * n) k 2)
    {B B' : Fin n → Finset G}
    (hres : H.resolution = {Finset.univ.image B, Finset.univ.image B'})
    {i j : Fin n} {x : G} :
    intersectionCell (B i) (B' j) = some x ↔ x ∈ B i ∧ x ∈ B' j := by
  have hsub := subsingleton_inter_of_ordered_resolution H hres i j
  rw [intersectionCell]
  split_ifs with hne
  · simp only [Option.some.injEq]
    exact ⟨fun hx ↦ hx ▸ hne.choose_spec, fun hx ↦ hsub hne.choose_spec hx⟩
  · exact ⟨fun h ↦ False.elim h, fun hx ↦ False.elim (hne ⟨x, hx⟩)⟩

omit [AddCommGroup G] in
private lemma intersectionCell_eq_none_iff {B₁ B₂ : Finset G} :
    intersectionCell B₁ B₂ = none ↔ Disjoint B₁ B₂ := by
  rw [intersectionCell]
  refine ⟨fun hnone ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, fun hdisj ↦ ?_⟩
  · split_ifs at hnone with hne
    exact hne ⟨x, hx₁, hx₂⟩
  · split_ifs with hne
    · exact False.elim (Finset.disjoint_left.mp hdisj hne.choose_spec.1 hne.choose_spec.2)
    · rfl

private lemma card_and_sum_line (c : Fin n → Option G) (D : Finset G)
    (hmem : ∀ (t : Fin n) (x : G), c t = some x → x ∈ D)
    (hinj : ∀ ⦃t₁ t₂ : Fin n⦄ ⦃x : G⦄, c t₁ = some x → c t₂ = some x → t₁ = t₂)
    (hsurj : ∀ x ∈ D, ∃ t : Fin n, c t = some x) :
    (Finset.univ.filter fun t : Fin n ↦ (c t).isSome).card = D.card ∧
      ∑ t : Fin n, (c t).getD 0 = ∑ x ∈ D, x := by
  let S := Finset.univ.filter fun t : Fin n ↦ (c t).isSome
  refine ⟨Finset.card_bij (fun t ht ↦ Option.get (c t) (Finset.mem_filter.mp ht).2)
    (fun t ht ↦ hmem t _ (Option.some_get (Finset.mem_filter.mp ht).2).symm)
    (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun x hx ↦ ?_), ?_⟩
  · have hs₁ := (Option.some_get (Finset.mem_filter.mp ht₁).2).symm
    have hs₂ := (Option.some_get (Finset.mem_filter.mp ht₂).2).symm
    rw [← heq] at hs₂; exact hinj hs₁ hs₂
  · obtain ⟨t, ht⟩ := hsurj x hx
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, by simp [ht]⟩, by simp [ht]⟩
  · have hsub : ∑ t ∈ S, (c t).getD 0 = ∑ t : Fin n, (c t).getD 0 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at ht
      simp [ht]
    rw [← hsub]
    refine Finset.sum_bij (fun t _ ↦ (c t).getD 0) (fun t ht ↦ ?_)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp ht).2
      rw [hx]; exact hmem t x hx
    · obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp ht₁).2
      obtain ⟨x₂, hx₂⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp ht₂).2
      rw [hx₁, hx₂] at heq; dsimp only [Option.getD_some] at heq; subst heq
      exact hinj hx₁ hx₂
    · obtain ⟨t, ht⟩ := hsurj x hx
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, by rw [ht]; rfl⟩, by simp [ht]⟩

/-- Construct an `H(n; k)` Heffter array from a `(k * n, k; 2)` Heffter space `H` equipped with
orderings `B B' : Fin n → Finset G` of its two parallel classes. Cell `(i, j)` is `none` if
`B i` and `B' j` are disjoint, and `some x` where `x` is their unique common point otherwise. -/
noncomputable def toHeffterArray [DecidableEq G] (H : HeffterSpace G (k * n) k 2)
    (B B' : Fin n → Finset G) (hB : Function.Injective B) (hB' : Function.Injective B')
    (hres : H.resolution = {Finset.univ.image B, Finset.univ.image B'}) :
    HeffterArray G n k := by
  let C₁ : Finset (Finset G) := Finset.univ.image B
  let C₂ : Finset (Finset G) := Finset.univ.image B'
  have hC₁ : C₁ ∈ H.resolution := by rw [hres]; exact Finset.mem_insert_self C₁ {C₂}
  have hC₂ : C₂ ∈ H.resolution := by
    rw [hres]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self C₂)
  have hpc₁ := (H.isResolution.2.1 C₁ hC₁).1
  have hpc₂ := (H.isResolution.2.1 C₂ hC₂).1
  have hBi_C₁ : ∀ i : Fin n, B i ∈ C₁ := fun i ↦ Finset.mem_image_of_mem B (Finset.mem_univ i)
  have hB'j_C₂ : ∀ j : Fin n, B' j ∈ C₂ := fun j ↦ Finset.mem_image_of_mem B' (Finset.mem_univ j)
  have hex_i : ∀ x ∈ H.points, ∃ i : Fin n, x ∈ B i := fun x hx ↦ by
    obtain ⟨D, ⟨hDC, hxD⟩, -⟩ := existsUnique_mem_of_isParallelClass hpc₁ hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hDC; exact ⟨i, hxD⟩
  have hex_j : ∀ x ∈ H.points, ∃ j : Fin n, x ∈ B' j := fun x hx ↦ by
    obtain ⟨D, ⟨hDC, hxD⟩, -⟩ := existsUnique_mem_of_isParallelClass hpc₂ hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hDC; exact ⟨j, hxD⟩
  have hcell : ∀ {i j : Fin n} {x : G},
      intersectionCell (B i) (B' j) = some x ↔ x ∈ B i ∧ x ∈ B' j :=
    intersectionCell_eq_some_iff H hres
  have hinj_i : ∀ {i₁ i₂ : Fin n} {x : G}, x ∈ B i₁ → x ∈ B i₂ → i₁ = i₂ := fun hx₁ hx₂ ↦
    by_contra fun hne ↦ Set.disjoint_left.mp
      (hpc₁.2.2.1 (hBi_C₁ _) (hBi_C₁ _) (fun h ↦ hne (hB h))) hx₁ hx₂
  have hinj_j : ∀ {j₁ j₂ : Fin n} {x : G}, x ∈ B' j₁ → x ∈ B' j₂ → j₁ = j₂ := fun hx₁ hx₂ ↦
    by_contra fun hne ↦ Set.disjoint_left.mp
      (hpc₂.2.2.1 (hB'j_C₂ _) (hB'j_C₂ _) (fun h ↦ hne (hB' h))) hx₁ hx₂
  have hrow : ∀ i : Fin n,
      (Finset.univ.filter fun j : Fin n ↦ (intersectionCell (B i) (B' j)).isSome).card = k ∧
        ∑ j : Fin n, (intersectionCell (B i) (B' j)).getD 0 = 0 := fun i ↦ by
    have hcs := card_and_sum_line (fun j ↦ intersectionCell (B i) (B' j)) (B i)
      (fun j x hx ↦ (hcell.mp hx).1)
      (fun j₁ j₂ x hx₁ hx₂ ↦ hinj_j (hcell.mp hx₁).2 (hcell.mp hx₂).2)
      fun x hx ↦ let ⟨j, hj⟩ := hex_j x (H.isPartialLinear.1 _ (hpc₁.1 (hBi_C₁ i)) hx)
        ⟨j, hcell.mpr ⟨hx, hj⟩⟩
    exact ⟨hcs.1.trans (H.card_block (B i) (hpc₁.1 (hBi_C₁ i))),
      hcs.2.trans (H.zero_sum (B i) (hpc₁.1 (hBi_C₁ i)))⟩
  have hcol : ∀ j : Fin n,
      (Finset.univ.filter fun i : Fin n ↦ (intersectionCell (B i) (B' j)).isSome).card = k ∧
        ∑ i : Fin n, (intersectionCell (B i) (B' j)).getD 0 = 0 := fun j ↦ by
    have hcs := card_and_sum_line (fun i ↦ intersectionCell (B i) (B' j)) (B' j)
      (fun i x hx ↦ (hcell.mp hx).2)
      (fun i₁ i₂ x hx₁ hx₂ ↦ hinj_i (hcell.mp hx₁).1 (hcell.mp hx₂).1)
      fun x hx ↦ let ⟨i, hi⟩ := hex_i x (H.isPartialLinear.1 _ (hpc₂.1 (hB'j_C₂ j)) hx)
        ⟨i, hcell.mpr ⟨hi, hx⟩⟩
    exact ⟨hcs.1.trans (H.card_block (B' j) (hpc₂.1 (hB'j_C₂ j))),
      hcs.2.trans (H.zero_sum (B' j) (hpc₂.1 (hB'j_C₂ j)))⟩
  exact
    { cells := Matrix.of fun i j ↦ intersectionCell (B i) (B' j)
      points := H.points
      isHalfSet := H.isHalfSet
      entry_mem_points := fun i j x hx ↦
        H.isPartialLinear.1 (B i) (hpc₁.1 (hBi_C₁ i)) (hcell.mp hx).1
      cells_inj := fun _ _ _ _ _ hx₁ hx₂ ↦
        ⟨hinj_i (hcell.mp hx₁).1 (hcell.mp hx₂).1, hinj_j (hcell.mp hx₁).2 (hcell.mp hx₂).2⟩
      exists_cell_of_mem := fun x hx ↦
        let ⟨i, hi⟩ := hex_i x hx; let ⟨j, hj⟩ := hex_j x hx; ⟨i, j, hcell.mpr ⟨hi, hj⟩⟩
      row_nonempty := fun i ↦ by
        obtain ⟨x, hx⟩ := hpc₁.2.1 (B i) (hBi_C₁ i)
        obtain ⟨j, hj⟩ := hex_j x (H.isPartialLinear.1 (B i) (hpc₁.1 (hBi_C₁ i)) hx)
        exact ⟨j, by rw [Matrix.of_apply, hcell.mpr ⟨hx, hj⟩]; rfl⟩
      row_card := fun i ↦ (hrow i).1
      col_card := fun j ↦ (hcol j).1
      row_sum := fun i ↦ (hrow i).2
      col_sum := fun j ↦ (hcol j).2 }

/-- The Heffter array `H.toHeffterArray` has point set `H.points`. -/
@[simp] theorem toHeffterArray_points [DecidableEq G] (H : HeffterSpace G (k * n) k 2)
    (B B' : Fin n → Finset G) (hB : Function.Injective B) (hB' : Function.Injective B')
    (hres : H.resolution = {Finset.univ.image B, Finset.univ.image B'}) :
    (H.toHeffterArray B B' hB hB' hres).points = H.points := by rfl

/-- Cell `(i, j)` of `H.toHeffterArray` is `none` iff `B i` and `B' j` are disjoint. -/
@[simp] theorem toHeffterArray_cells_eq_none_iff [DecidableEq G] (H : HeffterSpace G (k * n) k 2)
    (B B' : Fin n → Finset G) (hB : Function.Injective B) (hB' : Function.Injective B')
    (hres : H.resolution = {Finset.univ.image B, Finset.univ.image B'}) {i j : Fin n} :
    (H.toHeffterArray B B' hB hB' hres).cells i j = none ↔ Disjoint (B i) (B' j) :=
  intersectionCell_eq_none_iff

/-- Cell `(i, j)` of `H.toHeffterArray` equals `some x` iff `x ∈ B i` and `x ∈ B' j`. -/
@[simp] theorem toHeffterArray_cells_eq_some_iff [DecidableEq G] (H : HeffterSpace G (k * n) k 2)
    (B B' : Fin n → Finset G) (hB : Function.Injective B) (hB' : Function.Injective B')
    (hres : H.resolution = {Finset.univ.image B, Finset.univ.image B'}) {i j : Fin n} {x : G} :
    (H.toHeffterArray B B' hB hB' hres).cells i j = some x ↔ x ∈ B i ∧ x ∈ B' j :=
  intersectionCell_eq_some_iff H hres

/-- Row `i` of `H.toHeffterArray` recovers the block `B i`. -/
@[simp] theorem toHeffterArray_rowBlock [DecidableEq G] (H : HeffterSpace G (k * n) k 2)
    (B B' : Fin n → Finset G) (hB : Function.Injective B) (hB' : Function.Injective B')
    (hres : H.resolution = {Finset.univ.image B, Finset.univ.image B'}) (i : Fin n) :
    (H.toHeffterArray B B' hB hB' hres).rowBlock i = B i := by
  ext x; rw [HeffterArray.mem_rowBlock_iff]; simp only [toHeffterArray_cells_eq_some_iff]
  refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
  have hC₁ : Finset.univ.image B ∈ H.resolution := by rw [hres]; exact Finset.mem_insert_self _ _
  have hC₂ : Finset.univ.image B' ∈ H.resolution := by
    rw [hres]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hxV : x ∈ H.points := H.isPartialLinear.1 (B i)
    ((H.isResolution.2.1 _ hC₁).1.1 (Finset.mem_image_of_mem B (Finset.mem_univ i))) hx
  obtain ⟨D, ⟨hDC₂, hxD⟩, -⟩ :=
    existsUnique_mem_of_isParallelClass (H.isResolution.2.1 _ hC₂).1 hxV
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hDC₂; exact ⟨j, hx, hxD⟩

/-- Column `j` of `H.toHeffterArray` recovers the block `B' j`. -/
@[simp] theorem toHeffterArray_colBlock [DecidableEq G] (H : HeffterSpace G (k * n) k 2)
    (B B' : Fin n → Finset G) (hB : Function.Injective B) (hB' : Function.Injective B')
    (hres : H.resolution = {Finset.univ.image B, Finset.univ.image B'}) (j : Fin n) :
    (H.toHeffterArray B B' hB hB' hres).colBlock j = B' j := by
  ext x; rw [HeffterArray.mem_colBlock_iff]; simp only [toHeffterArray_cells_eq_some_iff]
  refine ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ?_⟩
  have hC₁ : Finset.univ.image B ∈ H.resolution := by rw [hres]; exact Finset.mem_insert_self _ _
  have hC₂ : Finset.univ.image B' ∈ H.resolution := by
    rw [hres]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hxV : x ∈ H.points := H.isPartialLinear.1 (B' j)
    ((H.isResolution.2.1 _ hC₂).1.1 (Finset.mem_image_of_mem B' (Finset.mem_univ j))) hx
  obtain ⟨D, ⟨hDC₁, hxD⟩, -⟩ :=
    existsUnique_mem_of_isParallelClass (H.isResolution.2.1 _ hC₁).1 hxV
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hDC₁; exact ⟨i, hxD, hx⟩

end ToHeffterArray
end HeffterSpace

/-- Existence equivalence between `H(n; k)` Heffter arrays and `(k * n, k; 2)` Heffter spaces over
an abelian group `G` when `1 ≤ n`. -/
theorem nonempty_heffterArray_iff_nonempty_heffterSpace_two {G : Type*} [AddCommGroup G]
    {n k : ℕ} (hn : 1 ≤ n) :
    Nonempty (HeffterArray G n k) ↔ Nonempty (HeffterSpace G (k * n) k 2) := by
  classical
  refine ⟨fun ⟨A⟩ ↦ ⟨A.toHeffterSpace hn⟩, fun ⟨H⟩ ↦ ?_⟩
  have hk : 3 ≤ k := H.three_le_of_pos (by omega)
  obtain ⟨C₁, C₂, _, hres⟩ := Finset.card_eq_two.mp H.isResolution.1
  have hC₁ : C₁ ∈ H.resolution := by rw [hres]; exact Finset.mem_insert_self C₁ {C₂}
  have hC₂ : C₂ ∈ H.resolution := by
    rw [hres]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self C₂)
  have hcard₁ : C₁.card = n := by
    have hm := (H.isResolution.2.1 C₁ hC₁).1.card_mul_eq_card fun D hD ↦
      H.card_block D ((H.isResolution.2.1 C₁ hC₁).1.1 hD)
    rw [H.card_points, mul_comm k n] at hm
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) hm
  have hcard₂ : C₂.card = n := by
    have hm := (H.isResolution.2.1 C₂ hC₂).1.card_mul_eq_card fun D hD ↦
      H.card_block D ((H.isResolution.2.1 C₂ hC₂).1.1 hD)
    rw [H.card_points, mul_comm k n] at hm
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) hm
  let e₁ : Fin n ≃ ↥C₁ := (C₁.equivFinOfCardEq hcard₁).symm
  let e₂ : Fin n ≃ ↥C₂ := (C₂.equivFinOfCardEq hcard₂).symm
  let B : Fin n → Finset G := fun i ↦ (e₁ i).1
  let B' : Fin n → Finset G := fun j ↦ (e₂ j).1
  have hB : Function.Injective B := Subtype.val_injective.comp e₁.injective
  have hB' : Function.Injective B' := Subtype.val_injective.comp e₂.injective
  have himg₁ : Finset.univ.image B = C₁ := by
    ext D; simp only [Finset.mem_image, Finset.mem_univ, true_and, B]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e₁ i).2, fun hD ↦ ⟨e₁.symm ⟨D, hD⟩, by simp⟩⟩
  have himg₂ : Finset.univ.image B' = C₂ := by
    ext D; simp only [Finset.mem_image, Finset.mem_univ, true_and, B']
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e₂ j).2, fun hD ↦ ⟨e₂.symm ⟨D, hD⟩, by simp⟩⟩
  exact ⟨H.toHeffterArray B B' hB hB' (by rwa [himg₁, himg₂])⟩

/-! ### 4. Steiner `2`-design characterization of density `1` -/

namespace HeffterSpace
section DensityOne
variable {G : Type*} [AddCommGroup G] {v k r : ℕ}

/-- Arithmetic form of `H.density = 1` when `2 ≤ v` and `1 ≤ k`: `r * (k - 1) = v - 1`. -/
theorem density_eq_one_iff_mul_pred_eq_pred (H : HeffterSpace G v k r) (hv : 2 ≤ v)
    (hk : 1 ≤ k) : H.density = 1 ↔ r * (k - 1) = v - 1 := by
  rw [density_def]
  have hvpos : (0 : ℚ) < (v : ℚ) - 1 := by
    have hvq : (2 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hv
    linarith
  rw [div_eq_one_iff_eq hvpos.ne']
  have hlhs : ((r * (k - 1) : ℕ) : ℚ) = (r : ℚ) * ((k : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
  have hrhs : ((v - 1 : ℕ) : ℚ) = (v : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one]
  rw [← hlhs, ← hrhs]
  exact Nat.cast_inj

/-- A `(v, k; r)` Heffter space (with `2 ≤ v` and `1 ≤ k`) has density `δ = 1` if and only if
every pair of distinct points of `H.points` lies in a unique block of `H.blocks` (that is,
`(H.points, H.blocks)` is a Steiner `2`-design). -/
theorem density_eq_one_iff (H : HeffterSpace G v k r) (hv : 2 ≤ v) (hk : 1 ≤ k) :
    H.density = 1 ↔
      ∀ ⦃x y : G⦄, x ∈ H.points → y ∈ H.points → x ≠ y →
        ∃! B : Finset G, B ∈ H.blocks ∧ x ∈ B ∧ y ∈ B := by
  classical
  rw [H.density_eq_one_iff_mul_pred_eq_pred hv hk]
  have hU_sub : ∀ x ∈ H.points,
      ((H.blocks.filter (x ∈ ·)).biUnion fun B ↦ B.erase x) ⊆ H.points.erase x := by
    intro x _ y hy
    obtain ⟨B, hBf, hyB⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hB, -⟩ := Finset.mem_filter.mp hBf
    obtain ⟨hy_ne, hy_mem⟩ := Finset.mem_erase.mp hyB
    exact Finset.mem_erase.mpr ⟨hy_ne, H.isPartialLinear.1 B hB hy_mem⟩
  have hU_card : ∀ x ∈ H.points,
      ((H.blocks.filter (x ∈ ·)).biUnion fun B ↦ B.erase x).card = r * (k - 1) := by
    intro x hx
    have hdisj : ((H.blocks.filter (x ∈ ·) : Finset (Finset G)) : Set (Finset G)).PairwiseDisjoint
        (fun B ↦ B.erase x) := by
      intro B₁ hB₁ B₂ hB₂ hne
      rw [Finset.mem_coe, Finset.mem_filter] at hB₁ hB₂
      change Disjoint (B₁.erase x) (B₂.erase x)
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      obtain ⟨hyx, hyB₁⟩ := Finset.mem_erase.mp hy₁
      exact hne (H.isPartialLinear.eq_of_mem hyx.symm hB₁.1 hB₂.1 hB₁.2 hyB₁
        hB₂.2 (Finset.mem_erase.mp hy₂).2)
    rw [Finset.card_biUnion hdisj]
    have hcard_each : ∀ B ∈ H.blocks.filter (x ∈ ·), (B.erase x).card = k - 1 := by
      intro B hBf
      obtain ⟨hB, hxB⟩ := Finset.mem_filter.mp hBf
      rw [Finset.card_erase_of_mem hxB, H.card_block B hB]
    rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul,
      H.isConfig.card_filter_mem_eq hx]
  refine ⟨fun heq x y hx hy hxy ↦ ?_, fun hsteiner ↦ ?_⟩
  · have hcov : ((H.blocks.filter (x ∈ ·)).biUnion fun B ↦ B.erase x) = H.points.erase x := by
      refine Finset.eq_of_subset_of_card_le (hU_sub x hx) ?_
      rw [hU_card x hx, heq, Finset.card_erase_of_mem hx, H.card_points]
    have hyU : y ∈ (H.blocks.filter (x ∈ ·)).biUnion fun B ↦ B.erase x := by
      rw [hcov]; exact Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    obtain ⟨B, hBf, hyB⟩ := Finset.mem_biUnion.mp hyU
    obtain ⟨hB, hxB⟩ := Finset.mem_filter.mp hBf
    exact ⟨B, ⟨hB, hxB, Finset.mem_of_mem_erase hyB⟩, fun B' ⟨hB', hxB', hyB'⟩ ↦
      H.isPartialLinear.eq_of_mem hxy hB' hB hxB' hyB' hxB (Finset.mem_of_mem_erase hyB)⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [H.card_points]; omega)
    have hcov : ((H.blocks.filter (x ∈ ·)).biUnion fun B ↦ B.erase x) = H.points.erase x := by
      refine Finset.Subset.antisymm (hU_sub x hx) fun y hy ↦ ?_
      obtain ⟨hyx, hyV⟩ := Finset.mem_erase.mp hy
      obtain ⟨B, ⟨hB, hxB, hyB⟩, -⟩ := hsteiner hx hyV hyx.symm
      exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hxB⟩,
        Finset.mem_erase.mpr ⟨hyx, hyB⟩⟩
    have hc := congrArg Finset.card hcov
    rwa [hU_card x hx, Finset.card_erase_of_mem hx, H.card_points] at hc

end DensityOne
end HeffterSpace

end Papers.arxiv_2408_12412

end
