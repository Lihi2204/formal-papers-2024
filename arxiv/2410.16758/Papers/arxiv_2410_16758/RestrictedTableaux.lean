module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avichai Cohen, Shaul Zemel, "Polynomial
   expressions for the dimensions of the representations of symmetric groups and restricted
   standard Young tableaux", arXiv:2410.16758, https://arxiv.org/abs/2410.16758, DOI:
   https://doi.org/10.1016/j.ejc.2025.104242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.CorePartition
public import TauCeti.Combinatorics.Young.StandardTableau.Corner

import TauCeti.Combinatorics.Young.StandardTableau.Order
import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# Restricted Standard Young Tableaux and Coordinate Dichotomy

This module formalizes the coordinate API, pairwise standardness criterion, consecutive-entry
row/column dichotomy, and restricted standard Young tableaux $\mathrm{SYT}_{h, \alpha}(\mu)$ from
Avichai Cohen and Shaul Zemel, *Polynomial Expressions for the Dimensions of the Representations
of Symmetric Groups and Restricted Standard Young Tableaux* (`arXiv:2410.16758`), building on
`TauCeti.YoungTableau`, `TauCeti.StandardYoungTableau`, and `TauCeti.standardCount` under standard
Lean axioms.

All declarations live in `namespace Papers.«arxiv-2410.16758»`. Cells of a Young diagram `μ` are
0-indexed pairs `(i, j) : ℕ × ℕ` in English notation and tableau labels live in `Fin μ.card`
(`0, …, μ.card - 1`), corresponding by subtracting `1` to the paper's 1-indexed labels `1, …, k`
on a partition `λ ⊢ k`:

1. **Coordinate API and standardness criterion**: `rowIndex`, `colIndex`, and `cellOf` expose
   $R_T(m)$, $C_T(m)$, and $v_T(m) = (R_T(m), C_T(m))$ across transposition, corner restriction,
   and corner extension. `rowIndex_lt_or_colIndex_lt_of_lt`, `ofTableau`, and
   `exists_standardYoungTableau_toTableau_eq_iff_rowIndex_lt_or_colIndex_lt` characterize
   standardness via pairwise row-or-column strictness and yield the consecutive-label dichotomy
   `rowIndex_lt_succ_iff_colIndex_le` and `rowIndex_succ_le_iff_colIndex_lt`.
2. **Restricted tableaux $\mathrm{SYT}_{h, \alpha}(\mu)$ and counts $f_{h, \alpha}^\mu$**:
   `IsRowIncreasing`, `restrictedSYT`, and `restrictedStandardCount` formalize the guarded
   $(h, \alpha)$-condition ($h + \alpha \le |\mu|$ and strictly increasing rows across
   $\alpha, \dots, \alpha + h - 1$), boundary cases, single-column counts, and the $\alpha = 0$
   first-column characterizations `mem_restrictedSYT_zero_iff_cellOf` and
   `mem_restrictedSYT_zero_iff_apply_first_col`.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-2410.16758»`:

* `rowIndex`, `colIndex`, `cellOf`, `ofTableau`, `rowIndex_lt_or_colIndex_lt_of_lt`,
  `exists_standardYoungTableau_toTableau_eq_iff_rowIndex_lt_or_colIndex_lt`,
  `rowIndex_lt_succ_iff_colIndex_le`, `rowIndex_succ_le_iff_colIndex_lt`:
  coordinate accessors, general standardness criterion, and consecutive-label dichotomy.
* `IsRowIncreasing`, `instDecidableIsRowIncreasing`, `restrictedSYT`,
  `restrictedStandardCount`, `mem_restrictedSYT_zero_iff_cellOf`,
  `mem_restrictedSYT_zero_iff_apply_first_col`, `restrictedStandardCount_vertical`:
  restricted standard Young tableaux and their basic properties.

## Source correspondence

Source file: `main.tex` (`\label{ResTab}`, lines 303–329):

* Notation $R_T(m), C_T(m), v_T(m)$ (lines 303–304): `rowIndex`, `colIndex`, `cellOf`.
* `\label{SYThalpha}` (lines 306–310): `IsRowIncreasing`, `restrictedSYT`,
  `restrictedStandardCount`, `restrictedSYT_zero`, `restrictedStandardCount_zero`,
  `restrictedSYT_one`, `restrictedStandardCount_one`, `restrictedSYT_eq_empty_of_colLen_lt`,
  `restrictedStandardCount_eq_zero_of_colLen_lt`, `mem_restrictedSYT_zero_iff_cellOf`,
  `mem_restrictedSYT_zero_iff_apply_first_col`, `restrictedStandardCount_vertical`.
* Consecutive-entry row/column dichotomy underlying `\label{SYT2}` (lines 317–329):
  `rowIndex_lt_succ_iff_colIndex_le`, `rowIndex_succ_le_iff_colIndex_lt`.
-/

public section

namespace Papers.arxiv_2410_16758

open TauCeti
open scoped BigOperators Nat

/-! ### Row, Column, and Cell Accessors and Standardness Criterion -/

section Coordinates

variable {μ : YoungDiagram}

/-- **Pairwise row-or-column ordering characterization of standardness.** A Young tableau `t`
underlies a standard Young tableau if and only if for every pair of labels `x < y`, either `y`
lies in a strictly lower row than `x` or `y` lies in a strictly further-right column than `x`. -/
theorem exists_standardYoungTableau_toTableau_eq_iff_rowIndex_lt_or_colIndex_lt
    (t : YoungTableau μ) :
    (∃ T : StandardYoungTableau μ, T.toTableau = t) ↔
      ∀ x y : Fin μ.card, x < y →
        YoungTableau.rowIndex t x < YoungTableau.rowIndex t y ∨
          YoungTableau.colIndex t x < YoungTableau.colIndex t y := by
  rw [TauCeti.exists_standardYoungTableau_toTableau_eq_iff]
  constructor
  · rintro ⟨hcol, hrow⟩ x y hxy
    by_contra! hle
    obtain ⟨hr, hc⟩ := hle
    have hmem : (YoungTableau.rowIndex t y, YoungTableau.colIndex t x) ∈ μ :=
      μ.up_left_mem hr le_rfl (YoungTableau.rowIndex_colIndex_mem t x)
    let z : Fin μ.card :=
      t ⟨(YoungTableau.rowIndex t y, YoungTableau.colIndex t x),
        (YoungDiagram.mem_cells _).mpr hmem⟩
    have hrz : YoungTableau.rowIndex t z = YoungTableau.rowIndex t y :=
      YoungTableau.rowIndex_apply t _
    have hcz : YoungTableau.colIndex t z = YoungTableau.colIndex t x :=
      YoungTableau.colIndex_apply t _
    have hyz : y ≤ z := by
      rcases eq_or_lt_of_le hc with hceq | hclt
      · exact (YoungTableau.rowIndex_colIndex_injective t
          (Prod.ext hrz.symm (hceq.trans hcz.symm))).le
      · exact (hrow y z hrz.symm (hclt.trans_eq hcz.symm)).le
    have hzx : z ≤ x := by
      rcases eq_or_lt_of_le hr with hreq | hrlt
      · exact (YoungTableau.rowIndex_colIndex_injective t (Prod.ext (hrz.trans hreq) hcz)).le
      · exact (hcol z x hcz (hrz.trans_lt hrlt)).le
    exact (hyz.trans hzx).not_gt hxy
  · intro h
    refine ⟨fun x y hcol hrow ↦ ?_, fun x y hrow hcol ↦ ?_⟩
    · by_contra! hyx
      rcases eq_or_lt_of_le hyx with rfl | hlt
      · exact hrow.ne rfl
      · rcases h y x hlt with hr | hc
        · exact (hrow.trans hr).false
        · exact hc.ne hcol.symm
    · by_contra! hyx
      rcases eq_or_lt_of_le hyx with rfl | hlt
      · exact hcol.ne rfl
      · rcases h y x hlt with hr | hc
        · exact hr.ne hrow.symm
        · exact (hcol.trans hc).false

/-- The 0-indexed row $R_T(m)$ of the cell containing the label `m` in `T`. -/
def rowIndex (T : StandardYoungTableau μ) (m : Fin μ.card) : ℕ :=
  YoungTableau.rowIndex T.toTableau m

/-- The 0-indexed column $C_T(m)$ of the cell containing the label `m` in `T`. -/
def colIndex (T : StandardYoungTableau μ) (m : Fin μ.card) : ℕ :=
  YoungTableau.colIndex T.toTableau m

/-- The cell $v_T(m) = (R_T(m), C_T(m))$ containing the label `m` in `T`. -/
def cellOf (T : StandardYoungTableau μ) (m : Fin μ.card) : ℕ × ℕ :=
  (T.toTableau.symm m : ℕ × ℕ)

/-- Definitional formula for `rowIndex`. -/
theorem rowIndex_def (T : StandardYoungTableau μ) (m : Fin μ.card) :
    rowIndex T m = YoungTableau.rowIndex T.toTableau m := (rfl)

/-- Definitional formula for `colIndex`. -/
theorem colIndex_def (T : StandardYoungTableau μ) (m : Fin μ.card) :
    colIndex T m = YoungTableau.colIndex T.toTableau m := (rfl)

/-- Definitional formula for `cellOf`. -/
theorem cellOf_def (T : StandardYoungTableau μ) (m : Fin μ.card) :
    cellOf T m = (T.toTableau.symm m : ℕ × ℕ) := (rfl)

/-- First coordinate of `cellOf T m`. -/
@[scoped simp]
theorem fst_cellOf (T : StandardYoungTableau μ) (m : Fin μ.card) :
    (cellOf T m).1 = rowIndex T m := by
  rw [cellOf_def, rowIndex_def, YoungTableau.rowIndex_def]

/-- Second coordinate of `cellOf T m`. -/
@[scoped simp]
theorem snd_cellOf (T : StandardYoungTableau μ) (m : Fin μ.card) :
    (cellOf T m).2 = colIndex T m := by
  rw [cellOf_def, colIndex_def, YoungTableau.colIndex_def]

/-- The cell of `m` is the coordinate pair `(rowIndex T m, colIndex T m)`. -/
theorem cellOf_eq_mk (T : StandardYoungTableau μ) (m : Fin μ.card) :
    cellOf T m = (rowIndex T m, colIndex T m) :=
  Prod.ext (fst_cellOf T m) (snd_cellOf T m)

/-- The row index of `T c` is the row coordinate of `c`. -/
@[simp, grind =]
theorem rowIndex_apply (T : StandardYoungTableau μ) (c : ↥μ.cells) :
    rowIndex T (T c) = (c : ℕ × ℕ).1 := by
  rw [rowIndex_def, ← StandardYoungTableau.toTableau_apply, YoungTableau.rowIndex_apply]

/-- The column index of `T c` is the column coordinate of `c`. -/
@[simp, grind =]
theorem colIndex_apply (T : StandardYoungTableau μ) (c : ↥μ.cells) :
    colIndex T (T c) = (c : ℕ × ℕ).2 := by
  rw [colIndex_def, ← StandardYoungTableau.toTableau_apply, YoungTableau.colIndex_apply]

/-- The cell of `T c` is `c`. -/
@[simp, grind =]
theorem cellOf_apply (T : StandardYoungTableau μ) (c : ↥μ.cells) :
    cellOf T (T c) = (c : ℕ × ℕ) := by
  rw [cellOf_def, ← StandardYoungTableau.toTableau_apply, Equiv.symm_apply_apply]

/-- Every label's cell lies in the diagram `μ`. -/
@[scoped simp]
theorem cellOf_mem (T : StandardYoungTableau μ) (m : Fin μ.card) : cellOf T m ∈ μ :=
  (T.toTableau.symm m).2

/-- The row and column of a label form a cell of `μ`. -/
theorem rowIndex_colIndex_mem (T : StandardYoungTableau μ) (m : Fin μ.card) :
    (rowIndex T m, colIndex T m) ∈ μ := by
  rw [← cellOf_eq_mk]; exact cellOf_mem T m

/-- Evaluating `T` at the cell of `m` recovers `m`. -/
@[scoped simp]
theorem apply_cellOf (T : StandardYoungTableau μ) (m : Fin μ.card)
    (h : cellOf T m ∈ μ := cellOf_mem T m) : T ⟨cellOf T m, h⟩ = m := by
  have hc : (⟨cellOf T m, h⟩ : ↥μ.cells) = T.toTableau.symm m := Subtype.ext rfl
  rw [← StandardYoungTableau.toTableau_apply, hc, Equiv.apply_symm_apply]

/-- Evaluating `T` at `(rowIndex T m, colIndex T m)` recovers `m`. -/
@[scoped simp]
theorem apply_rowIndex_colIndex (T : StandardYoungTableau μ) (m : Fin μ.card)
    (h : (rowIndex T m, colIndex T m) ∈ μ := rowIndex_colIndex_mem T m) :
    T ⟨(rowIndex T m, colIndex T m), h⟩ = m := by
  have hc : (⟨(rowIndex T m, colIndex T m), h⟩ : ↥μ.cells) = ⟨cellOf T m, cellOf_mem T m⟩ :=
    Subtype.ext (cellOf_eq_mk T m).symm
  rw [hc, apply_cellOf T]

/-- Distinct labels occupy distinct cells. -/
theorem cellOf_injective (T : StandardYoungTableau μ) : Function.Injective (cellOf T) :=
  fun _ _ h ↦ T.toTableau.symm.injective (Subtype.ext h)

/-- A label is uniquely determined by its row and column indices. -/
theorem rowIndex_colIndex_injective (T : StandardYoungTableau μ) :
    Function.Injective fun m ↦ (rowIndex T m, colIndex T m) :=
  fun x y h ↦ cellOf_injective T ((cellOf_eq_mk T x).trans (h.trans (cellOf_eq_mk T y).symm))

/-- The cell of `m` equals `c ∈ μ` if and only if `T` assigns `m` to `c`. -/
theorem cellOf_eq_iff (T : StandardYoungTableau μ) (m : Fin μ.card) {c : ℕ × ℕ} (hc : c ∈ μ) :
    cellOf T m = c ↔ T ⟨c, hc⟩ = m := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; exact apply_cellOf T m hc
  · rw [← h, cellOf_apply]

/-- Every row index of `T` is strictly less than `μ.colLen 0`. -/
theorem rowIndex_lt_colLen_zero (T : StandardYoungTableau μ) (m : Fin μ.card) :
    rowIndex T m < μ.colLen 0 :=
  YoungTableau.rowIndex_lt_colLen_zero T.toTableau m

/-- Every column index of `T` is strictly less than the length of its row. -/
theorem colIndex_lt_rowLen (T : StandardYoungTableau μ) (m : Fin μ.card) :
    colIndex T m < μ.rowLen (rowIndex T m) :=
  YoungTableau.colIndex_lt_rowLen T.toTableau m

/-- `maxCell` is the cell of the largest label `μ.card - 1`. -/
theorem maxCell_eq_cellOf (hμ : 0 < μ.card) (T : StandardYoungTableau μ) :
    T.maxCell hμ = cellOf T ⟨μ.card - 1, Nat.sub_lt hμ Nat.one_pos⟩ :=
  T.maxCell_eq_iff hμ (cellOf_mem T _) |>.mpr <| by rw [apply_cellOf T]; dsimp; omega

section OfTableau

variable (t : YoungTableau μ)
  (h : ∀ x y : Fin μ.card, x < y →
    YoungTableau.rowIndex t x < YoungTableau.rowIndex t y ∨
      YoungTableau.colIndex t x < YoungTableau.colIndex t y)

/-- Construct a `StandardYoungTableau` directly from a `YoungTableau` whose labels satisfy the
pairwise row-or-column strictness condition. -/
def ofTableau : StandardYoungTableau μ where
  toTableau := t
  row_strict' {i j₁ j₂} hj hcell := by
    let x := t ⟨(i, j₁), μ.up_left_mem le_rfl hj.le hcell⟩
    let y := t ⟨(i, j₂), hcell⟩
    by_contra! hyx
    rcases eq_or_lt_of_le hyx with hxy | hlt
    · have hcol := congrArg (YoungTableau.colIndex t) hxy
      simp only [YoungTableau.colIndex_apply] at hcol; exact hj.ne' hcol
    · rcases h y x hlt with hr | hc
      · simp only [y, x, YoungTableau.rowIndex_apply, lt_irrefl] at hr
      · simp only [y, x, YoungTableau.colIndex_apply] at hc; exact (hj.trans hc).false
  col_strict' {i₁ i₂ j} hi hcell := by
    let x := t ⟨(i₁, j), μ.up_left_mem hi.le le_rfl hcell⟩
    let y := t ⟨(i₂, j), hcell⟩
    by_contra! hyx
    rcases eq_or_lt_of_le hyx with hxy | hlt
    · have hrow := congrArg (YoungTableau.rowIndex t) hxy
      simp only [YoungTableau.rowIndex_apply] at hrow; exact hi.ne' hrow
    · rcases h y x hlt with hr | hc
      · simp only [y, x, YoungTableau.rowIndex_apply] at hr; exact (hi.trans hr).false
      · simp only [y, x, YoungTableau.colIndex_apply, lt_irrefl] at hc

/-- Underlying `YoungTableau` of `ofTableau`. -/
@[scoped simp]
theorem ofTableau_toTableau : (ofTableau t h).toTableau = t := (rfl)

/-- Cell evaluation of `ofTableau`. -/
@[simp, grind =]
theorem ofTableau_apply (c : ↥μ.cells) : ofTableau t h c = t c := (rfl)

/-- Row index of `ofTableau`. -/
@[simp, grind =]
theorem rowIndex_ofTableau (m : Fin μ.card) :
    rowIndex (ofTableau t h) m = YoungTableau.rowIndex t m := (rfl)

/-- Column index of `ofTableau`. -/
@[simp, grind =]
theorem colIndex_ofTableau (m : Fin μ.card) :
    colIndex (ofTableau t h) m = YoungTableau.colIndex t m := (rfl)

/-- Cell lookup of `ofTableau`. -/
@[simp, grind =]
theorem cellOf_ofTableau (m : Fin μ.card) :
    cellOf (ofTableau t h) m = (t.symm m : ℕ × ℕ) := (rfl)

end OfTableau

/-- **Ordering of distinct labels in a standard Young tableau.** Whenever `x < y`, either `y` lies
in a strictly lower row than `x` or `y` lies in a strictly further-right column than `x`. -/
theorem rowIndex_lt_or_colIndex_lt_of_lt (T : StandardYoungTableau μ) {x y : Fin μ.card}
    (hxy : x < y) : rowIndex T x < rowIndex T y ∨ colIndex T x < colIndex T y :=
  (exists_standardYoungTableau_toTableau_eq_iff_rowIndex_lt_or_colIndex_lt T.toTableau).mp
    ⟨T, rfl⟩ x y hxy

/-- In a nonempty standard Young tableau, the smallest label `0` always occupies `(0, 0)`. -/
@[simp, grind =]
theorem cellOf_zero (T : StandardYoungTableau μ) (hμ : 0 < μ.card) :
    cellOf T ⟨0, hμ⟩ = (0, 0) := by
  have h00 : (0, 0) ∈ μ :=
    μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) (cellOf_mem T ⟨0, hμ⟩)
  refine (cellOf_eq_iff T ⟨0, hμ⟩ h00).mpr ?_
  by_contra hne
  have hlt : (⟨0, hμ⟩ : Fin μ.card) < T ⟨(0, 0), h00⟩ :=
    Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv))
  rcases rowIndex_lt_or_colIndex_lt_of_lt T hlt with hr | hc
  · rw [rowIndex_apply] at hr; exact Nat.not_lt_zero _ hr
  · rw [colIndex_apply] at hc; exact Nat.not_lt_zero _ hc

/-- Label `0` lies in row `0`. -/
@[simp, grind =]
theorem rowIndex_zero (T : StandardYoungTableau μ) (hμ : 0 < μ.card) :
    rowIndex T ⟨0, hμ⟩ = 0 := by rw [← fst_cellOf, cellOf_zero T hμ]

/-- Label `0` lies in column `0`. -/
@[simp, grind =]
theorem colIndex_zero (T : StandardYoungTableau μ) (hμ : 0 < μ.card) :
    colIndex T ⟨0, hμ⟩ = 0 := by rw [← snd_cellOf, cellOf_zero T hμ]

/-- **Consecutive-entry row/column dichotomy.** For consecutive labels `m` and `m + 1` in a
standard Young tableau `T`, `m + 1` lies in a strictly lower row than `m` if and only if `m + 1`
lies weakly to the left of `m`. -/
theorem rowIndex_lt_succ_iff_colIndex_le (T : StandardYoungTableau μ) {m : ℕ}
    {hm₀ : m < μ.card} {hm₁ : m + 1 < μ.card} :
    rowIndex T ⟨m, hm₀⟩ < rowIndex T ⟨m + 1, hm₁⟩ ↔
      colIndex T ⟨m + 1, hm₁⟩ ≤ colIndex T ⟨m, hm₀⟩ := by
  let x : Fin μ.card := ⟨m, hm₀⟩
  let y : Fin μ.card := ⟨m + 1, hm₁⟩
  have hxy : x < y := Fin.lt_def.mpr (Nat.lt_succ_self m)
  constructor
  · intro hrow
    by_contra! hcol
    have hmem : (rowIndex T x, colIndex T y) ∈ μ :=
      μ.up_left_mem hrow.le le_rfl (rowIndex_colIndex_mem T y)
    let z : Fin μ.card := T ⟨(rowIndex T x, colIndex T y), hmem⟩
    have hxz : x < z := by
      have hlt := T.row_strict hcol hmem; rwa [apply_rowIndex_colIndex T x] at hlt
    have hzy : z < y := by
      have hlt := T.col_strict hrow (rowIndex_colIndex_mem T y)
      rwa [apply_rowIndex_colIndex T y] at hlt
    have hxz_val : m < z.val := hxz
    have hzy_val : z.val < m + 1 := hzy
    omega
  · intro hcol
    rcases rowIndex_lt_or_colIndex_lt_of_lt T hxy with hrow | hclt
    · exact hrow
    · exact absurd hclt hcol.not_gt

/-- Negated form of the consecutive-entry dichotomy: `m + 1` lies weakly above `m` if and only if
`m + 1` lies strictly to the right of `m`. -/
theorem rowIndex_succ_le_iff_colIndex_lt (T : StandardYoungTableau μ) {m : ℕ}
    {hm₀ : m < μ.card} {hm₁ : m + 1 < μ.card} :
    rowIndex T ⟨m + 1, hm₁⟩ ≤ rowIndex T ⟨m, hm₀⟩ ↔
      colIndex T ⟨m, hm₀⟩ < colIndex T ⟨m + 1, hm₁⟩ := by
  rw [← not_lt, rowIndex_lt_succ_iff_colIndex_le T, not_le]

/-! ### Compatibility with Transpose, Restrict, and Extend -/

/-- Row index in the transposed tableau equals the column index in the original tableau. -/
@[simp, grind =]
theorem rowIndex_transpose (T : StandardYoungTableau μ) (m : Fin μ.transpose.card) :
    rowIndex T.transpose m = colIndex T (Fin.cast (YoungDiagram.card_transpose μ) m) := by
  rw [rowIndex_def, colIndex_def, StandardYoungTableau.transpose_toTableau,
    YoungTableau.rowIndex_transpose]

/-- Column index in the transposed tableau equals the row index in the original tableau. -/
@[simp, grind =]
theorem colIndex_transpose (T : StandardYoungTableau μ) (m : Fin μ.transpose.card) :
    colIndex T.transpose m = rowIndex T (Fin.cast (YoungDiagram.card_transpose μ) m) := by
  rw [colIndex_def, rowIndex_def, StandardYoungTableau.transpose_toTableau,
    YoungTableau.colIndex_transpose]

/-- Cell of `m` in the transposed tableau swaps the coordinates of `m`'s cell in `T`. -/
@[simp, grind =]
theorem cellOf_transpose (T : StandardYoungTableau μ) (m : Fin μ.transpose.card) :
    cellOf T.transpose m = (cellOf T (Fin.cast (YoungDiagram.card_transpose μ) m)).swap := by
  ext <;> simp

/-- Restricting a standard Young tableau by deleting the corner of the maximum label preserves the
cell of every smaller label. -/
@[simp, grind =]
theorem cellOf_restrict {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau μ) (hT : (T ⟨c, hc.mem⟩).val + 1 = μ.card)
    (m : Fin (YoungDiagram.erase μ c).card) :
    cellOf (StandardYoungTableau.restrict hc T hT) m =
      cellOf T ⟨m.val, by have := m.isLt; have := hc.card_erase; omega⟩ := by
  symm
  have hd_erase : cellOf (StandardYoungTableau.restrict hc T hT) m ∈ YoungDiagram.erase μ c :=
    cellOf_mem (StandardYoungTableau.restrict hc T hT) m
  have hd : cellOf (StandardYoungTableau.restrict hc T hT) m ∈ μ :=
    YoungDiagram.mem_of_mem_erase hd_erase
  refine (cellOf_eq_iff T _ hd).mpr (Fin.ext ?_)
  rw [← StandardYoungTableau.restrict_apply_val hc T hT
    ⟨cellOf (StandardYoungTableau.restrict hc T hT) m, hd_erase⟩, apply_cellOf]

/-- Restricting at a corner preserves `rowIndex` on smaller labels. -/
@[simp, grind =]
theorem rowIndex_restrict {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau μ) (hT : (T ⟨c, hc.mem⟩).val + 1 = μ.card)
    (m : Fin (YoungDiagram.erase μ c).card) :
    rowIndex (StandardYoungTableau.restrict hc T hT) m =
      rowIndex T ⟨m.val, by have := m.isLt; have := hc.card_erase; omega⟩ := by
  rw [← fst_cellOf, cellOf_restrict, fst_cellOf]

/-- Restricting at a corner preserves `colIndex` on smaller labels. -/
@[simp, grind =]
theorem colIndex_restrict {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau μ) (hT : (T ⟨c, hc.mem⟩).val + 1 = μ.card)
    (m : Fin (YoungDiagram.erase μ c).card) :
    colIndex (StandardYoungTableau.restrict hc T hT) m =
      colIndex T ⟨m.val, by have := m.isLt; have := hc.card_erase; omega⟩ := by
  rw [← snd_cellOf, cellOf_restrict, snd_cellOf]

/-- Extending a standard Young tableau at a corner preserves `cellOf` on all labels strictly below
`μ.card - 1`. -/
@[simp, grind =]
theorem cellOf_extend_of_lt {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) {m : Fin μ.card}
    (hm : m.val < (YoungDiagram.erase μ c).card) :
    cellOf (StandardYoungTableau.extend hc T) m = cellOf T ⟨m.val, hm⟩ := by
  have hd_erase : cellOf T ⟨m.val, hm⟩ ∈ YoungDiagram.erase μ c := cellOf_mem T ⟨m.val, hm⟩
  obtain ⟨hd, hne⟩ := hc.mem_erase_iff.mp hd_erase
  refine (cellOf_eq_iff (StandardYoungTableau.extend hc T) m hd).mpr (Fin.ext ?_)
  rw [StandardYoungTableau.extend_apply_val_of_ne hc T ⟨cellOf T ⟨m.val, hm⟩, hd⟩ hne,
    apply_cellOf T]

/-- Extending at a corner preserves `rowIndex` on smaller labels. -/
@[simp, grind =]
theorem rowIndex_extend_of_lt {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) {m : Fin μ.card}
    (hm : m.val < (YoungDiagram.erase μ c).card) :
    rowIndex (StandardYoungTableau.extend hc T) m = rowIndex T ⟨m.val, hm⟩ := by
  rw [← fst_cellOf, cellOf_extend_of_lt hc T hm, fst_cellOf]

/-- Extending at a corner preserves `colIndex` on smaller labels. -/
@[simp, grind =]
theorem colIndex_extend_of_lt {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) {m : Fin μ.card}
    (hm : m.val < (YoungDiagram.erase μ c).card) :
    colIndex (StandardYoungTableau.extend hc T) m = colIndex T ⟨m.val, hm⟩ := by
  rw [← snd_cellOf, cellOf_extend_of_lt hc T hm, snd_cellOf]

/-- Extending at a corner places the maximum label `μ.card - 1` at `c`. -/
theorem cellOf_extend_of_succ_eq {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) {m : Fin μ.card}
    (hm : m.val + 1 = μ.card) : cellOf (StandardYoungTableau.extend hc T) m = c := by
  refine (cellOf_eq_iff (StandardYoungTableau.extend hc T) m hc.mem).mpr (Fin.ext ?_)
  have hmax := StandardYoungTableau.extend_apply_self hc T; omega

/-! ### The `(h, α)`-Row-Increasing Condition -/

/-- **The $(h, \alpha)$-condition on a standard Young tableau.** A tableau `T` of shape `μ`
satisfies `IsRowIncreasing h α T` when `h + α ≤ μ.card` and the `h` consecutive 0-indexed labels
`α, α + 1, …, α + h - 1` (corresponding to `1 + α, …, h + α` in 1-indexed notation) occupy
strictly increasing rows: $R_T(\alpha + i) < R_T(\alpha + i + 1)$ for all $i + 1 < h$. -/
def IsRowIncreasing (h α : ℕ) (T : StandardYoungTableau μ) : Prop :=
  ∃ hle : h + α ≤ μ.card, ∀ (i : ℕ) (hi : i + 1 < h),
    rowIndex T ⟨α + i, by omega⟩ < rowIndex T ⟨α + i + 1, by omega⟩

/-- Defining characterization of `IsRowIncreasing`. -/
theorem isRowIncreasing_iff {h α : ℕ} {T : StandardYoungTableau μ} :
    IsRowIncreasing h α T ↔
      ∃ hle : h + α ≤ μ.card, ∀ (i : ℕ) (hi : i + 1 < h),
        rowIndex T ⟨α + i, by omega⟩ < rowIndex T ⟨α + i + 1, by omega⟩ :=
  Iff.rfl

/-- Characterization of `IsRowIncreasing` under `h + α ≤ μ.card`. -/
theorem isRowIncreasing_iff_of_le {h α : ℕ} (hle : h + α ≤ μ.card)
    (T : StandardYoungTableau μ) :
    IsRowIncreasing h α T ↔
      ∀ (i : ℕ) (hi : i + 1 < h),
        rowIndex T ⟨α + i, by omega⟩ < rowIndex T ⟨α + i + 1, by omega⟩ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hle, h⟩⟩

/-- Decidability of the $(h, \alpha)$-condition on standard Young tableaux. -/
instance instDecidableIsRowIncreasing (h α : ℕ) (T : StandardYoungTableau μ) :
    Decidable (IsRowIncreasing h α T) :=
  if hle : h + α ≤ μ.card then
    decidable_of_iff
      (∀ i : Fin (h - 1),
        rowIndex T ⟨α + i.1, by omega⟩ < rowIndex T ⟨α + i.1 + 1, by omega⟩)
      ⟨fun hf ↦ isRowIncreasing_iff.mpr ⟨hle, fun i hi ↦ hf ⟨i, by omega⟩⟩,
       fun h i ↦ (isRowIncreasing_iff.mp h).2 i.1 (by omega)⟩
  else
    isFalse fun h ↦ hle (isRowIncreasing_iff.mp h).1

namespace IsRowIncreasing

/-- `IsRowIncreasing h α T` entails the domain bound `h + α ≤ μ.card`. -/
theorem add_le_card {h α : ℕ} {T : StandardYoungTableau μ}
    (hT : IsRowIncreasing h α T) : h + α ≤ μ.card := hT.1

/-- Transitive form of `IsRowIncreasing`: for `i < j < h`, the label `α + i` lies in a strictly
higher row than `α + j`. -/
theorem rowIndex_lt {h α : ℕ} {T : StandardYoungTableau μ}
    (hT : IsRowIncreasing h α T) {i j : ℕ} (hij : i < j) (hj : j < h) :
    rowIndex T ⟨α + i, by have := hT.1; omega⟩ <
      rowIndex T ⟨α + j, by have := hT.1; omega⟩ := by
  obtain ⟨hle, hstep⟩ := hT
  induction j with
  | zero => omega
  | succ j ih =>
    have hj_eq : (⟨α + (j + 1), by omega⟩ : Fin μ.card) = ⟨α + j + 1, by omega⟩ :=
      Fin.ext (Nat.add_assoc α j 1).symm
    rw [hj_eq]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · exact hstep i hj
    · exact (ih hlt (Nat.lt_of_succ_lt hj)).trans (hstep j hj)

/-- Along the restricted block `α, …, α + h - 1`, the `i`-th entry sits in row at least `i`. -/
theorem le_rowIndex {h α : ℕ} {T : StandardYoungTableau μ}
    (hT : IsRowIncreasing h α T) {i : ℕ} (hi : i < h) :
    i ≤ rowIndex T ⟨α + i, by have := hT.1; omega⟩ := by
  obtain ⟨hle, hstep⟩ := hT
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hprev := ih (Nat.lt_of_succ_lt hi)
    have hlt := hstep i hi
    have hi_eq : (⟨α + (i + 1), by omega⟩ : Fin μ.card) = ⟨α + i + 1, by omega⟩ :=
      Fin.ext (Nat.add_assoc α i 1).symm
    rw [hi_eq]; omega

/-- Any tableau satisfying the $(h, \alpha)$-condition has shape height at least `h`. -/
theorem le_colLen_zero {h α : ℕ} {T : StandardYoungTableau μ}
    (hT : IsRowIncreasing h α T) : h ≤ μ.colLen 0 := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact Nat.zero_le _
  · have hle := hT.le_rowIndex (i := h - 1) (by omega)
    have hlt := rowIndex_lt_colLen_zero T ⟨α + (h - 1), by have := hT.1; omega⟩
    omega

end IsRowIncreasing

/-- For `h = 0`, the $(0, \alpha)$-condition holds vacuously whenever `α ≤ μ.card`. -/
theorem isRowIncreasing_zero {α : ℕ} (hα : α ≤ μ.card) (T : StandardYoungTableau μ) :
    IsRowIncreasing 0 α T := ⟨by omega, fun _ hi ↦ by omega⟩

/-- For `h = 1`, the $(1, \alpha)$-condition holds vacuously whenever `1 + α ≤ μ.card`. -/
theorem isRowIncreasing_one {α : ℕ} (hα : 1 + α ≤ μ.card) (T : StandardYoungTableau μ) :
    IsRowIncreasing 1 α T := ⟨hα, fun _ hi ↦ by omega⟩

/-- For `h = 2` and `2 + α ≤ μ.card`, `IsRowIncreasing 2 α T` reduces to the single comparison
`rowIndex T ⟨α, _⟩ < rowIndex T ⟨α + 1, _⟩`. -/
theorem isRowIncreasing_two_iff {α : ℕ} (hα : 2 + α ≤ μ.card) (T : StandardYoungTableau μ) :
    IsRowIncreasing 2 α T ↔ rowIndex T ⟨α, by omega⟩ < rowIndex T ⟨α + 1, by omega⟩ := by
  rw [isRowIncreasing_iff_of_le hα]
  refine ⟨fun h ↦ h 0 (by omega), fun h i hi ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  simpa using h

/-- No tableau satisfies `IsRowIncreasing h α` when `μ` has fewer than `h` rows. -/
theorem not_isRowIncreasing_of_colLen_lt {h α : ℕ} (hcol : μ.colLen 0 < h)
    (T : StandardYoungTableau μ) : ¬ IsRowIncreasing h α T :=
  fun hT ↦ hcol.not_ge hT.le_colLen_zero

/-- No tableau satisfies `IsRowIncreasing h α` when `μ.card < h + α`. -/
theorem not_isRowIncreasing_of_card_lt {h α : ℕ} (hcard : μ.card < h + α)
    (T : StandardYoungTableau μ) : ¬ IsRowIncreasing h α T :=
  fun hT ↦ hcard.not_ge hT.add_le_card

/-- On a diagram with at most one column (`μ.rowLen 0 ≤ 1`), every standard Young tableau
satisfies the $(h, \alpha)$-condition whenever `h + α ≤ μ.card`. -/
theorem isRowIncreasing_of_rowLen_le_one (hμ : μ.rowLen 0 ≤ 1) {h α : ℕ}
    (hle : h + α ≤ μ.card) (T : StandardYoungTableau μ) : IsRowIncreasing h α T := by
  refine ⟨hle, fun i hi ↦ ?_⟩
  have hcol0 : ∀ x : Fin μ.card, colIndex T x = 0 := fun x ↦
    (YoungDiagram.mem_iff_of_rowLen_le_one hμ).mp (rowIndex_colIndex_mem T x) |>.2
  have hlt : (⟨α + i, by omega⟩ : Fin μ.card) < ⟨α + i + 1, by omega⟩ :=
    Fin.lt_def.mpr (Nat.lt_succ_self _)
  exact (T.lt_iff_rowIndex_lt ((hcol0 _).trans (hcol0 _).symm)).mp hlt

/-- **First-column characterization for $\alpha = 0$.** When `h ≤ μ.card`, a standard Young tableau
`T` satisfies the $(h, 0)$-condition if and only if for each `i < h` the label `i` sits at the
beginning `(i, 0)` of row `i`. -/
theorem isRowIncreasing_zero_right_iff_cellOf {h : ℕ} (hh : h ≤ μ.card)
    (T : StandardYoungTableau μ) :
    IsRowIncreasing h 0 T ↔ ∀ (i : ℕ) (hi : i < h), cellOf T ⟨i, by omega⟩ = (i, 0) := by
  constructor
  · intro hT i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hri : i ≤ rowIndex T ⟨i, by omega⟩ := by simpa using hT.le_rowIndex hi
      have hi0 : (i, 0) ∈ μ :=
        μ.up_left_mem hri (Nat.zero_le _) (rowIndex_colIndex_mem T ⟨i, by omega⟩)
      refine (cellOf_eq_iff T ⟨i, by omega⟩ hi0).mpr ?_
      let x : Fin μ.card := T ⟨(i, 0), hi0⟩
      have hx_le : x ≤ ⟨i, by omega⟩ := by
        by_contra! hlt
        rcases rowIndex_lt_or_colIndex_lt_of_lt T hlt with hr | hc
        · rw [rowIndex_apply] at hr; exact hri.not_gt hr
        · rw [colIndex_apply] at hc; exact Nat.not_lt_zero _ hc
      rcases eq_or_lt_of_le hx_le with hxeq | hxlt
      · exact hxeq
      · have hxval : x.val < i := hxlt
        have hcell := ih x.val hxval (hxval.trans hi)
        have hrx : rowIndex T x = x.val := by
          rw [← fst_cellOf, show x = ⟨x.val, by omega⟩ from rfl, hcell]
        rw [rowIndex_apply] at hrx; dsimp at hrx; omega
  · intro hcell
    refine ⟨by omega, fun i hi ↦ ?_⟩
    have h1 : rowIndex T ⟨0 + i, by omega⟩ = i := by
      have heq : (⟨0 + i, by omega⟩ : Fin μ.card) = ⟨i, by omega⟩ := Fin.ext (Nat.zero_add i)
      rw [heq, ← fst_cellOf, hcell i (Nat.lt_of_succ_lt hi)]
    have h2 : rowIndex T ⟨0 + i + 1, by omega⟩ = i + 1 := by
      have heq : (⟨0 + i + 1, by omega⟩ : Fin μ.card) = ⟨i + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq, ← fst_cellOf, hcell (i + 1) hi]
    rw [h1, h2]; exact Nat.lt_succ_self i

end Coordinates

/-! ### The Restricted Tableau Set `restrictedSYT` and Count `restrictedStandardCount` -/

/-- The finite set $\mathrm{SYT}_{h, \alpha}(\mu)$ of standard Young tableaux of shape `μ`
satisfying the $(h, \alpha)$-row-increasing condition. -/
noncomputable def restrictedSYT (μ : YoungDiagram) (h α : ℕ) :
    Finset (StandardYoungTableau μ) :=
  Finset.univ.filter (IsRowIncreasing h α)

/-- The cardinality $f_{h, \alpha}^\mu = |\mathrm{SYT}_{h, \alpha}(\mu)|$ of restricted standard
Young tableaux of shape `μ` with parameters `(h, α)`. -/
noncomputable def restrictedStandardCount (μ : YoungDiagram) (h α : ℕ) : ℕ :=
  (restrictedSYT μ h α).card

/-- Definitional formula for `restrictedSYT`. -/
theorem restrictedSYT_def (μ : YoungDiagram) (h α : ℕ) :
    restrictedSYT μ h α = Finset.univ.filter (IsRowIncreasing h α) := (rfl)

/-- Definitional formula for `restrictedStandardCount`. -/
theorem restrictedStandardCount_def (μ : YoungDiagram) (h α : ℕ) :
    restrictedStandardCount μ h α = (restrictedSYT μ h α).card := (rfl)

/-- Membership in `restrictedSYT μ h α` is `IsRowIncreasing h α`. -/
@[scoped simp]
theorem mem_restrictedSYT {μ : YoungDiagram} {h α : ℕ} {T : StandardYoungTableau μ} :
    T ∈ restrictedSYT μ h α ↔ IsRowIncreasing h α T := by
  rw [restrictedSYT_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ T)

/-- Cardinality of `restrictedSYT μ h α`. -/
@[scoped simp]
theorem card_restrictedSYT (μ : YoungDiagram) (h α : ℕ) :
    (restrictedSYT μ h α).card = restrictedStandardCount μ h α := (rfl)

/-- For `h = 0` and `α ≤ μ.card`, every standard tableau lies in `restrictedSYT μ 0 α`. -/
@[simp, grind =]
theorem restrictedSYT_zero {μ : YoungDiagram} {α : ℕ} (hα : α ≤ μ.card) :
    restrictedSYT μ 0 α = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun T ↦
    mem_restrictedSYT.mpr (isRowIncreasing_zero hα T)

/-- For `h = 0` and `α ≤ μ.card`, `restrictedStandardCount μ 0 α = standardCount μ`. -/
@[simp, grind =]
theorem restrictedStandardCount_zero {μ : YoungDiagram} {α : ℕ} (hα : α ≤ μ.card) :
    restrictedStandardCount μ 0 α = standardCount μ := by
  rw [restrictedStandardCount_def, restrictedSYT_zero hα, Finset.card_univ, standardCount_def]

/-- For `h = 1` and `1 + α ≤ μ.card`, every standard tableau lies in `restrictedSYT μ 1 α`. -/
@[simp, grind =]
theorem restrictedSYT_one {μ : YoungDiagram} {α : ℕ} (hα : 1 + α ≤ μ.card) :
    restrictedSYT μ 1 α = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun T ↦
    mem_restrictedSYT.mpr (isRowIncreasing_one hα T)

/-- For `h = 1` and `1 + α ≤ μ.card`, `restrictedStandardCount μ 1 α = standardCount μ`. -/
@[simp, grind =]
theorem restrictedStandardCount_one {μ : YoungDiagram} {α : ℕ} (hα : 1 + α ≤ μ.card) :
    restrictedStandardCount μ 1 α = standardCount μ := by
  rw [restrictedStandardCount_def, restrictedSYT_one hα, Finset.card_univ, standardCount_def]

/-- When `μ` has fewer than `h` rows, `restrictedSYT μ h α` is empty. -/
@[simp, grind =]
theorem restrictedSYT_eq_empty_of_colLen_lt {μ : YoungDiagram} {h α : ℕ}
    (hcol : μ.colLen 0 < h) : restrictedSYT μ h α = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun T hT ↦
    not_isRowIncreasing_of_colLen_lt hcol T (mem_restrictedSYT.mp hT)

/-- When `μ` has fewer than `h` rows, `restrictedStandardCount μ h α = 0`. -/
@[simp, grind =]
theorem restrictedStandardCount_eq_zero_of_colLen_lt {μ : YoungDiagram} {h α : ℕ}
    (hcol : μ.colLen 0 < h) : restrictedStandardCount μ h α = 0 := by
  rw [restrictedStandardCount_def, restrictedSYT_eq_empty_of_colLen_lt hcol, Finset.card_empty]

/-- When `μ.card < h + α`, `restrictedSYT μ h α` is empty. -/
@[simp, grind =]
theorem restrictedSYT_eq_empty_of_card_lt {μ : YoungDiagram} {h α : ℕ}
    (hcard : μ.card < h + α) : restrictedSYT μ h α = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun T hT ↦
    not_isRowIncreasing_of_card_lt hcard T (mem_restrictedSYT.mp hT)

/-- When `μ.card < h + α`, `restrictedStandardCount μ h α = 0`. -/
@[simp, grind =]
theorem restrictedStandardCount_eq_zero_of_card_lt {μ : YoungDiagram} {h α : ℕ}
    (hcard : μ.card < h + α) : restrictedStandardCount μ h α = 0 := by
  rw [restrictedStandardCount_def, restrictedSYT_eq_empty_of_card_lt hcard, Finset.card_empty]

/-- On a diagram with at most one column, `restrictedSYT μ h α = Finset.univ` whenever
`h + α ≤ μ.card`. -/
theorem restrictedSYT_of_rowLen_le_one {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ 1) {h α : ℕ}
    (hle : h + α ≤ μ.card) : restrictedSYT μ h α = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun T ↦
    mem_restrictedSYT.mpr (isRowIncreasing_of_rowLen_le_one hμ hle T)

/-- On a diagram with at most one column, `restrictedStandardCount μ h α = 1` whenever
`h + α ≤ μ.card`. -/
theorem restrictedStandardCount_of_rowLen_le_one {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ 1)
    {h α : ℕ} (hle : h + α ≤ μ.card) : restrictedStandardCount μ h α = 1 := by
  rw [restrictedStandardCount_def, restrictedSYT_of_rowLen_le_one hμ hle, Finset.card_univ,
    ← standardCount_def]
  exact standardCount_eq_one_of_rowLen_le_one hμ

/-- On the single-column vertical shape $(1^k)$, there is a unique restricted standard Young
tableau for every $h + \alpha \le k$. -/
@[simp, grind =]
theorem restrictedStandardCount_vertical {k h α : ℕ} (hle : h + α ≤ k) :
    restrictedStandardCount (YoungDiagram.vertical k) h α = 1 := by
  refine restrictedStandardCount_of_rowLen_le_one ?_ ?_
  · rw [YoungDiagram.rowLen_vertical]; split_ifs <;> omega
  · simpa only [YoungDiagram.card_vertical] using hle

/-- **First-column characterization of $\mathrm{SYT}_{h, 0}(\mu)$.** For `h ≤ μ.card`, a standard
Young tableau `T` belongs to `restrictedSYT μ h 0` if and only if for every `i < h` the label `i`
occupies cell `(i, 0)`. -/
theorem mem_restrictedSYT_zero_iff_cellOf {μ : YoungDiagram} {h : ℕ} (hh : h ≤ μ.card)
    {T : StandardYoungTableau μ} :
    T ∈ restrictedSYT μ h 0 ↔ ∀ (i : ℕ) (hi : i < h), cellOf T ⟨i, by omega⟩ = (i, 0) := by
  rw [mem_restrictedSYT, isRowIncreasing_zero_right_iff_cellOf hh]

/-- Dual first-column characterization of $\mathrm{SYT}_{h, 0}(\mu)$ when `h ≤ μ.colLen 0`: the
first `h` rows begin with their respective 0-indexed row numbers `0, …, h - 1`. -/
theorem mem_restrictedSYT_zero_iff_apply_first_col {μ : YoungDiagram} {h : ℕ}
    (hh : h ≤ μ.colLen 0) {T : StandardYoungTableau μ} :
    T ∈ restrictedSYT μ h 0 ↔
      ∀ (i : ℕ) (hi : i < h),
        (T ⟨(i, 0), YoungDiagram.mem_iff_lt_colLen.mpr (hi.trans_le hh)⟩).val = i := by
  have hcard : h ≤ μ.card := by
    have hsub : (Finset.range h).image (fun i ↦ (i, 0)) ⊆ μ.cells := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      exact (YoungDiagram.mem_cells (i, 0)).mpr
        (YoungDiagram.mem_iff_lt_colLen.mpr ((Finset.mem_range.mp hi).trans_le hh))
    have hinj : Function.Injective fun i : ℕ ↦ (i, (0 : ℕ)) := fun _ _ h ↦ congrArg Prod.fst h
    simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsub
  rw [mem_restrictedSYT_zero_iff_cellOf hcard]
  refine forall₂_congr fun i hi ↦ ?_
  rw [cellOf_eq_iff T ⟨i, by omega⟩
    (YoungDiagram.mem_iff_lt_colLen.mpr (hi.trans_le hh)), Fin.ext_iff]

end Papers.arxiv_2410_16758
