module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan D. Farley, Murali K. Srinivasan,
   "Subspaces, subsets, and Motzkin paths", arXiv:2407.06559, https://arxiv.org/abs/2407.06559,
   DOI: https://doi.org/10.1016/j.ejc.2025.104173. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06559.ColumnOps

/-!
# Column Insertion and Deletion–Insertion Inverses

This module formalizes the second part of Section 3.3 (and the arbitrary-field extension in the
Section 3 remark) of Jonathan D. Farley and Murali K. Srinivasan,
*"Subspaces, subsets, and Motzkin paths"* (`arXiv:2407.06559`), over an arbitrary field `F`:

1. **Single-column insertion `insMatrix` and Lemma 3.9**: inserting an inessential nonpivotal
   column `j` as a new pivotal column into a reduced row-echelon matrix `M` via a rank-one
   update governed by `vvPhi s`, preserving RREF, nonzero rows, lexically first basis indices of
   the section matrix, and the associated Motzkin path `psiPath`.
2. **Mutual-inverse identities (Lemma 3.10)**: proving both `delMatrix (insMatrix M j) j = M` and
   `(insMatrix (delMatrix M j) j).submatrix (Fin.cast hk.symm) id = M` (and the corresponding
   row-span equalities).
3. **Entrywise, row, and section API**: exposing `insB`, `insA`, `insNewRow`, `insRowMap`,
   `insLinearMap`, and section-preservation lemmas for columns `< j`, supporting multi-column
   insertion/deletion and concrete matrix computations.

## Main declarations

- `insB`, `insB_def`, `insA`, `insA_def`, `insNewRow`, `insNewRow_def`, `insMatrixAux`,
  `insMatrix`, `insMatrix_def`, `insRowMap`, `insRowMap_def`.
- `insMatrix_apply_lt`, `insMatrix_apply_eq`, `insMatrix_apply_gt`, `insMatrix_row_lt`,
  `insMatrix_row_eq`, `insMatrix_row_gt`, `insMatrix_apply_col_lt`, `insMatrix_apply_col_eq`,
  `insMatrix_apply_col_gt_lt`, `insMatrix_apply_col_gt_ge`.
- `isReducedRowEchelon_insMatrix`, `row_ne_zero_insMatrix`, `span_range_le_insMatrix`,
  `leftPivots_insMatrix`, `isPivotCol_insMatrix`, `sectionRows_insMatrix_eq`,
  `sectionCol_eq_dotProduct_insB`, `insLinearMap`, `insLinearMap_injective`,
  `forall_vecMul_eq_zero_iff_insMatrix`, `lexBasisIndices_insMatrix`,
  `linearIndependent_rows_insMatrix_iff`, `lexBasisSubmatrix_insMatrix_eq`,
  `not_isEssential_insMatrix`, `rightPivots_insMatrix`, `psiPath_insMatrix`.
- `delMatrix_insMatrix`, `span_range_delMatrix_insMatrix`, `insMatrix_delMatrix`,
  `span_range_insMatrix_delMatrix`.
- `sectionRows_mono`, `sectionRows_insMatrix_of_lt`, `sectionCol_insMatrix_of_lt`.

## Source correspondence (`bp.tex`, Section 3 & Remark)

- Lines 1345–1406: `insMatrix` and Lemma 3.9.
- Lines 1408–1441: Lemma 3.10.
- Lines 1656–1669 (Remark): full generality over an arbitrary field `F`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_06559

open scoped Matrix

/-! ### Section 3.3.2: Column Insertion Definitions and Entry Formulas -/

section InsDefs

/-- Vector `b` of entries of `sectionCol M j` at the lexically first basis row indices of
`sectionMatrix M j`. -/
noncomputable def insB {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) : Fin (sectionMatrix M j).rank → F :=
  fun l ↦ sectionCol M j (lexBasisRowIdx (sectionMatrix M j) l)

/-- Definitional equation for `insB`. -/
theorem insB_def {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) :
    insB M j = fun l ↦ sectionCol M j (lexBasisRowIdx (sectionMatrix M j) l) := rfl

/-- Entrywise evaluation of `insB`. -/
@[simp] theorem insB_apply {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) (l : Fin (sectionMatrix M j).rank) :
    insB M j l = sectionCol M j (lexBasisRowIdx (sectionMatrix M j) l) := rfl

/-- Tail row vector `a = (φ_s(b) Γ(b, φ_s(b))⁻¹) N_L` placed at columns strictly to the right of
`j` in the inserted row. -/
noncomputable def insA {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) : Fin (n - 1 - j.val) → F :=
  let N := sectionMatrix M j
  let b := insB M j
  let c := vvPhi N.rank b
  (c ᵥ* smInv b c) ᵥ* lexBasisSubmatrix N

/-- Definitional equation for `insA`. -/
theorem insA_def {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) :
    insA M j =
      ((vvPhi (sectionMatrix M j).rank (insB M j) ᵥ*
          smInv (insB M j) (vvPhi (sectionMatrix M j).rank (insB M j))) ᵥ*
        lexBasisSubmatrix (sectionMatrix M j)) := rfl

/-- The new row `(0, ..., 0, 1, insA M j)` inserted at row position `sectionRows M j`. -/
noncomputable def insNewRow {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) (col : Fin n) : F :=
  if col < j then 0
  else if hgt : j < col then
    insA M j ⟨col.val - (j.val + 1), by have := col.isLt; change j.val < col.val at hgt; omega⟩
  else 1

/-- Definitional equation for `insNewRow`. -/
theorem insNewRow_def {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) (col : Fin n) :
    insNewRow M j col =
      if col < j then 0
      else if hgt : j < col then
        insA M j ⟨col.val - (j.val + 1), by have := col.isLt; change j.val < col.val at hgt; omega⟩
      else 1 := rfl

/-- Evaluation of `insNewRow M j` at columns strictly to the left of `j`. -/
theorem insNewRow_apply_lt {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) {j col : Fin n} (hcol : col < j) :
    insNewRow M j col = 0 := by
  rw [insNewRow_def, ite_eq_left hcol]

/-- Evaluation of `insNewRow M j` at column `j`. -/
@[simp] theorem insNewRow_apply_eq {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) :
    insNewRow M j j = 1 := by
  rw [insNewRow_def, ite_eq_right (lt_irrefl j), dite_eq_right (lt_irrefl j)]

/-- Evaluation of `insNewRow M j` at columns strictly to the right of `j`. -/
theorem insNewRow_apply_gt {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) {j col : Fin n} (hcol : j < col) :
    insNewRow M j col =
      insA M j
        ⟨col.val - (j.val + 1), by have := col.isLt; change j.val < col.val at hcol; omega⟩ := by
  rw [insNewRow_def, ite_eq_right (not_lt_of_gt hcol), dite_eq_left hcol]

/-- Evaluation of `insNewRow M j` at `tailCol j c'`. -/
@[simp] theorem insNewRow_apply_tailCol {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) (c' : Fin (n - 1 - j.val)) :
    insNewRow M j (tailCol j c') = insA M j c' := by
  rw [insNewRow_apply_gt M (lt_tailCol j c')]
  congr 1
  ext
  simp [tailCol_val]

/-- If every row of `sectionMatrix M j` vanishes at column `c'`, then `insA M j c' = 0`. -/
theorem insA_eq_zero_of_col_eq_zero {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} {j : Fin n} {c' : Fin (n - 1 - j.val)}
    (hzero : ∀ u : Fin (sectionRows M j), sectionMatrix M j u c' = 0) :
    insA M j c' = 0 := by
  rw [insA_def, Matrix.vecMul, dotProduct]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [lexBasisSubmatrix_apply, hzero _, mul_zero]

/-- If `r₂.val ≥ sectionRows M j`, then `insNewRow M j` vanishes at the leading pivot column of
row `r₂`. -/
theorem insNewRow_eq_zero_of_isLeadingEntry {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    {r₂ : Fin k} (hr₂ : ¬ r₂.val < sectionRows M j) :
    insNewRow M j (matrixPivotCol hM.isRowEchelon hM0 r₂) = 0 := by
  have hp := isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0
  have hle_not : ¬ matrixPivotCol hM.isRowEchelon hM0 r₂ ≤ j :=
    mt (val_lt_sectionRows_iff hM.isRowEchelon hM0 j r₂).mpr hr₂
  have hgt : j < matrixPivotCol hM.isRowEchelon hM0 r₂ := lt_of_not_ge hle_not
  obtain ⟨c', hc'⟩ := (lt_iff_exists_tailCol j _).mp hgt
  rw [← hc', insNewRow_apply_tailCol]
  refine insA_eq_zero_of_col_eq_zero fun u ↦ ?_
  rw [sectionMatrix_apply, hc']
  have hlt_r : u.castLE (sectionRows_le M j) < r₂ :=
    Fin.mk_lt_mk.mpr (lt_of_lt_of_le u.isLt (not_lt.mp hr₂))
  exact hM.eq_zero hlt_r (hp r₂)

/-- Auxiliary data-carrying insertion of an inessential nonpivotal column `j` into `M`. -/
noncomputable def insMatrixAux {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) : Matrix (Fin (k + 1)) (Fin n) F :=
  let m := sectionRows M j
  Matrix.of fun i col ↦
    if hi : i.val < m then
      M ⟨i.val, Nat.lt_of_lt_of_le hi (sectionRows_le M j)⟩ col -
        sectionCol M j ⟨i.val, hi⟩ * insNewRow M j col
    else if heq : i.val = m then
      insNewRow M j col
    else
      M ⟨i.val - 1, by have := i.isLt; omega⟩ col

/-- Insert an inessential nonpivotal column `j` into `M : Matrix (Fin k) (Fin n) F`. Totalized as
`0` if `M` is not RREF with nonzero rows or `j` is not an inessential nonpivotal column. -/
noncomputable def insMatrix {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) : Matrix (Fin (k + 1)) (Fin n) F :=
  let _ := Classical.propDecidable
  if _h : M.IsReducedRowEchelon ∧ (∀ i, M i ≠ 0) ∧ ¬ IsPivotCol M j ∧ ¬ IsEssential M j then
    insMatrixAux M j
  else 0

/-- Definitional equation for `insMatrix`. -/
theorem insMatrix_def {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) :
    insMatrix M j =
      let _ := Classical.propDecidable
      if _h : M.IsReducedRowEchelon ∧ (∀ i, M i ≠ 0) ∧ ¬ IsPivotCol M j ∧ ¬ IsEssential M j then
        insMatrixAux M j
      else 0 := rfl

section InsAccessors

/-- Entrywise formula for `insMatrix M j` on rows strictly above `sectionRows M j`. -/
theorem insMatrix_apply_lt {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j)
    {i : Fin (k + 1)} (hi : i.val < sectionRows M j) (col : Fin n) :
    insMatrix M j i col =
      M ⟨i.val, Nat.lt_of_lt_of_le hi (sectionRows_le M j)⟩ col -
        sectionCol M j ⟨i.val, hi⟩ * insNewRow M j col := by
  have hcond : M.IsReducedRowEchelon ∧ (∀ i, M i ≠ 0) ∧ ¬ IsPivotCol M j ∧ ¬ IsEssential M j :=
    ⟨hM, hM0, hnpiv, hness⟩
  rw [insMatrix_def, dite_eq_left hcond]
  simp only [insMatrixAux, Matrix.of_apply, dite_eq_left hi]

/-- Entrywise formula for `insMatrix M j` on the newly inserted row `i.val = sectionRows M j`. -/
theorem insMatrix_apply_eq {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j)
    {i : Fin (k + 1)} (hi : i.val = sectionRows M j) (col : Fin n) :
    insMatrix M j i col = insNewRow M j col := by
  have hcond : M.IsReducedRowEchelon ∧ (∀ i, M i ≠ 0) ∧ ¬ IsPivotCol M j ∧ ¬ IsEssential M j :=
    ⟨hM, hM0, hnpiv, hness⟩
  rw [insMatrix_def, dite_eq_left hcond]
  simp only [insMatrixAux, Matrix.of_apply, dite_eq_right (not_lt_of_ge (le_of_eq hi.symm)),
    dite_eq_left hi]

/-- Entrywise formula for `insMatrix M j` on rows strictly below `sectionRows M j`. -/
theorem insMatrix_apply_gt {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j)
    {i : Fin (k + 1)} (hi : sectionRows M j < i.val) (col : Fin n) :
    insMatrix M j i col = M ⟨i.val - 1, by have := i.isLt; omega⟩ col := by
  have hcond : M.IsReducedRowEchelon ∧ (∀ i, M i ≠ 0) ∧ ¬ IsPivotCol M j ∧ ¬ IsEssential M j :=
    ⟨hM, hM0, hnpiv, hness⟩
  rw [insMatrix_def, dite_eq_left hcond]
  simp only [insMatrixAux, Matrix.of_apply, dite_eq_right (not_lt_of_gt hi),
    dite_eq_right (ne_of_gt hi)]

/-- Row-level formula for `insMatrix M j` on rows `i.val < sectionRows M j`. -/
theorem insMatrix_row_lt {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j)
    {i : Fin (k + 1)} (hi : i.val < sectionRows M j) :
    insMatrix M j i =
      M ⟨i.val, Nat.lt_of_lt_of_le hi (sectionRows_le M j)⟩ -
        sectionCol M j ⟨i.val, hi⟩ • insNewRow M j := by
  funext col
  exact insMatrix_apply_lt hM hM0 hnpiv hness hi col

/-- Row-level formula for `insMatrix M j` on row `i.val = sectionRows M j`. -/
theorem insMatrix_row_eq {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j)
    {i : Fin (k + 1)} (hi : i.val = sectionRows M j) :
    insMatrix M j i = insNewRow M j := by
  funext col
  exact insMatrix_apply_eq hM hM0 hnpiv hness hi col

/-- Row-level formula for `insMatrix M j` on rows `sectionRows M j < i.val`. -/
theorem insMatrix_row_gt {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j)
    {i : Fin (k + 1)} (hi : sectionRows M j < i.val) :
    insMatrix M j i = M ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  funext col
  exact insMatrix_apply_gt hM hM0 hnpiv hness hi col

/-- Order-preserving row reindexing `Fin k → Fin (k + 1)` inserting a fresh row at position `m`. -/
def insRowMap {k : ℕ} (m : ℕ) (r : Fin k) : Fin (k + 1) :=
  if r.val < m then ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
  else ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩

/-- Definitional equation for `insRowMap`. -/
theorem insRowMap_def {k : ℕ} (m : ℕ) (r : Fin k) :
    insRowMap m r =
      if r.val < m then ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
      else ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ := rfl

/-- Evaluation of `insRowMap m` for `r.val < m`. -/
theorem insRowMap_apply_lt {k : ℕ} (m : ℕ) {r : Fin k} (hr : r.val < m) :
    insRowMap m r = ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ :=
  ite_eq_left hr

/-- Evaluation of `insRowMap m` for `¬ r.val < m`. -/
theorem insRowMap_apply_ge {k : ℕ} (m : ℕ) {r : Fin k} (hr : ¬ r.val < m) :
    insRowMap m r = ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ :=
  ite_eq_right hr

/-- `insRowMap m` is strictly increasing. -/
theorem strictMono_insRowMap {k : ℕ} (m : ℕ) :
    StrictMono (insRowMap m : Fin k → Fin (k + 1)) := by
  intro r₁ r₂ hlt
  dsimp only [insRowMap]
  split_ifs with h1 h2 h2
  · exact Fin.mk_lt_mk.mpr hlt
  · exact Fin.mk_lt_mk.mpr (by omega)
  · omega
  · exact Fin.mk_lt_mk.mpr (by omega)

/-- `(insRowMap m r).val` never equals `m`. -/
theorem insRowMap_ne {k : ℕ} (m : ℕ) (r : Fin k) : (insRowMap m r).val ≠ m := by
  dsimp only [insRowMap]
  split_ifs with h <;> simp <;> omega

/-- Every `i : Fin (k + 1)` with `i.val ≠ m` lies in the range of `insRowMap m` when `m ≤ k`. -/
theorem insRowMap_surj {k m : ℕ} (hm : m ≤ k) {i : Fin (k + 1)} (hi : i.val ≠ m) :
    ∃ r : Fin k, insRowMap m r = i := by
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · refine ⟨⟨i.val, lt_of_lt_of_le hlt hm⟩, ?_⟩
    rw [insRowMap_apply_lt m (r := ⟨i.val, lt_of_lt_of_le hlt hm⟩) hlt]
  · refine ⟨⟨i.val - 1, by have := i.isLt; omega⟩, ?_⟩
    rw [insRowMap_apply_ge m (r := ⟨i.val - 1, by have := i.isLt; omega⟩) (by simp; omega)]
    ext; simp; omega

/-- `delRowMap` at `r₀` (`r₀.val = m`) coincides with `insRowMap m`. -/
theorem delRowMap_eq_insRowMap {k m : ℕ} {r₀ : Fin (k + 1)} (hr₀ : r₀.val = m)
    (r : Fin (k + 1 - 1)) :
    delRowMap r₀ r = insRowMap m ⟨r.val, r.isLt⟩ := by
  by_cases h1 : r.val < r₀.val
  · have h2 : (⟨r.val, r.isLt⟩ : Fin k).val < m := hr₀ ▸ h1
    rw [delRowMap_apply_lt r₀ h1, insRowMap_apply_lt m h2]
  · have h2 : ¬ (⟨r.val, r.isLt⟩ : Fin k).val < m := hr₀ ▸ h1
    rw [delRowMap_apply_ge r₀ h1, insRowMap_apply_ge m h2]

/-- Entrywise formula for `insMatrix M j` on columns strictly to the left of `j`. -/
theorem insMatrix_apply_col_lt {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j)
    (r : Fin k) {col : Fin n} (hcol : col < j) :
    insMatrix M j (insRowMap (sectionRows M j) r) col = M r col := by
  by_cases hr : r.val < sectionRows M j
  · rw [insRowMap_apply_lt _ hr, insMatrix_apply_lt hM hM0 hnpiv hness hr col,
      insNewRow_apply_lt M hcol, mul_zero, sub_zero]
  · rw [insRowMap_apply_ge _ hr,
      insMatrix_apply_gt hM hM0 hnpiv hness (Nat.lt_succ_of_le (not_lt.mp hr)) col]
    rfl

/-- `insMatrix M j` vanishes at column `j` on every row in the range of `insRowMap`. -/
theorem insMatrix_apply_col_eq {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) (r : Fin k) :
    insMatrix M j (insRowMap (sectionRows M j) r) j = 0 := by
  by_cases hr : r.val < sectionRows M j
  · rw [insRowMap_apply_lt _ hr, insMatrix_apply_lt hM hM0 hnpiv hness hr j,
      insNewRow_apply_eq M j, mul_one, sectionCol_apply, Fin.castLE_mk]
    change M r j - M r j = 0
    exact sub_self _
  · rw [insRowMap_apply_ge _ hr,
      insMatrix_apply_gt hM hM0 hnpiv hness (Nat.lt_succ_of_le (not_lt.mp hr)) j]
    have hlt_j : j < matrixPivotCol hM.isRowEchelon hM0 r :=
      lt_of_not_ge (mt (val_lt_sectionRows_iff hM.isRowEchelon hM0 j r).mpr hr)
    exact (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r).1 j hlt_j

/-- Entrywise formula for `insMatrix M j` at columns strictly to the right of `j` on rows `< m`. -/
theorem insMatrix_apply_col_gt_lt {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r : Fin k} (hr : r.val < sectionRows M j) (c' : Fin (n - 1 - j.val)) :
    insMatrix M j ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ (tailCol j c') =
      M r (tailCol j c') - sectionCol M j ⟨r.val, hr⟩ * insA M j c' := by
  rw [insMatrix_apply_lt hM hM0 hnpiv hness hr (tailCol j c'), insNewRow_apply_tailCol]

/-- Entrywise formula for `insMatrix M j` at columns strictly to the right of `j` on rows `≥ m`. -/
theorem insMatrix_apply_col_gt_ge {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r : Fin k} (hr : ¬ r.val < sectionRows M j) (c' : Fin (n - 1 - j.val)) :
    insMatrix M j ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ (tailCol j c') = M r (tailCol j c') := by
  rw [insMatrix_apply_gt hM hM0 hnpiv hness (Nat.lt_succ_of_le (not_lt.mp hr))]
  rfl

end InsAccessors

end InsDefs

/-! ### Section 3.3.2: RREF, Section, and Linear-Algebraic Setup for `insMatrix` -/

section InsSetup

private def insPivotCol {k n : ℕ} (p : Fin k → Fin n) (m : ℕ) (hm : m ≤ k) (j : Fin n)
    (i : Fin (k + 1)) : Fin n :=
  if hi : i.val < m then p ⟨i.val, Nat.lt_of_lt_of_le hi hm⟩
  else if heq : i.val = m then j
  else p ⟨i.val - 1, by have := i.isLt; omega⟩

private theorem strictMono_insPivotCol {k n : ℕ} {p : Fin k → Fin n} (hp_mono : StrictMono p)
    {m : ℕ} (hm : m ≤ k) {j : Fin n} (hlt : ∀ r : Fin k, r.val < m → p r < j)
    (hgt : ∀ r : Fin k, ¬ r.val < m → j < p r) :
    StrictMono (insPivotCol p m hm j) := by
  intro i₁ i₂ hi
  dsimp only [insPivotCol]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact hp_mono (Fin.mk_lt_mk.mpr hi)
  · exact hlt _ h1
  · exact hp_mono (Fin.mk_lt_mk.mpr (by omega))
  · omega
  · omega
  · exact hgt _ (by simp; omega)
  · omega
  · omega
  · exact hp_mono (Fin.mk_lt_mk.mpr (by omega))

/-- The newly inserted row at index `⟨sectionRows M j, _⟩` has leading entry at column `j`. -/
theorem isLeadingEntry_insMatrix_pivotRow {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) :
    (insMatrix M j).IsLeadingEntry ⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩
      j := by
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · rw [insMatrix_apply_eq hM hM0 hnpiv hness rfl c, insNewRow_apply_lt M hc]
  · rw [insMatrix_apply_eq hM hM0 hnpiv hness rfl j, insNewRow_apply_eq M j]
    exact one_ne_zero

/-- Leading entry position of each row `insRowMap (sectionRows M j) r` in `insMatrix M j`. -/
theorem isLeadingEntry_insMatrix_insRowMap {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) (r : Fin k) :
    (insMatrix M j).IsLeadingEntry (insRowMap (sectionRows M j) r)
      (matrixPivotCol hM.isRowEchelon hM0 r) := by
  have hp := isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r
  by_cases hr : r.val < sectionRows M j
  · have hlt_j : matrixPivotCol hM.isRowEchelon hM0 r < j :=
      lt_of_le_of_ne ((val_lt_sectionRows_iff hM.isRowEchelon hM0 j r).mp hr)
        fun heq ↦ hnpiv ⟨r, heq ▸ hp⟩
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · rw [insMatrix_apply_col_lt hM hM0 hnpiv hness r (hc.trans hlt_j)]
      exact hp.1 c hc
    · rw [insMatrix_apply_col_lt hM hM0 hnpiv hness r hlt_j]
      exact hp.2
  · have hrow : insMatrix M j (insRowMap (sectionRows M j) r) = M r := by
      rw [insRowMap_apply_ge _ hr,
        insMatrix_row_gt hM hM0 hnpiv hness (Nat.lt_succ_of_le (not_lt.mp hr))]
      rfl
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · rw [hrow]; exact hp.1 c hc
    · rw [hrow]; exact hp.2

end InsSetup

/-! ### Section 3.3.2: Lemma 3.9 and Lemma 3.10 -/

section InsTheorems

/-- `insMatrix M j` is in reduced row-echelon form. -/
theorem isReducedRowEchelon_insMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) :
    (insMatrix M j).IsReducedRowEchelon := by
  let m := sectionRows M j
  have hm := sectionRows_le M j
  let p := matrixPivotCol hM.isRowEchelon hM0
  have hp := isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0
  have hp_mono := strictMono_matrixPivotCol hM.isRowEchelon hM0
  have hlt_j : ∀ r : Fin k, r.val < m → p r < j := fun r hr ↦
    lt_of_le_of_ne ((val_lt_sectionRows_iff hM.isRowEchelon hM0 j r).mp hr)
      fun heq ↦ hnpiv ⟨r, heq ▸ hp r⟩
  have hgt_j : ∀ r : Fin k, ¬ r.val < m → j < p r := fun r hr ↦
    lt_of_not_ge (mt (val_lt_sectionRows_iff hM.isRowEchelon hM0 j r).mpr hr)
  let q := insPivotCol p m hm j
  have hq_mono : StrictMono q := strictMono_insPivotCol hp_mono hm hlt_j hgt_j
  have hq : ∀ i : Fin (k + 1), (insMatrix M j).IsLeadingEntry i (q i) := by
    intro i
    by_cases hi : i.val < m
    · have heq : i = insRowMap m ⟨i.val, Nat.lt_of_lt_of_le hi hm⟩ := by
        apply Fin.ext
        rw [insRowMap_apply_lt m (r := ⟨i.val, Nat.lt_of_lt_of_le hi hm⟩) hi]
      have hq_eq : q i = p ⟨i.val, Nat.lt_of_lt_of_le hi hm⟩ := by
        dsimp only [q, insPivotCol]; rw [dite_eq_left hi]
      have hlead := isLeadingEntry_insMatrix_insRowMap hM hM0 hnpiv hness
        ⟨i.val, Nat.lt_of_lt_of_le hi hm⟩
      rw [← heq] at hlead
      rw [hq_eq]
      exact hlead
    · by_cases heqm : i.val = m
      · have hi_eq : i = ⟨m, Nat.lt_succ_of_le hm⟩ := Fin.ext heqm
        have hq_eq : q i = j := by
          dsimp only [q, insPivotCol]; rw [dite_eq_right hi, dite_eq_left heqm]
        have hlead := isLeadingEntry_insMatrix_pivotRow hM hM0 hnpiv hness
        rw [← hi_eq] at hlead
        rw [hq_eq]
        exact hlead
      · have hi_gt : m < i.val := lt_of_le_of_ne (not_lt.mp hi) (Ne.symm heqm)
        have heq : i = insRowMap m ⟨i.val - 1, by have := i.isLt; omega⟩ := by
          apply Fin.ext
          rw [insRowMap_apply_ge m (by simp; omega)]
          simp; omega
        have hq_eq : q i = p ⟨i.val - 1, by have := i.isLt; omega⟩ := by
          dsimp only [q, insPivotCol]; rw [dite_eq_right hi, dite_eq_right heqm]
        have hlead := isLeadingEntry_insMatrix_insRowMap hM hM0 hnpiv hness
          ⟨i.val - 1, by have := i.isLt; omega⟩
        rw [← heq] at hlead
        rw [hq_eq]
        exact hlead
  refine isReducedRowEchelon_of_isLeadingEntry q hq_mono hq (fun i ↦ ?_) (fun i₁ i₂ hlt ↦ ?_)
  · by_cases hi : i.val < m
    · have hq_eq : q i = p ⟨i.val, Nat.lt_of_lt_of_le hi hm⟩ := by
        dsimp only [q, insPivotCol]; rw [dite_eq_left hi]
      rw [hq_eq, insMatrix_apply_lt hM hM0 hnpiv hness hi,
        insNewRow_apply_lt M (hlt_j _ hi), mul_zero, sub_zero]
      exact hM.eq_one (hp _)
    · by_cases heqm : i.val = m
      · have hq_eq : q i = j := by
          dsimp only [q, insPivotCol]; rw [dite_eq_right hi, dite_eq_left heqm]
        rw [hq_eq, insMatrix_apply_eq hM hM0 hnpiv hness heqm, insNewRow_apply_eq]
      · have hi_gt : m < i.val := lt_of_le_of_ne (not_lt.mp hi) (Ne.symm heqm)
        have hq_eq : q i = p ⟨i.val - 1, by have := i.isLt; omega⟩ := by
          dsimp only [q, insPivotCol]; rw [dite_eq_right hi, dite_eq_right heqm]
        rw [hq_eq, insMatrix_apply_gt hM hM0 hnpiv hness hi_gt]
        exact hM.eq_one (hp _)
  · by_cases hi₂ : i₂.val < m
    · have hi₁ : i₁.val < m := (Fin.lt_def.mp hlt).trans hi₂
      have hq₂ : q i₂ = p ⟨i₂.val, Nat.lt_of_lt_of_le hi₂ hm⟩ := by
        dsimp only [q, insPivotCol]; rw [dite_eq_left hi₂]
      rw [hq₂, insMatrix_apply_lt hM hM0 hnpiv hness hi₁,
        insNewRow_apply_lt M (hlt_j _ hi₂), mul_zero, sub_zero]
      exact hM.eq_zero (Fin.mk_lt_mk.mpr hlt) (hp _)
    · by_cases heq₂ : i₂.val = m
      · have hi₁ : i₁.val < m := lt_of_lt_of_eq hlt heq₂
        have hq₂ : q i₂ = j := by
          dsimp only [q, insPivotCol]; rw [dite_eq_right hi₂, dite_eq_left heq₂]
        rw [hq₂, insMatrix_apply_lt hM hM0 hnpiv hness hi₁, insNewRow_apply_eq, mul_one,
          sectionCol_apply, Fin.castLE_mk]
        change M ⟨i₁.val, _⟩ j - M ⟨i₁.val, _⟩ j = 0
        exact sub_self _
      · have hgt₂ : m < i₂.val := lt_of_le_of_ne (not_lt.mp hi₂) (Ne.symm heq₂)
        let r₂ : Fin k := ⟨i₂.val - 1, by have := i₂.isLt; omega⟩
        have hr₂ : ¬ r₂.val < m := by change ¬ i₂.val - 1 < m; omega
        have hq₂ : q i₂ = p r₂ := by
          dsimp only [q, insPivotCol]; rw [dite_eq_right hi₂, dite_eq_right heq₂]
        rw [hq₂]
        by_cases hi₁ : i₁.val < m
        · have hr₁₂ : (⟨i₁.val, Nat.lt_of_lt_of_le hi₁ hm⟩ : Fin k) < r₂ :=
            Fin.mk_lt_mk.mpr (by omega)
          rw [insMatrix_apply_lt hM hM0 hnpiv hness hi₁,
            insNewRow_eq_zero_of_isLeadingEntry hM hM0 hr₂, mul_zero, sub_zero,
            hM.eq_zero hr₁₂ (hp r₂)]
        · by_cases heq₁ : i₁.val = m
          · rw [insMatrix_apply_eq hM hM0 hnpiv hness heq₁,
              insNewRow_eq_zero_of_isLeadingEntry hM hM0 hr₂]
          · have hgt₁ : m < i₁.val := lt_of_le_of_ne (not_lt.mp hi₁) (Ne.symm heq₁)
            have hr₁₂ : (⟨i₁.val - 1, by have := i₁.isLt; omega⟩ : Fin k) < r₂ :=
              Fin.mk_lt_mk.mpr (Nat.sub_lt_sub_right (by omega) hlt)
            rw [insMatrix_apply_gt hM hM0 hnpiv hness hgt₁]
            exact hM.eq_zero hr₁₂ (hp r₂)

/-- Every row of `insMatrix M j` is nonzero. -/
theorem row_ne_zero_insMatrix {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) (i : Fin (k + 1)) :
    insMatrix M j i ≠ 0 := by
  by_cases heq : i.val = sectionRows M j
  · have hi_eq : i = ⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩ := Fin.ext heq
    rw [hi_eq]
    exact (isLeadingEntry_insMatrix_pivotRow hM hM0 hnpiv hness).row_ne_zero
  · obtain ⟨r, hr⟩ := insRowMap_surj (sectionRows_le M j) heq
    rw [← hr]
    exact (isLeadingEntry_insMatrix_insRowMap hM hM0 hnpiv hness r).row_ne_zero

/-- Leading pivot column of `insMatrix M j` at row `insRowMap (sectionRows M j) r`. -/
theorem matrixPivotCol_insMatrix_insRowMap {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) (r : Fin k) :
    matrixPivotCol (isReducedRowEchelon_insMatrix hM hM0 hnpiv hness).isRowEchelon
        (row_ne_zero_insMatrix hM hM0 hnpiv hness) (insRowMap (sectionRows M j) r) =
      matrixPivotCol hM.isRowEchelon hM0 r :=
  (isLeadingEntry_matrixPivotCol _ _ _).unique
    (isLeadingEntry_insMatrix_insRowMap hM hM0 hnpiv hness r)

/-- Leading pivot column of `insMatrix M j` at the newly inserted row `⟨sectionRows M j, _⟩`. -/
theorem matrixPivotCol_insMatrix_pivotRow {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) :
    matrixPivotCol (isReducedRowEchelon_insMatrix hM hM0 hnpiv hness).isRowEchelon
        (row_ne_zero_insMatrix hM hM0 hnpiv hness)
        ⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩ = j :=
  (isLeadingEntry_matrixPivotCol _ _ _).unique
    (isLeadingEntry_insMatrix_pivotRow hM hM0 hnpiv hness)

/-- The row space of `M` is contained in the row space of `insMatrix M j`. -/
theorem span_range_le_insMatrix {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) :
    Submodule.span F (Set.range M) ≤ Submodule.span F (Set.range (insMatrix M j)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨r, rfl⟩
  by_cases hr : r.val < sectionRows M j
  · let r' : Fin (k + 1) := ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
    let r₀ : Fin (k + 1) := ⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩
    have heq : M r = insMatrix M j r' + sectionCol M j ⟨r.val, hr⟩ • insMatrix M j r₀ := by
      rw [insMatrix_row_lt hM hM0 hnpiv hness hr, insMatrix_row_eq hM hM0 hnpiv hness rfl,
        sub_add_cancel]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨r', rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r₀, rfl⟩))
  · let r' : Fin (k + 1) := ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
    have heq : M r = insMatrix M j r' := by
      rw [insMatrix_row_gt hM hM0 hnpiv hness (Nat.lt_succ_of_le (not_lt.mp hr))]
      rfl
    rw [heq]
    exact Submodule.subset_span ⟨r', rfl⟩

/-- `leftPivots` of `insMatrix M j` equals `insert j (leftPivots M)`. -/
theorem leftPivots_insMatrix {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) :
    leftPivots (Submodule.span F (Set.range (insMatrix M j))) =
      insert j (leftPivots (Submodule.span F (Set.range M))) := by
  rw [leftPivots_span_eq_image (isReducedRowEchelon_insMatrix hM hM0 hnpiv hness)
    (row_ne_zero_insMatrix hM hM0 hnpiv hness), leftPivots_span_eq_image hM hM0]
  ext c
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases heq : i.val = sectionRows M j
    · left
      have hi_eq : i = ⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩ := Fin.ext heq
      rw [hi_eq, matrixPivotCol_insMatrix_pivotRow hM hM0 hnpiv hness]
    · right
      obtain ⟨r, rfl⟩ := insRowMap_surj (sectionRows_le M j) heq
      exact ⟨r, (matrixPivotCol_insMatrix_insRowMap hM hM0 hnpiv hness r).symm⟩
  · rintro (hcj | ⟨r, rfl⟩)
    · rw [hcj]
      exact ⟨⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩,
        matrixPivotCol_insMatrix_pivotRow hM hM0 hnpiv hness⟩
    · exact ⟨insRowMap (sectionRows M j) r,
        matrixPivotCol_insMatrix_insRowMap hM hM0 hnpiv hness r⟩

/-- `j` is a pivotal column of `insMatrix M j`. -/
theorem isPivotCol_insMatrix {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) : IsPivotCol (insMatrix M j) j :=
  ⟨⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩,
    isLeadingEntry_insMatrix_pivotRow hM hM0 hnpiv hness⟩

/-- Number of rows in the section of `insMatrix M j` at `j`. -/
theorem sectionRows_insMatrix_eq {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) :
    sectionRows (insMatrix M j) j = sectionRows M j + 1 :=
  sectionRows_eq_of_isLeadingEntry
    (isReducedRowEchelon_insMatrix hM hM0 hnpiv hness).isRowEchelon
    (row_ne_zero_insMatrix hM hM0 hnpiv hness)
    (matrixPivotCol_insMatrix_pivotRow hM hM0 hnpiv hness)

/-- When `j` is an inessential nonpivotal column of `M`, every entry of `sectionCol M j` is given
by pairing `lexBasisCoord` of that row with `insB M j`. -/
theorem sectionCol_eq_dotProduct_insB {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) (u : Fin (sectionRows M j)) :
    sectionCol M j u =
      dotProduct (lexBasisCoord (sectionMatrix M j) (Submodule.subset_span ⟨u, rfl⟩))
        (insB M j) := by
  have hmem : sectionCol M j ∈ LinearMap.range (sectionMatrix M j).mulVecLin :=
    not_not.mp ((isEssential_iff_of_not_isPivotCol hnpiv).not.mp hness)
  obtain ⟨x, hx⟩ := hmem
  change sectionMatrix M j *ᵥ x = sectionCol M j at hx
  rw [← hx, dotProduct_lexBasisCoord_of_mulVec]
  congr 1
  ext l
  change (sectionMatrix M j *ᵥ x) (lexBasisRowIdx (sectionMatrix M j) l) = _
  rw [hx, insB_apply]

/-- The injective linear map on `span (range (sectionMatrix M j))` sending row `u` of
`sectionMatrix M j` to row `u` of `delTopN (insMatrix M j) j r₀`. -/
noncomputable def insLinearMap {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) :
    Submodule.span F (Set.range (sectionMatrix M j)) →ₗ[F] (Fin (n - 1 - j.val) → F) where
  toFun x :=
    x.1 - dotProduct (lexBasisCoordLinear (sectionMatrix M j) x) (insB M j) • insA M j
  map_add' x y := by
    rw [Submodule.coe_add, map_add, add_dotProduct, add_smul]
    abel
  map_smul' r x := by
    simp only [SetLike.val_smul, map_smul, smul_dotProduct, RingHom.id_apply, smul_sub,
      smul_smul, smul_eq_mul]

/-- `insLinearMap M j` is injective. -/
theorem insLinearMap_injective {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) :
    Function.Injective (insLinearMap M j) := by
  let N := sectionMatrix M j
  let b := insB M j
  let c := vvPhi N.rank b
  let a := insA M j
  rw [injective_iff_map_eq_zero]
  intro x hx
  let α := lexBasisCoord N x.2
  have hx_eq : x.1 = α ᵥ* lexBasisSubmatrix N :=
    (vecMul_lexBasisSubmatrix_lexBasisCoord N x.2).symm
  have ha_eq : a = (c ᵥ* smInv b c) ᵥ* lexBasisSubmatrix N := rfl
  have hx' : (α - dotProduct α b • (c ᵥ* smInv b c)) ᵥ* lexBasisSubmatrix N = 0 := by
    rw [Matrix.sub_vecMul, Matrix.smul_vecMul, ← hx_eq, ← ha_eq]
    exact hx
  rw [Matrix.vecMul_eq_sum] at hx'
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_lexBasisSubmatrix N)
    (α - dotProduct α b • (c ᵥ* smInv b c)) hx'
  have hsub : α - dotProduct α b • (c ᵥ* smInv b c) = 0 := funext hli
  have hα : α = 0 := by
    have hmul := congrArg (fun v ↦ v ᵥ* smMatrix b c) hsub
    rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
      smInv_mul_smMatrix (dotProduct_vvPhi_ne_neg_one N.rank b),
      Matrix.vecMul_one, smMatrix_vecMul, Matrix.zero_vecMul, add_sub_cancel_right] at hmul
    exact hmul
  apply Subtype.ext
  rw [Submodule.coe_zero, hx_eq, hα, Matrix.zero_vecMul]

/-- Row-wise relation between `delTopN (insMatrix M j) j r₀` and `insLinearMap M j`. -/
theorem delTopN_insMatrix_row_eq {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) (u : Fin (sectionRows M j)) :
    delTopN (insMatrix M j) j ⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩ u =
      insLinearMap M j ⟨sectionMatrix M j u, Submodule.subset_span ⟨u, rfl⟩⟩ := by
  ext c'
  rw [delTopN_apply, insMatrix_apply_lt hM hM0 hnpiv hness u.isLt (tailCol j c'),
    insNewRow_apply_tailCol]
  simp only [insLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, lexBasisCoordLinear_apply, sectionMatrix_apply,
    ← sectionCol_eq_dotProduct_insB hnpiv hness u]
  rfl

/-- Row-relation equivalence between `sectionMatrix M j` and
`delTopN (insMatrix M j) j ⟨sectionRows M j, _⟩`. -/
theorem forall_vecMul_eq_zero_iff_insMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) :
    ∀ α : Fin (sectionRows M j) → F,
      α ᵥ* sectionMatrix M j = 0 ↔
        α ᵥ* delTopN (insMatrix M j) j
          ⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩ = 0 :=
  forall_vecMul_eq_zero_iff_of_injective_map (insLinearMap M j) (insLinearMap_injective M j)
    (delTopN_insMatrix_row_eq hM hM0 hnpiv hness)

/-- The lexically first basis index sets of `sectionMatrix M j` and
`delTopN (insMatrix M j) j ⟨sectionRows M j, _⟩` coincide. -/
theorem lexBasisIndices_insMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) :
    lexBasisIndices
        (delTopN (insMatrix M j) j ⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩) =
      lexBasisIndices (sectionMatrix M j) :=
  lexBasisIndices_eq_of_forall_vecMul_eq_zero_iff
    (forall_vecMul_eq_zero_iff_insMatrix hM hM0 hnpiv hness)

/-- The index sets of linearly independent rows of `sectionMatrix M j` and
`delTopN (insMatrix M j) j ⟨sectionRows M j, _⟩` coincide. -/
theorem linearIndependent_rows_insMatrix_iff {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j)
    (S : Finset (Fin (sectionRows M j))) :
    LinearIndependent F (fun u : S ↦ sectionMatrix M j u.1) ↔
      LinearIndependent F (fun u : S ↦
        delTopN (insMatrix M j) j
          ⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩ u.1) :=
  linearIndependent_rows_iff_of_forall_vecMul_eq_zero_iff
    (forall_vecMul_eq_zero_iff_insMatrix hM hM0 hnpiv hness) S

/-- Explicit rank-one update formula `N'_L = Γ(b, φ_s(b))⁻¹ * N_L` on the lexically first basis
submatrices under column insertion. -/
theorem lexBasisSubmatrix_insMatrix_eq {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) :
    let N := sectionMatrix M j
    let N' := delTopN (insMatrix M j) j
      ⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩
    let b := insB M j
    let c := vvPhi N.rank b
    (lexBasisSubmatrix N').submatrix
      (Fin.cast (rank_eq_of_forall_vecMul_eq_zero_iff
        (forall_vecMul_eq_zero_iff_insMatrix hM hM0 hnpiv hness)).symm) id =
      smInv b c * lexBasisSubmatrix N := by
  intro N N' b c
  have hrel := forall_vecMul_eq_zero_iff_insMatrix hM hM0 hnpiv hness
  have hrank := rank_eq_of_forall_vecMul_eq_zero_iff hrel
  ext t col
  simp only [Matrix.submatrix_apply, id_eq, lexBasisSubmatrix_apply]
  have hidx := lexBasisRowIdx_eq_of_forall_vecMul_eq_zero_iff hrel (t.cast hrank.symm)
  simp only [Fin.cast_cast, Fin.cast_eq_self] at hidx
  rw [hidx]
  dsimp only [N']
  rw [delTopN_apply, insMatrix_apply_lt hM hM0 hnpiv hness (lexBasisRowIdx N t).isLt
    (tailCol j col), insNewRow_apply_tailCol]
  have hsm := congrFun
    (smInv_mul_apply_row_of_ne (dotProduct_vvPhi_ne_neg_one N.rank b) (lexBasisSubmatrix N) t) col
  dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsm
  have hca : c ᵥ* (smInv b c * lexBasisSubmatrix N) = insA M j := by
    rw [insA_def, Matrix.vecMul_vecMul]
  rw [hca] at hsm
  change lexBasisSubmatrix N t col - b t * insA M j col = _
  rw [← hsm]

private theorem sectionLastRow_insMatrix_eq {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) :
    let N := sectionMatrix M j
    let N' := delTopN (insMatrix M j) j
      ⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩
    let c := vvPhi N.rank (insB M j)
    let hrank := rank_eq_of_forall_vecMul_eq_zero_iff
      (forall_vecMul_eq_zero_iff_insMatrix hM hM0 hnpiv hness)
    sectionLastRow (insMatrix M j) j = (c ∘ Fin.cast hrank) ᵥ* lexBasisSubmatrix N' := by
  intro N N' c hrank
  have hsub := lexBasisSubmatrix_insMatrix_eq hM hM0 hnpiv hness
  ext c'
  rw [sectionLastRow_of_isLeadingEntry
    (isReducedRowEchelon_insMatrix hM hM0 hnpiv hness).isRowEchelon
    (row_ne_zero_insMatrix hM hM0 hnpiv hness)
    (matrixPivotCol_insMatrix_pivotRow hM hM0 hnpiv hness) c',
    insMatrix_apply_eq hM hM0 hnpiv hness rfl (tailCol j c'), insNewRow_apply_tailCol]
  have hca : insA M j = c ᵥ* (smInv (insB M j) c * lexBasisSubmatrix N) := by
    rw [insA_def, Matrix.vecMul_vecMul]
  rw [hca, ← hsub]
  simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  exact Fintype.sum_equiv (Fin.castOrderIso hrank.symm).toEquiv _ _ fun _ ↦ rfl

/-- Column `j` is inessential in `insMatrix M j`. -/
theorem not_isEssential_insMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) : ¬ IsEssential (insMatrix M j) j := by
  have hpiv' := isPivotCol_insMatrix hM hM0 hnpiv hness
  rw [isEssential_iff_of_isPivotCol hpiv', not_not]
  let r₀ : Fin (k + 1) := ⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩
  let N' := delTopN (insMatrix M j) j r₀
  have ha_eq := sectionLastRow_insMatrix_eq hM hM0 hnpiv hness
  have ha_mem : sectionLastRow (insMatrix M j) j ∈ Submodule.span F (Set.range N') := by
    rw [ha_eq, ← span_lexBasisSubmatrix_eq N', Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hm' : sectionRows (insMatrix M j) j = sectionRows M j + 1 :=
    sectionRows_insMatrix_eq hM hM0 hnpiv hness
  have hrange : (Set.range fun i : Fin (sectionRows (insMatrix M j) j - 1) ↦
      sectionMatrix (insMatrix M j) j ⟨i.val, by have := i.isLt; omega⟩) = Set.range N' := by
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i.val, by have hi := i.isLt; dsimp only [r₀]; omega⟩, funext fun col ↦ rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i.val, by have hi := i.isLt; dsimp only [r₀] at hi; omega⟩, funext fun col ↦ rfl⟩
  rwa [hrange]

/-- Deleting an inserted inessential nonpivotal column recovers `M`. -/
theorem delMatrix_insMatrix {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) :
    delMatrix (insMatrix M j) j = M := by
  let M' := insMatrix M j
  have hM' := isReducedRowEchelon_insMatrix hM hM0 hnpiv hness
  have hM'0 := row_ne_zero_insMatrix hM hM0 hnpiv hness
  let r₀ : Fin (k + 1) := ⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩
  have hr₀ : M'.IsLeadingEntry r₀ j := isLeadingEntry_insMatrix_pivotRow hM hM0 hnpiv hness
  have hpiv' : IsPivotCol M' j := ⟨r₀, hr₀⟩
  have hness' : ¬ IsEssential M' j := not_isEssential_insMatrix hM hM0 hnpiv hness
  let N := sectionMatrix M j
  let N' := delTopN M' j r₀
  let b := insB M j
  let c := vvPhi N.rank b
  have hrel := forall_vecMul_eq_zero_iff_insMatrix hM hM0 hnpiv hness
  have hrank := rank_eq_of_forall_vecMul_eq_zero_iff hrel
  have hlast_eq : sectionLastRow M' j = (c ∘ Fin.cast hrank) ᵥ* lexBasisSubmatrix N' :=
    sectionLastRow_insMatrix_eq hM hM0 hnpiv hness
  have hcoord_eq : lexBasisCoord N' (del_sectionLastRow_mem hM' hM'0 hpiv' hness' hr₀) =
      c ∘ Fin.cast hrank :=
    (eq_lexBasisCoord_of_vecMul_eq N' (del_sectionLastRow_mem hM' hM'0 hpiv' hness' hr₀)
      hlast_eq.symm).symm
  have hb'_eq : (vvPhi N'.rank).symm
      (lexBasisCoord N' (del_sectionLastRow_mem hM' hM'0 hpiv' hness' hr₀)) =
      b ∘ Fin.cast hrank := by
    rw [hcoord_eq, vvPhi_symm_cast hrank.symm c]
    congr 1
    exact (vvPhi N.rank).symm_apply_apply b
  have hd_eq : ∀ u : Fin (sectionRows M j),
      delD hM' hM'0 hpiv' hness' hr₀ u = sectionCol M j u := by
    intro u
    rw [delD_apply, hb'_eq, lexBasisCoord_comp_eq_of_forall_vecMul_eq_zero_iff hrel u,
      dotProduct_cast hrank.symm _ b]
    exact (sectionCol_eq_dotProduct_insB hnpiv hness u).symm
  ext i col
  by_cases hi : i.val < sectionRows M j
  · rw [delMatrix_apply_lt hM' hM'0 hpiv' hness' hr₀ hi col, hd_eq ⟨i.val, hi⟩,
      insMatrix_apply_lt hM hM0 hnpiv hness hi col,
      insMatrix_apply_eq hM hM0 hnpiv hness rfl col, sub_add_cancel]
    rfl
  · rw [delMatrix_apply_ge hM' hM'0 hpiv' hness' hr₀ hi col,
      insMatrix_apply_gt hM hM0 hnpiv hness (Nat.lt_succ_of_le (not_lt.mp hi)) col]
    rfl

/-- Subspace-level invariance under insertion followed by deletion at the same column:
`span F (range (delMatrix (insMatrix M j) j)) = span F (range M)`. -/
theorem span_range_delMatrix_insMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) :
    Submodule.span F (Set.range (delMatrix (insMatrix M j) j)) = Submodule.span F (Set.range M) :=
  congrArg (fun A ↦ Submodule.span F (Set.range A)) (delMatrix_insMatrix hM hM0 hnpiv hness)

/-- `rightPivots` of `insMatrix M j` equals `insert j (rightPivots M)`. -/
theorem rightPivots_insMatrix {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) :
    rightPivots (Submodule.span F (Set.range (insMatrix M j))) =
      insert j (rightPivots (Submodule.span F (Set.range M))) := by
  rw [rightPivots_delMatrix (isReducedRowEchelon_insMatrix hM hM0 hnpiv hness)
    (row_ne_zero_insMatrix hM hM0 hnpiv hness) (isPivotCol_insMatrix hM hM0 hnpiv hness)
    (not_isEssential_insMatrix hM hM0 hnpiv hness),
    delMatrix_insMatrix hM hM0 hnpiv hness]

/-- Inserting an inessential nonpivotal column preserves `psiPath`. -/
theorem psiPath_insMatrix {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) :
    psiPath (Submodule.span F (Set.range (insMatrix M j))) =
      psiPath (Submodule.span F (Set.range M)) := by
  rw [← psiPath_delMatrix (isReducedRowEchelon_insMatrix hM hM0 hnpiv hness)
    (row_ne_zero_insMatrix hM hM0 hnpiv hness) (isPivotCol_insMatrix hM hM0 hnpiv hness)
    (not_isEssential_insMatrix hM hM0 hnpiv hness),
    delMatrix_insMatrix hM hM0 hnpiv hness]

private theorem vecMul_cast_submatrix_cast {F : Type*} [CommSemiring F] {s₁ s₂ c : ℕ}
    (hs : s₁ = s₂) (v : Fin s₁ → F) (A : Matrix (Fin s₁) (Fin s₁) F)
    (B : Matrix (Fin s₂) (Fin c) F) :
    ((v ∘ Fin.cast hs.symm) ᵥ* (A.submatrix (Fin.cast hs.symm) (Fin.cast hs.symm))) ᵥ* B =
      (v ᵥ* A) ᵥ* B.submatrix (Fin.cast hs) id := by
  subst hs
  rfl

/-- Inserting a deleted inessential pivotal column recovers `M` (up to `Fin.cast` on row indices).
-/
theorem insMatrix_delMatrix {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j) (hk : k - 1 + 1 = k) :
    (insMatrix (delMatrix M j) j).submatrix (Fin.cast hk.symm) id = M := by
  obtain ⟨r₀, hr₀⟩ := id hpiv
  let M' := delMatrix M j
  have hM' := isReducedRowEchelon_delMatrix hM hM0 hpiv hness
  have hM'0 := row_ne_zero_delMatrix hM hM0 hpiv hness
  have hnpiv' := not_isPivotCol_delMatrix hM hM0 hpiv hness
  have hness' := not_isEssential_delMatrix hM hM0 hpiv hness
  have hm := sectionRows_delMatrix_eq hM hM0 hpiv hness hr₀
  let N := delTopN M j r₀
  let N' := sectionMatrix M' j
  let N'' := N'.submatrix (Fin.cast hm.symm) id
  have hrel := del_forall_vecMul_eq_zero_iff_topN hM hM0 hpiv hness hr₀
  have hrank_cast : N''.rank = N'.rank := rank_submatrix_cast hm N'
  have hrank : N''.rank = N.rank := rank_eq_of_forall_vecMul_eq_zero_iff hrel
  have hr : N'.rank = N.rank := hrank_cast.symm.trans hrank
  let c := lexBasisCoord N (del_sectionLastRow_mem hM hM0 hpiv hness hr₀)
  let b := (vvPhi N.rank).symm c
  have hb'_eq : insB M' j = b ∘ Fin.cast hr := by
    ext l
    rw [insB_apply]
    have hidx1 := lexBasisRowIdx_submatrix_cast hm N' (l.cast hrank_cast.symm)
    have hidx2 := lexBasisRowIdx_eq_of_forall_vecMul_eq_zero_iff hrel (l.cast hrank_cast.symm)
    have hidx : lexBasisRowIdx N' l = (lexBasisRowIdx N (l.cast hr)).cast hm.symm := by
      have hcast : (lexBasisRowIdx N'' (l.cast hrank_cast.symm)).cast hm.symm =
          lexBasisRowIdx N' l := by
        rw [hidx1]
        ext
        simp
      rw [← hcast, hidx2]
      rfl
    rw [hidx, del_sectionCol_eq hM hM0 hpiv hness hr₀]
    exact delD_lexBasisRowIdx hM hM0 hpiv hness hr₀ (l.cast hr)
  have hc'_eq : vvPhi N'.rank (insB M' j) = c ∘ Fin.cast hr := by
    rw [hb'_eq, vvPhi_cast hr.symm b]
    congr 1
    exact (vvPhi N.rank).apply_symm_apply c
  have hsub_N' : (lexBasisSubmatrix N').submatrix (Fin.cast hr.symm) id =
      smMatrix b c * lexBasisSubmatrix N := by
    have h1 := lexBasisSubmatrix_submatrix_cast hm N'
    have h2 := lexBasisSubmatrix_delMatrix_eq hM hM0 hpiv hness hr₀
    rw [← h2]
    ext t col
    simp only [Matrix.submatrix_apply, id_eq]
    have h1' := congrFun (congrFun h1 (t.cast hr.symm)) col
    simp only [Matrix.submatrix_apply, id_eq, Fin.cast_cast] at h1'
    exact h1'.symm
  have ha'_eq : insA M' j = sectionLastRow M j := by
    rw [insA_def, hc'_eq, hb'_eq, smInv_cast hr.symm b c,
      vecMul_cast_submatrix_cast hr.symm c (smInv b c) (lexBasisSubmatrix N'),
      hsub_N', Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
      smInv_mul_smMatrix (dotProduct_vvPhi_symm_ne_neg_one N.rank c), Matrix.one_mul,
      vecMul_lexBasisSubmatrix_lexBasisCoord]
  have hnew_eq : insNewRow M' j = M r₀ := by
    ext col
    rcases lt_trichotomy col j with hlt | rfl | hgt
    · rw [insNewRow_apply_lt M' hlt, hr₀.1 col hlt]
    · rw [insNewRow_apply_eq, hM.eq_one hr₀]
    · obtain ⟨c', rfl⟩ := (lt_iff_exists_tailCol j col).mp hgt
      have hpr₀ : matrixPivotCol hM.isRowEchelon hM0 r₀ = j :=
        (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r₀).unique hr₀
      rw [insNewRow_apply_tailCol, ha'_eq,
        sectionLastRow_of_isLeadingEntry hM.isRowEchelon hM0 hpr₀]
  ext i col
  simp only [Matrix.submatrix_apply, id_eq]
  rcases lt_trichotomy i.val r₀.val with hlt | heq | hgt
  · have hlt' : (i.cast hk.symm).val < sectionRows M' j := hm ▸ hlt
    let i₁ : Fin (k - 1) := ⟨(i.cast hk.symm).val, Nat.lt_of_lt_of_le hlt' (sectionRows_le M' j)⟩
    have hi₁ : i₁.val < r₀.val := by simpa [i₁] using hlt
    rw [insMatrix_apply_lt hM' hM'0 hnpiv' hness' hlt' col, hnew_eq,
      del_sectionCol_eq hM hM0 hpiv hness hr₀,
      delMatrix_apply_lt hM hM0 hpiv hness hr₀ hi₁ col]
    simp only [i₁, Fin.val_cast, add_sub_cancel_right]
  · have heq' : (i.cast hk.symm).val = sectionRows M' j := hm ▸ heq
    rw [insMatrix_apply_eq hM' hM'0 hnpiv' hness' heq' col, hnew_eq, Fin.ext heq]
  · have hgt' : sectionRows M' j < (i.cast hk.symm).val := hm ▸ hgt
    let i₂ : Fin (k - 1) := ⟨(i.cast hk.symm).val - 1, by
      have := (i.cast hk.symm).isLt; omega⟩
    have hge : ¬ i₂.val < r₀.val := by simp [i₂]; omega
    rw [insMatrix_apply_gt hM' hM'0 hnpiv' hness' hgt' col,
      delMatrix_apply_ge hM hM0 hpiv hness hr₀ hge col]
    congr 1
    ext
    simp [i₂]
    omega

/-- Subspace-level invariance under deletion followed by insertion at the same column:
`span F (range (insMatrix (delMatrix M j) j)) = span F (range M)`. -/
theorem span_range_insMatrix_delMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j) :
    Submodule.span F (Set.range (insMatrix (delMatrix M j) j)) =
      Submodule.span F (Set.range M) := by
  obtain ⟨r₀, _⟩ := id hpiv
  have hk : k - 1 + 1 = k := Nat.sub_add_cancel (by have := r₀.isLt; omega)
  rw [← span_range_submatrix_cast hk (insMatrix (delMatrix M j) j),
    insMatrix_delMatrix hM hM0 hpiv hness hk]

end InsTheorems

/-! ### Section Helpers for Multi-Column Operations -/

section MultiColumnHelpers

/-- `sectionRows M` is monotone in the column index. -/
theorem sectionRows_mono {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0) {i j : Fin n} (hij : i ≤ j) :
    sectionRows M i ≤ sectionRows M j := by
  by_contra hnot
  have hlt : sectionRows M j < sectionRows M i := Nat.lt_of_not_le hnot
  let r : Fin k := ⟨sectionRows M j, lt_of_lt_of_le hlt (sectionRows_le M i)⟩
  have hle_i : matrixPivotCol hM hM0 r ≤ i := (val_lt_sectionRows_iff hM hM0 i r).mp hlt
  have hnot_j : ¬ matrixPivotCol hM hM0 r ≤ j :=
    mt (val_lt_sectionRows_iff hM hM0 j r).mpr (lt_irrefl _)
  exact hnot_j (hle_i.trans hij)

/-- For `i < j`, inserting an inessential nonpivotal column `j` preserves `sectionRows _ i`. -/
theorem sectionRows_insMatrix_of_lt {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {i j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) (hlt : i < j) :
    sectionRows (insMatrix M j) i = sectionRows M i := by
  let hM' := isReducedRowEchelon_insMatrix hM hM0 hnpiv hness
  let hM'0 := row_ne_zero_insMatrix hM hM0 hnpiv hness
  have hmono_row := sectionRows_mono hM.isRowEchelon hM0 hlt.le
  have hiff : ∀ r : Fin (k + 1),
      r.val < sectionRows (insMatrix M j) i ↔ r.val < sectionRows M i := by
    intro r
    rw [val_lt_sectionRows_iff hM'.isRowEchelon hM'0 i r]
    by_cases heqm : r.val = sectionRows M j
    · have hr_eq : r = ⟨sectionRows M j, Nat.lt_succ_of_le (sectionRows_le M j)⟩ := Fin.ext heqm
      rw [hr_eq, matrixPivotCol_insMatrix_pivotRow hM hM0 hnpiv hness]
      exact iff_of_false (not_le.mpr hlt) (by omega)
    · obtain ⟨r₀, hr₀⟩ := insRowMap_surj (sectionRows_le M j) heqm
      rw [← hr₀, matrixPivotCol_insMatrix_insRowMap hM hM0 hnpiv hness r₀,
        ← val_lt_sectionRows_iff hM.isRowEchelon hM0 i r₀]
      by_cases hr₀m : r₀.val < sectionRows M j
      · rw [insRowMap_apply_lt _ hr₀m]
      · rw [insRowMap_apply_ge _ hr₀m]
        have hnot1 : ¬ (⟨r₀.val + 1, Nat.succ_lt_succ r₀.isLt⟩ : Fin (k + 1)).val <
            sectionRows M i := by
          simp; omega
        have hnot2 : ¬ r₀.val < sectionRows M i := by omega
        exact iff_of_false hnot2 hnot1
  by_contra hne
  have hle1 := sectionRows_le (insMatrix M j) i
  have hle2 := sectionRows_le M i
  rcases lt_or_gt_of_ne hne with hlt0 | hgt0
  · exact absurd ((hiff ⟨sectionRows (insMatrix M j) i, by omega⟩).mpr hlt0) (lt_irrefl _)
  · exact absurd ((hiff ⟨sectionRows M i, by omega⟩).mp hgt0) (lt_irrefl _)

/-- For `i < j`, inserting an inessential nonpivotal column `j` preserves `sectionCol _ i` up to
`Fin.cast`. -/
theorem sectionCol_insMatrix_of_lt {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {i j : Fin n}
    (hnpiv : ¬ IsPivotCol M j) (hness : ¬ IsEssential M j) (hlt : i < j)
    (u : Fin (sectionRows (insMatrix M j) i)) :
    sectionCol (insMatrix M j) i u =
      sectionCol M i (u.cast (sectionRows_insMatrix_of_lt hM hM0 hnpiv hness hlt)) := by
  have hm := sectionRows_insMatrix_of_lt hM hM0 hnpiv hness hlt
  have hle := sectionRows_mono hM.isRowEchelon hM0 hlt.le
  have hu_lt : u.val < sectionRows M j := lt_of_lt_of_le (hm ▸ u.isLt) hle
  rw [sectionCol_apply, sectionCol_apply]
  have hcast_eq : u.castLE (sectionRows_le (insMatrix M j) i) =
      ⟨u.val, Nat.lt_succ_of_lt (lt_of_lt_of_le hu_lt (sectionRows_le M j))⟩ := rfl
  rw [hcast_eq, insMatrix_apply_lt hM hM0 hnpiv hness hu_lt i, insNewRow_apply_lt M hlt,
    mul_zero, sub_zero]
  rfl

end MultiColumnHelpers

end Papers.arxiv_2407_06559
