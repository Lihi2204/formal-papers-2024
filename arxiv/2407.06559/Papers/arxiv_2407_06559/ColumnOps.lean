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

public import Papers.arxiv_2407_06559.PivotMap
public import Papers.arxiv_2407_06559.VogtVoigt

/-!
# Column Deletion on Reduced Row-Echelon Matrices

This module formalizes the first part of Section 3.3 (and the arbitrary-field extension in the
Section 3 remark) of Jonathan D. Farley and Murali K. Srinivasan,
*"Subspaces, subsets, and Motzkin paths"* (`arXiv:2407.06559`), over an arbitrary field `F`:

1. **Shared RREF, section, and rank-one helpers**: `isPivotCol_iff_mem_leftPivots`,
   `leftPivots_span_eq_image`, `isEssential_rrefOfSubspace_iff`,
   `rightPivots_eq_insert_of_witness`, `psiPath_eq_of_pivots_insert`,
   `sectionRows_lt_of_not_isPivotCol`, and cast lemmas for `vvPhi`, `smMatrix`, `smInv`,
   `dotProduct`, `sectionMatrix`, and row spans.
2. **Single-column deletion `delMatrix` and Lemma 3.8**: deleting an inessential pivotal column
   `j` from a reduced row-echelon matrix `M` via a rank-one update governed by `(vvPhi s).symm`,
   preserving RREF, nonzero rows, lexically first basis indices of the section matrix, and the
   associated Motzkin path `psiPath`, along with entrywise/row/section/pivot formulas.

## Main declarations

- `isPivotCol_iff_mem_leftPivots`, `leftPivots_span_eq_image`, `isEssential_rrefOfSubspace_iff`,
  `rightPivots_eq_insert_of_witness`, `psiPath_eq_of_pivots_insert`,
  `sectionRows_lt_of_not_isPivotCol`.
- `delMatrix`, `delMatrix_def`, `delTopN`, `delTopN_apply`, `delD`, `delD_apply`,
  `delD_lexBasisRowIdx`, `delRowMap`, `delMatrix_apply_lt`, `delMatrix_apply_ge`,
  `delMatrix_row_lt`, `delMatrix_row_ge`, `isLeadingEntry_delMatrix`, `matrixPivotCol_delMatrix`.
- `isReducedRowEchelon_delMatrix`, `row_ne_zero_delMatrix`, `span_range_delMatrix_le`,
  `leftPivots_delMatrix`, `not_isPivotCol_delMatrix`, `sectionRows_delMatrix_eq`,
  `del_sectionMatrix_eq_submatrix`, `del_sectionCol_eq`, `del_forall_vecMul_eq_zero_iff_topN`,
  `forall_vecMul_eq_zero_iff_delMatrix`, `lexBasisIndices_delMatrix`,
  `linearIndependent_rows_delMatrix_iff`, `lexBasisSubmatrix_delMatrix_eq`,
  `not_isEssential_delMatrix`, `rightPivots_delMatrix`, `psiPath_delMatrix`.

## Source correspondence (`bp.tex`, Section 3 & Remark)

- Lines 1260–1342: `delMatrix` and Lemma 3.8.
- Lines 1656–1669 (Remark): full generality over an arbitrary field `F`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_06559

open scoped Matrix

/-! ### Shared RREF, Section, and Right-Pivot Helpers -/

section Helpers

/-- A column `j` is a leading pivot column of RREF matrix `M` with no zero rows if and only if
`j` belongs to `leftPivots` of the row space of `M`. -/
theorem isPivotCol_iff_mem_leftPivots {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (j : Fin n) : IsPivotCol M j ↔ j ∈ leftPivots (Submodule.span F (Set.range M)) := by
  rw [mem_leftPivots_iff_ne_zero]
  exact ((hM.exists_mem_span_range_leading_iff
    (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0) j).trans
    (isPivotCol_iff_mem_range hM.isRowEchelon hM0 j).symm).symm

/-- `leftPivots` of the row space of an RREF matrix `M` with no zero rows equals the image of
`matrixPivotCol`. -/
theorem leftPivots_span_eq_image {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) :
    leftPivots (Submodule.span F (Set.range M)) =
      Finset.univ.image (matrixPivotCol hM.isRowEchelon hM0) := by
  ext j
  rw [← isPivotCol_iff_mem_leftPivots hM hM0 j,
    isPivotCol_iff_mem_range hM.isRowEchelon hM0 j]
  simp [Set.mem_range, eq_comm]

/-- A column `j` is essential in `rrefOfSubspace (span F (range M))` if and only if it is
essential in `M`. -/
theorem isEssential_rrefOfSubspace_iff {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (j : Fin n) :
    IsEssential (rrefOfSubspace (Submodule.span F (Set.range M))) j ↔ IsEssential M j := by
  classical
  let X := Submodule.span F (Set.range M)
  have hspan : Submodule.span F (Set.range (rrefOfSubspace X)) = X := span_range_rrefOfSubspace X
  have hp_rref : IsPivotCol (rrefOfSubspace X) j ↔ IsPivotCol M j := by
    rw [isPivotCol_iff_mem_leftPivots (isReducedRowEchelon_rrefOfSubspace X)
      (row_ne_zero_rrefOfSubspace X) j, hspan, isPivotCol_iff_mem_leftPivots hM hM0 j]
  have hr_rref : j ∈ rightPivots X ↔
      (IsPivotCol (rrefOfSubspace X) j ∧ ¬ IsEssential (rrefOfSubspace X) j) ∨
      (¬ IsPivotCol (rrefOfSubspace X) j ∧ IsEssential (rrefOfSubspace X) j) := by
    simpa [hspan] using mem_rightPivots_span_iff (isReducedRowEchelon_rrefOfSubspace X)
      (row_ne_zero_rrefOfSubspace X) j
  have hr_M := mem_rightPivots_span_iff hM hM0 j
  change j ∈ rightPivots X ↔ _ at hr_M
  by_cases hp : IsPivotCol M j
  · have hp' : IsPivotCol (rrefOfSubspace X) j := hp_rref.mpr hp
    simp only [hp, hp', true_and, not_true_eq_false, false_and, or_false] at hr_rref hr_M
    exact not_iff_not.mp (hr_rref.symm.trans hr_M)
  · have hp' : ¬ IsPivotCol (rrefOfSubspace X) j := hp_rref.not.mpr hp
    simp only [hp, hp', not_false_eq_true, true_and, false_and, false_or] at hr_rref hr_M
    exact hr_rref.symm.trans hr_M

/-- Cast compatibility for `(vvPhi _).symm`. -/
theorem vvPhi_symm_cast {F : Type*} [Field F] {s₁ s₂ : ℕ} (hs : s₁ = s₂)
    (c : Fin s₁ → F) :
    (vvPhi s₂).symm (c ∘ Fin.cast hs.symm) = (vvPhi s₁).symm c ∘ Fin.cast hs.symm := by
  subst hs
  rfl

/-- Cast compatibility for `vvPhi`. -/
theorem vvPhi_cast {F : Type*} [Field F] {s₁ s₂ : ℕ} (hs : s₁ = s₂) (b : Fin s₁ → F) :
    vvPhi s₂ (b ∘ Fin.cast hs.symm) = vvPhi s₁ b ∘ Fin.cast hs.symm := by
  subst hs
  rfl

/-- Cast compatibility for `smMatrix`. -/
theorem smMatrix_cast {F : Type*} [CommRing F] {s₁ s₂ : ℕ} (hs : s₁ = s₂)
    (b c : Fin s₁ → F) :
    smMatrix (b ∘ Fin.cast hs.symm) (c ∘ Fin.cast hs.symm) =
      (smMatrix b c).submatrix (Fin.cast hs.symm) (Fin.cast hs.symm) := by
  subst hs
  rfl

/-- Cast compatibility for `smInv`. -/
theorem smInv_cast {F : Type*} [Field F] {s₁ s₂ : ℕ} (hs : s₁ = s₂)
    (b c : Fin s₁ → F) :
    smInv (b ∘ Fin.cast hs.symm) (c ∘ Fin.cast hs.symm) =
      (smInv b c).submatrix (Fin.cast hs.symm) (Fin.cast hs.symm) := by
  subst hs
  rfl

/-- Cast compatibility for `dotProduct`. -/
theorem dotProduct_cast {F : Type*} [Semiring F] {s₁ s₂ : ℕ} (hs : s₁ = s₂)
    (u v : Fin s₁ → F) :
    dotProduct (u ∘ Fin.cast hs.symm) (v ∘ Fin.cast hs.symm) = dotProduct u v := by
  subst hs
  rfl

/-- Shared helper for proving `rightPivots X = insert j (rightPivots Y)` when `X = Y ⊔ span {u₀}`,
`u₀` has trailing pivot `j`, and every `v ∈ X` vanishing strictly above `j` (with `v j = 0`)
already lies in `Y`. -/
theorem rightPivots_eq_insert_of_witness {F : Type*} [Field F] {n : ℕ}
    {X Y : Submodule F (Fin n → F)} (hYX : Y ≤ X) (j : Fin n) {u₀ : Fin n → F}
    (hu₀X : u₀ ∈ X) (hu₀j : u₀ j = 1) (hu₀_gt : ∀ c > j, u₀ c = 0)
    (hsplit : ∀ v ∈ X, ∃ y ∈ Y, ∃ lam : F, v = y + lam • u₀)
    (hvanish : ∀ y ∈ Y, (∀ c > j, y c = 0) → y j = 0) :
    rightPivots X = insert j (rightPivots Y) := by
  ext c
  rw [Finset.mem_insert, mem_rightPivots, mem_rightPivots]
  by_cases hcj : c = j
  · subst hcj
    simp only [true_or, iff_true]
    exact ⟨u₀, hu₀X, hu₀_gt, hu₀j⟩
  · simp only [hcj, false_or]
    constructor
    · rintro ⟨v, hvX, hv_gt, hvc⟩
      obtain ⟨y, hyY, lam, rfl⟩ := hsplit v hvX
      rcases lt_or_gt_of_ne hcj with hlt | hgt
      · have hy_gt : ∀ i > j, y i = 0 := fun i hi ↦ by
          have hvi := hv_gt i (hlt.trans hi)
          simpa [hu₀_gt i hi] using hvi
        have hyj : y j = 0 := hvanish y hyY hy_gt
        have hvj : (y + lam • u₀) j = 0 := hv_gt j hlt
        have hlam : lam = 0 := by
          simpa [hyj, hu₀j] using hvj
        subst hlam
        simp only [zero_smul, add_zero] at hv_gt hvc ⊢
        exact ⟨y, hyY, hv_gt, hvc⟩
      · refine ⟨y, hyY, fun i hi ↦ ?_, ?_⟩
        · have hvi := hv_gt i hi
          simpa [hu₀_gt i (hgt.trans hi)] using hvi
        · simpa [hu₀_gt c hgt] using hvc
    · rintro ⟨y, hyY, hy_gt, hyc⟩
      exact ⟨y, hYX hyY, hy_gt, hyc⟩

/-- Consequence of `rightPivots_eq_insert_of_witness` when `j ∉ leftPivots Y`,
`leftPivots X = insert j (leftPivots Y)`, `rightPivots X = insert j (rightPivots Y)`, and
`j ∉ rightPivots Y`: `psiPath Y = psiPath X`. -/
theorem psiPath_eq_of_pivots_insert {F : Type*} [Field F] {n : ℕ}
    {X Y : Submodule F (Fin n → F)} {j : Fin n}
    (hL : leftPivots X = insert j (leftPivots Y)) (hjL : j ∉ leftPivots Y)
    (hR : rightPivots X = insert j (rightPivots Y)) (hjR : j ∉ rightPivots Y) :
    psiPath Y = psiPath X := by
  apply Combinatorics.MotzkinPath.step_injective
  rw [psiPath_step, psiPath_step]
  ext c
  by_cases hcj : c = j
  · have hjLX : j ∈ leftPivots X := hL ▸ Finset.mem_insert_self j _
    have hjRX : j ∈ rightPivots X := hR ▸ Finset.mem_insert_self j _
    have hY : psiStep Y j = .level := psiStep_eq_level_iff.mpr (iff_of_false hjL hjR)
    have hX : psiStep X j = .level := psiStep_eq_level_iff.mpr (iff_of_true hjLX hjRX)
    rw [hcj, hY, hX]
  · have hcL : c ∈ leftPivots Y ↔ c ∈ leftPivots X := by
      rw [hL, Finset.mem_insert, or_iff_right hcj]
    have hcR : c ∈ rightPivots Y ↔ c ∈ rightPivots X := by
      rw [hR, Finset.mem_insert, or_iff_right hcj]
    simp only [psiStep_def, Finset.mem_sdiff, hcL, hcR]

/-- Cast compatibility for `sectionMatrix` under row-dimension equality. -/
theorem sectionMatrix_cast {F : Type*} [Zero F] {k₁ k₂ n : ℕ} (hk : k₁ = k₂)
    (M : Matrix (Fin k₁) (Fin n) F) (j : Fin n) :
    sectionMatrix (M.submatrix (Fin.cast hk.symm) id) j =
      (sectionMatrix M j).submatrix (Fin.cast (by subst hk; rfl)) id := by
  subst hk
  rfl

/-- Row-span preservation under `Fin.cast` on row indices. -/
theorem span_range_submatrix_cast {F : Type*} [Semiring F] {k₁ k₂ n : ℕ} (hk : k₁ = k₂)
    (M : Matrix (Fin k₁) (Fin n) F) :
    Submodule.span F (Set.range (M.submatrix (Fin.cast hk.symm) id)) =
      Submodule.span F (Set.range M) := by
  subst hk
  rfl

/-- Inside `sectionRows M j`, row `r` has leading pivot strictly below `j` if and only if either
`j` is nonpivotal or `r.val + 1 < sectionRows M j`. -/
theorem sectionRows_lt_of_not_isPivotCol {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (j : Fin n) (r : Fin k) (hr : r.val < sectionRows M j) :
    matrixPivotCol hM hM0 r < j ↔ ¬ IsPivotCol M j ∨ r.val + 1 < sectionRows M j := by
  have hle : matrixPivotCol hM hM0 r ≤ j := (val_lt_sectionRows_iff hM hM0 j r).mp hr
  constructor
  · intro hlt
    by_cases hpiv : IsPivotCol M j
    · right
      obtain ⟨r₀, hr₀⟩ := hpiv
      have hpr₀ : matrixPivotCol hM hM0 r₀ = j :=
        (isLeadingEntry_matrixPivotCol hM hM0 r₀).unique hr₀
      have hm := sectionRows_eq_of_isLeadingEntry hM hM0 hpr₀
      have hrr₀ : r < r₀ := (strictMono_matrixPivotCol hM hM0).lt_iff_lt.mp (hpr₀ ▸ hlt)
      change r.val < r₀.val at hrr₀
      omega
    · exact Or.inl hpiv
  · rintro (hnp | hlt)
    · refine lt_of_le_of_ne hle fun h ↦ hnp ⟨r, h ▸ isLeadingEntry_matrixPivotCol hM hM0 r⟩
    · let r₁ : Fin k := ⟨r.val + 1, lt_of_lt_of_le hlt (sectionRows_le M j)⟩
      have hlt' : r < r₁ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.val)
      exact (strictMono_matrixPivotCol hM hM0 hlt').trans_le
        ((val_lt_sectionRows_iff hM hM0 j r₁).mp hlt)

/-- Rank preservation under `Fin.cast` on row indices. -/
theorem rank_submatrix_cast {F : Type*} [Field F] {m₁ m₂ c : ℕ} (hm : m₁ = m₂)
    (N : Matrix (Fin m₁) (Fin c) F) :
    (N.submatrix (Fin.cast hm.symm) id).rank = N.rank := by
  subst hm; rfl

/-- Membership in `lexBasisIndices` under `Fin.cast` on row indices. -/
theorem lexBasisIndices_submatrix_cast {F : Type*} [Field F] {m₁ m₂ c : ℕ} (hm : m₁ = m₂)
    (N : Matrix (Fin m₁) (Fin c) F) (i : Fin m₂) :
    i ∈ lexBasisIndices (N.submatrix (Fin.cast hm.symm) id) ↔
      i.cast hm.symm ∈ lexBasisIndices N := by
  subst hm; rfl

/-- `lexBasisRowIdx` under `Fin.cast` on row indices. -/
theorem lexBasisRowIdx_submatrix_cast {F : Type*} [Field F] {m₁ m₂ c : ℕ} (hm : m₁ = m₂)
    (N : Matrix (Fin m₁) (Fin c) F) (t : Fin (N.submatrix (Fin.cast hm.symm) id).rank) :
    lexBasisRowIdx (N.submatrix (Fin.cast hm.symm) id) t =
      (lexBasisRowIdx N (t.cast (rank_submatrix_cast hm N))).cast hm := by
  subst hm; rfl

/-- `lexBasisSubmatrix` under `Fin.cast` on row indices. -/
theorem lexBasisSubmatrix_submatrix_cast {F : Type*} [Field F] {m₁ m₂ c : ℕ} (hm : m₁ = m₂)
    (N : Matrix (Fin m₁) (Fin c) F) :
    (lexBasisSubmatrix (N.submatrix (Fin.cast hm.symm) id)).submatrix
        (Fin.cast (rank_submatrix_cast hm N).symm) id =
      lexBasisSubmatrix N := by
  subst hm; rfl

/-- `lexBasisCoord` under `Fin.cast` on row indices. -/
theorem lexBasisCoord_submatrix_cast {F : Type*} [Field F] {m₁ m₂ c : ℕ} (hm : m₁ = m₂)
    (N : Matrix (Fin m₁) (Fin c) F) {v : Fin c → F}
    (hv : v ∈ Submodule.span F (Set.range (N.submatrix (Fin.cast hm.symm) id)))
    (hv' : v ∈ Submodule.span F (Set.range N)) :
    lexBasisCoord (N.submatrix (Fin.cast hm.symm) id) hv =
      lexBasisCoord N hv' ∘ Fin.cast (rank_submatrix_cast hm N) := by
  subst hm; rfl

/-- If `j < i` and `r₀` has leading entry at `i`, then `sectionRows M j ≤ r₀.val`. -/
theorem sectionRows_le_of_lt_isLeadingEntry {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    {r₀ : Fin k} {i j : Fin n} (hr₀ : M.IsLeadingEntry r₀ i) (hlt : j < i) :
    sectionRows M j ≤ r₀.val := by
  by_contra hnot
  have hr₀_lt : r₀.val < sectionRows M j := Nat.lt_of_not_le hnot
  have hle := (val_lt_sectionRows_iff hM hM0 j r₀).mp hr₀_lt
  have heq : matrixPivotCol hM hM0 r₀ = i :=
    (isLeadingEntry_matrixPivotCol hM hM0 r₀).unique hr₀
  exact absurd (heq ▸ hle) (not_le.mpr hlt)

end Helpers

/-! ### Section 3.3.1: Column Deletion `delMatrix` and Lemma 3.8 -/

section Deletion

/-- Top `r₀.val` rows of `sectionMatrix M j` (the submatrix `N` strictly above the pivot row `r₀`
and strictly to the right of column `j`). -/
def delTopN {F : Type*} {k n : ℕ} (M : Matrix (Fin k) (Fin n) F) (j : Fin n)
    (r₀ : Fin k) : Matrix (Fin r₀.val) (Fin (n - 1 - j.val)) F :=
  Matrix.of fun r c ↦ M ⟨r.val, Nat.lt_trans r.isLt r₀.isLt⟩ (tailCol j c)

/-- Definitional equation for `delTopN`. -/
theorem delTopN_def {F : Type*} {k n : ℕ} (M : Matrix (Fin k) (Fin n) F) (j : Fin n)
    (r₀ : Fin k) :
    delTopN M j r₀ =
      Matrix.of fun r c ↦ M ⟨r.val, Nat.lt_trans r.isLt r₀.isLt⟩ (tailCol j c) := rfl

/-- Entrywise evaluation of `delTopN`. -/
@[simp] theorem delTopN_apply {F : Type*} {k n : ℕ} (M : Matrix (Fin k) (Fin n) F)
    (j : Fin n) (r₀ : Fin k) (r : Fin r₀.val) (c : Fin (n - 1 - j.val)) :
    delTopN M j r₀ r c = M ⟨r.val, Nat.lt_trans r.isLt r₀.isLt⟩ (tailCol j c) := rfl

/-- Auxiliary data-carrying deletion of an inessential pivotal column `j` from an RREF matrix `M`
with no zero rows, producing a `(k - 1) × n` matrix. -/
noncomputable def delMatrixAux {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (_hM : M.IsReducedRowEchelon) (_hM0 : ∀ i, M i ≠ 0)
    (j : Fin n) (hpiv : IsPivotCol M j) : Matrix (Fin (k - 1)) (Fin n) F :=
  let r₀ := hpiv.choose
  let N : Matrix (Fin r₀.val) (Fin (n - 1 - j.val)) F := delTopN M j r₀
  let d : Fin r₀.val → F := fun u ↦
    let _ := Classical.propDecidable
    if h : sectionLastRow M j ∈ Submodule.span F (Set.range N) then
      let c : Fin N.rank → F := lexBasisCoord N h
      let b : Fin N.rank → F := (vvPhi N.rank).symm c
      dotProduct (lexBasisCoord N (Submodule.subset_span ⟨u, rfl⟩)) b
    else 0
  Matrix.of fun i col ↦
    if hi : i.val < r₀.val then
      M ⟨i.val, Nat.lt_trans hi r₀.isLt⟩ col + d ⟨i.val, hi⟩ * M r₀ col
    else
      M ⟨i.val + 1, by have := r₀.isLt; have := i.isLt; omega⟩ col

/-- Delete an inessential pivotal column `j` from `M : Matrix (Fin k) (Fin n) F`. Totalized as `0`
if `M` is not RREF with nonzero rows or `j` is not an inessential pivotal column. -/
noncomputable def delMatrix {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) : Matrix (Fin (k - 1)) (Fin n) F :=
  let _ := Classical.propDecidable
  if h : M.IsReducedRowEchelon ∧ (∀ i, M i ≠ 0) ∧ IsPivotCol M j ∧ ¬ IsEssential M j then
    delMatrixAux M h.1 h.2.1 j h.2.2.1
  else 0

/-- Definitional equation for `delMatrix`. -/
theorem delMatrix_def {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) :
    delMatrix M j =
      let _ := Classical.propDecidable
      if h : M.IsReducedRowEchelon ∧ (∀ i, M i ≠ 0) ∧ IsPivotCol M j ∧ ¬ IsEssential M j then
        delMatrixAux M h.1 h.2.1 j h.2.2.1
      else 0 := rfl

section DelSetup

/-- Uniqueness of the leading pivot row `r₀` chosen by `hpiv : IsPivotCol M j`. -/
theorem del_pivot_row_eq {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) :
    hpiv.choose = r₀ :=
  StrictMono.injective (strictMono_matrixPivotCol hM.isRowEchelon hM0) (by
    rw [(isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 hpiv.choose).unique hpiv.choose_spec,
      (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r₀).unique hr₀])

/-- When `j` is an inessential pivotal column with leading entry in row `r₀`, the last row
`sectionLastRow M j` lies in the row space of `delTopN M j r₀`. -/
theorem del_sectionLastRow_mem {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) :
    sectionLastRow M j ∈ Submodule.span F (Set.range (delTopN M j r₀)) := by
  have hpr₀ : matrixPivotCol hM.isRowEchelon hM0 r₀ = j :=
    (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r₀).unique hr₀
  have hm : sectionRows M j = r₀.val + 1 :=
    sectionRows_eq_of_isLeadingEntry hM.isRowEchelon hM0 hpr₀
  have hmem := (isEssential_iff_of_isPivotCol hpiv).not.mp hness
  rw [not_not] at hmem
  have hrange : (Set.range fun i : Fin (sectionRows M j - 1) ↦
      sectionMatrix M j ⟨i.val, by have := i.isLt; omega⟩) =
      Set.range (delTopN M j r₀) := by
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i.val, by have := i.isLt; omega⟩, funext fun c ↦ rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i.val, by omega⟩, funext fun c ↦ rfl⟩
  rwa [hrange] at hmem

/-- The column vector `d` of row-operation multipliers used by `delMatrix M j`. -/
noncomputable def delD {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) : Fin r₀.val → F :=
  let N := delTopN M j r₀
  let ha := del_sectionLastRow_mem hM hM0 hpiv hness hr₀
  let c := lexBasisCoord N ha
  let b := (vvPhi N.rank).symm c
  fun u ↦ dotProduct (lexBasisCoord N (Submodule.subset_span ⟨u, rfl⟩)) b

/-- Entrywise formula for `delD`. -/
theorem delD_apply {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) (u : Fin r₀.val) :
    delD hM hM0 hpiv hness hr₀ u =
      dotProduct (lexBasisCoord (delTopN M j r₀) (Submodule.subset_span ⟨u, rfl⟩))
        ((vvPhi (delTopN M j r₀).rank).symm
          (lexBasisCoord (delTopN M j r₀) (del_sectionLastRow_mem hM hM0 hpiv hness hr₀))) := rfl

/-- Evaluation of `delD` at the lexically first basis row index `lexBasisRowIdx (delTopN M j r₀) t`.
-/
theorem delD_lexBasisRowIdx {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) (t : Fin (delTopN M j r₀).rank) :
    delD hM hM0 hpiv hness hr₀ (lexBasisRowIdx (delTopN M j r₀) t) =
      ((vvPhi (delTopN M j r₀).rank).symm
        (lexBasisCoord (delTopN M j r₀) (del_sectionLastRow_mem hM hM0 hpiv hness hr₀))) t := by
  dsimp only [delD]
  rw [lexBasisCoord_row_lexBasisRowIdx, single_dotProduct, one_mul]

/-- Entrywise formula for `delMatrix M j` on rows strictly above the pivot row `r₀`. -/
theorem delMatrix_apply_lt {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j)
    {i : Fin (k - 1)} (hi : i.val < r₀.val) (col : Fin n) :
    delMatrix M j i col = M ⟨i.val, Nat.lt_trans hi r₀.isLt⟩ col +
      delD hM hM0 hpiv hness hr₀ ⟨i.val, hi⟩ * M r₀ col := by
  have hcond : M.IsReducedRowEchelon ∧ (∀ i, M i ≠ 0) ∧ IsPivotCol M j ∧ ¬ IsEssential M j :=
    ⟨hM, hM0, hpiv, hness⟩
  rw [delMatrix_def, dite_eq_left hcond]
  dsimp only [delMatrixAux]
  have hch : hpiv.choose = r₀ := del_pivot_row_eq hM hM0 hpiv hr₀
  subst hch
  simp only [Matrix.of_apply, dite_eq_left hi]
  have hmem := del_sectionLastRow_mem hM hM0 hpiv hness hr₀
  rw [dite_eq_left hmem]
  rfl

/-- Entrywise formula for `delMatrix M j` on rows at or below `r₀` (shifted down by `1`). -/
theorem delMatrix_apply_ge {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j)
    {i : Fin (k - 1)} (hi : ¬ i.val < r₀.val) (col : Fin n) :
    delMatrix M j i col = M ⟨i.val + 1, by have := r₀.isLt; have := i.isLt; omega⟩ col := by
  have hcond : M.IsReducedRowEchelon ∧ (∀ i, M i ≠ 0) ∧ IsPivotCol M j ∧ ¬ IsEssential M j :=
    ⟨hM, hM0, hpiv, hness⟩
  rw [delMatrix_def, dite_eq_left hcond]
  dsimp only [delMatrixAux]
  have hch : hpiv.choose = r₀ := del_pivot_row_eq hM hM0 hpiv hr₀
  subst hch
  simp only [Matrix.of_apply, dite_eq_right hi]

/-- Row-level formula for `delMatrix M j` on rows `i.val < r₀.val`. -/
theorem delMatrix_row_lt {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j)
    {i : Fin (k - 1)} (hi : i.val < r₀.val) :
    delMatrix M j i =
      M ⟨i.val, Nat.lt_trans hi r₀.isLt⟩ + delD hM hM0 hpiv hness hr₀ ⟨i.val, hi⟩ • M r₀ := by
  funext col
  exact delMatrix_apply_lt hM hM0 hpiv hness hr₀ hi col

/-- Row-level formula for `delMatrix M j` on rows `¬ i.val < r₀.val`. -/
theorem delMatrix_row_ge {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j)
    {i : Fin (k - 1)} (hi : ¬ i.val < r₀.val) :
    delMatrix M j i = M ⟨i.val + 1, by have := r₀.isLt; have := i.isLt; omega⟩ := by
  funext col
  exact delMatrix_apply_ge hM hM0 hpiv hness hr₀ hi col

/-- Order-preserving row reindexing `Fin (k - 1) → Fin k` skipping row `r₀`. -/
def delRowMap {k : ℕ} (r₀ : Fin k) (i : Fin (k - 1)) : Fin k :=
  if hi : i.val < r₀.val then ⟨i.val, Nat.lt_trans hi r₀.isLt⟩
  else ⟨i.val + 1, by have := r₀.isLt; have := i.isLt; omega⟩

/-- Definitional equation for `delRowMap`. -/
theorem delRowMap_def {k : ℕ} (r₀ : Fin k) (i : Fin (k - 1)) :
    delRowMap r₀ i =
      if hi : i.val < r₀.val then ⟨i.val, Nat.lt_trans hi r₀.isLt⟩
      else ⟨i.val + 1, by have := r₀.isLt; have := i.isLt; omega⟩ := rfl

/-- Evaluation of `delRowMap r₀` for `i.val < r₀.val`. -/
theorem delRowMap_apply_lt {k : ℕ} (r₀ : Fin k) {i : Fin (k - 1)} (hi : i.val < r₀.val) :
    delRowMap r₀ i = ⟨i.val, Nat.lt_trans hi r₀.isLt⟩ :=
  dite_eq_left hi

/-- Evaluation of `delRowMap r₀` for `¬ i.val < r₀.val`. -/
theorem delRowMap_apply_ge {k : ℕ} (r₀ : Fin k) {i : Fin (k - 1)} (hi : ¬ i.val < r₀.val) :
    delRowMap r₀ i = ⟨i.val + 1, by have := r₀.isLt; have := i.isLt; omega⟩ :=
  dite_eq_right hi

/-- `delRowMap r₀` is strictly increasing. -/
theorem strictMono_delRowMap {k : ℕ} (r₀ : Fin k) : StrictMono (delRowMap r₀) := by
  intro i₁ i₂ hlt
  dsimp only [delRowMap]
  split_ifs with h1 h2 h2
  · exact Fin.mk_lt_mk.mpr hlt
  · exact Fin.mk_lt_mk.mpr (by omega)
  · omega
  · exact Fin.mk_lt_mk.mpr (by omega)

/-- `delRowMap r₀` never takes the value `r₀`. -/
theorem delRowMap_ne {k : ℕ} (r₀ : Fin k) (i : Fin (k - 1)) : delRowMap r₀ i ≠ r₀ := by
  dsimp only [delRowMap]
  split_ifs with h
  · exact Fin.ne_of_lt (Fin.mk_lt_mk.mpr h)
  · exact Fin.ne_of_gt (Fin.mk_lt_mk.mpr (by omega))

/-- Every row index `r ≠ r₀` lies in the range of `delRowMap r₀`. -/
theorem delRowMap_surj {k : ℕ} (r₀ : Fin k) {r : Fin k} (hr : r ≠ r₀) :
    ∃ i : Fin (k - 1), delRowMap r₀ i = r := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · refine ⟨⟨r.val, by have := r₀.isLt; omega⟩, ?_⟩
    exact delRowMap_apply_lt r₀ (Fin.lt_def.mp hlt)
  · refine ⟨⟨r.val - 1, by have := r.isLt; omega⟩, ?_⟩
    have hge : ¬ r.val - 1 < r₀.val := by change r₀.val < r.val at hgt; omega
    rw [delRowMap_apply_ge r₀ hge]
    ext; change r.val - 1 + 1 = r.val; change r₀.val < r.val at hgt; omega

/-- Leading entry position of each row of `delMatrix M j`. -/
theorem isLeadingEntry_delMatrix {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) (i : Fin (k - 1)) :
    (delMatrix M j).IsLeadingEntry i
      (matrixPivotCol hM.isRowEchelon hM0 (delRowMap r₀ i)) := by
  let p := matrixPivotCol hM.isRowEchelon hM0
  have hp : ∀ r, M.IsLeadingEntry r (p r) := isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0
  have hp_mono := strictMono_matrixPivotCol hM.isRowEchelon hM0
  have hpr₀ : p r₀ = j := (hp r₀).unique hr₀
  by_cases hi : i.val < r₀.val
  · have hmap : delRowMap r₀ i = ⟨i.val, Nat.lt_trans hi r₀.isLt⟩ := delRowMap_apply_lt r₀ hi
    have hir₀ : (⟨i.val, Nat.lt_trans hi r₀.isLt⟩ : Fin k) < r₀ := Fin.mk_lt_mk.mpr hi
    have hlt_j : p (delRowMap r₀ i) < j := hpr₀ ▸ hp_mono (hmap ▸ hir₀)
    have hlead : M.IsLeadingEntry ⟨i.val, Nat.lt_trans hi r₀.isLt⟩ (p (delRowMap r₀ i)) :=
      hmap ▸ hp _
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · rw [delMatrix_apply_lt hM hM0 hpiv hness hr₀ hi, hlead.1 c hc,
        hr₀.1 c (hc.trans hlt_j), mul_zero, add_zero]
    · rw [delMatrix_apply_lt hM hM0 hpiv hness hr₀ hi, hr₀.1 _ hlt_j, mul_zero, add_zero]
      exact hlead.2
  · have hmap : delRowMap r₀ i = ⟨i.val + 1, by have := r₀.isLt; have := i.isLt; omega⟩ :=
      delRowMap_apply_ge r₀ hi
    have hrow : delMatrix M j i = M (delRowMap r₀ i) := by
      rw [delMatrix_row_ge hM hM0 hpiv hness hr₀ hi, hmap]
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · rw [hrow]; exact (hp (delRowMap r₀ i)).1 c hc
    · rw [hrow]; exact (hp (delRowMap r₀ i)).2

/-- Entrywise formula for `delMatrix M j` on columns strictly to the left of `j`. -/
theorem delMatrix_apply_col_lt {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) (i : Fin (k - 1)) {col : Fin n} (hcol : col < j) :
    delMatrix M j i col = M (delRowMap r₀ i) col := by
  by_cases hi : i.val < r₀.val
  · rw [delMatrix_apply_lt hM hM0 hpiv hness hr₀ hi col, hr₀.1 col hcol, mul_zero, add_zero,
      delRowMap_apply_lt r₀ hi]
  · rw [delMatrix_apply_ge hM hM0 hpiv hness hr₀ hi col, delRowMap_apply_ge r₀ hi]

end DelSetup

section DelTheorems

/-- `delMatrix M j` is in reduced row-echelon form. -/
theorem isReducedRowEchelon_delMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j) :
    (delMatrix M j).IsReducedRowEchelon := by
  obtain ⟨r₀, hr₀⟩ := id hpiv
  let p := matrixPivotCol hM.isRowEchelon hM0
  have hp := isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0
  have hp_mono := strictMono_matrixPivotCol hM.isRowEchelon hM0
  refine isReducedRowEchelon_of_isLeadingEntry (p ∘ delRowMap r₀)
    (hp_mono.comp (strictMono_delRowMap r₀)) (isLeadingEntry_delMatrix hM hM0 hpiv hness hr₀)
    (fun i ↦ ?_) (fun i₁ i₂ hlt ↦ ?_)
  · dsimp only [Function.comp_apply]
    by_cases hi : i.val < r₀.val
    · have hmap : delRowMap r₀ i = ⟨i.val, Nat.lt_trans hi r₀.isLt⟩ := delRowMap_apply_lt r₀ hi
      have hlt_j : p (delRowMap r₀ i) < j := by
        rw [← (hp r₀).unique hr₀]
        exact hp_mono (by rw [hmap]; exact Fin.mk_lt_mk.mpr hi)
      rw [delMatrix_apply_lt hM hM0 hpiv hness hr₀ hi, hr₀.1 _ hlt_j, mul_zero, add_zero, ← hmap]
      dsimp only [p]
      exact hM.eq_one (hp _)
    · have hmap : delRowMap r₀ i = ⟨i.val + 1, by have := r₀.isLt; have := i.isLt; omega⟩ :=
        delRowMap_apply_ge r₀ hi
      rw [delMatrix_apply_ge hM hM0 hpiv hness hr₀ hi, ← hmap]
      dsimp only [p]
      exact hM.eq_one (hp _)
  · dsimp only [Function.comp_apply, p]
    have hlt' : delRowMap r₀ i₁ < delRowMap r₀ i₂ := strictMono_delRowMap r₀ hlt
    have hne : r₀ ≠ delRowMap r₀ i₂ := (delRowMap_ne r₀ i₂).symm
    by_cases hi₁ : i₁.val < r₀.val
    · have hmap₁ : delRowMap r₀ i₁ = ⟨i₁.val, Nat.lt_trans hi₁ r₀.isLt⟩ :=
        delRowMap_apply_lt r₀ hi₁
      rw [delMatrix_apply_lt hM hM0 hpiv hness hr₀ hi₁, ← hmap₁,
        hM.eq_zero hlt' (hp _), hM.eq_zero_of_ne_of_isLeadingEntry hne (hp _),
        mul_zero, add_zero]
    · have hmap₁ : delRowMap r₀ i₁ = ⟨i₁.val + 1, by have := r₀.isLt; have := i₁.isLt; omega⟩ :=
        delRowMap_apply_ge r₀ hi₁
      rw [delMatrix_apply_ge hM hM0 hpiv hness hr₀ hi₁, ← hmap₁, hM.eq_zero hlt' (hp _)]

/-- Every row of `delMatrix M j` is nonzero. -/
theorem row_ne_zero_delMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j) (i : Fin (k - 1)) :
    delMatrix M j i ≠ 0 := by
  obtain ⟨r₀, hr₀⟩ := id hpiv
  exact (isLeadingEntry_delMatrix hM hM0 hpiv hness hr₀ i).row_ne_zero

/-- Leading pivot column map of `delMatrix M j`. -/
theorem matrixPivotCol_delMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) :
    matrixPivotCol (isReducedRowEchelon_delMatrix hM hM0 hpiv hness).isRowEchelon
      (row_ne_zero_delMatrix hM hM0 hpiv hness) =
      matrixPivotCol hM.isRowEchelon hM0 ∘ delRowMap r₀ :=
  (eq_matrixPivotCol_of_isLeadingEntry _ _
    (isLeadingEntry_delMatrix hM hM0 hpiv hness hr₀)).symm

/-- The row space of `delMatrix M j` is contained in the row space of `M`. -/
theorem span_range_delMatrix_le {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j) :
    Submodule.span F (Set.range (delMatrix M j)) ≤ Submodule.span F (Set.range M) := by
  obtain ⟨r₀, hr₀⟩ := id hpiv
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi : i.val < r₀.val
  · rw [delMatrix_row_lt hM hM0 hpiv hness hr₀ hi]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r₀, rfl⟩))
  · rw [delMatrix_row_ge hM hM0 hpiv hness hr₀ hi]
    exact Submodule.subset_span ⟨_, rfl⟩

/-- `leftPivots` of `delMatrix M j` equals `(leftPivots M).erase j`. -/
theorem leftPivots_delMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j) :
    leftPivots (Submodule.span F (Set.range (delMatrix M j))) =
      (leftPivots (Submodule.span F (Set.range M))).erase j := by
  obtain ⟨r₀, hr₀⟩ := id hpiv
  let p := matrixPivotCol hM.isRowEchelon hM0
  have hp := isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0
  have hp_mono := strictMono_matrixPivotCol hM.isRowEchelon hM0
  have hpr₀ : p r₀ = j := (hp r₀).unique hr₀
  rw [leftPivots_span_eq_image (isReducedRowEchelon_delMatrix hM hM0 hpiv hness)
    (row_ne_zero_delMatrix hM hM0 hpiv hness),
    matrixPivotCol_delMatrix hM hM0 hpiv hness hr₀, leftPivots_span_eq_image hM hM0]
  ext c
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, Finset.mem_erase]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨fun heq ↦ delRowMap_ne r₀ i (hp_mono.injective (heq.trans hpr₀.symm)),
      delRowMap r₀ i, rfl⟩
  · rintro ⟨hcj, r, rfl⟩
    have hne : r ≠ r₀ := fun heq ↦ hcj (heq ▸ hpr₀)
    obtain ⟨i, hi⟩ := delRowMap_surj r₀ hne
    exact ⟨i, congrArg p hi⟩

/-- `j` is not a pivotal column of `delMatrix M j`. -/
theorem not_isPivotCol_delMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j) : ¬ IsPivotCol (delMatrix M j) j := by
  rw [isPivotCol_iff_mem_leftPivots (isReducedRowEchelon_delMatrix hM hM0 hpiv hness)
    (row_ne_zero_delMatrix hM hM0 hpiv hness), leftPivots_delMatrix hM hM0 hpiv hness]
  exact Finset.notMem_erase j _

/-- Number of rows in the section of `delMatrix M j` at `j`. -/
theorem sectionRows_delMatrix_eq {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) :
    sectionRows (delMatrix M j) j = r₀.val := by
  let hM' := isReducedRowEchelon_delMatrix hM hM0 hpiv hness
  let hM'0 := row_ne_zero_delMatrix hM hM0 hpiv hness
  let p := matrixPivotCol hM.isRowEchelon hM0
  have hp := isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0
  have hp_mono := strictMono_matrixPivotCol hM.isRowEchelon hM0
  have hpr₀ : p r₀ = j := (hp r₀).unique hr₀
  have hlt_iff : ∀ r : Fin (k - 1), r.val < sectionRows (delMatrix M j) j ↔ r.val < r₀.val := by
    intro r
    rw [val_lt_sectionRows_iff hM'.isRowEchelon hM'0 j r,
      matrixPivotCol_delMatrix hM hM0 hpiv hness hr₀]
    dsimp only [Function.comp_apply]
    by_cases hr : r.val < r₀.val
    · have hmap : delRowMap r₀ r = ⟨r.val, Nat.lt_trans hr r₀.isLt⟩ := delRowMap_apply_lt r₀ hr
      have hle : p (delRowMap r₀ r) ≤ j := by
        rw [← hpr₀]
        exact (hp_mono (by rw [hmap]; exact Fin.mk_lt_mk.mpr hr)).le
      exact iff_of_true hle hr
    · have hmap : delRowMap r₀ r = ⟨r.val + 1, by have := r₀.isLt; have := r.isLt; omega⟩ :=
        delRowMap_apply_ge r₀ hr
      have hgt : j < p (delRowMap r₀ r) := by
        rw [← hpr₀]
        exact hp_mono (by rw [hmap]; exact Fin.mk_lt_mk.mpr (by omega))
      exact iff_of_false (not_le.mpr hgt) hr
  by_contra hne
  have hle := sectionRows_le (delMatrix M j) j
  rcases lt_or_gt_of_ne hne with hlt0 | hgt0
  · exact absurd ((hlt_iff ⟨sectionRows (delMatrix M j) j, by omega⟩).mpr hlt0) (lt_irrefl _)
  · exact absurd ((hlt_iff ⟨r₀.val, by have := r₀.isLt; omega⟩).mp hgt0) (lt_irrefl _)

/-- Entrywise representation of `sectionMatrix (delMatrix M j) j` as a rank-one update of
`delTopN M j r₀`. -/
theorem del_sectionMatrix_eq_submatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) :
    (sectionMatrix (delMatrix M j) j).submatrix
      (Fin.cast (sectionRows_delMatrix_eq hM hM0 hpiv hness hr₀).symm) id =
      Matrix.of fun (u : Fin r₀.val) (c : Fin (n - 1 - j.val)) ↦
        delTopN M j r₀ u c +
          delD hM hM0 hpiv hness hr₀ u * sectionLastRow M j c := by
  ext u c
  simp only [Matrix.submatrix_apply, id_eq, sectionMatrix_apply, Matrix.of_apply]
  have hi : (u.cast (sectionRows_delMatrix_eq hM hM0 hpiv hness hr₀).symm).val < r₀.val := u.isLt
  rw [delMatrix_apply_lt hM hM0 hpiv hness hr₀ hi (tailCol j c)]
  have hpr₀ : matrixPivotCol hM.isRowEchelon hM0 r₀ = j :=
    (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r₀).unique hr₀
  rw [sectionLastRow_of_isLeadingEntry hM.isRowEchelon hM0 hpr₀ c]
  rfl

/-- Column prefix `sectionCol (delMatrix M j) j` coincides with `delD`. -/
theorem del_sectionCol_eq {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) (u : Fin (sectionRows (delMatrix M j) j)) :
    sectionCol (delMatrix M j) j u =
      delD hM hM0 hpiv hness hr₀ ⟨u.val,
        (sectionRows_delMatrix_eq hM hM0 hpiv hness hr₀) ▸ u.isLt⟩ := by
  have hi : (u.castLE (sectionRows_le (delMatrix M j) j)).val < r₀.val :=
    (sectionRows_delMatrix_eq hM hM0 hpiv hness hr₀) ▸ u.isLt
  rw [sectionCol_apply, delMatrix_apply_lt hM hM0 hpiv hness hr₀ hi j]
  have hne : (⟨(u.castLE (sectionRows_le (delMatrix M j) j)).val,
      Nat.lt_trans hi r₀.isLt⟩ : Fin k) ≠ r₀ :=
    Fin.ne_of_lt (Fin.mk_lt_mk.mpr hi)
  rw [hM.eq_zero_of_ne_of_isLeadingEntry hne hr₀, hM.eq_one hr₀, mul_one, zero_add]
  rfl

/-- Left-kernel row-relation equivalence between `delTopN M j r₀` and the cast of
`sectionMatrix (delMatrix M j) j`. -/
theorem del_forall_vecMul_eq_zero_iff_topN {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) :
    ∀ α : Fin r₀.val → F,
      α ᵥ* delTopN M j r₀ = 0 ↔
        α ᵥ* ((sectionMatrix (delMatrix M j) j).submatrix
          (Fin.cast (sectionRows_delMatrix_eq hM hM0 hpiv hness hr₀).symm) id) = 0 := by
  let N := delTopN M j r₀
  let ha := del_sectionLastRow_mem hM hM0 hpiv hness hr₀
  let c := lexBasisCoord N ha
  let b := (vvPhi N.rank).symm c
  let a := sectionLastRow M j
  let Λ : Submodule.span F (Set.range N) →ₗ[F] (Fin (n - 1 - j.val) → F) :=
    { toFun := fun x ↦ x.1 + dotProduct (lexBasisCoordLinear N x) b • a
      map_add' := fun x y ↦ by
        rw [Submodule.coe_add, map_add, add_dotProduct, add_smul]
        abel
      map_smul' := fun r x ↦ by
        simp only [SetLike.val_smul, map_smul, smul_dotProduct, RingHom.id_apply, smul_add,
          smul_smul, smul_eq_mul] }
  have hΛ : Function.Injective Λ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let α := lexBasisCoord N x.2
    have hx_eq : x.1 = α ᵥ* lexBasisSubmatrix N :=
      (vecMul_lexBasisSubmatrix_lexBasisCoord N x.2).symm
    have ha_eq : a = c ᵥ* lexBasisSubmatrix N :=
      (vecMul_lexBasisSubmatrix_lexBasisCoord N ha).symm
    have hx' : (α + dotProduct α b • c) ᵥ* lexBasisSubmatrix N = 0 := by
      rw [Matrix.add_vecMul, Matrix.smul_vecMul, ← hx_eq, ← ha_eq]
      exact hx
    rw [Matrix.vecMul_eq_sum] at hx'
    have hli := Fintype.linearIndependent_iff.mp (linearIndependent_lexBasisSubmatrix N)
      (α + dotProduct α b • c) hx'
    have hsm : α ᵥ* smMatrix b c = 0 := by
      rw [smMatrix_vecMul]
      exact funext hli
    have hα : α = 0 := by
      have hmul := congrArg (fun v ↦ v ᵥ* smInv b c) hsm
      rw [Matrix.vecMul_vecMul, smMatrix_mul_smInv (dotProduct_vvPhi_symm_ne_neg_one N.rank c),
        Matrix.vecMul_one, Matrix.zero_vecMul] at hmul
      exact hmul
    apply Subtype.ext
    rw [Submodule.coe_zero, hx_eq, hα, Matrix.zero_vecMul]
  refine forall_vecMul_eq_zero_iff_of_injective_map Λ hΛ fun u ↦ ?_
  rw [del_sectionMatrix_eq_submatrix hM hM0 hpiv hness hr₀]
  rfl

/-- Row-relation equivalence between `delTopN M j r₀` and `sectionMatrix (delMatrix M j) j`
(via `Fin.cast` on rows). -/
theorem forall_vecMul_eq_zero_iff_delMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) :
    ∀ α : Fin (sectionRows (delMatrix M j) j) → F,
      α ᵥ* (delTopN M j r₀).submatrix
          (Fin.cast (sectionRows_delMatrix_eq hM hM0 hpiv hness hr₀)) id = 0 ↔
        α ᵥ* sectionMatrix (delMatrix M j) j = 0 := by
  have hm := (sectionRows_delMatrix_eq hM hM0 hpiv hness hr₀).symm
  let e : Fin r₀.val ≃ Fin (sectionRows (delMatrix M j) j) := (Fin.castOrderIso hm).toEquiv
  intro α
  have h1 := del_forall_vecMul_eq_zero_iff_topN hM hM0 hpiv hness hr₀ (α ∘ e)
  constructor
  · intro h
    have hL : (α ∘ e) ᵥ* delTopN M j r₀ = 0 := by
      ext col
      have hcol := congrFun h col
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply,
        Function.comp_apply] at hcol ⊢
      rw [Fintype.sum_equiv e (fun r ↦ α (e r) * delTopN M j r₀ r col)
        (fun i ↦ α i * delTopN M j r₀ (Fin.cast hm.symm i) col) fun r ↦ rfl]
      exact hcol
    have hR := h1.mp hL
    ext col
    have hcol := congrFun hR col
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply,
      Function.comp_apply] at hcol ⊢
    rw [← Fintype.sum_equiv e
      (fun r ↦ α (e r) * sectionMatrix (delMatrix M j) j (Fin.cast hm r) col)
      (fun i ↦ α i * sectionMatrix (delMatrix M j) j i col) fun r ↦ rfl]
    exact hcol
  · intro h
    have hR : (α ∘ e) ᵥ* (sectionMatrix (delMatrix M j) j).submatrix (Fin.cast hm) id = 0 := by
      ext col
      have hcol := congrFun h col
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply,
        Function.comp_apply] at hcol ⊢
      rw [Fintype.sum_equiv e
        (fun r ↦ α (e r) * sectionMatrix (delMatrix M j) j (Fin.cast hm r) col)
        (fun i ↦ α i * sectionMatrix (delMatrix M j) j i col) fun r ↦ rfl]
      exact hcol
    have hL := h1.mpr hR
    ext col
    have hcol := congrFun hL col
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply,
      Function.comp_apply] at hcol ⊢
    rw [← Fintype.sum_equiv e (fun r ↦ α (e r) * delTopN M j r₀ r col)
      (fun i ↦ α i * delTopN M j r₀ (Fin.cast hm.symm i) col) fun r ↦ rfl]
    exact hcol

/-- The lexically first basis index sets of the top section matrix of `M` (rows `< r₀`) and of
`sectionMatrix (delMatrix M j) j` agree (up to `Fin.cast`). -/
theorem lexBasisIndices_delMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) :
    lexBasisIndices (sectionMatrix (delMatrix M j) j) =
      lexBasisIndices ((delTopN M j r₀).submatrix
        (Fin.cast (sectionRows_delMatrix_eq hM hM0 hpiv hness hr₀)) id) :=
  lexBasisIndices_eq_of_forall_vecMul_eq_zero_iff
    (forall_vecMul_eq_zero_iff_delMatrix hM hM0 hpiv hness hr₀)

/-- The index sets of linearly independent rows of `delTopN M j r₀` (cast via `Fin.cast`) and
`sectionMatrix (delMatrix M j) j` coincide. -/
theorem linearIndependent_rows_delMatrix_iff {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j)
    (S : Finset (Fin (sectionRows (delMatrix M j) j))) :
    LinearIndependent F (fun u : S ↦
      ((delTopN M j r₀).submatrix
        (Fin.cast (sectionRows_delMatrix_eq hM hM0 hpiv hness hr₀)) id) u.1) ↔
      LinearIndependent F (fun u : S ↦ sectionMatrix (delMatrix M j) j u.1) :=
  linearIndependent_rows_iff_of_forall_vecMul_eq_zero_iff
    (forall_vecMul_eq_zero_iff_delMatrix hM hM0 hpiv hness hr₀) S

/-- Explicit rank-one update formula `N'_L = smMatrix b c * N_L` on the lexically first basis
submatrices under column deletion. -/
theorem lexBasisSubmatrix_delMatrix_eq {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ j) :
    let N := delTopN M j r₀
    let N' := (sectionMatrix (delMatrix M j) j).submatrix
      (Fin.cast (sectionRows_delMatrix_eq hM hM0 hpiv hness hr₀).symm) id
    let c := lexBasisCoord N (del_sectionLastRow_mem hM hM0 hpiv hness hr₀)
    let b := (vvPhi N.rank).symm c
    (lexBasisSubmatrix N').submatrix
      (Fin.cast (rank_eq_of_forall_vecMul_eq_zero_iff
        (del_forall_vecMul_eq_zero_iff_topN hM hM0 hpiv hness hr₀)).symm) id =
      smMatrix b c * lexBasisSubmatrix N := by
  intro N N' c b
  have hrel := del_forall_vecMul_eq_zero_iff_topN hM hM0 hpiv hness hr₀
  have hrank := rank_eq_of_forall_vecMul_eq_zero_iff hrel
  ext t col
  simp only [Matrix.submatrix_apply, id_eq, lexBasisSubmatrix_apply]
  have hidx := lexBasisRowIdx_eq_of_forall_vecMul_eq_zero_iff hrel (t.cast hrank.symm)
  simp only [Fin.cast_cast, Fin.cast_eq_self] at hidx
  rw [hidx]
  dsimp only [N']
  rw [del_sectionMatrix_eq_submatrix hM hM0 hpiv hness hr₀, Matrix.of_apply,
    delD_lexBasisRowIdx hM hM0 hpiv hness hr₀ t]
  have hsm := congrFun (smMatrix_mul_apply_row b c (lexBasisSubmatrix N) t) col
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsm
  have hc_eq : c ᵥ* lexBasisSubmatrix N = sectionLastRow M j :=
    vecMul_lexBasisSubmatrix_lexBasisCoord N (del_sectionLastRow_mem hM hM0 hpiv hness hr₀)
  rw [hc_eq] at hsm
  exact hsm.symm

/-- Column `j` is inessential in `delMatrix M j`. -/
theorem not_isEssential_delMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j) : ¬ IsEssential (delMatrix M j) j := by
  obtain ⟨r₀, hr₀⟩ := id hpiv
  rw [isEssential_iff_of_not_isPivotCol (not_isPivotCol_delMatrix hM hM0 hpiv hness), not_not]
  have hm := sectionRows_delMatrix_eq hM hM0 hpiv hness hr₀
  let N := delTopN M j r₀
  let N' := sectionMatrix (delMatrix M j) j
  let c := lexBasisCoord N (del_sectionLastRow_mem hM hM0 hpiv hness hr₀)
  let b := (vvPhi N.rank).symm c
  have hrel : ∀ α : Fin r₀.val → F, α ᵥ* N = 0 ↔ α ᵥ* (N'.submatrix (Fin.cast hm.symm) id) = 0 :=
    del_forall_vecMul_eq_zero_iff_topN hM hM0 hpiv hness hr₀
  have hmem_cast : ∀ {m' : ℕ} (hm' : m' = r₀.val) (N'' : Matrix (Fin m') (Fin (n - 1 - j.val)) F)
      (hrel' : ∀ α : Fin r₀.val → F, α ᵥ* N = 0 ↔ α ᵥ* (N''.submatrix (Fin.cast hm'.symm) id) = 0)
      (col : Fin m' → F) (hcol : ∀ u : Fin m', col u = delD hM hM0 hpiv hness hr₀ (u.cast hm')),
      col ∈ LinearMap.range N''.mulVecLin := by
    intro m' hm' N'' hrel' col hcol
    subst hm'
    have hrel'' : ∀ α : Fin r₀.val → F, α ᵥ* N = 0 ↔ α ᵥ* N'' = 0 := hrel'
    have hrank : N''.rank = N.rank := rank_eq_of_forall_vecMul_eq_zero_iff hrel''
    let b' : Fin N''.rank → F := b ∘ Fin.cast hrank
    have hmem := mem_range_mulVecLin_of_dotProduct_lexBasisCoord N'' b'
    have hcol_eq : col = fun u ↦
        dotProduct (lexBasisCoord N'' (Submodule.subset_span ⟨u, rfl⟩)) b' := by
      ext u
      rw [hcol u]
      dsimp only [delD]
      rw [lexBasisCoord_comp_eq_of_forall_vecMul_eq_zero_iff hrel'' u]
      exact (dotProduct_cast hrank.symm _ b).symm
    rwa [hcol_eq]
  exact hmem_cast hm N' hrel (sectionCol (delMatrix M j) j)
    (del_sectionCol_eq hM hM0 hpiv hness hr₀)

private lemma sum_fin_lt_eq_castLE {F : Type*} [AddCommMonoid F] {k m : ℕ} (hm : m ≤ k)
    (f : Fin k → F) (hzero : ∀ i : Fin k, ¬ i.val < m → f i = 0) :
    ∑ i : Fin k, f i = ∑ r : Fin m, f (r.castLE hm) := by
  classical
  have himg : (Finset.univ.filter fun i : Fin k ↦ i.val < m) =
      (Finset.univ : Finset (Fin m)).map ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hlt ↦ ⟨⟨i.val, hlt⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.val < m)]
  have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i.val < m), f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.mp hi).2
  rw [hrest, add_zero, himg, Finset.sum_map]
  rfl

/-- `rightPivots` of `M` equals `insert j (rightPivots (delMatrix M j))`. -/
theorem rightPivots_delMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j) :
    rightPivots (Submodule.span F (Set.range M)) =
      insert j (rightPivots (Submodule.span F (Set.range (delMatrix M j)))) := by
  obtain ⟨r₀, hr₀⟩ := id hpiv
  let X := Submodule.span F (Set.range M)
  let Y := Submodule.span F (Set.range (delMatrix M j))
  let N := delTopN M j r₀
  let ha := del_sectionLastRow_mem hM hM0 hpiv hness hr₀
  let c := lexBasisCoord N ha
  let b := (vvPhi N.rank).symm c
  let γ : Fin N.rank → F := c ᵥ* smInv b c
  let w₀ : Fin n → F := ∑ t : Fin N.rank, γ t • delMatrix M j
    ⟨(lexBasisRowIdx N t).val, by have := (lexBasisRowIdx N t).isLt; have := r₀.isLt; omega⟩
  have hw₀Y : w₀ ∈ Y := Submodule.sum_mem _ fun t _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let u₀ : Fin n → F := (1 + dotProduct b c) • (M r₀ - w₀)
  have hu₀X : u₀ ∈ X := Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.subset_span ⟨r₀, rfl⟩) (span_range_delMatrix_le hM hM0 hpiv hness hw₀Y))
  have hne : 1 + dotProduct b c ≠ 0 := fun h0 ↦
    dotProduct_vvPhi_symm_ne_neg_one N.rank c (eq_neg_of_add_eq_zero_right h0)
  have hw₀_j : w₀ j = (1 + dotProduct b c)⁻¹ * dotProduct b c := by
    simp only [w₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hrow_j : ∀ t : Fin N.rank, delMatrix M j ⟨(lexBasisRowIdx N t).val,
        by have := (lexBasisRowIdx N t).isLt; have := r₀.isLt; omega⟩ j = b t := by
      intro t
      have hi : (⟨(lexBasisRowIdx N t).val,
          by have := (lexBasisRowIdx N t).isLt; have := r₀.isLt; omega⟩ :
          Fin (k - 1)).val < r₀.val := (lexBasisRowIdx N t).isLt
      rw [delMatrix_apply_lt hM hM0 hpiv hness hr₀ hi j]
      have hne_r₀ : (⟨(lexBasisRowIdx N t).val,
          Nat.lt_trans (lexBasisRowIdx N t).isLt r₀.isLt⟩ : Fin k) ≠ r₀ :=
        Fin.ne_of_lt (Fin.mk_lt_mk.mpr (lexBasisRowIdx N t).isLt)
      rw [hM.eq_zero_of_ne_of_isLeadingEntry hne_r₀ hr₀, hM.eq_one hr₀, mul_one, zero_add]
      exact delD_lexBasisRowIdx hM hM0 hpiv hness hr₀ t
    simp_rw [hrow_j]
    change dotProduct γ b = (1 + dotProduct b c)⁻¹ * dotProduct b c
    dsimp only [γ]
    rw [vecMul_smInv_right (dotProduct_vvPhi_symm_ne_neg_one N.rank c), smul_dotProduct,
      smul_eq_mul, dotProduct_comm c b]
  have hw₀_gt : ∀ col > j, w₀ col = M r₀ col := by
    intro col hcol
    obtain ⟨c', rfl⟩ := (lt_iff_exists_tailCol j col).mp hcol
    have hpr₀ : matrixPivotCol hM.isRowEchelon hM0 r₀ = j :=
      (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r₀).unique hr₀
    have ha_c' : sectionLastRow M j c' = M r₀ (tailCol j c') :=
      sectionLastRow_of_isLeadingEntry hM.isRowEchelon hM0 hpr₀ c'
    rw [← ha_c']
    have hsub := lexBasisSubmatrix_delMatrix_eq hM hM0 hpiv hness hr₀
    have hw₀_eq : w₀ (tailCol j c') = (γ ᵥ* (smMatrix b c * lexBasisSubmatrix N)) c' := by
      rw [← hsub]
      simp only [w₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Matrix.submatrix_apply, id_eq, lexBasisSubmatrix_apply]
      have hrank := rank_eq_of_forall_vecMul_eq_zero_iff
        (del_forall_vecMul_eq_zero_iff_topN hM hM0 hpiv hness hr₀)
      let N' := (sectionMatrix (delMatrix M j) j).submatrix
        (Fin.cast (sectionRows_delMatrix_eq hM hM0 hpiv hness hr₀).symm) id
      have hidx := fun t : Fin N.rank ↦ lexBasisRowIdx_eq_of_forall_vecMul_eq_zero_iff
        (del_forall_vecMul_eq_zero_iff_topN hM hM0 hpiv hness hr₀) (t.cast hrank.symm)
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ht : lexBasisRowIdx N' (t.cast hrank.symm) = lexBasisRowIdx N t := by
        simpa [Fin.cast_cast, Fin.cast_eq_self] using hidx t
      rw [ht]
      rfl
    rw [hw₀_eq, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
      smInv_mul_smMatrix (dotProduct_vvPhi_symm_ne_neg_one N.rank c), Matrix.one_mul,
      vecMul_lexBasisSubmatrix_lexBasisCoord]
  have hu₀j : u₀ j = 1 := by
    simp only [u₀, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hM.eq_one hr₀, hw₀_j]
    have hmul : (1 + dotProduct b c) * (1 + dotProduct b c)⁻¹ = 1 := mul_inv_cancel₀ hne
    calc (1 + dotProduct b c) * (1 - (1 + dotProduct b c)⁻¹ * dotProduct b c)
        = (1 + dotProduct b c) -
            ((1 + dotProduct b c) * (1 + dotProduct b c)⁻¹) * dotProduct b c := by
          ring
      _ = 1 := by rw [hmul, one_mul]; ring
  have hu₀_gt : ∀ col > j, u₀ col = 0 := fun col hcol ↦ by
    simp [u₀, hw₀_gt col hcol]
  have hr₀_split : ∃ y ∈ Y, ∃ lam : F, M r₀ = y + lam • u₀ := by
    refine ⟨w₀, hw₀Y, (1 + dotProduct b c)⁻¹, ?_⟩
    ext col
    simp only [u₀, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, add_sub_cancel]
  have hsplit : ∀ v ∈ X, ∃ y ∈ Y, ∃ lam : F, v = y + lam • u₀ := by
    intro v hv
    obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
    have hrow_split : ∀ r : Fin k, ∃ y ∈ Y, ∃ lam : F, M r = y + lam • u₀ := by
      intro r
      by_cases hrr₀ : r = r₀
      · subst hrr₀; exact hr₀_split
      · obtain ⟨i, hi⟩ := delRowMap_surj r₀ hrr₀
        by_cases hil : i.val < r₀.val
        · have hmap : delRowMap r₀ i = ⟨i.val, Nat.lt_trans hil r₀.isLt⟩ :=
            delRowMap_apply_lt r₀ hil
          have hi_eq : (⟨i.val, Nat.lt_trans hil r₀.isLt⟩ : Fin k) = r := hmap ▸ hi
          obtain ⟨y₀, hy₀, lam₀, hMr₀⟩ := hr₀_split
          let d₀ := delD hM hM0 hpiv hness hr₀ ⟨i.val, hil⟩
          refine ⟨delMatrix M j i - d₀ • y₀, Y.sub_mem (Submodule.subset_span ⟨i, rfl⟩)
            (Y.smul_mem d₀ hy₀), -(d₀ * lam₀), ?_⟩
          have hrow := delMatrix_row_lt hM hM0 hpiv hness hr₀ hil
          rw [hi_eq] at hrow
          calc M r = delMatrix M j i - d₀ • M r₀ := eq_sub_of_add_eq hrow.symm
            _ = (delMatrix M j i - d₀ • y₀) + (-(d₀ * lam₀)) • u₀ := by
                rw [hMr₀, smul_add, smul_smul, neg_smul]; abel
        · refine ⟨delMatrix M j i, Submodule.subset_span ⟨i, rfl⟩, 0, ?_⟩
          have hmap : delRowMap r₀ i = ⟨i.val + 1, by have := r₀.isLt; have := i.isLt; omega⟩ :=
            delRowMap_apply_ge r₀ hil
          rw [delMatrix_row_ge hM hM0 hpiv hness hr₀ hil, ← hmap, hi, zero_smul, add_zero]
    choose fy hfy flam hrow_eq using hrow_split
    refine ⟨∑ r : Fin k, α r • fy r, Submodule.sum_mem _ fun r _ ↦ Y.smul_mem _ (hfy r),
      ∑ r : Fin k, α r * flam r, ?_⟩
    simp_rw [hrow_eq, smul_add, Finset.sum_add_distrib, Finset.sum_smul, smul_smul]
  have hvanish : ∀ y ∈ Y, (∀ col > j, y col = 0) → y j = 0 := by
    intro y hy hy_gt
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
    let hM' := isReducedRowEchelon_delMatrix hM hM0 hpiv hness
    let hM'0 := row_ne_zero_delMatrix hM hM0 hpiv hness
    let p' := matrixPivotCol hM'.isRowEchelon hM'0
    have hp' := isLeadingEntry_matrixPivotCol hM'.isRowEchelon hM'0
    have hβ_zero : ∀ i : Fin (k - 1), ¬ i.val < sectionRows (delMatrix M j) j → β i = 0 := by
      intro i hi
      have hgt : j < p' i := not_le.mp fun hle ↦
        hi ((val_lt_sectionRows_iff hM'.isRowEchelon hM'0 j i).mpr hle)
      have hval := hy_gt (p' i) hgt
      rwa [hM'.sum_smul_apply_of_isLeadingEntry hp' β i] at hval
    let β' : Fin (sectionRows (delMatrix M j) j) → F :=
      fun r ↦ β (r.castLE (sectionRows_le (delMatrix M j) j))
    have hβ'_mul : β' ᵥ* sectionMatrix (delMatrix M j) j = 0 := by
      ext c'
      have hyc := hy_gt (tailCol j c') (lt_tailCol j c')
      have hsum : (∑ i : Fin (k - 1), β i * delMatrix M j i (tailCol j c')) =
          ∑ r : Fin (sectionRows (delMatrix M j) j),
            β' r * sectionMatrix (delMatrix M j) j r c' := by
        rw [sum_fin_lt_eq_castLE (sectionRows_le (delMatrix M j) j)
          (fun i ↦ β i * delMatrix M j i (tailCol j c'))
          (fun i hi ↦ by rw [hβ_zero i hi, zero_mul])]
        rfl
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsum]
        using hyc
    have hcol_mem : sectionCol (delMatrix M j) j ∈
        LinearMap.range (sectionMatrix (delMatrix M j) j).mulVecLin :=
      (isEssential_iff_of_not_isPivotCol (not_isPivotCol_delMatrix hM hM0 hpiv hness)).not.mp
        (not_isEssential_delMatrix hM hM0 hpiv hness) |> not_not.mp
    have hdot0 : dotProduct β' (sectionCol (delMatrix M j) j) = 0 :=
      (vecMul_eq_zero_iff_forall_mem_range_mulVecLin _ β').mp hβ'_mul _ hcol_mem
    have hyj : (∑ i : Fin (k - 1), β i • delMatrix M j i) j =
        dotProduct β' (sectionCol (delMatrix M j) j) := by
      rw [Finset.sum_apply, sum_fin_lt_eq_castLE (sectionRows_le (delMatrix M j) j)
        (fun i ↦ (β i • delMatrix M j i) j)
        (fun i hi ↦ by simp [hβ_zero i hi])]
      rfl
    rw [hyj, hdot0]
  exact rightPivots_eq_insert_of_witness (span_range_delMatrix_le hM hM0 hpiv hness) j
    hu₀X hu₀j hu₀_gt hsplit hvanish

/-- Deleting an inessential pivotal column preserves `psiPath`. -/
theorem psiPath_delMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n}
    (hpiv : IsPivotCol M j) (hness : ¬ IsEssential M j) :
    psiPath (Submodule.span F (Set.range (delMatrix M j))) =
      psiPath (Submodule.span F (Set.range M)) := by
  have hL : leftPivots (Submodule.span F (Set.range M)) =
      insert j (leftPivots (Submodule.span F (Set.range (delMatrix M j)))) := by
    rw [leftPivots_delMatrix hM hM0 hpiv hness,
      Finset.insert_erase ((isPivotCol_iff_mem_leftPivots hM hM0 j).mp hpiv)]
  have hjL : j ∉ leftPivots (Submodule.span F (Set.range (delMatrix M j))) := by
    rw [leftPivots_delMatrix hM hM0 hpiv hness]
    exact Finset.notMem_erase j _
  have hR := rightPivots_delMatrix hM hM0 hpiv hness
  have hjR : j ∉ rightPivots (Submodule.span F (Set.range (delMatrix M j))) := by
    have hr := mem_rightPivots_span_iff (isReducedRowEchelon_delMatrix hM hM0 hpiv hness)
      (row_ne_zero_delMatrix hM hM0 hpiv hness) j
    rw [hr]
    have hnp := not_isPivotCol_delMatrix hM hM0 hpiv hness
    have hne := not_isEssential_delMatrix hM hM0 hpiv hness
    simp [hnp, hne]
  exact psiPath_eq_of_pivots_insert hL hjL hR hjR

/-- For `j < i`, deleting an inessential pivotal column `i` preserves `sectionRows _ j`. -/
theorem sectionRows_delMatrix_of_lt {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {i j : Fin n}
    (hpiv : IsPivotCol M i) (hness : ¬ IsEssential M i)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ i) (hlt : j < i) :
    sectionRows (delMatrix M i) j = sectionRows M j := by
  let hM' := isReducedRowEchelon_delMatrix hM hM0 hpiv hness
  let hM'0 := row_ne_zero_delMatrix hM hM0 hpiv hness
  let p := matrixPivotCol hM.isRowEchelon hM0
  have hp := isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0
  have hp_mono := strictMono_matrixPivotCol hM.isRowEchelon hM0
  have hpr₀ : p r₀ = i := (hp r₀).unique hr₀
  have hle_r₀ : sectionRows M j ≤ r₀.val :=
    sectionRows_le_of_lt_isLeadingEntry hM.isRowEchelon hM0 hr₀ hlt
  have hiff : ∀ r : Fin (k - 1),
      r.val < sectionRows (delMatrix M i) j ↔ r.val < sectionRows M j := by
    intro r
    rw [val_lt_sectionRows_iff hM'.isRowEchelon hM'0 j r,
      matrixPivotCol_delMatrix hM hM0 hpiv hness hr₀]
    dsimp only [Function.comp_apply]
    by_cases hr : r.val < r₀.val
    · have hmap : delRowMap r₀ r = ⟨r.val, Nat.lt_trans hr r₀.isLt⟩ := delRowMap_apply_lt r₀ hr
      rw [hmap]
      exact (val_lt_sectionRows_iff hM.isRowEchelon hM0 j ⟨r.val, Nat.lt_trans hr r₀.isLt⟩).symm
    · have hmap : delRowMap r₀ r = ⟨r.val + 1, by have := r₀.isLt; have := r.isLt; omega⟩ :=
        delRowMap_apply_ge r₀ hr
      have hgt : j < p (delRowMap r₀ r) := by
        refine hlt.trans (hpr₀ ▸ hp_mono ?_)
        rw [hmap]
        exact Fin.mk_lt_mk.mpr (by omega)
      exact iff_of_false (not_le.mpr hgt) (by omega)
  by_contra hne
  have hle1 := sectionRows_le (delMatrix M i) j
  rcases lt_or_gt_of_ne hne with hlt0 | hgt0
  · exact absurd ((hiff ⟨sectionRows (delMatrix M i) j, by omega⟩).mpr hlt0) (lt_irrefl _)
  · exact absurd ((hiff ⟨sectionRows M j, by have := r₀.isLt; omega⟩).mp hgt0) (lt_irrefl _)

/-- For `j < i`, deleting an inessential pivotal column `i` preserves `sectionCol _ j` up to
`Fin.cast`. -/
theorem sectionCol_delMatrix_of_lt {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {i j : Fin n}
    (hpiv : IsPivotCol M i) (hness : ¬ IsEssential M i)
    {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ i) (hlt : j < i)
    (u : Fin (sectionRows (delMatrix M i) j)) :
    sectionCol (delMatrix M i) j u =
      sectionCol M j (u.cast (sectionRows_delMatrix_of_lt hM hM0 hpiv hness hr₀ hlt)) := by
  have hm := sectionRows_delMatrix_of_lt hM hM0 hpiv hness hr₀ hlt
  have hle := sectionRows_le_of_lt_isLeadingEntry hM.isRowEchelon hM0 hr₀ hlt
  have hu_lt : (u.castLE (sectionRows_le (delMatrix M i) j)).val < r₀.val :=
    Nat.lt_of_lt_of_le (hm ▸ u.isLt) hle
  rw [sectionCol_apply, delMatrix_apply_lt hM hM0 hpiv hness hr₀ hu_lt j, hr₀.1 j hlt,
    mul_zero, add_zero]
  rfl

end DelTheorems

end Deletion

end Papers.arxiv_2407_06559

