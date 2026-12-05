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

public import Papers.arxiv_2407_06559.SymmetricBooleanDecomp

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Algorithm Trace (Examples 3.3, 3.6, and 3.14)

Formalization of worked examples and boundary criteria from Section 3 of Jonathan D. Farley and
Murali K. Srinivasan, *"Subspaces, subsets, and Motzkin paths"* (`arXiv:2407.06559`), over an
arbitrary field `F` per the Section 3 remark:

- **Example 3.3(i)–(ii)** (first and last column essentiality criteria):
  `not_isEssential_zero_of_not_isPivotCol`, `not_isEssential_zero_iff_row_eq_single`,
  `not_isEssential_last_of_isPivotCol`, `not_isEssential_last_iff_col_eq_zero`.
- **Example 3.6** (`UUDHUDHD` path characterization): `uudhudhdPath`,
  `psiPath_eq_uudhudhdPath_iff`, `psiPath_primaryEx`.
- **Example 3.14** (`\label{pexx}`, Boolean cube and SCD algorithm trace):
  `setCols_primaryEx`, `insMatrix_primaryEx_*`, `finrank_insSet_primaryEx_*`,
  `rrefOfSubspace_insSet_primaryEx_*`, `covBy_primaryEx_insSet_*`, `insSet_primaryEx_le_iff`,
  `insSet_primaryEx_three_ne_six`, `scdCoverStep_primaryEx`,
  `scdCoverStep_insSet_primaryEx_three`, `scdCoverStep_insSet_primaryEx_three_six`,
  `scdCoverStep_insSet_primaryEx_six`.

## Source correspondence (`bp.tex`, Section 3 & Remark)

- Lines 1030–1034 (Example 3.3(i)–(ii)), lines 1187–1218 (`\label{pex}`, Example 3.6),
  lines 1582–1611 (`\label{pexx}`, Example 3.14), lines 1652–1654 (SCD algorithm trace),
  lines 1656–1669 (Arbitrary-Field Remark).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_06559

open scoped Finset Matrix

/-! ### Explicit Inserted Matrices Over an Arbitrary Field -/

section Matrices

/-- Parametric `4 × 8` RREF matrix from inserting column `6` (1-indexed `7`) into
`primaryExMatrix a d e f b c` over an arbitrary field `F`. -/
noncomputable def primaryExIns6Matrix {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) :
    Matrix (Fin 4) (Fin 8) F :=
  !![1, 0, (a : F), 0, 0, 0, 0, 0;
     0, 1, b, c, 0, (d : F), 0, (e : F) / (1 + (e : F) * vvMu (-1) (e : F));
     0, 0, 0, 0, 1, 0, 0, (f : F) / (1 + (e : F) * vvMu (-1) (e : F));
     0, 0, 0, 0, 0, 0, 1, (e : F) * vvMu (-1) (e : F) / (1 + (e : F) * vvMu (-1) (e : F))]
/-- Definitional equation for `primaryExIns6Matrix`. -/
theorem primaryExIns6Matrix_def {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) :
    primaryExIns6Matrix a d e f b c = !![1, 0, (a : F), 0, 0, 0, 0, 0;
      0, 1, b, c, 0, (d : F), 0, (e : F) / (1 + (e : F) * vvMu (-1) (e : F));
      0, 0, 0, 0, 1, 0, 0, (f : F) / (1 + (e : F) * vvMu (-1) (e : F));
      0, 0, 0, 0, 0, 0, 1, (e : F) * vvMu (-1) (e : F) /
        (1 + (e : F) * vvMu (-1) (e : F))] := by unfold primaryExIns6Matrix; rfl

/-- Parametric `4 × 8` RREF matrix from inserting column `3` (1-indexed `4`) into
`primaryExMatrix a d e f b c` over an arbitrary field `F`. -/
noncomputable def primaryExIns3Matrix {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) :
    Matrix (Fin 4) (Fin 8) F :=
  !![1, 0, (a : F), 0, 0, 0, 0, 0;
     0, 1, b, 0, 0, (d : F) / (1 + c * vvMu (-1) c),
       (e : F) / (1 + c * vvMu (-1) c), (e : F) / (1 + c * vvMu (-1) c);
     0, 0, 0, 1, 0, vvMu (-1) c * (d : F) / (1 + c * vvMu (-1) c),
       vvMu (-1) c * (e : F) / (1 + c * vvMu (-1) c),
       vvMu (-1) c * (e : F) / (1 + c * vvMu (-1) c);
     0, 0, 0, 0, 1, 0, (f : F), (f : F)]
/-- Definitional equation for `primaryExIns3Matrix`. -/
theorem primaryExIns3Matrix_def {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) :
    primaryExIns3Matrix a d e f b c = !![1, 0, (a : F), 0, 0, 0, 0, 0;
      0, 1, b, 0, 0, (d : F) / (1 + c * vvMu (-1) c),
        (e : F) / (1 + c * vvMu (-1) c), (e : F) / (1 + c * vvMu (-1) c);
      0, 0, 0, 1, 0, vvMu (-1) c * (d : F) / (1 + c * vvMu (-1) c),
        vvMu (-1) c * (e : F) / (1 + c * vvMu (-1) c),
        vvMu (-1) c * (e : F) / (1 + c * vvMu (-1) c);
      0, 0, 0, 0, 1, 0, (f : F), (f : F)] := by unfold primaryExIns3Matrix; rfl

/-- Parametric `5 × 8` RREF matrix from inserting columns `{3, 6}` (1-indexed `{4, 7}`) into
`primaryExMatrix a d e f b c` over an arbitrary field `F`. -/
noncomputable def primaryExIns36Matrix {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) :
    Matrix (Fin 5) (Fin 8) F :=
  !![1, 0, (a : F), 0, 0, 0, 0, 0;
     0, 1, b, 0, 0, (d : F) / (1 + c * vvMu (-1) c), 0,
       (e : F) / ((1 + (e : F) * vvMu (-1) (e : F)) * (1 + c * vvMu (-1) c));
     0, 0, 0, 1, 0, vvMu (-1) c * (d : F) / (1 + c * vvMu (-1) c), 0,
       vvMu (-1) c * (e : F) / ((1 + (e : F) * vvMu (-1) (e : F)) * (1 + c * vvMu (-1) c));
     0, 0, 0, 0, 1, 0, 0, (f : F) / (1 + (e : F) * vvMu (-1) (e : F));
     0, 0, 0, 0, 0, 0, 1, (e : F) * vvMu (-1) (e : F) / (1 + (e : F) * vvMu (-1) (e : F))]
/-- Definitional equation for `primaryExIns36Matrix`. -/
theorem primaryExIns36Matrix_def {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) :
    primaryExIns36Matrix a d e f b c = !![1, 0, (a : F), 0, 0, 0, 0, 0;
      0, 1, b, 0, 0, (d : F) / (1 + c * vvMu (-1) c), 0,
        (e : F) / ((1 + (e : F) * vvMu (-1) (e : F)) * (1 + c * vvMu (-1) c));
      0, 0, 0, 1, 0, vvMu (-1) c * (d : F) / (1 + c * vvMu (-1) c), 0,
        vvMu (-1) c * (e : F) / ((1 + (e : F) * vvMu (-1) (e : F)) * (1 + c * vvMu (-1) c));
      0, 0, 0, 0, 1, 0, 0, (f : F) / (1 + (e : F) * vvMu (-1) (e : F));
      0, 0, 0, 0, 0, 0, 1, (e : F) * vvMu (-1) (e : F) /
        (1 + (e : F) * vvMu (-1) (e : F))] := by unfold primaryExIns36Matrix; rfl

end Matrices

/-! ### Helper Lemmas -/

section Helpers

private theorem primaryExMatrix_eq {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) :
    primaryExMatrix a d e f b c = !![1, 0, (a : F), 0, 0, 0, 0, 0;
      0, 1, b, c, 0, (d : F), (e : F), (e : F); 0, 0, 0, 0, 1, 0, (f : F), (f : F)] := rfl

private theorem one_add_mul_vvMu_ne_zero {F : Type*} [Field F] (x : F) :
    1 + x * vvMu (-1) x ≠ 0 :=
  fun h ↦ mul_vvMu_ne (neg_ne_zero.mpr one_ne_zero) x (eq_neg_of_add_eq_zero_right h)

private theorem insA_of_lexBasis_singleton {F : Type*} [Field F] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) F) (j : Fin n) {r₁ : Fin (sectionRows A j)}
    (hidx : lexBasisIndices (sectionMatrix A j) = {r₁}) (i₁ : Fin k)
    (hi₁ : r₁.castLE (sectionRows_le A j) = i₁) (c' : Fin (n - 1 - j.val)) :
    insA A j c' =
      (vvMu (-1) (A i₁ j) / (1 + A i₁ j * vvMu (-1) (A i₁ j))) * A i₁ (tailCol j c') := by
  have hrank : (sectionMatrix A j).rank = 1 := by
    rw [← card_lexBasisIndices_eq_rank, hidx, Finset.card_singleton]
  have hrow0 : ∀ p, lexBasisRowIdx (sectionMatrix A j) ⟨0, p⟩ = r₁ := fun p ↦
    Finset.mem_singleton.mp (hidx ▸ lexBasisRowIdx_mem (sectionMatrix A j) ⟨0, p⟩)
  have h1 : ∀ (s : ℕ) (hs : s = 1) (b : Fin s → F) (L : Matrix (Fin s) (Fin (n - 1 - j.val)) F),
      ((vvPhi s b ᵥ* smInv b (vvPhi s b)) ᵥ* L) c' =
        (vvMu (-1) (b ⟨0, by omega⟩) / (1 + b ⟨0, by omega⟩ * vvMu (-1) (b ⟨0, by omega⟩))) *
          L ⟨0, by omega⟩ c' := by
    rintro _ rfl b L
    rw [vecMul_smInv_right (dotProduct_vvPhi_ne_neg_one 1 b), Matrix.smul_vecMul, Pi.smul_apply,
      smul_eq_mul]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, vvPhi_one_apply_zero, div_eq_mul_inv,
      show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl]; ring
  rw [insA_def, h1 _ hrank (insB A j) (lexBasisSubmatrix (sectionMatrix A j)),
    insB_apply, lexBasisSubmatrix_apply, hrow0, sectionCol_apply, sectionMatrix_apply, hi₁]

private theorem insMatrix_submatrix_cast {F : Type*} [Field F] {k₁ k₂ n : ℕ} (hk : k₁ = k₂)
    (A : Matrix (Fin k₂) (Fin n) F) (j : Fin n) :
    insMatrix (A.submatrix (Fin.cast hk) id) j =
      (insMatrix A j).submatrix (Fin.cast (congrArg (· + 1) hk)) id := by
  subst hk; ext i c; rfl

private theorem insMatrix_row_lt_eq {F : Type*} [Field F] {k n : ℕ}
    {A : Matrix (Fin k) (Fin n) F} (hA : A.IsReducedRowEchelon) (hA0 : ∀ i, A i ≠ 0)
    {j : Fin n} (hnpiv : ¬ IsPivotCol A j) (hness : ¬ IsEssential A j) {i : Fin (k + 1)}
    {r : Fin k} (hir : i.val = r.val) (hlt : i.val < sectionRows A j) (col : Fin n) :
    insMatrix A j i col = A r col - A r j * insNewRow A j col := by
  rw [insMatrix_apply_lt hA hA0 hnpiv hness hlt col, sectionCol_apply,
    show (⟨i.val, Nat.lt_of_lt_of_le hlt (sectionRows_le A j)⟩ : Fin k) = r from Fin.ext hir,
    show (⟨i.val, hlt⟩ : Fin (sectionRows A j)).castLE (sectionRows_le A j) = r from Fin.ext hir]

private theorem insMatrix_row_gt_eq {F : Type*} [Field F] {k n : ℕ}
    {A : Matrix (Fin k) (Fin n) F} (hA : A.IsReducedRowEchelon) (hA0 : ∀ i, A i ≠ 0)
    {j : Fin n} (hnpiv : ¬ IsPivotCol A j) (hness : ¬ IsEssential A j) {i : Fin (k + 1)}
    {r : Fin k} (hir : i.val = r.val + 1) (hgt : sectionRows A j < i.val) (col : Fin n) :
    insMatrix A j i col = A r col := by
  rw [insMatrix_apply_gt hA hA0 hnpiv hness hgt col,
    show (⟨i.val - 1, by omega⟩ : Fin k) = r from Fin.ext (by change i.val - 1 = r.val; omega)]

private theorem covBy_of_le_of_finrank_eq_succ {F : Type*} [Field F] {n : ℕ}
    {X Y : Submodule F (Fin n → F)} (hXY : X ≤ Y)
    (hrank : Module.finrank F Y = Module.finrank F X + 1) : X ⋖ Y := by
  refine ⟨lt_of_le_of_ne hXY fun h ↦ by subst h; omega, fun Z hXZ hZY ↦ ?_⟩
  have := Submodule.finrank_lt_finrank_of_lt hXZ
  have := Submodule.finrank_lt_finrank_of_lt hZY; omega

private theorem lexBasisIndices_eq_singleton_one {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) (hm : 1 < m) (k : Fin c)
    (h0 : N ⟨0, Nat.zero_lt_of_lt hm⟩ = 0) (h1 : N ⟨1, hm⟩ k ≠ 0)
    (hgt : ∀ r : Fin m, 1 < r.val → ∃ α : F, N r = α • N ⟨1, hm⟩) :
    lexBasisIndices N = {⟨1, hm⟩} := by
  ext r; rw [mem_lexBasisIndices_iff, Finset.mem_singleton, Fin.ext_iff]
  change (N r ∉ Submodule.span F {N u | u < r}) ↔ r.val = 1
  rcases Nat.lt_trichotomy r.val 1 with hr0 | hr1 | hrgt
  · exact iff_of_false (not_not.mpr ((show r = ⟨0, Nat.zero_lt_of_lt hm⟩ from
      Fin.ext (by change r.val = 0; omega)) ▸ h0 ▸ Submodule.zero_mem _)) (by omega)
  · refine iff_of_true (fun hspan ↦ h1 ?_) hr1
    have hbot : Submodule.span F {N u | u < r} ≤ ⊥ := Submodule.span_le.mpr fun x ⟨u, hu, hx⟩ ↦
      hx ▸ (show u = ⟨0, Nat.zero_lt_of_lt hm⟩ from
        Fin.ext (by change u.val = 0; have : u.val < r.val := hu; omega)) ▸ h0
    rw [← show r = ⟨1, hm⟩ from Fin.ext hr1, (Submodule.mem_bot F).mp (hbot hspan)]; rfl
  · obtain ⟨α, hrow⟩ := hgt r hrgt
    exact iff_of_false (not_not.mpr
      (hrow ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, hm⟩, hrgt, rfl⟩))) (by omega)

private theorem insNewRow_six_eq {F : Type*} [Field F] {k : ℕ}
    (A : Matrix (Fin k) (Fin 8) F) {v0 : F} (hA : insA A 6 ⟨0, by decide⟩ = v0) :
    insNewRow A 6 = ![0, 0, 0, 0, 0, 0, 1, v0] := by
  ext col; rcases lt_trichotomy col 6 with hlt | rfl | hgt
  · rw [insNewRow_apply_lt A hlt]; fin_cases col <;> first | exact absurd hlt (by decide) | rfl
  · exact insNewRow_apply_eq A 6
  · obtain ⟨c', hc'⟩ := (lt_iff_exists_tailCol 6 col).mp hgt
    rw [← hc', insNewRow_apply_tailCol, show c' = ⟨0, by decide⟩ from Fin.ext (by omega), hA]; rfl

private theorem insNewRow_three_eq {F : Type*} [Field F] {k : ℕ}
    (A : Matrix (Fin k) (Fin 8) F) {v0 v1 v2 v3 : F}
    (hA : ∀ c' : Fin 4, insA A 3 (c'.cast (by decide)) = ![v0, v1, v2, v3] c') :
    insNewRow A 3 = ![0, 0, 0, 1, v0, v1, v2, v3] := by
  ext col; rcases lt_trichotomy col 3 with hlt | rfl | hgt
  · rw [insNewRow_apply_lt A hlt]; fin_cases col <;> first | exact absurd hlt (by decide) | rfl
  · exact insNewRow_apply_eq A 3
  · obtain ⟨c', hc'⟩ := (lt_iff_exists_tailCol 3 col).mp hgt
    rw [← hc', insNewRow_apply_tailCol, show c' = (c'.cast (by decide) : Fin 4).cast (by decide)
      from Fin.ext rfl, hA]; fin_cases c' <;> rfl

private theorem rrefOfSubspace_eq_of_eq_insSubspace {F : Type*} [Field F] {k n : ℕ}
    {X Y : Submodule F (Fin n → F)} {j : Fin n} (hY : Y = insSubspace X j)
    (hj : j ∈ setCols X \ subsetCols X) {M : Matrix (Fin k) (Fin n) F}
    {hk : Module.finrank F X = k} (hM : rrefOfSubspace X = M.submatrix (Fin.cast hk) id)
    {A : Matrix (Fin (k + 1)) (Fin n) F} (hins : insMatrix M j = A)
    (hrank : Module.finrank F Y = k + 1) :
    rrefOfSubspace Y = A.submatrix (Fin.cast hrank) id := by
  subst hY; rw [rrefOfSubspace_insSubspace hj, hM, insMatrix_submatrix_cast hk, hins]; ext i c; rfl

private theorem subset_three_six_cases {I : Finset (Fin 8)} (hI : I ⊆ {3, 6}) :
    I = ∅ ∨ I = {3} ∨ I = {6} ∨ I = {3, 6} := by
  by_cases h3 : (3 : Fin 8) ∈ I <;> by_cases h6 : (6 : Fin 8) ∈ I
  on_goal 1 => right; right; right
  on_goal 2 => right; left
  on_goal 3 => right; right; left
  on_goal 4 => left
  all_goals ext x; have := @hI x; fin_cases x <;> simp_all

end Helpers

/-! ### Base Subspace Properties and Verbatim Insertion Matrices -/

section Example314

variable {F : Type*} [Field F] (a d e f : Fˣ) (b c : F)

/-- The base subspace spanned by `primaryExMatrix a d e f b c` has dimension `3`. -/
theorem finrank_primaryEx :
    Module.finrank F (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) = 3 :=
  (isReducedRowEchelon_primaryExMatrix a d e f b c).finrank_span_range
    (row_ne_zero_primaryExMatrix a d e f b c)

/-- The level-step column set of `primaryExMatrix a d e f b c` is `{3, 6}` (1-indexed `{4, 7}`). -/
theorem setCols_primaryEx :
    setCols (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) = {3, 6} := by
  rw [setCols_eq_compl_symmDiff, leftPivots_primaryEx, rightPivots_primaryEx]
  ext j; fin_cases j <;> decide

/-- The pivotal level-column set of `primaryExMatrix a d e f b c` is empty. -/
theorem subsetCols_primaryEx :
    subsetCols (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) = ∅ := by
  rw [subsetCols_eq_inter, leftPivots_primaryEx, rightPivots_primaryEx]; decide

/-- The row space of `primaryExMatrix a d e f b c` is primary. -/
theorem isPrimary_primaryEx :
    IsPrimary (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) := by
  rw [isPrimary_iff_subsetCols_empty]; exact subsetCols_primaryEx a d e f b c

private theorem not_isPivotCol_primaryEx {j : Fin 8} (hj : j ∉ ({0, 1, 4} : Finset (Fin 8))) :
    ¬ IsPivotCol (primaryExMatrix a d e f b c) j := by
  rw [isPivotCol_iff_mem_leftPivots (isReducedRowEchelon_primaryExMatrix a d e f b c)
    (row_ne_zero_primaryExMatrix a d e f b c) j, leftPivots_primaryEx]; exact hj

private theorem not_isEssential_primaryEx {j : Fin 8}
    (hj : j ∉ ({0, 1, 2, 4, 5, 7} : Finset (Fin 8))) :
    ¬ IsEssential (primaryExMatrix a d e f b c) j := by
  rw [isEssential_primaryExMatrix_iff]; exact hj

private theorem sectionRows_primaryEx_six : sectionRows (primaryExMatrix a d e f b c) 6 = 3 := by
  rw [sectionRows_eq_card_le (isReducedRowEchelon_primaryExMatrix a d e f b c).isRowEchelon
    (row_ne_zero_primaryExMatrix a d e f b c), matrixPivotCol_primaryExMatrix]; decide

private theorem sectionRows_primaryEx_three : sectionRows (primaryExMatrix a d e f b c) 3 = 2 := by
  rw [sectionRows_eq_card_le (isReducedRowEchelon_primaryExMatrix a d e f b c).isRowEchelon
    (row_ne_zero_primaryExMatrix a d e f b c), matrixPivotCol_primaryExMatrix]; decide

private theorem lexBasisIndices_section_primaryEx_six :
    lexBasisIndices (sectionMatrix (primaryExMatrix a d e f b c) 6) =
      {⟨1, by rw [sectionRows_primaryEx_six]; decide⟩} := by
  have hm := sectionRows_primaryEx_six a d e f b c
  refine lexBasisIndices_eq_singleton_one _ (by rw [hm]; decide) ⟨0, by decide⟩ ?_ ?_ fun r hr ↦ ?_
  · ext col; fin_cases col; rw [sectionMatrix_apply, show (⟨0, _⟩ : Fin (sectionRows _ 6)).castLE
      (sectionRows_le _ 6) = (0 : Fin 3) from rfl, primaryExMatrix_eq]; simp [tailCol_def]
  · rw [sectionMatrix_apply, show (⟨1, _⟩ : Fin (sectionRows _ 6)).castLE (sectionRows_le _ 6) =
      (1 : Fin 3) from rfl, primaryExMatrix_eq]; simp [tailCol_def, e.ne_zero]
  · have hr2 : r.val = 2 := by have := Nat.lt_of_lt_of_eq r.isLt hm; omega
    refine ⟨(f : F) * (e⁻¹ : F), ?_⟩; ext col; fin_cases col
    simp only [Pi.smul_apply, smul_eq_mul, sectionMatrix_apply, show r.castLE (sectionRows_le _ 6)
      = (2 : Fin 3) from Fin.ext hr2, show (⟨1, _⟩ : Fin (sectionRows _ 6)).castLE
      (sectionRows_le _ 6) = (1 : Fin 3) from rfl]
    rw [primaryExMatrix_eq]; simp [tailCol_def]

/-- Inserting column `6` (1-indexed `7`) into `primaryExMatrix a d e f b c` yields
`primaryExIns6Matrix a d e f b c`. -/
theorem insMatrix_primaryEx_six :
    insMatrix (primaryExMatrix a d e f b c) 6 = primaryExIns6Matrix a d e f b c := by
  have hM := isReducedRowEchelon_primaryExMatrix a d e f b c
  have hM0 := row_ne_zero_primaryExMatrix a d e f b c
  have hnpiv := not_isPivotCol_primaryEx a d e f b c (by decide : (6 : Fin 8) ∉ _)
  have hness := not_isEssential_primaryEx a d e f b c (by decide : (6 : Fin 8) ∉ _)
  have hm := sectionRows_primaryEx_six a d e f b c; have hneE := one_add_mul_vvMu_ne_zero (e : F)
  have hnew : insNewRow (primaryExMatrix a d e f b c) 6 = ![0, 0, 0, 0, 0, 0, 1,
      (e : F) * vvMu (-1) (e : F) / (1 + (e : F) * vvMu (-1) (e : F))] := by
    refine insNewRow_six_eq _ ?_
    rw [insA_of_lexBasis_singleton _ 6 (lexBasisIndices_section_primaryEx_six a d e f b c) 1 rfl,
      primaryExMatrix_eq]; simp [tailCol_def]; ring
  ext i col; fin_cases i <;> dsimp only
  · rw [insMatrix_row_lt_eq hM hM0 hnpiv hness (r := 0) rfl (by rw [hm]; decide) col,
      primaryExMatrix_eq, primaryExIns6Matrix_def]; fin_cases col <;> simp
  · rw [insMatrix_row_lt_eq hM hM0 hnpiv hness (r := 1) rfl (by rw [hm]; decide) col, hnew,
      primaryExMatrix_eq, primaryExIns6Matrix_def]
    fin_cases col <;> first | (simp; done) | (simp only [Fin.isValue, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp; ring)
  · rw [insMatrix_row_lt_eq hM hM0 hnpiv hness (r := 2) rfl (by rw [hm]; decide) col, hnew,
      primaryExMatrix_eq, primaryExIns6Matrix_def]
    fin_cases col <;> first | (simp; done) | (simp only [Fin.isValue, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp; ring)
  · rw [insMatrix_apply_eq hM hM0 hnpiv hness hm.symm col, hnew, primaryExIns6Matrix_def]
    fin_cases col <;> rfl

private theorem lexBasisIndices_section_primaryEx_three :
    lexBasisIndices (sectionMatrix (primaryExMatrix a d e f b c) 3) =
      {⟨1, by rw [sectionRows_primaryEx_three]; decide⟩} := by
  have hm := sectionRows_primaryEx_three a d e f b c
  refine lexBasisIndices_eq_singleton_one _ (by rw [hm]; decide) ⟨1, by decide⟩ ?_ ?_
    fun r _ ↦ by have := Nat.lt_of_lt_of_eq r.isLt hm; omega
  · ext col; rw [sectionMatrix_apply, show (⟨0, _⟩ : Fin (sectionRows _ 3)).castLE
      (sectionRows_le _ 3) = (0 : Fin 3) from rfl, primaryExMatrix_eq]
    fin_cases col <;> simp [tailCol_def]
  · rw [sectionMatrix_apply, show (⟨1, _⟩ : Fin (sectionRows _ 3)).castLE (sectionRows_le _ 3) =
      (1 : Fin 3) from rfl, primaryExMatrix_eq]; simp [tailCol_def, d.ne_zero]

private theorem tailCol_three (c' : Fin 4) :
    tailCol 3 (c'.cast (by decide)) = (![4, 5, 6, 7] : Fin 4 → Fin 8) c' := by
  fin_cases c' <;> simp [tailCol_def]

/-- Inserting column `3` (1-indexed `4`) into `primaryExMatrix a d e f b c` yields
`primaryExIns3Matrix a d e f b c`. -/
theorem insMatrix_primaryEx_three :
    insMatrix (primaryExMatrix a d e f b c) 3 = primaryExIns3Matrix a d e f b c := by
  have hM := isReducedRowEchelon_primaryExMatrix a d e f b c
  have hM0 := row_ne_zero_primaryExMatrix a d e f b c
  have hnpiv := not_isPivotCol_primaryEx a d e f b c (by decide : (3 : Fin 8) ∉ _)
  have hness := not_isEssential_primaryEx a d e f b c (by decide : (3 : Fin 8) ∉ _)
  have hm := sectionRows_primaryEx_three a d e f b c; have hneC := one_add_mul_vvMu_ne_zero c
  have hnew : insNewRow (primaryExMatrix a d e f b c) 3 =
      ![0, 0, 0, 1, 0, vvMu (-1) c * (d : F) / (1 + c * vvMu (-1) c),
        vvMu (-1) c * (e : F) / (1 + c * vvMu (-1) c),
        vvMu (-1) c * (e : F) / (1 + c * vvMu (-1) c)] := by
    refine insNewRow_three_eq _ fun c' ↦ ?_
    rw [insA_of_lexBasis_singleton _ 3 (lexBasisIndices_section_primaryEx_three a d e f b c) 1 rfl,
      tailCol_three, primaryExMatrix_eq]
    fin_cases c' <;> (first
      | (simp; done)
      | simp only [Fin.isValue, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero]; ring)
  ext i col; fin_cases i <;> dsimp only
  · rw [insMatrix_row_lt_eq hM hM0 hnpiv hness (r := 0) rfl (by rw [hm]; decide) col,
      primaryExMatrix_eq, primaryExIns3Matrix_def]; fin_cases col <;> simp
  · rw [insMatrix_row_lt_eq hM hM0 hnpiv hness (r := 1) rfl (by rw [hm]; decide) col, hnew,
      primaryExMatrix_eq, primaryExIns3Matrix_def]
    fin_cases col <;> first | (simp; done) | (simp only [Fin.isValue, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp; ring)
  · rw [insMatrix_apply_eq hM hM0 hnpiv hness hm.symm col, hnew, primaryExIns3Matrix_def]
    fin_cases col <;> rfl
  · rw [insMatrix_row_gt_eq hM hM0 hnpiv hness (r := 2) rfl (by rw [hm]; decide) col,
      primaryExMatrix_eq, primaryExIns3Matrix_def]; fin_cases col <;> rfl

/-- Iterated insertion of `{3, 6}` (1-indexed `{4, 7}`) into `primaryExMatrix a d e f b c` yields
`primaryExIns36Matrix a d e f b c`. -/
theorem insMatrix_primaryEx_three_six :
    insMatrix (insMatrix (primaryExMatrix a d e f b c) 6) 3 =
      primaryExIns36Matrix a d e f b c := by
  let M7 := insMatrix (primaryExMatrix a d e f b c) 6
  have hM := isReducedRowEchelon_primaryExMatrix a d e f b c
  have hM0 := row_ne_zero_primaryExMatrix a d e f b c
  have hnpiv6 := not_isPivotCol_primaryEx a d e f b c (by decide : (6 : Fin 8) ∉ _)
  have hness6 := not_isEssential_primaryEx a d e f b c (by decide : (6 : Fin 8) ∉ _)
  have hM7 := isReducedRowEchelon_insMatrix hM hM0 hnpiv6 hness6
  have hM7_0 := row_ne_zero_insMatrix hM hM0 hnpiv6 hness6
  have hnpiv3 : ¬ IsPivotCol M7 3 := by
    rw [isPivotCol_iff_mem_leftPivots hM7 hM7_0 3,
      leftPivots_insMatrix hM hM0 hnpiv6 hness6, leftPivots_primaryEx]; decide
  have hness3 : ¬ IsEssential M7 3 := by
    have hstep := congrArg (fun ω ↦ ω.step 3) (psiPath_insMatrix hM hM0 hnpiv6 hness6)
    rw [psiPath_step, psiPath_step, psiStep_primaryEx] at hstep
    change psiStep (Submodule.span F (Set.range M7)) 3 = .level at hstep
    rwa [psiStep_eq_level_iff_not_isEssential, isEssential_rrefOfSubspace_iff hM7 hM7_0] at hstep
  have hm_lt := sectionRows_insMatrix_of_lt hM hM0 hnpiv6 hness6 (by decide : (3 : Fin 8) < 6)
  have hm3 : sectionRows M7 3 = 2 := hm_lt.trans (sectionRows_primaryEx_three a d e f b c)
  have hidx3 : lexBasisIndices (sectionMatrix M7 3) = {⟨1, by rw [hm3]; decide⟩} := by
    have hmap := lexBasisIndices_sectionMatrix_insMatrix_of_lt hM hM0 hnpiv6 hness6
      (by decide : (3 : Fin 8) < 6)
    rw [lexBasisIndices_section_primaryEx_three a d e f b c] at hmap
    ext r; have := congrArg (r.cast hm_lt ∈ ·) hmap; simpa [Fin.ext_iff] using this
  have hM7_eq := insMatrix_primaryEx_six a d e f b c
  have hneE := one_add_mul_vvMu_ne_zero (e : F); have hneC := one_add_mul_vvMu_ne_zero c
  have hnew : insNewRow M7 3 = ![0, 0, 0, 1, 0, vvMu (-1) c * (d : F) / (1 + c * vvMu (-1) c), 0,
      vvMu (-1) c * (e : F) / ((1 + (e : F) * vvMu (-1) (e : F)) * (1 + c * vvMu (-1) c))] := by
    refine insNewRow_three_eq _ fun c' ↦ ?_
    rw [insA_of_lexBasis_singleton _ 3 hidx3 1 rfl]; dsimp only [M7]
    rw [hM7_eq, tailCol_three, primaryExIns6Matrix_def]
    fin_cases c' <;> (first
      | (simp; done)
      | simp only [Fin.isValue, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp)
  ext i col; fin_cases i <;> dsimp only
  · rw [insMatrix_row_lt_eq hM7 hM7_0 hnpiv3 hness3 (r := 0) rfl (by rw [hm3]; decide) col,
      hM7_eq, primaryExIns6Matrix_def, primaryExIns36Matrix_def]; fin_cases col <;> simp
  · rw [insMatrix_row_lt_eq hM7 hM7_0 hnpiv3 hness3 (r := 1) rfl (by rw [hm3]; decide) col, hnew,
      hM7_eq, primaryExIns6Matrix_def, primaryExIns36Matrix_def]
    fin_cases col <;> first | (simp; done) | (simp only [Fin.isValue, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp; ring)
  · rw [insMatrix_apply_eq hM7 hM7_0 hnpiv3 hness3 hm3.symm col, hnew, primaryExIns36Matrix_def]
    fin_cases col <;> rfl
  · rw [insMatrix_row_gt_eq hM7 hM7_0 hnpiv3 hness3 (r := 2) rfl (by rw [hm3]; decide) col,
      hM7_eq, primaryExIns6Matrix_def, primaryExIns36Matrix_def]; fin_cases col <;> rfl
  · rw [insMatrix_row_gt_eq hM7 hM7_0 hnpiv3 hness3 (r := 3) rfl (by rw [hm3]; decide) col,
      hM7_eq, primaryExIns6Matrix_def, primaryExIns36Matrix_def]; fin_cases col <;> rfl

end Example314

/-! ### Subspace Identifications, Canonical RREFs, and Boolean Cube Covers -/

section BooleanCube

variable {F : Type*} [Field F] (a d e f : Fˣ) (b c : F)

private theorem sub_setCols_primaryEx {I : Finset (Fin 8)} (hI : I ⊆ {3, 6}) :
    I ⊆ setCols (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) \
      subsetCols (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) := by
  rwa [setCols_primaryEx, subsetCols_primaryEx, Finset.sdiff_empty]

private theorem insSet_primaryEx_three_six_eq_insSubspace :
    insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3, 6} =
      insSubspace (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {6}) 3 :=
  insSet_insert_min _ fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; decide

private theorem mem_setCols_sdiff_three_of_six :
    (3 : Fin 8) ∈
      setCols (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {6}) \
        subsetCols (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {6}) := by
  have h6 := sub_setCols_primaryEx a d e f b c (by decide : ({6} : Finset (Fin 8)) ⊆ {3, 6})
  rw [setCols_insSet h6, subsetCols_insSet h6, setCols_primaryEx, subsetCols_primaryEx]; decide

/-- Inserting column `6` into `span (range (primaryExMatrix a d e f b c))` yields a `4`-dimensional
subspace. -/
theorem finrank_insSet_primaryEx_six :
    Module.finrank F
      (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {6}) = 4 := by
  rw [finrank_insSet (sub_setCols_primaryEx a d e f b c (by decide)), finrank_primaryEx]; decide

/-- Canonical RREF of `insSet (span (range (primaryExMatrix a d e f b c))) {6}` equals
`primaryExIns6Matrix a d e f b c` (up to `Fin.cast`). -/
theorem rrefOfSubspace_insSet_primaryEx_six :
    rrefOfSubspace (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {6}) =
      (primaryExIns6Matrix a d e f b c).submatrix
        (Fin.cast (finrank_insSet_primaryEx_six a d e f b c)) id :=
  rrefOfSubspace_eq_of_eq_insSubspace (insSet_singleton _ 6)
    (Finset.singleton_subset_iff.mp (sub_setCols_primaryEx a d e f b c (I := {6}) (by decide)))
    (rrefOfSubspace_span_eq (isReducedRowEchelon_primaryExMatrix a d e f b c)
      (row_ne_zero_primaryExMatrix a d e f b c)) (insMatrix_primaryEx_six a d e f b c) _

/-- Inserting column `3` into `span (range (primaryExMatrix a d e f b c))` yields a `4`-dimensional
subspace. -/
theorem finrank_insSet_primaryEx_three :
    Module.finrank F
      (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3}) = 4 := by
  rw [finrank_insSet (sub_setCols_primaryEx a d e f b c (by decide)), finrank_primaryEx]; decide

/-- Canonical RREF of `insSet (span (range (primaryExMatrix a d e f b c))) {3}` equals
`primaryExIns3Matrix a d e f b c` (up to `Fin.cast`). -/
theorem rrefOfSubspace_insSet_primaryEx_three :
    rrefOfSubspace (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3}) =
      (primaryExIns3Matrix a d e f b c).submatrix
        (Fin.cast (finrank_insSet_primaryEx_three a d e f b c)) id :=
  rrefOfSubspace_eq_of_eq_insSubspace (insSet_singleton _ 3)
    (Finset.singleton_subset_iff.mp (sub_setCols_primaryEx a d e f b c (I := {3}) (by decide)))
    (rrefOfSubspace_span_eq (isReducedRowEchelon_primaryExMatrix a d e f b c)
      (row_ne_zero_primaryExMatrix a d e f b c)) (insMatrix_primaryEx_three a d e f b c) _

/-- Inserting columns `{3, 6}` into `span (range (primaryExMatrix a d e f b c))` yields a
`5`-dimensional subspace. -/
theorem finrank_insSet_primaryEx_three_six :
    Module.finrank F
      (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3, 6}) = 5 := by
  rw [finrank_insSet (sub_setCols_primaryEx a d e f b c (by decide)), finrank_primaryEx]; decide

/-- Canonical RREF of `insSet (span (range (primaryExMatrix a d e f b c))) {3, 6}` equals
`primaryExIns36Matrix a d e f b c` (up to `Fin.cast`). -/
theorem rrefOfSubspace_insSet_primaryEx_three_six :
    rrefOfSubspace (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3, 6}) =
      (primaryExIns36Matrix a d e f b c).submatrix
        (Fin.cast (finrank_insSet_primaryEx_three_six a d e f b c)) id :=
  rrefOfSubspace_eq_of_eq_insSubspace (insSet_primaryEx_three_six_eq_insSubspace a d e f b c)
    (mem_setCols_sdiff_three_of_six a d e f b c) (rrefOfSubspace_insSet_primaryEx_six a d e f b c)
    ((congrArg (insMatrix · 3) (insMatrix_primaryEx_six a d e f b c)).symm.trans
      (insMatrix_primaryEx_three_six a d e f b c)) _

private theorem le_primaryEx_six_three_six :
    insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {6} ≤
      insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3, 6} := by
  rw [insSet_primaryEx_three_six_eq_insSubspace]
  exact le_insSubspace (mem_setCols_sdiff_three_of_six a d e f b c)

private theorem le_primaryEx_three_three_six :
    insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3} ≤
      insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3, 6} := by
  rw [← span_range_rrefOfSubspace (insSet _ {3}), ← span_range_rrefOfSubspace (insSet _ {3, 6}),
    rrefOfSubspace_insSet_primaryEx_three, rrefOfSubspace_insSet_primaryEx_three_six,
    span_range_submatrix_cast (finrank_insSet_primaryEx_three a d e f b c).symm,
    span_range_submatrix_cast (finrank_insSet_primaryEx_three_six a d e f b c).symm,
    Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  have hneE := one_add_mul_vvMu_ne_zero (e : F); have hneC := one_add_mul_vvMu_ne_zero c
  let α : Fin 4 → F := ![0, (e : F) / (1 + c * vvMu (-1) c),
    vvMu (-1) c * (e : F) / (1 + c * vvMu (-1) c), (f : F)]
  have hrow : primaryExIns3Matrix a d e f b c r =
      primaryExIns36Matrix a d e f b c (r.castLE (by decide)) +
        α r • primaryExIns36Matrix a d e f b c 4 := by
    ext j; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      primaryExIns3Matrix_def, primaryExIns36Matrix_def]
    fin_cases r <;> (dsimp only [Fin.castLE]; fin_cases j <;> first | (simp [α]; done) |
      (simp only [α, Fin.isValue, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp))
  rw [hrow]; exact Submodule.add_mem _ (Submodule.subset_span ⟨r.castLE (by decide), rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨4, rfl⟩))

/-- Cover relation `X₀ ⋖ insSet X₀ {3}` in the Boolean cube of `primaryExMatrix a d e f b c`. -/
theorem covBy_primaryEx_insSet_three :
    Submodule.span F (Set.range (primaryExMatrix a d e f b c)) ⋖
      insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3} :=
  covBy_of_le_of_finrank_eq_succ (le_insSet (sub_setCols_primaryEx a d e f b c (by decide)))
    (by rw [finrank_insSet_primaryEx_three, finrank_primaryEx])

/-- Cover relation `X₀ ⋖ insSet X₀ {6}` in the Boolean cube of `primaryExMatrix a d e f b c`. -/
theorem covBy_primaryEx_insSet_six :
    Submodule.span F (Set.range (primaryExMatrix a d e f b c)) ⋖
      insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {6} :=
  covBy_of_le_of_finrank_eq_succ (le_insSet (sub_setCols_primaryEx a d e f b c (by decide)))
    (by rw [finrank_insSet_primaryEx_six, finrank_primaryEx])

/-- Cover relation `insSet X₀ {3} ⋖ insSet X₀ {3, 6}` in the Boolean cube of
`primaryExMatrix a d e f b c`. -/
theorem covBy_primaryEx_insSet_three_of_three_six :
    insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3} ⋖
      insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3, 6} :=
  covBy_of_le_of_finrank_eq_succ (le_primaryEx_three_three_six a d e f b c)
    (by rw [finrank_insSet_primaryEx_three_six, finrank_insSet_primaryEx_three])

/-- Cover relation `insSet X₀ {6} ⋖ insSet X₀ {3, 6}` in the Boolean cube of
`primaryExMatrix a d e f b c`. -/
theorem covBy_primaryEx_insSet_six_of_three_six :
    insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {6} ⋖
      insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3, 6} :=
  covBy_of_le_of_finrank_eq_succ (le_primaryEx_six_three_six a d e f b c)
    (by rw [finrank_insSet_primaryEx_three_six, finrank_insSet_primaryEx_six])

/-- Subspace inclusion on `{insSet X₀ I | I ⊆ {3, 6}}` holds if and only if `I ⊆ J`. -/
theorem insSet_primaryEx_le_iff {I J : Finset (Fin 8)} (hI : I ⊆ {3, 6}) (hJ : J ⊆ {3, 6}) :
    insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) I ≤
      insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) J ↔ I ⊆ J := by
  constructor
  · intro hle j hjI
    have hL := leftPivots_mono hle
    rw [leftPivots_insSet (sub_setCols_primaryEx a d e f b c hI),
      leftPivots_insSet (sub_setCols_primaryEx a d e f b c hJ), leftPivots_primaryEx] at hL
    rcases Finset.mem_union.mp (hL (Finset.mem_union_right _ hjI)) with hj014 | hjJ
    · have hj36 := hI hjI; fin_cases j <;> simp_all
    · exact hjJ
  · intro hIJ
    rcases subset_three_six_cases hI with rfl | rfl | rfl | rfl <;>
      rcases subset_three_six_cases hJ with rfl | rfl | rfl | rfl
    all_goals first | exact le_rfl | exact absurd hIJ (by decide) |
      (rw [insSet_empty]; exact le_insSet (sub_setCols_primaryEx a d e f b c (by decide))) |
      exact le_primaryEx_three_three_six a d e f b c | exact le_primaryEx_six_three_six a d e f b c

/-- The two rank-`4` subspaces `insSet X₀ {3}` and `insSet X₀ {6}` are distinct. -/
theorem insSet_primaryEx_three_ne_six :
    insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3} ≠
      insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {6} := by
  intro heq
  exact absurd ((insSet_primaryEx_le_iff a d e f b c (by decide) (by decide)).mp heq.le) (by decide)

end BooleanCube

/-! ### Boundary-Column Essentiality Criteria -/

section BoundaryColumns

/-- A nonpivotal first column (`0`) is always inessential. -/
theorem not_isEssential_zero_of_not_isPivotCol {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin (n + 1)) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (hnp : ¬ IsPivotCol M 0) : ¬ IsEssential M 0 := by
  have hm0 : sectionRows M 0 = 0 := by
    by_contra hne
    have hpos : 0 < sectionRows M 0 := Nat.pos_of_ne_zero hne
    have hle := sectionRows_le M 0
    let r₀ : Fin k := ⟨0, by omega⟩
    have hp0 : matrixPivotCol hM.isRowEchelon hM0 r₀ ≤ 0 :=
      (val_lt_sectionRows_iff hM.isRowEchelon hM0 0 r₀).mp hpos
    exact hnp ⟨r₀, Fin.le_zero_iff.mp hp0 ▸ isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r₀⟩
  rw [isEssential_iff_of_not_isPivotCol hnp, not_not]
  have hcol : sectionCol M 0 = 0 := by
    ext r
    exact absurd (Nat.lt_of_lt_of_eq r.isLt hm0) (Nat.not_lt_zero _)
  exact hcol ▸ (LinearMap.range (sectionMatrix M 0).mulVecLin).zero_mem

/-- When column `0` is pivotal in a reduced row-echelon matrix `M` with no zero rows, it is
inessential if and only if row `0` equals the standard basis vector `Pi.single 0 1`. -/
theorem not_isEssential_zero_iff_row_eq_single {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin (n + 1)) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (hp : IsPivotCol M 0) (hk : 0 < k) :
    ¬ IsEssential M 0 ↔ M ⟨0, hk⟩ = Pi.single 0 1 := by
  obtain ⟨r₀, hr₀⟩ := hp
  let p := matrixPivotCol hM.isRowEchelon hM0
  have hp_mono : StrictMono p := strictMono_matrixPivotCol hM.isRowEchelon hM0
  have hp_lead : ∀ r, M.IsLeadingEntry r (p r) := isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0
  have hpr₀ : p r₀ = 0 := (hp_lead r₀).unique hr₀
  have hr₀_eq : r₀ = ⟨0, hk⟩ := by
    by_contra hne
    have hlt : p ⟨0, hk⟩ < p r₀ :=
      hp_mono (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)))
    rw [hpr₀] at hlt
    exact Fin.not_lt_zero _ hlt
  subst hr₀_eq
  have hm : sectionRows M 0 = 1 := sectionRows_eq_of_isLeadingEntry hM.isRowEchelon hM0 hpr₀
  have hbot : Submodule.span F (Set.range fun i : Fin (sectionRows M 0 - 1) ↦
      sectionMatrix M 0 ⟨i.val, by have := i.isLt; omega⟩) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨i, rfl⟩
    exact absurd (Nat.lt_of_lt_of_eq i.isLt (by rw [hm])) (by omega)
  rw [isEssential_iff_of_isPivotCol ⟨⟨0, hk⟩, hr₀⟩, not_not, hbot, Submodule.mem_bot]
  constructor
  · intro hlast
    ext c
    refine Fin.cases ?_ (fun c' ↦ ?_) c
    · exact hM.eq_one hr₀
    · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero c')]
      let c0 : Fin (n + 1 - 1 - (0 : Fin (n + 1)).val) := ⟨c'.val, by simp⟩
      have hc := congrFun hlast c0
      rw [sectionLastRow_of_isLeadingEntry hM.isRowEchelon hM0 hpr₀] at hc
      have htail : tailCol (0 : Fin (n + 1)) c0 = c'.succ :=
        Fin.ext (by
          rw [tailCol_val]
          have hv0 : (0 : Fin (n + 1)).val = 0 := Fin.val_zero _
          have hc0 : c0.val = c'.val := rfl
          change (0 : Fin (n + 1)).val + 1 + c0.val = c'.val + 1
          omega)
      exact (congrArg (fun j ↦ M ⟨0, hk⟩ j) htail).symm.trans hc
  · intro hrow
    ext c'
    rw [sectionLastRow_of_isLeadingEntry hM.isRowEchelon hM0 hpr₀]
    change M ⟨0, hk⟩ (tailCol 0 c') = 0
    rw [hrow, Pi.single_eq_of_ne (Fin.ne_of_gt (lt_tailCol 0 c'))]

/-- A pivotal last column (`Fin.last n`) is always inessential. -/
theorem not_isEssential_last_of_isPivotCol {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin (n + 1)) F} (hp : IsPivotCol M (Fin.last n)) :
    ¬ IsEssential M (Fin.last n) := by
  rw [isEssential_iff_of_isPivotCol hp, not_not]
  have hzero : sectionLastRow M (Fin.last n) = 0 := by
    ext c
    exact absurd c.isLt (by simp)
  exact hzero ▸ Submodule.zero_mem _

/-- When the last column `Fin.last n` is nonpivotal in `M`, it is inessential if and only if it is
the zero column (since every row has its leading pivot strictly to the left of `Fin.last n`,
giving `sectionRows M (Fin.last n) = k`). -/
theorem not_isEssential_last_iff_col_eq_zero {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin (n + 1)) F} (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (hnp : ¬ IsPivotCol M (Fin.last n)) :
    ¬ IsEssential M (Fin.last n) ↔ ∀ i : Fin k, M i (Fin.last n) = 0 := by
  have hm : sectionRows M (Fin.last n) = k := by
    refine le_antisymm (sectionRows_le M (Fin.last n)) ?_
    by_contra hlt
    have hlt' : sectionRows M (Fin.last n) < k := Nat.lt_of_not_le hlt
    have hnot := mt (val_lt_sectionRows_iff hM hM0 (Fin.last n)
      ⟨sectionRows M (Fin.last n), hlt'⟩).mpr (Nat.lt_irrefl _)
    exact hnot (Fin.le_last _)
  have hrange : LinearMap.range (sectionMatrix M (Fin.last n)).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨y, rfl⟩
    ext r
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun c _ ↦ absurd c.isLt (by simp)
  rw [isEssential_iff_of_not_isPivotCol hnp, not_not, hrange, Submodule.mem_bot]
  constructor
  · intro hcol i
    have hc := congrFun hcol ⟨i.val, hm.symm ▸ i.isLt⟩
    rw [sectionCol_apply] at hc
    have hcast : (⟨i.val, hm.symm ▸ i.isLt⟩ : Fin (sectionRows M (Fin.last n))).castLE
        (sectionRows_le M (Fin.last n)) = i := Fin.ext rfl
    rwa [hcast] at hc
  · intro hzero
    ext r
    rw [sectionCol_apply]
    exact hzero (r.castLE (sectionRows_le M (Fin.last n)))

end BoundaryColumns

/-! ### Path `UUDHUDHD` Characterization and Parametric Verification -/

section Example36

/-- The length-`8` closed Motzkin path `UUDHUDHD ∈ ℳ(8)`. -/
def uudhudhdPath : MotzkinPath 8 :=
  .cons .up (Combinatorics.MotzkinStep.nextHeight?_up 0) <|
  .cons .up (Combinatorics.MotzkinStep.nextHeight?_up 1) <|
  .cons .down (Combinatorics.MotzkinStep.nextHeight?_down_succ 1) <|
  .cons .level (Combinatorics.MotzkinStep.nextHeight?_level 1) <|
  .cons .up (Combinatorics.MotzkinStep.nextHeight?_up 1) <|
  .cons .down (Combinatorics.MotzkinStep.nextHeight?_down_succ 1) <|
  .cons .level (Combinatorics.MotzkinStep.nextHeight?_level 1) <|
  .cons .down (Combinatorics.MotzkinStep.nextHeight?_down_succ 0) <|
  .nil 0

private lemma uudhudhdPath_heights (j : Fin 8) :
    uudhudhdPath.height j.succ = (![1, 2, 1, 1, 2, 1, 1, 0] : Fin 8 → ℕ) j := by
  fin_cases j <;> rfl

/-- An `8`-column primary reduced row-echelon matrix `M` with nonzero rows maps under `psiPath`
to `uudhudhdPath` (`UUDHUDHD`) if and only if its left pivot columns are `{0, 1, 4}` (1-indexed
`{1, 2, 5}`) and its first seven section matrices `S_0, …, S_6` have ranks `(1, 2, 1, 1, 2, 1, 1)`.
-/
theorem psiPath_eq_uudhudhdPath_iff {F : Type*} [Field F] {k : ℕ}
    {M : Matrix (Fin k) (Fin 8) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (hprim : IsPrimaryMatrix M) :
    psiPath (Submodule.span F (Set.range M)) = uudhudhdPath ↔
      leftPivots (Submodule.span F (Set.range M)) = {0, 1, 4} ∧
        ∀ j : Fin 7,
          (sectionMatrix M j.castSucc).rank = (![1, 2, 1, 1, 2, 1, 1] : Fin 7 → ℕ) j := by
  let X := Submodule.span F (Set.range M)
  have hprimX : IsPrimary X := (isPrimary_span_iff_isPrimaryMatrix hM hM0).mpr hprim
  have hrank : ∀ j : Fin 8, (sectionMatrix M j).rank = (psiPath X).height j.succ := fun j ↦
    rank_sectionMatrix_span hM hM0 j
  have hpiv_iff : ∀ j : Fin 8, j ∈ leftPivots X ↔ psiStep X j = .up := fun j ↦ by
    by_cases hL : j ∈ leftPivots X
    · have hne : j ∉ rightPivots X := fun hR ↦ by
        have hss : j ∈ subsetCols X :=
          Finset.mem_inter.mpr ⟨mem_setCols.mpr (psiStep_eq_level_iff.mpr (iff_of_true hL hR)), hL⟩
        rw [(isPrimary_iff_subsetCols_empty X).mp hprimX] at hss
        exact Finset.notMem_empty j hss
      exact ⟨fun _ ↦ psiStep_eq_up_iff.mpr ⟨hL, hne⟩, fun _ ↦ hL⟩
    · exact ⟨fun h ↦ absurd h hL, fun hup ↦ absurd (psiStep_eq_up_iff.mp hup).1 hL⟩
  constructor
  · intro hP
    refine ⟨?_, fun j ↦ ?_⟩
    · ext j
      rw [hpiv_iff j, ← psiPath_step, hP]
      fin_cases j <;> decide
    · rw [hrank j.castSucc, hP, uudhudhdPath_heights j.castSucc]
      fin_cases j <;> rfl
  · rintro ⟨_, hS⟩
    have hheight : ∀ t : Fin 9, (psiPath X).height t = uudhudhdPath.height t := by
      intro t
      refine Fin.cases ?_ (fun j ↦ ?_) t
      · rw [Combinatorics.MotzkinPath.height_zero, Combinatorics.MotzkinPath.height_zero]
      · rw [← hrank j, uudhudhdPath_heights j]
        by_cases hj7 : j.val < 7
        · have := hS ⟨j.val, hj7⟩
          fin_cases j <;> first | exact this | exact absurd hj7 (by decide)
        · have hj_last : j = Fin.last 7 := Fin.ext (by have hj8 := j.isLt; change j.val = 7; omega)
          subst hj_last
          exact rank_sectionMatrix_last
    refine Combinatorics.MotzkinPath.step_injective (funext fun t ↦ ?_)
    have h1 := (psiPath X).nextHeight?_height_castSucc t
    have h2 := uudhudhdPath.nextHeight?_height_castSucc t
    rw [hheight t.castSucc, hheight t.succ] at h1
    rw [← h2] at h1
    have next_inj : ∀ {s₁ s₂ : Combinatorics.MotzkinStep} {y : ℕ},
        s₁.nextHeight? y = s₂.nextHeight? y → s₁.nextHeight? y ≠ none → s₁ = s₂ := by
      rintro (_ | _ | _) (_ | _ | _) y h hne
      · rfl
      · rw [Combinatorics.MotzkinStep.nextHeight?_up,
          Combinatorics.MotzkinStep.nextHeight?_level] at h
        have := Option.some.inj h; omega
      · rw [Combinatorics.MotzkinStep.nextHeight?_up,
          Combinatorics.MotzkinStep.nextHeight?_down] at h
        rcases eq_or_ne y 0 with rfl | hy
        · rw [ite_eq_left rfl] at h; cases h
        · rw [ite_eq_right hy] at h; have := Option.some.inj h; omega
      · rw [Combinatorics.MotzkinStep.nextHeight?_level,
          Combinatorics.MotzkinStep.nextHeight?_up] at h
        have := Option.some.inj h; omega
      · rfl
      · rw [Combinatorics.MotzkinStep.nextHeight?_level,
          Combinatorics.MotzkinStep.nextHeight?_down] at h
        rcases eq_or_ne y 0 with rfl | hy
        · rw [ite_eq_left rfl] at h; cases h
        · rw [ite_eq_right hy] at h; have := Option.some.inj h; omega
      · rw [Combinatorics.MotzkinStep.nextHeight?_down,
          Combinatorics.MotzkinStep.nextHeight?_up] at h
        rcases eq_or_ne y 0 with rfl | hy
        · rw [ite_eq_left rfl] at h; cases h
        · rw [ite_eq_right hy] at h; have := Option.some.inj h; omega
      · rw [Combinatorics.MotzkinStep.nextHeight?_down,
          Combinatorics.MotzkinStep.nextHeight?_level] at h
        rcases eq_or_ne y 0 with rfl | hy
        · rw [ite_eq_left rfl] at h; cases h
        · rw [ite_eq_right hy] at h; have := Option.some.inj h; omega
      · rfl
    exact next_inj h1 (by rw [h1, h2]; exact Option.some_ne_none _)

/-- The row space of `primaryExMatrix a d e f b c` realizes `uudhudhdPath` (`UUDHUDHD`). -/
theorem psiPath_primaryEx {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) :
    psiPath (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) = uudhudhdPath := by
  refine Combinatorics.MotzkinPath.step_injective (funext fun t ↦ ?_)
  rw [psiPath_step, psiStep_primaryEx]
  fin_cases t <;> rfl

end Example36

/-! ### Explicit SCD Algorithm Trace on the Worked Boolean Block -/

section AlgorithmTrace

variable {F : Type*} [Field F] (a d e f : Fˣ) (b c : F)

private lemma btkChainOf_zero_zero :
    btkChainOf (![0, 0] : Fin 2 → Fin 2) = {![0, 0], ![1, 0], ![1, 1]} :=
  (eq_btkChainOf_of_mem (btkChainDecomp_two_one ▸ Finset.mem_insert_self _ _)
    (Finset.mem_insert_self _ _)).symm

private lemma btkChainOf_zero_one :
    btkChainOf (![0, 1] : Fin 2 → Fin 2) = {![0, 1]} :=
  (eq_btkChainOf_of_mem
    (btkChainDecomp_two_one ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (Finset.mem_singleton_self _)).symm

private lemma orderIsoOfFin_three_six {J : Finset (Fin 8)} (hJ : J = {3, 6})
    (hcard : J.card = 2) (i : Fin J.card) :
    ((J.orderIsoOfFin rfl i).1 : Fin 8) = if i.val = 0 then 3 else 6 := by
  have h01 : (⟨0, by omega⟩ : Fin J.card) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr (by decide)
  have hlt : ((J.orderIsoOfFin rfl ⟨0, by omega⟩).1 : Fin 8) <
      (J.orderIsoOfFin rfl ⟨1, by omega⟩).1 := (J.orderIsoOfFin rfl).strictMono h01
  have hm0 : (J.orderIsoOfFin rfl ⟨0, by omega⟩).1 ∈ ({3, 6} : Finset (Fin 8)) :=
    hJ ▸ (J.orderIsoOfFin rfl ⟨0, by omega⟩).2
  have hm1 : (J.orderIsoOfFin rfl ⟨1, by omega⟩).1 ∈ ({3, 6} : Finset (Fin 8)) :=
    hJ ▸ (J.orderIsoOfFin rfl ⟨1, by omega⟩).2
  rw [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  have hi0 : ((J.orderIsoOfFin rfl ⟨0, by omega⟩).1 : Fin 8) = 3 := by
    rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
    · rw [h0, h1] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h0
    · rw [h0, h1] at hlt; exact absurd hlt (by decide)
    · rw [h0, h1] at hlt; exact absurd hlt (lt_irrefl _)
  have hi1 : ((J.orderIsoOfFin rfl ⟨1, by omega⟩).1 : Fin 8) = 6 := by
    rw [hi0] at hlt
    rcases hm1 with h1 | h1
    · rw [h1] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h1
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi | hi
  · rw [ite_eq_left hi, show i = ⟨0, by omega⟩ from Fin.ext hi]; exact hi0
  · rw [ite_eq_right (by omega), show i = ⟨1, by omega⟩ from Fin.ext hi]; exact hi1

private lemma mem_chainOfSubspace_primaryEx (I : Finset (Fin 8)) (hI : I ⊆ {3, 6})
    {v₀ : Fin 2 → Fin 2}
    (hv : v₀ ∈ btkChainOf
      (![if (3 : Fin 8) ∈ I then 1 else 0, if (6 : Fin 8) ∈ I then 1 else 0] : Fin 2 → Fin 2))
    {I' : Finset (Fin 8)} (hI' : I' ⊆ {3, 6})
    (hv' : v₀ = ![if (3 : Fin 8) ∈ I' then 1 else 0, if (6 : Fin 8) ∈ I' then 1 else 0]) :
    insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) I' ∈
      chainOfSubspace (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) I) := by
  let X₀ := Submodule.span F (Set.range (primaryExMatrix a d e f b c))
  have hI_sdiff := sub_setCols_primaryEx a d e f b c hI
  have hJ : setCols (insSet X₀ I) = {3, 6} := by
    rw [setCols_insSet hI_sdiff, setCols_primaryEx]
  have hsub : subsetCols (insSet X₀ I) = I := by
    rw [subsetCols_insSet hI_sdiff, subsetCols_primaryEx, Finset.empty_union]
  have hdel : delSet (insSet X₀ I) (subsetCols (insSet X₀ I)) = X₀ := by
    rw [hsub, delSet_insSet hI_sdiff]
  have hJ_card : (setCols (insSet X₀ I)).card = 2 := by rw [hJ]; decide
  let v := v₀ ∘ Fin.cast hJ_card
  rw [mem_chainOfSubspace_iff, hdel]
  refine ⟨v, ?_, ?_⟩
  · have hu_cast : piOfSubset (setCols (insSet X₀ I)) (subsetCols (insSet X₀ I)) =
        (![if (3 : Fin 8) ∈ I then 1 else 0, if (6 : Fin 8) ∈ I then 1 else 0] : Fin 2 → Fin 2) ∘
          Fin.cast hJ_card := by
      ext i
      have hord := orderIsoOfFin_three_six hJ hJ_card i
      rw [piOfSubset_def, Function.comp_apply]
      dsimp only
      rw [hord, hsub]
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi | hi
      · rw [ite_eq_left hi]
        have hic : i.cast hJ_card = 0 := Fin.ext hi
        rw [hic]; rfl
      · have hi1 : i.val ≠ 0 := by omega
        rw [ite_eq_right hi1]
        have hic : i.cast hJ_card = 1 := Fin.ext hi
        rw [hic]; rfl
    rw [hu_cast]
    have hcomp : v₀ ∘ Fin.cast hJ_card ∈ btkChainOf
        ((![if (3 : Fin 8) ∈ I then 1 else 0, if (6 : Fin 8) ∈ I then 1 else 0] :
          Fin 2 → Fin 2) ∘ Fin.cast hJ_card) ↔
        v₀ ∈ btkChainOf
          ![if (3 : Fin 8) ∈ I then 1 else 0, if (6 : Fin 8) ∈ I then 1 else 0] := by
      have hc : ∀ (l : ℕ) (hl : l = 2) (u w : Fin 2 → Fin 2),
          w ∘ Fin.cast hl ∈ btkChainOf (u ∘ Fin.cast hl) ↔ w ∈ btkChainOf u := by
        rintro _ rfl u w; rfl
      exact hc (setCols (insSet X₀ I)).card hJ_card _ v₀
    exact hcomp.mpr hv
  · congr 1
    have hI'J : I' ⊆ setCols (insSet X₀ I) := hJ ▸ hI'
    rw [← subsetOfPi_piOfSubset hI'J]
    congr 1
    ext i
    have hord := orderIsoOfFin_three_six hJ hJ_card i
    rw [piOfSubset_def]
    dsimp only [v, Function.comp_apply]
    rw [hord, hv']
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi | hi
    · rw [ite_eq_left hi, show i.cast hJ_card = 0 from Fin.ext hi]; rfl
    · have hi1 : i.val ≠ 0 := by omega
      rw [ite_eq_right hi1, show i.cast hJ_card = 1 from Fin.ext hi]; rfl

/-- In the explicit symmetric chain decomposition, `primaryExMatrix a d e f b c` is covered by
`insSet X₀ {3}` (1-indexed column `4`). -/
theorem scdCoverStep_primaryEx :
    scdCoverStep (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) =
      some (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3}) := by
  rw [scdCoverStep_eq_some_iff]
  refine ⟨?_, covBy_primaryEx_insSet_three a d e f b c⟩
  have h := mem_chainOfSubspace_primaryEx a d e f b c ∅ (by decide)
    (v₀ := ![1, 0]) (by rw [show (![if (3 : Fin 8) ∈ (∅ : Finset (Fin 8)) then (1 : Fin 2) else 0,
      if (6 : Fin 8) ∈ (∅ : Finset (Fin 8)) then 1 else 0]) = ![0, 0] from by decide,
      btkChainOf_zero_zero]; decide)
    (by decide : ({3} : Finset (Fin 8)) ⊆ {3, 6}) (by decide)
  simpa using h

/-- In the explicit symmetric chain decomposition, `insSet X₀ {3}` is covered by
`insSet X₀ {3, 6}` (1-indexed `{4, 7}`). -/
theorem scdCoverStep_insSet_primaryEx_three :
    scdCoverStep (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3}) =
      some (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3, 6}) := by
  rw [scdCoverStep_eq_some_iff]
  refine ⟨?_, covBy_primaryEx_insSet_three_of_three_six a d e f b c⟩
  have h10 : (![if (3 : Fin 8) ∈ ({3} : Finset (Fin 8)) then (1 : Fin 2) else 0,
      if (6 : Fin 8) ∈ ({3} : Finset (Fin 8)) then 1 else 0]) = ![1, 0] := by decide
  have h00_mem : (![1, 0] : Fin 2 → Fin 2) ∈ btkChainOf ![0, 0] := by
    rw [btkChainOf_zero_zero]; decide
  have hbtk : btkChainOf (![1, 0] : Fin 2 → Fin 2) = {![0, 0], ![1, 0], ![1, 1]} :=
    (btkChainOf_eq_of_mem h00_mem).trans btkChainOf_zero_zero
  exact mem_chainOfSubspace_primaryEx a d e f b c {3} (by decide) (v₀ := ![1, 1])
    (by rw [h10, hbtk]; decide) (by decide) (by decide)

/-- In the explicit symmetric chain decomposition, `insSet X₀ {3, 6}` is a top element of its
chain (`scdCoverStep` returns `none`). -/
theorem scdCoverStep_insSet_primaryEx_three_six :
    scdCoverStep (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {3, 6}) =
      none := by
  rw [scdCoverStep_eq_none_iff_isTop]
  intro Y hY
  let X₀ := Submodule.span F (Set.range (primaryExMatrix a d e f b c))
  have h36 := sub_setCols_primaryEx a d e f b c (by decide : ({3, 6} : Finset (Fin 8)) ⊆ {3, 6})
  have hJ : setCols (insSet X₀ {3, 6}) = {3, 6} := by
    rw [setCols_insSet h36, setCols_primaryEx]
  have hsub : subsetCols (insSet X₀ {3, 6}) = {3, 6} := by
    rw [subsetCols_insSet h36, subsetCols_primaryEx, Finset.empty_union]
  have hdel : delSet (insSet X₀ {3, 6}) (subsetCols (insSet X₀ {3, 6})) = X₀ := by
    rw [hsub, delSet_insSet h36]
  obtain ⟨v, _, rfl⟩ := mem_chainOfSubspace_iff.mp hY
  have hv_sub : subsetOfPi (setCols (insSet X₀ {3, 6})) v ⊆ {3, 6} := by
    have hs := subsetOfPi_subset (setCols (insSet X₀ {3, 6})) v
    intro x hx
    rw [← hJ]
    exact hs hx
  rw [hdel, insSet_primaryEx_le_iff a d e f b c hv_sub (by decide)]
  exact hv_sub

/-- In the explicit symmetric chain decomposition, `insSet X₀ {6}` (1-indexed `ins(M, 7)`) is a
singleton chain / top element (`scdCoverStep` returns `none`). -/
theorem scdCoverStep_insSet_primaryEx_six :
    scdCoverStep (insSet (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) {6}) =
      none := by
  rw [scdCoverStep_eq_none_iff_isTop]
  intro Y hY
  let X₀ := Submodule.span F (Set.range (primaryExMatrix a d e f b c))
  have h6 := sub_setCols_primaryEx a d e f b c (by decide : ({6} : Finset (Fin 8)) ⊆ {3, 6})
  have hJ : setCols (insSet X₀ {6}) = {3, 6} := by
    rw [setCols_insSet h6, setCols_primaryEx]
  have hsub : subsetCols (insSet X₀ {6}) = {6} := by
    rw [subsetCols_insSet h6, subsetCols_primaryEx, Finset.empty_union]
  have hdel : delSet (insSet X₀ {6}) (subsetCols (insSet X₀ {6})) = X₀ := by
    rw [hsub, delSet_insSet h6]
  have hJ_card : (setCols (insSet X₀ {6})).card = 2 := by rw [hJ]; decide
  obtain ⟨v, hv, rfl⟩ := mem_chainOfSubspace_iff.mp hY
  rw [hdel]
  have hu_eq : piOfSubset (setCols (insSet X₀ {6})) (subsetCols (insSet X₀ {6})) =
      (![0, 1] : Fin 2 → Fin 2) ∘ Fin.cast hJ_card := by
    ext i
    have hord := orderIsoOfFin_three_six hJ hJ_card i
    rw [piOfSubset_def, Function.comp_apply]
    dsimp only
    rw [hord, hsub]
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi | hi
    · rw [ite_eq_left hi, show i.cast hJ_card = 0 from Fin.ext hi]; rfl
    · have hi1 : i.val ≠ 0 := by omega
      rw [ite_eq_right hi1, show i.cast hJ_card = 1 from Fin.ext hi]; rfl
  have hv_cast : v ∘ Fin.cast hJ_card.symm ∈ btkChainOf (![0, 1] : Fin 2 → Fin 2) := by
    rw [hu_eq] at hv
    have hc : ∀ (l : ℕ) (hl : l = 2) (w : Fin l → Fin 2) (u : Fin 2 → Fin 2),
        w ∈ btkChainOf (u ∘ Fin.cast hl) → w ∘ Fin.cast hl.symm ∈ btkChainOf u := by
      rintro _ rfl w u h; exact h
    exact hc (setCols (insSet X₀ {6})).card hJ_card v ![0, 1] hv
  rw [btkChainOf_zero_one, Finset.mem_singleton] at hv_cast
  have hv_eq : v = (![0, 1] : Fin 2 → Fin 2) ∘ Fin.cast hJ_card := by
    ext i
    exact congrArg Fin.val (congrFun hv_cast (i.cast hJ_card))
  have hsub_eq : subsetOfPi (setCols (insSet X₀ {6})) v = {6} := by
    have hs : ({6} : Finset (Fin 8)) ⊆ setCols (insSet X₀ {6}) := hJ ▸ by decide
    have hpi : v = piOfSubset (setCols (insSet X₀ {6})) {6} := by
      rw [hv_eq]
      ext i
      have hord := orderIsoOfFin_three_six hJ hJ_card i
      rw [piOfSubset_def]
      dsimp only [Function.comp_apply]
      rw [hord]
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi | hi
      · rw [ite_eq_left hi, show i.cast hJ_card = 0 from Fin.ext hi]; rfl
      · have hi1 : i.val ≠ 0 := by omega
        rw [ite_eq_right hi1, show i.cast hJ_card = 1 from Fin.ext hi]; rfl
    exact (congrArg (subsetOfPi (setCols (insSet X₀ {6}))) hpi).trans (subsetOfPi_piOfSubset hs)
  exact (congrArg (fun S ↦ insSet X₀ S ≤ insSet X₀ {6}) hsub_eq).mpr le_rfl

end AlgorithmTrace

end Papers.arxiv_2407_06559
