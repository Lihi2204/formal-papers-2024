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

public import Papers.arxiv_2407_06559.ColumnInsert

/-!
# Multi-Column Operations, Mutual Inverses, and Section Basis Invariance

Formalization of multi-column deletion/insertion and Lemmas 3.11 and 3.12 from Section 3.3 (over
an arbitrary field `F` per the Section 3 remark) of Jonathan D. Farley and Murali K. Srinivasan,
*"Subspaces, subsets, and Motzkin paths"* (`arXiv:2407.06559`).

## Main declarations

- Single-column subspace ops: `delSubspace`, `delSubspace_def`, `insSubspace`, `insSubspace_def`,
  `delSubspace_le`, `le_insSubspace`, `leftPivots_delSubspace`, `leftPivots_insSubspace`,
  `rightPivots_delSubspace`, `rightPivots_insSubspace`, `psiPath_delSubspace`,
  `psiPath_insSubspace`, `setCols_delSubspace`, `setCols_insSubspace`, `subsetCols_delSubspace`,
  `subsetCols_insSubspace`, `finrank_delSubspace`, `finrank_insSubspace`,
  `rrefOfSubspace_delSubspace`, `rrefOfSubspace_insSubspace`, `insSubspace_delSubspace`,
  `delSubspace_insSubspace`.
- Multi-column ops: `delList`, `insList`, `delSet`, `delSet_def`, `insSet`, `insSet_def`,
  `delSet_empty`, `insSet_empty`, `delSet_singleton`, `insSet_singleton`, `delSet_insert_min`,
  `insSet_insert_min`, `delSet_erase_min`, `insSet_erase_min`, `delSet_le`, `le_insSet`,
  `leftPivots_delSet`, `leftPivots_insSet`, `psiPath_delSet`, `psiPath_insSet`, `setCols_delSet`,
  `setCols_insSet`, `subsetCols_delSet`, `subsetCols_insSet`, `finrank_delSet`, `finrank_insSet`,
  `isPrimary_delSet_subsetCols`.
- Lemma 3.11: `insSet_delSet`, `delSet_insSet`.
- Lemma 3.12 & iterated corollaries: `forall_vecMul_eq_zero_iff_sectionMatrix_*`,
  `lexBasisIndices_sectionMatrix_*`, `linearIndependent_rows_sectionMatrix_insMatrix_of_lt_iff`,
  `linearIndependent_rows_sectionMatrix_delMatrix_of_lt_iff`,
  `sectionRows_rrefOfSubspace_insSet_of_lt`, `rrefOfSubspace_insSet_apply_of_le`,
  `sectionCol_rrefOfSubspace_insSet_of_lt`, `rank_sectionMatrix_rrefOfSubspace_insSet_of_lt`,
  `lexBasisRowIdx_sectionMatrix_rrefOfSubspace_insSet_of_lt`, `insB_rrefOfSubspace_insSet_of_lt`.

## Source correspondence (`bp.tex`, Section 3 & Remark)

- Lines 1443–1466: `delList`, `insList`, `delSet`, `insSet`; lines 1467–1474:
  Lemma 3.11; lines 1476–1506: Lemma 3.12; lines 1656–1669: arbitrary field `F`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_06559

open scoped Matrix

/-! ### Cast Transport and Summation Helpers -/

section CastHelpers

private theorem submatrix_cast_id_rfl {α β : Type*} {k : ℕ} (M : Matrix (Fin k) α β) :
    M.submatrix (Fin.cast rfl) id = M := by ext i j; rfl

private theorem span_range_submatrix_cast_fwd {F : Type*} [Semiring F] {k₁ k₂ n : ℕ}
    (hk : k₁ = k₂) (M : Matrix (Fin k₂) (Fin n) F) :
    Submodule.span F (Set.range (M.submatrix (Fin.cast hk) id)) =
      Submodule.span F (Set.range M) := span_range_submatrix_cast hk.symm M

private theorem rrefOfSubspace_eq_of_span_eq {F : Type*} [Field F] {k n : ℕ}
    {X : Submodule F (Fin n → F)} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (hspan : Submodule.span F (Set.range M) = X) (hk : Module.finrank F X = k) :
    rrefOfSubspace X = M.submatrix (Fin.cast hk) id := by
  subst hspan; exact rrefOfSubspace_span_eq hM hM0

private theorem sectionRows_submatrix_cast {F : Type*} [Zero F] {k₁ k₂ n : ℕ} (hk : k₁ = k₂)
    (M : Matrix (Fin k₂) (Fin n) F) (j : Fin n) :
    sectionRows (M.submatrix (Fin.cast hk) id) j = sectionRows M j := by
  subst hk; rw [submatrix_cast_id_rfl]

private theorem sectionMatrix_submatrix_eq_of_eq {F : Type*} [Zero F] {k₁ k₂ n m : ℕ}
    {A : Matrix (Fin k₁) (Fin n) F} {B : Matrix (Fin k₂) (Fin n) F} (hk : k₁ = k₂)
    (hAB : A = B.submatrix (Fin.cast hk) id) (j : Fin n)
    (hmA : sectionRows A j = m) (hmB : sectionRows B j = m) :
    (sectionMatrix A j).submatrix (Fin.cast hmA.symm) id =
      (sectionMatrix B j).submatrix (Fin.cast hmB.symm) id := by
  subst hk hAB hmA; ext r c; rfl

private theorem delMatrix_submatrix_cast {F : Type*} [Field F] {k₁ k₂ n : ℕ} (hk : k₁ = k₂)
    (M : Matrix (Fin k₂) (Fin n) F) (j : Fin n) :
    delMatrix (M.submatrix (Fin.cast hk) id) j =
      (delMatrix M j).submatrix (Fin.cast (congrArg (· - 1) hk)) id := by
  subst hk; rw [submatrix_cast_id_rfl, submatrix_cast_id_rfl]

private theorem insMatrix_submatrix_cast {F : Type*} [Field F] {k₁ k₂ n : ℕ} (hk : k₁ = k₂)
    (M : Matrix (Fin k₂) (Fin n) F) (j : Fin n) :
    insMatrix (M.submatrix (Fin.cast hk) id) j =
      (insMatrix M j).submatrix (Fin.cast (congrArg (· + 1) hk)) id := by
  subst hk; rw [submatrix_cast_id_rfl, submatrix_cast_id_rfl]

private theorem vecMul_submatrix_cast_eq_zero_iff {F : Type*} [Semiring F] {m₁ m₂ c : ℕ}
    (hm : m₁ = m₂) (A : Matrix (Fin m₁) (Fin c) F) (α : Fin m₂ → F) :
    α ᵥ* (A.submatrix (Fin.cast hm.symm) id) = 0 ↔ (α ∘ Fin.cast hm) ᵥ* A = 0 := by
  subst hm; rw [submatrix_cast_id_rfl]; rfl

private theorem vecMul_submatrix_cast_trans_iff {F : Type*} [Semiring F] {m₁ m₂ m₃ c : ℕ}
    (hm₁₂ : m₁ = m₂) (hm₂₃ : m₂ = m₃) (A : Matrix (Fin m₁) (Fin c) F) (α : Fin m₃ → F) :
    (α ∘ Fin.cast hm₂₃) ᵥ* (A.submatrix (Fin.cast hm₁₂.symm) id) = 0 ↔
      α ᵥ* (A.submatrix (Fin.cast (hm₁₂.trans hm₂₃).symm) id) = 0 := by
  subst hm₁₂ hm₂₃; rw [submatrix_cast_id_rfl]; rfl

private theorem sum_fin_lt_eq_castLE {F : Type*} [AddCommMonoid F] {k m : ℕ} (hm : m ≤ k)
    (f : Fin k → F) (hzero : ∀ i : Fin k, ¬ i.val < m → f i = 0) :
    ∑ i : Fin k, f i = ∑ r : Fin m, f (r.castLE hm) := by
  classical
  have himg : (Finset.univ.filter fun i : Fin k ↦ i.val < m) =
      (Finset.univ : Finset (Fin m)).map ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hlt ↦ ⟨⟨i.val, hlt⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.val < m)]
  have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i.val < m), f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.mp hi).2
  rw [hrest, add_zero, himg, Finset.sum_map]; rfl

private theorem dotProduct_extendZero {F : Type*} [Semiring F] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (α : Fin m₁ → F) (g : Fin m₂ → F) :
    dotProduct (fun r : Fin m₂ ↦ if hr : r.val < m₁ then α ⟨r.val, hr⟩ else 0) g =
      ∑ u : Fin m₁, α u * g (u.castLE hm) := by
  dsimp only [dotProduct]
  rw [sum_fin_lt_eq_castLE hm _ fun r hr ↦ by rw [dite_eq_right hr, zero_mul]]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hu : (u.castLE hm).val < m₁ := u.isLt
  rw [dite_eq_left hu]; rfl

private theorem lexBasisIndices_map_cast_of_forall_vecMul_eq_zero_iff {F : Type*} [Field F]
    {m₁ m₂ c₁ c₂ : ℕ} (hm : m₁ = m₂) {N₁ : Matrix (Fin m₁) (Fin c₁) F}
    {N₂ : Matrix (Fin m₂) (Fin c₂) F}
    (hrel : ∀ α : Fin m₂ → F, α ᵥ* N₂ = 0 ↔ α ᵥ* (N₁.submatrix (Fin.cast hm.symm) id) = 0) :
    (lexBasisIndices N₁).map ⟨Fin.cast hm, Fin.cast_injective hm⟩ = lexBasisIndices N₂ := by
  have hidx := lexBasisIndices_eq_of_forall_vecMul_eq_zero_iff hrel
  ext u; simp only [Finset.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [← hidx, lexBasisIndices_submatrix_cast hm N₁]
    convert hr using 1; ext; rfl
  · intro hu
    refine ⟨u.cast hm.symm, ?_, Fin.ext rfl⟩
    rw [← hidx, lexBasisIndices_submatrix_cast hm N₁] at hu; exact hu

end CastHelpers

/-! ### Subspace-Level Single-Column Operations (`delSubspace`, `insSubspace`) -/

section SubspaceSingleOps

variable {F : Type*} [Field F] {n : ℕ}

/-- A column `j` is a pivot column of `rrefOfSubspace X` iff `j ∈ leftPivots X`. -/
theorem isPivotCol_rrefOfSubspace_iff (X : Submodule F (Fin n → F)) (j : Fin n) :
    IsPivotCol (rrefOfSubspace X) j ↔ j ∈ leftPivots X := by
  simpa [span_range_rrefOfSubspace] using
    isPivotCol_iff_mem_leftPivots (isReducedRowEchelon_rrefOfSubspace X)
      (row_ne_zero_rrefOfSubspace X) j

/-- Membership in `setCols X` means column `j` is inessential in `rrefOfSubspace X`. -/
theorem mem_setCols_iff_rref (X : Submodule F (Fin n → F)) (j : Fin n) :
    j ∈ setCols X ↔ ¬ IsEssential (rrefOfSubspace X) j := by
  rw [mem_setCols, psiStep_eq_level_iff_not_isEssential]

/-- Membership in `subsetCols X` means `j` is pivotal and inessential in `rrefOfSubspace X`. -/
theorem mem_subsetCols_iff_rref (X : Submodule F (Fin n → F)) (j : Fin n) :
    j ∈ subsetCols X ↔ IsPivotCol (rrefOfSubspace X) j ∧ ¬ IsEssential (rrefOfSubspace X) j := by
  rw [mem_subsetCols, psiStep_eq_level_iff_not_isEssential, isPivotCol_rrefOfSubspace_iff, and_comm]

/-- `j ∈ setCols X \ subsetCols X` iff `j` is nonpivotal and inessential in `rrefOfSubspace X`. -/
theorem mem_setCols_sdiff_subsetCols_iff_rref (X : Submodule F (Fin n → F)) (j : Fin n) :
    j ∈ setCols X \ subsetCols X ↔
      ¬ IsPivotCol (rrefOfSubspace X) j ∧ ¬ IsEssential (rrefOfSubspace X) j := by
  rw [Finset.mem_sdiff, mem_setCols_iff_rref, mem_subsetCols_iff_rref]; tauto

/-- Single-column deletion lifted to subspaces via `rrefOfSubspace`. -/
noncomputable def delSubspace (X : Submodule F (Fin n → F)) (j : Fin n) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (delMatrix (rrefOfSubspace X) j))

/-- Definitional equation for `delSubspace`. -/
theorem delSubspace_def (X : Submodule F (Fin n → F)) (j : Fin n) :
    delSubspace X j = Submodule.span F (Set.range (delMatrix (rrefOfSubspace X) j)) := by
  unfold delSubspace; rfl

/-- Single-column insertion lifted to subspaces via `rrefOfSubspace`. -/
noncomputable def insSubspace (X : Submodule F (Fin n → F)) (j : Fin n) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (insMatrix (rrefOfSubspace X) j))

/-- Definitional equation for `insSubspace`. -/
theorem insSubspace_def (X : Submodule F (Fin n → F)) (j : Fin n) :
    insSubspace X j = Submodule.span F (Set.range (insMatrix (rrefOfSubspace X) j)) := by
  unfold insSubspace; rfl

/-- Deleting an inessential pivotal column `j ∈ subsetCols X` produces a subspace of `X`. -/
theorem delSubspace_le {X : Submodule F (Fin n → F)} {j : Fin n} (hj : j ∈ subsetCols X) :
    delSubspace X j ≤ X := by
  obtain ⟨hpiv, hness⟩ := (mem_subsetCols_iff_rref X j).mp hj
  rw [delSubspace_def]; conv_rhs => rw [← span_range_rrefOfSubspace X]
  exact span_range_delMatrix_le (isReducedRowEchelon_rrefOfSubspace X)
    (row_ne_zero_rrefOfSubspace X) hpiv hness

/-- Deleting an inessential pivotal column `j ∈ subsetCols X` removes `j` from `leftPivots`. -/
theorem leftPivots_delSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ subsetCols X) : leftPivots (delSubspace X j) = (leftPivots X).erase j := by
  obtain ⟨hpiv, hness⟩ := (mem_subsetCols_iff_rref X j).mp hj
  rw [delSubspace_def, leftPivots_delMatrix (isReducedRowEchelon_rrefOfSubspace X)
    (row_ne_zero_rrefOfSubspace X) hpiv hness, span_range_rrefOfSubspace]

/-- Deleting an inessential pivotal column `j ∈ subsetCols X` removes `j` from `rightPivots`. -/
theorem rightPivots_delSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ subsetCols X) : rightPivots (delSubspace X j) = (rightPivots X).erase j := by
  obtain ⟨hpiv, hness⟩ := (mem_subsetCols_iff_rref X j).mp hj
  let hM := isReducedRowEchelon_rrefOfSubspace X; let hM0 := row_ne_zero_rrefOfSubspace X
  have hR := rightPivots_delMatrix hM hM0 hpiv hness
  rw [span_range_rrefOfSubspace, ← delSubspace_def] at hR
  have hjR : j ∉ rightPivots (delSubspace X j) := by
    rw [delSubspace_def, mem_rightPivots_span_iff (isReducedRowEchelon_delMatrix hM hM0 hpiv hness)
      (row_ne_zero_delMatrix hM hM0 hpiv hness) j]
    simp [not_isPivotCol_delMatrix hM hM0 hpiv hness, not_isEssential_delMatrix hM hM0 hpiv hness]
  rw [hR, Finset.erase_insert hjR]

/-- Deleting an inessential pivotal column `j ∈ subsetCols X` preserves `psiPath`. -/
theorem psiPath_delSubspace {X : Submodule F (Fin n → F)} {j : Fin n} (hj : j ∈ subsetCols X) :
    psiPath (delSubspace X j) = psiPath X := by
  obtain ⟨hpiv, hness⟩ := (mem_subsetCols_iff_rref X j).mp hj
  rw [delSubspace_def, psiPath_delMatrix (isReducedRowEchelon_rrefOfSubspace X)
    (row_ne_zero_rrefOfSubspace X) hpiv hness, span_range_rrefOfSubspace]

/-- Deleting an inessential pivotal column `j ∈ subsetCols X` preserves `psiStep`. -/
theorem psiStep_delSubspace {X : Submodule F (Fin n → F)} {j : Fin n} (hj : j ∈ subsetCols X) :
    psiStep (delSubspace X j) = psiStep X := by
  rw [← psiPath_step (delSubspace X j), psiPath_delSubspace hj, psiPath_step]

/-- Deleting an inessential pivotal column `j ∈ subsetCols X` preserves `setCols`. -/
theorem setCols_delSubspace {X : Submodule F (Fin n → F)} {j : Fin n} (hj : j ∈ subsetCols X) :
    setCols (delSubspace X j) = setCols X := by
  ext c; simp only [mem_setCols, psiStep_delSubspace hj]

/-- Deleting an inessential pivotal column `j ∈ subsetCols X` removes `j` from `subsetCols`. -/
theorem subsetCols_delSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ subsetCols X) : subsetCols (delSubspace X j) = (subsetCols X).erase j := by
  ext c
  simp only [mem_subsetCols, psiStep_delSubspace hj, leftPivots_delSubspace hj, Finset.mem_erase]
  tauto

/-- Deleting an inessential pivotal column `j ∈ subsetCols X` lowers `finrank` by `1`. -/
theorem finrank_delSubspace {X : Submodule F (Fin n → F)} {j : Fin n} (hj : j ∈ subsetCols X) :
    Module.finrank F (delSubspace X j) = Module.finrank F X - 1 := by
  obtain ⟨hpiv, hness⟩ := (mem_subsetCols_iff_rref X j).mp hj
  let hM := isReducedRowEchelon_rrefOfSubspace X; let hM0 := row_ne_zero_rrefOfSubspace X
  rw [delSubspace_def]
  exact (isReducedRowEchelon_delMatrix hM hM0 hpiv hness).finrank_span_range
    (row_ne_zero_delMatrix hM hM0 hpiv hness)

/-- Exact RREF matrix of `delSubspace X j` for `j ∈ subsetCols X`. -/
theorem rrefOfSubspace_delSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ subsetCols X) :
    rrefOfSubspace (delSubspace X j) =
      (delMatrix (rrefOfSubspace X) j).submatrix (Fin.cast (finrank_delSubspace hj)) id := by
  obtain ⟨hpiv, hness⟩ := (mem_subsetCols_iff_rref X j).mp hj
  let hM := isReducedRowEchelon_rrefOfSubspace X; let hM0 := row_ne_zero_rrefOfSubspace X
  exact rrefOfSubspace_eq_of_span_eq (isReducedRowEchelon_delMatrix hM hM0 hpiv hness)
    (row_ne_zero_delMatrix hM hM0 hpiv hness) (delSubspace_def X j).symm (finrank_delSubspace hj)

/-- Inserting `j ∈ setCols X \ subsetCols X` yields a superspace of `X`. -/
theorem le_insSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ setCols X \ subsetCols X) : X ≤ insSubspace X j := by
  obtain ⟨hnpiv, hness⟩ := (mem_setCols_sdiff_subsetCols_iff_rref X j).mp hj
  rw [insSubspace_def]; conv_lhs => rw [← span_range_rrefOfSubspace X]
  exact span_range_le_insMatrix (isReducedRowEchelon_rrefOfSubspace X)
    (row_ne_zero_rrefOfSubspace X) hnpiv hness

/-- Inserting `j ∈ setCols X \ subsetCols X` adds `j` to `leftPivots`. -/
theorem leftPivots_insSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ setCols X \ subsetCols X) :
    leftPivots (insSubspace X j) = insert j (leftPivots X) := by
  obtain ⟨hnpiv, hness⟩ := (mem_setCols_sdiff_subsetCols_iff_rref X j).mp hj
  rw [insSubspace_def, leftPivots_insMatrix (isReducedRowEchelon_rrefOfSubspace X)
    (row_ne_zero_rrefOfSubspace X) hnpiv hness, span_range_rrefOfSubspace]

/-- Inserting `j ∈ setCols X \ subsetCols X` adds `j` to `rightPivots`. -/
theorem rightPivots_insSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ setCols X \ subsetCols X) :
    rightPivots (insSubspace X j) = insert j (rightPivots X) := by
  obtain ⟨hnpiv, hness⟩ := (mem_setCols_sdiff_subsetCols_iff_rref X j).mp hj
  rw [insSubspace_def, rightPivots_insMatrix (isReducedRowEchelon_rrefOfSubspace X)
    (row_ne_zero_rrefOfSubspace X) hnpiv hness, span_range_rrefOfSubspace]

/-- Inserting `j ∈ setCols X \ subsetCols X` preserves `psiPath`. -/
theorem psiPath_insSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ setCols X \ subsetCols X) : psiPath (insSubspace X j) = psiPath X := by
  obtain ⟨hnpiv, hness⟩ := (mem_setCols_sdiff_subsetCols_iff_rref X j).mp hj
  rw [insSubspace_def, psiPath_insMatrix (isReducedRowEchelon_rrefOfSubspace X)
    (row_ne_zero_rrefOfSubspace X) hnpiv hness, span_range_rrefOfSubspace]

/-- Inserting `j ∈ setCols X \ subsetCols X` preserves `psiStep`. -/
theorem psiStep_insSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ setCols X \ subsetCols X) : psiStep (insSubspace X j) = psiStep X := by
  rw [← psiPath_step (insSubspace X j), psiPath_insSubspace hj, psiPath_step]

/-- Inserting `j ∈ setCols X \ subsetCols X` preserves `setCols`. -/
theorem setCols_insSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ setCols X \ subsetCols X) : setCols (insSubspace X j) = setCols X := by
  ext c; simp only [mem_setCols, psiStep_insSubspace hj]

/-- Inserting `j ∈ setCols X \ subsetCols X` adds `j` to `subsetCols`. -/
theorem subsetCols_insSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ setCols X \ subsetCols X) :
    subsetCols (insSubspace X j) = insert j (subsetCols X) := by
  have hj_set : psiStep X j = .level := mem_setCols.mp (Finset.mem_sdiff.mp hj).1
  ext c
  simp only [mem_subsetCols, psiStep_insSubspace hj, leftPivots_insSubspace hj, Finset.mem_insert]
  exact ⟨fun ⟨hc, h⟩ ↦ h.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr ⟨hc, h⟩),
    fun h ↦ h.elim (fun h ↦ ⟨h ▸ hj_set, Or.inl h⟩) (fun ⟨hc, h⟩ ↦ ⟨hc, Or.inr h⟩)⟩

/-- Inserting `j ∈ setCols X \ subsetCols X` increases `finrank` by `1`. -/
theorem finrank_insSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ setCols X \ subsetCols X) :
    Module.finrank F (insSubspace X j) = Module.finrank F X + 1 := by
  obtain ⟨hnpiv, hness⟩ := (mem_setCols_sdiff_subsetCols_iff_rref X j).mp hj
  let hM := isReducedRowEchelon_rrefOfSubspace X; let hM0 := row_ne_zero_rrefOfSubspace X
  rw [insSubspace_def]
  exact (isReducedRowEchelon_insMatrix hM hM0 hnpiv hness).finrank_span_range
    (row_ne_zero_insMatrix hM hM0 hnpiv hness)

/-- Exact RREF matrix of `insSubspace X j` for `j ∈ setCols X \ subsetCols X`. -/
theorem rrefOfSubspace_insSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ setCols X \ subsetCols X) :
    rrefOfSubspace (insSubspace X j) =
      (insMatrix (rrefOfSubspace X) j).submatrix (Fin.cast (finrank_insSubspace hj)) id := by
  obtain ⟨hnpiv, hness⟩ := (mem_setCols_sdiff_subsetCols_iff_rref X j).mp hj
  let hM := isReducedRowEchelon_rrefOfSubspace X; let hM0 := row_ne_zero_rrefOfSubspace X
  exact rrefOfSubspace_eq_of_span_eq (isReducedRowEchelon_insMatrix hM hM0 hnpiv hness)
    (row_ne_zero_insMatrix hM hM0 hnpiv hness) (insSubspace_def X j).symm (finrank_insSubspace hj)

/-- Deleting `j ∈ subsetCols X` then inserting `j` recovers `X`. -/
theorem insSubspace_delSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ subsetCols X) : insSubspace (delSubspace X j) j = X := by
  obtain ⟨hpiv, hness⟩ := (mem_subsetCols_iff_rref X j).mp hj
  rw [insSubspace_def, rrefOfSubspace_delSubspace hj,
    insMatrix_submatrix_cast (finrank_delSubspace hj), span_range_submatrix_cast_fwd,
    span_range_insMatrix_delMatrix (isReducedRowEchelon_rrefOfSubspace X)
      (row_ne_zero_rrefOfSubspace X) hpiv hness, span_range_rrefOfSubspace]

/-- Inserting `j ∈ setCols X \ subsetCols X` then deleting `j` recovers `X`. -/
theorem delSubspace_insSubspace {X : Submodule F (Fin n → F)} {j : Fin n}
    (hj : j ∈ setCols X \ subsetCols X) : delSubspace (insSubspace X j) j = X := by
  obtain ⟨hnpiv, hness⟩ := (mem_setCols_sdiff_subsetCols_iff_rref X j).mp hj
  rw [delSubspace_def, rrefOfSubspace_insSubspace hj,
    delMatrix_submatrix_cast (finrank_insSubspace hj), span_range_submatrix_cast_fwd,
    span_range_delMatrix_insMatrix (isReducedRowEchelon_rrefOfSubspace X)
      (row_ne_zero_rrefOfSubspace X) hnpiv hness, span_range_rrefOfSubspace]

end SubspaceSingleOps

/-! ### Multi-Column Operations (`delList`, `insList`, `delSet`, `insSet`) and Lemma 3.11 -/

section MultiColumn

variable {F : Type*} [Field F] {n : ℕ}

/-- Iterated column deletion along a list `js` from left to right (`foldl`). -/
noncomputable def delList (X : Submodule F (Fin n → F)) (js : List (Fin n)) :
    Submodule F (Fin n → F) := js.foldl delSubspace X

@[simp] theorem delList_nil (X : Submodule F (Fin n → F)) : delList X [] = X := by
  unfold delList; rfl

@[simp] theorem delList_cons (X : Submodule F (Fin n → F)) (j : Fin n) (js : List (Fin n)) :
    delList X (j :: js) = delList (delSubspace X j) js := by unfold delList; rfl

/-- Iterated column insertion along a list `js` from right to left (`foldr`). -/
noncomputable def insList (X : Submodule F (Fin n → F)) (js : List (Fin n)) :
    Submodule F (Fin n → F) := js.foldr (fun j Y ↦ insSubspace Y j) X

@[simp] theorem insList_nil (X : Submodule F (Fin n → F)) : insList X [] = X := by
  unfold insList; rfl

@[simp] theorem insList_cons (X : Submodule F (Fin n → F)) (j : Fin n) (js : List (Fin n)) :
    insList X (j :: js) = insSubspace (insList X js) j := by unfold insList; rfl

/-- Multi-column deletion `del(X, J)` deleting elements of `J` in increasing order. -/
noncomputable def delSet (X : Submodule F (Fin n → F)) (J : Finset (Fin n)) :
    Submodule F (Fin n → F) := delList X (J.sort (· ≤ ·))

/-- Definitional equation for `delSet`. -/
theorem delSet_def (X : Submodule F (Fin n → F)) (J : Finset (Fin n)) :
    delSet X J = delList X (J.sort (· ≤ ·)) := by unfold delSet; rfl

/-- Multi-column insertion `ins(X, I)` inserting elements of `I` in decreasing order. -/
noncomputable def insSet (X : Submodule F (Fin n → F)) (I : Finset (Fin n)) :
    Submodule F (Fin n → F) := insList X (I.sort (· ≤ ·))

/-- Definitional equation for `insSet`. -/
theorem insSet_def (X : Submodule F (Fin n → F)) (I : Finset (Fin n)) :
    insSet X I = insList X (I.sort (· ≤ ·)) := by unfold insSet; rfl

@[simp] theorem delSet_empty (X : Submodule F (Fin n → F)) : delSet X ∅ = X := by
  rw [delSet_def, Finset.sort_empty, delList_nil]

@[simp] theorem insSet_empty (X : Submodule F (Fin n → F)) : insSet X ∅ = X := by
  rw [insSet_def, Finset.sort_empty, insList_nil]

@[simp] theorem delSet_singleton (X : Submodule F (Fin n → F)) (j : Fin n) :
    delSet X {j} = delSubspace X j := by
  rw [delSet_def, Finset.sort_singleton, delList_cons, delList_nil]

@[simp] theorem insSet_singleton (X : Submodule F (Fin n → F)) (j : Fin n) :
    insSet X {j} = insSubspace X j := by
  rw [insSet_def, Finset.sort_singleton, insList_cons, insList_nil]

/-- Peeling the minimum element `j` from `delSet X (insert j J)`. -/
theorem delSet_insert_min (X : Submodule F (Fin n → F)) {j : Fin n} {J : Finset (Fin n)}
    (hmin : ∀ i ∈ J, j < i) : delSet X (insert j J) = delSet (delSubspace X j) J := by
  rw [delSet_def, Finset.sort_insert (· ≤ ·) (fun i hi ↦ (hmin i hi).le)
    (fun hj ↦ (hmin j hj).false), delList_cons, ← delSet_def]

/-- Peeling the minimum element `j` from `insSet X (insert j I)`. -/
theorem insSet_insert_min (X : Submodule F (Fin n → F)) {j : Fin n} {I : Finset (Fin n)}
    (hmin : ∀ i ∈ I, j < i) : insSet X (insert j I) = insSubspace (insSet X I) j := by
  rw [insSet_def, Finset.sort_insert (· ≤ ·) (fun i hi ↦ (hmin i hi).le)
    (fun hj ↦ (hmin j hj).false), insList_cons, ← insSet_def]

/-- Peeling the minimum element from `delSet X J` when `J` is nonempty. -/
theorem delSet_erase_min (X : Submodule F (Fin n → F)) {J : Finset (Fin n)} (hJ : J.Nonempty) :
    delSet X J = delSet (delSubspace X (J.min' hJ)) (J.erase (J.min' hJ)) := by
  have hmin : ∀ i ∈ J.erase (J.min' hJ), J.min' hJ < i := fun i hi ↦
    lt_of_le_of_ne (J.min'_le i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi).symm
  conv_lhs => rw [← Finset.insert_erase (J.min'_mem hJ)]
  exact delSet_insert_min X hmin

/-- Peeling the minimum element from `insSet X I` when `I` is nonempty. -/
theorem insSet_erase_min (X : Submodule F (Fin n → F)) {I : Finset (Fin n)} (hI : I.Nonempty) :
    insSet X I = insSubspace (insSet X (I.erase (I.min' hI))) (I.min' hI) := by
  have hmin : ∀ i ∈ I.erase (I.min' hI), I.min' hI < i := fun i hi ↦
    lt_of_le_of_ne (I.min'_le i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi).symm
  conv_lhs => rw [← Finset.insert_erase (I.min'_mem hI)]
  exact insSet_insert_min X hmin

private theorem delList_invariants :
    ∀ (js : List (Fin n)) (X : Submodule F (Fin n → F)),
      js.Nodup → (∀ j ∈ js, j ∈ subsetCols X) →
      delList X js ≤ X ∧
      leftPivots (delList X js) = leftPivots X \ js.toFinset ∧
      psiPath (delList X js) = psiPath X ∧
      setCols (delList X js) = setCols X ∧
      subsetCols (delList X js) = subsetCols X \ js.toFinset ∧
      insList (delList X js) js = X
  | [], X, _, _ => ⟨le_rfl, by simp, rfl, rfl, by simp, rfl⟩
  | j :: js, X, hnodup, hsub => by
    rw [List.nodup_cons] at hnodup
    have hj : j ∈ subsetCols X := hsub j List.mem_cons_self
    have hsub' : ∀ a ∈ js, a ∈ subsetCols (delSubspace X j) := fun a ha ↦ by
      rw [subsetCols_delSubspace hj, Finset.mem_erase]
      exact ⟨fun h ↦ hnodup.1 (h ▸ ha), hsub a (List.mem_cons_of_mem _ ha)⟩
    obtain ⟨hle, hL, hpsi, hset, hss, hinv⟩ :=
      delList_invariants js (delSubspace X j) hnodup.2 hsub'
    refine ⟨hle.trans (delSubspace_le hj), ?_, ?_, ?_, ?_, ?_⟩
    · rw [delList_cons, hL, leftPivots_delSubspace hj, List.toFinset_cons]
      ext c; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
    · rw [delList_cons, hpsi, psiPath_delSubspace hj]
    · rw [delList_cons, hset, setCols_delSubspace hj]
    · rw [delList_cons, hss, subsetCols_delSubspace hj, List.toFinset_cons]
      ext c; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
    · rw [delList_cons, insList_cons, hinv, insSubspace_delSubspace hj]

private theorem insList_invariants :
    ∀ (js : List (Fin n)) (X : Submodule F (Fin n → F)),
      js.Nodup → (∀ j ∈ js, j ∈ setCols X \ subsetCols X) →
      X ≤ insList X js ∧
      leftPivots (insList X js) = leftPivots X ∪ js.toFinset ∧
      psiPath (insList X js) = psiPath X ∧
      setCols (insList X js) = setCols X ∧
      subsetCols (insList X js) = subsetCols X ∪ js.toFinset ∧
      delList (insList X js) js = X
  | [], X, _, _ => ⟨le_rfl, by simp, rfl, rfl, by simp, rfl⟩
  | j :: js, X, hnodup, hsub => by
    rw [List.nodup_cons] at hnodup
    have hj : j ∈ setCols X \ subsetCols X := hsub j List.mem_cons_self
    have hsub' : ∀ a ∈ js, a ∈ setCols X \ subsetCols X :=
      fun a ha ↦ hsub a (List.mem_cons_of_mem _ ha)
    obtain ⟨hle, hL, hpsi, hset, hss, hinv⟩ := insList_invariants js X hnodup.2 hsub'
    have hj_Y : j ∈ setCols (insList X js) \ subsetCols (insList X js) := by
      rw [hset, hss, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
      have hj' := Finset.mem_sdiff.mp hj
      exact ⟨hj'.1, fun h ↦ h.elim hj'.2 hnodup.1⟩
    refine ⟨hle.trans (le_insSubspace hj_Y), ?_, ?_, ?_, ?_, ?_⟩
    · rw [insList_cons, leftPivots_insSubspace hj_Y, hL, List.toFinset_cons]
      ext c; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    · rw [insList_cons, psiPath_insSubspace hj_Y, hpsi]
    · rw [insList_cons, setCols_insSubspace hj_Y, hset]
    · rw [insList_cons, subsetCols_insSubspace hj_Y, hss, List.toFinset_cons]
      ext c; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    · rw [insList_cons, delList_cons, delSubspace_insSubspace hj_Y, hinv]

private theorem delSet_list_hyp {X : Submodule F (Fin n → F)} {J : Finset (Fin n)}
    (hJ : J ⊆ subsetCols X) :
    (J.sort (· ≤ ·)).Nodup ∧ ∀ j ∈ J.sort (· ≤ ·), j ∈ subsetCols X :=
  ⟨J.sort_nodup _, fun _ hj ↦ hJ ((J.mem_sort _).mp hj)⟩

private theorem insSet_list_hyp {X : Submodule F (Fin n → F)} {I : Finset (Fin n)}
    (hI : I ⊆ setCols X \ subsetCols X) :
    (I.sort (· ≤ ·)).Nodup ∧ ∀ j ∈ I.sort (· ≤ ·), j ∈ setCols X \ subsetCols X :=
  ⟨I.sort_nodup _, fun _ hj ↦ hI ((I.mem_sort _).mp hj)⟩

/-- Multi-column deletion of `J ⊆ subsetCols X` produces a subspace of `X`. -/
theorem delSet_le {X : Submodule F (Fin n → F)} {J : Finset (Fin n)} (hJ : J ⊆ subsetCols X) :
    delSet X J ≤ X :=
  (delList_invariants (J.sort (· ≤ ·)) X (delSet_list_hyp hJ).1 (delSet_list_hyp hJ).2).1

/-- `leftPivots` after deleting `J ⊆ subsetCols X` equals `leftPivots X \ J`. -/
theorem leftPivots_delSet {X : Submodule F (Fin n → F)} {J : Finset (Fin n)}
    (hJ : J ⊆ subsetCols X) : leftPivots (delSet X J) = leftPivots X \ J := by
  have h := (delList_invariants (J.sort (· ≤ ·)) X (delSet_list_hyp hJ).1
    (delSet_list_hyp hJ).2).2.1
  rwa [Finset.sort_toFinset] at h

/-- Multi-column deletion of `J ⊆ subsetCols X` preserves `psiPath`. -/
theorem psiPath_delSet {X : Submodule F (Fin n → F)} {J : Finset (Fin n)}
    (hJ : J ⊆ subsetCols X) : psiPath (delSet X J) = psiPath X :=
  (delList_invariants (J.sort (· ≤ ·)) X (delSet_list_hyp hJ).1 (delSet_list_hyp hJ).2).2.2.1

/-- Multi-column deletion of `J ⊆ subsetCols X` preserves `psiStep`. -/
theorem psiStep_delSet {X : Submodule F (Fin n → F)} {J : Finset (Fin n)}
    (hJ : J ⊆ subsetCols X) : psiStep (delSet X J) = psiStep X := by
  rw [← psiPath_step (delSet X J), psiPath_delSet hJ, psiPath_step]

/-- Multi-column deletion of `J ⊆ subsetCols X` preserves `setCols`. -/
theorem setCols_delSet {X : Submodule F (Fin n → F)} {J : Finset (Fin n)}
    (hJ : J ⊆ subsetCols X) : setCols (delSet X J) = setCols X :=
  (delList_invariants (J.sort (· ≤ ·)) X (delSet_list_hyp hJ).1 (delSet_list_hyp hJ).2).2.2.2.1

/-- `subsetCols` after deleting `J ⊆ subsetCols X` equals `subsetCols X \ J`. -/
theorem subsetCols_delSet {X : Submodule F (Fin n → F)} {J : Finset (Fin n)}
    (hJ : J ⊆ subsetCols X) : subsetCols (delSet X J) = subsetCols X \ J := by
  have h := (delList_invariants (J.sort (· ≤ ·)) X (delSet_list_hyp hJ).1
    (delSet_list_hyp hJ).2).2.2.2.2.1
  rwa [Finset.sort_toFinset] at h

/-- Dimension formula `finrank (delSet X J) = finrank X - J.card` for `J ⊆ subsetCols X`. -/
theorem finrank_delSet {X : Submodule F (Fin n → F)} {J : Finset (Fin n)}
    (hJ : J ⊆ subsetCols X) : Module.finrank F (delSet X J) = Module.finrank F X - J.card := by
  rw [← card_leftPivots_eq_finrank, ← card_leftPivots_eq_finrank, leftPivots_delSet hJ,
    Finset.card_sdiff_of_subset (hJ.trans Finset.inter_subset_right)]

/-- Deleting all columns in `subsetCols X` yields a primary subspace. -/
theorem isPrimary_delSet_subsetCols (X : Submodule F (Fin n → F)) :
    IsPrimary (delSet X (subsetCols X)) := by
  rw [isPrimary_iff_subsetCols_empty, subsetCols_delSet Finset.Subset.rfl, Finset.sdiff_self]

/-- Multi-column insertion of `I ⊆ setCols X \ subsetCols X` produces a superspace of `X`. -/
theorem le_insSet {X : Submodule F (Fin n → F)} {I : Finset (Fin n)}
    (hI : I ⊆ setCols X \ subsetCols X) : X ≤ insSet X I :=
  (insList_invariants (I.sort (· ≤ ·)) X (insSet_list_hyp hI).1 (insSet_list_hyp hI).2).1

/-- `leftPivots` after inserting `I ⊆ setCols X \ subsetCols X` equals `leftPivots X ∪ I`. -/
theorem leftPivots_insSet {X : Submodule F (Fin n → F)} {I : Finset (Fin n)}
    (hI : I ⊆ setCols X \ subsetCols X) : leftPivots (insSet X I) = leftPivots X ∪ I := by
  have h := (insList_invariants (I.sort (· ≤ ·)) X (insSet_list_hyp hI).1
    (insSet_list_hyp hI).2).2.1
  rwa [Finset.sort_toFinset] at h

/-- Multi-column insertion of `I ⊆ setCols X \ subsetCols X` preserves `psiPath`. -/
theorem psiPath_insSet {X : Submodule F (Fin n → F)} {I : Finset (Fin n)}
    (hI : I ⊆ setCols X \ subsetCols X) : psiPath (insSet X I) = psiPath X :=
  (insList_invariants (I.sort (· ≤ ·)) X (insSet_list_hyp hI).1 (insSet_list_hyp hI).2).2.2.1

/-- Multi-column insertion of `I ⊆ setCols X \ subsetCols X` preserves `psiStep`. -/
theorem psiStep_insSet {X : Submodule F (Fin n → F)} {I : Finset (Fin n)}
    (hI : I ⊆ setCols X \ subsetCols X) : psiStep (insSet X I) = psiStep X := by
  rw [← psiPath_step (insSet X I), psiPath_insSet hI, psiPath_step]

/-- Multi-column insertion of `I ⊆ setCols X \ subsetCols X` preserves `setCols`. -/
theorem setCols_insSet {X : Submodule F (Fin n → F)} {I : Finset (Fin n)}
    (hI : I ⊆ setCols X \ subsetCols X) : setCols (insSet X I) = setCols X :=
  (insList_invariants (I.sort (· ≤ ·)) X (insSet_list_hyp hI).1 (insSet_list_hyp hI).2).2.2.2.1

/-- `subsetCols` after inserting `I ⊆ setCols X \ subsetCols X` equals `subsetCols X ∪ I`. -/
theorem subsetCols_insSet {X : Submodule F (Fin n → F)} {I : Finset (Fin n)}
    (hI : I ⊆ setCols X \ subsetCols X) : subsetCols (insSet X I) = subsetCols X ∪ I := by
  have h := (insList_invariants (I.sort (· ≤ ·)) X (insSet_list_hyp hI).1
    (insSet_list_hyp hI).2).2.2.2.2.1
  rwa [Finset.sort_toFinset] at h

/-- Dimension formula `finrank (insSet X I) = finrank X + I.card`. -/
theorem finrank_insSet {X : Submodule F (Fin n → F)} {I : Finset (Fin n)}
    (hI : I ⊆ setCols X \ subsetCols X) :
    Module.finrank F (insSet X I) = Module.finrank F X + I.card := by
  have hdisj : Disjoint (leftPivots X) I := Finset.disjoint_left.mpr fun _ hjL hjI ↦ by
    have hmem := Finset.mem_sdiff.mp (hI hjI)
    exact hmem.2 (Finset.mem_inter.mpr ⟨hmem.1, hjL⟩)
  rw [← card_leftPivots_eq_finrank, ← card_leftPivots_eq_finrank, leftPivots_insSet hI,
    Finset.card_union_of_disjoint hdisj]

/-- Deleting `J ⊆ subsetCols X` then inserting `J` recovers `X`. -/
theorem insSet_delSet {X : Submodule F (Fin n → F)} {J : Finset (Fin n)}
    (hJ : J ⊆ subsetCols X) : insSet (delSet X J) J = X :=
  (delList_invariants (J.sort (· ≤ ·)) X (delSet_list_hyp hJ).1
    (delSet_list_hyp hJ).2).2.2.2.2.2

/-- Inserting `I ⊆ setCols X \ subsetCols X` then deleting `I` recovers `X`. -/
theorem delSet_insSet {X : Submodule F (Fin n → F)} {I : Finset (Fin n)}
    (hI : I ⊆ setCols X \ subsetCols X) : delSet (insSet X I) I = X :=
  (insList_invariants (I.sort (· ≤ ·)) X (insSet_list_hyp hI).1
    (insSet_list_hyp hI).2).2.2.2.2.2

end MultiColumn

/-! ### Lemma 3.12 and Iterated Section Preservation -/

section Lemma312

private theorem vecMul_eq_zero_of_tailCol {F : Type*} [Semiring F] {k₁ k₂ n : ℕ} {i j : Fin n}
    (hlt : j < i) {M₁ : Matrix (Fin k₁) (Fin (n - 1 - j.val)) F}
    {M₂ : Matrix (Fin k₂) (Fin (n - 1 - i.val)) F} {α₁ : Fin k₁ → F} {α₂ : Fin k₂ → F}
    (hmatch : ∀ d c', tailCol j c' = tailCol i d → (α₁ ᵥ* M₁) c' = (α₂ ᵥ* M₂) d)
    (hM₁ : α₁ ᵥ* M₁ = 0) : α₂ ᵥ* M₂ = 0 := by
  ext d; obtain ⟨c', hc'⟩ := (lt_iff_exists_tailCol j (tailCol i d)).mp (hlt.trans (lt_tailCol i d))
  rw [← hmatch d c' hc']; exact congrFun hM₁ c'

/-- For `j < i`, inserting an inessential nonpivotal column `i` leaves columns `< i` of the first
`sectionRows M j` rows unchanged. -/
theorem insMatrix_apply_of_lt_col {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ r, M r ≠ 0) {i j : Fin n}
    (hnpiv : ¬ IsPivotCol M i) (hness : ¬ IsEssential M i) (hlt : j < i)
    (u : Fin (sectionRows M j)) {col : Fin n} (hcol : col < i) :
    insMatrix M i ⟨u.val, Nat.lt_succ_of_lt (lt_of_lt_of_le u.isLt (sectionRows_le M j))⟩ col =
      M (u.castLE (sectionRows_le M j)) col := by
  have hu_lt := lt_of_lt_of_le u.isLt (sectionRows_mono hM.isRowEchelon hM0 hlt.le)
  rw [insMatrix_apply_lt hM hM0 hnpiv hness hu_lt col, insNewRow_apply_lt M hcol, mul_zero,
    sub_zero]; rfl

/-- For `j < i`, deleting an inessential pivotal column `i` leaves columns `< i` of the first
`sectionRows M j` rows unchanged. -/
theorem delMatrix_apply_of_lt_col {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ r, M r ≠ 0) {i j : Fin n}
    (hpiv : IsPivotCol M i) (hness : ¬ IsEssential M i) {r₀ : Fin k} (hr₀ : M.IsLeadingEntry r₀ i)
    (hlt : j < i) (u : Fin (sectionRows M j)) {col : Fin n} (hcol : col < i) :
    delMatrix M i ⟨u.val, by
      have := u.isLt; have := sectionRows_le_of_lt_isLeadingEntry hM.isRowEchelon hM0 hr₀ hlt
      have := r₀.isLt; omega⟩ col = M (u.castLE (sectionRows_le M j)) col := by
  have hu_lt :=
    lt_of_lt_of_le u.isLt (sectionRows_le_of_lt_isLeadingEntry hM.isRowEchelon hM0 hr₀ hlt)
  rw [delMatrix_apply_lt hM hM0 hpiv hness hr₀ hu_lt col, hr₀.1 col hcol, mul_zero, add_zero]; rfl

/-- Left-kernel relation equivalence: for `j < i` with `i` inessential nonpivotal,
`sectionMatrix M j` and `sectionMatrix (insMatrix M i) j` satisfy the same row linear relations. -/
theorem forall_vecMul_eq_zero_iff_sectionMatrix_insMatrix_of_lt {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ r, M r ≠ 0) {i j : Fin n}
    (hnpiv : ¬ IsPivotCol M i) (hness : ¬ IsEssential M i) (hlt : j < i) :
    ∀ α : Fin (sectionRows M j) → F,
      α ᵥ* sectionMatrix M j = 0 ↔
        α ᵥ* ((sectionMatrix (insMatrix M i) j).submatrix
          (Fin.cast (sectionRows_insMatrix_of_lt hM hM0 hnpiv hness hlt).symm) id) = 0 := by
  have hm := sectionRows_insMatrix_of_lt hM hM0 hnpiv hness hlt
  have hle : sectionRows M j ≤ sectionRows M i := sectionRows_mono hM.isRowEchelon hM0 hlt.le
  let r₀ : Fin (k + 1) := ⟨sectionRows M i, Nat.lt_succ_of_le (sectionRows_le M i)⟩
  let N := sectionMatrix M j
  let N' := (sectionMatrix (insMatrix M i) j).submatrix (Fin.cast hm.symm) id
  let N_i := sectionMatrix M i; let N_i' := delTopN (insMatrix M i) i r₀
  intro α
  let α_ext : Fin (sectionRows M i) → F :=
    fun r ↦ if hr : r.val < sectionRows M j then α ⟨r.val, hr⟩ else 0
  have hsum_gt : ∀ (d : Fin (n - 1 - i.val)) (c' : Fin (n - 1 - j.val)),
      tailCol j c' = tailCol i d →
      (α ᵥ* N) c' = (α_ext ᵥ* N_i) d ∧ (α ᵥ* N') c' = (α_ext ᵥ* N_i') d := fun d c' hc' ↦ by
    refine ⟨?_, ?_⟩ <;>
    · change dotProduct α _ = dotProduct α_ext _; rw [dotProduct_extendZero hle]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [N, N', N_i, N_i', Matrix.submatrix_apply, id_eq, sectionMatrix_apply,
        delTopN_apply, hc']; rfl
  have hcol_lt : ∀ c' : Fin (n - 1 - j.val), tailCol j c' < i →
      (α ᵥ* N') c' = (α ᵥ* N) c' := fun c' hc' ↦ by
    change ∑ u : Fin (sectionRows M j), α u * N' u c' = ∑ u : Fin (sectionRows M j), α u * N u c'
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [N', N, Matrix.submatrix_apply, id_eq, sectionMatrix_apply]
    exact congrArg (α u * ·) (insMatrix_apply_of_lt_col hM hM0 hnpiv hness hlt u hc')
  have hcol_eq' : ∀ c' : Fin (n - 1 - j.val), tailCol j c' = i → (α ᵥ* N') c' = 0 := fun c' hc' ↦ by
    change ∑ u : Fin (sectionRows M j), α u * N' u c' = 0
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hu_lt : u.val < sectionRows M i := lt_of_lt_of_le u.isLt hle
    simp only [N', Matrix.submatrix_apply, id_eq, sectionMatrix_apply, hc']
    change α u * insMatrix M i
      ⟨u.val, Nat.lt_succ_of_lt (lt_of_lt_of_le u.isLt (sectionRows_le M j))⟩ i = 0
    rw [insMatrix_apply_lt hM hM0 hnpiv hness hu_lt i, insNewRow_apply_eq M i, mul_one,
      sectionCol_apply, Fin.castLE_mk, sub_self, mul_zero]
  have hrel_i := forall_vecMul_eq_zero_iff_insMatrix hM hM0 hnpiv hness α_ext
  constructor
  · intro hN
    have hNi' := hrel_i.mp (vecMul_eq_zero_of_tailCol hlt (fun d c' hc ↦ (hsum_gt d c' hc).1) hN)
    ext c'; rcases lt_trichotomy (tailCol j c') i with hlt' | heq' | hgt'
    · rw [hcol_lt c' hlt']; exact congrFun hN c'
    · exact hcol_eq' c' heq'
    · obtain ⟨d, hd⟩ := (lt_iff_exists_tailCol i (tailCol j c')).mp hgt'
      rw [(hsum_gt d c' hd.symm).2]; exact congrFun hNi' d
  · intro hN'
    have hNi := hrel_i.mpr (vecMul_eq_zero_of_tailCol hlt (fun d c' hc ↦ (hsum_gt d c' hc).2) hN')
    obtain ⟨x, hx⟩ := not_not.mp ((isEssential_iff_of_not_isPivotCol hnpiv).not.mp hness)
    change N_i *ᵥ x = sectionCol M i at hx
    ext c'; rcases lt_trichotomy (tailCol j c') i with hlt' | heq' | hgt'
    · rw [← hcol_lt c' hlt']; exact congrFun hN' c'
    · change ∑ u : Fin (sectionRows M j), α u * M (u.castLE (sectionRows_le M j))
          (tailCol j c') = 0
      simp_rw [heq']
      have hdot : (∑ u : Fin (sectionRows M j), α u * M (u.castLE (sectionRows_le M j)) i) =
          dotProduct α_ext (sectionCol M i) := by rw [dotProduct_extendZero hle]; rfl
      rw [hdot, ← hx, Matrix.dotProduct_mulVec, hNi, zero_dotProduct]
    · obtain ⟨d, hd⟩ := (lt_iff_exists_tailCol i (tailCol j c')).mp hgt'
      rw [(hsum_gt d c' hd.symm).1]; exact congrFun hNi d

/-- For `j < i` with `i` inessential nonpivotal, `lexBasisIndices` of
`sectionMatrix (insMatrix M i) j` equals `lexBasisIndices (sectionMatrix M j)` (along `Fin.cast`).
-/
theorem lexBasisIndices_sectionMatrix_insMatrix_of_lt {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ r, M r ≠ 0) {i j : Fin n}
    (hnpiv : ¬ IsPivotCol M i) (hness : ¬ IsEssential M i) (hlt : j < i) :
    (lexBasisIndices (sectionMatrix (insMatrix M i) j)).map
        ⟨Fin.cast (sectionRows_insMatrix_of_lt hM hM0 hnpiv hness hlt), Fin.cast_injective _⟩ =
      lexBasisIndices (sectionMatrix M j) :=
  lexBasisIndices_map_cast_of_forall_vecMul_eq_zero_iff
    (sectionRows_insMatrix_of_lt hM hM0 hnpiv hness hlt)
    (forall_vecMul_eq_zero_iff_sectionMatrix_insMatrix_of_lt hM hM0 hnpiv hness hlt)

/-- Submatrix form: for `j < i` with `i` inessential nonpivotal, `lexBasisIndices` of the cast
of `sectionMatrix (insMatrix M i) j` equals `lexBasisIndices (sectionMatrix M j)`. -/
theorem lexBasisIndices_sectionMatrix_insMatrix_submatrix_of_lt {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ r, M r ≠ 0) {i j : Fin n}
    (hnpiv : ¬ IsPivotCol M i) (hness : ¬ IsEssential M i) (hlt : j < i) :
    lexBasisIndices ((sectionMatrix (insMatrix M i) j).submatrix
        (Fin.cast (sectionRows_insMatrix_of_lt hM hM0 hnpiv hness hlt).symm) id) =
      lexBasisIndices (sectionMatrix M j) :=
  lexBasisIndices_eq_of_forall_vecMul_eq_zero_iff
    (forall_vecMul_eq_zero_iff_sectionMatrix_insMatrix_of_lt hM hM0 hnpiv hness hlt)

/-- For `j < i` with `i` inessential nonpivotal, a subset of row indices gives linearly
independent rows in `sectionMatrix M j` iff it gives linearly independent rows in the cast of
`sectionMatrix (insMatrix M i) j`. -/
theorem linearIndependent_rows_sectionMatrix_insMatrix_of_lt_iff {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ r, M r ≠ 0) {i j : Fin n}
    (hnpiv : ¬ IsPivotCol M i) (hness : ¬ IsEssential M i) (hlt : j < i)
    (S : Finset (Fin (sectionRows M j))) :
    LinearIndependent F (fun u : S ↦ sectionMatrix M j u.1) ↔
      LinearIndependent F (fun u : S ↦ ((sectionMatrix (insMatrix M i) j).submatrix
        (Fin.cast (sectionRows_insMatrix_of_lt hM hM0 hnpiv hness hlt).symm) id) u.1) :=
  linearIndependent_rows_iff_of_forall_vecMul_eq_zero_iff
    (forall_vecMul_eq_zero_iff_sectionMatrix_insMatrix_of_lt hM hM0 hnpiv hness hlt) S

/-- Left-kernel relation equivalence: for `j < i` with `i` inessential pivotal,
`sectionMatrix M j` and `sectionMatrix (delMatrix M i) j` satisfy the same row linear relations. -/
theorem forall_vecMul_eq_zero_iff_sectionMatrix_delMatrix_of_lt {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ r, M r ≠ 0) {i j : Fin n}
    (hpiv : IsPivotCol M i) (hness : ¬ IsEssential M i) (hlt : j < i) :
    ∀ α : Fin (sectionRows M j) → F,
      α ᵥ* sectionMatrix M j = 0 ↔
        α ᵥ* ((sectionMatrix (delMatrix M i) j).submatrix
          (Fin.cast (sectionRows_delMatrix_of_lt hM hM0 hpiv hness
            hpiv.choose_spec hlt).symm) id) = 0 := by
  have hr₀ := hpiv.choose_spec; let r₀ := hpiv.choose
  have hm := sectionRows_delMatrix_of_lt hM hM0 hpiv hness hr₀ hlt
  have hle : sectionRows M j ≤ r₀.val :=
    sectionRows_le_of_lt_isLeadingEntry hM.isRowEchelon hM0 hr₀ hlt
  have hm_i : sectionRows (delMatrix M i) i = r₀.val :=
    sectionRows_delMatrix_eq hM hM0 hpiv hness hr₀
  let N := sectionMatrix M j
  let N' := (sectionMatrix (delMatrix M i) j).submatrix (Fin.cast hm.symm) id
  let N_i := delTopN M i r₀
  let N_i' := (sectionMatrix (delMatrix M i) i).submatrix (Fin.cast hm_i.symm) id
  intro α
  let α_ext : Fin r₀.val → F :=
    fun r ↦ if hr : r.val < sectionRows M j then α ⟨r.val, hr⟩ else 0
  have hsum_gt : ∀ (d : Fin (n - 1 - i.val)) (c' : Fin (n - 1 - j.val)),
      tailCol j c' = tailCol i d →
      (α ᵥ* N) c' = (α_ext ᵥ* N_i) d ∧ (α ᵥ* N') c' = (α_ext ᵥ* N_i') d := fun d c' hc' ↦ by
    refine ⟨?_, ?_⟩ <;>
    · change dotProduct α _ = dotProduct α_ext _; rw [dotProduct_extendZero hle]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [N, N', N_i, N_i', Matrix.submatrix_apply, id_eq, sectionMatrix_apply,
        delTopN_apply, hc']; rfl
  have hcol_lt : ∀ c' : Fin (n - 1 - j.val), tailCol j c' < i →
      (α ᵥ* N') c' = (α ᵥ* N) c' := fun c' hc' ↦ by
    change ∑ u : Fin (sectionRows M j), α u * N' u c' = ∑ u : Fin (sectionRows M j), α u * N u c'
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [N', N, Matrix.submatrix_apply, id_eq, sectionMatrix_apply]
    exact congrArg (α u * ·) (delMatrix_apply_of_lt_col hM hM0 hpiv hness hr₀ hlt u hc')
  have hcol_eq : ∀ c' : Fin (n - 1 - j.val), tailCol j c' = i → (α ᵥ* N) c' = 0 := fun c' hc' ↦ by
    change ∑ u : Fin (sectionRows M j), α u * N u c' = 0
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hne : u.castLE (sectionRows_le M j) ≠ r₀ :=
      Fin.ne_of_lt (Fin.mk_lt_mk.mpr (lt_of_lt_of_le u.isLt hle))
    simp only [N, sectionMatrix_apply, hc']
    rw [hM.eq_zero_of_ne_of_isLeadingEntry hne hr₀, mul_zero]
  have hrel_i := del_forall_vecMul_eq_zero_iff_topN hM hM0 hpiv hness hr₀ α_ext
  constructor
  · intro hN
    have hNi' := hrel_i.mp (vecMul_eq_zero_of_tailCol hlt (fun d c' hc ↦ (hsum_gt d c' hc).1) hN)
    have hnpiv' := not_isPivotCol_delMatrix hM hM0 hpiv hness
    have hness' := not_isEssential_delMatrix hM hM0 hpiv hness
    obtain ⟨x, hx⟩ := not_not.mp ((isEssential_iff_of_not_isPivotCol hnpiv').not.mp hness')
    change sectionMatrix (delMatrix M i) i *ᵥ x = sectionCol (delMatrix M i) i at hx
    have hx' : N_i' *ᵥ x = sectionCol (delMatrix M i) i ∘ Fin.cast hm_i.symm := by
      ext r; change (sectionMatrix (delMatrix M i) i *ᵥ x) (r.cast hm_i.symm) = _; rw [hx]; rfl
    ext c'; rcases lt_trichotomy (tailCol j c') i with hlt' | heq' | hgt'
    · rw [hcol_lt c' hlt']; exact congrFun hN c'
    · change ∑ u : Fin (sectionRows M j), α u * delMatrix M i
          ((u.cast hm.symm).castLE (sectionRows_le (delMatrix M i) j)) (tailCol j c') = 0
      have hdot : (∑ u : Fin (sectionRows M j), α u * delMatrix M i
            ((u.cast hm.symm).castLE (sectionRows_le (delMatrix M i) j)) (tailCol j c')) =
          dotProduct α_ext (sectionCol (delMatrix M i) i ∘ Fin.cast hm_i.symm) := by
        rw [dotProduct_extendZero hle]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 1; simp only [Function.comp_apply, sectionCol_apply, heq']; rfl
      rw [hdot, ← hx', Matrix.dotProduct_mulVec, hNi', zero_dotProduct]
    · obtain ⟨d, hd⟩ := (lt_iff_exists_tailCol i (tailCol j c')).mp hgt'
      rw [(hsum_gt d c' hd.symm).2]; exact congrFun hNi' d
  · intro hN'
    have hNi := hrel_i.mpr (vecMul_eq_zero_of_tailCol hlt (fun d c' hc ↦ (hsum_gt d c' hc).2) hN')
    ext c'; rcases lt_trichotomy (tailCol j c') i with hlt' | heq' | hgt'
    · rw [← hcol_lt c' hlt']; exact congrFun hN' c'
    · exact hcol_eq c' heq'
    · obtain ⟨d, hd⟩ := (lt_iff_exists_tailCol i (tailCol j c')).mp hgt'
      rw [(hsum_gt d c' hd.symm).1]; exact congrFun hNi d

/-- For `j < i` with `i` inessential pivotal, `lexBasisIndices` of
`sectionMatrix (delMatrix M i) j` equals `lexBasisIndices (sectionMatrix M j)` (along `Fin.cast`).
-/
theorem lexBasisIndices_sectionMatrix_delMatrix_of_lt {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ r, M r ≠ 0) {i j : Fin n}
    (hpiv : IsPivotCol M i) (hness : ¬ IsEssential M i) (hlt : j < i) :
    (lexBasisIndices (sectionMatrix (delMatrix M i) j)).map
        ⟨Fin.cast (sectionRows_delMatrix_of_lt hM hM0 hpiv hness hpiv.choose_spec hlt),
          Fin.cast_injective _⟩ =
      lexBasisIndices (sectionMatrix M j) :=
  lexBasisIndices_map_cast_of_forall_vecMul_eq_zero_iff
    (sectionRows_delMatrix_of_lt hM hM0 hpiv hness hpiv.choose_spec hlt)
    (forall_vecMul_eq_zero_iff_sectionMatrix_delMatrix_of_lt hM hM0 hpiv hness hlt)

/-- Submatrix form: for `j < i` with `i` inessential pivotal, `lexBasisIndices` of the cast of
`sectionMatrix (delMatrix M i) j` equals `lexBasisIndices (sectionMatrix M j)`. -/
theorem lexBasisIndices_sectionMatrix_delMatrix_submatrix_of_lt {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ r, M r ≠ 0) {i j : Fin n}
    (hpiv : IsPivotCol M i) (hness : ¬ IsEssential M i) (hlt : j < i) :
    lexBasisIndices ((sectionMatrix (delMatrix M i) j).submatrix
        (Fin.cast (sectionRows_delMatrix_of_lt hM hM0 hpiv hness
          hpiv.choose_spec hlt).symm) id) =
      lexBasisIndices (sectionMatrix M j) :=
  lexBasisIndices_eq_of_forall_vecMul_eq_zero_iff
    (forall_vecMul_eq_zero_iff_sectionMatrix_delMatrix_of_lt hM hM0 hpiv hness hlt)

/-- For `j < i` with `i` inessential pivotal, a subset of row indices gives linearly independent
rows in `sectionMatrix M j` iff it gives linearly independent rows in the cast of
`sectionMatrix (delMatrix M i) j`. -/
theorem linearIndependent_rows_sectionMatrix_delMatrix_of_lt_iff {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ r, M r ≠ 0) {i j : Fin n}
    (hpiv : IsPivotCol M i) (hness : ¬ IsEssential M i) (hlt : j < i)
    (S : Finset (Fin (sectionRows M j))) :
    LinearIndependent F (fun u : S ↦ sectionMatrix M j u.1) ↔
      LinearIndependent F (fun u : S ↦ ((sectionMatrix (delMatrix M i) j).submatrix
        (Fin.cast (sectionRows_delMatrix_of_lt hM hM0 hpiv hness
          hpiv.choose_spec hlt).symm) id) u.1) :=
  linearIndependent_rows_iff_of_forall_vecMul_eq_zero_iff
    (forall_vecMul_eq_zero_iff_sectionMatrix_delMatrix_of_lt hM hM0 hpiv hness hlt) S

section SubspaceSectionInvariance

variable {F : Type*} [Field F] {n : ℕ}

/-- Inserting `i ∈ setCols X \ subsetCols X` with `j < i` preserves `sectionRows` at `j`. -/
theorem sectionRows_rrefOfSubspace_insSubspace_of_lt {X : Submodule F (Fin n → F)} {i j : Fin n}
    (hi : i ∈ setCols X \ subsetCols X) (hlt : j < i) :
    sectionRows (rrefOfSubspace (insSubspace X i)) j = sectionRows (rrefOfSubspace X) j := by
  obtain ⟨hnpiv, hness⟩ := (mem_setCols_sdiff_subsetCols_iff_rref X i).mp hi
  rw [rrefOfSubspace_insSubspace hi, sectionRows_submatrix_cast,
    sectionRows_insMatrix_of_lt (isReducedRowEchelon_rrefOfSubspace X)
      (row_ne_zero_rrefOfSubspace X) hnpiv hness hlt]

/-- Inserting `i ∈ setCols X \ subsetCols X` preserves entries of `rrefOfSubspace` in columns `< i`
above row `sectionRows _ j` (for `j < i`). -/
theorem rrefOfSubspace_insSubspace_apply_of_lt_col {X : Submodule F (Fin n → F)} {i j : Fin n}
    (hi : i ∈ setCols X \ subsetCols X) (hlt : j < i)
    (u : Fin (sectionRows (rrefOfSubspace (insSubspace X i)) j)) {col : Fin n} (hcol : col < i) :
    rrefOfSubspace (insSubspace X i) (u.castLE (sectionRows_le _ j)) col =
      rrefOfSubspace X
        ((u.cast (sectionRows_rrefOfSubspace_insSubspace_of_lt hi hlt)).castLE
          (sectionRows_le _ j)) col := by
  obtain ⟨hnpiv, hness⟩ := (mem_setCols_sdiff_subsetCols_iff_rref X i).mp hi
  have hm := sectionRows_rrefOfSubspace_insSubspace_of_lt hi hlt
  have hr := congrFun (congrFun (rrefOfSubspace_insSubspace hi) (u.castLE (sectionRows_le _ j))) col
  rw [hr, Matrix.submatrix_apply, id_eq]
  have hcast : (Fin.cast (finrank_insSubspace hi)) (u.castLE (sectionRows_le _ j)) =
      ⟨(u.cast hm).val, Nat.lt_succ_of_lt
        (lt_of_lt_of_le (u.cast hm).isLt (sectionRows_le (rrefOfSubspace X) j))⟩ := rfl
  rw [hcast, insMatrix_apply_of_lt_col (isReducedRowEchelon_rrefOfSubspace X)
    (row_ne_zero_rrefOfSubspace X) hnpiv hness hlt (u.cast hm) hcol]

/-- Inserting `i ∈ setCols X \ subsetCols X` with `j < i` preserves `sectionCol` at `j`. -/
theorem sectionCol_rrefOfSubspace_insSubspace_of_lt {X : Submodule F (Fin n → F)} {i j : Fin n}
    (hi : i ∈ setCols X \ subsetCols X) (hlt : j < i)
    (u : Fin (sectionRows (rrefOfSubspace (insSubspace X i)) j)) :
    sectionCol (rrefOfSubspace (insSubspace X i)) j u =
      sectionCol (rrefOfSubspace X) j
        (u.cast (sectionRows_rrefOfSubspace_insSubspace_of_lt hi hlt)) := by
  rw [sectionCol_apply, sectionCol_apply, rrefOfSubspace_insSubspace_apply_of_lt_col hi hlt u hlt]

/-- Inserting `i ∈ setCols X \ subsetCols X` with `j < i` preserves left-kernel relations of
`sectionMatrix _ j`. -/
theorem forall_vecMul_eq_zero_iff_sectionMatrix_rrefOfSubspace_insSubspace_of_lt
    {X : Submodule F (Fin n → F)} {i j : Fin n} (hi : i ∈ setCols X \ subsetCols X)
    (hlt : j < i) :
    ∀ α : Fin (sectionRows (rrefOfSubspace X) j) → F,
      α ᵥ* sectionMatrix (rrefOfSubspace X) j = 0 ↔
        α ᵥ* ((sectionMatrix (rrefOfSubspace (insSubspace X i)) j).submatrix
          (Fin.cast (sectionRows_rrefOfSubspace_insSubspace_of_lt hi hlt).symm) id) = 0 := by
  obtain ⟨hnpiv, hness⟩ := (mem_setCols_sdiff_subsetCols_iff_rref X i).mp hi
  have hsub := sectionMatrix_submatrix_eq_of_eq (finrank_insSubspace hi)
    (rrefOfSubspace_insSubspace hi) j (sectionRows_rrefOfSubspace_insSubspace_of_lt hi hlt)
    (sectionRows_insMatrix_of_lt (isReducedRowEchelon_rrefOfSubspace X)
      (row_ne_zero_rrefOfSubspace X) hnpiv hness hlt)
  intro α; rw [hsub]
  exact forall_vecMul_eq_zero_iff_sectionMatrix_insMatrix_of_lt
    (isReducedRowEchelon_rrefOfSubspace X) (row_ne_zero_rrefOfSubspace X) hnpiv hness hlt α

private abbrev SectionInv (X Y : Submodule F (Fin n → F)) (j : Fin n) : Prop :=
  ∃ hm : sectionRows (rrefOfSubspace Y) j = sectionRows (rrefOfSubspace X) j,
    (∀ (u : Fin (sectionRows (rrefOfSubspace Y) j)) (col : Fin n), col ≤ j →
      rrefOfSubspace Y (u.castLE (sectionRows_le _ j)) col =
        rrefOfSubspace X ((u.cast hm).castLE (sectionRows_le _ j)) col) ∧
    (∀ α : Fin (sectionRows (rrefOfSubspace X) j) → F,
      α ᵥ* sectionMatrix (rrefOfSubspace X) j = 0 ↔
        α ᵥ* ((sectionMatrix (rrefOfSubspace Y) j).submatrix (Fin.cast hm.symm) id) = 0)

private theorem transport_section_eq {X Y : Submodule F (Fin n → F)} (hXY : Y = X) (j : Fin n) :
    SectionInv X Y j := by
  subst hXY; exact ⟨rfl, fun _ _ _ ↦ rfl, fun _ ↦ by rw [submatrix_cast_id_rfl]⟩

private theorem trans_section_invariants {X Y Z : Submodule F (Fin n → F)} {j : Fin n}
    (hZY : SectionInv Y Z j) (hYX : SectionInv X Y j) : SectionInv X Z j := by
  obtain ⟨hm₁, happ₁, hrel₁⟩ := hZY; obtain ⟨hm₂, happ₂, hrel₂⟩ := hYX
  refine ⟨hm₁.trans hm₂, fun u col hcol ↦ (happ₁ u col hcol).trans (happ₂ (u.cast hm₁) col hcol),
    fun α ↦ ?_⟩
  have h := hrel₁ (α ∘ Fin.cast hm₂)
  rw [← vecMul_submatrix_cast_eq_zero_iff hm₂ (sectionMatrix (rrefOfSubspace Y) j) α,
    ← hrel₂ α, vecMul_submatrix_cast_trans_iff hm₁ hm₂] at h
  exact h

private theorem insList_section_invariants :
    ∀ (is : List (Fin n)) (X : Submodule F (Fin n → F)) (j : Fin n),
      is.Nodup → (∀ i ∈ is, i ∈ setCols X \ subsetCols X) → (∀ i ∈ is, j < i) →
      SectionInv X (insList X is) j
  | [], X, j, _, _, _ => transport_section_eq (insList_nil X) j
  | i :: is, X, j, hnodup, hI, hlt => by
    rw [List.nodup_cons] at hnodup
    have hiX := hI i List.mem_cons_self
    have hI' : ∀ a ∈ is, a ∈ setCols X \ subsetCols X := fun a ha ↦ hI a (List.mem_cons_of_mem _ ha)
    have hj_i := hlt i List.mem_cons_self
    have hYX := insList_section_invariants is X j hnodup.2 hI' fun a ha ↦ hlt a (.tail _ ha)
    obtain ⟨_, _, _, hset_Y, hss_Y, _⟩ := insList_invariants is X hnodup.2 hI'
    have hi_Y : i ∈ setCols (insList X is) \ subsetCols (insList X is) := by
      rw [hset_Y, hss_Y, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
      have hi' := Finset.mem_sdiff.mp hiX
      exact ⟨hi'.1, fun h ↦ h.elim hi'.2 hnodup.1⟩
    have hZY : SectionInv (insList X is) (insSubspace (insList X is) i) j :=
      ⟨sectionRows_rrefOfSubspace_insSubspace_of_lt hi_Y hj_i,
        fun u col hcol ↦ rrefOfSubspace_insSubspace_apply_of_lt_col hi_Y hj_i u
          (lt_of_le_of_lt hcol hj_i),
        forall_vecMul_eq_zero_iff_sectionMatrix_rrefOfSubspace_insSubspace_of_lt hi_Y hj_i⟩
    exact trans_section_invariants (transport_section_eq (insList_cons X i is) j)
      (trans_section_invariants hZY hYX)

private theorem insSet_section_invariants {X : Submodule F (Fin n → F)} {I : Finset (Fin n)}
    {j : Fin n} (hI : I ⊆ setCols X \ subsetCols X) (hlt : ∀ i ∈ I, j < i) :
    SectionInv X (insSet X I) j := by
  rw [insSet_def]
  exact insList_section_invariants (I.sort (· ≤ ·)) X j (I.sort_nodup _)
    (fun _ hi ↦ hI ((I.mem_sort _).mp hi)) (fun _ hi ↦ hlt _ ((I.mem_sort _).mp hi))

/-- Inserting `I ⊆ setCols X \ subsetCols X` strictly above `j` preserves `sectionRows` at `j`. -/
theorem sectionRows_rrefOfSubspace_insSet_of_lt {X : Submodule F (Fin n → F)}
    {I : Finset (Fin n)} {j : Fin n} (hI : I ⊆ setCols X \ subsetCols X)
    (hlt : ∀ i ∈ I, j < i) :
    sectionRows (rrefOfSubspace (insSet X I)) j = sectionRows (rrefOfSubspace X) j :=
  (insSet_section_invariants hI hlt).choose

/-- Iterated entry preservation on `A` and `d`: inserting `I ⊆ setCols X \ subsetCols X` above
`j` preserves `rrefOfSubspace` on the first `sectionRows` rows and all columns `col ≤ j`. -/
theorem rrefOfSubspace_insSet_apply_of_le {X : Submodule F (Fin n → F)}
    {I : Finset (Fin n)} {j : Fin n} (hI : I ⊆ setCols X \ subsetCols X)
    (hlt : ∀ i ∈ I, j < i) (u : Fin (sectionRows (rrefOfSubspace (insSet X I)) j))
    {col : Fin n} (hcol : col ≤ j) :
    rrefOfSubspace (insSet X I) (u.castLE (sectionRows_le _ j)) col =
      rrefOfSubspace X
        ((u.cast (sectionRows_rrefOfSubspace_insSet_of_lt hI hlt)).castLE
          (sectionRows_le _ j)) col :=
  (insSet_section_invariants hI hlt).choose_spec.1 u col hcol

/-- Iterated `sectionCol` preservation for `insSet X I` when `∀ i ∈ I, j < i`. -/
theorem sectionCol_rrefOfSubspace_insSet_of_lt {X : Submodule F (Fin n → F)}
    {I : Finset (Fin n)} {j : Fin n} (hI : I ⊆ setCols X \ subsetCols X)
    (hlt : ∀ i ∈ I, j < i) (u : Fin (sectionRows (rrefOfSubspace (insSet X I)) j)) :
    sectionCol (rrefOfSubspace (insSet X I)) j u =
      sectionCol (rrefOfSubspace X) j
        (u.cast (sectionRows_rrefOfSubspace_insSet_of_lt hI hlt)) := by
  rw [sectionCol_apply, sectionCol_apply, rrefOfSubspace_insSet_apply_of_le hI hlt u le_rfl]

/-- Iterated left-kernel relation invariance for `sectionMatrix (rrefOfSubspace (insSet X I)) j`. -/
theorem forall_vecMul_eq_zero_iff_sectionMatrix_rrefOfSubspace_insSet_of_lt
    {X : Submodule F (Fin n → F)} {I : Finset (Fin n)} {j : Fin n}
    (hI : I ⊆ setCols X \ subsetCols X) (hlt : ∀ i ∈ I, j < i) :
    ∀ α : Fin (sectionRows (rrefOfSubspace X) j) → F,
      α ᵥ* sectionMatrix (rrefOfSubspace X) j = 0 ↔
        α ᵥ* ((sectionMatrix (rrefOfSubspace (insSet X I)) j).submatrix
          (Fin.cast (sectionRows_rrefOfSubspace_insSet_of_lt hI hlt).symm) id) = 0 :=
  (insSet_section_invariants hI hlt).choose_spec.2

/-- Submatrix form: iterated invariance of `lexBasisIndices` under `insSet X I` above `j`. -/
theorem lexBasisIndices_sectionMatrix_rrefOfSubspace_insSet_submatrix_of_lt
    {X : Submodule F (Fin n → F)} {I : Finset (Fin n)} {j : Fin n}
    (hI : I ⊆ setCols X \ subsetCols X) (hlt : ∀ i ∈ I, j < i) :
    lexBasisIndices ((sectionMatrix (rrefOfSubspace (insSet X I)) j).submatrix
        (Fin.cast (sectionRows_rrefOfSubspace_insSet_of_lt hI hlt).symm) id) =
      lexBasisIndices (sectionMatrix (rrefOfSubspace X) j) :=
  lexBasisIndices_eq_of_forall_vecMul_eq_zero_iff
    (forall_vecMul_eq_zero_iff_sectionMatrix_rrefOfSubspace_insSet_of_lt hI hlt)

/-- Iterated invariance of `lexBasisIndices` of `sectionMatrix (rrefOfSubspace (insSet X I)) j`
when `∀ i ∈ I, j < i`. -/
theorem lexBasisIndices_sectionMatrix_rrefOfSubspace_insSet_of_lt
    {X : Submodule F (Fin n → F)} {I : Finset (Fin n)} {j : Fin n}
    (hI : I ⊆ setCols X \ subsetCols X) (hlt : ∀ i ∈ I, j < i) :
    (lexBasisIndices (sectionMatrix (rrefOfSubspace (insSet X I)) j)).map
        ⟨Fin.cast (sectionRows_rrefOfSubspace_insSet_of_lt hI hlt), Fin.cast_injective _⟩ =
      lexBasisIndices (sectionMatrix (rrefOfSubspace X) j) :=
  lexBasisIndices_map_cast_of_forall_vecMul_eq_zero_iff
    (sectionRows_rrefOfSubspace_insSet_of_lt hI hlt)
    (forall_vecMul_eq_zero_iff_sectionMatrix_rrefOfSubspace_insSet_of_lt hI hlt)

/-- Rank equality for `sectionMatrix (rrefOfSubspace (insSet X I)) j` when `∀ i ∈ I, j < i`. -/
theorem rank_sectionMatrix_rrefOfSubspace_insSet_of_lt
    {X : Submodule F (Fin n → F)} {I : Finset (Fin n)} {j : Fin n}
    (hI : I ⊆ setCols X \ subsetCols X) (hlt : ∀ i ∈ I, j < i) :
    (sectionMatrix (rrefOfSubspace (insSet X I)) j).rank =
      (sectionMatrix (rrefOfSubspace X) j).rank := by
  have hm := sectionRows_rrefOfSubspace_insSet_of_lt hI hlt
  rw [← rank_submatrix_cast hm (sectionMatrix (rrefOfSubspace (insSet X I)) j)]
  exact rank_eq_of_forall_vecMul_eq_zero_iff
    (forall_vecMul_eq_zero_iff_sectionMatrix_rrefOfSubspace_insSet_of_lt hI hlt)

/-- Iterated `lexBasisRowIdx` preservation for `sectionMatrix (rrefOfSubspace (insSet X I)) j`. -/
theorem lexBasisRowIdx_sectionMatrix_rrefOfSubspace_insSet_of_lt
    {X : Submodule F (Fin n → F)} {I : Finset (Fin n)} {j : Fin n}
    (hI : I ⊆ setCols X \ subsetCols X) (hlt : ∀ i ∈ I, j < i)
    (t : Fin (sectionMatrix (rrefOfSubspace (insSet X I)) j).rank) :
    lexBasisRowIdx (sectionMatrix (rrefOfSubspace (insSet X I)) j) t =
      (lexBasisRowIdx (sectionMatrix (rrefOfSubspace X) j)
        (t.cast (rank_sectionMatrix_rrefOfSubspace_insSet_of_lt hI hlt))).cast
        (sectionRows_rrefOfSubspace_insSet_of_lt hI hlt).symm := by
  have hm := sectionRows_rrefOfSubspace_insSet_of_lt hI hlt
  have hrel := forall_vecMul_eq_zero_iff_sectionMatrix_rrefOfSubspace_insSet_of_lt hI hlt
  let N' := sectionMatrix (rrefOfSubspace (insSet X I)) j
  let N'' := N'.submatrix (Fin.cast hm.symm) id
  have hrank_cast : N''.rank = N'.rank := rank_submatrix_cast hm N'
  have hidx1 := lexBasisRowIdx_submatrix_cast hm N' (t.cast hrank_cast.symm)
  have hidx2 := lexBasisRowIdx_eq_of_forall_vecMul_eq_zero_iff hrel (t.cast hrank_cast.symm)
  have hcast : (lexBasisRowIdx N'' (t.cast hrank_cast.symm)).cast hm.symm =
      lexBasisRowIdx N' t := by rw [hidx1]; ext; simp
  rw [← hcast, hidx2]; rfl

/-- Iterated `insB` preservation for `rrefOfSubspace (insSet X I)` at `j`. -/
theorem insB_rrefOfSubspace_insSet_of_lt
    {X : Submodule F (Fin n → F)} {I : Finset (Fin n)} {j : Fin n}
    (hI : I ⊆ setCols X \ subsetCols X) (hlt : ∀ i ∈ I, j < i) :
    insB (rrefOfSubspace (insSet X I)) j =
      insB (rrefOfSubspace X) j ∘
        Fin.cast (rank_sectionMatrix_rrefOfSubspace_insSet_of_lt hI hlt) := by
  ext t
  rw [insB_apply, lexBasisRowIdx_sectionMatrix_rrefOfSubspace_insSet_of_lt hI hlt,
    sectionCol_rrefOfSubspace_insSet_of_lt hI hlt]; rfl

end SubspaceSectionInvariance

end Lemma312

end Papers.arxiv_2407_06559
