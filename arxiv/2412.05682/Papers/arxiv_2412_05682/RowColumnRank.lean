module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amita, Mamta Amol Wagh, Suman Kumar, Akhil
   Prakash, "On the Rank of a bicomplex matrix", arXiv:2412.05682,
   https://arxiv.org/abs/2412.05682. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05682.MatrixRank

/-!
# Row Rank, Column Rank, and Equality Criteria for Bicomplex Matrices

This module formalizes row spaces, column spaces, row rank `ρ_r(A)`, column rank `ρ_c(A)`,
explicit separating examples, and rank-equality criteria from Section 2 of Amita, Mamta Amol
Wagh, Suman Kumar, and Akhil Prakash, "On the Rank of a bicomplex matrix" (`arXiv:2412.05682`).

## Main declarations

- `rowSpace`, `rowRank`, `colSpace`, `colRank`: complex row/column subspaces of `ℂ₂^m` and
  `ℂ₂^n` and their dimensions `ρ_r(A)` and `ρ_c(A)`.
- `example_2_19`, `example_2_22`, `example_2_24`: explicit counterexamples demonstrating that
  `ρ_r(A)`, `ρ_c(A)`, and `ρ(A)` can differ pairwise and that full row/column rank does not
  imply non-singularity.
- `rowRank_eq_of_proj_rows_linearIndependent`, `remark_2_30_example`,
  `bicomplexRank_eq_rows_imp`, `rowRank_eq_of_isNonsingular`: row-rank criteria and full-rank
  identities.
- `colRank_eq_of_proj_cols_linearIndependent`, `remark_2_33_example`,
  `bicomplexRank_eq_cols_imp`, `colRank_eq_of_isNonsingular`: column-rank criteria and full-rank
  identities.
- `rowRank_eq_colRank_of_proj_rows_or_cols_linearIndependent`,
  `rowRank_eq_colRank_of_isNonsingular`, `bicomplexRank_eq_colRank_eq_rowRank_of_bicomplexRank_eq`:
  conditions guaranteeing `ρ(A) = ρ_r(A) = ρ_c(A)`.

## Source correspondence

Source: `main.tex` (`arXiv:2412.05682`), Section 2.

- `\label{th19}`, `\label{th20}`: `rowSpace`, `rowRank`, `colSpace`, `colRank`.
- Remarks 2.18, 2.20, 2.21, 2.23, Examples `\label{th23}`, `\label{th25}`:
  `example_2_19`, `example_2_22`, `example_2_24`.
- `\label{th30}`, Remark 2.30, `\label{th31}`: `rowRank_eq_of_proj_rows_linearIndependent`,
  `remark_2_30_example`, `bicomplexRank_eq_rows_imp`, `rowRank_eq_of_isNonsingular`.
- `\label{th32}`, Remark 2.33, `\label{th33}`: `colRank_eq_of_proj_cols_linearIndependent`,
  `remark_2_33_example`, `bicomplexRank_eq_cols_imp`, `colRank_eq_of_isNonsingular`.
- `\label{th34}`, `\label{th36}`:
  `rowRank_eq_colRank_of_proj_rows_or_cols_linearIndependent`,
  `rowRank_eq_colRank_of_isNonsingular`,
  `bicomplexRank_eq_colRank_eq_rowRank_of_bicomplexRank_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_05682

section RowAndColumnRankDefs

/-- Definition 2.11: The row space of `A ∈ ℂ₂^{n × m}` is the `ℂ₁`-subspace
of `ℂ₂^m` spanned by the rows of `A`. -/
@[expose] noncomputable def rowSpace {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    Submodule ℂ (Fin m → Bicomplex) :=
  Submodule.span ℂ (Set.range A.row)

/-- Definition 2.11: The row rank `ρ_r(A)` is the `ℂ₁`-dimension of the
row space of `A`. -/
@[expose] noncomputable def rowRank {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) : ℕ :=
  Module.finrank ℂ (rowSpace A)

/-- Definition 2.12: The column space of `A ∈ ℂ₂^{n × m}` is the
`ℂ₁`-subspace of `ℂ₂^n` spanned by the columns of `A`. -/
@[expose] noncomputable def colSpace {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    Submodule ℂ (Fin n → Bicomplex) :=
  Submodule.span ℂ (Set.range A.col)

/-- Definition 2.12: The column rank `ρ_c(A)` is the `ℂ₁`-dimension of the
column space of `A`. -/
@[expose] noncomputable def colRank {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) : ℕ :=
  Module.finrank ℂ (colSpace A)

/-- Unfolding lemma for `rowSpace`. -/
theorem rowSpace_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    rowSpace A = Submodule.span ℂ (Set.range A.row) :=
  rfl

/-- Unfolding lemma for `rowRank`. -/
theorem rowRank_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    rowRank A = Module.finrank ℂ (rowSpace A) :=
  rfl

/-- Unfolding lemma for `colSpace`. -/
theorem colSpace_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    colSpace A = Submodule.span ℂ (Set.range A.col) :=
  rfl

/-- Unfolding lemma for `colRank`. -/
theorem colRank_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    colRank A = Module.finrank ℂ (colSpace A) :=
  rfl

/-- `ρ_r(A) ≤ n` for an `n × m` bicomplex matrix. -/
theorem rowRank_le_rows {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    rowRank A ≤ n := by
  calc
    rowRank A = Set.finrank ℂ (Set.range A.row) := rfl
    _ ≤ Fintype.card (Fin n) := finrank_range_le_card A.row
    _ = n := Fintype.card_fin n

/-- `ρ_c(A) ≤ m` for an `n × m` bicomplex matrix. -/
theorem colRank_le_cols {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    colRank A ≤ m := by
  calc
    colRank A = Set.finrank ℂ (Set.range A.col) := rfl
    _ ≤ Fintype.card (Fin m) := finrank_range_le_card A.col
    _ = m := Fintype.card_fin m

/-- Linear independence of the rows of `A` over `ℂ` implies `ρ_r(A) = n`. -/
theorem rowRank_eq_of_linearIndependent_rows {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) Bicomplex} (h : LinearIndependent ℂ A.row) :
    rowRank A = n := by
  rw [rowRank_def, rowSpace_def, finrank_span_eq_card h, Fintype.card_fin]

/-- Linear independence of the columns of `A` over `ℂ` implies `ρ_c(A) = m`. -/
theorem colRank_eq_of_linearIndependent_cols {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) Bicomplex} (h : LinearIndependent ℂ A.col) :
    colRank A = m := by
  rw [colRank_def, colSpace_def, finrank_span_eq_card h, Fintype.card_fin]

end RowAndColumnRankDefs

section SeparatingExamples

/-- Matrix `![![2, e₁, 1], ![0, 0, e₁]]` from Example 2.19. -/
noncomputable def example_2_19_matrix : Matrix (Fin 2) (Fin 3) Bicomplex :=
  !![(2 : Bicomplex), idemE₁, 1; 0, 0, idemE₁]

/-- Example 2.19 & Remarks 2.18, 2.20: `example_2_19_matrix` has `ℂ₁`-linearly
independent rows and columns (`ρ_r(A) = 2` and `ρ_c(A) = 3`), hence `ρ_r(A) ≠ ρ_c(A)` and
`ρ(A) < 3`. -/
theorem example_2_19 :
    LinearIndependent ℂ example_2_19_matrix.row ∧
      LinearIndependent ℂ example_2_19_matrix.col ∧
      rowRank example_2_19_matrix = 2 ∧
      colRank example_2_19_matrix = 3 ∧
      rowRank example_2_19_matrix ≠ colRank example_2_19_matrix ∧
      bicomplexRank example_2_19_matrix < 3 := by
  have htwo : (2 : Bicomplex) = algebraMap ℂ Bicomplex 2 :=
    (map_ofNat (algebraMap ℂ Bicomplex) 2).symm
  have hrow : LinearIndependent ℂ example_2_19_matrix.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have h0 := congrFun hg 0
    have h2 := congrFun hg 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.row_apply,
      example_2_19_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, smul_zero, add_zero] at h0 h2
    have hg0 : g 0 = 0 := by
      have hp := congrArg proj₁ h0
      simpa [htwo] using hp
    rw [hg0, zero_smul, zero_add] at h2
    have hg1 : g 1 = 0 := by
      have hp := congrArg proj₁ h2
      simpa using hp
    intro i
    fin_cases i <;> assumption
  have hcol : LinearIndependent ℂ example_2_19_matrix.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have hr0 := congrFun hg 0
    have hr1 := congrFun hg 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.col_apply,
      example_2_19_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, smul_zero, zero_add] at hr0 hr1
    have hg2 : g 2 = 0 := by
      have hp := congrArg proj₁ hr1
      simpa using hp
    rw [hg2, zero_smul, add_zero] at hr0
    have hg0 : g 0 = 0 := by
      have hp := congrArg proj₂ hr0
      simpa [htwo] using hp
    rw [hg0, zero_smul, zero_add] at hr0
    have hg1 : g 1 = 0 := by
      have hp := congrArg proj₁ hr0
      simpa using hp
    intro j
    fin_cases j <;> assumption
  have hrr := rowRank_eq_of_linearIndependent_rows hrow
  have hcr := colRank_eq_of_linearIndependent_cols hcol
  refine ⟨hrow, hcol, hrr, hcr, by omega,
    lt_of_le_of_lt (bicomplexRank_le_min example_2_19_matrix) (by decide)⟩

/-- Matrix `![![1, 2], ![e₁, 0]]` from Example 2.22. -/
noncomputable def example_2_22_matrix : Matrix (Fin 2) (Fin 2) Bicomplex :=
  !![(1 : Bicomplex), 2; idemE₁, 0]

/-- Example 2.22 & Remark 2.21: `example_2_22_matrix` has `ρ_r(A) = ρ_c(A) = 2`,
yet `det(A) ∈ O₂` (`IsSingularBicomplexMatrix A`). -/
theorem example_2_22 :
    rowRank example_2_22_matrix = 2 ∧
      colRank example_2_22_matrix = 2 ∧
      IsSingularBicomplexMatrix example_2_22_matrix := by
  have htwo : (2 : Bicomplex) = algebraMap ℂ Bicomplex 2 :=
    (map_ofNat (algebraMap ℂ Bicomplex) 2).symm
  have hrow : LinearIndependent ℂ example_2_22_matrix.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.row_apply,
      example_2_22_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_zero, add_zero] at h0 h1
    have hg0 : g 0 = 0 := by
      have hp := congrArg proj₁ h1
      simpa [htwo] using hp
    rw [hg0, zero_smul, zero_add] at h0
    have hg1 : g 1 = 0 := by
      have hp := congrArg proj₁ h0
      simpa using hp
    intro i
    fin_cases i <;> assumption
  have hcol : LinearIndependent ℂ example_2_22_matrix.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hr0 := congrFun hg 0
    have hr1 := congrFun hg 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.col_apply,
      example_2_22_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_zero, add_zero] at hr0 hr1
    have hg0 : g 0 = 0 := by
      have hp := congrArg proj₁ hr1
      simpa using hp
    rw [hg0, zero_smul, zero_add] at hr0
    have hg1 : g 1 = 0 := by
      have hp := congrArg proj₁ hr0
      simpa [htwo] using hp
    intro j
    fin_cases j <;> assumption
  refine ⟨rowRank_eq_of_linearIndependent_rows hrow,
    colRank_eq_of_linearIndependent_cols hcol, ?_⟩
  rw [isSingular_iff_det_proj_eq_zero]
  right
  have hm : matProj₂ example_2_22_matrix = !![(1 : ℂ), 2; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [example_2_22_matrix, htwo]
  rw [hm, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Matrix `![![1, 0, 1], ![e₂, e₁, 0], ![0, e₂, e₁], ![0, 0, e₁]]` from Example 2.24. -/
noncomputable def example_2_24_matrix : Matrix (Fin 4) (Fin 3) Bicomplex :=
  !![(1 : Bicomplex), 0, 1; idemE₂, idemE₁, 0; 0, idemE₂, idemE₁; 0, 0, idemE₁]

/-- Example 2.24 & Remark 2.23: `example_2_24_matrix` satisfies
`ρ_r(A) = 4`, `ρ_c(A) = 3`, and `ρ(A) = 1`, showing all three ranks can be pairwise distinct. -/
theorem example_2_24 :
    rowRank example_2_24_matrix = 4 ∧
      colRank example_2_24_matrix = 3 ∧
      bicomplexRank example_2_24_matrix = 1 := by
  have hrow : LinearIndependent ℂ example_2_24_matrix.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_four] at hg
    have e0 := congrFun hg 0
    have e1 := congrFun hg 1
    have e2 := congrFun hg 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.row_apply,
      example_2_24_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, smul_zero, zero_add] at e0 e1 e2
    have hg0 : g 0 = 0 := by
      have hp := congrArg proj₁ e0
      simpa using hp
    rw [hg0, zero_smul, zero_add] at e0 e2
    have hg1 : g 1 = 0 := by
      have hp := congrArg proj₂ e0
      simpa using hp
    rw [hg1, zero_smul, zero_add] at e1
    have hg2 : g 2 = 0 := by
      have hp := congrArg proj₂ e1
      simpa using hp
    rw [hg2, zero_smul, add_zero] at e2
    have hg3 : g 3 = 0 := by
      have hp := congrArg proj₁ e2
      simpa using hp
    intro i
    fin_cases i <;> assumption
  have hcol : LinearIndependent ℂ example_2_24_matrix.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have r0 := congrFun hg 0
    have r1 := congrFun hg 1
    have r3 := congrFun hg 3
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.col_apply,
      example_2_24_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, smul_zero, add_zero] at r0 r1 r3
    have hg2 : g 2 = 0 := by
      have hp := congrArg proj₁ r3
      simpa using hp
    rw [hg2, zero_smul, add_zero] at r0
    have hg0 : g 0 = 0 := by
      have hp := congrArg proj₁ r0
      simpa using hp
    rw [hg0, zero_smul, zero_add] at r1
    have hg1 : g 1 = 0 := by
      have hp := congrArg proj₁ r1
      simpa using hp
    intro j
    fin_cases j <;> assumption
  refine ⟨rowRank_eq_of_linearIndependent_rows hrow,
    colRank_eq_of_linearIndependent_cols hcol, ?_⟩
  rw [bicomplexRank_eq_iff le_rfl]
  refine ⟨?_, ?_⟩
  · rw [hasNonsingularSubmatrixChain_iff]
    refine ⟨le_rfl, Matrix.of (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : Bicomplex)), ?_, ?_⟩
    · rw [isSubmatrix_iff]
      exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun a b hab ↦ by omega, fun a b hab ↦ by omega, rfl⟩
    · rw [hasNonsingularChainFrom_one_iff, isNonsingular_iff_det_proj_ne_zero]
      simp
  · intro t ht hchain
    have h2 : HasNonsingularSubmatrixChain example_2_24_matrix 2 :=
      hchain.of_le (by decide : 1 ≤ 2) (by omega)
    rw [hasNonsingularSubmatrixChain_iff] at h2
    rcases h2 with ⟨_, B, hBA, hchainB⟩
    rw [isSubmatrix_iff] at hBA
    rw [hasNonsingularChainFrom_two_iff] at hchainB
    rcases hBA with ⟨r, c, hr, hc, rfl⟩
    have hBns := hchainB.1
    have hr01 : r 0 < r 1 := hr (by decide : (0 : Fin 2) < 1)
    have hc01 : c 0 < c 1 := hc (by decide : (0 : Fin 2) < 1)
    rw [isNonsingular_iff_det_proj_ne_zero, Matrix.det_fin_two, Matrix.det_fin_two] at hBns
    simp only [matProj₁_submatrix, matProj₂_submatrix, Matrix.submatrix_apply] at hBns
    have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x ↦ by fin_cases x <;> simp
    have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
    rcases h4 (r 0) with ha | ha | ha | ha <;> rcases h4 (r 1) with hb | hb | hb | hb <;>
      rcases h3 (c 0) with u | u | u <;> rcases h3 (c 1) with v | v | v
    all_goals rw [ha, hb] at hBns hr01
    all_goals rw [u, v] at hBns hc01
    all_goals simp only [example_2_24_matrix, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.tail_cons,
      matProj₁_apply, matProj₂_apply, proj₁_idemE₁, proj₂_idemE₁, proj₁_idemE₂,
      proj₂_idemE₂, map_one, map_zero, ne_eq, lt_self_iff_false] at hBns hr01 hc01
    all_goals first | omega | (exfalso; apply hBns.1; ring; done) |
      (exfalso; apply hBns.2; ring)

end SeparatingExamples

section RowAndColumnRankCriteria

/-- Theorem 2.29: If `A ∈ ℂ₂^{n × m}` and either the rows of `1_A` or the rows
of `2_A` are `ℂ₁`-linearly independent, then the rows of `A` are `ℂ₁`-linearly independent
and `ρ_r(A) = n`. -/
theorem rowRank_eq_of_proj_rows_linearIndependent {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) Bicomplex}
    (h : LinearIndependent ℂ (matProj₁ A).row ∨ LinearIndependent ℂ (matProj₂ A).row) :
    LinearIndependent ℂ A.row ∧ rowRank A = n := by
  have hli : LinearIndependent ℂ A.row := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hp1 : ∑ k : Fin n, α k • (matProj₁ A).row k = 0 := by
      ext j
      have hj := congrArg proj₁ (congrFun hα j)
      simpa [map_sum, map_smul] using hj
    have hp2 : ∑ k : Fin n, α k • (matProj₂ A).row k = 0 := by
      ext j
      have hj := congrArg proj₂ (congrFun hα j)
      simpa [map_sum, map_smul] using hj
    rcases h with h1 | h2
    · rw [Fintype.linearIndependent_iff] at h1
      exact h1 α hp1
    · rw [Fintype.linearIndependent_iff] at h2
      exact h2 α hp2
  exact ⟨hli, rowRank_eq_of_linearIndependent_rows hli⟩

/-- Counterexample `2 × 3` matrix from Remark 2.30(1). -/
noncomputable def remark_2_30_matrix : Matrix (Fin 2) (Fin 3) Bicomplex :=
  !![0, 0, idemE₁; 0, 0, idemE₂]

/-- Remark 2.30(1): `remark_2_30_matrix` has `ρ_r(A) = 2`, while both `1_A` and `2_A` have
linearly dependent rows. -/
theorem remark_2_30_example :
    rowRank remark_2_30_matrix = 2 ∧
      ¬LinearIndependent ℂ (matProj₁ remark_2_30_matrix).row ∧
      ¬LinearIndependent ℂ (matProj₂ remark_2_30_matrix).row := by
  have hrow : LinearIndependent ℂ remark_2_30_matrix.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have h2 := congrFun hg 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.row_apply,
      remark_2_30_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at h2
    have hg0 : g 0 = 0 := by
      have hp := congrArg proj₁ h2
      simpa using hp
    have hg1 : g 1 = 0 := by
      have hp := congrArg proj₂ h2
      simpa using hp
    intro i
    fin_cases i <;> assumption
  refine ⟨rowRank_eq_of_linearIndependent_rows hrow, ?_, ?_⟩
  · intro h1
    rw [Fintype.linearIndependent_iff] at h1
    have h0 := h1 ![0, 1] (by
      rw [Fin.sum_univ_two]
      ext j; fin_cases j <;> simp [remark_2_30_matrix]) 1
    simp at h0
  · intro h2
    rw [Fintype.linearIndependent_iff] at h2
    have h0 := h2 ![1, 0] (by
      rw [Fin.sum_univ_two]
      ext j; fin_cases j <;> simp [remark_2_30_matrix]) 0
    simp at h0

/-- Remark 2.30(2): If `A ∈ ℂ₂^{n × m}` and `ρ(A) = n`, then
`ρ_r(A) = ρ(A) = ρ(1_A) = ρ(2_A) = n`. -/
theorem bicomplexRank_eq_rows_imp {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) Bicomplex} (hA : bicomplexRank A = n) :
    rowRank A = n ∧ (matProj₁ A).rank = n ∧ (matProj₂ A).rank = n := by
  obtain ⟨hr1, hr2⟩ := proj_rank_eq_of_bicomplexRank_eq_rows hA
  have hli1 : LinearIndependent ℂ (matProj₁ A).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row, hr1, Fintype.card_fin]
  exact ⟨(rowRank_eq_of_proj_rows_linearIndependent (Or.inl hli1)).2, hr1, hr2⟩

/-- Corollary 2.31: If `A ∈ ℂ₂^{n × n}` is non-singular (`det(A) ∉ O₂`),
then `ρ(1_A) = ρ(2_A) = ρ_r(A) = n`. -/
theorem rowRank_eq_of_isNonsingular {n : ℕ}
    {A : Matrix (Fin n) (Fin n) Bicomplex} (hA : IsNonsingularBicomplexMatrix A) :
    (matProj₁ A).rank = n ∧ (matProj₂ A).rank = n ∧ rowRank A = n := by
  obtain ⟨hd1, hd2⟩ := (isNonsingular_iff_det_proj_ne_zero A).mp hA
  obtain ⟨hr1, hr2⟩ := (isNonsingular_iff_proj_rank_eq A).mp hA
  have hli1 := Matrix.linearIndependent_rows_of_det_ne_zero hd1
  exact ⟨hr1, hr2, (rowRank_eq_of_proj_rows_linearIndependent (Or.inl hli1)).2⟩

/-- Theorem 2.32: If `A ∈ ℂ₂^{n × m}` and either the columns of `1_A` or the
columns of `2_A` are `ℂ₁`-linearly independent, then the columns of `A` are `ℂ₁`-linearly
independent and `ρ_c(A) = m`. -/
theorem colRank_eq_of_proj_cols_linearIndependent {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) Bicomplex}
    (h : LinearIndependent ℂ (matProj₁ A).col ∨ LinearIndependent ℂ (matProj₂ A).col) :
    LinearIndependent ℂ A.col ∧ colRank A = m := by
  have hli : LinearIndependent ℂ A.col := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hp1 : ∑ k : Fin m, α k • (matProj₁ A).col k = 0 := by
      ext i
      have hi := congrArg proj₁ (congrFun hα i)
      simpa [map_sum, map_smul] using hi
    have hp2 : ∑ k : Fin m, α k • (matProj₂ A).col k = 0 := by
      ext i
      have hi := congrArg proj₂ (congrFun hα i)
      simpa [map_sum, map_smul] using hi
    rcases h with h1 | h2
    · rw [Fintype.linearIndependent_iff] at h1
      exact h1 α hp1
    · rw [Fintype.linearIndependent_iff] at h2
      exact h2 α hp2
  exact ⟨hli, colRank_eq_of_linearIndependent_cols hli⟩

/-- Counterexample `2 × 2` matrix `![![e₁, 0], ![0, e₂]]` from Remark 2.33(1). -/
noncomputable def remark_2_33_matrix : Matrix (Fin 2) (Fin 2) Bicomplex :=
  !![idemE₁, 0; 0, idemE₂]

/-- Remark 2.33(1): `remark_2_33_matrix` has `ρ_c(A) = 2`, while both `1_A` and `2_A` have
linearly dependent columns. -/
theorem remark_2_33_example :
    colRank remark_2_33_matrix = 2 ∧
      ¬LinearIndependent ℂ (matProj₁ remark_2_33_matrix).col ∧
      ¬LinearIndependent ℂ (matProj₂ remark_2_33_matrix).col := by
  have hcol : LinearIndependent ℂ remark_2_33_matrix.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have r0 := congrFun hg 0
    have r1 := congrFun hg 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.col_apply,
      remark_2_33_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_zero, add_zero, zero_add] at r0 r1
    have hg0 : g 0 = 0 := by
      have hp := congrArg proj₁ r0
      simpa using hp
    have hg1 : g 1 = 0 := by
      have hp := congrArg proj₂ r1
      simpa using hp
    intro j
    fin_cases j <;> assumption
  refine ⟨colRank_eq_of_linearIndependent_cols hcol, ?_, ?_⟩
  · intro h1
    rw [Fintype.linearIndependent_iff] at h1
    have h0 := h1 ![0, 1] (by
      rw [Fin.sum_univ_two]
      ext i; fin_cases i <;> simp [remark_2_33_matrix]) 1
    simp at h0
  · intro h2
    rw [Fintype.linearIndependent_iff] at h2
    have h0 := h2 ![1, 0] (by
      rw [Fin.sum_univ_two]
      ext i; fin_cases i <;> simp [remark_2_33_matrix]) 0
    simp at h0

/-- Remark 2.33(2): If `A ∈ ℂ₂^{n × m}` and `ρ(A) = m`, then
`ρ_c(A) = ρ(A) = ρ(1_A) = ρ(2_A) = m`. -/
theorem bicomplexRank_eq_cols_imp {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) Bicomplex} (hA : bicomplexRank A = m) :
    colRank A = m ∧ (matProj₁ A).rank = m ∧ (matProj₂ A).rank = m := by
  obtain ⟨hr1, hr2⟩ := proj_rank_eq_of_bicomplexRank_eq_cols hA
  have hli1 : LinearIndependent ℂ (matProj₁ A).col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_cols, hr1, Fintype.card_fin]
  exact ⟨(colRank_eq_of_proj_cols_linearIndependent (Or.inl hli1)).2, hr1, hr2⟩

/-- Corollary 2.34: If `A ∈ ℂ₂^{n × n}` is non-singular (`det(A) ∉ O₂`),
then `ρ(1_A) = ρ(2_A) = ρ_c(A) = n`. -/
theorem colRank_eq_of_isNonsingular {n : ℕ}
    {A : Matrix (Fin n) (Fin n) Bicomplex} (hA : IsNonsingularBicomplexMatrix A) :
    (matProj₁ A).rank = n ∧ (matProj₂ A).rank = n ∧ colRank A = n := by
  obtain ⟨hd1, hd2⟩ := (isNonsingular_iff_det_proj_ne_zero A).mp hA
  obtain ⟨hr1, hr2⟩ := (isNonsingular_iff_proj_rank_eq A).mp hA
  have hli1 := Matrix.linearIndependent_cols_of_det_ne_zero hd1
  exact ⟨hr1, hr2, (colRank_eq_of_proj_cols_linearIndependent (Or.inl hli1)).2⟩

/-- Corollary 2.35: If `A ∈ ℂ₂^{n × n}` and either rows of `1_A` or `2_A` or
columns of `1_A` or `2_A` are linearly independent, then `ρ_r(A) = ρ_c(A) = n`. -/
theorem rowRank_eq_colRank_of_proj_rows_or_cols_linearIndependent {n : ℕ}
    {A : Matrix (Fin n) (Fin n) Bicomplex}
    (h : (LinearIndependent ℂ (matProj₁ A).row ∨ LinearIndependent ℂ (matProj₂ A).row) ∨
         (LinearIndependent ℂ (matProj₁ A).col ∨ LinearIndependent ℂ (matProj₂ A).col)) :
    rowRank A = n ∧ colRank A = n := by
  have hdet_imp : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (LinearIndependent ℂ M.row ∨ LinearIndependent ℂ M.col) →
        LinearIndependent ℂ M.row ∧ LinearIndependent ℂ M.col := by
    intro M hm
    have hd : M.det ≠ 0 := by
      rcases hm with hr | hc
      · have hrank : M.rank = n := by
          rw [Matrix.rank_eq_finrank_span_row, ← Set.finrank,
            ← linearIndependent_iff_card_eq_finrank_span.mp hr, Fintype.card_fin]
        exact (complex_mat_rank_eq_iff_det_ne_zero M).mp hrank
      · have hrank : M.rank = n := by
          rw [Matrix.rank_eq_finrank_span_cols, ← Set.finrank,
            ← linearIndependent_iff_card_eq_finrank_span.mp hc, Fintype.card_fin]
        exact (complex_mat_rank_eq_iff_det_ne_zero M).mp hrank
    exact ⟨Matrix.linearIndependent_rows_of_det_ne_zero hd,
      Matrix.linearIndependent_cols_of_det_ne_zero hd⟩
  rcases h with (hr1 | hr2) | (hc1 | hc2)
  · obtain ⟨hr, hc⟩ := hdet_imp (matProj₁ A) (Or.inl hr1)
    exact ⟨(rowRank_eq_of_proj_rows_linearIndependent (Or.inl hr)).2,
      (colRank_eq_of_proj_cols_linearIndependent (Or.inl hc)).2⟩
  · obtain ⟨hr, hc⟩ := hdet_imp (matProj₂ A) (Or.inl hr2)
    exact ⟨(rowRank_eq_of_proj_rows_linearIndependent (Or.inr hr)).2,
      (colRank_eq_of_proj_cols_linearIndependent (Or.inr hc)).2⟩
  · obtain ⟨hr, hc⟩ := hdet_imp (matProj₁ A) (Or.inr hc1)
    exact ⟨(rowRank_eq_of_proj_rows_linearIndependent (Or.inl hr)).2,
      (colRank_eq_of_proj_cols_linearIndependent (Or.inl hc)).2⟩
  · obtain ⟨hr, hc⟩ := hdet_imp (matProj₂ A) (Or.inr hc2)
    exact ⟨(rowRank_eq_of_proj_rows_linearIndependent (Or.inr hr)).2,
      (colRank_eq_of_proj_cols_linearIndependent (Or.inr hc)).2⟩

/-- Corollary 2.36: If `A ∈ ℂ₂^{n × n}` is non-singular (`det(A) ∉ O₂`),
then `ρ_r(A) = ρ_c(A) = n`. -/
theorem rowRank_eq_colRank_of_isNonsingular {n : ℕ}
    {A : Matrix (Fin n) (Fin n) Bicomplex} (hA : IsNonsingularBicomplexMatrix A) :
    rowRank A = n ∧ colRank A = n :=
  ⟨(rowRank_eq_of_isNonsingular hA).2.2, (colRank_eq_of_isNonsingular hA).2.2⟩

/-- Proposition 2.37: If `A ∈ ℂ₂^{n × n}` and `ρ(A) = n`, then
`ρ(A) = ρ_c(A) = ρ_r(A)`. -/
theorem bicomplexRank_eq_colRank_eq_rowRank_of_bicomplexRank_eq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) Bicomplex} (hA : bicomplexRank A = n) :
    bicomplexRank A = colRank A ∧ colRank A = rowRank A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc : colRank A = 0 := Nat.eq_zero_of_le_zero (colRank_le_cols A)
    have hr : rowRank A = 0 := Nat.eq_zero_of_le_zero (rowRank_le_rows A)
    exact ⟨hA.trans hc.symm, hc.trans hr.symm⟩
  · obtain ⟨hr, hc⟩ := rowRank_eq_colRank_of_isNonsingular (remark_2_9_part3_fwd hn hA)
    exact ⟨hA.trans hc.symm, hc.trans hr.symm⟩

end RowAndColumnRankCriteria

end Papers.arxiv_2412_05682
