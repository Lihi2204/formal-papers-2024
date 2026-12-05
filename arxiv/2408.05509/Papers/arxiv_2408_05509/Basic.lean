module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Nikseresht, Shohreh Namazi, Marziyeh
   Beygi Khormaei, "Linear Complementary Equi-Dual Codes", arXiv:2408.05509 (v1),
   https://arxiv.org/abs/2408.05509v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2408_05509.Defs
public import TauCeti.InformationTheory.Coding.Systematic.RowReduction

import Mathlib.Algebra.CharP.Defs
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Standard Form Reduction, Necessary Conditions, Conjecture Consequences, and Examples

Building on `Papers.arxiv_2408_05509.Defs`, this module establishes:

1. Standard-form reduction for full-row-rank matrices (`Corollary \ref{c1}`) and row/column
   permutation invariance of `(I_k | A)` (`Lemma \ref{3eg}`), together with the block-diagonal
   criteria for `A * Q * Aᵀ = λ • I_k` and nilpotent `A * Q * Aᵀ` (`Remark`).
2. The necessary condition for a matrix to be LCED (`Theorem \ref{011}`), its coding-theoretic
   reformulation via `allOnes ∈ C ⊓ C.euclideanDual` (`Remark \ref{l2}`), and the equivalence
   between the code, general-matrix, and standard-form versions of `Conjecture \ref{guess}`.
3. Consequences of `Conjecture \ref{guess}` (`Proposition \ref{consequence}`): non-divisibility
   by `ringChar F` forces all codes to be LCED, and over fields with more than two elements every
   code forms an LCP with a code monomially equivalent to its Euclidean dual.
4. Concrete examples (`Examples \ref{ex1}, \ref{ex2}, \ref{ex3}`): the ternary non-LCED `[3, 2]`
   code, full-row-rank real matrices, and the binary `[6, 4]` LCED non-LCD matrix.

## Main declarations

* `Papers.arxiv_2408_05509.exists_standardForm_of_linearIndependent`,
  `Papers.arxiv_2408_05509.isLCEDMatrix_iff_standardForm`: existence of standard form and
  preservation of the LCED property (`Corollary \ref{c1}`).
* `Papers.arxiv_2408_05509.isLCEDMatrix_fromCols_one_tfae`: row/column permutation invariance
  of `(I_k | A)` (`Lemma \ref{3eg}`).
* `Papers.arxiv_2408_05509.isLCEDMatrix_fromCols_one_of_smul_one`,
  `Papers.arxiv_2408_05509.isLCEDMatrix_fromCols_one_of_isNilpotent`: scalar-multiple and
  nilpotent sufficient criteria (`Remark`).
* `Papers.arxiv_2408_05509.not_isLCEDMatrix_of_nec`,
  `Papers.arxiv_2408_05509.not_isLCED_of_allOnes_mem_inf_euclideanDual`: necessary condition
  for LCED matrices and codes (`Theorem \ref{011}`, `Remark \ref{l2}`).
* `Papers.arxiv_2408_05509.conjectureLCEDFor_iff_standardForm`,
  `Papers.arxiv_2408_05509.conjectureLCEDFor_iff_matrix`: equivalences among formulations of
  `Conjecture \ref{guess}`.
* `Papers.arxiv_2408_05509.isLCED_of_not_ringChar_dvd`,
  `Papers.arxiv_2408_05509.exists_isMonomialEquivalent_euclideanDual_and_isLCP`: conditional
  consequences of `Conjecture \ref{guess}` (`Proposition \ref{consequence}`).
* `Papers.arxiv_2408_05509.example_ex1_not_isLCED`,
  `Papers.arxiv_2408_05509.example_ex2_real_isLCEDMatrix`,
  `Papers.arxiv_2408_05509.example_ex3_binary_not_isLCD_and_isLCED`: concrete examples.

## Source correspondence

* `main.tex` (`arXiv:2408.05509v1`):
  - `\label{ex1}`: `example_ex1_not_isLCED`, `example_ex1_not_isLCEDMatrix`
  - `\label{ex2}`: `example_ex2_real_isLCEDMatrix`
  - `\label{ex3}`: `example_ex3_binary_not_isLCD_and_isLCED`
  - `\label{c1}`: `exists_standardForm_of_linearIndependent`, `isLCEDMatrix_iff_standardForm`
  - `\label{3eg}`: `isLCEDMatrix_fromCols_one_mul_left_iff`,
    `isLCEDMatrix_fromCols_one_mul_right_iff`, `isLCEDMatrix_fromCols_one_tfae`
  - Remark (lines 461–475): `fromCols_one_mul_permMatrixHom_sumCongr_mul_transpose`,
    `isLCEDMatrix_fromCols_one_of_smul_one`, `isLCEDMatrix_fromCols_one_of_isNilpotent`,
    `isLCEDMatrix_fromCols_one_of_isNilpotent_mul_transpose`
  - `\label{011}`: `not_isLCEDMatrix_of_not_linearIndependent`,
    `not_isLCEDMatrix_of_rowSum_zero_and_allOnes_mem`, `not_isLCEDMatrix_of_nec`
  - `\label{l2}`: `allOnes_mem_euclideanDual_iff_rowSum_zero`,
    `allOnes_mem_generatedBy_fromCols_one_iff_colSum_one`,
    `not_isLCED_of_allOnes_mem_inf_euclideanDual`
  - `\label{guess}` equivalences: `conjectureLCEDFor_iff_standardForm`,
    `conjectureLCEDFor_iff_matrix`
  - `\label{consequence}`: `isLCED_of_not_ringChar_dvd`,
    `exists_isMonomialEquivalent_euclideanDual_and_isLCP`,
    `exists_isMonomialEquivalent_euclideanDual_and_isLCP_of_two_lt_card`

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Matrix TauCeti
open scoped Matrix

namespace Papers.arxiv_2408_05509

/-! ### Block permutation matrices -/

section BlockPerm

variable {R κ μ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- Block-diagonal permutation matrix `fromBlocks P_σ 0 0 P_τ` corresponds to `Equiv.sumCongr σ τ`.
-/
theorem permMatrixHom_sumCongr (σ : Equiv.Perm κ) (τ : Equiv.Perm μ) :
    Matrix.permMatrixHom (R := R) (Equiv.sumCongr σ τ) =
      Matrix.fromBlocks (Matrix.permMatrixHom (R := R) σ) 0 0
        (Matrix.permMatrixHom (R := R) τ) := by
  ext (i | i) (j | j) <;>
    simp [Matrix.permMatrixHom_apply]

/-- For `G = (I_k | A)` and block-diagonal permutation matrix `P = diag(P_σ, P_τ)`,
`G * P * Gᵀ = P_σ + A * P_τ * Aᵀ`. -/
theorem fromCols_one_mul_permMatrixHom_sumCongr_mul_transpose
    (A : Matrix κ μ R) (σ : Equiv.Perm κ) (τ : Equiv.Perm μ) :
    Matrix.fromCols (1 : Matrix κ κ R) A *
        Matrix.permMatrixHom (R := R) (Equiv.sumCongr σ τ) *
        (Matrix.fromCols (1 : Matrix κ κ R) A)ᵀ =
      Matrix.permMatrixHom (R := R) σ + A * Matrix.permMatrixHom (R := R) τ * Aᵀ := by
  rw [permMatrixHom_sumCongr]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
    Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add]
  congr 1
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, mul_ite, mul_one, mul_zero]

end BlockPerm

/-! ### Standard form reduction (Corollary `c1`), Lemma `3eg`, and Remark -/

section StandardForm

variable {F ι κ μ : Type*} [Field F] [Fintype ι]

/-- Every full-row-rank matrix `G : Matrix κ ι F` admits a standard form `(I_k | A)` obtained by
an invertible left factor `E` and a column equivalence `κ ⊕ μ ≃ ι`. -/
theorem exists_standardForm_of_linearIndependent
    [Fintype κ] [DecidableEq κ] {G : Matrix κ ι F} (hli : LinearIndependent F G.row) :
    ∃ (E : Matrix κ κ F) (_ : IsUnit E)
      (A : Matrix κ (Fin (Fintype.card ι - Fintype.card κ)) F)
      (e : κ ⊕ Fin (Fintype.card ι - Fintype.card κ) ≃ ι),
      (E * G).submatrix id e = Matrix.fromCols (1 : Matrix κ κ F) A := by
  classical
  let C := G.generatedBy
  obtain ⟨s, -, hs⟩ := TauCeti.exists_isInformationSet C
  have hcard_s : Fintype.card s = Fintype.card κ := by
    have h1 : s.ncard = Module.finrank F C := hs.ncard_eq_finrank
    have h2 : Module.finrank F C = Fintype.card κ := by
      dsimp only [C]
      rw [Matrix.finrank_generatedBy, hli.rank_matrix]
    rw [← Set.fintypeCard_eq_ncard s] at h1
    omega
  have hcard_sc : Fintype.card ↥(sᶜ) = Fintype.card ι - Fintype.card κ := by
    have hsum : Fintype.card s + Fintype.card ↥(sᶜ) = Fintype.card ι := by
      simpa using Fintype.card_congr (Equiv.Set.sumCompl s)
    omega
  let e_s : s ≃ κ := Fintype.equivOfCardEq hcard_s
  let e_c : Fin (Fintype.card ι - Fintype.card κ) ≃ ↥(sᶜ) :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans hcard_sc.symm)
  have hG : C.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hunit_sub : IsUnit (G.submatrix e_s (Subtype.val : s → ι)) :=
    hs.isUnit_submatrix_rows hG e_s
  let B : Matrix κ κ F := G.submatrix id (Subtype.val ∘ e_s.symm)
  have hB_eq : B = (G.submatrix e_s (Subtype.val : s → ι)).submatrix e_s.symm e_s.symm := by
    ext i j
    simp [B]
  have hunitB : IsUnit B := by
    rw [hB_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self,
      ← Matrix.isUnit_iff_isUnit_det]
    exact hunit_sub
  let E : Matrix κ κ F := B⁻¹
  have hunitE : IsUnit E := Matrix.isUnit_nonsing_inv_iff.mpr hunitB
  let e : κ ⊕ Fin (Fintype.card ι - Fintype.card κ) ≃ ι :=
    (Equiv.sumCongr e_s.symm e_c).trans (Equiv.Set.sumCompl s)
  let A : Matrix κ (Fin (Fintype.card ι - Fintype.card κ)) F :=
    (E * G).submatrix id (Subtype.val ∘ e_c)
  refine ⟨E, hunitE, A, e, ?_⟩
  ext r (j | j)
  · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromCols_apply_inl, e,
      Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
    have hmul : E * B = 1 :=
      Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hunitB)
    have hentry := congrFun (congrFun hmul r) j
    simpa [Matrix.mul_apply, B] using hentry
  · simp [A, e]

/-- Standard-form invariance: if `G' = (E * G).submatrix id e` is a standard form of `G` (via
invertible `E` and column equivalence `e`), then `G` is LCED if and only if `G'` is LCED. -/
theorem isLCEDMatrix_iff_standardForm
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {G : Matrix κ ι F} {E : Matrix κ κ F} (hE : IsUnit E) (e : ι' ≃ ι) :
    IsLCEDMatrix G ↔ IsLCEDMatrix ((E * G).submatrix id e) := by
  have hsub : (E * G).submatrix id e = (E * G).submatrix (Equiv.refl κ) e := rfl
  rw [hsub, isLCEDMatrix_submatrix_equiv_iff (E * G) (Equiv.refl κ) e, isLCEDMatrix_mul_left_iff hE]

/-- Left multiplication of `A` by a permutation matrix preserves the LCED property of `(I | A)`.
-/
theorem isLCEDMatrix_fromCols_one_mul_left_iff
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (A : Matrix κ μ F) (σ : Equiv.Perm κ) :
    IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) (Matrix.permMatrixHom (R := F) σ * A)) ↔
      IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) A) := by
  have heq : Matrix.fromCols (1 : Matrix κ κ F) (Matrix.permMatrixHom (R := F) σ * A) =
      Matrix.permMatrixHom (R := F) σ * Matrix.fromCols (1 : Matrix κ κ F) A *
        Matrix.permMatrixHom (R := F) (Equiv.sumCongr σ⁻¹ (1 : Equiv.Perm μ)) := by
    rw [permMatrixHom_sumCongr, map_one]
    ext i (j | j)
    · simp only [Matrix.fromCols_apply_inl, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, Matrix.one_apply, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hmul : Matrix.permMatrixHom (R := F) σ * Matrix.permMatrixHom (R := F) σ⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      have h := congrFun (congrFun hmul i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using h.symm
    · simp only [Matrix.fromCols_apply_inr, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add, Matrix.one_apply, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [heq, isLCEDMatrix_mul_perm_right_iff,
    isLCEDMatrix_mul_left_iff (isUnit_permMatrixHom σ)]

/-- Right multiplication of `A` by a permutation matrix preserves the LCED property of `(I | A)`.
-/
theorem isLCEDMatrix_fromCols_one_mul_right_iff
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (A : Matrix κ μ F) (τ : Equiv.Perm μ) :
    IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) (A * Matrix.permMatrixHom (R := F) τ)) ↔
      IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) A) := by
  have heq : Matrix.fromCols (1 : Matrix κ κ F) (A * Matrix.permMatrixHom (R := F) τ) =
      Matrix.fromCols (1 : Matrix κ κ F) A *
        Matrix.permMatrixHom (R := F) (Equiv.sumCongr (1 : Equiv.Perm κ) τ) := by
    rw [permMatrixHom_sumCongr, map_one]
    ext i (j | j)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [heq, isLCEDMatrix_mul_perm_right_iff]

/-- Row and column permutation equivalence for standard-form matrices: `(I | A)`, `(I | P_σ * A)`,
and `(I | A * P_τ)` are simultaneously LCED. -/
theorem isLCEDMatrix_fromCols_one_tfae
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (A : Matrix κ μ F) (σ : Equiv.Perm κ) (τ : Equiv.Perm μ) :
    List.TFAE [IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) A),
      IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) (Matrix.permMatrixHom (R := F) σ * A)),
      IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) (A * Matrix.permMatrixHom (R := F) τ))] := by
  tfae_have 1 ↔ 2 := (isLCEDMatrix_fromCols_one_mul_left_iff A σ).symm
  tfae_have 1 ↔ 3 := (isLCEDMatrix_fromCols_one_mul_right_iff A τ).symm
  tfae_finish

/-- If `A * P_τ * Aᵀ = c • 1` for some `c ≠ -1`, then `(I | A)` is LCED. -/
theorem isLCEDMatrix_fromCols_one_of_smul_one
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix κ μ F} {τ : Equiv.Perm μ} {c : F} (hc : c ≠ -1)
    (hA : A * Matrix.permMatrixHom (R := F) τ * Aᵀ = c • (1 : Matrix κ κ F)) :
    IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) A) := by
  rw [isLCEDMatrix_def]
  refine ⟨Equiv.sumCongr 1 τ, ?_⟩
  rw [fromCols_one_mul_permMatrixHom_sumCongr_mul_transpose, map_one, hA]
  have h1c : 1 + c ≠ 0 := fun h ↦ hc (eq_neg_of_add_eq_zero_right h)
  have hmat : (1 : Matrix κ κ F) + c • (1 : Matrix κ κ F) = (1 + c) • (1 : Matrix κ κ F) := by
    rw [add_smul, one_smul]
  rw [hmat]
  exact ⟨⟨(1 + c) • 1, (1 + c)⁻¹ • 1,
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ h1c, one_smul, one_mul],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ h1c, one_smul, one_mul]⟩, rfl⟩

/-- If `A * P_τ * Aᵀ` is nilpotent, then `(I | A)` is LCED. -/
theorem isLCEDMatrix_fromCols_one_of_isNilpotent
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix κ μ F} {τ : Equiv.Perm μ}
    (hN : IsNilpotent (A * Matrix.permMatrixHom (R := F) τ * Aᵀ)) :
    IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) A) := by
  rw [isLCEDMatrix_def]
  refine ⟨Equiv.sumCongr 1 τ, ?_⟩
  rw [fromCols_one_mul_permMatrixHom_sumCongr_mul_transpose, map_one]
  exact hN.isUnit_one_add

/-- In particular, if `A * Aᵀ` is nilpotent, then `(I | A)` is LCED. -/
theorem isLCEDMatrix_fromCols_one_of_isNilpotent_mul_transpose
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix κ μ F} (hN : IsNilpotent (A * Aᵀ)) :
    IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) A) := by
  apply isLCEDMatrix_fromCols_one_of_isNilpotent (τ := 1)
  simpa only [map_one, Matrix.mul_one] using hN

end StandardForm

/-! ### Necessary condition (`Theorem \ref{011}`), `Remark \ref{l2}`, and `Conjecture \ref{guess}`
-/

section NecessaryCondition

variable {F ι κ μ : Type*} [Field F] [Fintype ι]

/-- If `G` does not have full row rank, then `G` is not LCED. -/
theorem not_isLCEDMatrix_of_not_linearIndependent
    [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    {G : Matrix κ ι F} (h : ¬ LinearIndependent F G.row) :
    ¬ IsLCEDMatrix G :=
  fun hG ↦ h (linearIndependent_row_of_isLCEDMatrix hG)

/-- If every row of `G` sums to `0` and the all-ones vector lies in the row space of `G` (with
nonempty coordinate set `ι`), then `G` is not LCED. -/
theorem not_isLCEDMatrix_of_rowSum_zero_and_allOnes_mem
    [Nonempty ι] [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    {G : Matrix κ ι F}
    (hrow : ∀ r : κ, ∑ j : ι, G r j = 0)
    (hone : allOnes F ι ∈ G.generatedBy) :
    ¬ IsLCEDMatrix G := by
  obtain ⟨v, hv⟩ := Matrix.mem_generatedBy_iff.mp hone
  have hvne : v ≠ 0 := by
    intro h0
    rw [h0, Matrix.zero_vecMul] at hv
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact zero_ne_one (congrFun hv i₀)
  have hGe : G *ᵥ allOnes F ι = 0 := by
    ext r
    simp [Matrix.mulVec, dotProduct, hrow r]
  intro hLCED
  obtain ⟨σ, hunit⟩ := isLCEDMatrix_def.mp hLCED
  have hkill : (G * Matrix.permMatrixHom (R := F) σ * Gᵀ) *ᵥ v = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_transpose, hv, permMatrixHom_mulVec_allOnes, hGe]
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  exact hvne (hinj (hkill.trans (Matrix.mulVec_zero _).symm))

/-- Necessary condition for LCED matrices: if `G` fails to have full row rank, or if every row of
`G` sums to `0` and `(1, ..., 1)` belongs to the row space of `G`, then `G` is not LCED. -/
theorem not_isLCEDMatrix_of_nec
    [Nonempty ι] [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    {G : Matrix κ ι F}
    (h : G.rank < Fintype.card κ ∨ ((∀ r : κ, ∑ j : ι, G r j = 0) ∧ allOnes F ι ∈ G.generatedBy)) :
    ¬ IsLCEDMatrix G := by
  rcases h with hrank | ⟨hrow, hone⟩
  · exact fun hG ↦ (ne_of_lt hrank) (rank_eq_of_isLCEDMatrix hG)
  · exact not_isLCEDMatrix_of_rowSum_zero_and_allOnes_mem hrow hone

/-- The all-ones vector belongs to `G.generatedBy.euclideanDual` if and only if every row of `G`
sums to `0`. -/
theorem allOnes_mem_euclideanDual_iff_rowSum_zero
    [Fintype κ] (G : Matrix κ ι F) :
    allOnes F ι ∈ G.generatedBy.euclideanDual ↔ ∀ r : κ, ∑ j : ι, G r j = 0 := by
  rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff, funext_iff]
  simp [Matrix.mulVec, dotProduct]

/-- For a standard-form matrix `G = (I | A)`, the all-ones vector belongs to `G.generatedBy` if
and only if every column of `A` sums to `1`. -/
theorem allOnes_mem_generatedBy_fromCols_one_iff_colSum_one
    [Fintype κ] [DecidableEq κ] (A : Matrix κ μ F) :
    allOnes F (κ ⊕ μ) ∈ (Matrix.fromCols (1 : Matrix κ κ F) A).generatedBy ↔
      ∀ j : μ, ∑ i : κ, A i j = 1 := by
  rw [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨v, hv⟩ j
    have hv1 : v = allOnes F κ := by
      ext i
      have h := congrFun hv (Sum.inl i)
      simpa [Matrix.vecMul, dotProduct, Matrix.one_apply] using h
    rw [hv1] at hv
    have h := congrFun hv (Sum.inr j)
    simpa [Matrix.vecMul, dotProduct] using h
  · intro hcol
    refine ⟨allOnes F κ, ?_⟩
    ext (i | j)
    · simp [Matrix.vecMul, dotProduct, Matrix.one_apply]
    · simpa [Matrix.vecMul, dotProduct] using hcol j

/-- Every column sum of `fromCols 1 A` equals `1` if and only if every column sum of `A` equals
`1`. -/
theorem colSum_fromCols_one_eq_one_iff
    [Fintype κ] [DecidableEq κ] (A : Matrix κ μ F) :
    (∀ c : κ ⊕ μ, ∑ r : κ, Matrix.fromCols (1 : Matrix κ κ F) A r c = 1) ↔
      ∀ j : μ, ∑ i : κ, A i j = 1 := by
  constructor
  · intro h j
    simpa using h (Sum.inr j)
  · rintro h (i | j)
    · simp [Matrix.one_apply]
    · simpa using h j

/-- Coding-theoretic necessary condition: if `allOnes ∈ C ⊓ C.euclideanDual` (for nonempty `ι`),
then `C` is not LCED. -/
theorem not_isLCED_of_allOnes_mem_inf_euclideanDual
    [Nonempty ι] {C : LinearCode F ι}
    (h : allOnes F ι ∈ C ⊓ C.euclideanDual) :
    ¬ IsLCED C := by
  classical
  obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
  have hCG : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG
  rw [isLCED_iff_exists_perm_isUnit_mul_transpose hG hli]
  apply not_isLCEDMatrix_of_rowSum_zero_and_allOnes_mem
  · exact (allOnes_mem_euclideanDual_iff_rowSum_zero G).mp (hCG.symm ▸ h.2)
  · exact hCG.symm ▸ h.1

/-- Equivalence between `ConjectureLCEDFor F` and its standard-form matrix formulation over a fixed
field `F`. -/
theorem conjectureLCEDFor_iff_standardForm :
    ConjectureLCEDFor F ↔
      ∀ (k m : ℕ) (A : Matrix (Fin k) (Fin m) F),
        ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A) →
          (∀ i : Fin k, ∑ c : Fin k ⊕ Fin m,
            Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A i c = 0) ∧
          (∀ c : Fin k ⊕ Fin m, ∑ i : Fin k,
            Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A i c = 1) := by
  rw [conjectureLCEDFor_def]
  constructor
  · intro hConj k m A hnot
    by_cases hkm : k + m = 0
    · have hk : k = 0 := by omega
      have hm : m = 0 := by omega
      subst hk; subst hm
      exfalso
      apply hnot
      rw [isLCEDMatrix_def]
      refine ⟨1, ?_⟩
      have h1 : Matrix.fromCols (1 : Matrix (Fin 0) (Fin 0) F) A *
          Matrix.permMatrixHom (R := F) 1 *
          (Matrix.fromCols (1 : Matrix (Fin 0) (Fin 0) F) A)ᵀ =
          (1 : Matrix (Fin 0) (Fin 0) F) := Subsingleton.elim _ _
      rw [h1]
      exact isUnit_one
    · have : NeZero (k + m) := ⟨hkm⟩
      let e : Fin k ⊕ Fin m ≃ Fin (k + m) := finSumFinEquiv
      let G0 := Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A
      let G := G0.submatrix id e.symm
      have hGnot : ¬ IsLCEDMatrix G := by
        have hsub : G = G0.submatrix (Equiv.refl (Fin k)) e.symm := rfl
        rw [hsub, isLCEDMatrix_submatrix_equiv_iff]
        exact hnot
      have hli0 : LinearIndependent F G0.row := Matrix.linearIndependent_row_one_fromCols A
      have hli : LinearIndependent F G.row := by
        have hrow : G.row = LinearEquiv.funCongrLeft F F e.symm ∘ G0.row := rfl
        rw [hrow]
        exact hli0.map' (LinearEquiv.funCongrLeft F F e.symm).toLinearMap (LinearEquiv.ker _)
      have hCnot : ¬ IsLCED G.generatedBy := fun hC ↦
        hGnot ((isLCEDMatrix_iff_linearIndependent_and_isLCED G).mpr ⟨hli, hC⟩)
      have hall := hConj (k + m) G.generatedBy hCnot
      have hmap : G.generatedBy =
          G0.generatedBy.map (LinearEquiv.funCongrLeft F F e.symm : _ →ₗ[F] _) :=
        Matrix.generatedBy_submatrix_equiv G0 e.symm
      have h1 : allOnes F (Fin k ⊕ Fin m) ∈ G0.generatedBy := by
        have hm1 : allOnes F (Fin (k + m)) ∈
            G0.generatedBy.map (LinearEquiv.funCongrLeft F F e.symm : _ →ₗ[F] _) := hmap ▸ hall.1
        exact (Submodule.mem_map_equiv _).mp hm1
      have h2 : allOnes F (Fin k ⊕ Fin m) ∈ G0.generatedBy.euclideanDual := by
        rw [allOnes_mem_euclideanDual_iff_rowSum_zero]
        intro r
        simpa [G, e.symm.sum_comp] using (allOnes_mem_euclideanDual_iff_rowSum_zero G).mp hall.2 r
      exact ⟨(allOnes_mem_euclideanDual_iff_rowSum_zero G0).mp h2,
        (colSum_fromCols_one_eq_one_iff A).mpr
          ((allOnes_mem_generatedBy_fromCols_one_iff_colSum_one A).mp h1)⟩
  · intro hStd n _ C hCnot
    obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
    obtain ⟨E, hE, A, e, hstd⟩ := exists_standardForm_of_linearIndependent hli
    have hGnot : ¬ IsLCEDMatrix G := by
      rwa [← isLCED_iff_exists_perm_isUnit_mul_transpose hG hli]
    have hAnot : ¬ IsLCEDMatrix (Matrix.fromCols
        (1 : Matrix (Fin (Module.finrank F C)) (Fin (Module.finrank F C)) F) A) := by
      rw [← hstd, ← isLCEDMatrix_iff_standardForm hE e]
      exact hGnot
    obtain ⟨hrow, hcol⟩ :=
      hStd (Module.finrank F C) (Fintype.card (Fin n) - Fintype.card (Fin (Module.finrank F C)))
        A hAnot
    have hone_std : allOnes F _ ∈
        (Matrix.fromCols (1 : Matrix (Fin (Module.finrank F C))
          (Fin (Module.finrank F C)) F) A).generatedBy :=
      (allOnes_mem_generatedBy_fromCols_one_iff_colSum_one A).mpr
        ((colSum_fromCols_one_eq_one_iff A).mp hcol)
    have hEG_gen : (E * G).generatedBy = C := by
      rw [Matrix.generatedBy_mul_eq_of_isUnit E G hE,
        (LinearCode.isGeneratorMatrix_def C G).mp hG]
    rw [← hstd, Matrix.generatedBy_submatrix_equiv, hEG_gen, Submodule.mem_map_equiv] at hone_std
    have hmemC : allOnes F (Fin n) ∈ C := by
      have heq : (LinearEquiv.funCongrLeft F F e).symm (allOnes F _) = allOnes F (Fin n) := rfl
      exact heq ▸ hone_std
    have hmemD : allOnes F (Fin n) ∈ C.euclideanDual := by
      rw [← hEG_gen, allOnes_mem_euclideanDual_iff_rowSum_zero]
      intro r
      have hr := hrow r
      rw [← hstd] at hr
      simpa [e.sum_comp] using hr
    exact ⟨hmemC, hmemD⟩

/-- Equivalence between `ConjectureLCEDFor F` and the general full-row-rank matrix formulation
asserting that non-LCED full-row-rank matrices have row sums `0` and contain `allOnes`. -/
theorem conjectureLCEDFor_iff_matrix :
    ConjectureLCEDFor F ↔
      ∀ (k n : ℕ) [NeZero n] (G : Matrix (Fin k) (Fin n) F),
        LinearIndependent F G.row → ¬ IsLCEDMatrix G →
          (∀ r : Fin k, ∑ j : Fin n, G r j = 0) ∧ allOnes F (Fin n) ∈ G.generatedBy := by
  rw [conjectureLCEDFor_def]
  constructor
  · intro hConj k n _ G hli hGnot
    have hCnot : ¬ IsLCED G.generatedBy := fun hC ↦
      hGnot ((isLCEDMatrix_iff_linearIndependent_and_isLCED G).mpr ⟨hli, hC⟩)
    have hall := hConj n G.generatedBy hCnot
    exact ⟨(allOnes_mem_euclideanDual_iff_rowSum_zero G).mp hall.2, hall.1⟩
  · intro hMat n _ C hCnot
    obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
    have hCG : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG
    have hGnot : ¬ IsLCEDMatrix G := by
      rwa [← isLCED_iff_exists_perm_isUnit_mul_transpose hG hli]
    obtain ⟨hrow, hone⟩ := hMat (Module.finrank F C) n G hli hGnot
    exact ⟨hCG ▸ hone, hCG ▸ (allOnes_mem_euclideanDual_iff_rowSum_zero G).mpr hrow⟩

end NecessaryCondition

/-! ### Consequences of `Conjecture \ref{guess}` (`Proposition \ref{consequence}`) -/

section Consequences

variable {F : Type*} [Field F]

/-- Conditional non-divisibility criterion: assuming `ConjectureLCEDFor F`, if `ringChar F ∤ n`,
then every length-`n` linear code over `F` is LCED. -/
theorem isLCED_of_not_ringChar_dvd (hConj : ConjectureLCEDFor F)
    {n : ℕ} (hndvd : ¬ ringChar F ∣ n) (C : LinearCode F (Fin n)) :
    IsLCED C := by
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    exact hndvd (dvd_zero _)
  have : NeZero n := ⟨hn0⟩
  by_contra hnot
  have hall := conjectureLCEDFor_def F |>.mp hConj n C hnot
  have hdot : allOnes F (Fin n) ⬝ᵥ allOnes F (Fin n) = 0 :=
    Submodule.mem_euclideanDual.mp hall.2 (allOnes F (Fin n)) hall.1
  have hcast : (n : F) = 0 := by
    simpa [dotProduct] using hdot
  exact hndvd ((CharP.cast_eq_zero_iff F (ringChar F) n).mp hcast)

/-- Conditional monomial-complement existence over fields with more than two elements: assuming
`ConjectureLCEDFor F` and `∃ a : F, a ≠ 0 ∧ a ≠ 1`, every length-`n` linear code `C` over `F`
admits a code `D` monomially equivalent to `C.euclideanDual` such that `(C, D)` is an LCP of
codes. -/
theorem exists_isMonomialEquivalent_euclideanDual_and_isLCP
    (hConj : ConjectureLCEDFor F) (hcard : ∃ a : F, a ≠ 0 ∧ a ≠ 1)
    {n : ℕ} (C : LinearCode F (Fin n)) :
    ∃ D : LinearCode F (Fin n), IsMonomialEquivalent D C.euclideanDual ∧ IsLCP C D := by
  by_cases hLCED : IsLCED C
  · obtain ⟨D, hperm, hLCP⟩ := isLCED_def.mp hLCED
    exact ⟨D, hperm.isMonomialEquivalent, hLCP⟩
  · have hn0 : n ≠ 0 := by
      intro h0
      subst h0
      have hCtop : C = ⊤ := eq_top_iff.mpr fun x _ ↦ (Subsingleton.elim x 0).symm ▸ C.zero_mem
      exact hLCED (hCtop ▸ isLCED_top)
    have : NeZero n := ⟨hn0⟩
    obtain ⟨a, ha0, ha1⟩ := hcard
    obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
    obtain ⟨E, hE, A, e, hstd⟩ := exists_standardForm_of_linearIndependent hli
    have hk0 : Module.finrank F C ≠ 0 := fun hk ↦
      hLCED ((Submodule.finrank_eq_zero.mp hk).symm ▸ isLCED_bot)
    let k := Module.finrank F C
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
    let j0 : Fin n := e (Sum.inl i0)
    -- Let `G₁ = E * G` (which also generates `C`) and rescale column `j0` by `a`.
    let G₁ : Matrix (Fin k) (Fin n) F := E * G
    have hG₁_gen : C.IsGeneratorMatrix G₁ :=
      (LinearCode.isGeneratorMatrix_mul_iff C E G hE).mpr hG
    have hli₁ : LinearIndependent F G₁.row := by
      rw [← Matrix.vecMul_injective_iff]
      intro u v huv
      exact Matrix.vecMul_injective_iff_isUnit.mpr hE
        (Matrix.vecMul_injective_iff.mpr hli (by simpa only [G₁, Matrix.vecMul_vecMul] using huv))
    let u : Fin n → Fˣ := fun j ↦ if j = j0 then Units.mk0 a ha0 else 1
    let diagU : Matrix (Fin n) (Fin n) F := Matrix.diagonal (fun j ↦ (u j : F))
    have hdiag_unit : IsUnit diagU := ⟨⟨diagU, Matrix.diagonal (fun j ↦ ((u j)⁻¹ : F)),
      by dsimp [diagU]; rw [Matrix.diagonal_mul_diagonal]; ext i j; simp [Matrix.diagonal_apply,
        Matrix.one_apply],
      by dsimp [diagU]; rw [Matrix.diagonal_mul_diagonal]; ext i j; simp [Matrix.diagonal_apply,
        Matrix.one_apply]⟩, rfl⟩
    let G' : Matrix (Fin k) (Fin n) F := G₁ * diagU
    have hli' : LinearIndependent F G'.row := by
      rw [← Matrix.vecMul_injective_iff]
      intro x y hxy
      exact Matrix.vecMul_injective_iff.mpr hli₁
        (Matrix.vecMul_injective_iff_isUnit.mpr hdiag_unit
          (by simpa only [G', Matrix.vecMul_vecMul] using hxy))
    -- Row `i0` of `G₁` sums to `0` by `ConjectureLCEDFor`, while `G₁ i0 j0 = 1`.
    have hall := (conjectureLCEDFor_def F).mp hConj n C hLCED
    have hrow_G₁ : ∑ j : Fin n, G₁ i0 j = 0 := by
      have h := (allOnes_mem_euclideanDual_iff_rowSum_zero G₁).mp
        ((LinearCode.isGeneratorMatrix_def C G₁).mp hG₁_gen ▸ hall.2)
      exact h i0
    have hG₁_entry : G₁ i0 j0 = 1 := by
      have h := congrFun (congrFun hstd i0) (Sum.inl i0)
      simpa [G₁, j0] using h
    -- Hence row `i0` of `G'` sums to `a - 1 ≠ 0`.
    have hrow_G' : ∑ j : Fin n, G' i0 j ≠ 0 := by
      have hG'_apply : ∀ j : Fin n, G' i0 j = G₁ i0 j * (u j : F) := by
        intro j
        simp [G', diagU, Matrix.mul_diagonal]
      have hsum : ∑ j : Fin n, G' i0 j = (∑ j : Fin n, G₁ i0 j) + G₁ i0 j0 * (a - 1) := by
        simp_rw [hG'_apply]
        have hdiff : ∀ j : Fin n, G₁ i0 j * (u j : F) - G₁ i0 j =
            if j = j0 then G₁ i0 j0 * (a - 1) else 0 := by
          intro j
          by_cases hj : j = j0
          · subst hj
            simp [u, mul_sub]
          · simp [u, hj]
        have hsub : ∑ j : Fin n, (G₁ i0 j * (u j : F) - G₁ i0 j) = G₁ i0 j0 * (a - 1) := by
          simp_rw [hdiff]
          simp
        rw [Finset.sum_sub_distrib] at hsub
        exact eq_add_of_sub_eq' hsub
      rw [hsum, hrow_G₁, hG₁_entry, zero_add, one_mul]
      exact sub_ne_zero.mpr ha1
    -- Therefore `G'` is LCED by `ConjectureLCEDFor`.
    have hG'_LCED : IsLCEDMatrix G' := by
      by_contra hG'_not
      have hmat := (conjectureLCEDFor_iff_matrix.mp hConj) k n G' hli' hG'_not
      exact hrow_G' (hmat.1 i0)
    obtain ⟨σ, hunit_prod⟩ := isLCEDMatrix_def.mp hG'_LCED
    -- Let `H = G₁ * diagU * P_{σ⁻¹} * diagU`, which checks a code `D` monomially equivalent to
    -- `C.euclideanDual` and satisfies `G₁ * Hᵀ = G' * P_σ * G'ᵀ` invertible.
    let M : Matrix (Fin n) (Fin n) F := diagU * Matrix.permMatrixHom (R := F) σ⁻¹ * diagU
    let H : Matrix (Fin k) (Fin n) F := G₁ * M
    have hM_unit : IsUnit M :=
      (hdiag_unit.mul (isUnit_permMatrixHom σ⁻¹)).mul hdiag_unit
    have hliH : LinearIndependent F H.row := by
      rw [← Matrix.vecMul_injective_iff]
      intro x y hxy
      have h1 : (x ᵥ* G₁) ᵥ* M = (y ᵥ* G₁) ᵥ* M := by
        simpa only [H, Matrix.vecMul_vecMul] using hxy
      exact Matrix.vecMul_injective_iff.mpr hli₁
        (Matrix.vecMul_injective_iff_isUnit.mpr hM_unit h1)
    let D : LinearCode F (Fin n) := H.checkedBy
    -- Show `D` is monomially equivalent to `C.euclideanDual`.
    let w : Fin n → Fˣ := fun j ↦ (u j * u (σ j))⁻¹
    have hD_map : C.euclideanDual.map (monomialEquiv w σ : (Fin n → F) →ₗ[F] (Fin n → F)) = D := by
      ext y
      have hdual_eq : C.euclideanDual = G₁.checkedBy := by
        rw [Matrix.checkedBy_eq_euclideanDual_generatedBy,
          (LinearCode.isGeneratorMatrix_def C G₁).mp hG₁_gen]
      rw [Submodule.mem_map_equiv, hdual_eq, Matrix.mem_checkedBy_iff]
      dsimp only [D]
      rw [Matrix.mem_checkedBy_iff]
      have hMy : M *ᵥ y = (monomialEquiv w σ).symm y := by
        ext j
        have h1 : (Matrix.permMatrixHom (R := F) σ⁻¹ * diagU) *ᵥ y =
            fun r ↦ (u (σ r) : F) * y (σ r) := by
          rw [← Matrix.mulVec_mulVec, permMatrixHom_mulVec]
          ext r
          simp [diagU, Matrix.mulVec_diagonal, Equiv.Perm.inv_def]
        have h2 : M *ᵥ y = diagU *ᵥ ((Matrix.permMatrixHom (R := F) σ⁻¹ * diagU) *ᵥ y) := by
          simp [M, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        rw [h2, h1]
        simp only [diagU, Matrix.mulVec_diagonal, monomialEquiv_symm_apply, w, inv_inv,
          Units.val_mul]
        ring
      have hHM : H *ᵥ y = G₁ *ᵥ (M *ᵥ y) := by
        simp [H, Matrix.mulVec_mulVec]
      rw [hHM, hMy]
    have hmon : IsMonomialEquivalent D C.euclideanDual :=
      (isMonomialEquivalent_iff.mpr ⟨w, σ, hD_map⟩).symm
    have hdim : Module.finrank F C + Module.finrank F D = n := by
      rw [hmon.finrank_eq]
      simpa using Submodule.finrank_add_finrank_euclideanDual C
    have hprod : G₁ * Hᵀ = G' * Matrix.permMatrixHom (R := F) σ * G'ᵀ := by
      have hMt : Mᵀ = diagU * Matrix.permMatrixHom (R := F) σ * diagU := by
        simp only [M, Matrix.transpose_mul, transpose_permMatrixHom, inv_inv, diagU,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
      simp only [H, G', Matrix.transpose_mul, hMt, diagU, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    refine ⟨D, hmon, ?_⟩
    exact (isLCP_iff_finrank_and_isUnit_mul_transpose hG₁_gen hli₁
      (Matrix.isParityCheckMatrix_checkedBy H) hliH).mpr
      ⟨by simpa only [Fintype.card_fin] using hdim, hprod ▸ hunit_prod⟩

/-- Finite-field specialization: for `F` finite with `2 < Fintype.card F`, assuming
`ConjectureLCEDFor F`, every length-`n` code over `F` admits a monomially dual-equivalent
complement. -/
theorem exists_isMonomialEquivalent_euclideanDual_and_isLCP_of_two_lt_card
    [Fintype F] (hConj : ConjectureLCEDFor F) (hq : 2 < Fintype.card F)
    {n : ℕ} (C : LinearCode F (Fin n)) :
    ∃ D : LinearCode F (Fin n), IsMonomialEquivalent D C.euclideanDual ∧ IsLCP C D := by
  classical
  have hcard : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
    have hlt : ({(0 : F), 1} : Finset F).card < (Finset.univ : Finset F).card := by
      have hle : ({(0 : F), 1} : Finset F).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]
      omega
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha.1, ha.2⟩
  exact exists_isMonomialEquivalent_euclideanDual_and_isLCP hConj hcard C

end Consequences

/-! ### Examples (`Examples \ref{ex1}, \ref{ex2}, \ref{ex3}`) -/

section Examples

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The `2 × 3` ternary generator matrix `[[1, 0, 2], [0, 1, 2]]` over `ZMod 3`. -/
def exampleEx1Matrix : Matrix (Fin 2) (Fin 3) (ZMod 3) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2

/-- The ternary matrix `[[1, 0, 2], [0, 1, 2]]` over `ZMod 3` is not LCED. -/
theorem example_ex1_not_isLCEDMatrix : ¬ IsLCEDMatrix exampleEx1Matrix := by
  apply not_isLCEDMatrix_of_rowSum_zero_and_allOnes_mem
  · intro r
    fin_cases r <;> decide
  · rw [Matrix.mem_generatedBy_iff]
    refine ⟨fun _ ↦ 1, ?_⟩
    ext j
    fin_cases j <;> decide

/-- The ternary `[3, 2]` linear code generated by `exampleEx1Matrix` is not LCED. -/
theorem example_ex1_not_isLCED : ¬ IsLCED exampleEx1Matrix.generatedBy := by
  intro hC
  apply example_ex1_not_isLCEDMatrix
  rw [isLCEDMatrix_iff_linearIndependent_and_isLCED]
  refine ⟨?_, hC⟩
  rw [← Matrix.vecMul_injective_iff]
  intro u v huv
  ext i
  fin_cases i
  · simpa [exampleEx1Matrix, Matrix.vecMul, dotProduct] using congrFun huv 0
  · simpa [exampleEx1Matrix, Matrix.vecMul, dotProduct] using congrFun huv 1

/-- Every full-row-rank matrix over `ℝ` is LCED, since `G * Gᵀ` is invertible. -/
theorem example_ex2_real_isLCEDMatrix
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {G : Matrix κ ι ℝ} (hli : LinearIndependent ℝ G.row) :
    IsLCEDMatrix G := by
  rw [isLCEDMatrix_def]
  refine ⟨1, ?_⟩
  rw [map_one, Matrix.mul_one, ← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin,
    injective_iff_map_eq_zero]
  intro v hv
  have hv' : (G * Gᵀ) *ᵥ v = 0 := by simpa only [Matrix.mulVecLin_apply] using hv
  have hsq : ∑ j : ι, (v ᵥ* G) j ^ 2 = 0 := by
    have hdot : v ⬝ᵥ ((G * Gᵀ) *ᵥ v) = 0 := by rw [hv', dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec] at hdot
    simpa [dotProduct, pow_two] using hdot
  have hvG : v ᵥ* G = 0 := by
    ext j
    have h0 : (v ᵥ* G) j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hsq j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp h0
  exact Matrix.vecMul_injective_iff.mpr hli (hvG.trans (Matrix.zero_vecMul G).symm)

/-- A `4 × 6` binary matrix over `ZMod 2` generating a non-LCD LCED code. -/
def exampleEx3Matrix : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 1 | 0, 5 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0 | 1, 4 => 1 | 1, 5 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 0 | 2, 5 => 1
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 1 | 3, 5 => 1

/-- The `4 × 6` binary matrix `exampleEx3Matrix` satisfies `det (G * Gᵀ) = 0` (so its code is not
LCD), yet `G` is LCED via the permutation `(0 4)(1 5)`. -/
theorem example_ex3_binary_not_isLCD_and_isLCED :
    (exampleEx3Matrix * exampleEx3Matrixᵀ).det = 0 ∧
      ¬ exampleEx3Matrix.generatedBy.IsLCD ∧
      IsLCEDMatrix exampleEx3Matrix := by
  have hdet0 : (exampleEx3Matrix * exampleEx3Matrixᵀ).det = 0 := by
    decide
  have hnotLCD : ¬ exampleEx3Matrix.generatedBy.IsLCD := by
    intro hLCD
    have hli : LinearIndependent (ZMod 2) exampleEx3Matrix.row := by
      rw [← Matrix.vecMul_injective_iff]
      intro u v huv
      ext i
      fin_cases i
      · simpa [exampleEx3Matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_four] using congrFun huv 0
      · simpa [exampleEx3Matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_four] using congrFun huv 1
      · simpa [exampleEx3Matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_four] using congrFun huv 2
      · simpa [exampleEx3Matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_four] using congrFun huv 3
    have hne := (Matrix.generatedBy_isLCD_iff_det_mul_transpose_ne_zero hli).mp hLCD
    exact hne hdet0
  have hLCED : IsLCEDMatrix exampleEx3Matrix := by
    rw [isLCEDMatrix_iff_det_ne_zero]
    refine ⟨Equiv.swap (0 : Fin 6) 4 * Equiv.swap (1 : Fin 6) 5, ?_⟩
    decide
  exact ⟨hdet0, hnotLCD, hLCED⟩

end Examples

end Papers.arxiv_2408_05509
