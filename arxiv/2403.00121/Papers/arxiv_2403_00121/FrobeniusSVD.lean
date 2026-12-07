module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Emelianenko, Guy B. Oldaker IV, "On the
   Optimality of CVOD-based Column Selection", arXiv:2403.00121v2,
   https://arxiv.org/abs/2403.00121v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning

import PaperLib.NumericalAnalysis.ModelReduction.GappyPod
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Frobenius Norm, Orthogonal Projectors, Thin QR, and Truncated SVD Helpers

Supporting Frobenius-norm, orthogonal-projector, thin-QR pseudoinverse, and top-`r` left
singular subspace lemmas for real matrices used across the formalization of `arXiv:2403.00121`.

## Main declarations

- `Papers.arxiv_2403_00121.frobenius_norm_sq_eq_sum_sq`
- `Papers.arxiv_2403_00121.frobenius_norm_sq_eq_sum_col`
- `Papers.arxiv_2403_00121.frobenius_norm_fromCols_sq`
- `Papers.arxiv_2403_00121.frobenius_norm_fromRows_sq`
- `Papers.arxiv_2403_00121.frobenius_norm_fromBlocks_sq`
- `Papers.arxiv_2403_00121.frobenius_norm_submatrix_col_le`
- `Papers.arxiv_2403_00121.isOrthonormalCols_iff_isUnitaryCols`
- `Papers.arxiv_2403_00121.frobenius_norm_sq_pythagoras_of_isOrthonormalCols`
- `Papers.arxiv_2403_00121.frobenius_norm_one_sub_mul_pinv_le`
- `Papers.arxiv_2403_00121.frobenius_norm_one_sub_mul_pinv_submatrix_le`
- `Papers.arxiv_2403_00121.pinv_eq_inv_mul_transpose_of_thin_qr`
- `Papers.arxiv_2403_00121.frobenius_norm_one_sub_isTopLeftSingularBasis_sq`
- `Papers.arxiv_2403_00121.frobenius_norm_sub_truncatedSVD_sq_add_truncatedSVD_sq`
- `Papers.arxiv_2403_00121.frobenius_norm_mul_isTopLeftSingularBasis_sq`
- `Papers.arxiv_2403_00121.sq_singularValue_last_le_frobenius_norm_sub_truncatedSVD_sq`
- `Papers.arxiv_2403_00121.singularValue_zero_eq_of_le_of_attained`
- `Papers.arxiv_2403_00121.frobenius_norm_sq_eq_sum_singularValue_of_card`
- `Papers.arxiv_2403_00121.isTopLeftSingularBasis_one_of_bounds`
- `Papers.arxiv_2403_00121.diagGram_singularValue_zero_and_basis`
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2403_00121

/-! ### Frobenius Norm Sum, Block, and Submatrix Identities -/

section FrobeniusBlocks

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm of a real matrix as a double sum over entries. -/
theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- Squared Frobenius norm of a real matrix summed column-by-column. -/
theorem frobenius_norm_sq_eq_sum_col {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ j : n, ∑ i : m, (A i j) ^ 2 :=
  (frobenius_norm_sq_eq_sum_sq A).trans Finset.sum_comm

/-- Squared Frobenius norm of a real matrix expressed via `Matrix.trace`. -/
theorem frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_sq_eq_sum_col]
  simp [Matrix.trace, Matrix.mul_apply, sq]

/-- Squared Frobenius norm of a column-concatenated matrix `Matrix.fromCols A B`. -/
theorem frobenius_norm_fromCols_sq {m n₁ n₂ : Type*} [Fintype m] [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) :
    ‖Matrix.fromCols A B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_col, frobenius_norm_sq_eq_sum_col, frobenius_norm_sq_eq_sum_col,
    Fintype.sum_sum_type]
  simp

/-- Squared Frobenius norm of a row-concatenated matrix `Matrix.fromRows A B`. -/
theorem frobenius_norm_fromRows_sq {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    ‖Matrix.fromRows A B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    Fintype.sum_sum_type]
  simp

/-- Squared Frobenius norm of a `2 × 2` block matrix `Matrix.fromBlocks A B C D`. -/
theorem frobenius_norm_fromBlocks_sq {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₁ n₂ ℝ) (C : Matrix m₂ n₁ ℝ) (D : Matrix m₂ n₂ ℝ) :
    ‖Matrix.fromBlocks A B C D‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 + ‖D‖ ^ 2 := by
  rw [← Matrix.fromRows_fromCols_eq_fromBlocks, frobenius_norm_fromRows_sq,
    frobenius_norm_fromCols_sq, frobenius_norm_fromCols_sq]
  ring

/-- Extracting an injective subset of columns does not increase the Frobenius norm. -/
theorem frobenius_norm_submatrix_col_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) {f : k → n} (hf : Function.Injective f) :
    ‖A.submatrix id f‖ ≤ ‖A‖ := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_col, frobenius_norm_sq_eq_sum_col]
  simp only [Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_image (f := fun j ↦ ∑ i : m, (A i j) ^ 2)
    (fun a _ b _ hab ↦ hf hab)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end FrobeniusBlocks

/-! ### Orthogonal Projectors and Thin QR Pseudoinverse Identities -/

section ProjectorsAndQR

open scoped Matrix.Norms.Frobenius

private lemma real_conjTranspose_eq_transpose {m n : Type*} (A : Matrix m n ℝ) : Aᴴ = Aᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

/-- Over `ℝ`, `Matrix.IsOrthonormalCols` coincides with `Matrix.IsUnitaryCols`. -/
theorem isOrthonormalCols_iff_isUnitaryCols {m r : Type*} [Fintype m] [DecidableEq r]
    (Q : Matrix m r ℝ) :
    Q.IsOrthonormalCols ↔ Q.IsUnitaryCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.isUnitaryCols_iff, real_conjTranspose_eq_transpose]

/-- Pythagorean Frobenius norm decomposition for an orthonormal-column projector `Q * Qᵀ`. -/
theorem frobenius_norm_sq_pythagoras_of_isOrthonormalCols {m r n : Type*}
    [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r] [Fintype n]
    {Q : Matrix m r ℝ} (hQ : Q.IsOrthonormalCols) (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ‖(1 - Q * Qᵀ) * A‖ ^ 2 + ‖Q * Qᵀ * A‖ ^ 2 := by
  have hQpinv : Qᵀ.pinv = Q := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.isOrthonormalCols_iff.mp hQ, Matrix.one_mul]
    · rw [Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hQ, Matrix.mul_one]
    · rw [Matrix.isOrthonormalCols_iff.mp hQ]
      exact Matrix.isHermitian_one
    · rw [Matrix.IsHermitian, real_conjTranspose_eq_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose]
  have hQQ : Qᵀ.pinv * Qᵀ = Q * Qᵀ := by rw [hQpinv]
  have hT := Matrix.frobenius_norm_sq_eq_add_nullSpaceProj Aᵀ Qᵀ
  have hnull : (Aᵀ * Qᵀ.nullSpaceProj)ᵀ = (1 - Q * Qᵀ) * A := by
    rw [Matrix.nullSpaceProj_def, hQQ, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
  have hproj : (Aᵀ * Qᵀ.pinv * Qᵀ)ᵀ = Q * Qᵀ * A := by
    rw [Matrix.mul_assoc, hQQ, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.frobenius_norm_transpose A, hT, ← Matrix.frobenius_norm_transpose (Aᵀ * _), hnull,
    ← Matrix.frobenius_norm_transpose (Aᵀ * Qᵀ.pinv * Qᵀ), hproj, add_comm]

/-- Complementary Moore–Penrose projector `(1 - C * C.pinv)` does not increase Frobenius norm. -/
theorem frobenius_norm_one_sub_mul_pinv_le {m k n : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [Fintype n]
    (C : Matrix m k ℝ) (A : Matrix m n ℝ) :
    ‖(1 - C * C.pinv) * A‖ ≤ ‖A‖ := by
  classical
  have hC : Cᵀ.pinvᵀ = C.pinv := by
    rw [← real_conjTranspose_eq_transpose C, Matrix.pinv_conjTranspose,
      real_conjTranspose_eq_transpose, Matrix.transpose_transpose]
  have hmul : (Aᵀ * Cᵀ.nullSpaceProj)ᵀ = (1 - C * C.pinv) * A := by
    rw [Matrix.nullSpaceProj_def, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_mul, hC, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
  rw [← Matrix.frobenius_norm_transpose ((1 - C * C.pinv) * A), ← hmul,
    ← Matrix.frobenius_norm_transpose A]
  exact Matrix.frobenius_norm_mul_nullSpaceProj_le Aᵀ Cᵀ

/-- Enlarging the column set `C₁` to `C` decreases the complementary projector residual
`‖(1 - C * C.pinv) * V‖ ≤ ‖(1 - C₁ * C₁.pinv) * V‖`. -/
theorem frobenius_norm_one_sub_mul_pinv_submatrix_le {m k k₁ p : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [Fintype k₁] [Fintype p]
    (C : Matrix m k ℝ) (f : k₁ → k) (V : Matrix m p ℝ) :
    ‖(1 - C * C.pinv) * V‖ ≤ ‖(1 - (C.submatrix id f) * (C.submatrix id f).pinv) * V‖ := by
  classical
  set P : Matrix m m ℝ := 1 - C * C.pinv
  set C₁ : Matrix m k₁ ℝ := C.submatrix id f
  have hMC : P * C = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]
  have hMC₁ : P * C₁ = 0 := by
    ext i b
    have hcol : (P * C₁) i b = (P * C) i (f b) := by
      simp only [C₁, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    rw [hcol, hMC]
    simp
  have hcomp : P * ((1 - C₁ * C₁.pinv) * V) = P * V := by
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hMC₁,
      Matrix.zero_mul, sub_zero]
  rw [← hcomp]
  exact frobenius_norm_one_sub_mul_pinv_le C ((1 - C₁ * C₁.pinv) * V)

/-- Thin-QR pseudoinverse identities: if `C = Q * R` with `Q.IsOrthonormalCols` and `R` invertible,
then `C.pinv = R⁻¹ * Qᵀ`, `C * C.pinv = Q * Qᵀ`, and `spectralNorm R⁻¹ = spectralNorm C.pinv`. -/
theorem pinv_eq_inv_mul_transpose_of_thin_qr {m r : Type*}
    [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {C Q : Matrix m r ℝ} {R : Matrix r r ℝ}
    (hQ : Q.IsOrthonormalCols) (hR : IsUnit R.det) (hC : C = Q * R) :
    C.pinv = R⁻¹ * Qᵀ ∧ C * C.pinv = Q * Qᵀ ∧
      Matrix.spectralNorm R⁻¹ = Matrix.spectralNorm C.pinv := by
  have hQ' : Q.IsUnitaryCols := (isOrthonormalCols_iff_isUnitaryCols Q).mp hQ
  have hR_unit : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr hR
  have hRt_det : IsUnit Rᵀ.det := by simpa using hR
  have hC_inj : Function.Injective C.mulVec := by
    rw [hC]
    exact fun x y hxy ↦ (Matrix.mulVec_injective_iff_isUnit.mpr hR_unit)
      (hQ'.mulVec_injective (by simpa only [Matrix.mulVec_mulVec] using hxy))
  have hCpinv : C.pinv = R⁻¹ * Qᵀ := by
    have h1 : (Cᵀ * C)⁻¹ = R⁻¹ * (Rᵀ)⁻¹ := by
      rw [hC, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ,
        Matrix.isOrthonormalCols_iff.mp hQ, Matrix.one_mul]
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Rᵀ)⁻¹, Matrix.nonsing_inv_mul _ hRt_det,
        Matrix.one_mul, Matrix.nonsing_inv_mul _ hR]
    rw [Matrix.pinv_eq_of_mulVec_injective hC_inj, real_conjTranspose_eq_transpose, h1, hC,
      Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Rᵀ)⁻¹,
      Matrix.nonsing_inv_mul _ hRt_det, Matrix.one_mul]
  have hCCpinv : C * C.pinv = Q * Qᵀ := by
    rw [hCpinv, hC, Matrix.mul_assoc, ← Matrix.mul_assoc R,
      Matrix.mul_nonsing_inv _ hR, Matrix.one_mul]
  have hspec : Matrix.spectralNorm R⁻¹ = Matrix.spectralNorm C.pinv := by
    refine le_antisymm ?_ ?_
    · calc Matrix.spectralNorm R⁻¹ = Matrix.spectralNorm (R⁻¹ * (Qᵀ * Q)) := by
            rw [Matrix.isOrthonormalCols_iff.mp hQ, Matrix.mul_one]
        _ = Matrix.spectralNorm ((R⁻¹ * Qᵀ) * Q) := by rw [Matrix.mul_assoc]
        _ ≤ Matrix.spectralNorm (R⁻¹ * Qᵀ) * Matrix.spectralNorm Q := Matrix.spectralNorm_mul_le _ _
        _ ≤ Matrix.spectralNorm C.pinv * 1 := by
            rw [hCpinv]
            exact mul_le_mul_of_nonneg_left hQ.spectralNorm_le_one (Matrix.spectralNorm_nonneg _)
        _ = Matrix.spectralNorm C.pinv := mul_one _
    · rw [hCpinv]
      calc Matrix.spectralNorm (R⁻¹ * Qᵀ)
          ≤ Matrix.spectralNorm R⁻¹ * Matrix.spectralNorm Qᵀ := Matrix.spectralNorm_mul_le _ _
        _ ≤ Matrix.spectralNorm R⁻¹ * 1 := by
            rw [Matrix.spectralNorm_transpose]
            exact mul_le_mul_of_nonneg_left hQ.spectralNorm_le_one (Matrix.spectralNorm_nonneg _)
        _ = Matrix.spectralNorm R⁻¹ := mul_one _
  exact ⟨hCpinv, hCCpinv, hspec⟩

end ProjectorsAndQR

/-! ### Top-`r` Left Singular Subspace and Truncated SVD Frobenius Identities -/

section SingularSubspaceFrobenius

open scoped Matrix.Norms.Frobenius

private lemma trace_eq_sum_orthonormalBasis_inner {m ι : Type*}
    [Fintype m] [DecidableEq m] [Fintype ι]
    (M : Matrix m m ℝ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ m)) :
    M.trace = ∑ j : ι, ⟪b j, M.toEuclideanLin (b j)⟫_ℝ := by
  classical
  let e := EuclideanSpace.basisFun m ℝ
  have htr : M.trace = (LinearMap.toMatrix b.toBasis b.toBasis M.toEuclideanLin).trace := by
    calc M.trace = (LinearMap.toMatrix e.toBasis e.toBasis M.toEuclideanLin).trace := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
      _ = LinearMap.trace ℝ (EuclideanSpace ℝ m) M.toEuclideanLin :=
          (LinearMap.trace_eq_matrix_trace ℝ e.toBasis M.toEuclideanLin).symm
      _ = (LinearMap.toMatrix b.toBasis b.toBasis M.toEuclideanLin).trace :=
          LinearMap.trace_eq_matrix_trace ℝ b.toBasis M.toEuclideanLin
  rw [htr, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, b.repr_apply_apply]

private lemma sum_sq_singularValues_lt_eq_truncatedSVD_sq {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (r : ℕ) :
    ‖A.truncatedSVD r‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < r),
        (A.toEuclideanLin.singularValues j) ^ 2 := by
  classical
  let L := A.toEuclideanLin
  let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < r}
  let e := EuclideanSpace.basisFun n ℝ
  let f := EuclideanSpace.basisFun m ℝ
  have hF : ‖A.truncatedSVD r‖ =
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) (Matrix.toEuclideanLin (A.truncatedSVD r)) := by
    rw [← LinearMap.frobenius_norm_toMatrix _ e f, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  rw [hF, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply v]
  have happly (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n))) :
      ‖Matrix.toEuclideanLin (A.truncatedSVD r) (v i)‖ ^ 2 =
        if (i : ℕ) < r then L.singularValues i ^ 2 else 0 := by
    have htr : Matrix.toEuclideanLin (A.truncatedSVD r) (v i) = L (V.starProjection (v i)) := by
      rw [Matrix.truncatedSVD_def]
      simp [L, V, v]
    rw [htr]
    by_cases hi : (i : ℕ) < r
    · rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hi),
        L.norm_apply_rightSingularBasis i]
      simp [hi]
    · have horth : v i ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi
      rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero, norm_zero,
        zero_pow two_ne_zero]
      simp [hi]
  simp_rw [happly, ← Finset.sum_filter]
  have hn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  have hm : Module.finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
  have hle : min (Fintype.card n) (Fintype.card m) ≤ Module.finrank ℝ (EuclideanSpace ℝ n) :=
    hn ▸ Nat.min_le_left _ _
  symm
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE hle j)
    (fun j hj _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hj ⊢
      exact hj)
    (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective hle h)
    (fun i hi hne ↦ ?_)
    (fun _ _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have him : (i : ℕ) < min (Fintype.card n) (Fintype.card m) := by
    refine lt_min (hn ▸ i.isLt) (lt_of_not_ge fun hge ↦ hne ?_)
    rw [L.singularValues_of_finrank_le_right (hm ▸ hge), zero_pow two_ne_zero]
  exact ⟨⟨i, him⟩, by simp [hi], hne, by ext; rfl⟩

/-- Pythagorean identity for `Matrix.truncatedSVD`:
`‖A - A.truncatedSVD r‖ ^ 2 + ‖A.truncatedSVD r‖ ^ 2 = ‖A‖ ^ 2`. -/
theorem frobenius_norm_sub_truncatedSVD_sq_add_truncatedSVD_sq {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (r : ℕ) :
    ‖A - A.truncatedSVD r‖ ^ 2 + ‖A.truncatedSVD r‖ ^ 2 = ‖A‖ ^ 2 := by
  classical
  rw [Matrix.frobenius_norm_sub_truncatedSVD_sq, sum_sq_singularValues_lt_eq_truncatedSVD_sq]
  have hzero : A - A.truncatedSVD 0 = A := by rw [Matrix.truncatedSVD_zero, sub_zero]
  have hfull := Matrix.frobenius_norm_sub_truncatedSVD_sq A 0
  rw [hzero] at hfull
  have hfilt : Finset.univ.filter
      (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ 0 ≤ (j : ℕ)) = Finset.univ := by
    ext j; simp
  rw [hfilt] at hfull
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < r)
    (fun j ↦ (A.toEuclideanLin.singularValues j) ^ 2)
  simp_rw [not_lt] at hsplit
  rw [hfull, add_comm, ← hsplit]

/-- Squared Frobenius truncation error is invariant under transpose:
`‖Aᵀ - Aᵀ.truncatedSVD r‖ ^ 2 = ‖A - A.truncatedSVD r‖ ^ 2`. -/
theorem frobenius_norm_transpose_sub_truncatedSVD_sq {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (r : ℕ) :
    ‖Aᵀ - Aᵀ.truncatedSVD r‖ ^ 2 = ‖A - A.truncatedSVD r‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sub_truncatedSVD_sq, Matrix.frobenius_norm_sub_truncatedSVD_sq]
  have hsv : ∀ j : ℕ, Aᵀ.toEuclideanLin.singularValues j = A.toEuclideanLin.singularValues j := by
    intro j
    have hconj : Aᵀ = Aᴴ := real_conjTranspose_eq_transpose A
    rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  refine Finset.sum_bij_ne_zero
    (fun j _ _ ↦ ⟨j.1, lt_min (Nat.lt_of_lt_of_le j.isLt (Nat.min_le_right _ _))
      (Nat.lt_of_lt_of_le j.isLt (Nat.min_le_left _ _))⟩)
    (fun j hj _ ↦ by simpa using hj)
    (fun a _ _ b _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi hne ↦ ⟨⟨i.1, lt_min (Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))
        (Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))⟩,
      by simpa using hi, by simpa [hsv i.1] using hne, by ext; rfl⟩)
    (fun j _ _ ↦ by simp [hsv j.1])

/-- For any top-`r` left singular basis `U` of `A : Matrix m n ℝ` (`r ≤ Fintype.card m`),
the projected matrix `Uᵀ * A` attains the truncated SVD Frobenius norm:
`‖Uᵀ * A‖ ^ 2 = ‖A.truncatedSVD r‖ ^ 2`. -/
theorem frobenius_norm_mul_isTopLeftSingularBasis_sq {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {r : ℕ} (hr : r ≤ Fintype.card m) {U : Matrix m (Fin r) ℝ}
    (hU : Matrix.IsTopLeftSingularBasis A r U) :
    ‖Uᵀ * A‖ ^ 2 = ‖A.truncatedSVD r‖ ^ 2 := by
  by_cases hr0 : r = 0
  · subst hr0
    have hU0 : U = 0 := by ext i j; exact Fin.elim0 j
    simp [hU0]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
  let b₀ := Aᵀ.toEuclideanLin.rightSingularBasis
  let b : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m) :=
    b₀.reindex (finCongr hdim)
  let L : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.range U.toEuclideanLin
  let P : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m := L.starProjection
  have hP_mat : (U * Uᵀ).toEuclideanLin = (P : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m) :=
    LinearMap.ext fun x ↦
      ContinuousLinearMap.ext_iff.mp hU.1.toEuclideanLin_mul_transpose_eq_starProjection x
  have hT_eq : (A * Aᵀ).toEuclideanLin = Aᵀ.toEuclideanLin.adjoint ∘ₗ Aᵀ.toEuclideanLin := by
    have hconj : Aᵀ = Aᴴ := real_conjTranspose_eq_transpose A
    rw [show Aᵀ.toEuclideanLin.adjoint = A.toEuclideanLin by
      rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_adjoint]]
    exact LinearMap.ext fun x ↦ by
      ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A Aᵀ) i).symm
  have hb_eig : ∀ j : Fin (Fintype.card m),
      (A * Aᵀ).toEuclideanLin (b j) = (A.singularValue j.1 ^ 2) • b j := fun j ↦ by
    rw [hT_eq]
    have h1 := Aᵀ.toEuclideanLin.adjoint_comp_self_rightSingularBasis (finCongr hdim.symm j)
    have hsv : Aᵀ.toEuclideanLin.singularValues j.1 = A.singularValue j.1 := by
      rw [← Matrix.singularValue_def Aᵀ j.1, Matrix.singularValue_transpose,
        Matrix.singularValue_def]
    simpa [b, b₀, hsv] using h1
  have hP_comm : ∀ x, P ((A * Aᵀ).toEuclideanLin x) = (A * Aᵀ).toEuclideanLin (P x) := by
    intro x
    have hL : ∀ y ∈ L, (A * Aᵀ).toEuclideanLin y ∈ L := hU.2.1
    have hLperp : ∀ z ∈ Lᗮ, (A * Aᵀ).toEuclideanLin z ∈ Lᗮ := by
      intro z hz y hy
      have hsym : (A * Aᵀ).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hadj : (A * Aᵀ).toEuclideanLin.adjoint = (A * Aᵀ).toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, real_conjTranspose_eq_transpose,
          hsym.eq]
      calc ⟪y, (A * Aᵀ).toEuclideanLin z⟫_ℝ
          = ⟪y, (A * Aᵀ).toEuclideanLin.adjoint z⟫_ℝ := by rw [hadj]
        _ = ⟪(A * Aᵀ).toEuclideanLin y, z⟫_ℝ := LinearMap.adjoint_inner_right _ y z
        _ = 0 := hz _ (hL y hy)
    have hx_split := Submodule.starProjection_add_starProjection_orthogonal (K := L) x
    have h1 : (A * Aᵀ).toEuclideanLin x =
        (A * Aᵀ).toEuclideanLin (P x) + (A * Aᵀ).toEuclideanLin (Lᗮ.starProjection x) := by
      conv_lhs => rw [← hx_split, map_add]
    have hmem1 : (A * Aᵀ).toEuclideanLin (P x) ∈ L := hL _ (L.starProjection_apply_mem x)
    have hmem2 : (A * Aᵀ).toEuclideanLin (Lᗮ.starProjection x) ∈ Lᗮ :=
      hLperp _ (Lᗮ.starProjection_apply_mem x)
    have hP1 := congrArg P h1
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem1,
      (Submodule.starProjection_apply_eq_zero_iff L).mpr hmem2, add_zero] at hP1
    exact hP1
  have hnorm_sum : ∑ j : Fin (Fintype.card m), ‖P (b j)‖ ^ 2 = (r : ℝ) := by
    have htr1 : (U * Uᵀ).trace = (r : ℝ) := by
      rw [Matrix.trace_mul_comm, Matrix.isOrthonormalCols_iff.mp hU.1]
      simp
    have htr2 := trace_eq_sum_orthonormalBasis_inner (U * Uᵀ) b
    rw [htr1] at htr2
    rw [htr2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : ⟪b j, (U * Uᵀ).toEuclideanLin (b j)⟫_ℝ = ‖P (b j)‖ ^ 2 := by
      rw [hP_mat]
      change ⟪b j, P (b j)⟫_ℝ = ‖P (b j)‖ ^ 2
      have h1 : ⟪b j, P (b j)⟫_ℝ = ⟪P (b j) + Lᗮ.starProjection (b j), P (b j)⟫_ℝ := by
        rw [Submodule.starProjection_add_starProjection_orthogonal (K := L) (b j)]
      rw [h1, inner_add_left]
      have horth : ⟪Lᗮ.starProjection (b j), P (b j)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Lᗮ.starProjection_apply_mem (b j)) _ (L.starProjection_apply_mem (b j))
      rw [horth, add_zero, real_inner_self_eq_norm_sq]
    exact hinner.symm
  have hnorm_UA : ‖Uᵀ * A‖ ^ 2 =
      ∑ j : Fin (Fintype.card m), A.singularValue j.1 ^ 2 * ‖P (b j)‖ ^ 2 := by
    have htr : ‖Uᵀ * A‖ ^ 2 = ((U * Uᵀ) * (A * Aᵀ)).trace := by
      rw [frobenius_norm_sq_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc Aᵀ U (Uᵀ * A), Matrix.trace_mul_comm Aᵀ, ← Matrix.mul_assoc U,
        Matrix.mul_assoc (U * Uᵀ)]
    rw [htr, trace_eq_sum_orthonormalBasis_inner _ b]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : ((U * Uᵀ) * (A * Aᵀ)).toEuclideanLin (b j) =
        (A.singularValue j.1 ^ 2) • P (b j) := by
      ext i
      change (((U * Uᵀ) * (A * Aᵀ)) *ᵥ (b j).ofLp) i = ((A.singularValue j.1 ^ 2) • P (b j)).ofLp i
      rw [← Matrix.mulVec_mulVec]
      have h2 : (U * Uᵀ).toEuclideanLin ((A * Aᵀ).toEuclideanLin (b j)) =
          (A.singularValue j.1 ^ 2) • P (b j) := by
        rw [hb_eig j, map_smul, hP_mat]
        rfl
      exact congrArg (fun v : EuclideanSpace ℝ m ↦ v.ofLp i) h2
    rw [hmul, inner_smul_right]
    have hinner : ⟪b j, P (b j)⟫_ℝ = ‖P (b j)‖ ^ 2 := by
      have h1 : ⟪b j, P (b j)⟫_ℝ = ⟪P (b j) + Lᗮ.starProjection (b j), P (b j)⟫_ℝ := by
        rw [Submodule.starProjection_add_starProjection_orthogonal (K := L) (b j)]
      rw [h1, inner_add_left]
      have horth : ⟪Lᗮ.starProjection (b j), P (b j)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Lᗮ.starProjection_apply_mem (b j)) _ (L.starProjection_apply_mem (b j))
      rw [horth, add_zero, real_inner_self_eq_norm_sq]
    rw [hinner]
  let S_above : Finset (Fin (Fintype.card m)) :=
    Finset.univ.filter fun j ↦ A.singularValue r < A.singularValue j.1
  let S_below : Finset (Fin (Fintype.card m)) :=
    Finset.univ.filter fun j ↦ r ≤ j.1 ∧ A.singularValue j.1 < A.singularValue (r - 1)
  have hP_above : ∀ j ∈ S_above, ‖P (b j)‖ ^ 2 = 1 := by
    intro j hj
    have hlt : A.singularValue r < A.singularValue j.1 := (Finset.mem_filter.mp hj).2
    let z : EuclideanSpace ℝ m := Lᗮ.starProjection (b j)
    have hz_mem : z ∈ Lᗮ := Lᗮ.starProjection_apply_mem (b j)
    have hz_eig : (A * Aᵀ).toEuclideanLin z = (A.singularValue j.1 ^ 2) • z := by
      have hsub := Submodule.starProjection_add_starProjection_orthogonal (K := L) (b j)
      have hT_sub := congrArg (A * Aᵀ).toEuclideanLin hsub
      rw [map_add, hb_eig j] at hT_sub
      have hP_sub := congrArg P hT_sub
      rw [map_add, map_smul, hP_comm (P (b j)), hP_comm z] at hP_sub
      have hPz0 : P z = 0 := (Submodule.starProjection_apply_eq_zero_iff L).mpr hz_mem
      have hPP : P (P (b j)) = P (b j) :=
        Submodule.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem (b j))
      rw [hPz0, map_zero, add_zero, hPP] at hP_sub
      have hsub2 := congrArg (A * Aᵀ).toEuclideanLin hsub
      conv_lhs at hsub2 => rw [map_add]
      conv_rhs at hsub2 => rw [hb_eig j, ← hsub, smul_add]
      rw [← hP_sub] at hsub2
      exact add_left_cancel hsub2
    have hnorm_Az : ‖Aᵀ.toEuclideanLin z‖ ^ 2 = A.singularValue j.1 ^ 2 * ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right]
      have hTT : (Aᵀ.toEuclideanLin.adjoint ∘ₗ Aᵀ.toEuclideanLin) z =
          (A.singularValue j.1 ^ 2) • z := by
        rw [← hT_eq]; exact hz_eig
      change ⟪z, (Aᵀ.toEuclideanLin.adjoint ∘ₗ Aᵀ.toEuclideanLin) z⟫_ℝ = _
      rw [hTT, inner_smul_right, real_inner_self_eq_norm_sq]
    have hup := pow_le_pow_left₀ (norm_nonneg _) (hU.2.2.2 z hz_mem) 2
    rw [mul_pow, hnorm_Az] at hup
    have hz0 : z = 0 := by
      by_contra hzne
      have hzpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzne)
      have hsq_le : A.singularValue j.1 ^ 2 ≤ A.singularValue r ^ 2 :=
        le_of_mul_le_mul_right hup hzpos
      have hle : A.singularValue j.1 ≤ A.singularValue r :=
        (sq_le_sq₀ (A.singularValue_nonneg _) (A.singularValue_nonneg _)).mp hsq_le
      exact not_lt_of_ge hle hlt
    have hPb : P (b j) = b j := by
      have hsub := Submodule.starProjection_add_starProjection_orthogonal (K := L) (b j)
      change P (b j) + z = b j at hsub
      rw [hz0, add_zero] at hsub
      exact hsub
    rw [hPb, b.norm_eq_one, one_pow]
  have hP_below : ∀ j ∈ S_below, ‖P (b j)‖ ^ 2 = 0 := by
    intro j hj
    have hlt : A.singularValue j.1 < A.singularValue (r - 1) := (Finset.mem_filter.mp hj).2.2
    let w : EuclideanSpace ℝ m := P (b j)
    have hw_mem : w ∈ L := L.starProjection_apply_mem (b j)
    have hw_eig : (A * Aᵀ).toEuclideanLin w = (A.singularValue j.1 ^ 2) • w := by
      calc (A * Aᵀ).toEuclideanLin (P (b j)) = P ((A * Aᵀ).toEuclideanLin (b j)) :=
            (hP_comm (b j)).symm
        _ = P ((A.singularValue j.1 ^ 2) • b j) := by rw [hb_eig j]
        _ = (A.singularValue j.1 ^ 2) • P (b j) := map_smul _ _ _
    have hnorm_Aw : ‖Aᵀ.toEuclideanLin w‖ ^ 2 = A.singularValue j.1 ^ 2 * ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right]
      have hTT : (Aᵀ.toEuclideanLin.adjoint ∘ₗ Aᵀ.toEuclideanLin) w =
          (A.singularValue j.1 ^ 2) • w := by
        rw [← hT_eq]; exact hw_eig
      change ⟪w, (Aᵀ.toEuclideanLin.adjoint ∘ₗ Aᵀ.toEuclideanLin) w⟫_ℝ = _
      rw [hTT, inner_smul_right, real_inner_self_eq_norm_sq]
    have hlow := hU.2.2.1 w hw_mem
    simp only [hr0, ↓reduceIte] at hlow
    have hlow2 := pow_le_pow_left₀ (mul_nonneg (A.singularValue_nonneg _) (norm_nonneg _)) hlow 2
    rw [mul_pow, hnorm_Aw] at hlow2
    have hw0 : w = 0 := by
      by_contra hwne
      have hwpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwne)
      have hsq_le : A.singularValue (r - 1) ^ 2 ≤ A.singularValue j.1 ^ 2 :=
        le_of_mul_le_mul_right hlow2 hwpos
      have hle : A.singularValue (r - 1) ≤ A.singularValue j.1 :=
        (sq_le_sq₀ (A.singularValue_nonneg _) (A.singularValue_nonneg _)).mp hsq_le
      exact not_lt_of_ge hle hlt
    simp [w, hw0]
  have hdisj : Disjoint S_above S_below := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    have hanti : A.singularValue j.1 ≤ A.singularValue r :=
      A.toEuclideanLin.singularValues_antitone h2.1
    exact not_lt_of_ge hanti h1
  have habove_lt : ∀ j ∈ S_above, (j : ℕ) < r := fun j hj ↦ by
    by_contra hge
    have hanti : A.singularValue j.1 ≤ A.singularValue r :=
      A.toEuclideanLin.singularValues_antitone (not_lt.mp hge)
    exact not_lt_of_ge hanti (Finset.mem_filter.mp hj).2
  have hmid_sv : ∀ j : Fin (Fintype.card m),
      j ∉ S_above ∪ S_below → A.singularValue j.1 = A.singularValue r := by
    intro j hj
    have hnot : ¬ (j ∈ S_above ∨ j ∈ S_below) := by rwa [← Finset.mem_union]
    rw [not_or] at hnot
    have hj1 : A.singularValue j.1 ≤ A.singularValue r :=
      not_lt.mp fun h ↦ hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hj2 : r ≤ j.1 → A.singularValue (r - 1) ≤ A.singularValue j.1 :=
      fun hrj ↦ not_lt.mp fun h ↦ hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj, h⟩)
    rcases lt_or_ge (j : ℕ) r with hjr | hrj
    · have hj_le : (j : ℕ) ≤ r - 1 := Nat.le_pred_of_lt hjr
      have h1 : A.singularValue (r - 1) ≤ A.singularValue j.1 :=
        A.toEuclideanLin.singularValues_antitone hj_le
      have h2 : A.singularValue r ≤ A.singularValue (r - 1) :=
        A.toEuclideanLin.singularValues_antitone (Nat.sub_le r 1)
      exact le_antisymm hj1 (h2.trans h1)
    · have h1 : A.singularValue j.1 ≤ A.singularValue r :=
        A.toEuclideanLin.singularValues_antitone hrj
      have h2 : A.singularValue (r - 1) ≤ A.singularValue j.1 := hj2 hrj
      have h3 : A.singularValue r ≤ A.singularValue (r - 1) :=
        A.toEuclideanLin.singularValues_antitone (Nat.sub_le r 1)
      exact le_antisymm h1 (h3.trans h2)
  let S_mid : Finset (Fin (Fintype.card m)) := Finset.univ \ (S_above ∪ S_below)
  have hsplit_all : ∀ f : Fin (Fintype.card m) → ℝ,
      ∑ j : Fin (Fintype.card m), f j =
        (∑ j ∈ S_above, f j) + (∑ j ∈ S_mid, f j) + (∑ j ∈ S_below, f j) := by
    intro f
    have h1 := (Finset.sum_sdiff (Finset.subset_univ (S_above ∪ S_below)) (f := f)).symm
    rw [add_comm] at h1
    rw [h1, Finset.sum_union hdisj]
    ring
  have hmid_norm_sum : ∑ j ∈ S_mid, ‖P (b j)‖ ^ 2 = (r : ℝ) - (S_above.card : ℝ) := by
    have h := hsplit_all (fun j ↦ ‖P (b j)‖ ^ 2)
    rw [hnorm_sum, Finset.sum_congr rfl hP_above, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_congr rfl hP_below, Finset.sum_const_zero, add_zero] at h
    linarith
  have hUA_val : ‖Uᵀ * A‖ ^ 2 =
      (∑ j ∈ S_above, A.singularValue j.1 ^ 2) +
        ((r : ℝ) - (S_above.card : ℝ)) * A.singularValue r ^ 2 := by
    rw [hnorm_UA, hsplit_all (fun j ↦ A.singularValue j.1 ^ 2 * ‖P (b j)‖ ^ 2)]
    have h1 : ∑ j ∈ S_above, A.singularValue j.1 ^ 2 * ‖P (b j)‖ ^ 2 =
        ∑ j ∈ S_above, A.singularValue j.1 ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hP_above j hj, mul_one]
    have h2 : ∑ j ∈ S_mid, A.singularValue j.1 ^ 2 * ‖P (b j)‖ ^ 2 =
        ((r : ℝ) - (S_above.card : ℝ)) * A.singularValue r ^ 2 := by
      calc ∑ j ∈ S_mid, A.singularValue j.1 ^ 2 * ‖P (b j)‖ ^ 2
          = ∑ j ∈ S_mid, A.singularValue r ^ 2 * ‖P (b j)‖ ^ 2 :=
            Finset.sum_congr rfl fun j hj ↦ by rw [hmid_sv j (Finset.mem_sdiff.mp hj).2]
        _ = A.singularValue r ^ 2 * ∑ j ∈ S_mid, ‖P (b j)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = ((r : ℝ) - (S_above.card : ℝ)) * A.singularValue r ^ 2 := by
            rw [hmid_norm_sum, mul_comm]
    have h3 : ∑ j ∈ S_below, A.singularValue j.1 ^ 2 * ‖P (b j)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hP_below j hj, mul_zero]
    rw [h1, h2, h3, add_zero]
  let R_lt : Finset (Fin (Fintype.card m)) := Finset.univ.filter fun j ↦ (j : ℕ) < r
  have hR_card : R_lt.card = r := by
    rw [Fin.card_filter_val_lt, min_eq_right hr]
  have hSub_R : S_above ⊆ R_lt := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, habove_lt j hj⟩
  have hR_eq : ∑ j ∈ R_lt, A.singularValue j.1 ^ 2 =
      (∑ j ∈ S_above, A.singularValue j.1 ^ 2) +
        ((r : ℝ) - (S_above.card : ℝ)) * A.singularValue r ^ 2 := by
    rw [← Finset.sum_sdiff hSub_R, add_comm]
    congr 1
    have hdiff_sv : ∀ j ∈ R_lt \ S_above, A.singularValue j.1 ^ 2 = A.singularValue r ^ 2 := by
      intro j hj
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hj
      have hjr : (j : ℕ) < r := hj.1.2
      have hnot : ¬ (A.singularValue r < A.singularValue j.1) := fun h ↦ hj.2 ⟨Finset.mem_univ _, h⟩
      have hle1 : A.singularValue j.1 ≤ A.singularValue r := not_lt.mp hnot
      have hle2 : A.singularValue r ≤ A.singularValue j.1 :=
        A.toEuclideanLin.singularValues_antitone hjr.le
      rw [le_antisymm hle1 hle2]
    rw [Finset.sum_congr rfl hdiff_sv, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hSub_R, Nat.cast_sub (Finset.card_le_card hSub_R), hR_card]
  rw [hUA_val, ← hR_eq, sum_sq_singularValues_lt_eq_truncatedSVD_sq]
  symm
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right _ _)⟩)
    (fun j hj _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R_lt] at hj ⊢
      exact hj)
    (fun a _ _ b _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj hne ↦ ?_)
    (fun j _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, R_lt] at hj
  have hjn : (j : ℕ) < Fintype.card n := by
    by_contra hge
    have h0 : A.singularValue j.1 = 0 := by
      rw [Matrix.singularValue_def]
      exact A.toEuclideanLin.singularValues_of_finrank_le
        (by rw [finrank_euclideanSpace]; exact not_lt.mp hge)
    exact hne (by rw [h0, zero_pow two_ne_zero])
  exact ⟨⟨j.1, lt_min hjn j.2⟩, by simp [hj], hne, by ext; rfl⟩

/-- For any top-`r` left singular basis `U` of `A : Matrix m n ℝ` (`r ≤ Fintype.card m`),
`‖(1 - U * Uᵀ) * A‖ ^ 2 = ‖A - A.truncatedSVD r‖ ^ 2`. -/
theorem frobenius_norm_one_sub_isTopLeftSingularBasis_sq {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {r : ℕ} (hr : r ≤ Fintype.card m) {U : Matrix m (Fin r) ℝ}
    (hU : Matrix.IsTopLeftSingularBasis A r U) :
    ‖(1 - U * Uᵀ) * A‖ ^ 2 = ‖A - A.truncatedSVD r‖ ^ 2 := by
  have hpy := frobenius_norm_sq_pythagoras_of_isOrthonormalCols hU.1 A
  have hUU : ‖U * Uᵀ * A‖ = ‖Uᵀ * A‖ := by
    rw [Matrix.mul_assoc]
    exact hU.1.frobenius_norm_mul_left_eq (Uᵀ * A)
  rw [hUU, frobenius_norm_mul_isTopLeftSingularBasis_sq A hr hU] at hpy
  linarith [frobenius_norm_sub_truncatedSVD_sq_add_truncatedSVD_sq A r]

/-- When `A.rank = ρ` and `r < ρ`, the smallest nonzero singular value `σ_{ρ - 1}(A)` is strictly
positive and `σ_{ρ - 1}(A) ^ 2 ≤ ‖A - A.truncatedSVD r‖ ^ 2`. -/
theorem sq_singularValue_last_le_frobenius_norm_sub_truncatedSVD_sq {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {ρ r : ℕ} (hArank : A.rank = ρ) (hr : r < ρ) :
    0 < A.singularValue (ρ - 1) ∧ A.singularValue (ρ - 1) ^ 2 ≤ ‖A - A.truncatedSVD r‖ ^ 2 := by
  classical
  have hlt_rank : ρ - 1 < A.rank := by omega
  have hpos : 0 < A.singularValue (ρ - 1) := Matrix.singularValue_pos_of_lt_rank hlt_rank
  have hle_min : ρ - 1 < min (Fintype.card n) (Fintype.card m) := by
    have h1 : A.rank ≤ Fintype.card n := A.rank_le_card_width
    have h2 : A.rank ≤ Fintype.card m := A.rank_le_card_height
    omega
  let j₀ : Fin (min (Fintype.card n) (Fintype.card m)) := ⟨ρ - 1, hle_min⟩
  have hj₀_mem : j₀ ∈ Finset.univ.filter
      (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ r ≤ (j : ℕ)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀]
    omega
  refine ⟨hpos, ?_⟩
  rw [Matrix.frobenius_norm_sub_truncatedSVD_sq]
  exact Finset.single_le_sum (f := fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦
      (A.toEuclideanLin.singularValues j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) hj₀_mem

/-- Squared Frobenius norm of `A.truncatedSVD r` as the sum of the first `r` squared singular
values of `A`. -/
theorem frobenius_norm_truncatedSVD_sq_eq_sum_singularValue {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (r : ℕ) :
    ‖A.truncatedSVD r‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < r),
        A.singularValue j ^ 2 := by
  rw [sum_sq_singularValues_lt_eq_truncatedSVD_sq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.singularValue_def]

/-- Any `m × c` orthonormal-column matrix `W` captures at most as much Frobenius energy of `V` as
the rank-`c` truncated SVD: `‖Wᵀ * V‖_F ^ 2 ≤ ‖V.truncatedSVD c‖_F ^ 2`. -/
theorem frobenius_norm_transpose_mul_le_truncatedSVD {m c : ℕ}
    {p : Type*} [Fintype p] [DecidableEq p]
    (V : Matrix (Fin m) p ℝ)
    {W : Matrix (Fin m) (Fin c) ℝ} (hW : W.IsOrthonormalCols) :
    ‖Wᵀ * V‖ ^ 2 ≤ ‖V.truncatedSVD c‖ ^ 2 := by
  classical
  have hW_rank : Wᵀ.rank ≤ c := by
    rw [Matrix.rank_transpose]
    exact W.rank_le_card_width.trans_eq (Fintype.card_fin c)
  have hEY := Matrix.frobenius_norm_sub_truncatedSVD_sq_le_mul_nullSpaceProj Vᵀ hW_rank
  have hWpinv : Wᵀ.pinv = W := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.isOrthonormalCols_iff.mp hW, Matrix.one_mul]
    · rw [Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hW, Matrix.mul_one]
    · rw [Matrix.isOrthonormalCols_iff.mp hW]
      exact Matrix.isHermitian_one
    · rw [Matrix.IsHermitian]
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  have hnull : (Vᵀ * Wᵀ.nullSpaceProj)ᵀ = (1 - W * Wᵀ) * V := by
    rw [Matrix.nullSpaceProj_def, hWpinv, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
  rw [← Matrix.frobenius_norm_transpose (Vᵀ * _), hnull,
    frobenius_norm_transpose_sub_truncatedSVD_sq V c] at hEY
  have hpyW := frobenius_norm_sq_pythagoras_of_isOrthonormalCols hW V
  have hW_mul : ‖W * Wᵀ * V‖ = ‖Wᵀ * V‖ := by
    rw [Matrix.mul_assoc]
    exact hW.frobenius_norm_mul_left_eq (Wᵀ * V)
  rw [hW_mul] at hpyW
  linarith [frobenius_norm_sub_truncatedSVD_sq_add_truncatedSVD_sq V c]

/-- For an antitone nonnegative sequence `g : Fin N → ℝ`, any subset `S` of size at most `r ≤ N`
has sum at most the sum of the first `r` entries. -/
theorem sum_antitone_le_prefix {N r : ℕ} (hr : r ≤ N) {g : Fin N → ℝ}
    (hg_anti : Antitone g) (hg_nonneg : ∀ i, 0 ≤ g i)
    (S : Finset (Fin N)) (hS : S.card ≤ r) :
    ∑ i ∈ S, g i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < r), g i := by
  classical
  let P : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < r)
  have hP_card : P.card = r := by
    let e : Fin r ↪ Fin N := ⟨Fin.castLE hr, Fin.castLE_injective hr⟩
    have hP_eq : P = Finset.univ.map e := by
      ext i
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.2⟩
    rw [hP_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hS_split := (Finset.sum_filter_add_sum_filter_not S (· ∈ P) g).symm
  have hP_split := (Finset.sum_filter_add_sum_filter_not P (· ∈ S) g).symm
  have hinter_eq : S.filter (· ∈ P) = P.filter (· ∈ S) := by ext x; simp [and_comm]
  have hcard_le : (S.filter (· ∉ P)).card ≤ (P.filter (· ∉ S)).card := by
    have hs1 := Finset.card_filter_add_card_filter_not (s := S) (· ∈ P)
    have hp1 := Finset.card_filter_add_card_filter_not (s := P) (· ∈ S)
    rw [hinter_eq] at hs1
    omega
  have hdiff_le : ∑ i ∈ S.filter (· ∉ P), g i ≤ ∑ i ∈ P.filter (· ∉ S), g i := by
    by_cases hne : (S.filter (· ∉ P)).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hi₀_ge : r ≤ i₀.1 := by
        have hnot : i₀ ∉ P := (Finset.mem_filter.mp hi₀).2
        simpa [P] using hnot
      have hr_lt : r < N := lt_of_le_of_lt hi₀_ge i₀.2
      let mid : Fin N := ⟨r, hr_lt⟩
      have h1 : ∑ i ∈ S.filter (· ∉ P), g i ≤ ((S.filter (· ∉ P)).card : ℝ) * g mid := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun i hi ↦ hg_anti (by
          change r ≤ i.1
          have hnot : i ∉ P := (Finset.mem_filter.mp hi).2
          simpa [P] using hnot)
      have h2 : ((P.filter (· ∉ S)).card : ℝ) * g mid ≤ ∑ j ∈ P.filter (· ∉ S), g j := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun j hj ↦ hg_anti (le_of_lt (by
          change j.1 < r
          simpa [P] using (Finset.mem_filter.mp hj).1))
      have h3 : ((S.filter (· ∉ P)).card : ℝ) * g mid ≤ ((P.filter (· ∉ S)).card : ℝ) * g mid :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (hg_nonneg mid)
      exact h1.trans (h3.trans h2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Finset.sum_nonneg fun i _ ↦ hg_nonneg i
  rw [hS_split, hP_split, hinter_eq]
  linarith

/-- Total Frobenius energy captured by orthonormal projections `W i` (`∑ i, d i = r`) across a
family of matrices `V i` is at most the energy captured by the top `r` block singular vectors. -/
theorem block_orthonormal_proj_energy_le_top_sv {m k r N : ℕ}
    {p : Fin k → Type*} [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    (V : (i : Fin k) → Matrix (Fin m) (p i) ℝ)
    (e : Fin N ≃ Σ i : Fin k, Fin (min m (Fintype.card (p i))))
    (perm : Equiv.Perm (Fin N))
    (hperm : Antitone (fun u : Fin N ↦ (V (e (perm u)).1).singularValue (e (perm u)).2))
    (hr : r ≤ N)
    (d : Fin k → ℕ) (hd_sum : ∑ i : Fin k, d i = r)
    (W : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ) (hW : ∀ i, (W i).IsOrthonormalCols)
    (d' : Fin k → ℕ)
    (hd'_def : ∀ i, d' i =
      (Finset.univ.filter fun t : Fin r ↦ (e (perm (Fin.castLE hr t))).1 = i).card)
    (hd'_le_min : ∀ i, d' i ≤ min m (Fintype.card (p i)))
    (U' : (i : Fin k) → Matrix (Fin m) (Fin (d' i)) ℝ)
    (hU' : ∀ i, Matrix.IsTopLeftSingularBasis (V i) (d' i) (U' i)) :
    ∑ i : Fin k, ‖(W i)ᵀ * V i‖ ^ 2 ≤ ∑ i : Fin k, ‖(U' i)ᵀ * V i‖ ^ 2 := by
  classical
  let sv : Fin N → ℝ := fun q ↦ (V (e q).1).singularValue (e q).2
  let g : Fin N → ℝ := fun u ↦ sv (perm u) ^ 2
  have hg_nonneg : ∀ u, 0 ≤ g u := fun _ ↦ sq_nonneg _
  have hg_anti : Antitone g := fun u v huv ↦ by
    have h0 : 0 ≤ sv (perm v) := Matrix.singularValue_nonneg _ _
    have hle : sv (perm v) ≤ sv (perm u) := hperm huv
    exact (sq_le_sq₀ h0 (h0.trans hle)).mpr hle
  let S : Finset (Fin N) :=
    Finset.univ.filter fun u : Fin N ↦ ((e (perm u)).2 : ℕ) < d (e (perm u)).1
  have hS_fiber (i : Fin k) :
      ∑ u ∈ S.filter (fun u ↦ (e (perm u)).1 = i), g u =
        ∑ t ∈ Finset.univ.filter
            (fun t : Fin (min (Fintype.card (p i)) (Fintype.card (Fin m))) ↦ (t : ℕ) < d i),
          (V i).singularValue t ^ 2 := by
    let Si := S.filter (fun u ↦ (e (perm u)).1 = i)
    let Ti := Finset.univ.filter
      (fun t : Fin (min (Fintype.card (p i)) (Fintype.card (Fin m))) ↦ (t : ℕ) < d i)
    have hmin : min m (Fintype.card (p i)) =
        min (Fintype.card (p i)) (Fintype.card (Fin m)) := by rw [Fintype.card_fin, Nat.min_comm]
    refine Finset.sum_bij
      (fun u hu ↦ (e (perm u)).2.cast (by
        have hi := (Finset.mem_filter.mp hu).2
        simpa [hi] using hmin))
      (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun t ht ↦ ?_) (fun u hu ↦ ?_)
    · have hu' := Finset.mem_filter.mp hu
      have hS' := (Finset.mem_filter.mp hu'.1).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast]
      simpa [hu'.2] using hS'
    · have h1 := (Finset.mem_filter.mp hu₁).2
      have h2 := (Finset.mem_filter.mp hu₂).2
      apply perm.injective; apply e.injective
      refine Sigma.ext (h1.trans h2.symm) ?_
      exact (Fin.heq_ext_iff (by rw [h1, h2])).mpr (congrArg Fin.val heq)
    · have ht_lt : (t : ℕ) < d i := (Finset.mem_filter.mp ht).2
      let q : Σ i : Fin k, Fin (min m (Fintype.card (p i))) := ⟨i, t.cast hmin.symm⟩
      let u : Fin N := perm.symm (e.symm q)
      have heu : e (perm u) = q := by
        dsimp only [u]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine ⟨u, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [heu]
        exact ⟨ht_lt, rfl⟩
      · refine Fin.ext ?_
        have hv : ((e (perm u)).2 : ℕ) = (t : ℕ) := by
          simpa [q] using
            congrArg (fun x : Σ j, Fin (min m (Fintype.card (p j))) ↦ (x.2 : ℕ)) heu
        exact (Fin.val_cast _ _).trans hv
    · have hi := (Finset.mem_filter.mp hu).2
      have hval : ∀ {a : Fin k}, a = i → ∀ k' : ℕ,
          (V a).singularValue k' = (V i).singularValue k' := fun ha _ ↦ ha ▸ rfl
      simp [g, sv, hval hi]
  have hLHS : ∑ i : Fin k, ‖(W i)ᵀ * V i‖ ^ 2 ≤ ∑ u ∈ S, g u := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ)
      (g := fun u ↦ (e (perm u)).1) (fun _ _ ↦ Finset.mem_univ _) g]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hS_fiber i, ← frobenius_norm_truncatedSVD_sq_eq_sum_singularValue]
    exact frobenius_norm_transpose_mul_le_truncatedSVD (V i) (hW i)
  have hS_card : S.card ≤ r := by
    rw [← hd_sum, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (s := S) (t := Finset.univ) (g := fun u ↦ (e (perm u)).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ (1 : ℕ))]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    let inj : {u // u ∈ S.filter (fun u ↦ (e (perm u)).1 = i)} → Fin (d i) :=
      fun u ↦ ⟨(e (perm u.1)).2.1, by
        have hu := Finset.mem_filter.mp u.2
        simpa [S, hu.2] using (Finset.mem_filter.mp hu.1).2⟩
    have hinj : Function.Injective inj := by
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
      have h1 := (Finset.mem_filter.mp hu₁).2
      have h2 := (Finset.mem_filter.mp hu₂).2
      apply Subtype.ext; apply perm.injective; apply e.injective
      refine Sigma.ext (h1.trans h2.symm) ?_
      exact (Fin.heq_ext_iff (by rw [h1, h2])).mpr (congrArg Fin.val heq)
    calc (S.filter (fun u ↦ (e (perm u)).1 = i)).card
        = Fintype.card ↥(S.filter (fun u ↦ (e (perm u)).1 = i)) :=
          (Fintype.card_coe _).symm
      _ ≤ Fintype.card (Fin (d i)) := Fintype.card_le_of_injective inj hinj
      _ = d i := Fintype.card_fin _
  let P : Finset (Fin N) := Finset.univ.filter (fun u : Fin N ↦ (u : ℕ) < r)
  have hmid : ∑ u ∈ S, g u ≤ ∑ u ∈ P, g u :=
    sum_antitone_le_prefix hr hg_anti hg_nonneg S hS_card
  have hRHS : ∑ u ∈ P, g u ≤ ∑ i : Fin k, ‖(U' i)ᵀ * V i‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := P) (t := Finset.univ)
      (g := fun u ↦ (e (perm u)).1) (fun _ _ ↦ Finset.mem_univ _) g]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let Pi := P.filter (fun u ↦ (e (perm u)).1 = i)
    let φ : {u // u ∈ Pi} → Fin (min m (Fintype.card (p i))) := fun u ↦
      (e (perm u.1)).2.cast (congrArg (fun j ↦ min m (Fintype.card (p j)))
        (Finset.mem_filter.mp u.2).2)
    have hφ : Function.Injective φ := by
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
      have h1 := (Finset.mem_filter.mp hu₁).2
      have h2 := (Finset.mem_filter.mp hu₂).2
      apply Subtype.ext; apply perm.injective; apply e.injective
      refine Sigma.ext (h1.trans h2.symm) ?_
      exact (Fin.heq_ext_iff (by rw [h1, h2])).mpr (congrArg Fin.val heq)
    let Ti := Pi.attach.image φ
    have hPi_eq : ∑ u ∈ Pi, g u = ∑ t ∈ Ti, (V i).singularValue t ^ 2 := by
      rw [← Finset.sum_attach Pi (fun u ↦ g u),
        Finset.sum_image (fun a _ b _ h ↦ hφ h)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hi := (Finset.mem_filter.mp u.2).2
      have hval : ∀ {a : Fin k}, a = i → ∀ k' : ℕ,
          (V a).singularValue k' = (V i).singularValue k' := fun ha _ ↦ ha ▸ rfl
      simp [g, sv, φ, hval hi]
    have hTi_card : Ti.card ≤ d' i := by
      rw [Finset.card_image_of_injective _ hφ, Finset.card_attach, hd'_def i]
      let f : Fin r ↪ Fin N := ⟨Fin.castLE hr, Fin.castLE_injective hr⟩
      have hsub : (Finset.univ.filter fun t : Fin r ↦ (e (perm (Fin.castLE hr t))).1 = i).map f =
          Pi := by
        ext u
        simp only [Pi, P, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, f,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨t.2, ht⟩
        · rintro ⟨hu_lt, hu_eq⟩; exact ⟨⟨u.1, hu_lt⟩, hu_eq, rfl⟩
      rw [← hsub, Finset.card_map]
    have hV_anti : Antitone (fun t : Fin (min m (Fintype.card (p i))) ↦
        (V i).singularValue t ^ 2) := fun a b hab ↦ by
      have h0 : 0 ≤ (V i).singularValue b := Matrix.singularValue_nonneg _ _
      have hle : (V i).singularValue b ≤ (V i).singularValue a := by
        rw [Matrix.singularValue_def, Matrix.singularValue_def]
        exact (V i).toEuclideanLin.singularValues_antitone hab
      exact (sq_le_sq₀ h0 (h0.trans hle)).mpr hle
    have hsum_le := sum_antitone_le_prefix (hd'_le_min i) hV_anti (fun _ ↦ sq_nonneg _) Ti hTi_card
    have hsvd : ∑ t ∈ Finset.univ.filter
        (fun t : Fin (min m (Fintype.card (p i))) ↦ (t : ℕ) < d' i),
        (V i).singularValue t ^ 2 = ‖(U' i)ᵀ * V i‖ ^ 2 := by
      have hmin_eq : min (Fintype.card (p i)) (Fintype.card (Fin m)) =
          min m (Fintype.card (p i)) := by rw [Fintype.card_fin, Nat.min_comm]
      rw [frobenius_norm_mul_isTopLeftSingularBasis_sq (V i)
        (by simpa using (hd'_le_min i).trans (Nat.min_le_left _ _)) (hU' i),
        frobenius_norm_truncatedSVD_sq_eq_sum_singularValue]
      symm
      refine Finset.sum_bij (fun t _ ↦ t.cast hmin_eq)
        (fun t ht ↦ by simpa using ht) (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h)
        (fun t ht ↦ ⟨t.cast hmin_eq.symm, by simpa using ht, by ext; rfl⟩)
        (fun _ _ ↦ by simp)
    exact hPi_eq.trans_le (hsum_le.trans_eq hsvd)
  exact hLHS.trans (hmid.trans hRHS)

/-- If `‖V x‖² ≤ s² ‖x‖²` for all `x` and equality holds at some nonzero `x₀`, then
`V.singularValue 0 = s`. -/
theorem singularValue_zero_eq_of_le_of_attained {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (V : Matrix α β ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hle : ∀ x : EuclideanSpace ℝ β, ‖V.toEuclideanLin x‖ ^ 2 ≤ s ^ 2 * ‖x‖ ^ 2)
    (x₀ : EuclideanSpace ℝ β) (hx₀ : ‖x₀‖ ≠ 0)
    (heq : ‖V.toEuclideanLin x₀‖ ^ 2 = s ^ 2 * ‖x₀‖ ^ 2) :
    V.singularValue 0 = s := by
  classical
  rw [Matrix.singularValue_zero_eq_spectralNorm]
  have hle_sn : Matrix.spectralNorm V ≤ s := by
    refine (Matrix.spectralNorm_le_iff hs).mpr fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs (norm_nonneg _)), mul_pow]
    exact hle x
  have hge_sn : s ≤ Matrix.spectralNorm V := by
    have hv := Matrix.norm_toEuclideanLin_le_spectralNorm V x₀
    have hAx : ‖V.toEuclideanLin x₀‖ = s * ‖x₀‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), heq, ← mul_pow,
        Real.sqrt_sq (mul_nonneg hs (norm_nonneg _))]
    rw [hAx] at hv
    exact le_of_mul_le_mul_right hv (lt_of_le_of_ne (norm_nonneg _) hx₀.symm)
  exact le_antisymm hle_sn hge_sn

/-- Squared Frobenius norm of `V : Matrix (Fin m) p ℝ` as the sum of its `k = Fintype.card p`
singular values squared when `k ≤ m`. -/
theorem frobenius_norm_sq_eq_sum_singularValue_of_card {m k : ℕ} {p : Type*}
    [Fintype p] [DecidableEq p]
    (V : Matrix (Fin m) p ℝ) (hk : k ≤ m) (hcard : Fintype.card p = k) :
    ‖V‖ ^ 2 = ∑ j : Fin k, V.singularValue j ^ 2 := by
  have h0 := Matrix.frobenius_norm_sub_truncatedSVD_sq V 0
  rw [Matrix.truncatedSVD_zero, sub_zero, Finset.sum_filter] at h0
  have hmin : min (Fintype.card p) (Fintype.card (Fin m)) = k := by
    rw [Fintype.card_fin, hcard]; omega
  have hsum_eq :
      (∑ j : Fin (min (Fintype.card p) (Fintype.card (Fin m))),
        if 0 ≤ (j : ℕ) then (Matrix.toEuclideanLin V).singularValues j ^ 2 else 0) =
      ∑ j : Fin k, if 0 ≤ (j : ℕ) then V.singularValue j ^ 2 else 0 :=
    Fintype.sum_equiv (finCongr hmin) _
      (fun j : Fin k ↦ if 0 ≤ (j : ℕ) then V.singularValue j ^ 2 else 0)
      fun j ↦ by simp [Matrix.singularValue_def]
  change ‖V‖ ^ 2 = ∑ j : Fin (min (Fintype.card p) (Fintype.card (Fin m))),
    if 0 ≤ (j : ℕ) then (Matrix.toEuclideanLin V).singularValues j ^ 2 else 0 at h0
  rw [hsum_eq] at h0
  simpa using h0

/-- Characterizes `Matrix.IsTopLeftSingularBasis V 1 U` via the eigenvalue action on `U`,
the lower bound on `range U`, and the upper bound on `(range U)ᗮ`. -/
theorem isTopLeftSingularBasis_one_of_bounds {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (V : Matrix (Fin m) p ℝ) (U : Matrix (Fin m) (Fin 1) ℝ) (σ₀ : ℝ) (hσ₀ : 0 ≤ σ₀)
    (hsv0 : V.singularValue 0 = σ₀) (hU_orth : U.IsOrthonormalCols)
    (hVVt : ∀ y : EuclideanSpace ℝ (Fin 1),
      (V * Vᵀ).toEuclideanLin (U.toEuclideanLin y) = (σ₀ ^ 2) • U.toEuclideanLin y)
    (hVtx_on : ∀ y : EuclideanSpace ℝ (Fin 1),
      ‖Vᵀ.toEuclideanLin (U.toEuclideanLin y)‖ ^ 2 = σ₀ ^ 2 * ‖U.toEuclideanLin y‖ ^ 2)
    (hVtx_perp : ∀ z ∈ (LinearMap.range U.toEuclideanLin)ᗮ,
      ‖Vᵀ.toEuclideanLin z‖ ^ 2 ≤ V.singularValue 1 ^ 2 * ‖z‖ ^ 2) :
    Matrix.IsTopLeftSingularBasis V 1 U := by
  refine ⟨hU_orth, ?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨(σ₀ ^ 2) • y, ?_⟩
    rw [map_smul, hVVt y]
  · rintro _ ⟨y, rfl⟩
    change (if 1 = 0 then 0 else V.singularValue 0) * ‖U.toEuclideanLin y‖ ≤
      ‖Vᵀ.toEuclideanLin (U.toEuclideanLin y)‖
    simp only [one_ne_zero, ↓reduceIte, hsv0]
    rw [← sq_le_sq₀ (mul_nonneg hσ₀ (norm_nonneg _)) (norm_nonneg _), mul_pow, hVtx_on y]
  · intro z hz
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (V.singularValue_nonneg 1) (norm_nonneg _)),
      mul_pow]
    exact hVtx_perp z hz

/-- When `V * Vᵀ = Matrix.diagonal v` with nonnegative `v` maximized at `r₀`, computes
`V.singularValue 0 = √(v r₀)` and certifies the coordinate vector `e_{r₀}` as a top-`1` left
singular basis whenever the remaining diagonal entries are at most `V.singularValue 1 ^ 2`. -/
theorem diagGram_singularValue_zero_and_basis {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (V : Matrix (Fin m) p ℝ) (v : Fin m → ℝ) (hv_nn : ∀ r, 0 ≤ v r)
    (hVVt : V * Vᵀ = Matrix.diagonal v) (r₀ : Fin m) (hmax : ∀ r, v r ≤ v r₀) :
    V.singularValue 0 = Real.sqrt (v r₀) ∧
    (∀ (c_tail : ℝ), (∀ r, r ≠ r₀ → v r ≤ c_tail) → c_tail ≤ V.singularValue 1 ^ 2 →
      Matrix.IsTopLeftSingularBasis V 1 (Matrix.of fun r _ ↦ if r = r₀ then 1 else 0)) := by
  have hVtx : ∀ x : EuclideanSpace ℝ (Fin m),
      ‖Vᵀ.toEuclideanLin x‖ ^ 2 = ∑ r : Fin m, v r * x.ofLp r ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    calc ∑ c : p, (∑ r : Fin m, V r c * x.ofLp r) ^ 2
        = ∑ c : p, (∑ r : Fin m, V r c * x.ofLp r) * (∑ s : Fin m, V s c * x.ofLp s) := by
            simp_rw [sq]
      _ = ∑ c : p, ∑ r : Fin m, ∑ s : Fin m, (V r c * V s c) * (x.ofLp r * x.ofLp s) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ r : Fin m, ∑ s : Fin m, (∑ c : p, V r c * V s c) * (x.ofLp r * x.ofLp s) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ r : Fin m, ∑ s : Fin m, (V * Vᵀ) r s * (x.ofLp r * x.ofLp s) := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ r : Fin m, v r * (x.ofLp r * x.ofLp r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hVVt]; simp [Matrix.diagonal_apply]
      _ = ∑ r : Fin m, v r * x.ofLp r ^ 2 := by simp_rw [← sq]
  have hsv0 : V.singularValue 0 = Real.sqrt (v r₀) := by
    rw [← Matrix.singularValue_transpose]
    refine singularValue_zero_eq_of_le_of_attained Vᵀ (Real.sqrt (v r₀)) (by positivity)
      (fun x ↦ ?_) (EuclideanSpace.single r₀ (1 : ℝ)) (by simp) ?_
    · rw [Real.sq_sqrt (hv_nn r₀), hVtx, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      simp_rw [Real.norm_eq_abs, sq_abs]
      exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hmax r) (sq_nonneg _)
    · rw [Real.sq_sqrt (hv_nn r₀), hVtx, EuclideanSpace.norm_sq_eq]
      simp
  refine ⟨hsv0, fun c_tail htail htail_le ↦ ?_⟩
  let U : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = r₀ then 1 else 0
  have hU_orth : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp [U, Matrix.mul_apply, Function.swap]
  refine isTopLeftSingularBasis_one_of_bounds V U (Real.sqrt (v r₀)) (by positivity) hsv0 hU_orth
    (fun y ↦ ?_) (fun y ↦ ?_) (fun z hz ↦ ?_)
  · rw [Real.sq_sqrt (hv_nn r₀), hVVt]
    ext r
    simp only [U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.diagonal_apply, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_one]
    split_ifs with h1 <;> simp [h1]
  · rw [Real.sq_sqrt (hv_nn r₀), hVtx, EuclideanSpace.norm_sq_eq]
    simp only [U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    simp
  · have hzr0 : z.ofLp r₀ = 0 := by
      have hmem : U.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ)) ∈
          LinearMap.range U.toEuclideanLin := ⟨EuclideanSpace.single 0 1, rfl⟩
      have hinner := Submodule.inner_right_of_mem_orthogonal hmem hz
      simpa [U, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Function.swap] using hinner
    have h1 : ‖Vᵀ.toEuclideanLin z‖ ^ 2 ≤ c_tail * ‖z‖ ^ 2 := by
      rw [hVtx, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      simp_rw [Real.norm_eq_abs, sq_abs]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      by_cases hr : r = r₀
      · subst hr; simp [hzr0]
      · exact mul_le_mul_of_nonneg_right (htail r hr) (sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right htail_le (sq_nonneg _))

end SingularSubspaceFrobenius

end Papers.arxiv_2403_00121
