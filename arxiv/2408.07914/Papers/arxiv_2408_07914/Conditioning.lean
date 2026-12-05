module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Insha Ullah, A. H. Welsh, "On the effect of
   noise on fitting linear regression models", arXiv:2408.07914 (v1),
   https://arxiv.org/abs/2408.07914. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.PseudoinverseConditioning
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generalized Condition Number and Cauchy Interlacing Monotonicity

In Lean under standard Lean axioms, this module formalizes the generalized condition number
$\kappa(\mathbf{D}) = \gamma_1(\mathbf{D}) / \gamma_r(\mathbf{D})$ of a rectangular real matrix
$\mathbf{D} \in \mathbb{R}^{n \times d}$ of rank $r \le \min(n, d)$, represented canonically by
`Matrix.pinvL2CondNumber` (`D.pinvL2CondNumber` from
`PaperLib.NumericalAnalysis.PseudoinverseConditioning`), and its monotonic growth toward the
interpolation threshold $d = n$ established in Section 3.4 ("Why double descent occurs") of Insha
Ullah and A. H. Welsh, *On the effect of noise on fitting linear regression models*
(`arXiv:2408.07914v1`, `JASA-v3.tex`, line 600):

1. **Invariance and positivity properties (`Matrix.pinvL2CondNumber`)**: building on the canonical
   rectangular Moore--Penrose spectral condition number `D.pinvL2CondNumber = ‖D‖ * ‖D.pinv‖`
   (Zielke 1988), we establish real transpose invariance
   `Dᵀ.pinvL2CondNumber = D.pinvL2CondNumber`, strict positivity and vanishing characterizations,
   nonzero scalar invariance `(c • D).pinvL2CondNumber = D.pinvL2CondNumber`, and two-sided
   orthogonal invariance `((U : Matrix (Fin n) (Fin n) ℝ) * D *
   (V : Matrix (Fin d) (Fin d) ℝ)).pinvL2CondNumber = D.pinvL2CondNumber`.
2. **Cauchy interlacing monotonicity (`pinvL2CondNumber_submatrix_cols_le`,
   `pinvL2CondNumber_submatrix_rows_le`)**: via principal-submatrix Cauchy eigenvalue interlacing
   (`TauCeti.Analysis.Matrix.Eigenvalues.Interlacing`, Horn & Johnson 2012, Theorem 4.3.4) applied
   to the Gram matrix `Dᵀ * D`, any full-column-rank matrix `D : Matrix (Fin n) (Fin d₂) ℝ` and
   column embedding `f : Fin d₁ ↪ Fin d₂` (`1 ≤ d₁`) satisfy `σ_0(D_f) ≤ σ_0(D)`,
   `σ_{d₂ - 1}(D) ≤ σ_{d₁ - 1}(D_f)`, and
   `(D.submatrix id f).pinvL2CondNumber ≤ D.pinvL2CondNumber`, with the dual full-row-rank statement
   for row embeddings deduced by transposition. For a nonsingular square matrix
   `D : Matrix (Fin n) (Fin n) ℝ`, both column and row prefixes increase monotonically in size and
   attain their maximum `D.pinvL2CondNumber` at the interpolation point `k = n`.
3. **Almost-sure Gaussian monotonicity and sharpness benchmarks**: for
   `D ~ TauCeti.Probability.stdGaussianMatrix n n`, almost surely `Matrix.pinvL2CondNumber`
   increases monotonically along all column and row prefixes in `{1, …, n}` and reaches its maximum
   at the interpolation threshold `d = n` (and similarly along prefixes of rectangular Gaussian
   matrices `stdGaussianMatrix n d` with `d ≤ n`). An explicit `3 × 3` benchmark
   `diagonal ![3, 2, 1]` exhibits strict growth `1 < 3 / 2 < 3`, while a rank-deficient `4 × 3`
   counterexample augmenting `diag(10, 1)` by `[0, √99, 0, 0]ᵀ` drops `pinvL2CondNumber` from
   `10` to `1`, showing that the full-rank hypothesis cannot be omitted.

## Main declarations

* `Papers.«arxiv-2408.07914».pinvL2CondNumber_transpose`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_pos_iff`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_eq_zero_iff`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_smul_of_ne_zero`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_unitary_mul_mul`.
* `Papers.«arxiv-2408.07914».singularValues_zero_submatrix_cols_le`,
  `Papers.«arxiv-2408.07914».singularValues_pred_le_submatrix_cols`,
  `Papers.«arxiv-2408.07914».singularValues_zero_submatrix_rows_le`,
  `Papers.«arxiv-2408.07914».singularValues_pred_le_submatrix_rows`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_submatrix_cols_le`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_submatrix_cols_le_of_posDef`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_submatrix_rows_le`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_submatrix_rows_le_of_vecMul_injective`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_prefix_cols_mono_of_injective`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_prefix_rows_mono_of_posDef`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_prefix_cols_mono`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_prefix_cols_le_self`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_prefix_rows_mono`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_prefix_rows_le_self`,
  `Papers.«arxiv-2408.07914».isGreatest_pinvL2CondNumber_prefix_cols`,
  `Papers.«arxiv-2408.07914».isGreatest_pinvL2CondNumber_prefix_rows`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_castAdd_cols_le`,
  `Papers.«arxiv-2408.07914».pinvL2CondNumber_castAdd_rows_le`.
* `Papers.«arxiv-2408.07914».ae_isUnit_det_stdGaussianMatrix`,
  `Papers.«arxiv-2408.07914».ae_posDef_transpose_mul_stdGaussianMatrix`,
  `Papers.«arxiv-2408.07914».ae_pinvL2CondNumber_prefix_cols_mono_stdGaussianMatrix`,
  `Papers.«arxiv-2408.07914».ae_pinvL2CondNumber_prefix_rows_mono_stdGaussianMatrix`,
  `Papers.«arxiv-2408.07914».ae_pinvL2CondNumber_prefix_cols_mono_rect_stdGaussianMatrix`.
* `Papers.«arxiv-2408.07914».benchmark_finThree_diagonal_strict_mono`,
  `Papers.«arxiv-2408.07914».counterexample_rank_deficient_fourByThree_drop`,
  `Papers.«arxiv-2408.07914».counterexample_rank_deficient_threeByFour_rows_drop`.

## Source correspondence

* `JASA-v3.tex` (`arXiv:2408.07914v1`), Section 3.4
  ("Why double descent occurs", line 600): definition of the generalized condition number
  $\kappa(\mathbf{D}) = \gamma_1(\mathbf{D}) / \gamma_r(\mathbf{D})$ (citing Zielke 1988) and
  Cauchy interlacing monotonicity as $d \to n$ for fixed $n$ and symmetrically as $n \to d$ for
  fixed $d$, with maximum at $d = n$ under full rank (citing Horn & Johnson 2012, Theorem 4.3.4).
-/

public section

namespace Papers.arxiv_2408_07914

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

/-! ### 1. Invariance and positivity properties of `Matrix.pinvL2CondNumber` -/

private theorem rank_eq_zero_iff {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ) :
    D.rank = 0 ↔ D = 0 := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot, LinearEquiv.map_eq_zero_iff]

private theorem singularValues_toEuclideanLin_transpose {n d : ℕ}
    (D : Matrix (Fin n) (Fin d) ℝ) :
    (Dᵀ.toEuclideanLin).singularValues = (D.toEuclideanLin).singularValues := by
  have hadj : Dᵀ.toEuclideanLin = LinearMap.adjoint D.toEuclideanLin := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hadj, LinearMap.singularValues_adjoint]

/-- Transposition preserves `Matrix.pinvL2CondNumber` for real matrices:
`Dᵀ.pinvL2CondNumber = D.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_transpose {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ) :
    Dᵀ.pinvL2CondNumber = D.pinvL2CondNumber := by
  rw [← conjTranspose_eq_transpose_of_trivial, Matrix.pinvL2CondNumber_conjTranspose]

/-- The pseudoinverse spectral condition number is strictly positive if and only if the matrix is
nonzero. -/
theorem pinvL2CondNumber_pos_iff {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ) :
    0 < D.pinvL2CondNumber ↔ D ≠ 0 :=
  ⟨fun h h0 ↦ by simp [h0] at h,
    fun hD ↦ zero_lt_one.trans_le (Matrix.one_le_pinvL2CondNumber hD)⟩

/-- The pseudoinverse spectral condition number vanishes if and only if the matrix is zero. -/
theorem pinvL2CondNumber_eq_zero_iff {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ) :
    D.pinvL2CondNumber = 0 ↔ D = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hD
  exact ((pinvL2CondNumber_pos_iff D).mpr hD).ne' h

/-- Scaling a matrix by any nonzero real scalar `c` leaves `Matrix.pinvL2CondNumber` unchanged. -/
theorem pinvL2CondNumber_smul_of_ne_zero {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ) {c : ℝ}
    (hc : c ≠ 0) :
    (c • D).pinvL2CondNumber = D.pinvL2CondNumber := by
  rcases eq_or_ne D 0 with rfl | hD
  · simp
  · have hpos : 0 < D.rank := Nat.pos_iff_ne_zero.mpr ((rank_eq_zero_iff D).not.mpr hD)
    have hc_norm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    have hlin : (c • D).toEuclideanLin = c • D.toEuclideanLin := map_smul Matrix.toEuclideanLin c D
    have hrank : (c • D).rank = D.rank := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin,
        hlin, LinearMap.range_smul _ c hc]
    rw [Matrix.pinvL2CondNumber_eq_div_singularValues_of_rank_eq (c • D) (hrank.symm ▸ hpos) hrank,
      Matrix.pinvL2CondNumber_eq_div_singularValues_of_rank_eq D hpos rfl,
      hlin, LinearMap.singularValues_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hc_norm]

/-- Two-sided orthogonal invariance of `Matrix.pinvL2CondNumber`: for orthogonal matrices
`U ∈ unitaryGroup (Fin n) ℝ` and `V ∈ unitaryGroup (Fin d) ℝ`,
`((U : Matrix (Fin n) (Fin n) ℝ) * D * (V : Matrix (Fin d) (Fin d) ℝ)).pinvL2CondNumber =
D.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_unitary_mul_mul {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ)
    (U : unitaryGroup (Fin n) ℝ) (V : unitaryGroup (Fin d) ℝ) :
    ((U : Matrix (Fin n) (Fin n) ℝ) * D * (V : Matrix (Fin d) (Fin d) ℝ)).pinvL2CondNumber =
      D.pinvL2CondNumber := by
  let M := (U : Matrix (Fin n) (Fin n) ℝ) * D * (V : Matrix (Fin d) (Fin d) ℝ)
  have hσ : (M.toEuclideanLin).singularValues = (D.toEuclideanLin).singularValues := by
    rw [Matrix.singularValues_toEuclideanLin_mul_unitary,
      Matrix.singularValues_toEuclideanLin_unitary_mul]
  have hrank : M.rank = D.rank := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin,
      ← LinearMap.card_support_singularValues, ← LinearMap.card_support_singularValues, hσ]
  rcases eq_or_ne D 0 with rfl | hD
  · simp
  · have hpos : 0 < D.rank := Nat.pos_iff_ne_zero.mpr ((rank_eq_zero_iff D).not.mpr hD)
    rw [Matrix.pinvL2CondNumber_eq_div_singularValues_of_rank_eq M (hrank.symm ▸ hpos) hrank,
      Matrix.pinvL2CondNumber_eq_div_singularValues_of_rank_eq D hpos rfl, hσ]

/-! ### 2. Gram spectra and Cauchy interlacing monotonicity -/

private theorem isHermitian_transpose_mul_self {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ) :
    (Dᵀ * D).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self D

private theorem sq_singularValues_eq_eigenvalues₀_transpose_mul_self {n d : ℕ}
    (D : Matrix (Fin n) (Fin d) ℝ) (i : Fin d) :
    (D.toEuclideanLin).singularValues i ^ 2 =
      (isHermitian_transpose_mul_self D).eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hcomp : LinearMap.adjoint D.toEuclideanLin ∘ₗ D.toEuclideanLin =
      (Dᵀ * D).toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      toEuclideanLin, toLpLin_mul_same]
  rw [(D.toEuclideanLin).sq_singularValues_fin hdim i]
  have hcongr := LinearMap.IsSymmetric.eigenvalues_congr hcomp
    (D.toEuclideanLin).isSymmetric_adjoint_comp_self
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_transpose_mul_self D)) hdim
  rw [congrFun hcongr i, LinearMap.IsSymmetric.eigenvalues_cast
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_transpose_mul_self D))
    hdim finrank_euclideanSpace (Fintype.card_fin d).symm i]
  rfl

private theorem transpose_submatrix_mul_submatrix {n d₁ d₂ : ℕ} (D : Matrix (Fin n) (Fin d₂) ℝ)
    (f : Fin d₁ → Fin d₂) :
    (D.submatrix id f)ᵀ * (D.submatrix id f) = (Dᵀ * D).submatrix f f := by
  ext i j
  simp [Matrix.mul_apply]

private theorem posDef_transpose_mul_self_iff_mulVec_injective {n d : ℕ}
    (D : Matrix (Fin n) (Fin d) ℝ) :
    (Dᵀ * D).PosDef ↔ Function.Injective D.mulVec := by
  have hpsd : (Dᵀ * D).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self D
  rw [hpsd.posDef_iff_isUnit, ← conjTranspose_eq_transpose_of_trivial,
    Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective]

private theorem posDef_mul_transpose_self_iff_vecMul_injective {n d : ℕ}
    (D : Matrix (Fin n) (Fin d) ℝ) :
    (D * Dᵀ).PosDef ↔ Function.Injective D.vecMul := by
  have hpsd : (D * Dᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose D
  rw [hpsd.posDef_iff_isUnit, ← conjTranspose_eq_transpose_of_trivial,
    Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective]

/-- **Cauchy interlacing for the largest singular value (column submatrices)**: for any column
embedding `f : Fin d₁ ↪ Fin d₂` and matrix `D : Matrix (Fin n) (Fin d₂) ℝ`,
`(D.submatrix id f).toEuclideanLin.singularValues 0 ≤ D.toEuclideanLin.singularValues 0`. -/
theorem singularValues_zero_submatrix_cols_le {n d₁ d₂ : ℕ} (f : Fin d₁ ↪ Fin d₂)
    (D : Matrix (Fin n) (Fin d₂) ℝ) :
    (D.submatrix id f).toEuclideanLin.singularValues 0 ≤
      D.toEuclideanLin.singularValues 0 := by
  rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
  · have hzero : (D.submatrix id f).toEuclideanLin.singularValues 0 = 0 :=
      (D.submatrix id f).toEuclideanLin.singularValues_of_finrank_le (by simp)
    rw [hzero]
    exact D.toEuclideanLin.singularValues_nonneg 0
  · have hd₁₂ : d₁ ≤ d₂ := by simpa using Fintype.card_le_of_embedding f
    have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
    let B := D.submatrix id f
    let hGD := isHermitian_transpose_mul_self D
    let i₁ : Fin d₁ := ⟨0, hd₁⟩
    let i₂ : Fin d₂ := ⟨0, hd₂⟩
    have hsqB := sq_singularValues_eq_eigenvalues₀_transpose_mul_self B i₁
    have hsqD := sq_singularValues_eq_eigenvalues₀_transpose_mul_self D i₂
    have heqG : Bᵀ * B = (Dᵀ * D).submatrix f f := transpose_submatrix_mul_submatrix D f
    have hcongr : (isHermitian_transpose_mul_self B).eigenvalues₀ =
        (hGD.submatrix f).eigenvalues₀ :=
      LinearMap.IsSymmetric.eigenvalues_congr (congrArg Matrix.toEuclideanLin heqG)
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_transpose_mul_self B))
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hGD.submatrix f)) finrank_euclideanSpace
    have hint := hGD.eigenvalues₀_submatrix_le f (Fin.cast (Fintype.card_fin d₁).symm i₁)
    have hidx : Fin.castLE (Fintype.card_le_of_embedding f)
        (Fin.cast (Fintype.card_fin d₁).symm i₁) =
        Fin.cast (Fintype.card_fin d₂).symm i₂ := by
      ext; rfl
    rw [hidx] at hint
    have hsq : B.toEuclideanLin.singularValues 0 ^ 2 ≤ D.toEuclideanLin.singularValues 0 ^ 2 := by
      change B.toEuclideanLin.singularValues i₁ ^ 2 ≤ D.toEuclideanLin.singularValues i₂ ^ 2
      rw [hsqB, hsqD, congrFun hcongr]
      exact hint
    exact le_of_sq_le_sq hsq (D.toEuclideanLin.singularValues_nonneg 0)

/-- **Cauchy interlacing for the smallest column-indexed singular value**: for `1 ≤ d₁`, any column
embedding `f : Fin d₁ ↪ Fin d₂`, and any matrix `D : Matrix (Fin n) (Fin d₂) ℝ`,
`D.toEuclideanLin.singularValues (d₂ - 1) ≤
(D.submatrix id f).toEuclideanLin.singularValues (d₁ - 1)`. -/
theorem singularValues_pred_le_submatrix_cols {n d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (f : Fin d₁ ↪ Fin d₂)
    (D : Matrix (Fin n) (Fin d₂) ℝ) :
    D.toEuclideanLin.singularValues (d₂ - 1) ≤
      (D.submatrix id f).toEuclideanLin.singularValues (d₁ - 1) := by
  have hd₁₂ : d₁ ≤ d₂ := by simpa using Fintype.card_le_of_embedding f
  let B := D.submatrix id f
  let hGD := isHermitian_transpose_mul_self D
  let i₁ : Fin d₁ := ⟨d₁ - 1, by omega⟩
  let i₂ : Fin d₂ := ⟨d₂ - 1, by omega⟩
  have hsqB := sq_singularValues_eq_eigenvalues₀_transpose_mul_self B i₁
  have hsqD := sq_singularValues_eq_eigenvalues₀_transpose_mul_self D i₂
  have heqG : Bᵀ * B = (Dᵀ * D).submatrix f f := transpose_submatrix_mul_submatrix D f
  have hcongr : (isHermitian_transpose_mul_self B).eigenvalues₀ =
      (hGD.submatrix f).eigenvalues₀ :=
    LinearMap.IsSymmetric.eigenvalues_congr (congrArg Matrix.toEuclideanLin heqG)
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_transpose_mul_self B))
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hGD.submatrix f)) finrank_euclideanSpace
  have hint := hGD.eigenvalues₀_le_eigenvalues₀_submatrix f
    (Fin.cast (Fintype.card_fin d₁).symm i₁)
  have hidx : Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
      ((Fin.cast (Fintype.card_fin d₁).symm i₁).addNat
        (Fintype.card (Fin d₂) - Fintype.card (Fin d₁))) =
      Fin.cast (Fintype.card_fin d₂).symm i₂ := by
    ext
    simp only [Fin.val_cast, Fin.val_addNat, Fintype.card_fin, i₁, i₂]
    omega
  rw [hidx] at hint
  have hsq : D.toEuclideanLin.singularValues (d₂ - 1) ^ 2 ≤
      B.toEuclideanLin.singularValues (d₁ - 1) ^ 2 := by
    change D.toEuclideanLin.singularValues i₂ ^ 2 ≤ B.toEuclideanLin.singularValues i₁ ^ 2
    rw [hsqD, hsqB, congrFun hcongr]
    exact hint
  exact le_of_sq_le_sq hsq (B.toEuclideanLin.singularValues_nonneg (d₁ - 1))

/-- **Cauchy interlacing for the largest singular value (row submatrices)**: for any row embedding
`g : Fin n₁ ↪ Fin n₂` and matrix `D : Matrix (Fin n₂) (Fin d) ℝ`,
`(D.submatrix g id).toEuclideanLin.singularValues 0 ≤ D.toEuclideanLin.singularValues 0`. -/
theorem singularValues_zero_submatrix_rows_le {n₁ n₂ d : ℕ} (g : Fin n₁ ↪ Fin n₂)
    (D : Matrix (Fin n₂) (Fin d) ℝ) :
    (D.submatrix g id).toEuclideanLin.singularValues 0 ≤
      D.toEuclideanLin.singularValues 0 := by
  rw [← singularValues_toEuclideanLin_transpose (D.submatrix g id),
    ← singularValues_toEuclideanLin_transpose D]
  exact singularValues_zero_submatrix_cols_le g Dᵀ

/-- **Cauchy interlacing for the smallest row-indexed singular value**: for `1 ≤ n₁`, any row
embedding `g : Fin n₁ ↪ Fin n₂`, and any matrix `D : Matrix (Fin n₂) (Fin d) ℝ`,
`D.toEuclideanLin.singularValues (n₂ - 1) ≤
(D.submatrix g id).toEuclideanLin.singularValues (n₁ - 1)`. -/
theorem singularValues_pred_le_submatrix_rows {n₁ n₂ d : ℕ} (hn₁ : 1 ≤ n₁) (g : Fin n₁ ↪ Fin n₂)
    (D : Matrix (Fin n₂) (Fin d) ℝ) :
    D.toEuclideanLin.singularValues (n₂ - 1) ≤
      (D.submatrix g id).toEuclideanLin.singularValues (n₁ - 1) := by
  rw [← singularValues_toEuclideanLin_transpose (D.submatrix g id),
    ← singularValues_toEuclideanLin_transpose D]
  exact singularValues_pred_le_submatrix_cols hn₁ g Dᵀ

/-- **Column submatrix monotonicity of `Matrix.pinvL2CondNumber` (full column rank)**: for `1 ≤ d₁`,
an injective column embedding `f : Fin d₁ ↪ Fin d₂`, and `D : Matrix (Fin n) (Fin d₂) ℝ` with
`Function.Injective D.mulVec`, `(D.submatrix id f).pinvL2CondNumber ≤ D.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_submatrix_cols_le {n d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (f : Fin d₁ ↪ Fin d₂)
    {D : Matrix (Fin n) (Fin d₂) ℝ} (hD : Function.Injective D.mulVec) :
    (D.submatrix id f).pinvL2CondNumber ≤ D.pinvL2CondNumber := by
  have hd₁₂ : d₁ ≤ d₂ := by simpa using Fintype.card_le_of_embedding f
  have hd₂ : 1 ≤ d₂ := hd₁.trans hd₁₂
  let B := D.submatrix id f
  have hPD : (Dᵀ * D).PosDef := (posDef_transpose_mul_self_iff_mulVec_injective D).mpr hD
  have hPB : (Bᵀ * B).PosDef := by
    rw [transpose_submatrix_mul_submatrix]
    exact hPD.submatrix f.injective
  have hB_inj : Function.Injective B.mulVec :=
    (posDef_transpose_mul_self_iff_mulVec_injective B).mp hPB
  have hrD : D.rank = d₂ := by
    rw [D.rank_eq_card_iff_mulVec_injective.mpr hD, Fintype.card_fin]
  have hrB : B.rank = d₁ := by
    rw [B.rank_eq_card_iff_mulVec_injective.mpr hB_inj, Fintype.card_fin]
  have hσD_pos : 0 < D.toEuclideanLin.singularValues (d₂ - 1) := by
    rw [D.toEuclideanLin.singularValues_pos_iff_lt_finrank_range,
      ← D.rank_eq_finrank_range_toEuclideanLin, hrD]
    omega
  rw [Matrix.pinvL2CondNumber_eq_div_singularValues_of_rank_eq B (hrB.symm ▸ hd₁) hrB,
    Matrix.pinvL2CondNumber_eq_div_singularValues_of_rank_eq D (hrD.symm ▸ hd₂) hrD]
  exact div_le_div₀ (D.toEuclideanLin.singularValues_nonneg 0)
    (singularValues_zero_submatrix_cols_le f D) hσD_pos
    (singularValues_pred_le_submatrix_cols hd₁ f D)

/-- **Column submatrix monotonicity of `Matrix.pinvL2CondNumber` (positive-definite Gram form)**:
for `1 ≤ d₁`, `f : Fin d₁ ↪ Fin d₂`, and `(Dᵀ * D).PosDef`,
`(D.submatrix id f).pinvL2CondNumber ≤ D.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_submatrix_cols_le_of_posDef {n d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁)
    (f : Fin d₁ ↪ Fin d₂) {D : Matrix (Fin n) (Fin d₂) ℝ} (hD : (Dᵀ * D).PosDef) :
    (D.submatrix id f).pinvL2CondNumber ≤ D.pinvL2CondNumber :=
  pinvL2CondNumber_submatrix_cols_le hd₁ f
    ((posDef_transpose_mul_self_iff_mulVec_injective D).mp hD)

/-- **Row submatrix monotonicity of `Matrix.pinvL2CondNumber` (positive-definite dual Gram form)**:
for `1 ≤ n₁`, `g : Fin n₁ ↪ Fin n₂`, and `D : Matrix (Fin n₂) (Fin d) ℝ` with `(D * Dᵀ).PosDef`,
`(D.submatrix g id).pinvL2CondNumber ≤ D.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_submatrix_rows_le {n₁ n₂ d : ℕ} (hn₁ : 1 ≤ n₁) (g : Fin n₁ ↪ Fin n₂)
    {D : Matrix (Fin n₂) (Fin d) ℝ} (hD : (D * Dᵀ).PosDef) :
    (D.submatrix g id).pinvL2CondNumber ≤ D.pinvL2CondNumber := by
  rw [← pinvL2CondNumber_transpose (D.submatrix g id), transpose_submatrix,
    ← pinvL2CondNumber_transpose D]
  exact pinvL2CondNumber_submatrix_cols_le_of_posDef hn₁ g
    (by simpa only [transpose_transpose] using hD)

/-- **Row submatrix monotonicity of `Matrix.pinvL2CondNumber` (full row rank)**: for `1 ≤ n₁`,
`g : Fin n₁ ↪ Fin n₂`, and `Function.Injective D.vecMul`,
`(D.submatrix g id).pinvL2CondNumber ≤ D.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_submatrix_rows_le_of_vecMul_injective {n₁ n₂ d : ℕ} (hn₁ : 1 ≤ n₁)
    (g : Fin n₁ ↪ Fin n₂) {D : Matrix (Fin n₂) (Fin d) ℝ} (hD : Function.Injective D.vecMul) :
    (D.submatrix g id).pinvL2CondNumber ≤ D.pinvL2CondNumber :=
  pinvL2CondNumber_submatrix_rows_le hn₁ g
    ((posDef_mul_transpose_self_iff_vecMul_injective D).mpr hD)

/-! ### 3. Prefix monotonicity and maximum at the interpolation threshold `d = n` -/

private theorem castLE_comp_castLE {d₁ d₂ n : ℕ} (hd₁₂ : d₁ ≤ d₂) (hd₂n : d₂ ≤ n) :
    Fin.castLE hd₂n ∘ Fin.castLE hd₁₂ = Fin.castLE (hd₁₂.trans hd₂n) := by
  funext i
  ext
  rfl

private theorem submatrix_id_castLE_comp {m n d₁ d₂ : ℕ} (D : Matrix (Fin m) (Fin n) ℝ)
    (hd₁₂ : d₁ ≤ d₂) (hd₂n : d₂ ≤ n) :
    (D.submatrix id (Fin.castLE hd₂n)).submatrix id (Fin.castLE hd₁₂) =
      D.submatrix id (Fin.castLE (hd₁₂.trans hd₂n)) := by
  ext i j
  rfl

private theorem submatrix_castLE_id_comp {n d n₁ n₂ : ℕ} (D : Matrix (Fin n) (Fin d) ℝ)
    (hn₁₂ : n₁ ≤ n₂) (hn₂n : n₂ ≤ n) :
    (D.submatrix (Fin.castLE hn₂n) id).submatrix (Fin.castLE hn₁₂) id =
      D.submatrix (Fin.castLE (hn₁₂.trans hn₂n)) id := by
  ext i j
  rfl

/-- **Column-prefix monotonicity for full-column-rank rectangular matrices**: if
`Function.Injective D.mulVec` and `1 ≤ k₁ ≤ k₂ ≤ m`, then the `n × k₁` column prefix has
pseudoinverse spectral condition number at most that of the `n × k₂` column prefix. -/
theorem pinvL2CondNumber_prefix_cols_mono_of_injective {n m k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₁₂ : k₁ ≤ k₂) (hk₂m : k₂ ≤ m) {D : Matrix (Fin n) (Fin m) ℝ}
    (hD : Function.Injective D.mulVec) :
    (D.submatrix id (Fin.castLE (hk₁₂.trans hk₂m))).pinvL2CondNumber ≤
      (D.submatrix id (Fin.castLE hk₂m)).pinvL2CondNumber := by
  have hPD : (Dᵀ * D).PosDef := (posDef_transpose_mul_self_iff_mulVec_injective D).mpr hD
  have hPD₂ : ((D.submatrix id (Fin.castLE hk₂m))ᵀ *
      (D.submatrix id (Fin.castLE hk₂m))).PosDef := by
    rw [transpose_submatrix_mul_submatrix]
    exact hPD.submatrix (Fin.castLEEmb hk₂m).injective
  rw [← submatrix_id_castLE_comp D hk₁₂ hk₂m]
  exact pinvL2CondNumber_submatrix_cols_le_of_posDef hk₁ (Fin.castLEEmb hk₁₂) hPD₂

/-- **Row-prefix monotonicity for full-row-rank rectangular matrices**: if `(D * Dᵀ).PosDef` and
`1 ≤ k₁ ≤ k₂ ≤ m`, then the `k₁ × d` row prefix has pseudoinverse spectral condition number at
most that of the `k₂ × d` row prefix. -/
theorem pinvL2CondNumber_prefix_rows_mono_of_posDef {m d k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₁₂ : k₁ ≤ k₂) (hk₂m : k₂ ≤ m) {D : Matrix (Fin m) (Fin d) ℝ}
    (hD : (D * Dᵀ).PosDef) :
    (D.submatrix (Fin.castLE (hk₁₂.trans hk₂m)) id).pinvL2CondNumber ≤
      (D.submatrix (Fin.castLE hk₂m) id).pinvL2CondNumber := by
  have hPD₂ : ((D.submatrix (Fin.castLE hk₂m) id) *
      (D.submatrix (Fin.castLE hk₂m) id)ᵀ).PosDef := by
    have heq : (D.submatrix (Fin.castLE hk₂m) id) * (D.submatrix (Fin.castLE hk₂m) id)ᵀ =
        (D * Dᵀ).submatrix (Fin.castLE hk₂m) (Fin.castLE hk₂m) := by
      ext i j; simp [Matrix.mul_apply]
    rw [heq]
    exact hD.submatrix (Fin.castLEEmb hk₂m).injective
  rw [← submatrix_castLE_id_comp D hk₁₂ hk₂m]
  exact pinvL2CondNumber_submatrix_rows_le hk₁ (Fin.castLEEmb hk₁₂) hPD₂

/-- **Column-prefix monotonicity for nonsingular square matrices**: for
`D : Matrix (Fin n) (Fin n) ℝ` with `IsUnit D.det` and `1 ≤ k₁ ≤ k₂ ≤ n`,
`(D.submatrix id (Fin.castLE (hk₁₂.trans hk₂n))).pinvL2CondNumber ≤
(D.submatrix id (Fin.castLE hk₂n)).pinvL2CondNumber`. -/
theorem pinvL2CondNumber_prefix_cols_mono {n k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂)
    (hk₂n : k₂ ≤ n) {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsUnit D.det) :
    (D.submatrix id (Fin.castLE (hk₁₂.trans hk₂n))).pinvL2CondNumber ≤
      (D.submatrix id (Fin.castLE hk₂n)).pinvL2CondNumber :=
  pinvL2CondNumber_prefix_cols_mono_of_injective hk₁ hk₁₂ hk₂n
    (Matrix.mulVec_injective_of_isUnit (D.isUnit_iff_isUnit_det.mpr hD))

/-- **Row-prefix monotonicity for nonsingular square matrices**: for
`D : Matrix (Fin n) (Fin n) ℝ` with `IsUnit D.det` and `1 ≤ k₁ ≤ k₂ ≤ n`,
`(D.submatrix (Fin.castLE (hk₁₂.trans hk₂n)) id).pinvL2CondNumber ≤
(D.submatrix (Fin.castLE hk₂n) id).pinvL2CondNumber`. -/
theorem pinvL2CondNumber_prefix_rows_mono {n k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂)
    (hk₂n : k₂ ≤ n) {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsUnit D.det) :
    (D.submatrix (Fin.castLE (hk₁₂.trans hk₂n)) id).pinvL2CondNumber ≤
      (D.submatrix (Fin.castLE hk₂n) id).pinvL2CondNumber :=
  pinvL2CondNumber_prefix_rows_mono_of_posDef hk₁ hk₁₂ hk₂n
    ((posDef_mul_transpose_self_iff_vecMul_injective D).mpr
      (Matrix.vecMul_injective_of_isUnit (D.isUnit_iff_isUnit_det.mpr hD)))

/-- **Maximum at the interpolation threshold (columns)**: for nonsingular
`D : Matrix (Fin n) (Fin n) ℝ` and `1 ≤ k ≤ n`, the `n × k` column prefix satisfies
`(D.submatrix id (Fin.castLE hkn)).pinvL2CondNumber ≤ D.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_prefix_cols_le_self {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k ≤ n)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsUnit D.det) :
    (D.submatrix id (Fin.castLE hkn)).pinvL2CondNumber ≤ D.pinvL2CondNumber :=
  pinvL2CondNumber_submatrix_cols_le hk₁ (Fin.castLEEmb hkn)
    (Matrix.mulVec_injective_of_isUnit (D.isUnit_iff_isUnit_det.mpr hD))

/-- **Maximum at the interpolation threshold (rows)**: for nonsingular
`D : Matrix (Fin n) (Fin n) ℝ` and `1 ≤ k ≤ n`, the `k × n` row prefix satisfies
`(D.submatrix (Fin.castLE hkn) id).pinvL2CondNumber ≤ D.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_prefix_rows_le_self {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k ≤ n)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsUnit D.det) :
    (D.submatrix (Fin.castLE hkn) id).pinvL2CondNumber ≤ D.pinvL2CondNumber :=
  pinvL2CondNumber_submatrix_rows_le_of_vecMul_injective hk₁ (Fin.castLEEmb hkn)
    (Matrix.vecMul_injective_of_isUnit (D.isUnit_iff_isUnit_det.mpr hD))

/-- For nonsingular `D : Matrix (Fin n) (Fin n) ℝ` (`[NeZero n]`), `D.pinvL2CondNumber` is the
greatest value of `Matrix.pinvL2CondNumber` over all nonempty `n × k` column prefixes
(`1 ≤ k ≤ n`), attained at the interpolation threshold `k = n`. -/
theorem isGreatest_pinvL2CondNumber_prefix_cols {n : ℕ} [NeZero n]
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsUnit D.det) :
    IsGreatest
      {κ : ℝ | ∃ k : ℕ, 1 ≤ k ∧ ∃ hkn : k ≤ n,
        κ = (D.submatrix id (Fin.castLE hkn)).pinvL2CondNumber}
      D.pinvL2CondNumber := by
  refine ⟨⟨n, NeZero.one_le, le_rfl, ?_⟩, ?_⟩
  · have hid : D.submatrix id (Fin.castLE (le_rfl : n ≤ n)) = D := by ext i j; rfl
    rw [hid]
  · rintro _ ⟨k, hk₁, hkn, rfl⟩
    exact pinvL2CondNumber_prefix_cols_le_self hk₁ hkn hD

/-- For nonsingular `D : Matrix (Fin n) (Fin n) ℝ` (`[NeZero n]`), `D.pinvL2CondNumber` is the
greatest value of `Matrix.pinvL2CondNumber` over all nonempty `k × n` row prefixes (`1 ≤ k ≤ n`),
attained at the interpolation threshold `k = n`. -/
theorem isGreatest_pinvL2CondNumber_prefix_rows {n : ℕ} [NeZero n]
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsUnit D.det) :
    IsGreatest
      {κ : ℝ | ∃ k : ℕ, 1 ≤ k ∧ ∃ hkn : k ≤ n,
        κ = (D.submatrix (Fin.castLE hkn) id).pinvL2CondNumber}
      D.pinvL2CondNumber := by
  refine ⟨⟨n, NeZero.one_le, le_rfl, ?_⟩, ?_⟩
  · have hid : D.submatrix (Fin.castLE (le_rfl : n ≤ n)) id = D := by ext i j; rfl
    rw [hid]
  · rintro _ ⟨k, hk₁, hkn, rfl⟩
    exact pinvL2CondNumber_prefix_rows_le_self hk₁ hkn hD

/-- **Column-block augmentation monotonicity** (predictor augmentation $[\mathbf{X}, \mathbf{Z}]$):
for any full-column-rank matrix `M : Matrix (Fin n) (Fin (d₁ + d₂)) ℝ` with `1 ≤ d₁`, its leading
`n × d₁` predictor block `M.submatrix id (Fin.castAdd d₂)` satisfies
`(M.submatrix id (Fin.castAdd d₂)).pinvL2CondNumber ≤ M.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_castAdd_cols_le {n d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁)
    {M : Matrix (Fin n) (Fin (d₁ + d₂)) ℝ} (hM : Function.Injective M.mulVec) :
    (M.submatrix id (Fin.castAdd d₂)).pinvL2CondNumber ≤ M.pinvL2CondNumber :=
  pinvL2CondNumber_submatrix_cols_le hd₁ (Fin.castAddEmb d₂) hM

/-- **Row-block augmentation monotonicity** (observation augmentation
$[\mathbf{X}^T, \mathbf{W}^T]^T$): for any full-row-rank matrix
`M : Matrix (Fin (n₁ + n₂)) (Fin d) ℝ` (`(M * Mᵀ).PosDef`) with `1 ≤ n₁`, its leading `n₁ × d`
observation block `M.submatrix (Fin.castAdd n₂) id` satisfies
`(M.submatrix (Fin.castAdd n₂) id).pinvL2CondNumber ≤ M.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_castAdd_rows_le {n₁ n₂ d : ℕ} (hn₁ : 1 ≤ n₁)
    {M : Matrix (Fin (n₁ + n₂)) (Fin d) ℝ} (hM : (M * Mᵀ).PosDef) :
    (M.submatrix (Fin.castAdd n₂) id).pinvL2CondNumber ≤ M.pinvL2CondNumber :=
  pinvL2CondNumber_submatrix_rows_le hn₁ (Fin.castAddEmb n₂) hM

/-! ### 4. Almost-sure monotonicity on Gaussian random matrices -/

/-- A square standard Gaussian matrix `D ~ stdGaussianMatrix n n` is almost surely nonsingular
(`IsUnit D.det`). -/
theorem ae_isUnit_det_stdGaussianMatrix (n : ℕ) :
    ∀ᵐ D ∂TauCeti.Probability.stdGaussianMatrix n n, IsUnit D.det := by
  refine (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix
    (k := n) (n := n) le_rfl).mono fun D hD ↦ ?_
  have hdet : IsUnit (D * Dᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  rw [Matrix.det_mul, Matrix.det_transpose] at hdet
  exact isUnit_of_mul_isUnit_left hdet

/-- When `d ≤ n`, a tall standard Gaussian matrix `D ~ stdGaussianMatrix n d` almost surely has
positive-definite Gram matrix `(Dᵀ * D).PosDef` (full column rank). -/
theorem ae_posDef_transpose_mul_stdGaussianMatrix {n d : ℕ} (hdn : d ≤ n) :
    ∀ᵐ D ∂TauCeti.Probability.stdGaussianMatrix n d, (Dᵀ * D).PosDef := by
  let S : Set (Matrix (Fin d) (Fin n) ℝ) := {A | (A * Aᵀ).PosDef}
  have hS_eq : S = {A : Matrix (Fin d) (Fin n) ℝ | (A * Aᵀ).det ≠ 0} := by
    ext A
    have hpsd : (A * Aᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A
    exact hpsd.posDef_iff_det_ne_zero
  have hdet_meas : Measurable (fun A : Matrix (Fin d) (Fin n) ℝ ↦ (A * Aᵀ).det) := by
    have hentry : ∀ i j : Fin d, Measurable (fun A : Matrix (Fin d) (Fin n) ℝ ↦ (A * Aᵀ) i j) := by
      intro i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        (Matrix.measurable_apply (i := i) (j := k)).mul
          (Matrix.measurable_apply (i := j) (j := k))
    simp_rw [Matrix.det_apply]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦
      (Finset.measurable_prod Finset.univ fun i _ ↦ hentry (σ i) i).const_smul
        (Equiv.Perm.sign σ)
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact isOpen_ne.measurableSet.preimage hdet_meas
  have htr_meas : Measurable (Matrix.transpose :
      Matrix (Fin n) (Fin d) ℝ → Matrix (Fin d) (Fin n) ℝ) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      Matrix.measurable_apply (i := j) (j := i)
  have hae : ∀ᵐ A ∂(TauCeti.Probability.stdGaussianMatrix n d).map Matrix.transpose, A ∈ S := by
    rw [TauCeti.Probability.map_transpose_stdGaussianMatrix]
    exact TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hdn
  exact ((ae_map_iff htr_meas.aemeasurable hS_meas).mp hae).mono fun D hD ↦ by
    simpa [S] using hD

/-- **Almost-sure column-prefix monotonicity and interpolation-threshold maximum on Gaussian
matrices**: for `D ~ TauCeti.Probability.stdGaussianMatrix n n`, almost surely `IsUnit D.det`,
`Matrix.pinvL2CondNumber` increases monotonically across all column prefixes `1 ≤ d₁ ≤ d₂ ≤ n`, and
reaches its maximum over `{1, …, n}` at the interpolation point `d = n`. -/
theorem ae_pinvL2CondNumber_prefix_cols_mono_stdGaussianMatrix (n : ℕ) :
    ∀ᵐ D ∂TauCeti.Probability.stdGaussianMatrix n n,
      IsUnit D.det ∧
      (∀ {d₁ d₂ : ℕ}, 1 ≤ d₁ → ∀ (hd₁₂ : d₁ ≤ d₂) (hd₂n : d₂ ≤ n),
        (D.submatrix id (Fin.castLE hd₂n ∘ Fin.castLE hd₁₂)).pinvL2CondNumber ≤
          (D.submatrix id (Fin.castLE hd₂n)).pinvL2CondNumber) ∧
      (∀ {d : ℕ}, 1 ≤ d → ∀ (hdn : d ≤ n),
        (D.submatrix id (Fin.castLE hdn)).pinvL2CondNumber ≤ D.pinvL2CondNumber) ∧
      (1 ≤ n → IsGreatest
        {κ : ℝ | ∃ d : ℕ, 1 ≤ d ∧ ∃ hdn : d ≤ n,
          κ = (D.submatrix id (Fin.castLE hdn)).pinvL2CondNumber}
        D.pinvL2CondNumber) := by
  refine (ae_isUnit_det_stdGaussianMatrix n).mono fun D hD ↦ ⟨hD, ?_, ?_, ?_⟩
  · intro d₁ d₂ hd₁ hd₁₂ hd₂n
    rw [castLE_comp_castLE]
    exact pinvL2CondNumber_prefix_cols_mono hd₁ hd₁₂ hd₂n hD
  · intro d hd₁ hdn
    exact pinvL2CondNumber_prefix_cols_le_self hd₁ hdn hD
  · intro hn
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    exact isGreatest_pinvL2CondNumber_prefix_cols hD

/-- **Almost-sure row-prefix monotonicity and interpolation-threshold maximum on Gaussian
matrices**: for `D ~ TauCeti.Probability.stdGaussianMatrix n n`, almost surely
`Matrix.pinvL2CondNumber` increases monotonically across all row prefixes `1 ≤ n₁ ≤ n₂ ≤ n` and
reaches its maximum over `{1, …, n}` at `n₂ = n`. -/
theorem ae_pinvL2CondNumber_prefix_rows_mono_stdGaussianMatrix (n : ℕ) :
    ∀ᵐ D ∂TauCeti.Probability.stdGaussianMatrix n n,
      IsUnit D.det ∧
      (∀ {n₁ n₂ : ℕ}, 1 ≤ n₁ → ∀ (hn₁₂ : n₁ ≤ n₂) (hn₂n : n₂ ≤ n),
        (D.submatrix (Fin.castLE hn₂n ∘ Fin.castLE hn₁₂) id).pinvL2CondNumber ≤
          (D.submatrix (Fin.castLE hn₂n) id).pinvL2CondNumber) ∧
      (∀ {k : ℕ}, 1 ≤ k → ∀ (hkn : k ≤ n),
        (D.submatrix (Fin.castLE hkn) id).pinvL2CondNumber ≤ D.pinvL2CondNumber) ∧
      (1 ≤ n → IsGreatest
        {κ : ℝ | ∃ k : ℕ, 1 ≤ k ∧ ∃ hkn : k ≤ n,
          κ = (D.submatrix (Fin.castLE hkn) id).pinvL2CondNumber}
        D.pinvL2CondNumber) := by
  refine (ae_isUnit_det_stdGaussianMatrix n).mono fun D hD ↦ ⟨hD, ?_, ?_, ?_⟩
  · intro n₁ n₂ hn₁ hn₁₂ hn₂n
    rw [castLE_comp_castLE]
    exact pinvL2CondNumber_prefix_rows_mono hn₁ hn₁₂ hn₂n hD
  · intro k hk₁ hkn
    exact pinvL2CondNumber_prefix_rows_le_self hk₁ hkn hD
  · intro hn
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    exact isGreatest_pinvL2CondNumber_prefix_rows hD

/-- **Almost-sure column-prefix monotonicity for tall Gaussian matrices (`d ≤ n`)**: for
`D ~ TauCeti.Probability.stdGaussianMatrix n d` with `d ≤ n`, almost surely `(Dᵀ * D).PosDef` and
`Matrix.pinvL2CondNumber` is nondecreasing across all column prefixes `1 ≤ d₁ ≤ d₂ ≤ d`. -/
theorem ae_pinvL2CondNumber_prefix_cols_mono_rect_stdGaussianMatrix {n d : ℕ} (hdn : d ≤ n) :
    ∀ᵐ D ∂TauCeti.Probability.stdGaussianMatrix n d,
      (Dᵀ * D).PosDef ∧
      ∀ {d₁ d₂ : ℕ}, 1 ≤ d₁ → ∀ (hd₁₂ : d₁ ≤ d₂) (hd₂d : d₂ ≤ d),
        (D.submatrix id (Fin.castLE (hd₁₂.trans hd₂d))).pinvL2CondNumber ≤
          (D.submatrix id (Fin.castLE hd₂d)).pinvL2CondNumber := by
  refine (ae_posDef_transpose_mul_stdGaussianMatrix hdn).mono fun D hD ↦ ⟨hD, ?_⟩
  intro d₁ d₂ hd₁ hd₁₂ hd₂d
  exact pinvL2CondNumber_prefix_cols_mono_of_injective hd₁ hd₁₂ hd₂d
    ((posDef_transpose_mul_self_iff_mulVec_injective D).mp hD)

/-! ### 5. Concrete separation benchmark and rank-deficient counterexamples -/

private theorem singularValues_of_transpose_mul_eq_diagonal {n d : ℕ}
    (M : Matrix (Fin n) (Fin d) ℝ) (σ : Fin d → ℝ) (hσ_nn : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hGram : Mᵀ * M = Matrix.diagonal (fun i ↦ σ i ^ 2)) (i : Fin d) :
    (M.toEuclideanLin).singularValues i = σ i := by
  let e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  have hcomp : LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin =
      (Mᵀ * M).toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      toEuclideanLin, toLpLin_mul_same]
  have hμ_anti : Antitone (fun k : Fin d ↦ σ k ^ 2) := fun j k hjk ↦
    pow_le_pow_left₀ (hσ_nn k) (hσ_anti hjk) 2
  have heig : ∀ k : Fin d,
      (LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin) (e k) = (σ k ^ 2 : ℝ) • e k := by
    intro k
    rw [hcomp, hGram, toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_diagonal_apply_self e (fun j ↦ σ j ^ 2) k
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis M.toEuclideanLin e
    hμ_anti heig i
  exact (sq_eq_sq₀ (M.toEuclideanLin.singularValues_nonneg i) (hσ_nn i)).mp hsq

private theorem pinvL2CondNumber_of_full_col_rank_gram_diagonal {n d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin n) (Fin d) ℝ) (σ : Fin d → ℝ) (hσ_pos : ∀ i, 0 < σ i) (hσ_anti : Antitone σ)
    (hGram : Mᵀ * M = Matrix.diagonal (fun i ↦ σ i ^ 2)) :
    Function.Injective M.mulVec ∧
      M.pinvL2CondNumber = σ ⟨0, hd⟩ / σ ⟨d - 1, by omega⟩ := by
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i ↦ (hσ_pos i).le
  have hsv : ∀ i : Fin d, (M.toEuclideanLin).singularValues i = σ i :=
    singularValues_of_transpose_mul_eq_diagonal M σ hσ_nn hσ_anti hGram
  have hPD : (Mᵀ * M).PosDef := by
    rw [hGram]
    exact Matrix.PosDef.diagonal fun i ↦ pow_pos (hσ_pos i) 2
  have hinj : Function.Injective M.mulVec :=
    (posDef_transpose_mul_self_iff_mulVec_injective M).mp hPD
  have hr : M.rank = d := by
    rw [M.rank_eq_card_iff_mulVec_injective.mpr hinj, Fintype.card_fin]
  refine ⟨hinj, ?_⟩
  rw [Matrix.pinvL2CondNumber_eq_div_singularValues_of_rank_eq M (hr.symm ▸ hd) hr]
  exact congrArg₂ (· / ·) (hsv ⟨0, hd⟩) (hsv ⟨d - 1, by omega⟩)

/-- **Concrete `3 × 3` strict-monotonicity benchmark**: for `D = diagonal ![3, 2, 1] :
Matrix (Fin 3) (Fin 3) ℝ`, `D` is nonsingular (`IsUnit D.det`) and `Matrix.pinvL2CondNumber` of
its `3 × d` column prefixes strictly increases from `1` (`d = 1`) to `3 / 2` (`d = 2`) to `3`
(`d = 3`, agreeing with `D.l2CondNumber`). -/
theorem benchmark_finThree_diagonal_strict_mono :
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 2, 1]
    let D₁ : Matrix (Fin 3) (Fin 1) ℝ := D.submatrix id (Fin.castLE (by decide : 1 ≤ 3))
    let D₂ : Matrix (Fin 3) (Fin 2) ℝ := D.submatrix id (Fin.castLE (by decide : 2 ≤ 3))
    IsUnit D.det ∧
      D₁.pinvL2CondNumber = 1 ∧
      D₂.pinvL2CondNumber = 3 / 2 ∧
      D.pinvL2CondNumber = 3 ∧
      D.l2CondNumber = 3 ∧
      D₁.pinvL2CondNumber < D₂.pinvL2CondNumber ∧
      D₂.pinvL2CondNumber < D.pinvL2CondNumber := by
  dsimp only
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 2, 1]
  set D₁ : Matrix (Fin 3) (Fin 1) ℝ := D.submatrix id (Fin.castLE (by decide : 1 ≤ 3))
  set D₂ : Matrix (Fin 3) (Fin 2) ℝ := D.submatrix id (Fin.castLE (by decide : 2 ≤ 3))
  have hdet : IsUnit D.det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  have hD₁_gram : D₁ᵀ * D₁ = Matrix.diagonal (fun i : Fin 1 ↦ (![(3 : ℝ)] i) ^ 2) := by
    ext i j
    fin_cases i; fin_cases j
    simp [D₁, D, Matrix.mul_apply, Fin.sum_univ_three, sq]
  have hD₁_cond : D₁.pinvL2CondNumber = 1 := by
    have h := (pinvL2CondNumber_of_full_col_rank_gram_diagonal (by decide) D₁ ![(3 : ℝ)]
      (fun i ↦ by fin_cases i; norm_num)
      (fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl) hD₁_gram).2
    norm_num at h
    exact h
  have hD₂_gram : D₂ᵀ * D₂ = Matrix.diagonal (fun i : Fin 2 ↦ (![(3 : ℝ), 2] i) ^ 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D₂, D, Matrix.mul_apply, Fin.sum_univ_three, sq]
  have hD₂_cond : D₂.pinvL2CondNumber = 3 / 2 := by
    have h := (pinvL2CondNumber_of_full_col_rank_gram_diagonal (by decide) D₂ ![(3 : ℝ), 2]
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num) hD₂_gram).2
    norm_num at h
    exact h
  have hD_gram : Dᵀ * D = Matrix.diagonal (fun i : Fin 3 ↦ (![(3 : ℝ), 2, 1] i) ^ 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_three, sq]
  have hD_cond : D.pinvL2CondNumber = 3 := by
    have h := (pinvL2CondNumber_of_full_col_rank_gram_diagonal (by decide) D ![(3 : ℝ), 2, 1]
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num) hD_gram).2
    norm_num at h
    exact h
  have hl2 : D.l2CondNumber = 3 := by
    rw [← Matrix.pinvL2CondNumber_eq_l2CondNumber_of_isUnit (D.isUnit_iff_isUnit_det.mpr hdet),
      hD_cond]
  refine ⟨hdet, hD₁_cond, hD₂_cond, hD_cond, hl2, ?_, ?_⟩ <;> linarith

/-- **Rank-deficient `4 × 3` counterexample to unconditional column monotonicity**: augmenting the
full-column-rank `4 × 2` matrix `diag(10, 1)` by `[0, √99, 0, 0]ᵀ` produces a rank-`2` `4 × 3`
matrix `D` whose pseudoinverse spectral condition number drops strictly from `10` to `1`,
demonstrating that the full-column-rank hypothesis in `pinvL2CondNumber_submatrix_cols_le` cannot be
omitted. -/
theorem counterexample_rank_deficient_fourByThree_drop :
    let D : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of ![![10, 0, 0], ![0, 1, Real.sqrt 99], ![0, 0, 0], ![0, 0, 0]]
    let D₀ : Matrix (Fin 4) (Fin 2) ℝ := D.submatrix id (Fin.castLE (by decide : 2 ≤ 3))
    D.rank = 2 ∧
      ¬ Function.Injective D.mulVec ∧
      Function.Injective D₀.mulVec ∧
      D₀.pinvL2CondNumber = 10 ∧
      D.pinvL2CondNumber = 1 ∧
      D.pinvL2CondNumber < D₀.pinvL2CondNumber := by
  dsimp only
  set D : Matrix (Fin 4) (Fin 3) ℝ :=
    Matrix.of ![![10, 0, 0], ![0, 1, Real.sqrt 99], ![0, 0, 0], ![0, 0, 0]]
  set D₀ : Matrix (Fin 4) (Fin 2) ℝ := D.submatrix id (Fin.castLE (by decide : 2 ≤ 3))
  have hsq99 : Real.sqrt 99 * Real.sqrt 99 = 99 := Real.mul_self_sqrt (by norm_num)
  have hD₀_gram : D₀ᵀ * D₀ = Matrix.diagonal (fun i : Fin 2 ↦ (![(10 : ℝ), 1] i) ^ 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D₀, D, Matrix.mul_apply, Fin.sum_univ_four, sq]
  obtain ⟨hD₀_inj, hD₀_raw⟩ := pinvL2CondNumber_of_full_col_rank_gram_diagonal (by decide) D₀
    ![(10 : ℝ), 1] (fun i ↦ by fin_cases i <;> norm_num)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) hD₀_gram
  have hD₀_cond : D₀.pinvL2CondNumber = 10 := by
    norm_num at hD₀_raw
    exact hD₀_raw
  let σ : Fin 4 → ℝ := ![10, 10, 0, 0]
  have hDT_gram : (Dᵀ)ᵀ * Dᵀ = Matrix.diagonal (fun i : Fin 4 ↦ σ i ^ 2) := by
    rw [transpose_transpose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, σ, Matrix.mul_apply, Fin.sum_univ_three, hsq99] <;> norm_num
  have hsv_DT : ∀ i : Fin 4, (Dᵀ.toEuclideanLin).singularValues i = σ i :=
    singularValues_of_transpose_mul_eq_diagonal Dᵀ σ
      (fun i ↦ by fin_cases i <;> simp [σ])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [σ] at hij ⊢) hDT_gram
  have hσ0 : (D.toEuclideanLin).singularValues 0 = 10 := by
    rw [← singularValues_toEuclideanLin_transpose]; exact hsv_DT 0
  have hσ1 : (D.toEuclideanLin).singularValues 1 = 10 := by
    rw [← singularValues_toEuclideanLin_transpose]; exact hsv_DT 1
  have hσ2 : (D.toEuclideanLin).singularValues 2 = 0 := by
    rw [← singularValues_toEuclideanLin_transpose]; exact hsv_DT 2
  have hfinrank : Module.finrank ℝ (LinearMap.range D.toEuclideanLin) = 2 := by
    have hgt : 1 < Module.finrank ℝ (LinearMap.range D.toEuclideanLin) :=
      D.toEuclideanLin.singularValues_pos_iff_lt_finrank_range.mp (by rw [hσ1]; norm_num)
    have hle : Module.finrank ℝ (LinearMap.range D.toEuclideanLin) ≤ 2 :=
      D.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mp hσ2
    omega
  have hrank : D.rank = 2 := by
    rw [D.rank_eq_finrank_range_toEuclideanLin, hfinrank]
  have hnot_inj : ¬ Function.Injective D.mulVec := by
    intro hinj
    have hcard := D.rank_eq_card_iff_mulVec_injective.mpr hinj
    rw [hrank, Fintype.card_fin] at hcard
    omega
  have hD_cond : D.pinvL2CondNumber = 1 := by
    rw [Matrix.pinvL2CondNumber_eq_div_singularValues_of_rank_eq D (hrank.symm ▸ by decide) hrank,
      show 2 - 1 = 1 from rfl, hσ0, hσ1]
    norm_num
  refine ⟨hrank, hnot_inj, hD₀_inj, hD₀_cond, hD_cond, ?_⟩
  linarith

/-- **Rank-deficient `3 × 4` counterexample to unconditional row monotonicity**: transposing the
`4 × 3` counterexample yields a rank-`2` `3 × 4` matrix `R` whose leading `2 × 4` row prefix `R₀`
has full row rank and `R₀.pinvL2CondNumber = 10`, whereas `R.pinvL2CondNumber = 1 < 10`, showing
that `(R * Rᵀ).PosDef` cannot be omitted in `pinvL2CondNumber_submatrix_rows_le`. -/
theorem counterexample_rank_deficient_threeByFour_rows_drop :
    let R : Matrix (Fin 3) (Fin 4) ℝ :=
      (Matrix.of ![![10, 0, 0], ![0, 1, Real.sqrt 99], ![0, 0, 0], ![0, 0, 0]] :
        Matrix (Fin 4) (Fin 3) ℝ)ᵀ
    let R₀ : Matrix (Fin 2) (Fin 4) ℝ := R.submatrix (Fin.castLE (by decide : 2 ≤ 3)) id
    ¬ (R * Rᵀ).PosDef ∧
      (R₀ * R₀ᵀ).PosDef ∧
      R₀.pinvL2CondNumber = 10 ∧
      R.pinvL2CondNumber = 1 ∧
      R.pinvL2CondNumber < R₀.pinvL2CondNumber := by
  dsimp only
  obtain ⟨_, hnot_inj, hD₀_inj, hD₀_cond, hD_cond, hlt⟩ :=
    counterexample_rank_deficient_fourByThree_drop
  set D : Matrix (Fin 4) (Fin 3) ℝ :=
    Matrix.of ![![10, 0, 0], ![0, 1, Real.sqrt 99], ![0, 0, 0], ![0, 0, 0]]
  have hnot_pd : ¬ (Dᵀ * (Dᵀ)ᵀ).PosDef := by
    rw [transpose_transpose, posDef_transpose_mul_self_iff_mulVec_injective]
    exact hnot_inj
  have hR₀_eq : (Dᵀ).submatrix (Fin.castLE (by decide : 2 ≤ 3)) id =
      (D.submatrix id (Fin.castLE (by decide : 2 ≤ 3)))ᵀ := rfl
  have hR₀_pd : (((Dᵀ).submatrix (Fin.castLE (by decide : 2 ≤ 3)) id) *
      ((Dᵀ).submatrix (Fin.castLE (by decide : 2 ≤ 3)) id)ᵀ).PosDef := by
    rw [hR₀_eq, transpose_transpose, posDef_transpose_mul_self_iff_mulVec_injective]
    exact hD₀_inj
  refine ⟨hnot_pd, hR₀_pd, ?_, ?_, ?_⟩
  · rw [hR₀_eq, pinvL2CondNumber_transpose]; exact hD₀_cond
  · rw [pinvL2CondNumber_transpose]; exact hD_cond
  · rw [hR₀_eq, pinvL2CondNumber_transpose, pinvL2CondNumber_transpose]; exact hlt

end Papers.arxiv_2408_07914
