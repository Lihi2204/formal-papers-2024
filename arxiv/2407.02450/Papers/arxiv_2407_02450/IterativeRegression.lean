module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Merkley, Alice Y. Nam, Y. Kate Hong,
   Pulkit Grover, "Message-Relevant Dimension Reduction of Neural Populations", arXiv:2407.02450
   (v1), https://arxiv.org/abs/2407.02450v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02450.Regression
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Iterative Regression Algorithm and Orthonormal Basis Construction

Formalization of Section 2.2 (`\subsection{Iterative Regression}\label{sec:IR}`) and Algorithm 1
from Merkley, Nam, Hong, and Grover (`arXiv:2407.02450v1`).

## Main declarations

- `Papers.arxiv_2407_02450.deflateRows`, `Papers.arxiv_2407_02450.trialDeflate`:
  neuron-space orthogonal deflation $X^{(k)} = P_{W_k^\perp} X$ (Section 2.2) and trial-space
  rank-one deflation $X - X \hat{s} \hat{s}^{\mathsf{T}}$ (Algorithm 1, lines 6–8).
- `Papers.arxiv_2407_02450.subspaceRegressionVec`, `Papers.arxiv_2407_02450.rawIRVectors`,
  `Papers.arxiv_2407_02450.irVectors`, `Papers.arxiv_2407_02450.irOrthonormalBasis`,
  `Papers.arxiv_2407_02450.irTensorOrthonormalBasis`:
  subspace-restricted deflated regression, iterative Gram–Schmidt orthonormalization
  (`InnerProductSpace.gramSchmidtNormed`), single-timepoint `OrthonormalBasis` output, and
  per-timepoint tensor extension over `K` time bins.
- `Papers.arxiv_2407_02450.irVectors_zero_eq_firstIRVec`,
  `Papers.arxiv_2407_02450.orthonormal_irVectors`:
  agreement of the first IR basis vector with `firstIRVec` and orthonormality of the extracted
  Iterative Regression basis.
- `Papers.arxiv_2407_02450.deflateRows_gram_det_eq_zero`,
  `Papers.arxiv_2407_02450.trialDeflate_rowSpace_gram_det_eq_zero`:
  singularity of the deflated $n \times n$ matrix $X_0 X_0^{\mathsf{T}}$ after at least one
  deflation step along a neuron direction $v$ (explaining why Algorithm 1 line 10 requires
  subspace restriction or a pseudoinverse rather than an unreduced $n \times n$ matrix inverse).

## Source correspondence

- Section 2.2: `deflateRows`, `trialDeflate`,
  `subspaceRegressionVec`, `rawIRVectors`, `irVectors`, `irOrthonormalBasis`,
  `irTensorOrthonormalBasis`, `irVectors_zero_eq_firstIRVec`, `orthonormal_irVectors`.

## Formalization Notes

- Algorithm 1 (`\label{algo:ir}`, line 10) writes $v_q \gets (X_0 X_0^{\mathsf{T}})^{-1} X_0 M$
  directly on the deflated $n \times Q$ matrix $X_0$, whereas for $i \ge 2$ deflation reduces the
  rank of $X_0$ below $n$ so $\det(X_0 X_0^{\mathsf{T}}) = 0$ (`deflateRows_gram_det_eq_zero`,
  `trialDeflate_rowSpace_gram_det_eq_zero`). See `README.md#formalization-notes`.
-/

@[expose] public section

open InnerProductSpace Matrix ProbabilityTheory RealInnerProductSpace
open scoped Matrix

namespace Papers.arxiv_2407_02450

/-! ### 1. Neuron-Space and Trial-Space Deflation Operators -/

section Deflation

variable {n Q : ℕ}

/-- Neuron-space orthogonal deflation of `X : Matrix (Fin n) (Fin Q) ℝ` away from a subspace
`V : Submodule ℝ (EuclideanSpace ℝ (Fin n))`: each trial column is projected onto `Vᗮ`. -/
noncomputable def deflateRows (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (X : Matrix (Fin n) (Fin Q) ℝ) : Matrix (Fin n) (Fin Q) ℝ :=
  Matrix.of fun i j ↦ Vᗮ.starProjection (WithLp.toLp 2 fun r ↦ X r j) i

theorem deflateRows_def (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (X : Matrix (Fin n) (Fin Q) ℝ) :
    deflateRows V X =
      Matrix.of fun i j ↦ Vᗮ.starProjection (WithLp.toLp 2 fun r ↦ X r j) i := rfl

@[simp, grind =]
theorem deflateRows_apply (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (X : Matrix (Fin n) (Fin Q) ℝ) (i : Fin n) (j : Fin Q) :
    deflateRows V X i j = Vᗮ.starProjection (WithLp.toLp 2 fun r ↦ X r j) i := rfl

/-- When `V = ⊥`, `deflateRows ⊥ X` leaves `X` unchanged. -/
@[simp]
theorem deflateRows_bot (X : Matrix (Fin n) (Fin Q) ℝ) :
    deflateRows (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) X = X := by
  have htop : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ = ⊤ := by simp
  ext i j
  simp [deflateRows_apply, htop, Submodule.starProjection_top]

/-- Trial-space rank-one deflation $X - X \hat{s} \hat{s}^{\mathsf{T}}$ along a trial vector
`s : Fin Q → ℝ` (Algorithm 1, lines 6–8), where $\hat{s} = \|s\|_2^{-1} s$. -/
noncomputable def trialDeflate (s : Fin Q → ℝ) (X : Matrix (Fin n) (Fin Q) ℝ) :
    Matrix (Fin n) (Fin Q) ℝ :=
  let sHat : Fin Q → ℝ := ‖WithLp.toLp 2 s‖⁻¹ • s
  Matrix.of fun i j ↦ X i j - (X *ᵥ sHat) i * sHat j

theorem trialDeflate_def (s : Fin Q → ℝ) (X : Matrix (Fin n) (Fin Q) ℝ) :
    trialDeflate s X =
      let sHat : Fin Q → ℝ := ‖WithLp.toLp 2 s‖⁻¹ • s
      Matrix.of fun i j ↦ X i j - (X *ᵥ sHat) i * sHat j := rfl

/-- **Singularity of neuron-deflated $n \times n$ Gram matrix** (Algorithm 1, line 10 erratum):
for any nonzero vector `v : EuclideanSpace ℝ (Fin n)`, deflating `X` onto `(ℝ ∙ v)ᗮ` annihilates
`v`, so `(deflateRows (ℝ ∙ v) X * (deflateRows (ℝ ∙ v) X)ᵀ).det = 0`. -/
theorem deflateRows_gram_det_eq_zero
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (X : Matrix (Fin n) (Fin Q) ℝ) :
    (deflateRows (ℝ ∙ v) X * (deflateRows (ℝ ∙ v) X)ᵀ).det = 0 := by
  let X' := deflateRows (ℝ ∙ v) X
  have hXv : X'ᵀ *ᵥ ⇑v = 0 := by
    ext j
    have horth : ⟪v, (ℝ ∙ v)ᗮ.starProjection (WithLp.toLp 2 fun r ↦ X r j)⟫ = 0 := by
      have hmem := Submodule.starProjection_apply_mem (ℝ ∙ v)ᗮ (WithLp.toLp 2 fun r ↦ X r j)
      exact (Submodule.mem_orthogonal (ℝ ∙ v) _).mp hmem v (Submodule.mem_span_singleton_self v)
    simp only [X', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
      deflateRows_apply]
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using horth
  have hGram_v : (X' * X'ᵀ) *ᵥ ⇑v = 0 := by
    rw [← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_zero]
  have hnot_inj : ¬ Function.Injective (X' * X'ᵀ).mulVec := by
    intro hinj
    have h0 : (⇑v : Fin n → ℝ) = 0 := hinj (hGram_v.trans (Matrix.mulVec_zero _).symm)
    apply hv
    ext i
    exact congrFun h0 i
  have hnot_unit : ¬ IsUnit (X' * X'ᵀ).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    exact hnot_inj
  exact by_contra fun hdet0 ↦ hnot_unit (isUnit_iff_ne_zero.mpr hdet0)

/-- **Singularity of trial-deflated $n \times n$ Gram matrix along `s = Xᵀ *ᵥ v`**
(Algorithm 1, lines 6–10 erratum): when `s = Xᵀ *ᵥ v` is the projected trial score of a nonzero
vector `v : Fin n → ℝ`, trial-space deflation `X' = trialDeflate (Xᵀ *ᵥ v) X` annihilates `v` on
the left (`X'ᵀ *ᵥ v = 0`), so `(X' * X'ᵀ).det = 0`. -/
theorem trialDeflate_rowSpace_gram_det_eq_zero {v : Fin n → ℝ} (hv : v ≠ 0)
    (X : Matrix (Fin n) (Fin Q) ℝ) :
    (trialDeflate (Xᵀ *ᵥ v) X * (trialDeflate (Xᵀ *ᵥ v) X)ᵀ).det = 0 := by
  let s : Fin Q → ℝ := Xᵀ *ᵥ v
  let sHat : Fin Q → ℝ := ‖WithLp.toLp 2 s‖⁻¹ • s
  let X' := trialDeflate s X
  have hX'v : X'ᵀ *ᵥ v = 0 := by
    by_cases hs : s = 0
    · ext j
      have h0 : (Xᵀ *ᵥ v) j = 0 := congrFun hs j
      simp only [X', trialDeflate_def, s, hs, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_zero, sub_zero, Pi.zero_apply]
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] using h0
    · have hs_norm_ne : ‖(WithLp.toLp 2 s : EuclideanSpace ℝ (Fin Q))‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        intro h0
        apply hs
        ext j
        exact congrArg (fun x : EuclideanSpace ℝ (Fin Q) ↦ x j) h0
      have hs_norm_sq : ‖(WithLp.toLp 2 s : EuclideanSpace ℝ (Fin Q))‖ ^ 2 = s ⬝ᵥ s := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq, Real.norm_eq_abs]
      ext j
      have hsum : (∑ i : Fin n, (X i j - (X *ᵥ sHat) i * sHat j) * v i) =
          s j - (v ⬝ᵥ (X *ᵥ sHat)) * sHat j := by
        simp only [sub_mul, Finset.sum_sub_distrib, s, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hvXsHat : v ⬝ᵥ (X *ᵥ sHat) = ‖(WithLp.toLp 2 s : EuclideanSpace ℝ (Fin Q))‖ := by
        calc v ⬝ᵥ (X *ᵥ sHat)
            = (v ᵥ* X) ⬝ᵥ sHat := by rw [Matrix.dotProduct_mulVec]
          _ = s ⬝ᵥ sHat := by rw [← Matrix.mulVec_transpose]
          _ = ‖(WithLp.toLp 2 s : EuclideanSpace ℝ (Fin Q))‖⁻¹ * (s ⬝ᵥ s) := by
              simp [sHat, dotProduct_smul, smul_eq_mul]
          _ = ‖(WithLp.toLp 2 s : EuclideanSpace ℝ (Fin Q))‖⁻¹ *
                ‖(WithLp.toLp 2 s : EuclideanSpace ℝ (Fin Q))‖ ^ 2 := by rw [hs_norm_sq]
          _ = ‖(WithLp.toLp 2 s : EuclideanSpace ℝ (Fin Q))‖ := by
              rw [sq, ← mul_assoc, inv_mul_cancel₀ hs_norm_ne, one_mul]
      simp only [X', trialDeflate_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Pi.zero_apply]
      change (∑ i : Fin n, (X i j - (X *ᵥ sHat) i * sHat j) * v i) = 0
      rw [hsum, hvXsHat]
      simp only [sHat, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hs_norm_ne, one_mul, sub_self]
  have hGram_v : (X' * X'ᵀ) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hX'v, Matrix.mulVec_zero]
  have hnot_inj : ¬ Function.Injective (X' * X'ᵀ).mulVec := fun hinj ↦
    hv (hinj (hGram_v.trans (Matrix.mulVec_zero _).symm))
  have hnot_unit : ¬ IsUnit (X' * X'ᵀ).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    exact hnot_inj
  exact by_contra fun hdet0 ↦ hnot_unit (isUnit_iff_ne_zero.mpr hdet0)

end Deflation

/-! ### 2. Subspace-Restricted Regression and Iterative Regression Basis -/

section IterativeRegressionAlgo

variable {n Q : ℕ}

/-- Subspace-restricted regression vector in `Vᗮ` (Section 2.2 & Algorithm 1, lines 9–12):
deflects `X` onto `Vᗮ` (`X_V = deflateRows V X`), computes the OLS regression vector in coordinates
of an orthonormal basis of `Vᗮ`, and embeds the result back into `EuclideanSpace ℝ (Fin n)`.
When `V = ⊥`, this coincides with `WithLp.toLp 2 (regressionVec X M)`. -/
noncomputable def subspaceRegressionVec (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) : EuclideanSpace ℝ (Fin n) :=
  let b : OrthonormalBasis (Fin (Module.finrank ℝ Vᗮ)) ℝ Vᗮ := stdOrthonormalBasis ℝ Vᗮ
  let XV : Matrix (Fin n) (Fin Q) ℝ := deflateRows V X
  let Xred : Matrix (Fin (Module.finrank ℝ Vᗮ)) (Fin Q) ℝ :=
    Matrix.of fun k j ↦ ⟪(b k : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 fun r ↦ XV r j⟫
  let β : Fin (Module.finrank ℝ Vᗮ) → ℝ := regressionVec Xred M
  (∑ k : Fin (Module.finrank ℝ Vᗮ), β k • (b k : EuclideanSpace ℝ (Fin n)))

theorem subspaceRegressionVec_def (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) :
    subspaceRegressionVec V X M =
      let b : OrthonormalBasis (Fin (Module.finrank ℝ Vᗮ)) ℝ Vᗮ := stdOrthonormalBasis ℝ Vᗮ
      let XV : Matrix (Fin n) (Fin Q) ℝ := deflateRows V X
      let Xred : Matrix (Fin (Module.finrank ℝ Vᗮ)) (Fin Q) ℝ :=
        Matrix.of fun k j ↦ ⟪(b k : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 fun r ↦ XV r j⟫
      let β : Fin (Module.finrank ℝ Vᗮ) → ℝ := regressionVec Xred M
      (∑ k : Fin (Module.finrank ℝ Vᗮ), β k • (b k : EuclideanSpace ℝ (Fin n))) := rfl

/-- Every `subspaceRegressionVec V X M` lies in the orthogonal complement `Vᗮ`. -/
theorem subspaceRegressionVec_mem_orthogonal (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) :
    subspaceRegressionVec V X M ∈ Vᗮ := by
  rw [subspaceRegressionVec_def]
  dsimp only
  exact Submodule.sum_mem Vᗮ fun k _ ↦ Vᗮ.smul_mem _ (stdOrthonormalBasis ℝ Vᗮ k).2

/-- At the initial step `V = ⊥`, `subspaceRegressionVec ⊥ X M` equals
`WithLp.toLp 2 (regressionVec X M)`. -/
theorem subspaceRegressionVec_bot (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) :
    subspaceRegressionVec (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) X M =
      WithLp.toLp 2 (regressionVec X M) := by
  rw [subspaceRegressionVec_def]
  dsimp only
  set b : OrthonormalBasis (Fin (Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ)) ℝ
      (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ :=
    stdOrthonormalBasis ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ
  let U : Matrix (Fin (Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ))
      (Fin n) ℝ := Matrix.of fun k i ↦ (b k : EuclideanSpace ℝ (Fin n)) i
  have hU_ortho : U * Uᵀ = 1 := by
    ext k l
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hinner : ⟪b k, b l⟫ =
        ∑ i : Fin n, (b k : EuclideanSpace ℝ (Fin n)) i * (b l : EuclideanSpace ℝ (Fin n)) i := by
      rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hb := orthonormal_iff_ite.mp b.orthonormal
    rw [← hinner, hb k l]
  have hU_trans : Uᵀ * U = 1 := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have htop : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ = ⊤ := by simp
    let ej : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ :=
      ⟨PiLp.single 2 j (1 : ℝ), by simp [htop]⟩
    have hrepr := b.sum_repr ej
    have hcoord := congrArg (fun v : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ ↦
      (v : EuclideanSpace ℝ (Fin n)) i) hrepr
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      OrthonormalBasis.repr_apply_apply, ej, PiLp.ofLp_single, Pi.single_apply] at hcoord
    convert hcoord using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_inner : ⟪b k, ej⟫ = (b k : EuclideanSpace ℝ (Fin n)) j := by
      rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
      simp [ej, dotProduct]
    rw [hk_inner, mul_comm]
  have hXred : (Matrix.of fun k j ↦
      ⟪(b k : EuclideanSpace ℝ (Fin n)),
        WithLp.toLp 2 fun r ↦ deflateRows ⊥ X r j⟫) = U * X := by
    ext k j
    simp only [U, deflateRows_bot, Matrix.of_apply, Matrix.mul_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hGram_red : (U * X) * (U * X)ᵀ = U * (X * Xᵀ) * Uᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc U X, ← Matrix.mul_assoc X Xᵀ Uᵀ, ← Matrix.mul_assoc]
  have hInv_red : (U * (X * Xᵀ) * Uᵀ)⁻¹ = U * (X * Xᵀ)⁻¹ * Uᵀ := by
    by_cases hUnit : IsUnit (X * Xᵀ).det
    · apply Matrix.inv_eq_right_inv
      calc (U * (X * Xᵀ) * Uᵀ) * (U * (X * Xᵀ)⁻¹ * Uᵀ)
          = U * (X * Xᵀ) * (Uᵀ * U) * (X * Xᵀ)⁻¹ * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * ((X * Xᵀ) * (X * Xᵀ)⁻¹) * Uᵀ := by
            rw [hU_trans, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = U * (1 : Matrix (Fin n) (Fin n) ℝ) * Uᵀ := by rw [Matrix.mul_nonsing_inv _ hUnit]
        _ = 1 := by rw [Matrix.mul_one, hU_ortho]
    · have hnot' : ¬ IsUnit (U * (X * Xᵀ) * Uᵀ).det := by
        intro hUnit'
        apply hUnit
        have hleft : (Uᵀ * (U * (X * Xᵀ) * Uᵀ)⁻¹ * U) * (X * Xᵀ) = 1 := by
          calc (Uᵀ * (U * (X * Xᵀ) * Uᵀ)⁻¹ * U) * (X * Xᵀ)
              = Uᵀ * ((U * (X * Xᵀ) * Uᵀ)⁻¹ * (U * (X * Xᵀ) * Uᵀ)) * U := by
                  simp only [Matrix.mul_assoc, hU_trans, Matrix.mul_one]
            _ = Uᵀ * (1 : Matrix _ _ ℝ) * U := by rw [Matrix.nonsing_inv_mul _ hUnit']
            _ = 1 := by rw [Matrix.mul_one, hU_trans]
        exact Matrix.isUnit_det_of_left_inverse hleft
      rw [Matrix.nonsing_inv_apply_not_isUnit (X * Xᵀ) hUnit,
        Matrix.nonsing_inv_apply_not_isUnit (U * (X * Xᵀ) * Uᵀ) hnot',
        Matrix.mul_zero, Matrix.zero_mul]
  rw [hXred]
  ext i
  simp only [regressionVec_def, hGram_red, hInv_red, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum_i :
      (∑ k, ((U * (X * Xᵀ)⁻¹ * Uᵀ) *ᵥ ((U * X) *ᵥ M)) k * (b k : EuclideanSpace ℝ (Fin n)) i) =
        (Uᵀ *ᵥ ((U * (X * Xᵀ)⁻¹ * Uᵀ) *ᵥ ((U * X) *ᵥ M))) i := by
    simp only [U, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hsum_i, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  calc Uᵀ * (U * (X * Xᵀ)⁻¹ * Uᵀ) * (U * X)
      = (Uᵀ * U) * (X * Xᵀ)⁻¹ * (Uᵀ * U) * X := by simp only [Matrix.mul_assoc]
    _ = (X * Xᵀ)⁻¹ * X := by rw [hU_trans, Matrix.one_mul, Matrix.mul_one]

/-- Unnormalized sequence of Iterative Regression vectors constructed sequentially by deflating
along the span of previously extracted directions (Algorithm 1, lines 4–10). -/
noncomputable def rawIRVectors (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) :
    Fin n → EuclideanSpace ℝ (Fin n)
  | ⟨i, hi⟩ =>
    let prev : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ (Set.range fun j : Fin i ↦ rawIRVectors X M ⟨j.1, lt_trans j.2 hi⟩)
    subspaceRegressionVec prev (centerRows X) (centerVec M)
termination_by idx => idx.1

/-- Orthonormalized Iterative Regression (IR) vectors $\{v_1^*, \dots, v_n^*\}$ produced by
Gram–Schmidt orthonormalization of `rawIRVectors` (Algorithm 1, lines 11–12). -/
noncomputable def irVectors (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) :
    Fin n → EuclideanSpace ℝ (Fin n) :=
  gramSchmidtNormed ℝ (rawIRVectors X M)

theorem irVectors_def (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) :
    irVectors X M = gramSchmidtNormed ℝ (rawIRVectors X M) := rfl

/-- At `i = 0`, the raw IR vector is the unnormalized regression vector of the centered data. -/
theorem rawIRVectors_zero (hn : 0 < n) (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) :
    rawIRVectors X M ⟨0, hn⟩ = WithLp.toLp 2 (regressionVec (centerRows X) (centerVec M)) := by
  rw [rawIRVectors]
  have hemp : (Set.range fun j : Fin 0 ↦ rawIRVectors X M ⟨j.1, lt_trans j.2 hn⟩) = ∅ := by
    ext x
    simp
  simp [hemp, subspaceRegressionVec_bot]

/-- **First IR basis vector identity**: at `i = 0`, `irVectors X M ⟨0, hn⟩` equals
`firstIRVec (centerRows X) (centerVec M)`. -/
theorem irVectors_zero_eq_firstIRVec (hn : 0 < n) (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) :
    irVectors X M ⟨0, hn⟩ = firstIRVec (centerRows X) (centerVec M) := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  have hbot : (⟨0, hn⟩ : Fin (m + 1)) = ⊥ := rfl
  rw [irVectors_def, gramSchmidtNormed, hbot, gramSchmidt_bot, ← hbot, rawIRVectors_zero hn,
    firstIRVec_def]
  dsimp only
  rfl

/-- **Orthonormality of Iterative Regression vectors** (Section 2.2 & Algorithm 1): whenever
the sequential deflated regression vectors `rawIRVectors X M` are linearly independent,
`irVectors X M` is an orthonormal family in `EuclideanSpace ℝ (Fin n)`. -/
theorem orthonormal_irVectors {X : Matrix (Fin n) (Fin Q) ℝ} {M : Fin Q → ℝ}
    (hli : LinearIndependent ℝ (rawIRVectors X M)) :
    Orthonormal ℝ (irVectors X M) :=
  gramSchmidtNormed_orthonormal hli

/-- Bundled `OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))` returned by Iterative
Regression at a single time point (Algorithm 1, inner loop `i = 1, ..., n`). -/
noncomputable def irOrthonormalBasis (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  gramSchmidtOrthonormalBasis (𝕜 := ℝ)
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin]) (rawIRVectors X M)

/-- Each basis vector of `irOrthonormalBasis X M` equals `irVectors X M i` whenever the
sequential deflated regression vectors are linearly independent. -/
theorem irOrthonormalBasis_apply {X : Matrix (Fin n) (Fin Q) ℝ} {M : Fin Q → ℝ}
    (hli : LinearIndependent ℝ (rawIRVectors X M)) (i : Fin n) :
    irOrthonormalBasis X M i = irVectors X M i := by
  rw [irOrthonormalBasis,
    gramSchmidtOrthonormalBasis_apply (𝕜 := ℝ)
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
      ((gramSchmidtNormed_orthonormal hli).ne_zero i)]
  rfl

/-- Per-timepoint Iterative Regression over a 3D neural recording tensor
`X : Fin K → Matrix (Fin n) (Fin Q) ℝ` (Algorithm 1, outer loop `t = 1, ..., T_0`). -/
noncomputable def irTensorOrthonormalBasis {K : ℕ} (X : Fin K → Matrix (Fin n) (Fin Q) ℝ)
    (M : Fin Q → ℝ) :
    Fin K → OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  fun t ↦ irOrthonormalBasis (X t) M

end IterativeRegressionAlgo

/-! ### 3. Concrete Singularity Witness for Algorithm 1 Deflation -/

section SingularityWitness

/-- Concrete 2-neuron, 3-trial witness showing that after the first Iterative Regression step
`v₁*`, both neuron-space deflation (`deflateRows`) and trial-space deflation (`trialDeflate`)
produce a singular $2 \times 2$ matrix $X_0 X_0^{\mathsf{T}}$ with zero determinant. -/
theorem algo1_deflation_singularity_witness :
    let X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![-1, 0, 1], ![-1, 2, -1]]
    let M : Fin 3 → ℝ := ![-2, 1, 1]
    let v₁ : EuclideanSpace ℝ (Fin 2) := firstIRVec X M
    v₁ ≠ 0 ∧ (deflateRows (ℝ ∙ v₁) X * (deflateRows (ℝ ∙ v₁) X)ᵀ).det = 0 ∧
      (trialDeflate (Xᵀ *ᵥ ⇑v₁) X * (trialDeflate (Xᵀ *ᵥ ⇑v₁) X)ᵀ).det = 0 := by
  dsimp only
  set X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![-1, 0, 1], ![-1, 2, -1]]
  set M : Fin 3 → ℝ := ![-2, 1, 1]
  have hv_ne : regressionVec X M ≠ 0 := by
    have hXX : X * Xᵀ = Matrix.of ![![2, 0], ![0, 6]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [X, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    have hXM : X *ᵥ M = ![3, 3] := by
      ext i; fin_cases i <;> simp [X, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    have hv : regressionVec X M = ![3 / 2, 1 / 2] := by
      rw [regressionVec_def, hXX, hXM, Matrix.inv_def, Matrix.det_fin_two_of]
      ext i; fin_cases i <;>
        simp [Matrix.adjugate_fin_two_of, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        norm_num
    rw [hv]
    intro h0
    have h0' := congrFun h0 0
    norm_num at h0'
  have hv₁_ne : firstIRVec X M ≠ 0 := by
    intro h0
    have hnorm := norm_firstIRVec hv_ne
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hv₁_coe_ne : (⇑(firstIRVec X M) : Fin 2 → ℝ) ≠ 0 := fun h0 ↦
    hv₁_ne (by ext i; exact congrFun h0 i)
  exact ⟨hv₁_ne, deflateRows_gram_det_eq_zero hv₁_ne X,
    trialDeflate_rowSpace_gram_det_eq_zero hv₁_coe_ne X⟩

end SingularityWitness

end Papers.arxiv_2407_02450
