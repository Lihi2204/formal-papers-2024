module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Vaziri and Huazhen Fang,
"Optimal Inferential Control of Convolutional Neural Networks", arXiv:2410.09663 (v1),
https://arxiv.org/abs/2410.09663. Original paper copyright (c) 2024 Ali Vaziri and Huazhen Fang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.MatrixNormal.Measurability
public import Papers.arxiv_2410_09663.ProblemSetup

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Problem Transformation: Virtual Auxiliary System and Control-Inference Equivalence

This module formalizes Section IV-A (`Problem Transformation`) of Ali Vaziri and Huazhen Fang,
*Optimal Inferential Control of Convolutional Neural Networks* (`arXiv:2410.09663v1`):

1. **Virtual auxiliary system and compact state-space form (`packVirtualState`,
   `virtualObsMatrix`, `virtualDynamicsMap`, `virtualSystemCompact_iff`)**: constructs the stacked
   virtual state `X̄_t = [X_t; U_t; ΔU_t] ∈ ℝ^{((n + l) + l) × m}`, virtual observation
   `Ȳ_t = [X^{ref}; U^{ref}] ∈ ℝ^{(n + l) × m}`, observation matrix `H = [I_{n+l}, 0]`, process
   noise `W̄_t = [[0; W_t]; W_t]`, observation noise `V̄_t = [V_{X,t}; V_{U,t}]`, and nonlinear
   dynamics `f_{CNN}(X̄_t) = [CNN_θ(X_t, U_t); U_t; 0]`, proving exact algebraic equivalence
   between the componentwise virtual equations and the compact state-space system, together with
   conditional matrix-normal observation laws and joint observation density factorization.
2. **MAP trajectory estimation and control-inference equivalence (`virtualActiveLogPosterior`,
   `virtualFullLogPosterior`, `control_inference_equivalence`,
   `control_inference_equivalence_special_case`)**: formalizes the Markovian log-posterior of the
   virtual system and proves Theorem 1: whenever `Σ_{V_X}, Ψ_{V_X}, Σ_{V_U}, Ψ_{V_U}, Σ_W, Ψ_W`
   and `R, Q_U, Q_{ΔU}` are positive definite with matching Kronecker covariances, maximizing the
   MAP log-posterior over feasible trajectories is strictly equivalent (`IsMaxOn ↔ IsMinOn`) to
   minimizing the original matrix-based CNN MPC objective.

## Main declarations

- Augmented virtual state-space system:
  `Papers.arxiv_2410_09663.packVirtualState`, `Papers.arxiv_2410_09663.virtualStateOf`,
  `Papers.arxiv_2410_09663.virtualControlOf`, `Papers.arxiv_2410_09663.virtualIncrementOf`,
  `Papers.arxiv_2410_09663.packVirtualObs`, `Papers.arxiv_2410_09663.packVirtualProcessNoise`,
  `Papers.arxiv_2410_09663.packVirtualObsNoise`, `Papers.arxiv_2410_09663.virtualObsMatrix`,
  `Papers.arxiv_2410_09663.virtualDynamicsMap`,
  `Papers.arxiv_2410_09663.virtualObsMatrix_mul_add_noise`,
  `Papers.arxiv_2410_09663.virtualDynamicsMap_add_noise`,
  `Papers.arxiv_2410_09663.virtualSystemCompact_iff`,
  `Papers.arxiv_2410_09663.hasLaw_add_matrixNormalMeasure`,
  `Papers.arxiv_2410_09663.hasLaw_packVirtualObsNoise`,
  `Papers.arxiv_2410_09663.matrixNormalPDFReal_packVirtualObsNoise_eq_mul`.
- MAP estimation and Theorem 1 (control-inference equivalence):
  `Papers.arxiv_2410_09663.virtualActiveLogPosterior`,
  `Papers.arxiv_2410_09663.virtualFullLogPosterior`,
  `Papers.arxiv_2410_09663.virtualActiveRolloutLogPosterior`,
  `Papers.arxiv_2410_09663.virtualFullRolloutLogPosterior`,
  `Papers.arxiv_2410_09663.trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_eq`,
  `Papers.arxiv_2410_09663.trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_symm_eq`,
  `Papers.arxiv_2410_09663.virtualActiveRolloutLogPosterior_eq_neg_half_add_const`,
  `Papers.arxiv_2410_09663.virtualFullRolloutLogPosterior_eq_neg_half_add_const`,
  `Papers.arxiv_2410_09663.control_inference_equivalence_active`,
  `Papers.arxiv_2410_09663.control_inference_equivalence`,
  `Papers.arxiv_2410_09663.control_inference_equivalence_trajectory`,
  `Papers.arxiv_2410_09663.control_inference_equivalence_special_case`,
  `Papers.arxiv_2410_09663.literalKroneckerCondition_trace_counterexample`,
  `Papers.arxiv_2410_09663.literalTheorem1_control_inference_equivalence_counterexample`.

## Source correspondence

From `ArXiv_OIC_CNN.tex` (`arXiv:2410.09663v1`):

- `\label{virtual-system}` and `\label{virtual-system-compact}` (Section IV-A, Eqs. (4)–(5)):
  `packVirtualState`, `virtualStateOf`, `virtualControlOf`, `virtualIncrementOf`, `packVirtualObs`,
  `packVirtualProcessNoise`, `packVirtualObsNoise`, `virtualObsMatrix`, `virtualDynamicsMap`,
  `virtualObsMatrix_mul_add_noise`, `virtualDynamicsMap_add_noise`, `virtualSystemCompact_iff`,
  `hasLaw_add_matrixNormalMeasure`, `hasLaw_packVirtualObsNoise`,
  `matrixNormalPDFReal_packVirtualObsNoise_eq_mul`.
- `\label{MAP-for-virtual-system}` and `\label{control-inference-equivalence}` (Section IV-A,
  Eq. (6), Theorem 1, and special-case remark):
  `virtualActiveLogPosterior`, `virtualFullLogPosterior`, `virtualActiveRolloutLogPosterior`,
  `virtualFullRolloutLogPosterior`, `control_inference_equivalence_active`,
  `control_inference_equivalence`, `control_inference_equivalence_trajectory`,
  `control_inference_equivalence_special_case`,
  `literalKroneckerCondition_trace_counterexample`,
  `literalTheorem1_control_inference_equivalence_counterexample`.

## Formalization Notes

1. **Kronecker factor order in Theorem 1 and its
   special-case remark (Section IV-A, lines 294, 318–325)**:
   Under column-stacking vectorization (`Matrix.vec`, matching `mpcStageCost_eq_vec_dotProduct`),
   `(Σ⁻¹ E Ψ⁻¹ Eᵀ).trace = E.vec ⬝ᵥ ((Ψ ⊗ₖ Σ)⁻¹ *ᵥ E.vec)` (`Moments.lean`), so matching the
   MPC stage trace `(Eᵀ W⁻¹ E).trace = E.vec ⬝ᵥ ((I_m ⊗ₖ W)⁻¹ *ᵥ E.vec)` requires the factor
   order `Ψ ⊗ₖ Σ = I_m ⊗ₖ W` (`trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_eq`, with
   special case `Σ = W, Ψ = I_m`), whereas row-stacking `Eᵀ.vec` yields
   `Σ ⊗ₖ Ψ = W ⊗ₖ I_m` (`trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_symm_eq`).
   Both Theorem 1 (`Σ ⊗ Ψ = I ⊗ R`, etc.) and the subsequent special-case remark (`Ψ = R, Σ = I`,
   etc.) reverse these factors. `literalKroneckerCondition_trace_counterexample` and
   `literalTheorem1_control_inference_equivalence_counterexample` show that even when `n = l = m`
   (`n = l = m = 2`), the literal conditions of Theorem 1 and its special-case remark make both
   the trace identity and the MAP/MPC optima equivalence fail on a concrete `SpatiotemporalConvNet`.
2. **Initial-increment index convention in the log-posterior proof (Section IV-A)**:
   The log-likelihood sum in the proof of Theorem 1 sums `log p(ΔU_t)` over `t = k + 1, …, k + H`
   and then rewrites the trace sum over `t = k, …, k + H`. Both `virtualActiveLogPosterior`
   (`t = k + 1, …, k + H`) and `virtualFullLogPosterior` (`t = k, …, k + H`) are formalized and
   proved equivalent to `mpcActiveRolloutCost` and `mpcRolloutCost` respectively.
-/

public section

section MatrixNormalConditionalHelpers

open MeasureTheory ProbabilityTheory Real
open scoped Kronecker Matrix

instance Matrix.instStandardBorelSpace {m n α : Type*} [Countable m] [Countable n]
    [MeasurableSpace α] [StandardBorelSpace α] : StandardBorelSpace (Matrix m n α) :=
  inferInstanceAs <| StandardBorelSpace (m → n → α)

namespace TauCeti.Probability

noncomputable def matrixNormalCondKernel {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (V : Matrix κ κ ℝ) :
    Kernel (Matrix ι₂ κ ℝ) (Matrix ι₁ κ ℝ) where
  toFun X₂ := matrixNormalMeasure (matrixNormalCondMean M U X₂) U.gaussianCondCov V
  measurable' := by
    have h1 : Measurable fun X₂ : Matrix ι₂ κ ℝ ↦
        ((matrixNormalCondMean M U X₂ : ι₁ → κ → ℝ),
          ((U.gaussianCondCov : ι₁ → ι₁ → ℝ), (V : κ → κ → ℝ))) := by
      refine Measurable.prodMk ?_ measurable_const
      refine Measurable.of_eval_matrix (fun X₂ ↦ matrixNormalCondMean M U X₂) fun i j ↦ ?_
      simp only [matrixNormalCondMean_def, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply]
      fun_prop
    exact measurable_matrixNormalMeasure.comp h1

instance isMarkovKernel_matrixNormalCondKernel {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (V : Matrix κ κ ℝ) :
    IsMarkovKernel (matrixNormalCondKernel M U V) :=
  ⟨fun _ ↦ by change IsProbabilityMeasure (matrixNormalMeasure _ _ _); infer_instance⟩

@[simp]
theorem matrixNormalCondKernel_apply {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (V : Matrix κ κ ℝ) (X₂ : Matrix ι₂ κ ℝ) :
    matrixNormalCondKernel M U V X₂ =
      matrixNormalMeasure (matrixNormalCondMean M U X₂) U.gaussianCondCov V := by rfl

private lemma matrixVecMeasurableEquiv_symm_kronecker_one {ι ι' κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι' ι ℝ) (z : EuclideanSpace ℝ (κ × ι)) :
    (matrixVecMeasurableEquiv 2).symm (((1 : Matrix κ κ ℝ) ⊗ₖ A).toEuclideanLin z) =
      A * (matrixVecMeasurableEquiv 2).symm z := by
  ext i j
  rw [matrixVecMeasurableEquiv_symm_apply, Matrix.of_apply]
  have hlin : (((1 : Matrix κ κ ℝ) ⊗ₖ A).toEuclideanLin z).ofLp =
      ((1 : Matrix κ κ ℝ) ⊗ₖ A) *ᵥ z.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) ((1 : Matrix κ κ ℝ) ⊗ₖ A) z
  rw [hlin, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply,
    matrixVecMeasurableEquiv_symm_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Ne.symm hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma indepFun_mul_matrixNormalMeasure {ι ι₁ ι₂ κ : Type*}
    [Fintype ι] [Finite ι₁] [Finite ι₂] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℝ) {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef)
    (A : Matrix ι₁ ι ℝ) (B : Matrix ι₂ ι ℝ) (hAB : A * U * Bᵀ = 0) :
    IndepFun (fun X : Matrix ι κ ℝ ↦ A * X) (fun X : Matrix ι κ ℝ ↦ B * X)
      (matrixNormalMeasure M U V) := by
  classical
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  let K₁ : Matrix (κ × ι₁) (κ × ι) ℝ := (1 : Matrix κ κ ℝ) ⊗ₖ A
  let K₂ : Matrix (κ × ι₂) (κ × ι) ℝ := (1 : Matrix κ κ ℝ) ⊗ₖ B
  have hcross : K₁ * (V ⊗ₖ U) * K₂ᵀ = 0 := by
    have hprod : K₁ * (V ⊗ₖ U) * K₂ᵀ = ((1 : Matrix κ κ ℝ) * V * (1 : Matrix κ κ ℝ)ᵀ) ⊗ₖ
        (A * U * Bᵀ) := by
      simp only [K₁, K₂, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul]
    rw [hprod, hAB]; ext ⟨_, _⟩ ⟨_, _⟩; simp
  have hindVec :=
    (indepFun_matrix_multivariateGaussian_iff (WithLp.toLp 2 M.vec) (hV.kronecker hU) K₁ K₂).mpr
      hcross
  have hindMat := hindVec.comp (matrixVecMeasurableEquiv 2).symm.measurable
    (matrixVecMeasurableEquiv 2).symm.measurable
  have hcompA : (matrixVecMeasurableEquiv 2).symm ∘ (fun z ↦ K₁.toEuclideanLin z) =
      fun z ↦ A * (matrixVecMeasurableEquiv 2).symm z :=
    funext (matrixVecMeasurableEquiv_symm_kronecker_one A)
  have hcompB : (matrixVecMeasurableEquiv 2).symm ∘ (fun z ↦ K₂.toEuclideanLin z) =
      fun z ↦ B * (matrixVecMeasurableEquiv 2).symm z :=
    funext (matrixVecMeasurableEquiv_symm_kronecker_one B)
  rw [hcompA, hcompB] at hindMat
  have hmeasA : Measurable (fun X : Matrix ι κ ℝ ↦ A * X) :=
    Measurable.of_eval_matrix _ fun i j ↦ by simp only [Matrix.mul_apply]; fun_prop
  have hmeasB : Measurable (fun X : Matrix ι κ ℝ ↦ B * X) :=
    Measurable.of_eval_matrix _ fun i j ↦ by simp only [Matrix.mul_apply]; fun_prop
  rw [indepFun_iff_map_prod_eq_prod_map_map hmeasA.aemeasurable hmeasB.aemeasurable,
    matrixNormalMeasure_of_posSemidef M hU hV,
    Measure.map_map (hmeasA.prodMk hmeasB) (matrixVecMeasurableEquiv 2).symm.measurable,
    Measure.map_map hmeasA (matrixVecMeasurableEquiv 2).symm.measurable,
    Measure.map_map hmeasB (matrixVecMeasurableEquiv 2).symm.measurable]
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (hmeasA.comp (matrixVecMeasurableEquiv 2).symm.measurable).aemeasurable
    (hmeasB.comp (matrixVecMeasurableEquiv 2).symm.measurable).aemeasurable).mp hindMat

theorem condDistrib_matrixNormalMeasure {Ω ι₁ ι₂ κ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]
    (X : Ω → Matrix (ι₁ ⊕ ι₂) κ ℝ) (M : Matrix (ι₁ ⊕ ι₂) κ ℝ)
    {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hX : HasLaw X (matrixNormalMeasure M U V) P)
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    condDistrib (fun ω ↦ (X ω).submatrix Sum.inl id)
        (fun ω ↦ (X ω).submatrix Sum.inr id) P =ᵐ[
      P.map (fun ω ↦ (X ω).submatrix Sum.inr id)] matrixNormalCondKernel M U V := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let A : Matrix ι₁ ι₂ ℝ :=
    U.submatrix Sum.inl Sum.inr * (U.submatrix Sum.inr Sum.inr).covariancePseudoInverse
  let Rmat : Matrix ι₁ (ι₁ ⊕ ι₂) ℝ := Matrix.fromCols 1 (-A)
  let P₂ : Matrix ι₂ (ι₁ ⊕ ι₂) ℝ := Matrix.fromCols 0 1
  have hblocks : Matrix.fromBlocks (U.submatrix Sum.inl Sum.inl) (U.submatrix Sum.inl Sum.inr)
      (U.submatrix Sum.inr Sum.inl) (U.submatrix Sum.inr Sum.inr) = U := by
    ext (i | i) (j | j) <;> rfl
  have hAU₂₂ : A * U.submatrix Sum.inr Sum.inr = U.submatrix Sum.inl Sum.inr := by
    simpa only [A, Matrix.toBlocks₁₂_eq_submatrix, Matrix.toBlocks₂₂_eq_submatrix] using
      hU.toBlocks₁₂_mul_covariancePseudoInverse_mul
  have hP₂mul (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) : P₂ * Z = Z.submatrix Sum.inr id := by
    ext i j; simp [P₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hRmul (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) :
      Rmat * Z = Z.submatrix Sum.inl id - A * Z.submatrix Sum.inr id := by
    ext i j; simp [Rmat, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]
  have hP₂cov : P₂ * U * P₂ᵀ = U.submatrix Sum.inr Sum.inr := by
    calc P₂ * U * P₂ᵀ
        = Matrix.fromCols (0 : Matrix ι₂ ι₁ ℝ) 1 *
            Matrix.fromBlocks (U.submatrix Sum.inl Sum.inl) (U.submatrix Sum.inl Sum.inr)
              (U.submatrix Sum.inr Sum.inl) (U.submatrix Sum.inr Sum.inr) *
            (Matrix.fromCols (0 : Matrix ι₂ ι₁ ℝ) 1)ᵀ := by rw [hblocks]
      _ = U.submatrix Sum.inr Sum.inr := by
          simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
            Matrix.fromCols_mul_fromRows]
  have hRcov : Rmat * U * Rmatᵀ = U.gaussianCondCov := by
    calc Rmat * U * Rmatᵀ
        = Matrix.fromCols 1 (-A) *
            Matrix.fromBlocks (U.submatrix Sum.inl Sum.inl) (U.submatrix Sum.inl Sum.inr)
              (U.submatrix Sum.inr Sum.inl) (U.submatrix Sum.inr Sum.inr) *
            (Matrix.fromCols 1 (-A))ᵀ := by rw [hblocks]
      _ = (U.submatrix Sum.inl Sum.inl - A * U.submatrix Sum.inr Sum.inl) * 1 +
            (U.submatrix Sum.inl Sum.inr - A * U.submatrix Sum.inr Sum.inr) * (-A)ᵀ := by
          simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
            Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
      _ = U.gaussianCondCov := by
          rw [hAU₂₂, sub_self]; simp [Matrix.gaussianCondCov_def, A, Matrix.mul_assoc]
  have hcross : P₂ * U * Rmatᵀ = 0 := by
    have hRU : Rmat * U * P₂ᵀ = 0 := by
      calc Rmat * U * P₂ᵀ
          = Matrix.fromCols 1 (-A) *
              Matrix.fromBlocks (U.submatrix Sum.inl Sum.inl) (U.submatrix Sum.inl Sum.inr)
                (U.submatrix Sum.inr Sum.inl) (U.submatrix Sum.inr Sum.inr) *
              (Matrix.fromCols (0 : Matrix ι₂ ι₁ ℝ) 1)ᵀ := by rw [hblocks]
        _ = (U.submatrix Sum.inl Sum.inl - A * U.submatrix Sum.inr Sum.inl) *
              (0 : Matrix ι₁ ι₂ ℝ) +
            (U.submatrix Sum.inl Sum.inr - A * U.submatrix Sum.inr Sum.inr) *
              (1 : Matrix ι₂ ι₂ ℝ) := by
            simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
              Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
        _ = 0 := by rw [hAU₂₂, sub_self]; simp
    have hT : (Rmat * U * P₂ᵀ)ᵀ = 0 := by rw [hRU, Matrix.transpose_zero]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hU.isHermitian.isSymm.eq] at hT
    simpa only [Matrix.mul_assoc] using hT
  have hmeasSub1 : Measurable fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inl id :=
    Measurable.of_eval_matrix _ fun i j ↦ by fun_prop
  have hmeasSub2 : Measurable fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id :=
    Measurable.of_eval_matrix _ fun i j ↦ by fun_prop
  have hmeasR : Measurable fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Rmat * Z :=
    Measurable.of_eval_matrix _ fun i j ↦ by simp only [Matrix.mul_apply]; fun_prop
  have hlaw2 : HasLaw (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id)
      (matrixNormalMeasure (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V)
      (matrixNormalMeasure M U V) := by
    refine ⟨hmeasSub2.aemeasurable, ?_⟩
    have hfun : (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id) =
        fun Z ↦ P₂ * Z * (1 : Matrix κ κ ℝ) + 0 := by funext Z; simp [hP₂mul]
    rw [hfun, map_mul_mul_add_matrixNormalMeasure M hU hV P₂ 1 0, hP₂mul, hP₂cov]; simp
  have hlawR : HasLaw (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Rmat * Z)
      (matrixNormalMeasure (Rmat * M) U.gaussianCondCov V)
      (matrixNormalMeasure M U V) := by
    refine ⟨hmeasR.aemeasurable, ?_⟩
    have hfun : (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Rmat * Z) =
        fun Z ↦ Rmat * Z * (1 : Matrix κ κ ℝ) + 0 := by funext Z; simp
    rw [hfun, map_mul_mul_add_matrixNormalMeasure M hU hV Rmat 1 0, hRcov]; simp
  have hind : IndepFun (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id)
      (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Rmat * Z) (matrixNormalMeasure M U V) := by
    have h := indepFun_mul_matrixNormalMeasure M hU hV P₂ Rmat hcross
    have hfun : (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ P₂ * Z) =
        fun Z ↦ Z.submatrix Sum.inr id := funext hP₂mul
    rwa [hfun] at h
  have hkern_eq (X₂ : Matrix ι₂ κ ℝ) :
      matrixNormalCondKernel M U V X₂ =
        (matrixNormalMeasure (Rmat * M) U.gaussianCondCov V).map (fun R ↦ R + A * X₂) := by
    rw [matrixNormalCondKernel_apply]; symm
    have hfun : (fun R : Matrix ι₁ κ ℝ ↦ R + A * X₂) =
        fun R ↦ (1 : Matrix ι₁ ι₁ ℝ) * R * (1 : Matrix κ κ ℝ) + A * X₂ := by funext R; simp
    rw [hfun, map_mul_mul_add_matrixNormalMeasure (Rmat * M) hU.gaussianCondCov hV 1 1 (A * X₂)]
    congr 1
    · rw [Matrix.one_mul, Matrix.mul_one, hRmul, matrixNormalCondMean_def]
      simp only [A, Matrix.mul_sub]; abel
    · simp
    · simp
  have hmeasAdd (X₂ : Matrix ι₂ κ ℝ) : Measurable fun R : Matrix ι₁ κ ℝ ↦ R + A * X₂ :=
    Measurable.of_eval_matrix _ fun i j ↦ by simp only [Matrix.add_apply]; fun_prop
  have hmeasPairAdd :
      Measurable fun z : Matrix ι₂ κ ℝ × Matrix ι₁ κ ℝ ↦ (z.1, z.2 + A * z.1) :=
    measurable_fst.prodMk <| Measurable.of_eval_matrix _ fun i j ↦ by
      simp only [Matrix.add_apply, Matrix.mul_apply]; fun_prop
  have hcompProd :
      matrixNormalMeasure (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V ⊗ₘ
          matrixNormalCondKernel M U V =
        ((matrixNormalMeasure (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V).prod
            (matrixNormalMeasure (Rmat * M) U.gaussianCondCov V)).map
          (fun z : Matrix ι₂ κ ℝ × Matrix ι₁ κ ℝ ↦ (z.1, z.2 + A * z.1)) := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply hmeasPairAdd hs,
      Measure.prod_apply (hs.preimage hmeasPairAdd)]
    congr with X₂
    rw [hkern_eq X₂, Measure.map_apply (hmeasAdd X₂) (measurable_prodMk_left hs)]
    rfl
  have hjoint :
      (matrixNormalMeasure M U V).map
          (fun Z ↦ (Z.submatrix Sum.inr id, Z.submatrix Sum.inl id)) =
        matrixNormalMeasure (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V ⊗ₘ
          matrixNormalCondKernel M U V := by
    have hprod := hind.hasLaw_prod hlaw2 hlawR
    rw [hcompProd, ← hprod.map_eq, Measure.map_map hmeasPairAdd (hmeasSub2.prodMk hmeasR)]
    congr 1; funext Z; simp only [Function.comp_apply, hRmul, sub_add_cancel]
  have hX₂ := hlaw2.comp hX
  refine condDistrib_ae_eq_of_measure_eq_compProd
    (hmeasSub2.comp_aemeasurable hX.aemeasurable)
    (hmeasSub1.comp_aemeasurable hX.aemeasurable)
    (κ := matrixNormalCondKernel M U V) ?_
  rw [hX₂.map_eq, ← hjoint, ← hX.map_eq,
    AEMeasurable.map_map_of_aemeasurable (hmeasSub2.prodMk hmeasSub1).aemeasurable hX.aemeasurable]
  rfl

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

theorem fromRows_matrixNormalMeasure {Ω ι₁ ι₂ κ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]
    {X₁ : Ω → Matrix ι₁ κ ℝ} {X₂ : Ω → Matrix ι₂ κ ℝ}
    {M₁ : Matrix ι₁ κ ℝ} {M₂ : Matrix ι₂ κ ℝ}
    {U₁ : Matrix ι₁ ι₁ ℝ} {U₂ : Matrix ι₂ ι₂ ℝ} {V : Matrix κ κ ℝ}
    (hind : IndepFun X₁ X₂ P)
    (hX₁ : HasLaw X₁ (matrixNormalMeasure M₁ U₁ V) P)
    (hX₂ : HasLaw X₂ (matrixNormalMeasure M₂ U₂ V) P)
    (hU₁ : U₁.PosSemidef) (hU₂ : U₂.PosSemidef) (hV : V.PosSemidef) :
    HasLaw (fun ω ↦ Matrix.fromRows (X₁ ω) (X₂ ω))
      (matrixNormalMeasure (Matrix.fromRows M₁ M₂) (Matrix.fromBlocks U₁ 0 0 U₂) V) P := by
  let _ : IsProbabilityMeasure P := hX₁.isProbabilityMeasure
  let Ublk : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := Matrix.fromBlocks U₁ 0 0 U₂
  have hUblk : Ublk.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.fromBlocks hU₁.isHermitian (by simp) hU₂.isHermitian, fun x ↦ ?_⟩
    let x₁ : ι₁ → ℝ := fun i ↦ x (Sum.inl i)
    let x₂ : ι₂ → ℝ := fun i ↦ x (Sum.inr i)
    have hq : star x ⬝ᵥ (Ublk *ᵥ x) = star x₁ ⬝ᵥ (U₁ *ᵥ x₁) + star x₂ ⬝ᵥ (U₂ *ᵥ x₂) := by
      simp only [Ublk, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_add]
      rw [Finset.sum_add_distrib]; simp [x₁, x₂, add_comm]
    rw [hq]
    exact add_nonneg (hU₁.dotProduct_mulVec_nonneg x₁) (hU₂.dotProduct_mulVec_nonneg x₂)
  let P₁ : Matrix ι₁ (ι₁ ⊕ ι₂) ℝ := Matrix.fromCols 1 0
  let P₂ : Matrix ι₂ (ι₁ ⊕ ι₂) ℝ := Matrix.fromCols 0 1
  have hP₁mul (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) : P₁ * Z = Z.submatrix Sum.inl id := by
    ext i j; simp [P₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hP₂mul (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) : P₂ * Z = Z.submatrix Sum.inr id := by
    ext i j; simp [P₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hcross : P₁ * Ublk * P₂ᵀ = 0 := by
    simp [P₁, P₂, Ublk, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows]
  have hmeasSub1 : Measurable fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inl id :=
    Measurable.of_eval_matrix _ fun i j ↦ by fun_prop
  have hmeasSub2 : Measurable fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id :=
    Measurable.of_eval_matrix _ fun i j ↦ by fun_prop
  have hmeasFromRows :
      Measurable fun p : Matrix ι₁ κ ℝ × Matrix ι₂ κ ℝ ↦ Matrix.fromRows p.1 p.2 :=
    Measurable.of_eval_matrix _ fun i j ↦ by
      rcases i with i₁ | i₂
      · simp only [Matrix.fromRows_apply_inl]; fun_prop
      · simp only [Matrix.fromRows_apply_inr]; fun_prop
  let μ := matrixNormalMeasure (Matrix.fromRows M₁ M₂) Ublk V
  have hlaw1 : HasLaw (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inl id)
      (matrixNormalMeasure M₁ U₁ V) μ := by
    refine ⟨hmeasSub1.aemeasurable, ?_⟩
    have hfun : (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inl id) =
        fun Z ↦ P₁ * Z * (1 : Matrix κ κ ℝ) + 0 := by funext Z; simp [hP₁mul]
    have hcov : P₁ * Ublk * P₁ᵀ = U₁ := by
      simp [P₁, Ublk, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
        Matrix.fromCols_mul_fromRows]
    have hm : (Matrix.fromRows M₁ M₂).submatrix Sum.inl id = M₁ := by ext i j; rfl
    rw [hfun, map_mul_mul_add_matrixNormalMeasure _ hUblk hV P₁ 1 0, hP₁mul, hm, hcov]; simp
  have hlaw2 : HasLaw (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id)
      (matrixNormalMeasure M₂ U₂ V) μ := by
    refine ⟨hmeasSub2.aemeasurable, ?_⟩
    have hfun : (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id) =
        fun Z ↦ P₂ * Z * (1 : Matrix κ κ ℝ) + 0 := by funext Z; simp [hP₂mul]
    have hcov : P₂ * Ublk * P₂ᵀ = U₂ := by
      simp [P₂, Ublk, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
        Matrix.fromCols_mul_fromRows]
    have hm : (Matrix.fromRows M₁ M₂).submatrix Sum.inr id = M₂ := by ext i j; rfl
    rw [hfun, map_mul_mul_add_matrixNormalMeasure _ hUblk hV P₂ 1 0, hP₂mul, hm, hcov]; simp
  have hindμ : IndepFun (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inl id)
      (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id) μ := by
    have h := indepFun_mul_matrixNormalMeasure (Matrix.fromRows M₁ M₂) hUblk hV P₁ P₂ hcross
    have h1 : (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ P₁ * Z) = fun Z ↦ Z.submatrix Sum.inl id :=
      funext hP₁mul
    have h2 : (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ P₂ * Z) = fun Z ↦ Z.submatrix Sum.inr id :=
      funext hP₂mul
    rwa [h1, h2] at h
  have hprodμ := hindμ.hasLaw_prod hlaw1 hlaw2
  have hprodP := hind.hasLaw_prod hX₁ hX₂
  refine ⟨hmeasFromRows.comp_aemeasurable (hX₁.aemeasurable.prodMk hX₂.aemeasurable), ?_⟩
  change P.map ((fun p : Matrix ι₁ κ ℝ × Matrix ι₂ κ ℝ ↦ Matrix.fromRows p.1 p.2) ∘
      fun ω ↦ (X₁ ω, X₂ ω)) = μ
  rw [← AEMeasurable.map_map_of_aemeasurable hmeasFromRows.aemeasurable hprodP.aemeasurable,
    hprodP.map_eq, ← hprodμ.map_eq,
    Measure.map_map hmeasFromRows (hmeasSub1.prodMk hmeasSub2)]
  have hid : ((fun p : Matrix ι₁ κ ℝ × Matrix ι₂ κ ℝ ↦ Matrix.fromRows p.1 p.2) ∘
      fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ (Z.submatrix Sum.inl id, Z.submatrix Sum.inr id)) = id := by
    funext Z; ext (i | i) j <;> rfl
  rw [hid, Measure.map_id]

end ProbabilityTheory.HasLaw

end MatrixNormalConditionalHelpers

namespace Papers.arxiv_2410_09663

open MeasureTheory NeuralNetwork PaperLib.NeuralNetwork ProbabilityTheory Real TauCeti.Probability
open scoped Kronecker Matrix

/-! ### Virtual Auxiliary System and Compact State-Space Representation -/

section VirtualSystem

/-- Stack state `X_t : Matrix (Fin n) (Fin m) ℝ`, control `U_t : Matrix (Fin l) (Fin m) ℝ`, and
control increment `ΔU_t : Matrix (Fin l) (Fin m) ℝ` vertically into the augmented virtual state
`X̄_t = [[X_t; U_t]; ΔU_t] : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ`. -/
def packVirtualState {n l m : ℕ}
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ :=
  Matrix.fromRows (Matrix.fromRows Xt Ut) dUt

lemma packVirtualState_def {n l m : ℕ}
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    packVirtualState Xt Ut dUt = Matrix.fromRows (Matrix.fromRows Xt Ut) dUt := by rfl

/-- Extract the state block `X_t` from an augmented virtual state `X̄_t`. -/
def virtualStateOf {n l m : ℕ} (Xbar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  (Xbar.submatrix Sum.inl id).submatrix Sum.inl id

/-- Extract the control block `U_t` from an augmented virtual state `X̄_t`. -/
def virtualControlOf {n l m : ℕ} (Xbar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :
    Matrix (Fin l) (Fin m) ℝ :=
  (Xbar.submatrix Sum.inl id).submatrix Sum.inr id

/-- Extract the control-increment block `ΔU_t` from an augmented virtual state `X̄_t`. -/
def virtualIncrementOf {n l m : ℕ} (Xbar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :
    Matrix (Fin l) (Fin m) ℝ :=
  Xbar.submatrix Sum.inr id

@[simp, grind =]
theorem virtualStateOf_packVirtualState {n l m : ℕ}
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    virtualStateOf (packVirtualState Xt Ut dUt) = Xt := by
  ext i j; rfl

@[simp, grind =]
theorem virtualControlOf_packVirtualState {n l m : ℕ}
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    virtualControlOf (packVirtualState Xt Ut dUt) = Ut := by
  ext i j; rfl

@[simp, grind =]
theorem virtualIncrementOf_packVirtualState {n l m : ℕ}
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    virtualIncrementOf (packVirtualState Xt Ut dUt) = dUt := by
  ext i j; rfl

/-- Every augmented virtual state `X̄_t` reconstructs from its three extracted blocks. -/
theorem packVirtualState_eta {n l m : ℕ}
    (Xbar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :
    packVirtualState (virtualStateOf Xbar) (virtualControlOf Xbar) (virtualIncrementOf Xbar) =
      Xbar := by
  ext ((i | i) | i) j <;> rfl

/-- Stack reference state `X^{ref}` and reference control `U^{ref}` into the virtual observation
`Ȳ_t = [X^{ref}; U^{ref}] : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ`. -/
def packVirtualObs {n l m : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin l) (Fin m) ℝ :=
  Matrix.fromRows Xref Uref

lemma packVirtualObs_def {n l m : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ) :
    packVirtualObs Xref Uref = Matrix.fromRows Xref Uref := by rfl

/-- Pack process noise `W_t : Matrix (Fin l) (Fin m) ℝ` into `W̄_t = [[0; W_t]; W_t]`. -/
def packVirtualProcessNoise {n l m : ℕ} (Wt : Matrix (Fin l) (Fin m) ℝ) :
    Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ :=
  packVirtualState 0 Wt Wt

lemma packVirtualProcessNoise_def {n l m : ℕ} (Wt : Matrix (Fin l) (Fin m) ℝ) :
    packVirtualProcessNoise (n := n) Wt = packVirtualState 0 Wt Wt := by rfl

/-- Stack observation noises `V_{X,t}` and `V_{U,t}` into `V̄_t = [V_{X,t}; V_{U,t}]`. -/
def packVirtualObsNoise {n l m : ℕ}
    (VXt : Matrix (Fin n) (Fin m) ℝ) (VUt : Matrix (Fin l) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin l) (Fin m) ℝ :=
  Matrix.fromRows VXt VUt

lemma packVirtualObsNoise_def {n l m : ℕ}
    (VXt : Matrix (Fin n) (Fin m) ℝ) (VUt : Matrix (Fin l) (Fin m) ℝ) :
    packVirtualObsNoise VXt VUt = Matrix.fromRows VXt VUt := by rfl

/-- Virtual observation matrix `H = [I_{n + l}, 0]` projecting `[X_t; U_t; ΔU_t]` onto `[X_t; U_t]`.
-/
def virtualObsMatrix (n l : ℕ) :
    Matrix (Fin n ⊕ Fin l) ((Fin n ⊕ Fin l) ⊕ Fin l) ℝ :=
  Matrix.fromCols 1 0

lemma virtualObsMatrix_def (n l : ℕ) :
    virtualObsMatrix n l = Matrix.fromCols 1 0 := by rfl

/-- Nonlinear virtual state transition map `f_{CNN}(X̄_t) = [CNN_θ(X_t, U_t); U_t; 0]`. -/
def virtualDynamicsMap {n l m : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xbar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :
    Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ :=
  packVirtualState (Θ.eval (virtualStateOf Xbar) (virtualControlOf Xbar))
    (virtualControlOf Xbar) 0

lemma virtualDynamicsMap_def {n l m : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xbar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :
    virtualDynamicsMap Θ Xbar =
      packVirtualState (Θ.eval (virtualStateOf Xbar) (virtualControlOf Xbar))
        (virtualControlOf Xbar) 0 := by rfl

/-- Left-multiplying `packVirtualState Xt Ut dUt` by `virtualObsMatrix n l` extracts
`Matrix.fromRows Xt Ut`. -/
@[simp, grind =]
theorem virtualObsMatrix_mul_packVirtualState {n l m : ℕ}
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    virtualObsMatrix n l * packVirtualState Xt Ut dUt = Matrix.fromRows Xt Ut := by
  simp [virtualObsMatrix_def, packVirtualState_def, Matrix.fromCols_mul_fromRows]

/-- Adding `packVirtualObsNoise VXt VUt` to `H * X̄_t` yields `[X_t + V_{X,t}; U_t + V_{U,t}]`. -/
theorem virtualObsMatrix_mul_add_noise {n l m : ℕ}
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ)
    (VXt : Matrix (Fin n) (Fin m) ℝ) (VUt : Matrix (Fin l) (Fin m) ℝ) :
    virtualObsMatrix n l * packVirtualState Xt Ut dUt + packVirtualObsNoise VXt VUt =
      Matrix.fromRows (Xt + VXt) (Ut + VUt) := by
  rw [virtualObsMatrix_mul_packVirtualState, packVirtualObsNoise_def]
  ext (i | i) j <;> rfl

/-- Adding `packVirtualProcessNoise Wt` to `f_{CNN}(X̄_t)` yields
`[CNN_θ(X_t, U_t); U_t + W_t; W_t]`. -/
theorem virtualDynamicsMap_add_noise {n l m : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt Wt : Matrix (Fin l) (Fin m) ℝ) :
    virtualDynamicsMap Θ (packVirtualState Xt Ut dUt) + packVirtualProcessNoise Wt =
      packVirtualState (Θ.eval Xt Ut) (Ut + Wt) Wt := by
  simp only [virtualDynamicsMap_def, virtualStateOf_packVirtualState,
    virtualControlOf_packVirtualState, packVirtualProcessNoise_def]
  ext ((i | i) | i) j <;> simp [packVirtualState_def]

/-- **Exact equivalence between the componentwise virtual system and the compact state-space form**:
`(X_{t+1}, U_{t+1}, ΔU_{t+1}) = (CNN_θ(X_t, U_t), U_t + W_t, W_t)` and
`(X^{ref}, U^{ref}) = (X_t + V_{X,t}, U_t + V_{U,t})` hold if and only if
`X̄_{t+1} = f_{CNN}(X̄_t) + W̄_t` and `Ȳ_t = H X̄_t + V̄_t`. -/
theorem virtualSystemCompact_iff {n l m : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xt Xnext Xref : Matrix (Fin n) (Fin m) ℝ)
    (Ut Unext dUt dUnext Uref Wt VUt : Matrix (Fin l) (Fin m) ℝ)
    (VXt : Matrix (Fin n) (Fin m) ℝ) :
    (Xnext = Θ.eval Xt Ut ∧ Unext = Ut + Wt ∧ dUnext = Wt ∧
        Xref = Xt + VXt ∧ Uref = Ut + VUt) ↔
      (packVirtualState Xnext Unext dUnext =
          virtualDynamicsMap Θ (packVirtualState Xt Ut dUt) + packVirtualProcessNoise Wt ∧
        packVirtualObs Xref Uref =
          virtualObsMatrix n l * packVirtualState Xt Ut dUt + packVirtualObsNoise VXt VUt) := by
  rw [virtualDynamicsMap_add_noise, virtualObsMatrix_mul_add_noise, packVirtualObs_def]
  constructor
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨hdyn, hobs⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact congrArg virtualStateOf hdyn
    · exact congrArg virtualControlOf hdyn
    · exact congrArg virtualIncrementOf hdyn
    · ext i j
      exact congrFun (congrFun hobs (Sum.inl i)) j
    · ext i j
      exact congrFun (congrFun hobs (Sum.inr i)) j

/-- Adding a deterministic mean `M` to a zero-mean matrix-normal random matrix `V ~ MN(0; Σ, Ψ)`
produces a matrix-normal random matrix `M + V ~ MN(M; Σ, Ψ)` (formalizing
`X^{ref} | X_t ~ MN(X_t; Σ_{V_X}, Ψ_{V_X})` and `U^{ref} | U_t ~ MN(U_t; Σ_{V_U}, Ψ_{V_U})`). -/
theorem hasLaw_add_matrixNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r c : ℕ} {V : Ω → Matrix (Fin r) (Fin c) ℝ} (M : Matrix (Fin r) (Fin c) ℝ)
    {Sigma : Matrix (Fin r) (Fin r) ℝ} {Psi : Matrix (Fin c) (Fin c) ℝ}
    (hV : HasLaw V (matrixNormalMeasure 0 Sigma Psi) P)
    (hSigma : Sigma.PosSemidef) (hPsi : Psi.PosSemidef) :
    HasLaw (fun ω ↦ M + V ω) (matrixNormalMeasure M Sigma Psi) P := by
  let _ : IsProbabilityMeasure P := hV.isProbabilityMeasure
  have hmeas : Measurable (fun W : Matrix (Fin r) (Fin c) ℝ ↦ M + W) :=
    (continuous_const.add continuous_id).measurable
  refine ⟨hmeas.comp_aemeasurable hV.aemeasurable, ?_⟩
  change Measure.map ((fun W : Matrix (Fin r) (Fin c) ℝ ↦ M + W) ∘ V) P =
    matrixNormalMeasure M Sigma Psi
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hV.aemeasurable, hV.map_eq]
  have hfun : (fun W : Matrix (Fin r) (Fin c) ℝ ↦ M + W) =
      fun W ↦ (1 : Matrix (Fin r) (Fin r) ℝ) * W * (1 : Matrix (Fin c) (Fin c) ℝ) + M := by
    funext W; simp [add_comm]
  rw [hfun, map_mul_mul_add_matrixNormalMeasure 0 hSigma hPsi 1 1 M]
  simp

/-- When `V_{X,t} ~ MN(0; Σ_{V_X}, Ψ)` and `V_{U,t} ~ MN(0; Σ_{V_U}, Ψ)` are independent with
shared column covariance `Ψ`, the stacked observation noise `V̄_t = [V_{X,t}; V_{U,t}]` has joint
matrix-normal law `MN(0; diag(Σ_{V_X}, Σ_{V_U}), Ψ)`. -/
theorem hasLaw_packVirtualObsNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m : ℕ}
    {VX : Ω → Matrix (Fin n) (Fin m) ℝ} {VU : Ω → Matrix (Fin l) (Fin m) ℝ}
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} {SigmaU : Matrix (Fin l) (Fin l) ℝ}
    {Psi : Matrix (Fin m) (Fin m) ℝ}
    (hind : IndepFun VX VU P)
    (hVX : HasLaw VX (matrixNormalMeasure 0 SigmaX Psi) P)
    (hVU : HasLaw VU (matrixNormalMeasure 0 SigmaU Psi) P)
    (hSigmaX : SigmaX.PosSemidef) (hSigmaU : SigmaU.PosSemidef) (hPsi : Psi.PosSemidef) :
    HasLaw (fun ω ↦ packVirtualObsNoise (VX ω) (VU ω))
      (matrixNormalMeasure 0 (Matrix.fromBlocks SigmaX 0 0 SigmaU) Psi) P := by
  have hrow :=
    ProbabilityTheory.HasLaw.fromRows_matrixNormalMeasure hind hVX hVU hSigmaX hSigmaU hPsi
  have h0 : Matrix.fromRows (0 : Matrix (Fin n) (Fin m) ℝ) (0 : Matrix (Fin l) (Fin m) ℝ) = 0 := by
    ext (i | i) j <;> rfl
  simpa only [packVirtualObsNoise_def, h0] using hrow

private lemma posDef_fromBlocks_zero {n l : ℕ}
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} {SigmaU : Matrix (Fin l) (Fin l) ℝ}
    (hSigmaX : SigmaX.PosDef) (hSigmaU : SigmaU.PosDef) :
    (Matrix.fromBlocks SigmaX 0 0 SigmaU).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.fromBlocks hSigmaX.isHermitian (by simp) hSigmaU.isHermitian, ?_⟩
  intro x hx
  let x₁ : Fin n → ℝ := fun i ↦ x (Sum.inl i)
  let x₂ : Fin l → ℝ := fun i ↦ x (Sum.inr i)
  have hquad :
      star x ⬝ᵥ ((Matrix.fromBlocks SigmaX 0 0 SigmaU) *ᵥ x) =
        star x₁ ⬝ᵥ (SigmaX *ᵥ x₁) + star x₂ ⬝ᵥ (SigmaU *ᵥ x₂) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_add]
    rw [Finset.sum_add_distrib]
    simp [x₁, x₂, add_comm]
  rw [hquad]
  by_cases hx₁ : x₁ = 0
  · have hx₂ : x₂ ≠ 0 := by
      intro h2
      apply hx
      ext (i | i)
      · exact congrFun hx₁ i
      · exact congrFun h2 i
    have h1 : 0 ≤ star x₁ ⬝ᵥ (SigmaX *ᵥ x₁) := hSigmaX.posSemidef.dotProduct_mulVec_nonneg x₁
    have h2 : 0 < star x₂ ⬝ᵥ (SigmaU *ᵥ x₂) := hSigmaU.dotProduct_mulVec_pos hx₂
    linarith
  · have h1 : 0 < star x₁ ⬝ᵥ (SigmaX *ᵥ x₁) := hSigmaX.dotProduct_mulVec_pos hx₁
    have h2 : 0 ≤ star x₂ ⬝ᵥ (SigmaU *ᵥ x₂) := hSigmaU.posSemidef.dotProduct_mulVec_nonneg x₂
    linarith

/-- Under block-diagonal observation covariance `diag(Σ_{V_X}, Σ_{V_U})`, the conditional virtual
observation density `p(Ȳ_t | X̄_t)` factors pointwise as `p(X^{ref} | X_t) * p(U^{ref} | U_t)`. -/
theorem matrixNormalPDFReal_packVirtualObsNoise_eq_mul {n l m : ℕ}
    (Xt Xref : Matrix (Fin n) (Fin m) ℝ) (Ut Uref : Matrix (Fin l) (Fin m) ℝ)
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} {SigmaU : Matrix (Fin l) (Fin l) ℝ}
    {Psi : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaX : SigmaX.PosDef) (hSigmaU : SigmaU.PosDef) (hPsi : Psi.PosDef) :
    matrixNormalPDFReal (Matrix.fromRows Xt Ut) (Matrix.fromBlocks SigmaX 0 0 SigmaU) Psi
        (packVirtualObs Xref Uref) =
      matrixNormalPDFReal Xt SigmaX Psi Xref * matrixNormalPDFReal Ut SigmaU Psi Uref := by
  have hblk : (Matrix.fromBlocks SigmaX 0 0 SigmaU).PosDef :=
    posDef_fromBlocks_zero hSigmaX hSigmaU
  rw [packVirtualObs_def,
    matrixNormalPDFReal_fromRows_eq_mul (Matrix.fromRows Xt Ut) hblk hPsi Xref Uref]
  have hsub_inl : (Matrix.fromRows Xt Ut).submatrix Sum.inl id = Xt := by ext i j; rfl
  have hsub_inr : (Matrix.fromRows Xt Ut).submatrix Sum.inr id = Ut := by ext i j; rfl
  have hU_inr : (Matrix.fromBlocks SigmaX 0 0 SigmaU).submatrix Sum.inr Sum.inr = SigmaU := by
    ext i j; rfl
  have hcond_mean : matrixNormalCondMean (Matrix.fromRows Xt Ut)
      (Matrix.fromBlocks SigmaX 0 0 SigmaU) Uref = Xt := by
    rw [matrixNormalCondMean_def, hsub_inl]
    have h12 : (Matrix.fromBlocks SigmaX 0 0 SigmaU).submatrix Sum.inl Sum.inr = 0 := by
      ext i j; rfl
    simp [h12]
  have hcond_cov : (Matrix.fromBlocks SigmaX 0 0 SigmaU).gaussianCondCov = SigmaX := by
    rw [Matrix.gaussianCondCov_def]
    have h11 : (Matrix.fromBlocks SigmaX 0 0 SigmaU).submatrix Sum.inl Sum.inl = SigmaX := by
      ext i j; rfl
    have h12 : (Matrix.fromBlocks SigmaX 0 0 SigmaU).submatrix Sum.inl Sum.inr = 0 := by
      ext i j; rfl
    simp [h11, h12]
  rw [hsub_inr, hU_inr, hcond_mean, hcond_cov, mul_comm]

end VirtualSystem

/-! ### MAP Estimation Objective and Control–Inference Equivalence (Theorem 1) -/

section ControlInferenceEquivalence

/-- Active-increment trajectory log-posterior objective (Eq. (6) and first log-likelihood display in
Section IV-A): sums `log p(X^{ref} | X_t) + log p(U^{ref} | U_t)` over `t = 0, …, H` and
`log p(ΔU_{s+1})` over active horizon steps `s = 0, …, H - 1`. -/
noncomputable def virtualActiveLogPosterior {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  (∑ t : Fin (H + 1),
    (Real.log (matrixNormalPDFReal (X t) SigmaVX PsiVX Xref) +
      Real.log (matrixNormalPDFReal (U t) SigmaVU PsiVU Uref))) +
    ∑ s : Fin H, Real.log (matrixNormalPDFReal 0 SigmaW PsiW (dU s.succ))

lemma virtualActiveLogPosterior_def {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :
    virtualActiveLogPosterior Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW X U dU =
      (∑ t : Fin (H + 1),
        (Real.log (matrixNormalPDFReal (X t) SigmaVX PsiVX Xref) +
          Real.log (matrixNormalPDFReal (U t) SigmaVU PsiVU Uref))) +
        ∑ s : Fin H, Real.log (matrixNormalPDFReal 0 SigmaW PsiW (dU s.succ)) := by rfl

/-- Full-horizon trajectory log-posterior objective summing `log p(X^{ref} | X_t)`,
`log p(U^{ref} | U_t)`, and `log p(ΔU_t)` over all `t : Fin (H + 1)`. -/
noncomputable def virtualFullLogPosterior {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  ∑ t : Fin (H + 1),
    (Real.log (matrixNormalPDFReal (X t) SigmaVX PsiVX Xref) +
      Real.log (matrixNormalPDFReal (U t) SigmaVU PsiVU Uref) +
      Real.log (matrixNormalPDFReal 0 SigmaW PsiW (dU t)))

lemma virtualFullLogPosterior_def {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :
    virtualFullLogPosterior Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW X U dU =
      ∑ t : Fin (H + 1),
        (Real.log (matrixNormalPDFReal (X t) SigmaVX PsiVX Xref) +
          Real.log (matrixNormalPDFReal (U t) SigmaVU PsiVU Uref) +
          Real.log (matrixNormalPDFReal 0 SigmaW PsiW (dU t))) := by rfl

/-- Active-increment MAP rollout objective evaluated on `w : Fin H → Matrix (Fin l) (Fin m) ℝ`. -/
noncomputable def virtualActiveRolloutLogPosterior {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  virtualActiveLogPosterior Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
    (rolloutState Θ X₀ U₀ w) (rolloutControl U₀ w) (rolloutIncrement dU₀ w)

lemma virtualActiveRolloutLogPosterior_def {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    virtualActiveRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
        X₀ U₀ dU₀ w =
      virtualActiveLogPosterior Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
        (rolloutState Θ X₀ U₀ w) (rolloutControl U₀ w) (rolloutIncrement dU₀ w) := by rfl

/-- Full-horizon MAP rollout objective evaluated on `w : Fin H → Matrix (Fin l) (Fin m) ℝ`. -/
noncomputable def virtualFullRolloutLogPosterior {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  virtualFullLogPosterior Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
    (rolloutState Θ X₀ U₀ w) (rolloutControl U₀ w) (rolloutIncrement dU₀ w)

lemma virtualFullRolloutLogPosterior_def {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    virtualFullRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW X₀ U₀ dU₀ w =
      virtualFullLogPosterior Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
        (rolloutState Θ X₀ U₀ w) (rolloutControl U₀ w) (rolloutIncrement dU₀ w) := by rfl

private lemma trace_transpose_mul_inv_mul_eq_vec_transpose {p m : ℕ}
    (W : Matrix (Fin p) (Fin p) ℝ) (E : Matrix (Fin p) (Fin m) ℝ) :
    (Eᵀ * W⁻¹ * E).trace =
      Eᵀ.vec ⬝ᵥ ((W ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ Eᵀ.vec) := by
  rw [Matrix.inv_kronecker, inv_one, Matrix.kronecker_mulVec_vec, Matrix.vec_dotProduct_vec,
    Matrix.trace_mul_comm Eᵀᵀ]
  simp only [Matrix.transpose_transpose, Matrix.one_mul, Matrix.mul_assoc]
  rw [← Matrix.trace_transpose (Eᵀ * (W⁻¹ * E))]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- **Kronecker covariance matching identity**: under column-stacking vectorization (`Matrix.vec`),
for positive-definite column covariance `Ψ` and matrices `Σ, W`, whenever
`Ψ ⊗ₖ Σ = I_m ⊗ₖ W`, the matrix-normal Mahalanobis trace `tr(Σ⁻¹ E Ψ⁻¹ Eᵀ)` equals the MPC
quadratic trace `tr(Eᵀ W⁻¹ E)` for every `E` (whereas row-stacking `Eᵀ.vec` uses `Σ ⊗ₖ Ψ = W ⊗ₖ I_m`
below). -/
theorem trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_eq {p m : ℕ}
    {Sigma W : Matrix (Fin p) (Fin p) ℝ} {Psi : Matrix (Fin m) (Fin m) ℝ}
    (hPsi : Psi.PosDef)
    (hkron : Psi ⊗ₖ Sigma = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ W)
    (E : Matrix (Fin p) (Fin m) ℝ) :
    (Sigma⁻¹ * E * Psi⁻¹ * Eᵀ).trace = (Eᵀ * W⁻¹ * E).trace := by
  have h1 := trace_inv_mul_sub_mul_inv_mul_transpose_eq_vec (U := Sigma) 0 E hPsi
  simp only [sub_zero] at h1
  have h2 : E.vec ⬝ᵥ (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ W)⁻¹ *ᵥ E.vec) =
      (Eᵀ * W⁻¹ * E).trace := by
    rw [Matrix.inv_kronecker, inv_one, Matrix.kronecker_mulVec_vec, Matrix.vec_dotProduct_vec,
      Matrix.transpose_one, Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, hkron, h2]

/-- Companion Kronecker covariance matching identity in the swapped Kronecker factor order
`Σ ⊗ₖ Ψ = W ⊗ₖ I_m` under positive-definite `Σ`. -/
theorem trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_symm_eq {p m : ℕ}
    {Sigma W : Matrix (Fin p) (Fin p) ℝ} {Psi : Matrix (Fin m) (Fin m) ℝ}
    (hSigma : Sigma.PosDef)
    (hkron : Sigma ⊗ₖ Psi = W ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))
    (E : Matrix (Fin p) (Fin m) ℝ) :
    (Sigma⁻¹ * E * Psi⁻¹ * Eᵀ).trace = (Eᵀ * W⁻¹ * E).trace := by
  have h1 := trace_inv_mul_sub_mul_inv_mul_transpose_eq_vec_transpose (V := Psi) 0 E hSigma
  simp only [sub_zero] at h1
  rw [h1, hkron, ← trace_transpose_mul_inv_mul_eq_vec_transpose]

private lemma log_matrixNormalPDFReal_fin_sub_eq {p m : ℕ}
    (M X : Matrix (Fin p) (Fin m) ℝ)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} {Psi : Matrix (Fin m) (Fin m) ℝ}
    (hSigma : Sigma.PosDef) (hPsi : Psi.PosDef) :
    Real.log (matrixNormalPDFReal M Sigma Psi X) =
      Real.log (matrixNormalPDFReal 0 Sigma Psi 0) -
        (Sigma⁻¹ * (X - M) * Psi⁻¹ * (X - M)ᵀ).trace / 2 := by
  rw [log_matrixNormalPDFReal_of_posDef M X hSigma hPsi,
    log_matrixNormalPDFReal_of_posDef 0 0 hSigma hPsi]
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, zero_div, sub_zero]

private lemma trace_sub_symm {p m : ℕ}
    (W : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin p) (Fin m) ℝ) :
    ((B - A)ᵀ * W * (B - A)).trace = ((A - B)ᵀ * W * (A - B)).trace := by
  have h : B - A = -(A - B) := (neg_sub A B).symm
  rw [h, Matrix.transpose_neg]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- **Exact affine relation between `virtualActiveRolloutLogPosterior` and
`mpcActiveRolloutCost`** (Theorem 1, active-increment formulation): under positive-definite
covariances and Kronecker covariance matching, the MAP log-posterior equals
`-(1 / 2) * mpcActiveRolloutCost` plus an explicit `w`-independent normalizing constant. -/
theorem virtualActiveRolloutLogPosterior_eq_neg_half_add_const {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hkronX : PsiVX ⊗ₖ SigmaVX = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R)
    (hkronU : PsiVU ⊗ₖ SigmaVU = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QU)
    (hkronW : PsiW ⊗ₖ SigmaW = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QdU)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    virtualActiveRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
        X₀ U₀ dU₀ w =
      -(1 / 2 : ℝ) * mpcActiveRolloutCost Θ Xref Uref R QU QdU X₀ U₀ w +
        (((H + 1 : ℕ) : ℝ) *
            (Real.log (matrixNormalPDFReal 0 SigmaVX PsiVX 0) +
              Real.log (matrixNormalPDFReal 0 SigmaVU PsiVU 0)) +
          (H : ℝ) * Real.log (matrixNormalPDFReal 0 SigmaW PsiW 0)) := by
  simp only [virtualActiveRolloutLogPosterior_def, virtualActiveLogPosterior_def,
    mpcActiveRolloutCost_def, rolloutIncrement_succ]
  have hX (t : Fin (H + 1)) :
      Real.log (matrixNormalPDFReal (rolloutState Θ X₀ U₀ w t) SigmaVX PsiVX Xref) =
        Real.log (matrixNormalPDFReal 0 SigmaVX PsiVX 0) -
          ((rolloutState Θ X₀ U₀ w t - Xref)ᵀ * R⁻¹ *
            (rolloutState Θ X₀ U₀ w t - Xref)).trace / 2 := by
    rw [log_matrixNormalPDFReal_fin_sub_eq _ _ hSigmaVX hPsiVX,
      trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_eq hPsiVX hkronX,
      trace_sub_symm]
  have hU (t : Fin (H + 1)) :
      Real.log (matrixNormalPDFReal (rolloutControl U₀ w t) SigmaVU PsiVU Uref) =
        Real.log (matrixNormalPDFReal 0 SigmaVU PsiVU 0) -
          ((rolloutControl U₀ w t - Uref)ᵀ * QU⁻¹ *
            (rolloutControl U₀ w t - Uref)).trace / 2 := by
    rw [log_matrixNormalPDFReal_fin_sub_eq _ _ hSigmaVU hPsiVU,
      trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_eq hPsiVU hkronU,
      trace_sub_symm]
  have hW (s : Fin H) :
      Real.log (matrixNormalPDFReal 0 SigmaW PsiW (w s)) =
        Real.log (matrixNormalPDFReal 0 SigmaW PsiW 0) - ((w s)ᵀ * QdU⁻¹ * w s).trace / 2 := by
    rw [log_matrixNormalPDFReal_fin_sub_eq _ _ hSigmaW hPsiW,
      trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_eq hPsiW hkronW]
    simp only [sub_zero]
  simp_rw [hX, hU, hW, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  ring

/-- **Exact affine relation between `virtualFullRolloutLogPosterior` and `mpcRolloutCost`**
(Theorem 1, full-horizon formulation): `virtualFullRolloutLogPosterior` equals
`-(1 / 2) * mpcRolloutCost` plus an explicit `w`-independent normalizing constant. -/
theorem virtualFullRolloutLogPosterior_eq_neg_half_add_const {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hkronX : PsiVX ⊗ₖ SigmaVX = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R)
    (hkronU : PsiVU ⊗ₖ SigmaVU = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QU)
    (hkronW : PsiW ⊗ₖ SigmaW = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QdU)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    virtualFullRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
        X₀ U₀ dU₀ w =
      -(1 / 2 : ℝ) * mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀ w +
        (((H + 1 : ℕ) : ℝ) *
          (Real.log (matrixNormalPDFReal 0 SigmaVX PsiVX 0) +
            Real.log (matrixNormalPDFReal 0 SigmaVU PsiVU 0) +
            Real.log (matrixNormalPDFReal 0 SigmaW PsiW 0))) := by
  have hact := virtualActiveRolloutLogPosterior_eq_neg_half_add_const Θ Xref Uref
    hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hkronX hkronU hkronW X₀ U₀ dU₀ w
  have hfull_eq :
      virtualFullRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
          X₀ U₀ dU₀ w =
        virtualActiveRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
          X₀ U₀ dU₀ w + Real.log (matrixNormalPDFReal 0 SigmaW PsiW dU₀) := by
    simp only [virtualFullRolloutLogPosterior_def, virtualFullLogPosterior_def,
      virtualActiveRolloutLogPosterior_def, virtualActiveLogPosterior_def, Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ
      (fun t : Fin (H + 1) ↦
        Real.log (matrixNormalPDFReal 0 SigmaW PsiW (rolloutIncrement dU₀ w t))),
      rolloutIncrement_zero]
    simp only [rolloutIncrement_succ]
    ring
  rw [hfull_eq, hact, mpcRolloutCost_eq_active_add_const,
    log_matrixNormalPDFReal_fin_sub_eq 0 dU₀ hSigmaW hPsiW,
    trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_eq hPsiW hkronW]
  simp only [sub_zero, Nat.cast_add, Nat.cast_one]
  ring

/-- **Theorem 1 (`\label{control-inference-equivalence}`, active-increment formulation)**:
under mutually independent matrix-normal noises with matching Kronecker covariances, maximizing
`virtualActiveRolloutLogPosterior` over any decision set `S` is equivalent to minimizing
`mpcActiveRolloutCost` over `S`. -/
theorem control_inference_equivalence_active {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hkronX : PsiVX ⊗ₖ SigmaVX = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R)
    (hkronU : PsiVU ⊗ₖ SigmaVU = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QU)
    (hkronW : PsiW ⊗ₖ SigmaW = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QdU)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {S : Set (Fin H → Matrix (Fin l) (Fin m) ℝ)} {wStar : Fin H → Matrix (Fin l) (Fin m) ℝ} :
    IsMaxOn (virtualActiveRolloutLogPosterior Θ Xref Uref
        SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW X₀ U₀ dU₀) S wStar ↔
      IsMinOn (mpcActiveRolloutCost Θ Xref Uref R QU QdU X₀ U₀) S wStar := by
  simp only [IsMaxOn, IsMaxFilter, IsMinOn, IsMinFilter, Filter.eventually_principal,
    virtualActiveRolloutLogPosterior_eq_neg_half_add_const Θ Xref Uref
      hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hkronX hkronU hkronW]
  refine forall₂_congr fun w _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- **Theorem 1 (`\label{control-inference-equivalence}`, full-horizon rollout formulation)**:
maximizing `virtualFullRolloutLogPosterior` over any decision set `S` is equivalent to minimizing
`mpcRolloutCost` over `S`. -/
theorem control_inference_equivalence {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hkronX : PsiVX ⊗ₖ SigmaVX = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R)
    (hkronU : PsiVU ⊗ₖ SigmaVU = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QU)
    (hkronW : PsiW ⊗ₖ SigmaW = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QdU)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {S : Set (Fin H → Matrix (Fin l) (Fin m) ℝ)} {wStar : Fin H → Matrix (Fin l) (Fin m) ℝ} :
    IsMaxOn (virtualFullRolloutLogPosterior Θ Xref Uref
        SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW X₀ U₀ dU₀) S wStar ↔
      IsMinOn (mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀) S wStar := by
  simp only [IsMaxOn, IsMaxFilter, IsMinOn, IsMinFilter, Filter.eventually_principal,
    virtualFullRolloutLogPosterior_eq_neg_half_add_const Θ Xref Uref
      hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hkronX hkronU hkronW]
  refine forall₂_congr fun w _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- **Trajectory-space equivalence for Theorem 1**: over any set `S` of feasible CNN MPC
trajectories (`IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀`), maximizing `virtualFullLogPosterior` is
strictly equivalent to minimizing `mpcHorizonCost`. -/
theorem control_inference_equivalence_trajectory {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hkronX : PsiVX ⊗ₖ SigmaVX = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R)
    (hkronU : PsiVU ⊗ₖ SigmaVU = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QU)
    (hkronW : PsiW ⊗ₖ SigmaW = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QdU)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {S : Set ((Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ))}
    (hS : ∀ traj ∈ S, IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀ traj.1 traj.2.1 traj.2.2)
    {trajStar : (Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ)}
    (hStar : IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀ trajStar.1 trajStar.2.1 trajStar.2.2) :
    IsMaxOn (fun traj ↦
        virtualFullLogPosterior Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
          traj.1 traj.2.1 traj.2.2) S trajStar ↔
      IsMinOn (fun traj ↦ mpcHorizonCost Xref Uref R QU QdU traj.1 traj.2.1 traj.2.2)
        S trajStar := by
  rcases hStar.eq_rollout with ⟨hXStar, hUStar, hdUStar⟩
  simp only [IsMaxOn, IsMaxFilter, IsMinOn, IsMinFilter, Filter.eventually_principal]
  refine forall₂_congr fun traj htraj ↦ ?_
  rcases (hS traj htraj).eq_rollout with ⟨hX, hU, hdU⟩
  have h1 := virtualFullRolloutLogPosterior_eq_neg_half_add_const Θ Xref Uref
    hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hkronX hkronU hkronW X₀ U₀ dU₀
    (fun s ↦ traj.2.2 s.succ)
  have h2 := virtualFullRolloutLogPosterior_eq_neg_half_add_const Θ Xref Uref
    hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hkronX hkronU hkronW X₀ U₀ dU₀
    (fun s ↦ trajStar.2.2 s.succ)
  simp only [virtualFullRolloutLogPosterior_def, mpcRolloutCost_def] at h1 h2
  rw [← hX, ← hU, ← hdU] at h1
  rw [← hXStar, ← hUStar, ← hdUStar] at h2
  rw [h1, h2]
  constructor <;> intro h <;> linarith

/-- **Special-case corollary of Theorem 1 (Section IV-A remark)**: setting the row covariances to
`Σ_{V_X} = R`, `Σ_{V_U} = Q_U`, `Σ_W = Q_{ΔU}` and the column covariances to `Ψ_{V_X} = I_m`,
`Ψ_{V_U} = I_m`, `Ψ_W = I_m` immediately matches the MPC weighting matrices and yields exact
equivalence between MAP inference and CNN MPC. -/
theorem control_inference_equivalence_special_case {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    (hR : R.PosDef) (hQU : QU.PosDef) (hQdU : QdU.PosDef)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {S : Set (Fin H → Matrix (Fin l) (Fin m) ℝ)} {wStar : Fin H → Matrix (Fin l) (Fin m) ℝ} :
    IsMaxOn (virtualFullRolloutLogPosterior Θ Xref Uref
        R (1 : Matrix (Fin m) (Fin m) ℝ)
        QU (1 : Matrix (Fin m) (Fin m) ℝ)
        QdU (1 : Matrix (Fin m) (Fin m) ℝ) X₀ U₀ dU₀) S wStar ↔
      IsMinOn (mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀) S wStar := by
  exact control_inference_equivalence Θ Xref Uref hR Matrix.PosDef.one hQU Matrix.PosDef.one
    hQdU Matrix.PosDef.one rfl rfl rfl X₀ U₀ dU₀

private def passSecondBlockLayer2 : StridedConv2DLayer 2 1 2 2 1 1 0 0 1 1 2 2 where
  weight _ c := Matrix.of fun _ _ ↦ if c.1 = 1 then 1 else 0
  bias := 0

private def passSecondBlockConvNet2 : SpatiotemporalConvNet 2 2 2 :=
  SpatiotemporalConvNet.ofChannelNet (C_x := 1) (C_u := 1) (H_g := 2)
    (Conv2DNet.mk (Conv2DChain.single passSecondBlockLayer2)) id

private lemma eval_passSecondBlockConvNet2 (X U : Matrix (Fin 2) (Fin 2) ℝ) :
    passSecondBlockConvNet2.eval X U = U := by
  rw [passSecondBlockConvNet2, SpatiotemporalConvNet.eval_ofChannelNet,
    Conv2DNet.evalMatrixPair_def]
  ext i j
  rw [feature2DMatrixEquiv_apply, Conv2DNet.realize_mk, Conv2DChain.realize_single,
    StridedConv2DLayer.eval_apply]
  simp only [passSecondBlockLayer2, Pi.zero_apply, add_zero, Matrix.of_apply, Nat.cast_one,
    one_mul, Fin.sum_univ_one]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_ne_one, ↓reduceIte, zero_mul, Fin.val_one, one_mul, zero_add]
  have hi : finProdFinEquiv.symm i = (0, i.cast (by decide)) := by
    fin_cases i <;> rfl
  simp only [concatChannels2D_def, hi, Fin.addCases]
  fin_cases i <;> fin_cases j <;>
    simp only [Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ,
      lt_self_iff_false, ↓reduceDIte, Nat.reduceMul, Fin.cast_eq_self, Fin.reduceSubNat,
      Fin.zero_eta, Nat.zero_mod, CharP.cast_eq_zero, add_zero, sub_self, Nat.cast_one,
      sub_zero, Fin.mk_one] <;>
    (rw [intZeroPad2D_of_inBounds _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      feature2DMatrixEquiv_symm_apply]; rfl)

/-- **Counterexample to the literal trace condition in Theorem 1
(`\label{control-inference-equivalence}`, `ArXiv_OIC_CNN.tex:294, 318–325`)**: even for square
`n = m = 2` with positive-definite matrices satisfying `Σ ⊗ₖ Ψ = I_2 ⊗ₖ R` and `Σ = I_2, Ψ = R`,
the Mahalanobis trace `tr(Σ⁻¹ E Ψ⁻¹ Eᵀ)` strictly differs from the MPC quadratic trace
`tr(Eᵀ R⁻¹ E)` (`1 ≠ 1 / 2`). -/
theorem literalKroneckerCondition_trace_counterexample :
    ∃ (R Sigma Psi E : Matrix (Fin 2) (Fin 2) ℝ),
      R.PosDef ∧ Sigma.PosDef ∧ Psi.PosDef ∧
        Sigma ⊗ₖ Psi = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ R ∧
        Psi = R ∧ Sigma = 1 ∧
        (Sigma⁻¹ * E * Psi⁻¹ * Eᵀ).trace ≠ (Eᵀ * R⁻¹ * E).trace := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let Sigma : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Psi : Matrix (Fin 2) (Fin 2) ℝ := R
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  have hR : R.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hInv : R⁻¹ = Matrix.diagonal ![(2 : ℝ)⁻¹, 1] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [R])
  refine ⟨R, Sigma, Psi, E, hR, Matrix.PosDef.one, hR, ?_, rfl, rfl, ?_⟩
  · simp [Sigma, Psi]
  · simp only [Sigma, Psi, inv_one, Matrix.one_mul, hInv, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, E]
    norm_num

/-- **Counterexample to literal Theorem 1 (`\label{control-inference-equivalence}`,
`ArXiv_OIC_CNN.tex:294, 325`)**: for `n = l = m = 2` on a concrete steady-state
`SpatiotemporalConvNet`, positive-definite weights and noise covariances satisfying the literal
Kronecker conditions `Σ ⊗ₖ Ψ = I ⊗ₖ W` and special-case remark `Ψ_{V_X} = R, Σ = I`, the unique
MPC global minimizer `wStar` fails to maximize `virtualFullRolloutLogPosterior`. -/
theorem literalTheorem1_control_inference_equivalence_counterexample :
    ∃ (Θ : SpatiotemporalConvNet 2 2 2)
      (Xref : Matrix (Fin 2) (Fin 2) ℝ) (Uref : Matrix (Fin 2) (Fin 2) ℝ)
      (R : Matrix (Fin 2) (Fin 2) ℝ) (QU QdU : Matrix (Fin 2) (Fin 2) ℝ)
      (SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW : Matrix (Fin 2) (Fin 2) ℝ)
      (X₀ : Matrix (Fin 2) (Fin 2) ℝ) (U₀ dU₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (wStar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      Θ.IsSteadyState Xref Uref ∧
        R.PosDef ∧ QU.PosDef ∧ QdU.PosDef ∧
        SigmaVX.PosDef ∧ PsiVX.PosDef ∧
        SigmaVU.PosDef ∧ PsiVU.PosDef ∧
        SigmaW.PosDef ∧ PsiW.PosDef ∧
        SigmaVX ⊗ₖ PsiVX = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ R ∧
        SigmaVU ⊗ₖ PsiVU = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ QU ∧
        SigmaW ⊗ₖ PsiW = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ QdU ∧
        PsiVX = R ∧ PsiVU = QU ∧ PsiW = QdU ∧
        SigmaVX = 1 ∧ SigmaVU = 1 ∧ SigmaW = 1 ∧
        IsMinOn (mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀) Set.univ wStar ∧
        ¬ IsMaxOn (virtualFullRolloutLogPosterior Θ Xref Uref
            SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW X₀ U₀ dU₀) Set.univ wStar := by
  let ref : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let wMPC : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![!![0, 0; (2 / 3 : ℝ), 0], !![0, 0; (1 / 6 : ℝ), 0]]
  let wMAP : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![!![0, 0; (5 / 7 : ℝ), 0], !![0, 0; (1 / 7 : ℝ), 0]]
  have hR : R.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hRinv : R⁻¹ = Matrix.diagonal ![1, (2 : ℝ)⁻¹] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [R])
  have hss : passSecondBlockConvNet2.IsSteadyState ref ref := by
    rw [SpatiotemporalConvNet.isSteadyState_iff, eval_passSecondBlockConvNet2]
  have hU (w : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
      rolloutControl (0 : Matrix (Fin 2) (Fin 2) ℝ) w 0 = 0 ∧
        rolloutControl (0 : Matrix (Fin 2) (Fin 2) ℝ) w 1 = w 0 ∧
        rolloutControl (0 : Matrix (Fin 2) (Fin 2) ℝ) w 2 = w 0 + w 1 := by
    have h1 : rolloutControl (0 : Matrix (Fin 2) (Fin 2) ℝ) w 1 = w 0 := by
      rw [show (1 : Fin 3) = Fin.succ 0 from rfl, rolloutControl_succ, Fin.castSucc_zero,
        rolloutControl_zero, zero_add]
    refine ⟨rolloutControl_zero _ _, h1, ?_⟩
    rw [show (2 : Fin 3) = Fin.succ 1 from rfl, rolloutControl_succ,
      show (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 from rfl, h1]
  have hX (w : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
      rolloutState passSecondBlockConvNet2 0 0 w 0 = 0 ∧
        rolloutState passSecondBlockConvNet2 0 0 w 1 = 0 ∧
        rolloutState passSecondBlockConvNet2 0 0 w 2 = w 0 := by
    have h1 : rolloutState passSecondBlockConvNet2 0 0 w 1 = 0 := by
      rw [show (1 : Fin 3) = Fin.succ 0 from rfl, rolloutState_succ, Fin.castSucc_zero,
        rolloutState_zero, rolloutControl_zero, eval_passSecondBlockConvNet2]
    refine ⟨rolloutState_zero _ _ _ _, h1, ?_⟩
    rw [show (2 : Fin 3) = Fin.succ 1 from rfl, rolloutState_succ,
      show (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 from rfl, h1, (hU w).2.1,
      eval_passSecondBlockConvNet2]
  have hdU (w : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
      rolloutIncrement (0 : Matrix (Fin 2) (Fin 2) ℝ) w 0 = 0 ∧
        rolloutIncrement (0 : Matrix (Fin 2) (Fin 2) ℝ) w 1 = w 0 ∧
        rolloutIncrement (0 : Matrix (Fin 2) (Fin 2) ℝ) w 2 = w 1 :=
    ⟨rolloutIncrement_zero _ _, rolloutIncrement_succ _ _ 0, rolloutIncrement_succ _ _ 1⟩
  have hcost (w : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
      mpcRolloutCost passSecondBlockConvNet2 ref ref R 1 1 0 0 0 w =
        2 * (w 0 0 0) ^ 2 + 2 * (w 0 0 1) ^ 2 + (w 0 1 1) ^ 2 / 2 + (w 0 1 1) ^ 2 +
        ((w 0 0 0 + w 1 0 0) ^ 2 + (w 0 0 1 + w 1 0 1) ^ 2 + (w 0 1 1 + w 1 1 1) ^ 2) +
        ((w 0 0 0) ^ 2 + (w 0 0 1) ^ 2 + (w 0 1 1) ^ 2) +
        ((w 1 0 0) ^ 2 + (w 1 0 1) ^ 2 + (w 1 1 1) ^ 2) +
        ((3 / 2 : ℝ) * (w 0 1 0 - 1) ^ 2 + (w 0 1 0 + w 1 1 0 - 1) ^ 2 +
          (w 0 1 0) ^ 2 + (w 1 1 0) ^ 2 + 2) := by
    obtain ⟨hx0, hx1, hx2⟩ := hX w
    obtain ⟨hu0, hu1, hu2⟩ := hU w
    obtain ⟨hd0, hd1, hd2⟩ := hdU w
    rw [mpcRolloutCost_def, mpcHorizonCost_def, Fin.sum_univ_three]
    simp only [mpcStageCost_def, mpcStageMatrix_def, hx0, hx1, hx2, hu0, hu1, hu2,
      hd0, hd1, hd2, hRinv, inv_one, Matrix.mul_one,
      Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
      Matrix.diagonal_apply, ref]
    norm_num
    ring
  refine ⟨passSecondBlockConvNet2, ref, ref, R, 1, 1, 1, R, 1, 1, 1, 1, 0, 0, 0, wMPC,
    hss, hR, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, hR,
    Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro w _
    change mpcRolloutCost passSecondBlockConvNet2 ref ref R 1 1 0 0 0 wMPC ≤
      mpcRolloutCost passSecondBlockConvNet2 ref ref R 1 1 0 0 0 w
    rw [hcost w, hcost wMPC]
    have hm : wMPC 0 0 0 = 0 ∧ wMPC 0 0 1 = 0 ∧ wMPC 0 1 0 = 2 / 3 ∧ wMPC 0 1 1 = 0 ∧
        wMPC 1 0 0 = 0 ∧ wMPC 1 0 1 = 0 ∧ wMPC 1 1 0 = 1 / 6 ∧ wMPC 1 1 1 = 0 := by
      simp [wMPC]
    rcases hm with ⟨h000, h001, h010, h011, h100, h101, h110, h111⟩
    rw [h000, h001, h010, h011, h100, h101, h110, h111]
    have hsplit : (3 / 2 : ℝ) * (w 0 1 0 - 1) ^ 2 + (w 0 1 0 + w 1 1 0 - 1) ^ 2 +
        (w 0 1 0) ^ 2 + (w 1 1 0) ^ 2 -
        ((3 / 2 : ℝ) * (2 / 3 - 1) ^ 2 + (2 / 3 + 1 / 6 - 1) ^ 2 +
          (2 / 3 : ℝ) ^ 2 + (1 / 6 : ℝ) ^ 2) =
        (3 / 2 : ℝ) * (w 0 1 0 - 2 / 3) ^ 2 + (w 0 1 0 + w 1 1 0 - 5 / 6) ^ 2 +
          (w 0 1 0 - 2 / 3) ^ 2 + (w 1 1 0 - 1 / 6) ^ 2 := by ring
    nlinarith [sq_nonneg (w 0 0 0), sq_nonneg (w 0 0 1), sq_nonneg (w 0 1 1),
      sq_nonneg (w 0 0 0 + w 1 0 0), sq_nonneg (w 0 0 1 + w 1 0 1),
      sq_nonneg (w 0 1 1 + w 1 1 1), sq_nonneg (w 1 0 0), sq_nonneg (w 1 0 1),
      sq_nonneg (w 1 1 1), sq_nonneg (w 0 1 0 - 2 / 3),
      sq_nonneg (w 0 1 0 + w 1 1 0 - 5 / 6), sq_nonneg (w 1 1 0 - 1 / 6)]
  · intro hmax
    have hle := hmax (Set.mem_univ wMAP)
    change virtualFullRolloutLogPosterior passSecondBlockConvNet2 ref ref 1 R 1 1 1 1 0 0 0 wMAP ≤
      virtualFullRolloutLogPosterior passSecondBlockConvNet2 ref ref 1 R 1 1 1 1 0 0 0 wMPC at hle
    have hlog (w : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
        virtualFullRolloutLogPosterior passSecondBlockConvNet2 ref ref 1 R 1 1 1 1 0 0 0 w =
          3 * (Real.log (matrixNormalPDFReal (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 R 0) +
            Real.log (matrixNormalPDFReal (0 : Matrix (Fin 2) (Fin 2) ℝ)
              (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) +
            Real.log (matrixNormalPDFReal (0 : Matrix (Fin 2) (Fin 2) ℝ)
              (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0)) -
          (∑ t : Fin 3,
            (((ref - rolloutState passSecondBlockConvNet2 0 0 w t) * R⁻¹ *
                (ref - rolloutState passSecondBlockConvNet2 0 0 w t)ᵀ).trace +
              ((ref - rolloutControl 0 w t) * (ref - rolloutControl 0 w t)ᵀ).trace +
              (rolloutIncrement 0 w t * (rolloutIncrement 0 w t)ᵀ).trace)) / 2 := by
      simp only [virtualFullRolloutLogPosterior_def, virtualFullLogPosterior_def,
        Finset.sum_add_distrib]
      have hXlog (t : Fin 3) :
          Real.log (matrixNormalPDFReal (rolloutState passSecondBlockConvNet2 0 0 w t) 1 R ref) =
            Real.log (matrixNormalPDFReal (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 R 0) -
              ((ref - rolloutState passSecondBlockConvNet2 0 0 w t) * R⁻¹ *
                (ref - rolloutState passSecondBlockConvNet2 0 0 w t)ᵀ).trace / 2 := by
        rw [log_matrixNormalPDFReal_fin_sub_eq _ _ Matrix.PosDef.one hR, inv_one, Matrix.one_mul]
      have hUlog (t : Fin 3) :
          Real.log (matrixNormalPDFReal (rolloutControl 0 w t) 1 1 ref) =
            Real.log (matrixNormalPDFReal (0 : Matrix (Fin 2) (Fin 2) ℝ)
              (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) -
              ((ref - rolloutControl 0 w t) * (ref - rolloutControl 0 w t)ᵀ).trace / 2 := by
        rw [log_matrixNormalPDFReal_fin_sub_eq _ _ Matrix.PosDef.one Matrix.PosDef.one,
          inv_one, Matrix.one_mul, Matrix.mul_one]
      have hWlog (t : Fin 3) :
          Real.log (matrixNormalPDFReal 0 1 1 (rolloutIncrement 0 w t)) =
            Real.log (matrixNormalPDFReal (0 : Matrix (Fin 2) (Fin 2) ℝ)
              (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) -
              (rolloutIncrement 0 w t * (rolloutIncrement 0 w t)ᵀ).trace / 2 := by
        rw [log_matrixNormalPDFReal_fin_sub_eq _ _ Matrix.PosDef.one Matrix.PosDef.one,
          sub_zero, inv_one, Matrix.one_mul, Matrix.mul_one]
      simp_rw [hXlog, hUlog, hWlog, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
      norm_num
      ring
    rw [hlog wMAP, hlog wMPC] at hle
    obtain ⟨hx0a, hx1a, hx2a⟩ := hX wMAP
    obtain ⟨hu0a, hu1a, hu2a⟩ := hU wMAP
    obtain ⟨hd0a, hd1a, hd2a⟩ := hdU wMAP
    obtain ⟨hx0b, hx1b, hx2b⟩ := hX wMPC
    obtain ⟨hu0b, hu1b, hu2b⟩ := hU wMPC
    obtain ⟨hd0b, hd1b, hd2b⟩ := hdU wMPC
    simp only [Fin.sum_univ_three, hx0a, hx1a, hx2a, hu0a, hu1a, hu2a, hd0a, hd1a, hd2a,
      hx0b, hx1b, hx2b, hu0b, hu1b, hu2b, hd0b, hd1b, hd2b, hRinv, Matrix.trace,
      Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, Matrix.diagonal_apply,
      ref, wMAP, wMPC] at hle
    norm_num at hle
    linarith

end ControlInferenceEquivalence

end Papers.arxiv_2410_09663
