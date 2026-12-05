module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Caldarelli, Antoine Chatalic, Adrià
   Colomé, Cesare Molinari, Carlos Ocampo-Martinez, Carme Torras, Lorenzo Rosasco, "Linear
   quadratic control of nonlinear systems with Koopman operator learning and the Nyström
   method", arXiv:2403.02811, https://arxiv.org/abs/2403.02811v1, DOI:
   https://doi.org/10.1016/j.automatica.2025.112302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2403_02811.NystromVector

import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Computable Nyström Vector Matrix Expressions and State Reconstruction

Formalizes Appendix D and the state-reconstruction ridge problem (,
, `document.tex`, lines
472–479 and 1018–1101) of Caldarelli, Chatalic, Colomé, Molinari, Ocampo-Martinez, Torras, and
Rosasco, *Linear quadratic control of nonlinear systems with Koopman operator learning and the
Nyström method* (`arXiv:2403.02811`), on arbitrary complete real Hilbert spaces `H₁` and
Euclidean control/state spaces `ℝ^{d_u}`, `ℝ^d`.

## Main declarations

- `sampleOutKernelMatrix`, `outSampleKernelMatrix`, `sampleInKernelMatrix`, `inSampleKernelMatrix`,
  `inOutLandmarkKernelMatrix`, `ctrlSampleMatrix`: cross-kernel and normalized control-sample
  matrices (`document.tex:1030–1033, 1089–1090`).
- `nystromComputableMatrix`, `nystromComputableMatrix_mulVec_eq`,
  `nystromVecTrajectory_succ_eq_computableMatrix`: computable `m × (m + d_u)` transition matrix
  implementing `U_{out,x}^* G̃ (U_{out,x} z̃vec, u)`.
- `stateOutputMatrix`, `reconstructionObjective`, `reconstructionEstimator`,
  `reconstructionObjective_eq_add`, `isMinOn_reconstructionObjective`,
  `eq_reconstructionEstimator_of_reconstructionObjective_le`, `reconstructionEstimator_eq_pinv`,
  `reconstructionEstimator_eq_inv`: state-reconstruction objective, global minimizer uniqueness, and
  computable matrix formulas (, `document.tex:474, 1099–1100`).

## Source correspondence

*  (`document.tex`, lines 1089–1095):
  `Papers.arxiv_2403_02811.NystromVector.nystromComputableMatrix`,
  `Papers.arxiv_2403_02811.NystromVector.nystromComputableMatrix_mulVec_eq`.
*  (`document.tex`, lines 474, 1099–1100):
  `Papers.arxiv_2403_02811.NystromVector.reconstructionObjective`,
  `Papers.arxiv_2403_02811.NystromVector.reconstructionEstimator`,
  `Papers.arxiv_2403_02811.NystromVector.isMinOn_reconstructionObjective`,
  `Papers.arxiv_2403_02811.NystromVector.reconstructionEstimator_eq_pinv`,
  `Papers.arxiv_2403_02811.NystromVector.reconstructionEstimator_eq_inv`.
-/

public section
noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2403_02811.NystromVector

open Papers.arxiv_2403_02811.KoopmanSystem

/-! ### Appendix D Computable Matrix Expressions and State Reconstruction -/

section ComputableExpressions

private lemma toEuclideanLin_mul {ι κ ν : Type*} [Fintype κ] [Fintype ν]
    [DecidableEq κ] [DecidableEq ν] (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  ext v i
  change ((A * B).mulVec v.ofLp) i = (A.mulVec (B.mulVec v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma toCLM_comp {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (f : F →ₗ[ℝ] G) (g : E →ₗ[ℝ] F) :
    (f ∘ₗ g).toContinuousLinearMap = f.toContinuousLinearMap ∘L g.toContinuousLinearMap := rfl

private lemma toCLM_toEuclideanLin_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (Matrix.toEuclideanLin (1 : Matrix ι ι ℝ)).toContinuousLinearMap = 1 := by
  ext v i
  change ((1 : Matrix ι ι ℝ).mulVec v.ofLp) i = v i
  rw [Matrix.one_mulVec]

private lemma adjoint_toCLM_toEuclideanLin {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    ((Matrix.toEuclideanLin A).toContinuousLinearMap).adjoint =
      (Matrix.toEuclideanLin A.conjTranspose).toContinuousLinearMap := by
  rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private lemma eq_covariancePseudoInverse_pinv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    K.pinv = K.covariancePseudoInverse :=
  Matrix.eq_covariancePseudoInverse_of_penrose hK (Matrix.mul_pinv_mul_self K)
    (Matrix.pinv_mul_self_mul_pinv K) (Matrix.isHermitian_mul_pinv K)
    (Matrix.isHermitian_pinv_mul K)

private lemma pinv_eq_cfc_inv_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    K.pinv = cfc (fun x : ℝ ↦ x⁻¹) K := by
  rw [eq_covariancePseudoInverse_pinv hK, Matrix.covariancePseudoInverse_of_posSemidef hK]

private lemma posSemidef_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : (cfc Real.sqrt A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _)

private lemma cfc_sqrt_mul_self_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    cfc Real.sqrt K * cfc Real.sqrt K = K := by
  rw [← _root_.cfc_mul Real.sqrt Real.sqrt K (K.finite_real_spectrum.continuousOn _)
    (K.finite_real_spectrum.continuousOn _)]
  calc cfc (fun x ↦ Real.sqrt x * Real.sqrt x) K
      = cfc (fun x : ℝ ↦ x) K :=
        cfc_congr fun x hx ↦ Real.mul_self_sqrt
          (spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr hK) hx)
    _ = K := cfc_id' ℝ K hK.isHermitian.isSelfAdjoint

private lemma cfc_sqrt_pinv_eq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    cfc Real.sqrt K.pinv = cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) K := by
  rw [pinv_eq_cfc_inv_of_posSemidef hK,
    ← cfc_comp' Real.sqrt (fun x : ℝ ↦ x⁻¹) K
      ((K.finite_real_spectrum.image _).continuousOn _)
      (K.finite_real_spectrum.continuousOn _) hK.isHermitian.isSelfAdjoint]

private lemma cfc_sqrt_mul_cfc_sqrt_pinv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    cfc Real.sqrt K * cfc Real.sqrt K.pinv = K * K.pinv := by
  rw [cfc_sqrt_pinv_eq_cfc hK, pinv_eq_cfc_inv_of_posSemidef hK,
    ← _root_.cfc_mul _ _ K (K.finite_real_spectrum.continuousOn _)
      (K.finite_real_spectrum.continuousOn _),
    hK.isHermitian.mul_cfc]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr hK) hx
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · rw [Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', mul_inv_cancel₀ hpos.ne']

private lemma cfc_sqrt_pinv_mul_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    cfc Real.sqrt K.pinv * cfc Real.sqrt K = K * K.pinv := by
  have h1 := (posSemidef_cfc_sqrt K).isHermitian
  have h2 := (posSemidef_cfc_sqrt K.pinv).isHermitian
  calc cfc Real.sqrt K.pinv * cfc Real.sqrt K
      = (cfc Real.sqrt K * cfc Real.sqrt K.pinv).conjTranspose := by
          rw [Matrix.conjTranspose_mul, h1, h2]
    _ = (K * K.pinv).conjTranspose := by rw [cfc_sqrt_mul_cfc_sqrt_pinv hK]
    _ = K * K.pinv := Matrix.isHermitian_mul_pinv K

private lemma mul_pinv_mul_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    K * K.pinv * cfc Real.sqrt K = cfc Real.sqrt K := by
  rw [pinv_eq_cfc_inv_of_posSemidef hK, hK.isHermitian.mul_cfc,
    ← _root_.cfc_mul _ _ K (K.finite_real_spectrum.continuousOn _)
      (K.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · rw [mul_inv_cancel₀ hx0, one_mul]

private lemma mul_pinv_mul_cfc_sqrt_pinv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    K * K.pinv * cfc Real.sqrt K.pinv = cfc Real.sqrt K.pinv := by
  rw [cfc_sqrt_pinv_eq_cfc hK, pinv_eq_cfc_inv_of_posSemidef hK, hK.isHermitian.mul_cfc,
    ← _root_.cfc_mul _ _ K (K.finite_real_spectrum.continuousOn _)
      (K.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · rw [mul_inv_cancel₀ hx0, one_mul]

private lemma ringInverse_toCLM_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    Ring.inverse ((Matrix.toEuclideanLin A).toContinuousLinearMap) =
      (Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine Ring.inverse_unit
    { val := (Matrix.toEuclideanLin A).toContinuousLinearMap
      inv := (Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap
      val_inv := by
        rw [ContinuousLinearMap.mul_def, ← toCLM_comp, ← toEuclideanLin_mul,
          Matrix.mul_nonsing_inv A hdet, toCLM_toEuclideanLin_one]
      inv_val := by
        rw [ContinuousLinearMap.mul_def, ← toCLM_comp, ← toEuclideanLin_mul,
          Matrix.nonsing_inv_mul A hdet, toCLM_toEuclideanLin_one] }

private lemma pinv_add_smul_sq_of_proj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R₀ S₀ P₀ B₀ : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (_hR : R₀.IsHermitian) (hS : S₀.IsHermitian) (hP : P₀.IsHermitian)
    (hRS : R₀ * S₀ = P₀) (hSR : S₀ * R₀ = P₀) (hPR : P₀ * R₀ = R₀) (hPS : P₀ * S₀ = S₀)
    (hB : B₀.PosSemidef) (hPB : P₀ * B₀ = B₀) :
    (S₀ * B₀ * S₀ + c • 1).PosDef ∧
      (B₀ + c • (R₀ * R₀)).pinv = S₀ * (S₀ * B₀ * S₀ + c • 1)⁻¹ * S₀ ∧
      (B₀ + c • (R₀ * R₀)).pinv * R₀ = S₀ * (S₀ * B₀ * S₀ + c • 1)⁻¹ := by
  have hSP : S₀ * P₀ = S₀ := by
    have h := congrArg Matrix.conjTranspose hPS
    rwa [Matrix.conjTranspose_mul, hS.eq, hP.eq] at h
  have hBP : B₀ * P₀ = B₀ := by
    have h := congrArg Matrix.conjTranspose hPB
    rwa [Matrix.conjTranspose_mul, hB.isHermitian.eq, hP.eq] at h
  set D := S₀ * B₀ * S₀ + c • (1 : Matrix ι ι ℝ)
  have hSBS := hB.conjTranspose_mul_mul_same S₀; rw [hS.eq] at hSBS
  have hDpos : D.PosDef := by
    dsimp only [D]; rw [add_comm]; exact (Matrix.PosDef.one.smul hc).add_posSemidef hSBS
  have hdet := (Matrix.isUnit_iff_isUnit_det D).mp hDpos.isUnit
  have hDinv_mul : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hdet
  have hmul_Dinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hdet
  have hPD : P₀ * D = D * P₀ := by
    dsimp only [D]
    calc P₀ * (S₀ * B₀ * S₀ + c • 1)
        = P₀ * (S₀ * B₀ * S₀) + P₀ * (c • 1) := Matrix.mul_add _ _ _
      _ = (P₀ * S₀) * B₀ * S₀ + c • P₀ := by
          simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_one]
      _ = S₀ * B₀ * S₀ + c • P₀ := by rw [hPS]
      _ = (S₀ * B₀) * (S₀ * P₀) + (c • 1) * P₀ := by
          rw [hSP, Matrix.smul_mul, Matrix.one_mul]
      _ = (S₀ * B₀ * S₀ + c • 1) * P₀ := by
          rw [← Matrix.mul_assoc (S₀ * B₀) S₀ P₀, Matrix.add_mul]
  have hPDinv : P₀ * D⁻¹ = D⁻¹ * P₀ := by
    calc P₀ * D⁻¹ = (D⁻¹ * D) * P₀ * D⁻¹ := by rw [hDinv_mul, Matrix.one_mul]
      _ = D⁻¹ * (D * P₀) * D⁻¹ := by simp only [Matrix.mul_assoc]
      _ = D⁻¹ * (P₀ * D) * D⁻¹ := by rw [← hPD]
      _ = D⁻¹ * P₀ * (D * D⁻¹) := by simp only [Matrix.mul_assoc]
      _ = D⁻¹ * P₀ := by rw [hmul_Dinv, Matrix.mul_one]
  set M := B₀ + c • (R₀ * R₀)
  have hRDR : R₀ * D * R₀ = M := by
    dsimp only [D, M]
    calc R₀ * (S₀ * B₀ * S₀ + c • 1) * R₀
        = (R₀ * (S₀ * B₀ * S₀) + R₀ * (c • 1)) * R₀ := by rw [Matrix.mul_add]
      _ = R₀ * (S₀ * B₀ * S₀) * R₀ + R₀ * (c • 1) * R₀ := Matrix.add_mul _ _ _
      _ = ((R₀ * S₀) * B₀) * (S₀ * R₀) + c • (R₀ * R₀) := by
          simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = (P₀ * B₀) * P₀ + c • (R₀ * R₀) := by rw [hRS, hSR]
      _ = B₀ * P₀ + c • (R₀ * R₀) := by rw [hPB]
      _ = B₀ + c • (R₀ * R₀) := by rw [hBP]
  have hPM : P₀ * M = M := by
    dsimp only [M]; rw [Matrix.mul_add, hPB, Matrix.mul_smul, ← Matrix.mul_assoc, hPR]
  set G := S₀ * D⁻¹ * S₀
  have hMG : M * G = P₀ := by
    rw [← hRDR]; dsimp only [G]
    calc (R₀ * D * R₀) * (S₀ * D⁻¹ * S₀)
        = R₀ * D * (R₀ * S₀) * D⁻¹ * S₀ := by simp only [Matrix.mul_assoc]
      _ = R₀ * D * (P₀ * D⁻¹) * S₀ := by rw [hRS]; simp only [Matrix.mul_assoc]
      _ = R₀ * (D * D⁻¹) * (P₀ * S₀) := by rw [hPDinv]; simp only [Matrix.mul_assoc]
      _ = P₀ := by rw [hmul_Dinv, Matrix.mul_one, hPS, hRS]
  have hGM : G * M = P₀ := by
    rw [← hRDR]; dsimp only [G]
    calc (S₀ * D⁻¹ * S₀) * (R₀ * D * R₀)
        = S₀ * D⁻¹ * (S₀ * R₀) * D * R₀ := by simp only [Matrix.mul_assoc]
      _ = S₀ * (D⁻¹ * P₀) * D * R₀ := by rw [hSR]; simp only [Matrix.mul_assoc]
      _ = (S₀ * P₀) * (D⁻¹ * D) * R₀ := by rw [← hPDinv]; simp only [Matrix.mul_assoc]
      _ = P₀ := by rw [hSP, hDinv_mul, Matrix.mul_one, hSR]
  have hPG : P₀ * G = G := by
    dsimp only [G]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPS]
  have hMpinv : M.pinv = G := (Matrix.IsMoorePenroseInverse.eq_pinv
    (Matrix.isMoorePenroseInverse_iff.mpr
      ⟨by rw [hMG, hPM], by rw [hGM, hPG], hMG ▸ hP, hGM ▸ hP⟩)).symm
  refine ⟨hDpos, hMpinv, ?_⟩
  calc M.pinv * R₀ = (S₀ * D⁻¹ * S₀) * R₀ := by rw [hMpinv]
    _ = S₀ * (D⁻¹ * (S₀ * R₀)) := by simp only [Matrix.mul_assoc]
    _ = S₀ * (P₀ * D⁻¹) := by rw [hSR, hPDinv]
    _ = S₀ * D⁻¹ := by rw [← Matrix.mul_assoc, hSP]

variable (H₁ : Type*) {X : Type*} {n m d_u d : ℕ}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]

private lemma adjoint_smul_real' {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (c : ℝ) (T : E →L[ℝ] F) : (c • T).adjoint = c • T.adjoint := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  rw [smul_apply, adjoint_inner_right, smul_apply, real_inner_smul_left, real_inner_smul_right,
    adjoint_inner_right]

private lemma kernel_apply_one_comm' (x y : X) :
    RKHS.kernel H₁ x y (1 : ℝ) = RKHS.kernel H₁ y x (1 : ℝ) := by
  rw [← inner_featureMap_featureMap H₁, real_inner_comm, inner_featureMap_featureMap H₁]

private lemma toEuclideanLin_crossKernel {p q : ℕ} (xA : Fin p → X) (xB : Fin q → X) :
    Matrix.toEuclideanLin (Matrix.of fun i j ↦ RKHS.kernel H₁ (xB j) (xA i) (1 : ℝ)) =
      (outLandmarkEvalOp H₁ xA ∘L (outLandmarkEvalOp H₁ xB).adjoint).toLinearMap := by
  ext v i
  change ((Matrix.of fun i j ↦ RKHS.kernel H₁ (xB j) (xA i) (1 : ℝ)).mulVec v.ofLp) i =
    outLandmarkEvalOp H₁ xA ((outLandmarkEvalOp H₁ xB).adjoint v) i
  rw [Matrix.mulVec, dotProduct, outLandmarkEvalOp_apply, outLandmarkEvalOp_adjoint_apply,
    ← RKHS.eval_apply (H := H₁) (xA i), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.of_apply, map_smul, RKHS.eval_apply, smul_eq_mul, featureMap_apply,
    kernel_apply_one_comm' H₁]; ring

private lemma mul_pinv_mul_crossKernel {p q : ℕ} (xA : Fin p → X) (xB : Fin q → X) :
    (outKernelMatrix H₁ xA * (outKernelMatrix H₁ xA).pinv) *
      (Matrix.of fun i j ↦ RKHS.kernel H₁ (xB j) (xA i) (1 : ℝ)) =
      Matrix.of fun i j ↦ RKHS.kernel H₁ (xB j) (xA i) (1 : ℝ) := by
  have heval_self :
      (outLandmarkEvalOp H₁ xA).adjoint ∘L
        (Matrix.toEuclideanLin (outKernelMatrix H₁ xA * (outKernelMatrix H₁ xA).pinv)
          ).toContinuousLinearMap =
        (outLandmarkEvalOp H₁ xA).adjoint := by
    have hK := posSemidef_outKernelMatrix H₁ xA
    have h1 := outBasisOp_comp_cfc_sqrt_eq_adjoint_evalOp H₁ xA
    rw [outBasisOp_def, comp_assoc, ← toCLM_comp, ← toEuclideanLin_mul,
      cfc_sqrt_pinv_mul_cfc_sqrt hK] at h1
    exact h1
  apply Matrix.toEuclideanLin.injective; rw [toEuclideanLin_mul]
  apply LinearMap.toContinuousLinearMap.injective; rw [toCLM_comp]
  have hadj := congrArg ContinuousLinearMap.adjoint heval_self
  rw [adjoint_comp, adjoint_adjoint, adjoint_toCLM_toEuclideanLin,
    (Matrix.isHermitian_mul_pinv (outKernelMatrix H₁ xA)).eq] at hadj
  have hc : (Matrix.toEuclideanLin (Matrix.of fun i j ↦ RKHS.kernel H₁ (xB j) (xA i) (1 : ℝ))
      ).toContinuousLinearMap = outLandmarkEvalOp H₁ xA ∘L (outLandmarkEvalOp H₁ xB).adjoint := by
    rw [toEuclideanLin_crossKernel]; rfl
  rw [hc, ← comp_assoc, hadj]

/-- Kernel matrix `K_{nm,out} ∈ ℝ^{n×m}` between outputs and output landmarks
(`document.tex:1030`). -/
def sampleOutKernelMatrix (xOut : Fin n → X) (xLdmOut : Fin m → X) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ RKHS.kernel H₁ (xLdmOut j) (xOut i) (1 : ℝ)

theorem sampleOutKernelMatrix_def (xOut : Fin n → X) (xLdmOut : Fin m → X) :
    sampleOutKernelMatrix H₁ xOut xLdmOut =
      Matrix.of fun i j ↦ RKHS.kernel H₁ (xLdmOut j) (xOut i) (1 : ℝ) := by
  rw [sampleOutKernelMatrix]

@[simp, grind =]
theorem sampleOutKernelMatrix_apply (xOut : Fin n → X) (xLdmOut : Fin m → X)
    (i : Fin n) (j : Fin m) :
    sampleOutKernelMatrix H₁ xOut xLdmOut i j = RKHS.kernel H₁ (xLdmOut j) (xOut i) (1 : ℝ) := by
  rw [sampleOutKernelMatrix, Matrix.of_apply]

/-- Transposed kernel matrix `K_{mn,out} = K_{nm,out}^T ∈ ℝ^{m×n}` (`document.tex:1089`). -/
def outSampleKernelMatrix (xOut : Fin n → X) (xLdmOut : Fin m → X) : Matrix (Fin m) (Fin n) ℝ :=
  (sampleOutKernelMatrix H₁ xOut xLdmOut).transpose

theorem outSampleKernelMatrix_def (xOut : Fin n → X) (xLdmOut : Fin m → X) :
    outSampleKernelMatrix H₁ xOut xLdmOut =
      (sampleOutKernelMatrix H₁ xOut xLdmOut).transpose := by rw [outSampleKernelMatrix]

@[simp, grind =]
theorem outSampleKernelMatrix_apply (xOut : Fin n → X) (xLdmOut : Fin m → X)
    (j : Fin m) (i : Fin n) :
    outSampleKernelMatrix H₁ xOut xLdmOut j i = RKHS.kernel H₁ (xLdmOut j) (xOut i) (1 : ℝ) := by
  rw [outSampleKernelMatrix, Matrix.transpose_apply, sampleOutKernelMatrix_apply]

/-- Kernel matrix `K_{nm,in} ∈ ℝ^{n×m}` between state inputs and input landmarks
(`document.tex:1031`). -/
def sampleInKernelMatrix (xIn : Fin n → X) (xLdmIn : Fin m → X) : Matrix (Fin n) (Fin m) ℝ :=
  sampleOutKernelMatrix H₁ xIn xLdmIn

theorem sampleInKernelMatrix_def (xIn : Fin n → X) (xLdmIn : Fin m → X) :
    sampleInKernelMatrix H₁ xIn xLdmIn = sampleOutKernelMatrix H₁ xIn xLdmIn := by
  rw [sampleInKernelMatrix]

@[simp, grind =]
theorem sampleInKernelMatrix_apply (xIn : Fin n → X) (xLdmIn : Fin m → X)
    (i : Fin n) (j : Fin m) :
    sampleInKernelMatrix H₁ xIn xLdmIn i j = RKHS.kernel H₁ (xLdmIn j) (xIn i) (1 : ℝ) := by
  rw [sampleInKernelMatrix_def, sampleOutKernelMatrix_apply]

/-- Transposed kernel matrix `K_{mn,in} = K_{nm,in}^T ∈ ℝ^{m×n}` (`document.tex:1090`). -/
def inSampleKernelMatrix (xIn : Fin n → X) (xLdmIn : Fin m → X) : Matrix (Fin m) (Fin n) ℝ :=
  (sampleInKernelMatrix H₁ xIn xLdmIn).transpose

theorem inSampleKernelMatrix_def (xIn : Fin n → X) (xLdmIn : Fin m → X) :
    inSampleKernelMatrix H₁ xIn xLdmIn = (sampleInKernelMatrix H₁ xIn xLdmIn).transpose := by
  rw [inSampleKernelMatrix]

@[simp, grind =]
theorem inSampleKernelMatrix_apply (xIn : Fin n → X) (xLdmIn : Fin m → X)
    (j : Fin m) (i : Fin n) :
    inSampleKernelMatrix H₁ xIn xLdmIn j i = RKHS.kernel H₁ (xLdmIn j) (xIn i) (1 : ℝ) := by
  rw [inSampleKernelMatrix_def, Matrix.transpose_apply, sampleInKernelMatrix_apply]

/-- Cross-landmark kernel matrix `K_{m,in,out} ∈ ℝ^{m×m}` (`document.tex:1033`). -/
def inOutLandmarkKernelMatrix (xLdmIn xLdmOut : Fin m → X) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ RKHS.kernel H₁ (xLdmOut j) (xLdmIn i) (1 : ℝ)

theorem inOutLandmarkKernelMatrix_def (xLdmIn xLdmOut : Fin m → X) :
    inOutLandmarkKernelMatrix H₁ xLdmIn xLdmOut =
      Matrix.of fun i j ↦ RKHS.kernel H₁ (xLdmOut j) (xLdmIn i) (1 : ℝ) := by
  rw [inOutLandmarkKernelMatrix]

@[simp, grind =]
theorem inOutLandmarkKernelMatrix_apply (xLdmIn xLdmOut : Fin m → X) (i j : Fin m) :
    inOutLandmarkKernelMatrix H₁ xLdmIn xLdmOut i j =
      RKHS.kernel H₁ (xLdmOut j) (xLdmIn i) (1 : ℝ) := by
  rw [inOutLandmarkKernelMatrix, Matrix.of_apply]

/-- Matrix representation `S_u ∈ ℝ^{n×d_u}` of `ctrlInputSampleOp uIn` (`document.tex:334`). -/
def ctrlSampleMatrix (uIn : Fin n → EuclideanSpace ℝ (Fin d_u)) : Matrix (Fin n) (Fin d_u) ℝ :=
  Matrix.of fun i k ↦ (Real.sqrt n)⁻¹ * uIn i k

theorem ctrlSampleMatrix_def (uIn : Fin n → EuclideanSpace ℝ (Fin d_u)) :
    ctrlSampleMatrix uIn = Matrix.of fun i k ↦ (Real.sqrt n)⁻¹ * uIn i k := by
  rw [ctrlSampleMatrix]

@[simp, grind =]
theorem ctrlSampleMatrix_apply (uIn : Fin n → EuclideanSpace ℝ (Fin d_u))
    (i : Fin n) (k : Fin d_u) :
    ctrlSampleMatrix uIn i k = (Real.sqrt n)⁻¹ * uIn i k := by
  rw [ctrlSampleMatrix, Matrix.of_apply]

private lemma toEuclideanLin_ctrlSampleMatrix (uIn : Fin n → EuclideanSpace ℝ (Fin d_u)) :
    (Matrix.toEuclideanLin (ctrlSampleMatrix uIn)).toContinuousLinearMap =
      ctrlInputSampleOp uIn := by
  ext u i
  change ((ctrlSampleMatrix uIn).mulVec u.ofLp) i = ctrlInputSampleOp uIn u i
  rw [Matrix.mulVec, dotProduct, ctrlInputSampleOp_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ctrlSampleMatrix_apply]; ring

private lemma outSampleKernelMatrix_eq_of (xOut : Fin n → X) (xLdmOut : Fin m → X) :
    outSampleKernelMatrix H₁ xOut xLdmOut =
      Matrix.of fun j i ↦ RKHS.kernel H₁ (xOut i) (xLdmOut j) (1 : ℝ) := by
  ext j i; rw [outSampleKernelMatrix_apply, Matrix.of_apply, kernel_apply_one_comm' H₁]

/-- Computable `m × (m + d_u)` transition matrix of `U_{out,x}^* G̃ diag(U_{out,x}, I)`
(, `document.tex:1089–1095`). -/
def nystromComputableMatrix (xIn xOut : Fin n → X)
    (uIn : Fin n → EuclideanSpace ℝ (Fin d_u)) (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    Matrix (Fin m) (Fin m ⊕ Fin d_u) ℝ :=
  let sqrtKoutPinv := cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv
  let rowBlk := Matrix.fromCols (sampleInKernelMatrix H₁ xIn xLdmIn)
    (Real.sqrt n • ctrlSampleMatrix uIn)
  let colBlk := Matrix.fromRows (inSampleKernelMatrix H₁ xIn xLdmIn)
    (Real.sqrt n • (ctrlSampleMatrix uIn).transpose)
  sqrtKoutPinv * outSampleKernelMatrix H₁ xOut xLdmOut * rowBlk *
    (colBlk * rowBlk + (γ * n) • Matrix.fromBlocks (inKernelMatrix H₁ xLdmIn) 0 0 1).pinv *
    Matrix.fromBlocks (inOutLandmarkKernelMatrix H₁ xLdmIn xLdmOut * sqrtKoutPinv) 0 0 1

theorem nystromComputableMatrix_def (xIn xOut : Fin n → X)
    (uIn : Fin n → EuclideanSpace ℝ (Fin d_u)) (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    nystromComputableMatrix H₁ xIn xOut uIn xLdmIn xLdmOut γ =
      let sqrtKoutPinv := cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv
      let rowBlk := Matrix.fromCols (sampleInKernelMatrix H₁ xIn xLdmIn)
        (Real.sqrt n • ctrlSampleMatrix uIn)
      let colBlk := Matrix.fromRows (inSampleKernelMatrix H₁ xIn xLdmIn)
        (Real.sqrt n • (ctrlSampleMatrix uIn).transpose)
      sqrtKoutPinv * outSampleKernelMatrix H₁ xOut xLdmOut * rowBlk *
        (colBlk * rowBlk + (γ * n) • Matrix.fromBlocks (inKernelMatrix H₁ xLdmIn) 0 0 1).pinv *
        Matrix.fromBlocks (inOutLandmarkKernelMatrix H₁ xLdmIn xLdmOut * sqrtKoutPinv) 0 0 1 := by
  rw [nystromComputableMatrix]

private def fstBlkProj (m d_u : ℕ) :
    EuclideanSpace ℝ (Fin m ⊕ Fin d_u) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin
    (Matrix.fromCols (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin m) (Fin d_u) ℝ))
    ).toContinuousLinearMap

private def sndBlkProj (m d_u : ℕ) :
    EuclideanSpace ℝ (Fin m ⊕ Fin d_u) →L[ℝ] EuclideanSpace ℝ (Fin d_u) :=
  (Matrix.toEuclideanLin
    (Matrix.fromCols (0 : Matrix (Fin d_u) (Fin m) ℝ) (1 : Matrix (Fin d_u) (Fin d_u) ℝ))
    ).toContinuousLinearMap

private lemma fstBlkProj_ofLp (w : EuclideanSpace ℝ (Fin m ⊕ Fin d_u)) :
    (fstBlkProj m d_u w).ofLp = w.ofLp ∘ Sum.inl := by
  change (Matrix.fromCols 1 0).mulVec w.ofLp = _; simp [Matrix.fromCols_mulVec]

private lemma sndBlkProj_ofLp (w : EuclideanSpace ℝ (Fin m ⊕ Fin d_u)) :
    (sndBlkProj m d_u w).ofLp = w.ofLp ∘ Sum.inr := by
  change (Matrix.fromCols 0 1).mulVec w.ofLp = _; simp [Matrix.fromCols_mulVec]

private def vinOp (xLdmIn : Fin m → X) :
    EuclideanSpace ℝ (Fin m ⊕ Fin d_u) →L[ℝ] WithLp 2 (H₁ × EuclideanSpace ℝ (Fin d_u)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ (EuclideanSpace ℝ (Fin d_u))
    ).symm.toContinuousLinearMap ∘L ((outBasisOp H₁ xLdmIn).comp (fstBlkProj m d_u)).prod
    (sndBlkProj m d_u)

private lemma vinOp_adjoint_apply (xLdmIn : Fin m → X) (z : H₁)
    (u' : EuclideanSpace ℝ (Fin d_u)) :
    (vinOp H₁ xLdmIn).adjoint (WithLp.toLp 2 (z, u')) =
      WithLp.toLp 2 (Sum.elim ((outBasisOp H₁ xLdmIn).adjoint z).ofLp u'.ofLp) := by
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [adjoint_inner_right,
    show vinOp H₁ xLdmIn w = WithLp.toLp 2 (outBasisOp H₁ xLdmIn (fstBlkProj m d_u w),
      sndBlkProj m d_u w) from rfl,
    WithLp.prod_inner_apply]
  dsimp only [WithLp.ofLp_toLp]
  rw [← adjoint_inner_right,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial, star_trivial,
    fstBlkProj_ofLp, sndBlkProj_ofLp]
  simp [dotProduct, Fintype.sum_sum_type, mul_comm]

private lemma vinOp_comp_adjoint (xLdmIn : Fin m → X) :
    vinOp H₁ xLdmIn ∘L (vinOp H₁ xLdmIn).adjoint =
      inCompoundProj H₁ (U := EuclideanSpace ℝ (Fin d_u)) xLdmIn := by
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rw [comp_apply, show p = WithLp.toLp 2 ((WithLp.ofLp p).1, (WithLp.ofLp p).2) from rfl,
    vinOp_adjoint_apply, inCompoundProj_apply_toLp]
  have hf : fstBlkProj m d_u (WithLp.toLp 2
      (Sum.elim ((outBasisOp H₁ xLdmIn).adjoint (WithLp.ofLp p).1).ofLp (WithLp.ofLp p).2.ofLp)) =
      (outBasisOp H₁ xLdmIn).adjoint (WithLp.ofLp p).1 := by
    ext j; exact congrFun (fstBlkProj_ofLp _) j
  have hs : sndBlkProj m d_u (WithLp.toLp 2
      (Sum.elim ((outBasisOp H₁ xLdmIn).adjoint (WithLp.ofLp p).1).ofLp (WithLp.ofLp p).2.ofLp)) =
      (WithLp.ofLp p).2 := by
    ext l; exact congrFun (sndBlkProj_ofLp _) l
  change WithLp.toLp 2 (outBasisOp H₁ xLdmIn (fstBlkProj m d_u _), sndBlkProj m d_u _) = _
  rw [hf, hs, ← comp_apply (outBasisOp H₁ xLdmIn), outBasisOp_comp_adjoint,
    outStateProj_eq_inStateProj]

private lemma computable_block_pinv (xIn : Fin n → X) (uIn : Fin n → EuclideanSpace ℝ (Fin d_u))
    (xLdmIn : Fin m → X) {γ : ℝ} (hγ : 0 < γ) (hn : 0 < n) :
    let Kin := inKernelMatrix H₁ xLdmIn
    let sKinP := cfc Real.sqrt Kin.pinv
    let rowBlk := Matrix.fromCols (sampleInKernelMatrix H₁ xIn xLdmIn)
      (Real.sqrt n • ctrlSampleMatrix uIn)
    let colBlk := Matrix.fromRows (inSampleKernelMatrix H₁ xIn xLdmIn)
      (Real.sqrt n • (ctrlSampleMatrix uIn).transpose)
    let S₀ : Matrix (Fin m ⊕ Fin d_u) (Fin m ⊕ Fin d_u) ℝ := Matrix.fromBlocks sKinP 0 0 1
    let D := S₀ * (colBlk * rowBlk) * S₀ + (γ * n) • (1 : Matrix (Fin m ⊕ Fin d_u) _ ℝ)
    colBlk = rowBlk.conjTranspose ∧ S₀.IsHermitian ∧ D.PosDef ∧
      (colBlk * rowBlk + (γ * n) • Matrix.fromBlocks Kin 0 0 1).pinv = S₀ * D⁻¹ * S₀ := by
  intro Kin sKinP rowBlk colBlk S₀ D
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcol_eq : colBlk = rowBlk.conjTranspose := by
    ext k i; cases k <;> simp [colBlk, rowBlk, inSampleKernelMatrix_def]
  have hKin : Kin.PosSemidef := posSemidef_inKernelMatrix H₁ xLdmIn
  set R₀ : Matrix (Fin m ⊕ Fin d_u) (Fin m ⊕ Fin d_u) ℝ :=
    Matrix.fromBlocks (cfc Real.sqrt Kin) 0 0 1
  set P₀ : Matrix (Fin m ⊕ Fin d_u) (Fin m ⊕ Fin d_u) ℝ :=
    Matrix.fromBlocks (Kin * Kin.pinv) 0 0 1
  have hR₀_sq : R₀ * R₀ = Matrix.fromBlocks Kin 0 0 1 := by
    dsimp only [R₀]
    rw [Matrix.fromBlocks_multiply, cfc_sqrt_mul_self_of_posSemidef hKin]; simp
  have hPB : P₀ * (colBlk * rowBlk) = colBlk * rowBlk := by
    rw [← Matrix.mul_assoc]
    suffices hPcol : P₀ * colBlk = colBlk by rw [hPcol]
    have htop : (Kin * Kin.pinv) * inSampleKernelMatrix H₁ xIn xLdmIn =
        inSampleKernelMatrix H₁ xIn xLdmIn := by
      dsimp only [Kin]
      rw [inSampleKernelMatrix_def, sampleInKernelMatrix_def, ← outSampleKernelMatrix_def,
        outSampleKernelMatrix_eq_of, inKernelMatrix_def]
      exact mul_pinv_mul_crossKernel H₁ xLdmIn xIn
    ext k i; cases k with
    | inl j =>
      change ((P₀.mulVec fun k' ↦ colBlk k' i) (Sum.inl j)) = colBlk (Sum.inl j) i
      dsimp only [P₀]
      rw [Matrix.fromBlocks_mulVec]; simp only [Sum.elim_inl, Matrix.zero_mulVec, add_zero]
      exact congrFun (congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ fun j' ↦ M j' i) htop) j
    | inr l =>
      change ((P₀.mulVec fun k' ↦ colBlk k' i) (Sum.inr l)) = colBlk (Sum.inr l) i
      dsimp only [P₀]
      rw [Matrix.fromBlocks_mulVec]; simp
  have hS0_symm : S₀.IsHermitian :=
    (posSemidef_cfc_sqrt Kin.pinv).isHermitian.fromBlocks
      (Matrix.conjTranspose_zero) Matrix.isHermitian_one
  obtain ⟨hDpos, hpinv, -⟩ :=
    pinv_add_smul_sq_of_proj (R₀ := R₀) (S₀ := S₀) (P₀ := P₀) (B₀ := colBlk * rowBlk)
      (mul_pos hγ hnR)
      ((posSemidef_cfc_sqrt Kin).isHermitian.fromBlocks
        (Matrix.conjTranspose_zero) Matrix.isHermitian_one)
      hS0_symm
      ((Matrix.isHermitian_mul_pinv Kin).fromBlocks
        (Matrix.conjTranspose_zero) Matrix.isHermitian_one)
      (by
        dsimp only [R₀, S₀, P₀, sKinP]
        rw [Matrix.fromBlocks_multiply, cfc_sqrt_mul_cfc_sqrt_pinv hKin]; simp)
      (by
        dsimp only [R₀, S₀, P₀, sKinP]
        rw [Matrix.fromBlocks_multiply, cfc_sqrt_pinv_mul_cfc_sqrt hKin]; simp)
      (by dsimp only [R₀, P₀]; rw [Matrix.fromBlocks_multiply, mul_pinv_mul_cfc_sqrt hKin]; simp)
      (by
        dsimp only [S₀, P₀, sKinP]
        rw [Matrix.fromBlocks_multiply, mul_pinv_mul_cfc_sqrt_pinv hKin]; simp)
      (by rw [hcol_eq]; exact Matrix.posSemidef_conjTranspose_mul_self rowBlk) hPB
  rw [hR₀_sq] at hpinv
  exact ⟨hcol_eq, hS0_symm, hDpos, hpinv⟩

private lemma compoundSampleOp_comp_vinOp (xIn : Fin n → X)
    (uIn : Fin n → EuclideanSpace ℝ (Fin d_u)) (xLdmIn : Fin m → X) (hn : 0 < n) :
    let sKinP := cfc Real.sqrt (inKernelMatrix H₁ xLdmIn).pinv
    let rowBlk := Matrix.fromCols (sampleInKernelMatrix H₁ xIn xLdmIn)
      (Real.sqrt n • ctrlSampleMatrix uIn)
    let S₀ : Matrix (Fin m ⊕ Fin d_u) (Fin m ⊕ Fin d_u) ℝ := Matrix.fromBlocks sKinP 0 0 1
    let Fmat := (Real.sqrt n)⁻¹ • (rowBlk * S₀)
    compoundSampleOp H₁ xIn uIn ∘L vinOp H₁ xLdmIn =
      (Matrix.toEuclideanLin Fmat).toContinuousLinearMap := by
  intro sKinP rowBlk S₀ Fmat
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hSx : stateInputSampleOp H₁ xIn ∘L outBasisOp H₁ xLdmIn =
      (Matrix.toEuclideanLin ((Real.sqrt n)⁻¹ • (sampleInKernelMatrix H₁ xIn xLdmIn * sKinP))
        ).toContinuousLinearMap := by
    rw [stateInputSampleOp_def, ← outLandmarkEvalOp_def, outBasisOp_def]
    dsimp only [sKinP]; rw [inKernelMatrix_def]
    have hc : (Matrix.toEuclideanLin (sampleInKernelMatrix H₁ xIn xLdmIn)
        ).toContinuousLinearMap =
        outLandmarkEvalOp H₁ xIn ∘L (outLandmarkEvalOp H₁ xLdmIn).adjoint := by
      rw [sampleInKernelMatrix_def, sampleOutKernelMatrix_def, toEuclideanLin_crossKernel]; rfl
    rw [map_smul, map_smul, toEuclideanLin_mul, toCLM_comp, hc]; rfl
  rw [comp_apply]
  change compoundSampleOp H₁ xIn uIn
    (WithLp.toLp 2 (outBasisOp H₁ xLdmIn (fstBlkProj m d_u w), sndBlkProj m d_u w)) = _
  rw [compoundSampleOp_apply, ← comp_apply (stateInputSampleOp H₁ xIn), hSx,
    ← toEuclideanLin_ctrlSampleMatrix]
  ext i
  dsimp only [WithLp.ofLp_toLp]
  rw [PiLp.add_apply]
  change ((Real.sqrt n)⁻¹ • (sampleInKernelMatrix H₁ xIn xLdmIn * sKinP)).mulVec
      (fstBlkProj m d_u w).ofLp i + (ctrlSampleMatrix uIn).mulVec (sndBlkProj m d_u w).ofLp i =
    Fmat.mulVec w.ofLp i
  rw [Matrix.smul_mulVec, fstBlkProj_ofLp, sndBlkProj_ofLp]
  dsimp only [Fmat]; rw [Matrix.smul_mulVec]
  have hRS0 : rowBlk * S₀ = Matrix.fromCols (sampleInKernelMatrix H₁ xIn xLdmIn * sKinP)
      (Real.sqrt n • ctrlSampleMatrix uIn) := by
    ext i' k'; cases k' with
    | inl j' => simp [rowBlk, S₀, Matrix.mul_apply, Fintype.sum_sum_type]
    | inr l' =>
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, rowBlk, S₀, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single l' (fun b _ hb ↦ by simp [Matrix.one_apply_ne hb])
        (fun hmem ↦ absurd (Finset.mem_univ l') hmem)]
      simp
  rw [hRS0, Matrix.fromCols_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hsqn, one_mul]

private lemma adjoint_outBasisOp_comp_outStateProj_comp_stateOutput
    (xOut : Fin n → X) (xLdmOut : Fin m → X) :
    (outBasisOp H₁ xLdmOut).adjoint ∘L outStateProj H₁ xLdmOut ∘L
        (stateOutputSampleOp H₁ xOut).adjoint =
      (Matrix.toEuclideanLin
        ((Real.sqrt n)⁻¹ • (cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv *
          outSampleKernelMatrix H₁ xOut xLdmOut))).toContinuousLinearMap := by
  rw [← comp_assoc, outBasisOp_adjoint_comp_outStateProj, outBasisOp_adjoint_eq,
    stateOutputSampleOp_def, stateInputSampleOp_def, ← outLandmarkEvalOp_def,
    adjoint_smul_real', comp_smul, comp_assoc]
  have hc : (Matrix.toEuclideanLin (outSampleKernelMatrix H₁ xOut xLdmOut)
      ).toContinuousLinearMap =
      outLandmarkEvalOp H₁ xLdmOut ∘L (outLandmarkEvalOp H₁ xOut).adjoint := by
    rw [outSampleKernelMatrix_eq_of, toEuclideanLin_crossKernel]; rfl
  rw [← hc, ← toCLM_comp, ← toEuclideanLin_mul, map_smul, map_smul]

private lemma vinOp_adjoint_toLp_outBasisOp (xLdmIn xLdmOut : Fin m → X)
    (zVec : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin d_u)) :
    let sKinP := cfc Real.sqrt (inKernelMatrix H₁ xLdmIn).pinv
    let sKoutP := cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv
    let S₀ : Matrix (Fin m ⊕ Fin d_u) (Fin m ⊕ Fin d_u) ℝ := Matrix.fromBlocks sKinP 0 0 1
    (vinOp H₁ xLdmIn).adjoint (WithLp.toLp 2 (outBasisOp H₁ xLdmOut zVec, u)) =
      (Matrix.toEuclideanLin
        (S₀ * Matrix.fromBlocks (inOutLandmarkKernelMatrix H₁ xLdmIn xLdmOut * sKoutP) 0 0 1)
        ).toContinuousLinearMap (WithLp.toLp 2 (Sum.elim zVec.ofLp u.ofLp)) := by
  intro sKinP sKoutP S₀
  rw [vinOp_adjoint_apply]
  have hCross : (outBasisOp H₁ xLdmIn).adjoint (outBasisOp H₁ xLdmOut zVec) =
      Matrix.toEuclideanLin (sKinP * (inOutLandmarkKernelMatrix H₁ xLdmIn xLdmOut * sKoutP))
        zVec := by
    have hc : (Matrix.toEuclideanLin (inOutLandmarkKernelMatrix H₁ xLdmIn xLdmOut)
        ).toContinuousLinearMap =
        outLandmarkEvalOp H₁ xLdmIn ∘L (outLandmarkEvalOp H₁ xLdmOut).adjoint := by
      rw [inOutLandmarkKernelMatrix_def, toEuclideanLin_crossKernel]; rfl
    rw [outBasisOp_adjoint_eq, outBasisOp_def]
    dsimp only [sKinP, sKoutP]; rw [inKernelMatrix_def]
    change (Matrix.toEuclideanLin (cfc Real.sqrt (outKernelMatrix H₁ xLdmIn).pinv)
      ).toContinuousLinearMap
      ((outLandmarkEvalOp H₁ xLdmIn ∘L (outLandmarkEvalOp H₁ xLdmOut).adjoint)
        ((Matrix.toEuclideanLin (cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv)
          ).toContinuousLinearMap zVec)) = _
    rw [← hc, ← comp_apply, ← comp_apply, ← toCLM_comp, ← toCLM_comp, ← toEuclideanLin_mul,
      ← toEuclideanLin_mul, Matrix.mul_assoc]; rfl
  rw [hCross]; ext k; cases k with
  | inl j =>
    change _ = ((S₀ * Matrix.fromBlocks _ 0 0 1).mulVec (Sum.elim zVec.ofLp u.ofLp)) (Sum.inl j)
    dsimp only [S₀]; rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_mulVec]
    simp [Sum.elim_comp_inl]
  | inr l =>
    change _ = ((S₀ * Matrix.fromBlocks _ 0 0 1).mulVec (Sum.elim zVec.ofLp u.ofLp)) (Sum.inr l)
    dsimp only [S₀]; rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_mulVec]
    simp [Sum.elim_comp_inr]

/-- **Appendix D computable matrix identity (,
`document.tex:1082–1095`):** for `0 < γ` and `0 < n`, `nystromComputableMatrix` computes the exact
action of `(z̃vec, u) ↦ U_{out,x}^* G̃ (U_{out,x} z̃vec, u)`. -/
theorem nystromComputableMatrix_mulVec_eq (xIn xOut : Fin n → X)
    (uIn : Fin n → EuclideanSpace ℝ (Fin d_u)) (xLdmIn xLdmOut : Fin m → X)
    {γ : ℝ} (hγ : 0 < γ) (hn : 0 < n)
    (zVec : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin d_u)) :
    Matrix.toEuclideanLin (nystromComputableMatrix H₁ xIn xOut uIn xLdmIn xLdmOut γ)
      (WithLp.toLp 2 (Sum.elim zVec.ofLp u.ofLp)) =
    (outBasisOp H₁ xLdmOut).adjoint
      (nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
        (WithLp.toLp 2 (outBasisOp H₁ xLdmOut zVec, u))) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set Kin := inKernelMatrix H₁ xLdmIn
  set Kout := outKernelMatrix H₁ xLdmOut
  set sKinP := cfc Real.sqrt Kin.pinv
  set sKoutP := cfc Real.sqrt Kout.pinv
  set rowBlk := Matrix.fromCols (sampleInKernelMatrix H₁ xIn xLdmIn)
    (Real.sqrt n • ctrlSampleMatrix uIn)
  set colBlk := Matrix.fromRows (inSampleKernelMatrix H₁ xIn xLdmIn)
    (Real.sqrt n • (ctrlSampleMatrix uIn).transpose)
  set S₀ : Matrix (Fin m ⊕ Fin d_u) (Fin m ⊕ Fin d_u) ℝ := Matrix.fromBlocks sKinP 0 0 1
  set D := S₀ * (colBlk * rowBlk) * S₀ + (γ * n) • (1 : Matrix (Fin m ⊕ Fin d_u) _ ℝ)
  set Fmat := (Real.sqrt n)⁻¹ • (rowBlk * S₀)
  obtain ⟨hcol_eq, hS0_symm, hDpos, hpinv⟩ := computable_block_pinv H₁ xIn uIn xLdmIn hγ hn
  have hSVin := compoundSampleOp_comp_vinOp H₁ xIn uIn xLdmIn hn
  have hVin_proj := vinOp_comp_adjoint H₁ (d_u := d_u) xLdmIn
  have hStepG : nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ =
      outStateProj H₁ xLdmOut ∘L (stateOutputSampleOp H₁ xOut).adjoint ∘L
        (compoundSampleOp H₁ xIn uIn ∘L vinOp H₁ xLdmIn) ∘L
        Ring.inverse ((compoundSampleOp H₁ xIn uIn ∘L vinOp H₁ xLdmIn).adjoint ∘L
          (compoundSampleOp H₁ xIn uIn ∘L vinOp H₁ xLdmIn) + γ • 1) ∘L
        (vinOp H₁ xLdmIn).adjoint := by
    rw [nystromTransitionOp_def, ← hVin_proj]
    set Fop := compoundSampleOp H₁ xIn uIn ∘L vinOp H₁ xLdmIn
    rw [show compoundSampleOp H₁ xIn uIn ∘L (vinOp H₁ xLdmIn ∘L (vinOp H₁ xLdmIn).adjoint) ∘L
        (compoundSampleOp H₁ xIn uIn).adjoint = Fop ∘L Fop.adjoint by
      rw [adjoint_comp]; exact ContinuousLinearMap.ext fun _ ↦ rfl]
    rw [show compoundSampleOp H₁ xIn uIn ∘L (vinOp H₁ xLdmIn ∘L (vinOp H₁ xLdmIn).adjoint) =
        Fop ∘L (vinOp H₁ xLdmIn).adjoint from ContinuousLinearMap.ext fun _ ↦ rfl]
    rw [show Ring.inverse (Fop ∘L Fop.adjoint + γ • 1) ∘L (Fop ∘L (vinOp H₁ xLdmIn).adjoint) =
        (Ring.inverse (Fop ∘L Fop.adjoint + γ • 1) ∘L Fop) ∘L (vinOp H₁ xLdmIn).adjoint from
      ContinuousLinearMap.ext fun _ ↦ rfl, ringInverse_comp_adjoint_add_smul_comp Fop hγ]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  have hFgram : Fmat.conjTranspose * Fmat + γ • 1 = (n : ℝ)⁻¹ • D := by
    dsimp only [Fmat, D]
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul, hS0_symm.eq, ← hcol_eq,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← _root_.mul_inv, Real.mul_self_sqrt hnR.le]
    simp only [smul_add, smul_smul]
    rw [mul_comm (γ : ℝ) (n : ℝ), ← mul_assoc (n : ℝ)⁻¹ (n : ℝ) γ, inv_mul_cancel₀ hnR.ne',
      one_mul]; congr 1
    dsimp only [S₀, colBlk, sKinP, Kin]; simp only [Matrix.mul_assoc]
  have hnD_unit : IsUnit ((n : ℝ)⁻¹ • D) := (Matrix.PosDef.smul hDpos (inv_pos.mpr hnR)).isUnit
  have hnD_inv : ((n : ℝ)⁻¹ • D)⁻¹ = (n : ℝ) • D⁻¹ := by
    have hdetD := (Matrix.isUnit_iff_isUnit_det D).mp hDpos.isUnit
    have hdetnD := (Matrix.isUnit_iff_isUnit_det ((n : ℝ)⁻¹ • D)).mp hnD_unit
    calc ((n : ℝ)⁻¹ • D)⁻¹
        = ((n : ℝ)⁻¹ • D)⁻¹ * (((n : ℝ)⁻¹ • D) * ((n : ℝ) • D⁻¹)) := by
            rw [Matrix.smul_mul (n : ℝ)⁻¹ D, Matrix.mul_smul D (n : ℝ) D⁻¹, smul_smul,
              inv_mul_cancel₀ hnR.ne', one_smul, Matrix.mul_nonsing_inv D hdetD, Matrix.mul_one]
      _ = (n : ℝ) • D⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetnD,
            Matrix.one_mul]
  have hInvOp : Ring.inverse ((compoundSampleOp H₁ xIn uIn ∘L vinOp H₁ xLdmIn).adjoint ∘L
        (compoundSampleOp H₁ xIn uIn ∘L vinOp H₁ xLdmIn) + γ • 1) =
      (Matrix.toEuclideanLin ((n : ℝ) • D⁻¹)).toContinuousLinearMap := by
    rw [hSVin, adjoint_toCLM_toEuclideanLin, ← toCLM_comp, ← toEuclideanLin_mul,
      ← toCLM_toEuclideanLin_one, ← map_smul, ← map_smul, ← map_add, ← map_add, hFgram,
      ringInverse_toCLM_toEuclideanLin hnD_unit, hnD_inv]
  have hZout := adjoint_outBasisOp_comp_outStateProj_comp_stateOutput H₁ xOut xLdmOut
  have hVin_rhs := vinOp_adjoint_toLp_outBasisOp H₁ xLdmIn xLdmOut zVec u
  have hChain :
      ((outBasisOp H₁ xLdmOut).adjoint ∘L outStateProj H₁ xLdmOut ∘L
          (stateOutputSampleOp H₁ xOut).adjoint) ∘L
        (compoundSampleOp H₁ xIn uIn ∘L vinOp H₁ xLdmIn) ∘L
        Ring.inverse ((compoundSampleOp H₁ xIn uIn ∘L vinOp H₁ xLdmIn).adjoint ∘L
          (compoundSampleOp H₁ xIn uIn ∘L vinOp H₁ xLdmIn) + γ • 1) =
      (Matrix.toEuclideanLin
        (((Real.sqrt n)⁻¹ • (sKoutP * outSampleKernelMatrix H₁ xOut xLdmOut)) *
          Fmat * ((n : ℝ) • D⁻¹))).toContinuousLinearMap := by
    rw [hInvOp, hZout, hSVin, ← toCLM_comp, ← toEuclideanLin_mul, ← toCLM_comp,
      ← toEuclideanLin_mul, Matrix.mul_assoc]
  have hMatEq :
      (((Real.sqrt n)⁻¹ • (sKoutP * outSampleKernelMatrix H₁ xOut xLdmOut)) *
          Fmat * ((n : ℝ) • D⁻¹)) *
        (S₀ * Matrix.fromBlocks (inOutLandmarkKernelMatrix H₁ xLdmIn xLdmOut * sKoutP) 0 0 1) =
      nystromComputableMatrix H₁ xIn xOut uIn xLdmIn xLdmOut γ := by
    have hF :
        ((Real.sqrt n)⁻¹ • (sKoutP * outSampleKernelMatrix H₁ xOut xLdmOut)) * Fmat *
          ((n : ℝ) • D⁻¹) =
        (sKoutP * outSampleKernelMatrix H₁ xOut xLdmOut) * (rowBlk * S₀) * D⁻¹ := by
      dsimp only [Fmat]
      rw [Matrix.smul_mul (Real.sqrt n)⁻¹, Matrix.mul_smul _ (Real.sqrt n)⁻¹, smul_smul,
        ← _root_.mul_inv, Real.mul_self_sqrt hnR.le, Matrix.smul_mul, Matrix.mul_smul _ (n : ℝ) D⁻¹,
        smul_smul, inv_mul_cancel₀ hnR.ne', one_smul]
    rw [hF, nystromComputableMatrix_def]
    dsimp only [D] at hpinv ⊢
    rw [hpinv]
    simp only [Matrix.mul_assoc]
    dsimp only [sKoutP, Kout, rowBlk, colBlk, Kin]
  have hRhs :
      (outBasisOp H₁ xLdmOut).adjoint
        (nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
          (WithLp.toLp 2 (outBasisOp H₁ xLdmOut zVec, u))) =
      (((outBasisOp H₁ xLdmOut).adjoint ∘L outStateProj H₁ xLdmOut ∘L
          (stateOutputSampleOp H₁ xOut).adjoint) ∘L
        (compoundSampleOp H₁ xIn uIn ∘L vinOp H₁ xLdmIn) ∘L
        Ring.inverse ((compoundSampleOp H₁ xIn uIn ∘L vinOp H₁ xLdmIn).adjoint ∘L
          (compoundSampleOp H₁ xIn uIn ∘L vinOp H₁ xLdmIn) + γ • 1))
        ((vinOp H₁ xLdmIn).adjoint (WithLp.toLp 2 (outBasisOp H₁ xLdmOut zVec, u))) := by
    rw [hStepG]; rfl
  rw [hRhs, hChain, hVin_rhs, ← comp_apply, ← toCLM_comp, ← toEuclideanLin_mul, hMatEq]; rfl

/-- Computable vector-trajectory recursion via `nystromComputableMatrix`. -/
theorem nystromVecTrajectory_succ_eq_computableMatrix (xIn xOut : Fin n → X)
    (uIn : Fin n → EuclideanSpace ℝ (Fin d_u)) (xLdmIn xLdmOut : Fin m → X)
    {γ : ℝ} (hγ : 0 < γ) (hn : 0 < n) (x₀ : X)
    (u : ℕ → EuclideanSpace ℝ (Fin d_u)) (t : ℕ) :
    nystromVecTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u (t + 1) =
      Matrix.toEuclideanLin (nystromComputableMatrix H₁ xIn xOut uIn xLdmIn xLdmOut γ)
        (WithLp.toLp 2
          (Sum.elim (nystromVecTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t).ofLp
            (u t).ofLp)) := by
  rw [nystromVecTrajectory_succ,
    ← nystromComputableMatrix_mulVec_eq H₁ xIn xOut uIn xLdmIn xLdmOut hγ hn]

/-- Stacked output state matrix `X_{+1} ∈ ℝ^{d×n}` with columns `xNext i` (`document.tex:1097`). -/
def stateOutputMatrix (xNext : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun p i ↦ xNext i p

theorem stateOutputMatrix_def (xNext : Fin n → EuclideanSpace ℝ (Fin d)) :
    stateOutputMatrix xNext = Matrix.of fun p i ↦ xNext i p := by rw [stateOutputMatrix]

@[simp, grind =]
theorem stateOutputMatrix_apply (xNext : Fin n → EuclideanSpace ℝ (Fin d))
    (p : Fin d) (i : Fin n) :
    stateOutputMatrix xNext p i = xNext i p := by rw [stateOutputMatrix, Matrix.of_apply]

/-- Regularized least-squares state reconstruction objective
`(1 / n) ∑_i ‖x_{i+1} - M z̃vec_{i+1}‖₂^2 + λ ‖M‖_{HS}^2` (,
`document.tex:474`). -/
def reconstructionObjective (xOut : Fin n → X) (xNext : Fin n → EuclideanSpace ℝ (Fin d))
    (xLdmOut : Fin m → X) (lam : ℝ) (M : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    ‖xNext i - Matrix.toEuclideanLin M
      ((outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ (xOut i)))‖ ^ 2 +
    lam * ∑ p : Fin d, ∑ q : Fin m, (M p q) ^ 2

theorem reconstructionObjective_def (xOut : Fin n → X) (xNext : Fin n → EuclideanSpace ℝ (Fin d))
    (xLdmOut : Fin m → X) (lam : ℝ) (M : Matrix (Fin d) (Fin m) ℝ) :
    reconstructionObjective H₁ xOut xNext xLdmOut lam M =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        ‖xNext i - Matrix.toEuclideanLin M
          ((outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ (xOut i)))‖ ^ 2 +
        lam * ∑ p : Fin d, ∑ q : Fin m, (M p q) ^ 2 := by rw [reconstructionObjective]

/-- Closed-form ridge state-reconstruction estimator `C ∈ ℝ^{d×m}`. -/
def reconstructionEstimator (xOut : Fin n → X) (xNext : Fin n → EuclideanSpace ℝ (Fin d))
    (xLdmOut : Fin m → X) (lam : ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  let Ztilde := cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv *
    outSampleKernelMatrix H₁ xOut xLdmOut
  stateOutputMatrix xNext * Ztilde.transpose * (Ztilde * Ztilde.transpose + (lam * n) • 1)⁻¹

theorem reconstructionEstimator_def (xOut : Fin n → X) (xNext : Fin n → EuclideanSpace ℝ (Fin d))
    (xLdmOut : Fin m → X) (lam : ℝ) :
    reconstructionEstimator H₁ xOut xNext xLdmOut lam =
      let Ztilde := cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv *
        outSampleKernelMatrix H₁ xOut xLdmOut
      stateOutputMatrix xNext * Ztilde.transpose *
        (Ztilde * Ztilde.transpose + (lam * n) • 1)⁻¹ := by
  rw [reconstructionEstimator]

private lemma zVecOut_apply (xOut : Fin n → X) (xLdmOut : Fin m → X) (i : Fin n) (q : Fin m) :
    (outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ (xOut i)) q =
      (cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv *
        outSampleKernelMatrix H₁ xOut xLdmOut) q i := by
  rw [outBasisOp_adjoint_eq, comp_apply]
  change ((cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv).mulVec
    (outLandmarkEvalOp H₁ xLdmOut (featureMap H₁ (xOut i))).ofLp) q = _
  rw [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [outLandmarkEvalOp_apply, featureMap_apply, outSampleKernelMatrix_apply]

/-- Completing-the-square decomposition for `reconstructionObjective` (`0 < n`, `0 < lam`). -/
theorem reconstructionObjective_eq_add (xOut : Fin n → X)
    (xNext : Fin n → EuclideanSpace ℝ (Fin d)) (xLdmOut : Fin m → X)
    (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) (M : Matrix (Fin d) (Fin m) ℝ) :
    let C := reconstructionEstimator H₁ xOut xNext xLdmOut lam
    let Ztilde := cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv *
      outSampleKernelMatrix H₁ xOut xLdmOut
    reconstructionObjective H₁ xOut xNext xLdmOut lam M =
      reconstructionObjective H₁ xOut xNext xLdmOut lam C +
        (1 / (n : ℝ)) * ∑ p : Fin d, ∑ i : Fin n, (((M - C) * Ztilde) p i) ^ 2 +
        lam * ∑ p : Fin d, ∑ q : Fin m, ((M - C) p q) ^ 2 := by
  intro C Ztilde
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmat_form (N : Matrix (Fin d) (Fin m) ℝ) :
      reconstructionObjective H₁ xOut xNext xLdmOut lam N =
        (1 / (n : ℝ)) * ∑ p : Fin d, ∑ i : Fin n,
          ((stateOutputMatrix xNext - N * Ztilde) p i) ^ 2 +
          lam * ∑ p : Fin d, ∑ q : Fin m, (N p q) ^ 2 := by
    rw [reconstructionObjective_def]; congr 1; congr 1
    have hnorm (i : Fin n) :
        ‖xNext i - Matrix.toEuclideanLin N
          ((outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ (xOut i)))‖ ^ 2 =
          ∑ p : Fin d, ((stateOutputMatrix xNext - N * Ztilde) p i) ^ 2 := by
      set v := xNext i - Matrix.toEuclideanLin N
        ((outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ (xOut i)))
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hvp : v p = (stateOutputMatrix xNext - N * Ztilde) p i := by
        dsimp only [v]
        rw [PiLp.sub_apply, Matrix.sub_apply, stateOutputMatrix_apply, Matrix.mul_apply]; congr 1
        change (N.mulVec ((outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ (xOut i))).ofLp) p = _
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [zVecOut_apply]
      rw [hvp, sq]
    simp_rw [hnorm]; exact Finset.sum_comm
  rw [hmat_form M, hmat_form C]
  set Xmat := stateOutputMatrix xNext
  set D := Ztilde * Ztilde.transpose + (lam * n) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hZZ : (Ztilde * Ztilde.transpose).PosSemidef := by
    rw [show Ztilde.transpose = Ztilde.conjTranspose by ext a b; simp]
    exact Matrix.posSemidef_self_mul_conjTranspose Ztilde
  have hDpos : D.PosDef := by
    dsimp only [D]; rw [add_comm]
    exact (Matrix.PosDef.one.smul (mul_pos hlam hnR)).add_posSemidef hZZ
  have hCD : C * D = Xmat * Ztilde.transpose := by
    dsimp only [C]; rw [reconstructionEstimator_def]
    change Xmat * Ztilde.transpose * D⁻¹ * D = _
    rw [Matrix.mul_assoc,
      Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hDpos.isUnit), Matrix.mul_one]
  have hnormal : (Xmat - C * Ztilde) * Ztilde.transpose = (lam * n) • C := by
    dsimp only [D] at hCD
    rw [Matrix.mul_add, ← Matrix.mul_assoc C Ztilde, Matrix.mul_smul, Matrix.mul_one] at hCD
    rw [Matrix.sub_mul, ← hCD, add_sub_cancel_left]
  set Δ := M - C
  have hM_eq : M = C + Δ := (add_sub_cancel C M).symm
  have hcross : ∑ p : Fin d, ∑ i : Fin n, (Xmat - C * Ztilde) p i * (Δ * Ztilde) p i =
      (lam * n) * ∑ p : Fin d, ∑ q : Fin m, C p q * Δ p q := by
    calc ∑ p : Fin d, ∑ i : Fin n, (Xmat - C * Ztilde) p i * (Δ * Ztilde) p i
        = ∑ p : Fin d, ∑ q : Fin m, Δ p q * ((Xmat - C * Ztilde) * Ztilde.transpose) p q := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp_rw [Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.transpose_apply]; ring
      _ = (lam * n) * ∑ p : Fin d, ∑ q : Fin m, C p q * Δ p q := by
            rw [hnormal, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by rw [Matrix.smul_apply, smul_eq_mul]; ring
  have hres : ∑ p : Fin d, ∑ i : Fin n, ((Xmat - M * Ztilde) p i) ^ 2 =
      ∑ p : Fin d, ∑ i : Fin n, ((Xmat - C * Ztilde) p i) ^ 2 -
        2 * (lam * n) * ∑ p : Fin d, ∑ q : Fin m, C p q * Δ p q +
        ∑ p : Fin d, ∑ i : Fin n, ((Δ * Ztilde) p i) ^ 2 := by
    have hp (p : Fin d) (i : Fin n) :
        ((Xmat - M * Ztilde) p i) ^ 2 = ((Xmat - C * Ztilde) p i) ^ 2 -
          2 * ((Xmat - C * Ztilde) p i * (Δ * Ztilde) p i) + ((Δ * Ztilde) p i) ^ 2 := by
      have he : (Xmat - M * Ztilde) p i = (Xmat - C * Ztilde) p i - (Δ * Ztilde) p i := by
        rw [hM_eq, Matrix.add_mul, Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply]; ring
      rw [he]; ring
    simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross,
      mul_assoc]
  have hpen : ∑ p : Fin d, ∑ q : Fin m, (M p q) ^ 2 =
      ∑ p : Fin d, ∑ q : Fin m, (C p q) ^ 2 +
        2 * ∑ p : Fin d, ∑ q : Fin m, C p q * Δ p q +
        ∑ p : Fin d, ∑ q : Fin m, (Δ p q) ^ 2 := by
    have hpq (p : Fin d) (q : Fin m) :
        (M p q) ^ 2 = (C p q) ^ 2 + 2 * (C p q * Δ p q) + (Δ p q) ^ 2 := by
      rw [hM_eq, Matrix.add_apply]; ring
    simp_rw [hpq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hres, hpen]
  have hn_inv : (1 / (n : ℝ)) * (n : ℝ) = 1 := one_div_mul_cancel hnR.ne'
  linear_combination -2 * lam * (∑ p : Fin d, ∑ q : Fin m, C p q * Δ p q) * hn_inv

/-- **Global optimality of `reconstructionEstimator` (,
`document.tex:474`):** for `0 < n` and `0 < lam`, `reconstructionEstimator` minimizes
`reconstructionObjective` over all `M : Matrix (Fin d) (Fin m) ℝ`. -/
theorem isMinOn_reconstructionObjective (xOut : Fin n → X)
    (xNext : Fin n → EuclideanSpace ℝ (Fin d)) (xLdmOut : Fin m → X)
    (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (reconstructionObjective H₁ xOut xNext xLdmOut lam) Set.univ
      (reconstructionEstimator H₁ xOut xNext xLdmOut lam) := by
  intro M _
  change reconstructionObjective H₁ xOut xNext xLdmOut lam
      (reconstructionEstimator H₁ xOut xNext xLdmOut lam) ≤
    reconstructionObjective H₁ xOut xNext xLdmOut lam M
  rw [reconstructionObjective_eq_add H₁ xOut xNext xLdmOut hn hlam M]
  have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ p : Fin d, ∑ i : Fin n,
      (((M - reconstructionEstimator H₁ xOut xNext xLdmOut lam) *
        (cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv *
          outSampleKernelMatrix H₁ xOut xLdmOut)) p i) ^ 2 :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ lam * ∑ p : Fin d, ∑ q : Fin m,
      ((M - reconstructionEstimator H₁ xOut xNext xLdmOut lam) p q) ^ 2 :=
    mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- **Uniqueness of the state-reconstruction minimizer:**
for `0 < n` and `0 < lam`, any `M` with objective at most that of `reconstructionEstimator`
equals `reconstructionEstimator`. -/
theorem eq_reconstructionEstimator_of_reconstructionObjective_le (xOut : Fin n → X)
    (xNext : Fin n → EuclideanSpace ℝ (Fin d)) (xLdmOut : Fin m → X)
    (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) {M : Matrix (Fin d) (Fin m) ℝ}
    (hle : reconstructionObjective H₁ xOut xNext xLdmOut lam M ≤
      reconstructionObjective H₁ xOut xNext xLdmOut lam
        (reconstructionEstimator H₁ xOut xNext xLdmOut lam)) :
    M = reconstructionEstimator H₁ xOut xNext xLdmOut lam := by
  rw [reconstructionObjective_eq_add H₁ xOut xNext xLdmOut hn hlam M] at hle
  set C := reconstructionEstimator H₁ xOut xNext xLdmOut lam
  have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ p : Fin d, ∑ i : Fin n,
      (((M - C) * (cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv *
        outSampleKernelMatrix H₁ xOut xLdmOut)) p i) ^ 2 :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ lam * ∑ p : Fin d, ∑ q : Fin m, (M p q - C p q) ^ 2 :=
    mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsub_eq : (∑ p : Fin d, ∑ q : Fin m, ((M - C) p q) ^ 2) =
      ∑ p : Fin d, ∑ q : Fin m, (M p q - C p q) ^ 2 := rfl
  rw [hsub_eq] at hle
  have hsum0 : ∑ p : Fin d, ∑ q : Fin m, (M p q - C p q) ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : lam * ∑ p : Fin d, ∑ q : Fin m, (M p q - C p q) ^ 2 = 0)
      ).resolve_left hlam.ne'
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    fun p _ ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg (M p q - C p q)).mp hsum0
  ext p q
  have hp := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ sq_nonneg (M p q - C p q)).mp
    (hall p (Finset.mem_univ p)) q (Finset.mem_univ q)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)

/-- **Unconditional computable formula for `C` (`document.tex:1099–1100` with Moore–Penrose
pseudoinverse):**
`C = X_{+1} K_{nm,out} (K_{mn,out} K_{nm,out} + λ n K_{m,out})^\dagger K_{m,out}^{1/2}`. -/
theorem reconstructionEstimator_eq_pinv (xOut : Fin n → X)
    (xNext : Fin n → EuclideanSpace ℝ (Fin d)) (xLdmOut : Fin m → X)
    (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    reconstructionEstimator H₁ xOut xNext xLdmOut lam =
      stateOutputMatrix xNext * sampleOutKernelMatrix H₁ xOut xLdmOut *
        (outSampleKernelMatrix H₁ xOut xLdmOut * sampleOutKernelMatrix H₁ xOut xLdmOut +
          (lam * n) • outKernelMatrix H₁ xLdmOut).pinv *
        cfc Real.sqrt (outKernelMatrix H₁ xLdmOut) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set K := outKernelMatrix H₁ xLdmOut
  have hK : K.PosSemidef := posSemidef_outKernelMatrix H₁ xLdmOut
  set S₀ := cfc Real.sqrt K.pinv
  set Kmn := outSampleKernelMatrix H₁ xOut xLdmOut
  set Knm := sampleOutKernelMatrix H₁ xOut xLdmOut
  have hB : (Kmn * Knm).PosSemidef := by
    have htr : Kmn = Knm.conjTranspose := by
      dsimp only [Kmn, Knm]
      ext j i; rw [Matrix.conjTranspose_apply, star_trivial, outSampleKernelMatrix_def,
        Matrix.transpose_apply]
    rw [htr]; exact Matrix.posSemidef_conjTranspose_mul_self Knm
  have hPB : (K * K.pinv) * (Kmn * Knm) = Kmn * Knm := by
    rw [← Matrix.mul_assoc]
    have hPKmn : (K * K.pinv) * Kmn = Kmn := by
      dsimp only [K, Kmn]; rw [outSampleKernelMatrix_eq_of]
      exact mul_pinv_mul_crossKernel H₁ xLdmOut xOut
    rw [hPKmn]
  obtain ⟨-, -, hrhs⟩ := pinv_add_smul_sq_of_proj (mul_pos hlam hnR)
    (posSemidef_cfc_sqrt K).isHermitian (posSemidef_cfc_sqrt K.pinv).isHermitian
    (Matrix.isHermitian_mul_pinv K) (cfc_sqrt_mul_cfc_sqrt_pinv hK) (cfc_sqrt_pinv_mul_cfc_sqrt hK)
    (mul_pinv_mul_cfc_sqrt hK) (mul_pinv_mul_cfc_sqrt_pinv hK) hB hPB
  rw [cfc_sqrt_mul_self_of_posSemidef hK] at hrhs
  have hZt : (S₀ * Kmn).transpose = Knm * S₀ := by
    dsimp only [Kmn, Knm, S₀]
    rw [Matrix.transpose_mul, outSampleKernelMatrix_def, Matrix.transpose_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, (posSemidef_cfc_sqrt K.pinv).isHermitian.eq]
  rw [reconstructionEstimator_def]
  change stateOutputMatrix xNext * (S₀ * Kmn).transpose *
      ((S₀ * Kmn) * (S₀ * Kmn).transpose + (lam * n) • 1)⁻¹ = _
  rw [Matrix.mul_assoc (stateOutputMatrix xNext * Knm), hrhs, hZt]
  simp only [Matrix.mul_assoc]
  dsimp only [Kmn, Knm, S₀, K]

/-- **Appendix D computable nonsingular-inverse formula for `C` (`document.tex:1099–1100`):**
when `K_{m,out}` is positive definite, `K_{mn,out} K_{nm,out} + λ n K_{m,out}` is invertible and
`C = X_{+1} K_{nm,out} (K_{mn,out} K_{nm,out} + λ n K_{m,out})⁻¹ K_{m,out}^{1/2}`. -/
theorem reconstructionEstimator_eq_inv (xOut : Fin n → X)
    (xNext : Fin n → EuclideanSpace ℝ (Fin d)) (xLdmOut : Fin m → X)
    (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) (hKpos : (outKernelMatrix H₁ xLdmOut).PosDef) :
    reconstructionEstimator H₁ xOut xNext xLdmOut lam =
      stateOutputMatrix xNext * sampleOutKernelMatrix H₁ xOut xLdmOut *
        (outSampleKernelMatrix H₁ xOut xLdmOut * sampleOutKernelMatrix H₁ xOut xLdmOut +
          (lam * n) • outKernelMatrix H₁ xLdmOut)⁻¹ *
        cfc Real.sqrt (outKernelMatrix H₁ xLdmOut) := by
  rw [reconstructionEstimator_eq_pinv H₁ xOut xNext xLdmOut hn hlam]
  have hB : (outSampleKernelMatrix H₁ xOut xLdmOut *
      sampleOutKernelMatrix H₁ xOut xLdmOut).PosSemidef := by
    have htr : outSampleKernelMatrix H₁ xOut xLdmOut =
        (sampleOutKernelMatrix H₁ xOut xLdmOut).conjTranspose := by
      ext j i; rw [Matrix.conjTranspose_apply, star_trivial, outSampleKernelMatrix_def,
        Matrix.transpose_apply]
    rw [htr]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hMpos : (outSampleKernelMatrix H₁ xOut xLdmOut * sampleOutKernelMatrix H₁ xOut xLdmOut +
      (lam * n) • outKernelMatrix H₁ xLdmOut).PosDef := by
    rw [add_comm]; exact (hKpos.smul (mul_pos hlam (Nat.cast_pos.mpr hn))).add_posSemidef hB
  rw [Matrix.IsUnit.pinv_eq_inv hMpos.isUnit]

end ComputableExpressions

end Papers.arxiv_2403_02811.NystromVector
