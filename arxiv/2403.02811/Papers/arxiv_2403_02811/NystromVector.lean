module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Caldarelli, Antoine Chatalic, Adrià
   Colomé, Cesare Molinari, Carlos Ocampo-Martinez, Carme Torras, Lorenzo Rosasco, "Linear
   quadratic control of nonlinear systems with Koopman operator learning and the Nyström
   method", arXiv:2403.02811, https://arxiv.org/abs/2403.02811v4, DOI:
   https://doi.org/10.1016/j.automatica.2025.112302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2403_02811.KoopmanSystem
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Vector-Valued Nyström Dynamics and Landmark Basis Partial Isometry

Formalizes Section 3.3 (`document.tex`, lines 434–471 and
1032–1044) of Caldarelli, Chatalic, Colomé, Molinari, Ocampo-Martinez, Torras, and Rosasco,
*Linear quadratic control of nonlinear systems with Koopman operator learning and the Nyström
method* (`arXiv:2403.02811`), on arbitrary complete real Hilbert spaces `H₁` and `U`.

## Main declarations

- `outLandmarkEvalOp`, `inLandmarkEvalOp`: landmark evaluation operators `S̃_out` and `S̃_in`,
  their explicit adjoints, and range characterization onto
  `ℋ_out` and `ℋ_in`.
- `outKernelMatrix`, `inKernelMatrix`: positive semidefinite landmark Gram matrices `K_{m,out}` and
  `K_{m,in}`.
- `outBasisOp`: Nyström partial isometry `U_{out,x} = S̃_out^* (K_{m,out}^\dagger)^{1/2}` and
  its projection identity `outBasisOp_comp_adjoint` (`U_{out,x} ∘L U_{out,x}^* = Π_{out,x}`).
- `nystromVecTrajectory`, `outBasisOp_nystromVecTrajectory_eq`,
  `nystromVecTrajectory_eq_adjoint_nystromTrajectory`: finite-dimensional Nyström vector
  trajectory `z̃vec_t ∈ ℝ^m`.

## Source correspondence

*  (`document.tex`, line 442):
  `Papers.arxiv_2403_02811.NystromVector.outLandmarkEvalOp`.
* `U_{out,x} U_{out,x}^* = Π_{out,x}` (`document.tex`, line 446):
  `Papers.arxiv_2403_02811.NystromVector.outBasisOp`,
  `Papers.arxiv_2403_02811.NystromVector.outBasisOp_comp_adjoint`.
* , ,
   (`document.tex`, lines 453–465):
  `Papers.arxiv_2403_02811.NystromVector.nystromVecTrajectory`,
  `Papers.arxiv_2403_02811.NystromVector.outBasisOp_nystromVecTrajectory_eq`.
-/

public section
noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2403_02811.NystromVector

open Papers.arxiv_2403_02811.KoopmanSystem

/-! ### Section 3.3 Vector-Valued Nyström Representation -/

section VectorDynamics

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

private lemma posSemidef_pinv_of_posSemidef {ι : Type*} [Fintype ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    K.pinv.PosSemidef := by
  classical
  rw [eq_covariancePseudoInverse_pinv hK]
  exact Matrix.posSemidef_covariancePseudoInverse K

private lemma commute_pinv_of_posSemidef {ι : Type*} [Fintype ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    K * K.pinv = K.pinv * K := by
  classical
  rw [eq_covariancePseudoInverse_pinv hK]
  exact K.commute_covariancePseudoInverse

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

variable (H₁ : Type*) {X : Type*} {m : ℕ}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]

private lemma kernel_apply_one_comm (x y : X) :
    RKHS.kernel H₁ x y (1 : ℝ) = RKHS.kernel H₁ y x (1 : ℝ) := by
  rw [← inner_featureMap_featureMap H₁, real_inner_comm, inner_featureMap_featureMap H₁]

omit [CompleteSpace H₁] in
/-- Output Nyström landmark evaluation operator
`S̃_out : H₁ →L[ℝ] ℝ^m`, `(S̃_out g)_i = g(x̃_i^out)` (,
`document.tex:442`). -/
def outLandmarkEvalOp (xLdmOut : Fin m → X) : H₁ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i : Fin m ↦ RKHS.eval H₁ (xLdmOut i)

omit [CompleteSpace H₁] in
theorem outLandmarkEvalOp_def (xLdmOut : Fin m → X) :
    outLandmarkEvalOp H₁ xLdmOut =
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun i : Fin m ↦ RKHS.eval H₁ (xLdmOut i) := by
  rw [outLandmarkEvalOp]

omit [CompleteSpace H₁] in
@[simp, grind =]
theorem outLandmarkEvalOp_apply (xLdmOut : Fin m → X) (g : H₁) (i : Fin m) :
    outLandmarkEvalOp H₁ xLdmOut g i = g (xLdmOut i) := by
  rw [outLandmarkEvalOp]; simp

/-- Explicit adjoint formula `S̃_out^* v = ∑_i v_i ψ(x̃_i^out)`. -/
theorem outLandmarkEvalOp_adjoint_apply (xLdmOut : Fin m → X)
    (v : EuclideanSpace ℝ (Fin m)) :
    (outLandmarkEvalOp H₁ xLdmOut).adjoint v =
      ∑ i : Fin m, v i • featureMap H₁ (xLdmOut i) := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, outLandmarkEvalOp_apply, sum_inner,
    inner_smul_left, RCLike.conj_to_real, featureMap_inner]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The range of `S̃_out^*` is the output landmark subspace `ℋ_out`. -/
theorem range_outLandmarkEvalOp_adjoint (xLdmOut : Fin m → X) :
    LinearMap.range (outLandmarkEvalOp H₁ xLdmOut).adjoint.toLinearMap =
      outLandmarkSubmodule H₁ xLdmOut := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    change (outLandmarkEvalOp H₁ xLdmOut).adjoint v ∈ outLandmarkSubmodule H₁ xLdmOut
    rw [outLandmarkEvalOp_adjoint_apply, outLandmarkSubmodule_def]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [outLandmarkSubmodule_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨EuclideanSpace.single i 1, ?_⟩
    change (outLandmarkEvalOp H₁ xLdmOut).adjoint (EuclideanSpace.single i 1) =
      featureMap H₁ (xLdmOut i)
    rw [outLandmarkEvalOp_adjoint_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi

omit [CompleteSpace H₁] in
/-- Input Nyström landmark evaluation operator
`S̃_in : H₁ →L[ℝ] ℝ^m`, `(S̃_in g)_i = g(x̃_i^in)` (`document.tex:1042`). -/
def inLandmarkEvalOp (xLdmIn : Fin m → X) : H₁ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  outLandmarkEvalOp H₁ xLdmIn

omit [CompleteSpace H₁] in
theorem inLandmarkEvalOp_def (xLdmIn : Fin m → X) :
    inLandmarkEvalOp H₁ xLdmIn = outLandmarkEvalOp H₁ xLdmIn := by
  rw [inLandmarkEvalOp]

omit [CompleteSpace H₁] in
@[simp, grind =]
theorem inLandmarkEvalOp_apply (xLdmIn : Fin m → X) (g : H₁) (i : Fin m) :
    inLandmarkEvalOp H₁ xLdmIn g i = g (xLdmIn i) := by
  rw [inLandmarkEvalOp_def, outLandmarkEvalOp_apply]

/-- Explicit adjoint formula `S̃_in^* v = ∑_i v_i ψ(x̃_i^in)`. -/
theorem inLandmarkEvalOp_adjoint_apply (xLdmIn : Fin m → X)
    (v : EuclideanSpace ℝ (Fin m)) :
    (inLandmarkEvalOp H₁ xLdmIn).adjoint v =
      ∑ i : Fin m, v i • featureMap H₁ (xLdmIn i) := by
  rw [inLandmarkEvalOp_def, outLandmarkEvalOp_adjoint_apply]

/-- The range of `S̃_in^*` is the input landmark subspace `ℋ_in` (`document.tex:1044`). -/
theorem range_inLandmarkEvalOp_adjoint (xLdmIn : Fin m → X) :
    LinearMap.range (inLandmarkEvalOp H₁ xLdmIn).adjoint.toLinearMap =
      inLandmarkSubmodule H₁ xLdmIn := by
  rw [inLandmarkEvalOp_def, range_outLandmarkEvalOp_adjoint,
    outLandmarkSubmodule_def, inLandmarkSubmodule_def]

/-- Output landmark Gram matrix `K_{m,out} = S̃_out S̃_out^* ∈ ℝ^{m×m}` (`document.tex:445`). -/
def outKernelMatrix (xLdmOut : Fin m → X) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ RKHS.kernel H₁ (xLdmOut j) (xLdmOut i) (1 : ℝ)

theorem outKernelMatrix_def (xLdmOut : Fin m → X) :
    outKernelMatrix H₁ xLdmOut =
      Matrix.of fun i j ↦ RKHS.kernel H₁ (xLdmOut j) (xLdmOut i) (1 : ℝ) := by
  rw [outKernelMatrix]

@[simp, grind =]
theorem outKernelMatrix_apply (xLdmOut : Fin m → X) (i j : Fin m) :
    outKernelMatrix H₁ xLdmOut i j = RKHS.kernel H₁ (xLdmOut j) (xLdmOut i) (1 : ℝ) := by
  rw [outKernelMatrix, Matrix.of_apply]

/-- `K_{m,out}` represents `S̃_out ∘L S̃_out^*` on `EuclideanSpace ℝ (Fin m)`. -/
theorem toEuclideanLin_outKernelMatrix (xLdmOut : Fin m → X) :
    Matrix.toEuclideanLin (outKernelMatrix H₁ xLdmOut) =
      (outLandmarkEvalOp H₁ xLdmOut ∘L (outLandmarkEvalOp H₁ xLdmOut).adjoint).toLinearMap := by
  ext v i
  change ((outKernelMatrix H₁ xLdmOut).mulVec v.ofLp) i =
    outLandmarkEvalOp H₁ xLdmOut ((outLandmarkEvalOp H₁ xLdmOut).adjoint v) i
  rw [Matrix.mulVec, dotProduct, outLandmarkEvalOp_apply, outLandmarkEvalOp_adjoint_apply]
  have heval :
      (∑ j : Fin m, v j • featureMap H₁ (xLdmOut j)) (xLdmOut i) =
        ∑ j : Fin m, v j * featureMap H₁ (xLdmOut j) (xLdmOut i) := by
    rw [← RKHS.eval_apply (H := H₁) (xLdmOut i), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, RKHS.eval_apply, smul_eq_mul]
  rw [heval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [outKernelMatrix_apply, featureMap_apply, kernel_apply_one_comm H₁]; ring

/-- Positive semidefiniteness of `K_{m,out}`. -/
theorem posSemidef_outKernelMatrix (xLdmOut : Fin m → X) :
    (outKernelMatrix H₁ xLdmOut).PosSemidef := by
  have hsymm : (outKernelMatrix H₁ xLdmOut).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, outKernelMatrix_apply, outKernelMatrix_apply]
    exact kernel_apply_one_comm H₁ (xLdmOut i) (xLdmOut j)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun x ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
  have hmul :
      star x ⬝ᵥ (outKernelMatrix H₁ xLdmOut).mulVec x =
        ⟪v, outLandmarkEvalOp H₁ xLdmOut ((outLandmarkEvalOp H₁ xLdmOut).adjoint v)⟫_ℝ := by
    have hlin := congrArg WithLp.ofLp
      (LinearMap.congr_fun (toEuclideanLin_outKernelMatrix H₁ xLdmOut) v)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm _ (star v.ofLp)]
    exact congrArg (star x ⬝ᵥ ·) hlin
  rw [hmul, ← adjoint_inner_left]
  exact real_inner_self_nonneg

/-- Input landmark Gram matrix `K_{m,in} = S̃_in S̃_in^* ∈ ℝ^{m×m}` (`document.tex:1032`). -/
def inKernelMatrix (xLdmIn : Fin m → X) : Matrix (Fin m) (Fin m) ℝ :=
  outKernelMatrix H₁ xLdmIn

theorem inKernelMatrix_def (xLdmIn : Fin m → X) :
    inKernelMatrix H₁ xLdmIn = outKernelMatrix H₁ xLdmIn := by
  rw [inKernelMatrix]

@[simp, grind =]
theorem inKernelMatrix_apply (xLdmIn : Fin m → X) (i j : Fin m) :
    inKernelMatrix H₁ xLdmIn i j = RKHS.kernel H₁ (xLdmIn j) (xLdmIn i) (1 : ℝ) := by
  rw [inKernelMatrix_def, outKernelMatrix_apply]

theorem toEuclideanLin_inKernelMatrix (xLdmIn : Fin m → X) :
    Matrix.toEuclideanLin (inKernelMatrix H₁ xLdmIn) =
      (inLandmarkEvalOp H₁ xLdmIn ∘L (inLandmarkEvalOp H₁ xLdmIn).adjoint).toLinearMap := by
  rw [inKernelMatrix_def, inLandmarkEvalOp_def, toEuclideanLin_outKernelMatrix]

theorem posSemidef_inKernelMatrix (xLdmIn : Fin m → X) :
    (inKernelMatrix H₁ xLdmIn).PosSemidef := by
  rw [inKernelMatrix_def]; exact posSemidef_outKernelMatrix H₁ xLdmIn

/-- Nyström output partial isometry
`U_{out,x} = S̃_out^* (K_{m,out}^\dagger)^{1/2} : ℝ^m →L[ℝ] H₁` (`document.tex:446`). -/
def outBasisOp (xLdmOut : Fin m → X) : EuclideanSpace ℝ (Fin m) →L[ℝ] H₁ :=
  (outLandmarkEvalOp H₁ xLdmOut).adjoint ∘L
    (Matrix.toEuclideanLin (cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv)
      ).toContinuousLinearMap

theorem outBasisOp_def (xLdmOut : Fin m → X) :
    outBasisOp H₁ xLdmOut =
      (outLandmarkEvalOp H₁ xLdmOut).adjoint ∘L
        (Matrix.toEuclideanLin (cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv)
          ).toContinuousLinearMap := by
  rw [outBasisOp]

/-- Explicit adjoint formula `U_{out,x}^* = (K_{m,out}^\dagger)^{1/2} S̃_out`. -/
theorem outBasisOp_adjoint_eq (xLdmOut : Fin m → X) :
    (outBasisOp H₁ xLdmOut).adjoint =
      (Matrix.toEuclideanLin (cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv)
        ).toContinuousLinearMap ∘L
      outLandmarkEvalOp H₁ xLdmOut := by
  have hsymm := (posSemidef_cfc_sqrt (outKernelMatrix H₁ xLdmOut).pinv).isHermitian
  rw [outBasisOp_def, adjoint_comp, adjoint_toCLM_toEuclideanLin, hsymm, adjoint_adjoint]

private lemma evalOp_adjoint_comp_pinv_mul_eq_self (xLdm : Fin m → X) :
    (outLandmarkEvalOp H₁ xLdm).adjoint ∘L
      (Matrix.toEuclideanLin ((outKernelMatrix H₁ xLdm).pinv * outKernelMatrix H₁ xLdm)
        ).toContinuousLinearMap =
      (outLandmarkEvalOp H₁ xLdm).adjoint := by
  set K := outKernelMatrix H₁ xLdm
  set S_op := outLandmarkEvalOp H₁ xLdm
  refine ContinuousLinearMap.ext fun v ↦ ?_
  set u := (Matrix.toEuclideanLin (K.pinv * K - 1)).toContinuousLinearMap v
  have hKu : (Matrix.toEuclideanLin K).toContinuousLinearMap u = 0 := by
    dsimp only [u]
    rw [← comp_apply, ← toCLM_comp, ← toEuclideanLin_mul, mul_sub, mul_one, ← mul_assoc,
      Matrix.mul_pinv_mul_self K, sub_self, map_zero, map_zero, zero_apply]
  have hSSu : S_op (S_op.adjoint u) = (Matrix.toEuclideanLin K).toContinuousLinearMap u :=
    (LinearMap.congr_fun (toEuclideanLin_outKernelMatrix H₁ xLdm) u).symm
  have hnorm0 : ⟪S_op.adjoint u, S_op.adjoint u⟫_ℝ = 0 := by
    rw [adjoint_inner_left, hSSu, hKu, inner_zero_right]
  have hu0 : S_op.adjoint u = 0 := inner_self_eq_zero.mp hnorm0
  dsimp only [u] at hu0
  have h1 : (Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ)).toContinuousLinearMap = 1 := by
    ext x i; change ((1 : Matrix (Fin m) (Fin m) ℝ).mulVec x.ofLp) i = x i
    rw [Matrix.one_mulVec]
  rw [map_sub, map_sub, h1, sub_apply, map_sub, one_apply_eq_self, sub_eq_zero] at hu0
  exact hu0

/-- **Fundamental Nyström partial-isometry identity (`document.tex:446`):**
`U_{out,x} ∘L U_{out,x}^* = Π_{out,x}`. -/
theorem outBasisOp_comp_adjoint (xLdmOut : Fin m → X) :
    outBasisOp H₁ xLdmOut ∘L (outBasisOp H₁ xLdmOut).adjoint = outStateProj H₁ xLdmOut := by
  have hKpinv := posSemidef_pinv_of_posSemidef (posSemidef_outKernelMatrix H₁ xLdmOut)
  set K := outKernelMatrix H₁ xLdmOut
  set S_op := outLandmarkEvalOp H₁ xLdmOut
  have hprod :
      outBasisOp H₁ xLdmOut ∘L (outBasisOp H₁ xLdmOut).adjoint =
        S_op.adjoint ∘L (Matrix.toEuclideanLin K.pinv).toContinuousLinearMap ∘L S_op := by
    rw [outBasisOp_adjoint_eq, outBasisOp_def]
    rw [show (S_op.adjoint ∘L (Matrix.toEuclideanLin (cfc Real.sqrt K.pinv)
          ).toContinuousLinearMap) ∘L ((Matrix.toEuclideanLin (cfc Real.sqrt K.pinv)
          ).toContinuousLinearMap ∘L S_op) =
        S_op.adjoint ∘L ((Matrix.toEuclideanLin (cfc Real.sqrt K.pinv)).toContinuousLinearMap ∘L
          (Matrix.toEuclideanLin (cfc Real.sqrt K.pinv)).toContinuousLinearMap) ∘L S_op from
      ContinuousLinearMap.ext fun _ ↦ rfl]
    rw [← toCLM_comp, ← toEuclideanLin_mul, cfc_sqrt_mul_self_of_posSemidef hKpinv]
  rw [hprod]
  refine ContinuousLinearMap.ext fun z ↦ ?_
  set z_par := outStateProj H₁ xLdmOut z
  set z_perp := z - z_par
  have hmem : z_par ∈ outLandmarkSubmodule H₁ xLdmOut := outStateProj_apply_mem H₁ xLdmOut z
  rw [← range_outLandmarkEvalOp_adjoint H₁ xLdmOut] at hmem
  obtain ⟨v, hv⟩ := hmem
  have hv' : S_op.adjoint v = z_par := hv
  have hSSv : S_op (S_op.adjoint v) = (Matrix.toEuclideanLin K).toContinuousLinearMap v :=
    (LinearMap.congr_fun (toEuclideanLin_outKernelMatrix H₁ xLdmOut) v).symm
  have h_on_par :
      (S_op.adjoint ∘L (Matrix.toEuclideanLin K.pinv).toContinuousLinearMap ∘L S_op) z_par =
        z_par := by
    calc (S_op.adjoint ∘L (Matrix.toEuclideanLin K.pinv).toContinuousLinearMap ∘L S_op) z_par
        = S_op.adjoint ((Matrix.toEuclideanLin K.pinv).toContinuousLinearMap
            (S_op (S_op.adjoint v))) := by rw [← hv', comp_apply, comp_apply]
      _ = S_op.adjoint ((Matrix.toEuclideanLin K.pinv).toContinuousLinearMap
            ((Matrix.toEuclideanLin K).toContinuousLinearMap v)) := by rw [hSSv]
      _ = (S_op.adjoint ∘L (Matrix.toEuclideanLin (K.pinv * K)).toContinuousLinearMap) v := by
            rw [toEuclideanLin_mul, toCLM_comp]; rfl
      _ = S_op.adjoint v := by
            rw [evalOp_adjoint_comp_pinv_mul_eq_self H₁ xLdmOut]
      _ = z_par := hv'
  have h_on_perp : S_op z_perp = 0 := by
    ext i
    rw [PiLp.zero_apply, outLandmarkEvalOp_apply, ← inner_featureMap z_perp (xLdmOut i)]
    have hP_adj : (outStateProj H₁ xLdmOut).adjoint = outStateProj H₁ xLdmOut := by
      rw [← star_eq_adjoint, (isSelfAdjoint_outStateProj H₁ xLdmOut).star_eq]
    have hinner :
        ⟪outStateProj H₁ xLdmOut z, featureMap H₁ (xLdmOut i)⟫_ℝ =
          ⟪z, featureMap H₁ (xLdmOut i)⟫_ℝ := by
      conv_lhs => rw [← hP_adj]
      rw [adjoint_inner_left, outStateProj_featureMap_eq_self H₁ xLdmOut i]
    dsimp only [z_perp, z_par]
    rw [inner_sub_left, hinner, sub_self]
  conv_lhs => rw [show z = z_par + z_perp by dsimp only [z_perp]; abel]
  rw [map_add, h_on_par, comp_apply, comp_apply, h_on_perp, map_zero, map_zero, add_zero]

theorem outStateProj_comp_outBasisOp (xLdmOut : Fin m → X) :
    outStateProj H₁ xLdmOut ∘L outBasisOp H₁ xLdmOut = outBasisOp H₁ xLdmOut := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [comp_apply, outStateProj_def, Submodule.starProjection_eq_self_iff,
    ← range_outLandmarkEvalOp_adjoint H₁ xLdmOut, outBasisOp_def, comp_apply]
  exact ⟨_, rfl⟩

theorem outBasisOp_adjoint_comp_outStateProj (xLdmOut : Fin m → X) :
    (outBasisOp H₁ xLdmOut).adjoint ∘L outStateProj H₁ xLdmOut =
      (outBasisOp H₁ xLdmOut).adjoint := by
  have h := congrArg ContinuousLinearMap.adjoint (outStateProj_comp_outBasisOp H₁ xLdmOut)
  have hP_adj : (outStateProj H₁ xLdmOut).adjoint = outStateProj H₁ xLdmOut := by
    rw [← star_eq_adjoint, (isSelfAdjoint_outStateProj H₁ xLdmOut).star_eq]
  rwa [adjoint_comp, hP_adj] at h

theorem outBasisOp_adjoint_comp_self_comp_adjoint (xLdmOut : Fin m → X) :
    (outBasisOp H₁ xLdmOut).adjoint ∘L outBasisOp H₁ xLdmOut ∘L
      (outBasisOp H₁ xLdmOut).adjoint = (outBasisOp H₁ xLdmOut).adjoint := by
  rw [outBasisOp_comp_adjoint, outBasisOp_adjoint_comp_outStateProj]

theorem outBasisOp_comp_cfc_sqrt_eq_adjoint_evalOp (xLdmOut : Fin m → X) :
    outBasisOp H₁ xLdmOut ∘L
      (Matrix.toEuclideanLin (cfc Real.sqrt (outKernelMatrix H₁ xLdmOut))).toContinuousLinearMap =
      (outLandmarkEvalOp H₁ xLdmOut).adjoint := by
  have hK := posSemidef_outKernelMatrix H₁ xLdmOut
  rw [outBasisOp_def, comp_assoc, ← toCLM_comp, ← toEuclideanLin_mul,
    cfc_sqrt_pinv_mul_cfc_sqrt hK, commute_pinv_of_posSemidef hK,
    evalOp_adjoint_comp_pinv_mul_eq_self H₁ xLdmOut]

/-- Equality of output and input orthogonal projections on the same landmark tuple. -/
theorem outStateProj_eq_inStateProj (xLdm : Fin m → X) :
    outStateProj H₁ xLdm = inStateProj H₁ xLdm := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  set d := outStateProj H₁ xLdm z - inStateProj H₁ xLdm z
  have hd_in_sub : d ∈ inLandmarkSubmodule H₁ xLdm := by
    have h1 : outStateProj H₁ xLdm z ∈ inLandmarkSubmodule H₁ xLdm := by
      have h := outStateProj_apply_mem H₁ xLdm z
      rwa [outLandmarkSubmodule_def, ← inLandmarkSubmodule_def] at h
    exact Submodule.sub_mem _ h1 (inStateProj_apply_mem H₁ xLdm z)
  have hd_out_sub : d ∈ outLandmarkSubmodule H₁ xLdm := by
    rwa [outLandmarkSubmodule_def, ← inLandmarkSubmodule_def]
  have hd_out : outStateProj H₁ xLdm d = d := by
    rwa [outStateProj_def, Submodule.starProjection_eq_self_iff]
  have hd_in : inStateProj H₁ xLdm d = d := by
    rwa [inStateProj_def, Submodule.starProjection_eq_self_iff]
  have hPout_adj : (outStateProj H₁ xLdm).adjoint = outStateProj H₁ xLdm := by
    rw [← star_eq_adjoint, (isSelfAdjoint_outStateProj H₁ xLdm).star_eq]
  have hPin_adj : (inStateProj H₁ xLdm).adjoint = inStateProj H₁ xLdm := by
    rw [← star_eq_adjoint, (isSelfAdjoint_inStateProj H₁ xLdm).star_eq]
  have hi1 : ⟪d, outStateProj H₁ xLdm z⟫_ℝ = ⟪d, z⟫_ℝ := by
    rw [← adjoint_inner_left, hPout_adj, hd_out]
  have hi2 : ⟪d, inStateProj H₁ xLdm z⟫_ℝ = ⟪d, z⟫_ℝ := by
    rw [← adjoint_inner_left, hPin_adj, hd_in]
  have hnorm0 : ⟪d, d⟫_ℝ = 0 := by
    calc ⟪d, d⟫_ℝ
        = ⟪d, outStateProj H₁ xLdm z⟫_ℝ - ⟪d, inStateProj H₁ xLdm z⟫_ℝ := inner_sub_right d _ _
      _ = ⟪d, z⟫_ℝ - ⟪d, z⟫_ℝ := by rw [hi1, hi2]
      _ = 0 := sub_self _
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm0)

variable {U : Type*} {n : ℕ} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Finite-dimensional Nyström vector trajectory `z̃vec_t ∈ ℝ^m`:
`z̃vec_0 = U_{out,x}^* ψ(x_0)`,
`z̃vec_{t+1} = U_{out,x}^* G̃ (U_{out,x} z̃vec_t, u_t)`. -/
def nystromVecTrajectory (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (x₀ : X) (u : ℕ → U) :
    ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => (outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ x₀)
  | t + 1 => (outBasisOp H₁ xLdmOut).adjoint
      (nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
        (WithLp.toLp 2
          (outBasisOp H₁ xLdmOut
            (nystromVecTrajectory xIn xOut uIn xLdmIn xLdmOut γ x₀ u t), u t)))

@[simp, grind =]
theorem nystromVecTrajectory_zero (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (x₀ : X) (u : ℕ → U) :
    nystromVecTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u 0 =
      (outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ x₀) := by
  rw [nystromVecTrajectory]

@[simp, grind =]
theorem nystromVecTrajectory_succ (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (x₀ : X) (u : ℕ → U) (t : ℕ) :
    nystromVecTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u (t + 1) =
      (outBasisOp H₁ xLdmOut).adjoint
        (nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
          (WithLp.toLp 2
            (outBasisOp H₁ xLdmOut
              (nystromVecTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t), u t))) := by
  rw [nystromVecTrajectory]

/-- **Equivalence of functional and vector-valued Nyström dynamics
(, `document.tex:462–466`):**
for all `t : ℕ`, `U_{out,x} z̃vec_t = z̃_t`. -/
theorem outBasisOp_nystromVecTrajectory_eq (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (x₀ : X) (u : ℕ → U) (t : ℕ) :
    outBasisOp H₁ xLdmOut
      (nystromVecTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t) =
      nystromTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t := by
  induction t with
  | zero =>
    rw [nystromVecTrajectory_zero, nystromTrajectory_zero, ← comp_apply, outBasisOp_comp_adjoint]
  | succ t ih =>
    rw [nystromVecTrajectory_succ, ih, ← nystromTrajectory_succ, ← comp_apply,
      outBasisOp_comp_adjoint, outStateProj_def, Submodule.starProjection_eq_self_iff]
    exact nystromTrajectory_mem_outLandmarkSubmodule H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u (t + 1)

/-- Coordinate recovery `z̃vec_t = U_{out,x}^* z̃_t` at every time step `t : ℕ`. -/
theorem nystromVecTrajectory_eq_adjoint_nystromTrajectory (xIn xOut : Fin n → X)
    (uIn : Fin n → U) (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (x₀ : X) (u : ℕ → U) (t : ℕ) :
    nystromVecTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t =
      (outBasisOp H₁ xLdmOut).adjoint
        (nystromTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t) := by
  cases t with
  | zero =>
    rw [nystromVecTrajectory_zero, nystromTrajectory_zero, ← comp_apply,
      outBasisOp_adjoint_comp_outStateProj]
  | succ t =>
    rw [nystromVecTrajectory_succ, outBasisOp_nystromVecTrajectory_eq, nystromTrajectory_succ]

end VectorDynamics

end Papers.arxiv_2403_02811.NystromVector
