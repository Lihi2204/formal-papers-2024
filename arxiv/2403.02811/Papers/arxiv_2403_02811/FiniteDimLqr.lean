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

public import Papers.arxiv_2403_02811.InfiniteDimLqr
public import Papers.arxiv_2403_02811.NystromVector

/-!
# Finite-Dimensional Nyström LQR Equivalence and State-Feedback Control Policy

Formalizes Section 4 (`document.tex`, lines 503–536) of Caldarelli,
Chatalic, Colomé, Molinari, Ocampo-Martinez, Torras, and Rosasco, *Linear quadratic control of
nonlinear systems with Koopman operator learning and the Nyström method* (`arXiv:2403.02811`),
on arbitrary complete real Hilbert spaces `H₁` and `U`.

## Main declarations

- `nystromStateCostOp`, `nystromStateCostOp_eq_evalOp`, `nonneg_nystromStateCostOp`:
  reduced `m × m` state-cost operator `Q̃ = U_{out,x}^* Q U_{out,x}`.
- `nystromVecStateOp`, `nystromVecCtrlOpB`, `nystromVecTrajectory_succ_eq_affine`:
  reduced linear state-space model `(Ã_vec, B̃_vec)` on `ℝ^m`.
- `openLoop_stageCost_nystromVec_eq`, `openLoop_sum_stageCost_nystromVec_eq`,
  `openLoop_tsum_stageCost_nystromVec_eq`: exact equivalence of open-loop stage costs,
  finite-horizon sums, and infinite-horizon objectives between
   and
  .
- `closedLoop_nystromVec_pow_eq`, `lqrObjective_nystromVec_eq`,
  `lqrObjective_nystromVec_eq_of_vecGain`, `isMinOn_openLoop_nystromVec_riccatiGain`:
  intertwining of closed-loop powers and equivalence of optimal feedback gains `K̃ ∘L U_{out,x}`.
- `nystromFeedbackPolicy`, `nystromFeedbackPolicy_eq_vec`: closed-loop nonlinear state-feedback
  control law `u_k = K̃ Π_{out,x} ψ(x_k)`.

## Source correspondence

*  (`document.tex`, line 514):
  `Papers.arxiv_2403_02811.NystromVector.nystromStateCostOp`,
  `Papers.arxiv_2403_02811.NystromVector.nystromStateCostOp_eq_evalOp`.
*  vs
   (`document.tex`, lines 506–532):
  `Papers.arxiv_2403_02811.NystromVector.openLoop_stageCost_nystromVec_eq`,
  `Papers.arxiv_2403_02811.NystromVector.lqrObjective_nystromVec_eq`,
  `Papers.arxiv_2403_02811.NystromVector.isMinOn_openLoop_nystromVec_riccatiGain`.
*  (`document.tex`, line 534):
  `Papers.arxiv_2403_02811.NystromVector.nystromFeedbackPolicy`,
  `Papers.arxiv_2403_02811.NystromVector.nystromFeedbackPolicy_eq_vec`.
-/

public section
noncomputable section

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_02811.NystromVector

open Papers.arxiv_2403_02811.KoopmanSystem
open Papers.arxiv_2403_02811.KoopmanLQR

/-! ### Section 4 Finite-Dimensional LQR Equivalence -/

section FiniteDimensionalLQR

variable (H₁ : Type*) {X U : Type*} {n m : ℕ}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

omit [CompleteSpace U] in
/-- Reduced `m × m` state-cost operator `Q̃ = U_{out,x}^* Q U_{out,x}` (,
`document.tex:514`). -/
def nystromStateCostOp (xLdmOut : Fin m → X) (Q : H₁ →L[ℝ] H₁) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (outBasisOp H₁ xLdmOut).adjoint ∘L Q ∘L outBasisOp H₁ xLdmOut

omit [CompleteSpace U] in
theorem nystromStateCostOp_def (xLdmOut : Fin m → X) (Q : H₁ →L[ℝ] H₁) :
    nystromStateCostOp H₁ xLdmOut Q =
      (outBasisOp H₁ xLdmOut).adjoint ∘L Q ∘L outBasisOp H₁ xLdmOut := by
  rw [nystromStateCostOp]

omit [CompleteSpace U] in
/-- Explicit kernel-matrix factorization
`Q̃ = (K_{m,out}^\dagger)^{1/2} S̃_out Q S̃_out^* (K_{m,out}^\dagger)^{1/2}`
(, `document.tex:514`). -/
theorem nystromStateCostOp_eq_evalOp (xLdmOut : Fin m → X) (Q : H₁ →L[ℝ] H₁) :
    nystromStateCostOp H₁ xLdmOut Q =
      (Matrix.toEuclideanLin (cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv)
        ).toContinuousLinearMap ∘L
        outLandmarkEvalOp H₁ xLdmOut ∘L Q ∘L (outLandmarkEvalOp H₁ xLdmOut).adjoint ∘L
        (Matrix.toEuclideanLin (cfc Real.sqrt (outKernelMatrix H₁ xLdmOut).pinv)
          ).toContinuousLinearMap := by
  rw [nystromStateCostOp_def, outBasisOp_adjoint_eq, outBasisOp_def]
  ext v i; rfl

omit [CompleteSpace U] in
theorem isSelfAdjoint_nystromStateCostOp (xLdmOut : Fin m → X) {Q : H₁ →L[ℝ] H₁}
    (hQ : IsSelfAdjoint Q) :
    IsSelfAdjoint (nystromStateCostOp H₁ xLdmOut Q) := by
  have hQadj : Q.adjoint = Q := by rw [← star_eq_adjoint, hQ.star_eq]
  rw [IsSelfAdjoint, star_eq_adjoint, nystromStateCostOp_def,
    adjoint_comp (outBasisOp H₁ xLdmOut).adjoint (Q ∘L outBasisOp H₁ xLdmOut),
    adjoint_comp Q (outBasisOp H₁ xLdmOut), adjoint_adjoint, hQadj, comp_assoc]

omit [CompleteSpace U] in
theorem nonneg_nystromStateCostOp (xLdmOut : Fin m → X) {Q : H₁ →L[ℝ] H₁} (hQ : 0 ≤ Q) :
    0 ≤ nystromStateCostOp H₁ xLdmOut Q := by
  have hQpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hQ
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_nystromStateCostOp H₁ xLdmOut hQpos.isSelfAdjoint, fun v ↦ ?_⟩
  rw [reApplyInnerSelf_apply, RCLike.re_to_real, nystromStateCostOp_def, comp_apply, comp_apply,
    adjoint_inner_left, real_inner_comm]
  exact hQpos.inner_nonneg_right (outBasisOp H₁ xLdmOut v)

/-- Reduced finite-dimensional state operator `Ã_vec = U_{out,x}^* Ã U_{out,x} : ℝ^m →L[ℝ] ℝ^m`. -/
def nystromVecStateOp (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (outBasisOp H₁ xLdmOut).adjoint ∘L
    nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ ∘L outBasisOp H₁ xLdmOut

theorem nystromVecStateOp_def (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    nystromVecStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ =
      (outBasisOp H₁ xLdmOut).adjoint ∘L
        nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ ∘L outBasisOp H₁ xLdmOut := by
  rw [nystromVecStateOp]

/-- Reduced finite-dimensional control operator `B̃_vec = U_{out,x}^* B̃ : U →L[ℝ] ℝ^m`. -/
def nystromVecCtrlOpB (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    U →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (outBasisOp H₁ xLdmOut).adjoint ∘L nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ

theorem nystromVecCtrlOpB_def (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    nystromVecCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ =
      (outBasisOp H₁ xLdmOut).adjoint ∘L nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ := by
  rw [nystromVecCtrlOpB]

/-- Linear state-space recursion `z̃vec_{t+1} = Ã_vec z̃vec_t + B̃_vec u_t` on `ℝ^m`. -/
theorem nystromVecTrajectory_succ_eq_affine (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (x₀ : X) (u : ℕ → U) (t : ℕ) :
    nystromVecTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u (t + 1) =
      nystromVecStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
          (nystromVecTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t) +
        nystromVecCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ (u t) := by
  rw [nystromVecTrajectory_succ, nystromTransitionOp_apply_pair, map_add,
    nystromVecStateOp_def, nystromVecCtrlOpB_def]; rfl

/-- Identification of `nystromVecTrajectory` with `lqrTrajectory` of `(Ã_vec, B̃_vec)`. -/
theorem nystromVecTrajectory_eq_lqrTrajectory (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (x₀ : X) (u : ℕ → U) (t : ℕ) :
    nystromVecTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t =
      lqrTrajectory (nystromVecStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ)
        (nystromVecCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ)
        ((outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ x₀)) u t := by
  induction t with
  | zero => rw [nystromVecTrajectory_zero, lqrTrajectory_zero]
  | succ t ih =>
    rw [nystromVecTrajectory_succ_eq_affine, ih, lqrTrajectory_succ]

/-- Identification of `nystromTrajectory` with `lqrTrajectory` of `(Ã, B̃)`. -/
theorem nystromTrajectory_eq_lqrTrajectory (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (x₀ : X) (u : ℕ → U) (t : ℕ) :
    nystromTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t =
      lqrTrajectory (nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ)
        (nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ)
        (outStateProj H₁ xLdmOut (featureMap H₁ x₀)) u t := by
  induction t with
  | zero => rw [nystromTrajectory_zero, lqrTrajectory_zero]
  | succ t ih =>
    rw [nystromTrajectory_succ_eq_affine, ih, lqrTrajectory_succ]

/-- **Open-loop LQR stage-cost equivalence (
vs , `document.tex:506–523`):**
for any control sequence `u : ℕ → U` and every step `t : ℕ`,
`⟪z̃vec_t, Q̃ z̃vec_t⟫_{ℝ^m} + ⟪u_t, R u_t⟫_U = ⟪z̃_t, Q z̃_t⟫_{H₁} + ⟪u_t, R u_t⟫_U`. -/
theorem openLoop_stageCost_nystromVec_eq (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U)
    (x₀ : X) (u : ℕ → U) (t : ℕ) :
    ⟪nystromVecTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t,
      nystromStateCostOp H₁ xLdmOut Q
        (nystromVecTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t)⟫_ℝ +
      ⟪u t, R (u t)⟫_ℝ =
    ⟪nystromTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t,
      Q (nystromTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t)⟫_ℝ +
      ⟪u t, R (u t)⟫_ℝ := by
  rw [nystromStateCostOp_def, comp_apply, comp_apply, adjoint_inner_right,
    outBasisOp_nystromVecTrajectory_eq]

/-- Finite-horizon open-loop cost equality for every horizon `T : ℕ`. -/
theorem openLoop_sum_stageCost_nystromVec_eq (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U)
    (x₀ : X) (u : ℕ → U) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1),
      (⟪nystromVecTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t,
        nystromStateCostOp H₁ xLdmOut Q
          (nystromVecTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t)⟫_ℝ +
        ⟪u t, R (u t)⟫_ℝ) =
    ∑ t ∈ Finset.range (T + 1),
      (⟪nystromTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t,
        Q (nystromTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t)⟫_ℝ +
        ⟪u t, R (u t)⟫_ℝ) :=
  Finset.sum_congr rfl fun t _ ↦
    openLoop_stageCost_nystromVec_eq H₁ xIn xOut uIn xLdmIn xLdmOut γ Q R x₀ u t

/-- Infinite-horizon open-loop cost equality between the reduced `ℝ^m` LQR and the Nyström
infinite-dimensional LQR for every open-loop control sequence `u : ℕ → U`. -/
theorem openLoop_tsum_stageCost_nystromVec_eq (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U)
    (x₀ : X) (u : ℕ → U) :
    ∑' t : ℕ,
      (⟪lqrTrajectory (nystromVecStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ)
          (nystromVecCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ)
          ((outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ x₀)) u t,
        nystromStateCostOp H₁ xLdmOut Q
          (lqrTrajectory (nystromVecStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ)
            (nystromVecCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ)
            ((outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ x₀)) u t)⟫_ℝ +
        ⟪u t, R (u t)⟫_ℝ) =
    ∑' t : ℕ,
      (⟪lqrTrajectory (nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ)
          (nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ)
          (outStateProj H₁ xLdmOut (featureMap H₁ x₀)) u t,
        Q (lqrTrajectory (nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ)
          (nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ)
          (outStateProj H₁ xLdmOut (featureMap H₁ x₀)) u t)⟫_ℝ +
        ⟪u t, R (u t)⟫_ℝ) := by
  refine tsum_congr fun t ↦ ?_
  rw [← nystromVecTrajectory_eq_lqrTrajectory, ← nystromTrajectory_eq_lqrTrajectory]
  exact openLoop_stageCost_nystromVec_eq H₁ xIn xOut uIn xLdmIn xLdmOut γ Q R x₀ u t

private lemma outStateProj_comp_nystromStateOp (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    outStateProj H₁ xLdmOut ∘L nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ =
      nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ := by
  refine ContinuousLinearMap.ext fun _ ↦ ?_; rw [nystromStateOp_def]
  simpa only [comp_apply] using DFunLike.congr_fun (outStateProj_comp_self H₁ xLdmOut) _

private lemma outStateProj_comp_nystromCtrlOpB (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    outStateProj H₁ xLdmOut ∘L nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ =
      nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ := by
  refine ContinuousLinearMap.ext fun _ ↦ ?_; rw [nystromCtrlOpB_def]
  simpa only [comp_apply] using DFunLike.congr_fun (outStateProj_comp_self H₁ xLdmOut) _

/-- Intertwining `U_{out,x} (Ã_vec + B̃_vec (K̃ U_{out,x}))^i = (Ã + B̃ K̃)^i U_{out,x}` of
closed-loop iterates (`document.tex:525–532`). -/
theorem closedLoop_nystromVec_pow_eq (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (Ktilde : H₁ →L[ℝ] U) (i : ℕ) :
    outBasisOp H₁ xLdmOut ∘L
      ((nystromVecStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ +
        nystromVecCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ ∘L
          (Ktilde ∘L outBasisOp H₁ xLdmOut)) ^ i) =
      ((nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ +
        nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ ∘L Ktilde) ^ i) ∘L
        outBasisOp H₁ xLdmOut := by
  set Uop := outBasisOp H₁ xLdmOut
  set Ainf := nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
  set Binf := nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ
  set Linf := Ainf + Binf ∘L Ktilde
  set Lvec := nystromVecStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ +
    nystromVecCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ ∘L (Ktilde ∘L Uop)
  have h1 : Uop ∘L Lvec = Linf ∘L Uop := by
    have hPA := outStateProj_comp_nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
    have hPB := outStateProj_comp_nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ
    have hUU := outBasisOp_comp_adjoint H₁ xLdmOut
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hUU_A := DFunLike.congr_fun hUU (Ainf (Uop v))
    have hUU_B := DFunLike.congr_fun hUU (Binf (Ktilde (Uop v)))
    have hPA_v := DFunLike.congr_fun hPA (Uop v)
    have hPB_v := DFunLike.congr_fun hPB (Ktilde (Uop v))
    simp only [comp_apply] at hUU_A hUU_B hPA_v hPB_v; dsimp only [Lvec, Linf]
    rw [comp_apply, add_apply, map_add, nystromVecStateOp_def, nystromVecCtrlOpB_def]
    simp only [Uop, Ainf, Binf, comp_apply, add_apply] at hUU_A hUU_B hPA_v hPB_v ⊢
    rw [hUU_A, hUU_B, hPA_v, hPB_v]
  induction i with
  | zero => exact ContinuousLinearMap.ext fun _ ↦ rfl
  | succ i ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def Lvec,
      ContinuousLinearMap.mul_def Linf, ← comp_assoc, h1, comp_assoc, ih, ← comp_assoc]

/-- Closed-loop stage-cost equality at every step `i : ℕ` between `K̃` and `K̃ U_{out,x}`. -/
theorem lqrStageCost_nystromVec_eq (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U)
    (Ktilde : H₁ →L[ℝ] U) (x₀ : X) (i : ℕ) :
    lqrStageCost (nystromStateCostOp H₁ xLdmOut Q) R (Ktilde ∘L outBasisOp H₁ xLdmOut)
      (((nystromVecStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ +
        nystromVecCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ ∘L
          (Ktilde ∘L outBasisOp H₁ xLdmOut)) ^ i)
        ((outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ x₀))) =
    lqrStageCost Q R Ktilde
      (((nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ +
        nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ ∘L Ktilde) ^ i)
        (outStateProj H₁ xLdmOut (featureMap H₁ x₀))) := by
  have hint := DFunLike.congr_fun
    (closedLoop_nystromVec_pow_eq H₁ xIn xOut uIn xLdmIn xLdmOut γ Ktilde i)
    ((outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ x₀))
  have hinit := DFunLike.congr_fun (outBasisOp_comp_adjoint H₁ xLdmOut) (featureMap H₁ x₀)
  simp only [comp_apply] at hinit hint; rw [hinit] at hint
  rw [lqrStageCost_def, lqrStageCost_def, nystromStateCostOp_def]
  simp only [comp_apply]; rw [adjoint_inner_right, hint]

/-- **Infinite-horizon LQR equivalence ( vs
, `document.tex:524–532`):**
for every feedback gain `K̃ : H₁ →L[ℝ] U`, the reduced feedback gain
`K̃ ∘L U_{out,x} : ℝ^m →L[ℝ] U` achieves the exact same infinite-horizon `lqrObjective`. -/
theorem lqrObjective_nystromVec_eq (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U)
    (Ktilde : H₁ →L[ℝ] U) (x₀ : X) :
    lqrObjective (nystromVecStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ)
      (nystromVecCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ) (nystromStateCostOp H₁ xLdmOut Q) R
      (Ktilde ∘L outBasisOp H₁ xLdmOut) ((outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ x₀)) =
    lqrObjective (nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ)
      (nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ) Q R Ktilde
      (outStateProj H₁ xLdmOut (featureMap H₁ x₀)) := by
  rw [lqrObjective_def, lqrObjective_def]
  exact tsum_congr (lqrStageCost_nystromVec_eq H₁ xIn xOut uIn xLdmIn xLdmOut γ Q R Ktilde x₀)

/-- Converse gain correspondence: for any finite-dimensional feedback gain
`Kvec : ℝ^m →L[ℝ] U`, lifting to `Kvec ∘L U_{out,x}^* : H₁ →L[ℝ] U` achieves the exact same
infinite-horizon `lqrObjective` (`document.tex:524`). -/
theorem lqrObjective_nystromVec_eq_of_vecGain (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U)
    (Kvec : EuclideanSpace ℝ (Fin m) →L[ℝ] U) (x₀ : X) :
    lqrObjective (nystromVecStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ)
      (nystromVecCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ) (nystromStateCostOp H₁ xLdmOut Q) R
      Kvec ((outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ x₀)) =
    lqrObjective (nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ)
      (nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ) Q R
      (Kvec ∘L (outBasisOp H₁ xLdmOut).adjoint) (outStateProj H₁ xLdmOut (featureMap H₁ x₀)) := by
  rw [← lqrObjective_nystromVec_eq]
  set Uop := outBasisOp H₁ xLdmOut
  set Avec := nystromVecStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
  set Bvec := nystromVecCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ
  set Kproj := (Kvec ∘L Uop.adjoint) ∘L Uop
  have hU3 := outBasisOp_adjoint_comp_self_comp_adjoint H₁ xLdmOut
  have hpow (i : ℕ) :
      ((Avec + Bvec ∘L Kvec) ^ i) (Uop.adjoint (featureMap H₁ x₀)) =
        ((Avec + Bvec ∘L Kproj) ^ i) (Uop.adjoint (featureMap H₁ x₀)) ∧
      ∃ y : H₁, ((Avec + Bvec ∘L Kvec) ^ i) (Uop.adjoint (featureMap H₁ x₀)) = Uop.adjoint y := by
    induction i with
    | zero => exact ⟨rfl, ⟨featureMap H₁ x₀, rfl⟩⟩
    | succ i ih =>
      obtain ⟨heq, y, hy⟩ := ih
      have hKy : Kproj (Uop.adjoint y) = Kvec (Uop.adjoint y) := by
        have h3 := DFunLike.congr_fun hU3 y
        simp only [Uop, Kproj, comp_apply] at h3 ⊢; rw [h3]
      have hstep : ((Avec + Bvec ∘L Kvec) ^ (i + 1)) (Uop.adjoint (featureMap H₁ x₀)) =
          Avec (Uop.adjoint y) + Bvec (Kvec (Uop.adjoint y)) := by
        rw [pow_succ', mul_apply_eq_comp, hy, add_apply, comp_apply]
      have hstep2 : ((Avec + Bvec ∘L Kproj) ^ (i + 1)) (Uop.adjoint (featureMap H₁ x₀)) =
          Avec (Uop.adjoint y) + Bvec (Kvec (Uop.adjoint y)) := by
        rw [pow_succ', mul_apply_eq_comp, ← heq, hy, add_apply, comp_apply, hKy]
      refine ⟨hstep.trans hstep2.symm, ?_⟩
      rw [hstep]; dsimp only [Avec, Bvec]; rw [nystromVecStateOp_def, nystromVecCtrlOpB_def]
      exact ⟨nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ (Uop (Uop.adjoint y)) +
        nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ (Kvec (Uop.adjoint y)),
        (map_add Uop.adjoint _ _).symm⟩
  rw [lqrObjective_def, lqrObjective_def]; refine tsum_congr fun i ↦ ?_
  obtain ⟨heq, y, hy⟩ := hpow i
  have hKy : Kproj (Uop.adjoint y) = Kvec (Uop.adjoint y) := by
    have h3 := DFunLike.congr_fun hU3 y
    simp only [Uop, Kproj, comp_apply] at h3 ⊢; rw [h3]
  rw [← heq, hy, lqrStageCost_def, lqrStageCost_def, hKy]

/-- **Optimal reduced feedback control equivalence (`document.tex:524–532`):**
when `P̃` solves the Nyström DARE `riccatiOp Ã B̃ Q R P̃ = P̃` under `0 ≤ Q`, `μ • 1 ≤ R` (`0 < μ`),
and `IsDetectable Ã Q`, the reduced feedback gain `K̃ ∘L U_{out,x}` with
`K̃ = riccatiGain Ã B̃ R P̃` generates the exact same optimal control sequence and minimizes the
reduced finite-dimensional open-loop LQR objective over all admissible sequences `u : ℕ → U`, and
achieves minimal `lqrObjective` among all lifted stabilizing feedback gains `Kvec : ℝ^m →L[ℝ] U`. -/
theorem isMinOn_openLoop_nystromVec_riccatiGain (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) {Q Ptilde : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {μ : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hPtilde : 0 ≤ Ptilde)
    (hdare : riccatiOp (nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ)
      (nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ) Q R Ptilde = Ptilde)
    (hDet : IsDetectable (nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ) Q) (x₀ : X) :
    let Ainf := nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
    let Binf := nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ
    let Avec := nystromVecStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
    let Bvec := nystromVecCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ
    let Qvec := nystromStateCostOp H₁ xLdmOut Q
    let zVec₀ := (outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ x₀)
    let Ktilde := riccatiGain Ainf Binf R Ptilde
    let KvecStar := Ktilde ∘L outBasisOp H₁ xLdmOut
    let uStar : ℕ → U := fun i ↦ KvecStar (((Avec + Bvec ∘L KvecStar) ^ i) zVec₀)
    let J_vec : (ℕ → U) → ℝ := fun u ↦
      ∑' i : ℕ, (⟪lqrTrajectory Avec Bvec zVec₀ u i,
        Qvec (lqrTrajectory Avec Bvec zVec₀ u i)⟫_ℝ + ⟪u i, R (u i)⟫_ℝ)
    let adm_vec := {u : ℕ → U | Summable fun i : ℕ ↦
      ⟪lqrTrajectory Avec Bvec zVec₀ u i,
        Qvec (lqrTrajectory Avec Bvec zVec₀ u i)⟫_ℝ + ⟪u i, R (u i)⟫_ℝ}
    (∀ i : ℕ, uStar i = Ktilde (((Ainf + Binf ∘L Ktilde) ^ i)
      (outStateProj H₁ xLdmOut (featureMap H₁ x₀)))) ∧
      uStar ∈ adm_vec ∧
      J_vec uStar = lqrObjective Avec Bvec Qvec R KvecStar zVec₀ ∧
      IsMinOn J_vec adm_vec uStar ∧
      (∀ Kvec : EuclideanSpace ℝ (Fin m) →L[ℝ] U,
        gelfandRadius (Ainf + Binf ∘L (Kvec ∘L (outBasisOp H₁ xLdmOut).adjoint)) < 1 →
        lqrObjective Avec Bvec Qvec R KvecStar zVec₀ ≤
          lqrObjective Avec Bvec Qvec R Kvec zVec₀) := by
  intro Ainf Binf Avec Bvec Qvec zVec₀ Ktilde KvecStar uStar J_vec adm_vec
  have hUeq (i : ℕ) :
      outBasisOp H₁ xLdmOut (((Avec + Bvec ∘L KvecStar) ^ i) zVec₀) =
        ((Ainf + Binf ∘L Ktilde) ^ i) (outStateProj H₁ xLdmOut (featureMap H₁ x₀)) := by
    have hpow := DFunLike.congr_fun
      (closedLoop_nystromVec_pow_eq H₁ xIn xOut uIn xLdmIn xLdmOut γ Ktilde i) zVec₀
    have hinit := DFunLike.congr_fun (outBasisOp_comp_adjoint H₁ xLdmOut) (featureMap H₁ x₀)
    simp only [comp_apply] at hpow hinit
    exact hpow.trans (by rw [hinit])
  have hu_eq (i : ℕ) :
      uStar i = Ktilde (((Ainf + Binf ∘L Ktilde) ^ i)
        (outStateProj H₁ xLdmOut (featureMap H₁ x₀))) := by
    dsimp only [uStar, KvecStar, comp_apply]; rw [hUeq i]
  obtain ⟨hu_mem_inf, -, hJ_inf, hmin_inf, -⟩ :=
    isMinOn_openLoop_tsum_riccatiGain Ainf Binf hQ hμ hR hPtilde hdare hDet
      (outStateProj H₁ xLdmOut (featureMap H₁ x₀))
  have hterm_eq (u : ℕ → U) (i : ℕ) :
      ⟪lqrTrajectory Avec Bvec zVec₀ u i, Qvec (lqrTrajectory Avec Bvec zVec₀ u i)⟫_ℝ +
          ⟪u i, R (u i)⟫_ℝ =
        ⟪lqrTrajectory Ainf Binf (outStateProj H₁ xLdmOut (featureMap H₁ x₀)) u i,
          Q (lqrTrajectory Ainf Binf (outStateProj H₁ xLdmOut (featureMap H₁ x₀)) u i)⟫_ℝ +
          ⟪u i, R (u i)⟫_ℝ := by
    rw [← nystromVecTrajectory_eq_lqrTrajectory, ← nystromTrajectory_eq_lqrTrajectory]
    exact openLoop_stageCost_nystromVec_eq H₁ xIn xOut uIn xLdmIn xLdmOut γ Q R x₀ u i
  have hu_mem : uStar ∈ adm_vec := by
    change Summable _
    simp_rw [hterm_eq uStar]
    rwa [show uStar = fun i ↦ Ktilde (((Ainf + Binf ∘L Ktilde) ^ i)
      (outStateProj H₁ xLdmOut (featureMap H₁ x₀))) from funext hu_eq]
  have hJ_vec_eq :
      J_vec uStar = lqrObjective Avec Bvec Qvec R KvecStar zVec₀ := by
    dsimp only [J_vec]
    simp_rw [hterm_eq uStar]
    have hK_inf :
        (∑' (i : ℕ),
          (⟪lqrTrajectory Ainf Binf (outStateProj H₁ xLdmOut (featureMap H₁ x₀))
              (fun i ↦ Ktilde (((Ainf + Binf ∘L Ktilde) ^ i)
                (outStateProj H₁ xLdmOut (featureMap H₁ x₀)))) i,
            Q (lqrTrajectory Ainf Binf (outStateProj H₁ xLdmOut (featureMap H₁ x₀))
              (fun i ↦ Ktilde (((Ainf + Binf ∘L Ktilde) ^ i)
                (outStateProj H₁ xLdmOut (featureMap H₁ x₀)))) i)⟫_ℝ +
          ⟪(fun i ↦ Ktilde (((Ainf + Binf ∘L Ktilde) ^ i)
              (outStateProj H₁ xLdmOut (featureMap H₁ x₀)))) i,
            R ((fun i ↦ Ktilde (((Ainf + Binf ∘L Ktilde) ^ i)
              (outStateProj H₁ xLdmOut (featureMap H₁ x₀)))) i)⟫_ℝ)) =
          lqrObjective Ainf Binf Q R Ktilde (outStateProj H₁ xLdmOut (featureMap H₁ x₀)) :=
      hJ_inf
    rw [show uStar = fun i ↦ Ktilde (((Ainf + Binf ∘L Ktilde) ^ i)
        (outStateProj H₁ xLdmOut (featureMap H₁ x₀))) from funext hu_eq,
      hK_inf, lqrObjective_nystromVec_eq]
  have hmin_vec : IsMinOn J_vec adm_vec uStar := by
    intro u hu
    change J_vec uStar ≤ J_vec u
    have hu_inf : Summable fun i : ℕ ↦
        ⟪lqrTrajectory Ainf Binf (outStateProj H₁ xLdmOut (featureMap H₁ x₀)) u i,
          Q (lqrTrajectory Ainf Binf (outStateProj H₁ xLdmOut (featureMap H₁ x₀)) u i)⟫_ℝ +
          ⟪u i, R (u i)⟫_ℝ := by
      change Summable _ at hu
      simp_rw [← hterm_eq u]
      exact hu
    have hinf_le := hmin_inf hu_inf
    dsimp only [J_vec]
    simp_rw [hterm_eq]
    rwa [show uStar = fun i ↦ Ktilde (((Ainf + Binf ∘L Ktilde) ^ i)
      (outStateProj H₁ xLdmOut (featureMap H₁ x₀))) from funext hu_eq]
  obtain ⟨-, hmin_fb⟩ := isMinOn_lqrObjective_riccatiGain Ainf Binf hQ hμ hR hPtilde hdare hDet
    (outStateProj H₁ xLdmOut (featureMap H₁ x₀))
  refine ⟨hu_eq, hu_mem, hJ_vec_eq, hmin_vec, fun Kvec hKvec ↦ ?_⟩
  rw [lqrObjective_nystromVec_eq, lqrObjective_nystromVec_eq_of_vecGain]
  exact hmin_fb hKvec

omit [CompleteSpace U] in
/-- Closed-loop nonlinear state-feedback control policy
`u_k = K̃ Π_{out,x} ψ(x_k)` (, `document.tex:534`). -/
def nystromFeedbackPolicy (xLdmOut : Fin m → X) (Ktilde : H₁ →L[ℝ] U) (x : X) : U :=
  Ktilde (outStateProj H₁ xLdmOut (featureMap H₁ x))

omit [CompleteSpace U] in
theorem nystromFeedbackPolicy_def (xLdmOut : Fin m → X) (Ktilde : H₁ →L[ℝ] U) :
    nystromFeedbackPolicy H₁ xLdmOut Ktilde =
      fun x : X ↦ Ktilde (outStateProj H₁ xLdmOut (featureMap H₁ x)) := by
  ext x; rw [nystromFeedbackPolicy]

omit [CompleteSpace U] in
@[simp, grind =]
theorem nystromFeedbackPolicy_apply (xLdmOut : Fin m → X) (Ktilde : H₁ →L[ℝ] U) (x : X) :
    nystromFeedbackPolicy H₁ xLdmOut Ktilde x =
      Ktilde (outStateProj H₁ xLdmOut (featureMap H₁ x)) := by rw [nystromFeedbackPolicy]

omit [CompleteSpace U] in
/-- Vector-valued evaluation of the closed-loop control policy
`K̃ Π_{out,x} ψ(x) = (K̃ U_{out,x}) (U_{out,x}^* ψ(x))` (,
`document.tex:530–535`). -/
theorem nystromFeedbackPolicy_eq_vec (xLdmOut : Fin m → X) (Ktilde : H₁ →L[ℝ] U) (x : X) :
    nystromFeedbackPolicy H₁ xLdmOut Ktilde x =
      (Ktilde ∘L outBasisOp H₁ xLdmOut) ((outBasisOp H₁ xLdmOut).adjoint (featureMap H₁ x)) := by
  rw [nystromFeedbackPolicy_apply, comp_apply, ← comp_apply (outBasisOp H₁ xLdmOut),
    outBasisOp_comp_adjoint]

end FiniteDimensionalLQR

end Papers.arxiv_2403_02811.NystromVector
