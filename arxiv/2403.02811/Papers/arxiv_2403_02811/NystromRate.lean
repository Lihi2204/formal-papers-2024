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

public import PaperLib.Probability.Concentration.MatrixBernstein.OneSidedExt
public import Papers.arxiv_2403_02811.KoopmanSystem

import Mathlib.Data.Finset.Powerset
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Nyström Approximation Error Rates for Koopman Transition Operators

Formalizes Section 5.2 and Appendix B (`document.tex`, lines
620–663 and 814–982) of Caldarelli, Chatalic, Colomé, Molinari, Ocampo-Martinez, Torras, and
Rosasco, *Linear quadratic control of nonlinear systems with Koopman operator learning and the
Nyström method* (`arXiv:2403.02811`), under standard Lean axioms.

## Main declarations

- `opNorm_ringInverse_comp_adjoint_add_smul_le`,
  `opNorm_ringInverse_comp_adjoint_add_smul_comp_le`:
  operator-norm bounds `‖(T T^* + γ I)^{-1}‖ ≤ γ⁻¹` and `‖(T T^* + γ I)^{-1} T‖ ≤ γ^{-1/2}`.
- `opNorm_nystromTransitionOp_sub_le_deterministic` (`document.tex`, line 883),
  `opNorm_nystromStateOp_sub_le_opNorm_transition`,
  `opNorm_nystromCtrlOpB_sub_le_opNorm_transition` (`document.tex`, lines 649–656):
  deterministic three-term error bound on `‖G̃ - G‖` and contractions `‖Ã - A‖ ≤ ‖G̃ - G‖`,
  `‖B̃ - B‖ ≤ ‖G̃ - G‖`.
- `subsetLandmarkSubmodule`, `subsetStateProj`, `subsetLandmarks`,
  `stateInputSampleOp_adjoint_comp_self_apply`,
  `opNorm_sub_subsetStateProj_comp_adjoint_eq_cfcSqrt`,
  `opNorm_sub_subsetStateProj_comp_adjoint_le_cfcSqrt`,
  `probReal_uniform_nys_approx_cfcSqrt`, `probReal_uniform_nys_approx`
  (`Lemma 8`, ): uniform Nyström covariance approximation bounds
  `‖(I - Π_m) (C + γ I)^{1/2}‖^2 ≤ 3 γ` and `‖(I - Π_m) S_x^*‖^2 ≤ 3 γ`.
- `probReal_bound_Pin_Pout_halfcov_subset`, `probReal_bound_Pin_Pout_halfcov`
  (`Lemma 9`, ): high-probability bound
  `max(‖Π_{in,x}^⊥ S_x^*‖, ‖Π_{out,x}^⊥ Z_x^*‖) ≤ 4 κ √(3 log(8m/(5δ)) / m)`.
- `probReal_bound_G_nG_opnorm`, `probReal_bound_A_nA_opnorm`, `probReal_bound_B_nB_opnorm`,
  `probReal_bound_G_A_B_opnorm` (`Theorem 5`, ,
  ): finite-sample high-probability operator-norm convergence rate
  for `‖G̃ - G‖`, `‖Ã - A‖`, and `‖B̃ - B‖`.
- `witness_nystromRate_rkhs_finTwo`: concrete two-dimensional RKHS non-vacuity witness
  simultaneously instantiating Lemma 8, Lemma 9, and Theorem 5 with `0 < m < n` and `0 < δ < 1`.

## Source correspondence

* :
  `Papers.arxiv_2403_02811.NystromRate.opNorm_ringInverse_comp_adjoint_add_smul_comp_le`.
* , , ,
   (`document.tex`, line 883):
  `Papers.arxiv_2403_02811.NystromRate.opNorm_nystromTransitionOp_sub_le_deterministic`.
* `Lemma 8`:
  `Papers.arxiv_2403_02811.NystromRate.probReal_uniform_nys_approx_cfcSqrt`,
  `Papers.arxiv_2403_02811.NystromRate.probReal_uniform_nys_approx`.
* `Lemma 9`:
  `Papers.arxiv_2403_02811.NystromRate.probReal_bound_Pin_Pout_halfcov_subset`,
  `Papers.arxiv_2403_02811.NystromRate.probReal_bound_Pin_Pout_halfcov`.
* `Theorem 5`:
  `Papers.arxiv_2403_02811.NystromRate.probReal_bound_G_nG_opnorm`,
  `Papers.arxiv_2403_02811.NystromRate.probReal_bound_A_nA_opnorm`,
  `Papers.arxiv_2403_02811.NystromRate.probReal_bound_B_nB_opnorm`,
  `Papers.arxiv_2403_02811.NystromRate.probReal_bound_G_A_B_opnorm`.
-/

public section
noncomputable section

open ContinuousLinearMap MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_02811.NystromRate

open Papers.arxiv_2403_02811.KoopmanSystem

/-! ### Deterministic Resolvent and Nyström Transition Error Bounds -/

section DeterministicBound

/-- Operator-norm bound `‖(T T^* + γ I)^{-1}‖ ≤ γ⁻¹` for any bounded operator `T` and `γ > 0`. -/
theorem opNorm_ringInverse_comp_adjoint_add_smul_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) {γ : ℝ} (hγ : 0 < γ) :
    ‖Ring.inverse (T ∘L T.adjoint + γ • (1 : F →L[ℝ] F))‖ ≤ γ⁻¹ := by
  refine opNorm_le_bound _ (inv_nonneg.mpr hγ.le) fun y ↦ ?_
  set H := T ∘L T.adjoint + γ • (1 : F →L[ℝ] F)
  set w := Ring.inverse H y
  have hu : IsUnit H := isUnit_comp_adjoint_add_smul T hγ
  have hHw : H w = y := by
    rw [← comp_apply H (Ring.inverse H), ← ContinuousLinearMap.mul_def H,
      Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  have hinner : ‖T.adjoint w‖ ^ 2 + γ * ‖w‖ ^ 2 = ⟪y, w⟫_ℝ := by
    have h1 := congrArg (fun z : F ↦ ⟪z, w⟫_ℝ) hHw
    simp only [H, add_apply, comp_apply, smul_apply, one_apply_eq_self, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h1
    rwa [← adjoint_inner_right, real_inner_self_eq_norm_sq] at h1
  have hquad : γ * ‖w‖ ^ 2 ≤ ‖y‖ * ‖w‖ := by
    linarith [sq_nonneg ‖T.adjoint w‖,
      (le_abs_self ⟪y, w⟫_ℝ).trans (abs_real_inner_le_norm y w)]
  rcases eq_or_ne ‖w‖ 0 with hw0 | hw_ne
  · rw [hw0]; exact mul_nonneg (inv_nonneg.mpr hγ.le) (norm_nonneg y)
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw_ne)
    have hle1 : γ * ‖w‖ ≤ ‖y‖ := by nlinarith [show γ * ‖w‖ ^ 2 = (γ * ‖w‖) * ‖w‖ by ring]
    calc ‖w‖ = γ⁻¹ * (γ * ‖w‖) := by field_simp [hγ.ne']
      _ ≤ γ⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hγ.le)

/-- Resolvent-times-operator bound `‖(T T^* + γ I)^{-1} T‖ ≤ γ^{-(1/2)}` for any bounded
operator `T` and `γ > 0`. -/
theorem opNorm_ringInverse_comp_adjoint_add_smul_comp_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) {γ : ℝ} (hγ : 0 < γ) :
    ‖Ring.inverse (T ∘L T.adjoint + γ • (1 : F →L[ℝ] F)) ∘L T‖ ≤ γ ^ (-(1 / 2 : ℝ)) := by
  have hrpow_nonneg : 0 ≤ γ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hγ.le _
  refine opNorm_le_bound _ hrpow_nonneg fun v ↦ ?_
  set H := T ∘L T.adjoint + γ • (1 : F →L[ℝ] F)
  set w := Ring.inverse H (T v)
  have hu : IsUnit H := isUnit_comp_adjoint_add_smul T hγ
  have hHw : H w = T v := by
    rw [← comp_apply H (Ring.inverse H), ← ContinuousLinearMap.mul_def H,
      Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  have hinner : ‖T.adjoint w‖ ^ 2 + γ * ‖w‖ ^ 2 = ⟪v, T.adjoint w⟫_ℝ := by
    have h1 := congrArg (fun z : F ↦ ⟪z, w⟫_ℝ) hHw
    simp only [H, add_apply, comp_apply, smul_apply, one_apply_eq_self, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h1
    rwa [← adjoint_inner_right T (T.adjoint w) w, real_inner_self_eq_norm_sq,
      ← adjoint_inner_right T v w] at h1
  have hamgm : ⟪v, T.adjoint w⟫_ℝ ≤ ‖T.adjoint w‖ ^ 2 + (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
    have habs : ⟪v, T.adjoint w⟫_ℝ ≤ ‖v‖ * ‖T.adjoint w‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm v (T.adjoint w))
    nlinarith [sq_nonneg (‖T.adjoint w‖ - (1 / 2 : ℝ) * ‖v‖)]
  have hw_sq : ‖w‖ ^ 2 ≤ (γ ^ (-(1 / 2 : ℝ)) * ‖v‖) ^ 2 := by
    have hrpow_sq : (γ ^ (-(1 / 2 : ℝ))) ^ 2 = γ⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le]; norm_num [Real.rpow_neg_one]
    rw [mul_pow, hrpow_sq]
    have h1 : γ * ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    calc ‖w‖ ^ 2 = γ⁻¹ * (γ * ‖w‖ ^ 2) := by field_simp [hγ.ne']
      _ ≤ γ⁻¹ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hγ.le)
  change ‖w‖ ≤ γ ^ (-(1 / 2 : ℝ)) * ‖v‖
  nlinarith [norm_nonneg w, mul_nonneg hrpow_nonneg (norm_nonneg v)]

private lemma norm_adjoint_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) : ‖T.adjoint‖ = ‖T‖ :=
  LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T

private lemma norm_toLp_fst_zero {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a : E) :
    ‖WithLp.toLp 2 (a, (0 : F))‖ = ‖a‖ := by
  have hsq : ‖WithLp.toLp 2 (a, (0 : F))‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (a, (0 : F))), norm_nonneg a]

private lemma norm_toLp_zero_snd {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (b : F) :
    ‖WithLp.toLp 2 ((0 : E), b)‖ = ‖b‖ := by
  have hsq : ‖WithLp.toLp 2 ((0 : E), b)‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : E), b)), norm_nonneg b]

variable (H₁ : Type*) {X U : Type*} {n m : ℕ}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Norm identity `‖(I - Π_in) S^*‖ = ‖(I - Π_{in,x}) S_x^*‖` between the compound and state
orthogonal projector residuals. -/
theorem opNorm_sub_inCompoundProj_comp_adjoint_eq (xIn : Fin n → X) (uIn : Fin n → U)
    (xLdmIn : Fin m → X) :
    ‖((1 : WithLp 2 (H₁ × U) →L[ℝ] WithLp 2 (H₁ × U)) - inCompoundProj H₁ xLdmIn) ∘L
        (compoundSampleOp H₁ xIn uIn).adjoint‖ =
      ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
        (stateInputSampleOp H₁ xIn).adjoint‖ := by
  have heq (v : EuclideanSpace ℝ (Fin n)) :
      (((1 : WithLp 2 (H₁ × U) →L[ℝ] WithLp 2 (H₁ × U)) - inCompoundProj H₁ xLdmIn) ∘L
        (compoundSampleOp H₁ xIn uIn).adjoint) v =
        WithLp.toLp 2
          ((((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
            (stateInputSampleOp H₁ xIn).adjoint) v, (0 : U)) := by
    rw [comp_apply, compoundSampleOp_adjoint_apply, sub_apply, one_apply_eq_self,
      inCompoundProj_apply_toLp]
    apply (WithLp.linearEquiv 2 ℝ (H₁ × U)).injective
    ext <;> simp [sub_apply]
  refine le_antisymm
    (opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
      rw [heq v, norm_toLp_fst_zero]
      exact (((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
        (stateInputSampleOp H₁ xIn).adjoint).le_opNorm v)
    (opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
  have hnorm :
      ‖(((1 : WithLp 2 (H₁ × U) →L[ℝ] WithLp 2 (H₁ × U)) - inCompoundProj H₁ xLdmIn) ∘L
        (compoundSampleOp H₁ xIn uIn).adjoint) v‖ =
        ‖(((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
          (stateInputSampleOp H₁ xIn).adjoint) v‖ := by
    rw [heq v, norm_toLp_fst_zero]
  rw [← hnorm]
  exact (((1 : WithLp 2 (H₁ × U) →L[ℝ] WithLp 2 (H₁ × U)) - inCompoundProj H₁ xLdmIn) ∘L
    (compoundSampleOp H₁ xIn uIn).adjoint).le_opNorm v

/-- Covariance difference bound `‖S Π_in S^* - S S^*‖ ≤ ‖(I - Π_{in,x}) S_x^*‖^2`. -/
theorem opNorm_sampleOp_comp_inCompoundProj_sub_le (xIn : Fin n → X) (uIn : Fin n → U)
    (xLdmIn : Fin m → X) :
    ‖compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn ∘L
        (compoundSampleOp H₁ xIn uIn).adjoint -
      compoundSampleOp H₁ xIn uIn ∘L (compoundSampleOp H₁ xIn uIn).adjoint‖ ≤
      ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
        (stateInputSampleOp H₁ xIn).adjoint‖ ^ 2 := by
  set S := compoundSampleOp H₁ xIn uIn
  set P := inCompoundProj H₁ (U := U) xLdmIn
  set Q := (1 : WithLp 2 (H₁ × U) →L[ℝ] WithLp 2 (H₁ × U)) - P
  have hQadj : Q.adjoint = Q := by
    have hQ_sa : IsSelfAdjoint Q := by
      rw [IsSelfAdjoint, star_eq_adjoint, map_sub ContinuousLinearMap.adjoint, adjoint_one,
        ← star_eq_adjoint, (isSelfAdjoint_inCompoundProj H₁ xLdmIn).star_eq]
    have h := hQ_sa.star_eq
    rwa [star_eq_adjoint] at h
  have hQ_idem : Q ∘L Q = Q := by
    ext x
    have hPP : P (P x) = P x :=
      congrFun (congrArg DFunLike.coe (inCompoundProj_comp_self H₁ xLdmIn)) x
    simp only [Q, comp_apply, sub_apply, one_apply_eq_self, map_sub, hPP]; abel
  have hdiff :
      S ∘L P ∘L S.adjoint - S ∘L S.adjoint = -((Q ∘L S.adjoint).adjoint ∘L (Q ∘L S.adjoint)) := by
    rw [adjoint_comp, adjoint_adjoint, hQadj, comp_assoc, ← comp_assoc Q, hQ_idem]
    ext x; simp only [Q, comp_apply, sub_apply, neg_apply, one_apply_eq_self, map_sub]; abel
  rw [hdiff, norm_neg]
  calc ‖(Q ∘L S.adjoint).adjoint ∘L (Q ∘L S.adjoint)‖
      ≤ ‖(Q ∘L S.adjoint).adjoint‖ * ‖Q ∘L S.adjoint‖ := opNorm_comp_le _ _
    _ = ‖Q ∘L S.adjoint‖ ^ 2 := by rw [norm_adjoint_eq, sq]
    _ = ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
          (stateInputSampleOp H₁ xIn).adjoint‖ ^ 2 := by
        rw [opNorm_sub_inCompoundProj_comp_adjoint_eq]

private lemma transition_sub_split {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P_out : G →L[ℝ] G) (Z_adj : F →L[ℝ] G) (R_t R : F →L[ℝ] F) (S : E →L[ℝ] F)
    (P_in : E →L[ℝ] E) :
    P_out ∘L Z_adj ∘L R_t ∘L S ∘L P_in - Z_adj ∘L R ∘L S =
      -(Z_adj ∘L R ∘L S ∘L ((1 : E →L[ℝ] E) - P_in)) + Z_adj ∘L (R_t - R) ∘L S ∘L P_in -
        ((1 : G →L[ℝ] G) - P_out) ∘L Z_adj ∘L R_t ∘L S ∘L P_in := by
  ext x; simp only [sub_apply, add_apply, neg_apply, comp_apply, one_apply_eq_self, map_sub]; abel

/-- Deterministic Nyström operator error bound: for `0 < γ` and `‖Z_x‖ ≤ κ` (`0 ≤ κ`),
`‖G̃ - G‖ ≤ (κ / γ) ‖(I - Π_{in,x}) S_x^*‖ + (κ / γ^{3/2}) ‖(I - Π_{in,x}) S_x^*‖^2 +`
`γ^{-1/2} ‖(I - Π_{out,x}) Z_x^*‖`. -/
theorem opNorm_nystromTransitionOp_sub_le_deterministic (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) {γ κ : ℝ} (hγ : 0 < γ) (hκ0 : 0 ≤ κ)
    (hZ : ‖stateOutputSampleOp H₁ xOut‖ ≤ κ) :
    ‖nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ -
        koopmanTransitionOp H₁ xIn xOut uIn γ‖ ≤
      (κ / γ) * ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
          (stateInputSampleOp H₁ xIn).adjoint‖ +
        (κ / γ ^ (3 / 2 : ℝ)) * ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
          (stateInputSampleOp H₁ xIn).adjoint‖ ^ 2 +
        γ ^ (-(1 / 2 : ℝ)) * ‖((1 : H₁ →L[ℝ] H₁) - outStateProj H₁ xLdmOut) ∘L
          (stateOutputSampleOp H₁ xOut).adjoint‖ := by
  set S := compoundSampleOp H₁ xIn uIn
  set Z := stateOutputSampleOp H₁ xOut
  set P_in := inCompoundProj H₁ (U := U) xLdmIn
  set P_out := outStateProj H₁ xLdmOut
  set K := S ∘L S.adjoint + γ • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  set K_tilde := S ∘L P_in ∘L S.adjoint +
    γ • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hK_unit : IsUnit K := isUnit_comp_adjoint_add_smul S hγ
  have hKt_unit : IsUnit K_tilde := by
    have heq : K_tilde = (S ∘L P_in) ∘L (S ∘L P_in).adjoint + γ • 1 := by
      dsimp only [K_tilde, P_in, S]; rw [sampleOp_comp_inCompoundProj_comp_adjoint]
    rw [heq]; exact isUnit_comp_adjoint_add_smul (S ∘L P_in) hγ
  have hKinv_norm : ‖Ring.inverse K‖ ≤ γ⁻¹ := opNorm_ringInverse_comp_adjoint_add_smul_le S hγ
  have hKtS_norm : ‖Ring.inverse K_tilde ∘L S ∘L P_in‖ ≤ γ ^ (-(1 / 2 : ℝ)) := by
    have heq : Ring.inverse K_tilde ∘L S ∘L P_in =
        Ring.inverse ((S ∘L P_in) ∘L (S ∘L P_in).adjoint + γ • 1) ∘L (S ∘L P_in) := by
      dsimp only [K_tilde, P_in, S]; rw [sampleOp_comp_inCompoundProj_comp_adjoint, comp_assoc]
    rw [heq]; exact opNorm_ringInverse_comp_adjoint_add_smul_comp_le (S ∘L P_in) hγ
  have hsplit : nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ -
      koopmanTransitionOp H₁ xIn xOut uIn γ =
      -(Z.adjoint ∘L Ring.inverse K ∘L S ∘L
          ((1 : WithLp 2 (H₁ × U) →L[ℝ] WithLp 2 (H₁ × U)) - P_in)) +
        Z.adjoint ∘L (Ring.inverse K_tilde - Ring.inverse K) ∘L S ∘L P_in -
        ((1 : H₁ →L[ℝ] H₁) - P_out) ∘L Z.adjoint ∘L Ring.inverse K_tilde ∘L S ∘L P_in := by
    rw [nystromTransitionOp_def, koopmanTransitionOp_def]
    exact transition_sub_split P_out Z.adjoint (Ring.inverse K_tilde) (Ring.inverse K) S P_in
  have hterm1 : ‖Z.adjoint ∘L Ring.inverse K ∘L S ∘L
      ((1 : WithLp 2 (H₁ × U) →L[ℝ] WithLp 2 (H₁ × U)) - P_in)‖ ≤
      (κ / γ) * ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
        (stateInputSampleOp H₁ xIn).adjoint‖ := by
    set Q_in := (1 : WithLp 2 (H₁ × U) →L[ℝ] WithLp 2 (H₁ × U)) - P_in
    have hSQ_norm : ‖S ∘L Q_in‖ =
        ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L (stateInputSampleOp H₁ xIn).adjoint‖ := by
      have hQ_in_sa : IsSelfAdjoint Q_in := by
        rw [IsSelfAdjoint, star_eq_adjoint, map_sub ContinuousLinearMap.adjoint, adjoint_one,
          ← star_eq_adjoint, (isSelfAdjoint_inCompoundProj H₁ xLdmIn).star_eq]
      have hQadj : Q_in.adjoint = Q_in := by
        have h := hQ_in_sa.star_eq; rwa [star_eq_adjoint] at h
      rw [← norm_adjoint_eq (S ∘L Q_in), adjoint_comp, hQadj]
      exact opNorm_sub_inCompoundProj_comp_adjoint_eq H₁ xIn uIn xLdmIn
    calc ‖Z.adjoint ∘L Ring.inverse K ∘L S ∘L Q_in‖
        ≤ ‖Z.adjoint‖ * ‖Ring.inverse K ∘L S ∘L Q_in‖ := opNorm_comp_le _ _
      _ ≤ ‖Z.adjoint‖ * (‖Ring.inverse K‖ * ‖S ∘L Q_in‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ κ * (γ⁻¹ * ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
            (stateInputSampleOp H₁ xIn).adjoint‖) := by
          rw [norm_adjoint_eq Z, hSQ_norm]; gcongr
      _ = (κ / γ) * ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
            (stateInputSampleOp H₁ xIn).adjoint‖ := by ring
  have hterm2 : ‖Z.adjoint ∘L (Ring.inverse K_tilde - Ring.inverse K) ∘L S ∘L P_in‖ ≤
      (κ / γ ^ (3 / 2 : ℝ)) * ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
        (stateInputSampleOp H₁ xIn).adjoint‖ ^ 2 := by
    have hres_diff : Ring.inverse K_tilde - Ring.inverse K =
        Ring.inverse K ∘L (K - K_tilde) ∘L Ring.inverse K_tilde := by
      calc Ring.inverse K_tilde - Ring.inverse K
          = (Ring.inverse K * K) * Ring.inverse K_tilde -
              Ring.inverse K * (K_tilde * Ring.inverse K_tilde) := by
            rw [Ring.inverse_mul_cancel _ hK_unit, one_mul,
              Ring.mul_inverse_cancel _ hKt_unit, mul_one]
        _ = Ring.inverse K * (K - K_tilde) * Ring.inverse K_tilde := by noncomm_ring
        _ = Ring.inverse K ∘L (K - K_tilde) ∘L Ring.inverse K_tilde := by
            simp [ContinuousLinearMap.mul_def, comp_assoc]
    have hK_sub_norm : ‖K - K_tilde‖ ≤
        ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
          (stateInputSampleOp H₁ xIn).adjoint‖ ^ 2 := by
      have hK_sub : K - K_tilde = -(S ∘L P_in ∘L S.adjoint - S ∘L S.adjoint) := by
        simp only [K, K_tilde]; abel
      rw [hK_sub, norm_neg]
      exact opNorm_sampleOp_comp_inCompoundProj_sub_le H₁ xIn uIn xLdmIn
    have hrew : Z.adjoint ∘L (Ring.inverse K_tilde - Ring.inverse K) ∘L S ∘L P_in =
        (Z.adjoint ∘L Ring.inverse K) ∘L
          ((K - K_tilde) ∘L (Ring.inverse K_tilde ∘L S ∘L P_in)) := by
      rw [hres_diff]; simp only [comp_assoc]
    have hrpow_div : κ * γ⁻¹ * γ ^ (-(1 / 2 : ℝ)) = κ / γ ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one γ, mul_assoc, ← Real.rpow_add hγ,
        show (-1 : ℝ) + -(1 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hγ.le,
        ← div_eq_mul_inv]
    rw [hrew]
    calc ‖(Z.adjoint ∘L Ring.inverse K) ∘L
            ((K - K_tilde) ∘L (Ring.inverse K_tilde ∘L S ∘L P_in))‖
        ≤ ‖Z.adjoint ∘L Ring.inverse K‖ *
            ‖(K - K_tilde) ∘L (Ring.inverse K_tilde ∘L S ∘L P_in)‖ := opNorm_comp_le _ _
      _ ≤ (‖Z.adjoint‖ * ‖Ring.inverse K‖) *
            (‖K - K_tilde‖ * ‖Ring.inverse K_tilde ∘L S ∘L P_in‖) :=
          mul_le_mul (opNorm_comp_le _ _) (opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ (κ * γ⁻¹) *
            (‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
              (stateInputSampleOp H₁ xIn).adjoint‖ ^ 2 * γ ^ (-(1 / 2 : ℝ))) := by
          rw [norm_adjoint_eq Z]; gcongr
      _ = (κ * γ⁻¹ * γ ^ (-(1 / 2 : ℝ))) *
            ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
              (stateInputSampleOp H₁ xIn).adjoint‖ ^ 2 := by ring
      _ = (κ / γ ^ (3 / 2 : ℝ)) *
            ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ xLdmIn) ∘L
              (stateInputSampleOp H₁ xIn).adjoint‖ ^ 2 := by rw [hrpow_div]
  have hterm3 :
      ‖((1 : H₁ →L[ℝ] H₁) - P_out) ∘L Z.adjoint ∘L Ring.inverse K_tilde ∘L S ∘L P_in‖ ≤
      γ ^ (-(1 / 2 : ℝ)) *
        ‖((1 : H₁ →L[ℝ] H₁) - outStateProj H₁ xLdmOut) ∘L
          (stateOutputSampleOp H₁ xOut).adjoint‖ := by
    have hrew : ((1 : H₁ →L[ℝ] H₁) - P_out) ∘L Z.adjoint ∘L Ring.inverse K_tilde ∘L S ∘L P_in =
        (((1 : H₁ →L[ℝ] H₁) - P_out) ∘L Z.adjoint) ∘L (Ring.inverse K_tilde ∘L S ∘L P_in) := by
      simp only [comp_assoc]
    rw [hrew]
    calc ‖(((1 : H₁ →L[ℝ] H₁) - P_out) ∘L Z.adjoint) ∘L (Ring.inverse K_tilde ∘L S ∘L P_in)‖
        ≤ ‖((1 : H₁ →L[ℝ] H₁) - P_out) ∘L Z.adjoint‖ * ‖Ring.inverse K_tilde ∘L S ∘L P_in‖ :=
          opNorm_comp_le _ _
      _ ≤ ‖((1 : H₁ →L[ℝ] H₁) - outStateProj H₁ xLdmOut) ∘L
            (stateOutputSampleOp H₁ xOut).adjoint‖ * γ ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = γ ^ (-(1 / 2 : ℝ)) *
            ‖((1 : H₁ →L[ℝ] H₁) - outStateProj H₁ xLdmOut) ∘L
              (stateOutputSampleOp H₁ xOut).adjoint‖ := mul_comm _ _
  rw [hsplit]
  have htri1 := norm_sub_le
    (-(Z.adjoint ∘L Ring.inverse K ∘L S ∘L
        ((1 : WithLp 2 (H₁ × U) →L[ℝ] WithLp 2 (H₁ × U)) - P_in)) +
      Z.adjoint ∘L (Ring.inverse K_tilde - Ring.inverse K) ∘L S ∘L P_in)
    (((1 : H₁ →L[ℝ] H₁) - P_out) ∘L Z.adjoint ∘L Ring.inverse K_tilde ∘L S ∘L P_in)
  have htri2 := norm_add_le
    (-(Z.adjoint ∘L Ring.inverse K ∘L S ∘L
        ((1 : WithLp 2 (H₁ × U) →L[ℝ] WithLp 2 (H₁ × U)) - P_in)))
    (Z.adjoint ∘L (Ring.inverse K_tilde - Ring.inverse K) ∘L S ∘L P_in)
  rw [norm_neg] at htri2
  linarith

/-- State transition operator-norm contraction `‖Ã - A‖ ≤ ‖G̃ - G‖`. -/
theorem opNorm_nystromStateOp_sub_le_opNorm_transition (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    ‖nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ - koopmanStateOp H₁ xIn xOut uIn γ‖ ≤
      ‖nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ -
        koopmanTransitionOp H₁ xIn xOut uIn γ‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  have heq :
      (nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ - koopmanStateOp H₁ xIn xOut uIn γ) z =
        (nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ -
          koopmanTransitionOp H₁ xIn xOut uIn γ) (WithLp.toLp 2 (z, (0 : U))) := by
    simp only [sub_apply, nystromTransitionOp_apply_pair, koopmanTransitionOp_apply_pair,
      map_zero, add_zero]
  rw [heq]
  simpa only [norm_toLp_fst_zero] using
    (nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ -
      koopmanTransitionOp H₁ xIn xOut uIn γ).le_opNorm (WithLp.toLp 2 (z, (0 : U)))

/-- Control input operator-norm contraction `‖B̃ - B‖ ≤ ‖G̃ - G‖`. -/
theorem opNorm_nystromCtrlOpB_sub_le_opNorm_transition (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    ‖nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ - koopmanCtrlOpB H₁ xIn xOut uIn γ‖ ≤
      ‖nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ -
        koopmanTransitionOp H₁ xIn xOut uIn γ‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  have heq :
      (nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ - koopmanCtrlOpB H₁ xIn xOut uIn γ) u =
        (nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ -
          koopmanTransitionOp H₁ xIn xOut uIn γ) (WithLp.toLp 2 ((0 : H₁), u)) := by
    simp only [sub_apply, nystromTransitionOp_apply_pair, koopmanTransitionOp_apply_pair,
      map_zero, zero_add]
  rw [heq]
  simpa only [norm_toLp_zero_snd] using
    (nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ -
      koopmanTransitionOp H₁ xIn xOut uIn γ).le_opNorm (WithLp.toLp 2 ((0 : H₁), u))

end DeterministicBound

/-! ### Uniform Nyström Covariance Approximation and Finite-Sample Convergence Rates -/

section ProbabilisticNystrom

variable (H₁ : Type*) {X : Type*} {n : ℕ}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]

/-- Landmark subspace spanned by `{ψ(x_i) | i ∈ s}` for a subset `s : Finset (Fin n)`. -/
def subsetLandmarkSubmodule (xData : Fin n → X) (s : Finset (Fin n)) : Submodule ℝ H₁ :=
  Submodule.span ℝ (Set.range fun i : s ↦ featureMap H₁ (xData i.1))

theorem subsetLandmarkSubmodule_def (xData : Fin n → X) (s : Finset (Fin n)) :
    subsetLandmarkSubmodule H₁ xData s =
      Submodule.span ℝ (Set.range fun i : s ↦ featureMap H₁ (xData i.1)) := by
  rw [subsetLandmarkSubmodule]

instance instFiniteDimensionalSubsetLandmarkSubmodule (xData : Fin n → X) (s : Finset (Fin n)) :
    FiniteDimensional ℝ (subsetLandmarkSubmodule H₁ xData s) := by
  rw [subsetLandmarkSubmodule_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)

/-- Orthogonal projection onto `subsetLandmarkSubmodule H₁ xData s`. -/
def subsetStateProj (xData : Fin n → X) (s : Finset (Fin n)) : H₁ →L[ℝ] H₁ :=
  (subsetLandmarkSubmodule H₁ xData s).starProjection

theorem subsetStateProj_def (xData : Fin n → X) (s : Finset (Fin n)) :
    subsetStateProj H₁ xData s = (subsetLandmarkSubmodule H₁ xData s).starProjection := by
  rw [subsetStateProj]

omit [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ] in
private lemma starProjection_eq_of_submodule_eq {K₁ K₂ : Submodule ℝ H₁}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : K₁ = K₂) :
    K₁.starProjection = K₂.starProjection := by
  ext z
  symm
  refine K₂.eq_starProjection_of_mem_of_inner_eq_zero (h ▸ K₁.starProjection_apply_mem z) ?_
  intro w hw
  have hw1 : w ∈ K₁ := h.symm ▸ hw
  rw [real_inner_comm]
  exact K₁.inner_right_of_mem_orthogonal hw1 (K₁.sub_starProjection_mem_orthogonal z)

/-- For any injection `emb : Fin m ↪ Fin n`, `subsetStateProj` on the image of `emb` coincides
with `inStateProj` on the indexed landmark tuple `j ↦ xData (emb j)`. -/
theorem subsetStateProj_eq_inStateProj {m : ℕ} (xData : Fin n → X) (emb : Fin m ↪ Fin n) :
    subsetStateProj H₁ xData (Finset.univ.map emb) = inStateProj H₁ (fun j ↦ xData (emb j)) := by
  have hsub :
      subsetLandmarkSubmodule H₁ xData (Finset.univ.map emb) =
        inLandmarkSubmodule H₁ (fun j ↦ xData (emb j)) := by
    rw [subsetLandmarkSubmodule_def, inLandmarkSubmodule_def]
    congr 1; ext z
    simp only [Set.mem_range, Subtype.exists, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨emb j, ⟨j, rfl⟩, rfl⟩
  rw [subsetStateProj_def, inStateProj_def]
  exact starProjection_eq_of_submodule_eq H₁ hsub

/-- Output and input state projections on the same landmark tuple coincide. -/
theorem outStateProj_eq_inStateProj {m : ℕ} (xLdm : Fin m → X) :
    outStateProj H₁ xLdm = inStateProj H₁ xLdm := by
  rw [outStateProj_def, inStateProj_def]
  exact starProjection_eq_of_submodule_eq H₁
    (by rw [outLandmarkSubmodule_def, inLandmarkSubmodule_def])

/-- Canonical landmark tuple `Fin m → X` extracted in increasing index order from an `m`-subset
`a : {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}`. -/
def subsetLandmarks {X : Type*} {n m : ℕ} (xData : Fin n → X)
    (a : {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}) :
    Fin m → X :=
  fun j ↦ xData (a.val.orderEmbOfFin (Finset.mem_powersetCard.mp a.prop).2 j)

theorem subsetLandmarks_def {X : Type*} {n m : ℕ} (xData : Fin n → X)
    (a : {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}) :
    subsetLandmarks xData a =
      fun j ↦ xData (a.val.orderEmbOfFin (Finset.mem_powersetCard.mp a.prop).2 j) := by
  ext j; rw [subsetLandmarks]

@[simp, grind =]
theorem subsetLandmarks_apply {X : Type*} {n m : ℕ} (xData : Fin n → X)
    (a : {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}) (j : Fin m) :
    subsetLandmarks xData a j =
      xData (a.val.orderEmbOfFin (Finset.mem_powersetCard.mp a.prop).2 j) := by
  rw [subsetLandmarks]

@[simp, grind =]
theorem inStateProj_subsetLandmarks {m : ℕ} (xData : Fin n → X)
    (a : {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}) :
    inStateProj H₁ (subsetLandmarks xData a) = subsetStateProj H₁ xData a.val := by
  have hcard : a.val.card = m := (Finset.mem_powersetCard.mp a.prop).2
  have heq : subsetLandmarks xData a =
      fun j ↦ xData ((a.val.orderEmbOfFin hcard).toEmbedding j) := rfl
  rw [heq, ← subsetStateProj_eq_inStateProj H₁ xData (a.val.orderEmbOfFin hcard).toEmbedding,
    Finset.map_orderEmbOfFin_univ]

@[simp, grind =]
theorem outStateProj_subsetLandmarks {m : ℕ} (xData : Fin n → X)
    (a : {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}) :
    outStateProj H₁ (subsetLandmarks xData a) = subsetStateProj H₁ xData a.val := by
  rw [outStateProj_eq_inStateProj, inStateProj_subsetLandmarks]

/-- Empirical covariance identity `(S_x^* ∘L S_x) g = n⁻¹ • ∑_i ⟪ψ(x_i), g⟫ ψ(x_i)`. -/
theorem stateInputSampleOp_adjoint_comp_self_apply (xData : Fin n → X) (g : H₁) :
    ((stateInputSampleOp H₁ xData).adjoint ∘L stateInputSampleOp H₁ xData) g =
      (n : ℝ)⁻¹ • ∑ i : Fin n, ⟪featureMap H₁ (xData i), g⟫_ℝ • featureMap H₁ (xData i) := by
  rw [comp_apply, stateInputSampleOp_adjoint_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stateInputSampleOp_apply, featureMap_inner, smul_smul]
  congr 1
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]

private lemma isSelfAdjoint_sub_subsetStateProj (xData : Fin n → X) (s : Finset (Fin n)) :
    IsSelfAdjoint ((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData s) := by
  have hsa : IsSelfAdjoint (subsetStateProj H₁ xData s) := by
    rw [IsSelfAdjoint, star_eq_adjoint]
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
    rw [adjoint_inner_right, subsetStateProj_def]
    exact (subsetLandmarkSubmodule H₁ xData s).inner_starProjection_left_eq_right y x
  rw [IsSelfAdjoint, star_eq_adjoint, map_sub ContinuousLinearMap.adjoint, adjoint_one,
    ← star_eq_adjoint, hsa.star_eq]

private lemma norm_sub_subsetStateProj_apply_le (xData : Fin n → X) (s : Finset (Fin n))
    (g : H₁) :
    ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData s) g‖ ≤ ‖g‖ := by
  set Q := (1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData s
  have horth : ⟪subsetStateProj H₁ xData s g, Q g⟫_ℝ = 0 := by
    rw [subsetStateProj_def]
    exact (subsetLandmarkSubmodule H₁ xData s).inner_right_of_mem_orthogonal
      ((subsetLandmarkSubmodule H₁ xData s).starProjection_apply_mem g)
      (by
        simpa only [Q, sub_apply, one_apply_eq_self, subsetStateProj_def] using
          (subsetLandmarkSubmodule H₁ xData s).sub_starProjection_mem_orthogonal g)
  have hpyth : ‖g‖ ^ 2 = ‖subsetStateProj H₁ xData s g‖ ^ 2 + ‖Q g‖ ^ 2 := by
    have hg : g = subsetStateProj H₁ xData s g + Q g := by simp [Q, sub_apply]
    calc ‖g‖ ^ 2 = ‖subsetStateProj H₁ xData s g + Q g‖ ^ 2 := by rw [← hg]
      _ = ‖subsetStateProj H₁ xData s g‖ ^ 2 + 2 * ⟪subsetStateProj H₁ xData s g, Q g⟫_ℝ +
            ‖Q g‖ ^ 2 := norm_add_sq_real _ _
      _ = ‖subsetStateProj H₁ xData s g‖ ^ 2 + ‖Q g‖ ^ 2 := by rw [horth]; ring
  nlinarith [sq_nonneg ‖subsetStateProj H₁ xData s g‖, norm_nonneg (Q g), norm_nonneg g]

private lemma opNorm_sub_subsetStateProj_le_one (xData : Fin n → X) (s : Finset (Fin n)) :
    ‖(1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData s‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun g ↦ ?_
  simpa only [one_mul] using norm_sub_subsetStateProj_apply_le H₁ xData s g

private lemma nonneg_adjoint_comp_self_add_smul (xData : Fin n → X) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ (stateInputSampleOp H₁ xData).adjoint ∘L stateInputSampleOp H₁ xData +
      γ • (1 : H₁ →L[ℝ] H₁) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨by rw [IsSelfAdjoint, star_eq_adjoint, map_add, adjoint_comp, adjoint_adjoint, map_smul,
    adjoint_one], fun x ↦ ?_⟩
  simp only [reApplyInnerSelf_apply, RCLike.re_to_real, add_apply, comp_apply, smul_apply,
    one_apply_eq_self, inner_add_left, inner_smul_left, RCLike.conj_to_real, adjoint_inner_left,
    real_inner_self_eq_norm_sq]
  positivity

/-- Polar-decomposition norm identity `‖(I - Π_s) S_x^*‖ = ‖(I - Π_s) (S_x^* S_x)^{1/2}‖`. -/
theorem opNorm_sub_subsetStateProj_comp_adjoint_eq_cfcSqrt
    (xData : Fin n → X) (s : Finset (Fin n)) :
    ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData s) ∘L
        (stateInputSampleOp H₁ xData).adjoint‖ =
      ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData s) ∘L
        CFC.sqrt ((stateInputSampleOp H₁ xData).adjoint ∘L stateInputSampleOp H₁ xData)‖ := by
  set Q := (1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData s
  set Sx := stateInputSampleOp H₁ xData
  set M := Sx.adjoint ∘L Sx
  have hM0 : 0 ≤ M := by
    simpa only [M, zero_smul, add_zero] using nonneg_adjoint_comp_self_add_smul H₁ xData le_rfl
  have hQadj : Q.adjoint = Q := by
    have h := (isSelfAdjoint_sub_subsetStateProj H₁ xData s).star_eq
    rwa [star_eq_adjoint] at h
  rw [← norm_adjoint_eq (Q ∘L Sx.adjoint), adjoint_comp, adjoint_adjoint, hQadj,
    ← norm_adjoint_eq (Q ∘L CFC.sqrt M), adjoint_comp, adjoint_cfcSqrt, hQadj]
  have hpt (g : H₁) : ‖(Sx ∘L Q) g‖ = ‖(CFC.sqrt M ∘L Q) g‖ := by
    have hsq : ‖(Sx ∘L Q) g‖ ^ 2 = ‖(CFC.sqrt M ∘L Q) g‖ ^ 2 := by
      calc ‖(Sx ∘L Q) g‖ ^ 2 = ⟪Q g, M (Q g)⟫_ℝ := by
              rw [comp_apply, ← real_inner_self_eq_norm_sq, ← adjoint_inner_right]; rfl
        _ = ⟪CFC.sqrt M (Q g), CFC.sqrt M (Q g)⟫_ℝ := inner_apply_eq_inner_cfcSqrt hM0 _ _
        _ = ‖(CFC.sqrt M ∘L Q) g‖ ^ 2 := by rw [comp_apply, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg ((Sx ∘L Q) g), norm_nonneg ((CFC.sqrt M ∘L Q) g)]
  exact le_antisymm
    (opNorm_le_bound _ (norm_nonneg _) fun g ↦ by rw [hpt g]; exact (CFC.sqrt M ∘L Q).le_opNorm g)
    (opNorm_le_bound _ (norm_nonneg _) fun g ↦ by rw [← hpt g]; exact (Sx ∘L Q).le_opNorm g)

/-- Monotonicity bound `‖(I - Π_s) S_x^*‖ ≤ ‖(I - Π_s) (S_x^* S_x + γ I)^{1/2}‖` for `0 ≤ γ`. -/
theorem opNorm_sub_subsetStateProj_comp_adjoint_le_cfcSqrt
    (xData : Fin n → X) (s : Finset (Fin n)) {γ : ℝ} (hγ : 0 ≤ γ) :
    ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData s) ∘L
        (stateInputSampleOp H₁ xData).adjoint‖ ≤
      ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData s) ∘L
        CFC.sqrt ((stateInputSampleOp H₁ xData).adjoint ∘L stateInputSampleOp H₁ xData +
          γ • (1 : H₁ →L[ℝ] H₁))‖ := by
  set Q := (1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData s
  set Sx := stateInputSampleOp H₁ xData
  set M := Sx.adjoint ∘L Sx + γ • (1 : H₁ →L[ℝ] H₁)
  have hM0 : 0 ≤ M := nonneg_adjoint_comp_self_add_smul H₁ xData hγ
  have hQadj : Q.adjoint = Q := by
    have h := (isSelfAdjoint_sub_subsetStateProj H₁ xData s).star_eq
    rwa [star_eq_adjoint] at h
  rw [← norm_adjoint_eq (Q ∘L Sx.adjoint), adjoint_comp, adjoint_adjoint, hQadj,
    ← norm_adjoint_eq (Q ∘L CFC.sqrt M), adjoint_comp, adjoint_cfcSqrt, hQadj]
  refine opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
  have hRHS : ‖(CFC.sqrt M ∘L Q) g‖ ^ 2 = ‖(Sx ∘L Q) g‖ ^ 2 + γ * ‖Q g‖ ^ 2 := by
    calc ‖(CFC.sqrt M ∘L Q) g‖ ^ 2
        = ⟪CFC.sqrt M (Q g), CFC.sqrt M (Q g)⟫_ℝ := by
            rw [comp_apply, real_inner_self_eq_norm_sq]
      _ = ⟪Q g, M (Q g)⟫_ℝ := (inner_apply_eq_inner_cfcSqrt hM0 _ _).symm
      _ = ‖(Sx ∘L Q) g‖ ^ 2 + γ * ‖Q g‖ ^ 2 := by
            simp only [M, add_apply, comp_apply, smul_apply, one_apply_eq_self, inner_add_right,
              inner_smul_right, adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hpt : ‖(Sx ∘L Q) g‖ ≤ ‖(CFC.sqrt M ∘L Q) g‖ := by
    nlinarith [mul_nonneg hγ (sq_nonneg ‖Q g‖), norm_nonneg ((Sx ∘L Q) g),
      norm_nonneg ((CFC.sqrt M ∘L Q) g)]
  exact hpt.trans ((CFC.sqrt M ∘L Q).le_opNorm g)

private lemma nystrom_beta_le_two_thirds {m : ℕ} {κ γ w : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hγ : 0 < γ)
    (hw : 0 < w) (hm_bound : (2 + 5 * κ ^ 2 / γ) * w ≤ (m : ℝ)) :
    2 * w / (3 * (m : ℝ)) + Real.sqrt (2 * w * κ ^ 2 / (γ * (m : ℝ))) ≤ 2 / 3 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set c : ℝ := 2 * w * κ ^ 2 / γ
  have hc_nonneg : 0 ≤ c := by positivity
  have hsq_m :
      ((3 / 4 : ℝ) * Real.sqrt c + (1 / 2 : ℝ) * Real.sqrt (9 * c / 4 + 4 * w)) ^ 2 ≤ (m : ℝ) := by
    have h2ab :
        ((3 / 4 : ℝ) * Real.sqrt c + (1 / 2 : ℝ) * Real.sqrt (9 * c / 4 + 4 * w)) ^ 2 ≤
          2 * (((3 / 4 : ℝ) * Real.sqrt c) ^ 2 +
            ((1 / 2 : ℝ) * Real.sqrt (9 * c / 4 + 4 * w)) ^ 2) := by
      nlinarith [sq_nonneg ((3 / 4 : ℝ) * Real.sqrt c -
        (1 / 2 : ℝ) * Real.sqrt (9 * c / 4 + 4 * w))]
    have hcalc :
        2 * (((3 / 4 : ℝ) * Real.sqrt c) ^ 2 +
          ((1 / 2 : ℝ) * Real.sqrt (9 * c / 4 + 4 * w)) ^ 2) =
          (2 + 9 * κ ^ 2 / (2 * γ)) * w := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hc_nonneg, Real.sq_sqrt (by positivity)]
      dsimp only [c]; field_simp [hγ.ne']; ring
    have hle5 : (2 + 9 * κ ^ 2 / (2 * γ)) * w ≤ (2 + 5 * κ ^ 2 / γ) * w := by
      have h1 : 9 * κ ^ 2 / (2 * γ) ≤ 5 * κ ^ 2 / γ := by
        rw [div_le_div_iff₀ (by positivity) hγ]; nlinarith [sq_nonneg κ]
      nlinarith
    linarith
  have hsqrt_m :
      (3 / 4 : ℝ) * Real.sqrt c + (1 / 2 : ℝ) * Real.sqrt (9 * c / 4 + 4 * w) ≤
        Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le hsq_m
  have hquad :
      0 ≤ (Real.sqrt (m : ℝ)) ^ 2 - (3 / 2 : ℝ) * Real.sqrt c * Real.sqrt (m : ℝ) - w := by
    have h1 : (Real.sqrt (m : ℝ) - (3 / 4 : ℝ) * Real.sqrt c) ^ 2 =
        (Real.sqrt (m : ℝ)) ^ 2 - (3 / 2 : ℝ) * Real.sqrt c * Real.sqrt (m : ℝ) +
          (9 / 16 : ℝ) * c := by
      calc (Real.sqrt (m : ℝ) - (3 / 4 : ℝ) * Real.sqrt c) ^ 2
          = (Real.sqrt (m : ℝ)) ^ 2 - (3 / 2 : ℝ) * Real.sqrt c * Real.sqrt (m : ℝ) +
              (9 / 16 : ℝ) * (Real.sqrt c) ^ 2 := by ring
        _ = (Real.sqrt (m : ℝ)) ^ 2 - (3 / 2 : ℝ) * Real.sqrt c * Real.sqrt (m : ℝ) +
              (9 / 16 : ℝ) * c := by rw [Real.sq_sqrt hc_nonneg]
    have h2 : ((1 / 2 : ℝ) * Real.sqrt (9 * c / 4 + 4 * w)) ^ 2 = (9 / 16 : ℝ) * c + w := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith [show 0 ≤ (1 / 2 : ℝ) * Real.sqrt (9 * c / 4 + 4 * w) by positivity]
  rw [Real.sq_sqrt hm_pos.le] at hquad
  have hsqrt_div :
      Real.sqrt (2 * w * κ ^ 2 / (γ * (m : ℝ))) = Real.sqrt c / Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_div hc_nonneg (m : ℝ)]
    congr 1; dsimp only [c]; field_simp [hγ.ne', hm_pos.ne']
  rw [hsqrt_div]
  have hmul_m :
      (2 * w / (3 * (m : ℝ)) + Real.sqrt c / Real.sqrt (m : ℝ)) * (m : ℝ) ≤
        (2 / 3 : ℝ) * (m : ℝ) := by
    have h1 : (2 * w / (3 * (m : ℝ))) * (m : ℝ) = (2 / 3 : ℝ) * w := by field_simp [hm_pos.ne']
    have h2 : (Real.sqrt c / Real.sqrt (m : ℝ)) * (m : ℝ) = Real.sqrt c * Real.sqrt (m : ℝ) := by
      calc (Real.sqrt c / Real.sqrt (m : ℝ)) * (m : ℝ)
          = (Real.sqrt c / Real.sqrt (m : ℝ)) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by
              rw [Real.mul_self_sqrt hm_pos.le]
        _ = Real.sqrt c * Real.sqrt (m : ℝ) := by field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
    rw [add_mul, h1, h2]; linarith
  exact le_of_mul_le_mul_right hmul_m hm_pos

private lemma opNorm_sub_subsetStateProj_comp_cfcSqrt_sq_le_of_shrinkage
    (xData : Fin n → X) (s : Finset (Fin n)) {γ β : ℝ} (hγ : 0 < γ) (hβ : β ≤ 2 / 3)
    (hshrink :
      ∀ g : H₁,
        ‖stateInputSampleOp H₁ xData ((1 - subsetStateProj H₁ xData s) g)‖ ^ 2 ≤
          β * (‖stateInputSampleOp H₁ xData ((1 - subsetStateProj H₁ xData s) g)‖ ^ 2 +
            γ * ‖(1 - subsetStateProj H₁ xData s) g‖ ^ 2)) :
    ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData s) ∘L
        CFC.sqrt ((stateInputSampleOp H₁ xData).adjoint ∘L stateInputSampleOp H₁ xData +
          γ • (1 : H₁ →L[ℝ] H₁))‖ ^ 2 ≤ 3 * γ := by
  set Q := (1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData s
  set Sx := stateInputSampleOp H₁ xData
  set M := Sx.adjoint ∘L Sx + γ • (1 : H₁ →L[ℝ] H₁)
  have hM0 : 0 ≤ M := nonneg_adjoint_comp_self_add_smul H₁ xData hγ.le
  have hQadj : Q.adjoint = Q := by
    have h := (isSelfAdjoint_sub_subsetStateProj H₁ xData s).star_eq
    rwa [star_eq_adjoint] at h
  rw [← norm_adjoint_eq (Q ∘L CFC.sqrt M), adjoint_comp, adjoint_cfcSqrt, hQadj]
  have hbound : ‖CFC.sqrt M ∘L Q‖ ≤ Real.sqrt (3 * γ) := by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun g ↦ ?_
    have hQg_le : ‖Q g‖ ^ 2 ≤ ‖g‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_subsetStateProj_apply_le H₁ xData s g) 2
    have hsh := hshrink g
    have hsum_le : ‖Sx (Q g)‖ ^ 2 + γ * ‖Q g‖ ^ 2 ≤ 3 * (γ * ‖Q g‖ ^ 2) := by
      nlinarith [show 0 ≤ 2 - 3 * β by linarith,
        show 0 ≤ ‖Sx (Q g)‖ ^ 2 + γ * ‖Q g‖ ^ 2 by positivity]
    have hM_sq : ‖(CFC.sqrt M ∘L Q) g‖ ^ 2 = ‖Sx (Q g)‖ ^ 2 + γ * ‖Q g‖ ^ 2 := by
      calc ‖(CFC.sqrt M ∘L Q) g‖ ^ 2
          = ⟪CFC.sqrt M (Q g), CFC.sqrt M (Q g)⟫_ℝ := by
              rw [comp_apply, real_inner_self_eq_norm_sq]
        _ = ⟪Q g, M (Q g)⟫_ℝ := (inner_apply_eq_inner_cfcSqrt hM0 _ _).symm
        _ = ‖Sx (Q g)‖ ^ 2 + γ * ‖Q g‖ ^ 2 := by
              simp only [M, add_apply, comp_apply, smul_apply, one_apply_eq_self, inner_add_right,
                inner_smul_right, adjoint_inner_right, real_inner_self_eq_norm_sq]
    have hsq_final : ‖(CFC.sqrt M ∘L Q) g‖ ^ 2 ≤ (Real.sqrt (3 * γ) * ‖g‖) ^ 2 := by
      rw [hM_sq, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [norm_nonneg ((CFC.sqrt M ∘L Q) g),
      mul_nonneg (Real.sqrt_nonneg (3 * γ)) (norm_nonneg g)]
  calc ‖CFC.sqrt M ∘L Q‖ ^ 2 ≤ (Real.sqrt (3 * γ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = 3 * γ := Real.sq_sqrt (by positivity)

private lemma cfc_inv_sqrt_add_smul_eq_local {d : Type*} [Fintype d] [DecidableEq d]
    {C : Matrix d d ℝ} (hC : C.PosSemidef) (γ : ℝ) :
    cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (C + γ • (1 : Matrix d d ℝ)) =
      cfc (fun t : ℝ ↦ (Real.sqrt (t + γ))⁻¹) C := by
  have hH := hC.isHermitian
  have hfin := C.finite_real_spectrum
  have hadd : C + γ • (1 : Matrix d d ℝ) = cfc (fun t : ℝ ↦ t + γ) C := by
    rw [cfc_add C (fun t : ℝ ↦ t) (fun _ : ℝ ↦ γ) (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_id' ℝ C hH.isSelfAdjoint, cfc_const γ C hH.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  rw [hadd, ← cfc_comp (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (fun t : ℝ ↦ t + γ) C
    hH.isSelfAdjoint ((hfin.image (fun t : ℝ ↦ t + γ)).continuousOn _) (hfin.continuousOn _)]
  rfl

private lemma dotProduct_mulVec_le_norm_mul_sq_local {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.PosSemidef) (u : d → ℝ) :
    u ⬝ᵥ A *ᵥ u ≤ ‖A‖ * ‖WithLp.toLp 2 u‖ ^ 2 := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    have hle : A ≤ ‖A‖ • (1 : Matrix d d ℝ) := by
      rw [← hA.lambdaMax_eq_norm]
      exact (hA.isHermitian.lambdaMax_le_iff_le_smul_one _).mp le_rfl
    have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg u
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
    have hdot : u ⬝ᵥ u = ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, Real.norm_eq_abs, sq]
    rwa [hdot] at hq
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have h0 : A = 0 := Subsingleton.elim _ _; simp [h0]

private lemma nonempty_powersetCard_fin {m : ℕ} (hmn : m ≤ n) :
    Nonempty {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m} := by
  have hle : m ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hmn
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq hle
  exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩⟩

private lemma measureReal_mono_of_isUniformFintype {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hmn : m ≤ n)
    {S : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}}
    (hS : IsUniformFintype S μ) {A B : Set Ω} (hAB : A ⊆ B) :
    μ.real A ≤ μ.real B := by
  have _ : Nonempty {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m} :=
    nonempty_powersetCard_fin hmn
  have _ : IsProbabilityMeasure μ := hS.isProbabilityMeasure
  exact ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono hAB)

/-- Uniform Nyström covariance-root approximation: under a `κ`-bounded kernel, for `0 < m ≤ n`,
`0 < γ ≤ ‖S_x^* S_x‖`, `0 < δ ≤ 1`, and `m ≥ (2 + 5 κ² / γ) log(4 κ² / (γ δ))`, a uniformly
sampled `m`-subset `S` of `Fin n` satisfies
`‖(I - Π_S) (S_x^* S_x + γ I)^{1/2}‖^2 ≤ 3 γ` with probability at least `1 - δ`. -/
theorem probReal_uniform_nys_approx_cfcSqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (xData : Fin n → X) {κ γ δ : ℝ} (hbk : IsBoundedKernel H₁ κ)
    (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hγC : γ ≤ ‖(stateInputSampleOp H₁ xData).adjoint ∘L stateInputSampleOp H₁ xData‖)
    (hm_bound : (2 + 5 * κ ^ 2 / γ) * Real.log (4 * κ ^ 2 / (γ * δ)) ≤ (m : ℝ))
    {S : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}}
    (hS : IsUniformFintype S μ) :
    1 - δ ≤
      μ.real {ω |
        ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData (S ω).val) ∘L
          CFC.sqrt ((stateInputSampleOp H₁ xData).adjoint ∘L stateInputSampleOp H₁ xData +
            γ • (1 : H₁ →L[ℝ] H₁))‖ ^ 2 ≤ 3 * γ} := by
  have hn : 0 < n := hm.trans_le hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨hκ0, hk_diag⟩ := (isBoundedKernel_iff H₁ κ).mp hbk
  set Sx := stateInputSampleOp H₁ xData
  have hSx_le : ‖Sx‖ ≤ κ := opNorm_stateInputSampleOp_le H₁ hκ0 hk_diag xData
  have hγ_le_κsq : γ ≤ κ ^ 2 := by
    calc γ ≤ ‖Sx.adjoint ∘L Sx‖ := hγC
      _ = ‖Sx‖ * ‖Sx‖ := norm_adjoint_comp_self Sx
      _ ≤ κ * κ := mul_le_mul hSx_le hSx_le (norm_nonneg _) hκ0
      _ = κ ^ 2 := (sq κ).symm
  have hκ : 0 < κ := by
    rcases hκ0.eq_or_lt with rfl | hpos
    · norm_num at hγ_le_κsq; linarith
    · exact hpos
  let V : Submodule ℝ H₁ := Submodule.span ℝ (Set.range fun i : Fin n ↦ featureMap H₁ (xData i))
  have _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  let r := Module.finrank ℝ V
  let e : OrthonormalBasis (Fin r) ℝ V := stdOrthonormalBasis ℝ V
  let v : Fin n → Fin r → ℝ := fun i j ↦ ⟪(e j : H₁), featureMap H₁ (xData i)⟫_ℝ
  have hfeat_mem (i : Fin n) : featureMap H₁ (xData i) ∈ V := Submodule.subset_span ⟨i, rfl⟩
  have hfeat_repr (i : Fin n) :
      e.repr ⟨featureMap H₁ (xData i), hfeat_mem i⟩ = WithLp.toLp 2 (v i) := by
    ext j; simp [v, OrthonormalBasis.repr_apply_apply]
  have hv_norm (i : Fin n) : ‖WithLp.toLp 2 (v i)‖ ≤ κ := by
    rw [← hfeat_repr i, LinearIsometryEquiv.norm_map]
    exact norm_featureMap_le H₁ hκ0 hk_diag (xData i)
  let C : Matrix (Fin r) (Fin r) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (v i) (v i)
  have hC_psd : C.PosSemidef :=
    (Matrix.posSemidef_sum Finset.univ fun i _ ↦
      by simpa using Matrix.posSemidef_vecMulVec_self_star (v i)).smul (inv_nonneg.mpr hn_pos.le)
  let uOf : H₁ → Fin r → ℝ := fun g ↦
    WithLp.ofLp (e.repr ⟨V.starProjection g, V.starProjection_apply_mem g⟩)
  have huOf_dot_feat (g : H₁) (i : Fin n) : v i ⬝ᵥ uOf g = g (xData i) := by
    have h1 :
        ⟪WithLp.toLp 2 (v i),
          e.repr ⟨V.starProjection g, V.starProjection_apply_mem g⟩⟫_ℝ = v i ⬝ᵥ uOf g := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [uOf, dotProduct, mul_comm]
    rw [← h1, ← hfeat_repr i, LinearIsometryEquiv.inner_map_map]
    change ⟪featureMap H₁ (xData i), V.starProjection g⟫_ℝ = g (xData i)
    have hself : V.starProjection (featureMap H₁ (xData i)) = featureMap H₁ (xData i) :=
      V.starProjection_eq_self_iff.mpr (hfeat_mem i)
    rw [← V.inner_starProjection_left_eq_right, hself, featureMap_inner]
  have huOf_norm_le (g : H₁) : ‖WithLp.toLp 2 (uOf g)‖ ≤ ‖g‖ := by
    have heq : WithLp.toLp 2 (uOf g) = e.repr ⟨V.starProjection g, V.starProjection_apply_mem g⟩ :=
      rfl
    rw [heq, LinearIsometryEquiv.norm_map]
    exact (V.starProjection.le_opNorm g).trans
      (mul_le_of_le_one_left (norm_nonneg g) V.starProjection_norm_le)
  have huOf_quad_C (g : H₁) : uOf g ⬝ᵥ (C *ᵥ uOf g) = ‖Sx g‖ ^ 2 := by
    have hmul : C *ᵥ uOf g = (n : ℝ)⁻¹ • ∑ i : Fin n, (v i ⬝ᵥ uOf g) • v i := by
      simp only [C, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.vecMulVec_mulVec,
        op_smul_eq_smul]
    rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_sum]
    have hsum : ∑ i : Fin n, uOf g ⬝ᵥ ((v i ⬝ᵥ uOf g) • v i) = ∑ i : Fin n, (g (xData i)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (uOf g) (v i), huOf_dot_feat, sq]
    rw [hsum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Sx, Real.norm_eq_abs, sq_abs, stateInputSampleOp_apply, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  have hγC_mat : γ ≤ ‖C‖ := by
    have hSx_le_sqrtC : ‖Sx‖ ≤ Real.sqrt ‖C‖ := by
      refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun g ↦ ?_
      have hsq : ‖Sx g‖ ^ 2 ≤ (Real.sqrt ‖C‖ * ‖g‖) ^ 2 := by
        rw [← huOf_quad_C g, mul_pow, Real.sq_sqrt (norm_nonneg C)]
        exact (dotProduct_mulVec_le_norm_mul_sq_local hC_psd (uOf g)).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (huOf_norm_le g) 2) (norm_nonneg C))
      nlinarith [norm_nonneg (Sx g), mul_nonneg (Real.sqrt_nonneg ‖C‖) (norm_nonneg g)]
    calc γ ≤ ‖Sx.adjoint ∘L Sx‖ := hγC
      _ = ‖Sx‖ * ‖Sx‖ := norm_adjoint_comp_self Sx
      _ ≤ Real.sqrt ‖C‖ * Real.sqrt ‖C‖ :=
          mul_le_mul hSx_le_sqrtC hSx_le_sqrtC (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖C‖ := Real.mul_self_sqrt (norm_nonneg C)
  have hr_ne : Nonempty (Fin r) := by
    by_contra h
    have : IsEmpty (Fin r) := not_nonempty_iff.mp h
    have h0 : C = 0 := Subsingleton.elim _ _; rw [h0, norm_zero] at hγC_mat; linarith
  let CγInvSqrt : Matrix (Fin r) (Fin r) ℝ :=
    cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (C + γ • (1 : Matrix (Fin r) (Fin r) ℝ))
  let C_m : Ω → Matrix (Fin r) (Fin r) ℝ :=
    fun ω ↦ (m : ℝ)⁻¹ • ∑ i ∈ (S ω).val, Matrix.vecMulVec (v i) (v i)
  let w : ℝ := Real.log (4 * κ ^ 2 / (γ * δ))
  let β : ℝ := 2 * w / (3 * (m : ℝ)) + Real.sqrt (2 * w * κ ^ 2 / (γ * (m : ℝ)))
  have hw_pos : 0 < w :=
    Real.log_pos ((one_lt_div (mul_pos hγ hδ)).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hδ1 hγ.le]))
  have hβ_le : β ≤ 2 / 3 := nystrom_beta_le_two_thirds hm hκ hγ hw_pos hm_bound
  have hprob := Matrix.one_sub_le_probReal_empiricalCov_nystrom_shrinkage
    hn hm hmn v hκ hγ hδ hδ1 hv_norm hγC_mat hS
  dsimp only at hprob
  let CγSqrt : Matrix (Fin r) (Fin r) ℝ := cfc (fun t : ℝ ↦ Real.sqrt (t + γ)) C
  have hH_C := hC_psd.isHermitian
  have hfin_C := C.finite_real_spectrum
  have hInv_eq : CγInvSqrt = cfc (fun t : ℝ ↦ (Real.sqrt (t + γ))⁻¹) C :=
    cfc_inv_sqrt_add_smul_eq_local hC_psd γ
  have hInv_symm : CγInvSqrt.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  have hSqrt_symm : CγSqrt.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  have hInv_mul_Sqrt : CγInvSqrt * CγSqrt = 1 := by
    rw [hInv_eq, ← cfc_mul _ _ C (hfin_C.continuousOn _) (hfin_C.continuousOn _)]
    calc cfc (fun t : ℝ ↦ (Real.sqrt (t + γ))⁻¹ * Real.sqrt (t + γ)) C
        = cfc (fun _ : ℝ ↦ (1 : ℝ)) C := by
            refine cfc_congr fun t ht ↦ ?_
            rw [hH_C.spectrum_real_eq_range_eigenvalues] at ht; obtain ⟨i, rfl⟩ := ht
            exact inv_mul_cancel₀
              (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hC_psd.eigenvalues_nonneg i) hγ)).ne'
      _ = 1 := by rw [cfc_const (1 : ℝ) C hH_C.isSelfAdjoint, map_one]
  have hSqrt_mul_Sqrt : CγSqrt * CγSqrt = C + γ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [← cfc_mul _ _ C (hfin_C.continuousOn _) (hfin_C.continuousOn _)]
    calc cfc (fun t : ℝ ↦ Real.sqrt (t + γ) * Real.sqrt (t + γ)) C
        = cfc (fun t : ℝ ↦ t + γ) C := by
            refine cfc_congr fun t ht ↦ ?_
            rw [hH_C.spectrum_real_eq_range_eigenvalues] at ht; obtain ⟨i, rfl⟩ := ht
            exact Real.mul_self_sqrt (add_nonneg (hC_psd.eigenvalues_nonneg i) hγ.le)
      _ = C + γ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
            rw [cfc_add C (fun t : ℝ ↦ t) (fun _ : ℝ ↦ γ) (hfin_C.continuousOn _)
                (hfin_C.continuousOn _),
              cfc_id' ℝ C hH_C.isSelfAdjoint, cfc_const γ C hH_C.isSelfAdjoint,
              Algebra.algebraMap_eq_smul_one]
  refine hprob.trans (measureReal_mono_of_isUniformFintype hmn hS fun ω hω ↦ ?_)
  set D : Matrix (Fin r) (Fin r) ℝ := CγInvSqrt * (C - C_m ω) * CγInvSqrt
  have hCm_psd : (C_m ω).PosSemidef := by
    have hsum_psd : (∑ i ∈ (S ω).val, Matrix.vecMulVec (v i) (v i)).PosSemidef := by
      classical
      exact Matrix.posSemidef_sum (S ω).val fun i _ ↦
        by simpa using Matrix.posSemidef_vecMulVec_self_star (v i)
    exact hsum_psd.smul (inv_nonneg.mpr hm_pos.le)
  have hD_symm : D.IsSymm := by
    have hD_herm : D.IsHermitian := by
      have heq_D : D = CγInvSqrtᴴ * (C - C_m ω) * CγInvSqrt := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hInv_symm.eq]
      rw [heq_D]
      exact Matrix.isHermitian_conjTranspose_mul_mul CγInvSqrt (hH_C.sub hCm_psd.isHermitian)
    exact Matrix.isHermitian_iff_isSymm.mp hD_herm
  have hD_le : D ≤ β • (1 : Matrix (Fin r) (Fin r) ℝ) :=
    (hD_symm.lambdaMax_le_iff_le_smul_one β).mp (le_of_lt hω)
  refine opNorm_sub_subsetStateProj_comp_cfcSqrt_sq_le_of_shrinkage H₁ xData (S ω).val
    hγ hβ_le fun g ↦ ?_
  set qg : H₁ := ((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData (S ω).val) g
  set u : Fin r → ℝ := uOf qg
  set z : Fin r → ℝ := CγSqrt *ᵥ u
  have hInv_z : CγInvSqrt *ᵥ z = u := by
    rw [Matrix.mulVec_mulVec, hInv_mul_Sqrt, Matrix.one_mulVec]
  have hCm_u : C_m ω *ᵥ u = 0 := by
    simp only [C_m, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul]
    have hsum0 : ∑ i ∈ (S ω).val, (v i ⬝ᵥ u) • v i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hdot0 : v i ⬝ᵥ u = 0 := by
        rw [huOf_dot_feat qg i, ← featureMap_inner (xData i) qg]
        have hmem_s : featureMap H₁ (xData i) ∈
            subsetLandmarkSubmodule H₁ xData (S ω).val := by
          rw [subsetLandmarkSubmodule_def]; exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
        exact (subsetLandmarkSubmodule H₁ xData (S ω).val).inner_right_of_mem_orthogonal hmem_s
          (by
            simpa only [qg, sub_apply, one_apply_eq_self, subsetStateProj_def] using
              (subsetLandmarkSubmodule H₁ xData (S ω).val).sub_starProjection_mem_orthogonal g)
      rw [hdot0, zero_smul]
    rw [hsum0, smul_zero]
  have hzDz : z ⬝ᵥ (D *ᵥ z) = ‖Sx qg‖ ^ 2 := by
    have h1 : D *ᵥ z = CγInvSqrt *ᵥ ((C - C_m ω) *ᵥ u) := by
      calc D *ᵥ z = (CγInvSqrt * (C - C_m ω)) *ᵥ (CγInvSqrt *ᵥ z) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = CγInvSqrt *ᵥ ((C - C_m ω) *ᵥ u) := by rw [hInv_z, ← Matrix.mulVec_mulVec]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hInv_symm.eq, hInv_z,
      Matrix.sub_mulVec, hCm_u, sub_zero, huOf_quad_C qg]
  have hzz : z ⬝ᵥ z = ‖Sx qg‖ ^ 2 + γ * (u ⬝ᵥ u) := by
    calc z ⬝ᵥ z = u ⬝ᵥ ((CγSqrt * CγSqrt) *ᵥ u) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSqrt_symm.eq,
              Matrix.mulVec_mulVec, dotProduct_comm]
      _ = u ⬝ᵥ ((C + γ • (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ u) := by rw [hSqrt_mul_Sqrt]
      _ = ‖Sx qg‖ ^ 2 + γ * (u ⬝ᵥ u) := by
            rw [Matrix.add_mulVec, dotProduct_add, huOf_quad_C qg, Matrix.smul_mulVec,
              Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hq := (Matrix.le_iff.mp hD_le).re_dotProduct_nonneg z
  simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, hzDz, hzz] at hq
  have hu_le : u ⬝ᵥ u ≤ ‖qg‖ ^ 2 := by
    have hdot : u ⬝ᵥ u = ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hdot]; exact pow_le_pow_left₀ (norm_nonneg _) (huOf_norm_le qg) 2
  have hβ_pos : 0 < β := by
    dsimp only [β]
    linarith [show 0 < 2 * w / (3 * (m : ℝ)) by positivity,
      Real.sqrt_nonneg (2 * w * κ ^ 2 / (γ * (m : ℝ)))]
  exact hq.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hu_le hγ.le) _) hβ_pos.le)

/-- Uniform Nyström adjoint-sampling approximation: under a `κ`-bounded kernel, for `0 < m ≤ n`,
`0 < γ ≤ ‖S_x^* S_x‖`, `0 < δ ≤ 1`, and `m ≥ (2 + 5 κ² / γ) log(4 κ² / (γ δ))`, a uniformly
sampled `m`-subset `S` of `Fin n` satisfies `‖(I - Π_S) S_x^*‖^2 ≤ 3 γ` with probability at least
`1 - δ`. -/
theorem probReal_uniform_nys_approx {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (xData : Fin n → X) {κ γ δ : ℝ} (hbk : IsBoundedKernel H₁ κ)
    (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hγC : γ ≤ ‖(stateInputSampleOp H₁ xData).adjoint ∘L stateInputSampleOp H₁ xData‖)
    (hm_bound : (2 + 5 * κ ^ 2 / γ) * Real.log (4 * κ ^ 2 / (γ * δ)) ≤ (m : ℝ))
    {S : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}}
    (hS : IsUniformFintype S μ) :
    1 - δ ≤
      μ.real {ω |
        ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData (S ω).val) ∘L
          (stateInputSampleOp H₁ xData).adjoint‖ ^ 2 ≤ 3 * γ} :=
  (probReal_uniform_nys_approx_cfcSqrt H₁ hm hmn xData hbk hγ hδ hδ1 hγC hm_bound hS).trans
    (measureReal_mono_of_isUniformFintype hmn hS fun ω hω ↦
      (pow_le_pow_left₀ (norm_nonneg _)
        (opNorm_sub_subsetStateProj_comp_adjoint_le_cfcSqrt H₁ xData (S ω).val hγ.le) 2).trans hω)

private lemma five_sixteenths_lt_log_eight_fifths :
    (5 / 16 : ℝ) < Real.log (8 / 5) := by
  have h1 : (11 / 16 : ℝ) ≤ (Real.exp (5 / 16))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(5 / 16 : ℝ))]
  have hpos := Real.exp_pos (5 / 16 : ℝ)
  have hmul : (11 / 16 : ℝ) * Real.exp (5 / 16) ≤ 1 := by
    calc (11 / 16 : ℝ) * Real.exp (5 / 16)
        ≤ (Real.exp (5 / 16))⁻¹ * Real.exp (5 / 16) := mul_le_mul_of_nonneg_right h1 hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hlog := Real.log_lt_log hpos (show Real.exp (5 / 16) < 8 / 5 by linarith)
  rwa [Real.log_exp] at hlog

private lemma probReal_single_channel_halfcov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (xData : Fin n → X) {κ δ : ℝ} (hbk : IsBoundedKernel H₁ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {S : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}}
    (hS : IsUniformFintype S μ) :
    1 - δ / 2 ≤
      μ.real {ω |
        ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData (S ω).val) ∘L
          (stateInputSampleOp H₁ xData).adjoint‖ ≤
          4 * κ * Real.sqrt (3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * δ)))} := by
  have _ : Nonempty {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m} :=
    nonempty_powersetCard_fin hmn
  have _ : IsProbabilityMeasure μ := hS.isProbabilityMeasure
  obtain ⟨hκ0, hk_diag⟩ := (isBoundedKernel_iff H₁ κ).mp hbk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  set L : ℝ := Real.log (8 * (m : ℝ) / (5 * δ))
  have harg_ge : (8 / 5 : ℝ) ≤ 8 * (m : ℝ) / (5 * δ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hL_gt : (5 / 16 : ℝ) < L :=
    five_sixteenths_lt_log_eight_fifths.trans_le (Real.log_le_log (by norm_num) harg_ge)
  have hL_pos : 0 < L := by linarith
  set Sx := stateInputSampleOp H₁ xData
  have hSx_le : ‖Sx‖ ≤ κ := opNorm_stateInputSampleOp_le H₁ hκ0 hk_diag xData
  rcases hκ0.eq_or_lt with rfl | hκ
  · have huniv :
        {ω | ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData (S ω).val) ∘L Sx.adjoint‖ ≤
          4 * (0 : ℝ) * Real.sqrt (3 / (m : ℝ) * L)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, mul_zero, zero_mul]
      calc ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData (S ω).val) ∘L Sx.adjoint‖
          ≤ ‖(1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData (S ω).val‖ * ‖Sx.adjoint‖ :=
            opNorm_comp_le _ _
        _ ≤ 1 * 0 := mul_le_mul (opNorm_sub_subsetStateProj_le_one H₁ xData (S ω).val)
            (by rw [norm_adjoint_eq]; exact hSx_le) (norm_nonneg _) zero_le_one
        _ = 0 := mul_zero 1
    rw [huniv, probReal_univ]; linarith
  · set γ₀ : ℝ := 16 * κ ^ 2 * L / (m : ℝ)
    have hγ₀_pos : 0 < γ₀ := by positivity
    have hsqrt_3γ₀ : Real.sqrt (3 * γ₀) = 4 * κ * Real.sqrt (3 / (m : ℝ) * L) := by
      have hrew : 3 * γ₀ = (4 * κ) ^ 2 * (3 / (m : ℝ) * L) := by
        dsimp only [γ₀]; field_simp [hm_pos.ne']; ring
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    by_cases hcase : ‖Sx.adjoint ∘L Sx‖ < γ₀
    · have huniv :
          {ω | ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData (S ω).val) ∘L Sx.adjoint‖ ≤
            4 * κ * Real.sqrt (3 / (m : ℝ) * L)} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [← hsqrt_3γ₀]
        refine Real.le_sqrt_of_sq_le ?_
        have h1 :
            ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData (S ω).val) ∘L Sx.adjoint‖ ≤ ‖Sx‖ := by
          calc ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData (S ω).val) ∘L Sx.adjoint‖
              ≤ ‖(1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData (S ω).val‖ * ‖Sx.adjoint‖ :=
                opNorm_comp_le _ _
            _ ≤ 1 * ‖Sx‖ := mul_le_mul (opNorm_sub_subsetStateProj_le_one H₁ xData (S ω).val)
                (by rw [norm_adjoint_eq]) (norm_nonneg _) zero_le_one
            _ = ‖Sx‖ := one_mul _
        calc ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xData (S ω).val) ∘L Sx.adjoint‖ ^ 2
            ≤ ‖Sx‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = ‖Sx.adjoint ∘L Sx‖ := by rw [norm_adjoint_comp_self, sq]
          _ ≤ 3 * γ₀ := by linarith
      rw [huniv, probReal_univ]; linarith
    · push Not at hcase
      have hγ₀_le_κsq : γ₀ ≤ κ ^ 2 := by
        calc γ₀ ≤ ‖Sx.adjoint ∘L Sx‖ := hcase
          _ = ‖Sx‖ * ‖Sx‖ := norm_adjoint_comp_self Sx
          _ ≤ κ * κ := mul_le_mul hSx_le hSx_le (norm_nonneg _) hκ0
          _ = κ ^ 2 := (sq κ).symm
      have h16L_le_m : 16 * L ≤ (m : ℝ) := by
        have h1 : 16 * κ ^ 2 * L ≤ κ ^ 2 * (m : ℝ) := (div_le_iff₀ hm_pos).mp hγ₀_le_κsq
        exact le_of_mul_le_mul_left (by linarith : κ ^ 2 * (16 * L) ≤ κ ^ 2 * (m : ℝ))
          (pow_pos hκ 2)
      have hlog_le : Real.log (4 * κ ^ 2 / (γ₀ * (δ / 2))) ≤ L := by
        have harg_le : 4 * κ ^ 2 / (γ₀ * (δ / 2)) ≤ 8 * (m : ℝ) / (5 * δ) := by
          have hrew : 4 * κ ^ 2 / (γ₀ * (δ / 2)) = (8 * (m : ℝ) / (5 * δ)) * (5 / (16 * L)) := by
            dsimp only [γ₀]; field_simp [hm_pos.ne', hκ.ne', hL_pos.ne', hδ.ne']; ring
          rw [hrew]
          exact mul_le_of_le_one_right (by positivity)
            ((div_le_one (by positivity)).mpr (by linarith))
        exact Real.log_le_log (by positivity) harg_le
      have hm_bound :
          (2 + 5 * κ ^ 2 / γ₀) * Real.log (4 * κ ^ 2 / (γ₀ * (δ / 2))) ≤ (m : ℝ) := by
        have h5_eq : 5 * κ ^ 2 / γ₀ = 5 * (m : ℝ) / (16 * L) := by
          dsimp only [γ₀]; field_simp [hm_pos.ne', hκ.ne', hL_pos.ne']
        calc (2 + 5 * κ ^ 2 / γ₀) * Real.log (4 * κ ^ 2 / (γ₀ * (δ / 2)))
            ≤ (2 + 5 * κ ^ 2 / γ₀) * L := mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = 2 * L + 5 * (m : ℝ) / 16 := by
              rw [h5_eq, add_mul]; congr 1; field_simp [hL_pos.ne']
          _ ≤ (m : ℝ) := by linarith
      exact (probReal_uniform_nys_approx H₁ hm hmn xData hbk hγ₀_pos
        (by positivity : 0 < δ / 2) (by linarith : δ / 2 ≤ 1) hcase hm_bound hS).trans
        (measureReal_mono_of_isUniformFintype hmn hS fun ω hω ↦ by
          rw [← hsqrt_3γ₀]; exact Real.le_sqrt_of_sq_le hω)

/-- Joint high-probability Nyström input and output half-covariance approximation bound in
subset-projection form: under a `κ`-bounded kernel, for `0 < m ≤ n`, `0 < δ ≤ 1`, and uniform
`m`-subset random variables `SIn` and `SOut`,
`max(‖(I - Π_{SIn}) S_x^*‖, ‖(I - Π_{SOut}) Z_x^*‖) ≤ 4 κ √(3 log(8m/(5δ)) / m)` holds with
probability at least `1 - δ`. -/
theorem probReal_bound_Pin_Pout_halfcov_subset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (xIn xOut : Fin n → X) {κ δ : ℝ} (hbk : IsBoundedKernel H₁ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {SIn SOut : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}}
    (hSIn : IsUniformFintype SIn μ) (hSOut : IsUniformFintype SOut μ) :
    1 - δ ≤
      μ.real {ω |
        max ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xIn (SIn ω).val) ∘L
              (stateInputSampleOp H₁ xIn).adjoint‖
            ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xOut (SOut ω).val) ∘L
              (stateOutputSampleOp H₁ xOut).adjoint‖ ≤
          4 * κ * Real.sqrt (3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * δ)))} := by
  have _ : Nonempty {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m} :=
    nonempty_powersetCard_fin hmn
  have _ : IsProbabilityMeasure μ := hSIn.isProbabilityMeasure
  set B : ℝ := 4 * κ * Real.sqrt (3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * δ)))
  let E₁ : Set Ω := {ω |
    ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xIn (SIn ω).val) ∘L
      (stateInputSampleOp H₁ xIn).adjoint‖ ≤ B}
  let E₂ : Set Ω := {ω |
    ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xOut (SOut ω).val) ∘L
      (stateOutputSampleOp H₁ xOut).adjoint‖ ≤ B}
  have hE₁_prob : 1 - δ / 2 ≤ μ.real E₁ :=
    probReal_single_channel_halfcov H₁ hm hmn xIn hbk hδ hδ1 hSIn
  have hE₂_prob : 1 - δ / 2 ≤ μ.real E₂ := by
    simpa only [E₂, B, stateOutputSampleOp_def] using
      probReal_single_channel_halfcov H₁ hm hmn xOut hbk hδ hδ1 hSOut
  have hE₁_meas : MeasurableSet E₁ :=
    hSIn.measurable_preimage
      {a | ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xIn a.val) ∘L
        (stateInputSampleOp H₁ xIn).adjoint‖ ≤ B}
  have hE₂_meas : MeasurableSet E₂ :=
    hSOut.measurable_preimage
      {a | ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xOut a.val) ∘L
        (stateOutputSampleOp H₁ xOut).adjoint‖ ≤ B}
  have hinter_eq :
      {ω | max ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xIn (SIn ω).val) ∘L
            (stateInputSampleOp H₁ xIn).adjoint‖
          ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xOut (SOut ω).val) ∘L
            (stateOutputSampleOp H₁ xOut).adjoint‖ ≤ B} = E₁ ∩ E₂ := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E₁, E₂]; exact max_le_iff
  rw [hinter_eq]
  have hcompl_inter : μ.real ((E₁ ∩ E₂)ᶜ) ≤ δ := by
    rw [Set.compl_inter]
    calc μ.real (E₁ᶜ ∪ E₂ᶜ) ≤ μ.real E₁ᶜ + μ.real E₂ᶜ := measureReal_union_le _ _
      _ = (1 - μ.real E₁) + (1 - μ.real E₂) := by
          rw [probReal_compl_eq_one_sub hE₁_meas, probReal_compl_eq_one_sub hE₂_meas]
      _ ≤ δ := by linarith
  linarith [probReal_compl_eq_one_sub (μ := μ) (hE₁_meas.inter hE₂_meas)]

/-- Joint high-probability Nyström input and output half-covariance approximation bound for
`inStateProj` and `outStateProj` on canonical subset landmarks: under a `κ`-bounded kernel, for
`0 < m ≤ n`, `0 < δ ≤ 1`, and uniform `m`-subset random variables `SIn` and `SOut`,
`max(‖(I - Π_{in,x}) S_x^*‖, ‖(I - Π_{out,x}) Z_x^*‖) ≤ 4 κ √(3 log(8m/(5δ)) / m)` holds with
probability at least `1 - δ`. -/
theorem probReal_bound_Pin_Pout_halfcov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (xIn xOut : Fin n → X) {κ δ : ℝ} (hbk : IsBoundedKernel H₁ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {SIn SOut : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}}
    (hSIn : IsUniformFintype SIn μ) (hSOut : IsUniformFintype SOut μ) :
    1 - δ ≤
      μ.real {ω |
        max ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ (subsetLandmarks xIn (SIn ω))) ∘L
              (stateInputSampleOp H₁ xIn).adjoint‖
            ‖((1 : H₁ →L[ℝ] H₁) - outStateProj H₁ (subsetLandmarks xOut (SOut ω))) ∘L
              (stateOutputSampleOp H₁ xOut).adjoint‖ ≤
          4 * κ * Real.sqrt (3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * δ)))} := by
  simpa only [inStateProj_subsetLandmarks, outStateProj_subsetLandmarks] using
    probReal_bound_Pin_Pout_halfcov_subset H₁ hm hmn xIn xOut hbk hδ hδ1 hSIn hSOut

/-- Finite-sample high-probability operator-norm convergence rate for the Nyström Koopman
transition operator `G̃ - G`: under a `κ`-bounded kernel, for any `γ > 0`, `0 < m ≤ n`,
`0 < δ ≤ 1`, and uniform `m`-subset landmark draws `SIn` and `SOut`, with probability at least
`1 - δ`,
`‖G̃ - G‖ ≤ (κ / γ + 1 / √γ) * 4 κ √(3 / m * log(8m / (5δ))) + (48 κ³ / γ^{3/2}) * (1 / m) *`
`log(8m / (5δ))`. -/
theorem probReal_bound_G_nG_opnorm {U Ω : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (xIn xOut : Fin n → X) (uIn : Fin n → U)
    {κ γ δ : ℝ} (hbk : IsBoundedKernel H₁ κ) (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {SIn SOut : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}}
    (hSIn : IsUniformFintype SIn μ) (hSOut : IsUniformFintype SOut μ) :
    1 - δ ≤
      μ.real {ω |
        ‖nystromTransitionOp H₁ xIn xOut uIn
            (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ -
          koopmanTransitionOp H₁ xIn xOut uIn γ‖ ≤
          (κ / γ + 1 / Real.sqrt γ) *
              (4 * κ * Real.sqrt (3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * δ)))) +
            (48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)) * (1 / (m : ℝ)) *
              Real.log (8 * (m : ℝ) / (5 * δ))} := by
  obtain ⟨hκ0, hk_diag⟩ := (isBoundedKernel_iff H₁ κ).mp hbk
  have hZ : ‖stateOutputSampleOp H₁ xOut‖ ≤ κ := opNorm_stateOutputSampleOp_le H₁ hκ0 hk_diag xOut
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  set L : ℝ := Real.log (8 * (m : ℝ) / (5 * δ))
  have harg_ge : (8 / 5 : ℝ) ≤ 8 * (m : ℝ) / (5 * δ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hL_pos : 0 < L :=
    five_sixteenths_lt_log_eight_fifths.trans_le (Real.log_le_log (by norm_num) harg_ge) |>.trans'
      (by norm_num)
  set B : ℝ := 4 * κ * Real.sqrt (3 / (m : ℝ) * L)
  refine (probReal_bound_Pin_Pout_halfcov H₁ hm hmn xIn xOut hbk hδ hδ1 hSIn hSOut).trans
    (measureReal_mono_of_isUniformFintype hmn hSIn fun ω hω ↦ ?_)
  have hω' :
      max ‖((1 : H₁ →L[ℝ] H₁) - inStateProj H₁ (subsetLandmarks xIn (SIn ω))) ∘L
            (stateInputSampleOp H₁ xIn).adjoint‖
          ‖((1 : H₁ →L[ℝ] H₁) - outStateProj H₁ (subsetLandmarks xOut (SOut ω))) ∘L
            (stateOutputSampleOp H₁ xOut).adjoint‖ ≤ B := hω
  obtain ⟨hIn, hOut⟩ := max_le_iff.mp hω'
  have hdet := opNorm_nystromTransitionOp_sub_le_deterministic H₁ xIn xOut uIn
    (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) hγ hκ0 hZ
  have hrpow_inv_sqrt : γ ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt γ := by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, one_div]
  have hB_sq : B ^ 2 = 48 * κ ^ 2 * (1 / (m : ℝ)) * L := by
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  calc ‖nystromTransitionOp H₁ xIn xOut uIn
          (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ -
        koopmanTransitionOp H₁ xIn xOut uIn γ‖
      ≤ (κ / γ) * B + (κ / γ ^ (3 / 2 : ℝ)) * B ^ 2 + γ ^ (-(1 / 2 : ℝ)) * B :=
        hdet.trans (by gcongr)
    _ = (κ / γ + 1 / Real.sqrt γ) * B +
          (48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)) * (1 / (m : ℝ)) * L := by
        rw [hrpow_inv_sqrt, hB_sq]; ring

/-- Finite-sample high-probability operator-norm convergence rate for the Nyström state operator
`Ã - A`. -/
theorem probReal_bound_A_nA_opnorm {U Ω : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (xIn xOut : Fin n → X) (uIn : Fin n → U)
    {κ γ δ : ℝ} (hbk : IsBoundedKernel H₁ κ) (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {SIn SOut : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}}
    (hSIn : IsUniformFintype SIn μ) (hSOut : IsUniformFintype SOut μ) :
    1 - δ ≤
      μ.real {ω |
        ‖nystromStateOp H₁ xIn xOut uIn
            (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ -
          koopmanStateOp H₁ xIn xOut uIn γ‖ ≤
          (κ / γ + 1 / Real.sqrt γ) *
              (4 * κ * Real.sqrt (3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * δ)))) +
            (48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)) * (1 / (m : ℝ)) *
              Real.log (8 * (m : ℝ) / (5 * δ))} :=
  (probReal_bound_G_nG_opnorm H₁ hm hmn xIn xOut uIn hbk hγ hδ hδ1 hSIn hSOut).trans
    (measureReal_mono_of_isUniformFintype hmn hSIn fun _ω hω ↦
      (opNorm_nystromStateOp_sub_le_opNorm_transition H₁ xIn xOut uIn _ _ γ).trans hω)

/-- Finite-sample high-probability operator-norm convergence rate for the Nyström control input
operator `B̃ - B`. -/
theorem probReal_bound_B_nB_opnorm {U Ω : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (xIn xOut : Fin n → X) (uIn : Fin n → U)
    {κ γ δ : ℝ} (hbk : IsBoundedKernel H₁ κ) (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {SIn SOut : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}}
    (hSIn : IsUniformFintype SIn μ) (hSOut : IsUniformFintype SOut μ) :
    1 - δ ≤
      μ.real {ω |
        ‖nystromCtrlOpB H₁ xIn xOut uIn
            (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ -
          koopmanCtrlOpB H₁ xIn xOut uIn γ‖ ≤
          (κ / γ + 1 / Real.sqrt γ) *
              (4 * κ * Real.sqrt (3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * δ)))) +
            (48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)) * (1 / (m : ℝ)) *
              Real.log (8 * (m : ℝ) / (5 * δ))} :=
  (probReal_bound_G_nG_opnorm H₁ hm hmn xIn xOut uIn hbk hγ hδ hδ1 hSIn hSOut).trans
    (measureReal_mono_of_isUniformFintype hmn hSIn fun _ω hω ↦
      (opNorm_nystromCtrlOpB_sub_le_opNorm_transition H₁ xIn xOut uIn _ _ γ).trans hω)

/-- Joint finite-sample high-probability operator-norm convergence rate simultaneously bounding
`‖G̃ - G‖`, `‖Ã - A‖`, and `‖B̃ - B‖` on a single event of probability at least `1 - δ`. -/
theorem probReal_bound_G_A_B_opnorm {U Ω : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (xIn xOut : Fin n → X) (uIn : Fin n → U)
    {κ γ δ : ℝ} (hbk : IsBoundedKernel H₁ κ) (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {SIn SOut : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}}
    (hSIn : IsUniformFintype SIn μ) (hSOut : IsUniformFintype SOut μ) :
    let rhs :=
      (κ / γ + 1 / Real.sqrt γ) *
          (4 * κ * Real.sqrt (3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * δ)))) +
        (48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)) * (1 / (m : ℝ)) * Real.log (8 * (m : ℝ) / (5 * δ))
    1 - δ ≤
      μ.real {ω |
        ‖nystromTransitionOp H₁ xIn xOut uIn
            (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ -
          koopmanTransitionOp H₁ xIn xOut uIn γ‖ ≤ rhs ∧
        ‖nystromStateOp H₁ xIn xOut uIn
            (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ -
          koopmanStateOp H₁ xIn xOut uIn γ‖ ≤ rhs ∧
        ‖nystromCtrlOpB H₁ xIn xOut uIn
            (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ -
          koopmanCtrlOpB H₁ xIn xOut uIn γ‖ ≤ rhs} := by
  intro rhs
  exact (probReal_bound_G_nG_opnorm H₁ hm hmn xIn xOut uIn hbk hγ hδ hδ1 hSIn hSOut).trans
    (measureReal_mono_of_isUniformFintype hmn hSIn fun ω hω ↦
      ⟨hω, (opNorm_nystromStateOp_sub_le_opNorm_transition H₁ xIn xOut uIn _ _ γ).trans hω,
        (opNorm_nystromCtrlOpB_sub_le_opNorm_transition H₁ xIn xOut uIn _ _ γ).trans hω⟩)

end ProbabilisticNystrom

/-! ### Concrete Two-Dimensional RKHS Non-Vacuity Witness -/

section Witness

private lemma isUniformFintype_proj_prod {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    let μ₂ : Measure (α × α) := (Fintype.card (α × α) : ℝ≥0∞)⁻¹ • Measure.count
    IsUniformFintype (Prod.fst : α × α → α) μ₂ ∧
      IsUniformFintype (Prod.snd : α × α → α) μ₂ := by
  intro μ₂
  have hU : IsUniformFintype (id : α × α → α × α) μ₂ :=
    isUniformFintype_iff.mpr ⟨fun p ↦ measurableSet_singleton p, fun p ↦ by
      simp [μ₂, Measure.count_singleton']⟩
  have _ : IsProbabilityMeasure μ₂ := hU.isProbabilityMeasure
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : (Fintype.card α : ℝ) / ((Fintype.card α : ℝ) * (Fintype.card α : ℝ)) =
      (Fintype.card α : ℝ)⁻¹ := by field_simp [hcard_pos.ne']
  have hfin_ne : (Fintype.card α : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  classical
  refine ⟨isUniformFintype_iff.mpr ⟨fun a ↦ measurable_fst (measurableSet_singleton a), fun a ↦ ?_⟩,
    isUniformFintype_iff.mpr ⟨fun b ↦ measurable_snd (measurableSet_singleton b), fun b ↦ ?_⟩⟩
  · have hpre : (Prod.fst : α × α → α) ⁻¹' {a} =
        (({a} ×ˢ (Finset.univ : Finset α) : Finset (α × α)) : Set (α × α)) := by
      ext ⟨x, y⟩; simp [eq_comm]
    have hreal := hU.measureReal_preimage_finset ({a} ×ˢ (Finset.univ : Finset α))
    rw [Set.preimage_id, ← hpre, Finset.card_product, Finset.card_singleton, one_mul,
      Finset.card_univ, Fintype.card_prod, Nat.cast_mul, hdiv] at hreal
    have htoReal : (μ₂ (Prod.fst ⁻¹' {a})).toReal = ((Fintype.card α : ℝ≥0∞)⁻¹).toReal := by
      simpa [Measure.real, ENNReal.toReal_inv] using hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₂ _) hfin_ne).mp htoReal
  · have hpre : (Prod.snd : α × α → α) ⁻¹' {b} =
        (((Finset.univ : Finset α) ×ˢ {b} : Finset (α × α)) : Set (α × α)) := by
      ext ⟨x, y⟩; simp [eq_comm]
    have hreal := hU.measureReal_preimage_finset ((Finset.univ : Finset α) ×ˢ {b})
    rw [Set.preimage_id, ← hpre, Finset.card_product, Finset.card_singleton, mul_one,
      Finset.card_univ, Fintype.card_prod, Nat.cast_mul, hdiv] at hreal
    have htoReal : (μ₂ (Prod.snd ⁻¹' {b})).toReal = ((Fintype.card α : ℝ≥0∞)⁻¹).toReal := by
      simpa [Measure.real, ENNReal.toReal_inv] using hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₂ _) hfin_ne).mp htoReal

/-- Concrete two-dimensional RKHS non-vacuity witness (`X = Fin 2`, `U = EuclideanSpace ℝ (Fin 1)`,
`n = 50`, `m = 48`, `κ = 1`, `γ = 1 / 2`, `δ = 1 / 2`) with distinct independent uniform input and
output `m`-subset landmark draws: verifies all hypotheses and conclusions of
`probReal_uniform_nys_approx_cfcSqrt`, `probReal_bound_Pin_Pout_halfcov`, and
`probReal_bound_G_A_B_opnorm`. -/
theorem witness_nystromRate_rkhs_finTwo :
    let K : Matrix (Fin 2) (Fin 2) (ℝ →L[ℝ] ℝ) := 1
    let _ : Fact K.PosSemidef := ⟨Matrix.PosDef.one.posSemidef⟩
    let H₁ := RKHS.OfKernel K
    let xIn : Fin 50 → Fin 2 := fun i ↦ if i.val < 25 then 0 else 1
    let xOut : Fin 50 → Fin 2 := fun i ↦ if i.val < 25 then 1 else 0
    let uIn : Fin 50 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ if i.val < 25 then WithLp.toLp 2 ![1] else 0
    let α := {s : Finset (Fin 50) // s ∈ (Finset.univ : Finset (Fin 50)).powersetCard 48}
    let μ₂ : Measure (α × α) := (Fintype.card (α × α) : ℝ≥0∞)⁻¹ • Measure.count
    let SIn : α × α → α := Prod.fst
    let SOut : α × α → α := Prod.snd
    let rhs : ℝ :=
      ((1 : ℝ) / (1 / 2) + 1 / Real.sqrt (1 / 2)) *
          (4 * 1 * Real.sqrt (3 / (48 : ℝ) * Real.log (8 * (48 : ℝ) / (5 * (1 / 2))))) +
        (48 * (1 : ℝ) ^ 3 / (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) * (1 / (48 : ℝ)) *
          Real.log (8 * (48 : ℝ) / (5 * (1 / 2)))
    IsBoundedKernel H₁ 1 ∧
      (1 / 2 : ℝ) ≤ ‖(stateInputSampleOp H₁ xIn).adjoint ∘L stateInputSampleOp H₁ xIn‖ ∧
      (2 + 5 * (1 : ℝ) ^ 2 / (1 / 2)) *
          Real.log (4 * (1 : ℝ) ^ 2 / ((1 / 2) * (1 / 2))) ≤ (48 : ℝ) ∧
      SIn ≠ SOut ∧
      (1 / 2 : ℝ) ≤
        μ₂.real {ω |
          ‖((1 : H₁ →L[ℝ] H₁) - subsetStateProj H₁ xIn (SIn ω).val) ∘L
            CFC.sqrt ((stateInputSampleOp H₁ xIn).adjoint ∘L stateInputSampleOp H₁ xIn +
              (1 / 2 : ℝ) • (1 : H₁ →L[ℝ] H₁))‖ ^ 2 ≤ 3 * (1 / 2 : ℝ)} ∧
      (1 / 2 : ℝ) ≤
        μ₂.real {ω |
          ‖nystromTransitionOp H₁ xIn xOut uIn
              (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) (1 / 2) -
            koopmanTransitionOp H₁ xIn xOut uIn (1 / 2)‖ ≤ rhs ∧
          ‖nystromStateOp H₁ xIn xOut uIn
              (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) (1 / 2) -
            koopmanStateOp H₁ xIn xOut uIn (1 / 2)‖ ≤ rhs ∧
          ‖nystromCtrlOpB H₁ xIn xOut uIn
              (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) (1 / 2) -
            koopmanCtrlOpB H₁ xIn xOut uIn (1 / 2)‖ ≤ rhs} := by
  intro K _ H₁ xIn xOut uIn α μ₂ SIn SOut rhs
  have hker : RKHS.kernel H₁ = K := RKHS.OfKernel.kernel_ofKernel
  have hbk : IsBoundedKernel H₁ 1 := by
    rw [isBoundedKernel_iff]; refine ⟨zero_le_one, fun x ↦ ?_⟩; rw [hker]; fin_cases x <;> simp [K]
  have hf0_norm : ‖featureMap H₁ (0 : Fin 2)‖ = 1 := by
    have hsq : ‖featureMap H₁ (0 : Fin 2)‖ ^ 2 = 1 := by rw [norm_featureMap_sq, hker]; simp [K]
    nlinarith [norm_nonneg (featureMap H₁ (0 : Fin 2))]
  have hSx_f0 : ‖stateInputSampleOp H₁ xIn (featureMap H₁ (0 : Fin 2))‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin 50, ‖stateInputSampleOp H₁ xIn (featureMap H₁ (0 : Fin 2)) i‖ ^ 2 =
        ∑ i : Fin 50, if i.val < 25 then (50 : ℝ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, stateInputSampleOp_apply, featureMap_apply, hker]
      dsimp only [xIn]; split_ifs with hi
      · rw [show K 0 0 1 = 1 by simp [K], mul_one, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      · rw [show K 1 0 1 = 0 by simp [K], mul_zero, sq, zero_mul]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [(by decide : (Finset.univ.filter fun i : Fin 50 ↦ i.val < 25).card = 25)]; norm_num
  have hγC : (1 / 2 : ℝ) ≤ ‖(stateInputSampleOp H₁ xIn).adjoint ∘L stateInputSampleOp H₁ xIn‖ := by
    have hle := (stateInputSampleOp H₁ xIn).le_opNorm (featureMap H₁ (0 : Fin 2))
    rw [hf0_norm, mul_one] at hle
    calc (1 / 2 : ℝ) = ‖stateInputSampleOp H₁ xIn (featureMap H₁ (0 : Fin 2))‖ ^ 2 := hSx_f0.symm
      _ ≤ ‖stateInputSampleOp H₁ xIn‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ‖(stateInputSampleOp H₁ xIn).adjoint ∘L stateInputSampleOp H₁ xIn‖ := by
          rw [norm_adjoint_comp_self, sq]
  have hm_bound : (2 + 5 * (1 : ℝ) ^ 2 / (1 / 2)) *
      Real.log (4 * (1 : ℝ) ^ 2 / ((1 / 2) * (1 / 2))) ≤ (48 : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      simpa only [Real.log_exp] using Real.log_le_log zero_lt_two
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
    rw [show (4 * (1 : ℝ) ^ 2 / ((1 / 2) * (1 / 2))) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
    norm_num; linarith
  have _ : Nonempty α := nonempty_powersetCard_fin (by decide : 48 ≤ 50)
  obtain ⟨hSIn, hSOut⟩ := isUniformFintype_proj_prod (α := α)
  have hne_S : SIn ≠ SOut := by
    intro h
    have hs_mem {k : Fin 50} (hk : k ≠ 0) :
        (Finset.univ.erase 0).erase k ∈ (Finset.univ : Finset (Fin 50)).powersetCard 48 := by
      rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hval : (Finset.univ.erase (0 : Fin 50)).erase 1 = (Finset.univ.erase 0).erase 2 :=
      congrArg Subtype.val (congrFun h (⟨_, hs_mem (by decide)⟩, ⟨_, hs_mem (by decide)⟩))
    have hmem : (1 : Fin 50) ∈ (Finset.univ.erase (0 : Fin 50)).erase 2 := by simp
    rw [← hval] at hmem; exact (by simp : (1 : Fin 50) ∉ (Finset.univ.erase 0).erase 1) hmem
  have hprob8 := probReal_uniform_nys_approx_cfcSqrt H₁ (m := 48) (by decide) (by decide) xIn hbk
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hγC hm_bound hSIn
  have hprob5 := probReal_bound_G_A_B_opnorm H₁ (m := 48) (by decide) (by decide) xIn xOut uIn hbk
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hSIn hSOut
  rw [(by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2)] at hprob8 hprob5
  exact ⟨hbk, hγC, hm_bound, hne_S, hprob8, hprob5⟩

end Witness

end Papers.arxiv_2403_02811.NystromRate
