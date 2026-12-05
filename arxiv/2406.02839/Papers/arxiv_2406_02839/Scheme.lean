

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Beom Kwon, Arun Prakash, "Scalar
   auxiliary variable (SAV) stabilization of implicit-explicit (IMEX) time integration schemes
   for nonlinear structural dynamics", arXiv:2406.02839, https://arxiv.org/abs/2406.02839, DOI:
   https://doi.org/10.1002/nme.7660. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# IMEX-BDF$k$-SAV Time Integration Schemes for Nonlinear Structural Dynamics

Core formulation, linear implicit step well-posedness, temporal-locking recovery, and multi-step
rollouts for Kwon and Prakash (2024), *Scalar auxiliary variable (SAV) stabilization of
implicit-explicit (IMEX) time integration schemes for nonlinear structural dynamics*
(`ch-4thObjective-2SAV.tex`, Sections 2.1--2.3 and Algorithm 1).

## Main declarations

* **Euclidean matrix quadratic forms**:
  `Papers.arxiv_2406_02839.inner_toEuclideanLin_symm`,
  `Papers.arxiv_2406_02839.inner_toEuclideanLin_nonneg`,
  `Papers.arxiv_2406_02839.inner_toEuclideanLin_pos`,
  `Papers.arxiv_2406_02839.exists_pos_forall_norm_sq_le_inner_toEuclideanLin`.
* **Continuous structural dynamics, pseudo-energy, SAV, and dissipation**:
  `Papers.arxiv_2406_02839.SatisfiesStructuralODEAt`,
  `Papers.arxiv_2406_02839.IsStructuralSolution`,
  `Papers.arxiv_2406_02839.pseudoEnergy`, `Papers.arxiv_2406_02839.savScalar`,
  `Papers.arxiv_2406_02839.savTheta`,
  `Papers.arxiv_2406_02839.hasDerivAt_pseudoEnergy`,
  `Papers.arxiv_2406_02839.hasDerivAt_savScalar`.
* **IMEX-BDF$k$ discretization and unique linear solvability**:
  `Papers.arxiv_2406_02839.bdfHistoryWeight`, `Papers.arxiv_2406_02839.bdfExtrapWeight`,
  `Papers.arxiv_2406_02839.bdfHistorySum`, `Papers.arxiv_2406_02839.bdfExtrap`,
  `Papers.arxiv_2406_02839.bdfDiff`,
  `Papers.arxiv_2406_02839.harmonic_pos_real`, `Papers.arxiv_2406_02839.imexEffectiveMatrix`,
  `Papers.arxiv_2406_02839.imexEffectiveMatrix_posDef`,
  `Papers.arxiv_2406_02839.isUnit_imexEffectiveMatrix`,
  `Papers.arxiv_2406_02839.imexEffectiveRHS`, `Papers.arxiv_2406_02839.imexImplicitDisp`,
  `Papers.arxiv_2406_02839.imexImplicitVel`, `Papers.arxiv_2406_02839.imexImplicitAcc`,
  `Papers.arxiv_2406_02839.imexImplicit_iff`,
  `Papers.arxiv_2406_02839.imexImplicit_eq_fExtNext`,
  `Papers.arxiv_2406_02839.imexImplicit_existsUnique`.
* **SAV update, accuracy parameter $\beta^{(k)}$, temporal locking, and multi-step rollouts**:
  `Papers.arxiv_2406_02839.betaParam`, `Papers.arxiv_2406_02839.betaParam_minimal`,
  `Papers.arxiv_2406_02839.savNext`, `Papers.arxiv_2406_02839.savNext_iff_bdfSav`,
  `Papers.arxiv_2406_02839.savRatio`, `Papers.arxiv_2406_02839.savRatio_savNext`,
  `Papers.arxiv_2406_02839.savScale`, `Papers.arxiv_2406_02839.savScalePoly`,
  `Papers.arxiv_2406_02839.savScale_eq_mul_eval_savScalePoly`,
  `Papers.arxiv_2406_02839.imexBdfSavStep`,
  `Papers.arxiv_2406_02839.tendsto_norm_vel_div_pseudoEnergy_zero`,
  `Papers.arxiv_2406_02839.tendsto_norm_disp_div_pseudoEnergy_zero`,
  `Papers.arxiv_2406_02839.savRatio_le_two_mul_div_psi`,
  `Papers.arxiv_2406_02839.savScalar_smul_eq_sq_mul_add_psi`,
  `Papers.arxiv_2406_02839.shiftHistory`, `Papers.arxiv_2406_02839.imexBdfSavState`,
  `Papers.arxiv_2406_02839.imexBdfSavDisp`, `Papers.arxiv_2406_02839.imexBdfSavVel`,
  `Papers.arxiv_2406_02839.imexBdfSavPhi`, `Papers.arxiv_2406_02839.imexBdfSavAlgState`,
  `Papers.arxiv_2406_02839.imexBdfSavAlgDisp`, `Papers.arxiv_2406_02839.imexBdfSavAlgVel`,
  `Papers.arxiv_2406_02839.imexBdfSavAlgPhi`.

## Source correspondence

* `ch-4thObjective-2SAV.tex`:
  - `\label{eqn:4thGDE}`: `SatisfiesStructuralODEAt`, `satisfiesStructuralODEAt_def`,
    `satisfiesStructuralODEAt_iff`, `IsStructuralSolution`, `isStructuralSolution_def`,
    `isStructuralSolution_iff`, `inner_toEuclideanLin_symm`, `inner_toEuclideanLin_nonneg`,
    `inner_toEuclideanLin_pos`, `exists_pos_forall_norm_sq_le_inner_toEuclideanLin`.
  - `\label{eqn:4thEnergy}` and `\label{eqn:4thPsinextstep}`: `pseudoEnergy`, `pseudoEnergy_def`,
    `pseudoEnergy_zero`, `pseudoEnergy_smul`, `two_mul_pseudoEnergy`, `pseudoEnergy_nonneg`,
    `half_inner_vel_le_pseudoEnergy`, `half_inner_disp_le_pseudoEnergy`.
  - `\label{eqn:4thSAV_definition}`: `savScalar`, `savScalar_def`, `savScalar_zero`,
    `le_savScalar`, `savScalar_pos`.
  - `\label{eqn:4thSAV_ODE}`, `\label{eqn:4thSAV_theta}`, and `\label{eqn:4thSAV_thetaL}`:
    `savTheta`, `savTheta_def`, `savTheta_zero_fNL`, `savTheta_nonneg_linear`,
    `savTheta_eq_neg_inner_mass_stiff`, `hasDerivAt_pseudoEnergy`, `hasDerivAt_savScalar`.
  - `\label{eqn:4thGE}`, `\label{eqn:4thBDFvel}`, `\label{eqn:4thBDFacc}`, and `\label{eqn:4thEX}`:
    `bdfHistoryWeight`, `bdfHistoryWeight_def`, `bdfExtrapWeight`, `bdfExtrapWeight_def`,
    `bdfHistorySum`, `bdfHistorySum_def`, `bdfHistorySum_zero`, `bdfHistorySum_add`,
    `bdfHistorySum_sub`, `bdfHistorySum_smul`, `bdfExtrap`, `bdfExtrap_def`, `bdfExtrap_zero`,
    `bdfExtrap_add`, `bdfExtrap_sub`, `bdfExtrap_smul`, `bdfDiff`, `bdfDiff_def`, `bdfDiff_add`,
    `bdfDiff_sub`, `bdfDiff_smul`, `bdfDiff_sub_same_hist`, `harmonic_nonneg_real`,
    `harmonic_pos_real`, `imexEffectiveMatrix`, `imexEffectiveMatrix_def`,
    `imexEffectiveMatrix_posDef`, `isUnit_imexEffectiveMatrix`, `imexEffectiveRHS`,
    `imexEffectiveRHS_def`, `imexEffectiveMatrix_mul_eq_rhs_iff`, `imexImplicitDisp`,
    `imexImplicitDisp_def`, `imexImplicitVel`, `imexImplicitVel_def`, `imexImplicitAcc`,
    `imexImplicitAcc_def`, `imexImplicit_iff`, `imexImplicit_eq_fExtNext`,
    `imexImplicit_existsUnique`.
  - `\label{eqn:4thBDFSAV}`, `\label{eqn:4thTimestepping2}`, `\label{eqn:4thupdated}`,
    `\label{eqn:4thupsilon}`, `\label{eqn:4thxi}`, `\label{eqn:4thbetaPara}`, and
    `\label{eqn:4thXi1}`: `betaParam`, `betaParam_def`, `betaParam_eq`, `one_le_betaParam`,
    `two_mul_betaParam_gt`, `add_two_le_two_mul_betaParam`, `betaParam_minimal`, `savNext`,
    `savNext_def`, `savNext_iff_bdfSav`, `savRatio`, `savRatio_def`, `savRatio_nonneg`,
    `savNext_sub_eq`, `savRatio_savNext`, `savScale`, `savScale_def`, `savScale_zero`,
    `savScale_one`, `savScalePoly`, `savScalePoly_def`, `savScale_eq_mul_eval_savScalePoly`,
    `imexBdfSavStep`, `imexBdfSavStep_def`, `imexBdfSavStep_fst`, `imexBdfSavStep_snd_fst`,
    `imexBdfSavStep_snd_snd`.
  - `\label{eqn:4thUV_Phi}`, `\label{eqn:4thXinm}`, and `\label{eqn:4thRecoverning}`:
    `tendsto_norm_vel_div_pseudoEnergy_zero`, `tendsto_norm_disp_div_pseudoEnergy_zero`,
    `savRatio_le_two_mul_div_psi`, `savScalar_smul_eq_sq_mul_add_psi`.
  - `\label{alg:4thProcedure}`: `shiftHistory`, `shiftHistory_def`, `shiftHistory_zero`,
    `shiftHistory_succ`, `imexBdfSavState`, `imexBdfSavState_def`, `imexBdfSavState_zero`,
    `imexBdfSavState_succ`, `imexBdfSavDisp`, `imexBdfSavDisp_def`, `imexBdfSavVel`,
    `imexBdfSavVel_def`, `imexBdfSavPhi`, `imexBdfSavPhi_def`, `imexBdfSavDisp_zero`,
    `imexBdfSavVel_zero`, `imexBdfSavPhi_zero`, `imexBdfSavDisp_succ`, `imexBdfSavVel_succ`,
    `imexBdfSavPhi_succ`, `imexBdfSavState_fst_apply`, `imexBdfSavState_snd_fst_apply`,
    `imexBdfSavAlgState`, `imexBdfSavAlgState_def`, `imexBdfSavAlgState_zero`,
    `imexBdfSavAlgState_succ_of_lt`, `imexBdfSavAlgState_succ_of_ge`, `imexBdfSavAlgDisp`,
    `imexBdfSavAlgDisp_def`, `imexBdfSavAlgVel`, `imexBdfSavAlgVel_def`, `imexBdfSavAlgPhi`,
    `imexBdfSavAlgPhi_def`, `imexBdfSavAlgDisp_zero`, `imexBdfSavAlgVel_zero`,
    `imexBdfSavAlgPhi_zero`, `imexBdfSavAlgDisp_of_lt`, `imexBdfSavAlgVel_of_lt`,
    `imexBdfSavAlgPhi_of_lt`, `imexBdfSavAlgPhi_pred`, `imexBdfSavAlgDisp_succ_of_ge`,
    `imexBdfSavAlgVel_succ_of_ge`, `imexBdfSavAlgPhi_succ_of_ge`,
    `imexBdfSavAlgState_fst_apply_of_le`, `imexBdfSavAlgState_snd_fst_apply_of_le`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02839

/-! ### 1. Euclidean Quadratic Forms and Positive-(Semi)definite Matrices -/

private lemma inner_toEuclideanLin_eq_dotProduct {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (Matrix.toEuclideanLin M v) = dotProduct u.ofLp (M.mulVec v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Symmetry of the Euclidean bilinear form induced by a real symmetric matrix. -/
lemma inner_toEuclideanLin_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (Matrix.toEuclideanLin M v) = inner ℝ v (Matrix.toEuclideanLin M u) := by
  have hSym : (Matrix.toEuclideanLin M).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hM)
  exact (hSym u v).symm.trans (real_inner_comm (Matrix.toEuclideanLin M u) v).symm

/-- Nonnegativity of the Euclidean quadratic form of a positive semi-definite real matrix. -/
lemma inner_toEuclideanLin_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ inner ℝ v (Matrix.toEuclideanLin M v) := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simpa using hM.dotProduct_mulVec_nonneg v.ofLp

/-- Strict positivity of the Euclidean quadratic form of a positive definite real matrix on nonzero
vectors. -/
lemma inner_toEuclideanLin_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < inner ℝ v (Matrix.toEuclideanLin M v) := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  have hv' : v.ofLp ≠ 0 := by simpa using hv
  simpa using hM.dotProduct_mulVec_pos hv'

/-- Coercive Rayleigh lower bound for a positive definite real matrix on `EuclideanSpace ℝ (Fin d)`:
there exists `c > 0` such that `c * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanLin M v)` for all `v`. -/
theorem exists_pos_forall_norm_sq_le_inner_toEuclideanLin {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) :
    ∃ c > 0,
      ∀ v : EuclideanSpace ℝ (Fin d), c * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanLin M v) := by
  rcases d with _ | m
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    rw [Subsingleton.elim v 0]
    simp
  · let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := Metric.sphere 0 1
    let q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun w ↦ inner ℝ w (Matrix.toEuclideanLin M w)
    have hne : S.Nonempty := ⟨EuclideanSpace.single 0 1, by simp [S]⟩
    have hq_cont : Continuous q :=
      continuous_id.inner (Matrix.toEuclideanLin M).toContinuousLinearMap.continuous
    obtain ⟨w₀, hw₀S, hw₀min⟩ := (isCompact_sphere 0 1).exists_isMinOn hne hq_cont.continuousOn
    have hw₀_norm : ‖w₀‖ = 1 := by simpa [S] using hw₀S
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by simp [h0] at hw₀_norm
    refine ⟨q w₀, inner_toEuclideanLin_pos hM hw₀_ne, fun v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp [q]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have huS : (‖v‖⁻¹ : ℝ) • v ∈ S := by
        simp [S, norm_smul, inv_mul_cancel₀ hv_pos.ne']
      have hmin : q w₀ ≤ q ((‖v‖⁻¹ : ℝ) • v) := hw₀min huS
      have hscale : q ((‖v‖⁻¹ : ℝ) • v) = (‖v‖⁻¹) ^ 2 * q v := by
        simp only [q, map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hscale] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
      have hcancel : (‖v‖⁻¹) ^ 2 * q v * ‖v‖ ^ 2 = q v := by field_simp [hv_pos.ne']
      linarith

/-! ### 2. Continuous Structural ODE, Pseudo-Energy, SAV, and Dissipation -/

/-- Pointwise satisfaction of the semi-discrete nonlinear structural dynamics equations
`u'(t) = v(t)`, `v'(t) = a(t)`, and `M a(t) + C v(t) + K u(t) + fNL (u t) (v t) = fExt t`. -/
def SatisfiesStructuralODEAt {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  HasDerivAt u (v t) t ∧ HasDerivAt v (a t) t ∧
    Matrix.toEuclideanLin M (a t) + Matrix.toEuclideanLin C (v t) +
      Matrix.toEuclideanLin K (u t) + fNL (u t) (v t) = fExt t

/-- Definitional unfolding of `SatisfiesStructuralODEAt`. -/
lemma satisfiesStructuralODEAt_def {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    SatisfiesStructuralODEAt M C K fNL fExt u v a t =
      (HasDerivAt u (v t) t ∧ HasDerivAt v (a t) t ∧
        Matrix.toEuclideanLin M (a t) + Matrix.toEuclideanLin C (v t) +
          Matrix.toEuclideanLin K (u t) + fNL (u t) (v t) = fExt t) := rfl

/-- Logical characterization of `SatisfiesStructuralODEAt`. -/
@[simp, grind =]
lemma satisfiesStructuralODEAt_iff {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    SatisfiesStructuralODEAt M C K fNL fExt u v a t ↔
      HasDerivAt u (v t) t ∧ HasDerivAt v (a t) t ∧
        Matrix.toEuclideanLin M (a t) + Matrix.toEuclideanLin C (v t) +
          Matrix.toEuclideanLin K (u t) + fNL (u t) (v t) = fExt t := Iff.rfl

/-- Global satisfaction of `SatisfiesStructuralODEAt` at all times `t : ℝ`. -/
def IsStructuralSolution {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t, SatisfiesStructuralODEAt M C K fNL fExt u v a t

/-- Definitional unfolding of `IsStructuralSolution`. -/
lemma isStructuralSolution_def {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsStructuralSolution M C K fNL fExt u v a =
      ∀ t, SatisfiesStructuralODEAt M C K fNL fExt u v a t := rfl

/-- Logical characterization of `IsStructuralSolution`. -/
@[simp, grind =]
lemma isStructuralSolution_iff {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsStructuralSolution M C K fNL fExt u v a ↔
      ∀ t, SatisfiesStructuralODEAt M C K fNL fExt u v a t := Iff.rfl

/-- Pseudo-energy `Ψ[u, v] = (1/2) v^T M v + (1/2) u^T K u` of a structural dynamics state. -/
noncomputable def pseudoEnergy {d : ℕ} (M K : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ v (Matrix.toEuclideanLin M v) +
    (1 / 2 : ℝ) * inner ℝ u (Matrix.toEuclideanLin K u)

/-- Definitional unfolding of `pseudoEnergy`. -/
lemma pseudoEnergy_def {d : ℕ} (M K : Matrix (Fin d) (Fin d) ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    pseudoEnergy M K u v =
      (1 / 2 : ℝ) * inner ℝ v (Matrix.toEuclideanLin M v) +
        (1 / 2 : ℝ) * inner ℝ u (Matrix.toEuclideanLin K u) := rfl

/-- The pseudo-energy vanishes at zero displacement and zero velocity. -/
@[simp, grind =]
lemma pseudoEnergy_zero {d : ℕ} (M K : Matrix (Fin d) (Fin d) ℝ) :
    pseudoEnergy M K 0 0 = 0 := by simp [pseudoEnergy_def]

/-- Quadratic homogeneity `Ψ[c • u, c • v] = c^2 * Ψ[u, v]` of `pseudoEnergy`. -/
@[simp, grind =]
lemma pseudoEnergy_smul {d : ℕ} (M K : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    pseudoEnergy M K (c • u) (c • v) = c ^ 2 * pseudoEnergy M K u v := by
  simp only [pseudoEnergy_def, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Doubling `pseudoEnergy` recovers `v^T M v + u^T K u`. -/
lemma two_mul_pseudoEnergy {d : ℕ} (M K : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    2 * pseudoEnergy M K u v =
      inner ℝ v (Matrix.toEuclideanLin M v) + inner ℝ u (Matrix.toEuclideanLin K u) := by
  rw [pseudoEnergy_def]; ring

/-- Nonnegativity of `pseudoEnergy` when `M` and `K` are positive semi-definite. -/
lemma pseudoEnergy_nonneg {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hK : K.PosSemidef) (u v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ pseudoEnergy M K u v := by
  rw [pseudoEnergy_def]
  linarith [inner_toEuclideanLin_nonneg hM v, inner_toEuclideanLin_nonneg hK u]

/-- Kinetic lower bound `(1/2) v^T M v ≤ Ψ[u, v]` when `K` is positive semi-definite. -/
lemma half_inner_vel_le_pseudoEnergy {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (u v : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * inner ℝ v (Matrix.toEuclideanLin M v) ≤ pseudoEnergy M K u v := by
  rw [pseudoEnergy_def]; linarith [inner_toEuclideanLin_nonneg hK u]

/-- Potential lower bound `(1/2) u^T K u ≤ Ψ[u, v]` when `M` is positive semi-definite. -/
lemma half_inner_disp_le_pseudoEnergy {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (u v : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * inner ℝ u (Matrix.toEuclideanLin K u) ≤ pseudoEnergy M K u v := by
  rw [pseudoEnergy_def]; linarith [inner_toEuclideanLin_nonneg hM v]

/-- Scalar auxiliary variable `Φ[u, v] = Ψ[u, v] + ψ` shifted by user scalar `ψ`. -/
noncomputable def savScalar {d : ℕ} (M K : Matrix (Fin d) (Fin d) ℝ) (ψ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  pseudoEnergy M K u v + ψ

/-- Definitional unfolding of `savScalar`. -/
lemma savScalar_def {d : ℕ} (M K : Matrix (Fin d) (Fin d) ℝ) (ψ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    savScalar M K ψ u v = pseudoEnergy M K u v + ψ := rfl

/-- At zero state, `savScalar` equals the shift constant `ψ`. -/
@[simp, grind =]
lemma savScalar_zero {d : ℕ} (M K : Matrix (Fin d) (Fin d) ℝ) (ψ : ℝ) :
    savScalar M K ψ 0 0 = ψ := by simp [savScalar_def]

/-- Lower bound `ψ ≤ Φ[u, v]` when `M` and `K` are positive semi-definite. -/
lemma le_savScalar {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hK : K.PosSemidef) (ψ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    ψ ≤ savScalar M K ψ u v := by
  rw [savScalar_def]; linarith [pseudoEnergy_nonneg hM hK u v]

/-- Strict positivity `0 < Φ[u, v]` when `M` and `K` are positive semi-definite and `0 < ψ`. -/
lemma savScalar_pos {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hK : K.PosSemidef) {ψ : ℝ} (hψ : 0 < ψ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    0 < savScalar M K ψ u v :=
  lt_of_lt_of_le hψ (le_savScalar hM hK ψ u v)

/-- Dissipation-power functional `Θ[u, v] = v^T (C v - fExtVal + fNL u v)` driving the SAV ODE. -/
noncomputable def savTheta {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtVal u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ v (Matrix.toEuclideanLin C v - fExtVal + fNL u v)

/-- Definitional unfolding of `savTheta`. -/
lemma savTheta_def {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtVal u v : EuclideanSpace ℝ (Fin d)) :
    savTheta C fNL fExtVal u v = inner ℝ v (Matrix.toEuclideanLin C v - fExtVal + fNL u v) := rfl

/-- Specialization of `savTheta` to linear structural dynamics (`fNL = 0`). -/
@[simp, grind =]
lemma savTheta_zero_fNL {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (fExtVal u v : EuclideanSpace ℝ (Fin d)) :
    savTheta C 0 fExtVal u v = inner ℝ v (Matrix.toEuclideanLin C v - fExtVal) := by
  simp [savTheta_def]

/-- Nonnegativity `0 ≤ Θ` for unforced linear structural dynamics with positive semi-definite
damping `C`. -/
lemma savTheta_nonneg_linear {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosSemidef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ savTheta C 0 0 u v := by
  simpa using inner_toEuclideanLin_nonneg hC v

/-- Under the equation of motion `M a + C v + K u + fNL u v = fExtVal`, `savTheta` equals
`-v^T (M a + K u)`. -/
lemma savTheta_eq_neg_inner_mass_stiff {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {fExtVal u v a : EuclideanSpace ℝ (Fin d)}
    (heq : Matrix.toEuclideanLin M a + Matrix.toEuclideanLin C v +
      Matrix.toEuclideanLin K u + fNL u v = fExtVal) :
    savTheta C fNL fExtVal u v =
      -inner ℝ v (Matrix.toEuclideanLin M a + Matrix.toEuclideanLin K u) := by
  have hsub : Matrix.toEuclideanLin C v - fExtVal + fNL u v =
      -(Matrix.toEuclideanLin M a + Matrix.toEuclideanLin K u) := by
    rw [← heq]; abel
  rw [savTheta_def, hsub, inner_neg_right]

/-- Exact time derivative `dΨ/dt = -Θ` along a solution of the structural dynamics ODE when `M` and
`K` are symmetric. -/
theorem hasDerivAt_pseudoEnergy {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm)
    (hODE : SatisfiesStructuralODEAt M C K fNL fExt u v a t) :
    HasDerivAt (fun s ↦ pseudoEnergy M K (u s) (v s))
      (-savTheta C fNL (fExt t) (u t) (v t)) t := by
  rcases hODE with ⟨hu, hv, heq⟩
  have hMv : HasDerivAt (fun s ↦ Matrix.toEuclideanLin M (v s))
      (Matrix.toEuclideanLin M (a t)) t :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hv
  have hKu : HasDerivAt (fun s ↦ Matrix.toEuclideanLin K (u s))
      (Matrix.toEuclideanLin K (v t)) t :=
    (Matrix.toEuclideanLin K).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hu
  have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * inner ℝ (v s) (Matrix.toEuclideanLin M (v s)))
      ((1 / 2 : ℝ) * (inner ℝ (v t) (Matrix.toEuclideanLin M (a t)) +
        inner ℝ (a t) (Matrix.toEuclideanLin M (v t)))) t :=
    (hv.inner ℝ hMv).const_mul (1 / 2 : ℝ)
  have hpot : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * inner ℝ (u s) (Matrix.toEuclideanLin K (u s)))
      ((1 / 2 : ℝ) * (inner ℝ (u t) (Matrix.toEuclideanLin K (v t)) +
        inner ℝ (v t) (Matrix.toEuclideanLin K (u t)))) t :=
    (hu.inner ℝ hKu).const_mul (1 / 2 : ℝ)
  have hval :
      (1 / 2 : ℝ) * (inner ℝ (v t) (Matrix.toEuclideanLin M (a t)) +
          inner ℝ (a t) (Matrix.toEuclideanLin M (v t))) +
        (1 / 2 : ℝ) * (inner ℝ (u t) (Matrix.toEuclideanLin K (v t)) +
          inner ℝ (v t) (Matrix.toEuclideanLin K (u t))) =
      -savTheta C fNL (fExt t) (u t) (v t) := by
    rw [inner_toEuclideanLin_symm hM (a t) (v t), inner_toEuclideanLin_symm hK (u t) (v t),
      savTheta_eq_neg_inner_mass_stiff heq, inner_add_right]
    ring
  rw [← hval]
  simpa only [pseudoEnergy_def] using hkin.fun_add hpot

/-- Exact SAV evolution law `dΦ/dt = -Θ` along a solution of the structural dynamics ODE when `M`
and `K` are symmetric. -/
theorem hasDerivAt_savScalar {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} (ψ : ℝ)
    (hM : M.IsSymm) (hK : K.IsSymm)
    (hODE : SatisfiesStructuralODEAt M C K fNL fExt u v a t) :
    HasDerivAt (fun s ↦ savScalar M K ψ (u s) (v s))
      (-savTheta C fNL (fExt t) (u t) (v t)) t := by
  simpa only [savScalar_def] using (hasDerivAt_pseudoEnergy hM hK hODE).add_const ψ

/-! ### 3. IMEX-BDF$k$ Discretization and Unique Linear Solvability -/

/-- Backward differentiation history weight `(-1)^j * (1 / (j + 1)) * Nat.choose k (j + 1)` for
lag `j : Fin k`. -/
noncomputable def bdfHistoryWeight (k : ℕ) (j : Fin k) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * (1 / ((j : ℝ) + 1)) * (Nat.choose k ((j : ℕ) + 1) : ℝ)

/-- Definitional unfolding of `bdfHistoryWeight`. -/
lemma bdfHistoryWeight_def (k : ℕ) (j : Fin k) :
    bdfHistoryWeight k j =
      (-1 : ℝ) ^ (j : ℕ) * (1 / ((j : ℝ) + 1)) * (Nat.choose k ((j : ℕ) + 1) : ℝ) := rfl

/-- Explicit `k`-th order extrapolation weight `(-1)^j * Nat.choose k (j + 1)` for lag `j`. -/
noncomputable def bdfExtrapWeight (k : ℕ) (j : Fin k) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * (Nat.choose k ((j : ℕ) + 1) : ℝ)

/-- Definitional unfolding of `bdfExtrapWeight`. -/
lemma bdfExtrapWeight_def (k : ℕ) (j : Fin k) :
    bdfExtrapWeight k j = (-1 : ℝ) ^ (j : ℕ) * (Nat.choose k ((j : ℕ) + 1) : ℝ) := rfl

/-- Weighted history combination `∑ j : Fin k, bdfHistoryWeight k j • wHist j` in BDF`k`. -/
noncomputable def bdfHistorySum {d : ℕ} (k : ℕ)
    (wHist : Fin k → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin k, bdfHistoryWeight k j • wHist j

/-- Definitional unfolding of `bdfHistorySum`. -/
lemma bdfHistorySum_def {d : ℕ} (k : ℕ) (wHist : Fin k → EuclideanSpace ℝ (Fin d)) :
    bdfHistorySum k wHist = ∑ j : Fin k, bdfHistoryWeight k j • wHist j := rfl

/-- `bdfHistorySum` vanishes on the zero history. -/
@[simp, grind =]
lemma bdfHistorySum_zero {d : ℕ} (k : ℕ) :
    bdfHistorySum k (0 : Fin k → EuclideanSpace ℝ (Fin d)) = 0 := by simp [bdfHistorySum_def]

/-- Additivity of `bdfHistorySum` in the history trajectory. -/
lemma bdfHistorySum_add {d : ℕ} (k : ℕ) (w₁ w₂ : Fin k → EuclideanSpace ℝ (Fin d)) :
    bdfHistorySum k (w₁ + w₂) = bdfHistorySum k w₁ + bdfHistorySum k w₂ := by
  simp [bdfHistorySum_def, smul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `bdfHistorySum` in the history trajectory. -/
lemma bdfHistorySum_sub {d : ℕ} (k : ℕ) (w₁ w₂ : Fin k → EuclideanSpace ℝ (Fin d)) :
    bdfHistorySum k (w₁ - w₂) = bdfHistorySum k w₁ - bdfHistorySum k w₂ := by
  simp [bdfHistorySum_def, smul_sub, Finset.sum_sub_distrib]

/-- Scalar-multiplication linearity of `bdfHistorySum` in the history trajectory. -/
lemma bdfHistorySum_smul {d : ℕ} (k : ℕ) (c : ℝ) (w : Fin k → EuclideanSpace ℝ (Fin d)) :
    bdfHistorySum k (c • w) = c • bdfHistorySum k w := by
  simp [bdfHistorySum_def, Finset.smul_sum, smul_comm _ c]

/-- Explicit `k`-th order extrapolation `w_{n+1}^{EX} = ∑_{j=0}^{k-1} (-1)^j C(k, j+1) w_{n-j}`. -/
noncomputable def bdfExtrap {d : ℕ} (k : ℕ)
    (wHist : Fin k → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin k, bdfExtrapWeight k j • wHist j

/-- Definitional unfolding of `bdfExtrap`. -/
lemma bdfExtrap_def {d : ℕ} (k : ℕ) (wHist : Fin k → EuclideanSpace ℝ (Fin d)) :
    bdfExtrap k wHist = ∑ j : Fin k, bdfExtrapWeight k j • wHist j := rfl

/-- `bdfExtrap` vanishes on the zero history. -/
@[simp, grind =]
lemma bdfExtrap_zero {d : ℕ} (k : ℕ) :
    bdfExtrap k (0 : Fin k → EuclideanSpace ℝ (Fin d)) = 0 := by simp [bdfExtrap_def]

/-- Additivity of `bdfExtrap` in the history trajectory. -/
lemma bdfExtrap_add {d : ℕ} (k : ℕ) (w₁ w₂ : Fin k → EuclideanSpace ℝ (Fin d)) :
    bdfExtrap k (w₁ + w₂) = bdfExtrap k w₁ + bdfExtrap k w₂ := by
  simp [bdfExtrap_def, smul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `bdfExtrap` in the history trajectory. -/
lemma bdfExtrap_sub {d : ℕ} (k : ℕ) (w₁ w₂ : Fin k → EuclideanSpace ℝ (Fin d)) :
    bdfExtrap k (w₁ - w₂) = bdfExtrap k w₁ - bdfExtrap k w₂ := by
  simp [bdfExtrap_def, smul_sub, Finset.sum_sub_distrib]

/-- Scalar-multiplication linearity of `bdfExtrap` in the history trajectory. -/
lemma bdfExtrap_smul {d : ℕ} (k : ℕ) (c : ℝ) (w : Fin k → EuclideanSpace ℝ (Fin d)) :
    bdfExtrap k (c • w) = c • bdfExtrap k w := by
  simp [bdfExtrap_def, Finset.smul_sum, smul_comm _ c]

/-- `k`-th order backward difference `(1 / Δt) • (H^{(k)} • wNext - bdfHistorySum k wHist)`. -/
noncomputable def bdfDiff {d : ℕ} (k : ℕ) (Δt : ℝ) (wNext : EuclideanSpace ℝ (Fin d))
    (wHist : Fin k → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / Δt) • ((harmonic k : ℝ) • wNext - bdfHistorySum k wHist)

/-- Definitional unfolding of `bdfDiff`. -/
lemma bdfDiff_def {d : ℕ} (k : ℕ) (Δt : ℝ) (wNext : EuclideanSpace ℝ (Fin d))
    (wHist : Fin k → EuclideanSpace ℝ (Fin d)) :
    bdfDiff k Δt wNext wHist =
      (1 / Δt) • ((harmonic k : ℝ) • wNext - bdfHistorySum k wHist) := rfl

/-- Additivity of `bdfDiff` jointly in `(wNext, wHist)`. -/
lemma bdfDiff_add {d : ℕ} (k : ℕ) (Δt : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin d))
    (h₁ h₂ : Fin k → EuclideanSpace ℝ (Fin d)) :
    bdfDiff k Δt (w₁ + w₂) (h₁ + h₂) = bdfDiff k Δt w₁ h₁ + bdfDiff k Δt w₂ h₂ := by
  simp only [bdfDiff_def, bdfHistorySum_add, smul_add, smul_sub]
  abel

/-- Subtraction linearity of `bdfDiff` jointly in `(wNext, wHist)`. -/
lemma bdfDiff_sub {d : ℕ} (k : ℕ) (Δt : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin d))
    (h₁ h₂ : Fin k → EuclideanSpace ℝ (Fin d)) :
    bdfDiff k Δt (w₁ - w₂) (h₁ - h₂) = bdfDiff k Δt w₁ h₁ - bdfDiff k Δt w₂ h₂ := by
  simp only [bdfDiff_def, bdfHistorySum_sub, smul_sub]
  abel

/-- Scalar-multiplication linearity of `bdfDiff` jointly in `(wNext, wHist)`. -/
lemma bdfDiff_smul {d : ℕ} (k : ℕ) (Δt c : ℝ) (w : EuclideanSpace ℝ (Fin d))
    (h : Fin k → EuclideanSpace ℝ (Fin d)) :
    bdfDiff k Δt (c • w) (c • h) = c • bdfDiff k Δt w h := by
  rw [bdfDiff_def, bdfDiff_def, bdfHistorySum_smul, smul_comm (harmonic k : ℝ) c, ← smul_sub,
    smul_comm (1 / Δt) c]

/-- Difference of `bdfDiff` at two candidate states sharing the same history `wHist`. -/
lemma bdfDiff_sub_same_hist {d : ℕ} (k : ℕ) (Δt : ℝ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin d)) (wHist : Fin k → EuclideanSpace ℝ (Fin d)) :
    bdfDiff k Δt w₁ wHist - bdfDiff k Δt w₂ wHist = ((harmonic k : ℝ) / Δt) • (w₁ - w₂) := by
  have hsub := bdfDiff_sub k Δt w₁ w₂ wHist wHist
  rw [sub_self, bdfDiff_def, bdfHistorySum_zero, sub_zero, smul_smul] at hsub
  rw [← hsub]
  congr 1; ring

/-- Nonnegativity of the real-cast harmonic number `(harmonic k : ℝ)` for every `k : ℕ`. -/
lemma harmonic_nonneg_real (k : ℕ) : (0 : ℝ) ≤ (harmonic k : ℝ) := by
  have hq : (0 : ℚ) ≤ harmonic k := by
    induction k with
    | zero => simp
    | succ m ih => rw [harmonic_succ]; positivity
  exact Rat.cast_nonneg.mpr hq

/-- Strict positivity `0 < (harmonic k : ℝ)` of the `k`-th harmonic number for `1 ≤ k`. -/
lemma harmonic_pos_real {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < (harmonic k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [harmonic_succ, Rat.cast_add]
  have hm : (0 : ℝ) ≤ (harmonic m : ℝ) := harmonic_nonneg_real m
  have hinv : (0 : ℝ) < (((↑(m + 1) : ℚ)⁻¹ : ℚ) : ℝ) := by positivity
  linarith

/-- Effective linear system matrix `((H^{(k)} / Δt)^2) • M + (H^{(k)} / Δt) • C + K` of the
implicit BDF`k` substep. -/
noncomputable def imexEffectiveMatrix {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (Δt : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((harmonic k : ℝ) / Δt) ^ 2 • M + ((harmonic k : ℝ) / Δt) • C + K

/-- Definitional unfolding of `imexEffectiveMatrix`. -/
lemma imexEffectiveMatrix_def {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (Δt : ℝ) :
    imexEffectiveMatrix M C K k Δt =
      ((harmonic k : ℝ) / Δt) ^ 2 • M + ((harmonic k : ℝ) / Δt) • C + K := rfl

open scoped ComplexOrder in
/-- Positive definiteness of `imexEffectiveMatrix M C K k Δt` for `M.PosDef`, `C.PosSemidef`,
`K.PosSemidef`, `1 ≤ k`, and `0 < Δt`. -/
theorem imexEffectiveMatrix_posDef {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef) {k : ℕ} (hk : 1 ≤ k)
    {Δt : ℝ} (hΔt : 0 < Δt) :
    (imexEffectiveMatrix M C K k Δt).PosDef := by
  have hα : 0 < (harmonic k : ℝ) / Δt := div_pos (harmonic_pos_real hk) hΔt
  have hM' : (((harmonic k : ℝ) / Δt) ^ 2 • M).PosDef := hM.smul (sq_pos_of_pos hα)
  have hC' : (((harmonic k : ℝ) / Δt) • C).PosSemidef := hC.smul hα.le
  exact (hM'.add_posSemidef hC').add_posSemidef hK

/-- Nonsingularity (`IsUnit`) of `imexEffectiveMatrix M C K k Δt` for `M.PosDef`, `C.PosSemidef`,
`K.PosSemidef`, `1 ≤ k`, and `0 < Δt`. -/
theorem isUnit_imexEffectiveMatrix {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef) {k : ℕ} (hk : 1 ≤ k)
    {Δt : ℝ} (hΔt : 0 < Δt) :
    IsUnit (imexEffectiveMatrix M C K k Δt) :=
  (imexEffectiveMatrix_posDef hM hC hK hk hΔt).isUnit

/-- Effective right-hand side of the condensed IMEX-BDF`k` linear system for `u_{n+1}^{IM}`. -/
noncomputable def imexEffectiveRHS {d : ℕ} (M C : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (k : ℕ) (Δt : ℝ)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  fExtNext - fNL (bdfExtrap k uHist) (bdfExtrap k vHist) +
    Matrix.toEuclideanLin M
      (((harmonic k : ℝ) / Δt ^ 2) • bdfHistorySum k uHist + (1 / Δt) • bdfHistorySum k vHist) +
    (1 / Δt) • Matrix.toEuclideanLin C (bdfHistorySum k uHist)

/-- Definitional unfolding of `imexEffectiveRHS`. -/
lemma imexEffectiveRHS_def {d : ℕ} (M C : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (k : ℕ) (Δt : ℝ)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) :
    imexEffectiveRHS M C fNL fExtNext k Δt uHist vHist =
      fExtNext - fNL (bdfExtrap k uHist) (bdfExtrap k vHist) +
        Matrix.toEuclideanLin M
          (((harmonic k : ℝ) / Δt ^ 2) • bdfHistorySum k uHist +
            (1 / Δt) • bdfHistorySum k vHist) +
        (1 / Δt) • Matrix.toEuclideanLin C (bdfHistorySum k uHist) := rfl

/-- Algebraic condensation of the implicit BDF`k` momentum equation into the single linear system
`imexEffectiveMatrix M C K k Δt * uIM = imexEffectiveRHS M C fNL fExtNext k Δt uHist vHist`. -/
lemma imexEffectiveMatrix_mul_eq_rhs_iff {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (k : ℕ) (Δt : ℝ)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) (uIM : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin M (bdfDiff k Δt (bdfDiff k Δt uIM uHist) vHist) +
        Matrix.toEuclideanLin C (bdfDiff k Δt uIM uHist) +
        Matrix.toEuclideanLin K uIM + fNL (bdfExtrap k uHist) (bdfExtrap k vHist) = fExtNext ↔
      Matrix.toEuclideanLin (imexEffectiveMatrix M C K k Δt) uIM =
        imexEffectiveRHS M C fNL fExtNext k Δt uHist vHist := by
  have hv : bdfDiff k Δt uIM uHist =
      ((harmonic k : ℝ) / Δt) • uIM - (1 / Δt) • bdfHistorySum k uHist := by
    rw [bdfDiff_def, smul_sub, smul_smul]; congr 2; ring
  have ha : bdfDiff k Δt (bdfDiff k Δt uIM uHist) vHist =
      ((harmonic k : ℝ) / Δt) ^ 2 • uIM -
        (((harmonic k : ℝ) / Δt ^ 2) • bdfHistorySum k uHist +
          (1 / Δt) • bdfHistorySum k vHist) := by
    rw [bdfDiff_def, hv, smul_sub, smul_sub, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
    have hc1 : (1 / Δt) * ((harmonic k : ℝ) * ((harmonic k : ℝ) / Δt)) =
        ((harmonic k : ℝ) / Δt) ^ 2 := by ring
    have hc2 : (1 / Δt) * ((harmonic k : ℝ) * (1 / Δt)) = (harmonic k : ℝ) / Δt ^ 2 := by ring
    rw [hc1, hc2]; abel
  rw [ha, hv, imexEffectiveMatrix_def, imexEffectiveRHS_def]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  constructor <;> intro h
  · rw [← h]; abel
  · calc
      ((harmonic k : ℝ) / Δt) ^ 2 • Matrix.toEuclideanLin M uIM -
            (((harmonic k : ℝ) / Δt ^ 2) • Matrix.toEuclideanLin M (bdfHistorySum k uHist) +
              (1 / Δt) • Matrix.toEuclideanLin M (bdfHistorySum k vHist)) +
          (((harmonic k : ℝ) / Δt) • Matrix.toEuclideanLin C uIM -
            (1 / Δt) • Matrix.toEuclideanLin C (bdfHistorySum k uHist)) +
        Matrix.toEuclideanLin K uIM + fNL (bdfExtrap k uHist) (bdfExtrap k vHist)
        = (((harmonic k : ℝ) / Δt) ^ 2 • Matrix.toEuclideanLin M uIM +
            ((harmonic k : ℝ) / Δt) • Matrix.toEuclideanLin C uIM +
            Matrix.toEuclideanLin K uIM) -
          (((harmonic k : ℝ) / Δt ^ 2) • Matrix.toEuclideanLin M (bdfHistorySum k uHist) +
            (1 / Δt) • Matrix.toEuclideanLin M (bdfHistorySum k vHist)) -
          (1 / Δt) • Matrix.toEuclideanLin C (bdfHistorySum k uHist) +
          fNL (bdfExtrap k uHist) (bdfExtrap k vHist) := by abel
      _ = fExtNext := by rw [h]; abel

/-- Implicit BDF`k` displacement solution `u_{n+1}^{IM}` computed by inverting
`imexEffectiveMatrix M C K k Δt`. -/
noncomputable def imexImplicitDisp {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (k : ℕ) (Δt : ℝ)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanLin (imexEffectiveMatrix M C K k Δt)⁻¹
    (imexEffectiveRHS M C fNL fExtNext k Δt uHist vHist)

/-- Definitional unfolding of `imexImplicitDisp`. -/
lemma imexImplicitDisp_def {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (k : ℕ) (Δt : ℝ)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) :
    imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist =
      Matrix.toEuclideanLin (imexEffectiveMatrix M C K k Δt)⁻¹
        (imexEffectiveRHS M C fNL fExtNext k Δt uHist vHist) := rfl

/-- Implicit BDF`k` velocity `v_{n+1}^{IM} = bdfDiff k Δt u_{n+1}^{IM} uHist`. -/
noncomputable def imexImplicitVel {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (k : ℕ) (Δt : ℝ)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  bdfDiff k Δt (imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist) uHist

/-- Definitional unfolding of `imexImplicitVel`. -/
lemma imexImplicitVel_def {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (k : ℕ) (Δt : ℝ)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) :
    imexImplicitVel M C K fNL fExtNext k Δt uHist vHist =
      bdfDiff k Δt (imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist) uHist := rfl

/-- Implicit BDF`k` acceleration `a_{n+1}^{IM} = bdfDiff k Δt v_{n+1}^{IM} vHist`. -/
noncomputable def imexImplicitAcc {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (k : ℕ) (Δt : ℝ)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  bdfDiff k Δt (imexImplicitVel M C K fNL fExtNext k Δt uHist vHist) vHist

/-- Definitional unfolding of `imexImplicitAcc`. -/
lemma imexImplicitAcc_def {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (k : ℕ) (Δt : ℝ)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) :
    imexImplicitAcc M C K fNL fExtNext k Δt uHist vHist =
      bdfDiff k Δt (imexImplicitVel M C K fNL fExtNext k Δt uHist vHist) vHist := rfl

private lemma toEuclideanLin_eq_iff_eq_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) (u b : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin A u = b ↔ u = Matrix.toEuclideanLin A⁻¹ b := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hmul : ∀ B C : Matrix (Fin d) (Fin d) ℝ, ∀ x : EuclideanSpace ℝ (Fin d),
      Matrix.toEuclideanLin B (Matrix.toEuclideanLin C x) = Matrix.toEuclideanLin (B * C) x := by
    intro B C x
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← LinearMap.comp_apply, ← Matrix.toLin_mul]
  have hone : ∀ x : EuclideanSpace ℝ (Fin d), Matrix.toEuclideanLin 1 x = x := fun x ↦ by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]
  constructor
  · rintro rfl; rw [hmul, Matrix.nonsing_inv_mul A hdet, hone]
  · rintro rfl; rw [hmul, Matrix.mul_nonsing_inv A hdet, hone]

/-- Exact characterization of the IMEX-BDF`k` implicit state `(uIM, vIM, aIM)` solving the
discretized equilibrium and backward-difference equations. -/
theorem imexImplicit_iff {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) {Δt : ℝ} (hΔt : 0 < Δt)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d))
    (uIM vIM aIM : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanLin M aIM + Matrix.toEuclideanLin C vIM + Matrix.toEuclideanLin K uIM +
        fNL (bdfExtrap k uHist) (bdfExtrap k vHist) = fExtNext ∧
      vIM = bdfDiff k Δt uIM uHist ∧ aIM = bdfDiff k Δt vIM vHist) ↔
      (uIM = imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist ∧
        vIM = imexImplicitVel M C K fNL fExtNext k Δt uHist vHist ∧
        aIM = imexImplicitAcc M C K fNL fExtNext k Δt uHist vHist) := by
  have hUnit := isUnit_imexEffectiveMatrix hM hC hK hk hΔt
  constructor
  · rintro ⟨heq, rfl, rfl⟩
    have hu : uIM = imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist := by
      rw [imexImplicitDisp_def, ← toEuclideanLin_eq_iff_eq_inv hUnit]
      exact (imexEffectiveMatrix_mul_eq_rhs_iff M C K fNL fExtNext k Δt uHist vHist uIM).mp heq
    exact ⟨hu, by rw [imexImplicitVel_def, ← hu],
      by rw [imexImplicitAcc_def, imexImplicitVel_def, ← hu]⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [imexImplicitAcc_def, imexImplicitVel_def]
    refine ⟨?_, rfl, rfl⟩
    rw [imexEffectiveMatrix_mul_eq_rhs_iff, toEuclideanLin_eq_iff_eq_inv hUnit,
      ← imexImplicitDisp_def]

/-- The explicit closed-form triple `(imexImplicitDisp, imexImplicitVel, imexImplicitAcc)` satisfies
the discrete IMEX-BDF`k` dynamic equilibrium equation. -/
theorem imexImplicit_eq_fExtNext {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) {Δt : ℝ} (hΔt : 0 < Δt)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin M (imexImplicitAcc M C K fNL fExtNext k Δt uHist vHist) +
      Matrix.toEuclideanLin C (imexImplicitVel M C K fNL fExtNext k Δt uHist vHist) +
      Matrix.toEuclideanLin K (imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist) +
      fNL (bdfExtrap k uHist) (bdfExtrap k vHist) = fExtNext :=
  ((imexImplicit_iff hM hC hK fNL fExtNext hk hΔt uHist vHist _ _ _).mpr ⟨rfl, rfl, rfl⟩).1

/-- Unique existence of the implicit state `(u_{n+1}^{IM}, v_{n+1}^{IM}, a_{n+1}^{IM})` for each
time step of the IMEX-BDF`k` discretization. -/
theorem imexImplicit_existsUnique {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) {Δt : ℝ} (hΔt : 0 < Δt)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) :
    ∃! p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Matrix.toEuclideanLin M p.2.2 + Matrix.toEuclideanLin C p.2.1 +
          Matrix.toEuclideanLin K p.1 + fNL (bdfExtrap k uHist) (bdfExtrap k vHist) = fExtNext ∧
        p.2.1 = bdfDiff k Δt p.1 uHist ∧ p.2.2 = bdfDiff k Δt p.2.1 vHist := by
  refine ⟨(imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist,
      imexImplicitVel M C K fNL fExtNext k Δt uHist vHist,
      imexImplicitAcc M C K fNL fExtNext k Δt uHist vHist), ?_, ?_⟩
  · exact (imexImplicit_iff hM hC hK fNL fExtNext hk hΔt uHist vHist _ _ _).mpr ⟨rfl, rfl, rfl⟩
  · rintro ⟨uIM, vIM, aIM⟩ hp
    obtain ⟨rfl, rfl, rfl⟩ :=
      (imexImplicit_iff hM hC hK fNL fExtNext hk hΔt uHist vHist uIM vIM aIM).mp hp
    rfl

/-! ### 4. SAV Discrete Update, $\beta^{(k)}$, Temporal Locking, and Multi-Step Rollouts -/

/-- Accuracy exponent parameter `β^{(k)}` of the IMEX-BDF`k`-SAV scaling factor, equal to
`1 + (k + 1) / 2` for odd `k` and `1 + k / 2` for even `k`. -/
def betaParam (k : ℕ) : ℕ :=
  if Odd k then 1 + (k + 1) / 2 else 1 + k / 2

/-- Definitional unfolding of `betaParam`. -/
lemma betaParam_def (k : ℕ) :
    betaParam k = if Odd k then 1 + (k + 1) / 2 else 1 + k / 2 := rfl

/-- Unified closed form `betaParam k = (k + 1) / 2 + 1` valid for both parities of `k`. -/
@[simp, grind =]
lemma betaParam_eq (k : ℕ) : betaParam k = (k + 1) / 2 + 1 := by
  rw [betaParam_def]
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := hk; omega
  · rw [Nat.not_odd_iff_even] at hk; obtain ⟨m, rfl⟩ := hk; omega

/-- Strict positivity `1 ≤ betaParam k` for every `k : ℕ`. -/
lemma one_le_betaParam (k : ℕ) : 1 ≤ betaParam k := by rw [betaParam_eq]; omega

/-- Accuracy inequality `k + 1 < 2 * betaParam k` preserving `k`-th order local truncation error. -/
lemma two_mul_betaParam_gt (k : ℕ) : k + 1 < 2 * betaParam k := by rw [betaParam_eq]; omega

/-- Equivalent non-strict order bound `k + 2 ≤ 2 * betaParam k` for every `k : ℕ`. -/
lemma add_two_le_two_mul_betaParam (k : ℕ) : k + 2 ≤ 2 * betaParam k := by rw [betaParam_eq]; omega

/-- Minimality of `betaParam k`: it is the smallest natural `β` satisfying `k + 1 < 2 * β`. -/
lemma betaParam_minimal (k β : ℕ) (h : k + 1 < 2 * β) : betaParam k ≤ β := by
  rw [betaParam_eq]; omega

/-- Discrete SAV update `Φ_{n+1} = Φ_n / (1 + Δt * (Θ[uIM, vIM] / (Ψ[uIM, vIM] + ψ)))`. -/
noncomputable def savNext {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (ψ Δt : ℝ)
    (uIM vIM : EuclideanSpace ℝ (Fin d)) (Φn : ℝ) : ℝ :=
  Φn / (1 + Δt * (savTheta C fNL fExtNext uIM vIM / (pseudoEnergy M K uIM vIM + ψ)))

/-- Definitional unfolding of `savNext`. -/
lemma savNext_def {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (ψ Δt : ℝ)
    (uIM vIM : EuclideanSpace ℝ (Fin d)) (Φn : ℝ) :
    savNext M C K fNL fExtNext ψ Δt uIM vIM Φn =
      Φn / (1 + Δt * (savTheta C fNL fExtNext uIM vIM / (pseudoEnergy M K uIM vIM + ψ))) := rfl

/-- Equivalence between the explicit closed-form update `savNext` and the implicit backward-Euler
SAV discretization `(Φ_{n+1} - Φ_n) / Δt = -(Φ_{n+1} / (Ψ + ψ)) * Θ`. -/
theorem savNext_iff_bdfSav {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {fExtNext uIM vIM : EuclideanSpace ℝ (Fin d)} {ψ Δt Φn ΦNext : ℝ}
    (hDen : pseudoEnergy M K uIM vIM + ψ ≠ 0)
    (hStep : 1 + Δt * (savTheta C fNL fExtNext uIM vIM / (pseudoEnergy M K uIM vIM + ψ)) ≠ 0)
    (hΔt : Δt ≠ 0) :
    ΦNext = savNext M C K fNL fExtNext ψ Δt uIM vIM Φn ↔
      (ΦNext - Φn) / Δt =
        -(ΦNext / (pseudoEnergy M K uIM vIM + ψ)) * savTheta C fNL fExtNext uIM vIM := by
  set D := pseudoEnergy M K uIM vIM + ψ
  set Θ := savTheta C fNL fExtNext uIM vIM
  rw [savNext_def, eq_div_iff hStep, div_eq_iff hΔt, ← mul_left_inj' hDen,
    ← mul_left_inj' hDen (b := -(ΦNext / D) * Θ * Δt)]
  have hL : ΦNext * (1 + Δt * (Θ / D)) * D = D * ΦNext + Δt * ΦNext * (Θ / D * D) := by ring
  have hR : -(ΦNext / D) * Θ * Δt * D = -(ΦNext / D * D) * Θ * Δt := by ring
  rw [hL, hR, div_mul_cancel₀ Θ hDen, div_mul_cancel₀ ΦNext hDen]
  constructor <;> intro h <;> linarith

/-- SAV ratio `Ξ_{n+1} = Φ_{n+1} / (Ψ[u_{n+1}^{IM}, v_{n+1}^{IM}] + ψ)`. -/
noncomputable def savRatio {d : ℕ} (M K : Matrix (Fin d) (Fin d) ℝ) (ψ : ℝ)
    (uIM vIM : EuclideanSpace ℝ (Fin d)) (ΦNext : ℝ) : ℝ :=
  ΦNext / (pseudoEnergy M K uIM vIM + ψ)

/-- Definitional unfolding of `savRatio`. -/
lemma savRatio_def {d : ℕ} (M K : Matrix (Fin d) (Fin d) ℝ) (ψ : ℝ)
    (uIM vIM : EuclideanSpace ℝ (Fin d)) (ΦNext : ℝ) :
    savRatio M K ψ uIM vIM ΦNext = ΦNext / (pseudoEnergy M K uIM vIM + ψ) := rfl

/-- Nonnegativity of `savRatio` when `M` and `K` are positive semi-definite, `0 < ψ`, and
`0 ≤ ΦNext`. -/
lemma savRatio_nonneg {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hK : K.PosSemidef) {ψ ΦNext : ℝ} (hψ : 0 < ψ) (hΦ : 0 ≤ ΦNext)
    (uIM vIM : EuclideanSpace ℝ (Fin d)) :
    0 ≤ savRatio M K ψ uIM vIM ΦNext := by
  rw [savRatio_def, ← savScalar_def]
  exact div_nonneg hΦ (savScalar_pos hM hK hψ uIM vIM).le

/-- Exact discrete SAV increment identity `savNext - Φn = -Δt * savRatio(savNext) * Θ` whenever
the SAV update denominator is nonzero. -/
lemma savNext_sub_eq {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (ψ Δt : ℝ)
    (uIM vIM : EuclideanSpace ℝ (Fin d)) (Φn : ℝ)
    (hStep : 1 + Δt * (savTheta C fNL fExtNext uIM vIM / (pseudoEnergy M K uIM vIM + ψ)) ≠ 0) :
    savNext M C K fNL fExtNext ψ Δt uIM vIM Φn - Φn =
      -Δt * savRatio M K ψ uIM vIM (savNext M C K fNL fExtNext ψ Δt uIM vIM Φn) *
        savTheta C fNL fExtNext uIM vIM := by
  set S := 1 + Δt * (savTheta C fNL fExtNext uIM vIM / (pseudoEnergy M K uIM vIM + ψ))
  have hmul : savNext M C K fNL fExtNext ψ Δt uIM vIM Φn * S = Φn := by
    rw [savNext_def]; exact div_mul_cancel₀ Φn hStep
  rw [savRatio_def]
  have hid : savNext M C K fNL fExtNext ψ Δt uIM vIM Φn * S =
      savNext M C K fNL fExtNext ψ Δt uIM vIM Φn +
        Δt * (savNext M C K fNL fExtNext ψ Δt uIM vIM Φn / (pseudoEnergy M K uIM vIM + ψ)) *
          savTheta C fNL fExtNext uIM vIM := by dsimp [S]; ring
  linarith

/-- Simplified closed form `Ξ_{n+1} = Φ_n / (Ψ[uIM, vIM] + ψ + Δt * Θ[uIM, vIM])` for
`savRatio` composed with `savNext` when `Ψ[uIM, vIM] + ψ ≠ 0`. -/
lemma savRatio_savNext {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (ψ Δt : ℝ)
    (uIM vIM : EuclideanSpace ℝ (Fin d)) (Φn : ℝ)
    (hDen : pseudoEnergy M K uIM vIM + ψ ≠ 0) :
    savRatio M K ψ uIM vIM (savNext M C K fNL fExtNext ψ Δt uIM vIM Φn) =
      Φn / (pseudoEnergy M K uIM vIM + ψ + Δt * savTheta C fNL fExtNext uIM vIM) := by
  rw [savRatio_def, savNext_def, div_div]
  congr 1
  have hmul := div_mul_cancel₀ (savTheta C fNL fExtNext uIM vIM) hDen
  linear_combination Δt * hmul

/-- Scalar stabilization factor `Υ^{(k)}(Ξ) = 1 - (1 - Ξ)^{β^{(k)}}`. -/
def savScale (k : ℕ) (Ξ : ℝ) : ℝ :=
  1 - (1 - Ξ) ^ betaParam k

/-- Definitional unfolding of `savScale`. -/
lemma savScale_def (k : ℕ) (Ξ : ℝ) : savScale k Ξ = 1 - (1 - Ξ) ^ betaParam k := rfl

/-- At `Ξ = 0`, the stabilization factor `savScale k 0` vanishes. -/
@[simp, grind =]
lemma savScale_zero (k : ℕ) : savScale k 0 = 0 := by simp [savScale_def]

/-- At `Ξ = 1`, the stabilization factor `savScale k 1` equals `1`. -/
@[simp, grind =]
lemma savScale_one (k : ℕ) : savScale k 1 = 1 := by simp [savScale_def]

/-- Auxiliary polynomial `P_{β^{(k)} - 1}(X) = ∑_{j=0}^{β^{(k)} - 1} (1 - X)^j` factoring
`savScale k Ξ = Ξ * P(Ξ)`. -/
noncomputable def savScalePoly (k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (betaParam k), (1 - Polynomial.X) ^ j

/-- Definitional unfolding of `savScalePoly`. -/
lemma savScalePoly_def (k : ℕ) :
    savScalePoly k = ∑ j ∈ Finset.range (betaParam k), (1 - Polynomial.X) ^ j := rfl

/-- Exact polynomial factorization `savScale k Ξ = Ξ * (savScalePoly k).eval Ξ`. -/
lemma savScale_eq_mul_eval_savScalePoly (k : ℕ) (Ξ : ℝ) :
    savScale k Ξ = Ξ * (savScalePoly k).eval Ξ := by
  have heval : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, (1 - Polynomial.X : Polynomial ℝ) ^ j).eval Ξ =
        ∑ j ∈ Finset.range n, (1 - Ξ) ^ j := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add, ih,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  have hgeom : ∀ n : ℕ, Ξ * ∑ j ∈ Finset.range n, (1 - Ξ) ^ j = 1 - (1 - Ξ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [savScale_def, savScalePoly_def, heval, hgeom]

/-- Single time-step update `(u_{n+1}, v_{n+1}, Φ_{n+1})` of the IMEX-BDF`k`-SAV scheme. -/
noncomputable def imexBdfSavStep {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (ψ Δt : ℝ) (k : ℕ)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) (Φn : ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ :=
  let uIM := imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist
  let vIM := imexImplicitVel M C K fNL fExtNext k Δt uHist vHist
  let ΦNext := savNext M C K fNL fExtNext ψ Δt uIM vIM Φn
  let Ξ := savRatio M K ψ uIM vIM ΦNext
  let Υ := savScale k Ξ
  (Υ • uIM, Υ • vIM, ΦNext)

/-- Definitional unfolding of `imexBdfSavStep`. -/
lemma imexBdfSavStep_def {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (ψ Δt : ℝ) (k : ℕ)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) (Φn : ℝ) :
    imexBdfSavStep M C K fNL fExtNext ψ Δt k uHist vHist Φn =
      let uIM := imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist
      let vIM := imexImplicitVel M C K fNL fExtNext k Δt uHist vHist
      let ΦNext := savNext M C K fNL fExtNext ψ Δt uIM vIM Φn
      let Ξ := savRatio M K ψ uIM vIM ΦNext
      let Υ := savScale k Ξ
      (Υ • uIM, Υ • vIM, ΦNext) := rfl

/-- Displacement component `u_{n+1}` of `imexBdfSavStep`. -/
@[simp, grind =]
lemma imexBdfSavStep_fst {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (ψ Δt : ℝ) (k : ℕ)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) (Φn : ℝ) :
    (imexBdfSavStep M C K fNL fExtNext ψ Δt k uHist vHist Φn).1 =
      savScale k
        (savRatio M K ψ
          (imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist)
          (imexImplicitVel M C K fNL fExtNext k Δt uHist vHist)
          (savNext M C K fNL fExtNext ψ Δt
            (imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist)
            (imexImplicitVel M C K fNL fExtNext k Δt uHist vHist) Φn)) •
        imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist := rfl

/-- Velocity component `v_{n+1}` of `imexBdfSavStep`. -/
@[simp, grind =]
lemma imexBdfSavStep_snd_fst {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (ψ Δt : ℝ) (k : ℕ)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) (Φn : ℝ) :
    (imexBdfSavStep M C K fNL fExtNext ψ Δt k uHist vHist Φn).2.1 =
      savScale k
        (savRatio M K ψ
          (imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist)
          (imexImplicitVel M C K fNL fExtNext k Δt uHist vHist)
          (savNext M C K fNL fExtNext ψ Δt
            (imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist)
            (imexImplicitVel M C K fNL fExtNext k Δt uHist vHist) Φn)) •
        imexImplicitVel M C K fNL fExtNext k Δt uHist vHist := rfl

/-- SAV component `Φ_{n+1}` of `imexBdfSavStep`. -/
@[simp, grind =]
lemma imexBdfSavStep_snd_snd {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fExtNext : EuclideanSpace ℝ (Fin d)) (ψ Δt : ℝ) (k : ℕ)
    (uHist vHist : Fin k → EuclideanSpace ℝ (Fin d)) (Φn : ℝ) :
    (imexBdfSavStep M C K fNL fExtNext ψ Δt k uHist vHist Φn).2.2 =
      savNext M C K fNL fExtNext ψ Δt
        (imexImplicitDisp M C K fNL fExtNext k Δt uHist vHist)
        (imexImplicitVel M C K fNL fExtNext k Δt uHist vHist) Φn := rfl

/-- Asymptotic vanishing `‖v‖ / Ψ[u, v] → 0` as `‖v‖ → ∞` when `M.PosDef` and `K.PosSemidef`. -/
theorem tendsto_norm_vel_div_pseudoEnergy_zero {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) :
    Filter.Tendsto
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.2‖ / pseudoEnergy M K p.1 p.2)
      (Filter.comap (fun p ↦ ‖p.2‖) Filter.atTop) (nhds 0) := by
  obtain ⟨c, hc, hcoer⟩ := exists_pos_forall_norm_sq_le_inner_toEuclideanLin hM
  have hupper : Filter.Tendsto
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (2 / c) * (‖p.2‖)⁻¹)
      (Filter.comap (fun p ↦ ‖p.2‖) Filter.atTop) (nhds 0) := by
    have h1 : Filter.Tendsto (fun r : ℝ ↦ (2 / c) * r⁻¹) Filter.atTop (nhds ((2 / c) * 0)) :=
      tendsto_inv_atTop_zero.const_mul (2 / c)
    rw [mul_zero] at h1
    exact h1.comp Filter.tendsto_comap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun p ↦
      div_nonneg (norm_nonneg p.2) (pseudoEnergy_nonneg hM.posSemidef hK p.1 p.2)
  · refine Filter.mem_comap.mpr ⟨Set.Ici (1 : ℝ), Filter.Ici_mem_atTop (1 : ℝ), fun p hp ↦ ?_⟩
    have hv1 : (1 : ℝ) ≤ ‖p.2‖ := hp
    have hv_pos : 0 < ‖p.2‖ := lt_of_lt_of_le zero_lt_one hv1
    have hlow : (c / 2) * ‖p.2‖ ^ 2 ≤ pseudoEnergy M K p.1 p.2 := by
      linarith [hcoer p.2, half_inner_vel_le_pseudoEnergy (M := M) hK p.1 p.2]
    have hlow_pos : 0 < (c / 2) * ‖p.2‖ ^ 2 := by positivity
    calc
      ‖p.2‖ / pseudoEnergy M K p.1 p.2 ≤ ‖p.2‖ / ((c / 2) * ‖p.2‖ ^ 2) :=
        div_le_div_of_nonneg_left hv_pos.le hlow_pos hlow
      _ = (2 / c) * (‖p.2‖)⁻¹ := by field_simp [hc.ne', hv_pos.ne']

/-- Asymptotic vanishing `‖u‖ / Ψ[u, v] → 0` as `‖u‖ → ∞` when `M.PosSemidef` and `K.PosDef`. -/
theorem tendsto_norm_disp_div_pseudoEnergy_zero {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hK : K.PosDef) :
    Filter.Tendsto
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ / pseudoEnergy M K p.1 p.2)
      (Filter.comap (fun p ↦ ‖p.1‖) Filter.atTop) (nhds 0) := by
  obtain ⟨c, hc, hcoer⟩ := exists_pos_forall_norm_sq_le_inner_toEuclideanLin hK
  have hupper : Filter.Tendsto
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (2 / c) * (‖p.1‖)⁻¹)
      (Filter.comap (fun p ↦ ‖p.1‖) Filter.atTop) (nhds 0) := by
    have h1 : Filter.Tendsto (fun r : ℝ ↦ (2 / c) * r⁻¹) Filter.atTop (nhds ((2 / c) * 0)) :=
      tendsto_inv_atTop_zero.const_mul (2 / c)
    rw [mul_zero] at h1
    exact h1.comp Filter.tendsto_comap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun p ↦
      div_nonneg (norm_nonneg p.1) (pseudoEnergy_nonneg hM hK.posSemidef p.1 p.2)
  · refine Filter.mem_comap.mpr ⟨Set.Ici (1 : ℝ), Filter.Ici_mem_atTop (1 : ℝ), fun p hp ↦ ?_⟩
    have hu1 : (1 : ℝ) ≤ ‖p.1‖ := hp
    have hu_pos : 0 < ‖p.1‖ := lt_of_lt_of_le zero_lt_one hu1
    have hlow : (c / 2) * ‖p.1‖ ^ 2 ≤ pseudoEnergy M K p.1 p.2 := by
      linarith [hcoer p.1, half_inner_disp_le_pseudoEnergy (K := K) hM p.1 p.2]
    have hlow_pos : 0 < (c / 2) * ‖p.1‖ ^ 2 := by positivity
    calc
      ‖p.1‖ / pseudoEnergy M K p.1 p.2 ≤ ‖p.1‖ / ((c / 2) * ‖p.1‖ ^ 2) :=
        div_le_div_of_nonneg_left hu_pos.le hlow_pos hlow
      _ = (2 / c) * (‖p.1‖)⁻¹ := by field_simp [hc.ne', hu_pos.ne']

/-- Temporal-locking upper bound `Ξ_{n+2} ≤ Φ_{n+2} / ψ ≤ 2 * Φ_{n+1} / ψ` whenever `Φ_{n+2} ≥ 0`
satisfies the one-step Gronwall bound `Φ_{n+2} ≤ 2 * Φ_{n+1}`. -/
lemma savRatio_le_two_mul_div_psi {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hK : K.PosSemidef) {ψ ΦPrev ΦNext : ℝ}
    (hψ : 0 < ψ) (hΦ0 : 0 ≤ ΦNext) (hΦ2 : ΦNext ≤ 2 * ΦPrev)
    (uIM vIM : EuclideanSpace ℝ (Fin d)) :
    savRatio M K ψ uIM vIM ΦNext ≤ ΦNext / ψ ∧ ΦNext / ψ ≤ 2 * ΦPrev / ψ := by
  refine ⟨?_, div_le_div_of_nonneg_right hΦ2 hψ.le⟩
  rw [savRatio_def, ← savScalar_def]
  exact div_le_div_of_nonneg_left hΦ0 hψ (le_savScalar hM hK ψ uIM vIM)

/-- SAV recovery identity `Φ[Υ • uIM, Υ • vIM] = Υ^2 * Ψ[uIM, vIM] + ψ` avoiding extra matrix
products when resetting `Φ` after temporal locking. -/
lemma savScalar_smul_eq_sq_mul_add_psi {d : ℕ} (M K : Matrix (Fin d) (Fin d) ℝ)
    (ψ Υ : ℝ) (uIM vIM : EuclideanSpace ℝ (Fin d)) :
    savScalar M K ψ (Υ • uIM) (Υ • vIM) = Υ ^ 2 * pseudoEnergy M K uIM vIM + ψ := by
  rw [savScalar_def, pseudoEnergy_smul]

/-- Prepend a newly computed state `xNext` at lag `0`, shifting existing history indices by `1`. -/
def shiftHistory {α : Type*} (xNext : α) (xHist : ℕ → α) : ℕ → α :=
  fun j ↦ match j with | 0 => xNext | j + 1 => xHist j

/-- Definitional unfolding of `shiftHistory`. -/
lemma shiftHistory_def {α : Type*} (xNext : α) (xHist : ℕ → α) :
    shiftHistory xNext xHist = fun j ↦ match j with | 0 => xNext | j + 1 => xHist j := rfl

/-- Evaluation of `shiftHistory` at lag `0`. -/
@[simp, grind =]
lemma shiftHistory_zero {α : Type*} (xNext : α) (xHist : ℕ → α) :
    shiftHistory xNext xHist 0 = xNext := rfl

/-- Evaluation of `shiftHistory` at successor lag `j + 1`. -/
@[simp, grind =]
lemma shiftHistory_succ {α : Type*} (xNext : α) (xHist : ℕ → α) (j : ℕ) :
    shiftHistory xNext xHist (j + 1) = xHist j := rfl

section Rollout

variable {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
  (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (fExt : ℕ → EuclideanSpace ℝ (Fin d)) (ψ Δt : ℝ) (k : ℕ)
  (uInit vInit : ℕ → EuclideanSpace ℝ (Fin d))

/-- Multi-step state `(uHist_n, vHist_n, Φ_n)` of the unrecovered IMEX-BDF`k`-SAV scheme starting
from initial history `(uInit, vInit)`. -/
noncomputable def imexBdfSavState :
    ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → EuclideanSpace ℝ (Fin d)) × ℝ
  | 0 => (uInit, vInit, savScalar M K ψ (uInit 0) (vInit 0))
  | n + 1 =>
    let s := imexBdfSavState n
    let step := imexBdfSavStep M C K fNL (fExt (n + 1)) ψ Δt k
      (fun j : Fin k ↦ s.1 j) (fun j : Fin k ↦ s.2.1 j) s.2.2
    (shiftHistory step.1 s.1, shiftHistory step.2.1 s.2.1, step.2.2)

/-- Definitional unfolding of `imexBdfSavState` by step cases. -/
lemma imexBdfSavState_def (n : ℕ) :
    imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n =
      match n with
      | 0 => (uInit, vInit, savScalar M K ψ (uInit 0) (vInit 0))
      | m + 1 =>
        let s := imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit m
        let step := imexBdfSavStep M C K fNL (fExt (m + 1)) ψ Δt k
          (fun j : Fin k ↦ s.1 j) (fun j : Fin k ↦ s.2.1 j) s.2.2
        (shiftHistory step.1 s.1, shiftHistory step.2.1 s.2.1, step.2.2) := by
  cases n <;> rfl

/-- Initial state of `imexBdfSavState` at step `0`. -/
@[simp, grind =]
lemma imexBdfSavState_zero :
    imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit 0 =
      (uInit, vInit, savScalar M K ψ (uInit 0) (vInit 0)) := rfl

/-- One-step recursion of `imexBdfSavState` at `n + 1`. -/
@[simp, grind =]
lemma imexBdfSavState_succ (n : ℕ) :
    imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit (n + 1) =
      let s := imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n
      let step := imexBdfSavStep M C K fNL (fExt (n + 1)) ψ Δt k
        (fun j : Fin k ↦ s.1 j) (fun j : Fin k ↦ s.2.1 j) s.2.2
      (shiftHistory step.1 s.1, shiftHistory step.2.1 s.2.1, step.2.2) := rfl

/-- Displacement trajectory `u_n` of the multi-step IMEX-BDF`k`-SAV scheme. -/
noncomputable def imexBdfSavDisp (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n).1 0

/-- Definitional unfolding of `imexBdfSavDisp`. -/
lemma imexBdfSavDisp_def (n : ℕ) :
    imexBdfSavDisp M C K fNL fExt ψ Δt k uInit vInit n =
      (imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n).1 0 := rfl

/-- Velocity trajectory `v_n` of the multi-step IMEX-BDF`k`-SAV scheme. -/
noncomputable def imexBdfSavVel (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n).2.1 0

/-- Definitional unfolding of `imexBdfSavVel`. -/
lemma imexBdfSavVel_def (n : ℕ) :
    imexBdfSavVel M C K fNL fExt ψ Δt k uInit vInit n =
      (imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n).2.1 0 := rfl

/-- SAV trajectory `Φ_n` of the multi-step IMEX-BDF`k`-SAV scheme. -/
noncomputable def imexBdfSavPhi (n : ℕ) : ℝ :=
  (imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n).2.2

/-- Definitional unfolding of `imexBdfSavPhi`. -/
lemma imexBdfSavPhi_def (n : ℕ) :
    imexBdfSavPhi M C K fNL fExt ψ Δt k uInit vInit n =
      (imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n).2.2 := rfl

/-- Initial displacement `imexBdfSavDisp ... 0 = uInit 0`. -/
@[simp, grind =]
lemma imexBdfSavDisp_zero : imexBdfSavDisp M C K fNL fExt ψ Δt k uInit vInit 0 = uInit 0 := rfl

/-- Initial velocity `imexBdfSavVel ... 0 = vInit 0`. -/
@[simp, grind =]
lemma imexBdfSavVel_zero : imexBdfSavVel M C K fNL fExt ψ Δt k uInit vInit 0 = vInit 0 := rfl

/-- Initial SAV value `imexBdfSavPhi ... 0 = savScalar M K ψ (uInit 0) (vInit 0)`. -/
@[simp, grind =]
lemma imexBdfSavPhi_zero :
    imexBdfSavPhi M C K fNL fExt ψ Δt k uInit vInit 0 = savScalar M K ψ (uInit 0) (vInit 0) := rfl

/-- Step update of `imexBdfSavDisp` at `n + 1`. -/
@[simp, grind =]
lemma imexBdfSavDisp_succ (n : ℕ) :
    imexBdfSavDisp M C K fNL fExt ψ Δt k uInit vInit (n + 1) =
      (imexBdfSavStep M C K fNL (fExt (n + 1)) ψ Δt k
        (fun j : Fin k ↦ (imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n).1 j)
        (fun j : Fin k ↦ (imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n).2.1 j)
        (imexBdfSavPhi M C K fNL fExt ψ Δt k uInit vInit n)).1 := rfl

/-- Step update of `imexBdfSavVel` at `n + 1`. -/
@[simp, grind =]
lemma imexBdfSavVel_succ (n : ℕ) :
    imexBdfSavVel M C K fNL fExt ψ Δt k uInit vInit (n + 1) =
      (imexBdfSavStep M C K fNL (fExt (n + 1)) ψ Δt k
        (fun j : Fin k ↦ (imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n).1 j)
        (fun j : Fin k ↦ (imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n).2.1 j)
        (imexBdfSavPhi M C K fNL fExt ψ Δt k uInit vInit n)).2.1 := rfl

/-- Step update of `imexBdfSavPhi` at `n + 1`. -/
@[simp, grind =]
lemma imexBdfSavPhi_succ (n : ℕ) :
    imexBdfSavPhi M C K fNL fExt ψ Δt k uInit vInit (n + 1) =
      (imexBdfSavStep M C K fNL (fExt (n + 1)) ψ Δt k
        (fun j : Fin k ↦ (imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n).1 j)
        (fun j : Fin k ↦ (imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n).2.1 j)
        (imexBdfSavPhi M C K fNL fExt ψ Δt k uInit vInit n)).2.2 := rfl

/-- Exact lag lookup in the displacement history buffer of `imexBdfSavState`. -/
lemma imexBdfSavState_fst_apply (n j : ℕ) :
    (imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n).1 j =
      if j ≤ n then imexBdfSavDisp M C K fNL fExt ψ Δt k uInit vInit (n - j)
      else uInit (j - n) := by
  induction n generalizing j with
  | zero => rcases j with _ | j <;> simp
  | succ m ih =>
    rcases j with _ | j
    · simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]; rfl
    · simp only [imexBdfSavState_succ, shiftHistory_succ, ih j]
      rw [if_congr Nat.succ_le_succ_iff rfl rfl]
      split_ifs <;> simp

/-- Exact lag lookup in the velocity history buffer of `imexBdfSavState`. -/
lemma imexBdfSavState_snd_fst_apply (n j : ℕ) :
    (imexBdfSavState M C K fNL fExt ψ Δt k uInit vInit n).2.1 j =
      if j ≤ n then imexBdfSavVel M C K fNL fExt ψ Δt k uInit vInit (n - j)
      else vInit (j - n) := by
  induction n generalizing j with
  | zero => rcases j with _ | j <;> simp
  | succ m ih =>
    rcases j with _ | j
    · simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]; rfl
    · simp only [imexBdfSavState_succ, shiftHistory_succ, ih j]
      rw [if_congr Nat.succ_le_succ_iff rfl rfl]
      split_ifs <;> simp

end Rollout

section AlgRollout

variable {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
  (fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (fExt : ℕ → EuclideanSpace ℝ (Fin d)) (ψ Δt εTol : ℝ)

/-- Complete recovery-augmented multi-step IMEX-BDF`k`-SAV rollout state combining the
`(k - 1)`-step starting trajectory `(uStart, vStart)` for `n < k` with IMEX-BDF`k`-SAV stepping and
`εTol * ψ` temporal-locking recovery for `k ≤ n + 1`. -/
noncomputable def imexBdfSavAlgState (k : ℕ)
    (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → EuclideanSpace ℝ (Fin d)) × ℝ
  | 0 => (fun _ ↦ uStart 0, fun _ ↦ vStart 0, savScalar M K ψ (uStart 0) (vStart 0))
  | n + 1 =>
    let s := imexBdfSavAlgState k uStart vStart n
    if n + 1 < k then
      (shiftHistory (uStart (n + 1)) s.1, shiftHistory (vStart (n + 1)) s.2.1,
       savScalar M K ψ (uStart (n + 1)) (vStart (n + 1)))
    else
      let step := imexBdfSavStep M C K fNL (fExt (n + 1)) ψ Δt k
        (fun j : Fin k ↦ s.1 j) (fun j : Fin k ↦ s.2.1 j) s.2.2
      let ΦRec := if step.2.2 < εTol * ψ then savScalar M K ψ step.1 step.2.1 else step.2.2
      (shiftHistory step.1 s.1, shiftHistory step.2.1 s.2.1, ΦRec)

/-- Definitional unfolding of `imexBdfSavAlgState` by step cases. -/
lemma imexBdfSavAlgState_def (k : ℕ) (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n =
      match n with
      | 0 => (fun _ ↦ uStart 0, fun _ ↦ vStart 0, savScalar M K ψ (uStart 0) (vStart 0))
      | m + 1 =>
        let s := imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart m
        if m + 1 < k then
          (shiftHistory (uStart (m + 1)) s.1, shiftHistory (vStart (m + 1)) s.2.1,
           savScalar M K ψ (uStart (m + 1)) (vStart (m + 1)))
        else
          let step := imexBdfSavStep M C K fNL (fExt (m + 1)) ψ Δt k
            (fun j : Fin k ↦ s.1 j) (fun j : Fin k ↦ s.2.1 j) s.2.2
          let ΦRec := if step.2.2 < εTol * ψ then savScalar M K ψ step.1 step.2.1 else step.2.2
          (shiftHistory step.1 s.1, shiftHistory step.2.1 s.2.1, ΦRec) := by
  cases n <;> rfl

/-- Initial state of `imexBdfSavAlgState` at step `0`. -/
@[simp, grind =]
lemma imexBdfSavAlgState_zero (k : ℕ) (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart 0 =
      (fun _ ↦ uStart 0, fun _ ↦ vStart 0, savScalar M K ψ (uStart 0) (vStart 0)) := rfl

/-- Starting-phase transition of `imexBdfSavAlgState` when `n + 1 < k`. -/
lemma imexBdfSavAlgState_succ_of_lt {k n : ℕ} (hn : n + 1 < k)
    (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart (n + 1) =
      let s := imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n
      (shiftHistory (uStart (n + 1)) s.1, shiftHistory (vStart (n + 1)) s.2.1,
       savScalar M K ψ (uStart (n + 1)) (vStart (n + 1))) := by
  rw [imexBdfSavAlgState_def]; simp [hn]

/-- Main-loop transition of `imexBdfSavAlgState` with temporal-locking recovery when `k ≤ n + 1`. -/
lemma imexBdfSavAlgState_succ_of_ge {k n : ℕ} (hn : k ≤ n + 1)
    (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart (n + 1) =
      let s := imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n
      let step := imexBdfSavStep M C K fNL (fExt (n + 1)) ψ Δt k
        (fun j : Fin k ↦ s.1 j) (fun j : Fin k ↦ s.2.1 j) s.2.2
      let ΦRec := if step.2.2 < εTol * ψ then savScalar M K ψ step.1 step.2.1 else step.2.2
      (shiftHistory step.1 s.1, shiftHistory step.2.1 s.2.1, ΦRec) := by
  have hnot : ¬ (n + 1 < k) := not_lt.mpr hn
  rw [imexBdfSavAlgState_def]; simp [hnot]

/-- Displacement trajectory `u_n` of the recovery-augmented multi-step IMEX-BDF`k`-SAV rollout
(`imexBdfSavAlgState`). -/
noncomputable def imexBdfSavAlgDisp (k : ℕ) (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d))
    (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n).1 0

/-- Definitional unfolding of `imexBdfSavAlgDisp`. -/
lemma imexBdfSavAlgDisp_def (k : ℕ) (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    imexBdfSavAlgDisp M C K fNL fExt ψ Δt εTol k uStart vStart n =
      (imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n).1 0 := rfl

/-- Velocity trajectory `v_n` of the recovery-augmented multi-step IMEX-BDF`k`-SAV rollout
(`imexBdfSavAlgState`). -/
noncomputable def imexBdfSavAlgVel (k : ℕ) (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d))
    (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n).2.1 0

/-- Definitional unfolding of `imexBdfSavAlgVel`. -/
lemma imexBdfSavAlgVel_def (k : ℕ) (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    imexBdfSavAlgVel M C K fNL fExt ψ Δt εTol k uStart vStart n =
      (imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n).2.1 0 := rfl

/-- Scalar auxiliary variable trajectory `Φ_n` of the recovery-augmented multi-step IMEX-BDF`k`-SAV
rollout (`imexBdfSavAlgState`). -/
noncomputable def imexBdfSavAlgPhi (k : ℕ) (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d))
    (n : ℕ) : ℝ :=
  (imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n).2.2

/-- Definitional unfolding of `imexBdfSavAlgPhi`. -/
lemma imexBdfSavAlgPhi_def (k : ℕ) (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    imexBdfSavAlgPhi M C K fNL fExt ψ Δt εTol k uStart vStart n =
      (imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n).2.2 := rfl

/-- Initial displacement `imexBdfSavAlgDisp ... 0 = uStart 0`. -/
@[simp, grind =]
lemma imexBdfSavAlgDisp_zero (k : ℕ) (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    imexBdfSavAlgDisp M C K fNL fExt ψ Δt εTol k uStart vStart 0 = uStart 0 := rfl

/-- Initial velocity `imexBdfSavAlgVel ... 0 = vStart 0`. -/
@[simp, grind =]
lemma imexBdfSavAlgVel_zero (k : ℕ) (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    imexBdfSavAlgVel M C K fNL fExt ψ Δt εTol k uStart vStart 0 = vStart 0 := rfl

/-- Initial SAV value `imexBdfSavAlgPhi ... 0 = savScalar M K ψ (uStart 0) (vStart 0)`. -/
@[simp, grind =]
lemma imexBdfSavAlgPhi_zero (k : ℕ) (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    imexBdfSavAlgPhi M C K fNL fExt ψ Δt εTol k uStart vStart 0 =
      savScalar M K ψ (uStart 0) (vStart 0) := rfl

/-- During the starting phase `n < k`, `imexBdfSavAlgDisp` agrees with `uStart n`. -/
lemma imexBdfSavAlgDisp_of_lt {k n : ℕ} (hn : n < k)
    (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    imexBdfSavAlgDisp M C K fNL fExt ψ Δt εTol k uStart vStart n = uStart n := by
  rcases n with _ | m
  · rfl
  · rw [imexBdfSavAlgDisp_def, imexBdfSavAlgState_succ_of_lt M C K fNL fExt ψ Δt εTol hn]; rfl

/-- During the starting phase `n < k`, `imexBdfSavAlgVel` agrees with `vStart n`. -/
lemma imexBdfSavAlgVel_of_lt {k n : ℕ} (hn : n < k)
    (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    imexBdfSavAlgVel M C K fNL fExt ψ Δt εTol k uStart vStart n = vStart n := by
  rcases n with _ | m
  · rfl
  · rw [imexBdfSavAlgVel_def, imexBdfSavAlgState_succ_of_lt M C K fNL fExt ψ Δt εTol hn]; rfl

/-- During the starting phase `n < k`, `imexBdfSavAlgPhi` equals
`savScalar M K ψ (uStart n) (vStart n)`. -/
lemma imexBdfSavAlgPhi_of_lt {k n : ℕ} (hn : n < k)
    (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    imexBdfSavAlgPhi M C K fNL fExt ψ Δt εTol k uStart vStart n =
      savScalar M K ψ (uStart n) (vStart n) := by
  rcases n with _ | m
  · rfl
  · rw [imexBdfSavAlgPhi_def, imexBdfSavAlgState_succ_of_lt M C K fNL fExt ψ Δt εTol hn]

/-- At the end of the starting phase `n = k - 1` (for `1 ≤ k`), `imexBdfSavAlgPhi` is initialized
to `savScalar M K ψ (uStart (k - 1)) (vStart (k - 1))`. -/
lemma imexBdfSavAlgPhi_pred {k : ℕ} (hk : 1 ≤ k)
    (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    imexBdfSavAlgPhi M C K fNL fExt ψ Δt εTol k uStart vStart (k - 1) =
      savScalar M K ψ (uStart (k - 1)) (vStart (k - 1)) :=
  imexBdfSavAlgPhi_of_lt M C K fNL fExt ψ Δt εTol (Nat.sub_lt hk zero_lt_one) uStart vStart

/-- Main-loop displacement update of `imexBdfSavAlgDisp` at `n + 1` when `k ≤ n + 1`. -/
lemma imexBdfSavAlgDisp_succ_of_ge {k n : ℕ} (hn : k ≤ n + 1)
    (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    imexBdfSavAlgDisp M C K fNL fExt ψ Δt εTol k uStart vStart (n + 1) =
      (imexBdfSavStep M C K fNL (fExt (n + 1)) ψ Δt k
        (fun j : Fin k ↦ (imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n).1 j)
        (fun j : Fin k ↦ (imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n).2.1 j)
        (imexBdfSavAlgPhi M C K fNL fExt ψ Δt εTol k uStart vStart n)).1 := by
  rw [imexBdfSavAlgDisp_def, imexBdfSavAlgState_succ_of_ge M C K fNL fExt ψ Δt εTol hn,
    imexBdfSavAlgPhi_def]
  rfl

/-- Main-loop velocity update of `imexBdfSavAlgVel` at `n + 1` when `k ≤ n + 1`. -/
lemma imexBdfSavAlgVel_succ_of_ge {k n : ℕ} (hn : k ≤ n + 1)
    (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    imexBdfSavAlgVel M C K fNL fExt ψ Δt εTol k uStart vStart (n + 1) =
      (imexBdfSavStep M C K fNL (fExt (n + 1)) ψ Δt k
        (fun j : Fin k ↦ (imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n).1 j)
        (fun j : Fin k ↦ (imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n).2.1 j)
        (imexBdfSavAlgPhi M C K fNL fExt ψ Δt εTol k uStart vStart n)).2.1 := by
  rw [imexBdfSavAlgVel_def, imexBdfSavAlgState_succ_of_ge M C K fNL fExt ψ Δt εTol hn,
    imexBdfSavAlgPhi_def]
  rfl

/-- Main-loop SAV update with temporal-locking recovery of `imexBdfSavAlgPhi` at `n + 1` when
`k ≤ n + 1`. -/
lemma imexBdfSavAlgPhi_succ_of_ge {k n : ℕ} (hn : k ≤ n + 1)
    (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    imexBdfSavAlgPhi M C K fNL fExt ψ Δt εTol k uStart vStart (n + 1) =
      let step := imexBdfSavStep M C K fNL (fExt (n + 1)) ψ Δt k
        (fun j : Fin k ↦ (imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n).1 j)
        (fun j : Fin k ↦ (imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n).2.1 j)
        (imexBdfSavAlgPhi M C K fNL fExt ψ Δt εTol k uStart vStart n)
      if step.2.2 < εTol * ψ then savScalar M K ψ step.1 step.2.1 else step.2.2 := by
  rw [imexBdfSavAlgPhi_def, imexBdfSavAlgState_succ_of_ge M C K fNL fExt ψ Δt εTol hn,
    imexBdfSavAlgPhi_def]

/-- Exact lag lookup in the displacement history buffer of `imexBdfSavAlgState` for `j ≤ n`. -/
lemma imexBdfSavAlgState_fst_apply_of_le (k : ℕ)
    (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) {n j : ℕ} (hj : j ≤ n) :
    (imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n).1 j =
      imexBdfSavAlgDisp M C K fNL fExt ψ Δt εTol k uStart vStart (n - j) := by
  induction n generalizing j with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hj; rfl
  | succ m ih =>
    rcases j with _ | j
    · rfl
    · have hjm : j ≤ m := Nat.le_of_succ_le_succ hj
      rw [Nat.succ_sub_succ_eq_sub, ← ih hjm]
      by_cases hlt : m + 1 < k
      · rw [imexBdfSavAlgState_succ_of_lt M C K fNL fExt ψ Δt εTol hlt]; rfl
      · rw [imexBdfSavAlgState_succ_of_ge M C K fNL fExt ψ Δt εTol (not_lt.mp hlt)]; rfl

/-- Exact lag lookup in the velocity history buffer of `imexBdfSavAlgState` for `j ≤ n`. -/
lemma imexBdfSavAlgState_snd_fst_apply_of_le (k : ℕ)
    (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) {n j : ℕ} (hj : j ≤ n) :
    (imexBdfSavAlgState M C K fNL fExt ψ Δt εTol k uStart vStart n).2.1 j =
      imexBdfSavAlgVel M C K fNL fExt ψ Δt εTol k uStart vStart (n - j) := by
  induction n generalizing j with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hj; rfl
  | succ m ih =>
    rcases j with _ | j
    · rfl
    · have hjm : j ≤ m := Nat.le_of_succ_le_succ hj
      rw [Nat.succ_sub_succ_eq_sub, ← ih hjm]
      by_cases hlt : m + 1 < k
      · rw [imexBdfSavAlgState_succ_of_lt M C K fNL fExt ψ Δt εTol hlt]; rfl
      · rw [imexBdfSavAlgState_succ_of_ge M C K fNL fExt ψ Δt εTol (not_lt.mp hlt)]; rfl

end AlgRollout

end Papers.arxiv_2406_02839
