module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costy Kodsi, Dimosthenis Pasadakis,
   "Nonlinear PageRank Problem for Local Graph Partitioning", arXiv:2409.01834,
   https://arxiv.org/abs/2409.01834. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01834.PerturbedConductance
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Levenberg–Marquardt Method, Full-Rank Jacobian Variant, and Cluster F-Score

This module formalizes Sections 5 and 6 (`sec:numerics` and `sec:exp`) of Kodsi and Pasadakis,
*Nonlinear PageRank Problem for Local Graph Partitioning* (`arXiv:2409.01834`):

1. **Nonlinear residual and least-squares merit function (`numerics.tex:1-21`, `eq:nse`,
   `eq:min`)**:
   - `nprResidual` (`g(x) = β r - T f(x)`) and `nprMeritFn` (`ψ(x) = (1/2) ‖g(x)‖₂²`), showing
     `ψ(x) ≥ 0` and every root `g(x*) = 0` is a global minimizer
     (`isMinOn_nprMeritFn_of_residual_eq_zero`).
2. **Jacobian matrix (`\label{prop:jac}`, `numerics.tex:45-68`)**:
   - `nprJacDiagEntry`, `nprJacDiagMatrix` (`K(x)`), and `nprJacobian` (`J(x) = -T B⁺ K(x) B`).
   - `hasFDerivAt_nprResidual`: Fréchet differentiability of `g` with derivative `J(x)`, and
     `hasGradientAt_nprMeritFn`: gradient `∇ψ(x) = J(x)ᵀ g(x)` (`numerics.tex:35`).
3. **Local Lipschitz continuity of `J` (`numerics.tex:72-96`, Corollary 5.1.1)**:
   - `contDiff_nprJacobian` (`C¹` smoothness) and `locallyLipschitz_nprJacobian`.
4. **Kernel and rank of `J` (`\label{cor:rnkjac}`, `numerics.tex:100-115`)**:
   - `nprJacDiagEntry_pos` (`Kᵢᵢ > 0` for `p > 1`, `ζ > 0`),
     `ker_nprJacobian_eq_ker_orientedIncMatrix` (`ker J(x) = ker B`), and `rank_nprJacobian_eq`
     (`rank J(x) = n - 1`).
5. **Levenberg–Marquardt Hessian, quadratic model, trial step, and reductions
(`\label{prop:hess}`, `numerics.tex:29-42, 119-162`)**:
   - `lmHessian` (`H = Jᵀ J + λ I`), `isSymm_lmHessian`, and `posDef_lmHessian` (`λ > 0`).
   - `lmQuadraticModel` (`θ_c`), `lmTrialStep` (`x_t = x_c - H_c⁻¹ J(x_c)ᵀ g(x_c)`),
     `lmTrialStep_stationary_and_min`, `lmActualReduction` (`ared`), `lmPredictedReduction`
     (`pred`), `lmGainRatio` (`ϱ`), and `lmPredictedReduction_eq`
     (`pred = -(1/2) (x_t - x_c)ᵀ ∇ψ(x_c) ≥ 0`).
6. **Full-rank reduced Jacobian variant (`numerics.tex:165-176`)**:
   - `reducedJacobian` (`J̃(x)` obtained by deleting any single column `v_fix`), proving full column
     rank `rank J̃(x) = n - 1` (`rank_reducedJacobian_eq`) and positive definiteness of
     `H̃_c = J̃ᵀ J̃ + λ_c I` for all `λ_c ≥ 0` (`posDef_reducedLmHessian`).
7. **Cluster evaluation metrics and experimental graph weights (`exp.tex:22-27, 111, 237`)**:
   - `truePositives`, `falsePositives`, `falseNegatives`, `clusterPrecision`, `clusterRecall`,
     and `clusterFScore` (`eq:fscore`), proving `0 ≤ Fscore ≤ 1` and `Fscore = 1 ↔ C_pred = C_true`
     (for nonempty `C_true`), plus `gaussianGraphWeight` and `orbisGraphWeight`.

## Main declarations

- `Papers.arxiv_2409_01834.nprResidual`, `Papers.arxiv_2409_01834.nprMeritFn`,
  `Papers.arxiv_2409_01834.isMinOn_nprMeritFn_of_residual_eq_zero`
- `Papers.arxiv_2409_01834.nprJacDiagEntry`, `Papers.arxiv_2409_01834.nprJacDiagMatrix`,
  `Papers.arxiv_2409_01834.nprJacobian`, `Papers.arxiv_2409_01834.hasFDerivAt_nprResidual`,
  `Papers.arxiv_2409_01834.hasGradientAt_nprMeritFn`
- `Papers.arxiv_2409_01834.contDiff_nprJacobian`,
  `Papers.arxiv_2409_01834.locallyLipschitz_nprJacobian`
- `Papers.arxiv_2409_01834.ker_nprJacobian_eq_ker_orientedIncMatrix`,
  `Papers.arxiv_2409_01834.rank_nprJacobian_eq`
- `Papers.arxiv_2409_01834.lmHessian`, `Papers.arxiv_2409_01834.isSymm_lmHessian`,
  `Papers.arxiv_2409_01834.posDef_lmHessian`, `Papers.arxiv_2409_01834.lmTrialStep`,
  `Papers.arxiv_2409_01834.lmTrialStep_stationary_and_min`,
  `Papers.arxiv_2409_01834.lmPredictedReduction_eq`
- `Papers.arxiv_2409_01834.reducedJacobian`, `Papers.arxiv_2409_01834.rank_reducedJacobian_eq`,
  `Papers.arxiv_2409_01834.posDef_reducedLmHessian`
- `Papers.arxiv_2409_01834.clusterFScore`, `Papers.arxiv_2409_01834.clusterFScore_le_one`,
  `Papers.arxiv_2409_01834.clusterFScore_eq_one_iff`,
  `Papers.arxiv_2409_01834.gaussianGraphWeight`, `Papers.arxiv_2409_01834.orbisGraphWeight`

## Source correspondence

- `numerics.tex`:
  - `\label{eq:nse}`, `\label{eq:min}`: `nprResidual`, `nprMeritFn`,
    `isMinOn_nprMeritFn_of_residual_eq_zero`.
  - `\label{prop:jac}`: `nprJacobian`, `hasFDerivAt_nprResidual`.
  - `numerics.tex:72` (Corollary 5.1.1): `locallyLipschitz_nprJacobian`.
  - `\label{cor:rnkjac}`: `ker_nprJacobian_eq_ker_orientedIncMatrix`, `rank_nprJacobian_eq`.
  - `\label{prop:hess}`: `lmHessian`, `isSymm_lmHessian`, `posDef_lmHessian`.
  - `\label{eq:trialsol}`: `lmQuadraticModel`, `lmTrialStep`, `lmTrialStep_stationary_and_min`,
    `lmPredictedReduction_eq`.
  - `numerics.tex:165-176`: `reducedJacobian`, `rank_reducedJacobian_eq`, `posDef_reducedLmHessian`.
- `exp.tex`:
  - `exp.tex:22`: `clusterFScore`, `clusterFScore_nonneg`,
    `clusterFScore_le_one`, `clusterFScore_eq_one_iff`.
  - `exp.tex:111`, `exp.tex:237`: `gaussianGraphWeight`, `orbisGraphWeight`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2409_01834

/-! ### 1. Nonlinear Residual, Merit Function, and Jacobian (`prop:jac`, Corollary 5.1.1) -/

section MeritAndJacobian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Nonlinear PageRank residual `g(x) = β r - T f(x)`. -/
noncomputable def nprResidual (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ : ℝ) (s : V) (x : V → ℝ) : V → ℝ :=
  β • teleportVec s - nprOperator N orient β p ζ x

/-- Definitional unfolding of `nprResidual`. -/
theorem nprResidual_def (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ : ℝ) (s : V) (x : V → ℝ) :
    nprResidual N orient β p ζ s x = β • teleportVec s - nprOperator N orient β p ζ x := rfl

/-- Least-squares merit function `ψ(x) = (1/2) g(x)ᵀ g(x) = (1/2) ‖g(x)‖₂²`. -/
noncomputable def nprMeritFn (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ : ℝ) (s : V) (x : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : V, (nprResidual N orient β p ζ s x v) ^ 2

/-- Definitional unfolding of `nprMeritFn`. -/
theorem nprMeritFn_def (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ : ℝ) (s : V) (x : V → ℝ) :
    nprMeritFn N orient β p ζ s x = (1 / 2 : ℝ) * ∑ v : V, (nprResidual N orient β p ζ s x v) ^ 2 :=
  rfl

/-- `ψ(x)` equals `(1/2) ‖g(x)‖₂²`. -/
theorem nprMeritFn_eq_half_norm_sq (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ : ℝ) (s : V) (x : V → ℝ) :
    nprMeritFn N orient β p ζ s x =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (nprResidual N orient β p ζ s x)‖ ^ 2 := by
  rw [nprMeritFn_def, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- `ψ(x) ≥ 0` for all `x ∈ ℝ^V` (`numerics.tex:13`). -/
theorem nprMeritFn_nonneg (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ : ℝ) (s : V) (x : V → ℝ) :
    0 ≤ nprMeritFn N orient β p ζ s x := by
  rw [nprMeritFn_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ ↦ sq_nonneg _)

/-- `ψ(x) = 0` if and only if `g(x) = 0`. -/
theorem nprMeritFn_eq_zero_iff (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ : ℝ) (s : V) (x : V → ℝ) :
    nprMeritFn N orient β p ζ s x = 0 ↔ nprResidual N orient β p ζ s x = 0 := by
  rw [nprMeritFn_def]
  simp only [mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ sq_nonneg _]
  simp [funext_iff]

/-- Every root `x*` of `g(x*) = 0` is a global minimizer of `ψ` (`numerics.tex:9-16`). -/
theorem isMinOn_nprMeritFn_of_residual_eq_zero (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ : ℝ) (s : V) {x_star : V → ℝ}
    (hroot : nprResidual N orient β p ζ s x_star = 0) (x : V → ℝ) :
    nprMeritFn N orient β p ζ s x_star ≤ nprMeritFn N orient β p ζ s x := by
  rw [(nprMeritFn_eq_zero_iff N orient β p ζ s x_star).mpr hroot]
  exact nprMeritFn_nonneg N orient β p ζ s x

/-- Diagonal entry `(z² + ζ)^((p - 2)/2) + (p - 2) z² (z² + ζ)^((p - 4)/2)` of `K(x)`. -/
noncomputable def nprJacDiagEntry (p ζ z : ℝ) : ℝ :=
  (z ^ 2 + ζ) ^ ((p - 2) / 2) + (p - 2) * z ^ 2 * (z ^ 2 + ζ) ^ ((p - 4) / 2)

/-- Definitional unfolding of `nprJacDiagEntry`. -/
theorem nprJacDiagEntry_def (p ζ z : ℝ) :
    nprJacDiagEntry p ζ z =
      (z ^ 2 + ζ) ^ ((p - 2) / 2) + (p - 2) * z ^ 2 * (z ^ 2 + ζ) ^ ((p - 4) / 2) := rfl

/-- Diagonal matrix `K(x)` of derivatives of the regularized nonlinear edge map. -/
noncomputable def nprJacDiagMatrix (G : SimpleGraph V) (orient : G.edgeSet → V × V)
    (p ζ : ℝ) (x : V → ℝ) : Matrix G.edgeSet G.edgeSet ℝ :=
  Matrix.diagonal (fun e ↦ nprJacDiagEntry p ζ ((orientedIncMatrix G orient *ᵥ x) e))

/-- Jacobian matrix `J(x) = -T B⁺ K(x) B` of `g(x) = β r - T f(x)`. -/
noncomputable def nprJacobian (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ : ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  -(pagerankLinearOperator N β * (orientedIncMatrix N.supportGraph orient).pinv *
    nprJacDiagMatrix N.supportGraph orient p ζ x * orientedIncMatrix N.supportGraph orient)

/-- Definitional unfolding of `nprJacobian`. -/
theorem nprJacobian_def (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ : ℝ) (x : V → ℝ) :
    nprJacobian N orient β p ζ x =
      -(pagerankLinearOperator N β * (orientedIncMatrix N.supportGraph orient).pinv *
        nprJacDiagMatrix N.supportGraph orient p ζ x * orientedIncMatrix N.supportGraph orient) :=
  rfl

private lemma hasDerivAt_nprScalar (p : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s ^ 2 + ζ) ^ ((p - 2) / 2) * s) (nprJacDiagEntry p ζ t) t := by
  have hbase_pos : 0 < t ^ 2 + ζ := lt_of_lt_of_le hζ (le_add_of_nonneg_left (sq_nonneg t))
  have hquad : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ζ) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const ζ)
  have hrpow : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + ζ) ^ ((p - 2) / 2))
      ((2 * t) * ((p - 2) / 2) * (t ^ 2 + ζ) ^ ((p - 2) / 2 - 1)) t :=
    hquad.rpow_const (Or.inl hbase_pos.ne')
  have hprod := hrpow.mul (hasDerivAt_id t)
  refine hprod.congr_deriv ?_
  dsimp only [nprJacDiagEntry, id_eq]
  have hexp : (p - 2) / 2 - 1 = (p - 4) / 2 := by ring
  rw [hexp]
  ring

/-- **Proposition 5.1 (`prop:jac`)**: For `ζ > 0`, `g(x) = β r - T f(x)` is Fréchet differentiable
everywhere on `ℝ^V` with Jacobian `J(x) = -T B⁺ K(x) B`. -/
theorem hasFDerivAt_nprResidual (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (s : V) (x : V → ℝ) :
    HasFDerivAt (nprResidual N orient β p ζ s)
      (nprJacobian N orient β p ζ x).mulVecLin.toContinuousLinearMap x := by
  classical
  let B := orientedIncMatrix N.supportGraph orient
  let A : Matrix V N.supportGraph.edgeSet ℝ := pagerankLinearOperator N β * B.pinv
  have hcomp : ∀ e : N.supportGraph.edgeSet,
      HasFDerivAt (fun y : V → ℝ ↦ nprEdgeMap p ζ (B *ᵥ y) e)
        ((nprJacDiagEntry p ζ ((B *ᵥ x) e)) •
          ((ContinuousLinearMap.proj e).comp B.mulVecLin.toContinuousLinearMap)) x := by
    intro e
    have h1 := (hasDerivAt_nprScalar p hζ ((B *ᵥ x) e)).comp_hasFDerivAt x
      ((ContinuousLinearMap.proj e).comp B.mulVecLin.toContinuousLinearMap).hasFDerivAt
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp [nprEdgeMap_apply])
  have hedge_fderiv : HasFDerivAt (fun y : V → ℝ ↦ nprEdgeMap p ζ (B *ᵥ y))
      (ContinuousLinearMap.pi fun e ↦
        (nprJacDiagEntry p ζ ((B *ᵥ x) e)) •
          ((ContinuousLinearMap.proj e).comp B.mulVecLin.toContinuousLinearMap)) x :=
    hasFDerivAt_pi.mpr hcomp
  have hop_eq : nprOperator N orient β p ζ =
      fun y : V → ℝ ↦ A.mulVecLin.toContinuousLinearMap (nprEdgeMap p ζ (B *ᵥ y)) := by
    ext y
    simp [nprOperator_def, A, B, Matrix.mulVec_mulVec]
  have hop_fderiv : HasFDerivAt (nprOperator N orient β p ζ)
      (A.mulVecLin.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun e ↦
          (nprJacDiagEntry p ζ ((B *ᵥ x) e)) •
            ((ContinuousLinearMap.proj e).comp B.mulVecLin.toContinuousLinearMap))) x := by
    rw [hop_eq]
    exact A.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp x hedge_fderiv
  have hres_eq : nprResidual N orient β p ζ s =
      fun y : V → ℝ ↦ β • teleportVec s - nprOperator N orient β p ζ y := rfl
  rw [hres_eq]
  refine ((hasFDerivAt_const (β • teleportVec s) x).sub hop_fderiv).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h ↦ ?_
  change (0 : (V → ℝ) →L[ℝ] (V → ℝ)) h -
      A *ᵥ (fun e ↦ nprJacDiagEntry p ζ ((B *ᵥ x) e) * (B *ᵥ h) e) =
    nprJacobian N orient β p ζ x *ᵥ h
  have hdiag_vec : (fun e ↦ nprJacDiagEntry p ζ ((B *ᵥ x) e) * (B *ᵥ h) e) =
      nprJacDiagMatrix N.supportGraph orient p ζ x *ᵥ (B *ᵥ h) := by
    ext e
    simp [nprJacDiagMatrix, B, Matrix.mulVec_diagonal]
  rw [zero_apply, zero_sub, hdiag_vec, nprJacobian_def, Matrix.neg_mulVec]
  simp only [A, B, Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Gradient formula `∇ψ(x) = J(x)ᵀ g(x)` (`numerics.tex:35`). -/
theorem hasGradientAt_nprMeritFn (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (s : V) (x : V → ℝ) :
    HasFDerivAt (nprMeritFn N orient β p ζ s)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun h : V → ℝ ↦
             ((nprJacobian N orient β p ζ x)ᵀ *ᵥ nprResidual N orient β p ζ s x) ⬝ᵥ h
           map_add' := fun h₁ h₂ ↦ dotProduct_add _ _ _
           map_smul' := fun r h ↦ by simp [dotProduct_smul] } : (V → ℝ) →ₗ[ℝ] ℝ)) x := by
  have hg := hasFDerivAt_nprResidual N orient β p hζ s x
  have hterm : ∀ v ∈ (Finset.univ : Finset V),
      HasFDerivAt (fun y : V → ℝ ↦ (nprResidual N orient β p ζ s y v) ^ 2)
        ((2 * nprResidual N orient β p ζ s x v) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v).comp
            (nprJacobian N orient β p ζ x).mulVecLin.toContinuousLinearMap)) x := by
    intro v _
    have hv : HasFDerivAt (fun y : V → ℝ ↦ nprResidual N orient β p ζ s y v)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v).comp
          (nprJacobian N orient β p ζ x).mulVecLin.toContinuousLinearMap) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v).hasFDerivAt.comp x hg
    convert hv.pow 2 using 1
    ext h
    simp [smul_eq_mul, mul_assoc]
  have hsum := (HasFDerivAt.sum hterm).const_mul (1 / 2 : ℝ)
  have hmerit_eq : nprMeritFn N orient β p ζ s =
      fun y : V → ℝ ↦ (1 / 2 : ℝ) *
        (∑ v ∈ (Finset.univ : Finset V),
          fun y : V → ℝ ↦ (nprResidual N orient β p ζ s y v) ^ 2) y := by
    ext y
    simp [nprMeritFn_def, Finset.sum_apply]
  rw [hmerit_eq]
  refine hsum.congr_fderiv ?_
  ext h
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.proj_apply, Matrix.mulVecLin_apply,
    smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

/-- `C¹` smoothness of `x ↦ J(x)` on `ℝ^V` for `ζ > 0` (`numerics.tex:72-96`). -/
theorem contDiff_nprJacobian (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ContDiff ℝ 1 (nprJacobian N orient β p ζ) := by
  classical
  let B := orientedIncMatrix N.supportGraph orient
  have hdiag : ∀ e : N.supportGraph.edgeSet,
      ContDiff ℝ 1 (fun x : V → ℝ ↦ nprJacDiagEntry p ζ ((B *ᵥ x) e)) := by
    intro e
    let linE : (V → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj e).comp B.mulVecLin.toContinuousLinearMap
    have hlin : ContDiff ℝ 1 linE := linE.contDiff
    have hbase : ContDiff ℝ 1 (fun x : V → ℝ ↦ (linE x) ^ 2 + ζ) :=
      (hlin.pow 2).add contDiff_const
    have hne : ∀ x : V → ℝ, (linE x) ^ 2 + ζ ≠ 0 := fun x ↦
      (lt_of_lt_of_le hζ (le_add_of_nonneg_left (sq_nonneg _))).ne'
    have h1 : ContDiff ℝ 1 (fun x : V → ℝ ↦ ((linE x) ^ 2 + ζ) ^ ((p - 2) / 2)) :=
      hbase.rpow_const_of_ne hne
    have h2 : ContDiff ℝ 1 (fun x : V → ℝ ↦ ((linE x) ^ 2 + ζ) ^ ((p - 4) / 2)) :=
      hbase.rpow_const_of_ne hne
    simpa [nprJacDiagEntry, linE] using h1.add ((contDiff_const.mul (hlin.pow 2)).mul h2)
  change ContDiff ℝ 1 (fun x : V → ℝ ↦ (fun i j : V ↦ nprJacobian N orient β p ζ x i j))
  rw [contDiff_pi]
  intro i
  rw [contDiff_pi]
  intro j
  have hentry : (fun x : V → ℝ ↦ nprJacobian N orient β p ζ x i j) =
      fun x : V → ℝ ↦ -∑ e : N.supportGraph.edgeSet,
        (pagerankLinearOperator N β * B.pinv) i e *
          nprJacDiagEntry p ζ ((B *ᵥ x) e) * B e j := by
    ext x
    simp only [nprJacobian_def, nprJacDiagMatrix, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Finset.sum_mul, B]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun e _ ↦ ?_)
    rw [Finset.sum_eq_single e]
    · simp only [↓reduceIte]
    · intro e' _ hne
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ e))
  rw [hentry]
  refine ContDiff.neg (ContDiff.sum fun e _ ↦ ?_)
  exact (contDiff_const.mul (hdiag e)).mul contDiff_const

/-- **Corollary 5.1.1 (`numerics.tex:72`)**: For `ζ > 0`, the Jacobian `J : (V → ℝ) → Matrix V V ℝ`
is locally Lipschitz continuous. -/
theorem locallyLipschitz_nprJacobian (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    LocallyLipschitz (nprJacobian N orient β p ζ) :=
  (contDiff_nprJacobian N orient β p hζ).locallyLipschitz

end MeritAndJacobian

/-! ### 2. Kernel and Rank of the Jacobian (`cor:rnkjac`) -/

section JacobianRank

variable {V : Type*} [Fintype V]

/-- Positivity of every diagonal entry of `K(x)` for `p > 1` and `ζ > 0`
(`numerics.tex:105-112`). -/
theorem nprJacDiagEntry_pos {p ζ : ℝ} (hp1 : 1 < p) (hζ : 0 < ζ) (z : ℝ) :
    0 < nprJacDiagEntry p ζ z := by
  dsimp only [nprJacDiagEntry]
  have hbase : 0 < z ^ 2 + ζ := lt_of_lt_of_le hζ (le_add_of_nonneg_left (sq_nonneg z))
  have hsplit : (z ^ 2 + ζ) ^ ((p - 2) / 2) = (z ^ 2 + ζ) * (z ^ 2 + ζ) ^ ((p - 4) / 2) := by
    have hexp : (p - 2) / 2 = 1 + (p - 4) / 2 := by ring
    rw [hexp, Real.rpow_add hbase, Real.rpow_one]
  rw [hsplit]
  have halg : (z ^ 2 + ζ) * (z ^ 2 + ζ) ^ ((p - 4) / 2) +
      (p - 2) * z ^ 2 * (z ^ 2 + ζ) ^ ((p - 4) / 2) =
      ((p - 1) * z ^ 2 + ζ) * (z ^ 2 + ζ) ^ ((p - 4) / 2) := by ring
  rw [halg]
  have hcoeff : 0 < (p - 1) * z ^ 2 + ζ := by
    have h1 : 0 ≤ (p - 1) * z ^ 2 := mul_nonneg (sub_nonneg.mpr hp1.le) (sq_nonneg z)
    linarith
  exact mul_pos hcoeff (Real.rpow_pos_of_pos hbase _)

/-- **Corollary 5.1.2 (`cor:rnkjac`) — kernel equality**: For `p > 1`, `ζ > 0`, `β > 0`, and
strictly positive vertex degrees, `ker J(x) = ker B`. -/
theorem ker_nprJacobian_eq_ker_orientedIncMatrix [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (hdeg : ∀ v : V, 0 < weightedDegree N v)
    (orient : N.supportGraph.edgeSet → V × V) {β p ζ : ℝ} (hβ : 0 < β) (hp1 : 1 < p)
    (hζ : 0 < ζ) (x : V → ℝ) :
    LinearMap.ker (nprJacobian N orient β p ζ x).mulVecLin =
      LinearMap.ker (orientedIncMatrix N.supportGraph orient).mulVecLin := by
  let B := orientedIncMatrix N.supportGraph orient
  let K := nprJacDiagMatrix N.supportGraph orient p ζ x
  let T := pagerankLinearOperator N β
  have hT_unit : IsUnit T := isUnit_pagerankLinearOperator N hdeg hβ
  have hT_inj : Function.Injective T.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hT_unit
  ext u
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, nprJacobian_def, Matrix.neg_mulVec,
    neg_eq_zero]
  change (T * B.pinv * K * B) *ᵥ u = 0 ↔ B *ᵥ u = 0
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · have hBKB : (B.pinv * K * B) *ᵥ u = 0 := by
      apply hT_inj
      simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hu
    have hBpinv0 : B.pinv *ᵥ (K *ᵥ (B *ᵥ u)) = 0 := by
      simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hBKB
    have hBT0 : Bᵀ *ᵥ (K *ᵥ (B *ᵥ u)) = 0 := by
      have hB_eq : Bᵀ = Bᵀ * B * B.pinv := by
        have h1 : B * B.pinv * B = B := Matrix.mul_pinv_mul_self B
        have hH : (B * B.pinv).IsHermitian := Matrix.isHermitian_mul_pinv B
        have hsymm : (B * B.pinv)ᵀ = B * B.pinv := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
        calc Bᵀ = (B * B.pinv * B)ᵀ := by rw [h1]
          _ = Bᵀ * (B * B.pinv)ᵀ := Matrix.transpose_mul _ _
          _ = Bᵀ * (B * B.pinv) := by rw [hsymm]
          _ = Bᵀ * B * B.pinv := (Matrix.mul_assoc _ _ _).symm
      rw [hB_eq, ← Matrix.mulVec_mulVec, hBpinv0, Matrix.mulVec_zero]
    have hquad : (B *ᵥ u) ⬝ᵥ (K *ᵥ (B *ᵥ u)) = 0 := by
      have h0 : u ⬝ᵥ (Bᵀ *ᵥ (K *ᵥ (B *ᵥ u))) = 0 := by rw [hBT0, dotProduct_zero]
      rwa [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h0
    have hsum : ∑ e : N.supportGraph.edgeSet,
        nprJacDiagEntry p ζ ((B *ᵥ x) e) * ((B *ᵥ u) e) ^ 2 = 0 := by
      rw [dotProduct] at hquad
      refine (Finset.sum_congr rfl fun e _ ↦ ?_).symm.trans hquad
      simp only [K, nprJacDiagMatrix, Matrix.mulVec_diagonal]
      ring
    have hterm : ∀ e : N.supportGraph.edgeSet,
        nprJacDiagEntry p ζ ((B *ᵥ x) e) * ((B *ᵥ u) e) ^ 2 = 0 := fun e ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
        mul_nonneg (nprJacDiagEntry_pos hp1 hζ _).le (sq_nonneg _)).mp hsum e (Finset.mem_univ e)
    ext e
    have hsq : ((B *ᵥ u) e) ^ 2 = 0 :=
      (mul_eq_zero.mp (hterm e)).resolve_left (nprJacDiagEntry_pos hp1 hζ _).ne'
    exact sq_eq_zero_iff.mp hsq
  · simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]

/-- **Corollary 5.1.2 (`cor:rnkjac`) — rank `n - 1`**: For a simple connected weighted graph with
`E ≠ ∅`, `p > 1`, `ζ > 0`, and `β > 0`, `rank J(x) = n - 1` for every `x ∈ ℝ^V`. -/
theorem rank_nprJacobian_eq [DecidableEq V] (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (hconn : N.Connected)
    (hedge : N.supportGraph.edgeSet.Nonempty)
    {orient : N.supportGraph.edgeSet → V × V} (horient : IsEdgeOrientation N.supportGraph orient)
    {β p ζ : ℝ} (hβ : 0 < β) (hp1 : 1 < p) (hζ : 0 < ζ) (x : V → ℝ) :
    (nprJacobian N orient β p ζ x).rank = Fintype.card V - 1 := by
  have hdeg : ∀ v : V, 0 < weightedDegree N v := weightedDegree_pos_of_connected N hconn hedge
  have hker := ker_nprJacobian_eq_ker_orientedIncMatrix N hdeg orient hβ hp1 hζ x
  have hrnJ := (nprJacobian N orient β p ζ x).mulVecLin.finrank_range_add_finrank_ker
  have hrnB := (orientedIncMatrix N.supportGraph orient).mulVecLin.finrank_range_add_finrank_ker
  rw [hker, Module.finrank_pi, ← Matrix.rank] at hrnJ
  rw [Module.finrank_pi, ← Matrix.rank] at hrnB
  have hrank : (nprJacobian N orient β p ζ x).rank =
      (orientedIncMatrix N.supportGraph orient).rank := by
    omega
  rw [hrank]
  exact rank_orientedIncMatrix_of_connected (N.connected_iff.mp hconn) horient

end JacobianRank

/-! ### 3. Levenberg–Marquardt Hessian, Quadratic Model, and Trial Step (`prop:hess`) -/

section LevenbergMarquardtStep

variable {V : Type*} [Fintype V]

/-- Model Hessian `H = Jᵀ J + λ I` (`numerics.tex:39`). -/
def lmHessian {n : Type*} [DecidableEq n] (J : Matrix V n ℝ) (lam : ℝ) :
    Matrix n n ℝ :=
  Jᵀ * J + lam • (1 : Matrix n n ℝ)

/-- Definitional unfolding of `lmHessian`. -/
theorem lmHessian_def {n : Type*} [DecidableEq n] (J : Matrix V n ℝ) (lam : ℝ) :
    lmHessian J lam = Jᵀ * J + lam • (1 : Matrix n n ℝ) := rfl

/-- **Proposition 5.2 (i) (`prop:hess`)**: `H = Jᵀ J + λ I` is symmetric (`Hᵀ = H`). -/
theorem isSymm_lmHessian {n : Type*} [DecidableEq n] (J : Matrix V n ℝ) (lam : ℝ) :
    (lmHessian J lam).IsSymm := by
  rw [Matrix.IsSymm, lmHessian_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]

/-- **Proposition 5.2 (ii) (`prop:hess`)**: When `λ > 0`, `H = Jᵀ J + λ I` is symmetric positive
definite (`Matrix.PosDef`). -/
theorem posDef_lmHessian {n : Type*} [Finite n] [DecidableEq n] (J : Matrix V n ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (lmHessian J lam).PosDef := by
  cases nonempty_fintype n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun y hy ↦ ?_
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isSymm_lmHessian J lam).eq
  · simp only [star_trivial]
    rw [lmHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hJJ : 0 ≤ (J *ᵥ y) ⬝ᵥ (J *ᵥ y) :=
      Finset.sum_nonneg fun v _ ↦ mul_self_nonneg ((J *ᵥ y) v)
    have hyy : 0 < y ⬝ᵥ y := by
      have hne : ∃ i : n, y i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hy (funext hall)
      obtain ⟨i₀, hi₀⟩ := hne
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (y i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hlam_pos : 0 < lam * (y ⬝ᵥ y) := mul_pos hlam hyy
    linarith

/-- Local quadratic model `θ_c(x) = ψ(x_c) + (x - x_c)ᵀ ∇ψ(x_c) + (1/2) (x - x_c)ᵀ H_c (x - x_c)`
(`numerics.tex:31`). -/
noncomputable def lmQuadraticModel [DecidableEq V] (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ lam_c : ℝ) (s : V) (x_c x : V → ℝ) : ℝ :=
  let g_c := nprResidual N orient β p ζ s x_c
  let J_c := nprJacobian N orient β p ζ x_c
  let H_c := lmHessian J_c lam_c
  nprMeritFn N orient β p ζ s x_c +
    (x - x_c) ⬝ᵥ (J_cᵀ *ᵥ g_c) +
    (1 / 2 : ℝ) * ((x - x_c) ⬝ᵥ (H_c *ᵥ (x - x_c)))

/-- Levenberg–Marquardt trial step `x_t = x_c - (J(x_c)ᵀ J(x_c) + λ_c I)⁻¹ J(x_c)ᵀ g(x_c)`. -/
noncomputable def lmTrialStep [DecidableEq V] (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ lam_c : ℝ) (s : V) (x_c : V → ℝ) : V → ℝ :=
  let g_c := nprResidual N orient β p ζ s x_c
  let J_c := nprJacobian N orient β p ζ x_c
  x_c - (lmHessian J_c lam_c)⁻¹ *ᵥ (J_cᵀ *ᵥ g_c)

/-- **Unique minimizer & stationarity (`eq:trialsol`, `numerics.tex:137-143`)**: for `λ_c > 0`,
`x_t = lmTrialStep ...` is the unique stationary point `∇ψ(x_c) + H_c (x_t - x_c) = 0` and unique
global minimizer of `θ_c`. -/
theorem lmTrialStep_stationary_and_min [DecidableEq V] (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ : ℝ) {lam_c : ℝ} (hlam : 0 < lam_c) (s : V) (x_c : V → ℝ) :
    let g_c := nprResidual N orient β p ζ s x_c
    let J_c := nprJacobian N orient β p ζ x_c
    let H_c := lmHessian J_c lam_c
    let x_t := lmTrialStep N orient β p ζ lam_c s x_c
    J_cᵀ *ᵥ g_c + H_c *ᵥ (x_t - x_c) = 0 ∧
      ∀ x : V → ℝ, x ≠ x_t →
        lmQuadraticModel N orient β p ζ lam_c s x_c x_t <
          lmQuadraticModel N orient β p ζ lam_c s x_c x := by
  intro g_c J_c H_c x_t
  have hpd : H_c.PosDef := posDef_lmHessian J_c hlam
  have hunit : IsUnit H_c := hpd.isUnit
  have hHHinv : H_c * H_c⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hstep : x_t - x_c = -(H_c⁻¹ *ᵥ (J_cᵀ *ᵥ g_c)) := by
    dsimp only [x_t, lmTrialStep, H_c, J_c, g_c]
    abel
  have hstat : J_cᵀ *ᵥ g_c + H_c *ᵥ (x_t - x_c) = 0 := by
    rw [hstep, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hHHinv, Matrix.one_mulVec, add_neg_cancel]
  refine ⟨hstat, fun x hne ↦ ?_⟩
  let d := x - x_t
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hx_split : x - x_c = (x_t - x_c) + d := by dsimp only [d]; abel
  have hsymm : H_cᵀ = H_c := (isSymm_lmHessian J_c lam_c).eq
  have hquad_expand : lmQuadraticModel N orient β p ζ lam_c s x_c x =
      lmQuadraticModel N orient β p ζ lam_c s x_c x_t +
        d ⬝ᵥ (J_cᵀ *ᵥ g_c + H_c *ᵥ (x_t - x_c)) +
        (1 / 2 : ℝ) * (d ⬝ᵥ (H_c *ᵥ d)) := by
    dsimp only [lmQuadraticModel]
    change nprMeritFn N orient β p ζ s x_c +
        (x - x_c) ⬝ᵥ (J_cᵀ *ᵥ g_c) +
        (1 / 2 : ℝ) * ((x - x_c) ⬝ᵥ (H_c *ᵥ (x - x_c))) =
      nprMeritFn N orient β p ζ s x_c +
        (x_t - x_c) ⬝ᵥ (J_cᵀ *ᵥ g_c) +
        (1 / 2 : ℝ) * ((x_t - x_c) ⬝ᵥ (H_c *ᵥ (x_t - x_c))) +
        d ⬝ᵥ (J_cᵀ *ᵥ g_c + H_c *ᵥ (x_t - x_c)) +
        (1 / 2 : ℝ) * (d ⬝ᵥ (H_c *ᵥ d))
    rw [hx_split, add_dotProduct, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_add]
    have hcross : d ⬝ᵥ (H_c *ᵥ (x_t - x_c)) = (x_t - x_c) ⬝ᵥ (H_c *ᵥ d) := by
      calc d ⬝ᵥ (H_c *ᵥ (x_t - x_c))
          = (d ᵥ* H_c) ⬝ᵥ (x_t - x_c) := Matrix.dotProduct_mulVec d H_c (x_t - x_c)
        _ = (H_cᵀ *ᵥ d) ⬝ᵥ (x_t - x_c) := by rw [Matrix.mulVec_transpose]
        _ = (H_c *ᵥ d) ⬝ᵥ (x_t - x_c) := by rw [hsymm]
        _ = (x_t - x_c) ⬝ᵥ (H_c *ᵥ d) := dotProduct_comm _ _
    rw [hcross]
    ring
  rw [hquad_expand, hstat, dotProduct_zero, add_zero]
  have hpos := hpd.dotProduct_mulVec_pos hd_ne
  simp only [star_trivial] at hpos
  linarith

/-- Actual reduction `ared = ψ(x_c) - ψ(x_t)` (`numerics.tex:146`). -/
noncomputable def lmActualReduction [DecidableEq V] (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ lam_c : ℝ) (s : V) (x_c : V → ℝ) : ℝ :=
  nprMeritFn N orient β p ζ s x_c -
    nprMeritFn N orient β p ζ s (lmTrialStep N orient β p ζ lam_c s x_c)

/-- Predicted reduction `pred = θ_c(x_c) - θ_c(x_t)` (`numerics.tex:150`). -/
noncomputable def lmPredictedReduction [DecidableEq V] (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ lam_c : ℝ) (s : V) (x_c : V → ℝ) : ℝ :=
  lmQuadraticModel N orient β p ζ lam_c s x_c x_c -
    lmQuadraticModel N orient β p ζ lam_c s x_c (lmTrialStep N orient β p ζ lam_c s x_c)

/-- Gain ratio `ϱ = ared / pred` (`numerics.tex:156`). -/
noncomputable def lmGainRatio [DecidableEq V] (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ lam_c : ℝ) (s : V) (x_c : V → ℝ) : ℝ :=
  lmActualReduction N orient β p ζ lam_c s x_c /
    lmPredictedReduction N orient β p ζ lam_c s x_c

/-- **Predicted reduction identity (`numerics.tex:150-152`)**: for `λ_c > 0`,
`pred = -(1/2) (x_t - x_c)ᵀ ∇ψ(x_c) ≥ 0`. -/
theorem lmPredictedReduction_eq [DecidableEq V] (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (orient : N.supportGraph.edgeSet → V × V)
    (β p ζ : ℝ) {lam_c : ℝ} (hlam : 0 < lam_c) (s : V) (x_c : V → ℝ) :
    let g_c := nprResidual N orient β p ζ s x_c
    let J_c := nprJacobian N orient β p ζ x_c
    let x_t := lmTrialStep N orient β p ζ lam_c s x_c
    lmPredictedReduction N orient β p ζ lam_c s x_c =
      -(1 / 2 : ℝ) * ((x_t - x_c) ⬝ᵥ (J_cᵀ *ᵥ g_c)) ∧
    0 ≤ lmPredictedReduction N orient β p ζ lam_c s x_c := by
  intro g_c J_c x_t
  obtain ⟨hstat, _⟩ := lmTrialStep_stationary_and_min N orient β p ζ hlam s x_c
  let H_c := lmHessian J_c lam_c
  have hHx : H_c *ᵥ (x_t - x_c) = -(J_cᵀ *ᵥ g_c) := eq_neg_of_add_eq_zero_right hstat
  have hpred : lmPredictedReduction N orient β p ζ lam_c s x_c =
      -(1 / 2 : ℝ) * ((x_t - x_c) ⬝ᵥ (J_cᵀ *ᵥ g_c)) := by
    dsimp only [lmPredictedReduction, lmQuadraticModel]
    simp only [sub_self, zero_dotProduct, Matrix.mulVec_zero, mul_zero, add_zero]
    rw [hHx, dotProduct_neg]
    ring
  refine ⟨hpred, ?_⟩
  rw [hpred]
  have hpd := posDef_lmHessian J_c hlam
  by_cases h0 : x_t - x_c = 0
  · simp [h0]
  · have hpos := hpd.dotProduct_mulVec_pos h0
    rw [hHx, dotProduct_neg] at hpos
    simp only [star_trivial] at hpos
    linarith

end LevenbergMarquardtStep

/-! ### 4. Full-Rank Reduced Jacobian Variant (`numerics.tex:165-176`) -/

section ReducedJacobian

variable {V : Type*}

/-- Reduced `n × (n - 1)` Jacobian matrix `J̃` obtained by deleting the column corresponding to a
fixed vertex `v_fix` (`numerics.tex:166-173`). -/
def reducedJacobian (J : Matrix V V ℝ) (v_fix : V) : Matrix V {v : V // v ≠ v_fix} ℝ :=
  Matrix.of fun i j ↦ J i j.1

/-- **Full column rank of `J̃` (`numerics.tex:166-173`)**: on a simple connected weighted graph with
`E ≠ ∅`, `p > 1`, `ζ > 0`, and `β > 0`, deleting any single column `v_fix` produces a matrix
`J̃(x)` of full column rank `n - 1`. -/
theorem rank_reducedJacobian_eq [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (hconn : N.Connected)
    (hedge : N.supportGraph.edgeSet.Nonempty)
    {orient : N.supportGraph.edgeSet → V × V} (horient : IsEdgeOrientation N.supportGraph orient)
    {β p ζ : ℝ} (hβ : 0 < β) (hp1 : 1 < p) (hζ : 0 < ζ)
    (x : V → ℝ) (v_fix : V) :
    (reducedJacobian (nprJacobian N orient β p ζ x) v_fix).rank =
      Fintype.card {v : V // v ≠ v_fix} := by
  have hdeg : ∀ v : V, 0 < weightedDegree N v := weightedDegree_pos_of_connected N hconn hedge
  refine (Matrix.rank_eq_card_iff_mulVec_injective _).mpr fun u₁ u₂ heq ↦ ?_
  suffices hzero : ∀ u : {v : V // v ≠ v_fix} → ℝ,
      reducedJacobian (nprJacobian N orient β p ζ x) v_fix *ᵥ u = 0 → u = 0 by
    exact sub_eq_zero.mp (hzero (u₁ - u₂) (by rw [Matrix.mulVec_sub, heq, sub_self]))
  intro u hu
  let u_ext : V → ℝ := fun v ↦ if hv : v = v_fix then 0 else u ⟨v, hv⟩
  have hJu : nprJacobian N orient β p ζ x *ᵥ u_ext = 0 := by
    ext i
    have hi := congrFun hu i
    simp only [Matrix.mulVec, dotProduct, reducedJacobian, Matrix.of_apply, Pi.zero_apply] at hi ⊢
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v_fix)]
    simp only [u_ext, ↓reduceDIte, mul_zero, zero_add]
    rw [← hi]
    refine Finset.sum_bij (fun (v : V) hv ↦ ⟨v, (Finset.mem_erase.mp hv).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      (fun v hv ↦ ?_)
    simp [(Finset.mem_erase.mp hv).1]
  have hker := ker_nprJacobian_eq_ker_orientedIncMatrix N hdeg orient hβ hp1 hζ x
  have hBu : orientedIncMatrix N.supportGraph orient *ᵥ u_ext = 0 := by
    have hmem : u_ext ∈ LinearMap.ker (nprJacobian N orient β p ζ x).mulVecLin := hJu
    rw [hker] at hmem
    exact hmem
  obtain ⟨c, hc⟩ :=
    (orientedIncMatrix_mulVec_eq_zero_iff_const (N.connected_iff.mp hconn) horient u_ext).mp hBu
  have hc0 : c = 0 := by
    have h1 := congrFun hc v_fix
    simpa [u_ext] using h1.symm
  ext j
  have hj := congrFun hc j.1
  simpa [u_ext, j.2, hc0] using hj

/-- Positive definiteness of the reduced Levenberg–Marquardt Hessian `H̃_c = J̃ᵀ J̃ + λ_c I` for
all `λ_c ≥ 0` (`numerics.tex:170`). -/
theorem posDef_reducedLmHessian [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (hconn : N.Connected)
    (hedge : N.supportGraph.edgeSet.Nonempty)
    {orient : N.supportGraph.edgeSet → V × V} (horient : IsEdgeOrientation N.supportGraph orient)
    {β p ζ lam_c : ℝ} (hβ : 0 < β) (hp1 : 1 < p) (hζ : 0 < ζ)
    (hlam : 0 ≤ lam_c) (x : V → ℝ) (v_fix : V) :
    (lmHessian (reducedJacobian (nprJacobian N orient β p ζ x) v_fix) lam_c).PosDef := by
  let J_red := reducedJacobian (nprJacobian N orient β p ζ x) v_fix
  have hrank := rank_reducedJacobian_eq N hconn hedge horient hβ hp1 hζ x v_fix
  have hinj : Function.Injective J_red.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective J_red).mp hrank
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun y hy ↦ ?_
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isSymm_lmHessian J_red lam_c).eq
  · simp only [star_trivial]
    rw [lmHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hJy_ne : J_red *ᵥ y ≠ 0 := fun h0 ↦ hy (hinj (h0.trans (Matrix.mulVec_zero _).symm))
    have hJJ : 0 < (J_red *ᵥ y) ⬝ᵥ (J_red *ᵥ y) := by
      obtain ⟨i₀, hi₀⟩ : ∃ i : V, (J_red *ᵥ y) i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hJy_ne (funext hall)
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg ((J_red *ᵥ y) i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hyy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (y j)
    have hlam_nn : 0 ≤ lam_c * (y ⬝ᵥ y) := mul_nonneg hlam hyy
    linarith

end ReducedJacobian

/-! ### 5. Balanced F-Score and Experimental Graph Weights (`exp.tex:22-27, 111, 237`) -/

section ExperimentalMetrics

variable {V : Type*}

/-- True positives `TP = |C_pred ∩ C_true|` (`exp.tex:25`). -/
def truePositives [DecidableEq V] (C_true C_pred : Finset V) : ℕ := (C_pred ∩ C_true).card

/-- False positives `FP = |C_pred \ C_true|` (`exp.tex:26`). -/
def falsePositives [DecidableEq V] (C_true C_pred : Finset V) : ℕ := (C_pred \ C_true).card

/-- False negatives `FN = |C_true \ C_pred|` (`exp.tex:26`). -/
def falseNegatives [DecidableEq V] (C_true C_pred : Finset V) : ℕ := (C_true \ C_pred).card

/-- Precision `TP / (TP + FP)` (`exp.tex:25`). -/
noncomputable def clusterPrecision [DecidableEq V] (C_true C_pred : Finset V) : ℝ :=
  (truePositives C_true C_pred : ℝ) /
    ((truePositives C_true C_pred : ℝ) + (falsePositives C_true C_pred : ℝ))

/-- Recall `TP / (TP + FN)` (`exp.tex:25`). -/
noncomputable def clusterRecall [DecidableEq V] (C_true C_pred : Finset V) : ℝ :=
  (truePositives C_true C_pred : ℝ) /
    ((truePositives C_true C_pred : ℝ) + (falseNegatives C_true C_pred : ℝ))

/-- Balanced `Fscore = 2 * precision * recall / (precision + recall)`. -/
noncomputable def clusterFScore [DecidableEq V] (C_true C_pred : Finset V) : ℝ :=
  2 * (clusterPrecision C_true C_pred * clusterRecall C_true C_pred) /
    (clusterPrecision C_true C_pred + clusterRecall C_true C_pred)

/-- Closed-form ratio `Fscore = 2 TP / (2 TP + FP + FN)` when `TP > 0`. -/
theorem clusterFScore_eq_two_tp_div [DecidableEq V] {C_true C_pred : Finset V}
    (htp : 0 < truePositives C_true C_pred) :
    clusterFScore C_true C_pred =
      (2 * (truePositives C_true C_pred : ℝ)) /
        (2 * (truePositives C_true C_pred : ℝ) + (falsePositives C_true C_pred : ℝ) +
          (falseNegatives C_true C_pred : ℝ)) := by
  have htp_pos : (0 : ℝ) < truePositives C_true C_pred := Nat.cast_pos.mpr htp
  have hfp_nn : (0 : ℝ) ≤ falsePositives C_true C_pred := Nat.cast_nonneg _
  have hfn_nn : (0 : ℝ) ≤ falseNegatives C_true C_pred := Nat.cast_nonneg _
  dsimp only [clusterFScore, clusterPrecision, clusterRecall]
  field_simp [htp_pos.ne', (show (truePositives C_true C_pred : ℝ) +
    falsePositives C_true C_pred ≠ 0 by linarith),
    (show (truePositives C_true C_pred : ℝ) + falseNegatives C_true C_pred ≠ 0 by linarith),
    (show 2 * (truePositives C_true C_pred : ℝ) + falsePositives C_true C_pred +
      falseNegatives C_true C_pred ≠ 0 by linarith)]
  ring

/-- `0 ≤ Fscore` for all subsets `C_true, C_pred`. -/
theorem clusterFScore_nonneg [DecidableEq V] (C_true C_pred : Finset V) :
    0 ≤ clusterFScore C_true C_pred := by
  dsimp only [clusterFScore, clusterPrecision, clusterRecall]
  positivity

/-- `Fscore ≤ 1` for all subsets `C_true, C_pred` (`exp.tex:22`). -/
theorem clusterFScore_le_one [DecidableEq V] (C_true C_pred : Finset V) :
    clusterFScore C_true C_pred ≤ 1 := by
  by_cases htp : truePositives C_true C_pred = 0
  · simp [clusterFScore, clusterPrecision, htp]
  · rw [clusterFScore_eq_two_tp_div (Nat.pos_of_ne_zero htp)]
    have htp_pos : (0 : ℝ) < truePositives C_true C_pred :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero htp)
    have hfp_nn : (0 : ℝ) ≤ falsePositives C_true C_pred := Nat.cast_nonneg _
    have hfn_nn : (0 : ℝ) ≤ falseNegatives C_true C_pred := Nat.cast_nonneg _
    rw [div_le_one (by linarith)]
    linarith

/-- `Fscore = 1` if and only if `C_pred = C_true` when `C_true` is nonempty (`exp.tex:27`). -/
theorem clusterFScore_eq_one_iff [DecidableEq V] {C_true : Finset V}
    (hne : C_true.Nonempty) (C_pred : Finset V) :
    clusterFScore C_true C_pred = 1 ↔ C_pred = C_true := by
  refine ⟨fun h1 ↦ ?_, fun heq ↦ ?_⟩
  · have htp : 0 < truePositives C_true C_pred := by
      by_contra h0
      simp [clusterFScore, clusterPrecision, Nat.eq_zero_of_not_pos h0] at h1
    rw [clusterFScore_eq_two_tp_div htp] at h1
    have htp_pos : (0 : ℝ) < truePositives C_true C_pred := Nat.cast_pos.mpr htp
    have hfp_nn : (0 : ℝ) ≤ falsePositives C_true C_pred := Nat.cast_nonneg _
    have hfn_nn : (0 : ℝ) ≤ falseNegatives C_true C_pred := Nat.cast_nonneg _
    have heq_num := (div_eq_one_iff_eq (by linarith)).mp h1
    have hfp_cast : (falsePositives C_true C_pred : ℝ) = 0 := by linarith
    have hfn_cast : (falseNegatives C_true C_pred : ℝ) = 0 := by linarith
    have hfp0 : falsePositives C_true C_pred = 0 := Nat.cast_eq_zero.mp hfp_cast
    have hfn0 : falseNegatives C_true C_pred = 0 := Nat.cast_eq_zero.mp hfn_cast
    have hsub1 : C_pred ⊆ C_true :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hfp0)
    have hsub2 : C_true ⊆ C_pred :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hfn0)
    exact Finset.Subset.antisymm hsub1 hsub2
  · rw [heq]
    have htp : 0 < truePositives C_true C_true := by
      simpa [truePositives] using hne.card_pos
    rw [clusterFScore_eq_two_tp_div htp]
    have hfp0 : falsePositives C_true C_true = 0 := by simp [falsePositives]
    have hfn0 : falseNegatives C_true C_true = 0 := by simp [falseNegatives]
    have htp_pos : (0 : ℝ) < truePositives C_true C_true := Nat.cast_pos.mpr htp
    simp [hfp0, hfn0, htp_pos.ne']

/-- Gaussian k-NN graph edge weight `w(u, v) = exp(-4 ‖y(u) - y(v)‖₂² / ν²)` (`exp.tex:111`). -/
noncomputable def gaussianGraphWeight (distSq ν : ℝ) : ℝ :=
  Real.exp (-4 * distSq / ν ^ 2)

/-- Gaussian edge weights are strictly positive (`exp.tex:111`). -/
theorem gaussianGraphWeight_pos (distSq ν : ℝ) : 0 < gaussianGraphWeight distSq ν :=
  Real.exp_pos _

/-- ORBIS Roman transport network edge weight `w(u, v) = exp(-2 χ² / ι²)` (`exp.tex:237`). -/
noncomputable def orbisGraphWeight (χ ι : ℝ) : ℝ :=
  Real.exp (-2 * χ ^ 2 / ι ^ 2)

/-- ORBIS edge weights are strictly positive (`exp.tex:237`). -/
theorem orbisGraphWeight_pos (χ ι : ℝ) : 0 < orbisGraphWeight χ ι :=
  Real.exp_pos _

end ExperimentalMetrics

end Papers.arxiv_2409_01834
