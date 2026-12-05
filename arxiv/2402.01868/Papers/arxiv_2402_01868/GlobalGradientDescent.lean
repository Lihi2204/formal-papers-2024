module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Rathore, Weimu Lei, Zachary
   Frangella, Lu Lu, Madeleine Udell, "Challenges in Training PINNs: A Loss Landscape
   Perspective", arXiv:2402.01868 (v1), https://arxiv.org/abs/2402.01868. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2402_01868.Defs

import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Optimization.NonlinearProgramming.LevenbergMarquardt.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

/-!
# Global Gradient Descent Convergence and PŁ* Descent Principle

Condensed nonlinear least-squares calculus, global linear convergence of gradient descent under
the $\mu$-$\mathrm{P\L}^\star$ condition, the $\mathrm{P\L}^\star$ descent principle on Euclidean
balls, and warm-start entry into the local damped-Newton ellipsoid for `arXiv:2402.01868v1`
(Appendices G.1 and G.2).

## Main declarations and source correspondence

- `sections/appendix_theory.tex` (Appendix G.1): `hasGradientAt_leastSquaresLoss`,
  `norm_gradient_leastSquaresLoss_sq`, `hessianMatrix_leastSquaresLoss_of_eq`, `pinnResMap`,
  `pinnBcMap`, `leastSquaresLoss_stackResidualBc_eq_pinnEmpiricalLoss`,
  `IsNTKPLStarOn.isPLStarOn`, `isNTKPLStarOn_iff_forall_isPLStarOn`.
- `sections/appendix_theory.tex`: `descent_inequality_of_lipschitz_gradient`,
  `norm_hessianMatrix_le`, `gd_convergence_of_smooth_plStar`, `grad_descent_convergence`,
  `exists_minimizer_of_plStar_ball`, `plStar_descent_principle`,
  `gd_close_to_minimizer_of_smooth_plStar`, `gd_close_to_minimizer`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01868

open Filter Finset Matrix Metric Set Topology
open scoped Gradient MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

variable {p : ℕ}

/-! ### 1. Condensed Least-Squares Calculus and Tangent-Kernel PŁ* Bridge -/

/-- Gradient $\nabla L(w) = J_{\mathcal{F}}(w)^T (\mathcal{F}(w) - y)$ of `leastSquaresLoss F y`. -/
theorem hasGradientAt_leastSquaresLoss {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {w : EuclideanSpace ℝ (Fin p)}
    (hF : DifferentiableAt ℝ F w) (y : EuclideanSpace ℝ ι) :
    HasGradientAt (leastSquaresLoss F y)
      (WithLp.toLp 2 ((jacobianMatrix F w)ᵀ *ᵥ (F w - y).ofLp)) w := by
  let _ := Classical.decEq ι; rw [funext (leastSquaresLoss_def F y)]
  exact PaperLib.Optimization.hasGradientAt_half_norm_sq
    (hF.hasFDerivAt.sub_const y) (jacobianMatrix_def F w)

/-- Differentiability of `F` at `w` implies differentiability of `leastSquaresLoss F y` at `w`. -/
theorem differentiableAt_leastSquaresLoss {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {w : EuclideanSpace ℝ (Fin p)}
    (hF : DifferentiableAt ℝ F w) (y : EuclideanSpace ℝ ι) :
    DifferentiableAt ℝ (leastSquaresLoss F y) w :=
  (hasGradientAt_leastSquaresLoss hF y).differentiableAt

/-- Explicit formula for `∇ (leastSquaresLoss F y) w` in `EuclideanSpace ℝ (Fin p)`. -/
theorem gradient_leastSquaresLoss {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {w : EuclideanSpace ℝ (Fin p)}
    (hF : DifferentiableAt ℝ F w) (y : EuclideanSpace ℝ ι) :
    ∇ (leastSquaresLoss F y) w = WithLp.toLp 2 ((jacobianMatrix F w)ᵀ *ᵥ (F w - y).ofLp) :=
  (hasGradientAt_leastSquaresLoss hF y).gradient

/-- Coordinate representation `(∇ (leastSquaresLoss F y) w).ofLp = J_F(w)ᵀ (F(w) - y)`. -/
theorem ofLp_gradient_leastSquaresLoss {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {w : EuclideanSpace ℝ (Fin p)}
    (hF : DifferentiableAt ℝ F w) (y : EuclideanSpace ℝ ι) :
    (∇ (leastSquaresLoss F y) w).ofLp = (jacobianMatrix F w)ᵀ *ᵥ (F w - y).ofLp := by
  rw [gradient_leastSquaresLoss hF y, WithLp.ofLp_toLp]

/-- Identity `‖∇ (leastSquaresLoss F y) w‖ ^ 2 = (F w - y)ᵀ K_F(w) (F w - y)`. -/
theorem norm_gradient_leastSquaresLoss_sq {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {w : EuclideanSpace ℝ (Fin p)}
    (hF : DifferentiableAt ℝ F w) (y : EuclideanSpace ℝ ι) :
    ‖∇ (leastSquaresLoss F y) w‖ ^ 2 = (F w - y).ofLp ⬝ᵥ (ntkMatrix F w *ᵥ (F w - y).ofLp) := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ofLp_gradient_leastSquaresLoss hF y, ntkMatrix_def, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma adjoint_fderiv_eq_toLp_transpose_jacobian {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ (Fin p)) (r : EuclideanSpace ℝ ι) :
    (ContinuousLinearMap.adjoint (fderiv ℝ F w)) r =
      WithLp.toLp 2 ((jacobianMatrix F w)ᵀ *ᵥ r.ofLp) := by
  let _ := Classical.decEq ι
  apply ext_inner_right ℝ; intro u; rw [ContinuousLinearMap.adjoint_inner_left]
  have htoLin : Matrix.toEuclideanLin (jacobianMatrix F w) = (fderiv ℝ F w).toLinearMap := by
    rw [jacobianMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  have hJu : fderiv ℝ F w u = WithLp.toLp 2 (jacobianMatrix F w *ᵥ u.ofLp) :=
    (congrArg (fun T ↦ T u) htoLin).symm.trans (Matrix.toLpLin_apply 2 2 (jacobianMatrix F w) u)
  rw [hJu, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, WithLp.ofLp_toLp, WithLp.ofLp_toLp, dotProduct_comm _ r.ofLp,
    dotProduct_comm _ ((jacobianMatrix F w)ᵀ *ᵥ r.ofLp), Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- At an interpolating point `F w_star = y` where `F` is locally $C^2$, the Hessian matrix of
`leastSquaresLoss F y` equals `gaussNewtonMatrix F w_star`. -/
theorem hessianMatrix_leastSquaresLoss_of_contDiffAt {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w_star : EuclideanSpace ℝ (Fin p)} (hF : ContDiffAt ℝ 2 F w_star) (hy : F w_star = y) :
    hessianMatrix (leastSquaresLoss F y) w_star = gaussNewtonMatrix F w_star := by
  let adjMap := (ContinuousLinearMap.adjoint :
    (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ ι) ≃ₗᵢ⋆[ℝ]
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin p))).toLinearIsometry.toContinuousLinearMap
  have hev_grad : ∇ (leastSquaresLoss F y) =ᶠ[𝓝 w_star]
      fun w ↦ adjMap (fderiv ℝ F w) (F w - y) := by
    filter_upwards [hF.eventually (by simp)] with w hw
    rw [gradient_leastSquaresLoss (hw.differentiableAt (by decide)) y]
    exact (adjoint_fderiv_eq_toLp_transpose_jacobian F w (F w - y)).symm
  have hDF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have hProd : HasFDerivAt (fun w ↦ adjMap (fderiv ℝ F w) (F w - y))
      ((ContinuousLinearMap.adjoint (fderiv ℝ F w_star)).comp (fderiv ℝ F w_star)) w_star := by
    simpa [adjMap, hy, sub_self] using (adjMap.hasFDerivAt.comp w_star hDF.hasFDerivAt).clm_apply
      ((hF.differentiableAt (by decide)).hasFDerivAt.sub_const y)
  have hHessOp : TauCeti.hessianOperator (leastSquaresLoss F y) w_star =
      (ContinuousLinearMap.adjoint (fderiv ℝ F w_star)).comp (fderiv ℝ F w_star) := by
    rw [← TauCeti.fderiv_gradient, (hProd.congr_of_eventuallyEq hev_grad).fderiv]
  let _ := Classical.decEq ι; let bP := (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
  let bI := (EuclideanSpace.basisFun ι ℝ).toBasis
  have hAdjMat : LinearMap.toMatrix bI bP
      (ContinuousLinearMap.adjoint (fderiv ℝ F w_star)).toLinearMap =
      (jacobianMatrix F w_star)ᵀ := by
    ext i j
    have hval := adjoint_fderiv_eq_toLp_transpose_jacobian F w_star (EuclideanSpace.basisFun ι ℝ j)
    have hcol : LinearMap.toMatrix bI bP
        (ContinuousLinearMap.adjoint (fderiv ℝ F w_star)).toLinearMap i j =
        ((ContinuousLinearMap.adjoint (fderiv ℝ F w_star))
          (EuclideanSpace.basisFun ι ℝ j)).ofLp i := by
      simp [bP, bI, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
    rw [hcol, hval, WithLp.ofLp_toLp]
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
  rw [hessianMatrix_def, hHessOp]
  exact (LinearMap.toMatrix_comp bP bI bP _ _).trans
    (by rw [hAdjMat, ← jacobianMatrix_def, gaussNewtonMatrix_def])

/-- Global-$C^2$ Hessian identity `hessianMatrix (leastSquaresLoss F y) w_star =
gaussNewtonMatrix F w_star` when `F w_star = y`. -/
theorem hessianMatrix_leastSquaresLoss_of_eq {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w_star : EuclideanSpace ℝ (Fin p)} (hF : ContDiff ℝ 2 F) (hy : F w_star = y) :
    hessianMatrix (leastSquaresLoss F y) w_star = gaussNewtonMatrix F w_star :=
  hessianMatrix_leastSquaresLoss_of_contDiffAt hF.contDiffAt hy

/-- Scaled PDE residual vector $\mathcal{F}_{\mathrm{res}}(w)_i =
n_{\mathrm{res}}^{-1/2} r_{\mathrm{res}}(i, w)$. -/
def pinnResMap {nres : ℕ} (resTerm : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin nres) :=
  WithLp.toLp 2 fun i ↦ (1 / Real.sqrt (nres : ℝ)) * resTerm i w

/-- Unfolding equation for `pinnResMap`. -/
theorem pinnResMap_def {nres : ℕ} (resTerm : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    pinnResMap resTerm w = WithLp.toLp 2 fun i ↦ (1 / Real.sqrt (nres : ℝ)) * resTerm i w := by rfl

/-- Coordinate evaluation of `pinnResMap`. -/
@[simp] theorem pinnResMap_apply {nres : ℕ} (resTerm : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) (i : Fin nres) :
    (pinnResMap resTerm w).ofLp i = (1 / Real.sqrt (nres : ℝ)) * resTerm i w := by rfl

/-- Scaled boundary residual vector $\mathcal{F}_{\mathrm{bc}}(w)_j =
n_{\mathrm{bc}}^{-1/2} r_{\mathrm{bc}}(j, w)$. -/
def pinnBcMap {nbc : ℕ} (bcTerm : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin nbc) :=
  WithLp.toLp 2 fun j ↦ (1 / Real.sqrt (nbc : ℝ)) * bcTerm j w

/-- Unfolding equation for `pinnBcMap`. -/
theorem pinnBcMap_def {nbc : ℕ} (bcTerm : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    pinnBcMap bcTerm w = WithLp.toLp 2 fun j ↦ (1 / Real.sqrt (nbc : ℝ)) * bcTerm j w := by rfl

/-- Coordinate evaluation of `pinnBcMap`. -/
@[simp] theorem pinnBcMap_apply {nbc : ℕ} (bcTerm : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) (j : Fin nbc) :
    (pinnBcMap bcTerm w).ofLp j = (1 / Real.sqrt (nbc : ℝ)) * bcTerm j w := by rfl

/-- Condensed-form identity rewriting `pinnEmpiricalLoss` via `leastSquaresLoss` and
`stackResidualBc`. -/
theorem leastSquaresLoss_stackResidualBc_eq_pinnEmpiricalLoss {nres nbc : ℕ}
    (hnres : 0 < nres) (hnbc : 0 < nbc) (resTerm : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ)
    (bcTerm : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    leastSquaresLoss (stackResidualBc (pinnResMap resTerm) (pinnBcMap bcTerm)) 0 w =
      pinnEmpiricalLoss resTerm bcTerm w := by
  have hnres_pos : (0 : ℝ) < (nres : ℝ) := Nat.cast_pos.mpr hnres
  have hnbc_pos : (0 : ℝ) < (nbc : ℝ) := Nat.cast_pos.mpr hnbc
  rw [leastSquaresLoss_def, sub_zero, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp only [stackResidualBc_inl, stackResidualBc_inr, pinnResMap_apply, pinnBcMap_apply,
    Real.norm_eq_abs, sq_abs, mul_pow, div_pow, one_pow, Real.sq_sqrt hnres_pos.le,
    Real.sq_sqrt hnbc_pos.le, ← Finset.mul_sum]
  rw [pinnEmpiricalLoss_def]; field_simp [hnres_pos.ne', hnbc_pos.ne']

/-- `IsNTKPLStarOn F μ S` implies `IsPLStarOn (leastSquaresLoss F y) μ S` for every target `y`. -/
theorem IsNTKPLStarOn.isPLStarOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {μ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin p))} (hNTK : IsNTKPLStarOn F μ S)
    (hF : ∀ w ∈ S, DifferentiableAt ℝ F w) (y : EuclideanSpace ℝ ι) :
    IsPLStarOn (leastSquaresLoss F y) μ S := by
  obtain ⟨hμ, hNTK_psd⟩ := isNTKPLStarOn_iff.mp hNTK
  rw [isPLStarOn_iff]; refine ⟨hμ, fun w hw ↦ ?_⟩
  have hpsd := (hNTK_psd w hw).dotProduct_mulVec_nonneg (F w - y).ofLp
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg] at hpsd
  have hnorm : (F w - y).ofLp ⬝ᵥ (F w - y).ofLp = 2 * leastSquaresLoss F y w := by
    rw [leastSquaresLoss_def, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]; ring
  rw [hnorm] at hpsd; rw [le_div_iff₀ (by linarith : 0 < 2 * μ)]
  linarith [norm_gradient_leastSquaresLoss_sq (hF w hw) y]

/-- `IsNTKPLStarOn F μ S` holds iff `0 < μ` and `IsPLStarOn (leastSquaresLoss F y) μ S` holds for
all `y`. -/
theorem isNTKPLStarOn_iff_forall_isPLStarOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {μ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin p))} (hF : ∀ w ∈ S, DifferentiableAt ℝ F w) :
    IsNTKPLStarOn F μ S ↔
      0 < μ ∧ ∀ y : EuclideanSpace ℝ ι, IsPLStarOn (leastSquaresLoss F y) μ S := by
  refine ⟨fun hNTK ↦ ⟨(isNTKPLStarOn_iff.mp hNTK).1, fun y ↦ hNTK.isPLStarOn hF y⟩, ?_⟩
  rintro ⟨hμ, hPL⟩; rw [isNTKPLStarOn_iff]
  refine ⟨hμ, fun w hw ↦ Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun r ↦ ?_⟩⟩
  · exact Matrix.IsHermitian.sub (ntkMatrix_isHermitian F w)
      (by ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm])
  · let y : EuclideanSpace ℝ ι := F w - WithLp.toLp 2 r
    have hsub : F w - y = WithLp.toLp 2 r := sub_sub_cancel _ _
    have hineq := (le_div_iff₀ (by linarith : 0 < 2 * μ)).mp ((isPLStarOn_iff.mp (hPL y)).2 w hw)
    have hloss : leastSquaresLoss F y w = (1 / 2 : ℝ) * (r ⬝ᵥ r) := by
      rw [leastSquaresLoss_def, hsub, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp,
        star_trivial]
    have hgrad := norm_gradient_leastSquaresLoss_sq (hF w hw) y
    rw [hsub, WithLp.ofLp_toLp] at hgrad; rw [hloss, hgrad] at hineq
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg]; linarith

/-! ### 2. Smoothness Inequalities and Hessian Operator-Norm Bound -/

private lemma hasFDerivAt_innerSL_gradient {L : EuclideanSpace ℝ (Fin p) → ℝ}
    {w : EuclideanSpace ℝ (Fin p)} (hw : DifferentiableAt ℝ L w) :
    HasFDerivAt L (innerSL ℝ (∇ L w)) w := by
  have hdual : innerSL ℝ (∇ L w) = InnerProductSpace.toDual ℝ _ (∇ L w) := by ext; rfl
  rw [hdual]; exact hw.hasGradientAt.hasFDerivAt

private lemma hasLipschitzGrad_of_lipschitz_gradient {L : EuclideanSpace ℝ (Fin p) → ℝ}
    {βL : ℝ} (hβL : 0 ≤ βL) (hdiff : ∀ w, DifferentiableAt ℝ L w)
    (hlip : ∀ w w', ‖∇ L w - ∇ L w'‖ ≤ βL * ‖w - w'‖) :
    TauCeti.HasLipschitzGrad βL L (∇ L) :=
  ⟨hβL, fun w ↦ hasFDerivAt_innerSL_gradient (hdiff w), hlip⟩

/-- Smoothness upper bound $L(w') \le L(w) + \langle\nabla L(w), w' - w\rangle +
\frac{\beta_L}{2}\|w' - w\|^2$. -/
theorem descent_inequality_of_lipschitz_gradient {L : EuclideanSpace ℝ (Fin p) → ℝ} {βL : ℝ}
    (hβL : 0 ≤ βL) (hdiff : ∀ w, DifferentiableAt ℝ L w)
    (hlip : ∀ w w', ‖∇ L w - ∇ L w'‖ ≤ βL * ‖w - w'‖) (w w' : EuclideanSpace ℝ (Fin p)) :
    L w' ≤ L w + ⟪∇ L w, w' - w⟫ + (βL / 2) * ‖w' - w‖ ^ 2 :=
  (hasLipschitzGrad_of_lipschitz_gradient hβL hdiff hlip).apply_le_add_inner_add_div_norm_sq w w'

/-- One-step gradient-descent decrease $L(w - \beta_L^{-1}\nabla L(w)) \le L(w) -
\|\nabla L(w)\|^2 / (2\beta_L)$. -/
theorem loss_gdStep_le {L : EuclideanSpace ℝ (Fin p) → ℝ} {βL : ℝ}
    (hβL : 0 < βL) (hdiff : ∀ w, DifferentiableAt ℝ L w)
    (hlip : ∀ w w', ‖∇ L w - ∇ L w'‖ ≤ βL * ‖w - w'‖) (w : EuclideanSpace ℝ (Fin p)) :
    L (gdStep L (1 / βL) w) ≤ L w - ‖∇ L w‖ ^ 2 / (2 * βL) := by
  have hdesc := descent_inequality_of_lipschitz_gradient hβL.le hdiff hlip w (gdStep L (1 / βL) w)
  have hstep : gdStep L (1 / βL) w - w = -(1 / βL) • ∇ L w := by
    rw [gdStep_def, sub_sub_cancel_left, neg_smul]
  rw [hstep, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (one_div_pos.mpr hβL), mul_pow] at hdesc
  have hident : -(1 / βL) * ‖∇ L w‖ ^ 2 + βL / 2 * ((1 / βL) ^ 2 * ‖∇ L w‖ ^ 2) =
      -(‖∇ L w‖ ^ 2 / (2 * βL)) := by field_simp [hβL.ne']; ring
  linarith

/-- Self-bounding gradient inequality $\|\nabla L(w)\|^2 \le 2 \beta_L L(w)$ for $L \ge 0$. -/
theorem norm_gradient_sq_le_two_mul_smooth {L : EuclideanSpace ℝ (Fin p) → ℝ} {βL : ℝ}
    (hL_nonneg : ∀ x, 0 ≤ L x) (hβL : 0 < βL) (hdiff : ∀ x, DifferentiableAt ℝ L x)
    (hlip : ∀ x y, ‖∇ L x - ∇ L y‖ ≤ βL * ‖x - y‖) (w : EuclideanSpace ℝ (Fin p)) :
    ‖∇ L w‖ ^ 2 ≤ 2 * βL * L w := by
  have hle : ‖∇ L w‖ ^ 2 / (2 * βL) ≤ L w := by
    linarith [loss_gdStep_le hβL hdiff hlip w, hL_nonneg (gdStep L (1 / βL) w)]
  linarith [(div_le_iff₀ (by linarith : 0 < 2 * βL)).mp hle]

/-- If $L \ge 0$ is $\beta_L$-smooth, `IsPLStarOn L μ S`, and $L > 0$ somewhere on `S`, then
$\mu \le \beta_L$. -/
theorem pl_le_smooth_of_pos {L : EuclideanSpace ℝ (Fin p) → ℝ} {βL μ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin p))} (hL_nonneg : ∀ x, 0 ≤ L x) (hβL : 0 < βL)
    (hdiff : ∀ x, DifferentiableAt ℝ L x) (hlip : ∀ x y, ‖∇ L x - ∇ L y‖ ≤ βL * ‖x - y‖)
    (hPL : IsPLStarOn L μ S) (hpos : ∃ w ∈ S, 0 < L w) : μ ≤ βL := by
  rcases hpos with ⟨w, hwS, hw_pos⟩; obtain ⟨hμ, hPL_le⟩ := isPLStarOn_iff.mp hPL
  have hlow := (le_div_iff₀ (by linarith : 0 < 2 * μ)).mp (hPL_le w hwS)
  nlinarith [norm_gradient_sq_le_two_mul_smooth hL_nonneg hβL hdiff hlip w]

/-- `Matrix.toEuclideanCLM (hessianMatrix L w)` coincides with `TauCeti.hessianOperator L w`. -/
theorem toEuclideanCLM_hessianMatrix (L : EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix L w) = TauCeti.hessianOperator L w := by
  ext u i
  have h1 := congrArg (fun f ↦ f i)
    (Matrix.ofLp_toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (hessianMatrix L w) u)
  have h2 : Matrix.toEuclideanLin (hessianMatrix L w) =
      (TauCeti.hessianOperator L w).toLinearMap := by
    rw [hessianMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  exact h1.trans (congrArg (fun x : EuclideanSpace ℝ (Fin p) ↦ x.ofLp i)
    ((Matrix.toLpLin_apply 2 2 (hessianMatrix L w) u).symm.trans (congrArg (fun T ↦ T u) h2)))

/-- Spectral norm equality `‖hessianMatrix L w‖ = ‖TauCeti.hessianOperator L w‖`. -/
theorem norm_hessianMatrix_eq (L : EuclideanSpace ℝ (Fin p) → ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    ‖hessianMatrix L w‖ = ‖TauCeti.hessianOperator L w‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (hessianMatrix L w), toEuclideanCLM_hessianMatrix]

/-- Global $\beta_L$-Lipschitz gradient implies the Hessian spectral-norm bound $\|H_L(w)\| \le
\beta_L$. -/
theorem norm_hessianMatrix_le {L : EuclideanSpace ℝ (Fin p) → ℝ} {βL : ℝ}
    (hβL : 0 ≤ βL) (hlip : ∀ x y, ‖∇ L x - ∇ L y‖ ≤ βL * ‖x - y‖)
    (w : EuclideanSpace ℝ (Fin p)) : ‖hessianMatrix L w‖ ≤ βL := by
  have hlip' : LipschitzWith (Real.toNNReal βL) (∇ L) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal βL hβL] using hlip x y
  rw [norm_hessianMatrix_eq, ← TauCeti.fderiv_gradient]
  exact (norm_fderiv_le_of_lipschitz (𝕜 := ℝ) hlip').trans_eq (Real.coe_toNNReal βL hβL)

/-- Cauchy-Schwarz quadratic-form bound $v^T P v \le \|P\| \|v\|_2^2$. -/
theorem weightedNormSq_le_opNorm_mul_norm_sq
    (P : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    weightedNormSq P v ≤ ‖P‖ * ‖v‖ ^ 2 := by
  rw [weightedNormSq_def, ← Matrix.inner_toEuclideanCLM P v v]
  calc ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) P v⟫
      ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
    _ = ‖P‖ * ‖v‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

/-- Damped-Hessian bound $\|v\|_{H_L(w) + \gamma I}^2 \le (\beta_L + \gamma)\|v\|^2$. -/
theorem weightedNormSq_dampedHessian_le {L : EuclideanSpace ℝ (Fin p) → ℝ} {βL : ℝ}
    (hβL : 0 ≤ βL) (hlip : ∀ x y, ‖∇ L x - ∇ L y‖ ≤ βL * ‖x - y‖)
    (γ : ℝ) (w v : EuclideanSpace ℝ (Fin p)) :
    weightedNormSq (dampedHessian L γ w) v ≤ (βL + γ) * ‖v‖ ^ 2 := by
  have hsplit : weightedNormSq (dampedHessian L γ w) v =
      weightedNormSq (hessianMatrix L w) v + γ * ‖v‖ ^ 2 := by
    rw [weightedNormSq_def, dampedHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ← weightedNormSq_def,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  linarith [(weightedNormSq_le_opNorm_mul_norm_sq _ v).trans
    (mul_le_mul_of_nonneg_right (norm_hessianMatrix_le hβL hlip w) (sq_nonneg _))]

/-! ### 3. Global Linear Convergence of Gradient Descent -/

private lemma gdIter_eq_init_of_loss_zero {L : EuclideanSpace ℝ (Fin p) → ℝ} {βL : ℝ}
    (hL_nonneg : ∀ x, 0 ≤ L x) (hβL : 0 < βL) (hdiff : ∀ x, DifferentiableAt ℝ L x)
    (hlip : ∀ x y, ‖∇ L x - ∇ L y‖ ≤ βL * ‖x - y‖)
    {w₀ : EuclideanSpace ℝ (Fin p)} (hL0 : L w₀ = 0) :
    ∀ k : ℕ, gdIter L (1 / βL) w₀ k = w₀
  | 0 => gdIter_zero L (1 / βL) w₀
  | k + 1 => by
    have ih := gdIter_eq_init_of_loss_zero hL_nonneg hβL hdiff hlip hL0 k
    have hgsq := hL0 ▸ norm_gradient_sq_le_two_mul_smooth hL_nonneg hβL hdiff hlip w₀
    have hgrad0 : ∇ L w₀ = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (∇ L w₀)])
    rw [gdIter_succ, ih, gdStep_def, hgrad0, smul_zero, sub_zero]

/-- Global linear convergence of gradient descent on a nonnegative $\beta_L$-smooth objective
satisfying `IsPLStarOn L μ (closedBall w₀ (2 * R))` with `R = gdRadius βL μ (L w₀)`. -/
theorem gd_convergence_of_smooth_plStar {L : EuclideanSpace ℝ (Fin p) → ℝ} {βL μ : ℝ}
    {w₀ : EuclideanSpace ℝ (Fin p)} (hL_nonneg : ∀ w, 0 ≤ L w) (hβL : 0 < βL)
    (hdiff : ∀ w, DifferentiableAt ℝ L w) (hlip : ∀ w w', ‖∇ L w - ∇ L w'‖ ≤ βL * ‖w - w'‖)
    (hPL : IsPLStarOn L μ (Metric.closedBall w₀ (2 * gdRadius βL μ (L w₀)))) :
    (∃ w_star ∈ Metric.closedBall w₀ (gdRadius βL μ (L w₀)) ∩ minimizerSet L, L w_star = 0) ∧
      (∀ k : ℕ, gdIter L (1 / βL) w₀ k ∈ Metric.closedBall w₀ (gdRadius βL μ (L w₀)) ∧
        (0 < L w₀ → gdIter L (1 / βL) w₀ k ∈ Metric.ball w₀ (gdRadius βL μ (L w₀))) ∧
        L (gdIter L (1 / βL) w₀ k) ≤ (1 - μ / βL) ^ k * L w₀) := by
  set R := gdRadius βL μ (L w₀) with hR_def; obtain ⟨hμ, hPL_le⟩ := isPLStarOn_iff.mp hPL
  rcases (hL_nonneg w₀).eq_or_lt with hL0 | hL0_pos
  · have hR0 : R = 0 := by simp [hR_def, gdRadius_def, ← hL0]
    have hiter := gdIter_eq_init_of_loss_zero hL_nonneg hβL hdiff hlip hL0.symm
    refine ⟨⟨w₀, ⟨by simp [hR0], mem_minimizerSet_iff.mpr fun w ↦ hL0 ▸ hL_nonneg w⟩, hL0.symm⟩,
      fun k ↦ ?_⟩
    rw [hiter k]; exact ⟨by simp [hR0], fun h ↦ absurd hL0 h.ne, by simp [← hL0]⟩
  · have hR_pos : 0 < R := hR_def ▸ gdRadius_def βL μ (L w₀) ▸
      div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by positivity))) hμ
    have hμβ : μ ≤ βL := pl_le_smooth_of_pos hL_nonneg hβL hdiff hlip hPL
      ⟨w₀, Metric.mem_closedBall_self (by linarith), hL0_pos⟩
    have h1u_nonneg : 0 ≤ 1 - μ / βL := sub_nonneg.mpr ((div_le_one hβL).mpr hμβ)
    let q : ℝ := Real.sqrt (1 - μ / βL)
    have hq_lt_one : q < 1 :=
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt h1u_nonneg (by linarith [div_pos hμ hβL])
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
    have hq_sq : q ^ 2 = 1 - μ / βL := Real.sq_sqrt h1u_nonneg
    have hu_lt_two : μ / βL < 2 * (1 - q) := by
      have hprod : (1 - q) * (1 + q) = μ / βL := by linear_combination -hq_sq
      nlinarith
    have hgeom_bound : ∀ m : ℕ, ∑ j ∈ Finset.range m, q ^ j ≤ 1 / (1 - q) := fun m ↦ by
      rw [le_div_iff₀ h1q_pos]
      linarith [geom_sum_mul_neg q m, pow_nonneg (show 0 ≤ q from Real.sqrt_nonneg _) m]
    let seq : ℕ → EuclideanSpace ℝ (Fin p) := gdIter L (1 / βL) w₀
    have hstep_dist : ∀ j : ℕ, L (seq j) ≤ (1 - μ / βL) ^ j * L w₀ →
        dist (seq j) (seq (j + 1)) ≤ (Real.sqrt (2 * βL * L w₀) / βL) * q ^ j := fun j hj_loss ↦ by
      have hd : dist (seq j) (seq (j + 1)) = (1 / βL) * ‖∇ L (seq j)‖ := by
        rw [show seq (j + 1) = gdStep L (1 / βL) (seq j) from gdIter_succ L (1 / βL) w₀ j,
          gdStep_def, dist_eq_norm, sub_sub_self, norm_smul, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr hβL)]
      have hbound : ‖∇ L (seq j)‖ ^ 2 ≤ (Real.sqrt (2 * βL * L w₀) * q ^ j) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm j 2, pow_mul, hq_sq]
        linarith [norm_gradient_sq_le_two_mul_smooth hL_nonneg hβL hdiff hlip (seq j),
          mul_le_mul_of_nonneg_left hj_loss (by positivity : 0 ≤ 2 * βL)]
      have hsqrt := Real.sqrt_le_sqrt hbound
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
      rw [hd]; exact (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans_eq (by ring)
    have hind : ∀ k : ℕ, ∀ j ≤ k,
        seq j ∈ Metric.ball w₀ R ∧ L (seq j) ≤ (1 - μ / βL) ^ j * L w₀ := by
      intro k; induction k with
      | zero =>
        intro j hj; obtain rfl := Nat.le_zero.mp hj
        exact ⟨(gdIter_zero L (1 / βL) w₀).symm ▸ Metric.mem_ball_self hR_pos, by simp [seq]⟩
      | succ k ih =>
        intro j hj; rcases Nat.of_le_succ hj with hjk | rfl
        · exact ih j hjk
        · obtain ⟨hk_ball, hk_loss⟩ := ih k le_rfl
          have hk_2R : seq k ∈ Metric.closedBall w₀ (2 * R) :=
            Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hk_ball).le.trans (by linarith))
          have hgrad_low := (le_div_iff₀ (by linarith : 0 < 2 * μ)).mp (hPL_le (seq k) hk_2R)
          have hloss_succ : L (seq (k + 1)) ≤ (1 - μ / βL) ^ (k + 1) * L w₀ := by
            have hdiv := div_le_div_of_nonneg_right hgrad_low (by positivity : 0 ≤ 2 * βL)
            have hident : L (seq k) - (L (seq k) * (2 * μ)) / (2 * βL) =
                (1 - μ / βL) * L (seq k) := by field_simp [hβL.ne']
            have h1 : L (seq (k + 1)) ≤ (1 - μ / βL) * L (seq k) := by
              simpa only [seq, gdIter_succ] using
                (loss_gdStep_le hβL hdiff hlip (seq k)).trans (by linarith)
            exact (h1.trans (mul_le_mul_of_nonneg_left hk_loss h1u_nonneg)).trans_eq
              (by rw [pow_succ']; ring)
          have hball_succ : seq (k + 1) ∈ Metric.ball w₀ R := by
            rw [Metric.mem_ball, dist_comm, ← gdIter_zero L (1 / βL) w₀]
            have hsum_le : ∑ i ∈ Finset.range (k + 1), dist (seq i) (seq (i + 1)) ≤
                (Real.sqrt (2 * βL * L w₀) / βL) * ∑ i ∈ Finset.range (k + 1), q ^ i := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦
                hstep_dist i (ih i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2
            have hc_pos : 0 < Real.sqrt (2 * βL * L w₀) / βL :=
              div_pos (Real.sqrt_pos.mpr (by positivity)) hβL
            have hfrac_lt : 1 / (1 - q) < 2 * βL / μ := by
              rw [div_lt_div_iff₀ h1q_pos hμ]; linarith [(div_lt_iff₀ hβL).mp hu_lt_two]
            refine (((dist_le_range_sum_dist seq (k + 1)).trans hsum_le).trans
              (mul_le_mul_of_nonneg_left (hgeom_bound (k + 1)) hc_pos.le)).trans_lt ?_
            exact (mul_lt_mul_of_pos_left hfrac_lt hc_pos).trans_eq
              (by rw [hR_def, gdRadius_def]; field_simp [hβL.ne', hμ.ne'])
          exact ⟨hball_succ, hloss_succ⟩
    have hall : ∀ k : ℕ, seq k ∈ Metric.closedBall w₀ R ∧
        (0 < L w₀ → seq k ∈ Metric.ball w₀ R) ∧ L (seq k) ≤ (1 - μ / βL) ^ k * L w₀ := fun k ↦
      ⟨Metric.ball_subset_closedBall (hind k k le_rfl).1, fun _ ↦ (hind k k le_rfl).1,
        (hind k k le_rfl).2⟩
    obtain ⟨w_star, hw_lim⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric q (Real.sqrt (2 * βL * L w₀) / βL) hq_lt_one
        fun k ↦ hstep_dist k (hall k).2.2)
    have hw_in_ball : w_star ∈ Metric.closedBall w₀ R :=
      Metric.isClosed_closedBall.mem_of_tendsto hw_lim (Eventually.of_forall fun k ↦ (hall k).1)
    have hL_cont := (hasLipschitzGrad_of_lipschitz_gradient hβL.le hdiff hlip).continuous
    have hgeom0 : Tendsto (fun k : ℕ ↦ (1 - μ / βL) ^ k * L w₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1u_nonneg
        (by linarith [div_pos hμ hβL])).mul_const (L w₀)
    have hLw_zero : L w_star = 0 := tendsto_nhds_unique ((hL_cont.tendsto w_star).comp hw_lim)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom0
        (fun k ↦ hL_nonneg (seq k)) (fun k ↦ (hall k).2.2))
    exact ⟨⟨w_star, ⟨hw_in_ball, mem_minimizerSet_iff.mpr fun w ↦ hLw_zero ▸ hL_nonneg w⟩,
      hLw_zero⟩, hall⟩

/-- Under `HasLossRegularity` and `IsPLStarOn` on `closedBall w₀ (2 * R)`, `closedBall w₀ R`
contains a global minimizer, `SatisfiesInterpolation L` holds, and GD converges linearly. -/
theorem grad_descent_convergence {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι}
    {L : EuclideanSpace ℝ (Fin p) → ℝ} {lipF βL μ : ℝ} {w₀ : EuclideanSpace ℝ (Fin p)}
    (hL_nonneg : ∀ w, 0 ≤ L w) (hReg : HasLossRegularity F L lipF βL)
    (hPL : IsPLStarOn L μ (Metric.closedBall w₀ (2 * gdRadius βL μ (L w₀)))) :
    (Metric.closedBall w₀ (gdRadius βL μ (L w₀)) ∩ minimizerSet L).Nonempty ∧
      SatisfiesInterpolation L ∧
      ∀ k : ℕ, gdIter L (1 / βL) w₀ k ∈ Metric.closedBall w₀ (gdRadius βL μ (L w₀)) ∧
        L (gdIter L (1 / βL) w₀ k) ≤ (1 - μ / βL) ^ k * L w₀ := by
  rcases (hasLossRegularity_def F L lipF βL ▸ hReg) with ⟨_, hβL, _, hdiff, hlip⟩
  obtain ⟨⟨w_star, hw_mem, hw_zero⟩, hiter⟩ :=
    gd_convergence_of_smooth_plStar hL_nonneg hβL hdiff hlip hPL
  refine ⟨⟨w_star, hw_mem⟩, satisfiesInterpolation_iff.mpr fun w' hw' ↦ ?_,
    fun k ↦ ⟨(hiter k).1, (hiter k).2.2⟩⟩
  exact le_antisymm (((mem_minimizerSet_iff.mp hw') w_star).trans_eq hw_zero) (hL_nonneg w')

/-! ### 4. PŁ* Descent Principle on Euclidean Balls -/

private lemma exists_pos_Ioo_lt_of_hasDerivAt_neg {φ : ℝ → ℝ} {c δ : ℝ}
    (hφ : HasDerivAt φ c 0) (hc : c < 0) (hδ : 0 < δ) : ∃ t ∈ Ioo 0 δ, φ t < φ 0 := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioi (0 : ℝ) → slope φ 0 t < 0 := eventually_nhdsWithin_iff.mp
    (((hasDerivAt_iff_tendsto_slope.mp hφ).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).eventually (gt_mem_nhds hc))
  obtain ⟨t₀, ht₀_pos, ht₀⟩ := Metric.eventually_nhds_iff.mp hev
  let t := min t₀ δ / 2; have ht_pos : 0 < t := half_pos (lt_min ht₀_pos hδ)
  have ht_lt_t₀ : t < t₀ := (half_lt_self (lt_min ht₀_pos hδ)).trans_le (min_le_left _ _)
  have ht_lt_δ : t < δ := (half_lt_self (lt_min ht₀_pos hδ)).trans_le (min_le_right _ _)
  have hlt := ht₀ (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt_t₀) ht_pos
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht_pos, zero_mul] at hlt
  exact ⟨t, ⟨ht_pos, ht_lt_δ⟩, by linarith⟩

private lemma exists_zero_in_closedBall_of_plStar
    {L : EuclideanSpace ℝ (Fin p) → ℝ} {μ r r₀ r₁ : ℝ} {w : EuclideanSpace ℝ (Fin p)}
    (hL_nonneg : ∀ x, 0 ≤ L x) (hdiff : DifferentiableOn ℝ L (Metric.ball w r))
    (hPL : IsPLStarOn L μ (Metric.ball w r)) (hLw_pos : 0 < L w)
    (hr₀ : Real.sqrt ((2 / μ) * L w) < r₀) (hr₀₁ : r₀ < r₁) (hr₁ : r₁ < r) :
    ∃ x_star ∈ Metric.closedBall w r₀, L x_star = 0 := by
  obtain ⟨hμ, hPL_le⟩ := isPLStarOn_iff.mp hPL
  have hr₀_pos : 0 < r₀ := (Real.sqrt_nonneg _).trans_lt hr₀
  have hr₁_pos : 0 < r₁ := hr₀_pos.trans hr₀₁
  let σ : ℝ := Real.sqrt (L w) / r₀
  have hσ_pos : 0 < σ := div_pos (Real.sqrt_pos.mpr hLw_pos) hr₀_pos
  have hσ_lt : σ < Real.sqrt (μ / 2) := by
    have hprod : Real.sqrt (2 / μ) * Real.sqrt (μ / 2) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]; field_simp [hμ.ne']; exact Real.sqrt_one
    rw [Real.sqrt_mul (by positivity) (L w)] at hr₀; rw [div_lt_iff₀ hr₀_pos]
    have hmul := mul_lt_mul_of_pos_right hr₀ (Real.sqrt_pos.mpr (by positivity : 0 < μ / 2))
    rwa [mul_right_comm, hprod, one_mul, mul_comm r₀] at hmul
  let K : Set (EuclideanSpace ℝ (Fin p)) := Metric.closedBall w r₁
  have hK_sub : K ⊆ Metric.ball w r := fun x hx ↦
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hr₁)
  have hdiff_at : ∀ x ∈ Metric.ball w r, DifferentiableAt ℝ L x := fun x hx ↦
    (hdiff x hx).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  have hg_cont : ContinuousOn (fun x ↦ Real.sqrt (L x) + σ * ‖x - w‖) K :=
    (Real.continuous_sqrt.comp_continuousOn fun x hx ↦
      (hdiff_at x (hK_sub hx)).continuousAt.continuousWithinAt).add
      (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousOn
  obtain ⟨x_star, hx_K, hx_min⟩ :=
    (isCompact_closedBall w r₁).exists_isMinOn ⟨w, Metric.mem_closedBall_self hr₁_pos.le⟩ hg_cont
  have hx_r₀ : ‖x_star - w‖ ≤ r₀ := by
    have hx_le_w : Real.sqrt (L x_star) + σ * ‖x_star - w‖ ≤ Real.sqrt (L w) + σ * ‖w - w‖ :=
      hx_min (Metric.mem_closedBall_self hr₁_pos.le)
    have hgw : Real.sqrt (L w) + σ * ‖w - w‖ = σ * r₀ := by
      simp only [sub_self, norm_zero, mul_zero, add_zero, σ]
      exact (div_mul_cancel₀ _ hr₀_pos.ne').symm
    exact le_of_mul_le_mul_left (by linarith [Real.sqrt_nonneg (L x_star)]) hσ_pos
  refine ⟨x_star, by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_r₀, ?_⟩
  by_contra hLx_ne
  have hLx_pos : 0 < L x_star := lt_of_le_of_ne (hL_nonneg x_star) (Ne.symm hLx_ne)
  have hx_ball : x_star ∈ Metric.ball w r := hK_sub hx_K
  have hgrad_sq : 2 * μ * L x_star ≤ ‖∇ L x_star‖ ^ 2 := by
    linarith [(le_div_iff₀ (by linarith : 0 < 2 * μ)).mp (hPL_le x_star hx_ball)]
  have hgrad_pos : 0 < ‖∇ L x_star‖ := by nlinarith [norm_nonneg (∇ L x_star)]
  let u : EuclideanSpace ℝ (Fin p) := (‖∇ L x_star‖)⁻¹ • ∇ L x_star
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hgrad_pos.ne']
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (L (x_star - t • u)) + σ * t
  have hray : HasDerivAt (fun t : ℝ ↦ x_star - t • u) (-u) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_sub x_star)
  have hL_fderiv : HasFDerivAt L (innerSL ℝ (∇ L x_star)) (x_star - (0 : ℝ) • u) := by
    simpa only [zero_smul, sub_zero] using hasFDerivAt_innerSL_gradient (hdiff_at x_star hx_ball)
  have hinner_u : ⟪∇ L x_star, -u⟫ = -‖∇ L x_star‖ := by
    simp only [u, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hgrad_pos.ne']
  have hL_ray : HasDerivAt (fun t : ℝ ↦ L (x_star - t • u)) (-‖∇ L x_star‖) 0 := by
    simpa [Function.comp_def, hinner_u] using hL_fderiv.comp_hasDerivAt (0 : ℝ) hray
  have hsqrt_ray : HasDerivAt (fun t : ℝ ↦ Real.sqrt (L (x_star - t • u)))
      (-(‖∇ L x_star‖ / (2 * Real.sqrt (L x_star)))) 0 := by
    rw [← neg_div]; simpa [zero_smul, sub_zero] using hL_ray.sqrt (by simpa using hLx_pos.ne')
  have hφ_deriv : HasDerivAt φ (-(‖∇ L x_star‖ / (2 * Real.sqrt (L x_star))) + σ) 0 :=
    hsqrt_ray.add (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul σ)
  have hc_neg : -(‖∇ L x_star‖ / (2 * Real.sqrt (L x_star))) + σ < 0 := by
    have hsq : (Real.sqrt (μ / 2) * (2 * Real.sqrt (L x_star))) ^ 2 ≤ ‖∇ L x_star‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hLx_pos.le]; linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq hgrad_pos.le] at hsqrt
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (L x_star))).mpr hsqrt]
  obtain ⟨t, ⟨ht_pos, ht_lt⟩, hφ_lt⟩ :=
    exists_pos_Ioo_lt_of_hasDerivAt_neg hφ_deriv hc_neg (sub_pos.mpr hr₀₁)
  let x := x_star - t • u
  have hx_norm : ‖x - w‖ ≤ ‖x_star - w‖ + t := by
    rw [show x - w = (x_star - w) - t • u from sub_right_comm x_star (t • u) w]
    exact (norm_sub_le _ _).trans_eq
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu_norm, mul_one])
  have hmin_x : Real.sqrt (L x_star) + σ * ‖x_star - w‖ ≤ Real.sqrt (L x) + σ * ‖x - w‖ :=
    hx_min (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith)
  have hφ0 : φ 0 = Real.sqrt (L x_star) := by simp [φ]
  dsimp only [φ] at hφ_lt; nlinarith

/-- Quantitative $\mu$-$\mathrm{P\L}^\star$ ball minimizer bound: if $L(w) < \frac{1}{2}\mu r^2$,
some $w_\star \in B(w, r) \cap \mathcal{W}_\star$ has $L(w_\star) = 0$ and
$\|w - w_\star\|^2 \le \frac{2}{\mu} L(w)$. -/
theorem exists_minimizer_of_plStar_ball
    {L : EuclideanSpace ℝ (Fin p) → ℝ} {μ r : ℝ} {w : EuclideanSpace ℝ (Fin p)}
    (hL_nonneg : ∀ x, 0 ≤ L x) (hdiff : DifferentiableOn ℝ L (Metric.ball w r))
    (hPL : IsPLStarOn L μ (Metric.ball w r)) (hr : 0 < r) (hLw : L w < (1 / 2 : ℝ) * μ * r ^ 2) :
    ∃ w_star ∈ Metric.ball w r ∩ minimizerSet L,
      L w_star = 0 ∧ ‖w - w_star‖ ^ 2 ≤ (2 / μ) * L w := by
  have hμ : 0 < μ := (isPLStarOn_iff.mp hPL).1
  rcases (hL_nonneg w).eq_or_lt with hLw0 | hLw_pos
  · exact ⟨w, ⟨Metric.mem_ball_self hr, mem_minimizerSet_iff.mpr fun x ↦ hLw0 ▸ hL_nonneg x⟩,
      hLw0.symm, by simp [← hLw0]⟩
  · let d₀ : ℝ := Real.sqrt ((2 / μ) * L w)
    have hd₀_sq : (2 / μ) * L w < r ^ 2 := by rw [div_mul_eq_mul_div, div_lt_iff₀ hμ]; linarith
    have hd₀_lt_r : d₀ < r :=
      (Real.sqrt_lt_sqrt (by positivity) hd₀_sq).trans_eq (Real.sqrt_sq hr.le)
    let δ : ℝ := r - d₀; have hδ_pos : 0 < δ := sub_pos.mpr hd₀_lt_r
    let r₀ : ℕ → ℝ := fun n ↦ d₀ + δ / (2 * ((n : ℝ) + 2))
    let r₁ : ℕ → ℝ := fun n ↦ d₀ + δ / ((n : ℝ) + 2)
    have hr_ord : ∀ n : ℕ, d₀ < r₀ n ∧ r₀ n < r₁ n ∧ r₁ n < r := fun n ↦ by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hlt1 := div_lt_div_of_pos_left hδ_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)
        (by linarith : (n : ℝ) + 2 < 2 * ((n : ℝ) + 2))
      have hlt2 : δ / ((n : ℝ) + 2) < δ := div_lt_self hδ_pos (by linarith)
      exact ⟨by simp only [r₀]; linarith [div_pos hδ_pos (by positivity : (0 : ℝ) < 2 * (n + 2))],
        by simp only [r₀, r₁]; linarith, by simp only [r₁]; linarith⟩
    choose xseq hx_ball hx_zero using fun n ↦ exists_zero_in_closedBall_of_plStar hL_nonneg hdiff
      hPL hLw_pos (hr_ord n).1 (hr_ord n).2.1 (hr_ord n).2.2
    let R_cap : ℝ := (d₀ + r) / 2
    have hx_in_cap : ∀ n : ℕ, xseq n ∈ Metric.closedBall w R_cap := fun n ↦ by
      refine Metric.closedBall_subset_closedBall ?_ (hx_ball n); simp only [r₀, R_cap, δ]
      linarith [div_le_div_of_nonneg_left hδ_pos.le zero_lt_two
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ 2 * ((n : ℝ) + 2))]
    obtain ⟨w_star, hw_cap, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall w R_cap).tendsto_subseq hx_in_cap
    have hw_in_ball : w_star ∈ Metric.ball w r := Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hw_cap).trans_lt (by simp only [R_cap]; linarith))
    have hL_cont_at := ((hdiff w_star hw_in_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds hw_in_ball)).continuousAt
    have hL_comp0 : L ∘ (xseq ∘ φ) = fun _ ↦ 0 := funext fun n ↦ hx_zero (φ n)
    have hw_zero : L w_star = 0 := tendsto_nhds_unique (hL_cont_at.tendsto.comp hφ_lim)
      (hL_comp0 ▸ tendsto_const_nhds)
    have hden : Tendsto (fun n : ℕ ↦ 2 * (((φ n : ℕ) : ℝ) + 2)) atTop atTop :=
      Tendsto.const_mul_atTop zero_lt_two
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    have hr₀_lim : Tendsto (fun n ↦ r₀ (φ n)) atTop (𝓝 d₀) := by
      simpa [r₀] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
    have hdist_le : dist w_star w ≤ d₀ :=
      le_of_tendsto_of_tendsto (hφ_lim.dist tendsto_const_nhds) hr₀_lim
        (Eventually.of_forall fun n ↦ Metric.mem_closedBall.mp (hx_ball (φ n)))
    have hnorm_sq : ‖w - w_star‖ ^ 2 ≤ (2 / μ) * L w := by
      rw [← dist_eq_norm, dist_comm]
      exact (pow_le_pow_left₀ dist_nonneg hdist_le 2).trans_eq (Real.sq_sqrt (by positivity))
    exact ⟨w_star, ⟨hw_in_ball, mem_minimizerSet_iff.mpr fun x ↦ hw_zero ▸ hL_nonneg x⟩,
      hw_zero, hnorm_sq⟩

/-- Descent principle on `ball w r`: if $L(w) < \frac{1}{2}\mu r^2$, `ball w r ∩ minimizerSet L` is
nonempty and $\frac{\mu}{2}\,\mathrm{dist}(w, \mathcal{W}_\star)^2 \le L(w)$. -/
theorem plStar_descent_principle
    {L : EuclideanSpace ℝ (Fin p) → ℝ} {μ r : ℝ} {w : EuclideanSpace ℝ (Fin p)}
    (hL_nonneg : ∀ x, 0 ≤ L x) (hdiff : DifferentiableOn ℝ L (Metric.ball w r))
    (hPL : IsPLStarOn L μ (Metric.ball w r)) (hr : 0 < r) (hLw : L w < (1 / 2 : ℝ) * μ * r ^ 2) :
    (Metric.ball w r ∩ minimizerSet L).Nonempty ∧
      (μ / 2) * Metric.infDist w (minimizerSet L) ^ 2 ≤ L w := by
  obtain ⟨w_star, hw_mem, _, hnorm_sq⟩ :=
    exists_minimizer_of_plStar_ball hL_nonneg hdiff hPL hr hLw
  refine ⟨⟨w_star, hw_mem⟩, ?_⟩
  have hinf_le : Metric.infDist w (minimizerSet L) ≤ ‖w - w_star‖ :=
    dist_eq_norm w w_star ▸ Metric.infDist_le_dist_of_mem hw_mem.2
  have hinf_sq := (pow_le_pow_left₀ Metric.infDist_nonneg hinf_le 2).trans hnorm_sq
  have hμ : 0 < μ := (isPLStarOn_iff.mp hPL).1
  exact (mul_le_mul_of_nonneg_left hinf_sq (by positivity)).trans_eq (by field_simp [hμ.ne'])

/-! ### 5. Finite-Step Warm Start into the Local Damped-Newton Ellipsoid -/

/-- Positivity of `epsLoc ε μ M` when `0 < ε`, `0 < μ`, and `0 < M`. -/
theorem epsLoc_pos {ε μ M : ℝ} (hε : 0 < ε) (hμ : 0 < μ) (hM : 0 < M) : 0 < epsLoc ε μ M := by
  rw [epsLoc_def]; exact div_pos (mul_pos hε (Real.rpow_pos_of_pos hμ _)) (by positivity)

private lemma inv_max_two_mul_one {βL : ℝ} (hβL : 0 < βL) :
    (max (2 * βL) 1)⁻¹ = min 1 (1 / (2 * βL)) := by
  rcases le_or_gt (2 * βL) 1 with hle | hgt
  · rw [max_eq_right hle, min_eq_left ((one_le_div (by positivity)).mpr hle), inv_one]
  · rw [max_eq_left hgt.le, min_eq_right ((div_le_one (by positivity)).mpr hgt.le), one_div]

/-- Core warm-start guarantee for gradient descent entering the local damped-Hessian ellipsoid
$\mathcal{N}_\rho(w_\star)$ around a zero-loss global minimizer. -/
theorem gd_close_to_minimizer_of_smooth_plStar
    {L : EuclideanSpace ℝ (Fin p) → ℝ} {βL μ eps_loc : ℝ} {w₀ : EuclideanSpace ℝ (Fin p)} {k : ℕ}
    (hL_nonneg : ∀ w, 0 ≤ L w) (hβL : 0 < βL) (hdiff : ∀ w, DifferentiableAt ℝ L w)
    (hlip : ∀ w w', ‖∇ L w - ∇ L w'‖ ≤ βL * ‖w - w'‖)
    (hPL : IsPLStarOn L μ (Metric.closedBall w₀ (2 * gdRadius βL μ (L w₀)))) (heps : 0 < eps_loc)
    (hk : (βL / μ) * Real.log (4 * max (2 * βL) 1 * L w₀ /
      (μ * (localRho eps_loc βL μ (gdRadius βL μ (L w₀))) ^ 2)) ≤ (k : ℝ)) :
    let R := gdRadius βL μ (L w₀); let ρ := localRho eps_loc βL μ R
    let wLoc := gdIter L (1 / βL) w₀ k
    L wLoc ≤ (μ * ρ ^ 2 / 4) * min 1 (1 / (2 * βL)) ∧
      ∃ w_star ∈ minimizerSet L, w_star ∈ Metric.closedBall w₀ (2 * R) ∧ L w_star = 0 ∧
        weightedNorm (dampedHessian L μ w_star) (wLoc - w_star) ≤ ρ := by
  dsimp only
  set R := gdRadius βL μ (L w₀) with hR_def; set ρ := localRho eps_loc βL μ R with hρ_def
  set wLoc := gdIter L (1 / βL) w₀ k with hwLoc_def
  obtain ⟨hμ, hPL_le⟩ := isPLStarOn_iff.mp hPL
  obtain ⟨_, hiter⟩ := gd_convergence_of_smooth_plStar hL_nonneg hβL hdiff hlip hPL
  obtain ⟨hwLoc_ball, _, hwLoc_rate⟩ := hiter k
  rw [← hR_def, ← hwLoc_def] at hwLoc_ball; rw [← hwLoc_def] at hwLoc_rate
  rcases (hL_nonneg w₀).eq_or_lt with hL0 | hL0_pos
  · have hR0 : R = 0 := by simp [hR_def, gdRadius_def, ← hL0]
    have heps_term : 0 < eps_loc / (19 * Real.sqrt (βL / μ)) :=
      div_pos heps (mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hβL hμ)))
    have hρ0 : ρ = 0 := by simp [hρ_def, localRho_def, hR0, min_eq_right heps_term.le]
    have hwLoc_zero : L wLoc = 0 :=
      le_antisymm (hwLoc_rate.trans (by simp [← hL0])) (hL_nonneg wLoc)
    exact ⟨by simp [hwLoc_zero, hρ0], wLoc,
      mem_minimizerSet_iff.mpr fun x ↦ hwLoc_zero ▸ hL_nonneg x,
      by simpa [hR0] using hwLoc_ball, hwLoc_zero, by simp [hρ0]⟩
  · have hR_pos : 0 < R := hR_def ▸ gdRadius_def βL μ (L w₀) ▸
      div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by positivity))) hμ
    have hρ_pos : 0 < ρ := hρ_def ▸ localRho_def eps_loc βL μ R ▸
      lt_min (div_pos heps (mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hβL hμ))))
        (lt_min (mul_pos (Real.sqrt_pos.mpr hμ) hR_pos) hR_pos)
    have hρ_le_R : ρ ≤ R := by
      rw [hρ_def, localRho_def]; exact (min_le_right _ _).trans (min_le_right _ _)
    have hμβ : μ ≤ βL := pl_le_smooth_of_pos hL_nonneg hβL hdiff hlip hPL
      ⟨w₀, Metric.mem_closedBall_self (by linarith), hL0_pos⟩
    have h1u_nonneg : 0 ≤ 1 - μ / βL := sub_nonneg.mpr ((div_le_one hβL).mpr hμβ)
    let C : ℝ := max (2 * βL) 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let A : ℝ := 4 * C * L w₀ / (μ * ρ ^ 2)
    have hA_pos : 0 < A := div_pos (by positivity) (by positivity)
    have hpow_le : (1 - μ / βL) ^ k ≤ A⁻¹ := by
      have hexp1 : 1 - μ / βL ≤ Real.exp (-(μ / βL)) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(μ / βL))
      have hmul := mul_le_mul_of_nonneg_right hk (div_pos hμ hβL).le
      have hcancel : (βL / μ) * Real.log A * (μ / βL) = Real.log A := by
        field_simp [hβL.ne', hμ.ne']
      calc (1 - μ / βL) ^ k ≤ (Real.exp (-(μ / βL))) ^ k := pow_le_pow_left₀ h1u_nonneg hexp1 k
        _ = Real.exp (-(k : ℝ) * (μ / βL)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (Real.log A⁻¹) := by rw [Real.log_inv]; exact Real.exp_le_exp.mpr (by linarith)
        _ = A⁻¹ := Real.exp_log (inv_pos.mpr hA_pos)
    have hloss_bound : L wLoc ≤ (μ * ρ ^ 2 / 4) * min 1 (1 / (2 * βL)) := by
      refine (hwLoc_rate.trans (mul_le_mul_of_nonneg_right hpow_le hL0_pos.le)).trans_eq ?_
      rw [← inv_max_two_mul_one hβL]; simp only [A, C]
      field_simp [hC_pos.ne', hL0_pos.ne', hμ.ne', hρ_pos.ne']
    have hball_sub : Metric.ball wLoc ρ ⊆ Metric.closedBall w₀ (2 * R) := fun x hx ↦
      Metric.mem_closedBall.mpr ((dist_triangle x wLoc w₀).trans
        (by linarith [Metric.mem_ball.mp hx, Metric.mem_closedBall.mp hwLoc_ball]))
    have hPL_loc : IsPLStarOn L μ (Metric.ball wLoc ρ) :=
      isPLStarOn_iff.mpr ⟨hμ, fun x hx ↦ hPL_le x (hball_sub hx)⟩
    have hwLoc_lt : L wLoc < (1 / 2 : ℝ) * μ * ρ ^ 2 := by
      have hle_q := hloss_bound.trans
        (mul_le_mul_of_nonneg_left (min_le_left 1 (1 / (2 * βL))) (by positivity))
      linarith [show 0 < μ * ρ ^ 2 by positivity]
    obtain ⟨w_star, hw_mem, hw_zero, hdist_sq⟩ := exists_minimizer_of_plStar_ball hL_nonneg
      (fun x _ ↦ (hdiff x).differentiableWithinAt) hPL_loc hρ_pos hwLoc_lt
    have hloss_eighth : L wLoc ≤ μ * ρ ^ 2 / (8 * βL) :=
      (hloss_bound.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))).trans_eq
        (by ring)
    have hwSq : weightedNormSq (dampedHessian L μ w_star) (wLoc - w_star) ≤ ρ ^ 2 := by
      have hdamp := (weightedNormSq_dampedHessian_le hβL.le hlip μ w_star (wLoc - w_star)).trans
        (mul_le_mul_of_nonneg_right (by linarith : βL + μ ≤ 2 * βL) (sq_nonneg _))
      have h1 := hdamp.trans (mul_le_mul_of_nonneg_left hdist_sq (by positivity))
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hloss_eighth (by positivity : 0 ≤ 2 / μ))
        (by positivity : 0 ≤ 2 * βL)
      have h3 : 2 * βL * ((2 / μ) * (μ * ρ ^ 2 / (8 * βL))) = ρ ^ 2 / 2 := by
        field_simp [hβL.ne', hμ.ne']; ring
      nlinarith [sq_nonneg ρ]
    refine ⟨hloss_bound, w_star, hw_mem.2, hball_sub hw_mem.1, hw_zero, ?_⟩
    rw [weightedNorm_def, ← Real.sqrt_sq hρ_pos.le]; exact Real.sqrt_le_sqrt hwSq

/-- Warm-start guarantee under `HasLossRegularity`: gradient descent outputs $w_{\mathrm{loc}}$
satisfying both the objective bound and membership in $\mathcal{N}_\rho(w_\star)$ around a
zero-loss global minimizer $w_\star \in B(w_0, 2R) \cap \mathcal{W}_\star$. -/
theorem gd_close_to_minimizer {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι}
    {L : EuclideanSpace ℝ (Fin p) → ℝ} {lipF βL μ eps_loc : ℝ}
    {w₀ : EuclideanSpace ℝ (Fin p)} {k : ℕ}
    (hL_nonneg : ∀ w, 0 ≤ L w) (hReg : HasLossRegularity F L lipF βL)
    (hPL : IsPLStarOn L μ (Metric.closedBall w₀ (2 * gdRadius βL μ (L w₀)))) (heps : 0 < eps_loc)
    (hk : (βL / μ) * Real.log (4 * max (2 * βL) 1 * L w₀ /
      (μ * (localRho eps_loc βL μ (gdRadius βL μ (L w₀))) ^ 2)) ≤ (k : ℝ)) :
    let R := gdRadius βL μ (L w₀); let ρ := localRho eps_loc βL μ R
    let wLoc := gdIter L (1 / βL) w₀ k
    L wLoc ≤ (μ * ρ ^ 2 / 4) * min 1 (1 / (2 * βL)) ∧
      ∃ w_star ∈ minimizerSet L, w_star ∈ Metric.closedBall w₀ (2 * R) ∧ L w_star = 0 ∧
        weightedNorm (dampedHessian L μ w_star) (wLoc - w_star) ≤ ρ := by
  rcases (hasLossRegularity_def F L lipF βL ▸ hReg) with ⟨_, hβL, _, hdiff, hlip⟩
  exact gd_close_to_minimizer_of_smooth_plStar hL_nonneg hβL hdiff hlip hPL heps hk

end Papers.arxiv_2402_01868
