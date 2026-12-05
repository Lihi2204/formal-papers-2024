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

public import Papers.arxiv_2402_01868.Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Eigenspace.Comp

/-!
# Population and Empirical PINN Hessians, Block NTK, and Differential Operator Spectrum

This module formalizes Appendices F.1 and F.2 of `arXiv:2402.01868v1`: Hessian decompositions of
least-squares, empirical, and population PINN objectives; block Jacobians, block NTK, scaled
empirical least-squares bridges, and sorted-eigenvalue/interlacing identities; and the Hilbert-space
factorization $G_\infty(w) = T^*(w) \mathcal{A} T(w)$ and spectral correspondence with
$\mathcal{A} \circ \mathcal{K}_\infty(w)$.

## Main declarations

- `Papers.arxiv_2402_01868.hessianMatrix_leastSquaresLoss`,
  `Papers.arxiv_2402_01868.hessianMatrix_pinnWeightedEmpiricalLoss`,
  `Papers.arxiv_2402_01868.hessianMatrix_pinnWeightedEmpiricalLoss_of_mem_minimizerSet`,
  `Papers.arxiv_2402_01868.hessianMatrix_pinnPopulationLoss`
- `Papers.arxiv_2402_01868.jacobianMatrix_stackResidualBc`,
  `Papers.arxiv_2402_01868.ntkMatrix_stackResidualBc`,
  `Papers.arxiv_2402_01868.eigenvalues₀_self_mul_transpose_eq`,
  `Papers.arxiv_2402_01868.ntkMatrix_stackResidualBc_min_eigenvalue_le`
- `Papers.arxiv_2402_01868.featureSynthesis`, `Papers.arxiv_2402_01868.featureGramMatrix`,
  `Papers.arxiv_2402_01868.kernelIntegralOp`, `Papers.arxiv_2402_01868.hermitianSquareOp`,
  `Papers.arxiv_2402_01868.opPopGN`, `Papers.arxiv_2402_01868.toEuclideanCLM_opPopGN`,
  `Papers.arxiv_2402_01868.finiteRankTopEigenvalues`,
  `Papers.arxiv_2402_01868.opPopGN_spectrum_of_isUnit_featureGramMatrix`

## Source correspondence

- `sections/appendix_theory.tex` (lines 35-54): `hessianMatrix_pinnPopulationLoss`,
  `hessianMatrix_pinnWeightedEmpiricalLoss`,
  `hessianMatrix_pinnWeightedEmpiricalLoss_of_mem_minimizerSet`.
- `sections/appendix_theory.tex` (`\label{lemma:jac_ntk}`, lines 66-87, and lines 292-301):
  `jacobianMatrix_stackResidualBc`, `ntkMatrix_stackResidualBc`,
  `leastSquaresLoss_stackResidualBc_scaled`, `eigenvalues₀_self_mul_transpose_eq`,
  `ntkMatrix_stackResidualBc_min_eigenvalue_le`.
- `sections/appendix_theory.tex` (`\label{lemma:Pop-GN}`, lines 89-161): `featureSynthesis`,
  `featureGramMatrix`,
  `kernelIntegralOp`, `hermitianSquareOp`, `opPopGN`, `toEuclideanCLM_opPopGN`,
  `populationResGN_eq_opPopGN_of_ae_eq`, `finiteRankTopEigenvalues`, `opPopGN_eigenvalues₀_eq`,
  `opPopGN_spectrum_of_isUnit_featureGramMatrix`.

## Formalization Notes

In `sections/appendix_theory.tex` (lines 38 and 43), the residual-weighted second-derivative terms
in $H_{L_\infty}(w)$ and $H_L(w)$ contain a benign typographical slip writing vector-valued
$\mathcal{D}[\nabla_w u] - f$ in place of the scalar residual $\mathcal{D}[u] - f$ multiplying
$\mathcal{D}[\nabla_w^2 u]$; the formalization uses the scalar residuals `duVal i w - fVal i` and
`du w x - f x`.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_01868
open Finset MeasureTheory Matrix Metric Set
open scoped Gradient InnerProductSpace MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### 1. Hessian Formulas for Least-Squares, Empirical, and Population PINN Objectives -/

section Hessians
variable {p : ℕ}

private lemma gradient_const_mul_at (a : ℝ) {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {y : EuclideanSpace ℝ (Fin p)} (hf : DifferentiableAt ℝ f y) :
    ∇ (fun z ↦ a * f z) y = a • ∇ f y := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  rw [map_smul]; exact (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).const_mul a

private lemma gradient_add_at {f g : EuclideanSpace ℝ (Fin p) → ℝ} {y : EuclideanSpace ℝ (Fin p)}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    ∇ (fun z ↦ f z + g z) y = ∇ f y + ∇ g y := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient; rw [map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).add
    (hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt)

private lemma hasGradientAt_half_sq_sub {r : EuclideanSpace ℝ (Fin p) → ℝ} (c : ℝ)
    {w : EuclideanSpace ℝ (Fin p)} (hr : DifferentiableAt ℝ r w) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * (r y - c) ^ 2) ((r w - c) • ∇ r w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (((hasGradientAt_iff_hasFDerivAt.mp hr.hasGradientAt).sub_const c).pow 2).const_mul
    (1 / 2 : ℝ) using 1
  ext v; simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma hessianOperator_half_sq_sub {r : EuclideanSpace ℝ (Fin p) → ℝ} (c : ℝ)
    {w : EuclideanSpace ℝ (Fin p)} (hr : ContDiffAt ℝ 2 r w) :
    TauCeti.hessianOperator (fun y ↦ (1 / 2 : ℝ) * (r y - c) ^ 2) w =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (∇ r w)).smulRight (∇ r w) +
        (r w - c) • TauCeti.hessianOperator r w := by
  have hev : (∇ fun z ↦ (1 / 2 : ℝ) * (r z - c) ^ 2) =ᶠ[𝓝 w] fun y ↦ (r y - c) • ∇ r y := by
    filter_upwards [hr.eventually (by simp)] with y hy
    exact (hasGradientAt_half_sq_sub c (hy.differentiableAt (by simp))).gradient
  rw [← TauCeti.fderiv_gradient, hev.fderiv_eq]
  have hsm := ((hasGradientAt_iff_hasFDerivAt.mp
    (hr.differentiableAt (by simp)).hasGradientAt).sub_const c).smul hr.hasFDerivAt_gradient
  rw [add_comm] at hsm; exact hsm.fderiv

private lemma toMatrix_toDual_smulRight (v : EuclideanSpace ℝ (Fin p)) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v).smulRight v).toLinearMap) =
      Matrix.vecMulVec v.ofLp v.ofLp := by
  ext k l; simp [LinearMap.toMatrix_apply, Matrix.vecMulVec_apply,
    EuclideanSpace.inner_single_right, mul_comm]

private lemma hessianMatrix_const_mul (a : ℝ) {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {w : EuclideanSpace ℝ (Fin p)} (hf : ContDiffAt ℝ 2 f w) :
    hessianMatrix (fun y ↦ a * f y) w = a • hessianMatrix f w := by
  have hev : (∇ fun y ↦ a * f y) =ᶠ[𝓝 w] fun y ↦ a • ∇ f y := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact gradient_const_mul_at a (hy.differentiableAt (by simp))
  have hH : TauCeti.hessianOperator (fun y ↦ a * f y) w = a • TauCeti.hessianOperator f w := by
    rw [← TauCeti.fderiv_gradient, hev.fderiv_eq]
    exact (hf.hasFDerivAt_gradient.const_smul a).fderiv
  rw [hessianMatrix_def, hH, ContinuousLinearMap.toLinearMap_smul, map_smul, ← hessianMatrix_def]

private lemma hessianMatrix_add {f g : EuclideanSpace ℝ (Fin p) → ℝ} {w : EuclideanSpace ℝ (Fin p)}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) :
    hessianMatrix (fun y ↦ f y + g y) w = hessianMatrix f w + hessianMatrix g w := by
  have hev : (∇ fun y ↦ f y + g y) =ᶠ[𝓝 w] fun y ↦ ∇ f y + ∇ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    exact gradient_add_at (hyf.differentiableAt (by simp)) (hyg.differentiableAt (by simp))
  have hH : TauCeti.hessianOperator (fun y ↦ f y + g y) w =
      TauCeti.hessianOperator f w + TauCeti.hessianOperator g w := by
    rw [← TauCeti.fderiv_gradient, hev.fderiv_eq]
    exact (hf.hasFDerivAt_gradient.add hg.hasFDerivAt_gradient).fderiv
  rw [hessianMatrix_def, hH, ContinuousLinearMap.toLinearMap_add, map_add, ← hessianMatrix_def,
    ← hessianMatrix_def]

private lemma hessianMatrix_sum {ι : Type*} (s : Finset ι) {g : ι → EuclideanSpace ℝ (Fin p) → ℝ}
    {w : EuclideanSpace ℝ (Fin p)} (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) w) :
    hessianMatrix (fun y ↦ ∑ i ∈ s, g i y) w = ∑ i ∈ s, hessianMatrix (g i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hessianMatrix_def, ← TauCeti.fderiv_gradient]
  | @insert i₀ s hi₀ ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert i₀ s, g i y) = fun y ↦ g i₀ y + ∑ i ∈ s, g i y := by
      ext y; exact Finset.sum_insert hi₀
    rw [hfun, hessianMatrix_add (hg i₀ (Finset.mem_insert_self i₀ s))
      (ContDiffAt.sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hi₀]

/-- Hessian of $\frac{1}{2}(r(w) - c)^2$ as outer product plus residual-weighted Hessian. -/
theorem hessianMatrix_half_sq_sub {r : EuclideanSpace ℝ (Fin p) → ℝ} (c : ℝ)
    {w : EuclideanSpace ℝ (Fin p)} (hr : ContDiffAt ℝ 2 r w) :
    hessianMatrix (fun y ↦ (1 / 2 : ℝ) * (r y - c) ^ 2) w =
      Matrix.vecMulVec (∇ r w).ofLp (∇ r w).ofLp + (r w - c) • hessianMatrix r w := by
  rw [hessianMatrix_def, hessianOperator_half_sq_sub c hr, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, toMatrix_toDual_smulRight,
    ← hessianMatrix_def]

/-- Entry $(i, k)$ of `jacobianMatrix F w` equals coordinate $k$ of `∇ (fun y ↦ (F y).ofLp i) w`. -/
theorem jacobianMatrix_apply_eq_gradient {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {w : EuclideanSpace ℝ (Fin p)}
    (hF : DifferentiableAt ℝ F w) (i : ι) (k : Fin p) :
    jacobianMatrix F w i k = (∇ (fun y ↦ (F y).ofLp i) w).ofLp k := by
  let φ := (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp (fderiv ℝ F w)
  let g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm φ
  have hproj : HasFDerivAt (fun y ↦ (F y).ofLp i)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) g) w := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp w hF.hasFDerivAt
  have hk : g.ofLp k = ⟪g, EuclideanSpace.single k 1⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [(hasGradientAt_iff_hasFDerivAt.mpr hproj).gradient, hk,
    InnerProductSpace.toDual_symm_apply, jacobianMatrix_def]
  simp [φ, LinearMap.toMatrix_apply]

/-- Second-derivative decomposition of $L(w) = \frac{1}{2}\|\mathcal{F}(w) - y\|_2^2$. -/
theorem hessianMatrix_leastSquaresLoss {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} (y : EuclideanSpace ℝ ι)
    {w : EuclideanSpace ℝ (Fin p)} (hF : ContDiffAt ℝ 2 F w) :
    hessianMatrix (leastSquaresLoss F y) w = gaussNewtonMatrix F w +
      ∑ i : ι, ((F w).ofLp i - y.ofLp i) • hessianMatrix (fun z ↦ (F z).ofLp i) w := by
  have hcomp : ∀ i : ι, ContDiffAt ℝ 2 (fun z ↦ (F z).ofLp i) w := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff.contDiffAt.comp w hF
  have hfun : leastSquaresLoss F y =
      fun z ↦ ∑ i : ι, (1 / 2 : ℝ) * ((F z).ofLp i - y.ofLp i) ^ 2 := by
    ext z; rw [leastSquaresLoss_def, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hfun, hessianMatrix_sum Finset.univ fun i _ ↦
    contDiffAt_const.mul (((hcomp i).sub contDiffAt_const).pow 2)]
  simp_rw [hessianMatrix_half_sq_sub _ (hcomp _), Finset.sum_add_distrib]
  congr 1; ext k l; rw [gaussNewtonMatrix_def, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, jacobianMatrix_apply_eq_gradient (hF.differentiableAt (by simp)),
    jacobianMatrix_apply_eq_gradient (hF.differentiableAt (by simp)), Matrix.vecMulVec_apply]

/-- At any global minimizer of an interpolating least-squares loss, the Hessian is Gauss-Newton. -/
theorem hessianMatrix_leastSquaresLoss_of_mem_minimizerSet {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w_star : EuclideanSpace ℝ (Fin p)} (hF : ContDiffAt ℝ 2 F w_star)
    (hw : w_star ∈ minimizerSet (leastSquaresLoss F y))
    (hinterp : SatisfiesInterpolation (leastSquaresLoss F y)) :
    hessianMatrix (leastSquaresLoss F y) w_star = gaussNewtonMatrix F w_star := by
  rw [hessianMatrix_leastSquaresLoss y hF,
    (leastSquaresLoss_eq_zero_iff F y w_star).mp (satisfiesInterpolation_iff.mp hinterp w_star hw)]
  simp

private lemma hessianMatrix_weighted_sum_sq {m : ℕ} (c : ℝ)
    {r : Fin m → EuclideanSpace ℝ (Fin p) → ℝ} (y : Fin m → ℝ)
    {w : EuclideanSpace ℝ (Fin p)} (hm : (m : ℝ) ≠ 0) (hr : ∀ i, ContDiffAt ℝ 2 (r i) w) :
    hessianMatrix (fun z ↦ (c / (2 * (m : ℝ))) * ∑ i : Fin m, (r i z - y i) ^ 2) w =
      ((c / (m : ℝ)) • ∑ i : Fin m, Matrix.vecMulVec (∇ (r i) w).ofLp (∇ (r i) w).ofLp) +
        (c / (m : ℝ)) • ∑ i : Fin m, (r i w - y i) • hessianMatrix (r i) w := by
  have hc : c / (2 * (m : ℝ)) = (c / (m : ℝ)) * (1 / 2 : ℝ) := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hm)]; field_simp [hm]
  have hcd : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ContDiffAt ℝ 2 (fun z ↦ (1 / 2 : ℝ) * (r i z - y i) ^ 2) w := fun i _ ↦
    contDiffAt_const.mul (((hr i).sub contDiffAt_const).pow 2)
  have hfun : (fun z ↦ (c / (2 * (m : ℝ))) * ∑ i : Fin m, (r i z - y i) ^ 2) =
      fun z ↦ (c / (m : ℝ)) * ∑ i : Fin m, (1 / 2 : ℝ) * (r i z - y i) ^ 2 := by
    ext z; simp only [hc, Finset.mul_sum, mul_assoc]
  rw [hfun, hessianMatrix_const_mul _ (ContDiffAt.sum hcd), hessianMatrix_sum Finset.univ hcd]
  simp_rw [hessianMatrix_half_sq_sub _ (hr _), Finset.sum_add_distrib, smul_add]

/-- Second-derivative decomposition of `pinnWeightedEmpiricalLoss`. -/
theorem hessianMatrix_pinnWeightedEmpiricalLoss {nres nbc : ℕ} (lam : ℝ)
    {duVal : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ} (fVal : Fin nres → ℝ)
    {uBcVal : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ} (gVal : Fin nbc → ℝ)
    {w : EuclideanSpace ℝ (Fin p)} (hnres : 0 < nres) (hnbc : 0 < nbc)
    (hdu : ∀ i, ContDiffAt ℝ 2 (duVal i) w) (hubc : ∀ j, ContDiffAt ℝ 2 (uBcVal j) w) :
    hessianMatrix (pinnWeightedEmpiricalLoss lam duVal fVal uBcVal gVal) w =
      empiricalResGN (fun i k ↦ (∇ (duVal i) w).ofLp k) +
        (1 / (nres : ℝ)) • ∑ i, (duVal i w - fVal i) • hessianMatrix (duVal i) w +
        empiricalBcGN lam (fun j k ↦ (∇ (uBcVal j) w).ofLp k) +
        (lam / (nbc : ℝ)) • ∑ j, (uBcVal j w - gVal j) • hessianMatrix (uBcVal j) w := by
  have hcd1 : ContDiffAt ℝ 2 (fun z ↦ (1 / (2 * (nres : ℝ))) * ∑ i, (duVal i z - fVal i) ^ 2) w :=
    contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ ((hdu i).sub contDiffAt_const).pow 2)
  have hcd2 : ContDiffAt ℝ 2 (fun z ↦ (lam / (2 * (nbc : ℝ))) * ∑ j, (uBcVal j z - gVal j) ^ 2) w :=
    contDiffAt_const.mul (ContDiffAt.sum fun j _ ↦ ((hubc j).sub contDiffAt_const).pow 2)
  have hf : pinnWeightedEmpiricalLoss lam duVal fVal uBcVal gVal = fun z ↦
      (1 / (2 * (nres : ℝ))) * ∑ i, (duVal i z - fVal i) ^ 2 +
        (lam / (2 * (nbc : ℝ))) * ∑ j, (uBcVal j z - gVal j) ^ 2 := by
    ext z; exact pinnWeightedEmpiricalLoss_def lam duVal fVal uBcVal gVal z
  rw [hf, hessianMatrix_add hcd1 hcd2,
    hessianMatrix_weighted_sum_sq 1 fVal (Nat.cast_ne_zero.mpr hnres.ne') hdu,
    hessianMatrix_weighted_sum_sq lam gVal (Nat.cast_ne_zero.mpr hnbc.ne') hubc,
    ← empiricalResGN_def, ← empiricalBcGN_def]; abel

/-- At any global minimizer of an interpolating empirical PINN loss with `0 < lam`, the Hessian
collapses to `empiricalResGN + empiricalBcGN`. -/
theorem hessianMatrix_pinnWeightedEmpiricalLoss_of_mem_minimizerSet {nres nbc : ℕ} {lam : ℝ}
    {duVal : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ} {fVal : Fin nres → ℝ}
    {uBcVal : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ} {gVal : Fin nbc → ℝ}
    {w_star : EuclideanSpace ℝ (Fin p)} (hlam : 0 < lam) (hnres : 0 < nres) (hnbc : 0 < nbc)
    (hdu : ∀ i, ContDiffAt ℝ 2 (duVal i) w_star) (hubc : ∀ j, ContDiffAt ℝ 2 (uBcVal j) w_star)
    (hw : w_star ∈ minimizerSet (pinnWeightedEmpiricalLoss lam duVal fVal uBcVal gVal))
    (hinterp : SatisfiesInterpolation (pinnWeightedEmpiricalLoss lam duVal fVal uBcVal gVal)) :
    hessianMatrix (pinnWeightedEmpiricalLoss lam duVal fVal uBcVal gVal) w_star =
      empiricalResGN (fun i k ↦ (∇ (duVal i) w_star).ofLp k) +
        empiricalBcGN lam (fun j k ↦ (∇ (uBcVal j) w_star).ofLp k) := by
  have hL0 := satisfiesInterpolation_iff.mp hinterp w_star hw
  rw [pinnWeightedEmpiricalLoss_def] at hL0
  have hc1 : 0 < 1 / (2 * (nres : ℝ)) := by positivity
  have hc2 : 0 < lam / (2 * (nbc : ℝ)) := by positivity
  have hs1 : 0 ≤ ∑ i, (duVal i w_star - fVal i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs2 : 0 ≤ ∑ j, (uBcVal j w_star - gVal j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs1_z : ∑ i : Fin nres, (duVal i w_star - fVal i) ^ 2 = 0 := by nlinarith
  have hs2_z : ∑ j : Fin nbc, (uBcVal j w_star - gVal j) ^ 2 = 0 := by nlinarith
  have hres0 : ∀ i, duVal i w_star - fVal i = 0 := fun i ↦ sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs1_z i (Finset.mem_univ i)
  have hbc0 : ∀ j, uBcVal j w_star - gVal j = 0 := fun j ↦ sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs2_z j (Finset.mem_univ j)
  rw [hessianMatrix_pinnWeightedEmpiricalLoss lam fVal gVal hnres hnbc hdu hubc]; simp [hres0, hbc0]

private def clmToMatrixCLM (p : ℕ) :
    (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin p) ℝ).toBasis T.toLinearMap
      map_add' := fun _ _ ↦ by rw [ContinuousLinearMap.toLinearMap_add, map_add]
      map_smul' := fun _ _ ↦ by rw [ContinuousLinearMap.toLinearMap_smul, map_smul]; rfl }

private lemma hasFDerivAt_gradient_half_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {r : EuclideanSpace ℝ (Fin p) → Ω → ℝ} {f B : Ω → ℝ} {w₀ : EuclideanSpace ℝ (Fin p)} {δ : ℝ}
    (hδ : 0 < δ) (hr_cd : ∀ x, ∀ w ∈ ball w₀ δ, ContDiffAt ℝ 2 (fun z ↦ r z x) w)
    (hr_meas : ∀ w ∈ ball w₀ δ, AEStronglyMeasurable (fun x ↦ r w x - f x) μ)
    (hgrad_meas : ∀ w ∈ ball w₀ δ, AEStronglyMeasurable (fun x ↦ ∇ (fun z ↦ r z x) w) μ)
    (hhess_meas : AEStronglyMeasurable (fun x ↦ TauCeti.hessianOperator (fun z ↦ r z x) w₀) μ)
    (hB_sq : ∀ x, ∀ w ∈ ball w₀ δ, (r w x - f x) ^ 2 ≤ B x)
    (hB_grad : ∀ x, ∀ w ∈ ball w₀ δ, ‖∇ (fun z ↦ r z x) w‖ ^ 2 ≤ B x)
    (hB_hess : ∀ x, ∀ w ∈ ball w₀ δ,
      ‖(r w x - f x) • TauCeti.hessianOperator (fun z ↦ r z x) w‖ ≤ B x)
    (hB_int : Integrable B μ) :
    (∀ w ∈ ball w₀ δ, DifferentiableAt ℝ (fun z ↦ (1 / 2 : ℝ) * ∫ x, (r z x - f x) ^ 2 ∂μ) w) ∧
      ∃ H' : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p),
        HasFDerivAt (∇ fun z ↦ (1 / 2 : ℝ) * ∫ x, (r z x - f x) ^ 2 ∂μ) H' w₀ ∧
        hessianMatrix (fun w ↦ (1 / 2 : ℝ) * ∫ x, (r w x - f x) ^ 2 ∂μ) w₀ =
          (Matrix.of fun k l ↦
            ∫ x, (∇ (fun z ↦ r z x) w₀).ofLp k * (∇ (fun z ↦ r z x) w₀).ofLp l ∂μ) +
          ∫ x, (r w₀ x - f x) • hessianMatrix (fun z ↦ r z x) w₀ ∂μ := by
  let dual := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
  have hw₀ : w₀ ∈ ball w₀ δ := mem_ball_self hδ
  let φ : EuclideanSpace ℝ (Fin p) → Ω → ℝ := fun w x ↦ (1 / 2 : ℝ) * (r w x - f x) ^ 2
  have hfun : (fun w ↦ (1 / 2 : ℝ) * ∫ x, (r w x - f x) ^ 2 ∂μ) = fun w ↦ ∫ x, φ w x ∂μ := by
    ext w; exact (integral_const_mul (1 / 2 : ℝ) _).symm
  have hφ_meas : ∀ w ∈ ball w₀ δ, AEStronglyMeasurable (φ w) μ := fun w hw ↦
    ((hr_meas w hw).pow 2).const_mul (1 / 2 : ℝ)
  have hφ_int : ∀ w ∈ ball w₀ δ, Integrable (φ w) μ := fun w hw ↦
    hB_int.mono' (hφ_meas w hw) (ae_of_all μ fun x ↦ by
      have hnn : 0 ≤ (1 / 2 : ℝ) * (r w x - f x) ^ 2 := by positivity
      dsimp only [φ]; rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      nlinarith [hB_sq x w hw, sq_nonneg (r w x - f x)])
  let g := fun w x ↦ (r w x - f x) • ∇ (fun z ↦ r z x) w
  have hg_meas : ∀ w ∈ ball w₀ δ, AEStronglyMeasurable (g w) μ := fun w hw ↦
    (hr_meas w hw).smul (hgrad_meas w hw)
  have hg_bd : ∀ x, ∀ w ∈ ball w₀ δ, ‖g w x‖ ≤ B x := fun x w hw ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|r w x - f x| - ‖∇ (fun z ↦ r z x) w‖),
      sq_abs (r w x - f x), hB_sq x w hw, hB_grad x w hw]
  have hg_int : ∀ w ∈ ball w₀ δ, Integrable (g w) μ := fun w hw ↦
    hB_int.mono' (hg_meas w hw) (ae_of_all μ fun x ↦ hg_bd x w hw)
  have hF_all : ∀ w ∈ ball w₀ δ, HasGradientAt (fun z ↦ ∫ x, φ z x ∂μ) (∫ x, g w x ∂μ) w := by
    intro w hw
    let F' : EuclideanSpace ℝ (Fin p) → Ω → EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ :=
      fun z x ↦ dual (g z x)
    have hfd : HasFDerivAt (fun z ↦ ∫ x, φ z x ∂μ) (∫ x, F' w x ∂μ) w :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le (isOpen_ball.mem_nhds hw)
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hφ_meas) (hφ_int w hw)
        (dual.continuous.comp_aestronglyMeasurable (hg_meas w hw))
        (ae_of_all μ fun x z hz ↦ by
          dsimp only [F']; rw [LinearIsometryEquiv.norm_map]; exact hg_bd x z hz)
        hB_int (ae_of_all μ fun x z hz ↦ hasGradientAt_iff_hasFDerivAt.mp
          (hasGradientAt_half_sq_sub (f x) ((hr_cd x z hz).differentiableAt (by simp))))
    have hcomm : ∫ x, F' w x ∂μ = dual (∫ x, g w x ∂μ) :=
      dual.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (hg_int w hw)
    rw [hcomm] at hfd; exact hasGradientAt_iff_hasFDerivAt.mpr hfd
  let op₁ := fun w x ↦ (dual (∇ (fun z ↦ r z x) w)).smulRight (∇ (fun z ↦ r z x) w)
  let op₂ := fun w x ↦ (r w x - f x) • TauCeti.hessianOperator (fun z ↦ r z x) w
  have hop₁_meas : AEStronglyMeasurable (op₁ w₀) μ :=
    (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin p))
      (EuclideanSpace ℝ (Fin p))).continuous.comp dual.continuous).clm_apply
      continuous_id).comp_aestronglyMeasurable (hgrad_meas w₀ hw₀)
  have hop₂_meas : AEStronglyMeasurable (op₂ w₀) μ := (hr_meas w₀ hw₀).smul hhess_meas
  have hop₁_bd : ∀ x, ∀ w ∈ ball w₀ δ, ‖op₁ w x‖ ≤ B x := fun x w hw ↦ by
    rw [ContinuousLinearMap.norm_smulRight_apply, LinearIsometryEquiv.norm_map, ← sq]
    exact hB_grad x w hw
  have hop₁_int := hB_int.mono' hop₁_meas (ae_of_all μ fun x ↦ hop₁_bd x w₀ hw₀)
  have hop₂_int := hB_int.mono' hop₂_meas (ae_of_all μ fun x ↦ hB_hess x w₀ hw₀)
  have hg_fderiv : HasFDerivAt (fun w ↦ ∫ x, g w x ∂μ) (∫ x, (op₁ w₀ x + op₂ w₀ x) ∂μ) w₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (isOpen_ball.mem_nhds hw₀)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw₀) hg_meas) (hg_int w₀ hw₀)
      (hop₁_meas.add hop₂_meas) (ae_of_all μ fun x w hw ↦
        (norm_add_le _ _).trans (add_le_add (hop₁_bd x w hw) (hB_hess x w hw)))
      (hB_int.add hB_int) (ae_of_all μ fun x w hw ↦ by
        have hsm := ((hasGradientAt_iff_hasFDerivAt.mp
          ((hr_cd x w hw).differentiableAt (by simp)).hasGradientAt).sub_const (f x)).smul
          (hr_cd x w hw).hasFDerivAt_gradient
        rw [add_comm] at hsm; exact hsm)
  have hev_grad : (∇ fun z ↦ (1 / 2 : ℝ) * ∫ x, (r z x - f x) ^ 2 ∂μ) =ᶠ[𝓝 w₀]
      fun w ↦ ∫ x, g w x ∂μ := by
    filter_upwards [isOpen_ball.mem_nhds hw₀] with w hw; rw [hfun]; exact (hF_all w hw).gradient
  have hgrad_fd := hg_fderiv.congr_of_eventuallyEq hev_grad
  refine ⟨fun w hw ↦ by rw [hfun]; exact (hF_all w hw).differentiableAt, _, hgrad_fd, ?_⟩
  have hM₁_int := (clmToMatrixCLM p).integrable_comp hop₁_int
  have hM₂_int := (clmToMatrixCLM p).integrable_comp hop₂_int
  have hH_eq : TauCeti.hessianOperator (fun w ↦ (1 / 2 : ℝ) * ∫ x, (r w x - f x) ^ 2 ∂μ) w₀ =
      ∫ x, (op₁ w₀ x + op₂ w₀ x) ∂μ := by rw [← TauCeti.fderiv_gradient]; exact hgrad_fd.fderiv
  have hclm_eq : hessianMatrix (fun w ↦ (1 / 2 : ℝ) * ∫ x, (r w x - f x) ^ 2 ∂μ) w₀ =
      clmToMatrixCLM p (∫ x, (op₁ w₀ x + op₂ w₀ x) ∂μ) := by rw [hessianMatrix_def, hH_eq]; rfl
  have hsplit : (fun x ↦ clmToMatrixCLM p (op₁ w₀ x + op₂ w₀ x)) =
      fun x ↦ clmToMatrixCLM p (op₁ w₀ x) + clmToMatrixCLM p (op₂ w₀ x) := by ext; simp [map_add]
  have hop_int : Integrable (fun x ↦ op₁ w₀ x + op₂ w₀ x) μ := hop₁_int.add hop₂_int
  rw [hclm_eq, ← (clmToMatrixCLM p).integral_comp_comm hop_int, hsplit,
    integral_add hM₁_int hM₂_int]
  congr 1
  · ext k l
    let evalKL : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A k l, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    change evalKL (∫ x, clmToMatrixCLM p (op₁ w₀ x) ∂μ) = _
    rw [← evalKL.integral_comp_comm hM₁_int, Matrix.of_apply]
    refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
    change (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin p) ℝ).toBasis ((op₁ w₀ x).toLinearMap)) k l = _
    rw [toMatrix_toDual_smulRight, Matrix.vecMulVec_apply]
  · exact integral_congr_ae (ae_of_all μ fun x ↦ by
      simp [clmToMatrixCLM, op₂, map_smul, ← hessianMatrix_def])

/-- Population PINN Hessian decomposition under local integrable domination on `ball w₀ δ`. -/
theorem hessianMatrix_pinnPopulationLoss {Ω Bdry : Type*} [MeasurableSpace Ω] [MeasurableSpace Bdry]
    (μ : Measure Ω) (σ : Measure Bdry) (lam : ℝ) {du : EuclideanSpace ℝ (Fin p) → Ω → ℝ}
    {f B : Ω → ℝ} {uBc : EuclideanSpace ℝ (Fin p) → Bdry → ℝ} {g C : Bdry → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin p)} {δ : ℝ} (hδ : 0 < δ)
    (hdu_cd : ∀ x, ∀ w ∈ ball w₀ δ, ContDiffAt ℝ 2 (fun z ↦ du z x) w)
    (hdu_meas : ∀ w ∈ ball w₀ δ, AEStronglyMeasurable (fun x ↦ du w x - f x) μ)
    (hdu_grad_meas : ∀ w ∈ ball w₀ δ, AEStronglyMeasurable (fun x ↦ ∇ (fun z ↦ du z x) w) μ)
    (hdu_hess_meas : AEStronglyMeasurable (fun x ↦ TauCeti.hessianOperator (fun z ↦ du z x) w₀) μ)
    (hB_sq : ∀ x, ∀ w ∈ ball w₀ δ, (du w x - f x) ^ 2 ≤ B x)
    (hB_grad : ∀ x, ∀ w ∈ ball w₀ δ, ‖∇ (fun z ↦ du z x) w‖ ^ 2 ≤ B x)
    (hB_hess : ∀ x, ∀ w ∈ ball w₀ δ,
      ‖(du w x - f x) • TauCeti.hessianOperator (fun z ↦ du z x) w‖ ≤ B x)
    (hB_int : Integrable B μ)
    (hubc_cd : ∀ y, ∀ w ∈ ball w₀ δ, ContDiffAt ℝ 2 (fun z ↦ uBc z y) w)
    (hubc_meas : ∀ w ∈ ball w₀ δ, AEStronglyMeasurable (fun y ↦ uBc w y - g y) σ)
    (hubc_grad_meas : ∀ w ∈ ball w₀ δ, AEStronglyMeasurable (fun y ↦ ∇ (fun z ↦ uBc z y) w) σ)
    (hubc_hess_meas :
      AEStronglyMeasurable (fun y ↦ TauCeti.hessianOperator (fun z ↦ uBc z y) w₀) σ)
    (hC_sq : ∀ y, ∀ w ∈ ball w₀ δ, (uBc w y - g y) ^ 2 ≤ C y)
    (hC_grad : ∀ y, ∀ w ∈ ball w₀ δ, ‖∇ (fun z ↦ uBc z y) w‖ ^ 2 ≤ C y)
    (hC_hess : ∀ y, ∀ w ∈ ball w₀ δ,
      ‖(uBc w y - g y) • TauCeti.hessianOperator (fun z ↦ uBc z y) w‖ ≤ C y)
    (hC_int : Integrable C σ) :
    hessianMatrix (pinnPopulationLoss μ σ lam du f uBc g) w₀ =
      populationResGN μ (fun x k ↦ (∇ (fun z ↦ du z x) w₀).ofLp k) +
        (∫ x, (du w₀ x - f x) • hessianMatrix (fun z ↦ du z x) w₀ ∂μ) +
        lam • (Matrix.of fun k l ↦
          ∫ y, (∇ (fun z ↦ uBc z y) w₀).ofLp k * (∇ (fun z ↦ uBc z y) w₀).ofLp l ∂σ) +
        lam • (∫ y, (uBc w₀ y - g y) • hessianMatrix (fun z ↦ uBc z y) w₀ ∂σ) := by
  obtain ⟨hd₁, _, hfd₁, hM₁⟩ := hasFDerivAt_gradient_half_integral μ hδ hdu_cd hdu_meas
    hdu_grad_meas hdu_hess_meas hB_sq hB_grad hB_hess hB_int
  obtain ⟨hd₂, _, hfd₂, hM₂⟩ := hasFDerivAt_gradient_half_integral σ hδ hubc_cd hubc_meas
    hubc_grad_meas hubc_hess_meas hC_sq hC_grad hC_hess hC_int
  let L₁ := fun w ↦ (1 / 2 : ℝ) * ∫ x, (du w x - f x) ^ 2 ∂μ
  let L₂ := fun w ↦ (1 / 2 : ℝ) * ∫ y, (uBc w y - g y) ^ 2 ∂σ
  have hfun : pinnPopulationLoss μ σ lam du f uBc g = fun w ↦ L₁ w + lam * L₂ w := by
    ext w; simp only [pinnPopulationLoss_def, L₁, L₂]; ring
  have hev : ∇ (pinnPopulationLoss μ σ lam du f uBc g) =ᶠ[𝓝 w₀] fun w ↦ ∇ L₁ w + lam • ∇ L₂ w := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with w hw
    rw [hfun, gradient_add_at (hd₁ w hw) ((hd₂ w hw).const_mul lam),
      gradient_const_mul_at lam (hd₂ w hw)]
  have hsum : HasFDerivAt (fun w ↦ ∇ L₁ w + lam • ∇ L₂ w)
      (TauCeti.hessianOperator L₁ w₀ + lam • TauCeti.hessianOperator L₂ w₀) w₀ := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hfd₁.fderiv, hfd₂.fderiv]
    exact hfd₁.add (hfd₂.const_smul lam)
  have hH : TauCeti.hessianOperator (pinnPopulationLoss μ σ lam du f uBc g) w₀ =
      TauCeti.hessianOperator L₁ w₀ + lam • TauCeti.hessianOperator L₂ w₀ := by
    rw [← TauCeti.fderiv_gradient, hev.fderiv_eq]; exact hsum.fderiv
  rw [hessianMatrix_def, hH, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, ← hessianMatrix_def,
    ← hessianMatrix_def, hM₁, hM₂, smul_add, ← populationResGN_def]; abel
end Hessians

/-! ### 2. Stacked Jacobian, Block NTK, and Spectral Interlacing Bridges -/

section StackedNTK
private def sumInlCLM {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ (ι₁ ⊕ ι₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (Sum.elim v.ofLp 0)
      map_add' := fun _ _ ↦ by ext r; cases r <;> simp
      map_smul' := fun _ _ ↦ by ext r; cases r <;> simp }
private def sumInrCLM {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    EuclideanSpace ℝ ι₂ →L[ℝ] EuclideanSpace ℝ (ι₁ ⊕ ι₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (Sum.elim 0 v.ofLp)
      map_add' := fun _ _ ↦ by ext r; cases r <;> simp
      map_smul' := fun _ _ ↦ by ext r; cases r <;> simp }

section StackBlocks
variable {p : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
  {Fres : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι₁}
  {Fbc : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι₂} {w : EuclideanSpace ℝ (Fin p)}
private lemma hasFDerivAt_stackResidualBc
    (hres : DifferentiableAt ℝ Fres w) (hbc : DifferentiableAt ℝ Fbc w) :
    HasFDerivAt (stackResidualBc Fres Fbc)
      (sumInlCLM.comp (fderiv ℝ Fres w) + sumInrCLM.comp (fderiv ℝ Fbc w)) w := by
  have hfun : stackResidualBc Fres Fbc = fun z ↦ sumInlCLM (Fres z) + sumInrCLM (Fbc z) := by
    ext z r; cases r <;> simp [stackResidualBc_def, sumInlCLM, sumInrCLM]
  rw [hfun]; exact (sumInlCLM.hasFDerivAt.comp w hres.hasFDerivAt).add
    (sumInrCLM.hasFDerivAt.comp w hbc.hasFDerivAt)
/-- Jacobian matrix of `stackResidualBc Fres Fbc` stacking `Fres` on top of `Fbc`. -/
theorem jacobianMatrix_stackResidualBc
    (hres : DifferentiableAt ℝ Fres w) (hbc : DifferentiableAt ℝ Fbc w) :
    jacobianMatrix (stackResidualBc Fres Fbc) w = Matrix.of (Sum.elim
      (fun i k ↦ jacobianMatrix Fres w i k) (fun j k ↦ jacobianMatrix Fbc w j k)) := by
  ext r k; rw [jacobianMatrix_def, (hasFDerivAt_stackResidualBc hres hbc).fderiv]
  cases r <;> simp [jacobianMatrix_def, LinearMap.toMatrix_apply, sumInlCLM, sumInrCLM]
@[simp] theorem jacobianMatrix_stackResidualBc_inl
    (hres : DifferentiableAt ℝ Fres w) (hbc : DifferentiableAt ℝ Fbc w) (i : ι₁) (k : Fin p) :
    jacobianMatrix (stackResidualBc Fres Fbc) w (Sum.inl i) k = jacobianMatrix Fres w i k := by
  rw [jacobianMatrix_stackResidualBc hres hbc]; rfl
@[simp] theorem jacobianMatrix_stackResidualBc_inr
    (hres : DifferentiableAt ℝ Fres w) (hbc : DifferentiableAt ℝ Fbc w) (j : ι₂) (k : Fin p) :
    jacobianMatrix (stackResidualBc Fres Fbc) w (Sum.inr j) k = jacobianMatrix Fbc w j k := by
  rw [jacobianMatrix_stackResidualBc hres hbc]; rfl
/-- Block decomposition of `ntkMatrix (stackResidualBc Fres Fbc) w`. -/
theorem ntkMatrix_stackResidualBc
    (hres : DifferentiableAt ℝ Fres w) (hbc : DifferentiableAt ℝ Fbc w) :
    ntkMatrix (stackResidualBc Fres Fbc) w =
      Matrix.fromBlocks (ntkMatrix Fres w) (jacobianMatrix Fres w * (jacobianMatrix Fbc w)ᵀ)
        (jacobianMatrix Fbc w * (jacobianMatrix Fres w)ᵀ) (ntkMatrix Fbc w) := by
  ext r₁ r₂; rw [ntkMatrix_def, Matrix.mul_apply]
  cases r₁ <;> cases r₂ <;> simp [ntkMatrix_def, Matrix.mul_apply, Matrix.fromBlocks, hres, hbc]
/-- Gauss-Newton matrix of `stackResidualBc Fres Fbc` as sum of component Gauss-Newton matrices. -/
theorem gaussNewtonMatrix_stackResidualBc
    (hres : DifferentiableAt ℝ Fres w) (hbc : DifferentiableAt ℝ Fbc w) :
    gaussNewtonMatrix (stackResidualBc Fres Fbc) w =
      gaussNewtonMatrix Fres w + gaussNewtonMatrix Fbc w := by
  ext k l; rw [gaussNewtonMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type]
  simp [gaussNewtonMatrix_def, Matrix.mul_apply, hres, hbc]
end StackBlocks

/-- Stacking two maps differentiable at `w` yields a map differentiable at `w`. -/
theorem differentiableAt_stackResidualBc {p : ℕ} {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {Fres : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι₁}
    {Fbc : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι₂} {w : EuclideanSpace ℝ (Fin p)}
    (hres : DifferentiableAt ℝ Fres w) (hbc : DifferentiableAt ℝ Fbc w) :
    DifferentiableAt ℝ (stackResidualBc Fres Fbc) w := by
  cases nonempty_fintype ι₁; cases nonempty_fintype ι₂
  exact (hasFDerivAt_stackResidualBc hres hbc).differentiableAt

/-- Empirical residual vector map scaled by $1 / \sqrt{n_{\mathrm{res}}}$. -/
def scaledEmpiricalResMap {p nres : ℕ} (duVal : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ)
    (fVal : Fin nres → ℝ) (w : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin nres) :=
  WithLp.toLp 2 fun i ↦ (1 / Real.sqrt (nres : ℝ)) * (duVal i w - fVal i)
theorem scaledEmpiricalResMap_def {p nres : ℕ} (duVal : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ)
    (fVal : Fin nres → ℝ) (w : EuclideanSpace ℝ (Fin p)) : scaledEmpiricalResMap duVal fVal w =
      WithLp.toLp 2 fun i ↦ (1 / Real.sqrt (nres : ℝ)) * (duVal i w - fVal i) := by rfl
@[simp] theorem scaledEmpiricalResMap_apply {p nres : ℕ}
    (duVal : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ) (fVal : Fin nres → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) (i : Fin nres) :
    (scaledEmpiricalResMap duVal fVal w).ofLp i =
      (1 / Real.sqrt (nres : ℝ)) * (duVal i w - fVal i) := by rfl

/-- Empirical boundary vector map scaled by $\sqrt{\lambda / n_{\mathrm{bc}}}$. -/
def scaledEmpiricalBcMap {p nbc : ℕ} (lam : ℝ) (uBcVal : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ)
    (gVal : Fin nbc → ℝ) (w : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin nbc) :=
  WithLp.toLp 2 fun j ↦ Real.sqrt (lam / (nbc : ℝ)) * (uBcVal j w - gVal j)
theorem scaledEmpiricalBcMap_def {p nbc : ℕ} (lam : ℝ)
    (uBcVal : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ) (gVal : Fin nbc → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : scaledEmpiricalBcMap lam uBcVal gVal w =
      WithLp.toLp 2 fun j ↦ Real.sqrt (lam / (nbc : ℝ)) * (uBcVal j w - gVal j) := by rfl
@[simp] theorem scaledEmpiricalBcMap_apply {p nbc : ℕ} (lam : ℝ)
    (uBcVal : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ) (gVal : Fin nbc → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) (j : Fin nbc) :
    (scaledEmpiricalBcMap lam uBcVal gVal w).ofLp j =
      Real.sqrt (lam / (nbc : ℝ)) * (uBcVal j w - gVal j) := by rfl

/-- Condensed least-squares loss of the stacked scaled residual-boundary map equals
`pinnWeightedEmpiricalLoss`. -/
theorem leastSquaresLoss_stackResidualBc_scaled {p nres nbc : ℕ} {lam : ℝ}
    (duVal : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ) (fVal : Fin nres → ℝ)
    (uBcVal : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ) (gVal : Fin nbc → ℝ)
    (hlam : 0 ≤ lam) (hnres : 0 < nres) (hnbc : 0 < nbc) (w : EuclideanSpace ℝ (Fin p)) :
    leastSquaresLoss (stackResidualBc (scaledEmpiricalResMap duVal fVal)
        (scaledEmpiricalBcMap lam uBcVal gVal)) 0 w =
      pinnWeightedEmpiricalLoss lam duVal fVal uBcVal gVal w := by
  have hnres_pos : (0 : ℝ) < (nres : ℝ) := Nat.cast_pos.mpr hnres
  have hnbc_pos : (0 : ℝ) < (nbc : ℝ) := Nat.cast_pos.mpr hnbc
  rw [leastSquaresLoss_def, sub_zero, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type,
    pinnWeightedEmpiricalLoss_def, mul_add]; congr 1
  · rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero two_ne_zero hnres_pos.ne')]
    have hsq : (1 / Real.sqrt (nres : ℝ)) ^ 2 = 1 / (nres : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt hnres_pos.le]
    simp only [stackResidualBc_inl, scaledEmpiricalResMap_apply, Real.norm_eq_abs, sq_abs, mul_pow,
      ← Finset.mul_sum, hsq]; field_simp [hnres_pos.ne']
  · rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero two_ne_zero hnbc_pos.ne')]
    have hsq := Real.sq_sqrt (div_nonneg hlam hnbc_pos.le)
    simp only [stackResidualBc_inr, scaledEmpiricalBcMap_apply, Real.norm_eq_abs, sq_abs, mul_pow,
      ← Finset.mul_sum, hsq]; field_simp [hnbc_pos.ne']

private lemma gaussNewtonMatrix_const_scaled {p m : ℕ} (c : ℝ)
    {r : Fin m → EuclideanSpace ℝ (Fin p) → ℝ} (y : Fin m → ℝ)
    {w : EuclideanSpace ℝ (Fin p)} (hr : ∀ i, DifferentiableAt ℝ (r i) w) :
    gaussNewtonMatrix (fun z ↦ WithLp.toLp 2 fun i ↦ c * (r i z - y i)) w =
      (c * c) • ∑ i : Fin m, Matrix.vecMulVec (∇ (r i) w).ofLp (∇ (r i) w).ofLp := by
  let F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ WithLp.toLp 2 fun i ↦ c * (r i z - y i)
  have hdiff : DifferentiableAt ℝ F w := by
    have hsum : F = fun z ↦ ∑ i : Fin m, (c * (r i z - y i)) • EuclideanSpace.single i (1 : ℝ) := by
      ext z i; change c * (r i z - y i) =
        (∑ j : Fin m, (c * (r j z - y j)) • EuclideanSpace.single j (1 : ℝ)).ofLp i
      simp [Pi.single_apply]
    rw [hsum]; exact DifferentiableAt.fun_sum fun i _ ↦
      (((hr i).sub_const (y i)).const_mul c).smul_const (EuclideanSpace.single i (1 : ℝ))
  ext k l; rw [gaussNewtonMatrix_def, Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hg : ∇ (fun z ↦ (F z).ofLp i) w = c • ∇ (r i) w := by
    have hgi : ∇ (fun z ↦ r i z - y i) w = ∇ (r i) w :=
      (hasGradientAt_iff_hasFDerivAt.mpr
        ((hasGradientAt_iff_hasFDerivAt.mp (hr i).hasGradientAt).sub_const (y i))).gradient
    change ∇ (fun z ↦ c * (r i z - y i)) w = c • ∇ (r i) w
    rw [gradient_const_mul_at c ((hr i).sub_const (y i)), hgi]
  rw [Matrix.transpose_apply, jacobianMatrix_apply_eq_gradient hdiff i k,
    jacobianMatrix_apply_eq_gradient hdiff i l, hg, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, Matrix.vecMulVec_apply]; ring
/-- Gauss-Newton matrix of `scaledEmpiricalResMap` equals `empiricalResGN`. -/
theorem gaussNewtonMatrix_scaledEmpiricalResMap {p nres : ℕ}
    {duVal : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ} (fVal : Fin nres → ℝ)
    {w : EuclideanSpace ℝ (Fin p)} (hnres : 0 < nres)
    (hdu : ∀ i, DifferentiableAt ℝ (duVal i) w) :
    gaussNewtonMatrix (scaledEmpiricalResMap duVal fVal) w =
      empiricalResGN (fun i k ↦ (∇ (duVal i) w).ofLp k) := by
  have hnres_pos : (0 : ℝ) < (nres : ℝ) := Nat.cast_pos.mpr hnres
  have hsq : (1 / Real.sqrt (nres : ℝ)) * (1 / Real.sqrt (nres : ℝ)) = 1 / (nres : ℝ) := by
    rw [← sq, div_pow, one_pow, Real.sq_sqrt hnres_pos.le, eq_div_iff hnres_pos.ne',
      div_mul_cancel₀ _ hnres_pos.ne']
  have hf : scaledEmpiricalResMap duVal fVal =
      fun z ↦ WithLp.toLp 2 fun i ↦ (1 / Real.sqrt (nres : ℝ)) * (duVal i z - fVal i) := rfl
  rw [hf, gaussNewtonMatrix_const_scaled _ fVal hdu, hsq, empiricalResGN_def]
/-- Gauss-Newton matrix of `scaledEmpiricalBcMap` equals `empiricalBcGN`. -/
theorem gaussNewtonMatrix_scaledEmpiricalBcMap {p nbc : ℕ} {lam : ℝ}
    {uBcVal : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ} (gVal : Fin nbc → ℝ)
    {w : EuclideanSpace ℝ (Fin p)} (hlam : 0 ≤ lam) (hnbc : 0 < nbc)
    (hubc : ∀ j, DifferentiableAt ℝ (uBcVal j) w) :
    gaussNewtonMatrix (scaledEmpiricalBcMap lam uBcVal gVal) w =
      empiricalBcGN lam (fun j k ↦ (∇ (uBcVal j) w).ofLp k) := by
  have hnbc_pos : (0 : ℝ) < (nbc : ℝ) := Nat.cast_pos.mpr hnbc
  have hsq : Real.sqrt (lam / (nbc : ℝ)) * Real.sqrt (lam / (nbc : ℝ)) = lam / (nbc : ℝ) := by
    rw [← sq, Real.sq_sqrt (div_nonneg hlam hnbc_pos.le), eq_div_iff hnbc_pos.ne',
      div_mul_cancel₀ _ hnbc_pos.ne']
  have hf : scaledEmpiricalBcMap lam uBcVal gVal =
      fun z ↦ WithLp.toLp 2 fun j ↦ Real.sqrt (lam / (nbc : ℝ)) * (uBcVal j z - gVal j) := rfl
  rw [hf, gaussNewtonMatrix_const_scaled _ gVal hubc, hsq, empiricalBcGN_def]

private lemma eigenvalues₀_congr {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues₀ = hB.eigenvalues₀ :=
  LinearMap.IsSymmetric.eigenvalues_congr (congrArg Matrix.toEuclideanLin h)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace
/-- For `J : Matrix (Fin m) (Fin p) ℝ` with `m ≤ p`, the `m` sorted eigenvalues of `J * Jᵀ` equal
the top `m` sorted eigenvalues of `Jᵀ * J`. -/
theorem eigenvalues₀_self_mul_transpose_eq {m p : ℕ} (J : Matrix (Fin m) (Fin p) ℝ) (hm : m ≤ p)
    (k : Fin (Fintype.card (Fin m))) :
    (Matrix.posSemidef_self_mul_conjTranspose J).isHermitian.eigenvalues₀ k =
      (Matrix.posSemidef_conjTranspose_mul_self J).isHermitian.eigenvalues₀
        ⟨k.val, by have hk := k.isLt; simp at hk ⊢; omega⟩ := by
  let T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := J.toEuclideanLin
  have hadj : LinearMap.adjoint T = Jᴴ.toEuclideanLin :=
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint J).symm
  have hJJT : (J * Jᴴ).toEuclideanLin = T ∘ₗ LinearMap.adjoint T := by
    rw [hadj]; ext v i; simp [T, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hJTJ : (Jᴴ * J).toEuclideanLin = LinearMap.adjoint T ∘ₗ T := by
    rw [hadj]; ext v i; simp [T, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have h1 := congrFun (LinearMap.IsSymmetric.eigenvalues_congr hJJT
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.posSemidef_self_mul_conjTranspose J).isHermitian)
    T.isSymmetric_self_comp_adjoint finrank_euclideanSpace) k
  have h2 := congrFun (LinearMap.IsSymmetric.eigenvalues_congr hJTJ
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.posSemidef_conjTranspose_mul_self J).isHermitian)
    T.isSymmetric_adjoint_comp_self finrank_euclideanSpace)
    ⟨k.val, by have hk := k.isLt; simp at hk ⊢; omega⟩
  exact h1.trans <| (LinearMap.eigenvalues_adjoint_comp_self_eq_eigenvalues_self_comp_adjoint T
    finrank_euclideanSpace finrank_euclideanSpace
    (by have hk := k.isLt; simp at hk ⊢; omega) k.isLt).symm.trans h2.symm
/-- When `m ≤ p`, the `m` sorted eigenvalues of `ntkMatrix F w` equal the top `m` sorted
eigenvalues of `gaussNewtonMatrix F w`. -/
theorem ntkMatrix_eigenvalues₀_eq_gaussNewtonMatrix {m p : ℕ}
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin p)) (hm : m ≤ p) (k : Fin (Fintype.card (Fin m))) :
    (ntkMatrix_isHermitian F w).eigenvalues₀ k = (gaussNewtonMatrix_isHermitian F w).eigenvalues₀
      ⟨k.val, by have hk := k.isLt; simp at hk ⊢; omega⟩ := by
  have hK : ntkMatrix F w = jacobianMatrix F w * (jacobianMatrix F w)ᴴ := by
    rw [ntkMatrix_def, conjTranspose_eq_transpose_of_trivial]
  have hG : gaussNewtonMatrix F w = (jacobianMatrix F w)ᴴ * jacobianMatrix F w := by
    rw [gaussNewtonMatrix_def, conjTranspose_eq_transpose_of_trivial]
  rw [eigenvalues₀_congr hK _ (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian,
    eigenvalues₀_congr hG _ (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian]
  exact eigenvalues₀_self_mul_transpose_eq (jacobianMatrix F w) hm k
/-- Cauchy interlacing: the smallest eigenvalue of `ntkMatrix (stackResidualBc Fres Fbc) w` is at
most the smallest eigenvalue of `ntkMatrix Fres w`. -/
theorem ntkMatrix_stackResidualBc_min_eigenvalue_le {p nres nbc : ℕ}
    {Fres : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin nres)}
    {Fbc : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin nbc)} {w : EuclideanSpace ℝ (Fin p)}
    (hres : DifferentiableAt ℝ Fres w) (hbc : DifferentiableAt ℝ Fbc w) (hnres : 0 < nres) :
    (ntkMatrix_isHermitian (stackResidualBc Fres Fbc) w).eigenvalues₀
        ⟨Fintype.card (Fin nres ⊕ Fin nbc) - 1, by simp; omega⟩ ≤
      (ntkMatrix_isHermitian Fres w).eigenvalues₀
        ⟨Fintype.card (Fin nres) - 1, by simp; omega⟩ := by
  let idxRes : Fin (Fintype.card (Fin nres)) := ⟨Fintype.card (Fin nres) - 1, by simp; omega⟩
  have hsub : (ntkMatrix (stackResidualBc Fres Fbc) w).submatrix
      Function.Embedding.inl Function.Embedding.inl = ntkMatrix Fres w := by
    ext i₁ i₂; simp [ntkMatrix_stackResidualBc hres hbc]
  have hinter := Matrix.IsHermitian.eigenvalues₀_le_eigenvalues₀_submatrix
    (ntkMatrix_isHermitian (stackResidualBc Fres Fbc) w) Function.Embedding.inl idxRes
  have hidx : Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding
        (Function.Embedding.inl : Fin nres ↪ Fin nres ⊕ Fin nbc)))
      (idxRes.addNat (Fintype.card (Fin nres ⊕ Fin nbc) - Fintype.card (Fin nres))) =
      ⟨Fintype.card (Fin nres ⊕ Fin nbc) - 1, by simp; omega⟩ := by ext; simp [idxRes]; omega
  rw [hidx] at hinter
  exact hinter.trans_eq (congrFun (eigenvalues₀_congr hsub
    ((ntkMatrix_isHermitian (stackResidualBc Fres Fbc) w).submatrix Function.Embedding.inl)
    (ntkMatrix_isHermitian Fres w)) idxRes)
end StackedNTK

/-! ### 3. Hilbert-Space Characterization of $G_\infty(w)$ and Operator Spectrum -/

section PopulationSpectrum
section InnerProduct
variable {p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Feature synthesis continuous linear map $T(w) : \mathbb{R}^p \to H$,
$v \mapsto \sum_i v_i \phi_i$. -/
def featureSynthesis (φ : Fin p → H) : EuclideanSpace ℝ (Fin p) →L[ℝ] H :=
  ∑ i : Fin p, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).smulRight (φ i)
theorem featureSynthesis_def (φ : Fin p → H) : featureSynthesis φ =
    ∑ i : Fin p, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).smulRight (φ i) := by
  rfl
@[simp] theorem featureSynthesis_apply (φ : Fin p → H) (v : EuclideanSpace ℝ (Fin p)) :
    featureSynthesis φ v = ∑ i : Fin p, v.ofLp i • φ i := by simp [featureSynthesis_def]
/-- Evaluating `featureSynthesis φ` on `EuclideanSpace.single i c` yields `c • φ i`. -/
theorem featureSynthesis_single (φ : Fin p → H) (i : Fin p) (c : ℝ) :
    featureSynthesis φ (EuclideanSpace.single i c) = c • φ i := by simp

/-- Feature Gram matrix $A(w) \in \mathbb{R}^{p \times p}$ with $(i,j)$-entry
$\langle \phi_i, \phi_j \rangle$. -/
def featureGramMatrix (φ : Fin p → H) : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ ⟪φ i, φ j⟫_ℝ
theorem featureGramMatrix_def (φ : Fin p → H) :
    featureGramMatrix φ = Matrix.of fun i j ↦ ⟪φ i, φ j⟫_ℝ := by rfl
@[simp] theorem featureGramMatrix_apply (φ : Fin p → H) (i j : Fin p) :
    featureGramMatrix φ i j = ⟪φ i, φ j⟫_ℝ := by rfl
/-- `featureGramMatrix φ` is symmetric/Hermitian. -/
theorem featureGramMatrix_isHermitian (φ : Fin p → H) :
    (featureGramMatrix φ).IsHermitian := by ext i j; simp [real_inner_comm]
/-- `featureGramMatrix φ` is positive semidefinite. -/
theorem featureGramMatrix_posSemidef (φ : Fin p → H) : (featureGramMatrix φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨featureGramMatrix_isHermitian φ, fun x ↦ ?_⟩
  calc (0 : ℝ) ≤ ⟪∑ i : Fin p, x i • φ i, ∑ j : Fin p, x j • φ j⟫_ℝ := real_inner_self_nonneg
    _ = ∑ i : Fin p, ∑ j : Fin p, x i * (⟪φ i, φ j⟫_ℝ * x j) := by
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm]; ring
    _ = x ⬝ᵥ (featureGramMatrix φ *ᵥ x) := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Operator-level population residual Gauss-Newton matrix $G_\infty(w)$ with entries
$\langle \mathcal{D} \phi_i, \mathcal{D} \phi_j \rangle$. -/
def opPopGN (D : H →L[ℝ] H) (φ : Fin p → H) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ⟪D (φ i), D (φ j)⟫_ℝ
theorem opPopGN_def (D : H →L[ℝ] H) (φ : Fin p → H) :
    opPopGN D φ = Matrix.of fun i j ↦ ⟪D (φ i), D (φ j)⟫_ℝ := by rfl
@[simp] theorem opPopGN_apply (D : H →L[ℝ] H) (φ : Fin p → H) (i j : Fin p) :
    opPopGN D φ i j = ⟪D (φ i), D (φ j)⟫_ℝ := by rfl
/-- `opPopGN D φ` is positive semidefinite. -/
theorem opPopGN_posSemidef (D : H →L[ℝ] H) (φ : Fin p → H) :
    (opPopGN D φ).PosSemidef := featureGramMatrix_posSemidef (fun i ↦ D (φ i))
/-- `opPopGN D φ` is symmetric/Hermitian. -/
theorem opPopGN_isHermitian (D : H →L[ℝ] H) (φ : Fin p → H) :
    (opPopGN D φ).IsHermitian := (opPopGN_posSemidef D φ).isHermitian

/-- Multiset of positive real eigenvalues of `S : H →L[ℝ] H` counted with geometric multiplicity. -/
def posEigenvalueMultiset (S : H →L[ℝ] H) : Multiset ℝ :=
  ∑ᶠ μ : {μ : ℝ // 0 < μ},
    Multiset.replicate (Module.finrank ℝ (Module.End.eigenspace S.toLinearMap μ.1)) μ.1
theorem posEigenvalueMultiset_def (S : H →L[ℝ] H) : posEigenvalueMultiset S =
    ∑ᶠ μ : {μ : ℝ // 0 < μ},
      Multiset.replicate (Module.finrank ℝ (Module.End.eigenspace S.toLinearMap μ.1)) μ.1 := by rfl
/-- Canonical nonincreasing `p`-tuple $\lambda_1(S) \ge \dots \ge \lambda_p(S)$ of top eigenvalues
of a rank-$\le p$ nonnegative-spectrum operator `S : H →L[ℝ] H`. -/
def finiteRankTopEigenvalues (p : ℕ) (S : H →L[ℝ] H) : Fin (Fintype.card (Fin p)) → ℝ :=
  let m := posEigenvalueMultiset S + Multiset.replicate (p - (posEigenvalueMultiset S).card) 0
  fun j ↦ (m.sort (· ≥ ·)).getD j.val 0
theorem finiteRankTopEigenvalues_def (p : ℕ) (S : H →L[ℝ] H) (j : Fin (Fintype.card (Fin p))) :
    finiteRankTopEigenvalues p S j = ((posEigenvalueMultiset S +
      Multiset.replicate (p - (posEigenvalueMultiset S).card) 0).sort (· ≥ ·)).getD j.val 0 := by
  rfl
end InnerProduct

section Hilbert
variable {p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Coordinate formula $(T^*(w) f)_i = \langle f, \phi_i \rangle$ for the Hilbert-space adjoint. -/
@[simp] theorem featureSynthesis_adjoint_apply (φ : Fin p → H) (f : H) (i : Fin p) :
    ((featureSynthesis φ).adjoint f).ofLp i = ⟪f, φ i⟫_ℝ := by
  have h : ⟪(featureSynthesis φ).adjoint f, EuclideanSpace.single i 1⟫_ℝ =
      ((featureSynthesis φ).adjoint f).ofLp i := by simp [EuclideanSpace.inner_single_right]
  rw [← h, ContinuousLinearMap.adjoint_inner_left, featureSynthesis_single, one_smul]
/-- `featureGramMatrix φ` represents `T^*(w) ∘ T(w)` on `EuclideanSpace ℝ (Fin p)`. -/
theorem toEuclideanCLM_featureGramMatrix (φ : Fin p → H) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (featureGramMatrix φ) =
      (featureSynthesis φ).adjoint ∘L featureSynthesis φ := by
  ext v i; simp [Matrix.mulVec, dotProduct, real_inner_comm, mul_comm]

/-- Kernel integral operator $\mathcal{K}_\infty(w) = T(w) T^*(w) : H \to H$. -/
def kernelIntegralOp (φ : Fin p → H) : H →L[ℝ] H :=
  featureSynthesis φ ∘L (featureSynthesis φ).adjoint
theorem kernelIntegralOp_def (φ : Fin p → H) :
    kernelIntegralOp φ = featureSynthesis φ ∘L (featureSynthesis φ).adjoint := by rfl
@[simp] theorem kernelIntegralOp_apply (φ : Fin p → H) (f : H) :
    kernelIntegralOp φ f = ∑ i : Fin p, ⟪f, φ i⟫_ℝ • φ i := by simp [kernelIntegralOp_def]
/-- Quadratic form identity $\langle f, \mathcal{K}_\infty(w) f \rangle = \|T^*(w) f\|_2^2$. -/
theorem inner_kernelIntegralOp_self_eq_norm_sq (φ : Fin p → H) (f : H) :
    ⟪f, kernelIntegralOp φ f⟫_ℝ = ‖(featureSynthesis φ).adjoint f‖ ^ 2 := by
  rw [kernelIntegralOp_def, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- Hermitian square $\mathcal{A} = \mathcal{D}^* \mathcal{D} : H \to H$ of `D`. -/
def hermitianSquareOp (D : H →L[ℝ] H) : H →L[ℝ] H := D.adjoint ∘L D
theorem hermitianSquareOp_def (D : H →L[ℝ] H) : hermitianSquareOp D = D.adjoint ∘L D := by rfl
/-- Operator factorization $G_\infty(w) = T^*(w) \mathcal{A} T(w)$. -/
theorem toEuclideanCLM_opPopGN (D : H →L[ℝ] H) (φ : Fin p → H) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (opPopGN D φ) =
      (featureSynthesis φ).adjoint ∘L hermitianSquareOp D ∘L featureSynthesis φ := by
  ext v i; simp [Matrix.mulVec, dotProduct, hermitianSquareOp_def,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm, mul_comm]
/-- Matrix form of $G_\infty(w) = T^*(w) \mathcal{A} T(w)$ in the standard orthonormal basis. -/
theorem opPopGN_eq_toMatrix (D : H →L[ℝ] H) (φ : Fin p → H) :
    opPopGN D φ = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
      (((featureSynthesis φ).adjoint ∘L hermitianSquareOp D ∘L
        featureSynthesis φ).toLinearMap) := by
  ext i j; simp [LinearMap.toMatrix_apply, hermitianSquareOp_def,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- For positive-semidefinite `M`, `finiteRankTopEigenvalues p (toEuclideanCLM M)` equals
`hM.isHermitian.eigenvalues₀`. -/
theorem finiteRankTopEigenvalues_toEuclideanCLM_eq_eigenvalues₀
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) (j : Fin (Fintype.card (Fin p))) :
    finiteRankTopEigenvalues p (Matrix.toEuclideanCLM (𝕜 := ℝ) M) j =
      hM.isHermitian.eigenvalues₀ j := by
  classical
  let ev := hM.isHermitian.eigenvalues₀
  have hsymm : M.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  have hfinrank : ∀ μ : ℝ, Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap μ) =
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin p)) ↦ ev i = μ).card := fun μ ↦ by
    have hcoe : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap = M.toEuclideanLin := by
      ext v k; simp [Matrix.toEuclideanCLM_apply]
    rw [hcoe]; exact (hsymm.card_filter_eigenvalues_eq finrank_euclideanSpace μ).symm
  let Spos : Finset (Fin (Fintype.card (Fin p))) := Finset.univ.filter fun i ↦ 0 < ev i
  let Sval : Finset {μ : ℝ // 0 < μ} := Spos.attach.image fun i ↦
    ⟨ev i.1, by have hi := i.2; simp only [Spos, Finset.mem_filter] at hi; exact hi.2⟩
  have hsupp : Function.support
      (fun μ : {μ : ℝ // 0 < μ} ↦ Multiset.replicate (Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap μ.1)) μ.1) ⊆
      (Sval : Set {μ : ℝ // 0 < μ}) := fun μ hμ ↦ by
    have hcard : 0 < (Finset.univ.filter fun i ↦ ev i = μ.1).card := by
      rw [Function.mem_support, ne_eq, hfinrank μ.1] at hμ
      exact Nat.pos_of_ne_zero fun h0 ↦ hμ (by simp [h0])
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
    have hi_eq : ev i = μ.1 := (Finset.mem_filter.mp hi).2
    exact Finset.mem_coe.mpr <| Finset.mem_image.mpr
      ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_eq ▸ μ.2⟩⟩,
        Finset.mem_attach _ _, Subtype.ext hi_eq⟩
  have hpos_mset : posEigenvalueMultiset (Matrix.toEuclideanCLM (𝕜 := ℝ) M) = Spos.val.map ev := by
    rw [posEigenvalueMultiset_def, finsum_eq_sum_of_support_subset _ hsupp]; simp_rw [hfinrank]
    ext a; rw [Multiset.count_sum', Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
    by_cases ha : ∃ h : 0 < a, (⟨a, h⟩ : {μ : ℝ // 0 < μ}) ∈ Sval
    · obtain ⟨ha_pos, ha_mem⟩ := ha; rw [Finset.sum_eq_single ⟨a, ha_pos⟩]
      · simp only [Multiset.count_replicate_self]
        congr 1; ext i; simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨h.symm ▸ ha_pos, h.symm⟩, fun h ↦ h.2.symm⟩
      · intro b _ hba; have hval : a ≠ b.1 := fun h ↦ hba (Subtype.ext h.symm)
        simp [Multiset.mem_replicate, hval]
      · intro hna; exact absurd ha_mem hna
    · rw [Finset.sum_eq_zero]
      · symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i hi hia
        have hi_pos : 0 < ev i := by simp only [Spos, Finset.mem_filter] at hi; exact hi.2
        exact ha ⟨hia ▸ hi_pos,
          Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, Subtype.ext hia.symm⟩⟩
      · intro ⟨bval, hbpos⟩ hb
        have hval : a ≠ bval := fun h ↦ ha ⟨h ▸ hbpos, by subst h; exact hb⟩
        simp [Multiset.mem_replicate, hval]
  have hfull_mset : posEigenvalueMultiset (Matrix.toEuclideanCLM (𝕜 := ℝ) M) +
      Multiset.replicate (p - (posEigenvalueMultiset (Matrix.toEuclideanCLM (𝕜 := ℝ) M)).card) 0 =
      Multiset.map ev Finset.univ.val := by
    rw [hpos_mset, Multiset.card_map, ← Finset.card_def]
    let Szero : Finset (Fin (Fintype.card (Fin p))) := Finset.univ.filter fun i ↦ ¬ 0 < ev i
    have hpart : Spos ∪ Szero = Finset.univ := by
      ext i; simp only [Spos, Szero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    have hdisj : Disjoint Spos Szero := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Spos, Szero, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    have hcard_zero : p - Spos.card = Szero.card := by
      have htot := (Finset.card_union_of_disjoint hdisj).symm; rw [hpart, Finset.card_univ] at htot
      have hc : Fintype.card (Fin (Fintype.card (Fin p))) = p := by simp
      omega
    have hmap_zero : Multiset.replicate Szero.card (0 : ℝ) = Szero.val.map ev := by
      symm; rw [Finset.card_def, ← Multiset.map_const' Szero.val (0 : ℝ)]
      exact Multiset.map_congr rfl fun i hi ↦ by
        have hi_mem : i ∈ Szero := Finset.mem_val.mp hi
        have hi' : ¬ 0 < ev i := by simp only [Szero, Finset.mem_filter] at hi_mem; exact hi_mem.2
        exact le_antisymm (not_lt.mp hi') (hM.eigenvalues₀_nonneg i)
    rw [hcard_zero, hmap_zero, ← Multiset.map_add, ← Finset.disjUnion_val Spos Szero hdisj,
      Finset.disjUnion_eq_union, hpart]
  have hsort : (Multiset.map ev Finset.univ.val).sort (· ≥ ·) = List.ofFn ev := by
    rw [Fin.univ_val_map, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise
      ((List.sortedGE_iff_pairwise.mp hM.isHermitian.eigenvalues₀_antitone.sortedGE_ofFn).imp
        fun h ↦ decide_eq_true h)
  have hj : j.val < p := by simpa using j.isLt
  rw [finiteRankTopEigenvalues_def, hfull_mset, hsort]; simp [hj, ev]

/-- When `featureGramMatrix φ` is invertible, `featureSynthesis φ` is injective. -/
theorem featureSynthesis_injective_of_isUnit_gram {φ : Fin p → H}
    (hA : IsUnit (featureGramMatrix φ)) : Function.Injective (featureSynthesis φ) := by
  intro u v huv
  have hdet : (featureGramMatrix φ).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp hA |>.ne_zero
  have hclm : ((featureGramMatrix φ).toEuclideanCLE hdet) u =
      ((featureGramMatrix φ).toEuclideanCLE hdet) v := by
    rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply, ← Matrix.toEuclideanCLM_apply,
      ← Matrix.toEuclideanCLM_apply, toEuclideanCLM_featureGramMatrix]; simp [huv]
  exact ((featureGramMatrix φ).toEuclideanCLE hdet).injective hclm
/-- When `featureGramMatrix φ` is invertible, $\mathcal{H}(w) = \mathrm{range}(T(w))$ has
dimension `p`. -/
theorem finrank_range_featureSynthesis_of_isUnit_gram {φ : Fin p → H}
    (hA : IsUnit (featureGramMatrix φ)) :
    Module.finrank ℝ (LinearMap.range (featureSynthesis φ).toLinearMap) = p := by
  rw [LinearMap.finrank_range_of_inj (featureSynthesis_injective_of_isUnit_gram hA),
    finrank_euclideanSpace, Fintype.card_fin]
/-- Restricting $T^*(w)$ to $\mathcal{H}(w) = \mathrm{range}(T(w))$ yields a linear equivalence
onto `EuclideanSpace ℝ (Fin p)` when `featureGramMatrix φ` is invertible. -/
def featureAdjointRangeEquiv {φ : Fin p → H} (hA : IsUnit (featureGramMatrix φ)) :
    LinearMap.range (featureSynthesis φ).toLinearMap ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
  have hdet : (featureGramMatrix φ).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp hA |>.ne_zero
  let Acle := (featureGramMatrix φ).toEuclideanCLE hdet
  { toFun := fun f ↦ (featureSynthesis φ).adjoint f.1
    map_add' := fun f g ↦ map_add _ f.1 g.1, map_smul' := fun c f ↦ map_smul _ c f.1
    invFun := fun v ↦ ⟨featureSynthesis φ (Acle.symm v), Acle.symm v, rfl⟩
    left_inv := fun ⟨_, u, rfl⟩ ↦ Subtype.ext <| by
      have hTu : (featureSynthesis φ).adjoint (featureSynthesis φ u) = Acle u := by
        rw [Acle |> fun _ ↦ Matrix.toEuclideanCLE_apply _ hdet u, ← Matrix.toEuclideanCLM_apply,
          toEuclideanCLM_featureGramMatrix]; rfl
      simp only [ContinuousLinearMap.coe_coe]; rw [hTu, Acle.symm_apply_apply]
    right_inv := fun v ↦ by
      have hTv : (featureSynthesis φ).adjoint (featureSynthesis φ (Acle.symm v)) =
          Acle (Acle.symm v) := by
        rw [Acle |> fun _ ↦ Matrix.toEuclideanCLE_apply _ hdet (Acle.symm v),
          ← Matrix.toEuclideanCLM_apply, toEuclideanCLM_featureGramMatrix]; rfl
      dsimp only; rw [hTv, Acle.apply_symm_apply] }
/-- Under `IsUnit (featureGramMatrix φ)`, the kernel of `hermitianSquareOp D ∘L kernelIntegralOp φ`
restricted to $\mathcal{H}(w)$ has the same dimension as `ker (opPopGN D φ)`. -/
theorem finrank_ker_hermitianSquareOp_comp_kernelIntegralOp_restrict (D : H →L[ℝ] H)
    {φ : Fin p → H} (hA : IsUnit (featureGramMatrix φ)) :
    Module.finrank ℝ (LinearMap.ker
        ((hermitianSquareOp D ∘L kernelIntegralOp φ).toLinearMap.comp
          (LinearMap.range (featureSynthesis φ).toLinearMap).subtype)) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (opPopGN D φ))) := by
  let S := (hermitianSquareOp D ∘L kernelIntegralOp φ).toLinearMap
  let M := Matrix.toEuclideanLin (opPopGN D φ); let e := featureAdjointRangeEquiv hA
  have hker : LinearMap.ker (S.comp (LinearMap.range (featureSynthesis φ).toLinearMap).subtype) =
      (LinearMap.ker M).map (e.symm : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] _) := by
    ext f; simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨fun hSf ↦ ⟨e f, ?_, e.symm_apply_apply f⟩, fun ⟨v, hv, hfv⟩ ↦ ?_⟩
    · change M ((featureSynthesis φ).adjoint f.1) = 0
      rw [← Matrix.toEuclideanCLM_apply, toEuclideanCLM_opPopGN]
      exact (congrArg (featureSynthesis φ).adjoint hSf).trans (map_zero _)
    · have hef : e f = v := by rw [← hfv, e.apply_symm_apply]
      have hMv : (Matrix.toEuclideanCLM (𝕜 := ℝ) (opPopGN D φ)) ((featureSynthesis φ).adjoint f.1) =
          0 := by rw [Matrix.toEuclideanCLM_apply]; exact hef ▸ hv
      have hnorm : ‖D (featureSynthesis φ ((featureSynthesis φ).adjoint f.1))‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.adjoint_inner_right]
        change ⟪(featureSynthesis φ).adjoint f.1,
          ((featureSynthesis φ).adjoint ∘L hermitianSquareOp D ∘L featureSynthesis φ)
            ((featureSynthesis φ).adjoint f.1)⟫_ℝ = 0
        rw [← toEuclideanCLM_opPopGN, hMv, inner_zero_right]
      have hD0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
      change D.adjoint (D (featureSynthesis φ ((featureSynthesis φ).adjoint f.1))) = 0
      rw [hD0, map_zero]
  rw [hker, LinearEquiv.finrank_map_eq]

/-- For `μ ≠ 0`, the geometric multiplicity of `μ` for `hermitianSquareOp D ∘L kernelIntegralOp φ`
equals its geometric multiplicity for `opPopGN D φ`. -/
theorem opPopGN_eigenspace_finrank_eq (D : H →L[ℝ] H) (φ : Fin p → H) {μ : ℝ} (hμ : μ ≠ 0) :
    Module.finrank ℝ
        (Module.End.eigenspace ((hermitianSquareOp D ∘L kernelIntegralOp φ).toLinearMap) μ) =
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (opPopGN D φ)) μ) := by
  have h1 : (hermitianSquareOp D ∘L kernelIntegralOp φ).toLinearMap =
      ((hermitianSquareOp D ∘L featureSynthesis φ).toLinearMap) ∘ₗ
        (featureSynthesis φ).adjoint.toLinearMap := by ext x; simp [kernelIntegralOp_def]
  have h2 : Matrix.toEuclideanLin (opPopGN D φ) =
      (featureSynthesis φ).adjoint.toLinearMap ∘ₗ
        ((hermitianSquareOp D ∘L featureSynthesis φ).toLinearMap) := by
    ext v k; simpa [Matrix.toEuclideanCLM_apply] using
      congrArg (fun L ↦ (L v).ofLp k) (toEuclideanCLM_opPopGN D φ)
  rw [h1, h2]
  exact Module.End.finrank_eigenspace_comp_comm (featureSynthesis φ).adjoint.toLinearMap
    (hermitianSquareOp D ∘L featureSynthesis φ).toLinearMap (Ne.isUnit hμ)
/-- `hermitianSquareOp D ∘L kernelIntegralOp φ` has no negative real eigenvalues. -/
theorem hermitianSquareOp_comp_kernelIntegralOp_not_hasEigenvalue_of_neg
    (D : H →L[ℝ] H) (φ : Fin p → H) {μ : ℝ} (hμ : μ < 0) :
    ¬ Module.End.HasEigenvalue ((hermitianSquareOp D ∘L kernelIntegralOp φ).toLinearMap) μ := by
  intro hEig
  obtain ⟨x, hx_mem, hx_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hEig)
  rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe] at hx_mem
  let v := (featureSynthesis φ).adjoint x
  have hv_eig : Matrix.toEuclideanLin (opPopGN D φ) v = μ • v := by
    have hclm := congrArg (featureSynthesis φ).adjoint hx_mem
    have hlhs : (featureSynthesis φ).adjoint ((hermitianSquareOp D ∘L kernelIntegralOp φ) x) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (opPopGN D φ) v := by
      rw [toEuclideanCLM_opPopGN, kernelIntegralOp_def]; rfl
    rwa [map_smul, hlhs, Matrix.toEuclideanCLM_apply] at hclm
  have hv_ne : v ≠ 0 := fun hv0 ↦ hx_ne <| (smul_eq_zero.mp (by
    simpa [kernelIntegralOp_def, v, hv0] using hx_mem.symm)).resolve_left hμ.ne
  have hpsd : 0 ≤ ⟪v, Matrix.toEuclideanLin (opPopGN D φ) v⟫_ℝ := by
    have hnn := (opPopGN_posSemidef D φ).dotProduct_mulVec_nonneg v.ofLp
    rw [dotProduct_comm] at hnn
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply] using hnn
  rw [hv_eig, real_inner_smul_right] at hpsd; nlinarith [real_inner_self_pos.mpr hv_ne]
/-- For `μ ≠ 0` and `1 ≤ k`, `genEigenspace` of `hermitianSquareOp D ∘L kernelIntegralOp φ` equals
its ordinary `eigenspace`. -/
theorem hermitianSquareOp_comp_kernelIntegralOp_genEigenspace_eq
    (D : H →L[ℝ] H) (φ : Fin p → H) {μ : ℝ} (hμ : μ ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    Module.End.genEigenspace ((hermitianSquareOp D ∘L kernelIntegralOp φ).toLinearMap) μ k =
      Module.End.eigenspace ((hermitianSquareOp D ∘L kernelIntegralOp φ).toLinearMap) μ := by
  let S := (hermitianSquareOp D ∘L kernelIntegralOp φ).toLinearMap
  let M := Matrix.toEuclideanLin (opPopGN D φ)
  have hsymm : M.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (opPopGN_isHermitian D φ)
  have hinter : ∀ u : H, (featureSynthesis φ).adjoint (S u) = M ((featureSynthesis φ).adjoint u) :=
    fun u ↦ by rw [← Matrix.toEuclideanCLM_apply, toEuclideanCLM_opPopGN]; rfl
  have hstep : ∀ z : H, (S - μ • 1) ((S - μ • 1) z) = 0 → (S - μ • 1) z = 0 := fun z hz ↦ by
    let y := (S - μ • 1) z; have hy : (S - μ • 1) y = 0 := hz
    have hTy : (M - μ • 1) ((featureSynthesis φ).adjoint y) = 0 := by
      simpa [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, hinter] using
        congrArg (featureSynthesis φ).adjoint hy
    have hTz : (M - μ • 1) ((featureSynthesis φ).adjoint z) = (featureSynthesis φ).adjoint y := by
      simp [y, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, hinter]
    have hsym_sub : (M - μ • 1).IsSymmetric := fun a b ↦ by
      simp [LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, hsymm a b]
    have hnorm : ‖(featureSynthesis φ).adjoint y‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← hTz, hsym_sub, hTz, hTy, inner_zero_right]
    have hTy0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hSy0 : S y = 0 := by simp [S, kernelIntegralOp_def, hTy0]
    have hSy : S y = μ • y := sub_eq_zero.mp (by
      simpa [LinearMap.sub_apply, LinearMap.smul_apply] using hy)
    exact (smul_eq_zero.mp (hSy.symm.trans hSy0)).resolve_left hμ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    refine le_antisymm (fun z hz ↦ ?_)
      ((Module.End.genEigenspace S μ).monotone (by exact_mod_cast Nat.le_add_right 1 (m + 1)))
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hz
    have hmem : (S - μ • 1) z ∈ Module.End.eigenspace S μ := by
      rw [← ih (Nat.le_add_right 1 m), Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
      have hexp : 1 + (m + 1) = (1 + m) + 1 := by omega
      rw [hexp, pow_succ] at hz; exact hz
    rw [Module.End.mem_eigenspace_iff] at hmem ⊢
    have h2 : (S - μ • 1) ((S - μ • 1) z) = 0 := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero]; exact hmem
    have h1 := hstep z h2
    rwa [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at h1

/-- The sorted eigenvalues of `opPopGN D φ` equal `finiteRankTopEigenvalues p` of
`hermitianSquareOp D ∘L kernelIntegralOp φ` for all `j`. -/
theorem opPopGN_eigenvalues₀_eq (D : H →L[ℝ] H) (φ : Fin p → H) (j : Fin (Fintype.card (Fin p))) :
    (opPopGN_isHermitian D φ).eigenvalues₀ j =
      finiteRankTopEigenvalues p (hermitianSquareOp D ∘L kernelIntegralOp φ) j := by
  rw [← finiteRankTopEigenvalues_toEuclideanCLM_eq_eigenvalues₀ (opPopGN_posSemidef D φ) j]
  have hmset : posEigenvalueMultiset (Matrix.toEuclideanCLM (𝕜 := ℝ) (opPopGN D φ)) =
      posEigenvalueMultiset (hermitianSquareOp D ∘L kernelIntegralOp φ) := by
    rw [posEigenvalueMultiset_def, posEigenvalueMultiset_def]; refine finsum_congr fun μ ↦ ?_
    have hcoe : (Matrix.toEuclideanCLM (𝕜 := ℝ) (opPopGN D φ)).toLinearMap =
        Matrix.toEuclideanLin (opPopGN D φ) := by ext v k; simp [Matrix.toEuclideanCLM_apply]
    rw [hcoe, opPopGN_eigenspace_finrank_eq D φ μ.2.ne']
  simp only [finiteRankTopEigenvalues_def, hmset]
/-- Spectral correspondence for `opPopGN D φ` under `IsUnit (featureGramMatrix φ)`: injectivity and
dimension `p` of $\mathcal{H}(w)$, matching kernel dimension on $\mathcal{H}(w)$,
$\mathcal{K}_\infty$-metric quadratic-form intertwining, and
$\lambda_j(G_\infty(w)) = \lambda_j(\mathcal{A} \circ \mathcal{K}_\infty(w))$ for all $j$. -/
theorem opPopGN_spectrum_of_isUnit_featureGramMatrix (D : H →L[ℝ] H) (φ : Fin p → H)
    (hA : IsUnit (featureGramMatrix φ)) :
    Function.Injective (featureSynthesis φ) ∧
      Module.finrank ℝ (LinearMap.range (featureSynthesis φ).toLinearMap) = p ∧
      Module.finrank ℝ (LinearMap.ker
          ((hermitianSquareOp D ∘L kernelIntegralOp φ).toLinearMap.comp
            (LinearMap.range (featureSynthesis φ).toLinearMap).subtype)) =
        Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (opPopGN D φ))) ∧
      (∀ f : LinearMap.range (featureSynthesis φ).toLinearMap,
        ⟪(f : H), kernelIntegralOp φ f⟫_ℝ = ‖featureAdjointRangeEquiv hA f‖ ^ 2 ∧
        ⟪(f : H), kernelIntegralOp φ ((hermitianSquareOp D ∘L kernelIntegralOp φ) f)⟫_ℝ =
          ⟪featureAdjointRangeEquiv hA f,
            Matrix.toEuclideanLin (opPopGN D φ) (featureAdjointRangeEquiv hA f)⟫_ℝ) ∧
      (∀ j : Fin (Fintype.card (Fin p)),
        (opPopGN_isHermitian D φ).eigenvalues₀ j =
          finiteRankTopEigenvalues p (hermitianSquareOp D ∘L kernelIntegralOp φ) j) := by
  refine ⟨featureSynthesis_injective_of_isUnit_gram hA,
    finrank_range_featureSynthesis_of_isUnit_gram hA,
    finrank_ker_hermitianSquareOp_comp_kernelIntegralOp_restrict D hA,
    fun f ↦ ?_, opPopGN_eigenvalues₀_eq D φ⟩
  have hf : featureAdjointRangeEquiv hA f = (featureSynthesis φ).adjoint f.1 := rfl
  refine ⟨by rw [hf, inner_kernelIntegralOp_self_eq_norm_sq], ?_⟩
  nth_rw 1 [kernelIntegralOp_def]
  rw [hf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have hrhs : (featureSynthesis φ).adjoint ((hermitianSquareOp D ∘L kernelIntegralOp φ) f.1) =
      Matrix.toEuclideanLin (opPopGN D φ) ((featureSynthesis φ).adjoint f.1) := by
    rw [← Matrix.toEuclideanCLM_apply, toEuclideanCLM_opPopGN]; rfl
  rw [hrhs]
end Hilbert

section L2Specialization
variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (D : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (φ : Fin p → Lp ℝ 2 μ) (dGradU : Ω → Fin p → ℝ)
/-- Specialization to $L^2(\Omega, \mu)$: when `D (φ i)` is represented a.e. by `x ↦ dGradU x i`,
`populationResGN μ dGradU` coincides with `opPopGN D φ`. -/
theorem populationResGN_eq_opPopGN_of_ae_eq
    (hd : ∀ i : Fin p, ∀ᵐ x ∂μ, (D (φ i) : Ω → ℝ) x = dGradU x i) :
    populationResGN μ dGradU = opPopGN D φ := by
  ext i j; rw [populationResGN_apply, opPopGN_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hd i, hd j] with x hxi hxj; simp [hxi, hxj, mul_comm]
/-- Specialization to $L^2(\Omega, \mu)$ via `MemLp.toLp`. -/
theorem populationResGN_eq_opPopGN_toLp (hMem : ∀ i : Fin p, MemLp (fun x ↦ dGradU x i) 2 μ)
    (hd : ∀ i : Fin p, D (φ i) = (hMem i).toLp (fun x ↦ dGradU x i)) :
    populationResGN μ dGradU = opPopGN D φ :=
  populationResGN_eq_opPopGN_of_ae_eq μ D φ dGradU fun i ↦ hd i ▸ (hMem i).coeFn_toLp
/-- $L^2(\Omega, \mu)$ specialization of the population Gauss-Newton eigenvalue identity. -/
theorem populationResGN_eigenvalues₀_eq_of_ae_eq
    (hd : ∀ i : Fin p, ∀ᵐ x ∂μ, (D (φ i) : Ω → ℝ) x = dGradU x i)
    (hH : (populationResGN μ dGradU).IsHermitian :=
      populationResGN_eq_opPopGN_of_ae_eq μ D φ dGradU hd ▸ opPopGN_isHermitian D φ)
    (j : Fin (Fintype.card (Fin p))) :
    hH.eigenvalues₀ j =
      finiteRankTopEigenvalues p (hermitianSquareOp D ∘L kernelIntegralOp φ) j := by
  have heq := populationResGN_eq_opPopGN_of_ae_eq μ D φ dGradU hd
  rw [eigenvalues₀_congr heq hH (opPopGN_isHermitian D φ), opPopGN_eigenvalues₀_eq]
end L2Specialization
end PopulationSpectrum
end Papers.arxiv_2402_01868
