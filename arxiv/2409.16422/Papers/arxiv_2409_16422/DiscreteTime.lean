module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Shoji, Kenta Suzuki, Leo Kozachkov,
   "Is All Learning (Natural) Gradient Descent?", arXiv:2409.16422 (v1),
   https://arxiv.org/abs/2409.16422. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2409_16422.ContinuousTime

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Discrete-Time and Stochastic Learning Rules as Natural Gradient Descent

This module formalizes Section 2.2 ("Discrete-Time Learning Rules") of Shoji, Suzuki, and
Kozachkov (*Is All Learning (Natural) Gradient Descent?*, `arXiv:2409.16422v1`), covering
the Euclidean Hessian matrix of a scalar loss, multivariable Taylor's theorem with Lagrange
remainder, discrete gradients (including the canonical segment-integral discrete gradient),
discrete-time positive-definite metrics, the small learning-rate regime via the Hessian discrete
gradient (both convex and non-convex Weyl step-size regimes), the zero learning-rate limit
$\eta \to 0$, and stochastic discrete-time learning rules.

## Main declarations

- **Hessian matrix**: `hessianMatrix`, `hessianMatrix_def`, `hessianMatrix_apply`,
  `toEuclideanLin_hessianMatrix`, `inner_toEuclideanLin_hessianMatrix`, `isSymm_hessianMatrix`,
  `isHermitian_hessianMatrix`, `continuous_hessianMatrix`.
- **Multivariable Taylor's theorem**: `exists_taylor_hessian_eq`.
- **Discrete gradients**: `IsDiscreteGradient`, `isDiscreteGradient_def`,
  `isDiscreteGradient_iff`, `IsDiscreteGradient.inner_sub_eq_endpoints`,
  `avgDiscreteGradient`, `avgDiscreteGradient_def`, `avgDiscreteGradient_self`,
  `isDiscreteGradient_avgDiscreteGradient`.
- **Discrete-time metrics**: `inner_neg_discreteGrad_pos`, `posDef_discreteMetricFromBasis`,
  `discrete_step_eq_neg_inv_metricFromBasis`, `exists_posDef_discrete_metric`.
- **Small learning-rate regime**: `hessianDiscreteGradient`, `hessianDiscreteGradient_def`,
  `hessianDiscreteGradient_self`, `inner_sub_hessianDiscreteGradient_eq`,
  `add_smul_hessian_toEuclideanLin_step`, `posDef_add_smul_hessian_of_posSemidef`,
  `discrete_step_eq_neg_inv_add_smul_hessian_of_posSemidef`,
  `posDef_add_smul_hessian_of_lt_minEigenvalue_div`,
  `discrete_step_eq_neg_inv_add_smul_hessian_of_lt_minEigenvalue_div`,
  `exists_pos_forall_Ioo_discrete_naturalGradient`.
- **Zero learning-rate limit**: `tendsto_smul_hessian_zero`, `tendsto_yBar_zero`,
  `tendsto_gammaMetric_yBar_zero`, `tendsto_gammaMetric_add_smul_hessian_zero`,
  `tendsto_inv_gammaMetric_add_smul_hessian_zero`, `tendsto_discrete_naturalGradient_zero`.
- **Stochastic learning rules**: `smul_integral_update_eq`, `integral_loss_sub_eq_neg_mul`,
  `stochasticMetric`, `stochasticMetric_def`, `stochasticMetric_zero_left`,
  `isSymm_stochasticMetric`, `isHermitian_stochasticMetric`,
  `toEuclideanLin_stochasticMetric_expected`, `expected_update_eq_neg_inv_stochasticMetric`,
  `exists_pos_forall_Ioo_stochastic_posDef`,
  `exists_pos_forall_Ioo_stochastic_posDef_of_inner_pos`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.16422v1`), Section 2.2
(lines 263–364):
- Theorem 1 (`\eqref{eq: Taylors_Theorem}`, lines 271–275): `hessianMatrix`,
  `exists_taylor_hessian_eq`.
- Definition 1 (`\eqref{eq: discrete_gradient}`, lines 278–288): `IsDiscreteGradient`,
  `isDiscreteGradient_iff`, `IsDiscreteGradient.inner_sub_eq_endpoints`, `avgDiscreteGradient`,
  `isDiscreteGradient_avgDiscreteGradient`.
- Discrete-Time Metric (`\eqref{eq:bary-definition}`–`\eqref{eq:discrete_M_equation}`,
  lines 289–307): `inner_neg_discreteGrad_pos`, `posDef_discreteMetricFromBasis`,
  `discrete_step_eq_neg_inv_metricFromBasis`, `exists_posDef_discrete_metric`.
- Small Learning Rate Regime
  (`\eqref{eq: discrete_gradient_hessian}`–`\eqref{eq: discrete_time_natural_gradient}`,
  lines 308–335): `hessianDiscreteGradient`, `inner_sub_hessianDiscreteGradient_eq`,
  `add_smul_hessian_toEuclideanLin_step`, `posDef_add_smul_hessian_of_posSemidef`,
  `discrete_step_eq_neg_inv_add_smul_hessian_of_posSemidef`,
  `posDef_add_smul_hessian_of_lt_minEigenvalue_div`,
  `discrete_step_eq_neg_inv_add_smul_hessian_of_lt_minEigenvalue_div`,
  `exists_pos_forall_Ioo_discrete_naturalGradient`.
- Limit as Learning Rate Goes to Zero ($\eta \to 0$, lines 337–342): `tendsto_smul_hessian_zero`,
  `tendsto_yBar_zero`, `tendsto_gammaMetric_yBar_zero`,
  `tendsto_gammaMetric_add_smul_hessian_zero`, `tendsto_inv_gammaMetric_add_smul_hessian_zero`,
  `tendsto_discrete_naturalGradient_zero`.
- Stochastic Learning Rules (`\eqref{stochastic_metric}`–`\eqref{eq:stochastic_ngd}`,
  lines 343–364): `smul_integral_update_eq`, `integral_loss_sub_eq_neg_mul`, `stochasticMetric`,
  `toEuclideanLin_stochasticMetric_expected`, `expected_update_eq_neg_inv_stochasticMetric`,
  `exists_pos_forall_Ioo_stochastic_posDef`.

## Formalization Notes

- Section 2.2, Eq. `\eqref{eq:stochastic_ngd}` (line 361 of `arXiv:2409.16422v1`) writes
  $\langle g \rangle = M^{-1} \nabla \mathcal{L}(\theta_t)$ without a minus sign, whereas the
  preceding display (line 353) gives $\bar{M} \langle g \rangle = -\nabla \mathcal{L}(\theta_t) -
  \eta \langle H g \rangle$ and Eq. `\eqref{stochastic_metric}` defines
  $M = \bar{M} + \eta \langle H g \rangle \langle H g \rangle^\top / (\langle H g \rangle^\top
  \langle g \rangle)$, yielding $M \langle g \rangle = -\nabla \mathcal{L}(\theta_t)$ and hence
  $\langle g \rangle = -M^{-1} \nabla \mathcal{L}(\theta_t)$ (consistent with lines 269 and 333).
  Here `expected_update_eq_neg_inv_stochasticMetric` formalizes the corrected identity with the
  minus sign.
- In the non-convex small-$\eta$ analysis (lines 328–331 of `arXiv:2409.16422v1`), Weyl's
  inequality $\lambda_{\min}(\bar{M} + \eta H) \ge \lambda_{\min}(\bar{M}) - \eta h$ requires
  $\eta < \lambda_{\min}(\bar{M}) / h$ for positivity, whereas line 330 writes
  $\eta < h^{-1} (\|\bar{y}\| / \|g\|) \cos(\bar{\psi})$. Because
  $(\|\bar{y}\| / \|g\|) \cos(\bar{\psi})$ is an upper bound on $\lambda_{\min}(\bar{M})$ (line 231)
  and $\lambda_{\min}(\bar{M})$ in Eq. `\eqref{eq:Mbar-definition}` can be arbitrarily small
  depending on the basis $\{u_i\}$ of $g^\perp$, `posDef_add_smul_hessian_of_lt_minEigenvalue_div`
  uses the sharp threshold $\eta < \lambda_{\min}(\bar{M}) / h$.
- Line 325 of `arXiv:2409.16422v1` twice writes $\bar{M} + H$ in place of $\bar{M} + \eta H$;
  line 355 states that $\bar{M}$ already serves as a metric whenever
  $\langle H g \rangle^\top \langle g \rangle = 0$ (which requires $\langle H g \rangle = 0$ rather
  than mere orthogonality); and Eq. `\eqref{eq: discrete_gradient_hessian}` (line 311) depends on
  a Taylor remainder parameter $\lambda(x, x + p) \in (0, 1)$, so continuity in Definition 1
  holds when $\lambda$ can be chosen continuously.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_16422

/-! ### 1. Hessian Matrix of a Scalar Function -/

section Hessian

/-- The Euclidean Hessian matrix `(∇²L(z))_{i,j} = ⟪eᵢ, D(∇L)(z) eⱼ⟫` of a scalar function
`L : ℝ^D → ℝ` at `z ∈ ℝ^D`. -/
noncomputable def hessianMatrix {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦
    ⟪EuclideanSpace.single i 1, fderiv ℝ (gradient L) z (EuclideanSpace.single j 1)⟫_ℝ

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : EuclideanSpace ℝ (Fin D)) :
    hessianMatrix L z =
      Matrix.of fun i j ↦
        ⟪EuclideanSpace.single i 1, fderiv ℝ (gradient L) z (EuclideanSpace.single j 1)⟫_ℝ :=
  rfl

/-- Entrywise formula for `hessianMatrix`. -/
@[simp, grind =]
theorem hessianMatrix_apply {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : EuclideanSpace ℝ (Fin D)) (i j : Fin D) :
    hessianMatrix L z i j =
      ⟪EuclideanSpace.single i 1, fderiv ℝ (gradient L) z (EuclideanSpace.single j 1)⟫_ℝ :=
  rfl

/-- The Euclidean linear map of `hessianMatrix L z` agrees with the Fréchet derivative of
`gradient L` at `z`. -/
theorem toEuclideanLin_hessianMatrix {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (z v : EuclideanSpace ℝ (Fin D)) :
    (hessianMatrix L z).toEuclideanLin v = fderiv ℝ (gradient L) z v := by
  have hv : v = ∑ j : Fin D, v j • EuclideanSpace.single j 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin D) ℝ).sum_repr v).symm
  apply WithLp.ofLp_injective 2
  ext i
  have hcoord : (fderiv ℝ (gradient L) z v).ofLp i =
      ⟪EuclideanSpace.single i 1, fderiv ℝ (gradient L) z v⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  rw [hcoord]
  conv_rhs => rw [hv]
  rw [map_sum, inner_sum]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hessianMatrix_apply,
    map_smul, inner_smul_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Inner-product action of `hessianMatrix L z`: `⟪u, (∇²L(z)) v⟫ = ⟪u, D(∇L)(z) v⟫`. -/
theorem inner_toEuclideanLin_hessianMatrix {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (z u v : EuclideanSpace ℝ (Fin D)) :
    ⟪u, (hessianMatrix L z).toEuclideanLin v⟫_ℝ = ⟪u, fderiv ℝ (gradient L) z v⟫_ℝ := by
  rw [toEuclideanLin_hessianMatrix]

private lemma inner_fderiv_gradient_eq_fderiv_fderiv {D : ℕ}
    {L : EuclideanSpace ℝ (Fin D) → ℝ} {z : EuclideanSpace ℝ (Fin D)}
    (hL : ContDiffAt ℝ 2 L z) (u v : EuclideanSpace ℝ (Fin D)) :
    ⟪v, fderiv ℝ (gradient L) z u⟫_ℝ = fderiv ℝ (fderiv ℝ L) z u v := by
  let Φ : EuclideanSpace ℝ (Fin D) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin D)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).toContinuousLinearEquiv
      |>.toContinuousLinearMap
  have hgrad_diff : DifferentiableAt ℝ (gradient L) z :=
    (hL.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcomp : fderiv ℝ L = Φ ∘ gradient L := by
    ext y w
    simp [Φ, toDual_gradient]
  have hfderiv : fderiv ℝ (fderiv ℝ L) z = Φ.comp (fderiv ℝ (gradient L) z) := by
    rw [hcomp, fderiv_comp z Φ.differentiableAt hgrad_diff, Φ.fderiv]
  rw [hfderiv]
  simp only [ContinuousLinearMap.comp_apply, Φ, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.toDual_apply_apply]
  exact (real_inner_comm v _).symm

/-- For a twice continuously differentiable function `L` at `z`, `hessianMatrix L z` is
symmetric. -/
theorem isSymm_hessianMatrix {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    {z : EuclideanSpace ℝ (Fin D)} (hL : ContDiffAt ℝ 2 L z) :
    (hessianMatrix L z).IsSymm := by
  have hf : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ L y :=
    ((hL.of_le one_le_two).eventually (by simp)).mono fun _ hy ↦
      hy.differentiableAt one_ne_zero
  have hH : HasFDerivAt (gradient L) (fderiv ℝ (gradient L) z) z :=
    ((hL.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hsym := TauCeti.isSymmetric_of_hasFDerivAt_gradient hf hH
  ext i j
  simp only [Matrix.transpose_apply, hessianMatrix_apply]
  rw [real_inner_comm]
  exact hsym (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- For a twice continuously differentiable function `L` at `z`, `hessianMatrix L z` is
Hermitian. -/
theorem isHermitian_hessianMatrix {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    {z : EuclideanSpace ℝ (Fin D)} (hL : ContDiffAt ℝ 2 L z) :
    (hessianMatrix L z).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hessianMatrix hL)

/-- For `ContDiff ℝ 2 L`, `z ↦ hessianMatrix L z` is continuous on `EuclideanSpace ℝ (Fin D)`. -/
theorem continuous_hessianMatrix {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    (hL : ContDiff ℝ 2 L) :
    Continuous (hessianMatrix L) := by
  have hfd : Continuous (fderiv ℝ (gradient L)) :=
    (hL.gradient_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have heq : hessianMatrix L = fun z ↦
      Matrix.of fun i j ↦
        ⟪EuclideanSpace.single i 1, fderiv ℝ (gradient L) z (EuclideanSpace.single j 1)⟫_ℝ :=
    rfl
  rw [heq]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have happ : Continuous fun z ↦ fderiv ℝ (gradient L) z (EuclideanSpace.single j 1) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin D))
      (EuclideanSpace.single j 1)).continuous.comp hfd
  exact continuous_const.inner happ

end Hessian

/-! ### 2. Multivariable Taylor's Theorem -/

section TaylorTheorem

/-- **Multivariable Taylor's Theorem with Lagrange Remainder**: for `ContDiff ℝ 2 L` and
`x, p ∈ ℝ^D`, there exists `λ ∈ (0, 1)` such that
`L (x + p) = L x + ⟪p, ∇L(x)⟫ + (1 / 2) ⟪p, (∇²L(x + λ p)) p⟫`. -/
theorem exists_taylor_hessian_eq {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    (hL : ContDiff ℝ 2 L) (x p : EuclideanSpace ℝ (Fin D)) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      L (x + p) = L x + ⟪p, gradient L x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪p, (hessianMatrix L (x + lam • p)).toEuclideanLin p⟫_ℝ := by
  rcases eq_or_ne p 0 with rfl | hp
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp
  · let γ : ℝ → EuclideanSpace ℝ (Fin D) := fun t ↦ x + t • p
    let φ : ℝ → ℝ := L ∘ γ
    have hγ_smooth : ContDiff ℝ ⊤ γ :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ p t := fun t ↦ by
      dsimp only [γ]
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const p).const_add x
    have hγ_deriv_eq : deriv γ = fun _ ↦ p := funext fun t ↦ (hγ_deriv t).deriv
    have hγ_d2 : ∀ t : ℝ, iteratedDeriv 2 γ t = 0 := fun t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hγ_deriv_eq]
      simp
    have hφ_c2 : ContDiff ℝ 2 φ := hL.comp (hγ_smooth.of_le le_top)
    obtain ⟨lam, hlam_uIoo, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := 0) (x := 1) (n := 1) zero_ne_one
        hφ_c2.contDiffOn
    have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := by
      rwa [Set.uIoo_of_le zero_le_one] at hlam_uIoo
    have hpoly : taylorWithinEval φ 1 (Set.uIcc 0 1) 0 1 = φ 0 + deriv φ 0 * (1 - 0) := by
      rw [TauCeti.taylorWithinEval_uIcc_eq_univ zero_ne_one
        (hφ_c2.contDiffAt.of_le one_le_two),
        show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval,
        iteratedDerivWithin_univ, iteratedDeriv_one]
      simp [mul_comm]
    have hφ0 : φ 0 = L x := by simp [φ, γ]
    have hφ1 : φ 1 = L (x + p) := by simp [φ, γ]
    have hdφ0 : deriv φ 0 = ⟪p, gradient L x⟫_ℝ := by
      have hL_grad : HasGradientAt L (gradient L x) x :=
        (hL.contDiffAt.differentiableAt (by norm_num)).hasGradientAt
      have hcomp := hL_grad.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hγ_deriv 0) (by simp [γ])
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at hcomp
      exact hcomp.deriv
    have hd2φ : iteratedDeriv 2 φ lam =
        ⟪p, (hessianMatrix L (x + lam • p)).toEuclideanLin p⟫_ℝ := by
      have hcomp2 := TauCeti.iteratedDeriv_two_comp (f := L) (γ := γ) (t := lam)
        hL.contDiffAt (hγ_smooth.contDiffAt.of_le le_top)
      rw [hcomp2, hγ_d2 lam, map_zero, add_zero, hγ_deriv_eq]
      dsimp only [γ]
      rw [inner_toEuclideanLin_hessianMatrix,
        inner_fderiv_gradient_eq_fderiv_fderiv hL.contDiffAt p p]
    rw [hpoly, hφ0, hφ1, hdφ0, hd2φ] at hrem
    refine ⟨lam, hlam, ?_⟩
    have hrem' : L (x + p) - (L x + ⟪p, gradient L x⟫_ℝ) =
        ⟪p, (hessianMatrix L (x + lam • p)).toEuclideanLin p⟫_ℝ / 2 := by
      simpa only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, sub_zero, one_pow,
        mul_one] using hrem
    linarith

end TaylorTheorem

/-! ### 3. Discrete Gradients -/

section DiscreteGradient

/-- A continuous map `gradBar : ℝ^D × ℝ^D → ℝ^D` is a discrete gradient of `L : ℝ^D → ℝ` if
`⟪p, gradBar x (x + p)⟫ = L (x + p) - L x` for all `x, p` and `gradBar x x = ∇L(x)` for all `x`. -/
def IsDiscreteGradient {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (gradBar : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) :
    Prop :=
  Continuous (Function.uncurry gradBar) ∧
    (∀ x p, ⟪p, gradBar x (x + p)⟫_ℝ = L (x + p) - L x) ∧
    (∀ x, gradBar x x = gradient L x)

/-- Definitional unfolding of `IsDiscreteGradient`. -/
theorem isDiscreteGradient_def {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (gradBar : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) :
    IsDiscreteGradient L gradBar =
      (Continuous (Function.uncurry gradBar) ∧
        (∀ x p, ⟪p, gradBar x (x + p)⟫_ℝ = L (x + p) - L x) ∧
        (∀ x, gradBar x x = gradient L x)) :=
  rfl

/-- Characterization of `IsDiscreteGradient` by continuity, secant identity, and diagonal
consistency. -/
theorem isDiscreteGradient_iff {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (gradBar : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) :
    IsDiscreteGradient L gradBar ↔
      Continuous (Function.uncurry gradBar) ∧
        (∀ x p, ⟪p, gradBar x (x + p)⟫_ℝ = L (x + p) - L x) ∧
        (∀ x, gradBar x x = gradient L x) :=
  Iff.rfl

/-- Continuity projection of `IsDiscreteGradient`. -/
theorem IsDiscreteGradient.continuous {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    {gradBar : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (h : IsDiscreteGradient L gradBar) :
    Continuous (Function.uncurry gradBar) :=
  h.1

/-- Secant inner-product projection of `IsDiscreteGradient`. -/
theorem IsDiscreteGradient.inner_add_eq {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    {gradBar : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (h : IsDiscreteGradient L gradBar) (x p : EuclideanSpace ℝ (Fin D)) :
    ⟪p, gradBar x (x + p)⟫_ℝ = L (x + p) - L x :=
  h.2.1 x p

/-- Diagonal consistency projection of `IsDiscreteGradient`. -/
theorem IsDiscreteGradient.diag_eq {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    {gradBar : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (h : IsDiscreteGradient L gradBar) (x : EuclideanSpace ℝ (Fin D)) :
    gradBar x x = gradient L x :=
  h.2.2 x

/-- Endpoint secant identity `⟪y - x, gradBar x y⟫ = L y - L x` for any discrete gradient. -/
theorem IsDiscreteGradient.inner_sub_eq_endpoints {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    {gradBar : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (h : IsDiscreteGradient L gradBar) (x y : EuclideanSpace ℝ (Fin D)) :
    ⟪y - x, gradBar x y⟫_ℝ = L y - L x := by
  simpa only [add_sub_cancel] using h.inner_add_eq x (y - x)

/-- Canonical segment-integral discrete gradient `∫₀¹ ∇L(x + s (y - x)) ds`. -/
noncomputable def avgDiscreteGradient {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (x y : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  ∫ s in (0 : ℝ)..1, gradient L (x + s • (y - x))

/-- Definitional unfolding of `avgDiscreteGradient`. -/
theorem avgDiscreteGradient_def {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    avgDiscreteGradient L x y = ∫ s in (0 : ℝ)..1, gradient L (x + s • (y - x)) :=
  rfl

/-- Diagonal evaluation of `avgDiscreteGradient`. -/
@[simp, grind =]
theorem avgDiscreteGradient_self {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    avgDiscreteGradient L x x = gradient L x := by
  simp [avgDiscreteGradient_def]

/-- For any continuously differentiable scalar function `L : ℝ^D → ℝ`, the segment-integral
average gradient `avgDiscreteGradient L` is a discrete gradient of `L`. -/
theorem isDiscreteGradient_avgDiscreteGradient {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    (hL : ContDiff ℝ 1 L) :
    IsDiscreteGradient L (avgDiscreteGradient L) := by
  have hgrad_cont : Continuous (gradient L) :=
    (hL.gradient_right (m := 0) le_rfl).continuous
  refine ⟨?_, ?_, avgDiscreteGradient_self L⟩
  · have harg : Continuous
        (fun p : (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) × ℝ ↦
          p.1.1 + p.2 • (p.1.2 - p.1.1)) :=
      (continuous_fst.comp continuous_fst).add
        (continuous_snd.smul ((continuous_snd.comp continuous_fst).sub
          (continuous_fst.comp continuous_fst)))
    have hcd : ContDiff ℝ 0
        (fun p : (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) × ℝ ↦
          gradient L (p.1.1 + p.2 • (p.1.2 - p.1.1))) :=
      contDiff_zero.mpr (hgrad_cont.comp harg)
    exact contDiff_zero.mp (hcd.parametric_intervalIntegral (a := 0) (b := 1))
  · intro x p
    rw [avgDiscreteGradient_def, add_sub_cancel_left]
    have hint : IntervalIntegrable (fun s : ℝ ↦ gradient L (x + s • p))
        MeasureTheory.volume 0 1 :=
      (hgrad_cont.comp
        (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 1
    have hcomm := (innerSL ℝ p).intervalIntegral_comp_comm hint
    have hinner_eq : ⟪p, ∫ s in (0 : ℝ)..1, gradient L (x + s • p)⟫_ℝ =
        ∫ s in (0 : ℝ)..1, ⟪p, gradient L (x + s • p)⟫_ℝ := by
      simpa only [innerSL_apply_apply] using hcomm.symm
    rw [hinner_eq]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ L (x + t • p)) ⟪p, gradient L (x + s • p)⟫_ℝ s := by
      intro s _
      have hLs : HasGradientAt L (gradient L (x + s • p)) (x + s • p) :=
        (hL.contDiffAt.differentiableAt one_ne_zero).hasGradientAt
      have hseg : HasDerivAt (fun t : ℝ ↦ x + t • p) p s := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const p).const_add x
      have hc := hLs.hasFDerivAt.comp_hasDerivAt s hseg
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at hc
      exact hc
    have hint_real : IntervalIntegrable (fun s : ℝ ↦ ⟪p, gradient L (x + s • p)⟫_ℝ)
        MeasureTheory.volume 0 1 :=
      (continuous_const.inner (hgrad_cont.comp
        (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_real]
    simp

end DiscreteGradient

/-! ### 4. Discrete-Time Metric -/

section DiscreteMetric

private lemma inv_toEuclideanLin_of_posDef_of_eq {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.PosDef) {g y : EuclideanSpace ℝ (Fin D)} (h : M.toEuclideanLin g = y) :
    M⁻¹.toEuclideanLin y = g := by
  rw [← h]
  apply WithLp.ofLp_injective 2
  change M⁻¹ *ᵥ (M *ᵥ g.ofLp) = g.ofLp
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
    Matrix.one_mulVec]

/-- Strict loss decrease `L(θ_{t+1}) < L(θ_t)` along `θ_{t+1} = θ_t + η g` (`η > 0`) implies
positive inner product `⟪-gradBar(θ_t, θ_{t+1}), g⟫ > 0` for any discrete gradient `gradBar`. -/
theorem inner_neg_discreteGrad_pos {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    {gradBar : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {θ_t θ_next g : EuclideanSpace ℝ (Fin D)} {η : ℝ} (hη : 0 < η)
    (hstep : θ_next = θ_t + η • g) (hgrad : IsDiscreteGradient L gradBar)
    (hdec : L θ_next < L θ_t) :
    0 < ⟪-gradBar θ_t θ_next, g⟫_ℝ := by
  have hsec := hgrad.inner_sub_eq_endpoints θ_t θ_next
  have hdiff : θ_next - θ_t = η • g := by rw [hstep, add_sub_cancel_left]
  rw [hdiff, inner_smul_left, RCLike.conj_to_real] at hsec
  have hprod : 0 < η * ⟪-gradBar θ_t θ_next, g⟫_ℝ := by
    rw [inner_neg_left, real_inner_comm]
    linarith
  exact pos_of_mul_pos_right hprod hη.le

/-- Positive definiteness of the discrete-time metric
`MBar = metricFromBasis (-gradBar θ_t θ_next) g u` when `u` spans `g^⊥` and the step decreases
`L`. -/
theorem posDef_discreteMetricFromBasis {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    {gradBar : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {θ_t θ_next g : EuclideanSpace ℝ (Fin D)} {η : ℝ} (hη : 0 < η)
    (hstep : θ_next = θ_t + η • g) (hgrad : IsDiscreteGradient L gradBar)
    (hdec : L θ_next < L θ_t) {u : Fin (D - 1) → EuclideanSpace ℝ (Fin D)}
    (hspan : ∀ v, ⟪v, g⟫_ℝ = 0 → v ∈ Submodule.span ℝ (Set.range u)) :
    (metricFromBasis (-gradBar θ_t θ_next) g u).PosDef :=
  posDef_metricFromBasis (inner_neg_discreteGrad_pos hη hstep hgrad hdec) hspan

/-- Discrete-time natural gradient representation `θ_{t+1} = θ_t - η MBar⁻¹ gradBar(θ_t, θ_{t+1})`
using `MBar = metricFromBasis (-gradBar θ_t θ_next) g u`. -/
theorem discrete_step_eq_neg_inv_metricFromBasis {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    {gradBar : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {θ_t θ_next g : EuclideanSpace ℝ (Fin D)} {η : ℝ} (hη : 0 < η)
    (hstep : θ_next = θ_t + η • g) (hgrad : IsDiscreteGradient L gradBar)
    (hdec : L θ_next < L θ_t) {u : Fin (D - 1) → EuclideanSpace ℝ (Fin D)}
    (hu : ∀ i, ⟪u i, g⟫_ℝ = 0)
    (hspan : ∀ v, ⟪v, g⟫_ℝ = 0 → v ∈ Submodule.span ℝ (Set.range u)) :
    θ_next =
      θ_t - η • ((metricFromBasis (-gradBar θ_t θ_next) g u)⁻¹.toEuclideanLin
        (gradBar θ_t θ_next)) := by
  have hyg := inner_neg_discreteGrad_pos hη hstep hgrad hdec
  have hinv := inv_toEuclideanLin_metricFromBasis_self hyg hu hspan
  have hneg :
      (metricFromBasis (-gradBar θ_t θ_next) g u)⁻¹.toEuclideanLin (gradBar θ_t θ_next) =
        -g := by
    have h1 :
        (metricFromBasis (-gradBar θ_t θ_next) g u)⁻¹.toEuclideanLin (-(-gradBar θ_t θ_next)) =
          -g := by
      rw [map_neg, hinv]
    simpa only [neg_neg] using h1
  rw [hneg, smul_neg, sub_neg_eq_add, ← hstep]

/-- Existence of a symmetric positive-definite matrix `MBar` expressing a loss-decreasing
discrete-time update `θ_{t+1} = θ_t + η g` as `θ_{t+1} = θ_t - η MBar⁻¹ gradBar(θ_t, θ_{t+1})`. -/
theorem exists_posDef_discrete_metric {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    {gradBar : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {θ_t θ_next g : EuclideanSpace ℝ (Fin D)} {η : ℝ} (hη : 0 < η)
    (hstep : θ_next = θ_t + η • g) (hgrad : IsDiscreteGradient L gradBar)
    (hdec : L θ_next < L θ_t) :
    ∃ MBar : Matrix (Fin D) (Fin D) ℝ,
      MBar.PosDef ∧
        θ_next = θ_t - η • (MBar⁻¹.toEuclideanLin (gradBar θ_t θ_next)) := by
  have hyg := inner_neg_discreteGrad_pos hη hstep hgrad hdec
  refine ⟨oneParamMetric (-gradBar θ_t θ_next) g 1, posDef_oneParamMetric hyg zero_lt_one, ?_⟩
  have hinv := inv_toEuclideanLin_oneParamMetric_self hyg zero_lt_one
  have hneg :
      (oneParamMetric (-gradBar θ_t θ_next) g 1)⁻¹.toEuclideanLin (gradBar θ_t θ_next) = -g := by
    have h1 :
        (oneParamMetric (-gradBar θ_t θ_next) g 1)⁻¹.toEuclideanLin (-(-gradBar θ_t θ_next)) =
          -g := by
      rw [map_neg, hinv]
    simpa only [neg_neg] using h1
  rw [hneg, smul_neg, sub_neg_eq_add, ← hstep]

end DiscreteMetric

/-! ### 5. Small Learning Rate Regime -/

section SmallLearningRate

open scoped Matrix.Norms.L2Operator

/-- The Taylor-motivated Hessian discrete gradient
`gradBar(x, y) = ∇L(x) + (1 / 2) ∇²L(x + λ(x, y)(y - x))(y - x)`. -/
noncomputable def hessianDiscreteGradient {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (lam : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (x y : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  gradient L x + (1 / 2 : ℝ) • (hessianMatrix L (x + lam x y • (y - x))).toEuclideanLin (y - x)

/-- Definitional unfolding of `hessianDiscreteGradient`. -/
theorem hessianDiscreteGradient_def {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (lam : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    hessianDiscreteGradient L lam x y =
      gradient L x +
        (1 / 2 : ℝ) • (hessianMatrix L (x + lam x y • (y - x))).toEuclideanLin (y - x) :=
  rfl

/-- Diagonal evaluation of `hessianDiscreteGradient`. -/
@[simp, grind =]
theorem hessianDiscreteGradient_self {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (lam : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    hessianDiscreteGradient L lam x x = gradient L x := by
  simp [hessianDiscreteGradient_def]

/-- When `lam x (x + p)` witnesses Taylor's identity at `(x, p)`, `hessianDiscreteGradient`
satisfies the discrete gradient secant identity `⟪p, gradBar(x, x + p)⟫ = L(x + p) - L(x)`. -/
theorem inner_sub_hessianDiscreteGradient_eq {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    {lam : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {x p : EuclideanSpace ℝ (Fin D)}
    (hTaylor : L (x + p) = L x + ⟪p, gradient L x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪p, (hessianMatrix L (x + lam x (x + p) • p)).toEuclideanLin p⟫_ℝ) :
    ⟪p, hessianDiscreteGradient L lam x (x + p)⟫_ℝ = L (x + p) - L x := by
  rw [hessianDiscreteGradient_def, add_sub_cancel_left, inner_add_right, inner_smul_right]
  linarith

/-- Expansion of `-hessianDiscreteGradient L lam θ_t (θ_t + η • g)` as `-∇L(θ_t) - η H g` where
`H = (1 / 2) ∇²L(θ_t + λ η g)`. -/
theorem neg_hessianDiscreteGradient_add_smul {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ)
    (lam : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (θ_t g : EuclideanSpace ℝ (Fin D)) (η : ℝ) :
    -hessianDiscreteGradient L lam θ_t (θ_t + η • g) =
      -gradient L θ_t -
        η • ((1 / 2 : ℝ) •
          hessianMatrix L (θ_t + lam θ_t (θ_t + η • g) • (η • g))).toEuclideanLin g := by
  rw [hessianDiscreteGradient_def, add_sub_cancel_left, map_smul, map_smul,
    LinearMap.smul_apply, smul_smul, smul_smul, mul_comm (1 / 2 : ℝ) η, neg_add, sub_eq_add_neg,
    smul_smul]

/-- Algebraic natural-gradient identity: when `yBar = -∇L(θ_t) - η H g`, `MBar g = yBar`, and
`θ_{t+1} = θ_t + η g` with `η ≠ 0`, `(MBar + η H)(η⁻¹ (θ_{t+1} - θ_t)) = -∇L(θ_t)`. -/
theorem add_smul_hessian_toEuclideanLin_step {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    {MBar H : Matrix (Fin D) (Fin D) ℝ} {θ_t θ_next yBar g : EuclideanSpace ℝ (Fin D)}
    {η : ℝ} (hη : η ≠ 0) (hyBar : yBar = -gradient L θ_t - η • H.toEuclideanLin g)
    (hMg : MBar.toEuclideanLin g = yBar) (hstep : θ_next = θ_t + η • g) :
    (MBar + η • H).toEuclideanLin (η⁻¹ • (θ_next - θ_t)) = -gradient L θ_t := by
  have hdiff : η⁻¹ • (θ_next - θ_t) = g := by
    rw [hstep, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hη, one_smul]
  rw [hdiff, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hMg, hyBar,
    sub_add_cancel]

/-- Convex / positive-semidefinite regime: when `MBar` is positive definite, `H` is positive
semidefinite, and `η > 0`, `MBar + η H` is positive definite. -/
theorem posDef_add_smul_hessian_of_posSemidef {D : ℕ}
    {MBar H : Matrix (Fin D) (Fin D) ℝ} (hM : MBar.PosDef) (hH : H.PosSemidef)
    {η : ℝ} (hη : 0 < η) :
    (MBar + η • H).PosDef :=
  hM.add_posSemidef (hH.smul hη.le)

/-- Convex / positive-semidefinite natural gradient representation:
`η⁻¹ (θ_{t+1} - θ_t) = -(MBar + η H)⁻¹ ∇L(θ_t)`. -/
theorem discrete_step_eq_neg_inv_add_smul_hessian_of_posSemidef {D : ℕ}
    {L : EuclideanSpace ℝ (Fin D) → ℝ} {MBar H : Matrix (Fin D) (Fin D) ℝ}
    {θ_t θ_next yBar g : EuclideanSpace ℝ (Fin D)} {η : ℝ} (hη : 0 < η)
    (hM : MBar.PosDef) (hH : H.PosSemidef)
    (hyBar : yBar = -gradient L θ_t - η • H.toEuclideanLin g)
    (hMg : MBar.toEuclideanLin g = yBar) (hstep : θ_next = θ_t + η • g) :
    η⁻¹ • (θ_next - θ_t) = -((MBar + η • H)⁻¹.toEuclideanLin (gradient L θ_t)) := by
  have hpos := posDef_add_smul_hessian_of_posSemidef hM hH hη
  have hlin := add_smul_hessian_toEuclideanLin_step hη.ne' hyBar hMg hstep
  have hinv := inv_toEuclideanLin_of_posDef_of_eq hpos hlin
  rw [← map_neg, hinv]

private lemma isHermitian_smul_real {D : ℕ} (c : ℝ) {A : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.IsHermitian) : (c • A).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul,
    (Matrix.isHermitian_iff_isSymm.mp hA).eq]

private lemma minEigenvalue_smul_of_pos {D : ℕ} (hD : 1 ≤ D) {H : Matrix (Fin D) (Fin D) ℝ}
    (hH : H.IsHermitian) {η : ℝ} (hη : 0 < η) :
    @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ (η • H)
      (isHermitian_smul_real η hH) =
      η * @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ H hH := by
  have hne : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  have hηH : (η • H).IsHermitian := isHermitian_smul_real η hH
  have hle_of_pos : ∀ {c : ℝ} {A : Matrix (Fin D) (Fin D) ℝ} (hc : 0 < c) (hA : A.IsHermitian),
      c * @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne A hA ≤
        @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne (c • A)
          (isHermitian_smul_real c hA) := by
    intro c A hc hA
    have hcA : (c • A).IsHermitian := isHermitian_smul_real c hA
    obtain ⟨i, hi⟩ := (@Matrix.IsHermitian.isLeast_range_eigenvalues_minEigenvalue
      ℝ (Fin D) _ _ _ hne (c • A) hcA).1
    let v : EuclideanSpace ℝ (Fin D) := hcA.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hcA.eigenvectorBasis.norm_eq_one i
    have hv_eig : (c • A).toEuclideanLin v =
        (@Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne (c • A) hcA) • v := by
      rw [← hi]
      apply WithLp.ofLp_injective 2
      exact hcA.mulVec_eigenvectorBasis i
    have hray := @Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner
      ℝ (Fin D) _ _ _ hne A hA v
    rw [RCLike.re_to_real, hv_norm, one_pow, mul_one] at hray
    have hinner : ⟪v, (c • A).toEuclideanLin v⟫_ℝ =
        @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne (c • A) hcA := by
      rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    rw [map_smul, LinearMap.smul_apply, inner_smul_right] at hinner
    rw [← hinner]
    exact mul_le_mul_of_nonneg_left hray hc.le
  refine le_antisymm ?_ (hle_of_pos hη hH)
  have hback := hle_of_pos (inv_pos.mpr hη) hηH
  have hcongr := @Matrix.IsHermitian.minEigenvalue_congr ℝ (Fin D) _ _ _ hne
    (η⁻¹ • (η • H)) H (by rw [smul_smul, inv_mul_cancel₀ hη.ne', one_smul])
    (isHermitian_smul_real η⁻¹ hηH) hH
  rw [hcongr] at hback
  calc
    @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne (η • H) hηH
        = η * (η⁻¹ * @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne (η • H) hηH) := by
          rw [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul]
    _ ≤ η * @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne H hH :=
          mul_le_mul_of_nonneg_left hback hη.le

/-- Non-convex Weyl step-size regime: when `1 ≤ D`, `MBar.PosDef`, `H.IsHermitian` with
`λ_min(H) = -h` (`h > 0`), and `0 < η < λ_min(MBar) / h`, `MBar + η H` is positive definite. -/
theorem posDef_add_smul_hessian_of_lt_minEigenvalue_div {D : ℕ} (hD : 1 ≤ D)
    {MBar H : Matrix (Fin D) (Fin D) ℝ} (hM : MBar.PosDef) (hH : H.IsHermitian)
    {h η : ℝ} (hh : 0 < h)
    (hHmin : @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ H hH = -h)
    (hη_pos : 0 < η)
    (hη_lt : η <
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ MBar hM.isHermitian /
        h) :
    (MBar + η • H).PosDef := by
  let hne : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  let hηH := isHermitian_smul_real η hH
  have hweyl := @Matrix.IsHermitian.le_minEigenvalue_add ℝ (Fin D) _ _ _ hne MBar (η • H)
    hM.isHermitian hηH
  rw [minEigenvalue_smul_of_pos hD hH hη_pos, hHmin] at hweyl
  have hprod : η * h <
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne MBar hM.isHermitian :=
    (lt_div_iff₀ hh).mp hη_lt
  have hsum_pos : 0 <
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne (MBar + η • H)
        (hM.isHermitian.add hηH) := by
    linarith
  exact (@Matrix.IsHermitian.posDef_iff_minEigenvalue_pos ℝ (Fin D) _ _ _ hne (MBar + η • H)
    (hM.isHermitian.add hηH)).mpr hsum_pos

/-- Non-convex Weyl natural gradient representation:
`η⁻¹ (θ_{t+1} - θ_t) = -(MBar + η H)⁻¹ ∇L(θ_t)` for `0 < η < λ_min(MBar) / h`. -/
theorem discrete_step_eq_neg_inv_add_smul_hessian_of_lt_minEigenvalue_div {D : ℕ} (hD : 1 ≤ D)
    {L : EuclideanSpace ℝ (Fin D) → ℝ} {MBar H : Matrix (Fin D) (Fin D) ℝ}
    {θ_t θ_next yBar g : EuclideanSpace ℝ (Fin D)} {h η : ℝ} (hh : 0 < h)
    (hM : MBar.PosDef) (hH : H.IsHermitian)
    (hHmin : @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ H hH = -h)
    (hη_pos : 0 < η)
    (hη_lt : η <
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ MBar hM.isHermitian /
        h)
    (hyBar : yBar = -gradient L θ_t - η • H.toEuclideanLin g)
    (hMg : MBar.toEuclideanLin g = yBar) (hstep : θ_next = θ_t + η • g) :
    η⁻¹ • (θ_next - θ_t) = -((MBar + η • H)⁻¹.toEuclideanLin (gradient L θ_t)) := by
  have hpos := posDef_add_smul_hessian_of_lt_minEigenvalue_div hD hM hH hh hHmin hη_pos hη_lt
  have hlin := add_smul_hessian_toEuclideanLin_step hη_pos.ne' hyBar hMg hstep
  have hinv := inv_toEuclideanLin_of_posDef_of_eq hpos hlin
  rw [← map_neg, hinv]

private lemma tendsto_smul_hessian_zero_aux {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    (hL : ContDiff ℝ 2 L) (θ_t g : EuclideanSpace ℝ (Fin D)) {lam : ℝ → ℝ}
    (hlam : ∃ B : ℝ, ∀ η ∈ Set.Ioo (-1 : ℝ) 1, |lam η| ≤ B) :
    Filter.Tendsto
      (fun η : ℝ ↦ η • ((1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g))))
      (nhds 0) (nhds 0) := by
  obtain ⟨B, hB⟩ := hlam
  let B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hcomp : IsCompact (Metric.closedBall θ_t (B' * ‖g‖ + 1)) :=
    isCompact_closedBall θ_t (B' * ‖g‖ + 1)
  obtain ⟨M_H, hM_H⟩ := hcomp.exists_bound_of_continuousOn
    (continuous_hessianMatrix hL).continuousOn
  let M' : ℝ := max M_H 0
  have hM'_nn : 0 ≤ M' := le_max_right M_H 0
  have hIoo_mem : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
  have hbound : ∀ᶠ η : ℝ in nhds 0,
      ‖η • ((1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g)))‖ ≤
        |η| * ((1 / 2 : ℝ) * M') := by
    filter_upwards [hIoo_mem] with η hη
    have hη_abs : |η| ≤ 1 := abs_le.mpr ⟨hη.1.le, hη.2.le⟩
    have hlam_abs : |lam η| ≤ B' := (hB η hη).trans (le_max_left B 0)
    have hdist : dist (θ_t + lam η • (η • g)) θ_t ≤ B' * ‖g‖ + 1 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs]
      calc
        |lam η| * (|η| * ‖g‖) ≤ B' * (1 * ‖g‖) :=
          mul_le_mul hlam_abs (mul_le_mul_of_nonneg_right hη_abs (norm_nonneg g))
            (by positivity) hB'_nn
        _ = B' * ‖g‖ := by ring
        _ ≤ B' * ‖g‖ + 1 := by linarith
    have hH_le : ‖hessianMatrix L (θ_t + lam η • (η • g))‖ ≤ M' :=
      (hM_H _ (Metric.mem_closedBall.mpr hdist)).trans (le_max_left M_H 0)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hH_le (by norm_num)) (abs_nonneg η)
  have hlim_upper : Filter.Tendsto (fun η : ℝ ↦ |η| * ((1 / 2 : ℝ) * M')) (nhds 0) (nhds 0) := by
    simpa only [abs_zero, zero_mul] using
      (continuous_abs.tendsto (0 : ℝ)).mul_const ((1 / 2 : ℝ) * M')
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim_upper

private lemma tendsto_yBar_zero_aux {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    (hL : ContDiff ℝ 2 L) (θ_t g : EuclideanSpace ℝ (Fin D)) {lam : ℝ → ℝ}
    (hlam : ∃ B : ℝ, ∀ η ∈ Set.Ioo (-1 : ℝ) 1, |lam η| ≤ B) :
    let H : ℝ → Matrix (Fin D) (Fin D) ℝ :=
      fun η ↦ (1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g))
    let yBar : ℝ → EuclideanSpace ℝ (Fin D) :=
      fun η ↦ -gradient L θ_t - η • (H η).toEuclideanLin g
    Filter.Tendsto yBar (nhds 0) (nhds (-gradient L θ_t)) := by
  dsimp only
  have hH0 := tendsto_smul_hessian_zero_aux hL θ_t g hlam
  have happ : Continuous fun A : Matrix (Fin D) (Fin D) ℝ ↦ A.toEuclideanLin g :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin D)) g).continuous.comp
      Matrix.continuous_toEuclideanCLM).congr fun A ↦ Matrix.toEuclideanCLM_apply A g
  have hzero : (0 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin g = 0 := by simp
  have hHg0 : Filter.Tendsto
      (fun η : ℝ ↦
        (η • ((1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g)))).toEuclideanLin g)
      (nhds 0) (nhds 0) := by
    rw [← hzero]
    exact (happ.tendsto 0).comp hH0
  have heq : (fun η : ℝ ↦
      -gradient L θ_t -
        η • ((1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g))).toEuclideanLin g) =
      fun η : ℝ ↦
        -gradient L θ_t -
          (η • ((1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g)))).toEuclideanLin g := by
    funext η
    conv_rhs => rw [map_smul, LinearMap.smul_apply]
  rw [heq]
  simpa only [sub_zero] using tendsto_const_nhds.sub hHg0

private lemma continuous_rankOneMatrix {D : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
      rankOneMatrix p.1 p.2) := by
  have hclm : Continuous (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (rankOneMatrix p.1 p.2)) :=
    continuous_clm_apply.mpr fun w ↦ by
      have heq : (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (rankOneMatrix p.1 p.2) w) =
          fun p ↦ ⟪p.2, w⟫_ℝ • p.1 := by
        ext p
        rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_rankOneMatrix]
      rw [heq]
      exact Continuous.smul
        (Continuous.inner (𝕜 := ℝ) (continuous_snd (X := EuclideanSpace ℝ (Fin D)))
          continuous_const)
        (continuous_fst (Y := EuclideanSpace ℝ (Fin D)))
  simpa only [Function.comp_def, StarAlgEquiv.symm_apply_apply] using
    (Matrix.continuous_toEuclideanCLM_symm (𝕜 := ℝ) (ι := Fin D)).comp hclm

private lemma continuousAt_gammaMetric_left {D : ℕ} {y₀ g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y₀, g⟫_ℝ) (γ : ℝ) :
    ContinuousAt (fun y : EuclideanSpace ℝ (Fin D) ↦ gammaMetric y g γ) y₀ := by
  have heq : (fun y : EuclideanSpace ℝ (Fin D) ↦ gammaMetric y g γ) =
      fun y ↦ (⟪y, g⟫_ℝ)⁻¹ • rankOneMatrix y y +
        (γ * (‖y‖ ^ 2 / ⟪y, g⟫_ℝ)) •
          ((1 : Matrix (Fin D) (Fin D) ℝ) - (‖g‖ ^ 2)⁻¹ • rankOneMatrix g g) := by
    ext y
    rw [gammaMetric_eq]
  rw [heq]
  have hinner : ContinuousAt (fun y : EuclideanSpace ℝ (Fin D) ↦ ⟪y, g⟫_ℝ) y₀ :=
    (continuous_id.inner continuous_const).continuousAt
  have hinv : ContinuousAt (fun y : EuclideanSpace ℝ (Fin D) ↦ (⟪y, g⟫_ℝ)⁻¹) y₀ :=
    hinner.inv₀ hyg.ne'
  have hrank : ContinuousAt (fun y : EuclideanSpace ℝ (Fin D) ↦ rankOneMatrix y y) y₀ :=
    (continuous_rankOneMatrix.comp (continuous_id.prodMk continuous_id)).continuousAt
  have hnorm_sq : ContinuousAt (fun y : EuclideanSpace ℝ (Fin D) ↦ ‖y‖ ^ 2) y₀ :=
    (continuous_norm.pow 2).continuousAt
  have hcoeff : ContinuousAt (fun y : EuclideanSpace ℝ (Fin D) ↦ γ * (‖y‖ ^ 2 / ⟪y, g⟫_ℝ)) y₀ :=
    continuousAt_const.mul (hnorm_sq.div hinner hyg.ne')
  exact (hinv.smul hrank).add (hcoeff.smul continuousAt_const)

/-- **Small-$\eta$ Discrete Natural Gradient Theorem**: for `ContDiff ℝ 2 L` with
`⟪-∇L(θ_t), g⟫ > 0` and `γ > 0`, for any Taylor remainder selector `lam : ℝ → ℝ` with
`lam η ∈ (0, 1)`, there exists `η₀ > 0` such that for all `η ∈ (0, η₀)`, the step decreases
`L`, `⟪yBar(η), g⟫ > 0`, `MBar(η) + η H(η)` is positive definite, and
`g = -(MBar(η) + η H(η))⁻¹ ∇L(θ_t)`. -/
theorem exists_pos_forall_Ioo_discrete_naturalGradient {D : ℕ}
    {L : EuclideanSpace ℝ (Fin D) → ℝ} (hL : ContDiff ℝ 2 L)
    (θ_t g : EuclideanSpace ℝ (Fin D)) (hyg : 0 < ⟪-gradient L θ_t, g⟫_ℝ)
    {γ : ℝ} (hγ : 0 < γ) (lam : ℝ → ℝ)
    (hlam_mem : ∀ η, lam η ∈ Set.Ioo (0 : ℝ) 1)
    (hlam_taylor : ∀ η,
      L (θ_t + η • g) = L θ_t + ⟪η • g, gradient L θ_t⟫_ℝ +
        (1 / 2 : ℝ) *
          ⟪η • g, (hessianMatrix L (θ_t + lam η • (η • g))).toEuclideanLin (η • g)⟫_ℝ) :
    let H : ℝ → Matrix (Fin D) (Fin D) ℝ :=
      fun η ↦ (1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g))
    let yBar : ℝ → EuclideanSpace ℝ (Fin D) :=
      fun η ↦ -gradient L θ_t - η • (H η).toEuclideanLin g
    let MBar : ℝ → Matrix (Fin D) (Fin D) ℝ :=
      fun η ↦ gammaMetric (yBar η) g γ
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      L (θ_t + η • g) < L θ_t ∧
        0 < ⟪yBar η, g⟫_ℝ ∧
        (MBar η + η • H η).PosDef ∧
        g = -((MBar η + η • H η)⁻¹.toEuclideanLin (gradient L θ_t)) := by
  dsimp only
  have hg_ne : g ≠ 0 := by
    rintro rfl
    simp at hyg
  have hD : 1 ≤ D := by
    by_contra! hlt
    have hD0 : D = 0 := by omega
    subst hD0
    exact hg_ne (Subsingleton.elim g 0)
  let hne : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  have hlam_bdd : ∃ B : ℝ, ∀ η ∈ Set.Ioo (-1 : ℝ) 1, |lam η| ≤ B :=
    ⟨1, fun η _ ↦ abs_le.mpr ⟨by linarith [(hlam_mem η).1], (hlam_mem η).2.le⟩⟩
  let H : ℝ → Matrix (Fin D) (Fin D) ℝ :=
    fun η ↦ (1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g))
  let yBar : ℝ → EuclideanSpace ℝ (Fin D) :=
    fun η ↦ -gradient L θ_t - η • (H η).toEuclideanLin g
  let MBar : ℝ → Matrix (Fin D) (Fin D) ℝ :=
    fun η ↦ gammaMetric (yBar η) g γ
  let M₀ : Matrix (Fin D) (Fin D) ℝ := gammaMetric (-gradient L θ_t) g γ
  have hM₀_pos : M₀.PosDef := posDef_gammaMetric hyg hγ
  have hyBar_lim : Filter.Tendsto yBar (nhds 0) (nhds (-gradient L θ_t)) :=
    tendsto_yBar_zero_aux hL θ_t g hlam_bdd
  have hH_lim : Filter.Tendsto (fun η ↦ η • H η) (nhds 0) (nhds 0) :=
    tendsto_smul_hessian_zero_aux hL θ_t g hlam_bdd
  have hMBar_lim : Filter.Tendsto MBar (nhds 0) (nhds M₀) :=
    (continuousAt_gammaMetric_left hyg γ).tendsto.comp hyBar_lim
  have hsum_lim : Filter.Tendsto (fun η ↦ MBar η + η • H η) (nhds 0) (nhds M₀) := by
    simpa only [add_zero] using hMBar_lim.add hH_lim
  have hinner_lim : Filter.Tendsto (fun η ↦ ⟪yBar η, g⟫_ℝ) (nhds 0) (nhds ⟪-gradient L θ_t, g⟫_ℝ) :=
    ((continuous_id.inner continuous_const).tendsto _).comp hyBar_lim
  have hev_inner : ∀ᶠ η : ℝ in nhds 0, 0 < ⟪yBar η, g⟫_ℝ :=
    hinner_lim.eventually (Ioi_mem_nhds hyg)
  have hmin_pos : 0 <
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne M₀ hM₀_pos.isHermitian :=
    @Matrix.PosDef.minEigenvalue_pos ℝ (Fin D) _ _ _ hne M₀ hM₀_pos
  have hdiff_lim : Filter.Tendsto (fun η ↦ ‖M₀ - (MBar η + η • H η)‖) (nhds 0) (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hsum_lim
    simpa only [norm_sub_rev] using hsum_lim
  have hev_norm : ∀ᶠ η : ℝ in nhds 0,
      ‖M₀ - (MBar η + η • H η)‖ ≤
        (1 / 2 : ℝ) *
          @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne M₀ hM₀_pos.isHermitian :=
    hdiff_lim.eventually (ge_mem_nhds (mul_pos (by norm_num) hmin_pos))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp (hev_inner.and hev_norm)
  refine ⟨δ, hδ_pos, fun η ⟨hη_pos, hη_lt⟩ ↦ ?_⟩
  have hdist : dist η 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact hη_lt
  obtain ⟨hyg_η, hnorm_η⟩ := hδ_ball hdist
  have hsec_eq : L (θ_t + η • g) - L θ_t = -(η * ⟪yBar η, g⟫_ℝ) := by
    rw [hlam_taylor η]
    have h1 : ⟪η • g, gradient L θ_t⟫_ℝ = -(η * ⟪-gradient L θ_t, g⟫_ℝ) := by
      rw [inner_smul_left, RCLike.conj_to_real, inner_neg_left, real_inner_comm]
      ring
    have h2 : (1 / 2 : ℝ) *
        ⟪η • g, (hessianMatrix L (θ_t + lam η • (η • g))).toEuclideanLin (η • g)⟫_ℝ =
        η * (η * ⟪(H η).toEuclideanLin g, g⟫_ℝ) := by
      dsimp only [H]
      rw [map_smul, map_smul, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        inner_smul_left, real_inner_comm]
      simp only [RCLike.conj_to_real]
      ring
    rw [h1, h2]
    dsimp only [yBar]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have hdec : L (θ_t + η • g) < L θ_t := by
    have hprod_pos : 0 < η * ⟪yBar η, g⟫_ℝ := mul_pos hη_pos hyg_η
    linarith
  have hHerm_η : (MBar η + η • H η).IsHermitian :=
    (isHermitian_gammaMetric (yBar η) g γ).add
      (isHermitian_smul_real η ((isHermitian_hessianMatrix hL.contDiffAt).smul
        (IsSelfAdjoint.of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2))))
  have hpos_η : (MBar η + η • H η).PosDef :=
    @Matrix.PosDef.posDef_of_l2_opNorm_sub_le ℝ (Fin D) _ _ _ hne M₀ (MBar η + η • H η)
      hM₀_pos hHerm_η (1 / 2) (by norm_num) hnorm_η
  have hMg : (MBar η).toEuclideanLin g = yBar η :=
    toEuclideanLin_gammaMetric_self hyg_η γ
  have hlin : (MBar η + η • H η).toEuclideanLin (η⁻¹ • ((θ_t + η • g) - θ_t)) =
      -gradient L θ_t :=
    add_smul_hessian_toEuclideanLin_step hη_pos.ne' rfl hMg rfl
  have hstep_g : η⁻¹ • ((θ_t + η • g) - θ_t) = g := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul]
  rw [hstep_g] at hlin
  have hinv := inv_toEuclideanLin_of_posDef_of_eq hpos_η hlin
  rw [map_neg] at hinv
  exact ⟨hdec, hyg_η, hpos_η, hinv.symm⟩

end SmallLearningRate

/-! ### 6. Zero Learning Rate Limit ($\eta \to 0$) -/

section ZeroLearningRateLimit

open scoped Matrix.Norms.L2Operator

/-- As $\eta \to 0$, $\eta H(\eta) \to 0$ whenever $L$ is $C^2$ and $\lambda(\eta)$ is bounded near
$0$. -/
theorem tendsto_smul_hessian_zero {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    (hL : ContDiff ℝ 2 L) (θ_t g : EuclideanSpace ℝ (Fin D)) {lam : ℝ → ℝ}
    (hlam : ∃ B : ℝ, ∀ η ∈ Set.Ioo (-1 : ℝ) 1, |lam η| ≤ B) :
    Filter.Tendsto
      (fun η : ℝ ↦ η • ((1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g))))
      (nhds 0) (nhds 0) :=
  tendsto_smul_hessian_zero_aux hL θ_t g hlam

/-- As $\eta \to 0$, $\bar{y}(\eta) = -\nabla L(\theta_t) - \eta H(\eta) g$ converges to
$-\nabla L(\theta_t)$. -/
theorem tendsto_yBar_zero {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    (hL : ContDiff ℝ 2 L) (θ_t g : EuclideanSpace ℝ (Fin D)) {lam : ℝ → ℝ}
    (hlam : ∃ B : ℝ, ∀ η ∈ Set.Ioo (-1 : ℝ) 1, |lam η| ≤ B) :
    let H : ℝ → Matrix (Fin D) (Fin D) ℝ :=
      fun η ↦ (1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g))
    let yBar : ℝ → EuclideanSpace ℝ (Fin D) :=
      fun η ↦ -gradient L θ_t - η • (H η).toEuclideanLin g
    Filter.Tendsto yBar (nhds 0) (nhds (-gradient L θ_t)) :=
  tendsto_yBar_zero_aux hL θ_t g hlam

/-- As $\eta \to 0$, $\bar{M}(\eta) = \mathrm{gammaMetric}(\bar{y}(\eta), g, \gamma) \to
\mathrm{gammaMetric}(-\nabla L(\theta_t), g, \gamma)$. -/
theorem tendsto_gammaMetric_yBar_zero {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    (hL : ContDiff ℝ 2 L) (θ_t g : EuclideanSpace ℝ (Fin D))
    (hyg : 0 < ⟪-gradient L θ_t, g⟫_ℝ) (γ : ℝ) {lam : ℝ → ℝ}
    (hlam : ∃ B : ℝ, ∀ η ∈ Set.Ioo (-1 : ℝ) 1, |lam η| ≤ B) :
    let H : ℝ → Matrix (Fin D) (Fin D) ℝ :=
      fun η ↦ (1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g))
    let yBar : ℝ → EuclideanSpace ℝ (Fin D) :=
      fun η ↦ -gradient L θ_t - η • (H η).toEuclideanLin g
    Filter.Tendsto (fun η ↦ gammaMetric (yBar η) g γ)
      (nhds 0) (nhds (gammaMetric (-gradient L θ_t) g γ)) := by
  dsimp only
  exact (continuousAt_gammaMetric_left hyg γ).tendsto.comp
    (tendsto_yBar_zero_aux hL θ_t g hlam)

/-- As $\eta \to 0$, $\bar{M}(\eta) + \eta H(\eta) \to
\mathrm{gammaMetric}(-\nabla L(\theta_t), g, \gamma)$. -/
theorem tendsto_gammaMetric_add_smul_hessian_zero {D : ℕ}
    {L : EuclideanSpace ℝ (Fin D) → ℝ} (hL : ContDiff ℝ 2 L)
    (θ_t g : EuclideanSpace ℝ (Fin D)) (hyg : 0 < ⟪-gradient L θ_t, g⟫_ℝ)
    (γ : ℝ) {lam : ℝ → ℝ}
    (hlam : ∃ B : ℝ, ∀ η ∈ Set.Ioo (-1 : ℝ) 1, |lam η| ≤ B) :
    let H : ℝ → Matrix (Fin D) (Fin D) ℝ :=
      fun η ↦ (1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g))
    let yBar : ℝ → EuclideanSpace ℝ (Fin D) :=
      fun η ↦ -gradient L θ_t - η • (H η).toEuclideanLin g
    Filter.Tendsto (fun η ↦ gammaMetric (yBar η) g γ + η • H η)
      (nhds 0) (nhds (gammaMetric (-gradient L θ_t) g γ)) := by
  dsimp only
  simpa only [add_zero] using
    (tendsto_gammaMetric_yBar_zero hL θ_t g hyg γ hlam).add
      (tendsto_smul_hessian_zero hL θ_t g hlam)

/-- As $\eta \to 0$, $(\bar{M}(\eta) + \eta H(\eta))^{-1} \to
\mathrm{gammaMetric}(-\nabla L(\theta_t), g, \gamma)^{-1}$, proved via resolvent perturbation
(`PosDef.l2_opNorm_inv_sub_inv_le`). -/
theorem tendsto_inv_gammaMetric_add_smul_hessian_zero {D : ℕ}
    {L : EuclideanSpace ℝ (Fin D) → ℝ} (hL : ContDiff ℝ 2 L)
    (θ_t g : EuclideanSpace ℝ (Fin D)) (hyg : 0 < ⟪-gradient L θ_t, g⟫_ℝ)
    {γ : ℝ} (hγ : 0 < γ) {lam : ℝ → ℝ}
    (hlam : ∃ B : ℝ, ∀ η ∈ Set.Ioo (-1 : ℝ) 1, |lam η| ≤ B) :
    let H : ℝ → Matrix (Fin D) (Fin D) ℝ :=
      fun η ↦ (1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g))
    let yBar : ℝ → EuclideanSpace ℝ (Fin D) :=
      fun η ↦ -gradient L θ_t - η • (H η).toEuclideanLin g
    Filter.Tendsto (fun η ↦ (gammaMetric (yBar η) g γ + η • H η)⁻¹)
      (nhds 0) (nhds (gammaMetric (-gradient L θ_t) g γ)⁻¹) := by
  dsimp only
  have hg_ne : g ≠ 0 := by
    rintro rfl
    simp at hyg
  have hD : 1 ≤ D := by
    by_contra! hlt
    have hD0 : D = 0 := by omega
    subst hD0
    exact hg_ne (Subsingleton.elim g 0)
  let hne : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  let H : ℝ → Matrix (Fin D) (Fin D) ℝ :=
    fun η ↦ (1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g))
  let yBar : ℝ → EuclideanSpace ℝ (Fin D) :=
    fun η ↦ -gradient L θ_t - η • (H η).toEuclideanLin g
  let A : Matrix (Fin D) (Fin D) ℝ := gammaMetric (-gradient L θ_t) g γ
  let B : ℝ → Matrix (Fin D) (Fin D) ℝ := fun η ↦ gammaMetric (yBar η) g γ + η • H η
  have hA : A.PosDef := posDef_gammaMetric hyg hγ
  have hmin_pos : 0 <
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne A hA.isHermitian :=
    @Matrix.PosDef.minEigenvalue_pos ℝ (Fin D) _ _ _ hne A hA
  have hsum_lim : Filter.Tendsto B (nhds 0) (nhds A) :=
    tendsto_gammaMetric_add_smul_hessian_zero hL θ_t g hyg γ hlam
  have hdiff_lim : Filter.Tendsto (fun η ↦ ‖A - B η‖) (nhds 0) (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hsum_lim
    simpa only [norm_sub_rev] using hsum_lim
  have hev_norm : ∀ᶠ η : ℝ in nhds 0,
      ‖A - B η‖ ≤
        (1 / 2 : ℝ) *
          @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne A hA.isHermitian :=
    hdiff_lim.eventually (ge_mem_nhds (mul_pos (by norm_num) hmin_pos))
  have hbound : ∀ᶠ η : ℝ in nhds 0,
      ‖(B η)⁻¹ - A⁻¹‖ ≤
        ‖A - B η‖ /
          ((1 - (1 / 2 : ℝ)) *
            (@Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne A hA.isHermitian) ^ 2) := by
    filter_upwards [hev_norm] with η hη
    have hB_herm : (B η).IsHermitian :=
      (isHermitian_gammaMetric (yBar η) g γ).add
        (isHermitian_smul_real η ((isHermitian_hessianMatrix hL.contDiffAt).smul
          (IsSelfAdjoint.of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2))))
    exact @Matrix.PosDef.l2_opNorm_inv_sub_inv_le ℝ (Fin D) _ _ _ hne A (B η) hA hB_herm
      (1 / 2) (by norm_num) hη
  have hden_pos : 0 <
      (1 - (1 / 2 : ℝ)) *
        (@Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne A hA.isHermitian) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos hmin_pos)
  have hlim_upper : Filter.Tendsto
      (fun η ↦ ‖A - B η‖ /
        ((1 - (1 / 2 : ℝ)) *
          (@Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne A hA.isHermitian) ^ 2))
      (nhds 0) (nhds 0) := by
    simpa only [zero_div] using hdiff_lim.div_const _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim_upper

/-- As $\eta \to 0$, the discrete-time natural gradient update
$-(\bar{M}(\eta) + \eta H(\eta))^{-1} \nabla L(\theta_t)$ converges to the continuous-time natural
gradient $-M^{-1} \nabla L(\theta_t)$. -/
theorem tendsto_discrete_naturalGradient_zero {D : ℕ}
    {L : EuclideanSpace ℝ (Fin D) → ℝ} (hL : ContDiff ℝ 2 L)
    (θ_t g : EuclideanSpace ℝ (Fin D)) (hyg : 0 < ⟪-gradient L θ_t, g⟫_ℝ)
    {γ : ℝ} (hγ : 0 < γ) {lam : ℝ → ℝ}
    (hlam : ∃ B : ℝ, ∀ η ∈ Set.Ioo (-1 : ℝ) 1, |lam η| ≤ B) :
    let H : ℝ → Matrix (Fin D) (Fin D) ℝ :=
      fun η ↦ (1 / 2 : ℝ) • hessianMatrix L (θ_t + lam η • (η • g))
    let yBar : ℝ → EuclideanSpace ℝ (Fin D) :=
      fun η ↦ -gradient L θ_t - η • (H η).toEuclideanLin g
    Filter.Tendsto
      (fun η ↦ -((gammaMetric (yBar η) g γ + η • H η)⁻¹.toEuclideanLin (gradient L θ_t)))
      (nhds 0)
      (nhds (-((gammaMetric (-gradient L θ_t) g γ)⁻¹.toEuclideanLin (gradient L θ_t)))) := by
  dsimp only
  have hinv := tendsto_inv_gammaMetric_add_smul_hessian_zero hL θ_t g hyg hγ hlam
  have happ : Continuous fun C : Matrix (Fin D) (Fin D) ℝ ↦ -(C.toEuclideanLin (gradient L θ_t)) :=
    (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin D)) (gradient L θ_t)).continuous.comp
      Matrix.continuous_toEuclideanCLM).congr
        fun C ↦ Matrix.toEuclideanCLM_apply C (gradient L θ_t)).neg
  exact (happ.tendsto _).comp hinv

end ZeroLearningRateLimit

/-! ### 7. Stochastic Learning Rules -/

section StochasticLearningRules

open scoped Matrix.Norms.L2Operator

/-- Expected parameter increment identity: `η • E[g] = E[θ_t + η • g] - θ_t`. -/
theorem smul_integral_update_eq {D : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (θ_t : EuclideanSpace ℝ (Fin D)) {g : Ω → EuclideanSpace ℝ (Fin D)}
    (hg : MeasureTheory.Integrable g μ) (η : ℝ) :
    η • ∫ ω, g ω ∂μ = (∫ ω, (θ_t + η • g ω) ∂μ) - θ_t := by
  rw [MeasureTheory.integral_add (f := fun _ ↦ θ_t) (g := fun ω ↦ η • g ω)
      (MeasureTheory.integrable_const θ_t) (hg.smul η),
    MeasureTheory.integral_const, probReal_univ, one_smul, MeasureTheory.integral_smul,
    add_sub_cancel_left]

/-- Expected loss difference along a stochastic update: when
`⟪η g(ω), -yBar(ω)⟫ = L(θ_t + η g(ω)) - L(θ_t)` pointwise,
`E[L(θ_t + η g) - L(θ_t)] = -(η * E[⟪g, yBar⟫])`. -/
theorem integral_loss_sub_eq_neg_mul {D : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (μ : MeasureTheory.Measure Ω) {L : EuclideanSpace ℝ (Fin D) → ℝ}
    {θ_t : EuclideanSpace ℝ (Fin D)} {g yBar : Ω → EuclideanSpace ℝ (Fin D)} {η : ℝ}
    (hsec : ∀ ω, ⟪η • g ω, -yBar ω⟫_ℝ = L (θ_t + η • g ω) - L θ_t) :
    ∫ ω, (L (θ_t + η • g ω) - L θ_t) ∂μ = -(η * ∫ ω, ⟪g ω, yBar ω⟫_ℝ ∂μ) := by
  have hpt : (fun ω ↦ L (θ_t + η • g ω) - L θ_t) = fun ω ↦ -(η * ⟪g ω, yBar ω⟫_ℝ) := by
    ext ω
    rw [← hsec ω, inner_smul_left, inner_neg_right, RCLike.conj_to_real]
    ring
  rw [hpt, MeasureTheory.integral_neg, MeasureTheory.integral_const_mul]

/-- The stochastic metric `M = MBar + η (⟨Hg⟩ ⟨Hg⟩ᵀ) / (⟨Hg⟩ᵀ ⟨g⟩)`. -/
noncomputable def stochasticMetric {D : ℕ} (MBar : Matrix (Fin D) (Fin D) ℝ)
    (expHg expG : EuclideanSpace ℝ (Fin D)) (η : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  MBar + (η / ⟪expHg, expG⟫_ℝ) • rankOneMatrix expHg expHg

/-- Definitional unfolding of `stochasticMetric`. -/
theorem stochasticMetric_def {D : ℕ} (MBar : Matrix (Fin D) (Fin D) ℝ)
    (expHg expG : EuclideanSpace ℝ (Fin D)) (η : ℝ) :
    stochasticMetric MBar expHg expG η =
      MBar + (η / ⟪expHg, expG⟫_ℝ) • rankOneMatrix expHg expHg :=
  rfl

/-- When `expHg = 0`, `stochasticMetric` reduces to `MBar`. -/
@[simp, grind =]
theorem stochasticMetric_zero_left {D : ℕ} (MBar : Matrix (Fin D) (Fin D) ℝ)
    (expG : EuclideanSpace ℝ (Fin D)) (η : ℝ) :
    stochasticMetric MBar 0 expG η = MBar := by
  simp [stochasticMetric_def, rankOneMatrix_def]

/-- `stochasticMetric` is symmetric whenever `MBar` is symmetric. -/
theorem isSymm_stochasticMetric {D : ℕ} {MBar : Matrix (Fin D) (Fin D) ℝ}
    (hM : MBar.IsSymm) (expHg expG : EuclideanSpace ℝ (Fin D)) (η : ℝ) :
    (stochasticMetric MBar expHg expG η).IsSymm := by
  rw [stochasticMetric_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    hM.eq, rankOneMatrix_transpose]

/-- `stochasticMetric` is Hermitian whenever `MBar` is Hermitian. -/
theorem isHermitian_stochasticMetric {D : ℕ} {MBar : Matrix (Fin D) (Fin D) ℝ}
    (hM : MBar.IsHermitian) (expHg expG : EuclideanSpace ℝ (Fin D)) (η : ℝ) :
    (stochasticMetric MBar expHg expG η).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_stochasticMetric (Matrix.isHermitian_iff_isSymm.mp hM) expHg expG η)

/-- Action of `stochasticMetric` on the expected update vector `expG`: when
`MBar expG = -∇L(θ_t) - η expHg` and `⟪expHg, expG⟫ ≠ 0`, `M expG = -∇L(θ_t)`. -/
theorem toEuclideanLin_stochasticMetric_expected {D : ℕ}
    {L : EuclideanSpace ℝ (Fin D) → ℝ} {MBar : Matrix (Fin D) (Fin D) ℝ}
    {θ_t expHg expG : EuclideanSpace ℝ (Fin D)} {η : ℝ}
    (hMBar : MBar.toEuclideanLin expG = -gradient L θ_t - η • expHg)
    (hinner : ⟪expHg, expG⟫_ℝ ≠ 0) :
    (stochasticMetric MBar expHg expG η).toEuclideanLin expG = -gradient L θ_t := by
  rw [stochasticMetric_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hMBar, toEuclideanLin_rankOneMatrix, smul_smul, div_mul_cancel₀ η hinner, sub_add_cancel]

/-- Stochastic natural gradient identity (with the minus sign repaired per Eq. (11)):
when `M = stochasticMetric MBar expHg expG η` is positive definite,
`MBar expG = -∇L(θ_t) - η expHg`, and `⟪expHg, expG⟫ ≠ 0`, we have
`expG = -M⁻¹ ∇L(θ_t)`. -/
theorem expected_update_eq_neg_inv_stochasticMetric {D : ℕ}
    {L : EuclideanSpace ℝ (Fin D) → ℝ} {MBar : Matrix (Fin D) (Fin D) ℝ}
    {θ_t expHg expG : EuclideanSpace ℝ (Fin D)} {η : ℝ}
    (hM : (stochasticMetric MBar expHg expG η).PosDef)
    (hMBar : MBar.toEuclideanLin expG = -gradient L θ_t - η • expHg)
    (hinner : ⟪expHg, expG⟫_ℝ ≠ 0) :
    expG = -((stochasticMetric MBar expHg expG η)⁻¹.toEuclideanLin (gradient L θ_t)) := by
  have hlin := toEuclideanLin_stochasticMetric_expected hMBar hinner
  have hinv := inv_toEuclideanLin_of_posDef_of_eq hM hlin
  rw [← map_neg, hinv]

private lemma l2_opNorm_rankOneMatrix_self_le {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) :
    ‖rankOneMatrix v v‖ ≤ ‖v‖ ^ 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖v‖) fun x ↦ ?_
  rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_rankOneMatrix, norm_smul, Real.norm_eq_abs]
  calc
    |⟪v, x⟫_ℝ| * ‖v‖ ≤ (‖v‖ * ‖x‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v x) (norm_nonneg v)
    _ = ‖v‖ ^ 2 * ‖x‖ := by ring

/-- **Small-$\eta$ Stochastic Natural Gradient Theorem**: when `⟪-∇L(θ_t), E[g]⟫ > 0`,
`‖H(η, ω) g(ω)‖ ≤ C` almost surely, and `‖E[H(η) g]‖ ≤ B |⟪E[H(η) g], E[g]⟫|`, for all
sufficiently small `η > 0` both `MBar(η)` and `M(η) = stochasticMetric (MBar η) (expHg η) expG η`
are positive definite and `E[g] = -M(η)⁻¹ ∇L(θ_t)`. -/
theorem exists_pos_forall_Ioo_stochastic_posDef {D : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {L : EuclideanSpace ℝ (Fin D) → ℝ} (θ_t : EuclideanSpace ℝ (Fin D))
    (g : Ω → EuclideanSpace ℝ (Fin D)) (H : ℝ → Ω → Matrix (Fin D) (Fin D) ℝ)
    (hyg : 0 < ⟪-gradient L θ_t, ∫ ω, g ω ∂μ⟫_ℝ) {γ C B : ℝ} (hγ : 0 < γ)
    (hC : ∀ η ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ ω ∂μ, ‖(H η ω).toEuclideanLin (g ω)‖ ≤ C)
    (hB : ∀ η ∈ Set.Ioo (0 : ℝ) 1,
      ‖∫ ω, (H η ω).toEuclideanLin (g ω) ∂μ‖ ≤
        B * |⟪∫ ω, (H η ω).toEuclideanLin (g ω) ∂μ, ∫ ω, g ω ∂μ⟫_ℝ|) :
    let expG : EuclideanSpace ℝ (Fin D) := ∫ ω, g ω ∂μ
    let expHg : ℝ → EuclideanSpace ℝ (Fin D) :=
      fun η ↦ ∫ ω, (H η ω).toEuclideanLin (g ω) ∂μ
    let yBar : ℝ → EuclideanSpace ℝ (Fin D) :=
      fun η ↦ -gradient L θ_t - η • expHg η
    let MBar : ℝ → Matrix (Fin D) (Fin D) ℝ :=
      fun η ↦ gammaMetric (yBar η) expG γ
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      0 < ⟪yBar η, expG⟫_ℝ ∧
        (MBar η).PosDef ∧
        (stochasticMetric (MBar η) (expHg η) expG η).PosDef ∧
        expG =
          -((stochasticMetric (MBar η) (expHg η) expG η)⁻¹.toEuclideanLin (gradient L θ_t)) := by
  dsimp only
  let expG : EuclideanSpace ℝ (Fin D) := ∫ ω, g ω ∂μ
  let expHg : ℝ → EuclideanSpace ℝ (Fin D) :=
    fun η ↦ ∫ ω, (H η ω).toEuclideanLin (g ω) ∂μ
  let yBar : ℝ → EuclideanSpace ℝ (Fin D) :=
    fun η ↦ -gradient L θ_t - η • expHg η
  let MBar : ℝ → Matrix (Fin D) (Fin D) ℝ :=
    fun η ↦ gammaMetric (yBar η) expG γ
  let M₀ : Matrix (Fin D) (Fin D) ℝ := gammaMetric (-gradient L θ_t) expG γ
  have hexpG_ne : expG ≠ 0 := by
    rintro h0
    have hyg' : 0 < ⟪-gradient L θ_t, expG⟫_ℝ := hyg
    rw [h0, inner_zero_right] at hyg'
    exact lt_irrefl 0 hyg'
  have hD : 1 ≤ D := by
    by_contra! hlt
    have hD0 : D = 0 := by omega
    subst hD0
    exact hexpG_ne (Subsingleton.elim expG 0)
  let hne : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  have hM₀_pos : M₀.PosDef := posDef_gammaMetric hyg hγ
  have hmin_pos : 0 <
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne M₀ hM₀_pos.isHermitian :=
    @Matrix.PosDef.minEigenvalue_pos ℝ (Fin D) _ _ _ hne M₀ hM₀_pos
  let C' : ℝ := max C 0
  let B' : ℝ := max B 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hexpHg_bound : ∀ η ∈ Set.Ioo (0 : ℝ) 1, ‖expHg η‖ ≤ C' := by
    intro η hη
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const (hC η hη)
    rw [probReal_univ, mul_one] at h1
    exact h1.trans (le_max_left C 0)
  have hyBar_lim : Filter.Tendsto yBar (nhdsWithin 0 (Set.Ioi 0)) (nhds (-gradient L θ_t)) := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT zero_lt_one
    have hbound : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖η • expHg η‖ ≤ η * C' := by
      filter_upwards [hIoo] with η hη
      rw [norm_smul, Real.norm_of_nonneg hη.1.le]
      exact mul_le_mul_of_nonneg_left (hexpHg_bound η hη) hη.1.le
    have hlim0 : Filter.Tendsto (fun η : ℝ ↦ η * C') (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [id_eq, zero_mul] using
        ((continuousAt_id (x := (0 : ℝ))).mul_const C').mono_left nhdsWithin_le_nhds
    have hsmul0 : Filter.Tendsto (fun η : ℝ ↦ η • expHg η)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim0
    simpa only [sub_zero] using tendsto_const_nhds.sub hsmul0
  have hMBar_lim : Filter.Tendsto MBar (nhdsWithin 0 (Set.Ioi 0)) (nhds M₀) :=
    (continuousAt_gammaMetric_left hyg γ).tendsto.comp hyBar_lim
  have hpert_lim : Filter.Tendsto
      (fun η : ℝ ↦ (η / ⟪expHg η, expG⟫_ℝ) • rankOneMatrix (expHg η) (expHg η))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT zero_lt_one
    have hbound : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ‖(η / ⟪expHg η, expG⟫_ℝ) • rankOneMatrix (expHg η) (expHg η)‖ ≤ η * (B' * C') := by
      filter_upwards [hIoo] with η hη
      rcases eq_or_ne ⟪expHg η, expG⟫_ℝ 0 with h0 | hne_in
      · have hnorm0 : ‖expHg η‖ ≤ 0 := by
          have hb := hB η hη
          rw [h0, abs_zero, mul_zero] at hb
          exact hb
        have hexp0 : expHg η = 0 := norm_le_zero_iff.mp hnorm0
        rw [hexp0, rankOneMatrix_def]
        simp only [WithLp.ofLp_zero, Matrix.vecMulVec_zero, smul_zero, norm_zero]
        exact mul_nonneg hη.1.le (mul_nonneg hB'_nn hC'_nn)
      · have habs_pos : 0 < |⟪expHg η, expG⟫_ℝ| := abs_pos.mpr hne_in
        have hB_le : ‖expHg η‖ ≤ B' * |⟪expHg η, expG⟫_ℝ| :=
          (hB η hη).trans (mul_le_mul_of_nonneg_right (le_max_left B 0) (abs_nonneg _))
        have hC_le : ‖expHg η‖ ≤ C' := hexpHg_bound η hη
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hη.1]
        calc
          (η / |⟪expHg η, expG⟫_ℝ|) * ‖rankOneMatrix (expHg η) (expHg η)‖
              ≤ (η / |⟪expHg η, expG⟫_ℝ|) * ‖expHg η‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (l2_opNorm_rankOneMatrix_self_le _)
                  (div_nonneg hη.1.le habs_pos.le)
          _ = η * ((‖expHg η‖ / |⟪expHg η, expG⟫_ℝ|) * ‖expHg η‖) := by ring
          _ ≤ η * (B' * C') :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul ((div_le_iff₀ habs_pos).mpr hB_le) hC_le (norm_nonneg _) hB'_nn)
                  hη.1.le
    have hlim0 : Filter.Tendsto (fun η : ℝ ↦ η * (B' * C'))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [id_eq, zero_mul] using
        ((continuousAt_id (x := (0 : ℝ))).mul_const (B' * C')).mono_left nhdsWithin_le_nhds
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim0
  have hM_lim : Filter.Tendsto
      (fun η ↦ stochasticMetric (MBar η) (expHg η) expG η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds M₀) := by
    have heq : (fun η ↦ stochasticMetric (MBar η) (expHg η) expG η) =
        fun η ↦ MBar η + (η / ⟪expHg η, expG⟫_ℝ) • rankOneMatrix (expHg η) (expHg η) := by
      ext η
      rw [stochasticMetric_def]
    rw [heq]
    simpa only [add_zero] using hMBar_lim.add hpert_lim
  have hinner_lim : Filter.Tendsto (fun η ↦ ⟪yBar η, expG⟫_ℝ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪-gradient L θ_t, expG⟫_ℝ) :=
    ((continuous_id.inner continuous_const).tendsto _).comp hyBar_lim
  have hev_inner : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ⟪yBar η, expG⟫_ℝ :=
    hinner_lim.eventually (Ioi_mem_nhds hyg)
  have hdiff_lim : Filter.Tendsto
      (fun η ↦ ‖M₀ - stochasticMetric (MBar η) (expHg η) expG η‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hM_lim
    simpa only [norm_sub_rev] using hM_lim
  have hev_norm : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖M₀ - stochasticMetric (MBar η) (expHg η) expG η‖ ≤
        (1 / 2 : ℝ) *
          @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne M₀ hM₀_pos.isHermitian :=
    hdiff_lim.eventually (ge_mem_nhds (mul_pos (by norm_num) hmin_pos))
  have hev_Ioo : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), η ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hev_Ioo.and (hev_inner.and hev_norm)))
  refine ⟨δ, hδ_pos, fun η ⟨hη_pos, hη_lt⟩ ↦ ?_⟩
  have hdist : dist η 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact hη_lt
  obtain ⟨hη_Ioo, hyg_η, hnorm_η⟩ := hδ_ball hdist hη_pos
  have hMBar_pos : (MBar η).PosDef := posDef_gammaMetric hyg_η hγ
  have hM_herm : (stochasticMetric (MBar η) (expHg η) expG η).IsHermitian :=
    isHermitian_stochasticMetric (isHermitian_gammaMetric (yBar η) expG γ) (expHg η) expG η
  have hM_pos : (stochasticMetric (MBar η) (expHg η) expG η).PosDef :=
    @Matrix.PosDef.posDef_of_l2_opNorm_sub_le ℝ (Fin D) _ _ _ hne M₀
      (stochasticMetric (MBar η) (expHg η) expG η) hM₀_pos hM_herm (1 / 2) (by norm_num) hnorm_η
  have hMBar_eq : (MBar η).toEuclideanLin expG = -gradient L θ_t - η • expHg η :=
    toEuclideanLin_gammaMetric_self hyg_η γ
  have hexp_eq : expG =
      -((stochasticMetric (MBar η) (expHg η) expG η)⁻¹.toEuclideanLin (gradient L θ_t)) := by
    rcases eq_or_ne ⟪expHg η, expG⟫_ℝ 0 with h0 | hne_in
    · have hnorm0 : ‖expHg η‖ ≤ 0 := by
        have hb := hB η hη_Ioo
        rw [h0, abs_zero, mul_zero] at hb
        exact hb
      have hexp0 : expHg η = 0 := norm_le_zero_iff.mp hnorm0
      have hM_eq : stochasticMetric (MBar η) (expHg η) expG η = MBar η := by
        rw [hexp0, stochasticMetric_zero_left]
      rw [hM_eq]
      have hMBar_eq' : (MBar η).toEuclideanLin expG = -gradient L θ_t := by
        rw [hMBar_eq, hexp0, smul_zero, sub_zero]
      have hinv := inv_toEuclideanLin_of_posDef_of_eq hMBar_pos hMBar_eq'
      rw [← map_neg, hinv]
    · exact expected_update_eq_neg_inv_stochasticMetric hM_pos hMBar_eq hne_in
  exact ⟨hyg_η, hMBar_pos, hM_pos, hexp_eq⟩

/-- **Small-$\eta$ Stochastic Natural Gradient Theorem (positive correlation case)**: when
`⟪-∇L(θ_t), E[g]⟫ > 0`, `‖H(ω) g(ω)‖ ≤ C` almost surely, and `⟪E[H g], E[g]⟫ > 0`, for all
sufficiently small `η > 0` both `MBar(η)` and `M(η) = stochasticMetric (MBar η) expHg expG η`
are positive definite and `E[g] = -M(η)⁻¹ ∇L(θ_t)`. -/
theorem exists_pos_forall_Ioo_stochastic_posDef_of_inner_pos {D : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {L : EuclideanSpace ℝ (Fin D) → ℝ} (θ_t : EuclideanSpace ℝ (Fin D))
    (g : Ω → EuclideanSpace ℝ (Fin D)) (H : Ω → Matrix (Fin D) (Fin D) ℝ)
    (hyg : 0 < ⟪-gradient L θ_t, ∫ ω, g ω ∂μ⟫_ℝ) {γ C : ℝ} (hγ : 0 < γ)
    (hC : ∀ᵐ ω ∂μ, ‖(H ω).toEuclideanLin (g ω)‖ ≤ C)
    (hHg : 0 < ⟪∫ ω, (H ω).toEuclideanLin (g ω) ∂μ, ∫ ω, g ω ∂μ⟫_ℝ) :
    let expG : EuclideanSpace ℝ (Fin D) := ∫ ω, g ω ∂μ
    let expHg : EuclideanSpace ℝ (Fin D) := ∫ ω, (H ω).toEuclideanLin (g ω) ∂μ
    let yBar : ℝ → EuclideanSpace ℝ (Fin D) :=
      fun η ↦ -gradient L θ_t - η • expHg
    let MBar : ℝ → Matrix (Fin D) (Fin D) ℝ :=
      fun η ↦ gammaMetric (yBar η) expG γ
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      0 < ⟪yBar η, expG⟫_ℝ ∧
        (MBar η).PosDef ∧
        (stochasticMetric (MBar η) expHg expG η).PosDef ∧
        expG =
          -((stochasticMetric (MBar η) expHg expG η)⁻¹.toEuclideanLin (gradient L θ_t)) := by
  let expG : EuclideanSpace ℝ (Fin D) := ∫ ω, g ω ∂μ
  let expHg : EuclideanSpace ℝ (Fin D) := ∫ ω, (H ω).toEuclideanLin (g ω) ∂μ
  refine exists_pos_forall_Ioo_stochastic_posDef μ θ_t g (fun _ ↦ H) hyg hγ
    (B := ‖expHg‖ / ⟪expHg, expG⟫_ℝ) (fun _ _ ↦ hC) (fun _ _ ↦ ?_)
  change ‖expHg‖ ≤ (‖expHg‖ / ⟪expHg, expG⟫_ℝ) * |⟪expHg, expG⟫_ℝ|
  rw [abs_of_pos hHg, div_mul_cancel₀ _ hHg.ne']

end StochasticLearningRules

end Papers.arxiv_2409_16422
