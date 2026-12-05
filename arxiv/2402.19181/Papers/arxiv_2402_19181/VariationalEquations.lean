module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19181.EquationsOfMotion

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Potential Hessian, Parameter Sensitivities, and HR4BP Variational System

This module formalizes the spatial Hessian `[∇∇V]` of the HR4BP effective potential, exact partial
derivatives with respect to `m` and `μ`, the isometric 6D phase-space equivalence `stateEquiv6`,
the `6 × 6` state Jacobian `[A]`, the `6 × 2` parameter sensitivity matrix `[C]`, and the coupled
state-transition variational ODE system (`arXiv:2402.19181`, Section 2.1 and Appendix A).

## Main declarations

- **Potential Hessian and parameter derivatives**: `hr4bpHessianPotential`,
  `transpose_hr4bpHessianPotential`, `hasFDerivAt_hr4bpGradPotential`, `hr4bpPrimaryNorm1DerivM`,
  `hr4bpPrimaryNorm2DerivM`, `hr4bpPrimaryNorm1DerivMu`, `hr4bpPrimaryNorm2DerivMu`,
  `hasDerivAt_norm_hr4bpPrimaryVec1_m`, `hasDerivAt_norm_hr4bpPrimaryVec2_m`,
  `hasDerivAt_norm_hr4bpPrimaryVec1_mu`, `hasDerivAt_norm_hr4bpPrimaryVec2_mu`,
  `hr4bpGradPotentialDerivM`, `hasDerivAt_hr4bpGradPotential_m`, `hr4bpGradPotentialDerivMu`,
  `hasDerivAt_hr4bpGradPotential_mu`.
- **Six-dimensional variational system**: `stateEquiv6`, `norm_sq_stateEquiv6`,
  `hr4bpVectorField6`, `hr4bpJacobianA`, `hasFDerivAt_hr4bpVectorField6`, `hr4bpParamMatrixC`,
  `hasDerivAt_hr4bpVectorField6_m`, `hasDerivAt_hr4bpVectorField6_mu`, `IsHr4bpVariationalSolution`.

## Source correspondence

- `2_1_H4EM.tex`: `\label{eqn:HR4BPEOM}`.
- `A1_HEOM.tex`: `\label{eqn:EOMD2}`, `\label{eqn:EOMD4}`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_19181

/-! ### 3. Potential Hessian and Parameter Partial Derivatives -/

/-- Spatial Hessian matrix $[\nabla \nabla V] \in \mathbb{R}^{3 \times 3}$ of the HR4BP effective
potential. -/
def hr4bpHessianPotential (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 + 2 * m + (3 / 2 : ℝ) * m ^ 2 * (1 + Real.cos (2 * τ)),
      -(3 / 2 : ℝ) * m ^ 2 * Real.sin (2 * τ), 0],
    ![-(3 / 2 : ℝ) * m ^ 2 * Real.sin (2 * τ),
      1 + 2 * m + (3 / 2 : ℝ) * m ^ 2 * (1 - Real.cos (2 * τ)), 0], ![0, 0, -(m ^ 2)]] -
    (hvoMassScaleRatio m *
      ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3 + μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3)) • 1 +
    (3 * hvoMassScaleRatio m * ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 5)) •
      vecOuterProd (hr4bpPrimaryVec1 μ m τ r) (hr4bpPrimaryVec1 μ m τ r) +
    (3 * hvoMassScaleRatio m * (μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 5)) •
      vecOuterProd (hr4bpPrimaryVec2 μ m τ r) (hr4bpPrimaryVec2 μ m τ r)

lemma hr4bpHessianPotential_def (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpHessianPotential μ m τ r =
      Matrix.of ![![1 + 2 * m + (3 / 2 : ℝ) * m ^ 2 * (1 + Real.cos (2 * τ)),
          -(3 / 2 : ℝ) * m ^ 2 * Real.sin (2 * τ), 0],
        ![-(3 / 2 : ℝ) * m ^ 2 * Real.sin (2 * τ),
          1 + 2 * m + (3 / 2 : ℝ) * m ^ 2 * (1 - Real.cos (2 * τ)), 0], ![0, 0, -(m ^ 2)]] -
        (hvoMassScaleRatio m *
          ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3 + μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3)) • 1 +
        (3 * hvoMassScaleRatio m * ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 5)) •
          vecOuterProd (hr4bpPrimaryVec1 μ m τ r) (hr4bpPrimaryVec1 μ m τ r) +
        (3 * hvoMassScaleRatio m * (μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 5)) •
          vecOuterProd (hr4bpPrimaryVec2 μ m τ r) (hr4bpPrimaryVec2 μ m τ r) := by rfl

/-- For $0 < m < 3$, `hr4bpHessianPotential` equals the literal $m^2 / a_0(m)^3$ Hessian formula. -/
theorem hr4bpHessianPotential_eq_div_hvoScaleA0_cube {μ m τ : ℝ} (hm0 : 0 < m) (hm3 : m < 3)
    (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpHessianPotential μ m τ r =
      Matrix.of ![![1 + 2 * m + (3 / 2 : ℝ) * m ^ 2 * (1 + Real.cos (2 * τ)),
          -(3 / 2 : ℝ) * m ^ 2 * Real.sin (2 * τ), 0],
        ![-(3 / 2 : ℝ) * m ^ 2 * Real.sin (2 * τ),
          1 + 2 * m + (3 / 2 : ℝ) * m ^ 2 * (1 - Real.cos (2 * τ)), 0], ![0, 0, -(m ^ 2)]] -
        ((m ^ 2 / (hvoScaleA0 m) ^ 3) *
          ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3 + μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3)) • 1 +
        (3 * (m ^ 2 / (hvoScaleA0 m) ^ 3) * ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 5)) •
          vecOuterProd (hr4bpPrimaryVec1 μ m τ r) (hr4bpPrimaryVec1 μ m τ r) +
        (3 * (m ^ 2 / (hvoScaleA0 m) ^ 3) * (μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 5)) •
          vecOuterProd (hr4bpPrimaryVec2 μ m τ r) (hr4bpPrimaryVec2 μ m τ r) := by
  rw [hr4bpHessianPotential_def, div_hvoScaleA0_cube_eq_hvoMassScaleRatio hm0 hm3]

/-- Symmetry of the HR4BP effective-potential Hessian matrix. -/
@[simp] theorem transpose_hr4bpHessianPotential (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    (hr4bpHessianPotential μ m τ r).transpose = hr4bpHessianPotential μ m τ r := by
  rw [hr4bpHessianPotential_def, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
    transpose_vecOuterProd, transpose_vecOuterProd]
  congr 3; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Away from the two primaries, `hr4bpGradPotential μ m τ` is Fréchet-differentiable at `r` with
derivative given by `hr4bpHessianPotential μ m τ r`. -/
theorem hasFDerivAt_hr4bpGradPotential {μ m τ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (h1 : hr4bpPrimaryVec1 μ m τ r ≠ 0) (h2 : hr4bpPrimaryVec2 μ m τ r ≠ 0) :
    HasFDerivAt (hr4bpGradPotential μ m τ)
      (Matrix.toEuclideanLin (hr4bpHessianPotential μ m τ r)).toContinuousLinearMap r := by
  let Mq : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
    ![![1 + 2 * m + (3 / 2 : ℝ) * m ^ 2 * (1 + Real.cos (2 * τ)),
        -(3 / 2 : ℝ) * m ^ 2 * Real.sin (2 * τ), 0],
      ![-(3 / 2 : ℝ) * m ^ 2 * Real.sin (2 * τ),
        1 + 2 * m + (3 / 2 : ℝ) * m ^ 2 * (1 - Real.cos (2 * τ)), 0],
      ![0, 0, -(m ^ 2)]]
  let Lq : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toEuclideanLin Mq).toContinuousLinearMap
  have hq : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (!₂[(1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * x 0 +
            (3 / 2 : ℝ) * m ^ 2 * (x 0 * Real.cos (2 * τ) - x 1 * Real.sin (2 * τ)),
          (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * x 1 -
            (3 / 2 : ℝ) * m ^ 2 * (x 1 * Real.cos (2 * τ) + x 0 * Real.sin (2 * τ)),
          -(m ^ 2) * x 2] : EuclideanSpace ℝ (Fin 3))) Lq r := by
    refine Lq.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    ext i; fin_cases i <;>
      simp [Lq, Mq, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three,
        PiLp.toLp_apply] <;> ring
  have h1' : r + μ • (iHat + hillVariationOrbit τ m) ≠ 0 := by rwa [← hr4bpPrimaryVec1_def]
  have h2' : r - (1 - μ) • (iHat + hillVariationOrbit τ m) ≠ 0 := by rwa [← hr4bpPrimaryVec2_def]
  have hg1 := (hasFDerivAt_neg_inv_norm_cube_smul_add_const h1').const_smul
    (hvoMassScaleRatio m * (1 - μ))
  have hg2 := (hasFDerivAt_neg_inv_norm_cube_smul_sub_const h2').const_smul
    (hvoMassScaleRatio m * μ)
  have hcomb : HasFDerivAt (hr4bpGradPotential μ m τ) _ r :=
    ((hq.add hg1).add hg2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      ext i; simp only [hr4bpGradPotential_def, hr4bpPrimaryVec1_def, hr4bpPrimaryVec2_def,
        Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, div_eq_mul_inv]; ring)
  refine hcomb.congr_fderiv ?_
  ext w i
  simp only [hr4bpHessianPotential_def, hr4bpPrimaryVec1_def, hr4bpPrimaryVec2_def, Lq, Mq,
    add_apply, sub_apply, smul_apply, LinearMap.coe_toContinuousLinearMap', map_add, map_sub,
    map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

/-- Partial derivative $\partial R_{1 - \mu} / \partial m =
(\mu / R_{1 - \mu}) \langle \bm{R}_{1 - \mu}, \partial \bar{\bm{\rho}} / \partial m \rangle$. -/
def hr4bpPrimaryNorm1DerivM (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (μ / ‖hr4bpPrimaryVec1 μ m τ r‖) *
    inner ℝ (hr4bpPrimaryVec1 μ m τ r) (hillVariationOrbitDerivM τ m)
lemma hr4bpPrimaryNorm1DerivM_def (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryNorm1DerivM μ m τ r = (μ / ‖hr4bpPrimaryVec1 μ m τ r‖) *
      inner ℝ (hr4bpPrimaryVec1 μ m τ r) (hillVariationOrbitDerivM τ m) := by rfl

/-- Partial derivative $\partial R_\mu / \partial m =
-((1 - \mu) / R_\mu) \langle \bm{R}_\mu, \partial \bar{\bm{\rho}} / \partial m \rangle$. -/
def hr4bpPrimaryNorm2DerivM (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -((1 - μ) / ‖hr4bpPrimaryVec2 μ m τ r‖) *
    inner ℝ (hr4bpPrimaryVec2 μ m τ r) (hillVariationOrbitDerivM τ m)
lemma hr4bpPrimaryNorm2DerivM_def (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryNorm2DerivM μ m τ r = -((1 - μ) / ‖hr4bpPrimaryVec2 μ m τ r‖) *
      inner ℝ (hr4bpPrimaryVec2 μ m τ r) (hillVariationOrbitDerivM τ m) := by rfl

/-- Partial derivative $\partial R_{1 - \mu} / \partial \mu =
(1 / R_{1 - \mu}) \langle \bm{R}_{1 - \mu}, \hat{\bm{\imath}}_m + \bar{\bm{\rho}} \rangle$. -/
def hr4bpPrimaryNorm1DerivMu (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / ‖hr4bpPrimaryVec1 μ m τ r‖) *
    inner ℝ (hr4bpPrimaryVec1 μ m τ r) (iHat + hillVariationOrbit τ m)
lemma hr4bpPrimaryNorm1DerivMu_def (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryNorm1DerivMu μ m τ r = (1 / ‖hr4bpPrimaryVec1 μ m τ r‖) *
      inner ℝ (hr4bpPrimaryVec1 μ m τ r) (iHat + hillVariationOrbit τ m) := by rfl

/-- Partial derivative $\partial R_\mu / \partial \mu =
(1 / R_\mu) \langle \bm{R}_\mu, \hat{\bm{\imath}}_m + \bar{\bm{\rho}} \rangle$. -/
def hr4bpPrimaryNorm2DerivMu (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / ‖hr4bpPrimaryVec2 μ m τ r‖) *
    inner ℝ (hr4bpPrimaryVec2 μ m τ r) (iHat + hillVariationOrbit τ m)
lemma hr4bpPrimaryNorm2DerivMu_def (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryNorm2DerivMu μ m τ r = (1 / ‖hr4bpPrimaryVec2 μ m τ r‖) *
      inner ℝ (hr4bpPrimaryVec2 μ m τ r) (iHat + hillVariationOrbit τ m) := by rfl

private lemma hasDerivAt_hr4bpPrimaryVec1_m (μ τ : ℝ) {m : ℝ} (hm : m ≠ 3)
    (r : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun m' ↦ hr4bpPrimaryVec1 μ m' τ r) (μ • hillVariationOrbitDerivM τ m) m := by
  have hρ := HasDerivAt.const_smul μ
    ((hasDerivAt_const m iHat).fun_add (hasDerivAt_hillVariationOrbit_m τ hm))
  simpa [hr4bpPrimaryVec1_def] using (hasDerivAt_const m r).fun_add hρ

private lemma hasDerivAt_hr4bpPrimaryVec2_m (μ τ : ℝ) {m : ℝ} (hm : m ≠ 3)
    (r : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun m' ↦ hr4bpPrimaryVec2 μ m' τ r)
      (-((1 - μ) • hillVariationOrbitDerivM τ m)) m := by
  have hρ := HasDerivAt.const_smul (1 - μ)
    ((hasDerivAt_const m iHat).fun_add (hasDerivAt_hillVariationOrbit_m τ hm))
  simpa [hr4bpPrimaryVec2_def] using (hasDerivAt_const m r).fun_sub hρ

private lemma hasDerivAt_hr4bpPrimaryVec1_mu (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun μ' ↦ hr4bpPrimaryVec1 μ' m τ r) (iHat + hillVariationOrbit τ m) μ := by
  rw [show (fun μ' ↦ hr4bpPrimaryVec1 μ' m τ r) =
    fun i ↦ r + i • (iHat + hillVariationOrbit τ m) from
      funext fun i ↦ hr4bpPrimaryVec1_def i m τ r]
  exact ((hasDerivAt_const μ r).fun_add
    (HasDerivAt.smul_const (hasDerivAt_id' μ) (iHat + hillVariationOrbit τ m))).congr_deriv
    (by rw [one_smul, zero_add])

private lemma hasDerivAt_hr4bpPrimaryVec2_mu (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun μ' ↦ hr4bpPrimaryVec2 μ' m τ r) (iHat + hillVariationOrbit τ m) μ := by
  rw [show (fun μ' ↦ hr4bpPrimaryVec2 μ' m τ r) =
    fun i ↦ r - (1 - i) • (iHat + hillVariationOrbit τ m) from
      funext fun i ↦ hr4bpPrimaryVec2_def i m τ r]
  have hlin : HasDerivAt (fun μ' : ℝ ↦ 1 - μ') (-1) μ := by
    simpa using (hasDerivAt_const μ (1 : ℝ)).fun_sub (hasDerivAt_id' μ)
  exact ((hasDerivAt_const μ r).fun_sub
    (HasDerivAt.smul_const hlin (iHat + hillVariationOrbit τ m))).congr_deriv
    (by rw [neg_one_smul, sub_neg_eq_add, zero_add])

/-- Exact partial derivative of $R_{1 - \mu} = \|\bm{R}_{1 - \mu}\|$ with respect to $m$ for
$m \neq 3$ away from $P_1$. -/
theorem hasDerivAt_norm_hr4bpPrimaryVec1_m {μ m τ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hm : m ≠ 3) (h1 : hr4bpPrimaryVec1 μ m τ r ≠ 0) :
    HasDerivAt (fun m' ↦ ‖hr4bpPrimaryVec1 μ m' τ r‖) (hr4bpPrimaryNorm1DerivM μ m τ r) m := by
  refine (hasDerivAt_norm_euclid (hasDerivAt_hr4bpPrimaryVec1_m μ τ hm r) h1).congr_deriv ?_
  rw [hr4bpPrimaryNorm1DerivM_def, inner_smul_right]; ring

/-- Exact partial derivative of $R_\mu = \|\bm{R}_\mu\|$ with respect to $m$ for $m \neq 3$ away
from $P_2$. -/
theorem hasDerivAt_norm_hr4bpPrimaryVec2_m {μ m τ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hm : m ≠ 3) (h2 : hr4bpPrimaryVec2 μ m τ r ≠ 0) :
    HasDerivAt (fun m' ↦ ‖hr4bpPrimaryVec2 μ m' τ r‖) (hr4bpPrimaryNorm2DerivM μ m τ r) m := by
  refine (hasDerivAt_norm_euclid (hasDerivAt_hr4bpPrimaryVec2_m μ τ hm r) h2).congr_deriv ?_
  rw [hr4bpPrimaryNorm2DerivM_def, inner_neg_right, inner_smul_right]; ring

/-- Exact partial derivative of $R_{1 - \mu} = \|\bm{R}_{1 - \mu}\|$ with respect to $\mu$ away from
$P_1$. -/
theorem hasDerivAt_norm_hr4bpPrimaryVec1_mu {μ m τ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (h1 : hr4bpPrimaryVec1 μ m τ r ≠ 0) :
    HasDerivAt (fun μ' ↦ ‖hr4bpPrimaryVec1 μ' m τ r‖) (hr4bpPrimaryNorm1DerivMu μ m τ r) μ := by
  refine (hasDerivAt_norm_euclid (hasDerivAt_hr4bpPrimaryVec1_mu μ m τ r) h1).congr_deriv ?_
  rw [hr4bpPrimaryNorm1DerivMu_def]; ring

/-- Exact partial derivative of $R_\mu = \|\bm{R}_\mu\|$ with respect to $\mu$ away from $P_2$. -/
theorem hasDerivAt_norm_hr4bpPrimaryVec2_mu {μ m τ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (h2 : hr4bpPrimaryVec2 μ m τ r ≠ 0) :
    HasDerivAt (fun μ' ↦ ‖hr4bpPrimaryVec2 μ' m τ r‖) (hr4bpPrimaryNorm2DerivMu μ m τ r) μ := by
  refine (hasDerivAt_norm_euclid (hasDerivAt_hr4bpPrimaryVec2_mu μ m τ r) h2).congr_deriv ?_
  rw [hr4bpPrimaryNorm2DerivMu_def]; ring

/-- Partial derivative $V_{\bm{r} m} = \partial (\nabla V) / \partial m$ of the HR4BP potential
gradient with respect to $m$. -/
def hr4bpGradPotentialDerivM (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
    !₂[(2 + 3 * m) * r 0 + 3 * m * (r 0 * Real.cos (2 * τ) - r 1 * Real.sin (2 * τ)),
      (2 + 3 * m) * r 1 - 3 * m * (r 1 * Real.cos (2 * τ) + r 0 * Real.sin (2 * τ)), -2 * m * r 2] +
    ((m ^ 2 / (hvoScaleA0 m) ^ 3) *
      ((1 - μ) * μ / (‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3 * ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3)) *
      (‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3 - ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3)) •
      hillVariationOrbitDerivM τ m +
    ((m / (hvoScaleA0 m) ^ 4) * ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 4) *
      (3 * m * hvoScaleA0 m * hr4bpPrimaryNorm1DerivM μ m τ r -
        2 * hvoScaleA0 m * ‖hr4bpPrimaryVec1 μ m τ r‖ +
        3 * m * ‖hr4bpPrimaryVec1 μ m τ r‖ * hvoScaleA0Deriv m)) • hr4bpPrimaryVec1 μ m τ r +
    ((m / (hvoScaleA0 m) ^ 4) * (μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 4) *
      (3 * m * hvoScaleA0 m * hr4bpPrimaryNorm2DerivM μ m τ r -
        2 * hvoScaleA0 m * ‖hr4bpPrimaryVec2 μ m τ r‖ +
        3 * m * ‖hr4bpPrimaryVec2 μ m τ r‖ * hvoScaleA0Deriv m)) • hr4bpPrimaryVec2 μ m τ r

lemma hr4bpGradPotentialDerivM_def (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpGradPotentialDerivM μ m τ r =
      !₂[(2 + 3 * m) * r 0 + 3 * m * (r 0 * Real.cos (2 * τ) - r 1 * Real.sin (2 * τ)),
        (2 + 3 * m) * r 1 - 3 * m * (r 1 * Real.cos (2 * τ) + r 0 * Real.sin (2 * τ)),
        -2 * m * r 2] +
        ((m ^ 2 / (hvoScaleA0 m) ^ 3) *
          ((1 - μ) * μ / (‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3 * ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3)) *
          (‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3 - ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3)) •
          hillVariationOrbitDerivM τ m +
        ((m / (hvoScaleA0 m) ^ 4) * ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 4) *
          (3 * m * hvoScaleA0 m * hr4bpPrimaryNorm1DerivM μ m τ r -
            2 * hvoScaleA0 m * ‖hr4bpPrimaryVec1 μ m τ r‖ +
            3 * m * ‖hr4bpPrimaryVec1 μ m τ r‖ * hvoScaleA0Deriv m)) • hr4bpPrimaryVec1 μ m τ r +
        ((m / (hvoScaleA0 m) ^ 4) * (μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 4) *
          (3 * m * hvoScaleA0 m * hr4bpPrimaryNorm2DerivM μ m τ r -
            2 * hvoScaleA0 m * ‖hr4bpPrimaryVec2 μ m τ r‖ +
            3 * m * ‖hr4bpPrimaryVec2 μ m τ r‖ * hvoScaleA0Deriv m)) •
          hr4bpPrimaryVec2 μ m τ r := by rfl

private lemma hasDerivAt_hvoMassScaleRatio {m : ℝ} (hm0 : 0 < m) (hm_half : m ≤ 1 / 2) :
    HasDerivAt hvoMassScaleRatio
      ((2 * m * hvoScaleA0 m - 3 * m ^ 2 * hvoScaleA0Deriv m) / (hvoScaleA0 m) ^ 4) m := by
  have hm3 : m < 3 := by linarith
  have ha0_ne : hvoScaleA0 m ≠ 0 := (hvoScaleA0_pos hm0 hm_half).ne'
  have ha0_cube := HasDerivAt.pow (hasDerivAt_hvoScaleA0 hm0 hm3) 3
  have hdiv := (hasDerivAt_pow 2 m).fun_div ha0_cube (pow_ne_zero 3 ha0_ne)
  have hev : (fun m' ↦ m' ^ 2 / (hvoScaleA0 m') ^ 3) =ᶠ[nhds m] hvoMassScaleRatio := by
    filter_upwards [Ioo_mem_nhds hm0 hm3] with m' hm'
    exact div_hvoScaleA0_cube_eq_hvoMassScaleRatio hm'.1 hm'.2
  refine (hdiv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat]; field_simp [ha0_ne]; ring

/-- Exact partial derivative of `hr4bpGradPotential` with respect to $m$ on $0 < m \le 1 / 2$ away
from the two primaries. -/
theorem hasDerivAt_hr4bpGradPotential_m {μ m τ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hm0 : 0 < m) (hm_half : m ≤ 1 / 2)
    (h1 : hr4bpPrimaryVec1 μ m τ r ≠ 0) (h2 : hr4bpPrimaryVec2 μ m τ r ≠ 0) :
    HasDerivAt (fun m' ↦ hr4bpGradPotential μ m' τ r) (hr4bpGradPotentialDerivM μ m τ r) m := by
  have hm3 : m < 3 := by linarith
  have hm_ne : m ≠ 3 := hm3.ne
  have ha0_ne : hvoScaleA0 m ≠ 0 := (hvoScaleA0_pos hm0 hm_half).ne'
  have hR1_ne : ‖hr4bpPrimaryVec1 μ m τ r‖ ≠ 0 := norm_ne_zero_iff.mpr h1
  have hR2_ne : ‖hr4bpPrimaryVec2 μ m τ r‖ ≠ 0 := norm_ne_zero_iff.mpr h2
  let v₀ : EuclideanSpace ℝ (Fin 3) := !₂[r 0, r 1, 0]
  let v₁ : EuclideanSpace ℝ (Fin 3) := !₂[2 * r 0, 2 * r 1, 0]
  let v₂ : EuclideanSpace ℝ (Fin 3) :=
    !₂[(3 / 2 : ℝ) * r 0 + (3 / 2 : ℝ) * (r 0 * Real.cos (2 * τ) - r 1 * Real.sin (2 * τ)),
      (3 / 2 : ℝ) * r 1 - (3 / 2 : ℝ) * (r 1 * Real.cos (2 * τ) + r 0 * Real.sin (2 * τ)), -r 2]
  have hquad := ((hasDerivAt_const m v₀).fun_add
    (HasDerivAt.smul_const (hasDerivAt_id' m) v₁)).fun_add
    (HasDerivAt.smul_const (hasDerivAt_pow 2 m) v₂)
  have hR1_cube := HasDerivAt.fun_pow (hasDerivAt_norm_hr4bpPrimaryVec1_m hm_ne h1) 3
  have hR2_cube := HasDerivAt.fun_pow (hasDerivAt_norm_hr4bpPrimaryVec2_m hm_ne h2) 3
  have hs1 := (HasDerivAt.mul_const (hasDerivAt_hvoMassScaleRatio hm0 hm_half) (1 - μ)).fun_div
    hR1_cube (pow_ne_zero 3 hR1_ne)
  have hs2 := (HasDerivAt.mul_const (hasDerivAt_hvoMassScaleRatio hm0 hm_half) μ).fun_div
    hR2_cube (pow_ne_zero 3 hR2_ne)
  have ht1 := HasDerivAt.fun_smul hs1 (hasDerivAt_hr4bpPrimaryVec1_m μ τ hm_ne r)
  have ht2 := HasDerivAt.fun_smul hs2 (hasDerivAt_hr4bpPrimaryVec2_m μ τ hm_ne r)
  have htot : HasDerivAt (fun m' ↦ hr4bpGradPotential μ m' τ r) _ m :=
    (hquad.fun_sub (ht1.fun_add ht2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun m' ↦ by
      ext i; fin_cases i <;> (
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v₀, v₁, v₂, hr4bpGradPotential_def,
          PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, div_eq_mul_inv]; ring))
  refine htot.congr_deriv ?_
  rw [← div_hvoScaleA0_cube_eq_hvoMassScaleRatio hm0 hm3]
  ext i; fin_cases i <;> (
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v₁, v₂, hr4bpGradPotentialDerivM_def,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, Nat.cast_ofNat]
    field_simp [ha0_ne, hR1_ne, hR2_ne]; ring)

/-- Partial derivative $V_{\bm{r} \mu} = \partial (\nabla V) / \partial \mu$ of the HR4BP potential
gradient with respect to $\mu$. -/
def hr4bpGradPotentialDerivMu (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (hvoMassScaleRatio m / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 4 *
    (‖hr4bpPrimaryVec1 μ m τ r‖ + 3 * (1 - μ) * hr4bpPrimaryNorm1DerivMu μ m τ r)) •
    hr4bpPrimaryVec1 μ m τ r +
  (hvoMassScaleRatio m / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 4 *
    (-‖hr4bpPrimaryVec2 μ m τ r‖ + 3 * μ * hr4bpPrimaryNorm2DerivMu μ m τ r)) •
    hr4bpPrimaryVec2 μ m τ r -
  (hvoMassScaleRatio m *
    ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3 + μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3)) •
    (hillVariationOrbit τ m + iHat)

lemma hr4bpGradPotentialDerivMu_def (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpGradPotentialDerivMu μ m τ r =
      (hvoMassScaleRatio m / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 4 *
        (‖hr4bpPrimaryVec1 μ m τ r‖ + 3 * (1 - μ) * hr4bpPrimaryNorm1DerivMu μ m τ r)) •
        hr4bpPrimaryVec1 μ m τ r +
      (hvoMassScaleRatio m / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 4 *
        (-‖hr4bpPrimaryVec2 μ m τ r‖ + 3 * μ * hr4bpPrimaryNorm2DerivMu μ m τ r)) •
        hr4bpPrimaryVec2 μ m τ r -
      (hvoMassScaleRatio m *
        ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3 + μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3)) •
        (hillVariationOrbit τ m + iHat) := by rfl

/-- For $0 < m < 3$, `hr4bpGradPotentialDerivMu` equals the literal $m^2 / a_0(m)^3$ formula. -/
theorem hr4bpGradPotentialDerivMu_eq_div_hvoScaleA0_cube {μ m τ : ℝ} (hm0 : 0 < m) (hm3 : m < 3)
    (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpGradPotentialDerivMu μ m τ r =
      ((m ^ 2 / (hvoScaleA0 m) ^ 3) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 4 *
        (‖hr4bpPrimaryVec1 μ m τ r‖ + 3 * (1 - μ) * hr4bpPrimaryNorm1DerivMu μ m τ r)) •
        hr4bpPrimaryVec1 μ m τ r +
      ((m ^ 2 / (hvoScaleA0 m) ^ 3) / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 4 *
        (-‖hr4bpPrimaryVec2 μ m τ r‖ + 3 * μ * hr4bpPrimaryNorm2DerivMu μ m τ r)) •
        hr4bpPrimaryVec2 μ m τ r -
      ((m ^ 2 / (hvoScaleA0 m) ^ 3) *
        ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ r‖ ^ 3 + μ / ‖hr4bpPrimaryVec2 μ m τ r‖ ^ 3)) •
        (hillVariationOrbit τ m + iHat) := by
  rw [hr4bpGradPotentialDerivMu_def, div_hvoScaleA0_cube_eq_hvoMassScaleRatio hm0 hm3]

/-- Exact partial derivative of `hr4bpGradPotential` with respect to $\mu$ away from the two
primaries. -/
theorem hasDerivAt_hr4bpGradPotential_mu {μ m τ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (h1 : hr4bpPrimaryVec1 μ m τ r ≠ 0) (h2 : hr4bpPrimaryVec2 μ m τ r ≠ 0) :
    HasDerivAt (fun μ' ↦ hr4bpGradPotential μ' m τ r) (hr4bpGradPotentialDerivMu μ m τ r) μ := by
  have hR1_ne : ‖hr4bpPrimaryVec1 μ m τ r‖ ≠ 0 := norm_ne_zero_iff.mpr h1
  have hR2_ne : ‖hr4bpPrimaryVec2 μ m τ r‖ ≠ 0 := norm_ne_zero_iff.mpr h2
  have hR1_cube := HasDerivAt.pow (hasDerivAt_norm_hr4bpPrimaryVec1_mu h1) 3
  have hR2_cube := HasDerivAt.pow (hasDerivAt_norm_hr4bpPrimaryVec2_mu h2) 3
  have h1mmu : HasDerivAt (fun μ' : ℝ ↦ 1 - μ') (-1) μ := by
    simpa using (hasDerivAt_const μ (1 : ℝ)).fun_sub (hasDerivAt_id' μ)
  have hc1 := h1mmu.fun_div hR1_cube (pow_ne_zero 3 hR1_ne)
  have hc2 := (hasDerivAt_id' μ).fun_div hR2_cube (pow_ne_zero 3 hR2_ne)
  have ht1 := HasDerivAt.smul hc1 (hasDerivAt_hr4bpPrimaryVec1_mu μ m τ r)
  have ht2 := HasDerivAt.smul hc2 (hasDerivAt_hr4bpPrimaryVec2_mu μ m τ r)
  have hgrav := HasDerivAt.const_smul (hvoMassScaleRatio m) (ht1.fun_add ht2)
  have htot := (hasDerivAt_const μ
    (!₂[(1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * r 0 +
        (3 / 2 : ℝ) * m ^ 2 * (r 0 * Real.cos (2 * τ) - r 1 * Real.sin (2 * τ)),
      (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * r 1 -
        (3 / 2 : ℝ) * m ^ 2 * (r 1 * Real.cos (2 * τ) + r 0 * Real.sin (2 * τ)),
      -(m ^ 2) * r 2] : EuclideanSpace ℝ (Fin 3))).fun_sub hgrav
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun μ' ↦ by
    rw [hr4bpGradPotential_def]; rfl)).congr_deriv ?_
  ext i
  simp only [hr4bpGradPotentialDerivMu_def, Pi.pow_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, Nat.cast_ofNat]
  field_simp [hR1_ne, hR2_ne]; ring

/-! ### 4. Six-Dimensional State Equivalence and Variational System -/

private def stateLinearEquiv6 :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun X := WithLp.toLp 2 ![X.1 0, X.1 1, X.1 2, X.2 0, X.2 1, X.2 2]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun Y := (!₂[Y 0, Y 1, Y 2], !₂[Y 3, Y 4, Y 5])
  left_inv := fun ⟨_, _⟩ ↦ by ext i <;> (fin_cases i <;> rfl)
  right_inv _ := by ext i; fin_cases i <;> rfl

/-- Continuous linear equivalence between `(r, v)` in `EuclideanSpace ℝ (Fin 3) ×
EuclideanSpace ℝ (Fin 3)` and `[x, y, z, x', y', z']ᵀ : EuclideanSpace ℝ (Fin 6)`. -/
def stateEquiv6 :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] EuclideanSpace ℝ (Fin 6) where
  toLinearEquiv := stateLinearEquiv6
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> first
      | exact (PiLp.continuous_apply 2 _ _).comp continuous_fst
      | exact (PiLp.continuous_apply 2 _ _).comp continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) <;>
      (fin_cases i <;> exact PiLp.continuous_apply 2 _ _)

lemma stateEquiv6_apply (r v : EuclideanSpace ℝ (Fin 3)) :
    stateEquiv6 (r, v) = WithLp.toLp 2 ![r 0, r 1, r 2, v 0, v 1, v 2] := by rfl
@[simp] lemma stateEquiv6_apply_zero (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    stateEquiv6 X 0 = X.1 0 := by rfl
@[simp] lemma stateEquiv6_apply_one (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    stateEquiv6 X 1 = X.1 1 := by rfl
@[simp] lemma stateEquiv6_apply_two (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    stateEquiv6 X 2 = X.1 2 := by rfl
@[simp] lemma stateEquiv6_apply_three (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    stateEquiv6 X 3 = X.2 0 := by rfl
@[simp] lemma stateEquiv6_apply_four (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    stateEquiv6 X 4 = X.2 1 := by rfl
@[simp] lemma stateEquiv6_apply_five (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    stateEquiv6 X 5 = X.2 2 := by rfl
@[simp] lemma stateEquiv6_symm_fst (X : EuclideanSpace ℝ (Fin 6)) :
    (stateEquiv6.symm X).1 = !₂[X 0, X 1, X 2] := by rfl
@[simp] lemma stateEquiv6_symm_snd (X : EuclideanSpace ℝ (Fin 6)) :
    (stateEquiv6.symm X).2 = !₂[X 3, X 4, X 5] := by rfl

/-- Squared Euclidean norm identity `‖stateEquiv6 (r, v)‖ ^ 2 = ‖r‖ ^ 2 + ‖v‖ ^ 2`. -/
theorem norm_sq_stateEquiv6 (r v : EuclideanSpace ℝ (Fin 3)) :
    ‖stateEquiv6 (r, v)‖ ^ 2 = ‖r‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [stateEquiv6_apply_zero, stateEquiv6_apply_one, stateEquiv6_apply_two,
    stateEquiv6_apply_three, stateEquiv6_apply_four, stateEquiv6_apply_five]; ring

/-- Six-dimensional HR4BP state vector field $\bm{X}' = F(\bm{X})$ transported onto
`EuclideanSpace ℝ (Fin 6)` via `stateEquiv6`. -/
def hr4bpVectorField6 (μ m τ : ℝ) (X : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  stateEquiv6 (hr4bpVectorField μ m τ (stateEquiv6.symm X))

lemma hr4bpVectorField6_def (μ m τ : ℝ) (X : EuclideanSpace ℝ (Fin 6)) :
    hr4bpVectorField6 μ m τ X = stateEquiv6 (hr4bpVectorField μ m τ (stateEquiv6.symm X)) := by rfl
@[simp] lemma hr4bpVectorField6_zero_m (μ τ : ℝ) (X : EuclideanSpace ℝ (Fin 6)) :
    hr4bpVectorField6 μ 0 τ X = stateEquiv6 (cr3bpVectorField μ (stateEquiv6.symm X)) := by
  simp [hr4bpVectorField6_def]

/-- Six-by-six HR4BP state Jacobian matrix $[A]$ with blocks $[0_{3\times 3}, I_{3\times 3};
\nabla\nabla V, 2(1+m)[S]]$. -/
def hr4bpJacobianA (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 6) (Fin 6) ℝ :=
  let Vrr := hr4bpHessianPotential μ m τ r
  let S := (2 * (1 + m)) • coriolisMatrixS
  Matrix.of
    ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
      ![Vrr 0 0, Vrr 0 1, Vrr 0 2, S 0 0, S 0 1, S 0 2],
      ![Vrr 1 0, Vrr 1 1, Vrr 1 2, S 1 0, S 1 1, S 1 2],
      ![Vrr 2 0, Vrr 2 1, Vrr 2 2, S 2 0, S 2 1, S 2 2]]

lemma hr4bpJacobianA_def (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpJacobianA μ m τ r =
      let Vrr := hr4bpHessianPotential μ m τ r
      let S := (2 * (1 + m)) • coriolisMatrixS
      Matrix.of
        ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
          ![Vrr 0 0, Vrr 0 1, Vrr 0 2, S 0 0, S 0 1, S 0 2],
          ![Vrr 1 0, Vrr 1 1, Vrr 1 2, S 1 0, S 1 1, S 1 2],
          ![Vrr 2 0, Vrr 2 1, Vrr 2 2, S 2 0, S 2 1, S 2 2]] := by rfl

/-- Away from the two primaries, `hr4bpVectorField6 μ m τ` is Fréchet-differentiable at `X` with
Jacobian matrix `hr4bpJacobianA μ m τ (stateEquiv6.symm X).1`. -/
theorem hasFDerivAt_hr4bpVectorField6 {μ m τ : ℝ} {X : EuclideanSpace ℝ (Fin 6)}
    (h1 : hr4bpPrimaryVec1 μ m τ (stateEquiv6.symm X).1 ≠ 0)
    (h2 : hr4bpPrimaryVec2 μ m τ (stateEquiv6.symm X).1 ≠ 0) :
    HasFDerivAt (hr4bpVectorField6 μ m τ)
      (Matrix.toEuclideanLin (hr4bpJacobianA μ m τ (stateEquiv6.symm X).1)).toContinuousLinearMap
      X := by
  let Y := stateEquiv6.symm X
  let p1 := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
  let p2 := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
  let Lcor := ((Matrix.toEuclideanLin ((2 * (1 + m)) • coriolisMatrixS)).toContinuousLinearMap).comp
    p2
  have hcor : HasFDerivAt
      (fun Z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        -(2 * (1 + m)) • euclidCross omegaVec Z.2) Lcor Y :=
    Lcor.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z ↦
      (toEuclideanLin_coriolis_factor_smul m Z.2).symm)
  have hgrad := (hasFDerivAt_hr4bpGradPotential h1 h2).comp Y p1.hasFDerivAt
  have hvf : HasFDerivAt (hr4bpVectorField μ m τ)
      (p2.prod (Lcor +
        ((Matrix.toEuclideanLin (hr4bpHessianPotential μ m τ Y.1)).toContinuousLinearMap).comp p1))
      Y :=
    (p2.hasFDerivAt.prodMk (hcor.add hgrad)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun Z ↦ by simp [hr4bpVectorField_def, hr4bpAccel_def, p2])
  have h6 := stateEquiv6.hasFDerivAt.comp X (hvf.comp X stateEquiv6.symm.hasFDerivAt)
  refine h6.congr_fderiv ?_
  ext W i
  have hp1 : p1 (stateEquiv6.symm W) = !₂[W 0, W 1, W 2] := by rfl
  have hp2 : p2 (stateEquiv6.symm W) = !₂[W 3, W 4, W 5] := by rfl
  fin_cases i <;>
    first
    | (simp [p2, hr4bpJacobianA_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
        Fin.sum_univ_six, PiLp.toLp_apply]; done)
    | (simp only [Fin.reduceFinMk, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.prod_apply, add_apply, LinearMap.coe_toContinuousLinearMap', Lcor, Y,
        hp1, hp2, stateEquiv6_apply_three, stateEquiv6_apply_four, stateEquiv6_apply_five,
        stateEquiv6_symm_fst, hr4bpJacobianA_def, coriolisMatrixS_def, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three,
        PiLp.add_apply, PiLp.toLp_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]; ring)

/-- Six-by-two HR4BP parameter-sensitivity matrix
$[C] = [\partial \bm{X}' / \partial m \;\; \partial \bm{X}' / \partial \mu]$. -/
def hr4bpParamMatrixC (μ m τ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 6) (Fin 2) ℝ :=
  let cm := -(2 : ℝ) • euclidCross omegaVec X.2 + hr4bpGradPotentialDerivM μ m τ X.1
  let cmu := hr4bpGradPotentialDerivMu μ m τ X.1
  Matrix.of ![![0, 0], ![0, 0], ![0, 0], ![cm 0, cmu 0], ![cm 1, cmu 1], ![cm 2, cmu 2]]

lemma hr4bpParamMatrixC_def (μ m τ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpParamMatrixC μ m τ X =
      let cm := -(2 : ℝ) • euclidCross omegaVec X.2 + hr4bpGradPotentialDerivM μ m τ X.1
      let cmu := hr4bpGradPotentialDerivMu μ m τ X.1
      Matrix.of ![![0, 0], ![0, 0], ![0, 0], ![cm 0, cmu 0], ![cm 1, cmu 1], ![cm 2, cmu 2]] := by
  rfl

private lemma hasDerivAt_stateEquiv6_const_fst (c : EuclideanSpace ℝ (Fin 3))
    {f : ℝ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hf : HasDerivAt f d t₀) :
    HasDerivAt (fun t ↦ stateEquiv6 (c, f t)) (stateEquiv6 (0, d)) t₀ := by
  let L := stateEquiv6.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
  have h := (hasDerivAt_const t₀ (stateEquiv6 (c, 0))).fun_add (L.hasFDerivAt.comp_hasDerivAt t₀ hf)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · ext i; fin_cases i <;> simp [L]
  · ext i; fin_cases i <;> simp [L]

/-- Exact partial derivative of `hr4bpVectorField6` with respect to $m$ on $0 < m \le 1 / 2$ away
from the two primaries, matching column `0` of `hr4bpParamMatrixC`. -/
theorem hasDerivAt_hr4bpVectorField6_m {μ m τ : ℝ} {X : EuclideanSpace ℝ (Fin 6)}
    (hm0 : 0 < m) (hm_half : m ≤ 1 / 2)
    (h1 : hr4bpPrimaryVec1 μ m τ (stateEquiv6.symm X).1 ≠ 0)
    (h2 : hr4bpPrimaryVec2 μ m τ (stateEquiv6.symm X).1 ≠ 0) :
    HasDerivAt (fun m' ↦ hr4bpVectorField6 μ m' τ X)
      (WithLp.toLp 2 (fun i ↦ hr4bpParamMatrixC μ m τ (stateEquiv6.symm X) i 0)) m := by
  rw [show (fun m' ↦ hr4bpVectorField6 μ m' τ X) =
    fun t ↦ stateEquiv6 ((stateEquiv6.symm X).2,
      -(2 * (1 + t)) • euclidCross omegaVec (stateEquiv6.symm X).2 +
        hr4bpGradPotential μ t τ (stateEquiv6.symm X).1) from
      funext fun t ↦ by simp [hr4bpVectorField6_def, hr4bpVectorField_def, hr4bpAccel_def]]
  have h1m := (hasDerivAt_const m (1 : ℝ)).fun_add (hasDerivAt_id' m)
  have hlin : HasDerivAt (fun m' : ℝ ↦ -(2 * (1 + m'))) (-2) m :=
    (HasDerivAt.const_mul 2 h1m).neg.congr_deriv (by ring)
  have hcor := HasDerivAt.smul_const hlin (euclidCross omegaVec (stateEquiv6.symm X).2)
  have hacc := hcor.fun_add (hasDerivAt_hr4bpGradPotential_m hm0 hm_half h1 h2)
  refine (hasDerivAt_stateEquiv6_const_fst (stateEquiv6.symm X).2 hacc).congr_deriv ?_
  ext i; fin_cases i <;> simp [hr4bpParamMatrixC_def, neg_smul]

/-- Exact partial derivative of `hr4bpVectorField6` with respect to $\mu$ away from the two
primaries, matching column `1` of `hr4bpParamMatrixC`. -/
theorem hasDerivAt_hr4bpVectorField6_mu {μ m τ : ℝ} {X : EuclideanSpace ℝ (Fin 6)}
    (h1 : hr4bpPrimaryVec1 μ m τ (stateEquiv6.symm X).1 ≠ 0)
    (h2 : hr4bpPrimaryVec2 μ m τ (stateEquiv6.symm X).1 ≠ 0) :
    HasDerivAt (fun μ' ↦ hr4bpVectorField6 μ' m τ X)
      (WithLp.toLp 2 (fun i ↦ hr4bpParamMatrixC μ m τ (stateEquiv6.symm X) i 1)) μ := by
  rw [show (fun μ' ↦ hr4bpVectorField6 μ' m τ X) =
    fun t ↦ stateEquiv6 ((stateEquiv6.symm X).2,
      -(2 * (1 + m)) • euclidCross omegaVec (stateEquiv6.symm X).2 +
        hr4bpGradPotential t m τ (stateEquiv6.symm X).1) from
      funext fun t ↦ by simp [hr4bpVectorField6_def, hr4bpVectorField_def, hr4bpAccel_def]]
  have hacc := (hasDerivAt_const μ
    (-(2 * (1 + m)) • euclidCross omegaVec (stateEquiv6.symm X).2)).fun_add
    (hasDerivAt_hr4bpGradPotential_mu h1 h2)
  refine (hasDerivAt_stateEquiv6_const_fst (stateEquiv6.symm X).2 hacc).congr_deriv ?_
  ext i; fin_cases i <;> simp [hr4bpParamMatrixC_def]

/-- Coupled HR4BP trajectory, $6 \times 6$ state transition matrix $[\Phi(\tau, \tau_0)]$, and
$6 \times 2$ parameter-sensitivity matrix $[\Psi(\tau, \tau_0)]$ satisfying
`[\Phi(\tau_0)] = I₆`, `[\Psi(\tau_0)] = 0`, `[\Phi]' = [A][\Phi]`, and
`[\Psi]' = [A][\Psi] + [C]`. -/
def IsHr4bpVariationalSolution (μ m τ₀ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3))
    (Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ) (Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ) : Prop :=
  IsHr4bpSolution μ m r v ∧ Φ τ₀ = 1 ∧ Ψ τ₀ = 0 ∧
    (∀ τ i j, HasDerivAt (fun t ↦ Φ t i j) ((hr4bpJacobianA μ m τ (r τ) * Φ τ) i j) τ) ∧
    (∀ τ i j, HasDerivAt (fun t ↦ Ψ t i j)
      ((hr4bpJacobianA μ m τ (r τ) * Ψ τ + hr4bpParamMatrixC μ m τ (r τ, v τ)) i j) τ)

lemma isHr4bpVariationalSolution_def (μ m τ₀ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3))
    (Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ) (Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ) :
    IsHr4bpVariationalSolution μ m τ₀ r v Φ Ψ ↔
      IsHr4bpSolution μ m r v ∧ Φ τ₀ = 1 ∧ Ψ τ₀ = 0 ∧
        (∀ τ i j, HasDerivAt (fun t ↦ Φ t i j) ((hr4bpJacobianA μ m τ (r τ) * Φ τ) i j) τ) ∧
        (∀ τ i j, HasDerivAt (fun t ↦ Ψ t i j)
          ((hr4bpJacobianA μ m τ (r τ) * Ψ τ + hr4bpParamMatrixC μ m τ (r τ, v τ)) i j) τ) := by
  rfl
lemma IsHr4bpVariationalSolution.solution {μ m τ₀ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ} {Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ}
    (hvar : IsHr4bpVariationalSolution μ m τ₀ r v Φ Ψ) : IsHr4bpSolution μ m r v := by
  exact hvar.1
lemma IsHr4bpVariationalSolution.phi_init {μ m τ₀ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ} {Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ}
    (hvar : IsHr4bpVariationalSolution μ m τ₀ r v Φ Ψ) : Φ τ₀ = 1 := by exact hvar.2.1
lemma IsHr4bpVariationalSolution.psi_init {μ m τ₀ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ} {Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ}
    (hvar : IsHr4bpVariationalSolution μ m τ₀ r v Φ Ψ) : Ψ τ₀ = 0 := by exact hvar.2.2.1
lemma IsHr4bpVariationalSolution.hasDerivAt_phi {μ m τ₀ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ} {Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ}
    (hvar : IsHr4bpVariationalSolution μ m τ₀ r v Φ Ψ) (τ : ℝ) (i j : Fin 6) :
    HasDerivAt (fun t ↦ Φ t i j) ((hr4bpJacobianA μ m τ (r τ) * Φ τ) i j) τ := by
  exact hvar.2.2.2.1 τ i j
lemma IsHr4bpVariationalSolution.hasDerivAt_psi {μ m τ₀ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ} {Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ}
    (hvar : IsHr4bpVariationalSolution μ m τ₀ r v Φ Ψ) (τ : ℝ) (i : Fin 6) (j : Fin 2) :
    HasDerivAt (fun t ↦ Ψ t i j)
      ((hr4bpJacobianA μ m τ (r τ) * Ψ τ + hr4bpParamMatrixC μ m τ (r τ, v τ)) i j) τ := by
  exact hvar.2.2.2.2 τ i j

end Papers.arxiv_2402_19181

end

end
