module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Miroslav
   Krstic, Mohamed Maghenem, Emmanuel Witrant, "From Sontag s to Cardano-Lyapunov Formula for
   Systems Not Affine in the Control: Convection-Enabled PDE Stabilization", arXiv:2403.18071
   (v1), https://arxiv.org/abs/2403.18071. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional Convection-Reaction-Diffusion PDEs and $L^2(0, 1)$ Lyapunov Differentiation

This module formalizes the one-dimensional scalar convection-reaction-diffusion (CRD) partial
differential equation
$$u_t(x, t) = \varepsilon u_{xx}(x, t) + C(u(x, t))_x + R(u(x, t)), \qquad x \in (0, 1),$$
under left Dirichlet boundary actuation $u(0, t) = v(t)$, $u(1, t) = 0$ and right Dirichlet
boundary actuation $u(0, t) = 0$, $u(1, t) = v(t)$, together with the $L^2(0, 1)$ Lyapunov
functional
$$V(u) = \frac{1}{2} \int_0^1 u(x)^2\,dx,$$
the reaction-diffusion drift functional
$$\phi(u) = \int_0^1 \bigl(u(x) R(u(x)) - \varepsilon u_x(x)^2\bigr)\,dx,$$
the six canonical convection fluxes (positive/negative flow convection $\pm u^2$,
counter-convection $u$, Buckmaster convection $u^3$, and their negative counterparts $-u$ and
$-u^3$), a genuine classical $C^{2,1}$ solution predicate `IsRegularCRDSolutionOn`, and a proved
Leibniz differentiation-under-the-integral-sign theorem
`hasDerivAt_l2Lyapunov_of_isRegularCRDSolutionOn`, leading to exact $\dot{V}$ identities under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_18071.l2Lyapunov`, `Papers.arxiv_2403_18071.crdDriftFunctional`:
  the $L^2(0, 1)$ Lyapunov functional $V(u)$ and the reaction-diffusion drift functional $\phi(u)$.
* `Papers.arxiv_2403_18071.posFlowConvection`, `Papers.arxiv_2403_18071.negFlowConvection`,
  `Papers.arxiv_2403_18071.counterConvection`, `Papers.arxiv_2403_18071.buckmasterConvection`,
  `Papers.arxiv_2403_18071.negCounterConvection`,
  `Papers.arxiv_2403_18071.negBuckmasterConvection`,
  `Papers.arxiv_2403_18071.convectiveBoundaryIntegral`:
  the convection flux functions $C(s)$ and exact evaluations of $-v C(v) + \int_0^v C(s)\,ds$.
* `Papers.arxiv_2403_18071.crdResidual`,
  `Papers.arxiv_2403_18071.IsRegularSpatialProfile`,
  `Papers.arxiv_2403_18071.IsRegularCRDSolutionOn`,
  `Papers.arxiv_2403_18071.IsLeftDirichletCRDSolutionOn`,
  `Papers.arxiv_2403_18071.IsRightDirichletCRDSolutionOn`:
  pointwise 1D CRD PDE residual, $C^2([0, 1])$ spatial profile predicate, and classical $C^{2,1}$
  solution predicates under left and right Dirichlet boundary actuation.
* `Papers.arxiv_2403_18071.hasDerivAt_l2Lyapunov_of_isRegularCRDSolutionOn`,
  `Papers.arxiv_2403_18071.hasDerivAt_l2Lyapunov_eq_new1`,
  `Papers.arxiv_2403_18071.hasDerivAt_l2Lyapunov_leftDirichlet_eq_dirichlet2`,
  `Papers.arxiv_2403_18071.hasDerivAt_l2Lyapunov_leftDirichlet_eq_dirichlet3`,
  `Papers.arxiv_2403_18071.hasDerivAt_l2Lyapunov_leftDirichlet_eq_crdDriftFunctional`,
  `Papers.arxiv_2403_18071.hasDerivAt_l2Lyapunov_rightDirichlet_eq`:
  Leibniz differentiation of $V$ along classical $C^{2,1}$ CRD solutions and spatial
  integration-by-parts reductions.

## Source correspondence

* Source: `arXiv:2403.18071v1` (`ACC-paper-V2.tex`), Section I-C,
  Section I-D, Section II-A, and Remark 1.
* `\label{eq1}`, `\label{eq2-2}`: `crdResidual`, `IsRegularSpatialProfile`,
  `IsRegularCRDSolutionOn`, `IsLeftDirichletCRDSolutionOn`.
* `\label{flow}`, `\label{buckmaster}`: `posFlowConvection`,
  `negFlowConvection`, `counterConvection`, `buckmasterConvection`, `convectiveBoundaryIntegral`.
* `\label{eqdefV}`, `\label{feedback}`: `l2Lyapunov`, `crdDriftFunctional`.
* `\label{new1}`, `\label{dirichlet3}`:
  `hasDerivAt_l2Lyapunov_of_isRegularCRDSolutionOn`, `hasDerivAt_l2Lyapunov_eq_new1`,
  `hasDerivAt_l2Lyapunov_leftDirichlet_eq_dirichlet2`,
  `hasDerivAt_l2Lyapunov_leftDirichlet_eq_dirichlet3`,
  `hasDerivAt_l2Lyapunov_leftDirichlet_eq_crdDriftFunctional`.
* `\label{negative_convection}`,
  `\label{right_dirichlet2}`: `negCounterConvection`, `negBuckmasterConvection`,
  `IsRightDirichletCRDSolutionOn`, `hasDerivAt_l2Lyapunov_rightDirichlet_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18071

open Filter Set Topology

/-! ### Section I-C: $L^2(0, 1)$ Lyapunov functional and reaction-diffusion drift functional -/

/-- The $L^2(0, 1)$ Lyapunov functional $V(u) = \frac{1}{2} \int_0^1 u(x)^2\,dx$ for a spatial
profile $u : \mathbb{R} \to \mathbb{R}$. -/
def l2Lyapunov (u : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, u x ^ 2

/-- Definitional expansion of `l2Lyapunov`. -/
theorem l2Lyapunov_def (u : ℝ → ℝ) :
    l2Lyapunov u = (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, u x ^ 2 := by rfl

/-- The $L^2(0, 1)$ Lyapunov functional vanishes on the identically zero spatial profile. -/
@[simp, grind =]
theorem l2Lyapunov_zero : l2Lyapunov (fun _ ↦ 0) = 0 := by
  simp [l2Lyapunov_def]

/-- The $L^2(0, 1)$ Lyapunov functional is nonnegative for every spatial profile. -/
theorem l2Lyapunov_nonneg (u : ℝ → ℝ) : 0 ≤ l2Lyapunov u := by
  rw [l2Lyapunov_def]
  exact mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg (u x))

/-- Quadratic homogeneity of `l2Lyapunov` under scalar multiplication. -/
theorem l2Lyapunov_const_mul (c : ℝ) (u : ℝ → ℝ) :
    l2Lyapunov (fun x ↦ c * u x) = c ^ 2 * l2Lyapunov u := by
  rw [l2Lyapunov_def, l2Lyapunov_def]
  have hsq : (fun x : ℝ ↦ (c * u x) ^ 2) = fun x ↦ c ^ 2 * u x ^ 2 :=
    funext fun _ ↦ mul_pow _ _ 2
  rw [hsq, intervalIntegral.integral_const_mul]
  ring

/-- The reaction-diffusion drift functional
$\int_0^1 \bigl(u(x) R(u(x)) - \varepsilon u_x(x)^2\bigr)\,dx$ appearing in the time derivative of
the $L^2(0, 1)$ Lyapunov functional and in the universal boundary feedback laws. -/
def crdDriftFunctional (ε : ℝ) (R : ℝ → ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (u x * R (u x) - ε * deriv u x ^ 2)

/-- Definitional expansion of `crdDriftFunctional`. -/
theorem crdDriftFunctional_def (ε : ℝ) (R : ℝ → ℝ) (u : ℝ → ℝ) :
    crdDriftFunctional ε R u = ∫ x in (0 : ℝ)..1, (u x * R (u x) - ε * deriv u x ^ 2) := by rfl

/-- When $R(0) = 0$, the reaction-diffusion drift functional vanishes at the equilibrium profile
$u \equiv 0$. -/
theorem crdDriftFunctional_zero {ε : ℝ} {R : ℝ → ℝ} (hR : R 0 = 0) :
    crdDriftFunctional ε R (fun _ ↦ 0) = 0 := by
  simp [crdDriftFunctional_def, hR]

/-! ### Convection flux functions and convective boundary integrals -/

/-- Positive flow convection flux $C(s) = s^2$, generating the convective term $(u^2)_x$. -/
def posFlowConvection (s : ℝ) : ℝ := s ^ 2

theorem posFlowConvection_def : posFlowConvection = fun s : ℝ ↦ s ^ 2 := by rfl

@[simp, grind =] theorem posFlowConvection_apply (s : ℝ) : posFlowConvection s = s ^ 2 := by rfl

theorem contDiff_posFlowConvection {n : WithTop ℕ∞} : ContDiff ℝ n posFlowConvection := by
  exact contDiff_id.pow 2

theorem hasDerivAt_posFlowConvection (s : ℝ) : HasDerivAt posFlowConvection (2 * s) s := by
  simpa [posFlowConvection_def] using (hasDerivAt_pow 2 s).congr_deriv (by ring)

/-- Negative flow convection flux $C(s) = -s^2$, generating the convective term $-(u^2)_x$. -/
def negFlowConvection (s : ℝ) : ℝ := -s ^ 2

theorem negFlowConvection_def : negFlowConvection = fun s : ℝ ↦ -s ^ 2 := by rfl

@[simp, grind =] theorem negFlowConvection_apply (s : ℝ) : negFlowConvection s = -s ^ 2 := by rfl

theorem contDiff_negFlowConvection {n : WithTop ℕ∞} : ContDiff ℝ n negFlowConvection := by
  exact (contDiff_id.pow 2).neg

theorem hasDerivAt_negFlowConvection (s : ℝ) : HasDerivAt negFlowConvection (-2 * s) s := by
  change HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-2 * s) s
  exact (hasDerivAt_pow 2 s).neg.congr_deriv (by ring)

/-- Counter-convection flux $C(s) = s$, generating the linear convective term $u_x$. -/
def counterConvection (s : ℝ) : ℝ := s

theorem counterConvection_def : counterConvection = fun s : ℝ ↦ s := by rfl

@[simp, grind =] theorem counterConvection_apply (s : ℝ) : counterConvection s = s := by rfl

theorem contDiff_counterConvection {n : WithTop ℕ∞} : ContDiff ℝ n counterConvection := by
  exact contDiff_id

theorem hasDerivAt_counterConvection (s : ℝ) : HasDerivAt counterConvection 1 s := by
  exact hasDerivAt_id s

/-- Buckmaster convection flux $C(s) = s^3$, generating the cubic convective term $(u^3)_x$. -/
def buckmasterConvection (s : ℝ) : ℝ := s ^ 3

theorem buckmasterConvection_def : buckmasterConvection = fun s : ℝ ↦ s ^ 3 := by rfl

@[simp, grind =] theorem buckmasterConvection_apply (s : ℝ) :
    buckmasterConvection s = s ^ 3 := by rfl

theorem contDiff_buckmasterConvection {n : WithTop ℕ∞} : ContDiff ℝ n buckmasterConvection := by
  exact contDiff_id.pow 3

theorem hasDerivAt_buckmasterConvection (s : ℝ) :
    HasDerivAt buckmasterConvection (3 * s ^ 2) s := by
  change HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * s ^ 2) s
  exact (hasDerivAt_pow 3 s).congr_deriv (by ring)

/-- Negative counter-convection flux $C(s) = -s$, generating the convective term $-u_x$. -/
def negCounterConvection (s : ℝ) : ℝ := -s

theorem negCounterConvection_def : negCounterConvection = fun s : ℝ ↦ -s := by rfl

@[simp, grind =] theorem negCounterConvection_apply (s : ℝ) :
    negCounterConvection s = -s := by rfl

theorem contDiff_negCounterConvection {n : WithTop ℕ∞} : ContDiff ℝ n negCounterConvection := by
  exact contDiff_id.neg

theorem hasDerivAt_negCounterConvection (s : ℝ) : HasDerivAt negCounterConvection (-1) s := by
  exact (hasDerivAt_id s).neg

/-- Negative Buckmaster convection flux $C(s) = -s^3$, generating the convective term
$-(u^3)_x$. -/
def negBuckmasterConvection (s : ℝ) : ℝ := -s ^ 3

theorem negBuckmasterConvection_def : negBuckmasterConvection = fun s : ℝ ↦ -s ^ 3 := by rfl

@[simp, grind =] theorem negBuckmasterConvection_apply (s : ℝ) :
    negBuckmasterConvection s = -s ^ 3 := by rfl

theorem contDiff_negBuckmasterConvection {n : WithTop ℕ∞} :
    ContDiff ℝ n negBuckmasterConvection := by
  exact (contDiff_id.pow 3).neg

theorem hasDerivAt_negBuckmasterConvection (s : ℝ) :
    HasDerivAt negBuckmasterConvection (-3 * s ^ 2) s := by
  change HasDerivAt (fun x : ℝ ↦ -(x ^ 3)) (-3 * s ^ 2) s
  exact (hasDerivAt_pow 3 s).neg.congr_deriv (by ring)

/-- The convective boundary functional $-v C(v) + \int_0^v C(s)\,ds$ arising from spatial
integration by parts and the change of variables $s = u(x)$ on $\int_0^1 u(x) C(u(x))_x\,dx$. -/
def convectiveBoundaryIntegral (C : ℝ → ℝ) (v : ℝ) : ℝ :=
  -v * C v + ∫ s in (0 : ℝ)..v, C s

theorem convectiveBoundaryIntegral_def (C : ℝ → ℝ) (v : ℝ) :
    convectiveBoundaryIntegral C v = -v * C v + ∫ s in (0 : ℝ)..v, C s := by rfl

@[simp, grind =]
theorem convectiveBoundaryIntegral_zero (C : ℝ → ℝ) :
    convectiveBoundaryIntegral C 0 = 0 := by
  simp [convectiveBoundaryIntegral_def]

/-- Exact convective boundary integral for positive flow convection $C(s) = s^2$:
$-v C(v) + \int_0^v C(s)\,ds = -\frac{2}{3} v^3$. -/
@[simp, grind =]
theorem convectiveBoundaryIntegral_posFlowConvection (v : ℝ) :
    convectiveBoundaryIntegral posFlowConvection v = -(2 / 3 : ℝ) * v ^ 3 := by
  rw [convectiveBoundaryIntegral_def, posFlowConvection_def, integral_pow]; ring

/-- Exact convective boundary integral for negative flow convection $C(s) = -s^2$:
$-v C(v) + \int_0^v C(s)\,ds = \frac{2}{3} v^3$. -/
@[simp, grind =]
theorem convectiveBoundaryIntegral_negFlowConvection (v : ℝ) :
    convectiveBoundaryIntegral negFlowConvection v = (2 / 3 : ℝ) * v ^ 3 := by
  rw [convectiveBoundaryIntegral_def, negFlowConvection_def, intervalIntegral.integral_neg,
    integral_pow]; ring

/-- Exact convective boundary integral for counter-convection $C(s) = s$:
$-v C(v) + \int_0^v C(s)\,ds = -\frac{1}{2} v^2$. -/
@[simp, grind =]
theorem convectiveBoundaryIntegral_counterConvection (v : ℝ) :
    convectiveBoundaryIntegral counterConvection v = -(1 / 2 : ℝ) * v ^ 2 := by
  have hid : (fun s : ℝ ↦ s) = fun s ↦ s ^ 1 := funext fun s ↦ (pow_one s).symm
  rw [convectiveBoundaryIntegral_def, counterConvection_def, hid, integral_pow]; ring

/-- Exact convective boundary integral for Buckmaster convection $C(s) = s^3$:
$-v C(v) + \int_0^v C(s)\,ds = -\frac{3}{4} v^4$. -/
@[simp, grind =]
theorem convectiveBoundaryIntegral_buckmasterConvection (v : ℝ) :
    convectiveBoundaryIntegral buckmasterConvection v = -(3 / 4 : ℝ) * v ^ 4 := by
  rw [convectiveBoundaryIntegral_def, buckmasterConvection_def, integral_pow]; ring

/-- Exact convective boundary integral for negative counter-convection $C(s) = -s$:
$-v C(v) + \int_0^v C(s)\,ds = \frac{1}{2} v^2$. -/
@[simp, grind =]
theorem convectiveBoundaryIntegral_negCounterConvection (v : ℝ) :
    convectiveBoundaryIntegral negCounterConvection v = (1 / 2 : ℝ) * v ^ 2 := by
  have hid : (fun s : ℝ ↦ -s) = fun s ↦ -(s ^ 1) := funext fun s ↦ by rw [pow_one]
  rw [convectiveBoundaryIntegral_def, negCounterConvection_def, hid,
    intervalIntegral.integral_neg, integral_pow]; ring

/-- Exact convective boundary integral for negative Buckmaster convection $C(s) = -s^3$:
$-v C(v) + \int_0^v C(s)\,ds = \frac{3}{4} v^4$. -/
@[simp, grind =]
theorem convectiveBoundaryIntegral_negBuckmasterConvection (v : ℝ) :
    convectiveBoundaryIntegral negBuckmasterConvection v = (3 / 4 : ℝ) * v ^ 4 := by
  rw [convectiveBoundaryIntegral_def, negBuckmasterConvection_def,
    intervalIntegral.integral_neg, integral_pow]; ring

/-! ### 1D CRD PDE residual and classical $C^{2,1}$ solution predicates -/

/-- Pointwise residual
$u_t(x, t) - \bigl(\varepsilon u_{xx}(x, t) + (C(u))_x(x, t) + R(u(x, t))\bigr)$ of the
one-dimensional convection-reaction-diffusion PDE on $(0, 1)$. -/
def crdResidual (ε : ℝ) (C R : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t -
    (ε * deriv (deriv (fun y ↦ u y t)) x + deriv (fun y ↦ C (u y t)) x + R (u x t))

theorem crdResidual_def (ε : ℝ) (C R : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    crdResidual ε C R u x t =
      deriv (fun s ↦ u x s) t -
        (ε * deriv (deriv (fun y ↦ u y t)) x + deriv (fun y ↦ C (u y t)) x + R (u x t)) := by rfl

@[simp, grind =]
theorem crdResidual_eq_zero_iff {ε : ℝ} {C R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ} :
    crdResidual ε C R u x t = 0 ↔
      deriv (fun s ↦ u x s) t =
        ε * deriv (deriv (fun y ↦ u y t)) x + deriv (fun y ↦ C (u y t)) x + R (u x t) := by
  exact sub_eq_zero

/-- A spatial profile $u : \mathbb{R} \to \mathbb{R}$ is $C^2$-regular on $[0, 1]$ if $u$, $u_x$,
and $u_{xx}$ are continuous on $[0, 1]$ and $u$ and $u_x$ are pointwise differentiable on
$[0, 1]$. -/
def IsRegularSpatialProfile (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ u x) ∧
    ContinuousOn (deriv u) (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv u) x) ∧
    ContinuousOn (deriv (deriv u)) (Set.Icc 0 1)

theorem isRegularSpatialProfile_def (u : ℝ → ℝ) :
    IsRegularSpatialProfile u =
      (ContinuousOn u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ u x) ∧
        ContinuousOn (deriv u) (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv u) x) ∧
        ContinuousOn (deriv (deriv u)) (Set.Icc 0 1)) := by rfl

@[simp, grind =]
theorem isRegularSpatialProfile_iff {u : ℝ → ℝ} :
    IsRegularSpatialProfile u ↔
      ContinuousOn u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ u x) ∧
        ContinuousOn (deriv u) (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv u) x) ∧
        ContinuousOn (deriv (deriv u)) (Set.Icc 0 1) := by rfl

/-- Every globally $C^2$ function $u : \mathbb{R} \to \mathbb{R}$ restricts to a regular spatial
profile on $[0, 1]$. -/
theorem IsRegularSpatialProfile.of_contDiff {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    IsRegularSpatialProfile u := by
  have h1 : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu).2.2
  have h2 : Continuous (deriv (deriv u)) := h1.continuous_deriv le_rfl
  exact ⟨hu.continuous.continuousOn,
    fun x _ ↦ (hu.differentiable (by norm_num)).differentiableAt,
    h1.continuous.continuousOn,
    fun x _ ↦ (h1.differentiable one_ne_zero).differentiableAt,
    h2.continuousOn⟩

/-- Splitting of `crdDriftFunctional` into reaction and Dirichlet energy integrals for a regular
spatial profile and continuous reaction $R$. -/
theorem crdDriftFunctional_eq_sub {ε : ℝ} {R u : ℝ → ℝ}
    (hu : IsRegularSpatialProfile u) (hR : Continuous R) :
    crdDriftFunctional ε R u =
      (∫ x in (0 : ℝ)..1, u x * R (u x)) - ε * ∫ x in (0 : ℝ)..1, deriv u x ^ 2 := by
  rw [crdDriftFunctional_def]
  have hiR : IntervalIntegrable (fun x ↦ u x * R (u x)) MeasureTheory.volume 0 1 :=
    (hu.1.mul (hR.comp_continuousOn hu.1)).intervalIntegrable_of_Icc zero_le_one
  have hiD : IntervalIntegrable (fun x ↦ ε * deriv u x ^ 2) MeasureTheory.volume 0 1 :=
    (continuousOn_const.mul (hu.2.2.1.pow 2)).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_sub hiR hiD, intervalIntegral.integral_const_mul]

/-- A space-time profile $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a classical $C^{2,1}$
solution of the 1D CRD PDE on $(0, 1) \times S$ if at each $t \in S$:
1. the spatial slice $x \mapsto u(x, t)$ is $C^2$-regular on $[0, 1]$ (`IsRegularSpatialProfile`),
2. on a space-time neighborhood $[0, 1] \times (t - \delta, t + \delta)$ ($\delta > 0$), $u$ is
   jointly continuous, $s \mapsto u(x, s)$ is pointwise differentiable, and the time derivative
   $(x, s) \mapsto u_t(x, s)$ is jointly continuous, and
3. the pointwise PDE residual vanishes on the open spatial interval $x \in (0, 1)$. -/
def IsRegularCRDSolutionOn (ε : ℝ) (C R : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (S : Set ℝ) : Prop :=
  (∀ t ∈ S, IsRegularSpatialProfile (fun x ↦ u x t)) ∧
    (∀ t ∈ S, ∃ δ > 0,
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc 0 1 ×ˢ Metric.ball t δ) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Metric.ball t δ,
        DifferentiableAt ℝ (fun τ ↦ u x τ) s) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u p.1 τ) p.2)
        (Set.Icc 0 1 ×ˢ Metric.ball t δ)) ∧
    (∀ t ∈ S, ∀ x ∈ Set.Ioo (0 : ℝ) 1, crdResidual ε C R u x t = 0)

theorem isRegularCRDSolutionOn_def (ε : ℝ) (C R : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (S : Set ℝ) :
    IsRegularCRDSolutionOn ε C R u S =
      ((∀ t ∈ S, IsRegularSpatialProfile (fun x ↦ u x t)) ∧
        (∀ t ∈ S, ∃ δ > 0,
          ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc 0 1 ×ˢ Metric.ball t δ) ∧
          (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Metric.ball t δ,
            DifferentiableAt ℝ (fun τ ↦ u x τ) s) ∧
          ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u p.1 τ) p.2)
            (Set.Icc 0 1 ×ˢ Metric.ball t δ)) ∧
        (∀ t ∈ S, ∀ x ∈ Set.Ioo (0 : ℝ) 1, crdResidual ε C R u x t = 0)) := by rfl

@[simp, grind =]
theorem isRegularCRDSolutionOn_iff {ε : ℝ} {C R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {S : Set ℝ} :
    IsRegularCRDSolutionOn ε C R u S ↔
      (∀ t ∈ S, IsRegularSpatialProfile (fun x ↦ u x t)) ∧
        (∀ t ∈ S, ∃ δ > 0,
          ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc 0 1 ×ˢ Metric.ball t δ) ∧
          (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Metric.ball t δ,
            DifferentiableAt ℝ (fun τ ↦ u x τ) s) ∧
          ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u p.1 τ) p.2)
            (Set.Icc 0 1 ×ˢ Metric.ball t δ)) ∧
        (∀ t ∈ S, ∀ x ∈ Set.Ioo (0 : ℝ) 1, crdResidual ε C R u x t = 0) := by rfl

/-- Constructor for separable classical $C^{2,1}$ solutions $u(x, t) = f(t) g(x)$ with $f \in C^1$
and $g \in C^2$. -/
theorem IsRegularCRDSolutionOn.of_separable {ε : ℝ} {C R f g : ℝ → ℝ} {S : Set ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g)
    (hres : ∀ t ∈ S, ∀ x ∈ Set.Ioo (0 : ℝ) 1, crdResidual ε C R (fun y s ↦ f s * g y) x t = 0) :
    IsRegularCRDSolutionOn ε C R (fun y s ↦ f s * g y) S := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hfc' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  refine ⟨fun t _ ↦ IsRegularSpatialProfile.of_contDiff (contDiff_const.mul hg),
    fun t _ ↦ ⟨1, zero_lt_one, ?_, ?_, ?_⟩, hres⟩
  · exact ((hf.continuous.comp continuous_snd).mul (hg.continuous.comp continuous_fst)).continuousOn
  · intro x _ s _
    exact (hfd s).mul_const (g x)
  · have heq : (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ f τ * g p.1) p.2) =
        fun p ↦ deriv f p.2 * g p.1 := by
      ext ⟨x, s⟩
      exact ((hfd s).hasDerivAt.mul_const (g x)).deriv
    rw [heq]
    exact ((hfc'.comp continuous_snd).mul (hg.continuous.comp continuous_fst)).continuousOn

/-- Constructor for stationary classical solutions $u(x, t) = g(x)$ with $g \in C^2$. -/
theorem IsRegularCRDSolutionOn.of_stationary {ε : ℝ} {C R g : ℝ → ℝ} {S : Set ℝ}
    (hg : ContDiff ℝ 2 g)
    (hres : ∀ t ∈ S, ∀ x ∈ Set.Ioo (0 : ℝ) 1, crdResidual ε C R (fun y _ ↦ g y) x t = 0) :
    IsRegularCRDSolutionOn ε C R (fun y _ ↦ g y) S := by
  have h := IsRegularCRDSolutionOn.of_separable (f := fun _ ↦ (1 : ℝ)) contDiff_const hg
    (by simpa using hres)
  simpa using h

/-- A space-time profile $u$ is a classical solution of the 1D CRD PDE under left Dirichlet
boundary actuation on $(0, 1) \times S$ with boundary input $v : \mathbb{R} \to \mathbb{R}$ if it is
a regular CRD solution on $S$ satisfying $u(0, t) = v(t)$ and $u(1, t) = 0$ for all $t \in S$. -/
def IsLeftDirichletCRDSolutionOn
    (ε : ℝ) (C R : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (S : Set ℝ) : Prop :=
  IsRegularCRDSolutionOn ε C R u S ∧
    (∀ t ∈ S, u 0 t = v t) ∧
    (∀ t ∈ S, u 1 t = 0)

theorem isLeftDirichletCRDSolutionOn_def
    (ε : ℝ) (C R : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (S : Set ℝ) :
    IsLeftDirichletCRDSolutionOn ε C R u v S =
      (IsRegularCRDSolutionOn ε C R u S ∧
        (∀ t ∈ S, u 0 t = v t) ∧
        (∀ t ∈ S, u 1 t = 0)) := by rfl

@[simp, grind =]
theorem isLeftDirichletCRDSolutionOn_iff
    {ε : ℝ} {C R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ} :
    IsLeftDirichletCRDSolutionOn ε C R u v S ↔
      IsRegularCRDSolutionOn ε C R u S ∧
        (∀ t ∈ S, u 0 t = v t) ∧
        (∀ t ∈ S, u 1 t = 0) := by rfl

/-- A space-time profile $u$ is a classical solution of the 1D CRD PDE under right Dirichlet
boundary actuation on $(0, 1) \times S$ with boundary input $v : \mathbb{R} \to \mathbb{R}$ if it is
a regular CRD solution on $S$ satisfying $u(0, t) = 0$ and $u(1, t) = v(t)$ for all $t \in S$. -/
def IsRightDirichletCRDSolutionOn
    (ε : ℝ) (C R : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (S : Set ℝ) : Prop :=
  IsRegularCRDSolutionOn ε C R u S ∧
    (∀ t ∈ S, u 0 t = 0) ∧
    (∀ t ∈ S, u 1 t = v t)

theorem isRightDirichletCRDSolutionOn_def
    (ε : ℝ) (C R : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (S : Set ℝ) :
    IsRightDirichletCRDSolutionOn ε C R u v S =
      (IsRegularCRDSolutionOn ε C R u S ∧
        (∀ t ∈ S, u 0 t = 0) ∧
        (∀ t ∈ S, u 1 t = v t)) := by rfl

@[simp, grind =]
theorem isRightDirichletCRDSolutionOn_iff
    {ε : ℝ} {C R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ} :
    IsRightDirichletCRDSolutionOn ε C R u v S ↔
      IsRegularCRDSolutionOn ε C R u S ∧
        (∀ t ∈ S, u 0 t = 0) ∧
        (∀ t ∈ S, u 1 t = v t) := by rfl

/-! ### Section II-A: Leibniz Differentiation, Integration by Parts, and $\dot{V}$ Identities -/

/-- **Leibniz differentiation under the integral sign** for the $L^2(0, 1)$ Lyapunov functional
along any classical $C^{2,1}$ CRD solution:
$$\frac{d}{dt} \left(\frac{1}{2} \int_0^1 u(x, t)^2\,dx\right) = \int_0^1 u(x, t) u_t(x, t)\,dx.$$
Proved directly from classical $C^{2,1}$ regularity via dominated differentiation under the
integral sign on a compact space-time cylinder $[0, 1] \times [t - \delta/2, t + \delta/2]$. -/
theorem hasDerivAt_l2Lyapunov_of_isRegularCRDSolutionOn
    {ε : ℝ} {C R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {S : Set ℝ}
    (hu : IsRegularCRDSolutionOn ε C R u S) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
      (∫ x in (0 : ℝ)..1, u x t * deriv (fun τ ↦ u x τ) t) t := by
  obtain ⟨δ, hδ, hu_cont, hu_diff, hut_cont⟩ := hu.2.1 t ht
  set r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have hcb_sub : Metric.closedBall t r ⊆ Metric.ball t δ :=
    Metric.closedBall_subset_ball (half_lt_self hδ)
  have hK_sub : Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall t r ⊆ Set.Icc 0 1 ×ˢ Metric.ball t δ :=
    Set.prod_mono Subset.rfl hcb_sub
  have hK_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall t r) :=
    isCompact_Icc.prod (isCompact_closedBall t r)
  have hprod_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ u p.1 p.2 * deriv (fun τ ↦ u p.1 τ) p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall t r) :=
    (hu_cont.mul hut_cont).mono hK_sub
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hprod_cont
  have hF_meas : ∀ᶠ s in 𝓝 t,
      MeasureTheory.AEStronglyMeasurable (fun x ↦ (1 / 2 : ℝ) * u x s ^ 2)
        (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    have hcs : ContinuousOn (fun x : ℝ ↦ (1 / 2 : ℝ) * u x s ^ 2) (Set.Icc 0 1) := by
      have hxs : ContinuousOn (fun x : ℝ ↦ u x s) (Set.Icc 0 1) :=
        hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩
      exact continuousOn_const.mul (hxs.pow 2)
    have hsub : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := by
      rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self
    exact (hcs.mono hsub).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * u x t ^ 2) MeasureTheory.volume 0 1 := by
    have hct : ContinuousOn (fun x : ℝ ↦ (1 / 2 : ℝ) * u x t ^ 2) (Set.Icc 0 1) :=
      continuousOn_const.mul ((hu.1 t ht).1.pow 2)
    exact hct.intervalIntegrable_of_Icc zero_le_one
  have hF'_meas : MeasureTheory.AEStronglyMeasurable
      (fun x ↦ u x t * deriv (fun τ ↦ u x τ) t)
      (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    have hct : ContinuousOn (fun x : ℝ ↦ u x t * deriv (fun τ ↦ u x τ) t) (Set.Icc 0 1) :=
      (hu_cont.mul hut_cont).comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, Metric.mem_ball_self hδ⟩
    have hsub : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := by
      rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self
    exact (hct.mono hsub).aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ s ∈ Metric.ball t r, ‖u x s * deriv (fun τ ↦ u x τ) s‖ ≤ M := by
    refine Filter.Eventually.of_forall fun x hx s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    exact hM (x, s) ⟨Set.Ioc_subset_Icc_self hx, Metric.ball_subset_closedBall hs⟩
  have h_diff : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ s ∈ Metric.ball t r,
        HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * u x τ ^ 2) (u x s * deriv (fun τ ↦ u x τ) s) s := by
    refine Filter.Eventually.of_forall fun x hx s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hd := (hu_diff x (Set.Ioc_subset_Icc_self hx) s
      (hcb_sub (Metric.ball_subset_closedBall hs))).hasDerivAt
    exact ((hd.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t hr) hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have hfun : (fun s ↦ l2Lyapunov (fun x ↦ u x s)) =
      fun s ↦ ∫ x in (0 : ℝ)..1, (1 / 2 : ℝ) * u x s ^ 2 := by
    ext s; rw [l2Lyapunov_def, intervalIntegral.integral_const_mul]
  rwa [hfun]

/-- Spatial integration by parts for the diffusion pairing $\int_0^1 u(x) u_{xx}(x)\,dx$ of a
regular spatial profile $u$ on $[0, 1]$. -/
theorem integral_mul_deriv_deriv_eq {u : ℝ → ℝ} (hu : IsRegularSpatialProfile u) :
    ∫ x in (0 : ℝ)..1, u x * deriv (deriv u) x =
      u 1 * deriv u 1 - u 0 * deriv u 0 - ∫ x in (0 : ℝ)..1, deriv u x ^ 2 := by
  have hi1 : IntervalIntegrable (fun x ↦ deriv u x ^ 2) MeasureTheory.volume 0 1 :=
    (hu.2.2.1.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x ↦ u x * deriv (deriv u) x) MeasureTheory.volume 0 1 :=
    (hu.1.mul hu.2.2.2.2).intervalIntegrable_of_Icc zero_le_one
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ u y * deriv u y)
        (deriv u x ^ 2 + u x * deriv (deriv u) x) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact ((hu.2.1 x hx).hasDerivAt.mul (hu.2.2.2.1 x hx).hasDerivAt).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  linarith

/-- Spatial integration by parts for the diffusion pairing under left Dirichlet boundary values
$u(0) = v$ and $u(1) = 0$. -/
theorem integral_mul_deriv_deriv_leftDirichlet {u : ℝ → ℝ} {v : ℝ}
    (hu : IsRegularSpatialProfile u) (h0 : u 0 = v) (h1 : u 1 = 0) :
    ∫ x in (0 : ℝ)..1, u x * deriv (deriv u) x =
      -v * deriv u 0 - ∫ x in (0 : ℝ)..1, deriv u x ^ 2 := by
  rw [integral_mul_deriv_deriv_eq hu, h0, h1]; ring

/-- Spatial integration by parts for the diffusion pairing under right Dirichlet boundary values
$u(0) = 0$ and $u(1) = v$. -/
theorem integral_mul_deriv_deriv_rightDirichlet {u : ℝ → ℝ} {v : ℝ}
    (hu : IsRegularSpatialProfile u) (h0 : u 0 = 0) (h1 : u 1 = v) :
    ∫ x in (0 : ℝ)..1, u x * deriv (deriv u) x =
      v * deriv u 1 - ∫ x in (0 : ℝ)..1, deriv u x ^ 2 := by
  rw [integral_mul_deriv_deriv_eq hu, h0, h1]; ring

private lemma continuousOn_deriv_comp_of_isRegularSpatialProfile {u C : ℝ → ℝ}
    (hu : IsRegularSpatialProfile u) (hC : ContDiff ℝ 1 C) :
    ContinuousOn (deriv (C ∘ u)) (Set.Icc 0 1) := by
  have hCd : Differentiable ℝ C := hC.differentiable one_ne_zero
  have hC' : Continuous (deriv C) := hC.continuous_deriv le_rfl
  have heq : Set.EqOn (deriv (C ∘ u)) (fun x ↦ deriv C (u x) * deriv u x) (Set.Icc 0 1) := by
    intro x hx
    exact ((hCd (u x)).hasDerivAt.comp x (hu.2.1 x hx).hasDerivAt).deriv
  exact ((hC'.comp_continuousOn hu.1).mul hu.2.2.1).congr heq

/-- Spatial integration by parts for the convective pairing $\int_0^1 u(x) (C \circ u)'(x)\,dx$
of a regular spatial profile $u$ and a $C^1$ flux function $C$. -/
theorem integral_mul_deriv_comp_eq {u C : ℝ → ℝ}
    (hu : IsRegularSpatialProfile u) (hC : ContDiff ℝ 1 C) :
    ∫ x in (0 : ℝ)..1, u x * deriv (C ∘ u) x =
      u 1 * C (u 1) - u 0 * C (u 0) - ∫ x in (0 : ℝ)..1, deriv u x * C (u x) := by
  have hCd : Differentiable ℝ C := hC.differentiable one_ne_zero
  have hi1 : IntervalIntegrable (fun x ↦ deriv u x * C (u x)) MeasureTheory.volume 0 1 :=
    (hu.2.2.1.mul (hC.continuous.comp_continuousOn hu.1)).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x ↦ u x * deriv (C ∘ u) x) MeasureTheory.volume 0 1 :=
    (hu.1.mul (continuousOn_deriv_comp_of_isRegularSpatialProfile hu hC)).intervalIntegrable_of_Icc
      zero_le_one
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ u y * C (u y))
        (deriv u x * C (u x) + u x * deriv (C ∘ u) x) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hcomp : HasDerivAt (C ∘ u) (deriv (C ∘ u) x) x :=
      ((hCd (u x)).hasDerivAt.comp x (hu.2.1 x hx).hasDerivAt).congr_deriv
        ((hCd (u x)).hasDerivAt.comp x (hu.2.1 x hx).hasDerivAt).deriv.symm
    exact ((hu.2.1 x hx).hasDerivAt.mul hcomp).congr_deriv
      (by simp only [Function.comp_apply])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  linarith

/-- Change of variables $s = u(x)$ on the convective integral
$\int_0^1 u_x(x) C(u(x))\,dx = \int_{u(0)}^{u(1)} C(s)\,ds$ for a regular spatial profile $u$ and
continuous flux $C$. -/
theorem integral_deriv_mul_comp_eq {u C : ℝ → ℝ}
    (hu : IsRegularSpatialProfile u) (hC : Continuous C) :
    ∫ x in (0 : ℝ)..1, deriv u x * C (u x) = ∫ s in u 0..u 1, C s := by
  have hu' : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (deriv u x) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact (hu.2.1 x hx).hasDerivAt
  have hdu : ContinuousOn (deriv u) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hu.2.2.1
  have hcomm : (fun x ↦ deriv u x * C (u x)) = fun x ↦ (C ∘ u) x * deriv u x :=
    funext fun x ↦ mul_comm (deriv u x) (C (u x))
  rw [hcomm]
  exact intervalIntegral.integral_comp_mul_deriv hu' hdu hC

/-- Convective pairing reduction under left Dirichlet boundary values $u(0) = v$ and $u(1) = 0$:
$\int_0^1 u(x) (C \circ u)'(x)\,dx = -v C(v) + \int_0^v C(s)\,ds$. -/
theorem integral_mul_deriv_comp_leftDirichlet {u C : ℝ → ℝ} {v : ℝ}
    (hu : IsRegularSpatialProfile u) (hC : ContDiff ℝ 1 C)
    (h0 : u 0 = v) (h1 : u 1 = 0) :
    ∫ x in (0 : ℝ)..1, u x * deriv (C ∘ u) x = convectiveBoundaryIntegral C v := by
  rw [integral_mul_deriv_comp_eq hu hC, integral_deriv_mul_comp_eq hu hC.continuous,
    h0, h1, intervalIntegral.integral_symm 0 v, convectiveBoundaryIntegral_def]
  ring

/-- Convective pairing reduction under right Dirichlet boundary values $u(0) = 0$ and $u(1) = v$:
$\int_0^1 u(x) (C \circ u)'(x)\,dx = -\bigl(-v C(v) + \int_0^v C(s)\,ds\bigr)$. -/
theorem integral_mul_deriv_comp_rightDirichlet {u C : ℝ → ℝ} {v : ℝ}
    (hu : IsRegularSpatialProfile u) (hC : ContDiff ℝ 1 C)
    (h0 : u 0 = 0) (h1 : u 1 = v) :
    ∫ x in (0 : ℝ)..1, u x * deriv (C ∘ u) x = -convectiveBoundaryIntegral C v := by
  rw [integral_mul_deriv_comp_eq hu hC, integral_deriv_mul_comp_eq hu hC.continuous,
    h0, h1, convectiveBoundaryIntegral_def]
  ring

/-- Time derivative of the $L^2(0, 1)$ Lyapunov functional along a regular classical CRD solution:
$$\dot{V}(t) = \int_0^1 u(x, t) C(u(x, t))_x\,dx + \int_0^1 u(x, t) R(u(x, t))\,dx
  + \varepsilon \int_0^1 u(x, t) u_{xx}(x, t)\,dx.$$ -/
theorem hasDerivAt_l2Lyapunov_eq_new1 {ε : ℝ} {C R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {S : Set ℝ}
    (hu : IsRegularCRDSolutionOn ε C R u S) (hR : Continuous R) (hC : ContDiff ℝ 1 C)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
      ((∫ x in (0 : ℝ)..1, u x t * deriv (fun y ↦ C (u y t)) x) +
        (∫ x in (0 : ℝ)..1, u x t * R (u x t)) +
        ε * ∫ x in (0 : ℝ)..1, u x t * deriv (deriv (fun y ↦ u y t)) x) t := by
  have hreg : IsRegularSpatialProfile (fun x ↦ u x t) := hu.1 t ht
  have hV := hasDerivAt_l2Lyapunov_of_isRegularCRDSolutionOn hu ht
  have hiC : IntervalIntegrable
      (fun x ↦ u x t * deriv (fun y ↦ C (u y t)) x) MeasureTheory.volume 0 1 :=
    (hreg.1.mul
      (continuousOn_deriv_comp_of_isRegularSpatialProfile hreg hC)).intervalIntegrable_of_Icc
      zero_le_one
  have hiR : IntervalIntegrable (fun x ↦ u x t * R (u x t)) MeasureTheory.volume 0 1 :=
    (hreg.1.mul (hR.comp_continuousOn hreg.1)).intervalIntegrable_of_Icc zero_le_one
  have hiD : IntervalIntegrable
      (fun x ↦ u x t * deriv (deriv (fun y ↦ u y t)) x) MeasureTheory.volume 0 1 :=
    (hreg.1.mul hreg.2.2.2.2).intervalIntegrable_of_Icc zero_le_one
  have hne1 : ∀ᵐ x ∂MeasureTheory.volume, x ≠ (1 : ℝ) :=
    MeasureTheory.ae_iff.mpr (by simp)
  have heq : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      u x t * deriv (fun s ↦ u x s) t =
        (u x t * deriv (fun y ↦ C (u y t)) x + u x t * R (u x t)) +
          ε * (u x t * deriv (deriv (fun y ↦ u y t)) x) := by
    filter_upwards [hne1] with x hx1 hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hxoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    have hres := crdResidual_eq_zero_iff.mp (hu.2.2 t ht x hxoo)
    rw [hres]; ring
  refine hV.congr_deriv ?_
  rw [intervalIntegral.integral_congr_ae heq,
    intervalIntegral.integral_add (hiC.add hiR) (hiD.const_mul ε),
    intervalIntegral.integral_add hiC hiR,
    intervalIntegral.integral_const_mul]

/-- Integration-by-parts expansion of $\dot{V}(t)$ along a left-Dirichlet classical CRD solution
prior to the convective change of variables:
$$\dot{V}(t) = -v(t) C(v(t)) - \int_0^1 u_x(x, t) C(u(x, t))\,dx - \varepsilon v(t) u_x(0, t)
  - \varepsilon \int_0^1 u_x(x, t)^2\,dx + \int_0^1 u(x, t) R(u(x, t))\,dx.$$ -/
theorem hasDerivAt_l2Lyapunov_leftDirichlet_eq_dirichlet2
    {ε : ℝ} {C R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε C R u v S) (hR : Continuous R) (hC : ContDiff ℝ 1 C)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
      (-v t * C (v t) - (∫ x in (0 : ℝ)..1, deriv (fun y ↦ u y t) x * C (u x t)) -
        ε * v t * deriv (fun y ↦ u y t) 0 -
        ε * (∫ x in (0 : ℝ)..1, deriv (fun y ↦ u y t) x ^ 2) +
        ∫ x in (0 : ℝ)..1, u x t * R (u x t)) t := by
  have hreg : IsRegularSpatialProfile (fun x ↦ u x t) := hu.1.1 t ht
  have h0 : u 0 t = v t := hu.2.1 t ht
  have h1 : u 1 t = 0 := hu.2.2 t ht
  have hnew1 := hasDerivAt_l2Lyapunov_eq_new1 hu.1 hR hC ht
  have hconv := integral_mul_deriv_comp_eq hreg hC
  have hdiff := integral_mul_deriv_deriv_leftDirichlet hreg h0 h1
  refine hnew1.congr_deriv ?_
  change (∫ x in (0 : ℝ)..1, u x t * deriv (C ∘ fun y ↦ u y t) x) +
      (∫ x in (0 : ℝ)..1, u x t * R (u x t)) +
      ε * (∫ x in (0 : ℝ)..1, u x t * deriv (deriv (fun y ↦ u y t)) x) = _
  rw [hconv, hdiff, h0, h1]
  ring

/-- Expansion of $\dot{V}(t)$ along a left-Dirichlet classical CRD solution after the convective
change of variables $s = u(x, t)$:
$$\dot{V}(t) = -v(t) C(v(t)) + \int_0^{v(t)} C(s)\,ds
  - \varepsilon \int_0^1 u_x(x, t)^2\,dx + \int_0^1 u(x, t) R(u(x, t))\,dx
  - \varepsilon v(t) u_x(0, t).$$ -/
theorem hasDerivAt_l2Lyapunov_leftDirichlet_eq_dirichlet3
    {ε : ℝ} {C R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε C R u v S) (hR : Continuous R) (hC : ContDiff ℝ 1 C)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
      (-v t * C (v t) + (∫ s in (0 : ℝ)..v t, C s) -
        ε * (∫ x in (0 : ℝ)..1, deriv (fun y ↦ u y t) x ^ 2) +
        (∫ x in (0 : ℝ)..1, u x t * R (u x t)) -
        ε * v t * deriv (fun y ↦ u y t) 0) t := by
  have hreg : IsRegularSpatialProfile (fun x ↦ u x t) := hu.1.1 t ht
  have h0 : u 0 t = v t := hu.2.1 t ht
  have h1 : u 1 t = 0 := hu.2.2 t ht
  have hdir2 := hasDerivAt_l2Lyapunov_leftDirichlet_eq_dirichlet2 hu hR hC ht
  have hchg := integral_deriv_mul_comp_eq hreg hC.continuous
  refine hdir2.congr_deriv ?_
  rw [hchg, h0, h1, intervalIntegral.integral_symm 0 (v t)]
  ring

/-- Compact form of $\dot{V}(t)$ along a left-Dirichlet classical CRD solution in terms of
`crdDriftFunctional` and `convectiveBoundaryIntegral`:
$$\dot{V}(t) = \phi(u(\cdot, t)) + \Bigl(-v(t) C(v(t)) + \int_0^{v(t)} C(s)\,ds\Bigr)
  - \varepsilon v(t) u_x(0, t).$$ -/
theorem hasDerivAt_l2Lyapunov_leftDirichlet_eq_crdDriftFunctional
    {ε : ℝ} {C R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε C R u v S) (hR : Continuous R) (hC : ContDiff ℝ 1 C)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
      (crdDriftFunctional ε R (fun x ↦ u x t) + convectiveBoundaryIntegral C (v t) -
        ε * v t * deriv (fun y ↦ u y t) 0) t := by
  have hreg : IsRegularSpatialProfile (fun x ↦ u x t) := hu.1.1 t ht
  have hdir3 := hasDerivAt_l2Lyapunov_leftDirichlet_eq_dirichlet3 hu hR hC ht
  refine hdir3.congr_deriv ?_
  rw [crdDriftFunctional_eq_sub hreg hR, convectiveBoundaryIntegral_def]
  ring

/-- Compact form of $\dot{V}(t)$ along a right-Dirichlet classical CRD solution ($u(0, t) = 0$,
$u(1, t) = v(t)$) in terms of `crdDriftFunctional` and `convectiveBoundaryIntegral`:
$$\dot{V}(t) = \phi(u(\cdot, t)) - \Bigl(-v(t) C(v(t)) + \int_0^{v(t)} C(s)\,ds\Bigr)
  + \varepsilon v(t) u_x(1, t).$$ -/
theorem hasDerivAt_l2Lyapunov_rightDirichlet_eq
    {ε : ℝ} {C R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsRightDirichletCRDSolutionOn ε C R u v S) (hR : Continuous R) (hC : ContDiff ℝ 1 C)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
      (crdDriftFunctional ε R (fun x ↦ u x t) - convectiveBoundaryIntegral C (v t) +
        ε * v t * deriv (fun y ↦ u y t) 1) t := by
  have hreg : IsRegularSpatialProfile (fun x ↦ u x t) := hu.1.1 t ht
  have h0 : u 0 t = 0 := hu.2.1 t ht
  have h1 : u 1 t = v t := hu.2.2 t ht
  have hnew1 := hasDerivAt_l2Lyapunov_eq_new1 hu.1 hR hC ht
  have hconv := integral_mul_deriv_comp_rightDirichlet hreg hC h0 h1
  have hdiff := integral_mul_deriv_deriv_rightDirichlet hreg h0 h1
  refine hnew1.congr_deriv ?_
  change (∫ x in (0 : ℝ)..1, u x t * deriv (C ∘ fun y ↦ u y t) x) +
      (∫ x in (0 : ℝ)..1, u x t * R (u x t)) +
      ε * (∫ x in (0 : ℝ)..1, u x t * deriv (deriv (fun y ↦ u y t)) x) = _
  rw [hconv, hdiff, crdDriftFunctional_eq_sub hreg hR]
  ring

end Papers.arxiv_2403_18071
