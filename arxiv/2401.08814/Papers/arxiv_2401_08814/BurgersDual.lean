module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya and Amit Acharya,
   "Inviscid Burgers as a degenerate elliptic problem", arXiv:2401.08814 (2024-01-16),
   https://arxiv.org/abs/2401.08814v6. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08814.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dual Variational Formulation of the Inviscid Burgers Equation

This module formalizes the dual variational formulation, dual-to-primal (DtP) mapping, explicit
dual action functional, first variation, Euler–Lagrange primal recovery, and local degenerate
ellipticity analysis of the inviscid Burgers conservation law from Section 2 (including
Section 2.1) and the DtP Jacobian derivatives from Section 4.1 of Kouskiya and Acharya,
*Inviscid Burgers as a degenerate elliptic problem* (`arXiv:2401.08814v6`).

## Main declarations

* `burgersAuxPot`, `burgersLagrangian`,
  `burgersShiftedLagrangian`, `hasDerivAt_burgersShiftedLagrangian_u`:
  shifted quadratic auxiliary potential $H(u, x, t) = \frac{\beta_u}{2}(u - \bar{u}(x, t))^2$,
  general and shifted pre-dual Lagrangians, and primal stationarity derivative.
* `burgersDtPFormula`, `burgersDtP`,
  `burgersShiftedLagrangian_eq_dtp_add_sq`,
  `burgersShiftedLagrangian_stationary_iff`,
  `burgersShiftedLagrangian_dtp_le`,
  `hasDerivAt_burgersDtPFormula_dtLam`,
  `hasDerivAt_burgersDtPFormula_dxLam`:
  dual-to-primal mapping $\hat{u} = \bar{u} + \frac{\bar{u}\partial_x\lambda + \partial_t\lambda}
  {\beta_u - \partial_x\lambda}$, square completion, stationarity equivalence, global pointwise
  minimization for $\partial_x\lambda < \beta_u$, and Jacobian derivatives.
* `burgersPreDualAction`, `burgersDualAction`,
  `burgersDualKernel`, `burgersDualAction_eq_explicit`:
  pre-dual and dual space-time action functionals $\widehat{S}_H[u, \lambda]$ and $S_H[\lambda]$,
  nonlinear dual kernel $\mathbb{K}|_{\mathcal{D}}$, and explicit quadratic-gradient representation.
* `burgersWeakResidual`, `burgersWeakResidualPrinted`,
  `hasDerivAt_burgersDualAction`,
  `burgersWeakResidualPrinted_counterexample`,
  `not_forall_burgersWeakResidualPrinted_eq_zero_of_pos`,
  `burgersWeakResidual_eq_ibp`,
  `burgersWeakResidual_eq_zero_iff_eulerLagrange`,
  `burgersWeakResidual_eq_zero_iff_isClassicalConservationSolution`:
  first variation $\delta^{(1)} S_H[\lambda; \delta\lambda]$, concrete and general refutations of
  the printed boundary terms in `burgersWeakResidualPrinted`, two-dimensional integration-by-parts
  identity, and equivalence between weak stationarity and the classical inviscid Burgers BVP.
* `burgersDualJet`, `burgersEllipticMatrix`,
  `isSymm_burgersEllipticMatrix`, `burgersEllipticMatrix_quadForm`,
  `posSemidef_burgersEllipticMatrix_of_mem_nhd`,
  `burgersEllipticMatrix_quadForm_eq_zero_iff`:
  $2 \times 2$ ellipticity matrix $A_{ij}$, positive semi-definiteness on
  $\|\mathcal{D}\| < \beta_u$, and characteristic normals $(n_1, n_2) = \kappa(-\hat{u}, 1)$.
* `burgersRarefactionSol`, `burgersRarefactionDual`,
  `burgersRarefactionBase`, `burgersRarefaction_dual_solution_witness`:
  non-degenerate space-time rarefaction witness with $\lambda \neq 0$, $\bar{u} \neq \hat{u}$,
  $\|\mathcal{D}\| < \beta_u$, vanishing first variation, and classical Burgers recovery.

## Source correspondence

- Source paper: `main.tex` (`arXiv:2401.08814v6`).
- `\label{sec:Burgers_formulation}`, `\label{eq:DtP_Burgers}`:
  `burgersAuxPot`, `burgersLagrangian`,
  `burgersShiftedLagrangian`, `hasDerivAt_burgersShiftedLagrangian_u`,
  `burgersDtPFormula`, `burgersDtP`,
  `burgersShiftedLagrangian_eq_dtp_add_sq`,
  `burgersShiftedLagrangian_stationary_iff`,
  `burgersShiftedLagrangian_dtp_le`, `burgersPreDualAction`.
- `\label{eq:Burgers_functional}`, `\label{eq:Burgers_functional_explicit}`:
  `burgersDualAction`, `burgersDualAction_le_burgersPreDualAction`,
  `burgersDualKernel`, `burgersDualKernel_eq`,
  `burgersDualKernel_neg`, `burgersShiftedLagrangian_dtp_eq_explicit`,
  `burgersDualAction_eq_explicit`.
- `\label{eq:Burgers_dual_dbc}`, `\label{eq:weak_dual_Burgers}`:
  `burgersWeakResidual`, `burgersWeakResidualPrinted`,
  `hasDerivAt_burgersDualAction`,
  `burgersWeakResidualPrinted_counterexample`,
  `not_forall_burgersWeakResidualPrinted_eq_zero_of_pos`,
  `burgersWeakResidual_eq_ibp`,
  `burgersWeakResidual_eq_zero_iff_eulerLagrange`,
  `burgersWeakResidual_eq_zero_iff_isClassicalConservationSolution`,
  `burgersRarefaction_dual_solution_witness`.
- `\label{sec:Burgers_formulation}` (degenerate ellipticity, lines 228–257) and
  `\label{sec:algo1}` (DtP Jacobian derivatives, lines 601–602):
  `hasDerivAt_burgersDtPFormula_dtLam`,
  `hasDerivAt_burgersDtPFormula_dxLam`, `burgersDualJet`,
  `burgersEllipticMatrix`, `isSymm_burgersEllipticMatrix`,
  `burgersEllipticMatrix_quadForm`, `det_burgersEllipticMatrix`,
  `posSemidef_burgersEllipticMatrix_of_mem_nhd`,
  `burgersEllipticMatrix_quadForm_eq_zero_iff`.

## Formalization Notes

* In `\label{eq:weak_dual_Burgers}`, the boundary integrals in $R[\lambda; \delta\lambda]$ are
  printed with $\lambda(x, 0)$ and $\lambda(0, t)$ rather than the test variation
  $\delta\lambda(x, 0)$ and $\delta\lambda(0, t)$ in `\label{eq:Burgers_dual_int_weak_form}`
  and `\label{sec:algo1}`. Evaluating at $\delta\lambda = 0$ shows that the printed expression fails
  linearity in $\delta\lambda$ (`burgersWeakResidualPrinted_counterexample`,
  `not_forall_burgersWeakResidualPrinted_eq_zero_of_pos`); Euler–Lagrange equivalence
  is established for `burgersWeakResidual`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08814

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval Matrix

/-! ### Shifted quadratic auxiliary potential, pre-dual Lagrangian, and DtP mapping -/

section ShiftedLagrangianAndDtP

/-- Shifted quadratic auxiliary potential $H(u, \bar{u}) = \frac{\beta_u}{2}(u - \bar{u})^2$
penalizing deviation of $u$ from a base state $\bar{u}$ with weight $\beta_u$. -/
def burgersAuxPot (βu u uBar : ℝ) : ℝ := (βu / 2) * (u - uBar) ^ 2

theorem burgersAuxPot_def : burgersAuxPot = fun βu u uBar ↦ (βu / 2) * (u - uBar) ^ 2 := (rfl)

@[simp, grind =]
theorem burgersAuxPot_apply (βu u uBar : ℝ) : burgersAuxPot βu u uBar = (βu / 2) * (u - uBar) ^ 2 :=
  (rfl)

theorem burgersAuxPot_self (βu uBar : ℝ) : burgersAuxPot βu uBar uBar = 0 := by
  simp [burgersAuxPot_apply]

/-- Nonnegativity of `burgersAuxPot` for $\beta_u \ge 0$. -/
theorem burgersAuxPot_nonneg {βu : ℝ} (hβ : 0 ≤ βu) (u uBar : ℝ) : 0 ≤ burgersAuxPot βu u uBar :=
  mul_nonneg (div_nonneg hβ zero_le_two) (sq_nonneg _)

/-- Derivative of `burgersAuxPot` with respect to the primal velocity $u$. -/
theorem hasDerivAt_burgersAuxPot_u (βu u uBar : ℝ) :
    HasDerivAt (fun v ↦ burgersAuxPot βu v uBar) (βu * (u - uBar)) u :=
  ((((hasDerivAt_id' u).sub_const uBar).pow 2).const_mul (βu / 2)).congr_deriv (by ring)

/-- Pre-dual Lagrangian density
$\mathcal{L}_H(u, \partial_x\lambda, \partial_t\lambda, p)
  = -u\,\partial_t\lambda - \frac{1}{2}u^2\,\partial_x\lambda + H(u, p)$. -/
def burgersLagrangian (H : ℝ → ℝ × ℝ → ℝ) (u dxLam dtLam : ℝ) (p : ℝ × ℝ) : ℝ :=
  -u * dtLam - u ^ 2 * dxLam / 2 + H u p

theorem burgersLagrangian_def (H : ℝ → ℝ × ℝ → ℝ) :
    burgersLagrangian H = fun u dxLam dtLam p ↦ -u * dtLam - u ^ 2 * dxLam / 2 + H u p := (rfl)

@[simp, grind =]
theorem burgersLagrangian_apply (H : ℝ → ℝ × ℝ → ℝ) (u dxLam dtLam : ℝ) (p : ℝ × ℝ) :
    burgersLagrangian H u dxLam dtLam p = -u * dtLam - u ^ 2 * dxLam / 2 + H u p := (rfl)

/-- Pre-dual Lagrangian specialized to `burgersAuxPot`:
$\mathcal{L}_H(u) = -u\,\partial_t\lambda - \frac{1}{2}u^2\,\partial_x\lambda
  + \frac{\beta_u}{2}(u - \bar{u})^2$. -/
def burgersShiftedLagrangian (βu u uBar dxLam dtLam : ℝ) : ℝ :=
  -u * dtLam - u ^ 2 * dxLam / 2 + burgersAuxPot βu u uBar

theorem burgersShiftedLagrangian_def :
    burgersShiftedLagrangian =
      fun βu u uBar dxLam dtLam ↦ -u * dtLam - u ^ 2 * dxLam / 2 + burgersAuxPot βu u uBar := (rfl)

@[simp, grind =]
theorem burgersShiftedLagrangian_apply (βu u uBar dxLam dtLam : ℝ) :
    burgersShiftedLagrangian βu u uBar dxLam dtLam =
      -u * dtLam - u ^ 2 * dxLam / 2 + burgersAuxPot βu u uBar := (rfl)

/-- Bridge identifying `burgersShiftedLagrangian` with `burgersLagrangian` for `burgersAuxPot`. -/
theorem burgersShiftedLagrangian_eq_burgersLagrangian (βu u : ℝ) (uBar : ℝ × ℝ → ℝ)
    (dxLam dtLam : ℝ) (p : ℝ × ℝ) :
    burgersShiftedLagrangian βu u (uBar p) dxLam dtLam =
      burgersLagrangian (fun v q ↦ burgersAuxPot βu v (uBar q)) u dxLam dtLam p := (rfl)

/-- Primal derivative $\frac{\partial\mathcal{L}_H}{\partial u}
= -\partial_t\lambda - u\,\partial_x\lambda + \beta_u(u - \bar{u})$. -/
theorem hasDerivAt_burgersShiftedLagrangian_u (βu u uBar dxLam dtLam : ℝ) :
    HasDerivAt (fun v ↦ burgersShiftedLagrangian βu v uBar dxLam dtLam)
      (-dtLam - u * dxLam + βu * (u - uBar)) u := by
  have h1 : HasDerivAt (fun v : ℝ ↦ -v * dtLam) (-dtLam) u :=
    (((hasDerivAt_id' u).neg).mul_const dtLam).congr_deriv (by ring)
  have h2 : HasDerivAt (fun v ↦ v ^ 2 * dxLam / 2) (u * dxLam) u :=
    ((((hasDerivAt_id' u).pow 2).mul_const dxLam).div_const 2).congr_deriv (by ring)
  exact (h1.sub h2).add (hasDerivAt_burgersAuxPot_u βu u uBar)

/-- Pointwise `deriv` formula for `burgersShiftedLagrangian` in $u$. -/
theorem deriv_burgersShiftedLagrangian_u (βu u uBar dxLam dtLam : ℝ) :
    deriv (fun v ↦ burgersShiftedLagrangian βu v uBar dxLam dtLam) u =
      -dtLam - u * dxLam + βu * (u - uBar) :=
  (hasDerivAt_burgersShiftedLagrangian_u βu u uBar dxLam dtLam).deriv

/-- Algebraic dual-to-primal (DtP) mapping formula
$U^{(H)}(\beta_u, \bar{u}, \partial_x\lambda, \partial_t\lambda) = \bar{u} +
(\bar{u}\,\partial_x\lambda + \partial_t\lambda) / (\beta_u - \partial_x\lambda)$. -/
def burgersDtPFormula (βu uBar dxLam dtLam : ℝ) : ℝ :=
  uBar + (uBar * dxLam + dtLam) / (βu - dxLam)

theorem burgersDtPFormula_def :
    burgersDtPFormula = fun βu uBar dxLam dtLam ↦ uBar + (uBar * dxLam + dtLam) / (βu - dxLam) :=
  (rfl)

@[simp, grind =]
theorem burgersDtPFormula_apply (βu uBar dxLam dtLam : ℝ) :
    burgersDtPFormula βu uBar dxLam dtLam = uBar + (uBar * dxLam + dtLam) / (βu - dxLam) := (rfl)

/-- Single-fraction form $(\beta_u \bar{u} + \partial_t\lambda) / (\beta_u - \partial_x\lambda)$ of
`burgersDtPFormula` whenever $\beta_u - \partial_x\lambda \neq 0$. -/
theorem burgersDtPFormula_eq_div {βu uBar dxLam dtLam : ℝ} (hne : βu - dxLam ≠ 0) :
    burgersDtPFormula βu uBar dxLam dtLam = (βu * uBar + dtLam) / (βu - dxLam) := by
  rw [burgersDtPFormula_apply]
  field_simp [hne]
  ring

/-- At $(\partial_x\lambda, \partial_t\lambda) = (0, 0)$ with $\beta_u \neq 0$, the DtP formula
recovers the base state $\bar{u}$. -/
theorem burgersDtPFormula_zero_grad {βu : ℝ} (hβ : βu ≠ 0) (uBar : ℝ) :
    burgersDtPFormula βu uBar 0 0 = uBar := by
  rw [burgersDtPFormula_eq_div (by simpa using hβ)]
  field_simp [hβ]
  ring

/-- Space-time DtP velocity field $\hat{u}(x, t) = U^{(H)}(\mathcal{D}(x, t), x, t)$. -/
def burgersDtP (βu : ℝ) (uBar lam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  burgersDtPFormula βu (uBar p) (partialX lam p.1 p.2) (partialT lam p.1 p.2)

theorem burgersDtP_def (βu : ℝ) (uBar lam : ℝ × ℝ → ℝ) :
    burgersDtP βu uBar lam =
      fun p ↦ burgersDtPFormula βu (uBar p) (partialX lam p.1 p.2) (partialT lam p.1 p.2) := (rfl)

@[simp, grind =]
theorem burgersDtP_apply (βu : ℝ) (uBar lam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersDtP βu uBar lam p =
      burgersDtPFormula βu (uBar p) (partialX lam p.1 p.2) (partialT lam p.1 p.2) := (rfl)

/-- **Square-completion identity** for `burgersShiftedLagrangian`: when
$\beta_u - \partial_x\lambda \neq 0$,
$\mathcal{L}_H(u) = \mathcal{L}_H(\hat{u}) + \frac{\beta_u - \partial_x\lambda}{2}(u - \hat{u})^2$.
-/
theorem burgersShiftedLagrangian_eq_dtp_add_sq {βu u uBar dxLam dtLam : ℝ}
    (hne : βu - dxLam ≠ 0) :
    burgersShiftedLagrangian βu u uBar dxLam dtLam =
      burgersShiftedLagrangian βu (burgersDtPFormula βu uBar dxLam dtLam) uBar dxLam dtLam +
        ((βu - dxLam) / 2) * (u - burgersDtPFormula βu uBar dxLam dtLam) ^ 2 := by
  simp only [burgersShiftedLagrangian_apply, burgersAuxPot_apply, burgersDtPFormula_eq_div hne]
  field_simp [hne]
  ring

/-- **DtP stationarity equivalence**: for $\beta_u - \partial_x\lambda \neq 0$, $u$ is stationary
for $v \mapsto \mathcal{L}_H(v)$ if and only if $u = \mathrm{burgersDtPFormula}$. -/
theorem burgersShiftedLagrangian_stationary_iff {βu u uBar dxLam dtLam : ℝ}
    (hne : βu - dxLam ≠ 0) :
    deriv (fun v ↦ burgersShiftedLagrangian βu v uBar dxLam dtLam) u = 0 ↔
      u = burgersDtPFormula βu uBar dxLam dtLam := by
  rw [deriv_burgersShiftedLagrangian_u, burgersDtPFormula_eq_div hne]
  constructor
  · intro h
    exact (eq_div_iff hne).mpr (by linarith)
  · intro hu
    have hmul : u * (βu - dxLam) = βu * uBar + dtLam := ((div_eq_iff hne).mp hu.symm).symm
    linarith

/-- Sharpness at the singular gradient $\partial_x\lambda = \beta_u$: the primal derivative of
`burgersShiftedLagrangian` becomes $-\partial_t\lambda - \beta_u\bar{u}$, independent of $u$. -/
theorem burgersShiftedLagrangian_deriv_eq_of_eq (βu u uBar dtLam : ℝ) :
    deriv (fun v ↦ burgersShiftedLagrangian βu v uBar βu dtLam) u = -dtLam - βu * uBar := by
  rw [deriv_burgersShiftedLagrangian_u]
  ring

/-- **Global pointwise minimization** in the convex regime $\partial_x\lambda < \beta_u$:
`burgersDtPFormula` minimizes $u \mapsto \mathcal{L}_H(u)$ over $u \in \mathbb{R}$. -/
theorem burgersShiftedLagrangian_dtp_le {βu u uBar dxLam dtLam : ℝ} (hlt : dxLam < βu) :
    burgersShiftedLagrangian βu (burgersDtPFormula βu uBar dxLam dtLam) uBar dxLam dtLam ≤
      burgersShiftedLagrangian βu u uBar dxLam dtLam := by
  have hpos : 0 < βu - dxLam := sub_pos.mpr hlt
  rw [burgersShiftedLagrangian_eq_dtp_add_sq (u := u) hpos.ne']
  have hnn : 0 ≤ ((βu - dxLam) / 2) * (u - burgersDtPFormula βu uBar dxLam dtLam) ^ 2 :=
    mul_nonneg (div_nonneg hpos.le zero_le_two) (sq_nonneg _)
  linarith

/-- **Strict global pointwise minimization** in the convex regime $\partial_x\lambda < \beta_u$:
for $u \neq \hat{u}$, $\mathcal{L}_H(\hat{u}) < \mathcal{L}_H(u)$. -/
theorem burgersShiftedLagrangian_dtp_lt {βu u uBar dxLam dtLam : ℝ} (hlt : dxLam < βu)
    (hu : u ≠ burgersDtPFormula βu uBar dxLam dtLam) :
    burgersShiftedLagrangian βu (burgersDtPFormula βu uBar dxLam dtLam) uBar dxLam dtLam <
      burgersShiftedLagrangian βu u uBar dxLam dtLam := by
  have hpos : 0 < βu - dxLam := sub_pos.mpr hlt
  rw [burgersShiftedLagrangian_eq_dtp_add_sq (u := u) hpos.ne']
  have hterm : 0 < ((βu - dxLam) / 2) * (u - burgersDtPFormula βu uBar dxLam dtLam) ^ 2 :=
    mul_pos (div_pos hpos zero_lt_two) (sq_pos_of_ne_zero (sub_ne_zero.mpr hu))
  linarith

/-- Jacobian derivative $\frac{\partial\hat{u}}{\partial(\partial_t\lambda)}
= \frac{1}{\beta_u - \partial_x\lambda}$ when $\beta_u - \partial_x\lambda \neq 0$. -/
theorem hasDerivAt_burgersDtPFormula_dtLam {βu uBar dxLam dtLam : ℝ} (hne : βu - dxLam ≠ 0) :
    HasDerivAt (fun s ↦ burgersDtPFormula βu uBar dxLam s) (1 / (βu - dxLam)) dtLam := by
  have hnum : HasDerivAt (fun s ↦ uBar * dxLam + s) 1 dtLam :=
    (hasDerivAt_id' dtLam).const_add (uBar * dxLam)
  have hden : HasDerivAt (fun _ : ℝ ↦ βu - dxLam) 0 dtLam := hasDerivAt_const dtLam (βu - dxLam)
  refine ((hnum.div hden hne).const_add uBar).congr_deriv ?_
  field_simp [hne]
  ring

/-- Jacobian derivative $\frac{\partial\hat{u}}{\partial(\partial_x\lambda)}
= \frac{\hat{u}}{\beta_u - \partial_x\lambda}$ when $\beta_u - \partial_x\lambda \neq 0$. -/
theorem hasDerivAt_burgersDtPFormula_dxLam {βu uBar dxLam dtLam : ℝ} (hne : βu - dxLam ≠ 0) :
    HasDerivAt (fun r ↦ burgersDtPFormula βu uBar r dtLam)
      (burgersDtPFormula βu uBar dxLam dtLam / (βu - dxLam)) dxLam := by
  have hnum : HasDerivAt (fun r ↦ uBar * r + dtLam) uBar dxLam :=
    (((hasDerivAt_id' dxLam).const_mul uBar).add_const dtLam).congr_deriv (by ring)
  have hden : HasDerivAt (fun r ↦ βu - r) (-1) dxLam :=
    ((hasDerivAt_const dxLam βu).sub (hasDerivAt_id' dxLam)).congr_deriv (by ring)
  refine ((hnum.div hden hne).const_add uBar).congr_deriv ?_
  rw [burgersDtPFormula_eq_div hne, div_div, ← sq]
  congr 1
  ring

/-- Pointwise envelope differentiation along an affine dual-gradient perturbation
$(\partial_x\lambda + r\,\partial_x\delta\lambda, \partial_t\lambda + r\,\partial_t\delta\lambda)$:
stationarity $\frac{\partial\mathcal{L}_H}{\partial u}(\hat{u}_\varepsilon) = 0$ reduces the
$r$-derivative at $\varepsilon$ to $-\hat{u}_\varepsilon\,\partial_t\delta\lambda
- \frac{1}{2}\hat{u}_\varepsilon^2\,\partial_x\delta\lambda$. -/
theorem hasDerivAt_burgersShiftedLagrangian_dtp_param
    {βu uBar dxLam dtLam ddxLam ddtLam ε : ℝ} (hne : βu - (dxLam + ε * ddxLam) ≠ 0) :
    HasDerivAt
      (fun r ↦ burgersShiftedLagrangian βu
        (burgersDtPFormula βu uBar (dxLam + r * ddxLam) (dtLam + r * ddtLam))
        uBar (dxLam + r * ddxLam) (dtLam + r * ddtLam))
      (-burgersDtPFormula βu uBar (dxLam + ε * ddxLam) (dtLam + ε * ddtLam) * ddtLam -
        (burgersDtPFormula βu uBar (dxLam + ε * ddxLam) (dtLam + ε * ddtLam)) ^ 2 *
          ddxLam / 2)
      ε := by
  let g : ℝ → ℝ := fun r ↦ burgersDtPFormula βu uBar (dxLam + r * ddxLam) (dtLam + r * ddtLam)
  have hdx : HasDerivAt (fun r ↦ dxLam + r * ddxLam) ddxLam ε := by
    simpa using ((hasDerivAt_id' ε).mul_const ddxLam).const_add dxLam
  have hdt : HasDerivAt (fun r ↦ dtLam + r * ddtLam) ddtLam ε := by
    simpa using ((hasDerivAt_id' ε).mul_const ddtLam).const_add dtLam
  have hg_diff : DifferentiableAt ℝ g ε := by
    change DifferentiableAt ℝ
      (fun r ↦ uBar + (uBar * (dxLam + r * ddxLam) + (dtLam + r * ddtLam)) /
        (βu - (dxLam + r * ddxLam))) ε
    exact (differentiableAt_const uBar).add
      ((((differentiableAt_const uBar).mul hdx.differentiableAt).add hdt.differentiableAt).div
        ((differentiableAt_const βu).sub hdx.differentiableAt) hne)
  have hg := hg_diff.hasDerivAt
  have hstat : -(dtLam + ε * ddtLam) - g ε * (dxLam + ε * ddxLam) + βu * (g ε - uBar) = 0 := by
    dsimp only [g]
    rw [burgersDtPFormula_apply]
    field_simp [hne]
    ring
  have h1 : HasDerivAt (fun r ↦ -g r * (dtLam + r * ddtLam))
      (-deriv g ε * (dtLam + ε * ddtLam) + -g ε * ddtLam) ε := hg.neg.mul hdt
  have h2 : HasDerivAt (fun r ↦ (g r) ^ 2 * (dxLam + r * ddxLam) / 2)
      ((2 * g ε * deriv g ε * (dxLam + ε * ddxLam) + (g ε) ^ 2 * ddxLam) / 2) ε :=
    (((hg.pow 2).congr_deriv (by ring)).mul hdx).div_const 2
  have h3 : HasDerivAt (fun r ↦ (βu / 2) * (g r - uBar) ^ 2)
      ((βu / 2) * (2 * (g ε - uBar) * deriv g ε)) ε :=
    (((hg.sub_const uBar).pow 2).congr_deriv (by ring)).const_mul (βu / 2)
  refine ((h1.sub h2).add h3).congr_deriv ?_
  linear_combination deriv g ε * hstat

end ShiftedLagrangianAndDtP

/-! ### Pre-dual and explicit dual action functionals -/

section DualActionFunctionals

/-- Space-time pre-dual action functional $\widehat{S}_H[u, \lambda]$ combining the bulk integral of
`burgersShiftedLagrangian` with the initial ($t = 0$) and inflow ($x = 0$) boundary integrals. -/
def burgersPreDualAction (L T βu : ℝ) (u0 ul : ℝ → ℝ) (uBar u lam : ℝ × ℝ → ℝ) : ℝ :=
  rectIntegral 0 L 0 T
    (fun p ↦ burgersShiftedLagrangian βu (u p) (uBar p) (partialX lam p.1 p.2)
      (partialT lam p.1 p.2)) -
    (∫ x in 0..L, u0 x * lam (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * lam (0, t))

theorem burgersPreDualAction_def (L T βu : ℝ) (u0 ul : ℝ → ℝ) (uBar u lam : ℝ × ℝ → ℝ) :
    burgersPreDualAction L T βu u0 ul uBar u lam =
      rectIntegral 0 L 0 T
        (fun p ↦ burgersShiftedLagrangian βu (u p) (uBar p) (partialX lam p.1 p.2)
          (partialT lam p.1 p.2)) -
        (∫ x in 0..L, u0 x * lam (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * lam (0, t)) := (rfl)

@[simp, grind =]
theorem burgersPreDualAction_apply (L T βu : ℝ) (u0 ul : ℝ → ℝ) (uBar u lam : ℝ × ℝ → ℝ) :
    burgersPreDualAction L T βu u0 ul uBar u lam =
      rectIntegral 0 L 0 T
        (fun p ↦ burgersShiftedLagrangian βu (u p) (uBar p) (partialX lam p.1 p.2)
          (partialT lam p.1 p.2)) -
        (∫ x in 0..L, u0 x * lam (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * lam (0, t)) := (rfl)

/-- Space-time dual action functional $S_H[\lambda] = \widehat{S}_H[\hat{u}, \lambda]$. -/
def burgersDualAction (L T βu : ℝ) (u0 ul : ℝ → ℝ) (uBar lam : ℝ × ℝ → ℝ) : ℝ :=
  burgersPreDualAction L T βu u0 ul uBar (burgersDtP βu uBar lam) lam

theorem burgersDualAction_def (L T βu : ℝ) (u0 ul : ℝ → ℝ) (uBar lam : ℝ × ℝ → ℝ) :
    burgersDualAction L T βu u0 ul uBar lam =
      burgersPreDualAction L T βu u0 ul uBar (burgersDtP βu uBar lam) lam := (rfl)

@[simp, grind =]
theorem burgersDualAction_apply (L T βu : ℝ) (u0 ul : ℝ → ℝ) (uBar lam : ℝ × ℝ → ℝ) :
    burgersDualAction L T βu u0 ul uBar lam =
      burgersPreDualAction L T βu u0 ul uBar (burgersDtP βu uBar lam) lam := (rfl)

/-- **Variational minimization over primal velocity fields**: on $[0, L] \times [0, T]$ with
$0 \le L$, $0 \le T$, continuous $u, \bar{u}, \partial_x\lambda, \partial_t\lambda$, and
$\partial_x\lambda < \beta_u$ pointwise, $S_H[\lambda] \le \widehat{S}_H[u, \lambda]$. -/
theorem burgersDualAction_le_burgersPreDualAction {L T βu : ℝ} {u0 ul : ℝ → ℝ}
    {uBar u lam : ℝ × ℝ → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hu : ContinuousOn u (spaceTimeClosedRect 0 L T))
    (hpx : ContinuousOn (fun p ↦ partialX lam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hpt : ContinuousOn (fun p ↦ partialT lam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, partialX lam p.1 p.2 < βu) :
    burgersDualAction L T βu u0 ul uBar lam ≤ burgersPreDualAction L T βu u0 ul uBar u lam := by
  rw [burgersDualAction_apply, burgersPreDualAction_apply, burgersPreDualAction_apply]
  suffices hbulk :
      rectIntegral 0 L 0 T
        (fun p ↦ burgersShiftedLagrangian βu (burgersDtP βu uBar lam p) (uBar p)
          (partialX lam p.1 p.2) (partialT lam p.1 p.2)) ≤
      rectIntegral 0 L 0 T
        (fun p ↦ burgersShiftedLagrangian βu (u p) (uBar p)
          (partialX lam p.1 p.2) (partialT lam p.1 p.2)) by linarith
  let R : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Icc 0 T
  rw [spaceTimeClosedRect_def] at huBar hu hpx hpt hgap
  have hdtp_cont : ContinuousOn (burgersDtP βu uBar lam) R :=
    huBar.add (((huBar.mul hpx).add hpt).div (continuousOn_const.sub hpx)
      fun p hp ↦ (sub_pos.mpr (hgap p hp)).ne')
  have hf_cont : ContinuousOn
      (fun p ↦ burgersShiftedLagrangian βu (burgersDtP βu uBar lam p) (uBar p)
        (partialX lam p.1 p.2) (partialT lam p.1 p.2)) R :=
    ((hdtp_cont.neg.mul hpt).sub (((hdtp_cont.pow 2).mul hpx).div_const 2)).add
      (continuousOn_const.mul ((hdtp_cont.sub huBar).pow 2))
  have hg_cont : ContinuousOn
      (fun p ↦ burgersShiftedLagrangian βu (u p) (uBar p)
        (partialX lam p.1 p.2) (partialT lam p.1 p.2)) R :=
    ((hu.neg.mul hpt).sub (((hu.pow 2).mul hpx).div_const 2)).add
      (continuousOn_const.mul ((hu.sub huBar).pow 2))
  rw [rectIntegral_eq_setIntegral_Ioc hL hT hf_cont, rectIntegral_eq_setIntegral_Ioc hL hT hg_cont]
  have hsub : Set.Ioc 0 L ×ˢ Set.Ioc 0 T ⊆ R := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hK : IsCompact R := isCompact_Icc.prod isCompact_Icc
  exact setIntegral_mono_on ((hf_cont.integrableOn_compact hK).mono_set hsub)
    ((hg_cont.integrableOn_compact hK).mono_set hsub) (measurableSet_Ioc.prod measurableSet_Ioc)
    fun p hp ↦ burgersShiftedLagrangian_dtp_le (hgap p (hsub hp))

/-- Nonlinear dual kernel $\mathbb{K}|_{\mathcal{D}} =
-1 / (2\beta_u(1 - \partial_x\lambda / \beta_u))$ in the explicit dual functional representation. -/
def burgersDualKernel (βu dxLam : ℝ) : ℝ := -1 / (2 * βu * (1 - dxLam / βu))

theorem burgersDualKernel_def :
    burgersDualKernel = fun βu dxLam ↦ -1 / (2 * βu * (1 - dxLam / βu)) := (rfl)

@[simp, grind =]
theorem burgersDualKernel_apply (βu dxLam : ℝ) :
    burgersDualKernel βu dxLam = -1 / (2 * βu * (1 - dxLam / βu)) := (rfl)

/-- Simplified rational form $\mathbb{K}|_{\mathcal{D}} = -1 / (2(\beta_u - \partial_x\lambda))$
for $\beta_u \neq 0$ and $\beta_u - \partial_x\lambda \neq 0$. -/
theorem burgersDualKernel_eq {βu dxLam : ℝ} (hβ : βu ≠ 0) (hne : βu - dxLam ≠ 0) :
    burgersDualKernel βu dxLam = -1 / (2 * (βu - dxLam)) := by
  have hsub : 1 - dxLam / βu ≠ 0 := by
    intro h0
    apply hne
    have h1 : dxLam / βu = 1 := by linarith
    have h2 : dxLam = βu := (div_eq_one_iff_eq hβ).mp h1
    linarith
  have hden : 2 * βu * (1 - dxLam / βu) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hβ) hsub
  have hden2 : 2 * (βu - dxLam) ≠ 0 := mul_ne_zero two_ne_zero hne
  rw [burgersDualKernel_apply, div_eq_div_iff hden hden2]
  field_simp [hβ]

/-- Strict negativity of `burgersDualKernel` when $\beta_u \neq 0$ and
$\partial_x\lambda < \beta_u$. -/
theorem burgersDualKernel_neg {βu dxLam : ℝ} (hβ : βu ≠ 0) (hlt : dxLam < βu) :
    burgersDualKernel βu dxLam < 0 := by
  have hpos : 0 < βu - dxLam := sub_pos.mpr hlt
  rw [burgersDualKernel_eq hβ hpos.ne']
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos zero_lt_two hpos)

/-- Non-positivity of the nonlinear quadratic bulk integrand
$\mathbb{K}|_{\mathcal{D}}(\partial_t\lambda + \bar{u}\,\partial_x\lambda)^2 \le 0$ whenever
$\beta_u \neq 0$ and $\partial_x\lambda < \beta_u$. -/
theorem burgersDualKernel_mul_sq_nonpos {βu uBar dxLam dtLam : ℝ} (hβ : βu ≠ 0)
    (hlt : dxLam < βu) :
    burgersDualKernel βu dxLam * (dtLam + uBar * dxLam) ^ 2 ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (burgersDualKernel_neg hβ hlt).le (sq_nonneg _)

/-- **Pointwise explicit dual Lagrangian identity**: for $\beta_u \neq 0$ and
$\beta_u - \partial_x\lambda \neq 0$, $\mathcal{L}_H(\hat{u}) =
\mathbb{K}|_{\mathcal{D}}(\partial_t\lambda + \bar{u}\,\partial_x\lambda)^2 -
(\bar{u}\,\partial_t\lambda + \bar{u}^2\,\partial_x\lambda / 2)$. -/
theorem burgersShiftedLagrangian_dtp_eq_explicit {βu uBar dxLam dtLam : ℝ} (hβ : βu ≠ 0)
    (hne : βu - dxLam ≠ 0) :
    burgersShiftedLagrangian βu (burgersDtPFormula βu uBar dxLam dtLam) uBar dxLam dtLam =
      burgersDualKernel βu dxLam * (dtLam + uBar * dxLam) ^ 2 -
        (uBar * dtLam + uBar ^ 2 * dxLam / 2) := by
  rw [burgersShiftedLagrangian_apply, burgersAuxPot_apply, burgersDtPFormula_eq_div hne,
    burgersDualKernel_eq hβ hne]
  field_simp [hne]
  ring

/-- **Explicit integral representation of the dual action functional** $S_H[\lambda]$ separating the
quadratic-gradient kernel integral, linear base-state integral, and boundary integrals. -/
theorem burgersDualAction_eq_explicit {L T βu : ℝ} {u0 ul : ℝ → ℝ} {uBar lam : ℝ × ℝ → ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hβ : βu ≠ 0)
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hpx : ContinuousOn (fun p ↦ partialX lam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hpt : ContinuousOn (fun p ↦ partialT lam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hne : ∀ p ∈ spaceTimeClosedRect 0 L T, βu - partialX lam p.1 p.2 ≠ 0) :
    burgersDualAction L T βu u0 ul uBar lam =
      rectIntegral 0 L 0 T
        (fun p ↦ burgersDualKernel βu (partialX lam p.1 p.2) *
          (partialT lam p.1 p.2 + uBar p * partialX lam p.1 p.2) ^ 2) -
      rectIntegral 0 L 0 T
        (fun p ↦ uBar p * partialT lam p.1 p.2 + (uBar p) ^ 2 * partialX lam p.1 p.2 / 2) -
      (∫ x in 0..L, u0 x * lam (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * lam (0, t)) := by
  rw [burgersDualAction_apply, burgersPreDualAction_apply]
  rw [spaceTimeClosedRect_def] at huBar hpx hpt hne
  have hcongr : rectIntegral 0 L 0 T
      (fun p ↦ burgersShiftedLagrangian βu (burgersDtP βu uBar lam p) (uBar p)
        (partialX lam p.1 p.2) (partialT lam p.1 p.2)) =
      rectIntegral 0 L 0 T
        (fun p ↦ burgersDualKernel βu (partialX lam p.1 p.2) *
            (partialT lam p.1 p.2 + uBar p * partialX lam p.1 p.2) ^ 2 -
          (uBar p * partialT lam p.1 p.2 + (uBar p) ^ 2 * partialX lam p.1 p.2 / 2)) :=
    rectIntegral_congr hL hT fun p hp ↦ burgersShiftedLagrangian_dtp_eq_explicit hβ (hne p hp)
  have hker_cont : ContinuousOn (fun p : ℝ × ℝ ↦ burgersDualKernel βu (partialX lam p.1 p.2))
      (Set.Icc 0 L ×ˢ Set.Icc 0 T) :=
    (continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub hpx))
      fun p hp ↦ mul_ne_zero two_ne_zero (hne p hp)).congr
      fun p hp ↦ burgersDualKernel_eq hβ (hne p hp)
  have hf1 : ContinuousOn
      (fun p : ℝ × ℝ ↦ burgersDualKernel βu (partialX lam p.1 p.2) *
        (partialT lam p.1 p.2 + uBar p * partialX lam p.1 p.2) ^ 2)
      (Set.Icc 0 L ×ˢ Set.Icc 0 T) := hker_cont.mul ((hpt.add (huBar.mul hpx)).pow 2)
  have hf2 : ContinuousOn
      (fun p : ℝ × ℝ ↦ uBar p * partialT lam p.1 p.2 + (uBar p) ^ 2 * partialX lam p.1 p.2 / 2)
      (Set.Icc 0 L ×ˢ Set.Icc 0 T) := (huBar.mul hpt).add (((huBar.pow 2).mul hpx).div_const 2)
  rw [hcongr, rectIntegral_sub hL hT hf1 hf2]

end DualActionFunctionals

/-! ### First variation, weak residual, Erratum 1, and Euler–Lagrange equivalence -/

section FirstVariationAndEulerLagrange

private lemma c1_slice_props_of_contDiffAt {S : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hu : ∀ p ∈ S, ContDiffAt ℝ 1 u p) :
    ContinuousOn u S ∧
      (∀ p ∈ S, DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1) ∧
      (∀ p ∈ S, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
      ContinuousOn (fun p ↦ partialX u p.1 p.2) S ∧
      ContinuousOn (fun p ↦ partialT u p.1 p.2) S := by
  have hdx : ∀ q, DifferentiableAt ℝ u q →
      HasDerivAt (fun y ↦ u (y, q.2)) (fderiv ℝ u q (1, 0)) q.1 := fun q hq ↦
    hq.hasFDerivAt.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  have hdt : ∀ q, DifferentiableAt ℝ u q →
      HasDerivAt (fun s ↦ u (q.1, s)) (fderiv ℝ u q (0, 1)) q.2 := fun q hq ↦
    hq.hasFDerivAt.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  refine ⟨fun p hp ↦ (hu p hp).continuousAt.continuousWithinAt,
    fun p hp ↦ (hdx p ((hu p hp).differentiableAt one_ne_zero)).differentiableAt,
    fun p hp ↦ (hdt p ((hu p hp).differentiableAt one_ne_zero)).differentiableAt,
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hev : (fun q : ℝ × ℝ ↦ fderiv ℝ u q (1, 0)) =ᶠ[𝓝 p] fun q ↦ partialX u q.1 q.2 := by
      filter_upwards [(hu p hp).eventually (by simp)] with q hq
      rw [partialX_apply, (hdx q (hq.differentiableAt one_ne_zero)).deriv]
    exact ((((hu p hp).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).congr hev).continuousWithinAt
  · have hev : (fun q : ℝ × ℝ ↦ fderiv ℝ u q (0, 1)) =ᶠ[𝓝 p] fun q ↦ partialT u q.1 q.2 := by
      filter_upwards [(hu p hp).eventually (by simp)] with q hq
      rw [partialT_apply, (hdt q (hq.differentiableAt one_ne_zero)).deriv]
    exact ((((hu p hp).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).congr hev).continuousWithinAt

private lemma hasDerivAt_affine_boundary_integral {δ b : ℝ} {w l dl : ℝ → ℝ}
    (hδ : 0 < δ) (hb : 0 ≤ b) (hw : ContinuousOn w (Set.Icc 0 b))
    (hl : ContinuousOn l (Set.Icc 0 b)) (hdl : ContinuousOn dl (Set.Icc 0 b)) :
    HasDerivAt (fun ε ↦ ∫ s in 0..b, w s * (l s + ε * dl s)) (∫ s in 0..b, w s * dl s) 0 := by
  have hw_p : ContinuousOn (fun q : ℝ × ℝ ↦ w q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc 0 b) :=
    hw.comp continuousOn_snd fun _ hq ↦ hq.2
  have hl_p : ContinuousOn (fun q : ℝ × ℝ ↦ l q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc 0 b) :=
    hl.comp continuousOn_snd fun _ hq ↦ hq.2
  have hdl_p : ContinuousOn (fun q : ℝ × ℝ ↦ dl q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc 0 b) :=
    hdl.comp continuousOn_snd fun _ hq ↦ hq.2
  refine hasDerivAt_intervalIntegral_of_continuousOn hδ hb
    (G := fun ε s ↦ w s * (l s + ε * dl s)) (G' := fun _ s ↦ w s * dl s)
    (hw_p.mul (hl_p.add (continuousOn_fst.mul hdl_p))) (hw_p.mul hdl_p) fun ε _ s _ ↦ ?_
  exact ((((hasDerivAt_id' ε).mul_const (dl s)).const_add (l s)).const_mul (w s)).congr_deriv
    (by ring)

/-- First-variation weak residual $\delta^{(1)} S_H[\lambda; \delta\lambda]$ of the dual Burgers
action functional in direction $\delta\lambda$. -/
def burgersWeakResidual (L T βu : ℝ) (u0 ul : ℝ → ℝ) (uBar lam δlam : ℝ × ℝ → ℝ) : ℝ :=
  rectIntegral 0 L 0 T
    (fun p ↦ -burgersDtP βu uBar lam p * partialT δlam p.1 p.2 -
      (burgersDtP βu uBar lam p) ^ 2 * partialX δlam p.1 p.2 / 2) -
    (∫ x in 0..L, u0 x * δlam (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * δlam (0, t))

theorem burgersWeakResidual_def (L T βu : ℝ) (u0 ul : ℝ → ℝ) (uBar lam δlam : ℝ × ℝ → ℝ) :
    burgersWeakResidual L T βu u0 ul uBar lam δlam =
      rectIntegral 0 L 0 T
        (fun p ↦ -burgersDtP βu uBar lam p * partialT δlam p.1 p.2 -
          (burgersDtP βu uBar lam p) ^ 2 * partialX δlam p.1 p.2 / 2) -
        (∫ x in 0..L, u0 x * δlam (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * δlam (0, t)) := (rfl)

@[simp, grind =]
theorem burgersWeakResidual_apply (L T βu : ℝ) (u0 ul : ℝ → ℝ) (uBar lam δlam : ℝ × ℝ → ℝ) :
    burgersWeakResidual L T βu u0 ul uBar lam δlam =
      rectIntegral 0 L 0 T
        (fun p ↦ -burgersDtP βu uBar lam p * partialT δlam p.1 p.2 -
          (burgersDtP βu uBar lam p) ^ 2 * partialX δlam p.1 p.2 / 2) -
        (∫ x in 0..L, u0 x * δlam (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * δlam (0, t)) := (rfl)

theorem burgersWeakResidual_zero_right (L T βu : ℝ) (u0 ul : ℝ → ℝ) (uBar lam : ℝ × ℝ → ℝ) :
    burgersWeakResidual L T βu u0 ul uBar lam 0 = 0 := by
  rw [burgersWeakResidual_apply]
  simp only [Pi.zero_apply, mul_zero, sub_zero, intervalIntegral.integral_zero]
  have hz : (fun p : ℝ × ℝ ↦ -burgersDtP βu uBar lam p * partialT 0 p.1 p.2 -
      (burgersDtP βu uBar lam p) ^ 2 * partialX 0 p.1 p.2 / 2) = 0 := funext fun _ ↦ by simp
  rw [hz, rectIntegral_zero]

/-- The printed residual expression $R[\lambda; \delta\lambda]$ using $\lambda(x, 0)$ and
$\lambda(0, t)$ in place of $\delta\lambda(x, 0)$ and $\delta\lambda(0, t)$ in the boundary
integrals. -/
def burgersWeakResidualPrinted (L T βu : ℝ) (u0 ul : ℝ → ℝ) (uBar lam δlam : ℝ × ℝ → ℝ) : ℝ :=
  rectIntegral 0 L 0 T
    (fun p ↦ -burgersDtP βu uBar lam p * partialT δlam p.1 p.2 -
      (burgersDtP βu uBar lam p) ^ 2 * partialX δlam p.1 p.2 / 2) -
    (∫ x in 0..L, u0 x * lam (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * lam (0, t))

theorem burgersWeakResidualPrinted_def (L T βu : ℝ) (u0 ul : ℝ → ℝ)
    (uBar lam δlam : ℝ × ℝ → ℝ) :
    burgersWeakResidualPrinted L T βu u0 ul uBar lam δlam =
      rectIntegral 0 L 0 T
        (fun p ↦ -burgersDtP βu uBar lam p * partialT δlam p.1 p.2 -
          (burgersDtP βu uBar lam p) ^ 2 * partialX δlam p.1 p.2 / 2) -
        (∫ x in 0..L, u0 x * lam (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * lam (0, t)) := (rfl)

@[simp, grind =]
theorem burgersWeakResidualPrinted_apply (L T βu : ℝ) (u0 ul : ℝ → ℝ)
    (uBar lam δlam : ℝ × ℝ → ℝ) :
    burgersWeakResidualPrinted L T βu u0 ul uBar lam δlam =
      rectIntegral 0 L 0 T
        (fun p ↦ -burgersDtP βu uBar lam p * partialT δlam p.1 p.2 -
          (burgersDtP βu uBar lam p) ^ 2 * partialX δlam p.1 p.2 / 2) -
        (∫ x in 0..L, u0 x * lam (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * lam (0, t)) := (rfl)

/-- Evaluating `burgersWeakResidualPrinted` at $\delta\lambda = 0$ leaves the unvaried boundary
integrals of $\lambda$. -/
theorem burgersWeakResidualPrinted_zero_right (L T βu : ℝ) (u0 ul : ℝ → ℝ)
    (uBar lam : ℝ × ℝ → ℝ) :
    burgersWeakResidualPrinted L T βu u0 ul uBar lam 0 =
      -(∫ x in 0..L, u0 x * lam (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * lam (0, t)) := by
  rw [burgersWeakResidualPrinted_apply]
  have hz : (fun p : ℝ × ℝ ↦ -burgersDtP βu uBar lam p * partialT 0 p.1 p.2 -
      (burgersDtP βu uBar lam p) ^ 2 * partialX 0 p.1 p.2 / 2) = 0 := funext fun _ ↦ by simp
  rw [hz, rectIntegral_zero, zero_sub]

/-- **First variation theorem for the dual Burgers action functional**: for $0 \le L$, $0 \le T$,
continuous $u_0$ on $[0, L]$, continuous $u_l$ on $[0, T]$, continuous $\bar{u}$ on
$[0, L] \times [0, T]$, $C^1$ fields $\lambda, \delta\lambda$ on $[0, L] \times [0, T]$, and
$\partial_x\lambda < \beta_u$ on $[0, L] \times [0, T]$,
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0} S_H[\lambda + \varepsilon\,\delta\lambda]
= \delta^{(1)} S_H[\lambda; \delta\lambda]$. -/
theorem hasDerivAt_burgersDualAction {L T βu : ℝ} {u0 ul : ℝ → ℝ}
    {uBar lam δlam : ℝ × ℝ → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hu0 : ContinuousOn u0 (Set.Icc 0 L)) (hul : ContinuousOn ul (Set.Icc 0 T))
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 lam p)
    (hδlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 δlam p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, partialX lam p.1 p.2 < βu) :
    HasDerivAt
      (fun ε ↦ burgersDualAction L T βu u0 ul uBar (fun p ↦ lam p + ε * δlam p))
      (burgersWeakResidual L T βu u0 ul uBar lam δlam) 0 := by
  obtain ⟨hlam_c, hlam_dx, hlam_dt, hlam_px, hlam_pt⟩ := c1_slice_props_of_contDiffAt hlam
  obtain ⟨hδlam_c, hδlam_dx, hδlam_dt, hδlam_px, hδlam_pt⟩ := c1_slice_props_of_contDiffAt hδlam
  rw [spaceTimeClosedRect_def] at huBar hlam_c hlam_dx hlam_dt hlam_px hlam_pt hgap
  rw [spaceTimeClosedRect_def] at hδlam_c hδlam_dx hδlam_dt hδlam_px hδlam_pt
  let R : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Icc 0 T
  have hKR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨pMin, hpMin_mem, hpMin⟩ := hKR.exists_isMinOn ⟨(0, 0), ⟨le_rfl, hL⟩, ⟨le_rfl, hT⟩⟩
    ((continuousOn_const (c := βu)).sub hlam_px)
  let m : ℝ := βu - partialX lam pMin.1 pMin.2
  have hm_pos : 0 < m := sub_pos.mpr (hgap pMin hpMin_mem)
  obtain ⟨B, hB⟩ := hKR.bddAbove_image hδlam_px.norm
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let δ : ℝ := m / (2 * M)
  have hδ_pos : 0 < δ := div_pos hm_pos (mul_pos zero_lt_two hM_pos)
  have hden_pos : ∀ ε ∈ Set.Icc (-δ) δ, ∀ p ∈ R,
      0 < βu - (partialX lam p.1 p.2 + ε * partialX δlam p.1 p.2) := by
    intro ε hε p hp
    have hm_le : m ≤ βu - partialX lam p.1 p.2 := hpMin hp
    have hp_abs : |partialX δlam p.1 p.2| ≤ M := by
      have hB_le : ‖partialX δlam p.1 p.2‖ ≤ B := hB ⟨p, hp, rfl⟩
      rw [Real.norm_eq_abs] at hB_le
      exact hB_le.trans (le_max_left B 1)
    have hprod : |ε * partialX δlam p.1 p.2| ≤ m / 2 := by
      rw [abs_mul]
      calc |ε| * |partialX δlam p.1 p.2|
          ≤ δ * M := mul_le_mul (abs_le.mpr hε) hp_abs (abs_nonneg _) hδ_pos.le
        _ = m / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
    linarith [hm_le, (le_abs_self (ε * partialX δlam p.1 p.2)).trans hprod]
  let uEps : ℝ → ℝ × ℝ → ℝ := fun ε p ↦ burgersDtPFormula βu (uBar p)
    (partialX lam p.1 p.2 + ε * partialX δlam p.1 p.2)
    (partialT lam p.1 p.2 + ε * partialT δlam p.1 p.2)
  let F : ℝ → ℝ × ℝ → ℝ := fun ε p ↦ burgersShiftedLagrangian βu (uEps ε p) (uBar p)
    (partialX lam p.1 p.2 + ε * partialX δlam p.1 p.2)
    (partialT lam p.1 p.2 + ε * partialT δlam p.1 p.2)
  let F' : ℝ → ℝ × ℝ → ℝ := fun ε p ↦
    -uEps ε p * partialT δlam p.1 p.2 - (uEps ε p) ^ 2 * partialX δlam p.1 p.2 / 2
  let P : Set (ℝ × (ℝ × ℝ)) := Set.Icc (-δ) δ ×ˢ R
  have hpx_P : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ partialX lam q.2.1 q.2.2) P :=
    hlam_px.comp continuousOn_snd fun _ hq ↦ hq.2
  have hpt_P : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ partialT lam q.2.1 q.2.2) P :=
    hlam_pt.comp continuousOn_snd fun _ hq ↦ hq.2
  have hdpx_P : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ partialX δlam q.2.1 q.2.2) P :=
    hδlam_px.comp continuousOn_snd fun _ hq ↦ hq.2
  have hdpt_P : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ partialT δlam q.2.1 q.2.2) P :=
    hδlam_pt.comp continuousOn_snd fun _ hq ↦ hq.2
  have huBar_P : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ uBar q.2) P :=
    huBar.comp continuousOn_snd fun _ hq ↦ hq.2
  have hdx_eps : ContinuousOn
      (fun q : ℝ × (ℝ × ℝ) ↦ partialX lam q.2.1 q.2.2 + q.1 * partialX δlam q.2.1 q.2.2) P :=
    hpx_P.add (continuousOn_fst.mul hdpx_P)
  have hdt_eps : ContinuousOn
      (fun q : ℝ × (ℝ × ℝ) ↦ partialT lam q.2.1 q.2.2 + q.1 * partialT δlam q.2.1 q.2.2) P :=
    hpt_P.add (continuousOn_fst.mul hdpt_P)
  have huEps_cont : ContinuousOn (Function.uncurry uEps) P :=
    huBar_P.add (((huBar_P.mul hdx_eps).add hdt_eps).div (continuousOn_const.sub hdx_eps)
      fun q hq ↦ (hden_pos q.1 hq.1 q.2 hq.2).ne')
  have hF_cont : ContinuousOn (Function.uncurry F) P :=
    ((huEps_cont.neg.mul hdt_eps).sub (((huEps_cont.pow 2).mul hdx_eps).div_const 2)).add
      (continuousOn_const.mul ((huEps_cont.sub huBar_P).pow 2))
  have hF'_cont : ContinuousOn (Function.uncurry F') P :=
    (huEps_cont.neg.mul hdpt_P).sub (((huEps_cont.pow 2).mul hdpx_P).div_const 2)
  have hBulk : HasDerivAt (fun ε ↦ rectIntegral 0 L 0 T (F ε))
      (rectIntegral 0 L 0 T (F' 0)) 0 :=
    hasDerivAt_rectIntegral_of_continuousOn hδ_pos hL hT hF_cont hF'_cont
      fun ε hε p hp ↦ hasDerivAt_burgersShiftedLagrangian_dtp_param (hden_pos ε hε p hp).ne'
  have hBulk_eq : ∀ ε, rectIntegral 0 L 0 T
      (fun p ↦ burgersShiftedLagrangian βu
        (burgersDtP βu uBar (fun q ↦ lam q + ε * δlam q) p) (uBar p)
        (partialX (fun q ↦ lam q + ε * δlam q) p.1 p.2)
        (partialT (fun q ↦ lam q + ε * δlam q) p.1 p.2)) = rectIntegral 0 L 0 T (F ε) :=
    fun ε ↦ rectIntegral_congr hL hT fun p hp ↦ by
      have hpx_l : partialX (fun q ↦ lam q + ε * δlam q) p.1 p.2 =
          partialX lam p.1 p.2 + ε * partialX δlam p.1 p.2 := by
        rw [partialX_add (hlam_dx p hp) ((hδlam_dx p hp).const_mul ε), partialX_smul]
      have hpt_l : partialT (fun q ↦ lam q + ε * δlam q) p.1 p.2 =
          partialT lam p.1 p.2 + ε * partialT δlam p.1 p.2 := by
        rw [partialT_add (hlam_dt p hp) ((hδlam_dt p hp).const_mul ε), partialT_smul]
      simp only [F, uEps, burgersDtP_apply, hpx_l, hpt_l]
  have hF'0_eq : rectIntegral 0 L 0 T (F' 0) = rectIntegral 0 L 0 T
      (fun p ↦ -burgersDtP βu uBar lam p * partialT δlam p.1 p.2 -
        (burgersDtP βu uBar lam p) ^ 2 * partialX δlam p.1 p.2 / 2) :=
    rectIntegral_congr hL hT fun p _ ↦ by simp [F', uEps, burgersDtP_apply]
  rw [hF'0_eq] at hBulk
  have hBulk' := hBulk.congr_of_eventuallyEq (Eventually.of_forall hBulk_eq)
  have h0T_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have h0L_mem : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL⟩
  have hBndX : HasDerivAt (fun ε ↦ ∫ x in 0..L, u0 x * (lam (x, 0) + ε * δlam (x, 0)))
      (∫ x in 0..L, u0 x * δlam (x, 0)) 0 :=
    hasDerivAt_affine_boundary_integral hδ_pos hL hu0
      (hlam_c.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, h0T_mem⟩)
      (hδlam_c.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, h0T_mem⟩)
  have hBndT : HasDerivAt (fun ε ↦ ∫ t in 0..T, (ul t) ^ 2 / 2 * (lam (0, t) + ε * δlam (0, t)))
      (∫ t in 0..T, (ul t) ^ 2 / 2 * δlam (0, t)) 0 :=
    hasDerivAt_affine_boundary_integral hδ_pos hT ((hul.pow 2).div_const 2)
      (hlam_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨h0L_mem, ht⟩)
      (hδlam_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨h0L_mem, ht⟩)
  exact (hBulk'.sub hBndX).sub hBndT

/-- **Erratum 1 concrete counterexample**: on $(0, 1) \times (0, 1)$ with $\beta_u = 2$, constant
unit data $u_0 = u_l = \bar{u} = 1$, and $\lambda(x, t) = (1 - x)(1 - t)$ (satisfying
$\lambda(1, t) = \lambda(x, 1) = 0$ and $\partial_x\lambda < 2$ on $[0, 1] \times [0, 1]$), at
$\delta\lambda = 0$ we have `burgersWeakResidual = 0` whereas
`burgersWeakResidualPrinted = -3 / 4 ≠ 0`. -/
theorem burgersWeakResidualPrinted_counterexample :
    let lam : ℝ × ℝ → ℝ := fun p ↦ (1 - p.1) * (1 - p.2)
    (∀ t, lam (1, t) = 0) ∧
      (∀ x, lam (x, 1) = 0) ∧
      (∀ p ∈ spaceTimeClosedRect 0 1 1, partialX lam p.1 p.2 < 2) ∧
      burgersWeakResidual 1 1 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) lam 0 = 0 ∧
      burgersWeakResidualPrinted 1 1 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) lam 0 = -3 / 4 ∧
      burgersWeakResidualPrinted 1 1 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) lam 0 ≠ 0 := by
  intro lam
  have hval :
      burgersWeakResidualPrinted 1 1 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) lam 0 = -3 / 4 := by
    rw [burgersWeakResidualPrinted_zero_right]
    have hint1 : (∫ s in (0 : ℝ)..1, (1 : ℝ) - s) = 1 / 2 := by
      have hd : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2) (1 - s) s :=
        fun s _ ↦ ((hasDerivAt_id' s).sub
          ((((hasDerivAt_id' s).pow 2).div_const 2).congr_deriv (by ring))).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id').intervalIntegrable 0 1)]
      norm_num
    have hx : (∫ x in (0 : ℝ)..1, (1 : ℝ) * lam (x, 0)) = 1 / 2 := by
      have hrew : (fun x : ℝ ↦ (1 : ℝ) * lam (x, 0)) = fun x ↦ 1 - x :=
        funext fun x ↦ by simp [lam]
      rw [hrew, hint1]
    have ht : (∫ t in (0 : ℝ)..1, (1 : ℝ) ^ 2 / 2 * lam (0, t)) = 1 / 4 := by
      have hrew : (fun t : ℝ ↦ (1 : ℝ) ^ 2 / 2 * lam (0, t)) = fun t ↦ (1 / 2 : ℝ) * (1 - t) :=
        funext fun t ↦ by simp [lam]
      rw [hrew, intervalIntegral.integral_const_mul, hint1]
      norm_num
    rw [hx, ht]
    norm_num
  refine ⟨fun t ↦ by simp [lam], fun x ↦ by simp [lam], ?_,
    burgersWeakResidual_zero_right _ _ _ _ _ _ _, hval, by rw [hval]; norm_num⟩
  intro p hp
  rw [mem_spaceTimeClosedRect] at hp
  have hd : HasDerivAt (fun y : ℝ ↦ (1 - y) * (1 - p.2)) (-(1 - p.2)) p.1 :=
    ((((hasDerivAt_const p.1 (1 : ℝ)).sub (hasDerivAt_id' p.1)).mul_const (1 - p.2))).congr_deriv
      (by ring)
  rw [partialX_apply, hd.deriv]
  linarith [hp.2.2]

/-- **Erratum 1 general obstruction**: for $0 < L$ and $0 < T$, no continuous $\lambda$ on
$[0, L] \times [0, T]$ with $\lambda(x, 0) > 0$ on $(0, L)$ and $\lambda(0, t) \ge 0$ on $[0, T]$
can satisfy `burgersWeakResidualPrinted = 0` for all smooth admissible $\delta\lambda$ when
$u_0 = u_l = 1$. -/
theorem not_forall_burgersWeakResidualPrinted_eq_zero_of_pos {L T βu : ℝ}
    {uBar lam : ℝ × ℝ → ℝ} (hL : 0 < L) (hT : 0 < T)
    (hlam : ContinuousOn lam (spaceTimeClosedRect 0 L T))
    (hpos : ∀ x ∈ Set.Ioo 0 L, 0 < lam (x, 0))
    (hnonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ lam (0, t)) :
    ¬ (∀ δlam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δlam → (∀ x, δlam (x, T) = 0) →
        (∀ t, δlam (L, t) = 0) →
        burgersWeakResidualPrinted L T βu (fun _ ↦ 1) (fun _ ↦ 1) uBar lam δlam = 0) := by
  intro hall
  have h0 := hall 0 contDiff_const (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [burgersWeakResidualPrinted_zero_right] at h0
  rw [spaceTimeClosedRect_def] at hlam
  have hx_cont : ContinuousOn (fun x ↦ (1 : ℝ) * lam (x, 0)) (Set.Icc 0 L) :=
    continuousOn_const.mul
      (hlam.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, le_rfl, hT.le⟩)
  have hx_pos : 0 < ∫ x in 0..L, (1 : ℝ) * lam (x, 0) := by
    rw [intervalIntegral.integral_of_le hL.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hint : IntegrableOn (fun x ↦ (1 : ℝ) * lam (x, 0)) (Set.Ioo 0 L) :=
      (hx_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hae : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 L), (0 : ℝ) ≤ (1 : ℝ) * lam (x, 0) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by linarith [hpos x hx]
    rw [setIntegral_pos_iff_support_of_nonneg_ae hae hint]
    have hsupp : Set.Ioo 0 L ⊆ Function.support (fun x ↦ (1 : ℝ) * lam (x, 0)) := fun x hx ↦
      Function.mem_support.mpr (by linarith [hpos x hx])
    rw [inter_eq_self_of_subset_right hsupp, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hL)
  have ht_nn : 0 ≤ ∫ t in 0..T, (1 : ℝ) ^ 2 / 2 * lam (0, t) :=
    intervalIntegral.integral_nonneg hT.le fun t ht ↦ mul_nonneg (by norm_num) (hnonneg t ht)
  linarith

/-- **Two-dimensional integration-by-parts decomposition** of `burgersWeakResidual` for $C^1$ DtP
velocity $\hat{u}$ on $[0, L] \times [0, T]$ and $C^\infty$ variations $\delta\lambda$ vanishing on
$t = T$ and $x = L$. -/
theorem burgersWeakResidual_eq_ibp {L T βu : ℝ} {u0 ul : ℝ → ℝ}
    {uBar lam δlam : ℝ × ℝ → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hu0 : ContinuousOn u0 (Set.Icc 0 L)) (hul : ContinuousOn ul (Set.Icc 0 T))
    (huHat : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (burgersDtP βu uBar lam) p)
    (hδlam : ContDiff ℝ ∞ δlam) (hδT : ∀ x, δlam (x, T) = 0) (hδL : ∀ t, δlam (L, t) = 0) :
    burgersWeakResidual L T βu u0 ul uBar lam δlam =
      rectIntegral 0 L 0 T
        (fun p ↦ (partialT (burgersDtP βu uBar lam) p.1 p.2 +
          partialX (fun q ↦ (burgersDtP βu uBar lam q) ^ 2 / 2) p.1 p.2) * δlam p) +
      (∫ x in 0..L, (burgersDtP βu uBar lam (x, 0) - u0 x) * δlam (x, 0)) +
      (∫ t in 0..T, ((burgersDtP βu uBar lam (0, t)) ^ 2 / 2 - (ul t) ^ 2 / 2) * δlam (0, t)) := by
  let uHat : ℝ × ℝ → ℝ := burgersDtP βu uBar lam
  let fluxHat : ℝ × ℝ → ℝ := fun q ↦ (uHat q) ^ 2 / 2
  have hflux_cd : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 fluxHat p :=
    fun p hp ↦ ((huHat p hp).pow 2).div_const 2
  have hδ_c1 : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 δlam p :=
    fun _ _ ↦ (hδlam.of_le (by simp)).contDiffAt
  obtain ⟨hu_c, _, hu_dt, _, hu_pt⟩ := c1_slice_props_of_contDiffAt huHat
  obtain ⟨hf_c, hf_dx, _, hf_px, _⟩ := c1_slice_props_of_contDiffAt hflux_cd
  obtain ⟨hδ_c, hδ_dx, hδ_dt, hδ_px, hδ_pt⟩ := c1_slice_props_of_contDiffAt hδ_c1
  rw [spaceTimeClosedRect_def] at hu_c hu_dt hu_pt hf_c hf_dx hf_px
  rw [spaceTimeClosedRect_def] at hδ_c hδ_dx hδ_dt hδ_px hδ_pt
  have hibpT := rectIntegral_mul_partialT_eq hL hT hu_c hδ_c
    (fun x hx t ht ↦ hu_dt (x, t) ⟨hx, Ioo_subset_Icc_self ht⟩)
    (fun x hx t ht ↦ hδ_dt (x, t) ⟨hx, Ioo_subset_Icc_self ht⟩) hu_pt hδ_pt
  have hibpX := rectIntegral_mul_partialX_eq hL hT hf_c hδ_c
    (fun x hx t ht ↦ hf_dx (x, t) ⟨Ioo_subset_Icc_self hx, ht⟩)
    (fun x hx t ht ↦ hδ_dx (x, t) ⟨Ioo_subset_Icc_self hx, ht⟩) hf_px hδ_px
  have hsplit : rectIntegral 0 L 0 T
      (fun p ↦ -uHat p * partialT δlam p.1 p.2 - fluxHat p * partialX δlam p.1 p.2) =
      -rectIntegral 0 L 0 T (fun p ↦ uHat p * partialT δlam p.1 p.2) -
        rectIntegral 0 L 0 T (fun p ↦ fluxHat p * partialX δlam p.1 p.2) := by
    have hrew : (fun p : ℝ × ℝ ↦ -uHat p * partialT δlam p.1 p.2 -
        fluxHat p * partialX δlam p.1 p.2) =
        fun p ↦ -(uHat p * partialT δlam p.1 p.2) - fluxHat p * partialX δlam p.1 p.2 :=
      funext fun _ ↦ by ring
    rw [hrew, rectIntegral_sub hL hT (f := fun p ↦ -(uHat p * partialT δlam p.1 p.2))
      (g := fun p ↦ fluxHat p * partialX δlam p.1 p.2) (hu_c.mul hδ_pt).neg (hf_c.mul hδ_px),
      rectIntegral_neg]
  have hbndT_simp : (∫ x in 0..L, (uHat (x, T) * δlam (x, T) - uHat (x, 0) * δlam (x, 0))) =
      -∫ x in 0..L, uHat (x, 0) * δlam (x, 0) := by
    simp only [hδT, mul_zero, zero_sub, intervalIntegral.integral_neg]
  have hbndX_simp : (∫ t in 0..T, (fluxHat (L, t) * δlam (L, t) - fluxHat (0, t) * δlam (0, t))) =
      -∫ t in 0..T, fluxHat (0, t) * δlam (0, t) := by
    simp only [hδL, mul_zero, zero_sub, intervalIntegral.integral_neg]
  have hcomb_bulk : rectIntegral 0 L 0 T
      (fun p ↦ (partialT uHat p.1 p.2 + partialX fluxHat p.1 p.2) * δlam p) =
      rectIntegral 0 L 0 T (fun p ↦ partialT uHat p.1 p.2 * δlam p) +
        rectIntegral 0 L 0 T (fun p ↦ partialX fluxHat p.1 p.2 * δlam p) := by
    have hrew : (fun p : ℝ × ℝ ↦ (partialT uHat p.1 p.2 + partialX fluxHat p.1 p.2) * δlam p) =
        fun p ↦ partialT uHat p.1 p.2 * δlam p + partialX fluxHat p.1 p.2 * δlam p :=
      funext fun _ ↦ add_mul _ _ _
    rw [hrew, rectIntegral_add hL hT (f := fun p ↦ partialT uHat p.1 p.2 * δlam p)
      (g := fun p ↦ partialX fluxHat p.1 p.2 * δlam p) (hu_pt.mul hδ_c) (hf_px.mul hδ_c)]
  have h0T_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have h0L_mem : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL⟩
  have hcomb_x : (∫ x in 0..L, (uHat (x, 0) - u0 x) * δlam (x, 0)) =
      (∫ x in 0..L, uHat (x, 0) * δlam (x, 0)) - ∫ x in 0..L, u0 x * δlam (x, 0) := by
    have hi1 : IntervalIntegrable (fun x ↦ uHat (x, 0) * δlam (x, 0)) volume 0 L := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hL]
      exact (hu_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, h0T_mem⟩).mul
        (hδ_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, h0T_mem⟩)
    have hi2 : IntervalIntegrable (fun x ↦ u0 x * δlam (x, 0)) volume 0 L := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hL]
      exact hu0.mul (hδ_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, h0T_mem⟩)
    rw [show (fun x ↦ (uHat (x, 0) - u0 x) * δlam (x, 0)) =
        fun x ↦ uHat (x, 0) * δlam (x, 0) - u0 x * δlam (x, 0) from funext fun _ ↦ sub_mul _ _ _,
      intervalIntegral.integral_sub hi1 hi2]
  have hcomb_t : (∫ t in 0..T, (fluxHat (0, t) - (ul t) ^ 2 / 2) * δlam (0, t)) =
      (∫ t in 0..T, fluxHat (0, t) * δlam (0, t)) -
        ∫ t in 0..T, (ul t) ^ 2 / 2 * δlam (0, t) := by
    have hi1 : IntervalIntegrable (fun t ↦ fluxHat (0, t) * δlam (0, t)) volume 0 T := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]
      exact (hf_c.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨h0L_mem, ht⟩).mul
        (hδ_c.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨h0L_mem, ht⟩)
    have hi2 : IntervalIntegrable (fun t ↦ (ul t) ^ 2 / 2 * δlam (0, t)) volume 0 T := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]
      exact ((hul.pow 2).div_const 2).mul
        (hδ_c.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨h0L_mem, ht⟩)
    rw [show (fun t ↦ (fluxHat (0, t) - (ul t) ^ 2 / 2) * δlam (0, t)) =
        fun t ↦ fluxHat (0, t) * δlam (0, t) - (ul t) ^ 2 / 2 * δlam (0, t) from
        funext fun _ ↦ sub_mul _ _ _,
      intervalIntegral.integral_sub hi1 hi2]
  have hres_rew : burgersWeakResidual L T βu u0 ul uBar lam δlam =
      rectIntegral 0 L 0 T
        (fun p ↦ -uHat p * partialT δlam p.1 p.2 - fluxHat p * partialX δlam p.1 p.2) -
        (∫ x in 0..L, u0 x * δlam (x, 0)) - (∫ t in 0..T, (ul t) ^ 2 / 2 * δlam (0, t)) := by
    rw [burgersWeakResidual_apply,
      rectIntegral_congr hL hT (g := fun p ↦ -uHat p * partialT δlam p.1 p.2 -
        fluxHat p * partialX δlam p.1 p.2) fun _ _ ↦ by dsimp only [fluxHat]; ring]
  rw [hres_rew, hsplit, hibpT, hibpX, hbndT_simp, hbndX_simp]
  change _ = rectIntegral 0 L 0 T
      (fun p ↦ (partialT uHat p.1 p.2 + partialX fluxHat p.1 p.2) * δlam p) +
    (∫ x in 0..L, (uHat (x, 0) - u0 x) * δlam (x, 0)) +
    (∫ t in 0..T, (fluxHat (0, t) - (ul t) ^ 2 / 2) * δlam (0, t))
  rw [hcomb_bulk, hcomb_x, hcomb_t]
  ring

/-- **Euler–Lagrange primal recovery equivalence**: for $0 < L$, $0 < T$, continuous $u_0$ on
$[0, L]$, continuous $u_l$ on $[0, T]$, and $C^1$ DtP velocity $\hat{u}$ on $[0, L] \times [0, T]$,
`burgersWeakResidual` vanishes for all $C^\infty$ variations $\delta\lambda$ satisfying
$\delta\lambda(x, T) = \delta\lambda(L, t) = 0$ if and only if $\partial_t\hat{u}
+ \partial_x(\hat{u}^2 / 2) = 0$ on $(0, L) \times (0, T)$, $\hat{u}(x, 0) = u_0(x)$ on $(0, L)$,
and $\hat{u}(0, t) = \pm u_l(t)$ on $(0, T)$. -/
theorem burgersWeakResidual_eq_zero_iff_eulerLagrange {L T βu : ℝ} {u0 ul : ℝ → ℝ}
    {uBar lam : ℝ × ℝ → ℝ} (hL : 0 < L) (hT : 0 < T)
    (hu0 : ContinuousOn u0 (Set.Icc 0 L)) (hul : ContinuousOn ul (Set.Icc 0 T))
    (huHat : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (burgersDtP βu uBar lam) p) :
    (∀ δlam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δlam → (∀ x, δlam (x, T) = 0) →
        (∀ t, δlam (L, t) = 0) → burgersWeakResidual L T βu u0 ul uBar lam δlam = 0) ↔
      (∀ p ∈ spaceTimeRect 0 L T,
        partialT (burgersDtP βu uBar lam) p.1 p.2 +
          partialX (fun q ↦ (burgersDtP βu uBar lam q) ^ 2 / 2) p.1 p.2 = 0) ∧
      (∀ x ∈ Set.Ioo 0 L, burgersDtP βu uBar lam (x, 0) = u0 x) ∧
      (∀ t ∈ Set.Ioo 0 T,
        burgersDtP βu uBar lam (0, t) = ul t ∨ burgersDtP βu uBar lam (0, t) = -ul t) := by
  let uHat : ℝ × ℝ → ℝ := burgersDtP βu uBar lam
  let fluxHat : ℝ × ℝ → ℝ := fun q ↦ (uHat q) ^ 2 / 2
  let pdeRes : ℝ × ℝ → ℝ := fun p ↦ partialT uHat p.1 p.2 + partialX fluxHat p.1 p.2
  have hflux_cd : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 fluxHat p :=
    fun p hp ↦ ((huHat p hp).pow 2).div_const 2
  obtain ⟨hu_c, _, _, _, hu_pt⟩ := c1_slice_props_of_contDiffAt huHat
  obtain ⟨hf_c, _, _, hf_px, _⟩ := c1_slice_props_of_contDiffAt hflux_cd
  rw [spaceTimeClosedRect_def] at hu_c hu_pt hf_c hf_px
  have hpde_c : ContinuousOn pdeRes (Set.Icc 0 L ×ˢ Set.Icc 0 T) := hu_pt.add hf_px
  have hbulk_zero_of_pde : (∀ p ∈ spaceTimeRect 0 L T, pdeRes p = 0) →
      ∀ δlam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δlam →
        rectIntegral 0 L 0 T (fun p ↦ pdeRes p * δlam p) = 0 := by
    intro hpde δlam hδ
    rw [rectIntegral_eq_setIntegral_Ioo hL.le hT.le (f := fun p ↦ pdeRes p * δlam p)
      (hpde_c.mul hδ.continuous.continuousOn), ← spaceTimeRect_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ by simp [hpde p hp]
  constructor
  · intro hres
    have hpde : ∀ p ∈ spaceTimeRect 0 L T, pdeRes p = 0 := by
      refine eq_zero_of_rectIntegral_mul_test_eq_zero (hpde_c.mono ?_) fun φ hφ hsupp ↦ ?_
      · rw [spaceTimeRect_def]
        exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
      obtain ⟨hφ0, hφL, hφb, hφT⟩ := eq_zero_on_boundary_of_tsupport_subset_spaceTimeRect hsupp
      have h0 := hres φ hφ hφT hφL
      rw [burgersWeakResidual_eq_ibp hL.le hT.le hu0 hul huHat hφ hφT hφL] at h0
      have hbx : (∫ x in 0..L, (uHat (x, 0) - u0 x) * φ (x, 0)) = 0 := by simp [hφb]
      have hbt : (∫ t in 0..T, ((uHat (0, t)) ^ 2 / 2 - (ul t) ^ 2 / 2) * φ (0, t)) = 0 := by
        simp [hφ0]
      linarith
    have hic : ∀ x ∈ Set.Ioo 0 L, uHat (x, 0) = u0 x := by
      have hdiff_c : ContinuousOn (fun x ↦ uHat (x, 0) - u0 x) (Set.Ioo 0 L) :=
        ((hu_c.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, le_rfl, hT.le⟩).sub hu0).mono Ioo_subset_Icc_self
      refine fun x hx ↦
        sub_eq_zero.mp (eq_zero_of_intervalIntegral_mul_test_eq_zero hdiff_c ?_ x hx)
      intro ψ hψ hsupp
      have hψ_out : ∀ x, x ∉ Set.Ioo 0 L → ψ x = 0 := fun x hx ↦
        Function.notMem_support.mp fun hm ↦ hx (hsupp (subset_tsupport _ hm))
      let δlam : ℝ × ℝ → ℝ := fun p ↦ ψ p.1 * unitCutoff T p.2
      have hδ_cd : ContDiff ℝ ∞ δlam :=
        (hψ.comp contDiff_fst).mul ((contDiff_infty_unitCutoff T).comp contDiff_snd)
      have hδT : ∀ x, δlam (x, T) = 0 := fun x ↦ by simp [δlam, unitCutoff_self hT]
      have hδL : ∀ t, δlam (L, t) = 0 := fun t ↦ by
        simp [δlam, hψ_out L fun h ↦ lt_irrefl L h.2]
      have h0 := hres δlam hδ_cd hδT hδL
      rw [burgersWeakResidual_eq_ibp hL.le hT.le hu0 hul huHat hδ_cd hδT hδL,
        hbulk_zero_of_pde hpde δlam hδ_cd] at h0
      have hbt : (∫ t in 0..T, ((uHat (0, t)) ^ 2 / 2 - (ul t) ^ 2 / 2) * δlam (0, t)) = 0 := by
        simp [δlam, hψ_out 0 fun h ↦ lt_irrefl 0 h.1]
      have hbx : (∫ x in 0..L, (uHat (x, 0) - u0 x) * δlam (x, 0)) =
          ∫ x in 0..L, (uHat (x, 0) - u0 x) * ψ x :=
        intervalIntegral.integral_congr fun x _ ↦ by simp [δlam, unitCutoff_zero hT]
      linarith
    have hbc : ∀ t ∈ Set.Ioo 0 T, uHat (0, t) = ul t ∨ uHat (0, t) = -ul t := by
      have hdiff_c : ContinuousOn (fun t ↦ fluxHat (0, t) - (ul t) ^ 2 / 2) (Set.Ioo 0 T) :=
        ((hf_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨⟨le_rfl, hL.le⟩, ht⟩).sub ((hul.pow 2).div_const 2)).mono Ioo_subset_Icc_self
      have hzero := eq_zero_of_intervalIntegral_mul_test_eq_zero hdiff_c ?_
      · intro t ht
        have hz := hzero t ht
        dsimp only [fluxHat] at hz
        exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
      · intro χ hχ hsupp
        have hχ_out : ∀ t, t ∉ Set.Ioo 0 T → χ t = 0 := fun t ht ↦
          Function.notMem_support.mp fun hm ↦ ht (hsupp (subset_tsupport _ hm))
        let δlam : ℝ × ℝ → ℝ := fun p ↦ unitCutoff L p.1 * χ p.2
        have hδ_cd : ContDiff ℝ ∞ δlam :=
          ((contDiff_infty_unitCutoff L).comp contDiff_fst).mul (hχ.comp contDiff_snd)
        have hδT : ∀ x, δlam (x, T) = 0 := fun x ↦ by
          simp [δlam, hχ_out T fun h ↦ lt_irrefl T h.2]
        have hδL : ∀ t, δlam (L, t) = 0 := fun t ↦ by simp [δlam, unitCutoff_self hL]
        have h0 := hres δlam hδ_cd hδT hδL
        rw [burgersWeakResidual_eq_ibp hL.le hT.le hu0 hul huHat hδ_cd hδT hδL,
          hbulk_zero_of_pde hpde δlam hδ_cd] at h0
        have hbx : (∫ x in 0..L, (uHat (x, 0) - u0 x) * δlam (x, 0)) = 0 := by
          simp [δlam, hχ_out 0 fun h ↦ lt_irrefl 0 h.1]
        have hbt : (∫ t in 0..T, ((uHat (0, t)) ^ 2 / 2 - (ul t) ^ 2 / 2) * δlam (0, t)) =
            ∫ t in 0..T, (fluxHat (0, t) - (ul t) ^ 2 / 2) * χ t :=
          intervalIntegral.integral_congr fun t _ ↦ by simp [δlam, fluxHat, unitCutoff_zero hL]
        linarith
    exact ⟨hpde, hic, hbc⟩
  · rintro ⟨hpde, hic, hbc⟩ δlam hδ hδT hδL
    rw [burgersWeakResidual_eq_ibp hL.le hT.le hu0 hul huHat hδ hδT hδL,
      hbulk_zero_of_pde hpde δlam hδ]
    have hbx : (∫ x in 0..L, (uHat (x, 0) - u0 x) * δlam (x, 0)) = 0 := by
      rw [intervalIntegral.integral_of_le hL.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        dsimp only [uHat]; rw [hic x hx, sub_self, zero_mul]
    have hbt : (∫ t in 0..T, ((uHat (0, t)) ^ 2 / 2 - (ul t) ^ 2 / 2) * δlam (0, t)) = 0 := by
      rw [intervalIntegral.integral_of_le hT.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have hsq : (uHat (0, t)) ^ 2 = (ul t) ^ 2 := sq_eq_sq_iff_eq_or_eq_neg.mpr (hbc t ht)
      simp [hsq]
    linarith

/-- Bridge characterization between weak stationarity of `burgersWeakResidual` and
`TauCeti.PDE.IsClassicalConservationSolution` for `TauCeti.PDE.burgersFlux` under `swapXT`. -/
theorem burgersWeakResidual_eq_zero_iff_isClassicalConservationSolution
    {L T βu : ℝ} {u0 ul : ℝ → ℝ} {uBar lam : ℝ × ℝ → ℝ} (hL : 0 < L) (hT : 0 < T)
    (hu0 : ContinuousOn u0 (Set.Icc 0 L)) (hul : ContinuousOn ul (Set.Icc 0 T))
    (huHat : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (burgersDtP βu uBar lam) p) :
    (∀ δlam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δlam → (∀ x, δlam (x, T) = 0) →
        (∀ t, δlam (L, t) = 0) → burgersWeakResidual L T βu u0 ul uBar lam δlam = 0) ↔
      TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
        (Set.Ioo 0 T) (Set.Ioo 0 L) (swapXT (burgersDtP βu uBar lam)) ∧
      (∀ x ∈ Set.Ioo 0 L, burgersDtP βu uBar lam (x, 0) = u0 x) ∧
      (∀ t ∈ Set.Ioo 0 T, (burgersDtP βu uBar lam (0, t)) ^ 2 = (ul t) ^ 2) := by
  rw [burgersWeakResidual_eq_zero_iff_eulerLagrange hL hT hu0 hul huHat,
    isClassicalConservationSolution_swapXT_iff]
  have hflux_eq : (fun p ↦ TauCeti.PDE.burgersFlux (burgersDtP βu uBar lam p)) =
      fun q ↦ (burgersDtP βu uBar lam q) ^ 2 / 2 :=
    funext fun q ↦ by rw [TauCeti.PDE.burgersFlux_apply]; ring
  obtain ⟨_, hu_dx, hu_dt, _, _⟩ := c1_slice_props_of_contDiffAt huHat
  refine and_congr ?_ (and_congr_right' ⟨fun h t ht ↦ sq_eq_sq_iff_eq_or_eq_neg.mpr (h t ht),
    fun h t ht ↦ sq_eq_sq_iff_eq_or_eq_neg.mp (h t ht)⟩)
  constructor
  · intro hpde x t hxt
    have hmem := spaceTimeRect_subset_spaceTimeClosedRect 0 L T hxt
    refine ⟨hu_dt (x, t) hmem, (TauCeti.PDE.differentiable_burgersFlux _).comp
      x (hu_dx (x, t) hmem), ?_⟩
    rw [hflux_eq]
    exact hpde (x, t) hxt
  · intro hsol p hp
    rw [← hflux_eq]
    exact (hsol p.1 p.2 hp).2.2

end FirstVariationAndEulerLagrange

/-! ### Degenerate ellipticity and loss-of-ellipticity normals -/

section DegenerateEllipticity

/-- Dual 1-jet array $\mathcal{D}(x, t) = (\lambda(x, t), \partial_x\lambda(x, t),
\partial_t\lambda(x, t)) \in \mathbb{R}^3$ equipped with the Euclidean norm. -/
def burgersDualJet (lam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[lam p, partialX lam p.1 p.2, partialT lam p.1 p.2]

theorem burgersDualJet_def (lam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersDualJet lam p = !₂[lam p, partialX lam p.1 p.2, partialT lam p.1 p.2] := (rfl)

@[simp, grind =]
theorem burgersDualJet_zero (lam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : burgersDualJet lam p 0 = lam p := (rfl)

@[simp, grind =]
theorem burgersDualJet_one (lam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersDualJet lam p 1 = partialX lam p.1 p.2 := (rfl)

@[simp, grind =]
theorem burgersDualJet_two (lam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersDualJet lam p 2 = partialT lam p.1 p.2 := (rfl)

/-- Membership of $\mathcal{D}(p)$ in the conservative ball $\|\mathcal{D}(p)\|_2 < \beta_u$
implies $\partial_x\lambda(p) < \beta_u$. -/
theorem partialX_lt_of_burgersDualJet_norm_lt {βu : ℝ} {lam : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : ‖burgersDualJet lam p‖ < βu) : partialX lam p.1 p.2 < βu := by
  have hle : burgersDualJet lam p 1 ≤ ‖burgersDualJet lam p‖ :=
    (le_abs_self _).trans (PiLp.norm_apply_le (burgersDualJet lam p) 1)
  simpa only [burgersDualJet_one] using hle.trans_lt h

/-- The $2 \times 2$ acoustic/ellipticity matrix $A_{ij}$ of the dual Burgers conservation equation
in $(t, x)$ index order, with entries $(1, \hat{u}; \hat{u}, \hat{u}^2)$ divided by
$\beta_u - \partial_x\lambda$. -/
def burgersEllipticMatrix (βu dxLam uHat : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / (βu - dxLam)
    | 0, 1 => uHat / (βu - dxLam)
    | 1, 0 => uHat / (βu - dxLam)
    | 1, 1 => uHat ^ 2 / (βu - dxLam)

theorem burgersEllipticMatrix_def (βu dxLam uHat : ℝ) :
    burgersEllipticMatrix βu dxLam uHat =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 / (βu - dxLam)
        | 0, 1 => uHat / (βu - dxLam)
        | 1, 0 => uHat / (βu - dxLam)
        | 1, 1 => uHat ^ 2 / (βu - dxLam) := (rfl)

@[simp, grind =]
theorem burgersEllipticMatrix_zero_zero (βu dxLam uHat : ℝ) :
    burgersEllipticMatrix βu dxLam uHat 0 0 = 1 / (βu - dxLam) := (rfl)

@[simp, grind =]
theorem burgersEllipticMatrix_zero_one (βu dxLam uHat : ℝ) :
    burgersEllipticMatrix βu dxLam uHat 0 1 = uHat / (βu - dxLam) := (rfl)

@[simp, grind =]
theorem burgersEllipticMatrix_one_zero (βu dxLam uHat : ℝ) :
    burgersEllipticMatrix βu dxLam uHat 1 0 = uHat / (βu - dxLam) := (rfl)

@[simp, grind =]
theorem burgersEllipticMatrix_one_one (βu dxLam uHat : ℝ) :
    burgersEllipticMatrix βu dxLam uHat 1 1 = uHat ^ 2 / (βu - dxLam) := (rfl)

/-- Symmetry ($A^\top = A$) of `burgersEllipticMatrix`. -/
theorem isSymm_burgersEllipticMatrix (βu dxLam uHat : ℝ) :
    (burgersEllipticMatrix βu dxLam uHat).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- **Exact rank-one quadratic form**
$c^\top A c = (c_0 + \hat{u}\,c_1)^2 / (\beta_u - \partial_x\lambda)$. -/
theorem burgersEllipticMatrix_quadForm (βu dxLam uHat : ℝ) (c : Fin 2 → ℝ) :
    dotProduct c (burgersEllipticMatrix βu dxLam uHat *ᵥ c) =
      (c 0 + uHat * c 1) ^ 2 / (βu - dxLam) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
    burgersEllipticMatrix_zero_zero, burgersEllipticMatrix_zero_one,
    burgersEllipticMatrix_one_zero, burgersEllipticMatrix_one_one]
  ring

/-- Quadratic form at $(\partial_x\lambda, \partial_t\lambda) = (0, 0)$ for $\beta_u \neq 0$:
$c^\top A|_{\nabla\lambda = 0} c = (c_0 + \bar{u}\,c_1)^2 / \beta_u$. -/
theorem burgersEllipticMatrix_quadForm_zero_grad {βu : ℝ} (hβ : βu ≠ 0) (uBar : ℝ)
    (c : Fin 2 → ℝ) :
    dotProduct c (burgersEllipticMatrix βu 0 (burgersDtPFormula βu uBar 0 0) *ᵥ c) =
      (c 0 + uBar * c 1) ^ 2 / βu := by
  rw [burgersDtPFormula_zero_grad hβ, burgersEllipticMatrix_quadForm, sub_zero]

/-- Determinant of `burgersEllipticMatrix` vanishes identically. -/
@[simp]
theorem det_burgersEllipticMatrix (βu dxLam uHat : ℝ) :
    (burgersEllipticMatrix βu dxLam uHat).det = 0 := by
  rw [Matrix.det_fin_two, burgersEllipticMatrix_zero_zero, burgersEllipticMatrix_zero_one,
    burgersEllipticMatrix_one_zero, burgersEllipticMatrix_one_one]
  ring

/-- Positive semi-definiteness of `burgersEllipticMatrix` whenever $\partial_x\lambda < \beta_u$. -/
theorem posSemidef_burgersEllipticMatrix_of_lt {βu dxLam : ℝ} (hlt : dxLam < βu) (uHat : ℝ) :
    (burgersEllipticMatrix βu dxLam uHat).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine ⟨isSymm_burgersEllipticMatrix βu dxLam uHat, fun c ↦ ?_⟩
  rw [star_trivial, burgersEllipticMatrix_quadForm]
  exact div_nonneg (sq_nonneg _) (sub_pos.mpr hlt).le

/-- At $\nabla\lambda = 0$ with $\beta_u > 0$, `burgersEllipticMatrix βu 0 uBar` is positive
semi-definite. -/
theorem posSemidef_burgersEllipticMatrix_zero_grad {βu : ℝ} (hβ : 0 < βu) (uBar : ℝ) :
    (burgersEllipticMatrix βu 0 uBar).PosSemidef :=
  posSemidef_burgersEllipticMatrix_of_lt hβ uBar

/-- **Conservative neighborhood degenerate ellipticity**: for $a \in \mathbb{R}^3$ with
$\|a\|_2 < \beta_u$, $|a_1| \le \|a\|_2 < \beta_u$, so `burgersEllipticMatrix βu (a 1) uHat` is
positive semi-definite. -/
theorem posSemidef_burgersEllipticMatrix_of_mem_nhd {βu : ℝ} {a : EuclideanSpace ℝ (Fin 3)}
    (ha : ‖a‖ < βu) (uHat : ℝ) :
    (burgersEllipticMatrix βu (a 1) uHat).PosSemidef :=
  posSemidef_burgersEllipticMatrix_of_lt
    (((le_abs_self (a 1)).trans (PiLp.norm_apply_le a 1)).trans_lt ha) uHat

/-- Specialization of `posSemidef_burgersEllipticMatrix_of_mem_nhd` to `burgersDualJet`. -/
theorem posSemidef_burgersEllipticMatrix_burgersDualJet {βu : ℝ} {uBar lam : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (ha : ‖burgersDualJet lam p‖ < βu) :
    (burgersEllipticMatrix βu (partialX lam p.1 p.2) (burgersDtP βu uBar lam p)).PosSemidef :=
  posSemidef_burgersEllipticMatrix_of_mem_nhd ha (burgersDtP βu uBar lam p)

/-- Sharpness of the ellipticity threshold: for $\beta_u < \partial_x\lambda$,
`burgersEllipticMatrix` is not positive semi-definite. -/
theorem not_posSemidef_burgersEllipticMatrix_of_gt {βu dxLam : ℝ} (hgt : βu < dxLam) (uHat : ℝ) :
    ¬ (burgersEllipticMatrix βu dxLam uHat).PosSemidef := by
  intro hpsd
  have hnn := hpsd.dotProduct_mulVec_nonneg ![1, 0]
  rw [star_trivial, burgersEllipticMatrix_quadForm] at hnn
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
    one_pow] at hnn
  linarith [div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hgt)]

/-- **Loss-of-ellipticity normal characterization**: for $\partial_x\lambda < \beta_u$,
$n^\top A n = 0$ if and only if $n = \kappa(-\hat{u}, 1)$ for some $\kappa \in \mathbb{R}$. -/
theorem burgersEllipticMatrix_quadForm_eq_zero_iff {βu dxLam uHat : ℝ} (hlt : dxLam < βu)
    (n : Fin 2 → ℝ) :
    dotProduct n (burgersEllipticMatrix βu dxLam uHat *ᵥ n) = 0 ↔
      ∃ κ : ℝ, n = ![κ * (-uHat), κ] := by
  have hne : βu - dxLam ≠ 0 := (sub_pos.mpr hlt).ne'
  rw [burgersEllipticMatrix_quadForm, div_eq_zero_iff]
  constructor
  · rintro (hsq | hzero)
    · have hlin : n 0 + uHat * n 1 = 0 := sq_eq_zero_iff.mp hsq
      refine ⟨n 1, funext fun i ↦ ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; linarith
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    · exact False.elim (hne hzero)
  · rintro ⟨κ, rfl⟩
    left
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

end DegenerateEllipticity

/-! ### Non-degenerate space-time rarefaction witness for the dual Burgers scheme -/

section RarefactionWitness

/-- Smooth pre-breaking rarefaction velocity field $u_{\mathrm{rar}}(x, t) = \frac{x + 1}{t + 1}$
solving the inviscid Burgers conservation law on $[0, 1] \times [0, 1 / 2]$. -/
def burgersRarefactionSol (p : ℝ × ℝ) : ℝ := (p.1 + 1) / (p.2 + 1)

theorem burgersRarefactionSol_def :
    burgersRarefactionSol = fun p : ℝ × ℝ ↦ (p.1 + 1) / (p.2 + 1) := (rfl)

@[simp, grind =]
theorem burgersRarefactionSol_apply (p : ℝ × ℝ) : burgersRarefactionSol p = (p.1 + 1) / (p.2 + 1) :=
  (rfl)

/-- Non-zero smooth dual multiplier $\lambda_{\mathrm{rar}}(x, t) = \frac{1}{10}(1 - x)(1 - 2t)$
satisfying homogeneous right and top Dirichlet boundary conditions on $[0, 1] \times [0, 1 / 2]$. -/
def burgersRarefactionDual (p : ℝ × ℝ) : ℝ := (1 / 10 : ℝ) * (1 - p.1) * (1 - 2 * p.2)

theorem burgersRarefactionDual_def :
    burgersRarefactionDual = fun p : ℝ × ℝ ↦ (1 / 10 : ℝ) * (1 - p.1) * (1 - 2 * p.2) := (rfl)

@[simp, grind =]
theorem burgersRarefactionDual_apply (p : ℝ × ℝ) :
    burgersRarefactionDual p = (1 / 10 : ℝ) * (1 - p.1) * (1 - 2 * p.2) := (rfl)

/-- Base state $\bar{u}_{\mathrm{rar}}(x, t)$ calibrated to `burgersRarefactionDual` with
$\beta_u = 2$ so that $\hat{u}$ recovers `burgersRarefactionSol` while $\bar{u} \neq \hat{u}$. -/
def burgersRarefactionBase (p : ℝ × ℝ) : ℝ :=
  ((2 + (1 / 10 : ℝ) * (1 - 2 * p.2)) * burgersRarefactionSol p + (1 / 5 : ℝ) * (1 - p.1)) / 2

theorem burgersRarefactionBase_def :
    burgersRarefactionBase = fun p : ℝ × ℝ ↦
      ((2 + (1 / 10 : ℝ) * (1 - 2 * p.2)) * burgersRarefactionSol p +
        (1 / 5 : ℝ) * (1 - p.1)) / 2 := (rfl)

@[simp, grind =]
theorem burgersRarefactionBase_apply (p : ℝ × ℝ) :
    burgersRarefactionBase p =
      ((2 + (1 / 10 : ℝ) * (1 - 2 * p.2)) * burgersRarefactionSol p +
        (1 / 5 : ℝ) * (1 - p.1)) / 2 := (rfl)

private lemma partialX_burgersRarefactionDual (x t : ℝ) :
    partialX burgersRarefactionDual x t = -(1 / 10 : ℝ) * (1 - 2 * t) := by
  rw [partialX_apply]
  exact (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).const_mul
    (1 / 10 : ℝ)).mul_const (1 - 2 * t)).congr_deriv (by ring)).deriv

private lemma partialT_burgersRarefactionDual (x t : ℝ) :
    partialT burgersRarefactionDual x t = -(1 / 5 : ℝ) * (1 - x) := by
  rw [partialT_apply]
  exact (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul 2)).const_mul
    ((1 / 10 : ℝ) * (1 - x)))).congr_deriv (by ring)).deriv

/-- **Non-degenerate intended-domain witness** on $(0, 1) \times (0, 1 / 2)$ with $\beta_u = 2$,
$u_0(x) = x + 1$, and $u_l(t) = 1 / (t + 1)$, simultaneously inhabiting non-zero dual field
$\lambda$, distinct base state $\bar{u} \neq \hat{u}$, strict conservative ball membership
$\|\mathcal{D}\|_2 < 2$, vanishing first variation of $S_H$, and classical Burgers recovery. -/
theorem burgersRarefaction_dual_solution_witness :
    burgersRarefactionDual (0, 0) = 1 / 10 ∧
      (∀ t, burgersRarefactionDual (1, t) = 0) ∧
      (∀ x, burgersRarefactionDual (x, 1 / 2) = 0) ∧
      burgersRarefactionBase (0, 0) ≠
        burgersDtP 2 burgersRarefactionBase burgersRarefactionDual (0, 0) ∧
      (∀ p ∈ spaceTimeClosedRect 0 1 (1 / 2),
        burgersDtP 2 burgersRarefactionBase burgersRarefactionDual p =
          burgersRarefactionSol p) ∧
      (∀ p ∈ spaceTimeClosedRect 0 1 (1 / 2),
        ‖burgersDualJet burgersRarefactionDual p‖ < 2) ∧
      (∀ δlam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δlam →
        (∀ x, δlam (x, 1 / 2) = 0) → (∀ t, δlam (1, t) = 0) →
        HasDerivAt
          (fun ε ↦ burgersDualAction 1 (1 / 2) 2 (fun x ↦ x + 1) (fun t ↦ 1 / (t + 1))
            burgersRarefactionBase (fun p ↦ burgersRarefactionDual p + ε * δlam p))
          0 0) ∧
      TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
        (Set.Ioo 0 (1 / 2)) (Set.Ioo 0 1)
        (swapXT (burgersDtP 2 burgersRarefactionBase burgersRarefactionDual)) := by
  have hdtp_lt10 : ∀ p : ℝ × ℝ, p.2 < 10 →
      burgersDtP 2 burgersRarefactionBase burgersRarefactionDual p = burgersRarefactionSol p := by
    intro p hp2
    have hne : 2 - partialX burgersRarefactionDual p.1 p.2 ≠ 0 := by
      rw [partialX_burgersRarefactionDual]; linarith
    have hne2 : 2 - -(1 / 10 : ℝ) * (1 - 2 * p.2) ≠ 0 := by linarith
    rw [burgersDtP_apply, burgersDtPFormula_eq_div hne, burgersRarefactionBase_apply,
      partialX_burgersRarefactionDual, partialT_burgersRarefactionDual]
    exact (div_eq_iff hne2).mpr (by ring)
  have hdtp_rect : ∀ p ∈ spaceTimeClosedRect 0 1 (1 / 2),
      burgersDtP 2 burgersRarefactionBase burgersRarefactionDual p = burgersRarefactionSol p :=
    fun p hp ↦ hdtp_lt10 p (by rw [mem_spaceTimeClosedRect] at hp; linarith [hp.2.2])
  have huHat_c1 : ∀ p ∈ spaceTimeClosedRect 0 1 (1 / 2),
      ContDiffAt ℝ 1 (burgersDtP 2 burgersRarefactionBase burgersRarefactionDual) p := by
    intro p hp
    rw [mem_spaceTimeClosedRect] at hp
    have hsol_cd : ContDiffAt ℝ 1 burgersRarefactionSol p := by
      rw [burgersRarefactionSol_def]
      exact (contDiffAt_fst.add contDiffAt_const).div
        (contDiffAt_snd.add contDiffAt_const) (by linarith [hp.2.1])
    have hev : burgersRarefactionSol =ᶠ[𝓝 p]
        burgersDtP 2 burgersRarefactionBase burgersRarefactionDual := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
        (show p.2 < 10 by linarith [hp.2.2])] with q hq
      exact (hdtp_lt10 q hq).symm
    exact hsol_cd.congr_of_eventuallyEq hev.symm
  have hjet_lt : ∀ p ∈ spaceTimeClosedRect 0 1 (1 / 2),
      ‖burgersDualJet burgersRarefactionDual p‖ < 2 := by
    intro p hp
    rw [mem_spaceTimeClosedRect] at hp
    have hsq_lt : ‖burgersDualJet burgersRarefactionDual p‖ ^ 2 < 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_three, Fin.isValue, Real.norm_eq_abs, sq_abs]
      change (burgersDualJet burgersRarefactionDual p 0) ^ 2 +
        (burgersDualJet burgersRarefactionDual p 1) ^ 2 +
        (burgersDualJet burgersRarefactionDual p 2) ^ 2 < 2 ^ 2
      rw [burgersDualJet_zero, burgersDualJet_one, burgersDualJet_two,
        burgersRarefactionDual_apply, partialX_burgersRarefactionDual,
        partialT_burgersRarefactionDual]
      have hx0 : 0 ≤ 1 - p.1 := by linarith [hp.1.2]
      have ht0 : 0 ≤ 1 - 2 * p.2 := by linarith [hp.2.2]
      have hprod : (1 - p.1) * (1 - 2 * p.2) ≤ 1 := by nlinarith [hp.1.1, hp.2.1]
      have hprod0 : 0 ≤ (1 - p.1) * (1 - 2 * p.2) := mul_nonneg hx0 ht0
      nlinarith [hp.1.1, hp.2.1]
    nlinarith [norm_nonneg (burgersDualJet burgersRarefactionDual p)]
  have hsol_burgers : TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
      (Set.Ioo 0 (1 / 2)) (Set.Ioo 0 1)
      (swapXT (burgersDtP 2 burgersRarefactionBase burgersRarefactionDual)) := by
    rw [isClassicalConservationSolution_swapXT_iff]
    intro x t hxt
    rw [mem_spaceTimeRect] at hxt
    have ht1 : t + 1 ≠ 0 := by linarith [hxt.2.1]
    have ht_ev : (fun s ↦ burgersDtP 2 burgersRarefactionBase burgersRarefactionDual (x, s)) =ᶠ[𝓝 t]
        fun s ↦ (x + 1) / (s + 1) := by
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds
        (show t < (10 : ℝ) by linarith [hxt.2.2])] with s hs
      rw [hdtp_lt10 (x, s) hs, burgersRarefactionSol_apply]
    have hx_ev : (fun y ↦ TauCeti.PDE.burgersFlux
        (burgersDtP 2 burgersRarefactionBase burgersRarefactionDual (y, t))) =ᶠ[𝓝 x]
        fun y ↦ (1 / 2 : ℝ) * ((y + 1) / (t + 1)) ^ 2 :=
      Eventually.of_forall fun y ↦ by
        dsimp only
        rw [TauCeti.PDE.burgersFlux_apply, hdtp_lt10 (y, t) (by linarith [hxt.2.2]),
          burgersRarefactionSol_apply]
    have hdt : HasDerivAt (fun s : ℝ ↦ (x + 1) / (s + 1)) (-(x + 1) / (t + 1) ^ 2) t :=
      (((hasDerivAt_const t (x + 1)).div ((hasDerivAt_id' t).add_const 1) ht1)).congr_deriv
        (by ring)
    have hdx : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * ((y + 1) / (t + 1)) ^ 2)
        ((x + 1) / (t + 1) ^ 2) x := by
      have hy : HasDerivAt (fun y : ℝ ↦ (y + 1) / (t + 1)) (1 / (t + 1)) x :=
        ((((hasDerivAt_id' x).add_const 1).div_const (t + 1))).congr_deriv (by ring)
      refine (((hy.pow 2).const_mul (1 / 2 : ℝ))).congr_deriv ?_
      rw [div_eq_mul_one_div (x + 1) ((t + 1) ^ 2), ← one_div_pow,
        div_eq_mul_one_div (x + 1) (t + 1)]
      ring
    have hdt' := hdt.congr_of_eventuallyEq ht_ev
    have hdx' := hdx.congr_of_eventuallyEq hx_ev
    refine ⟨hdt'.differentiableAt, hdx'.differentiableAt, ?_⟩
    rw [partialT_apply, partialX_apply, hdt'.deriv, hdx'.deriv]
    ring
  have hu0_c : ContinuousOn (fun x : ℝ ↦ x + 1) (Set.Icc 0 1) :=
    continuousOn_id.add continuousOn_const
  have hul_c : ContinuousOn (fun t : ℝ ↦ 1 / (t + 1)) (Set.Icc 0 (1 / 2)) :=
    continuousOn_const.div (continuousOn_id.add continuousOn_const) fun t ht ↦ by linarith [ht.1]
  have hres_zero : ∀ δlam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δlam →
      (∀ x, δlam (x, 1 / 2) = 0) → (∀ t, δlam (1, t) = 0) →
      burgersWeakResidual 1 (1 / 2) 2 (fun x ↦ x + 1) (fun t ↦ 1 / (t + 1))
        burgersRarefactionBase burgersRarefactionDual δlam = 0 := by
    rw [burgersWeakResidual_eq_zero_iff_isClassicalConservationSolution
      zero_lt_one (by norm_num) hu0_c hul_c huHat_c1]
    refine ⟨hsol_burgers, fun x hx ↦ ?_, fun t ht ↦ ?_⟩
    · have hm : (x, (0 : ℝ)) ∈ spaceTimeClosedRect 0 1 (1 / 2) :=
        mem_spaceTimeClosedRect.mpr ⟨⟨hx.1.le, hx.2.le⟩, ⟨le_rfl, by norm_num⟩⟩
      rw [hdtp_rect (x, 0) hm, burgersRarefactionSol_apply]
      ring
    · have hm : ((0 : ℝ), t) ∈ spaceTimeClosedRect 0 1 (1 / 2) :=
        mem_spaceTimeClosedRect.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨ht.1.le, ht.2.le⟩⟩
      rw [hdtp_rect (0, t) hm, burgersRarefactionSol_apply]
      ring
  refine ⟨by norm_num [burgersRarefactionDual_apply],
    fun t ↦ by simp [burgersRarefactionDual_apply],
    fun x ↦ by norm_num [burgersRarefactionDual_apply], ?_, hdtp_rect, hjet_lt, ?_, hsol_burgers⟩
  · rw [hdtp_lt10 (0, 0) (by norm_num)]
    norm_num [burgersRarefactionBase_apply, burgersRarefactionSol_apply]
  · intro δlam hδ hδT hδL
    have huBar_c : ContinuousOn burgersRarefactionBase (spaceTimeClosedRect 0 1 (1 / 2)) := by
      rw [spaceTimeClosedRect_def, burgersRarefactionBase_def]
      have hsol_c : ContinuousOn burgersRarefactionSol (Set.Icc 0 1 ×ˢ Set.Icc 0 (1 / 2)) :=
        (continuousOn_fst.add continuousOn_const).div
          (continuousOn_snd.add continuousOn_const) fun p hp ↦ by linarith [hp.2.1]
      exact ((((continuousOn_const.add
        (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_snd))))
        |>.mul hsol_c).add
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst))).div_const 2)
    have hlam_cd : ContDiff ℝ ∞ burgersRarefactionDual := by
      rw [burgersRarefactionDual_def]
      exact (contDiff_const.mul (contDiff_const.sub contDiff_fst)).mul
        (contDiff_const.sub (contDiff_const.mul contDiff_snd))
    have hd := hasDerivAt_burgersDualAction (L := 1) (T := 1 / 2) (βu := 2)
      zero_le_one (by norm_num) hu0_c hul_c huBar_c
      (fun _ _ ↦ (hlam_cd.of_le (by simp)).contDiffAt)
      (fun _ _ ↦ (hδ.of_le (by simp)).contDiffAt)
      (fun p hp ↦ partialX_lt_of_burgersDualJet_norm_lt (hjet_lt p hp))
    rwa [hres_zero δlam hδ hδT hδL] at hd

end RarefactionWitness

end Papers.arxiv_2401_08814
