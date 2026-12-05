module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya and Amit Acharya,
   "Inviscid Burgers as a degenerate elliptic problem", arXiv:2401.08814 (2024-01-16),
   https://arxiv.org/abs/2401.08814v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08814.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Dual Variational Formulation, DtP Mappings, and Action Functionals for Burgers–HJ

This module formalizes the shifted quadratic auxiliary potential, viscous and inviscid pre-dual
Lagrangians, dual-to-primal (DtP) mappings, pointwise square-completion and explicit identities,
and dual action functionals from Sections 3.1, 4.2, and 5.3 of Kouskiya and Acharya, *Inviscid
Burgers as a degenerate elliptic problem* (`arXiv:2401.08814v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). First-variation weak residuals, Euler–Lagrange
recovery, the Burgers differentiation bridge, and the concrete witness reside in
`Papers.arxiv_2401_08814.BurgersHJRecovery`.

## Main declarations

* `burgersHJAuxPot`, `viscousBurgersHJLagrangian`, `burgersHJLagrangian`,
  `hasDerivAt_viscousBurgersHJLagrangian_Y`, `hasDerivAt_viscousBurgersHJLagrangian_u`:
  auxiliary potential $H$, viscous and inviscid pre-dual Lagrangians, and primal partial
  derivatives.
* `burgersHJDtPYFormula`, `viscousBurgersHJDtPUFormula`, `burgersHJDtPUFormula`,
  `burgersHJDtPY`, `viscousBurgersHJDtPU`, `burgersHJDtPU`,
  `viscousBurgersHJLagrangian_eq_dtp_add_sq`, `viscousBurgersHJLagrangian_stationary_iff`,
  `viscousBurgersHJLagrangian_dtp_le`, `hasDerivAt_viscousBurgersHJLagrangian_dtp_param`:
  DtP mappings $\hat{Y}, \hat{u}$, square completion, stationarity equivalence, global pointwise
  minimization, Jacobian derivatives, and envelope differentiation.
* `viscousBurgersHJPreDualAction`, `viscousBurgersHJDualAction`, `burgersHJPreDualAction`,
  `burgersHJDualAction`, `burgersHJK₁`, `burgersHJK₂`, `burgersHJK₂_div_eq`,
  `viscousBurgersHJDualAction_le_viscousBurgersHJPreDualAction`,
  `burgersHJDualAction_le_burgersHJPreDualAction`, `viscousBurgersHJDualAction_eq_explicit`,
  `burgersHJDualAction_eq_explicit`:
  pre-dual and dual action functionals, dual kernels $\mathbb{K}_1$ and $\mathbb{K}_2$
  (with `burgersHJK₂_div_eq`), variational action minimization, and explicit dual representations.

## Source correspondence

- Source paper: `main.tex` (`arXiv:2401.08814v1`).
- `\label{eq:HJ_H_fun}`, `\label{sec:algo2}`
  (lines 650–652): `burgersHJAuxPot`, `burgersHJLagrangian`, `burgersHJDtPYFormula`,
  `burgersHJDtPUFormula`, `burgersHJDtPY`, `burgersHJDtPU`, `burgersHJPreDualAction`,
  `burgersHJDualAction`, `burgersHJK₁`, `burgersHJK₂`, `burgersHJK₂_div_eq`,
  `burgersHJDualAction_le_burgersHJPreDualAction`, `burgersHJDualAction_eq_explicit`.
- `\label{eq:HJ_primal_nu}`,
  `\label{eq:HJ_nu_functional_explicit}` (Section 5.3): `viscousBurgersHJLagrangian`,
  `viscousBurgersHJDtPUFormula`, `viscousBurgersHJDtPU`, `viscousBurgersHJPreDualAction`,
  `viscousBurgersHJDualAction`, `viscousBurgersHJDualAction_le_viscousBurgersHJPreDualAction`,
  `viscousBurgersHJDualAction_eq_explicit`.
- First variation, Euler–Lagrange recovery,
  the differentiation bridge, and the concrete witness live in
  `BurgersHJRecovery`.

## Formalization Notes

None (in `\label{eq:HJ_nu_functional_explicit}`, `main.tex` writes $S_H[\lambda, \mu]$ in prose
and omits the $-\left.\int_0^T f_i(t)\lambda(x,t)\,dt\right|_{x=0}^{x=L}$ term from
`\label{eq:HJ_functional_nu}`; `viscousBurgersHJDualAction_eq_explicit` retains those boundary
terms, which vanish when $f_{\mathrm{Left}} = f_{\mathrm{Right}} = 0$).
-/

public section
noncomputable section
namespace Papers.arxiv_2401_08814
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

/-! ### Auxiliary potential, pre-dual Lagrangians, DtP mappings, and Jacobians -/

section ShiftedHJLagrangianAndDtP

/-- Shifted quadratic auxiliary potential $H(Y, u, \bar{Y}, \bar{u})$. -/
def burgersHJAuxPot (βY βu Y u YBar uBar : ℝ) : ℝ :=
  (βY / 2) * (Y - YBar) ^ 2 + (βu / 2) * (u - uBar) ^ 2
theorem burgersHJAuxPot_def : burgersHJAuxPot =
    fun βY βu Y u YBar uBar ↦ (βY / 2) * (Y - YBar) ^ 2 + (βu / 2) * (u - uBar) ^ 2 := (rfl)
@[simp, grind =] theorem burgersHJAuxPot_apply (βY βu Y u YBar uBar : ℝ) :
    burgersHJAuxPot βY βu Y u YBar uBar =
      (βY / 2) * (Y - YBar) ^ 2 + (βu / 2) * (u - uBar) ^ 2 := (rfl)

/-- Nonnegativity of `burgersHJAuxPot` whenever $\beta_Y \ge 0$ and $\beta_u \ge 0$. -/
theorem burgersHJAuxPot_nonneg {βY βu : ℝ} (hβY : 0 ≤ βY) (hβu : 0 ≤ βu) (Y u YBar uBar : ℝ) :
    0 ≤ burgersHJAuxPot βY βu Y u YBar uBar :=
  add_nonneg (mul_nonneg (div_nonneg hβY zero_le_two) (sq_nonneg _))
    (mul_nonneg (div_nonneg hβu zero_le_two) (sq_nonneg _))

/-- Derivative of `burgersHJAuxPot` with respect to $Y$. -/
theorem hasDerivAt_burgersHJAuxPot_Y (βY βu Y u YBar uBar : ℝ) :
    HasDerivAt (fun Z ↦ burgersHJAuxPot βY βu Z u YBar uBar) (βY * (Y - YBar)) Y :=
  ((((hasDerivAt_id' Y).sub_const YBar).pow 2).const_mul (βY / 2)
    |>.congr_deriv (by ring)).add_const _

/-- Derivative of `burgersHJAuxPot` with respect to $u$. -/
theorem hasDerivAt_burgersHJAuxPot_u (βY βu Y u YBar uBar : ℝ) :
    HasDerivAt (fun v ↦ burgersHJAuxPot βY βu Y v YBar uBar) (βu * (u - uBar)) u :=
  ((((hasDerivAt_id' u).sub_const uBar).pow 2).const_mul (βu / 2)
    |>.congr_deriv (by ring)).const_add _

/-- Viscous Burgers–HJ pre-dual Lagrangian density $\mathcal{L}(Y, u, \mathcal{D})$. -/
def viscousBurgersHJLagrangian (ν βY βu Y u YBar uBar lam gam dtLam dxLam dxGam : ℝ) : ℝ :=
  -Y * dtLam + (u ^ 2 * lam) / 2 - Y * dxGam + ν * u * dxLam - u * gam +
    burgersHJAuxPot βY βu Y u YBar uBar
@[simp, grind =] theorem viscousBurgersHJLagrangian_apply
    (ν βY βu Y u YBar uBar lam gam dtLam dxLam dxGam : ℝ) :
    viscousBurgersHJLagrangian ν βY βu Y u YBar uBar lam gam dtLam dxLam dxGam =
      -Y * dtLam + (u ^ 2 * lam) / 2 - Y * dxGam + ν * u * dxLam - u * gam +
        burgersHJAuxPot βY βu Y u YBar uBar := (rfl)

/-- Inviscid Burgers–HJ pre-dual Lagrangian density ($\nu = 0$ specialization). -/
def burgersHJLagrangian (βY βu Y u YBar uBar lam gam dtLam dxGam : ℝ) : ℝ :=
  -Y * dtLam + (u ^ 2 * lam) / 2 - Y * dxGam - u * gam + burgersHJAuxPot βY βu Y u YBar uBar
theorem burgersHJLagrangian_def : burgersHJLagrangian =
    fun βY βu Y u YBar uBar lam gam dtLam dxGam ↦ -Y * dtLam + (u ^ 2 * lam) / 2 - Y * dxGam -
      u * gam + burgersHJAuxPot βY βu Y u YBar uBar := (rfl)
@[simp, grind =] theorem burgersHJLagrangian_apply (βY βu Y u YBar uBar lam gam dtLam dxGam : ℝ) :
    burgersHJLagrangian βY βu Y u YBar uBar lam gam dtLam dxGam =
      -Y * dtLam + (u ^ 2 * lam) / 2 - Y * dxGam - u * gam +
        burgersHJAuxPot βY βu Y u YBar uBar := (rfl)

/-- Specialization of `viscousBurgersHJLagrangian` at $\nu = 0$ equals `burgersHJLagrangian`. -/
theorem viscousBurgersHJLagrangian_zero_nu
    (βY βu Y u YBar uBar lam gam dtLam dxLam dxGam : ℝ) :
    viscousBurgersHJLagrangian 0 βY βu Y u YBar uBar lam gam dtLam dxLam dxGam =
      burgersHJLagrangian βY βu Y u YBar uBar lam gam dtLam dxGam := by
  simp [viscousBurgersHJLagrangian_apply, burgersHJLagrangian_apply]

/-- Partial derivative $\frac{\partial\mathcal{L}}{\partial Y}$. -/
theorem hasDerivAt_viscousBurgersHJLagrangian_Y
    (ν βY βu Y u YBar uBar lam gam dtLam dxLam dxGam : ℝ) :
    HasDerivAt
      (fun Z ↦ viscousBurgersHJLagrangian ν βY βu Z u YBar uBar lam gam dtLam dxLam dxGam)
      (-dtLam - dxGam + βY * (Y - YBar)) Y :=
  ((((((hasDerivAt_id' Y).neg.mul_const dtLam |>.add_const ((u ^ 2 * lam) / 2)).sub
    ((hasDerivAt_id' Y).mul_const dxGam)).add_const (ν * u * dxLam - u * gam)).add
    (hasDerivAt_burgersHJAuxPot_Y βY βu Y u YBar uBar)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by
      simp only [viscousBurgersHJLagrangian_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring)).congr_deriv (by ring)

/-- Partial derivative $\frac{\partial\mathcal{L}}{\partial u}$. -/
theorem hasDerivAt_viscousBurgersHJLagrangian_u
    (ν βY βu Y u YBar uBar lam gam dtLam dxLam dxGam : ℝ) :
    HasDerivAt
      (fun v ↦ viscousBurgersHJLagrangian ν βY βu Y v YBar uBar lam gam dtLam dxLam dxGam)
      (u * lam + ν * dxLam - gam + βu * (u - uBar)) u := by
  have h1 : HasDerivAt (fun v : ℝ ↦ -Y * dtLam + v ^ 2 * lam / 2 - Y * dxGam + ν * v * dxLam -
      v * gam + burgersHJAuxPot βY βu Y v YBar uBar)
      (↑2 * u ^ (2 - 1) * 1 * lam / 2 + ν * 1 * dxLam - 1 * gam + βu * (u - uBar)) u :=
    ((((((((hasDerivAt_id' u).pow 2).mul_const lam).div_const 2).const_add
      (-Y * dtLam)).sub_const (Y * dxGam)).add
      (((hasDerivAt_id' u).const_mul ν).mul_const dxLam)).sub
      ((hasDerivAt_id' u).mul_const gam)).add (hasDerivAt_burgersHJAuxPot_u βY βu Y u YBar uBar)
  exact h1.congr_deriv (by ring)

/-- Partial derivative of `burgersHJLagrangian` with respect to $Y$. -/
theorem hasDerivAt_burgersHJLagrangian_Y (βY βu Y u YBar uBar lam gam dtLam dxGam : ℝ) :
    HasDerivAt (fun Z ↦ burgersHJLagrangian βY βu Z u YBar uBar lam gam dtLam dxGam)
      (-dtLam - dxGam + βY * (Y - YBar)) Y := by
  simpa only [← viscousBurgersHJLagrangian_zero_nu (dxLam := 0)] using
    hasDerivAt_viscousBurgersHJLagrangian_Y 0 βY βu Y u YBar uBar lam gam dtLam 0 dxGam

/-- Partial derivative of `burgersHJLagrangian` with respect to $u$. -/
theorem hasDerivAt_burgersHJLagrangian_u (βY βu Y u YBar uBar lam gam dtLam dxGam : ℝ) :
    HasDerivAt (fun v ↦ burgersHJLagrangian βY βu Y v YBar uBar lam gam dtLam dxGam)
      (u * lam - gam + βu * (u - uBar)) u := by
  simpa only [← viscousBurgersHJLagrangian_zero_nu (dxLam := 0), zero_mul, add_zero] using
    hasDerivAt_viscousBurgersHJLagrangian_u 0 βY βu Y u YBar uBar lam gam dtLam 0 dxGam

/-- Algebraic DtP mapping formula for $Y$: $\bar{Y} + (\partial_t\lambda + \partial_x\gamma) /
\beta_Y$. -/
def burgersHJDtPYFormula (βY YBar dtLam dxGam : ℝ) : ℝ := YBar + (dtLam + dxGam) / βY
@[simp, grind =] theorem burgersHJDtPYFormula_apply (βY YBar dtLam dxGam : ℝ) :
    burgersHJDtPYFormula βY YBar dtLam dxGam = YBar + (dtLam + dxGam) / βY := (rfl)

/-- Single-fraction form of `burgersHJDtPYFormula` whenever $\beta_Y \neq 0$. -/
theorem burgersHJDtPYFormula_eq_div {βY : ℝ} (hβY : βY ≠ 0) (YBar dtLam dxGam : ℝ) :
    burgersHJDtPYFormula βY YBar dtLam dxGam = (βY * YBar + dtLam + dxGam) / βY := by
  rw [burgersHJDtPYFormula_apply]; field_simp [hβY]; ring

/-- Algebraic viscous DtP mapping formula for $u$. -/
def viscousBurgersHJDtPUFormula (ν βu uBar lam gam dxLam : ℝ) : ℝ :=
  uBar + (gam - lam * uBar - ν * dxLam) / (βu + lam)
@[simp, grind =] theorem viscousBurgersHJDtPUFormula_apply (ν βu uBar lam gam dxLam : ℝ) :
    viscousBurgersHJDtPUFormula ν βu uBar lam gam dxLam =
      uBar + (gam - lam * uBar - ν * dxLam) / (βu + lam) := (rfl)

/-- Single-fraction form $(\beta_u \bar{u} + \gamma - \nu\,\partial_x\lambda) /
(\beta_u + \lambda)$ whenever $\beta_u + \lambda \neq 0$. -/
theorem viscousBurgersHJDtPUFormula_eq_div {ν βu uBar lam gam dxLam : ℝ} (hne : βu + lam ≠ 0) :
    viscousBurgersHJDtPUFormula ν βu uBar lam gam dxLam =
      (βu * uBar + gam - ν * dxLam) / (βu + lam) := by
  rw [viscousBurgersHJDtPUFormula_apply]; field_simp [hne]; ring

/-- Algebraic inviscid DtP mapping formula for $u$. -/
def burgersHJDtPUFormula (βu uBar lam gam : ℝ) : ℝ := uBar + (gam - lam * uBar) / (βu + lam)
@[simp, grind =] theorem burgersHJDtPUFormula_apply (βu uBar lam gam : ℝ) :
    burgersHJDtPUFormula βu uBar lam gam = uBar + (gam - lam * uBar) / (βu + lam) := (rfl)

/-- Specialization of `viscousBurgersHJDtPUFormula` at $\nu = 0$ equals `burgersHJDtPUFormula`. -/
theorem viscousBurgersHJDtPUFormula_zero_nu (βu uBar lam gam dxLam : ℝ) :
    viscousBurgersHJDtPUFormula 0 βu uBar lam gam dxLam =
      burgersHJDtPUFormula βu uBar lam gam := by
  simp [viscousBurgersHJDtPUFormula_apply, burgersHJDtPUFormula_apply]

/-- Single-fraction form $(\beta_u \bar{u} + \gamma) / (\beta_u + \lambda)$ of
`burgersHJDtPUFormula` whenever $\beta_u + \lambda \neq 0$. -/
theorem burgersHJDtPUFormula_eq_div {βu uBar lam gam : ℝ} (hne : βu + lam ≠ 0) :
    burgersHJDtPUFormula βu uBar lam gam = (βu * uBar + gam) / (βu + lam) := by
  simpa using viscousBurgersHJDtPUFormula_eq_div (ν := 0) (dxLam := 0) hne

/-- Space-time DtP field $\hat{Y}(x, t)$. -/
def burgersHJDtPY (βY : ℝ) (YBar lam gam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  burgersHJDtPYFormula βY (YBar p) (partialT lam p.1 p.2) (partialX gam p.1 p.2)
@[simp, grind =] theorem burgersHJDtPY_apply (βY : ℝ) (YBar lam gam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersHJDtPY βY YBar lam gam p =
      burgersHJDtPYFormula βY (YBar p) (partialT lam p.1 p.2) (partialX gam p.1 p.2) := (rfl)

/-- Viscous space-time DtP velocity field $\hat{u}(x, t)$. -/
def viscousBurgersHJDtPU (ν βu : ℝ) (uBar lam gam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  viscousBurgersHJDtPUFormula ν βu (uBar p) (lam p) (gam p) (partialX lam p.1 p.2)
@[simp, grind =] theorem viscousBurgersHJDtPU_apply (ν βu : ℝ) (uBar lam gam : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : viscousBurgersHJDtPU ν βu uBar lam gam p =
      viscousBurgersHJDtPUFormula ν βu (uBar p) (lam p) (gam p) (partialX lam p.1 p.2) := (rfl)

/-- Inviscid space-time DtP velocity field $\hat{u}(x, t)$. -/
def burgersHJDtPU (βu : ℝ) (uBar lam gam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  burgersHJDtPUFormula βu (uBar p) (lam p) (gam p)
@[simp, grind =] theorem burgersHJDtPU_apply (βu : ℝ) (uBar lam gam : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersHJDtPU βu uBar lam gam p = burgersHJDtPUFormula βu (uBar p) (lam p) (gam p) := (rfl)

/-- Specialization of `viscousBurgersHJDtPU` at $\nu = 0$ equals `burgersHJDtPU`. -/
@[simp] theorem viscousBurgersHJDtPU_zero_nu (βu : ℝ) (uBar lam gam : ℝ × ℝ → ℝ) :
    viscousBurgersHJDtPU 0 βu uBar lam gam = burgersHJDtPU βu uBar lam gam := by
  ext p; simp [viscousBurgersHJDtPU_apply, burgersHJDtPU_apply]

/-- **Exact square-completion identity** for `viscousBurgersHJLagrangian`. -/
theorem viscousBurgersHJLagrangian_eq_dtp_add_sq
    {ν βY βu Y u YBar uBar lam gam dtLam dxLam dxGam : ℝ} (hβY : βY ≠ 0) (hden : βu + lam ≠ 0) :
    let YHat := burgersHJDtPYFormula βY YBar dtLam dxGam
    let uHat := viscousBurgersHJDtPUFormula ν βu uBar lam gam dxLam
    viscousBurgersHJLagrangian ν βY βu Y u YBar uBar lam gam dtLam dxLam dxGam =
      viscousBurgersHJLagrangian ν βY βu YHat uHat YBar uBar lam gam dtLam dxLam dxGam +
        (βY / 2) * (Y - YHat) ^ 2 + ((βu + lam) / 2) * (u - uHat) ^ 2 := by
  simp only [viscousBurgersHJLagrangian_apply, burgersHJAuxPot_apply,
    burgersHJDtPYFormula_eq_div hβY, viscousBurgersHJDtPUFormula_eq_div hden]
  field_simp [hβY, hden]; ring

/-- **Exact square-completion identity** for `burgersHJLagrangian`. -/
theorem burgersHJLagrangian_eq_dtp_add_sq
    {βY βu Y u YBar uBar lam gam dtLam dxGam : ℝ} (hβY : βY ≠ 0) (hden : βu + lam ≠ 0) :
    let YHat := burgersHJDtPYFormula βY YBar dtLam dxGam
    let uHat := burgersHJDtPUFormula βu uBar lam gam
    burgersHJLagrangian βY βu Y u YBar uBar lam gam dtLam dxGam =
      burgersHJLagrangian βY βu YHat uHat YBar uBar lam gam dtLam dxGam +
        (βY / 2) * (Y - YHat) ^ 2 + ((βu + lam) / 2) * (u - uHat) ^ 2 := by
  simpa only [← viscousBurgersHJLagrangian_zero_nu (dxLam := 0),
    ← viscousBurgersHJDtPUFormula_zero_nu (dxLam := 0)] using
    viscousBurgersHJLagrangian_eq_dtp_add_sq (ν := 0) (dxLam := 0) hβY hden

/-- **DtP stationarity equivalence** for `viscousBurgersHJLagrangian`. -/
theorem viscousBurgersHJLagrangian_stationary_iff
    {ν βY βu Y u YBar uBar lam gam dtLam dxLam dxGam : ℝ} (hβY : βY ≠ 0) (hden : βu + lam ≠ 0) :
    (deriv (fun Z ↦
        viscousBurgersHJLagrangian ν βY βu Z u YBar uBar lam gam dtLam dxLam dxGam) Y = 0 ∧
      deriv (fun v ↦
        viscousBurgersHJLagrangian ν βY βu Y v YBar uBar lam gam dtLam dxLam dxGam) u = 0) ↔
      Y = burgersHJDtPYFormula βY YBar dtLam dxGam ∧
      u = viscousBurgersHJDtPUFormula ν βu uBar lam gam dxLam := by
  rw [(hasDerivAt_viscousBurgersHJLagrangian_Y ν βY βu Y u YBar uBar lam gam dtLam dxLam
      dxGam).deriv,
    (hasDerivAt_viscousBurgersHJLagrangian_u ν βY βu Y u YBar uBar lam gam dtLam dxLam dxGam).deriv,
    burgersHJDtPYFormula_eq_div hβY, viscousBurgersHJDtPUFormula_eq_div hden]
  refine ⟨fun ⟨hY, hu⟩ ↦
    ⟨(eq_div_iff hβY).mpr (by linarith), (eq_div_iff hden).mpr (by linarith)⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  have hY_mul := div_mul_cancel₀ (βY * YBar + dtLam + dxGam) hβY
  have hu_mul := div_mul_cancel₀ (βu * uBar + gam - ν * dxLam) hden
  constructor <;> linarith

/-- **DtP stationarity equivalence** for `burgersHJLagrangian`. -/
theorem burgersHJLagrangian_stationary_iff
    {βY βu Y u YBar uBar lam gam dtLam dxGam : ℝ} (hβY : βY ≠ 0) (hden : βu + lam ≠ 0) :
    (deriv (fun Z ↦ burgersHJLagrangian βY βu Z u YBar uBar lam gam dtLam dxGam) Y = 0 ∧
      deriv (fun v ↦ burgersHJLagrangian βY βu Y v YBar uBar lam gam dtLam dxGam) u = 0) ↔
      Y = burgersHJDtPYFormula βY YBar dtLam dxGam ∧
      u = burgersHJDtPUFormula βu uBar lam gam := by
  simpa only [← viscousBurgersHJLagrangian_zero_nu (dxLam := 0),
    ← viscousBurgersHJDtPUFormula_zero_nu (dxLam := 0)] using
    viscousBurgersHJLagrangian_stationary_iff (ν := 0) (dxLam := 0) hβY hden

/-- **Global pointwise minimization** in the convex regime $\beta_Y > 0$,
$\beta_u + \lambda > 0$. -/
theorem viscousBurgersHJLagrangian_dtp_le
    {ν βY βu Y u YBar uBar lam gam dtLam dxLam dxGam : ℝ} (hβY : 0 < βY) (hden : 0 < βu + lam) :
    let YHat := burgersHJDtPYFormula βY YBar dtLam dxGam
    let uHat := viscousBurgersHJDtPUFormula ν βu uBar lam gam dxLam
    viscousBurgersHJLagrangian ν βY βu YHat uHat YBar uBar lam gam dtLam dxLam dxGam ≤
      viscousBurgersHJLagrangian ν βY βu Y u YBar uBar lam gam dtLam dxLam dxGam := by
  intro YHat uHat
  rw [viscousBurgersHJLagrangian_eq_dtp_add_sq (Y := Y) (u := u) hβY.ne' hden.ne']
  have h1 := mul_nonneg (div_nonneg hβY.le zero_le_two) (sq_nonneg (Y - YHat))
  have h2 := mul_nonneg (div_nonneg hden.le zero_le_two) (sq_nonneg (u - uHat))
  dsimp only [YHat, uHat] at h1 h2 ⊢; linarith

/-- **Global pointwise minimization** for `burgersHJLagrangian`. -/
theorem burgersHJLagrangian_dtp_le
    {βY βu Y u YBar uBar lam gam dtLam dxGam : ℝ} (hβY : 0 < βY) (hden : 0 < βu + lam) :
    let YHat := burgersHJDtPYFormula βY YBar dtLam dxGam
    let uHat := burgersHJDtPUFormula βu uBar lam gam
    burgersHJLagrangian βY βu YHat uHat YBar uBar lam gam dtLam dxGam ≤
      burgersHJLagrangian βY βu Y u YBar uBar lam gam dtLam dxGam := by
  simpa only [← viscousBurgersHJLagrangian_zero_nu (dxLam := 0),
    ← viscousBurgersHJDtPUFormula_zero_nu (dxLam := 0)] using
    viscousBurgersHJLagrangian_dtp_le (ν := 0) (dxLam := 0) hβY hden

/-- Jacobian derivative $\frac{\partial\hat{Y}}{\partial(\partial_t\lambda)} = 1 / \beta_Y$. -/
theorem hasDerivAt_burgersHJDtPYFormula_dtLam {βY : ℝ} (_hβY : βY ≠ 0) (YBar dtLam dxGam : ℝ) :
    HasDerivAt (fun s ↦ burgersHJDtPYFormula βY YBar s dxGam) (1 / βY) dtLam :=
  (((hasDerivAt_id' dtLam).add_const dxGam).div_const βY).const_add YBar

/-- Jacobian derivative $\frac{\partial\hat{Y}}{\partial(\partial_x\gamma)} = 1 / \beta_Y$. -/
theorem hasDerivAt_burgersHJDtPYFormula_dxGam {βY : ℝ} (_hβY : βY ≠ 0) (YBar dtLam dxGam : ℝ) :
    HasDerivAt (fun s ↦ burgersHJDtPYFormula βY YBar dtLam s) (1 / βY) dxGam :=
  (((hasDerivAt_id' dxGam).const_add dtLam).div_const βY).const_add YBar

/-- Jacobian derivative $\frac{\partial\hat{u}}{\partial\lambda} = -\hat{u} / (\beta_u + \lambda)$.
-/
theorem hasDerivAt_viscousBurgersHJDtPUFormula_lam
    {ν βu uBar lam gam dxLam : ℝ} (hne : βu + lam ≠ 0) :
    HasDerivAt (fun l ↦ viscousBurgersHJDtPUFormula ν βu uBar l gam dxLam)
      (-viscousBurgersHJDtPUFormula ν βu uBar lam gam dxLam / (βu + lam)) lam := by
  have hnum := (((hasDerivAt_id' lam).mul_const uBar).const_sub gam).sub_const (ν * dxLam)
  refine ((hnum.div ((hasDerivAt_id' lam).const_add βu) hne).const_add uBar).congr_deriv ?_
  rw [viscousBurgersHJDtPUFormula_eq_div hne]; field_simp [hne]; ring

/-- Jacobian derivative $\frac{\partial\hat{u}}{\partial\gamma} = 1 / (\beta_u + \lambda)$. -/
theorem hasDerivAt_viscousBurgersHJDtPUFormula_gam
    {ν βu uBar lam gam dxLam : ℝ} (_hne : βu + lam ≠ 0) :
    HasDerivAt (fun g ↦ viscousBurgersHJDtPUFormula ν βu uBar lam g dxLam) (1 / (βu + lam)) gam :=
  ((((hasDerivAt_id' gam).sub_const (lam * uBar)).sub_const (ν * dxLam)).div_const
    (βu + lam)).const_add uBar

/-- Jacobian derivative $\frac{\partial\hat{u}}{\partial(\partial_x\lambda)} = -\nu /
(\beta_u + \lambda)$. -/
theorem hasDerivAt_viscousBurgersHJDtPUFormula_dxLam
    {ν βu uBar lam gam dxLam : ℝ} (_hne : βu + lam ≠ 0) :
    HasDerivAt (fun s ↦ viscousBurgersHJDtPUFormula ν βu uBar lam gam s)
      (-ν / (βu + lam)) dxLam :=
  (((((hasDerivAt_const dxLam (gam - lam * uBar)).sub
    ((hasDerivAt_id' dxLam).const_mul ν))).div_const (βu + lam)).congr_deriv
    (by ring)).const_add uBar

/-- Inviscid Jacobian derivative $\frac{\partial\hat{u}}{\partial\lambda} = -\hat{u} /
(\beta_u + \lambda)$. -/
theorem hasDerivAt_burgersHJDtPUFormula_lam {βu uBar lam gam : ℝ} (hne : βu + lam ≠ 0) :
    HasDerivAt (fun l ↦ burgersHJDtPUFormula βu uBar l gam)
      (-burgersHJDtPUFormula βu uBar lam gam / (βu + lam)) lam := by
  simpa only [← viscousBurgersHJDtPUFormula_zero_nu (dxLam := 0)] using
    hasDerivAt_viscousBurgersHJDtPUFormula_lam (ν := 0) (dxLam := 0) hne

/-- Inviscid Jacobian derivative $\frac{\partial\hat{u}}{\partial\gamma} = 1 /
(\beta_u + \lambda)$. -/
theorem hasDerivAt_burgersHJDtPUFormula_gam {βu uBar lam gam : ℝ} (hne : βu + lam ≠ 0) :
    HasDerivAt (fun g ↦ burgersHJDtPUFormula βu uBar lam g) (1 / (βu + lam)) gam := by
  simpa only [← viscousBurgersHJDtPUFormula_zero_nu (dxLam := 0)] using
    hasDerivAt_viscousBurgersHJDtPUFormula_gam (ν := 0) (dxLam := 0) hne

/-- Pointwise envelope differentiation of `viscousBurgersHJLagrangian` along an affine
perturbation $(\lambda + r\,\delta\lambda, \gamma + r\,\delta\gamma)$. -/
theorem hasDerivAt_viscousBurgersHJLagrangian_dtp_param
    {ν βY βu YBar uBar lam gam dtLam dxLam dxGam dlam dgam ddtLam ddxLam ddxGam ε : ℝ}
    (hβY : βY ≠ 0) (hne : βu + (lam + ε * dlam) ≠ 0) :
    let lamR : ℝ → ℝ := fun r ↦ lam + r * dlam; let gamR : ℝ → ℝ := fun r ↦ gam + r * dgam
    let dtLamR : ℝ → ℝ := fun r ↦ dtLam + r * ddtLam
    let dxLamR : ℝ → ℝ := fun r ↦ dxLam + r * ddxLam
    let dxGamR : ℝ → ℝ := fun r ↦ dxGam + r * ddxGam
    let YEps : ℝ → ℝ := fun r ↦ burgersHJDtPYFormula βY YBar (dtLamR r) (dxGamR r)
    let uEps : ℝ → ℝ := fun r ↦ viscousBurgersHJDtPUFormula ν βu uBar (lamR r) (gamR r) (dxLamR r)
    HasDerivAt (fun r ↦ viscousBurgersHJLagrangian ν βY βu (YEps r) (uEps r) YBar uBar
        (lamR r) (gamR r) (dtLamR r) (dxLamR r) (dxGamR r))
      (-YEps ε * ddtLam + (uEps ε) ^ 2 * dlam / 2 - YEps ε * ddxGam +
        ν * uEps ε * ddxLam - uEps ε * dgam) ε := by
  intro lamR gamR dtLamR dxLamR dxGamR YEps uEps
  have aff : ∀ a b : ℝ, HasDerivAt (fun r ↦ a + r * b) b ε := fun a b ↦ by
    simpa using ((hasDerivAt_id' ε).mul_const b).const_add a
  have hlam := aff lam dlam; have hgam := aff gam dgam
  have hdtL := aff dtLam ddtLam; have hdxL := aff dxLam ddxLam; have hdxG := aff dxGam ddxGam
  have hY : HasDerivAt YEps ((ddtLam + ddxGam) / βY) ε :=
    ((hdtL.add hdxG).div_const βY).const_add YBar
  have hu : HasDerivAt uEps (deriv uEps ε) ε :=
    ((differentiableAt_const uBar).add
      ((((hgam.differentiableAt.sub (hlam.differentiableAt.mul_const uBar)).sub
        (hdxL.differentiableAt.const_mul ν))).div
        ((differentiableAt_const βu).add hlam.differentiableAt) hne)).hasDerivAt
  have hstatY : -(dtLamR ε) - dxGamR ε + βY * (YEps ε - YBar) = 0 := by
    dsimp only [YEps]; rw [burgersHJDtPYFormula_apply]; field_simp [hβY]; ring
  have hstatU : uEps ε * lamR ε + ν * dxLamR ε - gamR ε + βu * (uEps ε - uBar) = 0 := by
    have hne' : βu + lamR ε ≠ 0 := hne
    dsimp only [uEps]; rw [viscousBurgersHJDtPUFormula_apply]; field_simp [hne']; ring
  have ht6 : HasDerivAt (fun r ↦ burgersHJAuxPot βY βu (YEps r) (uEps r) YBar uBar)
      (βY * (YEps ε - YBar) * ((ddtLam + ddxGam) / βY) + βu * (uEps ε - uBar) * deriv uEps ε) ε :=
    (((((hY.sub_const YBar).pow 2).const_mul (βY / 2)).add
      (((hu.sub_const uBar).pow 2).const_mul (βu / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hupow : HasDerivAt (fun r ↦ (uEps r) ^ 2) (2 * uEps ε * deriv uEps ε) ε :=
    ((hu.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  refine (((((hY.neg.mul hdtL).add ((hupow.mul hlam).div_const 2)).sub (hY.mul hdxG)).add
    ((hu.const_mul ν).mul hdxL)).sub (hu.mul hgam)).add ht6 |>.congr_deriv ?_
  simp only [Pi.neg_apply]
  linear_combination ((ddtLam + ddxGam) / βY) * hstatY + deriv uEps ε * hstatU

end ShiftedHJLagrangianAndDtP

/-! ### Pre-dual and explicit dual action functionals -/

section DualHJActionFunctionals

/-- Viscous Burgers–HJ pre-dual action functional $\widehat{S}_H[Y, u, \lambda, \gamma]$. -/
def viscousBurgersHJPreDualAction (L T ν βY βu : ℝ) (Y0 Yl fLeft fRight : ℝ → ℝ)
    (YBar uBar Y u lam gam : ℝ × ℝ → ℝ) : ℝ :=
  rectIntegral 0 L 0 T
    (fun p ↦ viscousBurgersHJLagrangian ν βY βu (Y p) (u p) (YBar p) (uBar p)
      (lam p) (gam p) (partialT lam p.1 p.2) (partialX lam p.1 p.2) (partialX gam p.1 p.2)) -
    ((∫ t in 0..T, fRight t * lam (L, t)) - (∫ t in 0..T, fLeft t * lam (0, t))) -
    (∫ x in 0..L, Y0 x * lam (x, 0)) - (∫ t in 0..T, Yl t * gam (0, t))
@[simp, grind =] theorem viscousBurgersHJPreDualAction_apply (L T ν βY βu : ℝ)
    (Y0 Yl fLeft fRight : ℝ → ℝ) (YBar uBar Y u lam gam : ℝ × ℝ → ℝ) :
    viscousBurgersHJPreDualAction L T ν βY βu Y0 Yl fLeft fRight YBar uBar Y u lam gam =
      rectIntegral 0 L 0 T (fun p ↦ viscousBurgersHJLagrangian ν βY βu (Y p) (u p) (YBar p)
          (uBar p) (lam p) (gam p) (partialT lam p.1 p.2) (partialX lam p.1 p.2)
          (partialX gam p.1 p.2)) -
        ((∫ t in 0..T, fRight t * lam (L, t)) - (∫ t in 0..T, fLeft t * lam (0, t))) -
        (∫ x in 0..L, Y0 x * lam (x, 0)) - (∫ t in 0..T, Yl t * gam (0, t)) := (rfl)

/-- Viscous Burgers–HJ dual action functional
$S_H[\lambda, \gamma] = \widehat{S}_H[\hat{Y}, \hat{u}, \lambda, \gamma]$. -/
def viscousBurgersHJDualAction (L T ν βY βu : ℝ) (Y0 Yl fLeft fRight : ℝ → ℝ)
    (YBar uBar lam gam : ℝ × ℝ → ℝ) : ℝ :=
  viscousBurgersHJPreDualAction L T ν βY βu Y0 Yl fLeft fRight YBar uBar
    (burgersHJDtPY βY YBar lam gam) (viscousBurgersHJDtPU ν βu uBar lam gam) lam gam
@[simp, grind =] theorem viscousBurgersHJDualAction_apply (L T ν βY βu : ℝ)
    (Y0 Yl fLeft fRight : ℝ → ℝ) (YBar uBar lam gam : ℝ × ℝ → ℝ) :
    viscousBurgersHJDualAction L T ν βY βu Y0 Yl fLeft fRight YBar uBar lam gam =
      viscousBurgersHJPreDualAction L T ν βY βu Y0 Yl fLeft fRight YBar uBar
        (burgersHJDtPY βY YBar lam gam) (viscousBurgersHJDtPU ν βu uBar lam gam) lam gam := (rfl)

/-- Inviscid Burgers–HJ pre-dual action functional $\widehat{S}_H[Y, u, \lambda, \gamma]$. -/
def burgersHJPreDualAction (L T βY βu : ℝ) (Y0 Yl : ℝ → ℝ)
    (YBar uBar Y u lam gam : ℝ × ℝ → ℝ) : ℝ :=
  rectIntegral 0 L 0 T
    (fun p ↦ burgersHJLagrangian βY βu (Y p) (u p) (YBar p) (uBar p)
      (lam p) (gam p) (partialT lam p.1 p.2) (partialX gam p.1 p.2)) -
    (∫ x in 0..L, Y0 x * lam (x, 0)) - (∫ t in 0..T, Yl t * gam (0, t))
@[simp, grind =] theorem burgersHJPreDualAction_apply (L T βY βu : ℝ) (Y0 Yl : ℝ → ℝ)
    (YBar uBar Y u lam gam : ℝ × ℝ → ℝ) :
    burgersHJPreDualAction L T βY βu Y0 Yl YBar uBar Y u lam gam =
      rectIntegral 0 L 0 T (fun p ↦ burgersHJLagrangian βY βu (Y p) (u p) (YBar p) (uBar p)
          (lam p) (gam p) (partialT lam p.1 p.2) (partialX gam p.1 p.2)) -
        (∫ x in 0..L, Y0 x * lam (x, 0)) - (∫ t in 0..T, Yl t * gam (0, t)) := (rfl)

/-- Specialization of `viscousBurgersHJPreDualAction` at $\nu = 0$, $f_{\mathrm{Left}} = 0$,
$f_{\mathrm{Right}} = 0$ equals `burgersHJPreDualAction`. -/
theorem viscousBurgersHJPreDualAction_zero_nu (L T βY βu : ℝ) (Y0 Yl : ℝ → ℝ)
    (YBar uBar Y u lam gam : ℝ × ℝ → ℝ) :
    viscousBurgersHJPreDualAction L T 0 βY βu Y0 Yl 0 0 YBar uBar Y u lam gam =
      burgersHJPreDualAction L T βY βu Y0 Yl YBar uBar Y u lam gam := by
  simp [viscousBurgersHJPreDualAction_apply, burgersHJPreDualAction_apply]

/-- Inviscid Burgers–HJ dual action functional
$S_H[\lambda, \gamma] = \widehat{S}_H[\hat{Y}, \hat{u}, \lambda, \gamma]$. -/
def burgersHJDualAction (L T βY βu : ℝ) (Y0 Yl : ℝ → ℝ) (YBar uBar lam gam : ℝ × ℝ → ℝ) : ℝ :=
  burgersHJPreDualAction L T βY βu Y0 Yl YBar uBar
    (burgersHJDtPY βY YBar lam gam) (burgersHJDtPU βu uBar lam gam) lam gam
@[simp, grind =] theorem burgersHJDualAction_apply (L T βY βu : ℝ) (Y0 Yl : ℝ → ℝ)
    (YBar uBar lam gam : ℝ × ℝ → ℝ) :
    burgersHJDualAction L T βY βu Y0 Yl YBar uBar lam gam =
      burgersHJPreDualAction L T βY βu Y0 Yl YBar uBar
        (burgersHJDtPY βY YBar lam gam) (burgersHJDtPU βu uBar lam gam) lam gam := (rfl)

/-- Specialization of `viscousBurgersHJDualAction` at $\nu = 0$, $f_{\mathrm{Left}} = 0$,
$f_{\mathrm{Right}} = 0$ equals `burgersHJDualAction`. -/
theorem viscousBurgersHJDualAction_zero_nu (L T βY βu : ℝ) (Y0 Yl : ℝ → ℝ)
    (YBar uBar lam gam : ℝ × ℝ → ℝ) :
    viscousBurgersHJDualAction L T 0 βY βu Y0 Yl 0 0 YBar uBar lam gam =
      burgersHJDualAction L T βY βu Y0 Yl YBar uBar lam gam := by
  simp [viscousBurgersHJDualAction_apply, burgersHJDualAction_apply]

/-- First dual kernel constant $\mathbb{K}_1 = 1 / 2$. -/
def burgersHJK₁ : ℝ := 1 / 2
@[simp, grind =] theorem burgersHJK₁_eq : burgersHJK₁ = 1 / 2 := (rfl)

/-- Second dual kernel $\mathbb{K}_2(\beta_u, \lambda) = \frac{1}{2(1 + \lambda / \beta_u)}$. -/
def burgersHJK₂ (βu lam : ℝ) : ℝ := 1 / (2 * (1 + lam / βu))
@[simp, grind =] theorem burgersHJK₂_apply (βu lam : ℝ) :
    burgersHJK₂ βu lam = 1 / (2 * (1 + lam / βu)) := (rfl)

/-- Rational simplification $\mathbb{K}_2(\beta_u, \lambda) / \beta_u = 1 /
(2(\beta_u + \lambda))$. -/
theorem burgersHJK₂_div_eq {βu lam : ℝ} (hβu : βu ≠ 0) (hne : βu + lam ≠ 0) :
    burgersHJK₂ βu lam / βu = 1 / (2 * (βu + lam)) := by
  rw [burgersHJK₂_apply, one_add_div hβu]; field_simp [hβu, hne]

/-- Positivity of `burgersHJK₂` whenever $\beta_u > 0$ and $\beta_u + \lambda > 0$. -/
theorem burgersHJK₂_pos {βu lam : ℝ} (hβu : 0 < βu) (hden : 0 < βu + lam) :
    0 < burgersHJK₂ βu lam := by
  rw [burgersHJK₂_apply, one_add_div hβu.ne']
  exact div_pos zero_lt_one (mul_pos zero_lt_two (div_pos hden hβu))

/-- Non-positivity of the first quadratic term when $\beta_Y > 0$. -/
theorem burgersHJK₁_quad_nonpos {βY : ℝ} (hβY : 0 < βY) (dtLam dxGam : ℝ) :
    -(burgersHJK₁ / βY) * (dtLam + dxGam) ^ 2 ≤ 0 := by
  rw [burgersHJK₁_eq]; have : 0 ≤ (1 / 2 : ℝ) / βY := div_nonneg (by norm_num) hβY.le
  nlinarith [sq_nonneg (dtLam + dxGam)]

/-- Non-positivity of the second quadratic term when $\beta_u > 0$ and $\beta_u + \lambda > 0$. -/
theorem burgersHJK₂_quad_nonpos {βu lam : ℝ} (hβu : 0 < βu) (hden : 0 < βu + lam)
    (ν uBar dxLam gam : ℝ) :
    -(burgersHJK₂ βu lam / βu) * (ν * dxLam + uBar * lam - gam) ^ 2 ≤ 0 := by
  have : 0 ≤ burgersHJK₂ βu lam / βu := div_nonneg (burgersHJK₂_pos hβu hden).le hβu.le
  nlinarith [sq_nonneg (ν * dxLam + uBar * lam - gam)]

/-- **Pointwise explicit dual Lagrangian identity** for viscous Burgers–HJ. -/
theorem viscousBurgersHJLagrangian_dtp_eq_explicit
    {ν βY βu YBar uBar lam gam dtLam dxLam dxGam : ℝ}
    (hβY : βY ≠ 0) (hβu : βu ≠ 0) (hden : βu + lam ≠ 0) :
    viscousBurgersHJLagrangian ν βY βu (burgersHJDtPYFormula βY YBar dtLam dxGam)
        (viscousBurgersHJDtPUFormula ν βu uBar lam gam dxLam)
        YBar uBar lam gam dtLam dxLam dxGam =
      (-(burgersHJK₁ / βY) * (dtLam + dxGam) ^ 2 -
        (burgersHJK₂ βu lam / βu) * (ν * dxLam + uBar * lam - gam) ^ 2) +
      (-YBar * (dtLam + dxGam) + uBar * (lam * uBar / 2 - gam + ν * dxLam)) := by
  rw [viscousBurgersHJLagrangian_apply, burgersHJAuxPot_apply,
    burgersHJDtPYFormula_eq_div hβY, viscousBurgersHJDtPUFormula_eq_div hden,
    burgersHJK₁_eq, burgersHJK₂_div_eq hβu hden]; field_simp [hβY, hden]; ring

/-- **Pointwise explicit dual Lagrangian identity** for inviscid Burgers–HJ. -/
theorem burgersHJLagrangian_dtp_eq_explicit {βY βu YBar uBar lam gam dtLam dxGam : ℝ}
    (hβY : βY ≠ 0) (hβu : βu ≠ 0) (hden : βu + lam ≠ 0) :
    burgersHJLagrangian βY βu (burgersHJDtPYFormula βY YBar dtLam dxGam)
        (burgersHJDtPUFormula βu uBar lam gam) YBar uBar lam gam dtLam dxGam =
      (-(burgersHJK₁ / βY) * (dtLam + dxGam) ^ 2 -
        (burgersHJK₂ βu lam / βu) * (uBar * lam - gam) ^ 2) +
      (-YBar * (dtLam + dxGam) + uBar * (lam * uBar / 2 - gam)) := by
  simpa only [← viscousBurgersHJLagrangian_zero_nu (dxLam := 0),
    ← viscousBurgersHJDtPUFormula_zero_nu (dxLam := 0), zero_mul, zero_add, add_zero] using
    viscousBurgersHJLagrangian_dtp_eq_explicit (ν := 0) (dxLam := 0) hβY hβu hden

section ActionIntegralProperties

variable {L T ν βY βu : ℝ} {Y0 Yl fLeft fRight : ℝ → ℝ} {YBar uBar Y u lam gam : ℝ × ℝ → ℝ}

private lemma dualAction_le_preDualAction_aux (hL : 0 ≤ L) (hT : 0 ≤ T) (hβY : 0 < βY)
    (hYBar : ContinuousOn YBar (spaceTimeClosedRect 0 L T))
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hY : ContinuousOn Y (spaceTimeClosedRect 0 L T))
    (hu : ContinuousOn u (spaceTimeClosedRect 0 L T))
    (hlam : ContinuousOn lam (spaceTimeClosedRect 0 L T))
    (hgam : ContinuousOn gam (spaceTimeClosedRect 0 L T))
    (hptL : ContinuousOn (fun p ↦ partialT lam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hνpxL : ContinuousOn (fun p ↦ ν * partialX lam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hpxG : ContinuousOn (fun p ↦ partialX gam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, 0 < βu + lam p) :
    viscousBurgersHJDualAction L T ν βY βu Y0 Yl fLeft fRight YBar uBar lam gam ≤
      viscousBurgersHJPreDualAction L T ν βY βu Y0 Yl fLeft fRight YBar uBar Y u lam gam := by
  let R : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Icc 0 T
  rw [spaceTimeClosedRect_def] at hYBar huBar hY hu hlam hgam hptL hνpxL hpxG hgap
  have hYHat_c : ContinuousOn (burgersHJDtPY βY YBar lam gam) R :=
    hYBar.add ((hptL.add hpxG).div_const βY)
  have huHat_c : ContinuousOn (viscousBurgersHJDtPU ν βu uBar lam gam) R :=
    huBar.add (((hgam.sub (hlam.mul huBar)).sub hνpxL).div
      ((continuousOn_const (c := βu)).add hlam) fun p hp ↦ (hgap p hp).ne')
  have hlag_c : ∀ {Yf uf : ℝ × ℝ → ℝ}, ContinuousOn Yf R → ContinuousOn uf R →
      ContinuousOn (fun p ↦ viscousBurgersHJLagrangian ν βY βu (Yf p) (uf p) (YBar p) (uBar p)
        (lam p) (gam p) (partialT lam p.1 p.2) (partialX lam p.1 p.2) (partialX gam p.1 p.2))
        R := fun {Yf uf} hYf huf ↦ by
    have hνu : ContinuousOn (fun p ↦ ν * uf p * partialX lam p.1 p.2) R :=
      (huf.mul hνpxL).congr fun _ _ ↦ by simp only [Pi.mul_apply]; ring
    exact (((((hYf.neg.mul hptL).add (((huf.pow 2).mul hlam).div_const 2)).sub
      (hYf.mul hpxG)).add hνu).sub (huf.mul hgam)).add
      (((continuousOn_const (c := βY / 2)).mul ((hYf.sub hYBar).pow 2)).add
        ((continuousOn_const (c := βu / 2)).mul ((huf.sub huBar).pow 2)))
  have hf_c := hlag_c hYHat_c huHat_c; have hg_c := hlag_c hY hu
  rw [viscousBurgersHJDualAction_apply, viscousBurgersHJPreDualAction_apply,
    viscousBurgersHJPreDualAction_apply, rectIntegral_eq_setIntegral_Ioc hL hT hf_c,
    rectIntegral_eq_setIntegral_Ioc hL hT hg_c]
  have hsub : Set.Ioc 0 L ×ˢ Set.Ioc 0 T ⊆ R := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hK : IsCompact R := isCompact_Icc.prod isCompact_Icc
  exact sub_le_sub_right (sub_le_sub_right (sub_le_sub_right (setIntegral_mono_on
    ((hf_c.integrableOn_compact hK).mono_set hsub)
    ((hg_c.integrableOn_compact hK).mono_set hsub) (measurableSet_Ioc.prod measurableSet_Ioc)
    fun p hp ↦ viscousBurgersHJLagrangian_dtp_le hβY (hgap p (hsub hp))) _) _) _

/-- **Variational action minimization** for viscous Burgers–HJ. -/
theorem viscousBurgersHJDualAction_le_viscousBurgersHJPreDualAction
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hβY : 0 < βY)
    (hYBar : ContinuousOn YBar (spaceTimeClosedRect 0 L T))
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hY : ContinuousOn Y (spaceTimeClosedRect 0 L T))
    (hu : ContinuousOn u (spaceTimeClosedRect 0 L T))
    (hlam : ContinuousOn lam (spaceTimeClosedRect 0 L T))
    (hgam : ContinuousOn gam (spaceTimeClosedRect 0 L T))
    (hptL : ContinuousOn (fun p ↦ partialT lam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hpxL : ContinuousOn (fun p ↦ partialX lam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hpxG : ContinuousOn (fun p ↦ partialX gam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, 0 < βu + lam p) :
    viscousBurgersHJDualAction L T ν βY βu Y0 Yl fLeft fRight YBar uBar lam gam ≤
      viscousBurgersHJPreDualAction L T ν βY βu Y0 Yl fLeft fRight YBar uBar Y u lam gam :=
  dualAction_le_preDualAction_aux hL hT hβY hYBar huBar hY hu hlam hgam hptL
    ((continuousOn_const (c := ν)).mul hpxL) hpxG hgap

/-- **Variational action minimization** for inviscid Burgers–HJ. -/
theorem burgersHJDualAction_le_burgersHJPreDualAction
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hβY : 0 < βY)
    (hYBar : ContinuousOn YBar (spaceTimeClosedRect 0 L T))
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hY : ContinuousOn Y (spaceTimeClosedRect 0 L T))
    (hu : ContinuousOn u (spaceTimeClosedRect 0 L T))
    (hlam : ContinuousOn lam (spaceTimeClosedRect 0 L T))
    (hgam : ContinuousOn gam (spaceTimeClosedRect 0 L T))
    (hptL : ContinuousOn (fun p ↦ partialT lam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hpxG : ContinuousOn (fun p ↦ partialX gam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, 0 < βu + lam p) :
    burgersHJDualAction L T βY βu Y0 Yl YBar uBar lam gam ≤
      burgersHJPreDualAction L T βY βu Y0 Yl YBar uBar Y u lam gam := by
  simpa only [← viscousBurgersHJDualAction_zero_nu, ← viscousBurgersHJPreDualAction_zero_nu] using
    dualAction_le_preDualAction_aux (ν := 0) (fLeft := 0) (fRight := 0) hL hT hβY hYBar huBar hY
      hu hlam hgam hptL (by simp only [zero_mul]; exact continuousOn_const) hpxG hgap

private lemma dualAction_eq_explicit_aux (hL : 0 ≤ L) (hT : 0 ≤ T) (hβY : βY ≠ 0) (hβu : βu ≠ 0)
    (hYBar : ContinuousOn YBar (spaceTimeClosedRect 0 L T))
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hlam : ContinuousOn lam (spaceTimeClosedRect 0 L T))
    (hgam : ContinuousOn gam (spaceTimeClosedRect 0 L T))
    (hptL : ContinuousOn (fun p ↦ partialT lam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hνpxL : ContinuousOn (fun p ↦ ν * partialX lam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hpxG : ContinuousOn (fun p ↦ partialX gam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hne : ∀ p ∈ spaceTimeClosedRect 0 L T, βu + lam p ≠ 0) :
    viscousBurgersHJDualAction L T ν βY βu Y0 Yl fLeft fRight YBar uBar lam gam =
      rectIntegral 0 L 0 T
        (fun p ↦ -(burgersHJK₁ / βY) * (partialT lam p.1 p.2 + partialX gam p.1 p.2) ^ 2 -
          (burgersHJK₂ βu (lam p) / βu) *
            (ν * partialX lam p.1 p.2 + uBar p * lam p - gam p) ^ 2) +
      rectIntegral 0 L 0 T
        (fun p ↦ -YBar p * (partialT lam p.1 p.2 + partialX gam p.1 p.2) +
          uBar p * (lam p * uBar p / 2 - gam p + ν * partialX lam p.1 p.2)) -
      ((∫ t in 0..T, fRight t * lam (L, t)) - (∫ t in 0..T, fLeft t * lam (0, t))) -
      (∫ x in 0..L, Y0 x * lam (x, 0)) - (∫ t in 0..T, Yl t * gam (0, t)) := by
  rw [viscousBurgersHJDualAction_apply, viscousBurgersHJPreDualAction_apply]
  rw [spaceTimeClosedRect_def] at hYBar huBar hlam hgam hptL hνpxL hpxG hne
  let R : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Icc 0 T
  have hcongr := rectIntegral_congr (xl := 0) (xr := L) (t0 := 0) (t1 := T)
    (f := fun p ↦ viscousBurgersHJLagrangian ν βY βu
      (burgersHJDtPY βY YBar lam gam p) (viscousBurgersHJDtPU ν βu uBar lam gam p)
      (YBar p) (uBar p) (lam p) (gam p)
      (partialT lam p.1 p.2) (partialX lam p.1 p.2) (partialX gam p.1 p.2))
    (g := fun p ↦ (-(burgersHJK₁ / βY) * (partialT lam p.1 p.2 + partialX gam p.1 p.2) ^ 2 -
      (burgersHJK₂ βu (lam p) / βu) *
        (ν * partialX lam p.1 p.2 + uBar p * lam p - gam p) ^ 2) +
      (-YBar p * (partialT lam p.1 p.2 + partialX gam p.1 p.2) +
        uBar p * (lam p * uBar p / 2 - gam p + ν * partialX lam p.1 p.2)))
    hL hT fun p hp ↦ viscousBurgersHJLagrangian_dtp_eq_explicit hβY hβu (hne p hp)
  have hk2_c : ContinuousOn (fun p : ℝ × ℝ ↦ burgersHJK₂ βu (lam p) / βu) R :=
    (continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add hlam))
      fun p hp ↦ mul_ne_zero two_ne_zero (hne p hp)).congr
      fun p hp ↦ burgersHJK₂_div_eq hβu (hne p hp)
  have hf1 : ContinuousOn (fun p : ℝ × ℝ ↦ -(burgersHJK₁ / βY) *
      (partialT lam p.1 p.2 + partialX gam p.1 p.2) ^ 2 - (burgersHJK₂ βu (lam p) / βu) *
        (ν * partialX lam p.1 p.2 + uBar p * lam p - gam p) ^ 2) R :=
    (continuousOn_const.mul ((hptL.add hpxG).pow 2)).sub
      (hk2_c.mul (((hνpxL.add (huBar.mul hlam)).sub hgam).pow 2))
  have hf2 : ContinuousOn (fun p : ℝ × ℝ ↦ -YBar p * (partialT lam p.1 p.2 + partialX gam p.1 p.2) +
      uBar p * (lam p * uBar p / 2 - gam p + ν * partialX lam p.1 p.2)) R :=
    (hYBar.neg.mul (hptL.add hpxG)).add
      (huBar.mul ((((hlam.mul huBar).div_const 2).sub hgam).add hνpxL))
  rw [hcongr, rectIntegral_add hL hT hf1 hf2]

/-- **Explicit integral representation of the viscous dual Burgers–HJ action**. -/
theorem viscousBurgersHJDualAction_eq_explicit
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hβY : βY ≠ 0) (hβu : βu ≠ 0)
    (hYBar : ContinuousOn YBar (spaceTimeClosedRect 0 L T))
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hlam : ContinuousOn lam (spaceTimeClosedRect 0 L T))
    (hgam : ContinuousOn gam (spaceTimeClosedRect 0 L T))
    (hptL : ContinuousOn (fun p ↦ partialT lam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hpxL : ContinuousOn (fun p ↦ partialX lam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hpxG : ContinuousOn (fun p ↦ partialX gam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hne : ∀ p ∈ spaceTimeClosedRect 0 L T, βu + lam p ≠ 0) :
    viscousBurgersHJDualAction L T ν βY βu Y0 Yl fLeft fRight YBar uBar lam gam =
      rectIntegral 0 L 0 T
        (fun p ↦ -(burgersHJK₁ / βY) * (partialT lam p.1 p.2 + partialX gam p.1 p.2) ^ 2 -
          (burgersHJK₂ βu (lam p) / βu) *
            (ν * partialX lam p.1 p.2 + uBar p * lam p - gam p) ^ 2) +
      rectIntegral 0 L 0 T
        (fun p ↦ -YBar p * (partialT lam p.1 p.2 + partialX gam p.1 p.2) +
          uBar p * (lam p * uBar p / 2 - gam p + ν * partialX lam p.1 p.2)) -
      ((∫ t in 0..T, fRight t * lam (L, t)) - (∫ t in 0..T, fLeft t * lam (0, t))) -
      (∫ x in 0..L, Y0 x * lam (x, 0)) - (∫ t in 0..T, Yl t * gam (0, t)) :=
  dualAction_eq_explicit_aux hL hT hβY hβu hYBar huBar hlam hgam hptL
    ((continuousOn_const (c := ν)).mul hpxL) hpxG hne

/-- **Explicit integral representation of the inviscid dual Burgers–HJ action**. -/
theorem burgersHJDualAction_eq_explicit (hL : 0 ≤ L) (hT : 0 ≤ T) (hβY : βY ≠ 0) (hβu : βu ≠ 0)
    (hYBar : ContinuousOn YBar (spaceTimeClosedRect 0 L T))
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hlam : ContinuousOn lam (spaceTimeClosedRect 0 L T))
    (hgam : ContinuousOn gam (spaceTimeClosedRect 0 L T))
    (hptL : ContinuousOn (fun p ↦ partialT lam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hpxG : ContinuousOn (fun p ↦ partialX gam p.1 p.2) (spaceTimeClosedRect 0 L T))
    (hne : ∀ p ∈ spaceTimeClosedRect 0 L T, βu + lam p ≠ 0) :
    burgersHJDualAction L T βY βu Y0 Yl YBar uBar lam gam =
      rectIntegral 0 L 0 T
        (fun p ↦ -(burgersHJK₁ / βY) * (partialT lam p.1 p.2 + partialX gam p.1 p.2) ^ 2 -
          (burgersHJK₂ βu (lam p) / βu) * (uBar p * lam p - gam p) ^ 2) +
      rectIntegral 0 L 0 T
        (fun p ↦ -YBar p * (partialT lam p.1 p.2 + partialX gam p.1 p.2) +
          uBar p * (lam p * uBar p / 2 - gam p)) -
      (∫ x in 0..L, Y0 x * lam (x, 0)) - (∫ t in 0..T, Yl t * gam (0, t)) := by
  have h := dualAction_eq_explicit_aux (ν := 0) (Y0 := Y0) (Yl := Yl) (fLeft := 0) (fRight := 0)
    hL hT hβY hβu hYBar huBar hlam hgam hptL
    (by simp only [zero_mul]; exact continuousOn_const) hpxG hne
  simpa only [viscousBurgersHJDualAction_zero_nu, zero_mul, zero_add, add_zero, Pi.zero_apply,
    intervalIntegral.integral_zero, sub_zero] using h

end ActionIntegralProperties
end DualHJActionFunctionals

end Papers.arxiv_2401_08814
