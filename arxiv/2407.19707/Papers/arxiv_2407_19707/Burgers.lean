module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Luthfi Shahab, Hadi Susanto,
   "Neural networks for bifurcation and linear stability analysis of steady states in partial
   differential equations", arXiv:2407.19707, https://arxiv.org/abs/2407.19707. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19707.SteadyStates

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Viscous Burgers Steady States, Bifurcations, and Linear Stability (Section 2.3–2.4)

This module formalizes Subsections 2.3 and 2.4 of Shahab and Susanto (2025), *Neural networks
for bifurcation and
linear stability analysis of steady states in partial differential equations*
(`arXiv:2407.19707`), under standard Lean axioms.

## Main declarations

* **Viscous Burgers steady states**: `burgersAnalyticSolDirichlet`, `burgersRho`,
  `burgersAnalyticSolDirichlet_eq_neg_tanh`, `burgersAnalyticSolDirichlet_boundary`,
  `viscousBurgersSpatialOp_burgersAnalyticSolDirichlet`, `burgersAnalyticSolMixed`,
  `burgersPhiFromC`, `burgersAnalyticSolMixed_boundary`,
  `viscousBurgersSpatialOp_burgersAnalyticSolMixed`, `burgersPhiFromC_eq_bratuParamCurve`,
  `burgersCriticalPhi`, `burgersCriticalC`, and `burgers_mixed_multiplicity_theorem`.
* **Viscous Burgers eigenvalue problem and Rayleigh quotient**: `burgersEigenResidual`,
  `burgersRayleighQuotient`, `burgersRayleighQuotient_eq_of_eigenfunction`,
  `burgersLinearizedResidual`, `hasDerivAt_viscousBurgersSpatialOp_linearization`,
  `hasDerivAt_viscousBurgersResidual_linearization`, and `burgersLinearizedResidual_exp_ansatz`.

## Source correspondence

- `main.tex`, Subsections 2.3–2.4:
  - `\label{equation_burgers1}`, `\label{burgers_rho}`:
    `burgersAnalyticSolDirichlet`, `burgersRho`, `burgersAnalyticSolDirichlet_boundary`,
    `viscousBurgersSpatialOp_burgersAnalyticSolDirichlet`,
    `isClassicalViscousBurgersOn_burgersAnalyticSolDirichlet`.
  - `\label{burgers_BC2}`, `\label{theta_and_c}`: `burgersAnalyticSolMixed`, `burgersPhiFromC`,
    `burgersAnalyticSolMixed_boundary`, `viscousBurgersSpatialOp_burgersAnalyticSolMixed`,
    `burgersPhiFromC_eq_bratuParamCurve`, `burgers_mixed_multiplicity_theorem`.
  - `\label{eigenvalueproblem_burgers}`, `\label{rayleigh_burgers}`: `burgersEigenResidual`,
    `burgersRayleighQuotient`, `burgersRayleighQuotient_eq_of_eigenfunction`,
    `hasDerivAt_viscousBurgersResidual_linearization`, `burgersLinearizedResidual_exp_ansatz`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_19707

open Filter MeasureTheory Set Topology
open scoped Real

section BurgersHelpers

private lemma hasDerivAt_tanh_comp' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ Real.tanh (f y)) ((1 / Real.cosh (f x) ^ 2) * f') x :=
  (Real.hasDerivAt_tanh (f x)).comp x hf

private lemma hasDerivAt_inv_cosh_comp' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (Real.cosh (f y))⁻¹)
      ((-Real.tanh (f x) * (Real.cosh (f x))⁻¹) * f') x :=
  (Real.hasDerivAt_inv_cosh (f x)).comp x hf

private lemma hasDerivAt_const_mul_one_sub' (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ a * (1 - y)) (-a) x :=
  (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul a).congr_deriv (by ring)

private lemma hasDerivAt_exp_mul_const' (lam v x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s) * v) (lam * Real.exp (lam * x) * v) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * x) * lam) x :=
    (Real.hasDerivAt_exp (lam * x)).comp x (by simpa using (hasDerivAt_id x).const_mul lam)
  exact (h1.mul_const v).congr_deriv (by ring)

end BurgersHelpers

/-! ### 1. Viscous Burgers Equation Steady States (Dirichlet and Mixed BCs) -/

section ViscousBurgersSteadyStates

/-- For a time-independent profile $(x, t) \mapsto u(x)$, `TauCeti.PDE.viscousBurgersResidual`
reduces to `-TauCeti.PDE.viscousBurgersSpatialOp ν u x`. -/
theorem viscousBurgersResidual_timeIndependent (ν : ℝ) (u : ℝ → ℝ) (x t : ℝ) :
    TauCeti.PDE.viscousBurgersResidual ν (fun y _ ↦ u y) x t =
      -TauCeti.PDE.viscousBurgersSpatialOp ν u x := by
  simp only [TauCeti.PDE.viscousBurgersResidual_apply, TauCeti.PDE.viscousBurgersSpatialOp_apply,
    deriv_const]
  ring

/-- A steady-state profile annihilating `TauCeti.PDE.viscousBurgersSpatialOp` solves the
time-dependent viscous Burgers equation. -/
theorem viscousBurgersResidual_eq_zero_of_timeIndependent {ν : ℝ} {u : ℝ → ℝ} {x : ℝ} (t : ℝ)
    (hu : TauCeti.PDE.viscousBurgersSpatialOp ν u x = 0) :
    TauCeti.PDE.viscousBurgersResidual ν (fun y _ ↦ u y) x t = 0 := by
  rw [viscousBurgersResidual_timeIndependent, hu, neg_zero]

/-- Analytic steady-state solution $u(x) = 2 / (1 + \exp((x - 1)/\nu)) - 1$ of the 1D viscous
Burgers equation with Dirichlet boundary conditions. -/
def burgersAnalyticSolDirichlet (ν x : ℝ) : ℝ :=
  2 / (1 + Real.exp ((x - 1) / ν)) - 1

/-- Definitional expansion of `burgersAnalyticSolDirichlet`. -/
theorem burgersAnalyticSolDirichlet_def (ν : ℝ) :
    burgersAnalyticSolDirichlet ν = fun x ↦ 2 / (1 + Real.exp ((x - 1) / ν)) - 1 := rfl

/-- Pointwise evaluation of `burgersAnalyticSolDirichlet`. -/
@[simp, grind =]
theorem burgersAnalyticSolDirichlet_apply (ν x : ℝ) :
    burgersAnalyticSolDirichlet ν x = 2 / (1 + Real.exp ((x - 1) / ν)) - 1 := rfl

/-- Dirichlet boundary parameter $\rho(\nu) = 2 / (1 + e^{-1/\nu}) - 1$. -/
def burgersRho (ν : ℝ) : ℝ :=
  2 / (1 + Real.exp (-1 / ν)) - 1

/-- Definitional expansion of `burgersRho`. -/
theorem burgersRho_def : burgersRho = fun ν ↦ 2 / (1 + Real.exp (-1 / ν)) - 1 := rfl

/-- Pointwise evaluation of `burgersRho`. -/
@[simp, grind =]
theorem burgersRho_apply (ν : ℝ) :
    burgersRho ν = 2 / (1 + Real.exp (-1 / ν)) - 1 := rfl

/-- Hyperbolic-tangent rewrite $2 / (1 + e^{(x - 1)/\nu}) - 1 = -\tanh((x - 1)/(2\nu))$. -/
theorem burgersAnalyticSolDirichlet_eq_neg_tanh (ν x : ℝ) :
    burgersAnalyticSolDirichlet ν x = -Real.tanh ((x - 1) / (2 * ν)) := by
  rw [burgersAnalyticSolDirichlet_apply, Real.tanh_eq, Real.exp_neg]
  have hpos : Real.exp ((x - 1) / (2 * ν)) ≠ 0 := (Real.exp_pos _).ne'
  have h2 : Real.exp ((x - 1) / (2 * ν)) ^ 2 = Real.exp ((x - 1) / ν) := by
    rw [← Real.exp_nat_mul]
    congr 1
    by_cases hν : ν = 0
    · simp [hν]
    · field_simp [hν]; ring
  have hden1 : 1 + Real.exp ((x - 1) / ν) ≠ 0 := by positivity
  field_simp [hpos, hden1]
  rw [h2]
  ring

/-- Global $C^\infty$ smoothness of `burgersAnalyticSolDirichlet ν` on $\mathbb{R}$. -/
theorem burgersAnalyticSolDirichlet_smooth (ν : ℝ) :
    ContDiff ℝ ⊤ (burgersAnalyticSolDirichlet ν) := by
  rw [burgersAnalyticSolDirichlet_def]
  have hden : ∀ x : ℝ, 1 + Real.exp ((x - 1) / ν) ≠ 0 := fun x ↦ by positivity
  have hexp : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.exp ((x - 1) / ν)) := by fun_prop
  exact (contDiff_const.div (contDiff_const.add hexp) hden).sub contDiff_const

/-- Boundary values $u(0) = \rho(\nu)$ and $u(1) = 0$ of `burgersAnalyticSolDirichlet ν`. -/
theorem burgersAnalyticSolDirichlet_boundary (ν : ℝ) :
    burgersAnalyticSolDirichlet ν 0 = burgersRho ν ∧ burgersAnalyticSolDirichlet ν 1 = 0 := by
  constructor
  · simp [burgersAnalyticSolDirichlet_apply, burgersRho_apply]
  · simp [burgersAnalyticSolDirichlet_apply]; norm_num

/-- Positivity $0 < \rho(\nu)$ for $\nu > 0$. -/
theorem burgersRho_pos {ν : ℝ} (hν : 0 < ν) : 0 < burgersRho ν := by
  rw [burgersRho_apply]
  have hlt : Real.exp (-1 / ν) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hν)
  rw [sub_pos, one_lt_div (by positivity : 0 < 1 + Real.exp (-1 / ν))]
  linarith

private lemma hasDerivAt_burgersAnalyticSolDirichlet (ν x : ℝ) :
    HasDerivAt (burgersAnalyticSolDirichlet ν)
      (-(1 / (2 * ν)) * (1 - burgersAnalyticSolDirichlet ν x ^ 2)) x := by
  have heq : burgersAnalyticSolDirichlet ν = fun y ↦ -Real.tanh ((y - 1) / (2 * ν)) :=
    funext (burgersAnalyticSolDirichlet_eq_neg_tanh ν)
  have hlin : HasDerivAt (fun y : ℝ ↦ (y - 1) / (2 * ν)) (1 / (2 * ν)) x :=
    (((hasDerivAt_id x).sub_const 1).div_const (2 * ν)).congr_deriv (by ring)
  rw [heq]
  refine (hasDerivAt_tanh_comp' hlin).neg.congr_deriv ?_
  rw [← heq, burgersAnalyticSolDirichlet_eq_neg_tanh ν x, neg_sq, Real.one_sub_tanh_sq]
  ring

/-- `burgersAnalyticSolDirichlet ν` satisfies $\nu u'' - u u' = 0$ everywhere on $\mathbb{R}$
when $\nu \neq 0$. -/
theorem viscousBurgersSpatialOp_burgersAnalyticSolDirichlet {ν : ℝ} (hν : ν ≠ 0) (x : ℝ) :
    TauCeti.PDE.viscousBurgersSpatialOp ν (burgersAnalyticSolDirichlet ν) x = 0 := by
  have hd1 := hasDerivAt_burgersAnalyticSolDirichlet ν
  have heq : deriv (burgersAnalyticSolDirichlet ν) =
      fun y ↦ -(1 / (2 * ν)) * (1 - burgersAnalyticSolDirichlet ν y ^ 2) :=
    funext fun y ↦ (hd1 y).deriv
  have hd2 : HasDerivAt (deriv (burgersAnalyticSolDirichlet ν))
      (burgersAnalyticSolDirichlet ν x *
        (-(1 / (2 * ν)) * (1 - burgersAnalyticSolDirichlet ν x ^ 2)) / ν) x := by
    rw [heq]
    refine (((hd1 x).pow 2).const_sub 1 |>.const_mul (-(1 / (2 * ν)))).congr_deriv ?_
    field_simp [hν]; ring
  rw [TauCeti.PDE.viscousBurgersSpatialOp_apply, hd2.deriv, (hd1 x).deriv]
  field_simp [hν]; ring

/-- For $\nu > 0$, `burgersAnalyticSolDirichlet ν` is a classical viscous Burgers solution on any
space-time domain $\Omega \times I$. -/
theorem isClassicalViscousBurgersOn_burgersAnalyticSolDirichlet {ν : ℝ} (hν : 0 < ν)
    (Ω I : Set ℝ) :
    TauCeti.PDE.IsClassicalViscousBurgersOn ν
      (fun x _ ↦ burgersAnalyticSolDirichlet ν x) Ω I := by
  refine ⟨hν, fun x _ t _ ↦ ⟨?_, ?_, differentiableAt_const _, ?_⟩⟩
  · exact (burgersAnalyticSolDirichlet_smooth ν).differentiable (by simp) x
  · have h2 : ContDiff ℝ 2 (burgersAnalyticSolDirichlet ν) :=
      (burgersAnalyticSolDirichlet_smooth ν).of_le le_top
    exact h2.deriv'.differentiable one_ne_zero x
  · exact viscousBurgersResidual_eq_zero_of_timeIndependent t
      (viscousBurgersSpatialOp_burgersAnalyticSolDirichlet hν.ne' x)

/-- Analytic steady-state family
$u_{\nu, c}(x) = \sqrt{2c} \tanh(\frac{\sqrt{2c}}{2\nu}(1 - x))$ for the mixed-BC Burgers
equation. -/
def burgersAnalyticSolMixed (ν c x : ℝ) : ℝ :=
  Real.sqrt (2 * c) * Real.tanh (Real.sqrt (2 * c) / (2 * ν) * (1 - x))

/-- Definitional expansion of `burgersAnalyticSolMixed`. -/
theorem burgersAnalyticSolMixed_def (ν c : ℝ) :
    burgersAnalyticSolMixed ν c =
      fun x ↦ Real.sqrt (2 * c) * Real.tanh (Real.sqrt (2 * c) / (2 * ν) * (1 - x)) := rfl

/-- Pointwise evaluation of `burgersAnalyticSolMixed`. -/
@[simp, grind =]
theorem burgersAnalyticSolMixed_apply (ν c x : ℝ) :
    burgersAnalyticSolMixed ν c x =
      Real.sqrt (2 * c) * Real.tanh (Real.sqrt (2 * c) / (2 * ν) * (1 - x)) := rfl

/-- Mixed-BC flux map $\varphi(\nu, c) = \frac{c}{\nu} \mathrm{sech}^2(\frac{\sqrt{2c}}{2\nu})$. -/
def burgersPhiFromC (ν c : ℝ) : ℝ :=
  (c / ν) * (Real.cosh (Real.sqrt (2 * c) / (2 * ν)))⁻¹ ^ 2

/-- Definitional expansion of `burgersPhiFromC`. -/
theorem burgersPhiFromC_def (ν : ℝ) :
    burgersPhiFromC ν = fun c ↦ (c / ν) * (Real.cosh (Real.sqrt (2 * c) / (2 * ν)))⁻¹ ^ 2 :=
  rfl

/-- Pointwise evaluation of `burgersPhiFromC`. -/
@[simp, grind =]
theorem burgersPhiFromC_apply (ν c : ℝ) :
    burgersPhiFromC ν c = (c / ν) * (Real.cosh (Real.sqrt (2 * c) / (2 * ν)))⁻¹ ^ 2 := rfl

/-- Global $C^\infty$ smoothness of `burgersAnalyticSolMixed ν c` on $\mathbb{R}$. -/
theorem burgersAnalyticSolMixed_smooth (ν c : ℝ) :
    ContDiff ℝ ⊤ (burgersAnalyticSolMixed ν c) := by
  rw [burgersAnalyticSolMixed_def]
  exact contDiff_const.mul
    (Real.contDiff_tanh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma hasDerivAt_burgersAnalyticSolMixed (ν c x : ℝ) :
    HasDerivAt (burgersAnalyticSolMixed ν c)
      (-(Real.sqrt (2 * c) ^ 2 / (2 * ν)) *
        (Real.cosh (Real.sqrt (2 * c) / (2 * ν) * (1 - x)))⁻¹ ^ 2) x := by
  let a : ℝ := Real.sqrt (2 * c)
  let b : ℝ := a / (2 * ν)
  have htanh := (hasDerivAt_tanh_comp' (hasDerivAt_const_mul_one_sub' b x)).const_mul a
  exact htanh.congr_deriv (by dsimp only [a, b]; ring)

/-- Boundary conditions $u'(0) = -\varphi(\nu, c)$ and $u(1) = 0$ for `burgersAnalyticSolMixed`
when $\nu > 0$ and $c \ge 0$. -/
theorem burgersAnalyticSolMixed_boundary {ν c : ℝ} (hν : 0 < ν) (hc : 0 ≤ c) :
    deriv (burgersAnalyticSolMixed ν c) 0 = -burgersPhiFromC ν c ∧
      burgersAnalyticSolMixed ν c 1 = 0 := by
  constructor
  · rw [(hasDerivAt_burgersAnalyticSolMixed ν c 0).deriv, Real.sq_sqrt (by linarith),
      burgersPhiFromC_apply, show Real.sqrt (2 * c) / (2 * ν) * (1 - (0 : ℝ)) =
        Real.sqrt (2 * c) / (2 * ν) by ring]
    field_simp [hν.ne']
  · simp [burgersAnalyticSolMixed_apply]

/-- `burgersAnalyticSolMixed ν c` solves $\nu u'' - u u' = 0$ everywhere on $\mathbb{R}$ when
$\nu \neq 0$. -/
theorem viscousBurgersSpatialOp_burgersAnalyticSolMixed {ν : ℝ} (hν : ν ≠ 0) (c x : ℝ) :
    TauCeti.PDE.viscousBurgersSpatialOp ν (burgersAnalyticSolMixed ν c) x = 0 := by
  let a : ℝ := Real.sqrt (2 * c)
  let b : ℝ := a / (2 * ν)
  have heq : deriv (burgersAnalyticSolMixed ν c) =
      fun y ↦ -(a ^ 2 / (2 * ν)) * (Real.cosh (b * (1 - y)))⁻¹ ^ 2 :=
    funext fun y ↦ (hasDerivAt_burgersAnalyticSolMixed ν c y).deriv
  have hinv := hasDerivAt_inv_cosh_comp' (hasDerivAt_const_mul_one_sub' b x)
  have hd2 : HasDerivAt (deriv (burgersAnalyticSolMixed ν c))
      (-(a ^ 2 / (2 * ν)) * (2 * (Real.cosh (b * (1 - x)))⁻¹ *
        ((-Real.tanh (b * (1 - x)) * (Real.cosh (b * (1 - x)))⁻¹) * (-b)))) x := by
    rw [heq]
    exact ((hinv.pow 2).const_mul (-(a ^ 2 / (2 * ν)))).congr_deriv (by simp)
  rw [TauCeti.PDE.viscousBurgersSpatialOp_apply, hd2.deriv,
    (hasDerivAt_burgersAnalyticSolMixed ν c x).deriv, burgersAnalyticSolMixed_apply]
  dsimp only [a, b]
  field_simp [hν]
  ring

/-- For $\nu > 0$, `burgersAnalyticSolMixed ν c` is a classical viscous Burgers solution on any
space-time domain $\Omega \times I$. -/
theorem isClassicalViscousBurgersOn_burgersAnalyticSolMixed {ν : ℝ} (hν : 0 < ν) (c : ℝ)
    (Ω I : Set ℝ) :
    TauCeti.PDE.IsClassicalViscousBurgersOn ν
      (fun x _ ↦ burgersAnalyticSolMixed ν c x) Ω I := by
  refine ⟨hν, fun x _ t _ ↦ ⟨?_, ?_, differentiableAt_const _, ?_⟩⟩
  · exact (burgersAnalyticSolMixed_smooth ν c).differentiable (by simp) x
  · have h2 : ContDiff ℝ 2 (burgersAnalyticSolMixed ν c) :=
      (burgersAnalyticSolMixed_smooth ν c).of_le le_top
    exact h2.deriv'.differentiable one_ne_zero x
  · exact viscousBurgersResidual_eq_zero_of_timeIndependent t
      (viscousBurgersSpatialOp_burgersAnalyticSolMixed hν.ne' c x)

/-- Exact correspondence $\varphi(\nu, 2 \nu^2 \omega^2) = \frac{\nu}{4} C(\omega)$ for $\nu > 0$
and $\omega \ge 0$. -/
theorem burgersPhiFromC_eq_bratuParamCurve {ν ω : ℝ} (hν : 0 < ν) (hω : 0 ≤ ω) :
    burgersPhiFromC ν (2 * ν ^ 2 * ω ^ 2) = (ν / 4) * bratuParamCurve ω := by
  rw [burgersPhiFromC_apply, bratuParamCurve_apply,
    show 2 * (2 * ν ^ 2 * ω ^ 2) = (2 * ν * ω) ^ 2 by ring, Real.sqrt_sq (by positivity),
    show 2 * ν * ω / (2 * ν) = ω by field_simp [hν.ne'], inv_pow]
  field_simp [hν.ne', (Real.cosh_pos ω).ne']
  ring

/-- Reparameterization of $\varphi(\nu, c)$ via `bratuParamCurve` for $\nu > 0$ and $c \ge 0$. -/
theorem burgersPhiFromC_eq_bratuParamCurve_sqrt {ν c : ℝ} (hν : 0 < ν) (hc : 0 ≤ c) :
    burgersPhiFromC ν c = (ν / 4) * bratuParamCurve (Real.sqrt (2 * c) / (2 * ν)) := by
  have hc_eq : c = 2 * ν ^ 2 * (Real.sqrt (2 * c) / (2 * ν)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by linarith)]; field_simp [hν.ne']
  conv_lhs => rw [hc_eq]
  exact burgersPhiFromC_eq_bratuParamCurve hν (div_nonneg (Real.sqrt_nonneg _) (by linarith))

/-- Critical mixed-BC Burgers turning-point flux $\varphi^*(\nu) = \frac{\nu}{4} C^*$. -/
def burgersCriticalPhi (ν : ℝ) : ℝ :=
  (ν / 4) * bratuCriticalC

/-- Critical mixed-BC Burgers parameter $c^*(\nu) = 2 \nu^2 (\omega^*)^2$. -/
def burgersCriticalC (ν : ℝ) : ℝ :=
  2 * ν ^ 2 * bratuCriticalOmega ^ 2

/-- Positivity of `burgersCriticalPhi ν` for $\nu > 0$. -/
theorem burgersCriticalPhi_pos {ν : ℝ} (hν : 0 < ν) : 0 < burgersCriticalPhi ν :=
  mul_pos (div_pos hν (by norm_num)) bratuCriticalC_pos

/-- Positivity of `burgersCriticalC ν` for $\nu > 0$. -/
theorem burgersCriticalC_pos {ν : ℝ} (hν : 0 < ν) : 0 < burgersCriticalC ν :=
  mul_pos (mul_pos (by norm_num) (pow_pos hν 2)) (pow_pos bratuCriticalOmega_pos 2)

/-- Value at the turning point: `burgersPhiFromC ν (burgersCriticalC ν) = burgersCriticalPhi ν`. -/
theorem burgersPhiFromC_burgersCriticalC {ν : ℝ} (hν : 0 < ν) :
    burgersPhiFromC ν (burgersCriticalC ν) = burgersCriticalPhi ν :=
  burgersPhiFromC_eq_bratuParamCurve hν bratuCriticalOmega_pos.le

/-- Global turning-point bound $\varphi(\nu, c) \le \varphi^*(\nu)$ for $\nu > 0$, $c \ge 0$. -/
theorem burgersPhiFromC_le_burgersCriticalPhi {ν c : ℝ} (hν : 0 < ν) (hc : 0 ≤ c) :
    burgersPhiFromC ν c ≤ burgersCriticalPhi ν := by
  rw [burgersPhiFromC_eq_bratuParamCurve_sqrt hν hc, burgersCriticalPhi]
  exact mul_le_mul_of_nonneg_left (bratuParamCurve_le_bratuCriticalC _) (by linarith)

private lemma burgersAnalyticSolMixed_strictMono_c {ν x : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ < c₂) :
    burgersAnalyticSolMixed ν c₁ x < burgersAnalyticSolMixed ν c₂ x := by
  rw [burgersAnalyticSolMixed_apply, burgersAnalyticSolMixed_apply]
  have ha₁ : 0 ≤ Real.sqrt (2 * c₁) := Real.sqrt_nonneg _
  have ha_lt : Real.sqrt (2 * c₁) < Real.sqrt (2 * c₂) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have ht_lt : Real.tanh (Real.sqrt (2 * c₁) / (2 * ν) * (1 - x)) <
      Real.tanh (Real.sqrt (2 * c₂) / (2 * ν) * (1 - x)) :=
    Real.tanh_strictMono (by gcongr)
  rcases eq_or_lt_of_le ha₁ with ha0 | ha_pos
  · rw [← ha0, zero_mul]
    have ha₂ : 0 < Real.sqrt (2 * c₂) := ha0 ▸ ha_lt
    have htan_pos : 0 < Real.tanh (Real.sqrt (2 * c₂) / (2 * ν) * (1 - x)) := by
      simpa using Real.tanh_strictMono (mul_pos (div_pos ha₂ (by linarith)) hx1)
    exact mul_pos ha₂ htan_pos
  · exact mul_lt_mul' ha_lt.le ht_lt
      (Real.tanh_nonneg (mul_nonneg (div_nonneg ha₁ (by linarith)) hx1.le)) (ha_pos.trans ha_lt)

private lemma c_eq_of_sqrt_div {ν c : ℝ} (hν : 0 < ν) (hc : 0 ≤ c) :
    c = 2 * ν ^ 2 * (Real.sqrt (2 * c) / (2 * ν)) ^ 2 := by
  rw [div_pow, Real.sq_sqrt (by linarith)]; field_simp [hν.ne']

/-- **Mixed-BC Viscous Burgers Bifurcation Multiplicity Theorem** (for $\nu > 0$): exact branch
multiplicity for $0 < \varphi < \varphi^*(\nu)$, $\varphi = \varphi^*(\nu)$, $\varphi = 0$, and
$\varphi \notin [0, \varphi^*(\nu)]$, with strict solution ordering on $[0, 1)$. -/
theorem burgers_mixed_multiplicity_theorem {ν : ℝ} (hν : 0 < ν) (φ : ℝ) :
    ((0 < φ ∧ φ < burgersCriticalPhi ν) →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < burgersCriticalC ν ∧ burgersCriticalC ν < c₂ ∧
        {c : ℝ | 0 < c ∧ burgersPhiFromC ν c = φ} = {c₁, c₂} ∧
        burgersAnalyticSolMixed ν c₁ 0 < burgersAnalyticSolMixed ν c₂ 0 ∧
        ∀ x ∈ Set.Ico (0 : ℝ) 1,
          burgersAnalyticSolMixed ν c₁ x < burgersAnalyticSolMixed ν c₂ x) ∧
    (φ = burgersCriticalPhi ν →
      {c : ℝ | 0 ≤ c ∧ burgersPhiFromC ν c = φ} = {burgersCriticalC ν}) ∧
    (φ = 0 →
      {c : ℝ | 0 ≤ c ∧ burgersPhiFromC ν c = φ} = {0}) ∧
    ((φ < 0 ∨ burgersCriticalPhi ν < φ) →
      {c : ℝ | 0 ≤ c ∧ burgersPhiFromC ν c = φ} = ∅) := by
  let C : ℝ := 4 * φ / ν
  have hC_mul : (ν / 4) * C = φ := by dsimp only [C]; field_simp [hν.ne']
  have hbratu := bratu_multiplicity_theorem C
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hφ_pos, hφ_lt⟩
    have hC_lt : C < bratuCriticalC := by
      rw [burgersCriticalPhi] at hφ_lt; dsimp only [C]; rw [div_lt_iff₀ hν]; linarith
    obtain ⟨ω₁, ω₂, hω₁_pos, hω₁_lt, hω₂_gt, hset, _, _⟩ :=
      hbratu.1 ⟨div_pos (mul_pos (by norm_num) hφ_pos) hν, hC_lt⟩
    have hm1 : bratuParamCurve ω₁ = C := by
      have h : ω₁ ∈ ({ω₁, ω₂} : Set ℝ) := Set.mem_insert _ _; rw [← hset] at h; exact h.2
    have hm2 : bratuParamCurve ω₂ = C := by
      have h : ω₂ ∈ ({ω₁, ω₂} : Set ℝ) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
      rw [← hset] at h; exact h.2
    let c₁ : ℝ := 2 * ν ^ 2 * ω₁ ^ 2
    let c₂ : ℝ := 2 * ν ^ 2 * ω₂ ^ 2
    have hc₁_pos : 0 < c₁ := by positivity
    have hc₁_lt : c₁ < burgersCriticalC ν := by
      have := pow_lt_pow_left₀ hω₁_lt hω₁_pos.le (by norm_num : 2 ≠ 0)
      dsimp only [c₁, burgersCriticalC]; nlinarith [sq_pos_of_pos hν]
    have hc₂_gt : burgersCriticalC ν < c₂ := by
      have := pow_lt_pow_left₀ hω₂_gt bratuCriticalOmega_pos.le (by norm_num : 2 ≠ 0)
      dsimp only [c₂, burgersCriticalC]; nlinarith [sq_pos_of_pos hν]
    refine ⟨c₁, c₂, hc₁_pos, hc₁_lt, hc₂_gt, ?_, ?_, ?_⟩
    · ext c
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hc_pos, hc_eq⟩
        let ω : ℝ := Real.sqrt (2 * c) / (2 * ν)
        have hφ_eq : bratuParamCurve ω = C := by
          rw [burgersPhiFromC_eq_bratuParamCurve_sqrt hν hc_pos.le] at hc_eq
          exact mul_left_cancel₀ (div_pos hν (by norm_num)).ne' (hc_eq.trans hC_mul.symm)
        have hmem : ω ∈ {ω : ℝ | 0 < ω ∧ bratuParamCurve ω = C} :=
          ⟨div_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith), hφ_eq⟩
        rw [hset] at hmem
        rcases hmem with h1 | h2
        · left; rw [c_eq_of_sqrt_div hν hc_pos.le]; exact congrArg (fun t ↦ 2 * ν ^ 2 * t ^ 2) h1
        · right; rw [c_eq_of_sqrt_div hν hc_pos.le]; exact congrArg (fun t ↦ 2 * ν ^ 2 * t ^ 2) h2
      · rintro (rfl | rfl)
        · exact ⟨hc₁_pos, by
            rw [burgersPhiFromC_eq_bratuParamCurve hν hω₁_pos.le, hm1, hC_mul]⟩
        · exact ⟨(burgersCriticalC_pos hν).trans hc₂_gt, by
            rw [burgersPhiFromC_eq_bratuParamCurve hν (bratuCriticalOmega_pos.trans hω₂_gt).le,
              hm2, hC_mul]⟩
    · exact burgersAnalyticSolMixed_strictMono_c hν (by norm_num) hc₁_pos.le (hc₁_lt.trans hc₂_gt)
    · exact fun x hx ↦
        burgersAnalyticSolMixed_strictMono_c hν hx hc₁_pos.le (hc₁_lt.trans hc₂_gt)
  · rintro rfl
    have hset := hbratu.2.1 (by dsimp only [C, burgersCriticalPhi]; field_simp [hν.ne'])
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hc_nonneg, hc_eq⟩ ↦ ?_, fun h ↦ h ▸ ⟨(burgersCriticalC_pos hν).le,
      burgersPhiFromC_burgersCriticalC hν⟩⟩
    rcases eq_or_lt_of_le hc_nonneg with rfl | hc_pos
    · exfalso; rw [burgersPhiFromC_apply, zero_div, zero_mul] at hc_eq
      exact (burgersCriticalPhi_pos hν).ne hc_eq
    · let ω : ℝ := Real.sqrt (2 * c) / (2 * ν)
      have hφ_eq : bratuParamCurve ω = C := by
        rw [burgersPhiFromC_eq_bratuParamCurve_sqrt hν hc_nonneg] at hc_eq
        exact mul_left_cancel₀ (div_pos hν (by norm_num)).ne' (hc_eq.trans hC_mul.symm)
      have hmem : ω ∈ {ω : ℝ | 0 < ω ∧ bratuParamCurve ω = C} :=
        ⟨div_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith), hφ_eq⟩
      rw [hset] at hmem
      have hω_eq : ω = bratuCriticalOmega := hmem
      rw [c_eq_of_sqrt_div hν hc_nonneg]
      exact congrArg (fun t ↦ 2 * ν ^ 2 * t ^ 2) hω_eq
  · rintro rfl
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hc_nonneg, hc_eq⟩ ↦ ?_, fun h ↦ by subst h; simp [burgersPhiFromC_apply]⟩
    rcases eq_or_lt_of_le hc_nonneg with rfl | hc_pos
    · rfl
    · exfalso; rw [burgersPhiFromC_apply] at hc_eq
      have hpos : 0 < c / ν * (Real.cosh (Real.sqrt (2 * c) / (2 * ν)))⁻¹ ^ 2 :=
        mul_pos (div_pos hc_pos hν) (pow_pos (inv_pos.mpr (Real.cosh_pos _)) 2)
      linarith
  · intro hφ
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hc_nonneg hc_eq
    rcases hφ with hneg | hgt
    · have : 0 ≤ burgersPhiFromC ν c := by rw [burgersPhiFromC_apply]; positivity
      linarith
    · linarith [burgersPhiFromC_le_burgersCriticalPhi hν hc_nonneg]

end ViscousBurgersSteadyStates

/-! ### 2. Viscous Burgers Eigenvalue Problem, Rayleigh Quotient, and Linearization -/

section ViscousBurgersLinearStability

/-- Pointwise eigenvalue residual $\nu v''(x) - u(x) v'(x) - u'(x) v(x) - \lambda v(x)$ for
the 1D viscous Burgers linear stability problem. -/
def burgersEigenResidual (ν : ℝ) (u v : ℝ → ℝ) (lam x : ℝ) : ℝ :=
  ν * deriv (deriv v) x - u x * deriv v x - deriv u x * v x - lam * v x

/-- Definitional expansion of `burgersEigenResidual`. -/
theorem burgersEigenResidual_def (ν : ℝ) (u v : ℝ → ℝ) (lam : ℝ) :
    burgersEigenResidual ν u v lam =
      fun x ↦ ν * deriv (deriv v) x - u x * deriv v x - deriv u x * v x - lam * v x := rfl

/-- Pointwise evaluation of `burgersEigenResidual`. -/
@[simp, grind =]
theorem burgersEigenResidual_apply (ν : ℝ) (u v : ℝ → ℝ) (lam x : ℝ) :
    burgersEigenResidual ν u v lam x =
      ν * deriv (deriv v) x - u x * deriv v x - deriv u x * v x - lam * v x := rfl

/-- Rayleigh quotient $\langle \nu v'' - u v' - u' v, v \rangle / \langle v, v \rangle$ on
$[0, 1]$. -/
def burgersRayleighQuotient (ν : ℝ) (u v : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1,
      (ν * deriv (deriv v) x - u x * deriv v x - deriv u x * v x) * v x) /
    (∫ x in (0 : ℝ)..1, v x ^ 2)

/-- Definitional expansion of `burgersRayleighQuotient`. -/
theorem burgersRayleighQuotient_def (ν : ℝ) (u v : ℝ → ℝ) :
    burgersRayleighQuotient ν u v =
      (∫ x in (0 : ℝ)..1,
          (ν * deriv (deriv v) x - u x * deriv v x - deriv u x * v x) * v x) /
        (∫ x in (0 : ℝ)..1, v x ^ 2) := rfl

/-- Variational compatibility: any eigenpair $(v, \lambda)$ solving
$\nu v'' - u v' - u' v = \lambda v$ on $[0, 1]$ with $0 < \int_0^1 v^2\,dx$ satisfies
`burgersRayleighQuotient ν u v = lam`. -/
theorem burgersRayleighQuotient_eq_of_eigenfunction {ν : ℝ} {u v : ℝ → ℝ} {lam : ℝ}
    (heig : ∀ x ∈ Set.Icc (0 : ℝ) 1, burgersEigenResidual ν u v lam x = 0)
    (hnorm : 0 < ∫ x in (0 : ℝ)..1, v x ^ 2) :
    burgersRayleighQuotient ν u v = lam := by
  rw [burgersRayleighQuotient_def]
  have hcongr : (∫ x in (0 : ℝ)..1,
        (ν * deriv (deriv v) x - u x * deriv v x - deriv u x * v x) * v x) =
      ∫ x in (0 : ℝ)..1, lam * v x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [sub_eq_zero.mp (heig x hx)]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, mul_div_cancel_right₀ _ hnorm.ne']

/-- Linearized 1D viscous Burgers residual $\nu w_{xx} - u w_x - u_x w - w_t$. -/
def burgersLinearizedResidual (ν : ℝ) (u : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ν * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x -
    u x * deriv (fun y ↦ w y t) x - deriv u x * w x t - deriv (fun s ↦ w x s) t

/-- Pointwise evaluation of `burgersLinearizedResidual`. -/
@[simp, grind =]
theorem burgersLinearizedResidual_apply (ν : ℝ) (u : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    burgersLinearizedResidual ν u w x t =
      ν * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x -
        u x * deriv (fun y ↦ w y t) x - deriv u x * w x t - deriv (fun s ↦ w x s) t := rfl

/-- First variation of `TauCeti.PDE.viscousBurgersSpatialOp` along $u + \varepsilon v$ at
$\varepsilon = 0$. -/
theorem hasDerivAt_viscousBurgersSpatialOp_linearization {ν : ℝ} {u v : ℝ → ℝ} {x : ℝ}
    (hu₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) (hu₂ : DifferentiableAt ℝ (deriv u) x)
    (hv₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y) (hv₂ : DifferentiableAt ℝ (deriv v) x) :
    HasDerivAt (fun ε : ℝ ↦ TauCeti.PDE.viscousBurgersSpatialOp ν (fun y ↦ u y + ε * v y) x)
      (ν * deriv (deriv v) x - u x * deriv v x - deriv u x * v x) 0 := by
  have h1 : ∀ ε : ℝ, deriv (fun y ↦ u y + ε * v y) x = deriv u x + ε * deriv v x := fun ε ↦ by
    rw [deriv_fun_add hu₁.self_of_nhds (hv₁.self_of_nhds.const_mul ε),
      deriv_const_mul ε hv₁.self_of_nhds]
  have h2 : ∀ ε : ℝ,
      deriv (deriv (fun y ↦ u y + ε * v y)) x = deriv (deriv u) x + ε * deriv (deriv v) x :=
    fun ε ↦ by
      have heq : deriv (fun y ↦ u y + ε * v y) =ᶠ[𝓝 x] fun y ↦ deriv u y + ε * deriv v y := by
        filter_upwards [hu₁, hv₁] with y hyu hyv
        rw [deriv_fun_add hyu (hyv.const_mul ε), deriv_const_mul ε hyv]
      rw [heq.deriv_eq, deriv_fun_add hu₂ (hv₂.const_mul ε), deriv_const_mul ε hv₂]
  have hfun : (fun ε : ℝ ↦ TauCeti.PDE.viscousBurgersSpatialOp ν (fun y ↦ u y + ε * v y) x) =
      fun ε ↦ ν * (deriv (deriv u) x + ε * deriv (deriv v) x) -
        (u x + ε * v x) * (deriv u x + ε * deriv v x) := by
    ext ε; rw [TauCeti.PDE.viscousBurgersSpatialOp_apply, h1 ε, h2 ε]
  rw [hfun]
  have hd_diff := (((hasDerivAt_id (0 : ℝ)).mul_const (deriv (deriv v) x)).const_add
    (deriv (deriv u) x)).const_mul ν
  have ha := ((hasDerivAt_id (0 : ℝ)).mul_const (v x)).const_add (u x)
  have hb := ((hasDerivAt_id (0 : ℝ)).mul_const (deriv v x)).const_add (deriv u x)
  exact (hd_diff.sub (ha.mul hb)).congr_deriv (by simp; ring)

/-- First variation of `TauCeti.PDE.viscousBurgersResidual` along $u + \varepsilon w$ at
$\varepsilon = 0$. -/
theorem hasDerivAt_viscousBurgersResidual_linearization {ν : ℝ} {u : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) (hu₂ : DifferentiableAt ℝ (deriv u) x)
    (hw₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ w z t) y)
    (hw₂ : DifferentiableAt ℝ (deriv (fun z ↦ w z t)) x)
    (hwt : DifferentiableAt ℝ (fun s ↦ w x s) t) :
    HasDerivAt (fun ε : ℝ ↦ TauCeti.PDE.viscousBurgersResidual ν (fun y s ↦ u y + ε * w y s) x t)
      (-burgersLinearizedResidual ν u w x t) 0 := by
  have hfun : (fun ε : ℝ ↦ TauCeti.PDE.viscousBurgersResidual ν (fun y s ↦ u y + ε * w y s) x t) =
      fun ε ↦ ε * deriv (fun s ↦ w x s) t -
        TauCeti.PDE.viscousBurgersSpatialOp ν (fun y ↦ u y + ε * w y t) x := by
    ext ε
    rw [TauCeti.PDE.viscousBurgersResidual_apply, TauCeti.PDE.viscousBurgersSpatialOp_apply,
      deriv_const_add, deriv_const_mul ε hwt]
    ring
  rw [hfun]
  have hdt := (hasDerivAt_id (0 : ℝ)).mul_const (deriv (fun s ↦ w x s) t)
  have hds := hasDerivAt_viscousBurgersSpatialOp_linearization (ν := ν) hu₁ hu₂ hw₁ hw₂
  exact (hdt.sub hds).congr_deriv (by rw [burgersLinearizedResidual_apply]; simp)

/-- Exponential-mode separation of variables for Burgers linear stability. -/
theorem burgersLinearizedResidual_exp_ansatz (ν : ℝ) (u v : ℝ → ℝ) (lam x t : ℝ) :
    burgersLinearizedResidual ν u (fun y s ↦ Real.exp (lam * s) * v y) x t =
      Real.exp (lam * t) * burgersEigenResidual ν u v lam x := by
  rw [burgersLinearizedResidual_apply, burgersEigenResidual_apply]
  have hx1 : deriv (fun y ↦ Real.exp (lam * t) * v y) =
      fun y ↦ Real.exp (lam * t) * deriv v y :=
    funext fun y ↦ deriv_const_mul_field (Real.exp (lam * t))
  have hx2 : deriv (fun y ↦ deriv (fun z ↦ Real.exp (lam * t) * v z) y) x =
      Real.exp (lam * t) * deriv (deriv v) x := by
    rw [hx1, deriv_const_mul_field]
  rw [hx2, hx1, (hasDerivAt_exp_mul_const' lam (v x) t).deriv]
  ring

/-- Vanishing equivalence for the Burgers exponential ansatz $w(x, t) = e^{\lambda t} v(x)$. -/
theorem burgersLinearizedResidual_exp_ansatz_eq_zero_iff (ν : ℝ) (u v : ℝ → ℝ) (lam x t : ℝ) :
    burgersLinearizedResidual ν u (fun y s ↦ Real.exp (lam * s) * v y) x t = 0 ↔
      burgersEigenResidual ν u v lam x = 0 := by
  rw [burgersLinearizedResidual_exp_ansatz, mul_eq_zero]
  simp [(Real.exp_pos (lam * t)).ne']

end ViscousBurgersLinearStability

end Papers.arxiv_2407_19707
