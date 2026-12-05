module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tianchi Yu, Jingwei Qiu, Jiang Yang, Ivan Oseledets, "Sinc Kolmogorov-Arnold network and its
application for solving PDEs with singularities", arXiv:2410.04096 (v1),
https://arxiv.org/abs/2410.04096, DOI: https://doi.org/10.1016/j.neunet.2026.109033. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2410_04096/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2410_04096.PINNLoss

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Partial and Ordinary Differential Equation Benchmarks (`arXiv:2410.04096v1`, §3.2.1 & Appendix B)

This module formalizes all 7 ordinary and partial differential equation benchmarks in Section 3.2.1
and Appendix B of Tianchi Yu, Jingwei Qiu, Jiang Yang, and Ivan Oseledets, *Sinc Kolmogorov-Arnold
network and its application for solving PDEs with singularities* (`arXiv:2410.04096v1`), and
instantiates the PINN formulation `IsTimeDependentPDESolution` / `pinnTotalLoss` /
`isMinOn_pinnTotalLoss_of_exact` on concrete exact solutions:

1. **Boundary-layer ODE (`\label{eq: bl}`, Section 3.2.1)**: `boundaryLayerSol` solving
   `u_xx / ε + u_x = 0` for all `ε ≠ 0`, plus its stationary `IsTimeIndependentPDESolution`
   bridge.
2. **Perturbed BVP (Appendix B.2)**: `perturbedBVPSol` solving `ε u_xx - u_x = -1`.
3. **Nonlinear singular BVP (Appendix B.3)**: `nonlinearBVPSol` solving
   `-u_xx + u_x / x + u / x^2 = rhs(x)` on `x > 0` with boundary conditions `u(0) - 2 u_x(0) = 1`
   and `3 u(1) + u_x(1) = 9`, together with `derivWithin` boundary conditions on `[0, 1]`.
4. **Viscous Burgers' equation (`\label{eq:burgers}`, Appendix B.4)**: `burgersSol` solving
   `∂_t u + u ∂_x u - ν ∂_xx u = 0` and instantiating `IsTimeDependentPDESolution` and
   `isMinOn_pinnTotalLoss_of_exact`.
5. **Time-dependent nonlinear transport (`\label{eq:tnonlinear}`, Appendix B.5)**: `tNonlinearSol`
   solving `u_t = ((x + 2) / (t + 1)) u_x` with initial and Dirichlet boundary conditions.
6. **Convection-diffusion (`\label{eq:cd}`, Appendix B.6)**: `convectionDiffusionSol` solving
   `u_t + a u_x - ε u_xx = 0` with multi-frequency initial condition and spatial period-`2`
   periodicity `u(x + 2, t) = u(x, t)`.
7. **2D boundary layer (`\label{eq:bl2d}`, Appendix B.7)**: `boundaryLayer2DSol` solving
   `u_xx / α₁ + u_x + u_yy / α₂ + u_y = 0`.
8. **2D Navier–Stokes Taylor–Green vortex (Appendix B.8)**: `taylorGreenU`, `taylorGreenV`,
   `taylorGreenPCorr`, `taylorGreenPPrinted`: divergence-free and momentum identities for
   `taylorGreenPCorr`, together with an interior counterexample
   `taylorGreen_yMomentum_printed_counterexample` on `(1 / 2, π / 12, 1 / 2) ∈ (0, 1)^2 × (0, 1)`
   refuting the printed pressure formula `p = -(cos(2x) + sin(2y)) exp(-4 ν t) / 4`.

## Main declarations

* `Papers.arxiv_2410_04096.boundaryLayerSol`, `boundaryLayerSol_ode`,
  `boundaryLayerSol_isTimeIndependentPDESolution`.
* `Papers.arxiv_2410_04096.perturbedBVPSol`, `perturbedBVPSol_ode`.
* `Papers.arxiv_2410_04096.nonlinearBVPSol`, `nonlinearBVPSol_ode`, `nonlinearBVPSol_bc0`,
  `nonlinearBVPSol_bc1`, `nonlinearBVPSol_bc_within`.
* `Papers.arxiv_2410_04096.burgersSol`, `burgersSol_pde`,
  `burgersSol_isTimeDependentPDESolution`, `burgersSol_pinn_min`.
* `Papers.arxiv_2410_04096.tNonlinearSol`, `tNonlinearSol_pde`, `tNonlinearSol_ic_bc`.
* `Papers.arxiv_2410_04096.convectionDiffusionSol`, `convectionDiffusionSol_pde`,
  `convectionDiffusionSol_ic`, `convectionDiffusionSol_periodic`.
* `Papers.arxiv_2410_04096.boundaryLayer2DSol`, `boundaryLayer2DSol_pde`.
* `Papers.arxiv_2410_04096.taylorGreenU`, `taylorGreenV`, `taylorGreenPCorr`,
  `taylorGreenPPrinted`, `taylorGreen_incompressible`, `taylorGreen_xMomentum`,
  `taylorGreen_yMomentum_corr`, `taylorGreen_yMomentum_printed_counterexample`.

## Source correspondence

`main/experiments.tex` and
`main/appendix.tex`:
* `\label{eq: bl}`: `boundaryLayerSol`, `boundaryLayerSol_ode`.
* `\label{Appendix: details of pde}`: `perturbedBVPSol`, `nonlinearBVPSol`, `burgersSol`,
  `tNonlinearSol`, `convectionDiffusionSol`, `boundaryLayer2DSol`, `taylorGreenU`,
  `taylorGreenV`,
  `taylorGreenPCorr`, `taylorGreenPPrinted`.

## Formalization Notes

See `README.md#formalization-notes` Item 2: Appendix B.2.2 prints the Taylor–Green pressure as
`p = -(cos(2x) + sin(2y)) exp(-4 ν t) / 4`, which satisfies the `x`-momentum equation but fails the
`y`-momentum equation throughout the interior `(0, 1)^2 × (0, 1)` (witnessed explicitly at
`(x, y, t) = (1 / 2, π / 12, 1 / 2)`); replacing `sin(2y)` by `cos(2y)` (`taylorGreenPCorr`)
satisfies incompressibility and both momentum equations globally.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace Papers.arxiv_2410_04096

/-! ### 1. 1D ODE Benchmarks (Section 3.2.1 & Appendices B.1–B.3) -/

/-- Exact solution $u(x) = \exp(-\varepsilon x)$ of the boundary-layer ODE `\label{eq: bl}`:
$u_{xx} / \varepsilon + u_x = 0$ on $[0, 1]$. -/
noncomputable def boundaryLayerSol (ε x : ℝ) : ℝ :=
  Real.exp (-ε * x)

/-- Defining formula for `boundaryLayerSol`. -/
theorem boundaryLayerSol_def (ε x : ℝ) : boundaryLayerSol ε x = Real.exp (-ε * x) := rfl

private lemma hasDerivAt_boundaryLayerSol (ε x : ℝ) :
    HasDerivAt (boundaryLayerSol ε) (-ε * Real.exp (-ε * x)) x := by
  have hfun : boundaryLayerSol ε = fun t : ℝ ↦ Real.exp (-ε * t) := rfl
  rw [hfun]
  have harg : HasDerivAt (fun t : ℝ ↦ -ε * t) (-ε) x := by
    simpa using (hasDerivAt_id x).const_mul (-ε)
  exact harg.exp.congr_deriv (by ring)

/-- Exact ODE identity `u_xx / ε + u_x = 0` for `boundaryLayerSol` (`ε ≠ 0`). -/
theorem boundaryLayerSol_ode {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    deriv (deriv (boundaryLayerSol ε)) x / ε + deriv (boundaryLayerSol ε) x = 0 := by
  have hderiv1 : deriv (boundaryLayerSol ε) = fun t : ℝ ↦ -ε * Real.exp (-ε * t) :=
    funext fun t ↦ (hasDerivAt_boundaryLayerSol ε t).deriv
  have hderiv2 : HasDerivAt (deriv (boundaryLayerSol ε)) (ε ^ 2 * Real.exp (-ε * x)) x := by
    rw [hderiv1]
    exact ((hasDerivAt_boundaryLayerSol ε x).const_mul (-ε)).congr_deriv (by ring)
  rw [hderiv2.deriv, (hasDerivAt_boundaryLayerSol ε x).deriv]
  calc ε ^ 2 * Real.exp (-ε * x) / ε + -ε * Real.exp (-ε * x)
      = (ε / ε) * (ε * Real.exp (-ε * x)) - ε * Real.exp (-ε * x) := by ring
    _ = 1 * (ε * Real.exp (-ε * x)) - ε * Real.exp (-ε * x) := by rw [div_self hε]
    _ = 0 := by ring

/-- `boundaryLayerSol` satisfies `IsTimeIndependentPDESolution` for the boundary-layer operator
`N_op u x = deriv (deriv (fun t ↦ u (fun _ ↦ t) 0)) (x 0) / ε + ...` with Dirichlet boundary
values matching `exp(-ε x)` on `frontier (Icc 0 1)`. -/
theorem boundaryLayerSol_isTimeIndependentPDESolution {ε : ℝ} (hε : ε ≠ 0) :
    let u₀ : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ ↦ boundaryLayerSol ε (x 0)
    let N₀ : ((Fin 1 → ℝ) → Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 1 → ℝ := fun v x _ ↦
      deriv (deriv (fun s ↦ v (fun _ ↦ s) 0)) (x 0) / ε +
        deriv (fun s ↦ v (fun _ ↦ s) 0) (x 0)
    let B₀ : ((Fin 1 → ℝ) → Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 1 → ℝ := fun v x _ ↦
      v x 0 - boundaryLayerSol ε (x 0)
    IsTimeIndependentPDESolution N₀ B₀ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 1} u₀ := by
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · ext _; exact boundaryLayerSol_ode hε (x 0)
  · ext _; simp

/-- Exact solution $u(x) = 1 + x + \frac{\mathrm{e}^{x/\varepsilon} - 1}{\mathrm{e}^{1/\varepsilon}
- 1}$ of the singularly perturbed boundary value problem (Appendix B.2):
$\varepsilon u_{xx} - u_x = -1$ on $[-1, 1]$. -/
noncomputable def perturbedBVPSol (ε x : ℝ) : ℝ :=
  1 + x + (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1)

/-- Defining formula for `perturbedBVPSol`. -/
theorem perturbedBVPSol_def (ε x : ℝ) :
    perturbedBVPSol ε x = 1 + x + (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1) := rfl

private lemma hasDerivAt_perturbedBVPSol (ε x : ℝ) :
    HasDerivAt (perturbedBVPSol ε)
      (1 + (Real.exp (x / ε) / ε) / (Real.exp (1 / ε) - 1)) x := by
  have hfun : perturbedBVPSol ε =
      fun t : ℝ ↦ 1 + t + (Real.exp (t / ε) - 1) / (Real.exp (1 / ε) - 1) := rfl
  rw [hfun]
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t / ε)) (Real.exp (x / ε) * (1 / ε)) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const ε).exp
  have hquot : HasDerivAt (fun t : ℝ ↦ (Real.exp (t / ε) - 1) / (Real.exp (1 / ε) - 1))
      ((Real.exp (x / ε) / ε) / (Real.exp (1 / ε) - 1)) x :=
    ((hexp.sub_const 1).div_const (Real.exp (1 / ε) - 1)).congr_deriv (by ring)
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t) 1 x :=
    ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
  exact hlin.add hquot

/-- Exact ODE identity `ε u_xx - u_x = -1` for `perturbedBVPSol` (`ε ≠ 0`). -/
theorem perturbedBVPSol_ode {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    ε * deriv (deriv (perturbedBVPSol ε)) x - deriv (perturbedBVPSol ε) x = -1 := by
  set D : ℝ := Real.exp (1 / ε) - 1
  have hD : D ≠ 0 := by
    dsimp only [D]
    exact sub_ne_zero.mpr (ne_of_apply_ne Real.log (by
      rw [Real.log_exp, Real.log_one]
      exact div_ne_zero one_ne_zero hε))
  have hderiv1 : deriv (perturbedBVPSol ε) =
      fun t : ℝ ↦ 1 + (Real.exp (t / ε) / ε) / D :=
    funext fun t ↦ (hasDerivAt_perturbedBVPSol ε t).deriv
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t / ε)) (Real.exp (x / ε) * (1 / ε)) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const ε).exp
  have hderiv2 : HasDerivAt (deriv (perturbedBVPSol ε))
      ((Real.exp (x / ε) / ε ^ 2) / D) x := by
    rw [hderiv1]
    exact ((hasDerivAt_const x (1 : ℝ)).add ((hexp.div_const ε).div_const D)).congr_deriv
      (by ring)
  rw [hderiv2.deriv, (hasDerivAt_perturbedBVPSol ε x).deriv]
  dsimp only [D]
  field_simp [hε, hD]
  ring

/-- Exact solution $u(x) = x^{5/2}(1 - x)^2 + x^3 + 1$ of the singular nonlinear boundary value
problem (Appendix B.3):
$-u_{xx} + \frac{u_x}{x} + \frac{u}{x^2} = \frac{(-41 x^2 + 34 x - 1)\sqrt{x}}{4} - 2 x +
\frac{1}{x^2}$ with boundary conditions $u(0) - 2 u_x(0) = 1$ and $3 u(1) + u_x(1) = 9$. -/
noncomputable def nonlinearBVPSol (x : ℝ) : ℝ :=
  x ^ (5 / 2 : ℝ) * (1 - x) ^ 2 + x ^ 3 + 1

/-- Defining formula for `nonlinearBVPSol`. -/
theorem nonlinearBVPSol_def (x : ℝ) :
    nonlinearBVPSol x = x ^ (5 / 2 : ℝ) * (1 - x) ^ 2 + x ^ 3 + 1 := rfl

private lemma hasDerivAt_nonlinearBVPSol (x : ℝ) :
    HasDerivAt nonlinearBVPSol
      ((5 / 2 : ℝ) * x ^ (3 / 2 : ℝ) * (1 - x) ^ 2 -
        2 * x ^ (5 / 2 : ℝ) * (1 - x) + 3 * x ^ 2) x := by
  have hfun : nonlinearBVPSol = fun t : ℝ ↦ t ^ (5 / 2 : ℝ) * (1 - t) ^ 2 + t ^ 3 + 1 := rfl
  rw [hfun]
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (5 / 2 : ℝ)) ((5 / 2 : ℝ) * x ^ (3 / 2 : ℝ)) x := by
    have h := Real.hasDerivAt_rpow_const (x := x) (p := (5 / 2 : ℝ)) (Or.inr (by norm_num))
    rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] at h
    exact h
  have h1mx_lin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have h1mx : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - x) * (-1)) x := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (1 - t) * (1 - t)) (-1 * (1 - x) + (1 - x) * -1) x :=
      h1mx_lin.mul h1mx_lin
    have hfun2 : (fun t : ℝ ↦ (1 - t) ^ 2) = fun t : ℝ ↦ (1 - t) * (1 - t) := by
      ext t; ring
    rw [hfun2]
    exact hmul.congr_deriv (by ring)
  have hprod := hrpow.mul h1mx
  have hcub : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (t * t) * t)
        ((1 * x + x * 1) * x + x * x * 1) x :=
      ((hasDerivAt_id x).mul (hasDerivAt_id x)).mul (hasDerivAt_id x)
    have hfun3 : (fun t : ℝ ↦ t ^ 3) = fun t : ℝ ↦ (t * t) * t := by
      ext t; ring
    rw [hfun3]
    exact hmul.congr_deriv (by ring)
  exact ((hprod.add hcub).add_const (1 : ℝ)).congr_deriv (by ring)

/-- Boundary condition $u(0) - 2 u_x(0) = 1$ for `nonlinearBVPSol`. -/
theorem nonlinearBVPSol_bc0 :
    nonlinearBVPSol 0 - 2 * deriv nonlinearBVPSol 0 = 1 := by
  have h0 : nonlinearBVPSol 0 = 1 := by
    rw [nonlinearBVPSol_def, Real.zero_rpow (by norm_num)]
    norm_num
  have hd0 : deriv nonlinearBVPSol 0 = 0 := by
    rw [(hasDerivAt_nonlinearBVPSol 0).deriv, Real.zero_rpow (by norm_num),
      Real.zero_rpow (by norm_num)]
    norm_num
  rw [h0, hd0]
  norm_num

/-- Boundary condition $3 u(1) + u_x(1) = 9$ for `nonlinearBVPSol`. -/
theorem nonlinearBVPSol_bc1 :
    3 * nonlinearBVPSol 1 + deriv nonlinearBVPSol 1 = 9 := by
  have h1 : nonlinearBVPSol 1 = 2 := by
    rw [nonlinearBVPSol_def]
    norm_num
  have hd1 : deriv nonlinearBVPSol 1 = 3 := by
    rw [(hasDerivAt_nonlinearBVPSol 1).deriv]
    norm_num
  rw [h1, hd1]
  norm_num

/-- One-sided `[0, 1]` boundary-derivative formulation `derivWithin nonlinearBVPSol (Set.Icc 0 1)`
matching `u(0) - 2 u_x(0) = 1` and `3 u(1) + u_x(1) = 9`. -/
theorem nonlinearBVPSol_bc_within :
    nonlinearBVPSol 0 - 2 * derivWithin nonlinearBVPSol (Set.Icc 0 1) 0 = 1 ∧
      3 * nonlinearBVPSol 1 + derivWithin nonlinearBVPSol (Set.Icc 0 1) 1 = 9 := by
  have hdw0 : derivWithin nonlinearBVPSol (Set.Icc 0 1) 0 = deriv nonlinearBVPSol 0 := by
    rw [(hasDerivAt_nonlinearBVPSol 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 0 ⟨le_rfl, zero_le_one⟩),
      (hasDerivAt_nonlinearBVPSol 0).deriv]
  have hdw1 : derivWithin nonlinearBVPSol (Set.Icc 0 1) 1 = deriv nonlinearBVPSol 1 := by
    rw [(hasDerivAt_nonlinearBVPSol 1).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 1 ⟨zero_le_one, le_rfl⟩),
      (hasDerivAt_nonlinearBVPSol 1).deriv]
  rw [hdw0, hdw1]
  exact ⟨nonlinearBVPSol_bc0, nonlinearBVPSol_bc1⟩

/-- Exact interior ODE identity on `x > 0` for `nonlinearBVPSol` (Appendix B.3). -/
theorem nonlinearBVPSol_ode {x : ℝ} (hx : 0 < x) :
    -deriv (deriv nonlinearBVPSol) x + deriv nonlinearBVPSol x / x + nonlinearBVPSol x / x ^ 2 =
      ((-41 * x ^ 2 + 34 * x - 1) * Real.sqrt x) / 4 - 2 * x + 1 / x ^ 2 := by
  have hderiv1 : deriv nonlinearBVPSol = fun t : ℝ ↦
      (5 / 2 : ℝ) * t ^ (3 / 2 : ℝ) * (1 - t) ^ 2 -
        2 * t ^ (5 / 2 : ℝ) * (1 - t) + 3 * t ^ 2 :=
    funext fun t ↦ (hasDerivAt_nonlinearBVPSol t).deriv
  have hr32 : HasDerivAt (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) x := by
    have h := Real.hasDerivAt_rpow_const (x := x) (p := (3 / 2 : ℝ)) (Or.inr (by norm_num))
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h
    exact h
  have hr52 : HasDerivAt (fun t : ℝ ↦ t ^ (5 / 2 : ℝ)) ((5 / 2 : ℝ) * x ^ (3 / 2 : ℝ)) x := by
    have h := Real.hasDerivAt_rpow_const (x := x) (p := (5 / 2 : ℝ)) (Or.inr (by norm_num))
    rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] at h
    exact h
  have h1mx1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have h1mx2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - x)) x := by
    have hmul := h1mx1.mul h1mx1
    have hfun2 : (fun t : ℝ ↦ (1 - t) ^ 2) = fun t : ℝ ↦ (1 - t) * (1 - t) := by
      ext t; ring
    rw [hfun2]
    exact hmul.congr_deriv (by ring)
  have ht1 := (hr32.const_mul (5 / 2 : ℝ)).mul h1mx2
  have ht2 := (hr52.const_mul (2 : ℝ)).mul h1mx1
  have ht3 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * x) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      have hmul := (hasDerivAt_id' x).mul (hasDerivAt_id' x)
      have hfun2 : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ t * t := by ext t; ring
      rw [hfun2]
      exact hmul.congr_deriv (by ring)
    exact (hsq.const_mul (3 : ℝ)).congr_deriv (by ring)
  have hderiv2 : HasDerivAt (deriv nonlinearBVPSol)
      (((15 / 4 : ℝ) * x ^ (1 / 2 : ℝ) * (1 - x) ^ 2 -
        5 * x ^ (3 / 2 : ℝ) * (1 - x)) -
        (5 * x ^ (3 / 2 : ℝ) * (1 - x) - 2 * x ^ (5 / 2 : ℝ)) + 6 * x) x := by
    rw [hderiv1]
    exact ((ht1.sub ht2).add ht3).congr_deriv (by ring)
  rw [hderiv2.deriv, (hasDerivAt_nonlinearBVPSol x).deriv, nonlinearBVPSol_def]
  have hx12 : x ^ (1 / 2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  have hx32 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one, hx12]
  have hx52 : x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_two, hx12]
  rw [hx12, hx32, hx52]
  field_simp [hx.ne']
  ring

/-! ### 2. Time-Dependent 1D PDE Benchmarks (Appendices B.4–B.6) -/

/-- Exact traveling-kink solution
$u(x, t) = \frac{a}{2} - \frac{a}{2} \tanh\!\left(\frac{a (x - a t / 2)}{4 \nu}\right)$
of the viscous Burgers' equation `\label{eq:burgers}`:
$\partial_t u + u \partial_x u - \nu \partial_{xx} u = 0$. -/
noncomputable def burgersSol (a ν x t : ℝ) : ℝ :=
  a / 2 - a * Real.tanh (a * (x - a * t / 2) / (4 * ν)) / 2

/-- Defining formula for `burgersSol`. -/
theorem burgersSol_def (a ν x t : ℝ) :
    burgersSol a ν x t = a / 2 - a * Real.tanh (a * (x - a * t / 2) / (4 * ν)) / 2 := rfl

private lemma hasDerivAt_tanh (z : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh z ^ 2) z := by
  have hfun : Real.tanh = fun u : ℝ ↦ Real.sinh u / Real.cosh u :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hcosh : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  refine ((Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) hcosh).congr_deriv ?_
  change (Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / Real.cosh z ^ 2 =
    1 - (Real.sinh z / Real.cosh z) ^ 2
  field_simp [hcosh]

/-- Exact PDE identity $\partial_t u + u \partial_x u - \nu \partial_{xx} u = 0$ for
`burgersSol` (`ν ≠ 0`, Appendix B.4). -/
theorem burgersSol_pde (a : ℝ) {ν : ℝ} (hν : ν ≠ 0) (x t : ℝ) :
    deriv (fun τ ↦ burgersSol a ν x τ) t +
      burgersSol a ν x t * deriv (fun ξ ↦ burgersSol a ν ξ t) x -
      ν * deriv (fun ξ ↦ deriv (fun ζ ↦ burgersSol a ν ζ t) ξ) x = 0 := by
  let θ : ℝ → ℝ → ℝ := fun ξ τ ↦ a * (ξ - a * τ / 2) / (4 * ν)
  have hθ_t : HasDerivAt (fun τ ↦ θ x τ) (-a ^ 2 / (8 * ν)) t :=
    ((((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul a |>.div_const 2)).const_mul
      a).div_const (4 * ν)).congr_deriv (by ring)
  have hθ_x : ∀ ξ : ℝ, HasDerivAt (fun ζ ↦ θ ζ t) (a / (4 * ν)) ξ := fun ξ ↦
    ((((hasDerivAt_id ξ).sub_const (a * t / 2)).const_mul a).div_const (4 * ν)).congr_deriv
      (by ring)
  have hut : HasDerivAt (fun τ ↦ burgersSol a ν x τ)
      (-(a / 2) * (1 - Real.tanh (θ x t) ^ 2) * (-a ^ 2 / (8 * ν))) t := by
    have hfun : (fun τ ↦ burgersSol a ν x τ) =
        fun τ ↦ a / 2 - (a / 2) * Real.tanh (θ x τ) := by
      ext τ; rw [burgersSol_def]; dsimp only [θ]; ring
    rw [hfun]
    exact ((hasDerivAt_const t (a / 2)).sub
      (((hasDerivAt_tanh (θ x t)).comp t hθ_t).const_mul (a / 2))).congr_deriv (by ring)
  have hux : ∀ ξ : ℝ, HasDerivAt (fun ζ ↦ burgersSol a ν ζ t)
      (-(a / 2) * (1 - Real.tanh (θ ξ t) ^ 2) * (a / (4 * ν))) ξ := by
    intro ξ
    have hfun : (fun ζ ↦ burgersSol a ν ζ t) =
        fun ζ ↦ a / 2 - (a / 2) * Real.tanh (θ ζ t) := by
      ext ζ; rw [burgersSol_def]; dsimp only [θ]; ring
    rw [hfun]
    exact ((hasDerivAt_const ξ (a / 2)).sub
      (((hasDerivAt_tanh (θ ξ t)).comp ξ (hθ_x ξ)).const_mul (a / 2))).congr_deriv (by ring)
  have hux_fn : (fun ξ ↦ deriv (fun ζ ↦ burgersSol a ν ζ t) ξ) =
      fun ξ ↦ -(a ^ 2 / (8 * ν)) * (1 - Real.tanh (θ ξ t) ^ 2) := by
    ext ξ
    rw [(hux ξ).deriv]
    ring
  have huxx : HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ burgersSol a ν ζ t) ξ)
      (-(a ^ 2 / (8 * ν)) * (-2 * Real.tanh (θ x t) *
        (1 - Real.tanh (θ x t) ^ 2) * (a / (4 * ν)))) x := by
    rw [hux_fn]
    have htan : HasDerivAt (fun ξ ↦ Real.tanh (θ ξ t))
        ((1 - Real.tanh (θ x t) ^ 2) * (a / (4 * ν))) x := by
      change HasDerivAt (Real.tanh ∘ fun ξ ↦ θ ξ t) _ x
      exact (hasDerivAt_tanh (θ x t)).comp x (hθ_x x)
    have htan2 : HasDerivAt (fun ξ ↦ Real.tanh (θ ξ t) ^ 2)
        (2 * Real.tanh (θ x t) * ((1 - Real.tanh (θ x t) ^ 2) * (a / (4 * ν)))) x := by
      have hmul := htan.mul htan
      have hfun2 : (fun ξ ↦ Real.tanh (θ ξ t) ^ 2) =
          fun ξ ↦ Real.tanh (θ ξ t) * Real.tanh (θ ξ t) := by
        ext ξ; ring
      rw [hfun2]
      exact hmul.congr_deriv (by ring)
    exact (((hasDerivAt_const x (1 : ℝ)).sub htan2).const_mul
      (-(a ^ 2 / (8 * ν)))).congr_deriv (by ring)
  rw [hut.deriv, (hux x).deriv, huxx.deriv, burgersSol_def]
  change -(a / 2) * (1 - Real.tanh (θ x t) ^ 2) * (-a ^ 2 / (8 * ν)) +
    (a / 2 - a * Real.tanh (θ x t) / 2) *
      (-(a / 2) * (1 - Real.tanh (θ x t) ^ 2) * (a / (4 * ν))) -
    ν * (-(a ^ 2 / (8 * ν)) * (-2 * Real.tanh (θ x t) *
      (1 - Real.tanh (θ x t) ^ 2) * (a / (4 * ν)))) = 0
  have h1 : -(a / 2) * (1 - Real.tanh (θ x t) ^ 2) * (-a ^ 2 / (8 * ν)) +
      (a / 2 - a * Real.tanh (θ x t) / 2) *
        (-(a / 2) * (1 - Real.tanh (θ x t) ^ 2) * (a / (4 * ν))) -
      ν * (-(a ^ 2 / (8 * ν)) * (-2 * Real.tanh (θ x t) *
        (1 - Real.tanh (θ x t) ^ 2) * (a / (4 * ν)))) = 0 := by
    field_simp [hν]
    ring
  exact h1

/-- `burgersSol` solves `IsTimeDependentPDESolution` for the Burgers operator on `[-1, 1]` and is
a global minimizer (`IsMinOn`) with zero `pinnTotalLoss` on any collocation grid. -/
theorem burgersSol_isTimeDependentPDESolution (a : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    let u : ℝ × (Fin 1 → ℝ) → Fin 1 → ℝ := fun tx _ ↦ burgersSol a ν (tx.2 0) tx.1
    let N_op : (ℝ × (Fin 1 → ℝ) → Fin 1 → ℝ) → ℝ × (Fin 1 → ℝ) → Fin 1 → ℝ := fun v tx _ ↦
      v tx 0 * deriv (fun ξ ↦ v (tx.1, fun _ ↦ ξ) 0) (tx.2 0) -
        ν * deriv (fun ξ ↦ deriv (fun ζ ↦ v (tx.1, fun _ ↦ ζ) 0) ξ) (tx.2 0)
    let B_op : (ℝ × (Fin 1 → ℝ) → Fin 1 → ℝ) → ℝ × (Fin 1 → ℝ) → Fin 1 → ℝ := fun v tx _ ↦
      v tx 0 - burgersSol a ν (tx.2 0) tx.1
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ ↦ burgersSol a ν (x 0) 0
    IsTimeDependentPDESolution N_op B_op g (0.1 : ℝ) {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1}
      u := by
  refine ⟨fun t _ x _ ↦ ?_, fun x _ ↦ rfl, fun t _ x _ ↦ ?_⟩
  · ext i
    change timeDeriv (fun tx _ ↦ burgersSol a ν (tx.2 0) tx.1) (t, x) i +
        (burgersSol a ν (x 0) t * deriv (fun ξ ↦ burgersSol a ν ξ t) (x 0) -
          ν * deriv (fun ξ ↦ deriv (fun ζ ↦ burgersSol a ν ζ t) ξ) (x 0)) = 0
    have htd : timeDeriv (fun tx _ ↦ burgersSol a ν (tx.2 0) tx.1) (t, x) i =
        deriv (fun τ ↦ burgersSol a ν (x 0) τ) t := by
      rw [timeDeriv_apply]
      let θ : ℝ → ℝ := fun τ ↦ a * (x 0 - a * τ / 2) / (4 * ν)
      have hθ_t : HasDerivAt θ (-a ^ 2 / (8 * ν)) t :=
        ((((hasDerivAt_const t (x 0)).sub
          ((hasDerivAt_id t).const_mul a |>.div_const 2)).const_mul a).div_const
          (4 * ν)).congr_deriv (by ring)
      have hut_sc : HasDerivAt (fun τ ↦ burgersSol a ν (x 0) τ)
          (-(a / 2) * (1 - Real.tanh (θ t) ^ 2) * (-a ^ 2 / (8 * ν))) t := by
        have hfun : (fun τ ↦ burgersSol a ν (x 0) τ) =
            fun τ ↦ a / 2 - (a / 2) * Real.tanh (θ τ) := by
          ext τ; rw [burgersSol_def]; dsimp only [θ]; ring
        rw [hfun]
        exact ((hasDerivAt_const t (a / 2)).sub
          (((hasDerivAt_tanh (θ t)).comp t hθ_t).const_mul (a / 2))).congr_deriv (by ring)
      have hut_pi : HasDerivAt (fun s (_ : Fin 1) ↦ burgersSol a ν (x 0) s)
          (fun _ ↦ -(a / 2) * (1 - Real.tanh (θ t) ^ 2) * (-a ^ 2 / (8 * ν))) t :=
        hasDerivAt_pi.mpr fun _ ↦ hut_sc
      rw [hut_pi.deriv, hut_sc.deriv]
    rw [htd]
    have hpde := burgersSol_pde a hν (x 0) t
    linarith
  · ext _; simp

/-- Zero-loss and global-optimality (`IsMinOn`) corollary for `burgersSol` under `pinnTotalLoss`.
-/
theorem burgersSol_pinn_min (a : ℝ) {ν : ℝ} (hν : ν ≠ 0) {N_r N_ic N_bc : ℕ}
    (pts_r : Fin N_r → ℝ × (Fin 1 → ℝ)) (pts_ic : Fin N_ic → Fin 1 → ℝ)
    (pts_bc : Fin N_bc → ℝ × (Fin 1 → ℝ))
    (hpts_r : ∀ i,
      pts_r i ∈ Set.Icc (0 : ℝ) (0.1 : ℝ) ×ˢ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1})
    (hpts_ic : ∀ i, pts_ic i ∈ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1})
    (hpts_bc : ∀ i, pts_bc i ∈
      Set.Icc (0 : ℝ) (0.1 : ℝ) ×ˢ frontier {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1}) :
    let u : ℝ × (Fin 1 → ℝ) → Fin 1 → ℝ := fun tx _ ↦ burgersSol a ν (tx.2 0) tx.1
    let N_op : (ℝ × (Fin 1 → ℝ) → Fin 1 → ℝ) → ℝ × (Fin 1 → ℝ) → Fin 1 → ℝ := fun v tx _ ↦
      v tx 0 * deriv (fun ξ ↦ v (tx.1, fun _ ↦ ξ) 0) (tx.2 0) -
        ν * deriv (fun ξ ↦ deriv (fun ζ ↦ v (tx.1, fun _ ↦ ζ) 0) ξ) (tx.2 0)
    let B_op : (ℝ × (Fin 1 → ℝ) → Fin 1 → ℝ) → ℝ × (Fin 1 → ℝ) → Fin 1 → ℝ := fun v tx _ ↦
      v tx 0 - burgersSol a ν (tx.2 0) tx.1
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ ↦ burgersSol a ν (x 0) 0
    pinnTotalLoss N_op B_op g pts_r pts_ic pts_bc u = 0 ∧
      IsMinOn (pinnTotalLoss N_op B_op g pts_r pts_ic pts_bc) Set.univ u :=
  isMinOn_pinnTotalLoss_of_exact _ _ _ _ _ pts_r pts_ic pts_bc hpts_r hpts_ic hpts_bc
    (burgersSol_isTimeDependentPDESolution a hν)

/-- Exact solution $u(x, t) = \cos((t + 1)(x + 2))$ of the time-dependent nonlinear problem
`\label{eq:tnonlinear}` (Appendix B.5):
$u_t = \frac{x + 2}{t + 1} u_x$, $u(x, 0) = \cos(x + 2)$, $u(1, t) = \cos(3(t + 1))$. -/
noncomputable def tNonlinearSol (x t : ℝ) : ℝ :=
  Real.cos ((t + 1) * (x + 2))

/-- Defining formula for `tNonlinearSol`. -/
theorem tNonlinearSol_def (x t : ℝ) : tNonlinearSol x t = Real.cos ((t + 1) * (x + 2)) := rfl

/-- Exact PDE identity $u_t = \frac{x + 2}{t + 1} u_x$ for `tNonlinearSol`
(`t + 1 ≠ 0`, Appendix B.5). -/
theorem tNonlinearSol_pde (x : ℝ) {t : ℝ} (ht : t + 1 ≠ 0) :
    deriv (fun τ ↦ tNonlinearSol x τ) t =
      ((x + 2) / (t + 1)) * deriv (fun ξ ↦ tNonlinearSol ξ t) x := by
  have hut : HasDerivAt (fun τ ↦ tNonlinearSol x τ)
      (-Real.sin ((t + 1) * (x + 2)) * (x + 2)) t := by
    have hfun : (fun τ ↦ tNonlinearSol x τ) = fun τ ↦ Real.cos ((τ + 1) * (x + 2)) := rfl
    rw [hfun]
    have harg : HasDerivAt (fun τ : ℝ ↦ (τ + 1) * (x + 2)) (x + 2) t :=
      (((hasDerivAt_id t).add_const 1).mul_const (x + 2)).congr_deriv (by ring)
    exact (Real.hasDerivAt_cos ((t + 1) * (x + 2))).comp t harg
  have hux : HasDerivAt (fun ξ ↦ tNonlinearSol ξ t)
      (-Real.sin ((t + 1) * (x + 2)) * (t + 1)) x := by
    have hfun : (fun ξ ↦ tNonlinearSol ξ t) = fun ξ ↦ Real.cos ((t + 1) * (ξ + 2)) := rfl
    rw [hfun]
    have harg : HasDerivAt (fun ξ : ℝ ↦ (t + 1) * (ξ + 2)) (t + 1) x :=
      (((hasDerivAt_id x).add_const 2).const_mul (t + 1)).congr_deriv (by ring)
    exact (Real.hasDerivAt_cos ((t + 1) * (x + 2))).comp x harg
  rw [hut.deriv, hux.deriv]
  field_simp [ht]

/-- Initial and boundary conditions `u(x, 0) = cos(x + 2)` and `u(1, t) = cos(3(t + 1))` for
`tNonlinearSol` (Appendix B.5). -/
theorem tNonlinearSol_ic_bc (x t : ℝ) :
    tNonlinearSol x 0 = Real.cos (x + 2) ∧
    tNonlinearSol 1 t = Real.cos (3 * (t + 1)) := by
  rw [tNonlinearSol_def, tNonlinearSol_def]
  constructor <;> congr 1 <;> ring

/-- Exact Fourier-mode solution
$u(x, t) = \sum_{k=0}^5 \sin(k \pi x - k a \pi t) \exp(-\varepsilon k^2 \pi^2 t)$
of the 1D convection-diffusion equation `\label{eq:cd}` (Appendix B.6):
$u_t + a u_x - \varepsilon u_{xx} = 0$, $u(x, 0) = \sum_{k=0}^5 \sin(k \pi x)$. -/
noncomputable def convectionDiffusionSol (a ε x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 6,
    Real.sin ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * t) *
      Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * t)

/-- Defining formula for `convectionDiffusionSol`. -/
theorem convectionDiffusionSol_def (a ε x t : ℝ) :
    convectionDiffusionSol a ε x t =
      ∑ k ∈ Finset.range 6,
        Real.sin ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * t) *
          Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * t) := rfl

private noncomputable def cdMode (a ε : ℝ) (k : ℕ) (x t : ℝ) : ℝ :=
  Real.sin ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * t) *
    Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * t)

private lemma hasDerivAt_cdMode_t (a ε : ℝ) (k : ℕ) (x t : ℝ) :
    HasDerivAt (fun τ ↦ cdMode a ε k x τ)
      ((-((k : ℝ) * a * Real.pi) *
          Real.cos ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * t) -
        ε * (k : ℝ) ^ 2 * Real.pi ^ 2 *
          Real.sin ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * t)) *
        Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * t)) t := by
  have hfun : (fun τ ↦ cdMode a ε k x τ) =
      fun τ ↦ Real.sin ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * τ) *
        Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * τ) := rfl
  rw [hfun]
  have harg : HasDerivAt (fun τ : ℝ ↦ (k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * τ)
      (-((k : ℝ) * a * Real.pi)) t :=
    ((hasDerivAt_const t ((k : ℝ) * Real.pi * x)).sub
      ((hasDerivAt_id' t).const_mul ((k : ℝ) * a * Real.pi))).congr_deriv (by ring)
  have hsin : HasDerivAt
      (fun τ : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * τ))
      (Real.cos ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * t) *
        (-((k : ℝ) * a * Real.pi))) t := by
    change HasDerivAt
      (Real.sin ∘ fun τ : ℝ ↦ (k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * τ) _ t
    exact (Real.hasDerivAt_sin ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * t)).comp t harg
  have hexp_arg : HasDerivAt (fun τ : ℝ ↦ -ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * τ)
      (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2) t :=
    ((hasDerivAt_id' t).const_mul (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2)).congr_deriv (mul_one _)
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * τ))
      (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * t)) t :=
    hexp_arg.exp.congr_deriv (by ring)
  exact (hsin.mul hexp).congr_deriv (by ring)

private lemma hasDerivAt_cdMode_x (a ε : ℝ) (k : ℕ) (x t : ℝ) :
    HasDerivAt (fun ξ ↦ cdMode a ε k ξ t)
      ((k : ℝ) * Real.pi *
        Real.cos ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * t) *
        Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * t)) x := by
  have hfun : (fun ξ ↦ cdMode a ε k ξ t) =
      fun ξ ↦ Real.sin ((k : ℝ) * Real.pi * ξ - (k : ℝ) * a * Real.pi * t) *
        Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * t) := rfl
  rw [hfun]
  have harg : HasDerivAt (fun ξ : ℝ ↦ (k : ℝ) * Real.pi * ξ - (k : ℝ) * a * Real.pi * t)
      ((k : ℝ) * Real.pi) x := by
    simpa using ((hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)).sub_const
      ((k : ℝ) * a * Real.pi * t)
  exact (((Real.hasDerivAt_sin _).comp x harg).mul_const
    (Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * t))).congr_deriv (by ring)

private lemma hasDerivAt_cdMode_xx (a ε : ℝ) (k : ℕ) (x t : ℝ) :
    HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ cdMode a ε k ζ t) ξ)
      (-((k : ℝ) ^ 2 * Real.pi ^ 2) *
        Real.sin ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * t) *
        Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * t)) x := by
  have hfn : (fun ξ ↦ deriv (fun ζ ↦ cdMode a ε k ζ t) ξ) =
      fun ξ ↦ (k : ℝ) * Real.pi *
        Real.cos ((k : ℝ) * Real.pi * ξ - (k : ℝ) * a * Real.pi * t) *
        Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * t) :=
    funext fun ξ ↦ (hasDerivAt_cdMode_x a ε k ξ t).deriv
  rw [hfn]
  have harg : HasDerivAt (fun ξ : ℝ ↦ (k : ℝ) * Real.pi * ξ - (k : ℝ) * a * Real.pi * t)
      ((k : ℝ) * Real.pi) x := by
    simpa using ((hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)).sub_const
      ((k : ℝ) * a * Real.pi * t)
  exact ((((Real.hasDerivAt_cos _).comp x harg).const_mul ((k : ℝ) * Real.pi)).mul_const
    (Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * t))).congr_deriv (by ring)

/-- Exact PDE identity $u_t + a u_x - \varepsilon u_{xx} = 0$ for `convectionDiffusionSol`
(Appendix B.6). -/
theorem convectionDiffusionSol_pde (a ε x t : ℝ) :
    deriv (fun τ ↦ convectionDiffusionSol a ε x τ) t +
      a * deriv (fun ξ ↦ convectionDiffusionSol a ε ξ t) x -
      ε * deriv (fun ξ ↦ deriv (fun ζ ↦ convectionDiffusionSol a ε ζ t) ξ) x = 0 := by
  have hut : HasDerivAt (fun τ ↦ convectionDiffusionSol a ε x τ)
      (∑ k ∈ Finset.range 6,
        ((-((k : ℝ) * a * Real.pi) *
            Real.cos ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * t) -
          ε * (k : ℝ) ^ 2 * Real.pi ^ 2 *
            Real.sin ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * t)) *
          Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * t))) t := by
    have hsum := HasDerivAt.sum (u := Finset.range 6) fun k _ ↦ hasDerivAt_cdMode_t a ε k x t
    have hfn : (∑ i ∈ Finset.range 6, fun τ ↦ cdMode a ε i x τ) =
        fun τ ↦ convectionDiffusionSol a ε x τ := by
      ext τ; simp [convectionDiffusionSol, cdMode]
    exact hfn ▸ hsum
  have hux : ∀ ξ : ℝ, HasDerivAt (fun ζ ↦ convectionDiffusionSol a ε ζ t)
      (∑ k ∈ Finset.range 6,
        ((k : ℝ) * Real.pi *
          Real.cos ((k : ℝ) * Real.pi * ξ - (k : ℝ) * a * Real.pi * t) *
          Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * t))) ξ := fun ξ ↦ by
    have hsum := HasDerivAt.sum (u := Finset.range 6) fun k _ ↦ hasDerivAt_cdMode_x a ε k ξ t
    have hfn : (∑ i ∈ Finset.range 6, fun ζ ↦ cdMode a ε i ζ t) =
        fun ζ ↦ convectionDiffusionSol a ε ζ t := by
      ext ζ; simp [convectionDiffusionSol, cdMode]
    exact hfn ▸ hsum
  have hux_fn : (fun ξ ↦ deriv (fun ζ ↦ convectionDiffusionSol a ε ζ t) ξ) =
      fun ξ ↦ ∑ k ∈ Finset.range 6, deriv (fun ζ ↦ cdMode a ε k ζ t) ξ := by
    ext ξ
    rw [(hux ξ).deriv]
    refine Finset.sum_congr rfl fun k _ ↦ (hasDerivAt_cdMode_x a ε k ξ t).deriv.symm
  have huxx : HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ convectionDiffusionSol a ε ζ t) ξ)
      (∑ k ∈ Finset.range 6,
        (-((k : ℝ) ^ 2 * Real.pi ^ 2) *
          Real.sin ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * t) *
          Real.exp (-ε * (k : ℝ) ^ 2 * Real.pi ^ 2 * t))) x := by
    rw [hux_fn]
    have hsum := HasDerivAt.sum (u := Finset.range 6) fun k _ ↦ hasDerivAt_cdMode_xx a ε k x t
    have hfn : (∑ i ∈ Finset.range 6, fun ξ ↦ deriv (fun ζ ↦ cdMode a ε i ζ t) ξ) =
        fun ξ ↦ ∑ k ∈ Finset.range 6, deriv (fun ζ ↦ cdMode a ε k ζ t) ξ := by
      ext ξ; simp
    exact hfn ▸ hsum
  rw [hut.deriv, (hux x).deriv, huxx.deriv, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  ring

/-- Initial condition $u(x, 0) = \sum_{k=0}^5 \sin(k \pi x)$ for `convectionDiffusionSol`
(Appendix B.6). -/
theorem convectionDiffusionSol_ic (a ε x : ℝ) :
    convectionDiffusionSol a ε x 0 = ∑ k ∈ Finset.range 6, Real.sin ((k : ℝ) * Real.pi * x) := by
  rw [convectionDiffusionSol_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Spatial periodicity `u(x + 2, t) = u(x, t)` on `[-1, 1]` for `convectionDiffusionSol`
(matching the periodic boundary condition in Appendix B.6). -/
theorem convectionDiffusionSol_periodic (a ε x t : ℝ) :
    convectionDiffusionSol a ε (x + 2) t = convectionDiffusionSol a ε x t := by
  rw [convectionDiffusionSol_def, convectionDiffusionSol_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [show (k : ℝ) * Real.pi * (x + 2) - (k : ℝ) * a * Real.pi * t =
      ((k : ℝ) * Real.pi * x - (k : ℝ) * a * Real.pi * t) + (k : ℕ) * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi]

/-! ### 3. 2D PDE Benchmarks (Appendix B.7 & B.8 Taylor–Green Vortex) -/

/-- Exact solution $u(x, y) = \exp(-\alpha_1 x) + \exp(-\alpha_2 y)$ of the 2D boundary-layer PDE
`\label{eq:bl2d}` (Appendix B.7):
$u_{xx} / \alpha_1 + u_x + u_{yy} / \alpha_2 + u_y = 0$. -/
noncomputable def boundaryLayer2DSol (α₁ α₂ x y : ℝ) : ℝ :=
  Real.exp (-α₁ * x) + Real.exp (-α₂ * y)

/-- Defining formula for `boundaryLayer2DSol`. -/
theorem boundaryLayer2DSol_def (α₁ α₂ x y : ℝ) :
    boundaryLayer2DSol α₁ α₂ x y = Real.exp (-α₁ * x) + Real.exp (-α₂ * y) := rfl

/-- Exact 2D PDE identity $u_{xx} / \alpha_1 + u_x + u_{yy} / \alpha_2 + u_y = 0$ for
`boundaryLayer2DSol` (`α₁ ≠ 0`, `α₂ ≠ 0`, Appendix B.7). -/
theorem boundaryLayer2DSol_pde {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) (x y : ℝ) :
    deriv (fun ξ ↦ deriv (fun ζ ↦ boundaryLayer2DSol α₁ α₂ ζ y) ξ) x / α₁ +
      deriv (fun ξ ↦ boundaryLayer2DSol α₁ α₂ ξ y) x +
      deriv (fun η ↦ deriv (fun ζ ↦ boundaryLayer2DSol α₁ α₂ x ζ) η) y / α₂ +
      deriv (fun η ↦ boundaryLayer2DSol α₁ α₂ x η) y = 0 := by
  have hux : ∀ ξ : ℝ, HasDerivAt (fun ζ ↦ boundaryLayer2DSol α₁ α₂ ζ y)
      (-α₁ * Real.exp (-α₁ * ξ)) ξ := by
    intro ξ
    have hfun : (fun ζ ↦ boundaryLayer2DSol α₁ α₂ ζ y) =
        fun ζ ↦ Real.exp (-α₁ * ζ) + Real.exp (-α₂ * y) := rfl
    rw [hfun]
    have harg : HasDerivAt (fun ζ : ℝ ↦ -α₁ * ζ) (-α₁) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (-α₁)
    exact (harg.exp.add_const (Real.exp (-α₂ * y))).congr_deriv (by ring)
  have huxx : HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ boundaryLayer2DSol α₁ α₂ ζ y) ξ)
      (α₁ ^ 2 * Real.exp (-α₁ * x)) x := by
    have hfn : (fun ξ ↦ deriv (fun ζ ↦ boundaryLayer2DSol α₁ α₂ ζ y) ξ) =
        fun ξ ↦ -α₁ * Real.exp (-α₁ * ξ) := funext fun ξ ↦ (hux ξ).deriv
    rw [hfn]
    have harg : HasDerivAt (fun ξ : ℝ ↦ -α₁ * ξ) (-α₁) x := by
      simpa using (hasDerivAt_id x).const_mul (-α₁)
    exact (harg.exp.const_mul (-α₁)).congr_deriv (by ring)
  have huy : ∀ η : ℝ, HasDerivAt (fun ζ ↦ boundaryLayer2DSol α₁ α₂ x ζ)
      (-α₂ * Real.exp (-α₂ * η)) η := by
    intro η
    have hfun : (fun ζ ↦ boundaryLayer2DSol α₁ α₂ x ζ) =
        fun ζ ↦ Real.exp (-α₁ * x) + Real.exp (-α₂ * ζ) := rfl
    rw [hfun]
    have harg : HasDerivAt (fun ζ : ℝ ↦ -α₂ * ζ) (-α₂) η := by
      simpa using (hasDerivAt_id η).const_mul (-α₂)
    exact ((hasDerivAt_const η (Real.exp (-α₁ * x))).add harg.exp).congr_deriv (by ring)
  have huyy : HasDerivAt (fun η ↦ deriv (fun ζ ↦ boundaryLayer2DSol α₁ α₂ x ζ) η)
      (α₂ ^ 2 * Real.exp (-α₂ * y)) y := by
    have hfn : (fun η ↦ deriv (fun ζ ↦ boundaryLayer2DSol α₁ α₂ x ζ) η) =
        fun η ↦ -α₂ * Real.exp (-α₂ * η) := funext fun η ↦ (huy η).deriv
    rw [hfn]
    have harg : HasDerivAt (fun η : ℝ ↦ -α₂ * η) (-α₂) y := by
      simpa using (hasDerivAt_id y).const_mul (-α₂)
    exact (harg.exp.const_mul (-α₂)).congr_deriv (by ring)
  rw [huxx.deriv, (hux x).deriv, huyy.deriv, (huy y).deriv]
  calc α₁ ^ 2 * Real.exp (-α₁ * x) / α₁ + -α₁ * Real.exp (-α₁ * x) +
        α₂ ^ 2 * Real.exp (-α₂ * y) / α₂ + -α₂ * Real.exp (-α₂ * y)
      = (α₁ / α₁) * (α₁ * Real.exp (-α₁ * x)) - α₁ * Real.exp (-α₁ * x) +
          ((α₂ / α₂) * (α₂ * Real.exp (-α₂ * y)) - α₂ * Real.exp (-α₂ * y)) := by ring
    _ = 1 * (α₁ * Real.exp (-α₁ * x)) - α₁ * Real.exp (-α₁ * x) +
          (1 * (α₂ * Real.exp (-α₂ * y)) - α₂ * Real.exp (-α₂ * y)) := by
        rw [div_self h₁, div_self h₂]
    _ = 0 := by ring

/-- Taylor–Green horizontal velocity component $u(x, y, t) = -\cos(x)\sin(y)\exp(-2 \nu t)$
(Appendix B.8). -/
noncomputable def taylorGreenU (ν x y t : ℝ) : ℝ :=
  -Real.cos x * Real.sin y * Real.exp (-2 * ν * t)

/-- Defining formula for `taylorGreenU`. -/
theorem taylorGreenU_def (ν x y t : ℝ) :
    taylorGreenU ν x y t = -Real.cos x * Real.sin y * Real.exp (-2 * ν * t) := rfl

/-- Taylor–Green vertical velocity component $v(x, y, t) = \sin(x)\cos(y)\exp(-2 \nu t)$
(Appendix B.8). -/
noncomputable def taylorGreenV (ν x y t : ℝ) : ℝ :=
  Real.sin x * Real.cos y * Real.exp (-2 * ν * t)

/-- Defining formula for `taylorGreenV`. -/
theorem taylorGreenV_def (ν x y t : ℝ) :
    taylorGreenV ν x y t = Real.sin x * Real.cos y * Real.exp (-2 * ν * t) := rfl

/-- Printed pressure formula $p_{\mathrm{printed}}(x, y, t) =
-\frac{1}{4}(\cos(2x) + \sin(2y))\exp(-4 \nu t)$ in Appendix B.8. -/
noncomputable def taylorGreenPPrinted (ν x y t : ℝ) : ℝ :=
  -(Real.cos (2 * x) + Real.sin (2 * y)) * Real.exp (-4 * ν * t) / 4

/-- Defining formula for `taylorGreenPPrinted`. -/
theorem taylorGreenPPrinted_def (ν x y t : ℝ) :
    taylorGreenPPrinted ν x y t =
      -(Real.cos (2 * x) + Real.sin (2 * y)) * Real.exp (-4 * ν * t) / 4 := rfl

/-- Corrected Taylor–Green pressure field $p_{\mathrm{corr}}(x, y, t) =
-\frac{1}{4}(\cos(2x) + \cos(2y))\exp(-4 \nu t)$ satisfying the 2D incompressible Navier–Stokes
equations globally. -/
noncomputable def taylorGreenPCorr (ν x y t : ℝ) : ℝ :=
  -(Real.cos (2 * x) + Real.cos (2 * y)) * Real.exp (-4 * ν * t) / 4

/-- Defining formula for `taylorGreenPCorr`. -/
theorem taylorGreenPCorr_def (ν x y t : ℝ) :
    taylorGreenPCorr ν x y t =
      -(Real.cos (2 * x) + Real.cos (2 * y)) * Real.exp (-4 * ν * t) / 4 := rfl

private lemma hasDerivAt_tgU_x (ν x y t : ℝ) :
    HasDerivAt (fun ξ ↦ taylorGreenU ν ξ y t)
      (Real.sin x * Real.sin y * Real.exp (-2 * ν * t)) x := by
  have hfun : (fun ξ ↦ taylorGreenU ν ξ y t) =
      fun ξ ↦ -(Real.cos ξ) * (Real.sin y * Real.exp (-2 * ν * t)) := by
    ext ξ; rw [taylorGreenU_def]; ring
  rw [hfun]
  exact ((Real.hasDerivAt_cos x).neg.mul_const
    (Real.sin y * Real.exp (-2 * ν * t))).congr_deriv (by ring)

private lemma hasDerivAt_tgU_y (ν x y t : ℝ) :
    HasDerivAt (fun η ↦ taylorGreenU ν x η t)
      (-Real.cos x * Real.cos y * Real.exp (-2 * ν * t)) y := by
  have hfun : (fun η ↦ taylorGreenU ν x η t) =
      fun η ↦ Real.sin η * (-Real.cos x * Real.exp (-2 * ν * t)) := by
    ext η; rw [taylorGreenU_def]; ring
  rw [hfun]
  exact ((Real.hasDerivAt_sin y).mul_const
    (-Real.cos x * Real.exp (-2 * ν * t))).congr_deriv (by ring)

private lemma hasDerivAt_tgU_t (ν x y t : ℝ) :
    HasDerivAt (fun τ ↦ taylorGreenU ν x y τ)
      (2 * ν * Real.cos x * Real.sin y * Real.exp (-2 * ν * t)) t := by
  have hfun : (fun τ ↦ taylorGreenU ν x y τ) =
      fun τ ↦ (-Real.cos x * Real.sin y) * Real.exp (-2 * ν * τ) := by
    ext τ; rw [taylorGreenU_def]
  rw [hfun]
  have harg : HasDerivAt (fun τ : ℝ ↦ -2 * ν * τ) (-2 * ν) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 * ν)
  exact (harg.exp.const_mul (-Real.cos x * Real.sin y)).congr_deriv (by ring)

private lemma hasDerivAt_tgV_x (ν x y t : ℝ) :
    HasDerivAt (fun ξ ↦ taylorGreenV ν ξ y t)
      (Real.cos x * Real.cos y * Real.exp (-2 * ν * t)) x := by
  have hfun : (fun ξ ↦ taylorGreenV ν ξ y t) =
      fun ξ ↦ Real.sin ξ * (Real.cos y * Real.exp (-2 * ν * t)) := by
    ext ξ; rw [taylorGreenV_def]; ring
  rw [hfun]
  exact ((Real.hasDerivAt_sin x).mul_const
    (Real.cos y * Real.exp (-2 * ν * t))).congr_deriv (by ring)

private lemma hasDerivAt_tgV_y (ν x y t : ℝ) :
    HasDerivAt (fun η ↦ taylorGreenV ν x η t)
      (-Real.sin x * Real.sin y * Real.exp (-2 * ν * t)) y := by
  have hfun : (fun η ↦ taylorGreenV ν x η t) =
      fun η ↦ Real.cos η * (Real.sin x * Real.exp (-2 * ν * t)) := by
    ext η; rw [taylorGreenV_def]; ring
  rw [hfun]
  exact ((Real.hasDerivAt_cos y).mul_const
    (Real.sin x * Real.exp (-2 * ν * t))).congr_deriv (by ring)

private lemma hasDerivAt_tgV_t (ν x y t : ℝ) :
    HasDerivAt (fun τ ↦ taylorGreenV ν x y τ)
      (-2 * ν * Real.sin x * Real.cos y * Real.exp (-2 * ν * t)) t := by
  have hfun : (fun τ ↦ taylorGreenV ν x y τ) =
      fun τ ↦ (Real.sin x * Real.cos y) * Real.exp (-2 * ν * τ) := by
    ext τ; rw [taylorGreenV_def]
  rw [hfun]
  have harg : HasDerivAt (fun τ : ℝ ↦ -2 * ν * τ) (-2 * ν) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 * ν)
  exact (harg.exp.const_mul (Real.sin x * Real.cos y)).congr_deriv (by ring)

/-- Divergence-free (incompressibility) identity $\partial_x u + \partial_y v = 0$ for the
Taylor–Green velocity field `(taylorGreenU ν, taylorGreenV ν)`. -/
theorem taylorGreen_incompressible (ν x y t : ℝ) :
    deriv (fun ξ ↦ taylorGreenU ν ξ y t) x +
      deriv (fun η ↦ taylorGreenV ν x η t) y = 0 := by
  rw [(hasDerivAt_tgU_x ν x y t).deriv, (hasDerivAt_tgV_y ν x y t).deriv]
  ring

/-- Global $x$-momentum Navier–Stokes identity
$\partial_t u + u \partial_x u + v \partial_y u = -\partial_x p + \nu (\partial_{xx} u +
\partial_{yy} u)$ for both `taylorGreenPCorr` and `taylorGreenPPrinted`. -/
theorem taylorGreen_xMomentum (ν x y t : ℝ) :
    deriv (fun τ ↦ taylorGreenU ν x y τ) t +
      taylorGreenU ν x y t * deriv (fun ξ ↦ taylorGreenU ν ξ y t) x +
      taylorGreenV ν x y t * deriv (fun η ↦ taylorGreenU ν x η t) y =
      -deriv (fun ξ ↦ taylorGreenPCorr ν ξ y t) x +
        ν * (deriv (fun ξ ↦ deriv (fun ζ ↦ taylorGreenU ν ζ y t) ξ) x +
          deriv (fun η ↦ deriv (fun ζ ↦ taylorGreenU ν x ζ t) η) y) := by
  have hux_fn : (fun ξ ↦ deriv (fun ζ ↦ taylorGreenU ν ζ y t) ξ) =
      fun ξ ↦ Real.sin ξ * (Real.sin y * Real.exp (-2 * ν * t)) :=
    funext fun ξ ↦ by rw [(hasDerivAt_tgU_x ν ξ y t).deriv]; ring
  have huxx : HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ taylorGreenU ν ζ y t) ξ)
      (Real.cos x * Real.sin y * Real.exp (-2 * ν * t)) x := by
    rw [hux_fn]
    exact ((Real.hasDerivAt_sin x).mul_const
      (Real.sin y * Real.exp (-2 * ν * t))).congr_deriv (by ring)
  have huy_fn : (fun η ↦ deriv (fun ζ ↦ taylorGreenU ν x ζ t) η) =
      fun η ↦ Real.cos η * (-Real.cos x * Real.exp (-2 * ν * t)) :=
    funext fun η ↦ by rw [(hasDerivAt_tgU_y ν x η t).deriv]; ring
  have huyy : HasDerivAt (fun η ↦ deriv (fun ζ ↦ taylorGreenU ν x ζ t) η)
      (Real.cos x * Real.sin y * Real.exp (-2 * ν * t)) y := by
    rw [huy_fn]
    exact ((Real.hasDerivAt_cos y).mul_const
      (-Real.cos x * Real.exp (-2 * ν * t))).congr_deriv (by ring)
  have hpx : HasDerivAt (fun ξ ↦ taylorGreenPCorr ν ξ y t)
      (Real.sin (2 * x) * Real.exp (-4 * ν * t) / 2) x := by
    have hfun : (fun ξ ↦ taylorGreenPCorr ν ξ y t) =
        fun ξ ↦ -(Real.cos (2 * ξ) + Real.cos (2 * y)) * Real.exp (-4 * ν * t) / 4 := rfl
    rw [hfun]
    have hcos2 : HasDerivAt (fun ξ : ℝ ↦ Real.cos (2 * ξ)) (-Real.sin (2 * x) * 2) x :=
      (Real.hasDerivAt_cos (2 * x)).comp x
        (((hasDerivAt_id x).const_mul (2 : ℝ)).congr_deriv (by ring))
    exact (((hcos2.add_const (Real.cos (2 * y))).neg.mul_const
      (Real.exp (-4 * ν * t))).div_const 4).congr_deriv (by ring)
  rw [(hasDerivAt_tgU_t ν x y t).deriv, (hasDerivAt_tgU_x ν x y t).deriv,
    (hasDerivAt_tgU_y ν x y t).deriv, taylorGreenU_def, taylorGreenV_def, hpx.deriv,
    huxx.deriv, huyy.deriv]
  have hsin2 : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := Real.sin_two_mul x
  have hpyth : Real.sin y ^ 2 + Real.cos y ^ 2 = 1 := Real.sin_sq_add_cos_sq y
  have hexp4 : Real.exp (-4 * ν * t) = Real.exp (-2 * ν * t) * Real.exp (-2 * ν * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsin2, hexp4]
  linear_combination -(Real.sin x * Real.cos x * Real.exp (-2 * ν * t) * Real.exp (-2 * ν * t)) *
    hpyth

/-- Global $y$-momentum Navier–Stokes identity
$\partial_t v + u \partial_x v + v \partial_y v = -\partial_y p_{\mathrm{corr}} +
\nu (\partial_{xx} v + \partial_{yy} v)$ for the corrected pressure `taylorGreenPCorr`. -/
theorem taylorGreen_yMomentum_corr (ν x y t : ℝ) :
    deriv (fun τ ↦ taylorGreenV ν x y τ) t +
      taylorGreenU ν x y t * deriv (fun ξ ↦ taylorGreenV ν ξ y t) x +
      taylorGreenV ν x y t * deriv (fun η ↦ taylorGreenV ν x η t) y =
      -deriv (fun η ↦ taylorGreenPCorr ν x η t) y +
        ν * (deriv (fun ξ ↦ deriv (fun ζ ↦ taylorGreenV ν ζ y t) ξ) x +
          deriv (fun η ↦ deriv (fun ζ ↦ taylorGreenV ν x ζ t) η) y) := by
  have hvx_fn : (fun ξ ↦ deriv (fun ζ ↦ taylorGreenV ν ζ y t) ξ) =
      fun ξ ↦ Real.cos ξ * (Real.cos y * Real.exp (-2 * ν * t)) :=
    funext fun ξ ↦ by rw [(hasDerivAt_tgV_x ν ξ y t).deriv]; ring
  have hvxx : HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ taylorGreenV ν ζ y t) ξ)
      (-Real.sin x * Real.cos y * Real.exp (-2 * ν * t)) x := by
    rw [hvx_fn]
    exact ((Real.hasDerivAt_cos x).mul_const
      (Real.cos y * Real.exp (-2 * ν * t))).congr_deriv (by ring)
  have hvy_fn : (fun η ↦ deriv (fun ζ ↦ taylorGreenV ν x ζ t) η) =
      fun η ↦ Real.sin η * (-Real.sin x * Real.exp (-2 * ν * t)) :=
    funext fun η ↦ by rw [(hasDerivAt_tgV_y ν x η t).deriv]; ring
  have hvyy : HasDerivAt (fun η ↦ deriv (fun ζ ↦ taylorGreenV ν x ζ t) η)
      (-Real.sin x * Real.cos y * Real.exp (-2 * ν * t)) y := by
    rw [hvy_fn]
    exact ((Real.hasDerivAt_sin y).mul_const
      (-Real.sin x * Real.exp (-2 * ν * t))).congr_deriv (by ring)
  have hpy : HasDerivAt (fun η ↦ taylorGreenPCorr ν x η t)
      (Real.sin (2 * y) * Real.exp (-4 * ν * t) / 2) y := by
    have hfun : (fun η ↦ taylorGreenPCorr ν x η t) =
        fun η ↦ -(Real.cos (2 * x) + Real.cos (2 * η)) * Real.exp (-4 * ν * t) / 4 := rfl
    rw [hfun]
    have hcos2 : HasDerivAt (fun η : ℝ ↦ Real.cos (2 * η)) (-Real.sin (2 * y) * 2) y :=
      (Real.hasDerivAt_cos (2 * y)).comp y
        (((hasDerivAt_id y).const_mul (2 : ℝ)).congr_deriv (by ring))
    exact ((((hasDerivAt_const y (Real.cos (2 * x))).add hcos2).neg.mul_const
      (Real.exp (-4 * ν * t))).div_const 4).congr_deriv (by ring)
  rw [(hasDerivAt_tgV_t ν x y t).deriv, (hasDerivAt_tgV_x ν x y t).deriv,
    (hasDerivAt_tgV_y ν x y t).deriv, taylorGreenU_def, taylorGreenV_def, hpy.deriv,
    hvxx.deriv, hvyy.deriv]
  have hsin2 : Real.sin (2 * y) = 2 * Real.sin y * Real.cos y := Real.sin_two_mul y
  have hpyth : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hexp4 : Real.exp (-4 * ν * t) = Real.exp (-2 * ν * t) * Real.exp (-2 * ν * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsin2, hexp4]
  linear_combination -(Real.sin y * Real.cos y * Real.exp (-2 * ν * t) * Real.exp (-2 * ν * t)) *
    hpyth

/-- Strict interior counterexample refuting the printed Taylor–Green pressure formula
`taylorGreenPPrinted` (Appendix B.8): at the interior space-time point
`(x, y, t) = (1 / 2, π / 12, 1 / 2) ∈ (0, 1)^2 × (0, 1)` with the paper's viscosity
`ν = 1 / 400`, the $y$-momentum Navier–Stokes residual is strictly negative (`≠ 0`). -/
theorem taylorGreen_yMomentum_printed_counterexample :
    let ν : ℝ := 1 / 400
    let x : ℝ := 1 / 2
    let y : ℝ := Real.pi / 12
    let t : ℝ := 1 / 2
    x ∈ Set.Ioo (0 : ℝ) 1 ∧ y ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
    (deriv (fun τ ↦ taylorGreenV ν x y τ) t +
      taylorGreenU ν x y t * deriv (fun ξ ↦ taylorGreenV ν ξ y t) x +
      taylorGreenV ν x y t * deriv (fun η ↦ taylorGreenV ν x η t) y) ≠
    (-deriv (fun η ↦ taylorGreenPPrinted ν x η t) y +
      ν * (deriv (fun ξ ↦ deriv (fun ζ ↦ taylorGreenV ν ζ y t) ξ) x +
        deriv (fun η ↦ deriv (fun ζ ↦ taylorGreenV ν x ζ t) η) y)) := by
  intro ν x y t
  refine ⟨⟨by norm_num, by norm_num⟩,
    ⟨by positivity, by dsimp only [y]; linarith [Real.pi_lt_d2]⟩,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  have hcorr := taylorGreen_yMomentum_corr ν x y t
  have hpy_printed : HasDerivAt (fun η ↦ taylorGreenPPrinted ν x η t)
      (-Real.cos (2 * y) * Real.exp (-4 * ν * t) / 2) y := by
    have hfun : (fun η ↦ taylorGreenPPrinted ν x η t) =
        fun η ↦ -(Real.cos (2 * x) + Real.sin (2 * η)) * Real.exp (-4 * ν * t) / 4 := rfl
    rw [hfun]
    have hsin2 : HasDerivAt (fun η : ℝ ↦ Real.sin (2 * η)) (Real.cos (2 * y) * 2) y :=
      (Real.hasDerivAt_sin (2 * y)).comp y
        (((hasDerivAt_id y).const_mul (2 : ℝ)).congr_deriv (by ring))
    exact ((((hasDerivAt_const y (Real.cos (2 * x))).add hsin2).neg.mul_const
      (Real.exp (-4 * ν * t))).div_const 4).congr_deriv (by ring)
  have hpy_corr : HasDerivAt (fun η ↦ taylorGreenPCorr ν x η t)
      (Real.sin (2 * y) * Real.exp (-4 * ν * t) / 2) y := by
    have hfun : (fun η ↦ taylorGreenPCorr ν x η t) =
        fun η ↦ -(Real.cos (2 * x) + Real.cos (2 * η)) * Real.exp (-4 * ν * t) / 4 := rfl
    rw [hfun]
    have hcos2 : HasDerivAt (fun η : ℝ ↦ Real.cos (2 * η)) (-Real.sin (2 * y) * 2) y :=
      (Real.hasDerivAt_cos (2 * y)).comp y
        (((hasDerivAt_id y).const_mul (2 : ℝ)).congr_deriv (by ring))
    exact ((((hasDerivAt_const y (Real.cos (2 * x))).add hcos2).neg.mul_const
      (Real.exp (-4 * ν * t))).div_const 4).congr_deriv (by ring)
  intro heq
  have hdiff : deriv (fun η ↦ taylorGreenPPrinted ν x η t) y =
      deriv (fun η ↦ taylorGreenPCorr ν x η t) y := by
    linarith [hcorr, heq]
  rw [hpy_printed.deriv, hpy_corr.deriv] at hdiff
  have hexp : Real.exp (-4 * ν * t) ≠ 0 := (Real.exp_pos _).ne'
  have htri : -Real.cos (2 * y) = Real.sin (2 * y) := by
    have h1 := congrArg (fun z ↦ z * 2 / Real.exp (-4 * ν * t)) hdiff
    field_simp [hexp] at h1
    exact h1
  have h2y : 2 * y = Real.pi / 6 := by dsimp only [y]; ring
  rw [h2y, Real.cos_pi_div_six, Real.sin_pi_div_six] at htri
  nlinarith [Real.sqrt_nonneg 3]

end Papers.arxiv_2410_04096

end
