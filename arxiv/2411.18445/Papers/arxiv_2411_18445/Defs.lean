module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan, Rakesh
   Kumar, "Compact finite-difference scheme for some Sobolev type equations with Dirichlet
   boundary conditions", arXiv:2411.18445, https://arxiv.org/abs/2411.18445v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions for the Compact6 Finite-Difference Scheme on Sobolev-Type Equations

This module defines the Sobolev-type partial differential equations, uniform space-time grids,
sixth-order compact finite-difference stencils (`Compact6`), one-sided boundary stencils,
tridiagonal and pentadiagonal discretization matrices (together with strict diagonal dominance
and invertibility), and von Neumann amplification factors from Salian, Rathan, and Kumar
(`arXiv:2411.18445`).

## Main declarations

* `Papers.arxiv_2411_18445.sobolevTypeResidual`: residual of the 1D Sobolev-type PDE
  $u_t + f(u)_x - \gamma u_{xx} - \delta u_{xxt} = g(x, t)$.
* `Papers.arxiv_2411_18445.linearSobolevResidual`: residual of the linear Sobolev-type PDE
  $u_t + \alpha u_x - \gamma u_{xx} - \delta u_{xxt} = 0$.
* `Papers.arxiv_2411_18445.equalWidthResidual` and `Papers.arxiv_2411_18445.bbmbResidual`:
  residuals of the Equal Width (EW) and Benjamin–Bona–Mahony–Burgers (BBMB) equations.
* `Papers.arxiv_2411_18445.compact6FirstLhs`, `Papers.arxiv_2411_18445.compact6FirstRhs`:
  implicit sixth-order compact first-derivative stencil.
* `Papers.arxiv_2411_18445.compact6SecondLhs`, `Papers.arxiv_2411_18445.compact6SecondRhs`:
  implicit sixth-order compact second-derivative stencil.
* `Papers.arxiv_2411_18445.compact6FirstLeftBoundary`,
  `Papers.arxiv_2411_18445.compact6FirstRightBoundary`,
  `Papers.arxiv_2411_18445.compact6SecondLeftBoundary`,
  `Papers.arxiv_2411_18445.compact6SecondRightBoundary`: one-sided boundary derivative stencils.
* `Papers.arxiv_2411_18445.compact6A1`, `Papers.arxiv_2411_18445.compact6B1`,
  `Papers.arxiv_2411_18445.compact6A2`, `Papers.arxiv_2411_18445.compact6B2`:
  tridiagonal and pentadiagonal Compact6 discretization matrices, with `isUnit_compact6A1` and
  `isUnit_compact6A2`.
* `Papers.arxiv_2411_18445.symbolP`, `Papers.arxiv_2411_18445.symbolQ`,
  `Papers.arxiv_2411_18445.amplificationFactor`,
  `Papers.arxiv_2411_18445.discreteAmplification`: von Neumann symbols and amplification factors.

## Source correspondence

* `LRRmain.tex:192-211`: governing PDEs.
* `LRRmain.tex:220-317`: Compact6 interior stencils and
  semi-discrete and fully discrete matrix equations.
* `LRRmain.tex:327-457`: one-sided boundary stencils and boundary-corrected
  matrices.
* `LRRmain.tex:464-538`: linear von Neumann analysis symbols and amplification factors.

## Formalization Notes

* In `LRRmain.tex:395`, entry $(N-4, N-5)$ of the boundary-corrected matrix $\mathbf{B}_1$ is
  printed as $-1/36$ instead of $-1$ (the coefficient of $u_{N-3}$ in `LRRmain.tex:366`). Both
  the corrected matrix `compact6BoundaryB1` and the printed matrix `compact6BoundaryB1Printed`
  are defined here so the discrepancy is documented precisely.
-/

public section

namespace Papers.arxiv_2411_18445

/-! ### Governing Sobolev-Type PDEs -/

/-- Residual of the 1D Sobolev-type PDE with Burgers-type nonlinear flux:
$u_t + \partial_x(f(u)) - \gamma u_{xx} - \delta u_{xxt} - g(x, t)$. -/
noncomputable def sobolevTypeResidual (f : ℝ → ℝ) (γ δ : ℝ) (g : ℝ → ℝ → ℝ)
    (u u_t u_xx u_xxt : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u_t x t + deriv (fun y ↦ f (u y t)) x - γ * u_xx x t - δ * u_xxt x t - g x t

theorem sobolevTypeResidual_def (f : ℝ → ℝ) (γ δ : ℝ) (g : ℝ → ℝ → ℝ)
    (u u_t u_xx u_xxt : ℝ → ℝ → ℝ) (x t : ℝ) :
    sobolevTypeResidual f γ δ g u u_t u_xx u_xxt x t =
      u_t x t + deriv (fun y ↦ f (u y t)) x - γ * u_xx x t - δ * u_xxt x t - g x t := by
  simp only [sobolevTypeResidual]

/-- Residual of the quasi-linear 1D Sobolev-type PDE
$u_t + f'(u) u_x - \gamma u_{xx} - \delta u_{xxt} - g(x, t)$. -/
noncomputable def quasiLinearSobolevResidual (f' : ℝ → ℝ) (γ δ : ℝ) (g : ℝ → ℝ → ℝ)
    (u u_t u_x u_xx u_xxt : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u_t x t + f' (u x t) * u_x x t - γ * u_xx x t - δ * u_xxt x t - g x t

theorem quasiLinearSobolevResidual_def (f' : ℝ → ℝ) (γ δ : ℝ) (g : ℝ → ℝ → ℝ)
    (u u_t u_x u_xx u_xxt : ℝ → ℝ → ℝ) (x t : ℝ) :
    quasiLinearSobolevResidual f' γ δ g u u_t u_x u_xx u_xxt x t =
      u_t x t + f' (u x t) * u_x x t - γ * u_xx x t - δ * u_xxt x t - g x t := by
  simp only [quasiLinearSobolevResidual]

theorem sobolevTypeResidual_eq_quasiLinear {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hf : DifferentiableAt ℝ f (u x t)) (hu : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (γ δ : ℝ) (g u_t u_xx u_xxt : ℝ → ℝ → ℝ) :
    sobolevTypeResidual f γ δ g u u_t u_xx u_xxt x t =
      quasiLinearSobolevResidual (deriv f) γ δ g u u_t
        (fun y s ↦ deriv (fun z ↦ u z s) y) u_xx u_xxt x t := by
  simp only [sobolevTypeResidual, quasiLinearSobolevResidual]
  have hcomp : deriv (fun y ↦ f (u y t)) x = deriv f (u x t) * deriv (fun y ↦ u y t) x :=
    deriv_comp x hf hu
  rw [hcomp]

/-- Residual of the 1D linear Sobolev-type equation
$u_t + \alpha u_x - \gamma u_{xx} - \delta u_{xxt}$. -/
noncomputable def linearSobolevResidual (α γ δ : ℝ)
    (u_t u_x u_xx u_xxt : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u_t x t + α * u_x x t - γ * u_xx x t - δ * u_xxt x t

theorem linearSobolevResidual_def (α γ δ : ℝ) (u_t u_x u_xx u_xxt : ℝ → ℝ → ℝ) (x t : ℝ) :
    linearSobolevResidual α γ δ u_t u_x u_xx u_xxt x t =
      u_t x t + α * u_x x t - γ * u_xx x t - δ * u_xxt x t := by
  simp only [linearSobolevResidual]

/-- Residual of the 2D linear Sobolev-type equation
$u_t + \alpha_x u_x + \alpha_y u_y - \gamma_x u_{xx} - \gamma_y u_{yy}
 - \delta_x u_{xxt} - \delta_y u_{yyt}$. -/
noncomputable def linearSobolev2DResidual (α_x α_y γ_x γ_y δ_x δ_y : ℝ)
    (u_t u_x u_y u_xx u_yy u_xxt u_yyt : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  u_t x y t + α_x * u_x x y t + α_y * u_y x y t -
    γ_x * u_xx x y t - γ_y * u_yy x y t - δ_x * u_xxt x y t - δ_y * u_yyt x y t

theorem linearSobolev2DResidual_def (α_x α_y γ_x γ_y δ_x δ_y : ℝ)
    (u_t u_x u_y u_xx u_yy u_xxt u_yyt : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    linearSobolev2DResidual α_x α_y γ_x γ_y δ_x δ_y u_t u_x u_y u_xx u_yy u_xxt u_yyt x y t =
      u_t x y t + α_x * u_x x y t + α_y * u_y x y t -
        γ_x * u_xx x y t - γ_y * u_yy x y t - δ_x * u_xxt x y t - δ_y * u_yyt x y t := by
  simp only [linearSobolev2DResidual]

/-- Residual of the Equal Width (EW) equation $u_t + u u_x - \delta u_{xxt}$. -/
noncomputable def equalWidthResidual (δ : ℝ) (u u_t u_x u_xxt : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u_t x t + u x t * u_x x t - δ * u_xxt x t

theorem equalWidthResidual_def (δ : ℝ) (u u_t u_x u_xxt : ℝ → ℝ → ℝ) (x t : ℝ) :
    equalWidthResidual δ u u_t u_x u_xxt x t =
      u_t x t + u x t * u_x x t - δ * u_xxt x t := by
  simp only [equalWidthResidual]

/-- Residual of the inhomogeneous Benjamin–Bona–Mahony–Burgers (BBMB) equation
$u_t + (1 + u) u_x - \gamma u_{xx} - \delta u_{xxt} - g(x, t)$. -/
noncomputable def bbmbResidual (γ δ : ℝ) (g : ℝ → ℝ → ℝ)
    (u u_t u_x u_xx u_xxt : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u_t x t + (1 + u x t) * u_x x t - γ * u_xx x t - δ * u_xxt x t - g x t

theorem bbmbResidual_def (γ δ : ℝ) (g : ℝ → ℝ → ℝ)
    (u u_t u_x u_xx u_xxt : ℝ → ℝ → ℝ) (x t : ℝ) :
    bbmbResidual γ δ g u u_t u_x u_xx u_xxt x t =
      u_t x t + (1 + u x t) * u_x x t - γ * u_xx x t - δ * u_xxt x t - g x t := by
  simp only [bbmbResidual]

/-! ### Uniform Space-Time Grids -/

/-- Spatial step size $h = (b - a) / N$ for $N \ge 1$ intervals (totalized to $0$ when $N = 0$). -/
noncomputable def gridStep (a b : ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 0 else (b - a) / N

theorem gridStep_of_pos (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    gridStep a b N = (b - a) / N := by
  simp [gridStep, hN.ne']

/-- Uniform spatial grid node $x_j = a + j h$. -/
noncomputable def gridPoint (a h : ℝ) (j : ℕ) : ℝ :=
  a + j * h

@[simp]
theorem gridPoint_apply (a h : ℝ) (j : ℕ) :
    gridPoint a h j = a + j * h := by
  simp only [gridPoint]

/-- Uniform temporal level $t^n = n \tau$. -/
noncomputable def timePoint (τ : ℝ) (n : ℕ) : ℝ :=
  n * τ

@[simp]
theorem timePoint_apply (τ : ℝ) (n : ℕ) :
    timePoint τ n = n * τ := by
  simp only [timePoint]

/-! ### Compact6 Interior Stencils -/

/-- Left-hand side of the Compact6 first-derivative implicit stencil:
$\frac{1}{3} u'(x - h) + u'(x) + \frac{1}{3} u'(x + h)$. -/
noncomputable def compact6FirstLhs (u' : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (1 / 3 : ℝ) * u' (x - h) + u' x + (1 / 3 : ℝ) * u' (x + h)

theorem compact6FirstLhs_def (u' : ℝ → ℝ) (x h : ℝ) :
    compact6FirstLhs u' x h =
      (1 / 3 : ℝ) * u' (x - h) + u' x + (1 / 3 : ℝ) * u' (x + h) := by
  simp only [compact6FirstLhs]

/-- Right-hand side of the Compact6 first-derivative implicit stencil:
$\frac{1}{h} \left(-\frac{1}{36} u(x - 2h) - \frac{7}{9} u(x - h)
 + \frac{7}{9} u(x + h) + \frac{1}{36} u(x + 2h)\right)$. -/
noncomputable def compact6FirstRhs (u : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (1 / h) * (-(1 / 36 : ℝ) * u (x - 2 * h) - (7 / 9 : ℝ) * u (x - h) +
    (7 / 9 : ℝ) * u (x + h) + (1 / 36 : ℝ) * u (x + 2 * h))

theorem compact6FirstRhs_def (u : ℝ → ℝ) (x h : ℝ) :
    compact6FirstRhs u x h =
      (1 / h) * (-(1 / 36 : ℝ) * u (x - 2 * h) - (7 / 9 : ℝ) * u (x - h) +
        (7 / 9 : ℝ) * u (x + h) + (1 / 36 : ℝ) * u (x + 2 * h)) := by
  simp only [compact6FirstRhs]

/-- Equivalence of the two right-hand-side forms in `LRRmain.tex:232-233`. -/
theorem compact6FirstRhs_eq_centered_combination (u : ℝ → ℝ) (x h : ℝ) :
    (14 / 9 : ℝ) * ((u (x + h) - u (x - h)) / (2 * h)) +
      (1 / 9 : ℝ) * ((u (x + 2 * h) - u (x - 2 * h)) / (4 * h)) =
      compact6FirstRhs u x h := by
  rw [compact6FirstRhs_def]
  ring

/-- Left-hand side of the Compact6 second-derivative implicit stencil:
$\frac{2}{11} u''(x - h) + u''(x) + \frac{2}{11} u''(x + h)$. -/
noncomputable def compact6SecondLhs (u'' : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (2 / 11 : ℝ) * u'' (x - h) + u'' x + (2 / 11 : ℝ) * u'' (x + h)

theorem compact6SecondLhs_def (u'' : ℝ → ℝ) (x h : ℝ) :
    compact6SecondLhs u'' x h =
      (2 / 11 : ℝ) * u'' (x - h) + u'' x + (2 / 11 : ℝ) * u'' (x + h) := by
  simp only [compact6SecondLhs]

/-- Right-hand side of the Compact6 second-derivative implicit stencil:
$\frac{1}{h^2} \left(\frac{3}{44} u(x - 2h) + \frac{12}{11} u(x - h)
 - \frac{51}{22} u(x) + \frac{12}{11} u(x + h) + \frac{3}{44} u(x + 2h)\right)$. -/
noncomputable def compact6SecondRhs (u : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (1 / h ^ 2) * ((3 / 44 : ℝ) * u (x - 2 * h) + (12 / 11 : ℝ) * u (x - h) -
    (51 / 22 : ℝ) * u x + (12 / 11 : ℝ) * u (x + h) + (3 / 44 : ℝ) * u (x + 2 * h))

theorem compact6SecondRhs_def (u : ℝ → ℝ) (x h : ℝ) :
    compact6SecondRhs u x h =
      (1 / h ^ 2) * ((3 / 44 : ℝ) * u (x - 2 * h) + (12 / 11 : ℝ) * u (x - h) -
        (51 / 22 : ℝ) * u x + (12 / 11 : ℝ) * u (x + h) + (3 / 44 : ℝ) * u (x + 2 * h)) := by
  simp only [compact6SecondRhs]

/-- Equivalence of the two right-hand-side forms in `LRRmain.tex:269-270`. -/
theorem compact6SecondRhs_eq_centered_combination (u : ℝ → ℝ) (x h : ℝ) :
    (12 / 11 : ℝ) * ((u (x + h) - 2 * u x + u (x - h)) / h ^ 2) +
      (3 / 11 : ℝ) * ((u (x + 2 * h) - 2 * u x + u (x - 2 * h)) / (4 * h ^ 2)) =
      compact6SecondRhs u x h := by
  rw [compact6SecondRhs_def]
  ring

/-! ### One-Sided Boundary Stencils -/

/-- Left one-sided first-derivative stencil at $x_3$ (`LRRmain.tex:362`):
$\frac{1}{h}\left(\frac{1}{20} u(x - 2h) - \frac{1}{2} u(x - h) - \frac{1}{3} u(x)
 + u(x + h) - \frac{1}{4} u(x + 2h) + \frac{1}{30} u(x + 3h)\right)$. -/
noncomputable def compact6FirstLeftBoundary (u : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (1 / h) * ((1 / 20 : ℝ) * u (x - 2 * h) - (1 / 2 : ℝ) * u (x - h) -
    (1 / 3 : ℝ) * u x + u (x + h) - (1 / 4 : ℝ) * u (x + 2 * h) +
    (1 / 30 : ℝ) * u (x + 3 * h))

theorem compact6FirstLeftBoundary_def (u : ℝ → ℝ) (x h : ℝ) :
    compact6FirstLeftBoundary u x h =
      (1 / h) * ((1 / 20 : ℝ) * u (x - 2 * h) - (1 / 2 : ℝ) * u (x - h) -
        (1 / 3 : ℝ) * u x + u (x + h) - (1 / 4 : ℝ) * u (x + 2 * h) +
        (1 / 30 : ℝ) * u (x + 3 * h)) := by
  simp only [compact6FirstLeftBoundary]

/-- Right one-sided first-derivative stencil at $x_{N-2}$ (`LRRmain.tex:366`):
$\frac{1}{h}\left(-\frac{1}{20} u(x + 2h) + \frac{1}{2} u(x + h) + \frac{1}{3} u(x)
 - u(x - h) + \frac{1}{4} u(x - 2h) - \frac{1}{30} u(x - 3h)\right)$. -/
noncomputable def compact6FirstRightBoundary (u : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (1 / h) * (-(1 / 20 : ℝ) * u (x + 2 * h) + (1 / 2 : ℝ) * u (x + h) +
    (1 / 3 : ℝ) * u x - u (x - h) + (1 / 4 : ℝ) * u (x - 2 * h) -
    (1 / 30 : ℝ) * u (x - 3 * h))

theorem compact6FirstRightBoundary_def (u : ℝ → ℝ) (x h : ℝ) :
    compact6FirstRightBoundary u x h =
      (1 / h) * (-(1 / 20 : ℝ) * u (x + 2 * h) + (1 / 2 : ℝ) * u (x + h) +
        (1 / 3 : ℝ) * u x - u (x - h) + (1 / 4 : ℝ) * u (x - 2 * h) -
        (1 / 30 : ℝ) * u (x - 3 * h)) := by
  simp only [compact6FirstRightBoundary]

/-- Left one-sided second-derivative stencil at $x_3$ (`LRRmain.tex:404`):
$\frac{1}{h^2}\left(-\frac{1}{12} u(x - 2h) + \frac{4}{3} u(x - h) - \frac{5}{2} u(x)
 + \frac{4}{3} u(x + h) - \frac{1}{12} u(x + 2h)\right)$. -/
noncomputable def compact6SecondLeftBoundary (u : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (1 / h ^ 2) * (-(1 / 12 : ℝ) * u (x - 2 * h) + (4 / 3 : ℝ) * u (x - h) -
    (5 / 2 : ℝ) * u x + (4 / 3 : ℝ) * u (x + h) - (1 / 12 : ℝ) * u (x + 2 * h))

theorem compact6SecondLeftBoundary_def (u : ℝ → ℝ) (x h : ℝ) :
    compact6SecondLeftBoundary u x h =
      (1 / h ^ 2) * (-(1 / 12 : ℝ) * u (x - 2 * h) + (4 / 3 : ℝ) * u (x - h) -
        (5 / 2 : ℝ) * u x + (4 / 3 : ℝ) * u (x + h) - (1 / 12 : ℝ) * u (x + 2 * h)) := by
  simp only [compact6SecondLeftBoundary]

/-- Right one-sided second-derivative stencil at $x_{N-2}$ (`LRRmain.tex:405`):
$\frac{1}{h^2}\left(-\frac{1}{12} u(x + 2h) + \frac{4}{3} u(x + h) - \frac{5}{2} u(x)
 + \frac{4}{3} u(x - h) - \frac{1}{12} u(x - 2h)\right)$. -/
noncomputable def compact6SecondRightBoundary (u : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (1 / h ^ 2) * (-(1 / 12 : ℝ) * u (x + 2 * h) + (4 / 3 : ℝ) * u (x + h) -
    (5 / 2 : ℝ) * u x + (4 / 3 : ℝ) * u (x - h) - (1 / 12 : ℝ) * u (x - 2 * h))

theorem compact6SecondRightBoundary_def (u : ℝ → ℝ) (x h : ℝ) :
    compact6SecondRightBoundary u x h =
      (1 / h ^ 2) * (-(1 / 12 : ℝ) * u (x + 2 * h) + (4 / 3 : ℝ) * u (x + h) -
        (5 / 2 : ℝ) * u x + (4 / 3 : ℝ) * u (x - h) - (1 / 12 : ℝ) * u (x - 2 * h)) := by
  simp only [compact6SecondRightBoundary]

/-! ### Compact6 Tridiagonal & Pentadiagonal Matrices -/

/-- Symmetric tridiagonal matrix $\mathcal{A}_1 \in \mathbb{R}^{N \times N}$ (`LRRmain.tex:245`)
with diagonal $1$ and first off-diagonals $1/3$. -/
noncomputable def compact6A1 (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 / 3
    else 0

@[simp]
theorem compact6A1_apply (N : ℕ) (i j : Fin N) :
    compact6A1 N i j =
      if i = j then 1
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 / 3
      else 0 := by
  simp only [compact6A1, Matrix.of_apply]

/-- Skew-symmetric pentadiagonal matrix $\mathcal{B}_1 \in \mathbb{R}^{N \times N}$
(`LRRmain.tex:254`) with superdiagonals $7/9, 1/36$ and subdiagonals $-7/9, -1/36$. -/
noncomputable def compact6B1 (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 = j then 7 / 9
    else if (j : ℕ) + 1 = i then -(7 / 9)
    else if (i : ℕ) + 2 = j then 1 / 36
    else if (j : ℕ) + 2 = i then -(1 / 36)
    else 0

@[simp]
theorem compact6B1_apply (N : ℕ) (i j : Fin N) :
    compact6B1 N i j =
      if (i : ℕ) + 1 = j then 7 / 9
      else if (j : ℕ) + 1 = i then -(7 / 9)
      else if (i : ℕ) + 2 = j then 1 / 36
      else if (j : ℕ) + 2 = i then -(1 / 36)
      else 0 := by
  simp only [compact6B1, Matrix.of_apply]

/-- Symmetric tridiagonal matrix $\mathcal{A}_2 \in \mathbb{R}^{N \times N}$ (`LRRmain.tex:282`)
with diagonal $1$ and first off-diagonals $2/11$. -/
noncomputable def compact6A2 (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 2 / 11
    else 0

@[simp]
theorem compact6A2_apply (N : ℕ) (i j : Fin N) :
    compact6A2 N i j =
      if i = j then 1
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 2 / 11
      else 0 := by
  simp only [compact6A2, Matrix.of_apply]

/-- Symmetric pentadiagonal matrix $\mathcal{B}_2 \in \mathbb{R}^{N \times N}$ (`LRRmain.tex:291`)
with diagonal $-51/22$, first off-diagonals $12/11$, and second off-diagonals $3/44$. -/
noncomputable def compact6B2 (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -(51 / 22)
    else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 12 / 11
    else if (i : ℕ) + 2 = j ∨ (j : ℕ) + 2 = i then 3 / 44
    else 0

@[simp]
theorem compact6B2_apply (N : ℕ) (i j : Fin N) :
    compact6B2 N i j =
      if i = j then -(51 / 22)
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 12 / 11
      else if (i : ℕ) + 2 = j ∨ (j : ℕ) + 2 = i then 3 / 44
      else 0 := by
  simp only [compact6B2, Matrix.of_apply]

/-- Boundary-corrected first-derivative matrix $\mathbf{A}_1 \in \mathbb{R}^{M \times M}$
(`LRRmain.tex:374`) for interior unknowns $u_3, \dots, u_{N-2}$ ($M = N - 4$). -/
noncomputable def compact6BoundaryA1 (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = M then
      if i = j then 1 else 0
    else
      compact6A1 M i j

@[simp]
theorem compact6BoundaryA1_apply (M : ℕ) (i j : Fin M) :
    compact6BoundaryA1 M i j =
      if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = M then
        if i = j then 1 else 0
      else
        compact6A1 M i j := by
  simp only [compact6BoundaryA1, Matrix.of_apply]

/-- Boundary-corrected first-derivative matrix $\mathbf{B}_1 \in \mathbb{R}^{M \times M}$
(`LRRmain.tex:386`, with the consistent $-1$ subdiagonal entry at the last row from
`LRRmain.tex:366`). -/
noncomputable def compact6BoundaryB1 (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then -(1 / 3)
      else if (j : ℕ) = 1 then 1
      else if (j : ℕ) = 2 then -(1 / 4)
      else if (j : ℕ) = 3 then 1 / 30
      else 0
    else if (i : ℕ) + 1 = M then
      if (j : ℕ) + 4 = M then -(1 / 30)
      else if (j : ℕ) + 3 = M then 1 / 4
      else if (j : ℕ) + 2 = M then -1
      else if (j : ℕ) + 1 = M then 1 / 3
      else 0
    else
      compact6B1 M i j

@[simp]
theorem compact6BoundaryB1_apply (M : ℕ) (i j : Fin M) :
    compact6BoundaryB1 M i j =
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then -(1 / 3)
        else if (j : ℕ) = 1 then 1
        else if (j : ℕ) = 2 then -(1 / 4)
        else if (j : ℕ) = 3 then 1 / 30
        else 0
      else if (i : ℕ) + 1 = M then
        if (j : ℕ) + 4 = M then -(1 / 30)
        else if (j : ℕ) + 3 = M then 1 / 4
        else if (j : ℕ) + 2 = M then -1
        else if (j : ℕ) + 1 = M then 1 / 3
        else 0
      else
        compact6B1 M i j := by
  simp only [compact6BoundaryB1, Matrix.of_apply]

/-- Printed version of $\mathbf{B}_1 \in \mathbb{R}^{M \times M}$ in `LRRmain.tex:395`, which
prints $-1/36$ in entry $(M - 1, M - 2)$ instead of $-1$. -/
noncomputable def compact6BoundaryB1Printed (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 = M ∧ (j : ℕ) + 2 = M then -(1 / 36)
    else compact6BoundaryB1 M i j

@[simp]
theorem compact6BoundaryB1Printed_apply (M : ℕ) (i j : Fin M) :
    compact6BoundaryB1Printed M i j =
      if (i : ℕ) + 1 = M ∧ (j : ℕ) + 2 = M then -(1 / 36)
      else compact6BoundaryB1 M i j := by
  simp only [compact6BoundaryB1Printed, Matrix.of_apply]

/-- Boundary-corrected second-derivative matrix $\mathbf{A}_2 \in \mathbb{R}^{M \times M}$
(`LRRmain.tex:414`). -/
noncomputable def compact6BoundaryA2 (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = M then
      if i = j then 1 else 0
    else
      compact6A2 M i j

@[simp]
theorem compact6BoundaryA2_apply (M : ℕ) (i j : Fin M) :
    compact6BoundaryA2 M i j =
      if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = M then
        if i = j then 1 else 0
      else
        compact6A2 M i j := by
  simp only [compact6BoundaryA2, Matrix.of_apply]

/-- Boundary-corrected second-derivative matrix $\mathbf{B}_2 \in \mathbb{R}^{M \times M}$
(`LRRmain.tex:426`). -/
noncomputable def compact6BoundaryB2 (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then -(5 / 2)
      else if (j : ℕ) = 1 then 4 / 3
      else if (j : ℕ) = 2 then -(1 / 12)
      else 0
    else if (i : ℕ) + 1 = M then
      if (j : ℕ) + 3 = M then -(1 / 12)
      else if (j : ℕ) + 2 = M then 4 / 3
      else if (j : ℕ) + 1 = M then -(5 / 2)
      else 0
    else
      compact6B2 M i j

@[simp]
theorem compact6BoundaryB2_apply (M : ℕ) (i j : Fin M) :
    compact6BoundaryB2 M i j =
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then -(5 / 2)
        else if (j : ℕ) = 1 then 4 / 3
        else if (j : ℕ) = 2 then -(1 / 12)
        else 0
      else if (i : ℕ) + 1 = M then
        if (j : ℕ) + 3 = M then -(1 / 12)
        else if (j : ℕ) + 2 = M then 4 / 3
        else if (j : ℕ) + 1 = M then -(5 / 2)
        else 0
      else
        compact6B2 M i j := by
  simp only [compact6BoundaryB2, Matrix.of_apply]

/-- Boundary correction vector $\mathbf{C}_1 \in \mathbb{R}^M$ (`LRRmain.tex:399`) determined by
the boundary grid values $(u_1, u_2, u_{N-1}, u_N)$. -/
noncomputable def compact6BoundaryC1 (M : ℕ) (u₁ u₂ uN1 uN : ℝ) : Fin M → ℝ :=
  fun i ↦
    if (i : ℕ) = 0 then (1 / 20 : ℝ) * u₁ - (1 / 2 : ℝ) * u₂
    else if (i : ℕ) = 1 then -(1 / 36 : ℝ) * u₂
    else if (i : ℕ) + 2 = M then (1 / 36 : ℝ) * uN1
    else if (i : ℕ) + 1 = M then -(1 / 20 : ℝ) * uN + (1 / 2 : ℝ) * uN1
    else 0

@[simp]
theorem compact6BoundaryC1_apply (M : ℕ) (u₁ u₂ uN1 uN : ℝ) (i : Fin M) :
    compact6BoundaryC1 M u₁ u₂ uN1 uN i =
      if (i : ℕ) = 0 then (1 / 20 : ℝ) * u₁ - (1 / 2 : ℝ) * u₂
      else if (i : ℕ) = 1 then -(1 / 36 : ℝ) * u₂
      else if (i : ℕ) + 2 = M then (1 / 36 : ℝ) * uN1
      else if (i : ℕ) + 1 = M then -(1 / 20 : ℝ) * uN + (1 / 2 : ℝ) * uN1
      else 0 := by
  simp only [compact6BoundaryC1]

/-- Boundary correction vector $\mathbf{C}_2 \in \mathbb{R}^M$ (`LRRmain.tex:440`) determined by
the boundary grid values $(u_1, u_2, u_{N-1}, u_N)$. -/
noncomputable def compact6BoundaryC2 (M : ℕ) (u₁ u₂ uN1 uN : ℝ) : Fin M → ℝ :=
  fun i ↦
    if (i : ℕ) = 0 then -(1 / 12 : ℝ) * u₁ + (4 / 3 : ℝ) * u₂
    else if (i : ℕ) = 1 then (3 / 44 : ℝ) * u₂
    else if (i : ℕ) + 2 = M then (3 / 44 : ℝ) * uN1
    else if (i : ℕ) + 1 = M then -(1 / 12 : ℝ) * uN + (4 / 3 : ℝ) * uN1
    else 0

@[simp]
theorem compact6BoundaryC2_apply (M : ℕ) (u₁ u₂ uN1 uN : ℝ) (i : Fin M) :
    compact6BoundaryC2 M u₁ u₂ uN1 uN i =
      if (i : ℕ) = 0 then -(1 / 12 : ℝ) * u₁ + (4 / 3 : ℝ) * u₂
      else if (i : ℕ) = 1 then (3 / 44 : ℝ) * u₂
      else if (i : ℕ) + 2 = M then (3 / 44 : ℝ) * uN1
      else if (i : ℕ) + 1 = M then -(1 / 12 : ℝ) * uN + (4 / 3 : ℝ) * uN1
      else 0 := by
  simp only [compact6BoundaryC2]

/-! ### Row Diagonal Dominance & Invertibility of Compact6 Tridiagonal Matrices -/

private lemma sum_ite_inj_le {N : ℕ} (f : Fin N → ℕ) (hf : Function.Injective f) (k : ℕ)
    {c : ℝ} (hc : 0 ≤ c) :
    (∑ j : Fin N, if f j = k then c else 0) ≤ c := by
  have hcard : (Finset.univ.filter (fun j : Fin N ↦ f j = k)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hf (ha.trans hb.symm)
  calc
    (∑ j : Fin N, if f j = k then c else 0)
      = ∑ _j ∈ Finset.univ.filter (fun j : Fin N ↦ f j = k), c := by
          rw [← Finset.sum_filter]
    _ = ((Finset.univ.filter (fun j : Fin N ↦ f j = k)).card : ℝ) * c := by
          simp
    _ ≤ (1 : ℝ) * c := by
          gcongr
          exact_mod_cast hcard
    _ = c := one_mul c

private lemma rowDomMargin_tridiag_ge {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hdiag : ∀ i, A i i = 1)
    (hoff : ∀ i j, i ≠ j → ‖A i j‖ ≤ if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then c else 0)
    (i : Fin N) :
    1 - 2 * c ≤ A.rowDomMargin i := by
  rw [Matrix.rowDomMargin_def, hdiag i, Real.norm_eq_abs, abs_one, Matrix.offDiagRowSum_def]
  have hsum_le : ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤
      ∑ j ∈ Finset.univ.erase i, (if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then c else 0) :=
    Finset.sum_le_sum fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
  have hbound : ∑ j ∈ Finset.univ.erase i,
      (if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then c else 0) ≤ 2 * c := by
    have hsplit : ∀ j : Fin N,
        (if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then c else 0) ≤
          (if (i : ℕ) + 1 = j then c else 0) +
          (if (j : ℕ) + 1 = i then c else 0) := by
      intro j
      split_ifs <;> simp_all
    calc
      ∑ j ∈ Finset.univ.erase i, (if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then c else 0)
        ≤ ∑ j ∈ Finset.univ.erase i,
            ((if (i : ℕ) + 1 = j then c else 0) +
              (if (j : ℕ) + 1 = i then c else 0)) :=
          Finset.sum_le_sum fun j _ ↦ hsplit j
      _ ≤ ∑ j : Fin N,
            ((if (i : ℕ) + 1 = j then c else 0) +
              (if (j : ℕ) + 1 = i then c else 0)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
          intro j _ _
          positivity
      _ = (∑ j : Fin N, if (j : ℕ) = (i : ℕ) + 1 then c else 0) +
          (∑ j : Fin N, if (j : ℕ) + 1 = (i : ℕ) then c else 0) := by
          simp_rw [@eq_comm ℕ ((i : ℕ) + 1)]
          exact Finset.sum_add_distrib
      _ ≤ c + c := add_le_add
          (sum_ite_inj_le (fun j : Fin N ↦ (j : ℕ)) Fin.val_injective ((i : ℕ) + 1) hc)
          (sum_ite_inj_le (fun j : Fin N ↦ (j : ℕ) + 1)
            (fun a b h ↦ Fin.ext (Nat.succ.inj h)) (i : ℕ) hc)
      _ = 2 * c := by ring
  linarith

/-- Every row of $\mathcal{A}_1$ has diagonal dominance margin at least $1/3$. -/
theorem rowDomMargin_compact6A1 (N : ℕ) (i : Fin N) :
    (1 / 3 : ℝ) ≤ (compact6A1 N).rowDomMargin i := by
  have h := rowDomMargin_tridiag_ge (compact6A1 N) (c := 1 / 3) (by norm_num)
    (fun k ↦ by simp)
    (fun a b hab ↦ by
      simp only [compact6A1_apply, hab, ↓reduceIte, Real.norm_eq_abs]
      split_ifs <;> norm_num) i
  linarith

/-- The tridiagonal matrix $\mathcal{A}_1 \in \mathbb{R}^{N \times N}$ (`LRRmain.tex:245`) is
invertible (`IsUnit`) for every $N$. -/
theorem isUnit_compact6A1 (N : ℕ) : IsUnit (compact6A1 N) :=
  Matrix.isUnit_of_pos_le_rowDomMargin (by norm_num : (0 : ℝ) < 1 / 3) (rowDomMargin_compact6A1 N)

/-- The inverse of $\mathcal{A}_1$ has $\ell^\infty$ operator bound
$\|\mathcal{A}_1^{-1} y\|_\infty \le 3 \|y\|_\infty$. -/
theorem norm_inv_mulVec_compact6A1_le (N : ℕ) (y : Fin N → ℝ) :
    ‖Matrix.mulVec (compact6A1 N)⁻¹ y‖ ≤ 3 * ‖y‖ := by
  have h := Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin
    (by norm_num : (0 : ℝ) < 1 / 3) (rowDomMargin_compact6A1 N) y
  linarith

/-- Every row of $\mathcal{A}_2$ has diagonal dominance margin at least $7/11$. -/
theorem rowDomMargin_compact6A2 (N : ℕ) (i : Fin N) :
    (7 / 11 : ℝ) ≤ (compact6A2 N).rowDomMargin i := by
  have h := rowDomMargin_tridiag_ge (compact6A2 N) (c := 2 / 11) (by norm_num)
    (fun k ↦ by simp)
    (fun a b hab ↦ by
      simp only [compact6A2_apply, hab, ↓reduceIte, Real.norm_eq_abs]
      split_ifs <;> norm_num) i
  linarith

/-- The tridiagonal matrix $\mathcal{A}_2 \in \mathbb{R}^{N \times N}$ (`LRRmain.tex:282`) is
invertible (`IsUnit`) for every $N$. -/
theorem isUnit_compact6A2 (N : ℕ) : IsUnit (compact6A2 N) :=
  Matrix.isUnit_of_pos_le_rowDomMargin (by norm_num : (0 : ℝ) < 7 / 11) (rowDomMargin_compact6A2 N)

/-- The inverse of $\mathcal{A}_2$ has $\ell^\infty$ operator bound
$\|\mathcal{A}_2^{-1} y\|_\infty \le \frac{11}{7} \|y\|_\infty$. -/
theorem norm_inv_mulVec_compact6A2_le (N : ℕ) (y : Fin N → ℝ) :
    ‖Matrix.mulVec (compact6A2 N)⁻¹ y‖ ≤ (11 / 7 : ℝ) * ‖y‖ := by
  have h := Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin
    (by norm_num : (0 : ℝ) < 7 / 11) (rowDomMargin_compact6A2 N) y
  linarith

/-- The boundary-corrected matrix $\mathbf{A}_1 \in \mathbb{R}^{M \times M}$ (`LRRmain.tex:374`)
is invertible for every $M$. -/
theorem isUnit_compact6BoundaryA1 (M : ℕ) : IsUnit (compact6BoundaryA1 M) := by
  refine Matrix.isUnit_of_pos_le_rowDomMargin (by norm_num : (0 : ℝ) < 1 / 3) fun i ↦ ?_
  have h := rowDomMargin_tridiag_ge (compact6BoundaryA1 M) (c := 1 / 3) (by norm_num)
    (fun k ↦ by simp)
    (fun a b hab ↦ by
      simp only [compact6BoundaryA1_apply, compact6A1_apply, hab, ↓reduceIte, Real.norm_eq_abs]
      split_ifs <;> norm_num) i
  linarith

/-- The boundary-corrected matrix $\mathbf{A}_2 \in \mathbb{R}^{M \times M}$ (`LRRmain.tex:414`)
is invertible for every $M$. -/
theorem isUnit_compact6BoundaryA2 (M : ℕ) : IsUnit (compact6BoundaryA2 M) := by
  refine Matrix.isUnit_of_pos_le_rowDomMargin (by norm_num : (0 : ℝ) < 7 / 11) fun i ↦ ?_
  have h := rowDomMargin_tridiag_ge (compact6BoundaryA2 M) (c := 2 / 11) (by norm_num)
    (fun k ↦ by simp)
    (fun a b hab ↦ by
      simp only [compact6BoundaryA2_apply, compact6A2_apply, hab, ↓reduceIte, Real.norm_eq_abs]
      split_ifs <;> norm_num) i
  linarith

/-! ### Von Neumann Stability Symbols & Amplification Factors -/

/-- Trigonometric symbol $P(\theta) = \frac{48 \cos\theta + 3 \cos(2\theta) - 51}{11 + 4\cos\theta}$
from `LRRmain.tex:537`. -/
noncomputable def symbolP (θ : ℝ) : ℝ :=
  (48 * Real.cos θ + 3 * Real.cos (2 * θ) - 51) / (11 + 4 * Real.cos θ)

theorem symbolP_def (θ : ℝ) :
    symbolP θ =
      (48 * Real.cos θ + 3 * Real.cos (2 * θ) - 51) / (11 + 4 * Real.cos θ) := by
  simp only [symbolP]

/-- Trigonometric symbol $Q(\theta) = \frac{28 \sin\theta + \sin(2\theta)}{3 + 2\cos\theta}$
from `LRRmain.tex:537`. -/
noncomputable def symbolQ (θ : ℝ) : ℝ :=
  (28 * Real.sin θ + Real.sin (2 * θ)) / (3 + 2 * Real.cos θ)

theorem symbolQ_def (θ : ℝ) :
    symbolQ θ =
      (28 * Real.sin θ + Real.sin (2 * θ)) / (3 + 2 * Real.cos θ) := by
  simp only [symbolQ]

/-- Semi-discrete amplification factor $\mathcal{C}(\theta)$ (`LRRmain.tex:496`) for the linear
Sobolev-type equation $u_t + \alpha u_x = \gamma u_{xx} + \delta u_{xxt}$:
$\mathcal{C}(\theta) = \frac{\frac{\gamma P(\theta)}{2 h^2} - \frac{i \alpha Q(\theta)}{6 h}}
{1 - \frac{\delta P(\theta)}{2 h^2}}$. -/
noncomputable def amplificationFactor (α γ δ h θ : ℝ) : ℂ :=
  (Complex.ofReal (γ * symbolP θ / (2 * h ^ 2)) -
      Complex.I * Complex.ofReal (α * symbolQ θ / (6 * h))) /
    Complex.ofReal (1 - δ * symbolP θ / (2 * h ^ 2))

theorem amplificationFactor_def (α γ δ h θ : ℝ) :
    amplificationFactor α γ δ h θ =
      (Complex.ofReal (γ * symbolP θ / (2 * h ^ 2)) -
          Complex.I * Complex.ofReal (α * symbolQ θ / (6 * h))) /
        Complex.ofReal (1 - δ * symbolP θ / (2 * h ^ 2)) := by
  simp only [amplificationFactor]

/-- Fully discrete forward-Euler Compact6 amplification factor $\mathcal{L}(\theta)$
(`LRRmain.tex:527`, ):
$\mathcal{L}(\theta) = \frac{1 + \frac{\gamma\tau - \delta}{2 h^2} P(\theta)
 - \frac{i \alpha \tau}{6 h} Q(\theta)}{1 - \frac{\delta}{2 h^2} P(\theta)}$. -/
noncomputable def discreteAmplification (α γ δ h τ θ : ℝ) : ℂ :=
  (Complex.ofReal (1 + (γ * τ - δ) * symbolP θ / (2 * h ^ 2)) -
      Complex.I * Complex.ofReal (α * τ * symbolQ θ / (6 * h))) /
    Complex.ofReal (1 - δ * symbolP θ / (2 * h ^ 2))

theorem discreteAmplification_def (α γ δ h τ θ : ℝ) :
    discreteAmplification α γ δ h τ θ =
      (Complex.ofReal (1 + (γ * τ - δ) * symbolP θ / (2 * h ^ 2)) -
          Complex.I * Complex.ofReal (α * τ * symbolQ θ / (6 * h))) /
        Complex.ofReal (1 - δ * symbolP θ / (2 * h ^ 2)) := by
  simp only [discreteAmplification]

/-- Single discrete Fourier mode $u_j(t) = \hat{u}(t) e^{i j \theta}$ (`LRRmain.tex:469`,
). -/
noncomputable def fourierMode (uhat : ℝ → ℂ) (θ : ℝ) (j : ℤ) (t : ℝ) : ℂ :=
  uhat t * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))

theorem fourierMode_def (uhat : ℝ → ℂ) (θ : ℝ) (j : ℤ) (t : ℝ) :
    fourierMode uhat θ j t = uhat t * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
  simp only [fourierMode]

end Papers.arxiv_2411_18445
