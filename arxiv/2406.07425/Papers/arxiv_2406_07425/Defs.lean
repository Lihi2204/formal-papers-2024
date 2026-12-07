module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marianna Euler, Norbert Euler, "On
   2nd-order fully-nonlinear equations with links to 3rd-order fully-nonlinear equations",
   arXiv:2406.07425 (v2), https://arxiv.org/abs/2406.07425v2, DOI:
   https://doi.org/10.46298/ocnmp.13765. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Core Definitions for Second- and Third-Order Fully-Nonlinear Evolution Equations

This module establishes the shared differential-analytic carriers and operators for the
formalization of `arXiv:2406.07425v2` under standard Lean axioms:

- evaluation of second- and third-order scalar evolution right-hand sides on smooth profiles
  $u : \mathbb{R} \to \mathbb{R}$, together with genuine spacetime PDE solution predicates
  `IsSecondOrderSolOn` and `IsThirdOrderSolOn`;
- the Möbius-rational second-order form $F(u, u_x, u_{xx}) = -A(u, u_x)/(u_{xx} + B(u, u_x))
  + C(u, u_x)$ (`rationalSecondOrderRHS`) and the Schwarzian expression in $u_{xx}$ bridged to
  `Dynamics.schwarzian`;
- partial derivatives, the spatial Fréchet linearization $F_*[u]$, the full spacetime
  linearization $L_E[u]$ for $E = u_t - F(u, u_x, u_{xx})$, evolutionary time derivatives along
  the flow $E = 0$, the Lie-Bäcklund invariance residual $\left. L_E \eta \right|_{E=0}$, and
  the general third-order generator ansatz;
- first-order differential (`FirstOrderDiffOp`) and integro-differential (`IntegroDiffOp`)
  recursion operators acting on smooth functions via `deriv` and `intervalIntegral`, together
  with iterated hierarchy flows $u_{t_m} = R^m[u] u_t$;
- multivariable chain-rule lemmas and fifth-order Taylor jet polynomials on $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2406_07425.evalSecondOrder`, `Papers.arxiv_2406_07425.evalThirdOrder`
- `Papers.arxiv_2406_07425.IsSecondOrderSolOn`, `Papers.arxiv_2406_07425.IsThirdOrderSolOn`
- `Papers.arxiv_2406_07425.rationalSecondOrderRHS`,
  `Papers.arxiv_2406_07425.schwarzianUxxExpr`
- `Papers.arxiv_2406_07425.frechetDeriv2`, `Papers.arxiv_2406_07425.linearizeE`,
  `Papers.arxiv_2406_07425.dtAlongFlow2`, `Papers.arxiv_2406_07425.dtAlongFlow3`,
  `Papers.arxiv_2406_07425.lieBacklundResidual`,
  `Papers.arxiv_2406_07425.IsLieBacklundSymmetryOn`,
  `Papers.arxiv_2406_07425.generalThirdOrderGenerator`
- `Papers.arxiv_2406_07425.FirstOrderDiffOp`,
  `Papers.arxiv_2406_07425.IsDiffRecursionOpOn`,
  `Papers.arxiv_2406_07425.IntegroDiffOp`,
  `Papers.arxiv_2406_07425.IsIntegroRecursionOpOn`
- `Papers.arxiv_2406_07425.jetPoly5`, `Papers.arxiv_2406_07425.hasDerivAt_comp2`,
  `Papers.arxiv_2406_07425.hasDerivAt_comp3`, `Papers.arxiv_2406_07425.hasDerivAt_comp5`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v2`), Section 2:
  - `\label{F-general}` (lines 428–435): `evalSecondOrder`, `IsSecondOrderSolOn`,
    `FirstOrderDiffOp.hierarchyFlow`
  - `\label{SW-F}` (lines 453–458): `schwarzianUxxExpr`, `schwarzianUxxExpr_eq_schwarzian`
  - `\label{F-ABC}` (lines 462–464): `rationalSecondOrderRHS`
  - `\label{LB-Gen3}` and lines 473–496: `evalThirdOrder`, `frechetDeriv2`, `linearizeE`,
    `dtAlongFlow3`, `lieBacklundResidual`, `IsLieBacklundSymmetryOn`,
    `generalThirdOrderGenerator`
  - `\label{Gen-R-Diff-2}`, and lines 511–524: `FirstOrderDiffOp`,
    `IsDiffRecursionOpOn`, `IntegroDiffOp`, `IsIntegroRecursionOpOn`

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3 notes.
-/

public section

namespace Papers.arxiv_2406_07425

open Set MeasureTheory intervalIntegral

/-! ### Jet evaluation and evolution PDE solution predicates -/

/-- Evaluates a second-order evolution right-hand side $F(u, u_x, u_{xx})$ on a spatial profile
$u : \mathbb{R} \to \mathbb{R}$ at $x \in \mathbb{R}$. -/
noncomputable def evalSecondOrder (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  F (u x) (deriv u x) (iteratedDeriv 2 u x)

theorem evalSecondOrder_def (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    evalSecondOrder F u = fun x ↦ F (u x) (deriv u x) (iteratedDeriv 2 u x) := by
  rfl

@[simp, grind =]
theorem evalSecondOrder_apply (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    evalSecondOrder F u x = F (u x) (deriv u x) (iteratedDeriv 2 u x) := by
  rfl

/-- Evaluates a third-order differential function $\Phi(x, u, u_x, u_{xx}, u_{xxx})$ on a spatial
profile $u : \mathbb{R} \to \mathbb{R}$ at $x \in \mathbb{R}$. -/
noncomputable def evalThirdOrder (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  Φ x (u x) (deriv u x) (iteratedDeriv 2 u x) (iteratedDeriv 3 u x)

theorem evalThirdOrder_def (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    evalThirdOrder Φ u =
      fun x ↦ Φ x (u x) (deriv u x) (iteratedDeriv 2 u x) (iteratedDeriv 3 u x) := by
  rfl

@[simp, grind =]
theorem evalThirdOrder_apply (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    evalThirdOrder Φ u x =
      Φ x (u x) (deriv u x) (iteratedDeriv 2 u x) (iteratedDeriv 3 u x) := by
  rfl

/-- A spacetime function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ (written $u\,t\,x$) is a
classical solution of $u_t = F(u, u_x, u_{xx})$ on $\Omega \subseteq \mathbb{R} \times \mathbb{R}$
if at every $(t, x) \in \Omega$ it is differentiable in $t$, $C^2$ in $x$, and satisfies the
evolution equation pointwise. -/
def IsSecondOrderSolOn (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u τ p.2) p.1 ∧
    ContDiffAt ℝ 2 (u p.1) p.2 ∧
    deriv (fun τ ↦ u τ p.2) p.1 = evalSecondOrder F (u p.1) p.2

theorem isSecondOrderSolOn_def (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsSecondOrderSolOn F u Ω =
      (∀ p ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u τ p.2) p.1 ∧
        ContDiffAt ℝ 2 (u p.1) p.2 ∧
        deriv (fun τ ↦ u τ p.2) p.1 = evalSecondOrder F (u p.1) p.2) := by
  rfl

@[simp, grind =]
theorem isSecondOrderSolOn_iff (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsSecondOrderSolOn F u Ω ↔
      ∀ p ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u τ p.2) p.1 ∧
        ContDiffAt ℝ 2 (u p.1) p.2 ∧
        deriv (fun τ ↦ u τ p.2) p.1 = evalSecondOrder F (u p.1) p.2 := by
  rfl

/-- A spacetime function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a classical solution
of $u_t = \Phi(x, u, u_x, u_{xx}, u_{xxx})$ on $\Omega \subseteq \mathbb{R} \times \mathbb{R}$ if
at every $(t, x) \in \Omega$ it is differentiable in $t$, $C^3$ in $x$, and satisfies the
evolution equation pointwise. -/
def IsThirdOrderSolOn (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u τ p.2) p.1 ∧
    ContDiffAt ℝ 3 (u p.1) p.2 ∧
    deriv (fun τ ↦ u τ p.2) p.1 = evalThirdOrder Φ (u p.1) p.2

theorem isThirdOrderSolOn_def (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) :
    IsThirdOrderSolOn Φ u Ω =
      (∀ p ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u τ p.2) p.1 ∧
        ContDiffAt ℝ 3 (u p.1) p.2 ∧
        deriv (fun τ ↦ u τ p.2) p.1 = evalThirdOrder Φ (u p.1) p.2) := by
  rfl

@[simp, grind =]
theorem isThirdOrderSolOn_iff (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) :
    IsThirdOrderSolOn Φ u Ω ↔
      ∀ p ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u τ p.2) p.1 ∧
        ContDiffAt ℝ 3 (u p.1) p.2 ∧
        deriv (fun τ ↦ u τ p.2) p.1 = evalThirdOrder Φ (u p.1) p.2 := by
  rfl

/-- The rational Möbius second-order evolution right-hand side
$F(u, u_x, u_{xx}) = -A(u, u_x) / (u_{xx} + B(u, u_x)) + C(u, u_x)$. -/
noncomputable def rationalSecondOrderRHS (A B C : ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) : ℝ :=
  -A u₀ u₁ / (u₂ + B u₀ u₁) + C u₀ u₁

theorem rationalSecondOrderRHS_def (A B C : ℝ → ℝ → ℝ) :
    rationalSecondOrderRHS A B C = fun u₀ u₁ u₂ ↦ -A u₀ u₁ / (u₂ + B u₀ u₁) + C u₀ u₁ := by
  rfl

@[simp, grind =]
theorem rationalSecondOrderRHS_apply (A B C : ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    rationalSecondOrderRHS A B C u₀ u₁ u₂ = -A u₀ u₁ / (u₂ + B u₀ u₁) + C u₀ u₁ := by
  rfl

/-- The Schwarzian differential expression in the second-derivative variable $u_{xx}$:
$(\partial^3 F / \partial u_{xx}^3)(\partial F / \partial u_{xx})^{-1}
- \frac{3}{2} (\partial^2 F / \partial u_{xx}^2)^2 (\partial F / \partial u_{xx})^{-2}$. -/
noncomputable def schwarzianUxxExpr (F : ℝ → ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) : ℝ :=
  iteratedDeriv 3 (fun z ↦ F u₀ u₁ z) u₂ * (deriv (fun z ↦ F u₀ u₁ z) u₂)⁻¹ -
    (3 / 2 : ℝ) * (iteratedDeriv 2 (fun z ↦ F u₀ u₁ z) u₂) ^ 2 *
      ((deriv (fun z ↦ F u₀ u₁ z) u₂) ^ 2)⁻¹

theorem schwarzianUxxExpr_def (F : ℝ → ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    schwarzianUxxExpr F u₀ u₁ u₂ =
      iteratedDeriv 3 (fun z ↦ F u₀ u₁ z) u₂ * (deriv (fun z ↦ F u₀ u₁ z) u₂)⁻¹ -
        (3 / 2 : ℝ) * (iteratedDeriv 2 (fun z ↦ F u₀ u₁ z) u₂) ^ 2 *
          ((deriv (fun z ↦ F u₀ u₁ z) u₂) ^ 2)⁻¹ := by
  rfl

/-- `schwarzianUxxExpr` coincides identically with `Dynamics.schwarzian` applied to
$z \mapsto F(u_0, u_1, z)$ at $u_2$. -/
@[simp]
theorem schwarzianUxxExpr_eq_schwarzian (F : ℝ → ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    schwarzianUxxExpr F u₀ u₁ u₂ = Dynamics.schwarzian (fun z ↦ F u₀ u₁ z) u₂ := by
  rw [schwarzianUxxExpr_def, Dynamics.schwarzian_def]
  ring

/-! ### Partial derivatives, linearizations, and Lie-Bäcklund symmetries -/

/-- Partial derivative $\partial G / \partial u$ of a two-argument jet function $G(u, u_x)$. -/
noncomputable def partial2U (G : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) : ℝ :=
  deriv (fun w ↦ G w u₁) u₀

/-- Partial derivative $\partial G / \partial u_x$ of a two-argument jet function $G(u, u_x)$. -/
noncomputable def partial2Ux (G : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) : ℝ :=
  deriv (fun w ↦ G u₀ w) u₁

@[simp]
theorem partial2U_apply (G : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) :
    partial2U G u₀ u₁ = deriv (fun w ↦ G w u₁) u₀ := by
  rfl

@[simp]
theorem partial2Ux_apply (G : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) :
    partial2Ux G u₀ u₁ = deriv (fun w ↦ G u₀ w) u₁ := by
  rfl

/-- Partial derivative $\partial F / \partial u$ of $F(u, u_x, u_{xx})$. -/
noncomputable def partialU (F : ℝ → ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) : ℝ :=
  deriv (fun w ↦ F w u₁ u₂) u₀

/-- Partial derivative $\partial F / \partial u_x$ of $F(u, u_x, u_{xx})$. -/
noncomputable def partialUx (F : ℝ → ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) : ℝ :=
  deriv (fun w ↦ F u₀ w u₂) u₁

/-- Partial derivative $\partial F / \partial u_{xx}$ of $F(u, u_x, u_{xx})$. -/
noncomputable def partialUxx (F : ℝ → ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) : ℝ :=
  deriv (fun w ↦ F u₀ u₁ w) u₂

@[simp]
theorem partialU_apply (F : ℝ → ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    partialU F u₀ u₁ u₂ = deriv (fun w ↦ F w u₁ u₂) u₀ := by
  rfl

@[simp]
theorem partialUx_apply (F : ℝ → ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    partialUx F u₀ u₁ u₂ = deriv (fun w ↦ F u₀ w u₂) u₁ := by
  rfl

@[simp]
theorem partialUxx_apply (F : ℝ → ℝ → ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    partialUxx F u₀ u₁ u₂ = deriv (fun w ↦ F u₀ u₁ w) u₂ := by
  rfl

/-- Spatial Fréchet derivative (linearization) $F_*[u](\psi)$ of a second-order right-hand side
$F(u, u_x, u_{xx})$ along a variation $\psi : \mathbb{R} \to \mathbb{R}$:
$(\partial_u F)\psi + (\partial_{u_x} F)\psi_x + (\partial_{u_{xx}} F)\psi_{xx}$. -/
noncomputable def frechetDeriv2 (F : ℝ → ℝ → ℝ → ℝ) (u ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  partialU F (u x) (deriv u x) (iteratedDeriv 2 u x) * ψ x +
    partialUx F (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv ψ x +
    partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) * iteratedDeriv 2 ψ x

theorem frechetDeriv2_def (F : ℝ → ℝ → ℝ → ℝ) (u ψ : ℝ → ℝ) :
    frechetDeriv2 F u ψ = fun x ↦
      partialU F (u x) (deriv u x) (iteratedDeriv 2 u x) * ψ x +
        partialUx F (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv ψ x +
        partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) * iteratedDeriv 2 ψ x := by
  rfl

@[simp, grind =]
theorem frechetDeriv2_apply (F : ℝ → ℝ → ℝ → ℝ) (u ψ : ℝ → ℝ) (x : ℝ) :
    frechetDeriv2 F u ψ x =
      partialU F (u x) (deriv u x) (iteratedDeriv 2 u x) * ψ x +
        partialUx F (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv ψ x +
        partialUxx F (u x) (deriv u x) (iteratedDeriv 2 u x) * iteratedDeriv 2 ψ x := by
  rfl

/-- Full spacetime linearization operator $L_E[u](\psi) = D_t \psi - F_*[u](\psi)$ associated with
$E := u_t - F(u, u_x, u_{xx})$. -/
noncomputable def linearizeE (F : ℝ → ℝ → ℝ → ℝ) (u ψ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun τ ↦ ψ τ x) t - frechetDeriv2 F (u t) (ψ t) x

theorem linearizeE_def (F : ℝ → ℝ → ℝ → ℝ) (u ψ : ℝ → ℝ → ℝ) :
    linearizeE F u ψ = fun t x ↦ deriv (fun τ ↦ ψ τ x) t - frechetDeriv2 F (u t) (ψ t) x := by
  rfl

@[simp, grind =]
theorem linearizeE_apply (F : ℝ → ℝ → ℝ → ℝ) (u ψ : ℝ → ℝ → ℝ) (t x : ℝ) :
    linearizeE F u ψ t x = deriv (fun τ ↦ ψ τ x) t - frechetDeriv2 F (u t) (ψ t) x := by
  rfl

/-- Evolutionary time derivative $\left. D_t G \right|_{E=0}[u]$ of a second-order jet function
$G(u, u_x, u_{xx})$ along the flow $u_t = F(u, u_x, u_{xx})$. -/
noncomputable def dtAlongFlow2 (F G : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  partialU G (u x) (deriv u x) (iteratedDeriv 2 u x) * evalSecondOrder F u x +
    partialUx G (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv (evalSecondOrder F u) x +
    partialUxx G (u x) (deriv u x) (iteratedDeriv 2 u x) *
      iteratedDeriv 2 (evalSecondOrder F u) x

theorem dtAlongFlow2_def (F G : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    dtAlongFlow2 F G u = fun x ↦
      partialU G (u x) (deriv u x) (iteratedDeriv 2 u x) * evalSecondOrder F u x +
        partialUx G (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv (evalSecondOrder F u) x +
        partialUxx G (u x) (deriv u x) (iteratedDeriv 2 u x) *
          iteratedDeriv 2 (evalSecondOrder F u) x := by
  rfl

@[simp, grind =]
theorem dtAlongFlow2_apply (F G : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    dtAlongFlow2 F G u x =
      partialU G (u x) (deriv u x) (iteratedDeriv 2 u x) * evalSecondOrder F u x +
        partialUx G (u x) (deriv u x) (iteratedDeriv 2 u x) * deriv (evalSecondOrder F u) x +
        partialUxx G (u x) (deriv u x) (iteratedDeriv 2 u x) *
          iteratedDeriv 2 (evalSecondOrder F u) x := by
  rfl

/-- Evolutionary time derivative $\left. D_t \eta \right|_{E=0}[u]$ of a third-order generator
$\eta(x, u, u_x, u_{xx}, u_{xxx})$ along the flow $u_t = F(u, u_x, u_{xx})$. -/
noncomputable def dtAlongFlow3 (F : ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  let u₀ := u x
  let u₁ := deriv u x
  let u₂ := iteratedDeriv 2 u x
  let u₃ := iteratedDeriv 3 u x
  deriv (fun w ↦ η x w u₁ u₂ u₃) u₀ * evalSecondOrder F u x +
    deriv (fun w ↦ η x u₀ w u₂ u₃) u₁ * deriv (evalSecondOrder F u) x +
    deriv (fun w ↦ η x u₀ u₁ w u₃) u₂ * iteratedDeriv 2 (evalSecondOrder F u) x +
    deriv (fun w ↦ η x u₀ u₁ u₂ w) u₃ * iteratedDeriv 3 (evalSecondOrder F u) x

theorem dtAlongFlow3_def (F : ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    dtAlongFlow3 F η u x =
      deriv (fun w ↦ η x w (deriv u x) (iteratedDeriv 2 u x) (iteratedDeriv 3 u x)) (u x) *
          evalSecondOrder F u x +
        deriv (fun w ↦ η x (u x) w (iteratedDeriv 2 u x) (iteratedDeriv 3 u x)) (deriv u x) *
          deriv (evalSecondOrder F u) x +
        deriv (fun w ↦ η x (u x) (deriv u x) w (iteratedDeriv 3 u x)) (iteratedDeriv 2 u x) *
          iteratedDeriv 2 (evalSecondOrder F u) x +
        deriv (fun w ↦ η x (u x) (deriv u x) (iteratedDeriv 2 u x) w) (iteratedDeriv 3 u x) *
          iteratedDeriv 3 (evalSecondOrder F u) x := by
  rfl

/-- The Lie-Bäcklund invariance residual $\left. L_E \eta \right|_{E=0}[u] =
\left. D_t \eta \right|_{E=0}[u] - F_*[u](\eta[u])$ for $E = u_t - F(u, u_x, u_{xx})$. -/
noncomputable def lieBacklundResidual (F : ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  dtAlongFlow3 F η u x - frechetDeriv2 F u (evalThirdOrder η u) x

theorem lieBacklundResidual_def (F : ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    lieBacklundResidual F η u =
      fun x ↦ dtAlongFlow3 F η u x - frechetDeriv2 F u (evalThirdOrder η u) x := by
  rfl

@[simp, grind =]
theorem lieBacklundResidual_apply (F : ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    lieBacklundResidual F η u x =
      dtAlongFlow3 F η u x - frechetDeriv2 F u (evalThirdOrder η u) x := by
  rfl

/-- A third-order generator $\eta(x, u, u_x, u_{xx}, u_{xxx})$ is a Lie-Bäcklund symmetry of
$u_t = F(u, u_x, u_{xx})$ over the jet domain $U \subseteq \mathbb{R}^4$ (in coordinates
$(x, u, u_x, u_{xx})$) if $\left. L_E \eta \right|_{E=0}[u](x) = 0$ for every $C^5$ spatial
profile $u : \mathbb{R} \to \mathbb{R}$ and every $x \in \mathbb{R}$ whose second-order jet lies
in $U$. -/
def IsLieBacklundSymmetryOn (F : ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ × ℝ × ℝ)) : Prop :=
  ∀ u : ℝ → ℝ, ContDiff ℝ 5 u → ∀ x : ℝ,
    (x, u x, deriv u x, iteratedDeriv 2 u x) ∈ U → lieBacklundResidual F η u x = 0

theorem isLieBacklundSymmetryOn_def (F : ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsLieBacklundSymmetryOn F η U =
      (∀ u : ℝ → ℝ, ContDiff ℝ 5 u → ∀ x : ℝ,
        (x, u x, deriv u x, iteratedDeriv 2 u x) ∈ U → lieBacklundResidual F η u x = 0) := by
  rfl

@[simp, grind =]
theorem isLieBacklundSymmetryOn_iff (F : ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsLieBacklundSymmetryOn F η U ↔
      ∀ u : ℝ → ℝ, ContDiff ℝ 5 u → ∀ x : ℝ,
        (x, u x, deriv u x, iteratedDeriv 2 u x) ∈ U → lieBacklundResidual F η u x = 0 := by
  rfl

/-- General third-order Lie-Bäcklund symmetry generator ansatz for
$u_t = -A(u, u_x)/(u_{xx} + B(u, u_x)) + C(u, u_x)$:
$$\eta = \frac{c_0 A^{3/2} u_{xxx}}{(u_{xx} + B)^3}
  - \frac{c_0 A^{3/2}}{(u_{xx} + B)^3}\left(B \partial_{u_x} B - u_x \partial_u B\right)
  + \frac{3 c_0 A^{1/2}}{2(u_{xx} + B)^2}\left(B \partial_{u_x} A - u_x \partial_u A\right)
  - \frac{f_1}{u_{xx} + B} + f_2.$$ -/
noncomputable def generalThirdOrderGenerator (c₀ : ℝ) (A B : ℝ → ℝ → ℝ)
    (f₁ f₂ : ℝ → ℝ → ℝ → ℝ) (x u₀ u₁ u₂ u₃ : ℝ) : ℝ :=
  c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) * u₃ / (u₂ + B u₀ u₁) ^ 3 -
    c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 3 *
      (B u₀ u₁ * partial2Ux B u₀ u₁ - u₁ * partial2U B u₀ u₁) +
    3 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ) / (2 * (u₂ + B u₀ u₁) ^ 2) *
      (B u₀ u₁ * partial2Ux A u₀ u₁ - u₁ * partial2U A u₀ u₁) -
    f₁ x u₀ u₁ / (u₂ + B u₀ u₁) + f₂ x u₀ u₁

theorem generalThirdOrderGenerator_def (c₀ : ℝ) (A B : ℝ → ℝ → ℝ)
    (f₁ f₂ : ℝ → ℝ → ℝ → ℝ) (x u₀ u₁ u₂ u₃ : ℝ) :
    generalThirdOrderGenerator c₀ A B f₁ f₂ x u₀ u₁ u₂ u₃ =
      c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) * u₃ / (u₂ + B u₀ u₁) ^ 3 -
        c₀ * A u₀ u₁ ^ (3 / 2 : ℝ) / (u₂ + B u₀ u₁) ^ 3 *
          (B u₀ u₁ * partial2Ux B u₀ u₁ - u₁ * partial2U B u₀ u₁) +
        3 * c₀ * A u₀ u₁ ^ (1 / 2 : ℝ) / (2 * (u₂ + B u₀ u₁) ^ 2) *
          (B u₀ u₁ * partial2Ux A u₀ u₁ - u₁ * partial2U A u₀ u₁) -
        f₁ x u₀ u₁ / (u₂ + B u₀ u₁) + f₂ x u₀ u₁ := by
  rfl

/-! ### Differential and integro-differential first-order recursion operators -/

/-- A first-order differential operator $R[u] = G_1(u, u_x, u_{xx}) D_x + G_0(u, u_x, u_{xx})$
with second-order jet coefficients. -/
@[ext]
structure FirstOrderDiffOp where
  /-- Coefficient $G_1(u, u_x, u_{xx})$ of $D_x$. -/
  g1 : ℝ → ℝ → ℝ → ℝ
  /-- Multiplication term $G_0(u, u_x, u_{xx})$. -/
  g0 : ℝ → ℝ → ℝ → ℝ

/-- Applies $R[u] = G_1[u] D_x + G_0[u]$ to $\psi : \mathbb{R} \to \mathbb{R}$ at $x$. -/
noncomputable def FirstOrderDiffOp.apply (R : FirstOrderDiffOp) (u ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  evalSecondOrder R.g1 u x * deriv ψ x + evalSecondOrder R.g0 u x * ψ x

theorem FirstOrderDiffOp.apply_def (R : FirstOrderDiffOp) (u ψ : ℝ → ℝ) :
    R.apply u ψ =
      fun x ↦ evalSecondOrder R.g1 u x * deriv ψ x + evalSecondOrder R.g0 u x * ψ x := by
  rfl

@[simp, grind =]
theorem FirstOrderDiffOp.apply_eval (R : FirstOrderDiffOp) (u ψ : ℝ → ℝ) (x : ℝ) :
    R.apply u ψ x = evalSecondOrder R.g1 u x * deriv ψ x + evalSecondOrder R.g0 u x * ψ x := by
  rfl

/-- Iterated power $R^m[u](\psi)$ of a differential operator $R[u]$ ($m = 0, 1, 2, \dots$). -/
noncomputable def FirstOrderDiffOp.iterate (R : FirstOrderDiffOp) :
    ℕ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, _, ψ => ψ
  | m + 1, u, ψ => R.apply u (R.iterate m u ψ)

@[simp]
theorem FirstOrderDiffOp.iterate_zero (R : FirstOrderDiffOp) (u ψ : ℝ → ℝ) :
    R.iterate 0 u ψ = ψ := by
  rfl

@[simp]
theorem FirstOrderDiffOp.iterate_succ (R : FirstOrderDiffOp) (m : ℕ) (u ψ : ℝ → ℝ) :
    R.iterate (m + 1) u ψ = R.apply u (R.iterate m u ψ) := by
  rfl

/-- The $m$-th member $u_{t_m} = R^m[u] u_t$ of the evolution hierarchy generated by $R$ from
seed equation $u_t = F(u, u_x, u_{xx})$. -/
noncomputable def FirstOrderDiffOp.hierarchyFlow (R : FirstOrderDiffOp)
    (F : ℝ → ℝ → ℝ → ℝ) (m : ℕ) (u : ℝ → ℝ) : ℝ → ℝ :=
  R.iterate m u (evalSecondOrder F u)

@[simp]
theorem FirstOrderDiffOp.hierarchyFlow_zero (R : FirstOrderDiffOp)
    (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    R.hierarchyFlow F 0 u = evalSecondOrder F u := by
  rfl

@[simp]
theorem FirstOrderDiffOp.hierarchyFlow_one (R : FirstOrderDiffOp)
    (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    R.hierarchyFlow F 1 u = R.apply u (evalSecondOrder F u) := by
  rfl

/-- Evolutionary time derivative $(\left. D_t R \right|_{E=0}[u])(\psi)$ of a differential
operator $R[u]$ along $u_t = F(u, u_x, u_{xx})$. -/
noncomputable def FirstOrderDiffOp.dtApply (R : FirstOrderDiffOp) (F : ℝ → ℝ → ℝ → ℝ)
    (u ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  dtAlongFlow2 F R.g1 u x * deriv ψ x + dtAlongFlow2 F R.g0 u x * ψ x

@[simp, grind =]
theorem FirstOrderDiffOp.dtApply_eval (R : FirstOrderDiffOp) (F : ℝ → ℝ → ℝ → ℝ)
    (u ψ : ℝ → ℝ) (x : ℝ) :
    R.dtApply F u ψ x = dtAlongFlow2 F R.g1 u x * deriv ψ x + dtAlongFlow2 F R.g0 u x * ψ x := by
  rfl

/-- A first-order differential operator $R$ is a recursion operator for $u_t = F(u, u_x, u_{xx})$
over the jet domain $U \subseteq \mathbb{R}^3$ if $[F_*[u], R[u]](\psi) =
(\left. D_t R \right|_{E=0}[u])(\psi)$ (equivalently, $\left.[L_E, R[u]]\right|_{E=0} = 0$) for
all $C^4$ profiles $u$ and $C^3$ variations $\psi$ whenever $(u(x), u'(x), u''(x)) \in U$. -/
def IsDiffRecursionOpOn (F : ℝ → ℝ → ℝ → ℝ) (R : FirstOrderDiffOp)
    (U : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ u : ℝ → ℝ, ContDiff ℝ 4 u → ∀ ψ : ℝ → ℝ, ContDiff ℝ 3 ψ → ∀ x : ℝ,
    (u x, deriv u x, iteratedDeriv 2 u x) ∈ U →
    frechetDeriv2 F u (R.apply u ψ) x - R.apply u (frechetDeriv2 F u ψ) x =
      R.dtApply F u ψ x

theorem isDiffRecursionOpOn_def (F : ℝ → ℝ → ℝ → ℝ) (R : FirstOrderDiffOp)
    (U : Set (ℝ × ℝ × ℝ)) :
    IsDiffRecursionOpOn F R U =
      (∀ u : ℝ → ℝ, ContDiff ℝ 4 u → ∀ ψ : ℝ → ℝ, ContDiff ℝ 3 ψ → ∀ x : ℝ,
        (u x, deriv u x, iteratedDeriv 2 u x) ∈ U →
        frechetDeriv2 F u (R.apply u ψ) x - R.apply u (frechetDeriv2 F u ψ) x =
          R.dtApply F u ψ x) := by
  rfl

@[simp, grind =]
theorem isDiffRecursionOpOn_iff (F : ℝ → ℝ → ℝ → ℝ) (R : FirstOrderDiffOp)
    (U : Set (ℝ × ℝ × ℝ)) :
    IsDiffRecursionOpOn F R U ↔
      ∀ u : ℝ → ℝ, ContDiff ℝ 4 u → ∀ ψ : ℝ → ℝ, ContDiff ℝ 3 ψ → ∀ x : ℝ,
        (u x, deriv u x, iteratedDeriv 2 u x) ∈ U →
        frechetDeriv2 F u (R.apply u ψ) x - R.apply u (frechetDeriv2 F u ψ) x =
          R.dtApply F u ψ x := by
  rfl

/-- A first-order integro-differential operator
$R[u] = G_1(u, u_x, u_{xx}) D_x + G_0(u, u_x, u_{xx})
+ I(u, u_x, u_{xx}) D_x^{-1} \circ \Lambda(u, u_x, u_{xx})$. -/
@[ext]
structure IntegroDiffOp where
  /-- Coefficient $G_1(u, u_x, u_{xx})$ of $D_x$. -/
  g1 : ℝ → ℝ → ℝ → ℝ
  /-- Multiplication term $G_0(u, u_x, u_{xx})$. -/
  g0 : ℝ → ℝ → ℝ → ℝ
  /-- Outer nonlocal symmetry factor $I(u, u_x, u_{xx})$. -/
  symmFactor : ℝ → ℝ → ℝ → ℝ
  /-- Inner nonlocal cosymmetry factor $\Lambda(u, u_x, u_{xx})$. -/
  cosymmFactor : ℝ → ℝ → ℝ → ℝ

/-- Applies $R[u]$ to $\psi : \mathbb{R} \to \mathbb{R}$ using the definite integral
$(D_x^{-1}(\Lambda[u]\psi))(x) = \int_{x_0}^x \Lambda[u](s)\psi(s)\,ds$ from basepoint $x_0$. -/
noncomputable def IntegroDiffOp.applyAt (R : IntegroDiffOp) (u : ℝ → ℝ) (x₀ : ℝ)
    (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  evalSecondOrder R.g1 u x * deriv ψ x +
    evalSecondOrder R.g0 u x * ψ x +
    evalSecondOrder R.symmFactor u x *
      ∫ s in x₀..x, evalSecondOrder R.cosymmFactor u s * ψ s

@[simp, grind =]
theorem IntegroDiffOp.applyAt_eval (R : IntegroDiffOp) (u : ℝ → ℝ) (x₀ : ℝ)
    (ψ : ℝ → ℝ) (x : ℝ) :
    R.applyAt u x₀ ψ x =
      evalSecondOrder R.g1 u x * deriv ψ x +
        evalSecondOrder R.g0 u x * ψ x +
        evalSecondOrder R.symmFactor u x *
          ∫ s in x₀..x, evalSecondOrder R.cosymmFactor u s * ψ s := by
  rfl

/-- Applies $R[u]$ to $\psi : \mathbb{R} \to \mathbb{R}$ using an explicit antiderivative $\sigma$
satisfying $\sigma' = \Lambda[u] \cdot \psi$. -/
noncomputable def IntegroDiffOp.applyWithPrimitive (R : IntegroDiffOp) (u ψ σ : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  evalSecondOrder R.g1 u x * deriv ψ x +
    evalSecondOrder R.g0 u x * ψ x +
    evalSecondOrder R.symmFactor u x * σ x

@[simp, grind =]
theorem IntegroDiffOp.applyWithPrimitive_eval (R : IntegroDiffOp) (u ψ σ : ℝ → ℝ) (x : ℝ) :
    R.applyWithPrimitive u ψ σ x =
      evalSecondOrder R.g1 u x * deriv ψ x +
        evalSecondOrder R.g0 u x * ψ x +
        evalSecondOrder R.symmFactor u x * σ x := by
  rfl

/-- Evolutionary time derivative $(\left. D_t R \right|_{E=0}[u])(\psi)$ of an
integro-differential operator $R[u]$ along $u_t = F(u, u_x, u_{xx})$ with basepoint $x_0$. -/
noncomputable def IntegroDiffOp.dtApplyAt (R : IntegroDiffOp) (F : ℝ → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ) (x₀ : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  dtAlongFlow2 F R.g1 u x * deriv ψ x +
    dtAlongFlow2 F R.g0 u x * ψ x +
    dtAlongFlow2 F R.symmFactor u x *
      (∫ s in x₀..x, evalSecondOrder R.cosymmFactor u s * ψ s) +
    evalSecondOrder R.symmFactor u x *
      (∫ s in x₀..x, dtAlongFlow2 F R.cosymmFactor u s * ψ s)

@[simp, grind =]
theorem IntegroDiffOp.dtApplyAt_eval (R : IntegroDiffOp) (F : ℝ → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ) (x₀ : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    R.dtApplyAt F u x₀ ψ x =
      dtAlongFlow2 F R.g1 u x * deriv ψ x +
        dtAlongFlow2 F R.g0 u x * ψ x +
        dtAlongFlow2 F R.symmFactor u x *
          (∫ s in x₀..x, evalSecondOrder R.cosymmFactor u s * ψ s) +
        evalSecondOrder R.symmFactor u x *
          (∫ s in x₀..x, dtAlongFlow2 F R.cosymmFactor u s * ψ s) := by
  rfl

/-- An integro-differential operator $R$ is a recursion operator for $u_t = F(u, u_x, u_{xx})$
over the jet domain $U \subseteq \mathbb{R}^3$ if on every open interval $J \subseteq \mathbb{R}$,
for every $C^4$ profile $u : \mathbb{R} \to \mathbb{R}$ mapping $J$ into $U$, every basepoint
$x_0 \in J$, every $x \in J$, and every $C^3$ variation $\psi$ vanishing to first order at $x_0$
($\psi(x_0) = \psi'(x_0) = 0$), the operator identity $[F_*[u], R_{x_0}[u]](\psi)(x) =
(\left. D_t R \right|_{E=0, x_0}[u])(\psi)(x)$ holds. -/
def IsIntegroRecursionOpOn (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp)
    (U : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ J : Set ℝ, IsOpen J → J.OrdConnected →
    ∀ u : ℝ → ℝ, ContDiff ℝ 4 u →
      (∀ s ∈ J, (u s, deriv u s, iteratedDeriv 2 u s) ∈ U) →
      ∀ x₀ ∈ J, ∀ x ∈ J, ∀ ψ : ℝ → ℝ, ContDiff ℝ 3 ψ →
        ψ x₀ = 0 → deriv ψ x₀ = 0 →
        frechetDeriv2 F u (R.applyAt u x₀ ψ) x - R.applyAt u x₀ (frechetDeriv2 F u ψ) x =
          R.dtApplyAt F u x₀ ψ x

theorem isIntegroRecursionOpOn_def (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp)
    (U : Set (ℝ × ℝ × ℝ)) :
    IsIntegroRecursionOpOn F R U =
      (∀ J : Set ℝ, IsOpen J → J.OrdConnected →
        ∀ u : ℝ → ℝ, ContDiff ℝ 4 u →
          (∀ s ∈ J, (u s, deriv u s, iteratedDeriv 2 u s) ∈ U) →
          ∀ x₀ ∈ J, ∀ x ∈ J, ∀ ψ : ℝ → ℝ, ContDiff ℝ 3 ψ →
            ψ x₀ = 0 → deriv ψ x₀ = 0 →
            frechetDeriv2 F u (R.applyAt u x₀ ψ) x - R.applyAt u x₀ (frechetDeriv2 F u ψ) x =
              R.dtApplyAt F u x₀ ψ x) := by
  rfl

@[simp, grind =]
theorem isIntegroRecursionOpOn_iff (F : ℝ → ℝ → ℝ → ℝ) (R : IntegroDiffOp)
    (U : Set (ℝ × ℝ × ℝ)) :
    IsIntegroRecursionOpOn F R U ↔
      ∀ J : Set ℝ, IsOpen J → J.OrdConnected →
        ∀ u : ℝ → ℝ, ContDiff ℝ 4 u →
          (∀ s ∈ J, (u s, deriv u s, iteratedDeriv 2 u s) ∈ U) →
          ∀ x₀ ∈ J, ∀ x ∈ J, ∀ ψ : ℝ → ℝ, ContDiff ℝ 3 ψ →
            ψ x₀ = 0 → deriv ψ x₀ = 0 →
            frechetDeriv2 F u (R.applyAt u x₀ ψ) x - R.applyAt u x₀ (frechetDeriv2 F u ψ) x =
              R.dtApplyAt F u x₀ ψ x := by
  rfl

/-- Evaluates `applyAt` in terms of an explicit primitive $\sigma$ satisfying
$\sigma' = \Lambda[u] \cdot \psi$ on $\mathrm{uIcc}\,x_0\,x$. -/
theorem IntegroDiffOp.applyAt_eq_applyWithPrimitive_sub (R : IntegroDiffOp)
    {u ψ σ : ℝ → ℝ} {x₀ x : ℝ}
    (hderiv : ∀ s ∈ uIcc x₀ x, HasDerivAt σ (evalSecondOrder R.cosymmFactor u s * ψ s) s)
    (hint : IntervalIntegrable (fun s ↦ evalSecondOrder R.cosymmFactor u s * ψ s) volume x₀ x) :
    R.applyAt u x₀ ψ x =
      R.applyWithPrimitive u ψ σ x - σ x₀ * evalSecondOrder R.symmFactor u x := by
  rw [IntegroDiffOp.applyAt_eval, IntegroDiffOp.applyWithPrimitive_eval,
    integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-! ### Multivariable chain rules and fifth-order jet polynomials -/

/-- Chain rule for $x \mapsto G(a_1(x), a_2(x))$ in terms of coordinate partial derivatives. -/
theorem hasDerivAt_comp2 {G : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {a₁' a₂' x : ℝ}
    (hG : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ G p.1 p.2) (a₁ x, a₂ x))
    (ha₁ : HasDerivAt a₁ a₁' x) (ha₂ : HasDerivAt a₂ a₂' x) :
    HasDerivAt (fun s ↦ G (a₁ s) (a₂ s))
      (deriv (fun w ↦ G w (a₂ x)) (a₁ x) * a₁' +
        deriv (fun w ↦ G (a₁ x) w) (a₂ x) * a₂') x := by
  let g : ℝ × ℝ → ℝ := fun p ↦ G p.1 p.2
  have hL : HasFDerivAt g (fderiv ℝ g (a₁ x, a₂ x)) (a₁ x, a₂ x) := hG.hasFDerivAt
  set L := fderiv ℝ g (a₁ x, a₂ x)
  have hp₁ : deriv (fun w ↦ G w (a₂ x)) (a₁ x) = L (1, 0) := by
    have h := (HasFDerivAt.comp_hasDerivAt (a₁ x) hL
      (HasDerivAt.prodMk (hasDerivAt_id (a₁ x)) (hasDerivAt_const (a₁ x) (a₂ x)))).deriv
    dsimp only [g, Function.comp_def, id_eq] at h
    exact h
  have hp₂ : deriv (fun w ↦ G (a₁ x) w) (a₂ x) = L (0, 1) := by
    have h := (HasFDerivAt.comp_hasDerivAt (a₂ x) hL
      (HasDerivAt.prodMk (hasDerivAt_const (a₂ x) (a₁ x)) (hasDerivAt_id (a₂ x)))).deriv
    dsimp only [g, Function.comp_def, id_eq] at h
    exact h
  have hcomp : HasDerivAt (g ∘ fun s ↦ (a₁ s, a₂ s)) (L (a₁', a₂')) x :=
    hL.comp_hasDerivAt x (HasDerivAt.prodMk ha₁ ha₂)
  have hdecomp : (a₁', a₂') = a₁' • ((1 : ℝ), (0 : ℝ)) + a₂' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hp₁, hp₂]
  have hval : L (a₁', a₂') = L (1, 0) * a₁' + L (0, 1) * a₂' := by
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [← hval]
  exact hcomp

/-- Chain rule for $x \mapsto F(a_1(x), a_2(x), a_3(x))$ in terms of coordinate partial
derivatives. -/
theorem hasDerivAt_comp3 {F : ℝ → ℝ → ℝ → ℝ} {a₁ a₂ a₃ : ℝ → ℝ} {a₁' a₂' a₃' x : ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (a₁ x, a₂ x, a₃ x))
    (ha₁ : HasDerivAt a₁ a₁' x) (ha₂ : HasDerivAt a₂ a₂' x) (ha₃ : HasDerivAt a₃ a₃' x) :
    HasDerivAt (fun s ↦ F (a₁ s) (a₂ s) (a₃ s))
      (deriv (fun w ↦ F w (a₂ x) (a₃ x)) (a₁ x) * a₁' +
        deriv (fun w ↦ F (a₁ x) w (a₃ x)) (a₂ x) * a₂' +
        deriv (fun w ↦ F (a₁ x) (a₂ x) w) (a₃ x) * a₃') x := by
  let g : ℝ × ℝ × ℝ → ℝ := fun p ↦ F p.1 p.2.1 p.2.2
  have hL : HasFDerivAt g (fderiv ℝ g (a₁ x, a₂ x, a₃ x)) (a₁ x, a₂ x, a₃ x) := hF.hasFDerivAt
  set L := fderiv ℝ g (a₁ x, a₂ x, a₃ x)
  have hp₁ : deriv (fun w ↦ F w (a₂ x) (a₃ x)) (a₁ x) = L (1, 0, 0) := by
    have h := (HasFDerivAt.comp_hasDerivAt (a₁ x) hL (HasDerivAt.prodMk (hasDerivAt_id (a₁ x))
      (HasDerivAt.prodMk (hasDerivAt_const (a₁ x) (a₂ x))
        (hasDerivAt_const (a₁ x) (a₃ x))))).deriv
    dsimp only [g, Function.comp_def, id_eq] at h; exact h
  have hp₂ : deriv (fun w ↦ F (a₁ x) w (a₃ x)) (a₂ x) = L (0, 1, 0) := by
    have h := (HasFDerivAt.comp_hasDerivAt (a₂ x) hL
      (HasDerivAt.prodMk (hasDerivAt_const (a₂ x) (a₁ x))
        (HasDerivAt.prodMk (hasDerivAt_id (a₂ x))
          (hasDerivAt_const (a₂ x) (a₃ x))))).deriv
    dsimp only [g, Function.comp_def, id_eq] at h; exact h
  have hp₃ : deriv (fun w ↦ F (a₁ x) (a₂ x) w) (a₃ x) = L (0, 0, 1) := by
    have h := (HasFDerivAt.comp_hasDerivAt (a₃ x) hL
      (HasDerivAt.prodMk (hasDerivAt_const (a₃ x) (a₁ x))
        (HasDerivAt.prodMk (hasDerivAt_const (a₃ x) (a₂ x))
          (hasDerivAt_id (a₃ x))))).deriv
    dsimp only [g, Function.comp_def, id_eq] at h; exact h
  have hcomp : HasDerivAt (g ∘ fun s ↦ (a₁ s, a₂ s, a₃ s)) (L (a₁', a₂', a₃')) x :=
    hL.comp_hasDerivAt x (HasDerivAt.prodMk ha₁ (HasDerivAt.prodMk ha₂ ha₃))
  have hdecomp : (a₁', a₂', a₃') =
      a₁' • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + a₂' • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        a₃' • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hp₁, hp₂, hp₃]
  have hval : L (a₁', a₂', a₃') =
      L (1, 0, 0) * a₁' + L (0, 1, 0) * a₂' + L (0, 0, 1) * a₃' := by
    rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  rw [← hval]
  exact hcomp

/-- Chain rule for $x \mapsto \Phi(a_1(x), a_2(x), a_3(x), a_4(x), a_5(x))$ in terms of
coordinate partial derivatives. -/
theorem hasDerivAt_comp5 {Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    {a₁ a₂ a₃ a₄ a₅ : ℝ → ℝ} {a₁' a₂' a₃' a₄' a₅' x : ℝ}
    (hΦ : DifferentiableAt ℝ
      (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ Φ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (a₁ x, a₂ x, a₃ x, a₄ x, a₅ x))
    (ha₁ : HasDerivAt a₁ a₁' x) (ha₂ : HasDerivAt a₂ a₂' x) (ha₃ : HasDerivAt a₃ a₃' x)
    (ha₄ : HasDerivAt a₄ a₄' x) (ha₅ : HasDerivAt a₅ a₅' x) :
    HasDerivAt (fun s ↦ Φ (a₁ s) (a₂ s) (a₃ s) (a₄ s) (a₅ s))
      (deriv (fun w ↦ Φ w (a₂ x) (a₃ x) (a₄ x) (a₅ x)) (a₁ x) * a₁' +
        deriv (fun w ↦ Φ (a₁ x) w (a₃ x) (a₄ x) (a₅ x)) (a₂ x) * a₂' +
        deriv (fun w ↦ Φ (a₁ x) (a₂ x) w (a₄ x) (a₅ x)) (a₃ x) * a₃' +
        deriv (fun w ↦ Φ (a₁ x) (a₂ x) (a₃ x) w (a₅ x)) (a₄ x) * a₄' +
        deriv (fun w ↦ Φ (a₁ x) (a₂ x) (a₃ x) (a₄ x) w) (a₅ x) * a₅') x := by
  let g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦ Φ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hL : HasFDerivAt g (fderiv ℝ g (a₁ x, a₂ x, a₃ x, a₄ x, a₅ x))
      (a₁ x, a₂ x, a₃ x, a₄ x, a₅ x) := hΦ.hasFDerivAt
  set L := fderiv ℝ g (a₁ x, a₂ x, a₃ x, a₄ x, a₅ x)
  have hp₁ : deriv (fun w ↦ Φ w (a₂ x) (a₃ x) (a₄ x) (a₅ x)) (a₁ x) = L (1, 0, 0, 0, 0) := by
    have h := (HasFDerivAt.comp_hasDerivAt (a₁ x) hL (HasDerivAt.prodMk (hasDerivAt_id (a₁ x))
      (HasDerivAt.prodMk (hasDerivAt_const (a₁ x) (a₂ x))
        (HasDerivAt.prodMk (hasDerivAt_const (a₁ x) (a₃ x))
          (HasDerivAt.prodMk (hasDerivAt_const (a₁ x) (a₄ x))
            (hasDerivAt_const (a₁ x) (a₅ x))))))).deriv
    dsimp only [g, Function.comp_def, id_eq] at h; exact h
  have hp₂ : deriv (fun w ↦ Φ (a₁ x) w (a₃ x) (a₄ x) (a₅ x)) (a₂ x) = L (0, 1, 0, 0, 0) := by
    have h := (HasFDerivAt.comp_hasDerivAt (a₂ x) hL
      (HasDerivAt.prodMk (hasDerivAt_const (a₂ x) (a₁ x))
        (HasDerivAt.prodMk (hasDerivAt_id (a₂ x))
          (HasDerivAt.prodMk (hasDerivAt_const (a₂ x) (a₃ x))
            (HasDerivAt.prodMk (hasDerivAt_const (a₂ x) (a₄ x))
              (hasDerivAt_const (a₂ x) (a₅ x))))))).deriv
    dsimp only [g, Function.comp_def, id_eq] at h; exact h
  have hp₃ : deriv (fun w ↦ Φ (a₁ x) (a₂ x) w (a₄ x) (a₅ x)) (a₃ x) = L (0, 0, 1, 0, 0) := by
    have h := (HasFDerivAt.comp_hasDerivAt (a₃ x) hL
      (HasDerivAt.prodMk (hasDerivAt_const (a₃ x) (a₁ x))
        (HasDerivAt.prodMk (hasDerivAt_const (a₃ x) (a₂ x))
          (HasDerivAt.prodMk (hasDerivAt_id (a₃ x))
            (HasDerivAt.prodMk (hasDerivAt_const (a₃ x) (a₄ x))
              (hasDerivAt_const (a₃ x) (a₅ x))))))).deriv
    dsimp only [g, Function.comp_def, id_eq] at h; exact h
  have hp₄ : deriv (fun w ↦ Φ (a₁ x) (a₂ x) (a₃ x) w (a₅ x)) (a₄ x) = L (0, 0, 0, 1, 0) := by
    have h := (HasFDerivAt.comp_hasDerivAt (a₄ x) hL
      (HasDerivAt.prodMk (hasDerivAt_const (a₄ x) (a₁ x))
        (HasDerivAt.prodMk (hasDerivAt_const (a₄ x) (a₂ x))
          (HasDerivAt.prodMk (hasDerivAt_const (a₄ x) (a₃ x))
            (HasDerivAt.prodMk (hasDerivAt_id (a₄ x))
              (hasDerivAt_const (a₄ x) (a₅ x))))))).deriv
    dsimp only [g, Function.comp_def, id_eq] at h; exact h
  have hp₅ : deriv (fun w ↦ Φ (a₁ x) (a₂ x) (a₃ x) (a₄ x) w) (a₅ x) = L (0, 0, 0, 0, 1) := by
    have h := (HasFDerivAt.comp_hasDerivAt (a₅ x) hL
      (HasDerivAt.prodMk (hasDerivAt_const (a₅ x) (a₁ x))
        (HasDerivAt.prodMk (hasDerivAt_const (a₅ x) (a₂ x))
          (HasDerivAt.prodMk (hasDerivAt_const (a₅ x) (a₃ x))
            (HasDerivAt.prodMk (hasDerivAt_const (a₅ x) (a₄ x))
              (hasDerivAt_id (a₅ x))))))).deriv
    dsimp only [g, Function.comp_def, id_eq] at h; exact h
  have hcomp : HasDerivAt (g ∘ fun s ↦ (a₁ s, a₂ s, a₃ s, a₄ s, a₅ s))
      (L (a₁', a₂', a₃', a₄', a₅')) x :=
    hL.comp_hasDerivAt x (HasDerivAt.prodMk ha₁
      (HasDerivAt.prodMk ha₂ (HasDerivAt.prodMk ha₃ (HasDerivAt.prodMk ha₄ ha₅))))
  have hdecomp : (a₁', a₂', a₃', a₄', a₅') =
      a₁' • ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) +
        a₂' • ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) +
        a₃' • ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        a₄' • ((0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        a₅' • ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hp₁, hp₂, hp₃, hp₄, hp₅]
  have hval : L (a₁', a₂', a₃', a₄', a₅') =
      L (1, 0, 0, 0, 0) * a₁' + L (0, 1, 0, 0, 0) * a₂' + L (0, 0, 1, 0, 0) * a₃' +
        L (0, 0, 0, 1, 0) * a₄' + L (0, 0, 0, 0, 1) * a₅' := by
    rw [hdecomp, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  rw [← hval]
  exact hcomp

/-- Fifth-order Taylor polynomial centered at $x_0$ realizing arbitrary prescribed derivatives
$(u_0, u_1, u_2, u_3, u_4, u_5)$ up to order $5$. -/
noncomputable def jetPoly5 (x₀ u₀ u₁ u₂ u₃ u₄ u₅ x : ℝ) : ℝ :=
  u₀ + u₁ * (x - x₀) + (u₂ / 2) * (x - x₀) ^ 2 + (u₃ / 6) * (x - x₀) ^ 3 +
    (u₄ / 24) * (x - x₀) ^ 4 + (u₅ / 120) * (x - x₀) ^ 5

theorem jetPoly5_def (x₀ u₀ u₁ u₂ u₃ u₄ u₅ : ℝ) :
    jetPoly5 x₀ u₀ u₁ u₂ u₃ u₄ u₅ = fun x ↦
      u₀ + u₁ * (x - x₀) + (u₂ / 2) * (x - x₀) ^ 2 + (u₃ / 6) * (x - x₀) ^ 3 +
        (u₄ / 24) * (x - x₀) ^ 4 + (u₅ / 120) * (x - x₀) ^ 5 := by
  rfl

/-- `jetPoly5` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_jetPoly5 (x₀ u₀ u₁ u₂ u₃ u₄ u₅ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (jetPoly5 x₀ u₀ u₁ u₂ u₃ u₄ u₅) := by
  rw [jetPoly5_def]
  fun_prop

private theorem deriv_jetPoly5 (x₀ u₀ u₁ u₂ u₃ u₄ u₅ : ℝ) :
    deriv (jetPoly5 x₀ u₀ u₁ u₂ u₃ u₄ u₅) = jetPoly5 x₀ u₁ u₂ u₃ u₄ u₅ 0 := by
  ext x
  have h : HasDerivAt (jetPoly5 x₀ u₀ u₁ u₂ u₃ u₄ u₅)
      (jetPoly5 x₀ u₁ u₂ u₃ u₄ u₅ 0 x) x := by
    rw [jetPoly5_def, jetPoly5_def]
    have hx : HasDerivAt (fun s : ℝ ↦ s - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
    convert (((((hasDerivAt_const x u₀).add (hx.const_mul u₁)).add
      ((hx.pow 2).const_mul (u₂ / 2))).add ((hx.pow 3).const_mul (u₃ / 6))).add
      ((hx.pow 4).const_mul (u₄ / 24))).add ((hx.pow 5).const_mul (u₅ / 120)) using 1
    ring
  exact h.deriv

@[simp]
theorem jetPoly5_eval_self (x₀ u₀ u₁ u₂ u₃ u₄ u₅ : ℝ) :
    jetPoly5 x₀ u₀ u₁ u₂ u₃ u₄ u₅ x₀ = u₀ := by
  rw [jetPoly5_def]; ring

@[simp]
theorem deriv_jetPoly5_self (x₀ u₀ u₁ u₂ u₃ u₄ u₅ : ℝ) :
    deriv (jetPoly5 x₀ u₀ u₁ u₂ u₃ u₄ u₅) x₀ = u₁ := by
  rw [deriv_jetPoly5, jetPoly5_eval_self]

@[simp]
theorem iteratedDeriv_two_jetPoly5_self (x₀ u₀ u₁ u₂ u₃ u₄ u₅ : ℝ) :
    iteratedDeriv 2 (jetPoly5 x₀ u₀ u₁ u₂ u₃ u₄ u₅) x₀ = u₂ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_jetPoly5, deriv_jetPoly5_self]

@[simp]
theorem iteratedDeriv_three_jetPoly5_self (x₀ u₀ u₁ u₂ u₃ u₄ u₅ : ℝ) :
    iteratedDeriv 3 (jetPoly5 x₀ u₀ u₁ u₂ u₃ u₄ u₅) x₀ = u₃ := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', deriv_jetPoly5,
    iteratedDeriv_two_jetPoly5_self]

@[simp]
theorem iteratedDeriv_four_jetPoly5_self (x₀ u₀ u₁ u₂ u₃ u₄ u₅ : ℝ) :
    iteratedDeriv 4 (jetPoly5 x₀ u₀ u₁ u₂ u₃ u₄ u₅) x₀ = u₄ := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ', deriv_jetPoly5,
    iteratedDeriv_three_jetPoly5_self]

@[simp]
theorem iteratedDeriv_five_jetPoly5_self (x₀ u₀ u₁ u₂ u₃ u₄ u₅ : ℝ) :
    iteratedDeriv 5 (jetPoly5 x₀ u₀ u₁ u₂ u₃ u₄ u₅) x₀ = u₅ := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, iteratedDeriv_succ', deriv_jetPoly5,
    iteratedDeriv_four_jetPoly5_self]

end Papers.arxiv_2406_07425
