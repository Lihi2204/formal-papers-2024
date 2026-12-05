module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Escorcia, Erwin Suazo, "On Explicit
   Solutions for Coupled Reaction-Diffusion and Burgers-Type Equations with Variable
   Coefficients Through a Riccati System", arXiv:2406.17690 (v1),
   https://arxiv.org/abs/2406.17690v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2406_17690.ClassicalSystems
public import Papers.arxiv_2406_17690.RiccatiSystems

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Similarity Transformations for Generalized Variable-Coefficient Coupled PDEs

This module formalizes Section 3 and the quadratic variable-coefficient operator
(--) of Escorcia and Suazo (`arXiv:2406.17690v1`) under standard Lean
axioms, proving the Gaussian-exponential and scaling similarity reductions to classical
constant-coefficient systems via the Riccati, modified Riccati, and reduced Riccati ODE systems,
together with joint `ℝ × ℝ` differentiability of all classical wave profiles.

## Main declarations & source correspondence

- --: `varQuadOp`, `varQuadOp_eq`.
- --, : `IsGenLinearRDSolOn`, `similarityTransform`,
  `hasDerivAt_similarityTransform_x`, `hasDerivAt_deriv_similarityTransform_x`,
  `hasDerivWithinAt_similarityTransform_t`, `hasDerivWithinAt_mu_of_riccatiAlphaOfMu`,
  `hasDerivWithinAt_similarityTransform_riccati`, `isGenLinearRDSolOn_similarityTransform`.
- --, : `expLinearRDSolPsi`, `expLinearRDSolPhi`,
  `hasDerivAt_expLinearRDSolPsi_x`, `hasDerivAt_deriv_expLinearRDSolPsi_x`,
  `hasDerivWithinAt_expLinearRDSolPsi_t`, `isGenLinearRDSolOn_expLinearRDSol`.
- --, : `IsGenTwoCompDLVSolOn`,
  `isGenTwoCompDLVSolOn_similarityTransform`.
- --, : `IsGenThreeCompDLVSolOn`,
  `isGenThreeCompDLVSolOn_similarityTransform`.
- --, : `IsGenGrayScottSolOn`,
  `isGenGrayScottSolOn_similarityTransform`.
- --, : `IsGenCoupledBurgersSolOn`,
  `burgersSimilarityTransform`, `hasDerivAt_burgersSimilarityTransform_x`,
  `hasDerivAt_deriv_burgersSimilarityTransform_x`,
  `hasDerivWithinAt_burgersSimilarityTransform_t`,
  `isGenCoupledBurgersSolOn_burgersSimilarityTransform`.
- Classical wave differentiability: `differentiable_uncurry_linearRDSolU` through
  `differentiable_uncurry_coupledBurgersWaveV`.

## Formalization Notes

- Section 3.1 (, `Manuscript.tex` line 298): the second spatial derivative displays
  the third bracketed term as `u(2\alpha x + \delta)` instead of `2\alpha u`; differentiating
  `u(2\alpha x + \delta)` yields `2\alpha u` (`hasDerivAt_deriv_similarityTransform_x`), which is
  the term required to recover  and --.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_17690

open Real

/-! ### 1. Variable-coefficient PDE solution predicates -/

/-- Variable-coefficient quadratic differential operator `H(ψ)`. -/
def varQuadOp (a b c d f g : ℝ → ℝ) (ψval ψx ψxx x t : ℝ) : ℝ :=
  a t * ψxx - b t * x ^ 2 * ψval + c t * x * ψx + d t * ψval + x * f t * ψval - g t * ψx
/-- Pointwise evaluation of `varQuadOp`. -/
@[simp] theorem varQuadOp_apply (a b c d f g : ℝ → ℝ) (ψval ψx ψxx x t : ℝ) :
    varQuadOp a b c d f g ψval ψx ψxx x t =
      a t * ψxx - b t * x ^ 2 * ψval + c t * x * ψx + d t * ψval +
        x * f t * ψval - g t * ψx := by rfl

/-- Factored form of `varQuadOp` matching the grouped reaction-convection coefficients. -/
theorem varQuadOp_eq (a b c d f g : ℝ → ℝ) (ψval ψx ψxx x t : ℝ) :
    varQuadOp a b c d f g ψval ψx ψxx x t =
      a t * ψxx - (b t * x ^ 2 - d t - x * f t) * ψval - (g t - c t * x) * ψx := by
  rw [varQuadOp_apply]; ring

/-- Generalized variable-coefficient linear coupled reaction-diffusion system on `ℝ × S`. -/
def IsGenLinearRDSolOn (a b c d f g L₁ L₂ h : ℝ → ℝ) (ψ φ : ℝ → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x : ℝ, ∀ t ∈ S, ∃ ψx ψxx φx φxx : ℝ,
    HasDerivAt (fun y ↦ ψ y t) ψx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ ψ z t) y) ψxx x ∧
    HasDerivWithinAt (fun s ↦ ψ x s) (a t * ψxx - (b t * x ^ 2 - d t - L₁ t - x * f t) * ψ x t -
      (g t - c t * x) * ψx + h t * φ x t) S t ∧
    HasDerivAt (fun y ↦ φ y t) φx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ φ z t) y) φxx x ∧
    HasDerivWithinAt (fun s ↦ φ x s) (a t * φxx - (b t * x ^ 2 - d t - L₂ t - x * f t) * φ x t -
      (g t - c t * x) * φx) S t
/-- Pointwise differential characterization of `IsGenLinearRDSolOn`. -/
@[simp, grind =] theorem isGenLinearRDSolOn_iff
    {a b c d f g L₁ L₂ h : ℝ → ℝ} {ψ φ : ℝ → ℝ → ℝ} {S : Set ℝ} :
    IsGenLinearRDSolOn a b c d f g L₁ L₂ h ψ φ S ↔ ∀ x : ℝ, ∀ t ∈ S, ∃ ψx ψxx φx φxx : ℝ,
      HasDerivAt (fun y ↦ ψ y t) ψx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ ψ z t) y) ψxx x ∧
      HasDerivWithinAt (fun s ↦ ψ x s) (a t * ψxx - (b t * x ^ 2 - d t - L₁ t - x * f t) * ψ x t -
        (g t - c t * x) * ψx + h t * φ x t) S t ∧
      HasDerivAt (fun y ↦ φ y t) φx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ φ z t) y) φxx x ∧
      HasDerivWithinAt (fun s ↦ φ x s) (a t * φxx - (b t * x ^ 2 - d t - L₂ t - x * f t) * φ x t -
        (g t - c t * x) * φx) S t := by rfl

/-- Generalized variable-coefficient two-component diffusive Lotka--Volterra system on `ℝ × S`. -/
def IsGenTwoCompDLVSolOn (a b c d f g L₁ L₂ : ℝ → ℝ)
    (h₁ r₁ h₂ r₂ ψ φ : ℝ → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x : ℝ, ∀ t ∈ S, ∃ ψx ψxx φx φxx : ℝ,
    HasDerivAt (fun y ↦ ψ y t) ψx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ ψ z t) y) ψxx x ∧
    HasDerivWithinAt (fun s ↦ ψ x s) (a t * ψxx - (b t * x ^ 2 - d t - L₁ t - x * f t) * ψ x t -
      (g t - c t * x) * ψx + (h₁ x t * ψ x t + r₁ x t * φ x t) * ψ x t) S t ∧
    HasDerivAt (fun y ↦ φ y t) φx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ φ z t) y) φxx x ∧
    HasDerivWithinAt (fun s ↦ φ x s) (a t * φxx - (b t * x ^ 2 - d t - L₂ t - x * f t) * φ x t -
      (g t - c t * x) * φx + (h₂ x t * ψ x t + r₂ x t * φ x t) * φ x t) S t
/-- Pointwise differential characterization of `IsGenTwoCompDLVSolOn`. -/
@[simp, grind =] theorem isGenTwoCompDLVSolOn_iff
    {a b c d f g L₁ L₂ : ℝ → ℝ} {h₁ r₁ h₂ r₂ ψ φ : ℝ → ℝ → ℝ} {S : Set ℝ} :
    IsGenTwoCompDLVSolOn a b c d f g L₁ L₂ h₁ r₁ h₂ r₂ ψ φ S ↔
      ∀ x : ℝ, ∀ t ∈ S, ∃ ψx ψxx φx φxx : ℝ,
        HasDerivAt (fun y ↦ ψ y t) ψx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ ψ z t) y) ψxx x ∧
        HasDerivWithinAt (fun s ↦ ψ x s)
          (a t * ψxx - (b t * x ^ 2 - d t - L₁ t - x * f t) * ψ x t -
            (g t - c t * x) * ψx + (h₁ x t * ψ x t + r₁ x t * φ x t) * ψ x t) S t ∧
        HasDerivAt (fun y ↦ φ y t) φx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ φ z t) y) φxx x ∧
        HasDerivWithinAt (fun s ↦ φ x s)
          (a t * φxx - (b t * x ^ 2 - d t - L₂ t - x * f t) * φ x t -
            (g t - c t * x) * φx + (h₂ x t * ψ x t + r₂ x t * φ x t) * φ x t) S t := by rfl

/-- Generalized variable-coefficient three-component diffusive Lotka--Volterra system on `ℝ × S`. -/
def IsGenThreeCompDLVSolOn (a b c d f g L₁ L₂ L₃ : ℝ → ℝ)
    (h₁ r₁ s₁ h₂ r₂ s₂ h₃ r₃ s₃ ψ φ ϕ : ℝ → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x : ℝ, ∀ t ∈ S, ∃ ψx ψxx φx φxx ϕx ϕxx : ℝ,
    HasDerivAt (fun y ↦ ψ y t) ψx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ ψ z t) y) ψxx x ∧
    HasDerivWithinAt (fun s ↦ ψ x s) (a t * ψxx - (b t * x ^ 2 - d t - L₁ t - x * f t) * ψ x t -
      (g t - c t * x) * ψx + (h₁ x t * ψ x t + r₁ x t * φ x t + s₁ x t * ϕ x t) * ψ x t) S t ∧
    HasDerivAt (fun y ↦ φ y t) φx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ φ z t) y) φxx x ∧
    HasDerivWithinAt (fun s ↦ φ x s) (a t * φxx - (b t * x ^ 2 - d t - L₂ t - x * f t) * φ x t -
      (g t - c t * x) * φx + (h₂ x t * ψ x t + r₂ x t * φ x t + s₂ x t * ϕ x t) * φ x t) S t ∧
    HasDerivAt (fun y ↦ ϕ y t) ϕx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ ϕ z t) y) ϕxx x ∧
    HasDerivWithinAt (fun s ↦ ϕ x s) (a t * ϕxx - (b t * x ^ 2 - d t - L₃ t - x * f t) * ϕ x t -
      (g t - c t * x) * ϕx + (h₃ x t * ψ x t + r₃ x t * φ x t + s₃ x t * ϕ x t) * ϕ x t) S t
/-- Pointwise differential characterization of `IsGenThreeCompDLVSolOn`. -/
@[simp, grind =] theorem isGenThreeCompDLVSolOn_iff
    {a b c d f g L₁ L₂ L₃ : ℝ → ℝ} {h₁ r₁ s₁ h₂ r₂ s₂ h₃ r₃ s₃ ψ φ ϕ : ℝ → ℝ → ℝ} {S : Set ℝ} :
    IsGenThreeCompDLVSolOn a b c d f g L₁ L₂ L₃ h₁ r₁ s₁ h₂ r₂ s₂ h₃ r₃ s₃ ψ φ ϕ S ↔
      ∀ x : ℝ, ∀ t ∈ S, ∃ ψx ψxx φx φxx ϕx ϕxx : ℝ,
        HasDerivAt (fun y ↦ ψ y t) ψx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ ψ z t) y) ψxx x ∧
        HasDerivWithinAt (fun s ↦ ψ x s)
          (a t * ψxx - (b t * x ^ 2 - d t - L₁ t - x * f t) * ψ x t - (g t - c t * x) * ψx +
            (h₁ x t * ψ x t + r₁ x t * φ x t + s₁ x t * ϕ x t) * ψ x t) S t ∧
        HasDerivAt (fun y ↦ φ y t) φx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ φ z t) y) φxx x ∧
        HasDerivWithinAt (fun s ↦ φ x s)
          (a t * φxx - (b t * x ^ 2 - d t - L₂ t - x * f t) * φ x t - (g t - c t * x) * φx +
            (h₂ x t * ψ x t + r₂ x t * φ x t + s₂ x t * ϕ x t) * φ x t) S t ∧
        HasDerivAt (fun y ↦ ϕ y t) ϕx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ ϕ z t) y) ϕxx x ∧
        HasDerivWithinAt (fun s ↦ ϕ x s)
          (a t * ϕxx - (b t * x ^ 2 - d t - L₃ t - x * f t) * ϕ x t - (g t - c t * x) * ϕx +
            (h₃ x t * ψ x t + r₃ x t * φ x t + s₃ x t * ϕ x t) * ϕ x t) S t := by rfl

/-- Generalized variable-coefficient Gray--Scott reaction-diffusion system on `ℝ × S`. -/
def IsGenGrayScottSolOn (a b c d f g L₁ : ℝ → ℝ) (h₁ M₁ M₂ ψ φ : ℝ → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x : ℝ, ∀ t ∈ S, ∃ ψx ψxx φx φxx : ℝ,
    HasDerivAt (fun y ↦ ψ y t) ψx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ ψ z t) y) ψxx x ∧
    HasDerivWithinAt (fun s ↦ ψ x s) (a t * ψxx - (b t * x ^ 2 - d t - L₁ t - x * f t) * ψ x t -
      (g t - c t * x) * ψx - h₁ x t * ψ x t * φ x t ^ 2 + M₁ x t) S t ∧
    HasDerivAt (fun y ↦ φ y t) φx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ φ z t) y) φxx x ∧
    HasDerivWithinAt (fun s ↦ φ x s) (a t * φxx - (b t * x ^ 2 - d t - L₁ t - x * f t) * φ x t -
      (g t - c t * x) * φx + h₁ x t * ψ x t * φ x t ^ 2 + M₂ x t) S t
/-- Pointwise differential characterization of `IsGenGrayScottSolOn`. -/
@[simp, grind =] theorem isGenGrayScottSolOn_iff
    {a b c d f g L₁ : ℝ → ℝ} {h₁ M₁ M₂ ψ φ : ℝ → ℝ → ℝ} {S : Set ℝ} :
    IsGenGrayScottSolOn a b c d f g L₁ h₁ M₁ M₂ ψ φ S ↔ ∀ x : ℝ, ∀ t ∈ S, ∃ ψx ψxx φx φxx : ℝ,
      HasDerivAt (fun y ↦ ψ y t) ψx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ ψ z t) y) ψxx x ∧
      HasDerivWithinAt (fun s ↦ ψ x s) (a t * ψxx - (b t * x ^ 2 - d t - L₁ t - x * f t) * ψ x t -
        (g t - c t * x) * ψx - h₁ x t * ψ x t * φ x t ^ 2 + M₁ x t) S t ∧
      HasDerivAt (fun y ↦ φ y t) φx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ φ z t) y) φxx x ∧
      HasDerivWithinAt (fun s ↦ φ x s) (a t * φxx - (b t * x ^ 2 - d t - L₁ t - x * f t) * φ x t -
        (g t - c t * x) * φx + h₁ x t * ψ x t * φ x t ^ 2 + M₂ x t) S t := by rfl

/-- Generalized variable-coefficient coupled Burgers system on `ℝ × S`. -/
def IsGenCoupledBurgersSolOn (a c g : ℝ → ℝ) (b₁ b₂ c₁ c₂ : ℝ)
    (ψ φ : ℝ → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x : ℝ, ∀ t ∈ S, ∃ ψx ψxx φx φxx : ℝ,
    HasDerivAt (fun y ↦ ψ y t) ψx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ ψ z t) y) ψxx x ∧
    HasDerivWithinAt (fun s ↦ ψ x s)
      (a t * ψxx - b₁ * a t * ψ x t * ψx - c₁ * a t * (ψx * φ x t + ψ x t * φx) +
        c t * (ψ x t + x * ψx) - g t * ψx) S t ∧
    HasDerivAt (fun y ↦ φ y t) φx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ φ z t) y) φxx x ∧
    HasDerivWithinAt (fun s ↦ φ x s)
      (a t * φxx - b₂ * a t * φ x t * φx - c₂ * a t * (ψx * φ x t + ψ x t * φx) +
        c t * (φ x t + x * φx) - g t * φx) S t
/-- Pointwise differential characterization of `IsGenCoupledBurgersSolOn`. -/
@[simp, grind =] theorem isGenCoupledBurgersSolOn_iff
    {a c g : ℝ → ℝ} {b₁ b₂ c₁ c₂ : ℝ} {ψ φ : ℝ → ℝ → ℝ} {S : Set ℝ} :
    IsGenCoupledBurgersSolOn a c g b₁ b₂ c₁ c₂ ψ φ S ↔ ∀ x : ℝ, ∀ t ∈ S, ∃ ψx ψxx φx φxx : ℝ,
      HasDerivAt (fun y ↦ ψ y t) ψx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ ψ z t) y) ψxx x ∧
      HasDerivWithinAt (fun s ↦ ψ x s)
        (a t * ψxx - b₁ * a t * ψ x t * ψx - c₁ * a t * (ψx * φ x t + ψ x t * φx) +
          c t * (ψ x t + x * ψx) - g t * ψx) S t ∧
      HasDerivAt (fun y ↦ φ y t) φx x ∧ HasDerivAt (fun y ↦ deriv (fun z ↦ φ z t) y) φxx x ∧
      HasDerivWithinAt (fun s ↦ φ x s)
        (a t * φxx - b₂ * a t * φ x t * φx - c₂ * a t * (ψx * φ x t + ψ x t * φx) +
          c t * (φ x t + x * φx) - g t * φx) S t := by rfl

/-! ### 2. Gaussian similarity transformation and master Riccati reduction -/

/-- Gaussian-exponential similarity substitution
`ψ(x, t) = (1 / √μ(t)) exp(α(t) x^2 + δ(t) x + κ(t)) u(β(t) x + ε(t), γ(t))`. -/
def similarityTransform (μ α δ κ β ε γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / sqrt (μ t)) * exp (α t * x ^ 2 + δ t * x + κ t) * u (β t * x + ε t) (γ t)
/-- Unapplied defining equation for `similarityTransform`. -/
theorem similarityTransform_def (μ α δ κ β ε γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    similarityTransform μ α δ κ β ε γ u = fun x t ↦
      (1 / sqrt (μ t)) * exp (α t * x ^ 2 + δ t * x + κ t) * u (β t * x + ε t) (γ t) := by rfl
/-- Pointwise evaluation of `similarityTransform`. -/
@[simp] theorem similarityTransform_apply (μ α δ κ β ε γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    similarityTransform μ α δ κ β ε γ u x t =
      (1 / sqrt (μ t)) * exp (α t * x ^ 2 + δ t * x + κ t) * u (β t * x + ε t) (γ t) := by rfl

private theorem hasDerivAt_lin (b c x : ℝ) : HasDerivAt (fun y ↦ b * y + c) b x :=
  (((hasDerivAt_id x).const_mul b).add_const c).congr_deriv (by simp)

private theorem hasDerivAt_quad (α0 δ0 κ0 x : ℝ) :
    HasDerivAt (fun y ↦ α0 * y ^ 2 + δ0 * y + κ0) (2 * α0 * x + δ0) x := by
  refine (((((hasDerivAt_id x).pow 2).const_mul α0).add
    ((hasDerivAt_id x).const_mul δ0)).add_const κ0).congr_deriv ?_
  simp only [id_eq, Nat.add_one_sub_one, pow_one]; ring

private theorem hasDerivWithinAt_comp₂ {u : ℝ → ℝ → ℝ} {ξ τ : ℝ → ℝ} {S : Set ℝ}
    {t uξ uτ ξ' τ' : ℝ} (hu : DifferentiableAt ℝ (Function.uncurry u) (ξ t, τ t))
    (huξ : HasDerivAt (fun y ↦ u y (τ t)) uξ (ξ t))
    (huτ : HasDerivAt (fun s ↦ u (ξ t) s) uτ (τ t))
    (hξ : HasDerivWithinAt ξ ξ' S t) (hτ : HasDerivWithinAt τ τ' S t) :
    HasDerivWithinAt (fun s ↦ u (ξ s) (τ s)) (uξ * ξ' + uτ * τ') S t := by
  let L := fderiv ℝ (Function.uncurry u) (ξ t, τ t)
  have hF : HasFDerivAt (Function.uncurry u) L (ξ t, τ t) := hu.hasFDerivAt
  have hL1 : uξ = L (1, 0) := huξ.unique (HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ ↦ (y, τ t))
    (ξ t) hF ((hasDerivAt_id' (ξ t)).prodMk (hasDerivAt_const (ξ t) (τ t))))
  have hL2 : uτ = L (0, 1) := huτ.unique (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (ξ t, s))
    (τ t) hF ((hasDerivAt_const (τ t) (ξ t)).prodMk (hasDerivAt_id' (τ t))))
  have hp : ((ξ', τ') : ℝ × ℝ) = ξ' • ((1, 0) : ℝ × ℝ) + τ' • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  refine (HasFDerivAt.comp_hasDerivWithinAt (f := fun s : ℝ ↦ (ξ s, τ s)) t hF
    (hξ.prodMk hτ)).congr_deriv ?_
  rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hL1, ← hL2]; ring

private theorem differentiableAt_fst_slice {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) (y τ : ℝ) :
    DifferentiableAt ℝ (fun z ↦ u z τ) y :=
  (HasFDerivAt.comp_hasDerivAt (f := fun z : ℝ ↦ (z, τ)) y (hu (y, τ)).hasFDerivAt
    ((hasDerivAt_id' y).prodMk (hasDerivAt_const y τ))).differentiableAt

private theorem hasDerivWithinAt_inv_sqrt {μ : ℝ → ℝ} {S : Set ℝ} {t μ' : ℝ}
    (hμ_pos : 0 < μ t) (hμ : HasDerivWithinAt μ μ' S t) :
    HasDerivWithinAt (fun s ↦ 1 / sqrt (μ s))
      ((1 / sqrt (μ t)) * (-(1 / 2) * (μ t)⁻¹ * μ')) S t := by
  have hsqrt_pos : 0 < sqrt (μ t) := sqrt_pos.mpr hμ_pos
  have hsqrt : HasDerivWithinAt (fun s ↦ sqrt (μ s)) ((1 / (2 * sqrt (μ t))) * μ') S t :=
    (hasDerivAt_sqrt hμ_pos.ne').comp_hasDerivWithinAt t hμ
  refine ((hasDerivWithinAt_const t S (1 : ℝ)).div hsqrt hsqrt_pos.ne').congr_deriv ?_
  rw [sq_sqrt hμ_pos.le]; field_simp [hμ_pos.ne', hsqrt_pos.ne']; ring

/-- First spatial partial derivative of `similarityTransform`. -/
theorem hasDerivAt_similarityTransform_x {μ α δ κ β ε γ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {x t uξ : ℝ} (huξ : HasDerivAt (fun y ↦ u y (γ t)) uξ (β t * x + ε t)) :
    HasDerivAt (fun y ↦ similarityTransform μ α δ κ β ε γ u y t)
      ((1 / sqrt (μ t)) * exp (α t * x ^ 2 + δ t * x + κ t) *
        (u (β t * x + ε t) (γ t) * (2 * α t * x + δ t) + β t * uξ)) x := by
  have hu_x : HasDerivAt (fun y ↦ u (β t * y + ε t) (γ t)) (uξ * β t) x :=
    HasDerivAt.comp (h := fun y ↦ β t * y + ε t) x huξ (hasDerivAt_lin (β t) (ε t) x)
  rw [show (fun y ↦ similarityTransform μ α δ κ β ε γ u y t) =
      fun y ↦ (1 / sqrt (μ t) * exp (α t * y ^ 2 + δ t * y + κ t)) * u (β t * y + ε t) (γ t) from
    funext fun y ↦ similarityTransform_apply ..]
  exact (((hasDerivAt_quad (α t) (δ t) (κ t) x).exp.const_mul
    (1 / sqrt (μ t))).mul hu_x).congr_deriv (by ring)

/-- Second spatial partial derivative of `similarityTransform`, exhibiting the `2 α(t) u` term. -/
theorem hasDerivAt_deriv_similarityTransform_x {μ α δ κ β ε γ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {x t uξ uξξ : ℝ} (hu_diff : ∀ y : ℝ, DifferentiableAt ℝ (fun z ↦ u z (γ t)) y)
    (huξ : HasDerivAt (fun y ↦ u y (γ t)) uξ (β t * x + ε t))
    (huξξ : HasDerivAt (fun y ↦ deriv (fun z ↦ u z (γ t)) y) uξξ (β t * x + ε t)) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ similarityTransform μ α δ κ β ε γ u z t) y)
      ((1 / sqrt (μ t)) * exp (α t * x ^ 2 + δ t * x + κ t) *
        (u (β t * x + ε t) (γ t) * (2 * α t * x + δ t) ^ 2 +
          2 * β t * uξ * (2 * α t * x + δ t) +
          2 * α t * u (β t * x + ε t) (γ t) + β t ^ 2 * uξξ)) x := by
  rw [show (fun y ↦ deriv (fun z ↦ similarityTransform μ α δ κ β ε γ u z t) y) =
      fun y ↦ (1 / sqrt (μ t)) * exp (α t * y ^ 2 + δ t * y + κ t) *
        (u (β t * y + ε t) (γ t) * (2 * α t * y + δ t) +
          β t * deriv (fun z ↦ u z (γ t)) (β t * y + ε t)) from
    funext fun y ↦ (hasDerivAt_similarityTransform_x (hu_diff (β t * y + ε t)).hasDerivAt).deriv]
  have hlin := hasDerivAt_lin (β t) (ε t) x
  have hu_x : HasDerivAt (fun y ↦ u (β t * y + ε t) (γ t)) (uξ * β t) x :=
    HasDerivAt.comp (h := fun y ↦ β t * y + ε t) x huξ hlin
  have hux_x : HasDerivAt (fun y ↦ deriv (fun z ↦ u z (γ t)) (β t * y + ε t)) (uξξ * β t) x :=
    HasDerivAt.comp (h := fun y ↦ β t * y + ε t) x huξξ hlin
  refine (((hasDerivAt_quad (α t) (δ t) (κ t) x).exp.const_mul (1 / sqrt (μ t))).mul
    ((hu_x.mul (hasDerivAt_lin (2 * α t) (δ t) x)).add (hux_x.const_mul (β t)))).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, huξ.deriv]; ring

/-- Temporal partial derivative within `S` of `similarityTransform`. -/
theorem hasDerivWithinAt_similarityTransform_t {μ α δ κ β ε γ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {S : Set ℝ} {x t μ' α' δ' κ' β' ε' γ' uξ uτ : ℝ}
    (hμ_pos : 0 < μ t) (hμ : HasDerivWithinAt μ μ' S t)
    (hα : HasDerivWithinAt α α' S t) (hδ : HasDerivWithinAt δ δ' S t)
    (hκ : HasDerivWithinAt κ κ' S t) (hβ : HasDerivWithinAt β β' S t)
    (hε : HasDerivWithinAt ε ε' S t) (hγ : HasDerivWithinAt γ γ' S t)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (β t * x + ε t, γ t))
    (huξ : HasDerivAt (fun y ↦ u y (γ t)) uξ (β t * x + ε t))
    (huτ : HasDerivAt (fun s ↦ u (β t * x + ε t) s) uτ (γ t)) :
    HasDerivWithinAt (fun s ↦ similarityTransform μ α δ κ β ε γ u x s)
      ((1 / sqrt (μ t)) * exp (α t * x ^ 2 + δ t * x + κ t) *
        (-(1 / 2) * (μ t)⁻¹ * μ' * u (β t * x + ε t) (γ t) +
          u (β t * x + ε t) (γ t) * (α' * x ^ 2 + δ' * x + κ') +
          γ' * uτ + uξ * (β' * x + ε'))) S t := by
  have hinv := hasDerivWithinAt_inv_sqrt hμ_pos hμ
  have hS : HasDerivWithinAt (fun s ↦ α s * x ^ 2 + δ s * x + κ s)
      (α' * x ^ 2 + δ' * x + κ') S t := ((hα.mul_const (x ^ 2)).add (hδ.mul_const x)).add hκ
  have hu_t := hasDerivWithinAt_comp₂ hu huξ huτ ((hβ.mul_const x).add hε) hγ
  rw [show (fun s ↦ similarityTransform μ α δ κ β ε γ u x s) =
      fun s ↦ ((1 / sqrt (μ s)) * exp (α s * x ^ 2 + δ s * x + κ s)) * u (β s * x + ε s) (γ s)
      from funext fun s ↦ similarityTransform_apply ..]
  exact ((hinv.mul hS.exp).mul hu_t).congr_deriv
    (by simp only [Pi.add_apply, Pi.mul_apply, one_div]; ring)

/-- Bridge from `α(t) = riccatiAlphaOfMu a d μ μ' t` to `μ'(t) = -2 μ(t) (2 a(t) α(t) + d(t))`. -/
theorem hasDerivWithinAt_mu_of_riccatiAlphaOfMu {a d μ μ' α : ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (ha : a t ≠ 0) (hμ0 : μ t ≠ 0) (hμ : HasDerivWithinAt μ (μ' t) S t)
    (hα : α t = riccatiAlphaOfMu a d μ μ' t) :
    HasDerivWithinAt μ (-2 * μ t * (2 * a t * α t + d t)) S t :=
  hμ.congr_deriv (by rw [hα, riccatiAlphaOfMu_apply]; field_simp [ha, hμ0]; ring)

/-- Master single-component Riccati reduction: under `IsRiccatiSystemOn` and
`μ' = -2 μ (2 a α + d)`, the linear differential residual `ψ_t - H(ψ)` of `similarityTransform`
equals `(1 / √μ(t)) exp(α x^2 + δ x + κ) (a(t) β(t)^2 (u_τ - u_{ξξ}))`. -/
theorem hasDerivWithinAt_similarityTransform_riccati
    {a b c d f g μ α δ κ β ε γ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {S : Set ℝ}
    (hric : IsRiccatiSystemOn a b c f g α β γ δ ε κ S) (hμ_pos : ∀ t ∈ S, 0 < μ t)
    (hμ_deriv : ∀ t ∈ S, HasDerivWithinAt μ (-2 * μ t * (2 * a t * α t + d t)) S t)
    (hu : Differentiable ℝ (Function.uncurry u)) {x t uξ uξξ uτ : ℝ} (ht : t ∈ S)
    (huξ : HasDerivAt (fun y ↦ u y (γ t)) uξ (β t * x + ε t))
    (huξξ : HasDerivAt (fun y ↦ deriv (fun z ↦ u z (γ t)) y) uξξ (β t * x + ε t))
    (huτ : HasDerivAt (fun s ↦ u (β t * x + ε t) s) uτ (γ t)) :
    ∃ ψx ψxx : ℝ,
      HasDerivAt (fun y ↦ similarityTransform μ α δ κ β ε γ u y t) ψx x ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ similarityTransform μ α δ κ β ε γ u z t) y) ψxx x ∧
      HasDerivWithinAt (fun s ↦ similarityTransform μ α δ κ β ε γ u x s)
        (a t * ψxx - (b t * x ^ 2 - d t - x * f t) *
            similarityTransform μ α δ κ β ε γ u x t - (g t - c t * x) * ψx +
          (1 / sqrt (μ t)) * exp (α t * x ^ 2 + δ t * x + κ t) *
            (a t * β t ^ 2 * (uτ - uξξ))) S t := by
  rw [isRiccatiSystemOn_iff] at hric
  obtain ⟨hα, hβ, hγ, hδ, hε, hκ⟩ := hric t ht
  have hψt := hasDerivWithinAt_similarityTransform_t (hμ_pos t ht) (hμ_deriv t ht)
    hα hδ hκ hβ hε hγ (hu (β t * x + ε t, γ t)) huξ huτ
  have hμ_cancel : -(1 / 2) * (μ t)⁻¹ * (-2 * μ t * (2 * a t * α t + d t)) =
      2 * a t * α t + d t := by field_simp [(hμ_pos t ht).ne']
  exact ⟨_, _, hasDerivAt_similarityTransform_x (μ := μ) (α := α) (δ := δ) (κ := κ) (ε := ε) huξ,
    hasDerivAt_deriv_similarityTransform_x (μ := μ) (α := α) (δ := δ) (κ := κ) (ε := ε)
      (fun y ↦ differentiableAt_fst_slice hu y (γ t)) huξ huξξ,
    hψt.congr_deriv (by rw [similarityTransform_apply, hμ_cancel]; ring)⟩

/-! ### 3. Main similarity transformation theorems -/

private theorem lift_twoComp_similarityTransform
    {a b c d f g μ α δ κ β ε γ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {S : Set ℝ}
    (hric : IsRiccatiSystemOn a b c f g α β γ δ ε κ S) (hμ_pos : ∀ t ∈ S, 0 < μ t)
    (hμ_deriv : ∀ t ∈ S, HasDerivWithinAt μ (-2 * μ t * (2 * a t * α t + d t)) S t)
    (hu : Differentiable ℝ (Function.uncurry u)) (hv : Differentiable ℝ (Function.uncurry v))
    {x t : ℝ} (ht : t ∈ S) {fu fv : ℝ → ℝ} {Rψ Rφ : ℝ → ℝ → ℝ}
    (huv : ∃ uξ uξξ vξ vξξ : ℝ,
      HasDerivAt (fun y ↦ u y (γ t)) uξ (β t * x + ε t) ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ u z (γ t)) y) uξξ (β t * x + ε t) ∧
      HasDerivAt (fun s ↦ u (β t * x + ε t) s) (fu uξξ) (γ t) ∧
      HasDerivAt (fun y ↦ v y (γ t)) vξ (β t * x + ε t) ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ v z (γ t)) y) vξξ (β t * x + ε t) ∧
      HasDerivAt (fun s ↦ v (β t * x + ε t) s) (fv vξξ) (γ t))
    (hRψ : ∀ ψx ψxx uξξ,
      a t * ψxx - (b t * x ^ 2 - d t - x * f t) * similarityTransform μ α δ κ β ε γ u x t -
        (g t - c t * x) * ψx +
        (1 / sqrt (μ t)) * exp (α t * x ^ 2 + δ t * x + κ t) *
          (a t * β t ^ 2 * (fu uξξ - uξξ)) = Rψ ψx ψxx)
    (hRφ : ∀ φx φxx vξξ,
      a t * φxx - (b t * x ^ 2 - d t - x * f t) * similarityTransform μ α δ κ β ε γ v x t -
        (g t - c t * x) * φx +
        (1 / sqrt (μ t)) * exp (α t * x ^ 2 + δ t * x + κ t) *
          (a t * β t ^ 2 * (fv vξξ - vξξ)) = Rφ φx φxx) :
    ∃ ψx ψxx φx φxx : ℝ,
      HasDerivAt (fun y ↦ similarityTransform μ α δ κ β ε γ u y t) ψx x ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ similarityTransform μ α δ κ β ε γ u z t) y) ψxx x ∧
      HasDerivWithinAt (fun s ↦ similarityTransform μ α δ κ β ε γ u x s) (Rψ ψx ψxx) S t ∧
      HasDerivAt (fun y ↦ similarityTransform μ α δ κ β ε γ v y t) φx x ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ similarityTransform μ α δ κ β ε γ v z t) y) φxx x ∧
      HasDerivWithinAt (fun s ↦ similarityTransform μ α δ κ β ε γ v x s) (Rφ φx φxx) S t := by
  obtain ⟨uξ, uξξ, vξ, vξξ, huξ, huξξ, huτ, hvξ, hvξξ, hvτ⟩ := huv
  obtain ⟨ψx, ψxx, hψx, hψxx, hψt⟩ :=
    hasDerivWithinAt_similarityTransform_riccati hric hμ_pos hμ_deriv hu ht huξ huξξ huτ
  obtain ⟨φx, φxx, hφx, hφxx, hφt⟩ :=
    hasDerivWithinAt_similarityTransform_riccati hric hμ_pos hμ_deriv hv ht hvξ hvξξ hvτ
  exact ⟨ψx, ψxx, φx, φxx, hψx, hψxx, hψt.congr_deriv (hRψ ψx ψxx uξξ),
    hφx, hφxx, hφt.congr_deriv (hRφ φx φxx vξξ)⟩

/-- **Generalized Linear Reaction-Diffusion Transformation**: any classical solution `(u, v)` of
`IsLinearRDSol 1 b₁ b₂ u v` with jointly differentiable components lifts via
`similarityTransform` and `IsRiccatiSystemOn` to a solution of `IsGenLinearRDSolOn`. -/
theorem isGenLinearRDSolOn_similarityTransform
    {a b c d f g L₁ L₂ h μ α δ κ β ε γ : ℝ → ℝ} {b₁ b₂ : ℝ} {u v : ℝ → ℝ → ℝ} {S : Set ℝ}
    (hsol : IsLinearRDSol 1 b₁ b₂ u v)
    (hu : Differentiable ℝ (Function.uncurry u)) (hv : Differentiable ℝ (Function.uncurry v))
    (hric : IsRiccatiSystemOn a b c f g α β γ δ ε κ S) (hμ_pos : ∀ t ∈ S, 0 < μ t)
    (hμ_deriv : ∀ t ∈ S, HasDerivWithinAt μ (-2 * μ t * (2 * a t * α t + d t)) S t)
    (hh : ∀ t ∈ S, h t = a t * β t ^ 2)
    (hL₁ : ∀ t ∈ S, L₁ t = -b₁ * a t * β t ^ 2) (hL₂ : ∀ t ∈ S, L₂ t = -b₂ * a t * β t ^ 2) :
    IsGenLinearRDSolOn a b c d f g L₁ L₂ h
      (similarityTransform μ α δ κ β ε γ u) (similarityTransform μ α δ κ β ε γ v) S := by
  rw [isLinearRDSol_iff] at hsol; rw [isGenLinearRDSolOn_iff]; intro x t ht
  refine lift_twoComp_similarityTransform hric hμ_pos hμ_deriv hu hv ht
    (hsol (β t * x + ε t) (γ t)) (fun _ _ _ ↦ ?_) (fun _ _ _ ↦ ?_)
  · rw [similarityTransform_apply, similarityTransform_apply, hh t ht, hL₁ t ht]; ring
  · rw [similarityTransform_apply, hL₂ t ht]; ring


/-- First component `ψ(x, t)` of the exponential-type solution family parameterized by `y : ℝ`. -/
def expLinearRDSolPsi (μ α β γ δ ε κ₁ : ℝ → ℝ) (y x t : ℝ) : ℝ :=
  (1 / sqrt (μ t)) * exp (α t * x ^ 2 + β t * x * y + γ t * y ^ 2 + δ t * x + ε t * y + κ₁ t)
/-- Pointwise evaluation of `expLinearRDSolPsi`. -/
@[simp] theorem expLinearRDSolPsi_apply (μ α β γ δ ε κ₁ : ℝ → ℝ) (y x t : ℝ) :
    expLinearRDSolPsi μ α β γ δ ε κ₁ y x t = (1 / sqrt (μ t)) *
      exp (α t * x ^ 2 + β t * x * y + γ t * y ^ 2 + δ t * x + ε t * y + κ₁ t) := by rfl

/-- Second component `φ(x, t)` of the exponential-type solution family parameterized by `y : ℝ`. -/
def expLinearRDSolPhi (μ α β γ δ ε κ₁ κ₂ : ℝ → ℝ) (y x t : ℝ) : ℝ :=
  (1 / sqrt (μ t)) *
    exp (α t * x ^ 2 + β t * x * y + γ t * y ^ 2 + δ t * x + ε t * y + κ₁ t + κ₂ t)
/-- Pointwise evaluation of `expLinearRDSolPhi`. -/
@[simp] theorem expLinearRDSolPhi_apply (μ α β γ δ ε κ₁ κ₂ : ℝ → ℝ) (y x t : ℝ) :
    expLinearRDSolPhi μ α β γ δ ε κ₁ κ₂ y x t = (1 / sqrt (μ t)) *
      exp (α t * x ^ 2 + β t * x * y + γ t * y ^ 2 + δ t * x + ε t * y + κ₁ t + κ₂ t) := by rfl

/-- First spatial partial derivative of `expLinearRDSolPsi`. -/
theorem hasDerivAt_expLinearRDSolPsi_x (μ α β γ δ ε κ₁ : ℝ → ℝ) (y x t : ℝ) :
    HasDerivAt (fun z ↦ expLinearRDSolPsi μ α β γ δ ε κ₁ y z t)
      (expLinearRDSolPsi μ α β γ δ ε κ₁ y x t * (2 * α t * x + β t * y + δ t)) x := by
  have hpoly : HasDerivAt
      (fun z ↦ α t * z ^ 2 + β t * z * y + γ t * y ^ 2 + δ t * z + ε t * y + κ₁ t)
      (2 * α t * x + β t * y + δ t) x := by
    refine (((((((hasDerivAt_id x).pow 2).const_mul (α t)).add
      (((hasDerivAt_id x).const_mul (β t)).mul_const y)).add_const (γ t * y ^ 2)).add
      ((hasDerivAt_id x).const_mul (δ t))).add_const (ε t * y) |>.add_const (κ₁ t)).congr_deriv ?_
    simp only [id_eq, Nat.add_one_sub_one, pow_one]; ring
  rw [show (fun z ↦ expLinearRDSolPsi μ α β γ δ ε κ₁ y z t) =
      fun z ↦ (1 / sqrt (μ t)) *
        exp (α t * z ^ 2 + β t * z * y + γ t * y ^ 2 + δ t * z + ε t * y + κ₁ t)
      from funext fun z ↦ expLinearRDSolPsi_apply ..]
  exact (hpoly.exp.const_mul (1 / sqrt (μ t))).congr_deriv (by rw [expLinearRDSolPsi_apply]; ring)

/-- Second spatial partial derivative of `expLinearRDSolPsi`. -/
theorem hasDerivAt_deriv_expLinearRDSolPsi_x (μ α β γ δ ε κ₁ : ℝ → ℝ) (y x t : ℝ) :
    HasDerivAt (fun z ↦ deriv (fun w ↦ expLinearRDSolPsi μ α β γ δ ε κ₁ y w t) z)
      (expLinearRDSolPsi μ α β γ δ ε κ₁ y x t *
        ((2 * α t * x + β t * y + δ t) ^ 2 + 2 * α t)) x := by
  rw [show (fun z ↦ deriv (fun w ↦ expLinearRDSolPsi μ α β γ δ ε κ₁ y w t) z) =
      fun z ↦ expLinearRDSolPsi μ α β γ δ ε κ₁ y z t * (2 * α t * z + β t * y + δ t)
      from funext fun z ↦ (hasDerivAt_expLinearRDSolPsi_x μ α β γ δ ε κ₁ y z t).deriv]
  exact ((hasDerivAt_expLinearRDSolPsi_x μ α β γ δ ε κ₁ y x t).mul
    ((hasDerivAt_lin (2 * α t) (β t * y) x).add_const (δ t))).congr_deriv (by ring)

/-- Temporal partial derivative within `S` of `expLinearRDSolPsi`. -/
theorem hasDerivWithinAt_expLinearRDSolPsi_t {μ α β γ δ ε κ₁ : ℝ → ℝ} {S : Set ℝ}
    {y x t μ' α' β' γ' δ' ε' κ₁' : ℝ}
    (hμ_pos : 0 < μ t) (hμ : HasDerivWithinAt μ μ' S t)
    (hα : HasDerivWithinAt α α' S t) (hβ : HasDerivWithinAt β β' S t)
    (hγ : HasDerivWithinAt γ γ' S t) (hδ : HasDerivWithinAt δ δ' S t)
    (hε : HasDerivWithinAt ε ε' S t) (hκ₁ : HasDerivWithinAt κ₁ κ₁' S t) :
    HasDerivWithinAt (fun s ↦ expLinearRDSolPsi μ α β γ δ ε κ₁ y x s)
      (expLinearRDSolPsi μ α β γ δ ε κ₁ y x t *
        (-(1 / 2) * (μ t)⁻¹ * μ' + α' * x ^ 2 + β' * x * y + γ' * y ^ 2 +
          δ' * x + ε' * y + κ₁')) S t := by
  have hinv := hasDerivWithinAt_inv_sqrt hμ_pos hμ
  have hS : HasDerivWithinAt
      (fun s ↦ α s * x ^ 2 + β s * x * y + γ s * y ^ 2 + δ s * x + ε s * y + κ₁ s)
      (α' * x ^ 2 + β' * x * y + γ' * y ^ 2 + δ' * x + ε' * y + κ₁') S t :=
    (((((hα.mul_const (x ^ 2)).add ((hβ.mul_const x).mul_const y)).add
      (hγ.mul_const (y ^ 2))).add (hδ.mul_const x)).add (hε.mul_const y)).add hκ₁
  rw [show (fun s ↦ expLinearRDSolPsi μ α β γ δ ε κ₁ y x s) =
      fun s ↦ (1 / sqrt (μ s)) *
        exp (α s * x ^ 2 + β s * x * y + γ s * y ^ 2 + δ s * x + ε s * y + κ₁ s)
      from funext fun s ↦ expLinearRDSolPsi_apply ..]
  exact (hinv.mul hS.exp).congr_deriv (by simp only [expLinearRDSolPsi_apply, one_div]; ring)

/-- **Exponential-Type Solutions for the Linear Reaction-Diffusion System**: under
`IsModifiedRiccatiSystemOn` and `μ' = -2 μ (2 a α + d)`, `(expLinearRDSolPsi, expLinearRDSolPhi)`
solves `IsGenLinearRDSolOn` with `L₁ = L₂ = 0` for every real parameter `y`. -/
theorem isGenLinearRDSolOn_expLinearRDSol
    {a b c d f g h μ α β γ δ ε κ₁ κ₂ : ℝ → ℝ} {S : Set ℝ}
    (hric : IsModifiedRiccatiSystemOn a b c f g h α β γ δ ε κ₁ κ₂ S)
    (hμ_pos : ∀ t ∈ S, 0 < μ t)
    (hμ_deriv : ∀ t ∈ S, HasDerivWithinAt μ (-2 * μ t * (2 * a t * α t + d t)) S t) (y : ℝ) :
    IsGenLinearRDSolOn a b c d f g (fun _ ↦ 0) (fun _ ↦ 0) h
      (expLinearRDSolPsi μ α β γ δ ε κ₁ y) (expLinearRDSolPhi μ α β γ δ ε κ₁ κ₂ y) S := by
  rw [isModifiedRiccatiSystemOn_iff] at hric
  have hphi_eq : expLinearRDSolPhi μ α β γ δ ε κ₁ κ₂ y =
      expLinearRDSolPsi μ α β γ δ ε (fun s ↦ κ₁ s + κ₂ s) y := by
    ext z s; rw [expLinearRDSolPhi_apply, expLinearRDSolPsi_apply]; ring_nf
  rw [hphi_eq, isGenLinearRDSolOn_iff]; intro x t ht
  obtain ⟨hα, hβ, hγ, hδ, hε, hκ₁, hκ₂⟩ := hric t ht
  have hμ_cancel : -(1 / 2) * (μ t)⁻¹ * (-2 * μ t * (2 * a t * α t + d t)) =
      2 * a t * α t + d t := by field_simp [(hμ_pos t ht).ne']
  have hexp_split : expLinearRDSolPsi μ α β γ δ ε (fun s ↦ κ₁ s + κ₂ s) y x t =
      expLinearRDSolPsi μ α β γ δ ε κ₁ y x t * exp (κ₂ t) := by
    rw [expLinearRDSolPsi_apply, expLinearRDSolPsi_apply, ← add_assoc, exp_add, ← mul_assoc]
  have hκ12 : HasDerivWithinAt (fun s ↦ κ₁ s + κ₂ s) (a t * δ t ^ 2 - g t * δ t) S t :=
    (hκ₁.add hκ₂).congr_deriv (by ring)
  have hψt := hasDerivWithinAt_expLinearRDSolPsi_t (y := y) (x := x)
    (hμ_pos t ht) (hμ_deriv t ht) hα hβ hγ hδ hε hκ₁
  have hφt := hasDerivWithinAt_expLinearRDSolPsi_t (y := y) (x := x)
    (hμ_pos t ht) (hμ_deriv t ht) hα hβ hγ hδ hε hκ12
  exact ⟨_, _, _, _, hasDerivAt_expLinearRDSolPsi_x .., hasDerivAt_deriv_expLinearRDSolPsi_x ..,
    hψt.congr_deriv (by rw [hμ_cancel, hexp_split]; ring),
    hasDerivAt_expLinearRDSolPsi_x .., hasDerivAt_deriv_expLinearRDSolPsi_x ..,
    hφt.congr_deriv (by rw [hμ_cancel]; ring)⟩

private theorem mul_similarityTransform_cancel {μ α δ κ β ε γ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {x t : ℝ} (hμ_pos : 0 < μ t) (k a_val : ℝ) :
    (-k * a_val * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t))) *
        similarityTransform μ α δ κ β ε γ u x t =
      -k * a_val * β t ^ 2 * u (β t * x + ε t) (γ t) := by
  rw [similarityTransform_apply]
  have hsqrt_ne : sqrt (μ t) ≠ 0 := (sqrt_pos.mpr hμ_pos).ne'
  have hexp : exp (-(α t * x ^ 2 + δ t * x + κ t)) * exp (α t * x ^ 2 + δ t * x + κ t) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  calc (-k * a_val * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t))) *
        (1 / sqrt (μ t) * exp (α t * x ^ 2 + δ t * x + κ t) * u (β t * x + ε t) (γ t))
      = (-k * a_val * β t ^ 2) * (sqrt (μ t) * (1 / sqrt (μ t))) *
          (exp (-(α t * x ^ 2 + δ t * x + κ t)) * exp (α t * x ^ 2 + δ t * x + κ t)) *
          u (β t * x + ε t) (γ t) := by ring
    _ = -k * a_val * β t ^ 2 * u (β t * x + ε t) (γ t) := by
      rw [mul_one_div_cancel hsqrt_ne, hexp]; ring

/-- **Generalized Two-Component Diffusive Lotka--Volterra Transformation**: transforms any
jointly differentiable solution of `IsTwoCompDLVSol` into a solution of `IsGenTwoCompDLVSolOn`
under `IsRiccatiSystemOn` and the exponential interaction integrability conditions. -/
theorem isGenTwoCompDLVSolOn_similarityTransform
    {a b c d f g L₁ L₂ μ α δ κ β ε γ : ℝ → ℝ}
    {h₁ r₁ h₂ r₂ u v : ℝ → ℝ → ℝ} {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {S : Set ℝ}
    (hsol : IsTwoCompDLVSol a₁ a₂ b₁ b₂ c₁ c₂ u v)
    (hu : Differentiable ℝ (Function.uncurry u)) (hv : Differentiable ℝ (Function.uncurry v))
    (hric : IsRiccatiSystemOn a b c f g α β γ δ ε κ S) (hμ_pos : ∀ t ∈ S, 0 < μ t)
    (hμ_deriv : ∀ t ∈ S, HasDerivWithinAt μ (-2 * μ t * (2 * a t * α t + d t)) S t)
    (hL₁ : ∀ t ∈ S, L₁ t = a₁ * a t * β t ^ 2) (hL₂ : ∀ t ∈ S, L₂ t = a₂ * a t * β t ^ 2)
    (hh₁ : ∀ x, ∀ t ∈ S,
      h₁ x t = -b₁ * a t * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t)))
    (hh₂ : ∀ x, ∀ t ∈ S,
      h₂ x t = -b₂ * a t * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t)))
    (hr₁ : ∀ x, ∀ t ∈ S,
      r₁ x t = -c₁ * a t * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t)))
    (hr₂ : ∀ x, ∀ t ∈ S,
      r₂ x t = -c₂ * a t * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t))) :
    IsGenTwoCompDLVSolOn a b c d f g L₁ L₂ h₁ r₁ h₂ r₂
      (similarityTransform μ α δ κ β ε γ u) (similarityTransform μ α δ κ β ε γ v) S := by
  rw [isTwoCompDLVSol_iff] at hsol; rw [isGenTwoCompDLVSolOn_iff]; intro x t ht
  refine lift_twoComp_similarityTransform hric hμ_pos hμ_deriv hu hv ht
    (hsol (β t * x + ε t) (γ t)) (fun _ _ _ ↦ ?_) (fun _ _ _ ↦ ?_)
  · rw [hh₁ x t ht, hr₁ x t ht, mul_similarityTransform_cancel (hμ_pos t ht) b₁ (a t),
      mul_similarityTransform_cancel (hμ_pos t ht) c₁ (a t), hL₁ t ht, similarityTransform_apply]
    ring
  · rw [hh₂ x t ht, hr₂ x t ht, mul_similarityTransform_cancel (hμ_pos t ht) b₂ (a t),
      mul_similarityTransform_cancel (hμ_pos t ht) c₂ (a t), hL₂ t ht, similarityTransform_apply]
    ring

/-- **Generalized Three-Component Diffusive Lotka--Volterra Transformation**: transforms any
jointly differentiable solution of `IsThreeCompDLVSol` into a solution of
`IsGenThreeCompDLVSolOn` under `IsRiccatiSystemOn` and the three-species exponential
integrability conditions. -/
theorem isGenThreeCompDLVSolOn_similarityTransform
    {a b c d f g L₁ L₂ L₃ μ α δ κ β ε γ : ℝ → ℝ}
    {h₁ r₁ s₁ h₂ r₂ s₂ h₃ r₃ s₃ u v w : ℝ → ℝ → ℝ}
    {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ e₁ e₂ e₃ : ℝ} {S : Set ℝ}
    (hsol : IsThreeCompDLVSol a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ e₁ e₂ e₃ u v w)
    (hu : Differentiable ℝ (Function.uncurry u)) (hv : Differentiable ℝ (Function.uncurry v))
    (hw : Differentiable ℝ (Function.uncurry w))
    (hric : IsRiccatiSystemOn a b c f g α β γ δ ε κ S) (hμ_pos : ∀ t ∈ S, 0 < μ t)
    (hμ_deriv : ∀ t ∈ S, HasDerivWithinAt μ (-2 * μ t * (2 * a t * α t + d t)) S t)
    (hL₁ : ∀ t ∈ S, L₁ t = a₁ * a t * β t ^ 2) (hL₂ : ∀ t ∈ S, L₂ t = a₂ * a t * β t ^ 2)
    (hL₃ : ∀ t ∈ S, L₃ t = a₃ * a t * β t ^ 2)
    (hh₁ : ∀ x, ∀ t ∈ S,
      h₁ x t = -b₁ * a t * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t)))
    (hh₂ : ∀ x, ∀ t ∈ S,
      h₂ x t = -b₂ * a t * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t)))
    (hh₃ : ∀ x, ∀ t ∈ S,
      h₃ x t = -b₃ * a t * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t)))
    (hr₁ : ∀ x, ∀ t ∈ S,
      r₁ x t = -c₁ * a t * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t)))
    (hr₂ : ∀ x, ∀ t ∈ S,
      r₂ x t = -c₂ * a t * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t)))
    (hr₃ : ∀ x, ∀ t ∈ S,
      r₃ x t = -c₃ * a t * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t)))
    (hs₁ : ∀ x, ∀ t ∈ S,
      s₁ x t = -e₁ * a t * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t)))
    (hs₂ : ∀ x, ∀ t ∈ S,
      s₂ x t = -e₂ * a t * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t)))
    (hs₃ : ∀ x, ∀ t ∈ S,
      s₃ x t = -e₃ * a t * β t ^ 2 * sqrt (μ t) * exp (-(α t * x ^ 2 + δ t * x + κ t))) :
    IsGenThreeCompDLVSolOn a b c d f g L₁ L₂ L₃ h₁ r₁ s₁ h₂ r₂ s₂ h₃ r₃ s₃
      (similarityTransform μ α δ κ β ε γ u) (similarityTransform μ α δ κ β ε γ v)
      (similarityTransform μ α δ κ β ε γ w) S := by
  rw [isThreeCompDLVSol_iff] at hsol; rw [isGenThreeCompDLVSolOn_iff]; intro x t ht
  obtain ⟨uξ, uξξ, vξ, vξξ, wξ, wξξ, huξ, huξξ, huτ, hvξ, hvξξ, hvτ, hwξ, hwξξ, hwτ⟩ :=
    hsol (β t * x + ε t) (γ t)
  obtain ⟨ψx, ψxx, hψx, hψxx, hψt⟩ :=
    hasDerivWithinAt_similarityTransform_riccati hric hμ_pos hμ_deriv hu ht huξ huξξ huτ
  obtain ⟨φx, φxx, hφx, hφxx, hφt⟩ :=
    hasDerivWithinAt_similarityTransform_riccati hric hμ_pos hμ_deriv hv ht hvξ hvξξ hvτ
  obtain ⟨ϕx, ϕxx, hϕx, hϕxx, hϕt⟩ :=
    hasDerivWithinAt_similarityTransform_riccati hric hμ_pos hμ_deriv hw ht hwξ hwξξ hwτ
  refine ⟨ψx, ψxx, φx, φxx, ϕx, ϕxx, hψx, hψxx, hψt.congr_deriv ?_,
    hφx, hφxx, hφt.congr_deriv ?_, hϕx, hϕxx, hϕt.congr_deriv ?_⟩
  · rw [hh₁ x t ht, hr₁ x t ht, hs₁ x t ht, mul_similarityTransform_cancel (hμ_pos t ht) b₁ (a t),
      mul_similarityTransform_cancel (hμ_pos t ht) c₁ (a t),
      mul_similarityTransform_cancel (hμ_pos t ht) e₁ (a t), hL₁ t ht, similarityTransform_apply]
    ring
  · rw [hh₂ x t ht, hr₂ x t ht, hs₂ x t ht, mul_similarityTransform_cancel (hμ_pos t ht) b₂ (a t),
      mul_similarityTransform_cancel (hμ_pos t ht) c₂ (a t),
      mul_similarityTransform_cancel (hμ_pos t ht) e₂ (a t), hL₂ t ht, similarityTransform_apply]
    ring
  · rw [hh₃ x t ht, hr₃ x t ht, hs₃ x t ht, mul_similarityTransform_cancel (hμ_pos t ht) b₃ (a t),
      mul_similarityTransform_cancel (hμ_pos t ht) c₃ (a t),
      mul_similarityTransform_cancel (hμ_pos t ht) e₃ (a t), hL₃ t ht, similarityTransform_apply]
    ring

/-- **Generalized Gray--Scott Transformation**: transforms any jointly differentiable solution of
`IsGrayScottSol b₁ b₂ u v` into a solution of `IsGenGrayScottSolOn` under `IsRiccatiSystemOn` and
the cubic-interaction and feed-term integrability conditions. -/
theorem isGenGrayScottSolOn_similarityTransform
    {a b c d f g L₁ μ α δ κ β ε γ : ℝ → ℝ}
    {h₁ M₁ M₂ u v : ℝ → ℝ → ℝ} {b₁ b₂ : ℝ} {S : Set ℝ}
    (hsol : IsGrayScottSol b₁ b₂ u v)
    (hu : Differentiable ℝ (Function.uncurry u)) (hv : Differentiable ℝ (Function.uncurry v))
    (hric : IsRiccatiSystemOn a b c f g α β γ δ ε κ S) (hμ_pos : ∀ t ∈ S, 0 < μ t)
    (hμ_deriv : ∀ t ∈ S, HasDerivWithinAt μ (-2 * μ t * (2 * a t * α t + d t)) S t)
    (hh₁ : ∀ x, ∀ t ∈ S, h₁ x t = a t * β t ^ 2 * μ t * exp (-2 * (α t * x ^ 2 + δ t * x + κ t)))
    (hL₁ : ∀ t ∈ S, L₁ t = -b₁ * a t * β t ^ 2)
    (hM₁ : ∀ x, ∀ t ∈ S,
      M₁ x t = b₁ * a t * β t ^ 2 * (1 / sqrt (μ t)) * exp (α t * x ^ 2 + δ t * x + κ t))
    (hM₂ : ∀ x, ∀ t ∈ S,
      M₂ x t = b₂ * a t * β t ^ 2 * (1 / sqrt (μ t)) * exp (α t * x ^ 2 + δ t * x + κ t)) :
    IsGenGrayScottSolOn a b c d f g L₁ h₁ M₁ M₂
      (similarityTransform μ α δ κ β ε γ u) (similarityTransform μ α δ κ β ε γ v) S := by
  rw [isGrayScottSol_iff] at hsol; rw [isGenGrayScottSolOn_iff]; intro x t ht
  have hcubic : h₁ x t * similarityTransform μ α δ κ β ε γ u x t *
        similarityTransform μ α δ κ β ε γ v x t ^ 2 =
      (1 / sqrt (μ t)) * exp (α t * x ^ 2 + δ t * x + κ t) *
        (a t * β t ^ 2 * (u (β t * x + ε t) (γ t) * v (β t * x + ε t) (γ t) ^ 2)) := by
    rw [hh₁ x t ht, similarityTransform_apply, similarityTransform_apply]
    let Sxt := α t * x ^ 2 + δ t * x + κ t
    have hsqrt_ne : sqrt (μ t) ≠ 0 := (sqrt_pos.mpr (hμ_pos t ht)).ne'
    have hμ_inv : μ t * (1 / sqrt (μ t)) ^ 3 = 1 / sqrt (μ t) :=
      (congrArg (· * (1 / sqrt (μ t)) ^ 3) (sq_sqrt (hμ_pos t ht).le).symm).trans
        (by field_simp [hsqrt_ne])
    have hexp : exp (-2 * Sxt) * exp Sxt * exp Sxt ^ 2 = exp Sxt := by
      rw [sq, ← exp_add, ← exp_add, ← exp_add]; exact congrArg exp (by ring)
    calc a t * β t ^ 2 * μ t * exp (-2 * Sxt) *
            (1 / sqrt (μ t) * exp Sxt * u (β t * x + ε t) (γ t)) *
            (1 / sqrt (μ t) * exp Sxt * v (β t * x + ε t) (γ t)) ^ 2
        = (μ t * (1 / sqrt (μ t)) ^ 3) * (exp (-2 * Sxt) * exp Sxt * exp Sxt ^ 2) *
            (a t * β t ^ 2 * (u (β t * x + ε t) (γ t) * v (β t * x + ε t) (γ t) ^ 2)) := by ring
      _ = (1 / sqrt (μ t)) * exp Sxt *
            (a t * β t ^ 2 * (u (β t * x + ε t) (γ t) * v (β t * x + ε t) (γ t) ^ 2)) := by
        rw [hμ_inv, hexp]
  refine lift_twoComp_similarityTransform hric hμ_pos hμ_deriv hu hv ht
    (hsol (β t * x + ε t) (γ t)) (fun _ _ _ ↦ ?_) (fun _ _ _ ↦ ?_)
  · rw [hcubic, hL₁ t ht, hM₁ x t ht, similarityTransform_apply]; ring
  · rw [hcubic, hL₁ t ht, hM₂ x t ht, similarityTransform_apply]; ring

/-- Scaling similarity substitution `ψ(x, t) = β(t) u(β(t) x + ε(t), γ(t))` for coupled Burgers. -/
def burgersSimilarityTransform (β ε γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  β t * u (β t * x + ε t) (γ t)
/-- Unapplied defining equation for `burgersSimilarityTransform`. -/
theorem burgersSimilarityTransform_def (β ε γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    burgersSimilarityTransform β ε γ u = fun x t ↦ β t * u (β t * x + ε t) (γ t) := by rfl
/-- Pointwise evaluation of `burgersSimilarityTransform`. -/
@[simp] theorem burgersSimilarityTransform_apply (β ε γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    burgersSimilarityTransform β ε γ u x t = β t * u (β t * x + ε t) (γ t) := by rfl

/-- First spatial partial derivative `ψ_x = β(t)^2 u_ξ` of `burgersSimilarityTransform`. -/
theorem hasDerivAt_burgersSimilarityTransform_x {β ε γ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {x t uξ : ℝ} (huξ : HasDerivAt (fun y ↦ u y (γ t)) uξ (β t * x + ε t)) :
    HasDerivAt (fun y ↦ burgersSimilarityTransform β ε γ u y t) (β t ^ 2 * uξ) x := by
  have hu_x : HasDerivAt (fun y ↦ u (β t * y + ε t) (γ t)) (uξ * β t) x :=
    HasDerivAt.comp (h := fun y ↦ β t * y + ε t) x huξ (hasDerivAt_lin (β t) (ε t) x)
  rw [show (fun y ↦ burgersSimilarityTransform β ε γ u y t) =
      fun y ↦ β t * u (β t * y + ε t) (γ t) from funext fun y ↦ burgersSimilarityTransform_apply ..]
  exact (hu_x.const_mul (β t)).congr_deriv (by ring)

/-- Second spatial partial derivative `ψ_{xx} = β(t)^3 u_{ξξ}` of `burgersSimilarityTransform`. -/
theorem hasDerivAt_deriv_burgersSimilarityTransform_x {β ε γ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {x t uξξ : ℝ} (hu_diff : ∀ y : ℝ, DifferentiableAt ℝ (fun z ↦ u z (γ t)) y)
    (huξξ : HasDerivAt (fun y ↦ deriv (fun z ↦ u z (γ t)) y) uξξ (β t * x + ε t)) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ burgersSimilarityTransform β ε γ u z t) y)
      (β t ^ 3 * uξξ) x := by
  rw [show (fun y ↦ deriv (fun z ↦ burgersSimilarityTransform β ε γ u z t) y) =
      fun y ↦ β t ^ 2 * deriv (fun z ↦ u z (γ t)) (β t * y + ε t) from
    funext fun y ↦ (hasDerivAt_burgersSimilarityTransform_x
      (hu_diff (β t * y + ε t)).hasDerivAt).deriv]
  have hux_x : HasDerivAt (fun y ↦ deriv (fun z ↦ u z (γ t)) (β t * y + ε t)) (uξξ * β t) x :=
    HasDerivAt.comp (h := fun y ↦ β t * y + ε t) x huξξ (hasDerivAt_lin (β t) (ε t) x)
  exact (hux_x.const_mul (β t ^ 2)).congr_deriv (by ring)

/-- Temporal partial derivative within `S` of `burgersSimilarityTransform`. -/
theorem hasDerivWithinAt_burgersSimilarityTransform_t {β ε γ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {S : Set ℝ} {x t β' ε' γ' uξ uτ : ℝ}
    (hβ : HasDerivWithinAt β β' S t) (hε : HasDerivWithinAt ε ε' S t)
    (hγ : HasDerivWithinAt γ γ' S t)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (β t * x + ε t, γ t))
    (huξ : HasDerivAt (fun y ↦ u y (γ t)) uξ (β t * x + ε t))
    (huτ : HasDerivAt (fun s ↦ u (β t * x + ε t) s) uτ (γ t)) :
    HasDerivWithinAt (fun s ↦ burgersSimilarityTransform β ε γ u x s)
      (β' * u (β t * x + ε t) (γ t) + β t * (uξ * (β' * x + ε') + uτ * γ')) S t := by
  have hu_t := hasDerivWithinAt_comp₂ hu huξ huτ ((hβ.mul_const x).add hε) hγ
  rw [show (fun s ↦ burgersSimilarityTransform β ε γ u x s) =
      fun s ↦ β s * u (β s * x + ε s) (γ s)
      from funext fun s ↦ burgersSimilarityTransform_apply ..]
  exact (hβ.mul hu_t).congr_deriv (by simp only [Pi.add_apply])

/-- **Generalized Coupled Burgers Transformation**: transforms any jointly differentiable solution
`(u, v)` of `IsCoupledBurgersSol` into a solution of `IsGenCoupledBurgersSolOn` whenever
`(β, γ, ε)` satisfies `IsReducedRiccatiSystemOn a c g β γ ε S`. -/
theorem isGenCoupledBurgersSolOn_burgersSimilarityTransform
    {a c g β ε γ : ℝ → ℝ} {b₁ b₂ c₁ c₂ : ℝ} {u v : ℝ → ℝ → ℝ} {S : Set ℝ}
    (hsol : IsCoupledBurgersSol b₁ b₂ c₁ c₂ u v)
    (hu : Differentiable ℝ (Function.uncurry u)) (hv : Differentiable ℝ (Function.uncurry v))
    (hric : IsReducedRiccatiSystemOn a c g β γ ε S) :
    IsGenCoupledBurgersSolOn a c g b₁ b₂ c₁ c₂
      (burgersSimilarityTransform β ε γ u) (burgersSimilarityTransform β ε γ v) S := by
  rw [isCoupledBurgersSol_iff] at hsol; rw [isReducedRiccatiSystemOn_iff] at hric
  rw [isGenCoupledBurgersSolOn_iff]; intro x t ht
  obtain ⟨hβ, hγ, hε⟩ := hric t ht
  obtain ⟨uξ, uξξ, vξ, vξξ, huξ, huξξ, huτ, hvξ, hvξξ, hvτ⟩ := hsol (β t * x + ε t) (γ t)
  have hψx := hasDerivAt_burgersSimilarityTransform_x (ε := ε) huξ
  have hψxx := hasDerivAt_deriv_burgersSimilarityTransform_x (ε := ε)
    (fun y ↦ differentiableAt_fst_slice hu y (γ t)) huξξ
  have hψt := hasDerivWithinAt_burgersSimilarityTransform_t hβ hε hγ
    (hu (β t * x + ε t, γ t)) huξ huτ
  have hφx := hasDerivAt_burgersSimilarityTransform_x (ε := ε) hvξ
  have hφxx := hasDerivAt_deriv_burgersSimilarityTransform_x (ε := ε)
    (fun y ↦ differentiableAt_fst_slice hv y (γ t)) hvξξ
  have hφt := hasDerivWithinAt_burgersSimilarityTransform_t hβ hε hγ
    (hv (β t * x + ε t, γ t)) hvξ hvτ
  refine ⟨_, _, _, _, hψx, hψxx, hψt.congr_deriv ?_, hφx, hφxx, hφt.congr_deriv ?_⟩
  · rw [burgersSimilarityTransform_apply, burgersSimilarityTransform_apply]; ring
  · rw [burgersSimilarityTransform_apply, burgersSimilarityTransform_apply]; ring

/-! ### 4. Joint differentiability of classical wave profiles -/

private theorem differentiable_tanh_lin₂ (k ω d : ℝ) :
    Differentiable ℝ (fun p : ℝ × ℝ ↦ tanh (k * p.1 - ω * p.2 + d)) := by
  have htanh : Differentiable ℝ tanh := fun x ↦ (hasDerivAt_tanh x).differentiableAt
  exact htanh.comp (((differentiable_fst.const_mul k).sub (differentiable_snd.const_mul ω)).add
    (differentiable_const d))

/-- Joint `ℝ × ℝ` differentiability of `linearRDSolU`. -/
theorem differentiable_uncurry_linearRDSolU (a₁ b₁ b₂ : ℝ) :
    Differentiable ℝ (Function.uncurry (linearRDSolU a₁ b₁ b₂)) := by
  rw [show Function.uncurry (linearRDSolU a₁ b₁ b₂) = fun p : ℝ × ℝ ↦
      (exp (-(b₁ + a₁) * p.2) + exp (-(b₂ + a₁) * p.2)) * cos p.1 from
    funext fun p ↦ linearRDSolU_apply a₁ b₁ b₂ p.1 p.2]
  have hexp : Differentiable ℝ exp := fun x ↦ (hasDerivAt_exp x).differentiableAt
  have hcos : Differentiable ℝ cos := fun x ↦ (hasDerivAt_cos x).differentiableAt
  exact ((hexp.comp (differentiable_snd.const_mul (-(b₁ + a₁)))).add
    (hexp.comp (differentiable_snd.const_mul (-(b₂ + a₁))))).mul (hcos.comp differentiable_fst)

/-- Joint `ℝ × ℝ` differentiability of `linearRDSolV`. -/
theorem differentiable_uncurry_linearRDSolV (a₁ b₁ b₂ : ℝ) :
    Differentiable ℝ (Function.uncurry (linearRDSolV a₁ b₁ b₂)) := by
  rw [show Function.uncurry (linearRDSolV a₁ b₁ b₂) = fun p : ℝ × ℝ ↦
      (b₁ - b₂) * exp (-(b₂ + a₁) * p.2) * cos p.1 from
    funext fun p ↦ linearRDSolV_apply a₁ b₁ b₂ p.1 p.2]
  have hexp : Differentiable ℝ exp := fun x ↦ (hasDerivAt_exp x).differentiableAt
  have hcos : Differentiable ℝ cos := fun x ↦ (hasDerivAt_cos x).differentiableAt
  exact ((hexp.comp (differentiable_snd.const_mul (-(b₂ + a₁)))).const_mul (b₁ - b₂)).mul
    (hcos.comp differentiable_fst)

/-- Joint `ℝ × ℝ` differentiability of `twoCompDLVWaveU`. -/
theorem differentiable_uncurry_twoCompDLVWaveU (A B : ℝ) :
    Differentiable ℝ (Function.uncurry (twoCompDLVWaveU A B)) := by
  rw [show Function.uncurry (twoCompDLVWaveU A B) = fun p : ℝ × ℝ ↦
      (A / (4 * B)) * (1 - tanh (sqrt (A / 24) * p.1 - (5 * A / 12) * p.2 + 0)) ^ 2 from
    funext fun p ↦ by rw [add_zero]; exact twoCompDLVWaveU_apply A B p.1 p.2]
  exact (((differentiable_const (1 : ℝ)).sub
    (differentiable_tanh_lin₂ (sqrt (A / 24)) (5 * A / 12) 0)).pow 2).const_mul (A / (4 * B))

/-- Joint `ℝ × ℝ` differentiability of `twoCompDLVWaveV`. -/
theorem differentiable_uncurry_twoCompDLVWaveV (A B ν₀ ν₁ : ℝ) :
    Differentiable ℝ (Function.uncurry (twoCompDLVWaveV A B ν₀ ν₁)) := by
  rw [show Function.uncurry (twoCompDLVWaveV A B ν₀ ν₁) = fun p : ℝ × ℝ ↦
      ν₀ + ν₁ * Function.uncurry (twoCompDLVWaveU A B) p from
    funext fun p ↦ twoCompDLVWaveV_apply A B ν₀ ν₁ p.1 p.2]
  exact (differentiable_const ν₀).add ((differentiable_uncurry_twoCompDLVWaveU A B).const_mul ν₁)

/-- Joint `ℝ × ℝ` differentiability of `threeCompDLVWaveU`. -/
theorem differentiable_uncurry_threeCompDLVWaveU (a₁ θ : ℝ) :
    Differentiable ℝ (Function.uncurry (threeCompDLVWaveU a₁ θ)) := by
  rw [show Function.uncurry (threeCompDLVWaveU a₁ θ) = fun p : ℝ × ℝ ↦
      (2 + θ - a₁ / 4) * (1 - tanh (1 * p.1 - θ * p.2 + 0)) ^ 2 from
    funext fun p ↦ by rw [one_mul, add_zero]; exact threeCompDLVWaveU_apply a₁ θ p.1 p.2]
  exact (((differentiable_const (1 : ℝ)).sub
    (differentiable_tanh_lin₂ 1 θ 0)).pow 2).const_mul (2 + θ - a₁ / 4)

/-- Joint `ℝ × ℝ` differentiability of `threeCompDLVWaveV`. -/
theorem differentiable_uncurry_threeCompDLVWaveV (a₁ θ : ℝ) :
    Differentiable ℝ (Function.uncurry (threeCompDLVWaveV a₁ θ)) := by
  rw [show Function.uncurry (threeCompDLVWaveV a₁ θ) = fun p : ℝ × ℝ ↦
      (a₁ / 4) * (1 + tanh (1 * p.1 - θ * p.2 + 0)) ^ 2 from
    funext fun p ↦ by rw [one_mul, add_zero]; exact threeCompDLVWaveV_apply a₁ θ p.1 p.2]
  exact (((differentiable_const (1 : ℝ)).add
    (differentiable_tanh_lin₂ 1 θ 0)).pow 2).const_mul (a₁ / 4)

/-- Joint `ℝ × ℝ` differentiability of `threeCompDLVWaveW`. -/
theorem differentiable_uncurry_threeCompDLVWaveW (a₁ θ : ℝ) :
    Differentiable ℝ (Function.uncurry (threeCompDLVWaveW a₁ θ)) := by
  rw [show Function.uncurry (threeCompDLVWaveW a₁ θ) = fun p : ℝ × ℝ ↦
      (a₁ - θ - 2) * (1 - tanh (1 * p.1 - θ * p.2 + 0)) from
    funext fun p ↦ by rw [one_mul, add_zero]; exact threeCompDLVWaveW_apply a₁ θ p.1 p.2]
  exact ((differentiable_const (1 : ℝ)).sub
    (differentiable_tanh_lin₂ 1 θ 0)).const_mul (a₁ - θ - 2)

/-- Joint `ℝ × ℝ` differentiability of `grayScottWaveU`. -/
theorem differentiable_uncurry_grayScottWaveU (b₁ : ℝ) :
    Differentiable ℝ (Function.uncurry (grayScottWaveU b₁)) := by
  let k := sqrt (1 + sqrt (1 - 4 * b₁) - 2 * b₁) / 4
  let amp := sqrt (2 + 2 * sqrt (1 - 4 * b₁) - 4 * b₁) / 4
  rw [show Function.uncurry (grayScottWaveU b₁) = fun p : ℝ × ℝ ↦
      (3 - sqrt (1 - 4 * b₁)) / 4 - amp * tanh (k * p.1 - (k * grayScottTheta b₁) * p.2 + 0) from
    funext fun p ↦ by
      change grayScottWaveU b₁ p.1 p.2 = _; rw [grayScottWaveU_apply]; dsimp only [k, amp]
      exact congrArg (fun z ↦ (3 - sqrt (1 - 4 * b₁)) / 4 - amp * tanh z) (by ring)]
  exact (differentiable_const _).sub
    ((differentiable_tanh_lin₂ k (k * grayScottTheta b₁) 0).const_mul amp)

/-- Joint `ℝ × ℝ` differentiability of `grayScottWaveV`. -/
theorem differentiable_uncurry_grayScottWaveV (b₁ : ℝ) :
    Differentiable ℝ (Function.uncurry (grayScottWaveV b₁)) := by
  let k := sqrt (1 + sqrt (1 - 4 * b₁) - 2 * b₁) / 4
  let amp := sqrt (2 + 2 * sqrt (1 - 4 * b₁) - 4 * b₁) / 4
  rw [show Function.uncurry (grayScottWaveV b₁) = fun p : ℝ × ℝ ↦
      (1 + sqrt (1 - 4 * b₁)) / 4 + amp * tanh (k * p.1 - (k * grayScottTheta b₁) * p.2 + 0) from
    funext fun p ↦ by
      change grayScottWaveV b₁ p.1 p.2 = _; rw [grayScottWaveV_apply]; dsimp only [k, amp]
      exact congrArg (fun z ↦ (1 + sqrt (1 - 4 * b₁)) / 4 + amp * tanh z) (by ring)]
  exact (differentiable_const _).add
    ((differentiable_tanh_lin₂ k (k * grayScottTheta b₁) 0).const_mul amp)

/-- Joint `ℝ × ℝ` differentiability of `coupledBurgersWaveU`. -/
theorem differentiable_uncurry_coupledBurgersWaveU (c₁ c₂ A B : ℝ) :
    Differentiable ℝ (Function.uncurry (coupledBurgersWaveU c₁ c₂ A B)) := by
  rw [show Function.uncurry (coupledBurgersWaveU c₁ c₂ A B) = fun p : ℝ × ℝ ↦
      B - (2 * A * coupledBurgersAlpha c₁ c₂) * tanh ((20 * A) * p.1 - (2 * A ^ 2) * p.2 +
        (-10 * A)) from funext fun p ↦ by
      change coupledBurgersWaveU c₁ c₂ A B p.1 p.2 = _; rw [coupledBurgersWaveU_apply]
      exact congrArg (fun z ↦ B - 2 * A * coupledBurgersAlpha c₁ c₂ * tanh z) (by ring)]
  exact (differentiable_const B).sub
    ((differentiable_tanh_lin₂ (20 * A) (2 * A ^ 2) (-10 * A)).const_mul
      (2 * A * coupledBurgersAlpha c₁ c₂))

/-- Joint `ℝ × ℝ` differentiability of `coupledBurgersWaveV`. -/
theorem differentiable_uncurry_coupledBurgersWaveV (c₁ c₂ A B : ℝ) :
    Differentiable ℝ (Function.uncurry (coupledBurgersWaveV c₁ c₂ A B)) := by
  rw [show Function.uncurry (coupledBurgersWaveV c₁ c₂ A B) = fun p : ℝ × ℝ ↦
      (B * coupledBurgersAlpha c₁ c₂) * tanh ((20 * A) * p.1 - (2 * A ^ 2) * p.2 +
        (-10 * A)) from funext fun p ↦ by
      change coupledBurgersWaveV c₁ c₂ A B p.1 p.2 = _; rw [coupledBurgersWaveV_apply]
      exact congrArg (fun z ↦ B * coupledBurgersAlpha c₁ c₂ * tanh z) (by ring)]
  exact (differentiable_tanh_lin₂ (20 * A) (2 * A ^ 2) (-10 * A)).const_mul
    (B * coupledBurgersAlpha c₁ c₂)

end Papers.arxiv_2406_17690
