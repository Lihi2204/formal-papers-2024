module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Vaszary, "Carleman Linearization of
   Partial Differential Equations", arXiv:2412.00014 (v1), https://arxiv.org/abs/2412.00014v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2412_00014.PdeCarleman
public import Papers.arxiv_2412_00014.PdeOperators

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FinCases

/-!
# Carleman Linearization of the 1D Two-Species Vlasov Equation

This module formalizes the application of PDE Carleman linearization to the one-dimensional
two-species Vlasov–Poisson plasma equation over phase space $(x^{(1)}, x^{(2)}) \in \mathbb{R}^2$:
$$\frac{\partial u_a(\mathbf{x})}{\partial t}
  = -x^{(2)}\frac{\partial u_a(\mathbf{x})}{\partial x^{(1)}}
    + c_a \frac{\partial u_a(\mathbf{x})}{\partial x^{(2)}}
      \int_{-\infty}^{x^{(1)}} \mathrm{d}w^{(1)} \int_{-\infty}^{\infty} \mathrm{d}w^{(2)}
      \big[u_2(\mathbf{w}) - u_1(\mathbf{w})\big], \quad a \in \{1, 2\},$$
following Section 4.2 of Tamás Á. Vaszary, *Carleman Linearization of Partial Differential
Equations* (`arXiv:2412.00014v1`).

## Main declarations

- `vlasovV₁`, `vlasovV₂`, `vlasovV₂_mul_mem`: canonical phase-space function domains for the
  Vlasov advection and cumulative-electric-field integral-differential operators.
- `vlasovF₀`, `vlasovF₁`, `vlasovF₂`: generator operators $F_0 = 0$,
  $F_1(\mathbf{x}) = -\mathbb{I}_2 x^{(2)} \frac{\partial}{\partial x^{(1)}}$, and the
  $2 \times 4$ matrix $F_2(\mathbf{x}; \mathbf{w})$ eliminating $\mathbf{w}$ via cumulative
  integration.
- `vlasovF₂_anti_pairs` and `vlasov_pde_rhs_eq`: verification of the sign-antisymmetry relations
  $[F_2]_{1,2} = -[F_2]_{1,1}$, $[F_2]_{2,4} = -[F_2]_{2,3}$ and exact recovery of the
  two-species Vlasov PDE system.
- `vlasov_carleman_infinite_system` and `vlasov_carleman_truncation_residual`: infinite
  tridiagonal PDE Carleman system and finite-level truncation residual for the Vlasov equation.
- `vlasovGaussian`, `vlasovGaussian_pos`, `vlasovGaussian_mem_vlasovV₁`: concrete strictly
  positive phase-space Gaussian distribution proving non-vacuity of the Vlasov operator domains.

## Source correspondence

- One-dimensional two-species Vlasov equation, operator definitions $F_0, F_1, F_2$, block
  matrix entries $[F_2]_{1,1}, [F_2]_{1,2}, [F_2]_{2,3}, [F_2]_{2,4}$, and contraction
  $F_2(\mathbf{x}; \mathbf{w})[\mathbf{u}(\mathbf{x}) \otimes \mathbf{u}(\mathbf{w})]$:
  Section 4.2 (eqs. (31)–(37)) of `arxiv.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_00014

open scoped BigOperators
open MeasureTheory

/-! ### Phase-Space Operator Domains for the 1D Two-Species Vlasov Equation -/

/-- Phase-space function domain `vlasovV₁` on `ℝ × ℝ`, requiring partial differentiability in both
position `x.1` and velocity `x.2`, `w₂`-integrability of velocity slices, and `Iic x₁`-integrability
of the velocity integral. -/
def vlasovV₁ : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {f : ℝ × ℝ → ℝ |
    (∀ x : ℝ × ℝ, DifferentiableAt ℝ (fun x₁ ↦ f (x₁, x.2)) x.1) ∧
    (∀ x : ℝ × ℝ, DifferentiableAt ℝ (fun x₂ ↦ f (x.1, x₂)) x.2) ∧
    (∀ w₁ : ℝ, Integrable (fun w₂ : ℝ ↦ f (w₁, w₂))) ∧
    (∀ x₁ : ℝ, IntegrableOn (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, f (w₁, w₂)) (Set.Iic x₁))}
  add_mem' {f g} hf hg := by
    refine ⟨fun x ↦ (hf.1 x).add (hg.1 x), fun x ↦ (hf.2.1 x).add (hg.2.1 x),
      fun w₁ ↦ (hf.2.2.1 w₁).add (hg.2.2.1 w₁), fun x₁ ↦ ?_⟩
    have hsum : (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, (f + g) (w₁, w₂)) =
        (fun w₁ : ℝ ↦ (∫ w₂ : ℝ, f (w₁, w₂)) + ∫ w₂ : ℝ, g (w₁, w₂)) := by
      ext w₁
      exact integral_add (hf.2.2.1 w₁) (hg.2.2.1 w₁)
    rw [hsum]
    exact (hf.2.2.2 x₁).add (hg.2.2.2 x₁)
  zero_mem' := by
    refine ⟨fun _ ↦ differentiableAt_const 0, fun _ ↦ differentiableAt_const 0,
      fun _ ↦ integrable_zero _ _ _, fun _ ↦ ?_⟩
    simp
  smul_mem' c {f} hf := by
    refine ⟨fun x ↦ (hf.1 x).const_mul c, fun x ↦ (hf.2.1 x).const_mul c,
      fun w₁ ↦ (hf.2.2.1 w₁).const_mul c, fun x₁ ↦ ?_⟩
    have hsmul : (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, (c • f) (w₁, w₂)) =
        fun w₁ : ℝ ↦ c * ∫ w₂ : ℝ, f (w₁, w₂) := by
      ext w₁
      exact integral_const_mul c (fun w₂ ↦ f (w₁, w₂))
    rw [hsmul]
    exact (hf.2.2.2 x₁).const_mul c

@[simp]
theorem mem_vlasovV₁ {f : ℝ × ℝ → ℝ} :
    f ∈ vlasovV₁ ↔
      (∀ x : ℝ × ℝ, DifferentiableAt ℝ (fun x₁ ↦ f (x₁, x.2)) x.1) ∧
      (∀ x : ℝ × ℝ, DifferentiableAt ℝ (fun x₂ ↦ f (x.1, x₂)) x.2) ∧
      (∀ w₁ : ℝ, Integrable (fun w₂ : ℝ ↦ f (w₁, w₂))) ∧
      (∀ x₁ : ℝ, IntegrableOn (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, f (w₁, w₂)) (Set.Iic x₁)) :=
  Iff.rfl

/-- Two-point kernel domain `vlasovV₂` on `(ℝ × ℝ) × (ℝ × ℝ)` for the cumulative electric-field
operator $\frac{\partial}{\partial x^{(2)}} \int_{-\infty}^{x^{(1)}} \mathrm{d}w^{(1)}
\int_{-\infty}^{\infty} \mathrm{d}w^{(2)}$. -/
def vlasovV₂ : Submodule ℝ ((ℝ × ℝ) × (ℝ × ℝ) → ℝ) where
  carrier := {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ |
    (∀ (x : ℝ × ℝ) (w₁ : ℝ), Integrable (fun w₂ : ℝ ↦ F (x, (w₁, w₂)))) ∧
    (∀ x : ℝ × ℝ, IntegrableOn (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, F (x, (w₁, w₂))) (Set.Iic x.1)) ∧
    (∀ x : ℝ × ℝ, DifferentiableAt ℝ
      (fun y : ℝ ↦ ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, F ((x.1, y), (w₁, w₂))) x.2)}
  add_mem' {F G} hF hG := by
    refine ⟨fun x w₁ ↦ (hF.1 x w₁).add (hG.1 x w₁), fun x ↦ ?_, fun x ↦ ?_⟩
    · have hsum : (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, (F + G) (x, (w₁, w₂))) =
          fun w₁ : ℝ ↦ (∫ w₂ : ℝ, F (x, (w₁, w₂))) + ∫ w₂ : ℝ, G (x, (w₁, w₂)) := by
        ext w₁
        exact integral_add (hF.1 x w₁) (hG.1 x w₁)
      rw [hsum]
      exact (hF.2.1 x).add (hG.2.1 x)
    · have hsum : (fun y : ℝ ↦ ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, (F + G) ((x.1, y), (w₁, w₂))) =
          fun y : ℝ ↦
            (∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, F ((x.1, y), (w₁, w₂))) +
            (∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, G ((x.1, y), (w₁, w₂))) := by
        ext y
        have hinner : (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, (F + G) ((x.1, y), (w₁, w₂))) =
            fun w₁ : ℝ ↦
              (∫ w₂ : ℝ, F ((x.1, y), (w₁, w₂))) + ∫ w₂ : ℝ, G ((x.1, y), (w₁, w₂)) := by
          ext w₁
          exact integral_add (hF.1 (x.1, y) w₁) (hG.1 (x.1, y) w₁)
        rw [hinner]
        exact integral_add (hF.2.1 (x.1, y)) (hG.2.1 (x.1, y))
      rw [hsum]
      exact (hF.2.2 x).add (hG.2.2 x)
  zero_mem' := by
    refine ⟨fun _ _ ↦ integrable_zero _ _ _, fun _ ↦ ?_, fun x ↦ ?_⟩
    · simp
    · simp [differentiableAt_const]
  smul_mem' c {F} hF := by
    refine ⟨fun x w₁ ↦ (hF.1 x w₁).const_mul c, fun x ↦ ?_, fun x ↦ ?_⟩
    · have hsmul : (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, (c • F) (x, (w₁, w₂))) =
          fun w₁ : ℝ ↦ c * ∫ w₂ : ℝ, F (x, (w₁, w₂)) := by
        ext w₁
        exact integral_const_mul c (fun w₂ ↦ F (x, (w₁, w₂)))
      rw [hsmul]
      exact (hF.2.1 x).const_mul c
    · have hsmul : (fun y : ℝ ↦ ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, (c • F) ((x.1, y), (w₁, w₂))) =
          fun y : ℝ ↦ c * ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, F ((x.1, y), (w₁, w₂)) := by
        ext y
        have hinner : (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, (c • F) ((x.1, y), (w₁, w₂))) =
            fun w₁ : ℝ ↦ c * ∫ w₂ : ℝ, F ((x.1, y), (w₁, w₂)) := by
          ext w₁
          exact integral_const_mul c (fun w₂ ↦ F ((x.1, y), (w₁, w₂)))
        rw [hinner]
        exact integral_const_mul c (fun w₁ ↦ ∫ w₂ : ℝ, F ((x.1, y), (w₁, w₂)))
      rw [hsmul]
      exact (hF.2.2 x).const_mul c

@[simp]
theorem mem_vlasovV₂ {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} :
    F ∈ vlasovV₂ ↔
      (∀ (x : ℝ × ℝ) (w₁ : ℝ), Integrable (fun w₂ : ℝ ↦ F (x, (w₁, w₂)))) ∧
      (∀ x : ℝ × ℝ, IntegrableOn (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, F (x, (w₁, w₂))) (Set.Iic x.1)) ∧
      (∀ x : ℝ × ℝ, DifferentiableAt ℝ
        (fun y : ℝ ↦ ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, F ((x.1, y), (w₁, w₂))) x.2) :=
  Iff.rfl

/-- Two-point products `f p.1 * g p.2` of functions in `vlasovV₁` belong to `vlasovV₂`. -/
theorem vlasovV₂_mul_mem {f g : ℝ × ℝ → ℝ} (hf : f ∈ vlasovV₁) (hg : g ∈ vlasovV₁) :
    (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ f p.1 * g p.2) ∈ vlasovV₂ := by
  refine ⟨fun x w₁ ↦ (hg.2.2.1 w₁).const_mul (f x), fun x ↦ ?_, fun x ↦ ?_⟩
  · have hinner : (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, f x * g (w₁, w₂)) =
        fun w₁ : ℝ ↦ f x * ∫ w₂ : ℝ, g (w₁, w₂) := by
      ext w₁
      exact integral_const_mul (f x) (fun w₂ ↦ g (w₁, w₂))
    rw [hinner]
    exact (hg.2.2.2 x.1).const_mul (f x)
  · have hfact : (fun y : ℝ ↦ ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, f (x.1, y) * g (w₁, w₂)) =
        fun y : ℝ ↦ f (x.1, y) * ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, g (w₁, w₂) := by
      ext y
      have hinner : (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, f (x.1, y) * g (w₁, w₂)) =
          fun w₁ : ℝ ↦ f (x.1, y) * ∫ w₂ : ℝ, g (w₁, w₂) := by
        ext w₁
        exact integral_const_mul (f (x.1, y)) (fun w₂ ↦ g (w₁, w₂))
      rw [hinner]
      exact integral_const_mul (f (x.1, y)) (fun w₁ ↦ ∫ w₂ : ℝ, g (w₁, w₂))
    rw [hfact]
    exact (hf.2.1 x).mul_const _

/-! ### Vlasov Carleman Operators $F_0, F_1, F_2$ -/

/-- Inhomogeneous forcing $F_0(\mathbf{x}) = (0, 0)^\mathsf{T}$ for the Vlasov equation. -/
def vlasovF₀ : (ℝ × ℝ) → Fin 2 → ℝ := 0

@[simp]
theorem vlasovF₀_apply (x : ℝ × ℝ) (a : Fin 2) : vlasovF₀ x a = 0 := rfl

/-- Linear phase-space advection operator
$f \mapsto -x^{(2)} \frac{\partial f}{\partial x^{(1)}}$ on `vlasovV₁`. -/
noncomputable def vlasovDiagLM : vlasovV₁ →ₗ[ℝ] ((ℝ × ℝ) → ℝ) where
  toFun f x := -x.2 * deriv (fun x₁ ↦ f.1 (x₁, x.2)) x.1
  map_add' f g := by
    ext x
    have hf : DifferentiableAt ℝ (fun x₁ ↦ f.1 (x₁, x.2)) x.1 := f.2.1 x
    have hg : DifferentiableAt ℝ (fun x₁ ↦ g.1 (x₁, x.2)) x.1 := g.2.1 x
    have hsum : (fun x₁ ↦ (f + g).1 (x₁, x.2)) =
        (fun x₁ ↦ f.1 (x₁, x.2)) + (fun x₁ ↦ g.1 (x₁, x.2)) := rfl
    rw [hsum, deriv_add hf hg]
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    ext x
    have hsmul : (fun x₁ ↦ (c • f).1 (x₁, x.2)) = c • (fun x₁ ↦ f.1 (x₁, x.2)) := rfl
    rw [hsmul, deriv_const_smul_field]
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

@[simp]
theorem vlasovDiagLM_apply (f : vlasovV₁) (x : ℝ × ℝ) :
    vlasovDiagLM f x = -x.2 * deriv (fun x₁ ↦ f.1 (x₁, x.2)) x.1 := rfl

/-- Diagonal Carleman operator $F_1(\mathbf{x}) = -\mathbb{I}_2\, x^{(2)}
\frac{\partial}{\partial x^{(1)}}$ for the 2-species Vlasov equation. -/
noncomputable def vlasovF₁ :
    Matrix (Fin 2) (Fin 2) (vlasovV₁ →ₗ[ℝ] ((ℝ × ℝ) → ℝ)) :=
  Matrix.diagonal (fun _ ↦ vlasovDiagLM)

@[simp]
theorem vlasovF₁_apply_self (a : Fin 2) (f : vlasovV₁) (x : ℝ × ℝ) :
    vlasovF₁ a a f x = -x.2 * deriv (fun x₁ ↦ f.1 (x₁, x.2)) x.1 := by
  simp [vlasovF₁]

@[simp]
theorem vlasovF₁_apply_of_ne {a b : Fin 2} (hab : a ≠ b) : vlasovF₁ a b = 0 := by
  simp [vlasovF₁, hab]

/-- Cumulative integro-differential kernel operator
$F \mapsto \frac{\partial}{\partial x^{(2)}} \int_{-\infty}^{x^{(1)}} \mathrm{d}w^{(1)}
\int_{-\infty}^{\infty} \mathrm{d}w^{(2)} F(\mathbf{x}, \mathbf{w})$ on `vlasovV₂`. -/
noncomputable def vlasovQuadLM : vlasovV₂ →ₗ[ℝ] ((ℝ × ℝ) → ℝ) where
  toFun F x := deriv (fun y : ℝ ↦ ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, F.1 ((x.1, y), (w₁, w₂))) x.2
  map_add' F G := by
    ext x
    have hsum : (fun y : ℝ ↦ ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, (F + G).1 ((x.1, y), (w₁, w₂))) =
        (fun y : ℝ ↦ ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, F.1 ((x.1, y), (w₁, w₂))) +
        (fun y : ℝ ↦ ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, G.1 ((x.1, y), (w₁, w₂))) := by
      ext y
      have hinner : (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, (F + G).1 ((x.1, y), (w₁, w₂))) =
          fun w₁ : ℝ ↦
            (∫ w₂ : ℝ, F.1 ((x.1, y), (w₁, w₂))) + ∫ w₂ : ℝ, G.1 ((x.1, y), (w₁, w₂)) := by
        ext w₁
        exact integral_add (F.2.1 (x.1, y) w₁) (G.2.1 (x.1, y) w₁)
      rw [hinner]
      exact integral_add (F.2.2.1 (x.1, y)) (G.2.2.1 (x.1, y))
    rw [hsum, deriv_add (F.2.2.2 x) (G.2.2.2 x)]
    rfl
  map_smul' c F := by
    ext x
    have hsmul : (fun y : ℝ ↦ ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, (c • F).1 ((x.1, y), (w₁, w₂))) =
        c • (fun y : ℝ ↦ ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, F.1 ((x.1, y), (w₁, w₂))) := by
      ext y
      have hinner : (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, (c • F).1 ((x.1, y), (w₁, w₂))) =
          fun w₁ : ℝ ↦ c * ∫ w₂ : ℝ, F.1 ((x.1, y), (w₁, w₂)) := by
        ext w₁
        exact integral_const_mul c (fun w₂ ↦ F.1 ((x.1, y), (w₁, w₂)))
      rw [hinner]
      exact integral_const_mul c (fun w₁ ↦ ∫ w₂ : ℝ, F.1 ((x.1, y), (w₁, w₂)))
    rw [hsmul, deriv_const_smul_field]
    rfl

@[simp]
theorem vlasovQuadLM_apply (F : vlasovV₂) (x : ℝ × ℝ) :
    vlasovQuadLM F x =
      deriv (fun y : ℝ ↦ ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, F.1 ((x.1, y), (w₁, w₂))) x.2 := rfl

/-- Superdiagonal operator matrix $F_2(\mathbf{x}; \mathbf{w})$ of shape $2 \times 4$ for the
1D two-species Vlasov equation with coupling constants `c : Fin 2 → ℝ`. -/
noncomputable def vlasovF₂ (c : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2 × Fin 2) (vlasovV₂ →ₗ[ℝ] ((ℝ × ℝ) → ℝ)) :=
  Matrix.of fun a p ↦
    if a = p.1 then (if p.2 = 0 then -(c a) • vlasovQuadLM else c a • vlasovQuadLM) else 0

/-- Antisymmetry relations $[F_2]_{1,2} = -[F_2]_{1,1}$ and $[F_2]_{2,4} = -[F_2]_{2,3}$ matching
Section 4.2 (`eq:F2_12`, `eq:F2_24`) of `arXiv:2412.00014v1`. -/
theorem vlasovF₂_anti_pairs (c : Fin 2 → ℝ) :
    vlasovF₂ c 0 (0, 1) = -vlasovF₂ c 0 (0, 0) ∧
    vlasovF₂ c 1 (1, 1) = -vlasovF₂ c 1 (1, 0) := by
  simp [vlasovF₂]

/-- Contraction of $F_2(\mathbf{x}; \mathbf{w})$ with $\mathbf{u}(\mathbf{x}) \otimes
\mathbf{u}(\mathbf{w})$ yields $c_a \frac{\partial u_a(\mathbf{x})}{\partial x^{(2)}}
\int_{-\infty}^{x^{(1)}} \mathrm{d}w^{(1)} \int_{-\infty}^{\infty} \mathrm{d}w^{(2)}
(u_2(\mathbf{w}) - u_1(\mathbf{w}))$. -/
theorem vlasovF₂_mul_sum (c : Fin 2 → ℝ) (u : (ℝ × ℝ) → Fin 2 → ℝ)
    (hu : ∀ a, (fun x ↦ u x a) ∈ vlasovV₁) (a : Fin 2) (x : ℝ × ℝ) :
    ∑ b : Fin 2, ∑ d : Fin 2,
      vlasovF₂ c a (b, d)
        ⟨fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ u p.1 b * u p.2 d,
          vlasovV₂_mul_mem (hu b) (hu d)⟩ x =
      c a * deriv (fun y ↦ u (x.1, y) a) x.2 *
        ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, (u (w₁, w₂) 1 - u (w₁, w₂) 0) := by
  have heval : ∀ d : Fin 2,
      vlasovQuadLM
        ⟨fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ u p.1 a * u p.2 d,
          vlasovV₂_mul_mem (hu a) (hu d)⟩ x =
        deriv (fun y ↦ u (x.1, y) a) x.2 *
          ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, u (w₁, w₂) d := by
    intro d
    rw [vlasovQuadLM_apply]
    have hfact : (fun y : ℝ ↦ ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, u (x.1, y) a * u (w₁, w₂) d) =
        fun y : ℝ ↦ u (x.1, y) a * ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, u (w₁, w₂) d := by
      ext y
      have hinner : (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, u (x.1, y) a * u (w₁, w₂) d) =
          fun w₁ : ℝ ↦ u (x.1, y) a * ∫ w₂ : ℝ, u (w₁, w₂) d := by
        ext w₁
        exact integral_const_mul (u (x.1, y) a) (fun w₂ ↦ u (w₁, w₂) d)
      rw [hinner]
      exact integral_const_mul (u (x.1, y) a) (fun w₁ ↦ ∫ w₂ : ℝ, u (w₁, w₂) d)
    rw [hfact, deriv_mul_const ((hu a).2.1 x)]
  have hsub :
      (∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, u (w₁, w₂) 1 - u (w₁, w₂) 0) =
      (∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, u (w₁, w₂) 1) -
        (∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, u (w₁, w₂) 0) := by
    have hinner : (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, u (w₁, w₂) 1 - u (w₁, w₂) 0) =
        fun w₁ : ℝ ↦ (∫ w₂ : ℝ, u (w₁, w₂) 1) - ∫ w₂ : ℝ, u (w₁, w₂) 0 := by
      ext w₁
      exact integral_sub ((hu 1).2.2.1 w₁) ((hu 0).2.2.1 w₁)
    rw [hinner]
    exact integral_sub ((hu 1).2.2.2 x.1) ((hu 0).2.2.2 x.1)
  rw [hsub]
  fin_cases a <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, vlasovQuadLM_apply, Fin.forall_fin_two]
      at heval
    simp only [vlasovF₂, Fin.isValue, neg_smul, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Fin.sum_univ_two, ↓reduceIte, one_ne_zero, zero_ne_one, LinearMap.neg_apply,
      LinearMap.smul_apply, Pi.neg_apply, Pi.smul_apply, vlasovQuadLM_apply, smul_eq_mul,
      LinearMap.zero_apply, Pi.zero_apply, add_zero, zero_add]
    rw [heval.1, heval.2]
    ring

/-- The Carleman operators `vlasovF₀`, `vlasovF₁`, `vlasovF₂` recover the exact right-hand side of
the 1D two-species Vlasov equation. -/
theorem vlasov_pde_rhs_eq (c : Fin 2 → ℝ) (u : (ℝ × ℝ) → Fin 2 → ℝ)
    (hu : ∀ a, (fun x ↦ u x a) ∈ vlasovV₁) (x : ℝ × ℝ) (a : Fin 2) :
    vlasovF₀ x a +
      ∑ b : Fin 2, vlasovF₁ a b ⟨fun y ↦ u y b, hu b⟩ x +
      ∑ b : Fin 2, ∑ d : Fin 2,
        vlasovF₂ c a (b, d)
          ⟨fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ u p.1 b * u p.2 d,
            vlasovV₂_mul_mem (hu b) (hu d)⟩ x =
      -x.2 * deriv (fun x₁ ↦ u (x₁, x.2) a) x.1 +
        c a * deriv (fun y ↦ u (x.1, y) a) x.2 *
          ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, (u (w₁, w₂) 1 - u (w₁, w₂) 0) := by
  have hdiag : (∑ b : Fin 2, vlasovF₁ a b ⟨fun y ↦ u y b, hu b⟩ x) =
      -x.2 * deriv (fun x₁ ↦ u (x₁, x.2) a) x.1 := by
    rw [Finset.sum_eq_single a]
    · exact vlasovF₁_apply_self a ⟨fun y ↦ u y a, hu a⟩ x
    · intro b _ hba
      simp [vlasovF₁_apply_of_ne (Ne.symm hba)]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [vlasovF₀_apply, zero_add, hdiag, vlasovF₂_mul_sum c u hu a x]

/-! ### Infinite System, Truncation Residual, and Non-Vacuity for Vlasov -/

/-- Infinite tridiagonal PDE Carleman system for any two-species Vlasov solution `u` with
phase-space slices in `vlasovV₁`. -/
theorem vlasov_carleman_infinite_system (c : Fin 2 → ℝ) (u : (ℝ × ℝ) → ℝ → Fin 2 → ℝ)
    (ut : (ℝ × ℝ) → Fin 2 → ℝ) (t : ℝ)
    (hu_mem : ∀ a, (fun x ↦ u x t a) ∈ vlasovV₁)
    (hu_deriv : ∀ x a, HasDerivAt (fun s ↦ u x s a) (ut x a) t)
    (hpde : ∀ x a, ut x a =
      -x.2 * deriv (fun x₁ ↦ u (x₁, x.2) t a) x.1 +
        c a * deriv (fun y ↦ u (x.1, y) t a) x.2 *
          ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, (u (w₁, w₂) t 1 - u (w₁, w₂) t 0))
    (r : ℕ) (χ : Fin (r + 1) → ℝ × ℝ) (α : Fin (r + 1) → Fin 2) :
    HasDerivAt (fun s ↦ contKroneckerPowerT 2 u (r + 1) χ s α)
      (pdeSubOp vlasovF₀ r (contKroneckerPower 2 (fun x ↦ u x t) r) χ α +
        pdeDiagOp vlasovF₁ r (contKroneckerPower 2 (fun x ↦ u x t) (r + 1)) χ α +
        pdeSuperOp (vlasovF₂ c) r (contKroneckerPower 2 (fun x ↦ u x t) (r + 2)) χ α) t := by
  refine pde_carleman_infinite_system (fun _ hf _ hg ↦ vlasovV₂_mul_mem hf hg)
    vlasovF₀ vlasovF₁ (vlasovF₂ c) u ut t hu_mem hu_deriv (fun x a ↦ ?_) r χ α
  rw [hpde x a]
  exact (vlasov_pde_rhs_eq c (fun y ↦ u y t) hu_mem x a).symm

/-- Truncation residual theorem for the `(N + 1)`-level Vlasov Carleman system. -/
theorem vlasov_carleman_truncation_residual (c : Fin 2 → ℝ) (u : (ℝ × ℝ) → ℝ → Fin 2 → ℝ)
    (ut : (ℝ × ℝ) → Fin 2 → ℝ) (t : ℝ)
    (hu_mem : ∀ a, (fun x ↦ u x t a) ∈ vlasovV₁)
    (hu_deriv : ∀ x a, HasDerivAt (fun s ↦ u x s a) (ut x a) t)
    (hpde : ∀ x a, ut x a =
      -x.2 * deriv (fun x₁ ↦ u (x₁, x.2) t a) x.1 +
        c a * deriv (fun y ↦ u (x.1, y) t a) x.2 *
          ∫ w₁ in Set.Iic x.1, ∫ w₂ : ℝ, (u (w₁, w₂) t 1 - u (w₁, w₂) t 0))
    (N : ℕ) (m : Fin (N + 1))
    (χ : Fin (m.1 + 1) → ℝ × ℝ) (α : Fin (m.1 + 1) → Fin 2) :
    HasDerivAt (fun s ↦ pdeCarlemanInit (fun x ↦ u x s) (N + 1) m χ α)
      ((pdeCarlemanOp vlasovF₀ vlasovF₁ (vlasovF₂ c) (N + 1)
          (pdeCarlemanInit (fun x ↦ u x t) (N + 1)) +
        pdeCarlemanForce vlasovF₀ (N + 1) +
        pdeCarlemanLastBlock N
          (pdeSuperOp (vlasovF₂ c) N
            (contKroneckerPower 2 (fun x ↦ u x t) (N + 2)))) m χ α) t := by
  refine pde_carleman_truncation_residual (fun _ hf _ hg ↦ vlasovV₂_mul_mem hf hg)
    vlasovF₀ vlasovF₁ (vlasovF₂ c) u ut t hu_mem hu_deriv (fun x a ↦ ?_) N m χ α
  rw [hpde x a]
  exact (vlasov_pde_rhs_eq c (fun y ↦ u y t) hu_mem x a).symm

/-- Gaussian phase-space density $g(x^{(1)}, x^{(2)}) = \exp(-(x^{(1)})^2 - (x^{(2)})^2)$. -/
noncomputable def vlasovGaussian (x : ℝ × ℝ) : ℝ := Real.exp (-(x.1 ^ 2 + x.2 ^ 2))

theorem vlasovGaussian_pos (x : ℝ × ℝ) : 0 < vlasovGaussian x :=
  Real.exp_pos _

/-- Non-vacuity check: the strictly positive phase-space Gaussian `vlasovGaussian` lies in
`vlasovV₁`, so `vlasovV₁` and `vlasovV₂` are inhabited by non-degenerate physical distributions.
-/
theorem vlasovGaussian_mem_vlasovV₁ : vlasovGaussian ∈ vlasovV₁ := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun w₁ ↦ ?_, fun x₁ ↦ ?_⟩
  · have harg : DifferentiableAt ℝ (fun t : ℝ ↦ -(t ^ 2 + x.2 ^ 2)) x.1 :=
      (((differentiableAt_id.pow 2).add_const _).neg)
    exact Real.differentiable_exp.differentiableAt.comp x.1 harg
  · have harg : DifferentiableAt ℝ (fun t : ℝ ↦ -(x.1 ^ 2 + t ^ 2)) x.2 :=
      (((differentiableAt_id.pow 2).const_add _).neg)
    exact Real.differentiable_exp.differentiableAt.comp x.2 harg
  · have hfact : (fun w₂ : ℝ ↦ vlasovGaussian (w₁, w₂)) =
        fun w₂ : ℝ ↦ Real.exp (-(w₁ ^ 2)) * Real.exp (-1 * w₂ ^ 2) := by
      ext w₂
      rw [vlasovGaussian, neg_add, Real.exp_add]
      ring
    rw [hfact]
    exact (integrable_exp_neg_mul_sq one_pos).const_mul _
  · have hfact : (fun w₁ : ℝ ↦ ∫ w₂ : ℝ, vlasovGaussian (w₁, w₂)) =
        fun w₁ : ℝ ↦ Real.exp (-1 * w₁ ^ 2) * ∫ w₂ : ℝ, Real.exp (-1 * w₂ ^ 2) := by
      ext w₁
      have hinner : (fun w₂ : ℝ ↦ vlasovGaussian (w₁, w₂)) =
          fun w₂ : ℝ ↦ Real.exp (-1 * w₁ ^ 2) * Real.exp (-1 * w₂ ^ 2) := by
        ext w₂
        rw [vlasovGaussian, neg_add, Real.exp_add]
        ring
      rw [hinner, integral_const_mul]
    rw [hfact]
    exact ((integrable_exp_neg_mul_sq one_pos).mul_const _).integrableOn

end Papers.arxiv_2412_00014
