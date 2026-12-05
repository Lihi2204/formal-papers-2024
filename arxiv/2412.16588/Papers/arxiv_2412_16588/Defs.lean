module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonghyeon Lee, Boumediene Hamzi, Boya Hou,
   Houman Owhadi, Gabriele Santin, Umesh Vaidya, "Kernel Methods for the Approximation of the
   Eigenfunctions of the Koopman Operator", arXiv:2412.16588, https://arxiv.org/abs/2412.16588,
   DOI: https://doi.org/10.1016/j.physd.2025.134662. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Charpoly.Basic

import PaperLib.Dynamics.TransientCenter.Basic

/-!
# Core Definitions for Kernel Approximation of Koopman Eigenfunctions

Defines complex Koopman eigenfunctions, open eigenfunctions, linear-nonlinear vector-field
decomposition, hyperbolic equilibria, left eigenvectors, the nonlinear-part PDE operator, and
the three-axiom reproducing kernel Hilbert space (RKHS) predicate formalized from
`main_122024.tex` (`arXiv:2412.16588`). Flow compatibility
(`Dynamics.IsFlowOf`), the Koopman composition operator (`Dynamics.Semigroup.koopmanOp`), the
generator Lie derivative (`Dynamics.koopmanLieDeriv`), real flow Koopman eigenfunctions
(`Dynamics.Flow.IsKoopmanEigenfunction`), and simple eigenvalues (`Module.End.IsSimpleEigenvalue`)
are reused directly from `PaperLib`.

## Main declarations

* `Papers.arxiv_2412_16588.IsKoopmanEigenfunction`,
  `Papers.arxiv_2412_16588.IsOpenKoopmanEigenfunction`,
  `Papers.arxiv_2412_16588.IsOpenKoopmanEigenfunctionReal`: complex and open Koopman
  eigenfunctions.
* `Papers.arxiv_2412_16588.linearPart`, `Papers.arxiv_2412_16588.nonlinearPart`,
  `Papers.arxiv_2412_16588.IsHyperbolicEquilibrium`,
  `Papers.arxiv_2412_16588.IsLeftEigenvector`,
  `Papers.arxiv_2412_16588.koopmanDiffOp`: linearization, left eigenvectors, hyperbolicity,
  and the nonlinear-part PDE operator (`\eqref{sys_decompose}`).
* `Papers.arxiv_2412_16588.IsPaperRKHS`: three-axiom RKHS predicate
  (`main_122024.tex:435-448`).

## Source correspondence

* `main_122024.tex` (`arXiv:2412.16588`):
  * Definition, `L230-238`
  * Definition (Open Eigenfunction), `L263-270`
  * §2.2 vector-field decomposition, `L321-339` (`\eqref{sys_decompose,linear_nonlinear_eig}`)
  * §3.1 RKHS Definition, `L435-448`
  * §4 Theorem 5 setup, `L589-600`

## Formalization Notes

None for these base definitions; see `README.md#formalization-notes` for Theorem 5 and §5.4
numerical discrepancies.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16588

open InnerProductSpace TopologicalSpace
open scoped RealInnerProductSpace

section EigenfunctionDefs

variable {E : Type*}

/-- Complex Koopman eigenfunction property `[U_t ψ](x) = e^{λ t} ψ(x)` (`\eqref{eig_koopman}`).
-/
def IsKoopmanEigenfunction (s : ℝ → E → E) (ψ : E → ℂ) (lam : ℂ) : Prop :=
  ∀ (t : ℝ) (x : E), ψ (s t x) = Complex.exp (lam * (t : ℂ)) * ψ x

/-- Unfolding lemma for `IsKoopmanEigenfunction`. -/
theorem isKoopmanEigenfunction_def (s : ℝ → E → E) (ψ : E → ℂ) (lam : ℂ) :
    IsKoopmanEigenfunction s ψ lam =
      ∀ (t : ℝ) (x : E), ψ (s t x) = Complex.exp (lam * (t : ℂ)) * ψ x := by
  rfl

/-- Characterization of `IsKoopmanEigenfunction`. -/
@[simp, grind =]
theorem isKoopmanEigenfunction_iff (s : ℝ → E → E) (ψ : E → ℂ) (lam : ℂ) :
    IsKoopmanEigenfunction s ψ lam ↔
      ∀ (t : ℝ) (x : E), ψ (s t x) = Complex.exp (lam * (t : ℂ)) * ψ x := by
  rfl

/-- Open Koopman eigenfunction on `B : Set E`: at every `x ∈ B`, there is an open time interval
`(a, b)` containing `0` along which the trajectory stays in `B` and satisfies
`ψ(s_τ(x)) = e^{λ τ} ψ(x)` (`Definition \ref{definition_openeigenfunction}`). -/
def IsOpenKoopmanEigenfunction (s : ℝ → E → E) (B : Set E) (ψ : E → ℂ) (lam : ℂ) : Prop :=
  ∀ x ∈ B, ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (∀ τ ∈ Set.Ioo a b, s τ x ∈ B) ∧
    (∀ τ ∈ Set.Ioo a b, ψ (s τ x) = Complex.exp (lam * (τ : ℂ)) * ψ x)

/-- Unfolding lemma for `IsOpenKoopmanEigenfunction`. -/
theorem isOpenKoopmanEigenfunction_def (s : ℝ → E → E) (B : Set E) (ψ : E → ℂ) (lam : ℂ) :
    IsOpenKoopmanEigenfunction s B ψ lam =
      ∀ x ∈ B, ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (∀ τ ∈ Set.Ioo a b, s τ x ∈ B) ∧
        (∀ τ ∈ Set.Ioo a b, ψ (s τ x) = Complex.exp (lam * (τ : ℂ)) * ψ x) := by
  rfl

/-- Characterization of `IsOpenKoopmanEigenfunction`. -/
@[simp, grind =]
theorem isOpenKoopmanEigenfunction_iff (s : ℝ → E → E) (B : Set E) (ψ : E → ℂ) (lam : ℂ) :
    IsOpenKoopmanEigenfunction s B ψ lam ↔
      ∀ x ∈ B, ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (∀ τ ∈ Set.Ioo a b, s τ x ∈ B) ∧
        (∀ τ ∈ Set.Ioo a b, ψ (s τ x) = Complex.exp (lam * (τ : ℂ)) * ψ x) := by
  rfl

/-- Real open Koopman eigenfunction on `B : Set E`. -/
def IsOpenKoopmanEigenfunctionReal (s : ℝ → E → E) (B : Set E) (ψ : E → ℝ) (lam : ℝ) : Prop :=
  ∀ x ∈ B, ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (∀ τ ∈ Set.Ioo a b, s τ x ∈ B) ∧
    (∀ τ ∈ Set.Ioo a b, ψ (s τ x) = Real.exp (lam * τ) * ψ x)

/-- Unfolding lemma for `IsOpenKoopmanEigenfunctionReal`. -/
theorem isOpenKoopmanEigenfunctionReal_def
    (s : ℝ → E → E) (B : Set E) (ψ : E → ℝ) (lam : ℝ) :
    IsOpenKoopmanEigenfunctionReal s B ψ lam =
      ∀ x ∈ B, ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (∀ τ ∈ Set.Ioo a b, s τ x ∈ B) ∧
        (∀ τ ∈ Set.Ioo a b, ψ (s τ x) = Real.exp (lam * τ) * ψ x) := by
  rfl

/-- Characterization of `IsOpenKoopmanEigenfunctionReal`. -/
@[simp, grind =]
theorem isOpenKoopmanEigenfunctionReal_iff
    (s : ℝ → E → E) (B : Set E) (ψ : E → ℝ) (lam : ℝ) :
    IsOpenKoopmanEigenfunctionReal s B ψ lam ↔
      ∀ x ∈ B, ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (∀ τ ∈ Set.Ioo a b, s τ x ∈ B) ∧
        (∀ τ ∈ Set.Ioo a b, ψ (s τ x) = Real.exp (lam * τ) * ψ x) := by
  rfl

end EigenfunctionDefs

section LinearNonlinearDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linearization `E = Df(x_e)` of a vector field `f` at `x_e` (`\eqref{sys_decompose}`). -/
def linearPart (f : E → E) (xₑ : E) : E →L[ℝ] E :=
  fderiv ℝ f xₑ

/-- Unfolding lemma for `linearPart`. -/
theorem linearPart_def (f : E → E) (xₑ : E) : linearPart f xₑ = fderiv ℝ f xₑ := by
  rfl

/-- Evaluation of `linearPart`. -/
@[simp, grind =]
theorem linearPart_apply (f : E → E) (xₑ v : E) : linearPart f xₑ v = fderiv ℝ f xₑ v := by
  rfl

/-- Purely nonlinear remainder `G(x) = f(x) - Df(x_e)(x - x_e)` (`\eqref{sys_decompose}`,
`\eqref{theorem_stability_validity}`). Reduces to `f(x) - E x` when `x_e = 0`. -/
def nonlinearPart (f : E → E) (xₑ x : E) : E :=
  f x - fderiv ℝ f xₑ (x - xₑ)

/-- Unfolding lemma for `nonlinearPart`. -/
theorem nonlinearPart_def (f : E → E) (xₑ : E) :
    nonlinearPart f xₑ = fun x ↦ f x - fderiv ℝ f xₑ (x - xₑ) := by
  rfl

/-- Pointwise evaluation of `nonlinearPart`. -/
@[simp, grind =]
theorem nonlinearPart_apply (f : E → E) (xₑ x : E) :
    nonlinearPart f xₑ x = f x - fderiv ℝ f xₑ (x - xₑ) := by
  rfl

/-- Decomposition `f x = linearPart f xₑ (x - xₑ) + nonlinearPart f xₑ x`. -/
theorem eq_linearPart_add_nonlinearPart (f : E → E) (xₑ x : E) :
    f x = linearPart f xₑ (x - xₑ) + nonlinearPart f xₑ x := by
  simp only [linearPart_apply, nonlinearPart_apply, add_sub_cancel]

/-- At `xₑ = 0`, `nonlinearPart f 0 x = f x - linearPart f 0 x`. -/
theorem nonlinearPart_zero_center (f : E → E) (x : E) :
    nonlinearPart f 0 x = f x - linearPart f 0 x := by
  simp only [nonlinearPart_apply, sub_zero, linearPart_apply]

/-- `xₑ` is a hyperbolic equilibrium of `x' = f(x)`: `f(xₑ) = 0`, `f` is differentiable at `xₑ`,
and the linearization `Df(xₑ)` has no eigenvalues on the imaginary axis. -/
def IsHyperbolicEquilibrium [Module.Finite ℝ E] (f : E → E) (xₑ : E) : Prop :=
  f xₑ = 0 ∧ DifferentiableAt ℝ f xₑ ∧
    ∀ z : ℂ, Polynomial.aeval z ((fderiv ℝ f xₑ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 →
      z.re ≠ 0

/-- Unfolding lemma for `IsHyperbolicEquilibrium`. -/
theorem isHyperbolicEquilibrium_def [Module.Finite ℝ E] (f : E → E) (xₑ : E) :
    IsHyperbolicEquilibrium f xₑ =
      (f xₑ = 0 ∧ DifferentiableAt ℝ f xₑ ∧
        ∀ z : ℂ, Polynomial.aeval z ((fderiv ℝ f xₑ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 →
          z.re ≠ 0) := by
  rfl

/-- Characterization of `IsHyperbolicEquilibrium`. -/
@[simp, grind =]
theorem isHyperbolicEquilibrium_iff [Module.Finite ℝ E] (f : E → E) (xₑ : E) :
    IsHyperbolicEquilibrium f xₑ ↔
      f xₑ = 0 ∧ DifferentiableAt ℝ f xₑ ∧
        ∀ z : ℂ, Polynomial.aeval z ((fderiv ℝ f xₑ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 →
          z.re ≠ 0 := by
  rfl

/-- The first-order linear differential operator `(D h)(x) = ∇h(x) · f(x) - λ h(x)`
(`\eqref{linear_nonlinear_eig2}`). -/
def koopmanDiffOp (f : E → E) (lam : ℝ) (h : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ h x (f x) - lam * h x

/-- Unfolding lemma for `koopmanDiffOp`. -/
theorem koopmanDiffOp_def (f : E → E) (lam : ℝ) (h : E → ℝ) :
    koopmanDiffOp f lam h = fun x ↦ fderiv ℝ h x (f x) - lam * h x := by
  rfl

/-- Pointwise evaluation of `koopmanDiffOp`. -/
@[simp, grind =]
theorem koopmanDiffOp_apply (f : E → E) (lam : ℝ) (h : E → ℝ) (x : E) :
    koopmanDiffOp f lam h x = fderiv ℝ h x (f x) - lam * h x := by
  rfl

/-- Linearity of `koopmanDiffOp` under addition of differentiable functions. -/
theorem koopmanDiffOp_add (f : E → E) (lam : ℝ) {h₁ h₂ : E → ℝ} {x : E}
    (hh₁ : DifferentiableAt ℝ h₁ x) (hh₂ : DifferentiableAt ℝ h₂ x) :
    koopmanDiffOp f lam (h₁ + h₂) x =
      koopmanDiffOp f lam h₁ x + koopmanDiffOp f lam h₂ x := by
  simp only [koopmanDiffOp_apply, Pi.add_apply, fderiv_add hh₁ hh₂, add_apply]
  ring

/-- Homogeneity of `koopmanDiffOp` under scalar multiplication. -/
theorem koopmanDiffOp_smul (f : E → E) (lam c : ℝ) {h : E → ℝ} {x : E}
    (hh : DifferentiableAt ℝ h x) :
    koopmanDiffOp f lam (c • h) x = c * koopmanDiffOp f lam h x := by
  simp only [koopmanDiffOp_apply, Pi.smul_apply, smul_eq_mul, fderiv_const_smul hh, smul_apply]
  ring

end LinearNonlinearDefs

section LeftEigenvectorDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `w` is a left eigenvector of `A : H →L[ℝ] H` with eigenvalue `lam`, meaning `w ≠ 0` and
`⟪w, A v⟫_ℝ = lam * ⟪w, v⟫_ℝ` for all `v : H` (`wᵀ A = lam wᵀ`). -/
def IsLeftEigenvector (A : H →L[ℝ] H) (w : H) (lam : ℝ) : Prop :=
  w ≠ 0 ∧ ∀ v : H, ⟪w, A v⟫_ℝ = lam * ⟪w, v⟫_ℝ

/-- Unfolding lemma for `IsLeftEigenvector`. -/
theorem isLeftEigenvector_def (A : H →L[ℝ] H) (w : H) (lam : ℝ) :
    IsLeftEigenvector A w lam = (w ≠ 0 ∧ ∀ v : H, ⟪w, A v⟫_ℝ = lam * ⟪w, v⟫_ℝ) := by
  rfl

/-- Characterization of `IsLeftEigenvector`. -/
@[simp, grind =]
theorem isLeftEigenvector_iff (A : H →L[ℝ] H) (w : H) (lam : ℝ) :
    IsLeftEigenvector A w lam ↔ w ≠ 0 ∧ ∀ v : H, ⟪w, A v⟫_ℝ = lam * ⟪w, v⟫_ℝ := by
  rfl

/-- In a complete inner product space, `IsLeftEigenvector A w lam` is equivalent to `w ≠ 0` and
`A.adjoint w = lam • w`. -/
theorem isLeftEigenvector_iff_adjoint [CompleteSpace H] (A : H →L[ℝ] H) (w : H) (lam : ℝ) :
    IsLeftEigenvector A w lam ↔ w ≠ 0 ∧ A.adjoint w = lam • w := by
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, ext_inner_right ℝ fun v ↦ ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_left, h v, inner_smul_left, RCLike.conj_to_real]
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun v ↦ ?_⟩
    rw [← ContinuousLinearMap.adjoint_inner_left, h, inner_smul_left, RCLike.conj_to_real]

/-- For a differentiable function `h` on a complete inner product space, `koopmanDiffOp` in
inner-product gradient form (`\eqref{linear_nonlinear_eig2}`). -/
theorem koopmanDiffOp_eq_inner_gradient [CompleteSpace H]
    (f : H → H) (lam : ℝ) (h : H → ℝ) (x : H) :
    koopmanDiffOp f lam h x = ⟪gradient h x, f x⟫_ℝ - lam * h x := by
  rw [koopmanDiffOp_apply]
  exact congrArg (· - lam * h x) (Dynamics.orbitalDeriv_eq_inner_gradient f h x)

end LeftEigenvectorDefs

section PaperRKHSDef

/-- Three-axiom reproducing kernel Hilbert space predicate from Section 3.1 of the paper
(`main_122024.tex:435-448`), relating a Hilbert space `H` linearly embedded in `X → ℝ` and a
kernel `k : X → X → ℝ`:
1. `k_x := k(x, ·) ∈ H` for all `x ∈ X`,
2. the span of `{k_x | x ∈ X}` is dense in `H`,
3. reproducing property `f(x) = ⟪f, k_x⟫` for all `f ∈ H` and `x ∈ X`. -/
def IsPaperRKHS (X H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (coeFn : H →ₗ[ℝ] (X → ℝ)) (k : X → X → ℝ) : Prop :=
  Function.Injective coeFn ∧
    (∃ kFun : X → H, (∀ x y, coeFn (kFun x) y = k x y) ∧
      Submodule.topologicalClosure (Submodule.span ℝ (Set.range kFun)) = ⊤ ∧
      (∀ (f : H) (x : X), coeFn f x = ⟪f, kFun x⟫_ℝ))

/-- Unfolding lemma for `IsPaperRKHS`. -/
theorem isPaperRKHS_def (X H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (coeFn : H →ₗ[ℝ] (X → ℝ)) (k : X → X → ℝ) :
    IsPaperRKHS X H coeFn k =
      (Function.Injective coeFn ∧
        ∃ kFun : X → H, (∀ x y, coeFn (kFun x) y = k x y) ∧
          Submodule.topologicalClosure (Submodule.span ℝ (Set.range kFun)) = ⊤ ∧
          (∀ (f : H) (x : X), coeFn f x = ⟪f, kFun x⟫_ℝ)) := by
  rfl

/-- Characterization of `IsPaperRKHS`. -/
@[simp, grind =]
theorem isPaperRKHS_iff (X H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (coeFn : H →ₗ[ℝ] (X → ℝ)) (k : X → X → ℝ) :
    IsPaperRKHS X H coeFn k ↔
      Function.Injective coeFn ∧
        ∃ kFun : X → H, (∀ x y, coeFn (kFun x) y = k x y) ∧
          Submodule.topologicalClosure (Submodule.span ℝ (Set.range kFun)) = ⊤ ∧
          (∀ (f : H) (x : X), coeFn f x = ⟪f, kFun x⟫_ℝ) := by
  rfl

end PaperRKHSDef

end Papers.arxiv_2412_16588
