module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maxim Olshanii and Danshyl Boodhoo, "Can one hear the full nonlinearity of a PDE from its small
excitations?", arXiv:2407.05215v2 (SciPost Phys. Core 8, 055 (2025),
DOI: 10.21468/SciPostPhysCore.8.3.055), https://arxiv.org/abs/2407.05215v2. Original paper
copyright (c) 2024–2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inverse Linearization Protocol for Blank-Gordon PDEs

This module formalizes the inverse linearization protocol for nonlinear wave PDEs of the
blank-Gordon type `u_{xx} - u_{tt} = F(u)`, connecting a stationary Schrödinger eigenproblem
`-δu_{xx} + V(x) δu = E δu` with a strictly positive ground state `ψ` of energy `E₀` to a
stationary kink profile `ū` and reconstructed nonlinearity `F` satisfying `F'(ū(x)) = V(x) - E₀`.

It also formalizes the first-order linearization derivation, the translational Goldstone mode,
the dynamical instability criterion for eigenstates below the Goldstone energy, and the affine
invariance analysis together with explicit counterexamples to the source's printed affine
formulas.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_05215.InverseLinearization`:

- `IsSchrodingerEigenstate`: stationary 1D Schrödinger eigenstate predicate.
- `IsStationaryBlankGordon`: stationary blank-Gordon ODE `u''(x) = F(u(x))`.
- `IsBlankGordonSol`: time-dependent blank-Gordon PDE `u_{xx} - u_{tt} = F(u)`.
- `IsLinearizedEigenmode`: linearized eigenmode equation around a kink.
- `blankGordonResidual`, `hasDerivAt_blankGordonResidual_zero`,
  `linearization_first_order_iff`: first-order linearization derivation.
- `isLinearizedEigenmode_deriv_of_stationary`: zero-frequency Goldstone mode
  from spatial translation invariance.
- `exists_exponentially_growing_mode_of_lt`: exponentially growing linearized
  mode whenever an eigenstate lies below the Goldstone energy.
- `fAux`, `reconstructedNonlinearityOf`, `invFun_apply_of_hasDerivAt`,
  `continuousAt_invFun_of_hasDerivAt`, `hasDerivAt_invFun_of_hasDerivAt`,
  `isStationaryBlankGordon_of_hasDerivAt`, `hasDerivAt_reconstructedNonlinearityOf`,
  `deriv_reconstructedNonlinearityOf`: general antiderivative inverse
  linearization theorem without requiring global integrability.
- `kinkProfile`, `kinkInv`, `reconstructedNonlinearity`,
  `hasDerivAt_kinkProfile`, `range_kinkProfile_of_pos`,
  `range_kinkProfile_of_neg`, `isOpen_range_kinkProfile`,
  `kinkInv_kinkProfile`, `kinkProfile_kinkInv`,
  `continuousAt_kinkInv`, `hasDerivAt_kinkInv`,
  `isStationaryBlankGordon_kinkProfile`, `hasDerivAt_reconstructedNonlinearity`,
  `isLinearizedEigenmode_reconstructedNonlinearity_iff`: integral kink profile
  and main inverse linearization protocol theorems.
- `isStationaryBlankGordon_affine_iff`, `isStationaryBlankGordon_affine_add_iff`,
  `isStationaryBlankGordon_tanh`, `affine_inverse_formula_counterexample`,
  `affine_nonlinearity_formula_counterexample`: amended affine invariance
  theorems and concrete counterexamples on the stationary `ϕ⁴` kink `tanh`.

## Source correspondence

Formalizes `arXiv:2407.05215v2` (`main_V02.tex`):
- Section `\label{sec:statement}`, equations `\label{linear_1}`, `\label{linear_3}`, `\label{npde}`,
  `\label{ubar_through_x}`, `\label{F_through_chi}`, `\label{f_through_x}`, `\label{npde0}`,
  `\label{u_expansion}`, `\label{linear_2}`.
- Section `\label{sec:proof}`, equations `\label{main_formal}`, `\label{main_formal_proof}`, and
  the translational Goldstone-mode discussion.
- Section `\label{sec:examples}`, equation `\label{Invert A,B}` and the surrounding affine
  transformation analysis (see `README.md`, `## Formalization Notes`, Note 2 for the amended
  inverse and transformed nonlinearity formulas and counterexamples).
- Section 5 dynamical instability remark for eigenstates below the Goldstone energy.
-/

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2407_05215.InverseLinearization

/-! ### Core PDE and Linearized Schrödinger Predicates -/

@[expose] public section

/-- A real function `ψ` is a stationary 1D Schrödinger eigenstate for potential `V` and energy `E`
if `-ψ''(x) + V(x) ψ(x) = E ψ(x)` holds for every `x : ℝ`. -/
def IsSchrodingerEigenstate (V : ℝ → ℝ) (E : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∀ x, -deriv (deriv ψ) x + V x * ψ x = E * ψ x

/-- A real function `u` is a stationary blank-Gordon solution for nonlinearity `F` if
`u''(x) = F(u(x))` holds for every `x : ℝ`. -/
def IsStationaryBlankGordon (F : ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ x, deriv (deriv u) x = F (u x)

/-- A space-time function `u : ℝ → ℝ → ℝ` solves the blank-Gordon PDE for nonlinearity `F` if
`∂_x^2 u(x, t) - ∂_t^2 u(x, t) = F(u(x, t))` holds for all `x, t : ℝ`. -/
def IsBlankGordonSol (F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, deriv (deriv (fun s ↦ u s t)) x - deriv (deriv (fun s ↦ u x s)) t = F (u x t)

/-- A real function `δu` is a linearized eigenmode with squared frequency `ωsq` around a stationary
profile `u` for nonlinearity `F` if `-δu''(x) + F'(u(x)) δu(x) = ωsq · δu(x)` for every `x : ℝ`. -/
def IsLinearizedEigenmode (F : ℝ → ℝ) (u : ℝ → ℝ) (ωsq : ℝ) (δu : ℝ → ℝ) : Prop :=
  ∀ x, -deriv (deriv δu) x + deriv F (u x) * δu x = ωsq * δu x

/-- The blank-Gordon PDE residual evaluated at the one-parameter perturbation
`u_ε(x, t) = ubar(x) + ε · δu(x) · g(t)`. -/
noncomputable def blankGordonResidual (F ubar δu g : ℝ → ℝ) (x t ε : ℝ) : ℝ :=
  deriv (deriv (fun s ↦ ubar s + ε * (δu s * g t))) x -
    deriv (deriv (fun s ↦ ubar x + ε * (δu x * g s))) t -
    F (ubar x + ε * (δu x * g t))

/-- The auxiliary function `f(x) = A · ψ'(x)` in the inverse linearization protocol. -/
noncomputable def fAux (A : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  A * deriv ψ x

/-- The reconstructed nonlinearity `F(u) = fAux A ψ (invFun ubar u)` associated with a ground-state
profile `ψ`, scale factor `A`, and antiderivative profile `ubar`. -/
noncomputable def reconstructedNonlinearityOf (A : ℝ) (ψ ubar : ℝ → ℝ) (u : ℝ) : ℝ :=
  fAux A ψ (Function.invFun ubar u)

/-- The integral kink profile `ū(x) = A (B + ∫_{(-∞, x]} ψ(t) dt)` built from a ground-state
eigenfunction `ψ` and real parameters `A`, `B`. -/
noncomputable def kinkProfile (A B : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  A * (B + ∫ t in Iic x, ψ t)

/-- The inverse map `χ` of the integral kink profile `kinkProfile A B ψ`. -/
noncomputable def kinkInv (A B : ℝ) (ψ : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFun (kinkProfile A B ψ)

/-- The reconstructed blank-Gordon nonlinearity `F(u) = fAux A ψ (kinkInv A B ψ u)` associated with
the integral kink profile `kinkProfile A B ψ`. -/
noncomputable def reconstructedNonlinearity (A B : ℝ) (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  fAux A ψ (kinkInv A B ψ u)

end

public section

theorem isSchrodingerEigenstate_def (V : ℝ → ℝ) (E : ℝ) (ψ : ℝ → ℝ) :
    IsSchrodingerEigenstate V E ψ ↔ ∀ x, -deriv (deriv ψ) x + V x * ψ x = E * ψ x :=
  Iff.rfl

theorem isStationaryBlankGordon_def (F : ℝ → ℝ) (u : ℝ → ℝ) :
    IsStationaryBlankGordon F u ↔ ∀ x, deriv (deriv u) x = F (u x) :=
  Iff.rfl

theorem isBlankGordonSol_def (F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsBlankGordonSol F u ↔
      ∀ x t, deriv (deriv (fun s ↦ u s t)) x - deriv (deriv (fun s ↦ u x s)) t = F (u x t) :=
  Iff.rfl

theorem isLinearizedEigenmode_def (F : ℝ → ℝ) (u : ℝ → ℝ) (ωsq : ℝ) (δu : ℝ → ℝ) :
    IsLinearizedEigenmode F u ωsq δu ↔
      ∀ x, -deriv (deriv δu) x + deriv F (u x) * δu x = ωsq * δu x :=
  Iff.rfl

theorem blankGordonResidual_def (F ubar δu g : ℝ → ℝ) (x t ε : ℝ) :
    blankGordonResidual F ubar δu g x t ε =
      deriv (deriv (fun s ↦ ubar s + ε * (δu s * g t))) x -
        deriv (deriv (fun s ↦ ubar x + ε * (δu x * g s))) t -
        F (ubar x + ε * (δu x * g t)) :=
  rfl

theorem fAux_def (A : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    fAux A ψ x = A * deriv ψ x :=
  rfl

theorem reconstructedNonlinearityOf_def (A : ℝ) (ψ ubar : ℝ → ℝ) (u : ℝ) :
    reconstructedNonlinearityOf A ψ ubar u = fAux A ψ (Function.invFun ubar u) :=
  rfl

theorem kinkProfile_def (A B : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    kinkProfile A B ψ x = A * (B + ∫ t in Iic x, ψ t) :=
  rfl

theorem kinkInv_def (A B : ℝ) (ψ : ℝ → ℝ) :
    kinkInv A B ψ = Function.invFun (kinkProfile A B ψ) :=
  rfl

theorem reconstructedNonlinearity_def (A B : ℝ) (ψ : ℝ → ℝ) (u : ℝ) :
    reconstructedNonlinearity A B ψ u = fAux A ψ (kinkInv A B ψ u) :=
  rfl

@[simp]
theorem reconstructedNonlinearity_eq_of (A B : ℝ) (ψ : ℝ → ℝ) :
    reconstructedNonlinearity A B ψ = reconstructedNonlinearityOf A ψ (kinkProfile A B ψ) :=
  rfl

/-- Shifting the Schrödinger potential and energy by a reference energy `E₀` yields an equivalent
eigenstate equation with effective potential `V(x) - E₀` and eigenvalue `E - E₀`. -/
theorem isSchrodingerEigenstate_iff_shifted (V : ℝ → ℝ) (E E₀ : ℝ) (ψ : ℝ → ℝ) :
    IsSchrodingerEigenstate V E ψ ↔
      ∀ x, -deriv (deriv ψ) x + (V x - E₀) * ψ x = (E - E₀) * ψ x := by
  constructor <;> intro h x <;> have hx := h x <;> linarith

/-- An eigenstate `ψ` of energy `E₀` solves the shifted zero-eigenvalue equation
`-ψ''(x) + (V(x) - E₀) ψ(x) = 0`. -/
theorem isSchrodingerEigenstate_self_iff (V : ℝ → ℝ) (E₀ : ℝ) (ψ : ℝ → ℝ) :
    IsSchrodingerEigenstate V E₀ ψ ↔ ∀ x, -deriv (deriv ψ) x + (V x - E₀) * ψ x = 0 := by
  rw [isSchrodingerEigenstate_iff_shifted V E₀ E₀ ψ]
  simp

/-- A time-independent field `u(x, t) = u(x)` solves the blank-Gordon PDE if and only if `u`
solves the stationary blank-Gordon ODE. -/
@[simp]
theorem isBlankGordonSol_const_time_iff (F : ℝ → ℝ) (u : ℝ → ℝ) :
    IsBlankGordonSol F (fun x _ ↦ u x) ↔ IsStationaryBlankGordon F u := by
  constructor
  · intro h x
    have h0 := h x 0
    have hdt : deriv (deriv (fun _ : ℝ ↦ u x)) 0 = 0 := by
      simp
    simpa [hdt] using h0
  · intro h x t
    have hdt : deriv (deriv (fun _ : ℝ ↦ u x)) t = 0 := by
      simp
    simpa [hdt] using h x

/-- When `F'(u(x)) = V(x) - E₀` everywhere, linearized eigenmodes around `u` with squared
frequency `E - E₀` coincide with Schrödinger eigenstates of potential `V` and energy `E`. -/
theorem isLinearizedEigenmode_iff_isSchrodingerEigenstate {F u V : ℝ → ℝ} {E E₀ : ℝ}
    {δu : ℝ → ℝ} (hF : ∀ x, deriv F (u x) = V x - E₀) :
    IsLinearizedEigenmode F u (E - E₀) δu ↔ IsSchrodingerEigenstate V E δu := by
  rw [isLinearizedEigenmode_def, isSchrodingerEigenstate_iff_shifted V E E₀ δu]
  constructor <;> intro h x <;> simpa [hF x] using h x

/-! ### First-Order Linearization, Goldstone Mode, and Dynamical Instability -/

/-- At `ε = 0`, the blank-Gordon PDE residual vanishes whenever the background profile `ubar` is a
stationary blank-Gordon solution. -/
theorem blankGordonResidual_zero {F ubar : ℝ → ℝ} (hstat : IsStationaryBlankGordon F ubar)
    (δu g : ℝ → ℝ) (x t : ℝ) :
    blankGordonResidual F ubar δu g x t 0 = 0 := by
  rw [blankGordonResidual_def]
  have h1 : (fun s ↦ ubar s + (0 : ℝ) * (δu s * g t)) = ubar := by
    ext s; ring
  have h2 : (fun s ↦ ubar x + (0 : ℝ) * (δu x * g s)) = fun _ ↦ ubar x := by
    ext s; ring
  rw [h1, h2]
  simp [hstat x]

/-- First-order derivative of the blank-Gordon PDE residual with respect to the perturbation
amplitude `ε` at `ε = 0`, for any time profile `g` satisfying `g''(t) = -ωsq · g(t)`. -/
theorem hasDerivAt_blankGordonResidual_zero {F ubar δu g : ℝ → ℝ} {ωsq x t : ℝ}
    (hubar1 : Differentiable ℝ ubar) (hubar2 : DifferentiableAt ℝ (deriv ubar) x)
    (hδu1 : Differentiable ℝ δu) (hδu2 : DifferentiableAt ℝ (deriv δu) x)
    (hg1 : Differentiable ℝ g) (hg2 : HasDerivAt (deriv g) (-ωsq * g t) t)
    (hF : DifferentiableAt ℝ F (ubar x)) :
    HasDerivAt (blankGordonResidual F ubar δu g x t)
      ((deriv (deriv δu) x + ωsq * δu x - deriv F (ubar x) * δu x) * g t) 0 := by
  have hspatial : ∀ ε : ℝ,
      deriv (deriv (fun s ↦ ubar s + ε * (δu s * g t))) x =
        deriv (deriv ubar) x + ε * (deriv (deriv δu) x * g t) := by
    intro ε
    have hfirst : deriv (fun s ↦ ubar s + ε * (δu s * g t)) =
        fun s ↦ deriv ubar s + ε * (deriv δu s * g t) := by
      ext s
      have h1 : HasDerivAt ubar (deriv ubar s) s := (hubar1 s).hasDerivAt
      have h2 : HasDerivAt (fun r ↦ ε * (δu r * g t)) (ε * (deriv δu s * g t)) s :=
        ((hδu1 s).hasDerivAt.mul_const (g t)).const_mul ε
      exact (h1.add h2).deriv
    rw [hfirst]
    have h1 : HasDerivAt (deriv ubar) (deriv (deriv ubar) x) x := hubar2.hasDerivAt
    have h2 : HasDerivAt (fun s ↦ ε * (deriv δu s * g t)) (ε * (deriv (deriv δu) x * g t)) x :=
      (hδu2.hasDerivAt.mul_const (g t)).const_mul ε
    exact (h1.add h2).deriv
  have htemporal : ∀ ε : ℝ,
      deriv (deriv (fun s ↦ ubar x + ε * (δu x * g s))) t =
        -(ε * (ωsq * δu x * g t)) := by
    intro ε
    have hfirst : deriv (fun s ↦ ubar x + ε * (δu x * g s)) =
        fun s ↦ ε * (δu x * deriv g s) := by
      ext s
      have h1 : HasDerivAt (fun _ : ℝ ↦ ubar x) 0 s := hasDerivAt_const s (ubar x)
      have h2 : HasDerivAt (fun r ↦ ε * (δu x * g r)) (ε * (δu x * deriv g s)) s :=
        ((hg1 s).hasDerivAt.const_mul (δu x)).const_mul ε
      have h12 := (h1.fun_add h2).deriv
      rw [h12, zero_add]
    rw [hfirst]
    have h2 : HasDerivAt (fun s ↦ ε * (δu x * deriv g s)) (ε * (δu x * (-ωsq * g t))) t :=
      (hg2.const_mul (δu x)).const_mul ε
    rw [h2.deriv]
    ring
  have hres : blankGordonResidual F ubar δu g x t =
      fun ε ↦ (deriv (deriv ubar) x + ε * (deriv (deriv δu) x * g t)) -
        -(ε * (ωsq * δu x * g t)) - F (ubar x + ε * (δu x * g t)) := by
    ext ε
    rw [blankGordonResidual_def, hspatial ε, htemporal ε]
  rw [hres]
  have hd1 : HasDerivAt (fun ε ↦ deriv (deriv ubar) x + ε * (deriv (deriv δu) x * g t))
      (deriv (deriv δu) x * g t) 0 := by
    simpa [one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (deriv (deriv δu) x * g t)).const_add
        (deriv (deriv ubar) x)
  have hd2 : HasDerivAt (fun ε ↦ -(ε * (ωsq * δu x * g t)))
      (-(ωsq * δu x * g t)) 0 := by
    simpa [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (ωsq * δu x * g t)).fun_neg
  have hd_arg : HasDerivAt (fun ε ↦ ubar x + ε * (δu x * g t)) (δu x * g t) 0 := by
    simpa [one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (δu x * g t)).const_add (ubar x)
  have hd3 : HasDerivAt (fun ε ↦ F (ubar x + ε * (δu x * g t)))
      (deriv F (ubar x) * (δu x * g t)) 0 := by
    have hF' : HasDerivAt F (deriv F (ubar x)) (ubar x + (0 : ℝ) * (δu x * g t)) := by
      simpa using hF.hasDerivAt
    exact hF'.comp 0 hd_arg
  have hd := (hd1.fun_sub hd2).fun_sub hd3
  convert hd using 1
  ring

/-- Vanishing of the first-order derivative of `blankGordonResidual` at `ε = 0` for all `x, t` is
equivalent to the linearized eigenmode equation `IsLinearizedEigenmode F ubar ωsq δu`, provided the
time factor `g` is not identically zero. -/
theorem linearization_first_order_iff {F ubar δu g : ℝ → ℝ} {ωsq : ℝ}
    (hubar1 : Differentiable ℝ ubar) (hubar2 : Differentiable ℝ (deriv ubar))
    (hδu1 : Differentiable ℝ δu) (hδu2 : Differentiable ℝ (deriv δu))
    (hg1 : Differentiable ℝ g) (hg2 : ∀ t, HasDerivAt (deriv g) (-ωsq * g t) t)
    (hF : ∀ x, DifferentiableAt ℝ F (ubar x)) (hg_ne : ∃ t, g t ≠ 0) :
    (∀ x t, deriv (blankGordonResidual F ubar δu g x t) 0 = 0) ↔
      IsLinearizedEigenmode F ubar ωsq δu := by
  have hderiv : ∀ x t, deriv (blankGordonResidual F ubar δu g x t) 0 =
      (deriv (deriv δu) x + ωsq * δu x - deriv F (ubar x) * δu x) * g t := fun x t ↦
    (hasDerivAt_blankGordonResidual_zero hubar1 (hubar2 x) hδu1 (hδu2 x) hg1 (hg2 t) (hF x)).deriv
  constructor
  · intro h x
    rcases hg_ne with ⟨t₀, ht₀⟩
    have h0 : (deriv (deriv δu) x + ωsq * δu x - deriv F (ubar x) * δu x) * g t₀ = 0 := by
      rw [← hderiv x t₀]
      exact h x t₀
    have hlin : deriv (deriv δu) x + ωsq * δu x - deriv F (ubar x) * δu x = 0 :=
      (mul_eq_zero.mp h0).resolve_right ht₀
    linarith
  · intro h x t
    rw [hderiv x t]
    have hx := h x
    have hzero : deriv (deriv δu) x + ωsq * δu x - deriv F (ubar x) * δu x = 0 := by
      linarith
    rw [hzero, zero_mul]

/-- Specialization of `linearization_first_order_iff` to harmonic cosine perturbations
`g(t) = cos(ω t)` with squared frequency `ω^2`. -/
theorem linearization_first_order_cos_iff {F ubar δu : ℝ → ℝ} (ω : ℝ)
    (hubar1 : Differentiable ℝ ubar) (hubar2 : Differentiable ℝ (deriv ubar))
    (hδu1 : Differentiable ℝ δu) (hδu2 : Differentiable ℝ (deriv δu))
    (hF : ∀ x, DifferentiableAt ℝ F (ubar x)) :
    (∀ x t, deriv (blankGordonResidual F ubar δu (fun s ↦ Real.cos (ω * s)) x t) 0 = 0) ↔
      IsLinearizedEigenmode F ubar (ω ^ 2) δu := by
  have hderiv_cos : deriv (fun s ↦ Real.cos (ω * s)) = fun s ↦ -Real.sin (ω * s) * ω := by
    ext s
    have h1 : HasDerivAt (fun r ↦ ω * r) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    exact (Real.hasDerivAt_cos (ω * s)).comp s h1 |>.deriv
  have hg1 : Differentiable ℝ (fun s ↦ Real.cos (ω * s)) := fun s ↦
    ((Real.hasDerivAt_cos (ω * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul ω)).differentiableAt
  have hg2 : ∀ t, HasDerivAt (deriv (fun s ↦ Real.cos (ω * s)))
      (-(ω ^ 2) * Real.cos (ω * t)) t := by
    intro t
    rw [hderiv_cos]
    have h1 : HasDerivAt (fun r ↦ ω * r) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h2 : HasDerivAt (fun r ↦ -Real.sin (ω * r) * ω) (-(Real.cos (ω * t) * ω) * ω) t :=
      (((Real.hasDerivAt_sin (ω * t)).comp t h1).neg).mul_const ω
    convert h2 using 1
    ring
  exact linearization_first_order_iff hubar1 hubar2 hδu1 hδu2 hg1 hg2 hF ⟨0, by simp⟩

/-- Specialization of `linearization_first_order_iff` to harmonic sine perturbations
`g(t) = sin(ω t)` with nonzero frequency `ω`. -/
theorem linearization_first_order_sin_iff {F ubar δu : ℝ → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hubar1 : Differentiable ℝ ubar) (hubar2 : Differentiable ℝ (deriv ubar))
    (hδu1 : Differentiable ℝ δu) (hδu2 : Differentiable ℝ (deriv δu))
    (hF : ∀ x, DifferentiableAt ℝ F (ubar x)) :
    (∀ x t, deriv (blankGordonResidual F ubar δu (fun s ↦ Real.sin (ω * s)) x t) 0 = 0) ↔
      IsLinearizedEigenmode F ubar (ω ^ 2) δu := by
  have hderiv_sin : deriv (fun s ↦ Real.sin (ω * s)) = fun s ↦ Real.cos (ω * s) * ω := by
    ext s
    have h1 : HasDerivAt (fun r ↦ ω * r) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    exact (Real.hasDerivAt_sin (ω * s)).comp s h1 |>.deriv
  have hg1 : Differentiable ℝ (fun s ↦ Real.sin (ω * s)) := fun s ↦
    ((Real.hasDerivAt_sin (ω * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul ω)).differentiableAt
  have hg2 : ∀ t, HasDerivAt (deriv (fun s ↦ Real.sin (ω * s)))
      (-(ω ^ 2) * Real.sin (ω * t)) t := by
    intro t
    rw [hderiv_sin]
    have h1 : HasDerivAt (fun r ↦ ω * r) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h2 : HasDerivAt (fun r ↦ Real.cos (ω * r) * ω) ((-Real.sin (ω * t) * ω) * ω) t :=
      ((Real.hasDerivAt_cos (ω * t)).comp t h1).mul_const ω
    convert h2 using 1
    ring
  have hne : ∃ t, Real.sin (ω * t) ≠ 0 := by
    refine ⟨Real.pi / (2 * ω), ?_⟩
    have harg : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by
      field_simp [hω]
    rw [harg, Real.sin_pi_div_two]
    exact one_ne_zero
  exact linearization_first_order_iff hubar1 hubar2 hδu1 hδu2 hg1 hg2 hF hne

/-- Specialization of `linearization_first_order_iff` to exponential perturbations
`g(t) = exp(κ t)` with negative squared frequency `-κ^2`. -/
theorem linearization_first_order_exp_iff {F ubar δu : ℝ → ℝ} (κ : ℝ)
    (hubar1 : Differentiable ℝ ubar) (hubar2 : Differentiable ℝ (deriv ubar))
    (hδu1 : Differentiable ℝ δu) (hδu2 : Differentiable ℝ (deriv δu))
    (hF : ∀ x, DifferentiableAt ℝ F (ubar x)) :
    (∀ x t, deriv (blankGordonResidual F ubar δu (fun s ↦ Real.exp (κ * s)) x t) 0 = 0) ↔
      IsLinearizedEigenmode F ubar (-(κ ^ 2)) δu := by
  have hderiv_exp : deriv (fun s ↦ Real.exp (κ * s)) = fun s ↦ Real.exp (κ * s) * κ := by
    ext s
    have h1 : HasDerivAt (fun r ↦ κ * r) κ s := by
      simpa using (hasDerivAt_id s).const_mul κ
    exact ((Real.hasDerivAt_exp (κ * s)).comp s h1).deriv
  have hg1 : Differentiable ℝ (fun s ↦ Real.exp (κ * s)) := fun s ↦
    ((Real.hasDerivAt_exp (κ * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul κ)).differentiableAt
  have hg2 : ∀ t, HasDerivAt (deriv (fun s ↦ Real.exp (κ * s)))
      (-(-(κ ^ 2)) * Real.exp (κ * t)) t := by
    intro t
    rw [hderiv_exp]
    have h1 : HasDerivAt (fun r ↦ κ * r) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    have h2 : HasDerivAt (fun r ↦ Real.exp (κ * r) * κ) ((Real.exp (κ * t) * κ) * κ) t :=
      ((Real.hasDerivAt_exp (κ * t)).comp t h1).mul_const κ
    convert h2 using 1
    ring
  exact linearization_first_order_iff hubar1 hubar2 hδu1 hδu2 hg1 hg2 hF
    ⟨0, by simp⟩

/-- Translational Goldstone mode: the spatial derivative `ubar'` of any differentiable stationary
blank-Gordon solution `ubar` (with `F` differentiable along the image of `ubar`) is a zero-frequency
linearized eigenmode around `ubar`. -/
theorem isLinearizedEigenmode_deriv_of_stationary {F ubar : ℝ → ℝ}
    (hstat : IsStationaryBlankGordon F ubar) (hubar : Differentiable ℝ ubar)
    (hF : ∀ x, DifferentiableAt ℝ F (ubar x)) :
    IsLinearizedEigenmode F ubar 0 (deriv ubar) := by
  intro x
  have hdd : deriv (deriv ubar) = fun s ↦ F (ubar s) := funext hstat
  have hcomp : HasDerivAt (fun s ↦ F (ubar s)) (deriv F (ubar x) * deriv ubar x) x :=
    (hF x).hasDerivAt.comp x (hubar x).hasDerivAt
  rw [hdd, hcomp.deriv]
  ring

/-- Dynamical instability criterion: if `δu` is a Schrödinger eigenstate of energy `E < E_G`, then
setting `κ = √(E_G - E) > 0`, the time-dependent perturbation `w(x, t) = δu(x) exp(κ t)` solves the
linearized time-dependent equation `w_{tt} - w_{xx} + (V(x) - E_G) w = 0` everywhere and grows
without bound as `t → +∞` at every point `x` where `δu(x) ≠ 0`. -/
theorem exists_exponentially_growing_mode_of_lt {V δu : ℝ → ℝ} {E E_G : ℝ}
    (heig : IsSchrodingerEigenstate V E δu) (hE : E < E_G)
    (hδu1 : Differentiable ℝ δu) (hδu2 : Differentiable ℝ (deriv δu)) :
    ∃ κ > 0,
      (∀ x t, deriv (deriv (fun s ↦ δu x * Real.exp (κ * s))) t -
          deriv (deriv (fun s ↦ δu s * Real.exp (κ * t))) x +
          (V x - E_G) * (δu x * Real.exp (κ * t)) = 0) ∧
      (∀ x, δu x ≠ 0 →
        Tendsto (fun t ↦ |δu x * Real.exp (κ * t)|) atTop atTop) := by
  refine ⟨Real.sqrt (E_G - E), Real.sqrt_pos.mpr (sub_pos.mpr hE), ?_, ?_⟩
  · intro x t
    set κ := Real.sqrt (E_G - E)
    have hκsq : κ ^ 2 = E_G - E := Real.sq_sqrt (sub_nonneg.mpr hE.le)
    have ht1 : deriv (fun s ↦ δu x * Real.exp (κ * s)) =
        fun s ↦ δu x * (Real.exp (κ * s) * κ) := by
      ext s
      have h1 : HasDerivAt (fun r ↦ κ * r) κ s := by
        simpa using (hasDerivAt_id s).const_mul κ
      exact (((Real.hasDerivAt_exp (κ * s)).comp s h1).const_mul (δu x)).deriv
    have ht2 : deriv (deriv (fun s ↦ δu x * Real.exp (κ * s))) t =
        κ ^ 2 * (δu x * Real.exp (κ * t)) := by
      rw [ht1]
      have h1 : HasDerivAt (fun r ↦ κ * r) κ t := by
        simpa using (hasDerivAt_id t).const_mul κ
      have h2 : HasDerivAt (fun r ↦ δu x * (Real.exp (κ * r) * κ))
          (δu x * ((Real.exp (κ * t) * κ) * κ)) t :=
        (((Real.hasDerivAt_exp (κ * t)).comp t h1).mul_const κ).const_mul (δu x)
      rw [h2.deriv]
      ring
    have hx1 : deriv (fun s ↦ δu s * Real.exp (κ * t)) =
        fun s ↦ deriv δu s * Real.exp (κ * t) := by
      ext s
      exact ((hδu1 s).hasDerivAt.mul_const (Real.exp (κ * t))).deriv
    have hx2 : deriv (deriv (fun s ↦ δu s * Real.exp (κ * t))) x =
        deriv (deriv δu) x * Real.exp (κ * t) := by
      rw [hx1]
      exact ((hδu2 x).hasDerivAt.mul_const (Real.exp (κ * t))).deriv
    rw [ht2, hx2, hκsq]
    have hx := heig x
    have hfactor :
        (E_G - E) * (δu x * Real.exp (κ * t)) - deriv (deriv δu) x * Real.exp (κ * t) +
          (V x - E_G) * (δu x * Real.exp (κ * t)) =
          (-deriv (deriv δu) x + V x * δu x - E * δu x) * Real.exp (κ * t) := by
      ring
    rw [hfactor]
    have hzero : -deriv (deriv δu) x + V x * δu x - E * δu x = 0 := by linarith
    rw [hzero, zero_mul]
  · intro x hx
    set κ := Real.sqrt (E_G - E)
    have hκ : 0 < κ := Real.sqrt_pos.mpr (sub_pos.mpr hE)
    have habs : (fun t ↦ |δu x * Real.exp (κ * t)|) =
        fun t ↦ |δu x| * Real.exp (κ * t) := by
      ext t
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [habs]
    have hmul : Tendsto (fun t ↦ κ * t) atTop atTop :=
      Tendsto.const_mul_atTop hκ tendsto_id
    have hexp : Tendsto (fun t ↦ Real.exp (κ * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hmul
    exact Tendsto.const_mul_atTop (abs_pos.mpr hx) hexp

/-! ### General Antiderivative Inverse Linearization Protocol -/

private lemma strictMono_of_hasDerivAt_pos {A : ℝ} {ψ ubar : ℝ → ℝ}
    (hA : 0 < A) (hψ_pos : ∀ x, 0 < ψ x) (hubar : ∀ x, HasDerivAt ubar (A * ψ x) x) :
    StrictMono ubar := by
  have hcont : Continuous ubar := continuous_iff_continuousAt.mpr fun x ↦ (hubar x).continuousAt
  refine strictMono_of_deriv_pos ?_
  intro x
  rw [(hubar x).deriv]
  exact mul_pos hA (hψ_pos x)

private lemma strictAnti_of_hasDerivAt_neg {A : ℝ} {ψ ubar : ℝ → ℝ}
    (hA : A < 0) (hψ_pos : ∀ x, 0 < ψ x) (hubar : ∀ x, HasDerivAt ubar (A * ψ x) x) :
    StrictAnti ubar := by
  refine strictAnti_of_deriv_neg ?_
  intro x
  rw [(hubar x).deriv]
  exact mul_neg_of_neg_of_pos hA (hψ_pos x)

private lemma injective_of_hasDerivAt {A : ℝ} {ψ ubar : ℝ → ℝ}
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hubar : ∀ x, HasDerivAt ubar (A * ψ x) x) :
    Function.Injective ubar := by
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · exact (strictAnti_of_hasDerivAt_neg hneg hψ_pos hubar).injective
  · exact (strictMono_of_hasDerivAt_pos hpos hψ_pos hubar).injective

/-- For any antiderivative `ubar` with `ubar'(x) = A · ψ(x)`, `A ≠ 0`, and `ψ > 0`, the inverse
`Function.invFun ubar` is a left inverse of `ubar` everywhere on `ℝ`. -/
theorem invFun_apply_of_hasDerivAt {A : ℝ} {ψ ubar : ℝ → ℝ}
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hubar : ∀ x, HasDerivAt ubar (A * ψ x) x) (x : ℝ) :
    Function.invFun ubar (ubar x) = x :=
  Function.leftInverse_invFun (injective_of_hasDerivAt hA hψ_pos hubar) x

private lemma eventually_mem_range_of_strictMono {f : ℝ → ℝ} (hcont : Continuous f)
    (hmono : StrictMono f) (x : ℝ) :
    ∀ᶠ y in 𝓝 (f x), y ∈ range f := by
  have hlt1 : f (x - 1) < f x := hmono (by linarith)
  have hlt2 : f x < f (x + 1) := hmono (by linarith)
  have hmem : Ioo (f (x - 1)) (f (x + 1)) ∈ 𝓝 (f x) :=
    Ioo_mem_nhds hlt1 hlt2
  refine Filter.mem_of_superset hmem fun y hy ↦ ?_
  have hsub : Ioo (f (x - 1)) (f (x + 1)) ⊆ f '' Ioo (x - 1) (x + 1) :=
    intermediate_value_Ioo (by linarith : x - 1 ≤ x + 1) hcont.continuousOn
  rcases hsub hy with ⟨z, _, rfl⟩
  exact ⟨z, rfl⟩

private lemma eventually_mem_range_of_strictAnti {f : ℝ → ℝ} (hcont : Continuous f)
    (hanti : StrictAnti f) (x : ℝ) :
    ∀ᶠ y in 𝓝 (f x), y ∈ range f := by
  have hlt1 : f (x + 1) < f x := hanti (by linarith)
  have hlt2 : f x < f (x - 1) := hanti (by linarith)
  have hmem : Ioo (f (x + 1)) (f (x - 1)) ∈ 𝓝 (f x) :=
    Ioo_mem_nhds hlt1 hlt2
  refine Filter.mem_of_superset hmem fun y hy ↦ ?_
  have hsub : Ioo (f (x + 1)) (f (x - 1)) ⊆ f '' Ioo (x - 1) (x + 1) :=
    intermediate_value_Ioo' (by linarith : x - 1 ≤ x + 1) hcont.continuousOn
  rcases hsub hy with ⟨z, _, rfl⟩
  exact ⟨z, rfl⟩

private lemma continuousAt_invFun_of_strictMono {f : ℝ → ℝ} (hcont : Continuous f)
    (hmono : StrictMono f) (x : ℝ) :
    ContinuousAt (Function.invFun f) (f x) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlt1 : f (x - ε) < f x := hmono (by linarith)
  have hlt2 : f x < f (x + ε) := hmono (by linarith)
  refine ⟨min (f x - f (x - ε)) (f (x + ε) - f x), lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2), ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy
  have hy_mem : y ∈ Ioo (f (x - ε)) (f (x + ε)) := by
    have h1 : |y - f x| < f x - f (x - ε) := lt_of_lt_of_le hy (min_le_left _ _)
    have h2 : |y - f x| < f (x + ε) - f x := lt_of_lt_of_le hy (min_le_right _ _)
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hsub : Ioo (f (x - ε)) (f (x + ε)) ⊆ f '' Ioo (x - ε) (x + ε) :=
    intermediate_value_Ioo (by linarith : x - ε ≤ x + ε) hcont.continuousOn
  rcases hsub hy_mem with ⟨z, hz, rfl⟩
  rw [Function.leftInverse_invFun hmono.injective z, Function.leftInverse_invFun hmono.injective x,
    Real.dist_eq, abs_lt]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

private lemma continuousAt_invFun_of_strictAnti {f : ℝ → ℝ} (hcont : Continuous f)
    (hanti : StrictAnti f) (x : ℝ) :
    ContinuousAt (Function.invFun f) (f x) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlt1 : f (x + ε) < f x := hanti (by linarith)
  have hlt2 : f x < f (x - ε) := hanti (by linarith)
  refine ⟨min (f x - f (x + ε)) (f (x - ε) - f x), lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2), ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy
  have hy_mem : y ∈ Ioo (f (x + ε)) (f (x - ε)) := by
    have h1 : |y - f x| < f x - f (x + ε) := lt_of_lt_of_le hy (min_le_left _ _)
    have h2 : |y - f x| < f (x - ε) - f x := lt_of_lt_of_le hy (min_le_right _ _)
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hsub : Ioo (f (x + ε)) (f (x - ε)) ⊆ f '' Ioo (x - ε) (x + ε) :=
    intermediate_value_Ioo' (by linarith : x - ε ≤ x + ε) hcont.continuousOn
  rcases hsub hy_mem with ⟨z, hz, rfl⟩
  rw [Function.leftInverse_invFun hanti.injective z, Function.leftInverse_invFun hanti.injective x,
    Real.dist_eq, abs_lt]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- The inverse `Function.invFun ubar` of a strictly monotone or strictly antitone antiderivative
`ubar` with `ubar'(x) = A · ψ(x)` (`A ≠ 0`, `ψ > 0`) is continuous at `ubar x`. -/
theorem continuousAt_invFun_of_hasDerivAt {A : ℝ} {ψ ubar : ℝ → ℝ}
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hubar : ∀ x, HasDerivAt ubar (A * ψ x) x) (x : ℝ) :
    ContinuousAt (Function.invFun ubar) (ubar x) := by
  have hcont : Continuous ubar := continuous_iff_continuousAt.mpr fun s ↦ (hubar s).continuousAt
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · exact continuousAt_invFun_of_strictAnti hcont (strictAnti_of_hasDerivAt_neg hneg hψ_pos hubar) x
  · exact continuousAt_invFun_of_strictMono hcont (strictMono_of_hasDerivAt_pos hpos hψ_pos hubar) x

/-- Inverse-function derivative formula: `Function.invFun ubar` has derivative `(A · ψ(x))⁻¹` at
`ubar x` whenever `ubar'(s) = A · ψ(s)` everywhere with `A ≠ 0` and `ψ > 0`. -/
theorem hasDerivAt_invFun_of_hasDerivAt {A : ℝ} {ψ ubar : ℝ → ℝ}
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hubar : ∀ x, HasDerivAt ubar (A * ψ x) x) (x : ℝ) :
    HasDerivAt (Function.invFun ubar) (A * ψ x)⁻¹ (ubar x) := by
  have hcont : Continuous ubar := continuous_iff_continuousAt.mpr fun s ↦ (hubar s).continuousAt
  have hcont_inv : ContinuousAt (Function.invFun ubar) (ubar x) :=
    continuousAt_invFun_of_hasDerivAt hA hψ_pos hubar x
  have hmem_range : ∀ᶠ y in 𝓝 (ubar x), y ∈ range ubar := by
    rcases lt_or_gt_of_ne hA with hneg | hpos
    · exact eventually_mem_range_of_strictAnti hcont
        (strictAnti_of_hasDerivAt_neg hneg hψ_pos hubar) x
    · exact eventually_mem_range_of_strictMono hcont
        (strictMono_of_hasDerivAt_pos hpos hψ_pos hubar) x
  have hleft : ∀ᶠ y in 𝓝 (ubar x), ubar (Function.invFun ubar y) = y :=
    hmem_range.mono fun y ⟨z, hz⟩ ↦ Function.invFun_eq ⟨z, hz⟩
  have hne : A * ψ x ≠ 0 := mul_ne_zero hA (hψ_pos x).ne'
  have hubar_inv : HasDerivAt ubar (A * ψ x) (Function.invFun ubar (ubar x)) := by
    rw [invFun_apply_of_hasDerivAt hA hψ_pos hubar x]
    exact hubar x
  exact hubar_inv.of_local_left_inverse hcont_inv hne hleft

/-- Any antiderivative `ubar` with `ubar'(x) = A · ψ(x)` (`A ≠ 0`, `ψ > 0`, `ψ` differentiable)
solves the stationary blank-Gordon ODE with nonlinearity `reconstructedNonlinearityOf A ψ ubar`. -/
theorem isStationaryBlankGordon_of_hasDerivAt {A : ℝ} {ψ ubar : ℝ → ℝ}
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hubar : ∀ x, HasDerivAt ubar (A * ψ x) x)
    (hψ1 : Differentiable ℝ ψ) :
    IsStationaryBlankGordon (reconstructedNonlinearityOf A ψ ubar) ubar := by
  intro x
  have hd1 : deriv ubar = fun s ↦ A * ψ s := funext fun s ↦ (hubar s).deriv
  rw [hd1]
  have hd2 : HasDerivAt (fun s ↦ A * ψ s) (A * deriv ψ x) x :=
    (hψ1 x).hasDerivAt.const_mul A
  rw [hd2.deriv, reconstructedNonlinearityOf_def, fAux_def,
    invFun_apply_of_hasDerivAt hA hψ_pos hubar x]

/-- General inverse linearization derivative identity: if `ψ > 0` is a twice-differentiable
Schrödinger eigenstate for potential `V` and energy `E₀` and `ubar'(x) = A · ψ(x)` with `A ≠ 0`,
then the reconstructed nonlinearity `F = reconstructedNonlinearityOf A ψ ubar` satisfies
`F'(ubar x) = V(x) - E₀` at every `x : ℝ`. -/
theorem hasDerivAt_reconstructedNonlinearityOf {V ψ ubar : ℝ → ℝ} {A E₀ : ℝ}
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hubar : ∀ x, HasDerivAt ubar (A * ψ x) x)
    (hψ2 : Differentiable ℝ (deriv ψ))
    (heig : IsSchrodingerEigenstate V E₀ ψ) (x : ℝ) :
    HasDerivAt (reconstructedNonlinearityOf A ψ ubar) (V x - E₀) (ubar x) := by
  have hinv_eq : Function.invFun ubar (ubar x) = x :=
    invFun_apply_of_hasDerivAt hA hψ_pos hubar x
  have hinv_deriv : HasDerivAt (Function.invFun ubar) (A * ψ x)⁻¹ (ubar x) :=
    hasDerivAt_invFun_of_hasDerivAt hA hψ_pos hubar x
  have hf_deriv : HasDerivAt (fAux A ψ) (A * deriv (deriv ψ) x)
      (Function.invFun ubar (ubar x)) := by
    rw [hinv_eq]
    exact (hψ2 x).hasDerivAt.const_mul A
  have hcomp : HasDerivAt (reconstructedNonlinearityOf A ψ ubar)
      ((A * deriv (deriv ψ) x) * (A * ψ x)⁻¹) (ubar x) :=
    hf_deriv.comp (ubar x) hinv_deriv
  have hdd : deriv (deriv ψ) x = (V x - E₀) * ψ x := by
    have hx := (isSchrodingerEigenstate_self_iff V E₀ ψ).mp heig x
    linarith
  have hψ_ne : ψ x ≠ 0 := (hψ_pos x).ne'
  have hval : (A * deriv (deriv ψ) x) * (A * ψ x)⁻¹ = V x - E₀ := by
    rw [hdd]
    field_simp [hA, hψ_ne]
  rwa [hval] at hcomp

/-- Derivative equality form of `hasDerivAt_reconstructedNonlinearityOf`. -/
theorem deriv_reconstructedNonlinearityOf {V ψ ubar : ℝ → ℝ} {A E₀ : ℝ}
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hubar : ∀ x, HasDerivAt ubar (A * ψ x) x)
    (hψ2 : Differentiable ℝ (deriv ψ))
    (heig : IsSchrodingerEigenstate V E₀ ψ) (x : ℝ) :
    deriv (reconstructedNonlinearityOf A ψ ubar) (ubar x) = V x - E₀ :=
  (hasDerivAt_reconstructedNonlinearityOf hA hψ_pos hubar hψ2 heig x).deriv

/-- Equivalence between linearized eigenmodes around a general antiderivative `ubar` for
`reconstructedNonlinearityOf A ψ ubar` and Schrödinger eigenstates of potential `V`. -/
theorem isLinearizedEigenmode_reconstructedNonlinearityOf_iff {V ψ ubar δu : ℝ → ℝ} {A E E₀ : ℝ}
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hubar : ∀ x, HasDerivAt ubar (A * ψ x) x)
    (hψ2 : Differentiable ℝ (deriv ψ))
    (heig : IsSchrodingerEigenstate V E₀ ψ) :
    IsLinearizedEigenmode (reconstructedNonlinearityOf A ψ ubar) ubar (E - E₀) δu ↔
      IsSchrodingerEigenstate V E δu :=
  isLinearizedEigenmode_iff_isSchrodingerEigenstate
    (deriv_reconstructedNonlinearityOf hA hψ_pos hubar hψ2 heig)

/-! ### Integral Kink Profile and Main Protocol Theorems -/

private lemma integral_Iic_eq_add_intervalIntegral {ψ : ℝ → ℝ} (hψ_int : Integrable ψ) (x : ℝ) :
    ∫ t in Iic x, ψ t = (∫ t in Iic (0 : ℝ), ψ t) + ∫ t in (0 : ℝ)..x, ψ t := by
  rcases le_total 0 x with hx | hx
  · have hunion : Iic x = Iic (0 : ℝ) ∪ Ioc 0 x := (Iic_union_Ioc_eq_Iic hx).symm
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 x) := Iic_disjoint_Ioc le_rfl
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hψ_int.integrableOn hψ_int.integrableOn,
      intervalIntegral.integral_of_le hx]
  · have hunion : Iic (0 : ℝ) = Iic x ∪ Ioc x 0 := (Iic_union_Ioc_eq_Iic hx).symm
    have hdisj : Disjoint (Iic x) (Ioc x 0) := Iic_disjoint_Ioc le_rfl
    have hsplit : ∫ t in Iic (0 : ℝ), ψ t =
        (∫ t in Iic x, ψ t) + ∫ t in Ioc x 0, ψ t := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc hψ_int.integrableOn hψ_int.integrableOn]
    rw [intervalIntegral.integral_symm x 0, intervalIntegral.integral_of_le hx]
    linarith

/-- Fundamental theorem of calculus for the integral kink profile: if `ψ` is continuous and
integrable on `ℝ`, then `(kinkProfile A B ψ)'(x) = A · ψ(x)` at every `x : ℝ`. -/
theorem hasDerivAt_kinkProfile (A B : ℝ) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ) (x : ℝ) :
    HasDerivAt (kinkProfile A B ψ) (A * ψ x) x := by
  have heq : kinkProfile A B ψ =
      fun s ↦ A * ((B + ∫ t in Iic (0 : ℝ), ψ t) + ∫ t in (0 : ℝ)..s, ψ t) := by
    ext s
    rw [kinkProfile_def, integral_Iic_eq_add_intervalIntegral hψ_int s]
    ring
  rw [heq]
  have hftc : HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..s, ψ t) (ψ x) x :=
    (hψ_cont.integral_hasStrictDerivAt (0 : ℝ) x).hasDerivAt
  have hsum : HasDerivAt (fun s ↦ (B + ∫ t in Iic (0 : ℝ), ψ t) + ∫ t in (0 : ℝ)..s, ψ t)
      (ψ x) x :=
    hftc.const_add (B + ∫ t in Iic (0 : ℝ), ψ t)
  exact hsum.const_mul A

/-- For `A > 0` and strictly positive continuous integrable `ψ`, `kinkProfile A B ψ` is strictly
increasing on `ℝ`. -/
theorem strictMono_kinkProfile {A : ℝ} (B : ℝ) {ψ : ℝ → ℝ}
    (hA : 0 < A) (hψ_pos : ∀ x, 0 < ψ x) (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ) :
    StrictMono (kinkProfile A B ψ) :=
  strictMono_of_hasDerivAt_pos hA hψ_pos (hasDerivAt_kinkProfile A B hψ_cont hψ_int)

/-- For `A < 0` and strictly positive continuous integrable `ψ`, `kinkProfile A B ψ` is strictly
decreasing on `ℝ`. -/
theorem strictAnti_kinkProfile {A : ℝ} (B : ℝ) {ψ : ℝ → ℝ}
    (hA : A < 0) (hψ_pos : ∀ x, 0 < ψ x) (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ) :
    StrictAnti (kinkProfile A B ψ) :=
  strictAnti_of_hasDerivAt_neg hA hψ_pos (hasDerivAt_kinkProfile A B hψ_cont hψ_int)

/-- For `A ≠ 0` and strictly positive continuous integrable `ψ`, `kinkProfile A B ψ` is
injective. -/
theorem injective_kinkProfile {A : ℝ} (B : ℝ) {ψ : ℝ → ℝ}
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ) :
    Function.Injective (kinkProfile A B ψ) :=
  injective_of_hasDerivAt hA hψ_pos (hasDerivAt_kinkProfile A B hψ_cont hψ_int)

private lemma tendsto_integral_Iic_atBot {ψ : ℝ → ℝ} (hψ_int : Integrable ψ) :
    Tendsto (fun x ↦ ∫ t in Iic x, ψ t) atBot (𝓝 0) := by
  have heq : (fun x ↦ ∫ t in Iic x, ψ t) = fun x ↦ ∫ t, (Iic x).indicator ψ t := by
    ext x
    exact (integral_indicator measurableSet_Iic).symm
  rw [heq, ← MeasureTheory.integral_zero (μ := (volume : Measure ℝ)) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖ψ t‖) ?_ ?_ hψ_int.norm ?_
  · exact Eventually.of_forall fun x ↦ hψ_int.aestronglyMeasurable.indicator measurableSet_Iic
  · exact Eventually.of_forall fun x ↦ Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Iic x
      · simp [ht]
      · simp [ht]
  · refine Eventually.of_forall fun t ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot t] with x hx
    have hnot : t ∉ Iic x := not_le.mpr hx
    simp [hnot]

private lemma tendsto_integral_Iic_atTop {ψ : ℝ → ℝ} (hψ_int : Integrable ψ) :
    Tendsto (fun x ↦ ∫ t in Iic x, ψ t) atTop (𝓝 (∫ t, ψ t)) := by
  have heq : (fun x ↦ ∫ t in Iic x, ψ t) = fun x ↦ ∫ t, (Iic x).indicator ψ t := by
    ext x
    exact (integral_indicator measurableSet_Iic).symm
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖ψ t‖) ?_ ?_ hψ_int.norm ?_
  · exact Eventually.of_forall fun x ↦ hψ_int.aestronglyMeasurable.indicator measurableSet_Iic
  · exact Eventually.of_forall fun x ↦ Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Iic x
      · simp [ht]
      · simp [ht]
  · refine Eventually.of_forall fun t ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t] with x hx
    have hmem : t ∈ Iic x := hx
    simp [hmem]

/-- Left asymptotic limit of the integral kink profile: `kinkProfile A B ψ x → A · B` as
`x → -∞`. -/
theorem tendsto_kinkProfile_atBot (A B : ℝ) {ψ : ℝ → ℝ} (hψ_int : Integrable ψ) :
    Tendsto (kinkProfile A B ψ) atBot (𝓝 (A * B)) := by
  have heq : kinkProfile A B ψ = fun x ↦ A * (B + ∫ t in Iic x, ψ t) :=
    funext fun x ↦ kinkProfile_def A B ψ x
  rw [heq]
  have h := ((tendsto_integral_Iic_atBot hψ_int).const_add B).const_mul A
  simpa [add_zero] using h

/-- Right asymptotic limit of the integral kink profile:
`kinkProfile A B ψ x → A · (B + ∫ t, ψ t)` as `x → +∞`. -/
theorem tendsto_kinkProfile_atTop (A B : ℝ) {ψ : ℝ → ℝ} (hψ_int : Integrable ψ) :
    Tendsto (kinkProfile A B ψ) atTop (𝓝 (A * (B + ∫ t, ψ t))) := by
  have heq : kinkProfile A B ψ = fun x ↦ A * (B + ∫ t in Iic x, ψ t) :=
    funext fun x ↦ kinkProfile_def A B ψ x
  rw [heq]
  exact ((tendsto_integral_Iic_atTop hψ_int).const_add B).const_mul A

/-- For `A > 0`, the range of `kinkProfile A B ψ` is the open interval
`(A · B, A · (B + ∫ t, ψ t))`. -/
theorem range_kinkProfile_of_pos {A : ℝ} (B : ℝ) {ψ : ℝ → ℝ}
    (hA : 0 < A) (hψ_pos : ∀ x, 0 < ψ x) (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ) :
    range (kinkProfile A B ψ) = Ioo (A * B) (A * (B + ∫ t, ψ t)) := by
  have hmono : StrictMono (kinkProfile A B ψ) :=
    strictMono_kinkProfile B hA hψ_pos hψ_cont hψ_int
  have hcont : Continuous (kinkProfile A B ψ) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_kinkProfile A B hψ_cont hψ_int x).continuousAt
  have hbot := tendsto_kinkProfile_atBot A B hψ_int
  have htop := tendsto_kinkProfile_atTop A B hψ_int
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have hle_bot : A * B ≤ kinkProfile A B ψ (x - 1) :=
      le_of_tendsto hbot
        ((eventually_le_atBot (x - 1)).mono fun _ hs ↦ hmono.monotone hs)
    have hle_top : kinkProfile A B ψ (x + 1) ≤ A * (B + ∫ t, ψ t) :=
      ge_of_tendsto htop
        ((eventually_ge_atTop (x + 1)).mono fun _ hs ↦ hmono.monotone hs)
    exact ⟨lt_of_le_of_lt hle_bot (hmono (by linarith)),
      lt_of_lt_of_le (hmono (by linarith)) hle_top⟩
  · rintro ⟨h1, h2⟩
    rcases (hbot.eventually (Iio_mem_nhds h1)).exists with ⟨a, ha⟩
    rcases (htop.eventually (Ioi_mem_nhds h2)).exists with ⟨b, hb⟩
    have hab : a ≤ b := (hmono.lt_iff_lt.mp (lt_trans ha hb)).le
    have hsub : Ioo (kinkProfile A B ψ a) (kinkProfile A B ψ b) ⊆
        kinkProfile A B ψ '' Ioo a b :=
      intermediate_value_Ioo hab hcont.continuousOn
    rcases hsub ⟨ha, hb⟩ with ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩

/-- For `A < 0`, the range of `kinkProfile A B ψ` is the open interval
`(A · (B + ∫ t, ψ t), A · B)`. -/
theorem range_kinkProfile_of_neg {A : ℝ} (B : ℝ) {ψ : ℝ → ℝ}
    (hA : A < 0) (hψ_pos : ∀ x, 0 < ψ x) (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ) :
    range (kinkProfile A B ψ) = Ioo (A * (B + ∫ t, ψ t)) (A * B) := by
  have hanti : StrictAnti (kinkProfile A B ψ) :=
    strictAnti_kinkProfile B hA hψ_pos hψ_cont hψ_int
  have hcont : Continuous (kinkProfile A B ψ) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_kinkProfile A B hψ_cont hψ_int x).continuousAt
  have hbot := tendsto_kinkProfile_atBot A B hψ_int
  have htop := tendsto_kinkProfile_atTop A B hψ_int
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have hle_top : A * (B + ∫ t, ψ t) ≤ kinkProfile A B ψ (x + 1) :=
      le_of_tendsto htop
        ((eventually_ge_atTop (x + 1)).mono fun _ hs ↦ hanti.antitone hs)
    have hle_bot : kinkProfile A B ψ (x - 1) ≤ A * B :=
      ge_of_tendsto hbot
        ((eventually_le_atBot (x - 1)).mono fun _ hs ↦ hanti.antitone hs)
    exact ⟨lt_of_le_of_lt hle_top (hanti (by linarith)),
      lt_of_lt_of_le (hanti (by linarith)) hle_bot⟩
  · rintro ⟨h1, h2⟩
    rcases (hbot.eventually (Ioi_mem_nhds h2)).exists with ⟨a, ha⟩
    rcases (htop.eventually (Iio_mem_nhds h1)).exists with ⟨b, hb⟩
    have hab : a ≤ b := (hanti.lt_iff_gt.mp (lt_trans hb ha)).le
    have hsub : Ioo (kinkProfile A B ψ b) (kinkProfile A B ψ a) ⊆
        kinkProfile A B ψ '' Ioo a b :=
      intermediate_value_Ioo' hab hcont.continuousOn
    rcases hsub ⟨hb, ha⟩ with ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩

/-- For any `A ≠ 0` and strictly positive continuous integrable `ψ`, the range of
`kinkProfile A B ψ` is an open subset of `ℝ`. -/
theorem isOpen_range_kinkProfile {A : ℝ} (B : ℝ) {ψ : ℝ → ℝ}
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ) :
    IsOpen (range (kinkProfile A B ψ)) := by
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · rw [range_kinkProfile_of_neg B hneg hψ_pos hψ_cont hψ_int]
    exact isOpen_Ioo
  · rw [range_kinkProfile_of_pos B hpos hψ_pos hψ_cont hψ_int]
    exact isOpen_Ioo

/-- Left-inverse identity `kinkInv A B ψ (kinkProfile A B ψ x) = x`. -/
theorem kinkInv_kinkProfile {A : ℝ} (B : ℝ) {ψ : ℝ → ℝ}
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ)
    (x : ℝ) :
    kinkInv A B ψ (kinkProfile A B ψ x) = x :=
  invFun_apply_of_hasDerivAt hA hψ_pos (hasDerivAt_kinkProfile A B hψ_cont hψ_int) x

/-- Right-inverse identity on the range: `kinkProfile A B ψ (kinkInv A B ψ u) = u` whenever `u`
lies in `range (kinkProfile A B ψ)`. -/
theorem kinkProfile_kinkInv (A B : ℝ) {ψ : ℝ → ℝ} {u : ℝ}
    (hu : u ∈ range (kinkProfile A B ψ)) :
    kinkProfile A B ψ (kinkInv A B ψ u) = u :=
  Function.invFun_eq hu

/-- Continuity of `kinkInv A B ψ` at `kinkProfile A B ψ x`. -/
theorem continuousAt_kinkInv {A : ℝ} (B : ℝ) {ψ : ℝ → ℝ}
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ)
    (x : ℝ) :
    ContinuousAt (kinkInv A B ψ) (kinkProfile A B ψ x) :=
  continuousAt_invFun_of_hasDerivAt hA hψ_pos (hasDerivAt_kinkProfile A B hψ_cont hψ_int) x

/-- Derivative of the inverse kink profile `kinkInv A B ψ` at `kinkProfile A B ψ x`. -/
theorem hasDerivAt_kinkInv {A : ℝ} (B : ℝ) {ψ : ℝ → ℝ}
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ)
    (x : ℝ) :
    HasDerivAt (kinkInv A B ψ) (A * ψ x)⁻¹ (kinkProfile A B ψ x) :=
  hasDerivAt_invFun_of_hasDerivAt hA hψ_pos (hasDerivAt_kinkProfile A B hψ_cont hψ_int) x

/-- The integral kink profile `kinkProfile A B ψ` solves the stationary blank-Gordon ODE for the
reconstructed nonlinearity `reconstructedNonlinearity A B ψ`. -/
theorem isStationaryBlankGordon_kinkProfile {A : ℝ} (B : ℝ) {ψ : ℝ → ℝ}
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hψ1 : Differentiable ℝ ψ) (hψ_int : Integrable ψ) :
    IsStationaryBlankGordon (reconstructedNonlinearity A B ψ) (kinkProfile A B ψ) :=
  isStationaryBlankGordon_of_hasDerivAt hA hψ_pos
    (hasDerivAt_kinkProfile A B hψ1.continuous hψ_int) hψ1

/-- Main inverse linearization theorem: for a strictly positive, twice-differentiable, integrable
Schrödinger eigenstate `ψ` of potential `V` and energy `E₀`, and parameters `A ≠ 0` and `B`, the
reconstructed nonlinearity `F = reconstructedNonlinearity A B ψ` has derivative `V(x) - E₀` at
`kinkProfile A B ψ x`. -/
theorem hasDerivAt_reconstructedNonlinearity {V ψ : ℝ → ℝ} {A E₀ : ℝ} (B : ℝ)
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hψ1 : Differentiable ℝ ψ)
    (hψ2 : Differentiable ℝ (deriv ψ)) (hψ_int : Integrable ψ)
    (heig : IsSchrodingerEigenstate V E₀ ψ) (x : ℝ) :
    HasDerivAt (reconstructedNonlinearity A B ψ) (V x - E₀) (kinkProfile A B ψ x) :=
  hasDerivAt_reconstructedNonlinearityOf hA hψ_pos
    (hasDerivAt_kinkProfile A B hψ1.continuous hψ_int) hψ2 heig x

/-- Derivative equality form of `hasDerivAt_reconstructedNonlinearity`. -/
theorem deriv_reconstructedNonlinearity_kinkProfile {V ψ : ℝ → ℝ} {A E₀ : ℝ} (B : ℝ)
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hψ1 : Differentiable ℝ ψ)
    (hψ2 : Differentiable ℝ (deriv ψ)) (hψ_int : Integrable ψ)
    (heig : IsSchrodingerEigenstate V E₀ ψ) (x : ℝ) :
    deriv (reconstructedNonlinearity A B ψ) (kinkProfile A B ψ x) = V x - E₀ :=
  (hasDerivAt_reconstructedNonlinearity B hA hψ_pos hψ1 hψ2 hψ_int heig x).deriv

/-- Full spectral correspondence of the inverse linearization protocol: linearized eigenmodes around
`kinkProfile A B ψ` for `reconstructedNonlinearity A B ψ` with squared frequency `E - E₀` are
precisely the Schrödinger eigenstates of potential `V` and energy `E`. -/
theorem isLinearizedEigenmode_reconstructedNonlinearity_iff {V ψ δu : ℝ → ℝ} {A E E₀ : ℝ} (B : ℝ)
    (hA : A ≠ 0) (hψ_pos : ∀ x, 0 < ψ x) (hψ1 : Differentiable ℝ ψ)
    (hψ2 : Differentiable ℝ (deriv ψ)) (hψ_int : Integrable ψ)
    (heig : IsSchrodingerEigenstate V E₀ ψ) :
    IsLinearizedEigenmode (reconstructedNonlinearity A B ψ) (kinkProfile A B ψ) (E - E₀) δu ↔
      IsSchrodingerEigenstate V E δu :=
  isLinearizedEigenmode_reconstructedNonlinearityOf_iff hA hψ_pos
    (hasDerivAt_kinkProfile A B hψ1.continuous hψ_int) hψ2 heig

/-! ### Affine Transformation Analysis and Counterexamples -/

/-- Repaired affine invariance for the transformation `v(x) = A (u(x) + B)` with `A ≠ 0`: the exact
inverse relation is `u(x) = v(x) / A - B`, and `v` satisfies the stationary blank-Gordon equation
with nonlinearity `w ↦ A · F(w / A - B)` (with no additive `+ B` term) if and only if `u`
satisfies the stationary blank-Gordon equation with nonlinearity `F`. -/
theorem isStationaryBlankGordon_affine_iff {F u : ℝ → ℝ} {A : ℝ} (B : ℝ) (hA : A ≠ 0)
    (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u)) :
    (∀ x, u x = (A * (u x + B)) / A - B) ∧
      (IsStationaryBlankGordon (fun w ↦ A * F (w / A - B)) (fun x ↦ A * (u x + B)) ↔
        IsStationaryBlankGordon F u) := by
  have hinv : ∀ x, u x = (A * (u x + B)) / A - B := by
    intro x
    field_simp [hA]
    ring
  refine ⟨hinv, ?_⟩
  have hd1 : deriv (fun x ↦ A * (u x + B)) = fun x ↦ A * deriv u x := by
    ext x
    have h1 : HasDerivAt (fun s ↦ u s + B) (deriv u x) x :=
      (hu1 x).hasDerivAt.add_const B
    exact (h1.const_mul A).deriv
  have hd2 : ∀ x, deriv (deriv (fun s ↦ A * (u s + B))) x = A * deriv (deriv u) x := by
    intro x
    rw [hd1]
    exact ((hu2 x).hasDerivAt.const_mul A).deriv
  constructor
  · intro hv x
    have hx := hv x
    dsimp only at hx
    rw [hd2 x, ← hinv x] at hx
    exact mul_left_cancel₀ hA hx
  · intro hu x
    dsimp only
    rw [hd2 x, ← hinv x, hu x]

/-- Repaired affine invariance under the alternative convention `v(x) = A u(x) + B` with `A ≠ 0`:
here the inverse is `u(x) = (v(x) - B) / A`, and `v` satisfies the stationary blank-Gordon equation
with nonlinearity `w ↦ A · F((w - B) / A)` (again with no additive `+ B` term) if and only if `u`
satisfies the stationary blank-Gordon equation with nonlinearity `F`. -/
theorem isStationaryBlankGordon_affine_add_iff {F u : ℝ → ℝ} {A : ℝ} (B : ℝ) (hA : A ≠ 0)
    (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u)) :
    (∀ x, u x = (A * u x + B - B) / A) ∧
      (IsStationaryBlankGordon (fun w ↦ A * F ((w - B) / A)) (fun x ↦ A * u x + B) ↔
        IsStationaryBlankGordon F u) := by
  have hinv : ∀ x, u x = (A * u x + B - B) / A := by
    intro x
    field_simp [hA]
    ring
  refine ⟨hinv, ?_⟩
  have hd1 : deriv (fun x ↦ A * u x + B) = fun x ↦ A * deriv u x := by
    ext x
    have h1 : HasDerivAt (fun s ↦ A * u s) (A * deriv u x) x := (hu1 x).hasDerivAt.const_mul A
    exact (h1.add_const B).deriv
  have hd2 : ∀ x, deriv (deriv (fun s ↦ A * u s + B)) x = A * deriv (deriv u) x := by
    intro x
    rw [hd1]
    exact ((hu2 x).hasDerivAt.const_mul A).deriv
  constructor
  · intro hv x
    have hx := hv x
    dsimp only at hx
    rw [hd2 x, ← hinv x] at hx
    exact mul_left_cancel₀ hA hx
  · intro hu x
    dsimp only
    rw [hd2 x, ← hinv x, hu x]

private lemma hasDerivAt_tanh_eq (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h1 : HasDerivAt Real.tanh ((Real.cosh x ^ 2)⁻¹) x := by
    have hquot : HasDerivAt (fun s ↦ Real.sinh s / Real.cosh s)
        ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
      (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) hne
    have hfun : (fun s ↦ Real.sinh s / Real.cosh s) = Real.tanh := by
      ext s
      exact (Real.tanh_eq_sinh_div_cosh s).symm
    rw [hfun] at hquot
    convert hquot using 1
    have hcs := Real.cosh_sq_sub_sinh_sq x
    field_simp [hne]
    linarith
  convert h1 using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcs := Real.cosh_sq_sub_sinh_sq x
  field_simp [hne]
  linarith

/-- The hyperbolic tangent `u(x) = tanh(x)` is a stationary blank-Gordon solution for the `ϕ⁴`
nonlinearity `F(u) = -2 u + 2 u^3`. -/
theorem isStationaryBlankGordon_tanh :
    IsStationaryBlankGordon (fun w ↦ -2 * w + 2 * w ^ 3) Real.tanh := by
  intro x
  have hd1 : deriv Real.tanh = fun s ↦ 1 - Real.tanh s ^ 2 :=
    funext fun s ↦ (hasDerivAt_tanh_eq s).deriv
  rw [hd1]
  have hpow : HasDerivAt (fun s ↦ Real.tanh s ^ 2)
      ((2 : ℕ) * Real.tanh x ^ (2 - 1) * (1 - Real.tanh x ^ 2)) x :=
    (hasDerivAt_tanh_eq x).pow 2
  have hsub : HasDerivAt (fun s ↦ 1 - Real.tanh s ^ 2)
      (0 - (2 : ℕ) * Real.tanh x ^ (2 - 1) * (1 - Real.tanh x ^ 2)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub hpow
  rw [hsub.deriv]
  norm_num
  ring

/-- Counterexample to the printed inverse relation `u(x) = (v(x) - B) / A` for
`v(x) = A (u(x) + B)`: on the stationary `ϕ⁴` kink `u(x) = tanh(x)` with `A = 2` and `B = 1`,
`u(0) = 0` whereas `(v(0) - B) / A = 1 / 2`. -/
theorem affine_inverse_formula_counterexample :
    let u : ℝ → ℝ := Real.tanh
    let F : ℝ → ℝ := fun w ↦ -2 * w + 2 * w ^ 3
    let A : ℝ := 2
    let B : ℝ := 1
    let v : ℝ → ℝ := fun x ↦ A * (u x + B)
    IsStationaryBlankGordon F u ∧ u 0 ≠ (v 0 - B) / A := by
  refine ⟨isStationaryBlankGordon_tanh, ?_⟩
  simp only [Real.tanh_zero]
  norm_num

/-- Counterexample to the printed affine nonlinearity formula `v''(x) = A F((v(x) - B) / A) + B`
for `v(x) = A (u(x) + B)`: on the stationary `ϕ⁴` kink `u(x) = tanh(x)` with `A = 1` and `B = 1`
(where `(v - B) / A = v / A - B` agrees with the exact inverse), `v''(0) = 0` whereas
`A F((v(0) - B) / A) + B = 1`. -/
theorem affine_nonlinearity_formula_counterexample :
    let u : ℝ → ℝ := Real.tanh
    let F : ℝ → ℝ := fun w ↦ -2 * w + 2 * w ^ 3
    let A : ℝ := 1
    let B : ℝ := 1
    let v : ℝ → ℝ := fun x ↦ A * (u x + B)
    IsStationaryBlankGordon F u ∧
      deriv (deriv v) 0 ≠ A * F ((v 0 - B) / A) + B := by
  refine ⟨isStationaryBlankGordon_tanh, ?_⟩
  have hv_eq : (fun x ↦ (1 : ℝ) * (Real.tanh x + 1)) = fun x ↦ Real.tanh x + 1 := by
    ext x; ring
  have hd1 : deriv (fun x ↦ Real.tanh x + 1) = deriv Real.tanh := by
    ext x
    exact ((hasDerivAt_tanh_eq x).add_const (1 : ℝ)).deriv.trans (hasDerivAt_tanh_eq x).deriv.symm
  have hd2 : deriv (deriv (fun x ↦ (1 : ℝ) * (Real.tanh x + 1))) 0 = 0 := by
    rw [hv_eq, hd1, isStationaryBlankGordon_tanh 0]
    simp
  rw [hd2]
  simp only [Real.tanh_zero]
  norm_num

/-- Scaled counterexample (`A = 2`, `B = 1`) on the stationary `ϕ⁴` kink `u(x) = tanh(x)` showing
that `v''(0)` differs from `A F((v(0) - B) / A) + B` as well as from `A F(v(0) / A - B) + B`. -/
theorem affine_nonlinearity_formula_counterexample_scale :
    let u : ℝ → ℝ := Real.tanh
    let F : ℝ → ℝ := fun w ↦ -2 * w + 2 * w ^ 3
    let A : ℝ := 2
    let B : ℝ := 1
    let v : ℝ → ℝ := fun x ↦ A * (u x + B)
    IsStationaryBlankGordon F u ∧
      deriv (deriv v) 0 ≠ A * F ((v 0 - B) / A) + B ∧
      deriv (deriv v) 0 ≠ A * F (v 0 / A - B) + B := by
  have hu1 : Differentiable ℝ Real.tanh := fun x ↦ (hasDerivAt_tanh_eq x).differentiableAt
  have hd1 : deriv Real.tanh = fun s ↦ 1 - Real.tanh s ^ 2 :=
    funext fun s ↦ (hasDerivAt_tanh_eq s).deriv
  have hu2 : Differentiable ℝ (deriv Real.tanh) := by
    rw [hd1]
    intro x
    exact ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_tanh_eq x).pow 2)).differentiableAt
  have haff := (isStationaryBlankGordon_affine_iff (F := fun w ↦ -2 * w + 2 * w ^ 3)
    (u := Real.tanh) (A := 2) 1 (by norm_num) hu1 hu2).2.mpr isStationaryBlankGordon_tanh
  have hd2 : deriv (deriv (fun x ↦ (2 : ℝ) * (Real.tanh x + 1))) 0 = 0 := by
    rw [haff 0]
    simp only [Real.tanh_zero]
    norm_num
  refine ⟨isStationaryBlankGordon_tanh, ?_, ?_⟩ <;> (rw [hd2]; simp only [Real.tanh_zero]; norm_num)

end

end Papers.arxiv_2407_05215.InverseLinearization
