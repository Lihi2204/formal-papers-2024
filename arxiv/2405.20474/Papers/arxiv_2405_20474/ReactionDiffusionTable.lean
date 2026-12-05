module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, "Principle of
   structural analogy of solutions and its application to nonlinear PDEs and delay PDEs",
   arXiv:2405.20474 (v1), https://arxiv.org/abs/2405.20474v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20474.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exact Generalized and Functional Separable Solutions for Variable-Delay Reaction-Diffusion PDEs

Formalization of all eleven families (nineteen solution branches) of nonlinear reaction-diffusion
partial differential equations with general variable delay `τ(t)` admitting exact generalized
separable, functional separable, and implicit functional separable solutions.

## Main declarations

- `Papers.arxiv_2405_20474.table1_row1_trig`, `table1_row1_exp`, `table1_row1_linear`,
  `table1_row2`, `table1_row3`, `table1_row4_trig`, `table1_row4_exp`:
  separable solutions for semilinear reaction-diffusion equations `u_t = a u_{xx} + ...`.
- `Papers.arxiv_2405_20474.table1_row5`, `table1_row6_trig`, `table1_row6_exp`,
  `table1_row6_gaussian`, `table1_row6_general`:
  multiplicative separable solutions for power-law diffusion `u_t = a (u^k u_x)_x + ...`.
- `Papers.arxiv_2405_20474.table1_row7`, `table1_row8_trig`, `table1_row8_exp`,
  `table1_row8_general`:
  logarithmic and general additive separable solutions for `u_t = a (exp(λ u) u_x)_x + ...`.
- `Papers.arxiv_2405_20474.table1_row9`:
  exponential multiplicative separable solutions for
  `u_t = ((a ln u + b) u_x)_x - c u ln u + u f(ū / u)`.
- `Papers.arxiv_2405_20474.table1_row10`, `table1_row11`:
  implicit functional separable solutions for nonlinear `f'(u)` diffusion equations.

## Source correspondence

- `main.tex` (`arXiv:2405.20474v1`), Section 4, Table 1
  (lines 659–766).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_20474

private lemma iteratedDeriv_two_eq_of_open {Ω : Set ℝ} (hΩ : IsOpen Ω) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Ω, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Ω, HasDerivAt f' (f'' x) x)
    {x : ℝ} (hx : x ∈ Ω) :
    iteratedDeriv 2 f x = f'' x := by
  have heq : deriv f =ᶠ[nhds x] f' := by
    filter_upwards [hΩ.mem_nhds hx] with ξ hξ
    exact (hf ξ hξ).deriv
  have h2 : HasDerivAt (deriv f) (f'' x) x := (hf' x hx).congr_of_eventuallyEq heq
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact h2.deriv

private lemma hasDerivAt_trig_comb (C₁ C₂ β x : ℝ) :
    HasDerivAt (fun ξ ↦ C₁ * Real.cos (β * ξ) + C₂ * Real.sin (β * ξ))
      (-C₁ * β * Real.sin (β * x) + C₂ * β * Real.cos (β * x)) x :=
  ((((hasDerivAt_id' x).const_mul β).cos.const_mul C₁).congr_deriv (by ring)).add
    ((((hasDerivAt_id' x).const_mul β).sin.const_mul C₂).congr_deriv (by ring))

private lemma hasDerivAt_trig_comb_deriv (C₁ C₂ β x : ℝ) :
    HasDerivAt (fun ξ ↦ -C₁ * β * Real.sin (β * ξ) + C₂ * β * Real.cos (β * ξ))
      (-β ^ 2 * (C₁ * Real.cos (β * x) + C₂ * Real.sin (β * x))) x := by
  have h1 : HasDerivAt (fun ξ ↦ -C₁ * β * Real.sin (β * ξ))
      (-C₁ * β ^ 2 * Real.cos (β * x)) x :=
    (((hasDerivAt_id' x).const_mul β).sin.const_mul (-C₁ * β)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun ξ ↦ C₂ * β * Real.cos (β * ξ))
      (-C₂ * β ^ 2 * Real.sin (β * x)) x :=
    (((hasDerivAt_id' x).const_mul β).cos.const_mul (C₂ * β)).congr_deriv (by ring)
  exact (h1.add h2).congr_deriv (by ring)

private lemma hasDerivAt_exp_comb (C₁ C₂ β x : ℝ) :
    HasDerivAt (fun ξ ↦ C₁ * Real.exp (-β * ξ) + C₂ * Real.exp (β * ξ))
      (-C₁ * β * Real.exp (-β * x) + C₂ * β * Real.exp (β * x)) x :=
  ((((hasDerivAt_id' x).const_mul (-β)).exp.const_mul C₁).congr_deriv (by ring)).add
    ((((hasDerivAt_id' x).const_mul β).exp.const_mul C₂).congr_deriv (by ring))

private lemma hasDerivAt_exp_comb_deriv (C₁ C₂ β x : ℝ) :
    HasDerivAt (fun ξ ↦ -C₁ * β * Real.exp (-β * ξ) + C₂ * β * Real.exp (β * ξ))
      (β ^ 2 * (C₁ * Real.exp (-β * x) + C₂ * Real.exp (β * x))) x := by
  have h1 : HasDerivAt (fun ξ ↦ -C₁ * β * Real.exp (-β * ξ))
      (C₁ * β ^ 2 * Real.exp (-β * x)) x :=
    (((hasDerivAt_id' x).const_mul (-β)).exp.const_mul (-C₁ * β)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun ξ ↦ C₂ * β * Real.exp (β * ξ))
      (C₂ * β ^ 2 * Real.exp (β * x)) x :=
    (((hasDerivAt_id' x).const_mul β).exp.const_mul (C₂ * β)).congr_deriv (by ring)
  exact (h1.add h2).congr_deriv (by ring)

private lemma hasDerivAt_quad (A B C x : ℝ) :
    HasDerivAt (fun ξ ↦ A * ξ ^ 2 + B * ξ + C) (2 * A * x + B) x := by
  have h1 : HasDerivAt (fun ξ ↦ A * ξ ^ 2) (2 * A * x) x := by
    convert ((hasDerivAt_id' x).pow 2).const_mul A using 1
    simp only [Nat.cast_ofNat]
    ring
  have h2 : HasDerivAt (fun ξ ↦ B * ξ) B x :=
    ((hasDerivAt_id' x).const_mul B).congr_deriv (by ring)
  exact (h1.add h2).add_const C

private lemma hasDerivAt_quad_deriv (A B x : ℝ) :
    HasDerivAt (fun ξ ↦ 2 * A * ξ + B) (2 * A) x :=
  (((hasDerivAt_id' x).const_mul (2 * A)).add_const B).congr_deriv (by ring)

private lemma mul_f_div_self (c r s : ℝ) (f : ℝ → ℝ) :
    c * s * f ((c * r) / (c * s)) = c * (s * f (r / s)) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [mul_div_mul_left r s hc]
    ring

private lemma hasDerivAt_implicit_x {Ωx : Set ℝ} (hΩx : IsOpen Ωx) {f f' W : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {x t W' : ℝ} (hx : x ∈ Ωx) (hf : ∀ z, HasDerivAt f (f' z) z)
    (hu : DifferentiableAt ℝ (fun ξ ↦ u ξ t) x) (hW : HasDerivAt W W' x)
    (himpl : ∀ ξ ∈ Ωx, f (u ξ t) = W ξ) :
    f' (u x t) * deriv (fun ξ ↦ u ξ t) x = W' := by
  have h1 : HasDerivAt (fun ξ ↦ f (u ξ t)) (f' (u x t) * deriv (fun ξ ↦ u ξ t) x) x :=
    (hf (u x t)).comp x hu.hasDerivAt
  have heq : (fun ξ ↦ f (u ξ t)) =ᶠ[nhds x] W := by
    filter_upwards [hΩx.mem_nhds hx] with ξ hξ
    exact himpl ξ hξ
  exact h1.unique (hW.congr_of_eventuallyEq heq)

private lemma hasDerivAt_implicit_t {Ωt : Set ℝ} (hΩt : IsOpen Ωt) {f f' W : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {x t W' : ℝ} (ht : t ∈ Ωt) (hf : ∀ z, HasDerivAt f (f' z) z)
    (hf'_ne : f' (u x t) ≠ 0) (hu : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hW : HasDerivAt W W' t) (himpl : ∀ s ∈ Ωt, f (u x s) = W s) :
    HasDerivAt (fun s ↦ u x s) (W' / f' (u x t)) t := by
  have h1 : HasDerivAt (fun s ↦ f (u x s)) (f' (u x t) * deriv (fun s ↦ u x s) t) t :=
    (hf (u x t)).comp t hu.hasDerivAt
  have heq : (fun s ↦ f (u x s)) =ᶠ[nhds t] W := by
    filter_upwards [hΩt.mem_nhds ht] with s hs
    exact himpl s hs
  have hmul : f' (u x t) * deriv (fun s ↦ u x s) t = W' :=
    h1.unique (hW.congr_of_eventuallyEq heq)
  have hdiv : deriv (fun s ↦ u x s) t = W' / f' (u x t) :=
    eq_div_of_mul_eq hf'_ne ((mul_comm (f' (u x t)) (deriv (fun s ↦ u x s) t)).symm.trans hmul)
  exact hdiv ▸ hu.hasDerivAt

/-- Trigonometric multiplicative separable solution for `u_t = a u_{xx} + u f(ū / u)`. -/
theorem table1_row1_trig {a β C₁ C₂ : ℝ} {f τ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (hu : ∀ x t, u x t = (C₁ * Real.cos (β * x) + C₂ * Real.sin (β * x)) * ψ t)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (-a * β ^ 2 * ψ t + ψ t * f (ψ (t - τ t) / ψ t)) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * iteratedDeriv 2 (fun ξ ↦ u ξ t) x + u x t * f (u x (t - τ t) / u x t)) t := by
  intro x _ t ht
  set φ : ℝ → ℝ := fun ξ ↦ C₁ * Real.cos (β * ξ) + C₂ * Real.sin (β * ξ)
  have hu_eq : (fun s ↦ u x s) = (fun s ↦ φ x * ψ s) := by ext s; exact hu x s
  have hxx : iteratedDeriv 2 (fun ξ ↦ u ξ t) x = -β ^ 2 * φ x * ψ t := by
    have hux : (fun ξ ↦ u ξ t) = (fun ξ ↦ φ ξ * ψ t) := by ext ξ; exact hu ξ t
    rw [hux, iteratedDeriv_two_eq_of_open isOpen_univ
      (fun ξ _ ↦ (hasDerivAt_trig_comb C₁ C₂ β ξ).mul_const (ψ t))
      (fun ξ _ ↦ (hasDerivAt_trig_comb_deriv C₁ C₂ β ξ).mul_const (ψ t))
      (Set.mem_univ x)]
  rw [hu_eq, hxx, hu x t, hu x (t - τ t), mul_f_div_self]
  convert (hψ t ht).const_mul (φ x) using 1
  ring

/-- Exponential multiplicative separable solution for `u_t = a u_{xx} + u f(ū / u)`. -/
theorem table1_row1_exp {a β C₁ C₂ : ℝ} {f τ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (hu : ∀ x t, u x t = (C₁ * Real.exp (-β * x) + C₂ * Real.exp (β * x)) * ψ t)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (a * β ^ 2 * ψ t + ψ t * f (ψ (t - τ t) / ψ t)) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * iteratedDeriv 2 (fun ξ ↦ u ξ t) x + u x t * f (u x (t - τ t) / u x t)) t := by
  intro x _ t ht
  set φ : ℝ → ℝ := fun ξ ↦ C₁ * Real.exp (-β * ξ) + C₂ * Real.exp (β * ξ)
  have hu_eq : (fun s ↦ u x s) = (fun s ↦ φ x * ψ s) := by ext s; exact hu x s
  have hxx : iteratedDeriv 2 (fun ξ ↦ u ξ t) x = β ^ 2 * φ x * ψ t := by
    have hux : (fun ξ ↦ u ξ t) = (fun ξ ↦ φ ξ * ψ t) := by ext ξ; exact hu ξ t
    rw [hux, iteratedDeriv_two_eq_of_open isOpen_univ
      (fun ξ _ ↦ (hasDerivAt_exp_comb C₁ C₂ β ξ).mul_const (ψ t))
      (fun ξ _ ↦ (hasDerivAt_exp_comb_deriv C₁ C₂ β ξ).mul_const (ψ t))
      (Set.mem_univ x)]
  rw [hu_eq, hxx, hu x t, hu x (t - τ t), mul_f_div_self]
  convert (hψ t ht).const_mul (φ x) using 1
  ring

/-- Linear-in-space multiplicative separable solution for `u_t = a u_{xx} + u f(ū / u)`. -/
theorem table1_row1_linear {a C₁ C₂ : ℝ} {f τ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (hu : ∀ x t, u x t = (C₁ * x + C₂) * ψ t)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (ψ t * f (ψ (t - τ t) / ψ t)) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * iteratedDeriv 2 (fun ξ ↦ u ξ t) x + u x t * f (u x (t - τ t) / u x t)) t := by
  intro x _ t ht
  have hu_eq : (fun s ↦ u x s) = (fun s ↦ (C₁ * x + C₂) * ψ s) := by ext s; exact hu x s
  have hxx : iteratedDeriv 2 (fun ξ ↦ u ξ t) x = 0 := by
    have hux : (fun ξ ↦ u ξ t) = (fun ξ ↦ (0 * ξ ^ 2 + C₁ * ξ + C₂) * ψ t) := by
      ext ξ; rw [hu]; ring
    rw [hux, iteratedDeriv_two_eq_of_open isOpen_univ
      (fun ξ _ ↦ (hasDerivAt_quad 0 C₁ C₂ ξ).mul_const (ψ t))
      (fun ξ _ ↦ (hasDerivAt_quad_deriv 0 C₁ ξ).mul_const (ψ t))
      (Set.mem_univ x)]
    ring
  rw [hu_eq, hxx, hu x t, hu x (t - τ t), mul_f_div_self]
  convert (hψ t ht).const_mul (C₁ * x + C₂) using 1
  ring

/-- Multiplicative separable solution for `u_t = a u_{xx} + b u ln u + u f(ū / u)`. -/
theorem table1_row2 {a b C₁ : ℝ} {f τ φ φ' φ'' ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (hΩx : IsOpen Ωx) (hu : ∀ x t, u x t = φ x * ψ t)
    (hφ_pos : ∀ x ∈ Ωx, 0 < φ x) (hψ_pos : ∀ t ∈ Ωt, 0 < ψ t)
    (hφ' : ∀ x ∈ Ωx, HasDerivAt φ (φ' x) x) (hφ'' : ∀ x ∈ Ωx, HasDerivAt φ' (φ'' x) x)
    (hφ_ode : ∀ x ∈ Ωx, a * φ'' x = C₁ * φ x - b * φ x * Real.log (φ x))
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ
      (C₁ * ψ t + b * ψ t * Real.log (ψ t) + ψ t * f (ψ (t - τ t) / ψ t)) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * iteratedDeriv 2 (fun ξ ↦ u ξ t) x + b * u x t * Real.log (u x t) +
          u x t * f (u x (t - τ t) / u x t)) t := by
  intro x hx t ht
  have hu_eq : (fun s ↦ u x s) = (fun s ↦ φ x * ψ s) := by ext s; exact hu x s
  have hxx : iteratedDeriv 2 (fun ξ ↦ u ξ t) x = φ'' x * ψ t := by
    have hux : (fun ξ ↦ u ξ t) = (fun ξ ↦ φ ξ * ψ t) := by ext ξ; exact hu ξ t
    rw [hux]
    exact iteratedDeriv_two_eq_of_open hΩx
      (fun ξ hξ ↦ (hφ' ξ hξ).mul_const (ψ t))
      (fun ξ hξ ↦ (hφ'' ξ hξ).mul_const (ψ t)) hx
  have hlog : Real.log (φ x * ψ t) = Real.log (φ x) + Real.log (ψ t) :=
    Real.log_mul (ne_of_gt (hφ_pos x hx)) (ne_of_gt (hψ_pos t ht))
  rw [hu_eq, hxx, hu x t, hu x (t - τ t), hlog, mul_f_div_self]
  have hode := hφ_ode x hx
  convert (hψ t ht).const_mul (φ x) using 1
  linear_combination ψ t * hode

/-- Quadratic-in-space additive separable solution for `u_t = a u_{xx} + f(u - ū)`. -/
theorem table1_row3 {a C₁ C₂ : ℝ} {f τ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (hu : ∀ x t, u x t = C₂ * x ^ 2 + C₁ * x + ψ t)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (2 * C₂ * a + f (ψ t - ψ (t - τ t))) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * iteratedDeriv 2 (fun ξ ↦ u ξ t) x + f (u x t - u x (t - τ t))) t := by
  intro x _ t ht
  have hu_eq : (fun s ↦ u x s) = (fun s ↦ C₂ * x ^ 2 + C₁ * x + ψ s) := by ext s; exact hu x s
  have hxx : iteratedDeriv 2 (fun ξ ↦ u ξ t) x = 2 * C₂ := by
    have hux : (fun ξ ↦ u ξ t) = (fun ξ ↦ C₂ * ξ ^ 2 + C₁ * ξ + ψ t) := by ext ξ; exact hu ξ t
    rw [hux]
    exact iteratedDeriv_two_eq_of_open isOpen_univ
      (fun ξ _ ↦ hasDerivAt_quad C₂ C₁ (ψ t) ξ)
      (fun ξ _ ↦ hasDerivAt_quad_deriv C₂ C₁ ξ) (Set.mem_univ x)
  rw [hu_eq, hxx, hu x t, hu x (t - τ t)]
  have hsub :
      (C₂ * x ^ 2 + C₁ * x + ψ t) - (C₂ * x ^ 2 + C₁ * x + ψ (t - τ t)) = ψ t - ψ (t - τ t) := by
    ring
  rw [hsub]
  convert (hψ t ht).const_add (C₂ * x ^ 2 + C₁ * x) using 1
  ring

/-- Trigonometric additive separable solution for `u_t = a u_{xx} + b u + f(u - ū)`. -/
theorem table1_row4_trig {a b C₁ C₂ : ℝ} {f τ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (ha : a ≠ 0) (hba : 0 ≤ b / a)
    (hu : ∀ x t,
      u x t = C₁ * Real.cos (Real.sqrt (b / a) * x) + C₂ * Real.sin (Real.sqrt (b / a) * x) + ψ t)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (b * ψ t + f (ψ t - ψ (t - τ t))) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * iteratedDeriv 2 (fun ξ ↦ u ξ t) x + b * u x t + f (u x t - u x (t - τ t))) t := by
  intro x _ t ht
  set lam : ℝ := Real.sqrt (b / a)
  set φ : ℝ → ℝ := fun ξ ↦ C₁ * Real.cos (lam * ξ) + C₂ * Real.sin (lam * ξ)
  have hu_eq : (fun s ↦ u x s) = (fun s ↦ φ x + ψ s) := by ext s; exact hu x s
  have hxx : iteratedDeriv 2 (fun ξ ↦ u ξ t) x = -lam ^ 2 * φ x := by
    have hux : (fun ξ ↦ u ξ t) = (fun ξ ↦ φ ξ + ψ t) := by ext ξ; exact hu ξ t
    rw [hux]
    exact iteratedDeriv_two_eq_of_open isOpen_univ
      (fun ξ _ ↦ (hasDerivAt_trig_comb C₁ C₂ lam ξ).add_const (ψ t))
      (fun ξ _ ↦ hasDerivAt_trig_comb_deriv C₁ C₂ lam ξ) (Set.mem_univ x)
  have hlam2 : a * lam ^ 2 = b := by
    rw [Real.sq_sqrt hba, mul_div_cancel₀ b ha]
  rw [hu_eq, hxx, hu x t, hu x (t - τ t)]
  have hsub : (φ x + ψ t) - (φ x + ψ (t - τ t)) = ψ t - ψ (t - τ t) := by ring
  rw [hsub]
  convert (hψ t ht).const_add (φ x) using 1
  linear_combination -(φ x) * hlam2

/-- Exponential additive separable solution for `u_t = a u_{xx} + b u + f(u - ū)`. -/
theorem table1_row4_exp {a b C₁ C₂ : ℝ} {f τ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (ha : a ≠ 0) (hba : 0 ≤ -b / a)
    (hu : ∀ x t,
      u x t =
        C₁ * Real.exp (-Real.sqrt (-b / a) * x) + C₂ * Real.exp (Real.sqrt (-b / a) * x) + ψ t)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (b * ψ t + f (ψ t - ψ (t - τ t))) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * iteratedDeriv 2 (fun ξ ↦ u ξ t) x + b * u x t + f (u x t - u x (t - τ t))) t := by
  intro x _ t ht
  set lam : ℝ := Real.sqrt (-b / a)
  set φ : ℝ → ℝ := fun ξ ↦ C₁ * Real.exp (-lam * ξ) + C₂ * Real.exp (lam * ξ)
  have hu_eq : (fun s ↦ u x s) = (fun s ↦ φ x + ψ s) := by ext s; exact hu x s
  have hxx : iteratedDeriv 2 (fun ξ ↦ u ξ t) x = lam ^ 2 * φ x := by
    have hux : (fun ξ ↦ u ξ t) = (fun ξ ↦ φ ξ + ψ t) := by ext ξ; exact hu ξ t
    rw [hux]
    exact iteratedDeriv_two_eq_of_open isOpen_univ
      (fun ξ _ ↦ (hasDerivAt_exp_comb C₁ C₂ lam ξ).add_const (ψ t))
      (fun ξ _ ↦ hasDerivAt_exp_comb_deriv C₁ C₂ lam ξ) (Set.mem_univ x)
  have hlam2 : a * lam ^ 2 = -b := by
    rw [Real.sq_sqrt hba, mul_div_cancel₀ (-b) ha]
  rw [hu_eq, hxx, hu x t, hu x (t - τ t)]
  have hsub : (φ x + ψ t) - (φ x + ψ (t - τ t)) = ψ t - ψ (t - τ t) := by ring
  rw [hsub]
  convert (hψ t ht).const_add (φ x) using 1
  linear_combination (φ x) * hlam2

/-- General multiplicative separable solution for
`u_t = a (u^k u_x)_x + b u^(k + 1) + u f(ū / u)`. -/
theorem table1_row6_general {a b k C₁ : ℝ} {f τ φ φ' φ_flux' ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {Ωx Ωt : Set ℝ} (hΩx : IsOpen Ωx) (hu : ∀ x t, u x t = φ x * ψ t)
    (hφ_pos : ∀ x ∈ Ωx, 0 < φ x) (hψ_pos : ∀ t ∈ Ωt, 0 < ψ t)
    (hφ' : ∀ x ∈ Ωx, HasDerivAt φ (φ' x) x)
    (hφ_flux : ∀ x ∈ Ωx, HasDerivAt (fun ξ ↦ (φ ξ) ^ k * φ' ξ) (φ_flux' x) x)
    (hφ_ode : ∀ x ∈ Ωx, a * φ_flux' x + b * (φ x) ^ (k + 1) = C₁ * φ x)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (C₁ * (ψ t) ^ (k + 1) + ψ t * f (ψ (t - τ t) / ψ t)) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * deriv (fun ξ ↦ (u ξ t) ^ k * deriv (fun ζ ↦ u ζ t) ξ) x +
          b * (u x t) ^ (k + 1) + u x t * f (u x (t - τ t) / u x t)) t := by
  intro x hx t ht
  have hu_eq : (fun s ↦ u x s) = (fun s ↦ φ x * ψ s) := by ext s; exact hu x s
  have hflux_eq :
      (fun ξ ↦ (u ξ t) ^ k * deriv (fun ζ ↦ u ζ t) ξ) =ᶠ[nhds x]
        (fun ξ ↦ ((φ ξ) ^ k * φ' ξ) * (ψ t) ^ (k + 1)) := by
    filter_upwards [hΩx.mem_nhds hx] with ξ hξ
    have hd : deriv (fun ζ ↦ u ζ t) ξ = φ' ξ * ψ t := by
      have hux : (fun ζ ↦ u ζ t) = (fun ζ ↦ φ ζ * ψ t) := by ext ζ; exact hu ζ t
      rw [hux]
      exact ((hφ' ξ hξ).mul_const (ψ t)).deriv
    rw [hu ξ t, hd, Real.mul_rpow (le_of_lt (hφ_pos ξ hξ)) (le_of_lt (hψ_pos t ht)),
      Real.rpow_add_one (ne_of_gt (hψ_pos t ht))]
    ring
  have hflux_deriv :
      deriv (fun ξ ↦ (u ξ t) ^ k * deriv (fun ζ ↦ u ζ t) ξ) x =
        φ_flux' x * (ψ t) ^ (k + 1) :=
    ((hφ_flux x hx).mul_const ((ψ t) ^ (k + 1))).congr_of_eventuallyEq hflux_eq |>.deriv
  rw [hu_eq, hflux_deriv, hu x t, hu x (t - τ t),
    Real.mul_rpow (le_of_lt (hφ_pos x hx)) (le_of_lt (hψ_pos t ht)), mul_f_div_self]
  have hode := hφ_ode x hx
  convert (hψ t ht).const_mul (φ x) using 1
  linear_combination (ψ t) ^ (k + 1) * hode

/-- Multiplicative separable solution for `u_t = a (u^k u_x)_x + u f(ū / u)`. -/
theorem table1_row5 {a k C₁ : ℝ} {f τ φ φ' φ_flux' ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {Ωx Ωt : Set ℝ} (hΩx : IsOpen Ωx) (hu : ∀ x t, u x t = φ x * ψ t)
    (hφ_pos : ∀ x ∈ Ωx, 0 < φ x) (hψ_pos : ∀ t ∈ Ωt, 0 < ψ t)
    (hφ' : ∀ x ∈ Ωx, HasDerivAt φ (φ' x) x)
    (hφ_flux : ∀ x ∈ Ωx, HasDerivAt (fun ξ ↦ (φ ξ) ^ k * φ' ξ) (φ_flux' x) x)
    (hφ_ode : ∀ x ∈ Ωx, a * φ_flux' x = C₁ * φ x)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (C₁ * (ψ t) ^ (k + 1) + ψ t * f (ψ (t - τ t) / ψ t)) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * deriv (fun ξ ↦ (u ξ t) ^ k * deriv (fun ζ ↦ u ζ t) ξ) x +
          u x t * f (u x (t - τ t) / u x t)) t := by
  intro x hx t ht
  have h6 := table1_row6_general (b := 0) hΩx hu hφ_pos hψ_pos hφ' hφ_flux
    (fun ξ hξ ↦ by simpa using hφ_ode ξ hξ) hψ x hx t ht
  simpa using h6

private lemma rpow_flux_cancel {k w w' : ℝ} (hk : k + 1 ≠ 0) (hw : 0 < w) :
    (w ^ (1 / (k + 1))) ^ k * ((1 / (k + 1)) * w ^ (1 / (k + 1) - 1) * w') =
      (1 / (k + 1)) * w' := by
  rw [← Real.rpow_mul (le_of_lt hw)]
  have h1 :
      w ^ (1 / (k + 1) * k) * ((1 / (k + 1)) * w ^ (1 / (k + 1) - 1) * w') =
        (1 / (k + 1)) * (w ^ (1 / (k + 1) * k) * w ^ (1 / (k + 1) - 1)) * w' := by ring
  rw [h1, ← Real.rpow_add hw]
  have hexp : 1 / (k + 1) * k + (1 / (k + 1) - 1) = 0 := by
    field_simp
    ring
  rw [hexp, Real.rpow_zero, mul_one]

/-- Trigonometric multiplicative separable solution for
`u_t = a (u^k u_x)_x + b u^(k + 1) + u f(ū / u)`. -/
theorem table1_row6_trig {a b k C₁ C₂ : ℝ} {f τ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (hΩx : IsOpen Ωx) (hk : k + 1 ≠ 0) (ha : a ≠ 0) (hba : 0 ≤ b * (k + 1) / a)
    (hw_pos : ∀ x ∈ Ωx,
      0 < C₁ * Real.cos (Real.sqrt (b * (k + 1) / a) * x) +
        C₂ * Real.sin (Real.sqrt (b * (k + 1) / a) * x))
    (hψ_pos : ∀ t ∈ Ωt, 0 < ψ t)
    (hu : ∀ x t,
      u x t =
        (C₁ * Real.cos (Real.sqrt (b * (k + 1) / a) * x) +
          C₂ * Real.sin (Real.sqrt (b * (k + 1) / a) * x)) ^ (1 / (k + 1)) * ψ t)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (ψ t * f (ψ (t - τ t) / ψ t)) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * deriv (fun ξ ↦ (u ξ t) ^ k * deriv (fun ζ ↦ u ζ t) ξ) x +
          b * (u x t) ^ (k + 1) + u x t * f (u x (t - τ t) / u x t)) t := by
  set β : ℝ := Real.sqrt (b * (k + 1) / a)
  set w : ℝ → ℝ := fun ξ ↦ C₁ * Real.cos (β * ξ) + C₂ * Real.sin (β * ξ)
  set w' : ℝ → ℝ := fun ξ ↦ -C₁ * β * Real.sin (β * ξ) + C₂ * β * Real.cos (β * ξ)
  set φ : ℝ → ℝ := fun ξ ↦ (w ξ) ^ (1 / (k + 1))
  set φ' : ℝ → ℝ := fun ξ ↦ (1 / (k + 1)) * (w ξ) ^ (1 / (k + 1) - 1) * w' ξ
  set φ_flux' : ℝ → ℝ := fun ξ ↦ (1 / (k + 1)) * (-β ^ 2 * w ξ)
  refine table1_row6_general (C₁ := 0) (φ' := φ') (φ_flux' := φ_flux') hΩx hu
    (fun ξ hξ ↦ Real.rpow_pos_of_pos (hw_pos ξ hξ) _) hψ_pos
    (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_) (fun ξ _ ↦ ?_)
    (fun t ht ↦ by simpa using hψ t ht)
  · exact ((hasDerivAt_trig_comb C₁ C₂ β ξ).rpow_const
      (Or.inl (ne_of_gt (hw_pos ξ hξ)))).congr_deriv (by ring)
  · have heq : (fun ζ ↦ (φ ζ) ^ k * φ' ζ) =ᶠ[nhds ξ] (fun ζ ↦ (1 / (k + 1)) * w' ζ) := by
      filter_upwards [hΩx.mem_nhds hξ] with ζ hζ
      exact rpow_flux_cancel hk (hw_pos ζ hζ)
    exact ((hasDerivAt_trig_comb_deriv C₁ C₂ β ξ).const_mul (1 / (k + 1))).congr_of_eventuallyEq
      heq
  · dsimp [φ_flux', φ]
    rw [← Real.rpow_mul (le_of_lt (hw_pos ξ ‹ξ ∈ Ωx›)), one_div_mul_cancel hk, Real.rpow_one]
    have hβ2 : β ^ 2 = b * (k + 1) / a := Real.sq_sqrt hba
    rw [hβ2]
    field_simp
    ring

/-- Exponential multiplicative separable solution for
`u_t = a (u^k u_x)_x + b u^(k + 1) + u f(ū / u)`. -/
theorem table1_row6_exp {a b k C₁ C₂ : ℝ} {f τ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (hΩx : IsOpen Ωx) (hk : k + 1 ≠ 0) (ha : a ≠ 0) (hba : 0 ≤ -b * (k + 1) / a)
    (hw_pos : ∀ x ∈ Ωx,
      0 < C₁ * Real.exp (-Real.sqrt (-b * (k + 1) / a) * x) +
        C₂ * Real.exp (Real.sqrt (-b * (k + 1) / a) * x))
    (hψ_pos : ∀ t ∈ Ωt, 0 < ψ t)
    (hu : ∀ x t,
      u x t =
        (C₁ * Real.exp (-Real.sqrt (-b * (k + 1) / a) * x) +
          C₂ * Real.exp (Real.sqrt (-b * (k + 1) / a) * x)) ^ (1 / (k + 1)) * ψ t)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (ψ t * f (ψ (t - τ t) / ψ t)) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * deriv (fun ξ ↦ (u ξ t) ^ k * deriv (fun ζ ↦ u ζ t) ξ) x +
          b * (u x t) ^ (k + 1) + u x t * f (u x (t - τ t) / u x t)) t := by
  set β : ℝ := Real.sqrt (-b * (k + 1) / a)
  set w : ℝ → ℝ := fun ξ ↦ C₁ * Real.exp (-β * ξ) + C₂ * Real.exp (β * ξ)
  set w' : ℝ → ℝ := fun ξ ↦ -C₁ * β * Real.exp (-β * ξ) + C₂ * β * Real.exp (β * ξ)
  set φ : ℝ → ℝ := fun ξ ↦ (w ξ) ^ (1 / (k + 1))
  set φ' : ℝ → ℝ := fun ξ ↦ (1 / (k + 1)) * (w ξ) ^ (1 / (k + 1) - 1) * w' ξ
  set φ_flux' : ℝ → ℝ := fun ξ ↦ (1 / (k + 1)) * (β ^ 2 * w ξ)
  refine table1_row6_general (C₁ := 0) (φ' := φ') (φ_flux' := φ_flux') hΩx hu
    (fun ξ hξ ↦ Real.rpow_pos_of_pos (hw_pos ξ hξ) _) hψ_pos
    (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_) (fun ξ _ ↦ ?_)
    (fun t ht ↦ by simpa using hψ t ht)
  · exact ((hasDerivAt_exp_comb C₁ C₂ β ξ).rpow_const
      (Or.inl (ne_of_gt (hw_pos ξ hξ)))).congr_deriv (by ring)
  · have heq : (fun ζ ↦ (φ ζ) ^ k * φ' ζ) =ᶠ[nhds ξ] (fun ζ ↦ (1 / (k + 1)) * w' ζ) := by
      filter_upwards [hΩx.mem_nhds hξ] with ζ hζ
      exact rpow_flux_cancel hk (hw_pos ζ hζ)
    exact ((hasDerivAt_exp_comb_deriv C₁ C₂ β ξ).const_mul (1 / (k + 1))).congr_of_eventuallyEq
      heq
  · dsimp [φ_flux', φ]
    rw [← Real.rpow_mul (le_of_lt (hw_pos ξ ‹ξ ∈ Ωx›)), one_div_mul_cancel hk, Real.rpow_one]
    have hβ2 : β ^ 2 = -b * (k + 1) / a := Real.sq_sqrt hba
    rw [hβ2]
    dsimp [w]
    field_simp
    ring

/-- Gaussian multiplicative separable solution for the critical exponent `k = -1` in
`u_t = a (u^(-1) u_x)_x + b + u f(ū / u)`. -/
theorem table1_row6_gaussian {a b C₁ C₂ : ℝ} {f τ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (ha : a ≠ 0) (hC₁ : 0 < C₁) (hψ_pos : ∀ t ∈ Ωt, 0 < ψ t)
    (hu : ∀ x t, u x t = C₁ * Real.exp (-(b / (2 * a)) * x ^ 2 + C₂ * x) * ψ t)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (ψ t * f (ψ (t - τ t) / ψ t)) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * deriv (fun ξ ↦ (u ξ t) ^ (-1 : ℝ) * deriv (fun ζ ↦ u ζ t) ξ) x +
          b * (u x t) ^ ((-1 : ℝ) + 1) + u x t * f (u x (t - τ t) / u x t)) t := by
  intro x _ t ht
  set φ : ℝ → ℝ := fun ξ ↦ C₁ * Real.exp (-(b / (2 * a)) * ξ ^ 2 + C₂ * ξ)
  set φ' : ℝ → ℝ := fun ξ ↦ φ ξ * (-(b / a) * ξ + C₂)
  have hφ_pos : ∀ ξ : ℝ, 0 < φ ξ := fun ξ ↦ mul_pos hC₁ (Real.exp_pos _)
  refine table1_row6_general (C₁ := 0) (φ' := φ') (φ_flux' := fun _ ↦ -(b / a))
    isOpen_univ hu (fun ξ _ ↦ hφ_pos ξ) hψ_pos
    (fun ξ _ ↦ ?_) (fun ξ _ ↦ ?_) (fun ξ _ ↦ ?_)
    (fun s hs ↦ by simpa using hψ s hs) x (Set.mem_univ x) t ht
  · have hq : HasDerivAt (fun ζ ↦ -(b / (2 * a)) * ζ ^ 2 + C₂ * ζ)
        (2 * (-(b / (2 * a))) * ξ + C₂) ξ := by
      simpa using hasDerivAt_quad (-(b / (2 * a))) C₂ 0 ξ
    refine (hq.exp.const_mul C₁).congr_deriv ?_
    dsimp [φ', φ]
    field_simp
  · have heq : (fun ζ ↦ (φ ζ) ^ (-1 : ℝ) * φ' ζ) = (fun ζ ↦ -(b / a) * ζ + C₂) := by
      ext ζ
      rw [Real.rpow_neg_one]
      dsimp [φ']
      rw [inv_mul_cancel_left₀ (ne_of_gt (hφ_pos ζ))]
    rw [heq]
    simpa using ((hasDerivAt_id ξ).const_mul (-(b / a))).add_const C₂
  · norm_num
    field_simp
    ring

/-- Logarithmic-quadratic functional separable solution for
`u_t = a (exp(λ u) u_x)_x + f(u - ū)`. -/
theorem table1_row7 {a lam C₁ C₂ C₃ : ℝ} {f τ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (hΩx : IsOpen Ωx) (hlam : lam ≠ 0)
    (hw_pos : ∀ x ∈ Ωx, 0 < C₁ * lam * x ^ 2 + C₂ * x + C₃)
    (hu : ∀ x t, u x t = (1 / lam) * Real.log (C₁ * lam * x ^ 2 + C₂ * x + C₃) + ψ t)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (2 * a * C₁ * Real.exp (lam * ψ t) + f (ψ t - ψ (t - τ t))) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * deriv (fun ξ ↦ Real.exp (lam * u ξ t) * deriv (fun ζ ↦ u ζ t) ξ) x +
          f (u x t - u x (t - τ t))) t := by
  intro x hx t ht
  set w : ℝ → ℝ := fun ξ ↦ C₁ * lam * ξ ^ 2 + C₂ * ξ + C₃
  set w' : ℝ → ℝ := fun ξ ↦ 2 * C₁ * lam * ξ + C₂
  set φ : ℝ → ℝ := fun ξ ↦ (1 / lam) * Real.log (w ξ)
  have hu_eq : (fun s ↦ u x s) = (fun s ↦ φ x + ψ s) := by ext s; exact hu x s
  have hflux_eq :
      (fun ξ ↦ Real.exp (lam * u ξ t) * deriv (fun ζ ↦ u ζ t) ξ) =ᶠ[nhds x]
        (fun ξ ↦ ((1 / lam) * Real.exp (lam * ψ t)) * (2 * (C₁ * lam) * ξ + C₂)) := by
    filter_upwards [hΩx.mem_nhds hx] with ξ hξ
    have hw_ne : w ξ ≠ 0 := ne_of_gt (hw_pos ξ hξ)
    have hd :
        deriv (fun ζ ↦ u ζ t) ξ =
          (1 / lam) * ((2 * (C₁ * lam) * ξ + C₂) / w ξ) := by
      have hux :
          (fun ζ ↦ u ζ t) =
            (fun ζ ↦ (1 / lam) * Real.log (C₁ * lam * ζ ^ 2 + C₂ * ζ + C₃) + ψ t) := by
        ext ζ; exact hu ζ t
      rw [hux]
      exact ((((hasDerivAt_quad (C₁ * lam) C₂ C₃ ξ).log hw_ne).const_mul
        (1 / lam)).add_const (ψ t)).deriv
    have hexp : Real.exp (lam * u ξ t) = w ξ * Real.exp (lam * ψ t) := by
      rw [hu ξ t]
      have harg : lam * ((1 / lam) * Real.log (w ξ) + ψ t) = Real.log (w ξ) + lam * ψ t := by
        field_simp
      rw [harg, Real.exp_add, Real.exp_log (hw_pos ξ hξ)]
    rw [hd, hexp]
    field_simp
  have hflux_deriv :
      deriv (fun ξ ↦ Real.exp (lam * u ξ t) * deriv (fun ζ ↦ u ζ t) ξ) x =
        2 * C₁ * Real.exp (lam * ψ t) := by
    have hd := ((hasDerivAt_quad_deriv (C₁ * lam) C₂ x).const_mul
      ((1 / lam) * Real.exp (lam * ψ t))).congr_of_eventuallyEq hflux_eq |>.deriv
    rw [hd]
    field_simp
  rw [hu_eq, hflux_deriv, hu x t, hu x (t - τ t)]
  have hsub : (φ x + ψ t) - (φ x + ψ (t - τ t)) = ψ t - ψ (t - τ t) := by ring
  rw [hsub]
  convert (hψ t ht).const_add (φ x) using 1
  ring

/-- General additive separable solution for
`u_t = a (exp(λ u) u_x)_x + b exp(λ u) + f(u - ū)`. -/
theorem table1_row8_general {a b lam C₁ : ℝ} {f τ φ φ' φ_flux' ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {Ωx Ωt : Set ℝ} (hΩx : IsOpen Ωx) (hu : ∀ x t, u x t = φ x + ψ t)
    (hφ' : ∀ x ∈ Ωx, HasDerivAt φ (φ' x) x)
    (hφ_flux : ∀ x ∈ Ωx, HasDerivAt (fun ξ ↦ Real.exp (lam * φ ξ) * φ' ξ) (φ_flux' x) x)
    (hφ_ode : ∀ x ∈ Ωx, a * φ_flux' x + b * Real.exp (lam * φ x) = C₁)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (C₁ * Real.exp (lam * ψ t) + f (ψ t - ψ (t - τ t))) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * deriv (fun ξ ↦ Real.exp (lam * u ξ t) * deriv (fun ζ ↦ u ζ t) ξ) x +
          b * Real.exp (lam * u x t) + f (u x t - u x (t - τ t))) t := by
  intro x hx t ht
  have hu_eq : (fun s ↦ u x s) = (fun s ↦ φ x + ψ s) := by ext s; exact hu x s
  have hflux_eq :
      (fun ξ ↦ Real.exp (lam * u ξ t) * deriv (fun ζ ↦ u ζ t) ξ) =ᶠ[nhds x]
        (fun ξ ↦ (Real.exp (lam * φ ξ) * φ' ξ) * Real.exp (lam * ψ t)) := by
    filter_upwards [hΩx.mem_nhds hx] with ξ hξ
    have hd : deriv (fun ζ ↦ u ζ t) ξ = φ' ξ := by
      have hux : (fun ζ ↦ u ζ t) = (fun ζ ↦ φ ζ + ψ t) := by ext ζ; exact hu ζ t
      rw [hux]
      exact ((hφ' ξ hξ).add_const (ψ t)).deriv
    rw [hu ξ t, hd, mul_add, Real.exp_add]
    ring
  have hflux_deriv :
      deriv (fun ξ ↦ Real.exp (lam * u ξ t) * deriv (fun ζ ↦ u ζ t) ξ) x =
        φ_flux' x * Real.exp (lam * ψ t) :=
    ((hφ_flux x hx).mul_const (Real.exp (lam * ψ t))).congr_of_eventuallyEq hflux_eq |>.deriv
  rw [hu_eq, hflux_deriv, hu x t, hu x (t - τ t), mul_add, Real.exp_add]
  have hsub : (φ x + ψ t) - (φ x + ψ (t - τ t)) = ψ t - ψ (t - τ t) := by ring
  rw [hsub]
  have hode := hφ_ode x hx
  convert (hψ t ht).const_add (φ x) using 1
  linear_combination Real.exp (lam * ψ t) * hode

/-- Trigonometric logarithmic separable solution for
`u_t = a (exp(λ u) u_x)_x + b exp(λ u) + f(u - ū)`. -/
theorem table1_row8_trig {a b lam C₁ C₂ : ℝ} {f τ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (hΩx : IsOpen Ωx) (hlam : lam ≠ 0) (ha : a ≠ 0) (hba : 0 ≤ b * lam / a)
    (hw_pos : ∀ x ∈ Ωx,
      0 < C₁ * Real.cos (Real.sqrt (b * lam / a) * x) +
        C₂ * Real.sin (Real.sqrt (b * lam / a) * x))
    (hu : ∀ x t,
      u x t =
        (1 / lam) * Real.log
          (C₁ * Real.cos (Real.sqrt (b * lam / a) * x) +
            C₂ * Real.sin (Real.sqrt (b * lam / a) * x)) + ψ t)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (f (ψ t - ψ (t - τ t))) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * deriv (fun ξ ↦ Real.exp (lam * u ξ t) * deriv (fun ζ ↦ u ζ t) ξ) x +
          b * Real.exp (lam * u x t) + f (u x t - u x (t - τ t))) t := by
  set β : ℝ := Real.sqrt (b * lam / a)
  set w : ℝ → ℝ := fun ξ ↦ C₁ * Real.cos (β * ξ) + C₂ * Real.sin (β * ξ)
  set w' : ℝ → ℝ := fun ξ ↦ -C₁ * β * Real.sin (β * ξ) + C₂ * β * Real.cos (β * ξ)
  set φ : ℝ → ℝ := fun ξ ↦ (1 / lam) * Real.log (w ξ)
  set φ' : ℝ → ℝ := fun ξ ↦ (1 / lam) * (w' ξ / w ξ)
  set φ_flux' : ℝ → ℝ := fun ξ ↦ (1 / lam) * (-β ^ 2 * w ξ)
  have hexp : ∀ ζ ∈ Ωx, Real.exp (lam * φ ζ) = w ζ := fun ζ hζ ↦ by
    dsimp [φ]
    rw [← mul_assoc, mul_one_div_cancel hlam, one_mul, Real.exp_log (hw_pos ζ hζ)]
  refine table1_row8_general (C₁ := 0) (φ' := φ') (φ_flux' := φ_flux') hΩx hu
    (fun ξ hξ ↦ ((hasDerivAt_trig_comb C₁ C₂ β ξ).log (ne_of_gt (hw_pos ξ hξ))).const_mul (1 / lam))
    (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_) (fun t ht ↦ by simpa using hψ t ht)
  · have heq : (fun ζ ↦ Real.exp (lam * φ ζ) * φ' ζ) =ᶠ[nhds ξ] (fun ζ ↦ (1 / lam) * w' ζ) := by
      filter_upwards [hΩx.mem_nhds hξ] with ζ hζ
      have hw_ne : w ζ ≠ 0 := ne_of_gt (hw_pos ζ hζ)
      rw [hexp ζ hζ]; dsimp [φ']; field_simp
    exact ((hasDerivAt_trig_comb_deriv C₁ C₂ β ξ).const_mul (1 / lam)).congr_of_eventuallyEq heq
  · rw [hexp ξ hξ]; dsimp [φ_flux']
    have hβ2 : β ^ 2 = b * lam / a := Real.sq_sqrt hba
    rw [hβ2]; field_simp; ring

/-- Exponential logarithmic separable solution for
`u_t = a (exp(λ u) u_x)_x + b exp(λ u) + f(u - ū)`. -/
theorem table1_row8_exp {a b lam C₁ C₂ : ℝ} {f τ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (hΩx : IsOpen Ωx) (hlam : lam ≠ 0) (ha : a ≠ 0) (hba : 0 ≤ -b * lam / a)
    (hw_pos : ∀ x ∈ Ωx,
      0 < C₁ * Real.exp (-Real.sqrt (-b * lam / a) * x) +
        C₂ * Real.exp (Real.sqrt (-b * lam / a) * x))
    (hu : ∀ x t,
      u x t =
        (1 / lam) * Real.log
          (C₁ * Real.exp (-Real.sqrt (-b * lam / a) * x) +
            C₂ * Real.exp (Real.sqrt (-b * lam / a) * x)) + ψ t)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (f (ψ t - ψ (t - τ t))) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * deriv (fun ξ ↦ Real.exp (lam * u ξ t) * deriv (fun ζ ↦ u ζ t) ξ) x +
          b * Real.exp (lam * u x t) + f (u x t - u x (t - τ t))) t := by
  set β : ℝ := Real.sqrt (-b * lam / a)
  set w : ℝ → ℝ := fun ξ ↦ C₁ * Real.exp (-β * ξ) + C₂ * Real.exp (β * ξ)
  set w' : ℝ → ℝ := fun ξ ↦ -C₁ * β * Real.exp (-β * ξ) + C₂ * β * Real.exp (β * ξ)
  set φ : ℝ → ℝ := fun ξ ↦ (1 / lam) * Real.log (w ξ)
  set φ' : ℝ → ℝ := fun ξ ↦ (1 / lam) * (w' ξ / w ξ)
  set φ_flux' : ℝ → ℝ := fun ξ ↦ (1 / lam) * (β ^ 2 * w ξ)
  have hexp : ∀ ζ ∈ Ωx, Real.exp (lam * φ ζ) = w ζ := fun ζ hζ ↦ by
    dsimp [φ]
    rw [← mul_assoc, mul_one_div_cancel hlam, one_mul, Real.exp_log (hw_pos ζ hζ)]
  refine table1_row8_general (C₁ := 0) (φ' := φ') (φ_flux' := φ_flux') hΩx hu
    (fun ξ hξ ↦ ((hasDerivAt_exp_comb C₁ C₂ β ξ).log (ne_of_gt (hw_pos ξ hξ))).const_mul (1 / lam))
    (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_) (fun t ht ↦ by simpa using hψ t ht)
  · have heq : (fun ζ ↦ Real.exp (lam * φ ζ) * φ' ζ) =ᶠ[nhds ξ] (fun ζ ↦ (1 / lam) * w' ζ) := by
      filter_upwards [hΩx.mem_nhds hξ] with ζ hζ
      have hw_ne : w ζ ≠ 0 := ne_of_gt (hw_pos ζ hζ)
      rw [hexp ζ hζ]; dsimp [φ']; field_simp
    exact ((hasDerivAt_exp_comb_deriv C₁ C₂ β ξ).const_mul (1 / lam)).congr_of_eventuallyEq heq
  · rw [hexp ξ hξ]; dsimp [φ_flux']
    have hβ2 : β ^ 2 = -b * lam / a := Real.sq_sqrt hba
    rw [hβ2]; field_simp; ring

/-- Exponential multiplicative separable solution for
`u_t = ((a ln u + b) u_x)_x - c u ln u + u f(ū / u)`. -/
theorem table1_row9 {a b c σ : ℝ} {f τ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (ha : a ≠ 0) (hca : 0 ≤ c / a) (hσ : σ ^ 2 = 1) (hψ_pos : ∀ t ∈ Ωt, 0 < ψ t)
    (hu : ∀ x t, u x t = Real.exp (σ * Real.sqrt (c / a) * x) * ψ t)
    (hψ : ∀ t ∈ Ωt,
      HasDerivAt ψ (Real.sqrt (c / a) ^ 2 * (a + b) * ψ t + ψ t * f (ψ (t - τ t) / ψ t)) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (deriv (fun ξ ↦ (a * Real.log (u ξ t) + b) * deriv (fun ζ ↦ u ζ t) ξ) x -
          c * u x t * Real.log (u x t) + u x t * f (u x (t - τ t) / u x t)) t := by
  intro x _ t ht
  set lam : ℝ := Real.sqrt (c / a)
  set E : ℝ → ℝ := fun ξ ↦ Real.exp (σ * lam * ξ)
  have hu_eq : (fun s ↦ u x s) = (fun s ↦ E x * ψ s) := by ext s; exact hu x s
  have hE_deriv : ∀ ξ : ℝ, HasDerivAt E (E ξ * (σ * lam)) ξ := fun ξ ↦ by
    simpa [E] using ((hasDerivAt_id ξ).const_mul (σ * lam)).exp
  have hlog_u : ∀ ξ : ℝ, Real.log (u ξ t) = σ * lam * ξ + Real.log (ψ t) := by
    intro ξ
    rw [hu ξ t, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (hψ_pos t ht)), Real.log_exp]
  have hux_eq : ∀ ξ : ℝ, deriv (fun ζ ↦ u ζ t) ξ = σ * lam * E ξ * ψ t := by
    intro ξ
    have hux : (fun ζ ↦ u ζ t) = (fun ζ ↦ E ζ * ψ t) := by ext ζ; exact hu ζ t
    rw [hux, ((hE_deriv ξ).mul_const (ψ t)).deriv]
    ring
  have hflux_eq :
      (fun ξ ↦ (a * Real.log (u ξ t) + b) * deriv (fun ζ ↦ u ζ t) ξ) =
        (fun ξ ↦ (a * (σ * lam * ξ + Real.log (ψ t)) + b) * (σ * lam * E ξ * ψ t)) := by
    ext ξ; rw [hlog_u ξ, hux_eq ξ]
  have hflux_deriv :
      deriv (fun ξ ↦ (a * Real.log (u ξ t) + b) * deriv (fun ζ ↦ u ζ t) ξ) x =
        σ ^ 2 * lam ^ 2 * E x * ψ t * (a + a * (σ * lam * x + Real.log (ψ t)) + b) := by
    rw [hflux_eq]
    have h0 : HasDerivAt (fun ξ ↦ σ * lam * ξ + Real.log (ψ t)) (σ * lam) x := by
      simpa using ((hasDerivAt_id x).const_mul (σ * lam)).add_const (Real.log (ψ t))
    have h1 : HasDerivAt (fun ξ ↦ a * (σ * lam * ξ + Real.log (ψ t)) + b) (a * σ * lam) x :=
      ((h0.const_mul a).add_const b).congr_deriv (by ring)
    have h2 : HasDerivAt (fun ξ ↦ σ * lam * E ξ * ψ t) (σ ^ 2 * lam ^ 2 * E x * ψ t) x :=
      (((hE_deriv x).const_mul (σ * lam)).mul_const (ψ t)).congr_deriv (by ring)
    exact (h1.mul h2).deriv.trans (by ring)
  rw [hu_eq, hflux_deriv, hlog_u x, hu x t, hu x (t - τ t), mul_f_div_self]
  have hlam2 : a * lam ^ 2 = c := by
    rw [Real.sq_sqrt hca, mul_div_cancel₀ c ha]
  convert (hψ t ht).const_mul (E x) using 1
  linear_combination E x * ψ t * (σ * lam * x + Real.log (ψ t)) * (σ ^ 2 * hlam2 + c * hσ) +
    E x * ψ t * (a + b) * lam ^ 2 * hσ

/-- Implicit functional separable solution for
`u_t = a (f'(u) u_x)_x + b + (1 / f'(u)) g(f(u) - f(ū))`. -/
theorem table1_row10 {a b C₁ C₂ : ℝ} {f f' g τ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (hΩx : IsOpen Ωx) (hΩt : IsOpen Ωt) (ha : a ≠ 0)
    (hτ : ∀ t ∈ Ωt, t - τ t ∈ Ωt)
    (hf : ∀ z, HasDerivAt f (f' z) z)
    (hf'_ne : ∀ x ∈ Ωx, ∀ t ∈ Ωt, f' (u x t) ≠ 0)
    (hu_x : ∀ x ∈ Ωx, ∀ t ∈ Ωt, DifferentiableAt ℝ (fun ξ ↦ u ξ t) x)
    (hu_t : ∀ x ∈ Ωx, ∀ t ∈ Ωt, DifferentiableAt ℝ (fun s ↦ u x s) t)
    (himpl : ∀ x ∈ Ωx, ∀ t ∈ Ωt, f (u x t) = ψ t - (b / (2 * a)) * x ^ 2 + C₁ * x + C₂)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (g (ψ t - ψ (t - τ t))) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * deriv (fun ξ ↦ f' (u ξ t) * deriv (fun ζ ↦ u ζ t) ξ) x + b +
          (1 / f' (u x t)) * g (f (u x t) - f (u x (t - τ t)))) t := by
  intro x hx t ht
  have hflux_eq :
      (fun ξ ↦ f' (u ξ t) * deriv (fun ζ ↦ u ζ t) ξ) =ᶠ[nhds x]
        (fun ξ ↦ 2 * (-(b / (2 * a))) * ξ + C₁) := by
    filter_upwards [hΩx.mem_nhds hx] with ξ hξ
    exact hasDerivAt_implicit_x hΩx hξ hf (hu_x ξ hξ t ht)
      ((hasDerivAt_quad (-(b / (2 * a))) C₁ (ψ t + C₂) ξ))
      (fun ζ hζ ↦ by rw [himpl ζ hζ t ht]; ring)
  have hflux_deriv : deriv (fun ξ ↦ f' (u ξ t) * deriv (fun ζ ↦ u ζ t) ξ) x = -(b / a) := by
    have hd := (hasDerivAt_quad_deriv (-(b / (2 * a))) C₁ x).congr_of_eventuallyEq hflux_eq |>.deriv
    rw [hd]
    field_simp
  have hdiff : f (u x t) - f (u x (t - τ t)) = ψ t - ψ (t - τ t) := by
    rw [himpl x hx t ht, himpl x hx (t - τ t) (hτ t ht)]
    ring
  rw [hflux_deriv, hdiff]
  have hab : a * -(b / a) + b = 0 := by field_simp; ring
  rw [hab, zero_add]
  convert hasDerivAt_implicit_t hΩt ht hf (hf'_ne x hx t ht) (hu_t x hx t ht)
    ((hψ t ht).add_const (-(b / (2 * a)) * x ^ 2 + C₁ * x + C₂))
    (fun s hs ↦ by rw [himpl x hx s hs]; ring) using 1
  ring

/-- Implicit generalized functional separable solution for
`u_t = a (u f'(u) u_x)_x + (1 / f'(u)) (b f(u) + c f(ū))`. -/
theorem table1_row11 {a b c : ℝ} {f f' τ φ ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ωx Ωt : Set ℝ}
    (hΩx : IsOpen Ωx) (hΩt : IsOpen Ωt)
    (hτ : ∀ t ∈ Ωt, t - τ t ∈ Ωt)
    (hf : ∀ z, HasDerivAt f (f' z) z)
    (hf'_ne : ∀ x ∈ Ωx, ∀ t ∈ Ωt, f' (u x t) ≠ 0)
    (hu_x : ∀ x ∈ Ωx, ∀ t ∈ Ωt, DifferentiableAt ℝ (fun ξ ↦ u ξ t) x)
    (hu_t : ∀ x ∈ Ωx, ∀ t ∈ Ωt, DifferentiableAt ℝ (fun s ↦ u x s) t)
    (himpl : ∀ x ∈ Ωx, ∀ t ∈ Ωt, f (u x t) = φ t * x + ψ t)
    (hφ : ∀ t ∈ Ωt, HasDerivAt φ (b * φ t + c * φ (t - τ t)) t)
    (hψ : ∀ t ∈ Ωt, HasDerivAt ψ (b * ψ t + c * ψ (t - τ t) + a * (φ t) ^ 2) t) :
    ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      HasDerivAt (fun s ↦ u x s)
        (a * deriv (fun ξ ↦ u ξ t * f' (u ξ t) * deriv (fun ζ ↦ u ζ t) ξ) x +
          (1 / f' (u x t)) * (b * f (u x t) + c * f (u x (t - τ t)))) t := by
  intro x hx t ht
  have hx_rel : ∀ ξ ∈ Ωx, f' (u ξ t) * deriv (fun ζ ↦ u ζ t) ξ = φ t := by
    intro ξ hξ
    have hW : HasDerivAt (fun ζ ↦ φ t * ζ + ψ t) (φ t) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul (φ t)).add_const (ψ t)
    exact hasDerivAt_implicit_x hΩx hξ hf (hu_x ξ hξ t ht) hW
      (fun ζ hζ ↦ himpl ζ hζ t ht)
  have hflux_eq :
      (fun ξ ↦ u ξ t * f' (u ξ t) * deriv (fun ζ ↦ u ζ t) ξ) =ᶠ[nhds x]
        (fun ξ ↦ u ξ t * φ t) := by
    filter_upwards [hΩx.mem_nhds hx] with ξ hξ
    rw [mul_assoc, hx_rel ξ hξ]
  have hflux_deriv :
      deriv (fun ξ ↦ u ξ t * f' (u ξ t) * deriv (fun ζ ↦ u ζ t) ξ) x =
        deriv (fun ζ ↦ u ζ t) x * φ t :=
    ((hu_x x hx t ht).hasDerivAt.mul_const (φ t)).congr_of_eventuallyEq hflux_eq |>.deriv
  have hux_val : deriv (fun ζ ↦ u ζ t) x = φ t / f' (u x t) :=
    eq_div_of_mul_eq (hf'_ne x hx t ht) ((mul_comm (f' (u x t)) _).symm.trans (hx_rel x hx))
  rw [hflux_deriv, hux_val, himpl x hx t ht, himpl x hx (t - τ t) (hτ t ht)]
  have hWt :
      HasDerivAt (fun s ↦ φ s * x + ψ s)
        ((b * φ t + c * φ (t - τ t)) * x + (b * ψ t + c * ψ (t - τ t) + a * (φ t) ^ 2)) t :=
    ((hφ t ht).mul_const x).add (hψ t ht)
  convert hasDerivAt_implicit_t hΩt ht hf (hf'_ne x hx t ht) (hu_t x hx t ht) hWt
    (fun s hs ↦ himpl x hx s hs) using 1
  field_simp [hf'_ne x hx t ht]
  ring

end Papers.arxiv_2405_20474
