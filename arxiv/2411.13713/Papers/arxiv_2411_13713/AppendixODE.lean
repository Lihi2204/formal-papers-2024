module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, Nikolay A. Kudryashov,
   "Closed-form solutions of the nonlinear Schr\"odinger equation with arbitrary dispersion and
   potential", arXiv:2411.13713 (v1), https://arxiv.org/abs/2411.13713v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Order.Filter.Basic

/-!
# Appendix: Quadrature Integration of Special Second-Order Autonomous ODEs

Formalization of the Appendix (`main.tex:875--919`, equations `\eqref{eqq08*}`--`\eqref{eq08*d}`):
implicit quadrature solutions for autonomous second-order ODEs of the form
$$h_{xx}'' = \Phi(h) + \Psi(r), \qquad h = \Theta(r),$$
together with the specialization (`\eqref{eqq08**}`, `\eqref{eq08**}`) to the stationary/periodic
amplitude equation `h_{xx}'' - C_2^2 h^{-3} - C_1 r + r g(r) = 0` with `h = r f(r)`.

## Main declarations

- `IsAutonomousSecondOrderODEOn`: pointwise second-order ODE predicate
  `h''(x) = \Phi(h(x)) + \Psi(r(x))` for `h(x) = \Theta(r(x))` (`\eqref{eqq08*}`).
- `appendix_ode_quadrature_zero_psi`: implicit quadrature solution when `\Psi \equiv 0`
  (`\eqref{eq08*a}`).
- `appendix_ode_quadrature`: general implicit quadrature solution with change of variable
  `h = \Theta(r)` (`\eqref{eq08*d}`).
- `autonomous_nls_ode_quadrature`: specialization to `\eqref{eq08}` / `\eqref{eq08**}`
  (`\eqref{eqq08**}`).

## Source correspondence

- `main.tex` (`arXiv:2411.13713v1`), Appendix (`lines 875--919`),
  equations `\eqref{eqq08*}`--`\eqref{eq08*d}`, and Section 3.2 equation `\eqref{eq08**}`
  (`line 477`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2411_13713

public section

/-- Pointwise second-order autonomous ODE (`\eqref{eqq08*}`): `h''(x) = \Phi(h(x)) + \Psi(r(x))`
where `h(x) = \Theta(r(x))` for all `x ∈ I`. -/
def IsAutonomousSecondOrderODEOn (I : Set ℝ) (Φ Ψ Θ r : ℝ → ℝ) : Prop :=
  let h : ℝ → ℝ := fun x ↦ Θ (r x)
  ∀ x ∈ I,
    DifferentiableAt ℝ h x ∧
    DifferentiableAt ℝ (deriv h) x ∧
    deriv (deriv h) x = Φ (h x) + Ψ (r x)

/-- Unfolding lemma for `IsAutonomousSecondOrderODEOn`. -/
theorem isAutonomousSecondOrderODEOn_iff (I : Set ℝ) (Φ Ψ Θ r : ℝ → ℝ) :
    IsAutonomousSecondOrderODEOn I Φ Ψ Θ r ↔
      ∀ x ∈ I,
        DifferentiableAt ℝ (fun y ↦ Θ (r y)) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ Θ (r y))) x ∧
        deriv (deriv (fun y ↦ Θ (r y))) x = Φ (Θ (r x)) + Ψ (r x) :=
  Iff.rfl

/-- Appendix (`\eqref{eq08*a}`, `main.tex:889--894`): when `\Psi \equiv 0`, any differentiable
function `h(x)` satisfying the implicit quadrature relation `Q(h(x)) = A_2 \pm x` where
`P'(h) = \Phi(h)` and `Q'(h) = (2 P(h) + A_1)^{-1/2}` solves `h''(x) = \Phi(h(x))`. -/
theorem appendix_ode_quadrature_zero_psi {I : Set ℝ} (hI : IsOpen I)
    {Φ P Q h : ℝ → ℝ} {A₁ A₂ ε : ℝ} (hε : ε ^ 2 = 1)
    (hP : ∀ x ∈ I, HasDerivAt P (Φ (h x)) (h x))
    (hpos : ∀ x ∈ I, 0 < 2 * P (h x) + A₁)
    (hQ : ∀ x ∈ I,
      HasDerivAt Q ((2 * P (h x) + A₁) ^ (-(1 / 2 : ℝ))) (h x))
    (hh : ∀ x ∈ I, DifferentiableAt ℝ h x)
    (himp : ∀ x ∈ I, Q (h x) = A₂ + ε * x) :
    ∀ x ∈ I,
      DifferentiableAt ℝ h x ∧
      DifferentiableAt ℝ (deriv h) x ∧
      deriv (deriv h) x = Φ (h x) := by
  have h1 : ∀ x ∈ I,
      HasDerivAt h (ε * (2 * P (h x) + A₁) ^ (1 / 2 : ℝ)) x := by
    intro x hx
    have hcomp : HasDerivAt (fun y ↦ Q (h y))
        ((2 * P (h x) + A₁) ^ (-(1 / 2 : ℝ)) * deriv h x) x :=
      (hQ x hx).comp x (hh x hx).hasDerivAt
    have hrhs : HasDerivAt (fun y ↦ A₂ + ε * y) ε x := by
      have hd := ((hasDerivAt_id x).const_mul ε).const_add A₂
      refine hd.congr_deriv ?_
      ring
    have hev_imp : (fun y ↦ Q (h y)) =ᶠ[nhds x] (fun y ↦ A₂ + ε * y) :=
      (hI.eventually_mem hx).mono fun y hy ↦ himp y hy
    have hcomp' : HasDerivAt (fun y ↦ Q (h y)) ε x :=
      hrhs.congr_of_eventuallyEq hev_imp
    have heq_deriv : (2 * P (h x) + A₁) ^ (-(1 / 2 : ℝ)) * deriv h x = ε :=
      hcomp.unique hcomp'
    set D : ℝ := 2 * P (h x) + A₁
    have hD_pos : 0 < D := hpos x hx
    have hpow_mul : D ^ (1 / 2 : ℝ) * D ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hD_pos]
      norm_num
    have hderiv_val : deriv h x = ε * D ^ (1 / 2 : ℝ) := by
      calc
        deriv h x = 1 * deriv h x := (one_mul _).symm
        _ = (D ^ (1 / 2 : ℝ) * D ^ (-(1 / 2 : ℝ))) * deriv h x := by rw [hpow_mul]
        _ = D ^ (1 / 2 : ℝ) * (D ^ (-(1 / 2 : ℝ)) * deriv h x) := by ring
        _ = D ^ (1 / 2 : ℝ) * ε := by rw [heq_deriv]
        _ = ε * D ^ (1 / 2 : ℝ) := mul_comm _ _
    exact hderiv_val ▸ (hh x hx).hasDerivAt
  intro x hx
  set D : ℝ → ℝ := fun y ↦ 2 * P (h y) + A₁
  have hD_deriv : HasDerivAt D (2 * Φ (h x) * deriv h x) x := by
    have hPh := (hP x hx).comp x (hh x hx).hasDerivAt
    have hd := (hPh.const_mul 2).add_const A₁
    refine hd.congr_deriv ?_
    ring
  have hsqrt_deriv :=
    (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl (hpos x hx).ne')).comp x hD_deriv
  have h2_raw := hsqrt_deriv.const_mul ε
  have hev : (fun y ↦ deriv h y) =ᶠ[nhds x] (fun y ↦ ε * D y ^ (1 / 2 : ℝ)) :=
    (hI.eventually_mem hx).mono fun y hy ↦ (h1 y hy).deriv
  have h2_deriv : HasDerivAt (fun y ↦ deriv h y) (Φ (h x)) x := by
    refine (h2_raw.congr_of_eventuallyEq hev).congr_deriv ?_
    have hD_pos : 0 < D x := hpos x hx
    have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    have hpow_mul : D x ^ (-(1 / 2 : ℝ)) * D x ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hD_pos]
      norm_num
    rw [hexp, (h1 x hx).deriv]
    calc
      ε * ((1 / 2 : ℝ) * D x ^ (-(1 / 2 : ℝ)) * (2 * Φ (h x) * (ε * D x ^ (1 / 2 : ℝ))))
        = (ε ^ 2) * (D x ^ (-(1 / 2 : ℝ)) * D x ^ (1 / 2 : ℝ)) * Φ (h x) := by ring
      _ = 1 * 1 * Φ (h x) := by rw [hε, hpow_mul]
      _ = Φ (h x) := by ring
  exact ⟨hh x hx, h2_deriv.differentiableAt, h2_deriv.deriv⟩

/-- Appendix (`\eqref{eq08*d}`, `main.tex:895--910`): general implicit quadrature solution for
`h''(x) = \Phi(h(x)) + \Psi(r(x))` with `h(x) = \Theta(r(x))`.
Given antiderivatives `P'(h) = \Phi(h)`, `R'(r) = \Psi(r) \Theta'(r)`, and the change-of-variable
quadrature `G'(r) = (2 P(\Theta(r)) + 2 R(r) + A_1)^{-1/2} \Theta'(r)` (representing
`\int [2 \int \Phi(h)\,dh + 2 \int \Psi(r)\Theta'(r)\,dr + A_1]^{-1/2}\,dh`), any differentiable
`r(x)` satisfying `G(r(x)) = A_2 \pm x` solves `\eqref{eqq08*}`. -/
theorem appendix_ode_quadrature {I : Set ℝ} (hI : IsOpen I)
    {Φ Ψ Θ P R G r : ℝ → ℝ} {A₁ A₂ ε : ℝ} (hε : ε ^ 2 = 1)
    (hP : ∀ x ∈ I, HasDerivAt P (Φ (Θ (r x))) (Θ (r x)))
    (hΘ : ∀ x ∈ I, HasDerivAt Θ (deriv Θ (r x)) (r x))
    (hR : ∀ x ∈ I, HasDerivAt R (Ψ (r x) * deriv Θ (r x)) (r x))
    (hpos : ∀ x ∈ I, 0 < 2 * P (Θ (r x)) + 2 * R (r x) + A₁)
    (hG : ∀ x ∈ I,
      HasDerivAt G
        ((2 * P (Θ (r x)) + 2 * R (r x) + A₁) ^ (-(1 / 2 : ℝ)) * deriv Θ (r x)) (r x))
    (hr : ∀ x ∈ I, DifferentiableAt ℝ r x)
    (himp : ∀ x ∈ I, G (r x) = A₂ + ε * x) :
    IsAutonomousSecondOrderODEOn I Φ Ψ Θ r := by
  set h : ℝ → ℝ := fun x ↦ Θ (r x)
  have hh_deriv : ∀ x ∈ I, HasDerivAt h (deriv Θ (r x) * deriv r x) x := by
    intro x hx
    exact (hΘ x hx).comp x (hr x hx).hasDerivAt
  have h1 : ∀ x ∈ I,
      HasDerivAt h (ε * (2 * P (h x) + 2 * R (r x) + A₁) ^ (1 / 2 : ℝ)) x := by
    intro x hx
    have hcomp : HasDerivAt (fun y ↦ G (r y))
        (((2 * P (h x) + 2 * R (r x) + A₁) ^ (-(1 / 2 : ℝ)) * deriv Θ (r x)) * deriv r x) x :=
      (hG x hx).comp x (hr x hx).hasDerivAt
    have hrhs : HasDerivAt (fun y ↦ A₂ + ε * y) ε x := by
      have hd := ((hasDerivAt_id x).const_mul ε).const_add A₂
      refine hd.congr_deriv ?_
      ring
    have hev_imp : (fun y ↦ G (r y)) =ᶠ[nhds x] (fun y ↦ A₂ + ε * y) :=
      (hI.eventually_mem hx).mono fun y hy ↦ himp y hy
    have hcomp' : HasDerivAt (fun y ↦ G (r y)) ε x :=
      hrhs.congr_of_eventuallyEq hev_imp
    have heq_deriv :
        ((2 * P (h x) + 2 * R (r x) + A₁) ^ (-(1 / 2 : ℝ)) * deriv Θ (r x)) * deriv r x = ε :=
      hcomp.unique hcomp'
    set D : ℝ := 2 * P (h x) + 2 * R (r x) + A₁
    have hD_pos : 0 < D := hpos x hx
    have hpow_mul : D ^ (1 / 2 : ℝ) * D ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hD_pos]
      norm_num
    have hderiv_val : deriv Θ (r x) * deriv r x = ε * D ^ (1 / 2 : ℝ) := by
      calc
        deriv Θ (r x) * deriv r x
          = D ^ (1 / 2 : ℝ) *
              ((D ^ (-(1 / 2 : ℝ)) * deriv Θ (r x)) * deriv r x) := by
            calc
              deriv Θ (r x) * deriv r x
                = (D ^ (1 / 2 : ℝ) * D ^ (-(1 / 2 : ℝ))) *
                    (deriv Θ (r x) * deriv r x) := by rw [hpow_mul, one_mul]
              _ = D ^ (1 / 2 : ℝ) *
                    ((D ^ (-(1 / 2 : ℝ)) * deriv Θ (r x)) * deriv r x) := by ring
        _ = D ^ (1 / 2 : ℝ) * ε := by rw [heq_deriv]
        _ = ε * D ^ (1 / 2 : ℝ) := mul_comm _ _
    exact (hh_deriv x hx).congr_deriv hderiv_val
  intro x hx
  set D : ℝ → ℝ := fun y ↦ 2 * P (h y) + 2 * R (r y) + A₁
  have hD_deriv : HasDerivAt D (2 * (Φ (h x) + Ψ (r x)) * deriv h x) x := by
    have hPh := (hP x hx).comp x (hh_deriv x hx)
    have hRr := (hR x hx).comp x (hr x hx).hasDerivAt
    have hsum := ((hPh.const_mul 2).add (hRr.const_mul 2)).add_const A₁
    refine hsum.congr_deriv ?_
    rw [(hh_deriv x hx).deriv]
    ring
  have hsqrt_deriv :=
    (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl (hpos x hx).ne')).comp x hD_deriv
  have h2_raw := hsqrt_deriv.const_mul ε
  have hev : (fun y ↦ deriv h y) =ᶠ[nhds x] (fun y ↦ ε * D y ^ (1 / 2 : ℝ)) :=
    (hI.eventually_mem hx).mono fun y hy ↦ (h1 y hy).deriv
  have h2_deriv : HasDerivAt (fun y ↦ deriv h y) (Φ (h x) + Ψ (r x)) x := by
    refine (h2_raw.congr_of_eventuallyEq hev).congr_deriv ?_
    have hD_pos : 0 < D x := hpos x hx
    have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    have hpow_mul : D x ^ (-(1 / 2 : ℝ)) * D x ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hD_pos]
      norm_num
    rw [hexp, (h1 x hx).deriv]
    calc
      ε * ((1 / 2 : ℝ) * D x ^ (-(1 / 2 : ℝ)) *
          (2 * (Φ (h x) + Ψ (r x)) * (ε * D x ^ (1 / 2 : ℝ))))
        = (ε ^ 2) * (D x ^ (-(1 / 2 : ℝ)) * D x ^ (1 / 2 : ℝ)) * (Φ (h x) + Ψ (r x)) := by ring
      _ = 1 * 1 * (Φ (h x) + Ψ (r x)) := by rw [hε, hpow_mul]
      _ = Φ (h x) + Ψ (r x) := by ring
  exact ⟨(hh_deriv x hx).differentiableAt, h2_deriv.differentiableAt, h2_deriv.deriv⟩

/-- Specialization of `appendix_ode_quadrature` (`\eqref{eqq08**}`, `\eqref{eq08**}`,
`main.tex:477, 883--918`) to `\Phi(h) = C_2^2 h^{-3}`, `\Psi(r) = C_1 r - r g(r)`, and
`\Theta(r) = r f(r)`: yields `h''(x) - C_2^2 h(x)^{-3} - C_1 r(x) + r(x) g(r(x)) = 0`. -/
theorem autonomous_nls_ode_quadrature {I : Set ℝ} (hI : IsOpen I)
    {f g R G r : ℝ → ℝ} {C₁ C₂ C₄ C₅ ε : ℝ} (hε : ε ^ 2 = 1)
    (hf : ∀ x ∈ I, DifferentiableAt ℝ f (r x))
    (hh_ne : ∀ x ∈ I, r x * f (r x) ≠ 0)
    (hR : ∀ x ∈ I,
      HasDerivAt R ((C₁ * r x - r x * g (r x)) * (f (r x) + r x * deriv f (r x))) (r x))
    (hpos : ∀ x ∈ I, 0 < -(C₂ ^ 2 * (r x * f (r x)) ^ (-2 : ℤ)) + 2 * R (r x) + C₄)
    (hG : ∀ x ∈ I,
      HasDerivAt G
        ((-(C₂ ^ 2 * (r x * f (r x)) ^ (-2 : ℤ)) + 2 * R (r x) + C₄) ^ (-(1 / 2 : ℝ)) *
          (f (r x) + r x * deriv f (r x))) (r x))
    (hr : ∀ x ∈ I, DifferentiableAt ℝ r x)
    (himp : ∀ x ∈ I, G (r x) = C₅ + ε * x) :
    let h : ℝ → ℝ := fun x ↦ r x * f (r x)
    ∀ x ∈ I,
      DifferentiableAt ℝ h x ∧
      DifferentiableAt ℝ (deriv h) x ∧
      deriv (deriv h) x - C₂ ^ 2 * (h x) ^ (-3 : ℤ) - C₁ * r x + r x * g (r x) = 0 := by
  let Φ : ℝ → ℝ := fun y ↦ C₂ ^ 2 * y ^ (-3 : ℤ)
  let Ψ : ℝ → ℝ := fun ρ ↦ C₁ * ρ - ρ * g ρ
  let Θ : ℝ → ℝ := fun ρ ↦ ρ * f ρ
  let P : ℝ → ℝ := fun y ↦ -(1 / 2 : ℝ) * C₂ ^ 2 * y ^ (-2 : ℤ)
  have hΘ_raw : ∀ x ∈ I, HasDerivAt Θ (f (r x) + r x * deriv f (r x)) (r x) := by
    intro x hx
    have hd := (hasDerivAt_id (r x)).mul (hf x hx).hasDerivAt
    refine hd.congr_deriv ?_
    simp only [id_eq]
    ring
  have hΘ_deriv_eq : ∀ x ∈ I, deriv Θ (r x) = f (r x) + r x * deriv f (r x) :=
    fun x hx ↦ (hΘ_raw x hx).deriv
  have hΘ : ∀ x ∈ I, HasDerivAt Θ (deriv Θ (r x)) (r x) :=
    fun x hx ↦ hΘ_deriv_eq x hx ▸ hΘ_raw x hx
  have hP : ∀ x ∈ I, HasDerivAt P (Φ (Θ (r x))) (Θ (r x)) := by
    intro x hx
    have hd := (hasDerivAt_zpow (-2 : ℤ) (Θ (r x)) (Or.inl (hh_ne x hx))).const_mul
      (-(1 / 2 : ℝ) * C₂ ^ 2)
    refine hd.congr_deriv ?_
    simp only [Φ]
    push_cast
    ring
  have h2P : ∀ y, 2 * P y = -(C₂ ^ 2 * y ^ (-2 : ℤ)) := by
    intro y
    simp only [P]
    ring
  have hode := appendix_ode_quadrature (Ψ := Ψ) hI hε hP hΘ
    (fun x hx ↦ by
      dsimp only [Ψ]
      rw [hΘ_deriv_eq x hx]
      exact hR x hx)
    (fun x hx ↦ by rw [h2P]; exact hpos x hx)
    (fun x hx ↦ by rw [h2P, hΘ_deriv_eq x hx]; exact hG x hx)
    hr himp
  intro h x hx
  obtain ⟨hd1, hd2, heq⟩ := hode x hx
  refine ⟨hd1, hd2, ?_⟩
  have heq' : deriv (deriv h) x = C₂ ^ 2 * (h x) ^ (-3 : ℤ) + (C₁ * r x - r x * g (r x)) := heq
  linear_combination heq'

end

end Papers.arxiv_2411_13713
