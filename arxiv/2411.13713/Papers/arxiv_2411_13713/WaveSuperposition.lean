module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, Nikolay A. Kudryashov,
   "Closed-form solutions of the nonlinear Schr\"odinger equation with arbitrary dispersion and
   potential", arXiv:2411.13713 (v2), https://arxiv.org/abs/2411.13713v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13713.Defs
public import Papers.arxiv_2411_13713.AppendixODE
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Filter.Basic

/-!
# Nonlinear Superposition of Traveling Waves

Formalization of Section 4 (`\label{s:4}`, equations `\eqref{eq05*}`--`\eqref{eqq41}`, Remarks 4
and 5, `main.tex:780--850`) of Polyanin and Kudryashov (`arXiv:2411.13713v2`), constructing exact
solutions of `\eqref{eq01}` of the nonlinear wave-superposition form
$$r = r(z), \qquad \varphi = C_1 t + C_2 x + \theta(z), \qquad z = x - \lambda t.$$

## Main declarations

- `waveSuperpositionPhi`, `waveSuperpositionPsi`: autonomous second-order ODE right-hand side
  components `\Phi(h)` and `\Psi(r)` of `\eqref{eqq41}`.
- `wave_superposition_ode_system`: construction of solutions `\eqref{eq05*}` of `\eqref{eq01}`
  from solutions `(r_0, \theta)` of the coupled ODE system `\eqref{eq09*}`.
- `wave_superposition_first_integral`: verification that `\eqref{eq20}` is a first integral of
  the second equation of `\eqref{eq09*}`.
- `wave_superposition_autonomous_ode`: reduction of `\eqref{eq09*}` via `\eqref{eq20}` to the
  autonomous second-order ODE `\eqref{eqq40}`--`\eqref{eqq41}` and the first-order quadrature
  equation for `\theta'(z)`.
- `wave_superposition_quadrature_solution`: implicit quadrature solution of `\eqref{eq01}`
  based on the quadrature method of `AppendixODE`.
- `wave_superposition_phase_two_waves`, `wave_superposition_phase_stationary_and_traveling`:
  equivalent phase decompositions of `Remark 4`.
- `IsPhaseShiftedGNLSESolutionOn`, `phase_gauge_transformation`,
  `phase_gauge_traveling_wave_reduction`: phase-gauge substitution
  `u = e^{i(C_1 t + C_2 x)} w` and traveling-wave reduction of `Remark 5`.

## Source correspondence

- `main.tex` (`arXiv:2411.13713v2`), Section 4,
  equations `\eqref{eq05*}`--`\eqref{eqq41}`, Remarks 4 and 5, lines 780--850.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2411_13713

public section

/-- Autonomous ODE component `\Phi(h) = C_3^2 h^{-3}` in `\eqref{eqq41}`
(`Section 4`, `main.tex:815`). -/
@[expose] noncomputable def waveSuperpositionPhi (C₃ y : ℝ) : ℝ :=
  C₃ ^ 2 * y ^ (-3 : ℤ)

@[simp]
theorem waveSuperpositionPhi_apply (C₃ y : ℝ) :
    waveSuperpositionPhi C₃ y = C₃ ^ 2 * y ^ (-3 : ℤ) :=
  rfl

/-- Autonomous ODE component `\Psi(r)` in `\eqref{eqq41}` (`Section 4`, `main.tex:816--817`),
expressed in terms of `h = r f(r)` and `H(r) = \int h(r)\,dr`. -/
@[expose] noncomputable def waveSuperpositionPsi (f g H : ℝ → ℝ) (C₁ C₂ C₃ lam ρ : ℝ) : ℝ :=
  let h := ρ * f ρ
  (C₁ + lam * C₂) * ρ - C₃ * lam * ρ * h ^ (-2 : ℤ) -
    lam ^ 2 * ρ * h ^ (-2 : ℤ) * H ρ + 2 * C₃ * lam * h ^ (-3 : ℤ) * H ρ +
    lam ^ 2 * h ^ (-3 : ℤ) * H ρ ^ 2 - ρ * g ρ

@[simp]
theorem waveSuperpositionPsi_apply (f g H : ℝ → ℝ) (C₁ C₂ C₃ lam ρ : ℝ) :
    waveSuperpositionPsi f g H C₁ C₂ C₃ lam ρ =
      (C₁ + lam * C₂) * ρ - C₃ * lam * ρ * (ρ * f ρ) ^ (-2 : ℤ) -
        lam ^ 2 * ρ * (ρ * f ρ) ^ (-2 : ℤ) * H ρ +
        2 * C₃ * lam * (ρ * f ρ) ^ (-3 : ℤ) * H ρ +
        lam ^ 2 * (ρ * f ρ) ^ (-3 : ℤ) * H ρ ^ 2 - ρ * g ρ :=
  rfl

private theorem hasDerivAt_sub_mul_right (x lam t : ℝ) :
    HasDerivAt (fun s ↦ x - lam * s) (-lam) t := by
  have hd := (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul lam)
  refine hd.congr_deriv ?_
  ring

private theorem hasDerivAt_sub_mul_left (x lam t : ℝ) :
    HasDerivAt (fun y ↦ y - lam * t) 1 x :=
  (hasDerivAt_id x).sub_const (lam * t)

/-- Nonlinear wave-superposition reduction (`Section 4`, `\eqref{eq05*}` and `\eqref{eq09*}`,
`main.tex:782--797`): for `r(x, t) = r_0(x - \lambda t)` (`r_0(z) > 0`) and
`\varphi(x, t) = C_1 t + C_2 x + \theta(x - \lambda t)`, if `(r_0, \theta)` solves the coupled ODE
system `\eqref{eq09*}` at `z = x - \lambda t` on an open set `S`, then `polarWave r \varphi`
solves `\eqref{eq01}` on `S`. -/
theorem wave_superposition_ode_system {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {f g r₀ θ : ℝ → ℝ} {C₁ C₂ lam : ℝ}
    (hr₀_pos : ∀ p ∈ S, 0 < r₀ (p.1 - lam * p.2))
    (hr₀ : ∀ p ∈ S, DifferentiableAt ℝ r₀ (p.1 - lam * p.2))
    (hθ : ∀ p ∈ S, DifferentiableAt ℝ θ (p.1 - lam * p.2))
    (hθ' : ∀ p ∈ S, DifferentiableAt ℝ (deriv θ) (p.1 - lam * p.2))
    (hh : ∀ p ∈ S, DifferentiableAt ℝ (fun z ↦ r₀ z * f (r₀ z)) (p.1 - lam * p.2))
    (hh' : ∀ p ∈ S,
      DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ r₀ w * f (r₀ w)) z) (p.1 - lam * p.2))
    (hsys : ∀ p ∈ S,
      let h : ℝ → ℝ := fun z ↦ r₀ z * f (r₀ z);
      let z := p.1 - lam * p.2;
      (-r₀ z * (C₁ - lam * deriv θ z) + deriv (deriv h) z -
        h z * (C₂ + deriv θ z) ^ 2 + r₀ z * g (r₀ z) = 0) ∧
      (-lam * deriv r₀ z + 2 * deriv h z * (C₂ + deriv θ z) +
        h z * deriv (deriv θ) z = 0)) :
    let r : ℝ → ℝ → ℝ := fun x t ↦ r₀ (x - lam * t)
    let φ : ℝ → ℝ → ℝ := fun x t ↦ C₁ * t + C₂ * x + θ (x - lam * t)
    IsGNLSESolutionOn S f g (polarWave r φ) := by
  let r : ℝ → ℝ → ℝ := fun x t ↦ r₀ (x - lam * t)
  let φ : ℝ → ℝ → ℝ := fun x t ↦ C₁ * t + C₂ * x + θ (x - lam * t)
  let h : ℝ → ℝ := fun z ↦ r₀ z * f (r₀ z)
  let h2d : ℝ → ℝ → ℝ := fun x t ↦ h (x - lam * t)
  let hx : ℝ → ℝ → ℝ := fun x t ↦ deriv h (x - lam * t)
  let hxx : ℝ → ℝ → ℝ := fun x t ↦ deriv (deriv h) (x - lam * t)
  let φt : ℝ → ℝ → ℝ := fun x t ↦ C₁ - lam * deriv θ (x - lam * t)
  let φx : ℝ → ℝ → ℝ := fun x t ↦ C₂ + deriv θ (x - lam * t)
  let φxx : ℝ → ℝ → ℝ := fun x t ↦ deriv (deriv θ) (x - lam * t)
  let rt : ℝ → ℝ → ℝ := fun x t ↦ -lam * deriv r₀ (x - lam * t)
  have hnhds_x : ∀ p ∈ S, ∀ᶠ y in nhds p.1, (y, p.2) ∈ S :=
    fun p hp ↦ (hS.preimage (Continuous.prodMk_left p.2)).eventually_mem hp
  have hrt_all : ∀ p ∈ S, HasDerivAt (fun s ↦ r p.1 s) (rt p.1 p.2) p.2 := by
    intro p hp
    have hd := (hr₀ p hp).hasDerivAt.scomp p.2 (hasDerivAt_sub_mul_right p.1 lam p.2)
    refine hd.congr_deriv ?_
    simp [rt, smul_eq_mul]
  have hφt_all : ∀ p ∈ S, HasDerivAt (fun s ↦ φ p.1 s) (φt p.1 p.2) p.2 := by
    intro p hp
    have hlin : HasDerivAt (fun s ↦ C₁ * s + C₂ * p.1) C₁ p.2 := by
      have hd := ((hasDerivAt_id p.2).const_mul C₁).add_const (C₂ * p.1)
      refine hd.congr_deriv ?_
      ring
    have hcomp := (hθ p hp).hasDerivAt.scomp p.2 (hasDerivAt_sub_mul_right p.1 lam p.2)
    refine (hlin.add hcomp).congr_deriv ?_
    simp [φt, smul_eq_mul, sub_eq_add_neg]
  have hφx_all : ∀ p ∈ S, HasDerivAt (fun y ↦ φ y p.2) (φx p.1 p.2) p.1 := by
    intro p hp
    have hlin : HasDerivAt (fun y ↦ C₁ * p.2 + C₂ * y) C₂ p.1 := by
      have hd := ((hasDerivAt_id p.1).const_mul C₂).const_add (C₁ * p.2)
      refine hd.congr_deriv ?_
      ring
    have hcomp := (hθ p hp).hasDerivAt.scomp p.1 (hasDerivAt_sub_mul_left p.1 lam p.2)
    refine (hlin.add hcomp).congr_deriv ?_
    simp [φx, smul_eq_mul]
  have hφxx_all : ∀ p ∈ S, HasDerivAt (fun y ↦ φx y p.2) (φxx p.1 p.2) p.1 := by
    intro p hp
    have hd := ((hθ' p hp).hasDerivAt.scomp p.1 (hasDerivAt_sub_mul_left p.1 lam p.2)).const_add C₂
    refine hd.congr_deriv ?_
    simp [φxx, smul_eq_mul]
  have hhx_all : ∀ p ∈ S, HasDerivAt (fun y ↦ h2d y p.2) (hx p.1 p.2) p.1 := by
    intro p hp
    have hd := (hh p hp).hasDerivAt.scomp p.1 (hasDerivAt_sub_mul_left p.1 lam p.2)
    refine hd.congr_deriv ?_
    simp [hx, h, smul_eq_mul]
  have hhxx_all : ∀ p ∈ S, HasDerivAt (fun y ↦ hx y p.2) (hxx p.1 p.2) p.1 := by
    intro p hp
    have hd := (hh' p hp).hasDerivAt.scomp p.1 (hasDerivAt_sub_mul_left p.1 lam p.2)
    refine hd.congr_deriv ?_
    simp [hxx, h, smul_eq_mul]
  have h1_all : ∀ p ∈ S,
      HasDerivAt (fun y ↦ nlsDispersion f (polarWave r φ) y p.2)
        (((hx p.1 p.2 : ℂ) + Complex.I * (h2d p.1 p.2 : ℂ) * (φx p.1 p.2 : ℂ)) *
          Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)) p.1 :=
    fun p hp ↦ nlsDispersion_polarWave_hasDerivAt_x
      ((hnhds_x p hp).mono fun y hy ↦ (hr₀_pos (y, p.2) hy).le)
      ((hnhds_x p hp).mono fun _ _ ↦ rfl)
      (hhx_all p hp) (hφx_all p hp)
  have h2_all : ∀ p ∈ S,
      HasDerivAt (fun y ↦ deriv (fun z ↦ nlsDispersion f (polarWave r φ) z p.2) y)
        ((((hxx p.1 p.2 - h2d p.1 p.2 * (φx p.1 p.2) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * hx p.1 p.2 * φx p.1 p.2 + h2d p.1 p.2 * φxx p.1 p.2 : ℝ) : ℂ)) *
          Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)) p.1 :=
    fun p hp ↦ nlsDispersion_polarWave_hasSecondDerivAt_x
      ((hnhds_x p hp).mono fun y hy ↦ h1_all (y, p.2) hy)
      (hhx_all p hp) (hhxx_all p hp) (hφx_all p hp) (hφxx_all p hp)
  let wx : ℝ → ℝ → ℂ := fun y s ↦
    ((hx y s : ℂ) + Complex.I * (h2d y s : ℂ) * (φx y s : ℂ)) *
      Complex.exp ((φ y s : ℂ) * Complex.I)
  let ut : ℝ → ℝ → ℂ := fun y s ↦
    ((rt y s : ℂ) + Complex.I * (r y s : ℂ) * (φt y s : ℂ)) *
      Complex.exp ((φ y s : ℂ) * Complex.I)
  let wxx : ℝ → ℝ → ℂ := fun y s ↦
    (((hxx y s - h2d y s * (φx y s) ^ 2 : ℝ) : ℂ) +
      Complex.I * ((2 * hx y s * φx y s + h2d y s * φxx y s : ℝ) : ℂ)) *
      Complex.exp ((φ y s : ℂ) * Complex.I)
  refine isGNLSESolutionOn_of_hasDerivAt (ut := ut) (wx := wx) (wxx := wxx)
    (fun p hp ↦ polarWave_hasDerivAt_t (hrt_all p hp) (hφt_all p hp))
    (fun p hp ↦ (hnhds_x p hp).mono fun y hy ↦ h1_all (y, p.2) hy)
    (fun p hp ↦ (h2_all p hp).congr_of_eventuallyEq
      ((hnhds_x p hp).mono fun y hy ↦ (h1_all (y, p.2) hy).deriv.symm)) ?_
  intro p hp
  obtain ⟨hre, him⟩ := hsys p hp
  rw [polarWave_norm (hr₀_pos p hp).le, polarWave_apply]
  set E := Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)
  have hid :
      Complex.I * ut p.1 p.2 + wxx p.1 p.2 + (g (r p.1 p.2) : ℂ) * ((r p.1 p.2 : ℂ) * E) =
        (((-r p.1 p.2 * φt p.1 p.2 + hxx p.1 p.2 - h2d p.1 p.2 * (φx p.1 p.2) ^ 2 +
            r p.1 p.2 * g (r p.1 p.2) : ℝ) : ℂ) +
          Complex.I * ((rt p.1 p.2 + 2 * hx p.1 p.2 * φx p.1 p.2 +
            h2d p.1 p.2 * φxx p.1 p.2 : ℝ) : ℂ)) * E := by
    simp only [ut, wxx, E]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hid]
  have hre' : -r p.1 p.2 * φt p.1 p.2 + hxx p.1 p.2 - h2d p.1 p.2 * (φx p.1 p.2) ^ 2 +
      r p.1 p.2 * g (r p.1 p.2) = 0 := hre
  have him' : rt p.1 p.2 + 2 * hx p.1 p.2 * φx p.1 p.2 + h2d p.1 p.2 * φxx p.1 p.2 = 0 := him
  rw [hre', him']
  simp

/-- First integral `\eqref{eq20}` of the second ODE of `\eqref{eq09*}` (`Section 4`,
`main.tex:801--806`): when `H'(\rho) = \rho f(\rho)` and `h(z) = r_0(z) f(r_0(z)) \ne 0`,
differentiating `-\lambda H(r_0(z)) + C_2 h(z)^2 + h(z)^2 \theta'(z) = C_3` yields
`-\lambda r_0'(z) + 2 h'(z)(C_2 + \theta'(z)) + h(z) \theta''(z) = 0`. -/
theorem wave_superposition_first_integral {I : Set ℝ} (hI : IsOpen I)
    {f H r₀ θ : ℝ → ℝ} {C₂ C₃ lam : ℝ}
    (hH : ∀ z ∈ I, HasDerivAt H (r₀ z * f (r₀ z)) (r₀ z))
    (hr₀ : ∀ z ∈ I, DifferentiableAt ℝ r₀ z)
    (hh : ∀ z ∈ I, DifferentiableAt ℝ (fun w ↦ r₀ w * f (r₀ w)) z)
    (hh_ne : ∀ z ∈ I, r₀ z * f (r₀ z) ≠ 0)
    (hθ' : ∀ z ∈ I, DifferentiableAt ℝ (deriv θ) z)
    (hint : ∀ z ∈ I,
      -lam * H (r₀ z) + C₂ * (r₀ z * f (r₀ z)) ^ 2 +
        (r₀ z * f (r₀ z)) ^ 2 * deriv θ z = C₃) :
    let h : ℝ → ℝ := fun z ↦ r₀ z * f (r₀ z)
    ∀ z ∈ I,
      -lam * deriv r₀ z + 2 * deriv h z * (C₂ + deriv θ z) +
        h z * deriv (deriv θ) z = 0 := by
  intro h z hz
  have hH_comp : HasDerivAt (fun w ↦ -lam * H (r₀ w)) (-lam * (h z * deriv r₀ z)) z :=
    ((hH z hz).comp z (hr₀ z hz).hasDerivAt).const_mul (-lam)
  have hh2 : HasDerivAt (fun w ↦ (h w) ^ 2) (2 * h z * deriv h z) z := by
    have hp := (hh z hz).hasDerivAt.mul (hh z hz).hasDerivAt
    refine (hp.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
    ext w
    simp only [h, Pi.mul_apply]
    ring
  have hC2_term : HasDerivAt (fun w ↦ C₂ * (h w) ^ 2) (C₂ * (2 * h z * deriv h z)) z :=
    hh2.const_mul C₂
  have hθ_term : HasDerivAt (fun w ↦ (h w) ^ 2 * deriv θ w)
      ((2 * h z * deriv h z) * deriv θ z + (h z) ^ 2 * deriv (deriv θ) z) z :=
    hh2.mul (hθ' z hz).hasDerivAt
  have hF := (hH_comp.add hC2_term).add hθ_term
  have hev : (fun w ↦ -lam * H (r₀ w) + C₂ * (h w) ^ 2 + (h w) ^ 2 * deriv θ w) =ᶠ[nhds z]
      (fun _ ↦ C₃) :=
    (hI.eventually_mem hz).mono fun w hw ↦ hint w hw
  have hF0 : HasDerivAt
      (fun w ↦ -lam * H (r₀ w) + C₂ * (h w) ^ 2 + (h w) ^ 2 * deriv θ w) 0 z :=
    (hasDerivAt_const z C₃).congr_of_eventuallyEq hev
  have hprod_zero :
      h z * (-lam * deriv r₀ z + 2 * deriv h z * (C₂ + deriv θ z) +
        h z * deriv (deriv θ) z) = 0 := by
    have hu := hF.unique hF0
    linear_combination hu
  exact (mul_eq_zero.mp hprod_zero).resolve_left (hh_ne z hz)

private theorem wave_superposition_deriv_theta_eq {y dθ Hval C₂ C₃ lam : ℝ} (hy : y ≠ 0)
    (hint : -lam * Hval + C₂ * y ^ 2 + y ^ 2 * dθ = C₃) :
    dθ = C₃ * y ^ (-2 : ℤ) + lam * y ^ (-2 : ℤ) * Hval - C₂ := by
  set u : ℝ := y ^ (-1 : ℤ)
  have hu : y * u = 1 := by
    simp only [u, zpow_neg_one]
    exact mul_inv_cancel₀ hy
  have hu2 : y ^ (-2 : ℤ) = u ^ 2 := by
    simp [u, zpow_neg, inv_pow]
  rw [hu2]
  calc
    dθ = (y * u) ^ 2 * dθ := by rw [hu, one_pow, one_mul]
    _ = (y ^ 2 * dθ) * u ^ 2 := by ring
    _ = (C₃ + lam * Hval - C₂ * y ^ 2) * u ^ 2 := by
      have h1 : y ^ 2 * dθ = C₃ + lam * Hval - C₂ * y ^ 2 := by linear_combination hint
      rw [h1]
    _ = C₃ * u ^ 2 + lam * u ^ 2 * Hval - C₂ * (y * u) ^ 2 := by ring
    _ = C₃ * u ^ 2 + lam * u ^ 2 * Hval - C₂ := by rw [hu, one_pow, mul_one]

private theorem wave_superposition_first_ode_iff {f g H r₀ θ : ℝ → ℝ} {C₁ C₂ C₃ lam z : ℝ}
    (hh_ne : r₀ z * f (r₀ z) ≠ 0)
    (hint :
      -lam * H (r₀ z) + C₂ * (r₀ z * f (r₀ z)) ^ 2 +
        (r₀ z * f (r₀ z)) ^ 2 * deriv θ z = C₃) :
    let h : ℝ → ℝ := fun w ↦ r₀ w * f (r₀ w)
    (-r₀ z * (C₁ - lam * deriv θ z) + deriv (deriv h) z -
      h z * (C₂ + deriv θ z) ^ 2 + r₀ z * g (r₀ z) = 0) ↔
    deriv (deriv h) z =
      waveSuperpositionPhi C₃ (h z) +
        waveSuperpositionPsi f g H C₁ C₂ C₃ lam (r₀ z) := by
  intro h
  have hdθ : deriv θ z = C₃ * (h z) ^ (-2 : ℤ) + lam * (h z) ^ (-2 : ℤ) * H (r₀ z) - C₂ :=
    wave_superposition_deriv_theta_eq hh_ne hint
  set u : ℝ := (h z) ^ (-1 : ℤ)
  have hu : h z * u = 1 := by
    simp only [u, zpow_neg_one]
    exact mul_inv_cancel₀ hh_ne
  have hu2 : (h z) ^ (-2 : ℤ) = u ^ 2 := by
    simp [u, zpow_neg, inv_pow]
  have hu3 : (h z) ^ (-3 : ℤ) = u ^ 3 := by
    simp [u, zpow_neg, inv_pow]
  have hdθ_u : deriv θ z = C₃ * u ^ 2 + lam * u ^ 2 * H (r₀ z) - C₂ := by
    rw [hdθ, hu2]
  have hrhs_id :
      r₀ z * (C₁ - lam * deriv θ z) + h z * (C₂ + deriv θ z) ^ 2 - r₀ z * g (r₀ z) =
        waveSuperpositionPhi C₃ (h z) +
          waveSuperpositionPsi f g H C₁ C₂ C₃ lam (r₀ z) := by
    simp only [waveSuperpositionPhi_apply, waveSuperpositionPsi_apply]
    change r₀ z * (C₁ - lam * deriv θ z) + h z * (C₂ + deriv θ z) ^ 2 - r₀ z * g (r₀ z) =
      C₃ ^ 2 * (h z) ^ (-3 : ℤ) +
        ((C₁ + lam * C₂) * r₀ z - C₃ * lam * r₀ z * (h z) ^ (-2 : ℤ) -
          lam ^ 2 * r₀ z * (h z) ^ (-2 : ℤ) * H (r₀ z) +
          2 * C₃ * lam * (h z) ^ (-3 : ℤ) * H (r₀ z) +
          lam ^ 2 * (h z) ^ (-3 : ℤ) * H (r₀ z) ^ 2 - r₀ z * g (r₀ z))
    rw [hdθ_u, hu2, hu3]
    calc
      r₀ z * (C₁ - lam * (C₃ * u ^ 2 + lam * u ^ 2 * H (r₀ z) - C₂)) +
          h z * (C₂ + (C₃ * u ^ 2 + lam * u ^ 2 * H (r₀ z) - C₂)) ^ 2 - r₀ z * g (r₀ z)
        = (C₁ + lam * C₂) * r₀ z - C₃ * lam * r₀ z * u ^ 2 -
            lam ^ 2 * r₀ z * u ^ 2 * H (r₀ z) +
            (h z * u) * (C₃ ^ 2 * u ^ 3 + 2 * C₃ * lam * u ^ 3 * H (r₀ z) +
              lam ^ 2 * u ^ 3 * H (r₀ z) ^ 2) - r₀ z * g (r₀ z) := by ring
      _ = C₃ ^ 2 * u ^ 3 +
            ((C₁ + lam * C₂) * r₀ z - C₃ * lam * r₀ z * u ^ 2 -
              lam ^ 2 * r₀ z * u ^ 2 * H (r₀ z) + 2 * C₃ * lam * u ^ 3 * H (r₀ z) +
              lam ^ 2 * u ^ 3 * H (r₀ z) ^ 2 - r₀ z * g (r₀ z)) := by
        rw [hu, one_mul]
        ring
  rw [← hrhs_id]
  constructor
  · intro heq1
    linear_combination heq1
  · intro heq2
    linear_combination heq2

/-- Reduction of `\eqref{eq09*}` to the autonomous second-order ODE `\eqref{eqq40}`--`\eqref{eqq41}`
(`Section 4`, `main.tex:807--827`): eliminating `\theta'(z)` via the first integral `\eqref{eq20}`
yields `h''(z) = \Phi(h(z)) + \Psi(r_0(z))` and
`\theta'(z) = C_3 h(z)^{-2} + \lambda h(z)^{-2} H(r_0(z)) - C_2`. -/
theorem wave_superposition_autonomous_ode {f g H r₀ θ : ℝ → ℝ} {C₁ C₂ C₃ lam z : ℝ}
    (hh_ne : r₀ z * f (r₀ z) ≠ 0)
    (heq1 :
      -r₀ z * (C₁ - lam * deriv θ z) + deriv (deriv (fun w ↦ r₀ w * f (r₀ w))) z -
        (r₀ z * f (r₀ z)) * (C₂ + deriv θ z) ^ 2 + r₀ z * g (r₀ z) = 0)
    (hint :
      -lam * H (r₀ z) + C₂ * (r₀ z * f (r₀ z)) ^ 2 +
        (r₀ z * f (r₀ z)) ^ 2 * deriv θ z = C₃) :
    let h : ℝ → ℝ := fun w ↦ r₀ w * f (r₀ w)
    deriv (deriv h) z =
      waveSuperpositionPhi C₃ (h z) +
        waveSuperpositionPsi f g H C₁ C₂ C₃ lam (r₀ z) ∧
    deriv θ z = C₃ * (h z) ^ (-2 : ℤ) + lam * (h z) ^ (-2 : ℤ) * H (r₀ z) - C₂ :=
  ⟨(wave_superposition_first_ode_iff hh_ne hint).mp heq1,
    wave_superposition_deriv_theta_eq hh_ne hint⟩

/-- Implicit quadrature solution of `\eqref{eq01}` (`Section 4`, `main.tex:821--827`):
applying the quadrature method of `appendix_ode_quadrature` to `waveSuperpositionPhi` and
`waveSuperpositionPsi` for `h(r) = r f(r)` together with
`\theta'(z) = C_3 h(z)^{-2} + \lambda h(z)^{-2} H(r_0(z)) - C_2` produces an exact
wave-superposition solution `u(x, t) = r_0(z) e^{i(C_1 t + C_2 x + \theta(z))}`
(`z = x - \lambda t`) of `\eqref{eq01}` on `{p : ℝ × ℝ | p.1 - lam * p.2 ∈ I}`. -/
theorem wave_superposition_quadrature_solution {I : Set ℝ} (hI : IsOpen I)
    {f g H R G r₀ θ : ℝ → ℝ} {C₁ C₂ C₃ lam A₁ A₂ ε : ℝ} (hε : ε ^ 2 = 1)
    (hr₀_pos : ∀ z ∈ I, 0 < r₀ z)
    (hf : ∀ z ∈ I, DifferentiableAt ℝ f (r₀ z))
    (hh_ne : ∀ z ∈ I, r₀ z * f (r₀ z) ≠ 0)
    (hH : ∀ z ∈ I, HasDerivAt H (r₀ z * f (r₀ z)) (r₀ z))
    (hR : ∀ z ∈ I,
      HasDerivAt R
        (waveSuperpositionPsi f g H C₁ C₂ C₃ lam (r₀ z) *
          (f (r₀ z) + r₀ z * deriv f (r₀ z))) (r₀ z))
    (hpos : ∀ z ∈ I,
      0 < -(C₃ ^ 2 * (r₀ z * f (r₀ z)) ^ (-2 : ℤ)) + 2 * R (r₀ z) + A₁)
    (hG : ∀ z ∈ I,
      HasDerivAt G
        ((-(C₃ ^ 2 * (r₀ z * f (r₀ z)) ^ (-2 : ℤ)) + 2 * R (r₀ z) + A₁) ^ (-(1 / 2 : ℝ)) *
          (f (r₀ z) + r₀ z * deriv f (r₀ z))) (r₀ z))
    (hr₀ : ∀ z ∈ I, DifferentiableAt ℝ r₀ z)
    (himp : ∀ z ∈ I, G (r₀ z) = A₂ + ε * z)
    (hθ : ∀ z ∈ I,
      HasDerivAt θ
        (C₃ * (r₀ z * f (r₀ z)) ^ (-2 : ℤ) +
          lam * (r₀ z * f (r₀ z)) ^ (-2 : ℤ) * H (r₀ z) - C₂) z) :
    IsGNLSESolutionOn {p : ℝ × ℝ | p.1 - lam * p.2 ∈ I} f g
      (polarWave (fun x t ↦ r₀ (x - lam * t))
        (fun x t ↦ C₁ * t + C₂ * x + θ (x - lam * t))) := by
  let Φ : ℝ → ℝ := waveSuperpositionPhi C₃
  let Ψ : ℝ → ℝ := waveSuperpositionPsi f g H C₁ C₂ C₃ lam
  let Θ : ℝ → ℝ := fun ρ ↦ ρ * f ρ
  let P : ℝ → ℝ := fun y ↦ -(1 / 2 : ℝ) * C₃ ^ 2 * y ^ (-2 : ℤ)
  have hΘ_raw : ∀ z ∈ I, HasDerivAt Θ (f (r₀ z) + r₀ z * deriv f (r₀ z)) (r₀ z) := by
    intro z hz
    have hd := (hasDerivAt_id (r₀ z)).mul (hf z hz).hasDerivAt
    refine hd.congr_deriv ?_
    simp only [id_eq]
    ring
  have hΘ_deriv_eq : ∀ z ∈ I, deriv Θ (r₀ z) = f (r₀ z) + r₀ z * deriv f (r₀ z) :=
    fun z hz ↦ (hΘ_raw z hz).deriv
  have hΘ : ∀ z ∈ I, HasDerivAt Θ (deriv Θ (r₀ z)) (r₀ z) :=
    fun z hz ↦ hΘ_deriv_eq z hz ▸ hΘ_raw z hz
  have hP : ∀ z ∈ I, HasDerivAt P (Φ (Θ (r₀ z))) (Θ (r₀ z)) := by
    intro z hz
    have hd := (hasDerivAt_zpow (-2 : ℤ) (Θ (r₀ z)) (Or.inl (hh_ne z hz))).const_mul
      (-(1 / 2 : ℝ) * C₃ ^ 2)
    refine hd.congr_deriv ?_
    simp only [Φ, waveSuperpositionPhi_apply]
    push_cast
    ring
  have h2P : ∀ y, 2 * P y = -(C₃ ^ 2 * y ^ (-2 : ℤ)) := by
    intro y
    simp only [P]
    ring
  have hode := (isAutonomousSecondOrderODEOn_iff I Φ Ψ Θ r₀).mp
    (appendix_ode_quadrature (Ψ := Ψ) hI hε hP hΘ
      (fun z hz ↦ by
        rw [hΘ_deriv_eq z hz]
        exact hR z hz)
      (fun z hz ↦ by rw [h2P]; exact hpos z hz)
      (fun z hz ↦ by rw [h2P, hΘ_deriv_eq z hz]; exact hG z hz)
      hr₀ himp)
  have hdθ_val : ∀ z ∈ I,
      deriv θ z = C₃ * (Θ (r₀ z)) ^ (-2 : ℤ) +
        lam * (Θ (r₀ z)) ^ (-2 : ℤ) * H (r₀ z) - C₂ :=
    fun z hz ↦ (hθ z hz).deriv
  have hθ'_diff : ∀ z ∈ I, DifferentiableAt ℝ (deriv θ) z := by
    intro z hz
    have hh_diff : DifferentiableAt ℝ (fun w ↦ Θ (r₀ w)) z := (hode z hz).1
    have hinv_diff : DifferentiableAt ℝ (fun w ↦ (Θ (r₀ w)) ^ (-2 : ℤ)) z :=
      hh_diff.zpow (Or.inl (hh_ne z hz))
    have hH_diff : DifferentiableAt ℝ (fun w ↦ H (r₀ w)) z :=
      ((hH z hz).comp z (hr₀ z hz).hasDerivAt).differentiableAt
    have hrhs_diff : DifferentiableAt ℝ
        (fun w ↦ C₃ * (Θ (r₀ w)) ^ (-2 : ℤ) +
          lam * (Θ (r₀ w)) ^ (-2 : ℤ) * H (r₀ w) - C₂) z :=
      ((hinv_diff.const_mul C₃).add ((hinv_diff.const_mul lam).mul hH_diff)).sub_const C₂
    have hev : deriv θ =ᶠ[nhds z]
        (fun w ↦ C₃ * (Θ (r₀ w)) ^ (-2 : ℤ) +
          lam * (Θ (r₀ w)) ^ (-2 : ℤ) * H (r₀ w) - C₂) :=
      (hI.eventually_mem hz).mono fun w hw ↦ hdθ_val w hw
    exact hrhs_diff.congr_of_eventuallyEq hev
  have hint : ∀ z ∈ I,
      -lam * H (r₀ z) + C₂ * (Θ (r₀ z)) ^ 2 + (Θ (r₀ z)) ^ 2 * deriv θ z = C₃ := by
    intro z hz
    rw [hdθ_val z hz]
    set u : ℝ := (Θ (r₀ z)) ^ (-1 : ℤ)
    have hu : Θ (r₀ z) * u = 1 := by
      simp only [u, zpow_neg_one]
      exact mul_inv_cancel₀ (hh_ne z hz)
    have hu2 : (Θ (r₀ z)) ^ (-2 : ℤ) = u ^ 2 := by
      simp [u, zpow_neg, inv_pow]
    rw [hu2]
    calc
      -lam * H (r₀ z) + C₂ * (Θ (r₀ z)) ^ 2 +
          (Θ (r₀ z)) ^ 2 * (C₃ * u ^ 2 + lam * u ^ 2 * H (r₀ z) - C₂)
        = (C₃ + lam * H (r₀ z)) * (Θ (r₀ z) * u) ^ 2 - lam * H (r₀ z) := by ring
      _ = C₃ := by rw [hu]; ring
  have heq2_all := wave_superposition_first_integral hI hH hr₀
    (fun z hz ↦ (hode z hz).1) hh_ne hθ'_diff hint
  have hS_open : IsOpen {p : ℝ × ℝ | p.1 - lam * p.2 ∈ I} :=
    hI.preimage (continuous_fst.sub (continuous_const.mul continuous_snd))
  refine wave_superposition_ode_system hS_open
    (fun p hp ↦ hr₀_pos _ hp)
    (fun p hp ↦ hr₀ _ hp)
    (fun p hp ↦ (hθ _ hp).differentiableAt)
    (fun p hp ↦ hθ'_diff _ hp)
    (fun p hp ↦ (hode _ hp).1)
    (fun p hp ↦ (hode _ hp).2.1) ?_
  intro p hp
  set z := p.1 - lam * p.2
  have hz : z ∈ I := hp
  exact ⟨(wave_superposition_first_ode_iff (hh_ne z hz) (hint z hz)).mpr (hode z hz).2.2,
    heq2_all z hz⟩

/-- Phase decomposition (`Remark 4`, `main.tex:833, 836`): for `C_2 \ne 0`, the phase
`\varphi(x, t) = C_1 t + C_2 x + \theta(x - \lambda t)` decomposes as a superposition of two
traveling-wave phases with velocities `\lambda_1 = \lambda` and `\lambda_2 = -C_1 / C_2`. -/
theorem wave_superposition_phase_two_waves (θ : ℝ → ℝ) {C₁ C₂ lam : ℝ}
    (hC₂ : C₂ ≠ 0) (x t : ℝ) :
    let lam₁ := lam
    let lam₂ := -C₁ / C₂
    C₁ * t + C₂ * x + θ (x - lam * t) = C₂ * (x - lam₂ * t) + θ (x - lam₁ * t) := by
  dsimp only
  have hmul : C₂ * (-C₁ / C₂) = -C₁ := by
    rw [mul_div_cancel₀ (-C₁) hC₂]
  calc
    C₁ * t + C₂ * x + θ (x - lam * t)
      = C₂ * x - (-C₁) * t + θ (x - lam * t) := by ring
    _ = C₂ * x - (C₂ * (-C₁ / C₂)) * t + θ (x - lam * t) := by rw [hmul]
    _ = C₂ * (x - -C₁ / C₂ * t) + θ (x - lam * t) := by ring

/-- Phase decomposition (`Remark 4`, `main.tex:834, 836`): for `\lambda \ne 0`, the phase
`\varphi(x, t) = C_1 t + C_2 x + \theta(x - \lambda t)` decomposes as a superposition of a
stationary phase `(C_2 + C_1 \lambda^{-1}) x` and a traveling-wave phase
`\theta_1(x - \lambda t)` with `\theta_1(z) = \theta(z) - C_1 \lambda^{-1} z`. -/
theorem wave_superposition_phase_stationary_and_traveling (θ : ℝ → ℝ) {C₁ C₂ lam : ℝ}
    (hlam : lam ≠ 0) (x t : ℝ) :
    let θ₁ : ℝ → ℝ := fun z ↦ θ z - C₁ * lam⁻¹ * z
    C₁ * t + C₂ * x + θ (x - lam * t) = (C₂ + C₁ * lam⁻¹) * x + θ₁ (x - lam * t) := by
  dsimp only
  calc
    C₁ * t + C₂ * x + θ (x - lam * t)
      = C₂ * x + θ (x - lam * t) + C₁ * (lam⁻¹ * lam) * t := by
        rw [inv_mul_cancel₀ hlam, mul_one]
        ring
    _ = (C₂ + C₁ * lam⁻¹) * x + (θ (x - lam * t) - C₁ * lam⁻¹ * (x - lam * t)) := by ring

/-- Phase redefinition setting `C_2 = 0` (`Remark 5`, `main.tex:841--842`):
`\varphi(x, t) = (C_1 + \lambda C_2) t + \tilde{\theta}(x - \lambda t)` with
`\tilde{\theta}(z) = \theta(z) + C_2 z`. -/
theorem wave_superposition_phase_zero_C₂ (θ : ℝ → ℝ) (C₁ C₂ lam x t : ℝ) :
    let θ₂ : ℝ → ℝ := fun z ↦ θ z + C₂ * z
    C₁ * t + C₂ * x + θ (x - lam * t) = (C₁ + lam * C₂) * t + θ₂ (x - lam * t) := by
  dsimp only
  ring

/-- Pointwise classical solution predicate on `S` for the phase-shifted nonlinear Schrödinger
equation (`Remark 5`, `main.tex:848`) satisfied by `w(x, t)` under
`u(x, t) = e^{i(C_1 t + C_2 x)} w(x, t)`:
`i w_t + [f(|w|) w]_{xx} + 2 i C_2 [f(|w|) w]_x + (g(|w|) - C_1 - C_2^2 f(|w|)) w = 0`. -/
def IsPhaseShiftedGNLSESolutionOn (S : Set (ℝ × ℝ)) (f g : ℝ → ℝ) (C₁ C₂ : ℝ)
    (w : ℝ → ℝ → ℂ) : Prop :=
  ∀ p ∈ S,
    DifferentiableAt ℝ (fun s ↦ w p.1 s) p.2 ∧
    DifferentiableAt ℝ (fun y ↦ nlsDispersion f w y p.2) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ nlsDispersion f w z p.2) y) p.1 ∧
    Complex.I * deriv (fun s ↦ w p.1 s) p.2 +
      deriv (fun y ↦ deriv (fun z ↦ nlsDispersion f w z p.2) y) p.1 +
      2 * Complex.I * (C₂ : ℂ) * deriv (fun y ↦ nlsDispersion f w y p.2) p.1 +
      ((g ‖w p.1 p.2‖ - C₁ - C₂ ^ 2 * f ‖w p.1 p.2‖ : ℝ) : ℂ) * w p.1 p.2 = 0

/-- Unfolding lemma for `IsPhaseShiftedGNLSESolutionOn`. -/
theorem isPhaseShiftedGNLSESolutionOn_iff (S : Set (ℝ × ℝ)) (f g : ℝ → ℝ) (C₁ C₂ : ℝ)
    (w : ℝ → ℝ → ℂ) :
    IsPhaseShiftedGNLSESolutionOn S f g C₁ C₂ w ↔
      ∀ p ∈ S,
        DifferentiableAt ℝ (fun s ↦ w p.1 s) p.2 ∧
        DifferentiableAt ℝ (fun y ↦ nlsDispersion f w y p.2) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ nlsDispersion f w z p.2) y) p.1 ∧
        Complex.I * deriv (fun s ↦ w p.1 s) p.2 +
          deriv (fun y ↦ deriv (fun z ↦ nlsDispersion f w z p.2) y) p.1 +
          2 * Complex.I * (C₂ : ℂ) * deriv (fun y ↦ nlsDispersion f w y p.2) p.1 +
          ((g ‖w p.1 p.2‖ - C₁ - C₂ ^ 2 * f ‖w p.1 p.2‖ : ℝ) : ℂ) * w p.1 p.2 = 0 :=
  Iff.rfl

private noncomputable def phaseFactor (C₁ C₂ x t : ℝ) : ℂ :=
  Complex.exp (((C₁ * t + C₂ * x : ℝ) : ℂ) * Complex.I)

private theorem phaseFactor_norm (C₁ C₂ x t : ℝ) : ‖phaseFactor C₁ C₂ x t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phaseFactor_hasDerivAt_t (C₁ C₂ x t : ℝ) :
    HasDerivAt (fun s ↦ phaseFactor C₁ C₂ x s)
      (phaseFactor C₁ C₂ x t * ((C₁ : ℂ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s ↦ ((C₁ * s + C₂ * x : ℝ) : ℂ) * Complex.I)
      ((C₁ : ℂ) * Complex.I) t := by
    have hd := ((hasDerivAt_id t).const_mul C₁).add_const (C₂ * x)
    have hd' : HasDerivAt (fun s ↦ C₁ * s + C₂ * x) C₁ t := hd.congr_deriv (by ring)
    exact hd'.ofReal_comp.mul_const Complex.I
  exact (Complex.hasDerivAt_exp _).comp t h1

private theorem phaseFactor_hasDerivAt_x (C₁ C₂ x t : ℝ) :
    HasDerivAt (fun y ↦ phaseFactor C₁ C₂ y t)
      (phaseFactor C₁ C₂ x t * ((C₂ : ℂ) * Complex.I)) x := by
  have h1 : HasDerivAt (fun y ↦ ((C₁ * t + C₂ * y : ℝ) : ℂ) * Complex.I)
      ((C₂ : ℂ) * Complex.I) x := by
    have hd := ((hasDerivAt_id x).const_mul C₂).const_add (C₁ * t)
    have hd' : HasDerivAt (fun y ↦ C₁ * t + C₂ * y) C₂ x := hd.congr_deriv (by ring)
    exact hd'.ofReal_comp.mul_const Complex.I
  exact (Complex.hasDerivAt_exp _).comp x h1

private theorem phaseFactor_mul_norm (C₁ C₂ : ℝ) (w : ℝ → ℝ → ℂ) (x t : ℝ) :
    ‖phaseFactor C₁ C₂ x t * w x t‖ = ‖w x t‖ := by
  rw [norm_mul, phaseFactor_norm, one_mul]

private theorem phaseFactor_mul_nlsDispersion (f : ℝ → ℝ) (C₁ C₂ : ℝ)
    (w : ℝ → ℝ → ℂ) (x t : ℝ) :
    nlsDispersion f (fun y s ↦ phaseFactor C₁ C₂ y s * w y s) x t =
      phaseFactor C₁ C₂ x t * nlsDispersion f w x t := by
  simp only [nlsDispersion_apply, phaseFactor_mul_norm]
  ring

private theorem phaseFactor_mul_hasDerivAt_t {C₁ C₂ x t : ℝ} {v : ℝ → ℝ → ℂ}
    (hv : DifferentiableAt ℝ (fun s ↦ v x s) t) :
    HasDerivAt (fun s ↦ phaseFactor C₁ C₂ x s * v x s)
      (phaseFactor C₁ C₂ x t *
        (deriv (fun s ↦ v x s) t + (C₁ : ℂ) * Complex.I * v x t)) t := by
  have hm := (phaseFactor_hasDerivAt_t C₁ C₂ x t).mul hv.hasDerivAt
  refine hm.congr_deriv ?_
  ring

private theorem phaseFactor_mul_flux_hasDerivAt_x {f : ℝ → ℝ} {C₁ C₂ x t : ℝ}
    {v : ℝ → ℝ → ℂ}
    (hF : DifferentiableAt ℝ (fun y ↦ nlsDispersion f v y t) x) :
    HasDerivAt (fun y ↦ nlsDispersion f (fun z s ↦ phaseFactor C₁ C₂ z s * v z s) y t)
      (phaseFactor C₁ C₂ x t *
        (deriv (fun y ↦ nlsDispersion f v y t) x +
          (C₂ : ℂ) * Complex.I * nlsDispersion f v x t)) x := by
  have hm := (phaseFactor_hasDerivAt_x C₁ C₂ x t).mul hF.hasDerivAt
  have hev : (fun y ↦ nlsDispersion f (fun z s ↦ phaseFactor C₁ C₂ z s * v z s) y t) =ᶠ[nhds x]
      (fun y ↦ phaseFactor C₁ C₂ y t * nlsDispersion f v y t) :=
    Filter.EventuallyEq.of_eq (funext fun y ↦ phaseFactor_mul_nlsDispersion f C₁ C₂ v y t)
  refine (hm.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

private theorem phaseFactor_mul_flux_hasSecondDerivAt_x {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {f : ℝ → ℝ} {C₁ C₂ : ℝ} {v : ℝ → ℝ → ℂ} {p : ℝ × ℝ} (hp : p ∈ S)
    (hF_all : ∀ q ∈ S, DifferentiableAt ℝ (fun y ↦ nlsDispersion f v y q.2) q.1)
    (hF2 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ nlsDispersion f v z p.2) y) p.1) :
    HasDerivAt
      (fun y ↦ deriv (fun z ↦ nlsDispersion f (fun a b ↦ phaseFactor C₁ C₂ a b * v a b) z p.2) y)
      (phaseFactor C₁ C₂ p.1 p.2 *
        (deriv (fun y ↦ deriv (fun z ↦ nlsDispersion f v z p.2) y) p.1 +
          2 * Complex.I * (C₂ : ℂ) * deriv (fun y ↦ nlsDispersion f v y p.2) p.1 -
          ((C₂ ^ 2 * f ‖v p.1 p.2‖ : ℝ) : ℂ) * v p.1 p.2)) p.1 := by
  have hnhds : ∀ᶠ y in nhds p.1, (y, p.2) ∈ S :=
    (hS.preimage (Continuous.prodMk_left p.2)).eventually_mem hp
  have hF1 : DifferentiableAt ℝ (fun y ↦ nlsDispersion f v y p.2) p.1 := hF_all p hp
  have hinner : HasDerivAt
      (fun y ↦ deriv (fun z ↦ nlsDispersion f v z p.2) y +
        (C₂ : ℂ) * Complex.I * nlsDispersion f v y p.2)
      (deriv (fun y ↦ deriv (fun z ↦ nlsDispersion f v z p.2) y) p.1 +
        (C₂ : ℂ) * Complex.I * deriv (fun y ↦ nlsDispersion f v y p.2) p.1) p.1 :=
    hF2.hasDerivAt.add (hF1.hasDerivAt.const_mul ((C₂ : ℂ) * Complex.I))
  have hm := (phaseFactor_hasDerivAt_x C₁ C₂ p.1 p.2).mul hinner
  have hev :
      (fun y ↦ deriv (fun z ↦ nlsDispersion f (fun a b ↦ phaseFactor C₁ C₂ a b * v a b) z p.2) y)
        =ᶠ[nhds p.1]
      (fun y ↦ phaseFactor C₁ C₂ y p.2 *
        (deriv (fun z ↦ nlsDispersion f v z p.2) y +
          (C₂ : ℂ) * Complex.I * nlsDispersion f v y p.2)) :=
    hnhds.mono fun y hy ↦ (phaseFactor_mul_flux_hasDerivAt_x (hF_all (y, p.2) hy)).deriv
  refine (hm.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [nlsDispersion_apply]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Phase-gauge transformation (`Remark 5`, `main.tex:848`): if `w` solves the phase-shifted
nonlinear Schrödinger equation
`i w_t + [f(|w|) w]_{xx} + 2 i C_2 [f(|w|) w]_x + (g(|w|) - C_1 - C_2^2 f(|w|)) w = 0` on an open
set `S`, then `u(x, t) = e^{i(C_1 t + C_2 x)} w(x, t)` solves `\eqref{eq01}` on `S`. -/
theorem phase_gauge_transformation {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {f g : ℝ → ℝ} {C₁ C₂ : ℝ} {w : ℝ → ℝ → ℂ}
    (hw : IsPhaseShiftedGNLSESolutionOn S f g C₁ C₂ w) :
    IsGNLSESolutionOn S f g
      (fun x t ↦ Complex.exp (((C₁ * t + C₂ * x : ℝ) : ℂ) * Complex.I) * w x t) := by
  let u : ℝ → ℝ → ℂ := fun x t ↦ phaseFactor C₁ C₂ x t * w x t
  let wx : ℝ → ℝ → ℂ := fun x t ↦ phaseFactor C₁ C₂ x t *
    (deriv (fun y ↦ nlsDispersion f w y t) x +
      (C₂ : ℂ) * Complex.I * nlsDispersion f w x t)
  change IsGNLSESolutionOn S f g u
  refine isGNLSESolutionOn_of_hasDerivAt
    (ut := fun x t ↦ phaseFactor C₁ C₂ x t *
      (deriv (fun s ↦ w x s) t + (C₁ : ℂ) * Complex.I * w x t))
    (wx := wx)
    (wxx := fun x t ↦ phaseFactor C₁ C₂ x t *
      (deriv (fun y ↦ deriv (fun z ↦ nlsDispersion f w z t) y) x +
        2 * Complex.I * (C₂ : ℂ) * deriv (fun y ↦ nlsDispersion f w y t) x -
        ((C₂ ^ 2 * f ‖w x t‖ : ℝ) : ℂ) * w x t))
    (fun p hp ↦ phaseFactor_mul_hasDerivAt_t (hw p hp).1)
    (fun p hp ↦ by
      have hnhds : ∀ᶠ y in nhds p.1, (y, p.2) ∈ S :=
        (hS.preimage (Continuous.prodMk_left p.2)).eventually_mem hp
      exact hnhds.mono fun y hy ↦ phaseFactor_mul_flux_hasDerivAt_x (hw (y, p.2) hy).2.1)
    (fun p hp ↦ by
      have hnhds : ∀ᶠ y in nhds p.1, (y, p.2) ∈ S :=
        (hS.preimage (Continuous.prodMk_left p.2)).eventually_mem hp
      have hd := phaseFactor_mul_flux_hasSecondDerivAt_x (C₁ := C₁) (C₂ := C₂) hS hp
        (fun q hq ↦ (hw q hq).2.1) (hw p hp).2.2.1
      have hev : (fun y ↦ wx y p.2) =ᶠ[nhds p.1]
          (fun y ↦ deriv (fun z ↦ nlsDispersion f u z p.2) y) :=
        hnhds.mono fun y hy ↦ (phaseFactor_mul_flux_hasDerivAt_x (hw (y, p.2) hy).2.1).deriv.symm
      exact hd.congr_of_eventuallyEq hev) ?_
  intro p hp
  have hnorm : ‖u p.1 p.2‖ = ‖w p.1 p.2‖ := phaseFactor_mul_norm C₁ C₂ w p.1 p.2
  rw [hnorm]
  have heq := (hw p hp).2.2.2
  set E := phaseFactor C₁ C₂ p.1 p.2
  have hid :
      Complex.I * (E * (deriv (fun s ↦ w p.1 s) p.2 + (C₁ : ℂ) * Complex.I * w p.1 p.2)) +
        E * (deriv (fun y ↦ deriv (fun z ↦ nlsDispersion f w z p.2) y) p.1 +
          2 * Complex.I * (C₂ : ℂ) * deriv (fun y ↦ nlsDispersion f w y p.2) p.1 -
          ((C₂ ^ 2 * f ‖w p.1 p.2‖ : ℝ) : ℂ) * w p.1 p.2) +
        (g ‖w p.1 p.2‖ : ℂ) * (E * w p.1 p.2) =
      E * (Complex.I * deriv (fun s ↦ w p.1 s) p.2 +
        deriv (fun y ↦ deriv (fun z ↦ nlsDispersion f w z p.2) y) p.1 +
        2 * Complex.I * (C₂ : ℂ) * deriv (fun y ↦ nlsDispersion f w y p.2) p.1 +
        ((g ‖w p.1 p.2‖ - C₁ - C₂ ^ 2 * f ‖w p.1 p.2‖ : ℝ) : ℂ) * w p.1 p.2) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hid, heq, mul_zero]

/-- Polar traveling-wave form (`Remark 5`, `main.tex:848--850`): taking
`W(z) = r_0(z) e^{i\theta(z)}` in `u(x, t) = e^{i(C_1 t + C_2 x)} W(x - \lambda t)` recovers the
nonlinear wave-superposition ansatz `\eqref{eq05*}`. -/
theorem phase_gauge_polar_wave_eq (r₀ θ : ℝ → ℝ) (C₁ C₂ lam x t : ℝ) :
    Complex.exp (((C₁ * t + C₂ * x : ℝ) : ℂ) * Complex.I) *
        ((r₀ (x - lam * t) : ℂ) * Complex.exp ((θ (x - lam * t) : ℂ) * Complex.I)) =
      polarWave (fun y s ↦ r₀ (y - lam * s))
        (fun y s ↦ C₁ * s + C₂ * y + θ (y - lam * s)) x t := by
  simp only [polarWave_apply]
  calc
    Complex.exp (((C₁ * t + C₂ * x : ℝ) : ℂ) * Complex.I) *
        ((r₀ (x - lam * t) : ℂ) * Complex.exp ((θ (x - lam * t) : ℂ) * Complex.I))
      = (r₀ (x - lam * t) : ℂ) *
          (Complex.exp (((C₁ * t + C₂ * x : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((θ (x - lam * t) : ℂ) * Complex.I)) := by ring
    _ = (r₀ (x - lam * t) : ℂ) *
          Complex.exp (((C₁ * t + C₂ * x + θ (x - lam * t) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [Complex.ofReal_add, add_mul]

/-- Traveling-wave reduction after phase-gauge transformation (`Remark 5`, `main.tex:847--850`):
seeking `w(x, t) = W(x - \lambda t)` reduces the phase-shifted equation on `S` to the complex
traveling-wave ODE for `W(z)` at `z = x - \lambda t`, yielding an exact solution
`u(x, t) = e^{i(C_1 t + C_2 x)} W(x - \lambda t)` of `\eqref{eq01}` on `S`. -/
theorem phase_gauge_traveling_wave_reduction {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {f g : ℝ → ℝ} {W : ℝ → ℂ} {C₁ C₂ lam : ℝ}
    (hW : ∀ p ∈ S,
      DifferentiableAt ℝ W (p.1 - lam * p.2) ∧
      (∀ᶠ z in nhds (p.1 - lam * p.2), DifferentiableAt ℝ (fun v ↦ (f ‖W v‖ : ℂ) * W v) z) ∧
      DifferentiableAt ℝ (fun z ↦ deriv (fun v ↦ (f ‖W v‖ : ℂ) * W v) z) (p.1 - lam * p.2)) :
    (IsPhaseShiftedGNLSESolutionOn S f g C₁ C₂ (fun x t ↦ W (x - lam * t)) ↔
      ∀ p ∈ S,
        let z := p.1 - lam * p.2;
        -Complex.I * (lam : ℂ) * deriv W z +
          deriv (fun y ↦ deriv (fun v ↦ (f ‖W v‖ : ℂ) * W v) y) z +
          2 * Complex.I * (C₂ : ℂ) * deriv (fun v ↦ (f ‖W v‖ : ℂ) * W v) z +
          ((g ‖W z‖ - C₁ - C₂ ^ 2 * f ‖W z‖ : ℝ) : ℂ) * W z = 0) ∧
    ((∀ p ∈ S,
        let z := p.1 - lam * p.2;
        -Complex.I * (lam : ℂ) * deriv W z +
          deriv (fun y ↦ deriv (fun v ↦ (f ‖W v‖ : ℂ) * W v) y) z +
          2 * Complex.I * (C₂ : ℂ) * deriv (fun v ↦ (f ‖W v‖ : ℂ) * W v) z +
          ((g ‖W z‖ - C₁ - C₂ ^ 2 * f ‖W z‖ : ℝ) : ℂ) * W z = 0) →
      IsGNLSESolutionOn S f g
        (fun x t ↦ Complex.exp (((C₁ * t + C₂ * x : ℝ) : ℂ) * Complex.I) *
          W (x - lam * t))) := by
  let w : ℝ → ℝ → ℂ := fun x t ↦ W (x - lam * t)
  have hwt : ∀ p ∈ S, HasDerivAt (fun s ↦ w p.1 s)
      ((-lam) • deriv W (p.1 - lam * p.2)) p.2 :=
    fun p hp ↦ (hW p hp).1.hasDerivAt.scomp p.2 (hasDerivAt_sub_mul_right p.1 lam p.2)
  have hwx : ∀ p ∈ S,
      HasDerivAt (fun y ↦ nlsDispersion f w y p.2)
        ((1 : ℝ) • deriv (fun v ↦ (f ‖W v‖ : ℂ) * W v) (p.1 - lam * p.2)) p.1 := by
    intro p hp
    have hd := (hW p hp).2.1.self_of_nhds.hasDerivAt.scomp p.1
      (hasDerivAt_sub_mul_left p.1 lam p.2)
    have heq_fn : (fun y ↦ nlsDispersion f w y p.2) =
        (fun v ↦ (f ‖W v‖ : ℂ) * W v) ∘ (fun y ↦ y - lam * p.2) :=
      funext fun y ↦ nlsDispersion_apply f w y p.2
    exact heq_fn ▸ hd
  have hwxx : ∀ p ∈ S,
      HasDerivAt (fun y ↦ deriv (fun z ↦ nlsDispersion f w z p.2) y)
        ((1 : ℝ) • deriv (fun z ↦ deriv (fun v ↦ (f ‖W v‖ : ℂ) * W v) z) (p.1 - lam * p.2))
        p.1 := by
    intro p hp
    have hx := hasDerivAt_sub_mul_left p.1 lam p.2
    have hcomp := (hW p hp).2.2.hasDerivAt.scomp p.1 hx
    have hev : (fun y ↦ deriv (fun z ↦ nlsDispersion f w z p.2) y) =ᶠ[nhds p.1]
        (fun y ↦ deriv (fun v ↦ (f ‖W v‖ : ℂ) * W v) (y - lam * p.2)) := by
      have hpull : ∀ᶠ y in nhds p.1,
          DifferentiableAt ℝ (fun v ↦ (f ‖W v‖ : ℂ) * W v) (y - lam * p.2) :=
        hx.continuousAt.eventually (hW p hp).2.1
      refine hpull.mono fun y hy ↦ ?_
      have hd_y := hy.hasDerivAt.scomp y (hasDerivAt_sub_mul_left y lam p.2)
      simpa only [w, nlsDispersion_apply, Function.comp_def, one_smul] using hd_y.deriv
    exact hcomp.congr_of_eventuallyEq hev
  have hiff : IsPhaseShiftedGNLSESolutionOn S f g C₁ C₂ w ↔
      ∀ p ∈ S,
        let z := p.1 - lam * p.2;
        -Complex.I * (lam : ℂ) * deriv W z +
          deriv (fun y ↦ deriv (fun v ↦ (f ‖W v‖ : ℂ) * W v) y) z +
          2 * Complex.I * (C₂ : ℂ) * deriv (fun v ↦ (f ‖W v‖ : ℂ) * W v) z +
          ((g ‖W z‖ - C₁ - C₂ ^ 2 * f ‖W z‖ : ℝ) : ℂ) * W z = 0 := by
    constructor
    · intro hsol p hp
      have heq := (hsol p hp).2.2.2
      rw [(hwt p hp).deriv, (hwx p hp).deriv, (hwxx p hp).deriv,
        Complex.real_smul, Complex.real_smul, one_smul] at heq
      simp only [w, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_pow] at heq ⊢
      linear_combination heq
    · intro hode p hp
      refine ⟨(hwt p hp).differentiableAt, (hwx p hp).differentiableAt,
        (hwxx p hp).differentiableAt, ?_⟩
      rw [(hwt p hp).deriv, (hwx p hp).deriv, (hwxx p hp).deriv,
        Complex.real_smul, Complex.real_smul, one_smul]
      have hode_p := hode p hp
      dsimp only at hode_p
      simp only [w, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_pow] at hode_p ⊢
      linear_combination hode_p
  exact ⟨hiff, fun hode ↦ phase_gauge_transformation hS (hiff.mpr hode)⟩

end

end Papers.arxiv_2411_13713
