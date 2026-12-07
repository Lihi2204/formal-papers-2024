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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# General Nonlinear Schrödinger Equation and Polar PDE System

Core definitions and Section 2 structural results for the general nonlinear Schrödinger
equation with arbitrary dispersion `f` and potential `g`:
$$i u_t + [f(|u|) u]_{xx} + g(|u|) u = 0.$$

## Main declarations

- `IsGNLSESolutionOn` / `IsGNLSESolution`: pointwise classical solution predicates for
  `\eqref{eq01}`.
- `polarWave`: exponential polar representation `u(x, t) = r(x, t) e^{i \varphi(x, t)}`
  (`\eqref{eq02}`).
- `HasPolarDerivDataOn`: bundled partial-derivative data for `(r, \varphi)` and `h = r f(r)`.
- `IsRealPDESystemSolutionOn`: coupled real PDE system (`\eqref{eq04}`) equivalent to
  `\eqref{eq01}`.
- `isGNLSESolutionOn_polarWave_iff_of_hasPolarDerivDataOn`: equivalence of `\eqref{eq01}` and
  `\eqref{eq04}`.
- `conservation_law_of_real_pde`: density conservation law `H_t + (h^2 \varphi_x)_x = 0`
  (`\eqref{eq04a}`).
- `isGNLSESolutionOn_symmetry`: discrete reflection and phase/translation symmetries
  (`\eqref{eq01**}`).
- `isGNLSESolutionOn_travelingWave_iff`: reduction to the traveling-wave ODE
  (`u = U(x - \lambda t)`).

## Source correspondence

- `main.tex` (`arXiv:2411.13713v2`), Section 2,
  equations `\eqref{eq01}`, `\eqref{eq01**}`, `\eqref{eq02}`--`\eqref{eq04a}`, lines 279--352.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2411_13713

public section

/-- Nonlinear dispersion flux `f(|u|) u` appearing inside the second spatial derivative
`[f(|u|) u]_{xx}` of `\eqref{eq01}`. -/
noncomputable def nlsDispersion (f : ℝ → ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (f ‖u x t‖ : ℂ) * u x t

@[simp]
theorem nlsDispersion_apply (f : ℝ → ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    nlsDispersion f u x t = (f ‖u x t‖ : ℂ) * u x t := by
  rfl

/-- `IsGNLSESolutionOn S f g u` asserts that `u(x, t)` is a classical solution of the general
nonlinear Schrödinger equation `i u_t + [f(|u|) u]_{xx} + g(|u|) u = 0` (`\eqref{eq01}`) at
every point `(x, t) ∈ S`. -/
def IsGNLSESolutionOn (S : Set (ℝ × ℝ)) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ p ∈ S,
    DifferentiableAt ℝ (fun s ↦ u p.1 s) p.2 ∧
    DifferentiableAt ℝ (fun y ↦ nlsDispersion f u y p.2) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ nlsDispersion f u z p.2) y) p.1 ∧
    Complex.I * deriv (fun s ↦ u p.1 s) p.2 +
      deriv (fun y ↦ deriv (fun z ↦ nlsDispersion f u z p.2) y) p.1 +
      (g ‖u p.1 p.2‖ : ℂ) * u p.1 p.2 = 0

/-- Unfolding lemma for `IsGNLSESolutionOn`. -/
theorem isGNLSESolutionOn_iff (S : Set (ℝ × ℝ)) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℂ) :
    IsGNLSESolutionOn S f g u ↔
      ∀ p ∈ S,
        DifferentiableAt ℝ (fun s ↦ u p.1 s) p.2 ∧
        DifferentiableAt ℝ (fun y ↦ nlsDispersion f u y p.2) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ nlsDispersion f u z p.2) y) p.1 ∧
        Complex.I * deriv (fun s ↦ u p.1 s) p.2 +
          deriv (fun y ↦ deriv (fun z ↦ nlsDispersion f u z p.2) y) p.1 +
          (g ‖u p.1 p.2‖ : ℂ) * u p.1 p.2 = 0 :=
  Iff.rfl

/-- Global classical solution of `\eqref{eq01}` on all of `ℝ × ℝ`. -/
def IsGNLSESolution (f g : ℝ → ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  IsGNLSESolutionOn Set.univ f g u

@[simp]
theorem isGNLSESolution_iff (f g : ℝ → ℝ) (u : ℝ → ℝ → ℂ) :
    IsGNLSESolution f g u ↔ IsGNLSESolutionOn Set.univ f g u :=
  Iff.rfl

/-- Sufficient `HasDerivAt` criterion for `IsGNLSESolutionOn` using explicit first and second
spatial derivatives of the dispersion flux `f(|u|) u`. -/
theorem isGNLSESolutionOn_of_hasDerivAt {S : Set (ℝ × ℝ)} {f g : ℝ → ℝ}
    {u ut wxx : ℝ → ℝ → ℂ} {wx : ℝ → ℝ → ℂ}
    (hut : ∀ p ∈ S, HasDerivAt (fun s ↦ u p.1 s) (ut p.1 p.2) p.2)
    (hwx : ∀ p ∈ S, ∀ᶠ y in nhds p.1,
      HasDerivAt (fun z ↦ nlsDispersion f u z p.2) (wx y p.2) y)
    (hwxx : ∀ p ∈ S, HasDerivAt (fun y ↦ wx y p.2) (wxx p.1 p.2) p.1)
    (heq : ∀ p ∈ S,
      Complex.I * ut p.1 p.2 + wxx p.1 p.2 + (g ‖u p.1 p.2‖ : ℂ) * u p.1 p.2 = 0) :
    IsGNLSESolutionOn S f g u := by
  intro p hp
  have hwx_p : HasDerivAt (fun z ↦ nlsDispersion f u z p.2) (wx p.1 p.2) p.1 :=
    (hwx p hp).self_of_nhds
  have hev : (fun y ↦ deriv (fun z ↦ nlsDispersion f u z p.2) y) =ᶠ[nhds p.1]
      (fun y ↦ wx y p.2) :=
    (hwx p hp).mono fun y hy ↦ hy.deriv
  have hwxx_p : HasDerivAt (fun y ↦ deriv (fun z ↦ nlsDispersion f u z p.2) y)
      (wxx p.1 p.2) p.1 :=
    (hwxx p hp).congr_of_eventuallyEq hev
  refine ⟨(hut p hp).differentiableAt, hwx_p.differentiableAt, hwxx_p.differentiableAt, ?_⟩
  rw [(hut p hp).deriv, hwxx_p.deriv]
  exact heq p hp

/-- Exponential polar ansatz `u(x, t) = r(x, t) e^{i \varphi(x, t)}` (`\eqref{eq02}`). -/
noncomputable def polarWave (r φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℂ :=
  (r x t : ℂ) * Complex.exp ((φ x t : ℂ) * Complex.I)

@[simp]
theorem polarWave_apply (r φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    polarWave r φ x t = (r x t : ℂ) * Complex.exp ((φ x t : ℂ) * Complex.I) := by
  rfl

/-- Modulus identity `|u(x, t)| = r(x, t)` when `r(x, t) ≥ 0` (`\eqref{eq02}`). -/
theorem polarWave_norm {r φ : ℝ → ℝ → ℝ} {x t : ℝ} (hr : 0 ≤ r x t) :
    ‖polarWave r φ x t‖ = r x t := by
  simp only [polarWave_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Dispersion flux evaluated on `polarWave r φ` when `r(x, t) ≥ 0`:
`f(|u|) u = h(x, t) e^{i \varphi(x, t)}` with `h = r f(r)`. -/
theorem nlsDispersion_polarWave {f : ℝ → ℝ} {r φ : ℝ → ℝ → ℝ} {x t : ℝ} (hr : 0 ≤ r x t) :
    nlsDispersion f (polarWave r φ) x t =
      ((r x t * f (r x t) : ℝ) : ℂ) * Complex.exp ((φ x t : ℂ) * Complex.I) := by
  rw [nlsDispersion_apply, polarWave_norm hr, polarWave_apply, Complex.ofReal_mul]
  ring

/-- Bundled partial-derivative data on `S` for the amplitude `r(x, t)`, phase `\varphi(x, t)`,
and flux amplitude `h(x, t) = r(x, t) f(r(x, t))`. -/
def HasPolarDerivDataOn (S : Set (ℝ × ℝ)) (f : ℝ → ℝ)
    (r φ rt rx rxx φt φx φxx h hx hxx : ℝ → ℝ → ℝ) : Prop :=
  ∀ p ∈ S,
    0 ≤ r p.1 p.2 ∧
    h p.1 p.2 = r p.1 p.2 * f (r p.1 p.2) ∧
    HasDerivAt (fun s ↦ r p.1 s) (rt p.1 p.2) p.2 ∧
    HasDerivAt (fun s ↦ φ p.1 s) (φt p.1 p.2) p.2 ∧
    HasDerivAt (fun y ↦ r y p.2) (rx p.1 p.2) p.1 ∧
    HasDerivAt (fun y ↦ φ y p.2) (φx p.1 p.2) p.1 ∧
    HasDerivAt (fun y ↦ rx y p.2) (rxx p.1 p.2) p.1 ∧
    HasDerivAt (fun y ↦ φx y p.2) (φxx p.1 p.2) p.1 ∧
    HasDerivAt (fun y ↦ h y p.2) (hx p.1 p.2) p.1 ∧
    HasDerivAt (fun y ↦ hx y p.2) (hxx p.1 p.2) p.1

/-- Unfolding lemma for `HasPolarDerivDataOn`. -/
theorem hasPolarDerivDataOn_iff (S : Set (ℝ × ℝ)) (f : ℝ → ℝ)
    (r φ rt rx rxx φt φx φxx h hx hxx : ℝ → ℝ → ℝ) :
    HasPolarDerivDataOn S f r φ rt rx rxx φt φx φxx h hx hxx ↔
      ∀ p ∈ S,
        0 ≤ r p.1 p.2 ∧
        h p.1 p.2 = r p.1 p.2 * f (r p.1 p.2) ∧
        HasDerivAt (fun s ↦ r p.1 s) (rt p.1 p.2) p.2 ∧
        HasDerivAt (fun s ↦ φ p.1 s) (φt p.1 p.2) p.2 ∧
        HasDerivAt (fun y ↦ r y p.2) (rx p.1 p.2) p.1 ∧
        HasDerivAt (fun y ↦ φ y p.2) (φx p.1 p.2) p.1 ∧
        HasDerivAt (fun y ↦ rx y p.2) (rxx p.1 p.2) p.1 ∧
        HasDerivAt (fun y ↦ φx y p.2) (φxx p.1 p.2) p.1 ∧
        HasDerivAt (fun y ↦ h y p.2) (hx p.1 p.2) p.1 ∧
        HasDerivAt (fun y ↦ hx y p.2) (hxx p.1 p.2) p.1 :=
  Iff.rfl

/-- First derivative formula of `\eqref{eq03}`:
`u_t = (r_t + i r \varphi_t) e^{i \varphi}`. -/
theorem polarWave_hasDerivAt_t {r φ rt φt : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrt : HasDerivAt (fun s ↦ r x s) (rt x t) t)
    (hφt : HasDerivAt (fun s ↦ φ x s) (φt x t) t) :
    HasDerivAt (fun s ↦ polarWave r φ x s)
      (((rt x t : ℂ) + Complex.I * (r x t : ℂ) * (φt x t : ℂ)) *
        Complex.exp ((φ x t : ℂ) * Complex.I)) t := by
  have hrC : HasDerivAt (fun s ↦ (r x s : ℂ)) (rt x t : ℂ) t := hrt.ofReal_comp
  have hφC : HasDerivAt (fun s ↦ (φ x s : ℂ) * Complex.I) ((φt x t : ℂ) * Complex.I) t :=
    hφt.ofReal_comp.mul_const Complex.I
  have hexp : HasDerivAt (fun s ↦ Complex.exp ((φ x s : ℂ) * Complex.I))
      (Complex.exp ((φ x t : ℂ) * Complex.I) * ((φt x t : ℂ) * Complex.I)) t :=
    (Complex.hasDerivAt_exp _).comp t hφC
  have hprod := hrC.mul hexp
  refine hprod.congr_deriv ?_
  ring

/-- First spatial derivative formula of `\eqref{eq03}`:
`[f(|u|) u]_x = (h_x + i h \varphi_x) e^{i \varphi}` for `h = r f(r)`. -/
theorem nlsDispersion_polarWave_hasDerivAt_x {f : ℝ → ℝ} {r φ h hx φx : ℝ → ℝ → ℝ} {x t : ℝ}
    (hr : ∀ᶠ y in nhds x, 0 ≤ r y t)
    (hh_eq : ∀ᶠ y in nhds x, h y t = r y t * f (r y t))
    (hhx : HasDerivAt (fun y ↦ h y t) (hx x t) x)
    (hφx : HasDerivAt (fun y ↦ φ y t) (φx x t) x) :
    HasDerivAt (fun y ↦ nlsDispersion f (polarWave r φ) y t)
      (((hx x t : ℂ) + Complex.I * (h x t : ℂ) * (φx x t : ℂ)) *
        Complex.exp ((φ x t : ℂ) * Complex.I)) x := by
  have hhC : HasDerivAt (fun y ↦ (h y t : ℂ)) (hx x t : ℂ) x := hhx.ofReal_comp
  have hφC : HasDerivAt (fun y ↦ (φ y t : ℂ) * Complex.I) ((φx x t : ℂ) * Complex.I) x :=
    hφx.ofReal_comp.mul_const Complex.I
  have hexp : HasDerivAt (fun y ↦ Complex.exp ((φ y t : ℂ) * Complex.I))
      (Complex.exp ((φ x t : ℂ) * Complex.I) * ((φx x t : ℂ) * Complex.I)) x :=
    (Complex.hasDerivAt_exp _).comp x hφC
  have hprod := hhC.mul hexp
  have hev : (fun y ↦ nlsDispersion f (polarWave r φ) y t) =ᶠ[nhds x]
      (fun y ↦ (h y t : ℂ) * Complex.exp ((φ y t : ℂ) * Complex.I)) := by
    filter_upwards [hr, hh_eq] with y hry hhy
    rw [nlsDispersion_polarWave hry, hhy]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Second spatial derivative formula of `\eqref{eq03}`:
`[f(|u|) u]_{xx} = [h_{xx} - h \varphi_x^2 + i(2 h_x \varphi_x + h \varphi_{xx})] e^{i \varphi}`. -/
theorem nlsDispersion_polarWave_hasSecondDerivAt_x {f : ℝ → ℝ}
    {r φ h hx hxx φx φxx : ℝ → ℝ → ℝ} {x t : ℝ}
    (h1 : ∀ᶠ y in nhds x,
      HasDerivAt (fun z ↦ nlsDispersion f (polarWave r φ) z t)
        (((hx y t : ℂ) + Complex.I * (h y t : ℂ) * (φx y t : ℂ)) *
          Complex.exp ((φ y t : ℂ) * Complex.I)) y)
    (hhx : HasDerivAt (fun y ↦ h y t) (hx x t) x)
    (hhxx : HasDerivAt (fun y ↦ hx y t) (hxx x t) x)
    (hφx : HasDerivAt (fun y ↦ φ y t) (φx x t) x)
    (hφxx : HasDerivAt (fun y ↦ φx y t) (φxx x t) x) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ nlsDispersion f (polarWave r φ) z t) y)
      ((((hxx x t - h x t * (φx x t) ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * hx x t * φx x t + h x t * φxx x t : ℝ) : ℂ)) *
        Complex.exp ((φ x t : ℂ) * Complex.I)) x := by
  have hhC : HasDerivAt (fun y ↦ (h y t : ℂ)) (hx x t : ℂ) x := hhx.ofReal_comp
  have hhxC : HasDerivAt (fun y ↦ (hx y t : ℂ)) (hxx x t : ℂ) x := hhxx.ofReal_comp
  have hφxC : HasDerivAt (fun y ↦ (φx y t : ℂ)) (φxx x t : ℂ) x := hφxx.ofReal_comp
  have hmul_term : HasDerivAt (fun y ↦ Complex.I * (h y t : ℂ) * (φx y t : ℂ))
      (Complex.I * (hx x t : ℂ) * (φx x t : ℂ) + Complex.I * (h x t : ℂ) * (φxx x t : ℂ)) x := by
    have hm := (hhC.const_mul Complex.I).mul hφxC
    refine hm.congr_deriv ?_
    ring
  have hcoef : HasDerivAt (fun y ↦ (hx y t : ℂ) + Complex.I * (h y t : ℂ) * (φx y t : ℂ))
      ((hxx x t : ℂ) + Complex.I * (hx x t : ℂ) * (φx x t : ℂ) +
        Complex.I * (h x t : ℂ) * (φxx x t : ℂ)) x := by
    have ha := hhxC.add hmul_term
    refine ha.congr_deriv ?_
    ring
  have hφC : HasDerivAt (fun y ↦ (φ y t : ℂ) * Complex.I) ((φx x t : ℂ) * Complex.I) x :=
    hφx.ofReal_comp.mul_const Complex.I
  have hexp : HasDerivAt (fun y ↦ Complex.exp ((φ y t : ℂ) * Complex.I))
      (Complex.exp ((φ x t : ℂ) * Complex.I) * ((φx x t : ℂ) * Complex.I)) x :=
    (Complex.hasDerivAt_exp _).comp x hφC
  have hprod := hcoef.mul hexp
  have hev : (fun y ↦ deriv (fun z ↦ nlsDispersion f (polarWave r φ) z t) y) =ᶠ[nhds x]
      (fun y ↦ ((hx y t : ℂ) + Complex.I * (h y t : ℂ) * (φx y t : ℂ)) *
        Complex.exp ((φ y t : ℂ) * Complex.I)) :=
    h1.mono fun y hy ↦ hy.deriv
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Coupled system of two real PDEs (`\eqref{eq04}`) obtained by substituting
`u = r e^{i\varphi}` into `\eqref{eq01}` and separating real and imaginary parts:
`-r \varphi_t + h_{xx} - h \varphi_x^2 + r g(r) = 0` and
`r_t + 2 h_x \varphi_x + h \varphi_{xx} = 0`, where `h(x, t) = r(x, t) f(r(x, t))`. -/
def IsRealPDESystemSolutionOn (S : Set (ℝ × ℝ)) (f g : ℝ → ℝ) (r φ : ℝ → ℝ → ℝ) : Prop :=
  let h : ℝ → ℝ → ℝ := fun x t ↦ r x t * f (r x t)
  ∀ p ∈ S,
    0 ≤ r p.1 p.2 ∧
    DifferentiableAt ℝ (fun s ↦ r p.1 s) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ φ p.1 s) p.2 ∧
    DifferentiableAt ℝ (fun y ↦ φ y p.2) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ φ z p.2) y) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ h y p.2) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ h z p.2) y) p.1 ∧
    -r p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2 +
      deriv (fun y ↦ deriv (fun z ↦ h z p.2) y) p.1 -
      h p.1 p.2 * (deriv (fun y ↦ φ y p.2) p.1) ^ 2 +
      r p.1 p.2 * g (r p.1 p.2) = 0 ∧
    deriv (fun s ↦ r p.1 s) p.2 +
      2 * deriv (fun y ↦ h y p.2) p.1 * deriv (fun y ↦ φ y p.2) p.1 +
      h p.1 p.2 * deriv (fun y ↦ deriv (fun z ↦ φ z p.2) y) p.1 = 0

/-- Unfolding lemma for `IsRealPDESystemSolutionOn`. -/
theorem isRealPDESystemSolutionOn_iff (S : Set (ℝ × ℝ)) (f g : ℝ → ℝ) (r φ : ℝ → ℝ → ℝ) :
    IsRealPDESystemSolutionOn S f g r φ ↔
      ∀ p ∈ S,
        0 ≤ r p.1 p.2 ∧
        DifferentiableAt ℝ (fun s ↦ r p.1 s) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ φ p.1 s) p.2 ∧
        DifferentiableAt ℝ (fun y ↦ φ y p.2) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ φ z p.2) y) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ r y p.2 * f (r y p.2)) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ r z p.2 * f (r z p.2)) y) p.1 ∧
        -r p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2 +
          deriv (fun y ↦ deriv (fun z ↦ r z p.2 * f (r z p.2)) y) p.1 -
          (r p.1 p.2 * f (r p.1 p.2)) * (deriv (fun y ↦ φ y p.2) p.1) ^ 2 +
          r p.1 p.2 * g (r p.1 p.2) = 0 ∧
        deriv (fun s ↦ r p.1 s) p.2 +
          2 * deriv (fun y ↦ r y p.2 * f (r y p.2)) p.1 * deriv (fun y ↦ φ y p.2) p.1 +
          (r p.1 p.2 * f (r p.1 p.2)) * deriv (fun y ↦ deriv (fun z ↦ φ z p.2) y) p.1 = 0 :=
  Iff.rfl

/-- Equivalence between the complex GNLSE `\eqref{eq01}` for `u = r e^{i\varphi}` and the
coupled real PDE system `\eqref{eq04}` on any open domain `S` carrying polar derivative data. -/
theorem isGNLSESolutionOn_polarWave_iff_of_hasPolarDerivDataOn {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) {f g : ℝ → ℝ} {r φ rt rx rxx φt φx φxx h hx hxx : ℝ → ℝ → ℝ}
    (hdata : HasPolarDerivDataOn S f r φ rt rx rxx φt φx φxx h hx hxx) :
    IsGNLSESolutionOn S f g (polarWave r φ) ↔
      ∀ p ∈ S,
        (-r p.1 p.2 * φt p.1 p.2 + hxx p.1 p.2 - h p.1 p.2 * (φx p.1 p.2) ^ 2 +
          r p.1 p.2 * g (r p.1 p.2) = 0) ∧
        (rt p.1 p.2 + 2 * hx p.1 p.2 * φx p.1 p.2 + h p.1 p.2 * φxx p.1 p.2 = 0) := by
  have hnhds_x : ∀ p ∈ S, ∀ᶠ y in nhds p.1, (y, p.2) ∈ S :=
    fun p hp ↦ (hS.preimage (Continuous.prodMk_left p.2)).eventually_mem hp
  have h1_all : ∀ p ∈ S,
      HasDerivAt (fun y ↦ nlsDispersion f (polarWave r φ) y p.2)
        (((hx p.1 p.2 : ℂ) + Complex.I * (h p.1 p.2 : ℂ) * (φx p.1 p.2 : ℂ)) *
          Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)) p.1 := by
    intro p hp
    obtain ⟨_, _, _, _, _, hφx, _, _, hhx, _⟩ := hdata p hp
    exact nlsDispersion_polarWave_hasDerivAt_x
      ((hnhds_x p hp).mono fun y hy ↦ (hdata (y, p.2) hy).1)
      ((hnhds_x p hp).mono fun y hy ↦ (hdata (y, p.2) hy).2.1)
      hhx hφx
  have h2_all : ∀ p ∈ S,
      HasDerivAt (fun y ↦ deriv (fun z ↦ nlsDispersion f (polarWave r φ) z p.2) y)
        ((((hxx p.1 p.2 - h p.1 p.2 * (φx p.1 p.2) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * hx p.1 p.2 * φx p.1 p.2 + h p.1 p.2 * φxx p.1 p.2 : ℝ) : ℂ)) *
          Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)) p.1 := by
    intro p hp
    obtain ⟨_, _, _, _, _, hφx, _, hφxx, hhx, hhxx⟩ := hdata p hp
    exact nlsDispersion_polarWave_hasSecondDerivAt_x
      ((hnhds_x p hp).mono fun y hy ↦ h1_all (y, p.2) hy)
      hhx hhxx hφx hφxx
  constructor
  · intro hsol p hp
    obtain ⟨hr0, _, hrt, hφt, _, _, _, _, _, _⟩ := hdata p hp
    have hut := polarWave_hasDerivAt_t hrt hφt
    have hmain := (hsol p hp).2.2.2
    rw [hut.deriv, (h2_all p hp).deriv, polarWave_norm hr0, polarWave_apply] at hmain
    set E := Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)
    set R0 : ℝ := -r p.1 p.2 * φt p.1 p.2 + hxx p.1 p.2 - h p.1 p.2 * (φx p.1 p.2) ^ 2 +
      r p.1 p.2 * g (r p.1 p.2)
    set I0 : ℝ := rt p.1 p.2 + 2 * hx p.1 p.2 * φx p.1 p.2 + h p.1 p.2 * φxx p.1 p.2
    have hfac : ((R0 : ℂ) + Complex.I * (I0 : ℂ)) * E = 0 := by
      rw [← hmain]
      simp only [R0, I0]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hzero : (R0 : ℂ) + Complex.I * (I0 : ℂ) = 0 :=
      (mul_eq_zero.mp hfac).resolve_right (Complex.exp_ne_zero _)
    have hre := congrArg Complex.re hzero
    have him := congrArg Complex.im hzero
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_self, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre him
    exact ⟨hre, him⟩
  · intro hsys
    let wx : ℝ → ℝ → ℂ := fun y s ↦
      ((hx y s : ℂ) + Complex.I * (h y s : ℂ) * (φx y s : ℂ)) *
        Complex.exp ((φ y s : ℂ) * Complex.I)
    let ut : ℝ → ℝ → ℂ := fun y s ↦
      ((rt y s : ℂ) + Complex.I * (r y s : ℂ) * (φt y s : ℂ)) *
        Complex.exp ((φ y s : ℂ) * Complex.I)
    let wxx : ℝ → ℝ → ℂ := fun y s ↦
      (((hxx y s - h y s * (φx y s) ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * hx y s * φx y s + h y s * φxx y s : ℝ) : ℂ)) *
        Complex.exp ((φ y s : ℂ) * Complex.I)
    refine isGNLSESolutionOn_of_hasDerivAt (ut := ut) (wx := wx) (wxx := wxx)
      (fun p hp ↦ by
        obtain ⟨_, _, hrt, hφt, _, _, _, _, _, _⟩ := hdata p hp
        exact polarWave_hasDerivAt_t hrt hφt)
      (fun p hp ↦ (hnhds_x p hp).mono fun y hy ↦ h1_all (y, p.2) hy)
      (fun p hp ↦ (h2_all p hp).congr_of_eventuallyEq
        ((hnhds_x p hp).mono fun y hy ↦ (h1_all (y, p.2) hy).deriv.symm)) ?_
    intro p hp
    obtain ⟨hr0, _, _, _, _, _, _, _, _, _⟩ := hdata p hp
    obtain ⟨hre, him⟩ := hsys p hp
    rw [polarWave_norm hr0, polarWave_apply]
    set E := Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)
    have hid : Complex.I * ut p.1 p.2 + wxx p.1 p.2 +
        (g (r p.1 p.2) : ℂ) * ((r p.1 p.2 : ℂ) * E) =
        (((-r p.1 p.2 * φt p.1 p.2 + hxx p.1 p.2 - h p.1 p.2 * (φx p.1 p.2) ^ 2 +
            r p.1 p.2 * g (r p.1 p.2) : ℝ) : ℂ) +
          Complex.I * ((rt p.1 p.2 + 2 * hx p.1 p.2 * φx p.1 p.2 +
            h p.1 p.2 * φxx p.1 p.2 : ℝ) : ℂ)) * E := by
      simp only [ut, wxx, E]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hid, hre, him]
    simp

/-- Equivalence between `IsRealPDESystemSolutionOn` and the pointwise algebraic system on `S`
in the presence of `HasPolarDerivDataOn`. -/
theorem isRealPDESystemSolutionOn_iff_of_hasPolarDerivDataOn {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) {f g : ℝ → ℝ} {r φ rt rx rxx φt φx φxx h hx hxx : ℝ → ℝ → ℝ}
    (hdata : HasPolarDerivDataOn S f r φ rt rx rxx φt φx φxx h hx hxx) :
    IsRealPDESystemSolutionOn S f g r φ ↔
      ∀ p ∈ S,
        (-r p.1 p.2 * φt p.1 p.2 + hxx p.1 p.2 - h p.1 p.2 * (φx p.1 p.2) ^ 2 +
          r p.1 p.2 * g (r p.1 p.2) = 0) ∧
        (rt p.1 p.2 + 2 * hx p.1 p.2 * φx p.1 p.2 + h p.1 p.2 * φxx p.1 p.2 = 0) := by
  have hnhds_x : ∀ p ∈ S, ∀ᶠ y in nhds p.1, (y, p.2) ∈ S :=
    fun p hp ↦ (hS.preimage (Continuous.prodMk_left p.2)).eventually_mem hp
  have hev_h : ∀ p ∈ S, (fun y ↦ r y p.2 * f (r y p.2)) =ᶠ[nhds p.1] (fun y ↦ h y p.2) :=
    fun p hp ↦ (hnhds_x p hp).mono fun y hy ↦ (hdata (y, p.2) hy).2.1.symm
  have hev_hx : ∀ p ∈ S,
      (fun y ↦ deriv (fun z ↦ r z p.2 * f (r z p.2)) y) =ᶠ[nhds p.1] (fun y ↦ hx y p.2) :=
    fun p hp ↦ (hnhds_x p hp).mono fun y hy ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, hhx_y, _⟩ := hdata (y, p.2) hy
      exact (hhx_y.congr_of_eventuallyEq (hev_h (y, p.2) hy)).deriv
  have hev_φx : ∀ p ∈ S, (fun y ↦ deriv (fun z ↦ φ z p.2) y) =ᶠ[nhds p.1] (fun y ↦ φx y p.2) :=
    fun p hp ↦ (hnhds_x p hp).mono fun y hy ↦ by
      obtain ⟨_, _, _, _, _, hφx_y, _, _, _, _⟩ := hdata (y, p.2) hy
      exact hφx_y.deriv
  constructor
  · intro hsol p hp
    obtain ⟨_, hh_eq, hrt, hφt, _, hφx, _, hφxx, hhx, hhxx⟩ := hdata p hp
    have hh1 : HasDerivAt (fun y ↦ r y p.2 * f (r y p.2)) (hx p.1 p.2) p.1 :=
      hhx.congr_of_eventuallyEq (hev_h p hp)
    have hh2 : HasDerivAt (fun y ↦ deriv (fun z ↦ r z p.2 * f (r z p.2)) y) (hxx p.1 p.2) p.1 :=
      hhxx.congr_of_eventuallyEq (hev_hx p hp)
    have hφ2 : HasDerivAt (fun y ↦ deriv (fun z ↦ φ z p.2) y) (φxx p.1 p.2) p.1 :=
      hφxx.congr_of_eventuallyEq (hev_φx p hp)
    obtain ⟨_, _, _, _, _, _, _, heq1, heq2⟩ := hsol p hp
    dsimp only at heq1 heq2
    rw [hφt.deriv, hh2.deriv, hφx.deriv, ← hh_eq] at heq1
    rw [hrt.deriv, hh1.deriv, hφx.deriv, hφ2.deriv, ← hh_eq] at heq2
    exact ⟨heq1, heq2⟩
  · intro hsys p hp
    obtain ⟨hr0, hh_eq, hrt, hφt, _, hφx, _, hφxx, hhx, hhxx⟩ := hdata p hp
    have hh1 : HasDerivAt (fun y ↦ r y p.2 * f (r y p.2)) (hx p.1 p.2) p.1 :=
      hhx.congr_of_eventuallyEq (hev_h p hp)
    have hh2 : HasDerivAt (fun y ↦ deriv (fun z ↦ r z p.2 * f (r z p.2)) y) (hxx p.1 p.2) p.1 :=
      hhxx.congr_of_eventuallyEq (hev_hx p hp)
    have hφ2 : HasDerivAt (fun y ↦ deriv (fun z ↦ φ z p.2) y) (φxx p.1 p.2) p.1 :=
      hφxx.congr_of_eventuallyEq (hev_φx p hp)
    obtain ⟨heq1, heq2⟩ := hsys p hp
    refine ⟨hr0, hrt.differentiableAt, hφt.differentiableAt,
      hφx.differentiableAt, hφ2.differentiableAt, hh1.differentiableAt,
      hh2.differentiableAt, ?_, ?_⟩
    · dsimp only
      rw [hφt.deriv, hh2.deriv, hφx.deriv, ← hh_eq]
      exact heq1
    · dsimp only
      rw [hrt.deriv, hh1.deriv, hφx.deriv, hφ2.deriv, ← hh_eq]
      exact heq2

/-- Direct equivalence
`IsGNLSESolutionOn S f g (polarWave r φ) ↔ IsRealPDESystemSolutionOn S f g r φ`
(`Section 2.2`, `\eqref{eq01}` `\leftrightarrow` `\eqref{eq04}`). -/
theorem isGNLSESolutionOn_polarWave_iff {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) {f g : ℝ → ℝ} {r φ rt rx rxx φt φx φxx h hx hxx : ℝ → ℝ → ℝ}
    (hdata : HasPolarDerivDataOn S f r φ rt rx rxx φt φx φxx h hx hxx) :
    IsGNLSESolutionOn S f g (polarWave r φ) ↔ IsRealPDESystemSolutionOn S f g r φ :=
  (isGNLSESolutionOn_polarWave_iff_of_hasPolarDerivDataOn hS hdata).trans
    (isRealPDESystemSolutionOn_iff_of_hasPolarDerivDataOn hS hdata).symm

/-- Conservation law (`Remark 2`, `\eqref{eq04a}`): for `H(r) = \int h(r)\,dr` with
`H'(r) = h(r) = r f(r)`, the second equation `r_t + 2 h_x \varphi_x + h \varphi_{xx} = 0`
implies the divergence conservation law `H_t + (h^2 \varphi_x)_x = 0`. -/
theorem conservation_law_of_real_pde {f : ℝ → ℝ} {H : ℝ → ℝ}
    (hH : ∀ ρ, HasDerivAt H (ρ * f ρ) ρ)
    {r rt h hx φx φxx : ℝ → ℝ → ℝ} {x t : ℝ}
    (hh_eq : ∀ y, h y t = r y t * f (r y t))
    (hrt : HasDerivAt (fun s ↦ r x s) (rt x t) t)
    (hhx : HasDerivAt (fun y ↦ h y t) (hx x t) x)
    (hφxx : HasDerivAt (fun y ↦ φx y t) (φxx x t) x)
    (heq2 : rt x t + 2 * hx x t * φx x t + h x t * φxx x t = 0) :
    HasDerivAt (fun s ↦ H (r x s)) (h x t * rt x t) t ∧
    HasDerivAt (fun y ↦ h y t ^ 2 * φx y t)
      (2 * h x t * hx x t * φx x t + h x t ^ 2 * φxx x t) x ∧
    h x t * rt x t + (2 * h x t * hx x t * φx x t + h x t ^ 2 * φxx x t) = 0 := by
  have hHt : HasDerivAt (fun s ↦ H (r x s)) (h x t * rt x t) t := by
    rw [hh_eq x]
    exact (hH (r x t)).comp t hrt
  have hflux : HasDerivAt (fun y ↦ h y t ^ 2 * φx y t)
      (2 * h x t * hx x t * φx x t + h x t ^ 2 * φxx x t) x := by
    have hh2 : HasDerivAt (fun y ↦ h y t ^ 2) (2 * h x t * hx x t) x := by
      have hp : HasDerivAt (fun y ↦ h y t * h y t) (hx x t * h x t + h x t * hx x t) x :=
        hhx.mul hhx
      refine (hp.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
      ext y
      ring
    have hmul := hh2.mul hφxx
    refine hmul.congr_deriv ?_
    ring
  refine ⟨hHt, hflux, ?_⟩
  linear_combination h x t * heq2

/-- Discrete and continuous Lie symmetries of `\eqref{eq01}` (`Section 2.1`, `\eqref{eq01**}`):
if `u(x, t)` solves `\eqref{eq01}` on an open domain `S`, then
`\bar{u}(x, t) = \varepsilon_1 e^{i C_1} u(\varepsilon_2 x + C_2, t + C_3)`
with `\varepsilon_1, \varepsilon_2 \in \{-1, 1\}` and `C_1, C_2, C_3 \in \mathbb{R}` also solves
`\eqref{eq01}` on the pulled-back domain. -/
theorem isGNLSESolutionOn_symmetry {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {f g : ℝ → ℝ} {u : ℝ → ℝ → ℂ}
    (hu : IsGNLSESolutionOn S f g u) {ε₁ ε₂ C₁ C₂ C₃ : ℝ}
    (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1) :
    IsGNLSESolutionOn {p : ℝ × ℝ | (ε₂ * p.1 + C₂, p.2 + C₃) ∈ S} f g
      (fun x t ↦ (ε₁ : ℂ) * Complex.exp ((C₁ : ℂ) * Complex.I) * u (ε₂ * x + C₂) (t + C₃)) := by
  set α : ℂ := (ε₁ : ℂ) * Complex.exp ((C₁ : ℂ) * Complex.I)
  have hα_norm : ‖α‖ = 1 := by
    have hε₁_abs : |ε₁| = 1 := by
      rcases sq_eq_one_iff.mp hε₁ with rfl | rfl <;> norm_num
    simp only [α, norm_mul, Complex.norm_real, Real.norm_eq_abs, hε₁_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  set uBar : ℝ → ℝ → ℂ := fun x t ↦ α * u (ε₂ * x + C₂) (t + C₃)
  have hnorm_uBar : ∀ x t, ‖uBar x t‖ = ‖u (ε₂ * x + C₂) (t + C₃)‖ := by
    intro x t
    simp only [uBar, norm_mul, hα_norm, one_mul]
  have hdisp_uBar : ∀ x t, nlsDispersion f uBar x t =
      α * nlsDispersion f u (ε₂ * x + C₂) (t + C₃) := by
    intro x t
    simp only [nlsDispersion_apply, hnorm_uBar, uBar]
    ring
  intro p hp
  obtain ⟨hut_diff, hwx_diff, hwxx_diff, heq⟩ := hu (ε₂ * p.1 + C₂, p.2 + C₃) hp
  have hshift_t : HasDerivAt (fun s ↦ s + C₃) 1 p.2 := (hasDerivAt_id p.2).add_const C₃
  have hut : HasDerivAt (fun s ↦ uBar p.1 s)
      (α * deriv (fun s ↦ u (ε₂ * p.1 + C₂) s) (p.2 + C₃)) p.2 := by
    have hd := (hut_diff.hasDerivAt.scomp p.2 hshift_t).const_mul α
    refine hd.congr_deriv ?_
    simp [one_smul]
  have hshift_x : ∀ y, HasDerivAt (fun z ↦ ε₂ * z + C₂) ε₂ y := by
    intro y
    have hd := ((hasDerivAt_id y).const_mul ε₂).add_const C₂
    refine hd.congr_deriv ?_
    ring
  have hwx_y : ∀ y, DifferentiableAt ℝ (fun z ↦ nlsDispersion f u z (p.2 + C₃)) (ε₂ * y + C₂) →
      HasDerivAt (fun z ↦ nlsDispersion f uBar z p.2)
        (α * (ε₂ • deriv (fun z ↦ nlsDispersion f u z (p.2 + C₃)) (ε₂ * y + C₂))) y := by
    intro y hy
    have hd := (hy.hasDerivAt.scomp y (hshift_x y)).const_mul α
    have heq_fn : (fun z ↦ α * ((fun w ↦ nlsDispersion f u w (p.2 + C₃)) ∘
        fun z ↦ ε₂ * z + C₂) z) = fun z ↦ nlsDispersion f uBar z p.2 := by
      ext z
      exact (hdisp_uBar z p.2).symm
    exact heq_fn ▸ hd
  have hwx_p : HasDerivAt (fun z ↦ nlsDispersion f uBar z p.2)
      (α * (ε₂ • deriv (fun z ↦ nlsDispersion f u z (p.2 + C₃)) (ε₂ * p.1 + C₂))) p.1 :=
    hwx_y p.1 hwx_diff
  have hwxx : HasDerivAt (fun y ↦ deriv (fun z ↦ nlsDispersion f uBar z p.2) y)
      (α * deriv (fun y ↦ deriv (fun z ↦ nlsDispersion f u z (p.2 + C₃)) y) (ε₂ * p.1 + C₂))
      p.1 := by
    have hd := hwxx_diff.hasDerivAt.scomp p.1 (hshift_x p.1)
    have hcomp := (hd.const_smul ε₂).const_mul α
    have hcomp' : HasDerivAt
        (fun y ↦ α * (ε₂ • deriv (fun z ↦ nlsDispersion f u z (p.2 + C₃)) (ε₂ * y + C₂)))
        (α * deriv (fun y ↦ deriv (fun z ↦ nlsDispersion f u z (p.2 + C₃)) y) (ε₂ * p.1 + C₂))
        p.1 := by
      refine hcomp.congr_deriv ?_
      rw [smul_smul, ← sq, hε₂, one_smul]
    have hev : (fun y ↦ deriv (fun z ↦ nlsDispersion f uBar z p.2) y) =ᶠ[nhds p.1]
        (fun y ↦ α * (ε₂ • deriv (fun z ↦ nlsDispersion f u z (p.2 + C₃)) (ε₂ * y + C₂))) := by
      have hsub : ∀ᶠ w in nhds (ε₂ * p.1 + C₂), (w, p.2 + C₃) ∈ S :=
        (hS.preimage (Continuous.prodMk_left (p.2 + C₃))).eventually_mem hp
      have hpull : ∀ᶠ y in nhds p.1, (ε₂ * y + C₂, p.2 + C₃) ∈ S :=
        (hshift_x p.1).continuousAt.eventually hsub
      exact hpull.mono fun y hy ↦ (hwx_y y (hu _ hy).2.1).deriv
    exact hcomp'.congr_of_eventuallyEq hev
  refine ⟨hut.differentiableAt, hwx_p.differentiableAt, hwxx.differentiableAt, ?_⟩
  rw [hut.deriv, hwxx.deriv, hnorm_uBar]
  calc
    Complex.I * (α * deriv (fun s ↦ u (ε₂ * p.1 + C₂) s) (p.2 + C₃)) +
        α * deriv (fun y ↦ deriv (fun z ↦ nlsDispersion f u z (p.2 + C₃)) y) (ε₂ * p.1 + C₂) +
        (g ‖u (ε₂ * p.1 + C₂) (p.2 + C₃)‖ : ℂ) * (α * u (ε₂ * p.1 + C₂) (p.2 + C₃))
      = α * (Complex.I * deriv (fun s ↦ u (ε₂ * p.1 + C₂) s) (p.2 + C₃) +
          deriv (fun y ↦ deriv (fun z ↦ nlsDispersion f u z (p.2 + C₃)) y) (ε₂ * p.1 + C₂) +
          (g ‖u (ε₂ * p.1 + C₂) (p.2 + C₃)‖ : ℂ) * u (ε₂ * p.1 + C₂) (p.2 + C₃)) := by ring
    _ = α * 0 := by rw [heq]
    _ = 0 := mul_zero α

/-- Traveling-wave reduction (`Section 2.1`, lines 305--306): `u(x, t) = U(x - \lambda t)`
satisfies `\eqref{eq01}` on `S` if and only if `U(z)` satisfies the complex traveling-wave ODE
`-i \lambda U'(z) + [f(|U(z)|) U(z)]'' + g(|U(z)|) U(z) = 0` at `z = x - \lambda t`. -/
theorem isGNLSESolutionOn_travelingWave_iff {S : Set (ℝ × ℝ)} {f g : ℝ → ℝ} {U : ℝ → ℂ} {lam : ℝ}
    (hU : ∀ p ∈ S,
      DifferentiableAt ℝ U (p.1 - lam * p.2) ∧
      (∀ᶠ z in nhds (p.1 - lam * p.2), DifferentiableAt ℝ (fun w ↦ (f ‖U w‖ : ℂ) * U w) z) ∧
      DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ (f ‖U w‖ : ℂ) * U w) z) (p.1 - lam * p.2)) :
    IsGNLSESolutionOn S f g (fun x t ↦ U (x - lam * t)) ↔
      ∀ p ∈ S,
        -Complex.I * (lam : ℂ) * deriv U (p.1 - lam * p.2) +
          deriv (fun z ↦ deriv (fun w ↦ (f ‖U w‖ : ℂ) * U w) z) (p.1 - lam * p.2) +
          (g ‖U (p.1 - lam * p.2)‖ : ℂ) * U (p.1 - lam * p.2) = 0 := by
  have hut : ∀ p ∈ S, HasDerivAt (fun s ↦ U (p.1 - lam * s))
      ((-lam) • deriv U (p.1 - lam * p.2)) p.2 := by
    intro p hp
    have ht : HasDerivAt (fun s ↦ p.1 - lam * s) (-lam) p.2 := by
      have hd := (hasDerivAt_const p.2 p.1).sub ((hasDerivAt_id p.2).const_mul lam)
      refine hd.congr_deriv ?_
      ring
    exact (hU p hp).1.hasDerivAt.scomp p.2 ht
  have hwx : ∀ p ∈ S,
      HasDerivAt (fun y ↦ nlsDispersion f (fun x t ↦ U (x - lam * t)) y p.2)
        ((1 : ℝ) • deriv (fun w ↦ (f ‖U w‖ : ℂ) * U w) (p.1 - lam * p.2)) p.1 := by
    intro p hp
    have hx : HasDerivAt (fun y ↦ y - lam * p.2) 1 p.1 := (hasDerivAt_id p.1).sub_const _
    exact (hU p hp).2.1.self_of_nhds.hasDerivAt.scomp p.1 hx
  have hwxx : ∀ p ∈ S,
      HasDerivAt (fun y ↦ deriv (fun z ↦ nlsDispersion f (fun x t ↦ U (x - lam * t)) z p.2) y)
        ((1 : ℝ) • deriv (fun z ↦ deriv (fun w ↦ (f ‖U w‖ : ℂ) * U w) z) (p.1 - lam * p.2))
        p.1 := by
    intro p hp
    have hx : HasDerivAt (fun y ↦ y - lam * p.2) 1 p.1 := (hasDerivAt_id p.1).sub_const _
    have hcomp := (hU p hp).2.2.hasDerivAt.scomp p.1 hx
    have hev : (fun y ↦ deriv (fun z ↦ nlsDispersion f (fun x t ↦ U (x - lam * t)) z p.2) y)
        =ᶠ[nhds p.1] (fun y ↦ deriv (fun w ↦ (f ‖U w‖ : ℂ) * U w) (y - lam * p.2)) := by
      have hpull : ∀ᶠ y in nhds p.1,
          DifferentiableAt ℝ (fun w ↦ (f ‖U w‖ : ℂ) * U w) (y - lam * p.2) :=
        hx.continuousAt.eventually (hU p hp).2.1
      refine hpull.mono fun y hy ↦ ?_
      have hx_y : HasDerivAt (fun z ↦ z - lam * p.2) 1 y := (hasDerivAt_id y).sub_const _
      have hd_y := hy.hasDerivAt.scomp y hx_y
      simpa only [nlsDispersion_apply, Function.comp_def, one_smul] using hd_y.deriv
    exact hcomp.congr_of_eventuallyEq hev
  constructor
  · intro hsol p hp
    have heq := (hsol p hp).2.2.2
    rw [(hut p hp).deriv, (hwxx p hp).deriv, Complex.real_smul, one_smul] at heq
    push_cast at heq
    linear_combination heq
  · intro hode p hp
    refine ⟨(hut p hp).differentiableAt, (hwx p hp).differentiableAt,
      (hwxx p hp).differentiableAt, ?_⟩
    rw [(hut p hp).deriv, (hwxx p hp).deriv, Complex.real_smul, one_smul]
    push_cast
    linear_combination hode p hp

end

end Papers.arxiv_2411_13713
