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
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Constant-Amplitude and Spatial-Amplitude Exact Solutions (Sections 3.1 and 3.2 Case 1)

Formalization of Section 3.1 (`\label{eq05ab}`, lines 389--412)
and Section 3.2 Case 1 (`\label{eq30}`--`\label{eq53}`, Examples 1--4, lines 414--612) of
`main.tex`:

- Constant-amplitude traveling-wave classification and exact solutions (`\eqref{eq02aa}`,
  `\eqref{eq05ab}`, `\eqref{eq05abc}`, `\eqref{eq01*}`), including
  `constant_amplitude_phase_classification_of_isRealPDESystemSolution`.
- Generalized separation of variables for time-independent spatial amplitude `r = r(x)`
  (`\eqref{eq02ab}`, `\eqref{eq30}`, `\eqref{eq31}`).
- Case 1 autonomous ODE reduction `\eqref{eq08}`, phase quadrature `\eqref{eq07}`, stationary
  soliton specialization (`C_2 = 0`), degenerate linear `h(x) = a x + b` solution
  (`\eqref{eq70}`--`\eqref{eq53aa}`), implicit quadrature solution `\eqref{eq08**}`, constant
  potential solution (Example 1, `\eqref{eq80}`--`\eqref{eq07xx}`) with a concrete non-vacuity
  witness, and the inverse construction `\eqref{eq90}`--`\eqref{eq91}` with Examples 2--4
  (`\eqref{eq92}`--`\eqref{eq53}`).

## Source correspondence

- `main.tex` (`arXiv:2411.13713v2`), Section 3.1 (`lines 389--412`)
  and Section 3.2 Case 1 (`lines 414--612`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2411_13713

public section

private theorem isConst_of_deriv_eq_zero' {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : ∀ x, deriv f x = 0) (x y : ℝ) : f x = f y := by
  have hmono : Monotone f := monotone_of_deriv_nonneg hf fun z ↦ (hf' z).ge
  have hanti : Antitone f := antitone_of_deriv_nonpos hf fun z ↦ (hf' z).le
  rcases le_total x y with hxy | hyx
  · exact le_antisymm (hmono hxy) (hanti hxy)
  · exact le_antisymm (hanti hyx) (hmono hyx)

private theorem isGNLSESolutionOn_polarWave_of_derivs {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {f g : ℝ → ℝ} {r φ rt φt φx φxx h hx hxx : ℝ → ℝ → ℝ}
    (hr_nonneg : ∀ p ∈ S, 0 ≤ r p.1 p.2)
    (hh_eq : ∀ p ∈ S, h p.1 p.2 = r p.1 p.2 * f (r p.1 p.2))
    (hrt : ∀ p ∈ S, HasDerivAt (fun s ↦ r p.1 s) (rt p.1 p.2) p.2)
    (hφt : ∀ p ∈ S, HasDerivAt (fun s ↦ φ p.1 s) (φt p.1 p.2) p.2)
    (hφx : ∀ p ∈ S, HasDerivAt (fun y ↦ φ y p.2) (φx p.1 p.2) p.1)
    (hφxx : ∀ p ∈ S, HasDerivAt (fun y ↦ φx y p.2) (φxx p.1 p.2) p.1)
    (hhx : ∀ p ∈ S, HasDerivAt (fun y ↦ h y p.2) (hx p.1 p.2) p.1)
    (hhxx : ∀ p ∈ S, HasDerivAt (fun y ↦ hx y p.2) (hxx p.1 p.2) p.1)
    (heq1 : ∀ p ∈ S,
      -r p.1 p.2 * φt p.1 p.2 + hxx p.1 p.2 - h p.1 p.2 * (φx p.1 p.2) ^ 2 +
        r p.1 p.2 * g (r p.1 p.2) = 0)
    (heq2 : ∀ p ∈ S,
      rt p.1 p.2 + 2 * hx p.1 p.2 * φx p.1 p.2 + h p.1 p.2 * φxx p.1 p.2 = 0) :
    IsGNLSESolutionOn S f g (polarWave r φ) := by
  have hnhds_x : ∀ p ∈ S, ∀ᶠ y in nhds p.1, (y, p.2) ∈ S :=
    fun p hp ↦ (hS.preimage (Continuous.prodMk_left p.2)).eventually_mem hp
  have h1_all : ∀ p ∈ S,
      HasDerivAt (fun y ↦ nlsDispersion f (polarWave r φ) y p.2)
        (((hx p.1 p.2 : ℂ) + Complex.I * (h p.1 p.2 : ℂ) * (φx p.1 p.2 : ℂ)) *
          Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)) p.1 := fun p hp ↦
    nlsDispersion_polarWave_hasDerivAt_x
      ((hnhds_x p hp).mono fun y hy ↦ hr_nonneg (y, p.2) hy)
      ((hnhds_x p hp).mono fun y hy ↦ hh_eq (y, p.2) hy)
      (hhx p hp) (hφx p hp)
  have h2_all : ∀ p ∈ S,
      HasDerivAt (fun y ↦ deriv (fun z ↦ nlsDispersion f (polarWave r φ) z p.2) y)
        ((((hxx p.1 p.2 - h p.1 p.2 * (φx p.1 p.2) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * hx p.1 p.2 * φx p.1 p.2 + h p.1 p.2 * φxx p.1 p.2 : ℝ) : ℂ)) *
          Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)) p.1 := fun p hp ↦
    nlsDispersion_polarWave_hasSecondDerivAt_x
      ((hnhds_x p hp).mono fun y hy ↦ h1_all (y, p.2) hy)
      (hhx p hp) (hhxx p hp) (hφx p hp) (hφxx p hp)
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
    (fun p hp ↦ polarWave_hasDerivAt_t (hrt p hp) (hφt p hp))
    (fun p hp ↦ (hnhds_x p hp).mono fun y hy ↦ h1_all (y, p.2) hy)
    (fun p hp ↦ (h2_all p hp).congr_of_eventuallyEq
      ((hnhds_x p hp).mono fun y hy ↦ (h1_all (y, p.2) hy).deriv.symm)) ?_
  intro p hp
  rw [polarWave_norm (hr_nonneg p hp), polarWave_apply]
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
  rw [hid, heq1 p hp, heq2 p hp]
  simp

/-- Constant-amplitude phase classification (`Section 3.1`, `\eqref{eq02aa}`, lines 391--400):
when `r(x, t) = C_1 > 0` with `f(C_1) \ne 0`, any twice-differentiable phase `\varphi` solving the
coupled real PDE system `\eqref{eq04}` on `\mathbb{R}^2` has the affine form
`\varphi(x, t) = C_2 x + C_3 + (g(C_1) - C_2^2 f(C_1)) t`. -/
theorem constant_amplitude_phase_classification {f g : ℝ → ℝ} {C₁ : ℝ} {φ : ℝ → ℝ → ℝ}
    (hC₁ : 0 < C₁) (hfC₁ : f C₁ ≠ 0)
    (hφt : ∀ x t, DifferentiableAt ℝ (fun s ↦ φ x s) t)
    (hφx : ∀ x t, DifferentiableAt ℝ (fun y ↦ φ y t) x)
    (hφxx : ∀ x t, DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ φ z t) y) x)
    (heq1 : ∀ x t,
      -C₁ * deriv (fun s ↦ φ x s) t - (C₁ * f C₁) * (deriv (fun y ↦ φ y t) x) ^ 2 +
        C₁ * g C₁ = 0)
    (heq2 : ∀ x t,
      (C₁ * f C₁) * deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x = 0) :
    ∃ C₂ C₃, ∀ x t, φ x t = C₂ * x + C₃ + (g C₁ - C₂ ^ 2 * f C₁) * t := by
  have hφxx_zero : ∀ x t, deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x = 0 := fun x t ↦
    (mul_eq_zero.mp (heq2 x t)).resolve_left (mul_ne_zero hC₁.ne' hfC₁)
  set a : ℝ → ℝ := fun t ↦ deriv (fun z ↦ φ z t) 0
  have hφx_eq : ∀ x t, deriv (fun z ↦ φ z t) x = a t := fun x t ↦
    isConst_of_deriv_eq_zero' (fun y ↦ hφxx y t) (fun y ↦ hφxx_zero y t) x 0
  set b : ℝ → ℝ := fun t ↦ φ 0 t
  have hφ_lin : ∀ x t, φ x t = a t * x + b t := by
    intro x t
    let ψ : ℝ → ℝ := fun y ↦ φ y t - a t * y
    have hdiff_ψ : Differentiable ℝ ψ := fun y ↦
      (hφx y t).sub ((differentiableAt_id).const_mul (a t))
    have hderiv_ψ : ∀ y, deriv ψ y = 0 := by
      intro y
      have hd : HasDerivAt ψ (deriv (fun z ↦ φ z t) y - a t) y := by
        have h1 := (hφx y t).hasDerivAt
        have h2 := (hasDerivAt_id y).const_mul (a t)
        refine (h1.sub h2).congr_deriv ?_
        ring
      rw [hd.deriv, hφx_eq y t, sub_self]
    have hconst := isConst_of_deriv_eq_zero' hdiff_ψ hderiv_ψ x 0
    simp only [ψ, mul_zero, sub_zero] at hconst
    dsimp only [b]
    linarith
  have hφt_eq : ∀ x t, deriv (fun s ↦ φ x s) t = g C₁ - a t ^ 2 * f C₁ := by
    intro x t
    have h1 := heq1 x t
    rw [hφx_eq x t] at h1
    have hmul : C₁ * deriv (fun s ↦ φ x s) t = C₁ * (g C₁ - a t ^ 2 * f C₁) := by
      linear_combination -h1
    exact mul_left_cancel₀ hC₁.ne' hmul
  have ha_eq_sub : a = fun t ↦ φ 1 t - φ 0 t := by
    ext t
    rw [hφ_lin 1 t, hφ_lin 0 t]
    ring
  have ha_diff : Differentiable ℝ a := by
    rw [ha_eq_sub]
    exact fun t ↦ (hφt 1 t).sub (hφt 0 t)
  have ha_deriv : ∀ t, deriv a t = 0 := by
    intro t
    have hd : HasDerivAt (fun s ↦ φ 1 s - φ 0 s)
        (deriv (fun s ↦ φ 1 s) t - deriv (fun s ↦ φ 0 s) t) t :=
      (hφt 1 t).hasDerivAt.sub (hφt 0 t).hasDerivAt
    rw [ha_eq_sub, hd.deriv, hφt_eq 1 t, hφt_eq 0 t, sub_self]
  set C₂ : ℝ := a 0
  have ha_const : ∀ t, a t = C₂ := fun t ↦ isConst_of_deriv_eq_zero' ha_diff ha_deriv t 0
  have hb_diff : Differentiable ℝ b := fun t ↦ hφt 0 t
  let B : ℝ := g C₁ - C₂ ^ 2 * f C₁
  let β : ℝ → ℝ := fun t ↦ b t - B * t
  have hβ_diff : Differentiable ℝ β := fun t ↦
    (hb_diff t).sub ((differentiableAt_id).const_mul B)
  have hβ_deriv : ∀ t, deriv β t = 0 := by
    intro t
    have hd : HasDerivAt β (deriv b t - B) t := by
      have h1 := (hb_diff t).hasDerivAt
      have h2 := (hasDerivAt_id t).const_mul B
      refine (h1.sub h2).congr_deriv ?_
      ring
    rw [hd.deriv]
    have hb_t : deriv b t = g C₁ - a t ^ 2 * f C₁ := hφt_eq 0 t
    rw [hb_t, ha_const t]
    simp [B]
  set C₃ : ℝ := β 0
  have hb_lin : ∀ t, b t = C₃ + B * t := by
    intro t
    have hconst := isConst_of_deriv_eq_zero' hβ_diff hβ_deriv t 0
    simp only [β, mul_zero, sub_zero] at hconst
    dsimp only [C₃]
    linarith
  refine ⟨C₂, C₃, fun x t ↦ ?_⟩
  rw [hφ_lin x t, ha_const t, hb_lin t]
  dsimp only [B]
  ring

/-- Constant-amplitude phase classification (`Section 3.1`, `\eqref{eq02aa}`, lines 391--400)
stated directly in terms of `IsRealPDESystemSolutionOn Set.univ f g (fun _ _ ↦ C₁) φ`. -/
theorem constant_amplitude_phase_classification_of_isRealPDESystemSolution {f g : ℝ → ℝ} {C₁ : ℝ}
    {φ : ℝ → ℝ → ℝ} (hC₁ : 0 < C₁) (hfC₁ : f C₁ ≠ 0)
    (hsys : IsRealPDESystemSolutionOn Set.univ f g (fun _ _ ↦ C₁) φ) :
    ∃ C₂ C₃, ∀ x t, φ x t = C₂ * x + C₃ + (g C₁ - C₂ ^ 2 * f C₁) * t := by
  have hunf := (isRealPDESystemSolutionOn_iff Set.univ f g (fun _ _ ↦ C₁) φ).mp hsys
  refine constant_amplitude_phase_classification hC₁ hfC₁
    (fun x t ↦ (hunf (x, t) trivial).2.2.1)
    (fun x t ↦ (hunf (x, t) trivial).2.2.2.1)
    (fun x t ↦ (hunf (x, t) trivial).2.2.2.2.1)
    (fun x t ↦ ?_)
    (fun x t ↦ ?_)
  · have heq1 := (hunf (x, t) trivial).2.2.2.2.2.2.2.1
    dsimp only at heq1
    simp only [deriv_const] at heq1
    linear_combination heq1
  · have heq2 := (hunf (x, t) trivial).2.2.2.2.2.2.2.2
    dsimp only at heq2
    simp only [deriv_const] at heq2
    linear_combination heq2

/-- Constant-amplitude traveling-wave solution (`Section 3.1`, `\eqref{eq05ab}`, `\eqref{eq05abc}`,
lines 397--407): for arbitrary `f`, `g` and constants `C_1 > 0`, `C_2, C_3 \in \mathbb{R}`,
`u(x, t) = C_1 \exp(i (C_2 x + C_3 + (g(C_1) - C_2^2 f(C_1)) t))` solves `\eqref{eq01}`. -/
theorem constant_amplitude_solution (f g : ℝ → ℝ) {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ C₃ : ℝ) :
    IsGNLSESolution f g
      (fun x t ↦ (C₁ : ℂ) *
        Complex.exp (((C₂ * x + C₃ + (g C₁ - C₂ ^ 2 * f C₁) * t : ℝ) : ℂ) * Complex.I)) := by
  have hgoal : (fun x t ↦ (C₁ : ℂ) *
      Complex.exp (((C₂ * x + C₃ + (g C₁ - C₂ ^ 2 * f C₁) * t : ℝ) : ℂ) * Complex.I)) =
      polarWave (fun _ _ ↦ C₁) (fun x t ↦ C₂ * x + C₃ + (g C₁ - C₂ ^ 2 * f C₁) * t) := by
    ext x t
    simp only [polarWave_apply]
  rw [isGNLSESolution_iff, hgoal]
  refine isGNLSESolutionOn_polarWave_of_derivs isOpen_univ
    (r := fun _ _ ↦ C₁)
    (φ := fun x t ↦ C₂ * x + C₃ + (g C₁ - C₂ ^ 2 * f C₁) * t)
    (rt := fun _ _ ↦ 0)
    (φt := fun _ _ ↦ g C₁ - C₂ ^ 2 * f C₁)
    (φx := fun _ _ ↦ C₂)
    (φxx := fun _ _ ↦ 0)
    (h := fun _ _ ↦ C₁ * f C₁)
    (hx := fun _ _ ↦ 0)
    (hxx := fun _ _ ↦ 0)
    (fun _ _ ↦ hC₁.le)
    (fun _ _ ↦ rfl)
    (fun p _ ↦ hasDerivAt_const p.2 C₁)
    (fun p _ ↦ by
      have hd := ((hasDerivAt_id p.2).const_mul (g C₁ - C₂ ^ 2 * f C₁)).const_add (C₂ * p.1 + C₃)
      refine hd.congr_deriv ?_
      ring)
    (fun p _ ↦ by
      have hd := (((hasDerivAt_id p.1).const_mul C₂).add_const C₃).add_const
        ((g C₁ - C₂ ^ 2 * f C₁) * p.2)
      refine hd.congr_deriv ?_
      ring)
    (fun p _ ↦ hasDerivAt_const p.1 C₂)
    (fun p _ ↦ hasDerivAt_const p.1 (C₁ * f C₁))
    (fun p _ ↦ hasDerivAt_const p.1 0)
    (fun _ _ ↦ by ring)
    (fun _ _ ↦ by ring)

/-- Constant-amplitude power-law specialization (`Section 3.1`, `\eqref{eq01*}`, lines 409--412):
for `f(z) = a z^k` and `g(z) = b z^m + c z^n` (`C_1 > 0`),
`u(x, t) = C_1 \exp(i (C_2 x + C_3 + (b C_1^m + c C_1^n - a C_1^k C_2^2) t))` solves
`\eqref{eq01}`. -/
theorem constant_amplitude_power_law_solution (a b c k m n : ℝ) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (C₂ C₃ : ℝ) :
    IsGNLSESolution (fun z ↦ a * z ^ k) (fun z ↦ b * z ^ m + c * z ^ n)
      (fun x t ↦ (C₁ : ℂ) *
        Complex.exp
          (((C₂ * x + C₃ + (b * C₁ ^ m + c * C₁ ^ n - a * C₁ ^ k * C₂ ^ 2) * t : ℝ) : ℂ) *
            Complex.I)) := by
  have hsol := constant_amplitude_solution (fun z ↦ a * z ^ k) (fun z ↦ b * z ^ m + c * z ^ n)
    hC₁ C₂ C₃
  have hB : (b * C₁ ^ m + c * C₁ ^ n) - C₂ ^ 2 * (a * C₁ ^ k) =
      b * C₁ ^ m + c * C₁ ^ n - a * C₁ ^ k * C₂ ^ 2 := by ring
  simpa only [hB] using hsol

private theorem spatial_amplitude_eq1_iff {r gr I₀ a h hx hxx at' bt' : ℝ}
    (hr_pos : 0 < r) (hh_ne : h ≠ 0) :
    (0 + 2 * hx * (a * h ^ (-2 : ℤ)) + h * (a * (-2 * h ^ (-3 : ℤ) * hx)) = 0) ∧
    ((-r * (at' * I₀ + bt') + hxx - h * (a * h ^ (-2 : ℤ)) ^ 2 + r * gr = 0) ↔
      (-at' * I₀ - bt' - a ^ 2 * r⁻¹ * h ^ (-3 : ℤ) + r⁻¹ * (hxx + r * gr) = 0)) := by
  have hpow2 : h * h ^ (-3 : ℤ) = h ^ (-2 : ℤ) := by
    have hz : h ^ (1 : ℤ) * h ^ (-3 : ℤ) = h ^ (1 + (-3) : ℤ) := (zpow_add₀ hh_ne 1 (-3)).symm
    simpa using hz
  have hpow3 : h * (h ^ (-2 : ℤ)) ^ 2 = h ^ (-3 : ℤ) := by
    have hz1 : (h ^ (-2 : ℤ)) ^ 2 = h ^ (-4 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]
      norm_num
    have hz2 : h ^ (1 : ℤ) * h ^ (-4 : ℤ) = h ^ (1 + (-4) : ℤ) := (zpow_add₀ hh_ne 1 (-4)).symm
    rw [hz1]
    simpa using hz2
  refine ⟨?_, ?_⟩
  · calc
      0 + 2 * hx * (a * h ^ (-2 : ℤ)) + h * (a * (-2 * h ^ (-3 : ℤ) * hx))
        = 2 * hx * a * h ^ (-2 : ℤ) - 2 * hx * a * (h * h ^ (-3 : ℤ)) := by ring
      _ = 2 * hx * a * h ^ (-2 : ℤ) - 2 * hx * a * h ^ (-2 : ℤ) := by rw [hpow2]
      _ = 0 := sub_self _
  · have hr_ne : r ≠ 0 := hr_pos.ne'
    have hsq : h * (a * h ^ (-2 : ℤ)) ^ 2 = a ^ 2 * h ^ (-3 : ℤ) := by
      calc
        h * (a * h ^ (-2 : ℤ)) ^ 2 = a ^ 2 * (h * (h ^ (-2 : ℤ)) ^ 2) := by ring
        _ = a ^ 2 * h ^ (-3 : ℤ) := by rw [hpow3]
    have hid : -r * (at' * I₀ + bt') + hxx - h * (a * h ^ (-2 : ℤ)) ^ 2 + r * gr =
        r * (-at' * I₀ - bt' - a ^ 2 * r⁻¹ * h ^ (-3 : ℤ) + r⁻¹ * (hxx + r * gr)) := by
      rw [hsq]
      calc
        -r * (at' * I₀ + bt') + hxx - a ^ 2 * h ^ (-3 : ℤ) + r * gr
          = r * (-at' * I₀ - bt') - (r * r⁻¹) * (a ^ 2 * h ^ (-3 : ℤ)) +
              (r * r⁻¹) * (hxx + r * gr) := by
            rw [mul_inv_cancel₀ hr_ne]
            ring
        _ = r * (-at' * I₀ - bt' - a ^ 2 * r⁻¹ * h ^ (-3 : ℤ) +
              r⁻¹ * (hxx + r * gr)) := by ring
    rw [hid]
    exact ⟨fun h0 ↦ (mul_eq_zero.mp h0).resolve_left hr_ne, fun h0 ↦ by rw [h0, mul_zero]⟩

/-- Generalized separation of variables for spatial amplitude `r = r(x)` (`Section 3.2`,
`\eqref{eq02ab}`, `\eqref{eq30}`, `\eqref{eq31}`, lines 416--429): with `h(x) = r(x) f(r(x)) \ne 0`,
`I_0'(x) = h(x)^{-2}`, and `\varphi(x, t) = a(t) I_0(x) + b(t)`, the second equation of
`\eqref{eq04}` holds identically and `polarWave (fun x _ ↦ r x) (fun x t ↦ a t * I₀ x + b t)`
solves `\eqref{eq01}` (equivalently `\eqref{eq04}`) on `I \times \mathbb{R}` if and only if
`\eqref{eq31}` is satisfied. -/
theorem spatial_amplitude_reduction {I : Set ℝ} (hI : IsOpen I)
    {f g r I₀ a b : ℝ → ℝ}
    (hr_pos : ∀ x ∈ I, 0 < r x)
    (hr_diff : ∀ x ∈ I, DifferentiableAt ℝ r x)
    (hf_diff : ∀ x ∈ I, DifferentiableAt ℝ f (r x))
    (hh_second : ∀ x ∈ I, DifferentiableAt ℝ (deriv (fun y ↦ r y * f (r y))) x)
    (hh_ne : ∀ x ∈ I, r x * f (r x) ≠ 0)
    (hI₀ : ∀ x ∈ I, HasDerivAt I₀ ((r x * f (r x)) ^ (-2 : ℤ)) x)
    (ha : ∀ t, DifferentiableAt ℝ a t)
    (hb : ∀ t, DifferentiableAt ℝ b t) :
    let h : ℝ → ℝ := fun x ↦ r x * f (r x)
    let r₂ : ℝ → ℝ → ℝ := fun x _ ↦ r x
    let φ : ℝ → ℝ → ℝ := fun x t ↦ a t * I₀ x + b t
    (∀ p ∈ I ×ˢ (Set.univ : Set ℝ),
      deriv (fun s ↦ r₂ p.1 s) p.2 +
        2 * deriv (fun y ↦ h y) p.1 * deriv (fun y ↦ φ y p.2) p.1 +
        h p.1 * deriv (fun y ↦ deriv (fun z ↦ φ z p.2) y) p.1 = 0) ∧
    (IsRealPDESystemSolutionOn (I ×ˢ Set.univ) f g r₂ φ ↔
      ∀ x ∈ I, ∀ t : ℝ,
        -deriv a t * I₀ x - deriv b t - a t ^ 2 * (r x)⁻¹ * (h x) ^ (-3 : ℤ) +
          (r x)⁻¹ * (deriv (deriv h) x + r x * g (r x)) = 0) ∧
    (IsGNLSESolutionOn (I ×ˢ Set.univ) f g (polarWave r₂ φ) ↔
      ∀ x ∈ I, ∀ t : ℝ,
        -deriv a t * I₀ x - deriv b t - a t ^ 2 * (r x)⁻¹ * (h x) ^ (-3 : ℤ) +
          (r x)⁻¹ * (deriv (deriv h) x + r x * g (r x)) = 0) := by
  intro h r₂ φ
  have hh_first : ∀ x ∈ I, DifferentiableAt ℝ h x := fun x hx ↦
    (hr_diff x hx).mul ((hf_diff x hx).comp x (hr_diff x hx))
  let rt : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let φt : ℝ → ℝ → ℝ := fun x t ↦ deriv a t * I₀ x + deriv b t
  let φx : ℝ → ℝ → ℝ := fun x t ↦ a t * (h x) ^ (-2 : ℤ)
  let φxx : ℝ → ℝ → ℝ := fun x t ↦ a t * (-2 * (h x) ^ (-3 : ℤ) * deriv h x)
  let h₂ : ℝ → ℝ → ℝ := fun x _ ↦ h x
  let hx₂ : ℝ → ℝ → ℝ := fun x _ ↦ deriv h x
  let hxx₂ : ℝ → ℝ → ℝ := fun x _ ↦ deriv (deriv h) x
  have hrt : ∀ p ∈ I ×ˢ (Set.univ : Set ℝ), HasDerivAt (fun s ↦ r₂ p.1 s) (rt p.1 p.2) p.2 :=
    fun p _ ↦ hasDerivAt_const p.2 (r p.1)
  have hφt : ∀ p ∈ I ×ˢ (Set.univ : Set ℝ), HasDerivAt (fun s ↦ φ p.1 s) (φt p.1 p.2) p.2 := by
    intro p _
    have hd := ((ha p.2).hasDerivAt.mul_const (I₀ p.1)).add (hb p.2).hasDerivAt
    refine hd.congr_deriv ?_
    ring
  have hφx : ∀ p ∈ I ×ˢ (Set.univ : Set ℝ), HasDerivAt (fun y ↦ φ y p.2) (φx p.1 p.2) p.1 := by
    intro p hp
    have hd := ((hI₀ p.1 hp.1).const_mul (a p.2)).add_const (b p.2)
    refine hd.congr_deriv ?_
    ring
  have hφxx : ∀ p ∈ I ×ˢ (Set.univ : Set ℝ), HasDerivAt (fun y ↦ φx y p.2) (φxx p.1 p.2) p.1 := by
    intro p hp
    have h_inv2 : HasDerivAt (fun y ↦ (h y) ^ (-2 : ℤ))
        (-2 * (h p.1) ^ (-3 : ℤ) * deriv h p.1) p.1 := by
      have hd := (hasDerivAt_zpow (-2 : ℤ) (h p.1) (Or.inl (hh_ne p.1 hp.1))).comp p.1
        (hh_first p.1 hp.1).hasDerivAt
      refine hd.congr_deriv ?_
      push_cast
      ring
    exact h_inv2.const_mul (a p.2)
  have hev_φx : ∀ p ∈ I ×ˢ (Set.univ : Set ℝ),
      (fun y ↦ deriv (fun z ↦ φ z p.2) y) =ᶠ[nhds p.1] (fun y ↦ φx y p.2) :=
    fun p hp ↦ (hI.eventually_mem hp.1).mono fun y hy ↦ (hφx (y, p.2) ⟨hy, trivial⟩).deriv
  have heq2 : ∀ p ∈ I ×ˢ (Set.univ : Set ℝ),
      deriv (fun s ↦ r₂ p.1 s) p.2 +
        2 * deriv (fun y ↦ h y) p.1 * deriv (fun y ↦ φ y p.2) p.1 +
        h p.1 * deriv (fun y ↦ deriv (fun z ↦ φ z p.2) y) p.1 = 0 := by
    intro p hp
    have hφ2 := (hφxx p hp).congr_of_eventuallyEq (hev_φx p hp)
    rw [(hrt p hp).deriv, (hφx p hp).deriv, hφ2.deriv]
    exact (spatial_amplitude_eq1_iff (gr := g (r p.1)) (I₀ := I₀ p.1) (a := a p.2)
      (hx := deriv h p.1) (hxx := deriv (deriv h) p.1) (at' := deriv a p.2) (bt' := deriv b p.2)
      (hr_pos p.1 hp.1) (hh_ne p.1 hp.1)).1
  have h1_all : ∀ p ∈ I ×ˢ (Set.univ : Set ℝ),
      HasDerivAt (fun y ↦ nlsDispersion f (polarWave r₂ φ) y p.2)
        (((hx₂ p.1 p.2 : ℂ) + Complex.I * (h₂ p.1 p.2 : ℂ) * (φx p.1 p.2 : ℂ)) *
          Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)) p.1 := fun p hp ↦
    nlsDispersion_polarWave_hasDerivAt_x
      ((hI.eventually_mem hp.1).mono fun y hy ↦ (hr_pos y hy).le)
      ((hI.eventually_mem hp.1).mono fun _ _ ↦ rfl)
      ((hh_first p.1 hp.1).hasDerivAt) (hφx p hp)
  have h2_all : ∀ p ∈ I ×ˢ (Set.univ : Set ℝ),
      HasDerivAt (fun y ↦ deriv (fun z ↦ nlsDispersion f (polarWave r₂ φ) z p.2) y)
        ((((hxx₂ p.1 p.2 - h₂ p.1 p.2 * (φx p.1 p.2) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * hx₂ p.1 p.2 * φx p.1 p.2 + h₂ p.1 p.2 * φxx p.1 p.2 : ℝ) : ℂ)) *
          Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)) p.1 := fun p hp ↦
    nlsDispersion_polarWave_hasSecondDerivAt_x
      ((hI.eventually_mem hp.1).mono fun y hy ↦ h1_all (y, p.2) ⟨hy, trivial⟩)
      ((hh_first p.1 hp.1).hasDerivAt) ((hh_second p.1 hp.1).hasDerivAt) (hφx p hp) (hφxx p hp)
  have hev_h : ∀ p ∈ I ×ˢ (Set.univ : Set ℝ),
      (fun y ↦ r₂ y p.2 * f (r₂ y p.2)) =ᶠ[nhds p.1] (fun y ↦ h y) :=
    fun p _ ↦ Filter.EventuallyEq.of_eq rfl
  have hev_hx : ∀ p ∈ I ×ˢ (Set.univ : Set ℝ),
      (fun y ↦ deriv (fun z ↦ r₂ z p.2 * f (r₂ z p.2)) y) =ᶠ[nhds p.1] (fun y ↦ deriv h y) :=
    fun p _ ↦ Filter.EventuallyEq.of_eq rfl
  have hpde_iff : IsRealPDESystemSolutionOn (I ×ˢ Set.univ) f g r₂ φ ↔
      ∀ p ∈ I ×ˢ (Set.univ : Set ℝ),
        -r₂ p.1 p.2 * φt p.1 p.2 + hxx₂ p.1 p.2 - h₂ p.1 p.2 * (φx p.1 p.2) ^ 2 +
          r₂ p.1 p.2 * g (r₂ p.1 p.2) = 0 := by
    rw [isRealPDESystemSolutionOn_iff]
    constructor
    · intro hsol p hp
      have hsolp := hsol p hp
      have hh2 := (hh_second p.1 hp.1).hasDerivAt.congr_of_eventuallyEq (hev_hx p hp)
      have heq1 := hsolp.2.2.2.2.2.2.2.1
      rw [(hφt p hp).deriv, hh2.deriv, (hφx p hp).deriv] at heq1
      exact heq1
    · intro hsys p hp
      have hφ2 := (hφxx p hp).congr_of_eventuallyEq (hev_φx p hp)
      have hh1 := (hh_first p.1 hp.1).hasDerivAt.congr_of_eventuallyEq (hev_h p hp)
      have hh2 := (hh_second p.1 hp.1).hasDerivAt.congr_of_eventuallyEq (hev_hx p hp)
      refine ⟨(hr_pos p.1 hp.1).le, (hrt p hp).differentiableAt, (hφt p hp).differentiableAt,
        (hφx p hp).differentiableAt, hφ2.differentiableAt, hh1.differentiableAt,
        hh2.differentiableAt, ?_, ?_⟩
      · rw [(hφt p hp).deriv, hh2.deriv, (hφx p hp).deriv]
        exact hsys p hp
      · rw [(hrt p hp).deriv, hh1.deriv, (hφx p hp).deriv, hφ2.deriv]
        exact (spatial_amplitude_eq1_iff (gr := g (r p.1)) (I₀ := I₀ p.1) (a := a p.2)
          (hx := deriv h p.1) (hxx := deriv (deriv h) p.1) (at' := deriv a p.2)
          (bt' := deriv b p.2) (hr_pos p.1 hp.1) (hh_ne p.1 hp.1)).1
  have hgnlse_iff : IsGNLSESolutionOn (I ×ˢ Set.univ) f g (polarWave r₂ φ) ↔
      ∀ p ∈ I ×ˢ (Set.univ : Set ℝ),
        -r₂ p.1 p.2 * φt p.1 p.2 + hxx₂ p.1 p.2 - h₂ p.1 p.2 * (φx p.1 p.2) ^ 2 +
          r₂ p.1 p.2 * g (r₂ p.1 p.2) = 0 := by
    let ut : ℝ → ℝ → ℂ := fun y s ↦
      ((rt y s : ℂ) + Complex.I * (r₂ y s : ℂ) * (φt y s : ℂ)) *
        Complex.exp ((φ y s : ℂ) * Complex.I)
    let wx : ℝ → ℝ → ℂ := fun y s ↦
      ((hx₂ y s : ℂ) + Complex.I * (h₂ y s : ℂ) * (φx y s : ℂ)) *
        Complex.exp ((φ y s : ℂ) * Complex.I)
    let wxx : ℝ → ℝ → ℂ := fun y s ↦
      (((hxx₂ y s - h₂ y s * (φx y s) ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * hx₂ y s * φx y s + h₂ y s * φxx y s : ℝ) : ℂ)) *
        Complex.exp ((φ y s : ℂ) * Complex.I)
    constructor
    · intro hsol p hp
      have hsol' := (isGNLSESolutionOn_iff (I ×ˢ Set.univ) f g (polarWave r₂ φ)).mp hsol
      have hut := polarWave_hasDerivAt_t (hrt p hp) (hφt p hp)
      have hmain := (hsol' p hp).2.2.2
      rw [hut.deriv, (h2_all p hp).deriv, polarWave_norm (hr_pos p.1 hp.1).le,
        polarWave_apply] at hmain
      set E := Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)
      set R0 : ℝ := -r₂ p.1 p.2 * φt p.1 p.2 + hxx₂ p.1 p.2 -
        h₂ p.1 p.2 * (φx p.1 p.2) ^ 2 + r₂ p.1 p.2 * g (r₂ p.1 p.2)
      set I0 : ℝ := rt p.1 p.2 + 2 * hx₂ p.1 p.2 * φx p.1 p.2 + h₂ p.1 p.2 * φxx p.1 p.2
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
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, Complex.zero_re] at hre
      linear_combination hre
    · intro hsys
      refine isGNLSESolutionOn_of_hasDerivAt (ut := ut) (wx := wx) (wxx := wxx)
        (fun p hp ↦ polarWave_hasDerivAt_t (hrt p hp) (hφt p hp))
        (fun p hp ↦ (hI.eventually_mem hp.1).mono fun y hy ↦ h1_all (y, p.2) ⟨hy, trivial⟩)
        (fun p hp ↦ (h2_all p hp).congr_of_eventuallyEq
          ((hI.eventually_mem hp.1).mono fun y hy ↦ (h1_all (y, p.2) ⟨hy, trivial⟩).deriv.symm))
        ?_
      intro p hp
      have hre := hsys p hp
      have him : rt p.1 p.2 + 2 * hx₂ p.1 p.2 * φx p.1 p.2 + h₂ p.1 p.2 * φxx p.1 p.2 = 0 :=
        (spatial_amplitude_eq1_iff (gr := g (r p.1)) (I₀ := I₀ p.1) (a := a p.2)
          (hx := deriv h p.1) (hxx := deriv (deriv h) p.1) (at' := deriv a p.2)
          (bt' := deriv b p.2) (hr_pos p.1 hp.1) (hh_ne p.1 hp.1)).1
      rw [polarWave_norm (hr_pos p.1 hp.1).le, polarWave_apply]
      set E := Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)
      have hid : Complex.I * ut p.1 p.2 + wxx p.1 p.2 +
          (g (r₂ p.1 p.2) : ℂ) * ((r₂ p.1 p.2 : ℂ) * E) =
          (((-r₂ p.1 p.2 * φt p.1 p.2 + hxx₂ p.1 p.2 - h₂ p.1 p.2 * (φx p.1 p.2) ^ 2 +
              r₂ p.1 p.2 * g (r₂ p.1 p.2) : ℝ) : ℂ) +
            Complex.I * ((rt p.1 p.2 + 2 * hx₂ p.1 p.2 * φx p.1 p.2 +
              h₂ p.1 p.2 * φxx p.1 p.2 : ℝ) : ℂ)) * E := by
        simp only [ut, wxx, E]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hid, hre, him]
      simp
  have hred_iff :
      (∀ p ∈ I ×ˢ (Set.univ : Set ℝ),
        -r₂ p.1 p.2 * φt p.1 p.2 + hxx₂ p.1 p.2 - h₂ p.1 p.2 * (φx p.1 p.2) ^ 2 +
          r₂ p.1 p.2 * g (r₂ p.1 p.2) = 0) ↔
      ∀ x ∈ I, ∀ t : ℝ,
        -deriv a t * I₀ x - deriv b t - a t ^ 2 * (r x)⁻¹ * (h x) ^ (-3 : ℤ) +
          (r x)⁻¹ * (deriv (deriv h) x + r x * g (r x)) = 0 := by
    constructor
    · intro hsys x hx t
      exact (spatial_amplitude_eq1_iff (gr := g (r x)) (I₀ := I₀ x) (a := a t)
        (hx := deriv h x) (hxx := deriv (deriv h) x) (at' := deriv a t) (bt' := deriv b t)
        (hr_pos x hx) (hh_ne x hx)).2.mp (hsys (x, t) ⟨hx, trivial⟩)
    · intro hred p hp
      exact (spatial_amplitude_eq1_iff (gr := g (r p.1)) (I₀ := I₀ p.1) (a := a p.2)
        (hx := deriv h p.1) (hxx := deriv (deriv h) p.1) (at' := deriv a p.2) (bt' := deriv b p.2)
        (hr_pos p.1 hp.1) (hh_ne p.1 hp.1)).2.mpr (hred p.1 hp.1 p.2)
  exact ⟨heq2, hpde_iff.trans hred_iff, hgnlse_iff.trans hred_iff⟩

/-- Case 1 autonomous ODE reduction (`Section 3.2`, `\eqref{eq32}`, `\eqref{eq08}`,
`\eqref{eq07}`, lines 433--496): setting `a(t) = C_2` and `b(t) = C_1 t + C_3` yields the phase
`\varphi(x, t) = C_1 t + C_2 I_0(x) + C_3` with `I_0'(x) = (r(x) f(r(x)))^{-2}`, and
`u(x, t) = r(x) e^{i \varphi(x, t)}` solves `\eqref{eq01}` on `I \times \mathbb{R}` whenever
`h(x) = r(x) f(r(x))` solves the autonomous ODE
`h''_{xx} - C_2^2 h^{-3} - C_1 r + r g(r) = 0`. -/
theorem spatial_amplitude_autonomous_ode {I : Set ℝ} (hI : IsOpen I)
    {f g r I₀ : ℝ → ℝ} (C₁ C₂ C₃ : ℝ)
    (hr_pos : ∀ x ∈ I, 0 < r x)
    (hr_diff : ∀ x ∈ I, DifferentiableAt ℝ r x)
    (hf_diff : ∀ x ∈ I, DifferentiableAt ℝ f (r x))
    (hh_second : ∀ x ∈ I, DifferentiableAt ℝ (deriv (fun y ↦ r y * f (r y))) x)
    (hh_ne : ∀ x ∈ I, r x * f (r x) ≠ 0)
    (hI₀ : ∀ x ∈ I, HasDerivAt I₀ ((r x * f (r x)) ^ (-2 : ℤ)) x)
    (hode : ∀ x ∈ I,
      deriv (deriv (fun y ↦ r y * f (r y))) x - C₂ ^ 2 * (r x * f (r x)) ^ (-3 : ℤ) -
        C₁ * r x + r x * g (r x) = 0) :
    IsGNLSESolutionOn (I ×ˢ Set.univ) f g
      (polarWave (fun x _ ↦ r x) (fun x t ↦ C₁ * t + C₂ * I₀ x + C₃)) := by
  have hfn : (fun x t ↦ C₁ * t + C₂ * I₀ x + C₃) =
      (fun x t ↦ (fun _ : ℝ ↦ C₂) t * I₀ x + (fun s : ℝ ↦ C₁ * s + C₃) t) := by
    ext x t
    ring
  rw [hfn]
  refine ((spatial_amplitude_reduction hI hr_pos hr_diff hf_diff hh_second hh_ne hI₀
    (fun _ ↦ differentiableAt_const C₂)
    (fun t ↦ ((differentiableAt_id).const_mul C₁).add_const C₃)).2.2).mpr ?_
  intro x hx t
  have hda : deriv (fun _ : ℝ ↦ C₂) t = 0 := deriv_const t C₂
  have hdb : deriv (fun s : ℝ ↦ C₁ * s + C₃) t = C₁ := by
    have hd := ((hasDerivAt_id t).const_mul C₁).add_const C₃
    refine hd.deriv.trans ?_
    ring
  rw [hda, hdb]
  have hr_ne : r x ≠ 0 := (hr_pos x hx).ne'
  have h0 := hode x hx
  have hinv : (r x)⁻¹ * r x = 1 := inv_mul_cancel₀ hr_ne
  calc
    -0 * I₀ x - C₁ - C₂ ^ 2 * (r x)⁻¹ * (r x * f (r x)) ^ (-3 : ℤ) +
        (r x)⁻¹ * (deriv (deriv (fun y ↦ r y * f (r y))) x + r x * g (r x))
      = -((r x)⁻¹ * r x) * C₁ - C₂ ^ 2 * (r x)⁻¹ * (r x * f (r x)) ^ (-3 : ℤ) +
          (r x)⁻¹ * (deriv (deriv (fun y ↦ r y * f (r y))) x + r x * g (r x)) := by
        rw [hinv]
        ring
    _ = (r x)⁻¹ * (deriv (deriv (fun y ↦ r y * f (r y))) x -
          C₂ ^ 2 * (r x * f (r x)) ^ (-3 : ℤ) - C₁ * r x + r x * g (r x)) := by ring
    _ = (r x)⁻¹ * 0 := by rw [h0]
    _ = 0 := mul_zero _

/-- Stationary soliton specialization (`Section 3.2`, lines 494--495): setting `C_2 = 0` in
`\eqref{eq08}` and `\eqref{eq07}` gives solutions `u(x, t) = r(x) e^{i (C_1 t + C_3)}` whose
phase does not depend on `x`, solving `\eqref{eq01}` whenever `h''_{xx} - C_1 r + r g(r) = 0`. -/
theorem stationary_soliton_solution {I : Set ℝ} (hI : IsOpen I)
    {f g r : ℝ → ℝ} (C₁ C₃ : ℝ)
    (hr_nonneg : ∀ x ∈ I, 0 ≤ r x)
    (hr_diff : ∀ x ∈ I, DifferentiableAt ℝ r x)
    (hf_diff : ∀ x ∈ I, DifferentiableAt ℝ f (r x))
    (hh_second : ∀ x ∈ I, DifferentiableAt ℝ (deriv (fun y ↦ r y * f (r y))) x)
    (hode : ∀ x ∈ I,
      deriv (deriv (fun y ↦ r y * f (r y))) x - C₁ * r x + r x * g (r x) = 0) :
    IsGNLSESolutionOn (I ×ˢ Set.univ) f g
      (polarWave (fun x _ ↦ r x) (fun _ t ↦ C₁ * t + C₃)) := by
  let h : ℝ → ℝ := fun x ↦ r x * f (r x)
  have hh_first : ∀ x ∈ I, DifferentiableAt ℝ h x := fun x hx ↦
    (hr_diff x hx).mul ((hf_diff x hx).comp x (hr_diff x hx))
  refine isGNLSESolutionOn_polarWave_of_derivs (hI.prod isOpen_univ)
    (r := fun x _ ↦ r x)
    (φ := fun _ t ↦ C₁ * t + C₃)
    (rt := fun _ _ ↦ 0)
    (φt := fun _ _ ↦ C₁)
    (φx := fun _ _ ↦ 0)
    (φxx := fun _ _ ↦ 0)
    (h := fun x _ ↦ h x)
    (hx := fun x _ ↦ deriv h x)
    (hxx := fun x _ ↦ deriv (deriv h) x)
    (fun p hp ↦ hr_nonneg p.1 hp.1)
    (fun _ _ ↦ rfl)
    (fun p _ ↦ hasDerivAt_const p.2 (r p.1))
    (fun p _ ↦ by
      have hd := ((hasDerivAt_id p.2).const_mul C₁).add_const C₃
      refine hd.congr_deriv ?_
      ring)
    (fun p _ ↦ hasDerivAt_const p.1 (C₁ * p.2 + C₃))
    (fun p _ ↦ hasDerivAt_const p.1 0)
    (fun p hp ↦ (hh_first p.1 hp.1).hasDerivAt)
    (fun p hp ↦ (hh_second p.1 hp.1).hasDerivAt)
    (fun p hp ↦ by
      have h0 := hode p.1 hp.1
      dsimp only [h]
      linear_combination h0)
    (fun _ _ ↦ by ring)

/-- Degenerate linear `h` exact solution (`Section 3.2`, `\eqref{eq70}`--`\eqref{eq53aa}`,
lines 445--472): when `h(x) = a x + b` (`a \ne 0`, `a x + b \ne 0`), `r(x) f(r(x)) = a x + b`, and
`g(r) = C_1 + C_2^2 r^{-4} f^{-3}(r)`, the function
`u(x, t) = r(x) \exp(i (C_1 t - C_2 / (a (a x + b)) + C_3))` solves `\eqref{eq01}`. -/
theorem degenerate_linear_h_solution {I : Set ℝ} (hI : IsOpen I)
    {f g r : ℝ → ℝ} {a b C₁ C₂ C₃ : ℝ}
    (ha : a ≠ 0)
    (hr_pos : ∀ x ∈ I, 0 < r x)
    (hr_diff : ∀ x ∈ I, DifferentiableAt ℝ r x)
    (hf_diff : ∀ x ∈ I, DifferentiableAt ℝ f (r x))
    (hh_lin : ∀ x ∈ I, r x * f (r x) = a * x + b)
    (hh_ne : ∀ x ∈ I, a * x + b ≠ 0)
    (hg : ∀ x ∈ I, g (r x) = C₁ + C₂ ^ 2 * (r x) ^ (-4 : ℤ) * (f (r x)) ^ (-3 : ℤ)) :
    IsGNLSESolutionOn (I ×ˢ Set.univ) f g
      (polarWave (fun x _ ↦ r x) (fun x t ↦ C₁ * t - C₂ / (a * (a * x + b)) + C₃)) := by
  let h : ℝ → ℝ := fun x ↦ r x * f (r x)
  have hh_deriv1 : ∀ x ∈ I, deriv h x = a := by
    intro x hx
    have hev : h =ᶠ[nhds x] fun y ↦ a * y + b :=
      (hI.eventually_mem hx).mono fun y hy ↦ hh_lin y hy
    have hd : HasDerivAt (fun y ↦ a * y + b) a x := by
      have hd0 := ((hasDerivAt_id x).const_mul a).add_const b
      refine hd0.congr_deriv ?_
      ring
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hh_second : ∀ x ∈ I, DifferentiableAt ℝ (deriv h) x := by
    intro x hx
    have hev : deriv h =ᶠ[nhds x] fun _ ↦ a :=
      (hI.eventually_mem hx).mono fun y hy ↦ hh_deriv1 y hy
    exact (differentiableAt_const a).congr_of_eventuallyEq hev
  have hh_deriv2 : ∀ x ∈ I, deriv (deriv h) x = 0 := by
    intro x hx
    have hev : deriv h =ᶠ[nhds x] fun _ ↦ a :=
      (hI.eventually_mem hx).mono fun y hy ↦ hh_deriv1 y hy
    rw [hev.deriv_eq, deriv_const]
  let I₀ : ℝ → ℝ := fun x ↦ -(a * (a * x + b))⁻¹
  have hI₀ : ∀ x ∈ I, HasDerivAt I₀ ((h x) ^ (-2 : ℤ)) x := by
    intro x hx
    have hden_ne : a * (a * x + b) ≠ 0 := mul_ne_zero ha (hh_ne x hx)
    have hden_deriv : HasDerivAt (fun y ↦ a * (a * y + b)) (a ^ 2) x := by
      have hd := (((hasDerivAt_id x).const_mul a).add_const b).const_mul a
      refine hd.congr_deriv ?_
      ring
    have hinv := (hden_deriv.inv hden_ne).neg
    refine hinv.congr_deriv ?_
    dsimp only [h]
    rw [hh_lin x hx, zpow_neg (a * x + b) 2]
    field_simp [ha, hh_ne x hx]
  have hphase : (fun x t ↦ C₁ * t - C₂ / (a * (a * x + b)) + C₃) =
      (fun x t ↦ C₁ * t + C₂ * I₀ x + C₃) := by
    ext x t
    dsimp only [I₀]
    ring
  rw [hphase]
  refine spatial_amplitude_autonomous_ode hI C₁ C₂ C₃ hr_pos hr_diff hf_diff hh_second
    (fun x hx ↦ by rw [hh_lin x hx]; exact hh_ne x hx) hI₀ ?_
  intro x hx
  rw [hh_deriv2 x hx, hh_lin x hx, hg x hx]
  have hr_ne : r x ≠ 0 := (hr_pos x hx).ne'
  have hz_r : r x * (r x) ^ (-4 : ℤ) = (r x) ^ (-3 : ℤ) := by
    have hz : (r x) ^ (1 : ℤ) * (r x) ^ (-4 : ℤ) = (r x) ^ (1 + (-4) : ℤ) :=
      (zpow_add₀ hr_ne 1 (-4)).symm
    simpa using hz
  have hz_mul : (a * x + b) ^ (-3 : ℤ) = (r x) ^ (-3 : ℤ) * (f (r x)) ^ (-3 : ℤ) := by
    rw [← hh_lin x hx, mul_zpow]
  calc
    0 - C₂ ^ 2 * (a * x + b) ^ (-3 : ℤ) - C₁ * r x +
        r x * (C₁ + C₂ ^ 2 * (r x) ^ (-4 : ℤ) * (f (r x)) ^ (-3 : ℤ))
      = -C₂ ^ 2 * ((r x) ^ (-3 : ℤ) * (f (r x)) ^ (-3 : ℤ)) +
          C₂ ^ 2 * (r x * (r x) ^ (-4 : ℤ)) * (f (r x)) ^ (-3 : ℤ) := by
        rw [hz_mul]
        ring
    _ = -C₂ ^ 2 * ((r x) ^ (-3 : ℤ) * (f (r x)) ^ (-3 : ℤ)) +
          C₂ ^ 2 * (r x) ^ (-3 : ℤ) * (f (r x)) ^ (-3 : ℤ) := by rw [hz_r]
    _ = 0 := by ring

/-- Implicit quadrature solution (`Section 3.2`, `\eqref{eq08**}`, `\eqref{eq07}`, lines 474--493):
combining `autonomous_nls_ode_quadrature` with the phase quadrature
`\varphi(x, t) = C_1 t + C_2 I_0(x) + C_3` (`I_0'(x) = (r(x) f(r(x)))^{-2}`) produces a classical
solution `u(x, t) = r(x) e^{i \varphi(x, t)}` of `\eqref{eq01}` on `I \times \mathbb{R}`. -/
theorem spatial_amplitude_quadrature_solution {I : Set ℝ} (hI : IsOpen I)
    {f g R G r I₀ : ℝ → ℝ} {C₁ C₂ C₃ C₄ C₅ ε : ℝ} (hε : ε ^ 2 = 1)
    (hr_pos : ∀ x ∈ I, 0 < r x)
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
    (himp : ∀ x ∈ I, G (r x) = C₅ + ε * x)
    (hI₀ : ∀ x ∈ I, HasDerivAt I₀ ((r x * f (r x)) ^ (-2 : ℤ)) x) :
    IsGNLSESolutionOn (I ×ˢ Set.univ) f g
      (polarWave (fun x _ ↦ r x) (fun x t ↦ C₁ * t + C₂ * I₀ x + C₃)) := by
  have hquad := autonomous_nls_ode_quadrature hI hε hf hh_ne hR hpos hG hr himp
  exact spatial_amplitude_autonomous_ode hI C₁ C₂ C₃ hr_pos hr hf
    (fun x hx ↦ (hquad x hx).2.1) hh_ne hI₀ (fun x hx ↦ (hquad x hx).2.2)

/-- Constant-potential solution (`Section 3.2`, Example 1, `\eqref{eq80}`--`\eqref{eq07xx}`,
lines 498--522): when `g(r) = C_1` is constant (`C_4 > 0`, `C_2 \ne 0`,
`\varepsilon \in \{-1, 1\}`), any positive spatial amplitude `r(x)` solving the algebraic relation
`C_4 r(x)^2 f(r(x))^2 = C_2^2 + C_4^2 (C_5 + \varepsilon x)^2` pairs with
`\varphi(x, t) = C_1 t + \arctan(C_4 (x + \varepsilon C_5) / C_2) + C_3` to solve `\eqref{eq01}`. -/
theorem constant_potential_solution {I : Set ℝ} (hI : IsOpen I)
    {f g r : ℝ → ℝ} {C₁ C₂ C₃ C₄ C₅ ε : ℝ}
    (hC₄ : 0 < C₄) (hC₂ : C₂ ≠ 0) (hε : ε ^ 2 = 1)
    (hr_pos : ∀ x ∈ I, 0 < r x)
    (hr_diff : ∀ x ∈ I, DifferentiableAt ℝ r x)
    (hf_diff : ∀ x ∈ I, DifferentiableAt ℝ f (r x))
    (hg : ∀ x ∈ I, g (r x) = C₁)
    (himp : ∀ x ∈ I, C₄ * (r x) ^ 2 * (f (r x)) ^ 2 = C₂ ^ 2 + C₄ ^ 2 * (C₅ + ε * x) ^ 2) :
    IsGNLSESolutionOn (I ×ˢ Set.univ) f g
      (polarWave (fun x _ ↦ r x)
        (fun x t ↦ C₁ * t + Real.arctan (C₄ * (x + ε * C₅) / C₂) + C₃)) := by
  let h : ℝ → ℝ := fun x ↦ r x * f (r x)
  have hh_sq : ∀ x ∈ I, C₄ * (h x) ^ 2 = C₂ ^ 2 + C₄ ^ 2 * (C₅ + ε * x) ^ 2 := by
    intro x hx
    have h0 := himp x hx
    dsimp only [h]
    linarith [show (r x * f (r x)) ^ 2 = (r x) ^ 2 * (f (r x)) ^ 2 by ring]
  have hh_ne : ∀ x ∈ I, h x ≠ 0 := by
    intro x hx hzero
    have h0 := hh_sq x hx
    rw [hzero, sq, mul_zero, mul_zero] at h0
    have hpos : 0 < C₂ ^ 2 + C₄ ^ 2 * (C₅ + ε * x) ^ 2 := by positivity
    linarith
  have hh_first : ∀ x ∈ I, DifferentiableAt ℝ h x := fun x hx ↦
    (hr_diff x hx).mul ((hf_diff x hx).comp x (hr_diff x hx))
  have hh_deriv1 : ∀ x ∈ I, h x * deriv h x = C₄ * (C₅ + ε * x) * ε := by
    intro x hx
    have hev : (fun y ↦ C₄ * (h y) ^ 2) =ᶠ[nhds x] (fun y ↦ C₂ ^ 2 + C₄ ^ 2 * (C₅ + ε * y) ^ 2) :=
      (hI.eventually_mem hx).mono fun y hy ↦ hh_sq y hy
    have hlhs : HasDerivAt (fun y ↦ C₄ * (h y) ^ 2) (C₄ * (2 * h x * deriv h x)) x := by
      have hd := ((hh_first x hx).hasDerivAt.pow 2).const_mul C₄
      refine hd.congr_deriv ?_
      ring
    have hrhs : HasDerivAt (fun y ↦ C₂ ^ 2 + C₄ ^ 2 * (C₅ + ε * y) ^ 2)
        (C₄ ^ 2 * (2 * (C₅ + ε * x) * ε)) x := by
      have hd1 : HasDerivAt (fun y ↦ C₅ + ε * y) ε x := by
        have h0 := ((hasDerivAt_id x).const_mul ε).const_add C₅
        refine h0.congr_deriv ?_
        ring
      have hd2 := ((hd1.pow 2).const_mul (C₄ ^ 2)).const_add (C₂ ^ 2)
      refine hd2.congr_deriv ?_
      ring
    have heq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
    have h2C₄ : 2 * C₄ ≠ 0 := mul_ne_zero two_ne_zero hC₄.ne'
    have hmul : (2 * C₄) * (h x * deriv h x) = (2 * C₄) * (C₄ * (C₅ + ε * x) * ε) := by
      linear_combination heq
    exact mul_left_cancel₀ h2C₄ hmul
  have hh_second : ∀ x ∈ I, DifferentiableAt ℝ (deriv h) x := by
    intro x hx
    have hev : deriv h =ᶠ[nhds x] (fun y ↦ C₄ * (C₅ + ε * y) * ε / h y) := by
      refine (hI.eventually_mem hx).mono fun y hy ↦ ?_
      exact eq_div_of_mul_eq (hh_ne y hy) (by rw [mul_comm]; exact hh_deriv1 y hy)
    have hnum : DifferentiableAt ℝ (fun y ↦ C₄ * (C₅ + ε * y) * ε) x :=
      (((differentiableAt_id.const_mul ε).const_add C₅).const_mul C₄).mul_const ε
    exact (hnum.div (hh_first x hx) (hh_ne x hx)).congr_of_eventuallyEq hev
  have hh_deriv2 : ∀ x ∈ I, deriv (deriv h) x = C₂ ^ 2 * (h x) ^ (-3 : ℤ) := by
    intro x hx
    have hev : (fun y ↦ h y * deriv h y) =ᶠ[nhds x] (fun y ↦ C₄ * (C₅ + ε * y) * ε) :=
      (hI.eventually_mem hx).mono fun y hy ↦ hh_deriv1 y hy
    have hlhs : HasDerivAt (fun y ↦ h y * deriv h y)
        (deriv h x * deriv h x + h x * deriv (deriv h) x) x :=
      (hh_first x hx).hasDerivAt.mul (hh_second x hx).hasDerivAt
    have hrhs : HasDerivAt (fun y ↦ C₄ * (C₅ + ε * y) * ε) C₄ x := by
      have h0 := (((hasDerivAt_id x).const_mul ε).const_add C₅).const_mul C₄
      have h1 := h0.mul_const ε
      refine h1.congr_deriv ?_
      have hsq : C₄ * (ε * 1) * ε = C₄ * ε ^ 2 := by ring
      rw [hsq, hε, mul_one]
    have heq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
    have hprod_sq : (h x * deriv h x) ^ 2 = C₄ ^ 2 * (C₅ + ε * x) ^ 2 := by
      rw [hh_deriv1 x hx]
      calc
        (C₄ * (C₅ + ε * x) * ε) ^ 2 = C₄ ^ 2 * (C₅ + ε * x) ^ 2 * ε ^ 2 := by ring
        _ = C₄ ^ 2 * (C₅ + ε * x) ^ 2 * 1 := by rw [hε]
        _ = C₄ ^ 2 * (C₅ + ε * x) ^ 2 := mul_one _
    have hcube : (h x) ^ 3 * deriv (deriv h) x = C₂ ^ 2 := by
      have hmul : (h x) ^ 2 * (deriv h x * deriv h x + h x * deriv (deriv h) x) =
          (h x) ^ 2 * C₄ := by rw [heq]
      have hsq_val := hh_sq x hx
      calc
        (h x) ^ 3 * deriv (deriv h) x
          = (h x) ^ 2 * (deriv h x * deriv h x + h x * deriv (deriv h) x) -
              (h x * deriv h x) ^ 2 := by ring
        _ = C₄ * (h x) ^ 2 - (C₄ ^ 2 * (C₅ + ε * x) ^ 2) := by
            rw [hmul, hprod_sq]
            ring
        _ = (C₂ ^ 2 + C₄ ^ 2 * (C₅ + ε * x) ^ 2) - C₄ ^ 2 * (C₅ + ε * x) ^ 2 := by
            rw [hsq_val]
        _ = C₂ ^ 2 := by ring
    have hne : h x ≠ 0 := hh_ne x hx
    have hz : (h x) ^ 3 * (h x) ^ (-3 : ℤ) = 1 := by
      have h0 : (h x) ^ (3 : ℤ) * (h x) ^ (-3 : ℤ) = (h x) ^ (3 + (-3) : ℤ) :=
        (zpow_add₀ hne 3 (-3)).symm
      simpa using h0
    calc
      deriv (deriv h) x = 1 * deriv (deriv h) x := (one_mul _).symm
      _ = ((h x) ^ (-3 : ℤ) * (h x) ^ 3) * deriv (deriv h) x := by
        rw [mul_comm (h x ^ (-3 : ℤ)), hz]
      _ = (h x) ^ (-3 : ℤ) * ((h x) ^ 3 * deriv (deriv h) x) := by ring
      _ = (h x) ^ (-3 : ℤ) * C₂ ^ 2 := by rw [hcube]
      _ = C₂ ^ 2 * (h x) ^ (-3 : ℤ) := mul_comm _ _
  let I₀ : ℝ → ℝ := fun x ↦ C₂⁻¹ * Real.arctan (C₄ * (x + ε * C₅) / C₂)
  have hI₀ : ∀ x ∈ I, HasDerivAt I₀ ((h x) ^ (-2 : ℤ)) x := by
    intro x hx
    have harg : HasDerivAt (fun y ↦ C₄ * (y + ε * C₅) / C₂) (C₄ / C₂) x := by
      have hd := (((hasDerivAt_id x).add_const (ε * C₅)).const_mul C₄).div_const C₂
      refine hd.congr_deriv ?_
      ring
    have hatan := (Real.hasDerivAt_arctan (C₄ * (x + ε * C₅) / C₂)).comp x harg
    have hd := hatan.const_mul C₂⁻¹
    refine hd.congr_deriv ?_
    have hshift_sq : (x + ε * C₅) ^ 2 = (C₅ + ε * x) ^ 2 := by
      calc
        (x + ε * C₅) ^ 2 = 1 * (x + ε * C₅) ^ 2 := (one_mul _).symm
        _ = ε ^ 2 * (x + ε * C₅) ^ 2 := by rw [hε]
        _ = (ε * x + ε ^ 2 * C₅) ^ 2 := by ring
        _ = (ε * x + 1 * C₅) ^ 2 := by rw [hε]
        _ = (C₅ + ε * x) ^ 2 := by ring
    have hden : C₂ ^ 2 + C₄ ^ 2 * (x + ε * C₅) ^ 2 = C₄ * (h x) ^ 2 := by
      rw [hshift_sq, ← hh_sq x hx]
    have hne : h x ≠ 0 := hh_ne x hx
    rw [zpow_neg (h x) 2]
    have hden_ne : C₂ ^ 2 + C₄ ^ 2 * (x + ε * C₅) ^ 2 ≠ 0 := by
      rw [hden]
      exact mul_ne_zero hC₄.ne' (pow_ne_zero 2 hne)
    calc
      C₂⁻¹ * (1 / (1 + (C₄ * (x + ε * C₅) / C₂) ^ 2) * (C₄ / C₂))
        = C₄ / (C₂ ^ 2 + C₄ ^ 2 * (x + ε * C₅) ^ 2) := by
          field_simp [hC₂, hden_ne]
      _ = C₄ / (C₄ * (h x) ^ 2) := by rw [hden]
      _ = ((h x) ^ 2)⁻¹ := by field_simp [hC₄.ne', hne]
  have hphase : (fun x t ↦ C₁ * t + Real.arctan (C₄ * (x + ε * C₅) / C₂) + C₃) =
      (fun x t ↦ C₁ * t + C₂ * I₀ x + C₃) := by
    ext x t
    dsimp only [I₀]
    rw [← mul_assoc, mul_inv_cancel₀ hC₂, one_mul]
  rw [hphase]
  refine spatial_amplitude_autonomous_ode hI C₁ C₂ C₃ hr_pos hr_diff hf_diff hh_second
    hh_ne hI₀ ?_
  intro x hx
  rw [hh_deriv2 x hx, hg x hx]
  ring

/-- Non-vacuity witness for `constant_potential_solution`: `f(\rho) = -1` (negative dispersion),
`g(\rho) = 1`, `r(x) = \sqrt{1 + (1 - x)^2}`, `\varepsilon = -1`,
`C_1 = C_2 = C_4 = C_5 = 1`, `C_3 = 0`. -/
theorem constant_potential_solution_nonvacuity :
    IsGNLSESolutionOn (Set.univ ×ˢ Set.univ) (fun _ ↦ -1) (fun _ ↦ 1)
      (polarWave (fun x _ ↦ Real.sqrt (1 + (1 - x) ^ 2))
        (fun x t ↦ 1 * t + Real.arctan (1 * (x + (-1) * 1) / 1) + 0)) := by
  refine constant_potential_solution isOpen_univ (by norm_num) (by norm_num) (ε := -1)
    (by norm_num) (fun x _ ↦ Real.sqrt_pos.mpr (by positivity))
    (fun x _ ↦ ?_) (fun _ _ ↦ differentiableAt_const (-1))
    (fun _ _ ↦ rfl) (fun x _ ↦ ?_)
  · have hu : HasDerivAt (fun y ↦ 1 + (1 - y) ^ 2) (-2 * (1 - x)) x := by
      have h1 : HasDerivAt (fun y ↦ 1 - y) (-1) x := by
        have hd := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        refine hd.congr_deriv ?_
        ring
      have h2 := (h1.pow 2).const_add 1
      refine h2.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    have hsq := (Real.hasDerivAt_sqrt (by positivity : (1 + (1 - x) ^ 2) ≠ 0)).comp x hu
    exact hsq.differentiableAt
  · rw [neg_one_sq, mul_one, one_mul, Real.sq_sqrt (by positivity)]
    ring

/-- Inverse spatial-amplitude solution (`Section 3.2`, `\eqref{eq90}`--`\eqref{eq91}`,
lines 535--546): given an arbitrary nonvanishing profile `h(x)` and a positive amplitude `r(x)`
satisfying `r(x) f(r(x)) = h(x)` and `g(r(x)) = C_1 + r(x)^{-1}(C_2^2 h(x)^{-3} - h''(x))`,
the wave `u(x, t) = r(x) e^{i (C_1 t + C_2 I_0(x) + C_3)}` (`I_0'(x) = h(x)^{-2}`) solves
`\eqref{eq01}`. -/
theorem inverse_spatial_solution {I : Set ℝ} (hI : IsOpen I)
    {f g h r I₀ : ℝ → ℝ} (C₁ C₂ C₃ : ℝ)
    (hr_pos : ∀ x ∈ I, 0 < r x)
    (hr_diff : ∀ x ∈ I, DifferentiableAt ℝ r x)
    (hf_diff : ∀ x ∈ I, DifferentiableAt ℝ f (r x))
    (hh_second : ∀ x ∈ I, DifferentiableAt ℝ (deriv h) x)
    (hh_ne : ∀ x ∈ I, h x ≠ 0)
    (hh_eq : ∀ x ∈ I, r x * f (r x) = h x)
    (hg_eq : ∀ x ∈ I, g (r x) = C₁ + (r x)⁻¹ * (C₂ ^ 2 * (h x) ^ (-3 : ℤ) - deriv (deriv h) x))
    (hI₀ : ∀ x ∈ I, HasDerivAt I₀ ((h x) ^ (-2 : ℤ)) x) :
    IsGNLSESolutionOn (I ×ˢ Set.univ) f g
      (polarWave (fun x _ ↦ r x) (fun x t ↦ C₁ * t + C₂ * I₀ x + C₃)) := by
  have hev_h : ∀ x ∈ I, (fun y ↦ r y * f (r y)) =ᶠ[nhds x] h :=
    fun x hx ↦ (hI.eventually_mem hx).mono fun y hy ↦ hh_eq y hy
  have hev_dh : ∀ x ∈ I, deriv (fun y ↦ r y * f (r y)) =ᶠ[nhds x] deriv h :=
    fun x hx ↦ (hI.eventually_mem hx).mono fun y hy ↦ (hev_h y hy).deriv_eq
  have hh_rf_second : ∀ x ∈ I, DifferentiableAt ℝ (deriv (fun y ↦ r y * f (r y))) x :=
    fun x hx ↦ (hh_second x hx).congr_of_eventuallyEq (hev_dh x hx)
  have hh_rf_ne : ∀ x ∈ I, r x * f (r x) ≠ 0 := fun x hx ↦ by
    rw [hh_eq x hx]
    exact hh_ne x hx
  have hI₀' : ∀ x ∈ I, HasDerivAt I₀ ((r x * f (r x)) ^ (-2 : ℤ)) x := fun x hx ↦ by
    rw [hh_eq x hx]
    exact hI₀ x hx
  refine spatial_amplitude_autonomous_ode hI C₁ C₂ C₃ hr_pos hr_diff hf_diff hh_rf_second
    hh_rf_ne hI₀' ?_
  intro x hx
  rw [(hev_dh x hx).deriv_eq, hh_eq x hx, hg_eq x hx]
  have hr_ne : r x ≠ 0 := (hr_pos x hx).ne'
  calc
    deriv (deriv h) x - C₂ ^ 2 * (h x) ^ (-3 : ℤ) - C₁ * r x +
        r x * (C₁ + (r x)⁻¹ * (C₂ ^ 2 * (h x) ^ (-3 : ℤ) - deriv (deriv h) x))
      = deriv (deriv h) x - C₂ ^ 2 * (h x) ^ (-3 : ℤ) +
          (r x * (r x)⁻¹) * (C₂ ^ 2 * (h x) ^ (-3 : ℤ) - deriv (deriv h) x) := by ring
    _ = deriv (deriv h) x - C₂ ^ 2 * (h x) ^ (-3 : ℤ) +
          1 * (C₂ ^ 2 * (h x) ^ (-3 : ℤ) - deriv (deriv h) x) := by rw [mul_inv_cancel₀ hr_ne]
    _ = 0 := by ring

/-- Stationary (`C_2 = 0`) inverse spatial-amplitude solution (`Section 3.2`,
`\eqref{eq90}`--`\eqref{eq91}`, lines 535--546): when `r(x) f(r(x)) = h(x)` and
`g(r(x)) = C_1 - r(x)^{-1} h''(x)`, the stationary wave `u(x, t) = r(x) e^{i (C_1 t + C_3)}`
solves `\eqref{eq01}`. -/
theorem inverse_spatial_stationary_solution {I : Set ℝ} (hI : IsOpen I)
    {f g h r : ℝ → ℝ} (C₁ C₃ : ℝ)
    (hr_pos : ∀ x ∈ I, 0 < r x)
    (hr_diff : ∀ x ∈ I, DifferentiableAt ℝ r x)
    (hf_diff : ∀ x ∈ I, DifferentiableAt ℝ f (r x))
    (hh_second : ∀ x ∈ I, DifferentiableAt ℝ (deriv h) x)
    (hh_eq : ∀ x ∈ I, r x * f (r x) = h x)
    (hg_eq : ∀ x ∈ I, g (r x) = C₁ - (r x)⁻¹ * deriv (deriv h) x) :
    IsGNLSESolutionOn (I ×ˢ Set.univ) f g
      (polarWave (fun x _ ↦ r x) (fun _ t ↦ C₁ * t + C₃)) := by
  have hev_h : ∀ x ∈ I, (fun y ↦ r y * f (r y)) =ᶠ[nhds x] h :=
    fun x hx ↦ (hI.eventually_mem hx).mono fun y hy ↦ hh_eq y hy
  have hev_dh : ∀ x ∈ I, deriv (fun y ↦ r y * f (r y)) =ᶠ[nhds x] deriv h :=
    fun x hx ↦ (hI.eventually_mem hx).mono fun y hy ↦ (hev_h y hy).deriv_eq
  have hh_rf_second : ∀ x ∈ I, DifferentiableAt ℝ (deriv (fun y ↦ r y * f (r y))) x :=
    fun x hx ↦ (hh_second x hx).congr_of_eventuallyEq (hev_dh x hx)
  refine stationary_soliton_solution hI C₁ C₃ (fun x hx ↦ (hr_pos x hx).le) hr_diff hf_diff
    hh_rf_second ?_
  intro x hx
  rw [(hev_dh x hx).deriv_eq, hg_eq x hx]
  have hr_ne : r x ≠ 0 := (hr_pos x hx).ne'
  calc
    deriv (deriv h) x - C₁ * r x + r x * (C₁ - (r x)⁻¹ * deriv (deriv h) x)
      = deriv (deriv h) x - (r x * (r x)⁻¹) * deriv (deriv h) x := by ring
    _ = deriv (deriv h) x - 1 * deriv (deriv h) x := by rw [mul_inv_cancel₀ hr_ne]
    _ = 0 := by ring

/-- Power-law profile `h(x) = a (x + b)^k` inverse solution (`Section 3.2`, Example 2,
`\eqref{eq92}`--`\eqref{eq94}`, lines 553--572): for `a > 0`, `k \ne 0`, `x + b > 0`,
`r(x) f(r(x)) = a (x + b)^k`, and
`g(\rho) = C_1 + C_2^2 \rho^{-4} f(\rho)^{-3} - a^{2/k} k (k - 1) \rho^{-2/k} f(\rho)^{(k - 2)/k}`,
the wave `u(x, t) = r(x) e^{i (C_1 t + C_2 I_0(x) + C_3)}` solves `\eqref{eq01}`. -/
theorem power_h_inverse_solution {I : Set ℝ} (hI : IsOpen I)
    {f g r I₀ : ℝ → ℝ} {a b k C₁ C₂ C₃ : ℝ}
    (ha : 0 < a) (hk : k ≠ 0)
    (hxb : ∀ x ∈ I, 0 < x + b)
    (hr_pos : ∀ x ∈ I, 0 < r x)
    (hr_diff : ∀ x ∈ I, DifferentiableAt ℝ r x)
    (hf_diff : ∀ x ∈ I, DifferentiableAt ℝ f (r x))
    (hh_eq : ∀ x ∈ I, r x * f (r x) = a * (x + b) ^ k)
    (hg_eq : ∀ ρ, 0 < ρ → 0 < f ρ →
      g ρ = C₁ + C₂ ^ 2 * ρ ^ (-4 : ℤ) * (f ρ) ^ (-3 : ℤ) -
        a ^ (2 / k) * k * (k - 1) * ρ ^ (-2 / k) * (f ρ) ^ ((k - 2) / k))
    (hI₀ : ∀ x ∈ I, HasDerivAt I₀ ((a * (x + b) ^ k) ^ (-2 : ℤ)) x) :
    IsGNLSESolutionOn (I ×ˢ Set.univ) f g
      (polarWave (fun x _ ↦ r x) (fun x t ↦ C₁ * t + C₂ * I₀ x + C₃)) := by
  let h : ℝ → ℝ := fun x ↦ a * (x + b) ^ k
  have hh_deriv1 : ∀ x ∈ I, HasDerivAt h (a * k * (x + b) ^ (k - 1)) x := by
    intro x hx
    have hd1 : HasDerivAt (fun y ↦ y + b) 1 x := (hasDerivAt_id x).add_const b
    have hd2 :=
      ((Real.hasDerivAt_rpow_const (p := k) (Or.inl (hxb x hx).ne')).comp x hd1).const_mul a
    refine hd2.congr_deriv ?_
    ring
  have hh_deriv2 : ∀ x ∈ I, HasDerivAt (deriv h) (a * k * (k - 1) * (x + b) ^ (k - 2)) x := by
    intro x hx
    have hev : deriv h =ᶠ[nhds x] fun y ↦ a * k * (y + b) ^ (k - 1) :=
      (hI.eventually_mem hx).mono fun y hy ↦ (hh_deriv1 y hy).deriv
    have hd1 : HasDerivAt (fun y ↦ y + b) 1 x := (hasDerivAt_id x).add_const b
    have hd2 := ((Real.hasDerivAt_rpow_const (p := k - 1)
      (Or.inl (hxb x hx).ne')).comp x hd1).const_mul (a * k)
    refine (hd2.congr_of_eventuallyEq hev).congr_deriv ?_
    ring_nf
  refine inverse_spatial_solution hI C₁ C₂ C₃ hr_pos hr_diff hf_diff
    (fun x hx ↦ (hh_deriv2 x hx).differentiableAt)
    (fun x hx ↦ mul_ne_zero ha.ne' (Real.rpow_pos_of_pos (hxb x hx) k).ne')
    hh_eq ?_ hI₀
  intro x hx
  have hh_pos : 0 < a * (x + b) ^ k := mul_pos ha (Real.rpow_pos_of_pos (hxb x hx) k)
  have hf_pos : 0 < f (r x) := pos_of_mul_pos_right (hh_eq x hx ▸ hh_pos) (hr_pos x hx).le
  rw [hg_eq (r x) (hr_pos x hx) hf_pos, (hh_deriv2 x hx).deriv]
  have hr_ne : r x ≠ 0 := (hr_pos x hx).ne'
  have hterm1 : C₂ ^ 2 * (r x) ^ (-4 : ℤ) * (f (r x)) ^ (-3 : ℤ) =
      (r x)⁻¹ * (C₂ ^ 2 * (h x) ^ (-3 : ℤ)) := by
    have hz_r : (r x) ^ (-4 : ℤ) = (r x)⁻¹ * (r x) ^ (-3 : ℤ) := by
      have hz : (r x) ^ (-1 : ℤ) * (r x) ^ (-3 : ℤ) = (r x) ^ (-1 + (-3) : ℤ) :=
        (zpow_add₀ hr_ne (-1) (-3)).symm
      simpa using hz.symm
    have hz_h : (h x) ^ (-3 : ℤ) = (r x) ^ (-3 : ℤ) * (f (r x)) ^ (-3 : ℤ) := by
      dsimp only [h]
      rw [← hh_eq x hx, mul_zpow]
    rw [hz_r, hz_h]
    ring
  have hbase : (x + b) ^ k = a⁻¹ * r x * f (r x) := by
    have h0 := hh_eq x hx
    calc
      (x + b) ^ k = a⁻¹ * (a * (x + b) ^ k) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      _ = a⁻¹ * (r x * f (r x)) := by rw [h0]
      _ = a⁻¹ * r x * f (r x) := by ring
  have hpow_k2 : (x + b) ^ (k - 2) =
      (a⁻¹) ^ ((k - 2) / k) * (r x) ^ ((k - 2) / k) * (f (r x)) ^ ((k - 2) / k) := by
    have h1 : ((x + b) ^ k) ^ ((k - 2) / k) = (x + b) ^ (k - 2) := by
      rw [← Real.rpow_mul (hxb x hx).le, mul_div_cancel₀ (k - 2) hk]
    rw [← h1, hbase, Real.mul_rpow (mul_nonneg (inv_nonneg.mpr ha.le) (hr_pos x hx).le) hf_pos.le,
      Real.mul_rpow (inv_nonneg.mpr ha.le) (hr_pos x hx).le]
  have ha_pow : a * (a⁻¹) ^ ((k - 2) / k) = a ^ (2 / k) := by
    rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
    conv_lhs => lhs; rw [← Real.rpow_one a]
    rw [← Real.rpow_add ha]
    congr 1
    field_simp [hk]
    ring
  have hr_pow : (r x)⁻¹ * (r x) ^ ((k - 2) / k) = (r x) ^ (-2 / k) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add (hr_pos x hx)]
    congr 1
    field_simp [hk]
    ring
  have hterm2 : a ^ (2 / k) * k * (k - 1) * (r x) ^ (-2 / k) * (f (r x)) ^ ((k - 2) / k) =
      (r x)⁻¹ * (a * k * (k - 1) * (x + b) ^ (k - 2)) := by
    rw [hpow_k2, ← ha_pow, ← hr_pow]
    ring
  rw [hterm1, hterm2]
  ring

/-- Special case `C_2 = 0, k = -1` of Example 2 (`Section 3.2`, `\eqref{eq95}`--`\eqref{eq52}`,
lines 574--588): for `a \ne 0`, `x + b \ne 0`, `r(x) f(r(x)) = a (x + b)^{-1}`, and
`g(\rho) = C_1 - 2 a^{-2} \rho^2 f(\rho)^3`, the stationary wave
`u(x, t) = r(x) e^{i (C_1 t + C_3)}` solves `\eqref{eq01}`. -/
theorem power_h_inverse_k_neg_one_solution {I : Set ℝ} (hI : IsOpen I)
    {f g r : ℝ → ℝ} {a b C₁ C₃ : ℝ}
    (ha : a ≠ 0)
    (hxb : ∀ x ∈ I, x + b ≠ 0)
    (hr_pos : ∀ x ∈ I, 0 < r x)
    (hr_diff : ∀ x ∈ I, DifferentiableAt ℝ r x)
    (hf_diff : ∀ x ∈ I, DifferentiableAt ℝ f (r x))
    (hh_eq : ∀ x ∈ I, r x * f (r x) = a * (x + b)⁻¹)
    (hg_eq : ∀ ρ, g ρ = C₁ - 2 * a ^ (-2 : ℤ) * ρ ^ 2 * (f ρ) ^ 3) :
    IsGNLSESolutionOn (I ×ˢ Set.univ) f g
      (polarWave (fun x _ ↦ r x) (fun _ t ↦ C₁ * t + C₃)) := by
  let h : ℝ → ℝ := fun x ↦ a * (x + b)⁻¹
  have hh_deriv1 : ∀ x ∈ I, HasDerivAt h (-a * ((x + b) ^ 2)⁻¹) x := by
    intro x hx
    have hd1 : HasDerivAt (fun y ↦ y + b) 1 x := (hasDerivAt_id x).add_const b
    have hd2 := (hd1.inv (hxb x hx)).const_mul a
    refine hd2.congr_deriv ?_
    ring
  have hh_deriv2 : ∀ x ∈ I, HasDerivAt (deriv h) (2 * a * ((x + b) ^ 3)⁻¹) x := by
    intro x hx
    have hev : deriv h =ᶠ[nhds x] fun y ↦ -a * ((y + b) ^ 2)⁻¹ :=
      (hI.eventually_mem hx).mono fun y hy ↦ (hh_deriv1 y hy).deriv
    have hd1 : HasDerivAt (fun y ↦ (y + b) ^ 2) (2 * (x + b)) x := by
      have h0 := ((hasDerivAt_id x).add_const b).pow 2
      refine h0.congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hd2 := (hd1.inv (pow_ne_zero 2 (hxb x hx))).const_mul (-a)
    refine (hd2.congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [hxb x hx]
  refine inverse_spatial_stationary_solution hI C₁ C₃ hr_pos hr_diff hf_diff
    (fun x hx ↦ (hh_deriv2 x hx).differentiableAt)
    hh_eq ?_
  intro x hx
  rw [hg_eq (r x), (hh_deriv2 x hx).deriv]
  have hinv : (x + b)⁻¹ = a⁻¹ * r x * f (r x) := by
    have h0 := hh_eq x hx
    calc
      (x + b)⁻¹ = a⁻¹ * (a * (x + b)⁻¹) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      _ = a⁻¹ * (r x * f (r x)) := by rw [h0]
      _ = a⁻¹ * r x * f (r x) := by ring
  have hinv3 : ((x + b) ^ 3)⁻¹ = (a⁻¹ * r x * f (r x)) ^ 3 := by
    rw [← inv_pow, hinv]
  rw [hinv3, zpow_neg a 2]
  field_simp [ha, (hr_pos x hx).ne']

/-- Trigonometric profile `h(x) = a \cos(k x + b)` inverse solution (`Section 3.2`, Example 3,
`\eqref{eq51}`, lines 589--600): when `r(x) f(r(x)) = a \cos(k x + b)` and
`g(\rho) = C_1 + k^2 f(\rho)`, the stationary wave `u(x, t) = r(x) e^{i (C_1 t + C_3)}` solves
`\eqref{eq01}`. -/
theorem cosine_h_inverse_solution {I : Set ℝ} (hI : IsOpen I)
    {f g r : ℝ → ℝ} {a b k C₁ C₃ : ℝ}
    (hr_pos : ∀ x ∈ I, 0 < r x)
    (hr_diff : ∀ x ∈ I, DifferentiableAt ℝ r x)
    (hf_diff : ∀ x ∈ I, DifferentiableAt ℝ f (r x))
    (hh_eq : ∀ x ∈ I, r x * f (r x) = a * Real.cos (k * x + b))
    (hg_eq : ∀ ρ, g ρ = C₁ + k ^ 2 * f ρ) :
    IsGNLSESolutionOn (I ×ˢ Set.univ) f g
      (polarWave (fun x _ ↦ r x) (fun _ t ↦ C₁ * t + C₃)) := by
  let h : ℝ → ℝ := fun x ↦ a * Real.cos (k * x + b)
  have hh_deriv1 : ∀ x ∈ I, HasDerivAt h (-a * k * Real.sin (k * x + b)) x := by
    intro x _
    have hd1 : HasDerivAt (fun y ↦ k * y + b) k x := by
      have h0 := ((hasDerivAt_id x).const_mul k).add_const b
      refine h0.congr_deriv ?_
      ring
    have hd2 := ((Real.hasDerivAt_cos (k * x + b)).comp x hd1).const_mul a
    refine hd2.congr_deriv ?_
    ring
  have hh_deriv2 : ∀ x ∈ I, HasDerivAt (deriv h) (-k ^ 2 * h x) x := by
    intro x hx
    have hev : deriv h =ᶠ[nhds x] fun y ↦ -a * k * Real.sin (k * y + b) :=
      (hI.eventually_mem hx).mono fun y hy ↦ (hh_deriv1 y hy).deriv
    have hd1 : HasDerivAt (fun y ↦ k * y + b) k x := by
      have h0 := ((hasDerivAt_id x).const_mul k).add_const b
      refine h0.congr_deriv ?_
      ring
    have hd2 := ((Real.hasDerivAt_sin (k * x + b)).comp x hd1).const_mul (-a * k)
    refine (hd2.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [h]
    ring
  refine inverse_spatial_stationary_solution hI C₁ C₃ hr_pos hr_diff hf_diff
    (fun x hx ↦ (hh_deriv2 x hx).differentiableAt)
    hh_eq ?_
  intro x hx
  rw [hg_eq (r x), (hh_deriv2 x hx).deriv]
  dsimp only [h]
  rw [← hh_eq x hx]
  have hr_ne : r x ≠ 0 := (hr_pos x hx).ne'
  calc
    C₁ + k ^ 2 * f (r x) = C₁ + k ^ 2 * ((r x)⁻¹ * r x) * f (r x) := by
      rw [inv_mul_cancel₀ hr_ne, mul_one]
    _ = C₁ - (r x)⁻¹ * (-k ^ 2 * (r x * f (r x))) := by ring

/-- Exponential profile `h(x) = a e^{k x} + b e^{-k x}` inverse solution (`Section 3.2`,
Example 4, `\eqref{eq53}`, lines 602--611): when `r(x) f(r(x)) = a e^{k x} + b e^{-k x}` and
`g(\rho) = C_1 - k^2 f(\rho)`, the stationary wave `u(x, t) = r(x) e^{i (C_1 t + C_3)}` solves
`\eqref{eq01}`. -/
theorem cosh_sinh_h_inverse_solution {I : Set ℝ} (hI : IsOpen I)
    {f g r : ℝ → ℝ} {a b k C₁ C₃ : ℝ}
    (hr_pos : ∀ x ∈ I, 0 < r x)
    (hr_diff : ∀ x ∈ I, DifferentiableAt ℝ r x)
    (hf_diff : ∀ x ∈ I, DifferentiableAt ℝ f (r x))
    (hh_eq : ∀ x ∈ I, r x * f (r x) = a * Real.exp (k * x) + b * Real.exp (-k * x))
    (hg_eq : ∀ ρ, g ρ = C₁ - k ^ 2 * f ρ) :
    IsGNLSESolutionOn (I ×ˢ Set.univ) f g
      (polarWave (fun x _ ↦ r x) (fun _ t ↦ C₁ * t + C₃)) := by
  let h : ℝ → ℝ := fun x ↦ a * Real.exp (k * x) + b * Real.exp (-k * x)
  have hh_deriv1 : ∀ x ∈ I,
      HasDerivAt h (a * k * Real.exp (k * x) - b * k * Real.exp (-k * x)) x := by
    intro x _
    have hd1 : HasDerivAt (fun y ↦ k * y) k x := by
      have h0 := (hasDerivAt_id x).const_mul k
      refine h0.congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun y ↦ -k * y) (-k) x := by
      have h0 := (hasDerivAt_id x).const_mul (-k)
      refine h0.congr_deriv ?_
      ring
    have he1 := ((Real.hasDerivAt_exp (k * x)).comp x hd1).const_mul a
    have he2 := ((Real.hasDerivAt_exp (-k * x)).comp x hd2).const_mul b
    refine (he1.add he2).congr_deriv ?_
    ring
  have hh_deriv2 : ∀ x ∈ I, HasDerivAt (deriv h) (k ^ 2 * h x) x := by
    intro x hx
    have hev : deriv h =ᶠ[nhds x] fun y ↦ a * k * Real.exp (k * y) - b * k * Real.exp (-k * y) :=
      (hI.eventually_mem hx).mono fun y hy ↦ (hh_deriv1 y hy).deriv
    have hd1 : HasDerivAt (fun y ↦ k * y) k x := by
      have h0 := (hasDerivAt_id x).const_mul k
      refine h0.congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun y ↦ -k * y) (-k) x := by
      have h0 := (hasDerivAt_id x).const_mul (-k)
      refine h0.congr_deriv ?_
      ring
    have he1 := ((Real.hasDerivAt_exp (k * x)).comp x hd1).const_mul (a * k)
    have he2 := ((Real.hasDerivAt_exp (-k * x)).comp x hd2).const_mul (b * k)
    refine ((he1.sub he2).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [h]
    ring
  refine inverse_spatial_stationary_solution hI C₁ C₃ hr_pos hr_diff hf_diff
    (fun x hx ↦ (hh_deriv2 x hx).differentiableAt)
    hh_eq ?_
  intro x hx
  rw [hg_eq (r x), (hh_deriv2 x hx).deriv]
  dsimp only [h]
  rw [← hh_eq x hx]
  have hr_ne : r x ≠ 0 := (hr_pos x hx).ne'
  calc
    C₁ - k ^ 2 * f (r x) = C₁ - k ^ 2 * ((r x)⁻¹ * r x) * f (r x) := by
      rw [inv_mul_cancel₀ hr_ne, mul_one]
    _ = C₁ - (r x)⁻¹ * (k ^ 2 * (r x * f (r x))) := by ring

end

end Papers.arxiv_2411_13713
