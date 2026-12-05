module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v1), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Quadratic Schrödinger Equation, Ehrenfest ODE, and Gaussian Wavepacket

Formalizes the 1D real-space Schrödinger equation with quadratic potential
`V(x) = (1/2) a x^2 + b x` (`a > 0`) and Gaussian initial state (`appendix.tex:1364-1389`,
`1493`, `1498`):

1. **Ehrenfest ODE uniqueness (`ehrenfest_quadratic_expectation`)**: solves `x' = p`,
   `p' = -a x - b` with `x(0) = p(0) = 0`, yielding `⟨x⟩_t = (b/a)(cos(√a t) - 1)`
   (`eqn:expect_X`) and the IonQ case `a = 2, b = -1/2`.
2. **Exact Gaussian wavepacket (`gaussianWavepacket`)**: solves the 1D Schrödinger PDE for general
   `a > 0`, `b : ℝ`, `σ > 0` with Gaussian initial state (`appendix.tex:1371`), proving unit `L^2`
   normalization, `⟨x⟩_t` (`eqn:expect_X`), and the exact kinetic energy formula
   `(1/2) ⟨p^2⟩_t = -(5/16) cos(√2 t)^2 + 9/16` (`appendix.tex:1498`) for the Fock vacuum
   initial state `Ψ₀(x) = π^{-1/4} e^{-x^2/2}` (`σ = 1 / √2`).

## Main declarations

- `Papers.arxiv_2401_08550.ehrenfestExactX`, `ehrenfestExactP`,
  `ehrenfest_quadratic_expectation`, `ehrenfest_quadratic_expectation_ionq`.
- `Papers.arxiv_2401_08550.gaussianGamma0`, `gaussianZ`, `gaussianW`, `gaussianAlpha`,
  `gaussianPhase`, `gaussianWavepacket`.
- `Papers.arxiv_2401_08550.gaussianWavepacket_init`, `gaussianWavepacket_schrodinger_pde`,
  `gaussianWavepacket_l2_norm`, `gaussianWavepacket_expect_x`,
  `gaussianWavepacket_kinetic_energy`, `gaussianWavepacket_ionq_vacuum_kinetic_energy`.

## Source correspondence

Corresponds to `arXiv:2401.08550v2`:
- `appendix.tex:1364-1389` (`\label{eqn:expect_X}`): `ehrenfest_quadratic_expectation`,
  `gaussianWavepacket_schrodinger_pde`, `gaussianWavepacket_expect_x`.
- `appendix.tex:1493, 1498`: `ehrenfest_quadratic_expectation_ionq`,
  `gaussianWavepacket_ionq_vacuum_kinetic_energy`.

## Formalization notes

For the IonQ Fock-space simulation (`main.tex:689`, `appendix.tex:1477`), the vacuum initial
state `|0⟩` corresponds to `Ψ₀(x) = π^{-1/4} e^{-x^2/2}` (`σ = 1 / √2`), under which
`appendix.tex:1498` (`(1/2) ⟨p^2⟩_t = -(5/16) cos(√2 t)^2 + 9/16`) is exact.
-/

public section

namespace Papers.arxiv_2401_08550

noncomputable section

/-! ### 1. Ehrenfest Hamiltonian ODE and Uniqueness (`eqn:expect_X`) -/

/-- Exact position expectation trajectory `q(t) = (b / a) * (cos (√a * t) - 1)`
(`eqn:expect_X`, `appendix.tex:1375`). -/
def ehrenfestExactX (a b t : ℝ) : ℝ := (b / a) * (Real.cos (Real.sqrt a * t) - 1)

theorem ehrenfestExactX_def (a b t : ℝ) :
    ehrenfestExactX a b t = (b / a) * (Real.cos (Real.sqrt a * t) - 1) := by
  unfold ehrenfestExactX; rfl

/-- Exact momentum expectation trajectory `p(t) = -(b / √a) * sin (√a * t)`. -/
def ehrenfestExactP (a b t : ℝ) : ℝ := -(b / Real.sqrt a) * Real.sin (Real.sqrt a * t)

theorem ehrenfestExactP_def (a b t : ℝ) :
    ehrenfestExactP a b t = -(b / Real.sqrt a) * Real.sin (Real.sqrt a * t) := by
  unfold ehrenfestExactP; rfl

@[simp] theorem ehrenfestExactX_zero (a b : ℝ) : ehrenfestExactX a b 0 = 0 := by
  simp [ehrenfestExactX_def]

@[simp] theorem ehrenfestExactP_zero (a b : ℝ) : ehrenfestExactP a b 0 = 0 := by
  simp [ehrenfestExactP_def]

theorem hasDerivAt_ehrenfestExactX {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    HasDerivAt (ehrenfestExactX a b) (ehrenfestExactP a b t) t := by
  have hω : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt a * s) (Real.sqrt a) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt a)
  have hcos := ((Real.hasDerivAt_cos (Real.sqrt a * t)).comp t hlin).sub_const 1
  refine (hcos.const_mul (b / a)).congr_deriv ?_
  rw [ehrenfestExactP_def, show b / a = b / (Real.sqrt a * Real.sqrt a) by
    rw [Real.mul_self_sqrt ha.le]]
  field_simp [hω]

theorem hasDerivAt_ehrenfestExactP {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    HasDerivAt (ehrenfestExactP a b) (-a * ehrenfestExactX a b t - b) t := by
  have hω : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt a * s) (Real.sqrt a) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt a)
  have hsin := (Real.hasDerivAt_sin (Real.sqrt a * t)).comp t hlin
  refine (hsin.const_mul (-(b / Real.sqrt a))).congr_deriv ?_
  rw [ehrenfestExactX_def]
  field_simp [ha.ne', hω]
  ring

/-- Uniqueness for the Ehrenfest Hamiltonian system (`appendix.tex:1379-1388`). -/
theorem ehrenfest_quadratic_expectation {a : ℝ} (ha : 0 < a) (b : ℝ) {x p : ℝ → ℝ}
    (hx0 : x 0 = 0) (hp0 : p 0 = 0)
    (hx : ∀ t, HasDerivAt x (p t) t) (hp : ∀ t, HasDerivAt p (-a * x t - b) t) (t : ℝ) :
    x t = (b / a) * (Real.cos (Real.sqrt a * t) - 1) ∧
    p t = -(b / Real.sqrt a) * Real.sin (Real.sqrt a * t) := by
  let u : ℝ → ℝ := fun s ↦ x s - ehrenfestExactX a b s
  let v : ℝ → ℝ := fun s ↦ p s - ehrenfestExactP a b s
  let E : ℝ → ℝ := fun s ↦ v s ^ 2 + a * u s ^ 2
  have hE0 : E 0 = 0 := by simp [E, u, v, hx0, hp0]
  have hEderiv : ∀ s, HasDerivAt E 0 s := fun s ↦ by
    have hu : HasDerivAt u (v s) s := (hx s).fun_sub (hasDerivAt_ehrenfestExactX ha b s)
    have hv : HasDerivAt v (-a * u s) s :=
      ((hp s).fun_sub (hasDerivAt_ehrenfestExactP ha b s)).congr_deriv (by dsimp [u]; ring)
    exact ((hv.fun_pow 2).fun_add ((hu.fun_pow 2).const_mul a)).congr_deriv (by ring)
  have hEconst : E t = 0 := by
    rw [← hE0]
    exact is_const_of_deriv_eq_zero (fun s ↦ (hEderiv s).differentiableAt)
      (fun s ↦ (hEderiv s).deriv) t 0
  have hv0 : v t = 0 := by nlinarith [sq_nonneg (v t), sq_nonneg (u t)]
  have hu0 : u t = 0 := by
    have hausq : a * u t ^ 2 = 0 := by nlinarith [sq_nonneg (v t), sq_nonneg (u t)]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hausq).resolve_left ha.ne')
  exact ⟨sub_eq_zero.mp hu0, sub_eq_zero.mp hv0⟩

/-- IonQ experiment instantiation of `eqn:expect_X` (`a = 2, b = -1/2`, `appendix.tex:1493`):
`⟨x⟩_t = (1/4) * (1 - cos (√2 * t))`. -/
theorem ehrenfest_quadratic_expectation_ionq {x p : ℝ → ℝ} (hx0 : x 0 = 0) (hp0 : p 0 = 0)
    (hx : ∀ t, HasDerivAt x (p t) t) (hp : ∀ t, HasDerivAt p (-2 * x t + 1 / 2) t) (t : ℝ) :
    x t = (1 / 4 : ℝ) * (1 - Real.cos (Real.sqrt 2 * t)) := by
  have h := (ehrenfest_quadratic_expectation (by norm_num : (0 : ℝ) < 2) (-1 / 2)
    hx0 hp0 hx (fun s ↦ (hp s).congr_deriv (by ring)) t).1
  linarith

/-! ### 2. Exact Time-Dependent Gaussian Wavepacket for 1D Quadratic Potential -/

/-- Initial Gaussian inverse variance exponent `γ₀ = 1 / (4 * σ^2)`. -/
def gaussianGamma0 (σ : ℝ) : ℝ := 1 / (4 * σ ^ 2)

theorem gaussianGamma0_def (σ : ℝ) : gaussianGamma0 σ = 1 / (4 * σ ^ 2) := by
  unfold gaussianGamma0; rfl

theorem gaussianGamma0_pos {σ : ℝ} (hσ : σ ≠ 0) : 0 < gaussianGamma0 σ := by
  rw [gaussianGamma0_def]; positivity

/-- Complex width denominator `z(t) = √a cos(√a t) + i (2 γ₀) sin(√a t)`. -/
def gaussianZ (a σ t : ℝ) : ℂ :=
  (Real.sqrt a : ℂ) * (Real.cos (Real.sqrt a * t) : ℂ) +
    Complex.I * ((2 * gaussianGamma0 σ : ℝ) : ℂ) * (Real.sin (Real.sqrt a * t) : ℂ)

theorem gaussianZ_def (a σ t : ℝ) :
    gaussianZ a σ t = (Real.sqrt a : ℂ) * (Real.cos (Real.sqrt a * t) : ℂ) +
      Complex.I * ((2 * gaussianGamma0 σ : ℝ) : ℂ) * (Real.sin (Real.sqrt a * t) : ℂ) := by
  unfold gaussianZ; rfl

/-- Complex width numerator `w(t) = (2 γ₀) cos(√a t) + i √a sin(√a t)`. -/
def gaussianW (a σ t : ℝ) : ℂ :=
  ((2 * gaussianGamma0 σ : ℝ) : ℂ) * (Real.cos (Real.sqrt a * t) : ℂ) +
    Complex.I * (Real.sqrt a : ℂ) * (Real.sin (Real.sqrt a * t) : ℂ)

theorem gaussianW_def (a σ t : ℝ) :
    gaussianW a σ t = ((2 * gaussianGamma0 σ : ℝ) : ℂ) * (Real.cos (Real.sqrt a * t) : ℂ) +
      Complex.I * (Real.sqrt a : ℂ) * (Real.sin (Real.sqrt a * t) : ℂ) := by
  unfold gaussianW; rfl

/-- Time-dependent complex Gaussian exponent `α(t) = (√a / 2) * w(t) / z(t)`. -/
def gaussianAlpha (a σ t : ℝ) : ℂ :=
  ((Real.sqrt a / 2 : ℝ) : ℂ) * gaussianW a σ t / gaussianZ a σ t

theorem gaussianAlpha_def (a σ t : ℝ) :
    gaussianAlpha a σ t = ((Real.sqrt a / 2 : ℝ) : ℂ) * gaussianW a σ t / gaussianZ a σ t := by
  unfold gaussianAlpha; rfl

/-- Classical action phase `S(t) = ∫_0^t ((1/2) p(s)^2 - (1/2) a q(s)^2 - b q(s)) ds`. -/
def gaussianPhase (a b t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    ((1 / 2 : ℝ) * ehrenfestExactP a b s ^ 2 -
      (1 / 2 : ℝ) * a * ehrenfestExactX a b s ^ 2 - b * ehrenfestExactX a b s)

theorem gaussianPhase_def (a b t : ℝ) :
    gaussianPhase a b t = ∫ s in (0 : ℝ)..t,
      ((1 / 2 : ℝ) * ehrenfestExactP a b s ^ 2 -
        (1 / 2 : ℝ) * a * ehrenfestExactX a b s ^ 2 - b * ehrenfestExactX a b s) := by
  unfold gaussianPhase; rfl

/-- Exact normalized Gaussian solution `Ψ(t, x)` to
`i ∂_t Ψ = -(1/2) ∂_x^2 Ψ + ((1/2) a x^2 + b x) Ψ` with
`Ψ(0, x) = (1 / (2 π σ^2))^(1/4) exp(-x^2 / (4 σ^2))`. -/
def gaussianWavepacket (a b σ t x : ℝ) : ℂ :=
  (((2 * gaussianGamma0 σ / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (∫ s in (0 : ℝ)..t, gaussianAlpha a σ s) -
      gaussianAlpha a σ t * (((x - ehrenfestExactX a b t : ℝ) : ℂ) ^ 2) +
      Complex.I * (((ehrenfestExactP a b t * (x - ehrenfestExactX a b t) +
        gaussianPhase a b t : ℝ) : ℂ)))

theorem gaussianWavepacket_def (a b σ t x : ℝ) :
    gaussianWavepacket a b σ t x =
      (((2 * gaussianGamma0 σ / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (∫ s in (0 : ℝ)..t, gaussianAlpha a σ s) -
          gaussianAlpha a σ t * (((x - ehrenfestExactX a b t : ℝ) : ℂ) ^ 2) +
          Complex.I * (((ehrenfestExactP a b t * (x - ehrenfestExactX a b t) +
            gaussianPhase a b t : ℝ) : ℂ))) := by
  unfold gaussianWavepacket; rfl

private lemma normSq_real_add_I_mul_real (u v : ℝ) :
    ‖(u : ℂ) + Complex.I * (v : ℂ)‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem normSq_gaussianZ {a : ℝ} (ha : 0 < a) (σ t : ℝ) :
    ‖gaussianZ a σ t‖ ^ 2 =
      a * Real.cos (Real.sqrt a * t) ^ 2 +
        (2 * gaussianGamma0 σ) ^ 2 * Real.sin (Real.sqrt a * t) ^ 2 := by
  rw [gaussianZ_def, mul_assoc Complex.I, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    normSq_real_add_I_mul_real]
  simp only [mul_pow, Real.sq_sqrt ha.le]

private lemma normSq_gaussianW {a : ℝ} (ha : 0 < a) (σ t : ℝ) :
    ‖gaussianW a σ t‖ ^ 2 =
      (2 * gaussianGamma0 σ) ^ 2 * Real.cos (Real.sqrt a * t) ^ 2 +
        a * Real.sin (Real.sqrt a * t) ^ 2 := by
  rw [gaussianW_def, mul_assoc Complex.I, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    normSq_real_add_I_mul_real]
  simp only [mul_pow, Real.sq_sqrt ha.le]

theorem gaussianZ_ne_zero {a σ : ℝ} (ha : 0 < a) (hσ : σ ≠ 0) (t : ℝ) :
    gaussianZ a σ t ≠ 0 := by
  intro hz
  have h0 : ‖gaussianZ a σ t‖ ^ 2 = 0 := by simp [hz]
  rw [normSq_gaussianZ ha σ t] at h0
  have hγ : 0 < (2 * gaussianGamma0 σ) ^ 2 :=
    sq_pos_of_pos (mul_pos two_pos (gaussianGamma0_pos hσ))
  have hm : 0 < min a ((2 * gaussianGamma0 σ) ^ 2) := lt_min ha hγ
  nlinarith [Real.cos_sq_add_sin_sq (Real.sqrt a * t),
    min_le_left a ((2 * gaussianGamma0 σ) ^ 2), min_le_right a ((2 * gaussianGamma0 σ) ^ 2),
    sq_nonneg (Real.cos (Real.sqrt a * t)), sq_nonneg (Real.sin (Real.sqrt a * t))]

theorem continuous_gaussianZ (a σ : ℝ) : Continuous (gaussianZ a σ) := by
  unfold gaussianZ; fun_prop

theorem continuous_gaussianW (a σ : ℝ) : Continuous (gaussianW a σ) := by
  unfold gaussianW; fun_prop

theorem continuous_gaussianAlpha {a σ : ℝ} (ha : 0 < a) (hσ : σ ≠ 0) :
    Continuous (gaussianAlpha a σ) := by
  unfold gaussianAlpha
  exact (continuous_const.mul (continuous_gaussianW a σ)).div (continuous_gaussianZ a σ)
    (gaussianZ_ne_zero ha hσ)

theorem gaussianAlpha_zero {a : ℝ} (ha : 0 < a) (σ : ℝ) :
    gaussianAlpha a σ 0 = (gaussianGamma0 σ : ℂ) := by
  have hω : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  rw [gaussianAlpha_def, gaussianW_def, gaussianZ_def]
  simp only [mul_zero, Real.cos_zero, Complex.ofReal_one, mul_one, Real.sin_zero,
    Complex.ofReal_zero, add_zero, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul]
  field_simp [hω]

theorem gaussianWavepacket_init {a : ℝ} (ha : 0 < a) (b : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    gaussianWavepacket a b σ 0 x =
      (((1 / (2 * Real.pi * σ ^ 2)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-((x ^ 2 / (4 * σ ^ 2) : ℝ) : ℂ)) := by
  rw [gaussianWavepacket_def, gaussianAlpha_zero ha, ehrenfestExactX_zero, ehrenfestExactP_zero]
  simp only [gaussianPhase_def, intervalIntegral.integral_same, sub_zero, zero_mul, add_zero,
    Complex.ofReal_zero, mul_zero, zero_sub]
  have hcoef : 2 * gaussianGamma0 σ / Real.pi = 1 / (2 * Real.pi * σ ^ 2) := by
    rw [gaussianGamma0_def]; field_simp; ring
  have hexp : -((gaussianGamma0 σ : ℂ) * (x : ℂ) ^ 2) = -((x ^ 2 / (4 * σ ^ 2) : ℝ) : ℂ) := by
    rw [gaussianGamma0_def]; push_cast; ring
  rw [hcoef, hexp]

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring

private lemma I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num

theorem hasDerivAt_gaussianZ (a σ t : ℝ) :
    HasDerivAt (gaussianZ a σ) (Complex.I * (Real.sqrt a : ℂ) * gaussianW a σ t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt a * s) (Real.sqrt a) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt a)
  have h1 := (((Real.hasDerivAt_cos _).comp t hlin).ofReal_comp).const_mul (Real.sqrt a : ℂ)
  have h2 := (((Real.hasDerivAt_sin _).comp t hlin).ofReal_comp).const_mul
    (Complex.I * ((2 * gaussianGamma0 σ : ℝ) : ℂ))
  refine (h1.fun_add h2).congr_deriv ?_
  rw [gaussianW_def]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul]
  ring_nf; simp only [Complex.I_sq]; ring

theorem hasDerivAt_gaussianW (a σ t : ℝ) :
    HasDerivAt (gaussianW a σ) (Complex.I * (Real.sqrt a : ℂ) * gaussianZ a σ t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt a * s) (Real.sqrt a) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt a)
  have h1 := (((Real.hasDerivAt_cos _).comp t hlin).ofReal_comp).const_mul
    ((2 * gaussianGamma0 σ : ℝ) : ℂ)
  have h2 := (((Real.hasDerivAt_sin _).comp t hlin).ofReal_comp).const_mul
    (Complex.I * (Real.sqrt a : ℂ))
  refine (h1.fun_add h2).congr_deriv ?_
  rw [gaussianZ_def]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul]
  ring_nf; simp only [Complex.I_sq]; ring

theorem hasDerivAt_gaussianAlpha {a σ : ℝ} (ha : 0 < a) (hσ : σ ≠ 0) (t : ℝ) :
    HasDerivAt (gaussianAlpha a σ)
      (Complex.I * ((a / 2 : ℝ) : ℂ) - 2 * Complex.I * gaussianAlpha a σ t ^ 2) t := by
  have hz : gaussianZ a σ t ≠ 0 := gaussianZ_ne_zero ha hσ t
  have hnum := (hasDerivAt_gaussianW a σ t).const_mul ((Real.sqrt a / 2 : ℝ) : ℂ)
  refine (hnum.fun_div (hasDerivAt_gaussianZ a σ t) hz).congr_deriv ?_
  rw [gaussianAlpha_def]
  have hsq : (Real.sqrt a : ℂ) ^ 2 = (a : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
  push_cast; field_simp [hz]; rw [hsq]; ring

private lemma cdiv_re_eq_mul_conj_re_div_normSq (w z : ℂ) :
    (w / z).re = (w * star z).re / ‖z‖ ^ 2 := by
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.normSq_eq_norm_sq, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv, Complex.star_def]

theorem gaussianAlpha_re {a : ℝ} (ha : 0 < a) (σ t : ℝ) :
    (gaussianAlpha a σ t).re = a * gaussianGamma0 σ / ‖gaussianZ a σ t‖ ^ 2 := by
  rw [gaussianAlpha_def, cdiv_re_eq_mul_conj_re_div_normSq, gaussianW_def, gaussianZ_def]
  have hmul : ((((Real.sqrt a / 2 : ℝ) : ℂ) *
      (((2 * gaussianGamma0 σ : ℝ) : ℂ) * (Real.cos (Real.sqrt a * t) : ℂ) +
        Complex.I * (Real.sqrt a : ℂ) * (Real.sin (Real.sqrt a * t) : ℂ))) *
      star ((Real.sqrt a : ℂ) * (Real.cos (Real.sqrt a * t) : ℂ) +
        Complex.I * ((2 * gaussianGamma0 σ : ℝ) : ℂ) *
          (Real.sin (Real.sqrt a * t) : ℂ))).re =
      (Real.sqrt a * Real.sqrt a) * gaussianGamma0 σ *
        (Real.cos (Real.sqrt a * t) ^ 2 + Real.sin (Real.sqrt a * t) ^ 2) := by
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hmul, Real.mul_self_sqrt ha.le, Real.cos_sq_add_sin_sq, mul_one]

theorem gaussianAlpha_re_pos {a σ : ℝ} (ha : 0 < a) (hσ : σ ≠ 0) (t : ℝ) :
    0 < (gaussianAlpha a σ t).re := by
  rw [gaussianAlpha_re ha]
  have hz : 0 < ‖gaussianZ a σ t‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (gaussianZ_ne_zero ha hσ t))
  exact div_pos (mul_pos ha (gaussianGamma0_pos hσ)) hz

private lemma hasDerivAt_gaussianPhase (a b t : ℝ) :
    HasDerivAt (gaussianPhase a b)
      ((1 / 2 : ℝ) * ehrenfestExactP a b t ^ 2 -
        (1 / 2 : ℝ) * a * ehrenfestExactX a b t ^ 2 - b * ehrenfestExactX a b t) t := by
  unfold gaussianPhase
  have hcont : Continuous (fun s : ℝ ↦
      (1 / 2 : ℝ) * ehrenfestExactP a b s ^ 2 -
        (1 / 2 : ℝ) * a * ehrenfestExactX a b s ^ 2 - b * ehrenfestExactX a b s) := by
    unfold ehrenfestExactP ehrenfestExactX; fun_prop
  exact (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem gaussianWavepacket_hasDerivAt_t {a σ : ℝ} (ha : 0 < a) (hσ : σ ≠ 0) (b t x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gaussianWavepacket a b σ s x)
      ((Complex.I * (1 / 2 : ℂ) *
        ((-2 * gaussianAlpha a σ t * ((x - ehrenfestExactX a b t : ℝ) : ℂ) +
          Complex.I * (ehrenfestExactP a b t : ℂ)) ^ 2 - 2 * gaussianAlpha a σ t) -
        Complex.I * (((1 / 2 : ℝ) * a * x ^ 2 + b * x : ℝ) : ℂ)) *
        gaussianWavepacket a b σ t x) t := by
  let q := ehrenfestExactX a b; let p := ehrenfestExactP a b
  have hIint :=
    (((continuous_gaussianAlpha ha hσ).integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul
      (-Complex.I)
  have hq := hasDerivAt_ehrenfestExactX ha b t
  have hp := hasDerivAt_ehrenfestExactP ha b t
  have hxq := (hq.const_sub x).ofReal_comp
  have hquad := (hasDerivAt_gaussianAlpha ha hσ t).fun_mul (hxq.fun_pow 2)
  have hIlin := ((hp.fun_mul (hq.const_sub x)).fun_add (hasDerivAt_gaussianPhase a b t)).ofReal_comp
    |>.const_mul Complex.I
  refine (((hIint.fun_sub hquad).fun_add hIlin).cexp.const_mul
    (((2 * gaussianGamma0 σ / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ)).congr_deriv ?_
  rw [gaussianWavepacket_def]
  rw [show ∀ u v w : ℂ, u * (v * w) = w * (u * v) from fun _ _ _ ↦ by ring]
  congr 1
  simp only [Nat.add_one_sub_one, pow_one]
  have hx_decomp : (x : ℂ) = ((x - ehrenfestExactX a b t : ℝ) : ℂ) +
      (ehrenfestExactX a b t : ℂ) := by push_cast; ring
  push_cast; rw [hx_decomp]; ring_nf
  simp only [Complex.I_sq, I_pow_three]; ring

theorem gaussianWavepacket_hasDerivAt_x (a b σ t x : ℝ) :
    HasDerivAt (gaussianWavepacket a b σ t)
      ((-2 * gaussianAlpha a σ t * ((x - ehrenfestExactX a b t : ℝ) : ℂ) +
        Complex.I * (ehrenfestExactP a b t : ℂ)) * gaussianWavepacket a b σ t x) x := by
  let q := ehrenfestExactX a b t; let p := ehrenfestExactP a b t
  have hy : HasDerivAt (fun y : ℝ ↦ ((y - q : ℝ) : ℂ)) (1 : ℂ) x := by
    simpa using ((hasDerivAt_id x).sub_const q).ofReal_comp
  have hlin_r : HasDerivAt (fun y : ℝ ↦ p * (y - q) + gaussianPhase a b t) p x := by
    simpa using (((hasDerivAt_id x).sub_const q).const_mul p).add_const (gaussianPhase a b t)
  have hψ := ((hasDerivAt_const x (-Complex.I * (∫ s in (0 : ℝ)..t, gaussianAlpha a σ s))).fun_sub
    ((hy.fun_pow 2).const_mul (gaussianAlpha a σ t))).fun_add
      (hlin_r.ofReal_comp.const_mul Complex.I)
  refine ((hψ.cexp).const_mul (((2 * gaussianGamma0 σ / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ))
    |>.congr_deriv ?_
  rw [gaussianWavepacket_def]; simp only [mul_one, zero_sub]; ring

theorem gaussianWavepacket_hasDerivAt_deriv_x (a b σ t x : ℝ) :
    HasDerivAt (deriv (gaussianWavepacket a b σ t))
      (((-2 * gaussianAlpha a σ t * ((x - ehrenfestExactX a b t : ℝ) : ℂ) +
          Complex.I * (ehrenfestExactP a b t : ℂ)) ^ 2 - 2 * gaussianAlpha a σ t) *
        gaussianWavepacket a b σ t x) x := by
  have heq : deriv (gaussianWavepacket a b σ t) = fun y ↦
      (-2 * gaussianAlpha a σ t * ((y - ehrenfestExactX a b t : ℝ) : ℂ) +
        Complex.I * (ehrenfestExactP a b t : ℂ)) * gaussianWavepacket a b σ t y :=
    funext fun y ↦ (gaussianWavepacket_hasDerivAt_x a b σ t y).deriv
  rw [heq]
  have hy : HasDerivAt (fun y : ℝ ↦ ((y - ehrenfestExactX a b t : ℝ) : ℂ)) (1 : ℂ) x := by
    simpa using ((hasDerivAt_id x).sub_const (ehrenfestExactX a b t)).ofReal_comp
  have hfac : HasDerivAt
      (fun y : ℝ ↦ -2 * gaussianAlpha a σ t * ((y - ehrenfestExactX a b t : ℝ) : ℂ) +
        Complex.I * (ehrenfestExactP a b t : ℂ)) (-2 * gaussianAlpha a σ t) x := by
    simpa using (hy.const_mul (-2 * gaussianAlpha a σ t)).add_const
      (Complex.I * (ehrenfestExactP a b t : ℂ))
  refine (hfac.fun_mul (gaussianWavepacket_hasDerivAt_x a b σ t x)).congr_deriv ?_
  ring

/-- `gaussianWavepacket a b σ` is an exact solution to the 1D Schrödinger PDE
`i ∂_t Ψ = -(1/2) ∂_x^2 Ψ + ((1/2) a x^2 + b x) Ψ` (`appendix.tex:1367`). -/
theorem gaussianWavepacket_schrodinger_pde {a σ : ℝ} (ha : 0 < a) (hσ : σ ≠ 0) (b t x : ℝ) :
    Complex.I * deriv (fun s : ℝ ↦ gaussianWavepacket a b σ s x) t =
      -(1 / 2 : ℂ) * deriv (deriv (gaussianWavepacket a b σ t)) x +
        (((1 / 2 : ℝ) * a * x ^ 2 + b * x : ℝ) : ℂ) * gaussianWavepacket a b σ t x := by
  rw [(gaussianWavepacket_hasDerivAt_t ha hσ b t x).deriv,
    (gaussianWavepacket_hasDerivAt_deriv_x a b σ t x).deriv]
  ring_nf; simp only [Complex.I_sq, I_pow_three, I_pow_four]; ring

/-! ### 3. Exact `L^2` Normalization, Position Expectation, and Kinetic Energy -/

private lemma re_neg_I_mul_gaussianAlpha_eq {a : ℝ} (ha : 0 < a) (σ s : ℝ) :
    (-Complex.I * gaussianAlpha a σ s).re =
      (Real.sqrt a / 2) * (a - (2 * gaussianGamma0 σ) ^ 2) *
        Real.sin (Real.sqrt a * s) * Real.cos (Real.sqrt a * s) / ‖gaussianZ a σ s‖ ^ 2 := by
  have heq : -Complex.I * gaussianAlpha a σ s =
      (-Complex.I * ((Real.sqrt a / 2 : ℝ) : ℂ) * gaussianW a σ s) / gaussianZ a σ s := by
    rw [gaussianAlpha_def]; ring
  rw [heq, cdiv_re_eq_mul_conj_re_div_normSq, gaussianW_def, gaussianZ_def]
  have hmul : ((-Complex.I * ((Real.sqrt a / 2 : ℝ) : ℂ) *
      (((2 * gaussianGamma0 σ : ℝ) : ℂ) * (Real.cos (Real.sqrt a * s) : ℂ) +
        Complex.I * (Real.sqrt a : ℂ) * (Real.sin (Real.sqrt a * s) : ℂ))) *
      star ((Real.sqrt a : ℂ) * (Real.cos (Real.sqrt a * s) : ℂ) +
        Complex.I * ((2 * gaussianGamma0 σ : ℝ) : ℂ) *
          (Real.sin (Real.sqrt a * s) : ℂ))).re =
      (Real.sqrt a / 2) * (Real.sqrt a * Real.sqrt a - (2 * gaussianGamma0 σ) ^ 2) *
        Real.sin (Real.sqrt a * s) * Real.cos (Real.sqrt a * s) := by
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hmul, Real.mul_self_sqrt ha.le]

private lemma re_neg_I_integral_gaussianAlpha {a σ : ℝ} (ha : 0 < a) (hσ : σ ≠ 0) (t : ℝ) :
    (-Complex.I * ∫ s in (0 : ℝ)..t, gaussianAlpha a σ s).re =
      (1 / 4 : ℝ) * Real.log (a / ‖gaussianZ a σ t‖ ^ 2) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ -Complex.I * gaussianAlpha a σ s)
      MeasureTheory.volume 0 t :=
    (continuous_const.mul (continuous_gaussianAlpha ha hσ)).intervalIntegrable 0 t
  have hcomm : (-Complex.I * ∫ s in (0 : ℝ)..t, gaussianAlpha a σ s).re =
      ∫ s in (0 : ℝ)..t, (-Complex.I * gaussianAlpha a σ s).re := by
    rw [← intervalIntegral.integral_const_mul]
    simpa [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  rw [hcomm]
  have hf_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ -(1 / 4 : ℝ) * Real.log (‖gaussianZ a σ r‖ ^ 2))
        (-Complex.I * gaussianAlpha a σ s).re s := fun s _ ↦ by
    rw [re_neg_I_mul_gaussianAlpha_eq ha σ s]
    have hz_pos : 0 < ‖gaussianZ a σ s‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (gaussianZ_ne_zero ha hσ s))
    have hlin : HasDerivAt (fun r : ℝ ↦ Real.sqrt a * r) (Real.sqrt a) s := by
      simpa using (hasDerivAt_id s).const_mul (Real.sqrt a)
    have hcos := (Real.hasDerivAt_cos (Real.sqrt a * s)).comp s hlin
    have hsin := (Real.hasDerivAt_sin (Real.sqrt a * s)).comp s hlin
    have hz_eq : (fun r : ℝ ↦ ‖gaussianZ a σ r‖ ^ 2) = fun r : ℝ ↦
        a * Real.cos (Real.sqrt a * r) ^ 2 +
          (2 * gaussianGamma0 σ) ^ 2 * Real.sin (Real.sqrt a * r) ^ 2 :=
      funext (normSq_gaussianZ ha σ)
    have hns_deriv : HasDerivAt (fun r : ℝ ↦ ‖gaussianZ a σ r‖ ^ 2)
        (a * (2 * Real.cos (Real.sqrt a * s) ^ (2 - 1) *
            (-Real.sin (Real.sqrt a * s) * Real.sqrt a)) +
          (2 * gaussianGamma0 σ) ^ 2 *
            (2 * Real.sin (Real.sqrt a * s) ^ (2 - 1) *
              (Real.cos (Real.sqrt a * s) * Real.sqrt a))) s := by
      rw [hz_eq]
      exact ((hcos.fun_pow 2).const_mul a).fun_add
        ((hsin.fun_pow 2).const_mul ((2 * gaussianGamma0 σ) ^ 2))
    refine ((hns_deriv.log hz_pos.ne').const_mul (-(1 / 4 : ℝ))).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]; field_simp [hz_pos.ne']; ring
  have hf_int : IntervalIntegrable (fun s : ℝ ↦ (-Complex.I * gaussianAlpha a σ s).re)
      MeasureTheory.volume 0 t :=
    (Complex.continuous_re.comp
      (continuous_const.mul (continuous_gaussianAlpha ha hσ))).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hf_int]
  have hz0 : ‖gaussianZ a σ 0‖ ^ 2 = a := by rw [normSq_gaussianZ ha σ 0]; simp
  have hz_pos : 0 < ‖gaussianZ a σ t‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (gaussianZ_ne_zero ha hσ t))
  rw [hz0, Real.log_div ha.ne' hz_pos.ne']; ring

theorem gaussianWavepacket_normSq {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (b t x : ℝ) :
    let B : ℝ := 2 * a * gaussianGamma0 σ / ‖gaussianZ a σ t‖ ^ 2
    ‖gaussianWavepacket a b σ t x‖ ^ 2 =
      Real.sqrt (B / Real.pi) * Real.exp (-B * (x - ehrenfestExactX a b t) ^ 2) := by
  intro B
  have hγ : 0 < gaussianGamma0 σ := gaussianGamma0_pos hσ.ne'
  have hz_pos : 0 < ‖gaussianZ a σ t‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (gaussianZ_ne_zero ha hσ.ne' t))
  have hcoef_nn : 0 ≤ 2 * gaussianGamma0 σ / Real.pi := by positivity
  have hnorm_c : ‖(((2 * gaussianGamma0 σ / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 2 =
      Real.sqrt (2 * gaussianGamma0 σ / Real.pi) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hcoef_nn _),
      ← Real.rpow_natCast, ← Real.rpow_mul hcoef_nn]
    norm_num [Real.sqrt_eq_rpow]
  have hre_exp : (-Complex.I * (∫ s in (0 : ℝ)..t, gaussianAlpha a σ s) -
      gaussianAlpha a σ t * (((x - ehrenfestExactX a b t : ℝ) : ℂ) ^ 2) +
      Complex.I * (((ehrenfestExactP a b t * (x - ehrenfestExactX a b t) +
        gaussianPhase a b t : ℝ) : ℂ))).re =
      (1 / 4 : ℝ) * Real.log (a / ‖gaussianZ a σ t‖ ^ 2) -
        (gaussianAlpha a σ t).re * (x - ehrenfestExactX a b t) ^ 2 := by
    have hre_sub : (Complex.I * (((ehrenfestExactP a b t * (x - ehrenfestExactX a b t) +
        gaussianPhase a b t : ℝ) : ℂ))).re = 0 := by simp
    have hre_sq : (gaussianAlpha a σ t * (((x - ehrenfestExactX a b t : ℝ) : ℂ) ^ 2)).re =
        (gaussianAlpha a σ t).re * (x - ehrenfestExactX a b t) ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    simp only [Complex.add_re, Complex.sub_re, hre_sub, add_zero, hre_sq,
      re_neg_I_integral_gaussianAlpha ha hσ.ne' t]
  rw [gaussianWavepacket_def, norm_mul, mul_pow, hnorm_c, Complex.norm_exp, hre_exp,
    ← Real.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
    show (2 : ℝ) * ((1 / 4 : ℝ) * Real.log (a / ‖gaussianZ a σ t‖ ^ 2) -
      (gaussianAlpha a σ t).re * (x - ehrenfestExactX a b t) ^ 2) =
      (1 / 2 : ℝ) * Real.log (a / ‖gaussianZ a σ t‖ ^ 2) +
        (-2 * (gaussianAlpha a σ t).re * (x - ehrenfestExactX a b t) ^ 2) by ring,
    Real.exp_add]
  have hexp_sqrt : Real.exp ((1 / 2 : ℝ) * Real.log (a / ‖gaussianZ a σ t‖ ^ 2)) =
      Real.sqrt (a / ‖gaussianZ a σ t‖ ^ 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos ha hz_pos), mul_comm]
  have hB_eq : -2 * (gaussianAlpha a σ t).re = -B := by
    rw [gaussianAlpha_re ha]; dsimp [B]; ring
  rw [hexp_sqrt, hB_eq, ← mul_assoc, ← Real.sqrt_mul hcoef_nn]
  congr 2; dsimp [B]; ring

private lemma sqrt_div_pi_mul_sqrt_pi_div {B : ℝ} (hB : 0 < B) :
    Real.sqrt (B / Real.pi) * Real.sqrt (Real.pi / B) = 1 := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ B / Real.pi),
    show (B / Real.pi) * (Real.pi / B) = 1 by field_simp [hB.ne', Real.pi_ne_zero],
    Real.sqrt_one]

/-- Unit `L^2` normalization: `∫ x, ‖gaussianWavepacket a b σ t x‖ ^ 2 = 1` for all `t : ℝ`. -/
theorem gaussianWavepacket_l2_norm {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (b t : ℝ) :
    ∫ x : ℝ, ‖gaussianWavepacket a b σ t x‖ ^ 2 = 1 := by
  let B : ℝ := 2 * a * gaussianGamma0 σ / ‖gaussianZ a σ t‖ ^ 2
  have hγ : 0 < gaussianGamma0 σ := gaussianGamma0_pos hσ.ne'
  have hz_pos : 0 < ‖gaussianZ a σ t‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (gaussianZ_ne_zero ha hσ.ne' t))
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hfn : (fun x : ℝ ↦ ‖gaussianWavepacket a b σ t x‖ ^ 2) =
      fun x : ℝ ↦ Real.sqrt (B / Real.pi) * Real.exp (-B * (x - ehrenfestExactX a b t) ^ 2) :=
    funext (gaussianWavepacket_normSq ha hσ b t)
  rw [hfn, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-B * y ^ 2)),
    integral_gaussian, sqrt_div_pi_mul_sqrt_pi_div hB_pos]

private lemma integral_mul_exp_neg_mul_sq {B : ℝ} (hB : 0 < B) :
    ∫ y : ℝ, y * Real.exp (-B * y ^ 2) = 0 := by
  let f : ℝ → ℝ := fun y ↦ -(1 / (2 * B)) * Real.exp (-B * y ^ 2)
  have hderiv : ∀ y : ℝ, HasDerivAt f (y * Real.exp (-B * y ^ 2)) y := fun y ↦ by
    refine (((hasDerivAt_pow 2 y).const_mul (-B)).exp.const_mul (-(1 / (2 * B)))).congr_deriv ?_
    field_simp [hB.ne']; ring
  have hsq_top : Filter.Tendsto (fun y : ℝ ↦ y ^ 2) Filter.atTop Filter.atTop := by
    simpa [sq] using Filter.tendsto_id.atTop_mul_atTop₀ Filter.tendsto_id
  have hsq_bot : Filter.Tendsto (fun y : ℝ ↦ y ^ 2) Filter.atBot Filter.atTop := by
    convert hsq_top.comp Filter.tendsto_neg_atBot_atTop using 1; ext y; simp
  have hlim : ∀ {L : Filter ℝ}, Filter.Tendsto (fun y : ℝ ↦ y ^ 2) L Filter.atTop →
      Filter.Tendsto f L (nhds 0) := fun hsq ↦ by
    simpa [f] using (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hB) hsq)).const_mul
      (-(1 / (2 * B)))
  simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    (integrable_mul_exp_neg_mul_sq hB) (hlim hsq_bot) (hlim hsq_top)

private lemma integrable_sq_mul_exp_neg_mul_sq {B : ℝ} (hB : 0 < B) :
    MeasureTheory.Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-B * y ^ 2)) := by
  simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hB (by norm_num : (-1 : ℝ) < 2)

private lemma integral_sq_mul_exp_neg_mul_sq {B : ℝ} (hB : 0 < B) :
    ∫ y : ℝ, y ^ 2 * Real.exp (-B * y ^ 2) = (1 / (2 * B)) * Real.sqrt (Real.pi / B) := by
  let f : ℝ → ℝ := fun y ↦ -(1 / (2 * B)) * y * Real.exp (-B * y ^ 2)
  let g : ℝ → ℝ := fun y ↦ y ^ 2 * Real.exp (-B * y ^ 2) - (1 / (2 * B)) * Real.exp (-B * y ^ 2)
  have hderiv : ∀ y : ℝ, HasDerivAt f (g y) y := fun y ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -(1 / (2 * B)) * r) (-(1 / (2 * B))) y := by
      simpa using (hasDerivAt_id y).const_mul (-(1 / (2 * B)))
    refine (hlin.fun_mul ((hasDerivAt_pow 2 y).const_mul (-B)).exp).congr_deriv ?_
    dsimp only [g]; field_simp [hB.ne']; ring
  have hzero_top : Filter.Tendsto (fun y : ℝ ↦ y * Real.exp (-B * y ^ 2))
      Filter.atTop (nhds 0) := by
    have h1 : (fun y : ℝ ↦ y * Real.exp (-B * y ^ 2)) =o[Filter.atTop]
        fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * y) := by
      simpa using rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hB (1 : ℝ)
    exact h1.tendsto_zero_of_tendsto (Real.tendsto_exp_atBot.comp <|
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id)
  have hzero_bot : Filter.Tendsto (fun y : ℝ ↦ y * Real.exp (-B * y ^ 2))
      Filter.atBot (nhds 0) := by
    rw [show (fun y : ℝ ↦ y * Real.exp (-B * y ^ 2)) =
      fun y : ℝ ↦ -((-y) * Real.exp (-B * (-y) ^ 2)) from funext fun y ↦ by ring_nf]
    simpa using (hzero_top.comp Filter.tendsto_neg_atBot_atTop).neg
  have hint0 := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    ((integrable_sq_mul_exp_neg_mul_sq hB).sub ((integrable_exp_neg_mul_sq hB).const_mul _))
    (by simpa [f, mul_assoc] using hzero_bot.const_mul (-(1 / (2 * B))))
    (by simpa [f, mul_assoc] using hzero_top.const_mul (-(1 / (2 * B))))
  simp only [sub_self] at hint0
  have hsub := MeasureTheory.integral_sub (integrable_sq_mul_exp_neg_mul_sq hB)
    ((integrable_exp_neg_mul_sq hB).const_mul (1 / (2 * B)))
  rw [show ∫ y : ℝ, g y = _ from hsub, MeasureTheory.integral_const_mul, integral_gaussian] at hint0
  linarith

private lemma integral_shifted_gauss_poly {B : ℝ} (hB : 0 < B) (c2 c1 c0 q : ℝ) :
    ∫ x : ℝ, (c2 * (x - q) ^ 2 + c1 * (x - q) + c0) * Real.exp (-B * (x - q) ^ 2) =
      (c2 / (2 * B) + c0) * Real.sqrt (Real.pi / B) := by
  have htr := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
    (fun y : ℝ ↦ (c2 * y ^ 2 + c1 * y + c0) * Real.exp (-B * y ^ 2)) (-q)
  have hshift : (fun x : ℝ ↦ (c2 * (x - q) ^ 2 + c1 * (x - q) + c0) *
      Real.exp (-B * (x - q) ^ 2)) =
      fun y : ℝ ↦ (c2 * (y + -q) ^ 2 + c1 * (y + -q) + c0) * Real.exp (-B * (y + -q) ^ 2) :=
    funext fun x ↦ by simp [sub_eq_add_neg]
  have hsplit : (fun y : ℝ ↦ (c2 * y ^ 2 + c1 * y + c0) * Real.exp (-B * y ^ 2)) =
      fun y : ℝ ↦ (c2 * (y ^ 2 * Real.exp (-B * y ^ 2)) + c1 * (y * Real.exp (-B * y ^ 2))) +
        c0 * Real.exp (-B * y ^ 2) := funext fun y ↦ by ring
  have hi1 := MeasureTheory.integral_add ((integrable_sq_mul_exp_neg_mul_sq hB).const_mul c2)
    ((integrable_mul_exp_neg_mul_sq hB).const_mul c1)
  have hi2 := MeasureTheory.integral_add
    (((integrable_sq_mul_exp_neg_mul_sq hB).const_mul c2).add
      ((integrable_mul_exp_neg_mul_sq hB).const_mul c1))
    ((integrable_exp_neg_mul_sq hB).const_mul c0)
  simp only [Pi.add_apply] at hi1 hi2
  rw [hshift, htr, hsplit, hi2, hi1,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_sq_mul_exp_neg_mul_sq hB,
    integral_mul_exp_neg_mul_sq hB, integral_gaussian, mul_zero, add_zero]
  ring

/-- Exact position expectation value (`eqn:expect_X`, `appendix.tex:1375`). -/
theorem gaussianWavepacket_expect_x {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (b t : ℝ) :
    ∫ x : ℝ, x * ‖gaussianWavepacket a b σ t x‖ ^ 2 =
      (b / a) * (Real.cos (Real.sqrt a * t) - 1) := by
  let q := ehrenfestExactX a b t
  let B : ℝ := 2 * a * gaussianGamma0 σ / ‖gaussianZ a σ t‖ ^ 2
  have hγ : 0 < gaussianGamma0 σ := gaussianGamma0_pos hσ.ne'
  have hz_pos : 0 < ‖gaussianZ a σ t‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (gaussianZ_ne_zero ha hσ.ne' t))
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hfn : (fun x : ℝ ↦ x * ‖gaussianWavepacket a b σ t x‖ ^ 2) =
      fun x : ℝ ↦ Real.sqrt (B / Real.pi) *
        ((0 * (x - q) ^ 2 + 1 * (x - q) + q) * Real.exp (-B * (x - q) ^ 2)) := by
    ext x; rw [gaussianWavepacket_normSq ha hσ b t x]; ring
  rw [hfn, MeasureTheory.integral_const_mul, integral_shifted_gauss_poly hB_pos 0 1 q, zero_div,
    zero_add]
  calc Real.sqrt (B / Real.pi) * (q * Real.sqrt (Real.pi / B))
      = (Real.sqrt (B / Real.pi) * Real.sqrt (Real.pi / B)) * q := by ring
    _ = (b / a) * (Real.cos (Real.sqrt a * t) - 1) := by
        rw [sqrt_div_pi_mul_sqrt_pi_div hB_pos, one_mul]; dsimp [q]; rw [ehrenfestExactX_def]

/-- Exact kinetic energy `(1/2) ⟨p^2⟩_t = (1/2) ∫ x, ‖(-i) ∂_x Ψ(t, x)‖^2`. -/
theorem gaussianWavepacket_kinetic_energy {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (b t : ℝ) :
    (1 / 2 : ℝ) * ∫ x : ℝ, ‖(-Complex.I) * deriv (gaussianWavepacket a b σ t) x‖ ^ 2 =
      (1 / 2 : ℝ) * ehrenfestExactP a b t ^ 2 +
        ((2 * gaussianGamma0 σ) ^ 2 * Real.cos (Real.sqrt a * t) ^ 2 +
          a * Real.sin (Real.sqrt a * t) ^ 2) / (8 * gaussianGamma0 σ) := by
  let q := ehrenfestExactX a b t; let p := ehrenfestExactP a b t
  let α := gaussianAlpha a σ t
  let B : ℝ := 2 * a * gaussianGamma0 σ / ‖gaussianZ a σ t‖ ^ 2
  have hγ : 0 < gaussianGamma0 σ := gaussianGamma0_pos hσ.ne'
  have hz0 : ‖gaussianZ a σ t‖ ≠ 0 := norm_ne_zero_iff.mpr (gaussianZ_ne_zero ha hσ.ne' t)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hnorm_deriv : ∀ x : ℝ,
      ‖(-Complex.I) * deriv (gaussianWavepacket a b σ t) x‖ ^ 2 =
        Real.sqrt (B / Real.pi) *
          ((4 * ‖α‖ ^ 2 * (x - q) ^ 2 + (-4 * α.im * p) * (x - q) + p ^ 2) *
            Real.exp (-B * (x - q) ^ 2)) := fun x ↦ by
    have hns := gaussianWavepacket_normSq ha hσ b t x
    dsimp only at hns
    rw [(gaussianWavepacket_hasDerivAt_x a b σ t x).deriv, norm_mul, norm_mul,
      norm_neg, Complex.norm_I, one_mul, mul_pow, hns]
    have hre : (-2 * α * ((x - q : ℝ) : ℂ) + Complex.I * (p : ℂ)).re = -2 * α.re * (x - q) := by
      simp
    have him : (-2 * α * ((x - q : ℝ) : ℂ) + Complex.I * (p : ℂ)).im =
        p - 2 * α.im * (x - q) := by simp; ring
    have hα_sq : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, hα_sq]
    ring
  have hα_normSq : ‖α‖ ^ 2 = (a / 4) *
      ((2 * gaussianGamma0 σ) ^ 2 * Real.cos (Real.sqrt a * t) ^ 2 +
        a * Real.sin (Real.sqrt a * t) ^ 2) / ‖gaussianZ a σ t‖ ^ 2 := by
    dsimp [α]
    rw [gaussianAlpha_def, norm_div, norm_mul, div_pow, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt a / 2), div_pow, Real.sq_sqrt ha.le,
      normSq_gaussianW ha σ t]
    ring
  rw [show (fun x : ℝ ↦ ‖(-Complex.I) * deriv (gaussianWavepacket a b σ t) x‖ ^ 2) = _ from
      funext hnorm_deriv,
    MeasureTheory.integral_const_mul, integral_shifted_gauss_poly hB_pos (4 * ‖α‖ ^ 2) _ (p ^ 2),
    mul_comm (Real.sqrt (B / Real.pi)), mul_assoc, mul_comm (Real.sqrt (Real.pi / B)),
    sqrt_div_pi_mul_sqrt_pi_div hB_pos, mul_one, hα_normSq]
  dsimp [B, p]; field_simp [ha.ne', hγ.ne', hz0]; ring

/-- Exact verification of `appendix.tex:1498` for the IonQ Fock-space vacuum initial state
`Ψ₀(x) = π^{-1/4} e^{-x^2/2}` (`σ = 1 / √2`) at `a = 2, b = -1/2`:
`(1/2) ⟨p^2⟩_t = -(5/16) cos(√2 * t)^2 + 9/16`. -/
theorem gaussianWavepacket_ionq_vacuum_kinetic_energy (t : ℝ) :
    (1 / 2 : ℝ) *
      ∫ x : ℝ, ‖(-Complex.I) * deriv (gaussianWavepacket 2 (-1 / 2) (1 / Real.sqrt 2) t) x‖ ^ 2 =
      -(5 / 16 : ℝ) * Real.cos (Real.sqrt 2 * t) ^ 2 + 9 / 16 := by
  have hgen := gaussianWavepacket_kinetic_energy (by norm_num : (0 : ℝ) < 2)
    (by positivity : 0 < 1 / Real.sqrt 2) (-1 / 2) t
  have hγ : gaussianGamma0 (1 / Real.sqrt 2) = 1 / 2 := by
    rw [gaussianGamma0_def, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hgen, hγ, ehrenfestExactP_def]
  have hsin : Real.sin (Real.sqrt 2 * t) ^ 2 = 1 - Real.cos (Real.sqrt 2 * t) ^ 2 :=
    Real.sin_sq _
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (1 / 2 : ℝ) * (-(-1 / 2 / Real.sqrt 2) * Real.sin (Real.sqrt 2 * t)) ^ 2 +
        ((2 * (1 / 2 : ℝ)) ^ 2 * Real.cos (Real.sqrt 2 * t) ^ 2 +
          2 * Real.sin (Real.sqrt 2 * t) ^ 2) / (8 * (1 / 2 : ℝ))
      = (1 / 16 : ℝ) * (2 / Real.sqrt 2 ^ 2) * Real.sin (Real.sqrt 2 * t) ^ 2 +
          (Real.cos (Real.sqrt 2 * t) ^ 2 + 2 * Real.sin (Real.sqrt 2 * t) ^ 2) / 4 := by ring
    _ = (1 / 16 : ℝ) * (2 / 2) * (1 - Real.cos (Real.sqrt 2 * t) ^ 2) +
          (Real.cos (Real.sqrt 2 * t) ^ 2 + 2 * (1 - Real.cos (Real.sqrt 2 * t) ^ 2)) / 4 := by
        rw [hsq, hsin]
    _ = -(5 / 16 : ℝ) * Real.cos (Real.sqrt 2 * t) ^ 2 + 9 / 16 := by ring

/-- Exact IonQ position expectation for the vacuum Gaussian wavepacket (`appendix.tex:1493`). -/
theorem gaussianWavepacket_ionq_vacuum_expect_x (t : ℝ) :
    ∫ x : ℝ, x * ‖gaussianWavepacket 2 (-1 / 2) (1 / Real.sqrt 2) t x‖ ^ 2 =
      (1 / 4 : ℝ) * (1 - Real.cos (Real.sqrt 2 * t)) := by
  have h := gaussianWavepacket_expect_x (by norm_num : (0 : ℝ) < 2)
    (by positivity : 0 < 1 / Real.sqrt 2) (-1 / 2) t
  linarith

end

end Papers.arxiv_2401_08550
