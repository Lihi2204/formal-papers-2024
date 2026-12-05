module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yamen Hamdouni, "Exact lower bound of the
   uncertainty principle product for the harmonic oscillator with position-momentum coupling",
   arXiv:2402.07842 (v1), https://arxiv.org/abs/2402.07842v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Papers.arxiv_2402_07842.Defs
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Operator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Coupled-Oscillator Wavefunctions, ODE Reduction, and Fock States

Formalizes Section 1 of Yamen Hamdouni (`arXiv:2402.07842v1`, `main.tex` L22–82): the
characteristic quadratic equation, the quadratic phase chirp separating the coupling term $\mu$,
the repaired envelope ODEs (Eqs. (5), (9), (11)), the $L^2$-orthonormal Fock eigenstates
$\psi_n \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ (Eqs. (12)–(13), (16)), and their ladder and
Hamiltonian spectral relations (Eq. (14)).

## Main declarations

- `Papers.arxiv_2402_07842.charParam`, `scaleFactor`, `energyLevel`: Gaussian exponent
  $\rho = \frac{m}{2\hbar}(i\mu + \Omega)$, length scale $\sqrt{m\Omega/\hbar}$, and quantized
  energies $E_n = \hbar\Omega(n + \tfrac{1}{2})$ with $\Omega = \sqrt{\omega^2 - \mu^2}$.
- `Papers.arxiv_2402_07842.phaseChirpCLM`: unitary quadratic phase multiplication operator on
  $\mathcal{S}(\mathbb{R}, \mathbb{C})$ eliminating the position-momentum coupling $\mu$.
- `Papers.arxiv_2402_07842.repairedEnvelopeODE_general`, `repairedEnvelopeODE`,
  `physicistsHermite_scaled_ode`: repaired envelope ODE identities (Eqs. (5), (9), (11)).
- `Papers.arxiv_2402_07842.fockState`: $L^2$-orthonormal Fock states $\psi_n \in
  \mathcal{S}(\mathbb{R}, \mathbb{C})$ satisfying $\hat{a}\psi_n = \sqrt{n}\psi_{n-1}$,
  $\hat{a}^\dagger \psi_n = \sqrt{n+1}\psi_{n+1}$, and $\hat{H}\psi_n = E_n\psi_n$.

## Source correspondence

- `main.tex` (`arXiv:2402.07842v1`, Section 1–3, L22–127):
  - Eq. (4)–(5): `repairedEnvelopeODE_general`
  - Eq. (6)–(8): `charParam_quadratic`, `charParam_quadratic_iff`,
    `charParam_eq_of_quadratic_of_re_pos`
  - Eq. (9)–(11): `repairedEnvelopeODE`, `repairedEnvelopeODE_energyLevel`
  - Eq. (12)–(13), (15): `physicistsHermite_scaled_ode`, `fockState_apply`, `fockState_zero_apply`,
    `inner_fockState`
  - Eq. (14) & L127: `energyLevel`, `hamiltonianOp_fockState`, `numberOp_fockState`

## Formalization Notes

- Eq. (5) (`main.tex` L43–44) drops a factor of $2$ in the $x \xi'(x)$ coefficient and omits $\mu$
  in $i\hbar m(4\rho x^2 - 1)$; Eq. (9) (L60) and Eq. (11) (L68) omit a factor of $2$ in
  $\frac{2m\Omega}{\hbar}$; Eq. (12)–(13) (L72, L76) invert $\sqrt{m/\hbar}$ to $\sqrt{\hbar/m}$
  in the Hermite argument; and L56, L58 state $\mu < \omega$ instead of $|\mu| < \omega$.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Polynomial

/-- The $n$-th physicists' Hermite polynomial $H_n(X) \in \mathbb{Z}[X]$, defined recursively by
$H_0(X) = 1$ and $H_{n+1}(X) = 2 X H_n(X) - H_n'(X)$. -/
def physicistsHermite : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => 2 * X * physicistsHermite n - derivative (physicistsHermite n)

private lemma physicistsHermite_succ (n : ℕ) :
    physicistsHermite (n + 1) = 2 * X * physicistsHermite n - derivative (physicistsHermite n) :=
  rfl

private lemma derivative_physicistsHermite_succ (n : ℕ) :
    derivative (physicistsHermite (n + 1)) = (2 * (n + 1) : ℕ) • physicistsHermite n := by
  induction n with
  | zero =>
    simp [physicistsHermite]
  | succ n ih =>
    rw [physicistsHermite_succ (n + 1), derivative_sub, derivative_mul, derivative_mul, ih,
      derivative_smul, physicistsHermite_succ n]
    simp only [derivative_ofNat, zero_mul, derivative_X, mul_one, zero_add, nsmul_eq_mul]
    push_cast
    ring

private lemma physicistsHermite_ode (n : ℕ) :
    derivative^[2] (physicistsHermite n) - 2 * X * derivative (physicistsHermite n) +
      (2 * n : ℕ) • physicistsHermite n = 0 := by
  cases n with
  | zero => simp [physicistsHermite]
  | succ n =>
    rw [Function.iterate_succ_apply', Function.iterate_one,
      derivative_physicistsHermite_succ, derivative_smul, physicistsHermite_succ n]
    simp only [nsmul_eq_mul]
    push_cast
    ring

private lemma aeval_physicistsHermite_zero {R : Type*} [CommRing R] (x : R) :
    aeval x (physicistsHermite 0) = 1 := by
  simp [physicistsHermite]

/-- Explicit evaluation of the second physicists' Hermite polynomial $H_2(x) = 4x^2 - 2$. -/
lemma aeval_physicistsHermite_two {R : Type*} [CommRing R] (x : R) :
    aeval x (physicistsHermite 2) = 4 * x ^ 2 - 2 := by
  have h1 : physicistsHermite 1 = 2 * X := by
    simp [physicistsHermite]
  have h2 : physicistsHermite 2 = 2 * X * (2 * X) - derivative (2 * X) := by
    rw [physicistsHermite_succ 1, h1]
  rw [h2, derivative_mul, derivative_ofNat, zero_mul, derivative_X, mul_one, zero_add]
  simp only [map_sub, map_mul, map_ofNat, aeval_X]
  ring

private lemma aeval_physicistsHermite_ode {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    aeval x (derivative^[2] (physicistsHermite n)) -
      2 * x * aeval x (derivative (physicistsHermite n)) +
      2 * (n : R) * aeval x (physicistsHermite n) = 0 := by
  have h := congrArg (aeval x) (physicistsHermite_ode n)
  simpa [map_add, map_sub, map_mul, map_ofNat, map_nsmul, nsmul_eq_mul, mul_assoc] using h

private lemma aeval_physicistsHermite_eq_hermite_real (n : ℕ) (x : ℝ) :
    aeval x (physicistsHermite n) =
      (Real.sqrt 2) ^ n * aeval (Real.sqrt 2 * x) (hermite n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [physicistsHermite]
  | one =>
    have h1 : physicistsHermite 1 = 2 * X := by simp [physicistsHermite]
    rw [h1, hermite_one]
    simp only [map_mul, map_ofNat, aeval_X, pow_one]
    calc
      2 * x = (Real.sqrt 2 * Real.sqrt 2) * x := by rw [Real.mul_self_sqrt zero_le_two]
      _ = Real.sqrt 2 * (Real.sqrt 2 * x) := by ring
  | more n ih0 ih1 =>
    have hp : physicistsHermite (n + 2) =
        2 * X * physicistsHermite (n + 1) - (2 * (n + 1) : ℕ) • physicistsHermite n := by
      rw [physicistsHermite_succ (n + 1), derivative_physicistsHermite_succ]
    rw [hp, hermite_add_two n]
    simp only [map_sub, map_mul, map_add, map_ofNat, map_natCast, map_one, aeval_X, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [ih0, ih1]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hp1 : Real.sqrt 2 ^ (n + 1) = Real.sqrt 2 * Real.sqrt 2 ^ n := by ring
    have hp2 : Real.sqrt 2 ^ (n + 2) = 2 * Real.sqrt 2 ^ n := by
      calc
        Real.sqrt 2 ^ (n + 2) = Real.sqrt 2 ^ 2 * Real.sqrt 2 ^ n := by ring
        _ = 2 * Real.sqrt 2 ^ n := by rw [hsq]
    rw [hp2, hp1]
    ring

end Polynomial

namespace Papers.arxiv_2402_07842

/-! ### 1. Characteristic Parameter, Quadratic Equation, Scaling, and Energy Levels -/

/-- Characteristic Gaussian exponent $\rho = \frac{m}{2\hbar}(i\mu + \Omega)$, where
$\Omega = \sqrt{\omega^2 - \mu^2}$. -/
def charParam (m ω μ ħ : ℝ) : ℂ :=
  ((m / (2 * ħ) : ℝ) : ℂ) * (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ))

theorem charParam_def (m ω μ ħ : ℝ) :
    charParam m ω μ ħ =
      ((m / (2 * ħ) : ℝ) : ℂ) * (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ)) :=
  charParam.eq_1 m ω μ ħ

@[simp]
theorem charParam_re (m ω μ ħ : ℝ) :
    (charParam m ω μ ħ).re = m * effFreq ω μ / (2 * ħ) := by
  rw [charParam_def]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im]
  ring

@[simp]
theorem charParam_im (m ω μ ħ : ℝ) :
    (charParam m ω μ ħ).im = m * μ / (2 * ħ) := by
  rw [charParam_def]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Positivity of $\mathrm{Re}(\rho) = \frac{m\Omega}{2\hbar}$ under $m, \hbar > 0$ and
$|\mu| < \omega$. -/
theorem charParam_re_pos {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    0 < (charParam m ω μ ħ).re := by
  rw [charParam_re]; have hΩ : 0 < effFreq ω μ := effFreq_pos hμ; positivity

private lemma effFreq_sq_of_abs_le {ω μ : ℝ} (hμ : |μ| ≤ ω) :
    effFreq ω μ ^ 2 = ω ^ 2 - μ ^ 2 := by
  have hωμ : 0 ≤ ω ^ 2 - μ ^ 2 := by nlinarith [abs_le.mp hμ]
  rw [effFreq_def, Real.sq_sqrt hωμ]

/-- Characteristic quadratic equation:
$4\hbar^2 \rho^2 - 4 i \hbar \mu m \rho - m^2 \omega^2 = 0$. -/
theorem charParam_quadratic {m ω μ ħ : ℝ} (hħ : ħ ≠ 0) (hμ : |μ| ≤ ω) :
    4 * (ħ : ℂ) ^ 2 * charParam m ω μ ħ ^ 2 -
        4 * Complex.I * (ħ : ℂ) * (μ : ℂ) * (m : ℂ) * charParam m ω μ ħ -
        (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 = 0 := by
  have hΩ2 : (effFreq ω μ : ℂ) ^ 2 = (ω : ℂ) ^ 2 - (μ : ℂ) ^ 2 := by
    exact_mod_cast effFreq_sq_of_abs_le hμ
  rw [charParam_def]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hħ]
  ring_nf; rw [Complex.I_sq, hΩ2]; ring

/-- Complete characterization of the roots of the characteristic quadratic:
$\rho = \frac{m}{2\hbar}(i\mu \pm \sqrt{\omega^2 - \mu^2})$. -/
theorem charParam_quadratic_iff {m ω μ ħ : ℝ} (hħ : ħ ≠ 0) (hμ : |μ| ≤ ω) (ρ : ℂ) :
    4 * (ħ : ℂ) ^ 2 * ρ ^ 2 - 4 * Complex.I * (ħ : ℂ) * (μ : ℂ) * (m : ℂ) * ρ -
        (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 = 0 ↔
      ρ = ((m / (2 * ħ) : ℝ) : ℂ) * (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ)) ∨
        ρ = ((m / (2 * ħ) : ℝ) : ℂ) * (Complex.I * (μ : ℂ) - (effFreq ω μ : ℂ)) := by
  have hΩ2 : (effFreq ω μ : ℂ) ^ 2 = (ω : ℂ) ^ 2 - (μ : ℂ) ^ 2 := by
    exact_mod_cast effFreq_sq_of_abs_le hμ
  have hħ_c : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hfac : 4 * (ħ : ℂ) ^ 2 * ρ ^ 2 - 4 * Complex.I * (ħ : ℂ) * (μ : ℂ) * (m : ℂ) * ρ -
      (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 =
      (2 * (ħ : ℂ) * ρ - Complex.I * (m : ℂ) * (μ : ℂ) - (m : ℂ) * (effFreq ω μ : ℂ)) *
        (2 * (ħ : ℂ) * ρ - Complex.I * (m : ℂ) * (μ : ℂ) + (m : ℂ) * (effFreq ω μ : ℂ)) := by
    calc
      _ = (2 * (ħ : ℂ) * ρ - Complex.I * (m : ℂ) * (μ : ℂ)) ^ 2 -
            (m : ℂ) ^ 2 * ((ω : ℂ) ^ 2 - (μ : ℂ) ^ 2) := by
          ring_nf; rw [Complex.I_sq]; ring
      _ = (2 * (ħ : ℂ) * ρ - Complex.I * (m : ℂ) * (μ : ℂ)) ^ 2 -
            ((m : ℂ) * (effFreq ω μ : ℂ)) ^ 2 := by rw [← hΩ2]; ring
      _ = _ := by ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (h | h)
    · left; push_cast; field_simp [hħ_c]; linear_combination h
    · right; push_cast; field_simp [hħ_c]; linear_combination h
  · rintro (rfl | rfl)
    · left; push_cast; field_simp [hħ_c]; ring
    · right; push_cast; field_simp [hħ_c]; ring

/-- Normalizability $\mathrm{Re}(\rho) > 0$ uniquely selects `charParam` among the roots of the
characteristic quadratic. -/
theorem charParam_eq_of_quadratic_of_re_pos {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) {ρ : ℂ}
    (hq : 4 * (ħ : ℂ) ^ 2 * ρ ^ 2 - 4 * Complex.I * (ħ : ℂ) * (μ : ℂ) * (m : ℂ) * ρ -
      (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 = 0)
    (hre : 0 < ρ.re) :
    ρ = charParam m ω μ ħ := by
  rw [charParam_quadratic_iff hħ.ne' hμ.le] at hq
  rcases hq with rfl | rfl
  · exact (charParam_def m ω μ ħ).symm
  · exfalso
    have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
    have hneg : (((m / (2 * ħ) : ℝ) : ℂ) * (Complex.I * (μ : ℂ) - (effFreq ω μ : ℂ))).re =
        -(m * effFreq ω μ / (2 * ħ)) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.I_re, Complex.I_im]; ring
    rw [hneg] at hre
    linarith [show (0 : ℝ) < m * effFreq ω μ / (2 * ħ) by positivity]

/-- Necessity of $|\mu| < \omega$ for $\mathrm{Re}(\rho) > 0$: when $\omega^2 \le \mu^2$, every
root of the characteristic quadratic has zero real part. -/
theorem re_eq_zero_of_quadratic_of_omega_sq_le {m ω μ ħ : ℝ}
    (hħ : ħ ≠ 0) (hωμ : ω ^ 2 ≤ μ ^ 2) {ρ : ℂ}
    (hq : 4 * (ħ : ℂ) ^ 2 * ρ ^ 2 - 4 * Complex.I * (ħ : ℂ) * (μ : ℂ) * (m : ℂ) * ρ -
      (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 = 0) :
    ρ.re = 0 := by
  let d : ℝ := Real.sqrt (μ ^ 2 - ω ^ 2)
  have hd : (d : ℂ) ^ 2 = (μ : ℂ) ^ 2 - (ω : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hωμ)
  have hfac : 4 * (ħ : ℂ) ^ 2 * ρ ^ 2 - 4 * Complex.I * (ħ : ℂ) * (μ : ℂ) * (m : ℂ) * ρ -
      (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 =
      (2 * (ħ : ℂ) * ρ - Complex.I * (m : ℂ) * ((μ : ℂ) + (d : ℂ))) *
        (2 * (ħ : ℂ) * ρ - Complex.I * (m : ℂ) * ((μ : ℂ) - (d : ℂ))) := by
    calc
      _ = (2 * (ħ : ℂ) * ρ - Complex.I * (m : ℂ) * (μ : ℂ)) ^ 2 +
            (m : ℂ) ^ 2 * ((μ : ℂ) ^ 2 - (ω : ℂ) ^ 2) := by
          ring_nf; rw [Complex.I_sq]; ring
      _ = (2 * (ħ : ℂ) * ρ - Complex.I * (m : ℂ) * (μ : ℂ)) ^ 2 -
            (Complex.I * (m : ℂ) * (d : ℂ)) ^ 2 := by
          rw [← hd]; ring_nf; rw [Complex.I_sq]; ring
      _ = _ := by ring
  rw [hfac, mul_eq_zero] at hq
  rcases hq with h | h <;>
    · have hre := congrArg Complex.re h
      simp at hre
      exact hre.resolve_left hħ

/-- Coordinate scaling factor $\sqrt{m\Omega/\hbar} = \sqrt{m/\hbar}(\omega^2 - \mu^2)^{1/4}$.
-/
def scaleFactor (m ω μ ħ : ℝ) : ℝ := Real.sqrt (m * effFreq ω μ / ħ)

theorem scaleFactor_def (m ω μ ħ : ℝ) :
    scaleFactor m ω μ ħ = Real.sqrt (m * effFreq ω μ / ħ) := scaleFactor.eq_1 m ω μ ħ

/-- Positivity of `scaleFactor` under $m, \hbar > 0$ and $|\mu| < \omega$. -/
theorem scaleFactor_pos {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    0 < scaleFactor m ω μ ħ := by
  rw [scaleFactor_def]; have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  exact Real.sqrt_pos.mpr (by positivity)

/-- Non-vanishing of `scaleFactor` under $m, \hbar > 0$ and $|\mu| < \omega$. -/
theorem scaleFactor_ne_zero {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    scaleFactor m ω μ ħ ≠ 0 := (scaleFactor_pos hm hħ hμ).ne'

/-- Squared identity `(scaleFactor m ω μ ħ)^2 = m * effFreq ω μ / ħ` for $0 \le m, \hbar$. -/
theorem scaleFactor_sq {m ω μ ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 ≤ ħ) :
    scaleFactor m ω μ ħ ^ 2 = m * effFreq ω μ / ħ := by
  rw [scaleFactor_def]
  have hΩ : 0 ≤ effFreq ω μ := by rw [effFreq_def]; exact Real.sqrt_nonneg _
  exact Real.sq_sqrt (by positivity)

/-- Factored radical form `scaleFactor m ω μ ħ = √(m / ħ) * (ω^2 - μ^2)^(1/4)`. -/
theorem scaleFactor_eq {m ω μ ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 ≤ ħ) (hμ : |μ| ≤ ω) :
    scaleFactor m ω μ ħ = Real.sqrt (m / ħ) * (ω ^ 2 - μ ^ 2) ^ (1 / 4 : ℝ) := by
  have hωμ : 0 ≤ ω ^ 2 - μ ^ 2 := by nlinarith [abs_le.mp hμ]
  rw [scaleFactor_def, show m * effFreq ω μ / ħ = (m / ħ) * effFreq ω μ by ring,
    Real.sqrt_mul (by positivity), effFreq_def, Real.sqrt_eq_rpow (Real.sqrt _),
    Real.sqrt_eq_rpow (ω ^ 2 - μ ^ 2), ← Real.rpow_mul hωμ]
  norm_num

/-- Quantized energy levels $E_n = \hbar\sqrt{\omega^2 - \mu^2}\bigl(n + \frac{1}{2}\bigr)$. -/
def energyLevel (ω μ ħ : ℝ) (n : ℕ) : ℝ := ħ * effFreq ω μ * ((n : ℝ) + 1 / 2)

theorem energyLevel_def (ω μ ħ : ℝ) (n : ℕ) :
    energyLevel ω μ ħ n = ħ * effFreq ω μ * ((n : ℝ) + 1 / 2) := energyLevel.eq_1 ω μ ħ n

/-- Positivity of quantized energy levels `energyLevel ω μ ħ n` for $0 < \hbar$ and
$|\mu| < \omega$. -/
theorem energyLevel_pos {ω μ ħ : ℝ} (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    0 < energyLevel ω μ ħ n := by
  rw [energyLevel_def]; have hΩ : 0 < effFreq ω μ := effFreq_pos hμ; positivity

/-- Strict monotonicity of `energyLevel ω μ ħ` in the quantum number `n : ℕ`. -/
theorem strictMono_energyLevel {ω μ ħ : ℝ} (hħ : 0 < ħ) (hμ : |μ| < ω) :
    StrictMono (energyLevel ω μ ħ) := fun j k hjk ↦ by
  rw [energyLevel_def, energyLevel_def]
  have hlt : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
  exact mul_lt_mul_of_pos_left (by linarith) (mul_pos hħ (effFreq_pos hμ))

/-! ### 2. Quadratic Phase Chirp and Repaired Envelope ODEs -/

/-- Quadratic phase factor $x \mapsto e^{i a x^2}$ on $\mathbb{R}$. -/
def phaseChirpFun (a x : ℝ) : ℂ := Complex.exp (Complex.I * ((a * x ^ 2 : ℝ) : ℂ))

theorem phaseChirpFun_def (a x : ℝ) :
    phaseChirpFun a x = Complex.exp (Complex.I * ((a * x ^ 2 : ℝ) : ℂ)) :=
  phaseChirpFun.eq_1 a x

@[simp]
theorem phaseChirpFun_zero (x : ℝ) : phaseChirpFun 0 x = 1 := by simp [phaseChirpFun_def]

/-- Multiplicativity of `phaseChirpFun` in its frequency parameter. -/
theorem phaseChirpFun_add (a b x : ℝ) :
    phaseChirpFun (a + b) x = phaseChirpFun a x * phaseChirpFun b x := by
  rw [phaseChirpFun_def, phaseChirpFun_def, phaseChirpFun_def, ← Complex.exp_add]
  congr 1; push_cast; ring

@[simp]
theorem norm_phaseChirpFun (a x : ℝ) : ‖phaseChirpFun a x‖ = 1 := by
  rw [phaseChirpFun_def]; exact Complex.norm_exp_I_mul_ofReal _

@[simp]
theorem star_phaseChirpFun (a x : ℝ) :
    starRingEnd ℂ (phaseChirpFun a x) = phaseChirpFun (-a) x := by
  rw [phaseChirpFun_def, phaseChirpFun_def, ← Complex.exp_conj]; congr 1; simp

/-- Temperate growth of the quadratic phase chirp $x \mapsto e^{i a x^2}$ on $\mathbb{R}$. -/
theorem hasTemperateGrowth_phaseChirpFun (a : ℝ) : (phaseChirpFun a).HasTemperateGrowth := by
  have hfun : phaseChirpFun a =
      (fun y : ℝ ↦ Complex.exp ((y : ℂ) * Complex.I)) ∘ (fun x : ℝ ↦ a * x ^ 2) := by
    ext x; rw [Function.comp_apply, phaseChirpFun_def, mul_comm]
  rw [hfun]; exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

/-- Derivative relation `HasDerivAt` for `phaseChirpFun a` at any $x \in \mathbb{R}$. -/
theorem hasDerivAt_phaseChirpFun (a x : ℝ) :
    HasDerivAt (phaseChirpFun a) (2 * Complex.I * (a : ℂ) * (x : ℂ) * phaseChirpFun a x) x := by
  have hfun : phaseChirpFun a = fun y : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (y : ℂ) ^ 2) := by
    ext y; rw [phaseChirpFun_def]; congr 1; push_cast; ring
  have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ ↦ Complex.I * (a : ℂ) * (y : ℂ) ^ 2)
      (2 * Complex.I * (a : ℂ) * (x : ℂ)) x := by
    convert ((h1.pow 2).const_mul (Complex.I * (a : ℂ))) using 1; simp; ring
  rw [hfun]; convert h2.cexp using 1; dsimp only; ring

/-- Pointwise derivative formula for `phaseChirpFun a`. -/
theorem deriv_phaseChirpFun (a x : ℝ) :
    deriv (phaseChirpFun a) x = 2 * Complex.I * (a : ℂ) * (x : ℂ) * phaseChirpFun a x :=
  (hasDerivAt_phaseChirpFun a x).deriv

/-- Multiplication by $e^{i a x^2}$ as a continuous linear operator on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def phaseChirpCLM (a : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (phaseChirpFun a)

theorem phaseChirpCLM_def (a : ℝ) :
    phaseChirpCLM a = SchwartzMap.smulLeftCLM ℂ (phaseChirpFun a) := phaseChirpCLM.eq_1 a

@[simp]
theorem phaseChirpCLM_apply (a : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    phaseChirpCLM a f x = phaseChirpFun a x * f x := by
  rw [phaseChirpCLM_def, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_phaseChirpFun a),
    smul_eq_mul]

@[simp]
theorem phaseChirpCLM_comp (a b : ℝ) :
    (phaseChirpCLM a).comp (phaseChirpCLM b) = phaseChirpCLM (a + b) := by
  ext f x; simp [phaseChirpFun_add, mul_assoc]

@[simp]
theorem phaseChirpCLM_zero :
    phaseChirpCLM 0 = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by ext f x; simp

/-- Unitarity of `phaseChirpCLM` with respect to the `SchwartzL2` inner product. -/
theorem inner_phaseChirpCLM (a : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ⟪toSchwartzL2 (phaseChirpCLM a f), toSchwartzL2 (phaseChirpCLM a g)⟫_ℂ =
      ⟪toSchwartzL2 f, toSchwartzL2 g⟫_ℂ := by
  simp only [inner_toSchwartzL2, phaseChirpCLM_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have h1 : starRingEnd ℂ (phaseChirpFun a x) * phaseChirpFun a x = 1 := by
    rw [star_phaseChirpFun, ← phaseChirpFun_add, neg_add_cancel, phaseChirpFun_zero]
  simp only [map_mul]
  linear_combination (starRingEnd ℂ (f x) * g x) * h1

/-- Commutation of `xOp` with `phaseChirpCLM`. -/
theorem xOp_phaseChirpCLM (a : ℝ) (f : 𝓢(ℝ, ℂ)) :
    xOp (phaseChirpCLM a f) = phaseChirpCLM a (xOp f) := by
  ext x; simp only [xOp_apply_apply, phaseChirpCLM_apply]; ring

/-- Gauge transformation of momentum under `phaseChirpCLM`. -/
theorem pOp_phaseChirpCLM (a ħ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    pOp ħ (phaseChirpCLM a f) =
      phaseChirpCLM a (pOp ħ f + ((2 * ħ * a : ℝ) : ℂ) • xOp f) := by
  ext x
  have hfun : ⇑(phaseChirpCLM a f) = phaseChirpFun a * ⇑f := funext (phaseChirpCLM_apply a f)
  have hderiv : deriv (phaseChirpCLM a f) x =
      phaseChirpFun a x * (deriv f x + 2 * Complex.I * (a : ℂ) * (x : ℂ) * f x) := by
    rw [hfun, ((hasDerivAt_phaseChirpFun a x).mul (f.hasDerivAt x)).deriv]; ring
  simp only [pOp_apply_apply, phaseChirpCLM_apply, add_apply, smul_apply, xOp_apply_apply,
    smul_eq_mul, hderiv]
  push_cast
  linear_combination (ħ : ℂ) * (a : ℂ) * (x : ℂ) * f x * phaseChirpFun a x * (-2 * Complex.I_sq)

private lemma effFreq_effFreq_zero (ω μ : ℝ) : effFreq (effFreq ω μ) 0 = effFreq ω μ := by
  simp [effFreq_def]

/-- Intertwining of the coupled annihilation operator with the uncoupled $\mu = 0$ annihilation
operator via the quadratic phase chirp. -/
theorem annihilationOp_phaseChirpCLM {m ω μ ħ : ℝ} (hħ : ħ ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    annihilationOp m ω μ ħ (phaseChirpCLM (-(m * μ / (2 * ħ))) f) =
      phaseChirpCLM (-(m * μ / (2 * ħ))) (annihilationOp m (effFreq ω μ) 0 ħ f) := by
  rw [annihilationOp_def, annihilationOp_def]
  simp only [smul_apply, add_apply, effFreq_effFreq_zero, xOp_phaseChirpCLM, pOp_phaseChirpCLM,
    map_smul, map_add]
  ext x
  simp only [smul_apply, add_apply, phaseChirpCLM_apply, xOp_apply_apply, pOp_apply_apply,
    smul_eq_mul]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hħ]; ring_nf

/-- Intertwining of the coupled creation operator with the uncoupled $\mu = 0$ creation operator
via the quadratic phase chirp. -/
theorem creationOp_phaseChirpCLM {m ω μ ħ : ℝ} (hħ : ħ ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    creationOp m ω μ ħ (phaseChirpCLM (-(m * μ / (2 * ħ))) f) =
      phaseChirpCLM (-(m * μ / (2 * ħ))) (creationOp m (effFreq ω μ) 0 ħ f) := by
  rw [creationOp_def, creationOp_def]
  simp only [smul_apply, sub_apply, effFreq_effFreq_zero, xOp_phaseChirpCLM, pOp_phaseChirpCLM,
    map_smul, map_sub]
  ext x
  simp only [smul_apply, sub_apply, add_apply, phaseChirpCLM_apply, xOp_apply_apply,
    pOp_apply_apply, smul_eq_mul]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hħ]; ring_nf

/-- Unitary equivalence between the coupled Hamiltonian `hamiltonianOp m ω μ ħ` and the
uncoupled Hamiltonian of effective frequency $\Omega = \sqrt{\omega^2 - \mu^2}$. -/
theorem hamiltonianOp_phaseChirpCLM {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω)
    (f : 𝓢(ℝ, ℂ)) :
    hamiltonianOp m ω μ ħ (phaseChirpCLM (-(m * μ / (2 * ħ))) f) =
      phaseChirpCLM (-(m * μ / (2 * ħ))) (hamiltonianOp m (effFreq ω μ) 0 ħ f) := by
  have hΩ0 : |(0 : ℝ)| < effFreq ω μ := by simpa using effFreq_pos hμ
  rw [← hamiltonianOp_eq_ladder hm hħ hμ, ← hamiltonianOp_eq_ladder hm hħ hΩ0]
  simp only [effFreq_effFreq_zero, smul_apply, add_apply, comp_apply, id_apply,
    annihilationOp_phaseChirpCLM hħ.ne', creationOp_phaseChirpCLM hħ.ne', map_smul, map_add]

/-- Repaired envelope differential identity for differentiable $\xi$ with differentiable
derivative at $x$, including the factor of $2$ in $2(2\hbar^2\rho - i\hbar m\mu) x\xi'(x)$
and $\mu$ in $i\hbar m\mu(4\rho x^2 - 1)\xi(x)$. -/
theorem repairedEnvelopeODE_general (m ω μ ħ : ℝ) (ρ : ℂ) {ξ : ℝ → ℂ}
    (hξ : Differentiable ℝ ξ) {x : ℝ} (hξ' : DifferentiableAt ℝ (deriv ξ) x) :
    let ψ : ℝ → ℂ := fun y ↦ Complex.exp (-ρ * (y : ℂ) ^ 2) * ξ y;
    -(ħ : ℂ) ^ 2 * deriv (deriv ψ) x + (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2 * ψ x -
        Complex.I * (ħ : ℂ) * (m : ℂ) * (μ : ℂ) * (2 * (x : ℂ) * deriv ψ x + ψ x) =
      Complex.exp (-ρ * (x : ℂ) ^ 2) *
        (-(ħ : ℂ) ^ 2 * deriv (deriv ξ) x +
          2 * (2 * (ħ : ℂ) ^ 2 * ρ - Complex.I * (ħ : ℂ) * (m : ℂ) * (μ : ℂ)) *
            (x : ℂ) * deriv ξ x +
          (2 * (ħ : ℂ) ^ 2 * ρ * (1 - 2 * ρ * (x : ℂ) ^ 2) +
            Complex.I * (ħ : ℂ) * (m : ℂ) * (μ : ℂ) * (4 * ρ * (x : ℂ) ^ 2 - 1) +
            (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2) * ξ x) := by
  intro ψ
  have hexp_d : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ Complex.exp (-ρ * (z : ℂ) ^ 2))
      (-2 * ρ * (y : ℂ) * Complex.exp (-ρ * (y : ℂ) ^ 2)) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun z : ℝ ↦ -ρ * (z : ℂ) ^ 2) (-2 * ρ * (y : ℂ)) y := by
      convert (h1.pow 2).const_mul (-ρ) using 1; simp; ring
    convert h2.cexp using 1; ring
  have hψ1 : ∀ y : ℝ, deriv ψ y =
      Complex.exp (-ρ * (y : ℂ) ^ 2) * (deriv ξ y - 2 * ρ * (y : ℂ) * ξ y) := fun y ↦ by
    convert ((hexp_d y).mul (hξ y).hasDerivAt).deriv using 1; ring
  have h_bracket : HasDerivAt (fun y : ℝ ↦ deriv ξ y - 2 * ρ * (y : ℂ) * ξ y)
      (deriv (deriv ξ) x - 2 * ρ * ξ x - 2 * ρ * (x : ℂ) * deriv ξ x) x := by
    have hx_c : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hmul : HasDerivAt (fun y : ℝ ↦ 2 * ρ * (y : ℂ) * ξ y)
        (2 * ρ * ξ x + 2 * ρ * (x : ℂ) * deriv ξ x) x := by
      convert (hx_c.const_mul (2 * ρ)).mul (hξ x).hasDerivAt using 1; ring
    convert hξ'.hasDerivAt.sub hmul using 1; ring
  have hψ1_fun : deriv ψ = (fun z : ℝ ↦ Complex.exp (-ρ * (z : ℂ) ^ 2)) *
      (fun y : ℝ ↦ deriv ξ y - 2 * ρ * (y : ℂ) * ξ y) := funext hψ1
  have hψ2 : deriv (deriv ψ) x = Complex.exp (-ρ * (x : ℂ) ^ 2) *
      (deriv (deriv ξ) x - 4 * ρ * (x : ℂ) * deriv ξ x +
        (4 * ρ ^ 2 * (x : ℂ) ^ 2 - 2 * ρ) * ξ x) := by
    rw [hψ1_fun, ((hexp_d x).mul h_bracket).deriv]; ring
  rw [hψ1 x, hψ2]; dsimp only [ψ]; ring

/-- Repaired energy-dependent envelope ODE at `ρ = charParam m ω μ ħ`, including the factor of $2$
in $\frac{2m\Omega}{\hbar}$. -/
theorem repairedEnvelopeODE {m ω μ ħ : ℝ} (hħ : ħ ≠ 0) (hμ : |μ| < ω) (E : ℂ)
    {ξ : ℝ → ℂ} (hξ : Differentiable ℝ ξ) {x : ℝ} (hξ' : DifferentiableAt ℝ (deriv ξ) x) :
    let ρ := charParam m ω μ ħ;
    let ψ : ℝ → ℂ := fun y ↦ Complex.exp (-ρ * (y : ℂ) ^ 2) * ξ y;
    -(ħ : ℂ) ^ 2 * deriv (deriv ψ) x + (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2 * ψ x -
        Complex.I * (ħ : ℂ) * (m : ℂ) * (μ : ℂ) * (2 * (x : ℂ) * deriv ψ x + ψ x) -
        2 * (m : ℂ) * E * ψ x =
      -(ħ : ℂ) ^ 2 * Complex.exp (-ρ * (x : ℂ) ^ 2) *
        (deriv (deriv ξ) x + (2 * (m : ℂ) * (effFreq ω μ : ℂ) / (ħ : ℂ)) *
          ((E / ((ħ : ℂ) * (effFreq ω μ : ℂ)) - 1 / 2) * ξ x - (x : ℂ) * deriv ξ x)) := by
  intro ρ ψ
  have hgen := repairedEnvelopeODE_general m ω μ ħ ρ hξ hξ'
  have hq := charParam_quadratic (m := m) hħ hμ.le
  have hħ_c : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hΩ_c : (effFreq ω μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (effFreq_pos hμ).ne'
  have hlin : 2 * (ħ : ℂ) ^ 2 * ρ - Complex.I * (ħ : ℂ) * (m : ℂ) * (μ : ℂ) =
      (ħ : ℂ) * (m : ℂ) * (effFreq ω μ : ℂ) := by
    dsimp only [ρ]; rw [charParam_def]; push_cast; field_simp [hħ_c]; ring
  have hquad_x : 2 * (ħ : ℂ) ^ 2 * ρ * (1 - 2 * ρ * (x : ℂ) ^ 2) +
        Complex.I * (ħ : ℂ) * (m : ℂ) * (μ : ℂ) * (4 * ρ * (x : ℂ) ^ 2 - 1) +
        (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2 =
      (ħ : ℂ) * (m : ℂ) * (effFreq ω μ : ℂ) := by
    linear_combination hlin - (x : ℂ) ^ 2 * hq
  dsimp only [ψ] at hgen ⊢; rw [hgen, hlin, hquad_x]; field_simp [hħ_c, hΩ_c]; ring

/-- Repaired quantized envelope ODE: at $E = \mathrm{energyLevel}\,\omega\,\mu\,\hbar\,n$, the
envelope equation reduces to $\xi''(x) + \frac{2m\Omega}{\hbar}(n\xi(x) - x\xi'(x)) = 0$. -/
theorem repairedEnvelopeODE_energyLevel {m ω μ ħ : ℝ} (hħ : ħ ≠ 0) (hμ : |μ| < ω) (n : ℕ)
    {ξ : ℝ → ℂ} (hξ : Differentiable ℝ ξ) {x : ℝ} (hξ' : DifferentiableAt ℝ (deriv ξ) x) :
    let ρ := charParam m ω μ ħ;
    let ψ : ℝ → ℂ := fun y ↦ Complex.exp (-ρ * (y : ℂ) ^ 2) * ξ y;
    -(ħ : ℂ) ^ 2 * deriv (deriv ψ) x + (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2 * ψ x -
        Complex.I * (ħ : ℂ) * (m : ℂ) * (μ : ℂ) * (2 * (x : ℂ) * deriv ψ x + ψ x) -
        2 * (m : ℂ) * (energyLevel ω μ ħ n : ℂ) * ψ x =
      -(ħ : ℂ) ^ 2 * Complex.exp (-ρ * (x : ℂ) ^ 2) *
        (deriv (deriv ξ) x + (2 * (m : ℂ) * (effFreq ω μ : ℂ) / (ħ : ℂ)) *
          ((n : ℂ) * ξ x - (x : ℂ) * deriv ξ x)) := by
  have h := repairedEnvelopeODE (m := m) hħ hμ (energyLevel ω μ ħ n : ℂ) hξ hξ'
  have hħ_c : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hΩ_c : (effFreq ω μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (effFreq_pos hμ).ne'
  have hn : (energyLevel ω μ ħ n : ℂ) / ((ħ : ℂ) * (effFreq ω μ : ℂ)) - 1 / 2 = (n : ℂ) := by
    rw [energyLevel_def]; push_cast; field_simp [hħ_c, hΩ_c]; ring
  simpa only [hn] using h

/-- Verification that the scaled physicists' Hermite polynomial
$H_n(\sqrt{m/\hbar}(\omega^2-\mu^2)^{1/4}x)$ solves the repaired quantized envelope ODE. -/
theorem physicistsHermite_scaled_ode {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    (n : ℕ) (x : ℝ) :
    let ξ : ℝ → ℂ := fun y ↦
      (Polynomial.aeval (scaleFactor m ω μ ħ * y) (Polynomial.physicistsHermite n) : ℂ);
    deriv (deriv ξ) x + (2 * (m : ℂ) * (effFreq ω μ : ℂ) / (ħ : ℂ)) *
      ((n : ℂ) * ξ x - (x : ℂ) * deriv ξ x) = 0 := by
  intro ξ
  let s := scaleFactor m ω μ ħ
  have h_aeval_deriv : ∀ (p : Polynomial ℤ) (y : ℝ),
      HasDerivAt (fun z : ℝ ↦ (Polynomial.aeval (s * z) p : ℂ))
        ((s : ℂ) * (Polynomial.aeval (s * y) (Polynomial.derivative p) : ℂ)) y := fun p y ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ s * z) s y := by
      simpa using (hasDerivAt_id' y).const_mul s
    have hpoly : HasDerivAt (fun u : ℝ ↦ Polynomial.aeval u p)
        (Polynomial.aeval (s * y) (Polynomial.derivative p)) (s * y) := by
      have hp : (fun u : ℝ ↦ Polynomial.aeval u p) =
          fun u : ℝ ↦ (p.map (Int.castRingHom ℝ)).eval u := by
        ext u; simp [Polynomial.aeval_def, Polynomial.eval_map]
      rw [hp]
      simpa [Polynomial.aeval_def, Polynomial.eval_map, Polynomial.derivative_map] using
        (p.map (Int.castRingHom ℝ)).hasDerivAt (s * y)
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hpoly.comp y hlin)
    simp only [Function.comp_def, Complex.ofRealCLM_apply] at hcomp
    convert hcomp using 1
    push_cast; ring
  have hξ1 : ∀ y : ℝ, deriv ξ y = (s : ℂ) *
      (Polynomial.aeval (s * y) (Polynomial.derivative (Polynomial.physicistsHermite n)) : ℂ) :=
    fun y ↦ (h_aeval_deriv (Polynomial.physicistsHermite n) y).deriv
  have hξ2 : deriv (deriv ξ) x = (s : ℂ) ^ 2 *
      (Polynomial.aeval (s * x)
        (Polynomial.derivative^[2] (Polynomial.physicistsHermite n)) : ℂ) := by
    rw [funext hξ1, deriv_const_mul _ (h_aeval_deriv _ x).differentiableAt,
      (h_aeval_deriv _ x).deriv, show Polynomial.derivative^[2] (Polynomial.physicistsHermite n) =
        Polynomial.derivative (Polynomial.derivative (Polynomial.physicistsHermite n)) from rfl]
    ring
  have hs2 : (s : ℂ) ^ 2 = (m : ℂ) * (effFreq ω μ : ℂ) / (ħ : ℂ) := by
    exact_mod_cast scaleFactor_sq hm.le hħ.le
  have hode := Polynomial.aeval_physicistsHermite_ode (R := ℂ) n ((s : ℂ) * (x : ℂ))
  have hcast : ∀ (p : Polynomial ℤ), (Polynomial.aeval (s * x) p : ℂ) =
      Polynomial.aeval ((s : ℂ) * (x : ℂ)) p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Complex.ofReal_add, hp, hq]
    | monomial k c => simp only [Polynomial.aeval_monomial, eq_intCast]; push_cast; rfl
  rw [hξ1 x, hξ2, hs2, hcast, hcast]; dsimp only [ξ]; rw [hcast]
  field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']
  linear_combination (m : ℂ) * (effFreq ω μ : ℂ) * hode

/-! ### 3. Scaled Hermite Schwartz States and Fock Eigenfunctions -/

/-- Rescaled real Hermite function $x \mapsto \sqrt{s}\, h_n(sx)$ embedded into
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def scaledHermiteSchwartz (s : ℝ) (hs : 0 < s) (n : ℕ) : 𝓢(ℝ, ℂ) :=
  ((Real.sqrt s : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne'))
      ((TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM)

theorem scaledHermiteSchwartz_def (s : ℝ) (hs : 0 < s) (n : ℕ) :
    scaledHermiteSchwartz s hs n =
      ((Real.sqrt s : ℝ) : ℂ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne'))
          ((TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM) :=
  scaledHermiteSchwartz.eq_1 s hs n

@[simp]
theorem scaledHermiteSchwartz_apply (s : ℝ) (hs : 0 < s) (n : ℕ) (x : ℝ) :
    scaledHermiteSchwartz s hs n x =
      (Real.sqrt s : ℂ) * (TauCeti.hermiteFunction n (s * x) : ℂ) := by
  rw [scaledHermiteSchwartz_def]; simp [TauCeti.hermiteSchwartzMap_apply]

/-- Pointwise derivative of `scaledHermiteSchwartz s hs n`. -/
theorem deriv_scaledHermiteSchwartz (s : ℝ) (hs : 0 < s) (n : ℕ) (x : ℝ) :
    deriv (scaledHermiteSchwartz s hs n) x =
      (Real.sqrt s : ℂ) * (s : ℂ) * ((deriv (TauCeti.hermiteFunction n) (s * x) : ℝ) : ℂ) := by
  rw [funext (scaledHermiteSchwartz_apply s hs n)]
  have hlin : HasDerivAt (fun y : ℝ ↦ s * y) s x := by
    simpa using (hasDerivAt_id' x).const_mul s
  have hf : HasDerivAt (TauCeti.hermiteFunction n)
      (deriv (TauCeti.hermiteFunction n) (s * x)) (s * x) :=
    ((TauCeti.contDiff_hermiteFunction n).differentiable (by simp) (s * x)).hasDerivAt
  have hd := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hf.comp x hlin)).const_mul
    (Real.sqrt s : ℂ)).deriv
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at hd
  rw [hd]; push_cast; ring

/-- $L^2$-orthonormality of the scaled Hermite Schwartz states `scaledHermiteSchwartz`. -/
theorem inner_scaledHermiteSchwartz (s : ℝ) (hs : 0 < s) (j k : ℕ) :
    ⟪toSchwartzL2 (scaledHermiteSchwartz s hs j),
        toSchwartzL2 (scaledHermiteSchwartz s hs k)⟫_ℂ =
      if j = k then 1 else 0 := by
  rw [inner_toSchwartzL2]
  have hpt : ∀ x : ℝ,
      starRingEnd ℂ (scaledHermiteSchwartz s hs j x) * scaledHermiteSchwartz s hs k x =
        ((s * (TauCeti.hermiteFunction j (s * x) * TauCeti.hermiteFunction k (s * x)) : ℝ) :
          ℂ) := fun x ↦ by
    simp only [scaledHermiteSchwartz_apply, map_mul, Complex.conj_ofReal]
    have hsq : (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hs.le
    push_cast
    calc
      _ = ((Real.sqrt s : ℂ) * (Real.sqrt s : ℂ)) *
            ((TauCeti.hermiteFunction j (s * x) : ℂ) *
              (TauCeti.hermiteFunction k (s * x) : ℂ)) := by ring
      _ = _ := by rw [hsq]
  simp_rw [hpt]
  have hint : ∫ x : ℝ, ((s * (TauCeti.hermiteFunction j (s * x) *
        TauCeti.hermiteFunction k (s * x)) : ℝ) : ℂ) =
      ((∫ x : ℝ, s * (TauCeti.hermiteFunction j (s * x) *
        TauCeti.hermiteFunction k (s * x)) : ℝ) : ℂ) := integral_ofReal
  rw [hint, integral_const_mul]
  have hchange : ∫ x : ℝ, TauCeti.hermiteFunction j (s * x) * TauCeti.hermiteFunction k (s * x) =
      s⁻¹ * ∫ y : ℝ, TauCeti.hermiteFunction j y * TauCeti.hermiteFunction k y := by
    rw [MeasureTheory.Measure.integral_comp_mul_left
      (fun y : ℝ ↦ TauCeti.hermiteFunction j y * TauCeti.hermiteFunction k y) s, smul_eq_mul,
      abs_of_pos (inv_pos.mpr hs)]
  rw [hchange, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction j k]
  split_ifs <;> simp

private lemma scaleFactor_mul_hbar_sq {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) :
    (m : ℂ) * (effFreq ω μ : ℂ) = (ħ : ℂ) * (scaleFactor m ω μ ħ : ℂ) ^ 2 := by
  have hsq : (scaleFactor m ω μ ħ : ℂ) ^ 2 = (m : ℂ) * (effFreq ω μ : ℂ) / (ħ : ℂ) := by
    exact_mod_cast scaleFactor_sq hm.le hħ.le
  field_simp [Complex.ofReal_ne_zero.mpr hħ.ne'] at hsq ⊢; linear_combination -hsq

private lemma sqrt_ladder_denom_scaleFactor {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    Real.sqrt (2 * m * ħ * effFreq ω μ) = Real.sqrt 2 * ħ * scaleFactor m ω μ ħ := by
  have hs : 0 < scaleFactor m ω μ ħ := scaleFactor_pos hm hħ hμ
  have hsq : ħ * scaleFactor m ω μ ħ ^ 2 = m * effFreq ω μ := by
    rw [scaleFactor_sq hm.le hħ.le]; field_simp [hħ.ne']
  rw [show 2 * m * ħ * effFreq ω μ = 2 * ħ * (m * effFreq ω μ) by ring, ← hsq,
    show 2 * ħ * (ħ * scaleFactor m ω μ ħ ^ 2) = 2 * (ħ * scaleFactor m ω μ ħ) ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_assoc]

/-- Uncoupled annihilation lowering identity on `scaledHermiteSchwartz`. -/
theorem annihilationOp_scaledHermiteSchwartz {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    annihilationOp m (effFreq ω μ) 0 ħ
        (scaledHermiteSchwartz (scaleFactor m ω μ ħ) (scaleFactor_pos hm hħ hμ) n) =
      ((Real.sqrt n : ℝ) : ℂ) •
        scaledHermiteSchwartz (scaleFactor m ω μ ħ) (scaleFactor_pos hm hħ hμ) (n - 1) := by
  let s := scaleFactor m ω μ ħ
  have hs : 0 < s := scaleFactor_pos hm hħ hμ
  ext x
  simp only [annihilationOp_apply_apply, effFreq_effFreq_zero, smul_apply,
    scaledHermiteSchwartz_apply, deriv_scaledHermiteSchwartz, smul_eq_mul, Complex.ofReal_zero,
    mul_zero, zero_add]
  have htau : (Real.sqrt 2 : ℂ)⁻¹ *
      (((s : ℂ) * (x : ℂ)) * (TauCeti.hermiteFunction n (s * x) : ℂ) +
        ((deriv (TauCeti.hermiteFunction n) (s * x) : ℝ) : ℂ)) =
      (Real.sqrt n : ℂ) * (TauCeti.hermiteFunction (n - 1) (s * x) : ℂ) := by
    have h1 := congrArg (fun f : 𝓢(ℝ, ℝ) ↦ f (s * x))
      (TauCeti.hermiteAnnihilationCLM_apply_hermiteSchwartzMap n)
    rw [TauCeti.hermiteAnnihilationCLM_apply_apply, TauCeti.hermiteSchwartzMap_apply,
      TauCeti.coe_hermiteSchwartzMap, smul_apply, TauCeti.hermiteSchwartzMap_apply,
      smul_eq_mul] at h1
    exact_mod_cast h1
  rw [sqrt_ladder_denom_scaleFactor hm hħ hμ, scaleFactor_mul_hbar_sq (ω := ω) (μ := μ) hm hħ]
  push_cast
  have hs_c : (scaleFactor m ω μ ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hħ_c : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have h2_c : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  dsimp only [s] at htau
  field_simp [h2_c, hs_c, hħ_c] at htau ⊢
  linear_combination (Real.sqrt (scaleFactor m ω μ ħ) : ℂ) * htau

/-- Uncoupled creation raising identity on `scaledHermiteSchwartz`. -/
theorem creationOp_scaledHermiteSchwartz {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    creationOp m (effFreq ω μ) 0 ħ
        (scaledHermiteSchwartz (scaleFactor m ω μ ħ) (scaleFactor_pos hm hħ hμ) n) =
      ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) •
        scaledHermiteSchwartz (scaleFactor m ω μ ħ) (scaleFactor_pos hm hħ hμ) (n + 1) := by
  let s := scaleFactor m ω μ ħ
  have hs : 0 < s := scaleFactor_pos hm hħ hμ
  ext x
  simp only [creationOp_apply_apply, effFreq_effFreq_zero, smul_apply,
    scaledHermiteSchwartz_apply, deriv_scaledHermiteSchwartz, smul_eq_mul, Complex.ofReal_zero,
    mul_zero, zero_add]
  have htau : (Real.sqrt 2 : ℂ)⁻¹ *
      (((s : ℂ) * (x : ℂ)) * (TauCeti.hermiteFunction n (s * x) : ℂ) -
        ((deriv (TauCeti.hermiteFunction n) (s * x) : ℝ) : ℂ)) =
      (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * (TauCeti.hermiteFunction (n + 1) (s * x) : ℂ) := by
    have h1 := congrArg (fun f : 𝓢(ℝ, ℝ) ↦ f (s * x))
      (TauCeti.hermiteCreationCLM_apply_hermiteSchwartzMap n)
    rw [TauCeti.hermiteCreationCLM_apply_apply, TauCeti.hermiteSchwartzMap_apply,
      TauCeti.coe_hermiteSchwartzMap, smul_apply, TauCeti.hermiteSchwartzMap_apply,
      smul_eq_mul] at h1
    exact_mod_cast (by simpa only [Nat.cast_add, Nat.cast_one] using h1 :
      (Real.sqrt 2)⁻¹ * ((s * x) * TauCeti.hermiteFunction n (s * x) -
        deriv (TauCeti.hermiteFunction n) (s * x)) =
        Real.sqrt ((n + 1 : ℕ) : ℝ) * TauCeti.hermiteFunction (n + 1) (s * x))
  rw [sqrt_ladder_denom_scaleFactor hm hħ hμ, scaleFactor_mul_hbar_sq (ω := ω) (μ := μ) hm hħ]
  push_cast
  have hs_c : (scaleFactor m ω μ ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hħ_c : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have h2_c : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  dsimp only [s] at htau; push_cast at htau
  field_simp [h2_c, hs_c, hħ_c] at htau ⊢
  linear_combination (Real.sqrt (scaleFactor m ω μ ħ) : ℂ) * htau

/-- Uncoupled harmonic oscillator eigenvalue identity for `scaledHermiteSchwartz`. -/
theorem hamiltonianOp_scaledHermiteSchwartz {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    hamiltonianOp m (effFreq ω μ) 0 ħ
        (scaledHermiteSchwartz (scaleFactor m ω μ ħ) (scaleFactor_pos hm hħ hμ) n) =
      (energyLevel ω μ ħ n : ℂ) •
        scaledHermiteSchwartz (scaleFactor m ω μ ħ) (scaleFactor_pos hm hħ hμ) n := by
  let s := scaleFactor m ω μ ħ
  have hs : 0 < s := scaleFactor_pos hm hħ hμ
  have hderiv2 : ∀ x : ℝ, deriv (deriv (scaledHermiteSchwartz s hs n)) x =
      (Real.sqrt s : ℂ) * (s : ℂ) ^ 2 *
        ((deriv (deriv (TauCeti.hermiteFunction n)) (s * x) : ℝ) : ℂ) := fun x ↦ by
    have hdiff_d : Differentiable ℝ (deriv (TauCeti.hermiteFunction n)) := by
      rw [funext (TauCeti.deriv_hermiteFunction n)]
      exact (((TauCeti.contDiff_hermiteFunction (n - 1)).differentiable (by simp)).const_mul _).sub
        (((TauCeti.contDiff_hermiteFunction (n + 1)).differentiable (by simp)).const_mul _)
    have hlin : HasDerivAt (fun y : ℝ ↦ s * y) s x := by
      simpa using (hasDerivAt_id' x).const_mul s
    have hf : HasDerivAt (deriv (TauCeti.hermiteFunction n))
        (deriv (deriv (TauCeti.hermiteFunction n)) (s * x)) (s * x) :=
      (hdiff_d (s * x)).hasDerivAt
    rw [funext (deriv_scaledHermiteSchwartz s hs n)]
    have hd := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hf.comp x hlin)).const_mul
      ((Real.sqrt s : ℂ) * (s : ℂ))).deriv
    simp only [Function.comp_def, Complex.ofRealCLM_apply] at hd
    rw [hd]; push_cast; ring
  ext x
  simp only [hamiltonianOp_apply_apply, smul_apply, scaledHermiteSchwartz_apply, smul_eq_mul,
    Complex.ofReal_zero, mul_zero, zero_div, zero_mul, sub_zero]
  rw [hderiv2 x]
  have htau : (-((deriv (deriv (TauCeti.hermiteFunction n)) (s * x) : ℝ) : ℂ) +
      ((s : ℂ) * (x : ℂ)) ^ 2 * (TauCeti.hermiteFunction n (s * x) : ℂ)) / 2 =
      ((n : ℂ) + 1 / 2) * (TauCeti.hermiteFunction n (s * x) : ℂ) := by
    have h1 := congrArg (fun f : 𝓢(ℝ, ℝ) ↦ f (s * x))
      (TauCeti.hermiteOscillatorCLM_apply_hermiteSchwartzMap n)
    rw [TauCeti.hermiteOscillatorCLM_apply_apply, TauCeti.hermiteSchwartzMap_apply,
      TauCeti.coe_hermiteSchwartzMap, smul_apply, TauCeti.hermiteSchwartzMap_apply,
      smul_eq_mul] at h1
    simpa [one_div] using congrArg Complex.ofReal h1
  have hΩ_c : (effFreq ω μ : ℂ) = (ħ : ℂ) * (s : ℂ) ^ 2 / (m : ℂ) := by
    have h1 := scaleFactor_mul_hbar_sq (ω := ω) (μ := μ) hm hħ
    field_simp [Complex.ofReal_ne_zero.mpr hm.ne'] at h1 ⊢; linear_combination h1
  rw [energyLevel_def]; push_cast; rw [hΩ_c]
  dsimp only [s] at htau ⊢
  field_simp [Complex.ofReal_ne_zero.mpr hm.ne']
  linear_combination 2 * (ħ : ℂ) ^ 2 * (scaleFactor m ω μ ħ : ℂ) ^ 2 *
    (Real.sqrt (scaleFactor m ω μ ħ) : ℂ) * htau

/-- $n$-th Fock eigenstate $\psi_n \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ of the coupled
harmonic oscillator with coordinate scaling $\sqrt{m/\hbar}(\omega^2 - \mu^2)^{1/4} x$. -/
def fockState (m ω μ ħ : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) : 𝓢(ℝ, ℂ) :=
  phaseChirpCLM (-(m * μ / (2 * ħ)))
    (scaledHermiteSchwartz (scaleFactor m ω μ ħ) (scaleFactor_pos hm hħ hμ) n)

theorem fockState_def (m ω μ ħ : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    fockState m ω μ ħ hm hħ hμ n =
      phaseChirpCLM (-(m * μ / (2 * ħ)))
        (scaledHermiteSchwartz (scaleFactor m ω μ ħ) (scaleFactor_pos hm hħ hμ) n) :=
  fockState.eq_1 m ω μ ħ hm hħ hμ n

/-- Explicit pointwise formula for $\psi_n(x)$ with coordinate scaling
$\sqrt{m\Omega/\hbar} x$. -/
@[simp]
theorem fockState_apply {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω)
    (n : ℕ) (x : ℝ) :
    fockState m ω μ ħ hm hħ hμ n x =
      (Real.sqrt ((2 : ℝ) ^ n * (n.factorial : ℝ)) : ℂ)⁻¹ *
        (((m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-charParam m ω μ ħ * (x : ℂ) ^ 2) *
        (Polynomial.aeval (scaleFactor m ω μ ħ * x) (Polynomial.physicistsHermite n) : ℂ) := by
  let s := scaleFactor m ω μ ħ
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  rw [fockState_def, phaseChirpCLM_apply, scaledHermiteSchwartz_apply, TauCeti.hermiteFunction_def]
  have hexp : phaseChirpFun (-(m * μ / (2 * ħ))) x * (Real.exp (-((s * x) ^ 2 / 2)) : ℂ) =
      Complex.exp (-charParam m ω μ ħ * (x : ℂ) ^ 2) := by
    rw [phaseChirpFun_def, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; rw [charParam_def, mul_pow, scaleFactor_sq hm.le hħ.le]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']; ring
  have hH : Polynomial.aeval (s * x * Real.sqrt 2) (Polynomial.hermite n) =
      (Real.sqrt 2)⁻¹ ^ n * Polynomial.aeval (s * x) (Polynomial.physicistsHermite n) := by
    rw [Polynomial.aeval_physicistsHermite_eq_hermite_real, mul_comm (Real.sqrt 2), inv_pow,
      inv_mul_cancel_left₀ (pow_ne_zero n (Real.sqrt_pos.mpr zero_lt_two).ne')]
  have hnorm_real :
      Real.sqrt s / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) * (Real.sqrt 2)⁻¹ ^ n =
        (Real.sqrt ((2 : ℝ) ^ n * (n.factorial : ℝ)))⁻¹ *
          (m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) := by
    have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) n,
        ← Real.rpow_mul zero_le_two, mul_comm]
    have h1 : Real.sqrt ((2 : ℝ) ^ n * (n.factorial : ℝ)) =
        (Real.sqrt 2) ^ n * Real.sqrt (n.factorial : ℝ) := by
      rw [Real.sqrt_mul (by positivity), hsqrt_pow]
    have h2 : Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) =
        Real.sqrt (n.factorial : ℝ) * Real.pi ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow (Real.sqrt Real.pi),
        Real.sqrt_eq_rpow Real.pi, ← Real.rpow_mul Real.pi_pos.le]; norm_num
    have h3 : Real.sqrt s = (m * effFreq ω μ / ħ) ^ (1 / 4 : ℝ) := by
      rw [show s = Real.sqrt (m * effFreq ω μ / ħ) from scaleFactor_def m ω μ ħ,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
    have h4 : (m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) =
        (m * effFreq ω μ / ħ) ^ (1 / 4 : ℝ) * (Real.pi ^ (1 / 4 : ℝ))⁻¹ := by
      rw [show m * effFreq ω μ / (Real.pi * ħ) = (m * effFreq ω μ / ħ) * Real.pi⁻¹ by ring,
        Real.mul_rpow (by positivity) (inv_nonneg.mpr Real.pi_pos.le),
        Real.inv_rpow Real.pi_pos.le]
    rw [h1, h2, h3, h4, inv_pow]
    field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne',
      (Real.rpow_pos_of_pos Real.pi_pos _).ne',
      pow_ne_zero n (Real.sqrt_pos.mpr zero_lt_two).ne']
  have hnorm_c : ((Real.sqrt s : ℝ) : ℂ) *
      ((Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℂ) *
      (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) =
      (Real.sqrt ((2 : ℝ) ^ n * (n.factorial : ℝ)) : ℂ)⁻¹ *
        (((m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast by simpa [div_eq_mul_inv] using hnorm_real
  rw [hH]
  calc
    phaseChirpFun (-(m * μ / (2 * ħ))) x *
        ((Real.sqrt s : ℂ) *
          ((((Real.sqrt 2)⁻¹ ^ n *
              Polynomial.aeval (s * x) (Polynomial.physicistsHermite n)) *
            Real.exp (-((s * x) ^ 2 / 2)) /
            Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) : ℝ) : ℂ))
      = (((Real.sqrt s : ℝ) : ℂ) *
            ((Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℂ) *
            (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ)) *
          (phaseChirpFun (-(m * μ / (2 * ħ))) x * (Real.exp (-((s * x) ^ 2 / 2)) : ℂ)) *
          (Polynomial.aeval (s * x) (Polynomial.physicistsHermite n) : ℂ) := by
        rw [div_eq_mul_inv]; push_cast; ring
    _ = _ := by rw [hnorm_c, hexp]

/-- Explicit ground-state wavefunction
$\psi_0(x) = (\frac{m\Omega}{\pi\hbar})^{1/4} e^{-\rho x^2}$. -/
theorem fockState_zero_apply {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (x : ℝ) :
    fockState m ω μ ħ hm hħ hμ 0 x =
      (((m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-charParam m ω μ ħ * (x : ℂ) ^ 2) := by
  rw [fockState_apply, Polynomial.aeval_physicistsHermite_zero]; simp

/-- $L^2$-orthonormality of the Fock eigenstates `fockState`. -/
theorem inner_fockState {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (j k : ℕ) :
    ⟪toSchwartzL2 (fockState m ω μ ħ hm hħ hμ j),
        toSchwartzL2 (fockState m ω μ ħ hm hħ hμ k)⟫_ℂ =
      if j = k then 1 else 0 := by
  rw [fockState_def, fockState_def, inner_phaseChirpCLM]
  exact inner_scaledHermiteSchwartz (scaleFactor m ω μ ħ) (scaleFactor_pos hm hħ hμ) j k

/-- Every Fock eigenstate `fockState` is $L^2$-normalized in `SchwartzL2`. -/
theorem isNormalizedState_fockState {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω)
    (n : ℕ) :
    QuantumInformation.IsNormalizedState (toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n)) := by
  rw [QuantumInformation.isNormalizedState_iff, ← Real.sqrt_sq (norm_nonneg _)]
  have h1 : ⟪toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n),
      toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n)⟫_ℂ = 1 := by
    rw [inner_fockState hm hħ hμ n n, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hsq : ‖toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n)‖ ^ 2 = 1 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), h1]; simp
  rw [hsq, Real.sqrt_one]

/-- Annihilation ladder identity $\hat{a}\psi_n = \sqrt{n}\psi_{n-1}$ on `fockState`. -/
@[simp]
theorem annihilationOp_fockState {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω)
    (n : ℕ) :
    annihilationOp m ω μ ħ (fockState m ω μ ħ hm hħ hμ n) =
      ((Real.sqrt n : ℝ) : ℂ) • fockState m ω μ ħ hm hħ hμ (n - 1) := by
  rw [fockState_def, annihilationOp_phaseChirpCLM hħ.ne',
    annihilationOp_scaledHermiteSchwartz hm hħ hμ n, map_smul, ← fockState_def]

/-- Ground-state annihilation identity $\hat{a}\psi_0 = 0$. -/
theorem annihilationOp_fockState_zero {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    annihilationOp m ω μ ħ (fockState m ω μ ħ hm hħ hμ 0) = 0 := by simp

/-- Creation ladder identity $\hat{a}^\dagger \psi_n = \sqrt{n+1}\psi_{n+1}$ on `fockState`. -/
@[simp]
theorem creationOp_fockState {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    creationOp m ω μ ħ (fockState m ω μ ħ hm hħ hμ n) =
      ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • fockState m ω μ ħ hm hħ hμ (n + 1) := by
  rw [fockState_def, creationOp_phaseChirpCLM hħ.ne',
    creationOp_scaledHermiteSchwartz hm hħ hμ n, map_smul, ← fockState_def]

/-- Number-operator eigenvalue relation $\hat{a}^\dagger \hat{a} \psi_n = n \psi_n$. -/
theorem numberOp_fockState {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    (creationOp m ω μ ħ).comp (annihilationOp m ω μ ħ) (fockState m ω μ ħ hm hħ hμ n) =
      (n : ℂ) • fockState m ω μ ħ hm hħ hμ n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [comp_apply, annihilationOp_fockState hm hħ hμ (k + 1), map_smul]
    simp only [Nat.add_sub_cancel]
    rw [creationOp_fockState hm hħ hμ k, smul_smul]
    have hsq : (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) =
        ((k + 1 : ℕ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (k + 1))
    rw [hsq]

/-- Eigenvalue equation for the coupled harmonic oscillator:
$\hat{H}\psi_n = \hbar\sqrt{\omega^2 - \mu^2}(n + \tfrac{1}{2})\psi_n$. -/
theorem hamiltonianOp_fockState {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω)
    (n : ℕ) :
    hamiltonianOp m ω μ ħ (fockState m ω μ ħ hm hħ hμ n) =
      (energyLevel ω μ ħ n : ℂ) • fockState m ω μ ħ hm hħ hμ n := by
  rw [fockState_def, hamiltonianOp_phaseChirpCLM hm hħ hμ,
    hamiltonianOp_scaledHermiteSchwartz hm hħ hμ n, map_smul,
    ← fockState_def m ω μ ħ hm hħ hμ n]

/-! ### 4. Joint Non-Vacuity Check on Canonical Domain Objects -/

/-- Non-vacuity check: at `(m = 1, ω = 2, μ = 1, ħ = 1)`, `fockState` modes `0` and `1` are
jointly normalized, mutually orthogonal, and solve the Schrödinger eigenvalue equation. -/
theorem nonvacuity_wavefunctions :
    ∃ (hm : (0 : ℝ) < 1) (hħ : (0 : ℝ) < 1) (hμ : |(1 : ℝ)| < (2 : ℝ)),
      QuantumInformation.IsNormalizedState (toSchwartzL2 (fockState 1 2 1 1 hm hħ hμ 0)) ∧
        QuantumInformation.IsNormalizedState (toSchwartzL2 (fockState 1 2 1 1 hm hħ hμ 1)) ∧
        ⟪toSchwartzL2 (fockState 1 2 1 1 hm hħ hμ 0),
            toSchwartzL2 (fockState 1 2 1 1 hm hħ hμ 1)⟫_ℂ = 0 ∧
        hamiltonianOp 1 2 1 1 (fockState 1 2 1 1 hm hħ hμ 1) =
          (energyLevel 2 1 1 1 : ℂ) • fockState 1 2 1 1 hm hħ hμ 1 := by
  have hm : (0 : ℝ) < 1 := by norm_num
  have hħ : (0 : ℝ) < 1 := by norm_num
  have hμ : |(1 : ℝ)| < (2 : ℝ) := by norm_num
  refine ⟨hm, hħ, hμ, isNormalizedState_fockState hm hħ hμ 0,
    isNormalizedState_fockState hm hħ hμ 1, ?_, hamiltonianOp_fockState hm hħ hμ 1⟩
  simpa using inner_fockState hm hħ hμ 0 1

end Papers.arxiv_2402_07842
