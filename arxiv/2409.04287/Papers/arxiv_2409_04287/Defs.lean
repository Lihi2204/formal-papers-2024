module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Duong, Tuan Anh Dao, "Sharp
   higher-order $L^2$-asymptotic expansion of solutions to \sigma-evolution equations with
   different damping types", arXiv:2409.04287, https://arxiv.org/abs/2409.04287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Definitions for Higher-Order $L^2$-Asymptotic Expansion of Doubly Damped $\sigma$-Evolution
Equations

This module defines the characteristic quantities, fundamental solution Fourier multipliers,
higher-order Taylor asymptotic profile symbols, frequency cutoffs, initial-data norms, and
Fourier-space solution representation for the Cauchy problem
$$u_{tt} + (-\Delta)^\sigma u + (-\Delta)^{\sigma_1} u_t + (-\Delta)^{\sigma_2} u_t = 0$$
on $\mathbb{R}^n$ with $1 \le \sigma$ and $0 \le \sigma_1 < \sigma / 2 < \sigma_2 \le \sigma$.

## Main declarations

* `deltaExp`: the decay-gain exponent $\delta = \min\{\sigma_2 - \sigma_1, \sigma - 2\sigma_1\}$.
* `gamma1`, `gamma2`, `charRoot1`, `charRoot2`, `discSqrt`: auxiliary functions
  $\Gamma_1, \Gamma_2$, characteristic roots $\lambda_1^0, \lambda_2^0$, and discriminant
  square root $G$ for the parameterized system with damping weights $(1, a)$ and mass $b$.
* `kernelHat01`, `kernelHat02`, `kernelHat11`, `kernelHat12`: fundamental solution multiplier
  components $\widehat{K_0^1}, \widehat{K_0^2}, \widehat{K_1^1}, \widehat{K_1^2}$.
* `targetKernelHat0`, `targetKernelHat1`: fundamental solution Fourier multipliers
  $\widehat{K_0}(t, r)$ and $\widehat{K_1}(t, r)$ of the target Cauchy problem $(a, b) = (1, 1)$
  across all frequency regimes, together with verification that they solve the Fourier-space ODE.
* `mixedPartialAB`, `asympProfileA0`, `asympProfileA1`, `asympProfileB0`, `asympProfileB1`: mixed
  partial derivatives $\partial_a^j \partial_b^m$ and $k$-th order asymptotic profile symbols
  $\mathcal{A}_0^k, \mathcal{A}_1^k, \mathcal{B}_0^k, \mathcal{B}_1^k$.
* `epsStar`, `cutoffLow`, `cutoffHigh`: low-frequency threshold $\varepsilon^* > 0$ and smooth
  frequency cutoffs $\chi_{\mathrm{L}}, \chi_{\mathrm{H}} \in C^\infty(\mathbb{R})$.
* `dataNorm`, `initialMomentum1`, `solFourier`, `errorFourierA`, `errorFourierB`:
  $\mathcal{D}_s$ norm on $(H^s(\mathbb{R}^n) \cap L^1(\mathbb{R}^n)) \times
  (H^{[s-2\sigma_2]^+} \cap L^1)$, initial momentum $P_1 = \int_{\mathbb{R}^n} u_1(x)\,dx$,
  solution Fourier transform, and higher-order asymptotic expansion residuals.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04287v2`), Section 2.1
(`Main.Eq.2`, `Main.Eq.2_Fourier`, `Linear_Asym`, `Linear_Asym_1`) and Section 3.1
(`Main.Eq.1_Fourier`, `repre1`, `repre2`), formalized under standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes` for minor statement discrepancies verified with
counterexamples (the `σ₁ > 0` requirement on the high-frequency bounds for `𝒜₀ᵏ, 𝒜₁ᵏ` in
`lemma2.6`, the `h = 0` index in `Re2.3.2`/`Re2.3.4` at `(j, m) = (0, 0)`, the large-time
threshold `t ≥ T₀` in `LowerEs2.1`/`LowerEs2.2`, and two exponent typos in `Optimal_Rep`).
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

open BesselPotentialSpace FourierTransform MeasureTheory
open scoped BesselPotentialSpace ENNReal

/-- The decay-gain exponent $\delta := \min\{\sigma_2 - \sigma_1, \sigma - 2\sigma_1\}$. -/
def deltaExp (σ σ₁ σ₂ : ℝ) : ℝ :=
  min (σ₂ - σ₁) (σ - 2 * σ₁)

/-- Piecewise formula for `deltaExp` when $\sigma_2 + \sigma_1 < \sigma$. -/
theorem deltaExp_eq_of_lt {σ σ₁ σ₂ : ℝ} (h : σ₂ + σ₁ < σ) :
    deltaExp σ σ₁ σ₂ = σ₂ - σ₁ :=
  min_eq_left (by linarith)

/-- Piecewise formula for `deltaExp` when $\sigma_2 + \sigma_1 \ge \sigma$. -/
theorem deltaExp_eq_of_ge {σ σ₁ σ₂ : ℝ} (h : σ ≤ σ₂ + σ₁) :
    deltaExp σ σ₁ σ₂ = σ - 2 * σ₁ :=
  min_eq_right (by linarith)

/-- Positivity of `deltaExp` when $0 \le \sigma_1 < \sigma / 2 < \sigma_2$. -/
theorem deltaExp_pos {σ σ₁ σ₂ : ℝ} (hσ₁ : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) :
    0 < deltaExp σ σ₁ σ₂ := by
  unfold deltaExp
  exact lt_min (by linarith) (by linarith)

/-- The auxiliary function $\Gamma_1(r, a) := (1 + a r^{2(\sigma_2 - \sigma_1)})^{-1}$. -/
def gamma1 (σ₁ σ₂ r a : ℝ) : ℝ :=
  (1 + a * r ^ (2 * (σ₂ - σ₁)))⁻¹

/-- The auxiliary function
$\Gamma_2(r, a, b) := (1 - 4 b r^{2(\sigma - 2\sigma_1)} \Gamma_1(r, a)^2)^{1/2}$. -/
def gamma2 (σ σ₁ σ₂ r a b : ℝ) : ℝ :=
  Real.sqrt (1 - 4 * b * r ^ (2 * (σ - 2 * σ₁)) * (gamma1 σ₁ σ₂ r a) ^ 2)

/-- The first characteristic root
$\lambda_1^0(r, a, b) := -2 r^{2(\sigma - \sigma_1)} \Gamma_1(r, a)
(1 + \Gamma_2(r, a, b))^{-1}$. -/
def charRoot1 (σ σ₁ σ₂ r a b : ℝ) : ℝ :=
  -2 * r ^ (2 * (σ - σ₁)) * gamma1 σ₁ σ₂ r a * (1 + gamma2 σ σ₁ σ₂ r a b)⁻¹

/-- The desingularized second characteristic root
$\lambda_2^0(r, a, b) := -\frac{r^{2\sigma_1}}{2}(1 + a r^{2(\sigma_2 - \sigma_1)})
(1 + \Gamma_2(r, a, b))$. -/
def charRoot2 (σ σ₁ σ₂ r a b : ℝ) : ℝ :=
  -(r ^ (2 * σ₁) / 2) * (1 + a * r ^ (2 * (σ₂ - σ₁))) * (1 + gamma2 σ σ₁ σ₂ r a b)

/-- The discriminant square root
$G(r, a, b) := r^{2\sigma_1}(1 + a r^{2(\sigma_2 - \sigma_1)}) \Gamma_2(r, a, b)$. -/
def discSqrt (σ σ₁ σ₂ r a b : ℝ) : ℝ :=
  r ^ (2 * σ₁) * (1 + a * r ^ (2 * (σ₂ - σ₁))) * gamma2 σ σ₁ σ₂ r a b

/-- First component $\widehat{K_0^1}(t, r, a, b) := G(r, a, b)^{-1} \lambda_1^0(r, a, b)
e^{\lambda_2^0(r, a, b) t}$ of the first fundamental multiplier. -/
def kernelHat01 (σ σ₁ σ₂ t r a b : ℝ) : ℝ :=
  (discSqrt σ σ₁ σ₂ r a b)⁻¹ * charRoot1 σ σ₁ σ₂ r a b *
    Real.exp (charRoot2 σ σ₁ σ₂ r a b * t)

/-- Second component $\widehat{K_0^2}(t, r, a, b) := G(r, a, b)^{-1} \lambda_2^0(r, a, b)
e^{\lambda_1^0(r, a, b) t}$ of the first fundamental multiplier. -/
def kernelHat02 (σ σ₁ σ₂ t r a b : ℝ) : ℝ :=
  (discSqrt σ σ₁ σ₂ r a b)⁻¹ * charRoot2 σ σ₁ σ₂ r a b *
    Real.exp (charRoot1 σ σ₁ σ₂ r a b * t)

/-- First component $\widehat{K_1^1}(t, r, a, b) := G(r, a, b)^{-1}
e^{\lambda_1^0(r, a, b) t}$ of the second fundamental multiplier. -/
def kernelHat11 (σ σ₁ σ₂ t r a b : ℝ) : ℝ :=
  (discSqrt σ σ₁ σ₂ r a b)⁻¹ * Real.exp (charRoot1 σ σ₁ σ₂ r a b * t)

/-- Second component $\widehat{K_1^2}(t, r, a, b) := G(r, a, b)^{-1}
e^{\lambda_2^0(r, a, b) t}$ of the second fundamental multiplier. -/
def kernelHat12 (σ σ₁ σ₂ t r a b : ℝ) : ℝ :=
  (discSqrt σ σ₁ σ₂ r a b)⁻¹ * Real.exp (charRoot2 σ σ₁ σ₂ r a b * t)

/-- Combined damping symbol $r^{2\sigma_1} + r^{2\sigma_2}$ for the target equation. -/
def dampSum (σ₁ σ₂ r : ℝ) : ℝ :=
  r ^ (2 * σ₁) + r ^ (2 * σ₂)

/-- Characteristic discriminant $(r^{2\sigma_1} + r^{2\sigma_2})^2 - 4 r^{2\sigma}$ for the
target equation $(a, b) = (1, 1)$. -/
def charDisc (σ σ₁ σ₂ r : ℝ) : ℝ :=
  (dampSum σ₁ σ₂ r) ^ 2 - 4 * r ^ (2 * σ)

/-- Fourier multiplier $\widehat{K_0}(t, r)$ of the target Cauchy problem $(a, b) = (1, 1)$ across
all frequency regimes (overdamped, underdamped oscillatory, and critically damped). -/
def targetKernelHat0 (σ σ₁ σ₂ t r : ℝ) : ℝ :=
  if 0 < charDisc σ σ₁ σ₂ r then
    let g := Real.sqrt (charDisc σ σ₁ σ₂ r)
    let l₁ := (-dampSum σ₁ σ₂ r + g) / 2
    let l₂ := (-dampSum σ₁ σ₂ r - g) / 2
    (l₁ * Real.exp (l₂ * t) - l₂ * Real.exp (l₁ * t)) / g
  else if charDisc σ σ₁ σ₂ r < 0 then
    let γ := dampSum σ₁ σ₂ r / 2
    let ω := Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2
    Real.exp (-γ * t) * (Real.cos (ω * t) + γ / ω * Real.sin (ω * t))
  else
    let γ := dampSum σ₁ σ₂ r / 2
    Real.exp (-γ * t) * (1 + γ * t)

/-- Fourier multiplier $\widehat{K_1}(t, r)$ of the target Cauchy problem $(a, b) = (1, 1)$ across
all frequency regimes (overdamped, underdamped oscillatory, and critically damped). -/
def targetKernelHat1 (σ σ₁ σ₂ t r : ℝ) : ℝ :=
  if 0 < charDisc σ σ₁ σ₂ r then
    let g := Real.sqrt (charDisc σ σ₁ σ₂ r)
    let l₁ := (-dampSum σ₁ σ₂ r + g) / 2
    let l₂ := (-dampSum σ₁ σ₂ r - g) / 2
    (Real.exp (l₁ * t) - Real.exp (l₂ * t)) / g
  else if charDisc σ σ₁ σ₂ r < 0 then
    let γ := dampSum σ₁ σ₂ r / 2
    let ω := Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2
    Real.exp (-γ * t) * (Real.sin (ω * t) / ω)
  else
    let γ := dampSum σ₁ σ₂ r / 2
    t * Real.exp (-γ * t)

private lemma charRoots_at_one {σ σ₁ σ₂ r : ℝ} (hr : 0 < r)
    (hdisc : 0 < charDisc σ σ₁ σ₂ r) :
    discSqrt σ σ₁ σ₂ r 1 1 = Real.sqrt (charDisc σ σ₁ σ₂ r) ∧
      charRoot1 σ σ₁ σ₂ r 1 1 = (-dampSum σ₁ σ₂ r + Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 ∧
      charRoot2 σ σ₁ σ₂ r 1 1 = (-dampSum σ₁ σ₂ r - Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 := by
  have hpow : r ^ (2 * σ₁) * (1 + 1 * r ^ (2 * (σ₂ - σ₁))) = dampSum σ₁ σ₂ r := by
    rw [dampSum, one_mul, mul_add, mul_one, ← Real.rpow_add hr]
    congr 2; ring
  have hdamp_pos : 0 < dampSum σ₁ σ₂ r := by rw [dampSum]; positivity
  have hg2_sq : 1 - 4 * 1 * r ^ (2 * (σ - 2 * σ₁)) * (gamma1 σ₁ σ₂ r 1) ^ 2 =
      charDisc σ σ₁ σ₂ r / (dampSum σ₁ σ₂ r) ^ 2 := by
    rw [gamma1, charDisc, ← hpow]
    have h1 : (1 + 1 * r ^ (2 * (σ₂ - σ₁))) ≠ 0 := by positivity
    have hr1 : r ^ (2 * σ₁) ≠ 0 := by positivity
    field_simp [h1, hr1]
    have hexp1 : r ^ (2 * (σ - 2 * σ₁)) * (r ^ (2 * σ₁)) ^ 2 = r ^ (2 * σ) := by
      calc r ^ (2 * (σ - 2 * σ₁)) * (r ^ (2 * σ₁)) ^ 2
          = r ^ (2 * (σ - 2 * σ₁)) * r ^ (2 * σ₁) * r ^ (2 * σ₁) := by ring
        _ = r ^ (2 * (σ - 2 * σ₁) + 2 * σ₁ + 2 * σ₁) := by
            rw [← Real.rpow_add hr, ← Real.rpow_add hr]
        _ = r ^ (2 * σ) := by congr 1; ring
    linear_combination -4 * hexp1
  have hg2 : gamma2 σ σ₁ σ₂ r 1 1 =
      Real.sqrt (charDisc σ σ₁ σ₂ r) / dampSum σ₁ σ₂ r := by
    rw [gamma2, hg2_sq, Real.sqrt_div (le_of_lt hdisc), Real.sqrt_sq (le_of_lt hdamp_pos)]
  set A := dampSum σ₁ σ₂ r
  set g := Real.sqrt (charDisc σ σ₁ σ₂ r)
  have hgsq : g ^ 2 = A ^ 2 - 4 * r ^ (2 * σ) := Real.sq_sqrt (le_of_lt hdisc)
  have hAg : 0 < A + g := by positivity
  have hG : discSqrt σ σ₁ σ₂ r 1 1 = g := by
    rw [discSqrt, hpow, hg2, mul_div_cancel₀ _ (ne_of_gt hdamp_pos)]
  have hl2 : charRoot2 σ σ₁ σ₂ r 1 1 = (-A - g) / 2 := by
    rw [charRoot2, show -(r ^ (2 * σ₁) / 2) * (1 + 1 * r ^ (2 * (σ₂ - σ₁))) =
      -A / 2 by rw [← hpow]; ring, hg2]
    field_simp [ne_of_gt hdamp_pos]; ring
  have hl1_frac : charRoot1 σ σ₁ σ₂ r 1 1 = -2 * r ^ (2 * σ) / (A + g) := by
    rw [charRoot1, gamma1, hg2]
    have h1 : 0 < 1 + 1 * r ^ (2 * (σ₂ - σ₁)) := by positivity
    have hr1 : 0 < r ^ (2 * σ₁) := by positivity
    have hexp2 : r ^ (2 * (σ - σ₁)) * r ^ (2 * σ₁) = r ^ (2 * σ) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    calc -2 * r ^ (2 * (σ - σ₁)) * (1 + 1 * r ^ (2 * (σ₂ - σ₁)))⁻¹ * (1 + g / A)⁻¹
        = (-2 * (r ^ (2 * (σ - σ₁)) * r ^ (2 * σ₁))) /
            ((r ^ (2 * σ₁) * (1 + 1 * r ^ (2 * (σ₂ - σ₁)))) * (1 + g / A)) := by
          field_simp [ne_of_gt h1, ne_of_gt hr1]
      _ = -2 * r ^ (2 * σ) / (A * (1 + g / A)) := by rw [hexp2, hpow]
      _ = -2 * r ^ (2 * σ) / (A + g) := by
          congr 1; field_simp [ne_of_gt hdamp_pos]
  have hl1 : charRoot1 σ σ₁ σ₂ r 1 1 = (-A + g) / 2 := by
    rw [hl1_frac]
    field_simp [ne_of_gt hAg]
    nlinarith [hgsq]
  exact ⟨hG, hl1, hl2⟩

/-- In the overdamped regime `0 < charDisc σ σ₁ σ₂ r` with `0 < r`, `targetKernelHat0` agrees with
`kernelHat01 - kernelHat02` evaluated at `(a, b) = (1, 1)`. -/
theorem targetKernelHat0_eq_sub_of_charDisc_pos {σ σ₁ σ₂ t r : ℝ}
    (hr : 0 < r) (hdisc : 0 < charDisc σ σ₁ σ₂ r) :
    targetKernelHat0 σ σ₁ σ₂ t r =
      kernelHat01 σ σ₁ σ₂ t r 1 1 - kernelHat02 σ σ₁ σ₂ t r 1 1 := by
  obtain ⟨hG, hl1, hl2⟩ := charRoots_at_one hr hdisc
  rw [targetKernelHat0]
  split_ifs
  rw [kernelHat01, kernelHat02, hG, hl1, hl2]
  ring

/-- In the overdamped regime `0 < charDisc σ σ₁ σ₂ r` with `0 < r`, `targetKernelHat1` agrees with
`kernelHat11 - kernelHat12` evaluated at `(a, b) = (1, 1)`. -/
theorem targetKernelHat1_eq_sub_of_charDisc_pos {σ σ₁ σ₂ t r : ℝ}
    (hr : 0 < r) (hdisc : 0 < charDisc σ σ₁ σ₂ r) :
    targetKernelHat1 σ σ₁ σ₂ t r =
      kernelHat11 σ σ₁ σ₂ t r 1 1 - kernelHat12 σ σ₁ σ₂ t r 1 1 := by
  obtain ⟨hG, hl1, hl2⟩ := charRoots_at_one hr hdisc
  rw [targetKernelHat1]
  split_ifs
  rw [kernelHat11, kernelHat12, hG, hl1, hl2]
  ring

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h2 := HasDerivAt.comp t (Real.hasDerivAt_exp (c * t)) h1
  simpa [Function.comp_def, mul_comm] using h2

private lemma hasDerivAt_cos_mul (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h2 := HasDerivAt.comp t (Real.hasDerivAt_cos (ω * t)) h1
  simpa [Function.comp_def, mul_comm] using h2

private lemma hasDerivAt_sin_mul (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h2 := HasDerivAt.comp t (Real.hasDerivAt_sin (ω * t)) h1
  simpa [Function.comp_def, mul_comm] using h2

private lemma ode_overdamped {A B g : ℝ} (hg : g ≠ 0) (hgsq : g ^ 2 = A ^ 2 - 4 * B) :
    let l₁ := (-A + g) / 2
    let l₂ := (-A - g) / 2
    let y0 : ℝ → ℝ := fun t ↦ (l₁ * Real.exp (l₂ * t) - l₂ * Real.exp (l₁ * t)) / g
    let y1 : ℝ → ℝ := fun t ↦ (Real.exp (l₁ * t) - Real.exp (l₂ * t)) / g
    (y0 0 = 1 ∧ deriv y0 0 = 0 ∧ ∀ t, deriv (deriv y0) t + A * deriv y0 t + B * y0 t = 0) ∧
    (y1 0 = 0 ∧ deriv y1 0 = 1 ∧ ∀ t, deriv (deriv y1) t + A * deriv y1 t + B * y1 t = 0) := by
  intro l₁ l₂ y0 y1
  have hchar : ∀ l, l = l₁ ∨ l = l₂ → l ^ 2 + A * l + B = 0 := by
    rintro l (rfl | rfl) <;> (dsimp [l₁, l₂]; nlinarith [hgsq])
  have hy0_d1 : ∀ t, deriv y0 t =
      (l₁ * l₂ * Real.exp (l₂ * t) - l₂ * l₁ * Real.exp (l₁ * t)) / g := by
    intro t
    have h := (((hasDerivAt_exp_mul l₂ t).const_mul l₁).sub
      ((hasDerivAt_exp_mul l₁ t).const_mul l₂)).div_const g
    simpa [y0, mul_assoc] using h.deriv
  have hy0_d2 : ∀ t, deriv (deriv y0) t =
      (l₁ * l₂ ^ 2 * Real.exp (l₂ * t) - l₂ * l₁ ^ 2 * Real.exp (l₁ * t)) / g := by
    intro t
    rw [funext hy0_d1]
    have h := (((hasDerivAt_exp_mul l₂ t).const_mul (l₁ * l₂)).sub
      ((hasDerivAt_exp_mul l₁ t).const_mul (l₂ * l₁))).div_const g
    convert h.deriv using 1; ring
  have hy1_d1 : ∀ t, deriv y1 t =
      (l₁ * Real.exp (l₁ * t) - l₂ * Real.exp (l₂ * t)) / g := by
    intro t
    have h := ((hasDerivAt_exp_mul l₁ t).sub (hasDerivAt_exp_mul l₂ t)).div_const g
    simpa [y1] using h.deriv
  have hy1_d2 : ∀ t, deriv (deriv y1) t =
      (l₁ ^ 2 * Real.exp (l₁ * t) - l₂ ^ 2 * Real.exp (l₂ * t)) / g := by
    intro t
    rw [funext hy1_d1]
    have h := (((hasDerivAt_exp_mul l₁ t).const_mul l₁).sub
      ((hasDerivAt_exp_mul l₂ t).const_mul l₂)).div_const g
    convert h.deriv using 1; ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · dsimp [y0, l₁, l₂]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hnum : (-A + g) / 2 - (-A - g) / 2 = g := by ring
    rw [hnum, div_self hg]
  · rw [hy0_d1 0]; simp only [mul_zero, Real.exp_zero, mul_one]; ring
  · intro t; rw [hy0_d2 t, hy0_d1 t]
    have hc1 := hchar l₁ (Or.inl rfl)
    have hc2 := hchar l₂ (Or.inr rfl)
    dsimp [y0]
    simp only [div_eq_mul_inv]
    linear_combination (l₁ * Real.exp (l₂ * t) * g⁻¹) * hc2 -
      (l₂ * Real.exp (l₁ * t) * g⁻¹) * hc1
  · dsimp [y1]; simp
  · rw [hy1_d1 0]; dsimp [l₁, l₂]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hnum : (-A + g) / 2 - (-A - g) / 2 = g := by ring
    rw [hnum, div_self hg]
  · intro t; rw [hy1_d2 t, hy1_d1 t]
    have hc1 := hchar l₁ (Or.inl rfl)
    have hc2 := hchar l₂ (Or.inr rfl)
    dsimp [y1]
    simp only [div_eq_mul_inv]
    linear_combination (Real.exp (l₁ * t) * g⁻¹) * hc1 - (Real.exp (l₂ * t) * g⁻¹) * hc2

private lemma ode_underdamped {A B ω : ℝ} (hω : ω ≠ 0) (hchar : (A / 2) ^ 2 + ω ^ 2 = B) :
    let γ := A / 2
    let y0 : ℝ → ℝ := fun t ↦ Real.exp (-γ * t) * (Real.cos (ω * t) + γ / ω * Real.sin (ω * t))
    let y1 : ℝ → ℝ := fun t ↦ Real.exp (-γ * t) * (Real.sin (ω * t) / ω)
    (y0 0 = 1 ∧ deriv y0 0 = 0 ∧ ∀ t, deriv (deriv y0) t + A * deriv y0 t + B * y0 t = 0) ∧
    (y1 0 = 0 ∧ deriv y1 0 = 1 ∧ ∀ t, deriv (deriv y1) t + A * deriv y1 t + B * y1 t = 0) := by
  intro γ y0 y1
  have hy0_d1 : ∀ t, deriv y0 t =
      Real.exp (-γ * t) * (-(γ ^ 2 + ω ^ 2) / ω * Real.sin (ω * t)) := by
    intro t
    have h2 : HasDerivAt (fun s ↦ Real.cos (ω * s) + γ / ω * Real.sin (ω * s))
        (-ω * Real.sin (ω * t) + γ * Real.cos (ω * t)) t := by
      convert (hasDerivAt_cos_mul ω t).add ((hasDerivAt_sin_mul ω t).const_mul (γ / ω)) using 1
      field_simp [hω]
    convert ((hasDerivAt_exp_mul (-γ) t).mul h2).deriv using 1
    field_simp [hω]; ring
  have hy0_d2 : ∀ t, deriv (deriv y0) t =
      Real.exp (-γ * t) * (-(γ ^ 2 + ω ^ 2) * Real.cos (ω * t) +
        γ * (γ ^ 2 + ω ^ 2) / ω * Real.sin (ω * t)) := by
    intro t
    rw [funext hy0_d1]
    have h2 : HasDerivAt (fun s ↦ -(γ ^ 2 + ω ^ 2) / ω * Real.sin (ω * s))
        (-(γ ^ 2 + ω ^ 2) * Real.cos (ω * t)) t := by
      convert (hasDerivAt_sin_mul ω t).const_mul (-(γ ^ 2 + ω ^ 2) / ω) using 1
      field_simp [hω]
    convert ((hasDerivAt_exp_mul (-γ) t).mul h2).deriv using 1
    field_simp [hω]; ring
  have hy1_d1 : ∀ t, deriv y1 t =
      Real.exp (-γ * t) * (Real.cos (ω * t) - γ / ω * Real.sin (ω * t)) := by
    intro t
    have h2 : HasDerivAt (fun s ↦ Real.sin (ω * s) / ω) (Real.cos (ω * t)) t := by
      convert (hasDerivAt_sin_mul ω t).div_const ω using 1; field_simp [hω]
    convert ((hasDerivAt_exp_mul (-γ) t).mul h2).deriv using 1
    field_simp [hω]; ring
  have hy1_d2 : ∀ t, deriv (deriv y1) t =
      Real.exp (-γ * t) * (-2 * γ * Real.cos (ω * t) +
        (γ ^ 2 - ω ^ 2) / ω * Real.sin (ω * t)) := by
    intro t
    rw [funext hy1_d1]
    have h2 : HasDerivAt (fun s ↦ Real.cos (ω * s) - γ / ω * Real.sin (ω * s))
        (-ω * Real.sin (ω * t) - γ * Real.cos (ω * t)) t := by
      convert (hasDerivAt_cos_mul ω t).sub ((hasDerivAt_sin_mul ω t).const_mul (γ / ω)) using 1
      field_simp [hω]
    convert ((hasDerivAt_exp_mul (-γ) t).mul h2).deriv using 1
    field_simp [hω]; ring
  have hA : A = 2 * γ := by dsimp [γ]; ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · dsimp [y0]; simp
  · rw [hy0_d1 0]; simp
  · intro t; rw [hy0_d2 t, hy0_d1 t, hA, ← hchar]
    dsimp [y0, γ]; field_simp [hω]; ring
  · dsimp [y1]; simp
  · rw [hy1_d1 0]; simp
  · intro t; rw [hy1_d2 t, hy1_d1 t, hA, ← hchar]
    dsimp [y1, γ]; field_simp [hω]; ring

private lemma ode_critical {A B : ℝ} (hchar : (A / 2) ^ 2 = B) :
    let γ := A / 2
    let y0 : ℝ → ℝ := fun t ↦ Real.exp (-γ * t) * (1 + γ * t)
    let y1 : ℝ → ℝ := fun t ↦ t * Real.exp (-γ * t)
    (y0 0 = 1 ∧ deriv y0 0 = 0 ∧ ∀ t, deriv (deriv y0) t + A * deriv y0 t + B * y0 t = 0) ∧
    (y1 0 = 0 ∧ deriv y1 0 = 1 ∧ ∀ t, deriv (deriv y1) t + A * deriv y1 t + B * y1 t = 0) := by
  intro γ y0 y1
  have hy0_d1 : ∀ t, deriv y0 t = Real.exp (-γ * t) * (-γ ^ 2 * t) := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + γ * s) γ t := by
      simpa using ((hasDerivAt_id t).const_mul γ).const_add 1
    convert ((hasDerivAt_exp_mul (-γ) t).mul h2).deriv using 1
    ring
  have hy0_d2 : ∀ t, deriv (deriv y0) t = Real.exp (-γ * t) * (-γ ^ 2 + γ ^ 3 * t) := by
    intro t
    rw [funext hy0_d1]
    have h2 : HasDerivAt (fun s : ℝ ↦ -γ ^ 2 * s) (-γ ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (-γ ^ 2)
    convert ((hasDerivAt_exp_mul (-γ) t).mul h2).deriv using 1
    ring
  have hy1_d1 : ∀ t, deriv y1 t = Real.exp (-γ * t) * (1 - γ * t) := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    convert (h2.mul (hasDerivAt_exp_mul (-γ) t)).deriv using 1
    ring
  have hy1_d2 : ∀ t, deriv (deriv y1) t = Real.exp (-γ * t) * (-2 * γ + γ ^ 2 * t) := by
    intro t
    rw [funext hy1_d1]
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - γ * s) (-γ) t := by
      simpa using ((hasDerivAt_id t).const_mul γ).const_sub 1
    convert ((hasDerivAt_exp_mul (-γ) t).mul h2).deriv using 1
    ring
  have hA : A = 2 * γ := by dsimp [γ]; ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · dsimp [y0]; simp
  · rw [hy0_d1 0]; simp
  · intro t; rw [hy0_d2 t, hy0_d1 t, hA, ← hchar]
    dsimp [y0, γ]; ring
  · dsimp [y1]; simp
  · rw [hy1_d1 0]; simp
  · intro t; rw [hy1_d2 t, hy1_d1 t, hA, ← hchar]
    dsimp [y1, γ]; ring

/-- `targetKernelHat0` solves the Fourier-space damped $\sigma$-evolution ODE
$\partial_t^2 y + (r^{2\sigma_1} + r^{2\sigma_2})\partial_t y + r^{2\sigma} y = 0$
with $y(0) = 1$ and $\partial_t y(0) = 0$. -/
theorem targetKernelHat0_solves_ode (σ σ₁ σ₂ r : ℝ) :
    targetKernelHat0 σ σ₁ σ₂ 0 r = 1 ∧
      deriv (fun t ↦ targetKernelHat0 σ σ₁ σ₂ t r) 0 = 0 ∧
      ∀ t : ℝ,
        deriv (deriv (fun s ↦ targetKernelHat0 σ σ₁ σ₂ s r)) t +
          dampSum σ₁ σ₂ r * deriv (fun s ↦ targetKernelHat0 σ σ₁ σ₂ s r) t +
          r ^ (2 * σ) * targetKernelHat0 σ σ₁ σ₂ t r = 0 := by
  by_cases hpos : 0 < charDisc σ σ₁ σ₂ r
  · have hfn : ∀ t, targetKernelHat0 σ σ₁ σ₂ t r =
        ((-dampSum σ₁ σ₂ r + Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 *
          Real.exp ((-dampSum σ₁ σ₂ r - Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 * t) -
          (-dampSum σ₁ σ₂ r - Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 *
          Real.exp ((-dampSum σ₁ σ₂ r + Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 * t)) /
          Real.sqrt (charDisc σ σ₁ σ₂ r) := by
      intro t; rw [targetKernelHat0]; split_ifs; rfl
    simp only [hfn]
    exact (ode_overdamped (ne_of_gt (Real.sqrt_pos.mpr hpos))
      (Real.sq_sqrt (le_of_lt hpos))).1
  · by_cases hneg : charDisc σ σ₁ σ₂ r < 0
    · have hfn : ∀ t, targetKernelHat0 σ σ₁ σ₂ t r =
          Real.exp (-(dampSum σ₁ σ₂ r / 2) * t) *
            (Real.cos ((Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2) * t) +
              (dampSum σ₁ σ₂ r / 2) / (Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2) *
                Real.sin ((Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2) * t)) := by
        intro t; rw [targetKernelHat0]; split_ifs; rfl
      simp only [hfn]
      have hω : Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2 ≠ 0 := by
        have : 0 < Real.sqrt (-charDisc σ σ₁ σ₂ r) := Real.sqrt_pos.mpr (by linarith)
        positivity
      have hchar : (dampSum σ₁ σ₂ r / 2) ^ 2 + (Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2) ^ 2 =
          r ^ (2 * σ) := by
        rw [div_pow, div_pow, Real.sq_sqrt (by linarith)]
        have : charDisc σ σ₁ σ₂ r = (dampSum σ₁ σ₂ r) ^ 2 - 4 * r ^ (2 * σ) := rfl
        linarith
      exact (ode_underdamped hω hchar).1
    · have hfn : ∀ t, targetKernelHat0 σ σ₁ σ₂ t r =
          Real.exp (-(dampSum σ₁ σ₂ r / 2) * t) * (1 + (dampSum σ₁ σ₂ r / 2) * t) := by
        intro t; rw [targetKernelHat0]; split_ifs; rfl
      simp only [hfn]
      have hchar : (dampSum σ₁ σ₂ r / 2) ^ 2 = r ^ (2 * σ) := by
        have hzero : charDisc σ σ₁ σ₂ r = 0 := by linarith
        have : charDisc σ σ₁ σ₂ r = (dampSum σ₁ σ₂ r) ^ 2 - 4 * r ^ (2 * σ) := rfl
        linarith
      exact (ode_critical hchar).1

/-- `targetKernelHat1` solves the Fourier-space damped $\sigma$-evolution ODE
$\partial_t^2 y + (r^{2\sigma_1} + r^{2\sigma_2})\partial_t y + r^{2\sigma} y = 0$
with $y(0) = 0$ and $\partial_t y(0) = 1$. -/
theorem targetKernelHat1_solves_ode (σ σ₁ σ₂ r : ℝ) :
    targetKernelHat1 σ σ₁ σ₂ 0 r = 0 ∧
      deriv (fun t ↦ targetKernelHat1 σ σ₁ σ₂ t r) 0 = 1 ∧
      ∀ t : ℝ,
        deriv (deriv (fun s ↦ targetKernelHat1 σ σ₁ σ₂ s r)) t +
          dampSum σ₁ σ₂ r * deriv (fun s ↦ targetKernelHat1 σ σ₁ σ₂ s r) t +
          r ^ (2 * σ) * targetKernelHat1 σ σ₁ σ₂ t r = 0 := by
  by_cases hpos : 0 < charDisc σ σ₁ σ₂ r
  · have hfn : ∀ t, targetKernelHat1 σ σ₁ σ₂ t r =
        (Real.exp ((-dampSum σ₁ σ₂ r + Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 * t) -
          Real.exp ((-dampSum σ₁ σ₂ r - Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 * t)) /
          Real.sqrt (charDisc σ σ₁ σ₂ r) := by
      intro t; rw [targetKernelHat1]; split_ifs; rfl
    simp only [hfn]
    exact (ode_overdamped (ne_of_gt (Real.sqrt_pos.mpr hpos))
      (Real.sq_sqrt (le_of_lt hpos))).2
  · by_cases hneg : charDisc σ σ₁ σ₂ r < 0
    · have hfn : ∀ t, targetKernelHat1 σ σ₁ σ₂ t r =
          Real.exp (-(dampSum σ₁ σ₂ r / 2) * t) *
            (Real.sin ((Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2) * t) /
              (Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2)) := by
        intro t; rw [targetKernelHat1]; split_ifs; rfl
      simp only [hfn]
      have hω : Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2 ≠ 0 := by
        have : 0 < Real.sqrt (-charDisc σ σ₁ σ₂ r) := Real.sqrt_pos.mpr (by linarith)
        positivity
      have hchar : (dampSum σ₁ σ₂ r / 2) ^ 2 + (Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2) ^ 2 =
          r ^ (2 * σ) := by
        rw [div_pow, div_pow, Real.sq_sqrt (by linarith)]
        have : charDisc σ σ₁ σ₂ r = (dampSum σ₁ σ₂ r) ^ 2 - 4 * r ^ (2 * σ) := rfl
        linarith
      exact (ode_underdamped hω hchar).2
    · have hfn : ∀ t, targetKernelHat1 σ σ₁ σ₂ t r =
          t * Real.exp (-(dampSum σ₁ σ₂ r / 2) * t) := by
        intro t; rw [targetKernelHat1]; split_ifs; rfl
      simp only [hfn]
      have hchar : (dampSum σ₁ σ₂ r / 2) ^ 2 = r ^ (2 * σ) := by
        have hzero : charDisc σ σ₁ σ₂ r = 0 := by linarith
        have : charDisc σ σ₁ σ₂ r = (dampSum σ₁ σ₂ r) ^ 2 - 4 * r ^ (2 * σ) := rfl
        linarith
      exact (ode_critical hchar).2

/-- Mixed partial derivative $\frac{\partial^{j+m} f}{\partial a^j \partial b^m}(a, b)$. -/
def mixedPartialAB (j m : ℕ) (f : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  iteratedDeriv j (fun a' ↦ iteratedDeriv m (fun b' ↦ f a' b') b) a

/-- The $k$-th order asymptotic profile multiplier $\mathcal{A}_0^k(t, r)$ for $\sigma_1 > 0$. -/
def asympProfileA0 (σ σ₁ σ₂ : ℝ) (k : ℕ) (t r : ℝ) : ℝ :=
  ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
    (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      (mixedPartialAB p.1 p.2 (kernelHat01 σ σ₁ σ₂ t r) 0 0 -
        mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) 0 0)

/-- The $k$-th order asymptotic profile multiplier $\mathcal{B}_0^k(t, r)$ for $\sigma_1 = 0$. -/
def asympProfileB0 (σ σ₁ σ₂ : ℝ) (k : ℕ) (t r : ℝ) : ℝ :=
  ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
    -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) 0 0

/-- The $k$-th order asymptotic profile multiplier $\mathcal{A}_1^k(t, r)$ for $\sigma_1 > 0$. -/
def asympProfileA1 (σ σ₁ σ₂ : ℝ) (k : ℕ) (t r : ℝ) : ℝ :=
  ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
    (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      (mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) 0 0 -
        mixedPartialAB p.1 p.2 (kernelHat12 σ σ₁ σ₂ t r) 0 0)

/-- The $k$-th order asymptotic profile multiplier $\mathcal{B}_1^k(t, r)$ for $\sigma_1 = 0$. -/
def asympProfileB1 (σ σ₁ σ₂ : ℝ) (k : ℕ) (t r : ℝ) : ℝ :=
  ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
    (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) 0 0

@[simp]
theorem asympProfileA0_zero (σ σ₁ σ₂ t r : ℝ) : asympProfileA0 σ σ₁ σ₂ 0 t r = 0 := by
  simp [asympProfileA0]

@[simp]
theorem asympProfileB0_zero (σ σ₁ σ₂ t r : ℝ) : asympProfileB0 σ σ₁ σ₂ 0 t r = 0 := by
  simp [asympProfileB0]

@[simp]
theorem asympProfileA1_zero (σ σ₁ σ₂ t r : ℝ) : asympProfileA1 σ σ₁ σ₂ 0 t r = 0 := by
  simp [asympProfileA1]

@[simp]
theorem asympProfileB1_zero (σ σ₁ σ₂ t r : ℝ) : asympProfileB1 σ σ₁ σ₂ 0 t r = 0 := by
  simp [asympProfileB1]

/-- Explicit low-frequency threshold $\varepsilon^* > 0$ ensuring non-oscillatory regimes for
$r \in (0, \varepsilon^*]$ and $r \ge 1 / \varepsilon^*$. -/
def epsStar (σ σ₁ σ₂ : ℝ) : ℝ :=
  min 1 (min ((1 / 8 : ℝ) ^ (1 / (2 * (σ - 2 * σ₁))))
    ((1 / 8 : ℝ) ^ (1 / (2 * (2 * σ₂ - σ)))))

/-- Positivity of `epsStar`. -/
theorem epsStar_pos (σ σ₁ σ₂ : ℝ) : 0 < epsStar σ σ₁ σ₂ := by
  unfold epsStar
  refine lt_min zero_lt_one (lt_min ?_ ?_)
  · exact Real.rpow_pos_of_pos (by norm_num) _
  · exact Real.rpow_pos_of_pos (by norm_num) _

/-- `epsStar` is at most `1`. -/
theorem epsStar_le_one (σ σ₁ σ₂ : ℝ) : epsStar σ σ₁ σ₂ ≤ 1 :=
  min_le_left _ _

/-- Low-frequency smallness bound $4 (\varepsilon^*)^{2(\sigma - 2\sigma_1)} \le 1 / 2$. -/
theorem four_mul_epsStar_rpow_low_le {σ σ₁ σ₂ : ℝ} (hσ₁ : σ₁ < σ / 2) :
    4 * (epsStar σ σ₁ σ₂) ^ (2 * (σ - 2 * σ₁)) ≤ 1 / 2 := by
  have hexp : 0 < 2 * (σ - 2 * σ₁) := by linarith
  have heps : epsStar σ σ₁ σ₂ ≤ (1 / 8 : ℝ) ^ (1 / (2 * (σ - 2 * σ₁))) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hpow : (epsStar σ σ₁ σ₂) ^ (2 * (σ - 2 * σ₁)) ≤
      ((1 / 8 : ℝ) ^ (1 / (2 * (σ - 2 * σ₁)))) ^ (2 * (σ - 2 * σ₁)) :=
    Real.rpow_le_rpow (le_of_lt (epsStar_pos σ σ₁ σ₂)) heps (le_of_lt hexp)
  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hexp), Real.rpow_one] at hpow
  linarith

/-- High-frequency smallness bound $4 (\varepsilon^*)^{2(2\sigma_2 - \sigma)} \le 1 / 2$. -/
theorem four_mul_epsStar_rpow_high_le {σ σ₁ σ₂ : ℝ} (hσ₂ : σ / 2 < σ₂) :
    4 * (epsStar σ σ₁ σ₂) ^ (2 * (2 * σ₂ - σ)) ≤ 1 / 2 := by
  have hexp : 0 < 2 * (2 * σ₂ - σ) := by linarith
  have heps : epsStar σ σ₁ σ₂ ≤ (1 / 8 : ℝ) ^ (1 / (2 * (2 * σ₂ - σ))) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hpow : (epsStar σ σ₁ σ₂) ^ (2 * (2 * σ₂ - σ)) ≤
      ((1 / 8 : ℝ) ^ (1 / (2 * (2 * σ₂ - σ)))) ^ (2 * (2 * σ₂ - σ)) :=
    Real.rpow_le_rpow (le_of_lt (epsStar_pos σ σ₁ σ₂)) heps (le_of_lt hexp)
  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hexp), Real.rpow_one] at hpow
  linarith

private def effectiveEps (σ σ₁ σ₂ : ℝ) : ℝ :=
  if 0 < epsStar σ σ₁ σ₂ then epsStar σ σ₁ σ₂ else 1

private lemma effectiveEps_pos (σ σ₁ σ₂ : ℝ) : 0 < effectiveEps σ σ₁ σ₂ := by
  unfold effectiveEps
  split_ifs with h
  · exact h
  · exact zero_lt_one

private lemma effectiveEps_eq (σ σ₁ σ₂ : ℝ) :
    effectiveEps σ σ₁ σ₂ = epsStar σ σ₁ σ₂ := by
  unfold effectiveEps
  split_ifs with h
  · rfl
  · exact absurd (epsStar_pos σ σ₁ σ₂) h

/-- Smooth radial bump function realizing $\chi_{\mathrm{L}}$ on $[0, \infty)$. -/
def lowBump (σ σ₁ σ₂ : ℝ) : ContDiffBump (0 : ℝ) where
  rIn := effectiveEps σ σ₁ σ₂ / 2
  rOut := effectiveEps σ σ₁ σ₂
  rIn_pos := half_pos (effectiveEps_pos σ σ₁ σ₂)
  rIn_lt_rOut := half_lt_self (effectiveEps_pos σ σ₁ σ₂)

/-- Low-frequency smooth cutoff $\chi_{\mathrm{L}}(r) \in C^\infty(\mathbb{R})$. -/
def cutoffLow (σ σ₁ σ₂ r : ℝ) : ℝ :=
  lowBump σ σ₁ σ₂ r

/-- High-frequency smooth cutoff $\chi_{\mathrm{H}}(r) := 1 - \chi_{\mathrm{L}}(r)$. -/
def cutoffHigh (σ σ₁ σ₂ r : ℝ) : ℝ :=
  1 - cutoffLow σ σ₁ σ₂ r

/-- Nonnegativity of `cutoffLow`. -/
theorem cutoffLow_nonneg (σ σ₁ σ₂ r : ℝ) : 0 ≤ cutoffLow σ σ₁ σ₂ r :=
  (lowBump σ σ₁ σ₂).nonneg

/-- `cutoffLow` is bounded above by `1`. -/
theorem cutoffLow_le_one (σ σ₁ σ₂ r : ℝ) : cutoffLow σ σ₁ σ₂ r ≤ 1 :=
  (lowBump σ σ₁ σ₂).le_one

/-- `cutoffLow` equals `1` on `[0, ε* / 2]`. -/
theorem cutoffLow_eq_one_of_le (σ σ₁ σ₂ : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ epsStar σ σ₁ σ₂ / 2) :
    cutoffLow σ σ₁ σ₂ r = 1 := by
  refine (lowBump σ σ₁ σ₂).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hr0]
  dsimp [lowBump]
  rw [effectiveEps_eq]
  exact hr

/-- `cutoffLow` vanishes on `[ε*, ∞)`. -/
theorem cutoffLow_eq_zero_of_ge (σ σ₁ σ₂ : ℝ)
    {r : ℝ} (hr : epsStar σ σ₁ σ₂ ≤ r) :
    cutoffLow σ σ₁ σ₂ r = 0 := by
  by_contra hne
  have hmem : r ∈ Function.support (lowBump σ σ₁ σ₂) := hne
  rw [(lowBump σ σ₁ σ₂).support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  dsimp [lowBump] at hmem
  rw [effectiveEps_eq] at hmem
  linarith [le_abs_self r]

/-- Nonnegativity of `cutoffHigh`. -/
theorem cutoffHigh_nonneg (σ σ₁ σ₂ r : ℝ) : 0 ≤ cutoffHigh σ σ₁ σ₂ r := by
  unfold cutoffHigh; linarith [cutoffLow_le_one σ σ₁ σ₂ r]

/-- `cutoffHigh` is bounded above by `1`. -/
theorem cutoffHigh_le_one (σ σ₁ σ₂ r : ℝ) : cutoffHigh σ σ₁ σ₂ r ≤ 1 := by
  unfold cutoffHigh; linarith [cutoffLow_nonneg σ σ₁ σ₂ r]

/-- `cutoffHigh` vanishes on `[0, ε* / 2]`. -/
theorem cutoffHigh_eq_zero_of_le (σ σ₁ σ₂ : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ epsStar σ σ₁ σ₂ / 2) :
    cutoffHigh σ σ₁ σ₂ r = 0 := by
  unfold cutoffHigh; rw [cutoffLow_eq_one_of_le σ σ₁ σ₂ hr0 hr, sub_self]

/-- `cutoffHigh` equals `1` on `[ε*, ∞)`. -/
theorem cutoffHigh_eq_one_of_ge (σ σ₁ σ₂ : ℝ)
    {r : ℝ} (hr : epsStar σ σ₁ σ₂ ≤ r) :
    cutoffHigh σ σ₁ σ₂ r = 1 := by
  unfold cutoffHigh; rw [cutoffLow_eq_zero_of_ge σ σ₁ σ₂ hr, sub_zero]

/-- The initial-data norm $\|(u_0, u_1)\|_{\mathcal{D}_s} := \|u_0\|_{H^s} + \|u_0\|_{L^1} +
\|u_1\|_{H^{[s - 2\sigma_2]^+}} + \|u_1\|_{L^1}$ on Bessel potential spaces `H^{s}`. -/
def dataNorm {n : ℕ} {s : ℝ} (σ₂ : ℝ) (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))) : ℝ :=
  ‖u₀‖ + (∫ x, ‖((BesselPotentialSpace.inclusion hs u₀).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) x‖) +
    ‖u₁‖ + (∫ x, ‖((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) x‖)

/-- Nonnegativity of `dataNorm`. -/
theorem dataNorm_nonneg {n : ℕ} {s : ℝ} (σ₂ : ℝ) (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))) :
    0 ≤ dataNorm σ₂ hs u₀ u₁ := by
  unfold dataNorm
  positivity

/-- The initial momentum $P_1 := \int_{\mathbb{R}^n} u_1(x)\,dx$. -/
def initialMomentum1 {n : ℕ} {s σ₂ : ℝ}
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))) : ℂ :=
  ∫ x, ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
    EuclideanSpace ℝ (Fin n) → ℂ) x

/-- Fourier transform $\widehat{u}(t, \xi) = \widehat{K_0}(t, \|\xi\|)\widehat{u_0}(\xi) +
\widehat{K_1}(t, \|\xi\|)\widehat{u_1}(\xi)$ of the solution to the doubly damped
$\sigma$-evolution Cauchy problem. -/
def solFourier {n : ℕ} (σ σ₁ σ₂ : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ : ℂ) *
      ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) +
    (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ) *
      ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ)

/-- Weighted Fourier-space residual $\|\xi\|^s (\widehat{u}(t, \xi) -
\mathcal{A}_0^k(t, \|\xi\|)\widehat{u_0}(\xi) - \mathcal{A}_1^k(t, \|\xi\|)\widehat{u_1}(\xi))$
for the case $\sigma_1 > 0$. -/
def errorFourierA {n : ℕ} (σ σ₁ σ₂ : ℝ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((‖ξ‖ ^ s : ℝ) : ℂ) *
    (solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ -
      (asympProfileA0 σ σ₁ σ₂ k t ‖ξ‖ : ℂ) *
        ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) -
      (asympProfileA1 σ σ₁ σ₂ k t ‖ξ‖ : ℂ) *
        ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ))

/-- Weighted Fourier-space residual $\|\xi\|^s (\widehat{u}(t, \xi) -
\mathcal{B}_0^k(t, \|\xi\|)\widehat{u_0}(\xi) - \mathcal{B}_1^k(t, \|\xi\|)\widehat{u_1}(\xi))$
for the case $\sigma_1 = 0$. -/
def errorFourierB {n : ℕ} (σ σ₁ σ₂ : ℝ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((‖ξ‖ ^ s : ℝ) : ℂ) *
    (solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ -
      (asympProfileB0 σ σ₁ σ₂ k t ‖ξ‖ : ℂ) *
        ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) -
      (asympProfileB1 σ σ₁ σ₂ k t ‖ξ‖ : ℂ) *
        ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ))

/-- Explicit unfolding lemma for `deltaExp`. -/
theorem deltaExp_def (σ σ₁ σ₂ : ℝ) :
    deltaExp σ σ₁ σ₂ = min (σ₂ - σ₁) (σ - 2 * σ₁) := by rfl

/-- Explicit unfolding lemma for `gamma1`. -/
theorem gamma1_def (σ₁ σ₂ r a : ℝ) :
    gamma1 σ₁ σ₂ r a = (1 + a * r ^ (2 * (σ₂ - σ₁)))⁻¹ := by rfl

/-- Explicit unfolding lemma for `gamma2`. -/
theorem gamma2_def (σ σ₁ σ₂ r a b : ℝ) :
    gamma2 σ σ₁ σ₂ r a b =
      Real.sqrt (1 - 4 * b * r ^ (2 * (σ - 2 * σ₁)) * (gamma1 σ₁ σ₂ r a) ^ 2) := by rfl

/-- Explicit unfolding lemma for `charRoot1`. -/
theorem charRoot1_def (σ σ₁ σ₂ r a b : ℝ) :
    charRoot1 σ σ₁ σ₂ r a b =
      -2 * r ^ (2 * (σ - σ₁)) * gamma1 σ₁ σ₂ r a * (1 + gamma2 σ σ₁ σ₂ r a b)⁻¹ := by rfl

/-- Explicit unfolding lemma for `charRoot2`. -/
theorem charRoot2_def (σ σ₁ σ₂ r a b : ℝ) :
    charRoot2 σ σ₁ σ₂ r a b =
      -(r ^ (2 * σ₁) / 2) * (1 + a * r ^ (2 * (σ₂ - σ₁))) * (1 + gamma2 σ σ₁ σ₂ r a b) := by rfl

/-- Explicit unfolding lemma for `discSqrt`. -/
theorem discSqrt_def (σ σ₁ σ₂ r a b : ℝ) :
    discSqrt σ σ₁ σ₂ r a b =
      r ^ (2 * σ₁) * (1 + a * r ^ (2 * (σ₂ - σ₁))) * gamma2 σ σ₁ σ₂ r a b := by rfl

/-- Explicit unfolding lemma for `kernelHat01`. -/
theorem kernelHat01_def (σ σ₁ σ₂ t r a b : ℝ) :
    kernelHat01 σ σ₁ σ₂ t r a b =
      (discSqrt σ σ₁ σ₂ r a b)⁻¹ * charRoot1 σ σ₁ σ₂ r a b *
        Real.exp (charRoot2 σ σ₁ σ₂ r a b * t) := by rfl

/-- Explicit unfolding lemma for `kernelHat02`. -/
theorem kernelHat02_def (σ σ₁ σ₂ t r a b : ℝ) :
    kernelHat02 σ σ₁ σ₂ t r a b =
      (discSqrt σ σ₁ σ₂ r a b)⁻¹ * charRoot2 σ σ₁ σ₂ r a b *
        Real.exp (charRoot1 σ σ₁ σ₂ r a b * t) := by rfl

/-- Explicit unfolding lemma for `kernelHat11`. -/
theorem kernelHat11_def (σ σ₁ σ₂ t r a b : ℝ) :
    kernelHat11 σ σ₁ σ₂ t r a b =
      (discSqrt σ σ₁ σ₂ r a b)⁻¹ * Real.exp (charRoot1 σ σ₁ σ₂ r a b * t) := by rfl

/-- Explicit unfolding lemma for `kernelHat12`. -/
theorem kernelHat12_def (σ σ₁ σ₂ t r a b : ℝ) :
    kernelHat12 σ σ₁ σ₂ t r a b =
      (discSqrt σ σ₁ σ₂ r a b)⁻¹ * Real.exp (charRoot2 σ σ₁ σ₂ r a b * t) := by rfl

/-- Explicit unfolding lemma for `dampSum`. -/
theorem dampSum_def (σ₁ σ₂ r : ℝ) :
    dampSum σ₁ σ₂ r = r ^ (2 * σ₁) + r ^ (2 * σ₂) := by rfl

/-- Explicit unfolding lemma for `charDisc`. -/
theorem charDisc_def (σ σ₁ σ₂ r : ℝ) :
    charDisc σ σ₁ σ₂ r = (dampSum σ₁ σ₂ r) ^ 2 - 4 * r ^ (2 * σ) := by rfl

/-- Explicit unfolding lemma for `targetKernelHat0`. -/
theorem targetKernelHat0_def (σ σ₁ σ₂ t r : ℝ) :
    targetKernelHat0 σ σ₁ σ₂ t r =
      if 0 < charDisc σ σ₁ σ₂ r then
        let g := Real.sqrt (charDisc σ σ₁ σ₂ r)
        let l₁ := (-dampSum σ₁ σ₂ r + g) / 2
        let l₂ := (-dampSum σ₁ σ₂ r - g) / 2
        (l₁ * Real.exp (l₂ * t) - l₂ * Real.exp (l₁ * t)) / g
      else if charDisc σ σ₁ σ₂ r < 0 then
        let γ := dampSum σ₁ σ₂ r / 2
        let ω := Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2
        Real.exp (-γ * t) * (Real.cos (ω * t) + γ / ω * Real.sin (ω * t))
      else
        let γ := dampSum σ₁ σ₂ r / 2
        Real.exp (-γ * t) * (1 + γ * t) := by rfl

/-- Explicit unfolding lemma for `targetKernelHat1`. -/
theorem targetKernelHat1_def (σ σ₁ σ₂ t r : ℝ) :
    targetKernelHat1 σ σ₁ σ₂ t r =
      if 0 < charDisc σ σ₁ σ₂ r then
        let g := Real.sqrt (charDisc σ σ₁ σ₂ r)
        let l₁ := (-dampSum σ₁ σ₂ r + g) / 2
        let l₂ := (-dampSum σ₁ σ₂ r - g) / 2
        (Real.exp (l₁ * t) - Real.exp (l₂ * t)) / g
      else if charDisc σ σ₁ σ₂ r < 0 then
        let γ := dampSum σ₁ σ₂ r / 2
        let ω := Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2
        Real.exp (-γ * t) * (Real.sin (ω * t) / ω)
      else
        let γ := dampSum σ₁ σ₂ r / 2
        t * Real.exp (-γ * t) := by rfl

/-- Explicit unfolding lemma for `mixedPartialAB`. -/
theorem mixedPartialAB_def (j m : ℕ) (f : ℝ → ℝ → ℝ) (a b : ℝ) :
    mixedPartialAB j m f a b =
      iteratedDeriv j (fun a' ↦ iteratedDeriv m (fun b' ↦ f a' b') b) a := by rfl

/-- Explicit unfolding lemma for `asympProfileA0`. -/
theorem asympProfileA0_def (σ σ₁ σ₂ : ℝ) (k : ℕ) (t r : ℝ) :
    asympProfileA0 σ σ₁ σ₂ k t r =
      ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          (mixedPartialAB p.1 p.2 (kernelHat01 σ σ₁ σ₂ t r) 0 0 -
            mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) 0 0) := by rfl

/-- Explicit unfolding lemma for `asympProfileB0`. -/
theorem asympProfileB0_def (σ σ₁ σ₂ : ℝ) (k : ℕ) (t r : ℝ) :
    asympProfileB0 σ σ₁ σ₂ k t r =
      ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
        -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) 0 0 := by rfl

/-- Explicit unfolding lemma for `asympProfileA1`. -/
theorem asympProfileA1_def (σ σ₁ σ₂ : ℝ) (k : ℕ) (t r : ℝ) :
    asympProfileA1 σ σ₁ σ₂ k t r =
      ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          (mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) 0 0 -
            mixedPartialAB p.1 p.2 (kernelHat12 σ σ₁ σ₂ t r) 0 0) := by rfl

/-- Explicit unfolding lemma for `asympProfileB1`. -/
theorem asympProfileB1_def (σ σ₁ σ₂ : ℝ) (k : ℕ) (t r : ℝ) :
    asympProfileB1 σ σ₁ σ₂ k t r =
      ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) 0 0 := by rfl

/-- Step recurrence for `asympProfileA0`. -/
theorem asympProfileA0_succ (σ σ₁ σ₂ : ℝ) (k : ℕ) (t r : ℝ) :
    asympProfileA0 σ σ₁ σ₂ (k + 1) t r =
      asympProfileA0 σ σ₁ σ₂ k t r +
        ∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            (mixedPartialAB p.1 p.2 (kernelHat01 σ σ₁ σ₂ t r) 0 0 -
              mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) 0 0) := by
  rw [asympProfileA0_def, asympProfileA0_def, Finset.sum_range_succ]

/-- Step recurrence for `asympProfileB0`. -/
theorem asympProfileB0_succ (σ σ₁ σ₂ : ℝ) (k : ℕ) (t r : ℝ) :
    asympProfileB0 σ σ₁ σ₂ (k + 1) t r =
      asympProfileB0 σ σ₁ σ₂ k t r +
        ∑ p ∈ Finset.antidiagonal k,
          -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) 0 0 := by
  rw [asympProfileB0_def, asympProfileB0_def, Finset.sum_range_succ]

/-- Step recurrence for `asympProfileA1`. -/
theorem asympProfileA1_succ (σ σ₁ σ₂ : ℝ) (k : ℕ) (t r : ℝ) :
    asympProfileA1 σ σ₁ σ₂ (k + 1) t r =
      asympProfileA1 σ σ₁ σ₂ k t r +
        ∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            (mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) 0 0 -
              mixedPartialAB p.1 p.2 (kernelHat12 σ σ₁ σ₂ t r) 0 0) := by
  rw [asympProfileA1_def, asympProfileA1_def, Finset.sum_range_succ]

/-- Step recurrence for `asympProfileB1`. -/
theorem asympProfileB1_succ (σ σ₁ σ₂ : ℝ) (k : ℕ) (t r : ℝ) :
    asympProfileB1 σ σ₁ σ₂ (k + 1) t r =
      asympProfileB1 σ σ₁ σ₂ k t r +
        ∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) 0 0 := by
  rw [asympProfileB1_def, asympProfileB1_def, Finset.sum_range_succ]

/-- Explicit unfolding lemma for `cutoffHigh`. -/
theorem cutoffHigh_def (σ σ₁ σ₂ r : ℝ) :
    cutoffHigh σ σ₁ σ₂ r = 1 - cutoffLow σ σ₁ σ₂ r := by rfl

/-- Smoothness of `cutoffLow`. -/
theorem contDiff_cutoffLow (σ σ₁ σ₂ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoffLow σ σ₁ σ₂) := by
  exact (lowBump σ σ₁ σ₂).contDiff

/-- Continuity of `cutoffLow`. -/
theorem continuous_cutoffLow (σ σ₁ σ₂ : ℝ) : Continuous (cutoffLow σ σ₁ σ₂) :=
  (lowBump σ σ₁ σ₂).continuous

/-- Continuity of `cutoffHigh`. -/
theorem continuous_cutoffHigh (σ σ₁ σ₂ : ℝ) : Continuous (cutoffHigh σ σ₁ σ₂) :=
  continuous_const.sub (continuous_cutoffLow σ σ₁ σ₂)

/-- Explicit unfolding lemma for `dataNorm`. -/
theorem dataNorm_def {n : ℕ} {s : ℝ} (σ₂ : ℝ) (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))) :
    dataNorm σ₂ hs u₀ u₁ =
      ‖u₀‖ + (∫ x, ‖((BesselPotentialSpace.inclusion hs u₀).toLp :
          EuclideanSpace ℝ (Fin n) → ℂ) x‖) +
        ‖u₁‖ + ∫ x, ‖((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
          EuclideanSpace ℝ (Fin n) → ℂ) x‖ := by rfl

/-- Explicit unfolding lemma for `initialMomentum1`. -/
theorem initialMomentum1_def {n : ℕ} {s σ₂ : ℝ}
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))) :
    initialMomentum1 u₁ =
      ∫ x, ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) x := by rfl

/-- Explicit unfolding lemma for `solFourier`. -/
theorem solFourier_def {n : ℕ} (σ σ₁ σ₂ : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ =
      (targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ : ℂ) *
          ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) +
        (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ) *
          ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) := by rfl

/-- Explicit unfolding lemma for `errorFourierA`. -/
theorem errorFourierA_def {n : ℕ} (σ σ₁ σ₂ : ℝ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t ξ =
      ((‖ξ‖ ^ s : ℝ) : ℂ) *
        (solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ -
          (asympProfileA0 σ σ₁ σ₂ k t ‖ξ‖ : ℂ) *
            ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) -
          (asympProfileA1 σ σ₁ σ₂ k t ‖ξ‖ : ℂ) *
            ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ)) := by rfl

/-- Explicit unfolding lemma for `errorFourierB`. -/
theorem errorFourierB_def {n : ℕ} (σ σ₁ σ₂ : ℝ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    errorFourierB σ σ₁ σ₂ k hs u₀ u₁ t ξ =
      ((‖ξ‖ ^ s : ℝ) : ℂ) *
        (solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ -
          (asympProfileB0 σ σ₁ σ₂ k t ‖ξ‖ : ℂ) *
            ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) -
          (asympProfileB1 σ σ₁ σ₂ k t ‖ξ‖ : ℂ) *
            ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ)) := by rfl

end

end

end Papers.arxiv_2409_04287
