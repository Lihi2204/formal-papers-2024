module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan, Rakesh
   Kumar, "Compact finite-difference scheme for some Sobolev type equations with Dirichlet
   boundary conditions", arXiv:2411.18445, https://arxiv.org/abs/2411.18445v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2411_18445.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Von Neumann Decay and Stability Analysis for the Compact6 Scheme

This module proves the semi-discrete exponential decay estimate, the fully discrete
forward-Euler von Neumann stability condition, the unconditional instability of the pure
advection limit, and the tangent flux linearization identity for the sixth-order compact
finite-difference scheme (`Compact6`) of Salian, Rathan, and Kumar (`arXiv:2411.18445`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_18445.symbolP_eq_factor`, `Papers.arxiv_2411_18445.symbolP_nonpos`,
  `Papers.arxiv_2411_18445.symbolP_ge_neg_96_div_7`, `Papers.arxiv_2411_18445.symbolP_pi`,
  `Papers.arxiv_2411_18445.symbolQ_eq_factor`, `Papers.arxiv_2411_18445.symbolQ_eq_zero_iff`:
  trigonometric factorizations and sharp bounds for the Compact6 Fourier symbols.
* `Papers.arxiv_2411_18445.compact6First_fourierMode`,
  `Papers.arxiv_2411_18445.compact6Second_fourierMode`,
  `Papers.arxiv_2411_18445.linearSobolev_fourierMode_ode`: discrete Fourier mode action of the
  Compact6 derivative stencils and reduction to the semi-discrete modal ODE.
* `Papers.arxiv_2411_18445.amplificationFactor_re`,
  `Papers.arxiv_2411_18445.amplificationFactor_im`,
  `Papers.arxiv_2411_18445.amplificationFactor_re_nonpos`: real and imaginary parts of the
  semi-discrete amplification factor $\mathcal{C}(\theta)$.
* `Papers.arxiv_2411_18445.semiDiscrete_solution_eq` and
  `Papers.arxiv_2411_18445.semiDiscrete_decay_estimate`: exact exponential representation and
  $\ell^\infty$ decay bound for the semi-discrete modal system.
* `Papers.arxiv_2411_18445.discreteAmplification_eq_one_add`,
  `Papers.arxiv_2411_18445.normSq_discreteAmplification`,
  `Papers.arxiv_2411_18445.compact6_forwardEuler_stability`,
  `Papers.arxiv_2411_18445.advectionFree_stability_iff`: forward-Euler von Neumann stability
  bounds and the exact advection-free CFL threshold $\tau \le 2(1 + 7h^2/48)$.
* `Papers.arxiv_2411_18445.pureAdvection_normSq_discreteAmplification` and
  `Papers.arxiv_2411_18445.pureAdvection_unconditional_instability`: unconditional instability
  for $\gamma = \delta = 0$.
* `Papers.arxiv_2411_18445.nonlinear_flux_linearization`: spatial derivative identity for the
  linearized nonlinear flux $f(u) + \tau f'(u) v$.

## Source correspondence

* `LRRmain.tex:469-496`:
  discrete Fourier mode substitution and semi-discrete amplification factor.
* `LRRmain.tex:499-519`: semi-discrete
  exponential decay estimate.
* `LRRmain.tex:527-550`: forward-Euler amplification factor and $L^2$-stability time-step bound.
* `LRRmain.tex:553-561`: unconditional instability when
  $\gamma = \delta = 0$.
* `LRRmain.tex:562-592` (–): tangent linearization of the
  nonlinear convective flux.
* `LRRmain.tex:607`: sharp advection-free stability bound $\tau \le 2(1 + 7 h^2 / 48)$.
-/

public section

namespace Papers.arxiv_2411_18445

/-! ### Trigonometric Identities and Bounds for `symbolP` and `symbolQ` -/

private lemma pos_eleven_add_four_cos (θ : ℝ) : 0 < 11 + 4 * Real.cos θ := by
  linarith [Real.neg_one_le_cos θ]

private lemma pos_three_add_two_cos (θ : ℝ) : 0 < 3 + 2 * Real.cos θ := by
  linarith [Real.neg_one_le_cos θ]

private lemma pos_one_sub_scaled_symbolP {δ h : ℝ} (hδ : 0 ≤ δ) (θ : ℝ) :
    0 < 1 - δ * symbolP θ / (2 * h ^ 2) := by
  have hp : symbolP θ ≤ 0 := by
    rw [symbolP_def, Real.cos_two_mul]
    have hnum : -6 * (1 - Real.cos θ) * (9 + Real.cos θ) ≤ 0 := by
      have h1 : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
      have h2 : 0 ≤ 9 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
      nlinarith
    have hEq : 48 * Real.cos θ + 3 * (2 * Real.cos θ ^ 2 - 1) - 51 =
        -6 * (1 - Real.cos θ) * (9 + Real.cos θ) := by ring
    rw [hEq]
    exact div_nonpos_of_nonpos_of_nonneg hnum (pos_eleven_add_four_cos θ).le
  have hh2 : 0 ≤ 2 * h ^ 2 := by positivity
  have hnonpos : δ * symbolP θ / (2 * h ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hδ hp) hh2
  linarith

/-- Factored form of the second-derivative Fourier symbol:
$P(\theta) = \frac{-6 (1 - \cos\theta)(9 + \cos\theta)}{11 + 4\cos\theta}$. -/
theorem symbolP_eq_factor (θ : ℝ) :
    symbolP θ = -6 * (1 - Real.cos θ) * (9 + Real.cos θ) / (11 + 4 * Real.cos θ) := by
  rw [symbolP_def, Real.cos_two_mul]
  ring

/-- Nonpositivity of the second-derivative Fourier symbol $P(\theta) \le 0$. -/
theorem symbolP_nonpos (θ : ℝ) : symbolP θ ≤ 0 := by
  rw [symbolP_eq_factor]
  have h1 : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have h2 : 0 ≤ 9 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  have hnum : -6 * (1 - Real.cos θ) * (9 + Real.cos θ) ≤ 0 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg hnum (pos_eleven_add_four_cos θ).le

/-- Sharp lower bound $-\frac{96}{7} \le P(\theta)$ on the second-derivative Fourier symbol. -/
theorem symbolP_ge_neg_96_div_7 (θ : ℝ) : -(96 / 7 : ℝ) ≤ symbolP θ := by
  rw [symbolP_eq_factor]
  have hden : 0 < 11 + 4 * Real.cos θ := pos_eleven_add_four_cos θ
  have hc1 : 0 ≤ Real.cos θ + 1 := by linarith [Real.neg_one_le_cos θ]
  have hc2 : 0 ≤ 7 * Real.cos θ + 113 := by linarith [Real.neg_one_le_cos θ]
  have hdiff : 0 ≤ 6 * (Real.cos θ + 1) * (7 * Real.cos θ + 113) := by positivity
  rw [le_div_iff₀ hden]
  linarith

/-- Exact minimum value $P(\pi) = -\frac{96}{7}$ of the second-derivative Fourier symbol. -/
theorem symbolP_pi : symbolP Real.pi = -(96 / 7 : ℝ) := by
  rw [symbolP_eq_factor, Real.cos_pi]
  norm_num

/-- Factored form of the first-derivative Fourier symbol:
$Q(\theta) = \frac{2 \sin\theta (14 + \cos\theta)}{3 + 2\cos\theta}$. -/
theorem symbolQ_eq_factor (θ : ℝ) :
    symbolQ θ = 2 * Real.sin θ * (14 + Real.cos θ) / (3 + 2 * Real.cos θ) := by
  rw [symbolQ_def, Real.sin_two_mul]
  ring

/-- Vanishing characterization $Q(\theta) = 0 \iff \sin\theta = 0$ for the first-derivative
Fourier symbol. -/
theorem symbolQ_eq_zero_iff (θ : ℝ) : symbolQ θ = 0 ↔ Real.sin θ = 0 := by
  rw [symbolQ_eq_factor, div_eq_zero_iff]
  have hden : 3 + 2 * Real.cos θ ≠ 0 := (pos_three_add_two_cos θ).ne'
  have h14 : 14 + Real.cos θ ≠ 0 := by linarith [Real.neg_one_le_cos θ]
  simp [hden, h14]

/-! ### Discrete Fourier Mode Identities for Compact6 Stencils -/

private lemma fourierMode_shift (uhat : ℝ → ℂ) (θ : ℝ) (j k : ℤ) (t : ℝ) :
    fourierMode uhat θ (j + k) t =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * fourierMode uhat θ j t := by
  rw [fourierMode_def, fourierMode_def, Int.cast_add]
  have harg : Complex.I * ((j : ℂ) + (k : ℂ)) * (θ : ℂ) =
      Complex.I * (j : ℂ) * (θ : ℂ) + Complex.I * (k : ℂ) * (θ : ℂ) := by ring
  rw [harg, Complex.exp_add]
  ring

private lemma fourierMode_shift_ofNat (uhat : ℝ → ℂ) (θ : ℝ) (j : ℤ) (k : ℤ) (t : ℝ) :
    fourierMode uhat θ (j + k) t =
      Complex.exp (Complex.I * (((k : ℝ) * θ : ℝ) : ℂ)) * fourierMode uhat θ j t := by
  rw [fourierMode_shift]
  congr 2
  push_cast
  ring

private lemma exp_I_mul_add_neg (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ))) =
      Complex.ofReal (2 * Real.cos φ) := by
  have h1 : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := by ring
  have h2 : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h2, h1, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private lemma exp_I_mul_sub_neg (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-(Complex.I * (φ : ℂ))) =
      Complex.I * Complex.ofReal (2 * Real.sin φ) := by
  have h1 : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := by ring
  have h2 : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h2, h1, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Evaluation of the Compact6 first-derivative left-hand-side stencil on a discrete Fourier
mode $u'_j(t) = \widehat{u'}(t) e^{i j \theta}$. -/
theorem compact6FirstLhs_fourierMode (uhat' : ℝ → ℂ) (θ : ℝ) (j : ℤ) (t : ℝ) :
    (1 / 3 : ℂ) * fourierMode uhat' θ (j - 1) t + fourierMode uhat' θ j t +
        (1 / 3 : ℂ) * fourierMode uhat' θ (j + 1) t =
      Complex.ofReal ((3 + 2 * Real.cos θ) / 3) * fourierMode uhat' θ j t := by
  have hm1 : fourierMode uhat' θ (j - 1) t =
      Complex.exp (-(Complex.I * (θ : ℂ))) * fourierMode uhat' θ j t := by
    simpa [sub_eq_add_neg] using fourierMode_shift uhat' θ j (-1) t
  have hp1 : fourierMode uhat' θ (j + 1) t =
      Complex.exp (Complex.I * (θ : ℂ)) * fourierMode uhat' θ j t := by
    simpa using fourierMode_shift uhat' θ j 1 t
  rw [hm1, hp1]
  have hcomb :
      (1 / 3 : ℂ) * (Complex.exp (-(Complex.I * (θ : ℂ))) * fourierMode uhat' θ j t) +
        fourierMode uhat' θ j t +
        (1 / 3 : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * fourierMode uhat' θ j t) =
      (1 + (1 / 3 : ℂ) *
        (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))))) *
        fourierMode uhat' θ j t := by ring
  rw [hcomb, exp_I_mul_add_neg]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  ring

/-- Evaluation of the Compact6 first-derivative right-hand-side stencil on a discrete Fourier
mode $u_j(t) = \hat{u}(t) e^{i j \theta}$. -/
theorem compact6FirstRhs_fourierMode (uhat : ℝ → ℂ) (θ h : ℝ) (j : ℤ) (t : ℝ) :
    (1 / (h : ℂ)) * (-(1 / 36 : ℂ) * fourierMode uhat θ (j - 2) t -
        (7 / 9 : ℂ) * fourierMode uhat θ (j - 1) t +
        (7 / 9 : ℂ) * fourierMode uhat θ (j + 1) t +
        (1 / 36 : ℂ) * fourierMode uhat θ (j + 2) t) =
      (Complex.I * Complex.ofReal ((28 * Real.sin θ + Real.sin (2 * θ)) / (18 * h))) *
        fourierMode uhat θ j t := by
  have hm2 : fourierMode uhat θ (j - 2) t =
      Complex.exp (-(Complex.I * ((2 * θ : ℝ) : ℂ))) * fourierMode uhat θ j t := by
    simpa [sub_eq_add_neg] using fourierMode_shift_ofNat uhat θ j (-2) t
  have hm1 : fourierMode uhat θ (j - 1) t =
      Complex.exp (-(Complex.I * (θ : ℂ))) * fourierMode uhat θ j t := by
    simpa [sub_eq_add_neg] using fourierMode_shift uhat θ j (-1) t
  have hp1 : fourierMode uhat θ (j + 1) t =
      Complex.exp (Complex.I * (θ : ℂ)) * fourierMode uhat θ j t := by
    simpa using fourierMode_shift uhat θ j 1 t
  have hp2 : fourierMode uhat θ (j + 2) t =
      Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) * fourierMode uhat θ j t := by
    simpa using fourierMode_shift_ofNat uhat θ j 2 t
  rw [hm2, hm1, hp1, hp2]
  have hcomb :
      (1 / (h : ℂ)) *
        (-(1 / 36 : ℂ) * (Complex.exp (-(Complex.I * ((2 * θ : ℝ) : ℂ))) *
            fourierMode uhat θ j t) -
          (7 / 9 : ℂ) * (Complex.exp (-(Complex.I * (θ : ℂ))) * fourierMode uhat θ j t) +
          (7 / 9 : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * fourierMode uhat θ j t) +
          (1 / 36 : ℂ) * (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) *
            fourierMode uhat θ j t)) =
      (1 / (h : ℂ)) *
        ((7 / 9 : ℂ) *
            (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ)))) +
          (1 / 36 : ℂ) *
            (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) -
              Complex.exp (-(Complex.I * ((2 * θ : ℝ) : ℂ))))) *
        fourierMode uhat θ j t := by ring
  rw [hcomb, exp_I_mul_sub_neg θ, exp_I_mul_sub_neg (2 * θ)]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Substituting a discrete Fourier mode into the Compact6 first-derivative stencil gives
$\mathbf{u}'_j(t) = \frac{i Q(\theta)}{6h} u_j(t)$. -/
theorem compact6First_fourierMode (uhat uhat' : ℝ → ℂ) {θ h : ℝ} (hh : h ≠ 0) (j : ℤ) (t : ℝ)
    (hstencil :
      (1 / 3 : ℂ) * fourierMode uhat' θ (j - 1) t + fourierMode uhat' θ j t +
          (1 / 3 : ℂ) * fourierMode uhat' θ (j + 1) t =
        (1 / (h : ℂ)) * (-(1 / 36 : ℂ) * fourierMode uhat θ (j - 2) t -
          (7 / 9 : ℂ) * fourierMode uhat θ (j - 1) t +
          (7 / 9 : ℂ) * fourierMode uhat θ (j + 1) t +
          (1 / 36 : ℂ) * fourierMode uhat θ (j + 2) t)) :
    fourierMode uhat' θ j t =
      (Complex.I * Complex.ofReal (symbolQ θ / (6 * h))) * fourierMode uhat θ j t := by
  rw [compact6FirstLhs_fourierMode, compact6FirstRhs_fourierMode] at hstencil
  have hden_ne : (3 + 2 * Real.cos θ) / 3 ≠ 0 := by linarith [pos_three_add_two_cos θ]
  have hc_ne : Complex.ofReal ((3 + 2 * Real.cos θ) / 3) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_ne
  have hquot :
      ((28 * Real.sin θ + Real.sin (2 * θ)) / (18 * h)) / ((3 + 2 * Real.cos θ) / 3) =
        symbolQ θ / (6 * h) := by
    rw [symbolQ_def]
    field_simp [hh, (pos_three_add_two_cos θ).ne']
    ring
  calc
    fourierMode uhat' θ j t
      = (Complex.ofReal ((3 + 2 * Real.cos θ) / 3))⁻¹ *
          (Complex.ofReal ((3 + 2 * Real.cos θ) / 3) * fourierMode uhat' θ j t) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    _ = (Complex.ofReal ((3 + 2 * Real.cos θ) / 3))⁻¹ *
          ((Complex.I * Complex.ofReal ((28 * Real.sin θ + Real.sin (2 * θ)) / (18 * h))) *
            fourierMode uhat θ j t) := by rw [hstencil]
    _ = (Complex.I *
          Complex.ofReal (((28 * Real.sin θ + Real.sin (2 * θ)) / (18 * h)) /
            ((3 + 2 * Real.cos θ) / 3))) * fourierMode uhat θ j t := by
          simp only [Complex.ofReal_div]
          ring
    _ = (Complex.I * Complex.ofReal (symbolQ θ / (6 * h))) * fourierMode uhat θ j t := by
          rw [hquot]

/-- Evaluation of the Compact6 second-derivative left-hand-side stencil on a discrete Fourier
mode $u''_j(t) = \widehat{u''}(t) e^{i j \theta}$. -/
theorem compact6SecondLhs_fourierMode (uhat'' : ℝ → ℂ) (θ : ℝ) (j : ℤ) (t : ℝ) :
    (2 / 11 : ℂ) * fourierMode uhat'' θ (j - 1) t + fourierMode uhat'' θ j t +
        (2 / 11 : ℂ) * fourierMode uhat'' θ (j + 1) t =
      Complex.ofReal ((11 + 4 * Real.cos θ) / 11) * fourierMode uhat'' θ j t := by
  have hm1 : fourierMode uhat'' θ (j - 1) t =
      Complex.exp (-(Complex.I * (θ : ℂ))) * fourierMode uhat'' θ j t := by
    simpa [sub_eq_add_neg] using fourierMode_shift uhat'' θ j (-1) t
  have hp1 : fourierMode uhat'' θ (j + 1) t =
      Complex.exp (Complex.I * (θ : ℂ)) * fourierMode uhat'' θ j t := by
    simpa using fourierMode_shift uhat'' θ j 1 t
  rw [hm1, hp1]
  have hcomb :
      (2 / 11 : ℂ) * (Complex.exp (-(Complex.I * (θ : ℂ))) * fourierMode uhat'' θ j t) +
        fourierMode uhat'' θ j t +
        (2 / 11 : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * fourierMode uhat'' θ j t) =
      (1 + (2 / 11 : ℂ) *
        (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))))) *
        fourierMode uhat'' θ j t := by ring
  rw [hcomb, exp_I_mul_add_neg]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Evaluation of the Compact6 second-derivative right-hand-side stencil on a discrete Fourier
mode $u_j(t) = \hat{u}(t) e^{i j \theta}$. -/
theorem compact6SecondRhs_fourierMode (uhat : ℝ → ℂ) (θ h : ℝ) (j : ℤ) (t : ℝ) :
    (1 / (h : ℂ) ^ 2) * ((3 / 44 : ℂ) * fourierMode uhat θ (j - 2) t +
        (12 / 11 : ℂ) * fourierMode uhat θ (j - 1) t -
        (51 / 22 : ℂ) * fourierMode uhat θ j t +
        (12 / 11 : ℂ) * fourierMode uhat θ (j + 1) t +
        (3 / 44 : ℂ) * fourierMode uhat θ (j + 2) t) =
      Complex.ofReal ((48 * Real.cos θ + 3 * Real.cos (2 * θ) - 51) / (22 * h ^ 2)) *
        fourierMode uhat θ j t := by
  have hm2 : fourierMode uhat θ (j - 2) t =
      Complex.exp (-(Complex.I * ((2 * θ : ℝ) : ℂ))) * fourierMode uhat θ j t := by
    simpa [sub_eq_add_neg] using fourierMode_shift_ofNat uhat θ j (-2) t
  have hm1 : fourierMode uhat θ (j - 1) t =
      Complex.exp (-(Complex.I * (θ : ℂ))) * fourierMode uhat θ j t := by
    simpa [sub_eq_add_neg] using fourierMode_shift uhat θ j (-1) t
  have hp1 : fourierMode uhat θ (j + 1) t =
      Complex.exp (Complex.I * (θ : ℂ)) * fourierMode uhat θ j t := by
    simpa using fourierMode_shift uhat θ j 1 t
  have hp2 : fourierMode uhat θ (j + 2) t =
      Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) * fourierMode uhat θ j t := by
    simpa using fourierMode_shift_ofNat uhat θ j 2 t
  rw [hm2, hm1, hp1, hp2]
  have hcomb :
      (1 / (h : ℂ) ^ 2) *
        ((3 / 44 : ℂ) * (Complex.exp (-(Complex.I * ((2 * θ : ℝ) : ℂ))) *
            fourierMode uhat θ j t) +
          (12 / 11 : ℂ) * (Complex.exp (-(Complex.I * (θ : ℂ))) * fourierMode uhat θ j t) -
          (51 / 22 : ℂ) * fourierMode uhat θ j t +
          (12 / 11 : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * fourierMode uhat θ j t) +
          (3 / 44 : ℂ) * (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) *
            fourierMode uhat θ j t)) =
      (1 / (h : ℂ) ^ 2) *
        ((12 / 11 : ℂ) *
            (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) +
          (3 / 44 : ℂ) *
            (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) +
              Complex.exp (-(Complex.I * ((2 * θ : ℝ) : ℂ)))) -
          (51 / 22 : ℂ)) *
        fourierMode uhat θ j t := by ring
  rw [hcomb, exp_I_mul_add_neg θ, exp_I_mul_add_neg (2 * θ)]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

/-- Substituting a discrete Fourier mode into the Compact6 second-derivative stencil gives
$\mathbf{u}''_j(t) = \frac{P(\theta)}{2 h^2} u_j(t)$. -/
theorem compact6Second_fourierMode (uhat uhat'' : ℝ → ℂ) {θ h : ℝ} (hh : h ≠ 0) (j : ℤ) (t : ℝ)
    (hstencil :
      (2 / 11 : ℂ) * fourierMode uhat'' θ (j - 1) t + fourierMode uhat'' θ j t +
          (2 / 11 : ℂ) * fourierMode uhat'' θ (j + 1) t =
        (1 / (h : ℂ) ^ 2) * ((3 / 44 : ℂ) * fourierMode uhat θ (j - 2) t +
          (12 / 11 : ℂ) * fourierMode uhat θ (j - 1) t -
          (51 / 22 : ℂ) * fourierMode uhat θ j t +
          (12 / 11 : ℂ) * fourierMode uhat θ (j + 1) t +
          (3 / 44 : ℂ) * fourierMode uhat θ (j + 2) t)) :
    fourierMode uhat'' θ j t =
      Complex.ofReal (symbolP θ / (2 * h ^ 2)) * fourierMode uhat θ j t := by
  rw [compact6SecondLhs_fourierMode, compact6SecondRhs_fourierMode] at hstencil
  have hden_ne : (11 + 4 * Real.cos θ) / 11 ≠ 0 := by linarith [pos_eleven_add_four_cos θ]
  have hc_ne : Complex.ofReal ((11 + 4 * Real.cos θ) / 11) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_ne
  have hquot :
      ((48 * Real.cos θ + 3 * Real.cos (2 * θ) - 51) / (22 * h ^ 2)) /
          ((11 + 4 * Real.cos θ) / 11) =
        symbolP θ / (2 * h ^ 2) := by
    rw [symbolP_def]
    field_simp [hh, (pos_eleven_add_four_cos θ).ne']
    ring
  calc
    fourierMode uhat'' θ j t
      = (Complex.ofReal ((11 + 4 * Real.cos θ) / 11))⁻¹ *
          (Complex.ofReal ((11 + 4 * Real.cos θ) / 11) * fourierMode uhat'' θ j t) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    _ = (Complex.ofReal ((11 + 4 * Real.cos θ) / 11))⁻¹ *
          (Complex.ofReal ((48 * Real.cos θ + 3 * Real.cos (2 * θ) - 51) / (22 * h ^ 2)) *
            fourierMode uhat θ j t) := by rw [hstencil]
    _ = Complex.ofReal (((48 * Real.cos θ + 3 * Real.cos (2 * θ) - 51) / (22 * h ^ 2)) /
          ((11 + 4 * Real.cos θ) / 11)) * fourierMode uhat θ j t := by
          simp only [Complex.ofReal_div]
          ring
    _ = Complex.ofReal (symbolP θ / (2 * h ^ 2)) * fourierMode uhat θ j t := by
          rw [hquot]

private lemma spatial_wave_node (w : ℝ → ℂ) (a θ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (j k : ℤ) (t : ℝ) :
    w t * Complex.exp (Complex.I * (((a + j * h + k * h - a) / h : ℝ) : ℂ) * (θ : ℂ)) =
      fourierMode w θ (j + k) t := by
  have hdiv : (a + j * h + k * h - a) / h = ((j + k : ℤ) : ℝ) := by
    push_cast
    field_simp [hh]
    ring
  rw [hdiv, fourierMode_def]
  simp

/-- Compatibility of the real-valued `compact6FirstLhs` and `compact6FirstRhs` stencils with a
complex spatial Fourier wave $x \mapsto \hat{u}(t) e^{i (x - a) \theta / h}$ along grid nodes. -/
theorem compact6First_real_wave_eq_iff (uhat uhat' : ℝ → ℂ) (a θ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (j : ℤ) (t : ℝ) :
    (compact6FirstLhs (fun x ↦ (uhat' t * Complex.exp (Complex.I * ((x - a) / h : ℝ) * θ)).re)
        (a + j * h) h =
      compact6FirstRhs (fun x ↦ (uhat t * Complex.exp (Complex.I * ((x - a) / h : ℝ) * θ)).re)
        (a + j * h) h ∧
    compact6FirstLhs (fun x ↦ (uhat' t * Complex.exp (Complex.I * ((x - a) / h : ℝ) * θ)).im)
        (a + j * h) h =
      compact6FirstRhs (fun x ↦ (uhat t * Complex.exp (Complex.I * ((x - a) / h : ℝ) * θ)).im)
        (a + j * h) h) ↔
    (1 / 3 : ℂ) * fourierMode uhat' θ (j - 1) t + fourierMode uhat' θ j t +
        (1 / 3 : ℂ) * fourierMode uhat' θ (j + 1) t =
      (1 / (h : ℂ)) * (-(1 / 36 : ℂ) * fourierMode uhat θ (j - 2) t -
        (7 / 9 : ℂ) * fourierMode uhat θ (j - 1) t +
        (7 / 9 : ℂ) * fourierMode uhat θ (j + 1) t +
        (1 / 36 : ℂ) * fourierMode uhat θ (j + 2) t) := by
  have h1 := spatial_wave_node uhat' a θ hh j (-1) t
  have h0 := spatial_wave_node uhat' a θ hh j 0 t
  have hp1 := spatial_wave_node uhat' a θ hh j 1 t
  have hm2 := spatial_wave_node uhat a θ hh j (-2) t
  have hm1 := spatial_wave_node uhat a θ hh j (-1) t
  have hq1 := spatial_wave_node uhat a θ hh j 1 t
  have hq2 := spatial_wave_node uhat a θ hh j 2 t
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, neg_mul, one_mul,
    zero_mul, add_zero, ← sub_eq_add_neg] at h1 h0 hp1 hm2 hm1 hq1 hq2
  rw [compact6FirstLhs_def, compact6FirstRhs_def, compact6FirstLhs_def, compact6FirstRhs_def]
  simp only [h1, h0, hp1, hm2, hm1, hq1, hq2]
  have hre_lhs :
      (1 / 3 : ℝ) * (fourierMode uhat' θ (j - 1) t).re + (fourierMode uhat' θ j t).re +
          (1 / 3 : ℝ) * (fourierMode uhat' θ (j + 1) t).re =
        ((1 / 3 : ℂ) * fourierMode uhat' θ (j - 1) t + fourierMode uhat' θ j t +
          (1 / 3 : ℂ) * fourierMode uhat' θ (j + 1) t).re := by
    simp only [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      Complex.add_re, Complex.re_ofReal_mul]
  have hre_rhs :
      (1 / h) * (-(1 / 36 : ℝ) * (fourierMode uhat θ (j - 2) t).re -
          (7 / 9 : ℝ) * (fourierMode uhat θ (j - 1) t).re +
          (7 / 9 : ℝ) * (fourierMode uhat θ (j + 1) t).re +
          (1 / 36 : ℝ) * (fourierMode uhat θ (j + 2) t).re) =
        ((1 / (h : ℂ)) * (-(1 / 36 : ℂ) * fourierMode uhat θ (j - 2) t -
          (7 / 9 : ℂ) * fourierMode uhat θ (j - 1) t +
          (7 / 9 : ℂ) * fourierMode uhat θ (j + 1) t +
          (1 / 36 : ℂ) * fourierMode uhat θ (j + 2) t)).re := by
    simp only [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_neg, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
  have him_lhs :
      (1 / 3 : ℝ) * (fourierMode uhat' θ (j - 1) t).im + (fourierMode uhat' θ j t).im +
          (1 / 3 : ℝ) * (fourierMode uhat' θ (j + 1) t).im =
        ((1 / 3 : ℂ) * fourierMode uhat' θ (j - 1) t + fourierMode uhat' θ j t +
          (1 / 3 : ℂ) * fourierMode uhat' θ (j + 1) t).im := by
    simp only [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      Complex.add_im, Complex.im_ofReal_mul]
  have him_rhs :
      (1 / h) * (-(1 / 36 : ℝ) * (fourierMode uhat θ (j - 2) t).im -
          (7 / 9 : ℝ) * (fourierMode uhat θ (j - 1) t).im +
          (7 / 9 : ℝ) * (fourierMode uhat θ (j + 1) t).im +
          (1 / 36 : ℝ) * (fourierMode uhat θ (j + 2) t).im) =
        ((1 / (h : ℂ)) * (-(1 / 36 : ℂ) * fourierMode uhat θ (j - 2) t -
          (7 / 9 : ℂ) * fourierMode uhat θ (j - 1) t +
          (7 / 9 : ℂ) * fourierMode uhat θ (j + 1) t +
          (1 / 36 : ℂ) * fourierMode uhat θ (j + 2) t)).im := by
    simp only [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_neg, Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul]
  rw [hre_lhs, hre_rhs, him_lhs, him_rhs, ← Complex.ext_iff]

/-- Compatibility of the real-valued `compact6SecondLhs` and `compact6SecondRhs` stencils with a
complex spatial Fourier wave $x \mapsto \hat{u}(t) e^{i (x - a) \theta / h}$ along grid nodes. -/
theorem compact6Second_real_wave_eq_iff (uhat uhat'' : ℝ → ℂ) (a θ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (j : ℤ) (t : ℝ) :
    (compact6SecondLhs (fun x ↦ (uhat'' t * Complex.exp (Complex.I * ((x - a) / h : ℝ) * θ)).re)
        (a + j * h) h =
      compact6SecondRhs (fun x ↦ (uhat t * Complex.exp (Complex.I * ((x - a) / h : ℝ) * θ)).re)
        (a + j * h) h ∧
    compact6SecondLhs (fun x ↦ (uhat'' t * Complex.exp (Complex.I * ((x - a) / h : ℝ) * θ)).im)
        (a + j * h) h =
      compact6SecondRhs (fun x ↦ (uhat t * Complex.exp (Complex.I * ((x - a) / h : ℝ) * θ)).im)
        (a + j * h) h) ↔
    (2 / 11 : ℂ) * fourierMode uhat'' θ (j - 1) t + fourierMode uhat'' θ j t +
        (2 / 11 : ℂ) * fourierMode uhat'' θ (j + 1) t =
      (1 / (h : ℂ) ^ 2) * ((3 / 44 : ℂ) * fourierMode uhat θ (j - 2) t +
        (12 / 11 : ℂ) * fourierMode uhat θ (j - 1) t -
        (51 / 22 : ℂ) * fourierMode uhat θ j t +
        (12 / 11 : ℂ) * fourierMode uhat θ (j + 1) t +
        (3 / 44 : ℂ) * fourierMode uhat θ (j + 2) t) := by
  have h1 := spatial_wave_node uhat'' a θ hh j (-1) t
  have h0 := spatial_wave_node uhat'' a θ hh j 0 t
  have hp1 := spatial_wave_node uhat'' a θ hh j 1 t
  have hm2 := spatial_wave_node uhat a θ hh j (-2) t
  have hm1 := spatial_wave_node uhat a θ hh j (-1) t
  have hq0 := spatial_wave_node uhat a θ hh j 0 t
  have hq1 := spatial_wave_node uhat a θ hh j 1 t
  have hq2 := spatial_wave_node uhat a θ hh j 2 t
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, neg_mul, one_mul,
    zero_mul, add_zero, ← sub_eq_add_neg] at h1 h0 hp1 hm2 hm1 hq0 hq1 hq2
  rw [compact6SecondLhs_def, compact6SecondRhs_def, compact6SecondLhs_def, compact6SecondRhs_def]
  simp only [h1, h0, hp1, hm2, hm1, hq0, hq1, hq2]
  have hre_lhs :
      (2 / 11 : ℝ) * (fourierMode uhat'' θ (j - 1) t).re + (fourierMode uhat'' θ j t).re +
          (2 / 11 : ℝ) * (fourierMode uhat'' θ (j + 1) t).re =
        ((2 / 11 : ℂ) * fourierMode uhat'' θ (j - 1) t + fourierMode uhat'' θ j t +
          (2 / 11 : ℂ) * fourierMode uhat'' θ (j + 1) t).re := by
    simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.add_re,
      Complex.re_ofReal_mul]
  have hre_rhs :
      (1 / h ^ 2) * ((3 / 44 : ℝ) * (fourierMode uhat θ (j - 2) t).re +
          (12 / 11 : ℝ) * (fourierMode uhat θ (j - 1) t).re -
          (51 / 22 : ℝ) * (fourierMode uhat θ j t).re +
          (12 / 11 : ℝ) * (fourierMode uhat θ (j + 1) t).re +
          (3 / 44 : ℝ) * (fourierMode uhat θ (j + 2) t).re) =
        ((1 / (h : ℂ) ^ 2) * ((3 / 44 : ℂ) * fourierMode uhat θ (j - 2) t +
          (12 / 11 : ℂ) * fourierMode uhat θ (j - 1) t -
          (51 / 22 : ℂ) * fourierMode uhat θ j t +
          (12 / 11 : ℂ) * fourierMode uhat θ (j + 1) t +
          (3 / 44 : ℂ) * fourierMode uhat θ (j + 2) t)).re := by
    simp only [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
  have him_lhs :
      (2 / 11 : ℝ) * (fourierMode uhat'' θ (j - 1) t).im + (fourierMode uhat'' θ j t).im +
          (2 / 11 : ℝ) * (fourierMode uhat'' θ (j + 1) t).im =
        ((2 / 11 : ℂ) * fourierMode uhat'' θ (j - 1) t + fourierMode uhat'' θ j t +
          (2 / 11 : ℂ) * fourierMode uhat'' θ (j + 1) t).im := by
    simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.add_im,
      Complex.im_ofReal_mul]
  have him_rhs :
      (1 / h ^ 2) * ((3 / 44 : ℝ) * (fourierMode uhat θ (j - 2) t).im +
          (12 / 11 : ℝ) * (fourierMode uhat θ (j - 1) t).im -
          (51 / 22 : ℝ) * (fourierMode uhat θ j t).im +
          (12 / 11 : ℝ) * (fourierMode uhat θ (j + 1) t).im +
          (3 / 44 : ℝ) * (fourierMode uhat θ (j + 2) t).im) =
        ((1 / (h : ℂ) ^ 2) * ((3 / 44 : ℂ) * fourierMode uhat θ (j - 2) t +
          (12 / 11 : ℂ) * fourierMode uhat θ (j - 1) t -
          (51 / 22 : ℂ) * fourierMode uhat θ j t +
          (12 / 11 : ℂ) * fourierMode uhat θ (j + 1) t +
          (3 / 44 : ℂ) * fourierMode uhat θ (j + 2) t)).im := by
    simp only [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul]
  rw [hre_lhs, hre_rhs, him_lhs, him_rhs, ← Complex.ext_iff]

/-- Semi-discrete modal ODE $\frac{d u_j}{dt} = \mathcal{C}(\theta) u_j$ obtained when a
differentiable discrete Fourier mode $u_j(t) = \hat{u}(t) e^{i j \theta}$ satisfies the
Compact6 spatial discretization of the linear Sobolev-type equation
$u_t + \alpha u_x - \gamma u_{xx} - \delta u_{xxt} = 0$. -/
theorem linearSobolev_fourierMode_ode (α γ δ θ : ℝ) {h : ℝ} (hh : h ≠ 0) (hδ : 0 ≤ δ)
    (uhat uhat' uhat'' : ℝ → ℂ) {dudt : ℂ} (j : ℤ) (t : ℝ)
    (hderiv : HasDerivAt uhat dudt t)
    (hfirst :
      (1 / 3 : ℂ) * fourierMode uhat' θ (j - 1) t + fourierMode uhat' θ j t +
          (1 / 3 : ℂ) * fourierMode uhat' θ (j + 1) t =
        (1 / (h : ℂ)) * (-(1 / 36 : ℂ) * fourierMode uhat θ (j - 2) t -
          (7 / 9 : ℂ) * fourierMode uhat θ (j - 1) t +
          (7 / 9 : ℂ) * fourierMode uhat θ (j + 1) t +
          (1 / 36 : ℂ) * fourierMode uhat θ (j + 2) t))
    (hsecond :
      (2 / 11 : ℂ) * fourierMode uhat'' θ (j - 1) t + fourierMode uhat'' θ j t +
          (2 / 11 : ℂ) * fourierMode uhat'' θ (j + 1) t =
        (1 / (h : ℂ) ^ 2) * ((3 / 44 : ℂ) * fourierMode uhat θ (j - 2) t +
          (12 / 11 : ℂ) * fourierMode uhat θ (j - 1) t -
          (51 / 22 : ℂ) * fourierMode uhat θ j t +
          (12 / 11 : ℂ) * fourierMode uhat θ (j + 1) t +
          (3 / 44 : ℂ) * fourierMode uhat θ (j + 2) t))
    (hpde_re :
      linearSobolevResidual α γ δ
        (fun _ s ↦ (fourierMode (fun _ ↦ dudt) θ j s).re)
        (fun _ s ↦ (fourierMode uhat' θ j s).re)
        (fun _ s ↦ (fourierMode uhat'' θ j s).re)
        (fun _ s ↦ (Complex.ofReal (symbolP θ / (2 * h ^ 2)) *
          fourierMode (fun _ ↦ dudt) θ j s).re) 0 t = 0)
    (hpde_im :
      linearSobolevResidual α γ δ
        (fun _ s ↦ (fourierMode (fun _ ↦ dudt) θ j s).im)
        (fun _ s ↦ (fourierMode uhat' θ j s).im)
        (fun _ s ↦ (fourierMode uhat'' θ j s).im)
        (fun _ s ↦ (Complex.ofReal (symbolP θ / (2 * h ^ 2)) *
          fourierMode (fun _ ↦ dudt) θ j s).im) 0 t = 0) :
    HasDerivAt (fun s ↦ fourierMode uhat θ j s)
      (amplificationFactor α γ δ h θ * fourierMode uhat θ j t) t := by
  have h1 := compact6First_fourierMode uhat uhat' hh j t hfirst
  have h2 := compact6Second_fourierMode uhat uhat'' hh j t hsecond
  rw [linearSobolevResidual_def] at hpde_re hpde_im
  have hpde_c :
      fourierMode (fun _ ↦ dudt) θ j t + (α : ℂ) * fourierMode uhat' θ j t -
        (γ : ℂ) * fourierMode uhat'' θ j t -
        (δ : ℂ) * (Complex.ofReal (symbolP θ / (2 * h ^ 2)) *
          fourierMode (fun _ ↦ dudt) θ j t) = 0 := by
    apply Complex.ext
    · simpa [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] using hpde_re
    · simpa [Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul] using hpde_im
  rw [h1, h2] at hpde_c
  have hden_pos : 0 < 1 - δ * symbolP θ / (2 * h ^ 2) := pos_one_sub_scaled_symbolP hδ θ
  have hden_c : Complex.ofReal (1 - δ * symbolP θ / (2 * h ^ 2)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have halg :
      Complex.ofReal (1 - δ * symbolP θ / (2 * h ^ 2)) * fourierMode (fun _ ↦ dudt) θ j t =
        (Complex.ofReal (γ * symbolP θ / (2 * h ^ 2)) -
          Complex.I * Complex.ofReal (α * symbolQ θ / (6 * h))) *
          fourierMode uhat θ j t := by
    have hmul_eq :
        Complex.ofReal (1 - δ * symbolP θ / (2 * h ^ 2)) * fourierMode (fun _ ↦ dudt) θ j t -
          (Complex.ofReal (γ * symbolP θ / (2 * h ^ 2)) -
            Complex.I * Complex.ofReal (α * symbolQ θ / (6 * h))) *
            fourierMode uhat θ j t =
        fourierMode (fun _ ↦ dudt) θ j t +
          (α : ℂ) * (Complex.I * Complex.ofReal (symbolQ θ / (6 * h)) *
            fourierMode uhat θ j t) -
          (γ : ℂ) * (Complex.ofReal (symbolP θ / (2 * h ^ 2)) * fourierMode uhat θ j t) -
          (δ : ℂ) * (Complex.ofReal (symbolP θ / (2 * h ^ 2)) *
            fourierMode (fun _ ↦ dudt) θ j t) := by
      have hc1 : (δ : ℂ) * Complex.ofReal (symbolP θ / (2 * h ^ 2)) =
          Complex.ofReal (δ * symbolP θ / (2 * h ^ 2)) := by
        rw [← Complex.ofReal_mul]
        congr 1
        ring
      have hc2 : (γ : ℂ) * Complex.ofReal (symbolP θ / (2 * h ^ 2)) =
          Complex.ofReal (γ * symbolP θ / (2 * h ^ 2)) := by
        rw [← Complex.ofReal_mul]
        congr 1
        ring
      have hc3 : (α : ℂ) * Complex.ofReal (symbolQ θ / (6 * h)) =
          Complex.ofReal (α * symbolQ θ / (6 * h)) := by
        rw [← Complex.ofReal_mul]
        congr 1
        ring
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      calc
        ((1 : ℂ) - Complex.ofReal (δ * symbolP θ / (2 * h ^ 2))) *
              fourierMode (fun _ ↦ dudt) θ j t -
            (Complex.ofReal (γ * symbolP θ / (2 * h ^ 2)) -
              Complex.I * Complex.ofReal (α * symbolQ θ / (6 * h))) *
              fourierMode uhat θ j t
          = fourierMode (fun _ ↦ dudt) θ j t +
              Complex.I * Complex.ofReal (α * symbolQ θ / (6 * h)) * fourierMode uhat θ j t -
              Complex.ofReal (γ * symbolP θ / (2 * h ^ 2)) * fourierMode uhat θ j t -
              Complex.ofReal (δ * symbolP θ / (2 * h ^ 2)) *
                fourierMode (fun _ ↦ dudt) θ j t := by ring
        _ = fourierMode (fun _ ↦ dudt) θ j t +
              (α : ℂ) * (Complex.I * Complex.ofReal (symbolQ θ / (6 * h)) *
                fourierMode uhat θ j t) -
              (γ : ℂ) * (Complex.ofReal (symbolP θ / (2 * h ^ 2)) * fourierMode uhat θ j t) -
              (δ : ℂ) * (Complex.ofReal (symbolP θ / (2 * h ^ 2)) *
                fourierMode (fun _ ↦ dudt) θ j t) := by
            rw [← hc1, ← hc2, ← hc3]
            ring
    exact sub_eq_zero.mp (hmul_eq.trans hpde_c)
  have hdudt_mode :
      fourierMode (fun _ ↦ dudt) θ j t =
        amplificationFactor α γ δ h θ * fourierMode uhat θ j t := by
    rw [amplificationFactor_def]
    calc
      fourierMode (fun _ ↦ dudt) θ j t
        = (Complex.ofReal (1 - δ * symbolP θ / (2 * h ^ 2)))⁻¹ *
            (Complex.ofReal (1 - δ * symbolP θ / (2 * h ^ 2)) *
              fourierMode (fun _ ↦ dudt) θ j t) := by
            rw [← mul_assoc, inv_mul_cancel₀ hden_c, one_mul]
      _ = (Complex.ofReal (1 - δ * symbolP θ / (2 * h ^ 2)))⁻¹ *
            ((Complex.ofReal (γ * symbolP θ / (2 * h ^ 2)) -
              Complex.I * Complex.ofReal (α * symbolQ θ / (6 * h))) *
              fourierMode uhat θ j t) := by rw [halg]
      _ = ((Complex.ofReal (γ * symbolP θ / (2 * h ^ 2)) -
              Complex.I * Complex.ofReal (α * symbolQ θ / (6 * h))) /
            Complex.ofReal (1 - δ * symbolP θ / (2 * h ^ 2))) *
            fourierMode uhat θ j t := by ring
  have hmode_deriv :
      HasDerivAt (fun s ↦ fourierMode uhat θ j s) (fourierMode (fun _ ↦ dudt) θ j t) t := by
    simpa only [fourierMode_def] using
      hderiv.mul_const (Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)))
  rwa [hdudt_mode] at hmode_deriv

/-! ### Amplification Factor $\mathcal{C}(\theta)$ and Semi-Discrete Decay Estimate -/

/-- Real part of the semi-discrete amplification factor $\mathcal{C}(\theta)$. -/
theorem amplificationFactor_re (α γ δ h θ : ℝ) :
    (amplificationFactor α γ δ h θ).re =
      (γ * symbolP θ / (2 * h ^ 2)) / (1 - δ * symbolP θ / (2 * h ^ 2)) := by
  rw [amplificationFactor_def, Complex.div_ofReal_re]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, mul_zero]

/-- Imaginary part of the semi-discrete amplification factor $\mathcal{C}(\theta)$. -/
theorem amplificationFactor_im (α γ δ h θ : ℝ) :
    (amplificationFactor α γ δ h θ).im =
      -(α * symbolQ θ / (6 * h)) / (1 - δ * symbolP θ / (2 * h ^ 2)) := by
  rw [amplificationFactor_def, Complex.div_ofReal_im]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub]

/-- Nonpositivity $\mathfrak{Re}(\mathcal{C}(\theta)) \le 0$ of the semi-discrete amplification
factor for dissipative/dispersive parameters $\gamma \ge 0$, $\delta \ge 0$, $h > 0$. -/
theorem amplificationFactor_re_nonpos {γ δ h : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hh : 0 < h)
    (α θ : ℝ) :
    (amplificationFactor α γ δ h θ).re ≤ 0 := by
  rw [amplificationFactor_re]
  have hp : symbolP θ ≤ 0 := symbolP_nonpos θ
  have hh2 : 0 < 2 * h ^ 2 := by positivity
  have hnum : γ * symbolP θ / (2 * h ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγ hp) hh2.le
  have hden : 0 < 1 - δ * symbolP θ / (2 * h ^ 2) := pos_one_sub_scaled_symbolP hδ θ
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

/-- Exact exponential solution $u_j(t) = e^{c t} u_0(j)$ and modulus identity
$\|u_j(t)\| = e^{\mathfrak{Re}(c) t} \|u_0(j)\|$ for the linear modal ODE $u_j'(t) = c u_j(t)$. -/
theorem semiDiscrete_solution_eq {ι : Type*} (u : ι → ℝ → ℂ) (u₀ : ι → ℂ) (c : ℂ) (j : ι)
    (hu : ∀ t : ℝ, HasDerivAt (u j) (c * u j t) t) (hu0 : u j 0 = u₀ j) (t : ℝ) :
    u j t = Complex.exp (c * (t : ℂ)) * u₀ j ∧
      ‖u j t‖ = Real.exp (c.re * t) * ‖u₀ j‖ := by
  let g : ℝ → ℂ := fun s ↦ u j s * Complex.exp (-c * (s : ℂ))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ ↦ (-c) * (r : ℂ)) (-c) s := by
      simpa using (hasDerivAt_id s).ofReal_comp.const_mul (-c)
    have h2 : HasDerivAt (fun r : ℝ ↦ Complex.exp (-c * (r : ℂ)))
        (Complex.exp (-c * (s : ℂ)) * (-c)) s := h1.cexp
    have h3 : HasDerivAt g
        ((c * u j s) * Complex.exp (-c * (s : ℂ)) +
          u j s * (Complex.exp (-c * (s : ℂ)) * (-c))) s := (hu s).mul h2
    have hzero :
        (c * u j s) * Complex.exp (-c * (s : ℂ)) +
          u j s * (Complex.exp (-c * (s : ℂ)) * (-c)) = 0 := by ring
    rwa [hzero] at h3
  have hg_diff : Differentiable ℝ g := fun s ↦ (hg_deriv s).differentiableAt
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero hg_diff (fun s ↦ (hg_deriv s).deriv) t 0
  have hgt : u j t * Complex.exp (-c * (t : ℂ)) = u₀ j := by
    simpa [g, hu0] using hg_const
  have hsol : u j t = Complex.exp (c * (t : ℂ)) * u₀ j := by
    calc
      u j t = (u j t * Complex.exp (-c * (t : ℂ))) * Complex.exp (c * (t : ℂ)) := by
        rw [mul_assoc, ← Complex.exp_add]
        simp
      _ = u₀ j * Complex.exp (c * (t : ℂ)) := by rw [hgt]
      _ = Complex.exp (c * (t : ℂ)) * u₀ j := by ring
  refine ⟨hsol, ?_⟩
  rw [hsol, norm_mul, Complex.norm_exp]
  simp

/-- Semi-discrete $\ell^\infty$ exponential decay estimate
$\|u(t)\|_\infty \le e^{\mathfrak{Re}(\mathcal{C}(\theta)) t} \|u_0\|_\infty$ for the modal
system $u_j'(t) = \mathcal{C}(\theta) u_j(t)$. -/
theorem semiDiscrete_decay_estimate {N : ℕ} (hN : 0 < N) (α γ δ h θ t : ℝ)
    (u : Fin N → ℝ → ℂ) (u₀ : Fin N → ℂ)
    (hu : ∀ j t, HasDerivAt (u j) (amplificationFactor α γ δ h θ * u j t) t)
    (hu0 : ∀ j, u j 0 = u₀ j) :
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖u j t‖) ≤
      Real.exp ((amplificationFactor α γ δ h θ).re * t) *
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖u₀ j‖) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [Finset.sup'_le_iff]
  intro j _
  have hnorm : ‖u j t‖ = Real.exp ((amplificationFactor α γ δ h θ).re * t) * ‖u₀ j‖ :=
    (semiDiscrete_solution_eq u u₀ (amplificationFactor α γ δ h θ) j (hu j) (hu0 j) t).2
  rw [hnorm]
  have hle : ‖u₀ j‖ ≤ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖u₀ k‖ :=
    Finset.le_sup' (fun k ↦ ‖u₀ k‖) (Finset.mem_univ j)
  gcongr

/-! ### Forward-Euler Amplification Factor $\mathcal{L}(\theta)$ and Stability Bounds -/

/-- Forward-Euler relation $\mathcal{L}(\theta) = 1 + \tau \mathcal{C}(\theta)$ between the
fully discrete and semi-discrete amplification factors. -/
theorem discreteAmplification_eq_one_add (α γ δ h τ θ : ℝ)
    (hD : 1 - δ * symbolP θ / (2 * h ^ 2) ≠ 0) :
    discreteAmplification α γ δ h τ θ = 1 + (τ : ℂ) * amplificationFactor α γ δ h θ := by
  let D : ℝ := 1 - δ * symbolP θ / (2 * h ^ 2)
  have hDc : Complex.ofReal D ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  have hnum :
      Complex.ofReal (1 + (γ * τ - δ) * symbolP θ / (2 * h ^ 2)) -
        Complex.I * Complex.ofReal (α * τ * symbolQ θ / (6 * h)) =
      Complex.ofReal D +
        (τ : ℂ) * (Complex.ofReal (γ * symbolP θ / (2 * h ^ 2)) -
          Complex.I * Complex.ofReal (α * symbolQ θ / (6 * h))) := by
    have hre : 1 + (γ * τ - δ) * symbolP θ / (2 * h ^ 2) =
        D + τ * (γ * symbolP θ / (2 * h ^ 2)) := by
      dsimp [D]
      ring
    have him : α * τ * symbolQ θ / (6 * h) = τ * (α * symbolQ θ / (6 * h)) := by ring
    rw [hre, him, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  rw [discreteAmplification_def, amplificationFactor_def]
  change (Complex.ofReal (1 + (γ * τ - δ) * symbolP θ / (2 * h ^ 2)) -
      Complex.I * Complex.ofReal (α * τ * symbolQ θ / (6 * h))) / Complex.ofReal D =
    1 + (τ : ℂ) * ((Complex.ofReal (γ * symbolP θ / (2 * h ^ 2)) -
      Complex.I * Complex.ofReal (α * symbolQ θ / (6 * h))) / Complex.ofReal D)
  rw [hnum, add_div, div_self hDc, mul_div_assoc']

private lemma normSq_ofReal_sub_I_mul_ofReal (a b : ℝ) :
    Complex.normSq (Complex.ofReal a - Complex.I * Complex.ofReal b) = a ^ 2 + b ^ 2 := by
  simp [Complex.normSq_apply, ← sq]

/-- Exact formula for $|\mathcal{L}(\theta)|^2$ (`Complex.normSq`). -/
theorem normSq_discreteAmplification (α γ δ h τ θ : ℝ) :
    Complex.normSq (discreteAmplification α γ δ h τ θ) =
      ((1 + (γ * τ - δ) * symbolP θ / (2 * h ^ 2)) ^ 2 +
        (α * τ * symbolQ θ / (6 * h)) ^ 2) /
        (1 - δ * symbolP θ / (2 * h ^ 2)) ^ 2 := by
  rw [discreteAmplification_def, Complex.normSq_div, Complex.normSq_ofReal,
    normSq_ofReal_sub_I_mul_ofReal, ← sq]

private lemma normSq_discreteAmplification_sub_one (α γ δ h τ θ : ℝ)
    (hD : 1 - δ * symbolP θ / (2 * h ^ 2) ≠ 0) :
    Complex.normSq (discreteAmplification α γ δ h τ θ) - 1 =
      (γ ^ 2 * τ ^ 2 * symbolP θ ^ 2 / (4 * h ^ 4) +
        2 * (1 - δ * symbolP θ / (2 * h ^ 2)) * (γ * τ * symbolP θ / (2 * h ^ 2)) +
        α ^ 2 * τ ^ 2 * symbolQ θ ^ 2 / (36 * h ^ 2)) /
        (1 - δ * symbolP θ / (2 * h ^ 2)) ^ 2 := by
  rw [normSq_discreteAmplification, div_sub_one (pow_ne_zero 2 hD)]
  congr 1
  ring

/-- Forward-Euler von Neumann stability bound $|\mathcal{L}(\theta)|^2 \le 1 + 2 C \tau$ and
$|\mathcal{L}(\theta)| \le 1 + C \tau$ under the time-step restriction of the Compact6 scheme. -/
theorem compact6_forwardEuler_stability {α γ δ h τ θ C : ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (hτ : 0 < τ) (hC : 0 < C)
    (hden : 0 < γ ^ 2 * symbolP θ ^ 2 / (4 * h ^ 4) + α ^ 2 * symbolQ θ ^ 2 / (36 * h ^ 2))
    (hdt :
      τ ≤ 2 * (1 - δ * symbolP θ / (2 * h ^ 2)) *
            (C - C * δ * symbolP θ / (2 * h ^ 2) - γ * symbolP θ / (2 * h ^ 2)) /
          (γ ^ 2 * symbolP θ ^ 2 / (4 * h ^ 4) + α ^ 2 * symbolQ θ ^ 2 / (36 * h ^ 2))) :
    Complex.normSq (discreteAmplification α γ δ h τ θ) ≤ 1 + 2 * C * τ ∧
      ‖discreteAmplification α γ δ h τ θ‖ ≤ 1 + C * τ := by
  have hh_ne : h ≠ 0 := hh.ne'
  have hD_pos : 0 < 1 - δ * symbolP θ / (2 * h ^ 2) := pos_one_sub_scaled_symbolP hδ θ
  have hD2_pos : 0 < (1 - δ * symbolP θ / (2 * h ^ 2)) ^ 2 := sq_pos_of_pos hD_pos
  have hmul1 :
      τ * (γ ^ 2 * symbolP θ ^ 2 / (4 * h ^ 4) + α ^ 2 * symbolQ θ ^ 2 / (36 * h ^ 2)) ≤
        2 * (1 - δ * symbolP θ / (2 * h ^ 2)) *
          (C - C * δ * symbolP θ / (2 * h ^ 2) - γ * symbolP θ / (2 * h ^ 2)) :=
    (le_div_iff₀ hden).mp hdt
  have hmul2 :
      τ * (τ * (γ ^ 2 * symbolP θ ^ 2 / (4 * h ^ 4) + α ^ 2 * symbolQ θ ^ 2 / (36 * h ^ 2))) ≤
        τ * (2 * (1 - δ * symbolP θ / (2 * h ^ 2)) *
          (C - C * δ * symbolP θ / (2 * h ^ 2) - γ * symbolP θ / (2 * h ^ 2))) :=
    mul_le_mul_of_nonneg_left hmul1 hτ.le
  have hlhs_eq :
      γ ^ 2 * τ ^ 2 * symbolP θ ^ 2 / (4 * h ^ 4) + α ^ 2 * τ ^ 2 * symbolQ θ ^ 2 / (36 * h ^ 2) =
        τ * (τ * (γ ^ 2 * symbolP θ ^ 2 / (4 * h ^ 4) +
          α ^ 2 * symbolQ θ ^ 2 / (36 * h ^ 2))) := by
    field_simp [hh_ne]
  have hrhs_eq :
      2 * C * τ * (1 - δ * symbolP θ / (2 * h ^ 2)) ^ 2 -
          2 * (1 - δ * symbolP θ / (2 * h ^ 2)) * (γ * τ * symbolP θ / (2 * h ^ 2)) =
        τ * (2 * (1 - δ * symbolP θ / (2 * h ^ 2)) *
          (C - C * δ * symbolP θ / (2 * h ^ 2) - γ * symbolP θ / (2 * h ^ 2))) := by
    ring
  have hnum_le :
      γ ^ 2 * τ ^ 2 * symbolP θ ^ 2 / (4 * h ^ 4) +
        2 * (1 - δ * symbolP θ / (2 * h ^ 2)) * (γ * τ * symbolP θ / (2 * h ^ 2)) +
        α ^ 2 * τ ^ 2 * symbolQ θ ^ 2 / (36 * h ^ 2) ≤
      2 * C * τ * (1 - δ * symbolP θ / (2 * h ^ 2)) ^ 2 := by
    linarith
  have hsub_le : Complex.normSq (discreteAmplification α γ δ h τ θ) - 1 ≤ 2 * C * τ := by
    rw [normSq_discreteAmplification_sub_one α γ δ h τ θ hD_pos.ne', div_le_iff₀ hD2_pos]
    exact hnum_le
  have hnormSq : Complex.normSq (discreteAmplification α γ δ h τ θ) ≤ 1 + 2 * C * τ := by
    linarith
  refine ⟨hnormSq, ?_⟩
  have hsq : ‖discreteAmplification α γ δ h τ θ‖ ^ 2 ≤ (1 + C * τ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hct : 0 ≤ (C * τ) ^ 2 := sq_nonneg (C * τ)
    linarith
  have hrhs : 0 ≤ 1 + C * τ := by positivity
  nlinarith [norm_nonneg (discreteAmplification α γ δ h τ θ)]

/-- Exact advection-free ($\alpha = 0, \gamma = 1, \delta = 1$) von Neumann stability
criterion $\forall \theta,\ |\mathcal{L}(\theta)| \le 1 \iff \tau \le 2(1 + 7 h^2 / 48)$. -/
theorem advectionFree_stability_iff {h τ : ℝ} (hh : 0 < h) (hτ : 0 ≤ τ) :
    (∀ θ : ℝ, ‖discreteAmplification 0 1 1 h τ θ‖ ≤ 1) ↔
      τ ≤ 2 * (1 + 7 * h ^ 2 / 48) := by
  have hmode_iff : ∀ θ : ℝ,
      ‖discreteAmplification 0 1 1 h τ θ‖ ≤ 1 ↔ (τ - 2) * (-symbolP θ) ≤ 4 * h ^ 2 := by
    intro θ
    have hp_nonpos : symbolP θ ≤ 0 := symbolP_nonpos θ
    have hp_nonneg : 0 ≤ -symbolP θ := neg_nonneg.mpr hp_nonpos
    have hden_pos : 0 < 1 - 1 * symbolP θ / (2 * h ^ 2) :=
      pos_one_sub_scaled_symbolP zero_le_one θ
    have hL :
        discreteAmplification 0 1 1 h τ θ =
          Complex.ofReal
            ((1 + (1 * τ - 1) * symbolP θ / (2 * h ^ 2)) /
              (1 - 1 * symbolP θ / (2 * h ^ 2))) := by
      rw [discreteAmplification_def]
      simp [Complex.ofReal_div]
    rw [hL, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos,
      div_le_one hden_pos, abs_le]
    have hh2 : 0 < 2 * h ^ 2 := by positivity
    constructor
    · intro ⟨hlo, _⟩
      have hmul :
          (2 * h ^ 2) * -(1 - 1 * symbolP θ / (2 * h ^ 2)) ≤
            (2 * h ^ 2) * (1 + (1 * τ - 1) * symbolP θ / (2 * h ^ 2)) :=
        mul_le_mul_of_nonneg_left hlo hh2.le
      field_simp [hh2.ne'] at hmul
      linarith
    · intro hbound
      refine ⟨?_, ?_⟩
      · have hmul :
            (2 * h ^ 2) * -(1 - 1 * symbolP θ / (2 * h ^ 2)) ≤
              (2 * h ^ 2) * (1 + (1 * τ - 1) * symbolP θ / (2 * h ^ 2)) := by
          field_simp [hh2.ne']
          linarith
        exact le_of_mul_le_mul_left hmul hh2
      · have hτp : 0 ≤ τ * (-symbolP θ) := mul_nonneg hτ hp_nonneg
        have hmul :
            (2 * h ^ 2) * (1 + (1 * τ - 1) * symbolP θ / (2 * h ^ 2)) ≤
              (2 * h ^ 2) * (1 - 1 * symbolP θ / (2 * h ^ 2)) := by
          field_simp [hh2.ne']
          linarith
        exact le_of_mul_le_mul_left hmul hh2
  simp_rw [hmode_iff]
  constructor
  · intro hforall
    have hpi := hforall Real.pi
    rw [symbolP_pi] at hpi
    linarith
  · intro hτ_bound θ
    have hp_nonneg : 0 ≤ -symbolP θ := neg_nonneg.mpr (symbolP_nonpos θ)
    have hp_le : -symbolP θ ≤ 96 / 7 := by linarith [symbolP_ge_neg_96_div_7 θ]
    have hτ2 : τ - 2 ≤ 7 * h ^ 2 / 24 := by linarith
    have hrhs_nonneg : 0 ≤ 7 * h ^ 2 / 24 := by positivity
    calc
      (τ - 2) * (-symbolP θ) ≤ (7 * h ^ 2 / 24) * (-symbolP θ) :=
        mul_le_mul_of_nonneg_right hτ2 hp_nonneg
      _ ≤ (7 * h ^ 2 / 24) * (96 / 7) :=
        mul_le_mul_of_nonneg_left hp_le hrhs_nonneg
      _ = 4 * h ^ 2 := by ring

/-! ### Unconditional Instability in the Pure Advection Limit ($\gamma = \delta = 0$) -/

/-- Exact squared modulus
$|\mathcal{L}(\theta)|^2 = 1 + \frac{\alpha^2 \tau^2}{36 h^2} Q(\theta)^2$ when
$\gamma = \delta = 0$. -/
theorem pureAdvection_normSq_discreteAmplification (α h τ θ : ℝ) :
    Complex.normSq (discreteAmplification α 0 0 h τ θ) =
      1 + α ^ 2 * τ ^ 2 / (36 * h ^ 2) * symbolQ θ ^ 2 := by
  rw [normSq_discreteAmplification]
  ring

/-- Unconditional von Neumann instability $|\mathcal{L}(\theta)|^2 > 1$ of the forward-Euler
Compact6 scheme in the pure advection case ($\gamma = \delta = 0$) whenever $\alpha \neq 0$,
$\tau \neq 0$, and $\sin\theta \neq 0$. -/
theorem pureAdvection_unconditional_instability {α h τ θ : ℝ}
    (hh : 0 < h) (hα : α ≠ 0) (hτ : τ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    1 < Complex.normSq (discreteAmplification α 0 0 h τ θ) := by
  rw [pureAdvection_normSq_discreteAmplification]
  have hQ : symbolQ θ ≠ 0 := mt (symbolQ_eq_zero_iff θ).mp hsin
  have hpos : 0 < α ^ 2 * τ ^ 2 / (36 * h ^ 2) * symbolQ θ ^ 2 := by positivity
  linarith

/-! ### Tangent Linearization of the Nonlinear Convective Flux -/

/-- Spatial derivative identity for the tangent linearization
$\partial_x \bigl(f(u) + \tau f'(u) v\bigr) =
f'(u) u_x + \tau \bigl(f'(u) v_x + f''(u) u_x v\bigr)$. -/
theorem nonlinear_flux_linearization {f u v : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (τ x : ℝ)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    deriv (fun y ↦ f (u y) + τ * (deriv f (u y) * v y)) x =
      deriv f (u x) * deriv u x +
        τ * (deriv f (u x) * deriv v x + iteratedDeriv 2 f (u x) * deriv u x * v x) := by
  have hf1 : HasDerivAt f (deriv f (u x)) (u x) :=
    (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hf2 : HasDerivAt (deriv f) (iteratedDeriv 2 f (u x)) (u x) := by
    have hd2 : HasDerivAt (deriv f) (deriv (deriv f) (u x)) (u x) :=
      hf.differentiable_deriv_two.differentiableAt.hasDerivAt
    have hiter : iteratedDeriv 2 f (u x) = deriv (deriv f) (u x) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [← hiter] at hd2
  have hfu : HasDerivAt (fun y ↦ f (u y)) (deriv f (u x) * deriv u x) x :=
    hf1.comp x hu.hasDerivAt
  have hdfu : HasDerivAt (fun y ↦ deriv f (u y)) (iteratedDeriv 2 f (u x) * deriv u x) x :=
    hf2.comp x hu.hasDerivAt
  have hprod :
      HasDerivAt (fun y ↦ deriv f (u y) * v y)
        ((iteratedDeriv 2 f (u x) * deriv u x) * v x + deriv f (u x) * deriv v x) x :=
    hdfu.mul hv.hasDerivAt
  have htot :
      HasDerivAt (fun y ↦ f (u y) + τ * (deriv f (u y) * v y))
        (deriv f (u x) * deriv u x +
          τ * ((iteratedDeriv 2 f (u x) * deriv u x) * v x + deriv f (u x) * deriv v x)) x :=
    hfu.add (hprod.const_mul τ)
  rw [htot.deriv]
  ring

end Papers.arxiv_2411_18445
