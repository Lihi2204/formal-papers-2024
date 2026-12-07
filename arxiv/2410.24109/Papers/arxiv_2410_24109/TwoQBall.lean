module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls through renormalization",
   arXiv:2410.24109 (v2), https://arxiv.org/abs/2410.24109v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24109.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Two-$Q$-Ball Solution of the Complex Sine-Gordon Equation

Exact algebraic, analytic, and periodicity properties of the two-$Q$-ball ansatz $\Psi_{12}$ for
the integrable complex sine-Gordon ($\mathbb{C}\mathrm{sG}$) equation in (1+1) dimensions,
following F. Blaschke, T. Romańczukiewicz, K. Sławińska, and A. Wereszczyński, *Oscillons from
$Q$-balls through renormalization* (`arXiv:2410.24109v2`).

## Main declarations

* `qBallFreq`: the single-$Q$-ball frequency $\omega(\lambda) = \sqrt{1 - \lambda^2}$.
* `twoQBall`, `twoQBallDen`: the exact two-$Q$-ball profile $\Psi_{12}(t, x)$ and its literal
  denominator, with cleared-denominator counterparts `twoQBallClearedNum` and
  `twoQBallClearedDen` and unconditional identity `twoQBall_eq_cleared`.
* `twoQBall_swap`, `twoQBall_neg_self`: parameter exchange symmetry and vanishing on
  opposite-parameter pairs `lam ≠ 0`, `lam₁ = -lam₂`.
* `twoQBallClearedDen_sq_sub_normSq`: exact two-square decomposition of
  $\mathrm{den}^2 - |\mathrm{num}|^2$ for $|\lambda_1|, |\lambda_2| \le 1$.
* `twoQBallClearedDen_pos_of_le_one`, `twoQBallClearedDen_pos`, `twoQBallDen_pos`: global
  positivity of the denominator for distinct parameters $\lambda_1 \neq \lambda_2$.
* `norm_twoQBall_le_one`, `norm_twoQBall_lt_one_iff`: global unit-disc bound
  $\|\Psi_{12}\| \le 1$ ($\lambda_1 \neq \lambda_2$) and exact sub-unit characterization
  $(\forall p, \|\Psi_{12}(p)\| < 1) \iff \lambda_1^2 + \lambda_2^2 < 1 \lor
  \lambda_1 = -\lambda_2$.
* `contDiff_twoQBallClearedNum`, `contDiff_twoQBallClearedDen`, `contDiff_twoQBall`: global
  $C^\infty$ smoothness.
* `twoQBall_time_shift`, `norm_twoQBall_periodic`, `norm_twoQBall_modPeriod`: phase-shift
  covariance and exact amplitude modulation periodicity $T = 2\pi / |\omega_1 - \omega_2|$.

## Source correspondence

* `RG_oscillon_short_v8.tex` Section IV (`\label{sec:IV}`, lines 372–382): definition of the
  two-$Q$-ball solution $\Psi_{12}$ and
  frequencies $\omega_{1,2} = \sqrt{1 - \lambda_{1,2}^2}$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_24109

open Complex Filter Function Set Topology
open scoped ContDiff

/-! ### 1. $Q$-Ball Frequency and Two-$Q$-Ball Definitions -/

section Definitions

private lemma sq_le_one_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  nlinarith [abs_le.mp h]

private lemma sq_lt_one_of_abs_lt_one {x : ℝ} (h : |x| < 1) : x ^ 2 < 1 := by
  nlinarith [abs_lt.mp h]

/-- Internal oscillation frequency `ω(λ) = √(1 - λ ^ 2)` of a single $Q$-ball with scale
parameter `λ`. -/
def qBallFreq (lam : ℝ) : ℝ :=
  Real.sqrt (1 - lam ^ 2)

/-- Definitional unfolding of `qBallFreq`. -/
theorem qBallFreq_def (lam : ℝ) : qBallFreq lam = Real.sqrt (1 - lam ^ 2) := by rfl

theorem qBallFreq_nonneg (lam : ℝ) : 0 ≤ qBallFreq lam := by
  rw [qBallFreq_def]
  exact Real.sqrt_nonneg _

@[simp]
theorem qBallFreq_neg (lam : ℝ) : qBallFreq (-lam) = qBallFreq lam := by
  simp [qBallFreq_def]

@[simp]
theorem qBallFreq_zero : qBallFreq 0 = 1 := by
  simp [qBallFreq_def]

@[simp]
theorem qBallFreq_sq {lam : ℝ} (h : lam ^ 2 ≤ 1) : qBallFreq lam ^ 2 = 1 - lam ^ 2 := by
  rw [qBallFreq_def, Real.sq_sqrt (sub_nonneg.mpr h)]

theorem qBallFreq_sq_abs {lam : ℝ} (h : |lam| ≤ 1) : qBallFreq lam ^ 2 = 1 - lam ^ 2 :=
  qBallFreq_sq (sq_le_one_of_abs_le_one h)

theorem qBallFreq_sq_add {lam : ℝ} (h : lam ^ 2 ≤ 1) : qBallFreq lam ^ 2 + lam ^ 2 = 1 := by
  rw [qBallFreq_sq h]
  ring

theorem qBallFreq_pos {lam : ℝ} (h : |lam| < 1) : 0 < qBallFreq lam := by
  rw [qBallFreq_def]
  exact Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_one_of_abs_lt_one h))

theorem qBallFreq_le_one (lam : ℝ) : qBallFreq lam ≤ 1 := by
  rw [qBallFreq_def]
  exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg lam])

theorem qBallFreq_lt_one {lam : ℝ} (h0 : lam ≠ 0) : qBallFreq lam < 1 := by
  rw [qBallFreq_def, Real.sqrt_lt' zero_lt_one]
  linarith [sq_pos_iff.mpr h0]

theorem qBallFreq_eq_iff {lam₁ lam₂ : ℝ} (h₁ : lam₁ ^ 2 ≤ 1) (h₂ : lam₂ ^ 2 ≤ 1) :
    qBallFreq lam₁ = qBallFreq lam₂ ↔ lam₁ ^ 2 = lam₂ ^ 2 := by
  constructor
  · intro h
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) h
    rw [qBallFreq_sq h₁, qBallFreq_sq h₂] at hsq
    linarith
  · intro h
    simp [qBallFreq_def, h]

/-- Literal real denominator of the two-$Q$-ball solution at `(t, x) = p`. -/
def twoQBallDen (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let ω₁ := qBallFreq lam₁
  let ω₂ := qBallFreq lam₂
  1 - ω₁ * ω₂ - lam₁ * lam₂ *
    (Real.tanh (lam₁ * p.2) * Real.tanh (lam₂ * p.2) +
      Real.cos (p.1 * (ω₁ - ω₂)) / (Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2)))

/-- Definitional unfolding of `twoQBallDen`. -/
theorem twoQBallDen_def (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    twoQBallDen lam₁ lam₂ p =
      let ω₁ := qBallFreq lam₁
      let ω₂ := qBallFreq lam₂
      1 - ω₁ * ω₂ - lam₁ * lam₂ *
        (Real.tanh (lam₁ * p.2) * Real.tanh (lam₂ * p.2) +
          Real.cos (p.1 * (ω₁ - ω₂)) / (Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2))) := by
  rfl

@[simp]
theorem twoQBallDen_apply (lam₁ lam₂ t x : ℝ) :
    twoQBallDen lam₁ lam₂ (t, x) =
      let ω₁ := qBallFreq lam₁
      let ω₂ := qBallFreq lam₂
      1 - ω₁ * ω₂ - lam₁ * lam₂ *
        (Real.tanh (lam₁ * x) * Real.tanh (lam₂ * x) +
          Real.cos (t * (ω₁ - ω₂)) / (Real.cosh (lam₁ * x) * Real.cosh (lam₂ * x))) := by
  rfl

/-- Exact complex two-$Q$-ball solution `Ψ₁₂(t, x)` of the complex sine-Gordon equation,
where `p = (t, x)` has time in the first coordinate and space in the second. -/
def twoQBall (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) : ℂ :=
  let ω₁ := qBallFreq lam₁
  let ω₂ := qBallFreq lam₂
  let num : ℂ := Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ) *
    (((lam₁ / Real.cosh (lam₁ * p.2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω₁ : ℂ) * (p.1 : ℂ)) -
      ((lam₂ / Real.cosh (lam₂ * p.2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω₂ : ℂ) * (p.1 : ℂ)))
  let den : ℝ := 1 - ω₁ * ω₂ - lam₁ * lam₂ *
    (Real.tanh (lam₁ * p.2) * Real.tanh (lam₂ * p.2) +
      Real.cos (p.1 * (ω₁ - ω₂)) / (Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2)))
  num / (den : ℂ)

/-- Definitional unfolding of `twoQBall`. -/
theorem twoQBall_def (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    twoQBall lam₁ lam₂ p =
      let ω₁ := qBallFreq lam₁
      let ω₂ := qBallFreq lam₂
      let num : ℂ := Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ) *
        (((lam₁ / Real.cosh (lam₁ * p.2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω₁ : ℂ) * (p.1 : ℂ)) -
          ((lam₂ / Real.cosh (lam₂ * p.2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω₂ : ℂ) * (p.1 : ℂ)))
      let den : ℝ := 1 - ω₁ * ω₂ - lam₁ * lam₂ *
        (Real.tanh (lam₁ * p.2) * Real.tanh (lam₂ * p.2) +
          Real.cos (p.1 * (ω₁ - ω₂)) / (Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2)))
      num / (den : ℂ) := by
  rfl

@[simp]
theorem twoQBall_apply (lam₁ lam₂ t x : ℝ) :
    twoQBall lam₁ lam₂ (t, x) =
      let ω₁ := qBallFreq lam₁
      let ω₂ := qBallFreq lam₂
      let num : ℂ := Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ) *
        (((lam₁ / Real.cosh (lam₁ * x) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) -
          ((lam₂ / Real.cosh (lam₂ * x) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)))
      let den : ℝ := 1 - ω₁ * ω₂ - lam₁ * lam₂ *
        (Real.tanh (lam₁ * x) * Real.tanh (lam₂ * x) +
          Real.cos (t * (ω₁ - ω₂)) / (Real.cosh (lam₁ * x) * Real.cosh (lam₂ * x)))
      num / (den : ℂ) := by
  rfl

/-- Cleared-denominator complex numerator of `twoQBall`, obtained by multiplying by
`cosh (lam₁ * p.2) * cosh (lam₂ * p.2)`. -/
def twoQBallClearedNum (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) : ℂ :=
  let ω₁ := qBallFreq lam₁
  let ω₂ := qBallFreq lam₂
  Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ) *
    (((lam₁ * Real.cosh (lam₂ * p.2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω₁ : ℂ) * (p.1 : ℂ)) -
      ((lam₂ * Real.cosh (lam₁ * p.2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω₂ : ℂ) * (p.1 : ℂ)))

/-- Definitional unfolding of `twoQBallClearedNum`. -/
theorem twoQBallClearedNum_def (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    twoQBallClearedNum lam₁ lam₂ p =
      let ω₁ := qBallFreq lam₁
      let ω₂ := qBallFreq lam₂
      Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ) *
        (((lam₁ * Real.cosh (lam₂ * p.2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω₁ : ℂ) * (p.1 : ℂ)) -
          ((lam₂ * Real.cosh (lam₁ * p.2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω₂ : ℂ) * (p.1 : ℂ))) := by
  rfl

@[simp]
theorem twoQBallClearedNum_apply (lam₁ lam₂ t x : ℝ) :
    twoQBallClearedNum lam₁ lam₂ (t, x) =
      let ω₁ := qBallFreq lam₁
      let ω₂ := qBallFreq lam₂
      Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ) *
        (((lam₁ * Real.cosh (lam₂ * x) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) -
          ((lam₂ * Real.cosh (lam₁ * x) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ))) := by
  rfl

/-- Cleared-denominator real denominator of `twoQBall`, obtained by multiplying `twoQBallDen` by
`cosh (lam₁ * p.2) * cosh (lam₂ * p.2)`. -/
def twoQBallClearedDen (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let ω₁ := qBallFreq lam₁
  let ω₂ := qBallFreq lam₂
  (1 - ω₁ * ω₂) * Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) -
    lam₁ * lam₂ *
      (Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2) + Real.cos (p.1 * (ω₁ - ω₂)))

/-- Definitional unfolding of `twoQBallClearedDen`. -/
theorem twoQBallClearedDen_def (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    twoQBallClearedDen lam₁ lam₂ p =
      let ω₁ := qBallFreq lam₁
      let ω₂ := qBallFreq lam₂
      (1 - ω₁ * ω₂) * Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) -
        lam₁ * lam₂ *
          (Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2) + Real.cos (p.1 * (ω₁ - ω₂))) := by
  rfl

@[simp]
theorem twoQBallClearedDen_apply (lam₁ lam₂ t x : ℝ) :
    twoQBallClearedDen lam₁ lam₂ (t, x) =
      let ω₁ := qBallFreq lam₁
      let ω₂ := qBallFreq lam₂
      (1 - ω₁ * ω₂) * Real.cosh (lam₁ * x) * Real.cosh (lam₂ * x) -
        lam₁ * lam₂ *
          (Real.sinh (lam₁ * x) * Real.sinh (lam₂ * x) + Real.cos (t * (ω₁ - ω₂))) := by
  rfl

/-- Relation between the literal denominator `twoQBallDen` and `twoQBallClearedDen`. -/
theorem twoQBallDen_eq_cleared_div (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    twoQBallDen lam₁ lam₂ p =
      twoQBallClearedDen lam₁ lam₂ p /
        (Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2)) := by
  have hc₁ : Real.cosh (lam₁ * p.2) ≠ 0 := (Real.cosh_pos _).ne'
  have hc₂ : Real.cosh (lam₂ * p.2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [twoQBallDen_def, twoQBallClearedDen_def, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [hc₁, hc₂]

/-- Unconditional cleared-denominator representation of `twoQBall`. -/
theorem twoQBall_eq_cleared (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    twoQBall lam₁ lam₂ p =
      twoQBallClearedNum lam₁ lam₂ p / (twoQBallClearedDen lam₁ lam₂ p : ℂ) := by
  have hc₁ : Real.cosh (lam₁ * p.2) ≠ 0 := (Real.cosh_pos _).ne'
  have hc₂ : Real.cosh (lam₂ * p.2) ≠ 0 := (Real.cosh_pos _).ne'
  have hden : twoQBallDen lam₁ lam₂ p =
      twoQBallClearedDen lam₁ lam₂ p /
        (Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2)) :=
    twoQBallDen_eq_cleared_div lam₁ lam₂ p
  have hnum :
      Complex.I * ((qBallFreq lam₁ - qBallFreq lam₂ : ℝ) : ℂ) *
          (((lam₁ / Real.cosh (lam₁ * p.2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (qBallFreq lam₁ : ℂ) * (p.1 : ℂ)) -
            ((lam₂ / Real.cosh (lam₂ * p.2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (qBallFreq lam₂ : ℂ) * (p.1 : ℂ))) =
        twoQBallClearedNum lam₁ lam₂ p /
          ((Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) : ℝ) : ℂ) := by
    rw [twoQBallClearedNum_def]
    have hc₁' : (Real.cosh (lam₁ * p.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁
    have hc₂' : (Real.cosh (lam₂ * p.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_sub_div _ _ hc₁' hc₂', ← mul_div_assoc]
    ring
  have hdiv : twoQBall lam₁ lam₂ p =
      (twoQBallClearedNum lam₁ lam₂ p /
          ((Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) : ℝ) : ℂ)) /
        (twoQBallDen lam₁ lam₂ p : ℂ) := by
    rw [twoQBall_def]
    exact congrArg (· / (twoQBallDen lam₁ lam₂ p : ℂ)) hnum
  rw [hdiv, hden, Complex.ofReal_div, Complex.ofReal_mul]
  have hprod : ((Real.cosh (lam₁ * p.2) : ℂ) * (Real.cosh (lam₂ * p.2) : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hc₁) (Complex.ofReal_ne_zero.mpr hc₂)
  rw [div_div_div_cancel_right₀ hprod]

end Definitions

/-! ### 2. Symmetries and Degenerate Cases -/

section Symmetries

theorem twoQBallClearedNum_swap (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    twoQBallClearedNum lam₂ lam₁ p = twoQBallClearedNum lam₁ lam₂ p := by
  simp only [twoQBallClearedNum_def]
  push_cast
  ring

theorem twoQBallClearedDen_swap (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    twoQBallClearedDen lam₂ lam₁ p = twoQBallClearedDen lam₁ lam₂ p := by
  simp only [twoQBallClearedDen_def]
  have hcos : Real.cos (p.1 * (qBallFreq lam₂ - qBallFreq lam₁)) =
      Real.cos (p.1 * (qBallFreq lam₁ - qBallFreq lam₂)) := by
    rw [show p.1 * (qBallFreq lam₂ - qBallFreq lam₁) =
      -(p.1 * (qBallFreq lam₁ - qBallFreq lam₂)) by ring, Real.cos_neg]
  rw [hcos]
  ring

theorem twoQBallDen_swap (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    twoQBallDen lam₂ lam₁ p = twoQBallDen lam₁ lam₂ p := by
  rw [twoQBallDen_eq_cleared_div, twoQBallDen_eq_cleared_div, twoQBallClearedDen_swap, mul_comm]

theorem twoQBall_swap (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    twoQBall lam₂ lam₁ p = twoQBall lam₁ lam₂ p := by
  rw [twoQBall_eq_cleared, twoQBall_eq_cleared, twoQBallClearedNum_swap, twoQBallClearedDen_swap]

@[simp]
theorem twoQBallClearedNum_neg_self (lam : ℝ) (p : ℝ × ℝ) :
    twoQBallClearedNum lam (-lam) p = 0 := by
  simp [twoQBallClearedNum_def]

theorem twoQBallClearedDen_neg_self {lam : ℝ} (h : lam ^ 2 ≤ 1) (p : ℝ × ℝ) :
    twoQBallClearedDen lam (-lam) p = 2 * lam ^ 2 := by
  simp only [twoQBallClearedDen_def, qBallFreq_neg, sub_self, mul_zero, Real.cos_zero, neg_mul,
    Real.cosh_neg, Real.sinh_neg, ← sq, qBallFreq_sq h]
  have hcs : Real.cosh (lam * p.2) ^ 2 - Real.sinh (lam * p.2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (lam * p.2)
  linear_combination lam ^ 2 * hcs

/-- Vanishing of `twoQBall lam (-lam)` with strictly positive denominator when `|lam| ≤ 1` and
`lam ≠ 0`. -/
theorem twoQBall_neg_self {lam : ℝ} (h : |lam| ≤ 1) (h0 : lam ≠ 0) (p : ℝ × ℝ) :
    0 < twoQBallDen lam (-lam) p ∧ twoQBall lam (-lam) p = 0 := by
  have hpos : 0 < twoQBallClearedDen lam (-lam) p := by
    rw [twoQBallClearedDen_neg_self (sq_le_one_of_abs_le_one h)]
    positivity
  refine ⟨?_, ?_⟩
  · rw [twoQBallDen_eq_cleared_div]
    exact div_pos hpos (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
  · rw [twoQBall_eq_cleared, twoQBallClearedNum_neg_self, zero_div]

@[simp]
theorem twoQBallClearedNum_self (lam : ℝ) (p : ℝ × ℝ) :
    twoQBallClearedNum lam lam p = 0 := by
  simp [twoQBallClearedNum_def]

@[simp]
theorem twoQBallClearedDen_self {lam : ℝ} (h : lam ^ 2 ≤ 1) (p : ℝ × ℝ) :
    twoQBallClearedDen lam lam p = 0 := by
  simp only [twoQBallClearedDen_def, sub_self, mul_zero, Real.cos_zero, ← sq, qBallFreq_sq h]
  have hcs : Real.cosh (lam * p.2) ^ 2 - Real.sinh (lam * p.2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (lam * p.2)
  linear_combination lam ^ 2 * hcs

end Symmetries

/-! ### 3. Exact Two-Square Identity, Positivity, and Unit-Disc Bounds -/

section Bounds

private lemma normSq_twoQBallClearedNum (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    Complex.normSq (twoQBallClearedNum lam₁ lam₂ p) =
      (qBallFreq lam₁ - qBallFreq lam₂) ^ 2 *
        (lam₁ ^ 2 * Real.cosh (lam₂ * p.2) ^ 2 + lam₂ ^ 2 * Real.cosh (lam₁ * p.2) ^ 2 -
          2 * lam₁ * lam₂ * Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) *
            Real.cos (p.1 * (qBallFreq lam₁ - qBallFreq lam₂))) := by
  set ω₁ := qBallFreq lam₁
  set ω₂ := qBallFreq lam₂
  set a := lam₁ * Real.cosh (lam₂ * p.2)
  set b := lam₂ * Real.cosh (lam₁ * p.2)
  let z : ℂ :=
    (a : ℂ) * Complex.exp (Complex.I * (ω₁ : ℂ) * (p.1 : ℂ)) -
      (b : ℂ) * Complex.exp (Complex.I * (ω₂ : ℂ) * (p.1 : ℂ))
  have hnum : twoQBallClearedNum lam₁ lam₂ p =
      Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ) * z := by
    rw [twoQBallClearedNum_def]
  have hre₁ : (Complex.exp (Complex.I * (ω₁ : ℂ) * (p.1 : ℂ))).re = Real.cos (ω₁ * p.1) := by
    rw [show Complex.I * (ω₁ : ℂ) * (p.1 : ℂ) = ((ω₁ * p.1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re (ω₁ * p.1)
  have him₁ : (Complex.exp (Complex.I * (ω₁ : ℂ) * (p.1 : ℂ))).im = Real.sin (ω₁ * p.1) := by
    rw [show Complex.I * (ω₁ : ℂ) * (p.1 : ℂ) = ((ω₁ * p.1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_ofReal_mul_I_im (ω₁ * p.1)
  have hre₂ : (Complex.exp (Complex.I * (ω₂ : ℂ) * (p.1 : ℂ))).re = Real.cos (ω₂ * p.1) := by
    rw [show Complex.I * (ω₂ : ℂ) * (p.1 : ℂ) = ((ω₂ * p.1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re (ω₂ * p.1)
  have him₂ : (Complex.exp (Complex.I * (ω₂ : ℂ) * (p.1 : ℂ))).im = Real.sin (ω₂ * p.1) := by
    rw [show Complex.I * (ω₂ : ℂ) * (p.1 : ℂ) = ((ω₂ * p.1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_ofReal_mul_I_im (ω₂ * p.1)
  have hz_re : z.re = a * Real.cos (ω₁ * p.1) - b * Real.cos (ω₂ * p.1) := by
    simp [z, hre₁, hre₂]
  have hz_im : z.im = a * Real.sin (ω₁ * p.1) - b * Real.sin (ω₂ * p.1) := by
    simp [z, him₁, him₂]
  have hz_ns : Complex.normSq z =
      a ^ 2 + b ^ 2 - 2 * a * b * Real.cos (p.1 * (ω₁ - ω₂)) := by
    rw [Complex.normSq_apply, hz_re, hz_im]
    have hs₁ := Real.sin_sq_add_cos_sq (ω₁ * p.1)
    have hs₂ := Real.sin_sq_add_cos_sq (ω₂ * p.1)
    have hsub : Real.cos (p.1 * (ω₁ - ω₂)) =
        Real.cos (ω₁ * p.1) * Real.cos (ω₂ * p.1) +
          Real.sin (ω₁ * p.1) * Real.sin (ω₂ * p.1) := by
      rw [show p.1 * (ω₁ - ω₂) = ω₁ * p.1 - ω₂ * p.1 by ring, Real.cos_sub]
    rw [hsub]
    linear_combination a ^ 2 * hs₁ + b ^ 2 * hs₂
  rw [hnum, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal,
    one_mul, ← sq, hz_ns]
  dsimp only [a, b]
  ring

/-- Auxiliary identity relating `M = 1 - ω₁ ^ 2 - ω₂ ^ 2 + ω₁ * ω₂` to `1 - λ₁ ^ 2 - λ₂ ^ 2`. -/
theorem twoQBallAux_sq_sub_mul_sq {lam₁ lam₂ : ℝ} (h₁ : lam₁ ^ 2 ≤ 1) (h₂ : lam₂ ^ 2 ≤ 1) :
    let ω₁ := qBallFreq lam₁
    let ω₂ := qBallFreq lam₂
    let M := 1 - ω₁ ^ 2 - ω₂ ^ 2 + ω₁ * ω₂
    M ^ 2 - (lam₁ * lam₂) ^ 2 = (ω₁ - ω₂) ^ 2 * (1 - lam₁ ^ 2 - lam₂ ^ 2) := by
  have hl₁ : lam₁ ^ 2 = 1 - qBallFreq lam₁ ^ 2 := by linarith [qBallFreq_sq h₁]
  have hl₂ : lam₂ ^ 2 = 1 - qBallFreq lam₂ ^ 2 := by linarith [qBallFreq_sq h₂]
  dsimp only
  rw [show (lam₁ * lam₂) ^ 2 = lam₁ ^ 2 * lam₂ ^ 2 by ring, hl₁, hl₂]
  ring

/-- Exact two-square decomposition of `twoQBallClearedDen ^ 2 - normSq twoQBallClearedNum` for
`|lam₁| ≤ 1` and `|lam₂| ≤ 1`. -/
theorem twoQBallClearedDen_sq_sub_normSq {lam₁ lam₂ : ℝ} (h₁ : |lam₁| ≤ 1) (h₂ : |lam₂| ≤ 1)
    (p : ℝ × ℝ) :
    let ω₁ := qBallFreq lam₁
    let ω₂ := qBallFreq lam₂
    let c₁ := Real.cosh (lam₁ * p.2)
    let s₁ := Real.sinh (lam₁ * p.2)
    let c₂ := Real.cosh (lam₂ * p.2)
    let s₂ := Real.sinh (lam₂ * p.2)
    let C := Real.cos (p.1 * (ω₁ - ω₂))
    let M := 1 - ω₁ ^ 2 - ω₂ ^ 2 + ω₁ * ω₂
    twoQBallClearedDen lam₁ lam₂ p ^ 2 - Complex.normSq (twoQBallClearedNum lam₁ lam₂ p) =
      (lam₁ * lam₂ * C - M * c₁ * c₂ + lam₁ * lam₂ * s₁ * s₂) ^ 2 +
        (ω₁ - ω₂) ^ 2 * (lam₁ * s₁ * c₂ - lam₂ * c₁ * s₂) ^ 2 := by
  have hsq₁ : lam₁ ^ 2 ≤ 1 := sq_le_one_of_abs_le_one h₁
  have hsq₂ : lam₂ ^ 2 ≤ 1 := sq_le_one_of_abs_le_one h₂
  rw [twoQBallClearedDen_def, normSq_twoQBallClearedNum]
  dsimp only
  set ω₁ := qBallFreq lam₁
  set ω₂ := qBallFreq lam₂
  set c₁ := Real.cosh (lam₁ * p.2)
  set s₁ := Real.sinh (lam₁ * p.2)
  set c₂ := Real.cosh (lam₂ * p.2)
  set s₂ := Real.sinh (lam₂ * p.2)
  set C := Real.cos (p.1 * (ω₁ - ω₂))
  have hw₁ : ω₁ ^ 2 = 1 - lam₁ ^ 2 := qBallFreq_sq hsq₁
  have hw₂ : ω₂ ^ 2 = 1 - lam₂ ^ 2 := qBallFreq_sq hsq₂
  have hc₁ : c₁ ^ 2 - s₁ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (lam₁ * p.2)
  have hc₂ : c₂ ^ 2 - s₂ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (lam₂ * p.2)
  linear_combination
    (ω₁ - ω₂) ^ 2 * (lam₁ ^ 2 * c₂ ^ 2 * hc₁ + lam₂ ^ 2 * c₁ ^ 2 * hc₂) -
      (ω₁ - ω₂) ^ 2 * c₁ ^ 2 * c₂ ^ 2 * (hw₁ + hw₂)

private lemma cosh_mul_cosh_sub_abs_sinh_mul_sinh_ge_one (u v : ℝ) :
    1 ≤ Real.cosh u * Real.cosh v - |Real.sinh u * Real.sinh v| := by
  rw [abs_mul, Real.abs_sinh, Real.abs_sinh, ← Real.cosh_abs u, ← Real.cosh_abs v,
    ← Real.cosh_sub]
  exact Real.one_le_cosh _

private lemma abs_mul_le_one_sub_qBallFreq_mul {lam₁ lam₂ : ℝ}
    (h₁ : |lam₁| ≤ 1) (h₂ : |lam₂| ≤ 1) :
    |lam₁ * lam₂| ≤ 1 - qBallFreq lam₁ * qBallFreq lam₂ := by
  have h1le : qBallFreq lam₁ * qBallFreq lam₂ ≤ 1 := by
    nlinarith [qBallFreq_nonneg lam₁, qBallFreq_nonneg lam₂,
      qBallFreq_le_one lam₁, qBallFreq_le_one lam₂]
  have hnonneg : 0 ≤ 1 - qBallFreq lam₁ * qBallFreq lam₂ := sub_nonneg.mpr h1le
  have hsq₁ : lam₁ ^ 2 ≤ 1 := sq_le_one_of_abs_le_one h₁
  have hsq₂ : lam₂ ^ 2 ≤ 1 := sq_le_one_of_abs_le_one h₂
  have hdiff : (1 - qBallFreq lam₁ * qBallFreq lam₂) ^ 2 - |lam₁ * lam₂| ^ 2 =
      (qBallFreq lam₁ - qBallFreq lam₂) ^ 2 := by
    have hl₁ : lam₁ ^ 2 = 1 - qBallFreq lam₁ ^ 2 := by linarith [qBallFreq_sq hsq₁]
    have hl₂ : lam₂ ^ 2 = 1 - qBallFreq lam₂ ^ 2 := by linarith [qBallFreq_sq hsq₂]
    rw [sq_abs, mul_pow, hl₁, hl₂]
    ring
  exact (abs_le_of_sq_le_sq'
    (by nlinarith [sq_nonneg (qBallFreq lam₁ - qBallFreq lam₂)]) hnonneg).2

private lemma abs_mul_lt_one_sub_qBallFreq_mul {lam₁ lam₂ : ℝ}
    (h₁ : |lam₁| ≤ 1) (h₂ : |lam₂| ≤ 1) (hsqne : lam₁ ^ 2 ≠ lam₂ ^ 2) :
    |lam₁ * lam₂| < 1 - qBallFreq lam₁ * qBallFreq lam₂ := by
  have h1le : qBallFreq lam₁ * qBallFreq lam₂ ≤ 1 := by
    nlinarith [qBallFreq_nonneg lam₁, qBallFreq_nonneg lam₂,
      qBallFreq_le_one lam₁, qBallFreq_le_one lam₂]
  have hnonneg : 0 ≤ 1 - qBallFreq lam₁ * qBallFreq lam₂ := sub_nonneg.mpr h1le
  have hsq₁ : lam₁ ^ 2 ≤ 1 := sq_le_one_of_abs_le_one h₁
  have hsq₂ : lam₂ ^ 2 ≤ 1 := sq_le_one_of_abs_le_one h₂
  have hwne : qBallFreq lam₁ ≠ qBallFreq lam₂ :=
    mt (qBallFreq_eq_iff hsq₁ hsq₂).mp hsqne
  have hdiff : (1 - qBallFreq lam₁ * qBallFreq lam₂) ^ 2 - |lam₁ * lam₂| ^ 2 =
      (qBallFreq lam₁ - qBallFreq lam₂) ^ 2 := by
    have hl₁ : lam₁ ^ 2 = 1 - qBallFreq lam₁ ^ 2 := by linarith [qBallFreq_sq hsq₁]
    have hl₂ : lam₂ ^ 2 = 1 - qBallFreq lam₂ ^ 2 := by linarith [qBallFreq_sq hsq₂]
    rw [sq_abs, mul_pow, hl₁, hl₂]
    ring
  have hsqlt : |lam₁ * lam₂| ^ 2 < (1 - qBallFreq lam₁ * qBallFreq lam₂) ^ 2 := by
    nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr hwne)]
  exact (abs_lt_of_sq_lt_sq' hsqlt hnonneg).2

/-- Strict global positivity of the cleared denominator `twoQBallClearedDen` for distinct
scale parameters `|lam₁| ≤ 1`, `|lam₂| ≤ 1`, `lam₁ ≠ lam₂`. -/
theorem twoQBallClearedDen_pos_of_le_one {lam₁ lam₂ : ℝ} (h₁ : |lam₁| ≤ 1) (h₂ : |lam₂| ≤ 1)
    (hne : lam₁ ≠ lam₂) (p : ℝ × ℝ) :
    0 < twoQBallClearedDen lam₁ lam₂ p := by
  by_cases hneg : lam₂ = -lam₁
  · subst hneg
    have hlam0 : lam₁ ≠ 0 := by
      intro h0
      apply hne
      simp [h0]
    rw [twoQBallClearedDen_neg_self (sq_le_one_of_abs_le_one h₁)]
    positivity
  · have hsqne : lam₁ ^ 2 ≠ lam₂ ^ 2 := by
      intro hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | h
      · exact hne rfl
      · exact hneg (by linarith)
    have hlt := abs_mul_lt_one_sub_qBallFreq_mul h₁ h₂ hsqne
    have hch := cosh_mul_cosh_sub_abs_sinh_mul_sinh_ge_one (lam₁ * p.2) (lam₂ * p.2)
    have hcos : |Real.cos (p.1 * (qBallFreq lam₁ - qBallFreq lam₂))| ≤ 1 := Real.abs_cos_le_one _
    have hc₁ : 0 < Real.cosh (lam₁ * p.2) := Real.cosh_pos _
    have hc₂ : 0 < Real.cosh (lam₂ * p.2) := Real.cosh_pos _
    have hbd :
        |lam₁ * lam₂ * (Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2) +
            Real.cos (p.1 * (qBallFreq lam₁ - qBallFreq lam₂)))| ≤
          |lam₁ * lam₂| * (Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2)) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc
        |Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2) +
            Real.cos (p.1 * (qBallFreq lam₁ - qBallFreq lam₂))|
          ≤ |Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2)| +
              |Real.cos (p.1 * (qBallFreq lam₁ - qBallFreq lam₂))| := abs_add_le _ _
        _ ≤ |Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2)| + 1 := by linarith
        _ ≤ Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) := by linarith
    have hle := le_abs_self
      (lam₁ * lam₂ * (Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2) +
        Real.cos (p.1 * (qBallFreq lam₁ - qBallFreq lam₂))))
    rw [twoQBallClearedDen_def]
    have hprod : 0 < Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) := mul_pos hc₁ hc₂
    have hmain : 0 < (1 - qBallFreq lam₁ * qBallFreq lam₂ - |lam₁ * lam₂|) *
        (Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2)) :=
      mul_pos (sub_pos.mpr hlt) hprod
    linarith

/-- Strict global positivity of the cleared denominator `twoQBallClearedDen` for distinct
sub-unit scale parameters `|lam₁| < 1`, `|lam₂| < 1`, `lam₁ ≠ lam₂`. -/
theorem twoQBallClearedDen_pos {lam₁ lam₂ : ℝ} (h₁ : |lam₁| < 1) (h₂ : |lam₂| < 1)
    (hne : lam₁ ≠ lam₂) (p : ℝ × ℝ) :
    0 < twoQBallClearedDen lam₁ lam₂ p :=
  twoQBallClearedDen_pos_of_le_one h₁.le h₂.le hne p

/-- Strict global positivity of the literal denominator `twoQBallDen` for `|lam₁| < 1`,
`|lam₂| < 1`, `lam₁ ≠ lam₂`. -/
theorem twoQBallDen_pos {lam₁ lam₂ : ℝ} (h₁ : |lam₁| < 1) (h₂ : |lam₂| < 1)
    (hne : lam₁ ≠ lam₂) (p : ℝ × ℝ) :
    0 < twoQBallDen lam₁ lam₂ p := by
  rw [twoQBallDen_eq_cleared_div]
  exact div_pos (twoQBallClearedDen_pos h₁ h₂ hne p)
    (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))

/-- Global unit-disc bound `‖twoQBall lam₁ lam₂ p‖ ≤ 1` for all `|lam₁| ≤ 1`, `|lam₂| ≤ 1`,
`lam₁ ≠ lam₂`. -/
theorem norm_twoQBall_le_one {lam₁ lam₂ : ℝ} (h₁ : |lam₁| ≤ 1) (h₂ : |lam₂| ≤ 1)
    (hne : lam₁ ≠ lam₂) (p : ℝ × ℝ) :
    ‖twoQBall lam₁ lam₂ p‖ ≤ 1 := by
  have hden := twoQBallClearedDen_pos_of_le_one h₁ h₂ hne p
  have hsq := twoQBallClearedDen_sq_sub_normSq h₁ h₂ p
  have hnonneg : 0 ≤ twoQBallClearedDen lam₁ lam₂ p ^ 2 -
      Complex.normSq (twoQBallClearedNum lam₁ lam₂ p) := by
    rw [hsq]
    positivity
  have hns : Complex.normSq (twoQBallClearedNum lam₁ lam₂ p) ≤
      twoQBallClearedDen lam₁ lam₂ p ^ 2 := sub_nonneg.mp hnonneg
  rw [Complex.normSq_eq_norm_sq] at hns
  have hnorm_le : ‖twoQBallClearedNum lam₁ lam₂ p‖ ≤ twoQBallClearedDen lam₁ lam₂ p := by
    nlinarith [norm_nonneg (twoQBallClearedNum lam₁ lam₂ p)]
  rw [twoQBall_eq_cleared, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden]
  exact div_le_one_of_le₀ hnorm_le hden.le

/-- Exact characterization of strict sub-unit amplitude everywhere: for `|lam₁| < 1`,
`|lam₂| < 1`, `lam₁ ≠ lam₂`, `‖twoQBall lam₁ lam₂ p‖ < 1` holds globally iff
`lam₁ ^ 2 + lam₂ ^ 2 < 1` or `lam₁ = -lam₂`. -/
theorem norm_twoQBall_lt_one_iff {lam₁ lam₂ : ℝ} (h₁ : |lam₁| < 1) (h₂ : |lam₂| < 1)
    (hne : lam₁ ≠ lam₂) :
    (∀ p : ℝ × ℝ, ‖twoQBall lam₁ lam₂ p‖ < 1) ↔
      lam₁ ^ 2 + lam₂ ^ 2 < 1 ∨ lam₁ = -lam₂ := by
  have hsq₁ : lam₁ ^ 2 < 1 := sq_lt_one_of_abs_lt_one h₁
  have hsq₂ : lam₂ ^ 2 < 1 := sq_lt_one_of_abs_lt_one h₂
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hsum, hneg⟩
    have hsqne : lam₁ ^ 2 ≠ lam₂ ^ 2 := by
      intro hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | h
      · exact hne rfl
      · exact hneg h
    have hwne : qBallFreq lam₁ ≠ qBallFreq lam₂ :=
      mt (qBallFreq_eq_iff hsq₁.le hsq₂.le).mp hsqne
    have hlam₁0 : lam₁ ≠ 0 := by
      intro h0
      subst h0
      linarith
    have hlam₂0 : lam₂ ≠ 0 := by
      intro h0
      subst h0
      linarith
    have hmul0 : lam₁ * lam₂ ≠ 0 := mul_ne_zero hlam₁0 hlam₂0
    set ω₁ := qBallFreq lam₁
    set ω₂ := qBallFreq lam₂
    set M := 1 - ω₁ ^ 2 - ω₂ ^ 2 + ω₁ * ω₂
    have hM : M ^ 2 - (lam₁ * lam₂) ^ 2 = (ω₁ - ω₂) ^ 2 * (1 - lam₁ ^ 2 - lam₂ ^ 2) :=
      twoQBallAux_sq_sub_mul_sq hsq₁.le hsq₂.le
    have hMsq : M ^ 2 ≤ (lam₁ * lam₂) ^ 2 := by
      have : (ω₁ - ω₂) ^ 2 * (1 - lam₁ ^ 2 - lam₂ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
      linarith
    have hratio_abs : |M / (lam₁ * lam₂)| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hmul0)]
      exact sq_le_sq.mp (by simpa [sq_abs] using hMsq)
    rcases abs_le.mp hratio_abs with ⟨hr1, hr2⟩
    let t0 : ℝ := Real.arccos (M / (lam₁ * lam₂)) / (ω₁ - ω₂)
    have hcos : Real.cos ((t0, (0 : ℝ)).1 * (qBallFreq lam₁ - qBallFreq lam₂)) =
        M / (lam₁ * lam₂) := by
      have ht : t0 * (ω₁ - ω₂) = Real.arccos (M / (lam₁ * lam₂)) :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr hwne)
      change Real.cos (t0 * (ω₁ - ω₂)) = M / (lam₁ * lam₂)
      rw [ht, Real.cos_arccos hr1 hr2]
    have hdiff := twoQBallClearedDen_sq_sub_normSq h₁.le h₂.le (t0, 0)
    dsimp only at hdiff
    have hzero : twoQBallClearedDen lam₁ lam₂ (t0, 0) ^ 2 -
        Complex.normSq (twoQBallClearedNum lam₁ lam₂ (t0, 0)) = 0 := by
      simp only [hdiff, mul_zero, Real.cosh_zero, Real.sinh_zero, hcos]
      rw [mul_div_cancel₀ _ hmul0]
      ring
    have hden_pos : 0 < twoQBallClearedDen lam₁ lam₂ (t0, 0) :=
      twoQBallClearedDen_pos h₁ h₂ hne (t0, 0)
    have hns_eq : ‖twoQBallClearedNum lam₁ lam₂ (t0, 0)‖ ^ 2 =
        twoQBallClearedDen lam₁ lam₂ (t0, 0) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← sub_eq_zero.mp hzero]
    have hnorm_sq : ‖twoQBall lam₁ lam₂ (t0, 0)‖ ^ 2 = 1 := by
      rw [twoQBall_eq_cleared, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        hns_eq, div_self (pow_ne_zero 2 hden_pos.ne')]
    have hlt := hall (t0, 0)
    have hlt_sq : ‖twoQBall lam₁ lam₂ (t0, 0)‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg (twoQBall lam₁ lam₂ (t0, 0))]
    linarith
  · rintro (hsum | rfl)
    · intro p
      have hsqne : lam₁ ^ 2 ≠ lam₂ ^ 2 ∨ lam₁ = -lam₂ := by
        by_cases hsq : lam₁ ^ 2 = lam₂ ^ 2
        · right
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | h
          · exact absurd rfl hne
          · exact h
        · exact Or.inl hsq
      rcases hsqne with hsqne | rfl
      · set ω₁ := qBallFreq lam₁
        set ω₂ := qBallFreq lam₂
        set M := 1 - ω₁ ^ 2 - ω₂ ^ 2 + ω₁ * ω₂
        have hw₁ : 0 < ω₁ := qBallFreq_pos h₁
        have hw₂ : 0 < ω₂ := qBallFreq_pos h₂
        have hwne : ω₁ ≠ ω₂ := mt (qBallFreq_eq_iff hsq₁.le hsq₂.le).mp hsqne
        have hM_pos : 0 < M := by
          have h1 : 0 < 1 - lam₁ ^ 2 - lam₂ ^ 2 := by linarith
          have hsq_pos : 0 < lam₁ ^ 2 + lam₂ ^ 2 := by
            rcases eq_or_ne lam₁ 0 with rfl | hl₁
            · have hl₂ : lam₂ ≠ 0 := hne.symm
              positivity
            · positivity
          have hprod_sq : (1 - lam₁ ^ 2 - lam₂ ^ 2) ^ 2 < (ω₁ * ω₂) ^ 2 := by
            have hq : (ω₁ * ω₂) ^ 2 = (1 - lam₁ ^ 2) * (1 - lam₂ ^ 2) := by
              rw [mul_pow, qBallFreq_sq hsq₁.le, qBallFreq_sq hsq₂.le]
            rw [hq]
            nlinarith
          have hprod_lt : 1 - lam₁ ^ 2 - lam₂ ^ 2 < ω₁ * ω₂ :=
            lt_of_pow_lt_pow_left₀ 2 (mul_pos hw₁ hw₂).le hprod_sq
          have hM_eq : M = ω₁ * ω₂ - (1 - lam₁ ^ 2 - lam₂ ^ 2) := by
            dsimp only [M, ω₁, ω₂]
            rw [qBallFreq_sq hsq₁.le, qBallFreq_sq hsq₂.le]
            ring
          linarith
        have hM_aux := twoQBallAux_sq_sub_mul_sq hsq₁.le hsq₂.le
        have hMsq : |lam₁ * lam₂| ^ 2 < M ^ 2 := by
          rw [sq_abs]
          have hpos : 0 < (ω₁ - ω₂) ^ 2 * (1 - lam₁ ^ 2 - lam₂ ^ 2) :=
            mul_pos (sq_pos_iff.mpr (sub_ne_zero.mpr hwne)) (by linarith)
          linarith
        have hM_gt : |lam₁ * lam₂| < M :=
          (abs_lt_of_sq_lt_sq' hMsq hM_pos.le).2
        have hch := cosh_mul_cosh_sub_abs_sinh_mul_sinh_ge_one (lam₁ * p.2) (lam₂ * p.2)
        have hcos : |Real.cos (p.1 * (ω₁ - ω₂))| ≤ 1 := Real.abs_cos_le_one _
        have hc₁ : 0 < Real.cosh (lam₁ * p.2) := Real.cosh_pos _
        have hc₂ : 0 < Real.cosh (lam₂ * p.2) := Real.cosh_pos _
        have hbd :
            |lam₁ * lam₂ * Real.cos (p.1 * (ω₁ - ω₂)) +
                lam₁ * lam₂ * (Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2))| ≤
              |lam₁ * lam₂| * (Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2)) := by
          have hfac : lam₁ * lam₂ * Real.cos (p.1 * (ω₁ - ω₂)) +
              lam₁ * lam₂ * (Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2)) =
              lam₁ * lam₂ * (Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2) +
                Real.cos (p.1 * (ω₁ - ω₂))) := by ring
          rw [hfac, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc
            |Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2) + Real.cos (p.1 * (ω₁ - ω₂))|
              ≤ |Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2)| +
                  |Real.cos (p.1 * (ω₁ - ω₂))| := abs_add_le _ _
            _ ≤ |Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2)| + 1 := by linarith
            _ ≤ Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) := by linarith
        have hle := le_abs_self
          (lam₁ * lam₂ * Real.cos (p.1 * (ω₁ - ω₂)) +
            lam₁ * lam₂ * (Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2)))
        have hlin_neg :
            lam₁ * lam₂ * Real.cos (p.1 * (ω₁ - ω₂)) -
              M * Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) +
              lam₁ * lam₂ * Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2) < 0 := by
          have hpos : 0 < (M - |lam₁ * lam₂|) *
              (Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2)) :=
            mul_pos (sub_pos.mpr hM_gt) (mul_pos hc₁ hc₂)
          linarith
        have hsq_pos :
            0 < (lam₁ * lam₂ * Real.cos (p.1 * (ω₁ - ω₂)) -
                M * Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) +
                lam₁ * lam₂ * Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2)) ^ 2 :=
          sq_pos_iff.mpr hlin_neg.ne
        have hdiff := twoQBallClearedDen_sq_sub_normSq h₁.le h₂.le p
        have hden_pos : 0 < twoQBallClearedDen lam₁ lam₂ p := twoQBallClearedDen_pos h₁ h₂ hne p
        have hns_lt : Complex.normSq (twoQBallClearedNum lam₁ lam₂ p) <
            twoQBallClearedDen lam₁ lam₂ p ^ 2 := by
          have h2 : 0 ≤ (ω₁ - ω₂) ^ 2 *
              (lam₁ * Real.sinh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) -
                lam₂ * Real.cosh (lam₁ * p.2) * Real.sinh (lam₂ * p.2)) ^ 2 := by positivity
          linarith
        rw [Complex.normSq_eq_norm_sq] at hns_lt
        have hnorm_lt : ‖twoQBall lam₁ lam₂ p‖ ^ 2 < 1 := by
          rw [twoQBall_eq_cleared, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          exact (div_lt_one (sq_pos_of_pos hden_pos)).mpr hns_lt
        nlinarith [norm_nonneg (twoQBall lam₁ lam₂ p)]
      · have hl₂ : lam₂ ≠ 0 := by intro h0; apply hne; simp [h0]
        have hsym : twoQBall (-lam₂) lam₂ p = 0 := by
          rw [← twoQBall_swap, (twoQBall_neg_self h₂.le hl₂ p).2]
        simp [hsym]
    · intro p
      have hl₂ : lam₂ ≠ 0 := by intro h0; apply hne; simp [h0]
      have hsym : twoQBall (-lam₂) lam₂ p = 0 := by
        rw [← twoQBall_swap, (twoQBall_neg_self h₂.le hl₂ p).2]
      simp [hsym]

end Bounds

/-! ### 4. Smoothness and Amplitude Modulation Periodicity -/

section SmoothnessAndPeriodicity

/-- The cleared numerator `twoQBallClearedNum lam₁ lam₂` is globally `C^∞` on `ℝ × ℝ`. -/
@[fun_prop]
theorem contDiff_twoQBallClearedNum (lam₁ lam₂ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (twoQBallClearedNum lam₁ lam₂) := by
  have hdef : twoQBallClearedNum lam₁ lam₂ = fun p : ℝ × ℝ ↦
      Complex.I * ((qBallFreq lam₁ - qBallFreq lam₂ : ℝ) : ℂ) *
        ((Complex.ofRealCLM (lam₁ * Real.cosh (lam₂ * p.2))) *
            Complex.exp (Complex.I * (qBallFreq lam₁ : ℂ) * Complex.ofRealCLM p.1) -
          (Complex.ofRealCLM (lam₂ * Real.cosh (lam₁ * p.2))) *
            Complex.exp (Complex.I * (qBallFreq lam₂ : ℂ) * Complex.ofRealCLM p.1)) := by
    ext p
    simp [twoQBallClearedNum_def]
  rw [hdef]
  have hc₁ : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.cosh (lam₂ * p.2)) :=
    (contDiff_const.mul contDiff_snd).cosh
  have hc₂ : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.cosh (lam₁ * p.2)) :=
    (contDiff_const.mul contDiff_snd).cosh
  have ha : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Complex.ofRealCLM (lam₁ * Real.cosh (lam₂ * p.2))) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hc₁)
  have hb : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Complex.ofRealCLM (lam₂ * Real.cosh (lam₁ * p.2))) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hc₂)
  have he₁ : ContDiff ℝ n
      (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (qBallFreq lam₁ : ℂ) * Complex.ofRealCLM p.1)) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).cexp
  have he₂ : ContDiff ℝ n
      (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (qBallFreq lam₂ : ℂ) * Complex.ofRealCLM p.1)) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).cexp
  exact contDiff_const.mul ((ha.mul he₁).sub (hb.mul he₂))

/-- The cleared denominator `twoQBallClearedDen lam₁ lam₂` is globally `C^∞` on `ℝ × ℝ`. -/
@[fun_prop]
theorem contDiff_twoQBallClearedDen (lam₁ lam₂ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (twoQBallClearedDen lam₁ lam₂) := by
  have hdef : twoQBallClearedDen lam₁ lam₂ = fun p : ℝ × ℝ ↦
      (1 - qBallFreq lam₁ * qBallFreq lam₂) * Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) -
        lam₁ * lam₂ *
          (Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2) +
            Real.cos (p.1 * (qBallFreq lam₁ - qBallFreq lam₂))) := by
    ext p
    rw [twoQBallClearedDen_def]
  rw [hdef]
  have hc₁ : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.cosh (lam₁ * p.2)) :=
    (contDiff_const.mul contDiff_snd).cosh
  have hc₂ : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.cosh (lam₂ * p.2)) :=
    (contDiff_const.mul contDiff_snd).cosh
  have hs₁ : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.sinh (lam₁ * p.2)) :=
    (contDiff_const.mul contDiff_snd).sinh
  have hs₂ : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.sinh (lam₂ * p.2)) :=
    (contDiff_const.mul contDiff_snd).sinh
  have hcos : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.cos (p.1 * (qBallFreq lam₁ - qBallFreq lam₂))) :=
    (contDiff_fst.mul contDiff_const).cos
  exact ((contDiff_const.mul hc₁).mul hc₂).sub (contDiff_const.mul ((hs₁.mul hs₂).add hcos))

/-- Global `C^∞` smoothness of `twoQBall lam₁ lam₂` on `ℝ × ℝ` whenever `|lam₁| < 1`,
`|lam₂| < 1`, and `lam₁ ≠ lam₂`. -/
@[fun_prop]
theorem contDiff_twoQBall {lam₁ lam₂ : ℝ} (h₁ : |lam₁| < 1) (h₂ : |lam₂| < 1)
    (hne : lam₁ ≠ lam₂) {n : WithTop ℕ∞} : ContDiff ℝ n (twoQBall lam₁ lam₂) := by
  have hcleared : twoQBall lam₁ lam₂ = fun p ↦
      twoQBallClearedNum lam₁ lam₂ p *
        Complex.ofRealCLM ((twoQBallClearedDen lam₁ lam₂ p)⁻¹) := by
    ext p
    rw [twoQBall_eq_cleared, div_eq_mul_inv, Complex.ofRealCLM_apply, Complex.ofReal_inv]
  rw [hcleared]
  have hnum : ContDiff ℝ n (twoQBallClearedNum lam₁ lam₂) :=
    contDiff_twoQBallClearedNum lam₁ lam₂
  have hinv : ContDiff ℝ n (fun p ↦ (twoQBallClearedDen lam₁ lam₂ p)⁻¹) :=
    (contDiff_twoQBallClearedDen lam₁ lam₂).inv fun p ↦
      (twoQBallClearedDen_pos h₁ h₂ hne p).ne'
  exact hnum.mul (Complex.ofRealCLM.contDiff.comp hinv)

/-- Under the beat-period resonance `(ω₁ - ω₂) * T = 2 * π * k`, the cleared denominator is
invariant under time translation `t ↦ t + T`. -/
theorem twoQBallClearedDen_time_shift {lam₁ lam₂ T : ℝ} {k : ℤ}
    (hT : (qBallFreq lam₁ - qBallFreq lam₂) * T = 2 * Real.pi * k) (p : ℝ × ℝ) :
    twoQBallClearedDen lam₁ lam₂ (p.1 + T, p.2) = twoQBallClearedDen lam₁ lam₂ p := by
  rw [twoQBallClearedDen_apply, twoQBallClearedDen_def]
  dsimp only
  have hcos : Real.cos ((p.1 + T) * (qBallFreq lam₁ - qBallFreq lam₂)) =
      Real.cos (p.1 * (qBallFreq lam₁ - qBallFreq lam₂)) := by
    rw [show (p.1 + T) * (qBallFreq lam₁ - qBallFreq lam₂) =
        p.1 * (qBallFreq lam₁ - qBallFreq lam₂) + (k : ℝ) * (2 * Real.pi) by linarith,
      Real.cos_add_int_mul_two_pi]
  rw [hcos]

/-- Under `(ω₁ - ω₂) * T = 2 * π * k`, the cleared numerator picks up a pure unit-modulus phase
`exp (I * ω₂ * T)` under time translation `t ↦ t + T`. -/
theorem twoQBallClearedNum_time_shift {lam₁ lam₂ T : ℝ} {k : ℤ}
    (hT : (qBallFreq lam₁ - qBallFreq lam₂) * T = 2 * Real.pi * k) (p : ℝ × ℝ) :
    twoQBallClearedNum lam₁ lam₂ (p.1 + T, p.2) =
      Complex.exp (Complex.I * (qBallFreq lam₂ * T : ℂ)) * twoQBallClearedNum lam₁ lam₂ p := by
  rw [twoQBallClearedNum_apply, twoQBallClearedNum_def]
  dsimp only
  set ω₁ := qBallFreq lam₁
  set ω₂ := qBallFreq lam₂
  have hphase1 : Complex.exp (Complex.I * (ω₁ : ℂ) * ((p.1 + T : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (ω₂ * T : ℂ)) *
        Complex.exp (Complex.I * (ω₁ : ℂ) * (p.1 : ℂ)) := by
    have hsplit : Complex.I * (ω₁ : ℂ) * ((p.1 + T : ℝ) : ℂ) =
        (Complex.I * (ω₂ * T : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I)) +
          Complex.I * (ω₁ : ℂ) * (p.1 : ℂ) := by
      have hTc : ((ω₁ - ω₂ : ℝ) : ℂ) * (T : ℂ) = (2 * Real.pi : ℂ) * (k : ℤ) := by
        exact_mod_cast hT
      push_cast at hTc ⊢
      linear_combination Complex.I * hTc
    rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hphase2 : Complex.exp (Complex.I * (ω₂ : ℂ) * ((p.1 + T : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (ω₂ * T : ℂ)) *
        Complex.exp (Complex.I * (ω₂ : ℂ) * (p.1 : ℂ)) := by
    rw [show Complex.I * (ω₂ : ℂ) * ((p.1 + T : ℝ) : ℂ) =
        Complex.I * (ω₂ * T : ℂ) + Complex.I * (ω₂ : ℂ) * (p.1 : ℂ) by push_cast; ring,
      Complex.exp_add]
  rw [hphase1, hphase2]
  push_cast
  ring

/-- **Time-shift phase covariance**: whenever `(qBallFreq lam₁ - qBallFreq lam₂) * T = 2 * π * k`,
`twoQBall lam₁ lam₂ (p.1 + T, p.2) = exp (I * qBallFreq lam₂ * T) * twoQBall lam₁ lam₂ p`. -/
theorem twoQBall_time_shift {lam₁ lam₂ T : ℝ} {k : ℤ}
    (hT : (qBallFreq lam₁ - qBallFreq lam₂) * T = 2 * Real.pi * k) (p : ℝ × ℝ) :
    twoQBall lam₁ lam₂ (p.1 + T, p.2) =
      Complex.exp (Complex.I * (qBallFreq lam₂ * T : ℂ)) * twoQBall lam₁ lam₂ p := by
  rw [twoQBall_eq_cleared, twoQBall_eq_cleared, twoQBallClearedNum_time_shift hT,
    twoQBallClearedDen_time_shift hT, mul_div_assoc]

/-- **Amplitude modulation periodicity**: whenever
`(qBallFreq lam₁ - qBallFreq lam₂) * T = 2 * π * k`, the modulus `‖twoQBall lam₁ lam₂ (t, x)‖`
is `T`-periodic in time `t`. -/
theorem norm_twoQBall_periodic {lam₁ lam₂ T : ℝ} {k : ℤ}
    (hT : (qBallFreq lam₁ - qBallFreq lam₂) * T = 2 * Real.pi * k) (p : ℝ × ℝ) :
    ‖twoQBall lam₁ lam₂ (p.1 + T, p.2)‖ = ‖twoQBall lam₁ lam₂ p‖ := by
  rw [twoQBall_time_shift hT, norm_mul]
  have hunit : ‖Complex.exp (Complex.I * (qBallFreq lam₂ * T : ℂ))‖ = 1 := by
    rw [show Complex.I * (qBallFreq lam₂ * T : ℂ) = ((qBallFreq lam₂ * T : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (qBallFreq lam₂ * T)
  rw [hunit, one_mul]

/-- Explicit modulation period `T = 2 * π / |qBallFreq lam₁ - qBallFreq lam₂|` for
`qBallFreq lam₁ ≠ qBallFreq lam₂`. -/
theorem norm_twoQBall_modPeriod {lam₁ lam₂ : ℝ} (hw : qBallFreq lam₁ ≠ qBallFreq lam₂)
    (p : ℝ × ℝ) :
    ‖twoQBall lam₁ lam₂ (p.1 + 2 * Real.pi / |qBallFreq lam₁ - qBallFreq lam₂|, p.2)‖ =
      ‖twoQBall lam₁ lam₂ p‖ := by
  set d := qBallFreq lam₁ - qBallFreq lam₂
  have hd : d ≠ 0 := sub_ne_zero.mpr hw
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · refine norm_twoQBall_periodic (k := -1) ?_ p
    rw [abs_of_neg hlt]
    field_simp [hlt.ne]
    ring
  · refine norm_twoQBall_periodic (k := 1) ?_ p
    rw [abs_of_pos hgt]
    field_simp [hgt.ne']
    ring

/-- Explicit modulation period `T = 2 * π / |qBallFreq lam₁ - qBallFreq lam₂|` for sub-unit
parameters with `lam₁ ^ 2 ≠ lam₂ ^ 2`. -/
theorem norm_twoQBall_modPeriod_of_sq_ne {lam₁ lam₂ : ℝ} (h₁ : lam₁ ^ 2 ≤ 1) (h₂ : lam₂ ^ 2 ≤ 1)
    (hsq : lam₁ ^ 2 ≠ lam₂ ^ 2) (p : ℝ × ℝ) :
    ‖twoQBall lam₁ lam₂ (p.1 + 2 * Real.pi / |qBallFreq lam₁ - qBallFreq lam₂|, p.2)‖ =
      ‖twoQBall lam₁ lam₂ p‖ :=
  norm_twoQBall_modPeriod (mt (qBallFreq_eq_iff h₁ h₂).mp hsq) p

end SmoothnessAndPeriodicity

end Papers.arxiv_2410_24109
