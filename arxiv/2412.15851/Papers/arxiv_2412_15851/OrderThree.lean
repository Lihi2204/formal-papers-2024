module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On the behavior of
   binary block-counting functions under addition", arXiv:2412.15851 (v1),
   https://arxiv.org/abs/2412.15851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_15851.MatrixRecurrence

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Cubic Exponential Remainder Bounds and Gaussian Fourier Inversion

Analytic estimates for Bartosz Sobolewski, *On the behavior of binary block-counting functions
under addition* (`arXiv:2412.15851v1`), under standard Lean axioms: the explicit constant
`orderThreeConst` (`\mathcal{K}(a, b, \theta_0)`) and degree-`≥ 3` Taylor remainder `expQuadRem3`
(`\exp(i a \theta + b \theta^2)_{\ge 3}`) bounding cubic remainders of complex quadratic
exponentials on `[-\theta_0, \theta_0]`; and Gaussian characteristic-function Fourier inversion and
improper tail estimates on `(\theta_0, \infty)` and `(-\infty, -\theta_0)`.

## Main declarations

- `Papers.«arxiv-2412.15851».orderThreeConst`, `Papers.«arxiv-2412.15851».orderThreeConst_nonneg`,
  `Papers.«arxiv-2412.15851».orderThreeConst_mono`,
  `Papers.«arxiv-2412.15851».orderThreeConst_two_twelve_le`
- `Papers.«arxiv-2412.15851».expQuadRem3`, `Papers.«arxiv-2412.15851».expQuadRem3_eq_add_tsum`,
  `Papers.«arxiv-2412.15851».tsum_pow_div_factorial_add_three_le`,
  `Papers.«arxiv-2412.15851».norm_expQuadRem3_le`,
  `Papers.«arxiv-2412.15851».norm_expQuadRem3_le_of_nonneg`
- `Papers.«arxiv-2412.15851».integrable_gaussian_charFun`,
  `Papers.«arxiv-2412.15851».gaussian_charFun_fourier_inversion`,
  `Papers.«arxiv-2412.15851».intervalIntegral_gaussian_charFun_eq`
- `Papers.«arxiv-2412.15851».integrableOn_exp_neg_mul_sq_Ioi`,
  `Papers.«arxiv-2412.15851».integral_exp_neg_mul_sq_Ioi_le`,
  `Papers.«arxiv-2412.15851».norm_integral_gaussian_charFun_Ioi_le`,
  `Papers.«arxiv-2412.15851».norm_integral_gaussian_charFun_Iio_le`

## Source correspondence

`Block_counting.tex` (`arXiv:2412.15851v1`):
- Section 3 (`\eqref{eq:main_term}`, lines 374–378): `integrable_gaussian_charFun`,
  `gaussian_charFun_fourier_inversion`, `intervalIntegral_gaussian_charFun_eq`.
- Section 3 (`\eqref{eq:tail_estimate}`, lines 381–389): `integrableOn_exp_neg_mul_sq_Ioi`,
  `integral_exp_neg_mul_sq_Ioi_le`, `norm_integral_gaussian_charFun_Ioi_le`,
  `norm_integral_gaussian_charFun_Iio_le`.
- Section 7 (`\label{lem:order_3}`, Lemma 7.1, lines 2155–2170, 2267, 2340–2355):
  `orderThreeConst`, `orderThreeConst_def`, `orderThreeConst_nonneg`, `orderThreeConst_mono`,
  `orderThreeConst_two_twelve_le`, `expQuadRem3`, `expQuadRem3_def`, `expQuadRem3_eq_add_tsum`,
  `tsum_pow_div_factorial_add_three_le`, `norm_expQuadRem3_le_of_nonneg`, `norm_expQuadRem3_le`.
-/

@[expose] public section

namespace Papers.arxiv_2412_15851

open MeasureTheory Set Filter
open scoped Topology

/-! ### 1. Cubic remainder bound for complex quadratic exponentials -/

/-- Explicit constant `K(a, b, θ₀)` bounding the degree-`≥ 3` Taylor remainder of
`exp(i a θ + b θ²)` for `|θ| ≤ θ₀`. -/
noncomputable def orderThreeConst (a b θ₀ : ℝ) : ℝ :=
  |a * b| + b ^ 2 / 2 * θ₀ +
    (|a| + |b| * θ₀) ^ 3 / 6 * Real.exp (|a| * θ₀ + |b| * θ₀ ^ 2)

/-- Definitional expansion of `orderThreeConst`. -/
theorem orderThreeConst_def (a b θ₀ : ℝ) :
    orderThreeConst a b θ₀ =
      |a * b| + b ^ 2 / 2 * θ₀ +
        (|a| + |b| * θ₀) ^ 3 / 6 * Real.exp (|a| * θ₀ + |b| * θ₀ ^ 2) := rfl

/-- Nonnegativity of `orderThreeConst a b θ₀` when `0 ≤ θ₀`. -/
theorem orderThreeConst_nonneg {a b θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) :
    0 ≤ orderThreeConst a b θ₀ := by
  rw [orderThreeConst_def]
  positivity

/-- Monotonicity of `orderThreeConst` with respect to upper bounds on `|a|` and `|b|`. -/
theorem orderThreeConst_mono {a₁ b₁ a₂ b₂ θ₀ : ℝ}
    (ha : |a₁| ≤ a₂) (hb : |b₁| ≤ b₂) (hθ₀ : 0 ≤ θ₀) :
    orderThreeConst a₁ b₁ θ₀ ≤ orderThreeConst a₂ b₂ θ₀ := by
  have ha₂ : 0 ≤ a₂ := (abs_nonneg a₁).trans ha
  have hb₂ : 0 ≤ b₂ := (abs_nonneg b₁).trans hb
  rw [orderThreeConst_def, orderThreeConst_def, abs_mul a₁ b₁, abs_mul a₂ b₂,
    abs_of_nonneg ha₂, abs_of_nonneg hb₂, ← sq_abs b₁]
  gcongr

/-- Numerical comparison `(5 / 3) * orderThreeConst 2 12 θ₀ ≤ orderThreeConst 3 19 θ₀` for
`0 ≤ θ₀`. -/
theorem orderThreeConst_two_twelve_le {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) :
    (5 / 3 : ℝ) * orderThreeConst 2 12 θ₀ ≤ orderThreeConst 3 19 θ₀ := by
  rw [orderThreeConst_def, orderThreeConst_def]
  have habs2 : |(2 : ℝ)| = 2 := by norm_num
  have habs12 : |(12 : ℝ)| = 12 := by norm_num
  have habs24 : |(2 : ℝ) * 12| = 24 := by norm_num
  have habs3 : |(3 : ℝ)| = 3 := by norm_num
  have habs19 : |(19 : ℝ)| = 19 := by norm_num
  have habs57 : |(3 : ℝ) * 19| = 57 := by norm_num
  rw [habs2, habs12, habs24, habs3, habs19, habs57]
  have hlin : (5 / 3 : ℝ) * (24 + 12 ^ 2 / 2 * θ₀) ≤ 57 + 19 ^ 2 / 2 * θ₀ := by linarith
  have hcub : (5 / 3 : ℝ) * ((2 + 12 * θ₀) ^ 3 / 6) ≤ (3 + 19 * θ₀) ^ 3 / 6 := by
    have hdiff :
        (3 + 19 * θ₀) ^ 3 / 6 - (5 / 3 : ℝ) * ((2 + 12 * θ₀) ^ 3 / 6) =
          41 / 18 + 91 / 2 * θ₀ + 603 / 2 * θ₀ ^ 2 + 3979 / 6 * θ₀ ^ 3 := by ring
    have hnn : 0 ≤ 41 / 18 + 91 / 2 * θ₀ + 603 / 2 * θ₀ ^ 2 + 3979 / 6 * θ₀ ^ 3 := by positivity
    linarith
  have hexp : Real.exp (2 * θ₀ + 12 * θ₀ ^ 2) ≤ Real.exp (3 * θ₀ + 19 * θ₀ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hprod :
      (5 / 3 : ℝ) * ((2 + 12 * θ₀) ^ 3 / 6) * Real.exp (2 * θ₀ + 12 * θ₀ ^ 2) ≤
        (3 + 19 * θ₀) ^ 3 / 6 * Real.exp (3 * θ₀ + 19 * θ₀ ^ 2) :=
    mul_le_mul hcub hexp (Real.exp_nonneg _) (by positivity)
  linarith

/-- Degree-`≥ 3` Taylor remainder `exp(i a θ + b θ²)_{≥ 3}` obtained by subtracting the
quadratic Taylor polynomial in `θ` from `exp(i a θ + b θ²)`. -/
noncomputable def expQuadRem3 (a b θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ) + (b : ℂ) * (θ : ℂ) ^ 2) -
    (1 + Complex.I * (a : ℂ) * (θ : ℂ) + (((b - a ^ 2 / 2 : ℝ) : ℂ)) * (θ : ℂ) ^ 2)

/-- Definitional expansion of `expQuadRem3`. -/
theorem expQuadRem3_def (a b θ : ℝ) :
    expQuadRem3 a b θ =
      Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ) + (b : ℂ) * (θ : ℂ) ^ 2) -
        (1 + Complex.I * (a : ℂ) * (θ : ℂ) + (((b - a ^ 2 / 2 : ℝ) : ℂ)) * (θ : ℂ) ^ 2) := rfl

/-- Exact decomposition of `expQuadRem3 a b θ` into the cubic and quartic contributions from the
quadratic exponential series term together with the exponential series tail of order `≥ 3`. -/
theorem expQuadRem3_eq_add_tsum (a b θ : ℝ) :
    expQuadRem3 a b θ =
      Complex.I * (a : ℂ) * (b : ℂ) * (θ : ℂ) ^ 3 +
        ((b ^ 2 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 4 +
        ∑' n : ℕ,
          (Complex.I * (a : ℂ) * (θ : ℂ) + (b : ℂ) * (θ : ℂ) ^ 2) ^ (n + 3) /
            ((n + 3).factorial : ℂ) := by
  set z : ℂ := Complex.I * (a : ℂ) * (θ : ℂ) + (b : ℂ) * (θ : ℂ) ^ 2
  have hexp : Complex.exp z = ∑' n : ℕ, z ^ n / (n.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hsplit := (NormedSpace.expSeries_div_summable z).sum_add_tsum_nat_add 3
  rw [expQuadRem3_def, hexp, ← hsplit]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
  have hfac2 : ((Nat.factorial 2 : ℕ) : ℂ) = 2 := by norm_num
  rw [hfac2]
  have hpoly :
      1 + z + z ^ 2 / 2 -
          (1 + Complex.I * (a : ℂ) * (θ : ℂ) + (((b - a ^ 2 / 2 : ℝ) : ℂ)) * (θ : ℂ) ^ 2) =
        Complex.I * (a : ℂ) * (b : ℂ) * (θ : ℂ) ^ 3 + ((b ^ 2 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 4 := by
    simp only [z]
    push_cast
    linear_combination ((a : ℂ) ^ 2 * (θ : ℂ) ^ 2 / 2) * Complex.I_sq
  linear_combination hpoly

private lemma six_mul_factorial_le (n : ℕ) : 6 * n.factorial ≤ (n + 3).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      6 * (n + 1).factorial = (n + 1) * (6 * n.factorial) := by
        rw [Nat.factorial_succ]
        ring
      _ ≤ (n + 4) * (n + 3).factorial := Nat.mul_le_mul (by omega) ih
      _ = (n + 1 + 3).factorial := (Nat.factorial_succ (n + 3)).symm

/-- Real exponential Taylor tail inequality `∑_{n ≥ 3} x^n / n! ≤ (x³ / 6) exp(x)` for `0 ≤ x`. -/
theorem tsum_pow_div_factorial_add_three_le {x : ℝ} (hx : 0 ≤ x) :
    (∑' n : ℕ, x ^ (n + 3) / ((n + 3).factorial : ℝ)) ≤ x ^ 3 / 6 * Real.exp x := by
  have hsum_lhs : Summable (fun n : ℕ ↦ x ^ (n + 3) / ((n + 3).factorial : ℝ)) :=
    (summable_nat_add_iff 3).mpr (NormedSpace.expSeries_div_summable x)
  have hsum_rhs : Summable (fun n : ℕ ↦ x ^ 3 / 6 * (x ^ n / (n.factorial : ℝ))) :=
    (NormedSpace.expSeries_div_summable x).mul_left (x ^ 3 / 6)
  have hterm : ∀ n : ℕ,
      x ^ (n + 3) / ((n + 3).factorial : ℝ) ≤ x ^ 3 / 6 * (x ^ n / (n.factorial : ℝ)) := by
    intro n
    have hfac : (6 * (n.factorial : ℝ)) ≤ ((n + 3).factorial : ℝ) := by
      exact_mod_cast six_mul_factorial_le n
    calc
      x ^ (n + 3) / ((n + 3).factorial : ℝ)
          ≤ x ^ (n + 3) / (6 * (n.factorial : ℝ)) :=
        div_le_div_of_nonneg_left (pow_nonneg hx _)
          (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos n))) hfac
      _ = x ^ 3 / 6 * (x ^ n / (n.factorial : ℝ)) := by ring
  calc
    (∑' n : ℕ, x ^ (n + 3) / ((n + 3).factorial : ℝ))
        ≤ ∑' n : ℕ, x ^ 3 / 6 * (x ^ n / (n.factorial : ℝ)) :=
      hsum_lhs.tsum_le_tsum hterm hsum_rhs
    _ = x ^ 3 / 6 * ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := tsum_mul_left
    _ = x ^ 3 / 6 * Real.exp x := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Upper bound `‖expQuadRem3 a b θ‖ ≤ orderThreeConst a b θ₀ * |θ|³` for `0 ≤ θ₀` and
`|θ| ≤ θ₀`. -/
theorem norm_expQuadRem3_le_of_nonneg {a b θ₀ θ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ : |θ| ≤ θ₀) :
    ‖expQuadRem3 a b θ‖ ≤ orderThreeConst a b θ₀ * |θ| ^ 3 := by
  set z : ℂ := Complex.I * (a : ℂ) * (θ : ℂ) + (b : ℂ) * (θ : ℂ) ^ 2
  have hz_norm : ‖z‖ ≤ (|a| + |b| * θ₀) * |θ| := by
    calc
      ‖z‖ ≤ ‖Complex.I * (a : ℂ) * (θ : ℂ)‖ + ‖(b : ℂ) * (θ : ℂ) ^ 2‖ := norm_add_le _ _
      _ = |a| * |θ| + |b| * |θ| ^ 2 := by
        simp [Complex.norm_real]
      _ = (|a| + |b| * |θ|) * |θ| := by ring
      _ ≤ (|a| + |b| * θ₀) * |θ| := by gcongr
  have hz_exp : ‖z‖ ≤ |a| * θ₀ + |b| * θ₀ ^ 2 := by
    calc
      ‖z‖ ≤ (|a| + |b| * θ₀) * |θ| := hz_norm
      _ ≤ (|a| + |b| * θ₀) * θ₀ := by gcongr
      _ = |a| * θ₀ + |b| * θ₀ ^ 2 := by ring
  have h1 : ‖Complex.I * (a : ℂ) * (b : ℂ) * (θ : ℂ) ^ 3‖ = |a * b| * |θ| ^ 3 := by
    simp [Complex.norm_real, abs_mul, mul_assoc]
  have h2 : ‖((b ^ 2 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 4‖ ≤ b ^ 2 / 2 * θ₀ * |θ| ^ 3 := by
    have h2eq : ‖((b ^ 2 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 4‖ = b ^ 2 / 2 * |θ| * |θ| ^ 3 := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ b ^ 2 / 2),
        norm_pow, Complex.norm_real, Real.norm_eq_abs]
      ring
    rw [h2eq]
    gcongr
  have h3 :
      ‖∑' n : ℕ, z ^ (n + 3) / ((n + 3).factorial : ℂ)‖ ≤
        (|a| + |b| * θ₀) ^ 3 / 6 * Real.exp (|a| * θ₀ + |b| * θ₀ ^ 2) * |θ| ^ 3 := by
    have hsum_norm : Summable (fun n : ℕ ↦ ‖z ^ (n + 3) / ((n + 3).factorial : ℂ)‖) :=
      (summable_nat_add_iff 3).mpr (NormedSpace.norm_expSeries_div_summable z)
    calc
      ‖∑' n : ℕ, z ^ (n + 3) / ((n + 3).factorial : ℂ)‖
          ≤ ∑' n : ℕ, ‖z ^ (n + 3) / ((n + 3).factorial : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' n : ℕ, ‖z‖ ^ (n + 3) / ((n + 3).factorial : ℝ) := by
        congr 1 with n
        rw [norm_div, norm_pow, Complex.norm_natCast]
      _ ≤ ‖z‖ ^ 3 / 6 * Real.exp ‖z‖ := tsum_pow_div_factorial_add_three_le (norm_nonneg z)
      _ ≤ ((|a| + |b| * θ₀) * |θ|) ^ 3 / 6 * Real.exp (|a| * θ₀ + |b| * θ₀ ^ 2) := by
        have hpow : ‖z‖ ^ 3 / 6 ≤ ((|a| + |b| * θ₀) * |θ|) ^ 3 / 6 := by gcongr
        exact mul_le_mul hpow (Real.exp_le_exp.mpr hz_exp) (Real.exp_nonneg _) (by positivity)
      _ = (|a| + |b| * θ₀) ^ 3 / 6 * Real.exp (|a| * θ₀ + |b| * θ₀ ^ 2) * |θ| ^ 3 := by ring
  rw [expQuadRem3_eq_add_tsum, orderThreeConst_def]
  calc
    ‖Complex.I * (a : ℂ) * (b : ℂ) * (θ : ℂ) ^ 3 + ((b ^ 2 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 4 +
        ∑' n : ℕ, z ^ (n + 3) / ((n + 3).factorial : ℂ)‖
        ≤ (‖Complex.I * (a : ℂ) * (b : ℂ) * (θ : ℂ) ^ 3‖ +
            ‖((b ^ 2 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 4‖) +
          ‖∑' n : ℕ, z ^ (n + 3) / ((n + 3).factorial : ℂ)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (|a * b| * |θ| ^ 3 + b ^ 2 / 2 * θ₀ * |θ| ^ 3) +
          (|a| + |b| * θ₀) ^ 3 / 6 * Real.exp (|a| * θ₀ + |b| * θ₀ ^ 2) * |θ| ^ 3 := by
      linarith
    _ = (|a * b| + b ^ 2 / 2 * θ₀ +
          (|a| + |b| * θ₀) ^ 3 / 6 * Real.exp (|a| * θ₀ + |b| * θ₀ ^ 2)) * |θ| ^ 3 := by ring

/-- Upper bound `‖expQuadRem3 a b θ‖ ≤ orderThreeConst a b θ₀ * |θ|³` for `0 < θ₀` and
`|θ| ≤ θ₀`. -/
theorem norm_expQuadRem3_le {a b θ₀ θ : ℝ} (hθ₀ : 0 < θ₀) (hθ : |θ| ≤ θ₀) :
    ‖expQuadRem3 a b θ‖ ≤ orderThreeConst a b θ₀ * |θ| ^ 3 :=
  norm_expQuadRem3_le_of_nonneg hθ₀.le hθ

/-! ### 2. Gaussian characteristic-function Fourier inversion and tail bounds -/

/-- Integrability of the modulated Gaussian characteristic integrand
`θ ↦ exp(-(v / 2) θ²) e(-x θ)` on `ℝ` for `0 < v`. -/
theorem integrable_gaussian_charFun {v : ℝ} (hv : 0 < v) (x : ℝ) :
    MeasureTheory.Integrable
      (fun θ : ℝ ↦ Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) * expI (-x * θ)) := by
  have hb : 0 < (((v / 2 : ℝ) : ℂ)).re := by simpa using half_pos hv
  have hfun :
      (fun θ : ℝ ↦ Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) * expI (-x * θ)) =
        fun θ : ℝ ↦
          Complex.exp
            (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2 + -(Complex.I * (x : ℂ)) * (θ : ℂ) + 0) := by
    ext θ
    rw [expI_def, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun]
  exact integrable_cexp_quadratic hb (-(Complex.I * (x : ℂ))) 0

/-- Fourier inversion formula for the centered normal characteristic function `exp(-(v / 2) θ²)`,
recovering the normal density `(2π v)^{-1/2} exp(-x² / (2v))` for `0 < v`. -/
theorem gaussian_charFun_fourier_inversion {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ θ : ℝ, Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) * expI (-x * θ)) =
      (((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-x ^ 2 / (2 * v)) : ℝ) : ℂ) := by
  have hb : 0 < (((v / 2 : ℝ) : ℂ)).re := by simpa using half_pos hv
  have hfun :
      (fun θ : ℝ ↦ Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) * expI (-x * θ)) =
        fun θ : ℝ ↦
          Complex.exp (Complex.I * ((-x : ℝ) : ℂ) * (θ : ℂ)) *
            Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) := by
    ext θ
    rw [expI_def, mul_comm]
    congr 2
    push_cast
    ring
  rw [hfun, fourierIntegral_gaussian hb ((-x : ℝ) : ℂ)]
  have hquot :
      ((Real.pi : ℂ) / ((v / 2 : ℝ) : ℂ)) = (((2 * Real.pi / v : ℝ) : ℂ)) := by
    push_cast
    field_simp
  have hcpow :
      (((2 * Real.pi / v : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (2 * Real.pi / v) : ℝ) : ℂ) := by
    have hnn : 0 ≤ 2 * Real.pi / v := by positivity
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hnn]
    congr 1
    norm_num
  have hexp :
      Complex.exp (-((-x : ℝ) : ℂ) ^ 2 / (4 * ((v / 2 : ℝ) : ℂ))) =
        ((Real.exp (-x ^ 2 / (2 * v)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    have hv0 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    field_simp
    ring
  have hsqrt :
      1 / (2 * Real.pi) * Real.sqrt (2 * Real.pi / v) = 1 / Real.sqrt (2 * Real.pi * v) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hs1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi).ne'
    have hs2 : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    rw [Real.sqrt_div h2pi.le, Real.sqrt_mul h2pi.le]
    field_simp
    nlinarith [Real.sq_sqrt h2pi.le]
  rw [hquot, hcpow, hexp]
  have hcast : (1 / (2 * Real.pi) : ℂ) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) := by push_cast; rfl
  rw [hcast, ← mul_assoc, ← Complex.ofReal_mul, hsqrt, ← Complex.ofReal_mul]

/-- Truncated Fourier inversion decomposition on `[-θ₀, θ₀]`, expressing the finite-interval
Gaussian integral as the normal density minus the upper and lower tail integrals. -/
theorem intervalIntegral_gaussian_charFun_eq {v θ₀ : ℝ} (hv : 0 < v) (hθ₀ : 0 ≤ θ₀) (x : ℝ) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ θ in -θ₀..θ₀, Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) * expI (-x * θ)) =
      (((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-x ^ 2 / (2 * v)) : ℝ) : ℂ) -
        (1 / (2 * Real.pi) : ℂ) *
          ((∫ θ in Set.Ioi θ₀, Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) * expI (-x * θ)) +
            (∫ θ in Set.Iio (-θ₀),
              Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) * expI (-x * θ))) := by
  set f : ℝ → ℂ :=
    fun θ ↦ Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) * expI (-x * θ)
  have hf : Integrable f := integrable_gaussian_charFun hv x
  have hle : -θ₀ ≤ θ₀ := by linarith
  have hsplit1 : (∫ θ : ℝ, f θ) = (∫ θ in Iic θ₀, f θ) + ∫ θ in Ioi θ₀, f θ := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := θ₀),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn]
  have hsplit2 : (∫ θ in Iic θ₀, f θ) = (∫ θ in Iio (-θ₀), f θ) + ∫ θ in -θ₀..θ₀, f θ := by
    rw [intervalIntegral.integral_of_le hle, ← integral_Iic_eq_integral_Iio,
      ← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf.integrableOn hf.integrableOn,
      Iic_union_Ioc_eq_Iic hle]
  rw [← gaussian_charFun_fourier_inversion hv x]
  change (1 / (2 * Real.pi) : ℂ) * (∫ θ in -θ₀..θ₀, f θ) =
    (1 / (2 * Real.pi) : ℂ) * (∫ θ : ℝ, f θ) -
      (1 / (2 * Real.pi) : ℂ) * ((∫ θ in Ioi θ₀, f θ) + ∫ θ in Iio (-θ₀), f θ)
  rw [hsplit1, hsplit2]
  ring

/-- Integrability of `θ ↦ exp(-c θ²)` on `(θ₀, ∞)` for `0 < c`. -/
theorem integrableOn_exp_neg_mul_sq_Ioi {c : ℝ} (hc : 0 < c) (θ₀ : ℝ) :
    MeasureTheory.IntegrableOn (fun θ : ℝ ↦ Real.exp (-c * θ ^ 2)) (Set.Ioi θ₀) :=
  (integrable_exp_neg_mul_sq hc).integrableOn

/-- Upper-tail Gaussian integral bound `∫_{θ₀}^∞ exp(-c θ²) dθ ≤ (2 c θ₀)⁻¹ exp(-c θ₀²)` for
`0 < c` and `0 < θ₀`. -/
theorem integral_exp_neg_mul_sq_Ioi_le {c θ₀ : ℝ} (hc : 0 < c) (hθ₀ : 0 < θ₀) :
    (∫ θ in Set.Ioi θ₀, Real.exp (-c * θ ^ 2)) ≤
      1 / (2 * c * θ₀) * Real.exp (-c * θ₀ ^ 2) := by
  let g : ℝ → ℝ := fun θ ↦ -(1 / (2 * c * θ₀)) * Real.exp (-c * θ ^ 2)
  let g' : ℝ → ℝ := fun θ ↦ θ / θ₀ * Real.exp (-c * θ ^ 2)
  have hderiv : ∀ θ ∈ Ici θ₀, HasDerivAt g (g' θ) θ := by
    intro θ _
    refine (((hasDerivAt_pow 2 θ).const_mul (-c)).exp.const_mul
      (-(1 / (2 * c * θ₀)))).congr_deriv ?_
    simp only [g', Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hc0 : c ≠ 0 := hc.ne'
    have hθ0 : θ₀ ≠ 0 := hθ₀.ne'
    field_simp
  have hg'_nonneg : ∀ θ ∈ Ioi θ₀, 0 ≤ g' θ := by
    intro θ hθ
    have hθpos : 0 < θ := hθ₀.trans hθ
    dsimp [g']
    positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hquad : Tendsto (fun θ : ℝ ↦ c * θ ^ 2) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hc).mpr (tendsto_pow_atTop (by norm_num))
    have hexp : Tendsto (fun θ : ℝ ↦ Real.exp (-c * θ ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hquad)
    simpa only [g, mul_zero] using hexp.const_mul (-(1 / (2 * c * θ₀)))
  have hg'_int : IntegrableOn g' (Ioi θ₀) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nonneg hlim
  have hg'_val : ∫ θ in Ioi θ₀, g' θ = 1 / (2 * c * θ₀) * Real.exp (-c * θ₀ ^ 2) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nonneg hlim]
    simp [g]
  rw [← hg'_val]
  refine setIntegral_mono_on (integrableOn_exp_neg_mul_sq_Ioi hc θ₀) hg'_int measurableSet_Ioi
    (fun θ hθ ↦ ?_)
  dsimp [g']
  have hdiv : 1 ≤ θ / θ₀ := (one_le_div hθ₀).mpr hθ.out.le
  calc
    Real.exp (-c * θ ^ 2) = 1 * Real.exp (-c * θ ^ 2) := (one_mul _).symm
    _ ≤ θ / θ₀ * Real.exp (-c * θ ^ 2) :=
      mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)

/-- Upper-tail norm estimate for the Gaussian characteristic-function integral on `(θ₀, ∞)`. -/
theorem norm_integral_gaussian_charFun_Ioi_le {v θ₀ : ℝ} (hv : 0 < v) (hθ₀ : 0 < θ₀) (x : ℝ) :
    ‖∫ θ in Set.Ioi θ₀, Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) * expI (-x * θ)‖ ≤
      1 / (v * θ₀) * Real.exp (-(v / 2) * θ₀ ^ 2) := by
  calc
    ‖∫ θ in Ioi θ₀, Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) * expI (-x * θ)‖
        ≤ ∫ θ in Ioi θ₀, ‖Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) * expI (-x * θ)‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ θ in Ioi θ₀, Real.exp (-(v / 2) * θ ^ 2) := by
      congr 1 with θ
      rw [norm_mul, norm_expI, mul_one, norm_cexp_neg_mul_sq ((v / 2 : ℝ) : ℂ) θ]
      simp
    _ ≤ 1 / (2 * (v / 2) * θ₀) * Real.exp (-(v / 2) * θ₀ ^ 2) :=
      integral_exp_neg_mul_sq_Ioi_le (half_pos hv) hθ₀
    _ = 1 / (v * θ₀) * Real.exp (-(v / 2) * θ₀ ^ 2) := by ring

/-- Lower-tail norm estimate for the Gaussian characteristic-function integral on `(-∞, -θ₀)`. -/
theorem norm_integral_gaussian_charFun_Iio_le {v θ₀ : ℝ} (hv : 0 < v) (hθ₀ : 0 < θ₀) (x : ℝ) :
    ‖∫ θ in Set.Iio (-θ₀), Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) * expI (-x * θ)‖ ≤
      1 / (v * θ₀) * Real.exp (-(v / 2) * θ₀ ^ 2) := by
  rw [← integral_Iic_eq_integral_Iio,
    ← integral_comp_neg_Ioi θ₀
      (fun θ ↦ Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) * expI (-x * θ))]
  have heq :
      (fun θ : ℝ ↦ Complex.exp (-((v / 2 : ℝ) : ℂ) * ((-θ : ℝ) : ℂ) ^ 2) * expI (-x * -θ)) =
        fun θ : ℝ ↦ Complex.exp (-((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) * expI (-(-x) * θ) := by
    ext θ
    congr 2
    · push_cast
      ring
    · ring
  rw [heq]
  exact norm_integral_gaussian_charFun_Ioi_le hv hθ₀ (-x)

end Papers.arxiv_2412_15851
