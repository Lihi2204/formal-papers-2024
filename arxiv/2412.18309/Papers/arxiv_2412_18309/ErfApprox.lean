module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Simple Quantum Gradient
   Descent Without Coherent Oracle Access", arXiv:2412.18309, https://arxiv.org/abs/2412.18309.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2412_18309.QSP

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev-Gaussian Polynomial Approximation of the Error Function

This module constructs the odd polynomial approximation of `γ x` on `(0, (1 - δ) / γ]` with degree
`O((γ / δ) log(γ / ε))` needed for uniform singular value amplification (Gilyén–Su–Low–Wiebe 2019
Lemma 14 / Theorem 30, `main.tex:810-826`), via Chebyshev–Gaussian approximation of the error
function under standard Lean axioms.

## Main results
- `exists_odd_poly_approx_linear`: odd real polynomial `P` of degree `O((γ / δ) log(γ / ε))`
  bounded by `1` on `[-1, 1]` and approximating `γ x` to relative error `ε` on `(0, (1 - δ) / γ]`.
-/

namespace Papers.arxiv_2412_18309

open Polynomial MeasureTheory Set

public section

section ErfAndChebyshevApproximation

/-- Scaled Gaussian error function `erf(u) = (2 / √π) ∫₀ᵘ exp(-t²) dt`. -/
noncomputable def errFn (u : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..u, Real.exp (-(t ^ 2))

theorem errFn_neg (u : ℝ) : errFn (-u) = -errFn u := by
  unfold errFn
  have h1 : (∫ t in (0 : ℝ)..(-u), Real.exp (-(t ^ 2))) =
      ∫ t in (0 : ℝ)..(-u), (fun s : ℝ ↦ Real.exp (-(s ^ 2))) (-t) := by
    congr 1; ext t; dsimp only; ring_nf
  rw [h1, intervalIntegral.integral_comp_neg (f := fun s : ℝ ↦ Real.exp (-(s ^ 2)))]
  simp only [neg_zero, neg_neg, intervalIntegral.integral_symm (0 : ℝ) u]
  ring

private theorem errFn_zero : errFn 0 = 0 := by
  simp [errFn]

private theorem integrable_exp_neg_sq : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2))) := by
  have h := integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  simpa using h

private theorem integral_Ioi_zero_exp_neg_sq :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
  have h := integral_gaussian_Ioi (1 : ℝ)
  simpa using h

private theorem one_sub_errFn_eq_tail {u : ℝ} (hu : 0 ≤ u) :
    1 - errFn u = (2 / Real.sqrt Real.pi) * ∫ t in Ioi u, Real.exp (-(t ^ 2)) := by
  have hsub := intervalIntegral.integral_Ioi_sub_Ioi
    (integrable_exp_neg_sq.integrableOn (s := Ioi 0)) hu
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  unfold errFn
  rw [← hsub, integral_Ioi_zero_exp_neg_sq]
  field_simp [hpi]
  ring

theorem errFn_le_one_of_nonneg {u : ℝ} (hu : 0 ≤ u) : errFn u ≤ 1 := by
  have htail := one_sub_errFn_eq_tail hu
  have hnonneg : 0 ≤ ∫ t in Ioi u, Real.exp (-(t ^ 2)) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ (Real.exp_pos _).le
  have hcoef : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
  linarith [mul_nonneg hcoef hnonneg]

theorem errFn_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ errFn u := by
  unfold errFn
  have hint : 0 ≤ ∫ t in (0 : ℝ)..u, Real.exp (-(t ^ 2)) :=
    intervalIntegral.integral_nonneg hu fun t _ ↦ (Real.exp_pos _).le
  exact mul_nonneg (by positivity) hint

theorem errFn_mono : Monotone errFn := by
  intro a b hab
  unfold errFn
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (integrable_exp_neg_sq.intervalIntegrable (a := 0) (b := a))
    (integrable_exp_neg_sq.intervalIntegrable (a := a) (b := b))
  have h2 : 0 ≤ ∫ t in a..b, Real.exp (-(t ^ 2)) :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ (Real.exp_pos _).le
  linarith

theorem abs_errFn_le_one (u : ℝ) : |errFn u| ≤ 1 := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg (errFn_nonneg hu)]
    exact errFn_le_one_of_nonneg hu
  · have hneg : 0 ≤ -u := neg_nonneg.mpr hu
    rw [abs_le]
    have h1 := errFn_le_one_of_nonneg hneg
    have h2 := errFn_nonneg hneg
    rw [errFn_neg] at h1 h2
    constructor <;> linarith

theorem one_sub_errFn_le_exp_neg_sq {u : ℝ} (hu : 0 ≤ u) :
    1 - errFn u ≤ Real.exp (-(u ^ 2)) := by
  rw [one_sub_errFn_eq_tail hu]
  have hshift : ∫ t in Ioi u, Real.exp (-(t ^ 2)) =
      ∫ s in Ioi (0 : ℝ), Real.exp (-((u + s) ^ 2)) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    rw [← MeasureTheory.integral_add_left_eq_self
      (fun t : ℝ ↦ (Ioi u).indicator (fun x ↦ Real.exp (-(x ^ 2))) t) u]
    congr 1
    ext s
    by_cases hs : 0 < s
    · have hus : u < u + s := by linarith
      simp [Set.indicator, Set.mem_Ioi, hs, hus]
    · have hus : ¬ (u < u + s) := by linarith
      simp [Set.indicator, Set.mem_Ioi, hs, hus]
  have hle : ∫ s in Ioi (0 : ℝ), Real.exp (-((u + s) ^ 2)) ≤
      ∫ s in Ioi (0 : ℝ), Real.exp (-(u ^ 2)) * Real.exp (-(s ^ 2)) := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi ?_
    · have hcomp : Integrable (fun s : ℝ ↦ Real.exp (-((u + s) ^ 2))) := by
        simpa [add_comm] using integrable_exp_neg_sq.comp_add_right u
      exact hcomp.integrableOn
    · exact (integrable_exp_neg_sq.const_mul (Real.exp (-(u ^ 2)))).integrableOn
    · intro s hs
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hs0 : 0 ≤ s := le_of_lt (Set.mem_Ioi.mp hs)
      nlinarith [mul_nonneg hu hs0]
  rw [hshift]
  have hmul : ∫ s in Ioi (0 : ℝ), Real.exp (-(u ^ 2)) * Real.exp (-(s ^ 2)) =
      Real.exp (-(u ^ 2)) * (Real.sqrt Real.pi / 2) := by
    rw [integral_const_mul, integral_Ioi_zero_exp_neg_sq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc
    (2 / Real.sqrt Real.pi) * ∫ s in Ioi (0 : ℝ), Real.exp (-((u + s) ^ 2))
      ≤ (2 / Real.sqrt Real.pi) * (Real.exp (-(u ^ 2)) * (Real.sqrt Real.pi / 2)) := by
          rw [← hmul]
          exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = Real.exp (-(u ^ 2)) := by field_simp [hpi]

private theorem errFn_mul_eq_integral (k : ℝ) (y : ℝ) :
    errFn (k * y) =
      (2 * k / Real.sqrt Real.pi) * ∫ s in (0 : ℝ)..y, Real.exp (-(k ^ 2 * s ^ 2)) := by
  unfold errFn
  have hcomp := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := y) (c := k)
    (f := fun t : ℝ ↦ Real.exp (-(t ^ 2)))
  simp only [mul_zero] at hcomp
  have hfun : (fun s : ℝ ↦ Real.exp (-((k * s) ^ 2))) =
      (fun s : ℝ ↦ Real.exp (-(k ^ 2 * s ^ 2))) := by
    ext s; congr 1; ring
  rw [hfun] at hcomp
  rw [← hcomp]
  ring

/-- Hyperbolic cosine quadratic upper bound `cosh t - 1 ≤ t²` on `[0, 1]`. -/
private theorem cosh_sub_one_le_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.cosh t - 1 ≤ t ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ 2 + 2 * x ^ 2 - Real.exp x - Real.exp (-x)
  let g' : ℝ → ℝ := fun x ↦ 4 * x - Real.exp x + Real.exp (-x)
  let g'' : ℝ → ℝ := fun x ↦ 4 - Real.exp x - Real.exp (-x)
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g' (g'' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 x := by
      simpa using (hasDerivAt_id' x).const_mul (4 : ℝ)
    have h2 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have h3 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have htot := (h1.sub h2).add h3
    convert htot using 1
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have h0 : HasDerivAt (fun _ : ℝ ↦ (2 : ℝ)) 0 x := hasDerivAt_const x 2
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (4 * x) x := by
      have := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
      convert this using 1; ring
    have h2 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have h3 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have htot := ((h0.add h1).sub h2).sub h3
    convert htot using 1
    dsimp only [g']; ring
  have hg''_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g'' x := by
    intro x hx
    have he1 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx.2
    have he2 : Real.exp (-x) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [hx.1])
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    dsimp only [g'']; linarith
  have hg'_mono : MonotoneOn g' (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun x ↦ (hg'_deriv x).continuousAt).continuousOn
    · exact fun x _ ↦ (hg'_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg'_deriv x).deriv]
      exact hg''_nonneg x (interior_subset hx)
  have hg'_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g' x := by
    intro x hx
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]
    exact hg'_mono ⟨le_rfl, zero_le_one⟩ hx hx.1
  have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun x ↦ (hg_deriv x).continuousAt).continuousOn
    · exact fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg_deriv x).deriv]
      exact hg'_nonneg x (interior_subset hx)
  have hg0 : g 0 = 0 := by simp [g]; norm_num
  have hgt : 0 ≤ g t := by
    rw [← hg0]; exact hg_mono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  rw [Real.cosh_eq]
  dsimp only [g] at hgt
  linarith

/-- Binomial cosine power identity `(cos ψ)^r = 2⁻ʳ ∑_{m=0}^r C(r, m) cos((2m - r) ψ)`. -/
private theorem cos_pow_eq_sum_choose (r : ℕ) (ψ : ℝ) :
    Real.cos ψ ^ r =
      (2 : ℝ)⁻¹ ^ r *
        ∑ m ∈ Finset.range (r + 1),
          (Nat.choose r m : ℝ) * Real.cos (((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ) * ψ) := by
  have hcos : (Real.cos ψ : ℂ) =
      (2 : ℂ)⁻¹ * (Complex.exp ((ψ : ℂ) * Complex.I) + Complex.exp (-((ψ : ℂ) * Complex.I))) := by
    have h1 : Complex.exp ((ψ : ℂ) * Complex.I) =
        (Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h2 : Complex.exp (-((ψ : ℂ) * Complex.I)) =
        (Real.cos ψ : ℂ) - (Real.sin ψ : ℂ) * Complex.I := by
      rw [show -((ψ : ℂ) * Complex.I) = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [h1, h2]; ring
  have hpow : ((Real.cos ψ : ℂ)) ^ r =
      ((2 : ℂ)⁻¹) ^ r *
        ∑ m ∈ Finset.range (r + 1),
          (Nat.choose r m : ℂ) *
            Complex.exp ((((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ) * ψ : ℂ) * Complex.I) := by
    rw [hcos, mul_pow, add_pow]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [mul_comm _ (Nat.choose r m : ℂ)]
    congr 2
    have hsub : ((r - m : ℕ) : ℂ) = (r : ℂ) - (m : ℂ) := Nat.cast_sub hmr
    rw [hsub]
    push_cast
    ring
  have hre := congrArg Complex.re hpow
  have hlhs : (((Real.cos ψ : ℂ)) ^ r).re = Real.cos ψ ^ r := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hlhs] at hre
  have h2r : (((2 : ℂ)⁻¹) ^ r) = (((2 : ℝ)⁻¹ ^ r : ℝ) : ℂ) := by push_cast; rfl
  rw [h2r, Complex.re_ofReal_mul, Complex.re_sum] at hre
  rw [hre]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcm : (Nat.choose r m : ℂ) = ((Nat.choose r m : ℝ) : ℂ) := by push_cast; rfl
  have harg : ((((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ) * ψ : ℂ)) =
      ((((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ) * ψ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcm, Complex.re_ofReal_mul, harg, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

/-- Identity `(-1)^j T_{2j}(sin θ) = cos(2 j θ)` for all `j : ℕ`, `θ : ℝ`. -/
private theorem neg_one_pow_mul_chebyshev_T_sin (j : ℕ) (θ : ℝ) :
    (-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (Real.sin θ) =
      Real.cos ((2 * j : ℝ) * θ) := by
  rw [← Real.cos_pi_div_two_sub θ]
  have hT := Chebyshev.T_real_cos (n := (2 * j : ℤ)) (θ := Real.pi / 2 - θ)
  rw [hT]
  have harg : ((2 * j : ℤ) : ℝ) * (Real.pi / 2 - θ) = (j : ℝ) * Real.pi - (2 * j : ℝ) * θ := by
    push_cast; ring
  rw [harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]
  rw [← mul_assoc, ← pow_add, show j + j = 2 * j by omega, pow_mul]
  norm_num

/-- Uniform bound `|T_n(x)| ≤ 1` for `x ∈ [-1, 1]`. -/
private theorem abs_chebyshev_T_le_one (n : ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |(Chebyshev.T ℝ n).eval x| ≤ 1 := by
  have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx'.1 hx'.2
  rw [← hcos, Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- Antiderivative polynomial of `s ↦ T_{2j}(s / 2)` vanishing at `0`. -/
private noncomputable def chebAntideriv (j : ℕ) : Polynomial ℝ :=
  if j = 0 then X
  else
    (C ((2 * (j : ℝ) + 1)⁻¹) * Chebyshev.T ℝ (2 * (j : ℤ) + 1) -
      C ((2 * (j : ℝ) - 1)⁻¹) * Chebyshev.T ℝ (2 * (j : ℤ) - 1)).comp (C (2 : ℝ)⁻¹ * X)

private theorem natDegree_chebAntideriv_le (j : ℕ) :
    (chebAntideriv j).natDegree ≤ 2 * j + 1 := by
  unfold chebAntideriv
  split_ifs with hj
  · subst hj; simp
  · refine (Polynomial.natDegree_comp_le).trans ?_
    have hlin : (C (2 : ℝ)⁻¹ * X).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    have h1 : (C ((2 * (j : ℝ) + 1)⁻¹) * Chebyshev.T ℝ (2 * (j : ℤ) + 1)).natDegree ≤
        2 * j + 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add, Chebyshev.natDegree_T]
      omega
    have h2 : (C ((2 * (j : ℝ) - 1)⁻¹) * Chebyshev.T ℝ (2 * (j : ℤ) - 1)).natDegree ≤
        2 * j + 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add, Chebyshev.natDegree_T]
      omega
    have hsub : (C ((2 * (j : ℝ) + 1)⁻¹) * Chebyshev.T ℝ (2 * (j : ℤ) + 1) -
        C ((2 * (j : ℝ) - 1)⁻¹) * Chebyshev.T ℝ (2 * (j : ℤ) - 1)).natDegree ≤ 2 * j + 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
    calc
      (C ((2 * (j : ℝ) + 1)⁻¹) * Chebyshev.T ℝ (2 * (j : ℤ) + 1) -
          C ((2 * (j : ℝ) - 1)⁻¹) * Chebyshev.T ℝ (2 * (j : ℤ) - 1)).natDegree *
          (C (2 : ℝ)⁻¹ * X).natDegree
        ≤ (2 * j + 1) * 1 := Nat.mul_le_mul hsub hlin
      _ = 2 * j + 1 := Nat.mul_one _

private theorem chebAntideriv_eval_neg (j : ℕ) (y : ℝ) :
    (chebAntideriv j).eval (-y) = -(chebAntideriv j).eval y := by
  unfold chebAntideriv
  split_ifs with hj
  · simp
  · simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have harg : (2 : ℝ)⁻¹ * -y = -((2 : ℝ)⁻¹ * y) := by ring
    rw [harg, Chebyshev.T_eval_neg, Chebyshev.T_eval_neg]
    have hpow1 : (2 * (j : ℤ) + 1).negOnePow = -1 := by
      rw [Int.negOnePow_add, Int.negOnePow_two_mul]; decide
    have hpow2 : (2 * (j : ℤ) - 1).negOnePow = -1 := by
      rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_two_mul]; decide
    rw [hpow1, hpow2]
    push_cast
    ring

private theorem chebAntideriv_eval_zero (j : ℕ) : (chebAntideriv j).eval 0 = 0 := by
  have h := chebAntideriv_eval_neg j 0
  simp only [neg_zero] at h
  linarith

private theorem hasDerivAt_chebAntideriv (j : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (chebAntideriv j).eval x)
      ((Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2)) s := by
  unfold chebAntideriv
  split_ifs with hj
  · subst hj
    simpa [Chebyshev.T_zero] using hasDerivAt_id' s
  · have hhj : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    set Q : Polynomial ℝ :=
      C ((2 * (j : ℝ) + 1)⁻¹) * Chebyshev.T ℝ (2 * (j : ℤ) + 1) -
        C ((2 * (j : ℝ) - 1)⁻¹) * Chebyshev.T ℝ (2 * (j : ℤ) - 1)
    have hderivQ : Polynomial.derivative Q =
        C (2 : ℝ) * Chebyshev.T ℝ (2 * (j : ℤ)) := by
      have hp1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      have hm1 : (2 * (j : ℝ) - 1) ≠ 0 := by
        have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hhj
        linarith
      simp only [Q, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
        Chebyshev.T_derivative_eq_U]
      have hsub1 : (2 * (j : ℤ) + 1 - 1 : ℤ) = 2 * (j : ℤ) := by ring
      have hsub2 : (2 * (j : ℤ) - 1 - 1 : ℤ) = 2 * (j : ℤ) - 2 := by ring
      rw [hsub1, hsub2]
      have hc1 : C ((2 * (j : ℝ) + 1)⁻¹) * ((2 * (j : ℤ) + 1 : ℤ) : Polynomial ℝ) = 1 := by
        rw [show ((2 * (j : ℤ) + 1 : ℤ) : Polynomial ℝ) = C (2 * (j : ℝ) + 1) by
          simp only [map_add, map_mul, map_ofNat, map_natCast, map_one]; push_cast; ring]
        rw [← map_mul, inv_mul_cancel₀ hp1, map_one]
      have hc2 : C ((2 * (j : ℝ) - 1)⁻¹) * ((2 * (j : ℤ) - 1 : ℤ) : Polynomial ℝ) = 1 := by
        rw [show ((2 * (j : ℤ) - 1 : ℤ) : Polynomial ℝ) = C (2 * (j : ℝ) - 1) by
          simp only [map_sub, map_mul, map_ofNat, map_natCast, map_one]; push_cast; ring]
        rw [← map_mul, inv_mul_cancel₀ hm1, map_one]
      rw [← mul_assoc, hc1, one_mul, ← mul_assoc, hc2, one_mul]
      have hU := Chebyshev.two_mul_T_eq_U_sub_U (R := ℝ) (2 * (j : ℤ) - 2)
      have h2j : (2 * (j : ℤ) - 2 + 2 : ℤ) = 2 * (j : ℤ) := by ring
      rw [h2j] at hU
      rw [← hU, map_ofNat]
    have hcomp : Polynomial.derivative (Q.comp (C (2 : ℝ)⁻¹ * X)) =
        (Chebyshev.T ℝ (2 * (j : ℤ))).comp (C (2 : ℝ)⁻¹ * X) := by
      rw [Polynomial.derivative_comp, hderivQ]
      simp only [Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one,
        Polynomial.mul_comp, Polynomial.C_comp]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
    have h := (Q.comp (C (2 : ℝ)⁻¹ * X)).hasDerivAt s
    rw [hcomp, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, inv_mul_eq_div] at h
    exact h

private theorem continuous_poly_eval (P : Polynomial ℝ) : Continuous (fun x : ℝ ↦ P.eval x) :=
  continuous_iff_continuousAt.mpr fun x ↦ (P.hasDerivAt x).continuousAt

private theorem integral_chebyshev_T_half (j : ℕ) (y : ℝ) :
    ∫ s in (0 : ℝ)..y, (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2) = (chebAntideriv j).eval y := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := y)
    (fun s _ ↦ hasDerivAt_chebAntideriv j s)
    (((continuous_poly_eval (Chebyshev.T ℝ (2 * j : ℤ))).comp
      (continuous_id.div_const 2)).intervalIntegrable 0 y)
  rw [chebAntideriv_eval_zero, sub_zero] at h
  exact h

private theorem abs_chebAntideriv_le {j : ℕ} (hj : 1 ≤ j) {y : ℝ} (hy : |y| ≤ 2) :
    |(chebAntideriv j).eval y| ≤ 2 / (j : ℝ) := by
  have hj0 : j ≠ 0 := by omega
  unfold chebAntideriv
  simp only [hj0, ite_false]
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  have hy2 : |(2 : ℝ)⁻¹ * y| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    linarith
  have ht1 := abs_chebyshev_T_le_one (2 * (j : ℤ) + 1) hy2
  have ht2 := abs_chebyshev_T_le_one (2 * (j : ℤ) - 1) hy2
  have hjr : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  have hpos1 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by linarith
  have hpos2 : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
  have hb1 : |(2 * (j : ℝ) + 1)⁻¹ * (Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval ((2 : ℝ)⁻¹ * y)| ≤
      (2 * (j : ℝ) + 1)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos1)]
    exact mul_le_of_le_one_right (inv_pos.mpr hpos1).le ht1
  have hb2 : |(2 * (j : ℝ) - 1)⁻¹ * (Chebyshev.T ℝ (2 * (j : ℤ) - 1)).eval ((2 : ℝ)⁻¹ * y)| ≤
      (2 * (j : ℝ) - 1)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos2)]
    exact mul_le_of_le_one_right (inv_pos.mpr hpos2).le ht2
  have hinv1 : (2 * (j : ℝ) + 1)⁻¹ ≤ (j : ℝ)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  have hinv2 : (2 * (j : ℝ) - 1)⁻¹ ≤ (j : ℝ)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  calc
    |(2 * (j : ℝ) + 1)⁻¹ * (Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval ((2 : ℝ)⁻¹ * y) -
        (2 * (j : ℝ) - 1)⁻¹ * (Chebyshev.T ℝ (2 * (j : ℤ) - 1)).eval ((2 : ℝ)⁻¹ * y)|
      ≤ |(2 * (j : ℝ) + 1)⁻¹ * (Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval ((2 : ℝ)⁻¹ * y)| +
          |(2 * (j : ℝ) - 1)⁻¹ * (Chebyshev.T ℝ (2 * (j : ℤ) - 1)).eval ((2 : ℝ)⁻¹ * y)| :=
        abs_sub _ _
    _ ≤ (2 * (j : ℝ) + 1)⁻¹ + (2 * (j : ℝ) - 1)⁻¹ := add_le_add hb1 hb2
    _ ≤ (j : ℝ)⁻¹ + (j : ℝ)⁻¹ := add_le_add hinv1 hinv2
    _ = 2 / (j : ℝ) := by ring

/-- Weighted binomial coefficient for the Chebyshev expansion of `exp(-k² s²)`. -/
private noncomputable def gaussChebTerm (k : ℝ) (r j : ℕ) : ℝ :=
  let a : ℝ := 2 * k ^ 2
  Real.exp (-a) * (a ^ r / (Nat.factorial r : ℝ)) * (2 : ℝ)⁻¹ ^ r *
    ∑ m ∈ Finset.range (r + 1),
      if Int.natAbs (2 * (m : ℤ) - (r : ℤ)) = j then (Nat.choose r m : ℝ) else 0

private theorem gaussChebTerm_nonneg (k : ℝ) (r j : ℕ) : 0 ≤ gaussChebTerm k r j := by
  unfold gaussChebTerm
  have ha : 0 ≤ 2 * k ^ 2 := by positivity
  refine mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (by positivity)) ?_
  refine Finset.sum_nonneg fun m _ ↦ ?_
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

private theorem gaussChebTerm_eq_zero_of_gt {k : ℝ} {r j : ℕ} (h : r < j) :
    gaussChebTerm k r j = 0 := by
  unfold gaussChebTerm
  have hsum : ∑ m ∈ Finset.range (r + 1),
      (if Int.natAbs (2 * (m : ℤ) - (r : ℤ)) = j then (Nat.choose r m : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have habs : Int.natAbs (2 * (m : ℤ) - (r : ℤ)) ≤ r := by omega
    have hne : Int.natAbs (2 * (m : ℤ) - (r : ℤ)) ≠ j := by omega
    simp [hne]
  rw [hsum, mul_zero]

private theorem sum_gaussChebTerm_le_poisson (k : ℝ) (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), gaussChebTerm k r j =
      Real.exp (-(2 * k ^ 2)) * ((2 * k ^ 2) ^ r / (Nat.factorial r : ℝ)) := by
  unfold gaussChebTerm
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∑ m ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1),
      (if Int.natAbs (2 * (m : ℤ) - (r : ℤ)) = j then (Nat.choose r m : ℝ) else 0) =
      (2 : ℝ) ^ r := by
    have h1 : ∀ m ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1),
        (if Int.natAbs (2 * (m : ℤ) - (r : ℤ)) = j then (Nat.choose r m : ℝ) else 0) =
        (Nat.choose r m : ℝ) := by
      intro m hm
      have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have habs : Int.natAbs (2 * (m : ℤ) - (r : ℤ)) < r + 1 := by omega
      rw [Finset.sum_eq_single (Int.natAbs (2 * (m : ℤ) - (r : ℤ)))]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hmem; exact (hmem (Finset.mem_range.mpr habs)).elim
    rw [Finset.sum_congr rfl h1]
    exact_mod_cast Nat.sum_range_choose r
  rw [hinner, mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]

private theorem summable_gaussChebTerm (k : ℝ) (j : ℕ) :
    Summable (fun r : ℕ ↦ gaussChebTerm k r j) := by
  have hdom : Summable (fun r : ℕ ↦
      Real.exp (-(2 * k ^ 2)) * ((2 * k ^ 2) ^ r / (Nat.factorial r : ℝ))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * k ^ 2)).summable
    exact h.mul_left (Real.exp (-(2 * k ^ 2)))
  refine Summable.of_nonneg_of_le (fun r ↦ gaussChebTerm_nonneg k r j) (fun r ↦ ?_) hdom
  by_cases hjr : j < r + 1
  · rw [← sum_gaussChebTerm_le_poisson k r]
    exact Finset.single_le_sum (fun i _ ↦ gaussChebTerm_nonneg k r i) (Finset.mem_range.mpr hjr)
  · rw [gaussChebTerm_eq_zero_of_gt (by omega)]
    exact mul_nonneg (Real.exp_pos _).le (by positivity)

private theorem sum_gaussChebTerm_eval (k : ℝ) (r : ℕ) {s : ℝ} (hs : |s| ≤ 2) :
    ∑ j ∈ Finset.range (r + 1),
        gaussChebTerm k r j * ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2)) =
      Real.exp (-(2 * k ^ 2)) *
        ((2 * k ^ 2 * Real.cos (2 * Real.arcsin (s / 2))) ^ r / (Nat.factorial r : ℝ)) := by
  set θ := Real.arcsin (s / 2)
  have hs2 : |s / 2| ≤ 1 := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
  have hsin : Real.sin θ = s / 2 := Real.sin_arcsin (abs_le.mp hs2).1 (abs_le.mp hs2).2
  have hT : ∀ j : ℕ, (-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2) =
      Real.cos ((2 * j : ℝ) * θ) := by
    intro j; rw [← hsin]; exact neg_one_pow_mul_chebyshev_T_sin j θ
  simp_rw [hT]
  unfold gaussChebTerm
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hinner : ∑ m ∈ Finset.range (r + 1),
      ∑ j ∈ Finset.range (r + 1),
        (if Int.natAbs (2 * (m : ℤ) - (r : ℤ)) = j then (Nat.choose r m : ℝ) else 0) *
          Real.cos ((2 * j : ℝ) * θ) =
      ∑ m ∈ Finset.range (r + 1),
        (Nat.choose r m : ℝ) * Real.cos (((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ) * (2 * θ)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have habs : Int.natAbs (2 * (m : ℤ) - (r : ℤ)) < r + 1 := by omega
    rw [Finset.sum_eq_single (Int.natAbs (2 * (m : ℤ) - (r : ℤ)))]
    · simp only [ite_true]
      congr 1
      rcases le_total 0 (2 * (m : ℤ) - (r : ℤ)) with hpos | hneg
      · have hcast : ((Int.natAbs (2 * (m : ℤ) - (r : ℤ)) : ℕ) : ℝ) =
            ((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos]
        rw [hcast]; congr 1; ring
      · have hcast : ((Int.natAbs (2 * (m : ℤ) - (r : ℤ)) : ℕ) : ℝ) =
            -(((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ)) := by
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg, Int.cast_neg]
        rw [hcast]
        have harg : 2 * -(((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ)) * θ =
            -(((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ) * (2 * θ)) := by ring
        rw [harg, Real.cos_neg]
    · intro j _ hj; simp [Ne.symm hj]
    · intro hmem; exact (hmem (Finset.mem_range.mpr habs)).elim
  have hsum_push : ∑ j ∈ Finset.range (r + 1),
      (∑ m ∈ Finset.range (r + 1),
        if Int.natAbs (2 * (m : ℤ) - (r : ℤ)) = j then (Nat.choose r m : ℝ) else 0) *
        Real.cos (2 * ((j : ℝ) * θ)) =
      ∑ m ∈ Finset.range (r + 1),
        ∑ j ∈ Finset.range (r + 1),
          (if Int.natAbs (2 * (m : ℤ) - (r : ℤ)) = j then (Nat.choose r m : ℝ) else 0) *
            Real.cos ((2 * j : ℝ) * θ) := by
    simp_rw [Finset.sum_mul, ← mul_assoc]
    rw [Finset.sum_comm]
  rw [hsum_push, hinner]
  have hcos := cos_pow_eq_sum_choose r (2 * θ)
  rw [← hcos, mul_pow]
  ring

private theorem tsum_gaussCheb_eq_exp_neg_sq (k : ℝ) {s : ℝ} (hs : |s| ≤ 2) :
    ∑' r : ℕ,
      (∑ j ∈ Finset.range (r + 1),
        gaussChebTerm k r j * ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2))) =
      Real.exp (-(k ^ 2 * s ^ 2)) := by
  simp_rw [sum_gaussChebTerm_eval k _ hs]
  rw [tsum_mul_left]
  have hexp := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ)
    (2 * k ^ 2 * Real.cos (2 * Real.arcsin (s / 2)))).tsum_eq
  rw [← Real.exp_eq_exp_ℝ] at hexp
  rw [hexp, ← Real.exp_add]
  congr 1
  have hs2 : |s / 2| ≤ 1 := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
  have hsin : Real.sin (Real.arcsin (s / 2)) = s / 2 :=
    Real.sin_arcsin (abs_le.mp hs2).1 (abs_le.mp hs2).2
  have hcos2 : Real.cos (2 * Real.arcsin (s / 2)) =
      1 - 2 * (Real.sin (Real.arcsin (s / 2))) ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hcos2, hsin]
  ring

/-- Chernoff tail bound for the Chebyshev–Gaussian coefficients. -/
private theorem tsum_gaussCheb_tail_le (k : ℝ) (D : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑' r : ℕ, (∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j) ≤
      2 * Real.exp (2 * k ^ 2 * t ^ 2 - t * (D : ℝ)) := by
  set a : ℝ := 2 * k ^ 2
  have ha : 0 ≤ a := by positivity
  have hrow : ∀ r : ℕ,
      ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j ≤
        Real.exp (-t * (D : ℝ)) *
          (2 * Real.exp (-a) * ((a * Real.cosh t) ^ r / (Nat.factorial r : ℝ))) := by
    intro r
    have h1 : ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j ≤
        Real.exp (-t * (D : ℝ)) *
          ∑ j ∈ Finset.range (r + 1), gaussChebTerm k r j * Real.exp (t * (j : ℝ)) := by
      rw [Finset.mul_sum]
      calc
        ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j
          ≤ ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j),
              Real.exp (-t * (D : ℝ)) * (gaussChebTerm k r j * Real.exp (t * (j : ℝ))) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hDj : (D : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_of_lt (Finset.mem_filter.mp hj).2)
            have hexp : 1 ≤ Real.exp (-t * (D : ℝ)) * Real.exp (t * (j : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_zero]
              exact Real.exp_le_exp.mpr (by nlinarith)
            calc
              gaussChebTerm k r j = 1 * gaussChebTerm k r j := (one_mul _).symm
              _ ≤ (Real.exp (-t * (D : ℝ)) * Real.exp (t * (j : ℝ))) * gaussChebTerm k r j :=
                  mul_le_mul_of_nonneg_right hexp (gaussChebTerm_nonneg k r j)
              _ = Real.exp (-t * (D : ℝ)) * (gaussChebTerm k r j * Real.exp (t * (j : ℝ))) := by
                  ring
        _ ≤ ∑ j ∈ Finset.range (r + 1),
              Real.exp (-t * (D : ℝ)) * (gaussChebTerm k r j * Real.exp (t * (j : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
              mul_nonneg (Real.exp_pos _).le
                (mul_nonneg (gaussChebTerm_nonneg k r j) (Real.exp_pos _).le)
    have h2 : ∑ j ∈ Finset.range (r + 1), gaussChebTerm k r j * Real.exp (t * (j : ℝ)) ≤
        2 * Real.exp (-a) * ((a * Real.cosh t) ^ r / (Nat.factorial r : ℝ)) := by
      unfold gaussChebTerm
      have hrewrite :
          ∑ j ∈ Finset.range (r + 1),
            Real.exp (-a) * (a ^ r / (Nat.factorial r : ℝ)) * (2 : ℝ)⁻¹ ^ r *
              (∑ m ∈ Finset.range (r + 1),
                if Int.natAbs (2 * (m : ℤ) - (r : ℤ)) = j then (Nat.choose r m : ℝ) else 0) *
              Real.exp (t * (j : ℝ)) =
          Real.exp (-a) * (a ^ r / (Nat.factorial r : ℝ)) * (2 : ℝ)⁻¹ ^ r *
            ∑ m ∈ Finset.range (r + 1),
              (Nat.choose r m : ℝ) *
                Real.exp (t * ((Int.natAbs (2 * (m : ℤ) - (r : ℤ)) : ℕ) : ℝ)) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 3
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have habs : Int.natAbs (2 * (m : ℤ) - (r : ℤ)) < r + 1 := by omega
        rw [Finset.sum_eq_single (Int.natAbs (2 * (m : ℤ) - (r : ℤ)))]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hmem; exact (hmem (Finset.mem_range.mpr habs)).elim
      rw [hrewrite]
      have hbin : ∑ m ∈ Finset.range (r + 1),
          (Nat.choose r m : ℝ) *
            Real.exp (t * ((Int.natAbs (2 * (m : ℤ) - (r : ℤ)) : ℕ) : ℝ)) ≤
          2 * (2 * Real.cosh t) ^ r := by
        have hplus : ∑ m ∈ Finset.range (r + 1),
            (Nat.choose r m : ℝ) * Real.exp (t * ((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ)) =
            (2 * Real.cosh t) ^ r := by
          have h2c : (2 * Real.cosh t) ^ r = (Real.exp t + Real.exp (-t)) ^ r := by
            rw [Real.cosh_eq]; congr 1; ring
          rw [h2c, add_pow]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
            mul_comm _ (Nat.choose r m : ℝ)]
          congr 2
          have hsub : ((r - m : ℕ) : ℝ) = (r : ℝ) - (m : ℝ) := Nat.cast_sub hmr
          rw [hsub]; push_cast; ring
        have hminus : ∑ m ∈ Finset.range (r + 1),
            (Nat.choose r m : ℝ) * Real.exp (-(t * ((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ))) =
            (2 * Real.cosh t) ^ r := by
          have h2c : (2 * Real.cosh t) ^ r = (Real.exp (-t) + Real.exp t) ^ r := by
            rw [Real.cosh_eq]; congr 1; ring
          rw [h2c, add_pow]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
            mul_comm _ (Nat.choose r m : ℝ)]
          congr 2
          have hsub : ((r - m : ℕ) : ℝ) = (r : ℝ) - (m : ℝ) := Nat.cast_sub hmr
          rw [hsub]; push_cast; ring
        have hpt : ∀ m ∈ Finset.range (r + 1),
            (Nat.choose r m : ℝ) *
              Real.exp (t * ((Int.natAbs (2 * (m : ℤ) - (r : ℤ)) : ℕ) : ℝ)) ≤
            (Nat.choose r m : ℝ) * Real.exp (t * ((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ)) +
            (Nat.choose r m : ℝ) * Real.exp (-(t * ((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ))) := by
          intro m _
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rcases le_total 0 (2 * (m : ℤ) - (r : ℤ)) with hpos | hneg
          · have hcast : ((Int.natAbs (2 * (m : ℤ) - (r : ℤ)) : ℕ) : ℝ) =
                ((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ) := by
              rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos]
            rw [hcast]
            linarith [Real.exp_pos (-(t * ((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ)))]
          · have hcast : ((Int.natAbs (2 * (m : ℤ) - (r : ℤ)) : ℕ) : ℝ) =
                -(((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ)) := by
              rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg, Int.cast_neg]
            rw [hcast, mul_neg]
            linarith [Real.exp_pos (t * ((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ))]
        calc
          ∑ m ∈ Finset.range (r + 1),
              (Nat.choose r m : ℝ) *
                Real.exp (t * ((Int.natAbs (2 * (m : ℤ) - (r : ℤ)) : ℕ) : ℝ))
            ≤ ∑ m ∈ Finset.range (r + 1),
                ((Nat.choose r m : ℝ) * Real.exp (t * ((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ)) +
                 (Nat.choose r m : ℝ) * Real.exp (-(t * ((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℝ)))) :=
              Finset.sum_le_sum hpt
          _ = 2 * (2 * Real.cosh t) ^ r := by
              rw [Finset.sum_add_distrib, hplus, hminus]; ring
      calc
        Real.exp (-a) * (a ^ r / (Nat.factorial r : ℝ)) * (2 : ℝ)⁻¹ ^ r *
            ∑ m ∈ Finset.range (r + 1),
              (Nat.choose r m : ℝ) *
                Real.exp (t * ((Int.natAbs (2 * (m : ℤ) - (r : ℤ)) : ℕ) : ℝ))
          ≤ Real.exp (-a) * (a ^ r / (Nat.factorial r : ℝ)) * (2 : ℝ)⁻¹ ^ r *
              (2 * (2 * Real.cosh t) ^ r) :=
            mul_le_mul_of_nonneg_left hbin
              (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (by positivity))
        _ = 2 * Real.exp (-a) * ((a * Real.cosh t) ^ r / (Nat.factorial r : ℝ)) := by
            have h2inv : (2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ r = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
            rw [mul_pow (2 : ℝ) (Real.cosh t), mul_pow a (Real.cosh t)]
            calc
              Real.exp (-a) * (a ^ r / (Nat.factorial r : ℝ)) * (2 : ℝ)⁻¹ ^ r *
                  (2 * (2 ^ r * Real.cosh t ^ r))
                = 2 * Real.exp (-a) * ((a ^ r * Real.cosh t ^ r) / (Nat.factorial r : ℝ)) *
                    ((2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ r) := by ring
              _ = 2 * Real.exp (-a) * ((a ^ r * Real.cosh t ^ r) / (Nat.factorial r : ℝ)) := by
                  rw [h2inv, mul_one]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  have hsum_rhs : Summable (fun r : ℕ ↦
      Real.exp (-t * (D : ℝ)) *
        (2 * Real.exp (-a) * ((a * Real.cosh t) ^ r / (Nat.factorial r : ℝ)))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (a * Real.cosh t)).summable
    exact (h.mul_left (2 * Real.exp (-a))).mul_left (Real.exp (-t * (D : ℝ)))
  have hsum_lhs : Summable (fun r : ℕ ↦
      ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j) := by
    refine Summable.of_nonneg_of_le (fun r ↦ Finset.sum_nonneg fun j _ ↦ gaussChebTerm_nonneg k r j)
      hrow hsum_rhs
  calc
    ∑' r : ℕ, (∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j)
      ≤ ∑' r : ℕ, Real.exp (-t * (D : ℝ)) *
          (2 * Real.exp (-a) * ((a * Real.cosh t) ^ r / (Nat.factorial r : ℝ))) :=
        hsum_lhs.tsum_le_tsum hrow hsum_rhs
    _ = Real.exp (-t * (D : ℝ)) * (2 * Real.exp (-a) * Real.exp (a * Real.cosh t)) := by
        rw [tsum_mul_left, tsum_mul_left]
        have hexp := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (a * Real.cosh t)).tsum_eq
        rw [← Real.exp_eq_exp_ℝ] at hexp
        rw [hexp]
    _ = 2 * Real.exp (a * (Real.cosh t - 1) - t * (D : ℝ)) := by
        have : Real.exp (-t * (D : ℝ)) * (2 * Real.exp (-a) * Real.exp (a * Real.cosh t)) =
            2 * (Real.exp (-t * (D : ℝ)) * (Real.exp (-a) * Real.exp (a * Real.cosh t))) := by ring
        rw [this, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
    _ ≤ 2 * Real.exp (a * t ^ 2 - t * (D : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hch := cosh_sub_one_le_sq ht0 ht1
        nlinarith

/-- Odd polynomial approximation of `erf(k y)` on `[-2, 2]` of degree `≤ 2 D + 1`. -/
noncomputable def erfApproxPoly (k : ℝ) (D : ℕ) : Polynomial ℝ :=
  C (2 * k / Real.sqrt Real.pi) *
    ∑ j ∈ Finset.range (D + 1),
      C ((∑' r : ℕ, gaussChebTerm k r j) * (-1 : ℝ) ^ j) * chebAntideriv j

theorem natDegree_erfApproxPoly_le (k : ℝ) (D : ℕ) :
    (erfApproxPoly k D).natDegree ≤ 2 * D + 1 := by
  unfold erfApproxPoly
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact (natDegree_chebAntideriv_le j).trans (by omega)

private theorem continuous_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact h1.add h2

private theorem intervalIntegrable_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun]
    exact h1.add h2

private theorem intervalIntegral_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b :=
      intervalIntegrable_finset_sum_real s f a b fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add h1 h2, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

theorem erfApproxPoly_eval_neg (k : ℝ) (D : ℕ) (y : ℝ) :
    (erfApproxPoly k D).eval (-y) = -(erfApproxPoly k D).eval y := by
  unfold erfApproxPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  change (2 * k / Real.sqrt Real.pi) * (Polynomial.evalRingHom (-y)) _ =
    -((2 * k / Real.sqrt Real.pi) * (Polynomial.evalRingHom y) _)
  simp only [map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [chebAntideriv_eval_neg]
  ring

/-- Uniform error bound for `erfApproxPoly k D` on `[-2, 2]` with `D ≥ 4 k`. -/
theorem abs_erfApproxPoly_sub_errFn_le {k : ℝ} (hk : 0 < k) {D : ℕ}
    (hDk : 4 * k ≤ (D : ℝ)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {y : ℝ} (hy : |y| ≤ 2) :
    |(erfApproxPoly k D).eval y - errFn (k * y)| ≤
      2 * Real.exp (2 * k ^ 2 * t ^ 2 - t * (D : ℝ)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
  have hD1 : 1 ≤ D := by
    by_contra h
    have h0 : D = 0 := by omega
    subst h0; norm_num at hDpos
  rw [errFn_mul_eq_integral k y]
  -- Split the Chebyshev series of `exp(-k² s²)` at `j ≤ D` vs `j > D`.
  let headTerm : ℕ → ℝ → ℝ := fun r s ↦
    ∑ j ∈ Finset.range (D + 1),
      gaussChebTerm k r j * ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2))
  let tailTerm : ℕ → ℝ → ℝ := fun r s ↦
    ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j),
      gaussChebTerm k r j * ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2))
  have hsplit : ∀ r : ℕ, ∀ s : ℝ,
      ∑ j ∈ Finset.range (r + 1),
          gaussChebTerm k r j * ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2)) =
        headTerm r s + tailTerm r s := by
    intro r s
    have hhead :
        ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ ¬ D < j),
          gaussChebTerm k r j * ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2)) =
        headTerm r s := by
      unfold headTerm
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
      · intro j hj
        have hj2 := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by omega)
      · intro j hj
        have hj1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
        have hj2 := (Finset.mem_sdiff.mp hj).2
        have hgt : r < j := by
          by_contra hle
          have hmem : j ∈ (Finset.range (r + 1)).filter (fun j ↦ ¬ D < j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
          exact hj2 hmem
        rw [gaussChebTerm_eq_zero_of_gt hgt, zero_mul]
      · intro _ _; rfl
    rw [← hhead, add_comm _ (tailTerm r s)]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1)) (fun j ↦ D < j)
      (fun j ↦ gaussChebTerm k r j *
        ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2)))).symm
  have hhead_bound : ∀ r : ℕ, ∀ s : ℝ, |s| ≤ 2 →
      |headTerm r s| ≤ Real.exp (-(2 * k ^ 2)) * ((2 * k ^ 2) ^ r / (Nat.factorial r : ℝ)) := by
    intro r s hs
    have hs2 : |s / 2| ≤ 1 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
    calc
      |headTerm r s|
        ≤ ∑ j ∈ Finset.range (D + 1),
            |gaussChebTerm k r j * ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (D + 1), gaussChebTerm k r j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (gaussChebTerm_nonneg k r j), abs_mul, abs_pow, abs_neg,
            abs_one, one_pow, one_mul]
          exact mul_le_of_le_one_right (gaussChebTerm_nonneg k r j) (abs_chebyshev_T_le_one _ hs2)
      _ ≤ ∑ j ∈ Finset.range (r + 1), gaussChebTerm k r j := by
          by_cases hDr : D ≤ r
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun j _ _ ↦ gaussChebTerm_nonneg k r j
          · have heq : ∑ j ∈ Finset.range (D + 1), gaussChebTerm k r j =
                ∑ j ∈ Finset.range (r + 1), gaussChebTerm k r j := by
              symm
              refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
              exact gaussChebTerm_eq_zero_of_gt (by
                have := Finset.mem_range.not.mp hj; omega)
            rw [heq]
      _ = Real.exp (-(2 * k ^ 2)) * ((2 * k ^ 2) ^ r / (Nat.factorial r : ℝ)) :=
          sum_gaussChebTerm_le_poisson k r
  have htail_bound : ∀ r : ℕ, ∀ s : ℝ, |s| ≤ 2 →
      |tailTerm r s| ≤ Real.exp (-(2 * k ^ 2)) * ((2 * k ^ 2) ^ r / (Nat.factorial r : ℝ)) := by
    intro r s hs
    have hs2 : |s / 2| ≤ 1 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
    calc
      |tailTerm r s|
        ≤ ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j),
            |gaussChebTerm k r j * ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (gaussChebTerm_nonneg k r j), abs_mul, abs_pow, abs_neg,
            abs_one, one_pow, one_mul]
          exact mul_le_of_le_one_right (gaussChebTerm_nonneg k r j) (abs_chebyshev_T_le_one _ hs2)
      _ ≤ ∑ j ∈ Finset.range (r + 1), gaussChebTerm k r j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ ↦ gaussChebTerm_nonneg k r j
      _ = Real.exp (-(2 * k ^ 2)) * ((2 * k ^ 2) ^ r / (Nat.factorial r : ℝ)) :=
          sum_gaussChebTerm_le_poisson k r
  have hpois_sum : Summable (fun r : ℕ ↦
      Real.exp (-(2 * k ^ 2)) * ((2 * k ^ 2) ^ r / (Nat.factorial r : ℝ))) :=
    (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * k ^ 2)).summable.mul_left _
  have htail_summable : ∀ s : ℝ, |s| ≤ 2 → Summable (fun r : ℕ ↦ tailTerm r s) := by
    intro s hs
    exact Summable.of_norm_bounded (g := fun r ↦
      Real.exp (-(2 * k ^ 2)) * ((2 * k ^ 2) ^ r / (Nat.factorial r : ℝ)))
      hpois_sum fun r ↦ htail_bound r s hs
  have hhead_summable : ∀ s : ℝ, |s| ≤ 2 → Summable (fun r : ℕ ↦ headTerm r s) := by
    intro s hs
    exact Summable.of_norm_bounded (g := fun r ↦
      Real.exp (-(2 * k ^ 2)) * ((2 * k ^ 2) ^ r / (Nat.factorial r : ℝ)))
      hpois_sum fun r ↦ hhead_bound r s hs
  have hhead_tsum : ∀ s : ℝ,
      ∑' r : ℕ, headTerm r s =
        ∑ j ∈ Finset.range (D + 1),
          (∑' r : ℕ, gaussChebTerm k r j) *
            ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2)) := by
    intro s
    unfold headTerm
    rw [Summable.tsum_finsetSum fun j _ ↦ (summable_gaussChebTerm k j).mul_right _]
    refine Finset.sum_congr rfl fun j _ ↦ tsum_mul_right
  have hexp_split : ∀ s : ℝ, |s| ≤ 2 →
      Real.exp (-(k ^ 2 * s ^ 2)) =
        (∑ j ∈ Finset.range (D + 1),
          (∑' r : ℕ, gaussChebTerm k r j) *
            ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2))) +
        ∑' r : ℕ, tailTerm r s := by
    intro s hs
    rw [← tsum_gaussCheb_eq_exp_neg_sq k hs, ← hhead_tsum s]
    simp_rw [hsplit _ s]
    exact (hhead_summable s hs).tsum_add (htail_summable s hs)
  have hint_eq : ∫ s in (0 : ℝ)..y, Real.exp (-(k ^ 2 * s ^ 2)) =
      (∑ j ∈ Finset.range (D + 1),
        (∑' r : ℕ, gaussChebTerm k r j) * (-1 : ℝ) ^ j * (chebAntideriv j).eval y) +
      ∑' r : ℕ, ∫ s in (0 : ℝ)..y, tailTerm r s := by
    have hcont_T : ∀ j : ℕ, Continuous (fun s : ℝ ↦
        (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2)) := fun j ↦
      (continuous_poly_eval (Chebyshev.T ℝ (2 * j : ℤ))).comp (continuous_id.div_const 2)
    have hcont_tail : ∀ r : ℕ, Continuous (tailTerm r) := fun r ↦
      continuous_finset_sum_real _ _ fun j _ ↦
        continuous_const.mul (continuous_const.mul (hcont_T j))
    have hswap : ∫ s in (0 : ℝ)..y, (∑' r : ℕ, tailTerm r s) =
        ∑' r : ℕ, ∫ s in (0 : ℝ)..y, tailTerm r s := by
      have hswap_Ioc : ∀ a b : ℝ, |a| ≤ 2 → |b| ≤ 2 →
          ∫ s in Set.Ioc a b, (∑' r : ℕ, tailTerm r s) =
            ∑' r : ℕ, ∫ s in Set.Ioc a b, tailTerm r s := by
        intro a b ha hb
        symm
        refine MeasureTheory.integral_tsum_of_summable_integral_norm
          (fun r ↦ (hcont_tail r).integrableOn_Ioc) ?_
        have hdom_int : ∀ r : ℕ, ∫ s in Set.Ioc a b, ‖tailTerm r s‖ ≤
            (max (b - a) 0) *
              (Real.exp (-(2 * k ^ 2)) * ((2 * k ^ 2) ^ r / (Nat.factorial r : ℝ))) := by
          intro r
          have hle : ∫ s in Set.Ioc a b, ‖tailTerm r s‖ ≤
              ∫ _ in Set.Ioc a b,
                (Real.exp (-(2 * k ^ 2)) * ((2 * k ^ 2) ^ r / (Nat.factorial r : ℝ))) := by
            refine setIntegral_mono_on (hcont_tail r).norm.integrableOn_Ioc
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s hs ↦ ?_
            have hs2 : |s| ≤ 2 := by
              rw [abs_le] at ha hb ⊢
              constructor <;> linarith [hs.1, hs.2]
            exact htail_bound r s hs2
          refine hle.trans ?_
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc]
          rcases le_total 0 (b - a) with hba | hba
          · rw [max_eq_left hba, ENNReal.toReal_ofReal hba]
          · rw [max_eq_right hba, ENNReal.ofReal_of_nonpos hba, ENNReal.toReal_zero]
        exact Summable.of_nonneg_of_le
          (fun r ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
          hdom_int (hpois_sum.mul_left _)
      rcases le_total 0 y with hy0 | hy0
      · simp_rw [intervalIntegral.integral_of_le hy0]
        exact hswap_Ioc 0 y (by norm_num) hy
      · simp_rw [intervalIntegral.integral_of_ge hy0]
        rw [tsum_neg, hswap_Ioc y 0 hy (by norm_num)]
    have hcont_head : Continuous (fun s : ℝ ↦
        ∑ j ∈ Finset.range (D + 1),
          (∑' r : ℕ, gaussChebTerm k r j) *
            ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2))) :=
      continuous_finset_sum_real _ _ fun j _ ↦
        continuous_const.mul (continuous_const.mul (hcont_T j))
    have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (-(k ^ 2 * s ^ 2))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)).neg
    have hdiff_eq : (∫ s in (0 : ℝ)..y, Real.exp (-(k ^ 2 * s ^ 2))) -
        (∫ s in (0 : ℝ)..y,
          ∑ j ∈ Finset.range (D + 1),
            (∑' r : ℕ, gaussChebTerm k r j) *
              ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2))) =
        ∑' r : ℕ, ∫ s in (0 : ℝ)..y, tailTerm r s := by
      rw [← intervalIntegral.integral_sub (hcont_exp.intervalIntegrable 0 y)
        (hcont_head.intervalIntegrable 0 y), ← hswap]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs2 : |s| ≤ 2 := by
        rw [Set.uIcc_eq_union, Set.mem_union] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] at hy ⊢ <;> constructor <;> linarith
      linarith [hexp_split s hs2]
    have hhead_int : ∫ s in (0 : ℝ)..y,
          (∑ j ∈ Finset.range (D + 1),
            (∑' r : ℕ, gaussChebTerm k r j) *
              ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2))) =
        ∑ j ∈ Finset.range (D + 1),
          (∑' r : ℕ, gaussChebTerm k r j) * (-1 : ℝ) ^ j * (chebAntideriv j).eval y := by
      rw [intervalIntegral_finset_sum_real (Finset.range (D + 1))
        (fun j s ↦ (∑' r : ℕ, gaussChebTerm k r j) *
          ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2))) 0 y fun j _ ↦
        (continuous_const.mul (continuous_const.mul (hcont_T j))).intervalIntegrable 0 y]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← mul_assoc, intervalIntegral.integral_const_mul, integral_chebyshev_T_half]
    linarith
  have heval_poly : (erfApproxPoly k D).eval y =
      (2 * k / Real.sqrt Real.pi) *
        ∑ j ∈ Finset.range (D + 1),
          (∑' r : ℕ, gaussChebTerm k r j) * (-1 : ℝ) ^ j * (chebAntideriv j).eval y := by
    unfold erfApproxPoly
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    change (2 * k / Real.sqrt Real.pi) * (Polynomial.evalRingHom y) _ = _
    simp only [map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
  rw [heval_poly, hint_eq, mul_add]
  have hsub_eq : (2 * k / Real.sqrt Real.pi) *
        (∑ j ∈ Finset.range (D + 1),
          (∑' r : ℕ, gaussChebTerm k r j) * (-1 : ℝ) ^ j * (chebAntideriv j).eval y) -
      ((2 * k / Real.sqrt Real.pi) *
          (∑ j ∈ Finset.range (D + 1),
            (∑' r : ℕ, gaussChebTerm k r j) * (-1 : ℝ) ^ j * (chebAntideriv j).eval y) +
        (2 * k / Real.sqrt Real.pi) * ∑' r : ℕ, ∫ s in (0 : ℝ)..y, tailTerm r s) =
      -((2 * k / Real.sqrt Real.pi) * ∑' r : ℕ, ∫ s in (0 : ℝ)..y, tailTerm r s) := by ring
  rw [hsub_eq, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * k / Real.sqrt Real.pi)]
  have htail_int_le : ∀ r : ℕ,
      |∫ s in (0 : ℝ)..y, tailTerm r s| ≤
        (2 / (D : ℝ)) *
          ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j := by
    intro r
    have hcont_T : ∀ j : ℕ, Continuous (fun s : ℝ ↦
        (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2)) := fun j ↦
      (continuous_poly_eval (Chebyshev.T ℝ (2 * j : ℤ))).comp (continuous_id.div_const 2)
    have heval_r : ∫ s in (0 : ℝ)..y, tailTerm r s =
        ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j),
          gaussChebTerm k r j * (-1 : ℝ) ^ j * (chebAntideriv j).eval y := by
      unfold tailTerm
      rw [intervalIntegral_finset_sum_real ((Finset.range (r + 1)).filter (fun j ↦ D < j))
        (fun j s ↦ gaussChebTerm k r j *
          ((-1 : ℝ) ^ j * (Chebyshev.T ℝ (2 * j : ℤ)).eval (s / 2))) 0 y fun j _ ↦
        (continuous_const.mul (continuous_const.mul (hcont_T j))).intervalIntegrable 0 y]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← mul_assoc, intervalIntegral.integral_const_mul, integral_chebyshev_T_half]
    rw [heval_r, Finset.mul_sum]
    calc
      |∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j),
          gaussChebTerm k r j * (-1 : ℝ) ^ j * (chebAntideriv j).eval y|
        ≤ ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j),
            |gaussChebTerm k r j * (-1 : ℝ) ^ j * (chebAntideriv j).eval y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j),
            (2 / (D : ℝ)) * gaussChebTerm k r j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hDj : D < j := (Finset.mem_filter.mp hj).2
          have hj1 : 1 ≤ j := by omega
          have hbound := abs_chebAntideriv_le hj1 hy
          have hinv : 2 / (j : ℝ) ≤ 2 / (D : ℝ) := by
            have hDle : (D : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_of_lt hDj)
            exact div_le_div_of_nonneg_left (by positivity) hDpos hDle
          rw [abs_mul, abs_mul, abs_of_nonneg (gaussChebTerm_nonneg k r j), abs_pow, abs_neg,
            abs_one, one_pow, mul_one, mul_comm (2 / (D : ℝ))]
          exact mul_le_mul_of_nonneg_left (hbound.trans hinv) (gaussChebTerm_nonneg k r j)
  have hsum_tail_coeff : Summable (fun r : ℕ ↦
      ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j) := by
    refine Summable.of_nonneg_of_le (fun r ↦ Finset.sum_nonneg fun j _ ↦ gaussChebTerm_nonneg k r j)
      (fun r ↦ ?_) hpois_sum
    rw [← sum_gaussChebTerm_le_poisson k r]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ ↦ gaussChebTerm_nonneg k r j
  have hsum_int_norm : Summable (fun r : ℕ ↦ ‖∫ s in (0 : ℝ)..y, tailTerm r s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_int_le (hsum_tail_coeff.mul_left _)
  have htsum_abs : |∑' r : ℕ, ∫ s in (0 : ℝ)..y, tailTerm r s| ≤
      (2 / (D : ℝ)) *
        ∑' r : ℕ, ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j := by
    calc
      |∑' r : ℕ, ∫ s in (0 : ℝ)..y, tailTerm r s|
        = ‖∑' r : ℕ, ∫ s in (0 : ℝ)..y, tailTerm r s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' r : ℕ, ‖∫ s in (0 : ℝ)..y, tailTerm r s‖ := norm_tsum_le_tsum_norm hsum_int_norm
      _ ≤ ∑' r : ℕ, (2 / (D : ℝ)) *
            ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j :=
          hsum_int_norm.tsum_le_tsum htail_int_le (hsum_tail_coeff.mul_left _)
      _ = (2 / (D : ℝ)) *
            ∑' r : ℕ, ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j :=
          tsum_mul_left
  have hpref : (2 * k / Real.sqrt Real.pi) * (2 / (D : ℝ)) ≤ 1 := by
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      have : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt Real.pi := Real.sqrt_le_sqrt this
    have hden : 0 < Real.sqrt Real.pi * (D : ℝ) := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hDpos
    rw [div_mul_div_comm, div_le_one hden]
    nlinarith
  calc
    (2 * k / Real.sqrt Real.pi) * |∑' r : ℕ, ∫ s in (0 : ℝ)..y, tailTerm r s|
      ≤ (2 * k / Real.sqrt Real.pi) *
          ((2 / (D : ℝ)) *
            ∑' r : ℕ, ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j) :=
        mul_le_mul_of_nonneg_left htsum_abs (by positivity)
    _ = ((2 * k / Real.sqrt Real.pi) * (2 / (D : ℝ))) *
          ∑' r : ℕ, ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j := by
        ring
    _ ≤ 1 * ∑' r : ℕ, ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j :=
        mul_le_mul_of_nonneg_right hpref
          (tsum_nonneg fun r ↦ Finset.sum_nonneg fun j _ ↦ gaussChebTerm_nonneg k r j)
    _ = ∑' r : ℕ, ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ D < j), gaussChebTerm k r j :=
        one_mul _
    _ ≤ 2 * Real.exp (2 * k ^ 2 * t ^ 2 - t * (D : ℝ)) :=
        tsum_gaussCheb_tail_le k D ht0 ht1

theorem coeff_comp_neg_X (P : Polynomial ℝ) (k : ℕ) :
    (P.comp (-X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    have hneg : (-X : Polynomial ℝ) ^ n = C ((-1 : ℝ) ^ n) * X ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
    rw [hneg, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkn : k = n
    · subst hkn; simp; ring
    · simp [hkn]

theorem odd_poly_hasParity_and_natDegree {P : Polynomial ℝ} {D : ℕ}
    (hdeg : P.natDegree ≤ 2 * D + 2) (hodd : ∀ x : ℝ, P.eval (-x) = -P.eval x) :
    HasParity (2 * D + 1) P ∧ P.natDegree ≤ 2 * D + 1 := by
  have hcomp_eq : P.comp (-X) = -P := by
    have hzero : P.comp (-X) + P = 0 := by
      apply Polynomial.funext
      intro x
      simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_neg,
        Polynomial.eval_X, Polynomial.eval_zero, hodd x, neg_add_cancel]
    exact eq_neg_of_add_eq_zero_left hzero
  have hpar : HasParity (2 * D + 1) P := by
    rw [hasParity_iff]
    intro k hk
    have hc := congrArg (fun q : Polynomial ℝ ↦ q.coeff k) hcomp_eq
    rw [coeff_comp_neg_X, Polynomial.coeff_neg] at hc
    rcases Nat.mod_two_eq_zero_or_one k with hm | hm
    · exfalso
      have heven : Even k := Nat.even_iff.mpr hm
      rw [heven.neg_one_pow, one_mul] at hc
      exact hk (by linarith)
    · omega
  refine ⟨hpar, ?_⟩
  by_cases hP0 : P = 0
  · subst hP0; simp
  · have hne : P.natDegree ≠ 2 * D + 2 := by
      intro heq
      have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      have hmod := (hasParity_iff (2 * D + 1) P).mp hpar P.natDegree hlc
      omega
    omega

end ErfAndChebyshevApproximation

end

end Papers.arxiv_2412_18309
