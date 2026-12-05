module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03972.MarkovLukacs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Bessel Functions, Jacobi–Anger Expansion, and Stirling Truncation Bounds

This module proves the analytic polynomial approximation ingredients needed for Proposition 11
(`\label{optimalHamiltonianSimulation}`, `main.tex:489-493`) unconditionally under standard Lean
axioms:

1. **Bessel functions `besselJ`** (`besselJ`, `abs_besselJ_le`): defined by their power series,
   connected to Poisson's integral via the elementary Wallis recurrence on `[0, π]`, yielding
   `|J_k(τ)| ≤ (|τ| / 2)^k / k!` for all `k : ℕ` and `τ : ℝ`.
2. **Jacobi–Anger expansion** (`jacobiAnger_expansion`): proved via the generating-function
   factorization `e^{-i τ cos θ} = e^{(-i τ / 2) e^{iθ}} e^{(-i τ / 2) e^{-iθ}}` and exact
   reindexing of the absolutely convergent double series.
3. **Stirling factorial bound & truncation tail** (`simConst`, `stirling_factorial_bound`,
   `jacobiAnger_tail_bound`): proves `√(2π) e^{1/13} (k / e)^k ≤ k!` for all `k ≥ 1` and bounds
   the truncated Chebyshev–Bessel polynomials `jacobiAngerEven` and `jacobiAngerOdd` on `[-1, 1]`.

## Main definitions

* `Papers.arxiv_2406_03972.besselJ`: Bessel function of the first kind `J_k(τ)`.
* `Papers.arxiv_2406_03972.simConst`: Constant `c = 4 (√(2π) e^{1/13})⁻¹` from `main.tex:492`.
* `Papers.arxiv_2406_03972.jacobiAngerEven`, `jacobiAngerOdd`: Truncated even and odd real
  Chebyshev polynomials approximating `cos(τ x)` and `sin(τ x)` on `[-1, 1]`.

## Main results

* `Papers.arxiv_2406_03972.abs_besselJ_le`
* `Papers.arxiv_2406_03972.jacobiAnger_expansion`
* `Papers.arxiv_2406_03972.stirling_factorial_bound`
* `Papers.arxiv_2406_03972.jacobiAnger_truncation_bound`
-/

open scoped BigOperators
open MeasureTheory Polynomial

namespace Papers.arxiv_2406_03972

/-! ### Part 1: Bessel Functions and Poisson's Integral Bound -/

section Bessel

/-- Bessel function of the first kind `J_k(τ) = ∑_{m=0}^∞ (-1)^m (τ/2)^{k+2m} / (m! (k+m)!)`. -/
@[expose] public noncomputable def besselJ (k : ℕ) (τ : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m * (τ / 2) ^ (k + 2 * m) /
    ((m.factorial : ℝ) * ((k + m).factorial : ℝ))

/-- Helper: Wallis-type trigonometric integral `I(k, m) = ∫₀^π sin^{2k} θ cos^{2m} θ dθ`. -/
private noncomputable def wallisSinCos (k m : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * k) * Real.cos θ ^ (2 * m)

private lemma wallisSinCos_zero_pos (k : ℕ) : 0 < wallisSinCos k 0 := by
  unfold wallisSinCos
  simpa using integral_sin_pow_pos (n := 2 * k)

private lemma wallisSinCos_succ (k m : ℕ) :
    (2 * (k + m + 1) : ℝ) * wallisSinCos k (m + 1) = (2 * m + 1 : ℝ) * wallisSinCos k m := by
  let u : ℝ → ℝ := fun θ => Real.cos θ ^ (2 * m + 1)
  let u' : ℝ → ℝ := fun θ => -((2 * m + 1 : ℝ) * Real.cos θ ^ (2 * m) * Real.sin θ)
  let v : ℝ → ℝ := fun θ => Real.sin θ ^ (2 * k + 1) / (2 * k + 1 : ℝ)
  let v' : ℝ → ℝ := fun θ => Real.sin θ ^ (2 * k) * Real.cos θ
  have h2k1 : (2 * k + 1 : ℝ) ≠ 0 := by positivity
  have hu : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt u (u' θ) θ := fun θ _ => by
    have h := (Real.hasDerivAt_cos θ).pow (2 * m + 1)
    exact h.congr_deriv (by dsimp only [u']; push_cast; ring)
  have hv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt v (v' θ) θ := fun θ _ => by
    have h := ((Real.hasDerivAt_sin θ).pow (2 * k + 1)).div_const (2 * k + 1 : ℝ)
    refine h.congr_deriv ?_
    dsimp only [v']
    push_cast
    field_simp [h2k1]
  have hu'_int : IntervalIntegrable u' volume 0 Real.pi := by
    have hc : Continuous u' := by dsimp only [u']; fun_prop
    exact hc.intervalIntegrable _ _
  have hv'_int : IntervalIntegrable v' volume 0 Real.pi := by
    have hc : Continuous v' := by dsimp only [v']; fun_prop
    exact hc.intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hv0 : v 0 = 0 := by simp [v]
  have hvpi : v Real.pi = 0 := by simp [v]
  rw [hv0, hvpi, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hlhs : ∫ θ in (0 : ℝ)..Real.pi, u θ * v' θ = wallisSinCos k (m + 1) := by
    unfold wallisSinCos
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [u, v']
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
    ring
  have hrhs : -∫ θ in (0 : ℝ)..Real.pi, u' θ * v θ =
      ((2 * m + 1 : ℝ) / (2 * k + 1 : ℝ)) * (wallisSinCos k m - wallisSinCos k (m + 1)) := by
    have hcongr : ∀ θ : ℝ, -(u' θ * v θ) =
        ((2 * m + 1 : ℝ) / (2 * k + 1 : ℝ)) *
          (Real.sin θ ^ (2 * k) * Real.cos θ ^ (2 * m) -
            Real.sin θ ^ (2 * k) * Real.cos θ ^ (2 * (m + 1))) := fun θ => by
      dsimp only [u', v]
      have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [pow_succ _ (2 * k), show 2 * (m + 1) = 2 * m + 2 by omega, pow_add _ (2 * m) 2]
      rw [show -(-((2 * (m : ℝ) + 1) * Real.cos θ ^ (2 * m) * Real.sin θ) *
          (Real.sin θ ^ (2 * k) * Real.sin θ / (2 * (k : ℝ) + 1))) =
          ((2 * (m : ℝ) + 1) / (2 * (k : ℝ) + 1)) *
            (Real.sin θ ^ (2 * k) * Real.cos θ ^ (2 * m) * Real.sin θ ^ 2) by ring, hsin2]
      ring
    rw [← intervalIntegral.integral_neg]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub]
    · rfl
    · exact ((Real.continuous_sin.pow _).mul (Real.continuous_cos.pow _)).intervalIntegrable _ _
    · exact ((Real.continuous_sin.pow _).mul (Real.continuous_cos.pow _)).intervalIntegrable _ _
  rw [hlhs, hrhs] at hibp
  have hmul := congrArg (fun x => (2 * k + 1 : ℝ) * x) hibp
  field_simp [h2k1] at hmul
  linarith

private lemma wallisSinCos_eq (k m : ℕ) :
    (4 : ℝ) ^ m * (m.factorial : ℝ) * ((k + m).factorial : ℝ) * wallisSinCos k m =
      ((2 * m).factorial : ℝ) * (k.factorial : ℝ) * wallisSinCos k 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := wallisSinCos_succ k m
    have h2m : ((2 * (m + 1)).factorial : ℝ) =
        (2 * m + 2 : ℝ) * (2 * m + 1 : ℝ) * ((2 * m).factorial : ℝ) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hkm : ((k + (m + 1)).factorial : ℝ) =
        (k + m + 1 : ℝ) * ((k + m).factorial : ℝ) := by
      rw [show k + (m + 1) = (k + m) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hm1 : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [pow_succ, hm1, hkm, h2m]
    calc
      (4 : ℝ) ^ m * 4 * ((m + 1 : ℝ) * (m.factorial : ℝ)) *
          ((k + m + 1 : ℝ) * ((k + m).factorial : ℝ)) * wallisSinCos k (m + 1)
          = (2 * m + 2 : ℝ) * ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((k + m).factorial : ℝ)) *
            ((2 * (k + m + 1) : ℝ) * wallisSinCos k (m + 1)) := by ring
      _ = (2 * m + 2 : ℝ) * ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((k + m).factorial : ℝ)) *
            ((2 * m + 1 : ℝ) * wallisSinCos k m) := by rw [hstep]
      _ = (2 * m + 2 : ℝ) * (2 * m + 1 : ℝ) *
            ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((k + m).factorial : ℝ) * wallisSinCos k m) := by
              ring
      _ = (2 * m + 2 : ℝ) * (2 * m + 1 : ℝ) *
            (((2 * m).factorial : ℝ) * (k.factorial : ℝ) * wallisSinCos k 0) := by rw [ih]
      _ = (2 * m + 2 : ℝ) * (2 * m + 1 : ℝ) * ((2 * m).factorial : ℝ) *
            (k.factorial : ℝ) * wallisSinCos k 0 := by ring

/-- **Poisson's integral representation** for `besselJ k τ` (valid for all `k : ℕ`, `τ : ℝ`). -/
private lemma besselJ_eq_poisson_integral (k : ℕ) (τ : ℝ) :
    besselJ k τ =
      ((τ / 2) ^ k / ((k.factorial : ℝ) * wallisSinCos k 0)) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * k) * Real.cos (τ * Real.cos θ) := by
  let F : ℕ → ℝ → ℝ := fun m θ =>
    Real.sin θ ^ (2 * k) * ((-1 : ℝ) ^ m * (τ * Real.cos θ) ^ (2 * m) / ((2 * m).factorial : ℝ))
  have hF_sum_pt : ∀ θ : ℝ, Real.sin θ ^ (2 * k) * Real.cos (τ * Real.cos θ) =
      ∑' m : ℕ, F m θ := fun θ => by
    rw [(Real.hasSum_cos (τ * Real.cos θ)).tsum_eq.symm, ← tsum_mul_left]
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Set.Ioc 0 Real.pi)) := fun m => by
    have hc : Continuous (F m) := by dsimp only [F]; fun_prop
    exact hc.integrableOn_Ioc
  have hF_norm_le : ∀ m : ℕ,
      ∫ θ in Set.Ioc 0 Real.pi, ‖F m θ‖ ≤
        Real.pi * (|τ| ^ (2 * m) / ((2 * m).factorial : ℝ)) := fun m => by
    have hpt : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi,
        ‖F m θ‖ ≤ |τ| ^ (2 * m) / ((2 * m).factorial : ℝ) := fun θ _ => by
      dsimp only [F]
      simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg ((2 * m).factorial) : (0 : ℝ) ≤ _), mul_pow]
      have hsin : |Real.sin θ| ^ (2 * k) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
      have hcos : |Real.cos θ| ^ (2 * m) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
      have hnum : |τ| ^ (2 * m) * |Real.cos θ| ^ (2 * m) ≤ |τ| ^ (2 * m) :=
        mul_le_of_le_one_right (by positivity) hcos
      calc
        |Real.sin θ| ^ (2 * k) * (|τ| ^ (2 * m) * |Real.cos θ| ^ (2 * m) / ((2 * m).factorial : ℝ))
            ≤ 1 * (|τ| ^ (2 * m) / ((2 * m).factorial : ℝ)) :=
              mul_le_mul hsin (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _))
                (by positivity) zero_le_one
        _ = |τ| ^ (2 * m) / ((2 * m).factorial : ℝ) := one_mul _
    calc
      ∫ θ in Set.Ioc 0 Real.pi, ‖F m θ‖
          ≤ ∫ _ in Set.Ioc 0 Real.pi, |τ| ^ (2 * m) / ((2 * m).factorial : ℝ) :=
            setIntegral_mono_on (hF_int m).norm (integrableOn_const (by simp)) measurableSet_Ioc hpt
      _ = Real.pi * (|τ| ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le Real.pi_pos.le, sub_zero]
  have hF_norm_summable : Summable fun m : ℕ => ∫ θ in Set.Ioc 0 Real.pi, ‖F m θ‖ :=
    Summable.of_nonneg_of_le
      (fun m => integral_nonneg fun _ => norm_nonneg _)
      hF_norm_le
      ((Real.hasSum_cosh |τ|).summable.mul_left Real.pi)
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_summable
  have hint_eq : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * k) * Real.cos (τ * Real.cos θ) =
      ∑' m : ℕ, ((-1 : ℝ) ^ m * τ ^ (2 * m) / ((2 * m).factorial : ℝ)) * wallisSinCos k m := by
    simp_rw [hF_sum_pt]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← hswap]
    refine tsum_congr fun m => ?_
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hpull : ∀ θ : ℝ, F m θ =
        ((-1 : ℝ) ^ m * τ ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          (Real.sin θ ^ (2 * k) * Real.cos θ ^ (2 * m)) := fun θ => by
      dsimp only [F]; rw [mul_pow]; ring
    simp_rw [hpull]
    rw [intervalIntegral.integral_const_mul]
    rfl
  rw [hint_eq, ← tsum_mul_left]
  unfold besselJ
  refine tsum_congr fun m => ?_
  have hW := wallisSinCos_eq k m
  have hW0_ne : wallisSinCos k 0 ≠ 0 := ne_of_gt (wallisSinCos_zero_pos k)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hkmf : ((k + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + m))
  have h2mf : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
  have hW_div : wallisSinCos k m / wallisSinCos k 0 =
      ((2 * m).factorial : ℝ) * (k.factorial : ℝ) /
        ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((k + m).factorial : ℝ)) := by
    rw [div_eq_div_iff hW0_ne (by positivity)]
    linarith
  have hpow : (τ / 2) ^ (k + 2 * m) = (τ / 2) ^ k * τ ^ (2 * m) / (4 : ℝ) ^ m := by
    rw [pow_add, div_pow, div_pow, show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by
      rw [pow_mul]; norm_num]
    ring
  rw [hpow]
  calc
    (-1 : ℝ) ^ m * ((τ / 2) ^ k * τ ^ (2 * m) / 4 ^ m) /
        ((m.factorial : ℝ) * ((k + m).factorial : ℝ))
        = (τ / 2) ^ k / (k.factorial : ℝ) * ((-1 : ℝ) ^ m * τ ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          (((2 * m).factorial : ℝ) * (k.factorial : ℝ) /
            (4 ^ m * (m.factorial : ℝ) * ((k + m).factorial : ℝ))) := by
            field_simp [hkf, hmf, hkmf, h2mf, h4m]
    _ = (τ / 2) ^ k / (k.factorial : ℝ) * ((-1 : ℝ) ^ m * τ ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          (wallisSinCos k m / wallisSinCos k 0) := by rw [← hW_div]
    _ = (τ / 2) ^ k / ((k.factorial : ℝ) * wallisSinCos k 0) *
          ((-1 : ℝ) ^ m * τ ^ (2 * m) / ((2 * m).factorial : ℝ) * wallisSinCos k m) := by
            field_simp [hkf, hW0_ne, h2mf]

/-- **Bessel decay bound**: `|J_k(τ)| ≤ (|τ| / 2)^k / k!` for all `k : ℕ` and `τ : ℝ`. -/
public theorem abs_besselJ_le (k : ℕ) (τ : ℝ) :
    |besselJ k τ| ≤ (|τ| / 2) ^ k / (k.factorial : ℝ) := by
  rw [besselJ_eq_poisson_integral, abs_mul, abs_div, abs_pow, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (wallisSinCos_zero_pos k))]
  have hint_le : |∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * k) * Real.cos (τ * Real.cos θ)| ≤
      wallisSinCos k 0 := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) Real.pi_pos.le
      (f := fun θ => Real.sin θ ^ (2 * k) * Real.cos (τ * Real.cos θ))
    refine h1.trans ?_
    unfold wallisSinCos
    refine intervalIntegral.integral_mono_on Real.pi_pos.le ?_ ?_ fun θ _ => ?_
    · have hc : Continuous fun θ => |Real.sin θ ^ (2 * k) * Real.cos (τ * Real.cos θ)| := by
        fun_prop
      exact hc.intervalIntegrable _ _
    · exact ((Real.continuous_sin.pow _).mul (Real.continuous_cos.pow _)).intervalIntegrable _ _
    · simp only [Nat.mul_zero, pow_zero, mul_one, abs_mul, abs_pow]
      have hsin_nn : 0 ≤ Real.sin θ ^ (2 * k) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
      have habs_sin : |Real.sin θ| ^ (2 * k) = Real.sin θ ^ (2 * k) := by
        rw [pow_mul, sq_abs, ← pow_mul]
      rw [habs_sin]
      exact mul_le_of_le_one_right hsin_nn (Real.abs_cos_le_one _)
  calc
    (|τ| / 2) ^ k / ((k.factorial : ℝ) * wallisSinCos k 0) *
        |∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * k) * Real.cos (τ * Real.cos θ)|
        ≤ (|τ| / 2) ^ k / ((k.factorial : ℝ) * wallisSinCos k 0) * wallisSinCos k 0 :=
          mul_le_mul_of_nonneg_left hint_le
            (div_nonneg (by positivity)
              (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (wallisSinCos_zero_pos k)).le)
    _ = (|τ| / 2) ^ k / (k.factorial : ℝ) := by
          have hW0_ne : wallisSinCos k 0 ≠ 0 := ne_of_gt (wallisSinCos_zero_pos k)
          field_simp [hW0_ne]

/-- Summability of the Jacobi–Anger series `k ↦ (-i)^{k+1} J_{k+1}(τ) T_{k+1}(x)` for `|x| ≤ 1`. -/
public lemma summable_besselJ_norm (τ : ℝ) :
    Summable fun k : ℕ => |besselJ (k + 1) τ| := by
  have h1 : Summable fun k : ℕ => (|τ| / 2) ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial (|τ| / 2)
  have h2 : Summable fun k : ℕ => (|τ| / 2) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
    (summable_nat_add_iff 1).mpr h1
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => abs_besselJ_le (k + 1) τ) h2

/-- **Jacobi–Anger expansion** (`e^{-i τ cos θ} = J₀(τ) + 2 ∑_{k≥1} (-i)^k J_k(τ) T_k(cos θ)`). -/
public theorem jacobiAnger_expansion (τ θ : ℝ) :
    Complex.exp (-Complex.I * (τ : ℂ) * (Real.cos θ : ℂ)) =
      (besselJ 0 τ : ℂ) + 2 * ∑' k : ℕ,
        (-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) *
          (((Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (Real.cos θ) : ℝ) : ℂ) := by
  let a : ℂ := -Complex.I * ((τ / 2 : ℝ) : ℂ)
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  let zi : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
  have hzzi : z * zi = 1 := by
    dsimp only [z, zi]; rw [← Complex.exp_add]; simp
  have hcos_eq : (Real.cos θ : ℂ) = (z + zi) / 2 := by
    have h1 : z = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
      dsimp only [z]; rw [mul_comm, Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm]
    have h2 : zi = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
      dsimp only [zi]
      rw [show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm, sub_eq_add_neg]
    rw [h1, h2]; ring
  have hfact : Complex.exp (-Complex.I * (τ : ℂ) * (Real.cos θ : ℂ)) =
      Complex.exp (a * z) * Complex.exp (a * zi) := by
    rw [← Complex.exp_add, hcos_eq]
    congr 1; dsimp only [a]; push_cast; ring
  rw [hfact]
  -- Expand both exponentials as power series
  let u : ℕ → ℂ := fun p => (a * z) ^ p / (p.factorial : ℂ)
  let v : ℕ → ℂ := fun q => (a * zi) ^ q / (q.factorial : ℂ)
  have hu_sum : HasSum u (Complex.exp (a * z)) := by
    simpa [u, Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (a * z)
  have hv_sum : HasSum v (Complex.exp (a * zi)) := by
    simpa [v, Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (a * zi)
  have hu_norm : Summable (fun p : ℕ => ‖u p‖) := by
    have h := Real.summable_pow_div_factorial ‖a * z‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) h
    simp [u, norm_pow]
  have hv_norm : Summable (fun q : ℕ => ‖v q‖) := by
    have h := Real.summable_pow_div_factorial ‖a * zi‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) h
    simp [v, norm_pow]
  have huv_norm : Summable (fun pq : ℕ × ℕ => ‖u pq.1 * v pq.2‖) := by
    simpa [norm_mul] using
      hu_norm.mul_of_nonneg hv_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have huv_sum : Summable (fun pq : ℕ × ℕ => u pq.1 * v pq.2) := huv_norm.of_norm
  rw [← hu_sum.tsum_eq, ← hv_sum.tsum_eq,
    Summable.tsum_mul_tsum hu_norm.of_norm hv_norm.of_norm huv_sum]
  -- Partition `ℕ × ℕ ≃ ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ)` into diagonal, upper triangle, and lower triangle
  let e : ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ≃ ℕ × ℕ := {
    toFun := fun x => match x with
      | Sum.inl m => (m, m)
      | Sum.inr (Sum.inl (k, m)) => (m + k + 1, m)
      | Sum.inr (Sum.inr (k, m)) => (m, m + k + 1)
    invFun := fun pq =>
      if pq.1 = pq.2 then Sum.inl pq.1
      else if pq.2 < pq.1 then Sum.inr (Sum.inl (pq.1 - pq.2 - 1, pq.2))
      else Sum.inr (Sum.inr (pq.2 - pq.1 - 1, pq.1))
    left_inv := fun x => by
      rcases x with m | ⟨⟨k, m⟩ | ⟨k, m⟩⟩
      · simp
      · have h1 : m + k + 1 ≠ m := by omega
        have h2 : m < m + k + 1 := by omega
        simp only [h1, ↓reduceIte, h2, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, and_true]
        omega
      · have h1 : m ≠ m + k + 1 := by omega
        have h2 : ¬ (m + k + 1 < m) := by omega
        simp only [h1, ↓reduceIte, h2, Sum.inr.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true]
        omega
    right_inv := fun ⟨p, q⟩ => by
      by_cases hpq : p = q
      · subst hpq; simp
      · by_cases hlt : q < p
        · simp only [hpq, ↓reduceIte, hlt, Prod.mk.injEq, and_true]; omega
        · simp only [hpq, ↓reduceIte, hlt, Prod.mk.injEq, true_and]; omega
  }
  have he_sum : Summable (fun x => u (e x).1 * v (e x).2) := huv_sum.comp_injective e.injective
  rw [← Equiv.tsum_eq e (fun pq : ℕ × ℕ => u pq.1 * v pq.2)]
  have hsum_inr : Summable (fun x : (ℕ × ℕ) ⊕ (ℕ × ℕ) =>
      u (e (Sum.inr x)).1 * v (e (Sum.inr x)).2) :=
    he_sum.comp_injective Sum.inr_injective
  have hsum_inl : Summable (fun m : ℕ => u (e (Sum.inl m)).1 * v (e (Sum.inl m)).2) :=
    he_sum.comp_injective Sum.inl_injective
  have hsum_up : Summable (fun km : ℕ × ℕ =>
      u (e (Sum.inr (Sum.inl km))).1 * v (e (Sum.inr (Sum.inl km))).2) :=
    hsum_inr.comp_injective Sum.inl_injective
  have hsum_lo : Summable (fun km : ℕ × ℕ =>
      u (e (Sum.inr (Sum.inr km))).1 * v (e (Sum.inr (Sum.inr km))).2) :=
    hsum_inr.comp_injective Sum.inr_injective
  have htsum_sum : ∀ {α β : Type} {f : α ⊕ β → ℂ},
      Summable (fun a => f (Sum.inl a)) → Summable (fun b => f (Sum.inr b)) →
      ∑' x : α ⊕ β, f x = (∑' a : α, f (Sum.inl a)) + ∑' b : β, f (Sum.inr b) := by
    intro α β f ha hb
    have hL : HasSum (Function.extend (@Sum.inl α β) (fun a => f (Sum.inl a)) 0)
        (∑' a : α, f (Sum.inl a)) := (hasSum_extend_zero (@Sum.inl_injective α β)).mpr ha.hasSum
    have hR : HasSum (Function.extend (@Sum.inr α β) (fun b => f (Sum.inr b)) 0)
        (∑' b : β, f (Sum.inr b)) := (hasSum_extend_zero (@Sum.inr_injective α β)).mpr hb.hasSum
    have hadd := hL.add hR
    have heq : (fun x : α ⊕ β => Function.extend (@Sum.inl α β) (fun a => f (Sum.inl a)) 0 x +
        Function.extend (@Sum.inr α β) (fun b => f (Sum.inr b)) 0 x) = f := by
      ext x
      rcases x with a | b
      · rw [Sum.inl_injective.extend_apply,
          Function.extend_apply' _ _ _ (fun ⟨b, hb⟩ => Sum.inr_ne_inl hb), Pi.zero_apply, add_zero]
      · rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => Sum.inl_ne_inr ha),
          Sum.inr_injective.extend_apply, Pi.zero_apply, zero_add]
    rw [heq] at hadd
    exact hadd.tsum_eq
  have hsplit1 : (∑' x : ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ), u (e x).1 * v (e x).2) =
      (∑' m : ℕ, u (e (Sum.inl m)).1 * v (e (Sum.inl m)).2) +
      ∑' x : (ℕ × ℕ) ⊕ (ℕ × ℕ), u (e (Sum.inr x)).1 * v (e (Sum.inr x)).2 :=
    htsum_sum (f := fun x => u (e x).1 * v (e x).2) hsum_inl hsum_inr
  have hsplit2 : (∑' x : (ℕ × ℕ) ⊕ (ℕ × ℕ), u (e (Sum.inr x)).1 * v (e (Sum.inr x)).2) =
      (∑' km : ℕ × ℕ, u (e (Sum.inr (Sum.inl km))).1 * v (e (Sum.inr (Sum.inl km))).2) +
      ∑' km : ℕ × ℕ, u (e (Sum.inr (Sum.inr km))).1 * v (e (Sum.inr (Sum.inr km))).2 :=
    htsum_sum (f := fun x => u (e (Sum.inr x)).1 * v (e (Sum.inr x)).2) hsum_up hsum_lo
  rw [hsplit1, hsplit2]
  -- Evaluate each of the three pieces!
  have ha_pow : ∀ (k m : ℕ), a ^ (k + 2 * m) =
      (-Complex.I) ^ k * (((-1 : ℝ) ^ m * (τ / 2) ^ (k + 2 * m) : ℝ) : ℂ) := fun k m => by
    dsimp only [a]
    rw [mul_pow, pow_add, pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by simp [Complex.I_sq]]
    push_cast; ring
  have hdiag : ∑' m : ℕ, u (e (Sum.inl m)).1 * v (e (Sum.inl m)).2 = (besselJ 0 τ : ℂ) := by
    have hterm : ∀ m : ℕ, u (e (Sum.inl m)).1 * v (e (Sum.inl m)).2 =
        (((-1 : ℝ) ^ m * (τ / 2) ^ (0 + 2 * m) /
          ((m.factorial : ℝ) * ((0 + m).factorial : ℝ)) : ℝ) : ℂ) := fun m => by
      dsimp only [e, u, v]
      have hzm : z ^ m * zi ^ m = 1 := by rw [← mul_pow, hzzi, one_pow]
      have ha2m := ha_pow 0 m
      simp only [zero_add, pow_zero, one_mul] at ha2m ⊢
      calc
        (a * z) ^ m / (m.factorial : ℂ) * ((a * zi) ^ m / (m.factorial : ℂ))
            = (a ^ (2 * m) * (z ^ m * zi ^ m)) / ((m.factorial : ℂ) * (m.factorial : ℂ)) := by
              rw [mul_pow, mul_pow, two_mul, pow_add]; ring
        _ = (((-1 : ℝ) ^ m * (τ / 2) ^ (2 * m) /
              ((m.factorial : ℝ) * (m.factorial : ℝ)) : ℝ) : ℂ) := by
              rw [hzm, mul_one, ha2m]; push_cast; rfl
    simp_rw [hterm]
    unfold besselJ
    rw [← Complex.ofReal_tsum]
  have hup_term : ∀ (k m : ℕ),
      u (e (Sum.inr (Sum.inl (k, m)))).1 * v (e (Sum.inr (Sum.inl (k, m)))).2 =
      (-Complex.I) ^ (k + 1) * z ^ (k + 1) *
        (((-1 : ℝ) ^ m * (τ / 2) ^ ((k + 1) + 2 * m) /
          ((m.factorial : ℝ) * (((k + 1) + m).factorial : ℝ)) : ℝ) : ℂ) := fun k m => by
    dsimp only [e, u, v]
    have hzm : z ^ (m + k + 1) * zi ^ m = z ^ (k + 1) := by
      rw [show m + k + 1 = (k + 1) + m by omega, pow_add, mul_assoc, ← mul_pow, hzzi, one_pow,
        mul_one]
    have hap : a ^ (m + k + 1) * a ^ m = a ^ ((k + 1) + 2 * m) := by
      rw [← pow_add]; congr 1; omega
    calc
      (a * z) ^ (m + k + 1) / ((m + k + 1).factorial : ℂ) *
          ((a * zi) ^ m / (m.factorial : ℂ))
          = (a ^ (m + k + 1) * a ^ m) * (z ^ (m + k + 1) * zi ^ m) /
              ((m.factorial : ℂ) * (((k + 1) + m).factorial : ℂ)) := by
            rw [mul_pow, mul_pow, show m + k + 1 = (k + 1) + m by omega]; ring
      _ = (-Complex.I) ^ (k + 1) * z ^ (k + 1) *
            (((-1 : ℝ) ^ m * (τ / 2) ^ ((k + 1) + 2 * m) /
              ((m.factorial : ℝ) * (((k + 1) + m).factorial : ℝ)) : ℝ) : ℂ) := by
            rw [hap, hzm, ha_pow (k + 1) m]; push_cast; ring
  have hlo_term : ∀ (k m : ℕ),
      u (e (Sum.inr (Sum.inr (k, m)))).1 * v (e (Sum.inr (Sum.inr (k, m)))).2 =
      (-Complex.I) ^ (k + 1) * zi ^ (k + 1) *
        (((-1 : ℝ) ^ m * (τ / 2) ^ ((k + 1) + 2 * m) /
          ((m.factorial : ℝ) * (((k + 1) + m).factorial : ℝ)) : ℝ) : ℂ) := fun k m => by
    dsimp only [e, u, v]
    have hzm : z ^ m * zi ^ (m + k + 1) = zi ^ (k + 1) := by
      rw [show m + k + 1 = m + (k + 1) by omega, pow_add, ← mul_assoc, ← mul_pow, hzzi, one_pow,
        one_mul]
    have hap : a ^ m * a ^ (m + k + 1) = a ^ ((k + 1) + 2 * m) := by
      rw [← pow_add]; congr 1; omega
    calc
      (a * z) ^ m / (m.factorial : ℂ) *
          ((a * zi) ^ (m + k + 1) / ((m + k + 1).factorial : ℂ))
          = (a ^ m * a ^ (m + k + 1)) * (z ^ m * zi ^ (m + k + 1)) /
              ((m.factorial : ℂ) * (((k + 1) + m).factorial : ℂ)) := by
            rw [mul_pow, mul_pow, show m + k + 1 = (k + 1) + m by omega]; ring
      _ = (-Complex.I) ^ (k + 1) * zi ^ (k + 1) *
            (((-1 : ℝ) ^ m * (τ / 2) ^ ((k + 1) + 2 * m) /
              ((m.factorial : ℝ) * (((k + 1) + m).factorial : ℝ)) : ℝ) : ℂ) := by
            rw [hap, hzm, ha_pow (k + 1) m]; push_cast; ring
  have hup : ∑' km : ℕ × ℕ,
      u (e (Sum.inr (Sum.inl km))).1 * v (e (Sum.inr (Sum.inl km))).2 =
      ∑' k : ℕ, (-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) * z ^ (k + 1) := by
    rw [hsum_up.tsum_prod' fun k => hsum_up.comp_injective (Prod.mk_right_injective k)]
    refine tsum_congr fun k => ?_
    simp_rw [hup_term k, tsum_mul_left, ← Complex.ofReal_tsum]
    unfold besselJ; ring
  have hlo : ∑' km : ℕ × ℕ,
      u (e (Sum.inr (Sum.inr km))).1 * v (e (Sum.inr (Sum.inr km))).2 =
      ∑' k : ℕ, (-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) * zi ^ (k + 1) := by
    rw [hsum_lo.tsum_prod' fun k => hsum_lo.comp_injective (Prod.mk_right_injective k)]
    refine tsum_congr fun k => ?_
    simp_rw [hlo_term k, tsum_mul_left, ← Complex.ofReal_tsum]
    unfold besselJ; ring
  rw [hdiag, hup, hlo]
  have hnorm_z : ‖z‖ = 1 := by
    dsimp only [z]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hnorm_zi : ‖zi‖ = 1 := by
    dsimp only [zi]
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hsum_k1 : Summable fun k : ℕ =>
      (-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) * z ^ (k + 1) := by
    refine Summable.of_norm_bounded (summable_besselJ_norm τ) fun k => ?_
    simp [norm_pow, hnorm_z]
  have hsum_k2 : Summable fun k : ℕ =>
      (-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) * zi ^ (k + 1) := by
    refine Summable.of_norm_bounded (summable_besselJ_norm τ) fun k => ?_
    simp [norm_pow, hnorm_zi]
  rw [← hsum_k1.tsum_add hsum_k2, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k => ?_
  have hcos_k : z ^ (k + 1) + zi ^ (k + 1) =
      2 * (((Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (Real.cos θ) : ℝ) : ℂ) := by
    rw [Polynomial.Chebyshev.T_real_cos]
    have hzk : z ^ (k + 1) = Complex.exp ((((k + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) := by
      dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hzik : zi ^ (k + 1) = Complex.exp (-((((k + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I)) := by
      dsimp only [zi]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hzk, hzik, Complex.exp_mul_I,
      show -((((k + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) =
        ((-(((k + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Int.cast_natCast]
    ring
  calc
    (-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) * z ^ (k + 1) +
        (-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) * zi ^ (k + 1)
        = (-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) * (z ^ (k + 1) + zi ^ (k + 1)) := by
          ring
    _ = 2 * ((-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) *
          (((Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (Real.cos θ) : ℝ) : ℂ)) := by
          rw [hcos_k]; ring

end Bessel

/-! ### Part 2: Stirling Bound and Truncated Chebyshev–Bessel Polynomials -/

section Truncation

/-- Constant `c = 4 (√(2π) e^{1/13})⁻¹ ≈ 1.47762` from Proposition 11 (`main.tex:492`). -/
@[expose] public noncomputable def simConst : ℝ :=
  4 * (Real.sqrt (2 * Real.pi) * Real.exp (1 / 13))⁻¹

public lemma simConst_gt_one : 1 < simConst := by
  unfold simConst
  have hsqrt : Real.sqrt (2 * Real.pi) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d4]
  have hexp : Real.exp (1 / 13 : ℝ) < 13 / 12 := by
    have h1 := Real.add_one_le_exp (-(1 / 13 : ℝ))
    have hpos : (0 : ℝ) < 12 / 13 := by norm_num
    rw [Real.exp_neg] at h1
    have h2 : (Real.exp (1 / 13 : ℝ))⁻¹ ≥ 12 / 13 := by linarith
    have h3 : Real.exp (1 / 13 : ℝ) ≤ 13 / 12 := by
      have := inv_anti₀ hpos h2
      simpa using this
    have hstrict : Real.exp (1 / 13 : ℝ) ≠ 13 / 12 := by
      intro heq
      have h4 := Real.add_one_lt_exp (by norm_num : (-(1 / 13 : ℝ)) ≠ 0)
      rw [Real.exp_neg, heq] at h4
      norm_num at h4
    exact lt_of_le_of_ne h3 hstrict
  have hprod : Real.sqrt (2 * Real.pi) * Real.exp (1 / 13 : ℝ) < 4 := by
    have hpos1 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hpos2 : 0 < Real.exp (1 / 13 : ℝ) := Real.exp_pos _
    nlinarith
  have hpos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (1 / 13 : ℝ) := by positivity
  rw [← div_eq_mul_inv, one_lt_div hpos]
  exact hprod

/-- **Stirling factorial lower bound** (`k! ≥ √(2π) e^{1/13} (k / e)^k` for all `k ≥ 1`). -/
public theorem stirling_factorial_bound {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt (2 * Real.pi) * Real.exp (1 / 13) * ((k : ℝ) / Real.exp 1) ^ k ≤
      (k.factorial : ℝ) := by
  by_cases hk1 : k = 1
  · subst hk1
    simp only [Nat.cast_one, pow_one, Nat.factorial_one]
    -- Equivalent to `√(2π) * e^{1/13} ≤ e`, i.e., `2π ≤ e^{24/13} = e * e^{11/13}`
    have h2pi : 2 * Real.pi < 6.2832 := by linarith [Real.pi_lt_d4]
    have he11 : (2.326 : ℝ) ≤ Real.exp (11 / 13 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 13) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have he24 : 2 * Real.pi ≤ Real.exp (24 / 13 : ℝ) := by
      have hsplit : Real.exp (24 / 13 : ℝ) = Real.exp 1 * Real.exp (11 / 13 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsplit]
      have he1 := Real.exp_one_gt_d9
      nlinarith
    have hsqrt_le : Real.sqrt (2 * Real.pi) ≤ Real.exp (12 / 13 : ℝ) := by
      have hsq : (Real.exp (12 / 13 : ℝ)) ^ 2 = Real.exp (24 / 13 : ℝ) := by
        rw [sq, ← Real.exp_add]; congr 1; norm_num
      rw [Real.sqrt_le_left (Real.exp_pos _).le, hsq]
      exact he24
    have hprod : Real.sqrt (2 * Real.pi) * Real.exp (1 / 13 : ℝ) ≤ Real.exp 1 := by
      calc
        Real.sqrt (2 * Real.pi) * Real.exp (1 / 13 : ℝ)
            ≤ Real.exp (12 / 13 : ℝ) * Real.exp (1 / 13 : ℝ) :=
              mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le
        _ = Real.exp 1 := by rw [← Real.exp_add]; congr 1; norm_num
    rw [mul_one_div, div_le_one (Real.exp_pos 1)]
    exact hprod
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
      have h : (2 : ℕ) ≤ k := by omega
      exact_mod_cast h
    have hst := Stirling.le_factorial_stirling k
    have hexp_le : Real.exp (1 / 13 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      have h1 := Real.add_one_le_exp (-(2 / 13 : ℝ))
      rw [Real.exp_neg] at h1
      have h2 : Real.exp (2 / 13 : ℝ) ≤ 13 / 11 := by
        have h1' : (11 / 13 : ℝ) ≤ (Real.exp (2 / 13 : ℝ))⁻¹ := by linarith
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 11 / 13) h1'
        simpa using this
      have hsq : (Real.exp (1 / 13 : ℝ)) ^ 2 ≤ (k : ℝ) := by
        rw [sq, ← Real.exp_add, show (1 / 13 : ℝ) + 1 / 13 = 2 / 13 by norm_num]
        linarith
      rw [Real.le_sqrt (Real.exp_pos _).le (by positivity)]
      exact hsq
    calc
      Real.sqrt (2 * Real.pi) * Real.exp (1 / 13) * ((k : ℝ) / Real.exp 1) ^ k
          ≤ Real.sqrt (2 * Real.pi) * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)) (by positivity)
      _ = Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k := by
            rw [← Real.sqrt_mul (by positivity)]
      _ ≤ (k.factorial : ℝ) := hst

/-- Elementary degree and parity of Chebyshev polynomials `T_n`. -/
public lemma chebyshev_T_degree_and_parity (n : ℕ) :
    (∀ k, n < k → (Polynomial.Chebyshev.T ℝ (n : ℤ)).coeff k = 0) ∧
    HasParity (Polynomial.Chebyshev.T ℝ (n : ℤ)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      constructor
      · intro k hk; rw [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.coeff_one]
        split_ifs <;> first | omega | rfl
      · intro k hk; rw [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.coeff_one]
        split_ifs <;> first | omega | rfl
    | 1 =>
      constructor
      · intro k hk; rw [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.coeff_X]
        split_ifs <;> first | omega | rfl
      · intro k hk; rw [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.coeff_X]
        split_ifs <;> first | omega | rfl
    | m + 2 =>
      obtain ⟨hd1, hp1⟩ := ih (m + 1) (by omega)
      obtain ⟨hd0, hp0⟩ := ih m (by omega)
      have hrec : Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) =
          Polynomial.C (2 : ℝ) * (Polynomial.X * Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)) -
            Polynomial.Chebyshev.T ℝ (m : ℤ) := by
        rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; ring,
          show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring,
          Polynomial.Chebyshev.T_add_two]
        simp [map_ofNat, mul_assoc]
      constructor
      · intro k hk
        rw [hrec, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have h0 : (Polynomial.Chebyshev.T ℝ (m : ℤ)).coeff k = 0 := hd0 k (by omega)
        rw [h0, sub_zero]
        cases k with
        | zero => omega
        | succ k' => rw [Polynomial.coeff_X_mul, hd1 k' (by omega), mul_zero]
      · intro k hk
        rw [hrec, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have h0 : (Polynomial.Chebyshev.T ℝ (m : ℤ)).coeff k = 0 := hp0 k (by omega)
        rw [h0, sub_zero]
        cases k with
        | zero => simp
        | succ k' => rw [Polynomial.coeff_X_mul, hp1 k' (by omega), mul_zero]

/-- Truncated even Chebyshev–Bessel polynomial approximating `cos(τ x)` up to degree `R`. -/
@[expose] public noncomputable def jacobiAngerEven (R : ℕ) (τ : ℝ) : Polynomial ℝ :=
  Polynomial.C (besselJ 0 τ) +
    ∑ k ∈ (Finset.range R).filter (fun k => (k + 1) % 2 = 0),
      Polynomial.C (2 * (-1 : ℝ) ^ ((k + 1) / 2) * besselJ (k + 1) τ) *
        Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)

/-- Truncated odd Chebyshev–Bessel polynomial approximating `sin(τ x)` up to degree `R`. -/
@[expose] public noncomputable def jacobiAngerOdd (R : ℕ) (τ : ℝ) : Polynomial ℝ :=
  ∑ k ∈ (Finset.range R).filter (fun k => (k + 1) % 2 = 1),
    Polynomial.C (2 * (-1 : ℝ) ^ (k / 2) * besselJ (k + 1) τ) *
      Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)

public lemma jacobiAngerEven_degree_parity (R : ℕ) (τ : ℝ) :
    let dEven := if R % 2 = 0 then R else R - 1
    (∀ k, dEven < k → (jacobiAngerEven R τ).coeff k = 0) ∧
    HasParity (jacobiAngerEven R τ) dEven := by
  dsimp only
  set dEven := if R % 2 = 0 then R else R - 1
  have hdEven_even : dEven % 2 = 0 := by dsimp only [dEven]; split_ifs <;> omega
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (j : ℕ),
      (∑ k ∈ s, f k).coeff j = ∑ k ∈ s, (f k).coeff j := by
    intro s f j
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp only [Finset.sum_cons, Polynomial.coeff_add, ih]
  constructor
  · intro j hj
    unfold jacobiAngerEven
    rw [Polynomial.coeff_add, Polynomial.coeff_C, hcoeff_sum]
    have hC0 : (if j = 0 then besselJ 0 τ else 0) = 0 := by split_ifs <;> first | omega | rfl
    rw [hC0, zero_add]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hk1_le : k + 1 ≤ dEven := by dsimp only [dEven]; split_ifs <;> omega
    rw [Polynomial.coeff_C_mul, (chebyshev_T_degree_and_parity (k + 1)).1 j (by omega), mul_zero]
  · intro j hj
    unfold jacobiAngerEven
    rw [Polynomial.coeff_add, Polynomial.coeff_C, hcoeff_sum]
    have hC0 : (if j = 0 then besselJ 0 τ else 0) = 0 := by split_ifs <;> first | omega | rfl
    rw [hC0, zero_add]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Polynomial.coeff_C_mul, (chebyshev_T_degree_and_parity (k + 1)).2 j (by omega), mul_zero]

public lemma jacobiAngerOdd_degree_parity {R : ℕ} (hR : 1 ≤ R) (τ : ℝ) :
    let dOdd := if R % 2 = 1 then R else R - 1
    (∀ k, dOdd < k → (jacobiAngerOdd R τ).coeff k = 0) ∧
    HasParity (jacobiAngerOdd R τ) dOdd := by
  dsimp only
  set dOdd := if R % 2 = 1 then R else R - 1
  have hdOdd_odd : dOdd % 2 = 1 := by dsimp only [dOdd]; split_ifs <;> omega
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (j : ℕ),
      (∑ k ∈ s, f k).coeff j = ∑ k ∈ s, (f k).coeff j := by
    intro s f j
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp only [Finset.sum_cons, Polynomial.coeff_add, ih]
  constructor
  · intro j hj
    unfold jacobiAngerOdd
    rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hk1_le : k + 1 ≤ dOdd := by dsimp only [dOdd]; split_ifs <;> omega
    rw [Polynomial.coeff_C_mul, (chebyshev_T_degree_and_parity (k + 1)).1 j (by omega), mul_zero]
  · intro j hj
    unfold jacobiAngerOdd
    rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Polynomial.coeff_C_mul, (chebyshev_T_degree_and_parity (k + 1)).2 j (by omega), mul_zero]

/-- Exact polynomial-sum identity: `jacobiAngerEven R τ (x) - i * jacobiAngerOdd R τ (x)` equals
the degree-`≤ R` partial sum of the Jacobi–Anger series. -/
public lemma jacobiAnger_partial_sum (R : ℕ) (τ x : ℝ) :
    (((jacobiAngerEven R τ).eval x : ℝ) : ℂ) -
      Complex.I * (((jacobiAngerOdd R τ).eval x : ℝ) : ℂ) =
      (besselJ 0 τ : ℂ) + 2 * ∑ k ∈ Finset.range R,
        (-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) *
          (((Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval x : ℝ) : ℂ) := by
  have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ),
      (∑ k ∈ s, f k).eval x = ∑ k ∈ s, (f k).eval x := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp only [Finset.sum_cons, Polynomial.eval_add, ih]
  unfold jacobiAngerEven jacobiAngerOdd
  rw [Polynomial.eval_add, Polynomial.eval_C, heval_sum, heval_sum,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range R) (fun k => (k + 1) % 2 = 0)
    (fun k => (-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) *
      (((Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval x : ℝ) : ℂ))).symm
  rw [hsplit, mul_add, ← add_assoc]
  have heven : ∑ k ∈ (Finset.range R).filter (fun k => (k + 1) % 2 = 0),
      (((Polynomial.C (2 * (-1 : ℝ) ^ ((k + 1) / 2) * besselJ (k + 1) τ) *
        Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval x : ℝ) : ℂ) =
      2 * ∑ k ∈ (Finset.range R).filter (fun k => (k + 1) % 2 = 0),
        (-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) *
          (((Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval x : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_filter] at hk
    have hpow : (-Complex.I) ^ (k + 1) = (((-1 : ℝ) ^ ((k + 1) / 2) : ℝ) : ℂ) := by
      conv_lhs => rw [show k + 1 = 2 * ((k + 1) / 2) by omega]
      rw [pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by simp [Complex.I_sq]]
      push_cast; rfl
    rw [hpow, Polynomial.eval_mul, Polynomial.eval_C]
    push_cast; ring
  have hfilter_odd : (Finset.range R).filter (fun k => ¬ (k + 1) % 2 = 0) =
      (Finset.range R).filter (fun k => (k + 1) % 2 = 1) := by
    ext k; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [hfilter_odd]
  have hodd : -Complex.I * ∑ k ∈ (Finset.range R).filter (fun k => (k + 1) % 2 = 1),
      (((Polynomial.C (2 * (-1 : ℝ) ^ (k / 2) * besselJ (k + 1) τ) *
        Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval x : ℝ) : ℂ) =
      2 * ∑ k ∈ (Finset.range R).filter (fun k => (k + 1) % 2 = 1),
        (-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) *
          (((Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval x : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_filter] at hk
    have hpow : (-Complex.I) ^ (k + 1) = (-Complex.I) * (((-1 : ℝ) ^ (k / 2) : ℝ) : ℂ) := by
      conv_lhs => rw [show k + 1 = 2 * (k / 2) + 1 by omega]
      rw [pow_succ, pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by simp [Complex.I_sq]]
      push_cast; ring
    rw [hpow, Polynomial.eval_mul, Polynomial.eval_C]
    push_cast; ring
  rw [heven, sub_eq_add_neg, ← neg_mul, hodd]

/-- **Jacobi–Anger truncation error bound**: for `0 < δ ≤ 2` and
`R ≥ (e / 2) * |τ| + log(2 c / δ)` (`R ≥ 1`), every `x ∈ [-1, 1]` satisfies
`‖e^{-i τ x} - (jacobiAngerEven R τ (x) - i * jacobiAngerOdd R τ (x))‖ ≤ δ / (4 (e - 1))`. -/
public theorem jacobiAnger_truncation_bound {τ δ : ℝ} {R : ℕ}
    (hδ0 : 0 < δ) (hR1 : 1 ≤ R)
    (hR_ge : (Real.exp 1 / 2) * |τ| + Real.log (2 * simConst / δ) ≤ (R : ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ)) -
      ((((jacobiAngerEven R τ).eval x : ℝ) : ℂ) -
        Complex.I * (((jacobiAngerOdd R τ).eval x : ℝ) : ℂ))‖ ≤
      δ / (4 * (Real.exp 1 - 1)) := by
  let θ : ℝ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  rw [← hcos, jacobiAnger_expansion τ θ, jacobiAnger_partial_sum R τ (Real.cos θ)]
  let f : ℕ → ℂ := fun k =>
    (-Complex.I) ^ (k + 1) * (besselJ (k + 1) τ : ℂ) *
      (((Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (Real.cos θ) : ℝ) : ℂ)
  have hf_norm : ∀ k : ℕ, ‖f k‖ ≤ |besselJ (k + 1) τ| := fun k => by
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Polynomial.Chebyshev.T_real_cos]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hf_sum : Summable f := Summable.of_norm_bounded (summable_besselJ_norm τ) hf_norm
  have hdiff : ((besselJ 0 τ : ℂ) + 2 * ∑' k : ℕ, f k) -
      ((besselJ 0 τ : ℂ) + 2 * ∑ k ∈ Finset.range R, f k) =
      2 * ∑' j : ℕ, f (j + R) := by
    have hsplit := hf_sum.sum_add_tsum_nat_add R
    linear_combination 2 * hsplit.symm
  rw [hdiff, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
  -- Bound each tail term `2 * ‖f (j + R)‖ ≤ (δ / 4) * e^{-1} * (e^{-1})^j`
  have hterm_le : ∀ j : ℕ,
      2 * ‖f (j + R)‖ ≤ (δ / 4) * Real.exp (-1) * (Real.exp (-1)) ^ j := fun j => by
    let k : ℕ := j + R + 1
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hJ := abs_besselJ_le k τ
    have hst := stirling_factorial_bound hk1
    have hst_pos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (1 / 13) *
        ((k : ℝ) / Real.exp 1) ^ k := by positivity
    have hJ_st : |besselJ k τ| ≤
        (simConst / 4) * ((Real.exp 1 / 2) * |τ| / (k : ℝ)) ^ k := by
      have hdiv : (|τ| / 2) ^ k / (k.factorial : ℝ) ≤
          (|τ| / 2) ^ k / (Real.sqrt (2 * Real.pi) * Real.exp (1 / 13) *
            ((k : ℝ) / Real.exp 1) ^ k) :=
        div_le_div_of_nonneg_left (by positivity) hst_pos hst
      refine hJ.trans (hdiv.trans_eq ?_)
      unfold simConst
      rw [div_pow, div_pow, div_pow, mul_pow, div_pow]
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hsp_ne : Real.sqrt (2 * Real.pi) * Real.exp (1 / 13) ≠ 0 := by positivity
      field_simp [he_ne, hk_ne, hsp_ne]
    -- `(x / k)^k ≤ exp(-(k - x))` for `x = (e / 2) * |τ| ≤ k`
    set y : ℝ := (Real.exp 1 / 2) * |τ|
    have hy_nn : 0 ≤ y := by positivity
    have hratio_le : y / (k : ℝ) ≤ Real.exp (-(((k : ℝ) - y) / (k : ℝ))) := by
      have h1 := Real.add_one_le_exp (-(((k : ℝ) - y) / (k : ℝ)))
      have h2 : -(((k : ℝ) - y) / (k : ℝ)) + 1 = y / (k : ℝ) := by
        field_simp [hk_pos.ne']; ring
      linarith
    have hpow_le : (y / (k : ℝ)) ^ k ≤ Real.exp (-((k : ℝ) - y)) := by
      calc
        (y / (k : ℝ)) ^ k ≤ (Real.exp (-(((k : ℝ) - y) / (k : ℝ)))) ^ k :=
          pow_le_pow_left₀ (by positivity) hratio_le k
        _ = Real.exp ((k : ℝ) * (-(((k : ℝ) - y) / (k : ℝ)))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (-((k : ℝ) - y)) := by congr 1; field_simp [hk_pos.ne']
    have hky : Real.log (2 * simConst / δ) + (j : ℝ) + 1 ≤ (k : ℝ) - y := by
      have hk_cast : (k : ℝ) = (j : ℝ) + (R : ℝ) + 1 := by dsimp only [k]; push_cast; ring
      linarith
    have hexp_le : Real.exp (-((k : ℝ) - y)) ≤
        (δ / (2 * simConst)) * Real.exp (-1) * (Real.exp (-1)) ^ j := by
      have hc_pos : 0 < simConst := lt_trans zero_lt_one simConst_gt_one
      calc
        Real.exp (-((k : ℝ) - y))
            ≤ Real.exp (-(Real.log (2 * simConst / δ) + (j : ℝ) + 1)) :=
              Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-Real.log (2 * simConst / δ)) * Real.exp (-1) *
              Real.exp ((j : ℝ) * (-1)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ = (δ / (2 * simConst)) * Real.exp (-1) * (Real.exp (-1)) ^ j := by
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, Real.exp_nat_mul]
    have hc_pos : 0 < simConst := lt_trans zero_lt_one simConst_gt_one
    calc
      2 * ‖f (j + R)‖ ≤ 2 * |besselJ k τ| :=
        mul_le_mul_of_nonneg_left (hf_norm (j + R)) zero_le_two
      _ ≤ 2 * ((simConst / 4) * (y / (k : ℝ)) ^ k) :=
        mul_le_mul_of_nonneg_left hJ_st zero_le_two
      _ ≤ 2 * ((simConst / 4) * Real.exp (-((k : ℝ) - y))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow_le (by positivity)) zero_le_two
      _ ≤ 2 * ((simConst / 4) * ((δ / (2 * simConst)) * Real.exp (-1) * (Real.exp (-1)) ^ j)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_le (by positivity)) zero_le_two
      _ = (δ / 4) * Real.exp (-1) * (Real.exp (-1)) ^ j := by
        field_simp [hc_pos.ne']
  have hgeom_sum : Summable fun j : ℕ => (δ / 4) * Real.exp (-1) * (Real.exp (-1)) ^ j := by
    have hr : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left _
  have htail_norm_sum : Summable fun j : ℕ => ‖f (j + R)‖ :=
    (summable_nat_add_iff R).mpr hf_sum.norm
  calc
    2 * ‖∑' j : ℕ, f (j + R)‖
        ≤ 2 * ∑' j : ℕ, ‖f (j + R)‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm htail_norm_sum) zero_le_two
    _ = ∑' j : ℕ, 2 * ‖f (j + R)‖ := tsum_mul_left.symm
    _ ≤ ∑' j : ℕ, (δ / 4) * Real.exp (-1) * (Real.exp (-1)) ^ j :=
          Summable.tsum_le_tsum hterm_le (htail_norm_sum.mul_left 2) hgeom_sum
    _ = (δ / 4) * Real.exp (-1) * (1 - Real.exp (-1))⁻¹ := by
          rw [tsum_mul_left,
            tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))]
    _ = δ / (4 * (Real.exp 1 - 1)) := by
          have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
          have h1 : 1 - Real.exp (-1) ≠ 0 := by
            have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0); linarith
          rw [Real.exp_neg]
          field_simp [(Real.exp_pos 1).ne', sub_ne_zero.mpr he1.ne', h1]

end Truncation

end Papers.arxiv_2406_03972
