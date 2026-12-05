module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Irrationality of the
   Deformed Euler Numbers ${\rm e}_{s,t,u}$", arXiv:2406.15930,
   https://arxiv.org/abs/2406.15930. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2406_15930.DeformedExponential

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parabolic Deformed Exponentials and `(s, t)`-Derivatives

This module formalizes the parabolic specializations, Theorem 2, Definition 2
(`(s, t)`-derivative across both non-degenerate and parabolic regimes), Proposition 1
(`eqn_def_exp`), and the classical pantograph / `q → 1` exponential limits from Section 2.2 of
Ronald Orozco López, *Irrationality of the Deformed Euler Numbers $\mathrm{e}_{s,t,u}$*
(`arXiv:2406.15930`), under standard Lean axioms.

## Main declarations

* `deformedExp_parabolic_of_disc_eq_zero`, `deformedExp_parabolic_real`,
  `deformedExp_complex_parabolic`, `deformedExp_parabolic_eq_cexp`, `bigExpST_parabolic_real`,
  `deformedExp_complex_parabolic_eq_cexp`, `deformedExp_two_neg_one_specializations`: parabolic
  specializations (`t < 0`, complex `(±2iρ, ρ²)`, and `(±2, -1)`).
* `summable_norm_and_differentiable_deformedExp_parabolic`,
  `differentiable_deformedExp_parabolic_real`,
  `summable_deformedExpTerm_parabolic_iff_eq_zero_of_disc_eq_zero`,
  `summable_deformedExpTerm_parabolic_iff_eq_zero`: parabolic convergence dichotomy.
* `stDeriv`, `IsSTDifferentiableAt`, `stDeriv_pow`, `stDeriv_deformedExp_of_lt_max`,
  `stDeriv_deformedExp_of_eq_max`, `hasDerivAt_deformedExp_parabolic`,
  `stDeriv_deformedExp_parabolic`, `hasDerivAt_classicalDeformedExp`,
  `tendsto_classicalDeformedExp_nhds_one`: the `(s, t)`-derivative, its action on deformed
  exponentials (`D_{s,t} exp_{s,t}(x, u) = exp_{s,t}(u * x, u)`) in both hyperbolic and parabolic
  regimes, the classical pantograph equation, and the `q → 1` limit `Exp(x, q) → exp(x)`.

## Source correspondence

* Parabolic deformed exponentials and Theorem 2 (Section 2.2): `deformedExp_parabolic_real`,
  `deformedExp_complex_parabolic`, `bigExpST_parabolic_real`,
  `deformedExp_two_neg_one_specializations`, `differentiable_deformedExp_parabolic_real`,
  `summable_deformedExpTerm_parabolic_iff_eq_zero`.
* Definition 2 and Proposition 1 (`eqn_def_exp`, Section 2.2): `stDeriv`, `IsSTDifferentiableAt`,
  `stDeriv_pow`, `stDeriv_deformedExp_of_lt_max`, `stDeriv_deformedExp_of_eq_max`,
  `hasDerivAt_deformedExp_parabolic`, `stDeriv_deformedExp_parabolic`,
  `hasDerivAt_classicalDeformedExp`, `tendsto_classicalDeformedExp_nhds_one`.

## Formalization Notes

* None beyond the analytic domain specifications: when `‖u‖ = max |φ_{s,t}| |φ'_{s,t}|` on the
  boundary of `E_1`/`E_2`, `exp_{s,t}(·, u)` converges on the disk
  `‖z‖ < max |φ_{s,t}| |φ'_{s,t}| / √(s ^ 2 + 4 * t)`, so the `(s, t)`-derivative identity holds
  for `‖x‖ < 1 / √(s ^ 2 + 4 * t)` (`stDeriv_deformedExp_of_eq_max`), where `φ_{s,t} * x`,
  `φ'_{s,t} * x`, and `u * x` all lie inside the disk of convergence.
-/

@[expose] public section

namespace Papers.arxiv_2406_15930

open Filter Metric Set
open scoped Topology

/-! ### Parabolic specializations and convergence dichotomy -/

section ParabolicDeformedExponentials

/-- Real parabolic specialization (`s ^ 2 + 4 * t = 0`):
`exp_{s,t}(z, u) = ∑' n : ℕ, (u / (s / 2)) ^ C(n, 2) * (z ^ n / n!)` whenever `s ≠ 0`. -/
theorem deformedExp_parabolic_of_disc_eq_zero {s t : ℝ} (hs : s ≠ 0) (hΔ : s ^ 2 + 4 * t = 0)
    (z u : ℂ) :
    deformedExp (s : ℂ) (t : ℂ) z u =
      ∑' n : ℕ, (u / ((s / 2 : ℝ) : ℂ)) ^ (n.choose 2) * (z ^ n / (Nat.factorial n : ℂ)) := by
  have hs_ne : ((s / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hs two_ne_zero)
  refine tsum_congr fun n ↦ ?_
  have hcast : genFibFactorial (s : ℂ) (t : ℂ) n = ((genFibFactorial s t n : ℝ) : ℂ) := by
    simpa using (map_genFibFactorial Complex.ofRealHom s t n).symm
  rw [deformedExpTerm_def, hcast, genFibFactorial_parabolic hΔ n]
  push_cast
  rw [show (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) by push_cast; ring, div_pow]
  have hfn_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hs_ne, hfn_ne]

/-- Real parabolic specialization at `s = ±2 * √(-t)` (`t < 0`). -/
theorem deformedExp_parabolic_real {t : ℝ} (ht : t < 0) (z u : ℂ) :
    deformedExp ((2 * Real.sqrt (-t) : ℝ) : ℂ) (t : ℂ) z u =
        ∑' n : ℕ, (u / (Real.sqrt (-t) : ℂ)) ^ (n.choose 2) * (z ^ n / (Nat.factorial n : ℂ)) ∧
      deformedExp ((-2 * Real.sqrt (-t) : ℝ) : ℂ) (t : ℂ) z u =
        ∑' n : ℕ,
          (u / (-(Real.sqrt (-t) : ℂ))) ^ (n.choose 2) * (z ^ n / (Nat.factorial n : ℂ)) := by
  have hr : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hsq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht.le)
  have h1 := deformedExp_parabolic_of_disc_eq_zero (s := 2 * Real.sqrt (-t)) (t := t)
    (by positivity) (by nlinarith) z u
  have h2 := deformedExp_parabolic_of_disc_eq_zero (s := -2 * Real.sqrt (-t)) (t := t)
    (by linarith) (by nlinarith) z u
  rw [show (2 * Real.sqrt (-t)) / 2 = Real.sqrt (-t) by ring] at h1
  rw [show (-2 * Real.sqrt (-t)) / 2 = -Real.sqrt (-t) by ring, Complex.ofReal_neg] at h2
  exact ⟨h1, h2⟩

/-- Complex parabolic specialization at `(±2 * I * ρ, ρ ^ 2)` for `ρ ≠ 0` in `ℂ`. -/
theorem deformedExp_complex_parabolic {ρ : ℂ} (hρ : ρ ≠ 0) (z u : ℂ) :
    deformedExp (2 * Complex.I * ρ) (ρ ^ 2) z u =
        ∑' n : ℕ, (u / (Complex.I * ρ)) ^ (n.choose 2) * (z ^ n / (Nat.factorial n : ℂ)) ∧
      deformedExp (-2 * Complex.I * ρ) (ρ ^ 2) z u =
        ∑' n : ℕ, (u / (-Complex.I * ρ)) ^ (n.choose 2) * (z ^ n / (Nat.factorial n : ℂ)) := by
  have hIρ1 : Complex.I * ρ ≠ 0 := mul_ne_zero Complex.I_ne_zero hρ
  have hIρ2 : -Complex.I * ρ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hρ
  constructor <;> refine tsum_congr fun n ↦ ?_
  · have hf := (genFibFactorial_complex_parabolic ρ n).1
    rw [deformedExpTerm_def, hf, div_pow]
    field_simp [hIρ1, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (Nat.factorial n : ℂ) ≠ 0)]
  · have hf := (genFibFactorial_complex_parabolic ρ n).2
    rw [deformedExpTerm_def, hf, div_pow]
    field_simp [hIρ2, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (Nat.factorial n : ℂ) ≠ 0)]

/-- Classical exponential identity `exp_{s,t}(z, s / 2) = Complex.exp z` when `s ≠ 0` and
`s ^ 2 + 4 * t = 0`. -/
theorem deformedExp_parabolic_eq_cexp {s t : ℝ} (hs : s ≠ 0) (hΔ : s ^ 2 + 4 * t = 0) (z : ℂ) :
    deformedExp (s : ℂ) (t : ℂ) z ((s / 2 : ℝ) : ℂ) = Complex.exp z := by
  have hs_ne : ((s / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hs two_ne_zero)
  rw [deformedExp_parabolic_of_disc_eq_zero hs hΔ z ((s / 2 : ℝ) : ℂ), Complex.exp_eq_exp_ℂ,
    NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun n ↦ ?_
  rw [div_self hs_ne, one_pow, one_mul]

/-- Parabolic identity `Exp_{±2 * √(-t), t}(z) = Exp'_{±2 * √(-t), t}(z) = Complex.exp z` for
`t < 0`. -/
theorem bigExpST_parabolic_real {t : ℝ} (ht : t < 0) (z : ℂ) :
    bigExpST (2 * Real.sqrt (-t)) t z = Complex.exp z ∧
      bigExpPrimeST (2 * Real.sqrt (-t)) t z = Complex.exp z ∧
      bigExpST (-2 * Real.sqrt (-t)) t z = Complex.exp z ∧
      bigExpPrimeST (-2 * Real.sqrt (-t)) t z = Complex.exp z := by
  have hsq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht.le)
  have hΔ1 : (2 * Real.sqrt (-t)) ^ 2 + 4 * t = 0 := by nlinarith
  have hΔ2 : (-2 * Real.sqrt (-t)) ^ 2 + 4 * t = 0 := by nlinarith
  have hsqrt1 : Real.sqrt ((2 * Real.sqrt (-t)) ^ 2 + 4 * t) = 0 := by rw [hΔ1, Real.sqrt_zero]
  have hsqrt2 : Real.sqrt ((-2 * Real.sqrt (-t)) ^ 2 + 4 * t) = 0 := by rw [hΔ2, Real.sqrt_zero]
  have hr_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hp1 : phiST (2 * Real.sqrt (-t)) t = (2 * Real.sqrt (-t)) / 2 := by
    rw [phiST_def, hsqrt1, add_zero]
  have hpp1 : phiPrimeST (2 * Real.sqrt (-t)) t = (2 * Real.sqrt (-t)) / 2 := by
    rw [phiPrimeST_def, hsqrt1, sub_zero]
  have hp2 : phiST (-2 * Real.sqrt (-t)) t = (-2 * Real.sqrt (-t)) / 2 := by
    rw [phiST_def, hsqrt2, add_zero]
  have hpp2 : phiPrimeST (-2 * Real.sqrt (-t)) t = (-2 * Real.sqrt (-t)) / 2 := by
    rw [phiPrimeST_def, hsqrt2, sub_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bigExpST_def, hp1]; exact deformedExp_parabolic_eq_cexp (by positivity) hΔ1 z
  · rw [bigExpPrimeST_def, hpp1]; exact deformedExp_parabolic_eq_cexp (by positivity) hΔ1 z
  · rw [bigExpST_def, hp2]; exact deformedExp_parabolic_eq_cexp (by linarith) hΔ2 z
  · rw [bigExpPrimeST_def, hpp2]; exact deformedExp_parabolic_eq_cexp (by linarith) hΔ2 z

/-- Complex parabolic identity `exp_{±2 * I * ρ, ρ ^ 2}(z, ±I * ρ) = Complex.exp z` for
`ρ ≠ 0`. -/
theorem deformedExp_complex_parabolic_eq_cexp {ρ : ℂ} (hρ : ρ ≠ 0) (z : ℂ) :
    deformedExp (2 * Complex.I * ρ) (ρ ^ 2) z (Complex.I * ρ) = Complex.exp z ∧
      deformedExp (-2 * Complex.I * ρ) (ρ ^ 2) z (-Complex.I * ρ) = Complex.exp z := by
  have h1 : Complex.I * ρ ≠ 0 := mul_ne_zero Complex.I_ne_zero hρ
  have h2 : -Complex.I * ρ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hρ
  rcases deformedExp_complex_parabolic hρ z (Complex.I * ρ) with ⟨hc1, _⟩
  rcases deformedExp_complex_parabolic hρ z (-Complex.I * ρ) with ⟨_, hc2⟩
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  refine ⟨?_, ?_⟩
  · rw [hc1]; refine tsum_congr fun n ↦ ?_; rw [div_self h1, one_pow, one_mul]
  · rw [hc2]; refine tsum_congr fun n ↦ ?_; rw [div_self h2, one_pow, one_mul]

/-- Specializations of deformed exponentials at `(s, t) = (2, -1)` and `(-2, -1)`. -/
theorem deformedExp_two_neg_one_specializations (z u : ℂ) :
    deformedExp (-2) (-1) z u =
        ∑' n : ℕ, (-u) ^ (n.choose 2) * (z ^ n / (Nat.factorial n : ℂ)) ∧
      expST 2 (-1) z = Complex.exp z ∧
      expPrimeST 2 (-1) z = Complex.exp z ∧
      bigExpST 2 (-1) z = Complex.exp z ∧
      bigExpPrimeST 2 (-1) z = Complex.exp z ∧
      expST (-2) (-1) z = expPrimeST (-2) (-1) z := by
  have hpar := bigExpST_parabolic_real (t := -1) (by norm_num) z
  have hsqrt1 : Real.sqrt (-(-1 : ℝ)) = 1 := by simp
  rw [hsqrt1, mul_one, show (-2 : ℝ) * 1 = -2 by ring] at hpar
  have hneg2 : deformedExp (-2 : ℂ) (-1 : ℂ) z u =
      ∑' n : ℕ, (-u) ^ (n.choose 2) * (z ^ n / (Nat.factorial n : ℂ)) := by
    have h := (deformedExp_parabolic_real (t := -1) (by norm_num) z u).2
    rw [hsqrt1] at h
    simpa [div_neg, div_one] using h
  refine ⟨hneg2, ?_, ?_, hpar.1, hpar.2.1, ?_⟩
  · have h := deformedExp_parabolic_eq_cexp (s := 2) (t := -1) (by norm_num) (by norm_num) z
    simpa [expST_def] using h
  · have h := deformedExp_parabolic_eq_cexp (s := 2) (t := -1) (by norm_num) (by norm_num) z
    simpa [expPrimeST_def] using h
  · rw [expST_def, expPrimeST_def]; norm_num

/-- **Parabolic entire-analyticity criterion (general real parameters):** whenever `s ≠ 0`,
`s ^ 2 + 4 * t = 0`, and `‖u‖ ≤ |s / 2|`, `z ↦ exp_{s,t}(z, u)` is entire and its defining series
converges absolutely everywhere. -/
theorem summable_norm_and_differentiable_deformedExp_parabolic {s t : ℝ} (hs : s ≠ 0)
    (hΔ : s ^ 2 + 4 * t = 0) {u : ℂ} (hu : ‖u‖ ≤ |s / 2|) :
    (∀ z : ℂ, Summable (fun n : ℕ ↦ ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖)) ∧
      Differentiable ℂ (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z u) := by
  have hs2_pos : 0 < |s / 2| := abs_pos.mpr (div_ne_zero hs two_ne_zero)
  have hbound : ∀ (r : ℝ) (z : ℂ), ‖z‖ ≤ r → ∀ n : ℕ,
      ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖ ≤ r ^ n / (Nat.factorial n : ℝ) := by
    intro r z hz n
    rw [norm_deformedExpTerm_of_disc_nonneg hΔ.ge,
      show |s| = 2 * |s / 2| by rw [← abs_two, ← abs_mul]; ring_nf,
      show t = -(|s / 2| ^ 2) by rw [sq_abs]; linarith]
    have hΔabs : (2 * |s / 2|) ^ 2 + 4 * (-(|s / 2| ^ 2)) = 0 := by ring
    rw [genFibFactorial_parabolic hΔabs n,
      show 2 * |s / 2| / 2 = |s / 2| by ring]
    have hdiv : ‖u‖ ^ (n.choose 2) / |s / 2| ^ (n.choose 2) ≤ 1 := by
      rw [div_le_one (pow_pos hs2_pos _)]
      exact pow_le_pow_left₀ (norm_nonneg u) hu _
    have hpow : ‖z‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg z) hz n
    have hfn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc ‖u‖ ^ (n.choose 2) * (‖z‖ ^ n / (|s / 2| ^ (n.choose 2) * (Nat.factorial n : ℝ)))
        = (‖u‖ ^ (n.choose 2) / |s / 2| ^ (n.choose 2)) * (‖z‖ ^ n / (Nat.factorial n : ℝ)) := by
            ring
      _ ≤ 1 * (r ^ n / (Nat.factorial n : ℝ)) :=
          mul_le_mul hdiv (div_le_div_of_nonneg_right hpow hfn_pos.le) (by positivity) zero_le_one
      _ = r ^ n / (Nat.factorial n : ℝ) := one_mul _
  refine ⟨fun z ↦ .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ hbound ‖z‖ z le_rfl n) (Real.summable_pow_div_factorial ‖z‖), fun z₀ ↦ ?_⟩
  have hsum : Summable (fun n : ℕ ↦ (‖z₀‖ + 1) ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial (‖z₀‖ + 1)
  have hdiffOn : DifferentiableOn ℂ (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z u)
      (Metric.ball 0 (‖z₀‖ + 1)) :=
    Complex.differentiableOn_tsum_of_summable_norm hsum (fun n ↦
      ((differentiable_pow n).div_const _).const_mul _ |>.differentiableOn)
      Metric.isOpen_ball fun n w hw ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hw
        exact hbound (‖z₀‖ + 1) w hw.le n
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds (by
    rw [Metric.mem_ball, dist_zero_right]; linarith))

/-- **Parabolic entire analyticity at `(±2 * √(-t), t)` (`t < 0`):** when `‖u‖ ≤ √(-t)`, both
`z ↦ exp_{2√(-t), t}(z, u)` and `z ↦ exp_{-2√(-t), t}(z, u)` are entire and analytic on `ℂ`. -/
theorem differentiable_deformedExp_parabolic_real {t : ℝ} (ht : t < 0) {u : ℂ}
    (hu : ‖u‖ ≤ Real.sqrt (-t)) :
    Differentiable ℂ (fun z : ℂ ↦ deformedExp ((2 * Real.sqrt (-t) : ℝ) : ℂ) (t : ℂ) z u) ∧
      Differentiable ℂ (fun z : ℂ ↦ deformedExp ((-2 * Real.sqrt (-t) : ℝ) : ℂ) (t : ℂ) z u) ∧
      AnalyticOnNhd ℂ (fun z : ℂ ↦ deformedExp ((2 * Real.sqrt (-t) : ℝ) : ℂ) (t : ℂ) z u)
        Set.univ ∧
      AnalyticOnNhd ℂ (fun z : ℂ ↦ deformedExp ((-2 * Real.sqrt (-t) : ℝ) : ℂ) (t : ℂ) z u)
        Set.univ := by
  have hr : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hsq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht.le)
  have h1 := (summable_norm_and_differentiable_deformedExp_parabolic
    (s := 2 * Real.sqrt (-t)) (t := t) (by positivity) (by nlinarith)
    (by rwa [show |(2 * Real.sqrt (-t)) / 2| = Real.sqrt (-t) by
      rw [show (2 * Real.sqrt (-t)) / 2 = Real.sqrt (-t) by ring, abs_of_pos hr]])).2
  have h2 := (summable_norm_and_differentiable_deformedExp_parabolic
    (s := -2 * Real.sqrt (-t)) (t := t) (by linarith) (by nlinarith)
    (by rwa [show |(-2 * Real.sqrt (-t)) / 2| = Real.sqrt (-t) by
      rw [show (-2 * Real.sqrt (-t)) / 2 = -Real.sqrt (-t) by ring, abs_neg, abs_of_pos hr]])).2
  exact ⟨h1, h2, Complex.analyticOnNhd_univ_iff_differentiable.mpr h1,
    Complex.analyticOnNhd_univ_iff_differentiable.mpr h2⟩

/-- **Parabolic radius-zero criterion (general real parameters):** whenever `s ≠ 0`,
`s ^ 2 + 4 * t = 0`, and `|s / 2| < ‖u‖`, the series converges if and only if `z = 0`. -/
theorem summable_deformedExpTerm_parabolic_iff_eq_zero_of_disc_eq_zero {s t : ℝ} (hs : s ≠ 0)
    (hΔ : s ^ 2 + 4 * t = 0) {u z : ℂ} (hu : |s / 2| < ‖u‖) :
    Summable (deformedExpTerm (s : ℂ) (t : ℂ) z u) ↔ z = 0 := by
  constructor
  · intro hsum
    by_contra! hz0
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hs2_pos : 0 < |s / 2| := abs_pos.mpr (div_ne_zero hs two_ne_zero)
    have hq_gt : 1 < ‖u‖ / |s / 2| := (one_lt_div hs2_pos).mpr hu
    have hr_norm : ∀ n : ℕ, ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖ =
        (‖u‖ / |s / 2|) ^ (n.choose 2) * (‖z‖ ^ n / (Nat.factorial n : ℝ)) := by
      intro n
      rw [norm_deformedExpTerm_of_disc_nonneg hΔ.ge,
        show |s| = 2 * |s / 2| by rw [← abs_two, ← abs_mul]; ring_nf,
        show t = -(|s / 2| ^ 2) by rw [sq_abs]; linarith]
      have hΔabs : (2 * |s / 2|) ^ 2 + 4 * (-(|s / 2| ^ 2)) = 0 := by ring
      rw [genFibFactorial_parabolic hΔabs n, show 2 * |s / 2| / 2 = |s / 2| by ring, div_pow]
      ring
    have hterm_ne : ∀ n : ℕ, ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖ ≠ 0 := fun n ↦ by
      rw [hr_norm]
      have hu_pos : 0 < ‖u‖ / |s / 2| := div_pos (lt_trans hs2_pos hu) hs2_pos
      have hfn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      exact (mul_pos (pow_pos hu_pos _) (div_pos (pow_pos hz_pos _) hfn_pos)).ne'
    have hratio_eq : ∀ n : ℕ,
        ‖deformedExpTerm (s : ℂ) (t : ℂ) z u (n + 1)‖ /
          ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖ =
        ‖z‖ / (((n + 1 : ℕ) : ℝ) / (‖u‖ / |s / 2|) ^ n) := by
      intro n
      rw [hr_norm (n + 1), hr_norm n,
        show (n + 1).choose 2 = n.choose 2 + n by
          rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm],
        pow_add, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hu_ne : ‖u‖ / |s / 2| ≠ 0 := (div_pos (lt_trans hs2_pos hu) hs2_pos).ne'
      have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hfn_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hu_ne, hz_pos.ne', hn1_ne, hfn_ne]
    have hpow_lim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (‖u‖ / |s / 2|) ^ n) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (‖u‖ / |s / 2|) ^ n) atTop (𝓝 0) := by
        simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hq_gt
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (‖u‖ / |s / 2|) ^ n) atTop (𝓝 0) := by
        simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 hq_gt
      have hsum_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / (‖u‖ / |s / 2|) ^ n +
          (1 : ℝ) / (‖u‖ / |s / 2|) ^ n) atTop (𝓝 0) := by
        simpa using h0.add h1
      refine hsum_lim.congr fun n ↦ ?_
      push_cast; ring
    have hev_small : ∀ᶠ n in atTop,
        ((n + 1 : ℕ) : ℝ) / (‖u‖ / |s / 2|) ^ n ≤ ‖z‖ / 2 :=
      hpow_lim.eventually (Iic_mem_nhds (half_pos hz_pos))
    have hev : ∀ᶠ n in atTop,
        2 * ‖deformedExpTerm (s : ℂ) (t : ℂ) z u n‖ ≤
          ‖deformedExpTerm (s : ℂ) (t : ℂ) z u (n + 1)‖ := by
      filter_upwards [hev_small] with n hn
      rw [← le_div_iff₀ (lt_of_le_of_ne (norm_nonneg _) (hterm_ne n).symm), hratio_eq]
      have hden_pos : 0 < ((n + 1 : ℕ) : ℝ) / (‖u‖ / |s / 2|) ^ n := by positivity
      exact (le_div_iff₀ hden_pos).mpr (by linarith)
    exact not_summable_of_ratio_norm_eventually_ge (r := 2) (by norm_num)
      (Frequently.of_forall hterm_ne) hev hsum
  · rintro rfl; exact summable_deformedExpTerm_zero (s : ℂ) (t : ℂ) u

/-- **Parabolic radius-zero criterion at `(±2 * √(-t), t)` (`t < 0`):** when `√(-t) < ‖u‖`, the
defining series converges if and only if `z = 0`. -/
theorem summable_deformedExpTerm_parabolic_iff_eq_zero {t : ℝ} (ht : t < 0) {u z : ℂ}
    (hu : Real.sqrt (-t) < ‖u‖) :
    (Summable (deformedExpTerm ((2 * Real.sqrt (-t) : ℝ) : ℂ) (t : ℂ) z u) ↔ z = 0) ∧
      (Summable (deformedExpTerm ((-2 * Real.sqrt (-t) : ℝ) : ℂ) (t : ℂ) z u) ↔ z = 0) := by
  have hr : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hsq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht.le)
  exact ⟨summable_deformedExpTerm_parabolic_iff_eq_zero_of_disc_eq_zero
      (s := 2 * Real.sqrt (-t)) (t := t) (by positivity) (by nlinarith)
      (by rwa [show |(2 * Real.sqrt (-t)) / 2| = Real.sqrt (-t) by
        rw [show (2 * Real.sqrt (-t)) / 2 = Real.sqrt (-t) by ring, abs_of_pos hr]]),
    summable_deformedExpTerm_parabolic_iff_eq_zero_of_disc_eq_zero
      (s := -2 * Real.sqrt (-t)) (t := t) (by linarith) (by nlinarith)
      (by rwa [show |(-2 * Real.sqrt (-t)) / 2| = Real.sqrt (-t) by
        rw [show (-2 * Real.sqrt (-t)) / 2 = -Real.sqrt (-t) by ring, abs_neg, abs_of_pos hr]])⟩

end ParabolicDeformedExponentials

/-! ### The `(s, t)`-derivative and functional differential equation -/

section STDerivative

/-- **The `(s, t)`-derivative `D_{s,t} f(x)`.** When `s ^ 2 + 4 * t = 0` (the parabolic case,
where `φ_{s,t} = φ'_{s,t} = s / 2`), defined as `deriv f ((s / 2) * x)`. When `s ^ 2 + 4 * t ≠ 0`,
defined as `(f(φ_{s,t} * x) - f(φ'_{s,t} * x)) / ((φ_{s,t} - φ'_{s,t}) * x)` for `x ≠ 0` and
`deriv f 0` at `x = 0`. -/
noncomputable def stDeriv (s t : ℝ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  if s ^ 2 + 4 * t = 0 then deriv f (((s / 2 : ℝ) : ℂ) * x)
  else if x = 0 then deriv f 0
  else (f ((phiST s t : ℂ) * x) - f ((phiPrimeST s t : ℂ) * x)) /
    (((phiST s t : ℂ) - (phiPrimeST s t : ℂ)) * x)

/-- Evaluation of `stDeriv` at `x = 0`: `stDeriv s t f 0 = deriv f 0` unconditionally. -/
@[simp, grind =]
theorem stDeriv_zero (s t : ℝ) (f : ℂ → ℂ) : stDeriv s t f 0 = deriv f 0 := by
  by_cases hΔ : s ^ 2 + 4 * t = 0 <;> simp [stDeriv, hΔ]

/-- Evaluation of `stDeriv` in the parabolic case `s ^ 2 + 4 * t = 0`:
`stDeriv s t f x = deriv f ((s / 2) * x)`. -/
theorem stDeriv_of_disc_eq_zero {s t : ℝ} (hΔ : s ^ 2 + 4 * t = 0) (f : ℂ → ℂ) (x : ℂ) :
    stDeriv s t f x = deriv f (((s / 2 : ℝ) : ℂ) * x) := by
  simp [stDeriv, hΔ]

/-- Evaluation of `stDeriv` when `s ^ 2 + 4 * t ≠ 0` and `x ≠ 0`. -/
theorem stDeriv_of_ne_zero {s t : ℝ} (hΔ : s ^ 2 + 4 * t ≠ 0) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t f x = (f ((phiST s t : ℂ) * x) - f ((phiPrimeST s t : ℂ) * x)) /
      (((phiST s t : ℂ) - (phiPrimeST s t : ℂ)) * x) := by
  simp [stDeriv, hΔ, hx]

/-- Predicate expressing `(s, t)`-differentiability of `f` at `x`: in the parabolic regime
`s ^ 2 + 4 * t = 0`, complex differentiability at `(s / 2) * x`; in the hyperbolic regime
`0 < s ^ 2 + 4 * t`, complex differentiability at `0` when `x = 0` and unconditional existence of
the difference quotient when `x ≠ 0`. -/
def IsSTDifferentiableAt (s t : ℝ) (f : ℂ → ℂ) (x : ℂ) : Prop :=
  if s ^ 2 + 4 * t = 0 then DifferentiableAt ℂ f (((s / 2 : ℝ) : ℂ) * x)
  else if x = 0 then DifferentiableAt ℂ f 0
  else 0 < s ^ 2 + 4 * t

/-- Unfolding lemma for `IsSTDifferentiableAt`. -/
theorem isSTDifferentiableAt_iff (s t : ℝ) (f : ℂ → ℂ) (x : ℂ) :
    IsSTDifferentiableAt s t f x ↔
      if s ^ 2 + 4 * t = 0 then DifferentiableAt ℂ f (((s / 2 : ℝ) : ℂ) * x)
      else if x = 0 then DifferentiableAt ℂ f 0
      else 0 < s ^ 2 + 4 * t := Iff.rfl

/-- Power rule `D_{s,t}(z ↦ z ^ n)(x) = {n}_{s,t} * x ^ (n - 1)` for all `0 ≤ s ^ 2 + 4 * t`
(both hyperbolic and parabolic regimes) and all `n : ℕ`. -/
theorem stDeriv_pow {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) (n : ℕ) (x : ℂ) :
    stDeriv s t (fun z : ℂ ↦ z ^ n) x = ((genFib s t n : ℝ) : ℂ) * x ^ (n - 1) := by
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
  · rw [stDeriv_of_disc_eq_zero hΔ0.symm, (hasDerivAt_pow n _).deriv]
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, genFib_parabolic_succ hΔ0.symm m, mul_pow]
      push_cast; ring
  · have hdiff : ((phiST s t : ℂ) - (phiPrimeST s t : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sub, phiST_sub_phiPrimeST s t, Complex.ofReal_ne_zero]
      exact (Real.sqrt_pos.mpr hΔpos).ne'
    by_cases hx : x = 0
    · subst hx
      rw [stDeriv_zero]
      cases n with
      | zero => simp
      | succ m =>
        rw [(hasDerivAt_pow (m + 1) (0 : ℂ)).deriv]
        cases m with
        | zero => simp
        | succ k => simp
    · rw [stDeriv_of_ne_zero hΔpos.ne' _ hx]
      have hbin : ((genFib s t n : ℝ) : ℂ) =
          ((phiST s t : ℂ) ^ n - (phiPrimeST s t : ℂ) ^ n) /
            ((phiST s t : ℂ) - (phiPrimeST s t : ℂ)) := by
        have hreal := genFib_eq_binet hΔpos n
        calc ((genFib s t n : ℝ) : ℂ)
            = (((phiST s t ^ n - phiPrimeST s t ^ n) / (phiST s t - phiPrimeST s t) : ℝ) : ℂ) := by
                rw [hreal]
          _ = ((phiST s t : ℂ) ^ n - (phiPrimeST s t : ℂ) ^ n) /
                ((phiST s t : ℂ) - (phiPrimeST s t : ℂ)) := by push_cast; rfl
      rw [hbin]
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, mul_pow, mul_pow, pow_succ _ m, ← sub_mul]
        field_simp [hdiff, hx]
        ring

/-- Termwise difference-quotient identity for `deformedExpTerm` (`x ≠ 0`). -/
private lemma stDeriv_deformedExpTerm_succ {s t : ℝ} (hs : s ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) (u x : ℂ) (hx : x ≠ 0) (n : ℕ) :
    (deformedExpTerm (s : ℂ) (t : ℂ) ((phiST s t : ℂ) * x) u (n + 1) -
        deformedExpTerm (s : ℂ) (t : ℂ) ((phiPrimeST s t : ℂ) * x) u (n + 1)) /
      (((phiST s t : ℂ) - (phiPrimeST s t : ℂ)) * x) =
      deformedExpTerm (s : ℂ) (t : ℂ) (u * x) u n := by
  have hΔ' : 0 ≤ |s| ^ 2 + 4 * t := by rw [sq_abs]; exact hΔ.le
  have hcast_f : genFibFactorial (s : ℂ) (t : ℂ) n = ((genFibFactorial s t n : ℝ) : ℂ) := by
    simpa using (map_genFibFactorial Complex.ofRealHom s t n).symm
  have hcast_g : genFib (s : ℂ) (t : ℂ) (n + 1) = ((genFib s t (n + 1) : ℝ) : ℂ) := by
    simpa using (map_genFib Complex.ofRealHom s t (n + 1)).symm
  have hfn_ne : genFibFactorial (s : ℂ) (t : ℂ) n ≠ 0 := by
    rw [hcast_f, Complex.ofReal_ne_zero, ← abs_ne_zero, abs_genFibFactorial_eq hΔ.le n]
    exact (genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' n).ne'
  have hdiff : ((phiST s t : ℂ) - (phiPrimeST s t : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sub, phiST_sub_phiPrimeST s t, Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr hΔ).ne'
  have hbin : genFib (s : ℂ) (t : ℂ) (n + 1) =
      ((phiST s t : ℂ) ^ (n + 1) - (phiPrimeST s t : ℂ) ^ (n + 1)) /
        ((phiST s t : ℂ) - (phiPrimeST s t : ℂ)) := by
    rw [hcast_g, genFib_eq_binet hΔ (n + 1)]
    push_cast; rfl
  have hch : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
  rw [deformedExpTerm_def, deformedExpTerm_def, deformedExpTerm_def, hch, pow_add,
    genFibFactorial_succ, hbin, mul_pow, mul_pow, mul_pow]
  have hdiff_pow : ((phiST s t : ℂ) ^ (n + 1) - (phiPrimeST s t : ℂ) ^ (n + 1)) ≠ 0 := by
    intro h0
    have hgn : genFib (s : ℂ) (t : ℂ) (n + 1) = 0 := by rw [hbin, h0, zero_div]
    rw [hcast_g, Complex.ofReal_eq_zero, ← abs_eq_zero, abs_genFib_eq hΔ.le (n + 1)] at hgn
    exact (genFib_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' (Nat.succ_pos n)).ne' hgn
  field_simp [hx, hdiff, hfn_ne, hdiff_pow]
  ring

private lemma deriv_deformedExp_zero_of_ball_bound {s t : ℝ} (hs : s ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {u : ℂ} {r : ℝ} (hr : 0 < r)
    (hsum0 : Summable (deformedExpTerm (s : ℂ) (t : ℂ) 0 u))
    (hsum_d : Summable (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) * r ^ n * ‖u‖ ^ ((n + 1).choose 2) / genFibFactorial |s| t (n + 1)))) :
    deriv (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z u) 0 = 1 := by
  have hΔ' : 0 ≤ |s| ^ 2 + 4 * t := by rw [sq_abs]; exact hΔ.le
  set g : ℕ → ℂ → ℂ := fun n z ↦ deformedExpTerm (s : ℂ) (t : ℂ) z u n
  set g' : ℕ → ℂ → ℂ := fun n z ↦
    u ^ (n.choose 2) * (((n : ℂ) * z ^ (n - 1)) / genFibFactorial (s : ℂ) (t : ℂ) n)
  set bound : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0
    | k + 1 => ((k + 1 : ℕ) : ℝ) * r ^ k * ‖u‖ ^ ((k + 1).choose 2) / genFibFactorial |s| t (k + 1)
  have hsum_bound : Summable bound := (summable_nat_add_iff 1).mp (by simpa [bound] using hsum_d)
  have hg : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    exact (((hasDerivAt_pow n y).div_const _).const_mul _).congr_deriv (by
      simp only [g', mul_div_assoc])
  have hg' : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r → ‖g' n y‖ ≤ bound n := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    cases n with
    | zero => simp [g', bound]
    | succ k =>
      have hcast : genFibFactorial (s : ℂ) (t : ℂ) (k + 1) =
          ((genFibFactorial s t (k + 1) : ℝ) : ℂ) := by
        simpa using (map_genFibFactorial Complex.ofRealHom s t (k + 1)).symm
      rw [show g' (k + 1) y =
          u ^ ((k + 1).choose 2) * ((((k + 1 : ℕ) : ℂ) * y ^ k) /
            ((genFibFactorial s t (k + 1) : ℝ) : ℂ)) by simp [g', hcast]]
      rw [norm_mul, norm_pow, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_genFibFactorial_eq hΔ.le (k + 1)]
      have hden_pos : 0 < genFibFactorial |s| t (k + 1) :=
        genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' (k + 1)
      have hpow : ‖y‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg y) hy.le k
      calc ‖u‖ ^ ((k + 1).choose 2) * (((k + 1 : ℕ) : ℝ) * ‖y‖ ^ k / genFibFactorial |s| t (k + 1))
          ≤ ‖u‖ ^ ((k + 1).choose 2) *
              (((k + 1 : ℕ) : ℝ) * r ^ k / genFibFactorial |s| t (k + 1)) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
                hden_pos.le) (by positivity)
        _ = bound (k + 1) := by dsimp only [bound]; ring
  have hderiv := hasDerivAt_tsum_of_isPreconnected hsum_bound Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg hg' (Metric.mem_ball_self hr) hsum0
    (Metric.mem_ball_self hr)
  rw [show (fun z ↦ deformedExp (s : ℂ) (t : ℂ) z u) = fun z ↦ ∑' n, g n z from rfl,
    hderiv.deriv]
  have hsingle : ∀ n : ℕ, n ≠ 1 → g' n 0 = 0 := fun n hn ↦ by
    cases n with
    | zero => simp [g']
    | succ k =>
      have hk0 : k ≠ 0 := by omega
      simp [g', zero_pow hk0]
  rw [tsum_eq_single 1 hsingle]
  simp [g']

private lemma succ_mul_half_pow_le_two (n : ℕ) : ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n ≤ 2 := by
  have h2 : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [Nat.cast_add, Nat.cast_one]
      have h1 : ((k + 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ k + (2 : ℝ) ^ k := add_le_add ih hpow1
      linarith [show (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k + (2 : ℝ) ^ k by ring]
  calc ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n
      = ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ 1 := (div_le_one (by positivity)).mpr h2
    _ ≤ 2 := by norm_num

/-- **Functional `(s, t)`-differential equation in the entire hyperbolic regime
(`‖u‖ < max |φ_{s,t}| |φ'_{s,t}|`):** for `s ≠ 0`, `t ≠ 0`, `0 < s ^ 2 + 4 * t`, and every
`x : ℂ`, `D_{s,t}(z ↦ exp_{s,t}(z, u))(x) = exp_{s,t}(u * x, u)`. -/
theorem stDeriv_deformedExp_of_lt_max {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {u : ℂ} (hu : ‖u‖ < max |phiST s t| |phiPrimeST s t|) (x : ℂ) :
    stDeriv s t (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z u) x =
      deformedExp (s : ℂ) (t : ℂ) (u * x) u := by
  by_cases hx : x = 0
  · subst hx
    rw [stDeriv_zero, mul_zero, deformedExp_zero_left]
    have hΔ' : 0 ≤ |s| ^ 2 + 4 * t := by rw [sq_abs]; exact hΔ.le
    have hsum1 :
        Summable (fun n : ℕ ↦ ‖u‖ ^ (n.choose 2) * ((1 : ℝ) ^ n / genFibFactorial |s| t n)) :=
      summable_deformedExp_realTerm_of_lt_max hs ht hΔ zero_le_one (norm_nonneg u) hu
    have hle : ∀ n : ℕ,
        (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n * ‖u‖ ^ ((n + 1).choose 2) /
          genFibFactorial |s| t (n + 1)) ≤
        2 * (‖u‖ ^ ((n + 1).choose 2) * ((1 : ℝ) ^ (n + 1) / genFibFactorial |s| t (n + 1))) := by
      intro n
      have hden_pos : 0 < genFibFactorial |s| t (n + 1) :=
        genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' (n + 1)
      have hn_le := succ_mul_half_pow_le_two n
      have hdiv : ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n * ‖u‖ ^ ((n + 1).choose 2) /
            genFibFactorial |s| t (n + 1) ≤
          2 * ‖u‖ ^ ((n + 1).choose 2) / genFibFactorial |s| t (n + 1) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hn_le (by positivity)) hden_pos.le
      calc ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n * ‖u‖ ^ ((n + 1).choose 2) /
            genFibFactorial |s| t (n + 1)
          ≤ 2 * ‖u‖ ^ ((n + 1).choose 2) / genFibFactorial |s| t (n + 1) := hdiv
        _ = 2 * (‖u‖ ^ ((n + 1).choose 2) *
              ((1 : ℝ) ^ (n + 1) / genFibFactorial |s| t (n + 1))) := by
            rw [one_pow, one_div]; ring
    have hsum_d : Summable (fun n : ℕ ↦
        (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n * ‖u‖ ^ ((n + 1).choose 2) /
          genFibFactorial |s| t (n + 1))) :=
      .of_nonneg_of_le (fun n ↦ by
        have hden_pos : 0 ≤ genFibFactorial |s| t (n + 1) :=
          (genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' (n + 1)).le
        positivity) hle (((summable_nat_add_iff 1).mpr hsum1).mul_left 2)
    exact deriv_deformedExp_zero_of_ball_bound hs hΔ (by norm_num : (0 : ℝ) < 1 / 2)
      (summable_deformedExpTerm_zero (s : ℂ) (t : ℂ) u) hsum_d
  · rw [stDeriv_of_ne_zero hΔ.ne' _ hx, deformedExp_def, deformedExp_def, deformedExp_def]
    have hsum1 : Summable (deformedExpTerm (s : ℂ) (t : ℂ) ((phiST s t : ℂ) * x) u) :=
      summable_deformedExpTerm_of_lt_max hs ht hΔ _ hu
    have hsum2 : Summable (deformedExpTerm (s : ℂ) (t : ℂ) ((phiPrimeST s t : ℂ) * x) u) :=
      summable_deformedExpTerm_of_lt_max hs ht hΔ _ hu
    rw [← hsum1.tsum_sub hsum2, ← tsum_div_const, (hsum1.sub hsum2).div_const _ |>.tsum_eq_zero_add]
    simp only [deformedExpTerm_zero, sub_self, zero_div, zero_add]
    refine tsum_congr fun n ↦ stDeriv_deformedExpTerm_succ hs hΔ u x hx n

/-- **Functional `(s, t)`-differential equation on the boundary disk
(`‖u‖ = max |φ_{s,t}| |φ'_{s,t}|`):** for `s ≠ 0`, `t ≠ 0`, `0 < s ^ 2 + 4 * t`, and
`‖x‖ < 1 / √(s ^ 2 + 4 * t)` (so that `φ_{s,t} * x`, `φ'_{s,t} * x`, and `u * x` all lie inside
the disk of convergence `D_1`/`D_2`), `D_{s,t}(z ↦ exp_{s,t}(z, u))(x) = exp_{s,t}(u * x, u)`. -/
theorem stDeriv_deformedExp_of_eq_max {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {u : ℂ} (hu : ‖u‖ = max |phiST s t| |phiPrimeST s t|) {x : ℂ}
    (hx_disk : ‖x‖ < 1 / Real.sqrt (s ^ 2 + 4 * t)) :
    stDeriv s t (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z u) x =
      deformedExp (s : ℂ) (t : ℂ) (u * x) u := by
  have hΔ' : 0 ≤ |s| ^ 2 + 4 * t := by rw [sq_abs]; exact hΔ.le
  have hφ_pos : 0 < phiST |s| t := phiST_abs_pos hs
  have hφ_eq : phiST |s| t = max |phiST s t| |phiPrimeST s t| := phiST_abs_eq_max s t
  have hrad_pos : 0 < max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t) :=
    div_pos (hφ_eq ▸ hφ_pos) (Real.sqrt_pos.mpr hΔ)
  by_cases hx : x = 0
  · subst hx
    rw [stDeriv_zero, mul_zero, deformedExp_zero_left]
    set R0 : ℝ := min 1 (max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t))
    have hR0_pos : 0 < R0 := lt_min zero_lt_one hrad_pos
    have hsum_R0 : Summable (fun n : ℕ ↦
        max |phiST s t| |phiPrimeST s t| ^ (n.choose 2) *
          ((R0 / 2) ^ n / genFibFactorial |s| t n)) :=
      summable_deformedExp_realTerm_of_eq_max hs ht hΔ (half_pos hR0_pos).le
        (lt_of_lt_of_le (half_lt_self hR0_pos) (min_le_right _ _))
    have hle : ∀ n : ℕ,
        (((n + 1 : ℕ) : ℝ) * (R0 / 4) ^ n * ‖u‖ ^ ((n + 1).choose 2) /
          genFibFactorial |s| t (n + 1)) ≤
        (4 / R0) * (max |phiST s t| |phiPrimeST s t| ^ ((n + 1).choose 2) *
          ((R0 / 2) ^ (n + 1) / genFibFactorial |s| t (n + 1))) := by
      intro n
      have hden_pos : 0 < genFibFactorial |s| t (n + 1) :=
        genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' (n + 1)
      have hn_le := succ_mul_half_pow_le_two n
      have hstep : ((n + 1 : ℕ) : ℝ) * (R0 / 4) ^ n ≤ (4 / R0) * (R0 / 2) ^ (n + 1) := by
        have hpow_eq : (R0 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n * (R0 / 2) ^ n := by
          rw [← mul_pow]; ring_nf
        rw [hpow_eq, pow_succ]
        have hmul := mul_le_mul_of_nonneg_right hn_le (pow_nonneg (half_pos hR0_pos).le n)
        have h4 : (4 / R0 : ℝ) * ((R0 / 2) ^ n * (R0 / 2)) = 2 * (R0 / 2) ^ n := by
          field_simp [hR0_pos.ne']; ring
        linarith
      rw [hu]
      calc ((n + 1 : ℕ) : ℝ) * (R0 / 4) ^ n *
              max |phiST s t| |phiPrimeST s t| ^ ((n + 1).choose 2) /
              genFibFactorial |s| t (n + 1)
          ≤ ((4 / R0) * (R0 / 2) ^ (n + 1)) *
                max |phiST s t| |phiPrimeST s t| ^ ((n + 1).choose 2) /
                genFibFactorial |s| t (n + 1) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hstep (by positivity)) hden_pos.le
        _ = (4 / R0) * (max |phiST s t| |phiPrimeST s t| ^ ((n + 1).choose 2) *
              ((R0 / 2) ^ (n + 1) / genFibFactorial |s| t (n + 1))) := by ring
    have hsum_d : Summable (fun n : ℕ ↦
        (((n + 1 : ℕ) : ℝ) * (R0 / 4) ^ n * ‖u‖ ^ ((n + 1).choose 2) /
          genFibFactorial |s| t (n + 1))) :=
      .of_nonneg_of_le (fun n ↦ by
        have hden_pos : 0 ≤ genFibFactorial |s| t (n + 1) :=
          (genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' (n + 1)).le
        positivity) hle (((summable_nat_add_iff 1).mpr hsum_R0).mul_left (4 / R0))
    exact deriv_deformedExp_zero_of_ball_bound hs hΔ (by positivity : (0 : ℝ) < R0 / 4)
      (summable_deformedExpTerm_zero (s : ℂ) (t : ℂ) u) hsum_d
  · have hbound1 : ‖(phiST s t : ℂ) * x‖ <
        max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hle : |phiST s t| ≤ max |phiST s t| |phiPrimeST s t| := le_max_left _ _
      calc |phiST s t| * ‖x‖
          ≤ max |phiST s t| |phiPrimeST s t| * ‖x‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg x)
        _ < max |phiST s t| |phiPrimeST s t| * (1 / Real.sqrt (s ^ 2 + 4 * t)) :=
            mul_lt_mul_of_pos_left hx_disk (hφ_eq ▸ hφ_pos)
        _ = max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t) := by ring
    have hbound2 : ‖(phiPrimeST s t : ℂ) * x‖ <
        max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hle : |phiPrimeST s t| ≤ max |phiST s t| |phiPrimeST s t| := le_max_right _ _
      calc |phiPrimeST s t| * ‖x‖
          ≤ max |phiST s t| |phiPrimeST s t| * ‖x‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg x)
        _ < max |phiST s t| |phiPrimeST s t| * (1 / Real.sqrt (s ^ 2 + 4 * t)) :=
            mul_lt_mul_of_pos_left hx_disk (hφ_eq ▸ hφ_pos)
        _ = max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t) := by ring
    have hsum1 : Summable (deformedExpTerm (s : ℂ) (t : ℂ) ((phiST s t : ℂ) * x) u) :=
      (summable_norm_deformedExpTerm_of_eq_max hs ht hΔ hu hbound1).of_norm
    have hsum2 : Summable (deformedExpTerm (s : ℂ) (t : ℂ) ((phiPrimeST s t : ℂ) * x) u) :=
      (summable_norm_deformedExpTerm_of_eq_max hs ht hΔ hu hbound2).of_norm
    rw [stDeriv_of_ne_zero hΔ.ne' _ hx, deformedExp_def, deformedExp_def, deformedExp_def,
      ← hsum1.tsum_sub hsum2, ← tsum_div_const, (hsum1.sub hsum2).div_const _ |>.tsum_eq_zero_add]
    simp only [deformedExpTerm_zero, sub_self, zero_div, zero_add]
    refine tsum_congr fun n ↦ stDeriv_deformedExpTerm_succ hs hΔ u x hx n

/-- **Ordinary complex derivative in the parabolic regime (`s ^ 2 + 4 * t = 0`):** when `s ≠ 0`,
`s ^ 2 + 4 * t = 0`, and `‖u‖ ≤ |s / 2|`,
`HasDerivAt (z ↦ exp_{s,t}(z, u)) (exp_{s,t}(u * z₀ / (s / 2), u)) z₀`. -/
theorem hasDerivAt_deformedExp_parabolic {s t : ℝ} (hs : s ≠ 0) (hΔ : s ^ 2 + 4 * t = 0)
    {u : ℂ} (hu : ‖u‖ ≤ |s / 2|) (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z u)
      (deformedExp (s : ℂ) (t : ℂ) (u * z₀ / ((s / 2 : ℝ) : ℂ)) u) z₀ := by
  have hs2_ne : ((s / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hs two_ne_zero)
  have hs2_pos : 0 < |s / 2| := abs_pos.mpr (div_ne_zero hs two_ne_zero)
  have hΔ' : 0 ≤ |s| ^ 2 + 4 * t := by rw [sq_abs]; exact hΔ.ge
  set R : ℝ := ‖z₀‖ + 1
  have hR_pos : 0 < R := by positivity
  have hbound : ∀ n : ℕ,
      (((n + 1 : ℕ) : ℝ) * R ^ n * ‖u‖ ^ ((n + 1).choose 2) / genFibFactorial |s| t (n + 1)) ≤
        R ^ n / (Nat.factorial n : ℝ) := by
    intro n
    rw [show |s| = 2 * |s / 2| by rw [← abs_two, ← abs_mul]; ring_nf,
      show t = -(|s / 2| ^ 2) by rw [sq_abs]; linarith]
    have hΔabs : (2 * |s / 2|) ^ 2 + 4 * (-(|s / 2| ^ 2)) = 0 := by ring
    rw [genFibFactorial_parabolic hΔabs (n + 1), show 2 * |s / 2| / 2 = |s / 2| by ring,
      show (n + 1).choose 2 = n.choose 2 + n by
        rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm],
      pow_add, pow_add, Nat.factorial_succ, Nat.cast_mul]
    have hpow_le : ‖u‖ ^ (n.choose 2 + n) ≤ |s / 2| ^ (n.choose 2 + n) :=
      pow_le_pow_left₀ (norm_nonneg u) hu _
    have hden_pos : 0 < |s / 2| ^ (n.choose 2 + n) *
        (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ)) := by positivity
    have hle1 : ((n + 1 : ℕ) : ℝ) * R ^ n * ‖u‖ ^ (n.choose 2 + n) ≤
        ((n + 1 : ℕ) : ℝ) * R ^ n * |s / 2| ^ (n.choose 2 + n) :=
      mul_le_mul_of_nonneg_left (by simpa [pow_add] using hpow_le) (by positivity)
    have hdiv := div_le_div_of_nonneg_right hle1 hden_pos.le
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfn_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hspow_ne : |s / 2| ^ (n.choose 2 + n) ≠ 0 := (pow_pos hs2_pos _).ne'
    calc (((n + 1 : ℕ) : ℝ) * R ^ n * (‖u‖ ^ (n.choose 2) * ‖u‖ ^ n) /
          (|s / 2| ^ (n.choose 2) * |s / 2| ^ n * (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ))))
        = (((n + 1 : ℕ) : ℝ) * R ^ n * ‖u‖ ^ (n.choose 2 + n) /
            (|s / 2| ^ (n.choose 2 + n) * (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ)))) := by
          rw [pow_add]; ring
      _ ≤ (((n + 1 : ℕ) : ℝ) * R ^ n * |s / 2| ^ (n.choose 2 + n) /
            (|s / 2| ^ (n.choose 2 + n) * (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ)))) := hdiv
      _ = R ^ n / (Nat.factorial n : ℝ) := by field_simp [hn1_ne, hfn_ne, hspow_ne]
  have hsum_d : Summable (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) * R ^ n * ‖u‖ ^ ((n + 1).choose 2) / genFibFactorial |s| t (n + 1))) :=
    .of_nonneg_of_le (fun n ↦ by
      have hden_pos : 0 ≤ genFibFactorial |s| t (n + 1) :=
        (genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' (n + 1)).le
      positivity) hbound (Real.summable_pow_div_factorial R)
  set g : ℕ → ℂ → ℂ := fun n z ↦ deformedExpTerm (s : ℂ) (t : ℂ) z u n
  set g' : ℕ → ℂ → ℂ := fun n z ↦
    u ^ (n.choose 2) * (((n : ℂ) * z ^ (n - 1)) / genFibFactorial (s : ℂ) (t : ℂ) n)
  set bound : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0
    | k + 1 => ((k + 1 : ℕ) : ℝ) * R ^ k * ‖u‖ ^ ((k + 1).choose 2) / genFibFactorial |s| t (k + 1)
  have hsum_bound : Summable bound := (summable_nat_add_iff 1).mp (by simpa [bound] using hsum_d)
  have hg : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    exact (((hasDerivAt_pow n y).div_const _).const_mul _).congr_deriv (by
      simp only [g', mul_div_assoc])
  have hg' : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) R → ‖g' n y‖ ≤ bound n := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    cases n with
    | zero => simp [g', bound]
    | succ k =>
      have hcast : genFibFactorial (s : ℂ) (t : ℂ) (k + 1) =
          ((genFibFactorial s t (k + 1) : ℝ) : ℂ) := by
        simpa using (map_genFibFactorial Complex.ofRealHom s t (k + 1)).symm
      rw [show g' (k + 1) y =
          u ^ ((k + 1).choose 2) * ((((k + 1 : ℕ) : ℂ) * y ^ k) /
            ((genFibFactorial s t (k + 1) : ℝ) : ℂ)) by simp [g', hcast]]
      rw [norm_mul, norm_pow, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_genFibFactorial_eq hΔ.ge (k + 1)]
      have hden_pos : 0 < genFibFactorial |s| t (k + 1) :=
        genFibFactorial_pos_of_disc_nonneg (abs_pos.mpr hs) hΔ' (k + 1)
      have hpow : ‖y‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg y) hy.le k
      calc ‖u‖ ^ ((k + 1).choose 2) * (((k + 1 : ℕ) : ℝ) * ‖y‖ ^ k / genFibFactorial |s| t (k + 1))
          ≤ ‖u‖ ^ ((k + 1).choose 2) *
              (((k + 1 : ℕ) : ℝ) * R ^ k / genFibFactorial |s| t (k + 1)) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
                hden_pos.le) (by positivity)
        _ = bound (k + 1) := by dsimp only [bound]; ring
  have hsum0 : Summable (fun n ↦ g n 0) := summable_deformedExpTerm_zero (s : ℂ) (t : ℂ) u
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith
  have hderiv := hasDerivAt_tsum_of_isPreconnected hsum_bound Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hg hg' (Metric.mem_ball_self hR_pos) hsum0 hz₀
  have hsum_g' : Summable (fun n : ℕ ↦ g' n z₀) :=
    hsum_bound.of_norm_bounded (fun n ↦ hg' n z₀ hz₀)
  have hderiv_eq : (∑' n : ℕ, g' n z₀) =
      deformedExp (s : ℂ) (t : ℂ) (u * z₀ / ((s / 2 : ℝ) : ℂ)) u := by
    rw [hsum_g'.tsum_eq_zero_add]
    have hg0 : g' 0 z₀ = 0 := by simp [g']
    rw [hg0, zero_add, deformedExp_def]
    refine tsum_congr fun n ↦ ?_
    have hcast : genFibFactorial (s : ℂ) (t : ℂ) (n + 1) =
        ((genFibFactorial s t (n + 1) : ℝ) : ℂ) := by
      simpa using (map_genFibFactorial Complex.ofRealHom s t (n + 1)).symm
    have hcast2 : genFibFactorial (s : ℂ) (t : ℂ) n = ((genFibFactorial s t n : ℝ) : ℂ) := by
      simpa using (map_genFibFactorial Complex.ofRealHom s t n).symm
    have hg'_val : g' (n + 1) z₀ =
        u ^ ((n + 1).choose 2) * ((((n + 1 : ℕ) : ℂ) * z₀ ^ n) /
          ((genFibFactorial s t (n + 1) : ℝ) : ℂ)) := by
      simp [g', hcast]
    rw [hg'_val, deformedExpTerm_def, genFibFactorial_parabolic hΔ (n + 1), hcast2,
      genFibFactorial_parabolic hΔ n]
    push_cast
    rw [show (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) by push_cast; ring,
      show (n + 1).choose 2 = n.choose 2 + n by
        rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm],
      pow_add, pow_add, Nat.factorial_succ, Nat.cast_mul, div_pow, mul_pow]
    have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfn_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hs2_ne, hn1_ne, hfn_ne]
    push_cast
    ring
  rwa [hderiv_eq] at hderiv

/-- **Functional `(s, t)`-differential equation in the parabolic regime (`s ^ 2 + 4 * t = 0`):**
when `s ≠ 0`, `s ^ 2 + 4 * t = 0`, and `‖u‖ ≤ |s / 2|`, for every `x : ℂ`,
`stDeriv s t (z ↦ exp_{s,t}(z, u)) x = exp_{s,t}(u * x, u)`. -/
theorem stDeriv_deformedExp_parabolic {s t : ℝ} (hs : s ≠ 0) (hΔ : s ^ 2 + 4 * t = 0)
    {u : ℂ} (hu : ‖u‖ ≤ |s / 2|) (x : ℂ) :
    stDeriv s t (fun z : ℂ ↦ deformedExp (s : ℂ) (t : ℂ) z u) x =
      deformedExp (s : ℂ) (t : ℂ) (u * x) u := by
  have hs2_ne : ((s / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hs two_ne_zero)
  rw [stDeriv_of_disc_eq_zero hΔ,
    (hasDerivAt_deformedExp_parabolic hs hΔ hu (((s / 2 : ℝ) : ℂ) * x)).deriv]
  congr 1
  field_simp [hs2_ne]

/-- **Classical pantograph differential equation:** for `‖q‖ ≤ 1`,
`d/dz Exp(z, q) = Exp(q * z, q)` for every `z : ℂ`. -/
theorem hasDerivAt_classicalDeformedExp {q : ℂ} (hq : ‖q‖ ≤ 1) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ classicalDeformedExp w q) (classicalDeformedExp (q * z) q) z := by
  have h := hasDerivAt_deformedExp_parabolic (s := 2) (t := -1) (by norm_num) (by norm_num)
    (by simpa [show |(2 : ℝ) / 2| = 1 by norm_num] using hq) z
  simpa [deformedExp_two_neg_one_eq_classicalDeformedExp] using h

/-- **Limit `q → 1` of the classical deformed exponential:** for every `z : ℂ`,
`classicalDeformedExp z q → Complex.exp z` as `q → 1` within `{q : ℂ | ‖q‖ ≤ 1}`. -/
theorem tendsto_classicalDeformedExp_nhds_one (z : ℂ) :
    Tendsto (fun q : ℂ ↦ classicalDeformedExp z q)
      (𝓝[{q : ℂ | ‖q‖ ≤ 1}] 1) (𝓝 (Complex.exp z)) := by
  have hsum_bound : Summable (fun n : ℕ ↦ ‖z‖ ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial ‖z‖
  have hlim : ∀ n : ℕ,
      Tendsto (fun q : ℂ ↦ q ^ (n.choose 2) * (z ^ n / (Nat.factorial n : ℂ)))
        (𝓝[{q : ℂ | ‖q‖ ≤ 1}] 1) (𝓝 (z ^ n / (Nat.factorial n : ℂ))) := by
    intro n
    have hc : Continuous (fun q : ℂ ↦ q ^ (n.choose 2) * (z ^ n / (Nat.factorial n : ℂ))) :=
      (continuous_pow (n.choose 2)).mul continuous_const
    have ht : Tendsto (fun q : ℂ ↦ q ^ (n.choose 2) * (z ^ n / (Nat.factorial n : ℂ)))
        (𝓝[{q : ℂ | ‖q‖ ≤ 1}] 1)
        (𝓝 ((1 : ℂ) ^ (n.choose 2) * (z ^ n / (Nat.factorial n : ℂ)))) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [one_pow, one_mul] using ht
  have hbound : ∀ᶠ q in 𝓝[{q : ℂ | ‖q‖ ≤ 1}] 1, ∀ n : ℕ,
      ‖q ^ (n.choose 2) * (z ^ n / (Nat.factorial n : ℂ))‖ ≤
        ‖z‖ ^ n / (Nat.factorial n : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with q hq n
    rw [norm_mul, norm_pow, norm_div, norm_pow, Complex.norm_natCast]
    have hqpow : ‖q‖ ^ (n.choose 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq
    exact mul_le_of_le_one_left (by positivity) hqpow
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  exact tendsto_tsum_of_dominated_convergence hsum_bound hlim hbound

end STDerivative

end Papers.arxiv_2406_15930
