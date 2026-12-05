module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionisio F. Yáñez, "Numerical integration
   rules based on B-spline bases", arXiv:2405.11469, https://arxiv.org/abs/2405.11469. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.MidpointEulerMaclaurin
public import PaperLib.NumericalAnalysis.Quadrature.Simpson
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2405_11469.Basic
public import Papers.arxiv_2405_11469.Composite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euler--Maclaurin Connection and Simpson Comparison

Formalizes Remark 1 (Subsection 2.2, Euler--Maclaurin connection and 4-point derivative family),
the general Euler--Maclaurin expansion of the composite B-spline quadrature rules, and the
Simpson comparison setup of Section 3 of Dionisio F. Yáñez, *"Numerical integration rules based on
B-spline bases"* (`arXiv:2405.11469`), under standard Lean axioms (the numerical experiments of
Subsections 3.1 and 3.2 live in `Papers/arxiv_2405_11469/Examples.lean`):

1. **Euler--Maclaurin connection and Erratum 1**: repaired Euler--Maclaurin rule
   `eulerMaclaurinRule`, sharp truncation bound `abs_eulerMaclaurinRule_sub_integral_le` and
   `O(h^{2p+2})` convergence, counterexample to the paper's stated `E^{2p}_{[a,b],N}` formula
   (`paperEulerMaclaurinRHS`) on `x^2` over `[0, 1]`, 4-point derivative approximation
   `derivApproxAlpha` with `O(h^2)` accuracy, and one-parameter quadrature family `familyM2`
   specializing to `p = 2` and `p = 3`.
2. **General Euler--Maclaurin expansion of `compositeBSplineRule`**: Euler--Maclaurin coefficients
   `bSplineEMCoeff`, explicit remainder bound `abs_compositeBSplineRule_eulerMaclaurin_sub_le`,
   systematic vanishing `bSplineEMCoeff_eq_zero` for `1 ≤ k ≤ ⌊p / 2⌋`, and exact rational
   leading coefficients for `p = 1, ..., 7`.
3. **Comparison with Simpson's rule and error measures**: composite Simpson's rule `simpsonRule`,
   panel sum decomposition `simpsonRule_eq_sum_simpsonAvg`, Richardson extrapolation identity
   `simpsonRule_eq_richardson`, classical fourth-derivative error bound
   `abs_simpsonRule_sub_integral_le`, Euler--Maclaurin expansion
   `abs_simpsonRule_eulerMaclaurin_sub_le`, absolute errors `quadError` and `simpsonError`, and
   empirical numerical order `numOrder`.

## Main declarations

* `eulerMaclaurinRule`, `abs_eulerMaclaurinRule_sub_integral_le`,
  `eulerMaclaurinRule_sub_integral_isBigO`
* `paperEulerMaclaurinRHS`, `paperEulerMaclaurinRHS_sq_unit_sub_integral`,
  `not_paperEulerMaclaurinRHS_sq_unit_isBigO`
* `derivApproxAlpha`, `abs_derivApproxAlpha_sub_deriv_le`, `derivApproxAlpha_sub_deriv_isBigO`,
  `derivApproxAlpha_div_sub_deriv_isBigO`, `familyM2`, `familyM2_eq_eulerMaclaurin_derivApprox`,
  `familyM2_neg_one_div_32_eq`, `familyM2_neg_one_div_12_eq`, `familyM2_sub_integral_isBigO`,
  `familyM2_div_sub_integral_isBigO`
* `bSplineEMCoeff`, `abs_compositeBSplineRule_eulerMaclaurin_sub_le`, `bSplineEMCoeff_eq_zero`,
  `bSplineEMCoeff_table`
* `simpsonRule`, `simpsonRule_eq_sum_simpsonAvg`, `simpsonRule_eq_richardson`,
  `abs_simpsonRule_sub_integral_le`, `abs_simpsonRule_eulerMaclaurin_sub_le`, `quadError`,
  `simpsonError`, `numOrder`

## Source correspondence

`main.tex` (Subsection 2.2 Remark 1 and Section 3):
* Remark 1 (`main.tex` lines 294–322): `eulerMaclaurinRule`, `paperEulerMaclaurinRHS`,
  `derivApproxAlpha`, `familyM2`, `familyM2_neg_one_div_32_eq`, `familyM2_neg_one_div_12_eq`.
* Composite Simpson's rule (`main.tex` lines 324–331): `simpsonRule`, `simpsonRule_eq_richardson`,
  `abs_simpsonRule_sub_integral_le`, `abs_simpsonRule_eulerMaclaurin_sub_le`, `quadError`,
  `simpsonError`, `numOrder`.

## Formalization Notes

1. `main.tex` line 296 (Remark 1): states `E^{2p}_{[a,b],N}(f) = T_{[a,b],N}(f) + h ∑_{k=1}^p ...`
   instead of `- ∑_{k=1}^p ... h^{2k} ...`, giving `O(N⁻¹)` rather than `O(N⁻⁴)` error on `x²`
   (`paperEulerMaclaurinRHS_sq_unit_sub_integral`, `not_paperEulerMaclaurinRHS_sq_unit_isBigO`).
-/

@[expose] public section

namespace Papers.arxiv_2405_11469

open Filter Finset Polynomial
open scoped BigOperators Nat Polynomial Asymptotics Interval Topology
open MeasureTheory hiding integral_add integral_sub integral_const_mul integral_finsetSum
  integral_zero

/-! ### 1. Remark 1: Euler--Maclaurin Connection and Erratum 1 -/

/-- Repaired Euler--Maclaurin quadrature rule `E^{2p}_{[a,b],N}(f)` subtracting
`∑_{k=1}^p (B_{2k} / (2k)!) h^{2k} (f^{(2k-1)}(b) - f^{(2k-1)}(a))` from `trapezoidRule`. -/
noncomputable def eulerMaclaurinRule (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  trapezoidRule f a b N -
    ∑ k ∈ Finset.Icc 1 p,
      ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * (gridStep a b N) ^ (2 * k) *
        (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)

/-- Definitional unfolding of `eulerMaclaurinRule`. -/
theorem eulerMaclaurinRule_def (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    eulerMaclaurinRule p f a b N =
      trapezoidRule f a b N -
        ∑ k ∈ Finset.Icc 1 p,
          ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * (gridStep a b N) ^ (2 * k) *
            (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) := rfl

/-- Pointwise evaluation of `eulerMaclaurinRule`. -/
@[simp, grind =] theorem eulerMaclaurinRule_apply (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    eulerMaclaurinRule p f a b N =
      trapezoidRule f a b N -
        ∑ k ∈ Finset.Icc 1 p,
          ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * (gridStep a b N) ^ (2 * k) *
            (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) := rfl

private lemma bernoulli_sub_periodicBernoulli_sign {r : ℕ} (hr : 1 ≤ r) (u : ℝ) :
    0 ≤ (-1 : ℝ) ^ (r + 1) *
      (_root_.bernoulli (2 * r) - Asymptotics.periodicBernoulli (2 * r) u) := by
  have hr0 : r ≠ 0 := by omega
  let x : ℝ := Int.fract u
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  have h0 := hasSum_one_div_nat_pow_mul_cos hr0 (Set.left_mem_Icc.mpr zero_le_one)
  have hxsum := hasSum_one_div_nat_pow_mul_cos hr0 hx
  have hsub := h0.sub hxsum
  have hnonneg : 0 ≤ (-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r)! : ℝ) *
      (_root_.bernoulli (2 * r) - bernoulliFun (2 * r) x) := by
    change HasSum _ ((-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r)! : ℝ) *
        bernoulliFun (2 * r) 0 -
      (-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r)! : ℝ) *
        bernoulliFun (2 * r) x) at hsub
    rw [bernoulliFun_eval_zero (2 * r), ← mul_sub] at hsub
    have hcoeff : ∀ n : ℕ, 0 ≤ 1 / (n : ℝ) ^ (2 * r) * Real.cos (2 * Real.pi * n * 0) -
        1 / (n : ℝ) ^ (2 * r) * Real.cos (2 * Real.pi * n * x) := fun n ↦ by
      rw [mul_zero, Real.cos_zero, mul_one,
        show 1 / (n : ℝ) ^ (2 * r) - 1 / (n : ℝ) ^ (2 * r) * Real.cos (2 * Real.pi * n * x) =
          (1 / (n : ℝ) ^ (2 * r)) * (1 - Real.cos (2 * Real.pi * n * x)) by ring]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
    have htsum : 0 ≤ ∑' n : ℕ, (1 / (n : ℝ) ^ (2 * r) * Real.cos (2 * Real.pi * n * 0) -
        1 / (n : ℝ) ^ (2 * r) * Real.cos (2 * Real.pi * n * x)) := tsum_nonneg hcoeff
    rwa [hsub.tsum_eq] at htsum
  have hfac : 0 < (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r)! : ℝ) := by positivity
  rw [Asymptotics.periodicBernoulli_def]
  change 0 ≤ (-1 : ℝ) ^ (r + 1) * (_root_.bernoulli (2 * r) - bernoulliFun (2 * r) x)
  have hrew : (-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r)! : ℝ) *
      (_root_.bernoulli (2 * r) - bernoulliFun (2 * r) x) =
      ((2 * Real.pi) ^ (2 * r) / 2 / ((2 * r)! : ℝ)) *
        ((-1 : ℝ) ^ (r + 1) * (_root_.bernoulli (2 * r) - bernoulliFun (2 * r) x)) := by ring
  rw [hrew] at hnonneg
  exact nonneg_of_mul_nonneg_right hnonneg hfac

private lemma integral_periodicBernoulli_zero_nat {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    ∫ u in (0 : ℝ)..(N : ℝ), Asymptotics.periodicBernoulli n u = 0 := by
  have hc : Continuous (Asymptotics.periodicBernoulli n) :=
    Asymptotics.continuous_periodicBernoulli hn
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 m) (hc.intervalIntegrable m (m + 1)), ih, zero_add]
    exact_mod_cast Asymptotics.integral_periodicBernoulli_intCast_succ (by omega : 1 ≤ n) m

/-- Sharp Euler--Maclaurin error bound for `eulerMaclaurinRule p` on `[a, b]` (`a ≤ b`, `0 < N`)
assuming `f ∈ C^{2(p+1)}(ℝ)` with `|f^{(2p+2)}(x)| ≤ B` on `[a, b]`. -/
theorem abs_eulerMaclaurinRule_sub_integral_le {p : ℕ} {f : ℝ → ℝ} {a b B : ℝ} {N : ℕ}
    (hab : a ≤ b) (hN : 0 < N) (hf : ContDiff ℝ (2 * (p + 1)) f)
    (hB : ∀ x ∈ Set.Icc a b, |iteratedDeriv (2 * (p + 1)) f x| ≤ B) :
    |eulerMaclaurinRule p f a b N - ∫ x in a..b, f x| ≤
      (1 / (12 * (2 * Real.pi) ^ (2 * p))) * B * (b - a) ^ (2 * p + 3) / (N : ℝ) ^ (2 * p + 2) := by
  let R : ℕ := p + 1
  have hR : 1 ≤ R := Nat.succ_pos p
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  set h : ℝ := gridStep a b N
  have hh_nn : 0 ≤ h := gridStep_nonneg hab N
  have hem := Quadrature.compositeTrapezoidal_eulerMaclaurin_even (f := f) (a := a) (b := b)
    hN hR hf
  have hsplit : Finset.Icc 1 R = insert R (Finset.Icc 1 p) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hsum_split : (∑ k ∈ Finset.Icc 1 R,
      ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * h ^ (2 * k) *
        (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)) =
      ((_root_.bernoulli (2 * R) : ℝ) / ((2 * R)! : ℝ)) * h ^ (2 * R) *
        (iteratedDeriv (2 * R - 1) f b - iteratedDeriv (2 * R - 1) f a) +
      ∑ k ∈ Finset.Icc 1 p,
        ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * h ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) := by
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hf_cont : Continuous fun u : ℝ ↦ iteratedDeriv (2 * R) f (a + u * h) :=
    (hf.continuous_iteratedDeriv (2 * R) (by norm_cast)).comp
      (continuous_const.add (continuous_id.mul continuous_const))
  have hderiv_int : iteratedDeriv (2 * R - 1) f b - iteratedDeriv (2 * R - 1) f a =
      h * ∫ u in (0 : ℝ)..(N : ℝ), iteratedDeriv (2 * R) f (a + u * h) := by
    have hf_d : ∀ x : ℝ, HasDerivAt (iteratedDeriv (2 * R - 1) f)
        (iteratedDeriv (2 * R) f x) x := fun x ↦ by
      have hcd : ContDiff ℝ (↑(2 * R - 1) + 1) f :=
        hf.of_le (by exact_mod_cast (by omega : 2 * R - 1 + 1 ≤ 2 * (p + 1)))
      have hda := ((hcd.differentiable_iteratedDeriv (m := 2 * R - 1)
        (by exact_mod_cast (by omega : 2 * R - 1 < 2 * R - 1 + 1))) x).hasDerivAt
      rwa [← iteratedDeriv_succ, show (2 * R - 1) + 1 = 2 * R by omega] at hda
    have hg_d : ∀ u ∈ Set.uIcc (0 : ℝ) (N : ℝ),
        HasDerivAt (fun u ↦ iteratedDeriv (2 * R - 1) f (a + u * h))
          (h * iteratedDeriv (2 * R) f (a + u * h)) u := fun u _ ↦ by
      have ha : HasDerivAt (fun t : ℝ ↦ a + t * h) h u := by
        convert (hasDerivAt_id' u).mul_const h |>.const_add a using 1; ring
      exact ((hf_d (a + u * h)).comp u ha).congr_deriv (mul_comm _ _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_d
      ((continuous_const.mul hf_cont).intervalIntegrable 0 N)
    rw [intervalIntegral.integral_const_mul, zero_mul, add_zero,
      show a + (N : ℝ) * h = b by simp only [h, gridStep_apply]; field_simp [hN0]; ring] at hftc
    exact hftc.symm
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB a (Set.left_mem_Icc.mpr hab))
  let K : ℝ → ℝ := fun u ↦
    (_root_.bernoulli (2 * R) - Asymptotics.periodicBernoulli (2 * R) u) / ((2 * R)! : ℝ)
  have hK_cont : Continuous K :=
    (continuous_const.sub (Asymptotics.continuous_periodicBernoulli (by omega))).div_const _
  have hdiff : eulerMaclaurinRule p f a b N - ∫ x in a..b, f x =
      h ^ (2 * R + 1) * ∫ u in (0 : ℝ)..(N : ℝ), K u * iteratedDeriv (2 * R) f (a + u * h) := by
    rw [eulerMaclaurinRule_apply, trapezoidRule_apply]
    have hem' : intervalIntegral.compositeTrapezoidal f a b N - ∫ x in a..b, f x =
        ((_root_.bernoulli (2 * R) : ℝ) / ((2 * R)! : ℝ)) * h ^ (2 * R) *
          (h * ∫ u in (0 : ℝ)..(N : ℝ), iteratedDeriv (2 * R) f (a + u * h)) +
        (∑ k ∈ Finset.Icc 1 p,
          ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * h ^ (2 * k) *
            (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)) -
        (h ^ (2 * R + 1) / ((2 * R)! : ℝ)) * ∫ u in (0 : ℝ)..(N : ℝ),
          Asymptotics.periodicBernoulli (2 * R) u * iteratedDeriv (2 * R) f (a + u * h) := by
      rw [← hderiv_int, ← hsum_split]; simpa only [← gridStep_apply] using hem
    have hint_diff : ∫ u in (0 : ℝ)..(N : ℝ), K u * iteratedDeriv (2 * R) f (a + u * h) =
        ((_root_.bernoulli (2 * R) : ℝ) / ((2 * R)! : ℝ)) *
          (∫ u in (0 : ℝ)..(N : ℝ), iteratedDeriv (2 * R) f (a + u * h)) -
        (((2 * R)! : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(N : ℝ),
          Asymptotics.periodicBernoulli (2 * R) u * iteratedDeriv (2 * R) f (a + u * h) := by
      have h1 : IntervalIntegrable (fun u : ℝ ↦ ((_root_.bernoulli (2 * R) : ℝ) /
          ((2 * R)! : ℝ)) * iteratedDeriv (2 * R) f (a + u * h)) volume 0 N :=
        (continuous_const.mul hf_cont).intervalIntegrable 0 N
      have h2 : IntervalIntegrable (fun u : ℝ ↦ (((2 * R)! : ℝ))⁻¹ *
          (Asymptotics.periodicBernoulli (2 * R) u *
            iteratedDeriv (2 * R) f (a + u * h))) volume 0 N :=
        (continuous_const.mul ((Asymptotics.continuous_periodicBernoulli
          (by omega : 2 ≤ 2 * R)).mul hf_cont)).intervalIntegrable 0 N
      have heq : (fun u : ℝ ↦ K u * iteratedDeriv (2 * R) f (a + u * h)) =
          fun u ↦ ((_root_.bernoulli (2 * R) : ℝ) / ((2 * R)! : ℝ)) *
            iteratedDeriv (2 * R) f (a + u * h) -
            (((2 * R)! : ℝ))⁻¹ * (Asymptotics.periodicBernoulli (2 * R) u *
              iteratedDeriv (2 * R) f (a + u * h)) := by ext u; simp only [K]; ring
      rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [hint_diff]
    have hpow : h ^ (2 * R + 1) = h ^ (2 * R) * h := pow_succ h (2 * R)
    linarith [show h ^ (2 * R + 1) * (((_root_.bernoulli (2 * R) : ℝ) / ((2 * R)! : ℝ)) *
        ∫ u in (0 : ℝ)..(N : ℝ), iteratedDeriv (2 * R) f (a + u * h)) -
        ((_root_.bernoulli (2 * R) : ℝ) / ((2 * R)! : ℝ)) * h ^ (2 * R) *
          (h * ∫ u in (0 : ℝ)..(N : ℝ), iteratedDeriv (2 * R) f (a + u * h)) = 0 by
        rw [hpow]; ring,
      show h ^ (2 * R + 1) * ((((2 * R)! : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(N : ℝ),
        Asymptotics.periodicBernoulli (2 * R) u * iteratedDeriv (2 * R) f (a + u * h)) =
        (h ^ (2 * R + 1) / ((2 * R)! : ℝ)) * ∫ u in (0 : ℝ)..(N : ℝ),
          Asymptotics.periodicBernoulli (2 * R) u *
            iteratedDeriv (2 * R) f (a + u * h) by ring]
  let s : ℝ := (-1 : ℝ) ^ (R + 1)
  have habs_K : ∀ u : ℝ, |K u| = s * K u := fun u ↦ by
    have hK_nn : 0 ≤ s * K u := by
      change 0 ≤ s * ((_root_.bernoulli (2 * R) - Asymptotics.periodicBernoulli (2 * R) u) /
        ((2 * R)! : ℝ))
      rw [← mul_div_assoc]
      exact div_nonneg (bernoulli_sub_periodicBernoulli_sign hR u) (Nat.cast_nonneg _)
    calc |K u| = |s| * |K u| := by rw [show |s| = 1 by simp [s], one_mul]
      _ = |s * K u| := (abs_mul s (K u)).symm
      _ = s * K u := abs_of_nonneg hK_nn
  have hint_K : ∫ u in (0 : ℝ)..(N : ℝ), |K u| ≤
      (N : ℝ) * (1 / (12 * (2 * Real.pi) ^ (2 * p))) := by
    have hK_int : ∫ u in (0 : ℝ)..(N : ℝ), K u =
        (N : ℝ) * ((_root_.bernoulli (2 * R) : ℝ) / ((2 * R)! : ℝ)) := by
      have heq : K = fun u ↦ ((_root_.bernoulli (2 * R) : ℝ) / ((2 * R)! : ℝ)) -
          (((2 * R)! : ℝ))⁻¹ * Asymptotics.periodicBernoulli (2 * R) u := by
        ext u; simp only [K]; ring
      rw [heq, intervalIntegral.integral_sub intervalIntegrable_const
        (((Asymptotics.continuous_periodicBernoulli (by omega)).const_mul _).intervalIntegrable
          0 N),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul, integral_periodicBernoulli_zero_nat (by omega) N,
        mul_zero, sub_zero]
    rw [show ∫ u in (0 : ℝ)..(N : ℝ), |K u| = s * ∫ u in (0 : ℝ)..(N : ℝ), K u by
      simp_rw [habs_K, intervalIntegral.integral_const_mul], hK_int]
    have hle : s * ((N : ℝ) * ((_root_.bernoulli (2 * R) : ℝ) / ((2 * R)! : ℝ))) ≤
        (N : ℝ) * |(_root_.bernoulli (2 * R) : ℝ) / ((2 * R)! : ℝ)| :=
      (le_abs_self _).trans_eq (by
        rw [abs_mul, abs_mul, show |s| = 1 by simp [s], abs_of_nonneg hN_nn, one_mul])
    have hb := Quadrature.abs_bernoulli_even_div_factorial_le_pi hR
    rw [show 2 * R - 2 = 2 * p by omega] at hb
    exact hle.trans (mul_le_mul_of_nonneg_left hb hN_nn)
  have hint_prod : |∫ u in (0 : ℝ)..(N : ℝ), K u * iteratedDeriv (2 * R) f (a + u * h)| ≤
      B * ((N : ℝ) * (1 / (12 * (2 * Real.pi) ^ (2 * p)))) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hN_nn).trans ?_
    have hmono : ∫ u in (0 : ℝ)..(N : ℝ), |K u * iteratedDeriv (2 * R) f (a + u * h)| ≤
        ∫ u in (0 : ℝ)..(N : ℝ), B * |K u| := by
      refine intervalIntegral.integral_mono_on hN_nn ((hK_cont.mul hf_cont).abs.intervalIntegrable
        0 N) ((continuous_const.mul hK_cont.abs).intervalIntegrable 0 N) fun u hu ↦ ?_
      have hu_mem : a + u * h ∈ Set.Icc a b := ⟨by nlinarith [hu.1], by
        have := mul_le_mul_of_nonneg_right hu.2 hh_nn
        have hNh : (N : ℝ) * h = b - a := by simp only [h, gridStep_apply]; field_simp [hN0]
        linarith⟩
      rw [abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB _ hu_mem) (abs_nonneg _)
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hint_K hB_nn
  rw [hdiff, abs_mul, abs_of_nonneg (pow_nonneg hh_nn _)]
  refine (mul_le_mul_of_nonneg_left hint_prod (pow_nonneg hh_nn _)).trans_eq ?_
  rw [show 2 * R + 1 = 2 * p + 3 by omega, show h = (b - a) / N from gridStep_apply a b N,
    div_pow, pow_succ (N : ℝ) (2 * p + 2)]
  field_simp [hN0]

/-- Asymptotic convergence `O(h^{2p+2})` of `eulerMaclaurinRule p` for `f ∈ C^{2(p+1)}(ℝ)`. -/
theorem eulerMaclaurinRule_sub_integral_isBigO {p : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContDiff ℝ (2 * (p + 1)) f) :
    (fun N : ℕ ↦ (∫ x in a..b, f x) - eulerMaclaurinRule p f a b N) =O[atTop]
      fun N : ℕ ↦ (gridStep a b N) ^ (2 * p + 2) := by
  have hcont : Continuous fun x : ℝ ↦ |iteratedDeriv (2 * (p + 1)) f x| :=
    (hf.continuous_iteratedDeriv (2 * (p + 1)) (by norm_cast)).abs
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont.continuousOn
  let B : ℝ := |iteratedDeriv (2 * (p + 1)) f y₀|
  rw [Asymptotics.isBigO_iff]
  refine ⟨(1 / (12 * (2 * Real.pi) ^ (2 * p))) * B * (b - a),
    Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (pow_nonneg (gridStep_nonneg hab N) _)]
  refine (abs_eulerMaclaurinRule_sub_integral_le hab hN hf (fun x hx ↦ hy₀ hx)).trans_eq ?_
  rw [gridStep_apply, div_pow, pow_succ (b - a) (2 * p + 2)]; ring

/-- Candidate Euler--Maclaurin right-hand side with `+ h` outside the sum instead of `- h^{2k}`
inside. -/
noncomputable def paperEulerMaclaurinRHS (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  trapezoidRule f a b N +
    gridStep a b N * ∑ k ∈ Finset.Icc 1 p,
      ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) *
        (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)

/-- Definitional unfolding of `paperEulerMaclaurinRHS`. -/
theorem paperEulerMaclaurinRHS_def (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    paperEulerMaclaurinRHS p f a b N =
      trapezoidRule f a b N +
        gridStep a b N * ∑ k ∈ Finset.Icc 1 p,
          ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) *
            (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) := rfl

/-- Pointwise evaluation of `paperEulerMaclaurinRHS`. -/
@[simp, grind =] theorem paperEulerMaclaurinRHS_apply (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    paperEulerMaclaurinRHS p f a b N =
      trapezoidRule f a b N +
        gridStep a b N * ∑ k ∈ Finset.Icc 1 p,
          ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) *
            (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) := rfl

/-- Erratum 1 exact error witness on `f(x) = x^2` over `[0, 1]` at `p = 1`: for all `0 < N`,
`paperEulerMaclaurinRHS 1 (fun x ↦ x ^ 2) 0 1 N - ∫ x in 0..1, x ^ 2 = 1/(6N^2) + 1/(6N)`. -/
theorem paperEulerMaclaurinRHS_sq_unit_sub_integral {N : ℕ} (hN : 0 < N) :
    paperEulerMaclaurinRHS 1 (fun x ↦ x ^ 2) 0 1 N - ∫ x in (0 : ℝ)..1, x ^ 2 =
      1 / (6 * (N : ℝ) ^ 2) + 1 / (6 * (N : ℝ)) := by
  have hd : ∀ x : ℝ, iteratedDeriv 1 (fun t : ℝ ↦ t ^ 2) x = 2 * x := fun x ↦ by
    rw [iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  rw [paperEulerMaclaurinRHS_apply, trapezoidRule_apply,
    intervalIntegral.compositeTrapezoidal_sq_unit hN.ne', Finset.Icc_self, Finset.sum_singleton,
    gridStep_apply, integral_pow, show 2 * 1 - 1 = 1 by rfl, hd 1, hd 0]
  norm_num [bernoulli_two, Nat.factorial]; ring

/-- Erratum 1 refutation: the error of `paperEulerMaclaurinRHS 1` on `x^2` over `[0, 1]` fails
to be `O(h^4)`. -/
theorem not_paperEulerMaclaurinRHS_sq_unit_isBigO :
    ¬ ((fun N : ℕ ↦ (∫ x in (0 : ℝ)..1, x ^ 2) -
        paperEulerMaclaurinRHS 1 (fun x ↦ x ^ 2) 0 1 N) =O[atTop]
      fun N ↦ (gridStep 0 1 N) ^ 4) := by
  intro hbig
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbig
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hC
  let N : ℕ := max N₀ (max 1 (Nat.ceil (6 * |C|) + 1))
  have hN_pos : 0 < N :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hbound := hN₀ N (le_max_left _ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
    paperEulerMaclaurinRHS_sq_unit_sub_integral hN_pos,
    abs_of_pos (by positivity : 0 < 1 / (6 * (N : ℝ) ^ 2) + 1 / (6 * (N : ℝ))),
    gridStep_apply, sub_zero, abs_of_nonneg (by positivity)] at hbound
  have hC_ge : 1 / (6 * (N : ℝ)) ≤ |C| * (1 / (N : ℝ)) ^ 4 := by
    nlinarith [show (0 : ℝ) < 1 / (6 * (N : ℝ) ^ 2) by positivity,
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : 0 ≤ (1 / (N : ℝ)) ^ 4)]
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hN_pos
  have hmul : 1 / 6 ≤ |C| / (N : ℝ) := by
    have h1 : 1 / 6 ≤ |C| * (1 / (N : ℝ)) ^ 3 :=
      (show (1 / 6 : ℝ) = (N : ℝ) * (1 / (6 * (N : ℝ))) by field_simp [hNR.ne']).trans_le
        ((mul_le_mul_of_nonneg_left hC_ge hNR.le).trans_eq (by field_simp [hNR.ne']))
    have h2 : (1 / (N : ℝ)) ^ 3 ≤ 1 / (N : ℝ) := by
      rw [one_div_pow, one_div, one_div]
      exact inv_anti₀ hNR (by calc (N : ℝ) = (N : ℝ) * 1 * 1 := by ring
        _ ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) := by gcongr
        _ = (N : ℝ) ^ 3 := by ring)
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (abs_nonneg C)).trans_eq (by ring))
  rw [div_le_div_iff₀ (by norm_num) hNR] at hmul
  have hN_gt : 6 * |C| < (N : ℝ) := by
    have hceil : 6 * |C| ≤ (Nat.ceil (6 * |C|) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (6 * |C|) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  linarith

/-- Four-point derivative approximation with parameter `α`:
`α (f(x - 2h) - f(x + 2h)) + (2α + 1/(2h)) (f(x + h) - f(x - h))`. -/
noncomputable def derivApproxAlpha (α : ℝ) (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  α * (f (x - 2 * h) - f (x + 2 * h)) + (2 * α + 1 / (2 * h)) * (f (x + h) - f (x - h))

/-- Definitional unfolding of `derivApproxAlpha`. -/
theorem derivApproxAlpha_def (α : ℝ) (f : ℝ → ℝ) (x h : ℝ) :
    derivApproxAlpha α f x h =
      α * (f (x - 2 * h) - f (x + 2 * h)) + (2 * α + 1 / (2 * h)) * (f (x + h) - f (x - h)) := rfl

/-- Pointwise evaluation of `derivApproxAlpha`. -/
@[simp, grind =] theorem derivApproxAlpha_apply (α : ℝ) (f : ℝ → ℝ) (x h : ℝ) :
    derivApproxAlpha α f x h =
      α * (f (x - 2 * h) - f (x + 2 * h)) + (2 * α + 1 / (2 * h)) * (f (x + h) - f (x - h)) := rfl

/-- One-parameter quadrature family `M²_{α,[a,b],N}(f)` built from `trapezoidRule` and
boundary correction terms. -/
noncomputable def familyM2 (α : ℝ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  trapezoidRule f a b N +
    ((gridStep a b N) ^ 2 / 12) * α *
      (f (gridNode a b N (-2)) - f (gridNode a b N 2) +
        f (gridNode a b N (N + 2)) - f (gridNode a b N (N - 2))) -
    ((gridStep a b N) ^ 2 / 12) * (2 * α + 1 / (2 * gridStep a b N)) *
      (f (gridNode a b N (-1)) - f (gridNode a b N 1) +
        f (gridNode a b N (N + 1)) - f (gridNode a b N (N - 1)))

/-- Definitional unfolding of `familyM2`. -/
theorem familyM2_def (α : ℝ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    familyM2 α f a b N =
      trapezoidRule f a b N +
        ((gridStep a b N) ^ 2 / 12) * α *
          (f (gridNode a b N (-2)) - f (gridNode a b N 2) +
            f (gridNode a b N (N + 2)) - f (gridNode a b N (N - 2))) -
        ((gridStep a b N) ^ 2 / 12) * (2 * α + 1 / (2 * gridStep a b N)) *
          (f (gridNode a b N (-1)) - f (gridNode a b N 1) +
            f (gridNode a b N (N + 1)) - f (gridNode a b N (N - 1))) := rfl

/-- Pointwise evaluation of `familyM2`. -/
@[simp, grind =] theorem familyM2_apply (α : ℝ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    familyM2 α f a b N =
      trapezoidRule f a b N +
        ((gridStep a b N) ^ 2 / 12) * α *
          (f (gridNode a b N (-2)) - f (gridNode a b N 2) +
            f (gridNode a b N (N + 2)) - f (gridNode a b N (N - 2))) -
        ((gridStep a b N) ^ 2 / 12) * (2 * α + 1 / (2 * gridStep a b N)) *
          (f (gridNode a b N (-1)) - f (gridNode a b N 1) +
            f (gridNode a b N (N + 1)) - f (gridNode a b N (N - 1))) := rfl

private lemma taylorWithinEval_univ_sub_symm (f : ℝ → ℝ) (m : ℕ) (x t : ℝ) :
    taylorWithinEval f m Set.univ x (x + t) - taylorWithinEval f m Set.univ x (x - t) =
      2 * ∑ k ∈ Finset.range ((m + 1) / 2),
        (t ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) * iteratedDeriv (2 * k + 1) f x := by
  simp_rw [taylor_within_apply, iteratedDerivWithin_univ, smul_eq_mul, add_sub_cancel_left,
    sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ((j ! : ℝ)⁻¹ * t ^ j * iteratedDeriv j f x -
        (j ! : ℝ)⁻¹ * (-t) ^ j * iteratedDeriv j f x) =
      if Odd j then 2 * ((t ^ j / (j ! : ℝ)) * iteratedDeriv j f x) else 0 := fun j _ ↦ by
    rcases Nat.even_or_odd j with hev | hod
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hev), hev.neg_pow]; ring
    · rw [ite_eq_left hod, hod.neg_pow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]
  refine (Finset.sum_bij (fun k _ ↦ 2 * k + 1)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      rw [Finset.mem_range] at hk; omega), ⟨k, rfl⟩⟩)
    (fun _ _ _ _ heq ↦ by omega)
    (fun j hj ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rcases hj.2 with ⟨k, rfl⟩
      exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
    (fun _ _ ↦ by ring)).symm

private lemma abs_sub_symm_taylor_le {f : ℝ → ℝ} {m : ℕ} {x t M : ℝ}
    (hf : ContDiff ℝ (m + 1) f)
    (hM : ∀ y ∈ Set.Icc (x - |t|) (x + |t|), |iteratedDeriv (m + 1) f y| ≤ M) :
    |(f (x + t) - f (x - t)) - 2 * ∑ k ∈ Finset.range ((m + 1) / 2),
        (t ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) * iteratedDeriv (2 * k + 1) f x| ≤
      2 * M * |t| ^ (m + 1) / ((m + 1)! : ℝ) := by
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (hM x ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩)
  have hsingle : ∀ s : ℝ, |s| ≤ |t| →
      |f (x + s) - taylorWithinEval f m Set.univ x (x + s)| ≤
        M * |t| ^ (m + 1) / ((m + 1)! : ℝ) := fun s hs ↦ by
    by_cases hs0 : s = 0
    · subst hs0; simp only [add_zero, taylorWithinEval_self, sub_self, abs_zero]; positivity
    · have hne : x ≠ x + s := fun h ↦ hs0 (by linarith)
      obtain ⟨x', hx'mem, hx'eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
        (hf.contDiffOn (s := Set.uIcc x (x + s)))
      have hu : taylorWithinEval f m Set.univ x (x + s) =
          taylorWithinEval f m (Set.uIcc x (x + s)) x (x + s) := by
        simp only [taylor_within_apply, iteratedDerivWithin_univ]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        congr 2
        exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
          (hf.of_le (by exact_mod_cast (by omega : j ≤ m + 1)) |>.contDiffAt)
          Set.left_mem_uIcc).symm
      rw [hu, hx'eq, add_sub_cancel_left, abs_div, abs_mul, abs_pow, Nat.abs_cast]
      have hx'Icc : x' ∈ Set.Icc (x - |t|) (x + |t|) := by
        have hs1 : -|t| ≤ s := by linarith [neg_abs_le s, hs]
        have hs2 : s ≤ |t| := (le_abs_self s).trans hs
        exact ⟨(le_min (by linarith [abs_nonneg t]) (by linarith)).trans hx'mem.1.le,
          hx'mem.2.le.trans (max_le (by linarith [abs_nonneg t]) (by linarith))⟩
      have hbd := hM x' hx'Icc
      gcongr
  have h1 := hsingle t le_rfl
  have h2 := hsingle (-t) (by rw [abs_neg])
  rw [show x + -t = x - t by ring] at h2
  rw [show (f (x + t) - f (x - t)) - 2 * ∑ k ∈ Finset.range ((m + 1) / 2),
      (t ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) * iteratedDeriv (2 * k + 1) f x =
      (f (x + t) - taylorWithinEval f m Set.univ x (x + t)) -
        (f (x - t) - taylorWithinEval f m Set.univ x (x - t)) by
    rw [← taylorWithinEval_univ_sub_symm f m x t]; ring]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Quantitative `O(h^2)` error bound for the 4-point derivative approximation
`derivApproxAlpha`. -/
theorem abs_derivApproxAlpha_sub_deriv_le {α : ℝ} {f : ℝ → ℝ} {x h M : ℝ}
    (hh : h ≠ 0) (hf : ContDiff ℝ 3 f)
    (hM : ∀ y ∈ Set.Icc (x - 2 * |h|) (x + 2 * |h|), |iteratedDeriv 3 f y| ≤ M) :
    |derivApproxAlpha α f x h - deriv f x| ≤
      (M / 6) * (16 * |α| * |h| ^ 3 + 2 * |2 * α + 1 / (2 * h)| * |h| ^ 3) := by
  have hb1 := abs_sub_symm_taylor_le (m := 2) (x := x) (t := h) (M := M) hf fun y hy ↦
    hM y ⟨by linarith [hy.1, abs_nonneg h], by linarith [hy.2, abs_nonneg h]⟩
  have hb2 := abs_sub_symm_taylor_le (m := 2) (x := x) (t := 2 * h) (M := M) hf fun y hy ↦ by
    rw [abs_mul, abs_of_pos zero_lt_two] at hy; exact hM y hy
  simp only [show (2 + 1) / 2 = 1 by rfl, Finset.range_one, Finset.sum_singleton, mul_zero,
    zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one] at hb1 hb2
  have hbd2 : |(f (x - 2 * h) - f (x + 2 * h)) + 4 * h * deriv f x| ≤ 16 * M * |h| ^ 3 / 6 := by
    rw [← abs_neg, show -((f (x - 2 * h) - f (x + 2 * h)) + 4 * h * deriv f x) =
      (f (x + 2 * h) - f (x - 2 * h)) - 2 * (2 * h * deriv f x) by ring]
    refine hb2.trans_eq ?_
    rw [abs_mul, abs_of_pos zero_lt_two, mul_pow]; norm_num [Nat.factorial]; ring
  have hbd1 : |(f (x + h) - f (x - h)) - 2 * h * deriv f x| ≤ 2 * M * |h| ^ 3 / 6 := by
    rw [show (f (x + h) - f (x - h)) - 2 * h * deriv f x =
      (f (x + h) - f (x - h)) - 2 * (h * deriv f x) by ring]
    exact hb1.trans_eq (by norm_num [Nat.factorial])
  rw [show derivApproxAlpha α f x h - deriv f x =
      α * ((f (x - 2 * h) - f (x + 2 * h)) + 4 * h * deriv f x) +
      (2 * α + 1 / (2 * h)) * ((f (x + h) - f (x - h)) - 2 * h * deriv f x) by
    rw [derivApproxAlpha_apply]; field_simp [hh]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul_of_nonneg_left hbd2 (abs_nonneg α),
    mul_le_mul_of_nonneg_left hbd1 (abs_nonneg (2 * α + 1 / (2 * h)))]

private lemma derivApproxAlpha_isBigO_aux (α : ℝ → ℝ) (Cα : ℝ)
    (hα : ∀ h ∈ Set.Ioo (-1 : ℝ) 1 \ {0},
      16 * |α h| * |h| ^ 3 + 2 * |2 * α h + 1 / (2 * h)| * |h| ^ 3 ≤ Cα * |h| ^ 2)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) :
    (fun h : ℝ ↦ derivApproxAlpha (α h) f x h - deriv f x) =O[𝓝[≠] 0] fun h ↦ h ^ 2 := by
  have hcont : Continuous fun y : ℝ ↦ |iteratedDeriv 3 f y| :=
    (hf.continuous_iteratedDeriv 3 (by norm_cast)).abs
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : x - 2 ≤ x + 2)) hcont.continuousOn
  let M : ℝ := |iteratedDeriv 3 f y₀|
  rw [Asymptotics.isBigO_iff]
  have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ∈ Set.Ioo (-1 : ℝ) 1 \ {0} :=
    eventually_nhdsWithin_iff.mpr
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1))
        fun h hh hne ↦ ⟨hh, hne⟩)
  refine ⟨(M / 6) * Cα, hev.mono fun h ⟨⟨h1, h2⟩, hne⟩ ↦ ?_⟩
  have hh1 : |h| ≤ 1 := abs_le.mpr ⟨h1.le, h2.le⟩
  have hbd := abs_derivApproxAlpha_sub_deriv_le (α := α h) hne hf fun y hy ↦
    hy₀ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
  calc |derivApproxAlpha (α h) f x h - deriv f x|
      ≤ (M / 6) * (16 * |α h| * |h| ^ 3 + 2 * |2 * α h + 1 / (2 * h)| * |h| ^ 3) := hbd
    _ ≤ (M / 6) * (Cα * |h| ^ 2) := mul_le_mul_of_nonneg_left (hα h ⟨⟨h1, h2⟩, hne⟩)
        (div_nonneg (abs_nonneg _) (by norm_num))
    _ = (M / 6) * Cα * h ^ 2 := by rw [sq_abs]; ring

/-- Second-order convergence `O(h^2)` as `h → 0` (`h ≠ 0`) of `derivApproxAlpha` for fixed `α`. -/
theorem derivApproxAlpha_sub_deriv_isBigO (α : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) :
    (fun h : ℝ ↦ derivApproxAlpha α f x h - deriv f x) =O[𝓝[≠] 0] fun h ↦ h ^ 2 := by
  refine derivApproxAlpha_isBigO_aux (fun _ ↦ α) (20 * |α| + 1) (fun h ⟨⟨h1, h2⟩, hne⟩ ↦ ?_) hf x
  have hh1 : |h| ≤ 1 := abs_le.mpr ⟨h1.le, h2.le⟩
  have habs : |h| ≠ 0 := abs_ne_zero.mpr hne
  have htri : |2 * α + 1 / (2 * h)| * |h| ^ 3 ≤ (2 * |α| + 1 / 2) * |h| ^ 2 := by
    have htri0 : |2 * α + 1 / (2 * h)| ≤ 2 * |α| + 1 / (2 * |h|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), one_div, abs_inv, abs_mul,
        abs_of_pos (zero_lt_two : (0 : ℝ) < 2), one_div]
    have hmul := mul_le_mul_of_nonneg_right htri0 (pow_nonneg (abs_nonneg h) 3)
    have hsimp : (2 * |α| + 1 / (2 * |h|)) * |h| ^ 3 = (2 * |α| * |h| + 1 / 2) * |h| ^ 2 := by
      field_simp [habs]
    have hle1 : 2 * |α| * |h| + 1 / 2 ≤ 2 * |α| + 1 / 2 := by nlinarith [abs_nonneg α]
    exact hmul.trans (hsimp ▸ mul_le_mul_of_nonneg_right hle1 (sq_nonneg _))
  have hpow3 : |h| ^ 3 ≤ |h| ^ 2 := by rw [pow_succ]; nlinarith [sq_nonneg |h|]
  nlinarith [mul_le_mul_of_nonneg_left hpow3 (by positivity : 0 ≤ 16 * |α|)]

/-- Second-order convergence `O(h^2)` as `h → 0` (`h ≠ 0`) for scaling `α(h) = c / h`. -/
theorem derivApproxAlpha_div_sub_deriv_isBigO (c : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) :
    (fun h : ℝ ↦ derivApproxAlpha (c / h) f x h - deriv f x) =O[𝓝[≠] 0] fun h ↦ h ^ 2 := by
  refine derivApproxAlpha_isBigO_aux (fun h ↦ c / h) (16 * |c| + 2 * |2 * c + 1 / 2|)
    (fun h ⟨_, hne⟩ ↦ ?_) hf x
  have habs : |h| ≠ 0 := abs_ne_zero.mpr hne
  rw [abs_div, show 2 * (c / h) + 1 / (2 * h) = (2 * c + 1 / 2) / h by ring, abs_div]
  have h1 : 16 * (|c| / |h|) * |h| ^ 3 + 2 * (|2 * c + 1 / 2| / |h|) * |h| ^ 3 =
      (16 * |c| + 2 * |2 * c + 1 / 2|) * |h| ^ 2 := by field_simp [habs]
  exact h1.le

/-- Representation of `familyM2 α f a b N` as `trapezoidRule - (h^2/12) (D_α f(b) - D_α f(a))`
for `0 < N`. -/
theorem familyM2_eq_eulerMaclaurin_derivApprox (α : ℝ) (f : ℝ → ℝ) (a b : ℝ) {N : ℕ}
    (hN : 0 < N) :
    familyM2 α f a b N =
      trapezoidRule f a b N -
        ((gridStep a b N) ^ 2 / 12) *
          (derivApproxAlpha α f b (gridStep a b N) - derivApproxAlpha α f a (gridStep a b N)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN1 : gridNode a b N ((N : ℤ) + 1) = b + gridStep a b N := by
    simp only [gridNode_apply, gridStep_apply, Int.cast_add, Int.cast_natCast, Int.cast_one]
    field_simp [hN0]; ring
  have hNm1 : gridNode a b N ((N : ℤ) - 1) = b - gridStep a b N := by
    simp only [gridNode_apply, gridStep_apply, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    field_simp [hN0]; ring
  have hN2 : gridNode a b N ((N : ℤ) + 2) = b + 2 * gridStep a b N := by
    simp only [gridNode_apply, gridStep_apply, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
    field_simp [hN0]; ring
  have hNm2 : gridNode a b N ((N : ℤ) - 2) = b - 2 * gridStep a b N := by
    simp only [gridNode_apply, gridStep_apply, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    field_simp [hN0]; ring
  have h1 : gridNode a b N 1 = a + gridStep a b N := by simp [gridNode_apply]
  have hm1 : gridNode a b N (-1) = a - gridStep a b N := by simp [gridNode_apply]; ring
  have h2 : gridNode a b N 2 = a + 2 * gridStep a b N := by simp [gridNode_apply]
  have hm2 : gridNode a b N (-2) = a - 2 * gridStep a b N := by simp [gridNode_apply]; ring
  rw [familyM2_apply, derivApproxAlpha_apply, derivApproxAlpha_apply,
    hN1, hNm1, hN2, hNm2, h1, hm1, h2, hm2]
  ring

/-- Specialization of `familyM2` at `α = -1 / (32 * h)` recovers `compositeBSplineRule 2`. -/
theorem familyM2_neg_one_div_32_eq (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) {N : ℕ} (hN : 0 < N) :
    familyM2 (-1 / (32 * gridStep a b N)) f a b N = compositeBSplineRule 2 f a b N := by
  have hh : gridStep a b N ≠ 0 := by
    rw [gridStep_apply]; exact div_ne_zero (sub_ne_zero.mpr hab.symm) (Nat.cast_ne_zero.mpr hN.ne')
  rw [familyM2_apply, compositeBSplineRule_p2_eq]; field_simp [hh]; ring

/-- Specialization of `familyM2` at `α = -1 / (12 * h)` recovers `compositeBSplineRule 3`. -/
theorem familyM2_neg_one_div_12_eq (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) {N : ℕ} (hN : 0 < N) :
    familyM2 (-1 / (12 * gridStep a b N)) f a b N = compositeBSplineRule 3 f a b N := by
  have hh : gridStep a b N ≠ 0 := by
    rw [gridStep_apply]; exact div_ne_zero (sub_ne_zero.mpr hab.symm) (Nat.cast_ne_zero.mpr hN.ne')
  rw [familyM2_apply, compositeBSplineRule_p3_eq]; field_simp [hh]; ring

private lemma familyM2_sub_integral_isBigO_gen {a b : ℝ} (α : ℕ → ℝ) (Cα : ℝ)
    (hα : ∀ N : ℕ, 1 ≤ N → gridStep a b N ≠ 0 →
      |α N| * |gridStep a b N| + |2 * α N + 1 / (2 * gridStep a b N)| * |gridStep a b N| ≤ Cα)
    {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContDiff ℝ 4 f) :
    (fun N : ℕ ↦ (∫ x in a..b, f x) - familyM2 (α N) f a b N) =O[atTop]
      fun N : ℕ ↦ (gridStep a b N) ^ 4 := by
  have hf4 : ContDiff ℝ (2 * (1 + 1)) f := by convert hf; norm_num
  have h1 := eulerMaclaurinRule_sub_integral_isBigO (p := 1) hab hf4
  have hcont3 : Continuous fun y : ℝ ↦ |iteratedDeriv 3 f y| :=
    ((hf.of_le (by norm_cast)).continuous_iteratedDeriv 3 (by norm_cast)).abs
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨a, by linarith, by linarith⟩ : (Set.Icc (a - 2 * (b - a)) (b + 2 * (b - a))).Nonempty)
    hcont3.continuousOn
  let M₃ : ℝ := |iteratedDeriv 3 f y₀|
  have hdiff : (fun N : ℕ ↦ eulerMaclaurinRule 1 f a b N - familyM2 (α N) f a b N) =O[atTop]
      fun N : ℕ ↦ (gridStep a b N) ^ 4 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(M₃ / 36) * (16 * Cα), Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (gridStep_nonneg hab N) _)]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [eulerMaclaurinRule_apply, familyM2_apply, gridStep_apply]
    · have hh_pos : 0 < gridStep a b N := gridStep_pos hlt hN
      have hh_le : gridStep a b N ≤ b - a :=
        (gridStep_apply a b N) ▸ div_le_self (sub_nonneg.mpr hab) (by exact_mod_cast hN)
      have hM_end : ∀ x ∈ ({a, b} : Set ℝ), ∀ y ∈ Set.Icc (x - 2 * |gridStep a b N|)
          (x + 2 * |gridStep a b N|), |iteratedDeriv 3 f y| ≤ M₃ := fun x hx y hy ↦ by
        rw [abs_of_pos hh_pos] at hy
        rcases hx with rfl | rfl <;> exact hy₀ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hbd_a := abs_derivApproxAlpha_sub_deriv_le (α := α N) hh_pos.ne'
        (hf.of_le (by norm_cast)) (hM_end a (by simp))
      have hbd_b := abs_derivApproxAlpha_sub_deriv_le (α := α N) hh_pos.ne'
        (hf.of_le (by norm_cast)) (hM_end b (by simp))
      have hstep_b : 16 * |α N| * |gridStep a b N| ^ 3 +
          2 * |2 * α N + 1 / (2 * gridStep a b N)| * |gridStep a b N| ^ 3 ≤
          16 * Cα * (gridStep a b N) ^ 2 := by
        have hC := hα N hN hh_pos.ne'
        rw [abs_of_pos hh_pos] at hC ⊢
        calc 16 * |α N| * (gridStep a b N) ^ 3 +
              2 * |2 * α N + 1 / (2 * gridStep a b N)| * (gridStep a b N) ^ 3
            = (16 * (|α N| * gridStep a b N) +
                2 * (|2 * α N + 1 / (2 * gridStep a b N)| * gridStep a b N)) *
                (gridStep a b N) ^ 2 := by ring
          _ ≤ (16 * (|α N| * gridStep a b N +
                |2 * α N + 1 / (2 * gridStep a b N)| * gridStep a b N)) *
                (gridStep a b N) ^ 2 := by
              gcongr
              linarith [mul_nonneg (abs_nonneg (2 * α N + 1 / (2 * gridStep a b N))) hh_pos.le]
          _ ≤ 16 * Cα * (gridStep a b N) ^ 2 := by gcongr
      have hem1 : eulerMaclaurinRule 1 f a b N =
          trapezoidRule f a b N - ((gridStep a b N) ^ 2 / 12) * (deriv f b - deriv f a) := by
        rw [eulerMaclaurinRule_apply, Finset.Icc_self, Finset.sum_singleton,
          show 2 * 1 - 1 = 1 by rfl, show 2 * 1 = 2 by rfl, iteratedDeriv_one, bernoulli_two,
          Nat.factorial_two, Nat.cast_ofNat]; ring
      rw [hem1, familyM2_eq_eulerMaclaurin_derivApprox (α N) f a b hN,
        show trapezoidRule f a b N - ((gridStep a b N) ^ 2 / 12) * (deriv f b - deriv f a) -
            (trapezoidRule f a b N - ((gridStep a b N) ^ 2 / 12) *
              (derivApproxAlpha (α N) f b (gridStep a b N) -
                derivApproxAlpha (α N) f a (gridStep a b N))) =
          ((gridStep a b N) ^ 2 / 12) *
            ((derivApproxAlpha (α N) f b (gridStep a b N) - deriv f b) -
              (derivApproxAlpha (α N) f a (gridStep a b N) - deriv f a)) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ (gridStep a b N) ^ 2 / 12)]
      have hM₃_nn : 0 ≤ M₃ := abs_nonneg _
      have htri := (abs_sub _ _).trans (add_le_add hbd_b hbd_a)
      have htri2 : |derivApproxAlpha (α N) f b (gridStep a b N) - deriv f b -
          (derivApproxAlpha (α N) f a (gridStep a b N) - deriv f a)| ≤
          (M₃ / 3) * (16 * Cα * (gridStep a b N) ^ 2) := by nlinarith
      calc ((gridStep a b N) ^ 2 / 12) *
            |derivApproxAlpha (α N) f b (gridStep a b N) - deriv f b -
              (derivApproxAlpha (α N) f a (gridStep a b N) - deriv f a)|
          ≤ ((gridStep a b N) ^ 2 / 12) * ((M₃ / 3) * (16 * Cα * (gridStep a b N) ^ 2)) := by
            gcongr
        _ = (M₃ / 36) * (16 * Cα) * (gridStep a b N) ^ 4 := by ring
  exact (h1.add hdiff).congr_left fun N ↦ by ring

/-- Fourth-order convergence `O(h^4)` of `familyM2 α` for constant `α : ℝ`. -/
theorem familyM2_sub_integral_isBigO (α : ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContDiff ℝ 4 f) :
    (fun N : ℕ ↦ (∫ x in a..b, f x) - familyM2 α f a b N) =O[atTop]
      fun N : ℕ ↦ (gridStep a b N) ^ 4 := by
  refine familyM2_sub_integral_isBigO_gen (fun _ ↦ α) (3 * |α| * |b - a| + 1 / 2)
    (fun N hN hh ↦ ?_) hab hf
  have hh_le : |gridStep a b N| ≤ |b - a| := by
    rw [gridStep_apply, abs_div, Nat.abs_cast]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast hN)
  have h1 := mul_le_mul_of_nonneg_right (abs_add_le (2 * α) (1 / (2 * gridStep a b N)))
    (abs_nonneg (gridStep a b N))
  have hinv : (2 * |gridStep a b N|)⁻¹ * |gridStep a b N| = 2⁻¹ := by
    have habs : |gridStep a b N| ≠ 0 := abs_ne_zero.mpr hh; field_simp [habs]
  simp only [one_div] at h1 ⊢
  rw [add_mul, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_inv, abs_mul,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2), mul_assoc, hinv] at h1
  nlinarith [abs_nonneg α]

/-- Fourth-order convergence `O(h^4)` of `familyM2 (c / gridStep a b N)` for scaling `c / h`. -/
theorem familyM2_div_sub_integral_isBigO (c : ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContDiff ℝ 4 f) :
    (fun N : ℕ ↦ (∫ x in a..b, f x) - familyM2 (c / gridStep a b N) f a b N) =O[atTop]
      fun N : ℕ ↦ (gridStep a b N) ^ 4 := by
  refine familyM2_sub_integral_isBigO_gen (fun N ↦ c / gridStep a b N)
    (|c| + |2 * c + 1 / 2|) (fun N _ hh ↦ ?_) hab hf
  have habs : |gridStep a b N| ≠ 0 := abs_ne_zero.mpr hh
  rw [abs_div, show 2 * (c / gridStep a b N) + 1 / (2 * gridStep a b N) =
    (2 * c + 1 / 2) / gridStep a b N by ring, abs_div]
  field_simp [habs]; rfl

/-! ### 2. General Euler--Maclaurin Expansion of `compositeBSplineRule` -/

/-- Exact Euler--Maclaurin coefficient `c^{EM}_{p, k}` at order `2k` for
`compositeBSplineRule p`. -/
noncomputable def bSplineEMCoeff (p k : ℕ) : ℝ :=
  (_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) +
    2 * ∑ i ∈ Finset.Icc 1 (2 * ((p / 2 : ℕ) : ℤ)),
      bIntCumSum p (-i) * (i : ℝ) ^ (2 * k - 1) / ((2 * k - 1)! : ℝ)

/-- Definitional unfolding of `bSplineEMCoeff`. -/
theorem bSplineEMCoeff_def (p k : ℕ) :
    bSplineEMCoeff p k =
      (_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) +
        2 * ∑ i ∈ Finset.Icc 1 (2 * ((p / 2 : ℕ) : ℤ)),
          bIntCumSum p (-i) * (i : ℝ) ^ (2 * k - 1) / ((2 * k - 1)! : ℝ) := rfl

/-- Pointwise evaluation of `bSplineEMCoeff`. -/
@[simp, grind =] theorem bSplineEMCoeff_apply (p k : ℕ) :
    bSplineEMCoeff p k =
      (_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) +
        2 * ∑ i ∈ Finset.Icc 1 (2 * ((p / 2 : ℕ) : ℤ)),
          bIntCumSum p (-i) * (i : ℝ) ^ (2 * k - 1) / ((2 * k - 1)! : ℝ) := rfl

/-- Quantitative Euler--Maclaurin remainder bound for `compositeBSplineRule p` at arbitrary
order `R ≥ 1` whenever `f ∈ C^{2R}(ℝ)`. -/
theorem abs_compositeBSplineRule_eulerMaclaurin_sub_le {p R : ℕ} {f : ℝ → ℝ}
    {a b B0 B_env : ℝ} {N : ℕ} (hab : a ≤ b) (hN : 0 < N) (hR : 1 ≤ R)
    (hf : ContDiff ℝ (2 * R) f)
    (hB0 : ∀ x ∈ Set.Icc a b, |iteratedDeriv (2 * R) f x| ≤ B0)
    (hB_env : ∀ y ∈ Set.Icc (a - 2 * ((p / 2 : ℕ) : ℝ) * gridStep a b N)
        (b + 2 * ((p / 2 : ℕ) : ℝ) * gridStep a b N), |iteratedDeriv (2 * R) f y| ≤ B_env) :
    |(compositeBSplineRule p f a b N - ∫ x in a..b, f x) -
        ∑ k ∈ Finset.Icc 1 R, bSplineEMCoeff p k * (gridStep a b N) ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)| ≤
      (1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) * B0 * (b - a) * (gridStep a b N) ^ (2 * R) +
        (4 * (gridStep a b N) ^ (2 * R + 1) / ((2 * R)! : ℝ)) * B_env *
          ∑ i ∈ Finset.Icc 1 (2 * ((p / 2 : ℕ) : ℤ)), |bIntCumSum p (-i)| * (i : ℝ) ^ (2 * R) := by
  set h : ℝ := gridStep a b N
  have hh_nn : 0 ≤ h := gridStep_nonneg hab N
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have htrap := Quadrature.abs_compositeTrapezoidal_eulerMaclaurin_sub_le hab hN hR hf hB0
  rw [← trapezoidRule_apply, show (1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) * B0 *
      (b - a) ^ (2 * R + 1) / (N : ℝ) ^ (2 * R) =
      (1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) * B0 * (b - a) * h ^ (2 * R) by
    rw [show h = (b - a) / N from gridStep_apply a b N, div_pow, pow_succ (b - a) (2 * R)]; ring]
    at htrap
  let K : ℤ := ((p / 2 : ℕ) : ℤ)
  have hcorr_bound : ∀ i ∈ Finset.Icc 1 (2 * K),
      |(f (gridNode a b N (-i)) - f (gridNode a b N i) +
          f (gridNode a b N ((N : ℤ) + i)) - f (gridNode a b N ((N : ℤ) - i))) -
        2 * ∑ k ∈ Finset.Icc 1 R,
          (((i : ℝ) * h) ^ (2 * k - 1) / ((2 * k - 1)! : ℝ)) *
            (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)| ≤
        4 * B_env * ((i : ℝ) * h) ^ (2 * R) / ((2 * R)! : ℝ) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ i)
    have hi_le : (i : ℝ) ≤ 2 * ((p / 2 : ℕ) : ℝ) :=
      (Int.cast_le.mpr (hi.2 : i ≤ 2 * ((p / 2 : ℕ) : ℤ))).trans_eq (by push_cast; rfl)
    have hih_nn : 0 ≤ (i : ℝ) * h := mul_nonneg hi_nn hh_nn
    have hih_le : (i : ℝ) * h ≤ 2 * ((p / 2 : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right hi_le hh_nn
    have hf2R : ContDiff ℝ (↑(2 * R - 1) + 1) f := by
      have hcast : (↑(2 * R - 1) + 1 : WithTop ℕ∞) = (2 * R : ℕ) := by norm_cast; omega
      rwa [hcast]
    have hMend : ∀ x ∈ ({a, b} : Set ℝ), ∀ y ∈ Set.Icc (x - |(i : ℝ) * h|) (x + |(i : ℝ) * h|),
        |iteratedDeriv (2 * R - 1 + 1) f y| ≤ B_env := fun x hx y hy ↦ by
      rw [abs_of_nonneg hih_nn] at hy
      rw [show 2 * R - 1 + 1 = 2 * R by omega]
      rcases hx with rfl | rfl <;> exact hB_env y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hfa := abs_sub_symm_taylor_le (m := 2 * R - 1) (t := (i : ℝ) * h) hf2R (hMend a (by simp))
    have hfb := abs_sub_symm_taylor_le (m := 2 * R - 1) (t := (i : ℝ) * h) hf2R (hMend b (by simp))
    have hbij : ∀ x : ℝ, (∑ k ∈ Finset.range ((2 * R - 1 + 1) / 2),
        (((i : ℝ) * h) ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) * iteratedDeriv (2 * k + 1) f x) =
        ∑ k ∈ Finset.Icc 1 R, (((i : ℝ) * h) ^ (2 * k - 1) / ((2 * k - 1)! : ℝ)) *
          iteratedDeriv (2 * k - 1) f x := fun x ↦ by
      rw [show (2 * R - 1 + 1) / 2 = R by omega]
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ heq ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
          by rw [Finset.mem_Icc] at hk; omega⟩)
        (fun k _ ↦ by simp only [show 2 * (k + 1) - 1 = 2 * k + 1 by omega])
    rw [hbij a] at hfa; rw [hbij b] at hfb
    have hnodes : f (gridNode a b N (-i)) - f (gridNode a b N i) +
        f (gridNode a b N ((N : ℤ) + i)) - f (gridNode a b N ((N : ℤ) - i)) =
        (f (b + (i : ℝ) * h) - f (b - (i : ℝ) * h)) -
          (f (a + (i : ℝ) * h) - f (a - (i : ℝ) * h)) := by
      have hm : gridNode a b N (-i) = a - (i : ℝ) * h := by simp [gridNode_apply, h]; ring
      have hp : gridNode a b N i = a + (i : ℝ) * h := by simp [gridNode_apply, h]
      have hNp : gridNode a b N ((N : ℤ) + i) = b + (i : ℝ) * h := by
        simp only [gridNode_apply, h, gridStep_apply, Int.cast_add, Int.cast_natCast]
        field_simp [hN0]; ring
      have hNm : gridNode a b N ((N : ℤ) - i) = b - (i : ℝ) * h := by
        simp only [gridNode_apply, h, gridStep_apply, Int.cast_sub, Int.cast_natCast]
        field_simp [hN0]; ring
      rw [hm, hp, hNp, hNm]; ring
    rw [hnodes, show (f (b + (i : ℝ) * h) - f (b - (i : ℝ) * h)) -
        (f (a + (i : ℝ) * h) - f (a - (i : ℝ) * h)) -
        2 * ∑ k ∈ Finset.Icc 1 R, (((i : ℝ) * h) ^ (2 * k - 1) / ((2 * k - 1)! : ℝ)) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) =
        ((f (b + (i : ℝ) * h) - f (b - (i : ℝ) * h)) -
          2 * ∑ k ∈ Finset.Icc 1 R, (((i : ℝ) * h) ^ (2 * k - 1) / ((2 * k - 1)! : ℝ)) *
            iteratedDeriv (2 * k - 1) f b) -
        ((f (a + (i : ℝ) * h) - f (a - (i : ℝ) * h)) -
          2 * ∑ k ∈ Finset.Icc 1 R, (((i : ℝ) * h) ^ (2 * k - 1) / ((2 * k - 1)! : ℝ)) *
            iteratedDeriv (2 * k - 1) f a) by simp_rw [mul_sub, Finset.sum_sub_distrib]; ring]
    rw [show 2 * R - 1 + 1 = 2 * R by omega, abs_of_nonneg hih_nn] at hfa hfb
    calc _ ≤ _ + _ := abs_sub _ _
      _ ≤ 2 * B_env * ((i : ℝ) * h) ^ (2 * R) / ((2 * R)! : ℝ) +
          2 * B_env * ((i : ℝ) * h) ^ (2 * R) / ((2 * R)! : ℝ) := add_le_add hfb hfa
      _ = 4 * B_env * ((i : ℝ) * h) ^ (2 * R) / ((2 * R)! : ℝ) := by ring
  have hpoly_swap : h * ∑ i ∈ Finset.Icc 1 (2 * K), bIntCumSum p (-i) * (2 * ∑ k ∈ Finset.Icc 1 R,
      (((i : ℝ) * h) ^ (2 * k - 1) / ((2 * k - 1)! : ℝ)) *
        (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)) =
      ∑ k ∈ Finset.Icc 1 R,
        (2 * ∑ i ∈ Finset.Icc 1 (2 * K),
          bIntCumSum p (-i) * (i : ℝ) ^ (2 * k - 1) / ((2 * k - 1)! : ℝ)) *
        h ^ (2 * k) * (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) := by
    rw [Finset.mul_sum]
    have hinner : ∀ i ∈ Finset.Icc 1 (2 * K), h * (bIntCumSum p (-i) * (2 * ∑ k ∈ Finset.Icc 1 R,
        (((i : ℝ) * h) ^ (2 * k - 1) / ((2 * k - 1)! : ℝ)) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a))) =
        ∑ k ∈ Finset.Icc 1 R,
          (2 * (bIntCumSum p (-i) * (i : ℝ) ^ (2 * k - 1) / ((2 * k - 1)! : ℝ)) * h ^ (2 * k) *
            (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)) := fun i _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hpow : h * h ^ (2 * k - 1) = h ^ (2 * k) := by
        rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
      rw [mul_pow, ← hpow]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
  let remCorr : ℝ := h * ∑ i ∈ Finset.Icc 1 (2 * K), bIntCumSum p (-i) *
    ((f (gridNode a b N (-i)) - f (gridNode a b N i) +
      f (gridNode a b N ((N : ℤ) + i)) - f (gridNode a b N ((N : ℤ) - i))) -
      2 * ∑ k ∈ Finset.Icc 1 R, (((i : ℝ) * h) ^ (2 * k - 1) / ((2 * k - 1)! : ℝ)) *
        (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a))
  have hdecomp : (compositeBSplineRule p f a b N - ∫ x in a..b, f x) -
      ∑ k ∈ Finset.Icc 1 R, bSplineEMCoeff p k * h ^ (2 * k) *
        (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) =
      ((trapezoidRule f a b N - ∫ x in a..b, f x) -
        ∑ k ∈ Finset.Icc 1 R, ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * h ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)) + remCorr := by
    rw [compositeBSplineRule_apply]
    simp_rw [bSplineEMCoeff_apply, add_mul, Finset.sum_add_distrib]
    rw [← hpoly_swap]
    have hrem_split : remCorr =
        h * ∑ x ∈ Finset.Icc 1 (2 * K), bIntCumSum p (-x) * (f (gridNode a b N (-x)) -
          f (gridNode a b N x) + f (gridNode a b N (↑N + x)) - f (gridNode a b N (↑N - x))) -
        h * ∑ x ∈ Finset.Icc 1 (2 * K), bIntCumSum p (-x) * (2 * ∑ k ∈ Finset.Icc 1 R,
          ((x : ℝ) * h) ^ (2 * k - 1) / ((2 * k - 1)! : ℝ) *
            (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)) := by
      simp only [remCorr, mul_sub, Finset.sum_sub_distrib]
    rw [hrem_split, show K = ((p / 2 : ℕ) : ℤ) from rfl, show h = gridStep a b N from rfl]
    ring
  have hrem_bd : |remCorr| ≤ (4 * h ^ (2 * R + 1) / ((2 * R)! : ℝ)) * B_env *
      ∑ i ∈ Finset.Icc 1 (2 * K), |bIntCumSum p (-i)| * (i : ℝ) ^ (2 * R) := by
    rw [show remCorr = h * _ from rfl, abs_mul, abs_of_nonneg hh_nn]
    calc h * |∑ i ∈ Finset.Icc 1 (2 * K), _|
        ≤ h * ∑ i ∈ Finset.Icc 1 (2 * K), |bIntCumSum p (-i) * _| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh_nn
      _ ≤ h * ∑ i ∈ Finset.Icc 1 (2 * K),
            |bIntCumSum p (-i)| * (4 * B_env * ((i : ℝ) * h) ^ (2 * R) / ((2 * R)! : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦
            (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hcorr_bound i hi) (abs_nonneg _)))
            hh_nn
      _ = (4 * h ^ (2 * R + 1) / ((2 * R)! : ℝ)) * B_env *
            ∑ i ∈ Finset.Icc 1 (2 * K), |bIntCumSum p (-i)| * (i : ℝ) ^ (2 * R) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, pow_succ h (2 * R)]; ring
  rw [hdecomp]
  exact (abs_add_le _ _).trans (add_le_add (by simpa only [← gridStep_apply] using htrap) hrem_bd)

/-- Vanishing of the Euler--Maclaurin coefficients `bSplineEMCoeff p k = 0` for
`1 ≤ k ≤ ⌊p / 2⌋`. -/
theorem bSplineEMCoeff_eq_zero : ∀ {p k : ℕ}, 1 ≤ k → k ≤ p / 2 → bSplineEMCoeff p k = 0 := by
  intro p k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 hk2
    let f : ℝ → ℝ := fun x ↦ x ^ (2 * k)
    have hP_deg : (Polynomial.X ^ (2 * k) : ℝ[X]).natDegree ≤ 2 * (p / 2) + 1 := by
      simp only [Polynomial.natDegree_X_pow]; omega
    have hexact : compositeBSplineRule p f 0 1 1 = ∫ x in (0 : ℝ)..1, f x := by
      simpa only [f, Polynomial.eval_pow, Polynomial.eval_X] using
        compositeBSplineRule_poly_eq_of_le p hP_deg 0 1 Nat.zero_lt_one
    have hzero_deriv : ∀ y : ℝ, iteratedDeriv (2 * (k + 1)) f y = 0 := fun y ↦ by
      simp only [f, iteratedDeriv_pow]
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]
    have hf : ContDiff ℝ (2 * (k + 1)) f := by fun_prop
    have hbd := abs_compositeBSplineRule_eulerMaclaurin_sub_le (p := p) (R := k + 1)
      zero_le_one Nat.zero_lt_one (Nat.succ_pos k) hf
      (fun x _ ↦ by rw [hzero_deriv, abs_zero]) (fun y _ ↦ by rw [hzero_deriv, abs_zero])
    simp only [mul_zero, zero_mul, add_zero] at hbd
    rw [hexact, sub_self, zero_sub, abs_neg, abs_nonpos_iff, gridStep_one, sub_zero] at hbd
    have hsum : ∑ j ∈ Finset.Icc 1 (k + 1), bSplineEMCoeff p j * (1 : ℝ) ^ (2 * j) *
        (iteratedDeriv (2 * j - 1) f 1 - iteratedDeriv (2 * j - 1) f 0) =
        bSplineEMCoeff p k * ((2 * k).descFactorial (2 * k - 1) : ℝ) := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
      have htop :
          iteratedDeriv (2 * (k + 1) - 1) f 1 - iteratedDeriv (2 * (k + 1) - 1) f 0 = 0 := by
        simp only [f, iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega :
          2 * k < 2 * (k + 1) - 1), Nat.cast_zero, zero_mul, sub_self]
      rw [htop, mul_zero, add_zero,
        show Finset.Icc 1 k = Finset.Icc 1 ((k - 1) + 1) by congr 1; omega,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ k - 1 + 1)]
      have hlt : ∑ j ∈ Finset.Icc 1 (k - 1), bSplineEMCoeff p j * (1 : ℝ) ^ (2 * j) *
          (iteratedDeriv (2 * j - 1) f 1 - iteratedDeriv (2 * j - 1) f 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_Icc] at hj; rw [ih j (by omega) hj.1 (by omega), zero_mul, zero_mul]
      rw [hlt, zero_add, show k - 1 + 1 = k by omega, one_pow, mul_one]
      congr 1
      simp only [f, iteratedDeriv_pow, show 2 * k - (2 * k - 1) = 1 by omega,
        one_pow, mul_one, zero_pow Nat.one_ne_zero, mul_zero, sub_zero]
    rw [hsum, mul_eq_zero] at hbd
    rcases hbd with h | h
    · exact h
    · exfalso
      have hpos : (0 : ℝ) < ((2 * k).descFactorial (2 * k - 1) : ℝ) := by
        exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 2 * k - 1 ≤ 2 * k)
      linarith

private lemma bernoulli_four_eq : _root_.bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]

private lemma bernoulli_six_eq : _root_.bernoulli 6 = 1 / 42 := by
  have h := _root_.sum_bernoulli 7
  rw [show Finset.range 7 = {0, 1, 2, 3, 4, 5, 6} by decide,
    show (if (7 : ℕ) = 1 then (1 : ℚ) else 0) = 0 by decide] at h
  norm_num [Finset.sum_insert, Finset.sum_singleton, _root_.bernoulli_zero, _root_.bernoulli_one,
    bernoulli_two, bernoulli_four_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide), Nat.choose] at h
  linarith

private lemma bernoulli_eight_eq : _root_.bernoulli 8 = -1 / 30 := by
  have h := _root_.sum_bernoulli 9
  rw [show Finset.range 9 = {0, 1, 2, 3, 4, 5, 6, 7, 8} by decide,
    show (if (9 : ℕ) = 1 then (1 : ℚ) else 0) = 0 by decide] at h
  norm_num [Finset.sum_insert, Finset.sum_singleton, _root_.bernoulli_zero, _root_.bernoulli_one,
    bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide), Nat.choose] at h
  linarith

/-- Exact rational Euler--Maclaurin coefficients `bSplineEMCoeff p k` for
degrees `p = 1, ..., 7`. -/
theorem bSplineEMCoeff_table :
    bSplineEMCoeff 1 1 = 1 / 12 ∧
      (bSplineEMCoeff 2 1 = 0 ∧ bSplineEMCoeff 2 2 = -59 / 2880) ∧
      (bSplineEMCoeff 3 1 = 0 ∧ bSplineEMCoeff 3 2 = -7 / 240) ∧
      (bSplineEMCoeff 4 1 = 0 ∧ bSplineEMCoeff 4 2 = 0 ∧ bSplineEMCoeff 4 3 = 3943 / 483840) ∧
      (bSplineEMCoeff 5 1 = 0 ∧ bSplineEMCoeff 5 2 = 0 ∧ bSplineEMCoeff 5 3 = 139 / 12096) ∧
      (bSplineEMCoeff 6 1 = 0 ∧ bSplineEMCoeff 6 2 = 0 ∧ bSplineEMCoeff 6 3 = 0 ∧
        bSplineEMCoeff 6 4 = -806741 / 232243200) ∧
      (bSplineEMCoeff 7 1 = 0 ∧ bSplineEMCoeff 7 2 = 0 ∧ bSplineEMCoeff 7 3 = 0 ∧
        bSplineEMCoeff 7 4 = -2473 / 518400) := by
  rcases bIntCumSum_table_deg1_to_3 with ⟨_, h21, h22, h31, h32⟩
  rcases bIntCumSum_table_deg4 with ⟨_, h41, h42, h43, h44⟩
  rcases bIntCumSum_table_deg5 with ⟨_, h51, h52, h53, h54⟩
  rcases bIntCumSum_table_deg6 with ⟨_, h61, h62, h63, h64, h65, h66⟩
  rcases bIntCumSum_table_deg7 with ⟨_, h71, h72, h73, h74, h75, h76⟩
  refine ⟨?_, ⟨bSplineEMCoeff_eq_zero le_rfl (by omega), ?_⟩,
    ⟨bSplineEMCoeff_eq_zero le_rfl (by omega), ?_⟩,
    ⟨bSplineEMCoeff_eq_zero le_rfl (by omega), bSplineEMCoeff_eq_zero (by omega) (by omega), ?_⟩,
    ⟨bSplineEMCoeff_eq_zero le_rfl (by omega), bSplineEMCoeff_eq_zero (by omega) (by omega), ?_⟩,
    ⟨bSplineEMCoeff_eq_zero le_rfl (by omega), bSplineEMCoeff_eq_zero (by omega) (by omega),
      bSplineEMCoeff_eq_zero (by omega) (by omega), ?_⟩,
    ⟨bSplineEMCoeff_eq_zero le_rfl (by omega), bSplineEMCoeff_eq_zero (by omega) (by omega),
      bSplineEMCoeff_eq_zero (by omega) (by omega), ?_⟩⟩
  · rw [bSplineEMCoeff_apply, show Finset.Icc 1 (2 * ((1 / 2 : ℕ) : ℤ)) = ∅ by decide,
      Finset.sum_empty, bernoulli_two]; norm_num [Nat.factorial]
  · rw [bSplineEMCoeff_apply, show Finset.Icc 1 (2 * ((2 / 2 : ℕ) : ℤ)) = {1, 2} by decide,
      Finset.sum_pair (by decide), show (-((1 : ℤ)) : ℤ) = -1 by rfl,
      show (-((2 : ℤ)) : ℤ) = -2 by rfl, h21, h22, bernoulli_four_eq]; norm_num [Nat.factorial]
  · rw [bSplineEMCoeff_apply, show Finset.Icc 1 (2 * ((3 / 2 : ℕ) : ℤ)) = {1, 2} by decide,
      Finset.sum_pair (by decide), show (-((1 : ℤ)) : ℤ) = -1 by rfl,
      show (-((2 : ℤ)) : ℤ) = -2 by rfl, h31, h32, bernoulli_four_eq]; norm_num [Nat.factorial]
  · rw [bSplineEMCoeff_apply, show Finset.Icc 1 (2 * ((4 / 2 : ℕ) : ℤ)) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show (-((1 : ℤ)) : ℤ) = -1 by rfl, show (-((2 : ℤ)) : ℤ) = -2 by rfl,
      show (-((3 : ℤ)) : ℤ) = -3 by rfl, show (-((4 : ℤ)) : ℤ) = -4 by rfl,
      h41, h42, h43, h44, bernoulli_six_eq]; norm_num [Nat.factorial]
  · rw [bSplineEMCoeff_apply, show Finset.Icc 1 (2 * ((5 / 2 : ℕ) : ℤ)) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show (-((1 : ℤ)) : ℤ) = -1 by rfl, show (-((2 : ℤ)) : ℤ) = -2 by rfl,
      show (-((3 : ℤ)) : ℤ) = -3 by rfl, show (-((4 : ℤ)) : ℤ) = -4 by rfl,
      h51, h52, h53, h54, bernoulli_six_eq]; norm_num [Nat.factorial]
  · rw [bSplineEMCoeff_apply,
      show Finset.Icc 1 (2 * ((6 / 2 : ℕ) : ℤ)) = {1, 2, 3, 4, 5, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show (-((1 : ℤ)) : ℤ) = -1 by rfl, show (-((2 : ℤ)) : ℤ) = -2 by rfl,
      show (-((3 : ℤ)) : ℤ) = -3 by rfl, show (-((4 : ℤ)) : ℤ) = -4 by rfl,
      show (-((5 : ℤ)) : ℤ) = -5 by rfl, show (-((6 : ℤ)) : ℤ) = -6 by rfl,
      h61, h62, h63, h64, h65, h66, bernoulli_eight_eq]; norm_num [Nat.factorial]
  · rw [bSplineEMCoeff_apply,
      show Finset.Icc 1 (2 * ((7 / 2 : ℕ) : ℤ)) = {1, 2, 3, 4, 5, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show (-((1 : ℤ)) : ℤ) = -1 by rfl, show (-((2 : ℤ)) : ℤ) = -2 by rfl,
      show (-((3 : ℤ)) : ℤ) = -3 by rfl, show (-((4 : ℤ)) : ℤ) = -4 by rfl,
      show (-((5 : ℤ)) : ℤ) = -5 by rfl, show (-((6 : ℤ)) : ℤ) = -6 by rfl,
      h71, h72, h73, h74, h75, h76, bernoulli_eight_eq]; norm_num [Nat.factorial]

/-! ### 3. Comparison with Simpson's Rule and Numerical Order -/

/-- Composite Simpson rule `S_{[a,b],N}(f)` on an even partition of `[a, b]` into `N`
subintervals (totalized formula for general `N : ℕ`). -/
noncomputable def simpsonRule (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  (gridStep a b N / 3) * (f (gridNode a b N 0) + f (gridNode a b N N) +
    2 * ∑ i ∈ Finset.Icc 1 (N / 2 - 1), f (gridNode a b N (2 * i : ℕ)) +
    4 * ∑ i ∈ Finset.Icc 1 (N / 2), f (gridNode a b N (2 * i - 1 : ℕ)))

/-- Definitional unfolding of `simpsonRule`. -/
theorem simpsonRule_def (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    simpsonRule f a b N =
      (gridStep a b N / 3) * (f (gridNode a b N 0) + f (gridNode a b N N) +
        2 * ∑ i ∈ Finset.Icc 1 (N / 2 - 1), f (gridNode a b N (2 * i : ℕ)) +
        4 * ∑ i ∈ Finset.Icc 1 (N / 2), f (gridNode a b N (2 * i - 1 : ℕ))) := rfl

/-- Pointwise evaluation of `simpsonRule`. -/
@[simp, grind =] theorem simpsonRule_apply (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    simpsonRule f a b N =
      (gridStep a b N / 3) * (f (gridNode a b N 0) + f (gridNode a b N N) +
        2 * ∑ i ∈ Finset.Icc 1 (N / 2 - 1), f (gridNode a b N (2 * i : ℕ)) +
        4 * ∑ i ∈ Finset.Icc 1 (N / 2), f (gridNode a b N (2 * i - 1 : ℕ))) := rfl

/-- Panel sum decomposition of `simpsonRule` into `Quadrature.simpsonAvg` on `[x_{2j}, x_{2j+2}]`
for positive even `N`. -/
theorem simpsonRule_eq_sum_simpsonAvg (f : ℝ → ℝ) (a b : ℝ) {N : ℕ}
    (hN : 0 < N) (hNeven : Even N) :
    simpsonRule f a b N =
      ∑ j ∈ Finset.range (N / 2),
        (gridNode a b N (2 * j + 2 : ℕ) - gridNode a b N (2 * j : ℕ)) *
          Quadrature.simpsonAvg f (gridNode a b N (2 * j : ℕ))
            (gridNode a b N (2 * j + 2 : ℕ)) := by
  rcases hNeven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  have hterm : ∀ j : ℕ,
      (gridNode a b (m + m) (2 * j + 2 : ℕ) - gridNode a b (m + m) (2 * j : ℕ)) *
        Quadrature.simpsonAvg f (gridNode a b (m + m) (2 * j : ℕ))
          (gridNode a b (m + m) (2 * j + 2 : ℕ)) =
      (gridStep a b (m + m) / 3) *
        ((f (gridNode a b (m + m) (2 * j : ℕ)) + f (gridNode a b (m + m) (2 * j + 2 : ℕ))) +
          4 * f (gridNode a b (m + m) (2 * j + 1 : ℕ))) := fun j ↦ by
    have hdiff : gridNode a b (m + m) (2 * j + 2 : ℕ) - gridNode a b (m + m) (2 * j : ℕ) =
        2 * gridStep a b (m + m) := by simp [gridNode_apply]; ring
    have hmid : (gridNode a b (m + m) (2 * j : ℕ) +
        gridNode a b (m + m) (2 * j + 2 : ℕ)) / 2 = gridNode a b (m + m) (2 * j + 1 : ℕ) := by
      simp [gridNode_apply]; ring
    rw [hdiff, Quadrature.simpsonAvg_def, hmid]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hodd : ∑ j ∈ Finset.range m, f (gridNode a b (m + m) (2 * j + 1 : ℕ)) =
      ∑ i ∈ Finset.Icc 1 m, f (gridNode a b (m + m) (2 * i - 1 : ℕ)) :=
    Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
        by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun j _ ↦ rfl)
  have hev0 : ∑ j ∈ Finset.range m, f (gridNode a b (m + m) (2 * j : ℕ)) =
      f (gridNode a b (m + m) 0) +
        ∑ i ∈ Finset.Icc 1 (m - 1), f (gridNode a b (m + m) (2 * i : ℕ)) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm,
      show Finset.Ico 1 m = Finset.Icc 1 (m - 1) by ext k; simp; omega]; rfl
  have hev2 : ∑ j ∈ Finset.range m, f (gridNode a b (m + m) (2 * j + 2 : ℕ)) =
      ∑ i ∈ Finset.Icc 1 (m - 1), f (gridNode a b (m + m) (2 * i : ℕ)) +
        f (gridNode a b (m + m) (m + m : ℕ)) := by
    rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ,
      show 2 * (m - 1) + 2 = m - 1 + 1 + (m - 1 + 1) by omega]
    congr 1
    exact Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
        by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun j _ ↦ by simp only [show 2 * j + 2 = 2 * (j + 1) by omega])
  simp_rw [← Finset.mul_sum]
  rw [simpsonRule_apply, hdiv, hodd, hev0, hev2]; ring

/-- Richardson extrapolation identity
`S_{[a,b],N}(f) = (4/3) T_{[a,b],N}(f) - (1/3) T_{[a,b],N/2}(f)` for positive even `N`. -/
theorem simpsonRule_eq_richardson (f : ℝ → ℝ) (a b : ℝ) {N : ℕ}
    (hN : 0 < N) (hNeven : Even N) :
    simpsonRule f a b N =
      (4 / 3 : ℝ) * trapezoidRule f a b N - (1 / 3 : ℝ) * trapezoidRule f a b (N / 2) := by
  rcases hNeven with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  have hstep : gridStep a b m = 2 * gridStep a b (m + m) := by
    simp only [gridStep_apply, Nat.cast_add]; ring
  have hnode : ∀ k : ℕ, gridNode a b m (k : ℤ) = gridNode a b (m + m) ((2 * k : ℕ) : ℤ) :=
    fun k ↦ by simp only [gridNode_apply, hstep]; push_cast; ring
  have hsplit : ∑ k ∈ Finset.Ico 1 (m + m), f (gridNode a b (m + m) (k : ℤ)) =
      ∑ i ∈ Finset.Icc 1 (m - 1), f (gridNode a b (m + m) (2 * i : ℕ)) +
        ∑ i ∈ Finset.Icc 1 m, f (gridNode a b (m + m) (2 * i - 1 : ℕ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (m + m)) (fun k ↦ k % 2 = 0)]
    congr 1
    · refine Finset.sum_bij (fun k _ ↦ k / 2)
        (fun k hk ↦ by
          rw [Finset.mem_filter, Finset.mem_Ico] at hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_filter] at hk₁ hk₂; omega)
        (fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          exact ⟨2 * i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩,
            by omega⟩)
        (fun k hk ↦ by
          rw [Finset.mem_filter] at hk; congr 2; exact_mod_cast (by omega : k = 2 * (k / 2)))
    · refine Finset.sum_bij (fun k _ ↦ (k + 1) / 2)
        (fun k hk ↦ by
          rw [Finset.mem_filter, Finset.mem_Ico] at hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_filter] at hk₁ hk₂; omega)
        (fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          exact ⟨2 * i - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
            by omega⟩, by omega⟩)
        (fun k hk ↦ by
          rw [Finset.mem_filter] at hk
          congr 2; exact_mod_cast (by omega : k = 2 * ((k + 1) / 2) - 1))
  rw [simpsonRule_apply, hdiv, trapezoidRule_eq_formula f a b hN,
    trapezoidRule_eq_formula f a b hm, hsplit, hstep, gridNode_zero, gridNode_zero,
    show gridNode a b m (m : ℤ) = gridNode a b (m + m) (m + m : ℕ) from
      (hnode m).trans (by congr 2; omega),
    show Finset.Ico 1 m = Finset.Icc 1 (m - 1) by ext k; simp; omega]
  simp_rw [hnode]
  ring

/-- Classical fourth-derivative composite Simpson bound
`|S_{[a,b],N}(f) - ∫_a^b f(x) dx| ≤ ((b - a) / 180) h^4 M`. -/
theorem abs_simpsonRule_sub_integral_le {f : ℝ → ℝ} {a b M : ℝ} {N : ℕ}
    (hab : a < b) (hN : 0 < N) (hNeven : Even N)
    (hcont : ContinuousOn f (Set.Icc a b)) (hdiff : ContDiffOn ℝ 4 f (Set.Ioo a b))
    (hM : ∀ x ∈ Set.Ioo a b, |iteratedDeriv 4 f x| ≤ M) :
    |simpsonRule f a b N - ∫ x in a..b, f x| ≤
      (b - a) / 180 * (gridStep a b N) ^ 4 * M := by
  have hdiv2 : N / 2 * 2 = N := by rcases hNeven with ⟨m, rfl⟩; omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hh_pos : 0 < gridStep a b N := gridStep_pos hab hN
  have hnode_mem : ∀ k : ℕ, k ≤ N → gridNode a b N (k : ℤ) ∈ Set.Icc a b := fun k hk ↦ by
    simp only [gridNode_apply, gridStep_apply, Set.mem_Icc, Int.cast_natCast]
    have h0 : (0 : ℝ) ≤ k * ((b - a) / N) := mul_nonneg (Nat.cast_nonneg k) (by positivity)
    have h1 : (k : ℝ) * ((b - a) / N) ≤ b - a := by
      calc (k : ℝ) * ((b - a) / N) ≤ (N : ℝ) * ((b - a) / N) := by gcongr
        _ = b - a := by field_simp [hN0]
    exact ⟨by linarith, by linarith⟩
  have hsum_int : ∀ k : ℕ, k ≤ N / 2 →
      ∑ j ∈ Finset.range k,
        ∫ x in (gridNode a b N (2 * j : ℕ))..(gridNode a b N (2 * j + 2 : ℕ)), f x =
      ∫ x in a..(gridNode a b N (2 * k : ℕ)), f x := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hlo : gridNode a b N (2 * k : ℕ) ∈ Set.Icc a b := hnode_mem _ (by omega)
      have hhi : gridNode a b N (2 * k + 2 : ℕ) ∈ Set.Icc a b := hnode_mem _ (by omega)
      have hi1 : IntervalIntegrable f MeasureTheory.volume a (gridNode a b N (2 * k : ℕ)) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le hlo.1]; exact Set.Icc_subset_Icc le_rfl hlo.2)).intervalIntegrable
      have hle2 : gridNode a b N (2 * k : ℕ) ≤ gridNode a b N (2 * k + 2 : ℕ) := by
        simp only [gridNode_apply]; push_cast; nlinarith
      have hi2 : IntervalIntegrable f MeasureTheory.volume
          (gridNode a b N (2 * k : ℕ)) (gridNode a b N (2 * k + 2 : ℕ)) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le hle2]; exact Set.Icc_subset_Icc hlo.1 hhi.2)).intervalIntegrable
      rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hidx : (2 * (k + 1) : ℕ) = 2 * k + 2 := by omega
      rw [hidx]
  have hfull_int : ∫ x in a..b, f x =
      ∑ j ∈ Finset.range (N / 2),
        ∫ x in (gridNode a b N (2 * j : ℕ))..(gridNode a b N (2 * j + 2 : ℕ)), f x := by
    rw [hsum_int (N / 2) le_rfl]
    congr 2
    rw [gridNode_apply, gridStep_apply, show (2 * (N / 2) : ℕ) = N by omega,
      Int.cast_natCast]; field_simp [hN0]; ring
  rw [simpsonRule_eq_sum_simpsonAvg f a b hN hNeven, hfull_int, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpanel : ∀ j ∈ Finset.range (N / 2),
      |(gridNode a b N (2 * j + 2 : ℕ) - gridNode a b N (2 * j : ℕ)) *
          Quadrature.simpsonAvg f (gridNode a b N (2 * j : ℕ))
            (gridNode a b N (2 * j + 2 : ℕ)) -
        ∫ x in (gridNode a b N (2 * j : ℕ))..(gridNode a b N (2 * j + 2 : ℕ)), f x| ≤
      (gridStep a b N) ^ 5 / 90 * M := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    have hlo : gridNode a b N (2 * j : ℕ) ∈ Set.Icc a b := hnode_mem _ (by omega)
    have hhi : gridNode a b N (2 * j + 2 : ℕ) ∈ Set.Icc a b := hnode_mem _ (by omega)
    have hlt : gridNode a b N (2 * j : ℕ) < gridNode a b N (2 * j + 2 : ℕ) := by
      simp only [gridNode_apply]; push_cast; linarith
    have hsubIcc : Set.Icc (gridNode a b N (2 * j : ℕ)) (gridNode a b N (2 * j + 2 : ℕ)) ⊆
        Set.Icc a b := Set.Icc_subset_Icc hlo.1 hhi.2
    have hsubIoo : Set.Ioo (gridNode a b N (2 * j : ℕ)) (gridNode a b N (2 * j + 2 : ℕ)) ⊆
        Set.Ioo a b := Set.Ioo_subset_Ioo hlo.1 hhi.2
    have hbd := Quadrature.abs_mul_simpsonAvg_sub_integral_le_of_iteratedDeriv_four hlt
      (hcont.mono hsubIcc) (hdiff.mono hsubIoo) (fun x hx ↦ hM x (hsubIoo hx))
    refine hbd.trans_eq ?_
    rw [show gridNode a b N (2 * j + 2 : ℕ) - gridNode a b N (2 * j : ℕ) =
      2 * gridStep a b N by simp [gridNode_apply]; ring]
    ring
  refine (Finset.sum_le_sum hpanel).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show ((N / 2 : ℕ) : ℝ) * (gridStep a b N ^ 5 / 90 * M) =
      ((2 * (N / 2) : ℕ) : ℝ) * gridStep a b N / 180 * gridStep a b N ^ 4 * M by
    push_cast; ring,
    show 2 * (N / 2) = N by omega, gridStep_apply]
  field_simp [hN0]

/-- Euler--Maclaurin expansion of `simpsonRule f a b N` for `f ∈ C^{2R}(ℝ)` (`2 ≤ R`). -/
theorem abs_simpsonRule_eulerMaclaurin_sub_le {R : ℕ} {f : ℝ → ℝ} {a b B : ℝ} {N : ℕ}
    (hab : a ≤ b) (hN : 0 < N) (hNeven : Even N) (hR : 2 ≤ R)
    (hf : ContDiff ℝ (2 * R) f)
    (hB : ∀ x ∈ Set.Icc a b, |iteratedDeriv (2 * R) f x| ≤ B) :
    |(simpsonRule f a b N - ∫ x in a..b, f x) -
        ∑ k ∈ Finset.Icc 2 R, ((4 - (2 : ℝ) ^ (2 * k)) / 3) *
          ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * (gridStep a b N) ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)| ≤
      ((4 + (2 : ℝ) ^ (2 * R)) / 3) * (1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) *
        B * (b - a) ^ (2 * R + 1) / (N : ℝ) ^ (2 * R) := by
  have hm : 0 < N / 2 := by rcases hNeven with ⟨m, rfl⟩; omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hm_cast : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
    rcases hNeven with ⟨m, rfl⟩; rw [show (m + m) / 2 = m by omega]; push_cast; ring
  have h1 := Quadrature.abs_compositeTrapezoidal_eulerMaclaurin_sub_le hab hN (by omega) hf hB
  have h2 := Quadrature.abs_compositeTrapezoidal_eulerMaclaurin_sub_le hab hm (by omega) hf hB
  rw [← trapezoidRule_apply] at h1 h2
  have hsum_comb :
      (4 / 3 : ℝ) * (∑ k ∈ Finset.Icc 1 R, ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) *
          ((b - a) / (N : ℝ)) ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)) -
        (1 / 3 : ℝ) * (∑ k ∈ Finset.Icc 1 R, ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) *
          ((b - a) / ((N / 2 : ℕ) : ℝ)) ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)) =
      ∑ k ∈ Finset.Icc 2 R, ((4 - (2 : ℝ) ^ (2 * k)) / 3) *
        ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * (gridStep a b N) ^ (2 * k) *
        (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) := by
    have hsplit : ∀ g : ℕ → ℝ, ∑ k ∈ Finset.Icc 1 R, g k = g 1 + ∑ k ∈ Finset.Icc 2 R, g k := by
      intro g
      rw [show Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) by ext k; simp; omega,
        Finset.sum_insert (by simp)]
    simp_rw [hsplit]
    have hk1 :
        (4 / 3 : ℝ) * (((_root_.bernoulli (2 * 1) : ℝ) / ((2 * 1)! : ℝ)) *
          ((b - a) / (N : ℝ)) ^ (2 * 1) *
          (iteratedDeriv (2 * 1 - 1) f b - iteratedDeriv (2 * 1 - 1) f a)) -
        (1 / 3 : ℝ) * (((_root_.bernoulli (2 * 1) : ℝ) / ((2 * 1)! : ℝ)) *
          ((b - a) / ((N / 2 : ℕ) : ℝ)) ^ (2 * 1) *
          (iteratedDeriv (2 * 1 - 1) f b - iteratedDeriv (2 * 1 - 1) f a)) = 0 := by
      rw [hm_cast]; ring
    simp_rw [mul_add, Finset.mul_sum]
    rw [add_sub_add_comm, hk1, zero_add, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hm_cast, gridStep_apply, show (b - a) / ((N : ℝ) / 2) = 2 * ((b - a) / (N : ℝ)) by ring,
      mul_pow]
    ring
  rw [simpsonRule_eq_richardson f a b hN hNeven,
    show ((4 / 3 : ℝ) * trapezoidRule f a b N - (1 / 3 : ℝ) * trapezoidRule f a b (N / 2) -
        ∫ x in a..b, f x) - _ =
      (4 / 3 : ℝ) * ((trapezoidRule f a b N - ∫ x in a..b, f x) -
        ∑ k ∈ Finset.Icc 1 R, ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) *
          ((b - a) / (N : ℝ)) ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)) -
      (1 / 3 : ℝ) * ((trapezoidRule f a b (N / 2) - ∫ x in a..b, f x) -
        ∑ k ∈ Finset.Icc 1 R, ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) *
          ((b - a) / ((N / 2 : ℕ) : ℝ)) ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)) by
    rw [← hsum_comb]; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  have hcomb_bd := add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4 / 3))
    (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 3))
  refine hcomb_bd.trans_eq ?_
  rw [hm_cast, div_pow]; field_simp [hN0]

/-- Absolute quadrature error `e^p_N = |∫_a^b f(x) dx - T^p_{[a,b],N}(f)|` of
`compositeBSplineRule p`. -/
noncomputable def quadError (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  |(∫ x in a..b, f x) - compositeBSplineRule p f a b N|

/-- Definitional unfolding of `quadError`. -/
theorem quadError_def (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    quadError p f a b N = |(∫ x in a..b, f x) - compositeBSplineRule p f a b N| := rfl

/-- Pointwise evaluation of `quadError`. -/
@[simp, grind =] theorem quadError_apply (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    quadError p f a b N = |(∫ x in a..b, f x) - compositeBSplineRule p f a b N| := rfl

/-- Absolute quadrature error `e^S_N = |∫_a^b f(x) dx - S_{[a,b],N}(f)|` of `simpsonRule`. -/
noncomputable def simpsonError (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  |(∫ x in a..b, f x) - simpsonRule f a b N|

/-- Definitional unfolding of `simpsonError`. -/
theorem simpsonError_def (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    simpsonError f a b N = |(∫ x in a..b, f x) - simpsonRule f a b N| := rfl

/-- Pointwise evaluation of `simpsonError`. -/
@[simp, grind =] theorem simpsonError_apply (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    simpsonError f a b N = |(∫ x in a..b, f x) - simpsonRule f a b N| := rfl

/-- Empirical numerical order `o_N = log_2(e(N) / e(2N))` under grid refinement. -/
noncomputable def numOrder (e : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.logb 2 (e N / e (2 * N))

/-- Definitional unfolding of `numOrder`. -/
theorem numOrder_def (e : ℕ → ℝ) (N : ℕ) :
    numOrder e N = Real.logb 2 (e N / e (2 * N)) := rfl

/-- Pointwise evaluation of `numOrder`. -/
@[simp, grind =] theorem numOrder_apply (e : ℕ → ℝ) (N : ℕ) :
    numOrder e N = Real.logb 2 (e N / e (2 * N)) := rfl

end Papers.arxiv_2405_11469

