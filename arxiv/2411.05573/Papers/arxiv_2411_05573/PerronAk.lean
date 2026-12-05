module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2411_05573.Arithmetic
public import Papers.arxiv_2411_05573.LaurentCoeffs

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import PaperLib.NumberTheory.RiemannHypothesis.ConditionalBounds
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

/-!
# Perron Evaluation of `A_k(x)` and the `J_0` Partial Sum

This module evaluates the summatory functions
`partialSumAk k x = ∑_{1 ≤ n ≤ ⌊x⌋₊} (a_k * d)(n)` (for `k ≥ 1`) and
`partialSumA0 x = ∑_{1 ≤ n ≤ ⌊x⌋₊} (Λ * d)(n)`. Each main result is proved both conditionally on
`(hRH : RiemannHypothesis)` (`*_of_rh`, under standard Lean axioms) and unconditionally via
`RiemannZeta.riemannHypothesis` (using the registered megatheorem
`RiemannZeta.re_eq_half_of_eq_zero`).

The proof combines:
1. **Truncated Perron formula at half-integers**: applying
   `TauCeti.norm_truncatedPerron_LSeries_sub_sum_le` at `y = ⌊x⌋₊ + 1 / 2`, abscissa `c = 3 / 2`,
   and truncation height `R = x ^ 2` eliminates integer-endpoint jumps (`|y - n| ≥ 1 / 2`) and
   gives an explicit truncation bound via the exact positive-term identity
   `∑' n, (a_k * d)(n) / n ^ (3 / 2) = (ζ'/ζ)'(3/2) * (-ζ'/ζ(3/2))^{k-1} * ζ(3/2)^2`.
2. **Rectangle contour shift under RH**: shifting from `Re s = 3 / 2` to `Re s = 1 / 2 + δ` via
   `TauCeti.Contour.classicalResidueTheorem_nullHomologous` on `Complex.rectBoundary` picks up the
   unique pole at `s = 1`, evaluated by
   `Papers.arxiv_2411_05573.circleIntegral_laurentIntegrand_mul_cpow`
   and `Papers.arxiv_2411_05573.circleIntegral_J0_integrand_mul_cpow`.
3. **Conditional RH bounds on the shifted contour**: combining
   `RiemannHypothesis.exists_norm_riemannZeta_le_of_half_le_re`,
   `RiemannHypothesis.exists_norm_logDeriv_riemannZeta_le_log_rpow`,
   `RiemannHypothesis.exists_norm_deriv_logDeriv_riemannZeta_le_log_rpow`, and Schwarz reflection
   bounds the horizontal and left-vertical segments uniformly in `k` and `x`.
4. **Half-integer shift of the main term**: replacing `y = ⌊x⌋₊ + 1 / 2` by `x` in the residue
   polynomial via the mean value theorem and exponential domination of the Taylor tail.

## Main declarations

- `Papers.arxiv_2411_05573.partialSumA0`, `Papers.arxiv_2411_05573.partialSumA0_def`: the
  partial sum `∑_{1 ≤ n ≤ ⌊x⌋₊} (Λ * d)(n)`.
- `Papers.arxiv_2411_05573.mainTermAk`, `Papers.arxiv_2411_05573.mainTermAk_def`: the residue
  main term `x * ∑_{j=0}^{k+2} (c_{k, j} / (k + 2 - j)!) * (log x) ^ (k + 2 - j)`.
- `Papers.arxiv_2411_05573.partialSumAk_error_quant_of_rh`,
  `Papers.arxiv_2411_05573.partialSumAk_error_quant`: quantitative error bound for `A_k(x)`
  with explicit `(B * (Real.log x) ^ α) ^ k * x ^ (1 / 2 + ε)` (`0 < α < 1`) dependence on `k`
  (`*_of_rh` under standard Lean axioms; headline via `RiemannZeta.riemannHypothesis`).
- `Papers.arxiv_2411_05573.partialSumAk_asymp_of_rh`,
  `Papers.arxiv_2411_05573.partialSumAk_asymp`,
  `Papers.arxiv_2411_05573.partialSumAk_asymp_sum_of_rh`,
  `Papers.arxiv_2411_05573.partialSumAk_asymp_sum`: asymptotic evaluation of `A_k(x)` with
  `O(x ^ (1 / 2 + ε))` error (`*_of_rh` under standard Lean axioms; headlines via
  `RiemannZeta.riemannHypothesis`).
- `Papers.arxiv_2411_05573.partialSumA0_asymp_of_rh`,
  `Papers.arxiv_2411_05573.partialSumA0_asymp`: asymptotic evaluation of `-partialSumA0 x` with
  `O(x ^ (1 / 2 + ε))` error (`*_of_rh` under standard Lean axioms; headline via
  `RiemannZeta.riemannHypothesis`).

## Source correspondence

- `main.tex`, Equation:
  `Papers.arxiv_2411_05573.partialSumA0`, `Papers.arxiv_2411_05573.partialSumA0_asymp_of_rh`,
  `Papers.arxiv_2411_05573.partialSumA0_asymp`.
- `main.tex`, Lemma:
  `Papers.arxiv_2411_05573.mainTermAk`,
  `Papers.arxiv_2411_05573.partialSumAk_error_quant_of_rh`,
  `Papers.arxiv_2411_05573.partialSumAk_error_quant`,
  `Papers.arxiv_2411_05573.partialSumAk_asymp_of_rh`,
  `Papers.arxiv_2411_05573.partialSumAk_asymp`,
  `Papers.arxiv_2411_05573.partialSumAk_asymp_sum_of_rh`,
  `Papers.arxiv_2411_05573.partialSumAk_asymp_sum`.

## Formalization Notes

None.
-/

public section

open Asymptotics Complex ComplexConjugate Filter MeasureTheory Metric Set Topology
open PaperLib
open scoped ArithmeticFunction BigOperators Real

namespace Papers.arxiv_2411_05573

/-! ### 1. Definitions -/

/-- The partial summatory function `∑_{1 ≤ n ≤ ⌊x⌋₊} (Λ * d)(n)` appearing in the evaluation
of `J_0`. -/
noncomputable def partialSumA0 (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ * divisorCount) n

/-- Explicit defining formula for `partialSumA0`. -/
theorem partialSumA0_def (x : ℝ) :
    partialSumA0 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ * divisorCount) n := by rfl

/-- The main term `x * ∑_{j=0}^{k+2} (c_{k, j} / (k + 2 - j)!) * (log x) ^ (k + 2 - j)`
coming from the residue at `s = 1` in the Perron evaluation of `A_k(x)`. -/
noncomputable def mainTermAk (k : ℕ) (x : ℝ) : ℝ := x * ∑ j ∈ Finset.range (k + 3),
  laurentCoeff k j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)

/-- Explicit defining formula for `mainTermAk`. -/
theorem mainTermAk_def (k : ℕ) (x : ℝ) :
    mainTermAk k x = x * ∑ j ∈ Finset.range (k + 3),
      laurentCoeff k j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j) := by rfl

/-! ### 2. Half-integer truncation and Perron error estimates -/

private lemma halfInt_ge {x : ℝ} (hx : 4 ≤ x) : 4 ≤ (⌊x⌋₊ : ℝ) + 1 / 2 := by
  have h4r : (4 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_cast : (4 : ℝ) ≤ x)
  linarith

private lemma halfInt_le {x : ℝ} (hx : 0 ≤ x) : (⌊x⌋₊ : ℝ) + 1 / 2 ≤ x + 1 / 2 := by
  linarith [Nat.floor_le hx]

private lemma halfInt_sub_abs_le {x : ℝ} (hx : 0 ≤ x) : |((⌊x⌋₊ : ℝ) + 1 / 2) - x| ≤ 1 / 2 := by
  rw [abs_le]; exact ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le hx]⟩

private lemma halfInt_ne_nat (N n : ℕ) : (N : ℝ) + 1 / 2 ≠ (n : ℝ) := fun h ↦ by
  have h2 : (2 * N + 1 : ℕ) = 2 * n := by
    have : ((2 * N + 1 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

private lemma ceil_halfInt_eq (N : ℕ) : ⌈(N : ℝ) + 1 / 2⌉₊ = N + 1 := by
  refine Nat.ceil_eq_iff (Nat.succ_ne_zero N) |>.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith

private lemma abs_halfInt_sub_nat_ge (N n : ℕ) : (1 / 2 : ℝ) ≤ |((N : ℝ) + 1 / 2) - (n : ℝ)| := by
  rcases le_or_gt n N with hle | hgt
  · have hr : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hr : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (hgt : N + 1 ≤ n)
    rw [abs_of_nonpos (by linarith)]; linarith

private lemma one_le_log_of_four_le {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) this

private lemma inv_abs_log_halfInt_div_le (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / |Real.log (((N : ℝ) + 1 / 2) / (n : ℝ))| ≤ 4 * ((N : ℝ) + 1 / 2) := by
  set y : ℝ := (N : ℝ) + 1 / 2
  have hy : (1 / 2 : ℝ) ≤ y := by dsimp [y]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hy_pos : 0 < y := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hne : y ≠ (n : ℝ) := halfInt_ne_nat N n
  have hlog_pos : 0 < |Real.log (y / (n : ℝ))| :=
    abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one (div_pos hy_pos hn_pos)
      (by rwa [ne_eq, div_eq_one_iff_eq hn_pos.ne']))
  rw [div_le_iff₀ hlog_pos]
  by_cases hbig : 2 * y ≤ (n : ℝ)
  · have hhalf : y / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
    have hlog2 : Real.log 2 ≤ |Real.log (y / (n : ℝ))| := by
      have hm := Real.log_le_log (div_pos hy_pos hn_pos) hhalf
      rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hm
      rw [abs_of_nonpos (by linarith [Real.log_pos one_lt_two])]; linarith
    nlinarith [Real.log_two_gt_d9]
  · push Not at hbig
    have hdiff : (1 / 2 : ℝ) ≤ |y - (n : ℝ)| := abs_halfInt_sub_nat_ge N n
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 1 - y / (n : ℝ) ≤ Real.log ((n : ℝ) / y) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hy_pos hn_pos)
        rw [Real.log_div hy_pos.ne' hn_pos.ne'] at h
        rw [Real.log_div hn_pos.ne' hy_pos.ne']; linarith
      have habs : |Real.log (y / (n : ℝ))| = Real.log ((n : ℝ) / y) := by
        rw [Real.log_div hy_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hy_pos.ne',
          abs_of_neg (by linarith [Real.log_lt_log hy_pos hlt])]; ring
      rw [abs_of_neg (by linarith)] at hdiff
      have hny : ((n : ℝ) - y) / (n : ℝ) = 1 - y / (n : ℝ) := by field_simp [hn_pos.ne']
      have hge1 : 1 / (4 * y) ≤ ((n : ℝ) - y) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
      rw [habs]
      have hge2 : 1 / (4 * y) ≤ Real.log ((n : ℝ) / y) := by linarith
      have hmul := (div_le_iff₀ (by positivity : 0 < 4 * y)).mp hge2; linarith
    · have h1 : 1 - (n : ℝ) / y ≤ Real.log (y / (n : ℝ)) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hy_pos)
        rw [Real.log_div hn_pos.ne' hy_pos.ne'] at h
        rw [Real.log_div hy_pos.ne' hn_pos.ne']; linarith
      have habs : |Real.log (y / (n : ℝ))| = Real.log (y / (n : ℝ)) :=
        abs_of_pos (Real.log_pos ((one_lt_div hn_pos).mpr hgt))
      rw [abs_of_pos (by linarith)] at hdiff
      have hny : (y - (n : ℝ)) / y = 1 - (n : ℝ) / y := by field_simp [hy_pos.ne']
      have hge1 : 1 / (4 * y) ≤ (y - (n : ℝ)) / y := by
        rw [div_le_div_iff₀ (by positivity) hy_pos]; nlinarith
      rw [habs]
      have hge2 : 1 / (4 * y) ≤ Real.log (y / (n : ℝ)) := by linarith
      have hmul := (div_le_iff₀ (by positivity : 0 < 4 * y)).mp hge2; linarith

/-- Truncated Perron bound for nonnegative `f : ArithmeticFunction ℝ` at `N + 1 / 2`. -/
private lemma norm_truncatedPerron_halfInt_sub_sum_le {f : ArithmeticFunction ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hsum : LSeriesSummable (fun n ↦ (f n : ℂ)) (c : ℂ)) (N : ℕ) :
    ‖(((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -R..R, LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * I) *
        TauCeti.perronIntegrand ((N : ℝ) + 1 / 2) c t) - ((∑ n ∈ Finset.Icc 1 N, f n : ℝ) : ℂ)‖ ≤
      4 * ((N : ℝ) + 1 / 2) ^ (c + 1) / (π * R) * (LSeries (fun n ↦ (f n : ℂ)) (c : ℂ)).re := by
  set y : ℝ := (N : ℝ) + 1 / 2
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hsum_cast : ((∑ n ∈ Finset.Icc 1 N, f n : ℝ) : ℂ) =
      ∑ n ∈ Finset.Ico 1 ⌈y⌉₊, (f n : ℂ) := by
    rw [ceil_halfInt_eq]
    have hset : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by ext n; simp
    rw [hset, Complex.ofReal_sum]
  rw [hsum_cast]
  have hperron := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le (f := fun n ↦ (f n : ℂ))
    hy_pos hc hR (fun n _ ↦ halfInt_ne_nat N n) hsum
  have hre_L : (LSeries (fun n ↦ (f n : ℂ)) (c : ℂ)).re = ∑' n : ℕ, f n / (n : ℝ) ^ c := by
    have hL : LSeries (fun n ↦ (f n : ℂ)) (c : ℂ) = ↑(∑' n : ℕ, f n / (n : ℝ) ^ c) := by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,
          Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    rw [hL, Complex.ofReal_re]
  have hsum_real : Summable fun n : ℕ ↦ f n / (n : ℝ) ^ c := by
    refine hsum.norm.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.norm_real, Real.norm_of_nonneg (hf_nn n)]
      simp
  have hdom_sum := hsum_real.mul_left (4 * y ^ (c + 1) / (π * R))
  have hterm_le : ∀ n : ℕ,
      ‖(f n : ℂ)‖ * ((y / (n : ℝ)) ^ c / (π * R * |Real.log (y / (n : ℝ))|)) ≤
        (4 * y ^ (c + 1) / (π * R)) * (f n / (n : ℝ) ^ c) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hfn : 0 ≤ f n := hf_nn n
      rw [Complex.norm_real, Real.norm_of_nonneg hfn, Real.div_rpow hy_pos.le hn_pos.le]
      have hpow_add : y ^ (c + 1) = y ^ c * y := by rw [Real.rpow_add hy_pos, Real.rpow_one]
      have hrew1 :
          f n * (y ^ c / (n : ℝ) ^ c / (π * R * |Real.log (y / (n : ℝ))|)) =
            (f n / (n : ℝ) ^ c) * (y ^ c / (π * R)) * (1 / |Real.log (y / (n : ℝ))|) := by ring
      have hrew2 :
          (4 * y ^ (c + 1) / (π * R)) * (f n / (n : ℝ) ^ c) =
            (f n / (n : ℝ) ^ c) * (y ^ c / (π * R)) * (4 * y) := by rw [hpow_add]; ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left (inv_abs_log_halfInt_div_le N hn1) (by positivity)
  have hsum_lhs : Summable fun n : ℕ ↦
      ‖(f n : ℂ)‖ * ((y / (n : ℝ)) ^ c / (π * R * |Real.log (y / (n : ℝ))|)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hdom_sum
  calc ‖(((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -R..R, LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * I) *
          TauCeti.perronIntegrand y c t) - ∑ n ∈ Finset.Ico 1 ⌈y⌉₊, (f n : ℂ)‖
      ≤ ∑' n : ℕ, ‖(f n : ℂ)‖ * ((y / (n : ℝ)) ^ c / (π * R * |Real.log (y / (n : ℝ))|)) := hperron
    _ ≤ ∑' n : ℕ, (4 * y ^ (c + 1) / (π * R)) * (f n / (n : ℝ) ^ c) :=
        hsum_lhs.tsum_le_tsum hterm_le hdom_sum
    _ = 4 * y ^ (c + 1) / (π * R) * (LSeries (fun n ↦ (f n : ℂ)) (c : ℂ)).re := by
        rw [tsum_mul_left, hre_L]

/-! ### 3. Rectangle contour shift with a single pole at `s = 1` -/

private lemma vertical_integral_eq_circleIntegral_add_edges {F : ℂ → ℂ} {σ₀ c R r : ℝ}
    (hσ₀ : 1 / 2 < σ₀) (hc1 : 1 < c) (hR : 0 < R) (hr : 0 < r) (hrσ : r < 1 - σ₀)
    (hdiff : DifferentiableOn ℂ F ({s : ℂ | 1 / 2 < s.re} \ {1}))
    (hmero : MeromorphicAt F 1) :
    ((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in -R..R, F ((c : ℂ) + t * I)) =
      (2 * (π : ℂ) * I)⁻¹ * (∮ s in C(1, r), F s) +
        ((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in -R..R, F ((σ₀ : ℂ) + t * I)) -
        (2 * (π : ℂ) * I)⁻¹ * (∫ x in σ₀..c, F ((x : ℂ) + (-R : ℝ) * I)) +
        (2 * (π : ℂ) * I)⁻¹ * (∫ x in σ₀..c, F ((x : ℂ) + (R : ℝ) * I)) := by
  have hσ₀1 : σ₀ < 1 := by linarith
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set z : ℂ := (σ₀ : ℂ) + (-R : ℝ) * I
  set w : ℂ := (c : ℂ) + (R : ℝ) * I
  have hz_re : z.re = σ₀ := by simp [z]
  have hz_im : z.im = -R := by simp [z]
  have hw_re : w.re = c := by simp [w]
  have hw_im : w.im = R := by simp [w]
  have hRU : Complex.Rectangle z w ⊆ U := fun s hs ↦ by
    rw [Complex.Rectangle, mem_reProdIm, hz_re, hw_re, uIcc_of_le (by linarith)] at hs
    exact hσ₀.trans_le hs.1.1
  have h1_int : (1 : ℂ) ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
    rw [mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have h1_not_fr : (1 : ℂ) ∉ frontier (Complex.Rectangle z w) := by
    have hmem : (1 : ℂ) ∈ interior (Complex.Rectangle z w) := by
      rw [Complex.interior_rectangle (by rw [hz_re, hw_re]; linarith)
        (by rw [hz_im, hw_im]; linarith)]
      exact h1_int
    exact disjoint_left.1 disjoint_interior_frontier hmem
  have hrect_res :
      ∫ t in (0 : ℝ)..4, deriv (Complex.rectBoundary z w) t • F (Complex.rectBoundary z w t) =
        2 * (π : ℂ) * I * TauCeti.Contour.residue F 1 := by
    have h := TauCeti.Contour.classicalResidueTheorem_nullHomologous (S := ({1} : Finset ℂ))
      hU (by simpa using hdiff) (by intro s hs _; rw [Finset.mem_singleton.mp hs]; exact hmero)
      (Complex.isPiecewiseC1On_rectBoundary z w)
      (fun t _ ↦ hRU (Complex.rectBoundary_mem_rectangle t)) (by simp)
      (fun t _ hmem ↦ by
        have h1 : Complex.rectBoundary z w t = 1 := by simpa using hmem
        exact h1_not_fr (h1 ▸ Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
    rw [Finset.sum_singleton, TauCeti.Contour.windingNumber_rectBoundary_eq_one h1_int,
      one_mul] at h; exact h
  have hfr_sub : frontier (Complex.Rectangle z w) ⊆ U \ {1} := fun s hs ↦
    ⟨hRU ((Complex.isClosed_rectangle z w).frontier_subset hs), fun h1 ↦ h1_not_fr (h1 ▸ hs)⟩
  have hrect_edges := Complex.integral_rectBoundary (z := z) (w := w)
    (hdiff.continuousOn.mono hfr_sub)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_edges
  have hball_sub : closedBall (1 : ℂ) r ⊆ U := fun s hs ↦ by
    have hdist : |s.re - 1| ≤ r := by
      have h1 := (Complex.abs_re_le_norm (s - 1)).trans
        (by simpa [mem_closedBall, dist_eq_norm] using hs)
      simpa [sub_re] using h1
    exact lt_of_lt_of_le hσ₀ (by linarith [(abs_le.mp hdist).1])
  have hF_mero_cb : MeromorphicOn F (closedBall (1 : ℂ) r) := fun s hs ↦ by
    by_cases hs1 : s = 1
    · rwa [hs1]
    · exact ((hdiff.analyticOnNhd (hU.sdiff isClosed_singleton)) s
        ⟨hball_sub hs, hs1⟩).meromorphicAt
  have hcirc_res : ∮ s in C(1, r), F s = 2 * (π : ℂ) * I * TauCeti.Contour.residue F 1 := by
    have h := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hr
      ({1} : Finset ℂ) hF_mero_cb (by simp [mem_ball_self hr]) (fun s hs hneg ↦ by
        rw [Finset.mem_singleton]
        by_contra hs1
        have han : AnalyticAt ℂ F s :=
          (hdiff.analyticOnNhd (hU.sdiff isClosed_singleton)) s ⟨hball_sub hs, hs1⟩
        exact not_le.mpr hneg han.meromorphicOrderAt_nonneg)
    simpa using h
  have hcomb :
      (∫ x : ℝ in σ₀..c, F ((x : ℂ) + (-R : ℝ) * I)) -
          (∫ x : ℝ in σ₀..c, F ((x : ℂ) + (R : ℝ) * I)) +
        I * (∫ t : ℝ in -R..R, F ((c : ℂ) + t * I)) -
        I * (∫ t : ℝ in -R..R, F ((σ₀ : ℂ) + t * I)) = ∮ s in C(1, r), F s := by
    simpa only [smul_eq_mul] using hrect_edges.symm.trans (hrect_res.trans hcirc_res.symm)
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h2pi_eq : ((2 * π : ℝ) : ℂ)⁻¹ = (2 * (π : ℂ) * I)⁻¹ * I := by
    push_cast; field_simp [hpi, I_ne_zero]
  rw [h2pi_eq, mul_assoc, mul_assoc]
  exact (by linear_combination congrArg (fun u : ℂ ↦ (2 * (π : ℂ) * I)⁻¹ * u) hcomb)

private lemma abs_real_sub_le_of_contour_split {S M My : ℝ} {I_R I_L I_B I_T : ℂ}
    (hshift : I_R = (My : ℂ) + I_L - I_B + I_T) :
    |S - M| ≤ ‖I_R - (S : ℂ)‖ + ‖I_L‖ + ‖I_B‖ + ‖I_T‖ + |My - M| := by
  have hdiff : ((S - M : ℝ) : ℂ) = ((S : ℂ) - I_R) + I_L - I_B + I_T + ((My - M : ℝ) : ℂ) := by
    push_cast; linear_combination hshift
  rw [show |S - M| = ‖((S - M : ℝ) : ℂ)‖ by rw [Complex.norm_real, Real.norm_eq_abs], hdiff]
  have h1 : ‖(S : ℂ) - I_R‖ = ‖I_R - (S : ℂ)‖ := norm_sub_rev _ _
  have h2 : ‖((My - M : ℝ) : ℂ)‖ = |My - M| := by rw [Complex.norm_real, Real.norm_eq_abs]
  calc ‖((S : ℂ) - I_R) + I_L - I_B + I_T + ((My - M : ℝ) : ℂ)‖
      ≤ ‖((S : ℂ) - I_R) + I_L - I_B + I_T‖ + ‖((My - M : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖((S : ℂ) - I_R) + I_L - I_B‖ + ‖I_T‖ + |My - M| := by
        rw [h2]; gcongr; exact norm_add_le _ _
    _ ≤ ‖((S : ℂ) - I_R) + I_L‖ + ‖I_B‖ + ‖I_T‖ + |My - M| := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖(S : ℂ) - I_R‖ + ‖I_L‖ + ‖I_B‖ + ‖I_T‖ + |My - M| := by gcongr; exact norm_add_le _ _
    _ = ‖I_R - (S : ℂ)‖ + ‖I_L‖ + ‖I_B‖ + ‖I_T‖ + |My - M| := by rw [h1]

/-! ### 4. Holomorphy, meromorphicity, and Schwarz reflection under RH -/

private lemma mem_halfStrip_ne_zero {s : ℂ} (hs : s ∈ {z : ℂ | 1 / 2 < z.re} \ {1}) : s ≠ 0 := by
  intro h0; have hre : 1 / 2 < s.re := hs.1; rw [h0, Complex.zero_re] at hre; linarith

private lemma differentiable_cpow_const_of_pos {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) := fun _ ↦
  differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))

private lemma differentiableOn_logDeriv_riemannZeta_of_RH (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ (logDeriv riemannZeta) ({s : ℂ | 1 / 2 < s.re} \ {1}) := by
  intro s hs
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_half_lt_re hRH hs.1 hs.2
  have hζ_an : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs.2
  simpa [logDeriv] using
    (hζ_an.deriv.differentiableAt.div hζ_an.differentiableAt hζ_ne).differentiableWithinAt

private lemma differentiableOn_laurentIntegrand_mul_cpow (hRH : RiemannHypothesis)
    (k : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (fun s : ℂ ↦ laurentIntegrand k s * (x : ℂ) ^ s)
      ({s : ℂ | 1 / 2 < s.re} \ {1}) := by
  have hopen : IsOpen ({s : ℂ | 1 / 2 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hld := differentiableOn_logDeriv_riemannZeta_of_RH hRH
  have hζ : DifferentiableOn ℂ riemannZeta ({s : ℂ | 1 / 2 < s.re} \ {1}) := fun s hs ↦
    (differentiableAt_riemannZeta hs.2).differentiableWithinAt
  have hli : DifferentiableOn ℂ (laurentIntegrand k) ({s : ℂ | 1 / 2 < s.re} \ {1}) := by
    have hfun : laurentIntegrand k =
        fun s : ℂ ↦ deriv (logDeriv riemannZeta) s * (-logDeriv riemannZeta s) ^ (k - 1) *
          riemannZeta s ^ 2 / s := funext fun s ↦ laurentIntegrand_def k s
    rw [hfun]
    exact ((((hld.deriv hopen).mul (hld.neg.pow (k - 1))).mul (hζ.pow 2)).div
      differentiableOn_id fun _ hs ↦ mem_halfStrip_ne_zero hs)
  exact hli.mul (differentiable_cpow_const_of_pos hx).differentiableOn

private lemma meromorphicAt_laurentIntegrand_mul_cpow {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    MeromorphicAt (fun s : ℂ ↦ laurentIntegrand k s * (x : ℂ) ^ s) 1 := by
  have hcpow : AnalyticAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) 1 :=
    ((differentiable_cpow_const_of_pos hx).differentiableOn.analyticOnNhd isOpen_univ) 1 trivial
  have hmero_q :
      MeromorphicAt
        (fun s : ℂ ↦ (s - 1) ^ (-(k + 3 : ℕ) : ℤ) * (regIntegrand k s * (x : ℂ) ^ s)) 1 :=
    ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-(k + 3 : ℕ) : ℤ)).mul
      ((analyticAt_regIntegrand k).mul hcpow).meromorphicAt
  refine hmero_q.congr ?_
  filter_upwards [self_mem_nhdsWithin, regIntegrand_eq_mul_laurentIntegrand hk] with s hs1 heq
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [zpow_neg, zpow_natCast, heq]; field_simp [hs1']

private lemma differentiableOn_J0_integrand_mul_cpow (hRH : RiemannHypothesis)
    {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (fun s : ℂ ↦ logDeriv riemannZeta s * riemannZeta s ^ 2 * (x : ℂ) ^ s / s)
      ({s : ℂ | 1 / 2 < s.re} \ {1}) := by
  have hld := differentiableOn_logDeriv_riemannZeta_of_RH hRH
  have hζ : DifferentiableOn ℂ riemannZeta ({s : ℂ | 1 / 2 < s.re} \ {1}) := fun s hs ↦
    (differentiableAt_riemannZeta hs.2).differentiableWithinAt
  exact ((hld.mul (hζ.pow 2)).mul (differentiable_cpow_const_of_pos hx).differentiableOn).div
    differentiableOn_id fun _ hs ↦ mem_halfStrip_ne_zero hs

private lemma meromorphicAt_J0_integrand_mul_cpow {x : ℝ} (hx : 0 < x) :
    MeromorphicAt (fun s : ℂ ↦ logDeriv riemannZeta s * riemannZeta s ^ 2 * (x : ℂ) ^ s / s) 1 := by
  let num : ℂ → ℂ := fun s ↦
    -riemannZeta₁ s ^ 2 + (s - 1) * (riemannZeta₁ s * deriv riemannZeta₁ s)
  have hnum_diff : Differentiable ℂ num := (differentiable_riemannZeta₁.pow 2).neg.add
      ((differentiable_id.sub_const 1).mul
        (differentiable_riemannZeta₁.mul differentiable_riemannZeta₁.deriv))
  have hcpow : AnalyticAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) 1 :=
    ((differentiable_cpow_const_of_pos hx).differentiableOn.analyticOnNhd isOpen_univ) 1 trivial
  have han : AnalyticAt ℂ (fun s : ℂ ↦ num s * s⁻¹ * (x : ℂ) ^ s) 1 :=
    (((hnum_diff.differentiableOn.analyticOnNhd isOpen_univ) 1 trivial).mul
      (analyticAt_id.inv one_ne_zero)).mul hcpow
  have hmero_q : MeromorphicAt (fun s : ℂ ↦ (s - 1) ^ (-3 : ℤ) * (num s * s⁻¹ * (x : ℂ) ^ s)) 1 :=
    ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-3)).mul han.meromorphicAt
  refine hmero_q.congr ?_
  filter_upwards [self_mem_nhdsWithin] with s hs1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hprod : logDeriv riemannZeta s * riemannZeta s ^ 2 =
      deriv riemannZeta s * riemannZeta s := by
    simp only [logDeriv_apply]
    by_cases hζ0 : riemannZeta s = 0
    · simp [hζ0]
    · field_simp [hζ0]
  dsimp only [num]
  rw [hprod, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1, riemannZeta_eq_inv_sub_mul hs1,
    show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]; field_simp [hs1']

private lemma logDeriv_riemannZeta_conj (s : ℂ) :
    logDeriv riemannZeta (conj s) = conj (logDeriv riemannZeta s) := by
  have hcomp : conj ∘ riemannZeta ∘ conj = riemannZeta := funext fun _ ↦ by simp [riemannZeta_conj]
  have h := congrFun (deriv_conj_conj (f := riemannZeta)) s; rw [hcomp] at h
  simp only [logDeriv_apply, show deriv riemannZeta (conj s) = conj (deriv riemannZeta s) by
    simpa using (congrArg conj h).symm, riemannZeta_conj, map_div₀]

private lemma deriv_logDeriv_riemannZeta_conj (s : ℂ) :
    deriv (logDeriv riemannZeta) (conj s) = conj (deriv (logDeriv riemannZeta) s) := by
  have hcomp : conj ∘ logDeriv riemannZeta ∘ conj = logDeriv riemannZeta :=
    funext fun _ ↦ by simp [logDeriv_riemannZeta_conj]
  have h := congrFun (deriv_conj_conj (f := logDeriv riemannZeta)) s
  rw [hcomp] at h; simpa using (congrArg conj h).symm

private lemma exists_norm_logDeriv_and_deriv_le_of_RH (hRH : RiemannHypothesis)
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ s : ℂ, σ₀ ≤ s.re → 4 ≤ |s.im| → ‖logDeriv riemannZeta s‖ ≤ C₁ * (Real.log |s.im|) ^ α) ∧
      (∀ s : ℂ, σ₀ ≤ s.re → 4 ≤ |s.im| →
        ‖deriv (logDeriv riemannZeta) s‖ ≤ C₂ * (Real.log |s.im|) ^ α) := by
  obtain ⟨α₁, hα₁0, hα₁1, C₁, hC₁, hbd₁⟩ := hRH.exists_norm_logDeriv_riemannZeta_le_log_rpow hσ₀
  obtain ⟨α₂, hα₂0, hα₂1, C₂, hC₂, hbd₂⟩ :=
    hRH.exists_norm_deriv_logDeriv_riemannZeta_le_log_rpow hσ₀
  set α : ℝ := max α₁ α₂
  refine ⟨α, lt_max_of_lt_left hα₁0, max_lt hα₁1 hα₂1, C₁, C₂, hC₁, hC₂, ?_, ?_⟩
  · intro s hre him
    have hpow : (Real.log |s.im|) ^ α₁ ≤ (Real.log |s.im|) ^ α :=
      Real.rpow_le_rpow_of_exponent_le (one_le_log_of_four_le him) (le_max_left _ _)
    rcases le_total 0 s.im with hnn | hnp
    · rw [abs_of_nonneg hnn] at him hpow ⊢
      exact (hbd₁ s hre him).trans (mul_le_mul_of_nonneg_left hpow hC₁.le)
    · rw [abs_of_nonpos hnp] at him hpow ⊢
      rw [show ‖logDeriv riemannZeta s‖ = ‖logDeriv riemannZeta (conj s)‖ by
        rw [logDeriv_riemannZeta_conj, Complex.norm_conj]]
      simpa using (hbd₁ (conj s) (by simpa using hre) (by simpa using him)).trans
        (mul_le_mul_of_nonneg_left (by simpa using hpow) hC₁.le)
  · intro s hre him
    have hpow : (Real.log |s.im|) ^ α₂ ≤ (Real.log |s.im|) ^ α :=
      Real.rpow_le_rpow_of_exponent_le (one_le_log_of_four_le him) (le_max_right _ _)
    rcases le_total 0 s.im with hnn | hnp
    · rw [abs_of_nonneg hnn] at him hpow ⊢
      exact (hbd₂ s hre him).trans (mul_le_mul_of_nonneg_left hpow hC₂.le)
    · rw [abs_of_nonpos hnp] at him hpow ⊢
      rw [show ‖deriv (logDeriv riemannZeta) s‖ = ‖deriv (logDeriv riemannZeta) (conj s)‖ by
        rw [deriv_logDeriv_riemannZeta_conj, Complex.norm_conj]]
      simpa using (hbd₂ (conj s) (by simpa using hre) (by simpa using him)).trans
        (mul_le_mul_of_nonneg_left (by simpa using hpow) hC₂.le)

/-! ### 5. Unified contour-edge bounds -/

private lemma norm_inv_two_pi_eq : ‖((2 * π : ℝ) : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma norm_inv_two_pi_I_eq : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

private lemma norm_integral_Icc_bound {f : ℝ → ℂ} {a b M : ℝ} (hab : a ≤ b)
    (hbound : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) :
    ‖∫ t in a..b, f t‖ ≤ M * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := f) (C := M)
    (fun t ht ↦ hbound t (by rw [uIoc_of_le hab] at ht; exact ⟨ht.1.le, ht.2⟩))
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h

private lemma integral_rpow_tail_le {R δ : ℝ} (hR : 4 ≤ R) (hδ : 0 < δ) :
    ∫ t in (4 : ℝ)..R, t ^ (2 * δ - 1) ≤ R ^ (2 * δ) / (2 * δ) := by
  have h0 : (0 : ℝ) ∉ uIcc (4 : ℝ) R := by rw [uIcc_of_le hR]; intro h; linarith [h.1]
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show 2 * δ - 1 + 1 = 2 * δ by ring]
  have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ (2 * δ) := Real.rpow_nonneg (by norm_num) _
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma norm_vertical_integral_split_le {g : ℝ → ℂ} {R δ M K : ℝ}
    (hR : 4 ≤ R) (hδ : 0 < δ) (hK : 0 ≤ K) (hcont : ContinuousOn g (Icc (-R) R))
    (hmid : ∀ t ∈ Icc (-4 : ℝ) 4, ‖g t‖ ≤ M)
    (htail : ∀ t : ℝ, 4 ≤ |t| → |t| ≤ R → ‖g t‖ ≤ K * |t| ^ (2 * δ - 1)) :
    ‖∫ t in -R..R, g t‖ ≤ 8 * M + K * R ^ (2 * δ) / δ := by
  have hsub1 : uIcc (-R) (-4) ⊆ Icc (-R) R := by
    rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)
  have hsub2 : uIcc (-4 : ℝ) 4 ⊆ Icc (-R) R := by
    rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by linarith) hR
  have hsub3 : uIcc (4 : ℝ) R ⊆ Icc (-R) R := by
    rw [uIcc_of_le hR]; exact Icc_subset_Icc (by linarith) le_rfl
  have hi1 : IntervalIntegrable g volume (-R) (-4) := (hcont.mono hsub1).intervalIntegrable
  have hi2 : IntervalIntegrable g volume (-4) 4 := (hcont.mono hsub2).intervalIntegrable
  have hi3 : IntervalIntegrable g volume 4 R := (hcont.mono hsub3).intervalIntegrable
  have hsplit : ∫ t in -R..R, g t =
      ((∫ t in -R..(-4), g t) + ∫ t in (-4 : ℝ)..4, g t) + ∫ t in (4 : ℝ)..R, g t := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have hmid_int : ‖∫ t in (-4 : ℝ)..4, g t‖ ≤ 8 * M :=
    (norm_integral_Icc_bound (by norm_num) hmid).trans_eq (by ring)
  have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ K * t ^ (2 * δ - 1)) volume 4 R :=
    ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [uIcc_of_le hR] at ht
      have ht_ne : t ≠ 0 := by linarith [ht.1]
      exact continuousWithinAt_const.mul
        ((continuousAt_id.rpow_const (Or.inl ht_ne)).continuousWithinAt)
  have htop : ‖∫ t in (4 : ℝ)..R, g t‖ ≤ K * (R ^ (2 * δ) / (2 * δ)) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le hR
      (Filter.Eventually.of_forall fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1]
        have h1 := htail t (by rw [abs_of_pos ht_pos]; exact ht.1.le)
          (by rw [abs_of_pos ht_pos]; exact ht.2)
        rwa [abs_of_pos ht_pos] at h1) hint_rpow
    rw [intervalIntegral.integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (integral_rpow_tail_le hR hδ) hK)
  have hbot : ‖∫ t in -R..(-4), g t‖ ≤ K * (R ^ (2 * δ) / (2 * δ)) := by
    have hcomp_eq : (∫ t in -R..(-4), g t) = ∫ t in (4 : ℝ)..R, g (-t) :=
      (intervalIntegral.integral_comp_neg (a := (4 : ℝ)) (b := R) (f := g)).symm
    rw [hcomp_eq]
    have hle := intervalIntegral.norm_integral_le_of_norm_le hR
      (Filter.Eventually.of_forall fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1]
        have h1 := htail (-t) (by rw [abs_neg, abs_of_pos ht_pos]; exact ht.1.le)
          (by rw [abs_neg, abs_of_pos ht_pos]; exact ht.2)
        rwa [abs_neg, abs_of_pos ht_pos] at h1) hint_rpow
    rw [intervalIntegral.integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (integral_rpow_tail_le hR hδ) hK)
  rw [hsplit]
  calc ‖((∫ t in -R..(-4), g t) + ∫ t in (-4 : ℝ)..4, g t) + ∫ t in (4 : ℝ)..R, g t‖
    _ ≤ ‖∫ t in -R..(-4), g t‖ + ‖∫ t in (-4 : ℝ)..4, g t‖ + ‖∫ t in (4 : ℝ)..R, g t‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ K * (R ^ (2 * δ) / (2 * δ)) + 8 * M + K * (R ^ (2 * δ) / (2 * δ)) := by gcongr
    _ = 8 * M + K * R ^ (2 * δ) / δ := by field_simp [hδ.ne']; ring

/-- Unified bound on the left vertical and top/bottom horizontal edges of the shifted rectangle
`[1/2 + δ, 3/2] × [-R, R]` (`R = x^2`) for any `F(s) = g(s) * y^s` bounded on `[-4, 4]` by `M0`
and on `4 ≤ |Im s| ≤ R` by `A * |Im s|^(2δ - 1) * y^(Re s)`. -/
private lemma norm_shifted_edges_generic_le {g : ℂ → ℂ} {x δ M₀ A : ℝ}
    (hx : 4 ≤ x) (hδ : 0 < δ) (hδ4 : δ < 1 / 4) (hM₀ : 0 ≤ M₀) (hA : 0 ≤ A)
    (hcont : ContinuousOn (fun t : ℝ ↦ g (((1 / 2 + δ : ℝ) : ℂ) + t * I) *
      ((((⌊x⌋₊ : ℝ) + 1 / 2 : ℝ) : ℂ) ^ (((1 / 2 + δ : ℝ) : ℂ) + t * I))) (Icc (-(x ^ 2)) (x ^ 2)))
    (hmid : ∀ t ∈ Icc (-4 : ℝ) 4, ‖g (((1 / 2 + δ : ℝ) : ℂ) + t * I)‖ ≤ M₀)
    (htail : ∀ s : ℂ, 1 / 2 + δ ≤ s.re → 4 ≤ |s.im| → |s.im| ≤ x ^ 2 →
      ‖g s‖ ≤ A * |s.im| ^ (2 * δ - 1)) :
    let y : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let R : ℝ := x ^ 2
    let σ₀ : ℝ := 1 / 2 + δ
    let F : ℂ → ℂ := fun s ↦ g s * (y : ℂ) ^ s
    ‖((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -R..R, F ((σ₀ : ℂ) + t * I)‖ +
      ‖(2 * (π : ℂ) * I)⁻¹ * ∫ u in σ₀..(3 / 2 : ℝ), F ((u : ℂ) + (-R : ℝ) * I)‖ +
      ‖(2 * (π : ℂ) * I)⁻¹ * ∫ u in σ₀..(3 / 2 : ℝ), F ((u : ℂ) + (R : ℝ) * I)‖ ≤
      ((2 * π)⁻¹ * 8 * (2 : ℝ) ^ σ₀ * M₀ +
        (2 * π)⁻¹ * ((2 : ℝ) ^ σ₀ / δ + 2 * (2 : ℝ) ^ (3 / 2 : ℝ)) * A) *
        x ^ ((1 / 2 : ℝ) + 5 * δ) := by
  intro y R σ₀ F
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hy4 : 4 ≤ y := halfInt_ge hx
  have hy_pos : 0 < y := by linarith
  have hy_le_2x : y ≤ 2 * x := (halfInt_le (by linarith : 0 ≤ x)).trans (by linarith)
  have hR4 : 4 ≤ R := by dsimp [R]; nlinarith
  have hR_pos : 0 < R := by linarith
  have hy_sig : y ^ σ₀ ≤ (2 : ℝ) ^ σ₀ * x ^ σ₀ :=
    (Real.rpow_le_rpow hy_pos.le hy_le_2x (by dsimp [σ₀]; linarith)).trans_eq
      (Real.mul_rpow zero_le_two hx_pos.le)
  have hRpow : R ^ (2 * δ) = x ^ (4 * δ) := by
    dsimp [R]; rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]; push_cast; ring_nf
  -- Left vertical integral
  have hmidF : ∀ t ∈ Icc (-4 : ℝ) 4, ‖F ((σ₀ : ℂ) + t * I)‖ ≤ M₀ * y ^ σ₀ := fun t ht ↦ by
    dsimp only [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    exact mul_le_mul_of_nonneg_right (hmid t ht) (Real.rpow_nonneg hy_pos.le _)
  have htailF : ∀ t : ℝ, 4 ≤ |t| → |t| ≤ R →
      ‖F ((σ₀ : ℂ) + t * I)‖ ≤ (A * y ^ σ₀) * |t| ^ (2 * δ - 1) :=
    fun t h4 hle ↦ by
      dsimp only [F]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      have hgt := htail ((σ₀ : ℂ) + t * I) (by simp [σ₀]) (by simpa using h4) (by simpa using hle)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at hgt ⊢
      exact (mul_le_mul_of_nonneg_right hgt (Real.rpow_nonneg hy_pos.le _)).trans_eq (by ring)
  have hleft_raw := norm_vertical_integral_split_le hR4 hδ (by positivity) hcont hmidF htailF
  have h1 : 8 * (M₀ * y ^ σ₀) ≤ 8 * (2 : ℝ) ^ σ₀ * M₀ * x ^ ((1 / 2 : ℝ) + 5 * δ) := by
    have hx_le : x ^ σ₀ ≤ x ^ ((1 / 2 : ℝ) + 5 * δ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [σ₀]; linarith)
    calc 8 * (M₀ * y ^ σ₀) ≤ 8 * (M₀ * ((2 : ℝ) ^ σ₀ * x ^ ((1 / 2 : ℝ) + 5 * δ))) := by
          gcongr; exact hy_sig.trans (mul_le_mul_of_nonneg_left hx_le (by positivity))
      _ = 8 * (2 : ℝ) ^ σ₀ * M₀ * x ^ ((1 / 2 : ℝ) + 5 * δ) := by ring
  have h2 : A * y ^ σ₀ * R ^ (2 * δ) / δ ≤
      ((2 : ℝ) ^ σ₀ / δ) * A * x ^ ((1 / 2 : ℝ) + 5 * δ) := by
    have hRy : y ^ σ₀ * R ^ (2 * δ) ≤ (2 : ℝ) ^ σ₀ * x ^ ((1 / 2 : ℝ) + 5 * δ) := by
      calc y ^ σ₀ * R ^ (2 * δ) ≤ ((2 : ℝ) ^ σ₀ * x ^ σ₀) * x ^ (4 * δ) := by
            rw [← hRpow]; exact mul_le_mul_of_nonneg_right hy_sig (Real.rpow_nonneg hR_pos.le _)
        _ = (2 : ℝ) ^ σ₀ * x ^ (σ₀ + 4 * δ) := by rw [mul_assoc, ← Real.rpow_add hx_pos]
        _ = (2 : ℝ) ^ σ₀ * x ^ ((1 / 2 : ℝ) + 5 * δ) := by dsimp [σ₀]; ring_nf
    calc A * y ^ σ₀ * R ^ (2 * δ) / δ = (A / δ) * (y ^ σ₀ * R ^ (2 * δ)) := by ring
      _ ≤ (A / δ) * ((2 : ℝ) ^ σ₀ * x ^ ((1 / 2 : ℝ) + 5 * δ)) :=
          mul_le_mul_of_nonneg_left hRy (by positivity)
      _ = ((2 : ℝ) ^ σ₀ / δ) * A * x ^ ((1 / 2 : ℝ) + 5 * δ) := by ring
  have hleft_bd : ‖((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -R..R, F ((σ₀ : ℂ) + t * I)‖ ≤
        ((2 * π)⁻¹ * 8 * (2 : ℝ) ^ σ₀ * M₀ + (2 * π)⁻¹ * ((2 : ℝ) ^ σ₀ / δ) * A) *
          x ^ ((1 / 2 : ℝ) + 5 * δ) := by
    rw [norm_mul, norm_inv_two_pi_eq]
    exact (mul_le_mul_of_nonneg_left (hleft_raw.trans (add_le_add h1 h2)) (by positivity)).trans_eq
      (by ring)
  -- Horizontal integrals
  have hhoriz : ∀ εsign : ℝ, |εsign| = 1 →
      ‖(2 * (π : ℂ) * I)⁻¹ * ∫ u in σ₀..(3 / 2 : ℝ), F ((u : ℂ) + (εsign * R : ℝ) * I)‖ ≤
        (2 * π)⁻¹ * (2 : ℝ) ^ (3 / 2 : ℝ) * A * x ^ ((1 / 2 : ℝ) + 5 * δ) := by
    intro εsign hsign
    have habs_R : |εsign * R| = R := by rw [abs_mul, hsign, one_mul, abs_of_pos hR_pos]
    have hbd : ∀ u ∈ Icc σ₀ (3 / 2 : ℝ),
        ‖F ((u : ℂ) + (εsign * R : ℝ) * I)‖ ≤ A * R ^ (2 * δ - 1) * y ^ (3 / 2 : ℝ) := fun u hu ↦ by
      dsimp only [F]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      have hgt := htail ((u : ℂ) + (εsign * R : ℝ) * I) (by simpa [σ₀] using hu.1)
        (by simpa [habs_R] using hR4) (by simpa [habs_R] using le_rfl)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add, habs_R] at hgt ⊢
      exact mul_le_mul hgt (Real.rpow_le_rpow_of_exponent_le (by linarith) hu.2)
        (Real.rpow_nonneg hy_pos.le _) (by positivity)
    have hraw1 := (norm_integral_Icc_bound (by dsimp [σ₀]; linarith : σ₀ ≤ 3 / 2) hbd).trans
      (mul_le_of_le_one_right (by positivity) (by dsimp [σ₀]; linarith))
    have hy32 : y ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) :=
      (Real.rpow_le_rpow hy_pos.le hy_le_2x (by norm_num)).trans_eq
        (Real.mul_rpow zero_le_two hx_pos.le)
    have hRpow' : R ^ (2 * δ - 1) = x ^ (4 * δ - 2) := by
      dsimp [R]; rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]; push_cast; ring_nf
    have hRy : R ^ (2 * δ - 1) * y ^ (3 / 2 : ℝ) ≤
        (2 : ℝ) ^ (3 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) + 5 * δ) := by
      calc R ^ (2 * δ - 1) * y ^ (3 / 2 : ℝ)
          ≤ x ^ (4 * δ - 2) * ((2 : ℝ) ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ)) := by
            rw [← hRpow']; exact mul_le_mul_of_nonneg_left hy32 (Real.rpow_nonneg hR_pos.le _)
        _ = (2 : ℝ) ^ (3 / 2 : ℝ) * x ^ ((4 * δ - 2) + 3 / 2) := by
            rw [← mul_assoc, mul_comm (x ^ _), mul_assoc, ← Real.rpow_add hx_pos]
        _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) + 5 * δ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
              (by positivity)
    rw [norm_mul, norm_inv_two_pi_I_eq]
    calc (2 * π)⁻¹ * ‖∫ u in σ₀..(3 / 2 : ℝ), F ((u : ℂ) + (εsign * R : ℝ) * I)‖
        ≤ (2 * π)⁻¹ * (A * (R ^ (2 * δ - 1) * y ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hraw1.trans_eq (by ring)) (by positivity)
      _ ≤ (2 * π)⁻¹ * (A * ((2 : ℝ) ^ (3 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) + 5 * δ))) := by gcongr
      _ = (2 * π)⁻¹ * (2 : ℝ) ^ (3 / 2 : ℝ) * A * x ^ ((1 / 2 : ℝ) + 5 * δ) := by ring
  have hbot := hhoriz (-1) (by norm_num)
  have htop := hhoriz 1 (by norm_num)
  simp only [neg_one_mul, one_mul] at hbot htop
  exact (add_le_add (add_le_add hleft_bd hbot) htop).trans_eq (by ring)

private lemma exists_compact_vertical_bound_Ak (hRH : RiemannHypothesis)
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hσ₀1 : σ₀ < 1) :
    ∃ C₀ M₀ : ℝ, 0 < C₀ ∧ 0 < M₀ ∧
      ∀ k : ℕ, ∀ t ∈ Icc (-4 : ℝ) 4,
        ‖laurentIntegrand k ((σ₀ : ℂ) + t * I)‖ ≤ C₀ * M₀ ^ (k - 1) := by
  have hseg_sub : (fun t : ℝ ↦ (σ₀ : ℂ) + t * I) '' Icc (-4 : ℝ) 4 ⊆
      {s : ℂ | 1 / 2 < s.re} \ {1} := by
    rintro s ⟨t, _, rfl⟩; refine ⟨by simpa using hσ₀, fun h1 ↦ ?_⟩
    have := congrArg Complex.re h1; simp at this; linarith
  have hopen : IsOpen ({s : ℂ | 1 / 2 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hld := differentiableOn_logDeriv_riemannZeta_of_RH hRH
  have hζ : DifferentiableOn ℂ riemannZeta ({s : ℂ | 1 / 2 < s.re} \ {1}) := fun s hs ↦
    (differentiableAt_riemannZeta hs.2).differentiableWithinAt
  have hcomp : IsCompact ((fun t : ℝ ↦ (σ₀ : ℂ) + t * I) '' Icc (-4 : ℝ) 4) :=
    isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  obtain ⟨C₁, hC₁⟩ := hcomp.exists_bound_of_continuousOn
    ((((hld.deriv hopen).mul (hζ.pow 2)).div differentiableOn_id
      fun _ hs ↦ mem_halfStrip_ne_zero hs).continuousOn.mono hseg_sub)
  obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn (hld.continuousOn.mono hseg_sub)
  refine ⟨max C₁ 1, max M₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun k t ht ↦ ?_⟩
  have hmem : (σ₀ : ℂ) + t * I ∈ (fun u : ℝ ↦ (σ₀ : ℂ) + u * I) '' Icc (-4 : ℝ) 4 := ⟨t, ht, rfl⟩
  have hsplit : laurentIntegrand k ((σ₀ : ℂ) + t * I) =
      (deriv (logDeriv riemannZeta) ((σ₀ : ℂ) + t * I) *
        riemannZeta ((σ₀ : ℂ) + t * I) ^ 2 / ((σ₀ : ℂ) + t * I)) *
      (-logDeriv riemannZeta ((σ₀ : ℂ) + t * I)) ^ (k - 1) := by rw [laurentIntegrand_def]; ring
  rw [hsplit, norm_mul, norm_pow, norm_neg]
  exact mul_le_mul ((hC₁ _ hmem).trans (le_max_left _ _))
    (pow_le_pow_left₀ (norm_nonneg _) ((hM₁ _ hmem).trans (le_max_left _ _)) _)
    (pow_nonneg (norm_nonneg _) _) (le_trans zero_le_one (le_max_right _ _))

/-! ### 6. Half-integer shift of the main terms -/

private lemma abs_u_log_pow_div_factorial_sub_le {x y : ℝ} (hx : 4 ≤ x) (hy : 4 ≤ y)
    (hxy : |y - x| ≤ 1 / 2) (hy_le : y ≤ x + 1) (m : ℕ) :
    |y * (Real.log y) ^ m / (m.factorial : ℝ) - x * (Real.log x) ^ m / (m.factorial : ℝ)| ≤
      (Real.log (x + 1)) ^ m / (m.factorial : ℝ) +
        (if m = 0 then 0 else (Real.log (x + 1)) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
  set a : ℝ := min y x
  set b : ℝ := max y x
  have ha4 : 4 ≤ a := le_min hy hx
  have hb_le : b ≤ x + 1 := max_le hy_le (by linarith)
  set f : ℝ → ℝ := fun u ↦ u * (Real.log u) ^ m / (m.factorial : ℝ)
  set B : ℝ := (Real.log (x + 1)) ^ m / (m.factorial : ℝ) +
    (if m = 0 then 0 else (Real.log (x + 1)) ^ (m - 1) / ((m - 1).factorial : ℝ))
  have hlog_ge0 : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
  have hB_nn : 0 ≤ B := by dsimp only [B]; split_ifs <;> positivity
  have hderiv : ∀ u ∈ Icc a b,
      HasDerivAt f ((Real.log u) ^ m / (m.factorial : ℝ) +
        (if m = 0 then 0 else (Real.log u) ^ (m - 1) / ((m - 1).factorial : ℝ))) u := by
    intro u hu
    have hu_pos : 0 < u := by linarith [ha4, hu.1]
    have hpow_d : HasDerivAt (fun v ↦ (Real.log v) ^ m)
        ((m : ℝ) * (Real.log u) ^ (m - 1) * u⁻¹) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_pow m (Real.log u)).comp u (Real.hasDerivAt_log hu_pos.ne')
    refine (((hasDerivAt_id' u).mul hpow_d).div_const (m.factorial : ℝ)).congr_deriv ?_
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, one_mul,
        Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m' : ℝ) + 1) ≠ 0 := by positivity
      have hmf : (m'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast; field_simp [hu_pos.ne', hm1, hmf]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (s := Icc a b)
    (f' := fun u ↦ (Real.log u) ^ m / (m.factorial : ℝ) +
      (if m = 0 then 0 else (Real.log u) ^ (m - 1) / ((m - 1).factorial : ℝ)))
    (C := B) (fun u hu ↦ (hderiv u hu).hasDerivWithinAt) (fun u hu ↦ by
      have hu4 : 4 ≤ u := ha4.trans hu.1
      have hlu_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
      have hlu_le : Real.log u ≤ Real.log (x + 1) :=
        Real.log_le_log (by linarith) (hu.2.trans hb_le)
      rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
      dsimp only [B]; split_ifs <;> gcongr)
    (convex_Icc a b) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt.trans ((mul_le_mul_of_nonneg_left (hxy.trans (by norm_num)) hB_nn).trans_eq
    (mul_one B))

private lemma sum_inv_pow_mul_log_pow_div_fac_le {ρ x : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (hx : 4 ≤ x) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        ρ⁻¹ ^ j * ((Real.log (x + 1)) ^ (n - j) / ((n - j).factorial : ℝ)) ≤
      ρ⁻¹ ^ n * (x + 1) ^ (1 / 4 : ℝ) := by
  have hrew :
      ∑ j ∈ Finset.range (n + 1),
          ρ⁻¹ ^ j * ((Real.log (x + 1)) ^ (n - j) / ((n - j).factorial : ℝ)) =
        ρ⁻¹ ^ n * ∑ j ∈ Finset.range (n + 1),
          (ρ * Real.log (x + 1)) ^ (n - j) / ((n - j).factorial : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : ρ⁻¹ ^ n * ρ ^ (n - j) = ρ⁻¹ ^ j := by
      have hadd : j + (n - j) = n := Nat.add_sub_of_le hjn
      calc ρ⁻¹ ^ n * ρ ^ (n - j) = ρ⁻¹ ^ (j + (n - j)) * ρ ^ (n - j) := by rw [hadd]
        _ = ρ⁻¹ ^ j * (ρ⁻¹ * ρ) ^ (n - j) := by rw [pow_add, mul_pow]; ring
        _ = ρ⁻¹ ^ j := by rw [inv_mul_cancel₀ hρ.ne', one_pow, mul_one]
    rw [mul_pow, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, hpow]
  rw [hrew]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hrev :
      ∑ j ∈ Finset.range (n + 1), (ρ * Real.log (x + 1)) ^ (n - j) / ((n - j).factorial : ℝ) =
        ∑ m ∈ Finset.range (n + 1), (ρ * Real.log (x + 1)) ^ m / (m.factorial : ℝ) := by
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨n - m, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hrev]
  have hnn : 0 ≤ ρ * Real.log (x + 1) := mul_nonneg hρ.le (Real.log_nonneg (by linarith))
  have hhas : HasSum (fun m : ℕ ↦ (ρ * Real.log (x + 1)) ^ m / (m.factorial : ℝ))
      (Real.exp (ρ * Real.log (x + 1))) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  calc ∑ m ∈ Finset.range (n + 1), (ρ * Real.log (x + 1)) ^ m / (m.factorial : ℝ)
      ≤ Real.exp (ρ * Real.log (x + 1)) :=
        (hhas.summable.sum_le_tsum (Finset.range (n + 1)) (fun _ _ ↦ by positivity)).trans_eq
          hhas.tsum_eq
    _ = (x + 1) ^ ρ := by rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    _ ≤ (x + 1) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hρ4

private lemma abs_mainTermAk_sub_halfInt_le {C₀ M r₀ : ℝ}
    (hC₀ : 0 < C₀) (hM : 0 < M) (hr₀ : 0 < r₀)
    (hbound : ∀ k, 1 ≤ k → ∀ ℓ, |laurentCoeff k ℓ| ≤ C₀ * M ^ (k - 1) * r₀⁻¹ ^ ℓ)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 4 ≤ x) :
    let ρ : ℝ := min r₀ (1 / 4)
    |mainTermAk k ((⌊x⌋₊ : ℝ) + 1 / 2) - mainTermAk k x| ≤
      2 * C₀ * (1 + ρ) * ρ⁻¹ ^ 3 * (M * ρ⁻¹) ^ (k - 1) * (x + 1) ^ (1 / 4 : ℝ) := by
  intro ρ
  set y : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
  have hρ_pos : 0 < ρ := lt_min hr₀ (by norm_num)
  have hρ_le_r₀ : ρ ≤ r₀ := min_le_left _ _
  have hρ_le_qtr : ρ ≤ 1 / 4 := min_le_right _ _
  have hinv_le : r₀⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ_pos hρ_le_r₀
  have hy4 : 4 ≤ y := halfInt_ge hx
  have hxy_abs : |y - x| ≤ 1 / 2 := halfInt_sub_abs_le (by linarith)
  have hy_le : y ≤ x + 1 := (halfInt_le (by linarith : 0 ≤ x)).trans (by linarith)
  have hmain_sub :
      mainTermAk k y - mainTermAk k x = ∑ j ∈ Finset.range (k + 3), laurentCoeff k j *
          (y * (Real.log y) ^ (k + 2 - j) / ((k + 2 - j).factorial : ℝ) -
            x * (Real.log x) ^ (k + 2 - j) / ((k + 2 - j).factorial : ℝ)) := by
    rw [mainTermAk_def, mainTermAk_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum1 := sum_inv_pow_mul_log_pow_div_fac_le hρ_pos hρ_le_qtr hx (k + 2)
  have hsum2 :
      ∑ j ∈ Finset.range (k + 3), ρ⁻¹ ^ j * (if k + 2 - j = 0 then 0
            else (Real.log (x + 1)) ^ (k + 2 - j - 1) / ((k + 2 - j - 1).factorial : ℝ)) ≤
        ρ⁻¹ ^ (k + 1) * (x + 1) ^ (1 / 4 : ℝ) := by
    rw [Finset.sum_range_succ, Nat.sub_self, ite_eq_left rfl, mul_zero, add_zero]
    have hcongr :
        ∑ j ∈ Finset.range (k + 2), ρ⁻¹ ^ j * (if k + 2 - j = 0 then 0
              else (Real.log (x + 1)) ^ (k + 2 - j - 1) / ((k + 2 - j - 1).factorial : ℝ)) =
          ∑ j ∈ Finset.range (k + 2),
            ρ⁻¹ ^ j * ((Real.log (x + 1)) ^ (k + 1 - j) / ((k + 1 - j).factorial : ℝ)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjk : j < k + 2 := Finset.mem_range.mp hj
        rw [ite_eq_right (by omega), show k + 2 - j - 1 = k + 1 - j by omega]
    rw [hcongr]; exact sum_inv_pow_mul_log_pow_div_fac_le hρ_pos hρ_le_qtr hx (k + 1)
  rw [hmain_sub]
  calc |∑ j ∈ Finset.range (k + 3), laurentCoeff k j *
          (y * (Real.log y) ^ (k + 2 - j) / ((k + 2 - j).factorial : ℝ) -
            x * (Real.log x) ^ (k + 2 - j) / ((k + 2 - j).factorial : ℝ))|
      ≤ ∑ j ∈ Finset.range (k + 3), |laurentCoeff k j| *
            |y * (Real.log y) ^ (k + 2 - j) / ((k + 2 - j).factorial : ℝ) -
              x * (Real.log x) ^ (k + 2 - j) / ((k + 2 - j).factorial : ℝ)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ j ∈ Finset.range (k + 3), (C₀ * M ^ (k - 1) * ρ⁻¹ ^ j) *
            ((Real.log (x + 1)) ^ (k + 2 - j) / ((k + 2 - j).factorial : ℝ) +
              (if k + 2 - j = 0 then 0
                else (Real.log (x + 1)) ^ (k + 2 - j - 1) / ((k + 2 - j - 1).factorial : ℝ))) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul ((hbound k hk j).trans (by gcongr))
            (abs_u_log_pow_div_factorial_sub_le hx hy4 hxy_abs hy_le (k + 2 - j))
            (abs_nonneg _) (by positivity)
    _ = C₀ * M ^ (k - 1) * ((∑ j ∈ Finset.range (k + 3),
              ρ⁻¹ ^ j * ((Real.log (x + 1)) ^ (k + 2 - j) / ((k + 2 - j).factorial : ℝ))) +
           (∑ j ∈ Finset.range (k + 3), ρ⁻¹ ^ j * (if k + 2 - j = 0 then 0
                else (Real.log (x + 1)) ^ (k + 2 - j - 1) / ((k + 2 - j - 1).factorial : ℝ)))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C₀ * M ^ (k - 1) *
          (ρ⁻¹ ^ (k + 2) * (x + 1) ^ (1 / 4 : ℝ) + ρ⁻¹ ^ (k + 1) * (x + 1) ^ (1 / 4 : ℝ)) := by
        gcongr
    _ = C₀ * (1 + ρ) * ρ⁻¹ ^ 3 * (M * ρ⁻¹) ^ (k - 1) * (x + 1) ^ (1 / 4 : ℝ) := by
        have hk2 : k + 2 = (k - 1) + 3 := by omega
        have hk1 : k + 1 = (k - 1) + 2 := by omega
        rw [hk2, hk1, pow_add, pow_add, mul_pow]
        have hρinv : ρ⁻¹ ^ 2 = ρ * ρ⁻¹ ^ 3 := by field_simp [hρ_pos.ne']
        rw [hρinv]; ring
    _ ≤ 2 * C₀ * (1 + ρ) * ρ⁻¹ ^ 3 * (M * ρ⁻¹) ^ (k - 1) * (x + 1) ^ (1 / 4 : ℝ) := by
        linarith [show 0 ≤ C₀ * (1 + ρ) * ρ⁻¹ ^ 3 * (M * ρ⁻¹) ^ (k - 1) * (x + 1) ^ (1 / 4 : ℝ) by
          positivity]

private lemma abs_mainTermJ0_sub_halfInt_le {x : ℝ} (hx : 4 ≤ x) :
    let P : ℝ → ℝ := fun u ↦ u * (-(1 / 2) * (Real.log u) ^ 2 +
      (1 - Real.eulerMascheroniConstant) * Real.log u + (-1 + Real.eulerMascheroniConstant))
    |P ((⌊x⌋₊ : ℝ) + 1 / 2) - P x| ≤
      (1 + |1 - Real.eulerMascheroniConstant| + |Real.eulerMascheroniConstant|) *
        (Real.log (x + 1)) ^ 2 + 4 * (1 + |Real.eulerMascheroniConstant|) := by
  intro P
  set y : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
  have hy4 : 4 ≤ y := halfInt_ge hx
  have hxy : |y - x| ≤ 1 / 2 := halfInt_sub_abs_le (by linarith)
  have hy_le : y ≤ x + 1 := (halfInt_le (by linarith : 0 ≤ x)).trans (by linarith)
  have hlog1 : 1 ≤ Real.log (x + 1) := one_le_log_of_four_le (by linarith)
  have h1 := abs_u_log_pow_div_factorial_sub_le hx hy4 hxy hy_le 1
  have h2 := abs_u_log_pow_div_factorial_sub_le hx hy4 hxy hy_le 2
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, div_one, one_ne_zero, Nat.sub_self, OfNat.ofNat_ne_zero,
    show 2 - 1 = 1 by rfl, ↓reduceIte] at h1 h2
  have hdiff : P y - P x = -(y * (Real.log y) ^ 2 / 2 - x * (Real.log x) ^ 2 / 2) +
        (1 - Real.eulerMascheroniConstant) * (y * Real.log y - x * Real.log x) +
        (-1 + Real.eulerMascheroniConstant) * (y - x) := by dsimp [P]; ring
  rw [hdiff]
  have htri : |-(y * (Real.log y) ^ 2 / 2 - x * (Real.log x) ^ 2 / 2) +
          (1 - Real.eulerMascheroniConstant) * (y * Real.log y - x * Real.log x) +
          (-1 + Real.eulerMascheroniConstant) * (y - x)| ≤
        |y * (Real.log y) ^ 2 / 2 - x * (Real.log x) ^ 2 / 2| +
          |1 - Real.eulerMascheroniConstant| * |y * Real.log y - x * Real.log x| +
          |-1 + Real.eulerMascheroniConstant| * |y - x| :=
    ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans_eq
      (by rw [abs_neg, abs_mul, abs_mul])
  have h1g : |-1 + Real.eulerMascheroniConstant| ≤ 1 + |Real.eulerMascheroniConstant| :=
    (abs_add_le _ _).trans_eq (by norm_num)
  have h_t1 : |y * (Real.log y) ^ 2 / 2 - x * (Real.log x) ^ 2 / 2| ≤
      (Real.log (x + 1)) ^ 2 + 2 := h2.trans (by nlinarith)
  have h_t2 : |1 - Real.eulerMascheroniConstant| * |y * Real.log y - x * Real.log x| ≤
      |1 - Real.eulerMascheroniConstant| * ((Real.log (x + 1)) ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left (h1.trans (by nlinarith)) (abs_nonneg _)
  have h_t3 : |-1 + Real.eulerMascheroniConstant| * |y - x| ≤
      (1 + |Real.eulerMascheroniConstant|) * 1 :=
    mul_le_mul h1g (hxy.trans (by norm_num)) (abs_nonneg _) (by positivity)
  have h1g' : |1 - Real.eulerMascheroniConstant| ≤ 1 + |Real.eulerMascheroniConstant| :=
    (abs_sub _ _).trans_eq (by norm_num)
  nlinarith [abs_nonneg Real.eulerMascheroniConstant, abs_nonneg (1 - Real.eulerMascheroniConstant)]

/-! ### 7. Quantitative Perron theorem for `partialSumAk` under RH -/

private lemma LSeries_aCoeff_mul_divisorCount_three_halves_le :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
      ∀ k : ℕ, 1 ≤ k →
        (LSeries (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) (3 / 2 : ℂ)).re ≤
          C * M ^ (k - 1) := by
  set s₀ : ℂ := (3 / 2 : ℂ)
  have hs₀ : 1 < s₀.re := by simp [s₀]; norm_num
  refine ⟨max (‖deriv (logDeriv riemannZeta) s₀‖ * ‖riemannZeta s₀‖ ^ 2) 1,
    max ‖logDeriv riemannZeta s₀‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun k hk ↦ ?_⟩
  calc (LSeries (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) s₀).re
      ≤ ‖LSeries (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) s₀‖ := Complex.re_le_norm _
    _ = ‖deriv (logDeriv riemannZeta) s₀ * (-logDeriv riemannZeta s₀) ^ (k - 1) *
          riemannZeta s₀ ^ 2‖ := by rw [LSeries_aCoeff_mul_divisorCount hk hs₀]
    _ = (‖deriv (logDeriv riemannZeta) s₀‖ * ‖riemannZeta s₀‖ ^ 2) *
          ‖logDeriv riemannZeta s₀‖ ^ (k - 1) := by
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_pow]; ring
    _ ≤ max (‖deriv (logDeriv riemannZeta) s₀‖ * ‖riemannZeta s₀‖ ^ 2) 1 *
          max ‖logDeriv riemannZeta s₀‖ 1 ^ (k - 1) :=
        mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
          (pow_nonneg (norm_nonneg _) _) (le_trans zero_le_one (le_max_right _ _))

private lemma halfInt_rpow_five_halves_div_sq_le {x ε : ℝ} (hx : 4 ≤ x) (hε : 0 < ε) :
    ((⌊x⌋₊ : ℝ) + 1 / 2) ^ ((3 / 2 : ℝ) + 1) / x ^ 2 ≤
      (2 : ℝ) ^ (5 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) + ε) := by
  have hx_pos : 0 < x := by linarith
  have hy_le : (⌊x⌋₊ : ℝ) + 1 / 2 ≤ 2 * x := by linarith [halfInt_le (by linarith : 0 ≤ x)]
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]
  calc ((⌊x⌋₊ : ℝ) + 1 / 2) ^ (5 / 2 : ℝ) / x ^ 2
      ≤ (2 * x) ^ (5 / 2 : ℝ) / x ^ (2 : ℝ) := by rw [Real.rpow_two]; gcongr
    _ = (2 : ℝ) ^ (5 / 2 : ℝ) * (x ^ (5 / 2 : ℝ) / x ^ (2 : ℝ)) := by
        rw [Real.mul_rpow zero_le_two hx_pos.le]; ring
    _ = (2 : ℝ) ^ (5 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_sub hx_pos, show (5 / 2 : ℝ) - 2 = 1 / 2 by norm_num]
    _ ≤ (2 : ℝ) ^ (5 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
          (by positivity)

private lemma norm_laurentIntegrand_tail_le {k : ℕ} (hk : 1 ≤ k) {x δ α C₁ C₂ Cζ B : ℝ}
    (hx : 4 ≤ x) (hα0 : 0 < α) (hα1 : α < 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hCζ : 0 < Cζ)
    (hδ : 0 < δ) (hB1 : 1 ≤ B) (h2C1_B : 2 * C₁ ≤ B)
    (hld : ∀ s : ℂ, 1 / 2 + δ ≤ s.re → 4 ≤ |s.im| →
      ‖logDeriv riemannZeta s‖ ≤ C₁ * (Real.log |s.im|) ^ α)
    (hdld : ∀ s : ℂ, 1 / 2 + δ ≤ s.re → 4 ≤ |s.im| →
      ‖deriv (logDeriv riemannZeta) s‖ ≤ C₂ * (Real.log |s.im|) ^ α)
    (hζ : ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| → ‖riemannZeta s‖ ≤ Cζ * |s.im| ^ δ)
    {s : ℂ} (hre : 1 / 2 + δ ≤ s.re) (him : 4 ≤ |s.im|) (hle : |s.im| ≤ x ^ 2) :
    ‖laurentIntegrand k s‖ ≤
      (2 * C₂ * Cζ ^ 2 * (B * (Real.log x) ^ α) ^ k) * |s.im| ^ (2 * δ - 1) := by
  have him_pos : 0 < |s.im| := by linarith
  have hlogx1 : 1 ≤ Real.log x := one_le_log_of_four_le hx
  have hlogR_pow : (Real.log (x ^ 2)) ^ α ≤ 2 * (Real.log x) ^ α := by
    rw [show Real.log (x ^ 2) = 2 * Real.log x by rw [Real.log_pow]; push_cast; ring,
      Real.mul_rpow zero_le_two (by linarith)]
    exact mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1.le)
      (by positivity)
  have hlogt_le : (Real.log |s.im|) ^ α ≤ 2 * (Real.log x) ^ α :=
    (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hle)
      hα0.le).trans hlogR_pow
  have hC1_le : C₁ * (Real.log |s.im|) ^ α ≤ B * (Real.log x) ^ α := by
    calc C₁ * (Real.log |s.im|) ^ α ≤ C₁ * (2 * (Real.log x) ^ α) :=
          mul_le_mul_of_nonneg_left hlogt_le hC₁.le
      _ = (2 * C₁) * (Real.log x) ^ α := by ring
      _ ≤ B * (Real.log x) ^ α := by gcongr
  have h3sq : ‖riemannZeta s‖ ^ 2 ≤ Cζ ^ 2 * |s.im| ^ (2 * δ) := by
    have h3 := hζ s (by linarith) (by linarith)
    calc ‖riemannZeta s‖ ^ 2 ≤ (Cζ * |s.im| ^ δ) ^ 2 := by gcongr
      _ = Cζ ^ 2 * (|s.im| ^ δ) ^ (2 : ℕ) := by ring
      _ = Cζ ^ 2 * |s.im| ^ (2 * δ) := by
          rw [← Real.rpow_natCast (|s.im| ^ δ) 2, ← Real.rpow_mul him_pos.le]; push_cast; ring_nf
  have hinv : ‖s‖⁻¹ ≤ |s.im| ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; exact inv_anti₀ him_pos (Complex.abs_im_le_norm s)
  have h1' : ‖deriv (logDeriv riemannZeta) s‖ ≤ C₂ * (2 * (Real.log x) ^ α) :=
    (hdld s hre him).trans (mul_le_mul_of_nonneg_left hlogt_le hC₂.le)
  have h2 : ‖logDeriv riemannZeta s‖ ^ (k - 1) ≤ (B * (Real.log x) ^ α) ^ (k - 1) :=
    pow_le_pow_left₀ (norm_nonneg _) ((hld s hre him).trans hC1_le) (k - 1)
  have hp1 : 0 ≤ C₂ * (2 * (Real.log x) ^ α) := by positivity
  have hp2 : 0 ≤ (B * (Real.log x) ^ α) ^ (k - 1) := by positivity
  have hp3 : 0 ≤ Cζ ^ 2 * |s.im| ^ (2 * δ) := by positivity
  have hBk : (B * (Real.log x) ^ α) ^ (k - 1) * (Real.log x) ^ α ≤ (B * (Real.log x) ^ α) ^ k := by
    calc _ ≤ (B * (Real.log x) ^ α) ^ (k - 1) * (B * (Real.log x) ^ α) := by
          gcongr; exact le_mul_of_one_le_left (by positivity) hB1
      _ = (B * (Real.log x) ^ α) ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [laurentIntegrand_def, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_pow,
    div_eq_mul_inv]
  calc ‖deriv (logDeriv riemannZeta) s‖ * ‖logDeriv riemannZeta s‖ ^ (k - 1) *
          ‖riemannZeta s‖ ^ 2 * ‖s‖⁻¹
      ≤ (C₂ * (2 * (Real.log x) ^ α)) * (B * (Real.log x) ^ α) ^ (k - 1) *
          (Cζ ^ 2 * |s.im| ^ (2 * δ)) * |s.im| ^ (-1 : ℝ) := by gcongr
    _ = 2 * C₂ * Cζ ^ 2 * ((B * (Real.log x) ^ α) ^ (k - 1) * (Real.log x) ^ α) *
          |s.im| ^ (2 * δ - 1) := by
        rw [show 2 * δ - 1 = 2 * δ + (-1) by ring, Real.rpow_add him_pos]; ring
    _ ≤ (2 * C₂ * Cζ ^ 2 * (B * (Real.log x) ^ α) ^ k) * |s.im| ^ (2 * δ - 1) := by
        have hnn : 0 ≤ |s.im| ^ (2 * δ - 1) := Real.rpow_nonneg him_pos.le _; gcongr

/-- **Quantitative Perron evaluation of `A_k(x)` under `RiemannHypothesis`**:
for every `ε > 0`, there exist `α ∈ (0, 1)` and constants `C, B > 0` (independent of `k` and `x`)
such that for all `k ≥ 1` and all `x ≥ 4`,
`|partialSumAk k x - mainTermAk k x| ≤ C * (B * (Real.log x) ^ α) ^ k * x ^ (1 / 2 + ε)`. -/
theorem partialSumAk_error_quant_of_rh (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ, 4 ≤ x →
        |partialSumAk k x - mainTermAk k x| ≤
          C * (B * (Real.log x) ^ α) ^ k * x ^ ((1 / 2 : ℝ) + ε) := by
  set δ : ℝ := min (ε / 6) (1 / 12)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 6 := min_le_left _ _
  have hδ_le_12 : δ ≤ 1 / 12 := min_le_right _ _
  set σ₀ : ℝ := 1 / 2 + δ
  have hσ₀_gt : 1 / 2 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt1 : σ₀ < 1 := by dsimp [σ₀]; linarith
  obtain ⟨α, hα0, hα1, C₁, C₂, hC₁, hC₂, hld, hdld⟩ :=
    exists_norm_logDeriv_and_deriv_le_of_RH hRH hσ₀_gt
  obtain ⟨Cζ, hCζ, hζ⟩ := hRH.exists_norm_riemannZeta_le_of_half_le_re hδ_pos
  obtain ⟨Ccomp, Mcomp, hCcomp, hMcomp, hcomp⟩ :=
    exists_compact_vertical_bound_Ak hRH hσ₀_gt hσ₀_lt1
  obtain ⟨CL, ML, hCL, hML, hL32⟩ := LSeries_aCoeff_mul_divisorCount_three_halves_le
  obtain ⟨C₀, M₀, r₀, hC₀, hM₀, hr₀, hcoeff_bd⟩ := exists_abs_laurentCoeff_le
  obtain ⟨r₁, hr₁, hr₁1, hζ₁⟩ := exists_pos_radius_riemannZeta₁_ne_zero
  set r : ℝ := min r₁ ((1 - σ₀) / 2)
  have hr_pos : 0 < r := lt_min hr₁ (by linarith)
  have hr_le_r₁ : r ≤ r₁ := min_le_left _ _
  have hr_lt1 : r < 1 := hr_le_r₁.trans_lt hr₁1
  have hr_lt_σ : r < 1 - σ₀ := (min_le_right _ _).trans_lt (by linarith)
  set ρ : ℝ := min r₀ (1 / 4)
  have hρ_pos : 0 < ρ := lt_min hr₀ (by norm_num)
  set B : ℝ := max 1 (max ML (max Mcomp (max (2 * C₁) (M₀ * ρ⁻¹))))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hML_B : ML ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hMcomp_B : Mcomp ≤ B :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2C1_B : 2 * C₁ ≤ B := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hM0ρ_B : M₀ * ρ⁻¹ ≤ B := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  set K_trunc : ℝ := 4 * (2 : ℝ) ^ (5 / 2 : ℝ) / π * CL
  set K_edges : ℝ := (2 * π)⁻¹ * 8 * (2 : ℝ) ^ σ₀ * Ccomp +
    (2 * π)⁻¹ * ((2 : ℝ) ^ σ₀ / δ + 2 * (2 : ℝ) ^ (3 / 2 : ℝ)) * (2 * C₂ * Cζ ^ 2)
  set K_shift : ℝ := 2 * C₀ * (1 + ρ) * ρ⁻¹ ^ 3 * (2 : ℝ) ^ (1 / 4 : ℝ)
  have hK_pos : 0 < K_trunc + K_edges + K_shift := by
    dsimp [K_trunc, K_edges, K_shift]; positivity
  refine ⟨α, hα0, hα1, K_trunc + K_edges + K_shift, B, hK_pos, hB_pos, fun k hk x hx ↦ ?_⟩
  set y : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
  set R : ℝ := x ^ 2
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hy_pos : 0 < y := by linarith [halfInt_ge hx]
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hlogx_pow_ge1 : 1 ≤ (Real.log x) ^ α := Real.one_le_rpow (one_le_log_of_four_le hx) hα0.le
  have hBlog_ge1 : 1 ≤ B * (Real.log x) ^ α := one_le_mul_of_one_le_of_one_le hB1 hlogx_pow_ge1
  have hpow_mono : ∀ {a : ℝ}, 0 ≤ a → a ≤ B → a ^ (k - 1) ≤ (B * (Real.log x) ^ α) ^ k :=
    fun ha haB ↦
      (pow_le_pow_left₀ ha (haB.trans (le_mul_of_one_le_right hB_pos.le hlogx_pow_ge1)) _).trans
        (pow_le_pow_right₀ hBlog_ge1 (Nat.sub_le k 1))
  have hperron_raw := norm_truncatedPerron_halfInt_sub_sum_le (aCoeff_mul_divisorCount_nonneg k)
    (c := 3 / 2) (by norm_num) hR_pos
    (LSeriesSummable_aCoeff_mul_divisorCount k (by simp; norm_num)) ⌊x⌋₊
  have hL_eq_li :
      ∫ t in -R..R,
          LSeries (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) (((3 / 2 : ℝ) : ℂ) + t * I) *
            TauCeti.perronIntegrand y (3 / 2) t =
        ∫ t in -R..R, laurentIntegrand k (((3 / 2 : ℝ) : ℂ) + t * I) *
          (y : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + t * I) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [LSeries_aCoeff_mul_divisorCount hk (by simp; norm_num), TauCeti.perronIntegrand_def,
        laurentIntegrand_def]; ring
  rw [hL_eq_li, ← partialSumAk_def] at hperron_raw
  have hperron_bd :
      ‖(((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -R..R, laurentIntegrand k (((3 / 2 : ℝ) : ℂ) + t * I) *
          (y : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + t * I)) - (partialSumAk k x : ℂ)‖ ≤
        K_trunc * (B * (Real.log x) ^ α) ^ k * x ^ ((1 / 2 : ℝ) + ε) := by
    have hLre : (LSeries (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) ((3 / 2 : ℝ) : ℂ)).re ≤
        CL * ML ^ (k - 1) := by simpa using hL32 k hk
    have hy52 := halfInt_rpow_five_halves_div_sq_le hx hε
    have hMLk := hpow_mono hML.le hML_B
    calc _ ≤ (4 / π) * (y ^ ((3 / 2 : ℝ) + 1) / R) *
            (LSeries (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) ((3 / 2 : ℝ) : ℂ)).re :=
          hperron_raw.trans_eq (by ring)
      _ ≤ (4 / π) * (y ^ ((3 / 2 : ℝ) + 1) / R) * (CL * ML ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left hLre (by positivity)
      _ ≤ (4 / π) * ((2 : ℝ) ^ (5 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) + ε)) *
            (CL * (B * (Real.log x) ^ α) ^ k) := by gcongr
      _ = K_trunc * (B * (Real.log x) ^ α) ^ k * x ^ ((1 / 2 : ℝ) + ε) := by dsimp [K_trunc]; ring
  have hshift := vertical_integral_eq_circleIntegral_add_edges
    (F := fun s : ℂ ↦ laurentIntegrand k s * (y : ℂ) ^ s) (σ₀ := σ₀) (c := 3 / 2) (R := R) (r := r)
    hσ₀_gt (by norm_num) hR_pos hr_pos hr_lt_σ
    (differentiableOn_laurentIntegrand_mul_cpow hRH k hy_pos)
    (meromorphicAt_laurentIntegrand_mul_cpow hk hy_pos)
  rw [circleIntegral_laurentIntegrand_mul_cpow hk hy_pos hr_pos hr_lt1
    (fun s hs ↦ hζ₁ s (closedBall_subset_closedBall hr_le_r₁ hs)), ← mainTermAk_def] at hshift
  have hleft_cont : ContinuousOn
      (fun t : ℝ ↦ laurentIntegrand k ((σ₀ : ℂ) + t * I) * (y : ℂ) ^ ((σ₀ : ℂ) + t * I))
      (Icc (-R) R) :=
    (differentiableOn_laurentIntegrand_mul_cpow hRH k hy_pos).continuousOn.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun t _ ↦ ⟨by simpa using hσ₀_gt, fun h1 ↦ by
        have := congrArg Complex.re h1; simp at this; linarith⟩
  have hmid_Ak : ∀ t ∈ Icc (-4 : ℝ) 4,
      ‖laurentIntegrand k ((σ₀ : ℂ) + t * I)‖ ≤ Ccomp * (B * (Real.log x) ^ α) ^ k := fun t ht ↦
    (hcomp k t ht).trans (mul_le_mul_of_nonneg_left (hpow_mono hMcomp.le hMcomp_B) hCcomp.le)
  have hedges_raw := norm_shifted_edges_generic_le (g := laurentIntegrand k)
    hx hδ_pos (by linarith) (by positivity) (by positivity) hleft_cont hmid_Ak
    (fun s hre him hle ↦ norm_laurentIntegrand_tail_le hk hx hα0 hα1 hC₁ hC₂ hCζ hδ_pos hB1
      h2C1_B hld hdld hζ hre him hle)
  have hedges_bd := (hedges_raw.trans_eq
      (show _ = K_edges * (B * (Real.log x) ^ α) ^ k * x ^ ((1 / 2 : ℝ) + 5 * δ) by
        dsimp [K_edges]; ring)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (1 / 2 : ℝ) + 5 * δ ≤ (1 / 2 : ℝ) + ε))
      (by dsimp [K_edges]; positivity))
  have hshift_main : |mainTermAk k y - mainTermAk k x| ≤
      K_shift * (B * (Real.log x) ^ α) ^ k * x ^ ((1 / 2 : ℝ) + ε) := by
    have hraw := abs_mainTermAk_sub_halfInt_le hC₀ hM₀ hr₀ hcoeff_bd hk hx; dsimp only at hraw
    have hx1_pow : (x + 1) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ ((1 / 2 : ℝ) + ε) :=
      ((Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)).trans_eq
        (Real.mul_rpow zero_le_two hx_pos.le)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
          (by positivity))
    have hM := hpow_mono (by positivity : 0 ≤ M₀ * ρ⁻¹) hM0ρ_B
    calc |mainTermAk k y - mainTermAk k x|
        ≤ 2 * C₀ * (1 + ρ) * ρ⁻¹ ^ 3 * (M₀ * ρ⁻¹) ^ (k - 1) * (x + 1) ^ (1 / 4 : ℝ) := hraw
      _ ≤ 2 * C₀ * (1 + ρ) * ρ⁻¹ ^ 3 * (B * (Real.log x) ^ α) ^ k *
            ((2 : ℝ) ^ (1 / 4 : ℝ) * x ^ ((1 / 2 : ℝ) + ε)) := by gcongr
      _ = K_shift * (B * (Real.log x) ^ α) ^ k * x ^ ((1 / 2 : ℝ) + ε) := by dsimp [K_shift]; ring
  exact (abs_real_sub_le_of_contour_split hshift).trans
    (by linarith [hperron_bd, hedges_bd, hshift_main])

/-- Quantitative Perron evaluation of `A_k(x)` via `RiemannZeta.riemannHypothesis`:
`|partialSumAk k x - mainTermAk k x| ≤ C * (B * (Real.log x) ^ α) ^ k * x ^ (1 / 2 + ε)`. -/
theorem partialSumAk_error_quant {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ, 4 ≤ x →
        |partialSumAk k x - mainTermAk k x| ≤
          C * (B * (Real.log x) ^ α) ^ k * x ^ ((1 / 2 : ℝ) + ε) :=
  partialSumAk_error_quant_of_rh RiemannZeta.riemannHypothesis hε

/-! ### 8. Asymptotic corollaries for `A_k(x)` and `J_0` under RH -/

/-- Under `RiemannHypothesis`, for every `k ≥ 1` and every `ε > 0`,
`partialSumAk k x - mainTermAk k x = O(x ^ (1 / 2 + ε))` as `x → ∞`. -/
theorem partialSumAk_asymp_of_rh (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) :
    (fun x : ℝ ↦ partialSumAk k x - mainTermAk k x) =O[atTop]
      (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) + ε)) := by
  obtain ⟨α, _, _, C, B, hC, hB, hquant⟩ := partialSumAk_error_quant_of_rh hRH (half_pos hε)
  have hlog_ev : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (α * (k : ℝ)) ≤ x ^ (ε / 2) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (α * (k : ℝ)) (half_pos hε)).bound zero_lt_one,
      eventually_ge_atTop (4 : ℝ)] with x hx4 hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx4
    exact hx4
  refine IsBigO.of_bound (C * B ^ k) ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ), hlog_ev] with x hx hlog
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
  have hpow_rew : ((Real.log x) ^ α) ^ k = (Real.log x) ^ (α * (k : ℝ)) := by
    rw [← Real.rpow_natCast ((Real.log x) ^ α) k, ← Real.rpow_mul hlog_nn]
  calc |partialSumAk k x - mainTermAk k x|
      ≤ C * (B * (Real.log x) ^ α) ^ k * x ^ ((1 / 2 : ℝ) + ε / 2) := hquant k hk x hx
    _ = C * B ^ k * (Real.log x) ^ (α * (k : ℝ)) * x ^ ((1 / 2 : ℝ) + ε / 2) := by
        rw [mul_pow, hpow_rew]; ring
    _ ≤ C * B ^ k * x ^ (ε / 2) * x ^ ((1 / 2 : ℝ) + ε / 2) := by gcongr
    _ = C * B ^ k * x ^ ((1 / 2 : ℝ) + ε) := by
        rw [mul_assoc, ← Real.rpow_add hx_pos]; congr 2; ring

/-- Asymptotic evaluation of `A_k(x)` via `RiemannZeta.riemannHypothesis`: for every `k ≥ 1`
and `ε > 0`, `partialSumAk k x - mainTermAk k x = O(x ^ (1 / 2 + ε))` as `x → ∞`. -/
theorem partialSumAk_asymp {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦ partialSumAk k x - mainTermAk k x) =O[atTop]
      (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) + ε)) :=
  partialSumAk_asymp_of_rh RiemannZeta.riemannHypothesis hk hε

/-- Expanded sum form of `partialSumAk_asymp_of_rh`: under `RiemannHypothesis`, for every `k ≥ 1`
and every `ε > 0`, `partialSumAk k x - x * ∑ j ∈ Finset.range (k + 3), laurentCoeff k j /
(k + 2 - j)! * (log x) ^ (k + 2 - j) = O(x ^ (1 / 2 + ε))` as `x → ∞`. -/
theorem partialSumAk_asymp_sum_of_rh (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) :
    (fun x : ℝ ↦ partialSumAk k x - x * ∑ j ∈ Finset.range (k + 3),
        laurentCoeff k j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)) =O[atTop]
      (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) + ε)) := by
  simpa only [← mainTermAk_def] using partialSumAk_asymp_of_rh hRH hk hε

/-- Expanded sum form of `partialSumAk_asymp` via `RiemannZeta.riemannHypothesis`. -/
theorem partialSumAk_asymp_sum {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦ partialSumAk k x - x * ∑ j ∈ Finset.range (k + 3),
        laurentCoeff k j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)) =O[atTop]
      (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) + ε)) :=
  partialSumAk_asymp_sum_of_rh RiemannZeta.riemannHypothesis hk hε

private lemma eventually_log_add_one_sq_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (Real.log (x + 1)) ^ 2 ≤ x ^ (ε / 2) := by
  have h2 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by positivity : 0 < ε / 4)).bound zero_lt_one
  have hcomp2 : ∀ᶠ x : ℝ in atTop, (Real.log (x + 1)) ^ (2 : ℝ) ≤ (x + 1) ^ (ε / 4) := by
    have htend : Tendsto (fun x : ℝ ↦ x + 1) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    filter_upwards [htend.eventually h2, eventually_ge_atTop (4 : ℝ)] with x hx1 hx4
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx1
    exact hx1
  filter_upwards [hcomp2, eventually_ge_atTop (4 : ℝ)] with x hle hx4
  rw [← Real.rpow_two]
  calc (Real.log (x + 1)) ^ (2 : ℝ)
      ≤ (x + 1) ^ (ε / 4) := hle
    _ ≤ (2 * x) ^ (ε / 4) := Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    _ = (2 : ℝ) ^ (ε / 4) * x ^ (ε / 4) := Real.mul_rpow zero_le_two (by linarith)
    _ ≤ x ^ (ε / 4) * x ^ (ε / 4) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow zero_le_two (by linarith) (by positivity))
          (by positivity)
    _ = x ^ (ε / 2) := by rw [← Real.rpow_add (by linarith)]; congr 1; ring

private lemma norm_gJ0_tail_le {x ε δ α C₁ Cζ : ℝ}
    (hx : 4 ≤ x) (hδ : 0 < δ) (hα0 : 0 < α) (hα1 : α < 1)
    (hC₁ : 0 < C₁) (hCζ : 0 < Cζ) (hlog2 : (Real.log (x + 1)) ^ 2 ≤ x ^ (ε / 2))
    (hld : ∀ s : ℂ, 1 / 2 + δ ≤ s.re → 4 ≤ |s.im| →
      ‖logDeriv riemannZeta s‖ ≤ C₁ * (Real.log |s.im|) ^ α)
    (hζ : ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| → ‖riemannZeta s‖ ≤ Cζ * |s.im| ^ δ)
    {s : ℂ} (hre : 1 / 2 + δ ≤ s.re) (him : 4 ≤ |s.im|) (hle : |s.im| ≤ x ^ 2) :
    ‖logDeriv riemannZeta s * riemannZeta s ^ 2 / s‖ ≤
      (2 * C₁ * Cζ ^ 2 * x ^ (ε / 2)) * |s.im| ^ (2 * δ - 1) := by
  have hx_pos : 0 < x := by linarith
  have him_pos : 0 < |s.im| := by linarith
  have hlogx1 : 1 ≤ Real.log x := one_le_log_of_four_le hx
  have hlogx_nn : 0 ≤ Real.log x := by linarith
  have hlogR_le : (Real.log (x ^ 2)) ^ α ≤ 2 * x ^ (ε / 2) := by
    have h2 : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring
    have hlogx_le : (Real.log x) ^ α ≤ (Real.log (x + 1)) ^ 2 := by
      have h1 : (Real.log x) ^ α ≤ (Real.log x) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlogx1 (by linarith)
      rw [Real.rpow_two] at h1
      exact h1.trans (pow_le_pow_left₀ hlogx_nn (Real.log_le_log hx_pos (by linarith)) 2)
    have h2a : (2 : ℝ) ^ α ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1.le
    calc (Real.log (x ^ 2)) ^ α
        = (2 : ℝ) ^ α * (Real.log x) ^ α := by rw [h2, Real.mul_rpow zero_le_two hlogx_nn]
      _ ≤ 2 * (Real.log (x + 1)) ^ 2 :=
          mul_le_mul h2a hlogx_le (Real.rpow_nonneg hlogx_nn α) zero_le_two
      _ ≤ 2 * x ^ (ε / 2) := mul_le_mul_of_nonneg_left hlog2 zero_le_two
  have hlogt_le : (Real.log |s.im|) ^ α ≤ 2 * x ^ (ε / 2) :=
    (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hle)
      hα0.le).trans hlogR_le
  have h1 : ‖logDeriv riemannZeta s‖ ≤ C₁ * (2 * x ^ (ε / 2)) :=
    (hld s hre him).trans (mul_le_mul_of_nonneg_left hlogt_le hC₁.le)
  have h3sq : ‖riemannZeta s‖ ^ 2 ≤ Cζ ^ 2 * |s.im| ^ (2 * δ) := by
    have h3 := hζ s (by linarith) (by linarith)
    calc ‖riemannZeta s‖ ^ 2 ≤ (Cζ * |s.im| ^ δ) ^ 2 := by gcongr
      _ = Cζ ^ 2 * (|s.im| ^ δ) ^ (2 : ℕ) := by ring
      _ = Cζ ^ 2 * |s.im| ^ (2 * δ) := by
          rw [← Real.rpow_natCast (|s.im| ^ δ) 2, ← Real.rpow_mul him_pos.le]; push_cast; ring_nf
  have hinv : ‖s‖⁻¹ ≤ |s.im| ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; exact inv_anti₀ him_pos (Complex.abs_im_le_norm s)
  have hp1 : 0 ≤ C₁ * (2 * x ^ (ε / 2)) := by positivity
  have hp3 : 0 ≤ Cζ ^ 2 * |s.im| ^ (2 * δ) := by positivity
  rw [norm_div, norm_mul, norm_pow, div_eq_mul_inv]
  calc ‖logDeriv riemannZeta s‖ * ‖riemannZeta s‖ ^ 2 * ‖s‖⁻¹
      ≤ (C₁ * (2 * x ^ (ε / 2))) * (Cζ ^ 2 * |s.im| ^ (2 * δ)) * |s.im| ^ (-1 : ℝ) := by gcongr
    _ = (2 * C₁ * Cζ ^ 2 * x ^ (ε / 2)) * |s.im| ^ (2 * δ - 1) := by
        rw [show 2 * δ - 1 = 2 * δ + (-1) by ring, Real.rpow_add him_pos]; ring

/-- Under `RiemannHypothesis`, for every `ε > 0`,
`-partialSumA0 x - x * (-(1 / 2) * (log x) ^ 2 + (1 - γ₀) * log x + (-1 + γ₀)) = O(x ^ (1 / 2 + ε))`
as `x → ∞`. -/
theorem partialSumA0_asymp_of_rh (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦ -partialSumA0 x -
      x * (-(1 / 2) * (Real.log x) ^ 2 + (1 - Real.eulerMascheroniConstant) * Real.log x +
        (-1 + Real.eulerMascheroniConstant))) =O[atTop]
      (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) + ε)) := by
  set P : ℝ → ℝ := fun u ↦ u * (-(1 / 2) * (Real.log u) ^ 2 +
    (1 - Real.eulerMascheroniConstant) * Real.log u + (-1 + Real.eulerMascheroniConstant))
  set δ : ℝ := min (ε / 10) (1 / 16)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 10 := min_le_left _ _
  have hδ_le_16 : δ ≤ 1 / 16 := min_le_right _ _
  set σ₀ : ℝ := 1 / 2 + δ
  have hσ₀_gt : 1 / 2 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt1 : σ₀ < 1 := by dsimp [σ₀]; linarith
  obtain ⟨α, hα0, hα1, C₁, _, hC₁, _, hld, _⟩ :=
    exists_norm_logDeriv_and_deriv_le_of_RH hRH hσ₀_gt
  obtain ⟨Cζ, hCζ, hζ⟩ := hRH.exists_norm_riemannZeta_le_of_half_le_re hδ_pos
  set gJ0 : ℂ → ℂ := fun s ↦ logDeriv riemannZeta s * riemannZeta s ^ 2 / s
  have hseg_sub : (fun t : ℝ ↦ (σ₀ : ℂ) + t * I) '' Icc (-4 : ℝ) 4 ⊆
      {s : ℂ | 1 / 2 < s.re} \ {1} := by
    rintro s ⟨t, _, rfl⟩; refine ⟨by simpa using hσ₀_gt, fun h1 ↦ ?_⟩
    have := congrArg Complex.re h1; simp at this; linarith
  have hζ_diff : DifferentiableOn ℂ riemannZeta ({s : ℂ | 1 / 2 < s.re} \ {1}) := fun s hs ↦
    (differentiableAt_riemannZeta hs.2).differentiableWithinAt
  have hcomp_set : IsCompact ((fun t : ℝ ↦ (σ₀ : ℂ) + t * I) '' Icc (-4 : ℝ) 4) :=
    isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  obtain ⟨Ccomp₀, hCcomp₀⟩ := hcomp_set.exists_bound_of_continuousOn
    ((((differentiableOn_logDeriv_riemannZeta_of_RH hRH).mul (hζ_diff.pow 2)).div
      differentiableOn_id fun _ hs ↦ mem_halfStrip_ne_zero hs).continuousOn.mono hseg_sub)
  set Ccomp : ℝ := max Ccomp₀ 1
  have hCcomp : 0 < Ccomp := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set r : ℝ := (1 - σ₀) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hr_lt_σ : r < 1 - σ₀ := by dsimp [r]; linarith
  have hΛd_nn : ∀ n : ℕ, 0 ≤ (Λ * divisorCount) n := fun n ↦ by
    rw [ArithmeticFunction.mul_apply]; exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (divisorCount_nonneg x.2)
  set CL : ℝ := max (LSeries (fun n ↦ ((Λ * divisorCount) n : ℂ)) ((3 / 2 : ℝ) : ℂ)).re 1
  have hCL : 0 < CL := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set K_trunc : ℝ := 4 * (2 : ℝ) ^ (5 / 2 : ℝ) / π * CL
  set K_edges : ℝ := (2 * π)⁻¹ * 8 * (2 : ℝ) ^ σ₀ * Ccomp +
    (2 * π)⁻¹ * ((2 : ℝ) ^ σ₀ / δ + 2 * (2 : ℝ) ^ (3 / 2 : ℝ)) * (2 * C₁ * Cζ ^ 2)
  set K_shift : ℝ := (1 + |1 - Real.eulerMascheroniConstant| + |Real.eulerMascheroniConstant|) +
    4 * (1 + |Real.eulerMascheroniConstant|)
  refine IsBigO.of_bound (K_trunc + K_edges + K_shift) ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_log_add_one_sq_le hε] with x hx hlog2
  set y : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
  set R : ℝ := x ^ 2
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hy_pos : 0 < y := by linarith [halfInt_ge hx]
  have hR_pos : 0 < R := by dsimp [R]; positivity
  set F : ℂ → ℂ := fun s ↦ gJ0 s * (y : ℂ) ^ s
  have hF_eq : ∀ s : ℂ, F s = logDeriv riemannZeta s * riemannZeta s ^ 2 * (y : ℂ) ^ s / s :=
    fun s ↦ by dsimp [F, gJ0]; ring
  have hperron_raw := norm_truncatedPerron_halfInt_sub_sum_le hΛd_nn (c := 3 / 2)
    (by norm_num) hR_pos (LSeriesSummable_vonMangoldt_mul_divisorCount (by simp; norm_num)) ⌊x⌋₊
  have hL_eq_negF :
      ∫ t in -R..R, LSeries (fun n ↦ ((Λ * divisorCount) n : ℂ)) (((3 / 2 : ℝ) : ℂ) + t * I) *
          TauCeti.perronIntegrand y (3 / 2) t = -(∫ t in -R..R, F (((3 / 2 : ℝ) : ℂ) + t * I)) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [LSeries_vonMangoldt_mul_divisorCount (by simp; norm_num), TauCeti.perronIntegrand_def,
      hF_eq]; ring
  rw [hL_eq_negF, ← partialSumA0_def] at hperron_raw
  have hperron_neg :
      ‖(((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -R..R, F (((3 / 2 : ℝ) : ℂ) + t * I)) -
          ((-partialSumA0 x : ℝ) : ℂ)‖ ≤ K_trunc * x ^ ((1 / 2 : ℝ) + ε) := by
    have hneg_eq :
        (((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -R..R, F (((3 / 2 : ℝ) : ℂ) + t * I)) -
          ((-partialSumA0 x : ℝ) : ℂ) =
        -((((2 * π : ℝ) : ℂ)⁻¹ * -(∫ t in -R..R, F (((3 / 2 : ℝ) : ℂ) + t * I))) -
          (partialSumA0 x : ℂ)) := by push_cast; ring
    rw [hneg_eq, norm_neg]
    have hy52 := halfInt_rpow_five_halves_div_sq_le hx hε
    calc _ ≤ (4 / π) * (y ^ ((3 / 2 : ℝ) + 1) / R) *
            (LSeries (fun n ↦ ((Λ * divisorCount) n : ℂ)) ((3 / 2 : ℝ) : ℂ)).re :=
          hperron_raw.trans_eq (by ring)
      _ ≤ (4 / π) * (y ^ ((3 / 2 : ℝ) + 1) / R) * CL :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ (4 / π) * ((2 : ℝ) ^ (5 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) + ε)) * CL := by gcongr
      _ = K_trunc * x ^ ((1 / 2 : ℝ) + ε) := by dsimp [K_trunc]; ring
  have hF_diff : DifferentiableOn ℂ F ({s : ℂ | 1 / 2 < s.re} \ {1}) :=
    (differentiableOn_J0_integrand_mul_cpow hRH hy_pos).congr fun s _ ↦ hF_eq s
  have hF_mero : MeromorphicAt F 1 :=
    (meromorphicAt_J0_integrand_mul_cpow hy_pos).congr (Eventually.of_forall fun s ↦ (hF_eq s).symm)
  have hshift := vertical_integral_eq_circleIntegral_add_edges (F := F) (σ₀ := σ₀) (c := 3 / 2)
    (R := R) (r := r) hσ₀_gt (by norm_num) hR_pos hr_pos hr_lt_σ hF_diff hF_mero
  rw [show (2 * (π : ℂ) * I)⁻¹ * (∮ s in C(1, r), F s) = (P y : ℂ) by
    have hc : (∮ s in C(1, r), F s) =
        ∮ s in C(1, r), logDeriv riemannZeta s * riemannZeta s ^ 2 * (y : ℂ) ^ s / s :=
      circleIntegral.integral_congr hr_pos.le fun s _ ↦ hF_eq s
    rw [hc]; exact circleIntegral_J0_integrand_mul_cpow hy_pos hr_pos hr_lt1] at hshift
  have hleft_cont : ContinuousOn (fun t : ℝ ↦ F ((σ₀ : ℂ) + t * I)) (Icc (-R) R) :=
    hF_diff.continuousOn.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun t _ ↦ ⟨by simpa using hσ₀_gt, fun h1 ↦ by
        have := congrArg Complex.re h1; simp at this; linarith⟩
  have hedges_raw := norm_shifted_edges_generic_le (g := gJ0) hx hδ_pos (by linarith)
    hCcomp.le (by positivity) hleft_cont
    (fun t ht ↦ (hCcomp₀ _ ⟨t, ht, rfl⟩).trans (le_max_left _ _))
    (fun s hre him hle ↦ norm_gJ0_tail_le hx hδ_pos hα0 hα1 hC₁ hCζ hlog2 hld hζ hre him hle)
  have hxe_ge1 : 1 ≤ x ^ (ε / 2) := Real.one_le_rpow hx1 (by positivity)
  have hx_exp : x ^ (ε / 2) * x ^ ((1 / 2 : ℝ) + 5 * δ) ≤ x ^ ((1 / 2 : ℝ) + ε) := by
    rw [← Real.rpow_add hx_pos]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hedges_bd :
      ‖((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -R..R, F ((σ₀ : ℂ) + t * I)‖ +
        ‖(2 * (π : ℂ) * I)⁻¹ * ∫ u in σ₀..(3 / 2 : ℝ), F ((u : ℂ) + (-R : ℝ) * I)‖ +
        ‖(2 * (π : ℂ) * I)⁻¹ * ∫ u in σ₀..(3 / 2 : ℝ), F ((u : ℂ) + (R : ℝ) * I)‖ ≤
        K_edges * x ^ ((1 / 2 : ℝ) + ε) := by
    calc _ ≤ ((2 * π)⁻¹ * 8 * (2 : ℝ) ^ σ₀ * Ccomp +
              (2 * π)⁻¹ * ((2 : ℝ) ^ σ₀ / δ + 2 * (2 : ℝ) ^ (3 / 2 : ℝ)) *
                (2 * C₁ * Cζ ^ 2 * x ^ (ε / 2))) * x ^ ((1 / 2 : ℝ) + 5 * δ) := hedges_raw
      _ ≤ (K_edges * x ^ (ε / 2)) * x ^ ((1 / 2 : ℝ) + 5 * δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le _)
          have hc1 : (2 * π)⁻¹ * 8 * (2 : ℝ) ^ σ₀ * Ccomp ≤
              (2 * π)⁻¹ * 8 * (2 : ℝ) ^ σ₀ * Ccomp * x ^ (ε / 2) :=
            le_mul_of_one_le_right (by positivity) hxe_ge1
          dsimp [K_edges]; linarith
      _ = K_edges * (x ^ (ε / 2) * x ^ ((1 / 2 : ℝ) + 5 * δ)) := by ring
      _ ≤ K_edges * x ^ ((1 / 2 : ℝ) + ε) :=
          mul_le_mul_of_nonneg_left hx_exp (by dsimp [K_edges]; positivity)
  have hshift_bd : |P y - P x| ≤ K_shift * x ^ ((1 / 2 : ℝ) + ε) := by
    have hraw := abs_mainTermJ0_sub_halfInt_le hx; dsimp only at hraw
    have hlog_le : (Real.log (x + 1)) ^ 2 ≤ x ^ ((1 / 2 : ℝ) + ε) :=
      hlog2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have h4_le : 4 * (1 + |Real.eulerMascheroniConstant|) ≤
        4 * (1 + |Real.eulerMascheroniConstant|) * x ^ ((1 / 2 : ℝ) + ε) :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by linarith))
    calc |P y - P x|
        ≤ (1 + |1 - Real.eulerMascheroniConstant| + |Real.eulerMascheroniConstant|) *
            (Real.log (x + 1)) ^ 2 + 4 * (1 + |Real.eulerMascheroniConstant|) := hraw
      _ ≤ (1 + |1 - Real.eulerMascheroniConstant| + |Real.eulerMascheroniConstant|) *
            x ^ ((1 / 2 : ℝ) + ε) +
            4 * (1 + |Real.eulerMascheroniConstant|) * x ^ ((1 / 2 : ℝ) + ε) := by gcongr
      _ = K_shift * x ^ ((1 / 2 : ℝ) + ε) := by dsimp [K_shift]; ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
  exact (abs_real_sub_le_of_contour_split hshift).trans
    (by linarith [hperron_neg, hedges_bd, hshift_bd])

/-- For every `ε > 0`, `-partialSumA0 x - x * (-(1/2)*(log x)^2 + (1-γ₀)*log x + (-1+γ₀)) =
O(x ^ (1 / 2 + ε))` via `RiemannZeta.riemannHypothesis`. -/
theorem partialSumA0_asymp {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦ -partialSumA0 x -
      x * (-(1 / 2) * (Real.log x) ^ 2 + (1 - Real.eulerMascheroniConstant) * Real.log x +
        (-1 + Real.eulerMascheroniConstant))) =O[atTop]
      (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) + ε)) :=
  partialSumA0_asymp_of_rh RiemannZeta.riemannHypothesis hε

end Papers.arxiv_2411_05573
