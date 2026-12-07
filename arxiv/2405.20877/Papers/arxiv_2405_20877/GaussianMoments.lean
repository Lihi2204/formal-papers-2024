module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Panagiotis Sarigiannidis, Ioannis T. Rekanos,
   George K. Karagiannidis, "Waveform Design for Over-the-Air Computing", arXiv:2405.20877 (v2),
   https://arxiv.org/abs/2405.20877v2, DOI: https://doi.org/10.1109/TWC.2025.3613838. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20877.Waveforms
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import TauCeti.Probability.Distributions.Gaussian.Moments
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Moments of Raised Cosine Waveforms under Synchronization Errors and ISI

This module formalizes the geometric-series denominator approximation, Taylor-series expansions,
Gaussian first and second moment series formulas, and truncated-Gaussian approximation bounds
for the raised cosine (RC) pulse-shaping waveform under zero-mean Gaussian timing
synchronization errors.

## Main declarations

* `inv_one_sub_eq_geomApprox_add_rem`, `abs_inv_one_sub_sub_geomApprox_le`,
  `rcDenominator_geomApprox_eq`, `abs_rcDenominator_sub_geomApprox_le`: exact remainder identity
  and error bounds for the two-term geometric-series denominator approximation.
* `rcNumer`, `rcKappa`, `rcLambda`, `hasSum_rcNumer`, `rcNumer_eq_tsum`, `hasSum_rcNumer_sq`,
  `rcNumer_sq_eq_tsum`: RC numerator `sinc(ε) cos(π α ε)` and its Taylor series and squared
  Taylor series via Cauchy products.
* `rcApproxFirst`, `rcApproxSecond`, `rcMeanApprox`, `rcMeanSqApprox`,
  `integral_rcApproxFirst_gaussianReal`, `integral_rcApproxFirst_gaussianReal_unit`,
  `integral_rcApproxSecond_gaussianReal`, `integral_rcApproxSecond_gaussianReal_unit`,
  `hasLaw_integral_rcApproxFirst`, `hasLaw_integral_rcApproxSecond`,
  `abs_setIntegral_rcWaveform_sub_rcApproxFirst_le`: Gaussian expectation series for the first-
  and second-order RC approximations and truncated-Gaussian remainder bound.

## Source correspondence

* `arXiv:2405.20877v2` Section III-A Eq. (10):
  `inv_one_sub_eq_geomApprox_add_rem`, `abs_inv_one_sub_sub_geomApprox_le`,
  `rcDenominator_geomApprox_eq`, `abs_rcDenominator_sub_geomApprox_le`.
* `arXiv:2405.20877v2` Section III-A Proposition 1 (`\label{lemma:lemma1}`, Eqs. (11)–(14)) and
  Appendix A (`\label{app:lemma1}`, Eqs. (50)–(54)): `rcNumer`, `rcKappa`, `rcLambda`,
  `hasSum_rcNumer`, `hasSum_rcNumer_sq`, `rcApproxFirst`, `rcApproxSecond`, `rcMeanApprox`,
  `rcMeanSqApprox`, `integral_rcApproxFirst_gaussianReal`, `integral_rcApproxSecond_gaussianReal`,
  `abs_setIntegral_rcWaveform_sub_rcApproxFirst_le`.

## Formalization Notes

None for the statements in this module. (See `ISIMoments.lean` and `README.md#formalization-notes`
for Proposition 2.)
-/

open Approximation MeasureTheory ProbabilityTheory
open scoped Nat NNReal Real MeasureTheory ProbabilityTheory

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_20877

/-! ### Geometric Series Fraction Approximation -/

/-- Exact remainder identity `(1 - u)⁻¹ = 1 + u + u ^ 2 / (1 - u)` for `u ≠ 1`. -/
theorem inv_one_sub_eq_geomApprox_add_rem {u : ℝ} (hu : u ≠ 1) :
    (1 - u)⁻¹ = 1 + u + u ^ 2 / (1 - u) := by
  have h : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  field_simp
  ring

/-- Remainder bound `|(1 - u)⁻¹ - (1 + u)| ≤ u ^ 2 / (1 - |u|)` for `|u| < 1`. -/
theorem abs_inv_one_sub_sub_geomApprox_le {u : ℝ} (hu : |u| < 1) :
    |(1 - u)⁻¹ - (1 + u)| ≤ u ^ 2 / (1 - |u|) := by
  have hu1 : u ≠ 1 := ne_of_lt (lt_of_le_of_lt (le_abs_self u) hu)
  have hden_pos : 0 < 1 - |u| := sub_pos.mpr hu
  have hden_le : 1 - |u| ≤ 1 - u := sub_le_sub_left (le_abs_self u) 1
  have hrem : (1 - u)⁻¹ - (1 + u) = u ^ 2 / (1 - u) := by
    rw [inv_one_sub_eq_geomApprox_add_rem hu1]
    ring
  rw [hrem, abs_div, abs_sq, abs_of_pos (lt_of_lt_of_le hden_pos hden_le)]
  exact div_le_div_of_nonneg_left (sq_nonneg u) hden_pos hden_le

/-- Exact geometric-series remainder expansion for the RC denominator `(1 - (2 * α * ε) ^ 2)⁻¹`
when `|2 * α * ε| < 1`. -/
theorem rcDenominator_geomApprox_eq {α ε : ℝ} (h : |2 * α * ε| < 1) :
    (1 - (2 * α * ε) ^ 2)⁻¹ =
      1 + 4 * α ^ 2 * ε ^ 2 + 16 * α ^ 4 * ε ^ 4 / (1 - 4 * α ^ 2 * ε ^ 2) := by
  have hu : (2 * α * ε) ^ 2 ≠ 1 := by
    have hsq : (2 * α * ε) ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (2 * α * ε)]
    exact hsq.ne
  have hmain := inv_one_sub_eq_geomApprox_add_rem hu
  convert hmain using 2 <;> ring

/-- Truncation error bound `|(1 - (2 * α * ε) ^ 2)⁻¹ - (1 + 4 * α ^ 2 * ε ^ 2)| ≤
16 * α ^ 4 * ε ^ 4 / (1 - 4 * α ^ 2 * ε ^ 2)` when `|2 * α * ε| < 1`. -/
theorem abs_rcDenominator_sub_geomApprox_le {α ε : ℝ} (h : |2 * α * ε| < 1) :
    |(1 - (2 * α * ε) ^ 2)⁻¹ - (1 + 4 * α ^ 2 * ε ^ 2)| ≤
      16 * α ^ 4 * ε ^ 4 / (1 - 4 * α ^ 2 * ε ^ 2) := by
  have hu : |(2 * α * ε) ^ 2| < 1 := by
    rw [abs_sq, ← sq_abs]
    nlinarith [abs_nonneg (2 * α * ε)]
  have hmain := abs_inv_one_sub_sub_geomApprox_le hu
  have hden : 1 - |(2 * α * ε) ^ 2| = 1 - 4 * α ^ 2 * ε ^ 2 := by
    rw [abs_sq]
    ring
  rw [hden] at hmain
  convert hmain using 2 <;> ring

/-! ### Raised Cosine Numerator Power Series -/

/-- Numerator `normSinc ε * cos (π * α * ε)` of the normalized raised cosine waveform at normalized
timing offset `ε` and roll-off factor `α`. -/
def rcNumer (α ε : ℝ) : ℝ := normSinc ε * Real.cos (Real.pi * α * ε)

/-- Unfolding identity for `rcNumer`. -/
theorem rcNumer_def (α ε : ℝ) :
    rcNumer α ε = normSinc ε * Real.cos (Real.pi * α * ε) := rfl

/-- Center value `rcNumer α 0 = 1`. -/
@[simp]
theorem rcNumer_zero (α : ℝ) : rcNumer α 0 = 1 := by
  rw [rcNumer_def, normSinc_zero, mul_zero, Real.cos_zero, mul_one]

/-- Even symmetry `rcNumer α (-ε) = rcNumer α ε`. -/
@[simp]
theorem rcNumer_neg (α ε : ℝ) : rcNumer α (-ε) = rcNumer α ε := by
  rw [rcNumer_def, rcNumer_def, normSinc_neg, mul_neg, Real.cos_neg]

/-- Uniform bound `|rcNumer α ε| ≤ 1`. -/
theorem abs_rcNumer_le_one (α ε : ℝ) : |rcNumer α ε| ≤ 1 := by
  rw [rcNumer_def, abs_mul]
  calc
    |normSinc ε| * |Real.cos (Real.pi * α * ε)| ≤ 1 * 1 :=
      mul_le_mul (abs_normSinc_le_one ε) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Continuity of `rcNumer α` on `ℝ`. -/
theorem continuous_rcNumer (α : ℝ) : Continuous (rcNumer α) := by
  have heq : rcNumer α = fun ε ↦ normSinc ε * Real.cos (Real.pi * α * ε) :=
    funext (rcNumer_def α)
  rw [heq]
  exact continuous_normSinc.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- Power series coefficient `κₘ(α)` of `rcNumer α ε` at `ε ^ (2 * m)`. -/
def rcKappa (α : ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ m * Real.pi ^ (2 * m) * α ^ (2 * (m - n)) /
      (((2 * n + 1)! : ℝ) * ((2 * m - 2 * n)! : ℝ))

/-- Unfolding identity for `rcKappa`. -/
theorem rcKappa_def (α : ℝ) (m : ℕ) :
    rcKappa α m =
      ∑ n ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ m * Real.pi ^ (2 * m) * α ^ (2 * (m - n)) /
          (((2 * n + 1)! : ℝ) * ((2 * m - 2 * n)! : ℝ)) := rfl

/-- Zeroth coefficient `rcKappa α 0 = 1`. -/
@[simp]
theorem rcKappa_zero (α : ℝ) : rcKappa α 0 = 1 := by
  rw [rcKappa_def]
  simp

/-- Power series coefficient `λₚ(α)` of `rcNumer α ε ^ 2` at `ε ^ (2 * p)`. -/
def rcLambda (α : ℝ) (p : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (p + 1), ∑ l ∈ Finset.range (p - n + 1),
    ∑ k ∈ Finset.range (p - n - l + 1),
      (-1 : ℝ) ^ p * Real.pi ^ (2 * p) * α ^ (2 * (p - l - n)) /
        (((2 * n + 1)! : ℝ) * ((2 * l + 1)! : ℝ) * ((2 * k)! : ℝ) *
          ((2 * (p - n - l - k))! : ℝ))

/-- Unfolding identity for `rcLambda`. -/
theorem rcLambda_def (α : ℝ) (p : ℕ) :
    rcLambda α p =
      ∑ n ∈ Finset.range (p + 1), ∑ l ∈ Finset.range (p - n + 1),
        ∑ k ∈ Finset.range (p - n - l + 1),
          (-1 : ℝ) ^ p * Real.pi ^ (2 * p) * α ^ (2 * (p - l - n)) /
            (((2 * n + 1)! : ℝ) * ((2 * l + 1)! : ℝ) * ((2 * k)! : ℝ) *
              ((2 * (p - n - l - k))! : ℝ)) := rfl

/-- Zeroth squared-numerator coefficient `rcLambda α 0 = 1`. -/
@[simp]
theorem rcLambda_zero (α : ℝ) : rcLambda α 0 = 1 := by
  rw [rcLambda_def]
  simp

section SeriesHelpers

private def sincSeriesTerm (ε : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (Real.pi * ε) ^ (2 * n) / ((2 * n + 1)! : ℝ)

private def cosSeriesTerm (α ε : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (Real.pi * α * ε) ^ (2 * k) / ((2 * k)! : ℝ)

private lemma summable_norm_cosSeriesTerm (α ε : ℝ) :
    Summable (fun k : ℕ ↦ ‖cosSeriesTerm α ε k‖) := by
  have heq : (fun k : ℕ ↦ ‖cosSeriesTerm α ε k‖) =
      fun k : ℕ ↦ |Real.pi * α * ε| ^ (2 * k) / ((2 * k)! : ℝ) := by
    ext k
    simp [cosSeriesTerm, abs_mul]
  rw [heq]
  exact (Real.summable_pow_div_factorial |Real.pi * α * ε|).comp_injective
    (mul_right_injective₀ two_ne_zero)

private lemma summable_norm_sincSeriesTerm (ε : ℝ) :
    Summable (fun n : ℕ ↦ ‖sincSeriesTerm ε n‖) := by
  have hmaj : Summable (fun n : ℕ ↦ |Real.pi * ε| ^ (2 * n) / ((2 * n)! : ℝ)) :=
    (Real.summable_pow_div_factorial |Real.pi * ε|).comp_injective
      (mul_right_injective₀ two_ne_zero)
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
  rw [Real.norm_eq_abs, sincSeriesTerm, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_pow, Nat.abs_cast]
  have hfac : ((2 * n)! : ℝ) ≤ ((2 * n + 1)! : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hpos : (0 : ℝ) < ((2 * n)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) hpos hfac

end SeriesHelpers

/-- Power series expansion of `rcNumer α ε`:
`HasSum (fun m ↦ rcKappa α m * ε ^ (2 * m)) (rcNumer α ε)`. -/
theorem hasSum_rcNumer (α ε : ℝ) :
    HasSum (fun m : ℕ ↦ rcKappa α m * ε ^ (2 * m)) (rcNumer α ε) := by
  have hs : HasSum (sincSeriesTerm ε) (normSinc ε) := hasSum_normSinc ε
  have hc : HasSum (cosSeriesTerm α ε) (Real.cos (Real.pi * α * ε)) :=
    Real.hasSum_cos (Real.pi * α * ε)
  have hmul := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_sincSeriesTerm ε) (summable_norm_cosSeriesTerm α ε)
  rw [hs.tsum_eq, hc.tsum_eq, ← rcNumer_def] at hmul
  refine hmul.congr_fun fun m ↦ ?_
  rw [rcKappa_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hsub : n + (m - n) = m := Nat.add_sub_cancel' hnm
  have h2sub : 2 * n + 2 * (m - n) = 2 * m := by omega
  have h2nat : 2 * (m - n) = 2 * m - 2 * n := Nat.mul_sub_left_distrib 2 m n
  simp only [sincSeriesTerm, cosSeriesTerm]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (m - n) = (-1 : ℝ) ^ m := by
    rw [← pow_add, hsub]
  have hpi : Real.pi ^ (2 * n) * Real.pi ^ (2 * (m - n)) = Real.pi ^ (2 * m) := by
    rw [← pow_add, h2sub]
  have heps : ε ^ (2 * n) * ε ^ (2 * (m - n)) = ε ^ (2 * m) := by
    rw [← pow_add, h2sub]
  rw [mul_pow, mul_pow, mul_pow, ← h2nat]
  calc
    (-1 : ℝ) ^ m * Real.pi ^ (2 * m) * α ^ (2 * (m - n)) /
        (((2 * n + 1)! : ℝ) * ((2 * (m - n))! : ℝ)) * ε ^ (2 * m)
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (m - n)) *
            (Real.pi ^ (2 * n) * Real.pi ^ (2 * (m - n))) * α ^ (2 * (m - n)) /
            (((2 * n + 1)! : ℝ) * ((2 * (m - n))! : ℝ)) *
            (ε ^ (2 * n) * ε ^ (2 * (m - n))) := by
          rw [hsign, hpi, heps]
    _ = ((-1 : ℝ) ^ n * (Real.pi ^ (2 * n) * ε ^ (2 * n)) / ((2 * n + 1)! : ℝ)) *
          ((-1 : ℝ) ^ (m - n) * (Real.pi ^ (2 * (m - n)) * α ^ (2 * (m - n)) *
            ε ^ (2 * (m - n))) / ((2 * (m - n))! : ℝ)) := by ring

/-- Infinite series representation `rcNumer α ε = ∑' m, rcKappa α m * ε ^ (2 * m)`. -/
theorem rcNumer_eq_tsum (α ε : ℝ) :
    rcNumer α ε = ∑' m : ℕ, rcKappa α m * ε ^ (2 * m) :=
  (hasSum_rcNumer α ε).tsum_eq.symm

/-- Power series expansion of `rcNumer α ε ^ 2`:
`HasSum (fun p ↦ rcLambda α p * ε ^ (2 * p)) (rcNumer α ε ^ 2)`. -/
theorem hasSum_rcNumer_sq (α ε : ℝ) :
    HasSum (fun p : ℕ ↦ rcLambda α p * ε ^ (2 * p)) (rcNumer α ε ^ 2) := by
  have hs : HasSum (sincSeriesTerm ε) (normSinc ε) := hasSum_normSinc ε
  have hc : HasSum (cosSeriesTerm α ε) (Real.cos (Real.pi * α * ε)) :=
    Real.hasSum_cos (Real.pi * α * ε)
  have hs_n := summable_norm_sincSeriesTerm ε
  have hc_n := summable_norm_cosSeriesTerm α ε
  let cc : ℕ → ℝ := fun q ↦
    ∑ k ∈ Finset.range (q + 1), cosSeriesTerm α ε k * cosSeriesTerm α ε (q - k)
  have hcc : HasSum cc (Real.cos (Real.pi * α * ε) * Real.cos (Real.pi * α * ε)) := by
    have h := hasSum_sum_range_mul_of_summable_norm hc_n hc_n
    rwa [hc.tsum_eq] at h
  have hcc_n : Summable (fun q ↦ ‖cc q‖) :=
    summable_norm_sum_mul_range_of_summable_norm hc_n hc_n
  let scc : ℕ → ℝ := fun r ↦ ∑ l ∈ Finset.range (r + 1), sincSeriesTerm ε l * cc (r - l)
  have hscc : HasSum scc
      (normSinc ε * (Real.cos (Real.pi * α * ε) * Real.cos (Real.pi * α * ε))) := by
    have h := hasSum_sum_range_mul_of_summable_norm hs_n hcc_n
    rwa [hs.tsum_eq, hcc.tsum_eq] at h
  have hscc_n : Summable (fun r ↦ ‖scc r‖) :=
    summable_norm_sum_mul_range_of_summable_norm hs_n hcc_n
  let sscc : ℕ → ℝ := fun p ↦ ∑ n ∈ Finset.range (p + 1), sincSeriesTerm ε n * scc (p - n)
  have hsscc : HasSum sscc
      (normSinc ε * (normSinc ε * (Real.cos (Real.pi * α * ε) * Real.cos (Real.pi * α * ε)))) := by
    have h := hasSum_sum_range_mul_of_summable_norm hs_n hscc_n
    rwa [hs.tsum_eq, hscc.tsum_eq] at h
  have hsq : normSinc ε * (normSinc ε * (Real.cos (Real.pi * α * ε) * Real.cos (Real.pi * α * ε))) =
      rcNumer α ε ^ 2 := by
    rw [rcNumer_def]
    ring
  rw [hsq] at hsscc
  refine hsscc.congr_fun fun p ↦ ?_
  dsimp only [sscc, scc, cc]
  rw [rcLambda_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hnp : n ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hlp : l ≤ p - n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hkp : k ≤ p - n - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  set j := p - n - l - k
  have hsum_idx : n + l + k + j = p := by omega
  have h2sum_idx : 2 * n + 2 * l + 2 * k + 2 * j = 2 * p := by omega
  have h2alpha : 2 * k + 2 * j = 2 * (p - l - n) := by omega
  simp only [sincSeriesTerm, cosSeriesTerm]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ l * (-1 : ℝ) ^ k * (-1 : ℝ) ^ j = (-1 : ℝ) ^ p := by
    rw [← pow_add, ← pow_add, ← pow_add, hsum_idx]
  have hpi :
      Real.pi ^ (2 * n) * Real.pi ^ (2 * l) * Real.pi ^ (2 * k) * Real.pi ^ (2 * j) =
        Real.pi ^ (2 * p) := by
    rw [← pow_add, ← pow_add, ← pow_add, h2sum_idx]
  have halpha : α ^ (2 * k) * α ^ (2 * j) = α ^ (2 * (p - l - n)) := by
    rw [← pow_add, h2alpha]
  have heps : ε ^ (2 * n) * ε ^ (2 * l) * ε ^ (2 * k) * ε ^ (2 * j) = ε ^ (2 * p) := by
    rw [← pow_add, ← pow_add, ← pow_add, h2sum_idx]
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
  calc
    (-1 : ℝ) ^ p * Real.pi ^ (2 * p) * α ^ (2 * (p - l - n)) /
        (((2 * n + 1)! : ℝ) * ((2 * l + 1)! : ℝ) * ((2 * k)! : ℝ) * ((2 * j)! : ℝ)) *
        ε ^ (2 * p)
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ l * (-1 : ℝ) ^ k * (-1 : ℝ) ^ j) *
            (Real.pi ^ (2 * n) * Real.pi ^ (2 * l) * Real.pi ^ (2 * k) * Real.pi ^ (2 * j)) *
            (α ^ (2 * k) * α ^ (2 * j)) /
            (((2 * n + 1)! : ℝ) * ((2 * l + 1)! : ℝ) * ((2 * k)! : ℝ) * ((2 * j)! : ℝ)) *
            (ε ^ (2 * n) * ε ^ (2 * l) * ε ^ (2 * k) * ε ^ (2 * j)) := by
          rw [hsign, hpi, halpha, heps]
    _ = ((-1 : ℝ) ^ n * (Real.pi ^ (2 * n) * ε ^ (2 * n)) / ((2 * n + 1)! : ℝ)) *
          (((-1 : ℝ) ^ l * (Real.pi ^ (2 * l) * ε ^ (2 * l)) / ((2 * l + 1)! : ℝ)) *
            (((-1 : ℝ) ^ k * (Real.pi ^ (2 * k) * α ^ (2 * k) * ε ^ (2 * k)) / ((2 * k)! : ℝ)) *
              ((-1 : ℝ) ^ j * (Real.pi ^ (2 * j) * α ^ (2 * j) * ε ^ (2 * j)) /
                ((2 * j)! : ℝ)))) := by ring

/-- Infinite series representation `rcNumer α ε ^ 2 = ∑' p, rcLambda α p * ε ^ (2 * p)`. -/
theorem rcNumer_sq_eq_tsum (α ε : ℝ) :
    rcNumer α ε ^ 2 = ∑' p : ℕ, rcLambda α p * ε ^ (2 * p) :=
  (hasSum_rcNumer_sq α ε).tsum_eq.symm

/-! ### Proposition 1: Gaussian First and Second Moment Approximations -/

/-- Two-term geometric-series approximation of the raised cosine waveform `rcWaveform T α (ε * T)`
as a function of normalized timing error `ε`. -/
def rcApproxFirst (T α ε : ℝ) : ℝ :=
  (1 / T) * rcNumer α ε * (1 + 4 * α ^ 2 * ε ^ 2)

/-- Unfolding identity for `rcApproxFirst`. -/
theorem rcApproxFirst_def (T α ε : ℝ) :
    rcApproxFirst T α ε = (1 / T) * rcNumer α ε * (1 + 4 * α ^ 2 * ε ^ 2) := rfl

/-- Two-term geometric-series approximation of the squared raised cosine waveform
`rcWaveform T α (ε * T) ^ 2` as a function of normalized timing error `ε`. -/
def rcApproxSecond (T α ε : ℝ) : ℝ :=
  (1 / T ^ 2) * rcNumer α ε ^ 2 * (1 + 4 * α ^ 2 * ε ^ 2) ^ 2

/-- Unfolding identity for `rcApproxSecond`. -/
theorem rcApproxSecond_def (T α ε : ℝ) :
    rcApproxSecond T α ε = (1 / T ^ 2) * rcNumer α ε ^ 2 * (1 + 4 * α ^ 2 * ε ^ 2) ^ 2 := rfl

/-- Closed-form series approximation `̄ε₁` for the unit-period mean amplitude of the raised cosine
waveform under `N(0, σEps ^ 2)` timing synchronization errors. -/
def rcMeanApprox (α σEps : ℝ) : ℝ :=
  1 + (∑' m : ℕ, rcKappa α (m + 1) * σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ)) +
    4 * α ^ 2 * (∑' m : ℕ, rcKappa α m * σEps ^ (2 * m + 2) * ((2 * m + 1 : ℕ)‼ : ℝ))

/-- Unfolding identity for `rcMeanApprox`. -/
theorem rcMeanApprox_def (α σEps : ℝ) :
    rcMeanApprox α σEps =
      1 + (∑' m : ℕ, rcKappa α (m + 1) * σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ)) +
        4 * α ^ 2 * (∑' m : ℕ, rcKappa α m * σEps ^ (2 * m + 2) * ((2 * m + 1 : ℕ)‼ : ℝ)) := rfl

/-- Closed-form series approximation `̄ε₂` for the unit-period mean squared amplitude of the raised
cosine waveform under `N(0, σEps ^ 2)` timing synchronization errors. -/
def rcMeanSqApprox (α σEps : ℝ) : ℝ :=
  1 + (∑' p : ℕ, rcLambda α (p + 1) * σEps ^ (2 * (p + 1)) * ((2 * (p + 1) - 1 : ℕ)‼ : ℝ)) +
    8 * α ^ 2 * (∑' p : ℕ, rcLambda α p * σEps ^ (2 * p + 2) * ((2 * p + 1 : ℕ)‼ : ℝ)) +
    16 * α ^ 4 * (∑' p : ℕ, rcLambda α p * σEps ^ (2 * p + 4) * ((2 * p + 3 : ℕ)‼ : ℝ))

/-- Unfolding identity for `rcMeanSqApprox`. -/
theorem rcMeanSqApprox_def (α σEps : ℝ) :
    rcMeanSqApprox α σEps =
      1 + (∑' p : ℕ, rcLambda α (p + 1) * σEps ^ (2 * (p + 1)) * ((2 * (p + 1) - 1 : ℕ)‼ : ℝ)) +
        8 * α ^ 2 * (∑' p : ℕ, rcLambda α p * σEps ^ (2 * p + 2) * ((2 * p + 1 : ℕ)‼ : ℝ)) +
        16 * α ^ 4 * (∑' p : ℕ, rcLambda α p * σEps ^ (2 * p + 4) * ((2 * p + 3 : ℕ)‼ : ℝ)) :=
  rfl

section GaussianMomentHelpers

private lemma continuous_rcApproxFirst (T α : ℝ) : Continuous (rcApproxFirst T α) := by
  have heq : rcApproxFirst T α = fun ε ↦ (1 / T) * rcNumer α ε * (1 + 4 * α ^ 2 * ε ^ 2) :=
    funext (rcApproxFirst_def T α)
  rw [heq]
  exact (continuous_const.mul (continuous_rcNumer α)).mul
    (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))

private lemma continuous_rcApproxSecond (T α : ℝ) : Continuous (rcApproxSecond T α) := by
  have heq : rcApproxSecond T α =
      fun ε ↦ (1 / T ^ 2) * rcNumer α ε ^ 2 * (1 + 4 * α ^ 2 * ε ^ 2) ^ 2 :=
    funext (rcApproxSecond_def T α)
  rw [heq]
  exact (continuous_const.mul ((continuous_rcNumer α).pow 2)).mul
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).pow 2)

private lemma two_pow_mul_factorial_mul_doubleFactorial (m : ℕ) :
    2 ^ m * m ! * (2 * m - 1)‼ = (2 * m)! := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hdf : (2 * (k + 1) - 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
      cases k with
      | zero => simp
      | succ j =>
        have heq : 2 * (j + 1 + 1) - 1 = (2 * j + 1) + 2 := by omega
        have heq2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        rw [heq, heq2, Nat.doubleFactorial_add_two]
        ring
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hdf, h2, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k),
      pow_succ, Nat.factorial_succ k]
    calc
      2 ^ k * 2 * ((k + 1) * k !) * ((2 * k + 1) * (2 * k - 1)‼)
          = (2 * k + 2) * (2 * k + 1) * (2 ^ k * k ! * (2 * k - 1)‼) := by ring
      _ = (2 * k + 2) * (2 * k + 1) * (2 * k)! := by rw [ih]
      _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k)!) := by ring

private lemma doubleFactorial_div_two_mul_factorial (m : ℕ) :
    ((2 * m - 1 : ℕ)‼ : ℝ) / ((2 * m)! : ℝ) = 1 / ((2 : ℝ) ^ m * (m ! : ℝ)) := by
  have hnat : ((2 ^ m * m ! * (2 * m - 1)‼ : ℕ) : ℝ) = ((2 * m)! : ℝ) := by
    exact_mod_cast two_pow_mul_factorial_mul_doubleFactorial m
  push_cast at hnat
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ m * (m ! : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((2 * m)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_eq_div_iff hpos2.ne' hpos1.ne', one_mul, mul_comm ((2 * m - 1 : ℕ)‼ : ℝ)]
  exact hnat

private lemma abs_rcKappa_le (α : ℝ) (m : ℕ) :
    |rcKappa α m| ≤ (8 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ m / ((2 * m)! : ℝ) := by
  rw [rcKappa_def]
  set M := max |α| 1
  have hM1 : 1 ≤ M := le_max_right |α| 1
  have hMα : |α| ≤ M := le_max_left |α| 1
  have hterm : ∀ n ∈ Finset.range (m + 1),
      |(-1 : ℝ) ^ m * Real.pi ^ (2 * m) * α ^ (2 * (m - n)) /
        (((2 * n + 1)! : ℝ) * ((2 * m - 2 * n)! : ℝ))| ≤
      (4 * Real.pi ^ 2 * M ^ 2) ^ m / ((2 * m)! : ℝ) := by
    intro n hn
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have h2sub : 2 * m - 2 * n = 2 * (m - n) := by omega
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos Real.pi_pos _), abs_pow, abs_mul, Nat.abs_cast, Nat.abs_cast]
    have hden_pos : (0 : ℝ) < ((2 * n)! : ℝ) * ((2 * (m - n))! : ℝ) := by positivity
    have hden_le : ((2 * n)! : ℝ) * ((2 * (m - n))! : ℝ) ≤
        ((2 * n + 1)! : ℝ) * ((2 * m - 2 * n)! : ℝ) := by
      rw [h2sub]
      gcongr
      omega
    have hdiv1 : Real.pi ^ (2 * m) * |α| ^ (2 * (m - n)) /
        (((2 * n + 1)! : ℝ) * ((2 * m - 2 * n)! : ℝ)) ≤
        Real.pi ^ (2 * m) * |α| ^ (2 * (m - n)) /
        (((2 * n)! : ℝ) * ((2 * (m - n))! : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hchoose : ((2 * m)! : ℝ) =
        (Nat.choose (2 * m) (2 * n) : ℝ) * (((2 * n)! : ℝ) * ((2 * (m - n))! : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (show 2 * n ≤ 2 * m by omega)
      have hsub' : 2 * m - 2 * n = 2 * (m - n) := by omega
      rw [hsub', mul_assoc] at hnat
      exact_mod_cast hnat.symm
    have h2m_pos : (0 : ℝ) < ((2 * m)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hdiv2 : 1 / (((2 * n)! : ℝ) * ((2 * (m - n))! : ℝ)) ≤
        (4 : ℝ) ^ m / ((2 * m)! : ℝ) := by
      rw [div_le_div_iff₀ hden_pos h2m_pos, one_mul, hchoose]
      have hc_le : (Nat.choose (2 * m) (2 * n) : ℝ) ≤ (4 : ℝ) ^ m := by
        have hnat_c : Nat.choose (2 * m) (2 * n) ≤ 2 ^ (2 * m) :=
          Nat.choose_le_two_pow (2 * m) (2 * n)
        have hcast : (Nat.choose (2 * m) (2 * n) : ℝ) ≤ ((2 ^ (2 * m) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat_c
        push_cast at hcast
        refine hcast.trans_eq ?_
        rw [pow_mul]
        norm_num
      exact mul_le_mul_of_nonneg_right hc_le hden_pos.le
    have hα_le : |α| ^ (2 * (m - n)) ≤ M ^ (2 * m) := by
      calc
        |α| ^ (2 * (m - n)) ≤ M ^ (2 * (m - n)) := pow_le_pow_left₀ (abs_nonneg α) hMα _
        _ ≤ M ^ (2 * m) := pow_le_pow_right₀ hM1 (by omega)
    calc
      Real.pi ^ (2 * m) * |α| ^ (2 * (m - n)) /
          (((2 * n + 1)! : ℝ) * ((2 * m - 2 * n)! : ℝ))
          ≤ Real.pi ^ (2 * m) * |α| ^ (2 * (m - n)) /
            (((2 * n)! : ℝ) * ((2 * (m - n))! : ℝ)) := hdiv1
      _ = (Real.pi ^ (2 * m) * |α| ^ (2 * (m - n))) *
            (1 / (((2 * n)! : ℝ) * ((2 * (m - n))! : ℝ))) := by ring
      _ ≤ (Real.pi ^ (2 * m) * M ^ (2 * m)) * ((4 : ℝ) ^ m / ((2 * m)! : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hα_le (pow_nonneg Real.pi_pos.le _))
            hdiv2 (by positivity) (by positivity)
      _ = (4 * Real.pi ^ 2 * M ^ 2) ^ m / ((2 * m)! : ℝ) := by
          rw [mul_div_assoc', pow_mul Real.pi 2 m, pow_mul M 2 m, ← mul_pow, ← mul_pow]
          congr 1
          ring
  calc
    |∑ n ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ m * Real.pi ^ (2 * m) * α ^ (2 * (m - n)) /
          (((2 * n + 1)! : ℝ) * ((2 * m - 2 * n)! : ℝ))|
        ≤ ∑ n ∈ Finset.range (m + 1),
            |(-1 : ℝ) ^ m * Real.pi ^ (2 * m) * α ^ (2 * (m - n)) /
              (((2 * n + 1)! : ℝ) * ((2 * m - 2 * n)! : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range (m + 1), (4 * Real.pi ^ 2 * M ^ 2) ^ m / ((2 * m)! : ℝ) :=
        Finset.sum_le_sum hterm
    _ = ((m + 1 : ℕ) : ℝ) * ((4 * Real.pi ^ 2 * M ^ 2) ^ m / ((2 * m)! : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ m * ((4 * Real.pi ^ 2 * M ^ 2) ^ m / ((2 * m)! : ℝ)) := by
        have hm1 : (m + 1 : ℕ) ≤ 2 ^ m := Nat.lt_two_pow_self
        have hm1' : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hm1
        exact mul_le_mul_of_nonneg_right hm1' (by positivity)
    _ = (8 * Real.pi ^ 2 * M ^ 2) ^ m / ((2 * m)! : ℝ) := by
        rw [mul_div_assoc', ← mul_pow]
        congr 1
        ring

private lemma abs_rcLambda_le (α : ℝ) (p : ℕ) :
    |rcLambda α p| ≤ (512 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ p / ((2 * p)! : ℝ) := by
  rw [rcLambda_def]
  set M := max |α| 1
  have hM1 : 1 ≤ M := le_max_right |α| 1
  have hMα : |α| ≤ M := le_max_left |α| 1
  have h2p_pos : (0 : ℝ) < ((2 * p)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hterm : ∀ n ∈ Finset.range (p + 1), ∀ l ∈ Finset.range (p - n + 1),
      ∀ k ∈ Finset.range (p - n - l + 1),
        |(-1 : ℝ) ^ p * Real.pi ^ (2 * p) * α ^ (2 * (p - l - n)) /
          (((2 * n + 1)! : ℝ) * ((2 * l + 1)! : ℝ) * ((2 * k)! : ℝ) *
            ((2 * (p - n - l - k))! : ℝ))| ≤
        (64 * Real.pi ^ 2 * M ^ 2) ^ p / ((2 * p)! : ℝ) := by
    intro n hn l hl k hk
    have hnp : n ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hlp : l ≤ p - n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hkp : k ≤ p - n - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set j := p - n - l - k
    have h2sum : 2 * n + 2 * l + 2 * k + 2 * j = 2 * p := by omega
    have hden_pos :
        (0 : ℝ) < ((2 * n)! : ℝ) * ((2 * l)! : ℝ) * ((2 * k)! : ℝ) * ((2 * j)! : ℝ) := by
      positivity
    have hden_pos' :
        (0 : ℝ) < ((2 * n + 1)! : ℝ) * ((2 * l + 1)! : ℝ) * ((2 * k)! : ℝ) * ((2 * j)! : ℝ) := by
      positivity
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos Real.pi_pos _), abs_pow, abs_of_pos hden_pos']
    have hden_le :
        ((2 * n)! : ℝ) * ((2 * l)! : ℝ) * ((2 * k)! : ℝ) * ((2 * j)! : ℝ) ≤
          ((2 * n + 1)! : ℝ) * ((2 * l + 1)! : ℝ) * ((2 * k)! : ℝ) * ((2 * j)! : ℝ) := by
      gcongr <;> omega
    have hfac_nat :
        (2 * p)! = Nat.choose (2 * p) (2 * n + 2 * l) *
          Nat.choose (2 * n + 2 * l) (2 * n) * Nat.choose (2 * k + 2 * j) (2 * k) *
          ((2 * n)! * (2 * l)! * (2 * k)! * (2 * j)!) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * n + 2 * l ≤ 2 * p by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show 2 * n ≤ 2 * n + 2 * l by omega)
      have h3 := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 2 * k + 2 * j by omega)
      have hs1 : 2 * p - (2 * n + 2 * l) = 2 * k + 2 * j := by omega
      have hs2 : 2 * n + 2 * l - 2 * n = 2 * l := by omega
      have hs3 : 2 * k + 2 * j - 2 * k = 2 * j := by omega
      rw [hs1, mul_assoc] at h1
      rw [hs2, mul_assoc] at h2
      rw [hs3, mul_assoc] at h3
      calc
        (2 * p)! = Nat.choose (2 * p) (2 * n + 2 * l) * ((2 * n + 2 * l)! * (2 * k + 2 * j)!) :=
          h1.symm
        _ = Nat.choose (2 * p) (2 * n + 2 * l) *
              ((Nat.choose (2 * n + 2 * l) (2 * n) * ((2 * n)! * (2 * l)!)) *
                (Nat.choose (2 * k + 2 * j) (2 * k) * ((2 * k)! * (2 * j)!))) := by
            rw [← h2, ← h3]
        _ = Nat.choose (2 * p) (2 * n + 2 * l) *
              Nat.choose (2 * n + 2 * l) (2 * n) * Nat.choose (2 * k + 2 * j) (2 * k) *
              ((2 * n)! * (2 * l)! * (2 * k)! * (2 * j)!) := by ring
    have hc1 : (Nat.choose (2 * p) (2 * n + 2 * l) : ℝ) ≤ (4 : ℝ) ^ p := by
      have hnat : Nat.choose (2 * p) (2 * n + 2 * l) ≤ 2 ^ (2 * p) :=
        Nat.choose_le_two_pow _ _
      have hcast : (Nat.choose (2 * p) (2 * n + 2 * l) : ℝ) ≤ ((2 ^ (2 * p) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      push_cast at hcast
      refine hcast.trans_eq ?_
      rw [pow_mul]
      norm_num
    have hc2 : (Nat.choose (2 * n + 2 * l) (2 * n) : ℝ) ≤ (4 : ℝ) ^ p := by
      have hnat : Nat.choose (2 * n + 2 * l) (2 * n) ≤ 2 ^ (2 * p) :=
        (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hcast : (Nat.choose (2 * n + 2 * l) (2 * n) : ℝ) ≤ ((2 ^ (2 * p) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      push_cast at hcast
      refine hcast.trans_eq ?_
      rw [pow_mul]
      norm_num
    have hc3 : (Nat.choose (2 * k + 2 * j) (2 * k) : ℝ) ≤ (4 : ℝ) ^ p := by
      have hnat : Nat.choose (2 * k + 2 * j) (2 * k) ≤ 2 ^ (2 * p) :=
        (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hcast : (Nat.choose (2 * k + 2 * j) (2 * k) : ℝ) ≤ ((2 ^ (2 * p) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      push_cast at hcast
      refine hcast.trans_eq ?_
      rw [pow_mul]
      norm_num
    have hfac_real : ((2 * p)! : ℝ) =
        (Nat.choose (2 * p) (2 * n + 2 * l) : ℝ) *
          (Nat.choose (2 * n + 2 * l) (2 * n) : ℝ) *
          (Nat.choose (2 * k + 2 * j) (2 * k) : ℝ) *
          (((2 * n)! : ℝ) * ((2 * l)! : ℝ) * ((2 * k)! : ℝ) * ((2 * j)! : ℝ)) := by
      exact_mod_cast hfac_nat
    have hdiv2 : 1 / (((2 * n)! : ℝ) * ((2 * l)! : ℝ) * ((2 * k)! : ℝ) * ((2 * j)! : ℝ)) ≤
        (64 : ℝ) ^ p / ((2 * p)! : ℝ) := by
      rw [div_le_div_iff₀ hden_pos h2p_pos, one_mul, hfac_real]
      have hprod_c :
          (Nat.choose (2 * p) (2 * n + 2 * l) : ℝ) *
            (Nat.choose (2 * n + 2 * l) (2 * n) : ℝ) *
            (Nat.choose (2 * k + 2 * j) (2 * k) : ℝ) ≤ (64 : ℝ) ^ p := by
        calc
          (Nat.choose (2 * p) (2 * n + 2 * l) : ℝ) *
              (Nat.choose (2 * n + 2 * l) (2 * n) : ℝ) *
              (Nat.choose (2 * k + 2 * j) (2 * k) : ℝ)
              ≤ (4 : ℝ) ^ p * (4 : ℝ) ^ p * (4 : ℝ) ^ p :=
            mul_le_mul (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity))
              hc3 (Nat.cast_nonneg _) (by positivity)
          _ = (64 : ℝ) ^ p := by
            rw [← mul_pow, ← mul_pow]
            norm_num
      exact mul_le_mul_of_nonneg_right hprod_c hden_pos.le
    have hα_le : |α| ^ (2 * (p - l - n)) ≤ M ^ (2 * p) := by
      calc
        |α| ^ (2 * (p - l - n)) ≤ M ^ (2 * (p - l - n)) := pow_le_pow_left₀ (abs_nonneg α) hMα _
        _ ≤ M ^ (2 * p) := pow_le_pow_right₀ hM1 (by omega)
    calc
      Real.pi ^ (2 * p) * |α| ^ (2 * (p - l - n)) /
          (((2 * n + 1)! : ℝ) * ((2 * l + 1)! : ℝ) * ((2 * k)! : ℝ) * ((2 * j)! : ℝ))
          ≤ Real.pi ^ (2 * p) * |α| ^ (2 * (p - l - n)) /
            (((2 * n)! : ℝ) * ((2 * l)! : ℝ) * ((2 * k)! : ℝ) * ((2 * j)! : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ = (Real.pi ^ (2 * p) * |α| ^ (2 * (p - l - n))) *
            (1 / (((2 * n)! : ℝ) * ((2 * l)! : ℝ) * ((2 * k)! : ℝ) * ((2 * j)! : ℝ))) := by ring
      _ ≤ (Real.pi ^ (2 * p) * M ^ (2 * p)) * ((64 : ℝ) ^ p / ((2 * p)! : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hα_le (pow_nonneg Real.pi_pos.le _))
            hdiv2 (by positivity) (by positivity)
      _ = (64 * Real.pi ^ 2 * M ^ 2) ^ p / ((2 * p)! : ℝ) := by
          rw [mul_div_assoc', pow_mul Real.pi 2 p, pow_mul M 2 p, ← mul_pow, ← mul_pow]
          congr 1
          ring
  set B := (64 * Real.pi ^ 2 * M ^ 2) ^ p / ((2 * p)! : ℝ)
  have hB_nonneg : 0 ≤ B := by positivity
  have hp1 : ((p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast (Nat.lt_two_pow_self (n := p))
  have hcard1 : ∀ n ∈ Finset.range (p + 1), ∀ l ∈ Finset.range (p - n + 1),
      ((p - n - l + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ p := by
    intro n _ l _
    have hnat : p - n - l + 1 ≤ p + 1 := by omega
    exact (Nat.cast_le.mpr hnat).trans hp1
  have hcard2 : ∀ n ∈ Finset.range (p + 1),
      ((p - n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ p := by
    intro n _
    have hnat : p - n + 1 ≤ p + 1 := by omega
    exact (Nat.cast_le.mpr hnat).trans hp1
  calc
    |∑ n ∈ Finset.range (p + 1), ∑ l ∈ Finset.range (p - n + 1),
        ∑ k ∈ Finset.range (p - n - l + 1),
          (-1 : ℝ) ^ p * Real.pi ^ (2 * p) * α ^ (2 * (p - l - n)) /
            (((2 * n + 1)! : ℝ) * ((2 * l + 1)! : ℝ) * ((2 * k)! : ℝ) *
              ((2 * (p - n - l - k))! : ℝ))|
        ≤ ∑ n ∈ Finset.range (p + 1),
            |∑ l ∈ Finset.range (p - n + 1), ∑ k ∈ Finset.range (p - n - l + 1),
              (-1 : ℝ) ^ p * Real.pi ^ (2 * p) * α ^ (2 * (p - l - n)) /
                (((2 * n + 1)! : ℝ) * ((2 * l + 1)! : ℝ) * ((2 * k)! : ℝ) *
                  ((2 * (p - n - l - k))! : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range (p + 1), ∑ l ∈ Finset.range (p - n + 1),
          |∑ k ∈ Finset.range (p - n - l + 1),
            (-1 : ℝ) ^ p * Real.pi ^ (2 * p) * α ^ (2 * (p - l - n)) /
              (((2 * n + 1)! : ℝ) * ((2 * l + 1)! : ℝ) * ((2 * k)! : ℝ) *
                ((2 * (p - n - l - k))! : ℝ))| :=
        Finset.sum_le_sum fun n _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range (p + 1), ∑ l ∈ Finset.range (p - n + 1),
          ∑ k ∈ Finset.range (p - n - l + 1),
            |(-1 : ℝ) ^ p * Real.pi ^ (2 * p) * α ^ (2 * (p - l - n)) /
              (((2 * n + 1)! : ℝ) * ((2 * l + 1)! : ℝ) * ((2 * k)! : ℝ) *
                ((2 * (p - n - l - k))! : ℝ))| :=
        Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun l _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range (p + 1), ∑ l ∈ Finset.range (p - n + 1),
          ∑ _k ∈ Finset.range (p - n - l + 1), B :=
        Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun l hl ↦
          Finset.sum_le_sum fun k hk ↦ hterm n hn l hl k hk
    _ = ∑ n ∈ Finset.range (p + 1), ∑ l ∈ Finset.range (p - n + 1),
          ((p - n - l + 1 : ℕ) : ℝ) * B := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.range (p + 1), ∑ _l ∈ Finset.range (p - n + 1), (2 : ℝ) ^ p * B :=
        Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun l hl ↦
          mul_le_mul_of_nonneg_right (hcard1 n hn l hl) hB_nonneg
    _ = ∑ n ∈ Finset.range (p + 1), ((p - n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ p * B) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _n ∈ Finset.range (p + 1), (2 : ℝ) ^ p * ((2 : ℝ) ^ p * B) :=
        Finset.sum_le_sum fun n hn ↦
          mul_le_mul_of_nonneg_right (hcard2 n hn) (by positivity)
    _ = ((p + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ p * ((2 : ℝ) ^ p * B)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ p * ((2 : ℝ) ^ p * B)) :=
        mul_le_mul_of_nonneg_right hp1 (by positivity)
    _ = (512 * Real.pi ^ 2 * M ^ 2) ^ p / ((2 * p)! : ℝ) := by
        dsimp only [B]
        have hpow : (2 : ℝ) ^ p * ((2 : ℝ) ^ p * ((2 : ℝ) ^ p * (64 * Real.pi ^ 2 * M ^ 2) ^ p)) =
            (512 * Real.pi ^ 2 * M ^ 2) ^ p := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]
          congr 1
          ring
        rw [← hpow]
        ring

private lemma summable_norm_rcKappa_moment (α σEps : ℝ) :
    Summable (fun m : ℕ ↦ ‖rcKappa α m * σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)‖) := by
  set C := 8 * Real.pi ^ 2 * (max |α| 1) ^ 2 * σEps ^ 2
  refine Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
    (Real.summable_pow_div_factorial C)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  have h1 := abs_rcKappa_le α m
  have h2 := doubleFactorial_div_two_mul_factorial m
  have hdiv : (1 : ℝ) / ((2 : ℝ) ^ m * (m ! : ℝ)) ≤ 1 / (m ! : ℝ) := by
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hmpos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact div_le_div_of_nonneg_left zero_le_one hmpos
      (by simpa using mul_le_mul_of_nonneg_right h2m hmpos.le)
  calc
    |rcKappa α m| * |σEps| ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)
        ≤ ((8 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ m / ((2 * m)! : ℝ)) *
            (|σEps| ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (8 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ m * (σEps ^ 2) ^ m *
          (((2 * m - 1 : ℕ)‼ : ℝ) / ((2 * m)! : ℝ)) := by
        rw [pow_mul |σEps| 2 m, sq_abs]
        ring
    _ = (8 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ m * (σEps ^ 2) ^ m *
          (1 / ((2 : ℝ) ^ m * (m ! : ℝ))) := by rw [h2]
    _ ≤ (8 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ m * (σEps ^ 2) ^ m * (1 / (m ! : ℝ)) := by
        gcongr
    _ = C ^ m / (m ! : ℝ) := by
        dsimp only [C]
        rw [← mul_pow, mul_one_div]

private lemma summable_norm_rcLambda_moment (α σEps : ℝ) :
    Summable (fun p : ℕ ↦ ‖rcLambda α p * σEps ^ (2 * p) * ((2 * p - 1 : ℕ)‼ : ℝ)‖) := by
  set C := 512 * Real.pi ^ 2 * (max |α| 1) ^ 2 * σEps ^ 2
  refine Summable.of_nonneg_of_le (fun p ↦ norm_nonneg _) (fun p ↦ ?_)
    (Real.summable_pow_div_factorial C)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  have h1 := abs_rcLambda_le α p
  have h2 := doubleFactorial_div_two_mul_factorial p
  have hdiv : (1 : ℝ) / ((2 : ℝ) ^ p * (p ! : ℝ)) ≤ 1 / (p ! : ℝ) := by
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    have hppos : (0 : ℝ) < (p ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact div_le_div_of_nonneg_left zero_le_one hppos
      (by simpa using mul_le_mul_of_nonneg_right h2p hppos.le)
  calc
    |rcLambda α p| * |σEps| ^ (2 * p) * ((2 * p - 1 : ℕ)‼ : ℝ)
        ≤ ((512 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ p / ((2 * p)! : ℝ)) *
            (|σEps| ^ (2 * p) * ((2 * p - 1 : ℕ)‼ : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (512 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ p * (σEps ^ 2) ^ p *
          (((2 * p - 1 : ℕ)‼ : ℝ) / ((2 * p)! : ℝ)) := by
        rw [pow_mul |σEps| 2 p, sq_abs]
        ring
    _ = (512 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ p * (σEps ^ 2) ^ p *
          (1 / ((2 : ℝ) ^ p * (p ! : ℝ))) := by rw [h2]
    _ ≤ (512 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ p * (σEps ^ 2) ^ p * (1 / (p ! : ℝ)) := by
        gcongr
    _ = C ^ p / (p ! : ℝ) := by
        dsimp only [C]
        rw [← mul_pow, mul_one_div]

private lemma summable_norm_rcLambda_moment_add_one (α σEps : ℝ) :
    Summable (fun p : ℕ ↦
      ‖rcLambda α p * σEps ^ (2 * (p + 1)) * ((2 * (p + 1) - 1 : ℕ)‼ : ℝ)‖) := by
  set C := 512 * Real.pi ^ 2 * (max |α| 1) ^ 2 * σEps ^ 2
  refine Summable.of_nonneg_of_le (fun p ↦ norm_nonneg _) (fun p ↦ ?_)
    ((Real.summable_pow_div_factorial C).const_smul (2 * σEps ^ 2))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  have h1 := abs_rcLambda_le α p
  have h2 := doubleFactorial_div_two_mul_factorial p
  have hdf : ((2 * (p + 1) - 1 : ℕ)‼ : ℝ) = ((2 * p + 1 : ℕ) : ℝ) * ((2 * p - 1 : ℕ)‼ : ℝ) := by
    have hnat : (2 * (p + 1) - 1)‼ = (2 * p + 1) * (2 * p - 1)‼ := by
      cases p with
      | zero => simp
      | succ j =>
        have heq : 2 * (j + 1 + 1) - 1 = (2 * j + 1) + 2 := by omega
        have heq2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        rw [heq, heq2, Nat.doubleFactorial_add_two]
        ring
    exact_mod_cast hnat
  have hp1 : ((2 * p + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ p := by
    have hnat : 2 * p + 1 ≤ 2 * (p + 1) := by omega
    have hnat2 : 2 * (p + 1) ≤ 2 * 2 ^ p := Nat.mul_le_mul_left 2 Nat.lt_two_pow_self
    exact_mod_cast hnat.trans hnat2
  rw [hdf]
  calc
    |rcLambda α p| * |σEps| ^ (2 * (p + 1)) * (((2 * p + 1 : ℕ) : ℝ) * ((2 * p - 1 : ℕ)‼ : ℝ))
        ≤ ((512 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ p / ((2 * p)! : ℝ)) *
            (|σEps| ^ (2 * (p + 1)) * (((2 * p + 1 : ℕ) : ℝ) * ((2 * p - 1 : ℕ)‼ : ℝ))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (512 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ p * σEps ^ 2 * (σEps ^ 2) ^ p *
          ((2 * p + 1 : ℕ) : ℝ) * (((2 * p - 1 : ℕ)‼ : ℝ) / ((2 * p)! : ℝ)) := by
        rw [pow_mul |σEps| 2 (p + 1), sq_abs]
        ring
    _ = (512 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ p * σEps ^ 2 * (σEps ^ 2) ^ p *
          ((2 * p + 1 : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ p * (p ! : ℝ))) := by rw [h2]
    _ ≤ (512 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ p * σEps ^ 2 * (σEps ^ 2) ^ p *
          (2 * (2 : ℝ) ^ p) * (1 / ((2 : ℝ) ^ p * (p ! : ℝ))) := by
        gcongr
    _ = (2 * σEps ^ 2) • (C ^ p / (p ! : ℝ)) := by
        dsimp only [C]
        have h2c : (2 : ℝ) ^ p / (2 : ℝ) ^ p = 1 := div_self (by positivity)
        have hpow : (512 * Real.pi ^ 2 * max |α| 1 ^ 2) ^ p * (σEps ^ 2) ^ p =
            (512 * Real.pi ^ 2 * max |α| 1 ^ 2 * σEps ^ 2) ^ p := (mul_pow _ _ p).symm
        rw [smul_eq_mul]
        calc
          (512 * Real.pi ^ 2 * max |α| 1 ^ 2) ^ p * σEps ^ 2 * (σEps ^ 2) ^ p *
              (2 * (2 : ℝ) ^ p) * (1 / ((2 : ℝ) ^ p * (p ! : ℝ)))
              = (2 * σEps ^ 2) *
                  (((512 * Real.pi ^ 2 * max |α| 1 ^ 2) ^ p * (σEps ^ 2) ^ p) / (p ! : ℝ)) *
                  ((2 : ℝ) ^ p / (2 : ℝ) ^ p) := by ring
          _ = (2 * σEps ^ 2) *
                ((512 * Real.pi ^ 2 * max |α| 1 ^ 2 * σEps ^ 2) ^ p / (p ! : ℝ)) := by
                rw [hpow, h2c, mul_one]

private lemma summable_norm_rcLambda_moment_add_two (α σEps : ℝ) :
    Summable (fun p : ℕ ↦
      ‖rcLambda α p * σEps ^ (2 * (p + 2)) * ((2 * (p + 2) - 1 : ℕ)‼ : ℝ)‖) := by
  set C := 1024 * Real.pi ^ 2 * (max |α| 1) ^ 2 * σEps ^ 2
  refine Summable.of_nonneg_of_le (fun p ↦ norm_nonneg _) (fun p ↦ ?_)
    ((Real.summable_pow_div_factorial C).const_smul (16 * σEps ^ 4))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  have h1 := abs_rcLambda_le α p
  have h2 := doubleFactorial_div_two_mul_factorial p
  have hdf : ((2 * (p + 2) - 1 : ℕ)‼ : ℝ) =
      ((2 * p + 3 : ℕ) : ℝ) * ((2 * p + 1 : ℕ) : ℝ) * ((2 * p - 1 : ℕ)‼ : ℝ) := by
    have hnat : (2 * (p + 2) - 1)‼ = (2 * p + 3) * (2 * p + 1) * (2 * p - 1)‼ := by
      have heq : 2 * (p + 2) - 1 = (2 * p + 1) + 2 := by omega
      rw [heq, Nat.doubleFactorial_add_two]
      cases p with
      | zero => simp
      | succ j =>
        have heq1 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
        have heq2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        rw [heq1, heq2, Nat.doubleFactorial_add_two]
        ring
    exact_mod_cast hnat
  have hp3 : ((2 * p + 3 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ p := by
    have hnat : 2 * p + 3 ≤ 4 * (p + 1) := by omega
    have hnat2 : 4 * (p + 1) ≤ 4 * 2 ^ p := Nat.mul_le_mul_left 4 Nat.lt_two_pow_self
    exact_mod_cast hnat.trans hnat2
  have hp1 : ((2 * p + 1 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ p := by
    have hnat : 2 * p + 1 ≤ 4 * (p + 1) := by omega
    have hnat2 : 4 * (p + 1) ≤ 4 * 2 ^ p := Nat.mul_le_mul_left 4 Nat.lt_two_pow_self
    exact_mod_cast hnat.trans hnat2
  rw [hdf]
  calc
    |rcLambda α p| * |σEps| ^ (2 * (p + 2)) *
        (((2 * p + 3 : ℕ) : ℝ) * ((2 * p + 1 : ℕ) : ℝ) * ((2 * p - 1 : ℕ)‼ : ℝ))
        ≤ ((512 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ p / ((2 * p)! : ℝ)) *
            (|σEps| ^ (2 * (p + 2)) *
              (((2 * p + 3 : ℕ) : ℝ) * ((2 * p + 1 : ℕ) : ℝ) * ((2 * p - 1 : ℕ)‼ : ℝ))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (512 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ p * σEps ^ 4 * (σEps ^ 2) ^ p *
          ((2 * p + 3 : ℕ) : ℝ) * ((2 * p + 1 : ℕ) : ℝ) *
          (((2 * p - 1 : ℕ)‼ : ℝ) / ((2 * p)! : ℝ)) := by
        rw [pow_mul |σEps| 2 (p + 2), sq_abs]
        ring
    _ = (512 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ p * σEps ^ 4 * (σEps ^ 2) ^ p *
          ((2 * p + 3 : ℕ) : ℝ) * ((2 * p + 1 : ℕ) : ℝ) *
          (1 / ((2 : ℝ) ^ p * (p ! : ℝ))) := by rw [h2]
    _ ≤ (512 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ p * σEps ^ 4 * (σEps ^ 2) ^ p *
          (4 * (2 : ℝ) ^ p) * (4 * (2 : ℝ) ^ p) *
          (1 / ((2 : ℝ) ^ p * (p ! : ℝ))) := by
        gcongr
    _ = (16 * σEps ^ 4) • (C ^ p / (p ! : ℝ)) := by
        dsimp only [C]
        have h2c : (2 : ℝ) ^ p / (2 : ℝ) ^ p = 1 := div_self (by positivity)
        have hpow : (512 * Real.pi ^ 2 * max |α| 1 ^ 2) ^ p * (σEps ^ 2) ^ p * (2 : ℝ) ^ p =
            (1024 * Real.pi ^ 2 * max |α| 1 ^ 2 * σEps ^ 2) ^ p := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          ring
        rw [smul_eq_mul]
        calc
          (512 * Real.pi ^ 2 * max |α| 1 ^ 2) ^ p * σEps ^ 4 * (σEps ^ 2) ^ p *
              (4 * (2 : ℝ) ^ p) * (4 * (2 : ℝ) ^ p) * (1 / ((2 : ℝ) ^ p * (p ! : ℝ)))
              = (16 * σEps ^ 4) *
                  (((512 * Real.pi ^ 2 * max |α| 1 ^ 2) ^ p * (σEps ^ 2) ^ p * (2 : ℝ) ^ p) /
                    (p ! : ℝ)) * ((2 : ℝ) ^ p / (2 : ℝ) ^ p) := by ring
          _ = (16 * σEps ^ 4) *
                ((1024 * Real.pi ^ 2 * max |α| 1 ^ 2 * σEps ^ 2) ^ p / (p ! : ℝ)) := by
                rw [hpow, h2c, mul_one]

private lemma integrable_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun ε : ℝ ↦ ε ^ k) (ProbabilityTheory.gaussianReal 0 v) := by
  have hmem := ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := v) k (by simp)
  have hnorm : Integrable (fun ε : ℝ ↦ ‖ε‖ ^ k) (ProbabilityTheory.gaussianReal 0 v) := by
    simpa using hmem.integrable_norm_pow'
  refine hnorm.mono' (by fun_prop) (ae_of_all _ fun ε ↦ ?_)
  rw [norm_pow]

private lemma integral_pow_two_mul_gaussianReal (σEps : ℝ) (m : ℕ) :
    (∫ ε : ℝ, ε ^ (2 * m) ∂ProbabilityTheory.gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) =
      σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ) := by
  let v : ℝ≥0 := ⟨σEps ^ 2, sq_nonneg σEps⟩
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v m
  have hv : (v : ℝ) = σEps ^ 2 := rfl
  simp only [sub_zero] at h
  change ∫ ε : ℝ, ε ^ (2 * m) ∂ProbabilityTheory.gaussianReal 0 v =
    σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)
  rw [h, hv, ← pow_mul]

private lemma doubleFactorial_two_mul_add_one (m : ℕ) :
    ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * ((2 * m - 1 : ℕ)‼ : ℝ) := by
  have hnat : (2 * (m + 1) - 1)‼ = (2 * m + 1) * (2 * m - 1)‼ := by
    cases m with
    | zero => simp
    | succ j =>
      have heq : 2 * (j + 1 + 1) - 1 = (2 * j + 1) + 2 := by omega
      have heq2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [heq, heq2, Nat.doubleFactorial_add_two]
      ring
  exact_mod_cast hnat

private lemma summable_norm_rcKappa_moment_add_one (α σEps : ℝ) :
    Summable (fun m : ℕ ↦
      ‖rcKappa α m * σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ)‖) := by
  set C := 8 * Real.pi ^ 2 * (max |α| 1) ^ 2 * σEps ^ 2
  refine Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
    ((Real.summable_pow_div_factorial C).const_smul (2 * σEps ^ 2))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  have h1 := abs_rcKappa_le α m
  have h2 := doubleFactorial_div_two_mul_factorial m
  have hp1 : ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
    have hnat : 2 * m + 1 ≤ 2 * (m + 1) := by omega
    have hnat2 : 2 * (m + 1) ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 Nat.lt_two_pow_self
    exact_mod_cast hnat.trans hnat2
  rw [doubleFactorial_two_mul_add_one m]
  calc
    |rcKappa α m| * |σEps| ^ (2 * (m + 1)) * (((2 * m + 1 : ℕ) : ℝ) * ((2 * m - 1 : ℕ)‼ : ℝ))
        ≤ ((8 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ m / ((2 * m)! : ℝ)) *
            (|σEps| ^ (2 * (m + 1)) * (((2 * m + 1 : ℕ) : ℝ) * ((2 * m - 1 : ℕ)‼ : ℝ))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (8 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ m * σEps ^ 2 * (σEps ^ 2) ^ m *
          ((2 * m + 1 : ℕ) : ℝ) * (((2 * m - 1 : ℕ)‼ : ℝ) / ((2 * m)! : ℝ)) := by
        rw [pow_mul |σEps| 2 (m + 1), sq_abs]
        ring
    _ = (8 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ m * σEps ^ 2 * (σEps ^ 2) ^ m *
          ((2 * m + 1 : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ m * (m ! : ℝ))) := by rw [h2]
    _ ≤ (8 * Real.pi ^ 2 * (max |α| 1) ^ 2) ^ m * σEps ^ 2 * (σEps ^ 2) ^ m *
          (2 * (2 : ℝ) ^ m) * (1 / ((2 : ℝ) ^ m * (m ! : ℝ))) := by
        gcongr
    _ = (2 * σEps ^ 2) • (C ^ m / (m ! : ℝ)) := by
        dsimp only [C]
        have h2c : (2 : ℝ) ^ m / (2 : ℝ) ^ m = 1 := div_self (by positivity)
        have hpow : (8 * Real.pi ^ 2 * max |α| 1 ^ 2) ^ m * (σEps ^ 2) ^ m =
            (8 * Real.pi ^ 2 * max |α| 1 ^ 2 * σEps ^ 2) ^ m := (mul_pow _ _ m).symm
        rw [smul_eq_mul]
        calc
          (8 * Real.pi ^ 2 * max |α| 1 ^ 2) ^ m * σEps ^ 2 * (σEps ^ 2) ^ m *
              (2 * (2 : ℝ) ^ m) * (1 / ((2 : ℝ) ^ m * (m ! : ℝ)))
              = (2 * σEps ^ 2) *
                  (((8 * Real.pi ^ 2 * max |α| 1 ^ 2) ^ m * (σEps ^ 2) ^ m) / (m ! : ℝ)) *
                  ((2 : ℝ) ^ m / (2 : ℝ) ^ m) := by ring
          _ = (2 * σEps ^ 2) *
                ((8 * Real.pi ^ 2 * max |α| 1 ^ 2 * σEps ^ 2) ^ m / (m ! : ℝ)) := by
                rw [hpow, h2c, mul_one]

end GaussianMomentHelpers

/-- First-moment Gaussian expectation formula for the geometric-series RC approximation:
`∫ ε, rcApproxFirst T α ε dN(0, σEps^2) = (1 / T) * rcMeanApprox α σEps`. -/
theorem integral_rcApproxFirst_gaussianReal (T α σEps : ℝ) :
    ∫ ε, rcApproxFirst T α ε ∂(ProbabilityTheory.gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) =
      (1 / T) * rcMeanApprox α σEps := by
  set μ := ProbabilityTheory.gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩
  have hpull :
      (∫ ε, rcApproxFirst T α ε ∂μ) =
        (1 / T) * ∫ ε, rcNumer α ε * (1 + 4 * α ^ 2 * ε ^ 2) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ε ↦ ?_)
    rw [rcApproxFirst_def, mul_assoc]
  rw [hpull]
  congr 1
  let F : ℕ → ℝ → ℝ := fun m ε ↦ rcKappa α m * ε ^ (2 * m) * (1 + 4 * α ^ 2 * ε ^ 2)
  have hF_eq : ∀ m ε,
      F m ε = rcKappa α m * ε ^ (2 * m) + 4 * α ^ 2 * rcKappa α m * ε ^ (2 * (m + 1)) := by
    intro m ε
    dsimp only [F]
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    ring
  have hF_int : ∀ m, Integrable (F m) μ := by
    intro m
    have heq : F m = fun ε ↦
        rcKappa α m * ε ^ (2 * m) + 4 * α ^ 2 * rcKappa α m * ε ^ (2 * (m + 1)) :=
      funext (hF_eq m)
    rw [heq]
    exact ((integrable_pow_gaussianReal _ (2 * m)).const_mul _).add
      ((integrable_pow_gaussianReal _ (2 * (m + 1))).const_mul _)
  have hF_mom : ∀ m,
      (∫ ε, F m ε ∂μ) =
        rcKappa α m * σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ) +
          4 * α ^ 2 * (rcKappa α m * σEps ^ (2 * m + 2) * ((2 * m + 1 : ℕ)‼ : ℝ)) := by
    intro m
    have hi1 : Integrable (fun ε : ℝ ↦ rcKappa α m * ε ^ (2 * m)) μ :=
      (integrable_pow_gaussianReal _ (2 * m)).const_mul _
    have hi2 : Integrable (fun ε : ℝ ↦ 4 * α ^ 2 * rcKappa α m * ε ^ (2 * (m + 1))) μ :=
      (integrable_pow_gaussianReal _ (2 * (m + 1))).const_mul _
    calc
      ∫ ε, F m ε ∂μ
          = ∫ ε, (rcKappa α m * ε ^ (2 * m) +
              4 * α ^ 2 * rcKappa α m * ε ^ (2 * (m + 1))) ∂μ := by
            simp_rw [hF_eq m]
      _ = (∫ ε, rcKappa α m * ε ^ (2 * m) ∂μ) +
            (∫ ε, 4 * α ^ 2 * rcKappa α m * ε ^ (2 * (m + 1)) ∂μ) :=
          integral_add hi1 hi2
      _ = rcKappa α m * σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ) +
            4 * α ^ 2 * (rcKappa α m * σEps ^ (2 * m + 2) * ((2 * m + 1 : ℕ)‼ : ℝ)) := by
          rw [integral_const_mul, integral_const_mul,
            integral_pow_two_mul_gaussianReal σEps m,
            integral_pow_two_mul_gaussianReal σEps (m + 1)]
          have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
          have h2' : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          rw [h2', h2]
          ring
  have hsum1_norm := summable_norm_rcKappa_moment α σEps
  have hsum2_norm := summable_norm_rcKappa_moment_add_one α σEps
  have hF_sum : Summable (fun m : ℕ ↦ ∫ ε, ‖F m ε‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (hsum1_norm.add (hsum2_norm.const_smul (4 * α ^ 2)))
    have hnorm_eq : ∀ ε, ‖F m ε‖ =
        |rcKappa α m| * ε ^ (2 * m) + 4 * α ^ 2 * |rcKappa α m| * ε ^ (2 * (m + 1)) := by
      intro ε
      dsimp only [F]
      have hpos : 0 ≤ 1 + 4 * α ^ 2 * ε ^ 2 := by positivity
      have hev1 : 0 ≤ ε ^ (2 * m) := Even.pow_nonneg (even_two_mul m) ε
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hev1, abs_of_nonneg hpos,
        show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      ring
    have hi1 : Integrable (fun ε : ℝ ↦ |rcKappa α m| * ε ^ (2 * m)) μ :=
      (integrable_pow_gaussianReal _ (2 * m)).const_mul _
    have hi2 : Integrable (fun ε : ℝ ↦ 4 * α ^ 2 * |rcKappa α m| * ε ^ (2 * (m + 1))) μ :=
      (integrable_pow_gaussianReal _ (2 * (m + 1))).const_mul _
    calc
      ∫ ε, ‖F m ε‖ ∂μ
          = ∫ ε, (|rcKappa α m| * ε ^ (2 * m) +
              4 * α ^ 2 * |rcKappa α m| * ε ^ (2 * (m + 1))) ∂μ := by
            simp_rw [hnorm_eq]
      _ = (∫ ε, |rcKappa α m| * ε ^ (2 * m) ∂μ) +
            (∫ ε, 4 * α ^ 2 * |rcKappa α m| * ε ^ (2 * (m + 1)) ∂μ) :=
          integral_add hi1 hi2
      _ = ‖rcKappa α m * σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)‖ +
            (4 * α ^ 2) • ‖rcKappa α m * σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ)‖ := by
          have habs : ∀ k : ℕ, |σEps| ^ (2 * k) = σEps ^ (2 * k) :=
            fun k ↦ by rw [pow_mul, sq_abs, ← pow_mul]
          rw [integral_const_mul, integral_const_mul,
            integral_pow_two_mul_gaussianReal σEps m,
            integral_pow_two_mul_gaussianReal σEps (m + 1)]
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast, smul_eq_mul,
            habs m, habs (m + 1)]
          ring
      _ ≤ ‖rcKappa α m * σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)‖ +
            (4 * α ^ 2) • ‖rcKappa α m * σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ)‖ :=
          le_rfl
  have htsum_int :
      (∑' m : ℕ, ∫ ε, F m ε ∂μ) = ∫ ε, ∑' m : ℕ, F m ε ∂μ :=
    integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpt : (fun ε ↦ ∑' m : ℕ, F m ε) = fun ε ↦ rcNumer α ε * (1 + 4 * α ^ 2 * ε ^ 2) := by
    ext ε
    exact HasSum.tsum_eq (HasSum.mul_right (1 + 4 * α ^ 2 * ε ^ 2) (hasSum_rcNumer α ε))
  rw [hpt] at htsum_int
  rw [← htsum_int]
  simp_rw [hF_mom]
  have hsum1 : Summable (fun m : ℕ ↦ rcKappa α m * σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)) :=
    hsum1_norm.of_norm
  have hsum2 : Summable (fun m : ℕ ↦
      4 * α ^ 2 * (rcKappa α m * σEps ^ (2 * m + 2) * ((2 * m + 1 : ℕ)‼ : ℝ))) := by
    have hraw : Summable (fun m : ℕ ↦
        rcKappa α m * σEps ^ (2 * m + 2) * ((2 * m + 1 : ℕ)‼ : ℝ)) := by
      refine hsum2_norm.of_norm.congr fun m ↦ ?_
      have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
      have h2' : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h2', h2]
    exact hraw.const_smul (4 * α ^ 2)
  rw [Summable.tsum_add hsum1 hsum2, tsum_mul_left, hsum1.tsum_eq_zero_add]
  have h0 : rcKappa α 0 * σEps ^ (2 * 0) * ((2 * 0 - 1 : ℕ)‼ : ℝ) = 1 := by simp
  rw [h0, rcMeanApprox_def]

/-- Unit-period first-moment Gaussian expectation formula for the geometric-series RC
approximation: `∫ ε, rcApproxFirst 1 α ε dN(0, σEps^2) = rcMeanApprox α σEps`. -/
theorem integral_rcApproxFirst_gaussianReal_unit (α σEps : ℝ) :
    ∫ ε, rcApproxFirst 1 α ε ∂(ProbabilityTheory.gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) =
      rcMeanApprox α σEps := by
  rw [integral_rcApproxFirst_gaussianReal, div_one, one_mul]

/-- Second-moment Gaussian expectation formula for the geometric-series RC approximation:
`∫ ε, rcApproxSecond T α ε dN(0, σEps^2) = (1 / T ^ 2) * rcMeanSqApprox α σEps`. -/
theorem integral_rcApproxSecond_gaussianReal (T α σEps : ℝ) :
    ∫ ε, rcApproxSecond T α ε ∂(ProbabilityTheory.gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) =
      (1 / T ^ 2) * rcMeanSqApprox α σEps := by
  set μ := ProbabilityTheory.gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩
  have hpull :
      (∫ ε, rcApproxSecond T α ε ∂μ) =
        (1 / T ^ 2) * ∫ ε, rcNumer α ε ^ 2 * (1 + 4 * α ^ 2 * ε ^ 2) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ε ↦ ?_)
    rw [rcApproxSecond_def, mul_assoc]
  rw [hpull]
  congr 1
  let G : ℕ → ℝ → ℝ := fun p ε ↦ rcLambda α p * ε ^ (2 * p) * (1 + 4 * α ^ 2 * ε ^ 2) ^ 2
  have hG_eq : ∀ p ε,
      G p ε = rcLambda α p * ε ^ (2 * p) +
        8 * α ^ 2 * rcLambda α p * ε ^ (2 * (p + 1)) +
        16 * α ^ 4 * rcLambda α p * ε ^ (2 * (p + 2)) := by
    intro p ε
    dsimp only [G]
    rw [show 2 * (p + 1) = 2 * p + 2 by omega, show 2 * (p + 2) = 2 * p + 4 by omega,
      pow_add, pow_add]
    ring
  have hG_int : ∀ p, Integrable (G p) μ := by
    intro p
    have heq : G p = fun ε ↦
        rcLambda α p * ε ^ (2 * p) +
          8 * α ^ 2 * rcLambda α p * ε ^ (2 * (p + 1)) +
          16 * α ^ 4 * rcLambda α p * ε ^ (2 * (p + 2)) :=
      funext (hG_eq p)
    rw [heq]
    exact (((integrable_pow_gaussianReal _ (2 * p)).const_mul _).add
      ((integrable_pow_gaussianReal _ (2 * (p + 1))).const_mul _)).add
      ((integrable_pow_gaussianReal _ (2 * (p + 2))).const_mul _)
  have hG_mom : ∀ p,
      (∫ ε, G p ε ∂μ) =
        rcLambda α p * σEps ^ (2 * p) * ((2 * p - 1 : ℕ)‼ : ℝ) +
          8 * α ^ 2 * (rcLambda α p * σEps ^ (2 * p + 2) * ((2 * p + 1 : ℕ)‼ : ℝ)) +
          16 * α ^ 4 * (rcLambda α p * σEps ^ (2 * p + 4) * ((2 * p + 3 : ℕ)‼ : ℝ)) := by
    intro p
    have hi1 : Integrable (fun ε : ℝ ↦ rcLambda α p * ε ^ (2 * p)) μ :=
      (integrable_pow_gaussianReal _ (2 * p)).const_mul _
    have hi2 : Integrable (fun ε : ℝ ↦ 8 * α ^ 2 * rcLambda α p * ε ^ (2 * (p + 1))) μ :=
      (integrable_pow_gaussianReal _ (2 * (p + 1))).const_mul _
    have hi3 : Integrable (fun ε : ℝ ↦ 16 * α ^ 4 * rcLambda α p * ε ^ (2 * (p + 2))) μ :=
      (integrable_pow_gaussianReal _ (2 * (p + 2))).const_mul _
    calc
      ∫ ε, G p ε ∂μ
          = ∫ ε, (rcLambda α p * ε ^ (2 * p) +
              8 * α ^ 2 * rcLambda α p * ε ^ (2 * (p + 1)) +
              16 * α ^ 4 * rcLambda α p * ε ^ (2 * (p + 2))) ∂μ := by
            simp_rw [hG_eq p]
      _ = (∫ ε, (rcLambda α p * ε ^ (2 * p) +
              8 * α ^ 2 * rcLambda α p * ε ^ (2 * (p + 1))) ∂μ) +
            (∫ ε, 16 * α ^ 4 * rcLambda α p * ε ^ (2 * (p + 2)) ∂μ) :=
          integral_add (hi1.add hi2) hi3
      _ = (∫ ε, rcLambda α p * ε ^ (2 * p) ∂μ) +
            (∫ ε, 8 * α ^ 2 * rcLambda α p * ε ^ (2 * (p + 1)) ∂μ) +
            (∫ ε, 16 * α ^ 4 * rcLambda α p * ε ^ (2 * (p + 2)) ∂μ) := by
          rw [integral_add hi1 hi2]
      _ = rcLambda α p * σEps ^ (2 * p) * ((2 * p - 1 : ℕ)‼ : ℝ) +
            8 * α ^ 2 * (rcLambda α p * σEps ^ (2 * p + 2) * ((2 * p + 1 : ℕ)‼ : ℝ)) +
            16 * α ^ 4 * (rcLambda α p * σEps ^ (2 * p + 4) * ((2 * p + 3 : ℕ)‼ : ℝ)) := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul,
            integral_pow_two_mul_gaussianReal σEps p,
            integral_pow_two_mul_gaussianReal σEps (p + 1),
            integral_pow_two_mul_gaussianReal σEps (p + 2)]
          have h21 : 2 * (p + 1) = 2 * p + 2 := by omega
          have h21' : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
          have h22 : 2 * (p + 2) = 2 * p + 4 := by omega
          have h22' : 2 * (p + 2) - 1 = 2 * p + 3 := by omega
          rw [h21', h22', h21, h22]
          ring
  have hsum0_norm := summable_norm_rcLambda_moment α σEps
  have hsum1_norm := summable_norm_rcLambda_moment_add_one α σEps
  have hsum2_norm := summable_norm_rcLambda_moment_add_two α σEps
  have hG_sum : Summable (fun p : ℕ ↦ ∫ ε, ‖G p ε‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun p ↦ ?_)
      ((hsum0_norm.add (hsum1_norm.const_smul (8 * α ^ 2))).add
        (hsum2_norm.const_smul (16 * α ^ 4)))
    have hnorm_eq : ∀ ε, ‖G p ε‖ =
        |rcLambda α p| * ε ^ (2 * p) +
          8 * α ^ 2 * |rcLambda α p| * ε ^ (2 * (p + 1)) +
          16 * α ^ 4 * |rcLambda α p| * ε ^ (2 * (p + 2)) := by
      intro ε
      dsimp only [G]
      have hpos : 0 ≤ (1 + 4 * α ^ 2 * ε ^ 2) ^ 2 := sq_nonneg _
      have hev : 0 ≤ ε ^ (2 * p) := Even.pow_nonneg (even_two_mul p) ε
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hev, abs_of_nonneg hpos,
        show 2 * (p + 1) = 2 * p + 2 by omega, show 2 * (p + 2) = 2 * p + 4 by omega,
        pow_add, pow_add]
      ring
    have hi1 : Integrable (fun ε : ℝ ↦ |rcLambda α p| * ε ^ (2 * p)) μ :=
      (integrable_pow_gaussianReal _ (2 * p)).const_mul _
    have hi2 : Integrable (fun ε : ℝ ↦ 8 * α ^ 2 * |rcLambda α p| * ε ^ (2 * (p + 1))) μ :=
      (integrable_pow_gaussianReal _ (2 * (p + 1))).const_mul _
    have hi3 : Integrable (fun ε : ℝ ↦ 16 * α ^ 4 * |rcLambda α p| * ε ^ (2 * (p + 2))) μ :=
      (integrable_pow_gaussianReal _ (2 * (p + 2))).const_mul _
    calc
      ∫ ε, ‖G p ε‖ ∂μ
          = ∫ ε, (|rcLambda α p| * ε ^ (2 * p) +
              8 * α ^ 2 * |rcLambda α p| * ε ^ (2 * (p + 1)) +
              16 * α ^ 4 * |rcLambda α p| * ε ^ (2 * (p + 2))) ∂μ := by
            simp_rw [hnorm_eq]
      _ = (∫ ε, (|rcLambda α p| * ε ^ (2 * p) +
              8 * α ^ 2 * |rcLambda α p| * ε ^ (2 * (p + 1))) ∂μ) +
            (∫ ε, 16 * α ^ 4 * |rcLambda α p| * ε ^ (2 * (p + 2)) ∂μ) :=
          integral_add (hi1.add hi2) hi3
      _ = (∫ ε, |rcLambda α p| * ε ^ (2 * p) ∂μ) +
            (∫ ε, 8 * α ^ 2 * |rcLambda α p| * ε ^ (2 * (p + 1)) ∂μ) +
            (∫ ε, 16 * α ^ 4 * |rcLambda α p| * ε ^ (2 * (p + 2)) ∂μ) := by
          rw [integral_add hi1 hi2]
      _ = ‖rcLambda α p * σEps ^ (2 * p) * ((2 * p - 1 : ℕ)‼ : ℝ)‖ +
            (8 * α ^ 2) • ‖rcLambda α p * σEps ^ (2 * (p + 1)) * ((2 * (p + 1) - 1 : ℕ)‼ : ℝ)‖ +
            (16 * α ^ 4) •
              ‖rcLambda α p * σEps ^ (2 * (p + 2)) * ((2 * (p + 2) - 1 : ℕ)‼ : ℝ)‖ := by
          have habs : ∀ k : ℕ, |σEps| ^ (2 * k) = σEps ^ (2 * k) :=
            fun k ↦ by rw [pow_mul, sq_abs, ← pow_mul]
          rw [integral_const_mul, integral_const_mul, integral_const_mul,
            integral_pow_two_mul_gaussianReal σEps p,
            integral_pow_two_mul_gaussianReal σEps (p + 1),
            integral_pow_two_mul_gaussianReal σEps (p + 2)]
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast, smul_eq_mul,
            habs p, habs (p + 1), habs (p + 2)]
          ring
      _ ≤ ‖rcLambda α p * σEps ^ (2 * p) * ((2 * p - 1 : ℕ)‼ : ℝ)‖ +
            (8 * α ^ 2) • ‖rcLambda α p * σEps ^ (2 * (p + 1)) * ((2 * (p + 1) - 1 : ℕ)‼ : ℝ)‖ +
            (16 * α ^ 4) •
              ‖rcLambda α p * σEps ^ (2 * (p + 2)) * ((2 * (p + 2) - 1 : ℕ)‼ : ℝ)‖ :=
          le_rfl
  have htsum_int :
      (∑' p : ℕ, ∫ ε, G p ε ∂μ) = ∫ ε, ∑' p : ℕ, G p ε ∂μ :=
    integral_tsum_of_summable_integral_norm hG_int hG_sum
  have hpt : (fun ε ↦ ∑' p : ℕ, G p ε) =
      fun ε ↦ rcNumer α ε ^ 2 * (1 + 4 * α ^ 2 * ε ^ 2) ^ 2 := by
    ext ε
    exact HasSum.tsum_eq (HasSum.mul_right ((1 + 4 * α ^ 2 * ε ^ 2) ^ 2) (hasSum_rcNumer_sq α ε))
  rw [hpt] at htsum_int
  rw [← htsum_int]
  simp_rw [hG_mom]
  have hsum0 : Summable (fun p : ℕ ↦ rcLambda α p * σEps ^ (2 * p) * ((2 * p - 1 : ℕ)‼ : ℝ)) :=
    hsum0_norm.of_norm
  have hsum1 : Summable (fun p : ℕ ↦
      8 * α ^ 2 * (rcLambda α p * σEps ^ (2 * p + 2) * ((2 * p + 1 : ℕ)‼ : ℝ))) := by
    have hraw : Summable (fun p : ℕ ↦
        rcLambda α p * σEps ^ (2 * p + 2) * ((2 * p + 1 : ℕ)‼ : ℝ)) := by
      refine hsum1_norm.of_norm.congr fun p ↦ ?_
      have h21 : 2 * (p + 1) = 2 * p + 2 := by omega
      have h21' : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
      rw [h21', h21]
    exact hraw.const_smul (8 * α ^ 2)
  have hsum2 : Summable (fun p : ℕ ↦
      16 * α ^ 4 * (rcLambda α p * σEps ^ (2 * p + 4) * ((2 * p + 3 : ℕ)‼ : ℝ))) := by
    have hraw : Summable (fun p : ℕ ↦
        rcLambda α p * σEps ^ (2 * p + 4) * ((2 * p + 3 : ℕ)‼ : ℝ)) := by
      refine hsum2_norm.of_norm.congr fun p ↦ ?_
      have h22 : 2 * (p + 2) = 2 * p + 4 := by omega
      have h22' : 2 * (p + 2) - 1 = 2 * p + 3 := by omega
      rw [h22', h22]
    exact hraw.const_smul (16 * α ^ 4)
  rw [Summable.tsum_add (hsum0.add hsum1) hsum2, Summable.tsum_add hsum0 hsum1,
    tsum_mul_left, tsum_mul_left, hsum0.tsum_eq_zero_add]
  have h0 : rcLambda α 0 * σEps ^ (2 * 0) * ((2 * 0 - 1 : ℕ)‼ : ℝ) = 1 := by simp
  rw [h0, rcMeanSqApprox_def]

/-- Unit-period second-moment Gaussian expectation formula for the geometric-series RC
approximation: `∫ ε, rcApproxSecond 1 α ε dN(0, σEps^2) = rcMeanSqApprox α σEps`. -/
theorem integral_rcApproxSecond_gaussianReal_unit (α σEps : ℝ) :
    ∫ ε, rcApproxSecond 1 α ε ∂(ProbabilityTheory.gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) =
      rcMeanSqApprox α σEps := by
  rw [integral_rcApproxSecond_gaussianReal, one_pow, div_one, one_mul]

/-- First-moment expectation formula for `rcApproxFirst T α (ε ω)` under any random variable
`ε` distributed as `N(0, σEps^2)`. -/
theorem hasLaw_integral_rcApproxFirst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} {T α σEps : ℝ}
    (hLaw : ProbabilityTheory.HasLaw ε
      (ProbabilityTheory.gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) P) :
    ∫ ω, rcApproxFirst T α (ε ω) ∂P = (1 / T) * rcMeanApprox α σEps := by
  rw [← integral_map hLaw.aemeasurable (continuous_rcApproxFirst T α).aestronglyMeasurable,
    hLaw.map_eq, integral_rcApproxFirst_gaussianReal]

/-- Second-moment expectation formula for `rcApproxSecond T α (ε ω)` under any random variable
`ε` distributed as `N(0, σEps^2)`. -/
theorem hasLaw_integral_rcApproxSecond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} {T α σEps : ℝ}
    (hLaw : ProbabilityTheory.HasLaw ε
      (ProbabilityTheory.gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) P) :
    ∫ ω, rcApproxSecond T α (ε ω) ∂P = (1 / T ^ 2) * rcMeanSqApprox α σEps := by
  rw [← integral_map hLaw.aemeasurable (continuous_rcApproxSecond T α).aestronglyMeasurable,
    hLaw.map_eq, integral_rcApproxSecond_gaussianReal]

/-- Truncated-Gaussian approximation error bound between the exact raised cosine waveform
`rcWaveform T α (ε * T)` and its first-order geometric-series approximation
`rcApproxFirst T α ε` on the region `|2 * α * ε| ≤ r < 1`. -/
theorem abs_setIntegral_rcWaveform_sub_rcApproxFirst_le {T α σEps r : ℝ}
    (hT : T ≠ 0) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    |∫ ε in {ε : ℝ | |2 * α * ε| ≤ r},
        (rcWaveform T α (ε * T) - rcApproxFirst T α ε)
        ∂(ProbabilityTheory.gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩)| ≤
      (16 * α ^ 4 / (|T| * (1 - r ^ 2))) * (3 * σEps ^ 4) := by
  set μ := ProbabilityTheory.gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩
  set S : Set ℝ := {ε : ℝ | |2 * α * ε| ≤ r}
  set C : ℝ := 16 * α ^ 4 / (|T| * (1 - r ^ 2))
  have hr2_pos : 0 < 1 - r ^ 2 := by
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    linarith
  have hC_nonneg : 0 ≤ C := by positivity
  have hpt : ∀ ε ∈ S,
      ‖rcWaveform T α (ε * T) - rcApproxFirst T α ε‖ ≤ C * ε ^ 4 := by
    intro ε hε
    have hε_le : |2 * α * ε| ≤ r := hε
    have hε_lt : |2 * α * ε| < 1 := lt_of_le_of_lt hε_le hr1
    have hdiff_eq : rcWaveform T α (ε * T) - rcApproxFirst T α ε =
        (1 / T) * rcNumer α ε * ((1 - (2 * α * ε) ^ 2)⁻¹ - (1 + 4 * α ^ 2 * ε ^ 2)) := by
      rw [rcWaveform_def, rcApproxFirst_def, rcNumer_def, mul_div_cancel_right₀ ε hT,
        div_eq_mul_inv]
      ring
    have hrem := abs_rcDenominator_sub_geomApprox_le hε_lt
    have h4_le : 4 * α ^ 2 * ε ^ 2 ≤ r ^ 2 := by
      have hsq : |2 * α * ε| ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hε_le 2
      rw [sq_abs] at hsq
      linarith
    have hden_le : 1 - r ^ 2 ≤ 1 - 4 * α ^ 2 * ε ^ 2 := sub_le_sub_left h4_le 1
    have hrem2 : |(1 - (2 * α * ε) ^ 2)⁻¹ - (1 + 4 * α ^ 2 * ε ^ 2)| ≤
        16 * α ^ 4 * ε ^ 4 / (1 - r ^ 2) :=
      hrem.trans (div_le_div_of_nonneg_left (by positivity) hr2_pos hden_le)
    rw [Real.norm_eq_abs, hdiff_eq, abs_mul, abs_mul, one_div, abs_inv]
    calc
      |T|⁻¹ * |rcNumer α ε| * |(1 - (2 * α * ε) ^ 2)⁻¹ - (1 + 4 * α ^ 2 * ε ^ 2)|
          ≤ |T|⁻¹ * 1 * (16 * α ^ 4 * ε ^ 4 / (1 - r ^ 2)) := by
            gcongr
            exact abs_rcNumer_le_one α ε
      _ = C * ε ^ 4 := by
            dsimp only [C]
            simp only [div_eq_mul_inv, mul_inv_rev]
            ring
  have hS_meas : MeasurableSet S :=
    measurableSet_le (continuous_abs.comp (continuous_const.mul continuous_id)).measurable
      measurable_const
  have hMaj_int : Integrable (fun ε : ℝ ↦ C * ε ^ 4) μ :=
    (integrable_pow_gaussianReal _ 4).const_mul C
  have hDiff_meas : Measurable (fun ε : ℝ ↦ rcWaveform T α (ε * T) - rcApproxFirst T α ε) := by
    have hrc : Measurable (fun ε : ℝ ↦ rcWaveform T α (ε * T)) := by
      have heq : (fun ε : ℝ ↦ rcWaveform T α (ε * T)) = fun ε ↦
          (1 / T) * normSinc (ε * T / T) *
            (Real.cos (Real.pi * α * (ε * T / T)) / (1 - (2 * α * (ε * T / T)) ^ 2)) := rfl
      rw [heq]
      refine (continuous_const.mul (continuous_normSinc.comp
        (continuous_id.mul_const T |>.div_const T))).measurable.mul ?_
      exact (Real.continuous_cos.comp
        (continuous_const.mul (continuous_id.mul_const T |>.div_const T))).measurable.div
        ((continuous_const.sub ((continuous_const.mul
          (continuous_id.mul_const T |>.div_const T)).pow 2)).measurable)
    exact hrc.sub (continuous_rcApproxFirst T α).measurable
  have hIntOn : IntegrableOn (fun ε : ℝ ↦ rcWaveform T α (ε * T) - rcApproxFirst T α ε) S μ := by
    refine hMaj_int.integrableOn.mono' hDiff_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS_meas] with ε hε
    exact hpt ε hε
  calc
    |∫ ε in S, (rcWaveform T α (ε * T) - rcApproxFirst T α ε) ∂μ|
        = ‖∫ ε in S, (rcWaveform T α (ε * T) - rcApproxFirst T α ε) ∂μ‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ ε in S, ‖rcWaveform T α (ε * T) - rcApproxFirst T α ε‖ ∂μ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ ε in S, C * ε ^ 4 ∂μ := by
          refine setIntegral_mono_on hIntOn.norm hMaj_int.integrableOn hS_meas fun ε hε ↦ ?_
          exact hpt ε hε
    _ ≤ ∫ ε, C * ε ^ 4 ∂μ :=
          setIntegral_le_integral hMaj_int
            (ae_of_all _ fun ε ↦ mul_nonneg hC_nonneg (by positivity))
    _ = C * (3 * σEps ^ 4) := by
          let v : ℝ≥0 := ⟨σEps ^ 2, sq_nonneg σEps⟩
          have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
          have hv : (v : ℝ) = σEps ^ 2 := rfl
          simp only [sub_zero] at h4
          change ∫ ε : ℝ, C * ε ^ 4 ∂(ProbabilityTheory.gaussianReal 0 v) = C * (3 * σEps ^ 4)
          rw [integral_const_mul, h4, hv]
          ring

end Papers.arxiv_2405_20877

