module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Rzadkowski, "Approximation of the
   Gompertz function with a multilogistic function", arXiv:2405.12984,
   https://arxiv.org/abs/2405.12984. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic
public import PaperLib.Statistics.LinearModel.SimpleOLS
public import Papers.arxiv_2405_12984.NumericalBounds

import PaperLib.Analysis.SpecialFunctions.ExpPolyBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multilogistic Approximation of the Gompertz Function

Formalization of Sections 3 and 4 of Grzegorz Rządkowski, "Approximation of the Gompertz function
with a multilogistic function" (`arXiv:2405.12984`) in Lean under standard Lean axioms, covering
central first and second differences, general $k$-wave multilogistic functions, asymptotic
saturation mismatch, finite-sample error metrics on `Fin 202` ($n = 0, \dots, 201$), global
uniform error bounds on $\mathbb{R}$ via quadratic linear interpolation and tail monotonicity, and
the affine-rescaling theorem for arbitrary Gompertz curves.

## Main declarations

* `Papers.arxiv_2405_12984.centralFirstDiff`,
  `Papers.arxiv_2405_12984.centralSecondDiff`,
  `Papers.arxiv_2405_12984.centralFirstDiffSeq`,
  `Papers.arxiv_2405_12984.centralSecondDiffSeq`: continuous and sequence central first and
  second differences, linearity lemmas, and agreement for `1 ≤ n`.
* `Papers.arxiv_2405_12984.multilogisticFun`,
  `Papers.arxiv_2405_12984.tendsto_multilogisticFun_atTop`,
  `Papers.arxiv_2405_12984.tendsto_multilogisticFun_atBot`,
  `Papers.arxiv_2405_12984.initialMultilogistic_eq_multilogisticFun`,
  `Papers.arxiv_2405_12984.optimizedMultilogistic_eq_multilogisticFun`,
  `Papers.arxiv_2405_12984.tendsto_initialMultilogistic_atTop`,
  `Papers.arxiv_2405_12984.tendsto_optimizedMultilogistic_atTop`: general multilogistic sums and
  asymptotic saturation limits.
* `Papers.arxiv_2405_12984.initialMultilogistic_sampleMAXE_bounds`,
  `Papers.arxiv_2405_12984.initialMultilogistic_sampleRMSE_bounds`,
  `Papers.arxiv_2405_12984.initialMultilogistic_varianceAccountedFor_bounds`,
  `Papers.arxiv_2405_12984.initialMultilogistic_rSquaredPearson_bounds`,
  `Papers.arxiv_2405_12984.optimizedMultilogistic_sampleMAXE_bounds`,
  `Papers.arxiv_2405_12984.optimizedMultilogistic_sampleRMSE_bounds`,
  `Papers.arxiv_2405_12984.optimizedMultilogistic_varianceAccountedFor_bounds`,
  `Papers.arxiv_2405_12984.optimizedMultilogistic_rSquaredPearson_bounds`: finite-sample error
  bounds on `Fin 202` for both the initial and optimized three-wave fits.
* `Papers.arxiv_2405_12984.abs_secondDeriv_exampleGompertz_sub_optimizedMultilogistic_le`,
  `Papers.arxiv_2405_12984.abs_sub_linearInterp_le`,
  `Papers.arxiv_2405_12984.abs_le_of_quad_interp`,
  `Papers.arxiv_2405_12984.abs_exampleGompertz_sub_optimizedMultilogistic_le_on_Icc`,
  `Papers.arxiv_2405_12984.abs_exampleGompertz_sub_optimizedMultilogistic_le`: global uniform
  error bound `|exampleGompertz t - optimizedMultilogistic t| ≤ 526` for all `t : ℝ`.
* `Papers.arxiv_2405_12984.rescaledMultilogistic`,
  `Papers.arxiv_2405_12984.rescaledMultilogistic_eq_sum_logisticFun`,
  `Papers.arxiv_2405_12984.abs_gompertzFun_sub_rescaledMultilogistic_le`: affine-rescaling
  theorem extending the global relative uniform bound `|xSat| * (526 / 100000)` to arbitrary
  Gompertz parameters.

## Source correspondence

From `gomp_logist_arx.tex`:
* Section 3, Eqs. (4a)–(4b) and central differences: `centralFirstDiff`, `centralSecondDiff`,
  `centralFirstDiffSeq`, `centralSecondDiffSeq`, `waveOne_ySat_estimate_bounds`,
  `waveTwo_ySat_estimate_bounds`, `waveThree_ySat_estimate_bounds`, `multilogisticFun`,
  `tendsto_initialMultilogistic_atTop`, `tendsto_optimizedMultilogistic_atTop`, and the eight
  finite-sample error metric bounds on `Fin 202`.
* Section 4, affine-rescaling conclusion:
  `abs_exampleGompertz_sub_optimizedMultilogistic_le`, `rescaledMultilogistic`,
  `rescaledMultilogistic_eq_sum_logisticFun`, `abs_gompertzFun_sub_rescaledMultilogistic_le`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2405_12984

/-! ### Central First and Second Differences -/

/-- Central first difference `(y (t + 1) - y (t - 1)) / 2` of a real-valued function. -/
@[expose] noncomputable def centralFirstDiff (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (y (t + 1) - y (t - 1)) / 2

/-- Function-level unfolding identity for `centralFirstDiff`. -/
theorem centralFirstDiff_def (y : ℝ → ℝ) :
    centralFirstDiff y = fun t ↦ (y (t + 1) - y (t - 1)) / 2 := rfl

/-- Pointwise evaluation identity for `centralFirstDiff`. -/
@[simp, grind =]
theorem centralFirstDiff_apply (y : ℝ → ℝ) (t : ℝ) :
    centralFirstDiff y t = (y (t + 1) - y (t - 1)) / 2 := rfl

/-- Additivity of `centralFirstDiff`. -/
theorem centralFirstDiff_add (y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    centralFirstDiff (y₁ + y₂) t = centralFirstDiff y₁ t + centralFirstDiff y₂ t := by
  simp only [centralFirstDiff_apply, Pi.add_apply]
  ring

/-- Scalar homogeneity of `centralFirstDiff`. -/
theorem centralFirstDiff_smul (c : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    centralFirstDiff (c • y) t = c * centralFirstDiff y t := by
  simp only [centralFirstDiff_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Subtraction compatibility for `centralFirstDiff`. -/
theorem centralFirstDiff_sub (y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    centralFirstDiff (y₁ - y₂) t = centralFirstDiff y₁ t - centralFirstDiff y₂ t := by
  simp only [centralFirstDiff_apply, Pi.sub_apply]
  ring

/-- Vanishing of `centralFirstDiff` on constant functions. -/
theorem centralFirstDiff_const (c t : ℝ) :
    centralFirstDiff (fun _ ↦ c) t = 0 := by
  simp

/-- Central second difference `y (t + 1) - 2 * y t + y (t - 1)` of a real-valued function. -/
@[expose] def centralSecondDiff (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  y (t + 1) - 2 * y t + y (t - 1)

/-- Function-level unfolding identity for `centralSecondDiff`. -/
theorem centralSecondDiff_def (y : ℝ → ℝ) :
    centralSecondDiff y = fun t ↦ y (t + 1) - 2 * y t + y (t - 1) := rfl

/-- Pointwise evaluation identity for `centralSecondDiff`. -/
@[simp, grind =]
theorem centralSecondDiff_apply (y : ℝ → ℝ) (t : ℝ) :
    centralSecondDiff y t = y (t + 1) - 2 * y t + y (t - 1) := rfl

/-- Additivity of `centralSecondDiff`. -/
theorem centralSecondDiff_add (y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    centralSecondDiff (y₁ + y₂) t = centralSecondDiff y₁ t + centralSecondDiff y₂ t := by
  simp only [centralSecondDiff_apply, Pi.add_apply]
  ring

/-- Scalar homogeneity of `centralSecondDiff`. -/
theorem centralSecondDiff_smul (c : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    centralSecondDiff (c • y) t = c * centralSecondDiff y t := by
  simp only [centralSecondDiff_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Subtraction compatibility for `centralSecondDiff`. -/
theorem centralSecondDiff_sub (y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    centralSecondDiff (y₁ - y₂) t = centralSecondDiff y₁ t - centralSecondDiff y₂ t := by
  simp only [centralSecondDiff_apply, Pi.sub_apply]
  ring

/-- Vanishing of `centralSecondDiff` on constant functions. -/
theorem centralSecondDiff_const (c t : ℝ) :
    centralSecondDiff (fun _ ↦ c) t = 0 := by
  simp only [centralSecondDiff_apply]
  ring

/-- Central first difference `(y (n + 1) - y (n - 1)) / 2` of a sequence indexed by `ℕ`. -/
@[expose] noncomputable def centralFirstDiffSeq (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  (y (n + 1) - y (n - 1)) / 2

/-- Function-level unfolding identity for `centralFirstDiffSeq`. -/
theorem centralFirstDiffSeq_def (y : ℕ → ℝ) :
    centralFirstDiffSeq y = fun n ↦ (y (n + 1) - y (n - 1)) / 2 := rfl

/-- Pointwise evaluation identity for `centralFirstDiffSeq`. -/
@[simp, grind =]
theorem centralFirstDiffSeq_apply (y : ℕ → ℝ) (n : ℕ) :
    centralFirstDiffSeq y n = (y (n + 1) - y (n - 1)) / 2 := rfl

/-- Additivity of `centralFirstDiffSeq`. -/
theorem centralFirstDiffSeq_add (y₁ y₂ : ℕ → ℝ) (n : ℕ) :
    centralFirstDiffSeq (y₁ + y₂) n = centralFirstDiffSeq y₁ n + centralFirstDiffSeq y₂ n := by
  simp only [centralFirstDiffSeq_apply, Pi.add_apply]
  ring

/-- Scalar homogeneity of `centralFirstDiffSeq`. -/
theorem centralFirstDiffSeq_smul (c : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    centralFirstDiffSeq (c • y) n = c * centralFirstDiffSeq y n := by
  simp only [centralFirstDiffSeq_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Agreement between `centralFirstDiffSeq` and `centralFirstDiff` for every index `1 ≤ n`. -/
theorem centralFirstDiffSeq_eq_centralFirstDiff (y : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    centralFirstDiffSeq (fun k : ℕ ↦ y k) n = centralFirstDiff y n := by
  simp only [centralFirstDiffSeq_apply, centralFirstDiff_apply, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hn]

/-- Central second difference `y (n + 1) - 2 * y n + y (n - 1)` of a sequence indexed by `ℕ`. -/
@[expose] def centralSecondDiffSeq (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  y (n + 1) - 2 * y n + y (n - 1)

/-- Function-level unfolding identity for `centralSecondDiffSeq`. -/
theorem centralSecondDiffSeq_def (y : ℕ → ℝ) :
    centralSecondDiffSeq y = fun n ↦ y (n + 1) - 2 * y n + y (n - 1) := rfl

/-- Pointwise evaluation identity for `centralSecondDiffSeq`. -/
@[simp, grind =]
theorem centralSecondDiffSeq_apply (y : ℕ → ℝ) (n : ℕ) :
    centralSecondDiffSeq y n = y (n + 1) - 2 * y n + y (n - 1) := rfl

/-- Additivity of `centralSecondDiffSeq`. -/
theorem centralSecondDiffSeq_add (y₁ y₂ : ℕ → ℝ) (n : ℕ) :
    centralSecondDiffSeq (y₁ + y₂) n = centralSecondDiffSeq y₁ n + centralSecondDiffSeq y₂ n := by
  simp only [centralSecondDiffSeq_apply, Pi.add_apply]
  ring

/-- Scalar homogeneity of `centralSecondDiffSeq`. -/
theorem centralSecondDiffSeq_smul (c : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    centralSecondDiffSeq (c • y) n = c * centralSecondDiffSeq y n := by
  simp only [centralSecondDiffSeq_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Agreement between `centralSecondDiffSeq` and `centralSecondDiff` for every index `1 ≤ n`. -/
theorem centralSecondDiffSeq_eq_centralSecondDiff (y : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    centralSecondDiffSeq (fun k : ℕ ↦ y k) n = centralSecondDiff y n := by
  simp only [centralSecondDiffSeq_apply, centralSecondDiff_apply, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hn]

private lemma rpow_three_halves_sq {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (3 / 2 : ℝ)) ^ 2 = a ^ 3 := by
  rw [← Real.rpow_natCast (a ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul ha]
  norm_num

/-- Wavelet saturation-level estimate for the first logistic wave:
`87958 < √30 * 6.115 ^ (3 / 2) * 1062 < 87960`. -/
theorem waveOne_ySat_estimate_bounds :
    87958 < Real.sqrt 30 * (6115 / 1000 : ℝ) ^ (3 / 2 : ℝ) * 1062 ∧
      Real.sqrt 30 * (6115 / 1000 : ℝ) ^ (3 / 2 : ℝ) * 1062 < 87960 := by
  have hpos : 0 ≤ Real.sqrt 30 * (6115 / 1000 : ℝ) ^ (3 / 2 : ℝ) * 1062 := by positivity
  have hsq : (Real.sqrt 30 * (6115 / 1000 : ℝ) ^ (3 / 2 : ℝ) * 1062) ^ 2 =
      30 * (6115 / 1000 : ℝ) ^ 3 * 1062 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), rpow_three_halves_sq (by norm_num)]
  constructor
  · exact lt_of_pow_lt_pow_left₀ 2 hpos (by rw [hsq]; norm_num)
  · exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hsq]; norm_num)

/-- Wavelet saturation-level estimate for the inhibitory second logistic wave:
`-10911 < √30 * 4.028 ^ (3 / 2) * (-246.4) < -10910`. -/
theorem waveTwo_ySat_estimate_bounds :
    -10911 < Real.sqrt 30 * (4028 / 1000 : ℝ) ^ (3 / 2 : ℝ) * (-2464 / 10) ∧
      Real.sqrt 30 * (4028 / 1000 : ℝ) ^ (3 / 2 : ℝ) * (-2464 / 10) < -10910 := by
  have hpos : 0 ≤ Real.sqrt 30 * (4028 / 1000 : ℝ) ^ (3 / 2 : ℝ) * (2464 / 10) := by positivity
  have hsq : (Real.sqrt 30 * (4028 / 1000 : ℝ) ^ (3 / 2 : ℝ) * (2464 / 10)) ^ 2 =
      30 * (4028 / 1000 : ℝ) ^ 3 * (2464 / 10) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), rpow_three_halves_sq (by norm_num)]
  have h1 : 10910 < Real.sqrt 30 * (4028 / 1000 : ℝ) ^ (3 / 2 : ℝ) * (2464 / 10) :=
    lt_of_pow_lt_pow_left₀ 2 hpos (by rw [hsq]; norm_num)
  have h2 : Real.sqrt 30 * (4028 / 1000 : ℝ) ^ (3 / 2 : ℝ) * (2464 / 10) < 10911 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hsq]; norm_num)
  constructor <;> linarith

/-- Wavelet saturation-level estimate for the third logistic wave:
`21698 < √30 * 6.74 ^ (3 / 2) * 226.4 < 21699`. -/
theorem waveThree_ySat_estimate_bounds :
    21698 < Real.sqrt 30 * (674 / 100 : ℝ) ^ (3 / 2 : ℝ) * (2264 / 10) ∧
      Real.sqrt 30 * (674 / 100 : ℝ) ^ (3 / 2 : ℝ) * (2264 / 10) < 21699 := by
  have hpos : 0 ≤ Real.sqrt 30 * (674 / 100 : ℝ) ^ (3 / 2 : ℝ) * (2264 / 10) := by positivity
  have hsq : (Real.sqrt 30 * (674 / 100 : ℝ) ^ (3 / 2 : ℝ) * (2264 / 10)) ^ 2 =
      30 * (674 / 100 : ℝ) ^ 3 * (2264 / 10) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), rpow_three_halves_sq (by norm_num)]
  constructor
  · exact lt_of_pow_lt_pow_left₀ 2 hpos (by rw [hsq]; norm_num)
  · exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hsq]; norm_num)

/-! ### General Multilogistic Function and Asymptotic Saturation Limits -/

/-- General $k$-wave multilogistic function
$t \mapsto \sum_{i = 0}^{k - 1} x_{\mathrm{sat}, i} \, \sigma((t - b_i) / a_i)$. -/
@[expose] noncomputable def multilogisticFun {k : ℕ} (xSat scale shift : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ i, logisticFun (xSat i) (scale i)⁻¹ (shift i) t

/-- Function-level unfolding identity for `multilogisticFun`. -/
theorem multilogisticFun_def {k : ℕ} (xSat scale shift : Fin k → ℝ) :
    multilogisticFun xSat scale shift =
      fun t ↦ ∑ i, logisticFun (xSat i) (scale i)⁻¹ (shift i) t := rfl

/-- Pointwise evaluation identity for `multilogisticFun`. -/
@[simp, grind =]
theorem multilogisticFun_apply {k : ℕ} (xSat scale shift : Fin k → ℝ) (t : ℝ) :
    multilogisticFun xSat scale shift t =
      ∑ i, logisticFun (xSat i) (scale i)⁻¹ (shift i) t := rfl

/-- When all scale parameters are positive, `multilogisticFun` converges to `∑ i, xSat i` as
`t → +∞`. -/
theorem tendsto_multilogisticFun_atTop {k : ℕ} (xSat scale shift : Fin k → ℝ)
    (hscale : ∀ i, 0 < scale i) :
    Tendsto (multilogisticFun xSat scale shift) atTop (𝓝 (∑ i, xSat i)) := by
  rw [multilogisticFun_def]
  exact tendsto_finsetSum Finset.univ fun i _ ↦
    tendsto_logisticFun_atTop (xSat i) (inv_pos.mpr (hscale i)) (shift i)

/-- When all scale parameters are positive, `multilogisticFun` converges to `0` as `t → -∞`. -/
theorem tendsto_multilogisticFun_atBot {k : ℕ} (xSat scale shift : Fin k → ℝ)
    (hscale : ∀ i, 0 < scale i) :
    Tendsto (multilogisticFun xSat scale shift) atBot (𝓝 0) := by
  rw [multilogisticFun_def]
  simpa using tendsto_finsetSum Finset.univ fun i _ ↦
    tendsto_logisticFun_atBot (xSat i) (inv_pos.mpr (hscale i)) (shift i)

/-- Representation of `initialMultilogistic` as a three-wave `multilogisticFun`. -/
theorem initialMultilogistic_eq_multilogisticFun (t : ℝ) :
    initialMultilogistic t =
      multilogisticFun ![87959, -10910, 21698] ![6115 / 1000, 4028 / 1000, 674 / 100]
        ![50, 34, 66] t := by
  rw [initialMultilogistic_eq_add_neg, multilogisticFun_apply, Fin.sum_univ_three]
  norm_num [add_assoc]

/-- Representation of `optimizedMultilogistic` as a three-wave `multilogisticFun`. -/
theorem optimizedMultilogistic_eq_multilogisticFun (t : ℝ) :
    optimizedMultilogistic t =
      multilogisticFun ![88057, -10919, 22846] ![617 / 100, 512 / 100, 877 / 100]
        ![50, 3355 / 100, 6717 / 100] t := by
  rw [optimizedMultilogistic_eq_add_neg, multilogisticFun_apply, Fin.sum_univ_three]
  norm_num [add_assoc]

/-- Asymptotic limit of `exampleGompertz` as `t → +∞`. -/
theorem tendsto_exampleGompertz_atTop :
    Tendsto exampleGompertz atTop (𝓝 100000) := by
  rw [exampleGompertz_def]
  exact tendsto_gompertzFun_atTop 100000 (by norm_num : (0 : ℝ) < 1 / 10) 50

/-- Asymptotic limit `98747` of `initialMultilogistic` as `t → +∞`. -/
theorem tendsto_initialMultilogistic_atTop :
    Tendsto initialMultilogistic atTop (𝓝 98747) := by
  have heq : initialMultilogistic =
      multilogisticFun ![87959, -10910, 21698] ![6115 / 1000, 4028 / 1000, 674 / 100]
        ![50, 34, 66] := funext initialMultilogistic_eq_multilogisticFun
  rw [heq]
  have hsum : (∑ i : Fin 3, (![87959, -10910, 21698] : Fin 3 → ℝ) i) = 98747 := by
    rw [Fin.sum_univ_three]
    norm_num
  rw [← hsum]
  refine tendsto_multilogisticFun_atTop _ _ _ fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Asymptotic saturation mismatch of `initialMultilogistic` relative to `100000`. -/
theorem initialMultilogistic_saturation_mismatch :
    |(100000 : ℝ) - 98747| = 1253 := by
  norm_num

/-- Convergence of `exampleGompertz t - initialMultilogistic t` to the asymptotic saturation
mismatch `1253` as `t → +∞`. -/
theorem tendsto_exampleGompertz_sub_initialMultilogistic_atTop :
    Tendsto (fun t ↦ exampleGompertz t - initialMultilogistic t) atTop (𝓝 1253) := by
  convert tendsto_exampleGompertz_atTop.sub tendsto_initialMultilogistic_atTop using 2
  norm_num

/-- Asymptotic limit `99984` of `optimizedMultilogistic` as `t → +∞`. -/
theorem tendsto_optimizedMultilogistic_atTop :
    Tendsto optimizedMultilogistic atTop (𝓝 99984) := by
  have heq : optimizedMultilogistic =
      multilogisticFun ![88057, -10919, 22846] ![617 / 100, 512 / 100, 877 / 100]
        ![50, 3355 / 100, 6717 / 100] := funext optimizedMultilogistic_eq_multilogisticFun
  rw [heq]
  have hsum : (∑ i : Fin 3, (![88057, -10919, 22846] : Fin 3 → ℝ) i) = 99984 := by
    rw [Fin.sum_univ_three]
    norm_num
  rw [← hsum]
  refine tendsto_multilogisticFun_atTop _ _ _ fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Asymptotic saturation mismatch of `optimizedMultilogistic` relative to `100000`. -/
theorem optimizedMultilogistic_saturation_mismatch :
    |(100000 : ℝ) - 99984| = 16 := by
  norm_num

/-- Convergence of `exampleGompertz t - optimizedMultilogistic t` to the asymptotic saturation
mismatch `16` as `t → +∞`. -/
theorem tendsto_exampleGompertz_sub_optimizedMultilogistic_atTop :
    Tendsto (fun t ↦ exampleGompertz t - optimizedMultilogistic t) atTop (𝓝 16) := by
  convert tendsto_exampleGompertz_atTop.sub tendsto_optimizedMultilogistic_atTop using 2
  norm_num

/-! ### Finite-Sample Error Metrics on `Fin 202` -/

private lemma sum_centerVec_mul_eq {ι : Type*} [Fintype ι] [Nonempty ι] (x y : ι → ℝ) :
    ∑ i : ι, ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i =
      (∑ i : ι, x i * y i) - (∑ i : ι, x i) * (∑ i : ι, y i) / (Fintype.card ι : ℝ) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : ∀ i : ι, ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i =
      x i * y i - ProbabilityTheory.sampleMean x * y i - ProbabilityTheory.sampleMean y * x i +
        ProbabilityTheory.sampleMean x * ProbabilityTheory.sampleMean y := fun i ↦ by
    rw [ProbabilityTheory.centerVec_apply, ProbabilityTheory.centerVec_apply]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ProbabilityTheory.sampleMean_apply]
  field_simp
  ring

private lemma totalSumSquares_eq_sum_centerVec_sq {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    Statistics.totalSumSquares y = ∑ i : ι, ProbabilityTheory.centerVec y i ^ 2 := by
  simp only [Statistics.totalSumSquares_def, ProbabilityTheory.centerVec_apply,
    Statistics.sampleMean_def, ProbabilityTheory.sampleMean_apply]

private lemma centered_dot_bounds {x y : Fin 202 → ℝ}
    {Sxy_lo Sxy_hi Sx_lo Sx_hi Sy_lo Sy_hi : ℝ}
    (hx_nn : 0 ≤ Sx_lo) (hy_nn : 0 ≤ Sy_lo)
    (hxy : Sxy_lo ≤ ∑ i : Fin 202, x i * y i ∧ ∑ i : Fin 202, x i * y i ≤ Sxy_hi)
    (hx : Sx_lo ≤ ∑ i : Fin 202, x i ∧ ∑ i : Fin 202, x i ≤ Sx_hi)
    (hy : Sy_lo ≤ ∑ i : Fin 202, y i ∧ ∑ i : Fin 202, y i ≤ Sy_hi) :
    Sxy_lo - Sx_hi * Sy_hi / 202 ≤
        ∑ i : Fin 202, ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i ∧
      ∑ i : Fin 202, ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i ≤
        Sxy_hi - Sx_lo * Sy_lo / 202 := by
  have heq : ∑ i : Fin 202, ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i =
      (∑ i : Fin 202, x i * y i) - (∑ i : Fin 202, x i) * (∑ i : Fin 202, y i) / 202 := by
    rw [sum_centerVec_mul_eq, Fintype.card_fin]
    norm_num
  rw [heq]
  have hmul1 : Sx_lo * Sy_lo ≤ (∑ i : Fin 202, x i) * (∑ i : Fin 202, y i) :=
    mul_le_mul hx.1 hy.1 hy_nn (le_trans hx_nn hx.1)
  have hmul2 : (∑ i : Fin 202, x i) * (∑ i : Fin 202, y i) ≤ Sx_hi * Sy_hi :=
    mul_le_mul hx.2 hy.2 (le_trans hy_nn hy.1) (le_trans hx_nn (le_trans hx.1 hx.2))
  constructor <;> linarith

private lemma exampleGompertz_tss_bounds :
    (336646671289 : ℝ) ≤ Statistics.totalSumSquares (fun n : Fin 202 ↦ exampleGompertz n) ∧
      Statistics.totalSumSquares (fun n : Fin 202 ↦ exampleGompertz n) ≤ 336646689439 := by
  have hsum2 : (1387963765538 : ℝ) ≤
        ∑ n : Fin 202, exampleGompertz n * exampleGompertz n ∧
      ∑ n : Fin 202, exampleGompertz n * exampleGompertz n ≤ 1387963770701 := by
    simpa only [← sq] using exampleGompertz_sumSq_bounds
  have hcen := centered_dot_bounds (by norm_num) (by norm_num) hsum2
    exampleGompertz_sum_bounds exampleGompertz_sum_bounds
  rw [totalSumSquares_eq_sum_centerVec_sq]
  simp_rw [sq]
  exact ⟨by linarith [hcen.1], by linarith [hcen.2]⟩

private lemma empiricalCorrelation_sq_eq_div {ι : Type*} [Fintype ι] [Nonempty ι] {x y : ι → ℝ}
    (hxx : 0 < ∑ i : ι, ProbabilityTheory.centerVec x i ^ 2)
    (hyy : 0 < ∑ i : ι, ProbabilityTheory.centerVec y i ^ 2) :
    ProbabilityTheory.empiricalCorrelation x y ^ 2 =
      (∑ i : ι, ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i) ^ 2 /
        ((∑ i : ι, ProbabilityTheory.centerVec x i ^ 2) *
          (∑ i : ι, ProbabilityTheory.centerVec y i ^ 2)) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hvx : 0 < ProbabilityTheory.sampleVariance x := by
    rw [ProbabilityTheory.sampleVariance_def,
      ProbabilityTheory.sampleCentralMoment_eq_sum_centerVec]
    exact div_pos hxx hcard_pos
  have hvy : 0 < ProbabilityTheory.sampleVariance y := by
    rw [ProbabilityTheory.sampleVariance_def,
      ProbabilityTheory.sampleCentralMoment_eq_sum_centerVec]
    exact div_pos hyy hcard_pos
  rw [ProbabilityTheory.empiricalCorrelation_def, div_pow, mul_pow,
    ProbabilityTheory.sampleStdDev_sq, ProbabilityTheory.sampleStdDev_sq,
    ProbabilityTheory.sampleCovariance_eq_sum_centerVec,
    ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_eq_sum_centerVec,
    ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_eq_sum_centerVec]
  have hxx_ne : ∑ i : ι, ProbabilityTheory.centerVec x i ^ 2 ≠ 0 := hxx.ne'
  have hyy_ne : ∑ i : ι, ProbabilityTheory.centerVec y i ^ 2 ≠ 0 := hyy.ne'
  field_simp

private lemma vaf_bounds_of_rss_tss {yPred yRef : Fin 202 → ℝ}
    {rss_lo rss_hi tss_lo tss_hi lo hi : ℝ}
    (hrss_nn : 0 ≤ rss_lo) (htss_pos : 0 < tss_lo)
    (hrss : rss_lo ≤ Statistics.residualSumSquares yPred yRef ∧
      Statistics.residualSumSquares yPred yRef ≤ rss_hi)
    (htss : tss_lo ≤ Statistics.totalSumSquares yRef ∧
      Statistics.totalSumSquares yRef ≤ tss_hi)
    (hlo : lo < 1 - rss_hi / tss_lo) (hhi : 1 - rss_lo / tss_hi < hi) :
    lo < Statistics.varianceAccountedFor yPred yRef ∧
      Statistics.varianceAccountedFor yPred yRef < hi := by
  have htss_le : tss_lo ≤ tss_hi := le_trans htss.1 htss.2
  have htss_ref_pos : 0 < Statistics.totalSumSquares yRef := lt_of_lt_of_le htss_pos htss.1
  have hrss_nn' : 0 ≤ Statistics.residualSumSquares yPred yRef := le_trans hrss_nn hrss.1
  have hupper_div : Statistics.residualSumSquares yPred yRef / Statistics.totalSumSquares yRef ≤
      rss_hi / tss_lo :=
    div_le_div₀ (le_trans hrss_nn' hrss.2) hrss.2 htss_pos htss.1
  have hlower_div : rss_lo / tss_hi ≤
      Statistics.residualSumSquares yPred yRef / Statistics.totalSumSquares yRef :=
    div_le_div₀ hrss_nn' hrss.1 htss_ref_pos htss.2
  rw [Statistics.varianceAccountedFor_def]
  exact ⟨by linarith, by linarith⟩

private lemma r2_bounds_of_dot_tss {x y : Fin 202 → ℝ}
    {sxx_lo sxx_hi syy_lo syy_hi sxy_lo sxy_hi lo hi : ℝ}
    (hsxx_pos : 0 < sxx_lo) (hsyy_pos : 0 < syy_lo) (hsxy_nn : 0 ≤ sxy_lo)
    (hsxx : sxx_lo ≤ ∑ i : Fin 202, ProbabilityTheory.centerVec x i ^ 2 ∧
      ∑ i : Fin 202, ProbabilityTheory.centerVec x i ^ 2 ≤ sxx_hi)
    (hsyy : syy_lo ≤ ∑ i : Fin 202, ProbabilityTheory.centerVec y i ^ 2 ∧
      ∑ i : Fin 202, ProbabilityTheory.centerVec y i ^ 2 ≤ syy_hi)
    (hsxy : sxy_lo ≤ ∑ i : Fin 202,
        ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i ∧
      ∑ i : Fin 202, ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i ≤ sxy_hi)
    (hlo : lo < sxy_lo ^ 2 / (sxx_hi * syy_hi))
    (hhi : sxy_hi ^ 2 / (sxx_lo * syy_lo) < hi) :
    lo < ProbabilityTheory.empiricalCorrelation x y ^ 2 ∧
      ProbabilityTheory.empiricalCorrelation x y ^ 2 < hi := by
  have hxx_pos : 0 < ∑ i : Fin 202, ProbabilityTheory.centerVec x i ^ 2 :=
    lt_of_lt_of_le hsxx_pos hsxx.1
  have hyy_pos : 0 < ∑ i : Fin 202, ProbabilityTheory.centerVec y i ^ 2 :=
    lt_of_lt_of_le hsyy_pos hsyy.1
  rw [empiricalCorrelation_sq_eq_div hxx_pos hyy_pos]
  have hden_pos : 0 < (∑ i : Fin 202, ProbabilityTheory.centerVec x i ^ 2) *
      (∑ i : Fin 202, ProbabilityTheory.centerVec y i ^ 2) := mul_pos hxx_pos hyy_pos
  have hden_lo_pos : 0 < sxx_lo * syy_lo := mul_pos hsxx_pos hsyy_pos
  have hden_ge : sxx_lo * syy_lo ≤
      (∑ i : Fin 202, ProbabilityTheory.centerVec x i ^ 2) *
        (∑ i : Fin 202, ProbabilityTheory.centerVec y i ^ 2) :=
    mul_le_mul hsxx.1 hsyy.1 hsyy_pos.le hxx_pos.le
  have hden_le : (∑ i : Fin 202, ProbabilityTheory.centerVec x i ^ 2) *
      (∑ i : Fin 202, ProbabilityTheory.centerVec y i ^ 2) ≤ sxx_hi * syy_hi :=
    mul_le_mul hsxx.2 hsyy.2 hyy_pos.le (lt_of_lt_of_le hsxx_pos (le_trans hsxx.1 hsxx.2)).le
  have hnum_ge : sxy_lo ^ 2 ≤
      (∑ i : Fin 202, ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i) ^ 2 :=
    pow_le_pow_left₀ hsxy_nn hsxy.1 2
  have hnum_le : (∑ i : Fin 202,
      ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i) ^ 2 ≤ sxy_hi ^ 2 :=
    pow_le_pow_left₀ (le_trans hsxy_nn hsxy.1) hsxy.2 2
  have h1 : sxy_lo ^ 2 / (sxx_hi * syy_hi) ≤
      (∑ i : Fin 202, ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i) ^ 2 /
        ((∑ i : Fin 202, ProbabilityTheory.centerVec x i ^ 2) *
          (∑ i : Fin 202, ProbabilityTheory.centerVec y i ^ 2)) :=
    div_le_div₀ (sq_nonneg _) hnum_ge hden_pos hden_le
  have h2 : (∑ i : Fin 202,
        ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i) ^ 2 /
      ((∑ i : Fin 202, ProbabilityTheory.centerVec x i ^ 2) *
        (∑ i : Fin 202, ProbabilityTheory.centerVec y i ^ 2)) ≤ sxy_hi ^ 2 / (sxx_lo * syy_lo) :=
    div_le_div₀ (sq_nonneg _) hnum_le hden_lo_pos hden_ge
  exact ⟨lt_of_lt_of_le hlo h1, lt_of_le_of_lt h2 hhi⟩

/-- Maximum absolute error bounds on `Fin 202` for `initialMultilogistic`:
`1808 < sampleMAXE < 1809`. -/
theorem initialMultilogistic_sampleMAXE_bounds :
    1808 < PaperLib.Statistics.sampleMAXE Finset.univ (fun n : Fin 202 ↦ initialMultilogistic n)
        (fun n : Fin 202 ↦ exampleGompertz n) ∧
      PaperLib.Statistics.sampleMAXE Finset.univ (fun n : Fin 202 ↦ initialMultilogistic n)
        (fun n : Fin 202 ↦ exampleGompertz n) < 1809 := by
  rw [PaperLib.Statistics.sampleMAXE_symm,
    PaperLib.Statistics.sampleMAXE_apply_nonempty Finset.univ_nonempty]
  exact exampleGompertz_initialMultilogistic_maxAbsError_bounds

/-- Root mean squared error bounds on `Fin 202` for `initialMultilogistic`:
`968 < sampleRMSE < 969`. -/
theorem initialMultilogistic_sampleRMSE_bounds :
    968 < PaperLib.Statistics.sampleRMSE Finset.univ
        (fun n : Fin 202 ↦ initialMultilogistic n - exampleGompertz n) ∧
      PaperLib.Statistics.sampleRMSE Finset.univ
        (fun n : Fin 202 ↦ initialMultilogistic n - exampleGompertz n) < 969 := by
  have hsum :
      (189531606 : ℝ) ≤
          ∑ n : Fin 202, (initialMultilogistic n - exampleGompertz n) ^ 2 ∧
        ∑ n : Fin 202, (initialMultilogistic n - exampleGompertz n) ^ 2 ≤ 189531730 := by
    simpa only [sub_sq_comm] using exampleGompertz_initialMultilogistic_sumSq_bounds
  have hsq :
      PaperLib.Statistics.sampleRMSE Finset.univ
          (fun n : Fin 202 ↦ initialMultilogistic n - exampleGompertz n) ^ 2 =
        (∑ n : Fin 202, (initialMultilogistic n - exampleGompertz n) ^ 2) / 202 := by
    rw [PaperLib.Statistics.sampleRMSE_sq, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hlt1 : (968 : ℝ) ^ 2 < PaperLib.Statistics.sampleRMSE Finset.univ
      (fun n : Fin 202 ↦ initialMultilogistic n - exampleGompertz n) ^ 2 := by
    rw [hsq]
    linarith [hsum.1]
  have hlt2 : PaperLib.Statistics.sampleRMSE Finset.univ
      (fun n : Fin 202 ↦ initialMultilogistic n - exampleGompertz n) ^ 2 < (969 : ℝ) ^ 2 := by
    rw [hsq]
    linarith [hsum.2]
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (PaperLib.Statistics.sampleRMSE_nonneg _ _) hlt1,
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt2⟩

/-- Variance accounted for (`VAF` / $R^2$) bounds on `Fin 202` for `initialMultilogistic`:
`0.9994 < varianceAccountedFor < 0.9995`. -/
theorem initialMultilogistic_varianceAccountedFor_bounds :
    0.9994 < Statistics.varianceAccountedFor (fun n : Fin 202 ↦ initialMultilogistic n)
        (fun n : Fin 202 ↦ exampleGompertz n) ∧
      Statistics.varianceAccountedFor (fun n : Fin 202 ↦ initialMultilogistic n)
        (fun n : Fin 202 ↦ exampleGompertz n) < 0.9995 := by
  have hrss :
      (189531606 : ℝ) ≤
          Statistics.residualSumSquares (fun n : Fin 202 ↦ initialMultilogistic n)
            (fun n : Fin 202 ↦ exampleGompertz n) ∧
        Statistics.residualSumSquares (fun n : Fin 202 ↦ initialMultilogistic n)
          (fun n : Fin 202 ↦ exampleGompertz n) ≤ 189531730 := by
    rw [Statistics.residualSumSquares_symm, Statistics.residualSumSquares_def]
    exact exampleGompertz_initialMultilogistic_sumSq_bounds
  exact vaf_bounds_of_rss_tss (by norm_num) (by norm_num) hrss exampleGompertz_tss_bounds
    (by norm_num) (by norm_num)

/-- Squared Pearson correlation bounds on `Fin 202` for `initialMultilogistic`:
`0.99975 < empiricalCorrelation ^ 2 < 0.99985`. -/
theorem initialMultilogistic_rSquaredPearson_bounds :
    0.99975 < (ProbabilityTheory.empiricalCorrelation (fun n : Fin 202 ↦ exampleGompertz n)
        (fun n : Fin 202 ↦ initialMultilogistic n)) ^ 2 ∧
      (ProbabilityTheory.empiricalCorrelation (fun n : Fin 202 ↦ exampleGompertz n)
        (fun n : Fin 202 ↦ initialMultilogistic n)) ^ 2 < 0.99985 := by
  have hsxx :
      (336646671289 : ℝ) ≤
          ∑ n : Fin 202, ProbabilityTheory.centerVec (fun n : Fin 202 ↦ exampleGompertz n) n ^ 2 ∧
        ∑ n : Fin 202, ProbabilityTheory.centerVec (fun n : Fin 202 ↦ exampleGompertz n) n ^ 2 ≤
          336646689439 := by
    simpa only [← totalSumSquares_eq_sum_centerVec_sq] using exampleGompertz_tss_bounds
  have hsum_i2 :
      (1363158124410 : ℝ) ≤
          ∑ n : Fin 202, initialMultilogistic n * initialMultilogistic n ∧
        ∑ n : Fin 202, initialMultilogistic n * initialMultilogistic n ≤ 1363158128834 := by
    simpa only [← sq] using initialMultilogistic_sumSq_bounds
  have hsyy_raw := centered_dot_bounds (by norm_num) (by norm_num) hsum_i2
    initialMultilogistic_sum_bounds initialMultilogistic_sum_bounds
  have hsyy :
      (331155024655 : ℝ) ≤
          ∑ n : Fin 202,
            ProbabilityTheory.centerVec (fun n : Fin 202 ↦ initialMultilogistic n) n ^ 2 ∧
        ∑ n : Fin 202,
            ProbabilityTheory.centerVec (fun n : Fin 202 ↦ initialMultilogistic n) n ^ 2 ≤
          331155034798 := by
    simp_rw [sq]
    exact ⟨by linarith [hsyy_raw.1], by linarith [hsyy_raw.2]⟩
  have hsxy_raw := centered_dot_bounds (by norm_num) (by norm_num)
    exampleGompertz_initialMultilogistic_dot_bounds
    exampleGompertz_sum_bounds initialMultilogistic_sum_bounds
  have hsxy :
      (333850847023 : ℝ) ≤
          ∑ n : Fin 202,
            ProbabilityTheory.centerVec (fun n : Fin 202 ↦ exampleGompertz n) n *
              ProbabilityTheory.centerVec (fun n : Fin 202 ↦ initialMultilogistic n) n ∧
        ∑ n : Fin 202,
            ProbabilityTheory.centerVec (fun n : Fin 202 ↦ exampleGompertz n) n *
              ProbabilityTheory.centerVec (fun n : Fin 202 ↦ initialMultilogistic n) n ≤
          333850861147 :=
    ⟨by linarith [hsxy_raw.1], by linarith [hsxy_raw.2]⟩
  exact r2_bounds_of_dot_tss (by norm_num) (by norm_num) (by norm_num) hsxx hsyy hsxy
    (by norm_num) (by norm_num)

/-- Maximum absolute error bounds on `Fin 202` for `optimizedMultilogistic`:
`525 < sampleMAXE < 526`. -/
theorem optimizedMultilogistic_sampleMAXE_bounds :
    525 < PaperLib.Statistics.sampleMAXE Finset.univ (fun n : Fin 202 ↦ optimizedMultilogistic n)
        (fun n : Fin 202 ↦ exampleGompertz n) ∧
      PaperLib.Statistics.sampleMAXE Finset.univ (fun n : Fin 202 ↦ optimizedMultilogistic n)
        (fun n : Fin 202 ↦ exampleGompertz n) < 526 := by
  rw [PaperLib.Statistics.sampleMAXE_symm,
    PaperLib.Statistics.sampleMAXE_apply_nonempty Finset.univ_nonempty]
  exact exampleGompertz_optimizedMultilogistic_maxAbsError_bounds

/-- Root mean squared error bounds on `Fin 202` for `optimizedMultilogistic`:
`160 < sampleRMSE < 161`. -/
theorem optimizedMultilogistic_sampleRMSE_bounds :
    160 < PaperLib.Statistics.sampleRMSE Finset.univ
        (fun n : Fin 202 ↦ optimizedMultilogistic n - exampleGompertz n) ∧
      PaperLib.Statistics.sampleRMSE Finset.univ
        (fun n : Fin 202 ↦ optimizedMultilogistic n - exampleGompertz n) < 161 := by
  have hsum :
      (5173821 : ℝ) ≤
          ∑ n : Fin 202, (optimizedMultilogistic n - exampleGompertz n) ^ 2 ∧
        ∑ n : Fin 202, (optimizedMultilogistic n - exampleGompertz n) ^ 2 ≤ 5173833 := by
    simpa only [sub_sq_comm] using exampleGompertz_optimizedMultilogistic_sumSq_bounds
  have hsq :
      PaperLib.Statistics.sampleRMSE Finset.univ
          (fun n : Fin 202 ↦ optimizedMultilogistic n - exampleGompertz n) ^ 2 =
        (∑ n : Fin 202, (optimizedMultilogistic n - exampleGompertz n) ^ 2) / 202 := by
    rw [PaperLib.Statistics.sampleRMSE_sq, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hlt1 : (160 : ℝ) ^ 2 < PaperLib.Statistics.sampleRMSE Finset.univ
      (fun n : Fin 202 ↦ optimizedMultilogistic n - exampleGompertz n) ^ 2 := by
    rw [hsq]
    linarith [hsum.1]
  have hlt2 : PaperLib.Statistics.sampleRMSE Finset.univ
      (fun n : Fin 202 ↦ optimizedMultilogistic n - exampleGompertz n) ^ 2 < (161 : ℝ) ^ 2 := by
    rw [hsq]
    linarith [hsum.2]
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (PaperLib.Statistics.sampleRMSE_nonneg _ _) hlt1,
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt2⟩

/-- Variance accounted for (`VAF` / $R^2$) bounds on `Fin 202` for `optimizedMultilogistic`:
`0.9999845 < varianceAccountedFor < 0.9999855`. -/
theorem optimizedMultilogistic_varianceAccountedFor_bounds :
    0.9999845 < Statistics.varianceAccountedFor (fun n : Fin 202 ↦ optimizedMultilogistic n)
        (fun n : Fin 202 ↦ exampleGompertz n) ∧
      Statistics.varianceAccountedFor (fun n : Fin 202 ↦ optimizedMultilogistic n)
        (fun n : Fin 202 ↦ exampleGompertz n) < 0.9999855 := by
  have hrss :
      (5173821 : ℝ) ≤
          Statistics.residualSumSquares (fun n : Fin 202 ↦ optimizedMultilogistic n)
            (fun n : Fin 202 ↦ exampleGompertz n) ∧
        Statistics.residualSumSquares (fun n : Fin 202 ↦ optimizedMultilogistic n)
          (fun n : Fin 202 ↦ exampleGompertz n) ≤ 5173833 := by
    rw [Statistics.residualSumSquares_symm, Statistics.residualSumSquares_def]
    exact exampleGompertz_optimizedMultilogistic_sumSq_bounds
  exact vaf_bounds_of_rss_tss (by norm_num) (by norm_num) hrss exampleGompertz_tss_bounds
    (by norm_num) (by norm_num)

/-- Squared Pearson correlation bounds on `Fin 202` for `optimizedMultilogistic`:
`0.9999845 < empiricalCorrelation ^ 2 < 0.9999855`. -/
theorem optimizedMultilogistic_rSquaredPearson_bounds :
    0.9999845 < (ProbabilityTheory.empiricalCorrelation (fun n : Fin 202 ↦ exampleGompertz n)
        (fun n : Fin 202 ↦ optimizedMultilogistic n)) ^ 2 ∧
      (ProbabilityTheory.empiricalCorrelation (fun n : Fin 202 ↦ exampleGompertz n)
        (fun n : Fin 202 ↦ optimizedMultilogistic n)) ^ 2 < 0.9999855 := by
  have hsxx :
      (336646671289 : ℝ) ≤
          ∑ n : Fin 202, ProbabilityTheory.centerVec (fun n : Fin 202 ↦ exampleGompertz n) n ^ 2 ∧
        ∑ n : Fin 202, ProbabilityTheory.centerVec (fun n : Fin 202 ↦ exampleGompertz n) n ^ 2 ≤
          336646689439 := by
    simpa only [← totalSumSquares_eq_sum_centerVec_sq] using exampleGompertz_tss_bounds
  have hsum_o2 :
      (1387973091921 : ℝ) ≤
          ∑ n : Fin 202, optimizedMultilogistic n * optimizedMultilogistic n ∧
        ∑ n : Fin 202, optimizedMultilogistic n * optimizedMultilogistic n ≤ 1387973094663 := by
    simpa only [← sq] using optimizedMultilogistic_sumSq_bounds
  have hsyy_raw := centered_dot_bounds (by norm_num) (by norm_num) hsum_o2
    optimizedMultilogistic_sum_bounds optimizedMultilogistic_sum_bounds
  have hsyy :
      (336260671567 : ℝ) ≤
          ∑ n : Fin 202,
            ProbabilityTheory.centerVec (fun n : Fin 202 ↦ optimizedMultilogistic n) n ^ 2 ∧
        ∑ n : Fin 202,
            ProbabilityTheory.centerVec (fun n : Fin 202 ↦ optimizedMultilogistic n) n ^ 2 ≤
          336260678639 := by
    simp_rw [sq]
    exact ⟨by linarith [hsyy_raw.1], by linarith [hsyy_raw.2]⟩
  have hsxy_raw := centered_dot_bounds (by norm_num) (by norm_num)
    exampleGompertz_optimizedMultilogistic_dot_bounds
    exampleGompertz_sum_bounds optimizedMultilogistic_sum_bounds
  have hsxy :
      (336451103091 : ℝ) ≤
          ∑ n : Fin 202,
            ProbabilityTheory.centerVec (fun n : Fin 202 ↦ exampleGompertz n) n *
              ProbabilityTheory.centerVec (fun n : Fin 202 ↦ optimizedMultilogistic n) n ∧
        ∑ n : Fin 202,
            ProbabilityTheory.centerVec (fun n : Fin 202 ↦ exampleGompertz n) n *
              ProbabilityTheory.centerVec (fun n : Fin 202 ↦ optimizedMultilogistic n) n ≤
          336451115706 :=
    ⟨by linarith [hsxy_raw.1], by linarith [hsxy_raw.2]⟩
  exact r2_bounds_of_dot_tss (by norm_num) (by norm_num) (by norm_num) hsxx hsyy hsxy
    (by norm_num) (by norm_num)

/-! ### Global Uniform Error Bound on `ℝ` -/

private lemma abs_gompertz_weight_le {w : ℝ} (hw : 0 < w) :
    |Real.exp (-w) * w * (w - 1)| ≤ 55 / 100 := by
  rcases le_or_gt w 1 with hw1 | hw1
  · have hexp : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
    have hquad : w * (1 - w) ≤ 1 / 4 := by nlinarith [sq_nonneg (w - 1 / 2)]
    have habs : |Real.exp (-w) * w * (w - 1)| = Real.exp (-w) * (w * (1 - w)) := by
      rw [show Real.exp (-w) * w * (w - 1) = -(Real.exp (-w) * (w * (1 - w))) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg hw.le (sub_nonneg.mpr hw1)))]
    rw [habs]
    have hmul : Real.exp (-w) * (w * (1 - w)) ≤ 1 * (1 / 4) :=
      mul_le_mul hexp hquad (mul_nonneg hw.le (sub_nonneg.mpr hw1)) zero_le_one
    linarith
  · have hw0 : 0 ≤ w := hw.le
    have hpoly := Real.rpow_mul_exp_neg_mul_rpow_le (a := 1) (α := 1) (β := 2)
      zero_lt_one zero_lt_one (by norm_num) hw0
    have hpow2 : w ^ (2 : ℝ) = w ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrhs : (2 / (1 * 1 * Real.exp 1)) ^ (2 / 1 : ℝ) = (2 / Real.exp 1) ^ 2 := by
      rw [show (2 / 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hpow2, Real.rpow_one, neg_one_mul, hrhs] at hpoly
    have he : 2.7 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hdiv : 2 / Real.exp 1 ≤ 2 / 2.7 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) he.le
    have hsq : (2 / Real.exp 1) ^ 2 ≤ (2 / 2.7 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (by norm_num) (Real.exp_pos 1).le) hdiv 2
    have h55 : (2 / 2.7 : ℝ) ^ 2 ≤ 55 / 100 := by norm_num
    have hprod : Real.exp (-w) * w * (w - 1) ≤ w ^ 2 * Real.exp (-w) := by
      have hsub : w - 1 ≤ w := by linarith
      have h1 : Real.exp (-w) * w * (w - 1) ≤ Real.exp (-w) * w * w :=
        mul_le_mul_of_nonneg_left hsub (mul_nonneg (Real.exp_pos _).le hw0)
      linarith [show Real.exp (-w) * w * w = w ^ 2 * Real.exp (-w) by ring]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hw0) (sub_nonneg.mpr hw1.le))]
    exact hprod.trans (hpoly.trans (hsq.trans h55))

private lemma abs_sigmoid_deriv2_le (t : ℝ) :
    |Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t)| ≤ 1 / 10 := by
  set p := Real.sigmoid t
  have hp0 : 0 < p := Real.sigmoid_pos t
  have hp1 : p < 1 := Real.sigmoid_lt_one t
  set u := (1 - 2 * p) ^ 2
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu1 : u ≤ 1 := by
    have h1 : -1 ≤ 1 - 2 * p := by linarith
    have h2 : 1 - 2 * p ≤ 1 := by linarith
    dsimp [u]
    nlinarith
  have hid : (p * (1 - p) * (1 - 2 * p)) ^ 2 = u * (1 - u) ^ 2 / 16 := by
    dsimp [u]
    ring
  have h27 : 27 * (u * (1 - u) ^ 2) ≤ 4 := by
    have hpos : 0 ≤ (4 - 3 * u) * (3 * u - 1) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hsq : |p * (1 - p) * (1 - 2 * p)| ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
    rw [sq_abs, hid]
    linarith
  exact le_of_sq_le_sq hsq (by norm_num)

private lemma differentiable_exampleGompertz :
    Differentiable ℝ exampleGompertz := fun t ↦ by
  rw [exampleGompertz_def]
  exact (hasDerivAt_gompertzFun_exp 100000 (1 / 10) 50 t).differentiableAt

private lemma differentiable_deriv_exampleGompertz :
    Differentiable ℝ (deriv exampleGompertz) := fun t ↦ by
  rw [exampleGompertz_def]
  exact (hasDerivAt_gompertzFun_deriv 100000 (1 / 10) 50 t).differentiableAt

private lemma differentiable_logisticFun (xSat s t₀ : ℝ) :
    Differentiable ℝ (logisticFun xSat s t₀) := fun t ↦
  (hasDerivAt_logisticFun_sigmoid xSat s t₀ t).differentiableAt

private lemma differentiable_deriv_logisticFun (xSat s t₀ : ℝ) :
    Differentiable ℝ (deriv (logisticFun xSat s t₀)) := fun t ↦
  (hasDerivAt_logisticFun_deriv xSat s t₀ t).differentiableAt

private lemma differentiable_optimizedMultilogistic :
    Differentiable ℝ optimizedMultilogistic := by
  rw [optimizedMultilogistic_def]
  exact ((differentiable_logisticFun 88057 (100 / 617) 50).sub
    (differentiable_logisticFun 10919 (100 / 512) (3355 / 100))).add
    (differentiable_logisticFun 22846 (100 / 877) (6717 / 100))

private lemma deriv_optimizedMultilogistic_eq :
    deriv optimizedMultilogistic = fun t ↦
      deriv (logisticFun 88057 (100 / 617) 50) t -
        deriv (logisticFun 10919 (100 / 512) (3355 / 100)) t +
        deriv (logisticFun 22846 (100 / 877) (6717 / 100)) t := by
  ext t
  rw [optimizedMultilogistic_def]
  have hd12 : DifferentiableAt ℝ (fun x ↦
      logisticFun 88057 (100 / 617) 50 x -
        logisticFun 10919 (100 / 512) (3355 / 100) x) t :=
    ((differentiable_logisticFun 88057 (100 / 617) 50) t).sub
      ((differentiable_logisticFun 10919 (100 / 512) (3355 / 100)) t)
  rw [deriv_fun_add hd12 ((differentiable_logisticFun 22846 (100 / 877) (6717 / 100)) t),
    deriv_fun_sub ((differentiable_logisticFun 88057 (100 / 617) 50) t)
      ((differentiable_logisticFun 10919 (100 / 512) (3355 / 100)) t)]

private lemma differentiable_deriv_optimizedMultilogistic :
    Differentiable ℝ (deriv optimizedMultilogistic) := by
  rw [deriv_optimizedMultilogistic_eq]
  exact ((differentiable_deriv_logisticFun 88057 (100 / 617) 50).sub
    (differentiable_deriv_logisticFun 10919 (100 / 512) (3355 / 100))).add
    (differentiable_deriv_logisticFun 22846 (100 / 877) (6717 / 100))

private lemma secondDeriv_optimizedMultilogistic_eq (t : ℝ) :
    deriv (deriv optimizedMultilogistic) t =
      deriv (deriv (logisticFun 88057 (100 / 617) 50)) t -
        deriv (deriv (logisticFun 10919 (100 / 512) (3355 / 100))) t +
        deriv (deriv (logisticFun 22846 (100 / 877) (6717 / 100))) t := by
  rw [deriv_optimizedMultilogistic_eq]
  have hd12 : DifferentiableAt ℝ (fun x ↦
      deriv (logisticFun 88057 (100 / 617) 50) x -
        deriv (logisticFun 10919 (100 / 512) (3355 / 100)) x) t :=
    ((differentiable_deriv_logisticFun 88057 (100 / 617) 50) t).sub
      ((differentiable_deriv_logisticFun 10919 (100 / 512) (3355 / 100)) t)
  rw [deriv_fun_add hd12 ((differentiable_deriv_logisticFun 22846 (100 / 877) (6717 / 100)) t),
    deriv_fun_sub ((differentiable_deriv_logisticFun 88057 (100 / 617) 50) t)
      ((differentiable_deriv_logisticFun 10919 (100 / 512) (3355 / 100)) t)]

private lemma abs_logisticFun_secondDeriv_le (xSat s t₀ t : ℝ) :
    |deriv (deriv (logisticFun xSat s t₀)) t| ≤ |xSat| * s ^ 2 / 10 := by
  have heq :
      xSat * s ^ 2 * Real.sigmoid (s * (t - t₀)) * (1 - Real.sigmoid (s * (t - t₀))) *
          (1 - 2 * Real.sigmoid (s * (t - t₀))) =
        (xSat * s ^ 2) * (Real.sigmoid (s * (t - t₀)) * (1 - Real.sigmoid (s * (t - t₀))) *
          (1 - 2 * Real.sigmoid (s * (t - t₀)))) := by
    ring
  rw [logisticFun_secondDeriv_eq, heq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
  have hle := abs_sigmoid_deriv2_le (s * (t - t₀))
  have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (abs_nonneg xSat) (sq_nonneg s))
  linarith

/-- Uniform second-derivative bound
`|(exampleGompertz - optimizedMultilogistic)'' t| ≤ 1260` on `ℝ`. -/
theorem abs_secondDeriv_exampleGompertz_sub_optimizedMultilogistic_le :
    ∀ t : ℝ,
      |deriv (deriv (fun x ↦ exampleGompertz x - optimizedMultilogistic x)) t| ≤ 1260 := by
  intro t
  have hdiff1 : deriv (fun x ↦ exampleGompertz x - optimizedMultilogistic x) =
      fun x ↦ deriv exampleGompertz x - deriv optimizedMultilogistic x := by
    ext x
    exact deriv_fun_sub (differentiable_exampleGompertz x)
      (differentiable_optimizedMultilogistic x)
  have hdiff2 :
      deriv (deriv (fun x ↦ exampleGompertz x - optimizedMultilogistic x)) t =
        deriv (deriv exampleGompertz) t - deriv (deriv optimizedMultilogistic) t := by
    rw [hdiff1]
    exact deriv_fun_sub (differentiable_deriv_exampleGompertz t)
      (differentiable_deriv_optimizedMultilogistic t)
  have hgomp : |deriv (deriv exampleGompertz) t| ≤ 550 := by
    rw [exampleGompertz_def, gompertzFun_secondDeriv_eq]
    have hcoeff : (1 / 10 : ℝ) ^ 2 * 100000 = 1000 := by norm_num
    have hrew :
        (1 / 10 : ℝ) ^ 2 * 100000 * Real.exp (-Real.exp (-(1 / 10 : ℝ) * (t - 50))) *
            Real.exp (-(1 / 10 : ℝ) * (t - 50)) * (Real.exp (-(1 / 10 : ℝ) * (t - 50)) - 1) =
          1000 * (Real.exp (-Real.exp (-(1 / 10 : ℝ) * (t - 50))) *
            Real.exp (-(1 / 10 : ℝ) * (t - 50)) *
            (Real.exp (-(1 / 10 : ℝ) * (t - 50)) - 1)) := by
      rw [hcoeff]
      ring
    rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000)]
    have hw := abs_gompertz_weight_le (Real.exp_pos (-(1 / 10 : ℝ) * (t - 50)))
    linarith
  have hopt : |deriv (deriv optimizedMultilogistic) t| ≤ 303 := by
    rw [secondDeriv_optimizedMultilogistic_eq]
    have h1 := abs_logisticFun_secondDeriv_le 88057 (100 / 617) 50 t
    have h2 := abs_logisticFun_secondDeriv_le 10919 (100 / 512) (3355 / 100) t
    have h3 := abs_logisticFun_secondDeriv_le 22846 (100 / 877) (6717 / 100) t
    norm_num at h1 h2 h3
    calc
      |deriv (deriv (logisticFun 88057 (100 / 617) 50)) t -
            deriv (deriv (logisticFun 10919 (100 / 512) (3355 / 100))) t +
            deriv (deriv (logisticFun 22846 (100 / 877) (6717 / 100))) t|
          ≤ |deriv (deriv (logisticFun 88057 (100 / 617) 50)) t -
                deriv (deriv (logisticFun 10919 (100 / 512) (3355 / 100))) t| +
              |deriv (deriv (logisticFun 22846 (100 / 877) (6717 / 100))) t| :=
            abs_add_le _ _
      _ ≤ (|deriv (deriv (logisticFun 88057 (100 / 617) 50)) t| +
              |deriv (deriv (logisticFun 10919 (100 / 512) (3355 / 100))) t|) +
            |deriv (deriv (logisticFun 22846 (100 / 877) (6717 / 100))) t| :=
            add_le_add (abs_sub _ _) le_rfl
      _ ≤ 303 := by linarith
  rw [hdiff2]
  exact (abs_sub _ _).trans (by linarith)

/-- Quadratic linear-interpolation remainder bound: if `h` is twice differentiable on `ℝ` with
`|h'' t| ≤ M₂` on `[a, b]`, then at any `x ∈ [a, b]` the linear interpolant through `(a, h a)` and
`(b, h b)` satisfies `|h x - ℓ x| ≤ M₂ * (b - a) ^ 2 / 8`. -/
theorem abs_sub_linearInterp_le {h : ℝ → ℝ} {a b M₂ x : ℝ}
    (hh : Differentiable ℝ h) (hh' : Differentiable ℝ (deriv h))
    (hM₂ : 0 ≤ M₂) (hbound : ∀ t ∈ Set.Icc a b, |deriv (deriv h) t| ≤ M₂)
    (hx : x ∈ Set.Icc a b) :
    |h x - (h a + ((h b - h a) / (b - a)) * (x - a))| ≤ M₂ * (b - a) ^ 2 / 8 := by
  have hab : a < b → b - a ≠ 0 := fun h ↦ sub_ne_zero.mpr h.ne'
  rcases eq_or_lt_of_le hx.1 with hxa | hax
  · rw [← hxa, sub_self, mul_zero, add_zero, sub_self, abs_zero]
    positivity
  rcases eq_or_lt_of_le hx.2 with hxb | hxb
  · have hdiff : h x - (h a + ((h b - h a) / (b - a)) * (x - a)) = 0 := by
      rw [hxb]
      have hne : b - a ≠ 0 := hab (lt_of_lt_of_le hax hx.2)
      field_simp
      ring
    rw [hdiff, abs_zero]
    positivity
  let m : ℝ := (h b - h a) / (b - a)
  let ell : ℝ → ℝ := fun t ↦ h a + m * (t - a)
  let C : ℝ := (h x - ell x) / ((x - a) * (x - b))
  let phi : ℝ → ℝ := fun t ↦ h t - ell t - C * ((t - a) * (t - b))
  let phi' : ℝ → ℝ := fun t ↦ deriv h t - m - C * (2 * t - (a + b))
  have hphi_deriv : ∀ t : ℝ, HasDerivAt phi (phi' t) t := by
    intro t
    have hell : HasDerivAt ell m t := by
      have h1 : HasDerivAt (fun u ↦ h a + m * (u - a)) (0 + m * 1) t :=
        (hasDerivAt_const t (h a)).add (((hasDerivAt_id t).sub_const a).const_mul m)
      convert h1 using 1
      ring
    have hquad : HasDerivAt (fun u ↦ C * ((u - a) * (u - b))) (C * (2 * t - (a + b))) t := by
      have h1 : HasDerivAt (fun u ↦ (u - a) * (u - b)) (1 * (t - b) + (t - a) * 1) t :=
        ((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_id t).sub_const b)
      convert h1.const_mul C using 1
      ring
    exact ((hh t).hasDerivAt.sub hell).sub hquad
  have hphi'_deriv : ∀ t : ℝ, HasDerivAt phi' (deriv (deriv h) t - 2 * C) t := by
    intro t
    have hlin : HasDerivAt (fun u ↦ C * (2 * u - (a + b))) (2 * C) t := by
      have h1 : HasDerivAt (fun u ↦ 2 * u - (a + b)) (2 * 1) t :=
        ((hasDerivAt_id t).const_mul 2).sub_const (a + b)
      convert h1.const_mul C using 1
      ring
    exact (((hh' t).hasDerivAt.sub_const m).sub hlin)
  have hphi_cont : Continuous phi :=
    continuous_iff_continuousAt.mpr fun t ↦ (hphi_deriv t).continuousAt
  have hphi'_cont : Continuous phi' :=
    continuous_iff_continuousAt.mpr fun t ↦ (hphi'_deriv t).continuousAt
  have hxa_ne : x - a ≠ 0 := sub_ne_zero.mpr hax.ne'
  have hxb_ne : x - b ≠ 0 := sub_ne_zero.mpr hxb.ne
  have hpa : phi a = 0 := by simp [phi, ell]
  have hpb : phi b = 0 := by
    dsimp [phi, ell, m]
    have hba : b - a ≠ 0 := hab (lt_trans hax hxb)
    field_simp
    ring
  have hpx : phi x = 0 := by
    dsimp [phi, C]
    field_simp
    ring
  obtain ⟨c₁, hc₁, hpc₁⟩ := exists_hasDerivAt_eq_zero hax hphi_cont.continuousOn
    (hpa.trans hpx.symm) fun t _ ↦ hphi_deriv t
  obtain ⟨c₂, hc₂, hpc₂⟩ := exists_hasDerivAt_eq_zero hxb hphi_cont.continuousOn
    (hpx.trans hpb.symm) fun t _ ↦ hphi_deriv t
  have hc12 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  obtain ⟨xi, hxi, hpxi⟩ := exists_hasDerivAt_eq_zero hc12 hphi'_cont.continuousOn
    (hpc₁.trans hpc₂.symm) fun t _ ↦ hphi'_deriv t
  have hxi_mem : xi ∈ Set.Icc a b :=
    ⟨le_of_lt (lt_trans hc₁.1 hxi.1), le_of_lt (lt_trans hxi.2 hc₂.2)⟩
  have hC_eq : C = deriv (deriv h) xi / 2 := by linarith
  have hrem : h x - ell x = (deriv (deriv h) xi / 2) * ((x - a) * (x - b)) := by
    dsimp [C] at hC_eq
    field_simp at hC_eq ⊢
    linarith
  have hquad_le : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - (a + b) / 2)]
  have hprod_abs : |(x - a) * (x - b)| = (x - a) * (b - x) := by
    rw [show (x - a) * (x - b) = -((x - a) * (b - x)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hax.le) (sub_nonneg.mpr hxb.le))]
  rw [show h x - (h a + ((h b - h a) / (b - a)) * (x - a)) = h x - ell x from rfl,
    hrem, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hprod_abs]
  have h2 : |deriv (deriv h) xi| / 2 * ((x - a) * (b - x)) ≤ M₂ / 2 * ((b - a) ^ 2 / 4) :=
    mul_le_mul (div_le_div_of_nonneg_right (hbound xi hxi_mem) (by norm_num))
      hquad_le (mul_nonneg (sub_nonneg.mpr hax.le) (sub_nonneg.mpr hxb.le))
      (div_nonneg hM₂ (by norm_num))
  linarith

/-- Pointwise interval bound via quadratic linear interpolation on `[a, b]`: if `h` is twice
differentiable with `|h''| ≤ M₂` on `[a, b]` and `|h a| + M₂ * (b - a)^2 / 8 ≤ B` and
`|h b| + M₂ * (b - a)^2 / 8 ≤ B`, then `|h x| ≤ B` for all `x ∈ [a, b]`. -/
theorem abs_le_of_quad_interp {h : ℝ → ℝ} {a b M₂ B x : ℝ}
    (hh : Differentiable ℝ h) (hh' : Differentiable ℝ (deriv h))
    (hM₂ : 0 ≤ M₂) (hbound : ∀ t ∈ Set.Icc a b, |deriv (deriv h) t| ≤ M₂)
    (ha : |h a| + M₂ * (b - a) ^ 2 / 8 ≤ B)
    (hb : |h b| + M₂ * (b - a) ^ 2 / 8 ≤ B)
    (hx : x ∈ Set.Icc a b) :
    |h x| ≤ B := by
  have hab : a ≤ b := le_trans hx.1 hx.2
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hxa : x = a := le_antisymm hx.2 hx.1
    subst hxa
    have hnn : 0 ≤ M₂ * (x - x) ^ 2 / 8 := by positivity
    linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hlt
  let α : ℝ := (b - x) / (b - a)
  let β : ℝ := (x - a) / (b - a)
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hx.2) hba_pos.le
  have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hx.1) hba_pos.le
  have hsum1 : α + β = 1 := by
    dsimp [α, β]
    field_simp
    ring
  have hell_eq : h a + ((h b - h a) / (b - a)) * (x - a) = α * h a + β * h b := by
    dsimp [α, β]
    field_simp
    ring
  have hrem := abs_sub_linearInterp_le hh hh' hM₂ hbound hx
  have htri : |h x| ≤ |h a + ((h b - h a) / (b - a)) * (x - a)| + M₂ * (b - a) ^ 2 / 8 := by
    have h := abs_add_le (h a + ((h b - h a) / (b - a)) * (x - a))
      (h x - (h a + ((h b - h a) / (b - a)) * (x - a)))
    rw [add_sub_cancel] at h
    linarith
  have hell_le : |α * h a + β * h b| ≤ α * |h a| + β * |h b| := by
    calc
      |α * h a + β * h b| ≤ |α * h a| + |β * h b| := abs_add_le _ _
      _ = α * |h a| + β * |h b| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
  rw [hell_eq] at htri
  have hcomb : α * |h a| + β * |h b| + M₂ * (b - a) ^ 2 / 8 =
      α * (|h a| + M₂ * (b - a) ^ 2 / 8) + β * (|h b| + M₂ * (b - a) ^ 2 / 8) := by
    calc
      α * |h a| + β * |h b| + M₂ * (b - a) ^ 2 / 8
          = α * |h a| + β * |h b| + (α + β) * (M₂ * (b - a) ^ 2 / 8) := by rw [hsum1, one_mul]
      _ = α * (|h a| + M₂ * (b - a) ^ 2 / 8) + β * (|h b| + M₂ * (b - a) ^ 2 / 8) := by ring
  have hbound_ab : α * (|h a| + M₂ * (b - a) ^ 2 / 8) + β * (|h b| + M₂ * (b - a) ^ 2 / 8) ≤
      α * B + β * B :=
    add_le_add (mul_le_mul_of_nonneg_left ha hα) (mul_le_mul_of_nonneg_left hb hβ)
  have hB : α * B + β * B = B := by rw [← add_mul, hsum1, one_mul]
  linarith

/-- Uniform error bound `|exampleGompertz t - optimizedMultilogistic t| ≤ 526` for
`t ∈ [0, 100]`. -/
theorem abs_exampleGompertz_sub_optimizedMultilogistic_le_on_Icc :
    ∀ t ∈ Set.Icc (0 : ℝ) 100, |exampleGompertz t - optimizedMultilogistic t| ≤ 526 := by
  intro t ht
  obtain ⟨seg, hseg, hlo, hhi⟩ :=
    Rat.mem_of_coversIcc gridSegs_coversIcc (by simpa using ht.1) (by simpa using ht.2)
  obtain ⟨_, ha, hb⟩ := gridSegs_quad_bound seg hseg
  have hdiff : Differentiable ℝ (fun x ↦ exampleGompertz x - optimizedMultilogistic x) :=
    differentiable_exampleGompertz.sub differentiable_optimizedMultilogistic
  have hdiff' : Differentiable ℝ
      (deriv (fun x ↦ exampleGompertz x - optimizedMultilogistic x)) := by
    have hderiv_eq : deriv (fun x ↦ exampleGompertz x - optimizedMultilogistic x) =
        fun x ↦ deriv exampleGompertz x - deriv optimizedMultilogistic x := by
      ext x
      exact deriv_fun_sub (differentiable_exampleGompertz x)
        (differentiable_optimizedMultilogistic x)
    rw [hderiv_eq]
    exact differentiable_deriv_exampleGompertz.sub differentiable_deriv_optimizedMultilogistic
  exact abs_le_of_quad_interp (h := fun x ↦ exampleGompertz x - optimizedMultilogistic x)
    hdiff hdiff' (by norm_num)
    (fun s _ ↦ abs_secondDeriv_exampleGompertz_sub_optimizedMultilogistic_le s) ha hb ⟨hlo, hhi⟩

private noncomputable def optPosWaves (t : ℝ) : ℝ :=
  logisticFun 88057 (100 / 617) 50 t + logisticFun 22846 (100 / 877) (6717 / 100) t

private noncomputable def optNegWave (t : ℝ) : ℝ :=
  logisticFun 10919 (100 / 512) (3355 / 100) t

private lemma optimizedMultilogistic_eq_sub (t : ℝ) :
    optimizedMultilogistic t = optPosWaves t - optNegWave t := by
  simp only [optimizedMultilogistic_apply, optPosWaves, optNegWave]
  ring

private lemma strictMono_optPosWaves : StrictMono optPosWaves :=
  (strictMono_logisticFun (by norm_num) (by norm_num) 50).add
    (strictMono_logisticFun (by norm_num) (by norm_num) (6717 / 100))

private lemma strictMono_optNegWave : StrictMono optNegWave :=
  strictMono_logisticFun (by norm_num) (by norm_num) (3355 / 100)

private lemma exp_one_bounds : (2718 / 1000 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 2719 / 1000 :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

private lemma exp_half_bounds :
    (164 / 100 : ℝ) < Real.exp (1 / 2 : ℝ) ∧ Real.exp (1 / 2 : ℝ) < 165 / 100 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h1 : (164 / 100 : ℝ) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 := by
    rw [hsq]
    linarith [exp_one_bounds.1]
  have h2 : Real.exp (1 / 2 : ℝ) ^ 2 < (165 / 100 : ℝ) ^ 2 := by
    rw [hsq]
    linarith [exp_one_bounds.2]
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le h1,
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2⟩

private lemma exp_nat_ge (n : ℕ) : (2718 / 1000 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have heq : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  rw [heq]
  exact pow_le_pow_left₀ (by norm_num) exp_one_bounds.1.le n

private lemma exp_nat_le (n : ℕ) : Real.exp (n : ℝ) ≤ (2719 / 1000 : ℝ) ^ n := by
  have heq : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  rw [heq]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_bounds.2.le n

private lemma sigmoid_le_of_le_neg_nat {x : ℝ} {n : ℕ} (hx : x ≤ -(n : ℝ)) :
    Real.sigmoid x ≤ 1 / (1 + (2718 / 1000 : ℝ) ^ n) := by
  rw [Real.sigmoid_def, one_div]
  refine inv_anti₀ (by positivity) (add_le_add_right ?_ 1)
  exact (exp_nat_ge n).trans (Real.exp_le_exp.mpr (by linarith))

private lemma sigmoid_ge_of_nat_le {x : ℝ} {n : ℕ} (hx : (n : ℝ) ≤ x) :
    1 / (1 + ((2718 / 1000 : ℝ) ^ n)⁻¹) ≤ Real.sigmoid x := by
  rw [Real.sigmoid_def, one_div]
  refine inv_anti₀ (by positivity) (add_le_add_right ?_ 1)
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) ((exp_nat_ge n).trans (Real.exp_le_exp.mpr hx))

private lemma sigmoid_le_of_le_nat {x : ℝ} {n : ℕ} (hx : x ≤ (n : ℝ)) :
    Real.sigmoid x ≤ 1 / (1 + ((2719 / 1000 : ℝ) ^ n)⁻¹) := by
  rw [Real.sigmoid_def, one_div]
  refine inv_anti₀ (by positivity) (add_le_add_right ?_ 1)
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.mpr hx).trans (exp_nat_le n))

private lemma abs_exampleGompertz_sub_optimizedMultilogistic_le_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    |exampleGompertz t - optimizedMultilogistic t| ≤ 526 := by
  have hg_pos : 0 < exampleGompertz t := gompertzFun_pos (by norm_num) (1 / 10) 50 t
  have hg_le0 : exampleGompertz t ≤ exampleGompertz 0 := by
    rw [exampleGompertz_def]
    exact (strictMono_gompertzFun (xSat := 100000) (s := 1 / 10)
      (by norm_num) (by norm_num) 50).monotone ht
  have hg0_le : exampleGompertz 0 ≤ 1 := by
    rw [exampleGompertz_apply, gompertzFun_apply]
    have harg : -(1 / 10 : ℝ) * (0 - 50) = (5 : ℕ) := by norm_num
    have hexp5 : (32 : ℝ) ≤ Real.exp 5 := by
      have h5 := exp_nat_ge 5
      norm_num at h5
      linarith
    have hexp32 : (100000 : ℝ) ≤ Real.exp 32 := by
      have h32 := exp_nat_ge 32
      norm_num at h32
      linarith
    have houter : Real.exp (-Real.exp 5) ≤ 1 / 100000 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (hexp32.trans (Real.exp_le_exp.mpr (by linarith)))
    rw [harg]
    norm_num at houter ⊢
    linarith
  have hpos_gt : 0 < optPosWaves t :=
    add_pos (logisticFun_pos_and_lt (by norm_num) _ _ _).1
      (logisticFun_pos_and_lt (by norm_num) _ _ _).1
  have hpos_le : optPosWaves t ≤ 52 := by
    have hm := strictMono_optPosWaves.monotone ht
    have h1 : logisticFun 88057 (100 / 617) 50 0 ≤ 30 := by
      rw [logisticFun_apply]
      have hs := sigmoid_le_of_le_neg_nat (n := 8) (x := 100 / 617 * (0 - 50)) (by norm_num)
      linarith [show (88057 : ℝ) / (1 + (2718 / 1000 : ℝ) ^ 8) ≤ 30 by norm_num]
    have h3 : logisticFun 22846 (100 / 877) (6717 / 100) 0 ≤ 22 := by
      rw [logisticFun_apply]
      have hs := sigmoid_le_of_le_neg_nat (n := 7) (x := 100 / 877 * (0 - 6717 / 100)) (by norm_num)
      linarith [show (22846 : ℝ) / (1 + (2718 / 1000 : ℝ) ^ 7) ≤ 22 by norm_num]
    have h0 : optPosWaves 0 ≤ 52 := by rw [optPosWaves]; linarith
    exact hm.trans h0
  have hneg_gt : 0 < optNegWave t := (logisticFun_pos_and_lt (by norm_num) _ _ _).1
  have hneg_le : optNegWave t ≤ 29 := by
    have hm := strictMono_optNegWave.monotone ht
    have h2 : optNegWave 0 ≤ 29 := by
      rw [optNegWave, logisticFun_apply]
      have hs := sigmoid_le_of_le_neg_nat (n := 6) (x := 100 / 512 * (0 - 3355 / 100)) (by norm_num)
      linarith [show (10919 : ℝ) / (1 + (2718 / 1000 : ℝ) ^ 6) ≤ 29 by norm_num]
    exact hm.trans h2
  rw [optimizedMultilogistic_eq_sub, abs_le]
  constructor <;> linarith

private lemma exampleGompertz_100_ge : 99325 ≤ exampleGompertz 100 := by
  rw [exampleGompertz_apply, gompertzFun_apply]
  have harg : -(1 / 10 : ℝ) * (100 - 50) = -5 := by norm_num
  have hexp : Real.exp (-5 : ℝ) ≤ ((2718 / 1000 : ℝ) ^ 5)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) (by simpa using exp_nat_ge 5)
  have houter : 1 - Real.exp (-5 : ℝ) ≤ Real.exp (-Real.exp (-5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-Real.exp (-5 : ℝ))]
  rw [harg]
  nlinarith [show (99325 : ℝ) ≤ 100000 * (1 - ((2718 / 1000 : ℝ) ^ 5)⁻¹) by norm_num]

private lemma exampleGompertz_105_bounds :
    99588 ≤ exampleGompertz 105 ∧ exampleGompertz 105 ≤ 99594 := by
  rw [exampleGompertz_apply, gompertzFun_apply]
  have harg : -(1 / 10 : ℝ) * (105 - 50) = -((5 : ℕ) + 1 / 2) := by norm_num
  have hsplit : Real.exp ((5 : ℕ) + 1 / 2 : ℝ) = Real.exp (5 : ℕ) * Real.exp (1 / 2 : ℝ) :=
    Real.exp_add _ _
  have hexp_lo : (2718 / 1000 : ℝ) ^ 5 * (164 / 100) ≤ Real.exp ((5 : ℕ) + 1 / 2 : ℝ) := by
    rw [hsplit]
    exact mul_le_mul (exp_nat_ge 5) exp_half_bounds.1.le (by norm_num) (by positivity)
  have hexp_hi : Real.exp ((5 : ℕ) + 1 / 2 : ℝ) ≤ (2719 / 1000 : ℝ) ^ 5 * (165 / 100) := by
    rw [hsplit]
    exact mul_le_mul (exp_nat_le 5) exp_half_bounds.2.le (Real.exp_pos _).le (by positivity)
  have hinner_hi : Real.exp (-((5 : ℕ) + 1 / 2 : ℝ)) ≤
      ((2718 / 1000 : ℝ) ^ 5 * (164 / 100))⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp_lo
  have hinner_lo : ((2719 / 1000 : ℝ) ^ 5 * (165 / 100))⁻¹ ≤
      Real.exp (-((5 : ℕ) + 1 / 2 : ℝ)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hexp_hi
  have houter_lo : 1 - Real.exp (-((5 : ℕ) + 1 / 2 : ℝ)) ≤
      Real.exp (-Real.exp (-((5 : ℕ) + 1 / 2 : ℝ))) := by
    linarith [Real.add_one_le_exp (-Real.exp (-((5 : ℕ) + 1 / 2 : ℝ)))]
  have houter_hi : Real.exp (-Real.exp (-((5 : ℕ) + 1 / 2 : ℝ))) ≤
      (1 + Real.exp (-((5 : ℕ) + 1 / 2 : ℝ)))⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity)
      (by linarith [Real.add_one_le_exp (Real.exp (-((5 : ℕ) + 1 / 2 : ℝ)))])
  have houter_hi' : (1 + Real.exp (-((5 : ℕ) + 1 / 2 : ℝ)))⁻¹ ≤
      (1 + ((2719 / 1000 : ℝ) ^ 5 * (165 / 100))⁻¹)⁻¹ :=
    inv_anti₀ (by positivity) (add_le_add_right hinner_lo 1)
  rw [harg]
  constructor
  · nlinarith [show (99588 : ℝ) ≤ 100000 * (1 - ((2718 / 1000 : ℝ) ^ 5 * (164 / 100))⁻¹) by
      norm_num]
  · have hnum : 100000 * (1 + ((2719 / 1000 : ℝ) ^ 5 * (165 / 100))⁻¹)⁻¹ ≤ 99594 := by norm_num
    nlinarith

private lemma optNegWave_100_ge : 10918 ≤ optNegWave 100 := by
  rw [optNegWave, logisticFun_apply]
  have hs := sigmoid_ge_of_nat_le (n := 12) (x := 100 / 512 * (100 - 3355 / 100)) (by norm_num)
  linarith [show (10918 : ℝ) ≤ 10919 * (1 / (1 + ((2718 / 1000 : ℝ) ^ 12)⁻¹)) by norm_num]

private lemma optPosWaves_100_ge : 110200 ≤ optPosWaves 100 := by
  rw [optPosWaves, logisticFun_apply, logisticFun_apply]
  have hs1 := sigmoid_ge_of_nat_le (n := 8) (x := 100 / 617 * (100 - 50)) (by norm_num)
  have hs3 : 1 / (1 + ((2718 / 1000 : ℝ) ^ 3 * (164 / 100))⁻¹) ≤
      Real.sigmoid (100 / 877 * (100 - 6717 / 100)) := by
    rw [Real.sigmoid_def, one_div]
    refine inv_anti₀ (by positivity) (add_le_add_right ?_ 1)
    rw [Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    have hmul : (2718 / 1000 : ℝ) ^ 3 * (164 / 100) ≤ Real.exp ((3 : ℕ) + 1 / 2 : ℝ) := by
      rw [Real.exp_add]
      exact mul_le_mul (exp_nat_ge 3) exp_half_bounds.1.le (by norm_num) (by positivity)
    exact hmul.trans (Real.exp_le_exp.mpr (by norm_num))
  linarith [show (110200 : ℝ) ≤ 88057 * (1 / (1 + ((2718 / 1000 : ℝ) ^ 8)⁻¹)) +
      22846 * (1 / (1 + ((2718 / 1000 : ℝ) ^ 3 * (164 / 100))⁻¹)) by norm_num]

private lemma optPosWaves_105_bounds :
    110462 ≤ optPosWaves 105 ∧ optPosWaves 105 ≤ 110642 := by
  rw [optPosWaves, logisticFun_apply, logisticFun_apply]
  have hs1_lo := sigmoid_ge_of_nat_le (n := 8) (x := 100 / 617 * (105 - 50)) (by norm_num)
  have hs3_lo := sigmoid_ge_of_nat_le (n := 4) (x := 100 / 877 * (105 - 6717 / 100)) (by norm_num)
  have hs1_hi := sigmoid_le_of_le_nat (n := 9) (x := 100 / 617 * (105 - 50)) (by norm_num)
  have hs3_hi : Real.sigmoid (100 / 877 * (105 - 6717 / 100)) ≤
      1 / (1 + ((2719 / 1000 : ℝ) ^ 4 * (165 / 100))⁻¹) := by
    rw [Real.sigmoid_def, one_div]
    refine inv_anti₀ (by positivity) (add_le_add_right ?_ 1)
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    have hmul : Real.exp ((4 : ℕ) + 1 / 2 : ℝ) ≤ (2719 / 1000 : ℝ) ^ 4 * (165 / 100) := by
      rw [Real.exp_add]
      exact mul_le_mul (exp_nat_le 4) exp_half_bounds.2.le (Real.exp_pos _).le (by positivity)
    exact (Real.exp_le_exp.mpr (by norm_num)).trans hmul
  constructor
  · linarith [show (110462 : ℝ) ≤ 88057 * (1 / (1 + ((2718 / 1000 : ℝ) ^ 8)⁻¹)) +
        22846 * (1 / (1 + ((2718 / 1000 : ℝ) ^ 4)⁻¹)) by norm_num]
  · linarith [show (88057 : ℝ) * (1 / (1 + ((2719 / 1000 : ℝ) ^ 9)⁻¹)) +
        22846 * (1 / (1 + ((2719 / 1000 : ℝ) ^ 4 * (165 / 100))⁻¹)) ≤ 110642 by norm_num]

private lemma abs_exampleGompertz_sub_optimizedMultilogistic_le_of_100_le {t : ℝ} (ht : 100 ≤ t) :
    |exampleGompertz t - optimizedMultilogistic t| ≤ 526 := by
  have hg_mono : Monotone exampleGompertz := by
    rw [exampleGompertz_def]
    exact (strictMono_gompertzFun (xSat := 100000) (s := 1 / 10)
      (by norm_num) (by norm_num) 50).monotone
  have hp_mono := strictMono_optPosWaves.monotone
  have hn_mono := strictMono_optNegWave.monotone
  have hn_lo : 10918 ≤ optNegWave t := optNegWave_100_ge.trans (hn_mono ht)
  have hn_hi : optNegWave t ≤ 10919 := (logisticFun_pos_and_lt (by norm_num) _ _ _).2.le
  rw [optimizedMultilogistic_eq_sub, abs_le]
  rcases le_or_gt t 105 with ht105 | ht105
  · have hg_lo : 99325 ≤ exampleGompertz t := exampleGompertz_100_ge.trans (hg_mono ht)
    have hg_hi : exampleGompertz t ≤ 99594 :=
      (hg_mono ht105).trans exampleGompertz_105_bounds.2
    have hp_lo : 110200 ≤ optPosWaves t := optPosWaves_100_ge.trans (hp_mono ht)
    have hp_hi : optPosWaves t ≤ 110642 := (hp_mono ht105).trans optPosWaves_105_bounds.2
    constructor <;> linarith
  · have hg_lo : 99588 ≤ exampleGompertz t :=
      exampleGompertz_105_bounds.1.trans (hg_mono ht105.le)
    have hg_hi : exampleGompertz t ≤ 100000 :=
      (gompertzFun_lt_xSat (by norm_num) (1 / 10) 50 t).le
    have hp_lo : 110462 ≤ optPosWaves t :=
      optPosWaves_105_bounds.1.trans (hp_mono ht105.le)
    have hp_hi : optPosWaves t ≤ 110903 := by
      have h1 := (logisticFun_pos_and_lt (by norm_num : (0 : ℝ) < 88057) (100 / 617) 50 t).2
      have h3 := (logisticFun_pos_and_lt (by norm_num : (0 : ℝ) < 22846)
        (100 / 877) (6717 / 100) t).2
      rw [optPosWaves]
      linarith
    constructor <;> linarith

/-- Global uniform error bound `|exampleGompertz t - optimizedMultilogistic t| ≤ 526` for all
`t : ℝ`. -/
theorem abs_exampleGompertz_sub_optimizedMultilogistic_le :
    ∀ t : ℝ, |exampleGompertz t - optimizedMultilogistic t| ≤ 526 := by
  intro t
  rcases le_or_gt t 0 with ht0 | ht0
  · exact abs_exampleGompertz_sub_optimizedMultilogistic_le_of_nonpos ht0
  · rcases le_or_gt t 100 with ht100 | ht100
    · exact abs_exampleGompertz_sub_optimizedMultilogistic_le_on_Icc t ⟨ht0.le, ht100⟩
    · exact abs_exampleGompertz_sub_optimizedMultilogistic_le_of_100_le ht100.le

/-! ### Affine-Rescaling Theorem for Arbitrary Gompertz Curves -/

/-- Rescaled three-wave multilogistic approximant for a general Gompertz curve
`gompertzFun xSat s t₀`. -/
@[expose] noncomputable def rescaledMultilogistic (xSat s t₀ t : ℝ) : ℝ :=
  (xSat / 100000) * optimizedMultilogistic (50 + 10 * s * (t - t₀))

/-- Function-level unfolding identity for `rescaledMultilogistic`. -/
theorem rescaledMultilogistic_def (xSat s t₀ : ℝ) :
    rescaledMultilogistic xSat s t₀ =
      fun t ↦ (xSat / 100000) * optimizedMultilogistic (50 + 10 * s * (t - t₀)) := rfl

/-- Pointwise evaluation identity for `rescaledMultilogistic`. -/
@[simp, grind =]
theorem rescaledMultilogistic_apply (xSat s t₀ t : ℝ) :
    rescaledMultilogistic xSat s t₀ t =
      (xSat / 100000) * optimizedMultilogistic (50 + 10 * s * (t - t₀)) := rfl

/-- At the benchmark parameters `xSat = 100000`, `s = 1 / 10`, `t₀ = 50`, `rescaledMultilogistic`
recovers `optimizedMultilogistic`. -/
theorem rescaledMultilogistic_benchmark :
    rescaledMultilogistic 100000 (1 / 10) 50 = optimizedMultilogistic := by
  ext t
  simp [rescaledMultilogistic_apply]

/-- Explicit three-wave `logisticFun` expansion of `rescaledMultilogistic` for any `s ≠ 0`. -/
theorem rescaledMultilogistic_eq_sum_logisticFun {xSat s t₀ : ℝ} (hs : s ≠ 0) (t : ℝ) :
    rescaledMultilogistic xSat s t₀ t =
      logisticFun (88057 / 100000 * xSat) (1000 / 617 * s) t₀ t -
        logisticFun (10919 / 100000 * xSat) (1000 / 512 * s) (t₀ - 1645 / (1000 * s)) t +
        logisticFun (22846 / 100000 * xSat) (1000 / 877 * s) (t₀ + 1717 / (1000 * s)) t := by
  simp only [rescaledMultilogistic_apply, optimizedMultilogistic_apply, logisticFun_apply]
  have h1 : (1000 / 617 * s) * (t - t₀) = (100 / 617) * (50 + 10 * s * (t - t₀) - 50) := by
    ring
  have h2 : (1000 / 512 * s) * (t - (t₀ - 1645 / (1000 * s))) =
      (100 / 512) * (50 + 10 * s * (t - t₀) - 3355 / 100) := by
    field_simp
    ring
  have h3 : (1000 / 877 * s) * (t - (t₀ + 1717 / (1000 * s))) =
      (100 / 877) * (50 + 10 * s * (t - t₀) - 6717 / 100) := by
    field_simp
    ring
  rw [h1, h2, h3]
  ring

/-- `multilogisticFun` form of `rescaledMultilogistic` for any `s ≠ 0`. -/
theorem rescaledMultilogistic_eq_multilogisticFun {xSat s t₀ : ℝ} (hs : s ≠ 0) (t : ℝ) :
    rescaledMultilogistic xSat s t₀ t =
      multilogisticFun
        ![88057 / 100000 * xSat, -10919 / 100000 * xSat, 22846 / 100000 * xSat]
        ![617 / (1000 * s), 512 / (1000 * s), 877 / (1000 * s)]
        ![t₀, t₀ - 1645 / (1000 * s), t₀ + 1717 / (1000 * s)] t := by
  rw [rescaledMultilogistic_eq_sum_logisticFun hs t, multilogisticFun_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, logisticFun_apply]
  change 88057 / 100000 * xSat * (1000 / 617 * s * (t - t₀)).sigmoid -
        10919 / 100000 * xSat * (1000 / 512 * s * (t - (t₀ - 1645 / (1000 * s)))).sigmoid +
      22846 / 100000 * xSat * (1000 / 877 * s * (t - (t₀ + 1717 / (1000 * s)))).sigmoid =
    88057 / 100000 * xSat * ((617 / (1000 * s))⁻¹ * (t - t₀)).sigmoid +
      -10919 / 100000 * xSat * ((512 / (1000 * s))⁻¹ * (t - (t₀ - 1645 / (1000 * s)))).sigmoid +
      22846 / 100000 * xSat * ((877 / (1000 * s))⁻¹ * (t - (t₀ + 1717 / (1000 * s)))).sigmoid
  have ha1 : (617 / (1000 * s))⁻¹ * (t - t₀) = (1000 / 617 * s) * (t - t₀) := by
    rw [inv_div]
    ring
  have ha2 : (512 / (1000 * s))⁻¹ * (t - (t₀ - 1645 / (1000 * s))) =
      (1000 / 512 * s) * (t - (t₀ - 1645 / (1000 * s))) := by
    rw [inv_div]
    ring
  have ha3 : (877 / (1000 * s))⁻¹ * (t - (t₀ + 1717 / (1000 * s))) =
      (1000 / 877 * s) * (t - (t₀ + 1717 / (1000 * s))) := by
    rw [inv_div]
    ring
  rw [ha1, ha2, ha3]
  ring

/-- Global affine-rescaling uniform approximation bound: for arbitrary parameters `xSat`, `s`, `t₀`
and all `t : ℝ`,
`|gompertzFun xSat s t₀ t - rescaledMultilogistic xSat s t₀ t| ≤ |xSat| * (526 / 100000)`. -/
theorem abs_gompertzFun_sub_rescaledMultilogistic_le :
    ∀ xSat s t₀ t : ℝ,
      |gompertzFun xSat s t₀ t - rescaledMultilogistic xSat s t₀ t| ≤ |xSat| * (526 / 100000) := by
  intro xSat s t₀ t
  let u : ℝ := 50 + 10 * s * (t - t₀)
  have hgomp : gompertzFun xSat s t₀ t = (xSat / 100000) * exampleGompertz u := by
    rw [exampleGompertz_apply, gompertzFun_apply, gompertzFun_apply]
    have hexp : -(1 / 10 : ℝ) * (u - 50) = -s * (t - t₀) := by dsimp [u]; ring
    rw [hexp]
    ring
  have hresc : rescaledMultilogistic xSat s t₀ t = (xSat / 100000) * optimizedMultilogistic u :=
    rfl
  rw [hgomp, hresc, ← mul_sub, abs_mul, abs_div,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100000)]
  have hbound := abs_exampleGompertz_sub_optimizedMultilogistic_le u
  have hmul := mul_le_mul_of_nonneg_left hbound
    (div_nonneg (abs_nonneg xSat) (by norm_num : (0 : ℝ) ≤ 100000))
  linarith

end Papers.arxiv_2405_12984
