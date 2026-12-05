module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg S. Alferov, "A Rapidly Converging
   Machin-like Formula for $\pi$", arXiv:2403.09654 (v1), https://arxiv.org/abs/2403.09654v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09654.SignedSeries
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Interval.Finset.Nat

/-!
# Series Length Asymptotics, Lehmer's Measure Bound, and Partial Lehmer Estimate

This module formalizes the series-length estimates, decimal-logarithm denominator growth, the
`3 / lg q₀` upper bound and arbitrary smallness of Lehmer's measure, and the partial-series Lehmer
upper bound from Sections 4.3.3, 4.4, and 5 of Oleg S. Alferov, *A Rapidly Converging Machin-like
Formula for $\pi$* (`arXiv:2403.09654v1`), under standard Lean axioms.

For any starting denominator `q₀ > 1`, we first establish exponential bounds on the first-step
integer recurrence `(a_k, b_k)` up to `m_{(+)} = startMultPlus q₀`, deduce sharp explicit and
asymptotic estimates `m = π * q₀ / 4 + O(1)`, `A_1 = O(q₀ ^ (π * q₀ / 4))`, and
`N = O(q₀ * ln q₀)` for the starting multiplier `startMult q₀`, the first remainder numerator
`remA q₀ 1`, and the total length `seriesLen q₀` of the signed nearest-integer Machin-like formula.
We then translate the doubly exponential denominator growth into base-10 logarithmic doubling
`lg q_n > 2^(n - 1) * lg q_1 > 2^(n - 1) * lg q₀`, prove the uniform complexity bound
`signedLehmerMeasure q₀ < 3 / lg q₀` (showing that Lehmer's measure tends to `0` as `q₀ → ∞`), and
establish that doubling the last active term `1 / lg q_n` (`1 ≤ n ≤ seriesLen q₀`) in an incomplete
series strictly bounds the full Lehmer measure from above.

## Main declarations

* `Papers.arxiv_2403_09654.firstStepA_succ_lt`,
  `Papers.arxiv_2403_09654.firstStepB_succ_gt`,
  `Papers.arxiv_2403_09654.firstStepA_lt_pow`,
  `Papers.arxiv_2403_09654.pow_lt_firstStepB`,
  `Papers.arxiv_2403_09654.firstStepA_lt_firstStepB`,
  `Papers.arxiv_2403_09654.firstStepB_lt_add_one_pow`,
  `Papers.arxiv_2403_09654.remB_one_lt_add_one_pow`: exponential comparison bounds on the
  first-step recurrence `(firstStepA q₀ k, firstStepB q₀ k)` and `remB q₀ 1 < (q₀ + 1) ^ m`.
* `Papers.arxiv_2403_09654.abs_startMult_sub_pi_mul_div_four_lt`,
  `Papers.arxiv_2403_09654.abs_startMult_sub_pi_mul_div_four_le`,
  `Papers.arxiv_2403_09654.isBigO_startMult_sub_pi_mul_div_four`: explicit `|m - π * q₀ / 4| < 1`
  and `O(1)` asymptotic bounds on the starting multiplier `startMult q₀`.
* `Papers.arxiv_2403_09654.remA_one_lt_div_two_mul`,
  `Papers.arxiv_2403_09654.remA_one_lt_exp_mul_rpow`,
  `Papers.arxiv_2403_09654.isBigO_remA_one`: explicit and `O(q₀ ^ (π * q₀ / 4))` asymptotic
  bounds on the first remainder numerator `remA q₀ 1`.
* `Papers.arxiv_2403_09654.seriesLen_le_log_two_remA_one`,
  `Papers.arxiv_2403_09654.seriesLen_lt_pi_div_four_mul_log_add`,
  `Papers.arxiv_2403_09654.isBigO_seriesLen_log_rpow`,
  `Papers.arxiv_2403_09654.isBigO_seriesLen_mul_log`: logarithmic bounds and `O(q₀ * ln q₀)`
  asymptotics for the total series length `seriesLen q₀`.
* `Papers.arxiv_2403_09654.signedLehmerMeasure`,
  `Papers.arxiv_2403_09654.two_pow_mul_lg_denomQ_one_lt_lg_denomQ`,
  `Papers.arxiv_2403_09654.two_pow_mul_lg_lt_lg_denomQ`,
  `Papers.arxiv_2403_09654.signedLehmerMeasure_lt_geom_sum`,
  `Papers.arxiv_2403_09654.signedLehmerMeasure_lt_three_div_lg`,
  `Papers.arxiv_2403_09654.exists_signedLehmerMeasure_lt`,
  `Papers.arxiv_2403_09654.tendsto_signedLehmerMeasure_zero`: base-10 logarithmic denominator
  growth, the bound `λ < 3 / lg q₀`, arbitrary smallness, and convergence to `0` as `q₀ → ∞`.
* `Papers.arxiv_2403_09654.two_pow_mul_lg_denomQ_lt`,
  `Papers.arxiv_2403_09654.trailing_lehmer_sum_lt_last_term`,
  `Papers.arxiv_2403_09654.signedLehmerMeasure_lt_partial_add_last`: logarithmic doubling from
  any index `n ≥ 1`, strict dominance of the `n`-th Lehmer term over all trailing terms, and the
  partial-series upper bound on `signedLehmerMeasure q₀`.

## Source correspondence

* `rapid.tex`, Section 4.3.3 (lines 520–575):
  - Lines 524–543: `firstStepA_one`, `firstStepB_one`, `firstStepA_succ_lt`,
    `firstStepB_succ_gt`, `firstStepA_le_pow`, `firstStepA_lt_pow`, `pow_le_firstStepB`,
    `pow_lt_firstStepB`, `firstStepA_le_firstStepB`, `firstStepA_lt_firstStepB`,
    `firstStepB_succ_le`, `firstStepB_succ_lt`, `firstStepB_le_add_one_pow`,
    `firstStepB_lt_add_one_pow`, `remB_one_lt_add_one_pow`.
  - Lines 545–555: `abs_arctan_one_div_sub_lt`, `isBigO_arctan_one_div_sub`,
    `pi_mul_div_four_lt_startRatio`, `startRatio_lt_pi_mul_div_four_add_inv`,
    `startRatio_lt_pi_mul_div_four_add_half`, `pi_mul_div_four_sub_half_lt_startMult`,
    `startMult_lt_pi_mul_div_four_add_one`, `abs_startMult_sub_pi_mul_div_four_lt`,
    `abs_startMult_sub_pi_mul_div_four_le`, `isBigO_startMult_sub_pi_mul_div_four`.
  - Lines 557–567: `remA_one_lt_div_two_mul`, `remA_one_lt_exp_mul_rpow`, `isBigO_remA_one`.
  - Eq. (25) (`\mlabel{estimate-length}`, lines 569–575): `two_pow_seriesLen_sub_one_le_remA_one`,
    `seriesLen_sub_one_le_natLog_remA_one`, `seriesLen_le_log_two_remA_one`,
    `seriesLen_le_two_mul_log_two_remA_one`, `seriesLen_lt_pi_div_four_mul_log_add`,
    `isBigO_seriesLen_log_rpow`, `isBigO_seriesLen_mul_log`.
* `rapid.tex`, Section 4.4 (lines 576–605):
  - Eq. (26) (`\mlabel{next-log}`, lines 581–590): `lg_denomQ_zero`,
    `lg_two_add_lg_le_lg_denomQ_one`, `lg_lt_lg_denomQ_one`,
    `two_pow_mul_lg_denomQ_one_lt_lg_denomQ`, `two_pow_mul_lg_lt_lg_denomQ`.
  - Eq. (27) (`\mlabel{lehmer-switch}`, lines 592–605): `signedLehmerMeasure`,
    `signedLehmerMeasure_def`, `signedLehmerMeasure_pos`, `signedLehmerMeasure_eq_add_sum_Icc`,
    `signedLehmerMeasure_lt_geom_sum`, `signedLehmerMeasure_lt_three_div_lg`,
    `exists_signedLehmerMeasure_lt`, `tendsto_signedLehmerMeasure_zero`.
* `rapid.tex`, Section 5 (lines 677–683):
  - Lines 677–683: `two_pow_mul_lg_denomQ_lt`, `signedLehmerMeasure_eq_partial_add_trailing`,
    `trailing_lehmer_sum_lt_last_term`, `signedLehmerMeasure_lt_partial_add_last`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_09654

/-! ### Section 4.3.3: First-step bounds, starting multiplier, and series length asymptotics -/

/-- Value `a_1 = q₀ - 1` of the first-step numerator sequence at `k = 1`. -/
theorem firstStepA_one (q₀ : ℤ) : firstStepA q₀ 1 = q₀ - 1 := by
  rw [firstStepA_succ, firstStepA_zero, firstStepB_zero, mul_one]

/-- Value `b_1 = q₀ + 1` of the first-step denominator sequence at `k = 1`. -/
theorem firstStepB_one (q₀ : ℤ) : firstStepB q₀ 1 = q₀ + 1 := by
  rw [firstStepB_succ, firstStepB_zero, firstStepA_zero, mul_one]

/-- Strict upper step bound `a_{k+1} < q₀ * a_k` along `k < startMultPlus q₀` (`q₀ > 1`). -/
theorem firstStepA_succ_lt {q₀ k : ℕ} (hq₀ : 1 < q₀) (hk : k < startMultPlus q₀) :
    firstStepA q₀ (k + 1) < (q₀ : ℤ) * firstStepA q₀ k := by
  have hBk : 0 < firstStepB q₀ k := firstStepB_pos_of_le_startMultPlus hq₀ hk.le
  rw [firstStepA_succ]; omega

/-- Strict lower step bound `q₀ * b_k < b_{k+1}` along `k ≤ startMultMinus q₀` (`q₀ > 1`). -/
theorem firstStepB_succ_gt {q₀ k : ℕ} (hq₀ : 1 < q₀) (hk : k ≤ startMultMinus q₀) :
    (q₀ : ℤ) * firstStepB q₀ k < firstStepB q₀ (k + 1) := by
  have hAk : 0 < firstStepA q₀ k := firstStepA_pos_of_le_startMultMinus hq₀ hk
  rw [firstStepB_succ]; omega

/-- Upper bound `a_k ≤ q₀ ^ k` on the first-step numerator for all `k ≤ startMultPlus q₀`
(`q₀ > 1`), with equality at `k = 0`. -/
theorem firstStepA_le_pow {q₀ k : ℕ} (hq₀ : 1 < q₀) (hk : k ≤ startMultPlus q₀) :
    firstStepA q₀ k ≤ (q₀ : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : firstStepA q₀ (k + 1) < (q₀ : ℤ) * firstStepA q₀ k := firstStepA_succ_lt hq₀ hk
    have hmul : (q₀ : ℤ) * firstStepA q₀ k ≤ (q₀ : ℤ) * (q₀ : ℤ) ^ k :=
      Int.mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (by positivity)
    rw [pow_succ']; omega

/-- Strict upper bound `a_k < q₀ ^ k` on the first-step numerator for `1 ≤ k ≤ startMultPlus q₀`
(`q₀ > 1`). -/
theorem firstStepA_lt_pow {q₀ k : ℕ} (hq₀ : 1 < q₀) (hk1 : 1 ≤ k) (hk : k ≤ startMultPlus q₀) :
    firstStepA q₀ k < (q₀ : ℤ) ^ k := by
  cases k with
  | zero => omega
  | succ j =>
    have hstep : firstStepA q₀ (j + 1) < (q₀ : ℤ) * firstStepA q₀ j := firstStepA_succ_lt hq₀ hk
    have hmul : (q₀ : ℤ) * firstStepA q₀ j ≤ (q₀ : ℤ) * (q₀ : ℤ) ^ j :=
      Int.mul_le_mul_of_nonneg_left (firstStepA_le_pow hq₀ (Nat.le_of_succ_le hk)) (by positivity)
    rw [pow_succ']; omega

/-- Lower bound `q₀ ^ k ≤ b_k` on the first-step denominator for all `k ≤ startMultPlus q₀`
(`q₀ > 1`), with equality at `k = 0`. -/
theorem pow_le_firstStepB {q₀ k : ℕ} (hq₀ : 1 < q₀) (hk : k ≤ startMultPlus q₀) :
    (q₀ : ℤ) ^ k ≤ firstStepB q₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_minus : k ≤ startMultMinus q₀ := by rw [startMultPlus_def] at hk; omega
    have hstep : (q₀ : ℤ) * firstStepB q₀ k < firstStepB q₀ (k + 1) :=
      firstStepB_succ_gt hq₀ hk_minus
    have hmul : (q₀ : ℤ) * (q₀ : ℤ) ^ k ≤ (q₀ : ℤ) * firstStepB q₀ k :=
      Int.mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (by positivity)
    rw [pow_succ']; omega

/-- Strict lower bound `q₀ ^ k < b_k` on the first-step denominator for `1 ≤ k ≤ startMultPlus q₀`
(`q₀ > 1`). -/
theorem pow_lt_firstStepB {q₀ k : ℕ} (hq₀ : 1 < q₀) (hk1 : 1 ≤ k) (hk : k ≤ startMultPlus q₀) :
    (q₀ : ℤ) ^ k < firstStepB q₀ k := by
  cases k with
  | zero => omega
  | succ j =>
    have hj_minus : j ≤ startMultMinus q₀ := by rw [startMultPlus_def] at hk; omega
    have hstep : (q₀ : ℤ) * firstStepB q₀ j < firstStepB q₀ (j + 1) :=
      firstStepB_succ_gt hq₀ hj_minus
    have hmul : (q₀ : ℤ) * (q₀ : ℤ) ^ j ≤ (q₀ : ℤ) * firstStepB q₀ j :=
      Int.mul_le_mul_of_nonneg_left (pow_le_firstStepB hq₀ (Nat.le_of_succ_le hk)) (by positivity)
    rw [pow_succ']; omega

/-- Comparison `a_k ≤ b_k` between the first-step numerator and denominator for all
`k ≤ startMultPlus q₀` (`q₀ > 1`). -/
theorem firstStepA_le_firstStepB {q₀ k : ℕ} (hq₀ : 1 < q₀) (hk : k ≤ startMultPlus q₀) :
    firstStepA q₀ k ≤ firstStepB q₀ k :=
  (firstStepA_le_pow hq₀ hk).trans (pow_le_firstStepB hq₀ hk)

/-- Strict comparison `a_k < b_k` between the first-step numerator and denominator for all
`1 ≤ k ≤ startMultPlus q₀` (`q₀ > 1`). -/
theorem firstStepA_lt_firstStepB {q₀ k : ℕ} (hq₀ : 1 < q₀) (hk1 : 1 ≤ k)
    (hk : k ≤ startMultPlus q₀) : firstStepA q₀ k < firstStepB q₀ k :=
  (firstStepA_lt_pow hq₀ hk1 hk).trans (pow_lt_firstStepB hq₀ hk1 hk)

/-- Step upper bound `b_{k+1} ≤ (q₀ + 1) * b_k` for all `k ≤ startMultPlus q₀` (`q₀ > 1`), with
equality at `k = 0`. -/
theorem firstStepB_succ_le {q₀ k : ℕ} (hq₀ : 1 < q₀) (hk : k ≤ startMultPlus q₀) :
    firstStepB q₀ (k + 1) ≤ ((q₀ : ℤ) + 1) * firstStepB q₀ k := by
  have hle : firstStepA q₀ k ≤ firstStepB q₀ k := firstStepA_le_firstStepB hq₀ hk
  rw [firstStepB_succ]; linarith

/-- Strict step upper bound `b_{k+1} < (q₀ + 1) * b_k` for all `1 ≤ k ≤ startMultPlus q₀`
(`q₀ > 1`). -/
theorem firstStepB_succ_lt {q₀ k : ℕ} (hq₀ : 1 < q₀) (hk1 : 1 ≤ k)
    (hk : k ≤ startMultPlus q₀) : firstStepB q₀ (k + 1) < ((q₀ : ℤ) + 1) * firstStepB q₀ k := by
  have hlt : firstStepA q₀ k < firstStepB q₀ k := firstStepA_lt_firstStepB hq₀ hk1 hk
  rw [firstStepB_succ]; linarith

/-- Exponential upper bound `b_k ≤ (q₀ + 1) ^ k` on the first-step denominator for all
`k ≤ startMultPlus q₀` (`q₀ > 1`), with equality at `k = 0` and `k = 1`. -/
theorem firstStepB_le_add_one_pow {q₀ k : ℕ} (hq₀ : 1 < q₀) (hk : k ≤ startMultPlus q₀) :
    firstStepB q₀ k ≤ ((q₀ : ℤ) + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ startMultPlus q₀ := Nat.le_of_succ_le hk
    have hstep : firstStepB q₀ (k + 1) ≤ ((q₀ : ℤ) + 1) * firstStepB q₀ k :=
      firstStepB_succ_le hq₀ hk_le
    have hmul : ((q₀ : ℤ) + 1) * firstStepB q₀ k ≤ ((q₀ : ℤ) + 1) * ((q₀ : ℤ) + 1) ^ k :=
      Int.mul_le_mul_of_nonneg_left (ih hk_le) (by positivity)
    rw [pow_succ']; omega

/-- Strict exponential upper bound `b_k < (q₀ + 1) ^ k` on the first-step denominator for all
`2 ≤ k ≤ startMultPlus q₀` (`q₀ > 1`). -/
theorem firstStepB_lt_add_one_pow {q₀ k : ℕ} (hq₀ : 1 < q₀) (hk2 : 2 ≤ k)
    (hk : k ≤ startMultPlus q₀) : firstStepB q₀ k < ((q₀ : ℤ) + 1) ^ k := by
  cases k with
  | zero => omega
  | succ j =>
    have hj_le : j ≤ startMultPlus q₀ := Nat.le_of_succ_le hk
    have hstep : firstStepB q₀ (j + 1) < ((q₀ : ℤ) + 1) * firstStepB q₀ j :=
      firstStepB_succ_lt hq₀ (by omega) hj_le
    have hmul : ((q₀ : ℤ) + 1) * firstStepB q₀ j ≤ ((q₀ : ℤ) + 1) * ((q₀ : ℤ) + 1) ^ j :=
      Int.mul_le_mul_of_nonneg_left (firstStepB_le_add_one_pow hq₀ hj_le) (by positivity)
    rw [pow_succ']; omega

/-- Strict exponential upper bound `B_1 < (q₀ + 1) ^ m` on the first signed remainder denominator
`remB q₀ 1` at `m = startMult q₀` for every `q₀ > 1`. -/
theorem remB_one_lt_add_one_pow {q₀ : ℕ} (hq₀ : 1 < q₀) :
    remB q₀ 1 < ((q₀ : ℤ) + 1) ^ startMult q₀ := by
  rw [remB_one]
  exact firstStepB_lt_add_one_pow hq₀ (two_le_startMult hq₀) (startMult_le_startMultPlus hq₀)

private lemma inv_mem_Ioo_of_one_lt {q₀ : ℕ} (hq₀ : 1 < q₀) :
    (1 / (q₀ : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hq : (1 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀
  exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr hq⟩

/-- Strict cubic error bound `|arctan (1 / q₀) - 1 / q₀| < 1 / (3 * q₀ ^ 3)` for all `q₀ > 1`. -/
theorem abs_arctan_one_div_sub_lt {q₀ : ℕ} (hq₀ : 1 < q₀) :
    |Real.arctan (1 / (q₀ : ℝ)) - 1 / (q₀ : ℝ)| < 1 / (3 * (q₀ : ℝ) ^ 3) := by
  obtain ⟨hlow, hhigh⟩ := arctan_bounds_Ioo (inv_mem_Ioo_of_one_lt hq₀)
  have hq_pos : 0 < (q₀ : ℝ) := by positivity
  have hcube : (1 / (q₀ : ℝ)) ^ 3 / 3 = 1 / (3 * (q₀ : ℝ) ^ 3) := by field_simp
  rw [hcube] at hlow
  have hpos : 0 < 1 / (3 * (q₀ : ℝ) ^ 3) := by positivity
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Asymptotic cubic remainder `arctan (1 / q₀) - 1 / q₀ = O(1 / q₀ ^ 3)` as `q₀ → ∞`. -/
theorem isBigO_arctan_one_div_sub :
    (fun q₀ : ℕ ↦ Real.arctan (1 / (q₀ : ℝ)) - 1 / (q₀ : ℝ)) =O[Filter.atTop]
      (fun q₀ : ℕ ↦ 1 / (q₀ : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (1 / 3) (Filter.eventually_atTop.mpr ⟨2, fun q₀ hq₀ ↦ ?_⟩)
  have hlt := (abs_arctan_one_div_sub_lt (by omega : 1 < q₀)).le
  have hpos : 0 ≤ 1 / (q₀ : ℝ) ^ 3 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos]
  have heq : 1 / (3 * (q₀ : ℝ) ^ 3) = (1 / 3) * (1 / (q₀ : ℝ) ^ 3) := by ring
  linarith

/-- Strict lower bound `π * q₀ / 4 < startRatio q₀` on `γ = (π / 4) / arctan (1 / q₀)` for all
`q₀ > 1`. -/
theorem pi_mul_div_four_lt_startRatio {q₀ : ℕ} (hq₀ : 1 < q₀) :
    Real.pi * (q₀ : ℝ) / 4 < startRatio q₀ := by
  have hatan_lt : Real.arctan (1 / (q₀ : ℝ)) < 1 / (q₀ : ℝ) :=
    (arctan_bounds_Ioo (inv_mem_Ioo_of_one_lt hq₀)).2
  have hatan_pos : 0 < Real.arctan (1 / (q₀ : ℝ)) :=
    Real.arctan_pos.mpr (inv_mem_Ioo_of_one_lt hq₀).1
  have hq_ne : (q₀ : ℝ) ≠ 0 := by positivity
  have hdiv : Real.pi * (q₀ : ℝ) / 4 = (Real.pi / 4) / (1 / (q₀ : ℝ)) := by field_simp
  rw [hdiv, startRatio_def]
  exact div_lt_div_of_pos_left (by positivity) hatan_pos hatan_lt

/-- Rational upper bound `startRatio q₀ < π * q₀ / 4 + (π * q₀ / 4) / (3 * q₀ ^ 2 - 1)` for all
`q₀ > 1`. -/
theorem startRatio_lt_pi_mul_div_four_add_inv {q₀ : ℕ} (hq₀ : 1 < q₀) :
    startRatio q₀ <
      Real.pi * (q₀ : ℝ) / 4 + (Real.pi * (q₀ : ℝ) / 4) / (3 * (q₀ : ℝ) ^ 2 - 1) := by
  have hq2 : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (by omega : 2 ≤ q₀)
  set q : ℝ := (q₀ : ℝ)
  have hden_pos : 0 < 3 * q ^ 2 - 1 := by nlinarith
  have hq_pos : 0 < q := by positivity
  have hlow := (arctan_bounds_Ioo (inv_mem_Ioo_of_one_lt hq₀)).1
  have hlow_eq : 1 / q - (1 / q) ^ 3 / 3 = (3 * q ^ 2 - 1) / (3 * q ^ 3) := by field_simp
  rw [hlow_eq] at hlow
  have hfrac_pos : 0 < (3 * q ^ 2 - 1) / (3 * q ^ 3) := by positivity
  have hdiv := div_lt_div_of_pos_left (by positivity : 0 < Real.pi / 4) hfrac_pos hlow
  have hrhs :
      (Real.pi / 4) / ((3 * q ^ 2 - 1) / (3 * q ^ 3)) =
        Real.pi * q / 4 + (Real.pi * q / 4) / (3 * q ^ 2 - 1) := by
    have hden_ne : 3 * q ^ 2 - 1 ≠ 0 := hden_pos.ne'
    field_simp; ring
  rw [← startRatio_def, hrhs] at hdiv
  exact hdiv

/-- Uniform upper bound `startRatio q₀ < π * q₀ / 4 + 1 / 2` for all `q₀ > 1`. -/
theorem startRatio_lt_pi_mul_div_four_add_half {q₀ : ℕ} (hq₀ : 1 < q₀) :
    startRatio q₀ < Real.pi * (q₀ : ℝ) / 4 + 1 / 2 := by
  have hq2 : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (by omega : 2 ≤ q₀)
  set q : ℝ := (q₀ : ℝ)
  have hden_pos : 0 < 3 * q ^ 2 - 1 := by nlinarith
  have hrem_lt : (Real.pi * q / 4) / (3 * q ^ 2 - 1) < 1 / 2 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    nlinarith [Real.pi_lt_four]
  linarith [startRatio_lt_pi_mul_div_four_add_inv hq₀]

/-- Strict lower bound `π * q₀ / 4 - 1 / 2 < startMult q₀` on the nearest-integer starting
multiplier for all `q₀ > 1`. -/
theorem pi_mul_div_four_sub_half_lt_startMult {q₀ : ℕ} (hq₀ : 1 < q₀) :
    Real.pi * (q₀ : ℝ) / 4 - 1 / 2 < (startMult q₀ : ℝ) := by
  have hm_cast : (startMult q₀ : ℝ) = (nearestInt (startRatio q₀) : ℝ) := by
    exact_mod_cast intCast_startMult hq₀
  linarith [pi_mul_div_four_lt_startRatio hq₀, sub_half_lt_nearestInt (startRatio q₀), hm_cast]

/-- Strict upper bound `startMult q₀ < π * q₀ / 4 + 1` on the nearest-integer starting multiplier
for all `q₀ > 1`. -/
theorem startMult_lt_pi_mul_div_four_add_one {q₀ : ℕ} (hq₀ : 1 < q₀) :
    (startMult q₀ : ℝ) < Real.pi * (q₀ : ℝ) / 4 + 1 := by
  have hm_cast : (startMult q₀ : ℝ) = (nearestInt (startRatio q₀) : ℝ) := by
    exact_mod_cast intCast_startMult hq₀
  linarith [startRatio_lt_pi_mul_div_four_add_half hq₀, nearestInt_le_add_half (startRatio q₀),
    hm_cast]

/-- Strict uniform deviation bound `|startMult q₀ - π * q₀ / 4| < 1` for all `q₀ > 1`. -/
theorem abs_startMult_sub_pi_mul_div_four_lt {q₀ : ℕ} (hq₀ : 1 < q₀) :
    |(startMult q₀ : ℝ) - Real.pi * (q₀ : ℝ) / 4| < 1 :=
  abs_lt.mpr ⟨by linarith [pi_mul_div_four_sub_half_lt_startMult hq₀],
    by linarith [startMult_lt_pi_mul_div_four_add_one hq₀]⟩

/-- Uniform deviation bound `|startMult q₀ - π * q₀ / 4| ≤ 1` for all `q₀ > 1`. -/
theorem abs_startMult_sub_pi_mul_div_four_le {q₀ : ℕ} (hq₀ : 1 < q₀) :
    |(startMult q₀ : ℝ) - Real.pi * (q₀ : ℝ) / 4| ≤ 1 :=
  (abs_startMult_sub_pi_mul_div_four_lt hq₀).le

/-- Asymptotic estimate `startMult q₀ - π * q₀ / 4 = O(1)` as `q₀ → ∞`. -/
theorem isBigO_startMult_sub_pi_mul_div_four :
    (fun q₀ : ℕ ↦ (startMult q₀ : ℝ) - Real.pi * (q₀ : ℝ) / 4) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨2, fun q₀ hq₀ ↦ ?_⟩)
  simpa using abs_startMult_sub_pi_mul_div_four_le (by omega : 1 < q₀)

/-- Explicit rational-exponential upper bound `A_1 < (q₀ + 1) ^ m / (2 * q₀)` on the first signed
remainder numerator `remA q₀ 1` (`m = startMult q₀`, `q₀ > 1`). -/
theorem remA_one_lt_div_two_mul {q₀ : ℕ} (hq₀ : 1 < q₀) :
    (remA q₀ 1 : ℝ) < ((q₀ : ℝ) + 1) ^ startMult q₀ / (2 * (q₀ : ℝ)) := by
  have hA1 : 0 < (remA q₀ 1 : ℝ) := Int.cast_pos.mpr (remA_one_pos hq₀)
  have h2q : 0 < 2 * (q₀ : ℝ) := by positivity
  have hdiv : 2 * (q₀ : ℝ) < (remB q₀ 1 : ℝ) / (remA q₀ 1 : ℝ) :=
    two_mul_lt_remB_one_div_remA_one hq₀
  have hmul : (remA q₀ 1 : ℝ) * (2 * (q₀ : ℝ)) < (remB q₀ 1 : ℝ) :=
    (lt_div_iff₀ hA1).mp hdiv |> fun h ↦ by linarith
  have hB1 : (remB q₀ 1 : ℝ) < ((q₀ : ℝ) + 1) ^ startMult q₀ := by
    exact_mod_cast remB_one_lt_add_one_pow hq₀
  exact (lt_div_iff₀ h2q).mpr (hmul.trans hB1)

/-- Uniform upper bound `A_1 < (exp (π / 4 + 1 / 2) / 2) * q₀ ^ (π * q₀ / 4)` on the first signed
remainder numerator `remA q₀ 1` for every `q₀ > 1`. -/
theorem remA_one_lt_exp_mul_rpow {q₀ : ℕ} (hq₀ : 1 < q₀) :
    (remA q₀ 1 : ℝ) <
      (Real.exp (Real.pi / 4 + 1 / 2) / 2) * (q₀ : ℝ) ^ (Real.pi * (q₀ : ℝ) / 4) := by
  have hq1 : (1 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq2 : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (by omega : 2 ≤ q₀)
  set q : ℝ := (q₀ : ℝ)
  set m : ℕ := startMult q₀
  have hq_pos : 0 < q := by positivity
  have hm1 : 1 ≤ m := Nat.le_trans (by norm_num) (two_le_startMult hq₀)
  have hm_lt : (m : ℝ) < Real.pi * q / 4 + 1 := startMult_lt_pi_mul_div_four_add_one hq₀
  have hdecomp :
      ((q + 1) ^ m) / (2 * q) = (1 / 2) * (q ^ (m - 1) * (1 + 1 / q) ^ m) := by
    have hq_add : q + 1 = q * (1 + 1 / q) := by field_simp
    have hpow_m : q ^ m = q ^ (m - 1) * q := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
    rw [hq_add, mul_pow, hpow_m]
    field_simp
  have hrpow_lt : q ^ (m - 1) < q ^ (Real.pi * q / 4) := by
    rw [← Real.rpow_natCast]
    have hexp_lt : ((m - 1 : ℕ) : ℝ) < Real.pi * q / 4 := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
      linarith
    exact Real.rpow_lt_rpow_of_exponent_lt hq1 hexp_lt
  have hexp_bound : (1 + 1 / q) ^ m < Real.exp (Real.pi / 4 + 1 / 2) := by
    have hbase : 1 + 1 / q ≤ Real.exp (1 / q) := by
      linarith [Real.add_one_le_exp (1 / q)]
    have hpow_le : (1 + 1 / q) ^ m ≤ Real.exp ((m : ℝ) * (1 / q)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) hbase m
    have hexp_arg : (m : ℝ) * (1 / q) < Real.pi / 4 + 1 / 2 := by
      have hdiv : (m : ℝ) / q < (Real.pi * q / 4 + 1) / q := div_lt_div_of_pos_right hm_lt hq_pos
      have heq1 : (m : ℝ) * (1 / q) = (m : ℝ) / q := mul_one_div (m : ℝ) q
      have heq2 : (Real.pi * q / 4 + 1) / q = Real.pi / 4 + 1 / q := by field_simp
      have hinv_le : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
      linarith
    exact hpow_le.trans_lt (Real.exp_lt_exp.mpr hexp_arg)
  have hprod_lt :
      q ^ (m - 1) * (1 + 1 / q) ^ m <
        q ^ (Real.pi * q / 4) * Real.exp (Real.pi / 4 + 1 / 2) :=
    mul_lt_mul'' hrpow_lt hexp_bound (by positivity) (by positivity)
  calc
    (remA q₀ 1 : ℝ) < ((q + 1) ^ m) / (2 * q) := remA_one_lt_div_two_mul hq₀
    _ = (1 / 2) * (q ^ (m - 1) * (1 + 1 / q) ^ m) := hdecomp
    _ < (1 / 2) * (q ^ (Real.pi * q / 4) * Real.exp (Real.pi / 4 + 1 / 2)) :=
        mul_lt_mul_of_pos_left hprod_lt (by norm_num)
    _ = (Real.exp (Real.pi / 4 + 1 / 2) / 2) * q ^ (Real.pi * q / 4) := by ring

/-- Asymptotic upper bound `remA q₀ 1 = O(q₀ ^ (π * q₀ / 4))` as `q₀ → ∞`. -/
theorem isBigO_remA_one :
    (fun q₀ : ℕ ↦ (remA q₀ 1 : ℝ)) =O[Filter.atTop]
      (fun q₀ : ℕ ↦ (q₀ : ℝ) ^ (Real.pi * (q₀ : ℝ) / 4)) := by
  refine Asymptotics.IsBigO.of_bound (Real.exp (Real.pi / 4 + 1 / 2) / 2)
    (Filter.eventually_atTop.mpr ⟨2, fun q₀ hq₀ ↦ ?_⟩)
  have hq1 : 1 < q₀ := by omega
  have hA_nonneg : 0 ≤ (remA q₀ 1 : ℝ) := by exact_mod_cast remA_nonneg q₀ 1
  have hrpow_pos : 0 ≤ (q₀ : ℝ) ^ (Real.pi * (q₀ : ℝ) / 4) :=
    (Real.rpow_pos_of_pos (by positivity) _).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hA_nonneg, abs_of_nonneg hrpow_pos]
  exact (remA_one_lt_exp_mul_rpow hq1).le

/-- Exponential lower bound `2 ^ (seriesLen q₀ - 1) ≤ remA q₀ 1` relating the series length to the
first signed remainder numerator (`q₀ > 1`). -/
theorem two_pow_seriesLen_sub_one_le_remA_one {q₀ : ℕ} (hq₀ : 1 < q₀) :
    (2 : ℝ) ^ (seriesLen q₀ - 1) ≤ (remA q₀ 1 : ℝ) := by
  have hN1 : 1 ≤ seriesLen q₀ := one_le_seriesLen hq₀
  have hAN_pos : 1 ≤ remA q₀ (seriesLen q₀) :=
    remA_pos_of_le_seriesLen hq₀ hN1 le_rfl
  have hAN_real : (1 : ℝ) ≤ (remA q₀ (seriesLen q₀) : ℝ) := by exact_mod_cast hAN_pos
  have hdecay := remA_le_div_two_pow hq₀ hN1 (Nat.le_succ _)
  have hle_div : (1 : ℝ) ≤ (remA q₀ 1 : ℝ) / (2 : ℝ) ^ (seriesLen q₀ - 1) :=
    hAN_real.trans hdecay
  exact (one_le_div (by positivity)).mp hle_div

/-- Discrete base-2 logarithmic bound `seriesLen q₀ - 1 ≤ Nat.log 2 (remA q₀ 1).natAbs` for all
`q₀ > 1`. -/
theorem seriesLen_sub_one_le_natLog_remA_one {q₀ : ℕ} (hq₀ : 1 < q₀) :
    seriesLen q₀ - 1 ≤ Nat.log 2 (remA q₀ 1).natAbs := by
  have hA_pos : 0 ≤ remA q₀ 1 := (remA_one_pos hq₀).le
  have hnat_eq : ((remA q₀ 1).natAbs : ℝ) = (remA q₀ 1 : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hA_pos]
  have hpow_real : ((2 ^ (seriesLen q₀ - 1) : ℕ) : ℝ) ≤ ((remA q₀ 1).natAbs : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, hnat_eq]
    exact two_pow_seriesLen_sub_one_le_remA_one hq₀
  exact Nat.le_log_of_pow_le Nat.one_lt_two (Nat.cast_le.mp hpow_real)

/-- Base-2 logarithmic bound `seriesLen q₀ ≤ log₂ (remA q₀ 1) + 1` on the total series length for
all `q₀ > 1`. -/
theorem seriesLen_le_log_two_remA_one {q₀ : ℕ} (hq₀ : 1 < q₀) :
    (seriesLen q₀ : ℝ) ≤ Real.logb 2 (remA q₀ 1 : ℝ) + 1 := by
  have hN1 : 1 ≤ seriesLen q₀ := one_le_seriesLen hq₀
  have hpow := two_pow_seriesLen_sub_one_le_remA_one hq₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le :
      Real.log ((2 : ℝ) ^ (seriesLen q₀ - 1)) ≤ Real.log (remA q₀ 1 : ℝ) :=
    Real.log_le_log (by positivity) hpow
  have hdiv_le :
      Real.log ((2 : ℝ) ^ (seriesLen q₀ - 1)) / Real.log 2 ≤
        Real.log (remA q₀ 1 : ℝ) / Real.log 2 :=
    div_le_div_of_nonneg_right hlog_le hlog2.le
  rw [Real.log_pow, mul_div_cancel_right₀ _ hlog2.ne', Nat.cast_sub hN1, Nat.cast_one] at hdiv_le
  change (seriesLen q₀ : ℝ) ≤ Real.log (remA q₀ 1 : ℝ) / Real.log 2 + 1
  linarith

/-- Multiplicative base-2 logarithmic bound `seriesLen q₀ ≤ 2 * log₂ (remA q₀ 1)` whenever `q₀ > 1`
and `2 ≤ remA q₀ 1`. -/
theorem seriesLen_le_two_mul_log_two_remA_one {q₀ : ℕ} (hq₀ : 1 < q₀) (hA : 2 ≤ remA q₀ 1) :
    (seriesLen q₀ : ℝ) ≤ 2 * Real.logb 2 (remA q₀ 1 : ℝ) := by
  have hA_real : (2 : ℝ) ≤ (remA q₀ 1 : ℝ) := by exact_mod_cast hA
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hone_le : 1 ≤ Real.logb 2 (remA q₀ 1 : ℝ) := by
    change 1 ≤ Real.log (remA q₀ 1 : ℝ) / Real.log 2
    exact (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) hA_real)
  linarith [seriesLen_le_log_two_remA_one hq₀]

/-- Explicit `q₀ * ln q₀` upper bound on `seriesLen q₀` valid for every `q₀ > 1`. -/
theorem seriesLen_lt_pi_div_four_mul_log_add {q₀ : ℕ} (hq₀ : 1 < q₀) :
    (seriesLen q₀ : ℝ) <
      (Real.pi / (4 * Real.log 2)) * ((q₀ : ℝ) * Real.log (q₀ : ℝ)) +
        (Real.pi / 4 + 1 / 2) / Real.log 2 := by
  set q : ℝ := (q₀ : ℝ)
  set N : ℕ := seriesLen q₀
  have hq_pos : 0 < q := by positivity
  have hN1 : 1 ≤ N := one_le_seriesLen hq₀
  have hpow2 : (2 : ℝ) ^ N ≤ 2 * (remA q₀ 1 : ℝ) := by
    have hexp : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ']
    rw [hexp]
    linarith [two_pow_seriesLen_sub_one_le_remA_one hq₀]
  have h2A :
      2 * (remA q₀ 1 : ℝ) <
        Real.exp (Real.pi / 4 + 1 / 2) * q ^ (Real.pi * q / 4) := by
    linarith [remA_one_lt_exp_mul_rpow hq₀]
  have hlog_lt := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ N) (hpow2.trans_lt h2A)
  have hlog_rhs :
      Real.log (Real.exp (Real.pi / 4 + 1 / 2) * q ^ (Real.pi * q / 4)) =
        (Real.pi / 4 + 1 / 2) + (Real.pi / 4) * (q * Real.log q) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hq_pos _).ne', Real.log_exp,
      Real.log_rpow hq_pos]
    ring
  rw [Real.log_pow, hlog_rhs] at hlog_lt
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv := (lt_div_iff₀ hlog2).mpr hlog_lt
  convert hdiv using 1
  field_simp; ring

/-- Asymptotic estimate `seriesLen q₀ = O(q₀ * ln q₀)` as `q₀ → ∞`. -/
theorem isBigO_seriesLen_mul_log :
    (fun q₀ : ℕ ↦ (seriesLen q₀ : ℝ)) =O[Filter.atTop]
      (fun q₀ : ℕ ↦ (q₀ : ℝ) * Real.log (q₀ : ℝ)) := by
  let C : ℝ :=
    Real.pi / (4 * Real.log 2) + (Real.pi / 4 + 1 / 2) / (2 * Real.log 2 ^ 2)
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨2, fun q₀ hq₀ ↦ ?_⟩)
  have hq1 : 1 < q₀ := by omega
  have hq2 : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  set q : ℝ := (q₀ : ℝ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
  have hql_ge : 2 * Real.log 2 ≤ q * Real.log q :=
    mul_le_mul hq2 hlogq hlog2.le (by positivity)
  have hql_nonneg : 0 ≤ q * Real.log q := by linarith
  have hconst_le :
      (Real.pi / 4 + 1 / 2) / Real.log 2 ≤
        ((Real.pi / 4 + 1 / 2) / (2 * Real.log 2 ^ 2)) * (q * Real.log q) := by
    have hcoeff_pos : 0 ≤ (Real.pi / 4 + 1 / 2) / (2 * Real.log 2 ^ 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hql_ge hcoeff_pos
    have hsimp :
        ((Real.pi / 4 + 1 / 2) / (2 * Real.log 2 ^ 2)) * (2 * Real.log 2) =
          (Real.pi / 4 + 1 / 2) / Real.log 2 := by
      have hne : Real.log 2 ≠ 0 := hlog2.ne'
      field_simp
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg hql_nonneg]
  have hlt := seriesLen_lt_pi_div_four_mul_log_add hq1
  dsimp only [C]
  linarith

/-- Asymptotic estimate `seriesLen q₀ = O(ln (q₀ ^ (π * q₀ / 4)))` as `q₀ → ∞`. -/
theorem isBigO_seriesLen_log_rpow :
    (fun q₀ : ℕ ↦ (seriesLen q₀ : ℝ)) =O[Filter.atTop]
      (fun q₀ : ℕ ↦ Real.log ((q₀ : ℝ) ^ (Real.pi * (q₀ : ℝ) / 4))) := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp isBigO_seriesLen_mul_log
  refine Asymptotics.IsBigO.of_bound (|c| * (4 / Real.pi)) ?_
  filter_upwards [hc, Filter.eventually_ge_atTop 2] with q₀ hbound hq₀
  have hq2 : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  set q : ℝ := (q₀ : ℝ)
  have hq_pos : 0 < q := by positivity
  have hlog_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrpow_log : Real.log (q ^ (Real.pi * q / 4)) = (Real.pi / 4) * (q * Real.log q) := by
    rw [Real.log_rpow hq_pos]; ring
  have hql_pos : 0 < q * Real.log q := mul_pos hq_pos hlog_pos
  have hrhs_pos : 0 < (Real.pi / 4) * (q * Real.log q) := by positivity
  rw [Real.norm_eq_abs (q * Real.log q), abs_of_pos hql_pos] at hbound
  rw [hrpow_log, Real.norm_eq_abs ((Real.pi / 4) * (q * Real.log q)), abs_of_pos hrhs_pos]
  have hc_le : c * (q * Real.log q) ≤ |c| * (q * Real.log q) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hql_pos.le
  have hcancel :
      |c| * (4 / Real.pi) * ((Real.pi / 4) * (q * Real.log q)) = |c| * (q * Real.log q) := by
    have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
    field_simp
  linarith

/-! ### Section 4.4: Decimal logarithm growth and Lehmer's measure bound -/

/-- Lehmer's measure `λ = ∑ k ∈ range (seriesLen q₀ + 1), 1 / lg (denomQ q₀ k)` of the signed
nearest-integer Machin-like formula generated from starting denominator `q₀`. -/
noncomputable def signedLehmerMeasure (q₀ : ℕ) : ℝ :=
  lehmerMeasure (seriesLen q₀) (denomQ q₀)

/-- Definitional unfolding of `signedLehmerMeasure`. -/
theorem signedLehmerMeasure_def (q₀ : ℕ) :
    signedLehmerMeasure q₀ = lehmerMeasure (seriesLen q₀) (denomQ q₀) := rfl

/-- For every starting denominator `q₀ > 1`, `signedLehmerMeasure q₀` is strictly positive. -/
theorem signedLehmerMeasure_pos {q₀ : ℕ} (hq₀ : 1 < q₀) : 0 < signedLehmerMeasure q₀ := by
  rw [signedLehmerMeasure_def]
  exact lehmerMeasure_pos fun _ hk ↦ one_lt_denomQ hq₀ hk

/-- Expansion `signedLehmerMeasure q₀ = 1 / lg q₀ + ∑ n ∈ Icc 1 (seriesLen q₀), 1 / lg q_n`
separating the starting term from the reducing tail. -/
theorem signedLehmerMeasure_eq_add_sum_Icc (q₀ : ℕ) :
    signedLehmerMeasure q₀ =
      1 / lg q₀ + ∑ n ∈ Finset.Icc 1 (seriesLen q₀), 1 / lg (denomQ q₀ n) := by
  rw [signedLehmerMeasure_def, lehmerMeasure_def,
    Finset.sum_range_eq_add_Ico _ (Nat.zero_lt_succ (seriesLen q₀)), denomQ_zero]
  rfl

/-- Initial base-10 logarithm `lg (denomQ q₀ 0) = lg q₀`. -/
theorem lg_denomQ_zero (q₀ : ℕ) : lg (denomQ q₀ 0) = lg q₀ := by
  rw [denomQ_zero]

/-- Second-term logarithmic lower bound `lg 2 + lg q₀ ≤ lg (denomQ q₀ 1)` for `q₀ > 1`. -/
theorem lg_two_add_lg_le_lg_denomQ_one {q₀ : ℕ} (hq₀ : 1 < q₀) :
    lg 2 + lg q₀ ≤ lg (denomQ q₀ 1) := by
  have hle : 2 * (q₀ : ℝ) ≤ (denomQ q₀ 1 : ℝ) := by exact_mod_cast two_mul_le_denomQ_one hq₀
  rw [← lg_mul (by norm_num) (by positivity)]
  exact lg_le_lg (by positivity) hle

/-- Strict logarithmic increase `lg q₀ < lg (denomQ q₀ 1)` from the starting term to the first
reducing term (`q₀ > 1`). -/
theorem lg_lt_lg_denomQ_one {q₀ : ℕ} (hq₀ : 1 < q₀) : lg q₀ < lg (denomQ q₀ 1) := by
  linarith [lg_pos (by norm_num : (1 : ℝ) < 2), lg_two_add_lg_le_lg_denomQ_one hq₀]

/-- Logarithmic doubling `2 ^ k * lg (denomQ q₀ n) < lg (denomQ q₀ (n + k))` across `k ≥ 1` steps
starting from any active index `n ≥ 1` (`n + k ≤ seriesLen q₀`, `q₀ > 1`). -/
theorem two_pow_mul_lg_denomQ_lt {q₀ n k : ℕ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n) (hk : 1 ≤ k)
    (hnk : n + k ≤ seriesLen q₀) :
    (2 : ℝ) ^ k * lg (denomQ q₀ n) < lg (denomQ q₀ (n + k)) := by
  induction k with
  | zero => omega
  | succ m ih =>
    have hstep_sq : denomQ q₀ (n + m) ^ 2 < denomQ q₀ (n + m + 1) :=
      denomQ_sq_lt_succ hq₀ (by omega) (by omega)
    have hqn_gt1 : 1 < denomQ q₀ (n + m) := one_lt_denomQ hq₀ (by omega)
    have hqn_pos : 0 < (denomQ q₀ (n + m) : ℝ) := by positivity
    have hstep_lg : 2 * lg (denomQ q₀ (n + m)) < lg (denomQ q₀ (n + (m + 1))) := by
      have hsq_real : ((denomQ q₀ (n + m) : ℝ) ^ 2) < (denomQ q₀ (n + (m + 1)) : ℝ) := by
        have hidx : n + (m + 1) = n + m + 1 := by omega
        rw [hidx]
        exact_mod_cast hstep_sq
      have hlg := lg_lt_lg (sq_pos_of_pos hqn_pos) hsq_real
      rwa [lg_pow hqn_pos 2, Nat.cast_ofNat] at hlg
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · simpa using hstep_lg
    · have hprev := ih hm_pos (by omega)
      calc
        (2 : ℝ) ^ (m + 1) * lg (denomQ q₀ n)
            = 2 * ((2 : ℝ) ^ m * lg (denomQ q₀ n)) := by rw [pow_succ']; ring
        _ < 2 * lg (denomQ q₀ (n + m)) := mul_lt_mul_of_pos_left hprev (by norm_num)
        _ < lg (denomQ q₀ (n + (m + 1))) := hstep_lg

/-- Exponential base-10 logarithm bound `2 ^ (n - 1) * lg q_1 < lg q_n` for all
`2 ≤ n ≤ seriesLen q₀` (`q₀ > 1`). -/
theorem two_pow_mul_lg_denomQ_one_lt_lg_denomQ {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn2 : 2 ≤ n)
    (hnN : n ≤ seriesLen q₀) :
    (2 : ℝ) ^ (n - 1) * lg (denomQ q₀ 1) < lg (denomQ q₀ n) := by
  have heq : 1 + (n - 1) = n := by omega
  have hlt := two_pow_mul_lg_denomQ_lt hq₀ le_rfl (by omega : 1 ≤ n - 1) (heq.symm ▸ hnN)
  rwa [heq] at hlt

/-- Exponential base-10 logarithm bound `2 ^ (n - 1) * lg q₀ < lg q_n` for all
`1 ≤ n ≤ seriesLen q₀` (`q₀ > 1`). -/
theorem two_pow_mul_lg_lt_lg_denomQ {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hnN : n ≤ seriesLen q₀) :
    (2 : ℝ) ^ (n - 1) * lg q₀ < lg (denomQ q₀ n) := by
  rcases eq_or_lt_of_le hn1 with rfl | hn_gt1
  · simpa using lg_lt_lg_denomQ_one hq₀
  · calc
      (2 : ℝ) ^ (n - 1) * lg q₀
          < (2 : ℝ) ^ (n - 1) * lg (denomQ q₀ 1) :=
            mul_lt_mul_of_pos_left (lg_lt_lg_denomQ_one hq₀) (by positivity)
      _ < lg (denomQ q₀ n) := two_pow_mul_lg_denomQ_one_lt_lg_denomQ hq₀ hn_gt1 hnN

private lemma sum_Icc_two_zpow_neg (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-(k : ℤ))) = 1 - (2 : ℝ) ^ (-(K : ℤ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 K), ih]
    have hexp : -(K : ℤ) = -((K + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [hexp, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring

/-- Geometric-sum upper bound
`signedLehmerMeasure q₀ < 1 / lg q₀ + (1 / lg q₀) * ∑ n ∈ Icc 1 (seriesLen q₀), 2 ^ (-n + 1)`
for every `q₀ > 1`. -/
theorem signedLehmerMeasure_lt_geom_sum {q₀ : ℕ} (hq₀ : 1 < q₀) :
    signedLehmerMeasure q₀ <
      1 / lg q₀ + (1 / lg q₀) * ∑ n ∈ Finset.Icc 1 (seriesLen q₀), (2 : ℝ) ^ (-(n : ℤ) + 1) := by
  rw [signedLehmerMeasure_eq_add_sum_Icc, Finset.mul_sum]
  have hlg_pos : 0 < lg q₀ := lg_pos (by exact_mod_cast hq₀)
  have hne : (Finset.Icc 1 (seriesLen q₀)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le_seriesLen hq₀⟩⟩
  have hsum_lt :
      (∑ n ∈ Finset.Icc 1 (seriesLen q₀), 1 / lg (denomQ q₀ n)) <
        ∑ n ∈ Finset.Icc 1 (seriesLen q₀), (1 / lg q₀) * (2 : ℝ) ^ (-(n : ℤ) + 1) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun n hn ↦ ?_
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hlg_lt := two_pow_mul_lg_lt_lg_denomQ hq₀ hn1 hnN
    have hdiv_lt :
        1 / lg (denomQ q₀ n) < 1 / ((2 : ℝ) ^ (n - 1) * lg q₀) :=
      one_div_lt_one_div_of_lt (mul_pos (by positivity) hlg_pos) hlg_lt
    have hzpow : (2 : ℝ) ^ (-(n : ℤ) + 1) = 1 / (2 : ℝ) ^ (n - 1) := by
      have hexp : -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hn1, Nat.cast_one]; ring
      rw [hexp, zpow_neg, zpow_natCast, one_div]
    have hrhs_eq :
        1 / ((2 : ℝ) ^ (n - 1) * lg q₀) = (1 / lg q₀) * (2 : ℝ) ^ (-(n : ℤ) + 1) := by
      rw [hzpow]; ring
    rwa [hrhs_eq] at hdiv_lt
  linarith

/-- Main complexity bound `signedLehmerMeasure q₀ < 3 / lg q₀` on Lehmer's measure of the signed
nearest-integer Machin-like formula for every starting denominator `q₀ > 1`. -/
theorem signedLehmerMeasure_lt_three_div_lg {q₀ : ℕ} (hq₀ : 1 < q₀) :
    signedLehmerMeasure q₀ < 3 / lg q₀ := by
  set N := seriesLen q₀
  have hlg_pos : 0 < lg q₀ := lg_pos (by exact_mod_cast hq₀)
  have hinv_pos : 0 < 1 / lg q₀ := one_div_pos.mpr hlg_pos
  have hgeom_eq :
      (∑ n ∈ Finset.Icc 1 N, (2 : ℝ) ^ (-(n : ℤ) + 1)) = 2 * (1 - (2 : ℝ) ^ (-(N : ℤ))) := by
    have hterm :
        ∀ n ∈ Finset.Icc 1 N, (2 : ℝ) ^ (-(n : ℤ) + 1) = 2 * (2 : ℝ) ^ (-(n : ℤ)) := fun n _ ↦ by
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_two_zpow_neg]
  have hgeom_lt : (∑ n ∈ Finset.Icc 1 N, (2 : ℝ) ^ (-(n : ℤ) + 1)) < 2 := by
    rw [hgeom_eq]
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(N : ℤ))]
  calc
    signedLehmerMeasure q₀
        < 1 / lg q₀ + (1 / lg q₀) * ∑ n ∈ Finset.Icc 1 N, (2 : ℝ) ^ (-(n : ℤ) + 1) :=
          signedLehmerMeasure_lt_geom_sum hq₀
    _ < 1 / lg q₀ + (1 / lg q₀) * 2 := by
          linarith [mul_lt_mul_of_pos_left hgeom_lt hinv_pos]
    _ = 3 / lg q₀ := by ring

/-- Lehmer's measure `signedLehmerMeasure q₀` can be made arbitrarily small by choosing any
sufficiently large starting denominator `q₀ ≥ Q > 1`. -/
theorem exists_signedLehmerMeasure_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, 1 < Q ∧ ∀ q₀ ≥ Q, signedLehmerMeasure q₀ < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
  have hQ1 : 1 < 10 ^ (k + 1) := by
    have h10 : 10 ^ 1 ≤ 10 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 1 k)
    omega
  refine ⟨10 ^ (k + 1), hQ1, fun q₀ hq₀ ↦ ?_⟩
  have hq1 : 1 < q₀ := hQ1.trans_le hq₀
  have hpow_le : ((10 : ℝ) ^ (k + 1)) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hlg_ge : ((k + 1 : ℕ) : ℝ) ≤ lg q₀ := by
    have hle := lg_le_lg (by positivity) hpow_le
    rwa [lg_pow (by norm_num) (k + 1), lg_ten, mul_one] at hle
  have hdiv_lt_lg : 3 / ε < lg q₀ := by
    have hk1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact (hk.trans hk1).trans_le hlg_ge
  have hlg_pos : 0 < lg q₀ := lg_pos (by exact_mod_cast hq1)
  have hthree_lt : 3 / lg q₀ < ε := by
    rw [div_lt_iff₀ hlg_pos]
    linarith [(div_lt_iff₀ hε).mp hdiv_lt_lg]
  exact (signedLehmerMeasure_lt_three_div_lg hq1).trans hthree_lt

/-- Lehmer's measure `signedLehmerMeasure q₀` converges to `0` as `q₀ → ∞`. -/
theorem tendsto_signedLehmerMeasure_zero :
    Filter.Tendsto signedLehmerMeasure Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q, hQ1, hQ⟩ := exists_signedLehmerMeasure_lt hε
  refine ⟨Q, fun q₀ hq₀ ↦ ?_⟩
  have hpos : 0 < signedLehmerMeasure q₀ := signedLehmerMeasure_pos (hQ1.trans_le hq₀)
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  exact hQ q₀ hq₀

/-! ### Section 5: Partial Lehmer's measure upper bound -/

private lemma sum_Icc_add_left (f : ℕ → ℝ) (n K : ℕ) :
    (∑ j ∈ Finset.Icc (n + 1) (n + K), f j) = ∑ k ∈ Finset.Icc 1 K, f (n + k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hidx : n + (K + 1) = (n + K) + 1 := by omega
    rw [hidx, Finset.sum_Icc_succ_top (by omega : n + 1 ≤ n + K + 1),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 K), ih, ← hidx]

/-- Exact decomposition of `signedLehmerMeasure q₀` into the partial Lehmer sum through index `n`
plus the trailing sum over `n + 1, …, seriesLen q₀` (`n ≤ seriesLen q₀`). -/
theorem signedLehmerMeasure_eq_partial_add_trailing {q₀ n : ℕ} (hnN : n ≤ seriesLen q₀) :
    signedLehmerMeasure q₀ =
      lehmerMeasure n (denomQ q₀) +
        ∑ j ∈ Finset.Icc (n + 1) (seriesLen q₀), 1 / lg (denomQ q₀ j) := by
  rw [signedLehmerMeasure_def, lehmerMeasure_def, lehmerMeasure_def,
    ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hnN)]
  rfl

/-- When the partial Machin-like formula includes at least two terms (`1 ≤ n < seriesLen q₀`,
`q₀ > 1`), the trailing Lehmer sum over `n + 1, …, seriesLen q₀` is strictly smaller than the last
included term `1 / lg (denomQ q₀ n)`. -/
theorem trailing_lehmer_sum_lt_last_term {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hnN : n < seriesLen q₀) :
    (∑ j ∈ Finset.Icc (n + 1) (seriesLen q₀), 1 / lg (denomQ q₀ j)) <
      1 / lg (denomQ q₀ n) := by
  set K := seriesLen q₀ - n
  have hK1 : 1 ≤ K := by omega
  have hnK : n + K = seriesLen q₀ := Nat.add_sub_of_le hnN.le
  rw [← hnK, sum_Icc_add_left]
  have hlg_pos : 0 < lg (denomQ q₀ n) := lg_pos (by exact_mod_cast one_lt_denomQ hq₀ hnN.le)
  have hinv_pos : 0 < 1 / lg (denomQ q₀ n) := one_div_pos.mpr hlg_pos
  have hne : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩⟩
  have hsum_lt :
      (∑ k ∈ Finset.Icc 1 K, 1 / lg (denomQ q₀ (n + k))) <
        ∑ k ∈ Finset.Icc 1 K, (1 / lg (denomQ q₀ n)) * (2 : ℝ) ^ (-(k : ℤ)) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun k hk ↦ ?_
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    have hnk_le : n + k ≤ seriesLen q₀ := by omega
    have hlg_lt := two_pow_mul_lg_denomQ_lt hq₀ hn1 hk1 hnk_le
    have hdiv_lt :
        1 / lg (denomQ q₀ (n + k)) < 1 / ((2 : ℝ) ^ k * lg (denomQ q₀ n)) :=
      one_div_lt_one_div_of_lt (mul_pos (by positivity) hlg_pos) hlg_lt
    have hrhs_eq :
        1 / ((2 : ℝ) ^ k * lg (denomQ q₀ n)) =
          (1 / lg (denomQ q₀ n)) * (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← one_div]; ring
    rwa [hrhs_eq] at hdiv_lt
  rw [← Finset.mul_sum, sum_Icc_two_zpow_neg] at hsum_lt
  have hgeom_lt : 1 - (2 : ℝ) ^ (-(K : ℤ)) < 1 := by
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(K : ℤ))]
  calc
    (∑ k ∈ Finset.Icc 1 K, 1 / lg (denomQ q₀ (n + k)))
        < (1 / lg (denomQ q₀ n)) * (1 - (2 : ℝ) ^ (-(K : ℤ))) := hsum_lt
    _ < (1 / lg (denomQ q₀ n)) * 1 := mul_lt_mul_of_pos_left hgeom_lt hinv_pos
    _ = 1 / lg (denomQ q₀ n) := mul_one _

/-- Doubling the last active term `1 / lg (denomQ q₀ n)` (`1 ≤ n ≤ seriesLen q₀`) in the partial
Lehmer sum `lehmerMeasure n (denomQ q₀)` provides a strict upper bound for the full Lehmer measure
`signedLehmerMeasure q₀` (`q₀ > 1`). -/
theorem signedLehmerMeasure_lt_partial_add_last {q₀ n : ℕ} (hq₀ : 1 < q₀) (hn1 : 1 ≤ n)
    (hnN : n ≤ seriesLen q₀) :
    signedLehmerMeasure q₀ < lehmerMeasure n (denomQ q₀) + 1 / lg (denomQ q₀ n) := by
  rw [signedLehmerMeasure_eq_partial_add_trailing hnN]
  rcases eq_or_lt_of_le hnN with heq | hn_lt
  · have hemp : Finset.Icc (n + 1) (seriesLen q₀) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, add_zero]
    have hlg_pos : 0 < lg (denomQ q₀ n) := lg_pos (by exact_mod_cast one_lt_denomQ hq₀ hnN)
    linarith [one_div_pos.mpr hlg_pos]
  · linarith [trailing_lehmer_sum_lt_last_term hq₀ hn1 hn_lt]

end Papers.arxiv_2403_09654
