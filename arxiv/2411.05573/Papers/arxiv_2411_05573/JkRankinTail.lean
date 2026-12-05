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

public import Papers.arxiv_2411_05573.Arithmetic
public import Papers.arxiv_2411_05573.LaurentCoeffs
public import Papers.arxiv_2411_05573.PartialSummation

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2411_05573.PerronAk

/-!
# Discrete `J_k` Sums, Single-`k` Asymptotics, and Unconditional Rankin Tail Bounds

This module bridges `betaFromCoeffs` and `betaCoeff`, defines `discreteJk`, `discreteJkFrom`,
and `mainAsymp`, establishes single-`k` asymptotics both conditionally on
`(hRH : RiemannHypothesis)` (`*_of_rh`, under standard Lean axioms) and unconditionally via
`RiemannZeta.riemannHypothesis` (using the registered megatheorem
`RiemannZeta.re_eq_half_of_eq_zero`), and proves unconditional Rankin bounds and the tail
bound above `cutoffK1 N X` supporting `Papers.arxiv_2411_05573.JkSumAsymp`.

## Main declarations

- `Papers.arxiv_2411_05573.betaFromCoeffs_laurentCoeff_eq_betaCoeff`: exact equality between
  `betaFromCoeffs k (laurentCoeff k) n` and `betaCoeff k n` for `1 ≤ k`.
- `Papers.arxiv_2411_05573.discreteJk`, `Papers.arxiv_2411_05573.discreteJkFrom`: the discrete
  sums `2 ^ k * ∑_{2 ≤ n ≤ ⌊X⌋₊} (a_k * d)(n) / (log n)^k` and lower-cutoff variants.
- `Papers.arxiv_2411_05573.discreteJk_asymp_atTop_of_rh`,
  `Papers.arxiv_2411_05573.discreteJk_asymp_atTop`,
  `Papers.arxiv_2411_05573.discreteJk_asymp_of_rh`,
  `Papers.arxiv_2411_05573.discreteJk_asymp`: asymptotic expansion of `discreteJk` for fixed
  `k ≥ 1` and `N : ℕ` (`*_of_rh` under standard Lean axioms; headlines via
  `RiemannZeta.riemannHypothesis`).
- `Papers.arxiv_2411_05573.partialSumAk_rankin_le`,
  `Papers.arxiv_2411_05573.partialSumAk_rankin_le_norm`,
  `Papers.arxiv_2411_05573.exists_partialSumAk_rankin_quant_le`,
  `Papers.arxiv_2411_05573.exists_discreteJkFrom_rankin_quant_le`: unconditional Rankin bounds.
- `Papers.arxiv_2411_05573.rankinConstA`, `Papers.arxiv_2411_05573.cutoffK1Param`,
  `Papers.arxiv_2411_05573.cutoffK1`,
  `Papers.arxiv_2411_05573.discreteJkFrom_rankin_tail_param_le`,
  `Papers.arxiv_2411_05573.discreteJkFrom_rankin_tail_le`: canonical `O_N(log log X)` cutoff and
  Rankin tail bound.
- `Papers.arxiv_2411_05573.mainAsymp`, `Papers.arxiv_2411_05573.mainAsympAtX`,
  `Papers.arxiv_2411_05573.mainAsymp_eq_atX`, `Papers.arxiv_2411_05573.isBigO_comp_div_two_pi`,
  `Papers.arxiv_2411_05573.one_lt_log_log_of_sixteen_le`,
  `Papers.arxiv_2411_05573.inv_four_pow_cutoffK1Param_le`,
  `Papers.arxiv_2411_05573.one_lt_log_of_four_le`,
  `Papers.arxiv_2411_05573.card_Icc_one_le_two_pow`,
  `Papers.arxiv_2411_05573.isLittleO_rpow_div_log_pow`,
  `Papers.arxiv_2411_05573.eventually_pow_cutoffK1Param_le_rpow`,
  `Papers.arxiv_2411_05573.sum_two_discreteJk_sub_discreteJkFrom_isBigO`.

## Source correspondence

- `main.tex`, Lemma, Lemma, and Equation.

## Formalization Notes

None.
-/

public section

open Asymptotics Complex Filter MeasureTheory Metric Set Topology
open PaperLib
open scoped ArithmeticFunction BigOperators Real

namespace Papers.arxiv_2411_05573

/-! ### 1. Exact bridge between `betaFromCoeffs` and `betaCoeff` -/

/-- For every `k ≥ 1` and `n : ℤ`, evaluating the parameterized partial-summation coefficient
`betaFromCoeffs k` at `laurentCoeff k` recovers `betaCoeff k n`. -/
theorem betaFromCoeffs_laurentCoeff_eq_betaCoeff {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    betaFromCoeffs k (laurentCoeff k) n = betaCoeff k n := by
  by_cases hn2 : n = -2
  · subst hn2
    rw [betaFromCoeffs_neg_two, betaCoeff_neg_two, laurentCoeff_zero, mul_one]
  · by_cases hn1 : n = -1
    · subst hn1
      rw [betaFromCoeffs_neg_one, betaCoeff_neg_one_eq_laurentCoeff hk]
    · by_cases hn0 : n = 0
      · subst hn0
        rw [betaFromCoeffs_zero, betaCoeff_zero]
      · by_cases hpos : 1 ≤ n
        · let m : ℕ := n.toNat
          have hm : 1 ≤ m := by omega
          have hnm : n = (m : ℤ) := by omega
          rw [hnm, betaFromCoeffs_natCast k (laurentCoeff k) hm, betaCoeff_pos hm]
        · rw [betaFromCoeffs_of_lt_neg_two k (laurentCoeff k) (by omega),
            betaCoeff_of_lt_neg_two (by omega)]

/-! ### 2. Discrete sums `discreteJk` and `discreteJkFrom`, and single-`k` asymptotic -/

/-- The discrete sum `2 ^ k * ∑_{2 ≤ n ≤ ⌊X⌋₊} (a_k * d)(n) / (log n) ^ k` representing the main
arithmetic contribution to `J_k`. -/
noncomputable def discreteJk (k : ℕ) (X : ℝ) : ℝ :=
  2 ^ k * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k

/-- Explicit defining formula for `discreteJk`. -/
theorem discreteJk_def (k : ℕ) (X : ℝ) :
    discreteJk k X =
      2 ^ k * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k := by
  rfl

@[simp]
theorem discreteJk_zero (X : ℝ) : discreteJk 0 X = 0 := by
  simp [discreteJk_def]

/-- `discreteJk k X` is nonnegative for all `k : ℕ` and `X : ℝ`. -/
theorem discreteJk_nonneg (k : ℕ) (X : ℝ) : 0 ≤ discreteJk k X := by
  rw [discreteJk_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦
    div_nonneg (aCoeff_mul_divisorCount_nonneg k n) (pow_nonneg (Real.log_natCast_nonneg n) k))

/-- If `X < 2`, then `discreteJk k X = 0`. -/
theorem discreteJk_eq_zero_of_lt_two {X : ℝ} (hX : X < 2) (k : ℕ) : discreteJk k X = 0 := by
  have hfl : ⌊X⌋₊ < 2 := by
    rcases lt_or_ge X 0 with hneg | hnn
    · rw [Nat.floor_of_nonpos hneg.le]; norm_num
    · exact (Nat.floor_lt hnn).mpr (by norm_cast)
  have hempty : Finset.Icc 2 ⌊X⌋₊ = ∅ := Finset.Icc_eq_empty (by omega)
  simp [discreteJk_def, hempty]

/-- Support bound for `discreteJk`: if `⌊X⌋₊ < 2 ^ k`, then `discreteJk k X = 0`. -/
theorem discreteJk_eq_zero_of_floor_lt_two_pow {k : ℕ} {X : ℝ} (hX : ⌊X⌋₊ < 2 ^ k) :
    discreteJk k X = 0 := by
  rw [discreteJk_def]
  suffices ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k = 0 by
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [aCoeff_mul_divisorCount_eq_zero_of_lt_two_pow ((Finset.mem_Icc.mp hn).2.trans_lt hX),
    zero_div]

/-- The lower-cutoff discrete sum
`2 ^ k * ∑_{max 1 ⌊M⌋₊ < n ≤ ⌊X⌋₊} (a_k * d)(n) / (log n) ^ k`. -/
noncomputable def discreteJkFrom (k : ℕ) (M X : ℝ) : ℝ :=
  2 ^ k * ∑ n ∈ Finset.Ioc (max 1 ⌊M⌋₊) ⌊X⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k

/-- Explicit defining formula for `discreteJkFrom`. -/
theorem discreteJkFrom_def (k : ℕ) (M X : ℝ) :
    discreteJkFrom k M X =
      2 ^ k *
        ∑ n ∈ Finset.Ioc (max 1 ⌊M⌋₊) ⌊X⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k := by
  rfl

@[simp]
theorem discreteJkFrom_zero (M X : ℝ) : discreteJkFrom 0 M X = 0 := by
  simp [discreteJkFrom_def]

/-- `discreteJkFrom k M X` is nonnegative for all `k : ℕ` and `M, X : ℝ`. -/
theorem discreteJkFrom_nonneg (k : ℕ) (M X : ℝ) : 0 ≤ discreteJkFrom k M X := by
  rw [discreteJkFrom_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦
    div_nonneg (aCoeff_mul_divisorCount_nonneg k n) (pow_nonneg (Real.log_natCast_nonneg n) k))

/-- Closed-interval form of `discreteJkFrom` when `1 ≤ M`: the lower summation limit is
`⌊M⌋₊ + 1`. -/
theorem discreteJkFrom_eq_sum_Icc (k : ℕ) {M : ℝ} (hM : 1 ≤ M) (X : ℝ) :
    discreteJkFrom k M X =
      2 ^ k * ∑ n ∈ Finset.Icc (⌊M⌋₊ + 1) ⌊X⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k := by
  have hmax : max 1 ⌊M⌋₊ = ⌊M⌋₊ := max_eq_right (Nat.le_floor (by exact_mod_cast hM))
  rw [discreteJkFrom_def, hmax, Finset.Icc_add_one_left_eq_Ioc]

/-- Support bound for `discreteJkFrom`: if `⌊X⌋₊ < 2 ^ k`, then `discreteJkFrom k M X = 0`. -/
theorem discreteJkFrom_eq_zero_of_floor_lt_two_pow {k : ℕ} {X : ℝ} (hX : ⌊X⌋₊ < 2 ^ k) (M : ℝ) :
    discreteJkFrom k M X = 0 := by
  rw [discreteJkFrom_def]
  suffices ∑ n ∈ Finset.Ioc (max 1 ⌊M⌋₊) ⌊X⌋₊,
      (aCoeff k * divisorCount) n / (Real.log n) ^ k = 0 by
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [aCoeff_mul_divisorCount_eq_zero_of_lt_two_pow ((Finset.mem_Ioc.mp hn).2.trans_lt hX),
    zero_div]

/-- `discreteJkFrom` is antitone in its lower cutoff `M`. -/
theorem discreteJkFrom_antitone_left (k : ℕ) {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) (X : ℝ) :
    discreteJkFrom k M₂ X ≤ discreteJkFrom k M₁ X := by
  rw [discreteJkFrom_def, discreteJkFrom_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦
    div_nonneg (aCoeff_mul_divisorCount_nonneg k n) (pow_nonneg (Real.log_natCast_nonneg n) k))
    (by positivity)
  exact Finset.Ioc_subset_Ioc_left (max_le_max_left 1 (Nat.floor_mono hM))

/-- `discreteJkFrom k M X` never exceeds the full discrete sum `discreteJk k X`. -/
theorem discreteJkFrom_le_discreteJk (k : ℕ) (M X : ℝ) :
    discreteJkFrom k M X ≤ discreteJk k X := by
  rw [discreteJkFrom_def, discreteJk_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦
    div_nonneg (aCoeff_mul_divisorCount_nonneg k n) (pow_nonneg (Real.log_natCast_nonneg n) k))
    (by positivity)
  intro n hn
  rw [Finset.mem_Ioc] at hn
  exact Finset.mem_Icc.mpr ⟨by omega, hn.2⟩

/-- Exact splitting of `discreteJk k X` at any lower cutoff `M ≤ X`. -/
theorem discreteJk_eq_add_discreteJkFrom (k : ℕ) {M X : ℝ} (hMX : M ≤ X) :
    discreteJk k X = discreteJk k M + discreteJkFrom k M X := by
  rcases lt_or_ge M 2 with hM2 | hM2
  · rw [discreteJk_eq_zero_of_lt_two hM2, zero_add, discreteJk_def, discreteJkFrom_def]
    have hfl : ⌊M⌋₊ ≤ 1 := by
      rcases lt_or_ge M 0 with hneg | hnn
      · rw [Nat.floor_of_nonpos hneg.le]; norm_num
      · exact Nat.lt_succ_iff.mp ((Nat.floor_lt hnn).mpr (by norm_cast))
    rw [max_eq_left hfl, ← Finset.Icc_add_one_left_eq_Ioc]
    rfl
  · have hflM2 : 2 ≤ ⌊M⌋₊ := Nat.le_floor hM2
    have hflMX : ⌊M⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hMX
    rw [discreteJk_def, discreteJk_def, discreteJkFrom_def, max_eq_right (by omega : 1 ≤ ⌊M⌋₊),
      ← mul_add, ← Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega)]
    congr 2
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega

/-- For all `k : ℕ` and `M, X : ℝ`, `0 ≤ discreteJk k X - discreteJkFrom k M X`. -/
theorem discreteJk_sub_discreteJkFrom_nonneg (k : ℕ) (M X : ℝ) :
    0 ≤ discreteJk k X - discreteJkFrom k M X :=
  sub_nonneg.mpr (discreteJkFrom_le_discreteJk k M X)

/-- For all `k : ℕ` and `M, X : ℝ`, `discreteJk k X - discreteJkFrom k M X ≤ discreteJk k M`. -/
theorem discreteJk_sub_discreteJkFrom_le (k : ℕ) (M X : ℝ) :
    discreteJk k X - discreteJkFrom k M X ≤ discreteJk k M := by
  rcases le_or_gt M X with hMX | hXM
  · rw [discreteJk_eq_add_discreteJkFrom k hMX, add_sub_cancel_right]
  · have hempty : Finset.Ioc (max 1 ⌊M⌋₊) ⌊X⌋₊ = ∅ := by
      refine Finset.Ioc_eq_empty ?_
      intro hlt
      have hfl : ⌊X⌋₊ ≤ ⌊M⌋₊ := Nat.floor_mono hXM.le
      omega
    have hzero : discreteJkFrom k M X = 0 := by simp [discreteJkFrom_def, hempty]
    rw [hzero, sub_zero, discreteJk_def, discreteJk_def]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_mono hXM.le)) fun n _ _ ↦
        div_nonneg (aCoeff_mul_divisorCount_nonneg k n) (pow_nonneg (Real.log_natCast_nonneg n) k))
      (by positivity)

lemma isBigO_comp_div_two_pi {f : ℝ → ℝ} (N : ℕ)
    (hf : f =O[atTop] fun X : ℝ ↦ X / (Real.log X) ^ (N + 1)) :
    (fun T : ℝ ↦ f (T / (2 * Real.pi))) =O[atTop]
      fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have htend : Tendsto (fun T : ℝ ↦ T / (2 * Real.pi)) atTop atTop :=
    tendsto_id.atTop_div_const h2pi
  refine (hf.comp_tendsto htend).trans ?_
  refine ((isBigO_refl (fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1))
    atTop).const_mul_left (2 * Real.pi)⁻¹).congr_left fun T ↦ ?_
  dsimp only [Function.comp_apply]
  ring

/-- Asymptotic expansion of `discreteJk k X` as `X → ∞` under `RiemannHypothesis`, for every
`k ≥ 1` and logarithmic truncation order `N : ℕ`. -/
theorem discreteJk_asymp_atTop_of_rh (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (fun X : ℝ ↦
      discreteJk k X -
        X * (betaCoeff k (-2) * (Real.log X) ^ 2 +
          betaCoeff k (-1) * Real.log X +
          betaCoeff k 0 +
          ∑ n ∈ Finset.Icc 1 N, betaCoeff k (n : ℤ) / (Real.log X) ^ n))
      =O[atTop] fun X : ℝ ↦ X / (Real.log X) ^ (N + 1) := by
  have hA := partialSumAk_asymp_sum_of_rh hRH hk (by norm_num : (0 : ℝ) < 1 / 4)
  simp only [partialSumAk_def, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num] at hA
  have hps := partial_summation_isBigO hk N (fun n ↦ (aCoeff k * divisorCount) n)
    (aCoeff k * divisorCount).map_zero (aCoeff_mul_divisorCount_apply_one k) (laurentCoeff k)
    (by norm_num : (3 / 4 : ℝ) < 1) hA
  refine hps.congr_left fun X ↦ ?_
  simp only [discreteJk_def, betaFromCoeffs_laurentCoeff_eq_betaCoeff hk]

/-- Asymptotic expansion of `discreteJk k X` as `X → ∞` via `RiemannZeta.riemannHypothesis`, for
every `k ≥ 1` and logarithmic truncation order `N : ℕ`. -/
theorem discreteJk_asymp_atTop {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (fun X : ℝ ↦
      discreteJk k X -
        X * (betaCoeff k (-2) * (Real.log X) ^ 2 +
          betaCoeff k (-1) * Real.log X +
          betaCoeff k 0 +
          ∑ n ∈ Finset.Icc 1 N, betaCoeff k (n : ℤ) / (Real.log X) ^ n))
      =O[atTop] fun X : ℝ ↦ X / (Real.log X) ^ (N + 1) :=
  discreteJk_asymp_atTop_of_rh RiemannZeta.riemannHypothesis hk N

/-- Asymptotic expansion of `discreteJk k (T / (2 * π))` as `T → ∞` under `RiemannHypothesis`
for every `k ≥ 1` and `N : ℕ`. -/
theorem discreteJk_asymp_of_rh (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (fun T : ℝ ↦
      discreteJk k (T / (2 * Real.pi)) -
        (T / (2 * Real.pi)) *
          (betaCoeff k (-2) * (Real.log (T / (2 * Real.pi))) ^ 2 +
            betaCoeff k (-1) * Real.log (T / (2 * Real.pi)) +
            betaCoeff k 0 +
            ∑ n ∈ Finset.Icc 1 N,
              betaCoeff k (n : ℤ) / (Real.log (T / (2 * Real.pi))) ^ n))
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) :=
  isBigO_comp_div_two_pi N (discreteJk_asymp_atTop_of_rh hRH hk N)

/-- Asymptotic expansion of `discreteJk k (T / (2 * π))` as `T → ∞` via
`RiemannZeta.riemannHypothesis` for every `k ≥ 1` and `N : ℕ`. -/
theorem discreteJk_asymp {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (fun T : ℝ ↦
      discreteJk k (T / (2 * Real.pi)) -
        (T / (2 * Real.pi)) *
          (betaCoeff k (-2) * (Real.log (T / (2 * Real.pi))) ^ 2 +
            betaCoeff k (-1) * Real.log (T / (2 * Real.pi)) +
            betaCoeff k 0 +
            ∑ n ∈ Finset.Icc 1 N,
              betaCoeff k (n : ℤ) / (Real.log (T / (2 * Real.pi))) ^ n))
      =O[atTop] fun T : ℝ ↦ T / (Real.log (T / (2 * Real.pi))) ^ (N + 1) :=
  discreteJk_asymp_of_rh RiemannZeta.riemannHypothesis hk N

/-! ### 3. Unconditional Rankin bounds and tail estimate -/

/-- Support bound for `partialSumAk`: if `⌊X⌋₊ < 2 ^ k`, then `partialSumAk k X = 0`. -/
theorem partialSumAk_eq_zero_of_floor_lt_two_pow {k : ℕ} {X : ℝ} (hX : ⌊X⌋₊ < 2 ^ k) :
    partialSumAk k X = 0 := by
  rw [partialSumAk_def]
  exact Finset.sum_eq_zero fun n hn ↦
    aCoeff_mul_divisorCount_eq_zero_of_lt_two_pow ((Finset.mem_Icc.mp hn).2.trans_lt hX)

/-- **Unconditional Rankin upper bound on `partialSumAk k X`**: for every `k ≥ 1`, `X ≥ 0`, and
`σ > 1`, `partialSumAk k X` is bounded by `X ^ σ` times the real part of
`(ζ'/ζ)'(σ) * (-ζ'/ζ(σ))^(k - 1) * ζ(σ)^2`. -/
theorem partialSumAk_rankin_le {k : ℕ} (hk : 1 ≤ k) {X σ : ℝ} (hX : 0 ≤ X) (hσ : 1 < σ) :
    partialSumAk k X ≤
      X ^ σ *
        (deriv (logDeriv riemannZeta) (σ : ℂ) *
          (-logDeriv riemannZeta (σ : ℂ)) ^ (k - 1) *
          riemannZeta (σ : ℂ) ^ 2).re := by
  have hσ_pos : 0 < σ := by linarith
  have hσ_re : 1 < (σ : ℂ).re := by simpa using hσ
  have hL_sum := LSeriesSummable_aCoeff_mul_divisorCount k hσ_re
  have hsum_real : Summable fun n : ℕ ↦ (aCoeff k * divisorCount) n / (n : ℝ) ^ σ := by
    refine hL_sum.norm.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.norm_real,
        Real.norm_of_nonneg (aCoeff_mul_divisorCount_nonneg k n), Complex.ofReal_re]
  have hre_eq :
      (deriv (logDeriv riemannZeta) (σ : ℂ) *
          (-logDeriv riemannZeta (σ : ℂ)) ^ (k - 1) *
          riemannZeta (σ : ℂ) ^ 2).re =
        ∑' n : ℕ, (aCoeff k * divisorCount) n / (n : ℝ) ^ σ := by
    rw [← LSeries_aCoeff_mul_divisorCount hk hσ_re]
    have hof : LSeries (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) (σ : ℂ) =
        ↑(∑' n : ℕ, (aCoeff k * divisorCount) n / (n : ℝ) ^ σ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,
          Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    rw [hof, Complex.ofReal_re]
  rw [hre_eq, partialSumAk_def]
  calc ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (aCoeff k * divisorCount) n
      ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          X ^ σ * ((aCoeff k * divisorCount) n / (n : ℝ) ^ σ) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rcases Finset.mem_Icc.mp hn with ⟨hn1, hnX⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hn_le_X : (n : ℝ) ≤ X := (Nat.cast_le.mpr hnX).trans (Nat.floor_le hX)
        have hrpow : (n : ℝ) ^ σ ≤ X ^ σ := Real.rpow_le_rpow hn_pos.le hn_le_X hσ_pos.le
        calc (aCoeff k * divisorCount) n
            = (n : ℝ) ^ σ * ((aCoeff k * divisorCount) n / (n : ℝ) ^ σ) := by
              field_simp [(Real.rpow_pos_of_pos hn_pos σ).ne']
          _ ≤ X ^ σ * ((aCoeff k * divisorCount) n / (n : ℝ) ^ σ) :=
              mul_le_mul_of_nonneg_right hrpow
                (div_nonneg (aCoeff_mul_divisorCount_nonneg k n) (Real.rpow_nonneg hn_pos.le σ))
    _ = X ^ σ * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (aCoeff k * divisorCount) n / (n : ℝ) ^ σ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ X ^ σ * ∑' n : ℕ, (aCoeff k * divisorCount) n / (n : ℝ) ^ σ :=
        mul_le_mul_of_nonneg_left
          (hsum_real.sum_le_tsum _ fun n _ ↦
            div_nonneg (aCoeff_mul_divisorCount_nonneg k n)
              (Real.rpow_nonneg (Nat.cast_nonneg n) σ))
          (Real.rpow_nonneg hX σ)

/-- Norm version of `partialSumAk_rankin_le`: for `k ≥ 1`, `X ≥ 0`, and `σ > 1`,
`partialSumAk k X ≤ X ^ σ * ‖(ζ'/ζ)'(σ) * (-ζ'/ζ(σ))^(k - 1) * ζ(σ)^2‖`. -/
theorem partialSumAk_rankin_le_norm {k : ℕ} (hk : 1 ≤ k) {X σ : ℝ} (hX : 0 ≤ X) (hσ : 1 < σ) :
    partialSumAk k X ≤
      X ^ σ *
        ‖deriv (logDeriv riemannZeta) (σ : ℂ) *
          (-logDeriv riemannZeta (σ : ℂ)) ^ (k - 1) *
          riemannZeta (σ : ℂ) ^ 2‖ :=
  (partialSumAk_rankin_le hk hX hσ).trans
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Real.rpow_nonneg hX σ))

private lemma riemannZeta₁_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) (him : s.im = 0) :
    riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp [riemannZeta₁_one]
  · have hre_gt : 1 < s.re := lt_of_le_of_ne hs fun h ↦ hs1 (Complex.ext h.symm him)
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre_gt
    have heq := riemannZeta_eq_inv_sub_mul hs1
    intro h0
    rw [h0, mul_zero] at heq
    exact hζ heq

private lemma exists_norm_zeta_prod_one_add_le :
    ∃ C_base M_step : ℝ, 1 ≤ C_base ∧ 1 ≤ M_step ∧
      ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → η ≤ 4 →
        ‖deriv (logDeriv riemannZeta) ((1 + η : ℝ) : ℂ) *
          (-logDeriv riemannZeta ((1 + η : ℝ) : ℂ)) ^ (k - 1) *
          riemannZeta ((1 + η : ℝ) : ℂ) ^ 2‖ ≤
          C_base * M_step ^ (k - 1) / η ^ (k + 3) := by
  let K : Set ℂ := (fun η : ℝ ↦ (1 : ℂ) + (η : ℂ)) '' Icc (0 : ℝ) 4
  have hK_comp : IsCompact K :=
    isCompact_Icc.image (continuous_const.add Complex.continuous_ofReal)
  have hK_open_avoid : IsOpen {s : ℂ | s ≠ 0 ∧ riemannZeta₁ s ≠ 0} :=
    (isOpen_ne (x := (0 : ℂ))).inter
      (isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const)
  have hK_sub : K ⊆ {s : ℂ | s ≠ 0 ∧ riemannZeta₁ s ≠ 0} := by
    rintro s ⟨η, hη, rfl⟩
    refine ⟨fun h0 ↦ ?_, riemannZeta₁_ne_zero_of_one_le_re (by simp; linarith [hη.1]) (by simp)⟩
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, ofReal_re, zero_re] at hre
    linarith [hη.1]
  obtain ⟨ε, hε, hU_sub⟩ := hK_comp.exists_thickening_subset_open hK_open_avoid hK_sub
  set U : Set ℂ := Metric.thickening ε K
  have hU_open : IsOpen U := Metric.isOpen_thickening
  have hKU : K ⊆ U := Metric.self_subset_thickening hε K
  have h0U : ∀ s ∈ U, s ≠ 0 := fun s hs ↦ (hU_sub hs).1
  have hζU : ∀ s ∈ U, riemannZeta₁ s ≠ 0 := fun s hs ↦ (hU_sub hs).2
  have hreg1_cont : ContinuousOn (fun s : ℂ ↦ s * regIntegrand 1 s) K :=
    (continuousOn_id.mul (differentiableOn_regIntegrand hU_open h0U hζU 1).continuousOn).mono hKU
  have hstep_cont : ContinuousOn (fun s : ℂ ↦ 1 - (s - 1) * logDeriv riemannZeta₁ s) K := by
    have hld : ContinuousOn (logDeriv riemannZeta₁) K := fun s hs ↦ by
      simpa [logDeriv] using (differentiable_riemannZeta₁.deriv.continuous.continuousAt.div
        differentiable_riemannZeta₁.continuous.continuousAt (hζU s (hKU hs))).continuousWithinAt
    exact continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).mul hld)
  obtain ⟨C₁, hC₁⟩ := hK_comp.exists_bound_of_continuousOn hreg1_cont
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn hstep_cont
  refine ⟨max C₁ 1, max M₁ 1, le_max_right _ _, le_max_right _ _, fun k hk η hη0 hη4 ↦ ?_⟩
  set s : ℂ := ((1 + η : ℝ) : ℂ)
  have hs_mem : s ∈ K := ⟨η, ⟨hη0.le, hη4⟩, by simp [s]⟩
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
    linarith
  have hs0 : s ≠ 0 := h0U s (hKU hs_mem)
  have hs_sub : s - 1 = (η : ℂ) := by simp [s]
  have hreg_split : s * regIntegrand k s =
      (s * regIntegrand 1 s) * (1 - (s - 1) * logDeriv riemannZeta₁ s) ^ (k - 1) := by
    rw [regIntegrand_def, regIntegrand_def]
    simp only [Nat.sub_self, pow_zero, mul_one]
    field_simp [hs0]
  have hreg_li := regIntegrand_eq_mul_laurentIntegrand_of_ne hk hs1 (hζU s (hKU hs_mem))
  have hprod_eq : s * regIntegrand k s =
      (η : ℂ) ^ (k + 3) *
        (deriv (logDeriv riemannZeta) s * (-logDeriv riemannZeta s) ^ (k - 1) *
          riemannZeta s ^ 2) := by
    rw [hreg_li, laurentIntegrand_def, hs_sub]
    field_simp [hs0]
  have hnorm_prod :
      η ^ (k + 3) *
        ‖deriv (logDeriv riemannZeta) s * (-logDeriv riemannZeta s) ^ (k - 1) *
          riemannZeta s ^ 2‖ ≤
      max C₁ 1 * (max M₁ 1) ^ (k - 1) := by
    have hη_norm : ‖(η : ℂ) ^ (k + 3)‖ = η ^ (k + 3) := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hη0.le]
    rw [← hη_norm, ← norm_mul, ← hprod_eq, hreg_split, norm_mul, norm_pow]
    exact mul_le_mul ((hC₁ s hs_mem).trans (le_max_left _ _))
      (pow_le_pow_left₀ (norm_nonneg _) ((hM₁ s hs_mem).trans (le_max_left _ _)) _)
      (pow_nonneg (norm_nonneg _) _) (le_trans zero_le_one (le_max_right _ _))
  rwa [le_div_iff₀ (pow_pos hη0 (k + 3)), mul_comm]

/-- **Quantitative unconditional Rankin bound on `partialSumAk k X`**: there exist absolute
constants `C₀, A₀ > 0` such that for all `k ≥ 1` and all `X ≥ 2`,
`partialSumAk k X ≤ C₀ * X * (Real.log X) ^ 3 * (A₀ * Real.log X / (k + 3)) ^ k`. -/
theorem exists_partialSumAk_rankin_quant_le :
    ∃ C₀ A₀ : ℝ, 0 < C₀ ∧ 0 < A₀ ∧
      ∀ k : ℕ, 1 ≤ k → ∀ X : ℝ, 2 ≤ X →
        partialSumAk k X ≤
          C₀ * X * (Real.log X) ^ 3 * (A₀ * Real.log X / ((k : ℝ) + 3)) ^ k := by
  obtain ⟨C_base, M_step, hC_base, hM_step, hzeta_bd⟩ := exists_norm_zeta_prod_one_add_le
  set C₀ : ℝ := 8 * Real.exp (3 / 2) * C_base
  set A₀ : ℝ := 2 * Real.exp (1 / 2) * M_step
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  refine ⟨C₀, A₀, hC₀, hA₀, fun k hk X hX ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  by_cases hsupp : ⌊X⌋₊ < 2 ^ k
  · rw [partialSumAk_eq_zero_of_floor_lt_two_pow hsupp]
    positivity
  · push Not at hsupp
    set η : ℝ := ((k : ℝ) + 3) / (2 * Real.log X)
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hη_le4 : η ≤ 4 := by
      have h2k_le : (2 : ℝ) ^ k ≤ X :=
        (by exact_mod_cast hsupp : (2 : ℝ) ^ k ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le hX_pos.le)
      have hk_log : (k : ℝ) * Real.log 2 ≤ Real.log X := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) h2k_le
      have hlog2_le : Real.log 2 ≤ Real.log X := Real.log_le_log zero_lt_two hX
      have hsum_log : ((k : ℝ) + 3) * Real.log 2 ≤ 4 * Real.log X := by linarith
      have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
        Real.log_two_gt_d9
      have hhalf : ((k : ℝ) + 3) * (1 / 2) ≤ 4 * Real.log X :=
        (mul_le_mul_of_nonneg_left hlog2_half.le (by positivity)).trans hsum_log
      dsimp [η]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hrankin := partialSumAk_rankin_le_norm hk hX_pos.le (σ := 1 + η) (by linarith)
    have hX_pow : X ^ (1 + η) = X * Real.exp (3 / 2) * (Real.exp (1 / 2)) ^ k := by
      have hηlog : Real.log X * η = 3 / 2 + (k : ℝ) * (1 / 2) := by
        dsimp [η]
        field_simp [hlogX_pos.ne']
        ring
      rw [Real.rpow_add hX_pos, Real.rpow_one, Real.rpow_def_of_pos hX_pos, hηlog,
        Real.exp_add, ← Real.exp_nat_mul]
      ring_nf
    have hinv_η :
        (η ^ (k + 3))⁻¹ ≤ 8 * (Real.log X) ^ 3 * (2 * Real.log X / ((k : ℝ) + 3)) ^ k := by
      have hη_inv : η⁻¹ = 2 * Real.log X / ((k : ℝ) + 3) := by dsimp [η]; rw [inv_div]
      have hk3_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 3) ^ 3 := one_le_pow₀ (by linarith)
      have hcube : (2 * Real.log X / ((k : ℝ) + 3)) ^ 3 ≤ 8 * (Real.log X) ^ 3 := by
        rw [div_pow]
        calc (2 * Real.log X) ^ 3 / ((k : ℝ) + 3) ^ 3
            ≤ (2 * Real.log X) ^ 3 / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hk3_ge1
          _ = 8 * (Real.log X) ^ 3 := by ring
      rw [← inv_pow, hη_inv, pow_add _ k 3, mul_comm _ (_ ^ 3)]
      exact mul_le_mul_of_nonneg_right hcube (by positivity)
    have hM_le : M_step ^ (k - 1) ≤ M_step ^ k := pow_le_pow_right₀ hM_step (Nat.sub_le k 1)
    calc partialSumAk k X
        ≤ X ^ (1 + η) * (C_base * M_step ^ (k - 1) / η ^ (k + 3)) :=
          hrankin.trans (mul_le_mul_of_nonneg_left (hzeta_bd k hk η hη_pos hη_le4)
            (Real.rpow_nonneg hX_pos.le _))
      _ = X * Real.exp (3 / 2) * (Real.exp (1 / 2)) ^ k * C_base * M_step ^ (k - 1) *
            (η ^ (k + 3))⁻¹ := by rw [hX_pow, div_eq_mul_inv]; ring
      _ ≤ X * Real.exp (3 / 2) * (Real.exp (1 / 2)) ^ k * C_base * M_step ^ k *
            (8 * (Real.log X) ^ 3 * (2 * Real.log X / ((k : ℝ) + 3)) ^ k) := by gcongr
      _ = C₀ * X * (Real.log X) ^ 3 * (A₀ * Real.log X / ((k : ℝ) + 3)) ^ k := by
          dsimp [C₀, A₀]
          rw [show 2 * Real.exp (1 / 2) * M_step * Real.log X / ((k : ℝ) + 3) =
              Real.exp (1 / 2) * M_step * (2 * Real.log X / ((k : ℝ) + 3)) by ring,
            mul_pow, mul_pow]
          ring

/-- Pointwise comparison between `discreteJkFrom k M X` and `partialSumAk k X` whenever
`X ^ δ ≤ M` (`0 < δ`, `1 < X`). -/
theorem discreteJkFrom_le_div_log_pow_mul_partialSumAk (k : ℕ) {δ M X : ℝ}
    (hδ : 0 < δ) (hX : 1 < X) (hM : X ^ δ ≤ M) :
    discreteJkFrom k M X ≤ (2 / δ) ^ k / (Real.log X) ^ k * partialSumAk k X := by
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX
  have hX_pos : 0 < X := zero_lt_one.trans hX
  rw [discreteJkFrom_def, partialSumAk_def]
  have hterm :
      ∑ n ∈ Finset.Ioc (max 1 ⌊M⌋₊) ⌊X⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k ≤
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (aCoeff k * divisorCount) n / (δ * Real.log X) ^ k := by
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩) fun n _ _ ↦
          div_nonneg (aCoeff_mul_divisorCount_nonneg k n) (by positivity))
    have hgt : ⌊M⌋₊ < n := (le_max_right 1 ⌊M⌋₊).trans_lt (Finset.mem_Ioc.mp hn).1
    have hMn : M < (n : ℝ) :=
      (Nat.lt_floor_add_one M).trans_le (by exact_mod_cast (Nat.succ_le_of_lt hgt))
    have hXn : X ^ δ ≤ (n : ℝ) := hM.trans hMn.le
    have hlog_le : δ * Real.log X ≤ Real.log n := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hX_pos δ) hXn
      rwa [Real.log_rpow hX_pos] at h
    exact div_le_div_of_nonneg_left (aCoeff_mul_divisorCount_nonneg k n)
      (pow_pos (mul_pos hδ hlogX_pos) k) (pow_le_pow_left₀ (by positivity) hlog_le k)
  calc 2 ^ k * ∑ n ∈ Finset.Ioc (max 1 ⌊M⌋₊) ⌊X⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k
      ≤ 2 ^ k * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          (aCoeff k * divisorCount) n / (δ * Real.log X) ^ k :=
        mul_le_mul_of_nonneg_left hterm (by positivity)
    _ = (2 / δ) ^ k / (Real.log X) ^ k * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (aCoeff k * divisorCount) n := by
        rw [← Finset.sum_div, div_pow, mul_pow]
        field_simp [hδ.ne', hlogX_pos.ne']

/-- **Quantitative unconditional Rankin bound on `discreteJkFrom k (X ^ (1 / 4)) X`**: there exist
absolute constants `C₁, A₁ > 0` such that for all `k ≥ 1` and all `X ≥ 2`,
`discreteJkFrom k (X ^ (1 / 4)) X ≤ C₁ * X * (Real.log X) ^ 3 * (A₁ / (k + 3)) ^ k`. -/
theorem exists_discreteJkFrom_rankin_quant_le :
    ∃ A₁ > 0, ∃ C₁ > 0,
      ∀ k : ℕ, 1 ≤ k → ∀ X : ℝ, 2 ≤ X →
        discreteJkFrom k (X ^ (1 / 4 : ℝ)) X ≤
          C₁ * X * (Real.log X) ^ 3 * (A₁ / ((k : ℝ) + 3)) ^ k := by
  obtain ⟨C₀, A₀, hC₀, hA₀, hAk⟩ := exists_partialSumAk_rankin_quant_le
  refine ⟨8 * A₀, by positivity, C₀, hC₀, fun k hk X hX ↦ ?_⟩
  have hX1 : 1 < X := lt_of_lt_of_le one_lt_two hX
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  have hstep1 := discreteJkFrom_le_div_log_pow_mul_partialSumAk k (δ := 1 / 4)
    (by norm_num) hX1 le_rfl
  calc discreteJkFrom k (X ^ (1 / 4 : ℝ)) X
      ≤ (2 / (1 / 4 : ℝ)) ^ k / (Real.log X) ^ k *
          (C₀ * X * (Real.log X) ^ 3 * (A₀ * Real.log X / ((k : ℝ) + 3)) ^ k) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (hAk k hk X hX) (by positivity))
    _ = C₀ * X * (Real.log X) ^ 3 *
          (((8 : ℝ) / Real.log X) ^ k * (A₀ * Real.log X / ((k : ℝ) + 3)) ^ k) := by
        rw [show (2 / (1 / 4 : ℝ)) = 8 by norm_num, ← div_pow]; ring
    _ = C₀ * X * (Real.log X) ^ 3 * ((8 * A₀) / ((k : ℝ) + 3)) ^ k := by
        rw [← mul_pow]
        congr 2
        field_simp [hlogX_pos.ne']

/-- Canonical unconditional Rankin base constant `A₁ > 0` for `discreteJkFrom k (X ^ (1 / 4)) X`. -/
noncomputable def rankinConstA : ℝ :=
  Classical.choose exists_discreteJkFrom_rankin_quant_le

/-- The canonical Rankin base constant `rankinConstA` is strictly positive. -/
theorem rankinConstA_pos : 0 < rankinConstA :=
  (Classical.choose_spec exists_discreteJkFrom_rankin_quant_le).1

/-- Specification of `rankinConstA`: there exists `C₁ > 0` such that
`discreteJkFrom k (X ^ (1 / 4)) X ≤ C₁ * X * (Real.log X) ^ 3 * (rankinConstA / (k + 3)) ^ k`
for all `k ≥ 1` and `X ≥ 2`. -/
theorem exists_discreteJkFrom_rankin_le_rankinConstA :
    ∃ C₁ > 0, ∀ k : ℕ, 1 ≤ k → ∀ X : ℝ, 2 ≤ X →
      discreteJkFrom k (X ^ (1 / 4 : ℝ)) X ≤
        C₁ * X * (Real.log X) ^ 3 * (rankinConstA / ((k : ℝ) + 3)) ^ k :=
  (Classical.choose_spec exists_discreteJkFrom_rankin_quant_le).2

/-- Parameterized summation cutoff `⌈max (4 * A) ((N + 6) * log (log X))⌉₊` separating the
Perron–partial-summation main range `1 ≤ k ≤ K₁` from the unconditional Rankin tail `k > K₁`. -/
noncomputable def cutoffK1Param (A : ℝ) (N : ℕ) (X : ℝ) : ℕ :=
  ⌈max (4 * A) (((N : ℝ) + 6) * Real.log (Real.log X))⌉₊

/-- Explicit defining formula for `cutoffK1Param`. -/
theorem cutoffK1Param_def (A : ℝ) (N : ℕ) (X : ℝ) :
    cutoffK1Param A N X = ⌈max (4 * A) (((N : ℝ) + 6) * Real.log (Real.log X))⌉₊ := by
  rfl

/-- Canonical summation cutoff `cutoffK1 N X = cutoffK1Param rankinConstA N X` of order
`O_N(log log X)`. -/
noncomputable def cutoffK1 (N : ℕ) (X : ℝ) : ℕ :=
  cutoffK1Param rankinConstA N X

/-- Explicit defining formula for `cutoffK1`. -/
theorem cutoffK1_def (N : ℕ) (X : ℝ) :
    cutoffK1 N X = cutoffK1Param rankinConstA N X := by
  rfl

/-- For `A > 0`, `1 ≤ cutoffK1Param A N X` for all `N` and `X`. -/
theorem one_le_cutoffK1Param {A : ℝ} (hA : 0 < A) (N : ℕ) (X : ℝ) :
    1 ≤ cutoffK1Param A N X :=
  Nat.one_le_iff_ne_zero.mpr <| Nat.ceil_pos.mpr
    (lt_of_lt_of_le (by positivity : 0 < 4 * A) (le_max_left _ _)) |>.ne'

/-- `1 ≤ cutoffK1 N X` for all `N` and `X`. -/
theorem one_le_cutoffK1 (N : ℕ) (X : ℝ) : 1 ≤ cutoffK1 N X :=
  one_le_cutoffK1Param rankinConstA_pos N X

theorem four_mul_le_cutoffK1Param (A : ℝ) (N : ℕ) (X : ℝ) :
    4 * A ≤ (cutoffK1Param A N X : ℝ) :=
  (le_max_left _ _).trans (Nat.le_ceil _)

theorem log_log_mul_le_cutoffK1Param (A : ℝ) (N : ℕ) (X : ℝ) :
    ((N : ℝ) + 6) * Real.log (Real.log X) ≤ (cutoffK1Param A N X : ℝ) :=
  (le_max_right _ _).trans (Nat.le_ceil _)

lemma one_lt_log_log_of_sixteen_le {X : ℝ} (hX : 16 ≤ X) :
    1 < Real.log (Real.log X) := by
  have h16 : 4 * Real.log 2 ≤ Real.log X := by
    have hpow : (2 : ℝ) ^ (4 : ℕ) ≤ X := by norm_num; linarith
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have he_lt : Real.exp 1 < Real.log X := by
    linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he_lt

/-- For `A ≥ 0` and `X ≥ 16`, `cutoffK1Param A N X ≤ (max (4 * A) (N + 6) + 1) * log (log X)`. -/
theorem cutoffK1Param_le_mul_log_log {A : ℝ} (hA : 0 ≤ A) (N : ℕ) {X : ℝ} (hX : 16 ≤ X) :
    (cutoffK1Param A N X : ℝ) ≤
      (max (4 * A) ((N : ℝ) + 6) + 1) * Real.log (Real.log X) := by
  have hll : 1 < Real.log (Real.log X) := one_lt_log_log_of_sixteen_le hX
  set M : ℝ := max (4 * A) (((N : ℝ) + 6) * Real.log (Real.log X))
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hceil : (⌈M⌉₊ : ℝ) ≤ M + 1 := (Nat.ceil_lt_add_one hM_nn).le
  have hM_le : M ≤ max (4 * A) ((N : ℝ) + 6) * Real.log (Real.log X) := by
    refine max_le ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    calc 4 * A ≤ 4 * A * Real.log (Real.log X) := le_mul_of_one_le_right (by positivity) hll.le
      _ ≤ max (4 * A) ((N : ℝ) + 6) * Real.log (Real.log X) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  rw [cutoffK1Param_def]
  calc (⌈M⌉₊ : ℝ) ≤ M + 1 := hceil
    _ ≤ max (4 * A) ((N : ℝ) + 6) * Real.log (Real.log X) + Real.log (Real.log X) := by linarith
    _ = (max (4 * A) ((N : ℝ) + 6) + 1) * Real.log (Real.log X) := by ring

lemma inv_four_pow_cutoffK1Param_le (A : ℝ) (N : ℕ) {X : ℝ} (hX : 4 ≤ X) :
    (1 / 4 : ℝ) ^ cutoffK1Param A N X ≤ 1 / (Real.log X) ^ (N + 6) := by
  have hlogX_gt1 : 1 < Real.log X := by
    have he : Real.exp 1 < X :=
      lt_of_lt_of_le (Real.exp_one_lt_d9.trans_le (by norm_num : (2.7182818286 : ℝ) ≤ 4)) hX
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
  have hlogX_pos : 0 < Real.log X := zero_lt_one.trans hlogX_gt1
  set K₁ : ℕ := cutoffK1Param A N X
  have hquarter_le : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1)
      (le_of_lt (Real.exp_one_lt_d9.trans_le (by norm_num : (2.7182818286 : ℝ) ≤ 4)))
  have hK₁_ge : ((N : ℝ) + 6) * Real.log (Real.log X) ≤ (K₁ : ℝ) :=
    log_log_mul_le_cutoffK1Param A N X
  calc (1 / 4 : ℝ) ^ K₁
      ≤ (Real.exp (-1)) ^ K₁ := pow_le_pow_left₀ (by norm_num) hquarter_le K₁
    _ = Real.exp (-(K₁ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(((N : ℝ) + 6) * Real.log (Real.log X))) :=
        Real.exp_le_exp.mpr (neg_le_neg hK₁_ge)
    _ = (Real.log X) ^ (-((N : ℝ) + 6)) := by
        rw [Real.rpow_def_of_pos hlogX_pos]; ring_nf
    _ = 1 / (Real.log X) ^ (N + 6) := by
        rw [Real.rpow_neg hlogX_pos.le, ← Nat.cast_ofNat (n := 6), ← Nat.cast_add,
          Real.rpow_natCast, one_div]

/-- **Parameterized unconditional Rankin tail bound**: for every `A ≥ rankinConstA`, there exists
a constant `C₂ > 0` such that for all `N, K₂ : ℕ` and all `X ≥ 4`,
`∑ k ∈ Finset.Ioc (cutoffK1Param A N X) K₂, 2 * discreteJkFrom k (X ^ (1 / 4)) X ≤
  C₂ * X / (Real.log X) ^ (N + 1)`. -/
theorem discreteJkFrom_rankin_tail_param_le {A : ℝ} (hA : rankinConstA ≤ A) :
    ∃ C₂ > 0, ∀ (N K₂ : ℕ) {X : ℝ}, 4 ≤ X →
      ∑ k ∈ Finset.Ioc (cutoffK1Param A N X) K₂,
        2 * discreteJkFrom k (X ^ (1 / 4 : ℝ)) X ≤
      C₂ * X / (Real.log X) ^ (N + 1) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_discreteJkFrom_rankin_le_rankinConstA
  refine ⟨4 * C₁, by positivity, fun N K₂ {X} hX ↦ ?_⟩
  have hX2 : 2 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_gt1 : 1 < Real.log X := by
    have he : Real.exp 1 < X :=
      lt_of_lt_of_le (Real.exp_one_lt_d9.trans_le (by norm_num : (2.7182818286 : ℝ) ≤ 4)) hX
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
  have hlogX_pos : 0 < Real.log X := zero_lt_one.trans hlogX_gt1
  set K₁ : ℕ := cutoffK1Param A N X
  have h4A : 4 * rankinConstA ≤ (K₁ : ℝ) :=
    (mul_le_mul_of_nonneg_left hA (by norm_num)).trans (four_mul_le_cutoffK1Param A N X)
  have hgeom : HasSum (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) ((1 - (1 / 4 : ℝ))⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_quarter : ∑ k ∈ Finset.Ioc K₁ K₂, (1 / 4 : ℝ) ^ k ≤ 2 * (1 / 4 : ℝ) ^ K₁ := by
    have hbij :
        ∑ k ∈ Finset.Ioc K₁ K₂, (1 / 4 : ℝ) ^ k =
          (1 / 4 : ℝ) ^ K₁ * ∑ m ∈ Finset.Icc 1 (K₂ - K₁), (1 / 4 : ℝ) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - K₁)
        (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Ioc] at hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Ioc] at hk₁ hk₂; omega)
        (fun m hm ↦ ⟨K₁ + m, Finset.mem_Ioc.mpr (by rw [Finset.mem_Icc] at hm; omega), by omega⟩)
        fun k hk ↦ ?_
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Ioc.mp hk).1.le]
    have htsum : ∑ m ∈ Finset.Icc 1 (K₂ - K₁), (1 / 4 : ℝ) ^ m ≤ 2 :=
      (hgeom.summable.sum_le_tsum _ fun _ _ ↦ by positivity).trans
        (by rw [hgeom.tsum_eq]; norm_num)
    rw [hbij]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) K₁]
  have hterm_le :
      ∑ k ∈ Finset.Ioc K₁ K₂, 2 * discreteJkFrom k (X ^ (1 / 4 : ℝ)) X ≤
        2 * C₁ * X * (Real.log X) ^ 3 * ∑ k ∈ Finset.Ioc K₁ K₂, (1 / 4 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_gt : K₁ < k := (Finset.mem_Ioc.mp hk).1
    have hk1 : 1 ≤ k := by omega
    have hratio : rankinConstA / ((k : ℝ) + 3) ≤ 1 / 4 := by
      have hk_real : (K₁ : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk_gt
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc 2 * discreteJkFrom k (X ^ (1 / 4 : ℝ)) X
        ≤ 2 * (C₁ * X * (Real.log X) ^ 3 * (rankinConstA / ((k : ℝ) + 3)) ^ k) :=
          mul_le_mul_of_nonneg_left (hbd k hk1 X hX2) zero_le_two
      _ = 2 * C₁ * X * (Real.log X) ^ 3 * (rankinConstA / ((k : ℝ) + 3)) ^ k := by ring
      _ ≤ 2 * C₁ * X * (Real.log X) ^ 3 * (1 / 4 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (div_nonneg rankinConstA_pos.le (by positivity)) hratio k)
            (by positivity)
  have hlog_cancel :
      (Real.log X) ^ 3 * (1 / (Real.log X) ^ (N + 6)) ≤ 1 / (Real.log X) ^ (N + 1) := by
    have hpow_le : (Real.log X) ^ (N + 1) * (Real.log X) ^ 3 ≤ (Real.log X) ^ (N + 6) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hlogX_gt1.le (by omega)
    rw [mul_one_div, div_le_div_iff₀ (pow_pos hlogX_pos (N + 6)) (pow_pos hlogX_pos (N + 1)),
      one_mul, mul_comm]
    exact hpow_le
  calc ∑ k ∈ Finset.Ioc K₁ K₂, 2 * discreteJkFrom k (X ^ (1 / 4 : ℝ)) X
      ≤ 2 * C₁ * X * (Real.log X) ^ 3 * (2 * (1 / 4 : ℝ) ^ K₁) :=
        hterm_le.trans (mul_le_mul_of_nonneg_left hsum_quarter (by positivity))
    _ = 4 * C₁ * X * ((Real.log X) ^ 3 * (1 / 4 : ℝ) ^ K₁) := by ring
    _ ≤ 4 * C₁ * X * ((Real.log X) ^ 3 * (1 / (Real.log X) ^ (N + 6))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (inv_four_pow_cutoffK1Param_le A N hX) (by positivity))
          (by positivity)
    _ ≤ 4 * C₁ * X * (1 / (Real.log X) ^ (N + 1)) :=
        mul_le_mul_of_nonneg_left hlog_cancel (by positivity)
    _ = 4 * C₁ * X / (Real.log X) ^ (N + 1) := by ring

/-- **Unconditional Rankin tail bound for `cutoffK1`**: there exists `C₂ > 0` such that for all
`N, K₂ : ℕ` and all `X ≥ 4`,
`∑ k ∈ Finset.Ioc (cutoffK1 N X) K₂, 2 * discreteJkFrom k (X ^ (1 / 4)) X ≤
  C₂ * X / (Real.log X) ^ (N + 1)`. -/
theorem discreteJkFrom_rankin_tail_le :
    ∃ C₂ > 0, ∀ (N K₂ : ℕ) {X : ℝ}, 4 ≤ X →
      ∑ k ∈ Finset.Ioc (cutoffK1 N X) K₂,
        2 * discreteJkFrom k (X ^ (1 / 4 : ℝ)) X ≤
      C₂ * X / (Real.log X) ^ (N + 1) := by
  simpa only [cutoffK1_def] using discreteJkFrom_rankin_tail_param_le le_rfl

/-! ### 4. Master summed asymptotic over `1 ≤ k ≤ cutoffK1` and full `K₂` -/

/-- Asymptotic main term
`(T / (2 * π)) * (α_{-2} L^2 + α_{-1} L + α_0 + ∑_{n=1}^N α_n / L^n)` where
`L = log (T / (2 * π))`, matching the expansion for the second moment at local extrema. -/
noncomputable def mainAsymp (N : ℕ) (T : ℝ) : ℝ :=
  (T / (2 * Real.pi)) *
    (alphaCoeff (-2) * (Real.log (T / (2 * Real.pi))) ^ 2 +
      alphaCoeff (-1) * Real.log (T / (2 * Real.pi)) +
      alphaCoeff 0 +
      ∑ n ∈ Finset.Icc 1 N, alphaCoeff (n : ℤ) / (Real.log (T / (2 * Real.pi))) ^ n)

/-- Explicit defining formula for `mainAsymp`. -/
theorem mainAsymp_def (N : ℕ) (T : ℝ) :
    mainAsymp N T =
      (T / (2 * Real.pi)) *
        (alphaCoeff (-2) * (Real.log (T / (2 * Real.pi))) ^ 2 +
          alphaCoeff (-1) * Real.log (T / (2 * Real.pi)) +
          alphaCoeff 0 +
          ∑ n ∈ Finset.Icc 1 N, alphaCoeff (n : ℤ) / (Real.log (T / (2 * Real.pi))) ^ n) := by
  rfl

/-- Unscaled `X`-variable version of `mainAsymp`. -/
noncomputable def mainAsympAtX (N : ℕ) (X : ℝ) : ℝ :=
  X * (alphaCoeff (-2) * (Real.log X) ^ 2 +
    alphaCoeff (-1) * Real.log X +
    alphaCoeff 0 +
    ∑ n ∈ Finset.Icc 1 N, alphaCoeff (n : ℤ) / (Real.log X) ^ n)

/-- Explicit defining formula for `mainAsympAtX`. -/
theorem mainAsympAtX_def (N : ℕ) (X : ℝ) :
    mainAsympAtX N X =
      X * (alphaCoeff (-2) * (Real.log X) ^ 2 +
        alphaCoeff (-1) * Real.log X +
        alphaCoeff 0 +
        ∑ n ∈ Finset.Icc 1 N, alphaCoeff (n : ℤ) / (Real.log X) ^ n) := by
  rfl

theorem mainAsymp_eq_atX (N : ℕ) (T : ℝ) :
    mainAsymp N T = mainAsympAtX N (T / (2 * Real.pi)) := by
  rfl

lemma one_lt_log_of_four_le {X : ℝ} (hX : 4 ≤ X) : 1 < Real.log X := by
  have he : Real.exp 1 < X :=
    lt_of_lt_of_le (Real.exp_one_lt_d9.trans_le (by norm_num : (2.7182818286 : ℝ) ≤ 4)) hX
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he

lemma card_Icc_one_le_two_pow (K : ℕ) : ((Finset.Icc 1 K).card : ℝ) ≤ (2 : ℝ) ^ K := by
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact_mod_cast Nat.lt_two_pow_self.le

lemma isLittleO_rpow_div_log_pow {α : ℝ} (hα : α < 1) (m : ℕ) :
    (fun X : ℝ ↦ X ^ α) =o[atTop] fun X : ℝ ↦ X / (Real.log X) ^ m := by
  have hlog : (fun X : ℝ ↦ (Real.log X) ^ m) =o[atTop] fun X : ℝ ↦ X ^ (1 - α) := by
    simpa [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (m : ℝ) (sub_pos.mpr hα)
  rw [isLittleO_iff] at hlog ⊢
  intro c hc
  filter_upwards [hlog hc, eventually_ge_atTop (4 : ℝ)] with X hXc hX4
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := zero_lt_one.trans (one_lt_log_of_four_le hX4)
  rw [Real.norm_of_nonneg (pow_nonneg hL.le m),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le (1 - α))] at hXc
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hX0.le α),
    Real.norm_of_nonneg (div_nonneg hX0.le (pow_nonneg hL.le m)),
    mul_div_assoc', le_div_iff₀ (pow_pos hL m)]
  have hmul := mul_le_mul_of_nonneg_left hXc (Real.rpow_nonneg hX0.le α)
  have hpow : X ^ α * (c * X ^ (1 - α)) = c * X := by
    rw [mul_left_comm, ← Real.rpow_add hX0, add_sub_cancel, Real.rpow_one]
  linarith

lemma eventually_pow_cutoffK1Param_le_rpow {B α δ : ℝ}
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hδ : 0 < δ) {A : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    ∀ᶠ X : ℝ in atTop, (B * (Real.log X) ^ α) ^ cutoffK1Param A N X ≤ X ^ δ := by
  set C_K : ℝ := max (4 * A) ((N : ℝ) + 6) + 1
  set D : ℝ := C_K * (Real.log B + α)
  have hD : 0 ≤ D := mul_nonneg (by dsimp [C_K]; positivity) (add_nonneg (Real.log_nonneg hB) hα)
  have hlittle := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) zero_lt_one).bound
    (by positivity : 0 < δ / (D + 1))
  filter_upwards [Real.tendsto_log_atTop.eventually hlittle, eventually_ge_atTop (16 : ℝ)]
    with X hX hX16
  have hX_pos : 0 < X := by linarith
  have hL : 1 < Real.log X := one_lt_log_of_four_le (by linarith)
  have hll : 1 < Real.log (Real.log X) := one_lt_log_log_of_sixteen_le hX16
  rw [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (by positivity)] at hX
  have harg_ge1 : 1 ≤ B * (Real.log X) ^ α :=
    one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow hL.le hα)
  have harg_pos : 0 < B * (Real.log X) ^ α := zero_lt_one.trans_le harg_ge1
  have hlog_arg : Real.log (B * (Real.log X) ^ α) ≤ (Real.log B + α) * Real.log (Real.log X) := by
    rw [Real.log_mul (zero_lt_one.trans_le hB).ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith)]
    nlinarith [Real.log_nonneg hB]
  have hprod_le :
      (cutoffK1Param A N X : ℝ) * Real.log (B * (Real.log X) ^ α) ≤ δ * Real.log X := by
    calc (cutoffK1Param A N X : ℝ) * Real.log (B * (Real.log X) ^ α)
        ≤ (C_K * Real.log (Real.log X)) * ((Real.log B + α) * Real.log (Real.log X)) :=
          mul_le_mul (cutoffK1Param_le_mul_log_log hA N hX16) hlog_arg
            (Real.log_nonneg harg_ge1) (by dsimp [C_K]; positivity)
      _ = D * (Real.log (Real.log X)) ^ 2 := by dsimp [D]; ring
      _ ≤ D * ((δ / (D + 1)) * Real.log X) := mul_le_mul_of_nonneg_left hX hD
      _ = (D / (D + 1)) * (δ * Real.log X) := by ring
      _ ≤ 1 * (δ * Real.log X) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith))
            (by positivity)
      _ = δ * Real.log X := one_mul _
  calc (B * (Real.log X) ^ α) ^ cutoffK1Param A N X
      = Real.exp ((cutoffK1Param A N X : ℝ) * Real.log (B * (Real.log X) ^ α)) := by
        rw [← Real.rpow_natCast (B * (Real.log X) ^ α), Real.rpow_def_of_pos harg_pos, mul_comm]
    _ ≤ Real.exp (δ * Real.log X) := Real.exp_le_exp.mpr hprod_le
    _ = X ^ δ := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]

private lemma discreteJk_le_inv_log_two_pow_mul_partialSumAk (k : ℕ) (M : ℝ) :
    discreteJk k M ≤ (2 / Real.log 2) ^ k * partialSumAk k M := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [discreteJk_def, partialSumAk_def]
  have hsum :
      ∑ n ∈ Finset.Icc 2 ⌊M⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k ≤
        ∑ n ∈ Finset.Icc 1 ⌊M⌋₊, (aCoeff k * divisorCount) n / (Real.log 2) ^ k := by
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hn).1; omega, (Finset.mem_Icc.mp hn).2⟩) fun n _ _ ↦
          div_nonneg (aCoeff_mul_divisorCount_nonneg k n) (by positivity))
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact div_le_div_of_nonneg_left (aCoeff_mul_divisorCount_nonneg k n) (pow_pos hlog2 k)
      (pow_le_pow_left₀ hlog2.le (Real.log_le_log zero_lt_two hn2) k)
  calc 2 ^ k * ∑ n ∈ Finset.Icc 2 ⌊M⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k
      ≤ 2 ^ k * ∑ n ∈ Finset.Icc 1 ⌊M⌋₊, (aCoeff k * divisorCount) n / (Real.log 2) ^ k :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 / Real.log 2) ^ k * ∑ n ∈ Finset.Icc 1 ⌊M⌋₊, (aCoeff k * divisorCount) n := by
        rw [← Finset.sum_div, div_pow]; ring

lemma sum_two_discreteJk_sub_discreteJkFrom_isBigO {A : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    (fun X : ℝ ↦
      ∑ k ∈ Finset.Icc 1 (cutoffK1Param A N X),
        2 * (discreteJk k X - discreteJkFrom k (X ^ (1 / 4 : ℝ)) X)) =O[atTop]
      fun X : ℝ ↦ X / (Real.log X) ^ (N + 1) := by
  set s₀ : ℂ := ((3 / 2 : ℝ) : ℂ)
  set C₃₂ : ℝ := ‖deriv (logDeriv riemannZeta) s₀‖ * ‖riemannZeta s₀‖ ^ 2
  set D₃₂ : ℝ := max ‖logDeriv riemannZeta s₀‖ 1
  set E_M : ℝ := max (2 * D₃₂ / Real.log 2) 1
  have hE_ge1 : 1 ≤ E_M := le_max_right _ _
  have hC₃₂ : 0 ≤ C₃₂ := by positivity
  have hev_pow := eventually_pow_cutoffK1Param_le_rpow (B := 2 * E_M) (α := 0) (δ := 1 / 8)
    (by linarith) le_rfl (by norm_num) hA N
  refine IsBigO.trans (IsBigO.of_bound 1 ?_)
    ((isLittleO_rpow_div_log_pow (by norm_num : (1 / 2 : ℝ) < 1) (N + 1)).isBigO.const_mul_left
      (2 * C₃₂))
  filter_upwards [hev_pow, eventually_ge_atTop (4 : ℝ)] with X hpow_bd hX4
  have hX_pos : 0 < X := by linarith
  have hM_nn : 0 ≤ X ^ (1 / 4 : ℝ) := Real.rpow_nonneg hX_pos.le _
  set K₁ : ℕ := cutoffK1Param A N X
  have hterm_le : ∀ k ∈ Finset.Icc 1 K₁,
      2 * (discreteJk k X - discreteJkFrom k (X ^ (1 / 4 : ℝ)) X) ≤
        2 * C₃₂ * E_M ^ K₁ * X ^ (3 / 8 : ℝ) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K₁ := (Finset.mem_Icc.mp hk).2
    have hrankin := partialSumAk_rankin_le_norm hk1 hM_nn (by norm_num : (1 : ℝ) < 3 / 2)
    have hnorm_prod :
        ‖deriv (logDeriv riemannZeta) s₀ * (-logDeriv riemannZeta s₀) ^ (k - 1) *
            riemannZeta s₀ ^ 2‖ ≤ C₃₂ * D₃₂ ^ k := by
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_pow]
      have hd1 : ‖logDeriv riemannZeta s₀‖ ^ (k - 1) ≤ D₃₂ ^ k :=
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _).trans
          (pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le k 1))
      calc ‖deriv (logDeriv riemannZeta) s₀‖ * ‖logDeriv riemannZeta s₀‖ ^ (k - 1) *
            ‖riemannZeta s₀‖ ^ 2
          = C₃₂ * ‖logDeriv riemannZeta s₀‖ ^ (k - 1) := by dsimp [C₃₂]; ring
        _ ≤ C₃₂ * D₃₂ ^ k := mul_le_mul_of_nonneg_left hd1 hC₃₂
    have hMrpow : (X ^ (1 / 4 : ℝ)) ^ (3 / 2 : ℝ) = X ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_mul hX_pos.le]; norm_num
    have hjk_le : discreteJk k (X ^ (1 / 4 : ℝ)) ≤ C₃₂ * E_M ^ K₁ * X ^ (3 / 8 : ℝ) := by
      have hED : (2 * D₃₂ / Real.log 2) ^ k ≤ E_M ^ K₁ :=
        (pow_le_pow_left₀ (div_nonneg (by positivity) (Real.log_pos one_lt_two).le)
          (le_max_left _ _) k).trans (pow_le_pow_right₀ hE_ge1 hkK)
      calc discreteJk k (X ^ (1 / 4 : ℝ))
          ≤ (2 / Real.log 2) ^ k * partialSumAk k (X ^ (1 / 4 : ℝ)) :=
            discreteJk_le_inv_log_two_pow_mul_partialSumAk k _
        _ ≤ (2 / Real.log 2) ^ k * (X ^ (3 / 8 : ℝ) * (C₃₂ * D₃₂ ^ k)) := by
            rw [← hMrpow]
            exact mul_le_mul_of_nonneg_left (hrankin.trans (mul_le_mul_of_nonneg_left hnorm_prod
              (Real.rpow_nonneg hM_nn _))) (div_nonneg zero_le_two (Real.log_pos one_lt_two).le |>
                fun h ↦ pow_nonneg h k)
        _ = C₃₂ * (2 * D₃₂ / Real.log 2) ^ k * X ^ (3 / 8 : ℝ) := by
            rw [div_pow, div_pow, mul_pow]; ring
        _ ≤ C₃₂ * E_M ^ K₁ * X ^ (3 / 8 : ℝ) := by gcongr
    exact (mul_le_mul_of_nonneg_left (discreteJk_sub_discreteJkFrom_le k _ _) zero_le_two).trans
      (by linarith)
  have h2E : (2 * E_M) ^ K₁ ≤ X ^ (1 / 8 : ℝ) := by simpa using hpow_bd
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦
      mul_nonneg zero_le_two (discreteJk_sub_discreteJkFrom_nonneg k _ _)),
    one_mul, Real.norm_of_nonneg (by positivity)]
  calc ∑ k ∈ Finset.Icc 1 K₁, 2 * (discreteJk k X - discreteJkFrom k (X ^ (1 / 4 : ℝ)) X)
      ≤ ∑ _k ∈ Finset.Icc 1 K₁, 2 * C₃₂ * E_M ^ K₁ * X ^ (3 / 8 : ℝ) := Finset.sum_le_sum hterm_le
    _ = ((Finset.Icc 1 K₁).card : ℝ) * (2 * C₃₂ * E_M ^ K₁ * X ^ (3 / 8 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ K₁ * (2 * C₃₂ * E_M ^ K₁ * X ^ (3 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_right (card_Icc_one_le_two_pow K₁) (by positivity)
    _ = 2 * C₃₂ * (2 * E_M) ^ K₁ * X ^ (3 / 8 : ℝ) := by rw [mul_pow]; ring
    _ ≤ 2 * C₃₂ * X ^ (1 / 8 : ℝ) * X ^ (3 / 8 : ℝ) := by gcongr
    _ = 2 * C₃₂ * X ^ (1 / 2 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hX_pos]; norm_num


end Papers.arxiv_2411_05573
