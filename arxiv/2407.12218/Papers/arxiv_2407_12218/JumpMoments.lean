module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalosh B. Ekhad and Doron Zeilberger, "Exploring Werner Krandick's Binary Tree Jump Statistics",
arXiv:2407.12218 (v2), https://arxiv.org/abs/2407.12218. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2407_12218/README.md.
-/

public import Papers.arxiv_2407_12218.GeneratingFunctions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Moments of the Binary Tree Jump Statistic

This module derives exact closed-form rational expressions and asymptotic Gaussian limits for the
moments of Werner Krandick's depth-first jump statistic `Papers.arxiv_2407_12218.numJumps` over
the Catalan sets `BinaryTree.treesOfNumNodesEq n` under standard Lean axioms, formalizing Section
*Moments of The Jump Statistics* of Shalosh B. Ekhad and Doron Zeilberger, *Exploring Werner
Krandick's Binary Tree Jump Statistics* (`arXiv:2407.12218v2`).

All higher binomial, raw, central, and scaled central moments of `numJumps` are derived
algebraically from the Taylor-shifted radical generating series
`Papers.arxiv_2407_12218.jumpSeriesShifted` ($H(x, 1 + u)$) established in
`Papers/arxiv_2407_12218/GeneratingFunctions.lean`. Expanding the square-root series
$\sqrt{(1 - u x)^2 - 4 x}$ in powers of $u$ expresses each $u^r$-coefficient as an explicit
polynomial in $x$ times $(1 - 4 x)^{-(2r - 1)/2}$, whose $x^{n+1}$-coefficients reduce to rational
multiples of `catalan n` with odd-integer denominators $(2n - 1)(2n - 3)\cdots$.

## Main declarations

* Expectation and variance of `numJumps`: `Papers.arxiv_2407_12218.expectation_numJumps_real`,
  `Papers.arxiv_2407_12218.variance_numJumps_denom_ne_zero`,
  `Papers.arxiv_2407_12218.variance_numJumps`,
  `Papers.arxiv_2407_12218.variance_numJumps_pos`,
  `Papers.arxiv_2407_12218.variance_numJumps_zero`, and
  `Papers.arxiv_2407_12218.variance_numJumps_one`.
* Unscaled even central moments: `Papers.arxiv_2407_12218.centralMoment_four_numJumps`,
  `Papers.arxiv_2407_12218.centralMoment_six_numJumps`, and
  `Papers.arxiv_2407_12218.centralMoment_eight_numJumps`.
* Kurtosis ($4$-th scaled central moment) and Gaussian limit $3$:
  `Papers.arxiv_2407_12218.kurtosis_numJumps_denom_pos`,
  `Papers.arxiv_2407_12218.kurtosis_numJumps_rat`,
  `Papers.arxiv_2407_12218.kurtosis_numJumps`, and
  `Papers.arxiv_2407_12218.tendsto_kurtosis_numJumps`.
* Sixth scaled central moment and Gaussian limit $15$:
  `Papers.arxiv_2407_12218.scaledCentralMoment_six_numJumps_denom_ne_zero`,
  `Papers.arxiv_2407_12218.scaledCentralMoment_six_numJumps_rat`,
  `Papers.arxiv_2407_12218.scaledCentralMoment_six_numJumps`, and
  `Papers.arxiv_2407_12218.tendsto_scaledCentralMoment_six_numJumps`.
* Eighth scaled central moment and Gaussian limit $105$:
  `Papers.arxiv_2407_12218.scaledCentralMoment_eight_numJumps_denom_ne_zero`,
  `Papers.arxiv_2407_12218.scaledCentralMoment_eight_numJumps_rat`,
  `Papers.arxiv_2407_12218.scaledCentralMoment_eight_numJumps`, and
  `Papers.arxiv_2407_12218.tendsto_scaledCentralMoment_eight_numJumps`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.12218v2`):
* Theorem 7.1 (expected number of jumps $(n - 1) / 2$, lines 274–278):
  `Papers.arxiv_2407_12218.expectation_numJumps_real` (companion to
  `Papers.arxiv_2407_12218.expectation_numJumps` in `Defs.lean`).
* Theorem 7.2 (variance $(n^2 - 1) / (8 n - 4)$, lines 281–285):
  `Papers.arxiv_2407_12218.variance_numJumps_denom_ne_zero`,
  `Papers.arxiv_2407_12218.variance_numJumps`,
  `Papers.arxiv_2407_12218.variance_numJumps_pos`,
  `Papers.arxiv_2407_12218.variance_numJumps_zero`, and
  `Papers.arxiv_2407_12218.variance_numJumps_one`.
* Theorem 7.3 and asymptotic limit $3$ (kurtosis, lines 288–294):
  `Papers.arxiv_2407_12218.kurtosis_numJumps_denom_pos`,
  `Papers.arxiv_2407_12218.kurtosis_numJumps_rat`,
  `Papers.arxiv_2407_12218.kurtosis_numJumps`, and
  `Papers.arxiv_2407_12218.tendsto_kurtosis_numJumps`.
* Theorem 7.4 and asymptotic limit $15$ ($6$-th scaled central moment, lines 296–302):
  `Papers.arxiv_2407_12218.scaledCentralMoment_six_numJumps_denom_ne_zero`,
  `Papers.arxiv_2407_12218.scaledCentralMoment_six_numJumps_rat`,
  `Papers.arxiv_2407_12218.scaledCentralMoment_six_numJumps`, and
  `Papers.arxiv_2407_12218.tendsto_scaledCentralMoment_six_numJumps`.
* Theorem 7.5 and asymptotic limit $105$ ($8$-th scaled central moment, lines 305–311):
  `Papers.arxiv_2407_12218.scaledCentralMoment_eight_numJumps_denom_ne_zero`,
  `Papers.arxiv_2407_12218.scaledCentralMoment_eight_numJumps_rat`,
  `Papers.arxiv_2407_12218.scaledCentralMoment_eight_numJumps`, and
  `Papers.arxiv_2407_12218.tendsto_scaledCentralMoment_eight_numJumps`.

Formalization note on non-degeneracy bounds: following Krandick [K, Theorem 11], the expectation
and variance formulas for `numJumps` carry the explicit hypothesis `1 ≤ n` (alongside
`expectation_numJumps_zero` and `variance_numJumps_zero` at `n = 0`), while the scaled central
moments of orders `4`, `6`, and `8` carry `2 ≤ n` where `0 < variance numJumps n` (alongside
`variance_numJumps_one` at `n = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2407_12218

open Finset
open scoped BinaryTree PowerSeries Papers.arxiv_2407_12218

/-! ### Taylor-shifted coefficient slices and radical expansion of $\sqrt{(1 - u x)^2 - 4 x}$ -/

private noncomputable def uSlice (r : ℕ) (F : (Polynomial ℚ)⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (PowerSeries.coeff n F).coeff r

private lemma coeff_uSlice (r n : ℕ) (F : (Polynomial ℚ)⟦X⟧) :
    PowerSeries.coeff n (uSlice r F) = (PowerSeries.coeff n F).coeff r := PowerSeries.coeff_mk n _

private lemma uSlice_add (r : ℕ) (F G : (Polynomial ℚ)⟦X⟧) :
    uSlice r (F + G) = uSlice r F + uSlice r G := by ext n; simp [coeff_uSlice]

private lemma uSlice_sub (r : ℕ) (F G : (Polynomial ℚ)⟦X⟧) :
    uSlice r (F - G) = uSlice r F - uSlice r G := by ext n; simp [coeff_uSlice]

private lemma uSlice_mul (r : ℕ) (F G : (Polynomial ℚ)⟦X⟧) :
    uSlice r (F * G) = ∑ i ∈ range (r + 1), uSlice i F * uSlice (r - i) G := by
  ext n
  rw [coeff_uSlice, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff, map_sum]
  simp_rw [Polynomial.coeff_mul, PowerSeries.coeff_mul, coeff_uSlice]
  rw [sum_comm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma uSlice_zero_eq_map_constantCoeff (F : (Polynomial ℚ)⟦X⟧) :
    uSlice 0 F = PowerSeries.map Polynomial.constantCoeff F := by
  ext n; rw [coeff_uSlice, PowerSeries.coeff_map, Polynomial.constantCoeff_apply]

private noncomputable def shiftedRadicand : (Polynomial ℚ)⟦X⟧ :=
  (1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ 2 - 4 * PowerSeries.X

private noncomputable def sSeries (r : ℕ) : ℚ⟦X⟧ := uSlice r (PowerSeries.posSqrt shiftedRadicand)
private noncomputable def deltaSeries : ℚ⟦X⟧ := PowerSeries.posSqrt (1 - 4 * PowerSeries.X)
private noncomputable def deltaInvSeries : ℚ⟦X⟧ := PowerSeries.invOfUnit deltaSeries 1

private lemma constantCoeff_shiftedRadicand : PowerSeries.constantCoeff shiftedRadicand = 1 := by
  simp [shiftedRadicand]

private lemma deltaSeries_sq : deltaSeries ^ 2 = 1 - 4 * PowerSeries.X :=
  PowerSeries.posSqrt_sq (by simp)

private lemma deltaSeries_mul_deltaInvSeries : deltaSeries * deltaInvSeries = 1 :=
  PowerSeries.mul_invOfUnit deltaSeries 1 (PowerSeries.constantCoeff_posSqrt _)

private lemma isUnit_two_mul_deltaSeries : IsUnit (2 * deltaSeries) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, map_ofNat, deltaSeries,
    PowerSeries.constantCoeff_posSqrt, mul_one]
  exact isUnit_of_invertible (2 : ℚ)

private lemma sSeries_def (r : ℕ) : sSeries r = uSlice r (PowerSeries.posSqrt shiftedRadicand) :=
  rfl

private lemma sSeries_zero : sSeries 0 = deltaSeries := by
  rw [sSeries_def, uSlice_zero_eq_map_constantCoeff, PowerSeries.map_posSqrt, deltaSeries]
  congr 1; simp [shiftedRadicand, map_ofNat]

private lemma shiftedRadicand_expand :
    shiftedRadicand = PowerSeries.C 1 * PowerSeries.X ^ 0 -
        PowerSeries.C (Polynomial.C 4 + Polynomial.C 2 * Polynomial.X) * PowerSeries.X ^ 1 +
        PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ 2 := by
  simp only [shiftedRadicand, map_pow, map_add, map_mul, map_one, map_ofNat]; ring

private lemma uSlice_C_mul_X_pow (r d : ℕ) (p : Polynomial ℚ) :
    uSlice r (PowerSeries.C p * PowerSeries.X ^ d) =
      PowerSeries.C (p.coeff r) * PowerSeries.X ^ d := by
  ext n
  rw [coeff_uSlice, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases h : n = d <;> simp [h]

private lemma uSlice_shiftedRadicand (r : ℕ) :
    uSlice r shiftedRadicand = PowerSeries.C ((1 : Polynomial ℚ).coeff r) -
        PowerSeries.C ((Polynomial.C 4 + Polynomial.C 2 * Polynomial.X : Polynomial ℚ).coeff r) *
          PowerSeries.X +
        PowerSeries.C ((Polynomial.X ^ 2 : Polynomial ℚ).coeff r) * PowerSeries.X ^ 2 := by
  rw [shiftedRadicand_expand, uSlice_add, uSlice_sub, uSlice_C_mul_X_pow, uSlice_C_mul_X_pow,
    uSlice_C_mul_X_pow, pow_zero, pow_one, mul_one]

private lemma uSlice_one_shiftedRadicand : uSlice 1 shiftedRadicand = -2 * PowerSeries.X := by
  rw [uSlice_shiftedRadicand, Polynomial.coeff_one, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_one, Polynomial.coeff_X_pow]
  simp [map_ofNat]

private lemma uSlice_two_shiftedRadicand : uSlice 2 shiftedRadicand = PowerSeries.X ^ 2 := by
  rw [uSlice_shiftedRadicand, Polynomial.coeff_one, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp

private lemma uSlice_shiftedRadicand_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    uSlice r shiftedRadicand = 0 := by
  have hr0 : r ≠ 0 := by omega
  have hr1 : 1 ≠ r := by omega
  have hr2 : r ≠ 2 := by omega
  rw [uSlice_shiftedRadicand, Polynomial.coeff_one, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  simp [hr0, hr1, hr2]

private lemma two_mul_deltaSeries_mul_sSeries_add (r : ℕ) :
    2 * deltaSeries * sSeries (r + 1) +
        ∑ i ∈ Ico 1 (r + 1), sSeries i * sSeries (r + 1 - i) =
      uSlice (r + 1) shiftedRadicand := by
  have hsq : uSlice (r + 1) (PowerSeries.posSqrt shiftedRadicand ^ 2) =
      uSlice (r + 1) shiftedRadicand := by
    rw [PowerSeries.posSqrt_sq constantCoeff_shiftedRadicand]
  rw [sq, uSlice_mul] at hsq
  simp only [← sSeries_def] at hsq
  rw [sum_range_succ, Nat.sub_self, ← Nat.Ico_zero_eq_range,
    sum_eq_sum_Ico_succ_bot (Nat.succ_pos r), Nat.sub_zero, sSeries_zero] at hsq
  linear_combination hsq

private lemma sSeries_one : sSeries 1 = -PowerSeries.X * deltaInvSeries := by
  have h1 := two_mul_deltaSeries_mul_sSeries_add 0
  rw [Ico_self, sum_empty, add_zero, uSlice_one_shiftedRadicand] at h1
  refine sub_eq_zero.mp (isUnit_two_mul_deltaSeries.mul_right_eq_zero.mp ?_)
  linear_combination h1 + 2 * PowerSeries.X * deltaSeries_mul_deltaInvSeries

private lemma sSeries_two : sSeries 2 = -2 * PowerSeries.X ^ 3 * deltaInvSeries ^ 3 := by
  have h2 := two_mul_deltaSeries_mul_sSeries_add 1
  rw [show Ico 1 2 = {1} from rfl, sum_singleton, Nat.add_sub_cancel,
    uSlice_two_shiftedRadicand, sSeries_one] at h2
  refine sub_eq_zero.mp (isUnit_two_mul_deltaSeries.mul_right_eq_zero.mp ?_)
  linear_combination h2 + PowerSeries.X ^ 2 * deltaInvSeries ^ 2 * deltaSeries_sq -
    PowerSeries.X ^ 2 * (deltaSeries * deltaInvSeries + 1) * deltaSeries_mul_deltaInvSeries +
    4 * PowerSeries.X ^ 3 * deltaInvSeries ^ 2 * deltaSeries_mul_deltaInvSeries

private lemma sSeries_eq_of_conv {r : ℕ} (hr : 3 ≤ r) {P : ℚ⟦X⟧}
    (hP : 2 * P * deltaInvSeries ^ (2 * r - 2) +
      ∑ i ∈ Ico 1 r, sSeries i * sSeries (r - i) = 0) :
    sSeries r = P * deltaInvSeries ^ (2 * r - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hsum := two_mul_deltaSeries_mul_sSeries_add m
  rw [uSlice_shiftedRadicand_of_three_le hr] at hsum
  refine sub_eq_zero.mp (isUnit_two_mul_deltaSeries.mul_right_eq_zero.mp ?_)
  rw [show 2 * (m + 1) - 1 = (2 * (m + 1) - 2) + 1 by omega, pow_succ]
  linear_combination hsum - hP -
    2 * P * deltaInvSeries ^ (2 * (m + 1) - 2) * deltaSeries_mul_deltaInvSeries

private lemma sSeries_three : sSeries 3 = -2 * PowerSeries.X ^ 4 * deltaInvSeries ^ 5 := by
  refine sSeries_eq_of_conv (by omega) ?_
  rw [show Ico 1 3 = {1, 2} by decide]
  simp only [mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, sum_insert, sum_singleton,
    Nat.reduceSub, sSeries_one, sSeries_two]; ring

private lemma sSeries_four :
    sSeries 4 = -(2 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 6) * deltaInvSeries ^ 7 := by
  refine sSeries_eq_of_conv (by omega) ?_
  rw [show Ico 1 4 = {1, 2, 3} by decide]
  simp only [mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
    not_false_eq_true, sum_insert, sum_singleton, Nat.reduceSub, sSeries_one, sSeries_two,
    sSeries_three]; ring

private lemma sSeries_five :
    sSeries 5 = -(2 * PowerSeries.X ^ 6 + 6 * PowerSeries.X ^ 7) * deltaInvSeries ^ 9 := by
  refine sSeries_eq_of_conv (by omega) ?_
  rw [show Ico 1 5 = {1, 2, 3, 4} by decide]
  simp only [mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
    not_false_eq_true, sum_insert, sum_singleton, Nat.reduceSub, sSeries_one, sSeries_two,
    sSeries_three, sSeries_four]; ring

private lemma sSeries_six :
    sSeries 6 = -(2 * PowerSeries.X ^ 7 + 12 * PowerSeries.X ^ 8 + 4 * PowerSeries.X ^ 9) *
      deltaInvSeries ^ 11 := by
  refine sSeries_eq_of_conv (by omega) ?_
  rw [show Ico 1 6 = {1, 2, 3, 4, 5} by decide]
  simp only [mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
    not_false_eq_true, sum_insert, sum_singleton, Nat.reduceSub, sSeries_one, sSeries_two,
    sSeries_three, sSeries_four, sSeries_five]; ring

private lemma sSeries_seven :
    sSeries 7 = -(2 * PowerSeries.X ^ 8 + 20 * PowerSeries.X ^ 9 + 20 * PowerSeries.X ^ 10) *
      deltaInvSeries ^ 13 := by
  refine sSeries_eq_of_conv (by omega) ?_
  rw [show Ico 1 7 = {1, 2, 3, 4, 5, 6} by decide]
  simp only [mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
    not_false_eq_true, sum_insert, sum_singleton, Nat.reduceSub, sSeries_one, sSeries_two,
    sSeries_three, sSeries_four, sSeries_five, sSeries_six]; ring

private lemma sSeries_eight :
    sSeries 8 = -(2 * PowerSeries.X ^ 9 + 30 * PowerSeries.X ^ 10 + 60 * PowerSeries.X ^ 11 +
      10 * PowerSeries.X ^ 12) * deltaInvSeries ^ 15 := by
  refine sSeries_eq_of_conv (by omega) ?_
  rw [show Ico 1 8 = {1, 2, 3, 4, 5, 6, 7} by decide]
  simp only [mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
    not_false_eq_true, sum_insert, sum_singleton, Nat.reduceSub, sSeries_one, sSeries_two,
    sSeries_three, sSeries_four, sSeries_five, sSeries_six, sSeries_seven]; ring

/-! ### Coefficient extraction for odd powers of $(1 - 4 x)^{-1/2}$ -/

private lemma derivative_deltaSeries : d⁄dX deltaSeries = -2 * deltaInvSeries := by
  have hder := PowerSeries.derivative_posSqrt (f := (1 - 4 * PowerSeries.X : ℚ⟦X⟧)) (by simp)
  rw [← deltaSeries] at hder
  have hrhs : d⁄dX (1 - 4 * PowerSeries.X : ℚ⟦X⟧) = -4 := by
    rw [map_sub, PowerSeries.derivative_one, zero_sub, ← map_ofNat PowerSeries.C 4,
      Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X]; simp
  rw [hrhs] at hder
  refine sub_eq_zero.mp (isUnit_two_mul_deltaSeries.mul_right_eq_zero.mp ?_)
  linear_combination hder + 4 * deltaSeries_mul_deltaInvSeries

private lemma coeff_deltaInvSeries (m : ℕ) :
    PowerSeries.coeff m deltaInvSeries = ((m : ℚ) + 1) * (catalan m : ℚ) := by
  have h := congrArg (PowerSeries.coeff m) derivative_deltaSeries
  rw [PowerSeries.coeff_derivative, deltaSeries,
    PowerSeries.coeff_succ_posSqrt_one_sub_four_mul_X,
    ← map_ofNat PowerSeries.C 2, ← map_neg, PowerSeries.coeff_C_mul] at h
  linarith

private lemma derivative_deltaInvSeries : d⁄dX deltaInvSeries = 2 * deltaInvSeries ^ 3 := by
  have hprod : d⁄dX (deltaSeries * deltaInvSeries) = 0 := by
    rw [deltaSeries_mul_deltaInvSeries, PowerSeries.derivative_one]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_deltaSeries] at hprod
  refine sub_eq_zero.mp (isUnit_two_mul_deltaSeries.mul_right_eq_zero.mp ?_)
  linear_combination 2 * hprod - 4 * deltaInvSeries ^ 2 * deltaSeries_mul_deltaInvSeries

private lemma coeff_deltaInvSeries_odd_step (k m : ℕ) :
    2 * (2 * (k : ℚ) + 1) * PowerSeries.coeff m (deltaInvSeries ^ (2 * k + 3)) =
      ((m : ℚ) + 1) * PowerSeries.coeff (m + 1) (deltaInvSeries ^ (2 * k + 1)) := by
  have hpow : d⁄dX (deltaInvSeries ^ (2 * k + 1)) =
      PowerSeries.C (2 * (2 * (k : ℚ) + 1)) * deltaInvSeries ^ (2 * k + 3) := by
    rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, derivative_deltaInvSeries]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_mul, map_add,
      map_ofNat, map_natCast, map_one]; ring
  have hc := congrArg (PowerSeries.coeff m) hpow
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul] at hc; linarith

private lemma coeff_deltaInvSeries_odd_mul (k m : ℕ) :
    (∏ j ∈ range k, (2 * (j : ℚ) + 1)) * 2 ^ k *
        PowerSeries.coeff m (deltaInvSeries ^ (2 * k + 1)) =
      (∏ j ∈ range (k + 1), ((m : ℚ) + j + 1)) * (catalan (m + k) : ℚ) := by
  induction k generalizing m with
  | zero => simp [coeff_deltaInvSeries]
  | succ k ih =>
    have hstep := coeff_deltaInvSeries_odd_step k m
    have hpow : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have hm : m + 1 + k = m + (k + 1) := by omega
    have hprod_shift :
        (∏ j ∈ range (k + 1), (((m + 1 : ℕ) : ℚ) + j + 1)) =
          ∏ j ∈ range (k + 1), ((m : ℚ) + ((j + 1 : ℕ) : ℚ) + 1) :=
      prod_congr rfl fun j _ ↦ by push_cast; ring
    calc
      (∏ j ∈ range (k + 1), (2 * (j : ℚ) + 1)) * 2 ^ (k + 1) *
            PowerSeries.coeff m (deltaInvSeries ^ (2 * (k + 1) + 1))
        = (∏ j ∈ range k, (2 * (j : ℚ) + 1)) * 2 ^ k *
            (2 * (2 * (k : ℚ) + 1) * PowerSeries.coeff m (deltaInvSeries ^ (2 * k + 3))) := by
            rw [prod_range_succ, pow_succ, hpow]; ring
      _ = ((m : ℚ) + 1) * ((∏ j ∈ range k, (2 * (j : ℚ) + 1)) * 2 ^ k *
            PowerSeries.coeff (m + 1) (deltaInvSeries ^ (2 * k + 1))) := by rw [hstep]; ring
      _ = ((m : ℚ) + 1) * ((∏ j ∈ range (k + 1), (((m + 1 : ℕ) : ℚ) + j + 1)) *
            (catalan (m + 1 + k) : ℚ)) := by rw [ih (m + 1)]
      _ = (∏ j ∈ range (k + 2), ((m : ℚ) + j + 1)) * (catalan (m + (k + 1)) : ℚ) := by
            rw [hm, hprod_shift, prod_range_succ' (fun j ↦ (m : ℚ) + (j : ℚ) + 1) (k + 1)]
            push_cast; ring

private lemma catalan_sub_mul_odd_prod {n a : ℕ} (ha : a ≤ n) :
    2 ^ a * (∏ i ∈ range a, (2 * ((n : ℚ) - i) - 1)) * (catalan (n - a) : ℚ) =
      (∏ i ∈ range a, ((n : ℚ) + 1 - i)) * (catalan n : ℚ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hsub : n - a = (n - (a + 1)) + 1 := by omega
    have hrec := succ_succ_mul_catalan_succ_cast (n - (a + 1))
    rw [← hsub] at hrec
    have hcast : ((n - (a + 1) : ℕ) : ℚ) = (n : ℚ) - (a : ℚ) - 1 := by push_cast [ha]; ring
    rw [hcast] at hrec
    have hrec' : 2 * (2 * ((n : ℚ) - a) - 1) * (catalan (n - (a + 1)) : ℚ) =
        ((n : ℚ) + 1 - a) * (catalan (n - a) : ℚ) := by linarith
    calc
      2 ^ (a + 1) * (∏ i ∈ range (a + 1), (2 * ((n : ℚ) - i) - 1)) *
            (catalan (n - (a + 1)) : ℚ)
        = 2 ^ a * (∏ i ∈ range a, (2 * ((n : ℚ) - i) - 1)) *
            (2 * (2 * ((n : ℚ) - a) - 1) * (catalan (n - (a + 1)) : ℚ)) := by
            rw [pow_succ, prod_range_succ]; ring
      _ = ((n : ℚ) + 1 - a) *
            (2 ^ a * (∏ i ∈ range a, (2 * ((n : ℚ) - i) - 1)) * (catalan (n - a) : ℚ)) := by
            rw [hrec']; ring
      _ = (∏ i ∈ range (a + 1), ((n : ℚ) + 1 - i)) * (catalan n : ℚ) := by
            rw [ih (by omega), prod_range_succ]; ring

private lemma coeff_succ_X_pow_mul_deltaInvSeries_odd_mul (k a n : ℕ) :
    (∏ j ∈ range k, (2 * (j : ℚ) + 1)) * 2 ^ (k + a) *
        (∏ i ∈ range a, (2 * ((n : ℚ) - i) - 1)) *
        PowerSeries.coeff (n + 1) (PowerSeries.X ^ (k + 1 + a) * deltaInvSeries ^ (2 * k + 1)) =
      (∏ i ∈ range (k + a + 1), ((n : ℚ) + 1 - i)) * (catalan n : ℚ) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hle : k + 1 + a ≤ n + 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    have hka : k + a ≤ n := by omega
    have hsub : n + 1 - (k + 1 + a) = n - (k + a) := by omega
    have hmk : n - (k + a) + k = n - a := by omega
    rw [hsub]
    have h1 := coeff_deltaInvSeries_odd_mul k (n - (k + a))
    rw [hmk] at h1
    have h2 := catalan_sub_mul_odd_prod (n := n) (a := a) (by omega)
    have hprod :
        (∏ i ∈ range a, ((n : ℚ) + 1 - i)) *
            (∏ j ∈ range (k + 1), (((n - (k + a) : ℕ) : ℚ) + j + 1)) =
          ∏ i ∈ range (k + a + 1), ((n : ℚ) + 1 - i) := by
      have hrefl : (∏ j ∈ range (k + 1), (((n - (k + a) : ℕ) : ℚ) + j + 1)) =
          ∏ j ∈ range (k + 1), ((n : ℚ) + 1 - ((a + j : ℕ) : ℚ)) := by
        rw [← prod_range_reflect]
        refine prod_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
        push_cast [hka, hjk]; ring
      rw [hrefl, ← prod_range_add (fun i ↦ (n : ℚ) + 1 - (i : ℚ)) a (k + 1),
        show a + (k + 1) = k + a + 1 by omega]
    calc
      (∏ j ∈ range k, (2 * (j : ℚ) + 1)) * 2 ^ (k + a) *
            (∏ i ∈ range a, (2 * ((n : ℚ) - i) - 1)) *
            PowerSeries.coeff (n - (k + a)) (deltaInvSeries ^ (2 * k + 1))
        = ((∏ j ∈ range k, (2 * (j : ℚ) + 1)) * 2 ^ k *
            PowerSeries.coeff (n - (k + a)) (deltaInvSeries ^ (2 * k + 1))) *
            (2 ^ a * (∏ i ∈ range a, (2 * ((n : ℚ) - i) - 1))) := by rw [pow_add]; ring
      _ = (∏ j ∈ range (k + 1), (((n - (k + a) : ℕ) : ℚ) + j + 1)) *
            (2 ^ a * (∏ i ∈ range a, (2 * ((n : ℚ) - i) - 1)) * (catalan (n - a) : ℚ)) := by
            rw [h1]; ring
      _ = (∏ i ∈ range a, ((n : ℚ) + 1 - i)) *
            (∏ j ∈ range (k + 1), (((n - (k + a) : ℕ) : ℚ) + j + 1)) * (catalan n : ℚ) := by
            rw [h2]; ring
      _ = (∏ i ∈ range (k + a + 1), ((n : ℚ) + 1 - i)) * (catalan n : ℚ) := by rw [hprod]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, mul_zero]
    have hzero : ∏ i ∈ range (k + a + 1), ((n : ℚ) + 1 - i) = 0 :=
      prod_eq_zero (i := n + 1) (mem_range.mpr (by omega)) (by push_cast; ring)
    rw [hzero, zero_mul]

private lemma two_mul_sub_odd_ne_zero (n i : ℕ) : (2 * ((n : ℚ) - i) - 1) ≠ 0 := by
  have hint : (2 * (n : ℤ) - 2 * (i : ℤ) - 1) ≠ 0 := by omega
  have hq : ((2 * (n : ℤ) - 2 * (i : ℤ) - 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hint
  intro h0; apply hq; push_cast; linarith

private lemma mul_coeff_succ_X_pow_mul_deltaInvSeries_odd (k a n : ℕ) {A : ℚ} :
    (A * ∏ i ∈ range a, (2 * ((n : ℚ) - i) - 1)) *
        PowerSeries.coeff (n + 1) (PowerSeries.X ^ (k + 1 + a) * deltaInvSeries ^ (2 * k + 1)) =
      A * (∏ i ∈ range (k + a + 1), ((n : ℚ) + 1 - i)) /
        ((∏ j ∈ range k, (2 * (j : ℚ) + 1)) * 2 ^ (k + a)) * (catalan n : ℚ) := by
  have hden : (∏ j ∈ range k, (2 * (j : ℚ) + 1)) * 2 ^ (k + a) ≠ 0 := by
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun j _ ↦ by positivity) (by positivity)
  have h := coeff_succ_X_pow_mul_deltaInvSeries_odd_mul k a n
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  linear_combination A * h

/-! ### Closed-form binomial moments `binomMoment numJumps r n` ($1 \le r \le 8$) -/

private lemma two_mul_binomMoment_succ_add_mul_catalan {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    2 * (binomMoment numJumps (r + 1) n + binomMoment numJumps r n) * (catalan n : ℚ) =
      -PowerSeries.coeff (n + 1) (sSeries (r + 1)) := by
  have hid := congrArg (fun F ↦ (PowerSeries.coeff (n + 1) F).coeff (r + 1))
    two_mul_one_add_u_mul_X_mul_jumpSeriesShifted
  have hlhs : (PowerSeries.coeff (n + 1)
      (2 * PowerSeries.C (1 + Polynomial.X) * PowerSeries.X * jumpSeriesShifted)).coeff (r + 1) =
      2 * (statBinomSum numJumps (r + 1) n + statBinomSum numJumps r n) := by
    have hcomm : 2 * PowerSeries.C (1 + Polynomial.X) * PowerSeries.X * jumpSeriesShifted =
        PowerSeries.X * (PowerSeries.C (2 * (1 + Polynomial.X)) * jumpSeriesShifted) := by
      rw [map_mul, map_ofNat]; ring
    rw [hcomm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    set P : Polynomial ℚ := PowerSeries.coeff n jumpSeriesShifted
    have hexp : 2 * (1 + Polynomial.X) * P =
        Polynomial.C 2 * P + Polynomial.C 2 * (Polynomial.X * P) := by rw [map_ofNat]; ring
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, coeff_coeff_jumpSeriesShifted, coeff_coeff_jumpSeriesShifted]; ring
  have hrhs : (PowerSeries.coeff (n + 1) (1 + PowerSeries.C Polynomial.X * PowerSeries.X -
      PowerSeries.posSqrt shiftedRadicand)).coeff (r + 1) =
      -PowerSeries.coeff (n + 1) (sSeries (r + 1)) := by
    rw [map_sub (PowerSeries.coeff (n + 1)), map_add (PowerSeries.coeff (n + 1)),
      PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      mul_zero, add_zero, zero_sub, Polynomial.coeff_neg, ← coeff_uSlice, ← sSeries_def]
  rw [shiftedRadicand] at hrhs
  rw [hlhs, hrhs] at hid
  rw [binomMoment_eq_div_catalan, binomMoment_eq_div_catalan, ← add_div, ← mul_div_assoc,
    div_mul_cancel₀ _ (catalan_cast_ne_zero n), hid]

private lemma binomMoment_succ_mul_of_sSeries_eq {n r : ℕ} (hn : 1 ≤ n) {b c d prev : ℚ}
    (hprev : d * binomMoment numJumps r n = prev)
    (hs : (c * d) * (-PowerSeries.coeff (n + 1) (sSeries (r + 1))) =
      (2 * b + 2 * c * prev) * (catalan n : ℚ)) :
    (c * d) * binomMoment numJumps (r + 1) n = b := by
  have hmul : (2 * ((c * d) * binomMoment numJumps (r + 1) n) + 2 * c * prev) * (catalan n : ℚ) =
      (2 * b + 2 * c * prev) * (catalan n : ℚ) := by
    rw [← hs, ← two_mul_binomMoment_succ_add_mul_catalan hn r, ← hprev]; ring
  have hlin := mul_right_cancel₀ (catalan_cast_ne_zero n) hmul
  linarith

private lemma binomMoment_numJumps_one {n : ℕ} (hn : 1 ≤ n) :
    binomMoment numJumps 1 n = ((n : ℚ) - 1) / 2 := by
  rw [binomMoment_one, ← expectation_def, expectation_numJumps hn]

private lemma coeff_neg_linear_sSeries (n : ℕ) (P : ℚ⟦X⟧) :
    -PowerSeries.coeff n (-P) = PowerSeries.coeff n P := by rw [map_neg, neg_neg]

private lemma coeff_ofNat_mul_X_pow (k : ℕ) [k.AtLeastTwo] (d m : ℕ) (F : ℚ⟦X⟧) :
    PowerSeries.coeff m (OfNat.ofNat k * PowerSeries.X ^ d * F) =
      OfNat.ofNat k * PowerSeries.coeff m (PowerSeries.X ^ d * F) := by
  rw [mul_assoc, ← map_ofNat PowerSeries.C k, PowerSeries.coeff_C_mul]

private lemma binomMoment_numJumps_two_mul {n : ℕ} (hn : 1 ≤ n) :
    (2 * (n : ℚ) - 1) * binomMoment numJumps 2 n = ((n : ℚ) - 1) ^ 2 * ((n : ℚ) - 2) / 4 := by
  simpa only [mul_one] using binomMoment_succ_mul_of_sSeries_eq hn (c := 2 * (n : ℚ) - 1) (d := 1)
    (by rw [one_mul, binomMoment_numJumps_one hn]) (by
      rw [mul_one, sSeries_two, neg_mul, neg_mul, coeff_neg_linear_sSeries, coeff_ofNat_mul_X_pow]
      have h1 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 1 1 n (A := 2)
      simp only [prod_range_succ, prod_range_zero, Nat.cast_zero, Nat.cast_one,
        sub_zero, one_mul, mul_one] at h1
      linear_combination h1)

private lemma binomMoment_numJumps_three_mul {n : ℕ} (hn : 1 ≤ n) :
    (2 * (n : ℚ) - 1) * binomMoment numJumps 3 n =
      ((n : ℚ) - 1) * ((n : ℚ) - 2) ^ 2 * ((n : ℚ) - 3) / 24 := by
  simpa only [one_mul] using binomMoment_succ_mul_of_sSeries_eq hn (c := 1)
    (binomMoment_numJumps_two_mul hn) (by
      rw [one_mul, sSeries_three, neg_mul, neg_mul, coeff_neg_linear_sSeries, coeff_ofNat_mul_X_pow]
      have h1 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 2 1 n (A := 2)
      simp only [prod_range_succ, prod_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
        sub_zero, one_mul] at h1
      linear_combination h1)

private lemma binomMoment_numJumps_four_mul {n : ℕ} (hn : 1 ≤ n) :
    ((2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3)) * binomMoment numJumps 4 n =
      ((n : ℚ) - 1) * ((n : ℚ) - 2) ^ 2 * ((n : ℚ) - 3) ^ 2 * ((n : ℚ) - 4) / 96 := by
  rw [mul_comm (2 * (n : ℚ) - 1)]
  refine binomMoment_succ_mul_of_sSeries_eq hn (c := 2 * (n : ℚ) - 3)
    (binomMoment_numJumps_three_mul hn) ?_
  rw [sSeries_four, neg_mul, add_mul, coeff_neg_linear_sSeries, map_add,
    coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow]
  have h1 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 3 1 n (A := 2 * (2 * (n : ℚ) - 3))
  have h2 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 3 2 n (A := 2)
  simp only [prod_range_succ, prod_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    sub_zero, one_mul, (by ring : 2 * ((n : ℚ) - 1) - 1 = 2 * (n : ℚ) - 3)] at h1 h2
  linear_combination h1 + h2

private lemma binomMoment_numJumps_five_mul {n : ℕ} (hn : 1 ≤ n) :
    ((2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3)) * binomMoment numJumps 5 n =
      ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) ^ 2 * ((n : ℚ) - 4) ^ 2 *
        ((n : ℚ) - 5) / 960 := by
  simpa only [one_mul] using binomMoment_succ_mul_of_sSeries_eq hn (c := 1)
    (binomMoment_numJumps_four_mul hn) (by
      rw [one_mul, sSeries_five, neg_mul, add_mul, coeff_neg_linear_sSeries, map_add,
        coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow]
      have h1 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 4 1 n (A := 2 * (2 * (n : ℚ) - 3))
      have h2 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 4 2 n (A := 6)
      simp only [prod_range_succ, prod_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
        sub_zero, one_mul, (by ring : 2 * ((n : ℚ) - 1) - 1 = 2 * (n : ℚ) - 3)] at h1 h2
      linear_combination h1 + h2)

private lemma binomMoment_numJumps_six_mul {n : ℕ} (hn : 1 ≤ n) :
    ((2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5)) * binomMoment numJumps 6 n =
      ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) ^ 2 * ((n : ℚ) - 4) ^ 2 *
        ((n : ℚ) - 5) ^ 2 * ((n : ℚ) - 6) / 5760 := by
  rw [mul_comm ((2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3))]
  refine binomMoment_succ_mul_of_sSeries_eq hn (c := 2 * (n : ℚ) - 5)
    (binomMoment_numJumps_five_mul hn) ?_
  rw [sSeries_six, neg_mul, add_mul, add_mul, coeff_neg_linear_sSeries, map_add, map_add,
    coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow]
  have h1 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 5 1 n
    (A := 2 * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5))
  have h2 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 5 2 n (A := 12 * (2 * (n : ℚ) - 5))
  have h3 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 5 3 n (A := 4)
  simp only [prod_range_succ, prod_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    sub_zero, one_mul, (by ring : 2 * ((n : ℚ) - 1) - 1 = 2 * (n : ℚ) - 3),
    (by ring : 2 * ((n : ℚ) - 2) - 1 = 2 * (n : ℚ) - 5)] at h1 h2 h3
  linear_combination h1 + h2 + h3

private lemma binomMoment_numJumps_seven_mul {n : ℕ} (hn : 1 ≤ n) :
    ((2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5)) * binomMoment numJumps 7 n =
      ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) ^ 2 *
        ((n : ℚ) - 5) ^ 2 * ((n : ℚ) - 6) ^ 2 * ((n : ℚ) - 7) / 80640 := by
  simpa only [one_mul] using binomMoment_succ_mul_of_sSeries_eq hn (c := 1)
    (binomMoment_numJumps_six_mul hn) (by
      rw [one_mul, sSeries_seven, neg_mul, add_mul, add_mul, coeff_neg_linear_sSeries,
        map_add, map_add, coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow]
      have h1 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 6 1 n
        (A := 2 * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5))
      have h2 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 6 2 n (A := 20 * (2 * (n : ℚ) - 5))
      have h3 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 6 3 n (A := 20)
      simp only [prod_range_succ, prod_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
        sub_zero, one_mul, (by ring : 2 * ((n : ℚ) - 1) - 1 = 2 * (n : ℚ) - 3),
        (by ring : 2 * ((n : ℚ) - 2) - 1 = 2 * (n : ℚ) - 5)] at h1 h2 h3
      linear_combination h1 + h2 + h3)

private lemma binomMoment_numJumps_eight_mul {n : ℕ} (hn : 1 ≤ n) :
    ((2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 7)) *
        binomMoment numJumps 8 n =
      ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) ^ 2 *
        ((n : ℚ) - 5) ^ 2 * ((n : ℚ) - 6) ^ 2 * ((n : ℚ) - 7) ^ 2 * ((n : ℚ) - 8) / 645120 := by
  rw [mul_comm ((2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5))]
  refine binomMoment_succ_mul_of_sSeries_eq hn (c := 2 * (n : ℚ) - 7)
    (binomMoment_numJumps_seven_mul hn) ?_
  rw [sSeries_eight, neg_mul, add_mul, add_mul, add_mul, coeff_neg_linear_sSeries,
    map_add, map_add, map_add, coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow,
    coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow]
  have h1 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 7 1 n
    (A := 2 * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 7))
  have h2 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 7 2 n
    (A := 30 * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 7))
  have h3 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 7 3 n (A := 60 * (2 * (n : ℚ) - 7))
  have h4 := mul_coeff_succ_X_pow_mul_deltaInvSeries_odd 7 4 n (A := 10)
  simp only [prod_range_succ, prod_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    sub_zero, one_mul, (by ring : 2 * ((n : ℚ) - 1) - 1 = 2 * (n : ℚ) - 3),
    (by ring : 2 * ((n : ℚ) - 2) - 1 = 2 * (n : ℚ) - 5),
    (by ring : 2 * ((n : ℚ) - 3) - 1 = 2 * (n : ℚ) - 7)] at h1 h2 h3 h4
  linear_combination h1 + h2 + h3 + h4

private lemma odd_denom_two_ne_zero (n : ℕ) : (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) ≠ 0 :=
  mul_ne_zero (by simpa using two_mul_sub_odd_ne_zero n 0)
    (by simpa [(by ring : 2 * ((n : ℚ) - 1) - 1 = 2 * (n : ℚ) - 3)] using
      two_mul_sub_odd_ne_zero n 1)

private lemma odd_denom_three_ne_zero (n : ℕ) :
    (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) ≠ 0 :=
  mul_ne_zero (odd_denom_two_ne_zero n)
    (by simpa [(by ring : 2 * ((n : ℚ) - 2) - 1 = 2 * (n : ℚ) - 5)] using
      two_mul_sub_odd_ne_zero n 2)

private lemma odd_denom_four_ne_zero (n : ℕ) :
    (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 7) ≠ 0 :=
  mul_ne_zero (odd_denom_three_ne_zero n)
    (by simpa [(by ring : 2 * ((n : ℚ) - 3) - 1 = 2 * (n : ℚ) - 7)] using
      two_mul_sub_odd_ne_zero n 3)

/-! ### Stirling conversion from binomial moments to raw and central moments -/

private def stirlingFact : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | r + 1, j + 1 => ((j : ℚ) + 1) * (stirlingFact r (j + 1) + stirlingFact r j)

private lemma stirlingFact_eq_zero_of_lt {r j : ℕ} (h : r < j) : stirlingFact r j = 0 := by
  induction r generalizing j with
  | zero => cases j with | zero => omega | succ _ => rfl
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j => simp only [stirlingFact]; rw [ih (by omega), ih (by omega), add_zero, mul_zero]

private lemma pow_eq_sum_stirlingFact_mul_choose (r k : ℕ) :
    (k : ℚ) ^ r = ∑ j ∈ range (r + 1), stirlingFact r j * (Nat.choose k j : ℚ) := by
  induction r with
  | zero => simp [stirlingFact]
  | succ r ih =>
    rw [pow_succ, ih, sum_mul]
    have hstep : ∀ j : ℕ, stirlingFact r j * (Nat.choose k j : ℚ) * (k : ℚ) =
        stirlingFact r j * (j : ℚ) * (Nat.choose k j : ℚ) +
          stirlingFact r j * ((j : ℚ) + 1) * (Nat.choose k (j + 1) : ℚ) := fun j ↦ by
      linear_combination -stirlingFact r j * succ_mul_choose_succ_cast k j
    simp_rw [hstep, sum_add_distrib]
    have h1 : ∑ j ∈ range (r + 1), stirlingFact r j * (j : ℚ) * (Nat.choose k j : ℚ) =
        ∑ j ∈ range (r + 1), stirlingFact r (j + 1) * ((j : ℚ) + 1) *
          (Nat.choose k (j + 1) : ℚ) := by
      rw [sum_range_succ' (fun j ↦ stirlingFact r j * (j : ℚ) * (Nat.choose k j : ℚ)) r]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      rw [sum_range_succ (fun j ↦ stirlingFact r (j + 1) * ((j : ℚ) + 1) *
        (Nat.choose k (j + 1) : ℚ)) r, stirlingFact_eq_zero_of_lt (Nat.lt_succ_self r),
        zero_mul, zero_mul, add_zero]
      exact sum_congr rfl fun j _ ↦ by push_cast; ring
    rw [h1, ← sum_add_distrib,
      sum_range_succ' (fun j ↦ stirlingFact (r + 1) j * (Nat.choose k j : ℚ)) (r + 1)]
    simp only [stirlingFact, zero_mul, add_zero]
    exact sum_congr rfl fun _ _ ↦ by ring

private lemma rawMoment_eq_sum_stirlingFact_mul_binomMoment (stat : BinaryTree Unit → ℕ)
    (r n : ℕ) :
    rawMoment stat r n = ∑ j ∈ range (r + 1), stirlingFact r j * binomMoment stat j n :=
  rawMoment_eq_sum_binomMoment_of_forall stat r (r + 1) n (stirlingFact r)
    (pow_eq_sum_stirlingFact_mul_choose r)

/-! ### Expectation and variance of `numJumps` -/

/-- For `1 ≤ n`, the real-valued expected number of jumps among all planar binary trees with `n`
internal vertices equals `(n - 1) / 2`. -/
theorem expectation_numJumps_real {n : ℕ} (hn : 1 ≤ n) :
    (expectation numJumps n : ℝ) = ((n : ℝ) - 1) / 2 := by
  rw [expectation_numJumps hn]; push_cast; rfl

/-- For `1 ≤ n`, the denominator `8 * n - 4` of `variance numJumps n` is nonzero in `ℚ`. -/
theorem variance_numJumps_denom_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (8 * (n : ℚ) - 4) ≠ 0 := by
  have hn' : (1 : ℚ) ≤ (n : ℚ) := Nat.one_le_cast.mpr hn
  linarith

/-- For `1 ≤ n`, the variance of `numJumps` over planar binary trees with `n` internal vertices
equals `(n^2 - 1) / (8 * n - 4)`. -/
theorem variance_numJumps {n : ℕ} (hn : 1 ≤ n) :
    variance numJumps n = ((n : ℚ) ^ 2 - 1) / (8 * (n : ℚ) - 4) := by
  rw [eq_div_iff (variance_numJumps_denom_ne_zero hn), variance_eq_rawMoment_two_sub_sq,
    expectation_numJumps hn, rawMoment_eq_sum_stirlingFact_mul_binomMoment]
  simp only [sum_range_succ, sum_range_zero, zero_add, stirlingFact, Nat.cast_zero, Nat.cast_one,
    binomMoment_zero, binomMoment_numJumps_one hn]
  linear_combination 8 * binomMoment_numJumps_two_mul hn

/-- For `2 ≤ n`, the variance of `numJumps` over planar binary trees with `n` internal vertices is
strictly positive. -/
theorem variance_numJumps_pos {n : ℕ} (hn : 2 ≤ n) : 0 < variance numJumps n := by
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [variance_numJumps (by omega)]
  exact div_pos (by nlinarith) (by linarith)

/-- At `n = 0`, the variance of `numJumps` over the unique empty tree `.nil` is `0`. -/
@[simp, grind =]
theorem variance_numJumps_zero : variance numJumps 0 = 0 := by
  rw [variance_def, centralMoment_eq_sum_div_catalan, BinaryTree.treesOfNumNodesEq_zero,
    sum_singleton, numJumps_nil, expectation_numJumps_zero]
  norm_num

/-- At `n = 1`, the variance of `numJumps` over the unique single-node tree is `0`. -/
@[simp, grind =]
theorem variance_numJumps_one : variance numJumps 1 = 0 := by
  rw [variance_numJumps (le_refl 1)]; norm_num

/-! ### Unscaled even central moments of orders `4`, `6`, and `8` -/

private lemma centralMoment_numJumps_eq_of_mul {n r : ℕ} (hn : 1 ≤ n) {num den : ℚ}
    (hd : den ≠ 0)
    (h : den * (∑ i ∈ range (r + 1), (Nat.choose r i : ℚ) * (-(((n : ℚ) - 1) / 2)) ^ (r - i) *
      ∑ j ∈ range (i + 1), stirlingFact i j * binomMoment numJumps j n) = num) :
    centralMoment numJumps r n = num / den := by
  rw [eq_div_iff hd, centralMoment_eq_sum_rawMoment, expectation_numJumps hn]
  simp_rw [rawMoment_eq_sum_stirlingFact_mul_binomMoment]
  linear_combination h

/-- For `1 ≤ n`, the fourth central moment of `numJumps` over planar binary trees with `n` internal
vertices equals `(n^2 - 1) * (3 * n^2 - 4 * n - 3) / (16 * (2 * n - 1) * (2 * n - 3))`. -/
theorem centralMoment_four_numJumps {n : ℕ} (hn : 1 ≤ n) :
    centralMoment numJumps 4 n = ((n : ℚ) ^ 2 - 1) * (3 * (n : ℚ) ^ 2 - 4 * (n : ℚ) - 3) /
        (16 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3)) := by
  have hd : 16 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) ≠ 0 := by
    have h2 := odd_denom_two_ne_zero n; intro h0; apply h2; linarith
  refine centralMoment_numJumps_eq_of_mul hn hd ?_
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.choose, stirlingFact, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, binomMoment_zero, binomMoment_numJumps_one hn]
  linear_combination
    16 * (2 * (n : ℚ) - 3) * (3 * (n : ℚ) ^ 2 - 18 * (n : ℚ) + 29) *
      binomMoment_numJumps_two_mul hn +
    16 * (2 * (n : ℚ) - 3) * (-12 * (n : ℚ) + 48) * binomMoment_numJumps_three_mul hn +
    16 * 24 * binomMoment_numJumps_four_mul hn

/-- For `1 ≤ n`, the sixth central moment of `numJumps` over planar binary trees with `n` internal
vertices equals
`(n^2 - 1) * (15 * n^4 - 60 * n^3 + 34 * n^2 + 44 * n + 15) /`
`(64 * (2 * n - 1) * (2 * n - 3) * (2 * n - 5))`. -/
theorem centralMoment_six_numJumps {n : ℕ} (hn : 1 ≤ n) :
    centralMoment numJumps 6 n =
      ((n : ℚ) ^ 2 - 1) *
          (15 * (n : ℚ) ^ 4 - 60 * (n : ℚ) ^ 3 + 34 * (n : ℚ) ^ 2 + 44 * (n : ℚ) + 15) /
        (64 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5)) := by
  have hd : 64 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) ≠ 0 := by
    have h3 := odd_denom_three_ne_zero n; intro h0; apply h3; linarith
  refine centralMoment_numJumps_eq_of_mul hn hd ?_
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.choose, stirlingFact, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, binomMoment_zero, binomMoment_numJumps_one hn]
  set μ : ℚ := -(((n : ℚ) - 1) / 2)
  linear_combination
    64 * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) *
      (15 * μ ^ 4 * 2 + 20 * μ ^ 3 * 6 + 15 * μ ^ 2 * 14 + 6 * μ * 30 + 62) *
      binomMoment_numJumps_two_mul hn +
    64 * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) *
      (20 * μ ^ 3 * 6 + 15 * μ ^ 2 * 36 + 6 * μ * 150 + 540) *
      binomMoment_numJumps_three_mul hn +
    64 * (2 * (n : ℚ) - 5) * (15 * μ ^ 2 * 24 + 6 * μ * 240 + 1560) *
      binomMoment_numJumps_four_mul hn +
    64 * (2 * (n : ℚ) - 5) * (6 * μ * 120 + 1800) * binomMoment_numJumps_five_mul hn +
    64 * 720 * binomMoment_numJumps_six_mul hn

/-- For `1 ≤ n`, the eighth central moment of `numJumps` over planar binary trees with `n` internal
vertices equals
`(n^2 - 1) * (105 * n^6 - 840 * n^5 + 2037 * n^4 - 1168 * n^3 - 501 * n^2 - 488 * n - 105) /`
`(256 * (2 * n - 1) * (2 * n - 3) * (2 * n - 5) * (2 * n - 7))`. -/
theorem centralMoment_eight_numJumps {n : ℕ} (hn : 1 ≤ n) :
    centralMoment numJumps 8 n =
      ((n : ℚ) ^ 2 - 1) *
          (105 * (n : ℚ) ^ 6 - 840 * (n : ℚ) ^ 5 + 2037 * (n : ℚ) ^ 4 - 1168 * (n : ℚ) ^ 3 -
            501 * (n : ℚ) ^ 2 - 488 * (n : ℚ) - 105) /
        (256 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 7)) := by
  have hd :
      256 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 7) ≠ 0 := by
    have h4 := odd_denom_four_ne_zero n; intro h0; apply h4; linarith
  refine centralMoment_numJumps_eq_of_mul hn hd ?_
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.choose, stirlingFact, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, binomMoment_zero, binomMoment_numJumps_one hn]
  set μ : ℚ := -(((n : ℚ) - 1) / 2)
  linear_combination
    256 * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 7) *
      (28 * μ ^ 6 * 2 + 56 * μ ^ 5 * 6 + 70 * μ ^ 4 * 14 + 56 * μ ^ 3 * 30 +
        28 * μ ^ 2 * 62 + 8 * μ * 126 + 254) * binomMoment_numJumps_two_mul hn +
    256 * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 7) *
      (56 * μ ^ 5 * 6 + 70 * μ ^ 4 * 36 + 56 * μ ^ 3 * 150 + 28 * μ ^ 2 * 540 +
        8 * μ * 1806 + 5796) * binomMoment_numJumps_three_mul hn +
    256 * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 7) *
      (70 * μ ^ 4 * 24 + 56 * μ ^ 3 * 240 + 28 * μ ^ 2 * 1560 + 8 * μ * 8400 + 40824) *
      binomMoment_numJumps_four_mul hn +
    256 * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 7) *
      (56 * μ ^ 3 * 120 + 28 * μ ^ 2 * 1800 + 8 * μ * 16800 + 126000) *
      binomMoment_numJumps_five_mul hn +
    256 * (2 * (n : ℚ) - 7) * (28 * μ ^ 2 * 720 + 8 * μ * 15120 + 191520) *
      binomMoment_numJumps_six_mul hn +
    256 * (2 * (n : ℚ) - 7) * (8 * μ * 5040 + 141120) * binomMoment_numJumps_seven_mul hn +
    256 * 40320 * binomMoment_numJumps_eight_mul hn

/-! ### Scaled even central moments (kurtosis, sixth, and eighth) and Gaussian limits -/

private lemma tendsto_inv_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp <| Filter.tendsto_atTop.mpr fun b ↦
    Filter.eventually_atTop.mpr ⟨⌈b⌉₊, fun _ hn ↦ (Nat.le_ceil b).trans (Nat.cast_le.mpr hn)⟩

private lemma tendsto_of_eventually_homog_div {f : ℕ → ℝ} {num den : ℝ → ℝ} {L : ℝ} (d : ℕ)
    (hnum : Continuous num) (hden : Continuous den) (hden0 : den 0 ≠ 0)
    (hL : num 0 / den 0 = L)
    (hf : ∀ n : ℕ, 2 ≤ n → f n = (num (n : ℝ)⁻¹ * (n : ℝ) ^ d) / (den (n : ℝ)⁻¹ * (n : ℝ) ^ d)) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  rw [← hL]
  refine (Filter.Tendsto.div ((hnum.tendsto 0).comp tendsto_inv_natCast_atTop)
    ((hden.tendsto 0).comp tendsto_inv_natCast_atTop) hden0).congr' ?_
  refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hf n hn, mul_div_mul_right _ _ (pow_ne_zero d hn0)]
  rfl

private lemma two_mul_real_sub_odd_ne_zero {n : ℕ} {c : ℝ} (k : ℤ) (hc : c = 2 * (k : ℝ) + 1) :
    (2 * (n : ℝ) - c) ≠ 0 := by
  have hint : (2 * (n : ℤ) - (2 * k + 1)) ≠ 0 := by omega
  have hcast : ((2 * (n : ℤ) - (2 * k + 1) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hint
  intro h0; apply hcast; push_cast; linarith

/-- For `2 ≤ n`, the denominator `2 * n^3 - 3 * n^2 - 2 * n + 3` of `kurtosis numJumps n` is
strictly positive. -/
theorem kurtosis_numJumps_denom_pos {n : ℕ} (hn : 2 ≤ n) :
    (0 : ℝ) < 2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 3 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [show 2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 3 =
    ((n : ℝ) - 1) * ((n : ℝ) + 1) * (2 * (n : ℝ) - 3) by ring]
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

private lemma div_pow_div_eq_of_mul {a b c e p q : ℚ} (k : ℕ)
    (hb : b ≠ 0) (hc : c ≠ 0) (hq : q ≠ 0) (h : a * e ^ k * q = p * (b * c ^ k)) :
    (a / b) / (c / e) ^ k = p / q := by
  rw [div_pow, div_eq_mul_inv, inv_div, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hb (pow_ne_zero k hc)) hq, h]

/-- For `2 ≤ n`, the rational ratio `centralMoment numJumps 4 n / variance numJumps n ^ 2` equals
`(6 * n^3 - 11 * n^2 - 2 * n + 3) / (2 * n^3 - 3 * n^2 - 2 * n + 3)`. -/
theorem kurtosis_numJumps_rat {n : ℕ} (hn : 2 ≤ n) :
    centralMoment numJumps 4 n / variance numJumps n ^ 2 =
      (6 * (n : ℚ) ^ 3 - 11 * (n : ℚ) ^ 2 - 2 * (n : ℚ) + 3) /
        (2 * (n : ℚ) ^ 3 - 3 * (n : ℚ) ^ 2 - 2 * (n : ℚ) + 3) := by
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hB : 16 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
  have hd : (2 * (n : ℚ) ^ 3 - 3 * (n : ℚ) ^ 2 - 2 * (n : ℚ) + 3) ≠ 0 := by
    exact_mod_cast (kurtosis_numJumps_denom_pos hn).ne'
  rw [centralMoment_four_numJumps (by omega), variance_numJumps (by omega)]
  exact div_pow_div_eq_of_mul 2 hB (by nlinarith) hd (by ring)

/-- For `2 ≤ n`, the kurtosis (`4`-th scaled central moment) of `numJumps` over planar binary trees
with `n` internal vertices equals
`(6 * n^3 - 11 * n^2 - 2 * n + 3) / (2 * n^3 - 3 * n^2 - 2 * n + 3)`. -/
theorem kurtosis_numJumps {n : ℕ} (hn : 2 ≤ n) :
    kurtosis numJumps n = (6 * (n : ℝ) ^ 3 - 11 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 3) /
        (2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 3) := by
  rw [kurtosis_eq_rat_cast, kurtosis_numJumps_rat hn]; push_cast; rfl

/-- As `n → ∞`, `kurtosis numJumps n` converges to the standard Gaussian fourth moment `3`. -/
theorem tendsto_kurtosis_numJumps :
    Filter.Tendsto (kurtosis numJumps) Filter.atTop (nhds 3) := by
  refine tendsto_of_eventually_homog_div 3 (num := fun t ↦ 6 - 11 * t - 2 * t ^ 2 + 3 * t ^ 3)
    (den := fun t ↦ 2 - 3 * t - 2 * t ^ 2 + 3 * t ^ 3)
    (by fun_prop) (by fun_prop) (by norm_num) (by norm_num) fun n hn ↦ ?_
  rw [kurtosis_numJumps hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1 <;> field_simp

/-- For `2 ≤ n`, the denominator
`4 * n^6 - 16 * n^5 + 7 * n^4 + 32 * n^3 - 26 * n^2 - 16 * n + 15` of
`scaledCentralMoment numJumps 6 n` is nonzero. -/
theorem scaledCentralMoment_six_numJumps_denom_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    (4 * (n : ℝ) ^ 6 - 16 * (n : ℝ) ^ 5 + 7 * (n : ℝ) ^ 4 + 32 * (n : ℝ) ^ 3 -
        26 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 15) ≠ 0 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [show 4 * (n : ℝ) ^ 6 - 16 * (n : ℝ) ^ 5 + 7 * (n : ℝ) ^ 4 + 32 * (n : ℝ) ^ 3 -
      26 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 15 =
      ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) by ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (by linarith))
    (pow_ne_zero 2 (by linarith))) (two_mul_real_sub_odd_ne_zero 1 (by norm_num)))
    (two_mul_real_sub_odd_ne_zero 2 (by norm_num))

/-- For `2 ≤ n`, the rational ratio `centralMoment numJumps 6 n / variance numJumps n ^ 3` equals
`(60 * n^6 - 300 * n^5 + 391 * n^4 - 20 * n^3 - 82 * n^2 - 16 * n + 15) /`
`(4 * n^6 - 16 * n^5 + 7 * n^4 + 32 * n^3 - 26 * n^2 - 16 * n + 15)`. -/
theorem scaledCentralMoment_six_numJumps_rat {n : ℕ} (hn : 2 ≤ n) :
    centralMoment numJumps 6 n / variance numJumps n ^ 3 =
      (60 * (n : ℚ) ^ 6 - 300 * (n : ℚ) ^ 5 + 391 * (n : ℚ) ^ 4 - 20 * (n : ℚ) ^ 3 -
          82 * (n : ℚ) ^ 2 - 16 * (n : ℚ) + 15) /
        (4 * (n : ℚ) ^ 6 - 16 * (n : ℚ) ^ 5 + 7 * (n : ℚ) ^ 4 + 32 * (n : ℚ) ^ 3 -
          26 * (n : ℚ) ^ 2 - 16 * (n : ℚ) + 15) := by
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hB : 64 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) ≠ 0 := by
    have h3 := odd_denom_three_ne_zero n; intro h0; apply h3; linarith
  have hd : (4 * (n : ℚ) ^ 6 - 16 * (n : ℚ) ^ 5 + 7 * (n : ℚ) ^ 4 + 32 * (n : ℚ) ^ 3 -
      26 * (n : ℚ) ^ 2 - 16 * (n : ℚ) + 15) ≠ 0 := by
    have hreal := scaledCentralMoment_six_numJumps_denom_ne_zero hn
    intro h0; apply hreal; exact_mod_cast h0
  rw [centralMoment_six_numJumps (by omega), variance_numJumps (by omega)]
  exact div_pow_div_eq_of_mul 3 hB (by nlinarith) hd (by ring)

/-- For `2 ≤ n`, the sixth scaled central moment of `numJumps` over planar binary trees with `n`
internal vertices equals
`(60 * n^6 - 300 * n^5 + 391 * n^4 - 20 * n^3 - 82 * n^2 - 16 * n + 15) /`
`(4 * n^6 - 16 * n^5 + 7 * n^4 + 32 * n^3 - 26 * n^2 - 16 * n + 15)`. -/
theorem scaledCentralMoment_six_numJumps {n : ℕ} (hn : 2 ≤ n) :
    scaledCentralMoment numJumps 6 n =
      (60 * (n : ℝ) ^ 6 - 300 * (n : ℝ) ^ 5 + 391 * (n : ℝ) ^ 4 - 20 * (n : ℝ) ^ 3 -
          82 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 15) /
        (4 * (n : ℝ) ^ 6 - 16 * (n : ℝ) ^ 5 + 7 * (n : ℝ) ^ 4 + 32 * (n : ℝ) ^ 3 -
          26 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 15) := by
  rw [scaledCentralMoment_even numJumps 3 n, scaledCentralMoment_six_numJumps_rat hn]
  push_cast; rfl

/-- As `n → ∞`, `scaledCentralMoment numJumps 6 n` converges to the standard Gaussian sixth moment
`1 · 3 · 5 = 15`. -/
theorem tendsto_scaledCentralMoment_six_numJumps :
    Filter.Tendsto (scaledCentralMoment numJumps 6) Filter.atTop (nhds 15) := by
  refine tendsto_of_eventually_homog_div 6
    (num := fun t ↦ 60 - 300 * t + 391 * t ^ 2 - 20 * t ^ 3 - 82 * t ^ 4 - 16 * t ^ 5 + 15 * t ^ 6)
    (den := fun t ↦ 4 - 16 * t + 7 * t ^ 2 + 32 * t ^ 3 - 26 * t ^ 4 - 16 * t ^ 5 + 15 * t ^ 6)
    (by fun_prop) (by fun_prop) (by norm_num) (by norm_num) fun n hn ↦ ?_
  rw [scaledCentralMoment_six_numJumps hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1 <;> field_simp

/-- For `2 ≤ n`, the denominator
`8 * n^9 - 60 * n^8 + 118 * n^7 + 75 * n^6 - 402 * n^5 + 135 * n^4 + 418 * n^3 - 255 * n^2 -`
`142 * n + 105` of `scaledCentralMoment numJumps 8 n` is nonzero. -/
theorem scaledCentralMoment_eight_numJumps_denom_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    (8 * (n : ℝ) ^ 9 - 60 * (n : ℝ) ^ 8 + 118 * (n : ℝ) ^ 7 + 75 * (n : ℝ) ^ 6 -
        402 * (n : ℝ) ^ 5 + 135 * (n : ℝ) ^ 4 + 418 * (n : ℝ) ^ 3 - 255 * (n : ℝ) ^ 2 -
        142 * (n : ℝ) + 105) ≠ 0 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [show 8 * (n : ℝ) ^ 9 - 60 * (n : ℝ) ^ 8 + 118 * (n : ℝ) ^ 7 + 75 * (n : ℝ) ^ 6 -
      402 * (n : ℝ) ^ 5 + 135 * (n : ℝ) ^ 4 + 418 * (n : ℝ) ^ 3 - 255 * (n : ℝ) ^ 2 -
      142 * (n : ℝ) + 105 = ((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) - 3) *
        (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7) by ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (by linarith))
    (pow_ne_zero 3 (by linarith))) (two_mul_real_sub_odd_ne_zero 1 (by norm_num)))
    (two_mul_real_sub_odd_ne_zero 2 (by norm_num)))
    (two_mul_real_sub_odd_ne_zero 3 (by norm_num))

/-- For `2 ≤ n`, the rational ratio `centralMoment numJumps 8 n / variance numJumps n ^ 4` equals
`(840 * n^9 - 7980 * n^8 + 27006 * n^7 - 38933 * n^6 + 23070 * n^5 - 6937 * n^4 + 3178 * n^3 -`
`1167 * n^2 - 142 * n + 105) /`
`(8 * n^9 - 60 * n^8 + 118 * n^7 + 75 * n^6 - 402 * n^5 + 135 * n^4 + 418 * n^3 - 255 * n^2 -`
`142 * n + 105)`. -/
theorem scaledCentralMoment_eight_numJumps_rat {n : ℕ} (hn : 2 ≤ n) :
    centralMoment numJumps 8 n / variance numJumps n ^ 4 =
      (840 * (n : ℚ) ^ 9 - 7980 * (n : ℚ) ^ 8 + 27006 * (n : ℚ) ^ 7 - 38933 * (n : ℚ) ^ 6 +
          23070 * (n : ℚ) ^ 5 - 6937 * (n : ℚ) ^ 4 + 3178 * (n : ℚ) ^ 3 - 1167 * (n : ℚ) ^ 2 -
          142 * (n : ℚ) + 105) /
        (8 * (n : ℚ) ^ 9 - 60 * (n : ℚ) ^ 8 + 118 * (n : ℚ) ^ 7 + 75 * (n : ℚ) ^ 6 -
          402 * (n : ℚ) ^ 5 + 135 * (n : ℚ) ^ 4 + 418 * (n : ℚ) ^ 3 - 255 * (n : ℚ) ^ 2 -
          142 * (n : ℚ) + 105) := by
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hB :
      256 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 7) ≠ 0 := by
    have h4 := odd_denom_four_ne_zero n; intro h0; apply h4; linarith
  have hd : (8 * (n : ℚ) ^ 9 - 60 * (n : ℚ) ^ 8 + 118 * (n : ℚ) ^ 7 + 75 * (n : ℚ) ^ 6 -
      402 * (n : ℚ) ^ 5 + 135 * (n : ℚ) ^ 4 + 418 * (n : ℚ) ^ 3 - 255 * (n : ℚ) ^ 2 -
      142 * (n : ℚ) + 105) ≠ 0 := by
    have hreal := scaledCentralMoment_eight_numJumps_denom_ne_zero hn
    intro h0; apply hreal; exact_mod_cast h0
  rw [centralMoment_eight_numJumps (by omega), variance_numJumps (by omega)]
  exact div_pow_div_eq_of_mul 4 hB (by nlinarith) hd (by ring)

/-- For `2 ≤ n`, the eighth scaled central moment of `numJumps` over planar binary trees with `n`
internal vertices equals
`(840 * n^9 - 7980 * n^8 + 27006 * n^7 - 38933 * n^6 + 23070 * n^5 - 6937 * n^4 + 3178 * n^3 -`
`1167 * n^2 - 142 * n + 105) /`
`(8 * n^9 - 60 * n^8 + 118 * n^7 + 75 * n^6 - 402 * n^5 + 135 * n^4 + 418 * n^3 - 255 * n^2 -`
`142 * n + 105)`. -/
theorem scaledCentralMoment_eight_numJumps {n : ℕ} (hn : 2 ≤ n) :
    scaledCentralMoment numJumps 8 n = (840 * (n : ℝ) ^ 9 - 7980 * (n : ℝ) ^ 8 +
        27006 * (n : ℝ) ^ 7 - 38933 * (n : ℝ) ^ 6 + 23070 * (n : ℝ) ^ 5 - 6937 * (n : ℝ) ^ 4 +
        3178 * (n : ℝ) ^ 3 - 1167 * (n : ℝ) ^ 2 - 142 * (n : ℝ) + 105) /
      (8 * (n : ℝ) ^ 9 - 60 * (n : ℝ) ^ 8 + 118 * (n : ℝ) ^ 7 + 75 * (n : ℝ) ^ 6 -
        402 * (n : ℝ) ^ 5 + 135 * (n : ℝ) ^ 4 + 418 * (n : ℝ) ^ 3 - 255 * (n : ℝ) ^ 2 -
        142 * (n : ℝ) + 105) := by
  rw [scaledCentralMoment_even numJumps 4 n, scaledCentralMoment_eight_numJumps_rat hn]
  push_cast; rfl

/-- As `n → ∞`, `scaledCentralMoment numJumps 8 n` converges to the standard Gaussian eighth moment
`1 · 3 · 5 · 7 = 105`. -/
theorem tendsto_scaledCentralMoment_eight_numJumps :
    Filter.Tendsto (scaledCentralMoment numJumps 8) Filter.atTop (nhds 105) := by
  refine tendsto_of_eventually_homog_div 9 (num := fun t ↦ 840 - 7980 * t + 27006 * t ^ 2 -
      38933 * t ^ 3 + 23070 * t ^ 4 - 6937 * t ^ 5 + 3178 * t ^ 6 - 1167 * t ^ 7 - 142 * t ^ 8 +
      105 * t ^ 9)
    (den := fun t ↦ 8 - 60 * t + 118 * t ^ 2 + 75 * t ^ 3 - 402 * t ^ 4 +
      135 * t ^ 5 + 418 * t ^ 6 - 255 * t ^ 7 - 142 * t ^ 8 + 105 * t ^ 9)
    (by fun_prop) (by fun_prop) (by norm_num) (by norm_num) fun n hn ↦ ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [scaledCentralMoment_eight_numJumps hn]; congr 1 <;> field_simp

end Papers.arxiv_2407_12218
