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

import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Moments of the Sum of Jump Distances Statistic

This module derives the closed-form rational formulas and asymptotic limits for the expectation,
variance, standard deviation, third central moment, skewness, fourth central moment, and kurtosis
of Werner Krandick's sum-of-jump-distances statistic `sumJumpDist` ($JD$) and rightmost-leaf depth
statistic `rightLeafDepth` ($D$) over planar binary trees with $n$ internal vertices under standard
Lean axioms, corresponding to the final moment section of Shalosh B. Ekhad and Doron Zeilberger,
*Exploring Werner Krandick's Binary Tree Jump Statistics* (`arXiv:2407.12218v2`).

Rather than relying on empirical guessing, every moment identity is derived algebraically from the
Taylor-shifted generating series `Papers.arxiv_2407_12218.rightDepthSeriesShifted` ($J(x, 1 + u)$)
and the Catalan quadratic equation `Papers.arxiv_2407_12218.treeEnumSeriesQ_eq_one_add_X_mul_sq`
($f(x) = 1 + x f(x)^2$), combined with the Catalan recurrence
`Papers.arxiv_2407_12218.succ_succ_mul_catalan_succ_cast` and Krandick's reflection identity
$JD(T) + D(T) = V(T)$.

## Main declarations

* Generating-series extraction and binomial moments of `rightLeafDepth`:
  `Papers.arxiv_2407_12218.rightDepthBinomSeries`,
  `Papers.arxiv_2407_12218.rightDepthBinomSeries_def`,
  `Papers.arxiv_2407_12218.coeff_rightDepthBinomSeries`,
  `Papers.arxiv_2407_12218.rightDepthBinomSeries_zero`,
  `Papers.arxiv_2407_12218.rightDepthBinomSeries_succ`,
  `Papers.arxiv_2407_12218.rightDepthBinomSeries_eq_mul_pow`,
  `Papers.arxiv_2407_12218.coeff_treeEnumSeriesQ_pow_add_two`,
  `Papers.arxiv_2407_12218.binomMoment_one_rightLeafDepth`,
  `Papers.arxiv_2407_12218.binomMoment_two_rightLeafDepth`,
  `Papers.arxiv_2407_12218.binomMoment_three_rightLeafDepth`, and
  `Papers.arxiv_2407_12218.binomMoment_four_rightLeafDepth`.
* First moment (expectation) of `rightLeafDepth` and `sumJumpDist`:
  `Papers.arxiv_2407_12218.expectation_sumJumpDist_denom_ne_zero`,
  `Papers.arxiv_2407_12218.expectation_rightLeafDepth`, and
  `Papers.arxiv_2407_12218.expectation_sumJumpDist`.
* Second central moment (variance), standard deviation, and asymptotic limits:
  `Papers.arxiv_2407_12218.variance_sumJumpDist_denom_pos`,
  `Papers.arxiv_2407_12218.variance_rightLeafDepth`,
  `Papers.arxiv_2407_12218.variance_sumJumpDist`,
  `Papers.arxiv_2407_12218.variance_sumJumpDist_pos`,
  `Papers.arxiv_2407_12218.tendsto_variance_sumJumpDist`, and
  `Papers.arxiv_2407_12218.tendsto_stdDev_sumJumpDist`.
* Third central moment, skewness, sign analysis, finite-size witness at $n = 3$, and asymptotic
  non-normality: `Papers.arxiv_2407_12218.centralMoment_three_rightLeafDepth`,
  `Papers.arxiv_2407_12218.centralMoment_three_sumJumpDist`,
  `Papers.arxiv_2407_12218.skewness_sumJumpDist_radicand_denom_pos`,
  `Papers.arxiv_2407_12218.skewness_sumJumpDist_radicand_nonneg`,
  `Papers.arxiv_2407_12218.skewness_rightLeafDepth`,
  `Papers.arxiv_2407_12218.skewness_sumJumpDist`,
  `Papers.arxiv_2407_12218.skewness_sumJumpDist_sq`,
  `Papers.arxiv_2407_12218.skewness_sumJumpDist_two`,
  `Papers.arxiv_2407_12218.skewness_sumJumpDist_neg_of_three_le`,
  `Papers.arxiv_2407_12218.skewness_sumJumpDist_three_counterexample`,
  `Papers.arxiv_2407_12218.tendsto_skewness_rightLeafDepth`,
  `Papers.arxiv_2407_12218.tendsto_skewness_sumJumpDist`, and
  `Papers.arxiv_2407_12218.not_tendsto_skewness_sumJumpDist_zero`.
* Fourth central moment, kurtosis, and asymptotic limit:
  `Papers.arxiv_2407_12218.centralMoment_four_rightLeafDepth`,
  `Papers.arxiv_2407_12218.centralMoment_four_sumJumpDist`,
  `Papers.arxiv_2407_12218.kurtosis_sumJumpDist_denom_pos`,
  `Papers.arxiv_2407_12218.kurtosis_sumJumpDist_rat`,
  `Papers.arxiv_2407_12218.kurtosis_sumJumpDist`, and
  `Papers.arxiv_2407_12218.tendsto_kurtosis_sumJumpDist`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.12218v2`, lines 317–360):
* Theorem 8.1 (`expectation_sumJumpDist`, lines 325–329): expected sum of jump distances
  $\frac{n(n - 1)}{n + 2}$, together with `expectation_rightLeafDepth` ($\frac{3n}{n + 2}$).
* Theorem 8.2 (`variance_sumJumpDist`, lines 331–337): variance
  $\frac{2n(2n^2 - n - 1)}{n^3 + 7n^2 + 16n + 12}$ and asymptotic limits $4$ for the variance
  (`tendsto_variance_sumJumpDist`) and $2$ for the standard deviation
  (`tendsto_stdDev_sumJumpDist`).
* Theorem 8.3 (`skewness_sumJumpDist` and `skewness_rightLeafDepth`, lines 340–346): explicit
  radical formula for the skewness, asymptotic limits $-3/2$ and $3/2$
  (`tendsto_skewness_sumJumpDist`, `tendsto_skewness_rightLeafDepth`), and nonzero limiting
  skewness confirming asymptotic non-normality (`not_tendsto_skewness_sumJumpDist_zero`).
* Theorem 8.4 (`kurtosis_sumJumpDist`, lines 350–356): kurtosis
  $\frac{25n^5 + 58n^4 - 45n^3 - 34n^2 - 172n - 48}{2(2n^4 + 17n^3 + 30n^2 - 29n - 20)n}$ for
  $n \ge 2$ and asymptotic limit $25/4$ (`tendsto_kurtosis_sumJumpDist`).

Formalization note on non-degeneracy bounds: while `expectation_sumJumpDist` and
`variance_sumJumpDist` hold unconditionally for all `n : ℕ`, the scaled central moments in
`skewness_sumJumpDist`, `skewness_rightLeafDepth`, and `kurtosis_sumJumpDist` carry the explicit
hypothesis `2 ≤ n` where `0 < variance sumJumpDist n` (at `n ∈ {0, 1}` there is a single binary
tree of size `n`, so the variance vanishes).

## Formalization Notes

* **Sign in Theorem 8.3 (`main.tex`, lines 340–346, `arXiv:2407.12218v2`)**: Theorem 8.3 prints the
  nonnegative expression
  $$\frac{3\sqrt{2}\,\sqrt{\frac{(n^3 - n^2 - 8n + 12)n}{2n^4 + 15n^3 + 23n^2 - 24n - 16}}}{2}$$
  with limit $3/2$ for the skewness of `sumJumpDist`. Because $JD(T) = n - D(T)$ on trees with $n$
  internal vertices, reflection negates the third central moment while preserving the variance and
  standard deviation (`skewness_sumJumpDist_eq_neg_rightLeafDepth`). Consequently, the printed
  positive branch equals `skewness rightLeafDepth n` for $n \ge 2$ (`skewness_rightLeafDepth`,
  tending to $3/2$), whereas `skewness sumJumpDist n` equals its negation (`skewness_sumJumpDist`,
  strictly negative for all $n \ge 3$ by `skewness_sumJumpDist_neg_of_three_le`, witnessed at
  $n = 3$ on the $5$ binary trees of size $3$ in `skewness_sumJumpDist_three_counterexample`, and
  tending to $-3/2$ in `tendsto_skewness_sumJumpDist`). Both `skewness sumJumpDist n` and the
  printed branch have the same square (`skewness_sumJumpDist_sq`), and the paper's qualitative
  deduction that `sumJumpDist` is not asymptotically normal because the limiting skewness is
  nonzero remains valid (`not_tendsto_skewness_sumJumpDist_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2407_12218

open Finset
open scoped BinaryTree PowerSeries

/-! ### Generating series for binomial sums of `rightLeafDepth` -/

/-- The formal power series `∑_{n ≥ 0} statBinomSum rightLeafDepth r n * X^n` in `ℚ⟦X⟧`, extracted
as the `u^r`-coefficient series of `rightDepthSeriesShifted`. -/
noncomputable def rightDepthBinomSeries (r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (PowerSeries.coeff n rightDepthSeriesShifted).coeff r

/-- Unfolding equation for `rightDepthBinomSeries`. -/
theorem rightDepthBinomSeries_def (r : ℕ) :
    rightDepthBinomSeries r =
      PowerSeries.mk fun n ↦ (PowerSeries.coeff n rightDepthSeriesShifted).coeff r := rfl

@[simp, grind =]
theorem coeff_rightDepthBinomSeries (r n : ℕ) :
    PowerSeries.coeff n (rightDepthBinomSeries r) = statBinomSum rightLeafDepth r n := by
  rw [rightDepthBinomSeries_def, PowerSeries.coeff_mk, coeff_coeff_rightDepthSeriesShifted]

private lemma rightDepthSeriesShifted_eq_add :
    rightDepthSeriesShifted =
      PowerSeries.map (algebraMap ℚ (Polynomial ℚ)) treeEnumSeriesQ +
        PowerSeries.C Polynomial.X *
          ((PowerSeries.map (algebraMap ℚ (Polynomial ℚ)) treeEnumSeriesQ - 1) *
            rightDepthSeriesShifted) := by
  linear_combination one_sub_u_mul_sub_one_mul_rightDepthSeriesShifted

@[simp, grind =]
theorem rightDepthBinomSeries_zero :
    rightDepthBinomSeries 0 = treeEnumSeriesQ := by
  ext n
  rw [rightDepthBinomSeries_def, PowerSeries.coeff_mk]
  have h := congrArg (PowerSeries.coeff n) rightDepthSeriesShifted_eq_add
  rw [map_add, PowerSeries.coeff_map, Polynomial.algebraMap_eq, PowerSeries.coeff_C_mul] at h
  have h0 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) h
  simpa only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
    add_zero] using h0

/-- Multiplicative step `rightDepthBinomSeries (r + 1) = (f - 1) * rightDepthBinomSeries r` for the
binomial-sum generating series of `rightLeafDepth`, where `f = treeEnumSeriesQ`. -/
theorem rightDepthBinomSeries_succ (r : ℕ) :
    rightDepthBinomSeries (r + 1) = (treeEnumSeriesQ - 1) * rightDepthBinomSeries r := by
  ext n
  rw [rightDepthBinomSeries_def, PowerSeries.coeff_mk]
  have h := congrArg (PowerSeries.coeff n) rightDepthSeriesShifted_eq_add
  rw [map_add, PowerSeries.coeff_map, Polynomial.algebraMap_eq, PowerSeries.coeff_C_mul,
    ← map_one (PowerSeries.map Polynomial.C), ← map_sub, PowerSeries.coeff_mul] at h
  have hr := congrArg (fun p : Polynomial ℚ ↦ p.coeff (r + 1)) h
  rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero r), zero_add,
    Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff] at hr
  rw [hr, PowerSeries.coeff_mul]
  exact sum_congr rfl fun ij _ ↦ by
    rw [PowerSeries.coeff_map, Polynomial.coeff_C_mul, rightDepthBinomSeries_def,
      PowerSeries.coeff_mk]

/-- Closed-form generating series `rightDepthBinomSeries r = f * (f - 1) ^ r` in `ℚ⟦X⟧` for every
`r : ℕ`, where `f = treeEnumSeriesQ`. -/
theorem rightDepthBinomSeries_eq_mul_pow (r : ℕ) :
    rightDepthBinomSeries r = treeEnumSeriesQ * (treeEnumSeriesQ - 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [rightDepthBinomSeries_succ, ih, pow_succ]
    ring

/-! ### Coefficient shift for powers of `treeEnumSeriesQ` and exact binomial moments -/

/-- Coefficient shift recurrence for powers of the Catalan generating series `treeEnumSeriesQ`:
for every `m n : ℕ`, `[X^n] f^(m + 2) = [X^(n + 1)] f^(m + 1) - [X^(n + 1)] f^m`. -/
theorem coeff_treeEnumSeriesQ_pow_add_two (m n : ℕ) :
    PowerSeries.coeff n (treeEnumSeriesQ ^ (m + 2)) =
      PowerSeries.coeff (n + 1) (treeEnumSeriesQ ^ (m + 1)) -
        PowerSeries.coeff (n + 1) (treeEnumSeriesQ ^ m) := by
  have hmul :
      PowerSeries.X * treeEnumSeriesQ ^ (m + 2) =
        treeEnumSeriesQ ^ (m + 1) - treeEnumSeriesQ ^ m := by
    rw [pow_add, pow_add, pow_one]
    linear_combination -(treeEnumSeriesQ ^ m) * treeEnumSeriesQ_eq_one_add_X_mul_sq
  have hc := congrArg (PowerSeries.coeff (n + 1)) hmul
  simpa only [PowerSeries.coeff_succ_X_mul, map_sub] using hc

private lemma coeff_treeEnumSeriesQ_sq (n : ℕ) :
    PowerSeries.coeff n (treeEnumSeriesQ ^ 2) = (catalan (n + 1) : ℚ) := by
  simpa using coeff_treeEnumSeriesQ_pow_add_two 0 n

private lemma coeff_treeEnumSeriesQ_pow_three (n : ℕ) :
    PowerSeries.coeff n (treeEnumSeriesQ ^ 3) = (catalan (n + 2) : ℚ) - (catalan (n + 1) : ℚ) := by
  simpa [coeff_treeEnumSeriesQ_sq] using coeff_treeEnumSeriesQ_pow_add_two 1 n

private lemma coeff_treeEnumSeriesQ_pow_four (n : ℕ) :
    PowerSeries.coeff n (treeEnumSeriesQ ^ 4) =
      (catalan (n + 3) : ℚ) - 2 * (catalan (n + 2) : ℚ) := by
  have h : PowerSeries.coeff n (treeEnumSeriesQ ^ 4) =
      PowerSeries.coeff (n + 1) (treeEnumSeriesQ ^ 3) -
        PowerSeries.coeff (n + 1) (treeEnumSeriesQ ^ 2) := coeff_treeEnumSeriesQ_pow_add_two 2 n
  rw [h, coeff_treeEnumSeriesQ_pow_three, coeff_treeEnumSeriesQ_sq]; ring

private lemma coeff_treeEnumSeriesQ_pow_five (n : ℕ) :
    PowerSeries.coeff n (treeEnumSeriesQ ^ 5) =
      (catalan (n + 4) : ℚ) - 3 * (catalan (n + 3) : ℚ) + (catalan (n + 2) : ℚ) := by
  have h : PowerSeries.coeff n (treeEnumSeriesQ ^ 5) =
      PowerSeries.coeff (n + 1) (treeEnumSeriesQ ^ 4) -
        PowerSeries.coeff (n + 1) (treeEnumSeriesQ ^ 3) := coeff_treeEnumSeriesQ_pow_add_two 3 n
  rw [h, coeff_treeEnumSeriesQ_pow_four, coeff_treeEnumSeriesQ_pow_three]; ring

private lemma binomMoment_rightLeafDepth_eq_of_mul {r n : ℕ} {num den : ℚ} (hden : den ≠ 0)
    (hmul : den * statBinomSum rightLeafDepth r n = num * (catalan n : ℚ)) :
    binomMoment rightLeafDepth r n = num / den := by
  rw [binomMoment_eq_div_catalan, div_eq_div_iff (catalan_cast_ne_zero n) hden]; linarith

/-- First binomial moment of `rightLeafDepth` over planar binary trees with `n` internal vertices:
`binomMoment rightLeafDepth 1 n = 3 * n / (n + 2)` for all `n : ℕ`. -/
theorem binomMoment_one_rightLeafDepth (n : ℕ) :
    binomMoment rightLeafDepth 1 n = 3 * (n : ℚ) / ((n : ℚ) + 2) := by
  refine binomMoment_rightLeafDepth_eq_of_mul (by positivity) ?_
  have hbin : statBinomSum rightLeafDepth 1 n = (catalan (n + 1) : ℚ) - (catalan n : ℚ) := by
    rw [← coeff_rightDepthBinomSeries, rightDepthBinomSeries_eq_mul_pow]
    have hexp : treeEnumSeriesQ * (treeEnumSeriesQ - 1) ^ 1 =
        treeEnumSeriesQ ^ 2 - treeEnumSeriesQ := by ring
    rw [hexp, map_sub, coeff_treeEnumSeriesQ_sq, coeff_treeEnumSeriesQ]
  rw [hbin]
  linear_combination succ_succ_mul_catalan_succ_cast n

/-- Second binomial moment of `rightLeafDepth` over planar binary trees with `n` internal vertices:
`binomMoment rightLeafDepth 2 n = 5 * n * (n - 1) / ((n + 2) * (n + 3))` for all `n : ℕ`. -/
theorem binomMoment_two_rightLeafDepth (n : ℕ) :
    binomMoment rightLeafDepth 2 n =
      5 * (n : ℚ) * ((n : ℚ) - 1) / (((n : ℚ) + 2) * ((n : ℚ) + 3)) := by
  refine binomMoment_rightLeafDepth_eq_of_mul (by positivity) ?_
  have hbin :
      statBinomSum rightLeafDepth 2 n =
        (catalan (n + 2) : ℚ) - 3 * (catalan (n + 1) : ℚ) + (catalan n : ℚ) := by
    rw [← coeff_rightDepthBinomSeries, rightDepthBinomSeries_eq_mul_pow]
    have hexp : treeEnumSeriesQ * (treeEnumSeriesQ - 1) ^ 2 =
        treeEnumSeriesQ ^ 3 - 2 * treeEnumSeriesQ ^ 2 + treeEnumSeriesQ := by ring
    rw [hexp, map_add, map_sub, PowerSeries.coeff_ofNat_mul, coeff_treeEnumSeriesQ_pow_three,
      coeff_treeEnumSeriesQ_sq, coeff_treeEnumSeriesQ]
    ring
  have h0 := succ_succ_mul_catalan_succ_cast n
  have h1 := succ_succ_mul_catalan_succ_cast (n + 1)
  push_cast at h1
  rw [hbin]
  linear_combination ((n : ℚ) + 2) * h1 + ((n : ℚ) - 3) * h0

/-- Third binomial moment of `rightLeafDepth` over planar binary trees with `n` internal vertices:
`binomMoment rightLeafDepth 3 n = 7 * n * (n - 1) * (n - 2) / ((n + 2) * (n + 3) * (n + 4))` for
all `n : ℕ`. -/
theorem binomMoment_three_rightLeafDepth (n : ℕ) :
    binomMoment rightLeafDepth 3 n =
      7 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) /
        (((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4)) := by
  refine binomMoment_rightLeafDepth_eq_of_mul (by positivity) ?_
  have hbin :
      statBinomSum rightLeafDepth 3 n =
        (catalan (n + 3) : ℚ) - 5 * (catalan (n + 2) : ℚ) +
          6 * (catalan (n + 1) : ℚ) - (catalan n : ℚ) := by
    rw [← coeff_rightDepthBinomSeries, rightDepthBinomSeries_eq_mul_pow]
    have hexp : treeEnumSeriesQ * (treeEnumSeriesQ - 1) ^ 3 =
        treeEnumSeriesQ ^ 4 - 3 * treeEnumSeriesQ ^ 3 +
          3 * treeEnumSeriesQ ^ 2 - treeEnumSeriesQ := by ring
    rw [hexp]
    simp only [map_add, map_sub, PowerSeries.coeff_ofNat_mul, coeff_treeEnumSeriesQ_pow_four,
      coeff_treeEnumSeriesQ_pow_three, coeff_treeEnumSeriesQ_sq, coeff_treeEnumSeriesQ]
    ring
  have h0 := succ_succ_mul_catalan_succ_cast n
  have h1 := succ_succ_mul_catalan_succ_cast (n + 1)
  have h2 := succ_succ_mul_catalan_succ_cast (n + 2)
  push_cast at h1 h2
  rw [hbin]
  linear_combination ((n : ℚ) + 2) * ((n : ℚ) + 3) * h2 +
    ((n : ℚ) + 2) * (-(n : ℚ) - 10) * h1 +
    (2 * (n : ℚ) ^ 2 - 4 * (n : ℚ) + 12) * h0

/-- Fourth binomial moment of `rightLeafDepth` over planar binary trees with `n` internal vertices:
`binomMoment rightLeafDepth 4 n =
  9 * n * (n - 1) * (n - 2) * (n - 3) / ((n + 2) * (n + 3) * (n + 4) * (n + 5))` for all `n : ℕ`. -/
theorem binomMoment_four_rightLeafDepth (n : ℕ) :
    binomMoment rightLeafDepth 4 n =
      9 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) /
        (((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4) * ((n : ℚ) + 5)) := by
  refine binomMoment_rightLeafDepth_eq_of_mul (by positivity) ?_
  have hbin :
      statBinomSum rightLeafDepth 4 n =
        (catalan (n + 4) : ℚ) - 7 * (catalan (n + 3) : ℚ) + 15 * (catalan (n + 2) : ℚ) -
          10 * (catalan (n + 1) : ℚ) + (catalan n : ℚ) := by
    rw [← coeff_rightDepthBinomSeries, rightDepthBinomSeries_eq_mul_pow]
    have hexp : treeEnumSeriesQ * (treeEnumSeriesQ - 1) ^ 4 =
        treeEnumSeriesQ ^ 5 - 4 * treeEnumSeriesQ ^ 4 + 6 * treeEnumSeriesQ ^ 3 -
          4 * treeEnumSeriesQ ^ 2 + treeEnumSeriesQ := by ring
    rw [hexp]
    simp only [map_add, map_sub, PowerSeries.coeff_ofNat_mul, coeff_treeEnumSeriesQ_pow_five,
      coeff_treeEnumSeriesQ_pow_four, coeff_treeEnumSeriesQ_pow_three,
      coeff_treeEnumSeriesQ_sq, coeff_treeEnumSeriesQ]
    ring
  have h0 := succ_succ_mul_catalan_succ_cast n
  have h1 := succ_succ_mul_catalan_succ_cast (n + 1)
  have h2 := succ_succ_mul_catalan_succ_cast (n + 2)
  have h3 := succ_succ_mul_catalan_succ_cast (n + 3)
  push_cast at h1 h2 h3
  rw [hbin]
  linear_combination ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4) * h3 +
    ((n : ℚ) + 2) * ((n : ℚ) + 3) * (-3 * (n : ℚ) - 21) * h2 +
    ((n : ℚ) + 2) * (3 * (n : ℚ) ^ 2 + 21 * (n : ℚ) + 90) * h1 +
    (2 * (n : ℚ) ^ 3 - 18 * (n : ℚ) ^ 2 + 16 * (n : ℚ) - 60) * h0

/-! ### Expectation of `rightLeafDepth` and `sumJumpDist` -/

/-- The denominator `(n : ℚ) + 2` in the expectation formulas for `rightLeafDepth` and
`sumJumpDist` is nonzero for every `n : ℕ`. -/
theorem expectation_sumJumpDist_denom_ne_zero (n : ℕ) : ((n : ℚ) + 2) ≠ 0 := by positivity

/-- The expected rightmost-leaf depth among all planar binary trees with `n` internal vertices is
`3 * n / (n + 2)`. -/
theorem expectation_rightLeafDepth (n : ℕ) :
    expectation rightLeafDepth n = 3 * (n : ℚ) / ((n : ℚ) + 2) := by
  rw [expectation_def, ← binomMoment_one, binomMoment_one_rightLeafDepth]

/-- The expected sum of jump distances among all planar binary trees with `n` internal vertices is
`n * (n - 1) / (n + 2)`. -/
theorem expectation_sumJumpDist (n : ℕ) :
    expectation sumJumpDist n = (n : ℚ) * ((n : ℚ) - 1) / ((n : ℚ) + 2) := by
  have hden : ((n : ℚ) + 2) ≠ 0 := expectation_sumJumpDist_denom_ne_zero n
  rw [expectation_sumJumpDist_eq_sub_rightLeafDepth, expectation_rightLeafDepth]; field

/-! ### Binomial-basis polynomial helpers -/

private lemma choose_two_cast (k : ℕ) : (Nat.choose k 2 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) / 2 := by
  rw [choose_cast_eq_prod_div_factorial]; simp [prod_range_succ, Nat.factorial]

private lemma choose_three_cast (k : ℕ) :
    (Nat.choose k 3 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 := by
  rw [choose_cast_eq_prod_div_factorial]; simp [prod_range_succ, Nat.factorial]

private lemma choose_four_cast (k : ℕ) :
    (Nat.choose k 4 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) * ((k : ℚ) - 3) / 24 := by
  rw [choose_cast_eq_prod_div_factorial]; simp [prod_range_succ, Nat.factorial]

/-! ### Variance, standard deviation, and asymptotic limits -/

/-- The denominator `n^3 + 7 * n^2 + 16 * n + 12` of the variance formula for `sumJumpDist` is
strictly positive for every `n : ℕ`. -/
theorem variance_sumJumpDist_denom_pos (n : ℕ) :
    (0 : ℚ) < (n : ℚ) ^ 3 + 7 * (n : ℚ) ^ 2 + 16 * (n : ℚ) + 12 := by positivity

/-- The variance of `rightLeafDepth` over planar binary trees with `n` internal vertices is
`2 * n * (2 * n^2 - n - 1) / (n^3 + 7 * n^2 + 16 * n + 12)`. -/
theorem variance_rightLeafDepth (n : ℕ) :
    variance rightLeafDepth n =
      2 * (n : ℚ) * (2 * (n : ℚ) ^ 2 - (n : ℚ) - 1) /
        ((n : ℚ) ^ 3 + 7 * (n : ℚ) ^ 2 + 16 * (n : ℚ) + 12) := by
  let μ : ℚ := expectation rightLeafDepth n
  let c : ℕ → ℚ := fun j ↦ match j with | 0 => μ ^ 2 | 1 => 1 - 2 * μ | 2 => 2 | _ => 0
  have hc : ∀ k : ℕ, ((k : ℚ) - expectation rightLeafDepth n) ^ 2 =
      ∑ j ∈ range 3, c j * (Nat.choose k j : ℚ) := fun k ↦ by
    simp only [sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right,
      choose_two_cast, Nat.cast_one, c]; ring
  rw [variance_def, centralMoment_eq_sum_binomMoment_of_forall rightLeafDepth 2 3 n c hc]
  simp only [sum_range_succ, sum_range_zero, zero_add, binomMoment_zero,
    binomMoment_one_rightLeafDepth, binomMoment_two_rightLeafDepth, c]
  dsimp only [μ]; rw [expectation_rightLeafDepth]
  have hden : ((n : ℚ) ^ 3 + 7 * (n : ℚ) ^ 2 + 16 * (n : ℚ) + 12) ≠ 0 :=
    (variance_sumJumpDist_denom_pos n).ne'
  have h2 : ((n : ℚ) + 2) ≠ 0 := by positivity
  have h3 : ((n : ℚ) + 3) ≠ 0 := by positivity
  field

/-- The variance of `sumJumpDist` among all planar binary trees with `n` internal vertices is
`2 * n * (2 * n^2 - n - 1) / (n^3 + 7 * n^2 + 16 * n + 12)`. -/
theorem variance_sumJumpDist (n : ℕ) :
    variance sumJumpDist n =
      2 * (n : ℚ) * (2 * (n : ℚ) ^ 2 - (n : ℚ) - 1) /
        ((n : ℚ) ^ 3 + 7 * (n : ℚ) ^ 2 + 16 * (n : ℚ) + 12) := by
  rw [variance_sumJumpDist_eq_rightLeafDepth, variance_rightLeafDepth]

/-- For `2 ≤ n`, the variance of `sumJumpDist` over planar binary trees with `n` internal vertices
is strictly positive. -/
theorem variance_sumJumpDist_pos {n : ℕ} (hn : 2 ≤ n) : 0 < variance sumJumpDist n := by
  rw [variance_sumJumpDist]
  have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hfac : 2 * (n : ℚ) * (2 * (n : ℚ) ^ 2 - (n : ℚ) - 1) =
      2 * (n : ℚ) * (2 * (n : ℚ) + 1) * ((n : ℚ) - 1) := by ring
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  exact div_pos (by rw [hfac]; positivity) (variance_sumJumpDist_denom_pos n)

private lemma tendsto_inv_natCast_zero :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- As `n → ∞`, the variance of `sumJumpDist` converges to `4`. -/
theorem tendsto_variance_sumJumpDist :
    Filter.Tendsto (fun n ↦ (variance sumJumpDist n : ℝ)) Filter.atTop (nhds 4) := by
  let g : ℝ → ℝ := fun t ↦ (4 - 2 * t - 2 * t ^ 2) / (1 + 7 * t + 16 * t ^ 2 + 12 * t ^ 3)
  have hg_cont : ContinuousAt g 0 := by fun_prop (disch := norm_num)
  have hg0 : g 0 = 4 := by norm_num [g]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ g ((n : ℝ)⁻¹)) Filter.atTop (nhds 4) := by
    rw [← hg0]; exact hg_cont.tendsto.comp tendsto_inv_natCast_zero
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : ((n : ℝ) ^ 3 + 7 * (n : ℝ) ^ 2 + 16 * (n : ℝ) + 12) ≠ 0 := by positivity
  have hgden : (1 + 7 * (n : ℝ)⁻¹ + 16 * ((n : ℝ)⁻¹) ^ 2 + 12 * ((n : ℝ)⁻¹) ^ 3) ≠ 0 := by
    positivity
  rw [variance_sumJumpDist]; push_cast; dsimp only [g]; field

/-- As `n → ∞`, the standard deviation of `sumJumpDist` converges to `2`. -/
theorem tendsto_stdDev_sumJumpDist :
    Filter.Tendsto (stdDev sumJumpDist) Filter.atTop (nhds 2) := by
  have hsqrt : (2 : ℝ) = Real.sqrt 4 := by symm; rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  rw [hsqrt]
  exact ((Real.continuous_sqrt.continuousAt (x := 4)).tendsto.comp
    tendsto_variance_sumJumpDist).congr fun n ↦ (stdDev_def sumJumpDist n).symm

/-! ### Third central moment, skewness, `n = 3` counterexample, and asymptotic non-normality -/

/-- The third central moment of `rightLeafDepth` among all planar binary trees with `n` internal
vertices is `6 * n^2 * (2 * n + 1) * (n - 1) * (n - 2) / ((n + 2)^3 * (n + 3) * (n + 4))`. -/
theorem centralMoment_three_rightLeafDepth (n : ℕ) :
    centralMoment rightLeafDepth 3 n =
      6 * (n : ℚ) ^ 2 * (2 * (n : ℚ) + 1) * ((n : ℚ) - 1) * ((n : ℚ) - 2) /
        (((n : ℚ) + 2) ^ 3 * ((n : ℚ) + 3) * ((n : ℚ) + 4)) := by
  let μ : ℚ := expectation rightLeafDepth n
  let c : ℕ → ℚ := fun j ↦ match j with
    | 0 => -μ ^ 3 | 1 => 1 - 3 * μ + 3 * μ ^ 2 | 2 => 6 - 6 * μ | 3 => 6 | _ => 0
  have hc : ∀ k : ℕ, ((k : ℚ) - expectation rightLeafDepth n) ^ 3 =
      ∑ j ∈ range 4, c j * (Nat.choose k j : ℚ) := by
    intro k
    simp only [sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right,
      choose_two_cast, choose_three_cast, Nat.cast_one, c]
    ring
  rw [centralMoment_eq_sum_binomMoment_of_forall rightLeafDepth 3 4 n c hc]
  simp only [sum_range_succ, sum_range_zero, zero_add, binomMoment_zero,
    binomMoment_one_rightLeafDepth, binomMoment_two_rightLeafDepth,
    binomMoment_three_rightLeafDepth, c]
  dsimp only [μ]
  rw [expectation_rightLeafDepth]
  have h2 : ((n : ℚ) + 2) ≠ 0 := by positivity
  have h3 : ((n : ℚ) + 3) ≠ 0 := by positivity
  have h4 : ((n : ℚ) + 4) ≠ 0 := by positivity
  field

/-- The third central moment of `sumJumpDist` among all planar binary trees with `n` internal
vertices is `-(6 * n^2 * (2 * n + 1) * (n - 1) * (n - 2)) / ((n + 2)^3 * (n + 3) * (n + 4))`. -/
theorem centralMoment_three_sumJumpDist (n : ℕ) :
    centralMoment sumJumpDist 3 n =
      -(6 * (n : ℚ) ^ 2 * (2 * (n : ℚ) + 1) * ((n : ℚ) - 1) * ((n : ℚ) - 2)) /
        (((n : ℚ) + 2) ^ 3 * ((n : ℚ) + 3) * ((n : ℚ) + 4)) := by
  rw [centralMoment_sumJumpDist_eq_neg_pow_rightLeafDepth, centralMoment_three_rightLeafDepth]
  ring

/-- For `2 ≤ n`, the denominator `2 * n^4 + 15 * n^3 + 23 * n^2 - 24 * n - 16` inside the skewness
radicand is strictly positive (factoring as `(2 * n + 1) * (n - 1) * (n + 4)^2`). -/
theorem skewness_sumJumpDist_radicand_denom_pos {n : ℕ} (hn : 2 ≤ n) :
    (0 : ℝ) < 2 * (n : ℝ) ^ 4 + 15 * (n : ℝ) ^ 3 + 23 * (n : ℝ) ^ 2 - 24 * (n : ℝ) - 16 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfac :
      2 * (n : ℝ) ^ 4 + 15 * (n : ℝ) ^ 3 + 23 * (n : ℝ) ^ 2 - 24 * (n : ℝ) - 16 =
        (2 * (n : ℝ) + 1) * ((n : ℝ) - 1) * ((n : ℝ) + 4) ^ 2 := by ring
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [hfac]
  positivity

/-- For `2 ≤ n`, the skewness radicand
`((n^3 - n^2 - 8 * n + 12) * n) / (2 * n^4 + 15 * n^3 + 23 * n^2 - 24 * n - 16)` is nonnegative
(its numerator factors as `n * (n - 2)^2 * (n + 3)`). -/
theorem skewness_sumJumpDist_radicand_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ (((n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 8 * (n : ℝ) + 12) * (n : ℝ)) /
      (2 * (n : ℝ) ^ 4 + 15 * (n : ℝ) ^ 3 + 23 * (n : ℝ) ^ 2 - 24 * (n : ℝ) - 16) := by
  have hnum : 0 ≤ ((n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 8 * (n : ℝ) + 12) * (n : ℝ) := by
    have hfac :
        ((n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 8 * (n : ℝ) + 12) * (n : ℝ) =
          (n : ℝ) * ((n : ℝ) - 2) ^ 2 * ((n : ℝ) + 3) := by ring
    rw [hfac]
    positivity
  exact div_nonneg hnum (skewness_sumJumpDist_radicand_denom_pos hn).le

private lemma skewness_rightLeafDepth_sq_aux {n : ℕ} (hn : 2 ≤ n) :
    (skewness rightLeafDepth n) ^ 2 =
      9 * ((((n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 8 * (n : ℝ) + 12) * (n : ℝ)) /
        (2 * (n : ℝ) ^ 4 + 15 * (n : ℝ) ^ 3 + 23 * (n : ℝ) ^ 2 - 24 * (n : ℝ) - 16)) / 2 := by
  have hvar_pos : 0 < (variance rightLeafDepth n : ℝ) := by
    rw [← variance_sumJumpDist_eq_rightLeafDepth]
    exact_mod_cast variance_sumJumpDist_pos hn
  have hsq_skew :
      (skewness rightLeafDepth n) ^ 2 =
        (centralMoment rightLeafDepth 3 n : ℝ) ^ 2 / (variance rightLeafDepth n : ℝ) ^ 3 := by
    rw [skewness_eq_div, div_pow, mul_pow, Real.sq_sqrt hvar_pos.le]
    ring
  rw [hsq_skew, centralMoment_three_rightLeafDepth, variance_rightLeafDepth]
  push_cast
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h21 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hp2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hp3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hp4 : (n : ℝ) + 4 ≠ 0 := by positivity
  have hvden : (n : ℝ) ^ 3 + 7 * (n : ℝ) ^ 2 + 16 * (n : ℝ) + 12 =
      ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) := by ring
  have hf1 : 2 * (n : ℝ) ^ 2 - (n : ℝ) - 1 = (2 * (n : ℝ) + 1) * ((n : ℝ) - 1) := by ring
  have hf2 : 2 * (n : ℝ) ^ 4 + 15 * (n : ℝ) ^ 3 + 23 * (n : ℝ) ^ 2 - 24 * (n : ℝ) - 16 =
      (2 * (n : ℝ) + 1) * ((n : ℝ) - 1) * ((n : ℝ) + 4) ^ 2 := by ring
  rw [hvden, hf1, hf2]; field

/-- For `2 ≤ n`, the skewness of `rightLeafDepth` over planar binary trees with `n` internal
vertices equals the positive radical branch
`3 * √2 * √(((n^3 - n^2 - 8 * n + 12) * n) / (2 * n^4 + 15 * n^3 + 23 * n^2 - 24 * n - 16)) / 2`.
-/
theorem skewness_rightLeafDepth {n : ℕ} (hn : 2 ≤ n) :
    skewness rightLeafDepth n =
      3 * Real.sqrt 2 *
        Real.sqrt ((((n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 8 * (n : ℝ) + 12) * (n : ℝ)) /
          (2 * (n : ℝ) ^ 4 + 15 * (n : ℝ) ^ 3 + 23 * (n : ℝ) ^ 2 - 24 * (n : ℝ) - 16)) / 2 := by
  have hskew_nonneg : 0 ≤ skewness rightLeafDepth n := by
    rw [skewness_eq_div]
    have hcm : 0 ≤ (centralMoment rightLeafDepth 3 n : ℝ) := by
      rw [centralMoment_three_rightLeafDepth]; push_cast
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      have h2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
      positivity
    have hvar : 0 ≤ (variance rightLeafDepth n : ℝ) :=
      Rat.cast_nonneg.mpr (variance_nonneg rightLeafDepth n)
    positivity
  refine (sq_eq_sq₀ hskew_nonneg (by positivity)).mp ?_
  rw [skewness_rightLeafDepth_sq_aux hn]
  have hrad := skewness_sumJumpDist_radicand_nonneg hn
  have hrhs_sq :
      (3 * Real.sqrt 2 *
          Real.sqrt ((((n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 8 * (n : ℝ) + 12) * (n : ℝ)) /
            (2 * (n : ℝ) ^ 4 + 15 * (n : ℝ) ^ 3 + 23 * (n : ℝ) ^ 2 - 24 * (n : ℝ) - 16)) /
          2) ^ 2 =
        9 * (Real.sqrt 2) ^ 2 *
          (Real.sqrt ((((n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 8 * (n : ℝ) + 12) * (n : ℝ)) /
            (2 * (n : ℝ) ^ 4 + 15 * (n : ℝ) ^ 3 + 23 * (n : ℝ) ^ 2 - 24 * (n : ℝ) - 16))) ^ 2 /
          4 := by ring
  rw [hrhs_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt hrad]; ring

/-- For `2 ≤ n`, the skewness of `sumJumpDist` over planar binary trees with `n` internal vertices
equals
`-(3 * √2 * √(((n^3 - n^2 - 8 * n + 12) * n) / (2 * n^4 + 15 * n^3 + 23 * n^2 - 24 * n - 16)) / 2)`.
-/
theorem skewness_sumJumpDist {n : ℕ} (hn : 2 ≤ n) :
    skewness sumJumpDist n =
      -(3 * Real.sqrt 2 *
        Real.sqrt ((((n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 8 * (n : ℝ) + 12) * (n : ℝ)) /
          (2 * (n : ℝ) ^ 4 + 15 * (n : ℝ) ^ 3 + 23 * (n : ℝ) ^ 2 - 24 * (n : ℝ) - 16)) / 2) := by
  rw [skewness_sumJumpDist_eq_neg_rightLeafDepth, skewness_rightLeafDepth hn]

/-- For `2 ≤ n`, the squared skewness of `sumJumpDist` equals
`9 * (((n^3 - n^2 - 8 * n + 12) * n) / (2 * n^4 + 15 * n^3 + 23 * n^2 - 24 * n - 16)) / 2`. -/
theorem skewness_sumJumpDist_sq {n : ℕ} (hn : 2 ≤ n) :
    (skewness sumJumpDist n) ^ 2 =
      9 * ((((n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 8 * (n : ℝ) + 12) * (n : ℝ)) /
        (2 * (n : ℝ) ^ 4 + 15 * (n : ℝ) ^ 3 + 23 * (n : ℝ) ^ 2 - 24 * (n : ℝ) - 16)) / 2 := by
  rw [skewness_sumJumpDist_eq_neg_rightLeafDepth, neg_sq, skewness_rightLeafDepth_sq_aux hn]

@[simp, grind =]
theorem skewness_sumJumpDist_two : skewness sumJumpDist 2 = 0 := by
  rw [skewness_eq_div, centralMoment_three_sumJumpDist]; norm_num

/-- For every `3 ≤ n`, the skewness of `sumJumpDist` over planar binary trees with `n` internal
vertices is strictly negative. -/
theorem skewness_sumJumpDist_neg_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    skewness sumJumpDist n < 0 := by
  rw [skewness_eq_div]
  have hvar : 0 < (variance sumJumpDist n : ℝ) := by
    exact_mod_cast variance_sumJumpDist_pos (by omega)
  have hcm : (centralMoment sumJumpDist 3 n : ℝ) < 0 := by
    rw [centralMoment_three_sumJumpDist]; push_cast
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have hnum_pos :
        (0 : ℝ) < 6 * (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) (by positivity)
  exact div_neg_of_neg_of_pos hcm (mul_pos hvar (Real.sqrt_pos.mpr hvar))

/-- Concrete witness at `n = 3` (`#(treesOfNumNodesEq 3) = 5` and `0 < variance sumJumpDist 3`)
showing that `skewness sumJumpDist 3 < 0`, so `skewness sumJumpDist 3` differs in sign from the
unnegated positive radical branch. -/
theorem skewness_sumJumpDist_three_counterexample :
    #(BinaryTree.treesOfNumNodesEq 3) = 5 ∧
      0 < variance sumJumpDist 3 ∧
      skewness sumJumpDist 3 < 0 ∧
      skewness sumJumpDist 3 ≠
        3 * Real.sqrt 2 *
          Real.sqrt ((((3 : ℝ) ^ 3 - (3 : ℝ) ^ 2 - 8 * (3 : ℝ) + 12) * (3 : ℝ)) /
            (2 * (3 : ℝ) ^ 4 + 15 * (3 : ℝ) ^ 3 + 23 * (3 : ℝ) ^ 2 - 24 * (3 : ℝ) - 16)) / 2 := by
  have hcard : #(BinaryTree.treesOfNumNodesEq 3) = 5 := by
    rw [BinaryTree.treesOfNumNodesEq_card_eq_catalan]
    have hc0 : catalan 0 = 1 := catalan_zero
    have hc1 := succ_succ_mul_catalan_succ 0
    have hc2 := succ_succ_mul_catalan_succ 1
    have hc3 := succ_succ_mul_catalan_succ 2
    norm_num at hc1 hc2 hc3; omega
  have hneg : skewness sumJumpDist 3 < 0 := skewness_sumJumpDist_neg_of_three_le (by decide)
  have hnonneg :
      0 ≤ 3 * Real.sqrt 2 *
        Real.sqrt ((((3 : ℝ) ^ 3 - (3 : ℝ) ^ 2 - 8 * (3 : ℝ) + 12) * (3 : ℝ)) /
          (2 * (3 : ℝ) ^ 4 + 15 * (3 : ℝ) ^ 3 + 23 * (3 : ℝ) ^ 2 - 24 * (3 : ℝ) - 16)) / 2 := by
    positivity
  exact ⟨hcard, variance_sumJumpDist_pos (by decide), hneg, by linarith⟩

/-- As `n → ∞`, the skewness of `rightLeafDepth` converges to `3 / 2`. -/
theorem tendsto_skewness_rightLeafDepth :
    Filter.Tendsto (skewness rightLeafDepth) Filter.atTop (nhds (3 / 2)) := by
  let r : ℝ → ℝ := fun t ↦
    (1 - t - 8 * t ^ 2 + 12 * t ^ 3) / (2 + 15 * t + 23 * t ^ 2 - 24 * t ^ 3 - 16 * t ^ 4)
  let G : ℝ → ℝ := fun t ↦ 3 * Real.sqrt 2 * Real.sqrt (r t) / 2
  have hr_cont : ContinuousAt r 0 := by fun_prop (disch := norm_num)
  have hG_cont : ContinuousAt G 0 :=
    ((continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hr_cont)).div_const 2)
  have hG0 : G 0 = 3 / 2 := by
    dsimp only [G, r]
    have hmul : Real.sqrt 2 * Real.sqrt ((1 - 0 - 8 * 0 ^ 2 + 12 * 0 ^ 3) /
        (2 + 15 * 0 + 23 * 0 ^ 2 - 24 * 0 ^ 3 - 16 * 0 ^ 4)) = 1 := by
      rw [← Real.sqrt_mul (by norm_num), Real.sqrt_eq_one]; norm_num
    linarith
  have hlim : Filter.Tendsto (fun n : ℕ ↦ G ((n : ℝ)⁻¹)) Filter.atTop (nhds (3 / 2)) := by
    rw [← hG0]; exact hG_cont.tendsto.comp tendsto_inv_natCast_zero
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [skewness_rightLeafDepth hn]; dsimp only [G, r]; congr 3
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden1 := (skewness_sumJumpDist_radicand_denom_pos hn).ne'
  have hden2 :
      (2 + 15 * (n : ℝ)⁻¹ + 23 * ((n : ℝ)⁻¹) ^ 2 - 24 * ((n : ℝ)⁻¹) ^ 3 -
        16 * ((n : ℝ)⁻¹) ^ 4) ≠ 0 := fun h0 ↦ hden1 <| by
    have hmul : 2 * (n : ℝ) ^ 4 + 15 * (n : ℝ) ^ 3 + 23 * (n : ℝ) ^ 2 - 24 * (n : ℝ) - 16 =
        (n : ℝ) ^ 4 * (2 + 15 * (n : ℝ)⁻¹ + 23 * ((n : ℝ)⁻¹) ^ 2 -
          24 * ((n : ℝ)⁻¹) ^ 3 - 16 * ((n : ℝ)⁻¹) ^ 4) := by field
    rw [hmul, h0, mul_zero]
  field

/-- As `n → ∞`, the skewness of `sumJumpDist` converges to `-3 / 2`. -/
theorem tendsto_skewness_sumJumpDist :
    Filter.Tendsto (skewness sumJumpDist) Filter.atTop (nhds (-3 / 2)) := by
  rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]
  exact tendsto_skewness_rightLeafDepth.neg.congr
    fun n ↦ (skewness_sumJumpDist_eq_neg_rightLeafDepth n).symm

/-- The skewness of `sumJumpDist` does not converge to `0` as `n → ∞`, confirming that
`sumJumpDist` is not asymptotically normal. -/
theorem not_tendsto_skewness_sumJumpDist_zero :
    ¬ Filter.Tendsto (skewness sumJumpDist) Filter.atTop (nhds 0) := fun h0 ↦ by
  have heq : (-3 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_skewness_sumJumpDist h0
  norm_num at heq

/-! ### Fourth central moment, kurtosis, and asymptotic limit -/

/-- The fourth central moment of `rightLeafDepth` among all planar binary trees with `n` internal
vertices is
`2 * n * (2 * n + 1) * (n - 1) * (25 * n^4 - 17 * n^3 + 6 * n^2 - 52 * n - 16) /
  ((n + 2)^4 * (n + 3) * (n + 4) * (n + 5))`. -/
theorem centralMoment_four_rightLeafDepth (n : ℕ) :
    centralMoment rightLeafDepth 4 n =
      2 * (n : ℚ) * (2 * (n : ℚ) + 1) * ((n : ℚ) - 1) *
        (25 * (n : ℚ) ^ 4 - 17 * (n : ℚ) ^ 3 + 6 * (n : ℚ) ^ 2 - 52 * (n : ℚ) - 16) /
        (((n : ℚ) + 2) ^ 4 * ((n : ℚ) + 3) * ((n : ℚ) + 4) * ((n : ℚ) + 5)) := by
  let μ : ℚ := expectation rightLeafDepth n
  let c : ℕ → ℚ := fun j ↦ match j with
    | 0 => μ ^ 4 | 1 => 1 - 4 * μ + 6 * μ ^ 2 - 4 * μ ^ 3
    | 2 => 14 - 24 * μ + 12 * μ ^ 2 | 3 => 36 - 24 * μ | 4 => 24 | _ => 0
  have hc : ∀ k : ℕ, ((k : ℚ) - expectation rightLeafDepth n) ^ 4 =
      ∑ j ∈ range 5, c j * (Nat.choose k j : ℚ) := fun k ↦ by
    simp only [sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right,
      choose_two_cast, choose_three_cast, choose_four_cast, Nat.cast_one, c]; ring
  rw [centralMoment_eq_sum_binomMoment_of_forall rightLeafDepth 4 5 n c hc]
  simp only [sum_range_succ, sum_range_zero, zero_add, binomMoment_zero,
    binomMoment_one_rightLeafDepth, binomMoment_two_rightLeafDepth,
    binomMoment_three_rightLeafDepth, binomMoment_four_rightLeafDepth, c]
  dsimp only [μ]; rw [expectation_rightLeafDepth]
  have h2 : ((n : ℚ) + 2) ≠ 0 := by positivity
  have h3 : ((n : ℚ) + 3) ≠ 0 := by positivity
  have h4 : ((n : ℚ) + 4) ≠ 0 := by positivity
  have h5 : ((n : ℚ) + 5) ≠ 0 := by positivity
  field

/-- The fourth central moment of `sumJumpDist` among all planar binary trees with `n` internal
vertices equals that of `rightLeafDepth`. -/
theorem centralMoment_four_sumJumpDist (n : ℕ) :
    centralMoment sumJumpDist 4 n =
      2 * (n : ℚ) * (2 * (n : ℚ) + 1) * ((n : ℚ) - 1) *
        (25 * (n : ℚ) ^ 4 - 17 * (n : ℚ) ^ 3 + 6 * (n : ℚ) ^ 2 - 52 * (n : ℚ) - 16) /
        (((n : ℚ) + 2) ^ 4 * ((n : ℚ) + 3) * ((n : ℚ) + 4) * ((n : ℚ) + 5)) := by
  rw [centralMoment_sumJumpDist_eq_neg_pow_rightLeafDepth, centralMoment_four_rightLeafDepth]; ring

/-- For `2 ≤ n`, the denominator `2 * (2 * n^4 + 17 * n^3 + 30 * n^2 - 29 * n - 20) * n` of the
kurtosis formula is strictly positive (factoring as
`2 * n * (2 * n + 1) * (n - 1) * (n + 4) * (n + 5)`). -/
theorem kurtosis_sumJumpDist_denom_pos {n : ℕ} (hn : 2 ≤ n) :
    (0 : ℝ) < 2 * (2 * (n : ℝ) ^ 4 + 17 * (n : ℝ) ^ 3 + 30 * (n : ℝ) ^ 2 - 29 * (n : ℝ) - 20) *
      (n : ℝ) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfac :
      2 * (2 * (n : ℝ) ^ 4 + 17 * (n : ℝ) ^ 3 + 30 * (n : ℝ) ^ 2 - 29 * (n : ℝ) - 20) * (n : ℝ) =
        2 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) - 1) * ((n : ℝ) + 4) * ((n : ℝ) + 5) := by ring
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [hfac]; positivity

/-- Rational kurtosis formula for `sumJumpDist` when `2 ≤ n`:
`centralMoment sumJumpDist 4 n / variance sumJumpDist n ^ 2 =
  (25 * n^5 + 58 * n^4 - 45 * n^3 - 34 * n^2 - 172 * n - 48) /
    (2 * (2 * n^4 + 17 * n^3 + 30 * n^2 - 29 * n - 20) * n)`. -/
theorem kurtosis_sumJumpDist_rat {n : ℕ} (hn : 2 ≤ n) :
    centralMoment sumJumpDist 4 n / variance sumJumpDist n ^ 2 =
      (25 * (n : ℚ) ^ 5 + 58 * (n : ℚ) ^ 4 - 45 * (n : ℚ) ^ 3 - 34 * (n : ℚ) ^ 2 -
          172 * (n : ℚ) - 48) /
        (2 * (2 * (n : ℚ) ^ 4 + 17 * (n : ℚ) ^ 3 + 30 * (n : ℚ) ^ 2 - 29 * (n : ℚ) - 20) *
          (n : ℚ)) := by
  rw [centralMoment_four_sumJumpDist, variance_sumJumpDist]
  have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : ((n : ℚ) - 1) ≠ 0 := by linarith
  have h21 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hp2 : ((n : ℚ) + 2) ≠ 0 := by positivity
  have hp3 : ((n : ℚ) + 3) ≠ 0 := by positivity
  have hp4 : ((n : ℚ) + 4) ≠ 0 := by positivity
  have hp5 : ((n : ℚ) + 5) ≠ 0 := by positivity
  have hvden : (n : ℚ) ^ 3 + 7 * (n : ℚ) ^ 2 + 16 * (n : ℚ) + 12 =
      ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) := by ring
  have hf1 : 2 * (n : ℚ) ^ 2 - (n : ℚ) - 1 = (2 * (n : ℚ) + 1) * ((n : ℚ) - 1) := by ring
  have hf2 : 2 * (n : ℚ) ^ 4 + 17 * (n : ℚ) ^ 3 + 30 * (n : ℚ) ^ 2 - 29 * (n : ℚ) - 20 =
      (2 * (n : ℚ) + 1) * ((n : ℚ) - 1) * ((n : ℚ) + 4) * ((n : ℚ) + 5) := by ring
  rw [hvden, hf1, hf2]; field

/-- For `2 ≤ n`, the kurtosis of `sumJumpDist` among all planar binary trees with `n` internal
vertices is
`(25 * n^5 + 58 * n^4 - 45 * n^3 - 34 * n^2 - 172 * n - 48) /
  (2 * (2 * n^4 + 17 * n^3 + 30 * n^2 - 29 * n - 20) * n)`. -/
theorem kurtosis_sumJumpDist {n : ℕ} (hn : 2 ≤ n) :
    kurtosis sumJumpDist n =
      (25 * (n : ℝ) ^ 5 + 58 * (n : ℝ) ^ 4 - 45 * (n : ℝ) ^ 3 - 34 * (n : ℝ) ^ 2 -
          172 * (n : ℝ) - 48) /
        (2 * (2 * (n : ℝ) ^ 4 + 17 * (n : ℝ) ^ 3 + 30 * (n : ℝ) ^ 2 - 29 * (n : ℝ) - 20) *
          (n : ℝ)) := by
  rw [kurtosis_eq_rat_cast, kurtosis_sumJumpDist_rat hn]; push_cast; rfl

/-- As `n → ∞`, the kurtosis of `sumJumpDist` converges to `25 / 4`. -/
theorem tendsto_kurtosis_sumJumpDist :
    Filter.Tendsto (kurtosis sumJumpDist) Filter.atTop (nhds (25 / 4)) := by
  let g : ℝ → ℝ := fun t ↦
    (25 + 58 * t - 45 * t ^ 2 - 34 * t ^ 3 - 172 * t ^ 4 - 48 * t ^ 5) /
      (2 * (2 + 17 * t + 30 * t ^ 2 - 29 * t ^ 3 - 20 * t ^ 4))
  have hg_cont : ContinuousAt g 0 := by fun_prop (disch := norm_num)
  have hg0 : g 0 = 25 / 4 := by norm_num [g]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ g ((n : ℝ)⁻¹)) Filter.atTop (nhds (25 / 4)) := by
    rw [← hg0]; exact hg_cont.tendsto.comp tendsto_inv_natCast_zero
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [kurtosis_sumJumpDist hn]; dsimp only [g]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden1 := (kurtosis_sumJumpDist_denom_pos hn).ne'
  have hden2 :
      (2 + 17 * (n : ℝ)⁻¹ + 30 * ((n : ℝ)⁻¹) ^ 2 - 29 * ((n : ℝ)⁻¹) ^ 3 -
        20 * ((n : ℝ)⁻¹) ^ 4) ≠ 0 := fun h0 ↦ hden1 <| by
    have hmul :
        2 * (2 * (n : ℝ) ^ 4 + 17 * (n : ℝ) ^ 3 + 30 * (n : ℝ) ^ 2 - 29 * (n : ℝ) - 20) *
          (n : ℝ) =
        2 * (n : ℝ) ^ 5 * (2 + 17 * (n : ℝ)⁻¹ + 30 * ((n : ℝ)⁻¹) ^ 2 -
          29 * ((n : ℝ)⁻¹) ^ 3 - 20 * ((n : ℝ)⁻¹) ^ 4) := by field
    rw [hmul, h0, mul_zero]
  field

end Papers.arxiv_2407_12218
