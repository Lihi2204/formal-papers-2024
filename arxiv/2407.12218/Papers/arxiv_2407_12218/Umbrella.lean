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

public import Papers.arxiv_2407_12218.Defs
public import Papers.arxiv_2407_12218.GeneratingFunctions
public import Papers.arxiv_2407_12218.JumpDistMoments
public import Papers.arxiv_2407_12218.JumpMoments
public import Papers.arxiv_2407_12218.WeightEnumerators

/-!
# Exploring Werner Krandick's Binary Tree Jump Statistics (`arXiv:2407.12218v2`)

Complete, `sorry`-free Lean 4 formalization of Shalosh B. Ekhad and Doron Zeilberger,
*Exploring Werner Krandick's Binary Tree Jump Statistics* (`arXiv:2407.12218v2`,
`main.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero open-conjecture hypotheses.

All paper-specific definitions and theorems reside in `namespace Papers.arxiv_2407_12218` on
canonical `Mathlib` planar binary trees (`BinaryTree Unit`, `BinaryTree.numNodes`,
`BinaryTree.treesOfNumNodesEq`), formal power series (`PowerSeries`, `MvPolynomial`,
`PowerSeries.WithPiTopology`), formal Laurent series (`LaurentSeries`), and `PaperLib`
infrastructure (`PaperLib.Combinatorics.PlanarBinaryTree.OverUnder` and
`PaperLib.RingTheory.PowerSeries.Sqrt`).

## Module overview

* `Papers.arxiv_2407_12218.Defs` (`main.tex` lines 65–115, 135–140, 234–257):
  recursive jump statistics `numJumps` ($J$), `rightLeafDepth` ($D$), and `sumJumpDist` ($JD$) on
  `BinaryTree Unit`; Krandick's reflection identity `sumJumpDist_add_rightLeafDepth`
  ($JD(T) + D(T) = V(T)$); bridge `numJumps_eq_rightLeafExcess` and mirror involution duality
  `numJumps_add_numJumps_mirror`; Catalan factorial formula `catalan_cast_eq_factorial_div` and
  ratio recurrence `succ_succ_mul_catalan_succ_cast`; moment operators `statPowerSum`,
  `statBinomSum`, `rawMoment`, `binomMoment`, `expectation`, `centralMoment`, `variance`, `stdDev`,
  `scaledCentralMoment`, `skewness`, and `kurtosis`; and Theorem 7.1 (`expectation_numJumps`) plus
  vanishing of all odd central and scaled central moments of `numJumps`
  (`centralMoment_numJumps_odd_eq_zero`, `scaledCentralMoment_numJumps_odd_eq_zero`).
* `Papers.arxiv_2407_12218.WeightEnumerators` (`main.tex` lines 119–165):
  individual tree monomials and infinite formal sums (`HasSum` / `tsum` in
  `PowerSeries.WithPiTopology` over `BinaryTree Unit`) for the Catalan enumerator
  `treeEnumSeries` ($f(x) = W_0(\mathcal{B})$) and trivariate enumerator `trivariateJumpSeries`
  ($F(x, t, q) = W_1(\mathcal{B})$), quadratic and catalytic functional equations, formal
  power-series uniqueness, and radical discriminant `jumpDiscriminant` / `trivariateRadical`.
* `Papers.arxiv_2407_12218.GeneratingFunctions` (`main.tex` lines 155–252):
  weight-enumerators `jumpSeries` ($H(x, q) = W_2(\mathcal{B})$), `rightDepthSeries`
  ($J(x, t) = W_3(\mathcal{B})$), and `jumpDistSeries` ($K(x, q) = W_4(\mathcal{B})$); radical
  expressions for Theorems 2–6 in both cleared-denominator power-series form and literal
  Laurent-series fraction form; differential moment extraction
  `coeff_eval_one_derivative_jumpSeriesQ` and `coeff_eval_one_iterate_boxDeriv_jumpSeriesQ`; and
  Taylor-shifted series `jumpSeriesShifted` and `rightDepthSeriesShifted`.
* `Papers.arxiv_2407_12218.JumpMoments` (`main.tex` lines 272–312):
  algebraic extraction of binomial, central, and scaled central moments of `numJumps` from
  `jumpSeriesShifted`, proving Theorems 7.1–7.5 (`expectation_numJumps_real`,
  `variance_numJumps`, `kurtosis_numJumps`, `scaledCentralMoment_six_numJumps`,
  `scaledCentralMoment_eight_numJumps`) together with denominator non-vanishing and the Gaussian
  asymptotic limits $3$, $15$, and $105$ (`tendsto_kurtosis_numJumps`,
  `tendsto_scaledCentralMoment_six_numJumps`, `tendsto_scaledCentralMoment_eight_numJumps`).
* `Papers.arxiv_2407_12218.JumpDistMoments` (`main.tex` lines 317–360):
  algebraic extraction of binomial, central, and scaled central moments of `rightLeafDepth` and
  `sumJumpDist` from `rightDepthSeriesShifted`, proving Theorems 8.1, 8.2, 8.3 (with corrected
  negative sign for `sumJumpDist`, positive sign for `rightLeafDepth`, squared skewness identity,
  and finite-size counterexample at $n = 3$), and 8.4 (`expectation_sumJumpDist`,
  `variance_sumJumpDist`, `skewness_sumJumpDist`, `kurtosis_sumJumpDist`), together with asymptotic
  limits $4$, $2$, $-3/2$ (hence $\neq 0$, confirming asymptotic non-normality), and $25/4$.

Note: external commentary in `main.tex` mentioning Maple transcripts (`oKrandick1.txt`,
`oKrandick2.txt`) and the external asymptotic-normality writeup by Melczer and Ruza
(`lines 260–263`, `313–315`, `358–360`) lies outside the compiled theorem statements of
`arXiv:2407.12218v2`; every compiled definition, theorem, and asymptotic-limit remark in `main.tex`
is formalized here.

## Main declarations

* `Papers.arxiv_2407_12218.numJumps`, `Papers.arxiv_2407_12218.rightLeafDepth`,
  `Papers.arxiv_2407_12218.sumJumpDist`,
  `Papers.arxiv_2407_12218.sumJumpDist_add_rightLeafDepth`
* `Papers.arxiv_2407_12218.treeEnumSeries`,
  `Papers.arxiv_2407_12218.treeEnumSeries_eq_one_add_X_mul_sq`,
  `Papers.arxiv_2407_12218.coe_treeEnumSeriesQ_eq_div`
* `Papers.arxiv_2407_12218.trivariateJumpSeries`,
  `Papers.arxiv_2407_12218.trivariateJumpSeries_functional_eq`,
  `Papers.arxiv_2407_12218.eq_trivariateJumpSeries_of_functional_eq`,
  `Papers.arxiv_2407_12218.two_mul_denom_mul_trivariateJumpSeriesQ`,
  `Papers.arxiv_2407_12218.trivariateJumpSeriesLaurent_eq_div`
* `Papers.arxiv_2407_12218.jumpSeries`,
  `Papers.arxiv_2407_12218.two_mul_q_mul_X_mul_jumpSeriesQ`,
  `Papers.arxiv_2407_12218.jumpSeriesLaurent_eq_div`,
  `Papers.arxiv_2407_12218.coeff_eval_one_iterate_boxDeriv_jumpSeriesQ`
* `Papers.arxiv_2407_12218.rightDepthSeries`,
  `Papers.arxiv_2407_12218.rightDepthSeries_functional_eq`,
  `Papers.arxiv_2407_12218.denom_mul_rightDepthSeriesQ`,
  `Papers.arxiv_2407_12218.rightDepthSeriesLaurent_eq_div`
* `Papers.arxiv_2407_12218.jumpDistSeries`,
  `Papers.arxiv_2407_12218.denom_mul_jumpDistSeriesQ`,
  `Papers.arxiv_2407_12218.jumpDistSeriesLaurent_eq_div`
* `Papers.arxiv_2407_12218.expectation_numJumps`,
  `Papers.arxiv_2407_12218.variance_numJumps`, `Papers.arxiv_2407_12218.kurtosis_numJumps`,
  `Papers.arxiv_2407_12218.scaledCentralMoment_six_numJumps`,
  `Papers.arxiv_2407_12218.scaledCentralMoment_eight_numJumps`
* `Papers.arxiv_2407_12218.expectation_sumJumpDist`,
  `Papers.arxiv_2407_12218.variance_sumJumpDist`,
  `Papers.arxiv_2407_12218.skewness_sumJumpDist`,
  `Papers.arxiv_2407_12218.skewness_rightLeafDepth`,
  `Papers.arxiv_2407_12218.skewness_sumJumpDist_three_counterexample`,
  `Papers.arxiv_2407_12218.kurtosis_sumJumpDist`
* `Papers.arxiv_2407_12218.joint_moments_witness_four`

## Source correspondence

All line numbers refer to `main.tex` (`arXiv:2407.12218v2`):
* Definitions & Krandick's identity (lines 65–115): `Defs`.
* Weight-enumerators $W_0, W_1$, catalytic equation, uniqueness, and Theorems 0–1 (lines 119–165):
  `WeightEnumerators`.
* Theorems 2–6 and differential moment extraction (lines 155–252): `GeneratingFunctions`.
* Theorems 7.1–7.5 and Gaussian moment limits (lines 253–312): `Defs`, `JumpMoments`.
* Theorems 8.1–8.4 and asymptotic non-normality (lines 317–360): `JumpDistMoments`.

## Formalization Notes

* **Sign in Theorem 8.3 (`main.tex`, lines 340–346, `arXiv:2407.12218v2`)**: Theorem 8.3 states a
  positive radical expression tending to $3/2$ for the skewness of `sumJumpDist`, which is the
  skewness of `rightLeafDepth` (`skewness_rightLeafDepth`); since $JD(T) = n - D(T)$, the skewness
  of `sumJumpDist` has the opposite sign for all $n \ge 3$ and tends to $-3/2$
  (`skewness_sumJumpDist`, `skewness_sumJumpDist_three_counterexample`,
  `tendsto_skewness_sumJumpDist`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2407_12218

open Finset

/-- Joint intended-domain non-vacuity witness at `n = 4` (`14` planar binary trees with `4` internal
vertices), simultaneously instantiating positive variances and concrete closed-form evaluations for
all nine moment formulas of `numJumps` and `sumJumpDist`. -/
theorem joint_moments_witness_four :
    #(BinaryTree.treesOfNumNodesEq 4) = 14 ∧
    0 < variance numJumps 4 ∧
    0 < variance sumJumpDist 4 ∧
    expectation numJumps 4 = 3 / 2 ∧
    variance numJumps 4 = 15 / 28 ∧
    kurtosis numJumps 4 = 203 / 75 ∧
    scaledCentralMoment numJumps 6 4 = 2401 / 225 ∧
    scaledCentralMoment numJumps 8 4 = 750827 / 16875 ∧
    expectation sumJumpDist 4 = 2 ∧
    variance sumJumpDist 4 = 6 / 7 ∧
    skewness sumJumpDist 4 < 0 ∧
    (skewness sumJumpDist 4) ^ 2 = 7 / 24 ∧
    kurtosis sumJumpDist 4 = 7 / 3 := by
  have h14 : #(BinaryTree.treesOfNumNodesEq 4) = 14 := by
    rw [BinaryTree.treesOfNumNodesEq_card_eq_catalan]
    have h4 := succ_succ_mul_catalan_succ 3
    rw [catalan_three] at h4
    norm_num at h4
    omega
  have h1 : 1 ≤ (4 : ℕ) := by decide
  have h2 : 2 ≤ (4 : ℕ) := by decide
  have h3 : 3 ≤ (4 : ℕ) := by decide
  refine ⟨h14, variance_numJumps_pos h2, variance_sumJumpDist_pos h2,
    by rw [expectation_numJumps h1]; norm_num,
    by rw [variance_numJumps h1]; norm_num,
    by rw [kurtosis_numJumps h2]; norm_num,
    by rw [scaledCentralMoment_six_numJumps h2]; norm_num,
    by rw [scaledCentralMoment_eight_numJumps h2]; norm_num,
    by rw [expectation_sumJumpDist]; norm_num,
    by rw [variance_sumJumpDist]; norm_num,
    skewness_sumJumpDist_neg_of_three_le h3,
    by rw [skewness_sumJumpDist_sq h2]; norm_num,
    by rw [kurtosis_sumJumpDist h2]; norm_num⟩

end Papers.arxiv_2407_12218
