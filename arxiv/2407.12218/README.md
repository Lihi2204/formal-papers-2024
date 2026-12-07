# Exploring Werner Krandick's Binary Tree Jump Statistics (`arXiv:2407.12218v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Shalosh B. Ekhad and Doron Zeilberger, *Exploring Werner Krandick's Binary Tree Jump Statistics* (`arXiv:2407.12218v2`, `main.tex`).

## Formalization Notes

All references below are to the compiled Plain TeX source `main.tex`
of Shalosh B. Ekhad and Doron Zeilberger, *Exploring Werner Krandick's Binary Tree Jump Statistics*,
`arXiv:2407.12218v2` (dated August 23, 2024).

### 1. Sign of the Skewness of `JD` in Theorem 8.3 (`main.tex`, lines 340–346, `arXiv:2407.12218v2`)

- **Compiled source statement**: Theorem 8.3 states that the skewness (scaled third moment about the
  mean) of the sum-of-jump-distances statistic $JD$ among all full binary trees with $n$ internal
  vertices is
  $$\frac{3\sqrt{2}\,\sqrt{\frac{\left(n^3 - n^2 - 8n + 12\right) n}{2n^4 + 15n^3 + 23n^2 - 24n - 16}}}{2},$$
  and notes that this expression converges to $\frac{3}{2}$ as $n \to \infty$, so $JD$ is not
  asymptotically normal (since asymptotic normality requires limiting skewness $0$).
- **Note**: Under the standard definition of skewness
  $\gamma_1(JD_n) = \mathbb{E}[(JD - \mathbb{E}[JD])^3] / \mathrm{Var}(JD)^{3/2}$, the printed
  expression is nonnegative for every $n \ge 2$, whereas the third central moment of $JD$ on full
  binary trees with $n$ internal vertices is
  $$\mu_3(JD_n) = -\frac{6 n^2 (2n + 1)(n - 1)(n - 2)}{(n + 2)^3 (n + 3)(n + 4)},$$
  which vanishes at $n = 2$ and is strictly negative for every $n \ge 3$. For example, at $n = 3$
  there are $5$ full binary trees (`BinaryTree.treesOfNumNodesEq 3`), on which $JD$ takes the values
  $2, 2, 1, 1, 0$, giving $\mathbb{E}[JD] = \frac{6}{5}$, $\mathrm{Var}(JD) = \frac{14}{25} > 0$,
  and $\mu_3(JD_3) = -\frac{18}{125} < 0$, so
  $\gamma_1(JD_3) = -\frac{3\sqrt{2}}{2}\sqrt{\frac{9}{343}} < 0$ rather than
  $+\frac{3\sqrt{2}}{2}\sqrt{\frac{9}{343}}$. Algebraically, this sign flip arises in two natural
  ways: (i) by Krandick's identity $JD(T) = n - D(T)$, the auxiliary rightmost-leaf depth $D(T)$ has
  positive skewness equal to the printed formula (converging to $+\frac{3}{2}$), while reflection
  negates odd central moments; and (ii) folding the factor $-\frac{n - 2}{n + 4}$ inside the
  principal square root via $\left(-\frac{n - 2}{n + 4}\right)^2 = \frac{(n - 2)^2}{(n + 4)^2}$
  produces the numerator $(n - 2)^2(n + 3) = n^3 - n^2 - 8n + 12$ while selecting the positive
  radical branch for $n > 2$. Because $-\frac{3}{2} \neq 0$, the paper's qualitative conclusion
  that $JD$ is not asymptotically normal remains completely valid.
- **Lean counterexample on genuine carriers**:
  `Papers.arxiv_2407_12218.skewness_sumJumpDist_three_counterexample` (and for all $n \ge 3$,
  `Papers.arxiv_2407_12218.skewness_sumJumpDist_neg_of_three_le`) in
  `Papers/arxiv_2407_12218/JumpDistMoments.lean`.
- **Amended Lean theorems**:
  `Papers.arxiv_2407_12218.skewness_sumJumpDist` (negated radical for $n \ge 2$),
  `Papers.arxiv_2407_12218.tendsto_skewness_sumJumpDist` (limit $-\frac{3}{2}$),
  `Papers.arxiv_2407_12218.not_tendsto_skewness_sumJumpDist_zero` (non-vanishing limiting skewness),
  `Papers.arxiv_2407_12218.skewness_sumJumpDist_sq` (squared skewness identity), and
  `Papers.arxiv_2407_12218.skewness_rightLeafDepth` (positive radical for $D(T)$) in
  `Papers/arxiv_2407_12218/JumpDistMoments.lean`.

## Source & Attribution

- **Title**: Exploring Werner Krandick's Binary Tree Jump Statistics
- **Authors**: Shalosh B. Ekhad and Doron Zeilberger
- **Copyright**: Copyright © 2024 Shalosh B. Ekhad and Doron Zeilberger (retained under the source license).
- **Source**: https://arxiv.org/abs/2407.12218 (formalized version: `arXiv:2407.12218v2`, dated August 23, 2024; first version July 16, 2024).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 Legal Code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2407_12218.lean` and `Papers/arxiv_2407_12218/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2407.12218v2`, translating the source definitions, functional equations, generating-function identities, and moment theorems into machine-checked Lean 4 proofs (including the sign correction in Theorem 8.3 noted in `## Formalization Notes`). No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Covers every compiled definition, functional equation, radical weight-enumerator identity (Theorems 0–6), differential moment-extraction formula, explicit rational/radical moment formula (Theorems 7.1–7.5 and Theorems 8.1–8.4), and asymptotic limit remark in `main.tex` (`arXiv:2407.12218v2`). Passing prose links to external Maple output files (`oKrandick1.txt`, `oKrandick2.txt` for 10th-moment transcripts) and the separate asymptotic-normality preprint by Stephen Melczer and Tiadora Ruza (`lines 260–263`, `313–315`, `358–360`) are external references rather than theorems of `main.tex`.
- **Non-degeneracy domain bounds**: Following Krandick [K, Theorem 11], the expectation and variance formulas for $J(T)$ (`expectation_numJumps`, `variance_numJumps`) make explicit `1 ≤ n` alongside exact `@[simp]` evaluations at $n = 0$; scaled central moments (`kurtosis_numJumps`, `scaledCentralMoment_six_numJumps`, `scaledCentralMoment_eight_numJumps`, `skewness_sumJumpDist`, `kurtosis_sumJumpDist`) make explicit `2 ≤ n`, where $\mathrm{Var} > 0$.
- **Formalization notes**: One sign discrepancy in Theorem 8.3 (`skewness_sumJumpDist`, where $JD(T) = n - D(T)$ has negative skewness converging to $-\frac{3}{2}$ for $n \ge 3$ while $D(T)$ attains the printed positive sign $+\frac{3}{2}$); see `## Formalization Notes`.

## Module Structure

All paper-specific declarations live in `namespace Papers.arxiv_2407_12218` and are exported via [`Papers/arxiv_2407_12218.lean`](Papers/arxiv_2407_12218/Umbrella.lean) (`Papers.arxiv_2407_12218`), building on `Mathlib` (`BinaryTree Unit`, `BinaryTree.treesOfNumNodesEq`, `catalan`, `PowerSeries`, `PowerSeries.WithPiTopology`, `LaurentSeries`) and `PaperLib` (`PaperLib.Combinatorics.PlanarBinaryTree.OverUnder`, `PaperLib.RingTheory.PowerSeries.Sqrt`).

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2407_12218/Defs.lean) | Definitions & Moment Setup (lines 65–115, 135–140, 234–257) | `numJumps`, `rightLeafDepth`, `sumJumpDist`, `sumJumpDist_add_rightLeafDepth`, `numJumps_eq_rightLeafExcess`, `numJumps_add_numJumps_mirror`, `catalan_cast_eq_factorial_div`, `statPowerSum`, `rawMoment`, `expectation`, `centralMoment`, `variance`, `stdDev`, `scaledCentralMoment`, `skewness`, `kurtosis`, `expectation_numJumps`, `centralMoment_numJumps_odd_eq_zero`, `scaledCentralMoment_numJumps_odd_eq_zero` |
| [`WeightEnumerators.lean`](Papers/arxiv_2407_12218/WeightEnumerators.lean) | Weight-Enumerators $W_0, W_1$, Catalytic Equation & Discriminant (lines 119–165) | `treeMonomial`, `treeGeneratingSeries`, `hasSum_treeMonomial`, `tsum_treeMonomial`, `treeEnumSeries`, `treeEnumSeries_eq_one_add_X_mul_sq`, `coe_treeEnumSeriesQ_eq_div`, `trivariateJumpSeries`, `trivariateJumpSeries_functional_eq`, `eq_trivariateJumpSeries_of_functional_eq`, `jumpDiscriminant`, `trivariateRadical` |
| [`GeneratingFunctions.lean`](Papers/arxiv_2407_12218/GeneratingFunctions.lean) | Theorems 2–6, Laurent Fractions, Differential Extraction & Taylor Shifts (lines 155–252) | `two_mul_denom_mul_trivariateJumpSeriesQ`, `trivariateJumpSeriesLaurent_eq_div`, `jumpSeries`, `two_mul_q_mul_X_mul_jumpSeriesQ`, `jumpSeriesLaurent_eq_div`, `coeff_eval_one_iterate_boxDeriv_jumpSeriesQ`, `jumpSeriesShifted`, `rightDepthSeries`, `rightDepthSeries_functional_eq`, `denom_mul_rightDepthSeriesQ`, `rightDepthSeriesLaurent_eq_div`, `rightDepthSeriesShifted`, `jumpDistSeries`, `denom_mul_jumpDistSeriesQ`, `jumpDistSeriesLaurent_eq_div` |
| [`JumpMoments.lean`](Papers/arxiv_2407_12218/JumpMoments.lean) | Theorems 7.1–7.5 & Gaussian Limits (lines 272–312) | `expectation_numJumps_real`, `variance_numJumps`, `variance_numJumps_pos`, `kurtosis_numJumps`, `tendsto_kurtosis_numJumps`, `scaledCentralMoment_six_numJumps`, `tendsto_scaledCentralMoment_six_numJumps`, `scaledCentralMoment_eight_numJumps`, `tendsto_scaledCentralMoment_eight_numJumps` |
| [`JumpDistMoments.lean`](Papers/arxiv_2407_12218/JumpDistMoments.lean) | Theorems 8.1–8.4, Repaired Skewness Sign & Limits (lines 317–360) | `expectation_sumJumpDist`, `variance_sumJumpDist`, `tendsto_variance_sumJumpDist`, `tendsto_stdDev_sumJumpDist`, `centralMoment_three_sumJumpDist`, `skewness_sumJumpDist`, `skewness_rightLeafDepth`, `skewness_sumJumpDist_sq`, `skewness_sumJumpDist_three_counterexample`, `tendsto_skewness_sumJumpDist`, `not_tendsto_skewness_sumJumpDist_zero`, `kurtosis_sumJumpDist`, `tendsto_kurtosis_sumJumpDist` |
| [`../arxiv_2407_12218.lean`](Papers/arxiv_2407_12218/Umbrella.lean) | Root Export & Joint Witness (`n = 4`) | `joint_moments_witness_four` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2407_12218
lake exe axioms --module Papers.arxiv_2407_12218
```
