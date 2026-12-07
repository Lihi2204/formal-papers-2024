# Sufficient Conditions for Solvability of Linear Diophantine Equations, and Frobenius Numbers

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eteri Samsonadze, *"Sufficient conditions for solvability of linear
Diophantine equations, and Frobenius numbers"* (`arXiv:2408.17266`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled text of
`Sufficient_conditions_for_solvability.tex` (`arXiv:2408.17266`, `v2`, 2024; source text revised
post-April 2025). Every discrepancy listed below is verified by a compiling Lean 4 counterexample on
positive coprime tuples satisfying all standing hypotheses of the paper in
[`Errata.lean`](Papers/arxiv_2408_17266/Errata.lean), paired with an amended theorem proved under standard Lean axioms.

### 1. Lower summation limit in the period-coefficient total-count identity

- **Source location**: Section 2, compiled display equation `(2.4)` (lines 126–128
  of `Sufficient_conditions_for_solvability.tex`).
- **Note**: The display equation writes
  $$\sum_{i=1}^{s} l_i = \frac{M^{n-1}}{a_1 a_2 \cdots a_n}$$
  starting at `i = 1` rather than `i = 0`. The text immediately following (line 130) refers to
  $l_0, l_1, \dots, l_s$, confirming that the `k = 0` term belongs in the sum.
- **Counterexample** (`erratum_sum_periodCoeff_lower_index` in [`Errata.lean`](Papers/arxiv_2408_17266/Errata.lean)):
  For $n = 2$, $(a_1, a_2) = (2, 3)$ ($M = 6$, $\gcd(2, 3) = 1$), and $r = 0$, the cutoff is
  $s = \lfloor 2 - (2 + 3 + 0)/6 \rfloor = 1 \ge 1$, the coefficients are $l_0 = 1$ and $l_1 = 0$,
  and $M^{n-1}/(a_1 a_2) = 1$. Thus $\sum_{k=1}^1 l_k = 0 \ne 1$, whereas $\sum_{k=0}^1 l_k = 1$.
- **Formalized statement**: `sum_periodCoeff_eq` and `sum_periodCoeff_mul_prod_eq` in
  [`PeriodDenumerant.lean`](Papers/arxiv_2408_17266/PeriodDenumerant.lean), summing over $k \in \{0, \dots, s\}$.

### 2. Sign in the parenthetical side-condition equivalence of Proposition 2.3

- **Source location**: Section 2, Proposition 2.3 (lines 169–178 of
  `Sufficient_conditions_for_solvability.tex`).
- **Note**: Proposition 2.3 states the condition
  $$\sum_{i=1}^{n} a_i \ge (n - 2) M - 2 \quad \text{(or, equivalently, } (n - 1) M - \sum_{i=1}^{n} a_i \le M - 2 \text{)}.$$
  The two inequalities are not equivalent: $(n - 1) M - \sum_{i=1}^n a_i \le M - 2$ is equivalent
  to $\sum_{i=1}^n a_i \ge (n - 2) M + 2$ (as stated in Section 1, lines 86–87), not
  $(n - 2) M - 2$.
- **Counterexample** (`erratum_prop_2_3_side_condition_equivalence` in [`Errata.lean`](Papers/arxiv_2408_17266/Errata.lean)):
  For $n = 3$ and $(a_1, a_2, a_3) = (3, 4, 6)$ (distinct integers $\ge 3$, $\gcd(3, 4, 6) = 1$,
  $M = 12$, $\sum a_i = 13$), $(n - 2) M - 2 = 10 \le 13$ holds, whereas
  $(n - 1) M - \sum a_i = 11 \not\le 10 = M - 2$.
- **Formalized statement**: `sum_ge_add_two_iff_sub_le` in
  [`PeriodDenumerant.lean`](Papers/arxiv_2408_17266/PeriodDenumerant.lean) proves the exact equivalence with `+ 2`.
  Furthermore, `isSolvable_of_gt_pred_mul_sub_sum` in
  [`PeriodDenumerant.lean`](Papers/arxiv_2408_17266/PeriodDenumerant.lean) proves that the solvability conclusion for
  $b > (n - 1) M - \sum_{i=1}^n a_i$ holds unconditionally for all positive coprime tuples without
  requiring either side condition.

### 3. Parity case in the three-variable specialization of Proposition 2.11

- **Source location**: Section 1 (lines 94–95) and Section 2, Proposition 2.11 (lines 331–336 of
  `Sufficient_conditions_for_solvability.tex`).
- **Note**: As a specialization of $g(2k, a_2 k, \dots, a_{n-1} k, a_n) = k(c - 2) + a_n(k - 1)$
  (where $c$ is the smallest odd integer among $a_2, \dots, a_n$), the source states
  $$g(2k, ak, b) = k(c - 2) + b(k - 1)$$
  for $(2k, ak, b) = 1$, specifying "$c = b$ if $a$ is even, and $c = \min(a, b)$ otherwise."
  When $k$ and $a$ are both odd and $b$ is even with $b < a$, the condition $(2k, ak, b) = 1$ can
  still hold, yet $b$ is even, so the smallest odd number among $a, b$ is $a$ rather than
  $\min(a, b) = b$.
- **Counterexample** (`erratum_two_mul_three_even_b` in [`Errata.lean`](Papers/arxiv_2408_17266/Errata.lean)):
  For $(k, a, b) = (3, 7, 4)$, the triple $(2k, ak, b) = (6, 21, 4)$ consists of distinct positive
  coprime integers ($\gcd(6, 21, 4) = 1$). Since $a = 7$ is odd, taking $c = \min(7, 4) = 4$ gives
  $3(4 - 2) + 4(3 - 1) = 14$, whereas $g(6, 21, 4) = 23$ (matching $c = 7$:
  $3(7 - 2) + 4(3 - 1) = 23$).
- **Formalized statement**: `frobeniusNumber_two_mul_three` in
  [`FrobeniusFormulas.lean`](Papers/arxiv_2408_17266/FrobeniusFormulas.lean) proves the unconditional formula using
  `c = if Even a then b else if Even b then a else min a b`, while
  `frobeniusNumber_two_mul_three_of_odd` (assuming `Odd b`) and
  `frobeniusNumber_two_mul_three_of_even_k` (assuming `Even k`) give sharp conditions under which
  the simpler formula with `c = if Even a then b else min a b` holds.

## Source & Attribution

- **Title**: *Sufficient conditions for solvability of linear Diophantine equations, and Frobenius
  numbers*
- **Author(s)**: Eteri Samsonadze
- **Copyright**: Copyright © 2024 Eteri Samsonadze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.17266 (`arXiv:2408.17266v2`, `v2`);
  arXiv `math.NT` (August 2024; source text revised post-April 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (created
  in February 2026) are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

This formalization covers every compiled definition, theorem, proposition, example, and cited
supporting formula in `Sufficient_conditions_for_solvability.tex`
(Sections 1–2), including self-contained proofs of the periodic denumerant expansion, the
Johnson–Brauer–Shockley scaling law, Selmer's generalized arithmetic-progression formula, and the
binary parity recurrence for Sylvester's denumerant. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms. Three statement
discrepancies in the compiled source text are documented, witnessed by compiling counterexamples,
and proved in amended form in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2408_17266/Errata.lean).

All declarations live inside `namespace Papers.arxiv_2408_17266` and are stated on the shared
numerical-semigroup carrier `AddSubmonoid.numericalFrobenius` / `AddSubmonoid.IsNumericalSemigroup`
(with bridges to `FrobeniusNumber` and `Nat.frobeniusConductor`).

## Module Map

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2408_17266/Defs.lean) | Equations `(1.1)`/`(2.1)`, $P(b)$, Frobenius number $g(a_1,\dots,a_n)$ | `solutionSet`, `IsSolvable`, `denumerant`, `tupleGcd`, `tupleLcm`, `frobeniusNumber`, `isGreatest_not_isSolvable_frobeniusNumber`, `mathlib_frobeniusNumber_toNat` |
| [`CoprimeAndScaling.lean`](Papers/arxiv_2408_17266/CoprimeAndScaling.lean) | Two-variable Sylvester–Brauer formula, Propositions 2.5–2.8, Theorem 2.18 | `frobeniusNumber_pair`, `isSolvable_of_exists_coprime_pair`, `frobeniusNumber_le_of_coprime_pair`, `frobeniusNumber_lt_tupleLcm_of_coprime_pair`, `frobeniusNumber_eq_prefix_of_gt`, `isSolvable_of_gcd_pair_mul`, `isSolvable_of_gcd_pair_eq_two_even` |
| [`PeriodDenumerant.lean`](Papers/arxiv_2408_17266/PeriodDenumerant.lean) | Periodic denumerant expansion, Theorem 2.1, Propositions 2.2–2.3, two-variable cutoff, Examples 2.4 & 2.9 | `periodBoxSet`, `periodCoeff`, `periodCutoff`, `denumerant_eq_sum_periodCoeff`, `sum_periodCoeff_eq`, `isSolvable_of_floor_div_ge`, `isSolvable_of_ge_mul_sub_sum`, `isSolvable_of_ge_pred_mul_tupleLcm`, `isSolvable_of_gt_pred_mul_sub_sum`, `frobeniusNumber_six_seventy_105_317` |
| [`FrobeniusFormulas.lean`](Papers/arxiv_2408_17266/FrobeniusFormulas.lean) | Propositions 2.10–2.11, Example 2.12, Propositions 2.13–2.14, Theorem 2.15, Example 2.16, Proposition 2.17, Selmer remark | `minOddEntry`, `frobeniusNumber_two_cons`, `frobeniusNumber_snoc_mul`, `frobeniusNumber_two_mul_prefix`, `frobeniusNumber_two_mul_three`, `frobeniusNumber_Icc_pair`, `frobeniusNumber_eq_first_sub_one_of_monotone`, `frobeniusNumber_range_ge`, `frobeniusNumber_selmer_ap` |
| [`RecurrentMethod.lean`](Papers/arxiv_2408_17266/RecurrentMethod.lean) | Theorem 2.19, Proposition 2.20, sets $T, D, C, D', C'$, Theorem 2.21, Proposition 2.22, Example 2.23 | `subsetDenumerant`, `denumerant_even_eq_sum`, `denumerant_odd_eq_sum`, `subsetSumSet`, `halfEvenSubsetSums`, `halfOddSubsetSums`, `isSolvable_even_iff_exists_halfEven`, `isSolvable_odd_iff_exists_halfOdd`, `not_isSolvable_of_lt_two_mul_min_of_notMem`, `frobeniusNumber_six_eight_11_13_15` |
| [`Errata.lean`](Papers/arxiv_2408_17266/Errata.lean) | Counterexamples for the three source statement discrepancies | `erratum_sum_periodCoeff_lower_index`, `erratum_prop_2_3_side_condition_equivalence`, `erratum_two_mul_three_even_b` |
| [`../arxiv-2408.17266.lean`](Papers/arxiv_2408_17266/) | Top-level re-export umbrella | Imports all six modules above |
