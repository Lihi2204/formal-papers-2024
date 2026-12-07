# On Integer Partitions and the Wilcoxon Rank-Sum Statistic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrew V. Sills, *On integer partitions and the Wilcoxon rank-sum
statistic* (`arXiv:2409.05741`, *Communications in Statistics - Theory and Methods*, 53(24),
8954–8963 (2024)).

## Formalization Notes

All line citations below refer to `main.tex` (`arXiv:2409.05741`,
published version in *Communications in Statistics - Theory and Methods*, 53(24), 8954–8963).
Routine notation or typographical slips (such as writing $n_1(n + 1)/2$ for $n_1(n_1 + 1)/2$ in
`main.tex:208`) are corrected silently in the formalization and are not listed as discrepancies.

### 1. Sample-index convention in Section 1 (`main.tex:102` vs. `main.tex:202–204`)

- **Compiled source**: `main.tex:102` defines Mann–Whitney's $U$-statistic as
  $$U := n_1 n_2 + \frac{n_2(n_2 + 1)}{2} - W,$$
  and `main.tex:202–204` takes $W$ to be the rank-sum of the first sample of size $n_1$. (The
  original definition in Mann–Whitney 1947, p. 51, pairs the term $n_2(n_2 + 1)/2$ with the
  rank-sum $W_2$ of the second sample of size $n_2$, or pairs the rank-sum $W_1$ of the first
  sample with $n_1(n_1 + 1)/2$ in $U = W_1 - n_1(n_1 + 1)/2$.)
- **Note**: When $n_1 \ne n_2$ and $W = W_1$ is the first-sample rank-sum,
  $n_1 n_2 + n_2(n_2 + 1)/2 - W_1$ disagrees with both directed Mann–Whitney statistics
  $U(x, y)$ (count of pairs with $y_j < x_i$, plus $\tfrac{1}{2}$ per tie) and $U(y, x)$
  (count of pairs with $x_i < y_j$, plus $\tfrac{1}{2}$ per tie).
- **Lean counterexample**: `Papers.arxiv_2409_05741.erratum1_mannWhitneyU_eq1_counterexample` in
  `Papers/arxiv_2409_05741/TiesAndUnconditional.lean` takes the continuous, tie-free samples
  $x = (1)$ ($n_1 = 1$) and $y = (2, 3)$ ($n_2 = 2$), giving $W(x, y) = 1$, $W(y, x) = 5$,
  $U(x, y) = 0$, $U(y, x) = 2$, and $1 \cdot 2 + 2(2 + 1)/2 - W(x, y) = 4 \notin \{0, 2\}$.
- **Amended formalization**: `mannWhitneyU_eq_wilcoxonRankSum_sub` and
  `mannWhitneyU_eq_sub_wilcoxonRankSum_swap` in `Papers/arxiv_2409_05741/NoTies.lean` (and
  `erratum1_repaired_identities` in `TiesAndUnconditional.lean`) give the consistent identities
  $$U(x, y) = W(x, y) - \frac{n_1(n_1 + 1)}{2} = n_1 n_2 + \frac{n_2(n_2 + 1)}{2} - W(y, x).$$

### 2. Derivative evaluation in Section 3.3 (`main.tex:419–428`)

- **Compiled source**: `main.tex:419–428` writes the null probability mass at $w$ as
  $$P(W = w) = \binom{n_1 + n_2}{n_1}^{-1} \frac{1}{\Gamma(w + 1)\, n_1!}
  \frac{\partial^w}{\partial q^w} \left[
  \frac{\partial^{n_1}}{\partial z^{n_1}} \left( \mathcal{E}(z, q)\Big|_{z = 0} \right)
  \right]_{q = 0},$$
  equivalently with $\binom{n_1+n_2}{n_1}^{-1}/n_1! = n_2! / (n_1 + n_2)!$, noting that the outer
  derivative is a fractional derivative when $w \notin \mathbb{Z}$. This display contains two
  distinct mathematical discrepancies:
  - **(a) Order of evaluation at $z = 0$**: Evaluating $\mathcal{E}(z, q)|_{z = 0} = 1$ before
    taking $\partial^{n_1} / \partial z^{n_1}$ differentiates a constant in $z$, yielding $0$ for
    every $n_1 \ge 1$.
  - **(b) Singular limit of $q$-derivatives at $q = 0$ when half-integer exponents occur**: After
    extracting the $z^{n_1}$-coefficient polynomial $P(q) = \sum_{m} c_m q^{m/2}$, lower
    half-odd-integer terms $q^{m/2}$ with $m$ odd and $m/2 < w$ do not vanish under an ordinary
    integer-order derivative $\partial^w / \partial q^w$ ($w \in \mathbb{N}$) or under a
    Riemann–Liouville fractional derivative anchored at $q = 0$ when an integer term $q^k$
    ($k \in \mathbb{N}$) has $k < w \notin \mathbb{Z}$; instead, the derivatives produce
    negative powers $q^{m/2 - w}$ or $q^{k - w}$ that diverge as $q \to 0^+$.
- **Lean counterexamples**:
  - For (a): `Papers.arxiv_2409_05741.erratum2a_eval_zero_before_deriv_vanishes` proves
    `(rankEulerPoly ℝ (midrankTwo z)).eval 0 = 1` and its $n_1$-th derivative vanishes for all
    $n_1 \ge 1$, and `erratum2a_ex32_witness` contrasts this $0$ with the true value
    $P(W = 5) = 1/5$ on the Section 3.2 sample `ex32Sample`.
  - For (b): On the Section 3.2 polynomial
    `ex32RankPolyReal(q) = 2 q^{7/2} + 2 q^5 + q^6 + 2 q^{13/2} + 2 q^{15/2} + q^9`,
    `ex32RankPolyReal_iteratedDeriv_five_no_limit` proves that the 5th ordinary derivative
    (corresponding to the genuine integer support point $w = 5$) diverges to $-\infty$ as
    $q \to 0^+$ (driven by the lower half-odd-integer term $q^{7/2}$), and
    `ex32RankPolyReal_rlDeriv_fifteen_halves_no_limit` proves that the Riemann–Liouville
    derivative of order $15/2$ anchored at $0$ (corresponding to $w = 15/2$) diverges to $+\infty$
    as $q \to 0^+$ (driven by the lower integer terms $2q^5 + q^6$).
- **Amended formalization**: Evaluating at $z = 0$ *after* taking the $n_1$-th $z$-derivative
  and replacing $q = x^2$ (as suggested in the remark at `main.tex:381–385`), the doubled
  generating polynomial is an ordinary polynomial in $(x, z)$, so extracting the $x^{2w}$-coefficient
  by $(2w)$-fold differentiation at $x = 0$ works uniformly for all integer and half-integer $w$:
  see `nullRankSumProb_half_eq_double_iterate_derivative_eval_zero` and
  `nullRankSumProb_half_eq_factorial_iterate_derivative_eval_zero` in
  `Papers/arxiv_2409_05741/TiesAndUnconditional.lean`.

## Source & Attribution

- **Title**: *On integer partitions and the Wilcoxon rank-sum statistic*
- **Author(s)**: Andrew V. Sills
- **Copyright**: Copyright © 2024 Andrew V. Sills (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.05741 (`arXiv:2409.05741v1`, `v1`); DOI: https://doi.org/10.1080/03610926.2024.2315297; *Communications in Statistics - Theory and Methods*, 53(24), 8954–8963 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, example, combinatorial generating-function identity, tie-adjusted
exact null law, moment formula, and unconditional tie-pattern mixture in
`main.tex` (Sections 1–5; prose computation/conclusion remarks
in Sections 4 and 6 contain no formal theorems) is formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Two mathematical statement discrepancies identified
during formalization (the sample-index convention in Section 1 and the order/point of evaluation
of derivatives in Section 3.3) are documented with compiling Lean counterexamples and repaired
statements in `## Formalization Notes`.

All paper-specific declarations live inside `namespace Papers.arxiv_2409_05741`, built on top
of the reusable combinatorial and nonparametric-statistics infrastructure in
`PaperLib.Combinatorics.Enumerative.RotheQBinomial`,
`PaperLib.Statistics.Nonparametric.RankSum.Basic`,
`PaperLib.Statistics.Nonparametric.RankSum.TiePatterns`, and
`PaperLib.Analysis.SpecialFunctions.FractionalDerivative`.

## Section-to-Module Mapping

| Source section (`main.tex`) | Content | Lean declarations & modules |
|:--- |:--- |:--- |
| Section 1 (`lines 74–131`) | Wilcoxon $W$ vs Mann–Whitney $U$ | `mannWhitneyU_eq_wilcoxonRankSum_sub`, `wilcoxonRankSum_eq_mannWhitneyU_add`, `mannWhitneyU_eq_sub_wilcoxonRankSum_swap`, `wilcoxonRankSum_add_swap`, `mannWhitneyU_eq_card_lt_of_injective` in `Papers/arxiv_2409_05741/NoTies.lean` (repaired Section 1 sign/index check in `TiesAndUnconditional.lean`) |
| Section 2.1 (`lines 143–170`) | Integer partitions, $p_3(5, \{1,2,3,4\})$, Gaussian $q$-binomial generating function | `card_partition_five`, `boundedLenCount_three_five_Icc_four`, `sum_boundedLenCount_mul_pow`, `sum_C_boundedLenCount_mul_X_pow`, `natDegree_polyQBinom_add`, `qBinom_mul_prod_one_sub_eq_prod_one_sub`, `prod_one_sub_div_one_sub_eq_qBinom` in `NoTies.lean` |
| Section 2.2 (`lines 172–192`) | Strict-partitions and MacMahon staircase-shift bijection | `card_distincts_five`, `strictExactLenCount_five_two_Icc_four`, `strictPartitionEquivBoundedLen`, `strictExactLenCount_Icc_eq_boundedLenCount_of_le`, `strictExactLenCount_Icc_eq_boundedLenCount` in `NoTies.lean` |
| Section 3.1 (`lines 196–313`) | Untied null distribution, Euler product, Rothe's $q$-binomial theorem, $(2,3)/(1,4)$ examples, symmetries, $E(W), E(W^2), \mathrm{Var}(W)$ | `untiedRankEquivIcc`, `midrank_sort_eq_add_one_of_injective`, `nullRankSumProb_of_injective`, `rothe_qBinomial`, `sum_nullRankSumProb_mul_pow_of_injective`, `rothe_qBinomial_eval_one`, `eulerProd_five_eq_middle_and_collected`, `nullRankSumProb_two_three_of_injective`, `nullRankSumProb_one_four_of_injective`, `nullRankSumProb_sub_eq_of_injective`, `nullRankSumProb_add_tri_eq_of_injective`, `nullRankSumProb_self_symm_of_injective`, `expectation_untied_eq`, `secondMoment_untied_eq`, `variance_untied_eq` in `NoTies.lean` |
| Section 3.2 (`lines 315–395`) | Tied worked example ($N=5, n_1=2$, ranks $(1,2.5,2.5,4,5)$), quasipartition doubling, moments | `ex32Sample`, `ex32Ranks`, `ex32RanksTwo`, `rankEulerPoly_ex32_expansion`, `rankEulerPoly_expansion_of_pattern11`, `rankSumCount_ex32_eq_quasipartitionCount`, `quasipartitionCount_double_ranks`, `nullRankSumProb_ex32_eq`, `ex32_moments_of_pattern11` in `Papers/arxiv_2409_05741/TiesAndUnconditional.lean` |
| Section 3.3 (`lines 397–441`) | General Euler product, iterated derivative extraction, tie-adjusted $E(W)$ and $\mathrm{Var}(W)$ | `rankEulerPoly_midrankTwo_coeff_z_eq_smul_iterate_derivative_eval_zero`, `nullRankSumProb_half_eq_double_iterate_derivative_eval_zero`, `nullRankSumProb_half_eq_factorial_iterate_derivative_eval_zero`, `null_expectation_rankSum_eq`, `null_variance_rankSum_eq` (plus formalization note witnesses) in `TiesAndUnconditional.lean` |
| Section 4 (`lines 443–455`) | Remarks on symbolic/C++ computation | Informal algorithmic remarks (no formal theorems) |
| Section 5 (`lines 457–563`) | Binary tie-pattern table ($N=5, n_1=2$), no-ties/uniform/symbolic unconditional null pmf | `fin5_pattern0`–`fin5_pattern15`, `nullRankSumProb_fin5_of_patternOfTuple`, `unconditionalRankSumProb_fin5_two_symbolic`, `unconditionalRankSumProb_fin5_two_sum_eq_one`, `unconditionalRankSumProb_fin5_no_ties`, `unconditionalRankSumProb_fin5_uniform` in `TiesAndUnconditional.lean` |
| Section 6 (`lines 565–578`) | Conclusion | Informal summary (no formal theorems) |
