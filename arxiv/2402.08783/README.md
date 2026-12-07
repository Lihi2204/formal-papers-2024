# Formalization of arXiv:2402.08783v2 — *Remarks on MacMahon's $q$-series*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Remarks on MacMahon's q-series*
- **Author(s)**: Ken Ono and Ajit Singh
- **Copyright**: Copyright © 2024 Ken Ono and Ajit Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08783 (`arXiv:2402.08783v2`); Journal of Combinatorial Theory, Series A
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory provides a `sorry`-free Lean 4 formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of Ken Ono and Ajit Singh, *Remarks on MacMahon's
$q$-series* (`arXiv:2402.08783v2`), exported via
`Papers/arxiv_2402_08783.lean` (`namespace Papers.arxiv_2402_08783`).

1. **Reusable Part-Multiplicity & Overpartition Modules (`PaperLib.Combinatorics`)**:
   - `PaperLib.Combinatorics.PartMultiplicity.Basic`, `GeneratingSeries`, `BivariateJacobi`,
     `DivisorSums`, and `Analytic` develop `Nat.Partition.partMultProd`, `Nat.Partition.partMultSumOn`,
     `Nat.Partition.partMultSum` ($\mathfrak{m}(k; n)$), `Nat.Partition.oddPartMultSum`
     ($\mathfrak{m}_{\mathrm{odd}}(k; n)$), the strict-chain bijection
     `Nat.Partition.strictChainDecompEquiv`, polynomial growth bounds, dynamic-programming
     evaluators, formal strict-chain rational expansions in `PowerSeries.WithPiTopology`, the
     elementary-symmetric infinite product (`PowerSeries.elemSymmSeries`), bivariate Laurent–Jacobi
     and Chebyshev identities, MacMahon's $k = 2$ divisor-sum formula
     (`Nat.Partition.eight_mul_partMultSum_two_int`), unit-disc analytic strict-chain series, and
     three-colored partition Jacobi cube reciprocity.
   - `PaperLib.Combinatorics.Overpartition.Analytic` establishes the parity-weighted partition
     bridge (`Nat.Partition.overpartitionCount_eq_weightedPartitionCount`), the alternating
     square-theta product (`QSeries.tsum_neg_one_zpow_mul_pow_natAbs_sq_eq_qPochhammerInf`), and
     unit-disc overpartition reciprocity
     (`Nat.Partition.tsum_overpartitionCount_eq_one_div_qPochhammerInf_even_mul_odd_sq`).
2. **MacMahon's $A_k(q)$ and 3-Colored Partitions (`Papers/arxiv_2402_08783/ThreeColorPartitions.lean`)**:
   - Formalizes Eq. (1.1), Eq. (1.2), MacMahon's $A_1(q)$ and $A_2(q)$ divisor-sum formulas,
     and Eq. (1.5) both formally in `R⟦X⟧` and analytically on $\lVert q \rVert < 1$ over
     arbitrary complete normed fields `𝕜` (with $A_0 = 1$ at $k = 0$ and positive-integer `ℕ+`
     summations for $1 \le k$).
   - Proves the bivariate triangular-theta identity (`bivariate_threeColored_jacobi`), Theorem 1.1
     (`inv_qPochhammerInf_cube_eq_zpow_neg_tri_mul_tsum_choose_from` on
     $0 < \lVert q \rVert < 1$ together with unpunctured shifted forms valid at $q = 0$), shifted
     exponent divisibility and asymptotics (Eq. (1.3) and Eq. (1.4)), Corollary 1.2
     (`isBigO_inv_qPochhammerInf_cube_sub_zpow_neg_tri_mul_sum_choose`
     and `threeColoredPartition_eq_sum_choose_mul_partMultSum_of_lt`), the $(k = 100, j = 2)$
     example, initial expansions of $A_0, \dots, A_5$, and formal witnesses for the two Section 1
     typographical notes documented below.
3. **MacMahon's $C_k(q)$ and Overpartitions (`Papers/arxiv_2402_08783/Overpartitions.lean`)**:
   - Formalizes Eq. (1.6), $C_0 := 1$, Eq. (1.7), and square-theta low-degree
     coefficients over `R⟦X⟧` and `𝕜`.
   - Proves the bivariate square-theta identity (`bivariate_overpartition_jacobi`), Theorem 1.3
     (parts (1) and (2): `isBigO_zpow_neg_sq_mul_oddPartMultSeriesEval_sub_inv_qPochhammerInf`,
     `inv_qPochhammerInf_even_mul_odd_sq_eq_zpow_neg_sq_mul_tsum_choose_from`, and unpunctured
     forms), leading-exponent shifts (`X_pow_shift_dvd_oddPartMultSeries_add`,
     `isBigO_zpow_neg_sq_mul_oddPartMultSeriesEval_add`), Corollary 1.4
     (`isBigO_inv_qPochhammerInf_sub_zpow_neg_sq_mul_sum_choose` and
     `overpartitionCount_eq_sum_choose_mul_oddPartMultSum_of_lt`), and the $(k = 100, j = 2)$
     overpartition example.

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2402.08783v2`) | Primary Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Eq. (1.1), Eq. (1.2), and $A_0 \dots A_5$ (Section 1) | `PartMultiplicity/*`, `ThreeColorPartitions.lean` | `Nat.Partition.partMultSeries_zero`, `Nat.Partition.partMultSeries_eq_tsum`, `Nat.Partition.tsum_strictChain_div_eq_partMultSeriesEval`, `Nat.Partition.tsum_strictChain_mul_pow_eq_partMultSeriesEval`, `hasSum_partMultSeries_pnat`, `partMultSeries_low_coeffs` |
| $A_1(q)$, $A_2(q)$ divisor sums (Section 1) | `DivisorSums.lean`, `ThreeColorPartitions.lean` | `Nat.Partition.partMultSeries_one`, `Nat.Partition.partMultSeriesEval_one`, `eight_mul_partMultSeries_two`, `partMultSeries_two_eq_one_eighth_mk`, `eight_mul_partMultSeriesEval_two`, `partMultSeriesEval_two_eq_one_eighth_tsum`, `errata_line213_constant_term`, `errata_line214_missing_q_pow_not_summable` |
| Eq. (1.3) (asymptotic limit for $A_k(q)$, Section 1) | `ThreeColorPartitions.lean` | `X_pow_dvd_partMultSeries_sub_pow_tri_mul_threeColoredSeries`, `isBigO_shiftedPartMultSeriesEval_sub_inv_qPochhammerInf_cube`, `isBigO_zpow_neg_tri_mul_partMultSeriesEval_sub_inv_qPochhammerInf_cube` |
| Theorem 1.1 (Sections 1 & 2.1) | `ThreeColorPartitions.lean` | `bivariate_threeColored_jacobi`, `threeColoredPartition_eq_sum_choose_mul_partMultSum`, `pow_tri_mul_threeColoredSeries_eq_tsum_choose`, `pow_tri_div_qPochhammerInf_cube_eq_tsum_choose`, `inv_qPochhammerInf_cube_eq_zpow_neg_tri_mul_tsum_choose_from`, `inv_qPochhammerInf_cube_eq_zpow_neg_tri_mul_tsum_choose_all` |
| Eq. (1.4) and Eq. (1.5) (Section 1) | `ThreeColorPartitions.lean` | `X_pow_shift_dvd_partMultSeries_add`, `isBigO_zpow_neg_tri_mul_partMultSeriesEval_add`, `Nat.Partition.tsum_card_threeColoredPartition_eq_one_div_qPochhammerInf_cube`, `threeColoredPartition_low_coeffs` |
| Corollary 1.2 and $k = 100, j = 2$ Example (Sections 1 & 2.1) | `ThreeColorPartitions.lean` | `threeColoredPartition_eq_sum_choose_mul_partMultSum_of_lt`, `isBigO_inv_qPochhammerInf_cube_sub_zpow_neg_tri_mul_sum_choose`, `example_100_2_threeColoredPartition`, `example_100_2_threeColored_formal_X_pow_dvd`, `example_100_2_threeColored_isBigO`, `example_1_1_threeColored_small_values_decide` |
| Eq. (1.6) and $C_0 := 1$ (Section 1) | `PartMultiplicity/*`, `Overpartitions.lean` | `Nat.Partition.oddPartMultSeries_zero`, `Nat.Partition.oddPartMultSeriesEval_zero`, `Nat.Partition.oddPartMultSeries_eq_tsum`, `Nat.Partition.tsum_strictChain_div_eq_oddPartMultSeriesEval`, `Nat.Partition.tsum_strictChain_mul_pow_eq_oddPartMultSeriesEval`, `hasSum_oddPartMultSeries_pnat` |
| Theorem 1.3, parts (1) & (2) (Sections 1 & 2.2) | `Overpartitions.lean` | `bivariate_overpartition_jacobi`, `overpartitionCount_eq_sum_choose_mul_oddPartMultSum`, `pow_sq_mul_overpartitionSeries_eq_tsum_choose`, `inv_qPochhammerInf_even_mul_odd_sq_eq_zpow_neg_sq_mul_tsum_choose_from`, `inv_qPochhammerInf_even_mul_odd_sq_eq_zpow_neg_sq_mul_tsum_choose_all`, `isBigO_zpow_neg_sq_mul_oddPartMultSeriesEval_sub_inv_qPochhammerInf` |
| Theta identities and Eq. (1.7) (Section 1) | `Overpartition/Analytic.lean`, `Overpartitions.lean` | `jacobiCubeSeries_low_coeffs_ten`, `expand_two_pentagonal_mul_odd_eq_tsum_neg_one_sq`, `square_theta_low_coeffs`, `Nat.Partition.tsum_overpartitionCount_eq_one_div_qPochhammerInf_even_mul_odd_sq`, `overpartitionSeries_low_coeffs` |
| Corollary 1.4 and $k = 100, j = 2$ Example (Sections 1 & 2.2) | `Overpartitions.lean` | `overpartitionCount_eq_sum_choose_mul_oddPartMultSum_of_lt`, `X_pow_shift_dvd_oddPartMultSeries_add`, `isBigO_zpow_neg_sq_mul_oddPartMultSeriesEval_add`, `isBigO_inv_qPochhammerInf_sub_zpow_neg_sq_mul_sum_choose`, `example_100_2_overpartitionCount`, `example_100_2_formal_X_pow_dvd`, `example_100_2_isBigO` |

## Module Breakdown

| Module | Role |
| :--- | :--- |
| `PaperLib/Combinatorics/Overpartition/Analytic.lean` | Parity-weight bridge, alternating square-theta series, unit-disc overpartition reciprocity |
| `PaperLib/Combinatorics/PartMultiplicity/Basic.lean` | Part-multiplicity products/sums, strict-chain bijection, polynomial bounds, DP evaluators |
| `PaperLib/Combinatorics/PartMultiplicity/GeneratingSeries.lean` | Formal series $A_k(X)$, $C_k(X)$, strict-chain rational sums, elementary-symmetric products |
| `PaperLib/Combinatorics/PartMultiplicity/BivariateJacobi.lean` | Bivariate Laurent–Jacobi and Chebyshev generating identities |
| `PaperLib/Combinatorics/PartMultiplicity/DivisorSums.lean` | MacMahon's $k = 2$ divisor-sum formula and Ramanujan's $\sigma_1$ convolution |
| `PaperLib/Combinatorics/PartMultiplicity/Analytic.lean` | Unit-disc analytic series $A_k(q)$, $C_k(q)$, strict-chain fractions, 3-color reciprocity |
| `Papers/arxiv_2402_08783/ThreeColorPartitions.lean` | Theorems and corollaries for $A_k(q)$ and 3-colored partitions $p_3(n)$ |
| `Papers/arxiv_2402_08783/Overpartitions.lean` | Theorems and corollaries for $C_k(q)$ and overpartitions $\overline{p}(n)$ |
| `Papers/arxiv_2402_08783.lean` | Top-level paper module |

## Formalization Notes

During formalization of the introductory displays in Section 1 of `arXiv:2402.08783v2`
(`main.tex`, lines 213–214), two minor typographical slips in the displayed expansions of
$A_1(q)$ and $A_2(q)$ were identified. Neither affects any theorem or proof in the paper;
both are recorded below together with their compiling Lean 4 witnesses (proved under standard
Lean axioms) and the intended identities formalized in this repository.

### 1. Leading Term in the Section 1 Display of $A_1(q)$ (`main.tex:213`)

- **Source location**: Section 1 (Introduction and Statement of Results), unnumbered divisor-sum display (`main.tex`, line 213).
- **Mathematical note**: Line 213 displays
  $$
  A_1(q) = \sum_{n=1}^{\infty} \sigma_1(n) q^n = 1 + 3q^2 + 4q^3 + 7q^4 + 6q^5 + \dots,
  $$
  printing a constant term $1$ in place of the linear term $q = \sigma_1(1) q^1$. Because
  $\mathfrak{m}(1; 0) = 0$ (no partition of $0$ has $1$ distinct part size) and
  $\mathfrak{m}(1; 1) = \sigma_1(1) = 1$, the constant term of $A_1(q)$ is $0$ (in particular
  $A_1(0) = 0$) and the coefficient of $q^1$ is $1$. The subsequent display in Section 1
  (`main.tex`, line 228) prints the intended expansion
  $A_1(q) = q + 3q^2 + 4q^3 + 7q^4 + 6q^5 + \dots$.
- **Compiling Lean witness** (`Papers/arxiv_2402_08783/ThreeColorPartitions.lean`):
  `Papers.arxiv_2402_08783.errata_line213_constant_term`, proving
  `(partMultSeries ℤ 1).coeff 0 = 0 ∧ (partMultSeries ℤ 1).coeff 1 = 1 ∧ partMultSeriesEval 1 (0 : ℝ) = 0`.
- **Formalized identities**:
  - `Nat.Partition.partMultSeries_one` and `Nat.Partition.partMultSeriesEval_one`
    ($A_1(X) = \sum_{n=0}^{\infty} \sigma_1(n) X^n$ and $A_1(q) = \sum_{n \in \mathbb{N}_+} \sigma_1(n) q^n$),
  - `Papers.arxiv_2402_08783.hasSum_partMultSeries_pnat` and
    `Papers.arxiv_2402_08783.hasSum_partMultSeriesEval_pnat`,
  - `Papers.arxiv_2402_08783.partMultSeries_low_coeffs` (verifying coefficients `1, 3, 4, 7, 6`
    at degrees `1, 2, 3, 4, 5`).

### 2. Omitted $q^n$ Factor in the Section 1 Display of $A_2(q)$ (`main.tex:214`)

- **Source location**: Section 1 (Introduction and Statement of Results), unnumbered divisor-sum display (`main.tex`, line 214).
- **Mathematical note**: Line 214 displays
  $$
  A_2(q) = \frac{1}{8} \sum_{n=1}^{\infty} \bigl((-2n + 1)\sigma_1(n) + \sigma_3(n)\bigr) = q^3 + 3q^4 + 9q^5 + \dots,
  $$
  omitting the factor $q^n$ inside the summation. Without $q^n$, the series is independent of $q$
  and fails to converge: for every prime $p \ge 3$, $\sigma_1(p) = p + 1$ and
  $\sigma_3(p) = p^3 + 1$, so
  $$
  (-2p + 1)(p + 1) + (p^3 + 1) - 8 = (p - 3)(p^2 + p + 2) \ge 0,
  $$
  whence the $p$-th summand $\frac{1}{8}\bigl((-2p + 1)\sigma_1(p) + \sigma_3(p)\bigr) \ge 1$ for
  infinitely many primes $p$.
- **Compiling Lean witness** (`Papers/arxiv_2402_08783/ThreeColorPartitions.lean`):
  `Papers.arxiv_2402_08783.errata_line214_missing_q_pow_not_summable`, proving
  `¬ Summable fun n : ℕ+ ↦ (1 / 8 : ℝ) * ((-2 * ((n : ℕ) : ℝ) + 1) * (ArithmeticFunction.sigma 1 n : ℝ) + (ArithmeticFunction.sigma 3 n : ℝ))`.
- **Formalized identities** (`Papers/arxiv_2402_08783/ThreeColorPartitions.lean` and
  `PaperLib/Combinatorics/PartMultiplicity/DivisorSums.lean`):
  - `Nat.Partition.eight_mul_partMultSum_two_int` ($8\,\mathfrak{m}(2; n) = (-2n + 1)\sigma_1(n) + \sigma_3(n)$),
  - `Papers.arxiv_2402_08783.eight_mul_partMultSeries_two` and
    `Papers.arxiv_2402_08783.partMultSeries_two_eq_one_eighth_mk`,
  - `Papers.arxiv_2402_08783.eight_mul_partMultSeriesEval_two` and
    `Papers.arxiv_2402_08783.partMultSeriesEval_two_eq_one_eighth_tsum`
    ($A_2(q) = \frac{1}{8} \sum_{n \in \mathbb{N}_+} \bigl((-2n + 1)\sigma_1(n) + \sigma_3(n)\bigr) q^n$
    for $\lVert q \rVert < 1$).
