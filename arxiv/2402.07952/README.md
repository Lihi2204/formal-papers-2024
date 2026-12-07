# On the Inverse Möbius Transformation and Unrestricted Partitions (`arXiv:2402.07952v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the weighted unrestricted partition generating series and inverse Möbius
transformation identities of Romulo L. Cruz-Simbron (`arXiv:2402.07952v2`).

## Source & Attribution

- **Title**: *On the inverse Möbius transformation and unrestricted partitions*
- **Author(s)**: Romulo L. Cruz-Simbron (Romulo Leoncio Cruz Simbron)
- **Copyright**: Copyright © 2024 Romulo L. Cruz-Simbron (Romulo Leoncio Cruz Simbron), retained
  under CC BY 4.0.
- **Source**: https://arxiv.org/abs/2402.07952v2 (`arXiv:2402.07952v2`, submitted 2024-02-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available"
  basis without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and
  Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2402_07952/*.lean`) and
  companion documentation (`README.md`) are an AI-generated formalization adapted from
  `arXiv:2402.07952v2`, translating its definitions, statements, examples, and proofs into
  machine-checked Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

Every formalizable definition, theorem, corollary, example, and proof in `arXiv:2402.07952v2` is
formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproved hypotheses:

1. **Partition statistics and Fine's product decomposition**: Integer partitions of $n$ are modeled
   on `Nat.Partition n` with part count `π.parts.card` ($k(\pi)$), distinct-part count
   `π.numDistinctParts` ($Q(\pi)$), smallest part `π.smallestPart` ($s(\pi)$), and largest part
   `π.largestPart` ($l(\pi)$). Specializing `Nat.Partition.hasProd_genFun` in formal power series
   `ℂ⟦X⟧` (`PowerSeries.WithPiTopology`) yields generating series for partitions with prescribed
   smallest part, largest part, and bounded part intervals, from which Theorems 1–3 follow for
   every sequence `a : ℕ → ℂ` and parameters `t u : ℂ` (together with explicit `Multipliable`,
   unit constant-coefficient, and `Summable` guards).
2. **Formal Heine–Lambert reduction**: Using the formal reciprocal $q$-binomial expansion of
   `TauCeti.qPochhammer` and Gaussian $q$-binomial symmetry (`QAnalogue.qBinom`), the inner
   $q$-Pochhammer series at $u = (t - 1) / t$ reduces in `ℂ⟦X⟧` to the geometric Lambert series
   $\sum_{j \ge 0} t^j X^{m+j} (1 - X^{m+j})^{-1}$, whose $n$-th coefficient evaluates to the
   divisor sum $\sum_{d \mid n} t^d \sum_{m=1}^d a_m / t^m$.
3. **Inverse Möbius transformation and specializations**: Extracting the $n$-th coefficient yields
   Theorem 4, the rescaled Corollary 1, and the parameter-independent inverse Möbius divisor-sum
   identity $\sum_{d \mid n} a_d$ of Corollary 2 for $a_0 = 0$, $t \notin \{0, 1\}$, and $n > 0$,
   alongside the specializations at $t = -1$ (Examples 1–3) expressing
   $(\sigma_1(n) + \tau_{\mathrm{odd}}(n)) / 2$, $(\sigma_2(n) + \sigma_1(n)) / 2$, and
   $\tau_{\mathrm{odd}}(n)$ as weighted sums over unrestricted partitions of $n$.

## Module Structure

- `Papers/arxiv_2402_07952/GeneratingSeries.lean`: Section 1 multiplicity formulas and benchmark
  partition of `9`, `ℂ⟦X⟧` convergence and unit-invertibility guards, Section 3 Fine generating
  series decompositions, and Section 2 Theorems 1–3 with degree-$n$ coefficient corollaries.
- `Papers/arxiv_2402_07952/QSeriesLambert.lean`: Formal reciprocal $q$-binomial theorem, shifted
  $q$-Pochhammer symmetry, Section 3 Heine–Lambert reduction and divisor-sum coefficient
  extraction, and alternating divisor-sum evaluations for $\sigma_1$, $\sigma_2$, and
  $\tau_{\mathrm{odd}}$.
- `Papers/arxiv_2402_07952/MobiusPartitions.lean`: Section 2 Theorem 4, Corollaries 1–2 (including
  the zero-appended companion and `a 0 = 0` sharpness witness), Examples 1–3 over `ℂ` and `ℤ`, and
  concrete evaluations at `n = 6`.

## Paper-to-Lean Correspondence

| Source item (`p_mobius_paper.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, Eqs. (1.1)–(1.2) & example of $9$ | `Papers.arxiv_2402_07952.sum_toFinset_count_eq_card_parts`, `Papers.arxiv_2402_07952.sum_toFinset_one_eq_numDistinctParts`, `Papers.arxiv_2402_07952.partitionNineExample_stats` | `GeneratingSeries.lean` |
| Section 2, Theorem 1, Eq. (2.1) | `Papers.arxiv_2402_07952.tsum_smallestPart_powerSeries`, `Papers.arxiv_2402_07952.coeff_tsum_smallestPart` | `GeneratingSeries.lean` |
| Section 2, Theorem 2, Eq. (2.2) | `Papers.arxiv_2402_07952.tsum_largestPart_powerSeries`, `Papers.arxiv_2402_07952.coeff_tsum_largestPart` | `GeneratingSeries.lean` |
| Section 2, Theorem 3, Eq. (2.3) | `Papers.arxiv_2402_07952.tsum_largestPart_sub_smallestPart_powerSeries`, `Papers.arxiv_2402_07952.coeff_tsum_largestPart_sub_smallestPart` | `GeneratingSeries.lean` |
| Section 2, Theorem 4, Eq. (2.4) | `Papers.arxiv_2402_07952.sum_partition_largestPart_sub_smallestPart_eq_sum_divisors` | `MobiusPartitions.lean` |
| Section 2, Corollary 1, Eq. (2.5) | `Papers.arxiv_2402_07952.sum_partition_pow_mul_eq_sum_divisors` | `MobiusPartitions.lean` |
| Section 2, Corollary 2, Eq. (2.6) | `Papers.arxiv_2402_07952.sum_partition_diff_eq_sum_divisors`, `Papers.arxiv_2402_07952.sum_partition_diff_zero_append_eq_sum_divisors` | `MobiusPartitions.lean` |
| Section 2, Example 1, Eq. (2.7) | `Papers.arxiv_2402_07952.sum_partition_linear_eq_sigma_add_oddDivisors`, `Papers.arxiv_2402_07952.two_mul_sum_partition_linear_int` | `MobiusPartitions.lean` |
| Section 2, Example 2, Eq. (2.8) | `Papers.arxiv_2402_07952.sum_partition_sq_eq_sigma_two_add_sigma_one`, `Papers.arxiv_2402_07952.two_mul_sum_partition_sq_int` | `MobiusPartitions.lean` |
| Section 2, Example 3, Eq. (2.9) | `Papers.arxiv_2402_07952.sum_partition_parity_eq_sum_divisors`, `Papers.arxiv_2402_07952.sum_partition_smallestPart_eq_card_oddDivisors_complex`, `Papers.arxiv_2402_07952.sum_partition_smallestPart_eq_card_oddDivisors` | `MobiusPartitions.lean` |
| Section 3, Proofs of Theorems 1–3 | `Papers.arxiv_2402_07952.hasProd_subsetWeightChar`, `Papers.arxiv_2402_07952.smallestPart_eq_powerSeries`, `Papers.arxiv_2402_07952.largestPart_eq_powerSeries`, `Papers.arxiv_2402_07952.largestPart_eq_and_smallestPart_ge_powerSeries` | `GeneratingSeries.lean` |
| Section 3, Proof of Theorem 4 | `Papers.arxiv_2402_07952.tsum_qPochhammer_shift_eq_tsum_geom`, `Papers.arxiv_2402_07952.coeff_tsum_lambert_eq_sum_divisors` | `QSeriesLambert.lean` |

## Formalization Notes

- **Alignment with `arXiv:2402.07952v2` (`p_mobius_paper.tex`)**: In the staged `arXiv:2402.07952v2`
  source (`p_mobius_paper.tex:138–206`), Theorem 4 and Corollaries 1–2 are stated for arbitrary
  `t ∈ ℂ \ {0, 1}` with `(t - 1) / t` (matching
  `Papers.arxiv_2402_07952.sum_partition_largestPart_sub_smallestPart_eq_sum_divisors`,
  `Papers.arxiv_2402_07952.sum_partition_pow_mul_eq_sum_divisors`, and
  `Papers.arxiv_2402_07952.sum_partition_diff_eq_sum_divisors` directly), and Examples 1–3
  specialize `t = -1` to `a_n = n`, `a_n = n^2`, and `a_{2k} = 0, a_{2k+1} = 1` in order.
- **Formal power series setting and domain guards**: The prose phrase "real or imaginary" is
  modeled over `ℂ`. Theorems 1–3 (`GeneratingSeries.lean`) and the Heine transformation in
  Section 3 (`QSeriesLambert.lean`) are established unconditionally in `ℂ⟦X⟧` equipped with
  `PowerSeries.WithPiTopology` (without analytic radius-of-convergence assumptions), with
  explicit `Multipliable`, `constantCoeff ≠ 0`, and `Summable` lemmas. The stray clause
  "$n$ a positive integer number" in Theorems 1–3 (where `n` is a bound summation index) is
  separated into the generating-series identities and the degree-`n` coefficient extractions
  (`0 < n`). Corollary 2 (`Papers.arxiv_2402_07952.sum_partition_diff_eq_sum_divisors`) includes
  the positivity hypothesis `0 < n` left implicit in `p_mobius_paper.tex:159`, ensuring
  `1 ≤ π.numDistinctParts ≤ π.parts.card` and `π.smallestPart ≤ π.largestPart` without natural
  number subtraction underflow.
- **Minor manuscript typography**: `p_mobius_paper.tex:173` (Example 1) leaves out parentheses
  around `l(π) - s(π) + j` inside `\sum_{j=1}^{s(π)} l(π)-s(π)+j`;
  `Papers.arxiv_2402_07952.sum_partition_linear_eq_sigma_add_oddDivisors` includes the intended
  grouping `(π.largestPart - π.smallestPart + j)`. `p_mobius_paper.tex:206` (Example 3) writes
  `t_{odd}` for `\tau_{odd}`. Minor display slips also appear in the Section 3 ellipses
  (`p_mobius_paper.tex:276, 338, 341, 371`), whereas the formal proofs verify the exact
  algebraic identities.
