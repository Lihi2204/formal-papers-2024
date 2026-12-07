# Counting Symmetric and Non-Symmetric Peaks in a Set Partition (`arXiv:2401.01687`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Counting symmetric and non-symmetric peaks in a set partition*
by Walaa Asakly and Noor Kezil (`arXiv:2401.01687v3`).

## Source & Attribution

- **Original Work**: Walaa Asakly and Noor Kezil, *"Counting symmetric and non-symmetric peaks in a
  set partition"*, `arXiv:2401.01687` (v1, submitted 3 January 2024),
  <https://arxiv.org/abs/2401.01687>.
- **Copyright & License**: Original paper copyright (c) 2024 Walaa Asakly and Noor Kezil, licensed
  under Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>; full legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (Section 5
  of CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation & Modifications**: Adapted (AI-generated Lean 4 formalization) from
  `main.tex`. Modifications: all mathematical definitions,
  constructions, generating-function identities, bijective proofs, worked examples, repaired
  higher-order bivariate recurrences, and explicit counterexamples were translated and verified in
  Lean 4 under `Papers.arxiv_2401_01687`; no endorsement by the original authors is implied.

## Overview

The paper studies two refinements of the peak statistic on the set $P_{n, k}$ of set partitions of
$[n] = \{1, 2, \dots, n\}$ into $k$ blocks, represented in canonical sequential form as restricted
growth functions (RGFs) $\pi = \pi_1 \pi_2 \cdots \pi_n$:

1. **Symmetric peaks** ($\mathrm{sp}(\pi)$): indices $i$ with $\pi_i < \pi_{i+1} > \pi_{i+2}$ and
   $\pi_i = \pi_{i+2}$.
2. **Non-symmetric peaks** ($\mathrm{nsp}(\pi)$): indices $i$ with $\pi_i < \pi_{i+1} > \pi_{i+2}$
   and $\pi_i \neq \pi_{i+2}$.

Using both bivariate formal power series in $(R[q])\llbracket X \rrbracket$ (Sections 2.1 and 3.1)
and direct bijective decompositions into record peaks and non-record peaks (Sections 2.2 and 3.2),
this formalization proves all first-order generating-function identities (Lemmas 2 and 5) and exact
closed-form enumerations of total symmetric and non-symmetric peaks across $P_{n, k}$ (Corollaries 3
and 6), together with exact rational transfer-matrix and last-letter recurrences for the full
bivariate series $\mathrm{SP}_k(X, q)$, $\mathrm{NSP}_k(X, q)$, $W_j(X, q)$, and
$\widetilde{W}_j(X, q)$.

## Module Architecture & Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Mathematical Content | Lean Module & Key Declarations |
| :--- | :--- | :--- |
| §1 (`lines 56–70`) | Partitions $P_{n,k}$ of $[n]$ (`Finpartition (Icc 1 n)`), minimum-ordered blocks, canonical sequential form, restricted growth functions (`IsRestrictedGrowth`), canonical bijection $P_{n,k} \simeq \mathrm{RGF}(n, k)$, and $|P_{n,k}| = S_{n,k}$ | `SetPartitions.lean`: `setPartitionsIcc`, `orderedBlockList`, `canonicalWord`, `canonicalList`, `IsRestrictedGrowth`, `rgfFinset`, `canonicalSeqEquiv`, `card_setPartitionsIcc`, `card_rgfFinset` |
| §1 (`lines 72–85`), §2.2 (`lines 184–188`) | Word and partition peaks (`peakCount`), symmetric peaks (`symPeakCount`), non-symmetric peaks (`nonSymPeakCount`), rises (`riseCount`), descents (`descentCount`), records (`recordCount`), $\mathrm{pk} = \mathrm{sp} + \mathrm{nsp}$, RGF record count $= k$, word triple counts $\binom{k}{2} k^{n-3}$ and $2\binom{k}{3} k^{n-3}$, and worked examples `{{1,2},{3}}`, `1322141251`, `1121324323` | `PeakStats.lean`: `wordPeakCount`, `wordSymPeakCount`, `wordNonSymPeakCount`, `peakCount_eq_symPeakCount_add_nonSymPeakCount`, `recordCount_eq_card_parts`, `sum_wordSymPeakCount_univ`, `sum_wordNonSymPeakCount_univ`, `canonicalList_partitionPair12Singleton3`, `peakCounts_exampleWord1322141251`, `stats_exampleRGF1121324323` |
| §2.1 (`lines 111–119`), §3.1 (`lines 216–225`) | First-occurrence block-addition decomposition $\pi = \pi' k \omega$ (`rgfSplitEquiv`) and exact boundary peak laws across the junction $\mathrm{last}(\pi')\, k\, \omega_1$ | `RGFDecomposition.lean`: `concatRGF`, `rgfSplitEquiv`, `wordSymPeakCount_concatRGF`, `wordNonSymPeakCount_concatRGF`, `sum_rgfFinset_succ` |
| §2.1 (`lines 126–166`), §3.1 (`lines 232–252`) | Bivariate power series operators $q = \mathtt{qVar}$, specialization $F(X, 1) = \mathtt{evalQOne}\, F$, partial derivative $\frac{\partial F}{\partial q}\big|_{q=1} = \mathtt{partialDerivQAtOne}\, F$, Leibniz/power/product rules, Stirling series $\sum_{n \ge 0} S_{n,k} X^n = X^k \prod_{j=1}^k (1 - jX)^{-1}$, and formal matrix geometric inverse $(I - A)^{-1} = \sum_{m \ge 0} A^m$ | `BivariateSeries.lean`: `qVar`, `evalQOne`, `partialDerivQAtOne`, `partialDerivQAtOne_prod`, `stirlingSecondSeries_eq_X_pow_mul_prod_invOfUnit`, `coeff_stirlingSecondSeries_mul_X_cube_mul_invOfUnit`, `matrixGeomSeries`, `one_sub_mul_matrixGeomSeries` |
| §2.1 (`lines 103–105, 146–154`), §3.1 (`lines 209–210, 244–249`) | Word generating series $W_j(X,q)$ (`paperWordSymPeakSeries`), $\widetilde{W}_j(X,q)$ (`paperWordNonSymPeakSeries`), exact word series (`wordSymPeakSeries`, `wordNonSymPeakSeries`), rational $k^2 \times k^2$ transfer-matrix representations, and exact agreement at $q = 1$ and $\frac{\partial}{\partial q}\big|_{q=1}$ (`\binom{m}{2} X^3 (1-mX)^{-2}` and `2\binom{m}{3} X^3 (1-mX)^{-2}`) | `WordPeakSeries.lean`: `paperWordSymPeakSeries`, `paperWordNonSymPeakSeries`, `wordSymPeakSeries`, `wordNonSymPeakSeries`, `wordSymPeakSeries_eq_transferMatrix`, `wordNonSymPeakSeries_eq_transferMatrix`, `partialDerivQAtOne_wordSymPeakSeries`, `partialDerivQAtOne_paperWordSymPeakSeries`, `partialDerivQAtOne_wordNonSymPeakSeries`, `partialDerivQAtOne_paperWordNonSymPeakSeries` |
| Theorem 1, Lemma 2 (Eqs. (1)–(2)), Corollary 3 (`lines 95–180`) | Symmetric-peak series $\mathrm{SP}_k(X,q)$, repaired rational recurrence `symPeakPartitionSeries_succ`, $q = 1$ specialization, first-order agreement $\frac{\partial}{\partial q}\mathrm{SP}_k\big|_{q=1} = \frac{\partial}{\partial q}\mathrm{SP}_k^{\mathrm{paper}}\big|_{q=1}$, Lemma 2, and Corollary 3: $\sum_{\pi \in P_{n,k}} \mathrm{sp}(\pi) = (k-1) S_{n-1,k} + \sum_{j=2}^k \binom{j}{2} \sum_{i=3}^{n-k} j^{i-3} S_{n-i,k}$ | `SymmetricPeakSeries.lean`: `symPeakPartitionSeries`, `paperSymPeakPartitionSeries`, `symPeakPartitionLastSeries_succ`, `symPeakPartitionSeries_succ`, `partialDerivQAtOne_symPeakPartitionSeries_eq_paper`, `partialDerivQAtOne_symPeakPartitionSeries`, `sum_symPeakCount_setPartitionsIcc` |
| Theorem 4, Lemma 5, Corollary 6 (`lines 200–261`) | Non-symmetric-peak series $\mathrm{NSP}_k(X,q)$, exact agreement for $k \le 2$, repaired rational recurrence `nonSymPeakPartitionSeries_succ`, first-order agreement, Lemma 5, and Corollary 6: $\sum_{\pi \in P_{n,k}} \mathrm{nsp}(\pi) = \binom{k-1}{2} S_{n-1,k} + 2 \sum_{j=3}^k \binom{j}{3} \sum_{i=3}^{n-k} j^{i-3} S_{n-i,k}$ | `NonSymmetricPeakSeries.lean`: `nonSymPeakPartitionSeries`, `paperNonSymPeakPartitionSeries`, `nonSymPeakPartitionLastSeries_succ`, `nonSymPeakPartitionSeries_succ`, `partialDerivQAtOne_nonSymPeakPartitionSeries_eq_paper`, `partialDerivQAtOne_nonSymPeakPartitionSeries`, `sum_nonSymPeakCount_setPartitionsIcc` |
| §2.2 (`lines 182–194`), §3.2 (`lines 262–270`) | Direct bijective proofs of Corollaries 3 and 6 via record peaks (`recordSymPeakFinset`, `recordNonSymPeakFinset`) and non-record peaks $\pi = \pi'' j \alpha \beta$ (`nonRecordSymPeakFinset`, `nonRecordNonSymPeakFinset`), plus joint non-vacuity witness in $P_{9,3}$ | `CombinatorialProofs.lean`: `card_recordSymPeakFinset`, `card_nonRecordSymPeakFinset`, `card_recordNonSymPeakFinset`, `card_nonRecordNonSymPeakFinset`, `sum_symPeakCount_combinatorial`, `sum_nonSymPeakCount_combinatorial`, `nonvacuity_all_four_peak_classes` |
| Higher-order $(q - 1)^2$ analysis | Shared-carrier disproofs at $(k, n) = (2, 5)$, $(3, 6)$, and $(3, 5)$ for the unrefined bivariate product formulas | `Counterexamples.lean`: `counterexample_theorem1_k2_n5`, `not_theorem1_paperSymPeakPartitionSeries_eq`, `counterexample_theorem2_k3_n6`, `not_theorem2_paperNonSymPeakPartitionSeries_eq`, `counterexample_paperWordSymPeakSeries_k3_n5`, `counterexample_paperWordNonSymPeakSeries_k3_n5` |

## Formalization Notes

### Higher-Order $(q - 1)^2$ Boundary Correlations in Theorems 1 and 4 (`main.tex:98-124`, `main.tex:203-230`)

In the block-addition decomposition $\pi = \pi' k \omega$ (`arXiv:2401.01687`, `main.tex:111-120`
and `main.tex:216-226`), the triplet $\mathrm{last}(\pi')\, k\, \omega_1$ creates an additional
symmetric peak when $\omega_1 = \mathrm{last}(\pi')$ (or an additional non-symmetric peak when
$\omega_1 \in [k - 1] \setminus \{\mathrm{last}(\pi')\}$). The proofs of Theorem 1 (`main.tex:120`)
and Theorem 4 (`main.tex:226`) replace the generating series $W_{k, b}(x, q)$ of nonempty words
$\omega \in [k]^+$ starting with a prescribed first letter $\omega_1 = b$ by the unconditioned
factor $x W_k(x, q)$ (respectively $x \widetilde{W}_k(x, q)$). Because a word $\omega$ starting
with $\omega_1 = b$ can immediately form a peak $b \omega_2 \omega_3$ at its first three letters,
$W_{k, b}(x, q)$ depends on $b$ at order $(q - 1)$, so multiplying by $(q - 1)$ introduces a
discrepancy at order $(q - 1)^2$:

- **Theorem 1 at $k = 2, n = 5$ (`main.tex:98-106`)**: For $k = 2$, the paper's formula
  `Papers.arxiv_2401_01687.paperSymPeakPartitionSeries` gives
  $[X^5] \mathrm{SP}_2^{\mathrm{paper}}(X, q) = 7 + 8 q$ (with $[q^2] = 0$), whereas the exact
  generating series `Papers.arxiv_2401_01687.symPeakPartitionSeries` has
  $[X^5] \mathrm{SP}_2(X, q) = 8 + 6 q + q^2$ because $12121 \in P_{5, 2}$ has two symmetric peaks.
  This is proved on the shared carriers in
  `Papers.arxiv_2401_01687.counterexample_theorem1_k2_n5` and
  `Papers.arxiv_2401_01687.not_theorem1_paperSymPeakPartitionSeries_eq`, while the exact
  last-letter-refined rational recurrences are proved in
  `Papers.arxiv_2401_01687.symPeakPartitionLastSeries_succ` and
  `Papers.arxiv_2401_01687.symPeakPartitionSeries_succ` (with explicit $k = 2$ specialization
  `Papers.arxiv_2401_01687.symPeakPartitionSeries_two`).
- **Theorem 4 at $k = 3, n = 6$ (`main.tex:203-211`)**: For $k \in \{0, 1, 2\}$, Theorem 4 holds
  identically (`Papers.arxiv_2401_01687.paperNonSymPeakPartitionSeries_zero_eq`,
  `Papers.arxiv_2401_01687.paperNonSymPeakPartitionSeries_one_eq`, and
  `Papers.arxiv_2401_01687.paperNonSymPeakPartitionSeries_two_eq`). At $k = 3, n = 6$,
  `Papers.arxiv_2401_01687.paperNonSymPeakPartitionSeries` gives
  $[X^6] \mathrm{NSP}_3^{\mathrm{paper}}(X, q) = 63 + 27 q$ (with $[q^2] = 0$), whereas the exact
  series `Papers.arxiv_2401_01687.nonSymPeakPartitionSeries` has
  $[X^6] \mathrm{NSP}_3(X, q) = 64 + 25 q + q^2$ because $123132 \in P_{6, 3}$ has two
  non-symmetric peaks ($231$ and $132$). This is proved in
  `Papers.arxiv_2401_01687.counterexample_theorem2_k3_n6` and
  `Papers.arxiv_2401_01687.not_theorem2_paperNonSymPeakPartitionSeries_eq`, and the exact
  repaired recurrences are proved in
  `Papers.arxiv_2401_01687.nonSymPeakPartitionLastSeries_succ` and
  `Papers.arxiv_2401_01687.nonSymPeakPartitionSeries_succ`.

### Word Generating Series $W_j(x, q)$ and $\widetilde{W}_j(x, q)$ at $j \ge 3$ (`main.tex:103`, `main.tex:209`)

Similarly, the word recurrences $W_j(x, q)$ (`arXiv:2401.01687`, `main.tex:103`, referencing
Theorem 3.4 of `[7]`) and $\widetilde{W}_j(x, q)$ (`main.tex:209`, referencing Theorem 3.7 of `[7]`)
are exact for $j \le 2$ (`Papers.arxiv_2401_01687.paperWordNonSymPeakSeries_two`), but at
$j = 3, n = 5$ they overcount overlapping two-peak words at order $(q - 1)^2$:

- `[X^5] paperWordSymPeakSeries ℤ 3 = 170 + 65 q + 8 q^2` whereas exact
  `[q^2][X^5] wordSymPeakSeries ℤ 3 = 5`, proved in
  `Papers.arxiv_2401_01687.counterexample_paperWordSymPeakSeries_k3_n5` and
  `Papers.arxiv_2401_01687.not_paperWordSymPeakSeries_eq_wordSymPeakSeries`.
- `[X^5] paperWordNonSymPeakSeries ℤ 3 = 193 + 46 q + 4 q^2` whereas exact
  `[q^2][X^5] wordNonSymPeakSeries ℤ 3 = 2`, proved in
  `Papers.arxiv_2401_01687.counterexample_paperWordNonSymPeakSeries_k3_n5` and
  `Papers.arxiv_2401_01687.not_paperWordNonSymPeakSeries_eq_wordNonSymPeakSeries`.

Exact rational representations of `wordSymPeakSeries` and `wordNonSymPeakSeries` for all $k \ge 1$
via $(I - M_k)^{-1}$ over $k^2 \times k^2$ adjacent-pair states are proved in
`Papers.arxiv_2401_01687.wordSymPeakSeries_eq_transferMatrix` and
`Papers.arxiv_2401_01687.wordNonSymPeakSeries_eq_transferMatrix`.

### Exactness of Lemmas 2 and 5 and Corollaries 3 and 6 (`main.tex:138-194`, `main.tex:236-270`)

At $q = 1$, every nonempty word series with prescribed first letter satisfies
$W_{k, b}(X, 1) = \frac{X}{1 - k X} = X W_k(X, 1)$ independently of $b$
(`Papers.arxiv_2401_01687.evalQOne_wordSymPeakSeriesFrom` and
`Papers.arxiv_2401_01687.evalQOne_wordNonSymPeakSeriesFrom`). Consequently, the difference between
the exact bivariate series and the paper's product formulas vanishes modulo $(q - 1)^2$, so both
series share identical $q = 1$ specializations and identical $\frac{\partial}{\partial q}\big|_{q=1}$
derivatives for every $k \in \mathbb{N}$
(`Papers.arxiv_2401_01687.partialDerivQAtOne_symPeakPartitionSeries_eq_paper` and
`Papers.arxiv_2401_01687.partialDerivQAtOne_nonSymPeakPartitionSeries_eq_paper`). Hence **Lemma 2**,
**Corollary 3**, **Lemma 5**, and **Corollary 6** hold completely unchanged, and are proved both
analytically via generating functions and bijectively via Sections 2.2 and 3.2.

### Domain Guard at $k = 0$ for Signed Scalar Subtraction in Lemma 2 (`main.tex:141`)

Over a commutative ring $R$, the prefactor $(k - 1) X \mathrm{SP}_k(X, 1)$ in Lemma 2 (`main.tex:141`)
vanishes at $k = 0$ under truncated natural subtraction `((k - 1 : ℕ) : R)`
(`Papers.arxiv_2401_01687.partialDerivQAtOne_symPeakPartitionSeries`), whereas signed ring
subtraction `((k : R) - 1)` evaluates to $-X \neq 0$ at $k = 0$
(`Papers.arxiv_2401_01687.partialDerivQAtOne_symPeakPartitionSeries_signed_zero_ne`). The
signed-scalar variants `Papers.arxiv_2401_01687.partialDerivQAtOne_symPeakPartitionSeries_signed`
and `Papers.arxiv_2401_01687.partialDerivQAtOne_symPeakPartitionSeries_field` therefore include
the natural domain guard `1 ≤ k`, while Corollaries 3 and 6 hold unconditionally for all `n k : ℕ`.
