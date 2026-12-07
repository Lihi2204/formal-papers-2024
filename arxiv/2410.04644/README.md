# Formalization of `arXiv:2410.04644v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Karlee J. Westrem, *"A New Symmetric Function Identity With an Application to symmetric group character values"* (`arXiv:2410.04644v1`, September 2024).

## Formalization Notes

The notes below record minor statement and typographical discrepancies identified during the formalization of `main.tex` (`arXiv:2410.04644v1`, Karlee J. Westrem, September 2024), together with verified counterexamples and adjusted formulations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Example 2.2: Intermediate Monomial Expansion Sign (`main.tex:123`)

- **Compiled source (`main.tex`, lines 122–125, `arXiv:2410.04644v1`)**:
  In Example 2.2 for $\lambda = (2, 1)$, expanding $m_4 m_2 - m_4 m_1 m_1 - m_2^3 + m_2^2 m_1^2$ prints `+ m_6` instead of `- m_6` in the expansion of $-m_4 m_1 m_1 = -(2 m_{411} + m_{42} + 2 m_{51} + m_6)$ on line 123:
  $$m_{42} + m_6 - 2 m_{411} - m_{42} - 2 m_{51} + m_6 - 6 m_{222} - 3 m_{42} - m_6 + 4 m_{2211} + 6 m_{222} + 4 m_{321} + 4 m_{33} + 2 m_{411} + 3 m_{42} + 2 m_{51} + m_6.$$
- **Note**: With `+ m_6` in the second group, the coefficients of $m_6$ add to $1 + 1 - 1 + 1 = 2$, so the literal $17$-term sum evaluates to $2 m_6 + 4 m_{2211} + 4 m_{321} + 4 m_{33}$ rather than $4 m_{2211} + 4 m_{321} + 4 m_{33}$ (though line 125 drops the stray $2 m_6$ and restores the correct total $4 m_{2211} + 4 m_{321} + 4 m_{33} = 2^2 m_{22} m_{11}$).
- **Verified disproof & repair (`Papers/arxiv_2410_04644/SymmetricIdentity.lean`)**:
  - Exact evaluation & non-equality of the literal $17$-term sum: `Papers.arxiv_2410_04644.literal_seventeen_term_sum_partition21_eq` and `Papers.arxiv_2410_04644.literal_seventeen_term_sum_partition21_ne`.
  - Adjusted formulation of the intermediate expansion and $\lambda = (2, 1)$ identity: `Papers.arxiv_2410_04644.of_stableMsymm_four_mul_one_sq`, `Papers.arxiv_2410_04644.sum_ev_partition21_eq_linear_msymm`, and `Papers.arxiv_2410_04644.sum_ev_partition21_eq_four_mul_doublePart`.

---

### 2. Example 3.2: Tables 3.1 and 3.3 Row Membership (`main.tex:226, 249, 295`)

- **Compiled source (`main.tex`, lines 226, 249, 295, `arXiv:2410.04644v1`)**:
  Example 3.2 states that Tables 3.1 and 3.3 display the partitions $\mu \in \mathcal{R}_{2N}^c(10)$ (line 226), and Tables 3.1 (line 249) and 3.3 (line 295) include the row indexed by $s[2^1 1^8]$.
- **Note**: The conjugate of $\mu = (2, 1^8)$ is $\mu' = (9, 1)$, whose parts are odd, so $(2, 1^8) \notin \mathcal{R}_\infty^c(10)$ (and hence $(2, 1^8) \notin \mathcal{R}_{2N}^c(10)$ for every $N$). The character values and row sum $0$ in that row are numerically accurate, so the reported totals $-16$ ($N = 1$) and $-48$ ($N \ge 2$) are unaffected.
- **Verified disproof & repair (`Papers/arxiv_2410_04644/CharacterExamples.lean`)**:
  - Membership refutation: `Papers.arxiv_2410_04644.part211111111_notMem_evenColPartitionsUnbounded`.
  - Verified row values and exact $\mathcal{R}_{2N}^c(10)$ totals: `Papers.arxiv_2410_04644.spechtCharValue_row_part211111111`, `Papers.arxiv_2410_04644.evCharRowSum_partition221_part211111111`, `Papers.arxiv_2410_04644.evenColPartitionsUnbounded_ten_eq`, `Papers.arxiv_2410_04644.evenColPartitions_ten_two_eq`, and `Papers.arxiv_2410_04644.evenColCharSum_partition221_eq`.

---

### 3. Example 3.3: Partition Label and Multiset List (`main.tex:315–329`)

- **Compiled source (`main.tex`, lines 315–329, `arXiv:2410.04644v1`)**:
  Example 3.3 begins with $\lambda = (2^4, 1^2) \vdash 10$, displays a $13$-term list of partitions with total multiplicity $34$ (including an extra stray size-$12$ entry $(4, 2^2, 1^4)$ of multiplicity $2$), and lists character sums $224$ ($N = 1$), $2176$ ($N = 2$), $3616$ ($N = 3$), and $3840$ ($N \ge 4$).
- **Note**: For $\lambda = (2^4, 1^2) \vdash 10$, $\mathrm{Ev}(\lambda)$ has $2^6 = 64$ partitions of $20$, and at $N = 1$ both character sums equal $1216 \ne 224$. Rather, the first $12$ entries on line 315 are the exact multiset $\mathrm{Ev}((2^3, 1^2))$ of cardinality $2^5 = 32$ (partitions of $16$), and the four sums $224, 2176, 3616, 3840$ are the exact values for $\lambda = (2^3, 1^2) \vdash 8$.
- **Verified disproof & repair (`Papers/arxiv_2410_04644/PartitionMultiset.lean`, `Papers/arxiv_2410_04644/CharacterExamples.lean`)**:
  - Refutation for $\lambda = (2^4, 1^2)$ and the displayed list: `Papers.arxiv_2410_04644.evenColCharSum_partition2412_one` ($1216 \ne 224$), `Papers.arxiv_2410_04644.evenRowAltCharSum_partition2412_one` ($1216 \ne 224$), and `Papers.arxiv_2410_04644.ev_partition2412_card_ne_listed` ($64 \ne 34$ and $4 + 2 + 2 + 1 + 1 + 1 + 1 \ne 20$).
  - Repaired multiset and exact character sums for $\lambda = (2^3, 1^2)$: `Papers.arxiv_2410_04644.ev_partition2312`, `Papers.arxiv_2410_04644.evAltCharRowSum_partition2312_rows`, `Papers.arxiv_2410_04644.evenRowAltCharSum_partition2312_vals`, and `Papers.arxiv_2410_04644.evenColCharSum_partition2312_vals` ($224, 2176, 3616, 3840$).

---

### 4. Corollary 3.4: Quantifier Placement (`main.tex:342–344`)

- **Compiled source (`main.tex`, lines 342–344, `arXiv:2410.04644v1`)**:
  Corollary 3.4 is stated as: "If $\mu_1 > n$, then $\sum_{\tilde{\lambda} \in Ev(\lambda), \mu \in R_N(2|\lambda|)} (-1)^{\ell(\tilde{\lambda})} \chi^\mu_{\tilde{\lambda}} = 0$."
- **Note**: In the printed formula, $\mu$ is bound inside the summation over $\mu \in \mathcal{R}_N(2|\lambda|)$ while the side condition $\mu_1 > n$ appears outside the sum. Reading that side condition existentially as "when $\mathcal{R}_N(2|\lambda|)$ contains some $\mu$ with $\mu_1 > n$, the full sum over $\mathcal{R}_N(2|\lambda|)$ is $0$" is false: for $\lambda = (2, 2, 1) \vdash 5$ and $N = 3$, $(10) \in \mathcal{R}_3(10)$ has $\mu_1 = 10 > 5$, yet the unfiltered sum equals $-16 \ne 0$.
- **Intended statement & repair**: As confirmed by lines 336, 354–356, and 363 of the compiled text, the intended statement is either the single-row vanishing $\sum_{\tilde{\lambda} \in \mathrm{Ev}(\lambda)} (-1)^{\ell(\tilde{\lambda})} \chi^\mu_{\tilde{\lambda}} = 0$ for each individual $\mu \vdash 2n$ with $\mu_1 > n$, or the vanishing of the sum filtered to $\mu \in \mathcal{R}_N(2n)$ satisfying $\mu_1 > n$.
- **Verified disproof & repair (`Papers/arxiv_2410_04644/CharacterExamples.lean`, `Papers/arxiv_2410_04644/CharacterSum.lean`)**:
  - Disproof of the unfiltered reading: `Papers.arxiv_2410_04644.corollary1_literal_unfiltered_counterexample`.
  - Adjusted formulations and downstream equivalence: `Papers.arxiv_2410_04644.evAltCharRowSum_eq_zero_of_lt`, `Papers.arxiv_2410_04644.sum_filter_rowLen_gt_evAltCharRowSum_eq_zero`, `Papers.arxiv_2410_04644.evenRowPartitions_filter_rowLen_gt_sum_eq_zero`, `Papers.arxiv_2410_04644.evenRowAltCharSum_eq_sum_filter_rowLen_le`, and `Papers.arxiv_2410_04644.evenRowAltCharSum_eq_evenColCharSum_iff_filter_rowLen_le`.

---

*Note on Conjecture 3.1 (`main.tex:214–216, 363`)*: Conjecture 3.1 is explicitly labeled in the paper as an open conjecture attributed to Tewodros Amdeberhan rather than an author-claimed theorem. Its formal disproof at $\lambda = (5, 3)$, $N = 3$ (`Papers.arxiv_2410_04644.conjecture_characters_counterexample`, $4 \ne 8$) and unconditional proofs at $N = 0$ and for $n \le 2N + 1$ are summarized in [README.md](README.md).

## Source & Attribution

- **Title**: *A New Symmetric Function Identity With an Application to symmetric group character values*
- **Author(s)**: Karlee J. Westrem
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2410.04644 (`arXiv:2410.04644v1`); arXiv math.CO (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Built directly over Mathlib, `TauCeti`, and `PaperLib` carriers, including `Nat.Partition`, `YoungDiagram`, `TauCeti.spechtCharValue`, `TauCeti.SymmetricFunction`, `TauCeti.stableMsymm`, `TauCeti.stablePsumPart`, `TauCeti.stableSchur`, `TauCeti.stableHallInner`, and `TauCeti.kostkaNumber`.
- **Source coverage (`main.tex`, `arXiv:2410.04644v1`)**:
  - Formalizes 100% of compiled mathematical definitions, constructions, lemmas, theorems, corollaries, and examples from Sections 1–3, including the full $2r$-tuple monomial cancellation proof of Theorem 2.1, the inverse Kostka proof of Corollary 3.4, all 90 entries of Table 3.1, Tables 3.2–3.3, and the worked examples.
  - **Conjecture 3.1 (`\label{conjecture-characters}`, lines 214–216, 363)**: Explicitly labeled in the paper as an open conjecture due to Tewodros Amdeberhan. We formally prove the conjecture in the unconditional regimes $N = 0$ (`Papers.arxiv_2410_04644.evenRowAltCharSum_zero_eq_evenColCharSum_zero`), $n \le 2N + 1$ (`Papers.arxiv_2410_04644.evenRowAltCharSum_eq_evenColCharSum_of_le`), unbounded $N = \infty$ (`Papers.arxiv_2410_04644.evenRowAltCharSumUnbounded_eq_evenColCharSumUnbounded`), and $\lambda = (2, 2, 1)$ for all $N$ (`Papers.arxiv_2410_04644.evenRowAltCharSum_partition221_eq_evenColCharSum`), prove its simplified $\mu_1 \le n$ equivalence (`Papers.arxiv_2410_04644.evenRowAltCharSum_eq_evenColCharSum_iff_filter_rowLen_le`), and formally disprove the general conjecture at $\lambda = (5, 3)$, $N = 3$ where $4 \ne 8$ (`Papers.arxiv_2410_04644.evenRowAltCharSum_partition53_three_ne`, `Papers.arxiv_2410_04644.conjecture_characters_counterexample`).
  - **Minor source discrepancies**: Four minor statement/typographical discrepancies in Example 2.2, Example 3.2 (Tables 3.1 & 3.3), Example 3.3, and Corollary 3.4 are accompanied by verified counterexamples and adjusted formulations in `## Formalization Notes`.
  - **Section 4 (`\begin{problem}`, line 368)**: Open research question posed for future work (`Are the other identities...`); carries no mathematical claim to formalize.

## Module Map

All declarations live in `namespace Papers.arxiv_2410_04644`, re-exported by [Papers/arxiv_2410_04644.lean](Papers/arxiv_2410_04644/):

| Module | Mathematical Content | Key Declarations |
|:--- |:--- |:--- |
| [PartitionMultiset.lean](Papers/arxiv_2410_04644/PartitionMultiset.lean) | Decreasing indexing `partAt`, Amdeberhan's multiset `ev`, even-row/even-column sets $\mathcal{R}_N(m)$, $\mathcal{R}_N^c(m)$, $\mathcal{R}_\infty(m)$, $\mathcal{R}_\infty^c(m)$, conjugation dualities, stabilization, Example 1.1 | `ev`, `evParts`, `map_parts_ev`, `ev_of_parts_cons`, `ev_partition321`, `ev_partition2211`, `evenRowPartitions`, `evenColPartitions`, `conjugate_mem_evenColPartitions_iff` |
| [InverseKostka.lean](Papers/arxiv_2410_04644/InverseKostka.lean) | Two-copy partition $(k, k)$, single-part identity $p_k^2 - p_{2k} = 2 m_{(k, k)}$, exponent bounds, inverse Kostka numbers $K^{-1}(\tau, \mu)$, dominance vanishing, Hall inner product vanishing | `doublePart`, `psum_sq_sub_psum_two_mul_eq_two_mul_msymm_doublePart`, `invKostkaNumber`, `invKostkaNumber_eq_zero_of_not_dominates`, `stableHallInner_prod_doublePart_stableSchur_eq_zero_of_lt`, `invKostkaNumber_two_witness` |
| [SymmetricIdentity.lean](Papers/arxiv_2410_04644/SymmetricIdentity.lean) | Theorem 2.1 and $2r$-tuple monomial cancellation proof across `MvPolynomial`, `TauCeti.SymmetricFunction`, and homogeneous degree $2n$; Example 2.2 ($\lambda = (2, 1)$) & sign-typo counterexample | `sum_ev_alternating_psumPart`, `sum_ev_alternating_of_stablePsumPart`, `sum_ev_alternating_stablePsumPart`, `sum_ev_partition21_eq_linear_msymm`, `sum_ev_partition21_eq_four_mul_doublePart`, `literal_seventeen_term_sum_partition21_ne` |
| [AlternantEval.lean](Papers/arxiv_2410_04644/AlternantEval.lean) | Computable $\beta$-bead alternant evaluation engine over $\mathbb{Z}$ for $\chi^\mu_\rho$ and Schur coordinates; all $15 \times 6 = 90$ entries of Table 3.1 ($\Sigma_{10}$) | `evalBeadState`, `spechtCharValue_eq_lookupBeadCoeff`, `spechtCharValue_eq_sign_mul_lookupBeadCoeff_of_conjugate`, `schurCoeff_prod_psum_sq_sub_eq_lookupBeadCoeff`, `spechtCharValue_row_part10` .. `spechtCharValue_row_part1111111111` |
| [CharacterSum.lean](Papers/arxiv_2410_04644/CharacterSum.lean) | Row/full character sums, Hall & Schur bridges, Corollary 3.4 single-row & filtered vanishing, simplified conjecture equivalence, conjugate pairing, unconditional proofs at $N = 0$ and $n \le 2N + 1$ | `evAltCharRowSum`, `evCharRowSum`, `evenRowAltCharSum`, `evenColCharSum`, `evAltCharRowSum_eq_zero_of_lt`, `evenRowPartitions_filter_rowLen_gt_sum_eq_zero`, `evenRowAltCharSum_eq_evenColCharSum_of_le`, `evenRowAltCharSum_zero_eq_evenColCharSum_zero` |
| [CharacterExamples.lean](Papers/arxiv_2410_04644/CharacterExamples.lean) | Tables 3.2–3.3 and $N = 1, \ge 2$ sums for $\lambda = (2, 2, 1)$ (`-16`, `-48`), Corollary 3.4 counterexample, Example 3.3 counterexample & repaired $\lambda = (2^3, 1^2)$ sums, Conjecture 3.1 disproof at $\lambda = (5, 3)$, $N = 3$ | `part211111111_notMem_evenColPartitionsUnbounded`, `evenRowAltCharSum_partition221_eq_evenColCharSum`, `corollary1_literal_unfiltered_counterexample`, `evenColCharSum_partition2412_one`, `evenRowAltCharSum_partition2312_vals`, `conjecture_characters_counterexample` |

## Discrepancies & Conjecture Status Summary

1. **Example 2.2 (`main.tex:123`)**: `- m_4 m_1 m_1` prints `+ m_6` instead of `- m_6`, yielding `2 m_6 + ...` in the literal 17-term sum (`Papers.arxiv_2410_04644.literal_seventeen_term_sum_partition21_ne`), while line 125 restores the exact identity (`Papers.arxiv_2410_04644.sum_ev_partition21_eq_linear_msymm`). See `## Formalization Notes`.
2. **Example 3.2 Tables 3.1 & 3.3 (`main.tex:226, 249, 295`)**: Includes `s[2^1 1^8]`, whose conjugate `(9, 1)` has odd parts (`Papers.arxiv_2410_04644.part211111111_notMem_evenColPartitionsUnbounded`). Its row sum is `0`, leaving `-16` ($N = 1$) and `-48` ($N \ge 2$) unchanged. See `## Formalization Notes`.
3. **Example 3.3 (`main.tex:315–329`)**: Labeled $\lambda = (2^4, 1^2) \vdash 10$ (whose $N = 1$ sum is `1216 ≠ 224` and $\lvert \mathrm{Ev} \rvert = 64$), while displaying the terms of $\mathrm{Ev}((2^3, 1^2))$ (plus an extra stray size-$12$ entry `(4, 2^2, 1^4)` of multiplicity $2$) and the character sums `224, 2176, 3616, 3840` of $\lambda = (2^3, 1^2) \vdash 8$. See `## Formalization Notes`.
4. **Corollary 3.4 (`main.tex:342–344`)**: Quantifies $\mu_1 > n$ outside the $\mu \in \mathcal{R}_N(2n)$ sum; the unfiltered sum at $\lambda = (2, 2, 1), N = 3$ is `-16 ≠ 0` (`Papers.arxiv_2410_04644.corollary1_literal_unfiltered_counterexample`), while both the single-row and filtered-sum forms hold (`Papers.arxiv_2410_04644.evAltCharRowSum_eq_zero_of_lt`, `Papers.arxiv_2410_04644.evenRowPartitions_filter_rowLen_gt_sum_eq_zero`). See `## Formalization Notes`.
5. **Conjecture 3.1 (`main.tex:214–216, 363`)**: Open conjecture attributed to Amdeberhan; holds unconditionally for $N = 0$ and $n \le 2N + 1$ (`evenRowAltCharSum_zero_eq_evenColCharSum_zero`, `evenRowAltCharSum_eq_evenColCharSum_of_le`), and fails at $\lambda = (5, 3)$, $N = 3$ where $4 \ne 8$ (`conjecture_characters_counterexample`).

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2410_04644'
lake exe axioms --module 'Papers.arxiv_2410_04644'
```
