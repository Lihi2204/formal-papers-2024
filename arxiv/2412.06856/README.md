# Formalization of *A note on Diagonal sequences of integer partitions*

## Formalization Notes

The following minor statement and typographical discrepancies appear in the compiled LaTeX source (`main.tex`, `arXiv:2412.06856v1`) of Michael Neubauer and Harmony Vargas, *A note on Diagonal sequences of integer partitions*. Each item below records the exact compiled source location, the discrepancy, the compiling Lean witness on genuine carriers, and the sharp repaired formalization.

### 1. Index Shift in First-Row Removal (`main.tex`, Section 2, line 362)

- **Source location**: `main.tex`, line 362 (`arXiv:2412.06856v1`, proof of Proposition 2.8).
- **Note**: In the proof of Proposition 2.8, removing the first row $\alpha_1$ from $\alpha \in [d]$ is stated to yield a partition $\alpha'$ whose diagonal sequence satisfies $d'_i = d_i - 1$ for $1 \le i \le \alpha_1$ and $d'_i = d_i$ for $i > \alpha_1$. Because deleting the first row shifts the remaining parts up by one index ($\alpha'_j = \alpha_{j+1}$), the $i$-th diagonal of $\alpha'$ is formed from positions $j+1$ satisfying $j + \alpha_{j+1} \ge i + 1$, which corresponds to the $(i+1)$-st diagonal of $\alpha$:
  $$d'_i = \begin{cases} d_{i+1} - 1 & \text{if } 1 \le i \le \alpha_1 - 1, \\ d_{i+1} & \text{if } i \ge \alpha_1. \end{cases}$$
- **Compiling witness & repair**: For $\alpha = (2, 1) \vdash 3$, $d(\alpha) = (1, 2)$ whereas erasing the first row yields $\alpha' = (1) \vdash 1$ with $d(\alpha') = (1)$, so $d'_1 = 1 \ne d_1 - 1 = 0$ (`Papers.arxiv_2412_06856.diagSeq_eraseFirstRow_unshifted_counterexample` in [`Peeling.lean`](Papers/arxiv_2412_06856/Peeling.lean)). The sharp shifted formula is proved in `Papers.arxiv_2412_06856.diagSeq_eraseFirstRow` in [`Peeling.lean`](Papers/arxiv_2412_06856/Peeling.lean).

### 2. Indexing Offset in Corollary 4.2 (`main.tex`, Section 4, lines 437–441)

- **Source location**: `main.tex`, lines 437–441 (`arXiv:2412.06856v1`, Corollary 4.2).
- **Note**: Following Proposition 4.1 on $M = \{0^{(b_0)}, 1^{(b_1)}, \dots, t^{(b_t)}\}$, Corollary 4.2 states that when $b_i = 1$ for all $1 \le i \le t$, the number of $V_n$-arrangements of a set of consecutive integers is $2^{t-1}$. When $b_0 = b_1 = \dots = b_t = 1$, the set $M = \{0, 1, \dots, t\}$ has $t + 1$ consecutive integers and admits $2^t$ $V_n$-arrangements (already at $t = 1$, $M = \{0, 1\}$ has $2$ valid $V_n$-arrangements $(0, 1)$ and $(1, 0)$, whereas $2^{1-1} = 1$), while a set $\{a, a+1, \dots, a+m-1\}$ of $m \ge 1$ consecutive integers admits $2^{m-1}$ $V_n$-arrangements.
- **Compiling witness & repair**: Witnessed at $t = 1$, $M = \{0, 1\}$ by `Papers.arxiv_2412_06856.vnArrangements_zero_one_counterexample` in [`Arrangements.lean`](Papers/arxiv_2412_06856/Arrangements.lean); the exact counts $2^t$ on $\{a, a+1, \dots, a+t\}$ ($t \ge 0$) and $2^{m-1}$ on $\{a, a+1, \dots, a+m-1\}$ ($m \ge 1$) are proved in `Papers.arxiv_2412_06856.card_vnArrangements_intervalMultiset_const_one` and `Papers.arxiv_2412_06856.card_vnArrangements_consecutiveMultiset` in [`Arrangements.lean`](Papers/arxiv_2412_06856/Arrangements.lean).

### 3. Sequence vs. Equivalence-Class Notation in Corollary 4.8(4)(b) (`main.tex`, Section 4, line 580)

- **Source location**: `main.tex`, line 580 (`arXiv:2412.06856v1`, Corollary 4.8(4)(b)).
- **Note**: The text prints `[d] = (1, 2, 3, 3)` (using equivalence-class brackets `[d]` around a sequence) instead of `d = (1, 2, 3, 3)` (whose equivalence class is $[d] = \{(4, 3, 2), (4, 3, 1, 1), (4, 2, 2, 1), (3, 3, 2, 1)\}$ of cardinality $4$).
- **Formalization**: Formalized with `d = [1, 2, 3, 3]` in `Papers.arxiv_2412_06856.card_diagClass_eq_four_of_four_b` and `Papers.arxiv_2412_06856.card_diagClass_eq_four_iff` in [`ClassificationFour.lean`](Papers/arxiv_2412_06856/ClassificationFour.lean).

### 4. Second Part of First Partition in Corollary 4.8(4)(c) (`main.tex`, Section 4, line 582)

- **Source location**: `main.tex`, line 582 (`arXiv:2412.06856v1`, Corollary 4.8(4)(c)).
- **Note**: For $d = (1, 2, \dots, q, 2^{(k)}, 1^{(l)})$ with $q, k, l \ge 2$ and $n = \binom{q+1}{2} + 2k + l$, the four elements of $[d]$ are listed starting with $(q + k + l, q + k, q - 2, \dots, 1)$. The parts of $(q + k + l, q + k, q - 2, \dots, 1)$ sum to
  $$(q + k + l) + (q + k) + \binom{q-1}{2} = \binom{q+1}{2} + 2k + l + 1 = n + 1,$$
  exceeding $n$ by $1$. The second part is $q - 1 + k$, giving $(q + k + l, q - 1 + k, q - 2, \dots, 1) \vdash n$.
- **Compiling witness & repair**: Verified in `Papers.arxiv_2412_06856.classification_four_c_printed_first_partition_sum` and `Papers.arxiv_2412_06856.card_diagClass_eq_four_of_four_c` in [`ClassificationFour.lean`](Papers/arxiv_2412_06856/ClassificationFour.lean).

### 5. Omitted Boundary Cases in Corollary 4.8(2)–(4) (`main.tex`, Section 4, lines 570–587)

- **Source location**: `main.tex`, lines 570–587 (`arXiv:2412.06856v1`, Corollary 4.8(2)–(4)).
- **Note**: In the block notation $d = (1, \dots, q, q^{(s_q)}, (q-1)^{(s_{q-1})}, \dots, 1^{(s_1)})$ with jump multiplicities $b_i = d_i - d_{i+1}$ ($q \le i < L$) and $b_L = d_L$, the explicit list of diagonal sequences with $|[d]| \in \{2, 3, 4\}$ omits three boundary cases:
  - $|[d]| = 2$: $d = (1, 1)$ ($q = 1, s_1 = 1$; $b_1 = 0, b_2 = 1$), the $k = 1$ boundary case of (2), which has $[d] = \{(2), (1, 1)\}$;
  - $|[d]| = 3$: $d = (1, 2, 2)$ ($q = 2, s_2 = 1, s_1 = 0$; $b_2 = 0, b_3 = 2$), the $k = 1$ boundary case of (3)(a), which has $[d] = \{(3, 2), (3, 1, 1), (2, 2, 1)\}$;
  - $|[d]| = 4$: $d = (1, 2, 3, 1)$ ($q = 3, s_3 = 0, s_2 = 0, s_1 = 1$; $b_3 = 2, b_4 = 1$), which has $[d] = \{(4, 2, 1), (3, 3, 1), (3, 2, 2), (3, 2, 1, 1)\}$.
  (Note that $d = (1, 2, 1)$ and $d = (1, 2, 3, 3)$ already appear in Corollary 4.8(3)(b) and 4.8(4)(b), and $d = (1, 2, 2, 1^{(k)})$ already appears in Corollary 4.8(4)(d) for $k \ge 2$, where $s_2 = 1, s_1 = k$; at $k = 1$, $d = (1, 2, 2, 1)$ has $b_2 = 0, b_3 = 1, b_4 = 1$ and $|[d]| = \binom{2}{1}\binom{3}{2} = 6$.)
- **Formalization**: All boundary cases are included in the complete biconditional classifications `Papers.arxiv_2412_06856.card_diagClass_eq_two_iff`, `Papers.arxiv_2412_06856.card_diagClass_eq_three_iff` ([`Classification.lean`](Papers/arxiv_2412_06856/Classification.lean)), and `Papers.arxiv_2412_06856.card_diagClass_eq_four_iff` ([`ClassificationFour.lean`](Papers/arxiv_2412_06856/ClassificationFour.lean)).

### 6. Worked-Example Typos for $d = (1, 2, 3, 4, 4, 4, 2, 1)$ (`main.tex`, Sections 3 & 5, lines 414, 416, 605, 610)

- **Source location**: `main.tex`, lines 414, 416, 605, and 610 (`arXiv:2412.06856v1`, Sections 3 and 5).
- **Note**:
  1. Lines 414 and 416 write $A_1^{(3)} = \{1, 4, 6\}$ for $d'' = (1, 2, 2, 2, 1, 1)$ (whose peak is $q = 2$, so $A_1(d'') = \{2, 4, 6\}$) and $A_1^{(4)} = \{3\}$ for $d^{(3)} = (1, 1, 1)$ (whose full admissible set is $A_1(d^{(3)}) = \{1, 3\}$, with largest element $3$).
  2. Line 605 prints `b_7=8=1` as a typographical collision for $b_7 = b_8 = 1$.
  3. Line 610 prints $|[d]_6| = \binom{2}{1}\binom{1}{1}\binom{3}{1}\binom{2}{1} = 2 \cdot 1 \cdot 3 \cdot 2 = 6$ instead of $12$ (the product $2 \cdot 1 \cdot 3 \cdot 2$ equals $12$, matching the $12$ partitions `6A`–`6L` listed on lines 627–639 and the total $6 + 12 + 6 + 12 = 36$ on line 616).
- **Compiling witness & repair**: Verified in `Papers.arxiv_2412_06856.greedy_example_peel_steps`, `Papers.arxiv_2412_06856.section_five_length_six_card_erratum`, and `Papers.arxiv_2412_06856.card_diagClass_example` in [`Examples.lean`](Papers/arxiv_2412_06856/Examples.lean).

## Source & Attribution

- **Title**: *A note on Diagonal sequences of integer partitions*
- **Authors**: Michael Neubauer, Harmony Vargas
- **Copyright**: Copyright © 2024 the author(s), retained under the Creative Commons Attribution 4.0 International License.
- **Source**: <https://arxiv.org/abs/2412.06856> (`arXiv:2412.06856v1`, `math.CO`, 2024-12-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 5 of CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2412_06856.lean` and `Papers/arxiv_2412_06856/*.lean`, together with `Papers/arxiv_2412_06856/README.md`, are an AI-generated mathematical formalization adapted from `arXiv:2412.06856v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and worked examples in the compiled LaTeX source (`main.tex`, `arXiv:2412.06856v1`, Sections 1–5, stopping at `\end{document}`). Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero additional axioms.

All declarations live in `namespace Papers.arxiv_2412_06856` and are built directly on canonical Mathlib and TauCeti carriers (`Nat.Partition`, `Nat.Partition.conjugate`, `Nat.Partition.Dominates`, `Nat.Partition.distincts`, `Nat.Partition.odds`, `Multiset ℤ`, `Finset`).

Six minor mathematical, typographical, and boundary discrepancies in `arXiv:2412.06856v1` are documented with compiling counterexample witnesses on genuine carriers and sharp amended theorem statements in `## Formalization Notes`.

## Section-to-Module Map

| Paper Section | Lean Module | Main Results Formalized |
|:--- |:--- |:--- |
| Section 1–2 (Definitions, Lemma 2.1, Corollary 2.2) | [`Defs.lean`](Papers/arxiv_2412_06856/Defs.lean) | Diagonal sequence `diagSeq`, equivalence class `diagClass`, strata `diagClassOfLength` and `diagClassWithMaxPart`, block representation `diagFromBlocks`, and unique characterization of $\Delta(n)$ (`existsUnique_diagFromBlocks`). |
| Section 4.1 (Proposition 4.1, Corollary 4.2, Proposition 4.3) | [`Arrangements.lean`](Papers/arxiv_2412_06856/Arrangements.lean) | Valid $k$-$V_n$ and $V_n$-arrangements of integer multisets (`IsKVnArrangement`, `IsVnArrangement`) and exact multinomial/power-of-two counting formulas (`card_kVnArrangements_intervalMultiset`, `card_vnArrangements_intervalMultiset`, `card_vnArrangements_consecutiveMultiset`). |
| Section 2 (Proposition 2.3, Corollary 2.4, Proposition 2.5, Corollaries 2.6–2.7) | [`Properties.lean`](Papers/arxiv_2412_06856/Properties.lean) | Canonical representatives $\overline{\alpha}$ (`upperPartitionOfDiag`) and $\underline{\alpha}$ (`lowerPartitionOfDiag`), bijection between $\Delta(n)$ and partitions into distinct or odd parts (`diagSeqSetEquivDistincts`, `card_diagSeqSet_eq_card_odds`), and singleton-class criteria (`ne_upperPartition_iff_exists_Icc`, `ne_lowerPartition_iff_exists_Icc`). |
| Section 2 (Propositions 2.8–2.9) | [`Peeling.lean`](Papers/arxiv_2412_06856/Peeling.lean) | Admissible first parts / lengths $A_1$ (`allowedFirstParts`), first-row and first-column peeling bijections (`peelFirstColEquiv`), recursive stratum cardinality formula (`card_diagClassOfLength_eq_sum_Icc`), and sum-of-squares invariance (`sumSqParts_add_conjugate_eq_of_diagSeq_eq`). |
| Section 3 (Proposition 3.1) | [`Majorization.lean`](Papers/arxiv_2412_06856/Majorization.lean) | Dominance order characterization (`dominates_iff_forall_sum_Icc_partAt`), global dominance extrema $\overline{\alpha}$ and $\underline{\alpha}$ in $[d]$ (`upperPartitionOfDiag_dominates`, `dominates_lowerPartitionOfDiag`), and stratified extrema $\overline{\alpha}(k) \in [d]_k$ and $\underline{\alpha}^*(k) \in [d]_k^*$. |
| Section 3 (Greedy construction) | [`GreedyStratum.lean`](Papers/arxiv_2412_06856/GreedyStratum.lean) | Recursive greedy construction `greedyUpperWithMaxPart` of $\overline{\gamma} \in [d]_k^*$ and membership proof (`greedyUpperWithMaxPart_mem`). |
| Section 3 (Greedy optimality & dominance extrema) | [`GreedyMinimality.lean`](Papers/arxiv_2412_06856/GreedyMinimality.lean) | Lexicographic maximality of $\overline{\gamma} \in [d]_k^*$ (`greedyUpperWithMaxPart_lex_ge`), global dominance minimality of $\underline{\alpha}(k) = \overline{\gamma}^* \in [d]_k$ (`stratumMinOfLength_dominates`, `eq_stratumMinOfLength_of_forall_dominated`), and global dominance maximality of $\overline{\gamma} \in [d]_k^*$ (`greedyUpperWithMaxPart_dominates`, `eq_greedyUpperWithMaxPart_of_forall_dominates`). |
| Section 4.2 (Propositions 4.4–4.5, Theorem 4.6, Corollary 4.7) | [`Cardinality.lean`](Papers/arxiv_2412_06856/Cardinality.lean) | Bijection between $[d]_k$ and $V_n$-arrangements (`diagClassOfLengthPeakEquivVnArrangements`), closed-form stratum and class cardinality formulas (`card_diagClassOfLength_peak`, `card_diagClassOfLength_of_gt`, `card_diagClass`), realization of every $m \ge 1$ as $|[d]|$ (`exists_diagClass_card_eq`), and equal-cardinality symmetries (`card_diagClass_eq_of_peak_drop`, `card_diagClass_eq_of_min_two`). |
| Section 4.2 (Corollary 4.8 (1)–(3)) | [`Classification.lean`](Papers/arxiv_2412_06856/Classification.lean) | Complete classification of diagonal sequences with $|[d]| = 1$, $|[d]| = 2$, and $|[d]| = 3$ (`card_diagClass_eq_one_iff`, `card_diagClass_eq_two_iff`, `card_diagClass_eq_three_iff`). |
| Section 4.2 (Corollary 4.8 (4)) | [`ClassificationFour.lean`](Papers/arxiv_2412_06856/ClassificationFour.lean) | Complete five-family classification of diagonal sequences with $|[d]| = 4$ (`card_diagClass_eq_four_iff`). |
| Sections 3 & 5 (Worked examples) | [`Examples.lean`](Papers/arxiv_2412_06856/Examples.lean) | Worked greedy peeling steps (`greedy_example_peel_steps`), exact stratum cardinalities `6, 12, 6, 12` and total `36` (`card_diagClass_example`), full 36-partition classifications by length (`diagClassOfLength_example_image_sort`) and by largest part (`diagClassWithMaxPart_example_image_sort`), and all eight stratified extrema (`stratified_extrema_example`) for $d = (1, 2, 3, 4, 4, 4, 2, 1) \in \Delta(21)$. |
