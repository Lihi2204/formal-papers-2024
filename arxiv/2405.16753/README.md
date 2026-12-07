# Multi-answer Constrained Optimal Querying: Maximum Information Gain Coding (`arXiv:2405.16753v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhefan Li and Pingyi Fan, *"Multi-answer Constrained Optimal Querying: Maximum Information Gain Coding"* (`arXiv:2405.16753v1`, `MIGC.tex`).

## Formalization Notes

The following discrepancies in `MIGC.tex` (`arXiv:2405.16753v1`) were identified during formalization, verified with compiling counterexamples in `Papers/arxiv_2405_16753/Errata.lean`, and repaired in `Papers/arxiv_2405_16753/Optimality.lean`:

1. **Missing minus sign and logarithm base $D$ in Lemma 2 (`MIGC.tex:373`)**:
   - *Source statement*: Lemma 2 states that every symbol $x \in \mathcal{X}$ with probability $p > 0$ has $D$-ary MIGC codeword length $L_D \le \lceil \log p \rceil$.
   - *Mathematical issue*: For $p \in (0, 1]$, $\log p \le 0$ and $\lceil \log p \rceil \le 0$, whereas every leaf in a non-degenerate decision tree has depth $L_D \ge 1$. On the uniform binary distribution over `Bool`, $p(\mathrm{true}) = 1/2$ and $L_2 = 1 > 0 = \lceil \log(1/2) \rceil$ (`erratum_lemma2_literal_sign_counterexample` in `Papers/arxiv_2405_16753/Errata.lean`).
   - *Repair*: Replace $\lceil \log p \rceil$ with the $D$-ary Shannon codeword length $\lceil -\log_D p \rceil$ (`lemma_two_codeLength_le_shannonCodeLength` and `lemma_two_ceil_log_form` in `Papers/arxiv_2405_16753/Optimality.lean`), matching Theorem 1 (`MIGC.tex:358-360`) and Corollary 1 (`MIGC.tex:364-366`).

2. **Strict sibling-probability ordering in the proof of Lemma 2 (`MIGC.tex:387`)**:
   - *Source proof step*: The proof orders the $D$ child parts of node $n$ by assuming strict inequalities $p_{n(1)} < p_{n(2)} < \dots < p_{n(D)}$.
   - *Mathematical issue*: Optimal $D$-ary partitions frequently have equal child probabilities; for instance, on the uniform binary distribution over `Bool`, both child parts of the optimal partition have probability $1/2$ (`erratum_lemma2_strict_order_counterexample` in `Papers/arxiv_2405_16753/Errata.lean`).
   - *Repair*: Non-strict ordering $p_{n(1)} \le p_{n(2)} \le \dots \le p_{n(D)}$ holds for every partition and suffices for the sibling-comparison bound in `lemma_two_codeLength_le_shannonCodeLength`.

3. **Empty child parts when $D$ exceeds the node support size (`MIGC.tex:389-398`)**:
   - *Source proof step*: At a non-leaf node at depth $k+1$ containing symbol $x$, the proof takes the smallest of the $D$ child probabilities $p_{k+1(1)}$ and asserts $1 + p_{k+1(1)} > 1$ because $p_{k+1(1)} > 0$.
   - *Mathematical issue*: Whenever a node has fewer than $D$ remaining symbols (as in Example 2, `MIGC.tex:291-301`, Fig. 3, where $D = 3$ and an internal node has support size $2$), the optimal $D$-ary partition includes empty parts of probability $0$, so $\min_{1 \le j \le D} p_{k+1(j)} = 0$ and $1 + p_{k+1(1)} = 1$ (`erratum_lemma2_empty_sibling_counterexample` in `Papers/arxiv_2405_16753/Errata.lean`).
   - *Repair*: Restrict $p_{k+1(1)}$ to the minimum probability among *non-empty* (positive-mass) sibling parts at depth $k+1$, which exists because the node itself has positive probability $p_k > 0$ (`lemma_two_codeLength_le_shannonCodeLength` in `Papers/arxiv_2405_16753/Optimality.lean`).

4. **Logarithm base in Corollary 1 (`MIGC.tex:364-366`)**:
   - *Source statement*: Corollary 1 writes $\mathbb{E}[L_D] < H(X) + 1$ without explicitly subscripting the base-$D$ entropy $H_D(X) = H(X)/\log D$.
   - *Repair*: Stated cleanly with explicit base-$D$ Shannon entropy `InformationTheory.pmfEntropyBase D p` (`corollary_one_expectedCodeLength_lt_entropy_add_one` in `Papers/arxiv_2405_16753/Optimality.lean`).

## Source & Attribution

- **Title**: *Multi-answer Constrained Optimal Querying: Maximum Information Gain Coding*
- **Author(s)**: Zhefan Li, Pingyi Fan
- **Copyright**: Copyright © 2024 Zhefan Li, Pingyi Fan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16753 (`arXiv:2405.16753v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2405_16753` and are exported via `Papers/arxiv_2405_16753.lean`:

| Module | Source Correspondence (`MIGC.tex`) | Key Formalized Declarations |
|---|---|---|
| `Papers.arxiv_2405_16753.Partitions` | Section III-A, Definitions 1–5 (`MIGC.tex:259-286`) | `IsDisjointTuple`, `DPartition`, `subsetProb`, `partitionEntropy`, `partitionEntropyBase`, `IsOptimalPartition`, `IsOptimalUnconstrainedPartition`, `exists_isOptimalPartition_of_nonempty`, `exists_isOptimalUnconstrainedPartition`, `IsOptimalUnconstrainedPartition.prob_sub_le_of_subset` |
| `Papers.arxiv_2405_16753.DecisionTree` | Sections II-B, III-A (`MIGC.tex:225-247, 288-301`) | `DecisionTree`, `DecisionTree.IsValidTree`, `DecisionTree.IsValidFor`, `DecisionTree.IsConstrainedMIGCTree`, `DecisionTree.IsMIGCTree`, `DecisionTree.codeword`, `DecisionTree.codeLength`, `DecisionTree.IsValidFor.isPrefixFreeCode`, `DecisionTree.exists_isMIGCTree` |
| `Papers.arxiv_2405_16753.Intuition` | Section III-B, Lemma 1 (`MIGC.tex:304-353`), Section IV-C per-query bound (`MIGC.tex:522`) | `queryMutualInfo`, `queryCondEntropy`, `lemma_one_queryMutualInfo_eq_entropy`, `queryCondEntropy_eq_sum_fiber`, `queryMutualInfo_nonneg`, `queryCondEntropy_le_entropy`, `queryMutualInfo_answer_eq_partitionEntropy`, `queryMutualInfo_le_log_card`, `queryMutualInfo_base_le_one` |
| `Papers.arxiv_2405_16753.Optimality` | Section III-C, Remark 1, Lemma 2, Theorem 1, Corollary 1 (`MIGC.tex:355-464`, Fig. 4) | `remark_one_root_contradiction`, `lemma_two_codeLength_le_shannonCodeLength`, `lemma_two_ceil_log_form`, `theorem_one_expectedCodeLength_le_shannon`, `corollary_one_expectedCodeLength_lt_entropy_add_one`, `migc_expectedCodeLength_sandwiched` |
| `Papers.arxiv_2405_16753.ExamplesAndApplications` | Examples 1–2 (`MIGC.tex:227-247, 291-301`, Figs. 1–3), Section IV-B DNA Detection (`MIGC.tex:483-491`, Fig. 6), Section IV-C 2-Player Battleship (`MIGC.tex:511-553`, Fig. 10) | `example1_huffman_root_not_reachable`, `example1_gbsc_tree_isConstrainedMIGC`, `example1_gbsc_expectedCodeLength`, `example2_root_partition_isOptimal`, `example2_migc_tree_isMIGC`, `example2_migc_expectedCodeLength`, `dnaIntervalPartition`, `dnaQueryFamily`, `IsLegalTwoPlayerShips`, `battleshipBombPartition`, `battleship_uniform_min_tries_ge_twelve`, `battleship_board_uncertainty_eq_log3` |
| `Papers.arxiv_2405_16753.Errata` | Section III-C Lemma 2 statement & proof (`MIGC.tex:372-399`) | `erratum_lemma2_literal_sign_counterexample`, `erratum_lemma2_strict_order_counterexample`, `erratum_lemma2_empty_sibling_counterexample` |

## Verification & Scope

- **Axiom footprint**: Every theorem, lemma, corollary, remark, example, and counterexample in this formalization is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Scope**: All mathematical definitions, lemmas, theorems, corollaries, remarks, and analytical examples (Examples 1–2, DNA interval detection model, and 2-Player Battleship lower bound and entropy identity) in `arXiv:2405.16753v1` are formalized. Empirical Monte Carlo simulation plots comparing numerical query counts against Huffman, GBSC, Shannon coding, and brute-force baselines across Sections IV-A–IV-C (Figs. 5, 7–9, and 11) are experimental evaluations rather than mathematical theorems and are outside the formal scope.
