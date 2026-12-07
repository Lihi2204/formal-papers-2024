# The Fibonacci-Fubini and Lucas-Fubini Numbers (`arXiv:2407.04409v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yahia Djemmada, Abdelghani Mehdaoui, László Németh, and László Szalay, *The Fibonacci-Fubini and Lucas-Fubini numbers* (`arXiv:2407.04409v1`).

## Formalization Notes

All numbered definitions, propositions, theorems (Theorems 1–11), corollaries (Corollaries 1–3), examples (Examples 1–3), and tables (Tables 1–3) in Yahia Djemmada, Abdelghani Mehdaoui, László Németh, and László Szalay, *The Fibonacci-Fubini and Lucas-Fubini numbers* (`arXiv:2407.04409v1`, `Fibo_Fubi_final.tex`) hold as stated.

Two minor typographical slips appear in unnumbered illustrative recurrence displays in Section 4:

### 1. Illustrative `k = 5` Left-Down Diagonal Recurrence (Section 4.1, line 610)

- **Source location**: `Fibo_Fubi_final.tex`, Section 4.1, line 610 (`arXiv:2407.04409v1`).
- **Note**: In the unnumbered display illustrating Theorem 10 for $1 \le k \le 5$, the fifth equation prints
  $$\mathcal{F}(n, 5) = 15\mathcal{F}(n - 1, 5) - 85\mathcal{F}(n - 2, 5) + 225\mathcal{F}(n - 3, 5) - 27\mathcal{F}(n - 4, 5) + 120\mathcal{F}(n - 5, 5),$$
  omitting the final digit of the signed Stirling coefficient $s(6, 2) = -\genfrac{[}{]}{0pt}{}{6}{2} = -274$ multiplying $\mathcal{F}(n - 4, 5)$. (For $6 \le n \le 8$, $\mathcal{F}(n - 4, 5) = 0$ because $n - 4 < 5$; the discrepancy first manifests at $n = 9$.)
- **Counterexample**: At $n = 9 \ge 6$ (`k = 5`), $\mathcal{F}(9, 5) = 55608$, whereas the printed right-hand side evaluates to $15(8400) - 85(1120) + 225(120) - 27(8) + 120(0) = 57584 \ne 55608$. Verified in `Papers.arxiv_2407_04409.not_fibFubiniTriangle_five_printed_rec` ([`LeftDiagonals.lean`](Papers/arxiv_2407_04409/LeftDiagonals.lean)).
- **Formalized statement**: Restoring $-274$ in place of $-27$ gives
  $$\mathcal{F}(n, 5) = 15\mathcal{F}(n - 1, 5) - 85\mathcal{F}(n - 2, 5) + 225\mathcal{F}(n - 3, 5) - 274\mathcal{F}(n - 4, 5) + 120\mathcal{F}(n - 5, 5)$$
  for all $n \ge 6$, proved in `Papers.arxiv_2407_04409.fibFubiniTriangle_five_rec` ([`LeftDiagonals.lean`](Papers/arxiv_2407_04409/LeftDiagonals.lean)) as an instance of Theorem 10 (`Papers.arxiv_2407_04409.sum_signedStirlingFirst_mul_fibFubiniTriangle_sub_eq_zero`).

### 2. Illustrative `r = 3` Right-Down Diagonal Recurrence (Section 4.2, lines 674–675)

- **Source location**: `Fibo_Fubi_final.tex`, Section 4.2, lines 674–675 (`arXiv:2407.04409v1`).
- **Note**: In the unnumbered display listing the recurrences of $(d_n^{(r)})_{n=r}^\infty$ for $r = 1, 2, 3$ (ahead of Theorem 11 and Table 3, lines 775–785, where the $r = 3$ coefficients $1, -5, 5, 10, -15, -11, 15, 10, -5, -5, -1$ are given accurately), the $r = 3$ equation prints $-10 d_{n-2}^{(3)}$ in place of $-10 d_{n-3}^{(3)}$:
  $$d_n^{(3)} = 5 d_{n-1}^{(3)} - 5 d_{n-2}^{(3)} - 10 d_{n-2}^{(3)} + 15 d_{n-4}^{(3)} + 11 d_{n-5}^{(3)} - 15 d_{n-6}^{(3)} - 10 d_{n-7}^{(3)} + 5 d_{n-8}^{(3)} + 5 d_{n-9}^{(3)} + d_{n-10}^{(3)}.$$
- **Counterexample**: At $n = 13$ (the first index with $n - 10 \ge r = 3$), $d_{13}^{(3)} = \mathcal{F}(13, 11) = 350064$, whereas the printed expression with $-10 d_{11}^{(3)}$ evaluates to $-30186 \ne 350064$. Verified in `Papers.arxiv_2407_04409.rightDiag_three_thirteen_ne_printed` and `Papers.arxiv_2407_04409.not_rightDiag_three_printed_rec` ([`RightDiagonals.lean`](Papers/arxiv_2407_04409/RightDiagonals.lean)).
- **Formalized statement**: Replacing $-10 d_{n-2}^{(3)}$ with $-10 d_{n-3}^{(3)}$ gives
  $$d_n^{(3)} = 5 d_{n-1}^{(3)} - 5 d_{n-2}^{(3)} - 10 d_{n-3}^{(3)} + 15 d_{n-4}^{(3)} + 11 d_{n-5}^{(3)} - 15 d_{n-6}^{(3)} - 10 d_{n-7}^{(3)} + 5 d_{n-8}^{(3)} + 5 d_{n-9}^{(3)} + d_{n-10}^{(3)}$$
  for all $n \ge 13$, proved in `Papers.arxiv_2407_04409.rightDiag_three_rec` ([`RightDiagonals.lean`](Papers/arxiv_2407_04409/RightDiagonals.lean)) from Theorem 11 (`Papers.arxiv_2407_04409.isSolution_rightDiagSeq`).

## Source & Attribution

- **Title**: The Fibonacci-Fubini and Lucas-Fubini numbers
- **Authors**: Yahia Djemmada, Abdelghani Mehdaoui, László Németh, and László Szalay
- **Copyright**: Copyright © 2024 Yahia Djemmada, Abdelghani Mehdaoui, László Németh, and László Szalay (retained under the license below)
- **Source**: https://arxiv.org/abs/2407.04409 (`arXiv:2407.04409v1`, `Fibo_Fubi_final.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided under `CC BY 4.0` without warranties of any kind, as set forth in Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2407.04409.lean` and `Papers/arxiv-2407.04409/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, statements, examples, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Complete formalization of `arXiv:2407.04409v1` (`Fibo_Fubi_final.tex`, Sections 1–5), covering ordered set partitions, Fibonacci-ordered set partitions, the Fibonacci-Fubini sequence $(\mathcal{F}_n)_{n \ge 0}$ and Lucas-Fubini sequence $(\mathcal{L}_n)_{n \ge 0}$, explicit Binet--Stirling double sums, convergent real exponential generating functions, Dobiński-like infinite series, higher-order derivatives, the Fibonacci-Fubini arithmetic triangle $\mathcal{T}_{FF}$, left-down and right-down diagonal recurrences together with their minimal characteristic polynomials, difference-equation polynomials $p_r(x)$, and the two-stage sequential box-filling and `{1, 2}`-board sliding-container train interpretation.
- **Foundations**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero open-conjecture hypotheses.
- **Umbrella & Namespace**: Exported via [`Papers/arxiv-2407.04409.lean`](Papers/arxiv_2407_04409/) (`'Papers.arxiv_2407_04409'`) in `namespace Papers.arxiv_2407_04409`.
- **Formalization notes**: All numbered definitions, propositions, theorems (Theorems 1–11), corollaries (Corollaries 1–3), examples (Examples 1–3), and tables (Tables 1–3) hold as stated; two typographical slips in unnumbered illustrative recurrence displays in Sections 4.1 and 4.2 are documented with counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Module | Paper sections (`Fibo_Fubi_final.tex`) | Key declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2407_04409/Defs.lean) | Sections 1, 2, and 4 (Definitions, Proposition 1, Example 1, triangle entries) | `minSortedBlocks`, `OrderedSetPartition`, `orderedSetPartitionEquivSigmaPerm`, `card_orderedSetPartition`, `OrderedSetPartition.IsFibonacciOrdered`, `FibonacciOrderedPartition`, `fibFubini`, `fibFubini_eq_sum_fib_mul_stirlingSecond`, `coe_lucas_eq`, `lucasFubini`, `fibFubiniTriangle`, `fibFubini_eq_sum_fibFubiniTriangle` |
| [`GeneratingFunctions.lean`](Papers/arxiv_2407_04409/GeneratingFunctions.lean) | Section 3.1–3.4 (Theorems 1–8) | `coe_fibFubini_eq_explicit`, `coe_lucasFubini_eq_explicit`, `fibFubiniEGF`, `lucasFubiniEGF`, `hasSum_fibFubini_div_factorial`, `fibFubiniEGF_eq`, `hasSum_lucasFubini_div_factorial`, `lucasFubiniEGF_eq`, `coe_fibFubini_eq_dobinski`, `coe_lucasFubini_eq_dobinski`, `iteratedDeriv_fibFubiniEGF`, `iteratedDeriv_lucasFubiniEGF` |
| [`LeftDiagonals.lean`](Papers/arxiv_2407_04409/LeftDiagonals.lean) | Sections 4 and 4.1 (Table 2, Theorems 9–10, Corollaries 1–3) | `fibFubiniTriangle_table`, `fib_mul_fibFubiniTriangle_eq`, `coe_fibFubiniTriangle_eq_div_add`, `sum_signedStirlingFirst_mul_stirlingSecond_sub_eq_zero`, `sum_signedStirlingFirst_mul_fibFubiniTriangle_sub_eq_zero`, `leftDiagSeq`, `leftDiagCharPoly`, `isSolution_leftDiagSeq`, `minCharPoly_leftDiagSeq`, `fibFubiniTriangle_five_rec` |
| [`RightDiagonals.lean`](Papers/arxiv_2407_04409/RightDiagonals.lean) | Section 4.2 (Theorem 11, Example 2, Table 3) | `rightDiag`, `rightDiagSeq`, `fib_mul_rightDiag_eq`, `coe_rightDiag_eq_div_add`, `rightDiagRatPoly`, `rightDiagPoly`, `natDegree_rightDiagPoly`, `existsUnique_rightDiagPoly_succ`, `coe_rightDiag_eq_eval_rightDiagPoly`, `rightDiagPoly_one`, `rightDiagPoly_two`, `rightDiagPoly_three`, `rightDiagCharPoly`, `isSolution_rightDiagSeq`, `minCharPoly_rightDiagSeq`, `rightDiag_three_rec` |
| [`TrainInterpretation.lean`](Papers/arxiv_2407_04409/TrainInterpretation.lean) | Section 5 (Combinatorial train-loading interpretation, Example 3) | `IsSequentialBoxFilling`, `SequentialBoxFilling`, `sequentialBoxFillingEquivFinpartition`, `card_sequentialBoxFilling`, `TrainLayout`, `card_trainLayout`, `trainLayoutEquivBandwidthOnePerm`, `PackedTrain`, `TotalPackedTrain`, `packedTrainEquivFibonacciOrderedPartition`, `totalPackedTrainEquivFibonacciOrderedPartition`, `card_packedTrain_eq_fibFubiniTriangle`, `sum_Icc_card_packedTrain_eq_fibFubini` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib
lake exe axioms --module 'Papers.arxiv_2407_04409'
```
