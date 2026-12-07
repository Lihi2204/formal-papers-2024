# Robinson--Schensted shapes arising from cycle decompositions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Robinson--Schensted shapes arising from cycle decompositions* (`arXiv:2412.18058v1`) under `namespace Papers.arxiv_2412_18058`, verifying all compiled definitions, constructions, lemmas, propositions, theorems, and corollaries under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with formal statements of the Section 6 open conjectures and repaired boundary/typo cases documented in `## Formalization Notes`.

## Source & Attribution

- **Title:** Robinson--Schensted shapes arising from cycle decompositions
- **Authors:** Martha Du Preez, William Q. Erickson, Jonathan Feigert, Markus Hunziker, Jonathan Meddaugh, Mitchell Minyard, Mark R. Sepanski, Kyle Rosengartner
- **Copyright:** © 2024 the author(s)
- **Source:** `arXiv:2412.18058v1` ([https://arxiv.org/abs/2412.18058](https://arxiv.org/abs/2412.18058))
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)); legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties under Section 5 of the license.
- **Adaptation & Non-Endorsement:** This directory is an AI-authored Lean 4 formalization adapting the mathematical definitions, statements, and proofs of the source paper into Lean 4. No endorsement by the original authors is implied.

## Formalization Notes

1. **Theorem 1.1 (`main.tex:170-193`, `arXiv:2412.18058v1`) — small-$n$ boundary cases ($n = 2$ and $n = 4$):**
   - For $n = 2$ and $\alpha = (1, 1)$, $\alpha$ matches both the $(n - 1, 1)$ row (giving exception set $\{(n/2, n/2)\} = \{(1, 1)\}$) and the $(n/2, n/2)$ ($4 \nmid n$) row (giving $\{(n - 2, 1, 1)\}$). However, $\mathcal{B}_{(1,1)} = \{(2)\} = \mathcal{S}_{(1,1)}$, so $(1, 1) \notin \mathcal{B}_{(1,1)}$, $\mathcal{B}_{(1,1)} \setminus \mathcal{S}_{(1,1)} = \emptyset$, and $2 - 2 = 0$ is not a positive partition part (`Papers.arxiv_2412_18058.thm_main_result_literal_counterexample_n2`).
   - For $n = 4$ and $\alpha = (2, 2)$, $4 \mid 4$ holds and row 2 lists $\{(n - 2, 1, 1), (3, 1, \ldots, 1)\} = \{(2, 1, 1), (3, 1)\}$. However, $\mathcal{B}_{(2,2)}$ has column bound $2 < 3$, so $(3, 1) \notin \mathcal{B}_{(2,2)}$ and $\mathcal{B}_{(2,2)} \setminus \mathcal{S}_{(2,2)} = \{(2, 1, 1)\}$ (`Papers.arxiv_2412_18058.thm_main_result_literal_counterexample_n4`).
   - Sharp repair: `thm_main_result_even` and `thm_main_result` handle $n = 2$ ($\mathcal{S}_{(1,1)} = \mathcal{B}_{(1,1)}$) and $n = 4, \alpha = (2, 2)$ ($\mathcal{B}_{(2,2)} \setminus \mathcal{S}_{(2,2)} = \{(2, 1, 1)\}$) explicitly, applying the $(n-1, 1)$ row for $n \ge 4$, the $(n/2, n/2)$ ($4 \mid n$) row for $n \ge 8$, and the $(n/2, n/2)$ ($4 \nmid n$) row for $n \ge 6$.
2. **Construction 4.8 (`main.tex:1021`, `arXiv:2412.18058v1`) — sign typo in tail inequality:**
   - `main.tex:1021` prints $\alpha_2 \ge n + \lambda_1 - \lambda_2$ alongside "(in other words, the tail of $\lambda$ has length at least $\alpha_1$)". Because $\lambda_2 \le \lambda_1$ and $\alpha_2 < n$, $n + \lambda_1 - \lambda_2 \le \alpha_2$ never holds (`Papers.arxiv_2412_18058.longTails_literal_bound_impossible`). Under the intended inequality $n - \lambda_1 + \lambda_2 \le \alpha_2$ (matching $\lambda_1 - \lambda_2 \ge \alpha_1$ and `main.tex:847`), Construction 4.8 and Lemma 4.9 hold (`longTailsColoring`, `lemma_long_tails`, `mem_attainableShapes_of_long_tails`).
3. **Construction 4.14 (`main.tex:1328`, `arXiv:2412.18058v1`) — reversed divisibility notation:**
   - `main.tex:1328` prints $n \mid 4$ instead of $4 \mid n$ (whereas `main.tex:186`, `1420`, and `1596` write $4 \mid n$). At $n = 8$, $\alpha = (4, 4)$, and $\lambda = (3, 1^5)$, we have $\neg (8 \mid 4)$ while $4 \mid 8$ and $\lambda \in \mathcal{B}_{(4,4)} \setminus \mathcal{S}_{(4,4)}$ (`Papers.arxiv_2412_18058.hooks_literal_dvd_four_counterexample`). Construction 4.14 and Lemma 4.15 are formalized under the intended condition $4 \mid n$ (`hookColoring`, `lemma_hook`, `mem_attainableShapes_of_hook`).

## Module Structure & Source Correspondence

### Reusable Foundations (`PaperLib`)

- `PaperLib.Combinatorics.Young.Greene` and `PaperLib.Combinatorics.Young.KnuthEquiv`: Knuth equivalence, $k$-chain unions `List.maxIncUnion`/`List.maxDecUnion`, Greene's theorem (`List.maxIncUnion_eq_sum_rowLen`, `List.maxDecUnion_eq_sum_colLen`), and permutation RSK specializations (`Equiv.Perm.rowLen_ofPartition_rsk`, `Equiv.Perm.colLen_ofPartition_rsk`, `Equiv.Perm.sum_range_rowLen_ofPartition_rsk`, `Equiv.Perm.sum_range_colLen_ofPartition_rsk`).
- `PaperLib.Combinatorics.Young.InvolutionColumns`: Odd-length column count `YoungDiagram.numOddCols` and Schützenberger's involution theorem (`Equiv.Perm.numOddCols_ofPartition_rsk_of_mul_self_eq_one`, `Equiv.Perm.numOddCols_rsk_eq_count_one_fullCycleType`).

### Paper Modules (`Papers/arxiv_2412_18058/`)

- `Papers/arxiv_2412_18058.lean`: Root re-export module for `Papers.arxiv_2412_18058`.
- `Defs.lean`: Conjugacy classes `conjClass`, RSK shape `rskShape`, attainable shapes `attainableShapes`, bounding box `boundingBox`, column words `colWord`/`revColWord`, vertical reflection `colReverse`, relabeling `relabelOfCard`, admissible tableaux `IsAdmissible`, and swapped tableau `colSuperstandardSwapTwoThree`.
- `AdmissibleTableaux.lean`:
  - Proposition 3.2 (`isAdmissible_iff_forall_rsk_symm`).
  - Corollary 3.3 (`IsAdmissible.rsk_eq_of_relabelOfCard`).
- `ColorTour.lean`: Column spiral permutation `colSpiral`, slashed/unslashed column tours `colorTour`, and cycle permutation `colorCellCycle`, supporting:
  - Construction 3.4 (canonical cycle arrow tour).
  - Definition 4.1 (per-color arrow tour).
- `CanonicalCycle.lean`:
  - Construction 3.4 (`canonicalCycle`).
  - Lemma 3.5 (`canonicalCycle_spec`).
  - Corollary 3.6 (`attainableShapes_indiscrete`, $\mathcal{S}_{(n)} = \mathcal{B}_{(n)}$).
- `BoundingBox.lean`:
  - Theorem 2.1(1) (`thm_original_part_one`).
  - Theorem 2.2 (`rskShape_mem_boundingBox`, `attainableShapes_subset_boundingBox`).
- `AlphaColoring.lean`:
  - Definition 4.1 (`AlphaColoring`, `AlphaColoring.assocPerm`).
  - Lemma 4.2 (`mem_attainableShapes_of_alphaColoring`).
- `SpiralColoring.lean`: Definition 4.3 (`spiralColor`, `upsideDownSpiralColor`, `colTerminalCell`, `spiralLowerTerminalColor`) and column-strictness helpers.
- `ColoringsThreeColumns.lean`:
  - Construction 4.4 (`niceColoring`).
  - Lemma 4.5 (`lemma_nice`, `mem_attainableShapes_of_nice`).
- `ColoringsTrickyLeft.lean`:
  - Construction 4.6 (`trickyLeftColoring`).
  - Lemma 4.7 (`lemma_tricky_left`, `mem_attainableShapes_of_tricky_left`).
- `ColoringsLongTails.lean`:
  - Construction 4.8 (`longTailsColoring`, `longTails_literal_bound_impossible`).
  - Lemma 4.9 (`lemma_long_tails`, `mem_attainableShapes_of_long_tails`).
- `ColoringsTwoColumns.lean`:
  - Construction 4.10 (`alphaThreeColThreeTableau`, `alphaThreeColThreeColoring`).
  - Lemma 4.11 (`lemma_alpha2_colambda1_3`).
  - Construction 4.12(1a) (`twoColEqualOddPerm`).
  - Lemma 4.13(1a) (`rskShape_twoColEqualOddPerm`, `mem_attainableShapes_of_twoCol_case1a`).
- `ColoringsTwoColumnsColoring.lean`:
  - Construction 4.12(1b)--(2b) (`twoColColoring`).
  - Lemma 4.13 (`lemma_two_column_shapes`, `mem_attainableShapes_of_two_column_shapes`, `mem_attainableShapes_of_two_columns`).
- `ColoringsHooks.lean`:
  - Construction 4.14 (`hookColoring`).
  - Lemma 4.15 (`lemma_hook`, `mem_attainableShapes_of_hook`).
- `ColoringsAlphaTwo.lean`:
  - Construction 4.16 (`alphaTwoTableau`, `alphaTwoColoring`).
  - Lemma 4.17 (`lemma_two`, `mem_attainableShapes_of_alpha_two`).
- `ColoringsSmallCycles.lean`:
  - Construction 4.18 (`alphaOneColoring`).
  - Lemma 4.19 (`lemma_one`, `mem_attainableShapes_of_alpha_one`).
- `UnattainableShapes.lean`: Lemma 5.1 (`unattainable_one_fixed_balanced`, `unattainable_equal_almost_hook_row`, `unattainable_equal_almost_hook_col`, `unattainable_four_two_two_two_two`, `unattainable_five_three_two_two_two_two`, `lemma_unattainable`).
- `TheoremTwoOneAndSchutz.lean`:
  - Theorem 2.1 (`thm_original_part_two`, `thm_original_part_three`, `thm_original_paper_main_result`).
  - Proposition 6.4 (`prop_schutz`).
- `MainResultAndConjectures.lean`:
  - Equation (1.1) introductory example (`example_intro_rskShape`).
  - Theorem 1.1 (`thm_main_result_odd`, `thm_main_result_even`, `thm_main_result`), literal counterexamples, and non-degenerate joint witnesses (`thm_main_result_witness_odd`, `thm_main_result_witness_even`).
  - Conjecture 6.1 (`ConjectureDistinctCycleType`).
  - Conjecture 6.2 (`ConjectureStrictAlphaColoring`, `conjectureStrictAlphaColoring_one_part`).
  - Conjecture 6.5 (`IsHorizontalStrip`, `ConjectureAlmostPieri`).
  - Conjecture 6.6 (`ConjectureAlmostPieriColoring`).
