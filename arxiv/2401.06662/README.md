# Sorting Inversion Sequences (`arXiv:2401.06662v6`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sorting inversion sequences*
- **Author(s)**: Toufik Mansour, Howard Skogman, Rebecca Smith
- **Copyright**: Copyright © 2024 Toufik Mansour, Howard Skogman, Rebecca Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06662 (`arXiv:2401.06662v6`); DOI: https://doi.org/10.46298/dmtcs.14010; Discrete Mathematics & Theoretical Computer Science, vol. 27:1, Permutation Patterns 2024, Special issues (February 11, 2025) dmtcs:14010
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source article (`InvSeqFinal.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory provides a machine-checked Lean 4 formalization of *Sorting inversion
sequences* (`arXiv:2401.06662v6`, `InvSeqFinal.tex`) in
`namespace Papers.arxiv_2401_06662`, exported via `Papers/arxiv_2401_06662.lean`.

The formalization covers every definition, sorting algorithm, nondeterministic machine model,
pattern-avoidance characterization, combinatorial enumeration, generating-tree succession rule,
and formal power-series / kernel-method equation in `InvSeqFinal.tex` (`arXiv:2401.06662v6`)
with `0 sorry` under standard Lean axioms, replacing four printed statement discrepancies with
sharp repaired theorems (paired with machine-checked counterexample disproofs, documented in
`## Formalization Notes`). It also provides canonical `PaperLib` carrier bridges using
`Combinatorics.InversionSequence`, `InversionSequence.permEquiv`, `List.wordsOn`,
`List.AvoidsWordPattern`, `List.AvoidsWordPatternSet`, `List.popStackSort`, `List.decreasingRuns`,
and `List.exactOccSetWords`, including the `n : ℕ` canonical `n`-layer pop-stack theorem
(`PopStackLayers`) and `[k]`-ary word bridges (`BoundedDepth` and `GeneralizedPopStackEnum`).

## Module Architecture

| Module | Scope |
|---|---|
| `Papers.arxiv_2401_06662.InversionBase` | Inversion sequences `𝐈_n`, Lehmer-variant bijection `permEquivInversionSeq`, canonical carrier bridges to `Combinatorics.InversionSequence n` and `InversionSequence.permEquiv` (`inversionSeqsEquiv`, `permEquivCanonicalInversionSeq`, `permEquivCanonicalInversionSeq_eq_permEquiv`), word/permutation pattern avoidance bridged to `List.AvoidsWordPattern` / `List.AvoidsWordPatternSet` (`wordAvoids_iff_avoidsWordPattern`, `forall_wordAvoids_iff_avoidsWordPatternSet`), permutation classes and bases (`IsPermClass`, `IsPermBasis`), and `invSeqsAvoiding_eq_filter_avoidsWordPatternSet` / `canonicalInvSeqsAvoiding_eq_filter_avoidsWordPatternSet`. |
| `Papers.arxiv_2401_06662.Defs` | Classical stack sorting (`stackSortAlg`, `StackStep`, `IsStackSortableWord`, `120`-avoidance on words and `Combinatorics.InversionSequence n`) and generating-tree / `subtreeGF` foundations (`treeChildren`, `subtreeNodes`, `SubtreeIso`, `SuccessionRule`). |
| `Papers.arxiv_2401_06662.PopStack` | Deterministic and nondeterministic pop-stack sorting (`120, 201, 1010`), maximal weakly decreasing runs (`wordLayers`, `IsLayeredWord`), tortoise pop stacks (`TortoisePopStackStep`, `TortoiseNodupPopStackStep`, `120, 201, 110, 100`) on words and `Combinatorics.InversionSequence n`, and canonical `PaperLib` bridges to `List.decreasingRuns` and `List.popStackSort` (`wordLayers_eq_decreasingRuns_of_nodup`, `popStackSortAlg_eq_list_popStackSort_of_nodup`, `popStackSortAlg_ofFn_eq`, `isPopStackSortableWord_ofFn_iff_isPopStackSortable`, `perm_isPopStackSortable_one_iff_avoids`). |
| `Papers.arxiv_2401_06662.PopStackLayers` | Exact enumeration of pop-stack sortable inversion sequences with `1` layer (`1`), `n` layers (`1`), `n - 1` layers (`\binom{n+1}{3}` for `n ≥ 1`), and `{0, 1}` entries (Cake numbers `\sum_{j=0}^3 \binom{n-1}{j}`), including `card_canonical_popStackSortable_n_layers` (generalizing `n ≥ 1` to all `n : ℕ`) and canonical `Combinatorics.InversionSequence n` theorems. |
| `Papers.arxiv_2401_06662.BoundedDepth` | Distinct-value depth-`k` stacks and pop stacks, `(1, 1)`-machine reductions, pattern characterizations, Martinez–Savage Catalan theorem (`C_n = \binom{2n}{n}/(n + 1)`), canonical `Combinatorics.InversionSequence n` bridges (`card_canonicalInvSeqsAvoiding_10_eq_catalan`, `canonicalInvSeq_isDepthStackSortableWord_iff`, `filter_isDepthStackSortableWord_canonicalInvSeqs`), and `[k]`-ary depth-`1` and depth-`2` stack enumerations (Burstein's theorem) with `List.wordsOn` / `List.exactOccSetWords` bridges (`depthStackWords_eq_exactOccSetWords`, `card_exactOccSetWords_depthStack_Icc_eq`). |
| `Papers.arxiv_2401_06662.BoundedDepthLayers` | Bounded-descent weakly decreasing words `WD_k(n, a)` (`card_wdWords`), layered depth-`k` inversion sequences `LDI_k(n)`, and disproofs plus sharp repairs for the depth-`k` correspondence (`LDI_{k-1}(n)`) and composition formula `(E1)`. |
| `Papers.arxiv_2401_06662.BoundedDepthRecursion` | Leading-zero subsets `LDI_k(n, m_1)` and `LDI_k(n, m_1, a_2)`, canonical `Combinatorics.InversionSequence n` bridges (`card_canonicalLdiSeqs_eq_repairedE1Sum`, `card_canonicalLdiSeqsFirstZeros_eq_repairedE2`), disproofs of the printed equation `(E2)`, and sharp repaired recursive enumerations. |
| `Papers.arxiv_2401_06662.GeneralizedPopStack` | `(r, 1)`-stacks and `(r, 1)`-pop stacks of depth `d`, `r = 0` and `r > d` reductions, deterministic `(2, 1)`-pop-stack algorithm of depth `2`, optimality, pattern characterization (`120, 201, 210`), and canonical `InversionSequence` / witness theorems (`filter_isGenPopStackSortableWord_two_two_inversionSeqs`, `card_filter_isGenPopStackSortableWord_two_two_canonicalInvSeqs`, `isGenPopStackSortableWord_two_two_witness`). |
| `Papers.arxiv_2401_06662.GeneralizedPopStackEnum` | Simion–Schmidt Fibonacci enumeration `F_{n+1}` for permutations sortable by a `(2, 1)`-pop stack of depth `2`, `[k]`-ary word bridges over `List.wordsOn` and `List.exactOccSetWords` (`genPopStackTwoTwoWords_eq_exactOccSetWords`, `card_exactOccSetWords_Icc_eq_card_genPopStackTwoTwoWords`), and Burstein's bivariate rational generating function (`bursteinDen_mul_bursteinWordGF`, `bursteinWordGF_eq_mul_inv`). |
| `Papers.arxiv_2401_06662.GeneratingTree210` | Succession rules (`succession_rule_gtA`, `succession_rule_gtB`), canonical coefficient theorem `coeff_gfA210_one_canonical`, and catalytic equations `(eq_a1)`–`(eq_a8)` for `𝐈(120, 201, 210)`. |
| `Papers.arxiv_2401_06662.GeneratingFunction210` | Quartic kernel roots `v_1, v_2, v_3, v_4`, disproofs of the printed `v_1, v_2` / `+`-sign closed forms, sharp repaired `PowerSeries`/`LaurentSeries` identities for `A(0)` and `C(0)`, uniqueness `gfA210_one_unique_of_vanishing_roots_eq`, and all 24 printed initial counts `1..44808588430903068` (`card_invSeqsAvoiding_pat210_initial`, `card_canonicalInvSeqsAvoiding_pat210_initial`). |
| `Papers.arxiv_2401_06662.GeneratingTreePopStack` | Generating-tree succession rules (`succession_rule_pop_gtA`, `succession_rule_pop_gtB`, `succession_rule_pop_gtC`) for `𝐈(120, 201, 1010)` and (`succession_rule_popD2_gtA`, `succession_rule_popD2_gtB`, `succession_rule_popD2_gtCD2`) for `𝐈(120, 201, 210, 1010)`. |
| `Papers.arxiv_2401_06662.GeneratingFunctionPopStack` | Bivariate catalytic power-series equations (with `PowerSeries.derivative` identity `constantCoeff_derivative_seriesAPop`), canonical coefficient bridges (`coeff_gfAPop_one_canonical`, `coeff_gfAPopD2_one_canonical`), all 20 printed initial counts `1..42100271440339` for `𝐈(120, 201, 1010)`, and all 8 printed counts `1..2349` for `𝐈(120, 201, 210, 1010)`. |

## Source-to-Lean Correspondence

| Paper Location (`InvSeqFinal.tex`) | Mathematical Content | Primary Lean Declarations (`Papers.arxiv_2401_06662.*`) |
|---|---|---|
| Sec. 1 (lines 150–198) | Inversion sequences `𝐈_n`, Lehmer-variant bijection `π ↦ e`, canonical `Combinatorics.InversionSequence n` & `List.AvoidsWordPattern` bridges, permutation classes & bases | `IsInversionSeq`, `inversionSeqs`, `permEquivInversionSeq`, `inversionSeqsEquiv`, `permEquivCanonicalInversionSeq`, `permEquivCanonicalInversionSeq_eq_permEquiv`, `WordContains`, `WordAvoids`, `wordAvoids_iff_avoidsWordPattern`, `forall_wordAvoids_iff_avoidsWordPatternSet`, `IsPermClass`, `IsPermBasis`, `IsPermClass.isPermBasis_minimal`, `invSeqsAvoiding_eq_filter_avoidsWordPatternSet`, `canonicalInvSeqsAvoiding`, `canonicalInvSeqsAvoiding_eq_filter_avoidsWordPatternSet` |
| Sec. 2 (lines 199–247) | Greedy stack-sorting algorithm, `120`-avoidance characterization on words and inversion sequences | `stackSortAlg`, `StackStep`, `IsStackSortableWord`, `isStackSortableWord_iff_avoids_120`, `invSeq_isStackSortableWord_iff`, `filter_isStackSortableWord_inversionSeqs`, `filter_isStackSortableWord_canonicalInvSeqs` |
| Sec. 3.0 (lines 249–445) | Pop-stack sorting algorithm, `List.decreasingRuns` / `List.popStackSort` bridges, `120, 201, 1010` characterization, layered words (`wordLayers`), `1` / `n` / `n - 1` / `{0, 1}` layer enumerations, Cerbai tortoise pop stack (`120, 201, 110, 100`) | `popStackSortAlg`, `IsPopStackSortableWord`, `wordLayers_eq_decreasingRuns_of_nodup`, `popStackSortAlg_eq_list_popStackSort_of_nodup`, `popStackSortAlg_ofFn_eq`, `isPopStackSortableWord_ofFn_iff_isPopStackSortable`, `perm_isPopStackSortable_one_iff_avoids`, `isPopStackSortableWord_iff_avoids`, `wordLayers`, `IsLayeredWord`, `isLayeredWord_iff_avoids`, `card_popStackSortable_one_or_two_layers_eq_eulerian`, `card_popStackSortable_n_layers`, `card_canonical_popStackSortable_n_layers`, `card_popStackSortable_pred_layers_eq_tetrahedral`, `card_popStackSortable_zero_one_eq_cakeNumber`, `TortoiseNodupPopStackStep`, `isTortoiseNodupPopStackSortableWord_iff_avoids` |
| Sec. 3.1 (lines 447–472, 515–533) | Distinct-value depth-`k` stacks & pop stacks, `k(k-1)⋯10` avoidance, Martinez–Savage Catalan theorem, `[k]`-ary depth-`1` & Burstein depth-`2` stack enumerations, depth-`2` pop-stack initial counts | `DepthStackStep`, `DepthPopStackStep`, `isDepthStackSortableWord_iff_avoids`, `canonicalInvSeq_isDepthStackSortableWord_iff`, `filter_isDepthStackSortableWord_canonicalInvSeqs`, `isDepthPopStackSortableWord_iff_avoids`, `perm_avoidsPattern_perm213_iff_wordAvoids_10`, `card_depthOnePopStackInvSeqs_eq_catalan`, `card_depthOnePopStackCanonicalInvSeqs_eq_catalan`, `card_canonicalInvSeqsAvoiding_10_eq_catalan`, `depthStackWords_eq_exactOccSetWords`, `card_exactOccSetWords_depthStack_Icc_eq`, `card_depthOneStackWords`, `card_depthTwoStackWords`, `card_invSeqsAvoiding_patPopD2_initial` |
| Sec. 3.1 (lines 476–513) | `WD_k(n, a)` binomial enumeration, `LDI_k(n)` / `LDI_k(n, m_1)` / `LDI_k(n, m_1, a_2)`, disproofs & sharp repairs for depth-`k` correspondence (`LDI_{k-1}(n)`), `(E1)`, and `(E2)` | `wdWords`, `card_wdWords`, `ldiSeqs`, `ldiSeqs_one_three_counterexample_mem`, `ldiSeqs_one_three_counterexample_not_depthPopStack`, `ldiSeqs_ne_depthPopStackSortable`, `filter_isDepthPopStackSortableWord_eq_ldiSeqs_pred`, `filter_isDepthPopStackSortableWord_canonicalInvSeqs_eq_ldiSeqs_pred`, `printedE1ProdSum_ne_card_ldiSeqs`, `printedE1WeakSum_eq_printedE1ProdSum`, `printedE1WeakSum_ne_card_ldiSeqs`, `card_ldiSeqs_eq_repairedE1Sum`, `card_canonicalLdiSeqs_eq_repairedE1Sum`, `printedE2Sum_ne_card_two`, `printedE2SumPosA2_ne_card_two`, `card_ldiSeqsFirstZeros_eq_repairedE2`, `card_canonicalLdiSeqsFirstZeros_eq_repairedE2` |
| Sec. 3.2 (lines 537–726) | `(r, 1)`-stacks & `(r, 1)`-pop stacks of depth `d`, `r = 0, 1` and `r > d` reductions, optimal `(2, 1)`-pop-stack algorithm of depth `2`, `120, 201, 210` characterization, Simion–Schmidt Fibonacci corollary, `[k]`-ary `List.wordsOn` / `List.exactOccSetWords` & Burstein bivariate GF | `GenStackStep`, `GenPopStackStep`, `isGenStackSortableWord_one_iff_isDepthStackSortableWord`, `isGenPopStackSortableWord_iff_of_lt`, `popStackSort2Alg`, `popStackSort2Alg_sorts_of_sortable`, `popStackSort2Alg_optimal`, `isGenPopStackSortableWord_two_two_iff_avoids`, `filter_isGenPopStackSortableWord_two_two_inversionSeqs`, `card_filter_isGenPopStackSortableWord_two_two_canonicalInvSeqs`, `isGenPopStackSortableWord_two_two_witness`, `card_perm_genPopStackSortable_two_two_eq_fib`, `genPopStackTwoTwoWords_eq_exactOccSetWords`, `card_exactOccSetWords_Icc_eq_card_genPopStackTwoTwoWords`, `bursteinDen_mul_bursteinWordGF`, `bursteinWordGF_eq_mul_inv` |
| Sec. 4.0–4.1 (lines 728–838) | Pattern-avoiding generating trees, succession rules & catalytic equations `(eqA1)`–`(eqA8)` for `𝐈(120, 201, 210)`, kernel roots `v_1..v_4`, disproofs & sharp repaired formulas for `A(0)` and `C(0)`, 24 printed counts | `treeChildren`, `SubtreeIso`, `SuccessionRule`, `subtreeGF`, `succession_rule_gtA`, `succession_rule_gtB`, `coeff_gfA210_one_canonical`, `eq_a1`..`eq_a8`, `kernelPoly_rootV1`..`kernelPoly_rootV4`, `gfA210_one_vanishing_roots_eq`, `gfA210_one_laurent_eq`, `gfA210_one_unique_of_vanishing_roots_eq`, `gfB210_one_one_vanishing_roots_eq`, `gfB210_one_one_laurent_eq`, `card_invSeqsAvoiding_pat210_initial`, `card_canonicalInvSeqsAvoiding_pat210_initial` |
| Sec. 4.2–4.3 (lines 840–889) | Succession rules, catalytic equations (with `PowerSeries.derivative`), and verified initial enumerations for `𝐈(120, 201, 1010)` (20 terms) and `𝐈(120, 201, 210, 1010)` (8 terms) | `succession_rule_pop_gtA`, `succession_rule_pop_gtB`, `succession_rule_pop_gtC`, `catalytic_pop_seriesAPop`, `catalytic_pop_seriesBPop`, `catalytic_pop_seriesCPop`, `constantCoeff_derivative_seriesAPop`, `coeff_gfAPop_one_canonical`, `card_invSeqsAvoiding_patPop_initial`, `card_canonicalInvSeqsAvoiding_patPop_initial`, `succession_rule_popD2_gtA`, `succession_rule_popD2_gtB`, `succession_rule_popD2_gtCD2`, `coeff_gfAPopD2_one_canonical`, `card_invSeqsAvoiding_patPopD2_initial` |

## Formalization Notes

During formalization of `InvSeqFinal.tex` (`arXiv:2401.06662v6`,
DMTCS vol. 27:1), four mathematical statement discrepancies in Sections 3.1 and 4.1 were verified by
machine-checked counterexamples and paired with sharp repaired theorems, and two minor prose notation
notes in Sections 3.2 and 4.3 were resolved:

1. **Depth-index shift between depth-`k` pop stacks and `LDI_k(n)` (`InvSeqFinal.tex:488–489`)**:
   Line 451 defines stack/pop-stack depth as the maximum number of *distinct values* (`≤ k`, i.e. at
   most `k - 1` strict descents per layer), whereas line 476 defines `WD_k(n, a)` and `LDI_k(n)`
   with up to `k` strict descents (`≤ k + 1` distinct values per layer). At `k = 1, n = 3`,
   `[0, 1, 0]` splits as `w_1 = [0] ∈ WD_1(1, 0)` and `w_2 = [1, 0] ∈ WD_1(2, 1)`
   (`min(w_2) = 0 ≥ 0 = max(w_1)`), so `[0, 1, 0] ∈ LDI_1(3)` (`|LDI_1(3)| = 6`), yet `[0, 1, 0]`
   contains `10` and is not depth-1 pop-stack sortable (`C_3 = 5`). Disproofs:
   `Papers.arxiv_2401_06662.ldiSeqs_one_three_counterexample_mem`,
   `Papers.arxiv_2401_06662.ldiSeqs_one_three_counterexample_not_depthPopStack`,
   `Papers.arxiv_2401_06662.ldiSeqs_ne_depthPopStackSortable`, and
   `Papers.arxiv_2401_06662.card_ldiSeqs_one_three_ne_catalan`. Sharp repairs (`1 ≤ k`):
   `Papers.arxiv_2401_06662.filter_isDepthPopStackSortableWord_eq_ldiSeqs_pred` and
   `Papers.arxiv_2401_06662.filter_isDepthPopStackSortableWord_canonicalInvSeqs_eq_ldiSeqs_pred`
   (depth-`k` pop-stack sortable inversion sequences equal `LDI_{k - 1}(n)`).

2. **Composition enumeration formula `(E1)` for `|LDI_k(n)|` (`InvSeqFinal.tex:497–502`)**:
   The displayed sum omits `\prod_{i=1}^t`, writes `m_i ≥ 0` instead of `m_i ≥ 1` (with `WD_k(0, a) = ∅`,
   proved equivalent to the positive-composition product sum in
   `Papers.arxiv_2401_06662.printedE1WeakSum_eq_printedE1ProdSum`), and overcounts non-maximal
   factorizations whenever layer `i` is constant (`a_i^{m_i}`) and `a_{i+1} = 0`. At `k = 1, n = 2`,
   `LDI_1(2) = {[0, 0], [0, 1]}` has cardinality `2`, whereas the product sum gives `3`, counting
   `[0, 0]` both via `ms = [2], as = [0]` and via `ms = [1, 1], as = [0, 0]`. Disproofs (both
   positive and weak compositions):
   `Papers.arxiv_2401_06662.printedE1ProdSum_ne_card_ldiSeqs` and
   `Papers.arxiv_2401_06662.printedE1WeakSum_ne_card_ldiSeqs`. Sharp repairs (`1 ≤ n`):
   `Papers.arxiv_2401_06662.card_ldiSeqs_eq_repairedE1Sum` and
   `Papers.arxiv_2401_06662.card_canonicalLdiSeqs_eq_repairedE1Sum` using `ldiLayerFactor`
   (`|WD_k(m_i, a_i)| - 1` when `i + 1 < t ∧ a_{i+1} = 0`).

3. **Leading-zero recursive formula `(E2)` for `|LDI_k(n, m_1)|` (`InvSeqFinal.tex:504–511`)**:
   In the decomposition `0^{m_1} w_2 \hat{w}`, prepending `0^{m_1 + m_2 - a_2}` to `\hat{w} - a_2`
   (of length `n - m_1 - m_2`) gives total length `n - a_2` rather than `n - m_1 - m_2`; the
   `m_2 = n - m_1` two-layer case contributes `\sum_{a_2 = 1}^{m_1} |WD_k(n - m_1, a_2)|` directly;
   the prose requires `a_2 > 0` (`InvSeqFinal.tex:504`) while the displayed equation (`InvSeqFinal.tex:509`)
   writes `0 ≤ a_2 ≤ m_1` (alongside `0 ≤ m_2` rather than `1 ≤ m_2`); and splitting `w_2 ∈ WD_k(m_2, a_2)`
   distinguishes constant `w_2 = a_2^{m_2}` (`1` choice, where `\hat{w}[0] > a_2` forces exact
   leading-zero run `m_1 + m_2 - a_2`) from non-constant `w_2` (`|WD_k(m_2, a_2)| - 1` choices, where
   `\hat{w}[0] = a_2` is also valid, so the shifted suffix ranges over
   `{0^{n - a_2}} ∪ ⋃_{s = m_1 + m_2 - a_2}^{n - a_2 - 1} LDI_k(n - a_2, s)`). At `(k, n, m_1) = (1, 2, 1)`
   (`LDI_1(2, 1) = {[0, 1]}`, size `1`) and `(1, 3, 1)`
   (`LDI_1(3, 1) = {[0, 1, 0], [0, 1, 1], [0, 1, 2]}`, size `3`), the printed sum gives `0` under both
   `0 ≤ a_2` and `1 ≤ a_2`. Disproofs:
   `Papers.arxiv_2401_06662.printedE2Sum_ne_card_two`,
   `Papers.arxiv_2401_06662.printedE2Sum_ne_card_three`,
   `Papers.arxiv_2401_06662.printedE2SumPosA2_ne_card_two`, and
   `Papers.arxiv_2401_06662.printedE2SumPosA2_ne_card_three`. Sharp repairs:
   `Papers.arxiv_2401_06662.card_ldiSeqsFirstZerosVal_eq_repaired`,
   `Papers.arxiv_2401_06662.card_ldiSeqsFirstZeros_eq_repairedE2`, and
   `Papers.arxiv_2401_06662.card_canonicalLdiSeqsFirstZeros_eq_repairedE2`.

4. **Displayed kernel-root indices and sign in Theorem 4.3 (`InvSeqFinal.tex:820–831`)**:
   Only the vanishing kernel roots `v_3 = 2x + 2x^2 + ⋯` and `v_4 = x - x^3 - ⋯` can be
   substituted into `A(v)` in `(eqA8)`, whereas `InvSeqFinal.tex:822–825, 831` prints `v_1, v_2`
   (which have `v_1(0) = v_2(0) = 1` and yield a simple pole `x⁻¹` in `A(0)`) and writes `+`
   instead of `-` before the `x^2` block in `C(0)`. Disproofs:
   `Papers.arxiv_2401_06662.gfA210_one_nonvanishing_roots_ne`,
   `Papers.arxiv_2401_06662.gfA210_one_nonvanishing_laurent_pole`,
   `Papers.arxiv_2401_06662.gfB210_one_one_nonvanishing_roots_ne`, and
   `Papers.arxiv_2401_06662.gfB210_one_one_vanishing_roots_add_ne`. Sharp repairs (matching all 24
   printed series terms `1..44808588430903068`):
   `Papers.arxiv_2401_06662.gfA210_one_vanishing_roots_eq`,
   `Papers.arxiv_2401_06662.gfA210_one_laurent_eq`,
   `Papers.arxiv_2401_06662.gfA210_one_unique_of_vanishing_roots_eq`,
   `Papers.arxiv_2401_06662.gfB210_one_one_vanishing_roots_eq`,
   `Papers.arxiv_2401_06662.gfB210_one_one_laurent_eq`,
   `Papers.arxiv_2401_06662.card_invSeqsAvoiding_pat210_initial`, and
   `Papers.arxiv_2401_06662.card_canonicalInvSeqsAvoiding_pat210_initial`.

5. **Minor prose notation notes (`InvSeqFinal.tex:686–687, 703, 877–886`)**:
   - Line 686–687 in Algorithm 3 writes `p_i` once where `w_i` is meant;
     `popStackSort2Alg` implements `w_i`. Line 703 states optimality for an `(r, 1)`-pop stack of
     depth `2` (under the standing `r ≤ d` assumption `r = d = 2` from lines 639–642);
     `popStackSort2Alg_sorts_of_sortable` holds for every `r : ℕ`, while `popStackSort2Alg_optimal`
     adds the necessary `2 ≤ r` executability hypothesis (since `r = 1, d = 2` cannot sort `201`).
   - Line 884 in the Section 4.3 proof writes `T_P(c_{m+1+j})` in an intermediate sentence where
     `T_P(c_{m+1-j})` is meant (matching the displayed rule on line 877, with `c_m = 0^m 1 0` on
     line 880, and the concluding sentence on line 886), proved in
     `Papers.arxiv_2401_06662.subtreeIso_popD2_gtB_append_lt`.
