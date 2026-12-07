# Runs in Paperfolding Sequences (`arXiv:2412.17930v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Runs in Paperfolding Sequences*
- **Author(s)**: Jeffrey Shallit
- **Copyright**: Copyright © 2025 Jeffrey Shallit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.17930 (`arXiv:2412.17930`); DOI: https://doi.org/10.1017/S0004972725100440; Bull. Aust. Math. Soc. 113 (2026) 216-230
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source article (`arXiv:2412.17930v2`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

This directory formalizes all definitions, propositions, lemmas, theorems, worked examples, tables, Walnut verification properties, and diagrammed automata in the compiled LaTeX source `arxiv2.tex` (`arXiv:2412.17930v2`), Sections 1–5, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Canonical Carriers**: Finite words and runs use `List ℤ` and `List ℕ`; infinite words, regular paperfolding, overlap-freeness, squares, palindromes, and factor complexity use `ℕ → ℤ`, `ℕ → ℕ`, `TauCeti.paperfolding`, `InfiniteWord.oneSidedWordFactors`, `InfiniteWord.oneSidedLanguageOfLength`, `InfiniteWord.oneSidedComplexity`, `List.IsWordSquare`, `List.IsWordOverlap`, `List.IsOverlapFreeWord`, `List.IsOverlapFreeInf`, and `List.Palindrome`; finite automata, `2`-automatic sequences, and `2`-synchronized sequences use Mathlib `DFA`, `TauCeti.DFAO`, `TauCeti.IsAutomatic`, and `Computability.IsSynchronizedSeq`; order-preserving enumeration uses `Nat.nth`; and finite and infinite simple continued fractions use `GenContFract.continuant`, `GenContFract.continuantMatrix`, `GenContFract.regularCF`, `GenContFract.finEvalList`, `GenContFract.infEvalInt`, `GenContFract.cfDigit`, `Dynamics.cfPartQuotNat`, and `Irrational`.

## Formalization Notes

Two minor index/threshold discrepancies in the compiled LaTeX source `arxiv2.tex` (`arXiv:2412.17930v2`) are noted below alongside their Lean counterexamples and repaired formulations:

1. **Index Upper Bound in Theorem 4, Equation (3) (`arxiv2.tex:407–422`)**: For a finite unfolding list $\mathbf{f}$ of length $\ge 2$ with associated sequence $\mathbf{g}$, Equation (3) prints $E_{\mathbf{f}}[n] + \varepsilon_n = 2n$ for $1 \le n < 2^{n-1}$, writing $2^{n-1}$ in place of $2^{|\mathbf{f}|-1}$ (whereas $|P_{\mathbf{g}}| = 2^{|\mathbf{g}|} - 1 = 2^{|\mathbf{f}|-1} - 1$, matching the accompanying Walnut check `$lnk(g,y) & n<=y` at `arxiv2.tex:432–433`). Literally, $1 < 2^{1-1} = 1$ fails at $n = 1$ (`Papers.arxiv_2412_17930.not_one_lt_two_pow_zero`), while for $\mathbf{f} = [1, 1]$ ($|\mathbf{f}| = 2$, $|E_{\mathbf{f}}| = 2$, $|P_{\mathbf{g}}| = 1$) and $n = 3$, the condition $1 \le 3 < 2^{3-1} = 4$ holds even though $n = 3$ lies beyond the defined lengths of $E_{\mathbf{f}}$ and $P_{\mathbf{g}}$ (`Papers.arxiv_2412_17930.not_pfRunEndAt_add_eps_literal_bound` in [`EndPositions.lean`](Papers/arxiv_2412_17930/EndPositions.lean)). The intended finite range $1 \le n < 2^{|\mathbf{f}|-1}$ is proved in `Papers.arxiv_2412_17930.pfRunEndAt_add_eps_eq_two_mul`, its infinite counterpart for all $n \ge 1$ in `Papers.arxiv_2412_17930.infPfRunEnd_add_eps_eq_two_mul`, and the Walnut check in `Papers.arxiv_2412_17930.walnut_thm3_check` ([`SyncRunAutomata.lean`](Papers/arxiv_2412_17930/SyncRunAutomata.lean)).
2. **Right-Special Factor Threshold at Length `5` in Proof of Theorem 11 (`arxiv2.tex:592–605`)**: Theorem 11 states that the run-length subword complexity is $4n + 4$ for every $n \ge 6$. In its proof, lines `592` and `604–605` state that for $|x| \ge 5$ there are at most four (and in line `592`, "exactly four") right-special factors of length $|x|$, accompanied by `eval nofive` with `n>=5` and position inequalities `i<j & j<k & k<l & l<m`. For `regularUnfolding` ($1^\omega$), `infPfRunLen0 regularUnfolding` has $p(5) = 23 \le 23$ (`Papers.arxiv_2412_17930.oneSidedComplexity_infPfRunLen0_regular_five_le`) and $p(6) = 28$ (`Papers.arxiv_2412_17930.IsUnfoldingSeq.oneSidedComplexity_infPfRunLen0_six`), and every factor of length $\ge 2$ has at most two right extensions (`Papers.arxiv_2412_17930.IsUnfoldingSeq.infPfRunLen0_right_extensions_le_two`), yielding at least $5$ right-special factors of length $5$ (`Papers.arxiv_2412_17930.five_le_infPfRunLen0_right_special_card_regular_five` in [`SubwordComplexity.lean`](Papers/arxiv_2412_17930/SubwordComplexity.lean)). For all $n \ge 6$, there are indeed exactly four right-special factors (`Papers.arxiv_2412_17930.IsUnfoldingSeq.infPfRunLen0_right_special_card`), so Theorem 11 itself ($p(n) = 4n + 4$ for $n \ge 6$, `Papers.arxiv_2412_17930.IsUnfoldingSeq.oneSidedComplexity_infPfRunLen0`) holds as stated.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2412_17930.lean`](Papers/arxiv_2412_17930/) | Top-level public export for the formalization |
| [`Defs.lean`](Papers/arxiv_2412_17930/Defs.lean) | `FoldSym`, `IsUnfoldingList`, `IsUnfoldingSeq`, `pfWord`, `pfAt`, `infPfWord`, `infPfWord_injective`, `uncountable_infPfWords`, `assocList`, `assocSeq`, `regularUnfolding`, `regularPf_examples_tab1` |
| [`Runs.lean`](Papers/arxiv_2412_17930/Runs.lean) | `blockRuns`, `runLengths`, `runStarts`, `runEnds`, `pfRuns`, `pfRunStarts`, `pfRunEnds`, `pfRunLenAt`, `pfRunStartAt`, `pfRunEndAt`, `pfRuns_append_singleton`, `length_pfRuns`, `regularPf_runs_tab2`, `infPfRunLen`, `infPfRunStart`, `infPfRunEnd` |
| [`EndPositions.lean`](Papers/arxiv_2412_17930/EndPositions.lean) | Dyadic recurrences (`pfAt_two_mul_add_one`, `pfAt_two_mul`, `infPfWord_two_mul_add_one`, `infPfWord_two_mul`), ending-position formulas (`pfRunEndAt_add_eps_eq_two_mul`, `infPfRunEnd_add_eps_eq_two_mul`), `augPf`, `extendUnfolding`, the `{1, 2, 3}` run-length bound, and bridges to `List.runLengths` and `InfiniteWord` runs |
| [`Automata.lean`](Papers/arxiv_2412_17930/Automata.lean) | LSD-first binary tape encodings (`lsdBits`, `unpadFoldSym`, `encodeTape2`, `encodeTape3`) and base automata `lnkDFA`, `foldDFAO`, `assocDFA` (Figure 1), and `assocFoldDFAO` |
| [`SyncStartAutomaton.lean`](Papers/arxiv_2412_17930/SyncStartAutomaton.lean) | Minimal `17`-state synchronized starting-position DFA `spDFA` (`card_spState`, `spDFA_minimal`, `mem_accepts_spDFA`, `encodeTape3_mem_accepts_spDFA`) and Walnut checks `spDFA_partial_fun` .. `spDFA_boundary_ne` (`tmp1`..`tmp8`) |
| [`SyncRunAutomata.lean`](Papers/arxiv_2412_17930/SyncRunAutomata.lean) | Minimal `13`-state synchronized ending-position DFA `epDFA` (`epDFA_minimal`, `mem_accepts_epDFA`, `exists_sp_ep_synchronized_automata`, `walnut_thm3_check`) and minimal `31`-state run-length DFAO `rlDFAO` (`rlDFAO_minimal`, `output_eval_rlDFAO`, `walnut_prop4_check`) |
| [`Factors.lean`](Papers/arxiv_2412_17930/Factors.lean) | Overlap-freeness (`isOverlap_iff_isWordOverlap`, `isOverlapFreeInf_infPfRunLen`, `isOverlapFreeWord_pfRuns`, `infPfRunLen_overlapFree`, `pfRuns_overlapFree`), square characterization (`infPfRunLen_square_eq`, `pfRuns_square_eq`, `infPfRunLen_wordSquare_eq`, `pfRuns_wordSquare_eq`), presence of all three squares for `|f| ≥ 7` with sharpness at `|f| = 6`, and `List.Palindrome` classification of all `8` nonempty palindromes |
| [`SubwordComplexity.lean`](Papers/arxiv_2412_17930/SubwordComplexity.lean) | Allouche's `4 * m` complexity theorem (`oneSidedComplexity_infPfWord0`, `m ≥ 7`), run-length subword complexity `4 * n + 4` (`oneSidedComplexity_infPfRunLen0`, `n ≥ 6`), right-special factor count (`infPfRunLen0_right_special_card`), and `n = 5` sharpness |
| [`Regular.lean`](Papers/arxiv_2412_17930/Regular.lean) | Regular run sequences (`regRunLen`, `regRunEnd`, `regRunStart`), `TauCeti.paperfolding` bridge (`infPfWord_regularUnfolding_succ_eq_paperfolding`, `isAutomatic_infPfWord_regularUnfolding`, `not_eventually_periodic_infPfWord_regularUnfolding`), specialized automata `rlrDFAO` (Figure 2), `spRegDFA` (Figure 3), `epRegDFA` (Figure 4), and `ttDFA` (Figure 5), `2`-automaticity `isAutomatic_regRunLen`, `2`-synchronizedness (`isSynchronizedSeq_regRunStart`, `isSynchronizedSeq_regRunEnd`, `isSynchronizedSeq_regT`), congruence identities, Walnut checks (`walnut_test32a_check`, `walnut_parta_check`, `walnut_partb_check`, `walnut_partc_check`), and `hendriks_sum_property` |
| [`ContinuedFractions.lean`](Papers/arxiv_2412_17930/ContinuedFractions.lean) | Continued-fraction folding lemma (`cf_folding_lemma`, `cf_folding_lemma_convergent`, `cf_folding_lemma_rat`), Kempner-type sums (`kempnerFinite`, `kempnerFiniteRat`, `kempnerInf`), simple continued fractions (`continuant_kempnerCFList`, `kempnerFinite_eq_finEvalList`, `regularCF_kempnerFiniteRat`, `kempnerInf_eq_infEvalInt`, `cfDigit_kempnerInf`, `cfPartQuotNat_kempnerInf`), `irrational_kempnerInf`, `uncountable_kempnerInf`, `kempner_example_5`, and the regular specialization (`regular_kempnerInf_eq`, `cfPartQuotNat_regular_kempnerInf`) |

## Paper-to-Lean Correspondence

| Paper Item (`arxiv2.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 1 (Eq. (1), Table 1, Table 2) | `pfWord`, `pfAt`, `infPfWord`, `infPfWord_two_pow`, `uncountable_infPfWords`, `regularPf_examples_tab1`, `regularPf_runs_tab2` |
| Proposition 1 (`arxiv2.tex:225`, run count `2^(|f|-1)`) | `pfRuns_append_singleton`, `length_pfRuns`, `length_pfRunStarts_of_isUnfoldingList`, `length_pfRunEnds_of_isUnfoldingList` |
| Theorem 3 (`arxiv2.tex:378`, 17-state `sp` & 13-state `ep`) | `spDFA`, `spDFA_minimal`, `mem_accepts_spDFA`, `epDFA`, `epDFA_minimal`, `mem_accepts_epDFA`, `exists_sp_ep_synchronized_automata` |
| Theorem 4 (`arxiv2.tex:394`, Eqs. (2)–(3), `E_f[n] + ε_n = 2n`) & Figure 1 | `pfRunEndAt_add_eps_eq_two_mul`, `infPfRunEnd_add_eps_eq_two_mul`, `assocDFA`, `mem_accepts_assocDFA`, `walnut_thm3_check` |
| Proposition 5 (`arxiv2.tex:454`, run lengths in `{1, 2, 3}`) & 31-state `RL` | `IsUnfoldingList.mem_pfRuns_one_two_three`, `IsUnfoldingSeq.infPfRunLen_mem_one_two_three`, `rlDFAO`, `rlDFAO_minimal`, `output_eval_rlDFAO`, `walnut_prop4_check` |
| Theorem 7 (`arxiv2.tex:499`, overlap-freeness) | `isOverlap_iff_isWordOverlap`, `IsUnfoldingSeq.isOverlapFreeInf_infPfRunLen`, `IsUnfoldingList.isOverlapFreeWord_pfRuns`, `IsUnfoldingSeq.infPfRunLen_overlapFree`, `IsUnfoldingList.pfRuns_overlapFree` |
| Theorem 8 (`arxiv2.tex:517`, squares in run lengths) | `IsUnfoldingSeq.infPfRunLen_square_eq`, `IsUnfoldingList.pfRuns_square_eq`, `IsUnfoldingSeq.infPfRunLen_wordSquare_eq`, `IsUnfoldingList.pfRuns_wordSquare_eq` |
| Proposition 9 (`arxiv2.tex:544`, all three squares for `|f| ≥ 7`) | `IsUnfoldingList.squares_mem_pfRuns_of_seven_le`, `IsUnfoldingSeq.squares_mem_infPfRunLen`, `not_three_two_one_square_pfRuns_len_six` |
| Theorem 10 (`arxiv2.tex:551`, eight nonempty palindromes) | `IsUnfoldingSeq.infPfRunLen_palindrome_mem'`, `IsUnfoldingList.pfRuns_palindrome_mem'`, `forall_palindrome_eight`, `IsUnfoldingSeq.infPfRunLen_palindrome_mem`, `IsUnfoldingList.pfRuns_palindrome_mem`, `exists_pfRuns_palindrome_all_eight`, `exists_infPfRunLen_palindrome_all_eight` |
| Theorem 11 (`arxiv2.tex:577`, `4n + 4` subword complexity for `n ≥ 6`) | `IsUnfoldingSeq.oneSidedComplexity_infPfWord0`, `IsUnfoldingSeq.oneSidedComplexity_infPfRunLen0`, `oneSidedComplexity_infPfRunLen0_regular_five_ne` |
| Section 4 (`arxiv2.tex:620–705`, Figures 2, 3, 4 & Bunder et al. Thms 2.1, 2.2, 3.2) | `infPfWord_regularUnfolding_succ_eq_paperfolding`, `isAutomatic_infPfWord_regularUnfolding`, `rlrDFAO`, `output_eval_rlrDFAO`, `isAutomatic_regRunLen`, `regRunLen_eq_one_iff`, `spRegDFA`, `epRegDFA`, `isSynchronizedSeq_regRunStart`, `isSynchronizedSeq_regRunEnd`, `regRunEnd_of_mod_four_eq_one`, `walnut_test32a_check` |
| Theorem 12 (`arxiv2.tex:709`, Hendriks's sum property) & Figure 5 | `regT`, `regT_eq`, `ttDFA`, `mem_accepts_ttDFA`, `isSynchronizedSeq_regT`, `hendriks_sum_property`, `walnut_parta_check`, `walnut_partb_check`, `walnut_partc_check` |
| Theorem 13 (`arxiv2.tex:774`, Kempner CFs) & Section 5 (`arxiv2.tex:765–768`) | `continuant_kempnerCFList`, `kempnerFinite_eq_finEvalList`, `regularCF_kempnerFiniteRat`, `kempnerInf_eq_infEvalInt`, `cfDigit_kempnerInf`, `cfPartQuotNat_kempnerInf`, `irrational_kempnerInf`, `uncountable_kempnerInf`, `kempner_example_5`, `regular_kempnerInf_eq`, `cfPartQuotNat_regular_kempnerInf` |
| Lemma 15 (`arxiv2.tex:803`, CF folding) | `cf_folding_lemma`, `cf_folding_lemma_real`, `cf_folding_lemma_convergent`, `cf_folding_lemma_rat` |

## Building

```bash
lake build
```
