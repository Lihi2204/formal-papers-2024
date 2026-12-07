# String Partition for Building Long Burrows–Wheeler Transforms (`arXiv:2406.10610`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical propositions and theorems in Enno Adler, Stefan Böttcher,
and Rita Hartel, *String Partition for Building Long Burrows-Wheeler Transforms*
(`arXiv:2406.10610`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using `Cslib.Algorithms.Lean.SuffixArray` and
`Cslib.Algorithms.Lean.BurrowsWheeler` from `cslib-frontier`.

## Source & Attribution

- **Title**: *String Partition for Building Long Burrows-Wheeler Transforms*
- **Author(s)**: Enno Adler, Stefan Böttcher, Rita Hartel
- **Copyright**: Copyright © 2024 Enno Adler, Stefan Böttcher, Rita Hartel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.10610 (`arXiv:2406.10610v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

This formalization covers every mathematical definition, proposition, theorem, edge case, and
combinatorial size bound in `main.tex` (Sections 3–4, the Section 6 Step-1 word-count bound,
Appendix A, and Appendix B). Empirical benchmarks on genomic datasets in Section 7 and the C++
software implementation `partDNA` in Section 5 are outside the mathematical proof scope.

- **`Papers/arxiv_2406_10610/Defs.lean`**: alphabets (`MultiChar`, `BwtChar`), sentinel-terminated
  strings `termString` (`WithBot α`), single-string suffix array `saOfString` and BWT `bwtOfString`,
  suffix-array prefix `PSA(S)` (`psaList`, `psaVal`), predecessor index `Ω(j)` (`omegaPred`),
  partitioned words `W_j` (`partWord`) and `W'_j` (`termPartWord`), partition coordinate maps
  `wordInt`/`posInt`/`wordNat`/`posNat`, and multi-string suffix/document arrays
  (`IsMultiSuffixArray`, `multiSuffixArray`, `docArray`, `sufArray`, `multiBwtRaw`, `multiBwt`,
  `concatMulti`).
- **`Papers/arxiv_2406_10610/Partition.lean`**: Propositions 1–3, Theorem 2 (`theorem:suffix_array`),
  Theorem 1 (`theorem:partition`), `k = 0` and `k = n` edge cases, exact bridges to
  `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast` on both `termString S` and `concatMulti W'`,
  compiling witnesses for the length off-by-one noted below, and a concrete multi-word witness.
- **`Papers/arxiv_2406_10610/SAIS.lean`**: `DNABase` (`A < C < G < T`), SA-IS suffix types
  (`IsSType`, `IsLType`, `IsLMS`), Appendix B Theorem 2 (compiled as Theorem 2 due to
  `\setcounter{theorem}{0}` at `main.tex:737`; in both general least-symbol and DNA forms),
  reduced-problem size comparison with SA-IS, Section 6 run-count bound `≤ n / h + 1`, and concrete
  verification on the paper's 30-base DNA example `CAAAACAAACCGTAAAACAAACCGGAACAA`.
- **`Papers/arxiv_2406_10610.lean`**: top-level module exporting all three submodules.

## Main Results

| Source result (`main.tex`) | Lean declaration (`Papers.arxiv_2406_10610.*`) |
| :--- | :--- |
| Preliminaries BWT equivalence (`main.tex:402`) | `bwtOfString_eq_bwtLast` |
| Edge case `k = 0` (`main.tex:428`) | `partition_zero_word` |
| Edge case `k = n` (`main.tex:430-438`) | `partition_full_word`, `multiBwt_partition_full` |
| Theorem 1 (`theorem:partition`, `main.tex:440-452`, `738-746`) | `multiBwtRaw_partition_getElem`, `multiBwt_partition_getElem`, `bwtOfString_eq_remove_hash_run`, `multiBwt_eq_append_replicate_hash`, `multiBwt_eq_map_collapseHash_bwtLast_concat`, `bwtLast_termString_eq_remove_hash_run` |
| Section 6 Step-1 word-count bound (`main.tex:515`) | `card_allMinRunStarts_le_div`, `card_reducedProblemPositions_le_div_add_one` |
| Proposition 1 (`lemma:first_letter`, `main.tex:657-659`) | `position_eq_zero_of_mem_psa_or_neg_one`, `posNat_eq_zero_iff_mem_psaList` |
| Proposition 2 (`lemma:not_first_letter`, `main.tex:665-667`) | `word_and_position_pred_of_not_mem_psa` |
| Proposition 3 (`lemma:ordering`, `main.tex:675-677`) | `termPartWord_drop_lt_of_suffix_lt` |
| Theorem 2 (`theorem:suffix_array`, `main.tex:707-719`) | `isMultiSuffixArray_targetPartitionGSA`, `multiSuffixArray_partition`, `sufArray_partition_getElem`, `docArray_partition_getElem` |
| Appendix B Theorem 2 (`main.tex:787-789`, compiled as Theorem 2 due to `\setcounter{theorem}{0}` at `main.tex:737`) | `isLMS_of_minChar_run_or_sentinel`, `isLMS_of_dna_A_run_or_sentinel` |
| Appendix B reduced problem size comparison (`main.tex:797`) | `reducedProblemPositions_subset_lmsPositions`, `card_reducedProblemPositions_le_card_lmsPositions` |
| Concrete witnesses | `partition_nonvacuity_witness`, `paperExampleDNA_lms_witness` |

## Formalization Notes

1. **Total length `m = (n + 1) + l` vs. literal `m = n + l` (`main.tex:442`, `main.tex:708`, `main.tex:739`) and `#^(n + 1)` vs. `#^n` (`main.tex:438`) in `arXiv:2406.10610`**:
   In Section 3 (`main.tex:394-396`), a string `S = a_0 ⋯ a_{n-1}` of `n` alphabet symbols has
   `a_n = $` appended, so the terminated string has length `n + 1`, its suffix array `SA(S)` is a
   permutation of `{0, …, n}` of length `n + 1`, `BWT(S)` has length `n + 1`, and the partitioned
   words `W_0, …, W_k` (`l = k + 1`) partition `{-1, 0, …, n - 1}` and therefore satisfy
   `∑ |W_i| = n + 1`. Consequently, the terminated collection `W'_i = W_i + #_i` and `BWT(W)` have
   total length `m = (n + 1) + l` (for example, in the paper's own running example at
   `main.tex:327-356`, `n = 30`, `l = 9`, `|BWT(S)| = 31`, and `|BWT(W)| = 40 = 31 + 9`), rather
   than `n + l`. Similarly, in the `k = n` edge case (`main.tex:438`), `BWT(W) = BWT(S) + #^(n + 1)`
   rather than `BWT(S) + #^n`. We formalize the sharp statements with `m = (n + 1) + l` (valid for
   all `0 ≤ k ≤ n`) and record compiling counterexamples to the literal `n + l` and `#^n` counts in
   `Papers.arxiv_2406_10610.literal_length_formula_counterexample` and
   `Papers.arxiv_2406_10610.literal_full_hash_count_counterexample`.
2. **Typographical variable name in Proposition 2 (`main.tex:666`)**:
   The statement of Proposition 2 (`lemma:not_first_letter`) quantifies over `q` with `0 ≤ q < n`
   and writes `position(i - 1) = position(i) - 1`, whereas its proof (`main.tex:670`) uses `q`;
   `Papers.arxiv_2406_10610.word_and_position_pred_of_not_mem_psa` uses `q`.
3. **Proof index in Proposition 3 (`main.tex:680-704`)**:
   In the proof of Proposition 3 (`lemma:ordering`), taking `c ≥ 0` minimal with either
   `S[i + c] ≠ S[j + c]` or `i + c ∈ PSA(S)` would yield `c = 0` when `i ∈ PSA(S)` and
   `S[i] = S[j]`; the word end-marker `#_v` is reached at the first strictly positive offset
   `r_i = PSA(S)[word(i)] - i ≥ 1`. The proposition statement itself holds unconditionally for all
   `0 ≤ i, j ≤ n` and is proved in full in
   `Papers.arxiv_2406_10610.termPartWord_drop_lt_of_suffix_lt`.
4. **Run-length threshold `d ≥ h` vs. `d > h` (`main.tex:473`, `main.tex:797`)**:
   Section 5 (`main.tex:473`) splits before runs of at least `h` `A`-symbols (`d ≥ h`), whereas the
   closing sentence of Appendix B (`main.tex:797`) writes `d > h`. The Appendix B theorem
   (`main.tex:787`, compiled as Theorem 2 in the LaTeX output due to `\setcounter{theorem}{0}` at
   `main.tex:737`) and `Papers.arxiv_2406_10610.card_reducedProblemPositions_le_card_lmsPositions`
   hold for every nonempty run threshold `d ≥ h` (and therefore also for `d > h` by instantiating
   at `h + 1`).
