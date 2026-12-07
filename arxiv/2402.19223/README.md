# Edit and Alphabet-Ordering Sensitivity of Lex-parse (`arXiv:2402.19223`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Edit and Alphabet-Ordering Sensitivity of Lex-parse* by Yuto
Nakashima, Dominik Köppl, Mitsuru Funakoshi, Shunsuke Inenaga, and Hideo Bannai
(`arXiv:2402.19223`).

All definitions, lemmas, observations, corollaries, and theorems from
`main.tex` are formalized and proved unconditionally under standard
Lean axioms inside `namespace Papers.arxiv_2402_19223`, with three minor compiled-source
boundary/phrase-count discrepancies documented in [`## Formalization Notes`](#formalization-notes)
alongside compiling disproofs and repaired statements.

## Source & Attribution

- **Title**: *Edit and Alphabet-Ordering Sensitivity of Lex-parse*
- **Author(s)**: Yuto Nakashima, Dominik Köppl, Mitsuru Funakoshi, Shunsuke Inenaga, Hideo Bannai
- **Copyright**: Copyright © 2024 Yuto Nakashima, Dominik Köppl, Mitsuru Funakoshi, Shunsuke Inenaga, Hideo Bannai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.19223 (`arXiv:2402.19223v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

- `CslibFrontier.Foundations.Data.List.EditDistance`: `EditOp`, `EditScript`, `Costs.unit`,
  `editDist`, `optScript_spec`, `editDist_le_cost` (used to define unit-cost edit distance
  `editDistUnit` and the edit sensitivity measures `msSub`, `msIns`, `msDel`).
- `CslibFrontier.Foundations.Data.List.SuffixArray`: `suffixArray`, `IsSuffixArray`,
  `isSuffixArray_suffixArray` (used for Lemmas 9–10 and suffix-order arguments).
- `CslibFrontier.Foundations.Data.List.CommonPrefix`: `List.lcpLen` and its monotonicity/prefix
  API (used in `lexLcp`, `lexStep`, and LCP computations throughout).
- `CslibFrontier.Foundations.Data.List.Lex`: lexicographic `LinearOrder` on `List α` and prefix
  order lemmas.
- `Mathlib`: `Nat.fib`, `Real.log`, `Asymptotics.IsBigO` (`=O[atTop]`), `Finset`, `OrderDual`.

## Module Architecture

- [Papers/arxiv_2402_19223.lean](Papers/arxiv_2402_19223/): top-level umbrella re-exporting all 12
  modules.
- [Defs.lean](Papers/arxiv_2402_19223/Defs.lean): core string, border, primitive, lex-parse (`lexParse`, `lexParseSize`),
  Lyndon factorization, Fibonacci word (`fibWord`, `fibG`, `lyndonFib`), edited family
  (`editedFibSub`, `editedFibDel`, `editedFibInsBin`, `editedFibInsSentinel`), and sensitivity
  (`msSub`, `msIns`, `msDel`, `aos`) definitions.
- [PrimitivesAndFib.lean](Papers/arxiv_2402_19223/PrimitivesAndFib.lean): Lemmas 1–3, Corollary 2, Fibonacci morphism
  alignment, and the boundary disproof and repair for Lemma 2(1).
- [BmsAndLexParse.lean](Papers/arxiv_2402_19223/BmsAndLexParse.lean): bidirectional macro schemes (`BidirectionalMacroScheme`,
  `bmsSize`), Navarro–Ochoa–Prezza Lemma 25 (`b(w) ≤ v(w)`), Kempa–Prezza substring bound, and
  Navarro–Ochoa–Prezza Theorem 26 (`v(w) ≤ 7 b(w) (⌊log₂ |w|⌋ + 1)`).
- [UpperBounds.lean](Papers/arxiv_2402_19223/UpperBounds.lean): macro-scheme edit sensitivity (`b(w₂) ≤ 9 b(w₁)`) and
  **Theorem 1** (`MS_sub`, `MS_ins`, `MS_del`, `AOS ∈ O(log n)`).
- [AlphabetOrdering.lean](Papers/arxiv_2402_19223/AlphabetOrdering.lean): Lemmas 13–18 (with boundary disproof and repair for
  Lemma 18) and **Theorem 4** (`v(F_k, ≺)` across all four parity/order cases).
- [AlphabetOrderingPadded.lean](Papers/arxiv_2402_19223/AlphabetOrderingPadded.lean): padded Fibonacci words
  `b^m · F_{2k}` (`m ≥ 3`) extending Theorem 4 to all lengths `n ≥ 11` and proving
  `AOS(v, n) ∈ Ω(log n)`.
- [LyndonFib.lean](Papers/arxiv_2402_19223/LyndonFib.lean): Chen–Fox–Lyndon uniqueness and Lemmas 4–9 (grouped Lyndon
  factorization of `F''_{2k}` and initial `k - 1` entries of `SA(F''_{2k})`).
- [EditLowerBounds.lean](Papers/arxiv_2402_19223/EditLowerBounds.lean): Lemma 10 (`SA(T_{2k})`), Observation 1,
  Corollary 1, Köppl–I top-two Fibonacci suffixes, and Lemma 11 (`maxsuf(T_{2k})`).
- [EditParse.lean](Papers/arxiv_2402_19223/EditParse.lean): Lemma 12 and **Theorem 3** (`v(T_{2k}) = 2k - 2` and
  `ED(F_{2k}, T_{2k}) = 1`).
- [EditVariants.lean](Papers/arxiv_2402_19223/EditVariants.lean): deletion family `D_{2k}` (`v(D_{2k}) = 2k - 2`) and
  binary-alphabet insertion family `I_{2,k}` (`v(I_{2,k}) = k + 1`).
- [EditSentinel.lean](Papers/arxiv_2402_19223/EditSentinel.lean): sentinel insertion family `I_{$,2k}` (`v(I_{$,2k}) = 2k`
  for `s < a < b`, `k ≥ 3`) and boundary disproof for `k = 6`.
- [EditSensitivity.lean](Papers/arxiv_2402_19223/EditSensitivity.lean): padded edit lower-bound families (`b^m · T_{2k}`,
  `b^m · D_{2k}`, `b^m · I_{2,k}`), **Theorem 2** (`MS_sub`, `MS_ins`, `MS_del ∈ Ω(log n)`),
  combined `Θ(log n)` theorem (`sensitivity_theta_log`), and concrete `Bool`/`Fin 3` witnesses.

## Claim-to-Declaration Map

All declarations live in `namespace Papers.arxiv_2402_19223`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §2 Preliminaries: primitives, occurrences, borders, lex-parse, Lyndon, Fibonacci words, sensitivity measures (`main.tex:126–200`) | `IsPrimitive`, `IsOccAt`, `occPositions`, `IsBorder`, `longestBorderLen`, `IsPrevSuffix`, `lexLcp`, `lexStep`, `lexParse`, `lexParseSize`, `IsLyndon`, `IsLyndonFactorization`, `IsGroupedLyndonFactorization`, `IsSignificantSuffix`, `fibWord`, `fibG`, `fibMorphism`, `lyndonMorphism`, `lyndonFib`, `editDistUnit`, `msSub`, `msIns`, `msDel`, `aos` | [Defs.lean](Papers/arxiv_2402_19223/Defs.lean) |
| Lemma 1 (`lem:primitive-square`, `main.tex:155`) | `isPrimitive_iff_occPositions_square`, `isPrimitive_iff_occPositions_square_card` | [PrimitivesAndFib.lean](Papers/arxiv_2402_19223/PrimitivesAndFib.lean) |
| Lemma 2(1)–(6) (`lem:fib-properties`, `main.tex:202–212`) | `longestBorderLen_fibWord` (repaired `k ≥ 4`), `longestBorderLen_fibWord_three_ne` (`k = 3` disproof), `occPositions_fibWord_sub_two`, `fibWord_eq_fibG_swap`, `fibG_eq_fibWord_swap`, `fibWord_no_bb`, `fibWord_no_aaa`, `isPrimitive_fibWord` | [PrimitivesAndFib.lean](Papers/arxiv_2402_19223/PrimitivesAndFib.lean) |
| Lemma 3 (`lem:FibFourOcc`, `main.tex:215`) | `occPositions_fibWord_sub_four`, `length_occPositions_fibWord_sub_four` | [PrimitivesAndFib.lean](Papers/arxiv_2402_19223/PrimitivesAndFib.lean) |
| §3 Bidirectional macro scheme & Navarro–Ochoa–Prezza bounds (`main.tex:251–279`) | `BidirectionalMacroScheme`, `bmsSize`, `bmsSize_le_lexParseSize`, `card_substringsOfLen_le_bmsSize_mul`, `lexParseSize_le_bmsSize_mul_log`, `bmsSize_edit_bound` | [BmsAndLexParse.lean](Papers/arxiv_2402_19223/BmsAndLexParse.lean), [UpperBounds.lean](Papers/arxiv_2402_19223/UpperBounds.lean) |
| **Theorem 1** (`thm:sensitivity_UB`, `main.tex:255`) | `msSub_isBigO_log`, `msIns_isBigO_log`, `msDel_isBigO_log`, `aos_isBigO_log`, `sensitivity_upper_bounds` | [UpperBounds.lean](Papers/arxiv_2402_19223/UpperBounds.lean) |
| **Theorem 2** (`thm:sensitivity_LB`, `main.tex:283`) | `msSub_isBigO_log_lower`, `msDel_isBigO_log_lower`, `msIns_isBigO_log_lower`, `edit_sensitivity_lower_bounds`, `sensitivity_theta_log` | [EditSensitivity.lean](Papers/arxiv_2402_19223/EditSensitivity.lean) |
| **Theorem 3** (`thm:comp-sensitivity_LB`, `main.tex:293`) | `lexParseSize_editedFibSub`, `exists_editDist_one_lexParseSize` | [EditParse.lean](Papers/arxiv_2402_19223/EditParse.lean) |
| Lemma 4 (`lem:infinite_LF`, `main.tex:348`) | `dropLast1_fibWord_even_eq_flatten`, `length_lyndonFib`, `isLyndonFactorization_fibWord_even` | [LyndonFib.lean](Papers/arxiv_2402_19223/LyndonFib.lean) |
| Lemma 5 (`lem:LF_morphism`, `main.tex:356`) | `lyndonMorphism_lt_of_lt`, `isLyndon_lyndonMorphism`, `isLyndonFactorization_lyndonMorphism`, `isGroupedLyndonFactorization_lyndonMorphism` | [LyndonFib.lean](Papers/arxiv_2402_19223/LyndonFib.lean) |
| Lemma 6 (`lem:LF_shrinked-factor`, `main.tex:377`) | `dropLast1_lyndonFib_eq_sigSuf`, `length_sigSuf`, `isLyndonFactorization_dropLast1_lyndonFib` | [LyndonFib.lean](Papers/arxiv_2402_19223/LyndonFib.lean) |
| Lemma 7 (`lem:LF_shrinked-Fib`, `main.tex:395`) | `dropLast2_fibWord_even_eq_flatten`, `isLyndonFactorization_dropLast2_fibWord_even` | [LyndonFib.lean](Papers/arxiv_2402_19223/LyndonFib.lean) |
| Lemma 8 (`lem:significant-suffix`, `main.tex:424`) | `sigSuf_prefix_phiPowA`, `sigSuf_lt_succ`, `sigSuf_lt_of_lt`, `isSignificantSuffix_sigSuf` | [LyndonFib.lean](Papers/arxiv_2402_19223/LyndonFib.lean) |
| Lemma 9 (`lem:significant-suf-orderA`, `main.tex:447`) | `dropLast2_fibWord_even_sigSuf_spec`, `suffixArray_dropLast2_fibWord_even` | [LyndonFib.lean](Papers/arxiv_2402_19223/LyndonFib.lean) |
| Lemma 10 (`lem:significant-suf-order`, `main.tex:471`) | `suffixArray_editedFibSub` | [EditLowerBounds.lean](Papers/arxiv_2402_19223/EditLowerBounds.lean) |
| Observation 1 (`obs:significant-substr`, `main.tex:489`) | `subX`, `subY`, `subZ`, `subZ_eq_cons_sigSuf`, `subX_eq_cons_editedFibSub`, `subY_eq_cons_dropLast2`, `subX_eq_subY_append_subZ` | [EditLowerBounds.lean](Papers/arxiv_2402_19223/EditLowerBounds.lean) |
| Corollary 1 (`coro:right-ref`, `main.tex:509`) | `isPrevSuffix_subZ`, `lexStep_subZ` | [EditLowerBounds.lean](Papers/arxiv_2402_19223/EditLowerBounds.lean) |
| Lemma 11 (`lem:maxsuf`, `main.tex:518`) | `fibWord_even_top_two_suffixes`, `maxsuf_editedFibSub` | [EditLowerBounds.lean](Papers/arxiv_2402_19223/EditLowerBounds.lean) |
| Corollary 2 (`coro:three-occ`, `main.tex:550`) | `occPositions_fibWord_in_editedFibSub` | [PrimitivesAndFib.lean](Papers/arxiv_2402_19223/PrimitivesAndFib.lean) |
| Lemma 12 (`lem:left-ref`, `main.tex:556`) | `isPrevSuffix_subX`, `lexStep_subX` | [EditParse.lean](Papers/arxiv_2402_19223/EditParse.lean) |
| §4 Deletion & insertion families (`main.tex:600–606`) | `lexParseSize_editedFibDel`, `lexParseSize_editedFibInsBin`, `lexParseSize_editedFibInsSentinel`, `lexParseSize_editedFibInsSentinel_six_ne_thirteen` | [EditVariants.lean](Papers/arxiv_2402_19223/EditVariants.lean), [EditSentinel.lean](Papers/arxiv_2402_19223/EditSentinel.lean) |
| §5 `AOS(v, n) ∈ Ω(log n)` (`main.tex:608–611`) | `lexParseSize_replicate_b_fibWord_even_lt`, `lexParseSize_replicate_b_fibWord_even_gt`, `aos_isBigO_log_lower` | [AlphabetOrderingPadded.lean](Papers/arxiv_2402_19223/AlphabetOrderingPadded.lean) |
| **Theorem 4** (`thmAOLowerBound`, `main.tex:613`) | `lexParseSize_fibWord_cases` | [AlphabetOrdering.lean](Papers/arxiv_2402_19223/AlphabetOrdering.lean) |
| Lemma 13 (`lemFourFactorsEvenN`, `main.tex:646`) | `lexParse_fibWord_even_lt` | [AlphabetOrdering.lean](Papers/arxiv_2402_19223/AlphabetOrdering.lean) |
| Lemma 14 (`lem:suf-suf`, `main.tex:680`) | `aoSuf_properties` | [AlphabetOrdering.lean](Papers/arxiv_2402_19223/AlphabetOrdering.lean) |
| Lemma 15 (`lem:ao-critical-suffix`, `main.tex:701`) | `isPrevSuffix_aoSufPrime_aoSuf`, `ao_critical_suffix_odd` | [AlphabetOrdering.lean](Papers/arxiv_2402_19223/AlphabetOrdering.lean) |
| Lemma 16 (`lemLogFactorsOddN`, `main.tex:755`) | `lexParse_fibWord_odd_lt` | [AlphabetOrdering.lean](Papers/arxiv_2402_19223/AlphabetOrdering.lean) |
| Lemma 17 (`lemFourFactorsOddN`, `main.tex:798`) | `lexParse_fibWord_odd_gt` | [AlphabetOrdering.lean](Papers/arxiv_2402_19223/AlphabetOrdering.lean) |
| Lemma 18 (`lemLogFactorsEvenN`, `main.tex:806`) | `lexParse_fibWord_even_gt` (repaired), `lexParse_fibWord_eight_ne_literal_lemma18` (`k = 8` disproof) | [AlphabetOrdering.lean](Papers/arxiv_2402_19223/AlphabetOrdering.lean) |

## Formalization Notes

Three minor boundary or indexing discrepancies in the compiled source of `arXiv:2402.19223`
(`main.tex`) do not affect any of the paper's main theorems
(Theorems 1–4); each is documented below with a compiling standard-Lean-axioms counterexample and
the sharp repaired statement proved in full:

1. **Lemma 2(1) (`itFibPropBorder`, `main.tex:205`, `arXiv:2402.19223`)**: The source states that
   the longest border of $F_k$ has length $f_{k-2}$ for every $k$. For $k = 3$, $F_3 = ab$ (with
   $a \neq b$) has no nonempty border, so its longest border has length $0 \neq 1 = f_1$. The
   disproof is proved in `Papers.arxiv_2402_19223.longestBorderLen_fibWord_three_ne`, and the
   sharp statement for $k \ge 4$ is proved in `Papers.arxiv_2402_19223.longestBorderLen_fibWord`.
2. **Insertion sentinel phrase count (`main.tex:603–605`, `arXiv:2402.19223`)**: For the sentinel
   insertion word $I_{\$, 2k} = F''_{2k} \cdot \$ba$ with $\$ \prec a \prec b$, the prose at
   `main.tex:603` writes size $2k + 1$, whereas the displayed factorization immediately below at
   `main.tex:605`,
   $F_{2k}[1..f_{2k-1}-2], (a Y_{k-3}, Z_{k-4}[..|Z_{k-4}|-2]), \dots, (a Y_1, Z_0[..|Z_0|-2]), a, ba, \$, b, a$,
   consists of $1 + 2(k - 3) + 5 = 2k$ phrases. The counterexample at $k = 6$ ($v(I_{\$, 12}) = 12
   \neq 13$) is proved in
   `Papers.arxiv_2402_19223.lexParseSize_editedFibInsSentinel_six_ne_thirteen`, and the exact
   value $v(I_{\$, 2k}) = 2k$ for all $k \ge 3$ is proved in
   `Papers.arxiv_2402_19223.lexParseSize_editedFibInsSentinel`. Additionally, to prove Theorem 2
   (`msIns_isBigO_log_lower`) for every nontrivial linearly ordered alphabet (including binary
   alphabets $|\alpha| = 2$ where no sentinel $\$ \prec a \prec b$ exists), [EditVariants.lean](Papers/arxiv_2402_19223/EditVariants.lean)
   and [EditSensitivity.lean](Papers/arxiv_2402_19223/EditSensitivity.lean) formalize the binary-alphabet insertion family
   $I_{2,k} = F''_{2k} \cdot aba = G_{2k} \cdot a$ with $v(I_{2,k}) = k + 1$ and
   $v(b^m \cdot I_{2,k}) = k + 3$.
3. **Lemma 18 (`lemLogFactorsEvenN`, `main.tex:806–812`, `arXiv:2402.19223`)**: For even $k \ge 6$
   and $b \prec a$, the displayed factorization at `main.tex:810` ends the descending Fibonacci run
   at $F_6$, yielding $k/2$ phrases instead of the $\lceil k/2 \rceil + 1 = k/2 + 1$ phrases needed
   for Theorem 4(d) (`main.tex:621`). The descending run continues one further step down to $F_4$
   before the final two single-letter phrases $b, a$, giving length $k/2 + 1$. The counterexample
   at $k = 8$ is proved in
   `Papers.arxiv_2402_19223.lexParse_fibWord_eight_ne_literal_lemma18`, and the repaired
   factorization is proved in `Papers.arxiv_2402_19223.lexParse_fibWord_even_gt`.
