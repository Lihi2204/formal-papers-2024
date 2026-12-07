# Revisiting the Folklore Algorithm for Random Access to Grammar-Compressed Strings (`arxiv-2407.08190`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, correctness proofs, space and
time complexity bounds, and Figure 1 running examples from Cleary, Winjum, Dood, and Inenaga
(`arXiv:2407.08190`).

## Source & Attribution

- **Title**: *Revisiting the Folklore Algorithm for Random Access to Grammar-Compressed Strings*
- **Author(s)**: Alan M. Cleary, Joseph Winjum, Jordan Dood, Shunsuke Inenaga
- **Copyright**: Copyright © 2024 Alan M. Cleary, Joseph Winjum, Jordan Dood, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.08190 (`arXiv:2407.08190v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes Sections 1–3 (`main.tex`, lines 1–538),
covering every mathematical definition, data structure, algorithm, correctness theorem, space and
time complexity bound, and Figure 1 example in the paper. Sections 4–5 and the Appendix
(Tables 1–6) report empirical C++/SDSL benchmark timings and compression ratios on the
Pizza&Chili and pangenome corpora rather than mathematical claims, and are outside formal proof
scope.

## Upstream Reuse

This formalization directly builds on canonical upstream definitions and theorems:

- `Mathlib.Computability.ContextFreeGrammar`: `ContextFreeGrammar`, `ContextFreeRule`, `Symbol`.
- `CslibFrontier.Foundations.Computability.ContextFreeGrammar`: `Derives.append_split`,
  `derives_nonterminal_iff`, `produces_nonterminal_iff`.
- `CslibFrontier.Computability.Languages.ChomskyNormalForm`: `Cslib.ChomskyNormalFormGrammar`,
  `Cslib.ChomskyNormalFormRule`, `ChomskyNormalFormGrammar.toCFG`.
- `Cslib.Foundations.Data.BitString`: `Cslib.BitString`.
- `CslibFrontier.Foundations.Data.BitString.Positions` and `.Weight`: `Cslib.BitString.positions`,
  `Cslib.BitString.weight`, `pairwise_positions`, `length_positions`, `mem_positions`.
- `CslibFrontier.Algorithms.Lean.Query.BinarySearch`: `Cslib.Algorithms.Lean.lowerBound`,
  `lowerBound_spec`, `Cslib.Query.lowerBoundQ`, `countQueries_lowerBoundQ_le`, `Cslib.FreeM`.

## Module Overview

- `Papers/arxiv_2407_08190.lean` — Top-level umbrella re-exporting all six submodules.
- `Papers/arxiv_2407_08190/Defs.lean` — Straight-line programs (`SLP`), 1-based substrings, CNF
  and RePair normal forms, `toCFG`/`toCNF` singleton-language bridges, DP rule-length array, and
  linear-size SLP-to-CNF conversion (`exists_equiv_cnf`).
- `Papers/arxiv_2407_08190/BitVector.lean` — 1-based `rank1`/`select1`, 0-based `select1Zero`,
  standard bitvector space formula, and Elias–Fano `SparseBitVector` with exact `rank`/`select`
  correctness, `lowerBoundQ` probe complexity, and the Okanohara–Sadakane space bound.
- `Papers/arxiv_2407_08190/Folklore.lean` — Algorithm 1 (Folklore random access), correctness,
  height and balanced `O(log n)` bounds, extremal CNF height families, space formulas (a)–(b), and
  the counterexample and repair for Algorithm 1 line 421.
- `Papers/arxiv_2407_08190/ModifiedFolklore.lean` — Stable expansion-length renumbering
  (`SLP.orderByLength`), space formulas (c)–(d), FRAS structures `(B_X, L, B_S)`, Algorithm 2
  (dense and Elias–Fano sparse), derivation-tree substring extraction, and the counterexample and
  repair for literal 1-based Algorithm 2 line 447.
- `Papers/arxiv_2407_08190/Complexity.lean` — CNF path equivalence, standard and sparse query
  complexity bounds, non-unary `O(n)` worst-case bound and unary-chain sharpness family, repaired
  FRAS space bounds, and information-theoretic disproof of literal `main.tex:531`.
- `Papers/arxiv_2407_08190/Examples.lean` — Figure 1 running examples (`fig1RePair`, `fig1SLP`,
  `fig1CNF`) and joint non-vacuity witness `headline_nonvacuity`.

## Main Results

All declarations live in `namespace Papers.arxiv_2407_08190`.

| Source (`main.tex`) | Mathematical Claim | Lean Declaration |
|---|---|---|
| Lines 113–148 | SLPs, CNF, RePair, singleton language equivalence | `SLP`, `SLP.IsCNF`, `SLP.IsRePair`, `SLP.language_toCFG_eq_singleton`, `SLP.language_toCNF_eq_singleton` |
| Lines 133, 475, 534 | Linear-size SLP-to-CNF conversion (`size ≤ 3 * size(G)`) | `SLP.exists_equiv_cnf` |
| Lines 149–151 | Derivation-tree substring extraction `T[p..q]` | `frasSubstringAccess`, `frasSubstringAccess_eq` |
| Lines 153–401 (Fig. 1) | Running examples on `T = "agagcgagagcgcgc"` | `fig1Text`, `fig1RePair_spec`, `fig1SLP_spec`, `fig1CNF_spec` |
| Lines 410–432, 471–472 | Algorithm 1 (Folklore) correctness & `O(h(G_CNF))` / `O(log n)` time | `folkloreAccess_eq`, `folkloreAccessLeftTable_eq`, `folkloreSteps_le_height`, `folkloreSteps_balanced_log` |
| Lines 91, 472 | Extremal CNF heights `log₂ n + 1` and `n` | `balancedDoublingCNF_spec`, `caterpillarCNF_spec` |
| Lines 471, 478–486 | DP lengths computation & space formulas (a)–(b) | `SLP.dpLengthsArray_getElem`, `SLP.dpLengths_additions_eq_size`, `folkloreGrammarBits`, `folkloreLengthBits`, `cnf_size_add_terminalRules` |
| Lines 491–497, 505–515 | Length-ordered renumbering & space formulas (c)–(d) | `SLP.orderByLength`, `SLP.orderByLength_text`, `SLP.orderByLength_isLengthOrdered`, `extendedGrammarBits_le_folkloreGrammarBits` |
| Lines 434–465, 513–522 | FRAS index `(B_X, L, B_S)` & Algorithm 2 correctness | `FRASIndex`, `uniqueLengths_rank1_eq_expLen`, `modifiedFolkloreAccess_eq`, `modifiedFolkloreSparseAccess_eq`, `frasAccess_eq` |
| Lines 524–529 | Standard bitvector space & Elias–Fano `SparseBitVector` rank/select/space | `standardBitVectorBits`, `SparseBitVector.efSelect_eq_select1`, `SparseBitVector.efRank_eq_rank1`, `SparseBitVector.efRank_probes_le`, `SparseBitVector.bitSize_le` |
| Lines 529–531 | Repaired FRAS metadata space bounds | `frasMetaBits_le`, `frasMetaBitsSparseL_le` |
| Line 533 | Equivalence of Algorithms 1 and 2 on ordered CNF | `modifiedFolklore_path_eq_folklore` |
| Line 534 | Balanced CNF standard `O(log n)` & sparse `O(log(n/|S|) + log n log(m/|L|))` query bounds | `modifiedFolklore_balanced_cnf_standard_time`, `frasSparseTotalProbes_balanced_cnf_le` |
| Line 535 | General non-unary SLP `O(n)` worst-case bound & unary sharpness | `modifiedFolkloreForSteps_noUnary_le`, `unaryChainSLP_spec` |
| All predicates | Unconditional non-degenerate joint non-vacuity | `headline_nonvacuity` |

## Formalization Notes

During formalization of `arXiv:2407.08190`, four points in the compiled LaTeX source
(`main.tex`) required clarification or repair relative to their
literal statements; for each, we commit both a public counterexample theorem under standard Lean
axioms and the corresponding sharp repaired theorem:

1. **Algorithm 1 left-child lookup (`main.tex:421` vs. `main.tex:471`, `arXiv:2407.08190`).**
   The prose (`main.tex:471`) defines `A` as the array of expansion lengths of every non-terminal
   (`A[i] = |expand(X_i)|`), whereas Algorithm 1 line 421 reads `leftLength ← A[X_i]` instead of
   `A[G_CNF[X_i]_l]`. Under `A[i] = |expand(X_i)|`, `p ≤ A[X_i]` always holds along valid queries,
   causing the literal pseudocode to descend exclusively into left children and return `T[1]`
   (`folkloreLiteral_always_left_of_le`). On the reduced CNF grammar `abCNF` deriving `"ab"`,
   `folkloreLiteral_counterexample` proves that literal line 421 returns `'a'` instead of `'b'`
   at `p = 2`. We formalize both repairs: reading `A[X_l]` (`folkloreAccess_eq`) and storing
   left-child lengths `A_left[X_i] = |expand(X_l)|` where line 421 holds verbatim
   (`folkloreAccessLeftTable_eq`).

2. **Algorithm 2 offset adjustment under 1-based indexing (`main.tex:447` vs. `main.tex:113, 407`, `arXiv:2407.08190`).**
   The paper specifies 1-based indexing ("Indexes start at 1", `main.tex:113, 407`), under which
   `select(B_S, 1) = 1`, so literal line 447 (`p ← p - select(B_S, r)`) yields a 0-based offset
   in `{0, ..., |Y_r| - 1}`, whereas the loop comparison on line 453 (`if p ≤ length`) expects a
   1-based offset in `{1, ..., |Y_r|}`. On the reduced length-ordered CNF/SLP `abaCNF` deriving
   `"aba"`, `modifiedFolkloreLiteral1Based_counterexample` proves that literal 1-based line 447
   returns `'a'` instead of `'b'` at `p = 2`. The sharp repair `p ← p - select1(B_S, r) + 1`
   coincides with `p ← p - select1Zero(B_S, r)` using SDSL's 0-based `select_1` (`main.tex:548`)
   and is proved exact in `modifiedFolkloreAccess_eq` and `modifiedFolkloreSparseAccess_eq`.

3. **FRAS sparse-bitvector metadata space bound (`main.tex:531`, `arXiv:2407.08190`).**
   Line 531 bounds the space for `(B_S, B_X, L)` by
   `|S|(2 + log(n/|S|)) + |L|(2 + log(m/|L|)) + |L| lg |L|` bits. Because `L` stores `|L|`
   distinct rule expansion lengths from `{1, ..., n}` (`main.tex:516`), the final term cannot be
   `|L| lg |L|` in general. On the family `spaceCounterexampleSLP` of `(2^30)^4 = 2^120` reduced,
   non-unary, length-ordered 7-rule SLPs with fixed `(n, m, |S|, |L|) = (2^33 + 4, 7, 2, 7)`,
   `paperClaimedMetaBits n 7 2 7 < 105`, and `fras_space_literal_impossible` proves by pigeonhole
   that no injective bitstring encoding of `L` can satisfy the literal line 531 bound. We prove
   two sharp repairs: `|S|(2 + log₂(n/|S|)) + |L|(2 + log₂(m/|L|)) + |L| ⌈log₂(n + 1)⌉` for the
   fixed-width array `L` (`frasMetaBits_le`), and
   `|S|(2 + log₂(n/|S|)) + |L|(2 + log₂(m/|L|)) + |L|(2 + log₂((n + 1)/|L|))` when `L` is also
   encoded as an Elias–Fano sparse bitvector (`frasMetaBitsSparseL_le`).

4. **Non-unary hypothesis for the `O(n)` general-SLP worst-case bound (`main.tex:535`, `arXiv:2407.08190`).**
   Line 535 states that without CNF conversion or balancing, the worst-case runtime of Algorithm 2
   is `O(n)`. Under the general SLP definition (`main.tex:119-135`), unary non-terminal chains
   `X_0 → c, X_{k+1} → X_k` (`unaryChainSLP`) are reduced, length-ordered SLPs with `n = 1`
   requiring `m - 1` inner-loop iterations (`unaryChainSLP_spec`). Excluding unary non-terminal
   productions (`SLP.IsNoUnaryNonterminal`, satisfied by every CNF and RePair grammar and by
   standard grammar compressors) yields the sharp worst-case bound `≤ 2 * n` inner-loop iterations
   (`modifiedFolkloreForSteps_noUnary_le`).
