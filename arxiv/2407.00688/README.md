# On the Number of Quantifiers Needed to Define Boolean Functions

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Carmosino, Ronald Fagin, Neil Immerman, Phokion Kolaitis, Jonathan Lenchner, and Rik Sengupta, *On the Number of Quantifiers Needed to Define Boolean Functions* (`arXiv:2407.00688v3`, 2024; revised 2025), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All compiled definitions, observations, claims, lemmas, propositions, and theorems in Sections 1–5 and Appendices A–B are formalized under `namespace Papers.arxiv_2407_00688`. One literal wording discrepancy in Theorem B (`01intro.tex:38-39`) regarding family-uniformity of the additive constant is formally disproved and repaired; see [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *On the Number of Quantifiers Needed to Define Boolean Functions*
- **Author(s)**: Marco Carmosino, Ronald Fagin, Neil Immerman, Phokion Kolaitis, Jonathan Lenchner, Rik Sengupta
- **Copyright**: Marco Carmosino, Ronald Fagin, Neil Immerman, Phokion Kolaitis, Jonathan Lenchner, and Rik Sengupta
- **Source**: https://arxiv.org/abs/2407.00688v3 (`arXiv:2407.00688v3`, initially submitted July 2024, revised 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on canonical upstream carriers and results:

- **Mathlib** (`FirstOrder.Language`, `FirstOrder.Language.BoundedFormula`, `FirstOrder.Language.Sentence`, `Stirling.stirlingSeq'_antitone`, `Stirling.stirlingSeq_one`, `Real.logb`, `Real.exp_bound`, `Asymptotics.isLittleO_log_rpow_atTop`).
- **CSLib** (`Cslib.BitString`, `Cslib.BooleanFunction`, `Cslib.Logic.FO.quantifierRank`).

## Module Structure & Source Correspondence

| Module | Source section(s) | Main declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2407_00688/Defs.lean` | Section 2 | `quantifierCount`, `Quantifier`, `HasPrefix`, `PebbledStructure`, `MatchingPair`, `atomicDiagramFormula` |
| `Papers/arxiv_2407_00688/ParallelPlay.lean` | Sections 2–3 | `Separates`, `SpoilerWinsWithPattern`, `MSGameWins`, `spoilerWinsWithPattern_discard_*` (`obs:discard`), `spoilerWinsWithPattern_iff_exists_hasPrefix` (`lem:pattern`), `msGameWins_iff_exists_quantifierCount_le` (`thm:MSfundamental`), `parallelPlay` (`lem:parallelplay`), `generalizedParallelPlay` (`lem:genparallelplay`) |
| `Papers/arxiv_2407_00688/LinearOrderEF.lean` | Sections 2, 4 | `EFDuplicatorWins`, `ordLang`, `linearOrderBoard`, `minQR`, `minQN`, `minQNStarting`, `minQR_eq` / `minQR_eq_floor_logb` (`rosey-fact`) |
| `Papers/arxiv_2407_00688/LinearOrderPatterns.lean` | Section 4, Appendix A | `IsAlternating`, `altEndingAll`, `claim_simple` (`claim:simple`), `cmaPattern`, `qStarEx`, `qStarAll`, `qStar`, `qStar_vals` (`lem:q*-vals`), `qStar_induction_separate` (`claim:q*inductionseparate`), `qStar_powers_of_two` (`prop:q*-powers-of-two`) |
| `Papers/arxiv_2407_00688/LinearOrders.lean` | Section 4, Appendix A | `HasIntervalLen`, `cma_interval_win`, `cma_linearOrder_win` (`claim:splitrules`, `lem:cma-is-well-defined`), `irreducible_all_one` / `irreducible_ex_one` / `irreducible_all_two` / `irreducible_all_three_two` / `not_msl_ex_one_one` (`prop:irreduciblepatterns`), `minQR_le_minQN_le_succ` (`thm:q_vs_r`), `alternation_smaller_vs_larger` (`thm:alternation1`), `alternation_one_vs_all` (`thm:alternation2`) |
| `Papers/arxiv_2407_00688/StringDefs.lean` | Sections 2, 5 | `stringLang`, `stringStructure`, `stringBoard`, `DefinesBooleanFunction`, `forgetBit`, `string_trivial_upper`, `split_by_permutations` |
| `Papers/arxiv_2407_00688/Strings.lean` | Section 5, Appendix B | `stirling_lemma` (`lem:stirling`), `one_vs_one_upper` (`prop:one-vs-one-n`), `one_vs_all_upper` (`thm:one-vs-all-n`), `poly_many_vs_all_upper` (`thm:3+epsilon-upper`), `claim_realr` (`claim:realr`), `all_vs_all_upper` (`thm:all-vs-all upper bound`) |
| `Papers/arxiv_2407_00688/StringOneVsOneLower.lean` | Section 5 | `oneAt`, `efDuplicatorWins_oneAt_mid`, `one_vs_one_lower` (`prop:one-vs-one-n`) |
| `Papers/arxiv_2407_00688/StringAllVsAllLower.lean` | Section 5, Appendix B | `all_vs_all_lower` (`prop:all-vs-all lower bound`) |
| `Papers/arxiv_2407_00688/Main.lean` | Section 1 | `IsSparseFamily`, `theoremA_upper`, `theoremA_lower` (`thm-A`), `theoremB_uniform_constant_false`, `theoremB_upper`, `theoremB_lower` (`thm-B`), `nonvacuity_witness` |

## Formalization Notes

### Clarified Dependence of the Additive Constant in Theorem B (`01intro.tex:38-39`, `arXiv:2407.00688v3`)

In Section 1 (`01intro.tex:38-39`), Theorem B states:

> Given an arbitrary $\varepsilon > 0$, and a sparse family, $\{f_n\}_{n=1}^\infty$, of Boolean functions on $n$-bit strings, each function $f_n$ can be defined by a FO sentence having $(1 + \varepsilon)\log(n) + O_\varepsilon(1)$ quantifiers, where the $O_\varepsilon(1)$ additive term depends only on $\varepsilon$ and not $n$ or the choice of sparse family.

While the additive constant is independent of $n$, it cannot in general be chosen independently of the polynomial sparsity bound of the family $\{f_n\}_{n=1}^\infty$. Given any $\varepsilon > 0$ and any fixed constant $C \in \mathbb{R}$, pick an input length $n_0$ large enough that $(1 + \varepsilon)\log_2 n_0 + C < n_0 / \log_2 n_0$ and take a hard Boolean function $g$ on $n_0$-bit strings from Theorem A (`theoremA_lower`) requiring at least $n_0 / \log_2 n_0$ quantifiers. Defining $f_{n_0} = g$ and letting $f_n$ accept the $n$ weight-$1$ strings for every $n \neq n_0$ produces a linearly sparse family ($|f_n^{-1}(1)| \le 2^{n_0} \cdot n$ for all $n \ge 1$, with $|f_n^{-1}(1)| = n \to \infty$) whose $n_0$-th function cannot be defined with $(1 + \varepsilon)\log_2 n_0 + C$ quantifiers.

This is formalized under standard Lean axioms by two companion results in `Papers/arxiv_2407_00688/Main.lean`:

- `Papers.arxiv_2407_00688.theoremB_uniform_constant_false`: formalizes the counterexample above for every $\varepsilon > 0$ and every family-independent constant $C \in \mathbb{R}$.
- `Papers.arxiv_2407_00688.theoremB_upper`: proves the repaired upper bound, where for every $\varepsilon > 0$ and every sparse family $F$ (with $|F_n^{-1}(1)| \le c \cdot n^k$), there exists $C \in \mathbb{R}$ depending on $\varepsilon$ and the sparsity parameters $(c, k)$ (independent of $n$) such that every $F_n$ is definable with at most $(1 + \varepsilon)\log_2 n + C$ quantifiers. This matches the proof given in Section 5 (`thm:3+epsilon-upper`).
