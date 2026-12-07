# Counterexamples to Two Conjectures on Mean Color Numbers of Graphs (`arXiv:2405.01890`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wushuang Zhai and Yan Yang, *Counterexamples to two conjectures on mean
color numbers of graphs* (`arXiv:2405.01890`), proving the existence of an infinite family of
counterexamples to two 2003 conjectures of F. M. Dong on mean color numbers of finite simple graphs
and constructing Bartels–Welsh spanning-subgraph counterexamples of every chromatic number
$k \ge 4$.

## Source & Attribution

- **Title**: Counterexamples to Two Conjectures on Mean Color Numbers of Graphs
- **Authors**: Wushuang Zhai, Yan Yang
- **Copyright**: Copyright © 2026 Wushuang Zhai, Yan Yang (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2405.01890](https://arxiv.org/abs/2405.01890) (`arXiv:2405.01890v2`; published in *Journal of Graph Theory*, 2026-04-23, DOI [https://doi.org/10.1002/jgt.70050](https://doi.org/10.1002/jgt.70050))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This README, `## Formalization Notes`, `Papers/arxiv_2405_01890.lean`, and the files under `Papers/arxiv_2405_01890/` are an AI-generated Lean 4 formalization adapted from the source preprint (translating and formalizing definitions, constructions, statements, and proofs in Lean 4). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX scope**: Formalizes all compiled mathematical content in Sections 1 and 2 of `main.tex` (lines 1–275 up to `\end{document}`): equations (1)–(5), Theorem 1.1 (Bartels–Welsh), Conjectures 1.2–1.3 and trivial degree-$0/1$ cases, Lemmas 2.1–2.2, Construction 2.3, Theorem 2.4, Lemma 2.5, Theorem 2.6, Example 2.7, the concrete `11`-vertex counterexample, the infinite family of counterexamples, and Remark 2.8.

## Source-to-Lean Correspondence

| Source item | Description | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1, eqs. (1)–(2) | Falling-factorial expansion of $P(G, \lambda)$ and $\mu(G)$ | `Papers.arxiv_2405_01890.coloringCount_eq_sum_Icc_one`, `Papers.arxiv_2405_01890.meanColorNumber_eq_sum_Icc_one` |
| Theorem 1.1 | Bartels–Welsh formula $\mu(G) = n(1 - P(G, n-1)/P(G, n))$ | `SimpleGraph.meanColorNumber_eq_bartelsWelsh` |
| Conjecture 1.2 | Dong's vertex-isolation conjecture & degree-$0$ case | `Papers.arxiv_2405_01890.DongIsolationConjecture`, `Papers.arxiv_2405_01890.dongIsolationConjectureAt_of_neighborSet_empty` |
| Conjecture 1.3 | Dong's pendant-reduction conjecture & degree-$1$ case | `Papers.arxiv_2405_01890.DongPendantReductionConjecture`, `Papers.arxiv_2405_01890.dongPendantReductionConjectureAt_of_ncard_eq_one` |
| Section 2, eq. (3) & Lemmas 2.1–2.2 | Dong's invariant $\tau$, comparison criterion, and transitivity | `SimpleGraph.dongInvariant`, `SimpleGraph.meanColorNumber_lt_iff_dongInvariant_lt`, `SimpleGraph.dongInvariant_lt_of_lt` |
| Construction 2.3 | Two-vertex clique extension $G_1$ and explicit builder | `Papers.arxiv_2405_01890.IsCliqueTwoExtension`, `Papers.arxiv_2405_01890.cliqueTwoExtension`, `Papers.arxiv_2405_01890.exists_isCliqueTwoExtension` |
| Theorem 2.4, eqs. (4)–(5) | Chromatic polynomials and $\mu(G_1) < \mu((G_1 - v) \cup K_1)$ | `Papers.arxiv_2405_01890.IsCliqueTwoExtension.chromaticPoly_eq`, `Papers.arxiv_2405_01890.IsCliqueTwoExtension.chromaticPoly_isolate_eq`, `Papers.arxiv_2405_01890.meanColorNumber_lt_isolate_of_isCliqueTwoExtension` |
| Lemma 2.5 | Pendant-edge inequality $\tau((G - v) \cup K_1, G_3, n) < 0$ | `SimpleGraph.dongInvariant_sum_bot_sup_edge_neg`, `Papers.arxiv_2405_01890.dongInvariant_isolate_deleteAllButOne_lt_zero` |
| Theorem 2.6 | Counterexamples to Conjecture 1.2 refute Conjecture 1.3 | `Papers.arxiv_2405_01890.counterexample_dongIsolation_is_counterexample_dongPendantReduction` |
| Example 2.7 & Abstract | $(K_i + v) \vee (K_j + u)$, $11$-vertex witness, infinite family, disproofs | `Papers.arxiv_2405_01890.joinCliquePlusVertex`, `Papers.arxiv_2405_01890.IsCliqueTwoExtension.nonempty_iso_joinCliquePlusVertex`, `Papers.arxiv_2405_01890.joinCliquePlusVertex_eight_one_counterexample`, `Papers.arxiv_2405_01890.infinite_counterexamples_dongConjectures`, `Papers.arxiv_2405_01890.not_dongIsolationConjecture`, `Papers.arxiv_2405_01890.not_dongPendantReductionConjecture` |
| Remark 2.8 | Bartels–Welsh counterexamples with arbitrary $\chi(G_1) = k \ge 4$ | `Papers.arxiv_2405_01890.IsCliqueTwoExtension.dongInvariant_deleteEdge_eq`, `Papers.arxiv_2405_01890.meanColorNumber_lt_deleteEdge_of_isCliqueTwoExtension`, `Papers.arxiv_2405_01890.chromaticNumber_joinCliquePlusVertex`, `Papers.arxiv_2405_01890.exists_bartelsWelsh_counterexample_chromaticNumber_eq` |

## Modules

- [`PaperLib.Combinatorics.SimpleGraph.SimplicialChromatic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/SimplicialChromatic.lean): independent-set partitions, proper coloring counts, chromatic polynomials, deletion–contraction, and simplicial clique attachment.
- [`PaperLib.Combinatorics.SimpleGraph.MeanColorNumber`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/MeanColorNumber.lean): mean color numbers, Bartels–Welsh ratio theorem, Dong's comparison invariant $\tau$, transitivity, and pendant-edge comparison.
- [`Papers.arxiv_2405_01890.Defs`](Papers/arxiv_2405_01890/Defs.lean): Section 1 expansions, Dong's conjectures, degree-$0/1$ equality cases, and Construction 2.3 (`IsCliqueTwoExtension`, `cliqueTwoExtension`, `exists_isCliqueTwoExtension`).
- [`Papers.arxiv_2405_01890.CliqueExtension`](Papers/arxiv_2405_01890/CliqueExtension.lean): chromatic polynomials of $G_1 - uv$, $G_1 / uv$, $G_1$, and $(G_1 - v) \cup K_1$, Theorem 2.4, and Remark 2.8 edge-deletion formulas.
- [`Papers.arxiv_2405_01890.PendantReduction`](Papers/arxiv_2405_01890/PendantReduction.lean): Lemma 2.5 and Theorem 2.6 pendant-reduction transfer.
- [`Papers.arxiv_2405_01890.Counterexamples`](Papers/arxiv_2405_01890/Counterexamples.lean): Example 2.7, the concrete $11$-vertex witness, infinite family of counterexamples, disproofs of both Dong conjectures, and Remark 2.8.
- [`Papers.arxiv_2405_01890`](Papers/arxiv_2405_01890/): paper umbrella module.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2405_01890'
```
