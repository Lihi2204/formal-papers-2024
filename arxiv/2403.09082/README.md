# Formalization of `arXiv:2403.09082v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ruonan Li, Ruhui Lu, Xueli Su, and Shenggui Zhang, *"The absence of monochromatic triangle implies various properly colored spanning trees"* (`arXiv:2403.09082v3`).

## Formalization Notes

This section records verified mathematical discrepancies in the compiled text of `main-submit.tex` (`arXiv:2403.09082v3`) observed during formalization.

### 1. Missing `k ≥ 1` hypothesis in Theorem 1

- **Location**: `main-submit.tex`, lines 90–92 (Theorem 1, `arXiv:2403.09082v3`).
- **Original statement**: *"Let $T_0$ be a tree of $k$ edges and let $G$ be a mono-$C_3$-free edge-colored $K_n$ with $n \ge (k+2)!$. Then there exists a tree $T \in \mathcal{T}(n, T_0)$ such that $G$ contains a PC copy of $T$."*
- **Issue**: The statement omits the condition $k \ge 1$ (which is explicitly required in Lemma 8, `main-submit.tex:394–396`, used in its proof). When $k = 0$, $T_0 \cong K_1$ has zero edges, so its only subdivision is $K_1$ itself (a $1$-vertex tree). Hence $\mathcal{T}(n, K_1) = \emptyset$ for every $n \ge (0 + 2)! = 2$, even though the monochromatically colored $K_2$ is mono-$C_3$-free.
- **Formalized counterexample**: `Papers.arxiv_2403_09082.thm_subdivision_of_tree_zero_counterexample` and `Papers.arxiv_2403_09082.not_thm_subdivision_of_tree_zero` in `Papers/arxiv_2403_09082/RamseyAndTrees.lean` (proved under standard Lean axioms).
- **Formalization**: Requiring $k \ge 1$ restores the theorem verbatim; proved in `Papers.arxiv_2403_09082.thm_subdivision_of_tree` and `Papers.arxiv_2403_09082.thm_subdivision_of_tree_copy` in `Papers/arxiv_2403_09082/RamseyAndTrees.lean`. All downstream results in the paper remain unaffected.

## Source & Attribution

- **Title**: *The absence of monochromatic triangle implies various properly colored spanning trees*
- **Author(s)**: Ruonan Li, Ruhui Lu, Xueli Su, Shenggui Zhang
- **Copyright**: Copyright © 2024 Ruonan Li, Ruhui Lu, Xueli Su, Shenggui Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09082 (`arXiv:2403.09082v3`); DOI: https://doi.org/10.1016/j.disc.2026.115131; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled definitions, lemmas, propositions, claims, theorems, and the Section 5 transitive-tournament coloring example from `main-submit.tex` (`arXiv:2403.09082v3`) are formalized in `namespace Papers.arxiv_2403_09082` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Boundary condition note (`## Formalization Notes`)**: In Theorem 1 (`main-submit.tex:90-92`), the hypothesis `1 ≤ k` is tacitly omitted in the theorem statement (while assumed in its prerequisite Lemma 8, `main-submit.tex:394-396`). At `k = 0` (`T₀ = K₁`), no tree on `n ≥ (0 + 2)! = 2` vertices is a subdivision of `K₁`. Both the `k = 0` counterexample (`thm_subdivision_of_tree_zero_counterexample`, `not_thm_subdivision_of_tree_zero`) and the sharp `1 ≤ k` theorem (`thm_subdivision_of_tree`, `thm_subdivision_of_tree_copy`) are formalized; see `## Formalization Notes`.
- **Open conjecture & conclusion**: Conjecture 1 (updated in `v3` to state existence of `f(T₀)` for each fixed tree `T₀`) is formalized as the named proposition `SpanningTreeSubdivisionConjecture` (and verified whenever `T₀.edgeSet.ncard ≤ 1` in `spanningTreeSubdivisionConjecture_of_edgeSet_ncard_le_one` and uniformly for `k ≤ 1` in `spanningTreeSubdivisionConjecture_le_one`). The open question in Section 5 is discussion prose with no claimed proof.

## Module Map

| Module | Paper Section | Key Declarations (`Papers.arxiv_2403_09082.*`) |
| --- | --- | --- |
| `Papers/arxiv_2403_09082/Defs.lean` | §1–§3 Definitions | `IsMonoTriangleFree`, `minColorDegree`, `monoColorDegree`, `maxMonoDegree`, `colorSetBetween`, `CopyIsProperlyColored`, `HasProperlyColoredCopy`, `IsSubdivisionOf`, `SpanningTreeSubdivisionConjecture`, `SpiderGraph`, `constraintRamseyStarTriangle`, `IsCenterEdge`, `IsPCPathList`, `NiceShovel`, `NiceShortBowtie`, `NiceLongBowtie`, `IsNiceBowtieAt`, `IsNiceOctopus`, `IsMonoC3FreeTournament`, `DirectedTreeStar` |
| `Papers/arxiv_2403_09082/ExtensibleStructures.lean` | §2 (Lemmas 1–4) | `lem_pcp`, `lem_pcp_at_zero`, `lem_star`, `lem_star_on_finset`, `IsMonoTriangleFree.exists_centerEdge`, `lem_spanning_nice_shovel`, `lem_spanning_nice_shovel_on_finset`, `lem_merge_triangle_set_le_two`, `lem_merge_triangle_nice_shovel` |
| `Papers/arxiv_2403_09082/MonoC3Tournament.lean` | §3 Part 1 (Lemmas 5–7) | `lem_d_cycle`, `exists_scc_decomposition_monoC3Free`, `lem_d_cycle_plus_a`, `lem_d_cycle_plus_b`, `lem_d_cycle_plus_c`, `lem_d_cycle_plus_d`, `lem_d_cycle_plus`, `lem_d_path` |
| `Papers/arxiv_2403_09082/DirectedSpider.lean` | §3 Part 2 (Claims 1–3, Theorem 3) | `claim_d_2`, `claim_merge`, `claim_two_cases`, `thm_d_spider` |
| `Papers/arxiv_2403_09082/RamseyAndTrees.lean` | §1 & §4 Part 1 (Proposition 1, Lemma 8, Theorem 1) | `exists_rainbow_star_of_monoTriangleFree`, `prop_gr`, `exists_rainbow_star_of_constraintRamsey_lt`, `lem_all_pc_tree`, `thm_subdivision_of_tree`, `thm_subdivision_of_tree_copy`, `thm_subdivision_of_tree_zero_counterexample`, `not_thm_subdivision_of_tree_zero`, `spanningTreeSubdivisionConjecture_le_one`, `spanningTreeSubdivisionConjecture_of_edgeSet_ncard_le_one` |
| `Papers/arxiv_2403_09082/SpiderCases.lean` | §4 Part 2 (Claims A–C, Theorem 2 Case 1) | `hasProperlyColoredCopy_spiderGraph_of_legs`, `claim_octopus`, `claim_color_once`, `claim_degenerate`, `exists_maximal_disjoint_bowties`, `thm_k_spider_case1`, `directedTreeStar_to_niceOctopus` |
| `Papers/arxiv_2403_09082/SpiderTheorem.lean` | §1, §4 Part 2 & §5 (Theorem 2, §5 example, witnesses) | `thm_k_spider_case2`, `thm_k_spider`, `transitiveTournamentColoring`, `transitiveTournamentColoring_isMonoTriangleFree`, `transitiveTournamentColoring_hasProperlyColoredCopy_tree`, `witness_niceShortBowtie`, `witness_niceLongBowtie`, `witness_isNiceOctopus`, `witness_thm_subdivision_of_tree`, `witness_thm_d_spider`, `witness_thm_k_spider` |
| `Papers/arxiv_2403_09082.lean` | Umbrella | Re-exports all seven modules above |

## Paper-to-Lean Result Correspondence

| Paper Reference (`main-submit.tex`, `arXiv:2403.09082v3`) | Lean Declaration (`Papers.arxiv_2403_09082.*`) |
| --- | --- |
| Theorem 1 (lines 90–92, 403–407) | `thm_subdivision_of_tree`, `thm_subdivision_of_tree_copy` (with `1 ≤ k`; `k = 0` counterexample in `thm_subdivision_of_tree_zero_counterexample`, `not_thm_subdivision_of_tree_zero`) |
| Conjecture 1 (lines 95–97) | `SpanningTreeSubdivisionConjecture` (`k ≤ 1` proved in `spanningTreeSubdivisionConjecture_le_one` and `spanningTreeSubdivisionConjecture_of_edgeSet_ncard_le_one`) |
| Theorem 2 (lines 100–103, 410–457) | `thm_k_spider` (via `thm_k_spider_case1`, `thm_k_spider_case2`) |
| Lemma 1 (lines 168–170) | `lem_pcp`, `lem_pcp_at_zero` |
| Lemma 2 (lines 174–176) | `lem_star`, `lem_star_on_finset` |
| Lemma 3 (lines 181–183) | `lem_spanning_nice_shovel`, `lem_spanning_nice_shovel_on_finset` |
| Lemma 4 (lines 217–219) | `lem_merge_triangle_set_le_two`, `lem_merge_triangle_nice_shovel` |
| Lemma 5 (lines 244–246) | `lem_d_cycle` |
| Lemma 6 (lines 247–254) | `lem_d_cycle_plus` (`lem_d_cycle_plus_a`–`d`) |
| Lemma 7 (lines 259–261) | `lem_d_path` |
| Theorem 3 (lines 277–279) | `thm_d_spider` (via `claim_d_2`, `claim_merge`, `claim_two_cases`) |
| Proposition 1 (lines 384–386) | `prop_gr` |
| Lemma 8 (lines 394–396) | `lem_all_pc_tree` |
| Claims A, B, C in §4 (lines 430–454) | `claim_octopus`, `claim_color_once`, `claim_degenerate` |
| Section 5 transitive tournament example (line 461) | `transitiveTournamentColoring`, `transitiveTournamentColoring_isMonoTriangleFree`, `transitiveTournamentColoring_hasProperlyColoredCopy_tree` |
