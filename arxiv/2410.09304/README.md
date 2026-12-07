# The Locating Rainbow Connection Number of the Edge Corona of a Graph with a Complete Graph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ariestha Widyastuty Bustan, A. N. M. Salman, and Pritta Etriana Putri**,
*The Locating Rainbow Connection Number of the Edge Corona of a Graph with a Complete Graph*
(`arXiv:2410.09304v1`).

## Formalization Notes

Formalized source: Ariestha Widyastuty Bustan, A. N. M. Salman, and Pritta Etriana Putri,
*The Locating Rainbow Connection Number of the Edge Corona of a Graph with a Complete Graph*,
`arXiv:2410.09304v1` (`advance.tex`).

None.

## Source & Attribution

- **Title**: *The Locating Rainbow Connection Number of the Edge Corona of a Graph with a Complete Graph*
- **Author(s)**: Ariestha Widyastuty Bustan, A. N. M Salman, Pritta Etriana Putri
- **Copyright**: Copyright © 2024 Ariestha Widyastuty Bustan, A. N. M Salman, Pritta Etriana Putri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09304 (`arXiv:2410.09304v1`, formalized version `arXiv:2410.09304v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, equations, lemmas, and theorems in `advance.tex`
(`arXiv:2410.09304v1`) are formalized in `namespace Papers.arxiv_2410_09304` on `SimpleGraph`
(`completeGraph`, `pathGraph`, `cycleGraph`, `IsTree`, `IsCutVertex`) and proved under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms
or conditional conjecture hypotheses.

Following the paper's standing graph-theoretic conventions (Section 1), graphs with finite locating
or rainbow vertex connection numbers are modeled on finite simple undirected graphs (`SimpleGraph V`
with `[Finite V]` / `[Fintype V]` and `G.Connected` where connectedness is used), and the two
equidistant cliques in Lemma 5 are distinct vertex subsets (`A ≠ B`).

## Module & Result Map

| Module | Compiled Source (`advance.tex`) | Main Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2410_09304/Defs.lean` | Section 1 definitions, Eq. (1), Lemma 1, Lemma 2, Theorem 3, Section 2 edge corona, Lemma 5 | `IsRainbowVertexWalk`, `IsRainbowVertexColoring`, `rvc`, `colorEDist`, `rainbowCode`, `IsLocatingRainbowColoring`, `rvcl`, `rvc_le_rvcl`, `card_cutVertices_le_rvc`, `ne_color_of_dist_eq`, `rvcl_eq_card_iff_nonempty_iso_completeGraph`, `le_rvcl_of_clique_equidistant`, `edgeCorona` |
| `Papers/arxiv_2410_09304/BoundsAndTrees.lean` | Section 2.1 Theorem 4, Eq. (2), Lemma 6, Theorem 7; Section 2.2 Theorem 8, Lemma 9 | `rvc_le_rvc_edgeCorona`, `rvc_le_rvcl_edgeCorona`, `le_rvcl_edgeCorona_completeGraph`, `rvcl_edgeCorona_completeGraph_bounds`, `rvc_edgeCorona_isTree`, `rvcl_edgeCorona_isTree_completeGraph_bounds` |
| `Papers/arxiv_2410_09304/Paths.lean` | Section 2.2 Theorem 10 | `rvc_pathGraph`, `rvcl_edgeCorona_pathGraph_three_completeGraph`, `rvcl_edgeCorona_pathGraph_completeGraph`, `rvcl_edgeCorona_pathGraph_completeGraphFin` |
| `Papers/arxiv_2410_09304/Cycles.lean` | Section 2.3 Theorem 11 & Theorem 12 lower bounds | `rvc_edgeCorona_cycleGraph`, `rvc_edgeCorona_cycleGraphFin`, `le_rvcl_edgeCorona_cycleGraph_regime1`, `le_rvcl_edgeCorona_cycleGraph_of_add_one_lt`, `le_rvcl_edgeCorona_cycleGraph_regime3` |
| `Papers/arxiv_2410_09304/CyclesRegimes.lean` | Section 2.3 Theorem 12 upper bounds (Regimes 1 & 2, boundary cases) | `injective_rainbowCode_of_flareSets`, `rvcl_edgeCorona_cycleGraph_le_regime1`, `rvcl_cycleGraph_seven_two_le`, `rvcl_cycleGraph_eight_two_le`, `rvcl_edgeCorona_cycleGraph_le_regime2` |
| `Papers/arxiv_2410_09304/CyclesLocating.lean` | Section 2.3 Theorem 12 (all three regimes) | `rvcl_edgeCorona_cycleGraph_completeGraph`, `rvcl_edgeCorona_cycleGraphFin` |
| `Papers/arxiv_2410_09304/CompleteEdgeCorona.lean` | Section 2.4 Theorem 13 & Theorem 14 | `rvc_edgeCorona_completeGraph`, `rvc_edgeCorona_completeGraphFin`, `rvcl_edgeCorona_completeGraph_completeGraph`, `rvcl_edgeCorona_completeGraphFin` |
