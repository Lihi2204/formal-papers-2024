# Complete Bipartite Graph Immersions in Graphs with Independence Number Two

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A simple proof of the existence of complete bipartite graph immersion in graphs with independence number two*
- **Author(s)**: Rong Chen, Zijian Deng
- **Copyright**: Copyright © 2024 Rong Chen, Zijian Deng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.04522 (`arXiv:2412.04522v1`); arXiv math.CO (2024), submitted 2024-12-05 (exact `vN` revision tag is not recorded in the staged local metadata)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This Lean 4 formalization covers the mathematical definitions, conjectures, preliminary equivalences, minimal-counterexample analysis, main complete bipartite immersion theorem, and chromatic corollary from `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`, no custom axioms, and no megatheorem axioms.

- **General reusable infrastructure** (immersion definitions, clique immersions, open-conjecture predicates `WoodallSeymourConjecture`, `LescureMeynielProblem`, `AbuKhzamLangstonConjecture`, `VergaraChiConjecture`, `VergaraNConjecture`, `SplitBicliqueImmersionConjecture`, Quiroz's $C_4$-free theorem `SimpleGraph.hasCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four`, Gallai critical-complement lifting, and the $\ell = 1$ split-biclique result, plus canonical graph families `SimpleGraph.doubleStar`, `SimpleGraph.wheelGraph`, and `SimpleGraph.join`) lives in the leaf modules `PaperLib.Combinatorics.GraphImmersion.Basic`, `PaperLib.Combinatorics.GraphImmersion.Clique`, `PaperLib.Combinatorics.GraphImmersion.Conjectures`, `PaperLib.Combinatorics.GraphImmersion.FourCycleFree`, `PaperLib.Combinatorics.GraphImmersion.Biclique`, `PaperLib.Combinatorics.Domination.Basic`, `PaperLib.Combinatorics.SimpleGraph.VertexCritical`, `PaperLib.Combinatorics.Caterpillar.Basic`, `PaperLib.Combinatorics.FailedZeroForcing.Products`, and `PaperLib.Combinatorics.StructuralDecomposition.Modular`.
- **Note on the chromatic corollary**: `hasImmersion_completeBipartiteGraph_chromaticNumber_of_indepNum_eq_two` generalizes the hypothesis `1 ≤ ℓ` to all natural numbers `ℓ < χ(G)` (the `ℓ = 0` case holds trivially by vertex injection).
- **Formalization notes**: None (`## Formalization Notes`).

## Modules

- [`Papers/arxiv_2412_04522.lean`](Papers/arxiv_2412_04522/) — Umbrella module re-exporting all three paper modules.
- [`Preliminaries.lean`](Papers/arxiv_2412_04522/Preliminaries.lean) — Section 1: edge-lift immersion equivalence (Abu-Khzam–Langston), topological-minor implication, minor vs immersion order incomparability (`SimpleGraph.doubleStar 2 2` and `SimpleGraph.completeEquipartiteGraph 3 2`), Vergara conjecture equivalence for $\alpha \le 2$, and the $\ell = 1$ edge-lift split-biclique verification.
- [`AlphaCritical.lean`](Papers/arxiv_2412_04522/AlphaCritical.lean) — Section 2 (Part I): $\alpha$-criticality and spanning $\alpha$-critical reduction, vertex-minimal counterexample parity ($n \ge 4\ell - 1$ odd), common-neighbor bound ($|N(u) \cap N(v)| \le \ell - 2$ and $\ell \ge 2$), non-adjacent pair partition, non-emptiness of $X''_a, Y''_a$, and partition cardinality bounds.
- [`BicliqueImmersion.lean`](Papers/arxiv_2412_04522/BicliqueImmersion.lean) — Section 2 (Part II): common-neighborhood clique property, $C_4$-freeness of minimal counterexamples, main complete bipartite immersion theorem (both path-system `HasImmersion` and edge-lift `IsEdgeLiftImmersion` forms), chromatic Woodall–Seymour immersion corollary, and concrete non-vacuity and sharpness witnesses ($C_4 \vee K_5$ and $K_4$).

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration | Module |
|:--- |:--- |:--- |
| Conjecture 1.1 | `SimpleGraph.WoodallSeymourConjecture` | `PaperLib.Combinatorics.GraphImmersion.Biclique` |
| Edge-lift immersion equivalence (Abu-Khzam–Langston) | `IsEdgeLiftImmersion`, `isEdgeLiftImmersion_iff_hasImmersion` | `Preliminaries.lean` |
| Topological minor $\Rightarrow$ immersion | `isTopologicalMinor_imp_hasImmersion` | `Preliminaries.lean` |
| Minor vs immersion incomparability | `minor_and_immersion_incomparable` | `Preliminaries.lean` |
| Conjecture 1.2 | `SimpleGraph.AbuKhzamLangstonConjecture`, `SimpleGraph.LescureMeynielProblem` | `PaperLib.Combinatorics.GraphImmersion.Conjectures` |
| Conjecture 1.3 & Vergara equivalence | `SimpleGraph.VergaraNConjecture`, `conjecture1_3_le_two_iff_vergaraNConjecture`, `vergara_chi_le_two_iff_n_le_two` | `PaperLib.Combinatorics.GraphImmersion.{Conjectures,Biclique}` / `Preliminaries.lean` |
| Theorem 1.5 (`\label{lem1}`, Quiroz) | `SimpleGraph.hasCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four` | `PaperLib.Combinatorics.GraphImmersion.FourCycleFree` |
| Split-biclique conjecture & $\ell = 1$ | `SimpleGraph.SplitBicliqueImmersionConjecture`, `isEdgeLiftImmersion_splitBiclique_one_sub_one` | `PaperLib.Combinatorics.GraphImmersion.Biclique` / `Preliminaries.lean` |
| $\alpha$-criticality & spanning reduction | `IsAlphaCritical`, `exists_spanning_isAlphaCritical_le`, `IsAlphaCritical.exists_antiComplete_of_adj` | `AlphaCritical.lean` |
| Claim 2.1 | `odd_order_of_isMinBicliqueCounterexample` | `AlphaCritical.lean` |
| Claim 2.2 | `two_le_ell_of_isMinBicliqueCounterexample`, `ncard_commonNeighbor_le_of_not_adj` | `AlphaCritical.lean` |
| Claim 2.3 | `nonNeighbors_nonempty_of_mem_commonNeighbors` | `AlphaCritical.lean` |
| Claim 2.4 | `ncard_neighborPartition_bounds`, `ncard_nonNeighbors_sub_bounds` | `AlphaCritical.lean` |
| Claim 2.5 | `isClique_commonNeighbors_of_isMinBicliqueCounterexample` | `BicliqueImmersion.lean` |
| $C_4$-freeness of minimal counterexample | `not_hasInducedCycle_four_of_isMinBicliqueCounterexample` | `BicliqueImmersion.lean` |
| Theorem 1.4 | `hasImmersion_completeBipartiteGraph_of_indepNum_eq_two`, `isEdgeLiftImmersion_completeBipartiteGraph_of_indepNum_eq_two`, `hasImmersion_completeBipartiteGraph_of_indepNum_le_two` | `BicliqueImmersion.lean` |
| Chromatic Woodall–Seymour corollary | `hasImmersion_completeBipartiteGraph_chromaticNumber_of_indepNum_eq_two`, `isEdgeLiftImmersion_completeBipartiteGraph_chromaticNumber_of_indepNum_eq_two` | `BicliqueImmersion.lean` |
