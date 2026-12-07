# The Pinnacle Sets of a Graph (`arXiv:2406.19562v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Pinnacle Sets of a Graph* by Chassidy Bozeman, Christine Cheng, Pamela E. Harris, Stephen Lasinis, and Shanise Walker (`arXiv:2406.19562v1`, submitted `2024-06-27`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2406_19562`.

## Formalization Notes

The notes below record compiled statement discrepancies encountered while formalizing *The Pinnacle Sets of a Graph* by Chassidy Bozeman, Christine Cheng, Pamela E. Harris, Stephen Lasinis, and Shanise Walker (`arXiv:2406.19562v1`, submitted `2024-06-27`, `mainarxiv.tex`) under standard Lean axioms.

### 1. Star Graph Boundary Case `n = 1` (Section 3.3, Corollary `lem:pinnacles of stars`)

- **Source location**: `mainarxiv.tex` (`arXiv:2406.19562v1`), Section 3.3 ("Stars"), Corollary , lines 554–556:
  > Let $n \geq 1$. For the star graph $K_{1, n-1}$ on $n$ vertices, $\mathrm{Pin}(K_{1, n-1}) = \{[k, n] : 2 \leq k \leq n\}$ and $\mathrm{pin}(K_{1, n-1}) = n - 1$.
- **Note**: Corollary `lem:pinnacles of stars` is deduced by specializing Lemma `lem:kmn` ($K_{m,n}$ with $m \geq n \geq 1$), which requires both partite sets to be nonempty. When $n = 1$, the partite set of size $n - 1$ is empty, so $K_{1, 0}$ is the single-vertex graph on $1$ vertex. Under its unique vertex labeling $\lambda : V \to \{1\}$, the sole vertex has no neighbors and is therefore a pinnacle with label $1$, giving
  $$\mathrm{Pin}(K_{1, 0}) = \{\{1\}\} \quad \text{and} \quad \mathrm{pin}(K_{1, 0}) = 1,$$
  whereas for $n = 1$ the formula $\{[k, n] : 2 \leq k \leq n\}$ evaluates to $\emptyset$ and $n - 1$ evaluates to $0$. (Section 1 explicitly permits graphs on $n \geq 1$ vertices with empty edge set, and Lemma `lem:kn` on line 520 gives $\mathrm{Pin}(K_1) = \{\{1\}\}$ and $\mathrm{pin}(K_1) = 1$ on the isomorphic $1$-vertex graph.)
- **Formalized counterexample (`Papers/arxiv_2406_19562/FamiliesCycles.lean`)**:
  - `Papers.arxiv_2406_19562.starGraph_one_erratum_counterexample`: proves on `SimpleGraph.starGraph (0 : Fin 1)` that `pinnacleSets (SimpleGraph.starGraph (0 : Fin 1)) = {{1}} ≠ (Finset.Icc 2 1).image (fun k ↦ Finset.Icc k 1)` and `pinn (SimpleGraph.starGraph (0 : Fin 1)) = 1 ≠ 1 - 1`.
  - `Papers.arxiv_2406_19562.completeBipartiteGraph_one_zero_erratum_counterexample`: proves the same discrepancy on `completeBipartiteGraph (Fin 1) (Fin 0)`.
- **Formalized repair (`Papers/arxiv_2406_19562/FamiliesCycles.lean`)**:
  - With the sharp hypothesis `2 ≤ n` (so that $n - 1 \geq 1$ and Lemma `lem:kmn` applies), the statement holds as written and is proved on both `completeBipartiteGraph (Fin 1) (Fin (n - 1))` and `SimpleGraph.starGraph` in `isPinnacleSet_completeBipartiteGraph_one_iff`, `pinnacleSets_completeBipartiteGraph_one`, `pinn_completeBipartiteGraph_one`, `isPinnacleSet_starGraph_iff`, `pinnacleSets_starGraph`, and `pinn_starGraph`.

## Source & Attribution

- **Title**: *The Pinnacle Sets of a Graph*
- **Author(s)**: Chassidy Bozeman, Christine Cheng, Pamela E. Harris, Stephen Lasinis, Shanise Walker
- **Copyright**: Copyright © 2024 Chassidy Bozeman, Christine Cheng, Pamela E. Harris, Stephen Lasinis, Shanise Walker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.19562 (`arXiv:2406.19562v1`, version `arXiv:2406.19562v1`, submitted `2024-06-27`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled definitions, examples, figures, tables, propositions, lemmas, theorems, and corollaries across Sections 1–6 of `mainarxiv.tex` (`arXiv:2406.19562v1`).
- **Formalization notes**: One boundary-case discrepancy in Section 3.3, Corollary `lem:pinnacles of stars` at `n = 1` (`K_{1,0}`) is documented in `## Formalization Notes`, accompanied by compiling counterexamples (`starGraph_one_erratum_counterexample`, `completeBipartiteGraph_one_zero_erratum_counterexample`) and sharp `2 ≤ n` amended statements (`isPinnacleSet_starGraph_iff`, `pinnacleSets_starGraph`, `pinn_starGraph`).

## Canonical Carriers

- Finite simple graphs, trees, acyclic graphs, connected components, subgraphs, edge deletions, paths, cycles, stars, and complete bipartite graphs: Mathlib's `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.IsAcyclic`, `SimpleGraph.IsIndepSet`, `SimpleGraph.Connected`, `SimpleGraph.ConnectedComponent`, `SimpleGraph.Subgraph`, `SimpleGraph.deleteEdges`, `SimpleGraph.cycleGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.starGraph`, and `completeBipartiteGraph`, together with `TauCeti.Combinatorics.SimpleGraph.Acyclic`, `TauCeti.Combinatorics.SimpleGraph.CycleGraph`, `PaperLib.Combinatorics.SimpleGraph.RootedTree`, and `PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic` (`SimpleGraph.generalizedPetersenGraph 5 2` for the Petersen graph).
- Polynomial-time reductions and $\mathrm{NP}$-completeness: `PaperLib.Computability.Complexity.IndependentSet` (`Computability.IndependentSetInstance`, `encodeIndependentSet`, `independentSetLanguage`, `InNP`, `IsNPHard`, `IsNPComplete`, `PolyTimeManyOneReducible`, `ComputableInPolyTime`).
- Permutation pinnacle sets and positive compositions: `PaperLib.Combinatorics.PinnacleSet.TypeA` (`Combinatorics.apsIcc`) and `PaperLib.Combinatorics.Enumerative.WeakComposition` (`Combinatorics.posCompositionsOfLength`), paired with `Nat.multinomial`.
- Poset and lattice structures: Mathlib's `PartialOrder`, `SemilatticeSup`, `DistribLattice`, `IsLeast`, `IsGreatest`, and `IsMin`.

## Module Map

| Module | Sections | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2406_19562/Defs.lean` | §1, §2, §4.2 | `VertexLabeling`, `labelVal`, `IsPinnacle`, `pinnacleSet`, `IsPinnacleSet`, `pinnacleSets`, `pinn`, `pinnK`, `topPinnacleSet`, `observe1` (`card_mem_pinnacleSet`, `isIndepSet_preimagePinnacleSet`), `IsBasicLabeling` (`exists_isBasicLabeling`, `pinnacleSet_of_isBasicLabeling`), `OrderedTreePartition`. |
| `Papers/arxiv_2406_19562/Basic.lean` | §1, §2, §6 | Introductory 5-vertex example (`exampleFig1Graph`), acyclic/tree realization of pinnacle sets (`construct_graph_from_pinnacleSet`), Petersen basic labeling (`isBasicLabeling_fig3`), characterization theorems (`bigthm1_tfae`, `bigthmcor_tfae`, `bigthmcor2`), and single-edge deletion bounds (`pinnacleSet_deleteEdges_card_bounds`, `exists_isPinnacleSet_deleteEdges_edgeSet_card_bounds`). |
| `Papers/arxiv_2406_19562/Connectivity.lean` | §2.1 | Polynomial-time BFS reachability (`computableInPolyTime_bfsReach`), graph connectivity in $\mathrm{P}$ (`inP_connectedFinGraph`), and $\mathrm{NP}$-completeness of Connected Independent Set (`connectedIndependentSetLanguage_isNPComplete`, `prop:IS`). |
| `Papers/arxiv_2406_19562/Complexity.lean` | §2.1 | $\mathrm{NP}$-completeness of `PinnacleSetSize` (`pinnacleSetSizeLanguage_isNPComplete`, `pinnacleSetSize_subtype_isNPComplete`) and `PinnacleSetExistence` (`pinnacleSetExistenceLanguage_isNPComplete`, `thm:complexity`). |
| `Papers/arxiv_2406_19562/FamiliesCycles.lean` | §3.1–3.4 | Pinnacle sets and counts for `K_n` (`pinnacleSets_top`, `pinn_top`), `K_{m,n}` (`pinnacleSets_completeBipartiteGraph`, `pinn_completeBipartiteGraph`), stars (`starGraph_one_erratum_counterexample`, `pinnacleSets_starGraph`, `pinn_starGraph`), the gapping lemma (`gapping_lemma`), and `C_n` (`isPinnacleSet_cycleGraph_iff_gapCount`, `isPinnacleSet_cycleGraph_iff`). |
| `Papers/arxiv_2406_19562/Families.lean` | §3.5 | Path graphs `P_n` (`isPinnacleSet_pathGraph_iff_gapCount`, `isPinnacleSet_pathGraph_iff`), comparison with permutation pinnacle sets (`Combinatorics.apsIcc`), and verification of Tables 1–2. |
| `Papers/arxiv_2406_19562/Transformations.lean` | §4.1–4.2 | Upward label switches (`nextpinnacleset`, `bigthm2`, Petersen chain `lamFig5a`–`lamFig5f`), downward label switches (`downpinnacleset`), and ordered tree partition transformations (`otp1`, `otp2`, `bigthm3`). |
| `Papers/arxiv_2406_19562/Poset.lean` | §5.1–5.2 | Coordinatewise poset `PinnaclePoset G k`, greatest element (`top1`), join semilattice (`bigthm4`), distributive lattice under a minimum (`cor4_distribLattice`), cycle/path bottom elements, two-bottom counterexample (`fig9Graph`), BFS ordered tree partitions (`otp3`), and minimum pinnacle sets (`bottomthm1`, `bottomthm2`, `fig11Graph`). |
| `Papers/arxiv_2406_19562/Counting.lean` | §5.3 | Nested interval summation (`pinnK_eq_nestedIntervalSum_of_isLeast`, `pinnK_eq_nestedIntervalSum_card_of_isLeast`, `thm:count pinnacle sets`) and Catalan-triangle counting formulas (`pinnK_cycleGraph`, `pinn_cycleGraph`, `pinnK_pathGraph`, `pinn_pathGraph`). |
| `Papers/arxiv_2406_19562/CycleLabelings.lean` | §6 | Enumeration of vertex labelings of `C_n` realizing `[n - k + 1, n]` (`card_labelings_cycleGraph_topPinnacleSet`) and small-parameter checks. |
| `Papers/arxiv_2406_19562.lean` | All | Top-level umbrella module re-exporting all modules above. |
