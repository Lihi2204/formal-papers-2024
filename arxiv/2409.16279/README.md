# Formalization of `arXiv:2409.16279` (*On 1-Planar Graphs with Bounded Cop-Number*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On 1-Planar Graphs with Bounded Cop-Number*
- **Author(s)**: Prosenjit Bose, Jean-Lou De Carufel, Anil Maheshwari, Karthik Murali
- **Copyright**: Copyright © 2025 Prosenjit Bose, Jean-Lou De Carufel, Anil Maheshwari, Karthik Murali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16279 (`arXiv:2409.16279v1`); DOI: https://doi.org/10.1016/j.tcs.2025.115160; Theoretical Computer Science (Rank #230)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This directory formalizes Prosenjit Bose, Jean-Lou De Carufel, Anil Maheshwari, and Karthik Murali, *On 1-Planar Graphs with Bounded Cop-Number* (`arXiv:2409.16279`, `main.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or `megatheorem`s.

Every formalizable definition, observation, lemma, corollary, claim, proposition, and theorem from the compiled paper is formalized inside `namespace Papers.arxiv_2409_16279` on canonical `SimpleGraph`, `SimpleGraph.fastCopNumber`, `Digraph.IsCopWin`, `SimpleGraph.IsGoodDrawing`, `SimpleGraph.IsPlanarDrawing`, `TauCeti.IsJordanCurve`, `TauCeti.CurveSeparates`, and `TauCeti.IsThetaTriad` carriers:

- **Standing assumptions**: As standard in Cops-and-Robbers graph theory, vertex finiteness (`[Finite V]`) and graph connectivity (`G.Connected`) are included explicitly as hypotheses on the main cop-number bounds (`isCopWin_of_planarized_hasAllKiteEdges`, `thm_main`, `prop_gamma_add_21_cops`).
- **Open problem**: The concluding open problem in Section 5 (classifying for every `k > 0` which 1-planar graphs have cop-number at most `k` vs. more than `k`) is an open research question rather than a proved claim and is not stated as a theorem.

## Main Results

- **Main Theorem (`thm_main`)**: Every finite connected 1-planar graph admitting a 1-planar drawing without $\times$-crossings (`InGHat G`) has cop-number `G.fastCopNumber 1 ≤ 21`.
- **Bounded $\times$-Crossing Extension (`prop_gamma_add_21_cops`)**: Every finite connected 1-planar graph admitting a 1-planar drawing with at most $\gamma$ $\times$-crossings (`HasAtMostGammaXCrossings G γ`) has cop-number `G.fastCopNumber 1 ≤ γ + 21`.
- **Non-vacuity witnesses (`witness_thm_main_K4`, `witness_prop_gamma_add_21_cops_oneX`)**: Instantiates both main bounds jointly on connected 1-planar graphs with active transverse crossings (`K₄` and a 7-vertex 1-crossing graph).

## Module Map

- `Papers/arxiv_2409_16279.lean`: Public umbrella module importing all submodules below.
- `Papers/arxiv_2409_16279/Defs.lean`: Transverse crossings (`HasTransverseCrossingAt`), 1-planar drawings (`IsOnePlanarDrawing`, `IsOnePlanar`), $\times$-crossings (`IsXCrossing`, `xCrossingCount`), the class $\hat{\mathcal{G}}$ (`InGHat`), bounded $\times$-crossing drawings (`HasAtMostGammaXCrossings`), and the planarised 1-plane carrier (`PlanarizedOnePlane`).
- `Papers/arxiv_2409_16279/Planarisation.lean`: Construction of `planarizedOfDrawing` via `Path.subpath` and local transverse separation, together with concrete witnesses on `K₄` (`inGHat_completeGraph_fin4`, `hasAllKiteEdges_planarized_witnessK4`) and `witnessOneXGraph` (`hasAtMostGammaXCrossings_witnessOneXGraph`).
- `Papers/arxiv_2409_16279/Territory.lean`: Kite edges (`KiteEdge`), edge-induced subgraphs (`graphOfEdges`), cop and robber territories (`copTerritory`, `robberTerritory`), boundary adjacency (`HasNeighborInRobber`), interface update invariance (`interface_update`), and lifted walks (`liftWalk`, `shortcutLiftWalk`).
- `Papers/arxiv_2409_16279/ShortestPathGuard.lean`: Shortest-path retraction, 5-cop path-guarding window (`lemma_five_cops_guard_path_vertex`, `lemma_five_cops_guard_path_crossing`), multi-round team synchronization (`copCapturesFrom_sync_team`), and the pin-subgraph cop-number reduction (`fastCopNumber_le_add_of_pin_subgraph`).
- `Papers/arxiv_2409_16279/KiteShrink.lean`: Simultaneous crossing-ball shrinking and radial straightening (`addUncrossedEdge`), crossing deletion (`planarizedDeleteCrossings`), and induced subgraph restriction (`PlanarizedOnePlane.induce`).
- `Papers/arxiv_2409_16279/KiteInsertion.lean`: Topological kite-edge arc insertion (`insertSingleKiteEdge`), iterated kite-edge insertion (`exists_planarized_hasAllKiteEdges`), and $\times$-crossing pinning (`exists_pin_subgraph_planarized_hasAllKiteEdges`).
- `Papers/arxiv_2409_16279/PlanarSeparation.lean`: Jordan separation (`jordanSide`, `theta_crosscut_split`), two-path cycle decompositions (`CycleDecomp`), and crosscut splitting (`CycleCrosscut`, `CycleCrosscut.robber_in_DL_or_DR`).
- `Papers/arxiv_2409_16279/Configurations.lean`: Three 7-cop teams in `Fin 21`, `TeamSpec`, $\mathbb{P}$- and $\mathbb{C}$-configurations (`IsPathConfig`, `IsCycleConfig`), iteration state and invariants (`IterationState`), and base iteration ($\eta = 1$) reduction (`base_iteration_captures`).
- `Papers/arxiv_2409_16279/PathStep.lean`: Unified single-neighbor step (`single_neighbor_step`) and $\mathbb{P}$-configuration Case 2 step (`claim_P1_P2_vertex_disjoint`, `claim_lockstep_tertiary_cop_path_case`, `path_case2_step`, `path_config_step`).
- `Papers/arxiv_2409_16279/SubgraphInGHat.lean`: Geometric $\hat{\mathcal{G}}$ reconstruction (`isOnePlanarDrawing_graphOfEdges`) proving `obs_robberTerritory_inGHat` and `obs_add_vertex_inGHat`.
- `Papers/arxiv_2409_16279/PlanarizedShortestPath.lean`: Multi-round game-level planarised shortest-path guarding (`CanGuardInPlanarized`, `lemma_five_cops_guard_shortest_path`, `cor_five_cops_guard_shortest_path_inGHat`, `cor_k_add_five_cops_guard_shortest_path`, `cor_five_cops_guard_shortest_path_two_boundary`) and `exists_nontrivial_canGuardInPlanarized_witnessK4`.
- `Papers/arxiv_2409_16279/CycleCase2.lean`: Shared boundary/walk helpers and $\mathbb{C}$-configuration Case 2 transition (`cycle_case2_step`).
- `Papers/arxiv_2409_16279/CycleCrosscut.lean`: $\mathbb{C}$-configuration Case 3 crosscut construction (`CrosscutData`, `buildCrosscut`) and $P_3$ guarding claims (`claim_G_vertices_P3_guarded`, `claim_lockstep_tertiary_cop_cycle_case`).
- `Papers/arxiv_2409_16279/CycleStep.lean`: $\mathbb{C}$-configuration Case 3(b) (`claim_robber_in_DR_P3_plus`), `cycle_case3_step`, and the master $\mathbb{C}$-configuration transition (`cycle_config_step`).
- `Papers/arxiv_2409_16279/MainTheorems.lean`: Main theorems (`isCopWin_of_planarized_hasAllKiteEdges`, `thm_main`, `prop_gamma_add_21_cops`) and non-vacuity checks (`witness_thm_main_K4`, `witness_prop_gamma_add_21_cops_oneX`).

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2409_16279'
```
