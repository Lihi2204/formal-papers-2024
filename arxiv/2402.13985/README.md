# On Distributed Computation of the Minimum Triangle Edge Transversal (`arXiv:2402.13985`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Keren Censor-Hillel and Majd Khoury, *"On Distributed Computation of the Minimum Triangle Edge Transversal"* (`arXiv:2402.13985`). Every compiled definition, observation, claim, lemma, corollary, and theorem in `main.tex` — including the Rozhoň–Ghaffari deterministic network decomposition (for Theorem 2), the Ben-Basat–Even–Kawarabayashi–Schwartzman quantized primal-dual MHVC algorithm (for Claim 11 and Theorem 3), and the 2-party Set Disjointness communication-complexity lower bound (for Theorems 4 and 5) — is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *On Distributed Computation of the Minimum Triangle Edge Transversal*
- **Author(s)**: Keren Censor-Hillel, Majd Khoury
- **Copyright**: Copyright © 2024 Keren Censor-Hillel, Majd Khoury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13985 (`arXiv:2402.13985v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsNClique`, `SimpleGraph.cliqueFinset`, `SimpleGraph.edist`, `SimpleGraph.diam`, `Sym2`, `BitVec`, `Nat.clog`, `Nat.log`, `Real.log`, `Real.rpow`.
- **`Cslib` & `CslibFrontier`**:
  - `CslibFrontier.Computability.Distributed.LocalGraph.Basic` (`Cslib.Distributed.LocalGraph.BroadcastProtocol`, `state_zero`, `state_succ` in `Defs.lean`).
  - `CslibFrontier.Computability.Communication.Disjointness` & `CslibFrontier.Computability.Communication.Inclusion` (`Cslib.Communication.Protocol`, `Protocol.ecomplexityFun`, `Protocol.ecomplexityFun_le_depth`, `Cslib.Communication.PublicCoin`, `PublicCoin.ecomplexityFun`, `PublicCoin.ecomplexity_le_depth`, `Cslib.Communication.disjointness`, `ecomplexity_disjointness`, `PublicCoin.le_mul_ecomplexityFun_disjointness_add` in `Defs.lean`, `CongestReduction.lean`, `CongestLowerBound.lean`, and `Witnesses.lean`).
- **`PaperLib`**:
  - `PaperLib.Combinatorics.Hypergraph.Defs` & `PaperLib.Combinatorics.Hypergraph.Transversal` (`Hypergraph`, `Hypergraph.IsVertexCover` in `Defs.lean`: `FinHypergraph.toHypergraph`, `FinHypergraph.isVertexCover_iff_paperLib`).
  - `PaperLib.Combinatorics.SimpleGraph.MetricBall` (`SimpleGraph.mem_metricBall_iff_exists_walk` in `BallIso.lean`).

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2402_13985.lean` | Root re-export of all 19 submodules |
| `Defs.lean` | MTET, `mtetNum`, `cliqueMu`, `edgeMap`, `triangleLine`, `IsTriangleRing`, `LocalProtocol`, `CongestProtocol`, `LowerBoundGraphFamily`, `FinHypergraph`, `reducedHypergraph`, `HypergraphProtocol`, essential information & coherency |
| `Preliminaries.lean` | Double-counting bounds, Claim 1 (`triangleLine_unique_mtet`), Claim 2 (`triangleRing_exactly_two_mtets`), Claim 6 (`mtetNum_le_card_inter_of_subgraph`), and Claim 7 (`sum_mtetNum_le_card_of_disjoint_subgraphs`) |
| `CliquePrelims.lean` | Observation 1, Claim 3, Corollary 1, Claim 4 (`cliqueMu_bounds`) |
| `LocalLowerBound.lean` | Theorem 1 (`local_mtet_lower_bound`, `rand_local_mtet_lower_bound`) |
| `CongestReduction.lean` | Theorem 5 (`congest_cc_reduction_{det,rand}`, `congest_cc_reduction_cardEq_{det,rand}`) |
| `Ring20Gadget.lean` | Explicit `20`-ring gadget (`ring20Graph`), `mtetNum = 10`, cut size `6`, and `18`-triangle witness for `main.tex:448` |
| `CongestGraph.lean` | Lower-bound fixed & disjointness graphs `fixedGraph k` / `disjGraph k`, Claim 5 (`fixedGraph_tet_piece_bounds`), Corollary 2, Claim 8 |
| `CongestLowerBound.lean` | Lemma 1 (`disjGraph_exists_tet_iff_not_disj`, `disjGraph_mtetNum_eq_iff_not_disj`) and Theorem 4 (`congest_mtet_{decide,compute}_lower_bound_{det,rand}`) |
| `BallIso.lean` | `BallView`, `ballGatherProtocol`, `distPower`, `BallIso`, and `localProtocol_of_ballIso` |
| `NetworkDecomp.lean` | Deterministic Rozhoň–Ghaffari `(b + 1, 6 * b ^ 3)`-network decomposition (`rgDecomp_isNetworkDecomposition`) |
| `NetworkDecompLocality.lean` | `O(b ^ 7)` `LOCAL` locality of Rozhoň–Ghaffari (`rgDecomp_ballIso`, `rgDecomp_localProtocol`) |
| `BallCarving.lean` | Deterministic ball-carving radius, cluster isolation, and `(1 + ε)` global approximation (`carveList_correct`) |
| `LocalApprox.lean` | Theorem 2 (`local_weighted_mtet_one_plus_eps_approx`, `local_mtet_one_plus_eps_approx`) |
| `HypergraphSim.lean` | Observation 2, `UniformHypergraphProtocol`, `simLocal`, Claim 10 (`simLocal_coherent`), Claim 9 Item 1 (`simLocal_selectedEdges`) |
| `HypergraphSimCongest.lean` | `simCongest`, Claim 10 (`simCongest_coherent`), Claim 9 Items 1 & 2 (`simCongest_selectedEdges`, `claim9_local_simulation`, `claim9_congest_simulation`) |
| `PrimalDualMHVC.lean` | Quantized power-of-`2` primal-dual scaling iteration (`pdIter_invariant`, `pdIter_approx`, `pdIter_terminates`) |
| `PrimalDualProtocol.lean` | Distributed `BitVec` hypergraph protocol `pdProtocol` and Claim 11 (`claim11_f_approx`, `claim11_f_plus_eps_approx`) |
| `HypergraphApprox.lean` | Theorem 3 (`{local,congest}_{weighted_,}mtet_{three,three_plus_eps}_approx`) |
| `Witnesses.lean` | Compiling counterexamples for `## Formalization Notes` and non-degenerate domain witnesses |

## Correspondence Table

All declarations live in `namespace Papers.arxiv_2402_13985`.

| Paper item (`main.tex:line`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1 (`thm:trianglesLOCALexact`, `main.tex:86`) | `local_mtet_lower_bound`, `rand_local_mtet_lower_bound` | `LocalLowerBound.lean` |
| Theorem 2 (`theorem:OnePlusEpsInLOCAL`, `main.tex:93`) | `local_mtet_one_plus_eps_approx`, `local_weighted_mtet_one_plus_eps_approx` | `LocalApprox.lean` |
| Theorem 3 (`theorem:threeInLOCAL`, `main.tex:100`) | `local_mtet_three_approx`, `local_weighted_mtet_three_approx`, `local_mtet_three_plus_eps_approx`, `local_weighted_mtet_three_plus_eps_approx`, `congest_mtet_three_approx`, `congest_weighted_mtet_three_approx`, `congest_mtet_three_plus_eps_approx`, `congest_weighted_mtet_three_plus_eps_approx` | `HypergraphApprox.lean` |
| Theorem 4 (`theorem:MTET_lower_bound_congest`, `main.tex:114`) | `congest_mtet_decide_lower_bound_det`, `congest_mtet_decide_lower_bound_rand`, `congest_mtet_compute_lower_bound_det`, `congest_mtet_compute_lower_bound_rand` | `CongestLowerBound.lean` |
| Definition (`t`-line of triangles, `main.tex:205`) | `triangleLine`, `triangleLineOptSet` | `Defs.lean` |
| Claim 1 (`clm:tria_line_opt`, `main.tex:223`) | `triangleLine_unique_mtet`, `card_triangleLineOptSet` | `Preliminaries.lean` |
| Definition (`t`-ring of triangles, `main.tex:239`) | `IsTriangleRingRaw`, `IsTriangleRing` | `Defs.lean` |
| Claim 2 (`clm:ring_of_triangles_opt`, `main.tex:264`) | `triangleRing_mtets_explicit`, `triangleRing_exactly_two_mtets` | `Preliminaries.lean` |
| Definition (Edge mapping, `main.tex:321`) | `edgeMap`, `IsWellDefinedEdgeMap` | `Defs.lean` |
| Observation 1 (`observation:well-defined-edge-mapping`, `main.tex:329`) | `completeGraph_edgeMap_wellDefined` | `CliquePrelims.lean` |
| Claim 3 (`clm:TET_preservation`, `main.tex:336`) | `completeGraph_edgeMap_isTET`, `completeGraph_edgeMap_isMTET` | `CliquePrelims.lean` |
| Corollary 1 (`col:complete_graph_edge_transversal`, `main.tex:347`) | `clique_maxIncidentInMTET_eq`, `clique_exists_mtet_incident_eq` | `CliquePrelims.lean` |
| Claim 4 (`clm:max_edges_bounds`, `main.tex:360`) | `cliqueMu_bounds`, `cliqueMu_ge_div_six_nat` | `CliquePrelims.lean` |
| Definition (Lower-bound graphs, `main.tex:395`) | `LowerBoundGraphFamily` | `Defs.lean` |
| Theorem 5 (`thm:CC_reduction`, `main.tex:409`) | `congest_cc_reduction_det`, `congest_cc_reduction_rand`, `congest_cc_reduction_cardEq_det`, `congest_cc_reduction_cardEq_rand` | `CongestReduction.lean` |
| Claim 5 (`clm:transversal lower bound partition`, `main.tex:490`) | `fixedGraph_tet_piece_bounds` | `CongestGraph.lean` |
| Claim 6 (`clm:sub_optimal_parts`, `main.tex:496`) | `mtetNum_le_card_inter_of_subgraph` | `Preliminaries.lean` |
| Claim 7 (`clm:tria_edge_lower_bound`, `main.tex:507`) | `sum_mtetNum_le_card_of_disjoint_subgraphs` | `Preliminaries.lean` |
| Corollary 2 (`col:fixed_graph_MTET_lower_bound`, `main.tex:516`) | `fixedGraph_mtet_lower_bound` | `CongestGraph.lean` |
| Claim 8 (`clm:bit_correspondence`, `main.tex:535`) | `fixedGraph_bit_correspondence` | `CongestGraph.lean` |
| Lemma 1 (`lem:lower_bound_graph_disj`, `main.tex:561`) | `disjGraph_exists_tet_iff_not_disj`, `disjGraph_mtetNum_eq_iff_not_disj` | `CongestLowerBound.lean` |
| Claim 9 (`clm:AlgorithmReductionComplexity`, `main.tex:647`) | `simLocal_selectedEdges`, `simCongest_selectedEdges`, `claim9_local_simulation`, `claim9_congest_simulation` | `HypergraphSim.lean`, `HypergraphSimCongest.lean` |
| Definition (Essential information & coherency, `main.tex:660`) | `VertexEssentialInfo`, `EdgeEssentialInfo`, `IsCoherent` | `Defs.lean` |
| Observation 2 (`obs:EssentialInformation`, `main.tex:665`) | `vertexEssentialInfo_determines_send`, `edgeEssentialInfo_determines_send`, `nextVertexEssentialInfo_eq`, `nextEdgeEssentialInfo_eq` | `HypergraphSim.lean` |
| Claim 10 (`clm:AlgorithmReductionSimulation`, `main.tex:669`) | `simLocal_coherent`, `simCongest_coherent` | `HypergraphSim.lean`, `HypergraphSimCongest.lean` |
| Claim 11 (`clm:MWHVCAlgorithmComplexity`, `main.tex:705`) | `claim11_f_approx`, `claim11_f_plus_eps_approx` | `PrimalDualProtocol.lean` |

## Formalization Notes

Three minor boundary conditions and edge-list omissions in `main.tex` (`arXiv:2402.13985`) required explicit sharpening during formalization; each is backed by a compiling counterexample theorem under standard Lean axioms and leaves all downstream proofs intact:

1. **Claim 2 (`clm:ring_of_triangles_opt`, `main.tex:264-267`, with Definition at `main.tex:239-243`)**: The paper defines a $t$-ring of triangles for any even $t$ and states that it has exactly two MTETs of size $t/2$. At $t = 0$ and $t = 2$, however, graphs satisfying the literal even-$t$ definition (`IsTriangleRingRaw`) have a unique MTET rather than two:
   - `Papers.arxiv_2402_13985.triangleRingRaw_zero_unique_mtet` (`Witnesses.lean`) proves that the edgeless graph on `Fin 1` satisfies `IsTriangleRingRaw _ 0` with `Even 0` yet has unique MTET `∅`.
   - `Papers.arxiv_2402_13985.triangleRingRaw_two_unique_mtet` (`Witnesses.lean`) proves that the 4-vertex `diamondGraph` (two triangles sharing `{0, 1}`) satisfies `IsTriangleRingRaw diamondGraph 2` with `Even 2` yet has unique MTET `{s(0, 1)}`.
   - `IsTriangleRing` and `triangleRing_exactly_two_mtets` (`Preliminaries.lean`) add the sharp hypothesis `4 ≤ t` (which is satisfied by every ring used in the paper, notably `t = 20` in Section 5).

2. **Claim 4 (`clm:max_edges_bounds`, `main.tex:360-362`)**: The paper states for any clique $K_n$ that $\mu_n \ge (n - 1)/6$ and $\mu_n < n - 1$, omitting the tacit requirement $n \ge 3$ (the proof divides by $n - 2$). Both boundaries fail for $n < 3$:
   - `Papers.arxiv_2402_13985.cliqueMu_one_not_lt` (`Witnesses.lean`) proves `cliqueMu 1 = 0` and `¬ (cliqueMu 1 < 1 - 1)`.
   - `Papers.arxiv_2402_13985.cliqueMu_two_not_ge` (`Witnesses.lean`) proves `cliqueMu 2 = 0` and `¬ (((2 - 1 : ℝ) / 6) ≤ (cliqueMu 2 : ℝ))`.
   - `cliqueMu_bounds` (`CliquePrelims.lean`) proves both inequalities for all `3 ≤ n` (all downstream applications use $K_{k+1}$ with $k \ge 2$).

3. **Section 5 `20`-ring gadget edge list (`main.tex:448`)**: The explicit text edge list in `main.tex:448` connects `a` to `{m^0, m^1, m^{12}}` and `b` to `{m^5, m^6, m^7}`, omitting `{a, m^2}` and `{b, m^4}` relative to Figure `fig:fixed graph rings connections` and the accompanying text specifying 20 triangles with at least 3 triangles between each pair of terminal edges.
   - `Papers.arxiv_2402_13985.literalRing20Graph_triangle_card` (`Ring20Gadget.lean`) proves `(literalRing20Graph.cliqueFinset 3).card = 18` for the literal edge list of `main.tex:448`.
   - Restoring `{a, m^2}` and `{b, m^4}` gives `ring20Graph`, which satisfies `ring20_isTriangleRing : IsTriangleRing ring20Graph 20`, `ring20_mtetNum : mtetNum ring20Graph = 10`, and `ring20_cut_card` (`= 6`). Similarly, `fixedGraph` and `lbInA` in `CongestGraph.lean` include the central edges between `a`/`b` and bit nodes `A_1, A_2, B_1, B_2` and place `{a} ∪ T_{A_1} ∪ T_{A_2}` in `V_A` and `{b} ∪ T_{B_1} ∪ T_{B_2}` in `V_B`, matching the figures and proofs at `main.tex:455-593`.
