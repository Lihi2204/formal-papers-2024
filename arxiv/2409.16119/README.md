# Stochastic Minimum Spanning Trees with a Single Sample (`arXiv:2409.16119`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Stochastic Minimum Spanning Trees with a Single Sample* by Ruben Hoeksma, Gavin Speek, and Marc Uetz (`arXiv:2409.16119`), proving all preparatory lemmas, main approximation and tightness theorems for multigraphs and matroids, and appendix results unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Stochastic Minimum Spanning Trees with a Single Sample*
- **Author(s)**: Ruben Hoeksma, Gavin Speek, Marc Uetz
- **Copyright**: Copyright © 2024 Ruben Hoeksma, Gavin Speek, Marc Uetz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16119 (`arXiv:2409.16119v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Modeling Conventions

Given a finite loopless multigraph $G = (V, E)$ (or more generally, a finite loopless matroid $M = (E, \mathcal{I})$) with independent exponentially distributed edge weights $W_e \sim \mathrm{Exp}(\lambda_e)$ ($\lambda_e > 0$, $\mathbb{E}[W_e] = 1/\lambda_e$), the single-sample algorithm `SAM` observes one independent realization $\tilde{w} \sim W$, computes a minimum spanning tree (or minimum-weight base) $T^{\mathrm{SAM}}(\tilde{w})$ with respect to $\tilde{w}$ via Kruskal's / Edmonds' greedy algorithm, and evaluates that fixed tree under a fresh independent draw $w \sim W$. Its expected cost $\mathbb{E}[w(T^{\mathrm{SAM}}(\tilde{w}))]$ is compared against the non-adaptive optimum $\mathrm{OPT} = \min_{T} \mathbb{E}[w(T)] = \min_{T} \sum_{e \in T} 1/\lambda_e$.

- **Positive exponential rates ($\lambda_e > 0$):** Exponential distributions $\mathrm{Exp}(\lambda_e)$ with finite mean $1/\lambda_e$ are modeled via Mathlib's `ProbabilityTheory.expMeasure (lam e)` on strictly positive rates `0 < lam e`.
- **Loopless edge contraction ($G / e$ and $M / e$):** Following `main.tex:206, 629`, contracting an edge $e$ removes any self-loops created from parallel edges (`contractEdgeLoopless G e`, `contractRemoveLoops M e`). Its cycle matroid satisfies `(contractEdgeLoopless G e).cycleMatroid = contractRemoveLoops G.cycleMatroid e`.
- **Tie-breaking invariance:** Because the product exponential measure assigns probability $1$ to injective weight vectors (`ae_injective_expWeightMeasure`), every minimum-weight-basis / MST algorithm achieves the exact same expected cost (`samExpectedCost_eq_of_isMinWeightBase`, `graphSamExpectedCost_eq_spanningTree_double_integral`).
- **Tightness for all finite loopless matroids:** Beyond graphic matroids (Theorem 1 / Lemma 8), the matching asymptotic lower bound $\sup_{\lambda > 0} \alpha(M, \lambda) = c^*(M)$ is proved by induction on $\mathrm{rank}(M)$ (explicitly covering rank-$1$ parallel matroids, including $2$-vertex multigraphs) for every finite loopless matroid (`matroid_sam_expectedCost_tight`, `matroid_sup_samRatio_eq`).

## Modules

- `Papers/arxiv_2409_16119.lean`: Root export module importing all four submodules.
- `Papers/arxiv_2409_16119/MatroidCombinatorics.lean`: Finite matroid minimum-weight bases, fundamental-circuit exchange, greedy optimality via `Cslib.Algorithms.Lean.Matroid.greedyMinBasis`, loopless contraction, and Appendix B matroid lemmas.
- `Papers/arxiv_2409_16119/GraphCombinatorics.lean`: Multigraph bonds `maxBondCard`, loopless contraction `contractEdgeLoopless`, minimum spanning trees `IsMinSpanningTree`, and Section 3 preparatory Lemmas 1–4.
- `Papers/arxiv_2409_16119/ExponentialSampling.lean`: Product exponential edge-weight law `expWeightMeasure`, competing-exponentials probabilities and memorylessness, single-sample algorithm `samBase`, `samExpectedCost`, `optExpectedCost`, `samRatio`, and matroid contraction identities.
- `Papers/arxiv_2409_16119/MainTheorems.lean`: Appendix A inequality `(4)`, Theorem 2 and matroid tightness, Lemmas 5–8, Theorem 1, Section 4 illustrative gap examples, and intended-domain non-vacuity witnesses.

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2409_16119`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2: Maximum bond size $\lvert B(G) \rvert$ (`main.tex:113-205`) | `maxBondCard`, `maxBondCard_eq_maxCocircuitCard` |
| Section 2: Edge contraction $G / e$ (`main.tex:206-310`) | `contractEdgeLoopless`, `cycleMatroid_contractEdgeLoopless`, `contractEdgeLoopless_connected` |
| Lemma 1 (`lemma_bond_decrease`, `main.tex:317-321`) | `maxBondCard_contractEdgeLoopless_le`, `maxBondCard_contractEdges_le` |
| Lemma 2 (`lemma_contract_bond`, `main.tex:327-330`) | `exists_contractEdgeLoopless_isBond_and_maxBondCard_eq` |
| Lemma 3 (`lemma_edge_bound`, `main.tex:336-342`) | `ncard_edgeSet_le_maxBondCard_mul_ncard_spanningTree` |
| Lemma 4 (`lemma_circuit_same_weight`, `main.tex:348-351`) | `weight_eq_of_isMinSpanningTree_path_max` |
| Section 4: Algorithm `SAM` & `OPT` (`main.tex:368-385`) | `greedyMinBasis_isMinWeightBase`, `samBase`, `samExpectedCost`, `optExpectedCost`, `graphSamExpectedCost_eq_spanningTree_double_integral`, `graphOptExpectedCost_eq_sInf_spanningTree` |
| Section 4: Adaptive / symmetric gap examples (`main.tex:391-396`) | `adaptive_vs_nonadaptive_gap_example`, `symmetric_distribution_gap_example` |
| Theorem 1 (`main_thm_graphs`, `main.tex:403-410`) | `graph_sam_approximation_and_tightness` |
| Lemma 5 (`lemma_conditional_sam`, `main.tex:432-438`) | `graph_conditional_sam_sub_inv_eq`, `graph_conditional_sam_sub_inv_eq_of_isMinSpanningTree`, `matroid_conditional_sam_sub_inv_eq`, `cond_secondChosenEvent_eq_firstChosenEvent_contract` |
| Lemma 6 (`lemma_contract_opt`, `main.tex:445-451`) | `graph_contract_opt_sub_inv_eq`, `graph_contract_opt_sub_inv_eq_of_path`, `matroid_contract_opt_sub_inv_eq` |
| Lemma 7 (`upper_bound_thm`, `main.tex:474-480`) | `graph_sup_samRatio_le` |
| Lemma 8 (`lower_bound_thm`, `main.tex:518-524`) | `graph_sup_samRatio_ge` |
| Theorem 2 (`thm:matroids`, `main.tex:569-571`) | `matroid_sam_expectedCost_le`, `matroid_samRatio_le`, `matroid_sup_samRatio_le`, `matroid_sam_expectedCost_tight`, `matroid_sup_samRatio_eq` |
| Appendix A: Proof of Eq. `(4)` (`eq:proof4`, `main.tex:588-612`) | `matroid_sum_firstChosen_bound` |
| Appendix B: Matroid Definition (`main.tex:620-627`) | Mathlib `Matroid α` |
| Appendix B: Matroid Lemma 1 (`main.tex:633-635`) | `maxCocircuitCard_contract_le`, `maxCocircuitCard_contractRemoveLoops_le` |
| Appendix B: Matroid Lemma 2 (`lem:matroid_edge_bound`, `main.tex:642-644`) | `ncard_ground_le_rank_mul_maxCocircuitCard` |
| Appendix B: Matroid Lemma 3 (`main.tex:650-652`) | `weight_eq_of_isMinWeightBase_fundCircuit_max` |
| Non-vacuity witnesses (doubled triangle & $U_{2,4}$) | `exists_nontrivial_multigraph_witness`, `exists_nontrivial_uniform_matroid_witness` |

## Upstream Libraries Reused

- **Mathlib**: `Graph`, `Matroid` (circuits, loops, contraction, duality, bases), `ProbabilityTheory.expMeasure`, product measures (`Measure.pi`), conditional measures (`ProbabilityTheory.cond`), and Bochner integration.
- **TauCeti**: `TauCeti.Combinatorics.Graph.Connectivity.Bond` (`Graph.IsBond`, `Graph.Connected.isBond_edgeCut_iff`) and `TauCeti.Probability.Distributions.Exponential.Basic` (`integral_id_expMeasure`, `map_sub_cond_expMeasure`, `measure_Ioi_expMeasure`, `mgf_id_expMeasure`, `nullSingletonClass_expMeasure`, `ae_pos_expMeasure`).
- **CslibFrontier**: `CslibFrontier.Algorithms.Lean.Matroid.Greedy` (`Cslib.Algorithms.Lean.Matroid.greedyMinBasis`, `greedyMinBasis_isBasis'`, `greedyMinBasis_le_sum`).
- **PaperLib**: `PaperLib.Combinatorics.Graph.Tree` (`Graph.IsSpanningTree`), `PaperLib.Combinatorics.Graph.CycleMatroid` (`Graph.cycleMatroid`, `Graph.contractEdges`, `Graph.cycleMatroid_isCocircuit_iff`, `Graph.Connected.cycleMatroid_isBase_iff`, `Graph.cycleMatroid_contractEdges`, `Graph.cycleMatroid_rank_eq`), and `PaperLib.Combinatorics.Matroid.Rank` (`Matroid.rank`, `Matroid.unif`).
