# Formalization of *Optimized Noise Suppression for Quantum Circuits* (`arXiv:2401.06423v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Single-Choice Constraints in the Defining Integer Set of $P_{X,Y,Z}(G)$ (Section 3.1, Lemma 2, Eqs. (6)–(11))**
   - **Source statement**: In Section 3.1 of `arXiv:2401.06423v2` (`content_v2.tex`, following Eqs. (6)–(9)), the polytope $P_{X,Y,Z}(G)$ for a bipartite graph $G = (X \dot{\cup} Y, E)$ is written as
     $$P_{X,Y,Z}(G) \coloneqq \operatorname{conv}\bigl(\bigl\{\{0,1\}^{|X|+|Y|+|E|} \mid \text{Eq. (6)},\, \text{Eq. (9)}\bigr\}\bigr)$$
     followed by the remark that the single-choice equations Eq. (7) ($\sum_{i \in X} x_i = 1$) and Eq. (8) ($\sum_{j \in Y} y_j = 1$) are implied by Eq. (6) ($z_{ij} = x_i y_j$ for $\{i,j\} \in E$) and Eq. (9) ($\sum_{ij \in E} z_{ij} = 1$). The same implication is invoked in the proof of Lemma 2 to deduce $\tilde{P} = P_{X,Y,Z}(G)$, where $\tilde{P}$ is defined by $[0,1]$ bounds together with Eq. (7) and the degree-marginal equations Eq. (10) ($\sum_{j \in N(i)} z_{ij} = x_i$) and Eq. (11) ($\sum_{i \in N(j)} z_{ij} = y_j$).
   - **Clarification**: While Eq. (6) and Eq. (9) imply Eq. (7) and Eq. (8) when $G$ is complete bipartite ($E = X \times Y$), this implication fails whenever $G$ is not complete bipartite. Specifically, for $X = \{0, 1\}$, $Y = \{0\}$, and $E = \{\{0, 0\}\}$, the binary vector $(x_0, x_1, y_0, z_{00}) = (1, 1, 1, 1)$ satisfies Eq. (6) ($z_{00} = x_0 y_0$) and Eq. (9) ($z_{00} = 1$), yet violates Eq. (7) ($x_0 + x_1 = 2 \ne 1$) and therefore lies outside $\tilde{P}$.
   - **Formalization & Counterexample**:
     - `bqpBinarySetRaw` in `Papers/arxiv_2401_06423/Defs.lean` captures the binary set defined solely by Eq. (6) and Eq. (9), and `errata_raw_bqp_not_subset_linearRelaxation` in `Papers/arxiv_2401_06423/BipartiteBQP.lean` constructs this 3-vertex bipartite graph and proves that $(1, 1, 1, 1) \in \mathrm{bqpBinarySetRaw}(G)$ lies outside $\tilde{P} = \mathrm{bqpLinearRelaxation}(G)$.
     - Retaining the single-choice constraints Eq. (7) and Eq. (8) in the defining integer set (`bqpBinarySet G`, matching the full system Eqs. (6)–(9) and the single-gate TAP polytope $P^t_{p,q}$ in Eq. (5)) restores the exact equality $\tilde{P} = P_{X,Y,Z}(G)$ (`bqpLinearRelaxation_eq_bqpPolytope`) for all finite bipartite graphs $G$.

## Source & Attribution

- **Title**: *Optimized Noise Suppression for Quantum Circuits*
- **Author(s)**: Friedrich Wagner, Daniel J. Egger, Frauke Liers
- **Copyright**: Copyright © 2024 Friedrich Wagner, Daniel J. Egger, Frauke Liers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06423v2 (`arXiv:2401.06423v2`, updated 2024-09-28); DOI: https://doi.org/10.1287/ijoc.2024.0551; arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization proves all theoretical mathematical results of Wagner, Egger, and Liers (`arXiv:2401.06423v2`, compiled `main.tex` / `content_v2.tex`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

1. **Optimal CX-SQ Crosstalk Experiment Scheduling via Graph Coloring (Section 2.2, Lemma 1)**:
   - Models the crosstalk interference graph $L(G)$ on `SimpleGraph.edgeSet` where two distinct edges interfere iff their closed vertex neighborhoods intersect (`interferenceGraph`).
   - Proves subgraph monotonicity of interference-graph colorability and chromatic number (`interferenceGraph_colorable_mono`, `interferenceGraph_chromaticNumber_mono`).
   - Constructs an explicit periodic 6-coloring of the interference graph of the infinite heavy-hexagonal lattice (`heavyHexColoring`, `heavyHexGraph_colorable_six`) and exhibits a 6-clique whenever a subgraph $G$ contains two connected hexagonal unit cells (`six_le_chromaticNumber_of_twoConnectedUnitCells`), proving $\chi(L(G)) = 6$ (`chromaticNumber_interferenceGraph_heavyHex`).
   - Proves the 16-clique lower bound $\chi(L(G)) \ge 16$ for subgraphs of the 2D square grid containing a $5 \times 5$ grid neighborhood (`sixteen_le_chromaticNumber_grid2D`).

2. **Convex Hull of Bipartite Boolean Quadric Polytopes with Single-Choice Constraints (Section 3.1, Lemma 2, Eqs. (6)–(11))**:
   - Proves that for any finite bipartite graph $G = (X \dot{\cup} Y, E)$, the linear relaxation $\tilde{P}$ defined by $[0,1]$ box bounds, Eq. (7) ($\sum_{i \in X} x_i = 1$), Eq. (10) ($\sum_{j \in N(i)} z_{ij} = x_i$), and Eq. (11) ($\sum_{i \in N(j)} z_{ij} = y_j$) has only $\{0,1\}$-valued extreme points (`extremePoints_bqpLinearRelaxation_subset_binary`) and equals the convex hull $P_{X,Y,Z}(G)$ (`bqpLinearRelaxation_eq_bqpPolytope`).
   - Includes a compiling counterexample (`errata_raw_bqp_not_subset_linearRelaxation`) documenting why the single-choice equations Eq. (7) and Eq. (8) must be retained in the definition of $P_{X,Y,Z}(G)$ when $G$ is not complete bipartite (see `## Formalization Notes`).

3. **Token Allocation Problem (TAP) and Noise-Aware Qubit Routing Objective (Sections 3.1–3.2, Eqs. (1)–(5) and (12)–(17))**:
   - Proves binary equivalence between the quadratic TAP formulation (Model (1)) and both its McCormick linearization (Eq. (2), `tapFeasible_iff_mccormick`) and its Lemma-2 strengthened linear formulation (Eqs. (12)–(13), `tapFeasible_iff_tight`).
   - Constructs the canonical linear equivalence between the single-gate TAP space and `BQPPoint (tapBipartiteGraph H)`, identifying the single-gate binary convex hull $P^t_{p,q}$ (Eq. (5)) with `bqpPolytope (tapBipartiteGraph H)` (`tapGateSpaceEquivBQP_image_bqpPolytope`).
   - Formalizes the weighted multi-criteria swap-plus-noise objective $c(\lambda) = (1 - \lambda) c_{\mathrm{swap}} + \lambda c_{\mathrm{noise}}$ (Eq. (15), `combinedObjective_zero`, `combinedObjective_one`), nonnegativity and vanishing of the CX-SQ crosstalk penalty when $\mathrm{ERR} \le 1$ (Eq. (14), `crosstalkCost_nonneg`, `crosstalkCost_eq_zero_of_err_le_one`), and the implicit CX-CX crosstalk penalty lower bound $E_{(i,j),k} + E_{(k,l),j}$ for simultaneously active neighboring arcs (`crosstalkPenalty_cx_cx_lower_bound`).

*(Hardware benchmarking experiments on `ibmq_ehningen` and `ibm_kyoto`, Gurobi solver runtimes, and QAOA empirical evaluations in Sections 2.3, 4, and Appendices A–D are experimental measurements rather than mathematical theorems and are outside the formal scope.)*

## Module Map

- `Papers/arxiv_2401_06423.lean`: Umbrella module re-exporting all submodules below.
- `Papers/arxiv_2401_06423/Defs.lean`: Definitions and unfolding APIs for `interferenceGraph`, `heavyHexGraph`, `grid2DGraph`, `bqpPolytope`, `bqpLinearRelaxation`, `TAPVars`, `IsTAPFeasible`, `IsTAPMcCormickFeasible`, `IsTAPTightFeasible`, and `combinedObjective`.
- `Papers/arxiv_2401_06423/HeavyHexColoring.lean`: Coloring monotonicity, heavy-hexagonal lattice 6-coloring, Lemma 1 (`chromaticNumber_interferenceGraph_heavyHex`), and the 2D-grid 16-clique lower bound (`sixteen_le_chromaticNumber_grid2D`).
- `Papers/arxiv_2401_06423/BipartiteBQP.lean`: Lemma 2 (`bqpLinearRelaxation_eq_bqpPolytope`) and the counterexample `errata_raw_bqp_not_subset_linearRelaxation`.
- `Papers/arxiv_2401_06423/RoutingModel.lean`: TAP linearization equivalences, bipartite single-gate polytope equivalence, and noise-aware objective properties.
