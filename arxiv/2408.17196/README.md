# An Equilibrium Dynamic Traffic Assignment Model with Linear Programming Formulation

Lean 4 formalization of *An Equilibrium Dynamic Traffic Assignment Model with Linear Programming
Formulation* (`arXiv:2408.17196v1`).

- **Root module**: `Papers/arxiv_2408_17196.lean` (`namespace Papers.arxiv_2408_17196`)
- **Dependencies**: `Mathlib`, `TauCeti`, `PaperLib.Combinatorics.Network.MultiCommodity`,
  `PaperLib.Optimization.LinearProgramming.StrongDuality`, and intra-paper modules under
  `Papers/arxiv_2408_17196/`.
- **Foundation**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero
  `sorry` and no custom axioms.

## Formalization Notes

The notes below record mathematical discrepancies encountered when formalizing the compiled source
`main.tex` of Victoria Guseva, Ilya Sklonin, Irina Podlipnova,
Demyan Yarmoshik, and Alexander Gasnikov, *An Equilibrium Dynamic Traffic Assignment Model with
Linear Programming Formulation* (`arXiv:2408.17196v1`, 2024-08-30).

### 1. Reversed Inequality in the Fourth Branch of the Piecewise Departure Density

- **Source location**: `main.tex`, Section 2.2 ("Toy Example"),
  line 351 (`arXiv:2408.17196v1`), fourth case of the displayed piecewise function for $n(t)$:
  $$n(t) = \begin{cases} 0, & t < t_1 \\ n_1, & t_1 \le t < t_2 \\ n_2, & t_2 \le t < t_3 \\ 0, & t_3 \ge t. \end{cases}$$
- **Note**: The fourth case prints $t_3 \ge t$ (i.e., $t \le t_3$) rather than $t \ge t_3$
  (i.e., $t_3 \le t$). Under the standing positive parameters $N > 0$, $\hat{x} > 0$, $\alpha > 0$,
  and $0 < \beta < 1$, we have $t_1 < t_2 < t_3$ and $n_1, n_2 > 0$, so the literal condition
  $t \le t_3$ overlaps the entire active interval $[t_1, t_3)$ where $n(t) > 0$ (as well as
  $(-\infty, t_1)$) while leaving $(t_3, \infty)$ unassigned.
- **Lean witness**: `Papers.arxiv_2408_17196.fourth_branch_overlap_witness` in
  `Papers/arxiv_2408_17196/ToyExample.lean` proves that for every valid parameter tuple
  `p : Papers.arxiv_2408_17196.BottleneckParams`, `firstDeparture p < lastDeparture p` and every
  $t \in [t_1, t_3)$ satisfies both `t ≤ lastDeparture p` (the printed inequality $t_3 \ge t$)
  and `0 < departureDensity p t`.
- **Formalized statement**: Replacing the fourth branch condition with $t \ge t_3$ (`lastDeparture p ≤ t`)
  yields the intended disjoint four-interval partition of $\mathbb{R}$ (`Papers.arxiv_2408_17196.departureDensity`),
  which integrates over $\mathbb{R}$ to total volume $N$ (`Papers.arxiv_2408_17196.integral_departureDensity`)
  and satisfies the continuous-time first Wardrop principle on and off $[t_1, t_3]$
  (`Papers.arxiv_2408_17196.userCost_eq_equilibriumCost_of_mem_Icc`,
  `Papers.arxiv_2408_17196.equilibriumCost_lt_userCost_of_not_mem_Icc`).

## Source & Attribution

- **Title**: *An Equilibrium Dynamic Traffic Assignment Model with Linear Programming Formulation*
- **Author(s)**: Victoria Guseva, Ilya Sklonin, Irina Podlipnova, Demyan Yarmoshik, Alexander Gasnikov
- **Source**: [https://arxiv.org/abs/2408.17196](https://arxiv.org/abs/2408.17196)
  (formalized version: [`arXiv:2408.17196v1`](https://arxiv.org/abs/2408.17196v1), 2024-08-30)
- **Copyright**: Copyright © 2024 Victoria Guseva, Ilya Sklonin, Irina Podlipnova, Demyan
  Yarmoshik, Alexander Gasnikov (retained by the original authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its
  disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2408_17196.lean` and
  `Papers/arxiv_2408_17196/*.lean`) and accompanying `README.md` files are a
  modified, adapted work generated autonomously by AI from the source preprint: informal
  definitions, lemmas, theorems, and proofs were translated into Lean 4 declarations with
  machine-checked proofs (with one minor typographical discrepancy noted in `## Formalization Notes`). Original
  paper source files are not redistributed here. Nothing in this formalization implies endorsement
  by, or affiliation with, the original authors or copyright holders.

## Mathematical Scope

This formalization covers all formal mathematical models, definitions, lemmas, theorems, and
optimization reformulations presented in `arXiv:2408.17196v1`:

1. **Continuous-time single-bottleneck toy example (Section 2.2)** — exact algebraic solution of
   the boundary departure times $(t_1, t_2, t_3)$ and flow densities $(n_1, n_2)$, Lebesgue
   integration of the piecewise departure-rate profile to total volume $N$, FIFO point-queue
   arrival dynamics, and full continuous-time first-Wardrop equilibrium verification.
2. **Junction-splitting and discrete time-expanded graph (Sections 2.1 and 3)** — splitting of
   directed road networks with allowed turns into disjoint road, junction, and centroid link sets
   ($E = E_R \cup E_J \cup E_C$), construction of the time-expanded directed graph
   $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ over `TauCeti` explicit arrow families, vertex
   cardinality, strict time-layering acyclicity, and exact telescoping of additive walk cost into
   elapsed travel-plus-queue time plus schedule-delay arrival cost.
3. **Complementarity, variational inequality, and linear programming (Section 3.1 and Conclusion)**
   — path-flow polytope convexity and compactness, available paths $P^{\mathrm{avail}}_{ij}(x)$,
   complementarity user equilibrium, the variational inequality reformulation, the
   VI-to-equilibrium lemma, exact equivalence between VI solutions and LP minimizers, existence of
   an equilibrium LP minimizer whenever the feasible set is nonempty, and a concrete 2-commodity
   bottleneck witness establishing non-uniqueness of equilibria and a strict travel-cost gap
   between a non-optimal equilibrium and the system optimum.
4. **Link-based MCMF, column-generation optimality, Lagrangian strong duality, and end-to-end
   integration (Section 4)** — origin-disaggregated link-based formulation with Kirchhoff flow
   conservation and exact path–cycle equivalence, column-generation reduced-cost / penalized
   shortest-path optimality, Lagrangian capacity-constraint relaxation, all-or-nothing dual
   attainment, dual supergradient inequality, unconditional strong LP duality / saddle-point
   attainment, and an integrated theorem instantiating all formulations directly on the
   time-expanded graph with a multi-period bottleneck witness.

Qualitative algorithmic runtime expectations in Section 4 (empirical simplex/Dijkstra scaling and
adaptive subgradient iteration comparisons, which appear as informal discussion without formal
statements or proofs in the paper) are outside the scope of formal theorems.

## Module Structure and Source Mapping

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `ToyExample.lean` | Section 2.2 (Toy Example) | `arrivalPenalty`, `BottleneckParams`, `wardrop_boundary_system_iff`, `mass_conservation_system_iff`, `departureDensity`, `integral_departureDensity`, `userCost_eq_equilibriumCost_of_mem_Icc`, `equilibriumCost_lt_userCost_of_not_mem_Icc`, `fourth_branch_overlap_witness`, `sampleBottleneckParams_values` |
| `TimeExpandedNetwork.lean` | Sections 2.1 & 3 (Transportation Model & Time-Expanded Graph) | `RawRoadNetwork`, `SplitVertex`, `splitRoadEdge`, `splitJunctionEdge`, `splitCentroidEdge`, `SpatialNetwork`, `TimeExpandedVertex`, `card_timeExpandedVertex`, `TimeExpandedHom`, `timeExpandedCost`, `timeExpandedCap`, `not_isCycle_timeExpandedHom`, `isPath_of_arrowWalk_timeExpandedHom`, `walkCost_origin_to_aimedDest`, `bottleneckSpatialNetwork` |
| `EquilibriumLP.lean` | Section 3.1 (Mathematical Formulations) & Conclusion | `PathFlow`, `edgeLoad`, `totalTravelCost`, `IsFeasiblePathFlow`, `convex_feasiblePathFlows`, `isCompact_feasiblePathFlows`, `IsAvailablePath`, `isAvailablePath_iff_forall_lt`, `IsEquilibriumPathFlow`, `IsVISol`, `isEquilibriumPathFlow_of_isVISol`, `IsLPMinPathFlow`, `isVISol_iff_isLPMinPathFlow`, `exists_isEquilibriumPathFlow_and_isLPMinPathFlow`, `exists_nonunique_equilibrium_strict_cost_gap` |
| `LinkAndDual.lean` | Section 4 (Link-Based, Column Generation, Dual Subgradient) & Integration | `OriginLinkFlow`, `kirchhoffRhs`, `IsFeasibleLinkFlow`, `IsOptimalLinkFlow`, `pathToOriginLinkFlow`, `exists_feasiblePathFlow_le_of_isFeasibleLinkFlow`, `exists_isOptimalLinkFlow_iff_exists_isLPMinPathFlow`, `capacityLagrangian`, `allOrNothingPathFlow`, `dualObjective`, `dualObjective_supergradient_ineq`, `IsCapacitySaddlePoint`, `isCapacitySaddlePoint_iff_kkt`, `exists_isCapacitySaddlePoint_of_isLPMinPathFlow`, `sSup_dualObjective_eq_sInf_totalTravelCost`, `timeExpanded_equilibrium_lp_duality`, `bottleneck_timeExpanded_pipeline_witness` |

## Notes

See `## Formalization Notes` for a note on the reversed inequality in the fourth branch of the
piecewise departure-rate formula at the end of Section 2.2 (`arXiv:2408.17196v1`).
