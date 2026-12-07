# Multi-Period Stochastic Logistic Hub Capacity Planning for Relay Transportation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the two-stage multi-period stochastic hub capacity planning and relay routing model (MSHCRP), structural schedule and multicommodity flow properties, stochastic demand/disruption laws, Kantorovich fast forward selection scenario reduction, and unconditional NP-hardness from **Xiaoyue Liu, Jingze Li, Mathieu Dahan, and Benoit Montreuil**, *Multi-Period Stochastic Logistic Hub Capacity Planning for Relay Transportation* (`arXiv:2406.16010v1`).

## Formalization Notes

The notes below record a mathematical formulation discrepancy identified while formalizing **Xiaoyue Liu, Jingze Li, Mathieu Dahan, and Benoit Montreuil**, *Multi-Period Stochastic Logistic Hub Capacity Planning for Relay Transportation* (`arXiv:2406.16010v1`, `final_version.tex`).

### 1. Omitted Flow-Conservation Conditions at Origins, Destinations, and Non-Hub Vertices in Equations `(2)`–`(4)`

- **Source location**: `final_version.tex` (`arXiv:2406.16010v1`), Section 4, Equations `(2)`–`(4)` (lines 115–117):
  $$\sum_{a \in \boldsymbol{\delta^{+}(o)}} F_{o d a}(\varphi, \omega)=q_{o d}(\varphi, \omega), \quad \forall(o, d) \in \boldsymbol{P},$$
  $$\sum_{a \in \boldsymbol{\delta^{-}(d)}} F_{o d a}(\varphi, \omega)=q_{o d}(\varphi, \omega), \quad \forall(o, d) \in \boldsymbol{P},$$
  $$\sum_{a \in \boldsymbol{\delta^{+}(h)}} F_{o d a}(\varphi, \omega)=\sum_{a \in \boldsymbol{\delta^{-}(h)}} F_{o d a}(\varphi, \omega), \quad \forall h \in \boldsymbol{H}, \forall(o, d) \in \boldsymbol{P}.$$
- **Note**: Equations `(2)`–`(4)` constrain only total outflow at origin $o$, total inflow at destination $d$, and flow balance at logistic hubs $h \in \boldsymbol{H}$. They omit:
  1. Zero inflow (or net divergence $q_{od}(\varphi,\omega)$) at origin $o$ and zero outflow (or net divergence $-q_{od}(\varphi,\omega)$) at destination $d$ when arcs enter $o$ or exit $d$; and
  2. Flow balance $\sum_{a \in \boldsymbol{\delta^{+}(v)}} F_{oda}(\varphi,\omega) = \sum_{a \in \boldsymbol{\delta^{-}(v)}} F_{oda}(\varphi,\omega)$ at intermediate vertices $v \notin \{o, d\} \cup \boldsymbol{H}$ (such as regional centers that act as origins/destinations for other commodities, as in the two-way relay network of Section 5, Figure 2).
- **Compiling Lean counterexamples**: In [`FlowAndSchedule.lean`](Papers/arxiv_2406_16010/FlowAndSchedule.lean), two concrete counterexamples satisfying all standing assumptions (disjoint regional centers and hubs, endpoint roles, strong connectivity, and `5.5`-hour single-leg driving-time compliance) are constructed and verified:
  1. **Local spoke recirculation and objective separation (`erratumRelayNet`, `erratumProgram`)**: On a strongly connected 6-node two-region network (`{0, 1, 5}` and `{2, 3, 4}` linked by 5-hour inter-regional bridges), `erratumLoopFlow` satisfies `IsLiteralFlowConserved` (`isLiteralFlowConserved_erratumLoopFlow`) and full two-stage feasibility `IsLiteralMSHCRPFeasible` (`isLiteralMSHCRPFeasible_erratumLiteralRecourse`) while routing zero flow across the inter-regional bridge cut (`sum_erratumBridgeCut_erratumLoopFlow_eq_zero`), thereby violating `IsProperFlowConserved` (`not_isProperFlowConserved_erratumLoopFlow`) and achieving objective value `176`, strictly below the minimum objective `208` of every proper node-balance feasible solution (`strict_objective_gap_erratumProgram`).
  2. **Acyclic non-hub regional-center leakage (`erratumMultiRegionNet`)**: On a strongly connected 8-node four-region bidirectional relay ring (`standing_assumptions_erratumMultiRegionNet`), `erratumLeakageFlow` satisfies `IsLiteralFlowConserved` **and** has zero inflow at every commodity origin and zero outflow at every commodity destination (`isLiteralFlowConserved_erratumLeakageFlow`), yet absorbs flow at intermediate non-hub regional centers (`2, 6 ∉ hubs`) and routes zero freight across the separating cut `{0, 1, 2, 7}` (`not_isProperFlowConserved_erratumLeakageFlow`).
- **Formalized statement**: Replace `(2)`–`(4)` by full multicommodity node-balance conservation across all vertices $v \in V$ (`IsProperFlowConserved` in [`Defs.lean`](Papers/arxiv_2406_16010/Defs.lean)):
  $$\sum_{a \in \boldsymbol{\delta^{+}(v)}} F_{o d a}(\varphi, \omega) - \sum_{a \in \boldsymbol{\delta^{-}(v)}} F_{o d a}(\varphi, \omega) = \begin{cases} q_{od}(\varphi, \omega) & \text{if } v = o \neq d, \\ -q_{od}(\varphi, \omega) & \text{if } v = d \neq o, \\ 0 & \text{otherwise.} \end{cases}$$
  Theorem `isLiteralFlowConserved_iff_isProperFlowConserved` in [`FlowAndSchedule.lean`](Papers/arxiv_2406_16010/FlowAndSchedule.lean) proves the exact structural conditions under which the printed equations `(2)`–`(4)` coincide with `IsProperFlowConserved`.

## Source & Attribution

- **Title**: *Multi-Period Stochastic Logistic Hub Capacity Planning for Relay Transportation*
- **Author(s)**: Xiaoyue Liu, Jingze Li, Mathieu Dahan, Benoit Montreuil
- **Copyright**: Copyright © 2024 Xiaoyue Liu, Jingze Li, Mathieu Dahan, Benoit Montreuil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16010 (`arXiv:2406.16010v1`); IISE Annual Conference & Expo 2024 / arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal definitions, theorems, and counterexamples in `Papers.arxiv_2406_16010` are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external megatheorems.

- **Formalized mathematical content**:
  - Two-stage mixed-integer stochastic optimization model `(1)`–`(9)` (Section 4), relay driving-time compliance (`5.5`-hour leg / `11`-hour round-trip bound, Section 5), and static versus dynamic hub capacity planning.
  - Exact bijection between binary transition tensors `(6)`–`(8)` and seasonal capacity trajectories, plus dynamic-programming integrality of the LP-relaxed first-stage schedule polytope.
  - Multicommodity cut-divergence, directed path reachability, structural equivalence between verbatim equations `(2)`–`(4)` and full node-balance flow conservation, and standing-assumption-compliant counterexamples to the unguarded `(2)`–`(4)` boundary conditions.
  - Relatively complete second-stage recourse along directed paths, LP relaxation convexity, Wait-and-See and EVPI bounds, dynamic-versus-static optimality dominance (`dynamicOptVal_le_staticOptVal`), and a strict two-season dynamic savings witness.
  - Four-week Poisson demand convolution, exact marginal spoke and hub-to-hub disruption probabilities under independent hub disruptions (`setBernoulli`), monotonicity of optimal two-stage costs in travel time, Heitsch–Römisch Kantorovich scenario-reduction duality, exact `1`-Wasserstein equivalence, and Lipschitz recourse perturbation bounds.
  - Injective finite-alphabet serialization of MSHCRP decision instances and a polynomial-time many-one reduction from Set Cover proving unconditional NP-hardness (`Abstract`).
- **Out of formal theorem scope**: Empirical numerical experiments and Gurobi solver benchmarks on the 44-node Southeast US Freight Analysis Framework (FAF) automotive dataset reported in Section 5 (Table 2).

## Module Map

- [`Papers/arxiv-2406.16010.lean`](Papers/arxiv_2406_16010/): Umbrella module re-exporting all submodules under `namespace Papers.arxiv_2406_16010`.
- [`Defs.lean`](Papers/arxiv_2406_16010/Defs.lean): Relay network carrier (`RelayNetwork`), driving-hour compliance (`IsRelayCompliant`), two-stage stochastic program (`HubCapacityProgram`), objective `(1)`, verbatim flow predicates `(2)`–`(4)` (`IsLiteralFlowConserved`), full node-balance flow conservation (`IsProperFlowConserved`), hub capacity `(5)`, first-stage schedule constraints `(6)`–`(8)`, static schedules (`IsStaticFirstStage`), Kantorovich fast forward selection definitions, and discrete decision-problem languages.
- [`FlowAndSchedule.lean`](Papers/arxiv_2406_16010/FlowAndSchedule.lean): Bijection between binary transition tensors `(6)`–`(8)` and seasonal capacity trajectories, LP integrality of `(6)`–`(8)` via Bellman dynamic programming, multicommodity cut divergence and `Quiver.Path` reachability, equivalence criteria between `IsLiteralFlowConserved` and `IsProperFlowConserved`, and formalization notes counterexamples.
- [`StochasticValue.lean`](Papers/arxiv_2406_16010/StochasticValue.lean): Relatively complete second-stage recourse, `Module ℝ` linearity and LP convexity, Wait-and-See / EVPI bounds, dynamic-versus-static optimality dominance, and strict two-season dynamic savings.
- [`UncertaintyAndFFS.lean`](Papers/arxiv_2406_16010/UncertaintyAndFFS.lean): Four-week Poisson demand convolution, exact `setBernoulli` spoke and relay disruption probabilities, travel-time cost monotonicity, Heitsch–Römisch Kantorovich scenario-reduction duality, `1`-Wasserstein bridge, subset antitonicity, and Lipschitz recourse error bounds.
- [`Encoding.lean`](Papers/arxiv_2406_16010/Encoding.lean): Fixed-width Boolean block and unary-header serialization `encodeMSHCRPDecision` and injectivity proof `encodeMSHCRPDecision_injective`.
- [`Complexity.lean`](Papers/arxiv_2406_16010/Complexity.lean): Two-hop relay hub Karp reduction `setCoverToMSHCRP` from Set Cover and forward soundness proofs (`isCover_of_mem_setCoverRelay`, `isCover_of_mem_literal_setCoverRelay`).
- [`ComplexityReduction.lean`](Papers/arxiv_2406_16010/ComplexityReduction.lean): Reverse completeness (`setCoverToMSHCRP_mem_mshcrpDecisionLanguage_iff`, `setCoverToMSHCRP_mem_literalMSHCRPDecisionLanguage_iff`), polynomial-time array-machine computability (`computableInPolyTime_setCoverToMSHCRP`), and unconditional NP-hardness theorems (`mshcrpDecisionLanguage_isNPHard`, `literalMSHCRPDecisionLanguage_isNPHard`).
- [`MultiSeasonWitness.lean`](Papers/arxiv_2406_16010/MultiSeasonWitness.lean): Concrete five-node, two-season, two-scenario relay hub network witness (`southeastToyRelayProgram`) demonstrating joint non-vacuity and strict dynamic cost savings.
