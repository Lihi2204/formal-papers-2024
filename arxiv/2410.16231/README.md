# Formalization of *A Quantum Optimization Algorithm for Optimal Electric Vehicle Charging Station Placement for Intercity Trips* (`arXiv:2410.16231v3`)

## Formalization Notes

All entries below reference the compiled LaTeX source `main.tex` (`arXiv:2410.16231v3`, lines 1–1043), and every counterexample and amended theorem compiles under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

1. **Accessible-Set Distance Inequality (Section 3, `main.tex:115` vs. Section 6.1, `main.tex:299`)**
   - *Source text*: Section 3 (`main.tex:115`) defines $A_i^q$ as nodes after $i$ along $q$ within a distance *less than* $R$ (and $R/2$ from $O$ or to $D$).
   - *Discrepancy*: On the four-node corridor (`R = 100`, edge lengths `40, 70, 30`), node `4` lies at distance `70 + 30 = 100 = R` from node `2`, yet Section 6.1 (`main.tex:299`) reports $A_2^{corr} = \{3, 4\}$ (and the isolation-detection circuit relies on node `4` belonging to $A_2^{corr}$).
   - *Formal witness & repair*: `Papers.arxiv_2410_16231.corridor_strictAccessibleSet_node2_ne_table3` (`Corridor.lean`) proves that strict `< R` excludes `4` from $A_2^{corr}$, whereas the closed bound `≤ pairThreshold` in `accessibleSet` (`Defs.lean`) reproduces every accessible set of the corridor (`corridor_table3_accessibleSets`).

2. **Grover Diffuser Wire Scope (Section 6.2, `main.tex:419–439`; Algorithm 2, `main.tex:446`)**
   - *Source text & diagram*: The single-iteration Grover circuit diagram (Section 6.2, `main.tex:419–439`) draws the diffuser block $2|+^n\rangle\langle +^n| - I$ across the top three wires ($S_O$, $S_i$ bundle, $S_D$), whereas Algorithm 2 (`main.tex:446`) keeps $S_O = S_D = |1\rangle$ and measures/diffuses over the $n$ network-node qubits $S_1 \dots S_n$.
   - *Formal witness & repair*: `groverDiffuser_fullWire_boundary_leakage` (`GroverCSLP.lean`) proves that applying `groverDiffuser (n + 2)` to $|1\rangle \otimes |S\rangle \otimes |1\rangle$ places amplitude `2^(-(n+1)) ≠ 0` on configurations violating `S_O = 1` or `S_D = 1`; restricting the diffuser to `nodeSplitEquiv` (`cslpGroverIterateUnitary`) preserves `S_O = S_D = 1` with zero leakage (`cslpGroverIterateUnitary_boundary_invariant`, `cslpGroverIterateUnitary_pow_marked_prob`).

3. **Asymptotic Complexity Truncation $\mathcal{O}(1.4^{|\mathcal{N}|})$ (Section 1, `main.tex:85`)**
   - *Source text*: Section 1 (`main.tex:85`) states the computational complexity as $\mathcal{O}(1.4^{|\mathcal{N}|})$, whereas Algorithm 2 (`main.tex:446`) uses query budget $T_{\max} = 22.5\sqrt{2^{|\mathcal{N}|}} + 1.4|\mathcal{N}|$ with growth factor $\lambda = 8/7 \in (1, 4/3)$.
   - *Formal witness & repair*: `cslpAlgLambda_mem_bbht_interval` (`GroverCSLP.lean`) verifies $\lambda = 8/7 \in (1, 4/3)$ (with $1 - \frac{3}{4}\lambda > 0$); `sqrt_two_pow_not_bigO_one_point_four` proves $\sqrt{2^n}$ strictly outgrows `C * 1.4^n` for every `C` since $1.4 < \sqrt{2} \approx 1.4142$, while `cslpRuntimeBudget_theta_sqrt_two` proves the exact $\Theta((\sqrt{2})^n)$ bound.

4. **Section 4 NP-Hardness Formulation & Single-Edge Boundary Case (Theorem 1, `main.tex:148–189`)**
   - *Unconstrained connected-subgraph formulation (`main.tex:152`)*: Defining solutions merely as connected induced subgraphs $H$ of $G$ with $|V(H)| \le C$ (omitting mandatory edge-terminal inclusion $E \subseteq V(H)$) accepts any singleton $\{v\}$ whenever $|V| \ge 1$ and $C \ge 1$ (`mem_literalSection6CSLPLanguage_iff`, `literalSection6CSLPLanguage_inP`, and `conradLam_literal_claim_counterexample_K3` on $K_3$ in `Complexity.lean`).
   - *Single-edge boundary case (`|E| = 1`, `C = 0`)*: Even with terminal coverage, $G = K_2$ (`|E| = 1`, `C = 0`) admits the cost-`0` singleton $H = \{e\}$ while having no vertex cover of size `0` (`conradLam_single_edge_counterexample_K2`). Requiring `|E| ≥ 2` yields the sharp equivalence `conradLam_vertexCover_iff_of_two_edges` and unconditional $\mathrm{NP}$-completeness of both `terminalSteinerSubgraphLanguage` (`terminalSteinerSubgraphLanguage_isNPComplete` in `Complexity.lean`) and the Section 3 flow-refueling problem (`cslpLanguage_isNPComplete` in `CSLPComplexity.lean`).

5. **Logical Expression Origin Omission (Section 7, `main.tex:496`)**
   - *Source text*: The Boolean expression in Section 7 (`main.tex:496`) indexes $i \in \mathcal{N}_q$ rather than $i \in \mathcal{N}_q \cup \{O\}$ as in Constraint (2), allowing the empty station placement `S ≡ false` (with `S_O = S_D = true`) to satisfy `literalPhaseOracleFormula` on `corridorNetwork` despite failing Constraint (2) at $O$ (`corridor_literalPhaseOracleFormula_false_placement`, repaired in `repairedPhaseOracleFormula`, `Corridor.lean`).

## Source & Attribution

- **Title**: *A Quantum Optimization Algorithm for Optimal Electric Vehicle Charging Station Placement for Intercity Trips*
- **Author(s)**: Tina Radvand, Alireza Talebpour, Homa Khosravian
- **Copyright**: Copyright © 2026 Tina Radvand, Alireza Talebpour, Homa Khosravian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.16231 (`arXiv:2410.16231v3`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers Sections 1, 3–8, and Appendix A–C (`main.tex`, `arXiv:2410.16231v3`), proving every mathematical formulation, quantum gate and oracle circuit theorem, Grover/BBHT/GAS amplification analysis, NP-completeness reduction, and numerical network benchmark completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Five source-statement discrepancies in `arXiv:2410.16231v3` (spanning the Section 3 range boundary convention, Section 6.2 Grover diffuser wire scope, Section 1 `O(1.4^{|N|})` truncation, Section 4 Conrad–Lam connected-subgraph formulation and single-edge boundary case, and Section 7 logical expression origin omission) are formally witnessed via counterexample theorems and repaired in companion theorems logged in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Formalized Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2410_16231/Defs.lean) | Sec. 3, Eqs. (1)–(5), App. B Table 2 | `ExtNode`, `TripPath`, `TransportationNetwork`, `accessibleSet`, `MeetsCoverageInequality`, `IsIsolatedNode`, `IsFeasiblePlacement`, `IsOptimalPlacement` |
| [`Corridor.lean`](Papers/arxiv_2410_16231/Corridor.lean) | Sec. 3 round-trip argument, Sec. 6.1 corridor, Sec. 7 | `IsRefuelingChain`, `isFeasiblePlacement_iff_forall_exists_refuelingChain`, `literalPhaseOracleFormula`, `repairedPhaseOracleFormula`, `checkTripHalfRange`, `corridorNetwork`, `corridor_table3_accessibleSets`, `corridor_optimal_stationCount_eq_two` |
| [`CentralIllinois.lean`](Papers/arxiv_2410_16231/CentralIllinois.lean) | Sec. 7 (`main.tex:460–585`) | `illinoisNetwork`, `illinoisTrip_is_shortest_walk`, `illinois_lincoln_hub_witness`, `illinois_no_feasible_le_two`, `illinois_optimal_iff`, `illinois_table4_suboptimal_four_stations`, `illinois_seven_trials_prob_gt_99_percent` |
| [`QuantumGates.lean`](Papers/arxiv_2410_16231/QuantumGates.lean) | Sec. 5, Alg. 1, App. A | `sum_qudit_bornProb_eq_one_iff`, `hadamardWire`, `allHadamard`, `cnotOp_ctrl_false`, `cnotOp_ctrl_true`, `dyadicPhaseWire`, `bitOracleUnitary_phaseKickback`, `groverDiffuser`, `groverIterate_pow_uniformState`, `groverNearPeakSteps_le_ceil_sqrt`, `bbht_avg_marked_prob_ge_quarter`, `gasStepUpdate`, `durrHoyerBudget` |
| [`OracleCircuit.lean`](Papers/arxiv_2410_16231/OracleCircuit.lean) | Sec. 6.1 (`main.tex:242–385`) | `RegSpace`, `SinglePathWire`, `singlePathInitUnitary_ket_zero`, `detectNodeIsolationPerm`, `labelingUnitary`, `restorationUnitary_eq_symm`, `singlePathValidCircuit_ket`, `NetworkValidWire`, `networkValid_qubitCount`, `networkValidUnitary_ket` |
| [`StationCounting.lean`](Papers/arxiv_2410_16231/StationCounting.lean) | Sec. 6.2 (`main.tex:387–441`) | `allDyadicPhase_ket_stationCount`, `qpeStationCountUnitary_prodRegState`, `activeAncilla_stationCount_le_clog`, `integerComparatorUnitary_stationCount`, `diffuserCircuitUnitary`, `diffuserCoreUnitary_eq_neg_reflect_ket_false`, `groverDiffuser_eq_neg_of_inner_eq_zero` |
| [`GroverCSLP.lean`](Papers/arxiv_2410_16231/GroverCSLP.lean) | Sec. 6.2 (`main.tex:419–463`), Alg. 2, Sec. 1 runtime bound | `diffuserCircuitUnitary_eq_neg_groverDiffuser`, `card_cslpGroverWire`, `cslpGroverIterateUnitary_embeddedState`, `cslpGroverIterateUnitary_pow_marked_prob`, `groverDiffuser_fullWire_boundary_leakage`, `cslpGroverIterateUnitary_boundary_invariant`, `cslpAlgStep_feasible`, `cslpAlgLambda_mem_bbht_interval`, `sqrt_two_pow_not_bigO_one_point_four`, `cslpRuntimeBudget_theta_sqrt_two` |
| [`TwoEdgeVertexCover.lean`](Papers/arxiv_2410_16231/TwoEdgeVertexCover.lean) | Auxiliary sharp $|E| \ge 2$ Vertex Cover reduction | `HasTwoDistinctEdges`, `twoEdgeVertexCoverLanguage`, `padTwoDisjointEdges`, `twoEdgeVertexCoverLanguage_isNPComplete` |
| [`TerminalSteiner.lean`](Papers/arxiv_2410_16231/TerminalSteiner.lean) | Carrier, encoding, & NP membership for Sec. 4 | `TerminalSteinerInstance`, `encodeTerminalSteiner`, `terminalSteinerSubgraphLanguage`, `terminalSteinerSubgraphLanguage_inNP` |
| [`Complexity.lean`](Papers/arxiv_2410_16231/Complexity.lean) | Sec. 4, Theorem 1 (`main.tex:148–189`) | `literalSection6CSLPLanguage_inP`, `conradLamGraph_card_edgeFinset`, `conradLam_literal_claim_counterexample_K3`, `conradLam_single_edge_counterexample_K2`, `conradLam_vertexCover_iff_of_two_edges`, `terminalSteinerSubgraphLanguage_isNPComplete` |
| [`CSLPComplexity.lean`](Papers/arxiv_2410_16231/CSLPComplexity.lean) | Sec. 3 CSLP & Sec. 4 Theorem 1 link | `CSLPDecisionInstance`, `cslpLanguage`, `cslpLanguage_inNP`, `vertexCoverToCSLP`, `cslpLanguage_isNPHard`, `cslpLanguage_isNPComplete`, `inP_cslpLanguage_iff_eq` |
