# Underground Freight Transportation for Package Delivery in Urban Environments

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Underground Freight Transportation for Package Delivery in Urban Environments* by Sarah Powell, Ann Melissa Campbell, and Mojtaba Hosseini (`arXiv:2405.04618v1`, `template.tex`).

## Source & Attribution

- **Title**: *Underground Freight Transportation for Package Delivery in Urban Environments*
- **Author(s)**: Sarah Powell, Ann Melissa Campbell, Mojtaba Hosseini
- **Copyright**: Copyright © 2024 Sarah Powell, Ann Melissa Campbell, Mojtaba Hosseini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04618 (`arXiv:2405.04618v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100% of the mathematical definitions, models, valid inequalities, and propositions** in `template.tex` (`arXiv:2405.04618v1`, Sections 3–4, Eq. (1)–(23), and Propositions 1–4). Every theorem is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or conditional conjecture hypotheses.

Two clarifying formalization notes for Section 4 are documented with compiling standard-Lean-axiom counterexamples in [Formalization Notes](#formalization-notes) and [`ValidInequalities.lean`](Papers/arxiv_2405_04618/ValidInequalities.lean):

- Literal Eq. (17) (`template.tex:306`) and its MIP $\leftrightarrow$ cut-augmented Master Program equivalences require `0 ≤ I.maxLoad` and `I.demand i ≤ I.maxLoad` (otherwise `Mhat = ∅` or an oversized singleton `Mhat = {i}` yields `0 ≤ -2` or `0 ≤ -1`; see `not_satisfiesCapacityCuts_of_maxLoad_neg` and `singleHeavyMicrohub_refutes_literal_capacityCut`). We also prove the equivalence unconditionally in `I.demand i` via the repaired cut `SatisfiesRepairedCapacityCuts`.
- Forward Eq. (17) and Proposition 4 / Eq. (19) (`template.tex:321–330`) rely on Table 1's nonnegative daily package demand convention (`0 ≤ I.demand i`, `template.tex:179`), failing if negative demands (`template.tex:236`) are allowed (`negDemandChain_refutes_capacityCut_and_depotVI`).

The remaining sections of `template.tex`—Sections 1–2 (introduction and literature review), Section 5 (Chicago/New York City Gurobi experiments), and the subsequent cost-analysis and conclusions sections, together with 13 illustrative/empirical plots and maps whose image files are not bundled in `arXiv:2405.04618v1`—contain no additional mathematical theorems or proofs.

## Module Map & Mathematical Correspondence

| Module | Source correspondence | Main formalized declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2405_04618.lean`](Papers/arxiv_2405_04618/) | Umbrella export (`arXiv:2405.04618v1`) | Re-exports all seven modules of `Papers.arxiv_2405_04618` |
| [`Defs.lean`](Papers/arxiv_2405_04618/Defs.lean) | Section 3.1–3.2 (Problem description and Model formulation), Eq. (1)–(11) | `Node`, `UFTInstance`, `UFTSolution`, `UFTInstance.objective`, `UFTInstance.IsFeasible`, `UFTInstance.IsOptimal`, `UFTInstance.toDigraph`, `UFTInstance.toSimpleGraph`, `twoDepotBenchmarkUFT_exists_isOptimal` |
| [`LoadingWindows.lean`](Papers/arxiv_2405_04618/LoadingWindows.lean) | Section 3.1 (`template.tex:150`), Proposition 2 (`template.tex:240–262`), Section 5.1.2 (`template.tex:434`) | `headwayCapacity`, `UFTInstance.withLoadingCapacity`, `UFTInstance.windowScaled`, `UFTInstance.windowScaled_isFeasible_iff`, `UFTInstance.windowScaled_isOptimal_iff`, `UFTInstance.proposition_two_loading_windows`, `UFTInstance.proposition_two_exists_isOptimal` |
| [`ForestStructure.lean`](Papers/arxiv_2405_04618/ForestStructure.lean) | Proposition 3 (`template.tex:264–269`), Eq. (13)–(14) | `UFTInstance.sum_flow_net_in_subset`, `UFTInstance.sum_depot_outflow_eq_y`, `UFTInstance.x_le_y_tail`, `UFTInstance.sum_arcs_eq_sum_nodes_sub_numDepots`, `UFTInstance.no_directed_cycle_of_isFeasible`, `UFTInstance.isOutForest_of_isFeasible`, `UFTInstance.isAcyclic_toSimpleGraph_of_isFeasible`, `UFTInstance.proposition_three_optimal_is_forest` |
| [`DecompositionAndCuts.lean`](Papers/arxiv_2405_04618/DecompositionAndCuts.lean) | Section 4.1–4.2.1 (Model decomposition and Feasibility cuts), MP Eq. (4)–(7) and Eq. (12)–(16), cuts Eq. (17)–(18) | `MPSolution`, `UFTInstance.IsMPFeasible`, `UFTInstance.SatisfiesCapacityCuts`, `UFTInstance.SatisfiesRepairedCapacityCuts`, `UFTInstance.SatisfiesConnectivityCuts`, `UFTInstance.isMPRepairedCutFeasible_iff_exists_isFeasible`, `UFTInstance.isMPRepairedCutOptimal_iff_exists_isOptimal`, `UFTInstance.isMPCutFeasible_iff_exists_isFeasible`, `UFTInstance.isMPCutOptimal_iff_exists_isOptimal` |
| [`ValidInequalities.lean`](Papers/arxiv_2405_04618/ValidInequalities.lean) | Section 4.2.2–4.3 (Proposition 4, Eq. (19)–(23), `template.tex:315–373`), [Formalization Notes](#formalization-notes) | `UFTInstance.depotCapacityCutSet`, `UFTInstance.depotCapacityCrossingCount`, `UFTInstance.proposition_four_depotCapacityVI`, `UFTInstance.depotConnectivityVI_of_isFeasible`, `UFTInstance.twoCycleCut_of_isFeasible`, `UFTInstance.totalDemandCap_of_isFeasible`, `UFTInstance.isForest_of_mp_numDepots_components`, `twoDepotBenchmarkUFT_mpCutOptimal`, `singleHeavyMicrohub_refutes_literal_capacityCut`, `negDemandChain_refutes_capacityCut_and_depotVI` |
| [`DecisionProblem.lean`](Papers/arxiv_2405_04618/DecisionProblem.lean) | Section 3.3 (Proposition 1 decision language setup) | `UFTDecisionInstance`, `UFTDecisionInstance.toUFTInstance`, `uftDecisionLanguage`, `uftDecisionFlatList`, `encodeUFTDecision`, `encodeUFTDecision_injective`, `exists_mem_and_not_mem_uftDecisionLanguage` |
| [`NPHardness.lean`](Papers/arxiv_2405_04618/NPHardness.lean) | Proposition 1 (Section 3.3, `template.tex:227–238`) | `rootedKCTToUFT`, `rootedKCTToUFT_mem_iff`, `computableInPolyTime_rootedKCTToUFT`, `embedToKCT`, `retractFromKCT`, `polyTimeManyOneReducible_rootedKCT_uftDecision`, `isNPHard_uftDecision_of_isNPHard_rootedKCT`, `proposition_one_uftDecision_isNPHard` |

### Shared Foundations Added

- `PaperLib.Computability.Complexity.RootedKCT`: defines the canonical Rooted $k$-Cardinality Tree problem (`Computability.RootedKCTInstance`, `Computability.ValidKCTEdge`, `Computability.rootedKCTLanguage`), its prefix-free binary encoding and polynomial-time field extractors, and an unconditional proof of $\mathrm{NP}$-hardness (`Computability.isNPHard_rootedKCT`) via Karp reduction from Exact Cover by 3-Sets under standard Lean axioms.
- Reuses `PaperLib.Combinatorics.Digraph.OutForest` and `PaperLib.Combinatorics.Digraph.Components` for directed out-forest and weakly connected component graph theory.

## Verification

Verified under Lean `v4.36.0` (`warningAsError = true`):

```bash
lake build PaperLib.Computability.Complexity.RootedKCT
lake exe runLinter --no-build PaperLib.Computability.Complexity.RootedKCT
lake exe module-system Papers.arxiv_2405_04618 PaperLib.Computability.Complexity.RootedKCT
lake exe axioms --module Papers.arxiv_2405_04618 PaperLib.Computability.Complexity.RootedKCT
```

## Formalization Notes

Source: Sarah Powell, Ann Melissa Campbell, and Mojtaba Hosseini, *Underground Freight Transportation for Package Delivery in Urban Environments* (`arXiv:2405.04618v1`, `template.tex`).

### 1. Capacity Feasibility Cuts Eq. (17) on Oversized Microhubs and Negative Depot Capacity (`template.tex:306`, `template.tex:293–314`)

Equation (17) (`template.tex:306`) states:

$$\sum_{(i,j) \in \mathcal{A}' \cap \hat{\mathcal{M}} \times \hat{\mathcal{M}}} x_{ij} \le |\hat{\mathcal{M}}| - 2 \qquad \forall \hat{\mathcal{M}} \subseteq \mathcal{M} : \sum_{i \in \hat{\mathcal{M}}} P_i > P_{\max}.$$

In Section 4.2.1 (`template.tex:293–314`), the cut-augmented Master Program (MP with Eq. (17) and Eq. (18)) is presented as an exact reformulation of the $n_d$-UFT MIP without explicitly requiring $P_{\max} \ge 0$ or $P_i \le P_{\max}$ for every microhub $i \in \mathcal{M}$. When these conditions are omitted, literal Eq. (17) can render even feasible MIP instances infeasible:

- **Negative capacity ($P_{\max} < 0$)**: Taking $\hat{\mathcal{M}} = \emptyset$ gives $\sum_{i \in \emptyset} P_i = 0 > P_{\max}$ and forces $0 \le |\emptyset| - 2 = -2$, which no `MPSolution` can satisfy (`Papers.arxiv_2405_04618.not_satisfiesCapacityCuts_of_maxLoad_neg`).
- **Single oversized microhub ($P_{i_0} > P_{\max}$)**: Even when $P_{\max} \ge 0$ and $P_i > 0$ for all $i \in \mathcal{M}$, if a single unservable microhub $i_0$ has $P_{i_0} > P_{\max}$ while another microhub is servable, taking $\hat{\mathcal{M}} = \{i_0\}$ forces $0 \le 1 - 2 = -1$. On `singleHeavyMicrohubInstance` ($\mathcal{M} = \{0, 1\}$, $\mathcal{H} = \{0\}$, $n_d = 1$, $P = (10, 3)$, $P_{\max} = 5$, $\mathcal{A}' = \{(\mathrm{depot}\,0, \mathrm{microhub}\,1)\}$), `singleHeavyMicrohubSolution` is MIP-optimal (`objective = 3`), yet **no** `MPSolution` satisfies `SatisfiesCapacityCuts` (`Papers.arxiv_2405_04618.singleHeavyMicrohub_refutes_literal_capacityCut`, proved strictly under standard Lean axioms).

**Formalization resolution**:
1. The exact literal equivalence theorems (`UFTInstance.satisfiesCapacityCuts_toMPSolution_of_isFeasible`, `UFTInstance.isMPCutFeasible_iff_exists_isFeasible`, `UFTInstance.isMPCutOptimal_iff_exists_isOptimal`) explicitly include `0 ≤ I.maxLoad` and `∀ i, I.demand i ≤ I.maxLoad` (together with `∀ i, 0 ≤ I.demand i`; see Note 2). Notice that the reverse soundness direction (`UFTInstance.exists_flow_isFeasible_of_isMPCutFeasible`) needs no extra parameters because literal Eq. (17) at $\hat{\mathcal{M}} = \emptyset$ and $\{i\}$ already enforces `0 ≤ I.maxLoad` and `m.y (Node.microhub i) = 0` whenever `I.maxLoad < I.demand i`.
2. We also provide the sharp repaired predicate `UFTInstance.SatisfiesRepairedCapacityCuts`, which enforces `0 ≤ I.maxLoad`, `I.maxLoad < I.demand i → m.y (Node.microhub i) = 0`, and Eq. (17) on subsets with `2 ≤ Mhat.card`, yielding exact MIP $\leftrightarrow$ MP equivalence without `I.demand i ≤ I.maxLoad` (`UFTInstance.isMPRepairedCutFeasible_iff_exists_isFeasible`, `UFTInstance.isMPRepairedCutOptimal_iff_exists_isOptimal`).

### 2. Implicit Nonnegativity of Microhub Demands $P_i \ge 0$ in Eq. (17) and Proposition 4 / Eq. (19) (`template.tex:179, 236, 306, 321–330`)

Table 1 (`template.tex:179`) defines $P_i$ as the *"Number of packages to be delivered to microhub $i \in \mathcal{M}$ per day"* (so $P_i \ge 0$ in the physical model), while the NP-hardness reduction note in Proposition 1 (`template.tex:236`) discusses flipping weights to create negative $P_i$ values. In `Defs.lean`, `UFTInstance.demand : M → ℝ` allows arbitrary signed real demands.

When negative microhub demands are permitted—even under $P_{\max} \ge 0$ and $P_i \le P_{\max}$ for every $i \in \mathcal{M}$—both Eq. (17) (`template.tex:306`) and Proposition 4 / Depot Capacity VI Eq. (19) (`template.tex:321–330`) can fail on feasible MIP solutions:

- On `negDemandChainInstance` ($\mathcal{M} = \{0, 1, 2\}$, $\mathcal{H} = \{0\}$, $n_d = 1$, $P = (5, 5, -3)$, $P_{\max} = 7$, chain $\mathrm{depot}\,0 \to 0 \to 1 \to 2$), `negDemandChainSolution` is MIP-feasible, yet for $\hat{\mathcal{M}} = \{0, 1\}$ and $\hat{h} = 0$, $\sum_{i \in \hat{\mathcal{M}}} P_i = 10 > 7 = P_{\max}$ while the subset contains $1 > 0 = |\hat{\mathcal{M}}| - 2$ internal arcs (refuting `SatisfiesCapacityCuts` and `SatisfiesRepairedCapacityCuts`) and Eq. (19) has $z = 0$ crossing arcs and left-hand side $10 > 7$ (`Papers.arxiv_2405_04618.negDemandChain_refutes_capacityCut_and_depotVI`, proved strictly under standard Lean axioms).

**Formalization resolution**: Forward capacity-cut theorems and `UFTInstance.proposition_four_depotCapacityVI` explicitly include `(hDemNonneg / hDem : ∀ i : M, 0 ≤ I.demand i)` in accordance with Table 1 (`template.tex:179`). (In Proposition 1's NP-hardness reduction in `NPHardness.lean`, Rooted KCT weights are shifted by $M = \sum w_v + 1$ so all microhub demands remain positive.)
