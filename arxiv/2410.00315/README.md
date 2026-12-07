# Formalization of *Lattice-Valued Bottleneck Duality*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Lattice-Valued Bottleneck Duality* (`arXiv:2410.00315v1`, September 2024)
by Robert Ghrist, Julian Gould, and Miguel Lopez.

All formalizations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using shared carriers from `Mathlib`, `TauCeti`, and
`PaperLib`. Three mathematical discrepancies discovered in the source preprint are documented
with compiling counterexamples and adjusted formulations in
`## Formalization Notes`.

## Formalization Notes

The following mathematical discrepancies were identified while formalizing
`main.tex` (`arXiv:2410.00315v1`, *Lattice-Valued Bottleneck
Duality* by Robert Ghrist, Julian Gould, and Miguel Lopez) in Lean 4 under standard Lean axioms.
All three discrepancies hold under the exact standing assumptions of the compiled preprint and are
accompanied by compiling counterexamples and sharp amended theorems.

### 1. Section 1.1, Theorem 1 (MFMC, `main.tex:75-97`): Gross vs. Net Flow Value Without `IsSource`

- **Source statement**: Defines the value of a feasible flow $\phi : E \to \mathbb{R}^+$ as the gross
  outflow $\mathrm{val}(\phi) = \sum_{v : (s,v) \in E} \phi(s,v)$ and states
  $\max_{\phi \in \Phi} \mathrm{val}(\phi) = \min_{C \in \mathcal{C}} \mathrm{cap}(C)$ assuming
  only that $G = (V, E)$ is a finite connected loopless directed graph without parallel edges and
  $s \neq t \in V$ (without requiring $G$ to be acyclic or requiring $s$ to have no incoming arcs).
- **Note**: When $s$ has incoming arcs, cyclic flow returning to $s$ can increase gross
  outflow at $s$ above the minimum $s$-$t$ cut capacity even on an oriented graph without
  anti-parallel edges.
- **Counterexample (`Papers/arxiv_2410_00315/ClassicalDuality.lean`)**:
  `counterexample_mfmc_gross_outflow` exhibits a 4-vertex strongly connected loopless oriented
  digraph (`Fin 4`, `s = 0`, `t = 3`, arcs `(0, 1)`, `(1, 2)`, `(2, 0)`, `(2, 3)`, `(3, 1)`) with
  strictly positive capacities and a valid non-negative conserved flow (`phi (0, 1) = 2`,
  `phi (1, 2) = 2`, `phi (2, 0) = 2`, `phi (2, 3) = 0`, `phi (3, 1) = 0`) whose gross outflow is
  `2`, strictly exceeding the cut capacity `1` of `STCut.ofLeft _ {0, 1, 2}`.
- **Repairs**:
  - `classical_mfmc_net` and `classical_mfmc_net_isGreatest`: proves the equality for **net**
    outflow `netVal φ = grossVal φ - ∑ u, φ(u, s)` on arbitrary finite loopless digraphs.
  - `classical_mfmc_of_isSource` and `classical_mfmc_flowNetwork`: proves the equality for
    **gross** outflow under the hypothesis `D.IsSource s` (as satisfied by every `FlowNetwork` in
    Definition 1).

### 2. Section 2.1, Equation (3) (`main.tex:203-207`) and Proof Step in Equation (4) (`main.tex:214-224`)

- **Source statement**: Claims that for every distributive lattice $L$, finite index sets $I, J$,
  and finite array $\{a_{i,j}\} \subset L$,
  $$\bigwedge_{i \in I} \bigvee_{j \in J} a_{i,j} = \bigvee_{j \in J} \bigwedge_{i \in I} a_{i,j},$$
  and cites this identity for the third equality of Equation (4):
  $$\bigwedge_{C \in \mathcal{C}} \bigvee_{P \in \mathcal{P}} a_{C,P} = \bigvee_{P \in \mathcal{P}} \bigwedge_{C \in \mathcal{C}} a_{C,P}$$
  where $a_{C,P} = \bigvee_{e \in C \cap P} c(e)$.
- **Note**: In general distributive lattices, finite meets distribute over finite joins only
  when indexed over choice functions $g \in J^I$ ($\bigwedge_{i \in I} \bigvee_{j \in J} a_{i,j} =
  \bigvee_{g: I \to J} \bigwedge_{i \in I} a_{i,g(i)}$), not with a single constant index $j \in J$
  on the right-hand side.
- **Counterexample (`Papers/arxiv_2410_00315/BottleneckDuality.lean`)**:
  `counterexample_unindexed_inf_sup_bool` shows on $L = \mathrm{Bool}$, $I = J = \mathrm{Fin}\, 2$,
  and $a_{i,j} = (i == j)$ that the LHS is `true` while the RHS is `false`.
- **Repairs**:
  - `Finset.inf'_sup'` (`PaperLib/Order/Lattice/RingOfSets.lean`) proves the complete finite
    choice-function distributive law.
  - `lattice_bottleneck_strong_duality` (`Papers/arxiv_2410_00315/BottleneckDuality.lean`) applies
    `Finset.inf'_sup'` directly to cut-arc choice functions `g : ∀ C ∈ N.cuts, C.arcs` and extracts
    a simple $s$-$t$ path contained in `{g C | C ∈ N.cuts}` via
    `exists_stPath_arcSet_subset_of_forall_cut`, proving Theorem 3 without relying on
    Equation (3).
  - `lattice_bottleneck_strong_duality_chain` (`Papers/arxiv_2410_00315/BottleneckDuality.lean`)
    confirms that all four expressions in Equation (4) remain equal unconditionally via
    `lattice_bottleneck_duality`, `N.exists_path_of_arc`, and
    `STPath.exists_isMinimal_cut_inter_eq_singleton`.

### 3. Section 4.1, Theorem 7 (Equation (6), `main.tex:505-578`) and Section 4.2 (Sections 4.2.1–4.2.2, Example 4)

- **Source statement**: Claims that for every finite partially ordered set $(X, \leq_X)$ and weight
  function $c : X \to L$ valued in a distributive lattice $L$,
  $$\bigvee_{\kappa \in \mathcal{X}} \bigwedge_{x \in \kappa} c(x) = \bigwedge_{A \in \mathcal{A}} \bigvee_{x \in A} c(x),$$
  where $\mathcal{X}$ is the set of maximal chains and $\mathcal{A}$ is the set of maximal
  antichains of $X$. The proof relies on Correspondence 2 (`main.tex:545-554`), asserting a
  bijection between maximal antichains $A \in \mathcal{A}$ and minimal $E_X$-cuts $C$ via
  $A_C = \{u \in X \mid \exists v,\ (u, v) \in E_C\}$.
- **Note**: Minimal $E_X$-cuts correspond bijectively to **minimal maximal-chain
  transversals** (minimal subsets of $X$ intersecting every maximal chain of $X$), not maximal
  antichains. All maximal antichains are maximal-chain transversals (and vice versa, all minimal
  maximal-chain transversals are maximal antichains) if and only if the poset is free of induced
  $N$-subposets: on a general finite poset $X$, a maximal antichain need not be a
  maximal-chain transversal (so even the weak inequality $\mathrm{LHS} \leq \mathrm{RHS}$ can
  fail), and conversely a minimal maximal-chain transversal need not be an antichain. Equality holds
  over all distributive weightings $c : X \to L$ if and only if every minimal maximal-chain
  transversal is a maximal antichain and every maximal antichain meets every maximal chain—that is,
  precisely when $X$ is **$N$-free** (equivalently series-parallel).
- **Counterexamples (`Order.NPoset`: $0 < 2$, $1 < 2$, $1 < 3$)**:
  - **Failure of weak inequality (`LHS ≤ RHS`) and equality**: Maximal chains of `Order.NPoset`
    are $\{0, 2\}$, $\{1, 2\}$, and $\{1, 3\}$, while $A = \{0, 3\}$ is a maximal antichain
    disjoint from $\{1, 2\}$ (and $\{1, 2\}$ is a non-antichain minimal maximal-chain
    transversal). Assigning weight `true` / `2` to $\{1, 2\}$ and `false` / `1` to $\{0, 3\}$
    gives $\mathrm{LHS} = \mathrm{true} > \mathrm{false} = \mathrm{RHS}$
    (`counterexample_weighted_dilworth_nPoset_bool`) and $\mathrm{LHS} = 2 > 1 = \mathrm{RHS}$
    (`counterexample_weighted_dilworth_nPoset_real` in `Papers/arxiv_2410_00315/WeightedDilworth.lean`).
  - **Failure of Correspondence 2**: `nPoset_correspondence2_not_antichain`
    (`Papers/arxiv_2410_00315/WeightedDilworth.lean`) proves that for the maximal antichain
    $A = \{0, 3\}$, the associated cut `C_A = antichainCut A` is minimal (`C_A.IsMinimal`) and uses
    only arcs in $E_X$ (`e.1.1 ≠ .source`), yet its crossing-arc tail-set
    $A_{C_A} = \{0, 1, 3\}$ is not an antichain because $1 < 3$.
  - **Organizational poset (Example 4)**: `not_isNFree_orgRole`
    (`Papers/arxiv_2410_00315/SurvivalLattice.lean`) and `orgRole_exists_competency_duality_failure`
    (`Papers/arxiv_2410_00315/DilworthApplications.lean`) show that the 9-role organizational poset
    `OrgRole` contains an induced $N$-subposet ($\{\mathrm{QA}, \mathrm{SD}, \mathrm{PM},
    \mathrm{CTO}\}$), so maximal-antichain duality fails for other competency tables on `OrgRole`,
    even though the specific competency table `orgCompetency` satisfies the equality
    `maxChainMinWeight orgCompetency = {Competency.EM} = minAntichainMaxWeight orgCompetency`
    (`orgCompetency_example`).
- **Repairs**:
  - `weighted_dilworth_transversal_duality` (`Papers/arxiv_2410_00315/WeightedDilworth.lean`):
    unconditional bottleneck Dilworth duality over `minChainTransversalsFinset X` for **every**
    nonempty finite poset $X$ and distributive lattice $L$.
  - `lattice_weighted_dilworth_of_isNFree`, `lattice_weighted_dilworth_of_isSeriesParallel`, and
    `lattice_weighted_dilworth_forall_iff_isNFree` (`Papers/arxiv_2410_00315/WeightedDilworth.lean`,
    via `Order.isNFree_iff_maxChain_maxAntichain_blocker` and `Order.isSeriesParallel_iff_isNFree`
    in `PaperLib/Order/SeriesParallel/Recognition.lean`): proves maximal-antichain bottleneck
    Dilworth duality for every $N$-free (equivalently series-parallel) finite poset, and proves
    that $N$-freeness is both necessary and sufficient.
  - Section 4.2 repairs (`Papers/arxiv_2410_00315/DilworthApplications.lean`): provides both the
    unconditional minimal-necessary-set forms (`weakest_link_reliability_transversal_duality`,
    `organizational_competency_transversal_duality`) and the sharp $N$-free maximal-antichain
    forms (`weakest_link_reliability_duality_of_isNFree`,
    `organizational_competency_duality_of_isNFree`).

## Source & Attribution

- **Title**: *Lattice-Valued Bottleneck Duality*
- **Author(s)**: Robert Ghrist, Julian Gould, Miguel Lopez
- **Copyright**: Copyright © 2024 Robert Ghrist, Julian Gould, Miguel Lopez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.00315 (`arXiv:2410.00315v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Reusable upstream prerequisites added**:
  - `PaperLib.Order.Lattice.RingOfSets`: finite distributive choice-function interchange (`Finset.inf'_sup'`, `Finset.sup'_inf'`) and Birkhoff/Stone ring-of-sets representation (`Order.isDistribLattice_iff_exists_sublattice_set`).
  - `PaperLib.Order.SeriesParallel.Recognition`: characterization of finite series-parallel posets as $N$-free posets (`Order.isSeriesParallel_iff_isNFree`) and exact equality between minimal maximal-chain transversals and maximal antichains (`Order.isNFree_iff_maxChain_maxAntichain_blocker`).
- **Formalization notes handled explicitly**:
  - Section 1.1 (Theorem 1): gross-outflow formulation requires `D.IsSource s` (or net outflow); counterexample without `IsSource` and both sharp theorems proved in `ClassicalDuality.lean`.
  - Section 2.1 (Equation (3)): unindexed finite inf-sup interchange fails even on `Bool`; choice-function repair proved via `Finset.inf'_sup'`, establishing Theorem 3 and Equation (4) unconditionally.
  - Section 4.1 (Theorem 7) & Section 4.2 (Sections 4.2.1–4.2.2, Example 4): maximal-antichain bottleneck Dilworth duality fails on non-$N$-free posets such as `Order.NPoset` (and `OrgRole`); unconditional duality holds over minimal maximal-chain transversals, and maximal-antichain duality holds for all distributive weightings if and only if the poset is $N$-free / series-parallel.

## Module Map

| Module | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2410_00315/Defs.lean` | §1.2 (Definition 1), §2.1, §3.1 | `Arc`, `STCut`, `STCut.IsMinimal`, `STPath`, `FlowNetwork`, `pathBottleneck`, `cutBottleneckCap`, `LatticeFlow`, `LatticeFlowBot` |
| `Papers/arxiv_2410_00315/ClassicalDuality.lean` | §1.1 (Theorems 1–2), §1.2 (Equation (1)) | `classical_mfmc_net`, `classical_mfmc_of_isSource`, `counterexample_mfmc_gross_outflow`, `classical_bottleneck_duality_real`, `isModularLattice_of_isDistribLattice` |
| `Papers/arxiv_2410_00315/BottleneckDuality.lean` | §2.1 (Theorem 3, Equations (2)–(4), Remark 1) | `maxPathBottleneck`, `minCutBottleneckCap`, `lattice_bottleneck_weak_duality`, `lattice_bottleneck_strong_duality`, `lattice_bottleneck_duality`, `lattice_bottleneck_strong_duality_chain`, `counterexample_unindexed_inf_sup_bool`, `bottleneck_duality_with_dead_ends` |
| `Papers/arxiv_2410_00315/BottleneckCounterexamples.lean` | §2.2 (Examples 1–2, Figure 1, Corollary 4) | `pentagonFlowNetwork`, `pentagon_bottleneck_duality_fails`, `diamondFlowNetwork`, `diamond_bottleneck_duality_fails`, `bottleneck_duality_forall_iff_isDistribLattice` |
| `Papers/arxiv_2410_00315/OptimalExistence.lean` | §2.2 (Example 3, Figure 2) | `seriesTwoFlowNetwork`, `optimal_path_no_optimal_cut_example`, `parallelTwoFlowNetwork`, `optimal_cut_no_optimal_path_example`, `no_optimal_path_and_no_optimal_cut_example` |
| `Papers/arxiv_2410_00315/BottleneckFlows.lean` | §2.3 (Sections 2.3.1–2.3.3, Theorem 5), §3 (Theorem 6, Remark 2, Section 3.2.1) | `supply_chain_resource_duality`, `birkhoff_ring_of_sets_iff`, `packaging_safety_duality`, `ComplianceInterval`, `regulatory_compliance_duality`, `lattice_bottleneck_max_flow_min_cut`, `bottleneck_max_flow_min_cut_with_dead_ends`, `secure_information_flow_duality` |
| `Papers/arxiv_2410_00315/SurvivalLattice.lean` | §4.2 (Sections 4.2.1–4.2.2, Example 4) | `AssemblyItem`, `assemblyPartialOrder`, `SurvivalFunction`, `rationalSurvival`, `OrgRole`, `Competency`, `orgCompetency`, `isMaxChain_orgRole_iff`, `not_isNFree_orgRole`, `orgCompetency_chain_eq_antichain` |
| `Papers/arxiv_2410_00315/WeightedDilworth.lean` | §4.1 (Theorem 7, Equation (6)) | `maxChainMinWeight`, `minAntichainMaxWeight`, `minTransversalMaxWeight`, `weighted_dilworth_transversal_duality`, `lattice_weighted_dilworth_of_isNFree`, `lattice_weighted_dilworth_forall_iff_isNFree`, `counterexample_weighted_dilworth_nPoset_bool`, `nPoset_correspondence2_not_antichain` |
| `Papers/arxiv_2410_00315/DilworthApplications.lean` | §4.2 (Sections 4.2.1–4.2.2, Example 4) | `weakest_link_reliability_transversal_duality`, `weakest_link_reliability_duality_of_isNFree`, `weakest_link_reliability_nonattainment_example`, `organizational_competency_transversal_duality`, `organizational_competency_duality_of_isNFree`, `orgCompetency_example`, `orgRole_exists_competency_duality_failure` |
