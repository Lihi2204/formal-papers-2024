# The Strength of Flow Refueling Location Problem Formulations and an Extension to Cyclic Routing (`arXiv:2409.04554v2`)

Lean 4 formalization of all mathematical definitions, formulations, propositions, lemmas, worked examples, and routing/separation algorithms from Sections 2–4 of `arXiv:2409.04554v2`, verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and all declarations inside `namespace Papers.arxiv_2409_04554`. Five minor discrepancies in the source text are documented with formal counterexamples and repaired statements in [Formalization Notes](#formalization-notes). (Appendix A, `sec_detailed_results` in `main.tex:1430-1573`, contains computational experiment tables only.)

## Source & Attribution

- **Title**: *The Strength of Flow Refueling Location Problem Formulations and an Extension to Cyclic Routing*
- **Author(s)**: Nagisa Sugishita, Margarida Carvalho, Ribal Atallah
- **Copyright**: Copyright © 2025 Nagisa Sugishita, Margarida Carvalho, Ribal Atallah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04554 (`arXiv:2409.04554v2`); DOI: https://doi.org/10.1007/s10288-026-00617-2; 4OR-Q J Oper Res (2026) (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Reusable Foundation (`PaperLib`)

- [`PaperLib/Optimization/IntegerProgramming/ConsecutiveOnes.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/IntegerProgramming/ConsecutiveOnes.lean): paper-independent consecutive-ones vectors/matrices (`Matrix.IsConsecutiveOnesRow`, `Matrix.IsConsecutiveOnesMatrix`), Fulkerson–Gross total unimodularity (`Matrix.isTotallyUnimodular_of_mem_ordConnected` and permutation/transpose variants), Hoffman–Kruskal set-covering polytope integrality (`Matrix.setCoveringPolytope`), and consecutive-ones vs. circular-ones separation witnesses.

### Paper Modules (`Papers.arxiv_2409_04554`)

- [`Papers/arxiv_2409_04554.lean`](Papers/arxiv_2409_04554/): root import module exporting the entire formalization.
- [`Defs.lean`](Papers/arxiv_2409_04554/Defs.lean): undirected `Network` and directed `DigraphNetwork`, round-trip walk embedding, periodic EV traversability (`DigraphNetwork.IsCycleTraversable`, `Network.IsWalkTraversable`), 50%-battery traversal, disaggregated/aggregated cut families, and covering polytopes (`unitBox`, `binaryCube`, `minimalCutFamily`, `barP`, `unitCutPolytope`).
- [`Formulations.lean`](Papers/arxiv_2409_04554/Formulations.lean): `FRLPDemand`, `CyclicDemand`, `FRLPInstance`, `CyclicFRLPInstance`, `FRLPInstance.toCyclicFRLPInstance`, disaggregated/aggregated LP value functions (`disaggVal`, `aggVal`), concave extension class `KSet`, tightest concave extension `tightV`, and MIP/LP/all-cover formulations (Formulations (1), (2a)–(2b), Equations (5)–(10), and Formulation (14)).
- [`Network.lean`](Papers/arxiv_2409_04554/Network.lean): Capar et al. node-cut characterization (`Network.isWalkTraversable_iff_forall_walkCutFamily`, `DigraphNetwork.isCycleTraversable_iff_forall_cycleCutFamily`), half-battery equivalence (`Network.isWalkTraversable_iff_isWalkHalfBatteryTraversable`), and Lemma 2 cut aggregation (`FRLPDemand.isServed_iff_forall_aggCutFamily`, `CyclicDemand.isServed_iff_forall_aggCutFamily`, `card_aggCutFamilyOf_le_prod`).
- [`PathCutsAndExamples.lean`](Papers/arxiv_2409_04554/PathCutsAndExamples.lean): simple-path consecutive-ones cut ordering (`FRLPDemand.exists_equiv_fin_ordConnected_aggCutFamily`), worked 5-node Examples 1 & 3, and Errata 1–2 counterexamples (`erratum_example1_dest_four_cut_mismatch`, `erratum_example2_card_strict_lt_prod`).
- [`SetCoveringPolytope.lean`](Papers/arxiv_2409_04554/SetCoveringPolytope.lean): Proposition 4 (`barP_eq_barP_minimalCutFamily`, `exists_binary_mem_barP_sdiff_notMem`, `isFacet_barPIntegerHull_of_mem_minimalCutFamily`, `FRLPInstance.isFacet_barPIntegerHull_aggCutFamily`) and Erratum 3 counterexample (`erratum_barP_empty_mem_not_isFacet`), Lemma 6 (`extremePoints_barP_snd_zero_or_one`, `extremePoints_barP_eq`), Lemma 7 (`integerHull_unitCutPolytope_aggCutFamily_eq`), Proposition 5 (`barP_aggCutFamily_extremePoints_binary`, `barP_aggCutFamily_eq_convexHull_binary`), and `scaledBarP`.
- [`ValueFunctions.lean`](Papers/arxiv_2409_04554/ValueFunctions.lean): closed-form LP evaluations (`aggVal_eq`, `disaggVal_eq`), concavity (`concaveOn_aggVal`, `concaveOn_disaggVal`), MIP equivalences between Formulations (1), (2), (5), and (7), singleton-path MIP coincidence, `aggV ∈ KSet`, and Section 4.3 Formulation (14) + cyclic relaxation monotonicities.
- [`ConcaveEnvelope.lean`](Papers/arxiv_2409_04554/ConcaveEnvelope.lean): optimal-value invariance across `KSet` (Equation (9), `FRLPInstance.aggValIPOptVal_eq_of_mem_KSet`), binary-cube enumeration, Lemma 8 (`tightV_eq_sSup_convexComb`, `tightV_attained_convexComb`, `tightV_eq_sSup_fin`), and best LP relaxation bound (`FRLPInstance.tightLPOptVal_le_of_mem_KSet`).
- [`RelaxationComparison.lean`](Papers/arxiv_2409_04554/RelaxationComparison.lean): Proposition 9 (`FRLPInstance.tightV_le_aggV`, `FRLPInstance.aggV_le_disaggV`, LP hierarchies, `FRLPInstance.aggV_eq_disaggV_of_paths_singleton`, `FRLPInstance.tightV_eq_aggV_eq_disaggV_of_paths_singleton_isPath`) with cyclic counterparts, plus Footnote 2 directed 3-cycle counterexample (`footnote2_tightV_lt_aggV`).
- [`CliqueChain.lean`](Papers/arxiv_2409_04554/CliqueChain.lean) & [`TightGapConstruction.lean`](Papers/arxiv_2409_04554/TightGapConstruction.lean): locally-distinct clique walk on `Fin (2 * n)` covering every `n`-subset (`prop10Part2CliqueChain_covers`) and the `(2n + 4)`-vertex construction with bounds `prop10Part2_aggLPOptVal_ge` and `prop10Part2_tightLPOptVal_le`.
- [`StrengthComparison.lean`](Papers/arxiv_2409_04554/StrengthComparison.lean): Proposition 10(i)–(ii) (`prop10_disaggLPOptVal_gap`, `prop10_tightLPOptVal_gap`) and cyclic FRLP extensions (`prop10_cyclic_disaggLPOptVal_gap`, `prop10_cyclic_tightLPOptVal_gap`).
- [`SeparationAlgorithm.lean`](Papers/arxiv_2409_04554/SeparationAlgorithm.lean): Example 11 symmetric-vs-cyclic routing separation (`sec4OrigInstance_aggIPOptVal_lt_cyclic`), Erratum 4 (`erratum_sec4_path142_length`), and Algorithm 1 minimal-cut separation (`algo1ReduceCut_minimalCutFamily`, `algo1Separate_sound`, `algo1Separate_complete`, `algo1Separate_isAggIPFeasible`).
- [`CyclicLabeling.lean`](Papers/arxiv_2409_04554/CyclicLabeling.lean): Section 4.2 cyclic resource-extension labeling (`CyclicLabel`, `extendCyclicLabel`, `CanExtendArc`, `CanExtendSink`), Erratum 5 sink-rule counterexamples (`erratum_sink_rule_accepts_without_dest`, `erratum_sink_rule_strongly_connected_counterexample`), repaired soundness/completeness (`walkLabel_admissible_and_canExtendSink_iff`), and the 6-step Figure 7 execution trace (`figLabelling_trace`).

## Results Summary

| Source Result | Formalized Declarations | Status |
| :--- | :--- | :--- |
| Section 2 Formulations (1), (2a)–(2b) | `FRLPInstance.IsDisaggIPFeasible`, `IsAggIPFeasible`, `disaggIPOptVal`, `aggIPOptVal` | Proved |
| Example 1 & Example 3 (`main.tex:296-341, 407-442`) | `example1_walkCutFamily_dest5`, `example2_aggCutFamily_dest5`, `example2_minimalCutFamily_dest5`, `erratum_example1_dest_four_cut_mismatch` | Repaired (see [Formalization Notes](#formalization-notes)) |
| Lemma 2 | `FRLPDemand.isServed_iff_forall_aggCutFamily`, `CyclicDemand.isServed_iff_forall_aggCutFamily` | Proved |
| Aggregated cut cardinality (`main.tex:446`) | `card_aggCutFamilyOf_le_prod`, `erratum_example2_card_strict_lt_prod` | Repaired (see [Formalization Notes](#formalization-notes)) |
| Proposition 4 | `barP_eq_barP_minimalCutFamily`, `exists_binary_mem_barP_sdiff_notMem`, `isFacet_barPIntegerHull_of_mem_minimalCutFamily`, `FRLPInstance.isFacet_barPIntegerHull_aggCutFamily`, `erratum_barP_empty_mem_not_isFacet` | Repaired (see [Formalization Notes](#formalization-notes)) |
| Proposition 5 | `barP_aggCutFamily_extremePoints_binary`, `barP_aggCutFamily_eq_convexHull_binary` | Proved |
| Lemma 6 | `extremePoints_barP_snd_zero_or_one`, `extremePoints_barP_eq` | Proved |
| Lemma 7 | `unitCutPolytope_aggCutFamily_extremePoints_subset_binaryCube`, `integerHull_unitCutPolytope_aggCutFamily_eq` | Proved |
| Section 3 Eqs. (5)–(10) & MIP equivalences | `FRLPInstance.disaggIPOptVal_eq_disaggValIPOptVal`, `aggIPOptVal_eq_aggValIPOptVal`, `aggValIPOptVal_eq_of_mem_KSet` | Proved |
| Lemma 8 | `tightV_eq_sSup_convexComb`, `tightV_attained_convexComb`, `tightV_eq_sSup_fin`, `FRLPInstance.tightLPOptVal_le_of_mem_KSet` | Proved |
| Proposition 9 & Eq. (11) | `FRLPInstance.tightV_le_aggV`, `FRLPInstance.aggV_le_disaggV`, `FRLPInstance.tightV_eq_aggV_eq_disaggV_of_paths_singleton_isPath` | Proved |
| Footnote 2 (`main.tex:1201`) | `footnote2Instance`, `footnote2Cycle_isCycle`, `footnote2_tightV_lt_aggV` | Proved |
| Proposition 10(i)–(ii) | `prop10_disaggLPOptVal_gap`, `prop10_tightLPOptVal_gap`, `prop10_cyclic_disaggLPOptVal_gap`, `prop10_cyclic_tightLPOptVal_gap` | Proved |
| Example 11 (`main.tex:1133-1187`) | `sec4OrigInstance_aggIPOptVal_lt_cyclic`, `erratum_sec4_path142_length` | Repaired (see [Formalization Notes](#formalization-notes)) |
| Algorithm 1 (`main.tex:1233-1253`) | `algo1ReduceCut_minimalCutFamily`, `algo1Separate_sound`, `algo1Separate_complete`, `algo1Separate_isAggIPFeasible` | Proved |
| Section 4.2 Cyclic Labeling (`main.tex:1263-1325`) | `walkLabel_admissible_and_canExtendSink_iff`, `figLabelling_trace`, `erratum_sink_rule_strongly_connected_counterexample` | Repaired (see [Formalization Notes](#formalization-notes)) |
| Section 4.3 Formulation (14) & cyclic relaxation | `CyclicFRLPInstance.isAllCoverFeasible_iff_forall_isServed`, `aggIPOptVal_le_of_cyclicRelax`, `minCoverOptVal_le_of_cyclicRelax` | Proved |

## Formalization Notes

Source: Nagisa Sugishita, Margarida Carvalho, Ribal Atallah, *"The Strength of Flow Refueling Location Problem Formulations and an Extension to Cyclic Routing"*, `arXiv:2409.04554v2`, DOI: `10.1007/s10288-026-00617-2`.

The notes below record minor statement discrepancies identified while formalizing the compiled source `main.tex` (`arXiv:2409.04554v2`), together with the corresponding Lean 4 counterexamples and repaired statements in `namespace Papers.arxiv_2409_04554`.

### 1. Example 1 Destination Index (`main.tex:299-301, 317-318`)

- **Source statement**: Example 1 considers the 5-node network of Figure 2 (`\label{fig_frlp_agg_vs_disagg}`, all edges of length $d/2$), states that the single OD pair $q_1$ has origin $1$ and destination $4$ with paths $r_1 = (1, 2, 4)$ and $r_2 = (1, 2, 3, 4)$, and then writes $C^{\mathrm{disagg}}_{q_1, r_1} = \{\{1, 2\}, \{2, 4\}, \{4, 5\}\}$ and $C^{\mathrm{disagg}}_{q_1, r_2} = \{\{1, 2\}, \{2, 3\}, \{3, 4\}, \{4, 5\}\}$ (reused in Example 3, `main.tex:407-442`).
- **Observation & formalization**: Under destination $4$, the walk $r_1 = (1, 2, 4)$ never visits node $5$, so $\{4, 5\}$ does not belong to its disaggregated cut family (`erratum_example1_dest_four_cut_mismatch` in `Papers/arxiv_2409_04554/PathCutsAndExamples.lean`). Setting the destination of $q_1$ to node $5$ with paths $r_1 = (1, 2, 4, 5)$ and $r_2 = (1, 2, 3, 4, 5)$ yields the exact disaggregated cut families, 10-element aggregated cut family, 3-element minimal cut subfamily, and explicit MIP systems displayed in Example 1 and Example 3 (`example1_walkCutFamily_dest5`, `example1_walkCutFamily_path2_dest5`, `example2_aggCutFamily_dest5`, `example2_minimalCutFamily_dest5`, `example1_disaggIPFeasible_iff`, and `example2_aggIPFeasible_iff`).

### 2. Cardinality of the Aggregated Cut Family (`main.tex:446`)

- **Source statement**: Following Example 3, the unnumbered displayed equation (`main.tex:446`) writes
  $$|C^{\mathrm{agg}}_q| = \prod_{r \in R_q} |C^{\mathrm{disagg}}_{q, r}|.$$
- **Observation & formalization**: Because distinct choices $(S_r)_{r \in R_q} \in \prod_{r \in R_q} C^{\mathrm{disagg}}_{q, r}$ can produce the same union $\bigcup_{r \in R_q} S_r$, the cardinality can be strictly smaller than the product: in Example 3 (`main.tex:412-421`), $|C^{\mathrm{disagg}}_{q_1, r_1}| = 3$ and $|C^{\mathrm{disagg}}_{q_1, r_2}| = 4$, whereas $|C^{\mathrm{agg}}_{q_1}| = 10 < 12 = 3 \cdot 4$ (`erratum_example2_card_strict_lt_prod` in `Papers/arxiv_2409_04554/PathCutsAndExamples.lean`). In general, the product is an upper bound $|C^{\mathrm{agg}}_q| \le \prod_{r \in R_q} |C^{\mathrm{disagg}}_{q, r}|$ (`card_aggCutFamilyOf_le_prod` in `Papers/arxiv_2409_04554/Network.lean`).

### 3. Nonemptiness of Minimal Cuts in Proposition 4(iii) (`main.tex:463-478, 511`)

- **Source statement**: For an arbitrary family of node sets $C \subset \mathcal{P}(N)$ with minimal subfamily $C'$, Proposition 4(iii) states that for every $S \in C'$, the inequality $\sum_{j \in S} x_j \ge y$ defines a facet of $\mathrm{conv}(\bar{P}(C) \cap \{0, 1\}^{|N|+1})$.
- **Observation & formalization**: If $\emptyset \in C$, then $\emptyset \in C'$, and the constraint $0 \le y \le \sum_{j \in \emptyset} x_j = 0$ forces $y = 0$ on all of $\bar{P}(C)$. Consequently $\{(x, y) \in \mathrm{conv}(\bar{P}(C) \cap \{0, 1\}^{|N|+1}) : \sum_{j \in \emptyset} x_j = y\}$ coincides with the entire polytope rather than a proper facet of codimension $1$ (`not_isFacet_barPIntegerHull_empty_of_empty_mem` and `erratum_barP_empty_mem_not_isFacet` in `Papers/arxiv_2409_04554/SetCoveringPolytope.lean`). Assuming $S \ne \emptyset$ establishes Proposition 4(iii) for arbitrary set families (`isFacet_barPIntegerHull_of_mem_minimalCutFamily`), and for every FRLP instance (where each traversed edge has length at most $d$), every cut in $C^{\mathrm{agg}}_q$ is automatically nonempty (`FRLPInstance.nonempty_of_mem_aggCutFamily`), yielding the unconditional facet theorem `FRLPInstance.isFacet_barPIntegerHull_aggCutFamily`.

### 4. Path $(1, 4, 2)$ Length in Example 11 (`main.tex:1178`)

- **Source statement**: In Example 11 (`main.tex:1133-1187`), the text remarks that path $(1, 4, 2)$ has length $2d$, which exceeds the $50\%$ deviation limit from the shortest path $(1, 2)$ of length $d/3$.
- **Observation & formalization**: On the network of Figure 6 (`tikz/frlp_original_vs_cyclic.tex`), edges $(1, 4)$ and $(4, 2)$ each have length $d/3$, so path $(1, 4, 2)$ has length $2d/3 \ne 2d$ (`erratum_sec4_path142_length` in `Papers/arxiv_2409_04554/SeparationAlgorithm.lean`). Since $2d/3 > (3/2)(d/3) = d/2$ for all $d > 0$, path $(1, 4, 2)$ still exceeds the $50\%$ deviation limit, and all candidate route sets and service conclusions of Example 11 remain unchanged (`sec4OrigDemand_not_isServed_singleton3`, `sec4CyclicDemand_isServed_singleton3`, `sec4OrigInstance_aggIPOptVal_lt_cyclic`).

### 5. Destination-Visit Guard in the Section 4.2 Sink Extension Rule (`main.tex:1281, 1314`)

- **Source statement**: In the cyclic labeling algorithm of Section 4.2 (`main.tex:1263-1315`), a label $(c, b, \ell_s, \ell_c, \delta)$ carries a binary indicator $b \in \{0, 1\}$ recording whether the destination has been visited, while the sink extension rule (`main.tex:1281`) states that a label at the origin can be extended to $v_{\mathrm{sink}}$ if and only if $\ell_c + \delta \le d$, and concludes (`main.tex:1314`) that a traversable cycle in $R_q$ exists if and only if $v_{\mathrm{sink}}$ receives a label.
- **Observation & formalization**: When $R_q$ consists of origin-to-origin cycles visiting the destination of length at most $L$ (`main.tex:1264`), omitting $b = 1$ in the sink extension rule allows a closed walk from the origin through a nearby charging station and back to the origin (without ever visiting the destination) to satisfy $\ell_c + \delta \le d$ and label $v_{\mathrm{sink}}$, even on strongly connected symmetric road networks with $R_q \ne \emptyset$ where no destination-visiting cycle of length at most $L$ is traversable (`erratum_sink_rule_accepts_without_dest` and `erratum_sink_rule_strongly_connected_counterexample` in `Papers/arxiv_2409_04554/CyclicLabeling.lean`). Requiring $b = 1$ (along with $c = 1$ and $\ell_c + \delta \le d$, formalized as `CanExtendSink`) yields the exact characterization (`walkLabel_admissible_and_canExtendSink_iff`).
