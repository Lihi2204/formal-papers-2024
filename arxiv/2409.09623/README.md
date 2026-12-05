# Multi-Slot Tag Assignment Problem in Billboard Advertisement (`arXiv:2409.09623`)

Lean 4 (`v4.36.0`) formalization of the theoretical results in Dildar Ali, Suman Banerjee, and Yamuna Prasad, *Multi-Slot Tag Assignment Problem in Billboard Advertisement* (`arXiv:2409.09623`).

All definitions, positive theorems, repaired formulations, counterexamples, and complexity-theoretic obstructions in `Papers.arxiv_2409_09623` are proved completely (`0` `sorry`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms.

### Scope Summary

- **Formalized mathematical sections**: Abstract & Section 1 hardness claims (`main.tex:56, 77`), Section 2 definitions, problem statement, and Integer Program (`main.tex:86-198`), and Section 3 Cost-Effective Greedy algorithm, complexity analysis, and approximation guarantee (`main.tex:199-308`).
- **Empirical / prose sections**: Section 4 (`Experimental Evaluation`, NYC/LA dataset experiments) and Section 5 (`Concluding Remarks`) contain empirical evaluation and prose summary rather than mathematical theorems.
- **Formalization clarifications & repairs**: Five literal formulations or overly broad claims in `arXiv:2409.09623` require clarification or qualification—namely the stride fencepost in Definition 1, the uncoupled/aggregated literal display of the Integer Program `(IP)`, three literal pseudocode issues in Algorithm 1, the `O(k)` space and general-MSTA `O(k^2 · ℓ · m · t)` time claims in Theorem 1, and the general-MSTA polynomial-time claim in Theorem 2 Part 1 (whereas Theorem 2 Part 2's `(P* + 1)`-approximation guarantee holds on general MSTA and is tight). Each is accompanied below by a compiling Lean counterexample or `NP`-hardness obstruction together with the exact repaired positive theorem under standard Lean axioms.

## Source & Attribution

- **Title**: *Multi-Slot Tag Assignment Problem in Billboard Advertisement*
- **Author(s)**: Dildar Ali, Suman Banerjee, Yamuna Prasad
- **Copyright**: Copyright © 2024 Dildar Ali, Suman Banerjee, Yamuna Prasad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09623 (`arXiv:2409.09623`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2409_09623` and are re-exported by `Papers/arxiv_2409_09623.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2409_09623/Defs.lean` | Definition 1 (`BillboardSlot`, contiguous vs. gap-1 slot counts), Definition 2 (`influence`, monotonicity, `Cslib` & `TauCeti` submodularity, `0`/`1` coverage), and MSTA (`MSTAInstance`, `MSTAAllocation`, `optHandledCount`). |
| `Papers/arxiv_2409_09623/IntegerProgram.lean` | `LiteralIPSolution` vs. `RepairedIPSolution`, exact optimality equivalence (`repairedIP_opt_eq_optHandledCount`), and counterexample to literal IP equivalence (`literal_ip_not_equiv_msta`). |
| `Papers/arxiv_2409_09623/GreedyAlgorithm.lean` | `ZoneFeasible`, `TagFeasible`, exact zonal decomposition (`zoneMinCost_biUnion_minimizes_tagFeasible`), `IsCEGOutput`, existence (`exists_cegOutput`), and Theorem 2's `(P* + 1)`-approximation guarantee (`ceg_approx_guarantee`, `ceg_opt_approx_guarantee_div`). |
| `Papers/arxiv_2409_09623/GreedyTightness.lean` | Literal multi-zone pseudocode counterexample (`literal_algo1_multizone_infeasible`), exact `(p + 1)` tightness for every `p ≥ 1` (`ceg_approx_tight`), and unconditional fractional-probability joint non-vacuity (`ceg_nonvacuity`). |
| `Papers/arxiv_2409_09623/Complexity.lean` | Counterexamples to general-MSTA cheapest-`p` selection (`cheapest_slots_fail_general_msta`, `cost_sorted_greedy_unbounded_ratio`), space bounds & unconditional disproof of `O(k)` total slot storage (`space_not_O_k_total_slots`), oracle/scan time bound (`ceg_oracle_work_bound`), and polynomial-time uniform-influence CEG (`uniformCEG`, `uniformCEG_isCEGOutput`, `uniformCEG_approx_guarantee`, `uniformCEG_work_bound`). |
| `Papers/arxiv_2409_09623/Hardness.lean` | Encodable `DiscreteMSTA`, `NP`-hardness & constant-factor inapproximability of MSTA (`mstaDecision_npHard`, `gapMSTA_npHard`, `gapMSTA_notMem_PromiseP`), and `NP`-hardness & constant-factor inapproximability of exact Algorithm 1 Line 7 (`gapLine7_npHard`, `line7Decision_npHard`, `line7Decision_notMem_P_of_P_ne_NP`, `gapLine7_notMem_PromiseP`). |

### Upstream Library Reuse

- `CslibFrontier.Algorithms.Lean.Submodular.Basic`: `Cslib.Algorithms.Lean.Submodular.IsSubmodular` (proved for `influence` and `MSTAInstance.zonalInfluence`).
- `TauCeti.Order.Lattice.Submodular`: `TauCeti.IsSubmodular` (proved for `influence` and `MSTAInstance.zonalInfluence`).
- `CslibFrontier.Computability.Complexity.Problems.{IndependentSet,VertexCover,SetCover,Graph}` and `CslibFrontier.Computability.PCP.Approximation.{IndependentSet,SetCover.LundYannakakis}`: `IndependentSet_npHard`, `GapIndependentSet_npHard`, and `GapSetCover_npHard` used for Turing-machine polynomial-time reductions in `Hardness.lean`.

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2409_09623.*`) | Status |
| :--- | :--- | :--- |
| Definition 1 (`Def:Billboard-slot`, `main.tex:90-93`) | `BillboardSlot`, `contiguousStartTimes`, `gappedStartTimes`, `allBillboardSlots`, `card_allBillboardSlots_contiguous`, `gapped_slot_count_ne_quotient` | Repaired (stride clarified; see Notes §1) |
| Definition 2 & Eq. (1) (`Def:Influence`, `Eq:Influence`, `main.tex:95-102`) | `influence`, `influence_empty`, `influence_nonneg`, `influence_le_card`, `influence_monotone`, `influence_isSubmodular`, `influence_isSubmodular_tauceti`, `influence_eq_card_covered_of_zero_one` | Faithful |
| MSTA Problem (`main.tex:126-150`) | `MSTAInstance`, `MSTAInstance.zoneSlots`, `MSTAInstance.zonalInfluence`, `MSTAInstance.allocCost`, `MSTAAllocation`, `optHandledCount`, `exists_optAllocation` | Faithful |
| Integer Program `(IP)` (`main.tex:177-197`) | `LiteralIPSolution`, `RepairedIPSolution`, `repairedIP_opt_eq_optHandledCount`, `literal_ip_not_equiv_msta` | Repaired (per-tag/per-zone IP; see Notes §2) |
| Hardness & inapproximability claims (`main.tex:56, 77`) | `DiscreteMSTA`, `mstaDecision_npHard`, `gapMSTA_npHard`, `gapMSTA_notMem_PromiseP` | Faithful (proved formally via `IndependentSet` & `GapIndependentSet`) |
| Algorithm 1 (`Algo:1`, `main.tex:243-279`) | `ZoneFeasible`, `TagFeasible`, `zoneMinCost_biUnion_minimizes_tagFeasible`, `IsCEGOutput`, `IsCEGOutput.toAllocation`, `exists_cegOutput`, `literal_algo1_multizone_infeasible`, `ceg_nonvacuity` | Repaired (pseudocode clarified; see Notes §3) |
| Theorem 1 (`Th:Complexity`, `main.tex:282-285`) | `ceg_output_pairs_le_tags`, `ceg_total_stored_slots_le_slots`, `ceg_total_stored_slots_le_mul`, `ceg_working_set_card_le_slots`, `space_not_O_k_total_slots`, `cegZoneOracleCalls_le`, `ceg_oracle_work_bound`, `line7Decision_notMem_P_of_P_ne_NP` | Repaired (pair count vs. total slots & oracle/scan time; see Notes §4) |
| Theorem 2 Part 2 — `(P* + 1)` approximation (`TH2`, `main.tex:290-308`) | `maxAllocatedSlots`, `ceg_approx_guarantee`, `ceg_approx_guarantee_div`, `ceg_opt_approx_guarantee`, `ceg_opt_approx_guarantee_div` | Faithful (general exact-oracle MSTA) |
| Tightness of `(P* + 1)` ratio (`main.tex:200`) | `tightInstance`, `ceg_approx_tight` | Faithful (exact for every `p ≥ 1`) |
| Theorem 2 Part 1 — polynomial-time implementation (`TH2`, `main.tex:290-294`) | `cheapest_slots_fail_general_msta`, `cost_sorted_greedy_unbounded_ratio`, `gapLine7_npHard`, `line7Decision_npHard`, `gapLine7_notMem_PromiseP`, `IsUniformZoneInfluence`, `isUniformZoneInfluence_of_constant_prob`, `uniformCEG`, `uniformCEG_isCEGOutput`, `uniformCEG_approx_guarantee`, `uniformCEG_work_bound` | Repaired (uniform-influence regime; obstruction on general MSTA; see Notes §5) |

## Formalization Notes

All references below are to `main.tex` of `arXiv:2409.09623`.

### 1. Slot-Stride Fencepost in Definition 1 (`Def:Billboard-slot`, `main.tex:91` vs. `main.tex:93`)

Definition 1 (`main.tex:91`) lists slot start times with stride $\Delta + 1$ ($\{T_1, T_1 + \Delta + 1, T_1 + 2\Delta + 1, \ldots, T_2 - \Delta + 1\}$), whereas the following paragraph (`main.tex:93`) states that the total number of slots over $[T_1, T_2]$ with $n$ billboards is $m = \frac{T_2 - T_1}{\Delta} \cdot n$, which corresponds to contiguous stride $\Delta$.

- **Witness (`Defs.lean`)**: `Papers.arxiv_2409_09623.gapped_slot_count_ne_quotient` verifies that for $T_1 = 0$, $T_2 = 6$, $\Delta = 2$, and $n = 1$, `gappedStartTimes 0 6 2` produces $2 \neq ((6 - 0)/2) \cdot 1 = 3$ slots.
- **Repaired identity (`Defs.lean`)**: `Papers.arxiv_2409_09623.card_allBillboardSlots_contiguous` proves that contiguous stride $\Delta > 0$ yields exactly `((T₂ - T₁) / Δ) * billboards.card` slots.

### 2. Literal vs. Intended Integer Program `(IP)` (`main.tex:182-192` vs. `main.tex:197`)

In the displayed Integer Program (`main.tex:182-192`), constraint (2) aggregates influence across all tags and zones ($\sum_{i=1}^k \mathcal{I}(p_i) \ge \sum_{i=1}^k \sum_{j=1}^\ell t_i(\sigma_j)$) and the indicator variables $y_j \in \{0,1\}$ do not appear in constraints (1)–(3). By contrast, the prose explanation immediately below (`main.tex:197`) states that constraint (2) guarantees that every handled tag satisfies its zone-specific influence demand.

- **Counterexample (`IntegerProgram.lean`)**: `Papers.arxiv_2409_09623.literal_ip_not_equiv_msta` exhibits a 2-slot, 2-tag, 2-zone instance `ipCounterexampleInstance` whose true MSTA optimum is `1` (`optHandledCount_ipCounterexampleInstance`), yet which admits a `LiteralIPSolution` achieving objective value `2 > 1`.
- **Repaired equivalence (`IntegerProgram.lean`)**: `Papers.arxiv_2409_09623.RepairedIPSolution` enforces per-tag, per-zone influence satisfaction whenever $y_j = 1$, and `Papers.arxiv_2409_09623.repairedIP_opt_eq_optHandledCount` proves exact optimality equivalence with `optHandledCount`.

### 3. Literal Pseudocode Clarifications in Algorithm 1 (`Algo:1`, `main.tex:254-272`)

Three literal details in Algorithm 1's pseudocode (`main.tex:254-272`) differ from its prose description (`main.tex:203`) and Theorem 2's proof (`main.tex:294-307`):

1. **Multi-zone feasibility check (`main.tex:254-266`)**: When one zone $z_1$ is feasible (returning nonempty $\mathcal{R}_1$) and another zone $z_2$ is infeasible (returning $\mathcal{R}_2 = \emptyset$), the union $\mathcal{R}' = \mathcal{R}_1 \cup \mathcal{R}_2$ is still nonempty, so Line 11 assigns finite cost rather than $+\infty$. `Papers.arxiv_2409_09623.literal_algo1_multizone_infeasible` (`GreedyTightness.lean`) proves this on a concrete 2-zone instance.
2. **Per-iteration slot accumulator (`main.tex:261`)**: $\mathcal{S}_j \leftarrow \mathcal{S}_j \cup \mathcal{R}'$ should overwrite $\mathcal{S}_j \leftarrow \mathcal{R}'$ in each `while` iteration rather than accumulate stale slots from earlier rounds.
3. **Slot removal (`main.tex:272`)**: $\mathcal{S} \leftarrow \mathcal{S} \setminus \{s^*_j\}$ should remove the entire allocated slot set $\mathcal{S}^*_j$ (not a single slot) to preserve slot disjointness.

The repaired specification `Papers.arxiv_2409_09623.IsCEGOutput` (`GreedyAlgorithm.lean`) incorporates all three corrections, is inhabited on every MSTA instance (`exists_cegOutput`), yields a feasible `MSTAAllocation` (`IsCEGOutput.toAllocation`), and satisfies Theorem 2's exact `(P* + 1)`-approximation bound (`ceg_approx_guarantee`, `ceg_opt_approx_guarantee_div`), which is tight for every $p \ge 1$ (`ceg_approx_tight`).

### 4. Space and Time Complexity in Theorem 1 (`Th:Complexity`, `main.tex:282-285`)

Theorem 1 (`main.tex:283-285`) states that Algorithm 1 uses $\mathcal{O}(k^2 \cdot \ell \cdot m \cdot t)$ time and $\mathcal{O}(k)$ space (with $\mathcal{O}(1)$ space for $\mathcal{R}$ at `main.tex:282`):

- **Space disproof & sharp bounds (`Complexity.lean`)**: `Papers.arxiv_2409_09623.space_not_O_k_total_slots` proves unconditionally that for every constant $C \in \mathbb{N}$, a $1$-tag ($k = 1$), $(C + 1)$-slot instance forces every valid CEG output to store $C + 1 > C \cdot k$ slot references and construct a working set of size $C + 1 > C$. Thus $\mathcal{O}(k)$ holds for the number of `(tag, slot-set)` pairs (`ceg_output_pairs_le_tags`), while total stored slot references satisfy `≤ m` (`ceg_total_stored_slots_le_slots`) and `≤ maxAllocatedSlots Y * k` (`ceg_total_stored_slots_le_mul`), and each working set satisfies `≤ m` (`ceg_working_set_card_le_slots`).
- **Time obstruction & oracle/scan bound (`Complexity.lean`, `Hardness.lean`)**: Exact evaluation of Line 7 (`main.tex:256`) on general MSTA instances is `NP`-hard (`line7Decision_npHard`) and outside `P` whenever `P ≠ NP` (`line7Decision_notMem_P_of_P_ne_NP`), so general-MSTA execution cannot run in $\mathcal{O}(k^2 \cdot \ell \cdot m \cdot t)$ time unless `P = NP`. Counting outer/inner loop evaluations instead gives `cegZoneOracleCalls k ℓ rounds ≤ k^2 * ℓ` (`cegZoneOracleCalls_le`) and the exact $\mathcal{O}(k^2 \cdot \ell \cdot m \cdot t)$ oracle/scan work bound (`ceg_oracle_work_bound`).

### 5. Polynomial-Time Implementability in Theorem 2 (`TH2`, `main.tex:290-294`)

Theorem 2 (`main.tex:291`) claims that Algorithm 1 runs in polynomial time on MSTA, justified at `main.tex:294` by the assertion that finding the minimum-cost allocation for a tag *"only needs the minimum $p_i$ costs between tags and all the slots"*. While the `(P* + 1)`-approximation guarantee holds on general MSTA whenever Line 7 is solved exactly (`ceg_approx_guarantee`), polynomial-time exact implementation fails on general MSTA and holds in the uniform-influence (cardinality-demand) regime:

- **Counterexamples to cheapest-`p` selection on general MSTA (`Complexity.lean`)**: `Papers.arxiv_2409_09623.cheapest_slots_fail_general_msta` exhibits a 2-slot heterogeneous-probability instance where the cheapest slot is infeasible, and `Papers.arxiv_2409_09623.cost_sorted_greedy_unbounded_ratio` shows that for every $n \ge 1$ cost-sorted prefix selection handles $0$ tags while `optHandledCount = n`.
- **`NP`-hardness and constant-factor inapproximability of Line 7 (`Hardness.lean`)**: Reducing from `Cslib.Complexity.GapSetCover` (`GapSetCover_npHard`), `Papers.arxiv_2409_09623.gapLine7_npHard` proves that for every $c > 1$, approximating Line 7 within factor $c$ is `NP`-hard even on $1$-tag, $1$-zone, unit-cost, $0$/$1$-probability MSTA instances (hence outside `PromiseP` unless `P = NP`, `gapLine7_notMem_PromiseP`, and exact Line 7 is `NP`-hard, `line7Decision_npHard`).
- **Repaired polynomial-time regime (`Complexity.lean`)**: Under `IsUniformZoneInfluence inst req` (which holds automatically whenever slots in each zone share a common influence probability on that zone's trajectories, `isUniformZoneInfluence_of_constant_prob`), selecting the `req t z` cheapest available slots per zone is exact (`cheapestK_minimizes_sum`). The explicit sorting-based algorithm `uniformCEG` produces a valid CEG output (`uniformCEG_isCEGOutput`), achieves the `(max_{t} ∑_z req t z + 1)`-approximation guarantee (`uniformCEG_approx_guarantee`), and runs within the explicit polynomial bound `O(k^2 · ℓ · m^2)` (`uniformCEG_work_bound`).
