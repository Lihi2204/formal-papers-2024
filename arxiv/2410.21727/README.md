# Edge Arrival Online Matching: The Power of Free Disposal on Acyclic Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tianle Jiang and Yuhao Zhang, *Edge Arrival Online Matching: The Power of Free Disposal on Acyclic Graphs* (`arXiv:2410.21727`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all five main theorems and supporting lemmas, propositions, invariants, and algorithms.

## Source & Attribution

- **Title**: *Edge Arrival Online Matching: The Power of Free Disposal on Acyclic Graphs*
- **Author(s)**: Tianle Jiang, Yuhao Zhang
- **Copyright**: Copyright © 2024 Tianle Jiang, Yuhao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.21727 (`arXiv:2410.21727v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

All declarations live in `namespace Papers.arxiv_2410_21727` and are re-exported from [Papers/arxiv_2410_21727.lean](Papers/arxiv_2410_21727/). The probability rounding proofs reuse `Cslib.Probability.PMF.toOuterMeasure_le_one` / `toOuterMeasure_ne_top` and `CslibFrontier.Probability.PMF.*` alongside `Mathlib`'s `SimpleGraph`, `Sym2`, `PMF`, and `Finset` big-operator libraries.

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2410_21727/Defs.lean) | Edge-arrival graphs (`graphOfEdges`, `IsSimpleArrival`, `IsForestArrival`, `IsGrowingTreeArrival`, `IsWeightedGrowingTreeArrival`), matchings, fractional matchings, and Online Primal-Dual Framework (`primalDual_unweighted`, `primalDual_weighted`) |
| [OnlineAlgs.lean](Papers/arxiv_2410_21727/OnlineAlgs.lean) | Fractional, stepwise randomized (`RandOnlineAlg`), and Yao distribution-over-deterministic (`DistDetOnlineAlg`) models for unweighted and weighted/ordinal online matching with free disposal |
| [Rounding.lean](Papers/arxiv_2410_21727/Rounding.lean) | Lossless randomized rounding on growing trees (Lemma `lem:rounding1`, unweighted, weighted, and ordinal) |
| [ForestRounding.lean](Papers/arxiv_2410_21727/ForestRounding.lean) | Component-wise factorization and lossless randomized rounding on forests (Lemma `lem:rounding2`, covering growing, trivial-merge, and non-trivial-merge steps) |
| [GrowingTreeMCM.lean](Papers/arxiv_2410_21727/GrowingTreeMCM.lean) | Section 4: Algorithm 1 (`growingTreeMCMFracAlg`), `2/3`-competitiveness (**Theorem 1**), and matching `2/3` hardness (**Theorem 2**) |
| [GrowingTreeMWM.lean](Papers/arxiv_2410_21727/GrowingTreeMWM.lean) | Section 6: Algorithm 5 (`growingTreeMWMFracAlg`), ordinality, and Section 6.1.1 1-bit-of-randomness decomposition (`growingTreeMWMOneBitAlg`) |
| [GrowingTreeMWMAnalysis.lean](Papers/arxiv_2410_21727/GrowingTreeMWMAnalysis.lean) | Section 6.1: heavy-child charging (`mwm_frac_lem1`), `1/2`-competitiveness and tightness (**Theorem 4**), and 1-bit theorem |
| [GrowingTreeMWMHard.lean](Papers/arxiv_2410_21727/GrowingTreeMWMHard.lean) | Section 6.2: ordinal hardness family (`mwmHardInst1`, `mwmHardInst2`) and `1/2` upper bound (**Theorem 5**) |
| [ForestMCMDefs.lean](Papers/arxiv_2410_21727/ForestMCMDefs.lean) | Section 5 state (`ForestMCMState`), `1/8`-grid helpers, Algorithms 2–4 and trivial-merge transitions, complete invariant bundle (`ForestMCMInv`), permutation invariance, and isolated-edge stripping |
| [ForestMCMHelpers.lean](Papers/arxiv_2410_21727/ForestMCMHelpers.lean) | Vertex-load decompositions (`incidentSum_leaf_eq`, `incidentSum_typeA_eq`), isolated-edge and reachability lemmas, and Algorithm 2 Case 1 (`stepIsolated_preserves`) |
| [ForestMCMGrowA.lean](Papers/arxiv_2410_21727/ForestMCMGrowA.lean) | Algorithm 2 Case 2 (`stepGrowFromIsolated_preserves`) |
| [ForestMCMSafe.lean](Papers/arxiv_2410_21727/ForestMCMSafe.lean) | Lemma `lem:safedisposal` (`disposeLeafEdge_spec`), unsafe Type B clearing (`makeSafeIfUnsafe_spec`), and Algorithm 2 Case 3 for leaf parents (`stepGrowLeaf_preserves`) |
| [ForestMCMGrowB.lean](Papers/arxiv_2410_21727/ForestMCMGrowB.lean) | Algorithm 2 for Type A parents (`stepGrowTypeA_preserves`), Algorithm 3 (`stepGrowTypeB_preserves`, `prop:typeBstable`, `lem:growB_5/8`), unified growing step, and trivial merges (`stepTrivialMerge{1,2}_preserves`) |
| [ForestMCMMergeCore.lean](Papers/arxiv_2410_21727/ForestMCMMergeCore.lean) | Shared merge-reachability and invariant-preservation core (`nonTrivialMerge_core`) for Algorithm 4 |
| [ForestMCMMerge.lean](Papers/arxiv_2410_21727/ForestMCMMerge.lean) | All four branches of repaired Algorithm 4 (`stepNonTrivialMerge_preserves`, `lem:mergenomatch`, `lem:merging_adf`, and `lem:rounding2` merge bound) |
| [ForestMCMMain.lean](Papers/arxiv_2410_21727/ForestMCMMain.lean) | Unified step preservation (`stepWith_preserves`), Lemma `lem_frac5/8` (`forestMCMFracAlg_isCompetitive`), **Theorem 3** (`thm_forest_mcm_alg`), and Case-1 counterexample to literal Algorithm 4 (`literal_alg4_counterexample`) |
| [Witnesses.lean](Papers/arxiv_2410_21727/Witnesses.lean) | Non-degenerate intended-domain inhabitation witnesses across growing-tree MCM, forest non-trivial merges, and weighted ordinal growing trees |

## Formalized Results (1:1 Correspondence with `arXiv:2410.21727`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2410_21727` |
| :--- | :--- |
| §2 Online Primal-Dual Lemma (`main.tex:209-229`) | `primalDual_unweighted`, `primalDual_weighted`, `primalDual_weighted_frac` |
| Lemma `lem:rounding1` (`main.tex:310-316`) | `rounding_growingTree`, `roundWeightedGrowingTreeAlg_marginal`, `rounding_weightedGrowingTree` |
| Lemma `lem:rounding2` (`main.tex:318-329`) | `rounding_forest` |
| Algorithm 1 `alg:FracMCM` (`main.tex:345-355`) | `growingTreeMCMRun`, `growingTreeMCMFracAlg` |
| Proposition `prop:parentonly` (`main.tex:357-360`) | `parentOnlyDual`, `parentOnlyDual_sum_eq_fracCard` |
| Lemma `lem:nonleaf_1/3` (`main.tex:362-368`) | `nonleaf_dual_ge_one_third` |
| Lemma `lem:nonleaf_2/3` (`main.tex:370-378`) | `nonleaf_adj_leaf_dual_ge_two_thirds` |
| Lemma `mcm_frac_2/3` (`main.tex:380-392`) | `growingTreeMCMFracAlg_isCompetitive` |
| **Theorem 1** `thm:grwoingtreealg` (`main.tex:120-123, 394-397`) | `thm_growingTree_mcm_alg` |
| **Theorem 2** `thm:growingtreehard` (`main.tex:125-128, 400-462`) | `thm_growingTree_mcm_hard_frac`, `thm_growingTree_mcm_hard_rand`, `thm_growingTree_mcm_hard_distDet` |
| Invariants `inv:2/8surplus`, `inv:fixtype`, `inv:typeA`, `inv:stable`, `inv:stableB`, `inv:unsafe` & Prop `prop:parent2` (`main.tex:476-602`) | `ForestMCMInv` |
| Algorithm 2 `alg:FracMCM2` (`main.tex:504-522`) | `ForestMCMState.stepIsolated`, `ForestMCMState.stepGrowFromIsolated`, `ForestMCMState.stepGrowLeaf`, `ForestMCMState.stepGrowTypeA` |
| Lemma `lem:safedisposal` (`main.tex:553-569`) | `disposeLeafEdge_spec` |
| Type A Growing Lemma (`main.tex:571-580`) | `stepIsolated_preserves`, `stepGrowFromIsolated_preserves`, `stepGrowLeaf_preserves`, `stepGrowTypeA_preserves` |
| Trivial Merging Remark (`main.tex:582`) | `stepTrivialMerge1_preserves`, `stepTrivialMerge2_preserves` |
| Algorithm 3 `alg:FracMCMgotoB` (`main.tex:625-638`) | `ForestMCMState.stepGrowTypeB` |
| Proposition `prop:typeBstable`, Type B Growing Lemma & Lemma `lem:growB_5/8` (`main.tex:641-665`) | `stepGrowTypeB_preserves` |
| Algorithm 4 `alg:FracMCMmerge` (`main.tex:708-742`) — repaired pre-branch disposal | `ForestMCMState.stepNonTrivialMerge` (see `## Formalization Notes` and `literal_alg4_counterexample`) |
| No-Matching Merge Lemma & Lemma `lem:mergenomatch` (`main.tex:680-706`) | `stepNonTrivialMerge_preserves` (Branch 1) |
| Positive-Matching Merge Lemma & Lemma `lem:merging_adf` (`main.tex:744-790`) | `stepNonTrivialMerge_preserves` (Branches 2–4) |
| Lemma `lem_frac5/8` (`main.tex:881-900`) | `forestMCMFracAlg_isCompetitive` |
| **Theorem 3** `thm:forestealg` (`main.tex:130-133, 904-915`) | `thm_forest_mcm_alg` |
| Algorithm 5 `alg:FracMWM` (`main.tex:925-942`) | `growingTreeMWMRun`, `growingTreeMWMFracAlg`, `growingTreeMWMFracAlg_isOrdinal` |
| Lemma `mwm_frac_lem1` (`main.tex:952-990`) | `mwm_frac_lem1` |
| Lemma `mwm_frac_1/2` + single-edge tightness (`main.tex:992-1003`) | `growingTreeMWMFracAlg_isCompetitive`, `growingTreeMWMFracAlg_tight_single_edge` |
| **Theorem 4** `thm:weightedalg` (`main.tex:137-140, 1005-1009`) | `thm_weighted_growingTree_alg` |
| §6.1.1 1-Bit Randomness Implementation (`main.tex:1011-1018`) | `growingTreeMWMOneBitAlg`, `thm_weighted_growingTree_oneBit` |
| **Theorem 5** `thm:weightedhard` (`main.tex:142-145, 1020-1099`) | `thm_weighted_growingTree_hard_frac`, `thm_weighted_growingTree_hard_rand`, `thm_weighted_growingTree_hard_distDet` |

## Formalization Notes

1. **Branch ordering in Algorithm 4 (`alg:FracMCMmerge`, `main.tex:712-716`, `arXiv:2410.21727`)**:
   In the pseudocode of Algorithm 4 (`main.tex:712-725`), the `if α(u) + α(v) ≥ 3/8` branch (`main.tex:712-716`) is executed before the leaf parent-edge disposal steps (`main.tex:718-725`, which appear inside the `else` branch). When a leaf `u` with an unstable parent edge (`x(p_u, u) > 3/8`) merges with a non-leaf vertex `v` having `α(v) ≥ 3/8` (for instance, a Type A vertex with `α(v) = 6/8`), the literal branch ordering converts `u` to Type B with `α(u) = 2/8` without first lowering `x(p_u, u)` to `3/8`.

   The theorem `Papers.arxiv_2410_21727.literal_alg4_counterexample` (proved unconditionally under standard Lean axioms in [ForestMCMMain.lean](Papers/arxiv_2410_21727/ForestMCMMain.lean)) constructs an explicit 8-edge forest `alg4CexFull` on `Fin 9`:
   - The 6-edge prefix `alg4CexPrefix = [s(0,1), s(0,2), s(0,3), s(3,4), s(5,6), s(5,7)]` produces a leaf `4` with `x(3, 4) = 6/8` and a separate tree with Type A root `5` having `α(5) = 6/8`.
   - Running literal Algorithm 4 (`ForestMCMState.stepNonTrivialMergeLiteral`) on the 7th edge `s(4, 5)` violates Invariant `inv:stableB` (2) (`x(3, 4) = 6/8 > 3/8` on a growing edge incident to Type B vertex `4`) and Invariant `inv:unsafe` (`α(4) + 1 - x(4) = 4/8 < 5/8` with `β(e) = 0` on all arrived edges).
   - Running Algorithm 3 (`ForestMCMState.stepGrowTypeB`) on the 8th edge `s(4, 8)` then assigns `x(4, 8) = 3/8`, giving `incidentSum 4 = 9/8 > 1` and violating primal fractional matching feasibility.

   **Repair**: Moving the leaf parent-edge disposal steps (`ForestMCMState.disposeLeafEdge`) ahead of the `if α(u) + α(v) ≥ 3/8` branch (`ForestMCMState.stepNonTrivialMerge` in [ForestMCMDefs.lean](Papers/arxiv_2410_21727/ForestMCMDefs.lean)) is consistent with the prose description of safe disposal (`lem:safedisposal`, `main.tex:555`: *"When `v` becomes a non-leaf, decreasing `(u,v)` to `3/8` (make it stable) can inductively maintain `inv:typeA` for `u`"*). With this repair, `stepNonTrivialMerge_preserves`, `forestMCMFracAlg_isCompetitive` (`lem_frac5/8`), and `thm_forest_mcm_alg` (**Theorem 3**) hold unconditionally on all forest arrival sequences, including `alg4CexFull`.
