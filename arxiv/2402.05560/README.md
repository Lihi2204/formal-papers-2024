# Tight Approximation Bounds on a Simple Algorithm for Minimum Average Search Time in Trees

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package contains a complete, `sorry`-free Lean 4 formalization of Svein Høgemo, *"Tight
Approximation Bounds on a Simple Algorithm for Minimum Average Search Time in Trees"*
(`arXiv:2402.05560`). Every definition, claim, observation, lemma, theorem, and corollary in the
paper is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Tight Approximation Bounds on a Simple Algorithm for Minimum Average Search Time in Trees*
- **Author(s)**: Svein Høgemo
- **Copyright**: Copyright © 2024 Svein Høgemo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.05560 (`arXiv:2402.05560v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Modules

All declarations live in `namespace Papers.arxiv_2402_05560` and are re-exported by the root
module `Papers.arxiv_2402_05560` (`Papers/arxiv_2402_05560.lean`):

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2402_05560.TreeTools` | Tree edge cuts (`compSide`), induced-subtree weights (`setWeight`), balanced edges (`IsBalancedEdgeOn`, `IsBalancedEdge`, `IsUnweightedBalancedEdge`), centroids (`IsCentroid`, `exists_isCentroid`), Claim 1, and Claim 2. |
| `Papers.arxiv_2402_05560.Defs` | General and full binary edge-partition trees (`GenEPT`, `FullEPT`, `IsGenEPT`, `IsEPT`), tree characterization via full-binary EPTs, Definitions 1 & 2 (`eptSum`, `eptSumAlt`) and their equivalence, balanced EPTs (`IsBalancedEPTOn`, `IsBalancedEPT`, `IsUnweightedBalancedEPT`), and optimal EPT-sum (`optEptSum`, `optEptSumUnweighted`). |
| `Papers.arxiv_2402_05560.AugmentedSplitting` | Subdivided augmented trees (`SubdivTree`, `augTree`, `augEptSum`, Definition 3), Lemma 1 (`eptSum_augTree_le`), edge splitting (`restrictEPT`, `splitSide`, `splitEPT`, Definition 4), Observation 1 (`splitEPT_isEPT`), Lemma 2 (`eptSumWeighted_splitSide_add_lt`), and augmented splitting inequalities. |
| `Papers.arxiv_2402_05560.Approximation` | Full 7-case root-balancing induction (`root_balance_augEptSum_le`), Theorem 2 (`balancedEPT_approx_unweighted`, `balancedEPT_approx_unweighted_nat`), Corollary 1 (`balancedEPT_approx_weighted`), existential nonnegative-weight extension (`exists_balancedEPT_approx_nonneg`), and a concrete non-vacuity witness on `pathGraph 4`. |
| `Papers.arxiv_2402_05560.SizedTree` | Adjacency-list representation (`IsTreeAdjList`), size-annotated rooted trees (`SizedTree`, `IsValidSizedTree`), linear-time DFS rooting (`rootSizedTreeM`), linear-time centroid zipper walk (`walkCentroidM`), and linear-time bucket sorting (`sortChildrenBucketM`) using `Cslib.Algorithms.Lean.TimeM.mergeSort` on the $O(\sqrt{m})$ distinct subtree sizes. |
| `Papers.arxiv_2402_05560.FastAlgorithm` | Caterpillar prefix construction (`splitPrefixM`, `buildCaterpillarM`), the top-level $O(n \log n)$ algorithm `fastBalancedEPT`, Theorem 1 (`fastBalancedEPT_correct`, `fastBalancedEPT_time_le`, `exists_fast_balancedEPT`, `fastBalancedEPT_isBigO`), and a concrete non-vacuity witness on `pathGraph 4`. |

## Source-to-Lean Mapping

Every compiled definition and mathematical claim in `main.tex` maps
1:1 to declarations in `namespace Papers.arxiv_2402_05560`:

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Tree characterization via full-binary EPTs (`main.tex:105`) | `isTree_iff_forall_isGenEPT_isFullBinary` | `Defs` |
| Definition 1 (`def:EPT1`, `main.tex:115-120`) | `GenEPT.eptSum`, `FullEPT.eptSum`, `FullEPT.eptSumWeighted`, `FullEPT.eptSumUnweighted`, `optEptSum`, `optEptSumUnweighted` | `Defs` |
| Definition 2 & equivalence (`def:EPT2`, `main.tex:122-125`) | `GenEPT.eptSumAlt`, `GenEPT.eptSum_eq_eptSumAlt`, `FullEPT.eptSum_eq_eptSumAlt`, `FullEPT.eptSumWeighted_eq_depthSum` | `Defs` |
| Existence of centroid (`main.tex:140`) | `IsCentroid`, `exists_isCentroid` | `TreeTools` |
| Claim 1 (`cl:centroid1`, `main.tex:142-144`) | `balancedEdge_incident_centroid` | `TreeTools` |
| Claim 2 (`cl:centroid2`, `main.tex:147-149`) | `endpoint_isCentroid_of_balancedEdge` | `TreeTools` |
| Theorem 1 (`thm:runtime`, `main.tex:136-179`) | `fastBalancedEPT`, `fastBalancedEPT_correct`, `fastBalancedEPT_time_le`, `exists_fast_balancedEPT`, `fastBalancedEPT_isBigO` | `SizedTree`, `FastAlgorithm` |
| Definition 3 (Augmented tree, `main.tex:187-189`) | `SubdivTree`, `augTree`, `augEptSum` | `AugmentedSplitting` |
| Lemma 1 (`lemma:augmented`, `main.tex:193-208`) | `eptSum_augTree_le`, `eptSum_augTree_le_unweighted` | `AugmentedSplitting` |
| Definition 4 (Splitting, `def:splitting`, `main.tex:212-214`) | `restrictEPT`, `splitSide`, `splitEPT`, `splitSide_edges_and_ancestor` | `AugmentedSplitting` |
| Observation 1 (`rmk:splitting`, `main.tex:216-221`) | `splitSide_isEPTOn`, `splitEPT_isEPT` | `AugmentedSplitting` |
| Lemma 2 (`lem:splitting`, `main.tex:223-228`) | `eptSumWeighted_splitSide_add_lt`, `eptSumUnweighted_splitEPT_add_lt` | `AugmentedSplitting` |
| Theorem 2 (`thm:approx`, `main.tex:230-357`) | `eptSumWeighted_le_augEptSum`, `balancedEPT_approx_unweighted`, `balancedEPT_approx_unweighted_nat` | `Approximation` |
| Corollary 1 (`cor:weights`, `main.tex:359-364`) | `balancedEPT_approx_weighted`, `exists_balancedEPT_approx_nonneg` | `Approximation` |

### Note on Vertex Weights in Corollary 1

In `balancedEPT_approx_weighted`, every vertex carries a strictly positive weight `0 < w x`,
matching the paper's standing strict-inequality assumptions (`L(T_{uv}) > 0` at `main.tex:227` and
`|B| < |L(T_v)|` at `main.tex:251`), under which *every* balanced EPT achieves cost at most
`(3 / 2) * optEptSum G w`. For general nonnegative weights `0 ≤ w x` (where zero-weight vertices can
create degenerate balanced-cut ties), `exists_balancedEPT_approx_nonneg` proves via a positive
perturbation argument that there always *exists* a balanced EPT achieving cost at most
`(3 / 2) * optEptSum G w`.

## Upstream Libraries Reused

- **Mathlib**: `SimpleGraph.IsTree`, `SimpleGraph.IsAcyclic`, `SimpleGraph.IsBridge`,
  `SimpleGraph.deleteEdges`, `SimpleGraph.induce`, `SimpleGraph.pathGraph`, `Nat.clog`, and
  `Asymptotics.IsBigO`.
- **Cslib**: `Cslib.Algorithms.Lean.TimeM` (`TimeM ℕ`, `tick`, `⟪·⟫`, `time_bind`) and
  `Cslib.Algorithms.Lean.MergeSort.MergeSort` (`TimeM.mergeSort`, `mergeSort_correct`,
  `mergeSort_time`).
- **CslibFrontier**: `CslibFrontier.Foundations.Data.Nat.Clog` (`Nat.clog_le_self`).
