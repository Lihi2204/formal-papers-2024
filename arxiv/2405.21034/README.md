# Multirobot Watchman Routes in a Simple Polygon (`arXiv:2405.21034`)

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Joseph S. B. Mitchell and Linh Nguyen, *"Multirobot Watchman Routes in a Simple Polygon"* (`arXiv:2405.21034`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems or additional axioms.

## Source & Attribution

- **Title**: *Multirobot Watchman Routes in a Simple Polygon*
- **Author(s)**: Joseph S. B. Mitchell, Linh Nguyen
- **Copyright**: Copyright © 2024 Joseph S. B. Mitchell, Linh Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.21034 (`arXiv:2405.21034`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Upstream Carriers

All definitions and theorems live inside `namespace Papers.arxiv_2405_21034` and are built directly on canonical upstream types:

- **Planar simple polygons & regions (`TauCeti`)**: `TauCeti.SimplePolygon ℝ ℂ`, `TauCeti.Polygon.IsSimple`, `TauCeti.filledHull` (`polygonRegion`), `TauCeti.IsJordanCurve`, `TauCeti.Path.IsCrosscut`, and `TauCeti.intrinsicEDist` (`geodesicDisk`).
- **Continuous tours, arclength & visibility area (`Mathlib`)**: `Path` (`AnchoredTour`), total variation `eVariationOn` (`tourLength`), convex `segment ℝ` (`Sees`, `visibilityRegion`), and planar Lebesgue measure `MeasureTheory.volume` (`polygonArea`).
- **Graph shortest paths & binary-search query complexity (`Cslib`)**: `Cslib.Query.floydWarshall` for all-pairs shortest paths on the embedded Hanan grid (`OrthogonalDP.lean`) and `Cslib.Query.lowerBoundQ` / `Cslib.Query.ProbeQuery` for the budget binary-search query and weighted-cost bounds (`QuotaReduction.lean`, `QuotaApprox.lean`).

## Theorem Correspondence (`main.tex`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2405_21034.*`) | Module |
| :--- | :--- | :--- |
| Section 2 definitions (`main.tex:46-52`) | `polygonBoundary`, `polygonRegion`, `polygonArea`, `IsOrthogonalPolygon`, `HasIntegerVertices`, `Sees`, `visibilityRegion`, `AnchoredTour`, `tourLength`, `RectilinearPath`, `RectilinearTour`, `kWRPOptL1`, `kWRPOptL2`, `quotaOptLength` | `Defs.lean` |
| Section 3 visibility & essential cuts (`main.tex:56-63`) | `cutSegment`, `cutPocket`, `IsVisibilityCut`, `IsEssentialCut`, `essentialCuts`, `essentialCuts_card_add_one_le` | `OrthogonalCutsBase.lean`, `OrthogonalCuts.lean` |
| **Lemma 1** (`main.tex:65-71`) | `isRectilinearWatchmanRoutes_iff_visit_essentialCuts` | `OrthogonalLemma1.lean` |
| **Corollary 1** (`lem:shortest`, `main.tex:73-76`) | `corollary1_optimal_ordered_routes`, `exists_ordered_cut_routes_le` | `OrthogonalLemma2.lean`, `OrthogonalCorollary1.lean` |
| Hanan grid decomposition (`main.tex:81-88`) | `hananGridPoints`, `hananGridPoints_card_le_sq`, `hananGridInPolygon`, `exists_exact_hananGrid_shortest_path` | `HananGrid.lean`, `HananSnap.lean`, `OrthogonalMain.lean` |
| **Lemma 2** (`lem:discrete_viewpoints`, `main.tex:90-100`) | `exists_optimal_in_hanan_grid`, `l1GeodesicChainEDist_greedyCutChain_le` | `OrthogonalLemma2.lean` |
| Exact pseudopolynomial DP, APSP & running time (`eqn:recursion_DP`, `main.tex:102-128`) | `exact_dp_orthogonal_kWRP`, `HananCutInstance.exactDP_optimal`, `HananCutInstance.dpTransitionOps_le_bound`, `HananCutInstance.dpTransitionOps_le_edgeBound`, `HananCutInstance.hananAPSP_query_cost`, `HananCutInstance.hananAPSP_correct`, `singleOrthOptL1_le_polygonPerimeter`, `singleOrthOptL1_le_mul_maxEdgeLength` | `OrthogonalMain.lean`, `OrthogonalDP.lean`, `OrthogonalLemma2.lean` |
| Equation `inq:lower_bound` (`main.tex:130-133`) | `singleOrthOptL1_div_k_le_kWRPOptL1_le` | `OrthogonalLemma2.lean` |
| L1 FPTAS (`inq:definition`, `inq:rounding`, `main.tex:129-146`) | `anchored_kWRP_fptas_L1`, `realFptasDPTable`, `realFptasDPTable_true_iff`, `realFptasTransitionOps_le_bound` | `OrthogonalMain.lean` |
| Remark: L1-to-L2 `√2` bridge (`main.tex:147`) | `kWRPOptL1_le_sqrt_two_mul_kWRPOptL2` | `OrthogonalOrder.lean` |
| **Theorem 1** (`main.tex:149-151`) | `anchored_kWRP_fptas_L1_and_approx_L2` | `OrthogonalMain.lean` |
| Section 4 geodesic disk & `r_min` (`main.tex:156-158`) | `geodesicDisk`, `minQuotaRadius`, `minQuotaRadius_le_half_maxTourLength` | `Defs.lean`, `QuotaReduction.lean` |
| **Lemma 3** (`main.tex:159-164`) | `singleQuotaOptInDisk_bounds_of_gt_half_opt`, `single_quota_opt_bounds_of_feasible` | `QuotaApprox.lean`, `QuotaReduction.lean` |
| **Lemma 4** (`lem:budget_watchman`, `main.tex:167-177`) | `exists_budget_watchman_route`, `budgetWatchmanRoute`, `BudgetWatchmanSubroutine`, `canonicalBudgetWatchmanSubroutine` | `QuotaBudget.lean`, `QuotaApprox.lean` |
| **Lemma 5** (`lem:bounding_gamma_prime`, `main.tex:178-186`) | `bounding_gamma_prime`, `quotaOptLength_bounds_of_minQuotaRadius` | `QuotaBudget.lean`, `QuotaApprox.lean` |
| Budget binary search & doubling schedule (`main.tex:187-202`) | `quotaBudgetSearch_spec`, `quotaBudgetSearch_query_count`, `quotaBudgetSearch_weighted_cost`, `exists_k_split_tours_approx` | `QuotaApprox.lean`, `QuotaReduction.lean` |
| **Theorem 2** (`(3 + ε)`-approximation, `main.tex:204-209`) | `quota_kWRP_three_plus_eps_approx`, `quota_kWRP_three_plus_eps_of_subroutine` | `QuotaApprox.lean` |
| Improved `(2 + ε')`-approximation (`main.tex:211-217`) | `quota_kWRP_two_plus_eps_approx`, `quota_kWRP_two_plus_eps_of_subroutine`, `multiplicativeScheduleCount_le` | `QuotaApprox.lean` |
| Concrete non-degenerate joint witnesses | `lShapedPolygon`, `not_convex_lShapedPolygon`, `witness_lemma1_essential_cuts`, `witness_corollary1_ordered_routes`, `witness_lemma2_hanan_grid`, `witness_exact_dp`, `witness_theorem1_fptas_L1_and_approx_L2`, `witness_lemma5_bounding_gamma_prime`, `witness_theorem2_three_plus_eps`, `witness_improved_two_plus_eps` | `Witnesses.lean` |

## Architecture & Module Overview

- **Core definitions & polygon topology**: `Defs.lean`, `PolygonGeometry.lean`, `PolygonTriangulation.lean`, `PolygonDecomp.lean`, `PolygonSplit.lean`, `PolygonSquareHomeo.lean`, `PolygonCrossing.lean`, `PolygonRetract.lean`, `PolygonGeodesics.lean`.
- **Convex perimeter & Section 4 (Quota `k`-WRP)**: `CauchyCrofton.lean`, `ConvexPerimeter.lean`, `QuotaReduction.lean`, `QuotaBudget.lean`, `QuotaApprox.lean`.
  - Section 4's approximation algorithms (`Theorem 2` and the improved `(2 + ε')` bound) are proved both in a parametric subroutine form (`*_of_subroutine`, proving exact query counts and weighted oracle costs via `Cslib.Query.lowerBoundQ`) and in an unconditional geometric form (`*_approx`, instantiated with `canonicalBudgetWatchmanSubroutine` constructed directly on `polygonRegion P` in `QuotaBudget.lean`, including the degenerate `minQuotaRadius = 0` regime).
- **Section 3 (Orthogonal `k`-WRP)**: `HananGrid.lean`, `HananSnap.lean`, `OrthogonalCrosscut.lean`, `OrthogonalL1.lean`, `OrthogonalLocal.lean`, `OrthogonalCutsBase.lean`, `OrthogonalCuts.lean`, `OrthogonalVisibilityBase.lean`, `OrthogonalVisibility.lean`, `OrthogonalShadowCut.lean`, `OrthogonalLemma1.lean`, `OrthogonalOrder.lean`, `OrthogonalCutDisjoint.lean`, `OrthogonalCutSep.lean`, `OrthogonalCoreClip.lean`, `OrthogonalUncross.lean`, `OrthogonalCorollary1.lean`, `OrthogonalLemma2.lean`, `OrthogonalDP.lean`, `OrthogonalMain.lean`.
- **Non-degenerate witnesses & umbrella**: `Witnesses.lean` constructs an explicit non-convex 6-vertex L-shaped integer orthogonal simple polygon anchored at `(0, 0)` with `k = 2`, quota `A = 6`, `D = 4`, and `ε = 1 / 2`, instantiating every headline result; `Papers/arxiv_2405_21034.lean` re-exports all 35 submodules.
