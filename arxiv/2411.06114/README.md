# Hyperplane Distance Depth (`arXiv:2411.06114`)

Lean 4 (`v4.36.0`) formalization of *Hyperplane Distance Depth* by Stephane Durocher and
Amirhossein Mashghdoust (`arXiv:2411.06114`).

## Source & Attribution

- **Title**: *Hyperplane Distance Depth*
- **Author(s)**: Stephane Durocher, Amirhossein Mashghdoust
- **Copyright**: Copyright © 2024 Stephane Durocher, Amirhossein Mashghdoust (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06114 (`arXiv:2411.06114`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, properties, counterexamples, and algorithms in
`main.tex`, including:

- Core definitions of Hyperplane Distance Depth (`hdd`), HDD medians (`IsHddMedian`), general
  position (`InGeneralPosition`), similarity transformations (`Similarity`), `k`-stability
  (`IsKStable`, `IsKStableProse`), and the 8 related depth measures reviewed in Section 2
  (`tukeyDepth`, `mahalanobisDepth`, `convexHullPeelingDepth`, `ojaDepth`, `simplicialDepth`,
  `l1Depth`, `l2Depth`, `fermatWeberDepth`).
- All structural properties of HDD in Section 3: 1D reduction to the univariate median, convexity,
  similarity equivariance, central symmetry, vanishing at infinity, and existence of an HDD median
  on an intersection of `d` hyperplanes.
- Formal refutation of Theorem 4 (an 8-point general-position configuration in
  `ℝ²` whose HDD median set is disjoint from `convexHull ℝ P`), together with the positive 1D
  theorem and a verified 2D bounding-box repair (`6a × 6a`) used by the approximation algorithm.
- All negative results in Section 3: non-robustness, failure of `k`-stability, and failure of
  general affine equivariance in `ℝ²` (alongside 1D affine equivariance).
- All three real-RAM algorithms in Section 4, built on `Cslib.FreeM` (`RealRAMOp`) and reusing
  `CslibFrontier`'s monadic merge sort (`List.mergeSortM`) and binary search
  (`Cslib.Query.lowerBoundBy`):
  1. `O_d(n^{2 d^2 + 2 d})` preprocessing / `O_d(d log n)` query exact HDD data structure via
     self-contained deterministic paired multiplicative-weights discrepancy halving, arrangement
     cell sampling, segment `(1 / c')`-nets, pulling triangulation, `O(d^2)` simplex membership
     testers, and `2^d`-orthant homogenization.
  2. `O(d n^{d^2} log n)` exact HDD median algorithm via `O(d^3)` Gauss–Jordan line solving and
     1D weighted piecewise-linear minimization.
  3. `O(m n^2 log n)` 2D `ε`-approximate HDD median algorithm via axis-aligned bounding-box
     bisection with exact directional-derivative tie-breaking.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2411_06114` and are re-exported by
`Papers/arxiv_2411_06114.lean`:

| Module | Contents |
| --- | --- |
| `Defs.lean` | Core HDD definitions (`Point`, `InGeneralPosition`, `hyperplanesOf`, `hdd`, `IsHddMedian`, `IsUnivariateMedian`, `pointSetDiam`, `IsKStable`, `IsKStableProse`, `Similarity`, `HyperplaneRep`) and Section 2 related depth definitions. |
| `Properties.lean` | Theorems 1, 2, 10, 5, 6, and global existence `exists_isHddMedian`. |
| `MedianIntersections.lean` | Theorem 3 (`exists_hddMedian_on_intersection`), equilateral-triangle sharpness (`exists_hddMedian_not_on_intersection_2D`), and standing-hypothesis non-vacuity (`standing_hypotheses_nonvacuity_2D`). |
| `ConvexHullRefutation.lean` | Refutation of Theorem 4 (`exists_generalPosition_no_hddMedian_in_convexHull`, `not_hddMedian_always_in_convexHull`), positive 1D result (`hddMedian_mem_convexHull_1D`), and repaired 2D enclosures (`hddMedian_dist_lt_two_diam_2D`, `hddMedian_mem_sixDiamSquare_2D`). |
| `Counterexamples.lean` | Theorems 7, 8, and 9 (plus 1D affine equivariance). |
| `RealRAM.lean` | Exact real-RAM monad `RealRAM` on `Cslib.FreeM RealRAMOp`, `rMergeSort` (via `CslibFrontier` `List.mergeSortM`), and `rMinLinearAbsSum1D` (via `Cslib.Query.lowerBoundBy`). |
| `RealRAMLinAlg.lean` | Exact `O(d^3)` real-RAM Gauss–Jordan elimination (`rRREF`), square solver (`rSolveSquare`), parametric line solver (`rLineOfSystem`), and hyperplane builder (`rHyperplaneOfPoints`). |
| `ExactMedian.lean` | Theorem 12: `rFindExactHddMedian` with exact correctness and `O(d n^{d^2} log n)` step bound. |
| `ApproxMedian2D.lean` | Theorem 13: `rFindApproxHddMedian2D` with exact sharpness/approximation guarantees and `O(m n^2 log n)` step bound. |
| `DiscrepancyHalving.lean` | Affine functionals (`AffineFunc`), segment crossing (`strictlyCrosses`, `crossCount`), and paired multiplicative-weights discrepancy halver (`rHalvePairsAuto`). |
| `CellSampling.lean` | Deterministic open-cell hitting set (`rCellSamples`) and exact segment-crossing representability (`ramEval_rCellSamples_segments`). |
| `SegmentEpsApprox.lean` | Chunked block discrepancy halving (`rEpsApproxSegments`) producing constant-size `(1 / (2 c'))`-approximations in `O_d(|H|^{d+1})` ops. |
| `SegmentEpsNet.lean` | Greedy hitting set (`rEpsNetSegments`) producing deterministic `(1 / c')`-nets of size `O_d(c' log c')` in `O_d(|H|^{d+1} + 1)` ops. |
| `SimplexTester.lean` | Exact `O(d^2)`-query barycentric simplex membership tester (`SimplexTester`, `rBuildSimplexTester`, `rMemSimplex`). |
| `PolytopeTriangulation.lean` | Standard simplex `Δ_d` (`simplexBounds`, `inStdSimplex`), exact vertex enumeration (`rAllVertices`), and recursive pulling triangulation (`rTriangulatePolytope`). |
| `SimplexDecomp.lean` | Arrangement decomposition `rDecomposeSimplex` of `Δ_d` into at most `(2 |R| + 2 d + 3)^{2 d}` `SimplexCell`s covering `Δ_d` with no edge crossed by `R`. |
| `PointLocation.lean` | Theorem 11: hierarchical cutting tree (`PLTree`, `rPreprocessSimplex`, `rQueryTree`), `2^d`-orthant homogenization (`rPreprocessHdd`, `rQueryHdd`), and `hdd_query_algorithm`. |

## Theorem-to-Declaration Mapping

| Paper Claim (`main.tex`, `arXiv:2411.06114`) | Status | Lean Declaration(s) (`Papers.arxiv_2411_06114.*`) |
| --- | --- | --- |
| Theorem 1 (`main.tex:130-135`) | Proved | `hdd_1D_eq_sum_abs`, `hddMedian_iff_univariateMedian_1D` |
| Theorem 2 (`main.tex:138-143`) | Proved | `convexOn_hdd` |
| Theorem 3 (`main.tex:145-184`) | Proved (existential) | `exists_hddMedian_on_intersection`, `exists_hddMedian_not_on_intersection_2D` |
| Theorem 4 (`main.tex:186-192`) | **Refuted** (`d = 2`); proved (`d = 1`) | `not_hddMedian_always_in_convexHull`, `exists_generalPosition_no_hddMedian_in_convexHull`, `hddMedian_mem_convexHull_1D`, `hddMedian_mem_sixDiamSquare_2D` |
| Theorem 5 (`main.tex:194-199`) | Proved | `hdd_pointReflection_eq`, `isHddMedian_of_centralSymmetry`, `isHddMedian_segment_of_centralSymmetry` |
| Theorem 6 (`main.tex:201-208`) | Proved | `exists_linear_lower_bound_hdd`, `tendsto_hdd_cocompact_atTop`, `exists_isHddMedian` |
| Theorem 7 (`main.tex:211-243`) | Proved (`d = 2`) | `hdd_not_robust_2D` |
| Theorem 8 (`main.tex:256-262`) | Proved (both forms) | `hdd_not_kStable`, `hdd_not_kStableProse` |
| Theorem 9 (`main.tex:265-276`) | Proved (`d = 2`); positive 1D | `hdd_not_affine_equivariant_2D`, `hdd_affine_equivariant_1D` |
| Theorem 10 (`main.tex:280-288`) | Proved | `hdd_image_of_similarity`, `isHddMedian_iff_of_similarity` |
| Theorem 11 (`main.tex:316-318`) | Proved | `hdd_query_algorithm`, `ramEval_rQueryHdd_eq_hdd`, `ramSteps_rPreprocessHdd_le`, `ramSteps_rQueryHdd_le` |
| Theorem 12 (`main.tex:333-335`) | Proved | `ramEval_rFindExactHddMedian_isHddMedian`, `ramSteps_rFindExactHddMedian_le` |
| Theorem 13 (`main.tex:342-358`) | Proved (repaired box) | `ramEval_rFindApproxHddMedian2D_sharp`, `ramEval_rFindApproxHddMedian2D_spec`, `ramSteps_rFindApproxHddMedian2D_le` |

## Refuted Key Results

- **Theorem 4 (`main.tex:186`, `arXiv:2411.06114`)**: Refuted in `ℝ²` under all standing hypotheses (finite point set in general position) by `Papers.arxiv_2411_06114.exists_generalPosition_no_hddMedian_in_convexHull` and `Papers.arxiv_2411_06114.not_hddMedian_always_in_convexHull`. Explicitly, the 8-point general-position integer configuration `convexHullCounterexample` in `ConvexHullRefutation.lean` has strictly smaller HDD at the origin `(0, 0) ∉ convexHull ℝ convexHullCounterexample` than at every point of `convexHull ℝ convexHullCounterexample`, so no HDD median lies in the convex hull.

**Downstream results not formalized (depend on refuted Theorem 4):** None. Although Section 4.3 (`main.tex:342-358`) initializes its 2D bounding-box bisection from a box enclosing `CH(P)` by citing Theorem 4, Theorem 13 is proved unconditionally in `ApproxMedian2D.lean` by replacing the initial box with the verified `6 a × 6 a` bounding square (`hddMedian_mem_sixDiamSquare_2D`), which is proved to contain every HDD median of `P` in `ℝ²`.

## Formalization Notes

1. **Convex-hull enclosure (`Theorem 4`, `main.tex:186-192`, `arXiv:2411.06114`)**:
   In `d = 1`, every HDD median does lie in `convexHull ℝ P` (`hddMedian_mem_convexHull_1D`). In
   `d = 2`, however, the paper's proof assumes that moving an exterior point `q ∉ CH(P)` toward
   `CH(P)` reduces its distance to every line in `H_P`; in fact, a line determined by two points
   of `P` can pass strictly closer to `q` than to `CH(P)`. The 8-point general-position integer
   configuration `convexHullCounterexample` (`ConvexHullRefutation.lean`) places 6 slightly
   perturbed points near the ray `y = x` (`(1000000 + 100000 k, 1000000 + 100000 k + k^2)` for
   `k = 0, …, 5`) and 2 points on `y = -x` (`(10000, -10000)` and `(20000, -20000)`), yielding
   `hdd convexHullCounterexample 0 < hdd convexHullCounterexample q` for every
   `q ∈ convexHull ℝ convexHullCounterexample`
   (`Papers.arxiv_2411_06114.exists_generalPosition_no_hddMedian_in_convexHull`,
   `Papers.arxiv_2411_06114.not_hddMedian_always_in_convexHull`).
   As a positive replacement sufficient for Theorem 13, we prove that
   every 2D HDD median satisfies `dist m p₀ < 2 * diam(P)` (`hddMedian_dist_lt_two_diam_2D`) and
   hence lies in the `6 a × 6 a` axis-aligned square around any point `p₀ ∈ P`
   (`hddMedian_mem_sixDiamSquare_2D`).
2. **Intersection characterization (`Theorem 3`, `main.tex:145-184`,
   `arXiv:2411.06114`)**: Every general-position point set `P` (`|P| ≥ d + 1`) possesses at least
   one HDD median lying on the intersection of `d` hyperplanes in `H_P`
   (`exists_hddMedian_on_intersection`). When the HDD median is not unique, other medians need not
   lie on any hyperplane of `H_P`: for the 3-point equilateral triangle
   `P = {(0, 0), (2, 0), (1, √3)} ⊂ ℝ²` in strict general position
   (`exists_hddMedian_not_on_intersection_2D`), the centroid `(1, √3 / 3)` is an HDD median lying
   on none of the lines of `H_P`.
3. **Dimension scopes for negative results (`Theorems 7, 8, 9`, `arXiv:2411.06114`)**:
   - In `d = 1`, HDD coincides with the univariate median (`hddMedian_iff_univariateMedian_1D`),
     which is robust (breakdown point `1/2`) and affine equivariant (`hdd_affine_equivariant_1D`).
     Accordingly, `hdd_not_robust_2D` and `hdd_not_affine_equivariant_2D` are proved in `ℝ²`
     matching the paper's constructions (`main.tex:211-243`, `265-276`).
   - For `k`-stability (`main.tex:245-262`), the displayed inequality in Definition 10 (Equation `(11)`) and the prose text
     (`main.tex:253`) state slightly different inequalities; we formalize both (`IsKStable`,
     `IsKStableProse`) and prove that HDD fails both in every dimension `d ≥ 1` (`hdd_not_kStable`,
     `hdd_not_kStableProse`).
4. **2D approximate median bisection (`Theorem 13`, `main.tex:342-358`,
   `arXiv:2411.06114`)**: Beyond initializing with the verified `6 a × 6 a` square
   (`hddMedian_mem_sixDiamSquare_2D`), the bisection step `rElimAxis2D` handles the tie case in
   which the minimum along the dividing line `x = c` or `y = c` is also achieved on the dividing
   line itself by evaluating the exact one-sided directional derivatives (`rCheckDescentSide`),
   guaranteeing a valid half-plane choice without needing a strict descent assumption. Moreover,
   we prove both the proof's sharper bound `a √2 / 2^(m + 1)` (`ramEval_rFindApproxHddMedian2D_sharp`,
   `main.tex:357`) and the theorem statement's `a √2 / 2^(m / 2 + 1)`
   (`ramEval_rFindApproxHddMedian2D_spec`, `main.tex:343`).
5. **Logarithmic-time HDD query data structure (`Theorem 11`, `main.tex:294-318`,
   `arXiv:2411.06114`)**: The paper cites Chazelle's hierarchical cutting point-location structure
   for hyperplane arrangements. To keep the formalization 100% self-contained under standard Lean
   axioms with zero external axioms, `DiscrepancyHalving.lean` through `PointLocation.lean`
   implement and verify a complete deterministic real-RAM cutting-tree data structure with
   `2^d`-orthant homogenization, proving exactness (`ramEval_rQueryHdd_eq_hdd`),
   `O_d(n^{2 d^2 + 2 d})` preprocessing time (`ramSteps_rPreprocessHdd_le`), and `O_d(d log n)`
   query time (`ramSteps_rQueryHdd_le`).

## Upstream Libraries Reused

- **`Mathlib`**: Euclidean spaces (`EuclideanSpace ℝ (Fin d)`), `AffineSubspace`,
  `AffineIndependent`, `convexHull`, `ConvexOn`, `Metric.infDist`, `Submodule.orthogonal`,
  `Matrix`, `Polynomial.roots`, `Nat.clog`, `Nat.sqrt`.
- **`Cslib`**: `Cslib.FreeM` (free monad for the exact real-RAM operation signature `RealRAMOp`
  and cost interpreter `ramSteps`), `Cslib.Query.lowerBoundBy` (verified binary search used inside
  `rMinLinearAbsSum1D`).
- **`CslibFrontier`**: `List.mergeSortM` (verified `O(m log m)` monadic merge sort wrapped by
  `rMergeSort`).
