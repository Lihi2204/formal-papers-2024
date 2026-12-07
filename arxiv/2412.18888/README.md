# Gromov–Hausdorff Geometry of Metric Trees (`arXiv:2412.18888v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. O. Ivanov, I. N. Mikhailov, and A. A. Tuzhilin, *Gromov–Hausdorff Geometry of Metric Trees* (`arXiv:2412.18888v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2412.18888v1`, *Gromov–Hausdorff Geometry of Metric Trees* by A. O. Ivanov, I. N. Mikhailov, and A. A. Tuzhilin) during Lean 4 formalization, together with formalized counterexamples and amended statements.

1. **Section 7 (Canonical Hausdorff geodesics), definition of $C_t$ and proof of Theorem 7.1 (`main.tex`, line 454 and lines 467–471)**
   - **Original statement**: Line 454 defines $C_t = B_t(A) \cap B_{dt}(B)$ for $t \in [0, d]$ where $d = d_H(A, B)$, and lines 467–471 likewise write $dt$ and $st$ in place of $d - t$, $d - s$, and $s - t$.
   - **Why it is false as printed**: Taking $X = \mathbb{R}$, $A = \{0\}$, and $B = \{2\}$, we have $d = d_H(A, B) = 2$ and $0 \in [0, d]$, whereas the literal product formula gives
     $$B_0(A) \cap B_{d \cdot 0}(B) = \{0\} \cap \{2\} = \emptyset,$$
     contradicting the claim of Theorem 7.1 that every $C_t$ is nonempty.
   - **Counterexample and formalization**: Formalized in `Papers.arxiv_2412_18888.literalProductHausdorffCurve_eq_empty_witness` (`Papers/arxiv_2412_18888/CloudGeodesics.lean`). With the intended radius $d - t$, i.e., $C_t = B_t(A) \cap B_{d - t}(B)$, Theorem 7.1 holds in full generality and is proved in `Papers.arxiv_2412_18888.nonempty_canonicalHausdorffCurve`, `Papers.arxiv_2412_18888.eVariationOn_canonicalHausdorffCloseds_eq`, and `Papers.arxiv_2412_18888.isGeodesicSegment_canonicalHausdorffCurve`.

2. **Section 9 (New geodesics in Gromov–Hausdorff class), Corollary 9.4 (`main.tex`, lines 579–585)**
   - **Original statement & proof**: Corollary 9.4 states that for any metric tree $T$ with finite vertex degrees and any nonempty closed subset $X \subseteq T$ satisfying $\partial_X T = \emptyset$ or $d_H(X, T) > \overrightarrow{d_H}(\partial_X T, X)$, the canonical Hausdorff geodesic connecting $X$ to $T$ is a shortest curve in the cloud $[T]$. Its proof (line 584) asserts: *"Since the degree of each vertex $T$ is finite, then $T$ is proper."*
   - **Why two hypotheses are needed**:
     1. *Omitted finite-distance hypothesis $d_H(X, T) < \infty$*: Unlike Corollary 9.3 (line 572, which explicitly assumes $d_{\mathrm{GH}}(X, \mathbb{R}) < \infty$), Corollary 9.4 omits $d_H(X, T) < \infty$. On the proper metric tree $T = \mathbb{R}$ (with vertex set $\mathbb{Z}$, where every vertex has degree $2$), the closed nonempty subset $X = (-\infty, 0] \cup \{k^2 : k \in \mathbb{N}\}$ satisfies $\partial_X \mathbb{R} = \emptyset$, yet $d_H(X, \mathbb{R}) = d_{\mathrm{GH}}(X, \mathbb{R}) = \infty$, so $X$ does not belong to the cloud $[\mathbb{R}]$ and the canonical Hausdorff geodesic (defined in Section 7 only when $d = d_H(A, B) < \infty$) is undefined.
     2. *Finite vertex degrees alone do not imply properness*: Under Section 6's definition of metric trees via arbitrary families of real segments, gluing segments $[0, 2^{-(n+1)}]$ ($n \in \mathbb{N}$) end-to-end along a ray produces a metric tree isometric to $[0, 1)$ in which every vertex has degree $1$ or $2$, yet $T$ is not complete and therefore not proper. Properness follows from local finiteness together with a positive lower bound on edge lengths ($\inf_e \ell(e) > 0$).
   - **Counterexample and formalization**:
     - The infinite-distance counterexample on $T = \mathbb{R}$ is formalized in `Papers.arxiv_2412_18888.infiniteHausdorffDistZeroBoundaryWitness` (`Papers/arxiv_2412_18888/CloudGeodesics.lean`).
     - The non-proper dyadic ray metric tree with vertex degrees $\le 2$ is formalized in `Papers.arxiv_2412_18888.not_properSpace_dyadicSegmentTree`, and properness under local finiteness plus positive infimal edge length is proved in `Papers.arxiv_2412_18888.properSpace_of_isLocallyFinite_of_hasPosInfEdgeLen` (`Papers/arxiv_2412_18888/SegmentMetricGraphs.lean`).
     - Under the restored hypothesis $d_H(X, T) < \infty$, Corollary 9.4 is proved for every proper metric tree in `Papers.arxiv_2412_18888.isGeodesicSegment_ghCloudCanonicalCurve_metricTree` and for locally finite segment-glued metric trees with positive infimal edge length in `Papers.arxiv_2412_18888.isGeodesicSegment_ghCloudCanonicalCurve_segmentTree` (`Papers/arxiv_2412_18888/CloudGeodesics.lean`).

## Source & Attribution

- **Title**: *Gromov–Hausdorff Geometry of Metric Trees*
- **Authors / Creators**: A. O. Ivanov, I. N. Mikhailov, A. A. Tuzhilin
- **Copyright**: Copyright © 2024 A. O. Ivanov, I. N. Mikhailov, A. A. Tuzhilin
- **Identifier & URL**: `arXiv:2412.18888v1` (`math.MG`, 2024-12-25) — https://arxiv.org/abs/2412.18888
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: Provided without warranties as set forth in CC BY 4.0 §5.
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint, translating its definitions, theorems, and proofs into Lean 4.
- **Non-Endorsement Notice**: No endorsement by the original authors or licensors is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2412_18888` and are re-exported by `Papers/arxiv_2412_18888.lean`:

| Module | Paper Sections & Results | Main Formalized Declarations |
| --- | --- | --- |
| `Papers/arxiv_2412_18888/UltrametrizationAndKuratowski.lean` | §2 Preliminaries; §4 Ultrametrization (Theorem 4.1, Corollary 4.2, Corollary 4.3, Note 4.4); §5 Kuratowski's Embedding (Theorem 5.1, Lemma 5.2, Corollary 5.3); §8 $2t(X) = 2\tilde{t}(X) = \operatorname{diam} U(X)$ | `orientedHausdorffEDist`, `two_mul_correspondenceEGHDist_punit_eq_ediam`, `two_mul_correspondenceEGHDist_punit_right_eq_ediam`, `DottedLine`, `Ultrametrization`, `correspondenceEGHDist_ultrametrization_le`, `correspondenceEGHDist_ultrametrization_eq_zero`, `correspondenceEGHDist_eq_and_ultrametrization_eq_of_zero`, `IsDottedConnected`, `isDottedConnected_of_pathConnectedSpace`, `isometry_kuratowskiEmbedding`, `KuratowskiSegmentSpace`, `pathConnectedSpace_kuratowskiSegmentSpace`, `correspondenceEGHDist_kuratowskiSegmentSpace_le`, `isDottedConnected_iff_forall_pos_exists_pathConnected`, `two_mul_pathConnectedGHDist_eq_ediam_ultrametrization` |
| `Papers/arxiv_2412_18888/EuclideanCoboundedness.lean` | §3 Subsets of $\mathbb{R}^n$ at finite Gromov–Hausdorff distance (Theorem 3.1) | `correspondenceEGHDist_euclideanSpace_lt_top_iff_exists_isCover`, `correspondenceEGHDist_euclideanSpace_lt_top_iff_hausdorffEDist_lt_top`, `correspondenceEGHDist_euclideanSpace_eq_top_iff_hausdorffEDist_eq_top`, `correspondenceEGHDist_real_lt_top_iff_hausdorffEDist_lt_top` |
| `Papers/arxiv_2412_18888/SegmentMetricGraphs.lean` | §6 Topological graphs and segment-glued metric trees, degree-$1$ boundary $\partial T$, Lemma 6.2, and properness under finite degrees and positive infimal edge length | `SegmentFamily`, `EndpointSetoid`, `SegmentGraph`, `toMetricGraph`, `SegmentMetricSpace`, `IsTreeGraph`, `IsSegmentTree`, `isRealTree_of_isTreeGraph`, `treeBoundary`, `segmentTreeBoundary`, `isConnected_closedNeighborhood_image_of_isLengthSpace`, `isConnected_closedNeighborhood_image_of_isGeodesicSpace`, `properSpace_of_isLocallyFinite_of_hasPosInfEdgeLen`, `not_properSpace_dyadicSegmentTree` |
| `Papers/arxiv_2412_18888/InfiniteMetricTrees.lean` | §8 Relative interior $\operatorname{Int}_X T$, relative boundary $\partial_X T$, Theorem 8.2; §6 Theorem 6.1 | `relativeInterior`, `relativeBoundary`, `eq_metricSegment_of_isArcBetween`, `correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary`, `correspondenceEGHDist_segmentMetricSpace_eq_hausdorffEDist`, `correspondenceEGHDist_isTreeGraph_eq_hausdorffEDist`, `orientedHausdorffEDist_treeBoundary_eq_relativeBoundary`, `correspondenceEGHDist_eq_hausdorffEDist_of_isMetricTree`, `toReal_correspondenceEGHDist_eq_hausdorffDist_of_isMetricTree` |
| `Papers/arxiv_2412_18888/CloudGeodesics.lean` | §7 Canonical Hausdorff geodesics (Theorem 7.1); §9 Cloud geodesics (Theorem 9.1, Theorem 9.2, Corollary 9.3, Corollary 9.4, Theorem 9.5, and final unlabelled Corollary) | `canonicalHausdorffCurve`, `nonempty_canonicalHausdorffCurve`, `hausdorffEDist_canonicalHausdorffCurve`, `eVariationOn_canonicalHausdorffCloseds_eq`, `isGeodesicSegment_canonicalHausdorffCurve`, `literalProductHausdorffCurve_eq_empty_witness`, `ghCloudCanonicalCurve`, `isGeodesicSegment_ghCloudCanonicalCurve`, `eVariationOn_ghCloudCanonicalCurve_eq`, `correspondenceEGHDist_real_eq_hausdorffEDist`, `isGeodesicSegment_ghCloudCanonicalCurve_real`, `isGeodesicSegment_ghCloudCanonicalCurve_metricTree`, `isGeodesicSegment_ghCloudCanonicalCurve_segmentTree`, `infiniteHausdorffDistZeroBoundaryWitness`, `RealLinfty`, `intLatticeLinfty`, `hausdorffEDist_intLatticeLinfty_univ`, `correspondenceEGHDist_intLatticeLinfty_eq_hausdorffEDist`, `isGeodesicSegment_ghCloudCanonicalCurve_intLatticeLinfty` |
| `Papers/arxiv_2412_18888.lean` | Root umbrella module re-exporting all five submodules | Public imports for all modules above |
