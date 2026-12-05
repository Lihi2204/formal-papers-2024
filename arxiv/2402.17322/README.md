# Enclosing Points with Geometric Objects (`arXiv:2402.17322`)

Lean 4 (`v4.36.0`) formalization of Timothy M. Chan, Qizheng He, and Jie Xue,
*Enclosing Points with Geometric Objects* (`arXiv:2402.17322v1`).

All definitions, intermediate theorems, non-degenerate joint-hypothesis witnesses, and all four
compiled theorems of `main.tex` (`arXiv:2402.17322v1`) are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2402_17322` (in directory `Papers/arxiv_2402_17322`, exported by
`Papers/arxiv_2402_17322.lean`).

## Source & Attribution

- **Title**: *Enclosing Points with Geometric Objects*
- **Author(s)**: Timothy M. Chan, Qizheng He, Jie Xue
- **Copyright**: Copyright © 2024 Timothy M. Chan, Qizheng He, Jie Xue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.17322 (`arXiv:2402.17322v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Theorems & Fidelity Table

Every compiled theorem in `main.tex` (`arXiv:2402.17322v1`) is formalized 1:1 with explicit
polynomial step bounds and unconditional non-degenerate joint-hypothesis witnesses:

| Source theorem (location) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Theorem 1 (Section 3, line segments; `main.tex:432-434`) | `Papers.arxiv_2402_17322.thm_enclosing_segments`, `witness_enclosing_segments` (`Papers/arxiv_2402_17322/EnclosingSegments.lean`) | Source: finite point set $X \subset \mathbb{R}^2$, finite line segments $\mathcal{S}$ with $n = \lvert X\rvert + \lvert\mathcal{S}\rvert$ and a feasible enclosing subset. Lean: `(X : Finset ℂ) (𝒪 : Finset ClosedSegment) (hfeas : ∃ S ⊆ 𝒪, EnclosesAll X ClosedSegment.toSet S)`. Zero extra or smuggled binders. | Source: polynomial-time $O(\alpha(n)\log n)$-approximation algorithm. Lean: deterministic `enclosingSegmentsAlg X 𝒪` returns `S_out ⊆ 𝒪` with `EnclosesAll X ClosedSegment.toSet S_out`, `(S_out.card : ℝ) ≤ segApproxConst * Nat.inverseAckermann n * Real.log (n + 2) * enclosingOpt`, and `enclosingSegmentsSteps X 𝒪 ≤ segPolySteps n` (explicit polynomial in `n`). | `IsEnclosed` via `TauCeti.filledHull` (`Defs.lean`), `ClosedSegment`, `enclosingOpt`, `Nat.inverseAckermann` (`CslibFrontier`), `PairedDigraph.solveCirculationLP` (`Cslib.Algorithms.Ellipsoid`), `exists_unwindPolygon`, `derandomizedRound` (`Cslib.PessimisticEstimator.greedy`), `exists_segment_outerFace_circulation` (`SegmentOuterFace.lean`). | Jointly inhabited non-degenerately by `witness_enclosing_segments` (4 boundary segments of $[-1,1]^2$ enclosing $0$, `1 ≤ enclosingOpt`); empty-$X$ edge case handled cleanly; zero `sorry`; standard Lean axioms only. | `FAITHFUL` |
| Theorem 2 (Appendix A, similarly-sized fat pseudo-disks; `main.tex:526-528`) | `Papers.arxiv_2402_17322.thm_enclosing_fatPseudoDisks`, `thm_enclosing_unitDisks`, `thm_enclosing_unitSquares`, `witness_enclosing_fatPseudoDisks` (`Papers/arxiv_2402_17322/PseudoDisks.lean`) | Source: finite point set $X$, finite family $\mathcal{O}$ of convex similarly-sized fat pseudo-disks ($D_O^- \subseteq O \subseteq D_O^+$ with radii $r^-, r^+$, pairwise boundaries intersect $\le 2$ times), plus unit-disk and unit-square instances. Lean: `{ι : Type*} {rMinus rPlus : ℝ} {𝒪 : Finset ι} {obj : ι → Set ℂ} (hfat : FatPseudoDiskFamily rMinus rPlus 𝒪 obj) (X : Finset ℂ) (hfeas : ∃ S ⊆ 𝒪, EnclosesAll X obj S)`; specializations require distinct centers (`Set.InjOn`) for unit disks and non-overlapping edge lines for unit squares so boundaries intersect $\le 2$ times. | Source: polynomial-time $O(1)$-approximation (constant depending on $r^+/r^-$). Lean: returns `S_out ⊆ 𝒪` and augmentation count `augs` with `EnclosesAll X obj S_out`, `S_out.card ≤ fatApproxFactor rMinus rPlus * enclosingOpt X obj 𝒪`, and `augs ≤ fatDualAugBound rMinus rPlus 𝒪.card` ($O(\lvert\mathcal{O}\rvert^6)$ Edmonds–Karp augmentations). | `FatPseudoDiskFamily`, `IsEnclosed`, `enclosingOpt`, `exists_sparse_segments_for_fatPseudoDisks` (`PseudoDisksSparse.lean`), `two_pairs_enclose_cell_pair` (`PseudoDisksTwoPairs.lean`), `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense` (`CslibFrontier`), dual arrangement network (`LineArrangementDual.lean`). | Jointly inhabited non-degenerately by `witness_enclosing_fatPseudoDisks` (4 unit disks centered at $(\pm 9/10, \pm 9/10)$ enclosing $0$, `1 ≤ enclosingOpt`); aspect-ratio constant independent of $\lvert X\rvert, \lvert\mathcal{O}\rvert$; zero `sorry`; standard Lean axioms only. | `FAITHFUL` |
| Theorem 3 (Appendix B, $s$-intersecting planar curves; `main.tex:548-551`) | `Papers.arxiv_2402_17322.thm_enclosing_curves`, `witness_enclosing_curves` (`Papers/arxiv_2402_17322/EnclosingCurves.lean`) | Source: finite point set $X$, finite family $\mathcal{O}$ of planar curves pairwise intersecting at most $s = O(1)$ times ($n = \lvert X\rvert + \lvert\mathcal{O}\rvert$), with a feasible enclosing subset. Lean: `{ι : Type*} {s : ℕ} (X : Finset ℂ) (𝒪 : Finset ι) (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s 𝒪 curve) (hfeas : ∃ S ⊆ 𝒪, EnclosesAll X (fun i ↦ (curve i).toSet) S)`. Holds for every `s : ℕ` (including `s = 0` via `TauCeti.janiszewski`). | Source: polynomial-time $O((\lambda_{s+2}(n)/n)\log n)$-approximation. Lean: deterministic `enclosingCurvesAlg X 𝒪 curve hpw` returns `S_out ⊆ 𝒪` with `EnclosesAll X (fun i ↦ (curve i).toSet) S_out`, `(S_out.card : ℝ) ≤ curveApproxConst s * (dsMax (s + 2) n / n) * Real.log (n + 2) * enclosingOpt`, and `enclosingCurvesSteps ≤ curvePolySteps s n` (polynomial in `n` for fixed `s`). | `PlanarCurve` (rectifiable injective Jordan arcs via `TauCeti.AbsolutelyContinuousOnInterval`), `PairwiseInterBound`, `dsMax` (`DavenportSchinzel.lean`), `curveChordGraph` + spanning-forest potential (`CurveChordGraph.lean`), `solveCirculationLPBounded` (`CirculationLPBounded.lean`), `exists_unwindCurveCycle` (`CurveUnwinding.lean`), `exists_outerFace_chord_circulation` (`OuterFaceComplexity.lean`). | Jointly inhabited non-degenerately by `witness_enclosing_curves` (right and left unit semicircles with $s = 2$ enclosing $0$, `1 ≤ enclosingOpt`); empty-$X$ and $s = 0$ edge cases handled cleanly; zero `sorry`; standard Lean axioms only. | `FAITHFUL` |
| Theorem 4 (Appendix B, closed disks; `main.tex:555-558`) | `Papers.arxiv_2402_17322.thm_enclosing_disks`, `witness_enclosing_disks` (`Papers/arxiv_2402_17322/EnclosingDisks.lean`) | Source: finite point set $X \subset \mathbb{R}^2$, finite family $\mathcal{O}$ of closed Euclidean disks ($n = \lvert X\rvert + \lvert\mathcal{O}\rvert$), with a feasible enclosing subset. Lean: `(X : Finset ℂ) (𝒪 : Finset ClosedDisk) (hfeas : ∃ S ⊆ 𝒪, EnclosesAll X ClosedDisk.toSet S)`. Zero extra or smuggled binders. | Source: polynomial-time $O(\log n)$-approximation. Lean: deterministic `enclosingDisksAlg X 𝒪` returns `S_out ⊆ 𝒪` with `EnclosesAll X ClosedDisk.toSet S_out`, `(S_out.card : ℝ) ≤ diskApproxConst * Real.log (n + 2) * enclosingOpt` (`diskApproxConst = 9792`), and `enclosingDisksSteps X 𝒪 ≤ diskPolySteps n` (explicit polynomial in `n`). | `ClosedDisk`, `nonRedundantDisks`, `diskSemi` (`DiskGeometry.lean`), `exists_disk_outerFace_circulation` (`≤ 16 |S|` Kedem–Livne–Pach–Sharir bound, `DiskUnionComplexity.lean`), `curveChordGraph`, `solveCirculationLP`, `exists_unwindCurveCycle`, `derandomizedRound`. | Jointly inhabited non-degenerately by `witness_enclosing_disks` (4 closed disks of radius $5/4$ centered at $(\pm 1, \pm 1)$ enclosing $0$, `1 ≤ enclosingOpt`); empty-$X$ edge case handled cleanly; zero `sorry`; standard Lean axioms only. | `FAITHFUL` |

## Upstream Libraries Reused

This formalization builds directly on canonical definitions and certified algorithms from
`Mathlib`, `TauCeti`, and `CslibFrontier` without duplicating upstream machinery:

- **`TauCeti`**: `TauCeti.filledHull`, `TauCeti.filledHull_sphere`,
  `TauCeti.not_joinedIn_compl_image_coe`, `TauCeti.janiszewski`,
  `TauCeti.AbsolutelyContinuousOnInterval`, `TauCeti.Contour.windingNumber` (concatenation,
  reparametrization, local constancy, disk crosscut, tangent jump, Jordan curve winding
  $\lvert w \rvert \le 1$), and `TauCeti.Geometry.Polygon.Simple`.
- **`CslibFrontier`**:
  - `CslibFrontier.Algorithms.Ellipsoid.Basic` (`Cslib.Algorithms.Ellipsoid.run`,
    `center_mem_of_ball_subset`) — certified ellipsoid solver powering `solveCirculationLP` and
    `solveCirculationLPBounded`.
  - `CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp` (`edmondsKarpDense`, `Network`,
    `maxFlow_eq_minCut`) — certified polynomial-time dual min-cut solver for `PseudoDisks.lean`.
  - `CslibFrontier.Foundations.Combinatorics.PessimisticEstimator` (`Cslib.PessimisticEstimator.greedy`)
    — deterministic Raghavan rounding in `FlowRounding.lean`.
  - `CslibFrontier.Foundations.Data.Nat.InverseAckermann` (`Nat.inverseAckermann`) — canonical
    inverse Ackermann function used in `DavenportSchinzelOrder3.lean`, `SegmentOuterFace.lean`,
    and `EnclosingSegments.lean`.
  - `CslibFrontier.Foundations.Geometry.Polygonal.RayParity` (`Cslib.Polygonal.rayCrosses`,
    `polyTrace`, `polyEdges`) — canonical polygonal ray-casting geometry in `PolygonalWinding.lean`.

## Module Structure

All modules live under `Papers/arxiv_2402_17322/`:

- **Core definitions & geometry**:
  `Defs.lean`, `PolygonalWinding.lean`, `PolygonalUnwinding.lean`, `CurveWinding.lean`,
  `CurveArrangement.lean`, `DiskGeometry.lean`.
- **Davenport–Schinzel & planar graph bounds (unconditional)**:
  `DavenportSchinzel.lean` (general $(n,s)$ Davenport–Schinzel bounds & alphabet scaling),
  `DavenportSchinzelOrder3.lean` (Hart–Sharir / Klazar–Nivasch $\lambda_3(n) = O(n\alpha(n))$),
  `PlanarGraphBounds.lean` (Euler / planar-graph edge bounds for disk union complexity).
- **Outer-face combinatorial complexity (unconditional)**:
  `FeelerTree.lean`, `OuterFaceDiskCrosscut.lean`, `OuterFaceSubdiv.lean`,
  `OuterFaceSelfDisjoint.lean`, `OuterFaceFeelers.lean`, `OuterFaceGapDS.lean`,
  `OuterFaceComplexity.lean` (Guibas–Sharir–Sifrony $O(\lambda_{s+2}(n))$),
  `SegmentOuterFace.lean` (Pollack–Sharir–Sifrony $O(n\alpha(n))$),
  `DiskUnionComplexity.lean` (Kedem–Livne–Pach–Sharir $O(n)$).
- **Circulation LP, flow decomposition, curve unwinding, and rounding**:
  `CirculationLP.lean`, `CirculationLPBounded.lean`, `FlowRounding.lean`,
  `CurveCycleOps.lean`, `CurveUnwindingCaseD.lean`, `CurveUnwinding.lean`, `CurveChordGraph.lean`.
- **Framework 1 — Sparsification & dual min-cut for fat pseudo-disks**:
  `LineArrangementFaces.lean`, `LineArrangement.lean`, `LineArrangementDual.lean`,
  `LineArrangementCirc.lean`, `PseudoDisksGrid.lean`, `PseudoDisksTwoPairs.lean`,
  `PseudoDisksSparse.lean`, `PseudoDisks.lean` (**Theorem 2**).
- **Framework 2 — Headline LP-rounding algorithms**:
  `EnclosingSegments.lean` (**Theorem 1**), `EnclosingCurves.lean` (**Theorem 3**),
  `EnclosingDisks.lean` (**Theorem 4**).

## Formalization Notes

- **Self-contained Appendix A sparsification proof**: Appendix A of the `arXiv:2402.17322v1`
  preprint (`main.tex:480, 492-525`) refers to an earlier sparsification-and-min-cut section and
  its two-pairs observation whose TeX section is omitted from `main.tex`. The formalization
  provides a complete self-contained proof of the grid sparsification, four-object cell-pair
  enclosure property, sparse straight-line reduction, and dual arrangement min-cut in
  `PseudoDisksGrid.lean`, `PseudoDisksTwoPairs.lean`, `PseudoDisksSparse.lean`, and
  `PseudoDisks.lean`.
- **Duplicate TeX label in `main.tex`**: In the `arXiv:2402.17322v1` LaTeX source, both
  Theorem 1 (Section 3, line segments, `main.tex:432`) and Theorem 2 (Appendix A,
  similarly-sized fat pseudo-disks, `main.tex:526`) share the same TeX label identifier
  (`thm:enclosing_segments`). The Lean formalization exposes them under distinct names
  `Papers.arxiv_2402_17322.thm_enclosing_segments` (Theorem 1) and
  `Papers.arxiv_2402_17322.thm_enclosing_fatPseudoDisks` (Theorem 2).
- **Deterministic rounding and exact-arithmetic complexity**: Following the paper's derandomization
  remark (`main.tex:417`), all LP-rounding algorithms are formalized deterministically via
  Raghavan's method of conditional probabilities (`Cslib.PessimisticEstimator.greedy`), with
  explicit polynomial step bounds over exact real arithmetic (`Cslib.Algorithms.Ellipsoid` and
  `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense`).
