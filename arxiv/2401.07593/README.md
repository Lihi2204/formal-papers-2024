# Formalization of *The Largest Empty Sphere Problem in 3D Hollowed Point Clouds* (`arXiv:2401.07593`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Netzer Moriya's *The Largest Empty Sphere Problem in 3D
Hollowed Point Clouds* (`arXiv:2401.07593`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record verified statement discrepancies between the compiled LaTeX source
(`Largest_Empty_Sphere_Problem_4.tex`, `arXiv:2401.07593`) and its
Lean 4 formalization, together with routine formalization hypotheses made explicit in Lean.

### Note

#### Section 3.1 Objective Function (`Largest_Empty_Sphere_Problem_4.tex`, lines 150--155)

* **Source location**: Section 3.1 (*Mathematical Formulation*), line 153 of
  `Largest_Empty_Sphere_Problem_4.tex` (`arXiv:2401.07593`).
* **Description**: Section 3 (lines 133--134, 146--147) and Section 4.1.1 (lines 221--222) state
  the Largest Empty Sphere Problem as maximizing the sphere radius $r$ subject to the cavity
  constraint $c \in \Omega$ and $\phi(c, r) = \min_{p \in P} \|c - p\| - r \ge 0$ (with $r \ge 0$).
  In contrast, Section 3.1 (line 153) writes
  $$
  (c^*, r^*) = \arg\max_{(c, r)} \phi(c, r)
  $$
  subject to $\phi(c, r) \ge 0$ and the hollow-structure constraints. Because $\phi(c, r)$ is
  strictly decreasing in $r$, any feasible pair $(c, r)$ with $r > 0$ has strictly smaller
  $\phi$-value than the zero-radius feasible pair $(c, 0)$ (so maximizing $\phi(c, r)$ over
  $r \ge 0$ forces $r^* = 0$ rather than the largest empty sphere radius), and if $r$ is not
  bounded below by $r \ge 0$ then $\phi(c, r) \to +\infty$ as $r \to -\infty$.
* **Lean counterexamples**:
  - General metric counterexamples in `Papers/arxiv_2401_07593/EmptySphere.lean`:
    - `LargestEmptySphere.not_isMaxOn_auxPhi_of_radius_pos`: for any nonempty finite cloud $P$
      in a metric space, any cavity domain $\Omega$, and any feasible sphere $s$ with $s.\mathrm{radius} > 0$,
      $(s.\mathrm{center}, s.\mathrm{radius})$ does not maximize $\phi(c, r)$ on
      $\{(c, r) \mid c \in \Omega \wedge 0 \le r \wedge 0 \le \phi(c, r)\}$.
    - `LargestEmptySphere.not_bddAbove_auxPhi_of_unconstrained_radius`: without $0 \le r$,
      $\{\phi(c, r) \mid 0 \le \phi(c, r)\}$ is not bounded above.
  - Concrete 3D hollowed point-cloud witness in `Papers/arxiv_2401_07593/ConfigurationsAndComplexity.lean`:
    - `LargestEmptySphere.argMax_auxPhi_fails_on_octahedralShellCloud`: on the 12-point 3D
      octahedral shell cloud `octahedralShellCloud` (6 inner points at radius $1$ and 6 outer
      points at radius $6/5$, with $\Omega = \mathrm{conv}(P)$ and $0 \in \mathrm{int}(\Omega)$),
      the unique largest empty sphere is $\langle 0, 1 \rangle$ with $\phi(0, 1) = 0$, whereas
      the feasible point $\langle 0, 0 \rangle$ has $\phi(0, 0) = 1 > 0$, so $(0, 1)$ is not a
      maximizer of $\phi(c, r)$ on the feasible set.
* **Amended formulation in Lean**:
  `LargestEmptySphere.IsFeasibleEmptySphere` and `LargestEmptySphere.IsLargestEmptySphere` in
  `Papers/arxiv_2401_07593/EmptySphere.lean` formalize the intended problem from Section 3 (lines
  133--134, 146--147) and Section 4.1.1 (lines 221--222): maximize `s.radius` subject to
  `s.center ∈ Ω ∧ 0 ≤ s.radius ∧ 0 ≤ auxPhi P hP s.center s.radius`
  (`isFeasibleEmptySphere_iff_auxPhi`), for which existence on compact $\Omega$ and
  $\mathrm{conv}(P)$ is proved (`exists_isLargestEmptySphere_of_isCompact`,
  `exists_isLargestEmptySphere_convexHull_finThree`), and uniqueness at $\langle 0, 1 \rangle$ is
  verified on `octahedralShellCloud` (`eq_zero_of_isLargestEmptySphere_octahedralShellCloud`).

### Routine Formalization Notes

The following standard standing hypotheses are made explicit in the Lean signatures:

* **Nonempty cloud $P$**: `clearanceRadius` and `auxPhi` take `P.Nonempty` so $\min_{p \in P} d(c, p)$
  is well-defined without vacuous infimum defaults.
* **Bounded cavity domain $\Omega$**: As required in Section 3 (lines 133--134, 142--143, 154),
  `IsLargestEmptySphere` restricts `s.center` to a domain $\Omega$; `not_bddAbove_radius_unconstrained`
  confirms that omitting any boundedness constraint on $c$ permits arbitrarily large empty spheres.
* **Nonempty interior cloud $P \setminus P_{\mathrm{CH}}$**: Equation (1) (Section 4.1.1, line 209)
  divides by $|P \setminus P_{\mathrm{CH}}|$, so `mdsScore` and `IsBestHullSegment` explicitly assume
  `(interiorCloud P).Nonempty`.
* **Segment discretization parameter $k$**: Section 4 (line 176) specifies $3 \le k \le n$; the
  grid discretization theorems (`segmentSample_approx_clearanceRadius` and
  `dvSegmentSample_approx_clearanceRadius`) in `MieAlgorithm.lean` hold for all $2 \le k$,
  `exists_dvSegmentSample_for_isBestHullSegment` targets $3 \le k$, and
  `three_le_card_of_interiorCloud_nonempty` proves $3 \le n$ whenever
  $(P \setminus P_{\mathrm{CH}})$ is nonempty.

## Source & Attribution

- **Title**: *The Largest Empty Sphere Problem in 3D Hollowed Point Clouds*
- **Author(s)**: Netzer Moriya
- **Source**: https://arxiv.org/abs/2401.07593 (`arXiv:2401.07593v1`, 2024-01-15, `math.OC`; staged
  source metadata records no version suffix)
- **Copyright**: Copyright © 2024 Netzer Moriya (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/; legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties (see Section 5 of CC BY 4.0 at
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an
  AI-generated formalization adapted from the source preprint (mathematical statements, models, and
  proofs translated and formalized in Lean 4); no endorsement by or affiliation with the original
  author or copyright holder is implied.

## Scope & Verification

- **Verification status**: Complete, `sorry`-free formalization compiling cleanly under Lean 4
  (`v4.36.0`) using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **What is formalized**:
  - The Section 3 and Section 3.1 LESP formulation, clearance radius, auxiliary margin function
    $\phi(c, r) = \min_{p \in P} d(c, p) - r$, feasibility and optimality predicates, existence on
    compact domains and convex hulls, Hahn--Banach contact-hull and Voronoi/Delaunay/medial-axis
    optimality theorems, necessity of the cavity constraint, and formal analysis of the Section 3.1
    objective expression.
  - The Section 4 and Section 4.1.1 convex-hull vertex decomposition $P_{\mathrm{CH}}$ and interior
    cloud $P \setminus P_{\mathrm{CH}}$, closed-form point-to-segment projection and distance,
    Equation (1) Minimal Distance Scoring (`mdsScore`), and existence of optimal hull segments.
  - The Maximal Internal Envelope (MIE) algorithm steps from Sections 4, 4.1, 4.2, and Table 1:
    Delaunay--Voronoi (DV) points along segments and existence in the interior of optimal hull
    segments, interior clearance maximizers, dynamic expanding spheres, MIE contact sets
    $C^{\mathrm{MIE}} \subseteq P$, uniform and DV-anchored bidirectional segment discretization
    (`segmentSampleCenters` and `dvSegmentSampleCenters`, $3 \le k \le n$, with $k$ points per
    half-segment for `dvSegmentSampleCenters`), an
    iterative MIE loop (`mieLoopCenters`, `mieLoopContacts`, `mieLoopSpheres`) stabilizing within
    $|P|$ steps (`exists_mieLoop_termination`), candidate set $S^{\mathrm{LES}}$, and max-radius
    selection.
  - Explicit finite symmetric 3D realizations of the two point-cloud configuration families from
    Sections 4, 5.1, and 5.2 (`octahedralShellCloud` and `twoOffsetSpheresCloud`), including exact
    `convexHullVertices` / `interiorCloud` characterizations, `IsLargestEmptySphere` uniqueness /
    two-sphere classification, and `IsBestHullSegment` optimality for both configurations, together
    with concrete algorithm operation-count bounds (`hullPairCount`, `mdsEvalCount`,
    `segmentScanEvalCount`) and the Section 4.1.2 / 5.3 asymptotic complexity comparisons.
- **Scope notes**:
  - External 2D higher-order polygon/segment update procedures cited to Moriya (2023b,
    `arXiv:2312.17533`), empirical simulation timings/figures (Figures 1--5), and the original
    random point coordinates not present in the LaTeX source are outside the scope of the paper's
    formal text.
  - Step 11--12 iterative termination (`exists_mieLoop_termination`, building on
    `exists_stabilization_of_monotone_mieChain` and `exists_stabilization_of_monotone_mieCenters`)
    parameterizes the external higher-order update rule as `nextCenters : Finset X → Finset X`
    and proves permanent stabilization of centers, $C^{\mathrm{MIE}}_t$, and $S^{\mathrm{LES}}_t$
    within $|P|$ iterations.
  - See `## Formalization Notes` for the verified statement discrepancy in Section 3.1 (line 153)
    together with its general metric and concrete 3D Lean counterexamples.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 3, Sec. 3.1 | [EmptySphere.lean](Papers/arxiv_2401_07593/EmptySphere.lean) | `clearanceRadius`, `auxPhi`, `IsFeasibleEmptySphere`, `IsLargestEmptySphere`, `exists_isLargestEmptySphere_convexHull_finThree`, `center_mem_interior_convexHull_contactSites_of_isLargestEmptySphere`, `exists_isDelaunayPair_of_isLargestEmptySphere_finThree`, `not_bddAbove_radius_unconstrained`, `not_isMaxOn_auxPhi_of_radius_pos`, `not_bddAbove_auxPhi_of_unconstrained_radius` |
| Sec. 4, Sec. 4.1.1 Eq. (1), Table 1 Steps 1--5 | [ConvexHullSegments.lean](Papers/arxiv_2401_07593/ConvexHullSegments.lean) | `convexHullVertices`, `interiorCloud`, `segDist`, `segProj`, `mdsScore`, `IsBestHullSegment`, `exists_isBestHullSegment_of_interiorCloud_nonempty` |
| Sec. 4, Sec. 4.1, Sec. 4.2, Table 1 Steps 6--13, Sec. 5 | [MieAlgorithm.lean](Papers/arxiv_2401_07593/MieAlgorithm.lean) | `IsDVPointOnSegment`, `exists_isDVPointOnSegment_of_isBestHullSegment`, `expandingSphere`, `mieContactPoints`, `segmentSampleCenters`, `dvSegmentSampleCenters`, `dvSegmentSample_approx_clearanceRadius`, `exists_dvSegmentSample_for_isBestHullSegment`, `mieLoopCenters`, `mieLoopContacts`, `mieLoopSpheres`, `exists_mieLoop_termination`, `candidateSpheres`, `selectMaxRadiusSphere` |
| Sec. 4, Sec. 4.1.2, Sec. 5.1--5.3 | [ConfigurationsAndComplexity.lean](Papers/arxiv_2401_07593/ConfigurationsAndComplexity.lean) | `octahedralShellCloud`, `isLargestEmptySphere_octahedralShellCloud`, `eq_zero_of_isLargestEmptySphere_octahedralShellCloud`, `isBestHullSegment_antipodal_octahedralShellCloud`, `argMax_auxPhi_fails_on_octahedralShellCloud`, `twoOffsetSpheresCloud`, `leftOffsetSphere_isFeasibleEmptySphere`, `rightOffsetSphere_isFeasibleEmptySphere`, `waistSphere_isFeasibleEmptySphere`, `hullPairCount`, `mdsEvalCount`, `segmentScanEvalCount`, `hullPairCount_le_pairGenComplexity_of_hull_fraction`, `hullComplexity_isLittleO_pairGenComplexity`, `hullComplexity_isLittleO_overallComplexity`, `firstOrderLes_isLittleO_overallComplexity` |
| Sec. 5.1--5.2 (Config. 2 full analysis) | [TwoOffsetAnalysis.lean](Papers/arxiv_2401_07593/TwoOffsetAnalysis.lean) | `twoOffsetWaistCloud`, `twoOffsetOuterCloud`, `convexHullVertices_twoOffsetSpheresCloud`, `interiorCloud_twoOffsetSpheresCloud`, `isLargestEmptySphere_leftOffsetSphere`, `isLargestEmptySphere_rightOffsetSphere`, `eq_left_or_right_of_isLargestEmptySphere_twoOffsetSpheresCloud`, `mdsScore_antipodal_twoOffsetSpheresCloud`, `isBestHullSegment_antipodal_twoOffsetSpheresCloud`, `hullPairCount_twoOffsetSpheresCloud` |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2401_07593.EmptySphere Papers.arxiv_2401_07593.ConvexHullSegments Papers.arxiv_2401_07593.MieAlgorithm Papers.arxiv_2401_07593.ConfigurationsAndComplexity Papers.arxiv_2401_07593.TwoOffsetAnalysis
lake exe axioms --module Papers.arxiv_2401_07593.EmptySphere
lake exe axioms --module Papers.arxiv_2401_07593.ConvexHullSegments
lake exe axioms --module Papers.arxiv_2401_07593.MieAlgorithm
lake exe axioms --module Papers.arxiv_2401_07593.ConfigurationsAndComplexity
lake exe axioms --module Papers.arxiv_2401_07593.TwoOffsetAnalysis
```
