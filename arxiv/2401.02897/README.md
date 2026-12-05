# Robust Bichromatic Classification using Two Lines

Lean 4 (`v4.36.0`) formalization of all definitions, structural claims, algorithms, and complexity
bounds from *"Robust Bichromatic Classification using Two Lines"* (`arXiv:2401.02897`), proved
unconditionally under standard Lean axioms across 39 submodules and the root umbrella module
`Papers/arxiv_2401_02897.lean`.

## Source & Attribution

- **Title**: *Robust Bichromatic Classification using Two Lines*
- **Author(s)**: Erwin Glazenburg, Thijs van der Horst, Tom Peters, Bettina Speckmann, Frank Staals
- **Copyright**: Copyright © 2024 Erwin Glazenburg, Thijs van der Horst, Tom Peters, Bettina Speckmann, Frank Staals (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02897 (`arXiv:2401.02897`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

Given disjoint finite point sets $B, R \subset \mathbb{R}^2$ of size at most $n$ in general
position, a two-line classifier $\mathcal{W}_B$ (halfplane, strip, single wedge, or double wedge)
misclassifies $k_R = |R \cap \operatorname{int}(\mathcal{W}_B)|$ red outliers and
$k_B = |B \cap \operatorname{int}(\mathbb{R}^2 \setminus \mathcal{W}_B)|$ blue outliers (with
$k = k_R + k_B$). Every algorithm in the paper is formalized inside `namespace Papers.arxiv_2401_02897`
with explicit step-counted implementations and exact asymptotic time bounds, reusing:

- `Mathlib`: real geometry, topology (`interior`, `IsClosed`), collinearity, trigonometry
  (`Real.arctan`, `Real.sin`, `Real.cos`), `Nat.clog`, `Finset`, `List.Perm`, and `Array`.
- `Cslib.Algorithms.Lean.TimeM`: exact step-counting monad `TimeM ℕ` for Real-RAM time bounds.
- `Cslib.Algorithms.Lean.MergeSort`: verified $O(n \log n)$ comparison sorting (`TimeM.mergeSort`).
- `CslibFrontier.Algorithms.Lean.Query.BinarySearch`: verified $O(\log n)$ binary search
  (`lowerBound`).

Additionally, the incremental $O(n^2)$-time line arrangement construction
(`Arrangement*.lean`) is proved from first principles using a complete formalization of the
Zone Theorem (`ZoneTheorem.lean`, `≤ 6n` edges in the zone of a line), avoiding any axiomatization
of textbook computational geometry results.

## Theorem Index

Every numbered claim in `main.tex` together with all Table 1 and
prose algorithmic results is mapped 1:1 below (all declarations reside in
`namespace Papers.arxiv_2401_02897`):

| Source Item (`main.tex`) | Lean Declaration | Module | Summary |
| :--- | :--- | :--- | :--- |
| Lemma 3.1 (`lem:opt_strip`, L400) | `Papers.arxiv_2401_02897.lem_opt_strip` | `StripRed.lean` | Optimal strip has one line through 2 points and one through $\ge 1$ point |
| Lemma 3.2 (`lem:redBlueOptimum`, L411) | `Papers.arxiv_2401_02897.lem_redBlueOptimum_single`, `lem_redBlueOptimum_double`, `lem_redBlueOptimum_single_kB`, `lem_redBlueOptimum_double_kR`, `lem_redBlueOptimum_double_kB`, `lem_redBlueOptimum_double_kTotal` | `WedgeStructure.lean` | Sharp repair (assuming $\ge 1$ correctly classified point of each color) + unconditional corollaries; see Formalization Notes for compiling counterexamples `lem_redBlueOptimum_counterexample_kR` & `lem_redBlueOptimum_counterexample_total` |
| Claim 3.3 (`lem:lines_on_points_single`, L418) | `Papers.arxiv_2401_02897.claim_lines_on_points_single` | `WedgeSingle.lean` | Single wedge with $\ge 1$ correct point per color slides to two red-blue lines without adding outliers |
| Claim 3.4 (`lem:lines_on_points_double`, L436) | `Papers.arxiv_2401_02897.claim_lines_on_points_double` | `WedgeDouble.lean` | Double wedge with $\ge 1$ correct point per color slides to two red-blue lines without adding outliers |
| Theorem 3.5 (L476) | `Papers.arxiv_2401_02897.thm_single_wedge_brute_force`, `Papers.arxiv_2401_02897.thm_double_wedge_brute_force` | `WedgeBruteForce.lean` | Exact $O(n^4)$-time algorithms minimizing $k_R$, $k_B$, or $k$ for single and double wedges |
| Theorem 4.1 (`thm:single_outliers_line`, L502) | `Papers.arxiv_2401_02897.thm_single_outliers_line` | `SingleLine.lean` | Halfplane with $k_B = 0$ minimizing $k_R$ in $O(n \log n)$ time |
| Table 1, Row 1 Col 2 (L221–223) | `Papers.arxiv_2401_02897.thm_single_outliers_line_blue` | `DoubleWedgeCorollaries.lean` | Halfplane with $k_R = 0$ minimizing $k_B$ in $O(n \log n)$ time |
| Theorem 5.1 (L582) | `Papers.arxiv_2401_02897.thm_strip_red_outliers` | `StripRed.lean` | Strip with $k_B = 0$ minimizing $k_R$ in $O(n \log n)$ time |
| Theorem 5.2 (L606) | `Papers.arxiv_2401_02897.thm_strip_blue_outliers` | `StripSweep.lean` | Strip with $k_R = 0$ minimizing $k_B$ in $O(n^2 \log n)$ time |
| Theorem 5.3 (`thm:opt_strip`, L690) | `Papers.arxiv_2401_02897.thm_opt_strip` | `StripSweep.lean` | Strip minimizing total outliers $k = k_R + k_B$ in $O(n^2 \log n)$ time |
| Lemma 6.1 (`lem:minimum_ply`, L743) | `Papers.arxiv_2401_02897.lem_minimum_ply`, `Papers.arxiv_2401_02897.lem_maximum_ply` | `OrthogonalPly.lean` | Minimum and maximum ply over $n$ axis-aligned orthogonal regions in $O(n \log n)$ time |
| Theorem 6.2 (`thm:single_sideways_wedge`, L759) | `Papers.arxiv_2401_02897.thm_single_sideways_wedge` | `WedgeRedSideways.lean` | East/West single wedge with $k_B = 0$ minimizing $k_R$ in $O(n \log n)$ time |
| Theorem 6.3 (L798) | `Papers.arxiv_2401_02897.thm_single_vertical_wedge` | `WedgeRed.lean` | North/South single wedge with $k_B = 0$ minimizing $k_R$ in $O(n \log n)$ time |
| Table 1, Row 3 Col 1 (L236–237, L271–273) | `Papers.arxiv_2401_02897.thm_single_wedge_red_outliers` | `DoubleWedgeCorollaries.lean` | Combined optimal single wedge (all 4 directions) with $k_B = 0$ minimizing $k_R$ in $O(n \log n)$ time |
| Lemma 6.4 (`lem:properties_ell1p`, L823) | `Papers.arxiv_2401_02897.lem_properties_ell1p` | `WedgeBlueBase.lean` | Optimal companion line $\ell_1(p)$ through $p \in \ell_2$ for single-wedge blue outliers |
| Theorem 6.5 (`thm:single_wedge_blue_outliers`, L861) | `Papers.arxiv_2401_02897.thm_single_wedge_blue_outliers` | `WedgeBlue.lean` | Single wedge with $k_R = 0$ minimizing $k_B$ in $O(n^3 \log n)$ time |
| Lemma 7.1 (L893) | `Papers.arxiv_2401_02897.lem_antipodal_optimal_segment` | `DoubleWedgeRedDP.lean` | Optimal dual segment between antipodal chains $P, Q$ in $O(s^2 + m + n)$ time |
| Theorem 7.2 (L940) | `Papers.arxiv_2401_02897.thm_bowtie_red_outliers` | `DoubleWedgeRed.lean` | Bowtie double wedge with $k_B = 0$ minimizing $k_R$ in $O(n^2)$ time |
| Theorem 7.3 (L982) | `Papers.arxiv_2401_02897.thm_bowtie_blue_outliers` | `DoubleWedgeBlue.lean` | Bowtie double wedge with $k_R = 0$ minimizing $k_B$ in $O(n^2 \log n)$ time |
| Table 1, Row 4 & §7 (L241–244, L870–872) | `Papers.arxiv_2401_02897.thm_double_wedge_red_outliers`, `Papers.arxiv_2401_02897.thm_double_wedge_blue_outliers` | `DoubleWedgeCorollaries.lean` | Arbitrary double wedge (bowtie or hourglass) minimizing $k_R$ or $k_B$ in $O(n^2 \log n)$ time |
| Table 1, Row 5 & §1 (L245–248, L297–303) | `Papers.arxiv_2401_02897.thm_alpha_double_wedge_red_outliers`, `Papers.arxiv_2401_02897.thm_alpha_double_wedge_blue_outliers` | `DoubleWedgeCorollaries.lean` | $\alpha$-double wedge minimizing $k_R$ or $k_B$ in $O(n^2 / \alpha)$ time; see Formalization Notes for `alpha_interiorAngle_only_counterexample` |
| Supporting (Zone Theorem, §7.1–7.2) | `Papers.arxiv_2401_02897.zone_theorem` | `ZoneTheorem.lean` | Combinatorial bound ($\le 6n$ edges) for the zone of a line in an $n$-line arrangement |
| Non-Vacuity Witnesses | `Papers.arxiv_2401_02897.generalPosition_witness`, `Papers.arxiv_2401_02897.classifiers_nonvacuity_witness` | `DoubleWedgeCorollaries.lean` | Concrete 5-point general-position witness simultaneously satisfying all classifier families |

## Formalization Notes

1. **Lemma 3.2 (`main.tex:411-414`, `arXiv:2401.02897`) — Non-degeneracy side condition for single-wedge optima.**
   The statement of Lemma 3.2 asserts that for any wedge classification problem there exists an
   optimum where both lines pass through a red point and a blue point, relying on Claims 3.3 and
   3.4 (which explicitly require at least one correctly classified point of each color). Without
   that hypothesis, the unconditioned statement fails for single wedges when minimizing $k_R$ or
   $k = k_R + k_B$ on point sets in strict general position where every optimum places all red
   points in the interior:
   - `Papers.arxiv_2401_02897.lem_redBlueOptimum_counterexample_kR` (`WedgeStructure.lean`): on
     $B = \{(0,1), (6,2), (3,8)\}$ and $R = \{(4,5)\}$ (in general position), $(4,5)$ lies strictly
     inside $\operatorname{conv}(B)$, so every single wedge with $k_B = 0$ has $k_R = 1$, whereas
     no single wedge whose two bounding lines each contain a red and a blue point achieves $k_B = 0$.
   - `Papers.arxiv_2401_02897.lem_redBlueOptimum_counterexample_total` (`WedgeStructure.lean`):
     on the 5-point blue pentagon $B = \{(10,1), (3,10), (-9,6), (-8,-6), (4,-10)\}$ around
     $R = \{(0,0)\}$ (in general position), taking all blue points yields $k = 1$, whereas every
     single wedge with a bounding line through $(0,0)$ misses at least two blue points ($k \ge 2$).

   Adding the exact hypothesis of Claims 3.3–3.4 yields the repaired theorems
   `Papers.arxiv_2401_02897.lem_redBlueOptimum_single` and
   `Papers.arxiv_2401_02897.lem_redBlueOptimum_double`. Moreover, for the four remaining cases
   (single-wedge $k_B$, and double-wedge $k_R$, $k_B$, and $k$) the unconditioned statement holds
   for all nonempty $B, R$ in general position (`lem_redBlueOptimum_single_kB`,
   `lem_redBlueOptimum_double_kR`, `lem_redBlueOptimum_double_kB`,
   `lem_redBlueOptimum_double_kTotal`). Downstream Theorem 3.5 (`thm_single_wedge_brute_force` and
   `thm_double_wedge_brute_force`) holds unconditionally by additionally evaluating the degenerate
   all-encompassing and empty-region candidates alongside the $O(n^4)$ red-blue line pairs.

2. **$\alpha$-Double Wedge Rotation Condition (`main.tex:297-303`, `arXiv:2401.02897`).**
   Section 1 describes rotating the plane by $i\alpha\pi$ ($i = 0, \dots, O(1/\alpha)$) so that an
   optimal $\alpha$-double wedge becomes a bowtie in at least one rotated copy. Geometrically, a
   rotated double wedge $W$ is a bowtie if and only if its complement (the opposite double wedge
   $W.\mathrm{flip}$) contains a vertical line, which is guaranteed across $O(1/\alpha)$ equally
   spaced rotations whenever the *complement* opening angle satisfies
   $W.\mathrm{flip}.\mathrm{interiorAngle} = \pi - W.\mathrm{interiorAngle} \ge \alpha\pi$ (in
   particular, whenever the acute angle $\min(W.\mathrm{interiorAngle}, \pi - W.\mathrm{interiorAngle})
   \ge \alpha\pi$). Requiring only $W.\mathrm{interiorAngle} \ge \alpha\pi$ does not suffice:
   - `Papers.arxiv_2401_02897.alpha_interiorAngle_only_counterexample` (`DoubleWedgeRotation.lean`):
     for $\alpha = 1/2$, the hourglass bounded by $y = \frac{1}{2}x$ and $y = 2x$ has
     $W.\mathrm{interiorAngle} > \pi/2$, yet remains an hourglass under every rotation by
     $i \cdot (\pi/2)$ ($i \in \mathbb{Z}$).

   Under the sharp complement-angle hypothesis $\alpha\pi \le W.\mathrm{flip}.\mathrm{interiorAngle}$
   for red outliers (`thm_alpha_double_wedge_red_outliers`) and $\alpha\pi \le W.\mathrm{interiorAngle}$
   for blue outliers (`thm_alpha_double_wedge_blue_outliers`, obtained via color-swap duality), both
   algorithms run in $O(n^2 / \alpha)$ time. To ensure every rotated copy also satisfies the standing
   general-position hypothesis (no shared $x$- or $y$-coordinates among rotated points), the
   formalization computes a safe base rotation offset $\varphi$ in $O(n^2)$ time
   (`safeRotationOffsetM` and `generalPosition_rotPt_of_safe` in `DoubleWedgeRotation.lean`).

3. **Real-RAM Complexity Model.**
   All running-time bounds are proved in the exact step-counting monad `Cslib.Algorithms.Lean.TimeM ℕ`,
   matching the paper's Real-RAM computational model where real arithmetic, comparisons, and
   trigonometric/arctangent evaluations take $O(1)$ time, while sorting (`TimeM.mergeSort`),
   binary search (`lowerBound`), segment-tree updates, incremental arrangement construction, and
   dynamic programming pay their full combinatorial step counts.

## Module Structure

- `Papers/arxiv_2401_02897.lean`: Root umbrella module re-exporting all 39 submodules.
- `Defs.lean`: Lines, halfplanes, strips, single/double wedges, outlier counts `kR`/`kB`/`kTotal`, general position, and point-line duality.
- `Primitives.lean`: Verified Real-RAM step-counted wrappers over `Cslib` merge sort and `CslibFrontier` binary search.
- `IntervalPly.lean`, `Envelopes.lean`, `SingleLine.lean`: 1D interval ply, upper/lower convex hulls and envelopes, and Theorem 4.1 (`O(n log n)` halfplane).
- `OrthogonalPly.lean`: Plane-sweep segment tree for Lemma 6.1 (`O(n log n)` minimum and maximum ply of orthogonal regions).
- `StripRed.lean`, `StripTree.lean`, `StripSweepOps.lean`, `StripSweep.lean`: Lemma 3.1 and Theorems 5.1–5.3 (`O(n log n)` red-outlier strip and `O(n^2 log n)` blue/total-outlier strips).
- `WedgeSingle.lean`, `WedgeDoubleBase.lean`, `WedgeDouble.lean`, `WedgeStructure.lean`: Claims 3.3–3.4 and Lemma 3.2 (counterexamples, sharp repairs, and unconditional corollaries).
- `WedgeBruteForceBase.lean`, `WedgeBruteForce.lean`: Theorem 3.5 (`O(n^4)` brute-force single and double wedge algorithms).
- `WedgeRedSideways.lean`, `WedgeRed.lean`: Theorems 6.2–6.3 (`O(n log n)` East/West and North/South single-wedge red outliers).
- `WedgeBlueBase.lean`, `WedgeBlue.lean`: Lemma 6.4 and Theorem 6.5 (`O(n^3 log n)` single-wedge blue outliers).
- `ZoneTheorem.lean`, `ArrangementBase.lean`, `ArrangementGeom.lean`, `ArrangementStep.lean`, `ArrangementWalkBase.lean`, `ArrangementWalkComb.lean`, `ArrangementWalk.lean`, `ArrangementInsert.lean`, `Arrangement.lean`: First-principles Zone Theorem and `O(n^2)` incremental line arrangement construction.
- `DoubleWedgeBase.lean`, `DoubleWedgeRedGeom.lean`, `DoubleWedgeRedChain.lean`, `DoubleWedgeRedScan.lean`, `DoubleWedgeRedDP.lean`, `DoubleWedgeRed.lean`: Dual antipodal chains, Lemma 7.1 (`O(s^2 + m + n)`), and Theorem 7.2 (`O(n^2)` bowtie red outliers).
- `DoubleWedgeBlueGeom.lean`, `DoubleWedgeBlue.lean`: Face boundary scanning and Theorem 7.3 (`O(n^2 log n)` bowtie blue outliers).
- `DoubleWedgeRotation.lean`, `DoubleWedgeCorollaries.lean`: Color-swap duality, planar rotations, safe rotation offsets, Table 1 / $\alpha$-double wedge corollaries, and unconditional non-vacuity witnesses.
