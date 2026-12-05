# Formalization of `arXiv:2408.07112v1`: Higher-Dimensional Hexastix Arrangements

Lean 4 formalization of Jan Kristian Haugland, *"A generalization of the hexastix arrangement to
higher dimensions"* (`arXiv:2408.07112v1`, `https://arxiv.org/abs/2408.07112`), verified under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external
axiomatized theorems and zero conjecture axioms.

## Scope & Refutation Summary

The formalization proves all permutohedral-lattice foundations, Section 2 line-arrangement
preliminaries, Section 3 prime-power discrete-logarithm constructions, repaired Section 4 clipped
generalized-prism results (including the exact $n \in \{3, 4, 5\}$ polytope, volume, and
coverage evaluations), and Section 5 hypercube-direction line arrangements.

Because Section 4 (`main.tex:97-109`, `arXiv:2408.07112v1`) defines
the Voronoi cross-section $V$ solely from skew-line nearest points without clipping against parallel
translates in $A^*_{n-1}$, its literal non-overlap and unclipped-volume coverage claims fail for
$n \ge 13$. This discrepancy is formally refuted at $n = 13$ in
`Papers.arxiv_2408_07112.PrismCounterexample13` (see [Refuted Key Results](#refuted-key-results)
and [Formalization Notes](#formalization-notes)), while the repaired clipped-cell formulation on `prismCrossSection`
holds for every prime power $n \ge 3$ and coincides with the unclipped cross-section for
$n \in \{3, 4, 5\}$. In Section 5 (`main.tex:123`), the explicit $8$-direction arrangement in
$\mathbb{R}^4$ is proved to attain minimal skew-line distance $\frac{\sqrt{5}}{6}$
(`hypercubeAnchorFour_max_min_dist`), while the author's open prose remark regarding global
optimality over all anchor choices is left as an unstated open question rather than asserted.

## Source & Attribution

- **Title**: *A generalization of the hexastix arrangement to higher dimensions*
- **Author(s)**: Jan Kristian Haugland
- **Copyright**: Copyright © 2024 Jan Kristian Haugland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07112 (`arXiv:2408.07112`, formalized against `arXiv:2408.07112v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Section 4 unclipped Voronoi cross-section and non-overlap claim (`main.tex:97-109`, `arXiv:2408.07112v1`)**:
  In Section 4, the cross-section $V$ around $(0, \dots, 0) \in H_{n-1}$ is defined using only the
  nearest points of skew lines $L_i$ ($1 \le i \le n$) to $\mathbb{R} v^{(n+1)}$
  (`unclippedPrismCrossSection`), omitting parallel-line competitors in $A^*_{n-1}$, and it is
  asserted that the resulting generalized prisms around all lines of the arrangement are
  non-overlapping with projection $V$ and cover proportion $(n + 1)\sqrt{n}\lambda(V)$
  (`Corollary 4.1.1`, `main.tex:107-109`). As noted in Section 2 (`main.tex:63`), for $n \ge 13$
  the minimal parallel-line distance $\sqrt{1 - 1/n}$ is strictly smaller than the maximal
  skew-line minimal distance $\sqrt{n(n - 2)/(12(n - 1))}$. Under standard Lean axioms (see
  [Formalization Notes](#formalization-notes)), for the $\mathbb{F}_{13}$ prime-power anchor family
  `Papers.arxiv_2408_07112.thirteenAnchor` (primitive root $2$, satisfying all Section 2–3
  standing hypotheses via `thirteenAnchor_diag_eq_zero`, `coe_thirteenAnchor_last_right`,
  `thirteenAnchor_last_eq_zero`, and `primePowerAnchor_skewLineMinDist_eq`),
  `Papers.arxiv_2408_07112.unclippedPrismCrossSection_13_not_subset_voronoiCell` proves that
  `unclippedPrismCrossSection 13 _ thirteenAnchor` escapes
  `ZLattice.voronoiCell (Euclidean.permutohedralLattice 12)` on an open ball of radius $1/1000$
  around $(101/200) v^{(0)}$, `Papers.arxiv_2408_07112.unclippedPrismCrossSection_13_overlap_volume_pos`
  proves that its parallel lattice translates overlap in strictly positive $12$-dimensional volume,
  `Papers.arxiv_2408_07112.volume_prismCrossSection_13_lt_unclipped` proves that clipping against
  `ZLattice.voronoiCell (A*_{12})` strictly decreases volume, and
  `Papers.arxiv_2408_07112.unclippedGeneralizedPrism_13_overlap_volume_pos` proves that distinct
  parallel unclipped generalized prisms around `thirteenAnchor` overlap in strictly positive
  $13$-dimensional Lebesgue measure.

Downstream results not formalized (depend on refuted Section 4 unclipped Voronoi cross-section claim, `main.tex:97-109`): pairwise non-overlapping space partition and literal asymptotic coverage density formula $(n + 1)\sqrt{n}\lambda(V)$ for the unclipped skew-only cross-section `unclippedPrismCrossSection` across general prime powers $n \ge 13$. Instead, `PrismCoverage` proves both almost-everywhere disjointness (`Papers.arxiv_2408_07112.pairwise_aedisjoint_prismDirectionUnion`) and the asymptotic coverage proportion formula (`Papers.arxiv_2408_07112.hasAsymptoticBallDensity_prismArrangement_primePower`) for the clipped cross-section `prismCrossSection`, which agrees identically with `unclippedPrismCrossSection` for $n \in \{3, 4, 5\}$.

## Architecture & Module Inventory

### Permutohedral Lattice Foundations (`PaperLib`)

- `PaperLib.Geometry.Euclidean.PermutohedralLattice.Basic`: zero-sum hyperplane $H_d$, coordinate
  deletion $S^i_{d+1}$, mean-centering projection $T_{d+1}$, root lattice $A_d$ and dual
  permutohedral lattice $A^*_d$, shortest nonzero vectors $\pm v^{(i)}$ ($\|v^{(i)}\|^2 = \frac{d}{d+1}$),
  and orthogonal projection $P_i = T_d \circ S^i_{d+1}$ onto $H_{d-1}$.
- `PaperLib.Geometry.Euclidean.PermutohedralLattice.Volume`: Gram matrix (`CartanMatrix.A d`),
  covolumes of $A_d$ and $A^*_d$, Voronoi cell volume $\frac{1}{\sqrt{d+1}}$ of $A^*_d$, and the
  extended cyclic permutation group `Euclidean.extendedCyclicPerm`.
- `PaperLib.Geometry.Euclidean.PermutohedralLattice.Voronoi`: lattice distance $D_d(x)$,
  uniform-modulo-$1$ characterization (`IsUniformModOne`), sharp upper bound
  $D_d(x) \le \sqrt{\frac{d(d+2)}{12(d+1)}}$, and covering radius of $A^*_d$.

### Paper Formalization (`Papers/arxiv_2408_07112/`)

- `Papers.arxiv_2408_07112.LineArrangement`: Section 2 affine line families `prismLine`,
  `lineFamily`, projection identity along $v^{(i)}$, double deletion `doubleDeleteProj`,
  `skewLineMinDist`, and **Lemma 2.1 / Corollary 2.1.1** (`skewLineMinDist_le`,
  `skewLineMinDist_eq_iff`).
- `Papers.arxiv_2408_07112.HexastixExample`: Section 2 **Example 2.1** ($n = 3$ hexastix anchor
  vectors `hexastixAnchor`, central hexagonal prism `hexastixCentralPrism_eq_ineq`, and exact
  inradius $\frac{\sqrt{2}}{8}$).
- `Papers.arxiv_2408_07112.DiscreteLogMatrix`: Section 3 discrete logarithm `discreteLog`, matrix
  `discreteLogMatrix`, **Proposition 3.1** row-difference bijection
  (`discreteLogMatrix_row_sub_bijective`), and row/column shift invariance of uniform distribution
  modulo $1$ (`isUniformModOne_row_col_shift`).
- `Papers.arxiv_2408_07112.PrimePowerFamily`: Section 3 prime-power anchor family
  `primePowerAnchor`, verification of Corollary 2.1.1 (`primePowerAnchor_skewLineMinDist_eq`), and
  universal prime-power existence (`exists_primePowerAnchor_of_isPrimePow`).
- `Papers.arxiv_2408_07112.PrismDefs`: Section 2 parallel-line minimal distance
  $\sqrt{1 - 1/n}$ (`parallelLineMinDist_eq`) and $n \ge 13$ inequality
  (`parallelLineMinDist_lt_maxSkewDist`), **Definition 2.1** (`extendedCyclicPerm`), and Section 4
  definitions (`skewCompetitorUnion`, `unclippedPrismCrossSection`, `prismCrossSection`,
  `centralPrism`, `generalizedPrism`, `prismArrangement`, `HasAsymptoticBallDensity`).
- `Papers.arxiv_2408_07112.GeneralizedPrisms`: Section 4 nearest-point projection equivalence
  (`generalizedPrism_last_zero_eq_centralPrism`), $\mathrm{PGL}_2(F)$ projective direction
  isometries (`primePowerDirectionIsometry`, `image_primePowerDirectionIsometry_lineFamily`), and
  **Lemma 4.1** (`volume_voronoiCell_permutohedralLattice_sub_one`,
  `dist_consecutive_meanCenterProj_fiber`).
- `Papers.arxiv_2408_07112.PrismExamplesFour`: Voronoi-cell inclusion for $n = 3$ (`hexastixAnchor`,
  area $\frac{\sqrt{3}}{16}$, formula $3/4$) and Section 4 **Example 4.1** for $n = 4$ (both
  arbitrary $4$-element fields `fourDimAnchor` and concrete `galoisFourAnchor` over
  `GaloisField 2 2`: rhombic dodecahedron `prismCrossSection_four_eq_ineq`, $14$ extreme vertices,
  volume $\frac{2}{27}$, and coverage formula $\frac{20}{27}$).
- `Papers.arxiv_2408_07112.PrismCoverage`: full symmetry lift to generalized prisms, pairwise
  almost-everywhere disjointness (`pairwise_aedisjoint_prismDirectionUnion`), **Corollary 4.1.1**
  for clipped Voronoi cells (`hasAsymptoticBallDensity_prismArrangement_primePower`), and asymptotic
  ball coverage theorems `hasAsymptoticBallDensity_hexastix` ($3/4$),
  `hasAsymptoticBallDensity_four` ($20/27$), and `hasAsymptoticBallDensity_galoisFourAnchor`.
- `Papers.arxiv_2408_07112.PrismCounterexample13`: compactness of `unclippedPrismCrossSection`
  for $n \ge 3$ (`isCompact_unclippedPrismCrossSection`) and the explicit $n = 13$ counterexample
  (`thirteenAnchor`) refuting the Section 4 unclipped Voronoi cross-section non-overlap assertion.
- `Papers.arxiv_2408_07112.PrismFivePolytope`,
  `Papers.arxiv_2408_07112.PrismFiveDecomp`, and
  `Papers.arxiv_2408_07112.PrismExamplesFive`: Section 4 **Example 4.2** ($n = 5$): explicit
  `ZMod 5` primitive-root anchor family `fiveDimAnchor`, halfspace polytope `prismFivePolytope` from
  extended cyclic permutations of $(0, 1, 3, -1, -3)$, convex hull and $90$ extreme vertices across
  $7$ orbits (`extremePoints_prismFivePolytope_eq`, `card_prismFiveVertices`), Voronoi-cell
  inclusion (`prismFivePolytope_subset_voronoiCell`), $640$-simplex fan triangulation, polytope
  volume $\frac{8{,}093{,}125}{330{,}355{,}584}\sqrt{5}$ (`volume_prismCrossSection_five_eq`), and
  asymptotic $5$-space coverage density $\frac{40{,}465{,}625}{55{,}059{,}264}$
  (`hasAsymptoticBallDensity_five`).
- `Papers.arxiv_2408_07112.HypercubeArrangement`: Section 5 $2^{n-1}$-direction hypercube
  arrangements in $\mathbb{R}^n$ and exact minimal distance splitting (`hypercubePairMinDist_eq_sInf`).
- `Papers.arxiv_2408_07112.HypercubeHalfInt`: exact closed-form distance $D_m(T_{m+1}(w))^2 = \frac{ab}{4(m+1)}$
  for half-integer vectors in $\mathbb{R}^{m+1}$.
- `Papers.arxiv_2408_07112.HypercubeDimensionFour`: Section 5 explicit $8$-direction arrangement
  in $\mathbb{R}^4$ (`hypercubeAnchorFour`) attaining minimal skew-line distance $\frac{\sqrt{5}}{6}$
  (`hypercubeAnchorFour_max_min_dist`).
- `Papers.arxiv_2408_07112.HypercubeHigherDimensions`: Section 5 explicit $\{0, 1/2\}$ binary
  linear anchor constructions in dimensions $5, 6, 7, 8$ attaining $1/\sqrt{6}, 1/\sqrt{6},
  \sqrt{3}/4, \sqrt{3}/4$ (`exists_hypercubeAnchor_dim_{five,six,seven,eight}`).
- `Papers/arxiv_2408_07112.lean`: top-level module importing all sixteen paper submodules.

## Formalization Notes

This note documents a statement discrepancy discovered while formalizing Jan Kristian Haugland,
*"A generalization of the hexastix arrangement to higher dimensions"* (`arXiv:2408.07112v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 4 unclipped Voronoi cross-section and non-overlap claim (`main.tex:97-109`)

### Statement in the source (`arXiv:2408.07112v1`)

In Section 4 (*Generalized prisms*, `main.tex:97-109`), the prime-power
anchor vectors $\{u^{(i)}\}_{1 \le i \le n+1}$ from Section 3 are fixed, and the cross-section
$V \subseteq H_{n-1}$ of the generalized prism around $\mathbb{R} v^{(n+1)}$ is described by
comparing the origin against two sets in $H_{n-1}$:

1. the "first set" consisting of points $x \in H_{n-1}$ with $x_i = 0$ whose remaining coordinates
   have the form $P + Q$ where $P \in A^*_{n-2}$ and $Q$ is obtained by deleting the $i$-th and
   last coordinates of $u^{(i)}$ (for $1 \le i \le n$), formalized as `skewCompetitorUnion`; and
2. the "second set" $A^*_{n-1}$ arising from parallel translates of $\mathbb{R} v^{(n+1)}$ along
   $A_n$.

Lines 97–109 state that defining $V$ as the Voronoi cell of $(0, \dots, 0)$ with respect to the first
set alone (`unclippedPrismCrossSection`) ensures that the generalized prisms around all lines of the
arrangement are pairwise non-overlapping with central-line projection isometric to $V$, and
conclude (Corollary 4.1.1) that the arrangement covers proportion $(n + 1)\sqrt{n}\lambda(V)$ of
$n$-space.

### Mathematical discrepancy

As observed earlier in Section 2 (`main.tex:63`), the minimal distance between distinct parallel
lines in the same direction is $\sqrt{1 - 1/n}$ (attained at every shortest vector of $A^*_{n-1}$),
whereas the maximal minimal skew-line distance is $\sqrt{\frac{n(n - 2)}{12(n - 1)}}$. For
$n \ge 13$,
\[
  \sqrt{1 - \frac{1}{n}} \;<\; \sqrt{\frac{n(n - 2)}{12(n - 1)}}.
\]
Consequently, for $n \ge 13$, every point of `skewCompetitorUnion` has Euclidean norm strictly
greater than $\frac{1}{2}\sqrt{1 - 1/n}$ (in fact, at least $\sqrt{\frac{n(n-2)}{12(n-1)}}$), so
the closed ball around $0$ of radius $\frac{1}{2}\sqrt{\frac{n(n-2)}{12(n-1)}} > \frac{1}{2}\sqrt{1 - 1/n}$
lies inside `unclippedPrismCrossSection` and escapes the Voronoi cell of $A^*_{n-1}$. Therefore:

- `unclippedPrismCrossSection` is **not** contained in `ZLattice.voronoiCell (A*_{n-1})`;
- parallel lattice translates of `unclippedPrismCrossSection` by nonzero shortest vectors of
  $A^*_{n-1}$ overlap on open sets of strictly positive $(n - 1)$-dimensional Lebesgue measure;
- the unclipped skew-only generalized prisms around distinct parallel lines in $L_{n+1}$ overlap on
  cylinders of strictly positive $n$-dimensional Lebesgue measure; and
- the literal unclipped density formula $(n + 1)\sqrt{n}\lambda(V_{\mathrm{unclipped}})$ overcounts
  the covered density at $n \ge 13$ because the unclipped prisms are not disjoint.

### Formalized counterexample and standing-hypothesis witness (`n = 13`)

In `Papers/arxiv_2408_07112/PrismCounterexample13.lean` (under standard Lean axioms):

- **Standing-hypothesis non-vacuity**: `Papers.arxiv_2408_07112.thirteenAnchor` (over
  $\mathbb{F}_{13}$ with primitive root $2$) satisfies all Section 2–3 standing hypotheses,
  including `thirteenAnchor_diag_eq_zero`, `coe_thirteenAnchor_last_right`,
  `thirteenAnchor_last_eq_zero`, and `primePowerAnchor_skewLineMinDist_eq` (minimal skew-line
  distance $\sqrt{143/144}$ between every pair of distinct directions).
- **Voronoi-cell escape**: `Papers.arxiv_2408_07112.unclippedPrismCrossSection_13_not_subset_voronoiCell`
  proves that `unclippedPrismCrossSection 13 _ thirteenAnchor` contains an open ball of radius
  $1/1000$ centered at $\frac{101}{200} v^{(0)}$ (where $v^{(0)} \in A^*_{12}$ has squared norm
  $12/13$) completely outside `ZLattice.voronoiCell (Euclidean.permutohedralLattice 12)`.
- **Positive-measure overlap of parallel cross-sections**:
  `Papers.arxiv_2408_07112.unclippedPrismCrossSection_13_overlap_volume_pos` exhibits
  $v \in A^*_{12} \setminus \{0\}$ such that `unclippedPrismCrossSection 13 _ thirteenAnchor` and its
  $v$-translate intersect in strictly positive $12$-dimensional volume.
- **Strict volume discrepancy**: `Papers.arxiv_2408_07112.volume_prismCrossSection_13_lt_unclipped`
  proves `volume (prismCrossSection 13 _ thirteenAnchor) < volume (unclippedPrismCrossSection 13 _ thirteenAnchor)`.
- **Positive-measure overlap of unclipped generalized prisms**:
  `Papers.arxiv_2408_07112.unclippedGeneralizedPrism_13_overlap_volume_pos` exhibits a nonzero
  root-lattice offset $a \in A_{13}$ whose unclipped skew-only generalized prism overlaps the
  central unclipped prism around `thirteenAnchor` in strictly positive $13$-dimensional Lebesgue
  measure (both globally and inside a closed Euclidean ball).

### Sharp repair formalized

Intersecting `unclippedPrismCrossSection` with `ZLattice.voronoiCell (A*_{n-1})` defines the full
clipped Voronoi cross-section `prismCrossSection` (and symmetrically `prismProjectedCompetitors` in
`generalizedPrism`). With this clipped definition:

- For **every prime power $n \ge 3$**, `Papers.arxiv_2408_07112.pairwise_aedisjoint_prismDirectionUnion`
  and `Papers.arxiv_2408_07112.hasAsymptoticBallDensity_prismArrangement_primePower` prove that all
  generalized prisms across all $n + 1$ directions are pairwise almost-everywhere disjoint and cover
  asymptotic ball proportion $(n + 1)\sqrt{n}\,\lambda(\mathrm{prismCrossSection})$.
- For **$n \in \{3, 4, 5\}$**, `unclippedPrismCrossSection ⊆ ZLattice.voronoiCell (A*_{n-1})` holds
  (`unclippedPrismCrossSection_hexastix_subset_voronoiCell`, `prismCrossSection_four_eq_unclipped`,
  `unclippedPrismCrossSection_five_eq_polytope` + `prismFivePolytope_subset_voronoiCell`), so the
  clipped and unclipped cross-sections coincide identically in all explicit examples computed in the
  paper.

### 2. Prime power $n = 2$ and Section 2 double-deletion subscripts

- **Exclusion of $n = 2$ from `hasAsymptoticBallDensity_prismArrangement_primePower`**:
  When $n = 2$ (corresponding to $F = \mathbb{F}_2$), the maximal minimal skew-line distance
  $\sqrt{\frac{n(n - 2)}{12(n - 1)}}$ vanishes, so skew lines in different directions intersect at
  distance $0$ and the pairwise almost-everywhere disjointness hypothesis of the prism arrangement
  does not hold. Accordingly, `Papers.arxiv_2408_07112.hasAsymptoticBallDensity_prismArrangement_primePower`
  takes `3 ≤ Fintype.card F` (whereas the Section 2–3 skew-line minimization and prime-power
  construction `Papers.arxiv_2408_07112.primePowerAnchor_skewLineMinDist_eq` hold for all $n \ge 2$).
- **Minor subscript typo in `main.tex:47`**:
  In Section 2 (`main.tex:47`), the double coordinate deletion on $H_n \subset \mathbb{R}^{n+1}$ is
  written $T_{n-1} \circ S^{\min\{i,j\}}_{n-1} \circ S^{\max\{i,j\}}_n$ rather than
  $T_{n-1} \circ S^{\min\{i,j\}}_n \circ S^{\max\{i,j\}}_{n+1}$. The formalization uses the
  dimensionally consistent map `Papers.arxiv_2408_07112.doubleDeleteProj`.
