# $K_5$ and $K_{3,3}$ are Toroidal Penny Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cédric Lorand, *"$K_5$ and $K_{3,3}$ are Toroidal Penny Graphs"*
(`arXiv:2410.10673`).

## Formalization Notes

The items below record statement discrepancies observed while formalizing Cédric Lorand,
*"$K_5$ and $K_{3,3}$ are Toroidal Penny Graphs"* (`arXiv:2410.10673`, source file
`k33penny.tex`), together with Lean counterexamples and repaired
formulations in `Papers.arxiv_2410_10673`.

*(Note: Section 5.3's Conjecture 1 is stated explicitly as a conjecture rather than an established
theorem; its negative resolution via an alternative rational $K_{3,3}$ penny embedding is
summarized in [README.md](README.md) and proved in `K33.lean`.)*

### 1. Literal Coordinates in Table 2 (Octahedral Toroidal Packing)

- **Source location**: `k33penny.tex` (`arXiv:2410.10673`),
  Section 5.2, lines 220–247 (Table 2, lines 236–242).
- **Note**: Section 5.2 sets the Musin–Nikitenko packing diameter to
  $$l = \frac{1}{6}\left(1 + 3\sqrt{3} - \sqrt{4 + 6\sqrt{3}}\right) \approx 0.4004055$$
  and claims that Table 2's six coordinate pairs realize the octahedral contact graph with every
  edge of length $l$ and pairwise separation at least $l$. Under the printed coordinates in
  Table 2 (which write $\pm\frac{l - 1}{2}$ in the first coordinate of Nodes 1, 3, 4, 5 and align
  Nodes 2 and 6 using $-\frac{1}{2}$ and $\frac{1}{2}$), four adjacent pairs in the octahedral
  graph—$\{1, 6\}$, $\{2, 3\}$, $\{2, 4\}$, and $\{5, 6\}$—have flat-torus distance
  $\approx 0.39218 < l$, while the adjacent pairs $\{1, 3\}$ and $\{4, 5\}$ have distance
  $\approx 0.41261 > l$ (with the remaining six edges equal to $l$ and the three antipodal
  non-edges $\{1, 4\}$, $\{2, 6\}$, $\{3, 5\}$ exceeding $1/2$). In the underlying
  Musin–Nikitenko construction, the horizontal offset involves $s = \sqrt{l - 1/4} \approx 0.38782$
  rather than $l$ itself (entering through $\pm(1 - s)/2$ and matching horizontal shifts on
  Nodes 2 and 6).
- **Lean counterexamples** (`Papers/arxiv_2410_10673/Octahedron.lean`):
  - `Papers.arxiv_2410_10673.table2Literal_not_isSpherePacking` proves that the literal Table 2
    points fail to form a sphere packing of radius $l / 2$ on `Dynamics.EuclideanTorus 2`.
  - `Papers.arxiv_2410_10673.table2Literal_not_isPennyEmbedding` proves that no radius $r > 0$
    makes the literal Table 2 points a penny embedding of `octahedralGraph`.
- **Repaired realization** (`Papers/arxiv_2410_10673/Octahedron.lean`):
  - `Papers.arxiv_2410_10673.octahedralRepairedCoords` and `octahedralRepairedPoints` substitute
    the exact Musin–Nikitenko horizontal offset `octaOffset = √(octahedralDiameter - 1 / 4)`.
  - `Papers.arxiv_2410_10673.isPennyEmbedding_octahedralRepaired`,
    `Papers.arxiv_2410_10673.isToroidalPennyGraph_octahedralGraph`, and
    `Papers.arxiv_2410_10673.isToroidalGeodesicEmbeddable_octahedralGraph` establish that the
    repaired coordinates form a toroidal penny embedding and crossing-free geodesic drawing of
    `octahedralGraph` at exact packing diameter `octahedralDiameter` ($r = l / 2$).

### 2. "Packing Radius" vs. Packing Diameter in Section 5.3 ($K_{3,3}$)

- **Source location**: `k33penny.tex` (`arXiv:2410.10673`),
  Section 5.3, lines 252 and 275.
- **Note**: In Sections 5.1 and 5.2, the parameter $l$ denotes the *packing diameter*
  (twice the disk radius, i.e., the common center-to-center distance along edges). In
  Section 5.3, line 252 states that for Table 3 "all edges' lengths are equal, and that the
  packing radius is equal to $l = \frac{5\sqrt{2}}{18}$" (and line 275 repeats "packing radius").
  Because the common edge length (center-to-center distance) of Table 3 is indeed
  $l = \frac{5\sqrt{2}}{18}$, this quantity is the packing diameter, whereas the packing radius
  of the tangent disks is $r = \frac{l}{2} = \frac{5\sqrt{2}}{36}$. No six-point sphere packing on
  the unit-area flat square torus can have disk radius $5\sqrt{2}/18$: six disjoint open disks
  of radius $r$ on a torus of area $1$ must satisfy $6 \pi r^2 \le 1$, hence $r < 1/4$, whereas
  $5\sqrt{2}/18 > 7/20 > 1/4$ (and six disks of radius $5\sqrt{2}/18$ would have total area
  $6 \pi (50/324) = 25\pi/27 \approx 2.91 > 1$).
- **Lean counterexamples** (`Papers/arxiv_2410_10673/K33.lean`):
  - `Papers.arxiv_2410_10673.not_isSpherePacking_k33_diameter_as_radius` proves that for *any*
    injective map $f : \mathrm{Fin}\, 3 \oplus \mathrm{Fin}\, 3 \to \mathrm{EuclideanTorus}\, 2$,
    `Set.range f` is not a sphere packing of radius `k33Diameter = 5 * √2 / 18`.
  - `Papers.arxiv_2410_10673.table3_not_isSpherePacking_at_diameter` specializes this directly to
    `Set.range k33Table3Points`.
- **Amended formulation** (`Papers/arxiv_2410_10673/K33.lean`):
  - `Papers.arxiv_2410_10673.isPennyEmbedding_k33Table3` and
    `Papers.arxiv_2410_10673.isToroidalPennyGraph_k33` establish that `k33Table3Points` is a
    toroidal penny embedding of `completeBipartiteGraph (Fin 3) (Fin 3)` with packing diameter
    `k33Diameter = 5 * √2 / 18` and packing radius `k33Radius = 5 * √2 / 36`.

## Source & Attribution

- **Title**: *K5 and K3,3 are Toroidal Penny Graphs*
- **Author(s)**: Cédric Lorand
- **Copyright**: Copyright © 2024 Cédric Lorand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.10673 (`arXiv:2410.10673v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructions, and theorems in Sections 2, 3, 5, and 6 of
`k33penny.tex` (`arXiv:2410.10673`) are formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The following historical, algorithmic, and global-optimality literature results surveyed in
Sections 1–4 are outside the scope of this formalization:

- **Planarity testing & minor-extraction complexity (Section 2)**: Hopcroft and Tarjan's $O(V)$
  linear-time planarity testing algorithm and the NP-hardness of general minor extraction.
- **Computational hardness (Section 3)**: Eades and Wormald's (1990) proof that planar penny
  graph realizability is NP-hard and Eades and Whitesides's (1996) generalization to nearest
  neighbor graphs.
- **Spherical codes (Section 4)**: Background results on the Tammes problem / spherical codes.
- **Global flat-torus packing optimality (Sections 4, 5.1, 5.2)**: Global optimality proofs over
  all point configurations on the flat square torus by Dickinson et al. (2011) for $n \le 5$ disks
  and Musin–Nikitenko (2016) for $n \le 8$ disks, together with Connelly et al.'s (2016)
  conjectures for $n \le 16$ disks. (Both the Table 1 $K_5$ configuration and the repaired
  Musin–Nikitenko octahedral configuration are verified explicitly as penny embeddings, and
  $K_{3,3}$'s packing diameter is proved strictly smaller than the octahedral packing diameter.)

Section 5.3 also proposes **Conjecture 1**, asserting that the Table 3 toroidal penny embedding
of $K_{3,3}$ is unique up to isometry. We formalize three progressively weaker formulations
(`Conjecture1StrictIsometry`, labeled $6$-point configuration similarity `Conjecture1Similarity`,
and unlabeled $6$-point configuration similarity `Conjecture1PointSetSimilarity`) and prove that
all three are false by constructing an explicit alternative rational toroidal penny embedding
`k33Alt28Points` on $(\mathbb{Z}/28\mathbb{Z})^2$ with packing radius $5/28$ (diameter $5/14$)
realizing three distinct positive pairwise distances ($5/14$, $3/7$, and $\sqrt{2}/2$), whereas
Table 3 realizes only two ($5\sqrt{2}/18$ and $\sqrt{2}/3$).

Two statement discrepancies in `k33penny.tex` (Table 2's literal coordinates for the octahedral
graph and Section 5.3 referring to $5\sqrt{2}/18$ as "packing radius" instead of packing diameter)
are documented with Lean counterexamples and amended statements in
`## Formalization Notes`.

## Section-to-Module Mapping

Root umbrella: [`Papers.arxiv_2410_10673`](Papers/arxiv_2410_10673/).

| Source section | Lean module(s) | Main formal content |
|:--- |:--- |:--- |
| Sections 2, 3, 5.1 (Table 1) | `Papers.arxiv_2410_10673.K5` ([`K5.lean`](Papers/arxiv_2410_10673/K5.lean)) | Flat square torus metric helpers, penny-to-geodesic bridge, Kuratowski planarity iff, non-planarity of $K_5$, unit-circle penny iff, Harborth's bound $\lfloor 3n - \sqrt{12n-3}\rfloor$ and hexagonal-ball attainment, Table 1 $K_5$ toroidal penny and geodesic embeddings ($l = 1/\sqrt{5}$). |
| Section 5.2 (Table 2) | `Papers.arxiv_2410_10673.Octahedron` ([`Octahedron.lean`](Papers/arxiv_2410_10673/Octahedron.lean)) | Octahedral graph $K_{2,2,2}$, Musin–Nikitenko diameter $l = (1+3\sqrt{3}-\sqrt{4+6\sqrt{3}})/6$, literal Table 2 counterexamples, repaired toroidal penny and geodesic embeddings, straight-line planar drawing vs. Harborth non-planar-penny obstruction. |
| Section 5.3 (Table 3, Conj. 1) | `Papers.arxiv_2410_10673.K33` ([`K33.lean`](Papers/arxiv_2410_10673/K33.lean)) | Table 3 toroidal penny and geodesic embeddings of $K_{3,3}$ ($l = 5\sqrt{2}/18$, $r = 5\sqrt{2}/36$), strict diameter inequality against the octahedral packing, radius-vs-diameter impossibility proofs, and disproof of Conjecture 1 via `k33Alt28Points`. |
| Section 6 ($K_6$, $K_7$) | `Papers.arxiv_2410_10673.K6K7` ([`K6K7.lean`](Papers/arxiv_2410_10673/K6K7.lean)) | Non-penny impossibility for $K_n$ ($n \ge 6$, including $K_6$ and $K_7$), explicit crossing-free geodesic drawing of $K_7$ on a tilted $7$-point triangular lattice, vertex-deletion restriction to $K_6$, and degree $6$ in the planar triangular lattice. |

Reusable sphere-packing, penny-graph, hexagonal-ball, Harborth-bound, and flat-torus geodesic
drawing infrastructure lives in:
- `PaperLib.Geometry.SpherePacking.PennyGraph`
- `PaperLib.Geometry.SpherePacking.HarborthBound`
- `PaperLib.Geometry.SpherePacking.HexagonalBall`
- `PaperLib.Geometry.SpherePacking.FlatTorusDrawing`

## Main Declarations

- **Planarity & Harborth's bound**: `kuratowski_planarity_iff`, `not_isTopologicallyPlanar_k5`,
  `isPlanarPennyGraph_iff_unitCircle`, `harborth_edge_bound`, `harborth_hex_lattice_attainment`
- **$K_5$ (Section 5.1)**: `k5Table1Points`, `isPennyEmbedding_k5Table1`, `isToroidalPennyGraph_k5`,
  `isToroidalGeodesicEmbeddable_k5`, `not_isPlanarPennyGraph_k5`
- **Octahedral graph (Section 5.2)**: `octahedralGraph`, `octahedralDiameter_sq_eq`,
  `table2Literal_not_isSpherePacking`, `table2Literal_not_isPennyEmbedding`,
  `octahedralRepairedPoints`, `isPennyEmbedding_octahedralRepaired`,
  `isToroidalPennyGraph_octahedralGraph`, `isPlanarDrawing_octahedralGraph`,
  `isTopologicallyPlanar_octahedralGraph`, `not_isPlanarPennyGraph_octahedralGraph`
- **$K_{3,3}$ & Conjecture 1 (Section 5.3)**: `k33Table3Points`, `isPennyEmbedding_k33Table3`,
  `isToroidalPennyGraph_k33`, `isToroidalGeodesicEmbeddable_k33`,
  `k33_diameter_lt_octahedralDiameter`, `not_isSpherePacking_k33_diameter_as_radius`,
  `table3_not_isSpherePacking_at_diameter`, `k33Alt28Points`, `isPennyEmbedding_k33Alt28`,
  `not_conjecture1_pointSet_similarity`, `not_conjecture1_similarity`,
  `not_conjecture1_strict_isometry`
- **$K_6$ and $K_7$ (Section 6)**: `not_isToroidalPennyGraph_completeGraph_fin6`,
  `not_isToroidalPennyGraph_completeGraph_of_six_le`,
  `not_isToroidalPennyGraph_completeGraph_fin7`, `isTorusGeodesicDrawing_k7`,
  `isToroidalGeodesicEmbeddable_completeGraph_fin7`, `isTorusGeodesicDrawing_k7_deleteVertex`,
  `isToroidalGeodesicEmbeddable_k7_induce_compl`,
  `isToroidalGeodesicEmbeddable_completeGraph_fin6`,
  `isToroidalGeodesicEmbeddable_completeGraph_of_le_seven`, `triangularLattice_degree_six`
