# Extraction Theorems With Small Extraction Numbers (`arXiv:2411.18655`)

Lean 4 (`v4.36.0`) formalization of all compiled definitions, observations, lemmas, propositions,
theorems, and tight lower-bound constructions from *Extraction Theorems With Small Extraction
Numbers* (`arXiv:2411.18655`). Every theorem is proved with zero `sorry`, using standard Lean
axioms throughout and `PaperLib`'s Four Color Theorem megatheorem for the 4-coloring upper bounds
of 3D octants and 2D disks.

## Source & Attribution

- **Title**: *Extraction Theorems With Small Extraction Numbers*
- **Author(s)**: Arjun Agarwal, Sayan Bandyapadhyay
- **Copyright**: Copyright © 2024 Arjun Agarwal, Sayan Bandyapadhyay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.18655 (`arXiv:2411.18655`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2411_18655.lean`: Root module re-exporting all six submodules.
- `Papers/arxiv_2411_18655/Defs.lean`: Core definitions (`weightSum`, `Covers`,
  `CoveredAtLeastTwice`, `incidenceSet`, `fullInducedHypergraph`, `inducedHypergraph`,
  `HasExtractionNumberOn`, `HasExtractionNumber`) built on `Mathlib.Combinatorics.Hypergraph.Basic`
  and `PaperLib.Combinatorics.Hypergraph.Defs`, together with Proposition 1 and a concrete
  nontrivial witness.
- `Papers/arxiv_2411_18655/Intervals.lean`: `ClosedInterval`, greedy `keyIntervals` construction,
  Observation 1, Lemma 1 (proper 2-coloring of interval hypergraphs), and the tight extraction
  number `2` for 1D intervals.
- `Papers/arxiv_2411_18655/AxisSegments.lean`: `AxisSegment` in $\mathbb{R}^2$, Lemma 2 (proper
  4-coloring), a self-contained combinatorial proof of the $k$-box independent-set upper bound
  $|I| \le k^2 + 3k$ on $4k^2$ segments, and the tight extraction number `4` for 2D axis-parallel
  segments.
- `Papers/arxiv_2411_18655/AxisRays.lean`: `RayOrientation`, `AxisRay`, `HasAtMostRayTypes`,
  Lemmas 3–5 (proper 2-, 3-, and 4-colorings for 2, 3, and 4 ray orientations), matching lower
  bounds for each $i \in \{2, 3, 4\}$, and the unified Type-$i$ Rays Extraction Theorem.
- `Papers/arxiv_2411_18655/Octants.lean`: Reusable two-segment polyline planarity criterion
  `isPlanarDrawing_twoSegment` (targeting `PaperLib.Topology.JordanCurve.PlanarGraph.Basic`),
  `Octant3D`, Observation 2 (homothetic equilateral triangular slices on $x + y + z = c$),
  Lemma 6 (proper 4-coloring of 3D octant hypergraphs), the 4-octant / 6-point coplanar tight
  instance, the Octants Extraction Theorem, and the single-plane slice-coloring witness
  `exists_octant_antichain_slice_coloring_not_proper`.
- `Papers/arxiv_2411_18655/Disks.lean`: `Disk2D` (`Metric.closedBall` in $\mathbb{R}^2$),
  additively weighted Delaunay graph planarity and 4-coloring (`disks_proper_four_coloring`),
  Theorem 1 (`extract_disks`, `hasExtractionNumber_disks`), and the 4-disk / 6-point tight
  instance (`exists_disks_tight_instance`, `extraction_theorem_disks`).

## Paper-to-Lean Correspondence

All public declarations live in `namespace Papers.arxiv_2411_18655`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Theorem 1 (`\label{thm:extract-disks}`, `main.tex:145-150`) | `extract_disks`, `hasExtractionNumber_disks`, `exists_disks_tight_instance`, `not_hasExtractionNumber_disks_of_lt_four`, `extraction_theorem_disks` |
| Proposition 1 (`\label{prop:coloring-to-extr-thm}`, `main.tex:194-202`) | `exists_extraction_of_proper_coloring`, `hasExtractionNumberOn_of_proper_coloring`, `hasExtractionNumber_of_proper_coloring` |
| Observation 1 (`main.tex:220-222`) | `keyIntervals_b_lt_a_of_two_le_dist`, `keyIntervals_disjoint_of_two_le_dist`, `keyIntervals_inter_iff_of_isConnected` |
| Lemma 1 (`\label{lem:intervals}`, `main.tex:209-211`) | `intervals_proper_two_coloring` |
| Interval Extraction Theorem (`main.tex:233-239`) | `hasExtractionNumber_intervals`, `exists_intervals_tight_instance`, `not_hasExtractionNumber_intervals_of_lt_two`, `extraction_theorem_intervals` |
| Lemma 2 (`\label{lem:2Dseg}`, `main.tex:242-244`) | `axisSegments_proper_four_coloring` |
| Axis-Segments Extraction Theorem (`main.tex:253-270`) | `hasExtractionNumber_axisSegments`, `kBox_indep_card_le`, `kBoxSegments_extract_card_le`, `not_hasExtractionNumber_axisSegments_of_lt_four`, `extraction_theorem_axisSegments` |
| Lemma 3 (`\label{lem:type2ray}`, `main.tex:276-278`) | `type2Rays_proper_two_coloring_of_subset`, `type2Rays_proper_two_coloring` |
| Lemma 4 (`\label{lem:type3ray}`, `main.tex:287-289`) | `type3Rays_proper_three_coloring_of_subset`, `type3Rays_proper_three_coloring` |
| Lemma 5 (`\label{lem:type4ray}`, `main.tex:296-298`) | `type4Rays_proper_four_coloring` |
| Theorem (`\label{thm:typeiray}`, `main.tex:304-332`) | `not_hasExtractionNumber_type2Rays_of_lt_two`, `type3LowerRays_extract_card_le`, `not_hasExtractionNumber_type3Rays_of_lt_three`, `kBoxRays_extract_card_le`, `not_hasExtractionNumber_type4Rays_of_lt_four`, `extraction_theorem_axisRays` |
| Observation 2 (`main.tex:344-346`) | `octantSlice_eq_homothetic`, `octantSlice_equilateral_sides`, `octantSlice_inter_eq` |
| Lemma 6 (`\label{lem:octant}`, `main.tex:335-337`) | `octants_proper_four_coloring` |
| Octants Extraction Theorem (`main.tex:357-371`) | `hasExtractionNumber_octants`, `exists_octants_tight_instance`, `not_hasExtractionNumber_octants_of_lt_four`, `extraction_theorem_octants` |

## Formalization Notes

- **Real-valued mathematical scope**: This formalization proves all existential, combinatorial,
  and geometric claims over $\mathbb{R}$, $\mathbb{R}^2$, and $\mathbb{R}^3$. Polynomial-time
  algorithmic runtime remarks (such as "can be computed in polynomial time" in Theorem 1 and
  Section 3) are outside the scope of the real-valued formalization.
- **Proof-method note for Lemma 6 (`\label{lem:octant}`, `main.tex:352-355`, `arXiv:2411.18655`)**:
  The statement of Lemma 6 — that every finite set $\mathcal{O}$ of 3D octants containing
  $(+\infty, +\infty, +\infty)$ admits a proper 4-coloring of $H(\mathcal{O})$ — holds as stated
  and is proved in `Papers.arxiv_2411_18655.octants_proper_four_coloring`. In the source proof
  (`main.tex:352-355`), after discarding dominated octants to obtain an antichain $\mathcal{O}'$,
  the argument projects onto a single plane $x + y + z = c$ ($c > c_{\max}$) and reasons that any
  proper 4-coloring of the resulting equilateral-triangle slice hypergraph $H(\mathcal{T}_c)$ is
  also a proper 4-coloring of $H(\mathcal{O}')$. That intermediate reduction does not hold in
  general: a pair $\{O_i, O_j\}$ can form a size-2 hyperedge of $H(\mathcal{O}')$ at its join apex
  while its planar slice $T_i \cap T_j$ on $x + y + z = c$ is completely covered by other octants
  in $\mathcal{O}'$. Under standard Lean axioms,
  `Papers.arxiv_2411_18655.exists_octant_antichain_slice_coloring_not_proper` exhibits a
  6-octant dominance antichain with $c_{\max} = 100$ and a 4-coloring that is proper on
  $H(\mathcal{T}_c)$ for every $c > 100$, yet leaves the point $(0, 10, 10)$ covered solely by two
  octants of color `0`. To prove Lemma 6 directly, `Octants.lean` instead applies an infinitesimal
  perturbation of the $a$-coordinates on $\mathcal{O}'$ so every size-$\ge 2$ hyperedge contains a
  size-2 hyperedge, embeds the resulting size-2 intersection graph planarly in $\mathbb{C}$ via
  two-segment polylines (`isPlanarDrawing_twoSegment`), applies
  `SimpleGraph.IsTopologicallyPlanar.colorable_four`
  (`PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring`), and extends the 4-coloring to
  dominated octants in $\mathcal{O} \setminus \mathcal{O}'$.
