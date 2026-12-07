# A Note on Lenses in Arrangements of Pairwise Intersecting Circles in the Plane (`arXiv:2403.05270v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rom Pinchasi, *"A Note on Lenses in Arrangements of Pairwise Intersecting Circles in the Plane"* (`arXiv:2403.05270v1`, *The Electronic Journal of Combinatorics*, DOI: `10.37236/12054`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Cited Lune Bound (Theorem 2, `lenses_int_circles.tex`, lines 175–183)

In `lenses_int_circles.tex` (Section 1, lines 175–183, `arXiv:2403.05270v1`), Theorem 2 (citing N. Alon, H. Last, R. Pinchasi, and M. Sharir, *"On the Complexity of Arrangements of Circles in the Plane"*, *Discrete Comput. Geom.* **26** (2001), 465–492) states that for any family $\mathcal{F}$ of $n$ pairwise intersecting circles in the plane, the geometric graph $G$ on the centers of $\mathcal{F}$ whose edges correspond to pairs of discs whose difference is a lune in $\mathcal{A}(\mathcal{F})$ is a bipartite planar embedding and consequently $\mathcal{A}(\mathcal{F})$ has at most $2n - 4$ lunes.

In the cited source (Alon–Last–Pinchasi–Sharir 2001, Section 2), circles are assumed to lie in general position so that no three distinct circles meet at a common point, and Euler's bipartite planar edge bound $|E(G)| \le 2n - 4$ applies for $n \ge 3$. Because `arXiv:2403.05270v1` works with arbitrary families of pairwise intersecting circles (including coaxial pencils of $n$ circles passing through two common points, as in Figure 3), omitting those two conditions leads to two concrete boundary discrepancies formalized in `Papers/arxiv_2403_05270/Lunes.lean`:

1. **Coaxial-pencil families without `NoTripleIntersection`**: For every $n \ge 1$, the coaxial pencil `coaxialPencil n` of $n$ circles centered at $(k + 1, 0)$ with radius $\sqrt{(k + 1)^2 + 1}$ ($0 \le k < n$), all passing through $(0, 1)$ and $(0, -1)$, satisfies `IsPairwiseIntersecting (coaxialPencil n)` and `NoNestedDiscs (coaxialPencil n)` and determines `2n - 2` lunes (`Papers.arxiv_2403_05270.luneCount_coaxialPencil_eq`), since each consecutive pair $(C_k, C_{k+1})$ creates two opposite lunes (`C_k \setminus C_{k+1}` and `C_{k+1} \setminus C_k`). In particular, for $n = 3$, `coaxialPencil 3` determines $4 > 2 = 2 \cdot 3 - 4$ lunes (`Papers.arxiv_2403_05270.luneCount_coaxialPencil_three`).
2. **Two-circle boundary case ($n = 2$)**: Even under `NoTripleIntersection`, two crossing circles (`coaxialPencil 2`) satisfy `NoTripleIntersection (coaxialPencil 2)` and determine $2$ lunes whereas $2n - 4 = 0$ (`Papers.arxiv_2403_05270.luneCount_coaxialPencil_two`).

#### Formalized Resolution (`Papers/arxiv_2403_05270/Lunes.lean`)

* `Papers.arxiv_2403_05270.exists_triple_mem_of_isLuneIn_both` and `Papers.arxiv_2403_05270.not_isLuneIn_both_of_noTripleIntersection` show that when $n \ge 3$ and `NoTripleIntersection F` holds, no two circles in `F` can create lunes in both directions, so unordered edges of `luneGraph F` are in bijection with lune faces (`luneGraph_edgeSet_ncard_eq_luneCount`).
* `Papers.arxiv_2403_05270.isBipartite_luneGraph`, `Papers.arxiv_2403_05270.isPlanarDrawing_luneGraph`, and `Papers.arxiv_2403_05270.isStraightLinePlanar_luneGraph` establish that under `IsPairwiseIntersecting F` and `NoTripleIntersection F`, `luneGraph F` is bipartite and admits a straight-line planar embedding on the exact circle centers.
* `Papers.arxiv_2403_05270.luneCount_le_two_mul_sub_four` proves `luneCount F ≤ 2 * F.card - 4` under `IsPairwiseIntersecting F`, `NoTripleIntersection F`, and `3 ≤ F.card`.
* Note that Theorem 1, Theorem 3, and Theorem 4 in `arXiv:2403.05270v1` do not depend on Theorem 2, which is cited in Section 1 solely for historical comparison.

## Source & Attribution

- **Title**: *A Note on Lenses in Arrangements of Pairwise Intersecting Circles in the Plane*
- **Author(s)**: Rom Pinchasi
- **Copyright**: Copyright © 2024 Rom Pinchasi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05270v1 (`arXiv:2403.05270v1`); DOI: https://doi.org/10.37236/12054; *The Electronic Journal of Combinatorics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

Every theorem, geometric reduction, intermediate characterization, cited extremal geometric-graph theorem, and tightness construction in `lenses_int_circles.tex` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external axioms and zero unproved hypotheses:

1. **Theorem 1 (`Papers.arxiv_2403_05270.lenses_upper_bound`, `lenses_upper_bound_int`, `lenses_tight_for_ge_four`, `theorem_lenses`)**: Every finite family $\mathcal{F}$ of $n$ pairwise intersecting positive-radius circles in the Euclidean plane (`EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))`) determines at most $2n - 2$ lenses, and for every $n \ge 4$ the explicit family `tightFamily n` of $n$ pairwise intersecting circles determines $2n - 2$ lenses.
2. **Theorem 2 (citing Alon–Last–Pinchasi–Sharir 2001, `Papers.arxiv_2403_05270.isBipartite_luneGraph`, `isPlanarDrawing_luneGraph`, `isStraightLinePlanar_luneGraph`, `luneCount_le_two_mul_sub_four`)**: Under `NoTripleIntersection F`, the lune graph `luneGraph F` on circle centers is bipartite and admits a straight-line planar drawing on the exact circle centers, giving `luneCount F ≤ 2 * F.card - 4` for `3 ≤ F.card`, alongside exact coaxial-pencil sharpness examples (`luneCount_coaxialPencil_eq`, `luneCount_coaxialPencil_three`, `luneCount_coaxialPencil_two`; see `## Formalization Notes`).
3. **Theorem 3 (citing Katchalski–Last 1998, Valtr 1998, and Pinchasi 2008, `PaperLib.SimpleGraph.ncard_edgeSet_le_two_mul_sub_two_of_not_hasAvoidingEdges`, `PaperLib.SimpleGraph.ncard_edgeSet_le_two_mul_sub_two_of_forall_collinear_sbtw`, `PaperLib.SimpleGraph.exists_inGeneralPosition_not_hasAvoidingEdges_ncard_eq`)**: Proved in full generality under standard Lean axioms in `PaperLib.Combinatorics.SimpleGraph.GeometricGraph.AvoidingEdges` via Pinchasi's antipodal spherical lift to `G.bipartiteDoubleCover` on $S^2$, stereographic projection to $\mathbb{C}$, and Euler's bipartite planar girth bound, together with collinearity-safe vertex perturbation (`PaperLib.SimpleGraph.exists_inGeneralPosition_not_hasAvoidingEdges`) and tightness for all $n \ge 4$.
4. **Theorem 4 (`Papers.arxiv_2403_05270.avoidingEdges_characterization`, `not_hasAvoidingEdges_of_no_touching`)**: Under `IsPairwiseIntersecting F` and `NoNestedDiscs F`, two edges of the red-blue center graph `circleGraph F` are avoiding only when they are opposite red (lens) edges of a clockwise strictly convex quadrilateral of four circles all passing through a common point $M$ at which both diagonal circle pairs touch externally.

## Module Structure

### Shared Geometric-Graph Library (`PaperLib/Combinatorics/SimpleGraph/GeometricGraph/`)

- `PaperLib/Combinatorics/SimpleGraph/GeometricGraph/Basic.lean`: Avoiding segments (`PaperLib.EuclideanGeometry.AreAvoidingSegments`) and avoiding edges (`PaperLib.SimpleGraph.AreAvoidingEdges`, `PaperLib.SimpleGraph.HasAvoidingEdges`), half-plane area-form characterization, clockwise strictly convex quadrilateral extraction, and collinearity-safe general-position perturbation (`PaperLib.SimpleGraph.exists_inGeneralPosition_not_hasAvoidingEdges`).
- `PaperLib/Combinatorics/SimpleGraph/GeometricGraph/AvoidingEdges.lean`: Pinchasi's antipodal spherical-lift planarity theorem for `G.bipartiteDoubleCover` and the sharp $2n - 2$ Katchalski–Last–Valtr theorem (`PaperLib.SimpleGraph.ncard_edgeSet_le_two_mul_sub_two_of_not_hasAvoidingEdges`, `PaperLib.SimpleGraph.ncard_edgeSet_le_two_mul_sub_two_of_forall_collinear_sbtw`, `PaperLib.SimpleGraph.exists_inGeneralPosition_not_hasAvoidingEdges_ncard_eq`).

### Paper Formalization (`Papers/arxiv_2403_05270/`)

- `Papers/arxiv_2403_05270/Defs.lean`: Planar circles (`EuclideanGeometry.Sphere`), pairwise intersection, external/internal tangency and crossing trichotomy, arrangements, vertices, faces, digon connected-component characterization of lenses (`IsLensIn.openLens_face_and_edges`), lunes (`IsLuneIn`), and the red-blue center graph (`redGraph`, `blueGraph`, `circleGraph`, `centerPlacement`).
- `Papers/arxiv_2403_05270/NestedReduction.lean`: Nested-disc internal tangency, zero-lens property of outer nested discs (`nested_disc_no_lens`), inductive nested-disc elimination (`exists_noNestedDiscs_subfamily`), and impossibility of three pairwise touching circles at a common point (`not_three_pairwise_touching`).
- `Papers/arxiv_2403_05270/InversionReduction.lean`: Planar circle inversion (`invertCircle`), invariance of pairwise intersection, tangency, lenses, and `circleGraph`, hyperbolic coaxial-pencil characterization of collinear inverted centers, and generic inversion eliminating exterior collinear vertices on edges (`exists_inversion_collinear_sbtw`).
- `Papers/arxiv_2403_05270/Lunes.lean`: Coaxial-pencil lune counts (`luneCount_coaxialPencil_eq`), mutual-lune triple-intersection obstruction, bipartite straight-line planar embedding of `luneGraph F`, and the $2n - 4$ general-position lune bound (`luneCount_le_two_mul_sub_four`).
- `Papers/arxiv_2403_05270/CircularArcs.lean`: Quarter-turn operator `rot90`, 2D Lagrange/area-form identities, finiteness of distinct circle intersections, preconnectedness of circular caps, local distance-decreasing circle perturbations, and clockwise convex quadrilateral sign structure.
- `Papers/arxiv_2403_05270/TripleIntersection.lean`: Section 2 circular-arc containment analysis (`s₁, s₃, s₄` on $C_2$) and $\mathbb{Z}_2 \times \mathbb{Z}_2$ reflection/rotation symmetry establishing `triple_mem_characterization`.
- `Papers/arxiv_2403_05270/AvoidingCharacterization.lean`: Continuous radius inflation eliminating the triple-free four-circle case (`exists_triple_mem_of_four_avoiding`), Theorem 4 (`avoidingEdges_characterization`), and the touching-free corollary (`not_hasAvoidingEdges_of_no_touching`).
- `Papers/arxiv_2403_05270/TightConstruction.lean`: Explicit rational-parameter family `tightFamily n` realizing $n$ pairwise intersecting circles with at least $2n - 2$ lenses for every $n \ge 4$.
- `Papers/arxiv_2403_05270/MainTheorem.lean`: Clockwise lens uniqueness at a tangency vertex $M$, injective charging of avoiding red-edge pairs to blue tangency diagonals, unconditional $2n - 2$ lens bound (`lenses_upper_bound`, `lenses_upper_bound_int`), exact tightness (`lenses_tight_for_ge_four`), and combined Theorem 1 (`theorem_lenses`).
