# A Flexible Polyhedron Without Self-Intersections in Euclidean 3-Space, All of Whose Dihedral Angles Change During a Flex

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2406.14147v2** by Victor Alexandrov and Evgenii Volokitin.

## Formalization Notes

1. **Coplanar edge-vs-triangle-edge determinant in Step 3 on $\mathscr{P}$ (Section 6, Proof of
   Lemma 4, lines 1251--1252, and Section 7, lines 1423--1425 of `alex_volok_eng.tex`,
   `arXiv:2406.14147v2`)**:
   - **Source text**: In the proof of Lemma 4, the authors state that their
     Step 1--5 segment-triangle intersection algorithm *"found no self-intersections of
     $\mathscr{P}$ or 'exceptional' cases requiring additional study"*, and in Section 7
     (`alex_volok_eng.tex`, lines 1423--1425) they write: *"observe that non[e] of the determinants
     (3) and (4), calculated in the proofs of Lemmas 3 and 4, were equal to zero."*
   - **Note**: For the modified Steffen polyhedron $\mathscr{M}$ (and the unmodified Steffen
     polyhedron $\mathscr{S}$), every Step-3/Step-4 determinant in Equations (3) and (4) is indeed
     strictly nonzero (`modSteffen_no_exceptional_cases`, `steffen_no_exceptional_cases`). On the
     $26$-vertex polyhedron $\mathscr{P}$, however, there exist disjoint face-edge pairs whose two
     Equation-(3) determinants have strictly opposite signs (so Step 3 evaluates the three cyclic
     Equation-(4) determinants) and for which **one** of the three Equation-(4) determinants equals
     zero because all four of its vertices lie in the horizontal plane $z = 0$, while the remaining
     two Equation-(4) determinants are nonzero with strictly opposite signs.
   - **Formal witness**: Theorem `Papers.arxiv_2406_14147.polyP_step3_coplanar_det_zero_witness`
     in `Papers/arxiv_2406_14147/SelfIntersectionCert.lean` exhibits the face
     $t = T_2 C_2 A_2 = \{1, 4, 5\} \in \mathrm{polyPTriangles}$ and the disjoint edge
     $s = T'_2 C'_2 = \{9, 10\} \in \mathrm{polyPEdges}$ on the exact coordinates `polyPPos` of
     Table 2:
     - $6\,\mathrm{Vol}(T_2, C_2, A_2, T'_2) \cdot 6\,\mathrm{Vol}(T_2, C_2, A_2, C'_2) < 0$, so
       $T'_2$ and $C'_2$ lie on strictly opposite sides of the plane of $T_2 C_2 A_2$ and Step 3
       proceeds to Equation (4);
     - $6\,\mathrm{Vol}(T'_2, C'_2, T_2, C_2) = 0$, since $T'_2, C'_2, T_2, C_2$ all have
       $z$-coordinate $0$;
     - $6\,\mathrm{Vol}(T'_2, C'_2, C_2, A_2) \cdot 6\,\mathrm{Vol}(T'_2, C'_2, A_2, T_2) < 0$.
   - **Resolution**: Two strictly opposite-signed Equation-(4) determinants already define a
     strictly separating plane between the closed segment $\mathrm{conv}\{z_1, z_2\}$ and the closed
     triangle $\mathrm{conv}\{y_1, y_2, y_3\}$ regardless of the sign or vanishing of the third
     Equation-(4) determinant (`disjoint_convexHull_of_sixVol_opp_sign` in
     `SelfIntersection.lean`), and this open strict-inequality disjunction (`IsStep34Certified`)
     both certifies `HasNoSelfIntersections polyPComplex polyPPos` (`hasNoSelfIntersections_polyP`)
     and remains open under small vertex perturbations (`eventually_hasNoSelfIntersections`,
     `eventually_hasNoSelfIntersections_polyP`), preserving Lemma 4, open embeddedness of
     $\mathscr{P}(t)$ in Section 7, and Theorem 1 in full strength.

## Source & Attribution

- **Title**: *A flexible polyhedron without self-intersections in Euclidean 3-space, all of whose dihedral angles change during a flex*
- **Author(s)**: Victor Alexandrov, Evgenii Volokitin
- **Copyright**: Copyright © 2024 Victor Alexandrov, Evgenii Volokitin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14147 (`arXiv:2406.14147v2`); DOI: https://doi.org/10.1134/S003744662406003X; Sib. Math. J. 65, No. 6, 1076-1101 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, and theorems in `Papers/arxiv_2406_14147/` are formalized inside
`namespace Papers.arxiv_2406_14147` on canonical `Mathlib` and `TauCeti` carriers
(`EuclideanSpace ℝ (Fin 3)`, `AbstractSimplicialComplex`, `IsPure`, `IsCombinatorialSphere`,
`Realization`, `AffineIsometryEquiv`, `LinearIsometryEquiv`, and `InnerProductGeometry.angle`), and
depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
axioms or external megatheorems.

- **Formalized results**:
  - **Problem 1 & Theorem 1** (`MainTheorem.lean`): Affirmative answer to I. Kh. Sabitov's question
    (`probl1_affirmative`, `thrm1_flexible_polyhedron_all_dihedrals_change`, `thrm1_polyP`),
    establishing that the $26$-vertex, $72$-edge, $48$-face polyhedron $\mathscr{P}$ in
    $\mathbb{R}^3$ has only triangular faces, has no self-intersections, is homeomorphic to the unit
    sphere $\mathbb{S}^2$, and admits a spatial flex on $[0, \mathrm{flexRadius})$ throughout which
    every realization remains embedded and none of its $72$ dihedral angles remains constant.
  - **Section 2 & Lemma 1** (`PolyhedralSurface.lean`, `Bricard.lean`): Polyhedral realizations in
    $\mathbb{R}^3$, self-intersections, diagonals and small diagonals, Bricard octahedra of type 1,
    and non-constancy of all diagonals (`bricard_all_diagonals_change`) and all $12$ dihedral angles
    (`lemma1_bricard_all_dihedral_angles_change`) of any flexible octahedron with nondegenerate
    faces and dihedral angles avoiding $0$ and $\pi$.
  - **Sections 3 & 4, Lemma 2** (`Combinatorics.lean`, `Coordinates.lean`, `SelfIntersection.lean`,
    `Flex.lean`, `Steffen.lean`): Exact radical coordinates, edge lengths, dihedral angles at
    $T_1 T_4$ ($\arccos(45/287)$ in $\mathscr{S}$ and $\pi/2$ in $\mathscr{M}$), half-turn
    symmetry $L$ (`steffenRotL_steffen_invariant` for $\mathscr{S}$ and
    `lemma2_modSteffen_rotL_invariant` for $\mathscr{M}$), and the explicit $1$-parameter spatial
    flex `steffenFlex` (`isSpatialFlex_steffenFlex`, `isFlexiblePolyhedron_steffen`,
    `hasNoSelfIntersections_steffenFlex`) of the Steffen polyhedron $\mathscr{S}$.
  - **Sections 5 & 6, Lemmas 3 & 4** (`SelfIntersection.lean`, `SelfIntersectionCert.lean`,
    `Steffen.lean`, `Flex.lean`): Oriented tetrahedron volume formulas (Equation (2)),
    segment-triangle disjointness and open determinant-sign certification, certified absence of
    self-intersections and sphere homeomorphisms for $\mathscr{S}$, $\mathscr{M}$, and
    $\mathscr{P}$, and spatial flexibility of $\mathscr{M}$ (`lemma3_modSteffen`) and $\mathscr{P}$
    (`lemma4_polyP`). Note a minor coplanarity statement discrepancy in Lemma 4 / Section 7
    recorded in `## Formalization Notes` (`polyP_step3_coplanar_det_zero_witness`).
  - **Section 7, Lemmas 5, 6 & 7** (`Flex.lean`, `Steffen.lean`, `DihedralVariation.lean`): The
    $4$-parameter flex family `polyPFourParamFlex` and $K$-invariant $1$-parameter flex `polyPFlex`,
    open embeddedness along `(|t| < flexRadius)`, Bricard propagation across all $56$ Bricard-orbit
    edges (`lemma5_edge_A2_T1`, `bricardEdges_dihedralAngle_not_const`), initial-velocity systems
    and certified interval bounds for the remaining $16$ edges (`lemma6_edges_C2_T2_and_C2_T3`,
    `lemma7_edges_T1_T3_and_T2_T4`), and synthesis over all $72$ edges
    (`polyP_all_dihedralAngles_change`).
  - **Section 8** (`Flex.lean`, `Steffen.lean`, `MainTheorem.lean`): Proof of Theorem 1,
    constant-length diagonals $T_2 T_3$ of $\mathscr{S}$ (`dist_steffenFlex_T2_T3`) and
    $\mathscr{M}$ (`dist_modSteffenFlex_T2_T3`) and $T_1 T_4, T_2 T_3$ of $\mathscr{P}$
    (`dist_polyPFlex_T1_T4`, `dist_polyPFlex_T2_T3`), and equivalence between constancy of a small
    diagonal and constancy of the corresponding dihedral angle
    (`smallDiagonal_const_iff_dihedralAngle_const`).
- **Open research problems & disclaimed numerical remark**:
  - **Problems 2 & 3** (Section 8): Posed by the authors as open
    research questions (existence of a *one-parametric* closed embedded flexible polyhedron in
    $\mathbb{R}^3$ all of whose dihedral angles change, and existence of a closed embedded flexible
    polyhedron in $\mathbb{R}^3$ all of whose *diagonals* change); neither is claimed or proved in
    `arXiv:2406.14147v2`. Also, the parenthetical numerical remark at the end of Section 3
    (`alex_volok_eng.tex`, lines 390--393, explicitly noted there without proof as *"not needed in
    this article"*) mentioning a $7.5^\circ$ embeddedness angle for $\mathscr{S}$ is not proved
    quantitatively; qualitative open embeddedness along the flex is proved in
    `hasNoSelfIntersections_steffenFlex` and `eventually_hasNoSelfIntersections_steffen`.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2406_14147.lean` | Root umbrella exporting all formalization modules |
| `Papers/arxiv_2406_14147/Combinatorics.lean` | Simplicial complexes, $2$-sphere stellar chains, $D_4$ orbits, and $72$-edge partition |
| `Papers/arxiv_2406_14147/Coordinates.lean` | Radical coordinates of $\mathscr{M}$ and $\mathscr{P}$, rotations $L, K$, and scale-$1000$ enclosures |
| `Papers/arxiv_2406_14147/PolyhedralSurface.lean` | Realizations, self-intersections, spatial flexes, dihedral angles, and velocity criteria |
| `Papers/arxiv_2406_14147/Bricard.lean` | Type-1 Bricard octahedra and Lemma 1 (all diagonals and dihedral angles vary) |
| `Papers/arxiv_2406_14147/SelfIntersection.lean` | Lemma 2 symmetry, Equation (2) volumes, segment-triangle certification, and open stability |
| `Papers/arxiv_2406_14147/SelfIntersectionCert.lean` | Certified embeddedness of $\mathscr{M}$ and $\mathscr{P}$, sphere homeomorphisms, and coplanarity witness |
| `Papers/arxiv_2406_14147/Flex.lean` | Dihedral angles at $T_1 T_4$, flexes $\mathscr{M}(t)$ and $\mathscr{P}(t)$, Lemmas 3--4, and Section 8 remarks |
| `Papers/arxiv_2406_14147/Steffen.lean` | Unmodified Steffen polyhedron $\mathscr{S}$ embeddedness, flex $\mathscr{S}(t)$, and $4$-parameter flex of $\mathscr{P}$ |
| `Papers/arxiv_2406_14147/DihedralVariation.lean` | Lemmas 5, 6, and 7: non-constancy of all $72$ dihedral angles of $\mathscr{P}(t)$ |
| `Papers/arxiv_2406_14147/MainTheorem.lean` | Theorem 1 and affirmative resolution of Problem 1 |
