# Mutually Unbiased Bases via Complex Projective Trigonometry

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Mutually unbiased bases via complex projective trigonometry*
- **Author(s)**: Mikhail G. Katz
- **Copyright**: Copyright © 2024 Mikhail G. Katz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.20873 (`arXiv:2405.20873v1`, submitted `2024-05-31`);
  DOI: `https://doi.org/10.1515/math-2024-0019`; *Open Mathematics* 22 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, geometric construction, intermediate lemma, identity, and theorem in Sections 1–4
of `arXiv:2405.20873` is formalized in `namespace Papers.arxiv_2405_20873` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

The synthetic complex projective arguments are stated directly on the Fubini–Study Riemannian
manifold `ComplexProjective.UnitCurvatureCP 2` (holomorphic sectional curvature `1`, totally real
sectional curvature `1 / 4`, geodesic diameter `π`) and connected bijectively to
`OrthonormalBasis.IsMutuallyUnbiased` and `OrthonormalBasis.IsCompleteMUB` on
`EuclideanSpace ℂ (Fin 3)` and on any complex inner product space `E` of dimension
`Module.finrank ℂ E = 3`.

## Section-to-Module Mapping

| Paper Section | Module | Key Declarations |
| --- | --- | --- |
| §1.1–1.2 (Synthetic description, eq. `(1.1)`) | `Papers/arxiv_2405_20873/ProjectiveGeometry.lean` | `mubDist`, `IsProjectiveBasis`, `IsProjectiveMUBPair`, `isProjectiveMUBPair_basisProjPoints_iff`, `exists_orthonormalBasis_basisProjPoints_eq`, `cpLine`, `cpLineSpan`, `unitCP1EquivSphereTwo`, `dist_unitCP1_eq_sphericalDist`, `cpLineSpanEquivSphere`, `cp1_and_sphere_curvature_one`, `IsRegularSphericalTetrahedron`, `isRegularSphericalTetrahedron_sphere_iff_orthogonal_regularTetrahedron`, `regularTetrahedronPoints`, `isRegularSphericalTetrahedron_regularTetrahedronPoints` |
| §1.3–1.4 (eq. `(1.2)`, `S¹`, `ℝℙ²`) | `Papers/arxiv_2405_20873/CutLocusAndRealPlanes.lean` | `cutLocus`, `cutLocus_eq_cpLine_orthogonal`, `cutLocus_eq_cpLineSpan`, `cpLineSpan_inter_cutLocus_eq_singleton`, `equatorCircle`, `equatorSet`, `equatorPolePlus`, `equatorPoleMinus`, `isProjectiveBasis_poles`, `equatorSet_eq_equidistant`, `rp2Embedding`, `rp2Subspace`, `isClosedEmbedding_rp2Embedding`, `dist_rp2Embedding`, `unitCPGeodesic_mem_rp2Subspace`, `unitCP_sectionalCurvature_totallyReal_on_rp2`, `geodesic_and_equator_subset_rp2Subspace` |
| §2 (eqs. `(2.1)`–`(2.4)`) | `Papers/arxiv_2405_20873/TrigonometryAndAngles.lean` | `hermitian_vector_angles_cos_eq`, `geodesic_tangent_angles_cos_eq`, `unitCP_curvature_pinching`, `shirokov_cosine_law`, `cutLocus_triangle_transport_and_dist`, `equator_holonomy_neg_in_rp2`, `equatorPole_phaseRotation_eq`, `rightTriangle_polePlus_in_rp2`, `cos_half_eq_cos_pi_sub_half_mul_cos_pi_div_four_iff`, `dist_poles_mubGeodesicPoint` |
| §3–§4 (MUB construction & completion) | `Papers/arxiv_2405_20873/MubConstruction.lean` | `equatorTrianglePoint`, `dist_equatorTrianglePoint`, `equatorDir`, `equatorDir_angles_at_base`, `mubPhase`, `mubSystemVec`, `mubProjectiveSystem`, `mubBasis_and_geodesics_mem_rp2Subspace`, `mubProjectiveSystem_tetrahedron_on_line`, `isProjectiveMUBPair_first_phased`, `isProjectiveBasis_phased`, `phased_cross_angles_at_base`, `isProjectiveMUBPair_phased_phased`, `mubProjectiveSystem_complete` |
| Theorem 1.1 (Main theorem) | `Papers/arxiv_2405_20873/MainTheorem.lean` | `theorem1_1_projective_complete_mub`, `mubOrthonormalSystem`, `isCompleteMUB_mubOrthonormalSystem`, `exists_completeMUB_extending_euclideanSpace`, `exists_completeMUB_extending_of_finrank_eq_three`, `exists_completeMUB_of_finrank_eq_three`, `standardFrameMUBSystem`, `isCompleteMUB_standardFrameMUBSystem` |
