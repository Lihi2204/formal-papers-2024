# A Higher-Dimensional Version of Fáry's Theorem

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Karim Adiprasito and Zuzana Patáková**, *"A higher-dimensional version of Fáry's Theorem"*, `arXiv:2404.12265v3`, published in *Bulletin of the London Mathematical Society* (2025).

## Source & Attribution

- **Title**: *A higher-dimensional version of Fáry's Theorem*
- **Authors / Creators**: Karim Adiprasito and Zuzana Patáková
- **Source Preprint**: `arXiv:2404.12265v3` — <https://arxiv.org/abs/2404.12265v3>
- **Published Journal Reference**: *Bulletin of the London Mathematical Society* (published 2025-02-27), DOI: <https://doi.org/10.1112/blms.70036>
- **Copyright Notice**: Copyright © 2024 Karim Adiprasito, Zuzana Patáková (retained under CC BY 4.0).
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source work is licensed "as-is" and without warranties or conditions of any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of CC BY 4.0.
- **Modification / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2404_12265/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the `arXiv:2404.12265v3` preprint.
- **Non-Endorsement Notice**: Nothing in this formalization or documentation constitutes or implies endorsement by the original authors, the *Bulletin of the London Mathematical Society*, or the licensor.

## Mathematical Scope

Adiprasito and Patáková establish a piecewise-linear higher-dimensional analogue of Fáry's planar straight-line graph drawing theorem: whenever a finite simplicial complex $X$ embeds piecewise linearly into a compact Hausdorff $d$-dimensional PL manifold $M$, there exists a finite PL triangulation $M'$ of $M$ that contains $X$ as a subcomplex (and in fact as a strongly induced subcomplex, after modifying the original embedding map $\varphi : |X| \to M$).

### Proved under standard Lean axioms

The following parts of the paper are proved directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Classical 2D Fáry's Theorem (Theorem 1)**: every finite simple topologically planar graph admits a crossing-free straight-line drawing in the plane (`Papers.arxiv_2404_12265.fary_planar_straight_line`).
- **Derived Subdivisions and Inducedness (Section 1.1 & Figure 1)**: inducedness and restriction compatibility of $\mathrm{D}\Gamma \subseteq \mathrm{D}\Delta$ (`Papers.arxiv_2404_12265.derived_subcomplex_isInduced`, alongside `PreAbstractSimplicialComplex.derivedSubcomplexEquiv` in `PaperLib`), and both concrete four-cycle examples in Figure 1 showing that derived subdivisions need not be strongly induced (`Papers.arxiv_2404_12265.figure1_left_derived_induced_not_stronglyInduced`, `Papers.arxiv_2404_12265.figure1_right_derived_induced_not_stronglyInduced`).
- **Biased Derived Subdivisions and Lemma 6 (Section 1.1 & Figure 2)**: construction of the biased derived subdivision by starring faces of $\Delta \setminus \Gamma$ in reverse order of inclusion (`Papers.arxiv_2404_12265.biasedDerivedSubdivision_stellarMoveReachable`), proof that an induced subcomplex $\Gamma \subseteq \Delta$ becomes strongly induced in the biased derived subdivision (`Papers.arxiv_2404_12265.biasedDerivedSubdivision_isStronglyInduced`), preservation of combinatorial $(d-1)$-sphere vertex links across stellar, biased derived, and barycentric subdivisions (`IsCombinatorialSphere.link_biasedDerivedSubdivision`, `IsCombinatorialSphere.link_barycentricSubdivision`), and the explicit `Fin 3` triangle-and-edge star calculation in Figure 2 (`Papers.arxiv_2404_12265.figure2_biasedDerived_edge_triangle`).
- **Valid Edge Contractions, Edge Subdivisions, and Lemmata 7 & 8 (Section 1.2 & Figure 3)**: equivalence between valid edges (`IsContractibleEdge`) and avoidance of missing simplices (`Papers.arxiv_2404_12265.validEdge_iff_no_missingSimplex`), monotonicity and inducedness preservation of edge subdivisions (`Papers.arxiv_2404_12265.edgeSubdivision_mono_and_induced`), preservation of validity and strong inducedness under edge contraction (`Papers.arxiv_2404_12265.stronglyInduced_edgeContract`), strong inducedness of edge subdivision followed by biased derived subdivision (`Papers.arxiv_2404_12265.stronglyInduced_edgeSubd_biasedDerived`), and the complete `6`-vertex counterexample in Figure 3 (`Papers.arxiv_2404_12265.figure3_subd_contr_witness`).
- **PL Subdivision, Alexander–Newman Edge Moves, and PL-Triangulation Invariance** (`PaperLib.AlgebraicTopology.SimplicialComplex.PLSubdivision`, `AlexanderNewman`, `EdgeContraction`, and `PLTriangulation`): every PL embedding of a finite simplicial complex into a PL $d$-manifold becomes simplexwise linear on a finite PL-homeomorphic subdivision (`exists_simplexwiseLinearEmbedding_subdivision`), any two PL-homeomorphic finite simplicial complexes are related by edge subdivisions and valid edge contractions (`alexander_newman_edgeMoveEquivalent`), and finite PL triangulations are preserved under stellar, biased derived, barycentric, and interior valid edge-contraction moves.
- **Compact PL $d$-Sphere Witnesses**: verification that for every $d \ge 1$, the weak polyhedron of `standardSuccSimplexBoundary d` carries a compact Hausdorff boundaryless PL $d$-manifold atlas triangulated by `simplexBoundary univ`, on which non-degenerate $d$-dimensional subcomplexes satisfy all hypotheses of Theorem 2 (`Papers.arxiv_2404_12265.standardSimplexBoundary_isPLTriangulation`, `Papers.arxiv_2404_12265.fary_higher_dimensional_sphere_witness`).

## Axioms

All declarations in `Papers/arxiv_2404_12265/Subdivisions.lean` and `Papers/arxiv_2404_12265/EdgeOperations.lean`, as well as Theorem 1 (`fary_planar_straight_line`) and the compact PL $d$-sphere witnesses in `Papers/arxiv_2404_12265/MainTheorem.lean`, depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The global PL-manifold extension results — Theorem 2 (`fary_higher_dimensional`, `fary_higher_dimensional_boundaryless`, `fary_higher_dimensional_halfSpace`), Lemma 4 (`bing_triangulation_extension`, `bing_triangulation_extension_boundaryless`), and Lemma 5 (`zeeman_subdivision_extension`, `zeeman_subdivision_extension_boundaryless`) — additionally rely on a single published PL-topology megatheorem declared in `PaperLib.AlgebraicTopology.SimplicialComplex.PLTriangulation`:

1. `PaperLib.PreAbstractSimplicialComplex.zeeman_triangulation_extension_subdivision` — Zeeman's triangulation extension lemma with boundary-collar interior placement: pushing into the PL interior along a boundary collar when $d \ge 1$ and extending a simplexwise linear embedding into a compact Hausdorff PL $d$-manifold yields a finite PL triangulation containing a finite subcomplex PL-homeomorphic to $X$ whose vertices are interior vertices (`IsCombinatorialSphere` links) (Zeeman 1963, Chapter 1, Lemma 4; Rourke–Sanderson 1972, Theorems 2.11 and 2.25).

## Fidelity & Divergences

- **Lemma 5 (`zeeman_subdivision_extension`)**: The informal statement in `triangulations.tex` (lines 766–768) concludes that the triangulation $\widetilde{M}$ contains "some subdivision of $\widetilde{X}$ as a subcomplex". On abstract simplicial complexes (`PreAbstractSimplicialComplex`), `PaperLib.PreAbstractSimplicialComplex.zeeman_triangulation_extension_subdivision` — and hence `Papers.arxiv_2404_12265.zeeman_subdivision_extension` — expresses this conclusion as `X' ≤ M' ∧ PLHomeomorphic X' X` (existence of a finite subcomplex $X' \le M'$ PL-homeomorphic to $X$, without asserting compatibility with the original embedding $\varphi$). This is the exact abstract-complex property needed in Theorem 2's proof via the Alexander–Newman theorem.
- **Standing PL-manifold hypotheses**: Under Zeeman's standing PL-manifold conventions (`triangulations.tex`, line 746), finite triangulations of $M$ require $M$ to be a compact Hausdorff PL $d$-manifold (`[T2Space M] [CompactSpace M]`) modelled on a polyhedral-range model `I` (`IsConvexPolyhedron (range I)`, discharged automatically in the boundaryless and half-space specializations); when $M$ has nonempty boundary ($d \ge 1$), valid edge contractions must avoid boundary vertices, which the boundary-collar interior placement in `zeeman_triangulation_extension_subdivision` ensures throughout the Alexander–Newman move sequence.
- **Example 3**: `triangulations.tex` (lines 751–756) is an expository geometric remark explaining why the embedding map $\varphi$ must be modified when passing from a non-locally-flat cone $n * \gamma \subseteq S^4$ over a knot $\gamma \subseteq S^3$ to a subcomplex of a triangulation.

## Module Map

| Source Section / Item (`arXiv:2404.12265v3`) | Lean Module | Key Declarations (`Papers.arxiv_2404_12265.*`) |
|:--- |:--- |:--- |
| Section 1.1, Figure 1, Lemma 6, Figure 2 | `Papers.arxiv_2404_12265.Subdivisions` (`Papers/arxiv_2404_12265/Subdivisions.lean`) | `derived_subcomplex_isInduced`, `biasedDerivedSubdivision_isStronglyInduced`, `biasedDerivedSubdivision_stellarMoveReachable`, `figure1_left_derived_induced_not_stronglyInduced`, `fourCycleTriangleComplex`, `figure1_right_derived_induced_not_stronglyInduced`, `figure2_biasedDerived_edge_triangle` |
| Section 1.2, Figure 3, Lemma 7, Lemma 8 | `Papers.arxiv_2404_12265.EdgeOperations` (`Papers/arxiv_2404_12265/EdgeOperations.lean`) | `validEdge_iff_no_missingSimplex`, `edgeSubdivision_mono_and_induced`, `missingSimplex_of_stronglyInduced_inter_two_le`, `stronglyInduced_edgeContract`, `stronglyInduced_edgeSubd_biasedDerived`, `figure3AmbientComplex`, `figure3Subcomplex`, `figure3_subd_contr_witness` |
| Theorem 1 (Fáry), Theorem 2, Lemma 4 (Bing), Lemma 5 (Zeeman), & PL $d$-sphere witnesses | `Papers.arxiv_2404_12265.MainTheorem` (`Papers/arxiv_2404_12265/MainTheorem.lean`) | `fary_planar_straight_line`, `fary_higher_dimensional`, `fary_higher_dimensional_boundaryless`, `fary_higher_dimensional_halfSpace`, `bing_triangulation_extension`, `bing_triangulation_extension_boundaryless`, `zeeman_subdivision_extension`, `zeeman_subdivision_extension_boundaryless`, `standardSimplexBoundary_isPLTriangulation`, `fary_higher_dimensional_sphere_witness` |
