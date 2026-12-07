# The Birational Geometry of Ceva's Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas Prince's article *"The Birational Geometry of Ceva's Theorem"* (`arXiv:2406.08378`, submitted 2024-06-12), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Birational Geometry of Ceva's Theorem*
- **Author(s)**: Thomas Prince
- **Copyright**: Copyright © 2024 Thomas Prince (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.08378 (`arXiv:2406.08378v1`); arXiv math.AG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, theorems, propositions, examples, and remarks in Sections 1–9 of `arXiv:2406.08378` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2406_08378`:

1. **Euclidean and Linear-Algebraic Ceva's Theorem (`Papers/arxiv_2406_08378/EuclideanCeva.lean`)** — Sections 1–2:
   - Ceva's theorem for interior cevian segments on affinely independent triangles in real inner product spaces (`ceva_theorem`) and Euclidean affine spaces (`ceva_theorem_affine`), together with segment-versus-line concurrency (`ceva_segment_concur_iff_line_concur`, `ceva_affineSegment_concur_iff_line_concur`).
   - Signed-length extension to points on extended sidelines (`ceva_signed_lines`, `ceva_signed_lines_of_ne_zero`).
   - Linear-algebraic formulation via three origin planes in $K^3$ (`cevaPlaneA`, `cevaPlaneB`, `cevaPlaneC`), the $3 \times 3$ annihilation matrix `cevaPlaneMatrix` with determinant $d_0 e_0 f_0 - d_1 e_1 f_1$ (`cevaPlaneMatrix_det`), nontrivial intersection (`cevaPlanes_inf_ne_bot_iff`), height-one lifting (`heightOneLift`, `triangleLiftMatrix`), and the planar determinant proof (`ceva_theorem_finTwo`), plus positive and negative witnesses (`ceva_medians_witness`, `ceva_nonconcur_witness`).

2. **Point Blowups, the del Pezzo Surface of Degree Six, and Rank-1 Matrix Completion (`Papers/arxiv_2406_08378/BlowupAndDelPezzo.lean`)** — Sections 3–7:
   - Reference triangle vertices `triangleVertexA`, `triangleVertexB`, `triangleVertexC`, coordinate lines `coordLine` identified with vertex joins (`coordLine_zero_eq_joinLine`, `coordLine_one_eq_joinLine`, `coordLine_two_eq_joinLine`), and side points `sidePointD`, `sidePointE`, `sidePointF`.
   - Origin blowups of the affine plane (`affineOriginBlowup`, blowdown equivalence `affineOriginBlowupComplEquiv`, exceptional fiber `affineOriginBlowupExceptionalEquiv`, affine chart `affineOriginBlowupChartZeroEquiv`), the projective plane (`projPlaneOriginBlowup`, chart restriction `projPlaneOriginBlowupAffineChartEquiv`), and scheme-theoretic origin blowup comparisons (`schemeOriginBlowupIncidenceClosedImmersion`, `schemeOriginBlowupChartZeroIso`, `schemeOriginBlowupChartZero_algEquiv_coords`, `schemeOriginBlowupChartZero_incidence_fst`, `schemeOriginBlowupChartZero_incidence_snd`).
   - The del Pezzo surface of degree six $S \subset \mathbb{P}^2 \times (\mathbb{P}^1)^3$ (`delPezzoSixIncidence`), its characterization via concurrent cevians (`mem_delPezzoSixIncidence_iff_mem_lines`), the Ceva cubic hypersurface $H = V(d_0 e_0 f_0 - d_1 e_1 f_1)$ (`cevaCubicHypersurface`), the three chart maps (`cevaChartMapZero`, `cevaChartMapOne`, `cevaChartMapTwo`) with overlap agreement, and the explicit bijection `delPezzoSixIsoCevaHypersurface` (`image_delPezzoSixProj_eq`).
   - The rational map $\mathbb{P}^2 \dashrightarrow (\mathbb{P}^1)^3$ (`tripleProj`, `tripleProjDomain`), equivalence between its image and rank-1 matrix completion of $M_{2,1}$ (`cevaPartialMatrix21`, `CanCompleteCevaMatrix21`, `mem_range_tripleProj_iff_canCompleteCevaMatrix21`), characterization of its image as $H \setminus (E_A \cup E_B \cup E_C)$ (`mem_range_tripleProj_iff_mem_cevaCubicHypersurface`), and a concrete non-completion witness on $E_A$ (`exceptionalFiber_not_canCompleteCevaMatrix21`).

3. **Projective Simplices and Coordinate Projections (`Papers/arxiv_2406_08378/ProjectiveSimplex.lean`)** — Section 8:
   - Coordinate subspaces $\langle I \rangle$ (`coordSubspace`, `coordSubmodule`), standard vertices (`stdVertex`), vertex-span characterization (`coordSubspace_eq_span_vertices`), opposite coordinate faces $\langle I^c \rangle$ (`oppositeCoordSubspace`), spans with points (`facePointSpan`, `facePointSpan_eq_span_insert`), rational coordinate projections $\pi_I : \mathbb{P}^n \dashrightarrow \mathbb{P}^k$ (`coordProj`, `coordProjDomain`, `coordProjDomain_eq_compl_opposite`), coordinate embeddings (`coordEmbed`, `range_coordEmbed`, `coordProj_coordEmbed`), geometric incidence characterization `facePointSpan_opposite_inf_coordSubspace`, subset compatibility `coordProj_comp_subset`, and the $\mathbb{P}^3 \dashrightarrow \mathbb{P}^1$ example (`projThreeToOneExample`).

4. **Higher-Dimensional Ceva Theorems and Rank-1 Matrix Completion (`Papers/arxiv_2406_08378/HigherCeva.lean`)** — Section 9:
   - Cevian hyperplanes (`cevianHyperplane`, `mk_mem_cevianHyperplane_iff`) and the $k = 1$ concurrency theorems (`higher_ceva_k_one`, `higher_ceva_k_one_proj`, `higher_ceva_k_one_coords`).
   - Partial Ceva matrices $M_{n,k}$ (`cevaPartialMatrix`), open torus `nonvanishingTupleLocus` ($U$), projection image `cevaProjectionImage` ($V$), vanishing specified $2 \times 2$ minors (`HasVanishingSpecifiedMinors`), the characterization $V = U \cap V(\text{minors})$ for $k > 1$ (`cevaProjectionImage_eq_vanishingLocus_minors`), and rank-1 matrix completion (`mem_cevaProjectionImage_iff_exists_rankOne_completion`).
   - Explicit description of $M_{2,1}$ (`cevaPartialMatrix_two_one`), sharpness of $k > 1$ (`not_cevaProjectionImage_eq_vanishingLocus_minors_one`), and concrete rational membership/non-membership witnesses for $n = 3, k = 2$ (`exists_cevaProjectionImage_witness_fin_four`, `exists_notMem_cevaProjectionImage_witness_fin_four`).

*Note on open research questions in the paper*: Question 15 (describing an ideal whose vanishing locus coincides with $V$ on $U$, together with the concluding remarks on radicality and permitting coordinates to vanish) and Question 22 (higher-rank $r+1$ completion of $M_{n,k}$ / existence of an $r$-dimensional linear space intersecting all the spans of the chosen points and their opposite faces) are posed as open research questions in `arXiv:2406.08378` rather than proved theorems; all formal theorems, propositions, definitions, and examples of the paper are proved under standard Lean axioms.

## Section-to-Module Mapping

| Paper Section | Topic | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §1 | Euclidean Ceva's theorem & signed lengths | `EuclideanCeva.lean` | `ceva_theorem`, `ceva_theorem_affine`, `ceva_signed_lines`, `ceva_segment_concur_iff_line_concur` |
| §2 | Linear-algebraic determinant & height-one lift | `EuclideanCeva.lean` | `cevaPlaneMatrix`, `cevaPlaneMatrix_det`, `cevaPlanes_inf_ne_bot_iff`, `triangleLiftMatrix`, `ceva_theorem_finTwo` |
| §3 | Projective plane triangle & coordinate lines | `BlowupAndDelPezzo.lean` | `triangleVertexA`/`B`/`C`, `coordLine`, `coordLine_zero_eq_joinLine`, `sidePointD`/`E`/`F` |
| §4 | Blowing up the affine & projective plane | `BlowupAndDelPezzo.lean` | `affineOriginBlowup`, `affineOriginBlowupComplEquiv`, `affineOriginBlowupChartZeroEquiv`, `projPlaneOriginBlowup`, `schemeOriginBlowupChartZeroIso` |
| §5–§6 | Del Pezzo surface $S$ of degree $6$ & isomorphism $S \simeq H$ | `BlowupAndDelPezzo.lean` | `delPezzoSixIncidence`, `cevaCubicHypersurface`, `cevaChartMapZero`/`One`/`Two`, `delPezzoSixIsoCevaHypersurface`, `image_delPezzoSixProj_eq` |
| §7 | Rational projection $\mathbb{P}^2 \dashrightarrow (\mathbb{P}^1)^3$ & $M_{2,1}$ completion | `BlowupAndDelPezzo.lean` | `tripleProj`, `cevaPartialMatrix21`, `CanCompleteCevaMatrix21`, `mem_range_tripleProj_iff_canCompleteCevaMatrix21`, `mem_range_tripleProj_iff_mem_cevaCubicHypersurface` |
| §8 | Projective simplices & coordinate projections $\pi_I$ | `ProjectiveSimplex.lean` | `coordSubspace`, `oppositeCoordSubspace`, `facePointSpan`, `coordProj`, `coordEmbed`, `facePointSpan_opposite_inf_coordSubspace`, `projThreeToOneExample` |
| §9 | Higher-dimensional Ceva ($k=1$, $k>1$ minors, $M_{n,k}$ completion) | `HigherCeva.lean` | `cevianHyperplane`, `higher_ceva_k_one`, `cevaPartialMatrix`, `HasVanishingSpecifiedMinors`, `cevaProjectionImage_eq_vanishingLocus_minors`, `mem_cevaProjectionImage_iff_exists_rankOne_completion` |
