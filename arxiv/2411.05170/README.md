# Using Geometric Symmetries to Achieve Super-Smoothness for Cubic Powell--Sabin Splines (`arXiv:2411.05170v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below document formalization notes and statement discrepancies encountered when translating Grošelj and Speleers, *"Using Geometric Symmetries to Achieve Super-Smoothness for Cubic Powell--Sabin Splines"* (`arXiv:2411.05170v1`, `ps3_symmetries.tex`) into Lean 4.

### 1. Pointwise vs. Neighborhood $C^2$ Continuity at $v_{ijk}$ (Section 3.1, Remark 5)

- **Source reference**: `ps3_symmetries.tex` (`arXiv:2411.05170v1`), Section 3.1, Remark 5 (lines 381--384), citing Grošelj and Speleers (*Comput. Aided Geom. Des.* 57, 2017).
- **Source statement**: Remark 5 states that if a spline $S \in \mathbb{S}_3^1(\Delta_{\mathrm{PS}})$ satisfies the bisector $C^2$ smoothness conditions of Proposition 4 (equation (7)) across $[v_{ij}, v_{ijk}]$, $[v_{jk}, v_{ijk}]$, and $[v_{ki}, v_{ijk}]$, then "$S$ is also $C^2$ smooth at the split point $v_{ijk}$."
- **Exact mathematical clarification**: Because $S$ is piecewise cubic and globally $C^1$ on $t_{ijk}$, matching second-order derivatives across the three bisectors forces all six subtriangle cubic polynomials to agree up to second order at the single point $v_{ijk}$ (`rem_c2_smoothness_et` in `SuperSmoothness.lean`), and therefore `fderiv ℝ (extendDomain S.1)` is Fréchet differentiable at $v_{ijk}$ (`rem_c2_smoothness_et_hasFDerivAt`, i.e., $S$ is pointwise twice differentiable at $v_{ijk}$). However, this does **not** imply that $S$ is $C^2$ on any open neighborhood of $v_{ijk}$ (Mathlib's `ContDiffAt ℝ 2 (extendDomain S.1) (Δ.triSplit t)`), because the three radial edges $[v_i, v_{ijk}]$ meet every neighborhood of $v_{ijk}$ and need not satisfy the radial $C^2$ conditions of Proposition 8 (`pro_c2_smoothness_vt`).
- **Counterexample witness**: `rem_c2_smoothness_et_not_contDiffAt_witness` in `Papers/arxiv_2411_05170/Remark4Counterexample.lean` exhibits an explicit `S : C1SplineSpace mixedRefinement` (namely $B_{01,2}^e = \text{\texttt{ssBasisEdge mixedRefinement q 0 ⟨(0, 1), \_⟩}}$ on the concrete conformal 2-triangle Powell--Sabin refinement `mixedRefinement`, where triangle `0` is symmetrically refined) satisfying `IsSmoothAcrossEdge 2` across all three bisectors of triangle `0` and `DifferentiableAt ℝ (fderiv ℝ (extendDomain S.1)) (mixedRefinement.triSplit 0)`, while `¬ ContDiffAt ℝ 2 (extendDomain S.1) (mixedRefinement.triSplit 0)`.
- **Full neighborhood $C^2$ repair**: When `IsSmoothAcrossEdge 2` holds across both the three bisectors and the three radial edges of $t_{ijk}$ (as verified on every $t_{ijk} \in T_{\mathrm{S}}$ for the reduced basis in `pro_c2_smoothness_bv`, `pro_c2_smoothness_t_bt`, and Theorem 17 `reducedSpline_c2_smoothness`), `contDiffOn_openSimplex_of_c2_subEdges` and `contDiffAt_triSplit_of_c2_subEdges` establish full `ContDiffOn ℝ 2` on $(F\, t).\mathrm{openSimplex}$ and `ContDiffAt ℝ 2` at `Δ.triSplit t`.

## Source & Attribution

- **Title**: *Using Geometric Symmetries to Achieve Super-Smoothness for Cubic Powell-Sabin Splines*
- **Author(s)**: Jan Grošelj, Hendrik Speleers
- **Copyright**: Copyright © 2024 Jan Grošelj, Hendrik Speleers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.05170 (`arXiv:2411.05170v1`, submitted 2024-11-07); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers **every compiled theorem, proposition, lemma, and remark** in `ps3_symmetries.tex` (`arXiv:2411.05170v1`, up to `\end{document}` at line 914), strictly inside `namespace Papers.arxiv_2411_05170`, proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

- **Canonical carriers reused**: `EuclideanSpace ℝ (Fin 2)` and `Affine.Triangle ℝ` from Mathlib; `SimplexSpline.IsConformalTriangulation`, `SimplexSpline.polyFun2`, `SimplexSpline.triDomain`, `SimplexSpline.triVertices`, `SimplexSpline.triEdges`, `SimplexSpline.stdSquareTriangulation`, `SimplexSpline.iteratedFDeriv_eq_on_edge_of_contDiffOn`, and `SimplexSpline.contDiffOn_of_iteratedFDeriv_eq_on_edge` from `PaperLib.NumericalAnalysis.SimplexSpline.*`; `MvPolynomial.restrictTotalDegree` from `TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree`.
- **Standalone proofs of cited background results**: Grošelj & Speleers (2017) Theorem 2 (`th_c1_basis` — $C^1$ B-spline basis and $\dim \mathbb{S}_3^1(\Delta_{\mathrm{PS}}) = 3|V| + 4|E|$), Powell & Sabin (1977) refinement existence via triangle incenters (`incenterRefinement`, `nonempty_powellSabinRefinement`), and Ramshaw (1987) blossom characterization of edge smoothness (`isSmoothAcrossEdge_iff_cubicBlossom`) are all proved directly under standard Lean axioms.
- **Standing parameter convention (Remark 3, lines 317--327)**: following the paper's stated specialization $\sigma_{i,j,k} = \sigma_{i,j} = \frac{1}{2}$, the dual functionals $\beta_{i,j,k}^t$ and $\beta_{i,j}^e$ (`betaSubTri`, `betaBdryEdge`) are defined directly with $\sigma = \frac{1}{2}$.
- **Formalization note on Remark 5**: bisector $C^2$ conditions yield matching iterated derivatives up to order $2$ at $v_{ijk}$ and Fréchet differentiability of `fderiv ℝ (extendDomain S.1)` at $v_{ijk}$ (`rem_c2_smoothness_et`), whereas open-neighborhood `ContDiffAt ℝ 2` fails in general unless radial $C^2$ conditions also hold (`rem_c2_smoothness_et_not_contDiffAt_witness`, `contDiffAt_triSplit_of_c2_subEdges`). See `## Formalization Notes`.
- **Non-vacuity and Section 5.4 dimension witnesses**: `mixedTriangulation` and `mixedRefinement` exhibit a concrete conformal 2-triangle Powell--Sabin refinement where triangle `0` is symmetrically refined (`0 ∈ symTriangles`) and triangle `1` is asymmetrically refined (`1 ∉ symTriangles`), realizing $\dim \mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}}) = 20 < 32 = \dim \mathbb{S}_3^1(\Delta_{\mathrm{PS}})$ (`finrank_reducedSplineSpace_lt_c1_mixedRefinement`) and separating $C^1$ from $C^2$ edge smoothness on `stdSquareTriangulation` (`witness_stdSquare_c1_not_c2_and_c2`). Heuristic planar approximations (`|E| ≈ 3|V|`, `|T| + |E^b| ≈ 2|V|`) and narrative mesh comparisons in Section 5.4 (Examples 25--26, lines 873--891) are reflected through exact dimension identities (`finrank_reducedSplineSpace_empty_sym`, `finrank_reducedSplineSpace_all_sym`, `finrank_reducedSplineSpace_le_c1`).

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Triangulation.lean` | Sec. 2.1, 5.1 | `triBary`, `attachedTriangles`, `boundaryEdges`, `interiorEdges`, `three_mul_card_add_boundaryEdges_eq_two_mul_triEdges` |
| `RefinementBase.lean` | Sec. 2.1 | `PowellSabinRefinement`, `SubTriIdx`, `edgeSplitRatio`, `triSplitEdgeRatio`, `isConformalTriangulation_psTriangle` |
| `Refinement.lean` | Sec. 2.1, 2.3, 4 | `psBoundaryEdges`, `ps_dim_identity`, `incenterRefinement`, `IsSymmetricallyRefined`, `symTriangles`, `mixedRefinement` |
| `Blossom.lean` | Sec. 2.2, 5.3 | `cubicBlossom`, `eq_cubicBlossom_of_symm_affine_diag`, `polyFun2_eq_sum_baryCoord_cubicBlossom`, `contDiffOn_iUnion_closedSimplex_iff` |
| `EdgeSmoothness.lean` | Sec. 2.2 (Lemma 1) | `IsSmoothAcrossEdge`, `isSmoothAcrossEdge_iff_cubicBlossom`, `smoothness_edge_c1`, `smoothness_edge_c2`, `witness_stdSquare_c1_not_c2_and_c2` |
| `C1Spline.lean` | Sec. 2.3 | `C1SplineSpace`, `piecePoly`, `subTriPoly`, `VertexTriangles`, `nonempty_vertexTriangles`, `betaVertex`, `betaSubTri`, `betaBdryEdge` |
| `C1Basis.lean` | Sec. 2.3 (Thm. 2) | `c1SplineEquivDual`, `c1BasisModuleBasis`, `th_c1_basis`, `finrank_c1SplineSpace`, `c1Basis_nonneg`, `sum_c1Basis_eq_one` |
| `SuperSmoothness.lean` | Sec. 3 (Props. 4, 8; Lemmas 6--7; Rem. 5) | `pro_c2_smoothness_et_boundary`, `pro_c2_smoothness_et_interior`, `rem_c2_smoothness_et`, `nuWeight`, `lem_c2_smooth_vt_bloss_v_*`, `lem_c2_smooth_vt_bloss_t`, `pro_c2_smoothness_vt`, `contDiffOn_openSimplex_of_c2_subEdges` |
| `SuperSmoothBasis.lean` | Sec. 4.1--4.2 (Props. 9, 11; Lemma 10) | `pro_c2_smoothness_bv`, `omegaPointInterior`, `omegaWeightInterior`, `lem_relations_omega_nu`, `ssBasisEdgeInterior`, `pro_c2_smoothness_be`, `blossom_inter_be_t1`, `blossom_inter_be_t2` |
| `SymmetricTriBasis.lean` | Sec. 4.3--4.4 (Lemma 12; Props. 13--15) | `omegaPointBoundary`, `omegaWeightBoundary`, `lem_relations_omega_nu_boundary`, `ssBasisEdgeBoundary`, `pro_c2_smoothness_bbe`, `ssBasisEdge`, `ssBasisSymTri`, `pro_c2_smoothness_t_bt`, `pro_c2_smoothness_nt_bt` |
| `ReducedSpace.lean` | Sec. 5.1 (Thms. 16--17) | `ReducedDualIdx`, `card_reducedDualIdx`, `reducedBasis`, `ReducedSplineSpace`, `reducedSplineSpace_le_c1`, `reducedSpline_c2_smoothness` |
| `ReducedDualBasis.lean` | Sec. 5.2 (Lemmas 18--21; Thm. 22) | `redBetaVertex`, `redBetaSymTri`, `redBetaNonSymEdge`, `redBetaBdryEdge`, `lem_biorthogonality_{v,t,e,be}`, `th_red_basis`, `finrank_reducedSplineSpace` |
| `ReducedBasisProps.lean` | Sec. 5.3--5.4 (Thms. 23--24) | `th_poly_reproduction`, `reducedBasis_nonneg`, `sum_reducedBasis_eq_one`, `sum_redGreville_smul_reducedBasis_eq`, `th_red_basis_properties`, `finrank_reducedSplineSpace_empty_sym`, `finrank_reducedSplineSpace_all_sym`, `finrank_reducedSplineSpace_le_c1`, `finrank_reducedSplineSpace_lt_c1_mixedRefinement` |
| `Remark4Counterexample.lean` | Sec. 3.1 (Rem. 5) | `rem_c2_smoothness_et_not_contDiffAt_witness` |
