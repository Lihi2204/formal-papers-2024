# Formalization of `arXiv:2410.17938`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *Polytope Division Method: A Scalable Sampling Method for problems with high-dimensional parameters*  
**Authors**: Evie Nielen, Oliver T. C. Tse, and Karen Veroy  
**Umbrella**: `Papers.arxiv_2410_17938` (`Papers/arxiv_2410_17938.lean`)

## Formalization Notes

Paper: *Polytope Division Method: A Scalable Sampling Method for Problems with High-Dimensional Parameters* (E. Nielen, O. T. C. Tse, K. Veroy).

### 1. Missing Dimension Hypothesis $d \ge 2$ in Appendix A Lemma A.1

1. **Exact source location**:
   `Proofs.tex`, lines 2–8, Lemma A.1:
   > *"Let $P \subset \mathbb{R}^d$ be a polytope. Let $F \in \partial P$ be a facet of $P$ and $x \in \mathrm{int}(P)$ be an interior point of $P$. Consider the polytope $\tau \coloneq \mathrm{Conv}(x \cup F)$. Then,*
   > $$\partial\tau = \{F\} \cup \bigl\{\mathrm{Conv}(x \cup G) : G \in \partial F\bigr\}."$$

2. **Mathematical explanation of the counterexample**:
   Lemma A.1 omits the dimension hypothesis $d \ge 2$ (which the authors explicitly include in the main-text target Lemma 3.12, `PolytopeDivisionMethod.tex`, line 252, and implicitly assume on line 11 of `Proofs.tex` when asserting that $G \in \partial F$ is $(d - 2)$-dimensional).

   When $d = 1$, take $P = [0, 1] \subset \mathbb{R}^1$, the lower facet $F = \{0\} \in \partial P$ ($\dim F = 0 = \dim P - 1$), and the interior point $x = \frac{1}{2} \in (0, 1) = \mathrm{int}(P)$. All stated hypotheses of Lemma A.1 hold, and $\tau = \mathrm{Conv}(\{x\} \cup F) = [0, \frac{1}{2}]$ is a $1$-dimensional closed segment whose facet set is
   $$\partial\tau = \bigl\{\{0\}, \{\tfrac{1}{2}\}\bigr\} = \{F, \{x\}\}$$
   of cardinality $2$. However, because $\dim F = 0$, $F$ has no facets ($\partial F = \emptyset$ by Definition 3.3(iii), `PolytopeDivisionMethod.tex`, line 63: $0 \le \dim(G) = \dim(F) - 1$), so the right-hand side of Lemma A.1 evaluates to
   $$\{F\} \cup \bigl\{\mathrm{Conv}(\{x\} \cup G) : G \in \partial F\bigr\} = \{F\} \cup \emptyset = \bigl\{\{0\}\bigr\}$$
   of cardinality $1$, omitting the apex facet $\{x\} = \{\frac{1}{2}\}$. For $d \ge 2$, $\dim\tau = d \ge 2$, so the singleton apex face $\{x\}$ has dimension $0 < d - 1$ and is a vertex rather than a facet of $\tau$.

3. **Compiling Lean counterexample**:
   In `Papers/arxiv_2410_17938/BoundaryPolytope.lean`:
   - `Convex.counterexample_facets_conv_point_facet_dim_one`
   - `Convex.exists_counterexample_facets_conv_point_facet_dim_one`

   Both prove on `EuclideanSpace ℝ (Fin 1)` with `P = euclideanBox (fun _ ↦ 0) (fun _ ↦ 1)`, `F = euclideanBoxLowerSlice (fun _ ↦ 0) (fun _ ↦ 1) 0`, and `x = WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))` that `IsPolytope P`, `F ∈ facets P`, and `x ∈ interior P` all hold, while `(facets (convexHull ℝ (insert x F))).ncard = 2`, `facets F = ∅`, and `facets (convexHull ℝ (insert x F)) ≠ insert F ((fun G ↦ convexHull ℝ (insert x G)) '' facets F)`.

4. **Sharp amended theorem and exact $d = 1$ companion**:
   In `Papers/arxiv_2410_17938/BoundaryPolytope.lean` (built on the general codimension-free theorem `Convex.facets_pyramid_of_one_le_affineDim` and `Convex.facets_pyramid_singleton` in `PaperLib/Analysis/PolyhedralBanach/FacetLinking.lean`):
   - **Sharp $d \ge 2$ theorem**: `Convex.facets_conv_point_facet_of_two_le` proves `facets (convexHull ℝ (insert x F)) = insert F ((fun G ↦ convexHull ℝ (insert x G)) '' facets F)` under `2 ≤ Module.finrank ℝ E`, `IsPolytope P`, `F ∈ facets P`, and `x ∈ interior P`.
   - **Exact $d = 1$ companion**: `Convex.facets_conv_point_facet_of_finrank_eq_one` proves `facets (convexHull ℝ (insert x F)) = {F, {x}} ∧ facets F = ∅ ∧ F ≠ {x}` when `Module.finrank ℝ E = 1`.

## Source & Attribution

- **Title**: *Polytope Division Method: A Scalable Sampling Method for Problems with High-dimensional Parameters*
- **Author(s)**: Evie Nielen, Oliver Tse, Karen Veroy
- **Copyright**: Copyright © 2024 Evie Nielen, Oliver Tse, Karen Veroy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.17938 (`arXiv:2410.17938v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Layer Architecture

This formalization verifies the complete mathematical content of `arXiv:2410.17938` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, zero `sorry`, zero custom axioms or `megatheorem`s):

### Layer 3 Reusable Prerequisites (`PaperLib.Analysis.PolyhedralBanach`)
- `PaperLib/Analysis/PolyhedralBanach/FacetLinking.lean` (`1,000` LOC; companion Section 9 `\label{sec:polyhedral-facet-linking}` in `PaperLib/Analysis/PolyhedralBanach`):
  facet families `Convex.facets`, recursive subfacets `Convex.iteratedSubfacets` and the graded $(d - k)$-face characterization `Convex.IsPolytope.mem_iteratedSubfacets_iff_isKFace`, vertex barycenters `Convex.vertexBarycenter` with relative/topological interior membership (`Convex.IsPolytope.vertexBarycenter_mem_interior`), pyramid and iterated-pyramid facet decompositions (`Convex.facets_pyramid_of_one_le_affineDim`, `Convex.facets_convexHull_range_union_of_affineDim_eq`), simplex facets (`Convex.IsSimplex.facets_eq`), proper polytope divisions `Convex.IsProperPolytopeDivision`, and the facet-linking operator `Convex.facetLinking` with stellar subdivision and local refinement closure (`Convex.IsPolytope.isProperPolytopeDivision_facetLinking`, `Convex.IsProperPolytopeDivision.refine_vertexBarycenter`).
- `PaperLib/Analysis/PolyhedralBanach/Hyperrectangle.lean` (`1,338` LOC; companion Section 10 `\label{sec:polyhedral-hyperrectangle}` in `PaperLib/Analysis/PolyhedralBanach`):
  axis-aligned closed hyperrectangles `Convex.piBox` and `Convex.euclideanBox`, lower/upper coordinate slices and coordinate faces, polytopality, extreme points, centroids, topological interiors, affine dimensions, complete coordinate face lattice, face polynomial $F_{R(l, u)}(t) = (2 + t)^{|I|}$, and exact facet (`2d`) and codimension-$k$ subface facet (`2(d - k)`) enumerations.

### Layer 4 Paper Modules (`Papers/arxiv_2410_17938/`)

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Configuration Optimization Problems (`problem: global-optimization`, `eq: strong-greedy`) | `CopGsm.lean` (`1,001` LOC) | `Optimization.configSpaceN`, `Optimization.configSpace`, `Optimization.IsGlobalCopMinimizer`, `Optimization.IsStrongGreedyUpdate`, `Optimization.IsStrongGreedySeq`, `Optimization.exists_strongGreedySeq_not_isGlobalCopMinimizer_two` |
| §2 Greedy Sampling Method & Algorithm 1 (`eq: error-estimates`, `gs`) | `CopGsm.lean` | `Optimization.IsGsmObjective`, `Optimization.maxLoss`, `Optimization.IsGsmStepChoice`, `Optimization.gsmStep`, `Optimization.gsmIter`, `Optimization.IsGsmRun`, `Optimization.IsGsmRun.length_le_card`, `Optimization.IsGsmRun.step_error_antitone`, `Optimization.maxLoss_le_sup'_add_mul_of_covering`, `Optimization.euclideanGridSamples` |
| §3 Polytope Definitions, $P$-Boundary Polytopes, Lemmas 3.11–3.13 (`def: polytope`, `lemma: facets of simplices`, `lemma: facets p-boundary polytopes`, `lemma: facets hyperrectangle`) | `BoundaryPolytope.lean` (`999` LOC) | `Convex.isFace_iff_exists_inner_eq_and_le`, `Convex.IsBoundaryPolytope`, `Convex.boundaryPolytopes`, `Convex.facets_euclideanSimplex`, `Convex.facets_boundaryPolytope`, `Convex.facets_euclideanBox_eq`, `Convex.ncard_facets_euclideanBox`, `Convex.ncard_facets_le_two_mul_of_isSimplex_or_mem_boundaryPolytopes` |
| Appendix A Lemma A.1 (`lemma: conv_x_F1 facets`) & $d = 1$ Formalization note | `BoundaryPolytope.lean` | `Convex.counterexample_facets_conv_point_facet_dim_one`, `Convex.facets_conv_point_facet_of_two_le`, `Convex.facets_conv_point_facet_of_finrank_eq_one` |
| §3 Algorithm 2, Theorem 3.10, Shape Dichotomy, Corollary 3.14 & Linear $2d$ Scaling (`eq: D selection`, `pdm`, `issue: shapes`, `thm: main theorem polytope division`) | `PolytopeDivision.lean` (`1,347` LOC) | `Optimization.IsPdmCellChoice`, `Optimization.pdmRefineDivision`, `Optimization.IsPdmDivisionSeq`, `Optimization.IsPdmRun`, `Optimization.pdmIter`, `Optimization.main_theorem_polytope_division`, `Optimization.isSimplex_of_mem_pdmDivision_euclideanBox_of_le_two`, `Optimization.pdmDivision_shapes_fin_three`, `Optimization.ncard_facets_le_two_mul_dim`, `Optimization.ncard_pdmDivision_le_linear_euclideanBox`, `Optimization.pdmOscObjective_step_error_strictly_increases` |
| §1.1 & §4.1 Reduced Basis Method (`eq: loss-reduced-basis`, `eq: parametrized variational form`, `eq: FE-equation`, `ass: affine decomposition`, `eq: reduced system`, `eq: residual`, `eq: loss-residual`) | `ReducedBasis.lean` (`1,474` LOC) | `ReducedOrder.IsVariationalSolution`, `ReducedOrder.reducedBasisSubspace`, `ReducedOrder.rbProjError`, `ReducedOrder.isGsmObjective_rbProjError`, `ReducedOrder.HasAffineDecomposition`, `ReducedOrder.reducedReconstruction`, `ReducedOrder.subspaceGalerkinApprox`, `ReducedOrder.rbResidualError`, `ReducedOrder.rbResidualError_eq_qNormSq`, `ReducedOrder.rbResidualError_eq_sInf_qNormSq`, `ReducedOrder.isGsmObjective_rbResidualError` |
| §1.2 & §4.2 Empirical Interpolation Method (`eq: loss-EIM`, `eq: affine approximation`–`eq: general rho selection`) | `EmpiricalInterpolation.lean` (`1,118` LOC) | `ReducedOrder.quadratureSnapshot`, `ReducedOrder.eimRestrictedMatrix`, `ReducedOrder.eimApprox`, `ReducedOrder.eimApprox_eq_deimProj_mulVec`, `ReducedOrder.IsEimGreedySystem`, `ReducedOrder.eimConstruct`, `ReducedOrder.IsEimGreedySystem.pivots_ne_zero_iff_linearIndependent`, `ReducedOrder.IsEimGreedySystem.det_eimRestrictedMatrix_eq_one`, `ReducedOrder.IsEimGreedySystem.span_range_basis_eq_span_snapshots`, `ReducedOrder.eimLoss` |
| §5.1 Thermal Block & §5.2 Correlated Gaussian Heat Source Benchmarks (`sec: Numerics - subsec: gaussian heat source`) | `NumericalExamples.lean` (`1,126` LOC) | `ReducedOrder.thermalBlockDomain`, `ReducedOrder.thermalBlockMatrix`, `ReducedOrder.isGsmObjective_thermalBlockResidual`, `ReducedOrder.thermalBlock_pdm_rbm_instantiation`, `ReducedOrder.thermalBlock_fourteen_sample_comparison`, `ReducedOrder.gaussianHeatDomain`, `ReducedOrder.gaussianHeatSource`, `ReducedOrder.not_rank_one_separable_gaussianHeatSource`, `ReducedOrder.gaussianHeat_eim_instantiation`, `ReducedOrder.sum_ncard_pdmDivision_lt_mul_final_euclideanBox` |
