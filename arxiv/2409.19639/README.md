# Formalization of `arXiv:2409.19639`: Zeros of Planar Ising Models via Flat SU(2) Connections

## Source & Attribution

- **Title**: *Zeros of Planar Ising Models via Flat SU(2) Connections*
- **Author(s)**: Marcin Lis
- **Copyright**: Copyright © 2025 Marcin Lis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19639 (`arXiv:2409.19639`); DOI: https://doi.org/10.1007/s00220-025-05516-x; Communications in Mathematical Physics (Rank #43)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Marcin Lis, *"Zeros of
Planar Ising Models via Flat SU(2) Connections"* (`3d.tex`,
`arXiv:2409.19639`, DOI `10.1007/s00220-025-05516-x`), proving that the Livine–Bonzom complex
Ising partition function on the dual of a finite oriented planar triangulation vanishes whenever
the `SU(2)` spinor holonomy around every primal vertex is `-1` (in particular, for every
polyhedral embedding with hemispherical simple vertex links), together with all intermediate
theorems, lemmas, concrete polyhedral witnesses, and formal counterexamples plus sharp repairs for
two repairable discrepancies in the source preprint (see `## Formalization Notes` below).

All declarations in `Papers/arxiv_2409_19639/` live strictly inside
`namespace Papers.arxiv_2409_19639` and are re-exported by `Papers/arxiv_2409_19639.lean`.

---

## Formalization Notes

Both items below are repairable statements in the compiled LaTeX source (`3d.tex`, `arXiv:2409.19639`). In each case, we formalized a concrete counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the sharp corrected statement and all downstream proofs.

### 1. Non-backtracking condition in the Kac–Ward transition matrix (`3d.tex:254–270`)

- **Source statement**: The Kac–Ward transition matrix $\Lambda_{\mathcal G}(\vec x)$ (`3d.tex:256–260`) is displayed with entries
  $$[\Lambda_{\mathcal G}(\vec x)]_{v_1v'_1,\,v_2v'_2} = \begin{cases}
    \vec x_{v'_1v_1}\,\vec x_{v_2v'_2}\,e^{\frac{i}{2}\angle(v_1v'_1,\,v_2v'_2)}
      & \text{if } v'_1 = v_2,\\
    0 & \text{otherwise,}
  \end{cases}$$
  omitting the standard non-backtracking requirement $v_1 \neq v'_2$. Theorem `\label{thm}` (`3d.tex:265–270`) then states $\det(\mathrm{Id} - \Lambda_{\mathcal G}(\vec x)) = Z_{\mathcal G}^2(x)$.
- **Counterexample**: On the straight-line planar triangle $K_3$ with unit directed edge weights $\vec x \equiv 1$ (so $x \equiv 1$ and $Z_{K_3}(1) = 2$, $Z_{K_3}^2(1) = 4$), retaining the backtracking entries ($v'_1 = v_2$ with $v_1 = v'_2$, turning angle $\pi$, phase $e^{i\pi/2} = i$) yields $\det(\mathrm{Id} - \Lambda^{\mathrm{bt}}_{K_3}(1)) = 20 \neq 4$. Formalized in `Papers.arxiv_2409_19639.exists_backtrackingKacWardMatrix_counterexample` (`Papers/arxiv_2409_19639/OctahedronExample.lean`).
- **Sharp repair**: Restoring the non-backtracking condition $v'_1 = v_2 \wedge v_1 \neq v'_2$ in `SimpleGraph.kacWardMatrix` (`PaperLib/Probability/StatisticalMechanics/KacWard/Basic.lean`) yields $\det(\mathrm{Id} - \Lambda_{\mathcal G}(\vec x)) = Z_{\mathcal G}^2(x)$ unconditionally (`SimpleGraph.det_one_sub_kacWardMatrix_eq_sq` in `PaperLib/Probability/StatisticalMechanics/KacWard/Formula.lean` and `Papers.arxiv_2409_19639.det_one_sub_kacWardMatrix_eq_evenSubgraphPartition_sq` in `Papers/arxiv_2409_19639/SubdividedDecomposition.lean`). All subsequent sections in `3d.tex` (§§2.2–2.5, e.g., `3d.tex:349`) already use the non-backtracking matrix.

### 2. Spinor-holonomy / simple-link hypothesis for general immersions in Theorem 1.1 (`3d.tex:178–186`, and `3d.tex:564–568`)

- **Source statement**: Theorem 1.1 (`\label{thm:main}`, `3d.tex:181–186`, introduced at `3d.tex:178`) states that for *any* oriented immersion $\mathbf x$ of a finite planar triangulation $G$ into $\mathbb R^3$, the dual Ising partition function with Livine–Bonzom weights vanishes: $Z_{G^*}(y(\mathbf x)) = 0$. Section 2.5 (`3d.tex:564–568`) argues that the $\mathrm{SU}(2)$ holonomy around any vertex $v$ must be $+\mathrm{Id}$ rather than $-\mathrm{Id}$ by continuously deforming the angles around $v$ to a flat configuration.
- **Mathematical cause**: For any oriented immersion, the $\mathrm{SU}(2)$ holonomy of `upsilonEdge` around the dual cycle of a primal vertex $v$ equals
  $$(-\mathrm{Id}) \cdot \operatorname{fanHolonomy}(\operatorname{vertexFan}(v)) \in \{\mathrm{Id}, -\mathrm{Id}\},$$
  proved in `Papers.arxiv_2409_19639.walkHolonomy_vertexLinkDualWalk_eq` (`Papers/arxiv_2409_19639/EulerFlatness.lean`). While every spherical vertex link forming a simple closed spherical polygon in an open hemisphere (in particular, every genuine polyhedral embedding with hemispherical simple vertex links) has $\operatorname{fanHolonomy}(v) = -\mathrm{Id}$ and therefore trivial connection holonomy $+\mathrm{Id}$, a general oriented non-folding immersion can have a self-intersecting ("bow-tie") vertex link whose regular homotopy class in $\mathrm{SO}(3)$ lifts to $\operatorname{fanHolonomy}(v) = +\mathrm{Id}$, yielding connection holonomy $-\mathrm{Id}$ around $v$. Such a vertex link cannot be deformed through non-degenerate oriented immersions to a flat configuration without passing through a degenerate triangle.
- **Counterexample**: On the combinatorial octahedron $G = K_{2,2,2}$ (with dual cube $G^* = Q_3$, Euler characteristic $2$, simple dual), twisting the equatorial cycle of vertices into a bow-tie configuration (`bowtieVertices`, `bowtieNormals` in `Papers/arxiv_2409_19639/BowtieCounterexample.lean`) produces a vertex-injective, oriented, non-folding immersion (`bowtieVertices_injective`, `isOrientedImmersion_bowtie`, `isNonFoldingImmersion_bowtie`) whose north-pole vertex fan has spinor holonomy $+\mathrm{Id}$ (`fanHolonomy_bowtie_north`), and whose Livine–Bonzom partition function is strictly nonzero ($\operatorname{Re} Z_{Q_3}(y) \ge 881/1296 > 0$, so $Z_{Q_3}(y) \neq 0$). Formalized in `Papers.arxiv_2409_19639.exists_orientedNonFoldingImmersion_evenSubgraphPartition_ne_zero` (`Papers/arxiv_2409_19639/BowtieCounterexample.lean`), with non-vacuity of the embedding hypotheses witnessed on the regular tetrahedron and regular octahedron in `TetrahedronExample.lean` and `OctahedronExample.lean`.
- **Sharp repair**: Theorem 1.1 holds under the exact spinor-holonomy condition that every vertex fan has $\mathrm{SU}(2)$ spinor holonomy $-\mathrm{Id}$, `Papers.arxiv_2409_19639.livine_bonzom_zeros_of_forall_fanHolonomy_eq_neg_one` and `Papers.arxiv_2409_19639.livine_bonzom_zeros_of_isOrientedPlanarTriangulation` (`Papers/arxiv_2409_19639/MainTheorem.lean`), and in particular for every oriented planar triangulation embedded with hemispherical simple vertex links (`IsHemisphereLinkEmbedding`), `Papers.arxiv_2409_19639.livine_bonzom_zeros_of_isHemisphereLinkEmbedding` (`Papers/arxiv_2409_19639/MainTheorem.lean`), covering all convex polyhedral embeddings (instantiated end-to-end on the regular tetrahedron and regular octahedron).

---

## Module Architecture

### Reusable Library Modules (`PaperLib/`)

| Module | Contents |
|---|---|
| `PaperLib/Probability/StatisticalMechanics/KacWard/Basic.lean` | Even subgraphs, `evenSubgraphPartition`, straight-line planar embeddings, turning angles, and the non-backtracking Kac–Ward matrix `SimpleGraph.kacWardMatrix`. |
| `PaperLib/Probability/StatisticalMechanics/KacWard/CycleSign.lean` | Turning-tangent theorem for simple straight-line cycles (`SimpleGraph.Walk.IsCycle.sum_turningAngle_eq`) and loop-sign identities. |
| `PaperLib/Probability/StatisticalMechanics/KacWard/EvenSign.lean` | Sign-cancellation bijection for Kac–Ward permutation expansions. |
| `PaperLib/Probability/StatisticalMechanics/KacWard/Formula.lean` | Kac–Ward determinant formula (`SimpleGraph.det_one_sub_kacWardMatrix_eq_sq`) and kernel criterion (`SimpleGraph.evenSubgraphPartition_eq_zero_iff_exists_kacWardMatrix_fixed`). |
| `PaperLib/Geometry/Euclidean/SpinorRotation.lean` | `SU(2)` generators `upsilonZ`, `upsilonX`, the double cover `su2ToSO3 : SU(2) → SO(3)`, and intrinsic Euler-angle frame transport (`ofFrame_mul_su2ToSO3_euler`). |
| `PaperLib/Geometry/Euclidean/SphericalFanHolonomy.lean` | Oriented dihedral angles, spherical vertex fans, `fanHolonomy`, and the self-intersecting bow-tie fan (`bowtieFan`) with spinor holonomy `+1`. |
| `PaperLib/Geometry/Euclidean/HemispherePolygonHolonomy.lean` | Gnomonic projection, `IsSimpleHemisphereFan`, and proof that every simple hemispherical spherical polygon has spinor holonomy `-1` (`fanHolonomy_eq_neg_one_of_isSimpleHemisphereFan`). |
| `PaperLib/Combinatorics/SurfaceEmbedding/PlanarTriangulationDual.lean` | Oriented planar triangulations (`IsOrientedPlanarTriangulation`), simple duals (`IsSimpleDual`), dual graphs, and vertex-link dual walks. |
| `PaperLib/Combinatorics/SurfaceEmbedding/GraphConnection.lean` | Group-valued graph connections, walk holonomy, flatness (`IsFlatConnection`), covariant sections, and the planar vertex-link flatness criterion (`isFlatConnection_of_forall_vertexLink_holonomy_eq_one`). |
| `PaperLib/Combinatorics/SurfaceEmbedding/DualRibbonTree.lean` | Dual spanning tree, contour permutation, and noncrossing port ordering on planar triangulations. |

### Paper-Specific Modules (`Papers/arxiv_2409_19639/`)

| Module | Contents |
|---|---|
| `Papers/arxiv_2409_19639.lean` | Umbrella module re-exporting all 14 submodules below. |
| `Papers/arxiv_2409_19639/Defs.lean` | Core definitions (`3d.tex` §§1, 2.5): oriented & non-folding immersions, open-triangle-disjoint and hemispherical-link embeddings, dihedral & opposite face angles, Livine–Bonzom weights (`livineBonzomWeight`), circumcenters, and framed immersions. |
| `Papers/arxiv_2409_19639/PlanarDecomposition.lean` | Face isometries (`FaceIsometryData`), port/spoke geometry, and local planar face geometry (`3d.tex` §§2.2, 2.5). |
| `Papers/arxiv_2409_19639/SubdividedDecomposition.lean` | Modified dual graph `dualDag` and `k`-subdivided graph `dualSubGraph`, `SubdividedPlanarDecomposition`, partition-function invariance (`evenSubgraphPartition_dualSubGraph`), Kac–Ward determinant identity (`det_one_sub_kacWardMatrix_eq_evenSubgraphPartition_sq`), and winding angle `alphaAngle` (`3d.tex` §§2.1–2.2). |
| `Papers/arxiv_2409_19639/RibbonTreeEmbedding.lean` | Box-and-arch straight-line planar embedding of a dual spanning tree and noncrossing co-tree arches (`TreeBoxLayout`). |
| `Papers/arxiv_2409_19639/AlignedFaceIsometry.lean` | Aligned `SO(3)` face isometries (`alignedFaceIsometry`) and outward spoke directions (`outDir`) for `TreeBoxLayout` (`3d.tex` §§2.2, 2.4). |
| `Papers/arxiv_2409_19639/PlanarDecompositionExistence.lean` | Existence of a `k`-subdivided planar decomposition (`exists_subdividedPlanarDecomposition_k3`, `exists_subdividedPlanarDecomposition`, `3d.tex` §2.2). |
| `Papers/arxiv_2409_19639/KacWardBlocks.lean` | Subdivided Kac–Ward matrix `subdividedLambda`, involution `subdividedFlipJ`, twisted matrix `subdividedLambdaTilde`, and local block decomposition (`3d.tex` §2.3). |
| `Papers/arxiv_2409_19639/SpectralRigidity.lean` | Orthonormal face basis `phiPlus`, `phiMinus`, `phiZero` and Lemma 2.2 (`3d.tex` `lem:spectral`): action of `subdividedLambdaTilde` and contraction/rigidity showing every `1`-eigenvector lies in `span {phiPlus, phiMinus}`. |
| `Papers/arxiv_2409_19639/SpectralConnection.lean` | Edge transport matrix `upsilonEdge : SU(2)`, covariant spinor sections, and exact isomorphism `kerOneSubLambdaEquivSpinorOfFlat : ker(1 - Λ) ≃ₗ[ℂ] (Fin 2 → ℂ)` for any flat connection (`3d.tex` §2.3 & Remark on `dim ker = 2`). |
| `Papers/arxiv_2409_19639/EulerFlatness.lean` | 3D frame transport (`frame_transport_upsilonEdge`), closed-loop `SU(2)` holonomy in `{1, -1}`, exact vertex-link holonomy `(-1) * fanHolonomy` (`walkHolonomy_vertexLinkDualWalk_eq`), flatness (`isFlatConnection_upsilonEdge_of_forall_fanHolonomy_eq_neg_one`), and `finrank ℂ (ker (1 - Λ)) = 2` (`3d.tex` §§2.4–2.5). |
| `Papers/arxiv_2409_19639/TetrahedronExample.lean` | Regular tetrahedron (`K₄`) witness, `IsHemisphereLinkEmbedding` verification, and direct partition-function computation (`evenSubgraphPartition_tetrahedron`). |
| `Papers/arxiv_2409_19639/OctahedronExample.lean` | Regular octahedron (dual cube `Q₃`) witness, `IsHemisphereLinkEmbedding` verification, direct partition-function computation, and backtracking Kac–Ward counterexample (`exists_backtrackingKacWardMatrix_counterexample`). |
| `Papers/arxiv_2409_19639/BowtieCounterexample.lean` | Bow-tie octahedron immersion and counterexample to the unpatched immersion statement (`exists_orientedNonFoldingImmersion_evenSubgraphPartition_ne_zero`). |
| `Papers/arxiv_2409_19639/MainTheorem.lean` | Main Theorem 1.1 (`3d.tex` `thm:main`): sharp spinor-holonomy form (`livine_bonzom_zeros_of_forall_fanHolonomy_eq_neg_one`), `IsOrientedPlanarTriangulation` form, hemispherical simple-link embedding form (`livine_bonzom_zeros_of_isHemisphereLinkEmbedding`), and end-to-end tetrahedron & octahedron instantiations. |

---

## Correspondence with `3d.tex`

| Paper Reference (`3d.tex`) | Formal Declaration | Module | Status |
|---|---|---|---|
| §1 (lines 134–176): Oriented immersion, embedding, Livine–Bonzom weights | `IsOrientedImmersion`, `IsNonFoldingImmersion`, `IsOpenTriangleDisjointEmbedding`, `IsHemisphereLinkEmbedding`, `livineBonzomWeight` | `Defs.lean` | Proved |
| Theorem 1.1 (`thm:main`, lines 181–186): Livine–Bonzom zeros (sharp repair; see `## Formalization Notes` #2) | `livine_bonzom_zeros_of_forall_fanHolonomy_eq_neg_one`, `livine_bonzom_zeros_of_isOrientedPlanarTriangulation`, `livine_bonzom_zeros_of_isHemisphereLinkEmbedding` | `MainTheorem.lean` | Proved (sharp repair) |
| §1 (lines 149–150, 180): Tetrahedron & octahedron examples | `evenSubgraphPartition_tetrahedron`, `evenSubgraphPartition_octahedron`, `evenSubgraphPartition_tetrahedron_eq_zero_via_main`, `evenSubgraphPartition_octahedron_eq_zero_via_main` | `TetrahedronExample.lean`, `OctahedronExample.lean`, `MainTheorem.lean` | Proved |
| §2.1 Theorem (`thm`, lines 254–272): Kac–Ward formula (sharp repair; see `## Formalization Notes` #1) | `SimpleGraph.det_one_sub_kacWardMatrix_eq_sq`, `SimpleGraph.evenSubgraphPartition_eq_zero_iff_exists_kacWardMatrix_fixed`, `det_one_sub_kacWardMatrix_eq_evenSubgraphPartition_sq` | `PaperLib/.../KacWard/Formula.lean`, `SubdividedDecomposition.lean` | Proved (sharp repair) |
| §2.2 (lines 275–338): Modified graph $G^\dagger$, planar decomposition & existence | `dualDag`, `dualSubGraph`, `evenSubgraphPartition_dualSubGraph`, `SubdividedPlanarDecomposition`, `exists_subdividedPlanarDecomposition_k3`, `exists_subdividedPlanarDecomposition` | `SubdividedDecomposition.lean`, `PlanarDecompositionExistence.lean` | Proved |
| §2.3 Lemma (`lem:spectral`, lines 355–410): Spectral rigidity of $\tilde\Lambda$ | `subdividedLambdaTilde_mulVec_phiPlus`, `subdividedLambdaTilde_mulVec_phiMinus`, `subdividedLambdaTilde_mulVec_phiZero`, `coeff_phiZero_eq_zero_of_mem_ker`, `face_spoke_eq_of_mem_ker` | `SpectralRigidity.lean` | Proved |
| §2.3 (lines 411–440) & §2.5 Remark (lines 570–575): `SU(2)` connection & `dim ker(1 - Λ) = 2` | `upsilonEdge`, `isGraphConnection_upsilonEdge`, `kerOneSubLambdaEquivCovariantSections`, `kerOneSubLambdaEquivSpinorOfFlat`, `finrank_ker_one_sub_subdividedLambda_eq_two` | `SpectralConnection.lean`, `EulerFlatness.lean` | Proved |
| §2.4 (lines 441–503): Euler angles & `SU(2) → SO(3)` double cover | `EuclideanGeometry.upsilonZ`, `EuclideanGeometry.upsilonX`, `EuclideanGeometry.su2ToSO3`, `EuclideanGeometry.ofFrame_mul_su2ToSO3_euler` | `PaperLib/.../Euclidean/SpinorRotation.lean` | Proved |
| §2.5 (lines 504–569): Framed immersions, 3D frame transport, vertex-link holonomy & flatness | `IsFramedImmersion`, `frame_transport_upsilonEdge`, `su2ToSO3_walkHolonomy_closed_eq_one`, `walkHolonomy_closed_eq_one_or_neg_one`, `walkHolonomy_vertexLinkDualWalk_eq`, `isFlatConnection_upsilonEdge_of_forall_fanHolonomy_eq_neg_one` | `Defs.lean`, `EulerFlatness.lean` | Proved |
| Counterexample to backtracking Kac–Ward display (`3d.tex` lines 254–270) | `exists_backtrackingKacWardMatrix_counterexample` | `OctahedronExample.lean` | Proved |
| Counterexample to unpatched immersion Theorem 1.1 (`3d.tex` lines 178–186, 564–568) | `exists_orientedNonFoldingImmersion_evenSubgraphPartition_ne_zero` | `BowtieCounterexample.lean` | Proved |
