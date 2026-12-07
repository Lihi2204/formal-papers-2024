# An Extension of the Box Method Discrete Fracture Model (Box-DFM) to Include Low-Permeable Barriers with Minimal Additional Degrees of Freedom

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, broken finite element spaces, vertex-centered box
schemes, and stiffness-matrix analysis from Ziyao Xu and Dennis Gläser (`arXiv:2404.18338v1`).

## Source & Attribution

- **Title**: *An extension of the box method discrete fracture model (Box-DFM) to include low-permeable barriers with minimal additional degrees of freedom*
- **Author(s)**: Ziyao Xu, Dennis Gläser
- **Copyright**: Copyright © 2024 Ziyao Xu, Dennis Gläser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18338 (`arXiv:2404.18338v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2404_18338` and the companion `PaperLib` module
`PaperLib.NumericalAnalysis.FiniteVolume.BarycentricBox` are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero
assumed conjectures.

### Formalized Content

1. **Continuous Darcy & Hybrid-Dimensional Interface Models (Section 2 & Example 1)**:
   - Equi-dimensional Darcy flow `-\nabla \cdot (\mathbf{K}\nabla p) = q` (Eq. (2.1))
     with Dirichlet and Neumann boundary conditions (Eq. (2.2)).
   - Hybrid-dimensional porous-matrix PDE (Eq. (2.3)), high-permeable fracture
     pressure-continuity and tangential Poiseuille/Darcy conservation (Eq. (2.4)),
     and low-permeable barrier normal-flux continuity and linear pressure-jump law
     `-\mathbf{K}_m^- \nabla p^- \cdot \mathbf{n}^- = \mathbf{K}_m^+ \nabla p^+ \cdot \mathbf{n}^+ = -k_b (p^+ - p^-) / a`
     (Eq. (2.5)).
   - Exact verification of the analytical manufactured solution in Example 1 (Eq. (4.1))
     on `\Omega^\pm` across `\gamma = \{1/2\} \times [0, 1]`, including strictly positive pressure
     jump `\cos(1/2)\sin(y) > 0` for `y \in (0, 1)`.

2. **2D Simplicial Dual Boxes & Broken `P¹`-Lagrange Space (Section 3.2)**:
   - Following Section 3 (which formulates the discrete method in two dimensions on conforming
     triangular meshes), barycentric dual-box segments connecting edge midpoints to triangle
     centroids and exact divergence/flux identities (`PaperLib.NumericalAnalysis.FiniteVolume.BarycentricBox`).
   - Symmetric interior barrier facet sets `IsBarrierSet`, extended dual-box degrees of freedom
     `ExtendedNode` constructed as connected components of mesh corners across non-barrier edges
      sharing a primal vertex, and the canonical linear equivalence `brokenP1Equiv` onto
     `\overline{V}_h = \{ v \in C(\Omega \setminus \Gamma) : v|_T \in P^1(T) \}` (Eq. (3.4)).
   - Exact reduction of `\overline{V}_h` to the conforming `P¹`-Lagrange space `V_h` when
     `\Gamma = \emptyset` (Eq. (3.1)), and proof that interior barrier-tip vertices
     carry a single undivided degree of freedom.

3. **Extended Box-DFM Schemes, Galerkin Equivalence & Mass Conservation (Sections 3.1–3.2 & Lemma A.1)**:
   - Equality between dual-box bulk boundary fluxes and the `P¹` Galerkin bilinear form (Lemma A.1,
     Eq. (A.1)), exact equivalence between fracture midpoint fluxes and 1D tangential `P¹`
     stiffness (Remark 3.2), and exact half-edge quadrature of barrier jump fluxes.
   - Discrete balance equations (3.2), (3.3), (3.5), and (3.6), reduction of Eqs. (3.5) and (3.6)
     when `\Gamma = \emptyset` or at undivided boxes, and global flux conservation across all
     extended boxes.

4. **Stiffness-Matrix Symmetry & Positive Definiteness (Appendix A & Remark 3.3)**:
   - Explicit off-diagonal barrier stiffness entries (`-3/4`, `+1/8`, `-1/8` in Cases 1–3 of
     Theorem A.1), sum-of-squares factorization
     `\frac{1}{8} \sum_{e \in \mathcal{E}^\Gamma} \int_e \frac{k_b}{a} (2[\![v]\!]_a^2 + 2[\![v]\!]_b^2 + ([\![v]\!]_a + [\![v]\!]_b)^2)\,ds`,
     symmetry, and positive semidefiniteness of `boxBStiffness` and `boxFBStiffness`.
   - Kernel characterization and strict symmetric positive definiteness (`Matrix.PosDef`) of the
     Dirichlet-reduced stiffness matrix both for constant SPD `\mathbf{K}_m` and `k_b / a > 0`
     (Theorem A.1) and under the relaxed cellwise/edgewise piecewise-constant hypotheses of
     Appendix A assuming `\Omega \setminus \Gamma_{\text{imp}}` is connected (no region enclosed by
     impermeable barriers), plus the penetrating vs. barrier-cut intersection regimes (Remark 3.3).

5. **Concrete Intended-Domain Witnesses & Sharpness (Section 4 & Appendix A)**:
   - Instantiations on `uniformTriMesh` over `(0, 1)^2` for a full vertical barrier (Example 1
     geometry), an interior barrier tip `(1/2, 1/2)` (Example 2(a) geometry), and a closed loop of
     impermeable (`k_b / a = 0`) barriers enclosing `[1/3, 2/3]^2` proving sharpness of the
     non-enclosure condition (`¬ Matrix.PosDef`).

### Scope Boundary

Section 3 and Appendix A of `arXiv:2404.18338v1` formulate and prove the discrete Box-DFM scheme and
its stiffness-matrix properties in two dimensions on conforming triangular grids (noting prose
extensions to 3D or quadrilateral grids). Accordingly, the discrete function-space, control-volume,
and stiffness-matrix formalization is carried out in 2D on `FiniteElement.IsConformingMesh` over
`EuclideanSpace ℝ (Fin 2)`. Empirical numerical error tables and DuMux contour/slice comparisons in
Examples 1–7 (including the 3D tetrahedral benchmark in Example 6) are computational experiments
rather than mathematical theorems and are not formalized.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Dual-box barycentric calculus (Section 3.1, Hackbusch identity) | `PaperLib/NumericalAnalysis/FiniteVolume/BarycentricBox.lean` | `dualBoxCellFluxField`, `setIntegral_permeability_affineGrad_eq_neg_dualBoxCellFlux`, `halfEdgeIntegralLeft_eq`, `halfEdgeIntegralRight_eq` |
| Section 2 (Eqs. (2.1)–(2.5)) & Example 1 (Eq. (4.1)) | `Papers/arxiv_2404_18338/Model.lean` | `SatisfiesEquiDimDarcy`, `SatisfiesDarcyBC`, `SatisfiesHybridMatrixPDE`, `SatisfiesFractureInterface`, `SatisfiesBarrierInterface`, `example1_satisfies_hybridMatrixPDE`, `example1_satisfies_barrierInterface`, `example1_pressure_jump_pos` |
| Section 3.2 extended dual-box DoFs & tip structure | `Papers/arxiv_2404_18338/ExtendedNodes.lean` | `IsBarrierSet`, `barrierUnion`, `DirectNonBarrierAdj`, `ExtendedNode`, `cornerNode`, `cellAffine`, `cellGrad`, `lagrangeBasisVec` |
| Section 3.2 & Appendix A barrier traces and jumps | `Papers/arxiv_2404_18338/BarrierJumps.lean` | `insideStartNode`, `outsideStartNode`, `jumpStart`, `jumpEnd`, `cellAffine_partner_sub_edgeParam`, `jumpBilin_interiorPartner`, `jumpQuad_eq_sum_squares` |
| Section 3.2 broken `P¹` space (Eq. (3.4)) & connectivity | `Papers/arxiv_2404_18338/BrokenSpace.lean` | `brokenP1Submodule`, `brokenP1Equiv`, `lagrangeBasisFun`, `brokenP1Submodule_empty_piecewise_polyFun`, `meshNonBarrier_connected_of_isPreconnected` |
| Sections 3.1–3.2 (Eqs. (3.2)–(3.3), (3.5)–(3.6)) & Lemma A.1 (Eq. (A.1)) | `Papers/arxiv_2404_18338/BoxScheme.lean` | `bulkBoxFlux_brokenP1_eq_bulkFEMForm`, `fractureBoxFlux_eq_fractureFEMForm`, `barrierBoxFlux_eq_barrierBilinForm`, `SatisfiesBox0`, `SatisfiesBoxF`, `SatisfiesBoxB`, `SatisfiesBoxFB`, `satisfiesBoxB_empty_iff_satisfiesBox0`, `boxB_eq_box0_at_undivided`, `global_conservation_boxFB` |
| Appendix A (Theorem A.1) & Remark 3.3 | `Papers/arxiv_2404_18338/StiffnessSPD.lean` | `boxBStiffness`, `boxFBStiffness`, `reducedStiffness`, `barrierStiffness_sameVertex`, `barrierStiffness_sameSide_edge`, `barrierStiffness_oppositeSide_edge`, `boxBStiffness_posSemidef`, `boxBStiffness_reduced_posDef`, `boxBStiffness_reduced_posDef_piecewise`, `boxFBStiffness_reduced_posDef_piecewise`, `boxFBStiffness_penetration_quad_pos` |
| Section 4 geometries & Appendix A sharpness witnesses | `Papers/arxiv_2404_18338/Witnesses.lean` | `witnessFullBarrier_discontinuous`, `witnessFullBarrier_reduced_posDef`, `witnessTipBarrier_tip_undivided`, `witnessTipBarrier_tip_eq_box0`, `witnessTipBarrier_reduced_posDef`, `enclosedImpermeableBarrier_not_posDef` |
