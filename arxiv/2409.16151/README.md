# Operator-Difference Approximations on Two-Dimensional Merged Voronoi–Delaunay Grids (`arXiv:2409.16151`)

Lean 4 formalization of Petr N. Vabishchevich, *Operator-difference approximations on two-dimensional merged Voronoi-Delaunay grids*, `arXiv:2409.16151` (`math.NA`, 2024-09-24).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified during the Lean 4 formalization of Petr N. Vabishchevich, *Operator-difference approximations on two-dimensional merged Voronoi-Delaunay grids*, `arXiv:2409.16151` (`math.NA`, 2024-09-24; staged source `mvd-2d.tex`).

### 1. Factor-of-2 Control-Volume Normalization in $\mathrm{div}_h$ and $\mathrm{rot2\mathbf{D}}_h$ (Eqs. (6), (7), (14), `mvd-2d.tex:275, 282, 354`)

* **Source statement**:
  * In Section 2 (`mvd-2d.tex:193`), the merged grid weight is defined by $S(\mathbf{x}) = \frac{1}{2} S^D(\mathbf{x})$ for $\mathbf{x} \in \omega^D$ and $S(\mathbf{x}) = \frac{1}{2} S^V(\mathbf{x})$ for $\mathbf{x} \in \omega^V$, so that $\sum_{\mathbf{x} \in \omega} S(\mathbf{x}) = \mathrm{meas}(\Omega)$ (`mvd-2d.tex:194`) and the $H(\omega)$ inner product is $(y, w) = \sum_{\mathbf{x} \in \omega} y(\mathbf{x}) w(\mathbf{x}) S(\mathbf{x})$ (`mvd-2d.tex:196`).
  * In Section 3, Eqs. (6)–(7) (`mvd-2d.tex:275, 282`) and Eq. (14) (`mvd-2d.tex:354`) approximate the boundary flux and circulation over $\partial \Omega_j^V$ (around a control volume $\Omega_j^V$ of area $S^V(\mathbf{x}_j^V)$) by dividing by $S(\mathbf{x}_j^V) = \frac{1}{2} S^V(\mathbf{x}_j^V)$ rather than $S^V(\mathbf{x}_j^V)$, and likewise divide by $S(\mathbf{x}_i^D) = \frac{1}{2} S^D(\mathbf{x}_i^D)$ at Delaunay nodes (`mvd-2d.tex:290–291`).
  * Section 4 (`mvd-2d.tex:390, 451`) then relies on the exact discrete summation-by-parts identities $(\mathrm{grad}_h y, \mathbf{v})_* + (y, \mathrm{div}_h \mathbf{v}) = 0$ and $(\mathrm{rot2D}_h y, \mathbf{v})_* - (y, \mathrm{rot2\mathbf{D}}_h \mathbf{v}) = 0$ to prove self-adjointness ($A = A^*$) of the discrete boundary-value operators.
* **Note**:
  Because the $H(\omega)$ inner product already weights each node $\mathbf{x} \in \omega$ by $S(\mathbf{x}) = \frac{1}{2} S_{\mathrm{cv}}(\mathbf{x})$, dividing the boundary integral around $\partial\Omega_{\mathrm{cv}}(\mathbf{x})$ by $S(\mathbf{x}) = \frac{1}{2} S_{\mathrm{cv}}(\mathbf{x})$ instead of the physical control-volume area $S_{\mathrm{cv}}(\mathbf{x}) \in \{S^D(\mathbf{x}_i^D), S^V(\mathbf{x}_j^V)\}$ introduces an extraneous factor of $2$:
  $$\mathrm{div}_h^{\mathrm{raw}} \mathbf{v} = 2\,\mathrm{div}_h \mathbf{v}, \qquad (\mathrm{grad}_h y, \mathbf{v})_* + \frac{1}{2}(y, \mathrm{div}_h^{\mathrm{raw}} \mathbf{v}) = 0.$$
  In particular, $(\mathrm{grad}_h y, \mathbf{v})_* + (y, \mathrm{div}_h^{\mathrm{raw}} \mathbf{v}) \neq 0$ whenever $\mathrm{grad}_h y \neq 0$ and $\mathbf{v} = \mathrm{grad}_h y$.
* **Formalized resolution**:
  * In [`Papers/arxiv_2409_16151/Operators.lean`](Papers/arxiv_2409_16151/Operators.lean), we define both the physically normalized operators `divH` and `rot2DHVec` (dividing by `G.controlArea x` $\in \{S^D, S^V\}$) and the literal $1/S$-normalized variant `divHRaw`, proving:
    * `divHRaw_eq_two_mul_divH`: $\mathrm{div}_h^{\mathrm{raw}} \mathbf{v} = 2 \cdot \mathrm{div}_h \mathbf{v}$,
    * `inner_gradH_add_inner_divH`: $(\mathrm{grad}_h y, \mathbf{v})_* + (y, \mathrm{div}_h \mathbf{v}) = 0$ for $y \in H_0(\omega)$,
    * `inner_gradH_add_half_inner_divHRaw`: $(\mathrm{grad}_h y, \mathbf{v})_* + \frac{1}{2}(y, \mathrm{div}_h^{\mathrm{raw}} \mathbf{v}) = 0$ for $y \in H_0(\omega)$,
    * `inner_rot2DH_sub_inner_rot2DHVec`: $(\mathrm{rot2D}_h y, \mathbf{v})_* - (y, \mathrm{rot2\mathbf{D}}_h \mathbf{v}) = 0$ for $y \in H_0(\omega)$.
  * In [`Papers/arxiv_2409_16151/HexagonGrid.lean`](Papers/arxiv_2409_16151/HexagonGrid.lean), `hexagonMVDGrid_divHRaw_counterexample` constructs explicit $y \in H_0(\omega)$ and $\mathbf{v} \in \mathbf{H}(\omega^*)$ on `hexagonMVDGrid` for which $(\mathrm{grad}_h y, \mathbf{v})_* + (y, \mathrm{div}_h^{\mathrm{raw}} \mathbf{v}) \neq 0$.

### 2. Stray Out-of-Plane Basis Vector $\mathbf{e}^{(3)}$ in Eq. (10) (`mvd-2d.tex:324`)

* **Source statement**:
  Eq. (10) (`mvd-2d.tex:324`) writes $\mathbf{v}(\mathbf{x}^*) = \mathrm{rot2D}_h y(\mathbf{x})\,\mathbf{e}^{(3)}$, immediately followed at `mvd-2d.tex:328` by $\mathrm{rot2D}_h : H(\omega) \to \mathbf{H}(\omega^*)$ and in Eq. (11) (`mvd-2d.tex:332–333`) by the two-component in-plane formula
  $$(\mathrm{rot2D}_h y)(\mathbf{x}_m^*) = \left\{ \frac{y(\mathbf{x}_{i^+}^D) - y(\mathbf{x}_{i^-}^D)}{|\mathbf{x}_{i^+}^D - \mathbf{x}_{i^-}^D|},\; -\frac{y(\mathbf{x}_{j^+}^V) - y(\mathbf{x}_{j^-}^V)}{|\mathbf{x}_{j^+}^V - \mathbf{x}_{j^-}^V|} \right\}.$$
* **Note**:
  As defined in Eq. (9) (`mvd-2d.tex:317`), $\mathrm{rot2D}(w) = \frac{\partial w}{\partial x_2}\mathbf{e}^{(1)} - \frac{\partial w}{\partial x_1}\mathbf{e}^{(2)}$ takes values in the in-plane two-component space spanned by $\{\mathbf{e}^{(1)}, \mathbf{e}^{(2)}\}$, whereas the input scalar $u$ came from $\mathbf{u}^\perp = u\,\mathbf{e}^{(3)}$ (`mvd-2d.tex:301, 321`). The trailing factor $\mathbf{e}^{(3)}$ on the right-hand side of Eq. (10) is a typographical slip.
* **Formalized resolution**:
  `MergedVoronoiDelaunayGrid.rot2DH : ScalarGridFun →ₗ[ℝ] VecGridFun` in [`Papers/arxiv_2409_16151/Operators.lean`](Papers/arxiv_2409_16151/Operators.lean) outputs the two-component in-plane vector matching Eq. (9) and Eq. (11).

### 3. Control-Volume Symbol $\Omega_m$ for $\Omega_j^V$ in Eq. (13) (`mvd-2d.tex:345`)

* **Source statement**:
  At `mvd-2d.tex:345`, the text introducing Stokes' theorem (Eq. (13)) writes "For example, for the control volume $\Omega_m$ (see Fig. 5)" and then writes Eq. (14) (`mvd-2d.tex:354`) for $(\mathrm{rot2\mathbf{D}}_h \mathbf{v})(\mathbf{x}_j^V)$.
* **Note**:
  Throughout Sections 2–3 (`mvd-2d.tex:182, 200, 245`), $\Omega_m$ denotes an MVD cell centered at $\mathbf{x}_m^* \in \omega^*$, whereas Fig. 5 and Eq. (5) (`mvd-2d.tex:259, 269`) denote the control volume around the Voronoi vertex $\mathbf{x}_j^V \in \omega^V$ by $\Omega_j^V$.
* **Formalized resolution**:
  `MergedVoronoiDelaunayGrid.rot2DHVec` in [`Papers/arxiv_2409_16151/Operators.lean`](Papers/arxiv_2409_16151/Operators.lean) integrates tangential circulations around the control volumes $\Omega_i^D$ ($i \in \omega^D$) and $\Omega_j^V$ ($j \in \omega^V$), matching Eq. (14) and `rot2DHVec_inr_of_three_faces`.

### 4. Omitted Figure Files `1`–`5` in the arXiv Source Package

* **Source statement**:
  `mvd-2d.tex` includes five `\includegraphics{1}`–`\includegraphics{5}` commands (`mvd-2d.tex:128, 148, 179, 230, 264`).
* **Note**:
  The staged arXiv source archive contains only `mvd-2d.tex`, `svproc.cls`, `spmpsci.bst`, and `SOURCE_LICENSE.txt`; the five external graphics files are not present in the archive.
* **Formalized resolution**:
  All geometric definitions (orthodiagonal cells $\Omega_m$, local orthonormal frame $\{\mathbf{e}_m^{(1)}, \mathbf{e}_m^{(2)}\}$, boundary normal/tangential orientations, and three-face Voronoi control volumes) are completely and unambiguously determined by the text and equations of Sections 2–3 (`mvd-2d.tex:67–360`).

## Source & Attribution

* **Title**: *Operator-difference approximations on two-dimensional merged Voronoi-Delaunay grids*
* **Author**: Petr N. Vabishchevich
* **Copyright**: Copyright (c) 2024 Petr N. Vabishchevich
* **Identifier**: `arXiv:2409.16151` (`math.NA`, 2024-09-24; staged source `mvd-2d.tex`)
* **URL**: https://arxiv.org/abs/2409.16151
* **Source License**: CC BY 4.0 (`http://creativecommons.org/licenses/by/4.0/`)
* **Notice**: Adapted (AI-generated Lean 4 formalization) from the source paper above under CC BY 4.0, provided without warranties. No endorsement by the original author is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2409_16151` and are proved unconditionally from `Mathlib` under standard Lean axioms.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2409_16151/Grid.lean`](Papers/arxiv_2409_16151/Grid.lean) | Section 2 | `MergedVoronoiDelaunayGrid`, `Node`, `pos`, `isBoundary`, `controlArea`, `weight`, `sum_weight_eq_measOmega`, `sum_areaStar_eq_measOmega`, `innerD`, `innerV`, `innerOmega`, `innerStarScalar`, `innerStarVec`, `ScalarGridFun`, `VecGridFun` |
| [`Papers/arxiv_2409_16151/Operators.lean`](Papers/arxiv_2409_16151/Operators.lean) | Section 3 | `gradH`, `trapezoidalBoundaryGrad_eq_gradH`, `divH`, `divHRaw`, `divHRaw_eq_two_mul_divH`, `divH_inr_of_three_faces`, `rot2DH`, `rot2DH_eq_neg_rot90_gradH`, `rot2DHVec`, `rot2DHVec_inr_of_three_faces`, `inner_gradH_add_inner_divH`, `inner_gradH_add_half_inner_divHRaw`, `inner_rot2DH_sub_inner_rot2DHVec` |
| [`Papers/arxiv_2409_16151/BoundaryValueProblems.lean`](Papers/arxiv_2409_16151/BoundaryValueProblems.lean) | Section 4 | `H0Omega`, `HnStar`, `HtauStar`, `ellipticDirichletOp`, `gradDivNormalOp`, `rotRotScalarOp`, `rotRotVecOp`, `isSymmetric_*Op`, `*_coercive`, `*_posDef`, `*_bijective` |
| [`Papers/arxiv_2409_16151/HexagonGrid.lean`](Papers/arxiv_2409_16151/HexagonGrid.lean) | Non-vacuity & Formalization notes | `hexagonDomain`, `hexagonMVDGrid`, `hexagonMVDGrid_nontrivial_spaces`, `hexagonMVDGrid_divHRaw_counterexample` |
| [`Papers/arxiv_2409_16151.lean`](Papers/arxiv_2409_16151/) | Root export | Re-exports all four modules above |

## Summary of Formalized Results

1. **MVD Grid & Weighted Hilbert Spaces (Section 2)**:
   * Models a 2D Merged Voronoi–Delaunay (MVD) grid $\omega = \omega^D \sqcup \omega^V$ and cell-center dual grid $\omega^*$ on a bounded convex planar domain $\Omega \subset \mathbb{R}^2$, partitioned into orthodiagonal quadrilateral/triangle cells $\Omega_m$ with positive local frame orientation and control volumes $S^D, S^V, S^*$.
   * Establishes measure conservation $\sum_{x \in \omega} S(x) = \mathrm{meas}(\Omega)$ for the half-control-volume weight $S(x) = \frac{1}{2} S_{\mathrm{cv}}(x)$ (`sum_weight_eq_measOmega`) and endows $H(\omega)$ and $\mathbf{H}(\omega^*)$ with finite-dimensional real `InnerProductSpace` structures (`ScalarGridFun`, `VecGridFun`).
2. **Discrete Vector Analysis Operators & Summation by Parts (Section 3)**:
   * Defines $\mathrm{grad}_h : H(\omega) \to \mathbf{H}(\omega^*)$ (Eq. (2)) and proves equivalence with the trapezoidal boundary quadrature formula over $\partial\Omega_m$ (Eq. (4), `trapezoidalBoundaryGrad_eq_gradH`).
   * Defines $\mathrm{div}_h : \mathbf{H}(\omega^*) \to H(\omega)$ (Eqs. (6)–(7)) and $\mathrm{rot2D}_h, \mathrm{rot2\mathbf{D}}_h$ (Eqs. (11), (14)), proving the $90^\circ$ rotation dualities (`rot2DH_eq_neg_rot90_gradH`, `rot2DHVec_eq_divH_negRot90Vec`), the three-face Voronoi-node formulas (`divH_inr_of_three_faces`, `rot2DHVec_inr_of_three_faces`), and the discrete adjointness identities:
     * $(\mathrm{grad}_h y, \mathbf{v})_* + (y, \mathrm{div}_h \mathbf{v}) = 0$ for $y \in H_0(\omega)$ (`inner_gradH_add_inner_divH`),
     * $(\mathrm{rot2D}_h y, \mathbf{v})_* - (y, \mathrm{rot2\mathbf{D}}_h \mathbf{v}) = 0$ for $y \in H_0(\omega)$ (`inner_rot2DH_sub_inner_rot2DHVec`).
3. **Operator-Difference Boundary Value Problems (Section 4)**:
   * Formalizes the boundary-constrained subspaces $H_0(\omega)$, $\mathbf{H}_n(\omega^*)$, and $\mathbf{H}_\tau(\omega^*)$ together with the four discrete operators:
     * Scalar elliptic Dirichlet operator $A = -\mathrm{div}_h(k\,\mathrm{grad}_h) + c$ on $H_0(\omega)$ (Eqs. (15)–(19)),
     * Vector grad-div operator $A = -\mathrm{grad}_h(k\,\mathrm{div}_h) + c$ on $\mathbf{H}_n(\omega^*)$ (Eqs. (20)–(22)),
     * Scalar rot-rot operator $A = \mathrm{rot2\mathbf{D}}_h(k\,\mathrm{rot2D}_h) + c$ on $H_0(\omega)$ (Eqs. (25)–(26)),
     * Vector rot-rot operator $A = \mathrm{rot2D}_h(k\,\mathrm{rot2\mathbf{D}}_h) + c$ on $\mathbf{H}_\tau(\omega^*)$ (Eq. (27)).
   * Proves for all four operators that when $k \ge 0$ and $c(x) \ge c_0 > 0$, each operator is symmetric (`LinearMap.IsSymmetric`, $A = A^*$), coercive (`c₀ * ‖y‖^2 ≤ ⟪A y, y⟫`), strictly positive definite ($A > 0$), and a linear bijection (`Function.Bijective`).
4. **Non-Vacuity & Counterexample (`HexagonGrid.lean`)**:
   * Constructs an explicit rational-coordinate hexagonal 2D MVD grid `hexagonMVDGrid` on $\Omega \subset \mathbb{R}^2$ (`Fin 7` Delaunay nodes, `Fin 12` Voronoi nodes, `Fin 12` MVD cells of total area $36$), proving joint satisfiability of all grid axioms, non-triviality of $H_0(\omega), \mathbf{H}_n(\omega^*), \mathbf{H}_\tau(\omega^*)$, and a concrete counterexample to the unnormalized $1/S$ divergence identity (see `## Formalization Notes`).
