# Almost Bijective Parametrization of $3 \times 3$ Copositive Matrices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hoon Hong** and **Ezra Nance**, *Almost Bijective Parametrization of $3 \times 3$ Copositive Matrices* (`arXiv:2401.06023v2`, 2024-01-11).

## Formalization Notes

Source paper: Hoon Hong and Ezra Nance, *Almost Bijective Parametrization of $3 \times 3$ Copositive Matrices*, `arXiv:2401.06023v2` (2024-01-11), `paper.tex`.

### 1. Affine Slice vs. Cone Terminology for $\widehat{\mathcal{CF}}_3$ (`paper.tex:131`)

- **Location**: Section 2 (*Visualizing $\mathcal{CF}_3$*), `paper.tex:131`, immediately following Definition 4 (`paper.tex:119-130`).
- **Source statement**: After defining $\widehat{\mathcal{CF}}_3 = \{A \in \mathcal{CF}_3 : A_{11} = A_{22} = A_{33} = 1\}$, `paper.tex:131` writes: *"Note that $\widehat{\mathcal{CF}}_3$ is a 3-dimensional, closed, convex cone."*
- **Note**: $\widehat{\mathcal{CF}}_3$ is a $3$-dimensional closed convex *affine slice* of the cone $\mathcal{CF}_3$ (and, as noted on `paper.tex:143`, is bounded by the translated orthant cone $\{a_{ij} \ge -1\}$), rather than a cone itself. In matrix space `Matrix (Fin 3) (Fin 3) ℝ`, $I_3 \in \widehat{\mathcal{CF}}_3$ whereas $0 \notin \widehat{\mathcal{CF}}_3$ and $2 I_3 \notin \widehat{\mathcal{CF}}_3$ (indeed $A, c A \in \widehat{\mathcal{CF}}_3 \implies c = 1$); in off-diagonal coordinates $(a_{12}, a_{13}, a_{23}) \in \mathbb{R}^3$, $(-1/2, -1/2, -1/2)$ defines a matrix in $\widehat{\mathcal{CF}}_3$ whereas doubling it to $(-1, -1, -1)$ leaves $\widehat{\mathcal{CF}}_3$.
- **Lean formalization (`Papers/arxiv_2401_06023/Basic.lean`, `Papers/arxiv_2401_06023/SliceGeometry.lean`)**:
  - Repaired $3$-dimensional closed convex slice properties: `Papers.arxiv_2401_06023.isClosed_unitDiagCopositiveMatrices3`, `Papers.arxiv_2401_06023.convex_unitDiagCopositiveMatrices3`, `Papers.arxiv_2401_06023.affineSpan_unitDiagCopositiveMatrices3`, and `Papers.arxiv_2401_06023.one_mem_intrinsicInterior_unitDiagCopositiveMatrices3`.
  - Counterexample to the cone property (in both matrix space and off-diagonal $\mathbb{R}^3$ coordinates): `Papers.arxiv_2401_06023.unitDiagCopositiveMatrices3_not_cone`.

### 2. Nonsingularity of the Motivating Interior Example (`paper.tex:206-213`)

- **Location**: Section 3 (*Parametrizing the Curved Boundary of $\widehat{\mathcal{CF}}_3$*), `paper.tex:206-213`, immediately preceding Lemma 6 (`paper.tex:215-217`).
- **Source statement**: To illustrate that a unit-diagonal copositive matrix can be singular without lying on the relative boundary $\partial\widehat{\mathcal{CF}}_3$, `paper.tex:206-213` writes:
  *"Note that the matrix $\begin{bmatrix} 1 & 1/2 & 1/2 \\ 1/2 & 1 & 1/2 \\ 1/2 & 1/2 & 1 \end{bmatrix}$ is singular and copositive but is in the interior of $\widehat{\mathcal{CF}}_3$."*
- **Note**: While the displayed matrix $M = \begin{bmatrix} 1 & 1/2 & 1/2 \\ 1/2 & 1 & 1/2 \\ 1/2 & 1/2 & 1 \end{bmatrix}$ is indeed copositive and lies in the relative interior of $\widehat{\mathcal{CF}}_3$, its determinant is
  $$\det(M) = 1 - \left(\frac{1}{4} + \frac{1}{4} + \frac{1}{4}\right) + 2 \cdot \frac{1}{8} = \frac{1}{2} \neq 0,$$
  so $M$ is nonsingular (positive definite with eigenvalues $1/2, 1/2, 2$). Flipping the sign of one off-diagonal entry to $\widetilde{M} = \begin{bmatrix} 1 & 1/2 & 1/2 \\ 1/2 & 1 & -1/2 \\ 1/2 & -1/2 & 1 \end{bmatrix}$ yields $\det(\widetilde{M}) = 1 - 3/4 - 1/4 = 0$ and $y^\top \widetilde{M} y = y_1^2 + y_1(y_2 + y_3) + (y_2 - y_3)^2 + y_2 y_3 > 0$ for all $y \in \mathbb{R}_{\ge 0}^3 \setminus \{0\}$, providing a genuinely singular matrix in the relative interior of $\widehat{\mathcal{CF}}_3$ (with null vector $(1, -1, -1)$ having mixed signs, as discussed on `paper.tex:213`).
- **Lean formalization (`Papers/arxiv_2401_06023/SliceGeometry.lean`)**:
  - Nonsingularity of the displayed matrix (`det = 1 / 2 ≠ 0`): `Papers.arxiv_2401_06023.example_half_det_ne_zero`.
  - Repaired singular interior witness (`det = 0` and membership in `intrinsicInterior ℝ unitDiagCopositiveMatrices3`): `Papers.arxiv_2401_06023.example_singular_not_on_frontier`.

### 3. Coordinate Reversal in the Composition Preceding Theorem 12 (`paper.tex:648`)

- **Location**: Section 4 (*Resolving Singularities in the Boundary Parametrization*), `paper.tex:648`, immediately between Lemma 11 (`paper.tex:587-595`) and Theorem 12 (`paper.tex:650-661`).
- **Source statement**: After proving in Lemma 11 that
  $$\psi(t_1, t_2, t_3) = \left(\frac{t_3(1 - t_1 t_2)}{(1 - t_1)(1 - t_2)},\; \frac{t_2(1 - t_1 t_3)}{(1 - t_1)(1 - t_3)},\; \frac{t_1(1 - t_2 t_3)}{(1 - t_2)(1 - t_3)}\right)$$
  maps $\mathrm{int}(\Delta_3)$ bijectively onto $\mathrm{int}(\mathrm{conv}\{e_1+e_2, e_1+e_3, e_2+e_3\})$, `paper.tex:648` states: *"Now if we compose this change of coordinates map with our parametrization map, we get the following map $\Psi: \Delta_3 \to \{A \in \partial\widehat{\mathcal{CF}}_3: a_{12}+a_{13}+a_{23} \leq -1 \}$"*, where Theorem 12 (`paper.tex:654-660`) defines $\Psi(t)$ with $(1, 2)$, $(1, 3)$, and $(2, 3)$ entries
  $$\frac{2 t_3^2 (1 + t_1)(1 + t_2)}{(1 - t_1 t_3)(1 - t_2 t_3)} - 1, \quad \frac{2 t_2^2 (1 + t_1)(1 + t_3)}{(1 - t_1 t_2)(1 - t_2 t_3)} - 1, \quad \frac{2 t_1^2 (1 + t_2)(1 + t_3)}{(1 - t_1 t_2)(1 - t_1 t_3)} - 1.$$
- **Note**: In the proof of Theorem 10 (`paper.tex:455-463`), the null-vector-to-matrix parametrization $f : \mathrm{int}(\mathrm{conv}\{e_1+e_2, e_1+e_3, e_2+e_3\}) \to \{A \in \partial\widehat{\mathcal{CF}}_3 : a_{12} + a_{13} + a_{23} < -1\}$ sends $(p_1, p_2, p_3)$ to the unit-diagonal symmetric matrix with $(1, 2)$ entry $\frac{p_3^2 - (p_1^2 + p_2^2)}{2 p_1 p_2}$ (paired with the linear map $g(t_1, t_2, t_3) = (t_2 + t_3, t_1 + t_3, t_1 + t_2)$ on `paper.tex:454`, whereas the proof of Lemma 11 on `paper.tex:628-630` writes $(s_1 + s_2, s_1 + s_3, s_2 + s_3)$). Because $\psi_1(t)$ carries the factor $t_3$ while $\psi_3(t)$ carries the factor $t_1$, the direct composition $(f \circ \psi)(t_1, t_2, t_3)$ equals $\Psi(t_3, t_2, t_1)$ rather than $\Psi(t_1, t_2, t_3)$. At $t = (1/2, 1/4, 1/4) \in \mathrm{int}(\Delta_3)$, the $(1, 2)$ entry of $f(\psi(t))$ is $1/49$, whereas the $(1, 2)$ entry of $\Psi(t)$ is $-5/7$.
- **Impact on Theorem 12**: Theorem 12 itself holds as stated for the explicit formula $\Psi(t)$ displayed on `paper.tex:654-660`, since reversing the first and third coordinates $(t_1, t_2, t_3) \mapsto (t_3, t_2, t_1)$ is a bijection of $\mathrm{int}(\Delta_3)$ onto itself.
- **Lean formalization (`Papers/arxiv_2401_06023/BoundaryExtension.lean`)**:
  - Counterexample on `intrinsicInterior ℝ stdSimplex3`: `Papers.arxiv_2401_06023.nullVecToMatrix3_coordChange3_ne_boundaryParam3`.
  - Exact coordinate-reversed composition identities: `Papers.arxiv_2401_06023.boundaryParam3_comp_rev_eq_nullVecToMatrix3_coordChange3` and `Papers.arxiv_2401_06023.boundaryParam3_eq_nullVecToMatrix3_coordChange3Symm`.
  - Unchanged Theorem 12 bijection: `Papers.arxiv_2401_06023.boundaryParam3_bijective`.

## Source & Attribution

- **Title**: *Almost Bijective Parametrization of $3 \times 3$ Copositive Matrices*
- **Author(s)**: Hoon Hong, Ezra Nance
- **Copyright**: Copyright © 2024 Hoon Hong, Ezra Nance (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06023 (`arXiv:2401.06023v2`, 2024-01-11); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, theorems, explicit witness matrices, and counterexamples in `arXiv:2401.06023v2` are formalized inside `namespace Papers.arxiv_2401_06023` and proved solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture or preprint hypotheses. Illustrative plots in the preprint (Figures 1–5) depict geometric slices, simplex curves, and singular corner splitting whose underlying sets, fibers, and bijections are formalized analytically in the modules below. Three minor discrepancies in motivating/bridging prose (`paper.tex:131`, `paper.tex:206-213`, and `paper.tex:648`) are documented with compiling counterexamples and exact amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2401_06023.lean` | Top-level umbrella module exporting the formalization |
| `Papers/arxiv_2401_06023/Defs.lean` | Definitions 1, 2, and 4 (`IsCopositive`, `copositiveMatrices`, `unitDiagCopositiveMatrices3`), curved boundary loci (`curvedBoundary3`, `curvedBoundaryOpen3`), simplex/cone sets (`stdSimplex3`, `pairwiseSumCone3`, `pairwiseSumSimplex3`), and symmetric matrix constructors |
| `Papers/arxiv_2401_06023/Maps.lean` | Explicit rational and polynomial parametrization maps (`paramTwoMat`, `nullVecToMatrix3`, `simplexToPairwiseLinear`, `boundaryParamOpen3`, `coordChange3`, `coordWeight3`, `boundaryParam3`, `projectOut3`, `param3`, `paramDomain3`) |
| `Papers/arxiv_2401_06023/Basic.lean` | Closed convex cone structure of $\mathcal{CF}_n$, symmetric vectorization cone `copositiveSvecCone` in $\mathbb{R}^{n(n+1)/2}$, Section 1 bijection for $\mathcal{CF}_2$ (`paramTwoMat_bijOn`), Section 2 diagonal scaling (`isCopositive_iff_scaled_unitDiag`), and Lemma 5 (`offDiag_ge_neg_one_of_mem_unitDiagCopositiveMatrices3`) |
| `Papers/arxiv_2401_06023/SliceGeometry.lean` | Section 2–3 affine-slice geometry (`affineSpan_unitDiagCopositiveMatrices3`, `unitDiagCopositiveMatrices3_not_cone`), intrinsic interior and relative frontier of $\widehat{\mathcal{CF}}_3$, Lemma 8 (`isCopositive_iff_posSemidef_of_pos_mulVec_zero`), flat-boundary face characterizations, and explicit boundary/interior witness matrices (`example_curvedBoundary_corner`, `example_half_det_ne_zero`, `example_singular_not_on_frontier`) |
| `Papers/arxiv_2401_06023/ChangeOfCoords.lean` | Simplex interior characterizations and Lemma 11 (`coordChange3_bijective`, `coordChange3Symm_bijective`) |
| `Papers/arxiv_2401_06023/NullVectorCone.lean` | Curved-boundary and flat-boundary witnesses (`example_curvedBoundaryOpen_B`, `example_flatBoundary_C`), Lemma 6 (`det_eq_zero_and_exists_nonneg_mulVec_zero_of_mem_curvedBoundary3`), and Lemma 7 (`mulVec_eq_zero_iff_eq_nullVecToMatrix3`) |
| `Papers/arxiv_2401_06023/CurvedBoundary.lean` | Lemma 9 (`mem_unitDiagCopositiveMatrices3_iff_mem_pairwiseSumCone3`) and Theorem 10 (`boundaryParamOpen3_bijective`, `nullVecToMatrix3_bijOn`) |
| `Papers/arxiv_2401_06023/BoundaryExtension.lean` | Section 4 corner blowing-up and edge collapsing lemmas, coordinate-reversal identity and counterexample for `paper.tex:648`, edge bijection `edgeRatio3_bijOn`, and Theorem 12 (`boundaryParam3_bijective`) |
| `Papers/arxiv_2401_06023/Projection.lean` | Section 5 Lemma 13 (`projectOut3_bijective`), parametrizing $\widehat{\mathcal{CF}}_3$ by $\mathbb{R}_{\ge 0} \times \mathrm{curvedBoundary3}$ via ray projection from off-diagonal center $(-1, -1, -1)$ (`unitDiagSymm3 (-1) (-1) (-1)`) |
| `Papers/arxiv_2401_06023/Parametrization.lean` | Section 6 failure of naive diagonal scaling (`example_naiveScale3_missing`), Theorem 14 (`param3_surjOn`, `param3_bijOn_posDiag`, `param3_unique_of_posDiag`, `param3_surjective_and_almost_bijective`), $6$-dimensional parameter chart (`paramChart3_bijOn`), and Lebesgue measure-zero proofs for the zero-diagonal loci (`volume_paramChartDomain3_zeroDiag_eq_zero`, `volume_copositiveSvecCone3_zeroDiag_eq_zero`) |

## Main Source-to-Lean Declarations

- **Definitions 1, 2, and 4** (`paper.tex:59-67, 125-128`): `IsCopositive`, `copositiveMatrices`, `copositiveSvecCone`, `unitDiagCopositiveMatrices3`
- **Section 1 ($\mathcal{CF}_2$ bijection)** (`paper.tex:79-87`): `paramTwoMat`, `mem_copositiveMatrices_two_iff`, `paramTwoMat_bijOn`
- **Lemma 5** (`paper.tex:153-167`): `offDiag_ge_neg_one_of_mem_unitDiagCopositiveMatrices3`
- **Lemma 6** (`paper.tex:215-265`): `det_eq_zero_and_exists_nonneg_mulVec_zero_of_mem_curvedBoundary3`
- **Lemma 7** (`paper.tex:283-337`): `nullVecToMatrix3`, `mulVec_eq_zero_iff_eq_nullVecToMatrix3`
- **Lemma 8** (`paper.tex:349-361`): `isCopositive_iff_posSemidef_of_pos_mulVec_zero`
- **Lemma 9** (`paper.tex:387-410`): `mem_unitDiagCopositiveMatrices3_iff_mem_pairwiseSumCone3`
- **Theorem 10** (`paper.tex:438-484`): `boundaryParamOpen3_bijective`, `nullVecToMatrix3_bijOn`
- **Lemma 11** (`paper.tex:587-632`): `coordChange3_bijective`
- **Theorem 12** (`paper.tex:650-678`): `boundaryParam3_bijective`
- **Lemma 13** (`paper.tex:691-711`): `projectOut3_bijective`
- **Theorem 14** (`paper.tex:785-840`): `param3_surjOn`, `param3_bijOn_posDiag`, `param3_unique_of_posDiag`, `volume_paramChartDomain3_zeroDiag_eq_zero`, `volume_copositiveSvecCone3_zeroDiag_eq_zero`, `param3_surjective_and_almost_bijective`
