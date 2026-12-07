# On a Family of Einstein-Like Walker Metrics (`arXiv:2410.06445v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Issa Allassane Kaboye, Mamadou Ciss, and Abdoul Salam Diallo, *"On a family of Einstein like Walker
metrics"* (`arXiv:2410.06445v1`).

## Formalization Notes

This file records four algebraic statement discrepancies encountered while formalizing
Issa Allassane Kaboye, Mamadou Ciss, and Abdoul Salam Diallo, *"On a family of Einstein like Walker
metrics"* (`arXiv:2410.06445v1`, `main.tex`), together with the
corresponding smooth counterexamples and repaired characterizations proved in
`namespace Papers.arxiv_2410_06445`.

### 1. Two-Eigenvalue Formula for the Ricci Operator $Q$ (`main.tex`, Section 2, line 234)

- **Source statement (`arXiv:2410.06445v1`, `main.tex` lines 220–236)**:
  After establishing that the eigenvalues of the Ricci operator $Q$ are the roots of
  $\bigl[(\rho_{13} - \lambda)(\rho_{24} - \lambda) - \rho_{14}^2\bigr]^2$, line 234 states that
  when $\rho_{13} \neq \rho_{24}$ or $\rho_{14} \neq 0$, $Q$ admits the two eigenvalues
  $$\lambda_{\varepsilon} = \frac{\rho_{13} + \rho_{24} + \varepsilon\sqrt{(\rho_{13} - \rho_{24})^2 + \rho_{14}^2}}{2}, \qquad \varepsilon = \pm 1,$$
  each of multiplicity $2$.
- **Note**:
  Expanding $(\rho_{13} - \lambda)(\rho_{24} - \lambda) - \rho_{14}^2 = \lambda^2 - (\rho_{13} + \rho_{24})\lambda + (\rho_{13}\rho_{24} - \rho_{14}^2)$
  gives discriminant $(\rho_{13} + \rho_{24})^2 - 4(\rho_{13}\rho_{24} - \rho_{14}^2) = (\rho_{13} - \rho_{24})^2 + 4\rho_{14}^2$,
  which carries a factor of $4$ before $\rho_{14}^2$ under the square root.
- **Counterexample (`Papers.arxiv_2410_06445.counterexample_printed_eigenvalue_formula` in `RicciOperator.lean`)**:
  For the global smooth Walker metric on $\mathbb{R}^4$ with $a(x) = 2x_1 x_2$ evaluated at $x = 0$,
  one has $\rho_{13} = \rho_{24} = 0$ and $\rho_{14} = 1 \neq 0$. The eigenvalues of $Q$ at $x = 0$
  are $\pm 1$, whereas the printed formula without the factor $4$ evaluates to $\pm \frac{1}{2}$,
  neither of which is an eigenvalue of $Q$.
- **Amended formalization (`RicciOperator.lean`)**:
  `walkerRicciEigenvaluePlus`, `walkerRicciEigenvalueMinus`,
  `hasEigenvalue_ricciOp_walkerMetric_iff_of_two`,
  `rootMultiplicity_charpoly_ricciOp_plus_of_two`, and
  `rootMultiplicity_charpoly_ricciOp_minus_of_two` establish the eigenvalue formula
  $\frac{1}{2}\bigl(\rho_{13} + \rho_{24} \pm \sqrt{(\rho_{13} - \rho_{24})^2 + 4\rho_{14}^2}\bigr)$
  and root multiplicity $2$ whenever $\rho_{13} \neq \rho_{24}$ or $\rho_{14} \neq 0$.

### 2. Omitted Upper-Triangular Components of $\nabla \rho$ in Proposition 2.2 (`main.tex`, Section 2, lines 270–310)

- **Source statement (`arXiv:2410.06445v1`, `main.tex` lines 270–310)**:
  Proposition 2.2 states that the non-zero coordinate components $(\nabla_{\partial_i}\rho)_{jk}$
  of the covariant derivative $\nabla \rho$ of the Walker metric $g_a$ are given by the twenty-four
  displayed equations on lines 274–308.
- **Note**:
  All twenty-four displayed formulas hold identically, and four additional upper-triangular
  ($j \le k$) components are also generically non-zero when $a$ depends nonlinearly on $(x_1, x_2)$:
  $$(\nabla_{\partial_1}\rho)_{23} = \frac{1}{2}a_{112}, \quad (\nabla_{\partial_2}\rho)_{13} = \frac{1}{2}a_{112}, \quad (\nabla_{\partial_2}\rho)_{14} = \frac{1}{2}a_{122}, \quad (\nabla_{\partial_2}\rho)_{23} = \frac{1}{2}a_{122}$$
  (together with their $(j, k)$-symmetric counterparts). For the affine-in-$(x_1, x_2)$ subfamily
  studied in Section 3, $a_{112} = a_{122} = 0$, so these four components vanish identically there.
- **Counterexample (`Papers.arxiv_2410_06445.derivRicciTensor_omitted_components_ne_zero_counterexample` in `CovariantRicci.lean`)**:
  For the global smooth cubic defining function $a(x) = x_1^2 x_2 + x_1 x_2^2$ on $\mathbb{R}^4$,
  all four omitted upper-triangular components equal $1 \neq 0$ at $x = 0$.
- **Amended formalization (`CovariantRicci.lean`)**:
  `derivRicciTensor_walkerMetric_coordField` gives the complete $4 \times 4 \times 4$ coordinate
  table of $\nabla \rho$, accompanied by all twenty-four displayed component theorems
  (`derivRicciTensor_0_0_2` through `derivRicciTensor_3_3_3`) and the four additional component
  theorems `derivRicciTensor_0_1_2`, `derivRicciTensor_1_0_2`, `derivRicciTensor_1_0_3`, and
  `derivRicciTensor_1_1_2`.

### 3. Cyclic-Parallel Ricci Characterization in Theorem 3.4 (`main.tex`, Section 3, lines 387–419)

- **Source statement (`arXiv:2410.06445v1`, `main.tex` lines 387–419)**:
  Theorem 3.4 states that the affine Walker metric $g_a$ with
  $a(x_1, x_2, x_3, x_4) = x_1 b(x_3, x_4) + x_2 c(x_3, x_4) + d(x_3, x_4)$ has cyclic-parallel
  Ricci tensor (class $\mathcal{A}$) if and only if $b$ and $c$ satisfy the two PDEs
  $$3 c c_3 - 2 c_{34} - 2 b c_4 + c b_4 = 0, \qquad 3 b b_4 - 2 b_{34} + b c_3 - 2 c b_3 = 0.$$
- **Note**:
  In lines 404–413, the Killing-tensor identity $(\nabla_X \rho)(X, X) = 0$ is evaluated only on
  the coordinate basis vectors $X = \partial_3$ and $X = \partial_4$, giving
  $(\nabla_{\partial_3}\rho)_{33} = 0$ and $(\nabla_{\partial_4}\rho)_{44} = 0$. Polarizing
  $(\nabla_X \rho)(X, X) = 0$ over general linear combinations $X = \alpha \partial_3 + \beta \partial_4$
  yields two additional mixed cubic conditions,
  $2(\nabla_{\partial_3}\rho)_{34} + (\nabla_{\partial_4}\rho)_{33} = 0$ and
  $2(\nabla_{\partial_4}\rho)_{34} + (\nabla_{\partial_3}\rho)_{44} = 0$, equivalently
  $$(4 c b_3 + b c_3 - 2 b_{34} - 2 c_{33} - b b_4) - 2(c c_4 - c_{44}) = 0,$$
  $$(c b_4 + 4 b c_4 - 2 b_{44} - 2 c_{34} - c c_3) - 2(b b_3 - b_{33}) = 0.$$
- **Counterexample (`Papers.arxiv_2410_06445.counterexample_cyclicRicciParallel_two_pde` in `EinsteinLikeGray.lean`)**:
  For the global smooth affine Walker metric on $\mathbb{R}^4$ with $b = 0$, $c(x_3, x_4) = x_4$,
  and $d = 0$ ($a(x) = x_2 x_4$), both displayed PDEs vanish identically on $\mathbb{R}^2$, whereas
  at $x = (0, 0, 0, 1)$ and $X = \partial_3 + \partial_4$ one has $(\nabla_X \rho)(X, X) = 1 \neq 0$,
  so $g_a \notin \mathcal{A}$.
- **Amended formalization (`EinsteinLikeGray.lean`)**:
  Necessity of the two displayed PDEs is proved in
  `cyclicRicciParallel_two_pde_of_isCyclicRicciParallelMetric`, and the sharp four-PDE
  equivalence is proved locally and globally in `isCyclicRicciParallelMetric_affineWalkerMetric_iff`
  and `isCyclicRicciParallelMetric_affineWalkerMetricUniv_iff`.

### 4. Coefficient on $c c_4 - c_{44}$ and $b b_3 - b_{33}$ in Theorem 3.5 (`main.tex`, Section 3, lines 421–448)

- **Source statement (`arXiv:2410.06445v1`, `main.tex` lines 421–448)**:
  Theorem 3.5 states that the affine Walker metric $g_a$ is Ricci-Codazzi (class $\mathcal{B}$) if
  and only if $b$ and $c$ satisfy
  $$4 c b_3 + b c_3 - 2 b_{34} - 2 c_{33} - b b_4 + 2 c c_4 - 2 c_{44} = 0,$$
  $$c b_4 + 4 b c_4 - 2 b_{44} - 2 c_{34} - c c_3 + 2 b b_3 - 2 b_{33} = 0.$$
- **Note**:
  The coordinate reduction in lines 440–441,
  $(\nabla_{\partial_3}\rho)_{34} = (\nabla_{\partial_4}\rho)_{33}$ and
  $(\nabla_{\partial_3}\rho)_{44} = (\nabla_{\partial_4}\rho)_{34}$, holds identically. Because
  $(\nabla_{\partial_3}\rho)_{34} = -\frac{1}{4}(4 c b_3 + b c_3 - 2 b_{34} - 2 c_{33} - b b_4)$
  and $(\nabla_{\partial_4}\rho)_{34} = -\frac{1}{4}(c b_4 + 4 b c_4 - 2 b_{44} - 2 c_{34} - c c_3)$
  carry prefactor $-\frac{1}{4}$ whereas $(\nabla_{\partial_4}\rho)_{33} = c c_4 - c_{44}$ and
  $(\nabla_{\partial_3}\rho)_{44} = b b_3 - b_{33}$ carry prefactor $1$, multiplying by $-4$ gives
  $+4 c c_4 - 4 c_{44}$ and $+4 b b_3 - 4 b_{33}$ rather than $+2 c c_4 - 2 c_{44}$ and
  $+2 b b_3 - 2 b_{33}$ (consistent with $\mathcal{P} = \mathcal{A} \cap \mathcal{B}$ when combined
  with Theorem 3.3 and the four-PDE system of Theorem 3.4).
- **Counterexample (`Papers.arxiv_2410_06445.counterexample_ricciCodazzi_printed_coeff` in `EinsteinLikeGray.lean`)**:
  For the global smooth affine Walker metric on $\mathbb{R}^4$ with $b(x_3, x_4) = -x_3$,
  $c(x_3, x_4) = x_4$, and $d = 0$ ($a(x) = -x_1 x_3 + x_2 x_4$), the metric is Ricci-Codazzi
  (`IsRicciCodazziMetric` holds globally), yet at $(x_3, x_4) = (1, 1)$ both printed expressions
  with coefficient $2$ evaluate to $-2 \neq 0$.
- **Amended formalization (`EinsteinLikeGray.lean`)**:
  The coordinate-derivative equivalence is proved in
  `isRicciCodazziMetric_affineWalkerMetric_iff_derivRicci`, and the sharp two-PDE equivalence with
  $+4 c c_4 - 4 c_{44}$ and $+4 b b_3 - 4 b_{33}$ is proved locally and globally in
  `isRicciCodazziMetric_affineWalkerMetric_iff` and
  `isRicciCodazziMetric_affineWalkerMetricUniv_iff`.

## Source & Attribution

- **Title**: *On a family of Einstein like Walker metrics*
- **Author(s)**: Issa Allassane Kaboye, Mamadou Ciss, Abdoul Salam Diallo
- **Copyright**: Copyright © 2024 Issa Allassane Kaboye, Mamadou Ciss, Abdoul Salam Diallo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06445 (`arXiv:2410.06445v1` / `arXiv:2410.06445v1`); DOI: https://doi.org/10.22098/jfga.2025.16924.1150; *Journal of Finsler Geometry and its Applications* Vol. 6, No. 2 (2025), pp 1–11
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, curvature calculations, spectral characterizations, and PDE classifications in
Sections 1–3 of `arXiv:2410.06445v1` are formalized inside `namespace Papers.arxiv_2410_06445`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems and no unproved conjecture hypotheses.

Pseudo-Riemannian metrics, Levi-Civita covariant derivatives, distributions, geodesics, curvature
tensors, Ricci operators, scalar curvature, and Einstein-like tensor classes are represented on
shared manifold and vector-bundle carriers (`ContMDiffNondegenerateMetric`,
`ContMDiffNondegenerateMetric.leviCivitaConnection`, `IsContMDiffDistribution`,
`ContMDiffNondegenerateMetric.IsPseudoGeodesicCurveOn`, `CovariantDerivative.curvatureTensor`,
`CovariantDerivative.ricciTensor`, `CovariantDerivative.derivRicciTensor`,
`ContMDiffNondegenerateMetric.ricciOp`, `Module.End.IsDiagonalizable`,
`ContMDiffNondegenerateMetric.scalarCurvature`, `TauCeti.Manifold.IsParallelBilin`,
`CovariantDerivative.IsCyclicRicciParallel`, and `CovariantDerivative.IsDiagRicciParallel`). Four
algebraic statement discrepancies in the source preprint are documented with smooth counterexamples
and sharp repaired characterizations in `## Formalization Notes`.

## Module Map

Umbrella export: `Papers/arxiv_2410_06445.lean` (`Papers.arxiv_2410_06445`).

- `Papers/arxiv_2410_06445/WalkerMetric.lean`:
  - Four-dimensional Walker metric family
    $$g_a = 2(dx_1 \circ dx_3 + dx_2 \circ dx_4) + a(x_1, x_2, x_3, x_4)(dx_3 \circ dx_3 + dx_4 \circ dx_4)$$
    on open submanifolds $O \subseteq (\mathrm{Fin}\,4 \to \mathbb{R})$ (`walkerMetric`) and on
    $\mathbb{R}^4$ (`walkerMetricUniv`, `walkerMetricSpace`).
  - Neutral signature $(2, 2)$ (`walkerMetric_signature`), intrinsic Walker manifold definition
    (`IsWalkerDistribution`, `IsWalkerMetric`), parallel null two-plane distribution
    $\mathcal{D} = \mathrm{span}\{\partial_1, \partial_2\}$ (`walkerNullDist`,
    `isWalkerMetric_walkerMetric`), Levi-Civita coordinate formulas (`leviCivita_coordField`,
    `leviCivita_coordField_0_0` through `leviCivita_coordField_3_3`), and geodesic ODE
    characterization (`IsWalkerGeodesicODE`, `isPseudoGeodesicCurveOn_walkerMetric_iff`,
    `isPseudoGeodesicCurve_walkerMetric_iff`).
- `Papers/arxiv_2410_06445/Curvature.lean`:
  - $(1, 3)$ and $(0, 4)$ Riemann curvature tensors (`riemannFour`,
    `curvatureTensor_walkerMetric_coordField`, `riemannFour_walkerMetric_coordField`) and all
    eleven independent coordinate formulas (`riemannFour_0_2_0_2` through `riemannFour_2_3_2_3`).
  - Ricci tensor (`ricciTensor_walkerMetric_coordField`, `ricciTensor_0_2` through
    `ricciTensor_3_3`), scalar curvature $\tau = a_{11} + a_{22}$ (`scalarCurvature_walkerMetric`),
    Einstein tensor $\mathcal{F} = \rho - \frac{\tau}{4} g$ (`einsteinTensor`,
    `einsteinTensor_0_2` through `einsteinTensor_3_3`), Gray's classes $\mathcal{E}, \mathcal{P},
    \mathcal{A}, \mathcal{B}, \mathcal{C}$ with $\mathcal{P} = \mathcal{A} \cap \mathcal{B}$
    (`isRicciParallelMetric_iff_cyclic_and_codazzi`), and the five-PDE Einstein criterion for $g_a$
    (`isEinsteinMetric_walkerMetric_iff`).
- `Papers/arxiv_2410_06445/RicciOperator.lean`:
  - Coordinate matrix of the Ricci operator $Q$ (`ricciOp_walkerMetric_coordField`,
    `toMatrix_ricciOp_walkerMetric`, `toMatrix_ricciOp_0_0` through `toMatrix_ricciOp_3_3`) and
    characteristic polynomial $[(\rho_{13} - \lambda)(\rho_{24} - \lambda) - \rho_{14}^2]^2$
    (`charpoly_ricciOp_walkerMetric`).
  - Single-eigenvalue and repaired two-eigenvalue characterizations with algebraic multiplicity $2$
    (`hasEigenvalue_ricciOp_walkerMetric_iff_of_single`,
    `hasEigenvalue_ricciOp_walkerMetric_iff_of_two`,
    `rootMultiplicity_charpoly_ricciOp_plus_of_two`,
    `rootMultiplicity_charpoly_ricciOp_minus_of_two`), `Module.End.IsDiagonalizable` criteria
    (`isDiagonalizable_ricciOp_iff_single_pde`, `isDiagonalizable_ricciOp_iff_two_pde`),
    and Proposition 2.1 (`ricciDiagPDE_of_isDiagonalizable_ricciOp`,
    `forall_pderiv_eq_of_isDiagonalizable_ricciOp`).
- `Papers/arxiv_2410_06445/CovariantRicci.lean`:
  - Coordinate covariant derivative $(\nabla_{\partial_i}\rho)_{jk}$ of the Ricci tensor
    (`derivRicciTensor_walkerMetric_eq_christoffel`, `derivRicciTensor_walkerMetric_coordField`),
    all twenty-four displayed formulas of Proposition 2.2 (`derivRicciTensor_0_0_2` through
    `derivRicciTensor_3_3_3`) plus the four additional upper-triangular components
    (`derivRicciTensor_0_1_2`, `derivRicciTensor_1_0_2`, `derivRicciTensor_1_0_3`,
    `derivRicciTensor_1_1_2`).
  - Coordinate-frame Gray equivalences (`isRicciParallelMetric_walkerMetric_iff`,
    `isCyclicRicciParallelMetric_walkerMetric_iff`, `isRicciCodazziMetric_walkerMetric_iff`),
    contracted second Bianchi identity $2\,\mathrm{div}\,\rho = d\tau$
    (`two_mul_sum_walkerInvMatrix_walkerDerivRicciEntry_div`), Schur's theorem
    $\mathcal{E} \subseteq \mathcal{P}$ (`IsEinsteinMetric.isRicciParallelMetric_walkerMetric`),
    and Gray's inclusion chain on connected Walker four-manifolds (`gray_hierarchy_walkerMetric`).
- `Papers/arxiv_2410_06445/EinsteinLike.lean`:
  - Affine-in-$(x_1, x_2)$ Walker family $a(x_1, x_2, x_3, x_4) = x_1 b(x_3, x_4) + x_2 c(x_3, x_4) + d(x_3, x_4)$
    (`affineWalkerMetric`, `affineWalkerMetricUniv`) and scalar flatness
    (`scalarCurvature_affineWalkerMetric`, `isScalarFlat_affineWalkerMetric`,
    `hasConstScalarCurvature_affineWalkerMetric`).
  - Proposition 3.1 (`isEinsteinMetric_affineWalkerMetric_iff`,
    `isEinsteinMetric_affineWalkerMetricUniv_iff`), Example 3.2 (`rationalEinsteinCoeff`,
    `isEinsteinMetric_rationalEinstein`, `riemannFour_rationalEinstein_at_zero`), and Theorem 3.3
    in local six-PDE and global integrated forms (`isRicciParallelMetric_affineWalkerMetric_iff`,
    `isRicciParallelMetric_affineWalkerMetricUniv_iff`,
    `isRicciParallelMetric_affineWalkerMetricUniv_iff_exists`).
- `Papers/arxiv_2410_06445/EinsteinLikeGray.lean`:
  - Sharp four-PDE characterization of cyclic-Ricci parallel affine Walker metrics for Theorem 3.4
    (`isCyclicRicciParallelMetric_affineWalkerMetric_iff`,
    `isCyclicRicciParallelMetric_affineWalkerMetricUniv_iff`), sharp repaired two-PDE
    characterization of Ricci-Codazzi affine Walker metrics for Theorem 3.5
    (`isRicciCodazziMetric_affineWalkerMetric_iff`,
    `isRicciCodazziMetric_affineWalkerMetricUniv_iff`), smooth counterexamples to the printed
    formulas, and Gray's inclusion chain with strict-separation witnesses
    (`gray_hierarchy_affineWalkerMetric`, `gray_hierarchy_affineWalkerMetricUniv`,
    `strict_inclusion_einstein_subset_parallel_witness`,
    `strict_inclusion_parallel_subset_codazzi_witness`,
    `strict_inclusion_union_subset_constScalar_witness`).
