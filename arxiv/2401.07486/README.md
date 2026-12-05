# A Derivation of First Variation Formulas from the Strain-Displacement Relations in Thin Shell Theory (`arxiv-2401.07486`)

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Yoshiki Jikumaru, *A derivation of first variation formulas from the strain-displacement relations
> in thin shell theory*, `arXiv:2401.07486v1` (math.DG, 2024).

## Formalization Notes

### 1. Non-Umbilic Hypothesis ($\kappa_1 \neq \kappa_2$) for the Eigenvalue Interpretation of Lemma 6.1

1. **Exact source location**:
   - `variation.tex`, Section 6, Lemma 6.1 (Eq. (44) and proof Eq. (50), lines 509–563):
     > *"The first variations of the principal curvatures are given by*
     > $$\delta \kappa_1 = - \frac{\overline{\vartheta}_\alpha + p \overline{\psi}}{A_1} - \overline{\varepsilon}_1 \kappa_1, \quad \delta \kappa_2 = - \frac{\overline{\psi}_\beta + q \overline{\vartheta}}{A_2} - \overline{\varepsilon}_2 \kappa_2.$$
     > *Proof. The frame $(\mathbf{e}_1', \mathbf{e}_2', \mathbf{N}')$ on the deformed surface $\tilde{\mathbf{r}}$ is given by (see [4], p. 17): ... The principal curvatures $\kappa_1', \kappa_2'$ for the deformed surface $\tilde{\mathbf{r}}$ can be computed by $\kappa_1' = -\frac{\mathbf{N}_\alpha' \cdot \mathbf{e}_1'}{A_1'}$, $\kappa_2' = -\frac{\mathbf{N}_\beta' \cdot \mathbf{e}_2'}{A_2'}$."*

2. **Mathematical clarification**:
   Under an arbitrary smooth variation $\tilde{\mathbf{r}} = \mathbf{r} + t \mathbf{V}$, the deformed coordinate curves $(\alpha, \beta)$ need not remain curvature-line coordinates at $t \neq 0$, so the shape operator $-W(t)$ of $\tilde{\mathbf{r}}$ can acquire nonzero off-diagonal entries of order $O(t)$:
   - **Coordinate normal curvatures and diagonal shape-operator entries**: The directional ratios $\mathrm{II}'_{11}/I'_{11} = -\mathbf{N}'_\alpha \cdot \mathbf{e}'_1 / A'_1$ and $\mathrm{II}'_{22}/I'_{22} = -\mathbf{N}'_\beta \cdot \mathbf{e}'_2 / A'_2$ (as well as the diagonal shape-operator entries $-W'_{11}$ and $-W'_{22}$ in the $(\alpha, \beta)$ frame) satisfy the displayed formulas for $\delta\kappa_1$ and $\delta\kappa_2$ **unconditionally** at every curvature-line point.
   - **Shape-operator eigenvalues**: When $\kappa_1', \kappa_2'$ denote the true principal curvatures (eigenvalues of the shape operator of $\tilde{\mathbf{r}}$), the displayed first-variation formulas hold at every **non-umbilic** point ($\kappa_1 \neq \kappa_2$), where the simple eigenvalues vary smoothly with $t$. At an **umbilic** point ($\kappa_1 = \kappa_2$), off-diagonal perturbations split the eigenvalues at order $\lvert t \rvert$, so the eigenvalues are not differentiable at $t = 0$.
   - **Scalar mean curvature**: Because $\mathcal{H} = \frac{1}{2}\operatorname{tr}(-W)$, the off-diagonal terms cancel in the trace and Lemma 6.3 holds **unconditionally** at both umbilic and non-umbilic points.

3. **Compiling counterexample in Lean** (`Papers/arxiv_2401_07486/MeanCurvaturePatch.lean`, inside `namespace Papers.arxiv_2401_07486`):
   - On the flat plane $\mathbf{r}(\alpha, \beta) = (\alpha, \beta, 0)$ (`ParametricSurface.flatPlaneParam`, which is $C^\infty$, regular everywhere, parametrized by curvature-line coordinates on all of $\mathbb{R}^2$, and umbilic with $\kappa_1(0) = \kappa_2(0) = 0$) under the $C^\infty$ twist variation $\mathbf{V}(\alpha, \beta) = (0, 0, \alpha\beta)$ (`umbilicTwistVariation`):
     - `umbilicTwistVariation_rhs1_zero` and `umbilicTwistVariation_rhs2_zero` prove that both right-hand-side expressions in Lemma 6.1 (Eq. (44)) vanish at $(\alpha, \beta) = (0, 0)$.
     - `maxPrincipalCurvature_flatPlaneParam_umbilicTwistVariation` and `minPrincipalCurvature_flatPlaneParam_umbilicTwistVariation` prove that the shape-operator eigenvalues of $\mathbf{r} + t \mathbf{V}$ at $(0, 0)$ equal $\lvert t \rvert$ and $-\lvert t \rvert$ for every $t \in \mathbb{R}$.
     - `not_differentiableAt_maxPrincipalCurvature_umbilicTwistVariation`, `not_differentiableAt_minPrincipalCurvature_umbilicTwistVariation`, and `not_exists_hasDerivAt_zero_shapeEigenvalue_umbilicTwistVariation` prove that neither eigenvalue branch nor any smooth eigenvalue curve through $0$ has derivative $0$ at $t = 0$.

4. **Sharp amended theorems in Lean** (`Papers/arxiv_2401_07486/PrincipalCurvatureVariation.lean`, inside `namespace Papers.arxiv_2401_07486`):
   - `hasDerivAt_neg_weingartenMatrix_0`, `hasDerivAt_neg_weingartenMatrix_1`, `hasDerivAt_coordNormalCurvature_0`, and `hasDerivAt_coordNormalCurvature_1` establish the unconditional formulas for the diagonal shape-operator entries and coordinate normal curvatures at all curvature-line points.
   - `hasDerivAt_principalCurvatureBranch1`, `hasDerivAt_principalCurvatureBranch2`, `hasDerivAt_shapeEigenvalue_of_ne`, and `hasDerivAt_shapeEigenvalue2_of_ne` establish the sharp eigenvalue variation formulas under the exact non-umbilic hypothesis `principalCurvature1 R p ≠ principalCurvature2 R p`.

## Source & Attribution

- **Title**: *A derivation of first variation formulas from the strain-displacement relations in thin shell theory*
- **Author(s)**: Yoshiki Jikumaru
- **Copyright**: Copyright © 2024 Yoshiki Jikumaru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07486 (`arXiv:2401.07486v1`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Complete formalization of all compiled mathematical definitions, equations, lemmas, and theorems in
`variation.tex` (`arXiv:2401.07486v1`, Sections 2–6), isolated inside
`namespace Papers.arxiv_2401_07486` and stated on canonical `Mathlib`
(`EuclideanSpace ℝ (Fin 2)`, `EuclideanSpace ℝ (Fin 3)`, `Matrix`, `ContDiffAt`, `ContDiffOn`,
`HasDerivAt`, `MeasureTheory`, `intervalIntegral`), `TauCeti` (`TauCeti.extDeriv`, Stokes and
parametric integral theorems), and `PaperLib` (`ParametricSurface.paramTangent`,
`ParametricSurface.paramSecondDeriv`, `ParametricSurface.normalCross`,
`ParametricSurface.unitNormal`, `ParametricSurface.firstFundForm`,
`ParametricSurface.secondFundFormMat`, `ParametricSurface.weingartenMatrix`,
`ParametricSurface.areaElement`, `ParametricSurface.meanCurvature`,
`ParametricSurface.gaussCurvature`, `ParametricSurface.surfaceDiv`,
`ParametricSurface.flatPlaneParam`, `Curvilinear.partialDeriv`) carriers. Boundary-flux variational
theorems are proved both on curvature-line coordinate rectangles (`coordRect`) and on smooth
cornerless Euclidean disks (`Metric.closedBall`) with geometric outward unit conormal
`t = (R ∘ γ)' × N / ds`, as well as on arbitrary compact parameter domains under interior-supported
variations.

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2401_07486.lean` | Umbrella re-exporting all seven modules in `namespace Papers.arxiv_2401_07486`. |
| `Papers/arxiv_2401_07486/CurvatureLine.lean` | Curvature-line coordinates (`IsCurvatureLineAt`, `IsCurvatureLineOn`), Lamé scale factors (`scaleFactor1`, `scaleFactor2`), orthonormal moving frame (`unitTangent1`, `unitTangent2`, `unitNormal`), structure coefficients (`pCoeff`, `qCoeff`, `hCirc`, `kCirc`), principal curvatures and radii (`principalCurvature1`, `principalCurvature2`, `principalRadius1`, `principalRadius2`), Weingarten/Rodrigues, Gauss, matrix Gauss–Weingarten, and Gauss–Mainardi–Codazzi equations, plus intrinsic curvature-line `curvatureLineDiv` and `curvatureLineGrad`. |
| `Papers/arxiv_2401_07486/StrainDisplacement.lean` | Finite displacement vector (`displacementVec`), finite normal/shear/rotation strains (`normalStrain1`, `normalStrain2`, `shearStrain1`, `shearStrain2`, `shearStrain`, `rotStrain1`, `rotStrain2`), deformed tangent expansions, infinitesimal variation decomposition `V = η + vₙ N` and infinitesimal strains, the strain sum `ε̄₁ + ε̄₂ = div η - 2 H vₙ`, and the non-degenerate circular cylinder witness (`cylinderParam`). |
| `Papers/arxiv_2401_07486/AreaVolumePatch.lean` | Pointwise first variations of `R_α × R_β`, `dA`, and `⟨R, R_α × R_β⟩`, curvature-line coordinate-patch divergence theorem (`patchIntegral_curvatureLineDiv_eq_patchBoundaryFlux`), and first variation theorems for patch area (`hasDerivAt_patchArea`) and enclosed volume (`hasDerivAt_patchVolume`). |
| `Papers/arxiv_2401_07486/PrincipalCurvatureVariation.lean` | Pointwise first variations of `N`, first and second fundamental forms, coordinate normal curvatures, diagonal Weingarten matrix entries, genuine shape-operator eigenvalues at non-umbilic points (`κ₁ ≠ κ₂`), and Gaussian curvature. |
| `Papers/arxiv_2401_07486/MeanCurvaturePatch.lean` | Explicit flat-plane umbilic counterexample (`flatPlaneParam` with `umbilicTwistVariation`) showing non-differentiability of shape-operator eigenvalues at an umbilic point, Mainardi–Codazzi cancellation identity (`curvatureLineDiv_cross_principalCurvature_sub`), and unconditional first variation of scalar mean curvature (`hasDerivAt_meanCurvature_variation`). |
| `Papers/arxiv_2401_07486/ConormalFlux.lean` | Geometric boundary line element `ds = ‖(R ∘ γ)'‖`, outward-pointing unit conormal `t = (R ∘ γ)' × N / ds`, conormal flux `curveConormalFlux`, reconciliation with rectangular patch boundary flux, smooth cornerless disk divergence and first variation theorems (`hasDerivAt_closedBall_surfaceArea`, `hasDerivAt_closedBall_surfaceVolume`), and boundaryless interior variations on general compact domains. |
| `Papers/arxiv_2401_07486/LinearWeingarten.lean` | First variation of total mean curvature (`hasDerivAt_patchMeanCurvature`), first variation of the linear Weingarten functional `E = ∬ (a H + b) dA + c V` (`hasDerivAt_patchWeingartenEnergy`), equivalence between interior stationarity and `a K + 2 b H = c` (`isLinearWeingartenOn_rectInterior_iff_stationary`, `isLinearWeingartenOn_rectInterior_iff_stationary_c2`), and non-degenerate circular cylinder and round sphere (`sphereCurvParam`) curvature-line witnesses. |

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2401_07486`.

| Source item (`variation.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 2, Eq. (1) (lines 109–118): Curvature-line coordinates $(\alpha, \beta)$ and first fundamental form $I = A_1^2 d\alpha^2 + A_2^2 d\beta^2$ | `CurvatureLine.lean` | `IsCurvatureLineAt`, `IsCurvatureLineOn`, `scaleFactor1`, `scaleFactor2`, `scaleFactor1_sq_eq_firstFundForm`, `scaleFactor2_sq_eq_firstFundForm`, `firstFundForm_eq_diagonal` |
| Section 2, Eq. (2) (lines 119–123): Unit tangent frame $\mathbf{r}_\alpha = A_1 \mathbf{e}_1$, $\mathbf{r}_\beta = A_2 \mathbf{e}_2$ and orientation $(\mathbf{e}_1, \mathbf{e}_2, \mathbf{N})$ | `CurvatureLine.lean` | `unitTangent1`, `unitTangent2`, `paramTangent_zero_eq_scaleFactor1_smul`, `paramTangent_one_eq_scaleFactor2_smul`, `areaElement_eq_mul_scaleFactors`, `normalCross_eq_scaleFactors_smul_unitNormal`, `eq_inner_frame_basis`, `cross_unitTangent1_unitTangent2`, `cross_unitTangent2_unitNormal`, `cross_unitNormal_unitTangent1` |
| Section 2, Eq. (3) (lines 125–130): Integrability coefficients $(A_1)_\beta = p A_2$, $(A_2)_\alpha = q A_1$, $(\mathbf{e}_1)_\beta = q \mathbf{e}_2$, $(\mathbf{e}_2)_\alpha = p \mathbf{e}_1$ | `CurvatureLine.lean` | `pCoeff`, `qCoeff`, `partialDeriv_scaleFactor1_1`, `partialDeriv_scaleFactor2_0`, `vecPartialDeriv_unitTangent1_1`, `vecPartialDeriv_unitTangent2_0` |
| Section 2, Eqs. (4)–(6) (lines 131–146): Weingarten coefficients $H_\circ, K_\circ$, principal curvatures $\kappa_1, \kappa_2$, principal radii $R_1, R_2$, and Weingarten/Rodrigues formulas $\mathbf{N}_\alpha = -\kappa_1 \mathbf{r}_\alpha$, $\mathbf{N}_\beta = -\kappa_2 \mathbf{r}_\beta$ | `CurvatureLine.lean` | `hCirc`, `kCirc`, `principalCurvature1`, `principalCurvature2`, `principalRadius1`, `principalRadius2`, `vecPartialDeriv_unitNormal_0`, `vecPartialDeriv_unitNormal_1`, `hCirc_eq_neg_principalCurvature1_mul`, `hCirc_eq_scaleFactor1_div_principalRadius1`, `kCirc_eq_neg_principalCurvature2_mul`, `kCirc_eq_scaleFactor2_div_principalRadius2`, `weingarten_unitNormal_0`, `weingarten_unitNormal_1`, `weingartenMatrix_eq_diagonal`, `meanCurvature_eq_half_sum_principalCurvatures`, `gaussCurvature_eq_mul_principalCurvatures` |
| Section 2, Eqs. (7)–(9) (lines 151–178): Gauss formulas, matrix Gauss–Weingarten system, and Gauss–Mainardi–Codazzi equations | `CurvatureLine.lean` | `gauss_unitTangent1_0`, `gauss_unitTangent2_1`, `frameMatrix`, `gaussWeingartenMat1`, `gaussWeingartenMat2`, `partialDeriv_frameMatrix_0`, `partialDeriv_frameMatrix_1`, `gauss_equation`, `codazzi_hCirc`, `codazzi_kCirc` |
| Section 3, Eqs. (10)–(12) (lines 185–208): Finite deformation $\tilde{\mathbf{r}} = \mathbf{r} + \Delta$ and finite strain-displacement relations | `StrainDisplacement.lean` | `displacementVec`, `normalStrain1`, `normalStrain2`, `shearStrain1`, `shearStrain2`, `shearStrain`, `rotStrain1`, `rotStrain2`, `deform_paramTangent_0`, `deform_paramTangent_1` |
| Section 3, Eqs. (13)–(15) (lines 210–231): Infinitesimal variation $\tilde{\mathbf{r}} = \mathbf{r} + t \mathbf{V}$, $\mathbf{V} = \boldsymbol{\eta} + v_n \mathbf{N}$, and infinitesimal strain-displacement relations | `StrainDisplacement.lean` | `tangentialComp1`, `tangentialComp2`, `normalComp`, `tangentialPart`, `eq_tangentialPart_add_normalComp`, `displacementVec_variation_eq`, `infNormalStrain1`, `infNormalStrain2`, `infShearStrain1`, `infShearStrain2`, `infRotStrain1`, `infRotStrain2`, `deform_variation_paramTangent_0`, `deform_variation_paramTangent_1` |
| Section 4, Eqs. (16)–(18) & Lemma 4.1 (lines 239–285): Area element $dA$ and $\delta dA = (\overline{\varepsilon}_1 + \overline{\varepsilon}_2) dA$ | `AreaVolumePatch.lean` | `hasDerivAt_normalCross_variation`, `hasDerivAt_areaElement_variation`, `patchArea` |
| Section 4, Lemma 4.2 (Eqs. (22)–(23), lines 287–319): Intrinsic surface divergence $\operatorname{div}\boldsymbol{\eta}$ and $\overline{\varepsilon}_1 + \overline{\varepsilon}_2 = \operatorname{div}\boldsymbol{\eta} - 2 \mathcal{H} v_n$ | `CurvatureLine.lean`, `StrainDisplacement.lean`, `AreaVolumePatch.lean` | `curvatureLineDiv`, `curvatureLineDiv_eq_surfaceDiv`, `curvatureLineDiv_tangential`, `infNormalStrain1_add_infNormalStrain2`, `hasDerivAt_areaElement_div_sub_two_meanCurvature` |
| Section 4, Theorem 4.3 (Eqs. (26)–(27), lines 321–336): First variation of area $\delta \int_M dA = -2 \int_M \mathcal{H}(\mathbf{V}\cdot\mathbf{N}) dA + \int_{\partial M} \boldsymbol{\eta}\cdot\mathbf{t}\,ds$ | `AreaVolumePatch.lean`, `ConormalFlux.lean` | `patchIntegral_curvatureLineDiv_eq_patchBoundaryFlux`, `hasDerivAt_patchArea`, `curveLineElement`, `outwardUnitConormal`, `curveConormalFlux`, `patchBoundaryFlux_eq_sum_curveConormalFlux`, `closedBall_surfaceIntegral_curvatureLineDiv`, `hasDerivAt_closedBall_surfaceArea`, `hasDerivAt_surfaceArea_of_tsupport_subset` |
| Section 5, Eqs. (28)–(29) & Lemma 5.1 (Eq. (30), lines 343–376): Enclosed algebraic volume $V = \frac{1}{3}\int_M (\mathbf{r}\cdot\mathbf{N}) dA$ and $\operatorname{div}(\mathbf{r} - (\mathbf{r}\cdot\mathbf{N})\mathbf{N}) = 2(1 + \mathcal{H}(\mathbf{r}\cdot\mathbf{N}))$ | `AreaVolumePatch.lean`, `ConormalFlux.lean` | `patchVolume`, `patchVolume_eq_third_patchIntegral`, `surfaceVolume`, `surfaceVolume_eq_third_surfaceIntegral`, `curvatureLineDiv_tangentialPosition` |
| Section 5, Lemma 5.2 (Eqs. (32), (33), and (38), lines 385–468): Variation of $\mathbf{r}_\alpha \times \mathbf{r}_\beta$ and $\mathbf{r}\cdot\delta(\mathbf{r}_\alpha \times \mathbf{r}_\beta) = A_1 A_2(\operatorname{div}(-v_n\mathbf{r} + (\mathbf{r}\cdot\mathbf{N})\boldsymbol{\eta}) + 2v_n)$ | `AreaVolumePatch.lean` | `hasDerivAt_normalCross_eq_step1`, `inner_position_normalDeriv_eq_step2`, `inner_position_hasDerivAt_normalCross`, `hasDerivAt_inner_position_normalCross` |
| Section 5, Theorem 5.3 (Eq. (41), lines 470–502): First variation of volume $\delta V = \int_M v_n dA + \frac{1}{3}\int_{\partial M}((\mathbf{r}\cdot\mathbf{N})\boldsymbol{\eta} - v_n\mathbf{r})\cdot\mathbf{t}\,ds$ | `AreaVolumePatch.lean`, `ConormalFlux.lean` | `hasDerivAt_patchVolume`, `hasDerivAt_closedBall_surfaceVolume`, `hasDerivAt_surfaceVolume_of_tsupport_subset` |
| Section 6, Lemma 6.1 (Eqs. (44) and (50), lines 509–563): First variations of principal curvatures $\delta\kappa_1, \delta\kappa_2$ (unconditional for coordinate normal curvatures / diagonal shape-operator entries; non-umbilic $\kappa_1 \neq \kappa_2$ for shape-operator eigenvalues; see `## Formalization Notes`) | `PrincipalCurvatureVariation.lean`, `MeanCurvaturePatch.lean` | `hasDerivAt_unitNormal_variation`, `hasDerivAt_firstFundForm_variation_0`, `hasDerivAt_firstFundForm_variation_1`, `hasDerivAt_secondFundFormMat_variation_0`, `hasDerivAt_secondFundFormMat_variation_1`, `hasDerivAt_neg_weingartenMatrix_0`, `hasDerivAt_neg_weingartenMatrix_1`, `hasDerivAt_coordNormalCurvature_0`, `hasDerivAt_coordNormalCurvature_1`, `hasDerivAt_gaussCurvature_variation`, `hasDerivAt_principalCurvatureBranch1`, `hasDerivAt_principalCurvatureBranch2`, `hasDerivAt_shapeEigenvalue_of_ne`, `hasDerivAt_shapeEigenvalue2_of_ne`, `not_differentiableAt_maxPrincipalCurvature_umbilicTwistVariation`, `not_exists_hasDerivAt_zero_shapeEigenvalue_umbilicTwistVariation` |
| Section 6, Lemma 6.3 (Eqs. (51) and (54), lines 569–633): Mainardi–Codazzi cancellation identity and first variation of scalar mean curvature $\delta\mathcal{H} = \frac{1}{2}\operatorname{div}\nabla v_n + \nabla\mathcal{H}\cdot\boldsymbol{\eta} + (2\mathcal{H}^2 - \mathcal{K}) v_n$ | `CurvatureLine.lean`, `MeanCurvaturePatch.lean` | `curvatureLineGrad`, `curvatureLineGrad_normalComp_eq`, `curvatureLineDiv_cross_principalCurvature_sub`, `hasDerivAt_meanCurvature_variation` |
| Section 6, Theorem 6.4 (Eq. (57), lines 635–654): First variation of total mean curvature $\delta \int_M \mathcal{H} dA = -\int_M \mathcal{K} v_n dA + \int_{\partial M}(\frac{1}{2}\nabla v_n + \mathcal{H}\boldsymbol{\eta})\cdot\mathbf{t}\,ds$ | `LinearWeingarten.lean` | `meanCurvatureFluxVec`, `hasDerivAt_meanCurvature_mul_areaElement`, `patchMeanCurvature`, `hasDerivAt_patchMeanCurvature` |
| Section 6, Theorem 6.5 (Eqs. (59)–(61), lines 658–675): Linear Weingarten functional $E = \int_M (a\mathcal{H} + b) dA + c V$, first variation $\delta E$, and equilibrium condition $a\mathcal{K} + 2b\mathcal{H} = c$ | `LinearWeingarten.lean` | `weingartenFluxVec`, `patchWeingartenEnergy`, `patchWeingartenEnergy_eq`, `hasDerivAt_patchWeingartenEnergy`, `IsLinearWeingartenAt`, `IsLinearWeingartenOn`, `hasDerivAt_patchWeingartenEnergy_of_tsupport_subset`, `isLinearWeingartenOn_rectInterior_iff_stationary`, `isLinearWeingartenOn_rectInterior_iff_stationary_c2`, `isLinearWeingartenOn_cylinderParam`, `isLinearWeingartenOn_sphereCurvParam` |
