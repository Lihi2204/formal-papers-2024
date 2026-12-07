# Formalization of `arXiv:2406.05997v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yoshiki Jikumaru, *Symmetries in the linear theory of the deformation of
thin shells* (`arXiv:2406.05997v2`, compiled source `main_2nd.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero external `megatheorem` axioms.

## Source & Attribution

- **Title**: *Symmetries in the linear theory of the deformation of thin shells*
- **Author(s)**: Yoshiki Jikumaru
- **Copyright**: Copyright © 2024 Yoshiki Jikumaru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.05997 (`arXiv:2406.05997v2`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Faithfulness

Every compiled definition, lemma, remark, theorem, example, and appendix equivalence in
`main_2nd.tex` (`arXiv:2406.05997v2`, lines 1–867; excluding
commented-out `\begin{comment}...\end{comment}` blocks that do not appear in the compiled paper)
is formalized in `namespace Papers.arxiv_2406_05997` on canonical `EuclideanSpace ℝ (Fin 2)`,
`EuclideanSpace ℝ (Fin 3)`, `Matrix (Fin 3) (Fin 3) ℝ`, `ParametricSurface`, and `MinimalSurface`
carriers under standard Lean axioms.

Four minor displayed-formula typographical slips in `main_2nd.tex` (Remark 4.2 eq. (20) line 285,
Section 5 eq. (26) line 341, Lemma 6.2 eq. (31) line 429, and Appendix line 744) are documented
with explicit counterexample theorems on a smooth non-umbilical curvature-line torus (`torusPatch`)
and sharp repairs in [Formalization Notes](#formalization-notes). All main theorems of the paper
hold as stated once these local typographical slips are repaired.

## Module Structure

The formalization is organized into nine modules under `Papers/arxiv_2406_05997/` (namespace `Papers.arxiv_2406_05997`):

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2406_05997/PreliminariesCalculus.lean` | Supporting calculus for Secs. 2, 4–6 | `matPartialX`, `matPartialY`, `matComm`, Leibniz product/quotient rules, Schwarz symmetry `matPartialX_matPartialY_eq`, Jacobi identity `matComm_jacobi`, vector/cross-product rules |
| `Papers/arxiv_2406_05997/Preliminaries.lean` | Sec. 2 (eqs. (1)–(11)) | `IsCurvatureLineOn`, `IsGMCSystemOn`, `IsGMCFundamentalFormOn`, `framePhi`, `surfaceL`, `surfaceM`, `matPartialX_framePhi`, `matPartialY_framePhi`, `matGMC`, `matGMC_iff_isGMCSystemOn` |
| `Papers/arxiv_2406_05997/SymmetryTheory.lean` | Sec. 3 (eqs. (12)–(14)) & Sec. 7 PDEs | `frechetDirDeriv`, `SolvesEvolutionOn`, `SolvesLinearizedEvolutionOn`, `hasDerivAt_perturbedEvolutionResidual_zero_iff`, `IsExactlySolvableEvolutionOn`, `liouvilleOp`, `ellipticSinhGordonOp`, `sineGordonOp`, infinite symmetry families on catenoid, CMC cylinder, and pseudosphere |
| `Papers/arxiv_2406_05997/DeformationStrains.lean` | Secs. 4–5 (Lemma 4.1, Remark 4.2, eqs. (15)–(28)) | `displacementVec`, `deformedSurface`, `eps1`, `eps2`, `omega1`, `omega2`, `shearOmega`, `thetaDefl`, `psiDefl`, `lemma_4_1_compat_iff`, `remark_4_2_third_component`, `remark_4_2_twist_identity`, `strainP`, `strainQ`, `omegaMat`, `hasDerivAt_scaledDeformedFrame`, `shellK1`, `shellK2`, `shellTau1`, `eps1_parallelSurface_layer`, `eps2_parallelSurface_layer`, `shearOmega_parallelSurface_layer` |
| `Papers/arxiv_2406_05997/GoldenweizerCompatibility.lean` | Sec. 6 (Lemmas 6.1–6.2, Theorem 6.3, eqs. (29)–(40)) & Appendix (eq. (62)) | `linMatL`, `linMatM`, `lem_6_1_scaled_partialX`, `lem_6_1_scaled_partialY`, `linZeroCurvature_of_matGMC`, `strainMatL'`, `strainMatM'`, `lem_6_2_linMatL_eq`, `lem_6_2_linMatM_eq`, `IsGoldenweizerSystemOn`, `IsGoldenweizerStrainsOn`, `theorem_6_3_goldenweizer_iff`, `isGoldenweizerStrainsOn_of_displacements`, `novozhilov_eq_5_6_i_iff`, `novozhilov_eq_5_6_ii_iff`, `novozhilov_eq_5_6_iii_radius_iff` |
| `Papers/arxiv_2406_05997/SolitonSurfaces.lean` | 3D surface witnesses for Secs. 2, 4–7 | `torusPatch` (`isCurvatureLineOn_torusPatch`, non-umbilical witness at `torusPoint`), `catenoidPatch`, `cmcCylinderPatch`, `pseudospherePatch` |
| `Papers/arxiv_2406_05997/ZeroShearSymmetry.lean` | Sec. 7 (eqs. (41)–(48), Theorem 7.1) | `IsLinearizedGMCSystemOn`, `hasDerivAt_gmcMatOp`, `isGoldenweizerSystemOn_zero_shear_twist_iff`, `IsFundamentalFormSymmetryOn`, `theorem_7_1_strain_symmetry`, `theorem_7_1_strain_symmetry_converse`, `theorem_7_1_strain_symmetry_iff`, `HasInfinitelyManyZeroShearCompatibleStrainsOn` |
| `Papers/arxiv_2406_05997/SolitonExamples.lean` | Sec. 7 (Examples 7.2–7.4, eqs. (49)–(61)) | `example_7_2_minimal_gmc_iff`, `example_7_2_minimal_strains`, `example_7_2_catenoid_infinite_strains`, `example_7_3_cmc_gmc_iff`, `example_7_3_cmc_strains`, `example_7_3_cmcCylinder_infinite_strains`, `example_7_4_pseudospherical_gmc_iff`, `example_7_4_pseudospherical_strains`, `example_7_4_pseudosphere_infinite_strains` |
| `Papers/arxiv_2406_05997/ErrataCounterexamples.lean` | Displayed-formula discrepancy witnesses | `erratum_1_remark_4_2_counterexample`, `erratum_2_sec5_layer_shear_counterexample`, `erratum_3_lemma_6_2_entry_counterexample`, `erratum_4_appendix_novozhilov_counterexample` |

## Formalization Notes

This section records four minor displayed-formula typographical discrepancies identified in the
compiled source `main_2nd.tex` (`arXiv:2406.05997v2`, Yoshiki
Jikumaru, *Symmetries in the linear theory of the deformation of thin shells*, 2024). All four are
local transcription slips that do not affect the validity of the paper's main theorems (Lemma 4.1,
Lemma 6.1, Theorem 6.3, Theorem 7.1, and Examples 7.2–7.4). Each discrepancy is accompanied below
by a verified counterexample theorem on the smooth non-umbilical curvature-line torus
`Papers.arxiv_2406_05997.torusPatch` (at `torusPoint = (0, π / 3)`) and the corresponding
repaired theorem proved under standard Lean axioms.

1. **Remark 4.2, eq. (20) (`main_2nd.tex:285`, `arXiv:2406.05997v2`)**
   - **Printed formula**:
     $$\frac{\psi_\alpha - p\psi}{A_1} + \frac{\omega_2}{R_1} = \frac{\vartheta_\beta - q\psi}{A_2} + \frac{\omega_1}{R_2}.$$
   - **Discrepancy**: The numerator on the left-hand side has $-p\psi$ instead of $-p\vartheta$.
     Dividing the third compatibility component $(A_1 \vartheta)_\beta - (A_2 \psi)_\alpha + (\omega_1 / R_2 - \omega_2 / R_1) A_1 A_2 = 0$
     (eq. (19), `main_2nd.tex:280`) by $A_1 A_2$ and substituting $(A_1)_\beta = p A_2$, $(A_2)_\alpha = q A_1$
     yields $(\psi_\alpha - p \vartheta) / A_1 + \omega_2 / R_1 = (\vartheta_\beta - q \psi) / A_2 + \omega_1 / R_2$,
     which is indeed the form used later in Section 5, eq. (27) (`main_2nd.tex:350`), to define $\tau$.
   - **Formal counterexample**: `Papers.arxiv_2406_05997.erratum_1_remark_4_2_counterexample`
     (in `Papers/arxiv_2406_05997/ErrataCounterexamples.lean`), witnessed on `torusPatch` at
     `torusPoint` with $(u, v, w) = (1, 0, 0)$, where $p = -\sqrt{3} / 2 \neq 0$, $\vartheta = 1 / 5 \neq 0$, and
     $\psi = 0$.
   - **Formal repair**: `Papers.arxiv_2406_05997.remark_4_2_twist_identity` (in
     `Papers/arxiv_2406_05997/DeformationStrains.lean`).

2. **Section 5, eq. (26), Kirchhoff–Love layer shear strain $\omega^{(z)}$ (`main_2nd.tex:341`, `arXiv:2406.05997v2`)**
   - **Printed formula**:
     $$\omega^{(z)} = \frac{(1 - z^2 \mathcal{K}) \omega + 2 (1 + z \mathcal{H}) z \tau}{1 - 2 \mathcal{H} z + \mathcal{K} z^2}.$$
   - **Discrepancy**: The coefficient of $2 z \tau$ in the numerator has $1 + z \mathcal{H}$ instead
     of $1 - z \mathcal{H}$. Using the paper's sign convention
     $1 / R_1 = -\kappa_1$, $1 / R_2 = -\kappa_2$, $\mathcal{H} = -(1/R_1 + 1/R_2)/2 = (\kappa_1 + \kappa_2)/2$,
     the parallel layer metric factors are $1 + z / R_1$ and $1 + z / R_2$, whose sum is
     $(1 + z / R_1) + (1 + z / R_2) = 2 + z (1 / R_1 + 1 / R_2) = 2 (1 - z \mathcal{H})$.
   - **Formal counterexample**: `Papers.arxiv_2406_05997.erratum_2_sec5_layer_shear_counterexample`
     (in `Papers/arxiv_2406_05997/ErrataCounterexamples.lean`), witnessed on `torusPatch` at
     `torusPoint` with $z = 1 / 2$ ($1 + z / R_1 = 11 / 10 > 0$, $1 + z / R_2 = 3 / 2 > 0$) and
     smooth twisting displacement $(u, v, w) = (0, 0, \alpha (\beta - \pi / 3))$, where $\mathcal{H} = -3 / 5$
     and $\tau = -2 / 5$.
   - **Formal repair**: `Papers.arxiv_2406_05997.shearOmega_parallelSurface_layer` (in
     `Papers/arxiv_2406_05997/DeformationStrains.lean`).

3. **Section 6, Lemma 6.2, eq. (31), matrix $M'$ entry $(1, 2)$ (`main_2nd.tex:429`, `arXiv:2406.05997v2`)**
   - **Printed formula**: The $(2, 3)$ entry (0-indexed $(1, 2)$) of $M'$ is printed as $K_\circ$
     without a prime.
   - **Discrepancy**: As shown in the proof of Lemma 6.2 (eq. (33), `main_2nd.tex:460`, where the $(2, 3)$
     entry of $M'$ is $\psi_\beta + q \vartheta = K_\circ'$), in the differentiation of $M'$
     (eq. (36), `main_2nd.tex:494`, $(K_\circ')_\alpha$), and in the Section 7 reduction (eq. (41), `main_2nd.tex:585`),
     the $(2, 3)$ entry of $M'$ is $K_\circ' = -k_2 A_2$, not $K_\circ$.
   - **Formal counterexample**: `Papers.arxiv_2406_05997.erratum_3_lemma_6_2_entry_counterexample`
     (in `Papers/arxiv_2406_05997/ErrataCounterexamples.lean`), witnessed on `torusPatch` at
     `torusPoint` with $(u, v, w) = (0, 0, (\beta - \pi / 3)^2 / 2)$, where $M'_{1,2} = K_\circ' = -1 \neq 1 = K_\circ$.
   - **Formal repair**: `Papers.arxiv_2406_05997.lem_6_2_linMatM_eq` and
     `Papers.arxiv_2406_05997.lem_6_2_surface_linMatM_eq` (in
     `Papers/arxiv_2406_05997/GoldenweizerCompatibility.lean`).

4. **Appendix, Novozhilov equation $(5.6''')$ (`main_2nd.tex:744`, `arXiv:2406.05997v2`)**
   - **Printed formula**:
     $$\frac{-k_1}{R_1} + \frac{-k_2}{R_2} + \frac{1}{A_1 A_2}\left[\dots\right] = 0.$$
   - **Discrepancy**: The curvature radii $R_1$ and $R_2$ in the first two terms are transposed.
     Dividing $H_\circ' K_\circ + H_\circ K_\circ' = (-k_1 A_1)(A_2 / R_2) + (A_1 / R_1)(-k_2 A_2)$
     from the first equation of eq. (34) (`main_2nd.tex:473`) by $A_1 A_2$ yields
     $(-k_1) / R_2 + (-k_2) / R_1$, not $(-k_1) / R_1 + (-k_2) / R_2$.
   - **Formal counterexample**:
     `Papers.arxiv_2406_05997.erratum_4_appendix_novozhilov_counterexample` (in
     `Papers/arxiv_2406_05997/ErrataCounterexamples.lean`), witnessed on `torusPatch` at
     `torusPoint` (where $R_1 = 5 \neq 1 = R_2$) with $(u, v, w) = (0, 0, (\beta - \pi / 3)^2 / 2)$ ($k_1 = 0$,
     $k_2 = 1$), where the compatible strains make the printed left-hand side equal $-4 / 5 \neq 0$.
   - **Formal repair**: `Papers.arxiv_2406_05997.novozhilov_eq_5_6_iii_iff` and
     `Papers.arxiv_2406_05997.novozhilov_eq_5_6_iii_radius_iff` (in
     `Papers/arxiv_2406_05997/GoldenweizerCompatibility.lean`).

Note also that Section 2, eq. (6) (the Weingarten formula, `main_2nd.tex:144–145`), writes
$\mathbf{R}_\alpha, \mathbf{R}_\beta$ for the undeformed surface tangents $\mathbf{r}_\alpha, \mathbf{r}_\beta$
introduced in Section 2; this is a harmless typographical capitalization variant before $\mathbf{R}$
is defined in Section 4.
