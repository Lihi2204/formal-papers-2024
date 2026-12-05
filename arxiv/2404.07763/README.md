# Formalization of *Near-field reconstruction of periodic structures with superimposed illumination* (`arXiv:2404.07763v1`)

Lean 4 formalization of every compiled definition, analytical estimate, existence/uniqueness theorem, inverse uniqueness theorem, reconstruction algorithm, and benchmark example from Jue Wang, Yujie Wang, Lei Zhang, and Enxi Zheng, *Near-field reconstruction of periodic structures with superimposed illumination* (`arXiv:2404.07763v1`, `paper2024R2.tex`). All results in `Papers.arxiv_2404_07763` and its supporting `PaperLib` modules are proved **under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)** with zero `sorry`s and zero external axioms; see [Formalization Notes](#formalization-notes) for the repaired Helmholtz domain discrepancy across $\{y = H\}$ (Eq. (2.4)) and minor typographical/normalization notes.

## Source & Attribution

- **Title**: *Near-field reconstruction of periodic structures with superimposed illumination*
- **Author(s)**: Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng
- **Copyright**: Copyright © 2024 Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07763 (`arXiv:2404.07763v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

- **Scattering geometry & two-profile dichotomy** ([`Geometry.lean`](Papers/arxiv_2404_07763/Geometry.lean)):
  Formalizes $C^2_{\mathrm{per}}(0, \Lambda)$ profiles (`IsGratingProfile`), cells $\Omega_f, \Omega_h$ (`gratingCellOmegaF`, `gratingCellOmegaH`), grating interface $\Gamma$ (`gratingSurfaceGamma`), measurement line $\Gamma_h$ (`gratingTopGammaH`), periodic layers $D$ (`layerRegionD`, `layerStripD`), bounded groove pockets $\tilde{D}$ (`pocketDomain`), and `two_grating_profile_dichotomy` partitioning distinct periodic profiles into Case 1 (strict global ordering) and Case 2 (bounded pocket).
- **Superposition incident field, DtN datum & repaired Helmholtz domain** ([`IncidentField.lean`](Papers/arxiv_2404_07763/IncidentField.lean)):
  Defines `incidentPlaneWave`, `incidentEvanescentWave`, `superposedIncidentWave`, and the exact boundary datum `incidentBoundaryMismatch` (`coeff_incidentBoundaryMismatch`). Refutes Eq. (2.4) across $\{y = H\} \subset \Omega_f$ both pointwise and distributionally (`not_differentiableAt_superposedIncidentWave_at_H`, `not_isWeakHelmholtzOn_superposedIncidentWave`, `exists_superposedIncident_erratum_witness`), and repairs Helmholtz solvability on $\{y \neq H\}$ and $\{y < H\}$ (`superposedIncidentWave_helmholtz_ne_H`, `isWeakHelmholtzOn_superposedIncidentWave_gratingCell`).
- **Direct scattering well-posedness & outgoing Rayleigh continuation** ([`DirectScattering.lean`](Papers/arxiv_2404_07763/DirectScattering.lean)):
  Proves unconditional existence and uniqueness for the transparent-boundary variational BVP Eq. (2.10) (`existsUnique_totalFieldBVP`, Proposition 2.1), explicit propagating/evanescent splitting Eq. (2.8) (`rayleighExpansion_eq_propagating_add_evanescent`), real-analytic gluing of `scatteredField` onto $\{f(x) < y\}$, continuous zero boundary values for `totalField` on $\{f(x) \le y\}$ (`totalField_continuousOn`), Cauchy-data uniqueness across $\Gamma_h$ (`totalField_eq_on_maxStrip_of_eq_on_gammaH`), and non-vanishing on `gratingSlab f H` (`not_totalField_ae_eq_zero_on_slab`).
- **Multi-frequency inverse uniqueness** ([`InverseUniqueness.lean`](Papers/arxiv_2404_07763/InverseUniqueness.lean)):
  Formalizes Definition 3.1 spectral discreteness (`finite_layerDirichletSpectrum_on_Icc`, `finite_classicalDirichletSpectrum_pocket_on_Icc`), boundary transmission (`totalField_eq_on_maxClosure_of_eq_on_gammaH`), Case 1 and Case 2 contradiction lemmas (`absurd_layer_case`, `absurd_pocket_case`), and Proposition 3.2 (`inverse_uniqueness_superposed`, `inverse_uniqueness_superposed_on_Ioo`, `inverse_uniqueness_superposed_evanescent`) showing that near-field measurements on $\Gamma_h$ over $[\kappa_{\min}, \kappa_{\max}]$ at fixed angle $|\theta| < \pi / 2$ uniquely determine $f \in C^2_{\mathrm{per}}(0, \Lambda)$.
- **Reconstruction algorithm & numerical benchmarks** ([`Reconstruction.lean`](Papers/arxiv_2404_07763/Reconstruction.lean), [`NumericalExamples.lean`](Papers/arxiv_2404_07763/NumericalExamples.lean)):
  Formalizes truncated trigonometric Fourier series recovery (`fourierProfile`, `fourierCoeffCos_fourierProfile`, `fourierCoeffSin_fourierProfile`), continuous and discrete phase/phaseless objectives and exact Fréchet gradients (`hasFDerivAt_phaseDiscreteObjective`, `hasFDerivAt_phaselessDiscreteObjective`), Broyden family Hessian updates (`broydenMatrixUpdate`, symmetric positive definiteness preservation `broydenHessian_posDef_of_exactLineSearch`), discrete $\ell^2$ noise models (`noisyPhaseData`, `noisyPhaselessSquaredData`), and the Example 4.1 (`example41_numerical_witness`) and Example 4.2 (`example42_numerical_witness`) grating witnesses. Empirical PDE solver convergence curves and reconstruction plots in Section 4 are numerical experiments rather than mathematical theorems; the analytical properties of all Section 4 profiles, gradients, Broyden updates, and noise formulas are proved in full.

## Module Structure

| Module | Mathematical Role |
| :--- | :--- |
| [`Papers/arxiv_2404_07763.lean`](Papers/arxiv_2404_07763/) | Root module re-exporting the paper formalization |
| [`Geometry.lean`](Papers/arxiv_2404_07763/Geometry.lean) | Periodic grating profiles, domains, pockets, Case 1 / Case 2 dichotomy |
| [`IncidentField.lean`](Papers/arxiv_2404_07763/IncidentField.lean) | Superposed wave $u^{\mathrm{I}}$, DtN mismatch $\rho$, Eq. (2.4) disproof & repair |
| [`DirectScattering.lean`](Papers/arxiv_2404_07763/DirectScattering.lean) | BVP well-posedness (`Prop 2.1`), Rayleigh splitting, analytic fields, Cauchy continuation |
| [`InverseUniqueness.lean`](Papers/arxiv_2404_07763/InverseUniqueness.lean) | Layer & pocket Dirichlet spectral discreteness, inverse uniqueness (`Prop 3.2`) |
| [`Reconstruction.lean`](Papers/arxiv_2404_07763/Reconstruction.lean) | Fourier truncation, phase/phaseless gradients, Broyden SPD quasi-Newton updates |
| [`NumericalExamples.lean`](Papers/arxiv_2404_07763/NumericalExamples.lean) | Phase/phaseless noise bounds and Section 4 benchmark witnesses |
| [`PaperLib/Analysis/PDE/PeriodicGrating/`](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/Analysis/PDE/PeriodicGrating/) | Paper-independent periodic grating Sobolev spaces, DtN map, layer & classical Dirichlet spectrum, analytic gluing, boundary regularity, and Rellich uniqueness |

## Formalization Notes

Statement discrepancies and typographical notes observed when formalizing Jue Wang, Yujie Wang, Lei Zhang, and Enxi Zheng, *Near-field reconstruction of periodic structures with superimposed illumination* (`arXiv:2404.07763v1`, `paper2024R2.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Helmholtz Equation for $u^{\mathrm{I}}$ Across $\{y = H\}$ (Eq. (2.4), `paper2024R2.tex:145-147`)

- **Compiled statement (`arXiv:2404.07763v1`)**: Eqs. (2.1)–(2.4) (`paper2024R2.tex:119-147`) define the superposed incident field
  $$u^{\mathrm{I}}(x, y) = e^{\mathrm{i}\alpha x - \mathrm{i}\beta y} + e^{\mathrm{i}\widetilde{\alpha} x + \mathrm{i}\widetilde{\beta}|y - H|}, \qquad H > h > \max f, \quad \widetilde{\beta} = \mathrm{i}\sqrt{\widetilde{\alpha}^2 - \kappa^2} \quad (\kappa < |\widetilde{\alpha}|),$$
  and state $\Delta u^{\mathrm{I}}(x, y) + \kappa^2 u^{\mathrm{I}}(x, y) = 0$ in $\Omega_f = \{(x, y) \in \mathbb{R}^2 : 0 < x < \Lambda,\, y > f(x)\}$.
- **Discrepancy**: Because $H > h > f(x)$, the horizontal line $\{y = H\}$ lies inside $\Omega_f$. Across $\{y = H\}$, the factor $e^{-\sqrt{\widetilde{\alpha}^2 - \kappa^2}|y - H|}$ has one-sided vertical derivatives jumping by $-2\sqrt{\widetilde{\alpha}^2 - \kappa^2}\,e^{\mathrm{i}\widetilde{\alpha} x} \neq 0$, so $u^{\mathrm{I}}$ is neither pointwise differentiable on $\{y = H\}$ nor a weak distributional Helmholtz solution on $\Omega_f$ (distributionally, $(\Delta + \kappa^2) u^{\mathrm{I}} = -2\sqrt{\widetilde{\alpha}^2 - \kappa^2}\,e^{\mathrm{i}\widetilde{\alpha} x}\,\delta_{\{y = H\}}$).
- **Formal disproof and non-vacuity witness** (`Papers/arxiv_2404_07763/IncidentField.lean`, standard Lean axioms only):
  - Pointwise non-differentiability along $\{y = H\} \subset \Omega_f$: `Papers.arxiv_2404_07763.not_differentiableAt_superposedIncidentWave_at_H`.
  - Distributional failure of weak Helmholtz solvability on the cell $\Omega_f$ and full strip $\{y > f(x)\}$: `Papers.arxiv_2404_07763.not_isWeakHelmholtzOn_superposedIncidentWave_cell` and `Papers.arxiv_2404_07763.not_isWeakHelmholtzOn_superposedIncidentWave`.
  - Joint non-vacuity witness satisfying every standing assumption ($\Lambda = 2\pi$, $f(x) = \frac{1}{5}\cos x$, $h = 1$, $H = 2$, $\kappa = \frac{1}{2}$, $\theta = 0$, $n_0 = 1$): `Papers.arxiv_2404_07763.exists_superposedIncident_erratum_witness`.
- **Sharp repair**: On $\{y \neq H\}$, $u^{\mathrm{I}}$ is smooth (`ContDiffOn ℝ ⊤`) and satisfies $\Delta u^{\mathrm{I}} + \kappa^2 u^{\mathrm{I}} = 0$ pointwise (`Papers.arxiv_2404_07763.contDiffOn_superposedIncidentWave_ne_H`, `Papers.arxiv_2404_07763.superposedIncidentWave_helmholtz_ne_H`). Below the source plane ($y < H$), $u^{\mathrm{I}}$ is weak Helmholtz (`Papers.arxiv_2404_07763.isWeakHelmholtzOn_superposedIncidentWave_lt_H`), in particular on `gratingSlab f H` and on the truncated cell $\Omega_h$ since $h < H$ (`isWeakHelmholtzOn_superposedIncidentWave_gratingSlab`, `isWeakHelmholtzOn_superposedIncidentWave_gratingCell`), which suffices for the transparent-boundary formulation Eq. (2.10) and inverse uniqueness.

### 2. Periodicity Wording and Wavenumber Symbol (Proposition 3.2 and Eq. (2.8), `paper2024R2.tex:176, 320`)

- **Statement**: `paper2024R2.tex:320` describes $f, \tilde{f} \in C^2_{\mathrm{per}}(0, \Lambda)$ as "$2\pi$-periodic functions" in a section with general period $\Lambda > 0$ (Section 3.2 later specializes to $\Lambda = 2\pi$); `paper2024R2.tex:176` also prints $k$ instead of $\kappa$ in $E = \{n \in \mathbb{Z} : |\alpha_n| > k\}$.
- **Formalization**: `Papers.arxiv_2404_07763.inverse_uniqueness_superposed` and `Papers.arxiv_2404_07763.rayleighExpansion_eq_propagating_add_evanescent` are proved cleanly for arbitrary $\Lambda > 0$ and wavenumber $\kappa > 0$.

### 3. Phaseless Noise Normalization (Eq. (4.2), `paper2024R2.tex:480-484`)

- **Compiled formula**: Unlike the phase perturbation in Eq. (4.1) (`paper2024R2.tex:475-476`), the phaseless noise formula in Eq. (4.2) (`paper2024R2.tex:480-484`, where the source TeX reuses `\label{MD1}` for both Eqs. (4.1) and (4.2)) divides by $\|\vartheta\|_2^2$ rather than $\|\vartheta\|_2$:
  $$|u^{\mathrm{mes}}_{m,\delta}|^2 = |u^{\mathrm{mes}}_m|^2 + \delta \left(\frac{\|u^{\mathrm{mes}}\|_2^2}{\|\vartheta\|_2^2}\right)\vartheta_m.$$
- **Formalization note**: Formalized verbatim in `Papers.arxiv_2404_07763.noisyPhaselessSquaredData`, whose exact $\ell^2$ perturbation norm is $|\delta|\,\|u^{\mathrm{mes}}\|_2^2 / \|\vartheta\|_2$ (`Papers.arxiv_2404_07763.discreteL2NormReal_noisyPhaselessSquaredData_sub`), equaling $|\delta|\,\|u^{\mathrm{mes}}\|_2^2$ when $\|\vartheta\|_2 = 1$ (`Papers.arxiv_2404_07763.discreteL2NormReal_noisyPhaselessSquaredData_sub_of_norm_eq_one`).
