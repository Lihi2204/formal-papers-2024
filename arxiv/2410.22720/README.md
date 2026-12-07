# Formalization of `arXiv:2410.22720v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Amplitude Expansion Phase Field Crystal (APFC) Modeling based Efficient Dislocation Simulations using Fourier Pseudospectral Method** (`arXiv:2410.22720v3`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Amplitude Expansion Phase Field Crystal (APFC) Modeling based Efficient Dislocation Simulations using Fourier Pseudospectral Method*
- **Author(s)**: Xinyi Wei, Yangshuai Wang, Kai Jiang, Lei Zhang
- **Copyright**: Copyright © 2025 Xinyi Wei, Yangshuai Wang, Kai Jiang, Lei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22720 (`arXiv:2410.22720v3`); DOI: https://doi.org/10.1007/s10915-026-03376-8; *Journal of Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Every mathematical definition, model derivation, analytical theorem, remark, example, and numerical-scheme derivation from the source preprint (Sections 2–4 and Appendices A–C) is formalized in Lean 4, including:
  - Bravais and reciprocal lattice duality (Appendix A),
  - PFC/APFC energies, envelope operators, variational derivations, and energy dissipation (Section 2, Appendix B.1),
  - QDRG mode projection, unit-cell / long-wavelength error estimates (Remarks 1 & 2, Appendix B.3), and 2D triangular / 3D BCC equilibrium amplitudes (Example 1, Appendix B.2),
  - Local-in-time existence and joint space-time real analyticity on $\mathbb{R}^d \times (0, T_*)$ via weighted Wiener algebras and complex-time Duhamel semigroups (Theorem 2.1), together with the characteristic $\{t = 0\}$ obstruction, unconditional proof of Assumption 1 (`ApfcPosTimeAnalytic`) in the linear dissipative and crystalline equilibrium regimes, and finite-time blow-up for $v < 0$ (Remark 3, Assumption 1),
  - Fourier pseudospectral discretization, semi-implicit time stepping, exponential $L^2$ trigonometric interpolation convergence (Theorem 3.1), Parseval error identities, and quadrupole-dislocation shear initial data (Section 3, Section 4),
  - Moore–Penrose displacement inversion, phase-gradient strain fields, core-regularized continuum dislocation stress/strain equilibrium, and $O(r^{-1})$ far-field decay (Sections 4.1.2 & 4.2.2),
  - Conforming $\mathbb{P}_1$ finite element space, mixed second-order splitting, real-imaginary $2M$-component PDE decomposition, Newton-linearized $4 \times 4$ block operator, and $\nabla(A^2)$ adaptivity indicator (Appendix C).
- **Statement repairs and empirical tables/plots**: Twelve printed statement discrepancies uncovered during formalization (such as the $\{t = 0\}$ characteristic-surface condition in Theorem 2.1, solution-dependence of constants in Theorem 3.1, the resonant BCC cubic monomial in Example 1, sign/normalization/prefactor misprints, and metastability vs. global minimality in Appendix B.2) are documented with compiling Lean counterexamples and repaired theorems in [Formalization Notes](#formalization-notes). Empirical numerical runtime tables (Tables 1 and 2) and experimental simulation figures are empirical benchmarks outside the scope of mathematical theorem formalization, while the underlying lattice geometries, quadrupole-shear initial fields, and Parseval error identities are formalized.

## Module Map

### Paper Modules (`Papers.arxiv_2410_22720`)

- [`Papers/arxiv_2410_22720.lean`](Papers/arxiv_2410_22720/): Root umbrella module re-exporting all nine paper submodules.
- [`Defs.lean`](Papers/arxiv_2410_22720/Defs.lean): Bravais/reciprocal lattice duality (`bravaisVec`, `reciprocalBasisVec`, `reciprocalVec`), PFC parameters (`PfcCoefficients`, `benchmarkPfc`, `pfcEnergy`, `pfcChemPotential`), APFC fields and envelope operators (`apfcDensity`, `amplitudeSq`, `apfcSigmaOp`, `apfcLinOp`), crystal symmetry interface (`CrystalSymmetry`, `apfcEnergy`, `apfcVarDeriv`, `apfcRhs`, `IsApfcSolutionOn`), and concrete 2D triangular (`triWavevec`, `triCrystalSymmetry`) and 3D BCC (`bccWavevec`, `bccUnitWavevec`, `bccSymmetryPotential`, `bccCrystalSymmetry`) configurations.
- [`DislocationElasticity.lean`](Papers/arxiv_2410_22720/DislocationElasticity.lean): Elastic displacement modulation (`displacedAmplitude`), Moore–Penrose least-squares displacement inversion (`phaseMap`, `reconstructedDisplacement`, `moorePenroseInverse_phaseMap_triWavevec`, `moorePenroseInverse_phaseMap_bccUnitWavevec`, `moorePenroseInverse_phaseMap_bccWavevec`), polar/arctangent phase derivatives (`linearizedStrain`, `fderiv_phase_polar_eq`, `tri_strain_xx`, `tri_strain_yy`, `tri_strain_xy`, `bcc_strain_yz`), core-regularized continuum edge-dislocation stress (`regDislocationStress2D`, `regDislocationStress2D_div_free`), Hooke strain (`planeStressHooke`, `hookeStrain2D`, `isotropicHooke3D`), global smoothness (`contDiff_hookeStrain2D`), and sharp $\Theta(r^{-1})$ far-field decay (`hookeStrain2D_far_field_decay`, `hookeStrain2D_ray_lower_bound`).
- [`VariationalModel.lean`](Papers/arxiv_2410_22720/VariationalModel.lean): Envelope Laplacian identities (`laplacian_mul_exp_I_inner`, `laplacian_conj_mul_exp_neg_I_inner`, `laplacian_apfcDensity_coe_complex`), expanded energy identities (`apfcEnergy_expanded_eq`), Gateaux consistency (`IsGateauxConsistent`, `hasDerivAt_triCrystalSymmetry_symPotential`, `hasDerivAt_bccCrystalSymmetry_symPotential`), periodic self-adjointness (`integral_torusBox_apfcSigmaOp_mul_conj`), functional Gateaux derivative (`hasDerivAt_apfcEnergy_torusBox`), and APFC energy dissipation (`hasDerivAt_apfcEnergy_along_apfcRhs`, `hasDerivAt_apfcEnergy_of_isApfcSolutionOn`).
- [`EquilibriumAmplitude.lean`](Papers/arxiv_2410_22720/EquilibriumAmplitude.lean): Unit-cell and Bravais-cell integrals (`cellCube`, `bravaisUnitCell`, `integral_bravaisUnitCell_reciprocalVec`), QDRG mode projection (`qdrg_mode_projection_torusBox`), Remarks 1 and 2 (`cellAverage_oscillatory_error_lip`, `cellAverage_oscillatory_error_fderiv`, `tendsto_cellAverage_sigmaOp_longWavelength`), and equilibrium amplitude polynomials and minimality characterizations (`triEquilibriumPoly`, `bccEquilibriumPoly`, `triEquilibriumAmp`, `bccEquilibriumAmp`, `triEquilibriumAmp_isGlobalMin_iff`, `bccEquilibriumAmp_isGlobalMin_benchmarkPfc`).
- [`WienerAlgebra.lean`](Papers/arxiv_2410_22720/WienerAlgebra.lean): Exponentially weighted Wiener algebras $\ell^1_\sigma(\mathbb{Z}^d)$ (`freqL1Norm`, `WienerSummable`, `wienerNorm`), discrete convolution Banach algebra (`modeConv`, `wienerNorm_modeConv_le`), termwise `apfcSigmaOp` multipliers (`apfcSigmaSymbol`, `apfcSigmaOp_fourierEval`), and space-time real analyticity of holomorphic Fourier mode series (`analyticOnNhd_spacetime_fourierEval`).
- [`ParabolicSemigroup.lean`](Papers/arxiv_2410_22720/ParabolicSemigroup.lean): Polynomial Wirtinger symmetry predicates (`PolynomialSymmetry`, `polynomialSymmetry_tri`, `polynomialSymmetry_bcc`), fourth-order dissipative multipliers (`apfcDecayRate`), and complex right half-disk Duhamel contraction constructing short-time holomorphic mode trajectories (`exists_apfc_holomorphic_modes`).
- [`AnalyticRegularity.lean`](Papers/arxiv_2410_22720/AnalyticRegularity.lean): Repaired Theorem 2.1 (`apfc_local_spacetime_analytic`, `apfc_local_spacetime_analytic_tri`, `apfc_local_spacetime_analytic_bcc`), characteristic $\{t = 0\}$ principal symbol and non-analyticity counterexamples (`apfc_initial_surface_characteristic`, `apfc_not_spacetime_analytic_at_zero`, `apfc_no_analytic_solution_across_zero`), Assumption 1 (`ApfcPosTimeAnalytic`, `apfcPosTimeAnalytic_of_linear_dissipative`, `triEquilibriumSol_isApfcSolutionOn`, `bccEquilibriumSol_isApfcSolutionOn`), and negative-$v$ blow-up (`blowupSol_isApfcSolutionOn`, `blowupSol_tendsto_atTop`, `blowupSol_no_classical_extension`).
- [`PseudospectralScheme.lean`](Papers/arxiv_2410_22720/PseudospectralScheme.lean): Transformed reciprocal plane waves and spectral calculus (`spectralDof_card`, `transformedSpectralSum`, `fderiv_transformedSpectralSum_apply`, `laplacian_transformedSpectralSum_apply`, `apfcSigmaOp_sq_transformedSpectralSum`), semi-discrete mode projection (`discreteFourierCoeff_apfcRhs_spectralSum`), semi-implicit reciprocal-space updates and A-stability (`apfcSemiImplicitStep`, `semiImplicit_step_iff`, `norm_apfcSemiImplicitStep_zero_le`), exponential $L^2$ interpolation convergence (`apfc_trigonometricInterpolant_l2_exp_decay`), Parseval identities (`l2_norm_sq_spectralSum_sub`), and quadrupole-shear initial data (`shearDisplacement2D`, `shearDisplacement3D`, `fderiv_shearDisplacement2D_slab`, `fderiv_shearDisplacement3D_slab`).
- [`MixedFiniteElement.lean`](Papers/arxiv_2410_22720/MixedFiniteElement.lean): Conforming $\mathbb{P}_1$ finite element space (`piecewiseAffineSpace`), mixed second-order APFC system (`mixedApfcRhs`, `MixedApfcSolutionOn`, `isApfcSolutionOn_iff_exists_mixedApfcSolutionOn`), real-imaginary splitting (`RealMixedApfcSolutionOn`, `mixedApfcSolutionOn_iff_realMixedApfcSolutionOn`), Newton-linearized $4 \times 4$ semi-implicit block operator (`femBlockOp`, `femRhsVec`, `hasDerivAt_femCubic_re`, `hasDerivAt_femCubic_im`, `femBlockOp_eq_femRhsVec_iff`), and $\nabla(A^2)$ adaptivity gradient (`fderiv_amplitudeSqField_apply`).

### Supporting Library Module (`NumericalAnalysis`)

- [`PaperLib/NumericalAnalysis/Approximation/TrigonometricInterpolation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/TrigonometricInterpolation.lean): Multivariate trigonometric interpolation on the uniform $N^d$ torus grid (`freqBox`, `freqMod`, `freqQuot`, `torusBox`, `IsTwoPiPeriodic`, `torusGridPoint`, `discreteTorusInner`), discrete/continuous orthogonality and Parseval identity (`discreteTorusInner_planeWave`, `integral_torusBox_norm_sum_planeWave_sq`), Poisson aliasing formula and $L^2$/uniform aliasing bounds (`discreteFourierCoeff_eq_tsum_torusFourierCoeff`, `l2Error_trigonometricInterpolant_le_two_tsum`, `trigonometricInterpolant_nyquist_alias`), and exponential Fourier decay and spectral convergence for periodic real-analytic functions (`exists_torusFourierCoeff_exp_decay_of_analytic`, `exists_l2_trigonometricInterpolant_exp_bound`).

## Source Correspondence Summary

| Paper Location | Mathematical Content | Main Lean Declaration(s) |
| :--- | :--- | :--- |
| Appendix A | Bravais/reciprocal lattice duality & periodicity | `bravaisVec`, `reciprocalBasisVec`, `inner_reciprocalVec_bravaisVec`, `planeWave_periodic_bravaisVec` |
| Section 2 | PFC/APFC energies, envelope operators, PDE | `pfcEnergy`, `apfcDensity`, `apfcSigmaOp`, `apfcLinOp`, `apfcEnergy`, `apfcVarDeriv`, `IsApfcSolutionOn` |
| Eq. (5) (Section 2) | Envelope Laplacian identity (repaired conjugate sign) | `laplacian_apfcDensity_coe_complex`, `apfcPrintedLaplacian_ne_laplacian` |
| Remark 1 & Appendix B.3 | QDRG cell-average oscillatory $O(\varepsilon)$ error | `cellAverage_oscillatory_error_lip`, `cellAverage_oscillatory_error_fderiv` |
| Remark 2 & Appendix B.3 | Long-wavelength vanishing of $\Delta + 2i \bm{k}_j\cdot\nabla$ | `tendsto_cellAverage_sigmaOp_longWavelength`, `qdrg_mode_projection_torusBox` |
| Theorem 2.1 (Section 2) | Local space-time real analyticity on $t \in (0, T_*)$ | `apfc_local_spacetime_analytic`, `apfc_initial_surface_characteristic`, `apfc_no_analytic_solution_across_zero` |
| Remark 3 & Assumption 1 (Section 2) | Global $t > 0$ analyticity (linear/equilibrium) & $v < 0$ blow-up | `ApfcPosTimeAnalytic`, `apfcPosTimeAnalytic_of_linear_dissipative`, `blowupSol_no_classical_extension` |
| Example 1 & Appendix B.1.1 | 2D triangular & 3D BCC wavevectors and potentials | `triCrystalSymmetry`, `bccCrystalSymmetry`, `hasDerivAt_bccCrystalSymmetry_symPotential`, `bccLiteralPrintedPotential_deriv_ne` |
| Appendix B.1 | Functional Gateaux derivative & energy dissipation | `hasDerivAt_apfcEnergy_torusBox`, `hasDerivAt_apfcEnergy_of_isApfcSolutionOn` |
| Appendix B.2 | Equilibrium polynomials and $\phi_0$ minimality | `triEquilibriumAmp_isGlobalMin_iff`, `triEquilibriumAmp_not_globalMin_benchmarkPfc`, `bccEquilibriumAmp_isGlobalMin_benchmarkPfc` |
| Section 3 | Grid inner product, DFT/FFT scheme, semi-implicit step | `spectralDof_card`, `fderiv_transformedSpectralSum_apply`, `discreteFourierCoeff_apfcRhs_spectralSum`, `apfcSemiImplicitStep`, `norm_apfcSemiImplicitStep_zero_le` |
| Theorem 3.1 (Section 3.2.1) | Exponential $L^2$ spectral convergence (solution-dependent) | `apfc_trigonometricInterpolant_l2_exp_decay`, `no_solution_independent_trigonometricInterpolant_bound` |
| Sections 4.1–4.2 | Parseval error identity & quadrupole shear initial data | `l2_norm_sq_spectralSum_sub`, `shearDisplacement2D`, `shearDisplacement3D`, `fderiv_shearDisplacement2D_slab`, `fderiv_shearDisplacement3D_slab` |
| Sections 4.1.2 & 4.2.2 | Moore–Penrose displacement, strain, Cai stress, $\Theta(r^{-1})$ decay | `moorePenroseInverse_phaseMap_triWavevec`, `moorePenroseInverse_phaseMap_bccWavevec`, `tri_strain_xy`, `bcc_strain_yz`, `regDislocationStress2D_div_free`, `hookeStrain2D_far_field_decay`, `hookeStrain2D_ray_lower_bound` |
| Appendix C | $\mathbb{P}_1$ FEM, mixed splitting, Newton $4\times 4$ block system | `piecewiseAffineSpace`, `isApfcSolutionOn_iff_exists_mixedApfcSolutionOn`, `mixedApfcSolutionOn_iff_realMixedApfcSolutionOn`, `femBlockOp_eq_femRhsVec_iff`, `fderiv_amplitudeSqField_apply` |

## Formalization Notes

This section records mathematical statement discrepancies and typographical inaccuracies identified in `arXiv:2410.22720v3` (*Amplitude Expansion Phase Field Crystal (APFC) Modeling based Efficient Dislocation Simulations using Fourier Pseudospectral Method*, Xinyi Wei, Yangshuai Wang, Kai Jiang, Lei Zhang, DOI `https://doi.org/10.1007/s10915-026-03376-8`) during formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Each item below is strictly witnessed by a compiling, `sorry`-free Lean 4 counterexample theorem in `namespace Papers.arxiv_2410_22720` and a repaired formalization matching the mathematical intent of the paper. No item reflects Lean totalization conventions or omitted implicit regularity assumptions.

---

### 1. Conjugate Advection Sign in Envelope Laplacian — Eq. (5) (Section 2)

- **Printed statement**:
  $$\nabla^2 n = \sum_j e^{i \bm{k}_j \cdot \bm{r}}(\nabla^2 + 2i \bm{k}_j \cdot \nabla - |\bm{k}_j|^2)\eta_j + \sum_j e^{-i \bm{k}_j \cdot \bm{r}}(\nabla^2 + 2i \bm{k}_j \cdot \nabla - |\bm{k}_j|^2)\eta_j^*.$$
- **Discrepancy**: In the second (conjugate) sum, differentiating $\eta_j^*(\bm{r}) e^{-i \bm{k}_j \cdot \bm{r}}$ gives $\nabla^2(\eta_j^* e^{-i\bm{k}_j\cdot\bm{r}}) = e^{-i\bm{k}_j\cdot\bm{r}}(\nabla^2 - 2i\bm{k}_j \cdot \nabla - |\bm{k}_j|^2)\eta_j^* = (e^{i\bm{k}_j\cdot\bm{r}}\mathcal{L}_j \eta_j)^*$. Using $+2i\bm{k}_j\cdot\nabla$ in the conjugate term breaks conjugate symmetry and yields a non-real value.
- **Lean witness**: `Papers.arxiv_2410_22720.apfcPrintedLaplacian_ne_laplacian` (`VariationalModel.lean`) constructs the smooth 1D envelope $\eta_0(r) = r_0$ with $k_0 = e_0$, showing that `apfcPrintedLaplacian` evaluates at $r = 0$ to $4i$ (`im = 4 ≠ 0`), disagreeing with $\Delta(\mathrm{apfcDensity}\ k\ 0\ \eta)(0) \in \mathbb{R}$.
- **Repair**: `Papers.arxiv_2410_22720.laplacian_conj_mul_exp_neg_I_inner` and `Papers.arxiv_2410_22720.laplacian_apfcDensity_coe_complex` use the conjugate operator $(\mathcal{L}_j \eta_j)^* = (\Delta - 2i \bm{k}_j \cdot \nabla - \|\bm{k}_j\|^2)\eta_j^*$.

---

### 2. Characteristic Initial Hyperplane $\{t = 0\}$ in Theorem 2.1 and Assumption 1 (Section 2)

- **Printed statement**: Section 2 invokes the Cauchy–Kovalevskaya theorem to state that if the APFC coefficients and initial data are real analytic and "non-characteristic", then the solution $\eta_j$ is real analytic in space and time locally in time (and Assumption 1 posits space-time real analyticity for any $t > 0$ under non-characteristic analytic initial data).
- **Discrepancy**: For the fourth-order parabolic operator $\partial_t + \|\bm{k}_j\|^2 B_x (\Delta + 2i \bm{k}_j \cdot \nabla)^2$, the principal symbol in space-time covector $(\xi, \tau) \in \mathbb{R}^d \times \mathbb{R}$ is $\|\bm{k}_j\|^2 B_x \|\xi\|^4$. On the initial hyperplane $\{t = 0\}$ (normal covector $(0, 1)$), the principal symbol vanishes identically regardless of the initial data $\eta_0$: $\{t = 0\}$ is *always* characteristic, so the Cauchy–Kovalevskaya theorem does not apply. Moreover, even for $2\pi$-periodic entire real-analytic initial data, solutions to the parabolic APFC system need not be jointly real-analytic in $(r, t)$ at $t = 0$ (the standard Gevrey-4 obstruction).
- **Lean witnesses**:
  - `Papers.arxiv_2410_22720.apfc_initial_surface_characteristic` (`AnalyticRegularity.lean`) proves `apfcPrincipalSymbol4 p k 0 1 = 0` for all $p$ and $k$.
  - `Papers.arxiv_2410_22720.apfc_not_spacetime_analytic_at_zero`, `apfc_spacetime_sol_not_analytic_at_zero`, and `apfc_no_analytic_solution_across_zero` (`AnalyticRegularity.lean`) construct explicit $2\pi$-periodic entire initial data `charCounterexampleInit` ($\sum_{k \ge 1} e^{-k} e^{i k x}$) for the linear dissipative APFC system ($B_0 = \gamma = v = 0$, $B_x = 1$, $k_0 = e_0$) and prove that its unique smooth solution `charCounterexampleSol` satisfies $\|\partial_t^n \eta(0, t)\| \ge e^{-k - r_k t} k^{4n}$ for all $k \ge 1$, hence cannot be real-analytic at $t = 0$ (and admits no jointly analytic continuation across $t = 0$).
- **Repair**: `Papers.arxiv_2410_22720.apfc_local_spacetime_analytic` (instantiated unconditionally in `apfc_local_spacetime_analytic_tri` and `apfc_local_spacetime_analytic_bcc`) proves via complex-time parabolic Duhamel semigroups in exponentially weighted Wiener spaces $\ell^1_\sigma(\mathbb{Z}^d)$ that for any $B_x \ge 0$, polynomial Wirtinger potential, and $2\pi$-periodic real-analytic initial data, there exists $T_* > 0$ and a classical periodic solution continuous on $\mathbb{R}^d \times [0, T_*)$ and jointly real-analytic in $(r, t)$ on the open positive time cylinder $\mathbb{R}^d \times (0, T_*)$. Assumption 1 (`ApfcPosTimeAnalytic`) is likewise stated on $\mathbb{R}^d \times (0, \infty)$.

---

### 3. Non-Resonant Cubic Monomial in the 3D BCC Potential $f^s_{\mathrm{bcc}}$ — Example 1 & Appendix B.1.1

- **Printed statement**:
  $$f^s_{\mathrm{bcc}} = -2\gamma(\eta_1^*\eta_2\eta_3 + \eta_2^*\eta_3\eta_5 + \eta_3^*\eta_1\eta_6 + \eta_4^*\eta_5^*\eta_6^* + \mathrm{c.c.}) + 6v(\eta_1\eta_3^*\eta_4^*\eta_5^* + \eta_2\eta_1^*\eta_5^*\eta_6^* + \eta_3\eta_2^*\eta_6^*\eta_4^* + \mathrm{c.c.}),$$
  paired with Wirtinger derivatives $\delta f^s_{\mathrm{bcc}} / \delta \eta_1^* = -2\gamma(\eta_2\eta_4 + \eta_3\eta_6^*) + \cdots$ in Example 1 and Appendix B.1.1.
- **Discrepancy**: For the BCC reciprocal vectors in Appendix B.1.1 ($\bm{k}_1 = (1,1,0)$, $\bm{k}_2 = (1,0,1)$, $\bm{k}_3 = (0,1,1)$, $\bm{k}_4 = (0,1,-1)$, $\bm{k}_5 = (1,-1,0)$, $\bm{k}_6 = (-1,0,1)$), the triad $(\bm{k}_1, \bm{k}_2, \bm{k}_3)$ is non-resonant ($\bm{k}_2 + \bm{k}_3 - \bm{k}_1 = (0,0,2) \neq \bm{0}$), whereas $\bm{k}_2 + \bm{k}_4 - \bm{k}_1 = \bm{0}$. Differentiating the printed term $\eta_1^* \eta_2 \eta_3$ with respect to $\eta_1^*$ would yield $\eta_2\eta_3$, contradicting the paper's own derivative $\eta_2\eta_4$.
- **Lean witnesses**: `Papers.arxiv_2410_22720.bccWavevec_resonant_triad_zero` (`Defs.lean`) proves `bccWavevec 1 + bccWavevec 3 - bccWavevec 0 = 0 ∧ bccWavevec 1 + bccWavevec 2 - bccWavevec 0 ≠ 0`. `Papers.arxiv_2410_22720.bccLiteralPrintedPotential_deriv_ne` and `bccLiteralPrintedPotential_deriv_ne_benchmarkPfc` (`VariationalModel.lean`) exhibit explicit complex amplitudes $(z, w)$ at which the directional derivative of the literal printed potential `bccLiteralPrintedPotential` disagrees with the printed Wirtinger gradient whenever $\gamma \neq 0$.
- **Repair**: `Papers.arxiv_2410_22720.bccSymmetryPotential` (`Defs.lean`) uses the resonant cubic monomial $\eta_1^* \eta_2 \eta_4$, matching all six derivative components in `bccSymmetryVarDeriv` (`hasDerivAt_bccCrystalSymmetry_symPotential`, `isGateauxConsistent_bccCrystalSymmetry`) while coinciding with the printed formula on equal real amplitudes (`bccLiteralPrintedPotential_const_eq`).

---

### 4. Discrete Inner-Product Normalization — Eq. (17) (Section 3.1)

- **Printed statement**: Section 3.1 defines $\langle u, v \rangle_N := \frac{1}{(2\pi N)^d} \sum_{\bm{r}_p \in \mathbb{T}_N^d} u(\bm{r}_p) v^*(\bm{r}_p)$, while Eq. (17) writes $\langle e^{i\bm{k}\cdot\bm{r}_p}, e^{i\bm{l}\cdot\bm{r}_p} \rangle_N = \sum_{\bm{r}_p \in \mathbb{T}_N^d} e^{i(\bm{k}-\bm{l})\cdot\bm{r}_p} = 1$ when $\bm{k} \equiv \bm{l} \pmod{N\mathbb{Z}^d}$.
- **Discrepancy**: Neither $(2\pi N)^{-d} \sum_{\bm{r}_p}$ nor the unnormalized sum $\sum_{\bm{r}_p}$ equals $1$ on $\bm{k} = \bm{l}$; the correct orthonormal discrete torus inner product has prefactor $N^{-d}$.
- **Lean witness**: `Papers.arxiv_2410_22720.printedGridInner_not_orthonormal` (`PseudospectralScheme.lean`) proves on $d = 1, N = 2$ for $u = \text{planeWave}\ 0 \equiv 1$ that both $(2\pi N)^{-1} \sum u u^*$ and $\sum u u^*$ are distinct from $1$, whereas `NumericalAnalysis.discreteTorusInner 2 u u = 1`.
- **Repair**: `NumericalAnalysis.discreteTorusInner` (`PaperLib/NumericalAnalysis/Approximation/TrigonometricInterpolation.lean`) uses the $N^{-d}$ normalization, yielding exact discrete orthogonality (`discreteTorusInner_planeWave_of_mem_freqBox`) and exact nodal interpolation (`trigonometricInterpolant_torusGridPoint`).

---

### 5. Missing Factor $i$ in Spectral Gradient — Eq. (25) (Section 3.2)

- **Printed statement**: $\nabla \eta_j \approx \sum_{\bm{k} \in K_N^d} (B\bm{k})\, \eta_{j_{\bm{k}}}(t)\, e^{i(B\bm{k})\cdot \bm{r}_p}$.
- **Discrepancy**: Differentiating $e^{i(B\bm{k})\cdot\bm{r}}$ produces $i(B\bm{k}) e^{i(B\bm{k})\cdot\bm{r}}$; the imaginary factor $i$ is omitted in Eq. (25), though the substituted PDE display immediately below uses $-(B\bm{k})^2 - 2\bm{k}_j \cdot (B\bm{k})$ matching $i^2 = -1$ from $2i\bm{k}_j \cdot \nabla$.
- **Lean witness**: `Papers.arxiv_2410_22720.printedSpectralGrad_ne_fderiv` (`PseudospectralScheme.lean`) evaluates the single-mode function $e^{i x_0}$ ($d = 1, N = 4, B = \mathrm{id}$) at $r = 0$ in direction $e_0$, showing the printed sum evaluates to $1$ whereas the true directional derivative is $i \neq 1$.
- **Repair**: `Papers.arxiv_2410_22720.fderiv_transformedSpectralSum_apply` includes the factor `Complex.I`.

---

### 6. Missing $-|\bm{k}_j|^2$ Factor on Projected Nonlinear Term — Eq. (26) (Section 3.2.1)

- **Printed statement**: Eq. (26) prints
  $$\frac{\partial \eta_{j_{\bm{k}}}}{\partial t} = -|\bm{k}_j|^2 \big[ B_0 + B_x\big(-(B\bm{k})^2 - 2\bm{k}_j \cdot (B\bm{k})\big)^2 \big]\eta_{j_{\bm{k}}}(t) + G_{\bm{k}}(\eta),$$
  and the semi-implicit discretization immediately following Eq. (26) likewise prints $+\tilde{G}_{\bm{k}}(\eta^{(n)})$.
- **Discrepancy**: In the preceding substituted PDE display, the overall prefactor $-|\bm{k}_j|^2$ multiplies *both* the linear differential part and $G_{\bm{k}}(\eta)$, and Eq. (27) properly restores $-\Delta t |\bm{k}_j|^2 \tilde{G}_{\bm{k}}(\eta^{(n)})$. Omitting $-|\bm{k}_j|^2$ on $G_{\bm{k}}(\eta)$ in Eq. (26) and the following semi-implicit equation conflicts with both Eq. (13) and Eq. (27).
- **Lean witness**: `Papers.arxiv_2410_22720.printedSemiDiscreteRhs_ne_projected` (`PseudospectralScheme.lean`) proves that for every wavevector $\bm{k}_j \in \mathbb{R}^d$ and every nonzero Fourier mode $G_k \neq 0$, the printed formula without $-|\bm{k}_j|^2$ differs from the exact projected APFC right-hand side (by $(1 + \|\bm{k}_j\|^2) G_k \neq 0$).
- **Repair**: `Papers.arxiv_2410_22720.discreteFourierCoeff_apfcRhs_spectralSum` and `apfcSemiImplicitStep` include $-|\bm{k}_j|^2$ (`semiImplicit_step_iff`).

---

### 7. Solution-Dependence of Constants $(C_{\mathrm{s}}, c)$ in Theorem 3.1 (Section 3.2.1)

- **Printed statement**: "There exist positive constants $C_{\mathrm{s}}$ and $c$, independent of $\eta_j$ and $N$, such that $\|I_N \eta_j(\cdot, T) - \eta_j(\cdot, T)\|_{L^2} \le C_{\mathrm{s}} e^{-c N}$."
- **Discrepancy**: Because the APFC equation is homogeneous/scale-invariant in linear regimes (and solutions with arbitrarily high spatial frequency or large amplitude can be constructed), the decay rate $c > 0$ (which depends on the analyticity strip width $\sigma$ of $\eta_j(\cdot, T)$) and the prefactor $C_{\mathrm{s}} > 0$ (which scales linearly with the amplitude of $\eta_j$) must depend on the solution $\eta_j$ and time $T$; they are uniform only in the mode index $j \in \{1, \dots, M\}$ and the grid size $N \ge 1$ for a fixed solution.
- **Lean witness**: `Papers.arxiv_2410_22720.no_solution_independent_trigonometricInterpolant_bound` (`PseudospectralScheme.lean`) constructs explicit rescaled Nyquist-mode solutions $A e^{-\mu t} e^{i x_0}$ ($N = 2$) of the linear dissipative 1D APFC equation ($B_0 = 0.02, B_x = 0.98, \gamma = v = 0, k_0 = 1$) whose $L^2$ interpolation error at any time $T$ exceeds any prescribed $C_{\mathrm{s}} e^{-2c}$.
- **Repair**: `Papers.arxiv_2410_22720.apfc_trigonometricInterpolant_l2_exp_decay` (and `apfc_trigonometricInterpolant_l2_exp_decay_of_slice`) proves existence of $C_{\mathrm{s}}, c > 0$ depending on $\eta$ and $T$ and uniform across all $j \in \mathrm{Fin}\ M$ and $N \ge 1$.

---

### 8. Missing Factor $1/2$ in 2D Triangular Shear Strain $\varepsilon_{xy}$ — Eq. (37) (Section 4.1.2)

- **Printed statement**:
  $$\varepsilon_{xy} = -\frac{\sqrt{3}}{3}\frac{\partial \varphi_1}{\partial y} + \frac{\sqrt{3}}{3}\frac{\partial \varphi_3}{\partial y} - \frac{1}{3}\frac{\partial \varphi_1}{\partial x} + \frac{2}{3}\frac{\partial \varphi_2}{\partial x} - \frac{1}{3}\frac{\partial \varphi_3}{\partial x}.$$
- **Discrepancy**: From $\bm{\varepsilon} = \frac{1}{2}[(\nabla \bm{u}) + (\nabla \bm{u})^T]$ (Eq. (32)) and the 2D Moore–Penrose displacement reconstruction (Eq. (35)), $\varepsilon_{xy} = \frac{1}{2}(\partial_y u_x + \partial_x u_y)$ carries an overall factor $1/2$ omitted in Eq. (37).
- **Lean witness**: `Papers.arxiv_2410_22720.triPrintedShearStrain_ne_linearizedStrain` (`DislocationElasticity.lean`) evaluates the simple shear $u(x, y) = (y, 0)$, proving `linearizedStrain u r 0 1 = 1/2` whereas the printed expression evaluates to $1 \neq 1/2$.
- **Repair**: `Papers.arxiv_2410_22720.tri_strain_xy` includes the $1/2$ factor.

---

### 9. Copy-Paste Misprint in $\sigma_{yy}/\sigma_0$ for Core-Regularized Dislocation Stress — Eq. (38) (Section 4.1.2)

- **Printed statement**: Eq. (38) prints $\sigma_{yy}/\sigma_0 = x(\zeta^2 + x^2 - y^2)$, identical to $\sigma_{xy}/\sigma_0 = x(\zeta^2 + x^2 - y^2)$.
- **Discrepancy**: In the Cai et al. (2006) non-singular continuum dislocation stress field, the normal component is $\sigma_{yy}/\sigma_0 = y(x^2 - y^2 - \zeta^2)$. Repeating the shear expression $x(\zeta^2 + x^2 - y^2)$ breaks the elastostatic equilibrium law $\partial_x \sigma_{yx} + \partial_y \sigma_{yy} = 0$.
- **Lean witness**: `Papers.arxiv_2410_22720.regDislocationPrintedStress_not_div_free` (`DislocationElasticity.lean`) evaluates $\partial_x \sigma_{yx} + \partial_y \sigma_{yy}^{\text{printed}}$ at $(2, 0)$ with $E = 2\pi, \nu = 0, b = 1, \zeta = 1$ and proves it is nonzero ($-3/25 \neq 0$).
- **Repair**: `Papers.arxiv_2410_22720.regDislocationStress2D` uses $\sigma_{yy}/\sigma_0 = y(x^2 - y^2 - \zeta^2)$, and `regDislocationStress2D_div_free` proves both $\partial_x \sigma_{xx} + \partial_y \sigma_{xy} = 0$ and $\partial_x \sigma_{yx} + \partial_y \sigma_{yy} = 0$ identically for all $\zeta \neq 0$ and $(x, y) \in \mathbb{R}^2$.

---

### 10. Wavevector Normalization in 3D BCC Displacement (Section 4.2.2)

- **Printed statement**: Section 4.2.2 prints $u_x = \frac{\sqrt{2}}{4}(\varphi_1 + \varphi_2 + \varphi_5 - \varphi_6)$ (and symmetrically for $u_y, u_z$) as the Moore–Penrose least-squares solution to $\varphi_j = \bm{k}_j \cdot \bm{u}(\bm{r})$.
- **Discrepancy**: Using the unnormalized BCC wavevectors $\bm{k}_1 = (1,1,0), \dots, \bm{k}_6 = (-1,0,1)$ of norm $\sqrt{2}$ defined in Appendix B.1.1, $(K^T K)^{-1} K^T = \frac{1}{4} K^T$, so the exact Moore–Penrose prefactor is $1/4$; the printed prefactor $\sqrt{2}/4$ corresponds to the unit-normalized wavevectors $\hat{\bm{k}}_j = \bm{k}_j / \sqrt{2}$.
- **Lean witness**: `Papers.arxiv_2410_22720.bccPrintedDisplacement_ne_single` (`DislocationElasticity.lean`) applies `bccPrintedDisplacement` (with $\sqrt{2}/4$) to the unnormalized `bccWavevec` phases of $u = e_0 = (1, 0, 0)$, yielding $(\sqrt{2}, 0, 0) \neq e_0$.
- **Repair**: `moorePenroseInverse_phaseMap_bccUnitWavevec` (`DislocationElasticity.lean`) proves exact inversion with prefactor $\sqrt{2}/4$ on `bccUnitWavevec`, while `moorePenroseInverse_phaseMap_bccWavevec` proves exact inversion with prefactor $1/4$ on `bccWavevec`.

---

### 11. Swapped Partial Derivatives in 3D BCC Shear Strain $\varepsilon_{yz}$ (Section 4.2.2)

- **Printed statement**:
  $$\varepsilon_{yz} = \frac{\sqrt{2}}{8}\left[\left(\frac{\partial \varphi_1}{\partial y} + \frac{\partial \varphi_3}{\partial y} + \frac{\partial \varphi_4}{\partial y} - \frac{\partial \varphi_5}{\partial y}\right) + \left(\frac{\partial \varphi_2}{\partial z} + \frac{\partial \varphi_3}{\partial z} - \frac{\partial \varphi_4}{\partial z} + \frac{\partial \varphi_6}{\partial z}\right)\right].$$
- **Discrepancy**: From the 3D BCC displacement formula in Section 4.2.2, the first bracket is $(4/\sqrt{2}) u_y$ and the second is $(4/\sqrt{2}) u_z$. Differentiating the $u_y$-combination with respect to $y$ and the $u_z$-combination with respect to $z$ computes $\frac{1}{2}(\partial_y u_y + \partial_z u_z) = \frac{1}{2}(\varepsilon_{yy} + \varepsilon_{zz})$ rather than $\varepsilon_{yz} = \frac{1}{2}(\partial_z u_y + \partial_y u_z)$.
- **Lean witness**: `Papers.arxiv_2410_22720.bccPrintedShearStrain_ne_linearizedStrain` (`DislocationElasticity.lean`) evaluates the pure shear $u(x, y, z) = (0, z, 0)$, proving `linearizedStrain u r 1 2 = 1/2` whereas the printed expression evaluates to $0 \neq 1/2$.
- **Repair**: `Papers.arxiv_2410_22720.bcc_strain_yz` swaps $\partial_y$ and $\partial_z$ to match $\frac{1}{2}(\partial_z u_y + \partial_y u_z)$.

---

### 12. Metastability vs. Global Minimality of the 2D Triangular Amplitude $\phi_0$ — Appendix B.2

- **Printed statement**: For the 2D triangular equilibrium energy polynomial $P_{\mathrm{tri}}(\phi) = \frac{45}{2}v \phi^4 - 4\gamma \phi^3 + 3B_0 \phi^2$, Appendix B.2 states that "the minimum value is obtained when $\phi_0 = (\gamma + \sqrt{\gamma^2 - 15 v B_0}) / (15 v)$".
- **Discrepancy**: While $\phi_0 = \mathrm{triEquilibriumAmp}\ p$ is a stationary point ($P_{\mathrm{tri}}'(\phi_0) = 0$) and a strict local minimum whenever $v > 0, \gamma \ge 0, 15 v B_0 < \gamma^2$, it is a *global* minimum on $\mathbb{R}$ if and only if $\gamma \ge 0 \land 135 v B_0 \le 8\gamma^2$. At the paper's numerical benchmark parameters (`benchmarkPfc`: $B_0 = 0.02, \gamma = v = 1/3$, Section 4.1.1), $135 v B_0 = 0.9 > 8/9 = 8\gamma^2$, so $P_{\mathrm{tri}}(0) = 0 < P_{\mathrm{tri}}(\phi_0)$: the positive root $\phi_0$ is a metastable local minimum rather than the global minimum on $\mathbb{R}$ (and for $\gamma < 0$, $\phi_0$ is never a global minimum). By contrast, at the same benchmark parameters, the 3D BCC root $\phi_0^{\mathrm{bcc}} = (2\gamma + \sqrt{4\gamma^2 - 45 v B_0}) / (45 v)$ *is* the unique global minimum on $\mathbb{R}$ ($405 v B_0 = 2.7 < 32/9$).
- **Lean witnesses**: `Papers.arxiv_2410_22720.triEquilibriumAmp_not_globalMin_benchmarkPfc`, `triEquilibriumAmp_not_globalMin_of_gamma_neg`, and `triEquilibriumAmp_isGlobalMin_iff` (`EquilibriumAmplitude.lean`), contrasted with `bccEquilibriumAmp_isGlobalMin_benchmarkPfc` and `bccEquilibriumAmp_isGlobalMin_iff`.
