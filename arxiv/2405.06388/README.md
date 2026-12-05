# Formalization of *Recovery of transversely-isotropic elastic material parameters in induction motor rotors* (`arXiv:2405.06388v1`)

Lean 4 formalization of the analytical mathematical models, constitutive elasticity relations,
continuum and variational eigenvalue formulations, statistical optimization objectives, Ensemble
Kalman Inversion (EKI) recursions, and modal parameter-identifiability structure of
`arXiv:2405.06388v1`.

## Formalization Notes

The notes below record three typographical / convention discrepancies observed while formalizing the
compiled LaTeX source of Hanz M. Cheng, Tapio Helin, Ville-Petteri Manninen, Timo Holopainen,
Juha Jokinen, Samu Sorvari, and Andreas Rupp, *"Recovery of transversely-isotropic elastic
material parameters in induction motor rotors"*, `arXiv:2405.06388v1` (2024-05-10).

---

### 1. Poisson-Ratio Denominator Convention Between `eq:comp_tIsotropic` and `eq:cons_simp`

- **Compiled source location (`arXiv:2405.06388v1`)**: `ElectricEngine.tex`, Section 2.2.2,
  lines 454–464, together with `numerical_methods.tex`, Section 4,
  lines 148–164 (`\label{eq:cons_simp}`, `\input`ed at `ElectricEngine.tex` line 606).
- **Description**: In `eq:comp_tIsotropic`, the $(1, 3)$ and $(2, 3)$ off-diagonal entries of the
  transversely isotropic Voigt compliance matrix $\mathbf{\bar{S}}$ are printed as
  $-\nu_{xz} / E_z$ (with $(3, 1)$ and $(3, 2)$ entries $-\nu_{zx} / E_x$ and symmetry relation
  $\nu_{zx} / E_x = \nu_{xz} / E_z$). By contrast, Section 4 states the Arnold–Falk
  positive-semidefiniteness parameter constraints (`eq:cons_simp`) as
  $$E_x - \nu_{xz}^2 E_z \ge E_x \left|\frac{E_x}{2 G_{xy}} - 1\right| + \nu_{xz}^2 E_z, \qquad E_x - 4 G_{xy} \le 0,$$
  and evaluates them at the ground-truth rotor parameter vector
  $\mathbf{p}_{\mathrm{true}} = [2\times 10^{11}, 2\times 10^8, 7.6923\times 10^{10}, 5\times 10^8, 0.3]$,
  which corresponds to the standard engineering convention in which the $(1, 3)$ and $(2, 3)$
  compliance entries are $-\nu_{xz} / E_x$ (with reciprocity $\nu_{zx} / E_z = \nu_{xz} / E_x$).
  Because $E_x / E_z = 10^3$ at $\mathbf{p}_{\mathrm{true}}$, evaluating the literal matrix of
  `eq:comp_tIsotropic` (with $-\nu_{xz} / E_z$) at $\mathbf{p}_{\mathrm{true}}$ yields a matrix
  that is not positive semidefinite even though $\mathbf{p}_{\mathrm{true}}$ has strictly positive
  Young's and shear moduli and satisfies `eq:cons_simp` strictly.
- **Lean counterexample**: `Papers.arxiv_2405_06388.hasPositiveModuli_groundTruthParams`,
  `Papers.arxiv_2405_06388.satisfiesStrictPaperConstraint_groundTruthParams`,
  `Papers.arxiv_2405_06388.quadForm_neg_transIsoComplianceVoigtLiteral_groundTruthParams`, and
  `Papers.arxiv_2405_06388.not_posSemidef_transIsoComplianceVoigtLiteral_groundTruthParams` in
  `Papers/arxiv_2405_06388/ConstitutiveModel.lean` (evaluating the quadratic form at
  $v = (200, 200, 1, 0, 0, 0)^\top$).
- **Amended statements**: Under the standard $-\nu_{xz} / E_x$ compliance convention
  (`transIsoComplianceVoigt`), `eq:cons_simp` together with positive moduli guarantees positive
  semidefiniteness (`posSemidef_transIsoComplianceVoigt_of_satisfiesPaperConstraint`) and strict
  `eq:cons_simp` guarantees positive definiteness of both compliance and stiffness
  (`posDef_transIsoComplianceVoigt_of_satisfiesStrictPaperConstraint`,
  `posDef_transIsoStiffnessVoigt_of_satisfiesStrictPaperConstraint`, including at
  $\mathbf{p}_{\mathrm{true}}$ and across $E_x \in [2.36\times 10^9, 3.076\times 10^{11}]$). We
  also prove the exact necessary and sufficient quadratic conditions for both conventions
  (`posSemidef_transIsoComplianceVoigt_iff`, `posDef_transIsoComplianceVoigt_iff`, and
  `posSemidef_transIsoComplianceVoigtLiteral_iff`).

---

### 2. Factor of $1/2$ in the Multiplicative-Noise Maximum-Likelihood Cost (`eq:minimisation_approx`)

- **Compiled source location (`arXiv:2405.06388v1`)**: `numerical_methods.tex`, Section 3.1.1,
  lines 27–30.
- **Description**: Under the multiplicative Gaussian measurement model
  $\Lambda_i^\delta = (1 + \zeta_i)\Lambda_i$ with independent $\zeta_i \sim N(0, \delta^2)$
  ($\delta > 0$, $f(\mathbf{p})_i > 0$), each entry satisfies
  $\Lambda_i^\delta \mid \Lambda_i \sim N(\Lambda_i, \Lambda_i^2 \delta^2)$, whose joint negative
  log-likelihood is
  $$-\log \prod_{i=1}^N p\big(\Lambda_i^\delta \mid f(\mathbf{p})_i\big) = \sum_{i=1}^N \left(\frac{(f(\mathbf{p})_i - \Lambda_i^\delta)^2}{2 f(\mathbf{p})_i^2 \delta^2} + \log\big(f(\mathbf{p})_i\big)\right) + \frac{N}{2}\log(2\pi \delta^2).$$
  Equation `eq:minimisation_approx` writes
  $\sum_{i=1}^N \left(\frac{(f(\mathbf{p})_i - \Lambda_i^\delta)^2}{f(\mathbf{p})_i^2 \delta^2} + \log(f(\mathbf{p})_i)\right)$,
  omitting the factor of $1/2$ on the quadratic residual term (or equivalently a factor of $2$ on
  $\log(f(\mathbf{p})_i)$). Because $f(\mathbf{p})_i$ appears in both the mean and the variance,
  omitting the relative factor of $1/2$ alters the stationary point and the global minimizer.
- **Lean counterexample**: `Papers.arxiv_2405_06388.isMinOn_paperApproxCost_rayleigh`,
  `Papers.arxiv_2405_06388.isMaxOn_multNoiseLikelihood_rayleigh`,
  `Papers.arxiv_2405_06388.not_isMaxOn_multNoiseLikelihood_of_isMinOn_paperApproxCost`, and the
  5-parameter, 7-mode specialization
  `Papers.arxiv_2405_06388.rotor_five_seven_paperApproxCost_not_mle` in
  `Papers/arxiv_2405_06388/EnsembleKalman.lean`: for positive Rayleigh-scaled forward maps
  $f(\mathbf{p})_i = c_i p_0$ ($c_i > 0$) and positive observations $\Lambda_i^\delta = c_i y$
  ($y > 0$, $\delta > 0$), minimizing `eq:minimisation_approx` over $\{p_0 > 0\}$ uniquely yields
  $p_0 = \frac{-1 + \sqrt{1 + 2\delta^2}}{\delta^2} y$, whereas maximizing the joint Gaussian
  likelihood uniquely yields $p_0 = \frac{-1 + \sqrt{1 + 4\delta^2}}{2\delta^2} y$.
- **Formalized statement**: `Papers.arxiv_2405_06388.neg_log_multNoiseLikelihood` and
  `Papers.arxiv_2405_06388.isMaxOn_multNoiseLikelihood_iff_isMinOn_repairedMleCost` in
  `Papers/arxiv_2405_06388/EnsembleKalman.lean`, establishing exact equivalence between maximizing
  the joint Gaussian likelihood and minimizing `repairedMleCost` with the $1/2$ quadratic weight.

---

### 3. Outer Factor of $1/2$ Before $\mathrm{argmin}$ in `eq:EKI_mean`

- **Compiled source location (`arXiv:2405.06388v1`)**: `numerical_methods.tex`, Section 3.2,
  lines 76–81.
- **Description**: Equation `eq:EKI_mean` writes
  $$m_{n+1} = \frac{1}{2}\mathrm{argmin}_{\mathbf{p} \in S_0}\left\{\|\Gamma^{-1/2}(\bm{\Lambda}^\delta - f_n - Df_n(\mathbf{p} - m_n))\|^2 + \alpha_n \|\mathcal{C}_n^{-1/2}(\mathbf{p} - m_n)\|^2\right\} = m_n + \mathcal{C}_n Df_n^*\big(Df_n \mathcal{C}_n Df_n^* + \alpha_n \Gamma\big)^{-1}(\bm{\Lambda}^\delta - f_n),$$
  placing the conventional $1/2$ quadratic factor outside $\mathrm{argmin}$ rather than inside the
  minimized Tikhonov functional (cf. Iglesias & Yang, *Inverse Problems* 37(2):025008, 2021).
  Whenever $m_n \neq 0$ (such as $m_n = \mathbf{p}_{\mathrm{true}}$) and $\bm{\Lambda}^\delta = f_n$
  with $\mathcal{C}_n \succ 0$, $\Gamma \succ 0$, and $\alpha_n > 0$, the unique minimizer of the
  Tikhonov functional is $m_n$, agreeing with the Kalman update formula on the second line, whereas
  multiplying the $\mathrm{argmin}$ vector by $1/2$ gives $\frac{1}{2} m_n \neq m_n$.
- **Lean counterexample**: `Papers.arxiv_2405_06388.half_minimizer_ne_ekiTikhonovMeanStep` and
  the 5-parameter, 7-mode specialization
  `Papers.arxiv_2405_06388.rotor_five_seven_half_minimizer_ne_ekiTikhonovMeanStep` in
  `Papers/arxiv_2405_06388/EnsembleKalman.lean`.
- **Amended statements**: `Papers.arxiv_2405_06388.unique_isMinOn_ekiTikhonovObjective_univ`,
  `Papers.arxiv_2405_06388.unique_isMinOn_half_ekiTikhonovObjective_univ`, and the rank-deficient
  subspace generalizations `Papers.arxiv_2405_06388.unique_isMinOn_ekiTikhonovObjective_range`
  and `Papers.arxiv_2405_06388.unique_isMinOn_ekiTikhonovObjective_submodule` in
  `Papers/arxiv_2405_06388/EnsembleKalman.lean`.

## Source & Attribution

- **Title**: *Recovery of transversely-isotropic elastic material parameters in induction motor rotors*
- **Author(s)**: Hanz Martin Cheng, Tapio Helin, Ville-Petteri Manninen, Timo Holopainen, Juha Jokinen, Samu Sorvari, Andreas Rupp
- **Copyright**: Copyright © 2024 Hanz Martin Cheng, Tapio Helin, Ville-Petteri Manninen, Timo Holopainen, Juha Jokinen, Samu Sorvari, Andreas Rupp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.06388 (`arXiv:2405.06388v1`, 2024-05-10); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, constitutive equations, continuum PDE and variational eigenvalue
formulations, statistical inverse-problem objectives, Ensemble Kalman Inversion updates and
Tikhonov/Kalman moment identities, stopping/discrepancy criteria, and modal identifiability
results of `arXiv:2405.06388v1` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero additional axioms.

External numerical software experiments reported in the paper—namely proprietary COMSOL
Multiphysics 3D finite-element mesh discretizations and eigenvalue solves (Section 2.3) and
empirical SciPy SLSQP / L-BFGS-B / trust-region and Monte Carlo EKI simulation tables and plots
(Sections 3.1.2, 4, and Appendix A)—are numerical software benchmarks rather than analytical
propositions and are outside the formalized scope. The analytical ingredients underlying Section 4
(compliance positive-(semi)definiteness bounds around $\mathbf{p}_{\mathrm{true}}$, $E_x$
admissibility intervals, Poisson-ratio sensitivity suppression for $E_z \ll E_x$, 60-member
ensemble properties on $(0.5\mathbf{p}_{\mathrm{true}}, 1.5\mathbf{p}_{\mathrm{true}})$, and the
identifiability contrast between rigid modes, 4-mode / pure-bending data, and 7-mode bending +
torsional data) are formalized and proved.

Three minor typographical / convention discrepancies in the compiled preprint (`eq:comp_tIsotropic`
vs `eq:cons_simp`, the $1/2$ quadratic weight in `eq:minimisation_approx`, and the outer $1/2$
prefactor before $\mathrm{argmin}$ in `eq:EKI_mean`) are documented alongside Lean counterexamples
and amended theorems in `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2405_06388.lean`](Papers/arxiv_2405_06388/) — Top-level umbrella module exporting
  all four formalization modules.
- [`ConstitutiveModel.lean`](Papers/arxiv_2405_06388/ConstitutiveModel.lean) — **Section 2.2 & Section 4 parameter
  constraints**:
  - 3D Voigt stiffness/compliance duality (`hooke_voigt_stiff_iff_comp`,
    `hooke_tensor_stiff_iff_comp`) and block-diagonal Frobenius work characterizations
    (`posSemidef_orthotropicBlockMatrix_iff_frobenius`,
    `posDef_orthotropicBlockMatrix_iff_frobenius`).
  - Isotropic Hooke stress and compliance strain equivalence
    (`isotropic_stress_iff_compliance_strain`, `applyVoigtOperator_isotropicComplianceVoigt`),
    positive-(semi)definiteness bounds $-1 < \nu < 1/2$, full $O(3)$ rotational equivariance, and
    the incompressible limit $\nu \to (1/2)^-$ / $\lambda \to +\infty$.
  - Transversely isotropic 5-parameter model $\mathbf{p} = [E_x, E_z, G_{xy}, G_{xz}, \nu_{xz}]$,
    exact $z$-axis rotational-invariance characterization
    (`applyVoigtOperator_orthotropicBlockMatrix_cylToCartMatrix_comm_iff`), positive-definiteness
    and Arnold–Falk parameter constraints (`SatisfiesPaperConstraint`), and verification on
    $\mathbf{p}_{\mathrm{true}}$ and $E_x \in [2.36\times 10^9, 3.076\times 10^{11}]$.
- [`ElasticEigenvalueProblem.lean`](Papers/arxiv_2405_06388/ElasticEigenvalueProblem.lean) — **Sections 2.1 & 2.3
  elastodynamics, variational eigenvalue problem, and rigid-body modes**:
  - Three-component disjoint rotor domain $\Omega = \Omega_{\mathrm{c}} \cup \Omega_{\mathrm{s}}
    \cup \Omega_{\mathrm{r}} \subseteq \mathbb{R}^3$ with piecewise copper, structural steel, and
    transversely isotropic core stiffness (`RotorDomain`, `rotorVoigtStiffness`,
    `rotorStressField`).
  - Complex (`satisfiesComplexElastodynamics_timeHarmonic_iff`) and real standing-wave
    (`satisfiesElastodynamics_cos_smul_iff`) time-harmonic reductions to the spatial eigenvalue
    equation $\Lambda \rho \mathbf{u} + \nabla \cdot \bm{\sigma} = 0$ with $\Lambda = \omega^2$.
  - Weak symmetric mass and elastic bilinear forms (`rotorMassBilin`, `rotorElasticBilin`),
    Rayleigh quotient identity, spectral nonnegativity, and unit-mass normalization.
  - Six-dimensional rigid-body zero-eigenvalue space (`finrank_rigidBodySubspace = 6`), parameter
    independence at $\Lambda = 0$, the 3D $C^2$ Killing–Korn zero-strain converse on connected open
    domains (`strainField_eq_zero_on_iff_existsUnique_rigidBody`), and a concrete cylindrical
    three-material rotor model (`concreteRotorDomain`).
- [`EnsembleKalman.lean`](Papers/arxiv_2405_06388/EnsembleKalman.lean) — **Sections 3.1, 3.2, & 4.3 inverse problem
  objectives and Ensemble Kalman Inversion**:
  - Noiseless least-squares cost and neighborhood uniqueness under local injectivity
    (`unique_isMinOn_leastSquaresCost_of_injOn`).
  - Multiplicative Gaussian measurement law pushforward
    $\Lambda_i^\delta = (1 + \zeta_i)\Lambda_i \sim N(\Lambda_i, \Lambda_i^2 \delta^2)$
    (`map_multNoisyObs_eq_gaussianReal`), joint Gaussian negative log-likelihood identity, and
    repaired maximum-likelihood equivalence
    (`isMaxOn_multNoiseLikelihood_iff_isMinOn_repairedMleCost`).
  - Ensemble Kalman Inversion update (`ekiStep`, `ekiTrajectory`), positive definiteness and
    invertibility of the regularized sample innovation matrix, and nonlinear initial-ensemble
    subspace invariance (`ekiTrajectory_mem_ensembleSpan`).
  - Iterative Tikhonov variational optimality (`unique_isMinOn_ekiTikhonovObjective_univ`,
    `unique_isMinOn_ekiTikhonovObjective_submodule`), linearized sample and population Kalman
    mean/covariance recursions (`ensembleMean_ekiStep_linearized`,
    `ekiPopulationMean_and_cov_linearized`), and stopping / discrepancy criteria
    (`SatisfiesNoiselessStopping`, `SatisfiesDiscrepancyPrinciple`, `paramRelError`).
- [`SpectralRecoveryBridge.lean`](Papers/arxiv_2405_06388/SpectralRecoveryBridge.lean) — **Sections 2.2–2.3 & 3–4
  stiffness recovery, modal identifiability, and 60-member rotor EKI bridge**:
  - Closed-form transversely isotropic stiffness entries and explicit left-inverse parameter
    recovery (`recoverTransIsoParams_transIsoStiffnessVoigt`,
    `injOn_transIsoStiffnessVoigt_admissibleTransIsoSet`).
  - Modal Rayleigh forward map (`modalRayleighForward`), rigid-mode unidentifiability
    (`rigid_modes_unidentifiable`), out-of-plane shear unidentifiability without $xz/yz$ shear
    strains (`out_of_plane_shear_unidentifiable`), 4-mode linearized nullspace
    (`four_mode_linearized_nullspace`), 6-bending-mode non-injectivity vs 7-mode (3 bending pairs +
    1 torsional mode) global injectivity (`injOn_modalRayleighForward_sevenModeStrains`), and
    Poisson-ratio sensitivity suppression under $E_z / E_x = 10^{-3}$
    (`poisson_ratio_stiffness_sensitivity_bound`).
  - Explicit 60-member initial ensemble on $(0.5\mathbf{p}_{\mathrm{true}},
    1.5\mathbf{p}_{\mathrm{true}})$ (`benchmarkEnsemble60`) and unified end-to-end EKI/MLE
    satisfaction at $\mathbf{p}_{\mathrm{true}}$ (`rotor_benchmark_sixty_seven_end_to_end_bridge`).
