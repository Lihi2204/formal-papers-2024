# The Gaussian Free-Field as a Stream Function: Continuum Version of the Scale-by-Scale Homogenization Result (`arXiv:2404.00709`)

## Formalization Notes

### 1. Missing tilde in Eq. (35) (`7009527.tex`, Section 3, line 858)

- **Source location**: `7009527.tex`, Section 3, Step 2, Eq. (35) (lines 853–859), compared with the derived equation on lines 907–912.
- **Note**: Eq. (35) prints
  $$d \E | \tilde\sigma |^2 = \varepsilon^2 \E | \tilde\sigma |^2 \frac{ds}{2 \tilde\lambda^2} + 2 \varepsilon^2 \E \tilde\sigma \cdot J \tilde\phi \frac{ds}{\tilde\lambda} + \varepsilon^2 L^2 ds + \varepsilon^2 \E | \phi |^2 ds,$$
  printing `+ \varepsilon^2 \E | \phi |^2 ds` (without a tilde) in place of the proxy corrector term `+ \varepsilon^2 \E | \tilde\phi |^2 ds` obtained in the derivation immediately below (line 911; in the continuum setting of Section 1, only the proxy corrector $\tilde\phi$ is defined). In addition, in the derivation of Eq. (35) (lines 887 and 900), substituting $d\tilde\sigma = \varepsilon(d\sigma + \tilde\sigma^i\partial_i d\phi + d\psi\,\tilde\phi) + J\tilde\phi \frac{\varepsilon^2}{2\tilde\lambda}\,ds$ (Eq. (4)) into $2\tilde\sigma \cdot d\tilde\sigma$ yields $+\frac{\varepsilon^2}{\tilde\lambda}\mathbb{E}[\tilde\sigma \cdot J\tilde\phi]\,ds$, while $2\varepsilon^2\tilde\sigma^i\tilde\phi\cdot [d\psi\,\partial_i d\phi]$ with $[d\psi\,\nabla d\phi] = -\frac{1}{2\tilde\lambda}J\,ds$ (Eq. (20)) yields $-\frac{\varepsilon^2}{\tilde\lambda}\mathbb{E}[\tilde\sigma \cdot J\tilde\phi]\,ds$; these two cross-terms cancel identically.
- **Formalized discrepancy & amended statement**:
  - `Papers.arxiv_2404_00709.erratum_adda04_discrepancy` (`Papers/arxiv-2404.00709/GaussianShellWitness.lean`) proves that for any driver family satisfying the standing hypotheses and any $0 \le s \le t$, substituting an un-tilded field $\phi = 0$ into Eq. (35) leaves a discrepancy equal to $\int_s^t \varepsilon^2 \mathbb{E}|\tilde\phi_v|^2\,dv$.
  - `Papers.arxiv_2404_00709.proxyFluxCorrector_secondMoment_eq` (`Papers/arxiv-2404.00709/CorrectorSecondMoments.lean`) establishes the exact evolution identity
    $$\mathbb{E}|\tilde\sigma_t|^2 - \mathbb{E}|\tilde\sigma_s|^2 = \int_s^t \left(\frac{\varepsilon^2}{2\tilde\lambda(v)^2}\mathbb{E}|\tilde\sigma_v|^2 + \varepsilon^2 L(v)^2 + \varepsilon^2 \mathbb{E}|\tilde\phi_v|^2\right) dv,$$
    which yields the a priori bound $\mathbb{E}|\tilde\sigma_s|^2 \le 27\varepsilon^2 L(s)^2$ (`Papers.arxiv_2404_00709.proxyFluxCorrector_secondMoment_le`, Eq. (36)).

## Source & Attribution

- **Title**: *The Gaussian free-field as a stream function: continuum version of the scale-by-scale homogenization result*
- **Author(s)**: Peter Morfe, Felix Otto, Christian Wagner
- **Copyright**: Copyright © 2025 Peter Morfe, Felix Otto, Christian Wagner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00709 (`arXiv:2404.00709`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the continuum scale-by-scale stochastic homogenization analysis of Morfe, Otto, and Wagner (`arXiv:2404.00709`, `7009527.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In two spatial dimensions, a drift-diffusion process with divergence-free smooth Gaussian drift $b = \varepsilon J \nabla \psi$ exhibits borderline super-diffusive behavior. Introducing the logarithmic scale parameter $s = \ln L \in [0, \infty)$ ($L(s) = e^s$) and effective diffusivity proxy $\tilde\lambda(s) = \sqrt{1 + \varepsilon^2 s}$ solving $d\tilde\lambda = \frac{\varepsilon^2}{2\tilde\lambda}\,ds$, $\tilde\lambda|_{s=0} = 1$, the continuum proxy corrector $\tilde\phi$, proxy flux corrector $\tilde\sigma$, and residuum $f$ satisfy coupled Itô SDEs driven by stationary isotropic Gaussian white-noise shells on `MultiWienerSpace κ`.

The formalization covers all definitions, algebraic and quadratic-variation identities, SDE decompositions, moment estimates, and Proposition 1.1 (Eq. (40)) with explicit numerical constants:

- **Exact flux decomposition (Eq. (5), Eq. (9))**: Starting from the Helmholtz relation $\tilde\lambda \nabla d\phi + d\psi\,J = J \nabla d\sigma$ (Eq. (2)), stationarity/isotropy, and the quadratic-variation identification $[d\psi\,\nabla d\phi] = -J\,ds/(2\tilde\lambda)$ (Eq. (20)), $L^2$ Grönwall uniqueness for the homogeneous matrix SDE $dr = \varepsilon r \nabla d\phi$, $r|_{s=0} = 0$ establishes
  $$a_s(\mathrm{id} + \nabla\tilde\phi_s) = \tilde\lambda(s)\,\mathrm{id} + J\nabla\tilde\sigma_s + f_s \quad \text{a.s.}$$
- **Spectral-shell quadratic variations & corrector moment bounds (Eq. (30)–(39))**: For $0 \le \varepsilon^2 \le 1$ and all $s \ge 0$,
  $$\mathbb{E}|\tilde\phi_s|^2 \le 8\varepsilon^2 \frac{L(s)^2}{\tilde\lambda(s)^2}, \qquad \mathbb{E}|\tilde\sigma_s|^2 \le 27\varepsilon^2 L(s)^2, \qquad \mathbb{E}|\tilde\phi_s|^4 \le 9096\varepsilon^4 \frac{L(s)^4}{\tilde\lambda(s)^4}.$$
- **Residuum differential inequality (Eq. (22)) & Proposition 1.1 (Eq. (40))**: For $0 \le \varepsilon^2 \le 1$ and all $s \ge 0$,
  $$\mathbb{E}|f_s|^2 \le 6368\,\varepsilon^2 \tilde\lambda(s).$$
- **Concrete non-degeneracy witness**: An explicit four-mode continuum Gaussian shell driver model on `MultiWienerSpace (Fin 4)` at $\varepsilon = 1/2$ jointly satisfies all standing driver hypotheses (`IsHelmholtzDriver`, `IsStationaryIsotropicDriver`, `IsShellCovarianceDriver`, and $[d\sigma\,\nabla d\phi] = 0$) and realizes $\mathbb{E}[\psi_s^2] = s$ and $\mathbb{E}[\psi_s^4] = 3s^2$.

**Modeling scope & a priori estimate hypotheses**: Rather than constructing an infinite-dimensional stationary Gaussian random-field space over $\mathbb{R}^2$, the spatial differential operators ($\nabla$, $\Delta$, $\nabla^2$, $\nabla\partial_i$) on the white-noise shell increments and Itô processes are represented at a fixed spatial point via finite/countable multi-Brownian drivers on `MultiWienerSpace κ` (`Fin 2 → ℝ` and `Matrix (Fin 2) (Fin 2) ℝ`) linked by the paper's Helmholtz, stationarity, isotropy, and spectral-shell relations. Moreover, `residuum_secondMoment_bound` and the intermediate moment/decomposition theorems are formalized as **a priori estimates**: existence of solutions to the five coupled Itô SDE predicates (`IsProxyCorrectorSDE`, `IsGradProxyCorrectorSDE`, `IsProxyFluxCorrectorSDE`, `IsRotGradProxyFluxCorrectorSDE`, `IsResiduumSDE`) and their `MemLp`/`BrownianIntegrable` regularity hypotheses are taken as explicit assumptions rather than constructed in this package.

## Section-to-Module Mapping

| Source Section / Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Eq. (1), Eq. (6)), Section 3 (Eq. (24)) | `Papers/arxiv-2404.00709/GeometryAndAlgebra.lean` | `scaleL`, `effDiffProxy`, `rot90`, `vecNormSq`, `frobInner`, `frobNormSq`, `frobNormSq3`, `threeTensor_frobNormSq_eq` |
| Section 3 (Eq. (31), Eq. (36), Eq. (39), Eq. (40)) | `Papers/arxiv-2404.00709/ODEEstimates.lean` | `le_rpow_mul_add_integral_of_deriv_sub_le`, `integral_rpow_neg_three_halves_le`, `integral_div_mul_exp_le`, `integral_sq_div_mul_exp_le`, `integral_rpow_three_halves_mul_exp_le` |
| Section 1 (Eq. (2)), Section 2 (Eq. (13), Eq. (15)–(20)) | `Papers/arxiv-2404.00709/DriverCalculus.lean` | `covRate`, `IsHelmholtzDriver`, `helmholtz_trace_gradDφ_eq_zero`, `helmholtz_trace_gradDφ_mul_rot90`, `IsStationaryIsotropicDriver`, `covRate_dψ_gradDφ_eq`, `indist_zero_matrix_of_linear_sde` |
| Section 1 (Eq. (3)–(5), Eq. (7)), Section 2 (Eq. (8)–(12), Eq. (21)) | `Papers/arxiv-2404.00709/ResiduumSDE.lean` | `IsProxyCorrectorSDE`, `IsGradProxyCorrectorSDE`, `IsProxyFluxCorrectorSDE`, `IsRotGradProxyFluxCorrectorSDE`, `IsResiduumSDE`, `flux_ito_increment`, `residuum_discrepancy_homogeneous_sde`, `proxy_flux_decomposition_ae_eq` |
| Section 3 (Eq. (26)–(29), Eq. (33)–(34), Eq. (37)) | `Papers/arxiv-2404.00709/ShellQuadraticVariations.lean` | `IsShellCovarianceDriver`, `quadVar_gradDφ_eq`, `quadVar_gradDψ_eq`, `quadVar_gradPartialDφ_eq`, `quadVar_partialDφ_eq`, `quadVar_dφ_eq`, `quadVar_gradDσ_eq`, `quadVar_dσ_eq`, `psi_second_and_fourth_moment` |
| Section 3 (Itô expectation bridges & power-law ODE bounds) | `Papers/arxiv-2404.00709/ODEComparisonHelpers.lean` | `continuous_integral_of_isMultiItoProcess`, `integral_sub_eq_of_isMultiItoProcess`, `rpow_ode_integral_eq_bound`, `rpow_ode_integral_le_bound`, `integral_pow_seven_div_mul_exp_le` |
| Section 3, Steps 1–2 (Eq. (30)–(32), Eq. (35)–(36)) | `Papers/arxiv-2404.00709/CorrectorSecondMoments.lean` | `proxyCorrector_secondMoment_eq`, `proxyCorrector_secondMoment_le`, `proxyFluxCorrector_secondMoment_eq`, `proxyFluxCorrector_secondMoment_le` |
| Section 3, Step 3 (Eq. (38)–(39)) | `Papers/arxiv-2404.00709/CorrectorFourthMoment.lean` | `proxyCorrector_fourthMoment_le`, `proxyCorrector_fourthMoment_bound` |
| Section 3 (Eq. (22)–(23), Eq. (40)) & Section 1 (Proposition 1.1) | `Papers/arxiv-2404.00709/ResiduumMomentEstimate.lean` | `residuum_secondMoment_le`, `residuum_secondMoment_bound` |
| Section 2–3 (non-degeneracy witness & Eq. (35) discrepancy) | `Papers/arxiv-2404.00709/GaussianShellWitness.lean` | `witness_isHelmholtzDriver`, `witness_isStationaryIsotropicDriver`, `witness_isShellCovarianceDriver`, `witness_covRate_dσ_gradDφ`, `witnessPsi_moments`, `erratum_adda04_discrepancy` |
| Entrypoint | `Papers/arxiv-2404.00709.lean` | Public re-export of all modules in `Papers.arxiv_2404_00709` |
