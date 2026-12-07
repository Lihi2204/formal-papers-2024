# Current Fluctuations of a Self-Interacting Diffusion on a Ring (`arXiv:2406.15561v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Francesco Coghi, *Current fluctuations of a self-interacting diffusion on a ring*, `arXiv:2406.15561v4` (*J. Phys. A: Math. Theor.* 58 015002, 2025; `SIDRing_JPAResub.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

## Source & Attribution

- **Title**: *Current fluctuations of a self-interacting diffusion on a ring*
- **Author(s)**: Francesco Coghi
- **Copyright**: Copyright © 2024 Francesco Coghi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15561 (`arXiv:2406.15561v4`); DOI: https://doi.org/10.1088/1751-8121/ad9788; J. Phys. A: Math. Theor. 58 015002 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Notes

All declarations in `Papers/arxiv_2406_15561/` live inside `namespace Papers.arxiv_2406_15561` and build under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Analytical coverage**: Every analytical definition, reduction, theorem, inequality, and derivation in `SIDRing_JPAResub.tex` is formalized in Lean 4:
  - The ring SID model, periodic drift `F_ρ`, empirical occupation measure `ρ_t`, pathwise SDE predicate on filtered Brownian motion (with zero-coupling non-vacuity witness), current concentration `Ω_t → 0`, and extended 3D `(θ_t, α_{1,t}^φ, α_{2,t}^φ)` reduction (§2.1, §2.3, Appendix A).
  - Stationary Fokker–Planck current, zero-current theorem for positive diffusion `D > 0`, exponential Gibbs densities, stationary classification, and equilibrium equivalence for the non-autonomous flow (§2.2.1).
  - Linearization of the time-dependent Fokker–Planck operator around `(2π)^{-1}`, exact decoupling of the `k = ±1` modes from higher harmonics `|k| ≥ 2`, exponential decay of higher modes, and the sharp stability boundary `(c / D) cos φ ≥ -1/2` (§2.2.2, Appendix B).
  - Localization extrema, `O(2)` polar self-consistency via `Real.besselIRatio 0 (4cr/D)`, existence and uniqueness of the critical transition at `k_c = 2` (`c / D = 1/2`), monotonicity and limits of `orderParam`, and `√(2κ)` critical scaling (§2.2.2, Fig. 1).
  - Adiabatic approximation: non-vacuous pathwise process, reduction to rescaled Brownian motion, full Gärtner–Ellis large deviation principle (`I_a(ω) = ω^2 / (2D)`) and SCGF asymptotic variance `σ²_a = λ_a''(0) = D` for `α₁ = α₂ = 0`, Bloch–Fourier tridiagonal recurrence for general `(α₁, α₂)`, `(2N + 1) × (2N + 1)` matrix kernel/determinant recurrence, and exact `O(2)` conjugacy and current-law invariance (§2.3, §3.1, §4.1).
  - Extended level-2.5 rate functional: multidimensional Onsager–Machlup bridge, Radon–Nikodym algebraic collapse, periodic 1D integration by parts, reduction to `level25RateRingFinal`, strict Cauchy–Schwarz Brownian lower bound `ω^2 / (2D) ≤ I_{2.5}^{(SID)}[ρ, ω]` (strict unless `ρ` is a.e. constant), Gateaux Euler–Lagrange variation, normalized Lagrange multiplier repair `lagrangian25Repaired`, and Riccati characterization (§3.2.1–§3.2.3, §4.2).
  - Small-current perturbation theory: exact structural factorization through the first-order action residual, Goldstone rotational zero mode `ρ₀'`, homogeneous Wronskian basis, variation-of-parameters solution, boundary-periodicity constant `c1Exact`, unique zero-mean constant `c₀tilde`, even/odd parity symmetry, uniform fixed-point vanishing `ρ̃ = 0`, `O(ω^2)` rate expansion, `O(2)` invariance and Brownian bound for `σ²_c`, and ergodic ensemble-current collapse (§3.2.4–§3.2.5, §4.1–§4.2, Fig. 2).
  - Mean-field XY Hamiltonian, Kuramoto order parameter / mean-field drift bridge, `N → ∞` noiseless stationary Dean reduction to the ring Fokker–Planck equation, and discrete empirical occupation with i.i.d. standard Gaussian Euler–Maruyama increments (Appendices C–D).
- **Numerical and heuristic boundaries**: Several items in the source paper are numerical computations or formal physics heuristics rather than analytical theorems:
  - Formal Dirac-δ manipulations in Eq. (4) (`:154`), Eq. (41) (`:446`), and the formal time-scale separation / absolute-continuity ansatz in §3.2.2 are captured rigorously via pathwise occupation measures and the Onsager–Machlup / Radon–Nikodym `C¹` collapse (`omActionC1_eq_integral`, `radonNikodym_periodic_ibp_1d`).
  - Finite `n = 30` tridiagonal truncation plots (`Fig. 3`, `Fig. 4`), numerical root evaluation of `r`, numerical curves for `σ²_a` and `σ²_c` in the localized phase, and `10⁶`-trajectory Euler–Maruyama Monte Carlo histograms (`I_t(ω)`, `dt = 0.025`, `100`-node trapezoidal spatial quadrature) are represented through their exact algebraic/matrix recurrences, asymptotic/invariance theorems, and discrete stochastic increment theorems rather than floating-point simulation runs.
  - As noted in §4.1 (`:753`), the author explicitly leaves open an analytical proof that `σ²_a = σ²_c` and of the exact phase transition jump for `σ²_c` in the localized phase; we formalize all proved `O(2)` symmetries, positivity, and Brownian comparisons.
- **Carrier, domain, and indexing conventions**:
  - `IsRingSIDSolution` and `IsAdiabaticProcess` bundle `0 < D`, `ProbabilityTheory.IsBrownianReal W P`, adaptedness / measurability, pathwise `Continuous` trajectories (a.e.), and initial-value increment independence alongside the pathwise SDEs; `isRingSIDSolution_currentObservable_tendsto_zero` makes explicit the sublinear Brownian (`W_t / t → 0`) and Cesàro empirical-drift hypotheses.
  - `level25RateExtended` and `level25RateRingExtended` explicitly guard positivity/regularity/integrability and zero-divergence/constant-current conditions (returning `⊤` outside their admissible domain); `level25RateRing` and `level25RateRingFinal` take scalar constant currents `j, ω : ℝ` (finite divergence-free branch); `pertSolution_uniform_fixedPoint_eq_zero` makes explicit the noncritical condition `c / D ≠ 1 / 2`.
  - In Appendix D, `paperDiscreteEmpOcc` and `paperEulerMaruyamaStep` match the literal Eq. (123)–(124) formulas, while `discreteEmpOcc` and `eulerMaruyamaStep` use `(n + 1)`-node `Fin (n + 1)` indexing bridging cleanly to `ProbabilityTheory.eulerMaruyamaStep` (`eulerMaruyamaStep_eq_probabilityTheory`).
- **Source discrepancies**: Seventeen minor repairable sign, factor, or limit discrepancies in `SIDRing_JPAResub.tex` are catalogued in [Formalization Notes](#formalization-notes), each accompanied by a public standard-Lean-axioms disproof theorem and a sharp repaired formulation used in all downstream proofs.

## Module Map

| Module | Sections / Figures Covered | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2406_15561/Defs.lean) | Eqs. (1)–(125) (`:110–692`, `:1029–1077`) | `sidPotential`, `effectiveDrift`, `measureDrift`, `IsRingDensity`, `ringFPCurrent`, `ringFPOperator`, `gibbsDensity`, `paperGibbsDensity`, `empiricalOccupation`, `currentObservable`, `IsRingSIDSolution`, `IsAdiabaticProcess`, `tiltedGenerator`, `level25RateRingFinal`, `eulerLagrangeResidual`, `pertGExact`, `pertSolution`, `asymptoticVarianceC`, `xyHamiltonian`, `eulerMaruyamaStep` |
| [`FokkerPlanck.lean`](Papers/arxiv_2406_15561/FokkerPlanck.lean) | §2.1, §2.2.1, §2.3, App. A | `effectiveDrift_eq_trig`, `measureDrift_empiricalOccupation_eq`, `uniform_solves_fokkerPlanck`, `integral_ringFPCurrent_eq`, `current_eq_zero_of_pos_periodic`, `gibbsDensity_solves_fokkerPlanck`, `stationary_classification`, `nonautonomous_equilibrium_iff`, `exists_isRingSIDSolution_zeroCoupling`, `spatial_avg_effectiveDrift_eq`, `isRingSIDSolution_currentObservable_tendsto_zero`, `alpha1Phi_timeAvg_hasDerivAt`, `tendsto_extendedDrift3D_atTop`, `extendedFPOperator3DInf_eq_ringFPOperator` |
| [`LinearStability.lean`](Papers/arxiv_2406_15561/LinearStability.lean) | §2.2.2, App. B | `linearizedFPOp`, `linearization_around_uniform`, `linearizedFPOp_cexp_one`, `linearizedFPOp_cexp_other`, `firstModeAmplitude_solves_ode`, `higherModeAmplitude_solves_ode_and_decays`, `linearizedFP_fourierSeries_solves_pde`, `linearizedFP_higherModes_decay`, `linearStability_strict_iff`, `linearStability_nonstrict_iff`, `linearStability_boundary_counterexample` |
| [`PhaseDiagram.lean`](Papers/arxiv_2406_15561/PhaseDiagram.lean) | §2.2.2, Fig. 1 | `gibbsDensity_deriv_eq_zero_tan_iff`, `polar_selfConsistency_iff`, `selfConsistency_phi_zero_iff`, `unique_orderParam_phi_zero`, `selfConsistency_phi_pi_iff`, `orderParam`, `strictMonoOn_orderParam`, `tendsto_orderParam_nhdsGT_two`, `tendsto_orderParam_atTop`, `orderParam_sqrt_asymptotic`, `exists_distinct_stationary_gibbs_of_supercritical` |
| [`AdiabaticApproximation.lean`](Papers/arxiv_2406_15561/AdiabaticApproximation.lean) | §2.3, §3.1, §4.1 | `exists_isAdiabaticProcess_zeroMoments`, `adiabatic_zeroMoments_eq_brownian`, `adiabatic_zeroMoments_scgf`, `adiabatic_zeroMoments_asymptoticVariance`, `adiabatic_zeroMoments_rateFunction`, `adiabatic_zeroMoments_hasLDP`, `adiabatic_zeroMoments_concentration`, `tiltedGenerator_eigenproblem_iff_tridRec`, `truncatedTridiagMatrix_det_eq_zero_iff`, `truncatedTridiagMatrix_det_eq_add_two`, `tiltedGenerator_o2_eigenvalue_iff`, `isAdiabaticProcess_o2_reduction` |
| [`ExtendedLevel25.lean`](Papers/arxiv_2406_15561/ExtendedLevel25.lean) | §3.2.1–§3.2.2 Eqs. (41)–(52) (`:439–541`) | `markovCurrent`, `level25Integrand`, `level25RateExtended`, `level25Integrand_eq_covNormSq`, `auxDrift_eq_current_add_logDeriv_iff`, `omActionC1_eq_integral`, `radonNikodym_algebraic_step_520`, `radonNikodym_current_step_520`, `radonNikodym_pointwise_collapse`, `radonNikodym_periodic_ibp_1d` |
| [`VariationalEulerLagrange.lean`](Papers/arxiv_2406_15561/VariationalEulerLagrange.lean) | §3.2.2–§3.2.3, §4.2 | `level25RateRingExtended`, `level25RateRing_eq_final`, `level25RateRingFinal_eq_zero_iff`, `four_pi_sq_le_integral_inv_of_isRingDensity`, `brownian_rate_le_level25RateRingFinal`, `brownian_rate_lt_level25RateRingFinal_of_not_ae_const`, `hasDerivAt_lagrangian25`, `erratum_lagrangian25_k_constraint`, `lagrangian25Repaired`, `eulerLagrangeResidual_uniform`, `gibbsDensity_eulerLagrange_eq_zero_iff` |
| [`PerturbationTheory.lean`](Papers/arxiv_2406_15561/PerturbationTheory.lean) | §3.2.4, Fig. 2 | `effectiveDrift_gibbs_pi`, `pertEqExact_eq_neg_two_mul_actionResidual1`, `hasDerivAt_eulerLagrangeResidual_zero`, `goldstone_solves_pertEqExact`, `homogY0_solves_pertOp`, `homogY1_solves_pertOp`, `wronskian_homogY1_homogY0`, `pertSolution_solves_pertOp`, `c1Exact`, `pertSolution_periodic_bc_iff`, `existsUnique_c0tilde_zero_mean`, `pertSolution_odd_of_even_odd` |
| [`RateVarianceAndXY.lean`](Papers/arxiv_2406_15561/RateVarianceAndXY.lean) | §3.2.5, §4.1–§4.2, App. C–D, Figs. 3–4 | `pertSolution_uniform_fixedPoint_eq_zero`, `level25RateRingFinal_small_omega_expansion`, `asymptoticVarianceC_uniform`, `asymptoticVarianceC_o2_circle`, `pertEqExact_rot_invariant`, `asymptoticVarianceC_le_brownian`, `asymptoticVarianceC_lt_brownian_of_nonconst`, `selfRepelling_variance_and_rate_eq_brownian`, `ensembleCurrent_ergodic_collapse`, `xyHamiltonian_eq_kuramotoOrderParam`, `deanMeanField_eq_ringFPOperator`, `eulerMaruyamaStep_eq_probabilityTheory`, `emNoise_hasLaw_standardNormal`, `emNoise_indepFun` |

## Shared Carriers Reused

- Modified Bessel functions & ratios: `Real.besselI`, `Real.integral_exp_mul_cos_mul_cos`, `Real.besselIRatio`, `Real.hasDerivAt_besselIRatio_zero`, `Real.strictAntiOn_besselIRatioDiv_Ioi`.
- Fokker–Planck operators & Onsager–Machlup: `ProbabilityTheory.fokkerPlanckCurrent`, `ProbabilityTheory.fokkerPlanckOperator`, `ProbabilityTheory.omActionC1`, `ProbabilityTheory.fwActionC1`, `ProbabilityTheory.vecFieldDiv`.
- Large deviations & Brownian motion: `ProbabilityTheory.gartnerEllisRate`, `ProbabilityTheory.hasLDP_of_tendsto_cgf`, `TauCeti.Probability.HasLDP`, `ProbabilityTheory.IsBrownianReal`, `TauCeti.Probability.IsFilteredPreBrownianReal`, `ProbabilityTheory.indepFun_past_sub`, `ProbabilityTheory.eulerMaruyamaStep`.
- Matrix recurrences & Kuramoto/XY phase reduction: `Matrix.tridiagonalMatrix`, `Matrix.IsTridiagonal`, `Matrix.det_tridiagonalMatrix_add_two`, `Dynamics.kuramotoOrderParam`, `Dynamics.kuramotoMeanField`.

## Formalization Notes

The items below record minor typographical sign, numerical-factor, boundary, and integration-limit discrepancies observed during formalization of Francesco Coghi, *Current fluctuations of a self-interacting diffusion on a ring*, `arXiv:2406.15561v4` (`SIDRing_JPAResub.tex`). Every item is locally repairable: all standing and local hypotheses admit non-vacuous counterexamples proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream theorems are proved in full against the repaired definitions and statements.

---

### Summary Index

| # | Source reference (`SIDRing_JPAResub.tex:line`) | Discrepancy | Disproof theorem (`Papers.arxiv_2406_15561.*`) | Sharp repair |
| :--- | :--- | :--- | :--- | :--- |
| 1 | Eq. (13) (`:215`) | Sign of `J_{\rho_{\mathrm{inv}}}` | `erratum_statFokkerPlanckCurrent_sign` | `integral_ringFPCurrent_eq` |
| 2 | Eq. (16) (`:229`) | Sign of `(D/2) (\ln \rho_{\mathrm{inv}})'` | `erratum_logDeriv_sign` | `logDeriv_eq_drift_of_current_zero` |
| 3 | Eqs. (17), (19) (`:235`, `:252`) | Sign inside `\exp(\dots)` integral | `erratum_integralExponent_sign` | `gibbsDensity_eq_exp_pos_integral` |
| 4 | Eqs. (17)–(18) (`:236`, `:245`) | Sign of `\sin(\theta - \phi) \alpha_2` | `erratum_paperGibbsDensity_not_stationary`, `paperGibbsDensity_not_selfConsistent_pi` | `gibbsDensity`, `gibbsDensity_solves_fokkerPlanck` |
| 5 | App. B (`:1019`) vs. Eq. (20) (`:263`) | Strict `< 0` vs. closed `≥ -1/2` boundary | `linearStability_boundary_counterexample` | `linearStability_strict_iff`, `linearStability_nonstrict_iff` |
| 6 | Eq. (21) (`:289`) | Sign of `\alpha_2` in `\alpha_1 \tan(\theta_{\max} - \phi)` | `erratum_localization_tan_sign` | `gibbsDensity_deriv_eq_zero_tan_iff` |
| 7 | Eqs. (22)–(23) (`:294, 296`) | Polar angle `\psi - \phi + \theta` sign flip | `erratum_polar_sin_sign` | `alpha2_gibbsDensity_polar`, `polar_selfConsistency_iff` |
| 8 | Eq. (50) (`:515`) | `1/4` vs. `1/2` divergence coefficient | `erratum_omAction_div_coeff` | `omActionC1_eq_integral` |
| 9 | Eq. (51) (`:520`) | Sign of `(F - \tilde{F})\cdot D^{-1}(F + \tilde{F})` | `erratum_radonNikodym_sign_520` | `radonNikodym_algebraic_step_520` |
| 10 | Eq. (52) (`:528`) | Sign of current-shifted drift term | `erratum_radonNikodym_sign_528` | `radonNikodym_current_step_528` |
| 11 | Asymptotic drift display (`:615`) | Omitted `2c` prefactor in `F_{\rho_{\mathrm{inv}}}` | `erratum_asymptDrift_missing_two_c` | `effectiveDrift_gibbs_pi` |
| 12 | Eq. (61) (`:607`) | Omitted factor `2` in `(d/d\omega)|_0 (F_\rho^2)` | `erratum_firstOrderEL_factor_two` | `hasDerivAt_eulerLagrangeResidual_zero` |
| 13 | Eq. (78) (`:651`) | `2c/D` vs. `4c/D` first-bracket coefficient | `erratum_pertG_factor_two` | `pertGExact`, `pertEqExact_eq_neg_two_mul_actionResidual1` |
| 14 | Eq. (82) (`:677`) | Fixed `0..2\pi` limits vs. `0..\theta` limits | `erratum_particularRho1_limits` | `pertSolution`, `pertSolution_solves_pertOp` |
| 15 | Eq. (84) (`:692`) | Spurious `\exp(-4c \alpha_1 / D)` factor in `c_1` | `erratum_c1Constant_factor` | `c1Exact`, `pertSolution_periodic_bc_iff` |
| 16 | Eq. (118) (`:1038`) | `(2c/N)` vs. `(4c/N)` in XY gradient | `erratum_xyGradient_factor_two` | `hasDerivAt_xyHamiltonian`, `neg_deriv_xyHamiltonian_eq` |
| 17 | Eq. (57) (`:574–576`) | `k(\rho(\theta) - 1)` inside `\int_0^{2\pi} d\theta` | `erratum_lagrangian25_k_constraint` | `lagrangian25Repaired`, `deriv_lagrangian25Repaired_k_eq_zero_iff` |

---

### Detailed Notes

### 1. Stationary probability current sign (Eq. (13), `SIDRing_JPAResub.tex:215`, `arXiv:2406.15561v4`)
- **Literal source**: $J_{\rho_{\mathrm{inv}}} = \frac{c(\alpha_1^2 + \alpha_2^2)\sin\phi}{\pi}$.
- **Discrepancy**: Integrating $J_\rho = F_\rho(\theta)\rho(\theta) - \frac{D}{2}\rho'(\theta)$ over $[0,2\pi)$ for a $2\pi$-periodic $C^1$ density eliminates the derivative term and yields $-\frac{c(\alpha_1^2 + \alpha_2^2)\sin\phi}{\pi}$ (since $F_\rho(\theta) = -2c\int_0^{2\pi}\sin(\theta' - \theta + \phi)\rho(\theta')\,d\theta'$). Because the paper immediately sets $J_{\rho_{\mathrm{inv}}} = 0$ at `:224`, the resulting classification ($\sin\phi = 0$ or $\alpha_1 = \alpha_2 = 0$) is unchanged.
- **Disproof**: `Papers.arxiv_2406_15561.erratum_statFokkerPlanckCurrent_sign` (witness: `c = 1`, `D = 1`, `φ = π/2`, `ρ(θ) = (2 + cos θ) / (4π)`).
- **Repair**: `Papers.arxiv_2406_15561.integral_ringFPCurrent_eq`.

### 2. Logarithmic-derivative sign at zero current (Eq. (16), `SIDRing_JPAResub.tex:229`, `arXiv:2406.15561v4`)
- **Literal source**: $\frac{D}{2}\frac{d\ln\rho_{\mathrm{inv}}(\theta)}{d\theta} = -F_{\rho_{\mathrm{inv}}}(\theta)$.
- **Discrepancy**: Setting $J_{\rho_{\mathrm{inv}}} = F_{\rho_{\mathrm{inv}}}\rho_{\mathrm{inv}} - \frac{D}{2}\rho_{\mathrm{inv}}' = 0$ gives $\frac{D}{2}(\ln\rho_{\mathrm{inv}})' = +F_{\rho_{\mathrm{inv}}}(\theta)$.
- **Disproof**: `Papers.arxiv_2406_15561.erratum_logDeriv_sign` (witness: self-consistent localized Gibbs density `gibbsDensity 1 1 π r 0` at `θ = π/2`).
- **Repair**: `Papers.arxiv_2406_15561.logDeriv_eq_drift_of_current_zero`.

### 3. Integral exponent sign in Gibbs density and non-autonomous flow (Eqs. (17), (19), `SIDRing_JPAResub.tex:235, 252`, `arXiv:2406.15561v4`)
- **Literal source**: $\rho_{\mathrm{inv}}(\theta) = \mathcal{Z}^{-1} e^{-\frac{2}{D}\int_0^\theta F_{\rho_{\mathrm{inv}}}(\theta')\,d\theta'}$.
- **Discrepancy**: Propagating Item 2 flips the sign in the exponential integral; integrating $\frac{D}{2}(\ln\rho_{\mathrm{inv}})' = +F_{\rho_{\mathrm{inv}}}$ yields $\mathcal{Z}^{-1} e^{+\frac{2}{D}\int_0^\theta F_{\rho_{\mathrm{inv}}}(\theta')\,d\theta'}$.
- **Disproof**: `Papers.arxiv_2406_15561.erratum_integralExponent_sign` (comparing `ρ(π)/ρ(0)` for `gibbsDensity 1 1 π r 0`).
- **Repair**: `Papers.arxiv_2406_15561.gibbsDensity_eq_exp_pos_integral`, `Papers.arxiv_2406_15561.nonautonomous_equilibrium_iff`.

### 4. Sine-moment sign inside Gibbs exponent (Eqs. (17)–(18), `SIDRing_JPAResub.tex:236, 245`, `arXiv:2406.15561v4`)
- **Literal source**: $\rho_{\mathrm{inv}}(\theta) = \mathcal{Z}^{-1} e^{-\frac{4c}{D}(\cos(\theta-\phi)\alpha_1 - \sin(\theta-\phi)\alpha_2)}$ (`paperGibbsDensity`).
- **Discrepancy**: Because $F_{\rho_{\mathrm{inv}}}(\theta) = 2c(\sin(\theta-\phi)\alpha_1 - \cos(\theta-\phi)\alpha_2)$, integrating $+\frac{2}{D}F_{\rho_{\mathrm{inv}}}$ gives $-\frac{4c}{D}(\cos(\theta-\phi)\alpha_1 + \sin(\theta-\phi)\alpha_2)$ (`gibbsDensity`, matching the $\phi=\pi$ form later written in `:592` and `:613`). Whenever $\alpha_2 \neq 0$, `paperGibbsDensity` is neither stationary nor self-consistent.
- **Disproofs**: `Papers.arxiv_2406_15561.erratum_paperGibbsDensity_not_stationary` and `Papers.arxiv_2406_15561.paperGibbsDensity_not_selfConsistent_pi` (witness: `gibbsDensity 1 1 π 0 r` with `0 < r`).
- **Repair**: `Papers.arxiv_2406_15561.gibbsDensity`, `Papers.arxiv_2406_15561.gibbsDensity_solves_fokkerPlanck`, `Papers.arxiv_2406_15561.stationary_classification`.

### 5. Linear-stability boundary inequality and Fourier notation (Appendix B, `SIDRing_JPAResub.tex:1019` vs. Eq. (20) `:263`, `arXiv:2406.15561v4`)
- **Literal source**: $\operatorname{Re}(\lambda) < 0 \iff \frac{c}{D}\cos\phi \ge -\frac{1}{2}$ (`:1019`).
- **Discrepancy**: $\operatorname{Re}(-c e^{-i\phi} - D/2) = -c\cos\phi - D/2$, so strict `< 0` corresponds to `(c/D) cos φ > -1/2` while non-strict `≤ 0` corresponds to `(c/D) cos φ ≥ -1/2` (`:263`). At `c/D = 1/2, φ = π`, `Re(λ) = 0`. In addition, footnote `:998` prints `a_k = a_{-k}` instead of complex conjugation `a_{-k} = \overline{a_k}` for real `\eta^\perp`, and `:1001, 1014` write `\sum_{k \ge 2}` rather than summing over all `|k| ≥ 2`.
- **Disproof**: `Papers.arxiv_2406_15561.linearStability_boundary_counterexample` (witness: `c = 1/2`, `D = 1`, `φ = π`).
- **Repairs**: `Papers.arxiv_2406_15561.linearStability_strict_iff`, `Papers.arxiv_2406_15561.linearStability_nonstrict_iff`, `Papers.arxiv_2406_15561.linearStability_phi_pi_iff`; higher-mode theorems `linearizedFPOp_fourierSeries`, `linearizedFP_fourierSeries_solves_pde`, and `linearizedFP_higherModes_decay` sum over `ℤ` avoiding modes `0, ±1`.

### 6. Localization extremum equation (Eq. (21), `SIDRing_JPAResub.tex:289`, `arXiv:2406.15561v4`)
- **Literal source**: $\alpha_1 \tan(\theta_{\max} - \phi) = -\alpha_2$.
- **Discrepancy**: Propagating Item 4 flips the sign of `\alpha_2`; differentiating `gibbsDensity` gives `\alpha_1 \tan(\theta - \phi) = \alpha_2`.
- **Disproof**: `Papers.arxiv_2406_15561.erratum_localization_tan_sign`.
- **Repair**: `Papers.arxiv_2406_15561.gibbsDensity_deriv_eq_zero_tan_iff`, `Papers.arxiv_2406_15561.gibbsDensity_max_at_angle`.

### 7. Polar reduction angle (Eqs. (22)–(23), `SIDRing_JPAResub.tex:294, 296`, `arXiv:2406.15561v4`)
- **Literal source**: Exponent `\cos(\psi - \phi + \theta)` inside polar integrals.
- **Discrepancy**: Propagating Item 4 reverses `\psi` to `-\psi`, yielding `\alpha_2 = -r \sin \psi` whenever `r \sin \psi ≠ 0`. With `gibbsDensity`, the cosine identity gives `\cos(\theta - \phi - \psi)` and consistent `\alpha_1 = r \cos \psi, \alpha_2 = r \sin \psi` for all `\psi`.
- **Disproof**: `Papers.arxiv_2406_15561.erratum_polar_sin_sign`.
- **Repairs**: `Papers.arxiv_2406_15561.alpha1_gibbsDensity_polar`, `Papers.arxiv_2406_15561.alpha2_gibbsDensity_polar`, `Papers.arxiv_2406_15561.polar_selfConsistency_iff`.

### 8. Onsager–Machlup divergence prefactor (Eq. (50), `SIDRing_JPAResub.tex:515`, `arXiv:2406.15561v4`)
- **Literal source**: $\frac{1}{2}\big[(\dot{X}_s - F)^\top D^{-1}(\dot{X}_s - F) + \frac{1}{2}\nabla \cdot F\big]$.
- **Discrepancy**: Distributing the outer `1/2` gives `(1/4) \nabla \cdot F` instead of the Itô Onsager–Machlup divergence coefficient `1/2` (which `:520` itself uses on the very next line).
- **Disproof**: `Papers.arxiv_2406_15561.erratum_omAction_div_coeff` (witness: `T = 1`, `D = 1`, `F(x) = \sin x_0`, `\varphi = 0`).
- **Repair**: `Papers.arxiv_2406_15561.omActionC1_eq_integral`.

### 9. Radon–Nikodym drift-energy sign (Eq. (51), `SIDRing_JPAResub.tex:520`, `arXiv:2406.15561v4`)
- **Literal source**: $-\frac{t}{2}\int \rho_t [\nabla \cdot (F_{\rho_t} - \tilde{F}_\rho) - (F_{\rho_t} - \tilde{F}_\rho)\cdot D^{-1}(F_{\rho_t} + \tilde{F}_\rho)]\,dx$.
- **Discrepancy**: Expanding $-\frac{1}{2} F^\top D^{-1} F + \frac{1}{2} \tilde{F}^\top D^{-1} \tilde{F}$ gives $-\frac{1}{2}(F - \tilde{F})^\top D^{-1}(F + \tilde{F})$, so the sign inside `[...]` is `+ (F - \tilde{F})\cdot D^{-1}(F + \tilde{F})`.
- **Disproof**: `Papers.arxiv_2406_15561.erratum_radonNikodym_sign_520` (witness: `D = 1`, `F = 1`, `\tilde{F} = 0`, `\rho = (2\pi)^{-1}`, `v = 0`).
- **Repairs**: `Papers.arxiv_2406_15561.radonNikodym_algebraic_step_520`, `Papers.arxiv_2406_15561.radonNikodym_current_step_520`.

### 10. Current-rewritten Radon–Nikodym sign (Eq. (52), `SIDRing_JPAResub.tex:528`, `arXiv:2406.15561v4`)
- **Literal source**: Writes $-\big(\frac{j - J}{\rho}\big)\cdot D^{-1}\big(\frac{j - J}{\rho} - 2\tilde{F}_\rho\big)$ inside `[...]`.
- **Discrepancy**: Propagating Item 9 reverses the sign of the quadratic drift-current cross term; with the `+` sign inside `[...]`, the terms collapse pointwise to `- level25Integrand` modulo a divergence boundary term.
- **Disproof**: `Papers.arxiv_2406_15561.erratum_radonNikodym_sign_528` (witness: `D = 1`, `F = 1`, `\tilde{F} = 0`, `\rho = (2\pi)^{-1}`, `j = 0`).
- **Repairs**: `Papers.arxiv_2406_15561.radonNikodym_current_step_528`, `Papers.arxiv_2406_15561.radonNikodym_pointwise_collapse`, `Papers.arxiv_2406_15561.radonNikodym_periodic_ibp_1d`.

### 11. Omitted `2c` factor in asymptotic drift display (`SIDRing_JPAResub.tex:615`, `arXiv:2406.15561v4`)
- **Literal source**: $F_{\rho_{\mathrm{inv}}}(\theta) = -\alpha_1 \sin\theta + \alpha_2 \cos\theta$.
- **Discrepancy**: Omits the prefactor `2c` from Eq. (11) (`:203`) and its derivative `F'_{\rho_{\mathrm{inv}}}` on the next line (`:616`).
- **Disproof**: `Papers.arxiv_2406_15561.erratum_asymptDrift_missing_two_c` (witness: `c = 1`, `D = 1`, `gibbsDensity 1 1 π r 0` at `θ = π/2`).
- **Repair**: `Papers.arxiv_2406_15561.effectiveDrift_gibbs_pi`.

### 12. Omitted factor of `2` in linearized Euler–Lagrange equation (Eq. (61), `SIDRing_JPAResub.tex:607`, `arXiv:2406.15561v4`)
- **Literal source**: $\frac{2\rho_{\mathrm{inv}}\tilde{\rho} F_{\rho_{\mathrm{inv}}}^2 + \rho_{\mathrm{inv}}^2 F_{\rho_{\mathrm{inv}}} F_{\tilde{\rho}}}{D^2}$.
- **Discrepancy**: Expanding $(F_{\rho_0} + \omega F_{\rho_1})^2$ yields `2 F_{\rho_0} F_{\rho_1}` at first order in `\omega`, requiring a factor `2` in front of `\rho_{\mathrm{inv}}^2 F_{\rho_{\mathrm{inv}}} F_{\tilde{\rho}} / D^2`.
- **Disproof**: `Papers.arxiv_2406_15561.erratum_firstOrderEL_factor_two` (witness: `c = 1`, `D = 1`, `k = 0`, `ρ₀ = gibbsDensity 1 1 π r 0`, Goldstone mode `ρ₁ = ρ₀'` at `θ = π/4`).
- **Repair**: `Papers.arxiv_2406_15561.hasDerivAt_eulerLagrangeResidual_zero`.

### 13. Factor `2c/D` vs. `4c/D` in perturbation source `g(\theta)` (Eq. (78), `SIDRing_JPAResub.tex:651`, `arXiv:2406.15561v4`)
- **Literal source**: Writes `\frac{2c}{D}(\alpha_2\cos\theta - \alpha_1\sin\theta)(\bar{\alpha}_2\cos\theta - \bar{\alpha}_1\sin\theta)` in the first bracket of `g(\theta)` (`pertG`).
- **Discrepancy**: Propagating Item 12 leaves `\frac{2c}{D}` instead of `\frac{4c}{D}` (`pertGExact`). With `pertGExact`, the perturbation ODE factors through the first-order action residual and vanishes identically on the rotational Goldstone mode `\rho_1 = \rho_0'`, whereas `pertG` does not. For the uniform state (`\alpha_1 = \alpha_2 = 0`), the difference vanishes identically so `\tilde{\rho} = 0` in `:711` is unaffected.
- **Disproof**: `Papers.arxiv_2406_15561.erratum_pertG_factor_two` (witness: Goldstone mode `ρ₁ = ρ₀'` at `θ = π/4`).
- **Repairs**: `Papers.arxiv_2406_15561.pertGExact`, `Papers.arxiv_2406_15561.pertEqExact_eq_neg_two_mul_actionResidual1`, `Papers.arxiv_2406_15561.goldstone_solves_pertEqExact`.

### 14. Fixed `0..2π` limits in variation-of-parameters particular solution (Eq. (82), `SIDRing_JPAResub.tex:677`, `arXiv:2406.15561v4`)
- **Literal source**: $\tilde{\rho}^{\mathrm{P}}(\theta) = y_1(\theta)\int_0^{2\pi} g(\theta)\,d\theta - y_0(\theta)\int_0^{2\pi} \frac{y_1(\theta) g(\theta)}{y_0(\theta)}\,d\theta$.
- **Discrepancy**: Fixed `0..2π` limits make both integrals constants in `\theta`, giving a linear combination of the homogeneous basis `{y₀, y₁}` rather than a particular solution of the forced ODE (subsequently written with variable limits `0..θ` in `:686`).
- **Disproof**: `Papers.arxiv_2406_15561.erratum_particularRho1_limits` (witness: `c = 1`, `D = 1`, `g = sin`, `θ = π/2`).
- **Repairs**: `Papers.arxiv_2406_15561.pertSolution`, `Papers.arxiv_2406_15561.pertSolution_solves_ode`, `Papers.arxiv_2406_15561.pertSolution_solves_pertOp`.

### 15. Spurious `\exp(-4c \alpha_1 / D)` factor in `c_1` (Eq. (84), `SIDRing_JPAResub.tex:692`, `arXiv:2406.15561v4`)
- **Literal source**: $c_1 = \mathcal{Z} e^{-\frac{4c}{D}\alpha_1}\Big(\frac{\bar{G}(2\pi) - \bar{G}(0)}{\int_0^{2\pi} \rho_{\mathrm{inv}}^{-1}(\theta)\,d\theta}\Big) - G(2\pi)$.
- **Discrepancy**: Directly imposing `\tilde{\rho}(2\pi) = \tilde{\rho}(0)` in Eq. (83) (`:686`) divides out `\rho_{\mathrm{inv}}(2\pi) = \rho_{\mathrm{inv}}(0)`, producing `c1Exact` without `\exp(-4c \alpha_1 / D)` (already absorbed into `\tilde{c}_0`). In the uniform case `\alpha_1 = 0`, the factor equals `1`, leaving `pertSolution_uniform` unchanged.
- **Disproof**: `Papers.arxiv_2406_15561.erratum_c1Constant_factor` (witness: `gibbsDensity 1 1 π r 0` with `0 < r`, `g = sin`).
- **Repairs**: `Papers.arxiv_2406_15561.c1Exact`, `Papers.arxiv_2406_15561.pertSolution_periodic_bc_iff`.

### 16. Factor of `2` in mean-field XY spin gradient (Eq. (118), `SIDRing_JPAResub.tex:1038`, `arXiv:2406.15561v4`)
- **Literal source**: $-\frac{\partial H_N}{\partial \theta_t^{i,N}} = \frac{2c}{N}\sum_{j\in V} \frac{d}{d\theta_t^{i,N}}\cos(\theta_t^{j,N} - \theta_t^{i,N})$ for $H_N = -\frac{B}{N}\sum_{i,j\in \mathcal{G}} \cos(\theta^{j,N} - \theta^{i,N} + \phi)$ with `B = -2c, φ = π`.
- **Discrepancy**: Because the Hamiltonian sums over all ordered pairs `(i, j)`, spin `i` enters both `(i, j)` and `(j, i)`, contributing twice (`4c / N` rather than `2c / N`) to `-\partial H_N / \partial \theta^i`. (Note that the `2c` drift in Dean's equation `:1055` aligns with normalizing the symmetric double sum by `B = -c` or halving unordered pairs; `deanMeanField_eq_ringFPOperator` bridges Dean's `2c` drift directly to `ringFPOperator`.)
- **Disproof**: `Papers.arxiv_2406_15561.erratum_xyGradient_factor_two` (witness: `N = 2`, `c = 1`, `θ = ![0, π/2]`, `i = 0`).
- **Repairs**: `Papers.arxiv_2406_15561.hasDerivAt_xyHamiltonian`, `Papers.arxiv_2406_15561.neg_deriv_xyHamiltonian_eq`.

### 17. Lagrange-multiplier normalization integrand (Eq. (57), `SIDRing_JPAResub.tex:574–576`, `arXiv:2406.15561v4`)
- **Literal source**: $\mathcal{L}[\rho,\rho'] = \frac{D}{2} \int_0^{2\pi} \left[ \rho \left( \frac{\rho'}{2\rho} - \frac{F_\rho}{D} \right)^2 + \rho^{-1} \frac{\omega^2}{4\pi^2 D^2} + k(\rho - 1) \right] d\theta$ with $\frac{\partial \mathcal{L}}{\partial k} = \int_0^{2\pi} \rho\,d\theta - 1$.
- **Discrepancy**: Placing $k(\rho(\theta) - 1)$ inside the $[0, 2\pi]$ integral yields $\frac{\partial \mathcal{L}}{\partial k} = \frac{D}{2}\left(\int_0^{2\pi} \rho(\theta)\,d\theta - 2\pi\right)$ rather than enforcing unit mass $\int_0^{2\pi} \rho(\theta)\,d\theta = 1$. Replacing the integrand term by $k\left(\rho(\theta) - (2\pi)^{-1}\right)$ (`lagrangian25Repaired`) restores $\frac{\partial \mathcal{L}_{\mathrm{rep}}}{\partial k} = \frac{D}{2}\left(\int_0^{2\pi} \rho(\theta)\,d\theta - 1\right)$ while leaving all $\rho$-variations unchanged.
- **Disproof**: `Papers.arxiv_2406_15561.erratum_lagrangian25_k_constraint` (witness: `c = 1`, `D = 2`, `φ = π`, `ω = 0`, `k = 0`, uniform density `ρ(θ) = (2π)⁻¹`).
- **Repairs**: `Papers.arxiv_2406_15561.lagrangian25Repaired`, `Papers.arxiv_2406_15561.hasDerivAt_lagrangian25Repaired_k`, `Papers.arxiv_2406_15561.deriv_lagrangian25Repaired_k_eq_zero_iff`, `Papers.arxiv_2406_15561.hasDerivAt_lagrangian25Repaired`.
