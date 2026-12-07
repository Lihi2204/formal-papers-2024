# Transit-Length Distribution for Particle Transport in Binary Markovian Mixed Media

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brian C. Kiedrowski and Emily H. Vu, *Transit-Length Distribution for Particle Transport in Binary Markovian Mixed Media*, [`arXiv:2412.19359v1`](https://arxiv.org/abs/2412.19359) (2024), built strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Transit-Length Distribution for Particle Transport in Binary Markovian Mixed Media*
- **Author(s)**: Brian C. Kiedrowski, Emily H. Vu
- **Copyright**: Copyright © 2024 Brian C. Kiedrowski, Emily H. Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.19359 (`arXiv:2412.19359v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All declarations live in `namespace Papers.arxiv_2412_19359` and are proved under standard Lean axioms using Mathlib, `TauCeti` (modified Bessel functions `Real.besselI`, error function `TauCeti.Real.erf`, Taylor remainders, and exponential renewal processes), and `PaperLib` (large-argument modified Bessel asymptotics). Seven minor typographical/statement discrepancies in the compiled preprint (`bck_transistLengthDistribution.tex`) are documented with counterexample witnesses and repaired definitions in [Formalization Notes](#formalization-notes); all downstream theorems are proved in full using the repaired definitions.

Sections of the preprint not formalized as theorems are purely software-engineering descriptions, numerical quadrature tables/plots, Monte Carlo simulation experiments, or prose outlook:
- **Section 2.4 (`Implementations`)**: C++17, Python3/SciPy, and Matlab numerical routine descriptions.
- **Section 2.5.1 (`Monte Carlo Verification`)**: Empirical C++ Monte Carlo histogram comparison (`10^9` samples, Figure 2), while the underlying mathematical correspondence with the telegraph / alternating exponential renewal process is proved exactly in `MeasureAndMarkov.lean`.
- **Sections 2.5.2 (plot), 3.3, 4.3 (`Numerical Results`)**: Log-log slope fits (`α^{-1}`) and Matlab/MCNP6.2 numerical benchmarks (Figures 3–15) for specific tabular iron stopping power data.
- **Section 5 (`Summary & Future Work`)**: Prose summary and research outlook.

## Module Map

- [`Defs.lean`](Papers/arxiv_2412_19359/Defs.lean): Mixture parameters (`rateFromMeanChord`, `halfRateDiff`, `rateRatio`, `equilibriumVolumeFrac`), coordinate bijections (`netDist`, `transitFromNet`, `uFromEll`, `ellFromU`), method-of-characteristics integrating factors (`mocFactorA`, `mocFactorB`) and Neumann terms (`tildeOddTerm`, `tildeEvenTerm`), exact densities and probability measures (`transitDensityAA`, `transitDensityAB`, `transitDensityA`, `transitMeasureAA`, `transitMeasureAB`, `transitMeasureA`), and asymptotic densities/truncations (`asympSqrtDensityUAA`, `asympSqrtDensityUAB`, `asympUMinus`, `asympUPlus`, `asympNormC`, `asympLinearDensityU`, `asympLinearDensityEll`).
- [`Derivation.lean`](Papers/arxiv_2412_19359/Derivation.lean): Section 2.1 weak transport PDEs for base zero-crossing measures (`p0MeasureA`, `p0MeasureB`), first-transition jump integral and nascent-delta limit (`tendsto_jump_integral_tildeP0A`), characteristic integrals (`integral_char_odd`, `integral_char_even`), inductive PDE verification (`pde_pEvenTerm`, `pde_pOddTerm_succ`, `pde_pOddTerm_zero`), Neumann series summation to `Real.besselI` (`hasSum_netDistDensityA`, `hasSum_netDistDensityB`), variable-change identities, boundary limits (`ℓ → 0⁺`, `ℓ → s⁻`), and the `Θ(ℓ(ℓ - s))` erratum witness (`literalTransitDensityAA_erratum_witness`).
- [`MeasureAndMarkov.lean`](Papers/arxiv_2412_19359/MeasureAndMarkov.lean): Exact normalization (`isProbabilityMeasure_transitMeasureAA`, `isProbabilityMeasure_transitMeasureAB`, `isProbabilityMeasure_transitMeasureA`), `ProbabilityMeasure ℝ` bundle (`transitProbaA`), Poisson-difference cumulative distribution functions (`poissonDiffCdfAA`, `poissonDiffCdfAB`) with termwise differentiation (`hasDerivAt_poissonDiffCdfAA`, `hasDerivAt_poissonDiffCdfAB`), and exact `ProbabilityTheory.HasLaw` correspondences for the alternating exponential renewal / telegraph process starting in `A` (`hasLaw_alternatingOccupationA`, `exists_alternatingExponentialRenewal`), starting in `B` (`hasLaw_alternatingOccupationB`), and with mixed Bernoulli(`ω`) initial material (`initMaterialMeasure`, `alternatingOccupation`, `hasLaw_alternatingOccupation`, `exists_alternatingExponentialRenewal_mixed`).
- [`Asymptotics.lean`](Papers/arxiv_2412_19359/Asymptotics.lean): Sections 2.2, 2.3, and 2.5.2 coordinate bijection and Jacobian (`hasDerivAt_uFromEll`, `hasDerivAt_ellFromU`), large-argument Bessel ratio convergence (`tendsto_transitDensityAA_div_asympSqrtDensityEllAA`, `tendsto_transitDensityAB_div_asympSqrtDensityEllAB`), Taylor linearization (`hasDerivAt_skewFactor`, `hasDerivAt_skewFactorInv`), negativity threshold characterizations (`k > 3`, `k < 1/3`), exact normalization of the truncated linearized density (`integral_asympLinearDensityU`, `integral_asympLinearDensityEll`), `L¹` integrability vs `L²` divergence (`memLp_one_transitDensityA_sub_asympLinearDensityEll`, `not_memLp_two_transitDensityA_sub_asympLinearDensityEll`), atomic-mix convergence (`tendsto_asympProbaU`, `tendsto_asympProbaEll`, `tendsto_transitProbaA`, `tendsto_toProbabilityMeasure_transitMeasureA`), and Eq. (29) exponent witness (`literalAsympSqrtExp_erratum_witness`).
- [`LightTransmission.lean`](Papers/arxiv_2412_19359/LightTransmission.lean): Section 3 porosity identities, 1-D slab linear Boltzmann ODE without scattering (`boltzmann_ode_realizationAngularFlux`), exact ensemble angular flux (`porousAngularFlux_eq`) and partial current (`porousPartialCurrent`, `partialCurrent_dirac_one`, `porousPartialCurrent_isotropic`), atomic-mix limit (`tendsto_porousAngularFlux_atTop`), second-order Taylor expansion of `exp (-σt * ℓ(u))` (`taylorWithinEval_exp_neg_mul_ellFromU`, `exists_pos_abs_sub_exp_neg_mul_ellFromU_le`), exact cubic-Gaussian antiderivative (`porousFluxAntideriv`, `hasDerivAt_porousFluxAntideriv`), approximate analytical angular flux (`porousAsympAngularFlux_eq_integral`, `tendsto_porousAsympAngularFlux_atTop`), and Section 3 errata witnesses.
- [`ChargedParticleStopping.lean`](Papers/arxiv_2412_19359/ChargedParticleStopping.lean): Section 4 continuous slowing-down distance, range, and inverse energy map (`stoppingDist`, `electronRange`, `energyAtDist`, `hasDerivAt_stoppingDist`, `strictAntiOn_stoppingDist`, `hasDerivAt_inv_stoppingDist`), exact Bessel transmission probability (`chargedTransProb_eq_bessel_of_le`, `chargedTransProb_eq_bessel_of_lt`), all three atomic-mix limiting regimes (`1`, `1/2`, `0` via `tendsto_chargedTransProb_subcritical`, `tendsto_chargedTransProb_critical`, `tendsto_chargedTransProb_supercritical`), repaired asymptotic transmission probability (`chargedTransProbAsymp_eq_integral`, `chargedTransProbAsymp_mem_Icc`, `asymp_peak_included_iff`), full distributional energy spectrum and angular flux including uncollided Dirac delta atoms (`energySpectrumMeasure`, `electronAngularFluxMeasure`, `energySpectrumMeasure_eq_map_transitMeasureA`, `energySpectrumMeasure_real_Ici_eq_chargedTransProb`), full outgoing partial current (`electronTotalPartialCurrent`, `electronTotalPartialCurrent_eq_chargedPartialCurrent`, `electronTotalPartialCurrent_eq_atoms_add_electronPartialCurrent`), continuous-density spectrum/current change of variables and Fubini swap (`integral_energySpectrum_eq`, `electronPartialCurrent_eq_integral_mu`, `integral_Ioi_electronAngularFlux_eq`), and Section 4 errata witnesses.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:
- `lake build`
- `lake exe runLinter --no-build Papers.arxiv_2412_19359.Defs Papers.arxiv_2412_19359.Derivation Papers.arxiv_2412_19359.MeasureAndMarkov Papers.arxiv_2412_19359.Asymptotics Papers.arxiv_2412_19359.LightTransmission Papers.arxiv_2412_19359.ChargedParticleStopping`
- `lake exe module-system Papers.arxiv_2412_19359.Defs Papers.arxiv_2412_19359.Derivation Papers.arxiv_2412_19359.MeasureAndMarkov Papers.arxiv_2412_19359.Asymptotics Papers.arxiv_2412_19359.LightTransmission Papers.arxiv_2412_19359.ChargedParticleStopping`
- `lake exe axioms --module Papers.arxiv_2412_19359.ChargedParticleStopping` (and all sibling modules)

## Formalization Notes

This note records minor typographical and boundary discrepancies observed in the compiled source `bck_transistLengthDistribution.tex` (`arXiv:2412.19359v1`) together with the sharp repairs used in the formalization and public standard-Lean-axioms counterexample witnesses in `namespace Papers.arxiv_2412_19359`. Each discrepancy is locally repairable and leaves all downstream results intact.

1. **Sign-inverted Heaviside argument in exact transit-length densities**
   - **Source location**: Section 2.1, Eqs. (22a), (22b), and (24) (`bck_transistLengthDistribution.tex:406, 408, 419`).
   - **Discrepancy**: The continuous part of $f_{A|A}(\ell, s)$, $f_{A|B}(\ell, s)$, and $f_A(\ell, s)$ is written with the factor $\Theta(\ell(\ell - s))$. For $\ell \in (0, s)$, $\ell(\ell - s) < 0$, so $\Theta(\ell(\ell - s)) = 0$ on $(0, s)$, annihilating the entire continuous density and leaving the resulting measure with total mass $e^{-\alpha s} < 1$ on $[0, s]$ whenever $\alpha, s > 0$.
   - **Repair**: Replace $\Theta(\ell(\ell - s))$ by $\Theta(\ell(s - \ell))$, i.e., restrict the continuous density to the open interval $(0, s)$ via `Set.indicator (Set.Ioo 0 s)` in `transitDensityAA`, `transitDensityAB`, and `transitDensityA` (`Defs.lean`).
   - **Counterexample theorems** (`Derivation.lean`): `literalTransitDensityAA_eq_zero_of_mem_Ioo`, `integral_literalTransitDensityAA_eq_zero`, `literalTransitMeasureAA_Icc_lt_one`, and `literalTransitDensityAA_erratum_witness` (at $\alpha = \beta = 1$, $s = 2$, $\ell = 1$).

2. **Missing `+` sign in the asymptotic square-root density exponent**
   - **Source location**: Section 2.2, Eq. (29) (`bck_transistLengthDistribution.tex:452`).
   - **Discrepancy**: The first displayed asymptotic approximation for $\tilde{f}_{A|A}(\ell, s)$ writes $\exp[-\alpha \ell - k\alpha(s - \ell) \, 2\alpha\sqrt{k\ell(s-\ell)}]$, omitting the `+` sign before $2\alpha\sqrt{k\ell(s-\ell)}$ (which is present after completing the square in the following line, `bck_transistLengthDistribution.tex:461`).
   - **Repair**: Retain $+ 2\alpha\sqrt{k\ell(s-\ell)}$ so the exponent equals $-\alpha u(\ell)^2$ (`exp_exponent_uFromEll`, `Asymptotics.lean`).
   - **Counterexample theorem** (`Asymptotics.lean`): `literalAsympSqrtExp_erratum_witness` (at $\alpha = k = 1$, $s = 2$, $\ell = 1$, giving $e^{-3} \neq e^0$).

3. **Spurious $1/\mu$ factor in the Section 3 light attenuation exponent**
   - **Source location**: Section 3.1, Eqs. (55) and (56) (`bck_transistLengthDistribution.tex:681, 685`).
   - **Discrepancy**: After defining $\ell$ as the transit length along the oblique chord of total length $s = x/\mu$ (`bck_transistLengthDistribution.tex:665`), the text writes $\psi(x, \mu, \ell) = g(\mu) \exp[-\frac{1}{\mu}\int_0^x \Sigma_t(x')\,dx'] = g(\mu) e^{-\Sigma_t \ell / \mu}$ and carries $e^{-\Sigma_t \ell / \mu}$ into the ensemble integral. Because $\ell = \frac{1}{\mu}\int_0^x \mathbf{1}_A(x')\,dx'$ already includes $1/\mu$, the second division by $\mu$ double-counts $1/\mu$ whenever $\mu \neq 1$. (The subsequent Taylor expansion in Section 3.2, `bck_transistLengthDistribution.tex:706`, correctly uses $e^{-\omega\Sigma_t x/\mu}$ without an extra $1/\mu$.)
   - **Repair**: Use `Real.exp (-σt * ℓ)` in `realizationAngularFlux_eq_exp_neg_mul` and `porousAngularFlux` (`LightTransmission.lean`).
   - **Counterexample theorems** (`LightTransmission.lean`): `literalRealizationFlux_erratum_witness`, `literalPorousAngularFlux_erratum_witness`, and `tendsto_literalPorousAngularFlux_atTop_erratum` (at $\mu = 1/2$, contrasting $\exp(-2)$ against $\exp(-1)$ in the atomic-mix limit).

4. **Incorrect left-hand side variable in the Section 3 Taylor expansion**
   - **Source location**: Section 3.2, Eq. (58) (`bck_transistLengthDistribution.tex:706`).
   - **Discrepancy**: The left-hand side of the second-order Taylor expansion of the exponential attenuation factor writes $e^{-\Sigma_t u}$ rather than $e^{-\Sigma_t \ell(u)}$. At $u = 0$, $e^{-\Sigma_t \cdot 0} = 1$, whereas the right-hand side evaluates to $e^{-\omega \Sigma_t x/\mu} = e^{-\Sigma_t \ell(0)}$.
   - **Repair**: Expand `u ↦ Real.exp (-σt * ellFromU k u s)` around $u = 0$ (`taylorWithinEval_exp_neg_mul_ellFromU`, `exists_pos_abs_sub_exp_neg_mul_ellFromU_le`, `LightTransmission.lean`).
   - **Counterexample theorem** (`LightTransmission.lean`): `literalAttenTaylorLHS_erratum_witness` (at $\sigma_t = k = x = \mu = 1$, $u = 0$: $1 \neq e^{-1/2}$).

5. **Omitted material-$A$ Dirac atom at the boundary $x/\mu = R$ in piecewise charged-particle transmission**
   - **Source location**: Section 4.1, Eq. (70) (`bck_transistLengthDistribution.tex:878–883`).
   - **Discrepancy**: The piecewise display sets $T(x, \mu) = 1$ for $x/\mu < R$, while for $x/\mu \ge R$ it omits the uncollided material-$A$ Dirac term $\omega e^{-\alpha x/\mu} \Theta(R - x/\mu)$. At the boundary $x/\mu = R$ with $\omega > 0$, every trajectory has transit length $\ell \le x/\mu = R$, so the true transmission probability $\int_0^R f_A(\ell, x/\mu)\,d\ell$ is $1$, whereas the literal $x/\mu \ge R$ branch omits $\omega e^{-\alpha R}$ and evaluates to $1 - \omega e^{-\alpha R} < 1$.
   - **Repair**: Define `chargedTransProb` as the exact measure `(transitMeasureA α β ω (x / μ)).real (Iic R)` (`ChargedParticleStopping.lean`), preserving the atom $\omega e^{-\alpha R}$ at $x/\mu = R$ (`chargedTransProb_eq_one_of_le`, `chargedTransProb_eq_integral_of_le`).
   - **Counterexample theorem** (`ChargedParticleStopping.lean`): `erratum_chargedTransPiecewise_boundary_witness`.

6. **Omitted normalization factor $C$ in the asymptotic charged-particle transmission formula**
   - **Source location**: Section 4.1.1, Eq. (72) (`bck_transistLengthDistribution.tex:903`).
   - **Discrepancy**: The approximate asymptotic transmission formula writes $\frac{1}{2}[\mathrm{erf}(\sqrt{\alpha}u_*) - \mathrm{erf}(\sqrt{\alpha}u_-) - \frac{b}{\sqrt{\pi\alpha}}(e^{-\alpha u_*^2} - e^{-\alpha u_-^2})]\Theta(u_* - u_-)$, omitting the normalization factor $C$ from Eq. (43). Without $C$, integrating up to $R = x/\mu > 0$ gives $1/C < 1$ instead of $1$.
   - **Repair**: Include `asympNormC α k ω (x / μ)` in `chargedTransProbAsymp` (`ChargedParticleStopping.lean`), restoring exact normalization (`chargedTransProbAsymp_self`, `chargedTransProbAsymp_mem_Icc`).
   - **Counterexample theorem** (`ChargedParticleStopping.lean`): `erratum_chargedTransAsymp_norm_witness` (at $\alpha = k = R = x = \mu = 1$, $\omega = k/(1+k) = 1/2$: $\mathrm{erf}(1) \neq 1$).

7. **Energy argument $f_A(E, x/\mu)$ instead of slowing-down distance $f_A(\ell(E), x/\mu)$ in the energy spectrum**
   - **Source location**: Section 4.2, Eq. (75) (`bck_transistLengthDistribution.tex:928`; also Eq. (74) at `bck_transistLengthDistribution.tex:924` writes $d\ell/dE = 1/S(E)$ omitting the minus sign from $\ell(E) = \int_E^{E_0} dE'/S(E')$).
   - **Discrepancy**: Evaluating $f_A$ at energy $E$ rather than at $\ell(E) = \int_E^{E_0} dE'/S(E')$ violates the change of variables $\int_0^{E_0} \Phi(E, x/\mu)\,dE = \int_0^R f_A(\ell, x/\mu)\,d\ell$ whenever $S(E) \not\equiv 1$.
   - **Repair**: Define the continuous-density component `energySpectrum α β ω S E₀ E s := transitDensityA α β ω (stoppingDist S E₀ E) s / S E` and the full distributional spectrum `energySpectrumMeasure` (combining the uncollided Dirac delta atoms at $E_0$ and $E(x/\mu)$ with `energySpectrum` on $(0, E_0)$), using `dℓ/dE = -(S E)⁻¹` (`hasDerivAt_stoppingDist`) to prove `integral_energySpectrum_eq`, `energySpectrumMeasure_real_Ici_eq_chargedTransProb`, `electronPartialCurrent_eq_integral_mu`, and `electronTotalPartialCurrent_eq_chargedPartialCurrent` (`ChargedParticleStopping.lean`).
   - **Counterexample theorem** (`ChargedParticleStopping.lean`): `erratum_energySpectrum_arg_witness` (for constant stopping power $S(E) = 2$ on $[0, 2]$ with $R = 1$, $s = 1$, where the literal integral is $1/2$ of the true value).
