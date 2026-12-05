# Lean 4 Formalization of `arXiv:2410.01387v1`

Lean 4 formalization of the mathematical definitions, derivations, probability density solutions,
Rényi/Shannon entropy formulas, and Shannon entropy production rates from *Path Integral for
Multiplicative Noise: Generalized Fokker-Planck Equation and Entropy Production Rate in Stochastic
Processes With Threshold* (`arXiv:2410.01387v1`).

All modules in `Papers/arxiv-2410.01387/` live inside `namespace Papers.arxiv_2410_01387`, reuse
canonical distributions and information-theoretic functionals from `Mathlib`, `TauCeti`, and
`PaperLib`, and build with zero `sorry`s strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Path Integral for Multiplicative Noise: Generalized Fokker-Planck Equation and Entropy Production Rate in Stochastic Processes With Threshold*
- **Author(s)**: F. S. Abril-Bermúdez, C. J. Quimbay, J. E. Trinidad-Segovia, M. A Sánchez-Granero
- **Copyright**: Copyright © 2025 F. S. Abril-Bermúdez, C. J. Quimbay, J. E. Trinidad-Segovia, M. A Sánchez-Granero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.01387 (`arXiv:2410.01387v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes Sections 2–5 and Appendices A–D of
  `apssamp.tex` (`arXiv:2410.01387v1`), including rigorous
  finite-step Jacobian asymptotics, `FP-GIDP` PDE reductions, probability-density proofs for all
  four thresholded processes (`BM`, `GBM`, `LF`, `GLF`), Rényi-to-Shannon limits, closed-form
  entropies, and exact entropy production rates.
- **Empirical / numerical figures and tables**: The Monte Carlo Euler–Maruyama simulations and
  empirical fit metrics (`R²`, `MAE₁`) in `Fig_1.0`–`Fig_1.5` and `Table_1.1`–`Table_1.2`
  (Sections 5.1–5.2) are numerical experiments outside formal proof scope; all analytical
  equations plotted in those sections (`Eq. Entropy Production 10`–`20`) are formally proved.

## Formalization Notes

Several local sign, Jacobian, change-of-variable, moment-convention, derivative, and large-time
asymptotic statement discrepancies in `arXiv:2410.01387v1` are verified via explicit Lean
counterexamples and repaired sharply inside `Papers.arxiv_2410_01387`:

1. **Section 2 — Fourier Inversion Exponent Sign (`Eq. Cumulant Generating Function 3`, `apssamp.tex:204-206`; see also `Eq. STS path integral 12` and `Eq. Drift-free 3`)**:
   - `apssamp.tex:204-206` writes $D_\eta(z) = \int_{\mathbb{R}} \frac{dp}{2\pi} e^{ipz} \widetilde{D}_\eta(p)$ while `Eq. Cumulant Generating Function 4`–`6` (`apssamp.tex:211-224`) use $\widetilde{D}_\eta(p) = \mathbb{E}[e^{ipz}] = \int e^{ipz} D_\eta(z)\,dz$ (matching `MeasureTheory.charFun`). With that forward convention, the `+ipz` kernel returns the reflected density $D_\eta(-z)$ on asymmetric laws.
   - Counterexamples: `Papers.arxiv_2410_01387.fourier_inversion_plus_sign_eq_reflected_gaussian`, `Papers.arxiv_2410_01387.fourier_inversion_plus_sign_counterexample`, and `Papers.arxiv_2410_01387.fourier_inversion_plus_sign_measure_ne` on `gaussianReal 1 1`.
   - Sharp repair: replacing $e^{ipz}$ with $e^{-ipz}$ (`MeasureTheory.Measure.charFunDensity`) recovers $\mu$ (`Papers.arxiv_2410_01387.fourier_inversion_repaired`, `Papers.arxiv_2410_01387.fourier_inversion_repaired_gaussianReal`). Consistently, `Papers.arxiv_2410_01387.driftFreePropagator` (formalizing `Eq. STS path integral 12` and `Eq. Drift-free 3`) also adopts the repaired `-ip(X_f - X_0)` Fourier inversion exponent (`Complex.exp (-(p * (x_f - x₀) * Complex.I))`), matching `MeasureTheory.Measure.charFunDensity` in `charFunDensity_iterate_conv_eq_driftFreePropagator`, `eq_withDensity_iterate_conv`, and `driftFreePropagator_eq_scaled_density`.

2. **Section 3.1 — White-Noise Lagrangian Sign Convention (`Eq. STS path integral 10`, `apssamp.tex:323-324`)**:
   - `apssamp.tex:287-298` (`Eq. STS path integral 6`–`7`) uses weight $\exp(+\mathcal{S}_\eta)$ with $\mathcal{L}_\eta = ip(\dot{X} - \mu) + \mathcal{K}_\eta[\sigma p] - \gamma \sigma \partial_X(\mu/\sigma)$, whereas `apssamp.tex:323-324` (`Eq. STS path integral 10`) prints the Euclidean Onsager–Machlup Lagrangian $\mathcal{L}_{\mathrm{OM}}$ matching $\exp(-\int \mathcal{L}_{\mathrm{OM}}\,dt)$.
   - Verification: `Papers.arxiv_2410_01387.integral_exp_gidpLagrangian_whiteNoise` evaluates the Gaussian momentum integral of $\exp(\mathcal{L}_\eta)$ and `Papers.arxiv_2410_01387.omLagrangian_sign_discrepancy` proves the resulting exponent differs from `omLagrangian γ μ σ dμ dσ xdot` whenever $\sigma \neq 0$ and $\dot{X} \neq \mu$.

3. **Section 4.1 — Change-of-Variable Solution (`Eq. Fokker-Planck 11`, `apssamp.tex:432-436`)**:
   - For $\sigma(x, t) = \rho_0 \mu(x, t)$ and $y'(x) = \mu(x, t)^{-1}$, `apssamp.tex:432-436` (`Eq. Fokker-Planck 11`) states that $\Psi(y, t) = \frac{e^{-\tau V_0}}{\sigma(x, t)} \int_{\mathbb{R}} e^{ip w_x + \tau \mathcal{K}_\eta(p)} \frac{dp}{2\pi}$ solves `Eq. Fokker-Planck 7`–`8`. In white noise, the spatial Jacobian factor $\sigma(x,t)^{-1}$ converts the scalar pullback into a spatial probability density in $x$, which solves the forward Stratonovich PDE rather than `FP-GIDP`.
   - Counterexamples: `Papers.arxiv_2410_01387.eqFP11_not_solution_of_fpGidpWhiteNoiseOp` and `Papers.arxiv_2410_01387.eqFP11_not_solution_of_fpGidpWhiteNoiseIterOp` (non-zero residual `-gaussianPDFReal 0 1 (-1) / 2` for GBM at $(x, t) = (1, 1)$).
   - Sharp repairs: `Papers.arxiv_2410_01387.unscaledChangeOfVar_solves_fpGidp` (the unscaled pullback $\rho_0 \Psi_{\mathrm{const}}(y(x), t)$ annihilates `fpGidpWhiteNoiseIterOp`) and `Papers.arxiv_2410_01387.generalChangeOfVar_solves_forwardStratonovichWhiteNoiseOp` / `Papers.arxiv_2410_01387.eqFP11_solves_forwardStratonovichWhiteNoiseOp` (the $\sigma^{-1}$-normalized `Eq. 11` density annihilates `forwardStratonovichWhiteNoiseOp`).

4. **Section 5.1 — Untruncated GBM First Moment Convention (`apssamp.tex:520` vs. `Eq. Entropy Production 12`, `apssamp.tex:490`)**:
   - `Eq. Entropy Production 12` (`apssamp.tex:490-491`) uses the Stratonovich log-coordinate $w(x) = (\ln x - \ln x_0 - \mu_0 \tau)/\sigma_0$, whereas `apssamp.tex:520` cites the Itô expectation $\mathbb{E}[X(t)] = x_0 e^{\mu_0 \tau}$.
   - Verification: `Papers.arxiv_2410_01387.integral_mul_untruncatedGBMPDF` proves $\int x\,\Psi_{GBM}^{\mathrm{untrunc}}(x,t)\,dx = x_0 e^{(\mu_0 + \sigma_0^2/2)\tau}$ and `Papers.arxiv_2410_01387.integral_mul_untruncatedGBMPDF_ne_itoMean` proves strict inequality against $x_0 e^{\mu_0 \tau}$ for $x_0 > 0, \sigma_0 > 0, t > t_0$.

5. **Section 5.2 — Shannon Entropy Production Rates (`Eq. Entropy Production 19`–`20`, `apssamp.tex:581, 583`) and Rate Sign / Decay (`apssamp.tex:605`)**:
   - **5a (`Eq. Entropy Production 19`–`20`, `apssamp.tex:581, 583`)**: Differentiating `Eq. Entropy Production 17`–`18` in time and taking $q \to 1$ yields final summands $\frac{z_V r}{4\tau^{5/2}}(z_1 z_V)$ (`exactBMRate`) and $\frac{w_3 r}{4\tau^{5/2}}(w_2 w_V)$ (`exactGBMRate`), whereas the printed expressions `paperBMRateRHS` and `paperGBMRateRHS` replace $(z_1 z_V)$ and $(w_2 w_V)$ by $(z_1 z_V - \tau)$ and $(w_2 w_V - \tau)$.
     Exact derivatives: `Papers.arxiv_2410_01387.hasDerivAt_bmShannonEntropyFormula`, `deriv_bmShannonEntropyFormula`, `hasDerivAt_shannonDiffEntropy_thresholdBMPDF`, `deriv_shannonDiffEntropy_thresholdBMPDF`, `hasDerivAt_gbmShannonEntropyFormula`, `deriv_gbmShannonEntropyFormula`, `hasDerivAt_shannonDiffEntropy_thresholdGBMPDF`, `deriv_shannonDiffEntropy_thresholdGBMPDF`.
     Counterexamples: `exactBMRate_sub_paperBMRateRHS`, `deriv_bmShannonEntropyFormula_ne_paperBMRateRHS`, `deriv_bmShannonEntropyFormula_ne_paperBMRateRHS_example`, `deriv_shannonDiffEntropy_thresholdBMPDF_ne_paperBMRateRHS`, `exactGBMRate_sub_paperGBMRateRHS`, `deriv_gbmShannonEntropyFormula_ne_paperGBMRateRHS`, `deriv_gbmShannonEntropyFormula_ne_paperGBMRateRHS_example`, `deriv_shannonDiffEntropy_thresholdGBMPDF_ne_paperGBMRateRHS`.
   - **5b (`apssamp.tex:605`)**: `apssamp.tex:605` asserts unconditional non-negativity for all $\tau > 0$ and large-time $\mathcal{O}(\tau^{-1})$ scaling for both restricted BM and restricted GBM. Under negative drift ($\mu_0 < 0$), both `exact*Rate` and `paper*RateRHS` can be strictly negative (`Papers.arxiv_2410_01387.exactBMRate_neg_example`, `paperBMRateRHS_neg_example`, `exactGBMRate_neg_example`, `paperGBMRateRHS_neg_example`). For nonnegative drift ($\mu_0 \ge 0$), `exactBMRate` is strictly positive (`Papers.arxiv_2410_01387.exactBMRate_pos_of_nonneg`) and decays as $\mathcal{O}(\tau^{-1})$ with $\tau \cdot \text{rate} \to 1/2$ (`tendsto_mul_exactBMRate_atTop_of_nonneg`, `tendsto_exactBMRate_atTop_of_nonneg`). For positive-drift GBM ($\mu_0 > 0$), `exactGBMRate` converges to $\mu_0 > 0$ ($\Theta(1)$) (`Papers.arxiv_2410_01387.tendsto_exactGBMRate_atTop_of_pos`, `eventually_pos_exactGBMRate_atTop_of_pos`).

6. **Appendices A & B — Time-Dependent Jacobian Term (`Eq. STS Jacobian 7`, `apssamp.tex:689-690`) and Telescoping Boundary Index (`Eq. Drift-free 2`, `apssamp.tex:724`)**:
   - In `apssamp.tex:689-690`, rewriting $\prod_{k=0}^{N-1} \sigma_k^{-1}$ introduces a spurious $-\partial_t \ln \sigma$ term inside the continuum integral in `Eq. STS Jacobian 7` (the final `Eq. STS Jacobian 9` cancels it). `Papers.arxiv_2410_01387.tendsto_normalized_det_discreteNoiseMap` establishes the exact $C^1$ limit without $-\partial_t \ln \sigma$, and `Papers.arxiv_2410_01387.sts_jacobian_time_deriv_discrepancy` gives a concrete discrepancy witness for $\sigma(x,t) = e^t$, $\mu \equiv 0$, $X \equiv 0$.
   - In `apssamp.tex:724`, summing $\sum_{n=0}^{N-1} p_{n+1}(X_{n+1} - X_n)$ yields boundary term $-p_1 X_0$ rather than $-p_0 X_0$ (the final collapsed `Eq. Drift-free 2` at `apssamp.tex:729` is unaffected by the $\delta(p_{n+1}-p_n)$ constraints). Verified in `Papers.arxiv_2410_01387.discrete_telescoping_phase` and `discrete_telescoping_phase_boundary_counterexample`.

## Module Structure

- [../arxiv-2410.01387.lean](Papers/arxiv_2410_01387/): Umbrella export of all formalization
  modules for `arXiv:2410.01387v1`.
- [Defs.lean](Papers/arxiv_2410_01387/Defs.lean): Shared definitions and `@[simp]`/`_def` APIs for `polyCGF`, `bmCGF`,
  `lfCGF`, `gidpLagrangian`, `gidpHamiltonian`, `omLagrangian`, `msrjdHamiltonian`,
  `feynmanKacFunctional`, `fpGidpWhiteNoiseOp`, `fpGidpWhiteNoiseIterOp`, `fpGidpPolyOp`,
  `forwardStratonovichWhiteNoiseOp`, `thresholdBMPDF`, `thresholdGBMPDF`, `thresholdLFPDF`,
  `thresholdGLFPDF`, `renyiEntropyWithGauge`, `bmRenyiEntropyFormula`, `gbmRenyiEntropyFormula`,
  `bmShannonEntropyFormula`, `gbmShannonEntropyFormula`, `exactBMRate`, `paperBMRateRHS`,
  `exactGBMRate`, and `paperGBMRateRHS`.
- [CumulantsAndPathIntegral.lean](Papers/arxiv_2410_01387/CumulantsAndPathIntegral.lean): Sections 2–3 and Appendices A–B
  (`Eq. CGF 3`–`6`, `Eq. STS path integral 7`–`14`, `Eq. STS Jacobian 1`–`9`,
  `Eq. Drift-free 1`–`3`), including characteristic-function cumulants, Fourier inversion disproof
  and repair, second-order matrix determinant expansion, $C^1$ discrete-to-continuum Jacobian
  convergence, Legendre/MSRJD/OM connections, and convolution-power drift-free propagators.
- [FokkerPlanck.lean](Papers/arxiv_2410_01387/FokkerPlanck.lean): Section 4 and Appendix C (`Eq. Fokker-Planck 3`–`11`,
  `Eq. Feynman-Kac 1`–`3`), including Feynman–Kac trajectory ODEs, $\gamma$-independence for
  proportional drift and diffusion, constant-coefficient Gaussian and polynomial-CGF propagators,
  disproof and two sharp repairs of `Eq. Fokker-Planck 11`, and short-time generator limits.
- [ThresholdProcesses.lean](Papers/arxiv_2410_01387/ThresholdProcesses.lean): Section 5.1 (`Eq. Entropy Production 1`–`15`),
  including BM/LF CGF scaling, Nolan `S₁ ↔ S₀` stable characteristic-exponent bridge, canonical
  identifications with `TauCeti` truncated normal and log-normal densities, `lfSurvival`
  positivity, `IsProbabilityDensity` proofs for all four thresholded PDFs, threshold-free
  limits, and untruncated GBM first-moment evaluation.
- [RenyiEntropy.lean](Papers/arxiv_2410_01387/RenyiEntropy.lean): Section 5.2 (`Eq. Entropy Production 16`–`18`) and
  Appendix D (`Eq. Shannon Entropy 1`), including general Rényi-to-Shannon convergence, $L^q$
  integrability and closed-form Rényi and Shannon differential entropies for restricted BM and GBM,
  $q \to 1$ convergence, and threshold-free entropy limits.
- [EntropyProduction.lean](Papers/arxiv_2410_01387/EntropyProduction.lean): Section 5.2 (`Eq. Entropy Production 19`–`20`
  and `apssamp.tex:586, 605`), including exact time derivatives of the BM and GBM Shannon
  entropies, counterexamples and discrepancy identities for the literal printed RHSs, threshold-free
  rate limits, negative-drift sign counterexamples, strict BM positivity for $\mu_0 \ge 0$, and
  large-time asymptotics ($\mathcal{O}(\tau^{-1})$ for BM vs. $\Theta(1)$ for positive-drift GBM).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2410_01387'
```
