# Tackling the Curse of Dimensionality in Fractional and Tempered Fractional PDEs with Physics-Informed Neural Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of the mathematical definitions, integral-expectation representations, Gaussian quadrature rules, and analytical benchmark constructions from Zheyuan Hu, Kenji Kawaguchi, Zhongqiang Zhang, and George Em Karniadakis, *Tackling the Curse of Dimensionality in Fractional and Tempered Fractional PDEs with Physics-Informed Neural Networks* (`arXiv:2406.11708v1`, `0_main_tfPINN.tex`).

## Formalization Notes

All references below are to `0_main_tfPINN.tex` (`arXiv:2406.11708v1`, Zheyuan Hu, Kenji Kawaguchi, Zhongqiang Zhang, and George Em Karniadakis, *Tackling the Curse of Dimensionality in Fractional and Tempered Fractional PDEs with Physics-Informed Neural Networks*).

1. **Missing lower-order $\lambda$-shift term in the conjugated time-tempered Caputo identity (Eq. (4), lines 175 and 343)**:
   - **Compiled source statement**: Line 175 writes
     $$\frac{\partial^{\gamma,\lambda} f(t)}{\partial t^\gamma} := \frac{1}{\Gamma(1 - \gamma)} \int_0^t \exp(-\lambda(t - \tau))(t - \tau)^{-\gamma}\frac{\partial f(\tau)}{\partial \tau}\,d\tau = e^{-\lambda t} \frac{\partial^{\gamma} (e^{\lambda t} f(t))}{\partial t^\gamma}, \quad 0 < \gamma < 1,$$
     and line 343 repeats that the time-tempered fractional derivative reduces directly to the untempered Caputo derivative of $e^{\lambda t} f(t)$.
   - **Note**: Differentiating $\tau \mapsto e^{\lambda \tau} f(\tau)$ inside the Caputo integral produces $\lambda e^{\lambda \tau} f(\tau) + e^{\lambda \tau} f'(\tau)$, so
     $$e^{-\lambda t} \, {}^C D_{0^+}^\gamma(e^{\lambda \cdot} f)(t) = \frac{\partial^{\gamma,\lambda} f(t)}{\partial t^\gamma} + \frac{\lambda}{\Gamma(1 - \gamma)} \int_0^t e^{-\lambda(t - \tau)} (t - \tau)^{-\gamma} f(\tau)\,d\tau.$$
     The extra lower-order tempered Riemann–Liouville integral vanishes identically only when $\lambda = 0$ or $f \equiv 0$, and does not vanish in general even when $f(0) = 0$.
   - **Counterexample & amended statement (`Papers/arxiv_2406_11708/TimeFractional.lean`)**:
     - Counterexample: `temperedCaputoIntegral_ne_temperedCaputoConj` (and concrete instantiation `temperedCaputoIntegral_ne_temperedCaputoConj_half` at $\gamma = 1/2$, $\lambda = 1$, $t = 1$, $f = \mathrm{id}$, with $f(0) = 0$).
     - Amended identity: `temperedCaputoConj_eq_temperedCaputoIntegral_add`.

2. **Omitted $\Gamma(1 - \gamma)^{-1}$ normalization in the time-fractional Beta expectation and Gauss–Jacobi quadrature identities (Eq. (17), Eqs. (24)–(25), and Appendix B.1, lines 300, 380–383, 700–712)**:
   - **Compiled source statement**: Lines 300, 380–383, and 700–712 write
     $$\frac{\partial^\gamma f(t)}{\partial t^\gamma} = \frac{\gamma}{1 - \gamma} t^{1-\gamma} \mathbb{E}_{\tau \sim \mathrm{Beta}(1-\gamma, 1)}\!\left[\frac{f(t) - f(t - t\tau)}{t\tau}\right] + \frac{f(t) - f(0)}{t^\gamma}$$
     (and analogously in the integral, Gauss–Jacobi quadrature, and $\mathrm{Beta}(1 - \gamma_H, 1)$ importance-sampling displays), omitting the overall factor $\Gamma(1 - \gamma)^{-1}$ from the Caputo definition $\frac{1}{\Gamma(1 - \gamma)} \int_0^t (t - \tau)^{-\gamma} f'(\tau)\,d\tau$.
   - **Note**: Integrating by parts on $\int_0^t (t - \tau)^{-\gamma} f'(\tau)\,d\tau$ yields $\gamma \int_0^t \tau^{-\gamma} \frac{f(t) - f(t - \tau)}{\tau}\,d\tau + \frac{f(t) - f(0)}{t^\gamma}$, which must still be multiplied by $\Gamma(1 - \gamma)^{-1}$. For every $0 < \gamma < 1$, we have $1 - \gamma \in (0, 1)$ and hence $\Gamma(1 - \gamma) > 1$ (`one_lt_gamma_of_mem_Ioo`), so the unnormalized right-hand side exceeds the true Caputo derivative by a factor of $\Gamma(1 - \gamma) > 1$ whenever $\partial^\gamma f(t)/\partial t^\gamma > 0$.
   - **Counterexamples & amended statements (`Papers/arxiv_2406_11708/TimeFractional.lean`)**:
     - Counterexamples: `caputoDeriv_ne_unnormalizedCaputoExpectation` and `caputoDeriv_ne_unnormalizedCaputoIntegral` on $f = \mathrm{id}$ for any $0 < \gamma < 1$ and $t > 0$.
     - Amended identities: `caputoDeriv_eq_betaMeasure_expectation`, `caputoDeriv_eq_div_gamma_mul_unit_integral`, `caputoGaussJacobiApprox_poly_eq_caputoDeriv`, and `caputoDeriv_eq_importanceSampling_betaMeasure`.

3. **Normalizing constant convention mismatch at $\lambda = 0$ between $(-\Delta_\lambda)^{\alpha/2}$ and $(-\Delta)^{\alpha/2}$ (Eq. (5), line 185)**:
   - **Compiled source statement**: Lines 180–185 define
     $$(-\Delta_\lambda)^{\alpha/2} u := C_{d,\alpha,\lambda} \, \mathrm{P.V.} \int_{\mathbb{R}^d} \frac{u(\boldsymbol{x}) - u(\boldsymbol{y})}{\exp(\lambda \Vert \boldsymbol{x} - \boldsymbol{y} \Vert)\Vert \boldsymbol{x} - \boldsymbol{y} \Vert^{d+\alpha}}\,d\boldsymbol{y}, \qquad C_{d,\alpha,\lambda} = \frac{\Gamma(d/2)}{2\pi^{d/2}|\Gamma(-\alpha)|},$$
     and state on line 185 that when $\lambda = 0$, $(-\Delta_\lambda)^{\alpha/2}$ becomes the fractional Laplacian $(-\Delta)^{\alpha/2}$ defined in Eq. (13) (lines 275–279) with $C_{d,\alpha} = \frac{2^\alpha \Gamma((d+\alpha)/2)}{\pi^{d/2}|\Gamma(-\alpha/2)|}$.
   - **Note**: While the singular integral kernel at $\lambda = 0$ coincides with the standard hypersingular integral, $C_{d,\alpha,\lambda}$ does not depend on $\lambda$ and does not equal $C_{d,\alpha}$: by the Gamma duplication and reflection identities,
     $$0 < \frac{C_{d,\alpha,\lambda}}{C_{d,\alpha}} = \frac{\Gamma(d/2)\,|\cos(\pi\alpha/2)|\,\Gamma((\alpha + 1)/2)}{\sqrt{\pi}\,\Gamma((d + \alpha)/2)} < 1$$
     for every $d \ge 1$ and $\alpha \in (0, 2) \setminus \{1\}$ (at $\alpha = 1$, $\Gamma(-\alpha)$ has a simple pole in Eq. (5)).
   - **Counterexample & repaired comparison (`Papers/arxiv_2406_11708/TemperedLaplacian.lean`)**:
     - Counterexample: `temperedFracLaplacian_zero_ne_fracLaplacian` for the smooth compactly supported radial bump $u(x) = (\max(0, 1 - \Vert x \Vert^2))^2$ on $\mathbb{R}$ at $x = 0$ and $\alpha = 1/2$.
     - Exact ratio and strict inequality: `temperedFracLaplacianConst_div_fracLaplacianConst` and `temperedFracLaplacianConst_lt_fracLaplacianConst`.

4. **Opposite sign convention in Table 1 (lines 428–434) relative to Eq. (13) (line 276)**:
   - **Compiled source statement**: Table 1 (lines 428–434) lists four unit-ball test functions $u(x)$ in the left column and formulas $-2^\alpha \Gamma(\dots)$ with a leading minus sign in the right column headed $(-\Delta)^{\alpha/2} u(x)$ (following Dyda (2012), whose operator $\Delta^{\alpha/2} = -(-\Delta)^{\alpha/2}$ carries the opposite sign).
   - **Note**: Under Eq. (13) (line 276), $(-\Delta)^{\alpha/2} u(x) = C_{d,\alpha} \, \mathrm{P.V.} \int_{\mathbb{R}^d} \frac{u(x) - u(y)}{\Vert x - y \Vert^{d+\alpha}}\,dy$ with $C_{d,\alpha} > 0$, which yields positive evaluations across the unit ball for rows 1–4 whenever the spatial polynomial factor and coordinate $x_i$ are positive (for instance, at $x = 0$ for rows 1–2 and at $x = \frac{1}{2} e_i$ for rows 3–4):
     $$(-\Delta)^{\alpha/2} u_1(x) = 2^\alpha \Gamma\!\left(\frac{\alpha}{2} + 1\right)\Gamma\!\left(\frac{\alpha + d}{2}\right)\Gamma\!\left(\frac{d}{2}\right)^{-1} > 0,$$
     whereas Table 1 states their negations.
   - **Counterexamples & full unit-ball evaluations (`Papers/arxiv_2406_11708/DydaExactSolutions.lean`)**:
     - Counterexamples witnessing the Table 1 sign discrepancy against Eq. (13) for all four rows: `fracLaplacian_dydaRadial₀_zero_ne_neg` (row 1), `fracLaplacian_dydaRadial₁_zero_ne_neg` (row 2), `fracLaplacian_dydaLinear₀_ne_neg` (row 3, at $x = \frac{1}{2} e_i$), and `fracLaplacian_dydaLinear₁_ne_neg` (row 4, at $x = \frac{1}{2} e_i$).
     - Full unit-ball (`x ∈ Metric.ball 0 1`) evaluations of Table 1 rows 1–4 and Eq. (29): `fracLaplacian_dydaRadial₀`, `fracLaplacian_dydaRadial₁`, `fracLaplacian_dydaLinear₀`, `fracLaplacian_dydaLinear₁`, and `fracLaplacian_dydaAnisotropicExact`, together with the origin specializations `fracLaplacian_dydaRadial₀_zero`, `fracLaplacian_dydaRadial₀_zero_pos`, `fracLaplacian_dydaRadial₁_zero`, `fracLaplacian_dydaLinear₀_zero`, `fracLaplacian_dydaLinear₁_zero`, and `fracLaplacian_dydaAnisotropicExact_zero`.

## Source & Attribution

- **Title**: *Tackling the Curse of Dimensionality in Fractional and Tempered Fractional PDEs with Physics-Informed Neural Networks*
- **Author(s)**: Zheyuan Hu, Kenji Kawaguchi, Zhongqiang Zhang, George Em Karniadakis
- **Copyright**: Copyright © 2024 Zheyuan Hu, Kenji Kawaguchi, Zhongqiang Zhang, George Em Karniadakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.11708 (`arXiv:2406.11708v1`); DOI: https://doi.org/10.1016/j.cma.2024.117448; Computer Methods in Applied Mechanics and Engineering Volume 432, Part B, 1 December 2024, 117448
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All declarations are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2406_11708`:

- **Time-fractional and time-tempered Caputo calculus (`Papers.arxiv_2406_11708.TimeFractional`)**:
  - Time-tempered Caputo fractional derivative `temperedCaputoIntegral` and exponential conjugation `temperedCaputoConj` (Eq. (4)), reduction at $\lambda = 0$ to `MeasureTheory.caputoDeriv`, complexification bridge to `MeasureTheory.caputoSubstantialDeriv`, and the exact Leibniz shift identity `temperedCaputoConj_eq_temperedCaputoIntegral_add`.
  - Integration-by-parts representation on $(0, t)$ and $(0, 1)$, `ProbabilityTheory.betaMeasure (1 - γ) 1` expectation identity `caputoDeriv_eq_betaMeasure_expectation` (Eqs. (17), (24)), rescaled `(0, 1 - γ)` Gauss–Jacobi quadrature `caputoGaussJacobiApprox` (Eq. (25)) with exactness on polynomials of degree $\le 2N$ (`caputoGaussJacobiApprox_poly_eq_caputoDeriv`), and Appendix B.1 `betaMeasure (1 - γ_H) 1` importance sampling with logistic-sigmoid order parameterization `sigmoidOrderParam` (Eq. (37)).
- **Spatial fractional and tempered fractional Laplacians (`Papers.arxiv_2406_11708.TemperedLaplacian`)**:
  - Pointwise hypersingular operators `fracLaplacian` and `temperedFracLaplacian` (Eqs. (5), (13)), normalizing constants `fracLaplacianConst` and `temperedFracLaplacianConst`, exact constant ratio `temperedFracLaplacianConst_div_fracLaplacianConst`, local $C^2$ integrability of symmetric second differences (`integrable_secondDiff_tempered`), Cauchy principal value convergence (`tendsto_principalValue_tempered`), ball/exterior decomposition at radius $r_0 > 0$ (`fracLaplacian_eq_const_mul_ball_add_ext`, Eq. (14)), and radial truncation (`truncatedTemperedSingularIntegral`).
- **Spherical Beta/Gamma expectations & exterior collapse (`Papers.arxiv_2406_11708.PolarExpectations`)**:
  - Polar pushforward identities over `TauCeti.Probability.uniformSphereMeasure E`, joint `Beta(2 - α, 1)` and `Beta(α, 1)` spherical expectation formulas for MC-fPINN (`ballSingularIntegral_eq_beta_sphere_expectation`, `extSingularIntegral_eq_beta_sphere_expectation`, Eqs. (15)–(16)), support-diameter exterior collapse `extSingularIntegral_eq_of_diam_le` when $\mathrm{diam}(\Omega) \le r_0$ (Section 4.2, Eq. (23)), `Gamma(2 - α, λ)` spherical expectation representation for MC-tfPINN (`temperedSingularIntegral_eq_gamma_sphere_expectation`, Eq. (19)), $O(\varepsilon^{2 - \alpha})$ radial truncation bias bound (`abs_temperedSingularIntegral_sub_truncated_le`), and Appendix B.2 `Gamma(2 - α_H, 1)` inverse-problem rescaling (`temperedSingularIntegral_eq_rescaled_gamma_sphere_expectation`).
- **Radial Gauss–Jacobi & generalized Gauss–Laguerre quadrature (`Papers.arxiv_2406_11708.RadialQuadrature`)**:
  - Rescaled `(0, 1 - α)` Gauss–Jacobi radial quadrature on $(0, r_0)$ (`fracLaplacianBallQuadApprox`, `improvedMcFpinnApprox`, `improvedMcFpinnSampledApprox`, Eqs. (20)–(23)) and rate-$\lambda$ generalized Gauss–Laguerre radial quadrature on $(0, \infty)$ (`temperedLaplacianQuadApprox`, `improvedMcTfpinnApprox`, `improvedMcTfpinnSampledApprox`, Eqs. (26)–(28)), including node/weight positivity, exact kernel mass sums, polynomial exactness up to degree $2N - 1$, and exactness on radial second-difference quotients of polynomials of degree $\le 2N + 1$.
- **PDE operators, PINN losses & fabricated benchmarks (`Papers.arxiv_2406_11708.PdeAndBenchmarks`)**:
  - Tempered fractional advection-diffusion operator `temperedFractionalPdeOp` (Eqs. (1), (6)), hard-constrained exterior-boundary and space-time unit-ball surrogate ansatzes `hardBoundaryAnsatz`, `unitBallHardFactor`, and `spaceTimeUnitBallAnsatz` (Eqs. (3), (7), (33)–(34)), forward and inverse empirical PINN loss functionals (`pinnInitialLoss`, `pinnResidualLoss`, `pinnDataLoss`, `pinnForwardLoss`, `pinnInverseLoss`, Eqs. (8)–(12)), and regularity, boundedness, principal-value convergence, and `Gamma(2 - α, λ)` expectation representations for the high-dimensional two-body and three-body benchmark solutions (`twoBodyFabricatedSol`, `threeBodyFabricatedSol`, `timeDependentTwoBodySol`, Eqs. (30)–(31), (35)).
- **Dyda (2012) unit-ball exact solutions (`Papers.arxiv_2406_11708.SphereMoments`, `Papers.arxiv_2406_11708.DydaOneDimCore`, `Papers.arxiv_2406_11708.DydaOneDim`, `Papers.arxiv_2406_11708.DydaExactSolutions`)**:
  - Uniform unit-sphere second, bilinear, fourth, and mixed 3-1 moments (`integral_inner_sq_uniformSphereMeasure`, `integral_inner_mul_inner_uniformSphereMeasure`, `integral_inner_pow_four_uniformSphereMeasure`, `integral_inner_cube_mul_inner_uniformSphereMeasure`), one-dimensional Dyda hypersingular integral evaluations for every interior point $t_0 \in (-1, 1)$ (`integral_Ioi_secondDiff_dyda1D₀`, `integral_Ioi_secondDiff_dyda1D₁`, `integral_Ioi_secondDiff_dyda1D₂`, `integral_Ioi_secondDiff_dyda1D₃`), unit-ball basis functions `dydaRadial₀`, `dydaRadial₁`, `dydaLinear₀`, `dydaLinear₁` (Table 1, rows 1–4), anisotropic exact fractional Poisson solution `dydaAnisotropicExact` (Eq. (29)), scalar homogeneity and additivity of `fracLaplacian`, and full unit-ball (`x ∈ Metric.ball 0 1`) evaluations for all four rows of Table 1 and Eq. (29) (`fracLaplacian_dydaRadial₀`, `fracLaplacian_dydaRadial₁`, `fracLaplacian_dydaLinear₀`, `fracLaplacian_dydaLinear₁`, `fracLaplacian_dydaAnisotropicExact`), along with their origin specializations and Table 1 sign-discrepancy counterexamples.

Section 5 and Appendix A also report empirical JAX neural-network training timings and relative $L_2$/$L_1$ numerical accuracy tables across dimensions $d \in \{10, 100, 1000, 10000, 100000\}$; those experimental runtime/accuracy measurements are computational benchmarks rather than mathematical theorems, whereas the underlying analytical solutions and integral/quadrature identities are formalized above.

## File Map

- `Papers/arxiv_2406_11708/TimeFractional.lean`: time-fractional and time-tempered Caputo derivatives, Beta expectations, Gauss–Jacobi time quadrature, and inverse-problem importance sampling.
- `Papers/arxiv_2406_11708/TemperedLaplacian.lean`: spatial fractional and tempered fractional Laplacians, normalizing constants, principal-value convergence, and ball/exterior splitting.
- `Papers/arxiv_2406_11708/PolarExpectations.lean`: spherical Beta/Gamma expectation representations, radial truncation error bound, support-diameter exterior collapse, and Appendix B.2 rescaling.
- `Papers/arxiv_2406_11708/RadialQuadrature.lean`: radial Gauss–Jacobi and generalized Gauss–Laguerre quadrature rules and polynomial exactness theorems.
- `Papers/arxiv_2406_11708/PdeAndBenchmarks.lean`: PDE operator, PINN loss functionals, and high-dimensional two-body/three-body fabricated benchmarks.
- `Papers/arxiv_2406_11708/SphereMoments.lean`: quadratic, bilinear, quartic, and mixed 3-1 moments of `TauCeti.Probability.uniformSphereMeasure`.
- `Papers/arxiv_2406_11708/DydaOneDimCore.lean`: 1D Dyda basis functions, regularity/boundedness, 1D hypersingular bridge, Beta-quotient evaluations, Möbius automorphisms on `(-1, 1)`, and second-order cancellation/collar lemmas.
- `Papers/arxiv_2406_11708/DydaOneDim.lean`: exact 1D Dyda hypersingular integral identities at every interior point $t_0 \in (-1, 1)$ for $0 < \alpha < 2$.
- `Papers/arxiv_2406_11708/DydaExactSolutions.lean`: Dyda (2012) unit-ball basis functions, anisotropic exact solution (Eq. (29)), full unit-ball evaluations of Table 1 rows 1–4 and Eq. (29), origin specializations, and sign-discrepancy counterexamples.
- `## Formalization Notes`: formalization notes documenting four statement discrepancies in `arXiv:2406.11708v1` with compiling counterexamples and amended statements.
