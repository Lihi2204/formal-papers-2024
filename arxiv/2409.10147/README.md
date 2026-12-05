# Aggregation-Diffusion in Heterogeneous Environments (`arXiv:2409.10147v1`)

Lean 4 formalization of the analytical results in Jonathan R. Potts, *"Aggregation-diffusion in heterogeneous environments"* (`arXiv:2409.10147v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following typographical discrepancies in Jonathan R. Potts, *"Aggregation-diffusion in heterogeneous environments"* (`arXiv:2409.10147v1`, `adh_potts.tex`) were identified and resolved during formalization. Each discrepancy is accompanied by a compiling counterexample on genuine model carriers in [`ErrataExamples.lean`](Papers/arxiv_2409_10147/ErrataExamples.lean).

### 1. Leading Coefficient in the Laplace Energy Functional (Section 3, Equation `eq:energy`, line 300)

- **Source statement**: Equation (`eq:energy`) writes the energy functional for Equation (`eq:aggdiffnd`) as
  $$E_1[u] = \int_{-\infty}^\infty u\left[(1 - \gamma)u - 2A - \gamma K_m \ast u\right]\,\mathrm{d}x,$$
  and Equation (`eq:energy_change`) (line 305) states that
  $$\frac{\mathrm{d}E_1}{\mathrm{d}t} = -\int_{-\infty}^\infty 2u\left(\frac{\partial}{\partial x}\left[u - A - \gamma K_m \ast u\right]\right)^2\,\mathrm{d}x.$$
- **Note**: Because the chemical potential in Equation (`eq:aggdiffnd`) is $u - A - \gamma K_m \ast u$ (rather than $(1 - \gamma)u - A - \gamma K_m \ast u$), differentiating the printed $E_1[u]$ produces an extra $-2\gamma \int_{-\infty}^\infty u\,\partial_t u\,\mathrm{d}x$ term and violates both Equation (`eq:energy_change`) and the unified reduced energy identity in Appendix A (line 612).
- **Resolution & counterexample**: [`laplaceEnergy`](Papers/arxiv_2409_10147/EnergyDissipation.lean) uses the corrected leading term $u$ inside the bracket and satisfies [`laplaceEnergy_hasDerivAt`](Papers/arxiv_2409_10147/EnergyDissipation.lean) (`eq:energy_change`) and [`laplaceEnergy_singleClumpAnsatz_eq`](Papers/arxiv_2409_10147/SingleClump.lean). [`laplaceEnergyPrinted`](Papers/arxiv_2409_10147/EnergyDissipation.lean) records the printed functional, and [`erratum_laplaceEnergy_printed_dissipation_ne`](Papers/arxiv_2409_10147/ErrataExamples.lean) exhibits a smooth, compactly supported, non-negative test family violating Equation (`eq:energy_change`) at $\gamma = 2, m = 1, A = 0$.

### 2. Fourier Coefficient Symbols and Constant-Mode Sign in Proposition 2 (Section 3, `thm:ss2`, lines 265 and 285)

- **Source statement**: Equation (`eq:up4`) (line 265) writes
  $$u_P(x) = \alpha_0 + \sum_{n=1}^\infty \frac{2}{2(1-\gamma) + \gamma\sigma^2 n^2\pi^2}\left[\alpha_n \cos(n\pi x) + \beta_n \sin(n\pi x)\right],$$
  and line 285 states that Equation (`eq:adfo_ssz2`) is solved by setting $\alpha_0 = (c - a_0)/(\gamma - 1)$.
- **Note**: In Equation (`eq:up4`), the environmental Fourier coefficients $a_n, b_n$ from Equation (`eq:axnd`) are misprinted as $\alpha_n, \beta_n$. In line 285, matching the constant mode $(1 - \gamma)\alpha_0 = c + a_0$ of $c + A(x) = (1 - \gamma)u_\ast(x) - \frac{\gamma\sigma^2}{2}u_\ast''(x)$ requires $\alpha_0 = (c + a_0)/(1 - \gamma) = (-c - a_0)/(\gamma - 1)$ rather than $(c - a_0)/(\gamma - 1)$.
- **Resolution & counterexample**: [`fourthOrderParticularSol`](Papers/arxiv_2409_10147/SteadyStates.lean) and [`fourthOrder_steadyState_classification`](Papers/arxiv_2409_10147/SteadyStates.lean) use $a_n, b_n$ and $\alpha_0 = (c + a_0)/(1 - \gamma)$. [`erratum_fourthOrderParticularSol_coeff_ne`](Papers/arxiv_2409_10147/ErrataExamples.lean) and [`erratum_fourthOrderParticularSol_const_mode_ne`](Papers/arxiv_2409_10147/ErrataExamples.lean) verify that the printed expressions fail Equation (`eq:adfo_ssz2`).

### 3. Trigonometric Argument in Appendix A Convolutions (Appendix A, Equations `eq:kmcos2` and `eq:kmsin2`, lines 608–610)

- **Source statement**: Equations (`eq:kmcos2`) and (`eq:kmsin2`) write
  $$K_m \ast \cos\left(\frac{x\pi}{r_1}\right) = \frac{1}{\gamma}\cos(n\pi x), \qquad K_m \ast \sin\left(\frac{x\pi}{r_1}\right) = \frac{1}{\gamma}\sin(n\pi x).$$
- **Note**: Since $K_m \ast \cos(\omega\,\cdot)(x) = \frac{m^2}{m^2 + \omega^2}\cos(\omega x)$ and $r_1 = \sqrt{\pi^2 / (m^2(\gamma - 1))}$ gives $\omega = \pi / r_1$ with $\frac{m^2}{m^2 + \pi^2/r_1^2} = \frac{1}{\gamma}$, the right-hand side argument is $x\pi / r_1$ rather than $n\pi x$.
- **Resolution & counterexample**: [`laplaceConv_cos_div_r1`](Papers/arxiv_2409_10147/Model.lean) and [`laplaceConv_sin_div_r1`](Papers/arxiv_2409_10147/Model.lean) prove the identities with argument $x\pi / r_1$, while [`erratum_laplaceConv_cos_printed_ne`](Papers/arxiv_2409_10147/ErrataExamples.lean) and [`erratum_laplaceConv_sin_printed_ne`](Papers/arxiv_2409_10147/ErrataExamples.lean) give explicit counterexamples at $m = 1, \gamma = 5, n = 1, x = \pi/4$.

### 4. Missing Factor of $1/2$ on the Quadratic Term for $\gamma = 1$ (Appendix C, Equations `eq:aggdiff_ss_app2` and `eq:adfo2_ssz2_app`, lines 679 and 696)

- **Source statement**: Integrating $u_\ast''(x) = A''(x) - m^2 c - m^2 A(x)$ (`eq:aggdiff_ss_app`) and $u_\ast''(x) = -\frac{2}{\sigma^2}(c + A(x))$ (`eq:adfo_ssz2_app`) twice with $B''(x) = A(x)$, Equations (`eq:aggdiff_ss_app2`) and (`eq:adfo2_ssz2_app`) print
  $$u_\ast(x) = A(x) - m^2 c x^2 - m^2 B(x), \qquad u_\ast(x) = -\frac{2}{\sigma^2}\left(c x^2 + B(x)\right).$$
- **Note**: Because $\frac{\mathrm{d}^2}{\mathrm{d}x^2}(x^2) = 2$, integrating a constant term $c$ twice yields $\frac{1}{2} c x^2$ rather than $c x^2$; differentiating the printed formulas produces $2c$ in place of $c$.
- **Resolution & counterexample**: [`laplace_steadyState_singular_classification`](Papers/arxiv_2409_10147/SteadyStates.lean) and [`fourthOrder_steadyState_singular_classification`](Papers/arxiv_2409_10147/SteadyStates.lean) prove the corrected formulas with $\frac{1}{2} c x^2$, while [`erratum_laplaceSingularSol_printed_ode_ne`](Papers/arxiv_2409_10147/ErrataExamples.lean) and [`erratum_fourthOrderSingularSol_printed_ode_ne`](Papers/arxiv_2409_10147/ErrataExamples.lean) show that the printed expressions fail Equations (`eq:aggdiff_ss_app`) and (`eq:adfo_ssz2_app`).

## Source & Attribution

- **Title**: *Aggregation-diffusion in heterogeneous environments*
- **Author(s)**: Jonathan R. Potts
- **Copyright**: Copyright © 2025 Jonathan R. Potts (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10147 (`arXiv:2409.10147v1`); arXiv q-bio.PE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers every analytical definition, equation, proposition, energy dissipation law, steady-state classification, single-clump reduced energy reduction, and homogeneous energy-minimisation proof in `arXiv:2409.10147v1` under standard Lean axioms:

- **Section 2 (`sec:model`)**: Dimensional and non-dimensionalised 1D aggregation-diffusion PDEs with general diffusion exponent $k$, quadratic diffusion ($k = 2$), fourth-order Cahn–Hilliard-type local closure, symmetric Laplace kernel $K_m(x) = \frac{m}{2} e^{-m|x|}$ (mass and variance $\sigma^2 = 2/m^2$), periodic Fourier environmental landscapes $A(x)$, and total population mass $p = \int_{-\infty}^\infty u(x,t)\,\mathrm{d}x$.
- **Section 3 (`sec:ssem`) & Appendix C (`sec:AppC`)**: Constant-coefficient second-order ODE classification on connected open subsets of $\mathbb{R}$, full classification of bounded-support steady states on connected components of $\{x \mid u_\ast(x) \neq 0\}$ for $\gamma \neq 1$ (Propositions 1 and 2, `thm:ss1` and `thm:ss2`) and in the singular regime $\gamma = 1$ (Appendix C), Lyapunov energy functionals $E_1[u]$ and $E_2[u]$, exact energy dissipation laws ($\mathrm{d}E_1/\mathrm{d}t \le 0$ and $\mathrm{d}E_2/\mathrm{d}t \le 0$ for $u \ge 0$, vanishing at steady state), and conservation of total mass.
- **Section 4 (`sec:scl`) & Appendix A (`sec:AppA`)**: Single-clump resource landscape $A(x) = a_n[1 + \cos(n\pi x)]\mathbf{1}_{|x| < 1/n}$, characteristic radii $r_0$ and $r_1$, homogeneous aggregation profile, symmetric single-clump steady-state ansatz, closed-form mass normalisation $\alpha_0$ and boundary continuity amplitude $Q$, unified reduced energy functional across both the fourth-order and Laplace-kernel models, and the large-$\gamma$ saturation limit.
- **Section 5 (`sec:num`) & Section 6 (`sec:ni2`)**: Top-hat interaction kernel $\mathcal{K}_\delta(x)$, linear-diffusion ($k = 1$) aggregation-diffusion PDE, steady-state logarithmic balance on connected positivity components, and two-clump resource landscape $A(x) = a_4[1 - \cos(4\pi x)]\mathbf{1}_{|x| < 1/2}$.
- **Appendix B (`sec:AppB`)**: Linear stability dispersion eigenvalue around the homogeneous steady state, general symmetric homogeneous steady-state profiles on $(-r, r)$, non-existence of continuous positive profiles for $r > r_0$, and strict energy minimality of the $r = r_0$ profile (Proposition 3, `prop:hom`).

The finite-volume and forward-difference numerical PDE simulations and parameter-sweep plots in Sections 4–6 (`adh_start_end_plots4.png`, `adh_plot_ss_energy.png`, `adh_plot_r_vs_params.png`, `adh_plot_ss_n_gamma.png`, `adh_plot_num_ss.png`, `adh_plot_diffic.png`, and `adh_plot_diffax.png`) are computational experiments rather than mathematical theorems and are not formalized.

## Module Structure

- [`Papers/arxiv_2409_10147.lean`](Papers/arxiv_2409_10147/): Root umbrella module exporting all components below.
- [`Papers/arxiv_2409_10147/Model.lean`](Papers/arxiv_2409_10147/Model.lean): Kernels (`laplaceKernel`, `topHatKernel`), spatial convolution (`nonlocalConv`), periodic Fourier landscapes (`periodicFourierLandscape`, `fourierLandscape`), aggregation-diffusion PDE and steady-state predicates, Laplace Green's operator identity (`laplaceConv_green_identity`), and exact Laplace trigonometric convolutions (`laplaceConv_cos`, `laplaceConv_sin`, `laplaceConv_cos_div_r1`, `laplaceConv_sin_div_r1`).
- [`Papers/arxiv_2409_10147/SteadyStates.lean`](Papers/arxiv_2409_10147/SteadyStates.lean): Second-order linear ODE classification (`ode_oscillatory_sol`, `ode_exponential_sol`, `ode_linear_sol`), steady-state classifications (`laplace_steadyState_classification`, `fourthOrder_steadyState_classification`), singular $\gamma = 1$ classifications (`laplace_steadyState_singular_classification`, `fourthOrder_steadyState_singular_classification`), and linear-diffusion logarithmic steady-state balance (`linearDiff_steadyState_log_const`).
- [`Papers/arxiv_2409_10147/EnergyDissipation.lean`](Papers/arxiv_2409_10147/EnergyDissipation.lean): Energy functionals (`laplaceEnergy`, `laplaceEnergyPrinted`, `fourthOrderEnergy`), integration-by-parts and operator symmetry lemmas, energy dissipation laws (`laplaceEnergy_hasDerivAt`, `fourthOrderEnergy_hasDerivAt`, `laplaceEnergy_deriv_nonpos`, `fourthOrderEnergy_deriv_nonpos`), steady-state vanishing dissipation, and mass conservation (`totalMass_deriv_zero_laplace`, `totalMass_deriv_zero_fourthOrder`).
- [`Papers/arxiv_2409_10147/SingleClump.lean`](Papers/arxiv_2409_10147/SingleClump.lean): Single-clump and two-clump landscapes (`singleClumpLandscape`, `twoClumpLandscape`), scale radii (`homogScaleRadius`, `laplaceScaleRadius`), homogeneous minimizer profile (`homogMinimizerProfile`), single-clump ansatz (`singleClumpAnsatz`), mass normalisation (`singleClumpAlpha0`, `totalMass_singleClumpAnsatz_eq_p_iff`), continuity condition (`singleClumpQ`, `continuous_singleClumpAnsatz_iff`), and unified reduced energy (`singleClumpReducedEnergy`, `fourthOrderEnergy_singleClumpAnsatz_eq`, `laplaceEnergy_singleClumpAnsatz_eq`).
- [`Papers/arxiv_2409_10147/HomogeneousMinimizer.lean`](Papers/arxiv_2409_10147/HomogeneousMinimizer.lean): Dispersion relation (`homogDispersionEigenvalue`, `homogDispersionEigenvalue_pos_iff`), general homogeneous steady states on $(-r, r)$, non-existence for $r > r_0$ (`no_continuous_positive_homogGeneralProfile_of_gt`), Proposition 3 strict energy minimality (`homog_minimizer_strict_min`), and large-$\gamma$ potential limit (`fourthOrder_large_gamma_potential_tendsto`).
- [`Papers/arxiv_2409_10147/ErrataExamples.lean`](Papers/arxiv_2409_10147/ErrataExamples.lean): Compiling counterexamples on genuine carriers for the typographical discrepancies documented in `## Formalization Notes`.
