# Chaos in Opinion-Driven Disease Dynamics (`arXiv:2410.08030v1`)

Lean 4 formalization of the analytical dynamical systems, conservation laws, equilibrium characterizations, and stability theorems from **Chaos in opinion-driven disease dynamics** (`arXiv:2410.08030v1`).

## Formalization Notes

The following notes record two minor discrepancies observed when formalizing `main_arxiv.tex` (`arXiv:2410.08030v1`).

### 1. Active-Support Hypothesis for Homogeneous Transmission in Section 2.5

- **Source location**: `arXiv:2410.08030v1`, `main_arxiv.tex`, Section 2.5 (*Some analytic results for a simplified setting*), lines 250–254.
- **Note**: In the simplified setting $\rho_h \equiv 1$ and $\epsilon = 0$, the stationary condition for $u_i$ reads
  $$u_i^2 \sum_k z_k u_k = u_i z_i \sum_k u_k^2.$$
  After substituting $z_k = \frac{\beta_k u_k Z}{\beta_k Z + \gamma}$, the text divides by $u_i^2$ to obtain
  $$\sum_k \frac{\beta_k u_k^2}{\beta_k Z + \gamma} = \frac{\beta_i}{\beta_i Z + \gamma} \sum_k u_k^2$$
  for every $i$, and concludes that $\beta_i = \beta$ must be constant across all opinions. Dividing by $u_i^2$ requires $u_i \neq 0$, and deducing global constancy of $\beta_i$ requires at least two distinct indices $i \neq j$ with $u_i > 0$ and $u_j > 0$ (for example, an interior equilibrium with $u_i > 0$ for all $i$). When $u$ is concentrated at a single opinion $i_0$ ($u_{i_0} = 1$ and $u_i = 0$ for all $i \neq i_0$), every index $i \neq i_0$ satisfies $0 = 0$ identically, so the single-opinion Dirac state $u = \delta_{i_0}$, $z = (1 - \gamma / \beta_{i_0}) \delta_{i_0}$ (whenever $\beta_{i_0} > \gamma > 0$) is a valid non-trivial stationary solution even when $\beta_0 \neq \beta_1$.
- **Lean counterexample and amended statement**:
  - Counterexample: `Papers.arxiv_2410_08030.polarizedEquilibrium_counterexample` (`Papers/arxiv-2410.08030/Equilibria.lean`) exhibits a stationary solution with $n = 5$, $a = 0.6$, $\gamma = 0.1$, $\beta_0 = 0.11 \neq 0.225 = \beta_1$, $0 < Z < 1$, and $\sum_i u_i = 1$.
  - Sharp amended theorem: `Papers.arxiv_2410_08030.discEquilibrium_beta_const_of_two_opinions` (`Papers/arxiv-2410.08030/Equilibria.lean`) proves $\beta_0 = \beta_1$ and $\beta_k = \beta_0$ for all $k$ under the explicit hypothesis that $u$ is supported on at least two distinct opinions ($\exists i \neq j,\, u_i \neq 0 \wedge u_j \neq 0$).

### 2. Algebraic Factorization in the Proof of Proposition 1 (Appendix A)

- **Source location**: `arXiv:2410.08030v1`, `main_arxiv.tex`, Appendix A, proof of Proposition 1, lines 464 and 471.
- **Note**: With $\Delta u(t) := \tilde{u}(t) - u^*(t)$, line 464 writes $u^{*q}(t) - \tilde{u}^q(t) = -\sum_{k=1}^q u^{*q-k}(t) \Delta u^k(t)$ (omitting the binomial coefficients $\binom{q}{k}$ in the expansion of $(u^* + \Delta u)^q - u^{*q}$), and line 471 writes $\sum_{k=1}^2 u^{*2-k}(t)\Delta u^{k-1}(t) = \sum_{k=1}^2 u^{*2-k}(t)(u^*(t)-\tilde{u}(t))^{k-1} = \tilde{u}(t)\int u(t,y)\,dy$ (with a reversed sign in $(u^*(t) - \tilde{u}(t))^{k-1} = (-\Delta u(t))^{k-1}$ and a missing factor of $\int u(t,y)\,dy$ on the left-hand side).
- **Lean resolution**: Replacing the binomial expansion by the exact telescoping identity $u^{*q} - \tilde{u}^q = -\Delta u \sum_{k=0}^{q-1} \tilde{u}^k u^{*q-1-k}$ (`Papers.arxiv_2410_08030.pureQVoterRhs_sub_eq` in `Papers/arxiv-2410.08030/PureQVoterStability.lean`) restores both the derivative comparison (`pureQVoterRhs_sub_lt_zero`) and the invariance of $\mathrm{argmax}_{x \in [0, 1]} u(t, x)$ (`pureQVoter_argmax_preserved`) for every integer $q \ge 2$.

## Source & Attribution

- **Title**: *Chaos in opinion-driven disease dynamics*
- **Author(s)**: Thomas Götz, Tyll Krüger, Karol Niedzielewski, Radomir Pestow, Moritz Schäfer, Jan Schneider
- **Copyright**: Copyright © 2024 Thomas Götz, Tyll Krüger, Karol Niedzielewski, Radomir Pestow, Moritz Schäfer, Jan Schneider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08030 (`arXiv:2410.08030v1`); DOI: https://doi.org/10.3390/e26040298; Entropy. 2024; 26(4):298
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical coverage**: Formalizes and proves all analytical equations, mass-conservation laws, equilibrium characterizations, and stability results from Sections 2.1–2.5 and Appendices A–B (Proposition 1 and Proposition 2) of `arXiv:2410.08030v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Numerical simulation boundary**: The Runge–Kutta numerical grid-search integrations (`n = 4..20`), autocorrelation and maximum Lyapunov exponent heatmaps, Poincaré sections, FFT power spectra, and Shannon entropy evaluations in Sections 2.6 and 3 are empirical numerical simulations and lie outside the analytical theorem scope of this formalization.

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2410.08030.lean` | Umbrella export | Re-exports all modules in `Papers.arxiv_2410_08030` |
| `Papers/arxiv-2410.08030/Models.lean` | Sections 2.1–2.4 ((2.1)–(2.5)) | `linearTransmission`, `IsOpinionSIS`, `isOpinionSIS_total_opinion_const`, `IsTwoStateQVoter`, `IsContinuousTwoVoter`, `continuousTwoVoterRhs_integral_eq_zero`, `boundedConfidenceKernel`, `IsCoupledOpinionEpidemic`, `gridOpinion`, `IsDiscretizedOpinionEpidemic`, `isDiscretizedOpinionEpidemic_sum_u_const` |
| `Papers/arxiv-2410.08030/Equilibria.lean` | Sections 2.2 & 2.5 | `twoStateQVoterRhs_zero`, `twoStateQVoterRhs_one`, `twoStateQVoterRhs_half`, `deriv_twoStateQVoterRhs_zero`, `deriv_twoStateQVoterRhs_one`, `deriv_twoStateQVoterRhs_half`, `IsDiscEquilibrium`, `discInfectedRhs_eq_zero_iff`, `discEquilibrium_beta_const_of_two_opinions`, `discEquilibrium_endemic_Z`, `polarizedEquilibrium_counterexample` |
| `Papers/arxiv-2410.08030/PureQVoterStability.lean` | Appendices A & B (Proposition 1, Proposition 2) | `pureQVoterRhs_sub_lt_zero`, `pureQVoter_diff_exp_formula`, `pureQVoter_argmax_preserved`, `hasDerivAt_pureQVoterWithNoiseRhs_perturbation`, `pureQVoterLinearOp_eigenvalue`, `continuousTwoVoterLinearOp_dissipative`, `pureTwoVoter_l2_energy_deriv`, `pureTwoVoter_uniform_lyapunov_decay` |
