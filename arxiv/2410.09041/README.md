# Formalization of `arXiv:2410.09041v1`: Birth Versus Death Dynamics in Stochastic Heterogeneous Populations

## Formalization Notes

The notes below record mathematical discrepancies identified between the compiled LaTeX equations of `arXiv:2410.09041v1` (`revised_unmarked_May2025.tex`) and the mathematical constructions required for exact recovery and normalization. Each item below includes both the literal source formula, a compiling Lean counterexample on genuine model objects satisfying all standing assumptions of the paper, and the amended statement proved in the formalization.

### 1. Step 4 Coculture $\ell_2$-Minimization Objective Indices and Density Arguments

- **Source location**: `arXiv:2410.09041v1` (`revised_unmarked_May2025.tex`), Section 5.3 (*Inference Method for Lotka-Volterra Birth-Death Process*, Step 4, lines 643–644).
- **Note**: Using the coculture regression functions defined in lines 648–649,
  $$b^{\mathrm{co}}(m_1, m_2; \theta^*, \theta) = (1+\delta^*)r^* m_1 - \gamma^* \frac{r^*}{K^*} m_1^2 - \sigma_\theta \alpha_\theta \frac{r^*}{K^*} m_1 m_2,$$
  $$d^{\mathrm{co}}(m_1, m_2; \theta^*, \theta) = \delta^* r^* m_1 + (1-\gamma^*)\frac{r^*}{K^*} m_1^2 + (1-\sigma_\theta)\alpha_\theta \frac{r^*}{K^*} m_1 m_2,$$
  where the first argument $m_1$ is the focal species density and the second argument $m_2$ is the partner species density, the compiled Step 4 objective displays in lines 643–644 read:
  $$\theta^*_{S_{\mathrm{int}}} = \arg\min_\theta \sum_{i,j} \left|\lambda_S^{i,j} - b^{\mathrm{co}}(N_S^i, N_R^j; \theta^*_S, \theta)\right|^2 + \left|\mu_S^{i,j} - d^{\mathrm{co}}(N_S^i, N_R^j; \theta^*_R, \theta)\right|^2,$$
  $$\theta^*_{R_{\mathrm{int}}} = \arg\min_\theta \sum_{i,j} \left|\lambda_R^{i,j} - b^{\mathrm{co}}(N_S^i, N_R^j; \theta^*_R, \theta)\right|^2 + \left|\mu_R^{i,j} - d^{\mathrm{co}}(N_S^i, N_R^j; \theta^*_R, \theta)\right|^2.$$
  1. In the sensitive-species objective $\theta^*_{S_{\mathrm{int}}}$, the death residual evaluates $d^{\mathrm{co}}$ at the resistant intraspecies parameter vector $\theta^*_R$ instead of $\theta^*_S$.
  2. In the resistant-species objective $\theta^*_{R_{\mathrm{int}}}$, both $b^{\mathrm{co}}$ and $d^{\mathrm{co}}$ are evaluated at $(N_S^i, N_R^j)$ instead of $(N_R^j, N_S^i)$, placing the sensitive density $N_S^i$ in the focal-species slot $m_1$ rather than the resistant density $N_R^j$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2410_09041.coL2ObjectiveLiteralS_pc3_ne_zero` and `Papers.arxiv_2410_09041.coL2ObjectiveLiteralR_pc3_ne_zero` in [`SequentialIdentifiability.lean`](Papers/arxiv_2410_09041/SequentialIdentifiability.lean) prove that on noiseless coculture data generated from the paper's PC3 prostate cancer parameter set (Table 3) at $(N_S, N_R) = (100, 200)$, both literal objectives are strictly positive at the true interspecies parameter vectors `pc3SensitiveCo` and `pc3ResistantCo`.
  - `Papers.arxiv_2410_09041.coL2ObjectiveLiteralS_strict_suboptimal_on_pc3` and `Papers.arxiv_2410_09041.coL2ObjectiveLiteralR_strict_suboptimal_on_pc3` in [`ErrataAndWitnesses.lean`](Papers/arxiv_2410_09041/ErrataAndWitnesses.lean) prove that the admissible neutral candidate `φWrong = ⟨0.5, 0⟩` achieves strictly smaller literal objective values than `pc3SensitiveCo` and `pc3ResistantCo`, so minimizing the literal objectives does not recover the true parameters.
- **Formalized statement**: Evaluating $d^{\mathrm{co}}(N_S^i, N_R^j; \theta^*_S, \theta)$ in $\theta^*_{S_{\mathrm{int}}}$ (`coL2ObjectiveS`) and swapping the density arguments to $b^{\mathrm{co}}(N_R^j, N_S^i; \theta^*_R, \theta)$ and $d^{\mathrm{co}}(N_R^j, N_S^i; \theta^*_R, \theta)$ in $\theta^*_{R_{\mathrm{int}}}$ (`coL2ObjectiveR`) makes both objectives attain zero uniquely at the true parameters whenever $\alpha_k \neq 0$ and at least one strictly positive coculture grid state is observed (`coL2ObjectiveS_eq_zero_iff`, `coL2ObjectiveR_eq_zero_iff`, and `lvStochParams_sequential_recovery`).

### 2. Gaussian Likelihood Exponent Sign

- **Source location**: `arXiv:2410.09041v1` (`revised_unmarked_May2025.tex`), Section 5.5 (*Parameter Identifiability through Stochasticity*, line 751).
- **Note**: The compiled Gaussian likelihood display writes
  $$p(D \mid \theta) = \prod_{i \in I} \frac{1}{\sqrt{2\pi\sigma^2}} \exp\left(\frac{(D_i - F(N_i; \theta))^2}{2\sigma^2}\right),$$
  omitting the minus sign in the exponent. For any $\sigma > 0$, each factor is bounded below by $(2\pi\sigma^2)^{-1/2} > 0$, fails to be Lebesgue integrable over $D_i \in \mathbb{R}$ (so it cannot define a normalized probability density), and attains its strict global minimum rather than maximum when $F(N_i; \theta) = D_i$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2410_09041.one_lt_gaussianLikelihoodLiteralFactor` in [`SequentialIdentifiability.lean`](Papers/arxiv_2410_09041/SequentialIdentifiability.lean) proves that for $\sigma = 1$ and $|D_i - F(N_i; \theta)| \ge 1$, the literal factor exceeds $1$.
  - `Papers.arxiv_2410_09041.gaussianLikelihoodLiteralFactor_anti_mle` and `Papers.arxiv_2410_09041.not_integrable_gaussianLikelihoodLiteralFactor` in [`ErrataAndWitnesses.lean`](Papers/arxiv_2410_09041/ErrataAndWitnesses.lean) prove for all $\sigma > 0$ that `pred = data` is a strict global minimum of `gaussianLikelihoodLiteralFactor` and that `x ↦ gaussianLikelihoodLiteralFactor σ x μ` is not Lebesgue integrable on $\mathbb{R}$.
- **Formalized statement**: Restoring the minus sign in `gaussianLikelihoodFactor` and `gaussianLikelihood` yields a normalized Gaussian density on $\mathbb{R}$ (`integral_gaussianLikelihoodFactor_eq_one`) that achieves its unique global maximum $(2\pi\sigma^2)^{-|I|/2}$ if and only if $F(N_i; \theta) = D_i$ for all $i \in I$ (`gaussianLikelihood_eq_peak_iff`).

## Source & Attribution

- **Title**: *Inferring birth versus death dynamics for ecological interactions in stochastic heterogeneous populations*
- **Author(s)**: Erin Beckman, Heyrim Cho, Linh Huynh
- **Copyright**: Copyright © 2025 Erin Beckman, Heyrim Cho, Linh Huynh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09041 (`arXiv:2410.09041v1`); DOI: https://doi.org/10.1007/s11538-025-01477-3; arXiv q-bio.PE / math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes the analytical mathematical foundations, stochastic process models, moment-based birth/death rate estimators, sequential $\ell_2$ structural identifiability theorems, and Bayesian likelihood properties of `arXiv:2410.09041v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Because the source paper is an applied and computational mathematical biology article combining stochastic process theory with numerical experiments, the formalization covers:
- **Exact stochastic and deterministic models (Sections 2–3, Appendix A.1)**: the $n$-type continuous-time Markov birth-death process on $\mathbb{Z}^n$, finite-box jump generators and semigroups with small-$\Delta t$ infinitesimal transition expansions, the deterministic and stochastic two-type Lotka-Volterra models, ecological interaction sign classifications (Table 1), tau-leaping transition measures with monoculture axis invariance, and the PC3 and DU145 prostate cancer parameter sets (Table 3).
- **Analytical mechanisms behind biological sensitivity (Section 4)**: deterministic net-growth invariance across $(\delta_k, \gamma_k, \sigma_k)$, strict monotonicity of the infinitesimal variance rate $\lambda_k + \mu_k$ in the intraspecies birth-allocation weight $\gamma_k$, the antagonistic clipping-freeze plateau at $\gamma_S = 1, \sigma_S = 0, \alpha_S < 0$, unbiasedness and $O(1/M)$ mean-square consistency of the empirical survival estimator, and the interaction-sign dichotomy governing monotonicity of supercritical branching survival probability in $\sigma_R$.
- **Non-parametric moment inference, sequential $\ell_2$ identifiability, and Bayesian calibration (Section 5)**: exact Skellam moment recovery and small-$\Delta t$ asymptotic convergence of the mean-variance rate estimators, state-space grid binning and Bessel-corrected unbiasedness, structural non-identifiability in deterministic ODEs versus unique 12-parameter global recovery via two-stage sequential $\ell_2$ minimization (along with structural non-identifiability of $\sigma_k$ when $\alpha_k = 0$), trial-averaged relative $\ell_2$ error bounds, and Gaussian additive-error likelihood normalization and unique peak characterization.

Numerical pseudo-random simulation runs (tau-leaping Monte Carlo trajectories in Section 4) and numerical DRAM MCMC posterior sampling plots (Section 5.5) are represented through their exact analytical moment, branching-survival, and likelihood equations rather than executing floating-point random number generators inside Lean. Two minor formula discrepancies in the compiled preprint (`arXiv:2410.09041v1`) are documented with formal counterexamples and repairs in `## Formalization Notes`.

## Module Overview

| Module | Compiled Source Correspondence | Main Formalized Content |
|:--- |:--- |:--- |
| [`BirthDeathProcess.lean`](Papers/arxiv_2410_09041/BirthDeathProcess.lean) | Section 2.1, Figure 1 | $n$-type birth-death rates `BirthDeathRates`, total rate `totalRate`, finite-box jump generator `boxRateMatrix` and semigroup `boxSemigroup`, infinitesimal transition expansion `HasInfinitesimalBirthDeathExpansion` |
| [`MomentInference.lean`](Papers/arxiv_2410_09041/MomentInference.lean) | Sections 5.1–5.2 | Mean-variance rate inversion `birthRateFromEV`/`deathRateFromEV`, Skellam increment moments, small-$\Delta t$ asymptotic recovery, state-space grid cells `gridCellIndex`/`gridCellMidpoint`, Bessel-corrected unbiasedness and $O(1/m)$ MSE |
| [`LotkaVolterraModel.lean`](Papers/arxiv_2410_09041/LotkaVolterraModel.lean) | Sections 2.2, 3, 4, Table 1, Table 3 | Deterministic Lotka-Volterra ODEs, 9-regime `InteractionType` classification, stochastic rates `lvBirthDeathRates`, $\gamma_k$-variance sensitivity, antagonistic clipping freeze, tau-leaping monoculture invariance, empirical & branching survival $\sigma_R$-monotonicity |
| [`SequentialIdentifiability.lean`](Papers/arxiv_2410_09041/SequentialIdentifiability.lean) | Sections 5.3–5.5, Algorithm 1 | Monoculture/coculture regression functions `bMono`/`dMono`/`bCo`/`dCo`, sequential $\ell_2$ objectives and unique global minimizer theorems, non-identifiability at $\alpha_k = 0$, relative $\ell_2$ error `relL2Error`, Gaussian likelihood normalization and peak optimality |
| [`ErrataAndWitnesses.lean`](Papers/arxiv_2410_09041/ErrataAndWitnesses.lean) | Sections 2.2, 5.3, 5.5, Table 1, Table 3 | End-to-end 12-parameter recovery `lvStochParams_sequential_recovery`, joint PC3 and DU145 witnesses across all four nonzero interaction regimes, and counterexamples to the literal Step 4 objectives and Gaussian likelihood exponent |
| [`../arxiv-2410.09041.lean`](Papers/arxiv_2410_09041/) | Full paper umbrella | Public umbrella module re-exporting all five submodules under `Papers.arxiv_2410_09041` |
