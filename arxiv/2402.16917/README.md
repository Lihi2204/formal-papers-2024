# Bayesian Chain Ladder for Cumulative Run-Off Triangles under Half-Normal Assumptions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, probability-distribution properties, conjugate Bayesian posterior analysis, and actuarial reserve estimators in:

> Rizky Reza Fauzi, Jerremy Joelnathan Stevanlim, *Bayesian Chain Ladder For Cumulative Run-Off Triangle Under Half-Normal Distribution Assumption*, `arXiv:2402.16917v1` (2024).

## Source & Attribution

- **Title**: *Bayesian Chain Ladder For Cumulative Run-Off Triangle Under Half-Normal Distribution Assumption*
- **Author(s)**: Rizky Reza Fauzi, Jerremy Joelnathan Stevanlim
- **Copyright**: Copyright © 2024 Rizky Reza Fauzi, Jerremy Joelnathan Stevanlim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16917 (`arXiv:2402.16917v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, distributional identities, Bayesian conjugacy theorems, and reserve formulas in Sections 2.1, 2.2, 3.1, and Equation (24) of Section 4 (`arXiv:2402.16917v1`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The empirical APRA compulsory third-party insurance dataset tables in Section 3.2 and Figures 2–3 are numerical case-study illustrations and are outside the theorem scope.

## Module Structure

- [`Papers/arxiv_2402_16917.lean`](Papers/arxiv_2402_16917/): Top-level entrypoint importing all modules of the formalization.
- [`Papers/arxiv_2402_16917/HalfNormal.lean`](Papers/arxiv_2402_16917/HalfNormal.lean) (Section 2.2, Equations (6)–(10)): Realizes $\mathrm{half.N}(\omega)$ as `TauCeti.Probability.chiMeasure 1 √(ω * π / 2)` and proves the folding characterization $X = |Y|$ for $Y \sim \mathcal{N}(0, \omega\pi/2)$, the probability density function $f_X(x) = \frac{2}{\pi\sqrt{\omega}} e^{-x^2/(\omega\pi)}$ ($x > 0$), expectation $\mathbb{E}[X] = \sqrt{\omega}$, second moment $\mathbb{E}[X^2] = \frac{\pi\omega}{2}$, variance $\mathrm{Var}(X) = \omega(\frac{\pi}{2}-1)$, and moment generating function $M_X(t) = 2\exp(\frac{\pi\omega}{4}t^2)(1 - \Phi(-t\sqrt{\frac{\pi\omega}{2}}))$.
- [`Papers/arxiv_2402_16917/RunOffTriangle.lean`](Papers/arxiv_2402_16917/RunOffTriangle.lean) (Section 2.1, Equations (1)–(5)): Defines the development and future index regions of an $n \times n$ run-off triangle, cumulative claims $S_{i,j} = \sum_{k=0}^j C_{i,k}$, and Mack Chain Ladder development factors $\hat{f}_j^{CL}$, ultimate claims $\hat{S}_{i,n-1}^{CL}$, outstanding claims $\hat{R}_i^{CL}$, and total IBNR reserve $\hat{R}^{CL}$, together with multiplicative exactness, positivity, and reserve nonnegativity.
- [`Papers/arxiv_2402_16917/BayesianChainLadder.lean`](Papers/arxiv_2402_16917/BayesianChainLadder.lean) (Section 3.1, Equations (14)–(23), and Section 4, Equation (24)): Proves the conditional expectation $\mathbb{E}[S_{i,j} \mid S_{i,j-1}, \theta_j] = S_{i,j-1}\sqrt{\theta_j}$, the Inverse-Gamma fractional moment $\mathbb{E}[\sqrt{\Theta_j}] = \frac{\Gamma(\alpha_j - 1/2)}{\Gamma(\alpha_j)}\sqrt{\beta_j}$, pointwise and measure-theoretic Inverse-Gamma posterior conjugacy $\Theta_j \mid S \sim \mathrm{inv.}\Gamma(\alpha_j + \frac{1}{2}(n-j), \beta_j + \frac{1}{\pi}\sum_{i=1}^{n-j} S_{i,j}^2/S_{i,j-1}^2)$, the closed-form Bayesian development factor $\hat{f}_j^B = \mathbb{E}[\sqrt{\Theta_j} \mid S]$, Bayesian ultimate/outstanding/IBNR reserve formulas, the empirical prior scale calibration identity, and a concrete $3 \times 3$ non-degenerate witness.
