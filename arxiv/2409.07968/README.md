# Localized Schrödinger Bridge Sampler

Lean 4 formalization of Georg A. Gottwald and Sebastian Reich, *Localized Schrödinger Bridge Sampler* (`arXiv:2409.07968v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Localized Schr\"odinger Bridge Sampler*
- **Author(s)**: Georg A. Gottwald, Sebastian Reich
- **Copyright**: Copyright © 2024 Georg A. Gottwald, Sebastian Reich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.07968 (`arXiv:2409.07968v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical definitions, algebraic identities, stability bounds, and ergodicity theorems in `arXiv:2409.07968v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Unlocalized Schrödinger bridge sampler & kernel denoising (Section 2)**: symmetric transition matrices, Sinkhorn diagonal scaling (`Matrix.exists_symmetric_uniform_invariant_scaling`), Sinkhorn transition weights and sample interpolation, convex-hull confinement of the conditional mean estimator, positive semidefiniteness of the data-aware covariance matrix, equivalence with inner-product and log-shifted self-attention softmax kernels (Remark 2), gradient structure of the unnormalized bridge density, Tweedie's formula, and empirical Gaussian kernel density denoising.
- **Motivational Gaussian setting & Schur complement preservation (Section 3.1)**: three-point periodic discrete Laplacian $\Delta_h$, positive definiteness of the precision matrix $I - \Delta_h$ for $d \ge 3$ and $h > 0$, componentwise Euler--Maruyama stencil weights $(w_{-1}, w_0, w_1)$, and invariance of the central row and column of the marginal precision matrix under Schur complementation.
- **Localized Schrödinger bridge sampler & conditional independence (Sections 3.2 & 3.4)**: coordinate-restriction neighborhoods $\Lambda(\alpha)$, localized Sinkhorn weights and sample interpolation, localized conditional mean and data-aware covariance, detailed-balance reweighting of conditional expectations, deterministic split-step updates (Algorithm 1), and localized Gaussian kernel denoising.
- **Stability & geometric ergodicity (Section 3.3)**:
  - **Lemma 1**: confinement of the localized conditional mean vector $m_{\mathrm{loc}}(x; \epsilon)$ inside the componentwise sample hyperrectangle $\mathcal{C}_M$ for every $\epsilon > 0$ and $x \in \mathbb{R}^d$, together with non-containment in the linear span of the training samples when $M < d$ (Remark 4).
  - **Lemma 2**: existence and uniqueness of the invariant probability measure and geometric ergodicity in total variation for the localized Euler--Maruyama Markov chain when the data-generating distribution has compact support, proved via quadratic Lyapunov drift and small-set Doeblin minorization (`ProbabilityTheory.exists_unique_invariant_of_drift_smallSet`).
- **Temporal stochastic processes & multi-scale Lorenz-96 closure (Sections 4 & 5)**: consecutive time-slice localization neighborhoods for Markov processes, the bimodal Langevin SDE drift, variance-scaled joint inner products, conditional localized sampling, and exact quadratic advection energy conservation and dissipation-forcing balance for the coupled slow-fast Lorenz-96 model.

Numerical Monte Carlo histograms, scatter plots, and empirical covariance curves in Sections 3.1.1, 4, and 5.1 are empirical simulation illustrations and are not formalized as analytical theorems.

## Module Map

- `Papers/arxiv_2409_07968.lean`: root umbrella importing all paper modules.
- `Papers/arxiv_2409_07968/SchrodingerBridge.lean`: unlocalized Schrödinger bridge sampler, self-attention log-shift equivalence, gradient structure, and Tweedie/KDE denoising (Section 2).
- `Papers/arxiv_2409_07968/GaussianMotivational.lean`: periodic discrete Laplacian, Euler--Maruyama stencil weights, and Schur complement precision preservation (Section 3.1).
- `Papers/arxiv_2409_07968/LocalizedSampler.lean`: localized Sinkhorn bridge estimators, detailed-balance conditional expectations, Algorithm 1 split-step chain, and localized KDE denoising (Sections 3.2 & 3.4).
- `Papers/arxiv_2409_07968/StabilityErgodicity.lean`: sample hyperrectangle confinement (Lemma 1), span non-containment (Remark 4), Lyapunov drift, small-set Doeblin minorization, unique invariant measure, and geometric ergodicity (Lemma 2, Section 3.3).
- `Papers/arxiv_2409_07968/TemporalAndConditional.lean`: temporal trajectory localization, bimodal SDE, conditional sampler, and multi-scale Lorenz-96 closure model (Sections 4 & 5).

Reusable library foundations added in `PaperLib/`:

- `PaperLib/LinearAlgebra/Matrix/SymmetricSinkhorn.lean`: symmetric positive diagonal matrix scaling (`Matrix.exists_symmetric_sinkhorn_scaling`, `Matrix.exists_symmetric_bistochastic_scaling`, and uniqueness).
- `PaperLib/Probability/Coupling/DriftDoeblinErgodicity.lean`: existence and uniqueness of invariant probability measures and geometric ergodicity under global or two-step Doeblin minorization and bounded Lyapunov drift (`ProbabilityTheory.exists_unique_invariant_of_drift_smallSet`).
