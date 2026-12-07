# Localized Schrödinger Bridge Sampler

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Georg A. Gottwald and Sebastian Reich, *Localized Schrödinger Bridge Sampler* (`arXiv:2409.07968v3`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Localized Schr\"odinger Bridge Sampler*
- **Author(s)**: Georg A. Gottwald, Sebastian Reich
- **Copyright**: Copyright © 2024 Georg A. Gottwald, Sebastian Reich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.07968 (`arXiv:2409.07968v3`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical definitions, algebraic identities, stability bounds, and ergodicity theorems in `arXiv:2409.07968v3` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Unlocalized Schrödinger bridge sampler & kernel denoising (Section 2)**: symmetric transition matrices, Sinkhorn diagonal scaling (`Matrix.exists_symmetric_uniform_invariant_scaling`), Sinkhorn transition weights and sample interpolation, convex-hull confinement of the conditional mean estimator, positive semidefiniteness of the data-aware covariance matrix, equivalence with inner-product and log-shifted self-attention softmax kernels (Remark 2), gradient structure of the unnormalized bridge density, Tweedie's formula in arbitrary dimension $\mathbb{R}^d$ (`hasGradientAt_log_gaussianKernelMarginal`) as well as 1D (`tweedie_formula_oneDim`), and empirical Gaussian kernel density denoising.
- **Motivational Gaussian setting & Schur complement preservation (Section 3.1)**: three-point periodic discrete Laplacian $\Delta_h$, positive definiteness of the precision matrix $I - \Delta_h$ for $d \ge 3$ and $h > 0$, componentwise Euler--Maruyama stencil weights $(w_{-1}, w_0, w_1)$, block-matrix inverse bridge $C_{\mathrm{r}}^{-1} = P_{AA} - P_{AB} P_{BB}^{-1} P_{AB}^\top$ (`marginalPrecision_eq_schurComplement`), and invariance of the central row and column of the marginal precision matrix under Schur complementation (`marginalPrecision_mid_row_eq`, `marginalPrecision_mid_col_eq`).
- **Localized Schrödinger bridge sampler & conditional independence (Sections 3.2 & 3.4)**: coordinate-restriction neighborhoods $\Lambda(\alpha)$, localized Sinkhorn weights and sample interpolation, localized conditional mean and data-aware covariance, detailed-balance reweighting of conditional expectations, deterministic split-step updates (Algorithm 1), and localized Gaussian kernel denoising.
- **Stability & geometric ergodicity (Section 3.3)**:
  - **Lemma 1**: confinement of the localized conditional mean vector $m_{\mathrm{loc}}(x; \epsilon)$ inside the componentwise sample hyperrectangle $\mathcal{C}_M$ for every $\epsilon > 0$ and $x \in \mathbb{R}^d$, together with non-containment in the linear span of the training samples when $M < d$ for exact Sinkhorn bistochastic weights (Remark 5, `exists_localDrift_notMem_span`).
  - **Lemma 2**: existence and uniqueness of the invariant probability measure and geometric ergodicity in total variation for the localized Euler--Maruyama Markov chain when the data-generating distribution has compact support, proved via quadratic Lyapunov drift and small-set Doeblin minorization (`ProbabilityTheory.exists_unique_invariant_of_drift_smallSet`).
- **Temporal stochastic processes & conditional multi-scale Lorenz-96 closure (Sections 4 & 5)**: consecutive time-slice localization neighborhoods (`temporalBlockIndices`, `temporalLocalization`) and coordinate locality of `localDrift` and `lsbsSplitStep`, Markov conditional independence of past and future non-adjacent time steps (`markovChain_past_condIndep_future_prefix`, `markovChain_past_condIndep_succ`, `markovChain_nonadj_past_condIndep_succ`, `markovChain_past_condIndep_future`), the bimodal Langevin SDE drift, the conditional localized split-step sampler (`condLsbsSplitStep`, `condLsbsChain`) inserting $Z(n) \gets z^\ast$ into Algorithm 1 with sample-hyperrectangle stability (`condLsbsChain_succ_mem_psiSampleBox`), variance-scaled joint inner products and Sinkhorn transition matrices (`scaledJointInner`, `scaledLocalTransitionMatrix`), and exact quadratic advection energy conservation and dissipation-forcing balance for the coupled slow-fast Lorenz-96 model.

Numerical Monte Carlo histograms, scatter plots, and empirical covariance curves in Sections 3.1.1, 4, and 5.1 are empirical simulation illustrations and are not formalized as analytical theorems.

## Module Map

- `Papers/arxiv_2409_07968/SchrodingerBridge.lean`: unlocalized Schrödinger bridge sampler, self-attention log-shift equivalence, gradient structure, and $d$-dimensional / 1D Tweedie and KDE denoising (Section 2).
- `Papers/arxiv_2409_07968/GaussianMotivational.lean`: periodic discrete Laplacian, Euler--Maruyama stencil weights, and block-inverse Schur complement precision preservation (Section 3.1).
- `Papers/arxiv_2409_07968/LocalizedSampler.lean`: localized Sinkhorn bridge estimators, detailed-balance conditional expectations, Algorithm 1 split-step chain, and localized KDE denoising (Sections 3.2 & 3.4).
- `Papers/arxiv_2409_07968/StabilityErgodicity.lean`: sample hyperrectangle confinement (Lemma 1), Sinkhorn-weighted span escape (Remark 5), Lyapunov drift, small-set Doeblin minorization, unique invariant measure, and geometric ergodicity (Lemma 2, Section 3.3).
- `Papers/arxiv_2409_07968/TemporalAndConditional.lean`: temporal trajectory localization, Markov conditional independence, bimodal SDE, conditional localized sampler, and multi-scale Lorenz-96 closure model (Sections 4 & 5).

Reusable library foundations in `PaperLib/`:

- `PaperLib/LinearAlgebra/Matrix/SymmetricSinkhorn.lean`: symmetric positive diagonal matrix scaling (`Matrix.exists_symmetric_sinkhorn_scaling`, `Matrix.exists_symmetric_bistochastic_scaling`, and uniqueness).
- `PaperLib/Probability/Coupling/DriftDoeblinErgodicity.lean`: existence and uniqueness of invariant probability measures and geometric ergodicity under global or two-step Doeblin minorization and bounded Lyapunov drift (`ProbabilityTheory.exists_unique_invariant_of_drift_smallSet`).

## Formalization Notes

- **Temporal localization index range (Section 4)**: The manuscript specifies $l = 0, \dots, K - 2$ for the time-slice neighborhoods $\Lambda(\alpha) = \{s l + 1, \dots, s(l+2)\}$, which stops one block short of the final slice $k = K$ ($l = K - 1$). `temporalBlockIndices` and `temporalLocalization` cover all time slices $k \in \{0, \dots, K\}$.
- **Markov conditional independence conditioning set (Section 4)**: The manuscript states that $Z(t_{k+1})$ is conditionally independent of all $Z(t_l)$ with $l < k$ and $l > k + 1$ without explicitly naming the conditioning random variables. We formalize the standard Markov conditional independence statements conditioning on $Z(t_k)$ for past vs. future (`markovChain_past_condIndep_future_prefix`, `markovChain_nonadj_past_condIndep_succ`) and conditioning on $Z(t_{k+1})$ for $(Z(t_0), \dots, Z(t_k))$ vs. $Z(t_r)$ with $r > k + 1$ (`markovChain_past_condIndep_future`).
- **Lorenz-96 closure stencil notation (Section 5.1)**: The manuscript writes $\Lambda(\alpha) = \{\alpha - 1, \alpha, \alpha + 1, \alpha, K + \alpha - 1, K + \alpha, K + \alpha + 1\}$ (repeating $\alpha$) and $\alpha = d$ instead of $\alpha = K$ in figure captions; `lorenz96Localization` and `lorenz96LocalizationFamily` use the intended 6-element stencil $\{\alpha - 1, \alpha, \alpha + 1\}$ in both the $z$-block and the $\psi$-block on `ZMod K`.
