# Formalization of *Discrete vs. Continuous Trade-offs for Generative Models* (`arXiv:2412.19114v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All locations refer to compiled `main.tex` (`arXiv:2412.19114v1`).

### 1. Quadratic Drift Sign in Discrete Likelihood Ratio under Process (1) (`main.tex:308`)

- **Source statement**: After substituting the noise coupling $\sqrt{h}\,\tilde{g}_{kh} = \frac{1}{\sqrt{2}} h \Delta_b + \sqrt{h}\,g_{kh}$ into the process (2) formula (`main.tex:293-304`), `main.tex:307` gives
  $$-\frac{1}{4} h \|\Delta_b\|^2 + \frac{1}{\sqrt{2}} \left\langle \frac{1}{\sqrt{2}} h \Delta_b, \Delta_b \right\rangle + \frac{1}{\sqrt{2}} \langle \sqrt{h}\,g_{kh}, \Delta_b \rangle,$$
  and `main.tex:308` simplifies the sum of the first two terms to $-\frac{1}{4} \sum_{k=0}^{N-1} h \|\Delta_b\|^2 + \frac{1}{\sqrt{2}} \sum_{k=0}^{N-1} \langle \sqrt{h}\,g_{kh}, \Delta_b \rangle$.
- **Note**: Combining $-\frac{1}{4} h \|\Delta_b\|^2 + \frac{1}{2} h \|\Delta_b\|^2$ yields $+\frac{1}{4} h \|\Delta_b\|^2$ (which `main.tex:321` subsequently uses when taking expectations).
- **Witness & repair**: `erratum_processOne_likelihoodRatio_counterexample` (`Papers/arxiv_2412_19114/Errata.lean`) proves that on `EuclideanSpace ℝ (Fin 1)` with `h = 1`, `b = e₀`, `b' = 0`, and `g = 0`, the exact one-step likelihood ratio equals $\exp(1/4) \neq \exp(-1/4)$. The corrected identity is proved in `stepExponent_processOne_eq`, `stepLikelihoodRatio_eq_processOne`, and `prod_stepLikelihoodRatio_eq_processOne` (`Papers/arxiv_2412_19114/DiscreteGirsanov.lean`).

### 2. Invalid `TV(q, p_T) ≤ W_2(q, p_T)` Comparison (`main.tex:191`)

- **Source statement**: `main.tex:191` writes *"Working under the Gaussian measure we can show that $TV(q, p_T) \le W_2(q, p_T)$"* in the standing context of distributions with finite $\mathrm{KL}(\cdot \| \gamma^d)$.
- **Note**: On $\mathbb{R}^d$, Wasserstein-2 distance does not control total variation distance in general, even for smooth, nondegenerate Gaussian (or Gaussian-convolved) distributions with finite $\mathrm{KL}(\cdot \| \gamma^d)$.
- **Witness & repair**: `erratum_tv_le_wassersteinTwo_counterexample` (`Papers/arxiv_2412_19114/Errata.lean`) proves that on `EuclideanSpace ℝ (Fin 1)` with $\mu = \mathcal{N}(0, \frac{1}{100} I_1)$ and $\nu = \mathcal{N}(\frac{1}{2} e_0, \frac{1}{100} I_1)$ (both having finite $\mathrm{KL}(\cdot \| \gamma^1)$ and smooth densities), $W_2(\mu, \nu) \le 1/2 < 17/25 \le \mathrm{TV}(\mu, \nu)$. Bypassing this intermediate step, `half_tvDist_ouForwardLaw_stdGaussian_le` and `sgm_half_tvDist_bound` (`Papers/arxiv_2412_19114/DiffusionBounds.lean`) prove the initialization bound $\mathrm{TV}(q_T, \gamma^d) \le e^{-T} \sqrt{\mathrm{KL}(q \| \gamma^d)}$ and the overall SGM error bound unconditionally for all $T \ge 0$ and all probability measures $q$ with $\mathrm{KL}(q \| \gamma^d) < \infty$, via Pinsker's inequality, OU data processing (for $T \le \frac{1}{2}\ln 2$), and OU Gaussian-kernel KL convexity + Talagrand's inequality (for $T > \frac{1}{2}\ln 2$).

### 3. Minor Typographical & Indexing Notes Handled in Formalization

In `main.tex:253` ($kb'_{kh}$ for $hb'_{kh}$), `main.tex:266` (missing scalar/grouping on $-2h\langle \Delta_k, b_{kh}\rangle - \langle \Delta_k, b'_{kh}\rangle$), `main.tex:287-290` (dropped square on $\|b_{kh} - b'_{kh}\|$ and $\|\Delta_b\|$), `main.tex:303` ($\tilde{g}_{hh}$ for $\tilde{g}_{kh}$), and `main.tex:322` (extra $\sum_{h=0}^{N-1}$), subsequent lines revert to the intended algebra (`main.tex:271, 294, 307, 327`), which is proved directly in `DiscreteGirsanov.lean`. Similarly, `main.tex:91` (reverse DDPM update index typo $\bar{X}^\leftarrow_{kh}$ vs. $\bar{X}^\leftarrow_{T-kh}$ and scalar variance notation) appears in background exposition; the mathematical kernel framework in `Defs.lean` and `DiscreteGirsanov.lean` models the `N`-step Euler–Maruyama transitions on `EuclideanSpace ℝ (Fin d)` directly.

## Source & Attribution

- **Title**: *Discrete vs. Continuous Trade-offs for Generative Models*
- **Author(s)**: Jathin Korrapati, Tanish Baranwal, Rahul Shah
- **Copyright**: Copyright © 2024 Jathin Korrapati, Tanish Baranwal, Rahul Shah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.19114 (`arXiv:2412.19114v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the mathematical derivations and theorems in Jathin Korrapati, Tanish Baranwal, and Rahul Shah, *Discrete vs. Continuous Trade-offs for Generative Models* (`arXiv:2412.19114v1`). All declarations live inside `namespace Papers.arxiv_2412_19114` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using shared canonical probability, optimal-transport, and information-theoretic carriers (`EuclideanSpace ℝ (Fin d)`, `ProbabilityTheory.stdGaussian`, `ProbabilityTheory.multivariateGaussian`, `InformationTheory.klDiv`, `MeasureTheory.tvDist`, `TauCeti.wassersteinEDist 2`).

## Scope & Notes

- **Canonical axiomatic basis**: Every theorem and counterexample in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Paper-convention normalization**: Mathlib's `MeasureTheory.tvDist μ ν` equals `‖μ - ν‖_TV = 2 * sup_A |μ(A) - ν(A)|`, whereas the source paper uses `TV(P, Q) = (1/2) ‖P - Q‖₁ = sup_A |P(A) - Q(A)|`. Results are provided both in normalized `tvDist μ ν / 2` form (`half_tvDist_*`, `sgm_half_tvDist_bound`) and in unnormalized `tvDist` form.
- **Discrepancies documented in `## Formalization Notes`**:
  - In `main.tex:308`, the quadratic drift term under process (1) noise `g_{kh}` is printed as `-1/4` instead of `+1/4` (`main.tex:321` uses the corrected `+1/4` form). Formalized in corrected form in `stepLikelihoodRatio_eq_processOne` with a 1D counterexample in `Errata.lean`.
  - In `main.tex:191`, `TV(q, p_T) ≤ W_2(q, p_T)` fails even for smooth, nondegenerate Gaussian distributions with finite `KL(· ‖ γ^d)`; a concrete 1D Gaussian counterexample is formalized in `Errata.lean`. Bypassing this intermediate claim, `half_tvDist_ouForwardLaw_stdGaussian_le` and `sgm_half_tvDist_bound` in `DiffusionBounds.lean` prove the paper's headline TV bounds unconditionally for all `T ≥ 0` and all `q` with finite `KL(q ‖ γ^d)`.
- **Empirical simulations**: Numerical experiments and simulation plots in Section 1.4 (`implementation & results`, `main.tex:394-447`) and the qualitative comparison table (`main.tex:449-471`) are empirical/prose commentary outside the formal mathematical claims.

## Module Map

- `Papers/arxiv_2412_19114/Defs.lean` — One-step discrete Euler–Maruyama Markov kernel (`emStepKernel`), `N`-step composite transition kernel (`emIterKernel`), finite-horizon path law (`emPathLaw`) on `Fin (N + 1) → EuclideanSpace ℝ (Fin d)`, marginal coordinate pushforwards, and forward Ornstein–Uhlenbeck transition kernel (`ouForwardKernel`) and marginal law (`ouForwardLaw`).
- `Papers/arxiv_2412_19114/DiscreteGirsanov.lean` — Pointwise quadratic difference and step likelihood ratios under processes (1) and (2) (`main.tex:246-309`), zero-expectation Gaussian noise inner-product term (`main.tex:322`), one-step conditional Gaussian KL formula (`klDiv_emStepKernel`), exact `N`-step path-law Discrete Girsanov KL identity (`klDiv_emPathLaw`), terminal `L²` score-error KL bound (`klDiv_emIterKernel_le_of_step_mse`), and continuous-to-discrete Girsanov exponent and reciprocal `dQ/dP` / `dP/dQ` correspondence (`main.tex:343-382`).
- `Papers/arxiv_2412_19114/DiffusionBounds.lean` — TVD Data Processing / triangle decomposition (`tvDist_comp_triangle_le`), normalized Pinsker inequality (`half_tvDist_sq_le_half_toReal_klDiv`), score-estimation TV bound via Discrete Girsanov (`half_tvDist_emIterKernel_le_of_step_mse`), stationarity of `stdGaussian` under the forward OU kernel (`ouForwardKernel_comp_stdGaussian`), exponential `W₂` contraction (`wassersteinEDist_ouForwardLaw_le`), Talagrand + OU initialization bound (`toReal_wassersteinEDist_ouForwardLaw_stdGaussian_le_klDiv`), OU KL contraction (`klDiv_ouForwardLaw_stdGaussian_le_klDiv`), unconditional OU TV initialization bound (`half_tvDist_ouForwardLaw_stdGaussian_le`), and unconditional overall SGM total variation error bound (`sgm_half_tvDist_bound`).
- `Papers/arxiv_2412_19114/Errata.lean` — Compiling counterexamples on `EuclideanSpace ℝ (Fin 1)` for `main.tex:308` (`erratum_processOne_likelihoodRatio_counterexample`) and `main.tex:191` (`erratum_tv_le_wassersteinTwo_counterexample`).
