# IRS Configuration Techniques for Ultra Wideband Signals and THz Communications (`arXiv:2401.05164v1`)

Lean 4 formalization of the analytical system model, achievable-rate upper bounds, rank bounds, and narrowband/wideband intelligent reflecting surface (IRS) configuration optimality results from Alberto Tarable, Laura Dossi, Giuseppe Virone, and Alessandro Nordio, *IRS Configuration Techniques for Ultra Wideband Signals and THz Communications* (`arXiv:2401.05164v1`).

## Formalization Notes

The notes below record mathematical discrepancies encountered when formalizing `TWC2023_submission.tex` (`arXiv:2401.05164v1`).

### 1. Matrix Transpose in the Quadratic Received-Power Expansion (`eq:upper_bound2`, `eq:Pr_gamma`)

- **Location**: Section III, Proposition 1, Equation `eq:upper_bound2` (line 699), and Appendix A, Equation `eq:Pr_gamma` (line 1708) of `TWC2023_submission.tex` (`arXiv:2401.05164v1`).
- **Source statement**: With $[\mathbf{T}]_{\ell,\ell'} = \int_{\mathcal{B}} \mathrm{tr}\{\mathbf{H}_\ell(f)\mathbf{G}(f)\mathbf{H}_{\ell'}^{\mathsf{H}}(f)\}\,\mathrm{d}f$, $w = \int_{\mathcal{B}} \mathrm{tr}\{\bar{\mathbf{H}}(f)\mathbf{G}(f)\bar{\mathbf{H}}^{\mathsf{H}}(f)\}\,\mathrm{d}f$, and $q_\ell^* = \int_{\mathcal{B}} \mathrm{tr}\{\mathbf{H}_\ell(f)\mathbf{G}(f)\bar{\mathbf{H}}^{\mathsf{H}}(f)\}\,\mathrm{d}f$, the source writes
  $$P^{\mathrm{rx}}(\boldsymbol{\gamma}) = \boldsymbol{\gamma}^{\mathsf{H}} \mathbf{T} \boldsymbol{\gamma} + w + 2\,\mathrm{Re}\{\mathbf{q}^{\mathsf{H}} \boldsymbol{\gamma}\}.$$
- **Note**: Expanding $\mathbf{H}(f,\boldsymbol{\gamma}) = \sum_{\ell=1}^L \gamma_\ell \mathbf{H}_\ell(f) + \bar{\mathbf{H}}(f)$ yields the quadratic sum $\sum_{\ell=1}^L \sum_{\ell'=1}^L \gamma_\ell \gamma_{\ell'}^* [\mathbf{T}]_{\ell,\ell'}$. Because $\boldsymbol{\gamma}^{\mathsf{H}} \mathbf{T} \boldsymbol{\gamma} = \sum_{\ell,\ell'} \gamma_\ell^* [\mathbf{T}]_{\ell,\ell'} \gamma_{\ell'} = \sum_{\ell,\ell'} \gamma_\ell \gamma_{\ell'}^* [\mathbf{T}]_{\ell',\ell} = \boldsymbol{\gamma}^{\mathsf{H}} \mathbf{T}^{\mathsf{T}} \boldsymbol{\gamma}$, the exact quadratic term is $\mathrm{Re}\{\boldsymbol{\gamma}^{\mathsf{H}} \mathbf{T}^{\mathsf{T}} \boldsymbol{\gamma}\}$ (where $\mathbf{T}^{\mathsf{T}} = \overline{\mathbf{T}}$ since $\mathbf{T}$ is Hermitian).
- **Impact**:
  - When multipath is absent ($\bar{\mathbf{H}}(f) = \mathbf{0}$, so $w = 0$ and $\mathbf{q} = \mathbf{0}$), the map $\boldsymbol{\gamma} \mapsto \boldsymbol{\gamma}^*$ preserves unimodularity and identifies $\boldsymbol{\gamma}^{\mathsf{H}} \mathbf{T}^{\mathsf{T}} \boldsymbol{\gamma}$ with $\boldsymbol{\gamma}^{\mathsf{H}} \mathbf{T} \boldsymbol{\gamma}$, so the supremum over $|\gamma_\ell| = 1$ is unchanged (`ucqpObjective_transpose_zero_multipath`, `iSup_ucqpObjective_transpose_zero_multipath`).
  - When multipath is present ($\bar{\mathbf{H}}(f) \neq \mathbf{0}$), conjugating $\boldsymbol{\gamma}$ alters $\mathrm{Re}\{\mathbf{q}^{\mathsf{H}} \boldsymbol{\gamma}\}$, so $\boldsymbol{\gamma}^{\mathsf{H}} \mathbf{T}^{\mathsf{T}} \boldsymbol{\gamma} + w + 2\,\mathrm{Re}\{\mathbf{q}^{\mathsf{H}} \boldsymbol{\gamma}\}$ and $\boldsymbol{\gamma}^{\mathsf{H}} \mathbf{T} \boldsymbol{\gamma} + w + 2\,\mathrm{Re}\{\mathbf{q}^{\mathsf{H}} \boldsymbol{\gamma}\}$ can differ both pointwise and in their maxima over unimodular vectors.
- **Formalization**:
  - Exact identity proved in `Papers.arxiv_2401_05164.receivedPowerFromGamma_eq_ucqpObjective_transpose` (`Papers/arxiv_2401_05164/RateUpperBound.lean`).
  - Concrete $L = 2, M_1 = 1, M_2 = 1$ counterexample proved in `Papers.arxiv_2401_05164.counterexample_eq_Pr_gamma_without_transpose` (`Papers/arxiv_2401_05164/RateUpperBound.lean`), where $P^{\mathrm{rx}}(\boldsymbol{\gamma}) = 1$ while replacing $\mathbf{T}^{\mathsf{T}}$ with $\mathbf{T}$ evaluates to $5$.

## Source & Attribution

- **Title**: *IRS Configuration Techniques for Ultra Wideband Signals and THz Communications*
- **Author(s)**: Alberto Tarable, Laura Dossi, Giuseppe Virone, Alessandro Nordio
- **Copyright**: Copyright © 2024 Alberto Tarable, Laura Dossi, Giuseppe Virone, Alessandro Nordio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.05164 (`arXiv:2401.05164v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2401_05164`, built directly on `Mathlib` and `TauCeti`.

- **Formalized analytical content**: Every mathematical definition, proposition, corollary, remark, and proof in Sections II, III, IV, V-B, and Appendices A–D of `TWC2023_submission.tex` (`arXiv:2401.05164v1`) is formalized and proved:
  1. Frequency-dependent THz IRS element model (`eq:zeta_ell_approx`), rank-1 per-element IRS path matrix factorization (`eq:Hl_f`), image-theorem specular reflector multipath (`eq:barH`), end-to-end channel matrix (`eq:H_f`), transmit power (`Eq:Pt`), achievable rate (`eq:R`), received power (`eq:P_r`), IRS spatial-frequency correlation matrix (`eq:Tm`), rank-mode bandwidth measures (`eq:B_m`), cross-correlation vector (`eq:q_ell`), and the Unimodular-Constraint Quadratic Problem (UCQP) objective (`eq:UCQP`).
  2. Proposition 1 (`prop:1`, `eq:upper_bound`–`eq:upper_bound3`, Appendix A) upper-bounding $R(\boldsymbol{\theta})$ and $\sup_{\boldsymbol{\theta}} R(\boldsymbol{\theta})$ via eigenvalue concavity and Rayleigh-quotient spectral relaxation, its rank-1 specialization (`eq:upper_bound_rank1`), Remark 2 low-SNR first-order expansion, and Proposition 2 (`prop:1bis`, `eq:rank_bound`, Appendix A) bounding $\mathrm{rank}(\mathbf{Q}(f,\boldsymbol{\theta}))$.
  3. Dominant-eigenvector phase extraction (`eq:eig`) and spherical relaxation (`eq:UCQP_no_mpath`), the narrowband configuration family (`eq:NB`), Proposition 3 (`prop:2`, Appendix B) on monochromatic optimality, Proposition 4 (`prop:3`, `eq:f_cond`–`eq:f_cond_2`, Appendix C) on wideband optimality under the delay-spread condition $B_w T_{\mathrm{DS}} \le 1/2$ and its 2D linear-array corollaries, Proposition 5 (`prop:4`, `eq:case2`, `eq:smart`, Appendix D) on asymptotic optimality as $L \to \infty$ for discrete multi-subcarrier spectra, and existence of optimal narrowband frequencies (`eq:NB_opt`).
  4. Section V-B multi-beam transmit PSD (`eq:G_simulations`), sub-band rectangular pulse allocation (`eq:gk`), equal power loading, and ULA steering vectors (`eq:central_bf`, `eq:adapted_bf`).
- **Scope boundary**: Numerical simulation plots and iterative heuristic benchmarks in Section V-C/D (SCF and SDR runtime comparisons) are empirical evaluations rather than theorem statements and are not formalized.

## Module Map

- [`Papers/arxiv_2401_05164.lean`](Papers/arxiv_2401_05164/): Top-level umbrella module re-exporting all formalization modules.
- [`Papers/arxiv_2401_05164/SystemModel.lean`](Papers/arxiv_2401_05164/SystemModel.lean): Section II physical THz channel model, Section III quadratic power definitions, and Section V-B multi-beam sub-band and ULA beamforming definitions.
- [`Papers/arxiv_2401_05164/RateUpperBound.lean`](Papers/arxiv_2401_05164/RateUpperBound.lean): Section III and Appendix A rate upper bounds (Proposition 1), rank-1 corollary, low-SNR bound (Remark 2), spatial rank bound (Proposition 2), and quadratic transpose counterexample.
- [`Papers/arxiv_2401_05164/ConfigurationTechniques.lean`](Papers/arxiv_2401_05164/ConfigurationTechniques.lean): Sections IV-B, IV-C, IV-C1, and Appendices B–C covering max-eigenvalue phase extraction, spherical relaxation, narrowband configurations, monochromatic optimality (Proposition 3), and wideband delay-spread optimality (Proposition 4).
- [`Papers/arxiv_2401_05164/DiscreteSpectrumOptimality.lean`](Papers/arxiv_2401_05164/DiscreteSpectrumOptimality.lean): Sections IV-C2, IV-C3, and Appendix D covering discrete-spectrum asymptotic optimality as $L \to \infty$ (Proposition 5), compact-band existence of optimal narrowband frequencies, and an intended-domain joint non-vacuity witness (`exists_joint_nonvacuous_system_instance`).
- `## Formalization Notes`: Notes on minor matrix-transpose and TeX brace discrepancies in `arXiv:2401.05164v1`.
