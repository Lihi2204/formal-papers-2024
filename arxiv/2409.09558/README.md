# Formalization of *A Statistical Viewpoint on Differential Privacy* (`arXiv:2409.09558v2`)

## Formalization Notes

The following mathematical inaccuracies appear in the compiled LaTeX source of Weijie J. Su,
*A Statistical Viewpoint on Differential Privacy: Hypothesis Testing, Representation and Blackwell's
Theorem* (`arXiv:2409.09558v2`, dated October 21, 2024). For each item, a compiling genuine-carrier
counterexample and the corresponding adjusted formulation are formalized in `Papers/arxiv-2409.09558/`.

1. **Section 2.3 (`ht.tex:107`, `arXiv:2409.09558v2`) — Total variation link formula without
   $Q \ll P$**:
   The text states that total variation distance corresponds to the link function
   $d_{\mathrm{TV}}(f) = \frac{1}{2}\int_0^1 |1 + f'(x)|\,dx$ for $f = T(P, Q)$. When $Q$ is not
   absolutely continuous with respect to $P$, the singular part of $Q$ contributes an additional
   boundary term $(1 - f(0))/2$, so $d_{\mathrm{TV}}(T(P, Q))$ underestimates $\mathrm{TV}(P, Q)$.
   For $P = \mathrm{Unif}(0, 1)$ and $Q = \mathrm{Unif}(2, 3)$ on $\mathbb{R}$,
   $d_{\mathrm{TV}}(T(P, Q)) = \frac{1}{2} \ne 1 = \mathrm{TV}(P, Q)$.
   - **Counterexample**: `Papers.arxiv_2409_09558.exists_smooth_prob_tvDPLink_ne_statTV` in
     [LinkFunctions.lean](Papers/arxiv_2409_09558/LinkFunctions.lean).
   - **Formalization**: `Papers.arxiv_2409_09558.statTV_eq_add_tvDPLink_tradeOff` proves the exact
     identity $\mathrm{TV}(P, Q) = \frac{1 - T(P, Q)(0)}{2} + \frac{1}{2}\int_0^1 |1 + f'(x)|\,dx$
     for all probability measures $P, Q$, and `statTV_eq_tvDPLink_tradeOff_iff` establishes that
     $\mathrm{TV}(P, Q) = d_{\mathrm{TV}}(T(P, Q))$ holds if and only if $Q \ll P$.

2. **Section 2.3 (`ht.tex:141–144`, Equation (4), `arXiv:2409.09558v2`) — Root non-existence in the
   approximate differential privacy dual equation**:
   Equation (4) defines the link $d_\infty^\delta(f)$ as the unique root in $\varepsilon \ge 0$ of
   $f^*(-e^{-\varepsilon}) + e^{-\varepsilon}(1 - \delta) = 0$, noting in Footnote 5 that if no
   root exists (which is attributed to $\delta$ being small), $\varepsilon$ is set to $\infty$.
   Because $f^*(-e^{-\varepsilon}) + e^{-\varepsilon}(1 - \delta) =
   e^{-\varepsilon}(H_{e^\varepsilon}(P, Q) - \delta)$ and $H_{e^\varepsilon}(P, Q) \le
   H_1(P, Q) = \mathrm{TV}(P, Q)$ for all $\varepsilon \ge 0$, non-existence of a root in
   $\varepsilon \ge 0$ occurs instead when $\delta > \mathrm{TV}(P, Q)$ (where $(P, Q)$ already
   satisfies $(0, \delta)$-indistinguishability, so the minimal privacy parameter is $\varepsilon =
   0$ rather than $\varepsilon = \infty$). For $P = \mathcal{N}(0, 1)$, $Q = \mathcal{N}(1/10, 1)$,
   and $\delta = 1/2$, no root $\varepsilon \ge 0$ exists even though $(P, Q)$ is
   $(0, 1/2)$-indistinguishable.
   - **Counterexample**:
     `Papers.arxiv_2409_09558.exists_gaussianReal_dual_no_root_and_approxIndistinguishable` in
     [ApproxDPLink.lean](Papers/arxiv_2409_09558/ApproxDPLink.lean).
   - **Formalization**: `Papers.arxiv_2409_09558.existsUnique_nonneg_dual_root_of_lt_of_le` proves
     existence and uniqueness of a root in $\varepsilon \ge 0$ on the exact range
     $1 - T(Q, P)(0) < \delta \le \mathrm{TV}(P, Q)$, and `Papers.arxiv_2409_09558.approxDPLink`
     gives the globally valid link $\inf\{\varepsilon \ge 0: f^*(-e^{-\varepsilon}) +
     e^{-\varepsilon}(1 - \delta) \le 0\}$ on $\overline{\mathbb{R}}_+$.

3. **Section 3.2, Item 2 (`techniques.tex:85`, `arXiv:2409.09558v2`) — Unflipped quantile
   argument in canonical noise distributions**:
   Item 2 states that a real random variable $Z$ with cumulative distribution function $F$ is a
   canonical noise distribution (Awan and Vadhan, 2023, Definition 3.1(2)) if
   $T(Z, Z + 1)(\alpha) = F(F^{-1}(\alpha) - 1)$ for all $\alpha \in (0, 1)$, omitting the
   complement $1 - \alpha$ inside $F^{-1}$. Because $\alpha \mapsto F(F^{-1}(\alpha) - 1)$ is
   monotone nondecreasing on $(0, 1)$ whereas $T(Z, Z + 1)$ is antitone with
   $T(Z, Z + 1)(3/4) < T(Z, Z + 1)(1/4)$ for non-degenerate shifts, no probability measure on
   $\mathbb{R}$ satisfies $T(Z, Z + 1)(\alpha) = F(F^{-1}(\alpha) - 1)$ on $(0, 1)$.
   - **Counterexamples**: `Papers.arxiv_2409_09558.not_exists_prob_tradeOff_shift_eq_cdf_quantile_unflipped`
     and `Papers.arxiv_2409_09558.not_exists_prob_gaussianTradeOff_one_cdf_quantile_unflipped` in
     [Composition.lean](Papers/arxiv_2409_09558/Composition.lean).
   - **Formalization**: `Papers.arxiv_2409_09558.IsCanonicalNoise` in [Composition.lean](Papers/arxiv_2409_09558/Composition.lean)
     uses the complemented quantile $T(Z, Z + 1)(\alpha) = F(F^{-1}(1 - \alpha) - 1)$ and is
     instantiated for $\mathcal{N}(0, 1)$ in `isCanonicalNoise_gaussianReal_zero_one`.

## Source & Attribution

- **Title**: *A Statistical Viewpoint on Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem*
- **Author(s)**: Weijie J. Su
- **Copyright**: Copyright © 2024 Weijie J. Su (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09558 (`arXiv:2409.09558v2`, October 21, 2024); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the mathematical definitions, propositions, theorems, and applications in Weijie J. Su, *A Statistical Viewpoint on Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem* (`arXiv:2409.09558v2`). All declarations live inside `namespace Papers.arxiv_2409_09558` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [Papers/arxiv-2409.09558.lean](Papers/arxiv_2409_09558/): Root umbrella exporting all formalization modules.
- [TradeOff.lean](Papers/arxiv_2409_09558/TradeOff.lean): Hypothesis-testing trade-off functions $T(P, Q)$, Neyman–Pearson attainment, Stieltjes canonical representation, generalized inverse $f^{-1}$, Markov-kernel post-processing, and $f$-differential privacy (`IsFDiffPrivate`).
- [Blackwell.lean](Papers/arxiv_2409_09558/Blackwell.lean): Blackwell's informativeness theorem (`tradeOff_le_iff_exists_markovKernel`), metric-based privacy counterexample for Wasserstein distance (`not_wassersteinEDist_postProcessing`), and the Representation Theorem (`representation_theorem`).
- [LinkFunctions.lean](Papers/arxiv_2409_09558/LinkFunctions.lean): Total variation and pure $(\varepsilon, 0)$-DP link functions (`tvDPLink`, `pureDPLink`).
- [ApproxDPLink.lean](Papers/arxiv_2409_09558/ApproxDPLink.lean): Approximate $(\varepsilon, \delta)$-DP link via Fenchel conjugation (`tradeOffConj`, `tradeOffConj_tradeOff_dual_eq`, `isFDiffPrivate_epsDeltaTradeOff_iff`).
- [RenyiSeparation.lean](Papers/arxiv_2409_09558/RenyiSeparation.lean): Rényi divergence link (`renyiDPLink`) and the Bernoulli separation proposition (`exists_pos_renyiDiv_ge_and_statTV_lt`).
- [Composition.lean](Papers/arxiv_2409_09558/Composition.lean): Gaussian trade-off functions $G_\mu$, canonical noise distributions (`IsCanonicalNoise`), adaptive sequential composition ($f_1 \otimes \cdots \otimes f_m$), and the Privacy Central Limit Theorem (`tendsto_cltGaussianParam_gaussianTradeOff`).
- [MixtureAndCensus.lean](Papers/arxiv_2409_09558/MixtureAndCensus.lean): Mixture distribution trade-off lower bound and U.S. Census discrete Gaussian disclosure avoidance system (`isFDiffPrivate_discreteGaussianDAS`, `isFDiffPrivate_usCensusDAS_72`).
- [SymmHull.lean](Papers/arxiv_2409_09558/SymmHull.lean): Empirical risk, gradient clipping, subsampling trade-off operator $p f + (1 - p)\mathrm{id}$, symmetrized double conjugate $\min\{f, f^{-1}\}^{**}$, and $T$-step DP-SGD privacy (`isFDiffPrivate_dpSgd`).
- [DPSGD.lean](Papers/arxiv_2409_09558/DPSGD.lean): DP-SGD Privacy CLT asymptotics (`tendsto_cltGaussianParam_dpSgd`), privacy-loss log-likelihood ratios (`dpSgdLLR₁`, `dpSgdLLR₂`), and shifted last-iterate contraction for private convex optimization (`lastIterate_shifted_gaussianTradeOff_le`).
- `## Formalization Notes`: Verified formalization notes in `arXiv:2409.09558v2` with formal counterexamples and repairs.

## Source Correspondence

| Source Location (`arXiv:2409.09558v2`) | Mathematical Content | Formalized Declarations |
|---|---|---|
| Section 2.1–2.2 (`ht.tex:3–69`) | Trade-off function $T(P, Q)$, Neyman–Pearson attainment, Axioms 1–2, Wasserstein post-processing failure | `tradeOff`, `exists_isMostPowerfulTest_attains_tradeOff`, `tradeOff_comp_ge`, `IsPostProcessingInvariant`, `not_wassersteinEDist_postProcessing` |
| Section 2.3 (`ht.tex:72–166`) | Theorem 2.1 (Representation Theorem via link function $\phi$) | `canonicalDPLink`, `representation_theorem` |
| Section 2.4 (`ht.tex:168–213`) | Theorem 2.2 (Blackwell's Theorem) and Proposition 2.1 (Rényi vs. TV separation) | `tradeOff_le_iff_exists_markovKernel`, `exists_pos_renyiDiv_ge_and_statTV_lt` |
| Section 3.1 (`techniques.tex:7–60`) | Definition 3.1 ($f$-DP), TV / pure DP / $(\varepsilon, \delta)$-DP / Rényi links, Theorem 3.1 (Fenchel duality) | `IsFDiffPrivate`, `tvDPLink`, `pureDPLink`, `tradeOffConj_tradeOff_dual_eq`, `isFDiffPrivate_epsDeltaTradeOff_iff`, `renyiDPLink` |
| Section 3.2 (`techniques.tex:61–93`) | Gaussian mechanisms, Gaussian trade-off $G_\mu$, canonical noise distributions | `gaussianTradeOff`, `gaussianTradeOff_apply_of_mem_Ioo`, `isGaussianDiffPrivate_euclidean_add_multivariateGaussian`, `IsCanonicalNoise`, `isCanonicalNoise_gaussianReal_zero_one` |
| Section 3.3 (`techniques.tex:94–147`) | Tensor product $f_1 \otimes \cdots \otimes f_m$, adaptive composition, Gaussian composition, Privacy CLT, Proposition 3.1 (privacy-loss LLR duality) | `tradeOffTensorFin`, `isFDiffPrivate_adaptiveTranscript`, `tradeOffTensorFin_gaussianTradeOff`, `tendsto_cltGaussianParam_gaussianTradeOff`, `isApproxIndistinguishable_of_iIndepFun_privacyLoss` |
| Section 4.1 (`application.tex:6–47`) | Empirical risk, gradient clipping, subsampling $p G_{1/\sigma} + (1 - p)\mathrm{id}$, symmetrized hull $\min\{f, f^{-1}\}^{**}$, DP-SGD Privacy CLT, LLR variables $X_i^{(1)}, Y_i^{(1)}, X_i^{(2)}, Y_i^{(2)}$ | `empiricalRisk`, `clipGrad`, `norm_avgClippedGrad_sub_le_of_replace`, `subsampleTradeOff`, `tradeOffSymmHull`, `tradeOffSymmHull_gaussianTradeOff`, `isFDiffPrivate_dpSgd`, `tendsto_cltGaussianParam_dpSgd`, `dpSgdLLRNull₁`, `dpSgdLLRAlt₁`, `dpSgdLLRNull₂`, `dpSgdLLRAlt₂` |
| Section 4.2 (`application.tex:49–65`) | Full-trajectory $\sqrt{T}$ vacuity and shifted interpolation trajectory $\{\widetilde{\theta}_t\}$ replacing $T$ by $T - \tau$ | `tendsto_dpSgdFiniteCltMu_atTop`, `tendsto_gaussianTradeOff_dpSgdFiniteCltMu_zero`, `shiftedNoisyIterates`, `shiftedNoisyIterates_eq_of_le`, `shiftedNoisyIterates_last`, `lastIterate_shifted_gaussianTradeOff_le` |
| Section 4.3 (`application.tex:68–121`) | Mixture distribution trade-off bound (Eq. (12)) and tightness cases | `mixtureMeasure`, `mixture_tradeOff_ge`, `mixture_tradeOff_eq_of_identical`, `mixture_tradeOff_eq_of_disjoint_support` |
| Section 4.4 (`application.tex:123–142`) | Discrete Gaussian mechanism, product likelihood ratio, and 72-query U.S. Census DAS | `discreteGaussianMeasure_real_singleton_eq`, `llr_pi_discreteGaussianMeasure`, `isFDiffPrivate_discreteGaussianDAS`, `usCensusQueryCount`, `isFDiffPrivate_usCensusDAS_72`, `exists_heterogeneous_discreteGaussian_llr_not_int_multiple` |

## Scope Notes

- All mathematical definitions, axioms, propositions, theorems, and analytical corollaries in `arXiv:2409.09558v2` are formalized unconditionally under standard Lean axioms.
- Empirical benchmark tables (`tables/lr_table_ep.tex`, Tables 2–3 in `application.tex`) and illustrative plots (`figs/nonfDP`, `figs/edgeworth`, omitted from the arXiv TeX source archive) report numerical experiment evaluations rather than formal mathematical theorems; the underlying theoretical guarantees are proved in full in the modules above.
