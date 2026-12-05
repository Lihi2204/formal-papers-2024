# Secure Semantic Communications: From Perspective of Physical Layer Security

## Source & Attribution

- **Title**: *Secure Semantic Communications: From Perspective of Physical Layer Security*
- **Author(s)**: Yongkang Li, Zheng Shi, Han Hu, Yaru Fu, Hong Wang, Hongjiang Lei
- **Copyright**: Copyright © 2024 Yongkang Li, Zheng Shi, Han Hu, Yaru Fu, Hong Wang, Hongjiang Lei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02095 (`arXiv:2408.02095v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization captures the mathematical model, performance metrics, and information-theoretic proofs of `arXiv:2408.02095v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Wire-Tap Semantic Channel Model & Performance Metrics (`Papers/arxiv_2408_02095/Metrics.lean`)**:
  - End-to-end semantic encoder, channel encoder, block-fading wire-tap channel $\mathbf{y}_\kappa = \sqrt{P} h_\kappa \mathbf{x} + \mathbf{w}_\kappa$ ($\kappa \in \{B, E\}$), channel decoder, and semantic decoder equations (Section II-A, Eqs. 1–3), together with average main-channel SNR $\gamma_T = \mu d_B^2 P / \mathcal{N}$ (Section IV).
  - Contiguous $n$-gram multiset extraction, frequency counts $C_k(\cdot)$, clipped $n$-gram precision $f_n$, brevity penalty $[1 - l_{\mathbf{s}} / l_{\hat{\mathbf{s}}_\kappa}]^-$, and the **BLEU** score (Section II-B.1, Eqs. 4–5), including logarithmic equivalence, nonnegativity, unit upper bound, and self-similarity.
  - Secure clipped $n$-gram precision $\bar{f}_n$ and the **Secure BLEU (S-BLEU)** metric (Section II-B.2, Eqs. 6–7), proving $\mathrm{S\text{-}BLEU}(\mathbf{s}, \hat{\mathbf{s}}_B, \hat{\mathbf{s}}_E) \le \mathrm{BLEU}(\mathbf{s}, \hat{\mathbf{s}}_B)$ for nonnegative weights, anti-monotonicity in Eve's intercepted $n$-gram counts, zero-eavesdropping equality ($\mathrm{S\text{-}BLEU} = \mathrm{BLEU}$), and full-eavesdropping collapse ($\mathrm{S\text{-}BLEU} = 0$).
  - Exact verification of the worked example in Section II-B.2 (`"weather is good today"` sent by Alice, `"weather is nice today"` received by Bob, `"weather good"` eavesdropped by Eve), proving $\mathrm{BLEU} = 3/4$ and $\mathrm{S\text{-}BLEU} = 1/2$.
- **Variational Inference Bound, Secrecy Capacity & Training Objectives (`Papers/arxiv_2408_02095/VariationalSecrecy.lean`)**:
  - **Theorem 1** (Section III-A.1): Exact decomposition of conditional mutual information
    $$I(\mathbf{s}; \mathbf{y}_\kappa \mid h_\kappa) = H(\mathbf{s}) - \mathbb{E}_{p(\mathbf{y}_\kappa \mid h_\kappa)}[\mathcal{L}_{\mathrm{CE}}(\mathbf{s}, \hat{\mathbf{s}}_\kappa)] + \mathbb{E}_{p(\mathbf{y}_\kappa \mid h_\kappa)}[D_{\mathrm{KL}}(p(\cdot \mid \mathbf{y}_\kappa, h_\kappa) \,\Vert\, q(\cdot \mid \mathbf{y}_\kappa))],$$
    yielding the variational lower bound $I(\mathbf{s}; \mathbf{y}_\kappa \mid h_\kappa) \ge H(\mathbf{s}) - \mathbb{E}[\mathcal{L}_{\mathrm{CE}}(\mathbf{s}, \hat{\mathbf{s}}_\kappa)]$, necessary and sufficient tightness when the variational decoder equals the true Bayesian posterior, and the fading-averaged lower bound (Eq. 8).
  - **Phase II Secrecy Capacity & Unified Loss** (Section III-A.2, Eqs. 11–13): Secrecy loss $L_{\mathrm{SSC}} = \mathcal{L}_{\mathrm{CE}}(\mathbf{s}, \hat{\mathbf{s}}_B) - \mathcal{L}_{\mathrm{CE}}(\mathbf{s}, \hat{\mathbf{s}}_E)$, exact source-entropy cancellation in $I(\mathbf{s}; \mathbf{y}_B \mid h_B) - I(\mathbf{s}; \mathbf{y}_E \mid h_E)$, algebraic decomposition of the unified loss $L_{\mathrm{INT}} = (w_1 + w_2)\mathcal{L}_{\mathrm{CE}}(\mathbf{s}, \hat{\mathbf{s}}_B) - w_2\mathcal{L}_{\mathrm{CE}}(\mathbf{s}, \hat{\mathbf{s}}_E) = w_1\mathcal{L}_{\mathrm{CE}}(\mathbf{s}, \hat{\mathbf{s}}_B) + w_2 L_{\mathrm{SSC}}$, and ergodic secrecy capacity $C_s = \mathbb{E}_{p(h_B, h_E)}[\max(C_B - C_E, 0)]$.
  - **Backpropagation Gradient Chain Rule** (Section III-A.1, Eq. 10): Fréchet derivative chain rule across the block-fading channel $\mathbf{y}_\kappa = \sqrt{P} h_\kappa \mathbf{x} + \mathbf{w}_\kappa$ and its unit-power ($P = 1$) specialization.
  - **Non-Vacuity Witness**: Explicit binary wire-tap semantic channel over `Bool` exhibiting strictly positive variational KL gap, zero eavesdropper mutual information, and strictly positive secrecy capacity.

**Scope Note**: Section IV presents empirical neural-network simulation experiments on the Europarl corpus (Figs. 3–5), which are experimental evaluations rather than mathematical theorems and are not formalized.

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_02095.lean` | Overview | Root export module for `Papers.arxiv_2408_02095` |
| `Papers/arxiv_2408_02095/Metrics.lean` | Section II, Section IV (SNR) | Wire-tap channel equations, $n$-grams, BLEU, S-BLEU, bounds, monotonicity, worked example |
| `Papers/arxiv_2408_02095/VariationalSecrecy.lean` | Section III | Theorem 1 variational lower bound, tightness, Phase II secrecy capacity & losses, gradient chain rule, witness |
