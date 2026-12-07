# Limits on Inferring T-cell Specificity from Partial Information

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, classification bounds, mixture scaling laws, and sequence-feature models in James Henderson, Yuta Nagano, Martina Milighetti, and Andreas Tiffeau-Mayer, *Limits on Inferring T-cell Specificity from Partial Information* (`arXiv:2404.12565v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All mathematical statements, definitions, and derivations in `arXiv:2404.12565v1` formalize directly under their stated positivity and uncorrelation hypotheses. For the general-order Rényi entropy $H_\alpha[P(X)]$ and escort weights $\rho_\alpha(y)$ ($\alpha \neq 1$, Eqs. 3 and A1–A5 in `CoincidenceFramework.lean`), sums are explicitly restricted to the distribution's support ($P(x) \neq 0$) rather than summing $0^\alpha$ over zero-probability outcomes; this matches Hartley entropy $\log_2 |\mathrm{supp}(P)|$ at $\alpha = 0$ and avoids `0 ^ α` totalizations for $\alpha \le 0$.

## Source & Attribution

- **Title**: *Limits on Inferring T-cell Specificity from Partial Information*
- **Author(s)**: James Henderson, Yuta Nagano, Martina Milighetti, Andreas Tiffeau-Mayer
- **Copyright**: Copyright © 2024 James Henderson, Yuta Nagano, Martina Milighetti, Andreas Tiffeau-Mayer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.12565 (`arXiv:2404.12565v1`); DOI: https://doi.org/10.1073/pnas.2408696121; arXiv q-bio.BM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, information-theoretic identities, Bayesian classification bounds, motif-mixture and false-positive scaling laws, and synthetic sequence models in `arXiv:2404.12565v1` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical data-analysis evaluations on sequencing datasets (Minervina, Dash, and OLGA outputs) and Monte Carlo simulation curves lie outside the formal theorem scope.

## Module Map

- [`Papers/arxiv_2404_12565/CoincidenceFramework.lean`](Papers/arxiv_2404_12565/CoincidenceFramework.lean) — Section 1 and Appendices A–B: discrete feature coincidence probabilities, Simpson's effective diversity $D(X) = 1 / p_C[P(X)]$, support-restricted general order-$\alpha$ Rényi entropy and Jizba–Arimitsu conditional Rényi entropy, general-order additivity $H_\alpha[P(X, Y)] = H_\alpha[P(X)] + H_\alpha[P(Y \mid X)]$ ($\alpha \neq 1$), specialization at $\alpha = 2$ to coincidence entropy (and $\alpha = 0$ to Hartley entropy), conditional coincidence entropy, Bayes' theorem, coincidence mutual information (relevancy), conditional mutual information, and interaction information identities.
- [`Papers/arxiv_2404_12565/ClassificationOdds.lean`](Papers/arxiv_2404_12565/ClassificationOdds.lean) — Sections 2 and 4.2, Appendices C.1–C.3 and C.5: spiked-in mixture likelihood ratios under background-selection uncorrelation, single-epitope and multi-epitope average posterior odds $\mathbb{O}_{\mathrm{post}} = 2^{I_2(X,\Pi)}\,\mathbb{O}_{\mathrm{prior}}$, critical prior odds and prior probability threshold $P_{\mathrm{prior}} \ge T\,2^{-I_2}/(1 + T\,2^{-I_2})$, specificity versus draw probability bounds, and fuzzy-match classification odds at distance $\Delta$.
- [`Papers/arxiv_2404_12565/MixtureModels.lean`](Papers/arxiv_2404_12565/MixtureModels.lean) — Sections 3.1 and 3.4, Appendices D.1–D.2: local relevancy $i_2(X, \pi)$, local conditional mutual information, local interaction information $i_{2,\mathrm{int}}(X,Y\mid\pi)$, exact within-motif and cross-motif coincidence decompositions, $M$-motif linear scaling laws with slopes $\pm 1$, and false-positive mixture scaling laws.
- [`Papers/arxiv_2404_12565/SequenceFeatures.lean`](Papers/arxiv_2404_12565/SequenceFeatures.lean) — Sections 3.2, 3.3, and Appendix E.2, Appendix C.4: discrete sequence features (length, net charge, residue count), independent paired-chain background entropy additivity, deterministic sub-feature redundancy, and the synthetic $(q, k, M, c)$-motif repertoire model (`uniformSeqPMF`, `singleMotifSeqPMF`, and general $M$-motif `multiMotifSeqSet`/`multiMotifSeqPMF` with $(q = 20, k = 4, M = 5, c = 3)$ witnesses).
- [`PaperLib/InformationTheory/Renyi/Coincidence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Renyi/Coincidence.lean) — Reusable discrete coincidence probability, cross-coincidence probability, Rényi-$2$ coincidence entropy, conditional coincidence entropy, coincidence mutual and interaction information, and near-coincidence entropy theory on `PMF`.
