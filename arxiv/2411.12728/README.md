# Information Theory of Meaningful Communication (`arXiv:2411.12728v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Information Theory of Meaningful Communication*
- **Author(s)**: Doron Sivan, Misha Tsodyks
- **Copyright**: Copyright © 2024 Doron Sivan, Misha Tsodyks (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.12728 (`arXiv:2411.12728v1`); DOI: https://doi.org/10.1073/pnas.2502353122; arXiv cs.CL / cs.IT / math.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical framework and quantitative properties of `arXiv:2411.12728v1` in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s:

- **Formalized under standard Lean axioms**:
  - **Autoregressive Narrative & Clause Information (`NarrativeModel.lean`)**: Finite clause sequences $N = (C_1, \dots, C_L)$, strict prefixes $c_{<i}$, narrative character lengths, base-$b$ surprisal $-\log_b P(\cdot)$ (with base-$2$ bit specialization and natural-log bridge to `InformationTheory.surprisal`), inductive construction of the joint autoregressive narrative probability mass function `autoregressiveNarrativePMF` from conditional next-clause distributions $P(C_i \mid c_{<i})$, exact pointwise chain-rule factorization $I_N = -\log_b P(N \mid c) = \sum_{i=1}^L I_i$, finite-alphabet conditional Shannon entropy chain rule, cumulative information curves, and clause/character information rates (Section 2, Eqs. 1–3, and Figure 1A).
  - **Single-Meaning Approximation & Semantic/Wording Decomposition (`SemanticDecomposition.lean`)**: Deterministic single-meaning transition kernel $P(M' \mid C', c_{<i}) = \delta_{M', \mu(C')}$, induced conditional meaning distribution $P(M_i \mid c_{<i}) = \sum_{C'_i : \mu(C'_i) = M_i} P(C'_i \mid c_{<i})$, fiber-conditioned wording distribution $P(C_i \mid M_i, c_{<i})$ via `PMF.fiberCond`, clause probability factorization $P(C_i \mid c_{<i}) = P(M_i \mid c_{<i}) P(C_i \mid M_i, c_{<i})$, unique-wording reduction $P(C_i \mid c_{<i}) = P(M_i \mid c_{<i})$ versus strict wording information under synonymy, additive semantic and wording information decomposition $I_{M,i} = -\log_b P(M_i \mid c_{<i}) = I_i - I_{W,i}$, non-negativity and rigidity characterizations, cumulative semantic/wording curves, Shannon grouping identity, and data-processing inequality with support-injectivity equality characterization (Section 2, Eqs. 4–6, and Figure 1A).
  - **Token-Level Autoregressive Factorization & Prompt Estimators (`TokenEstimation.lean`)**: Autoregressive token sequence distributions starting from begin-of-sequence token $x_0$, token-level surprisal $I_{x,j} = -\log_b P(x_j \mid x_{<j})$, token-span probabilities and token-to-clause additivity across disjoint clause spans, paraphrase-prompted wording information estimator $\hat{I}_{W,i}$ and empirical semantic information estimator $\hat{I}_{M,i} = I_i - \hat{I}_{W,i}$, exact log-ratio sign characterization showing $\hat{I}_{M,i} < 0 \iff P^{\mathrm{prompt}}(C_i \mid N', c_{<i}) < P(C_i \mid c_{<i})$ (explaining negative empirical estimates in contrast to non-negative exact $I_{M,i}$), expected fixed-prompt negative KL divergence identity versus non-negative meaning-fiber conditioning, and an explicit 2-token negative-estimate witness (Appendix B.1 & B.3 and Figure 2).
  - **Context Conditioning, Semantic Consistency & Predictability (`ConsistencyAndContext.lean`)**: Initial guiding-context mutual-information reduction $H(M_1 \mid Q) = H(M_1) - I(M_1; Q) \le H(M_1)$ with independence characterization, complete versus partial rephrasing conditional-mutual-information reduction $H(C_i \mid N'_{\le i}, N'_{>i}, c_{<i}) \le H(C_i \mid N'_{\le i}, c_{<i})$, invariance of meaning distributions and clause informations under meaning-preserving clause bijections, same-model rephrasing deviation identities and cross-model triangle bounds, pairwise-disjoint 15-bin semantic information partition of $(-\infty, 200)$, nested predictable-clause filter cardinality chain, a non-degenerate 2-clause dialect narrative witness, and exact token-sum verifications for the Boy Scout narrative examples (Section 3, Table 1, Figures 1–6, and Appendices C–G).
- **Empirical boundary**: Empirical LLM forward-pass evaluations (Llama-3.1-70B-Instruct, Llama-3.1-8B-Instruct, Llama-3.1-8B, Mistral-Nemo-12B, and GPT-4/4o on the 20 Labov narratives) and online human prediction experiments (13 participants via Prolific) are empirical studies rather than deductive theorem claims.

## Module Mapping

| Source Section (`info_narrative.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 2 (`\label{sec:headings}`, Eqs. `\label{info_nar}`) & Figure 1A | Clause sequences, base-$b$ surprisal, inductive `autoregressiveNarrativePMF`, narrative/clause chain rules, cumulative information & rates | [`NarrativeModel.lean`](Papers/arxiv_2411_12728/NarrativeModel.lean) |
| Section 2 (`\label{sec:headings}`, Eqs. `\label{eq:m_cond_sum}`) & Figure 1A | Single-meaning approximation, `meaningPMF`, `wordingPMF` / `wordingProb`, `semanticInfo = I - wordingInfo`, rigidity, cumulative curves & Shannon grouping | [`SemanticDecomposition.lean`](Papers/arxiv_2411_12728/SemanticDecomposition.lean) |
| Appendix B & Figure 2 | Autoregressive token chains, clause token spans, prompt-conditioned estimators $\hat{I}_{W,i}$, $\hat{I}_{M,i}$, negativity criterion & KL contrast | [`TokenEstimation.lean`](Papers/arxiv_2411_12728/TokenEstimation.lean) |
| Section 3, Table 1, Figures 1–6 & Appendices C–G | Initial-context & complete-rephrasing entropy bounds, rephrasing invariance, cross-model deviation bounds, 15-bin partition, filter hierarchy & witnesses | [`ConsistencyAndContext.lean`](Papers/arxiv_2411_12728/ConsistencyAndContext.lean) |
| Umbrella re-export | Re-exports all four modules under `namespace Papers.arxiv_2411_12728` | [`Papers/arxiv_2411_12728.lean`](Papers/arxiv_2411_12728/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2411_12728'
lake exe module-system 'Papers.arxiv_2411_12728'
```
