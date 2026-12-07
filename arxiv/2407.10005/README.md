# Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and Beyond

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, and
corollaries of `arXiv:2407.10005v1`.

## Formalization Notes

The notes below record three algebraic discrepancies encountered while formalizing the compiled
source of Yingcong Li, Ankit Singh Rawat, and Samet Oymak, *"Fine-grained Analysis of In-context
Linear Estimation: Data, Architecture, and Beyond"* (`arXiv:2407.10005v1`,
https://arxiv.org/abs/2407.10005). For each item, the Lean 4 development proves both the repaired
identity or bound and a concrete counterexample on genuine Gaussian linear-model carriers
satisfying all standing hypotheses.

---

### 1. Fourth Standard-Gaussian Cross-Moment (Appendix B.1, `app/proof_moment.tex`)

- **Source location**: Appendix B.1 (`app/proof_moment.tex`, lines 32–43, fourth cross-moment
  identity).
- **Source statement**: For independent $u, v \sim \mathcal{N}(0, I_d)$, $W \in \mathbb{R}^{d \times d}$,
  and $\Lambda_W = W \odot I_d$, the displayed fourth cross-moment identity states
  $$\mathbb{E}\!\left[(u^\top W v v^\top u)^2\right]
    = 3\,\mathrm{tr}(\Lambda_W^2) + (d + 4)\,\mathrm{tr}(W W^\top) + \mathrm{tr}(W^2).$$
- **Analysis**: In expanding
  $\left(\sum_{i' \ne i,\, j' \ne j} W_{ij} W_{i'j'} u_i u_{i'} v_j v_{j'}\right)
   \left(\sum_{k \ne \ell} u_k u_\ell v_k v_\ell\right)$ between lines 36 and 37, each ordered
  pair $(i, i')$ with $i \ne i'$ admits two index pairings $(k, \ell) \in \{(i, i'), (i', i)\}$ on
  both the diagonal-entry product $(j, j') = (i, i')$ (contributing $2 \sum_{i \ne i'} W_{ii} W_{i'i'}$)
  and the transposed off-diagonal product $(j, j') = (i', i)$ (contributing
  $2 \sum_{i \ne i'} W_{ii'} W_{i'i}$). Line 37 retains $\sum_{i \ne j} W_{ij} W_{ji}$ without the
  factor of $2$ and omits $2 \sum_{i \ne j} W_{ii} W_{jj}$. Restoring
  $2 \sum_{i \ne j} W_{ii} W_{jj} + \sum_{i \ne j} W_{ij} W_{ji}$ yields the exact identity
  $$\mathbb{E}\!\left[(u^\top W v v^\top u)^2\right]
    = 2\,\mathrm{tr}(W)^2 + (d + 4)\,\mathrm{tr}(W W^\top) + 2\,\mathrm{tr}(W^2).$$
  The two expressions agree when $d = 1$ (both equal $9 W_{00}^2$).
- **Lean 4 counterexample & repair** (`Papers/arxiv_2407_10005/GaussianMoments.lean`):
  - Exact identity: `Papers.arxiv_2407_10005.integral_cross_moment_four_stdGaussian` (and
    `integral_cross_moment_four_eq_traceN1_add_traceN2`).
  - Agreement at $d = 1$: `Papers.arxiv_2407_10005.integral_cross_moment_four_eq_paper_fin1`.
  - Counterexample at $d = 2, W = I_2$: for $u, v \sim \mathcal{N}(0, I_2)$ independent,
    $(u^\top I_2 v v^\top u)^2 = (u^\top v)^4$, whose expectation is
    $\mathbb{E}[(u_1 v_1 + u_2 v_2)^4] = 9 + 6 + 9 = 24$, whereas
    `paperCrossMomentFour (1 : Matrix (Fin 2) (Fin 2) ℝ)` evaluates to
    $3 \cdot 2 + 6 \cdot 2 + 2 = 20 \ne 24$
    (`Papers.arxiv_2407_10005.integral_cross_moment_four_ne_paper_fin2`).

---

### 2. Task-Feature Alignment Exact Coefficient $\Delta_4$ in Theorem 5 (Appendix B.4, `app/proof_feature.tex`)

- **Source location**: Appendix B.4 (`app/proof_feature.tex`, Theorem 5, exact optimal weight and
  risk formula, lines 27–45, and proof lines 134, 161, 179–200).
- **Source statement**: Theorem 5 expresses the exact optimal preconditioner $W_\star = c I_d$ and
  minimum risk $\mathcal{L}_\star$ for the task-feature alignment model using
  $$\Delta_4 = (d + 2)(3n + d + 3) + (d + 8).$$
- **Analysis**: Two intermediate steps in Appendix B.4 affect the $\alpha^2$ denominator term:
  1. In term $(b)$ (`app/proof_feature.tex`, lines 132–135, 140, and 161), line 140 derives
     $\mathbb{E}[(\sum_{i=1}^n g^\top W g_i g_i^\top \beta)^2] = n(n + d + 1) N_2$, which is copied
     with a sign slip as $n(d + n - 1)$ in lines 134 and 161 for $B_3$ (while line 199 uses the
     intended $+1$ in the $\alpha^0$ term $n(d + n + 1)$).
  2. Term $(a)$ (`app/proof_feature.tex`, lines 113–123) invokes $N_4$ from the fourth cross-moment
     identity in Appendix B.1. Replacing $\nabla N_4^{\mathrm{paper}}(c I_d) = 2c(d + 8) I_d$
     (lines 179–181) by the exact gradient $\nabla N_4(c I_d) = 6c(d + 2) I_d$ from Item 1 above
     and combining $(d + 2)(n - 1) + (d + 2)(2n + d + 3) + 3(d + 2)$ (noting also a $+1$ arithmetic
     slip in combining $(n - 1) + (2n + d + 3)$ at line 199) gives the exact coefficient
     $$\Delta_4 = (d + 2)(3n + d + 5).$$
  Note that both $(d + 2)(3n + d + 5)$ and $(d + 2)(3n + d + 3) + (d + 8)$ share the same
  high-dimensional leading behavior $d(3n + d) + O(n + d)$, so the asymptotic approximation of
  Theorem 3 (Section 3.1, `sec/main.tex`, lines 84–92; corresponding to the asymptotic part of
  Theorem 5 in Appendix B.4, `app/proof_feature.tex`) is unaffected.
- **Lean 4 counterexample & repair** (`Papers/arxiv_2407_10005/TaskFeatureLinearTerms.lean`,
  `TaskFeatureRisk.lean`, `TaskFeatureOpt.lean`, `TaskFeatureAsymptotic.lean`):
  - Repaired exact risk and optimizer (Theorem 5): `Papers.arxiv_2407_10005.pgdRisk_tfa_eq`,
    `Papers.arxiv_2407_10005.thm_feature_exact`, and
    `Papers.arxiv_2407_10005.thm_feature_exact_unique` (with `tfaB3True` and `tfaDelta4True`).
  - Asymptotic Theorem 3 (Section 3.1): `Papers.arxiv_2407_10005.thm_feature_asymptotic` and
    `Papers.arxiv_2407_10005.thm_feature_asymptotic_proportional`.
  - Counterexample at $d = 2, n = 1, \alpha = 1, \gamma = 1, \sigma = 0$: on the canonical TFA
    Gaussian distribution, the unique global minimizer of population risk is
    $W_\star = \frac{33}{404} I_2$ attaining minimum risk $\frac{931}{202}$ (`tfaDelta4True 1 2 = 40`),
    whereas the literal formula gives $\Delta_4^{\mathrm{paper}} = 42$ and weight
    $c_{\mathrm{paper}} = \frac{33}{406} \ne \frac{33}{404}$ with strictly larger population risk
    (`Papers.arxiv_2407_10005.tfa_paper_counterexample_fin2`).

---

### 3. LoRA Distribution-Shift Risk Bound (Section 3.2, `sec/main.tex`)

- **Source location**: Section 3.2 (`sec/main.tex`, lines 131–140, LoRA risk upper bound).
- **Source statement**: For independent noiseless ($\sigma = 0$) Gaussian linear data shifting from
  covariance $\Sigma$ (eigenvalues $(\lambda_i)_{i=1}^d$) to $\Sigma^{\mathrm{new}}$ (eigenvalues
  $(\lambda_i^{\mathrm{new}})_{i=1}^d$) with $\mathrm{tr}(\Sigma) = \mathrm{tr}(\Sigma^{\mathrm{new}}) = M$,
  and fixed pretrained weight $W$ jointly diagonalizable with $\Sigma$ and $\Sigma^{\mathrm{new}}$,
  the displayed LoRA bound states
  $$\min_{\mathrm{rank}(W_{\mathrm{lora}}) \le r} \tilde{\mathcal{L}}(W_{\mathrm{lora}})
    \le \min_{|\mathcal{I}| \le r,\, \mathcal{I} \subset [d]}
    \left(\sum_{i \notin \mathcal{I}} \frac{\lambda_i + M}{n + 1 + M / \lambda_i}
      + \sum_{i \in \mathcal{I}} \frac{\lambda_i^{\mathrm{new}} + M}{n + 1 + M / \lambda_i^{\mathrm{new}}}\right).$$
- **Analysis**: On coordinates $i \notin \mathcal{I}$ not updated by a diagonal rank-$\le r$
  adaptation $W_{\mathrm{lora}}$ from the old optimal weight
  $\bar{w}_i = \frac{\lambda_i}{(n + 1)\lambda_i + M}$, the shifted population loss
  $\tilde{\mathcal{L}}(W_{\mathrm{lora}}) = \mathcal{L}^{\mathrm{new}}(W + W_{\mathrm{lora}})$
  evaluates the **new-distribution** coordinate quadratic risk at the retained old weight $\bar{w}_i$:
  $$\lambda_i^{\mathrm{new}} - 2n \lambda_i^{\mathrm{new}} \bar{w}_i
    + n\big((n + 1)\lambda_i^{\mathrm{new}} + M\big)\bar{w}_i^2,$$
  rather than the old-distribution optimal risk $\frac{\lambda_i + M}{n + 1 + M / \lambda_i}$
  (the two expressions coincide whenever $\lambda_i^{\mathrm{new}} = \lambda_i$ for $i \notin \mathcal{I}$).
  Using the old-distribution summand for $i \notin \mathcal{I}$ can make the printed right-hand side
  strictly smaller than the unconstrained global minimum risk over all $d \times d$ matrices on the
  new distribution.
- **Lean 4 counterexample & repair** (`Papers/arxiv_2407_10005/LoraAdaptation.lean`):
  - Counterexample at $d = 2, n = 1, r = 1$: let $\Sigma_x = I_2$, $\Sigma_\beta = I_2$
    ($\lambda = (1, 1)$), $\Sigma_\beta^{\mathrm{new}} = \mathrm{diag}(4/3, 2/3)$
    ($\lambda^{\mathrm{new}} = (4/3, 2/3)$), $\sigma = 0$, and $M = \mathrm{tr}(\Sigma) =
    \mathrm{tr}(\Sigma^{\mathrm{new}}) = 2$, with pretrained optimal weight
    $W_{\mathrm{old}}^\star = \frac{1}{4} I_2$ (explicitly verified to globally minimize
    `pgdRisk` on $P_{\mathrm{old}}$). Over **all** $2 \times 2$ matrices, the global
    minimum shifted risk on the new distribution is
    $\frac{4/3 + 2}{2 + 2 / (4/3)} + \frac{2/3 + 2}{2 + 2 / (2/3)}
    = \frac{20}{21} + \frac{8}{15} = \frac{52}{35}$, and the exact rank-$\le 1$ LoRA minimum at
    $W_{\mathrm{old}}^\star = \frac{1}{4} I_2$ is $\frac{179}{120} \ge \frac{52}{35}$, whereas
    evaluating the printed LoRA bound at $\mathcal{I} = \{1\}$ (the coordinate with
    $\lambda_2^{\mathrm{new}} = 2/3$) gives
    $\frac{1 + 2}{2 + 2} + \frac{2/3 + 2}{2 + 3} = \frac{3}{4} + \frac{8}{15} = \frac{77}{60} < \frac{52}{35}$
    (`Papers.arxiv_2407_10005.lora_paper_formula_counterexample_fin2`).
  - Amended bounds and exact diagonal optimum:
    `Papers.arxiv_2407_10005.lora_general_upper_bound`,
    `Papers.arxiv_2407_10005.lora_repaired_formula_upper_bound`,
    `Papers.arxiv_2407_10005.lora_repaired_formula_of_mem_orthogonalGroup`,
    `Papers.arxiv_2407_10005.lora_jointly_diag_min_eq`, and agreement on unchanged coordinates
    `Papers.arxiv_2407_10005.loraRepairedSubsetBound_eq_paper_of_unchanged`.

## Source & Attribution

- **Title**: *Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and Beyond*
- **Author(s)**: Yingcong Li, Ankit Singh Rawat, Samet Oymak
- **Copyright**: Copyright © 2024 Yingcong Li, Ankit Singh Rawat, Samet Oymak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10005 (`arXiv:2407.10005v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers all compiled mathematical definitions, assumptions, lemmas,
  propositions, theorems, and corollaries of `arXiv:2407.10005v1` across Sections 2 and 3 and
  Appendices A, B, and C:
  - Prompt representations, causal convolutions, single-layer linear attention, single-layer H3
    state-space models (SSM), one-step preconditioned gradient descent (PGD), and sample-weighted
    PGD (WPGD) (Section 2, Appendix A).
  - Assumptions 1 and 2, demonstration exchangeability (from permutation invariance or
    conditionally i.i.d. demonstrations given $(x, \beta)$ via
    `hasExchangeableDemos_of_condIndep*`), Lemmas 4 and 5 (Appendix A), Proposition 1 (equivalence
    of optimal risks across PGD, WPGD, linear attention, and H3 SSM, including all-ones filter
    optimality and conditional-i.i.d. formulations `optSsmRisk_allOnesFilter_eq_optSsmRisk` and
    `optRisk_equivalence_of_condIndep*`), and Lemmas 1 and 2 (Section 2: strong convexity, unique
    optimal parameter, and almost-sure predictor equivalence).
  - Multivariate Gaussian fourth, sixth, and eighth moments and sample-covariance fourth-moment
    identity (Appendix B.1 and B.2).
  - Independent Gaussian linear data: closed-form risk, Theorem 1 (exact optimal preconditioner and
    minimum risk, including the inverse-covariance trace form `independent_optimal_pgd_inv_trace`),
    and Corollary 1 (noiseless i.i.d. specialization) (Section 3.1, Appendix B.2).
  - Retrieval-augmented generation (RAG) correlated Gaussian designs: exact optimal risk and weight
    (Theorem 4, Appendix B.3), the $\alpha = 1$ exact closed form and normalized risk limit
    (`ragOptRisk_one_zero`, `thm_rag_alpha_one`), and high-dimensional scaling asymptotics under
    $\alpha = O(1/\sqrt{d})$ and proportional $n = O(d)$ scaling (Theorem 2, Section 3.1:
    `thm_rag_asymptotic`, `thm_rag_asymptotic_proportional`).
  - Task-feature alignment (TFA) correlated Gaussian designs: exact optimal risk and weight with
    repaired coefficient $\Delta_4 = (d + 2)(3n + d + 5)$ (Theorem 5, Appendix B.4) and
    high-dimensional scaling asymptotics under $\alpha = O(1/\sqrt{d})$ and proportional $n = O(d)$
    scaling (Theorem 3, Section 3.1: `thm_feature_asymptotic`,
    `thm_feature_asymptotic_proportional`).
  - Low-rank attention parameterization, Cauchy eigenvalue-interlacing proof of the rank-$r$
    symmetric spectral risk formula (Lemma 3, Section 3.2), noiseless full-rank spectral risk, and
    LoRA distribution-shift adaptation bounds (Section 3.2, Appendix C).
- **Empirical boundary & formalization notes**: Section 4 (`sec/exp.tex` and empirical plot figures)
  presents numerical SGD/Adam training curves illustrating the analytical formulas proved in
  Sections 2–3 and contains no additional mathematical claims. Note that in Theorems 2 and 3
  (Section 3.1; and the corresponding asymptotic parts of Theorems 4 and 5 in Appendices B.3–B.4),
  the normalized risk residual `(optPgdRisk - approxRisk) / d → 0` requires only `d → ∞`, `n ≥ 1`,
  and `α = O(1 / √d)`, whereas the multiplicative ratio limit `optPgdRisk / approxRisk → 1` requires
  the upper sample-to-dimension proportionality condition `n k ≤ C * d k` (verified in
  `thm_rag_asymptotic_proportional` and `thm_feature_asymptotic_proportional`; without `n = O(d)`
  and with `σ = 0`, `approxRisk` can drop to `Θ(1)` while the `O(1)` approximation error remains
  non-negligible). Three algebraic statement discrepancies in `arXiv:2407.10005v1` (Appendix B.1
  fourth cross-moment identity, Appendix B.4 Theorem 5 coefficient $\Delta_4$, and Section 3.2 LoRA
  risk upper bound) are documented with concrete Gaussian counterexamples and repaired theorems in
  `## Formalization Notes`.

## Module Map

All declarations reside in `namespace Papers.arxiv_2407_10005` under
`Papers/arxiv_2407_10005/`:

| Module | Contents |
|:--- |:--- |
| `Setup.lean` | Prompt matrices $Z, Z_0$, causal convolutions, SSM filters, linear attention, H3 SSM, PGD/WPGD predictors, and exact embeddings (`sec/setup.tex`, `app/simplified.tex`) |
| `DataAssumptions.lean` | Population risks, Assumptions 1 and 2 (`HasZeroOddDataMoments`, `HasIndependentZeroOddNoise`), exchangeability (`HasExchangeableDemos`, `hasExchangeableDemos_of_condIndep*`), and Gaussian moment transfer |
| `PolynomialMoments.lean` | Monomial-polynomial integrability and odd-degree orthogonality for risk decompositions |
| `ModelEquivalence.lean` | Lemma 4 (`optAttRisk_eq_optPgdRisk`), Lemma 5 (`optSsmRisk_eq_optWpgdRisk`, `optWpgdRisk_eq_optPgdRisk`), and Proposition 1 (`optRisk_equivalence`, `optSsmRisk_allOnesFilter_eq_optSsmRisk`, `optRisk_equivalence_of_condIndep*`) |
| `RiskConvexity.lean` | Quadratic-linear-constant PGD risk decomposition and Lemma 1 (`pgdRisk_strongConvexOn_iff`, `optAttPred_ae_eq_optPgdPred`) |
| `GramSpectralBounds.lean` | Row-centered Gram matrices and trace/Frobenius spectral lower bounds |
| `DecompStrongConvexity.lean` | Lemma 2 (`pgdRisk_strongConvexOn_of_noise_decomp`, `pgdRisk_strongConvexOn_of_signal_decomp`, `pgdRisk_strongConvexOn_of_decomp`) |
| `GaussianMoments.lean` | Univariate $2n$-th Gaussian moments, multivariate 4th/6th/8th moments, repaired 4th cross-moment (`integral_cross_moment_four_stdGaussian`) with $d=2$ counterexample, and $\mathbb{E}[X^\top X \Sigma X^\top X]$ |
| `IndependentDataLaw.lean` | Canonical independent Gaussian law (`IsIndependentLinearData`) and verification of Assumptions 1–2, exchangeability, Proposition 1, and Lemmas 1–2 |
| `IndependentDataRisk.lean` | Closed-form population PGD risk (`pgdRisk_independent_expanded`, `pgdRisk_independent_eq`) |
| `IndependentData.lean` | Theorem 1 (`independent_optimal_pgd`, `s_mul_wBarOpt_eq_inv`, `independent_optimal_pgd_inv_trace`, `independent_optimal_unique`), Corollary 1 (`iid_optimal_pgd`, `iid_optimal_unique`), and $d=2, n=2$ witness |
| `RagModel.lean` | Retrieval-augmented Gaussian law (`IsRagLinearData`), unit-variance marginal, and Assumptions 1–2 |
| `RagRisk.lean` | Exact closed-form RAG population risk (`pgdRisk_rag_eq`) |
| `RagOpt.lean` | Theorem 4 (`thm_rag_exact`, `thm_rag_exact_unique`), non-asymptotic bounds, Theorem 2 (`thm_rag_asymptotic`, `thm_rag_asymptotic_proportional`), $\alpha = 1$ specialization (`ragOptRisk_one_zero`, `thm_rag_alpha_one`), and $d=2, n=2$ witness |
| `TaskFeatureModel.lean` | Task-feature alignment Gaussian law (`IsTfaLinearData`), scaled risk equivalence, and Assumptions 1–2 |
| `TaskFeatureLinearTerms.lean` | TFA constant and linear risk terms and coefficients $B_1$–$B_5$ (`tfaB3True`, `tfaB3Paper`) |
| `TaskFeatureSignalQuad.lean` | TFA signal fourth-moment expectation (`integral_tfa_signal_quad`) |
| `TaskFeatureRisk.lean` | Exact closed-form TFA population risk (`pgdRisk_tfa_eq`, `tfaScaledRisk_tfa_eq`) |
| `TaskFeatureOpt.lean` | Amended Theorem 5 (`thm_feature_exact`, `thm_feature_exact_unique`) and $d=2, n=1$ counterexample (`tfa_paper_counterexample_fin2`) |
| `TaskFeatureAsymptotic.lean` | Non-asymptotic TFA approximation bounds, Theorem 3 (`thm_feature_asymptotic`, `thm_feature_asymptotic_proportional`), and $d=2, n=2$ witness |
| `LowRankAttention.lean` | Low-rank attention equivalence, fixed-subspace optimizer, Lemma 3 (`low_rank_attn_psd`, `low_rank_attn`), noiseless spectral risk, and $d=2$ witness |
| `LoraAdaptation.lean` | LoRA distribution-shift adaptation, repaired subset upper bound (`lora_repaired_formula_upper_bound`), jointly diagonalizable optimum (`lora_jointly_diag_min_eq`), and $d=2$ counterexample (`lora_paper_formula_counterexample_fin2`) |
