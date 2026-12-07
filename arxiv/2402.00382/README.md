# On the Design-Dependent Suboptimality of the Lasso

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Reese Pathak and Cong Ma, *On the design-dependent suboptimality of the Lasso* (`arXiv:2402.00382v1`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib`, `TauCeti`, and `PaperLib`.

## Source & Attribution

- **Title**: *On the design-dependent suboptimality of the Lasso*
- **Author(s)**: Reese Pathak, Cong Ma
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: [https://arxiv.org/abs/2402.00382](https://arxiv.org/abs/2402.00382) (`arXiv:2402.00382v1`; `arXiv math.ST`, 2024-02-01)
- **Source Paper License**: [CC0 1.0 Universal (CC0 1.0) Public Domain Dedication](https://creativecommons.org/publicdomain/zero/1.0/) ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the compiled source `lasso_suboptimality.tex`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, propositions, theorems, lemmas, and corollaries in the compiled manuscript `lasso_suboptimality.tex` (Sections 1–3 and Appendix A), including:
  - Fixed-design Gaussian linear regression $\mathsf{N}(X \theta^\star, \sigma^2 I_n)$, the minimum-singular-value design class $\mathcal{X}_{n, d}(B)$, the diagonal inverse-Gram class $\mathcal{X}^{\mathsf{diag}}_{n, d}(B)$, and the covariate-shift second-moment lower bound.
  - Ordinary least squares (OLS), soft-thresholded OLS (STOLS), the $\ell_1$-penalized Lasso with unique global minimizer and instance-optimal oracle risk $\inf_{\lambda > 0} \|\hat{\theta}_\lambda(X, y) - \theta^\star\|_2^2$, and the $\ell_1$-norm-constrained Lasso with exact pointwise oracle risk equivalence.
  - Decision-theoretic equivalence between fixed-design linear regression over $\mathcal{X}_{n, d}(B)$ and the $d$-dimensional Gaussian sequence model at noise level $\sqrt{\sigma^2 B / n}$ for arbitrary convex losses, yielding non-asymptotic minimax $\ell_2^2$ rates over weak-sparsity ($p \in (0, 1]$) and hard-sparsity ($p = 0$) $\ell_p$ balls (with repaired $d \le n$ condition in Proposition 1; see [Formalization Notes](#formalization-notes)).
  - Non-asymptotic STOLS upper bounds matching the minimax rates up to constants over $\mathcal{X}_{n, d}(B)$ and $\mathcal{X}^{\mathsf{diag}}_{n, d}(B)$, plus repaired sample-normalized design-adaptive STOLS (see [Formalization Notes](#formalization-notes)).
  - Non-asymptotic lower bounds for the penalized, data-dependent, randomized, and norm-constrained Lasso on the condition-$\alpha$ block-diagonal design $X_\alpha$, condition-maximized worst-case lower bounds (see [Formalization Notes](#formalization-notes)), and explicit polynomial minimax suboptimality separation at $d = n, B = \sqrt{n}$.
- **Not formalized**: Appendix B and Figure 1, which describe numerical simulation experiments and plots.

## Section-to-Module Mapping

All project declarations live in `namespace Papers.arxiv_2402_00382`.

| Source section / results | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section 1 (Eqs. (1)–(3)), Section 1.1 (Eq. (5)), Section 1.3 (Eq. (6)), Section 1.4 (Eq. (8)), Section 3.1 (Eq. (10)) | [`Defs.lean`](Papers/arxiv_2402_00382/Defs.lean) | `designClass`, `diagDesignClass`, `covariate_shift_second_moment_le`, `linearRegMeasure`, `olsEstimate`, `map_olsEstimate_linearRegMeasure`, `stolsEstimate`, `existsUnique_lassoObj_minimizer`, `lassoEstimate`, `oracleLassoSqErr` |
| Section 1.3 (Theorem 2, Eq. (7)), Section 3.2 (Lemma 1, Eq. (11), Lemma 2, Eq. (12)) | [`SoftThresholdOLS.lean`](Papers/arxiv_2402_00382/SoftThresholdOLS.lean) | `stolsRiskBound`, `truncatedQuadSup`, `stols_weak_sparse_risk_le`, `stols_hard_sparse_risk_le`, `adaptiveB`, `mem_designClass_adaptiveB`, `adaptive_stols_unnormalized_hatB_counterexample`, `adaptive_stols_hard_sparse_risk_le`, `adaptive_stols_weak_sparse_risk_le` |
| Section 1 (Eq. (4)), Section 1.2 (Theorem 1), Section 1.3 ($\mathcal{X}^{\mathsf{diag}}$ rate), Section 3.1 (Eqs. (9a)–(9b), Proposition 1), Appendix A (Propositions 2–3) | [`MinimaxRate.lean`](Papers/arxiv_2402_00382/MinimaxRate.lean) | `seqMinimaxRisk`, `regMinimaxRisk`, `reductionEstimator`, `regMinimaxRisk_eq_seqMinimaxRisk`, `regMinimaxRisk_ne_seqMinimaxRisk_of_lt`, `sparseRegMinimaxRiskReal_weak_sparse_bounds`, `sparseRegMinimaxRiskReal_hard_sparse_bounds`, `exists_universal_constants_sparseRegMinimaxRiskReal`, `diagSparseRegMinimaxRiskReal_weak_sparse_bounds`, `diagSparseRegMinimaxRiskReal_hard_sparse_bounds` |
| Section 2 (block design $X_\alpha$), Section 3.3 (Eq. (14), Lemmas 4–6, binomial & Gaussian tail bounds) | [`LassoLowerBounds.lean`](Papers/arxiv_2402_00382/LassoLowerBounds.lean) | `lassoLowerDesign`, `lassoLowerDesign_mem_designClass`, `lassoLowerParam`, `lassoTermOne`, `lassoTermTwo`, `lassoTailProb_mem_Icc`, `hasLaw_lassoAuxZ`, `hasLaw_lassoAuxW`, `lasso_lower_constant_ge` |
| Section 1.4 (Corollary 1), Section 2 (Theorem 3, condition-maximized displays), Section 3.3 (Eq. (13), Lemma 3, Eq. (14), Lemmas 4–5, Eqs. (15)–(17)) | [`LassoSuboptimality.lean`](Papers/arxiv_2402_00382/LassoSuboptimality.lean) | `lassoEstimate_lassoLowerDesign_apply`, `min_lassoTermOne_lassoTermTwo_le_oracleLassoSqErr`, `lassoAuxZ_mul_le_lassoTermOne`, `sum_lassoAuxW_le_lassoTermTwo`, `exists_mem_lpQuasiBall_lasso_suboptimal_weak_sparse`, `exists_mem_lpQuasiBall_zero_lasso_suboptimal_hard_sparse`, `sSup_oracleLassoSqErr_weak_sparse_ge`, `sSup_oracleLassoSqErr_hard_sparse_ge`, `lasso_suboptimal_example_weak_sparse`, `lasso_suboptimal_example_hard_sparse` |
| Abstract & Section 1.4 (Corollary 1 minimax rate display, randomized penalty rules, $\ell_1$-norm-constrained Lasso duality) | [`ConstrainedLasso.lean`](Papers/arxiv_2402_00382/ConstrainedLasso.lean) | `sparseRegMinimaxRiskReal_example_weak_sparse_le`, `sparseRegMinimaxRiskReal_example_hard_sparse_le`, `polynomial_gap_lasso_suboptimal_example_weak_sparse`, `polynomial_gap_lasso_suboptimal_example_hard_sparse`, `integral_oracleLassoSqErr_le_randomizedDataDependent`, `constrainedLassoEstimate`, `oracleLassoSqErr_le_constrainedLassoEstimate`, `oracleConstrainedLassoSqErr_eq_oracleLassoSqErr`, `sSup_oracleConstrainedLassoSqErr_eq` |

## Verification

- Built and verified via `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2402_00382'`, and `lake exe axioms --module 'Papers.arxiv_2402_00382'`.

## Formalization Notes

All entries below concern the compiled manuscript `lasso_suboptimality.tex` (`arXiv:2402.00382v1`, Reese Pathak and Cong Ma, *On the design-dependent suboptimality of the Lasso*).

### 1. Missing $1 / n$ sample normalization in adaptive $\hat{B}$

- **Compiled source location**: Section 1.3, Eq. (7) (lines 316–328).
- **Statement discrepancy**: Line 316 defines
  $$\hat{B} \triangleq \|(X^{\mathsf{T}} X)^{-1}\|_{\mathrm{op}}$$
  omitting the $1 / n$ empirical-Gram normalization from $\mathcal{X}_{n, d}(B) = \{X \in \mathbb{R}^{n \times d} : \frac{1}{n} X^{\mathsf{T}} X \succeq \frac{1}{B} I_d\}$, while lines 324 and 327 divide $\hat{B}$ by $n$ in both $\hat{\eta} = \sqrt{2 \frac{\sigma^2 \hat{B}}{n} \log(\frac{e d}{s})}$ and the risk bound $6 \frac{\sigma^2 \hat{B}}{n} s \log(\frac{e d}{s})$.
- **Counterexample**: At $n = 100$, $d = 1$, $s = 1$, $\sigma = 1$, $B = 100$, the design $X = e_1 e_1^{\mathsf{T}} \in \mathbb{R}^{100 \times 1}$ satisfies $X \in \mathcal{X}_{100, 1}(100)$ and $(X^{\mathsf{T}} X)^{-1} = I_1$, so $\|(X^{\mathsf{T}} X)^{-1}\|_{\mathrm{op}} = 1$. However, $X \notin \mathcal{X}_{100, 1}(1)$ (since $\frac{1}{100} X^{\mathsf{T}} X = \frac{1}{100} I_1 \not\succeq I_1$), and at $\theta^\star = 2 e_1$ the adaptive STOLS risk satisfies
  $$\mathbb{E}\big[\|\hat{\theta}^{\mathsf{STOLS}}_{\hat{\eta}}(X, y) - \theta^\star\|_2^2\big] > \frac{6}{100} = 6 \frac{\sigma^2 \cdot 1}{100} \cdot 1 \cdot \log(e).$$
  Formalized in [`Papers.arxiv_2402_00382.adaptive_stols_unnormalized_hatB_counterexample`](Papers/arxiv_2402_00382/SoftThresholdOLS.lean#L763-L839).
- **Repaired formalization**: Sample-normalizing the inverse Gram operator norm as $\hat{B}(X) = \|(\frac{1}{n} X^{\mathsf{T}} X)^{-1}\|_{\mathrm{op}} = n \|(X^{\mathsf{T}} X)^{-1}\|_{\mathrm{op}}$ (`Papers.arxiv_2402_00382.adaptiveB`) restores $X \in \mathcal{X}_{n, d}(\hat{B})$ (`Papers.arxiv_2402_00382.mem_designClass_adaptiveB`) and both hard- and weak-sparsity adaptive STOLS risk bounds (`Papers.arxiv_2402_00382.adaptive_stols_hard_sparse_risk_le`, `Papers.arxiv_2402_00382.adaptive_stols_weak_sparse_risk_le`).

### 2. Omitted $d \le n$ condition in Proposition 1

- **Compiled source location**: Section 3.1, Proposition 1 (lines 795–806).
- **Statement discrepancy**: Line 796 states "Fix $n, d \ge 1$ and $\sigma, B > 0$" without assuming $d \le n$, whereas Section 1.2 (line 183) assumes $n \ge d \ge 1$ so that $\mathcal{X}_{n, d}(B)$ is nonempty, and the proof of Proposition 1 (line 837) chooses $X_\star \in \mathbb{R}^{n \times d}$ satisfying $\frac{1}{n} X_\star^{\mathsf{T}} X_\star = \frac{1}{B} I_d$, which requires $\mathrm{rank}(X_\star) = d$ and hence $d \le n$. When $1 \le n < d$ and $B > 0$, the design class $\mathcal{X}_{n, d}(B)$ is empty (`Papers.arxiv_2402_00382.designClass_eq_empty_of_lt`), so the supremum over $X \in \mathcal{X}_{n, d}(B)$ in Eq. (9b) is empty (`⊥` in `EReal`) while the sequence-model minimax risk remains strictly positive.
- **Counterexample**: At $n = 1$, $d = 2$, $\sigma = 1$, $B = 1$, $\Theta = \{\theta \in \mathbb{R}^2 : \|\theta\|_0 \le 1\}$, and $\ell(\theta, u) = \|u - \theta\|_2^2$, each $\ell(\theta, \cdot)$ is convex, yet `regMinimaxRisk Θ ℓ 1 1 1 = ⊥` whereas `seqMinimaxRisk Θ ℓ 1 ≥ 3 / 500 > 0`. Formalized in [`Papers.arxiv_2402_00382.regMinimaxRisk_ne_seqMinimaxRisk_of_lt`](Papers/arxiv_2402_00382/MinimaxRate.lean#L647-L683).
- **Repaired formalization**: Adding the condition $d \le n$ (`Papers.arxiv_2402_00382.regMinimaxRisk_eq_seqMinimaxRisk`) yields the exact equivalence $\mathfrak{M}_{\mathrm{reg}}(\Theta, \ell, \sigma, B, n) = \mathfrak{M}_{\mathrm{seq}}(\Theta, \ell, \sqrt{\sigma^2 B / n})$.

### 3. Moderate-SNR lower bound in the Section 2 condition-maximized weak-sparse display

- **Compiled source location**: Section 2, Proof of Corollary 1 (lines 709–722).
- **Clarified hypothesis**: Maximizing the Theorem 3(a) lower bound over $\alpha \ge 1$ using $\alpha^\star(p) = (\tau_n^2 d^{2 / p})^{p / (4 - p)}$ (with $\tau_n^2 = \frac{\sigma^2 B}{R^2 n}$) yields the unnumbered display
  $$\sup_{X \in \mathcal{X}_{n, d}(B)} \sup_{\|\theta^\star\|_p \le R} \mathbb{E}\Big[\inf_{\lambda > 0} \|\hat{\theta}_\lambda(X, y) - \theta^\star\|_2^2\Big] \gtrsim R^2 \min\!\left\{\left(\frac{\sigma^2 B \sqrt{d}}{R^2 n}\right)^{\frac{4 - 2p}{4 - p}},\, 1\right\}.$$
  Because $X_\alpha \in \mathcal{X}_{n, d}(B)$ requires $\alpha \ge 1$, the choice $\alpha^\star(p) \ge 1$ requires the moderate-SNR lower bound $d^{-2 / p} \le \tau_n^2 = \frac{\sigma^2 B}{R^2 n}$ (matching the lower endpoint of the Theorem 1(a) regime). Without this lower bound, no universal positive constant can satisfy the display uniformly as $\sigma \to 0^+$: for fixed $2 \le d \le n$, $B, R > 0$, and $p \in (0, 1]$, the oracle Lasso risk is bounded above by the OLS risk $\sigma^2 B d / n = O(\sigma^2)$ (`Papers.arxiv_2402_00382.integral_oracleLassoSqErr_le`), whereas the right-hand side scales as $\sigma^{2(4 - 2p)/(4 - p)}$ with strictly smaller exponent $2(4 - 2p)/(4 - p) < 2$.
- **Formalization**: [`Papers.arxiv_2402_00382.sSup_oracleLassoSqErr_weak_sparse_ge`](Papers/arxiv_2402_00382/LassoSuboptimality.lean#L881-L947) makes this lower bound explicit via `hsnr : 1 / (d : ℝ) ^ (2 / p) ≤ σ ^ 2 * B / (R ^ 2 * n)`. Note that Theorem 3(a) (`Papers.arxiv_2402_00382.exists_mem_lpQuasiBall_lasso_suboptimal_weak_sparse`) and Corollary 1(a) (`Papers.arxiv_2402_00382.lasso_suboptimal_example_weak_sparse`, where $d = n$, $B = \sqrt{n}$, $\sigma = R = 1$ automatically satisfy $n^{-2 / p} \le n^{-1 / 2}$ for every $n \ge 1$ and $p \in (0, 1]$) are proved unconditionally.
