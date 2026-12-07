# Optimal Sub-Gaussian Variance Proxy for Truncated Gaussian and Exponential Random Variables (`arXiv:2403.08628v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Mathias Barreto, Olivier Marchal, and Julyan Arbel, *Optimal sub-Gaussian variance proxy for truncated Gaussian and exponential random variables* ([`arXiv:2403.08628v2`](https://arxiv.org/abs/2403.08628v2)).

## Formalization Notes

Source preprint: Mathias Barreto, Olivier Marchal, and Julyan Arbel, *Optimal sub-Gaussian variance proxy for truncated Gaussian and exponential random variables*, [`arXiv:2403.08628v2`](https://arxiv.org/abs/2403.08628v2).

All main theorems of Sections 2 and 3 hold as stated. Below are the two compiled statement discrepancies observed during formalization—each accompanied by a Lean counterexample on canonical distributions/functions satisfying the paper's assumptions and a proved amended statement—together with minor typographical notes on intermediate proof displays.

---

### 1. Root Ordering in Lemma A.1

- **Source location**: Appendix A, Lemma A.1.
- **Note**:
  1. In the second bullet ($0 < \beta \le \sqrt{3}$), the lemma states that the unique positive zero $\alpha_1$ of $F''_{-\beta,\beta}$ satisfies $\alpha_1 > \theta_1$, where $\theta_1$ is the unique positive zero of $F'''_{-\beta,\beta}$. In fact, $F''_{-\beta,\beta}(0) = -\frac{2\beta}{\sqrt{2\pi}} e^{-\beta^2/2} < 0 < F''_{-\beta,\beta}(\theta_1)$, and $F''_{-\beta,\beta}$ is strictly increasing on $[0, \theta_1]$ and strictly decreasing on $(\theta_1, +\infty)$ with limit $0$ at $+\infty$. Consequently $F''_{-\beta,\beta}(\theta) > 0$ for all $\theta \ge \theta_1$, so its unique positive root always satisfies $0 < \alpha_1 < \theta_1$.
  2. In the third bullet ($\beta > \sqrt{3}$), the unique positive root of $F''_{-\beta,\beta}$ is introduced as $\alpha_1$ and then written $\alpha_2 \in (\theta_1, \theta_2)$ at the end of the sentence, a symbol typo for $\alpha_1 \in (\theta_1, \theta_2)$.
- **Lean counterexample**:
  - `Papers.arxiv_2403_08628.lemmaFthird_alpha1_lt_theta1` in [`Papers/arxiv_2403_08628/TruncatedGaussian/Concavity.lean`](Papers/arxiv_2403_08628/TruncatedGaussian/Concavity.lean) proves universally that for every $0 < \beta \le \sqrt{3}$, any positive zeros $\alpha_1$ of `deriv^[2] (gaussF (-β) β)` and $\theta_1$ of `deriv^[3] (gaussF (-β) β)` satisfy $\alpha_1 < \theta_1$.
  - `Papers.arxiv_2403_08628.lemmaFthird_counterexample_one` exhibits the concrete witness $\beta = 1$ (satisfying $0 < 1 \le \sqrt{3}$), proving `∃ α₁ θ₁, 0 < α₁ ∧ 0 < θ₁ ∧ deriv^[2] (gaussF (-1) 1) α₁ = 0 ∧ deriv^[3] (gaussF (-1) 1) θ₁ = 0 ∧ α₁ < θ₁ ∧ ¬ (θ₁ < α₁)`.
- **Lean amended statement**:
  - `Papers.arxiv_2403_08628.lemmaFthird_le_sqrt_three` (for $0 < \beta \le \sqrt{3}$, proving $0 < \alpha_1 < \theta_1$) and `Papers.arxiv_2403_08628.lemmaFthird_gt_sqrt_three` (for $\beta > \sqrt{3}$, proving $\theta_1 < \alpha_1 < \theta_2$) in [`Papers/arxiv_2403_08628/TruncatedGaussian/Concavity.lean`](Papers/arxiv_2403_08628/TruncatedGaussian/Concavity.lean). Note that the strict concavity proof of Lemma 2.4 uses only the sign intervals of $F''_{-\beta,\beta}$ and $F'''_{-\beta,\beta}$, not the reversed inequality, so the downstream theorems of Section 2 are unaffected.

---

### 2. Number of Local Maxima when $\Delta_{\alpha,\beta,s} > 0$ (Lemma 3.3)

- **Source location**: Section 3, Lemma 3.3.
- **Note**: Under the standing assumptions $0 \le \alpha < \beta$ and $s \ge s_{\mathrm{inf}}(\alpha, \beta)$, the second sentence of Lemma 3.3 states unconditionally that if $\Delta_{\alpha,\beta,s} > 0$, then $G_{\alpha,\beta,s}$ has *exactly two* local maxima, one at $\theta = 0$ and another at a nonzero $\theta_c(\alpha,\beta,s)$. In the proof of Lemma 3.3, the authors themselves note that when $\Delta_{\alpha,\beta,s} > 0$, $h''_{\alpha,\beta,s}$ can still have only one simple zero (or $h'_{\alpha,\beta,s}$ two zeros, or $h_{\alpha,\beta,s}$ a single sign change), in which case $G_{\alpha,\beta,s}$ has a *unique* local maximum at $\theta = 0$ and no second local maximum.
- **Lean counterexample**:
  - `Papers.arxiv_2403_08628.counterexample_char1_alpha_beta_s`, `counterexample_char1_h_pos_neg`, `counterexample_char1_h_neg_pos`, and `counterexample_char1_unique_localMax` in [`Papers/arxiv_2403_08628/TruncatedExponential/Main.lean`](Papers/arxiv_2403_08628/TruncatedExponential/Main.lean) prove that for $(\alpha, \beta, s) = (0, 1, 2)$—which satisfies $0 \le \alpha < \beta$, $s_{\mathrm{inf}}(0, 1) < 2$, and $\Delta_{0,1,2} > 0$—the function `expo_h 0 1 2` is strictly positive on $(-\infty, 0)$ and strictly negative on $(0, +\infty) \setminus \{1\}$, so `expo_G 0 1 2` is strictly increasing on $(-\infty, 0]$ and strictly decreasing on $[0, +\infty)$. Hence `0` is the unique local maximum of `expo_G 0 1 2`, and `¬ ∃ θ_c : ℝ, θ_c ≠ 0 ∧ IsLocalMax (expo_G 0 1 2) θ_c`.
- **Lean amended statement**:
  - `Papers.arxiv_2403_08628.expo_G_char_of_expoDelta_pos` in [`Papers/arxiv_2403_08628/TruncatedExponential/Main.lean`](Papers/arxiv_2403_08628/TruncatedExponential/Main.lean) proves the complete dichotomy: for $\alpha < \beta$, $s > 0$, $s \ge s_{\mathrm{inf}}(\alpha,\beta)$, and $\Delta_{\alpha,\beta,s} > 0$, either $G_{\alpha,\beta,s}(\theta) < 0$ for all $\theta \neq 0$ (so $\theta = 0$ is the unique global maximum), or $G_{\alpha,\beta,s}$ admits a nonzero local maximum $\theta_c$ satisfying $(\forall \theta,\, G_{\alpha,\beta,s}(\theta) \le 0) \iff G_{\alpha,\beta,s}(\theta_c) \le 0$. Combined with `expo_G_le_zero_of_expoDelta_nonpos` (the $\Delta_{\alpha,\beta,s} \le 0$ case), this suffices for all downstream steps of Theorem 3.2 (`optimalVarianceProxy_id_truncatedExpMeasure_one_Ioo`).

---

### Minor Proof-Display Typographical Notes

These displayed expressions appear inside proofs with harmless prefactor or typographical slips that do not affect any theorem statement or sign analysis; the exact Lean identities are verified directly in the formalization:

- **Third derivative prefactor of $h_{\alpha,\beta,s}$** (Section 3, proof of Theorem 3.2): displays $h'''_{\alpha,\beta,s}(\theta) = \frac{e^{-(\theta-1)(\beta-\alpha)}}{\beta-\alpha} P_{\alpha,\beta,s}(\theta)$ in place of $(\beta - \alpha) e^{(\theta-1)(\beta-\alpha)} P_{\alpha,\beta,s}(\theta)$. Both prefactors are strictly positive for $\alpha < \beta$; the exact formula is proved in `expo_h_deriv_three` ([`TruncatedExponential/Basic.lean`](Papers/arxiv_2403_08628/TruncatedExponential/Basic.lean)).
- **Factorization prefactor of $S_\beta$** (Appendix A.3): displays $S_\beta(\theta) = 2\bigl(\frac{2}{\sqrt{2\pi}} e^{-\theta^2/2 - \beta^2/2}\bigr)^5 \tilde{S}_\beta(\theta)$, where the factor inside the fifth power should be $\frac{1}{\sqrt{2\pi}}$ (equivalently, keeping $\frac{2}{\sqrt{2\pi}}$ gives leading constant $\frac{1}{16}$ in place of $2$). Exact identities are proved in `gaussS_eq_tilde` and `gaussS_eq_tilde_two` ([`TruncatedGaussian/ConcavityPos.lean`](Papers/arxiv_2403_08628/TruncatedGaussian/ConcavityPos.lean)).
- **Sign notation in $R_\pm$** (Appendix A.3, proof of Proposition A.4): prints $-\pm$ before the radical in the definition of $R_\pm(s)$, matching $+$ for $R_+$ (`gaussRPlus`) and $-$ for $R_-$ (`gaussRMinus`) as verified in `gaussRPlus_def`, `gaussRMinus_def`, and `gaussR_eq_mul` ([`TruncatedGaussian/ConcavityPos.lean`](Papers/arxiv_2403_08628/TruncatedGaussian/ConcavityPos.lean)).
- **Parabola evaluation at $2\theta_0$** (Section 2, proof of Theorem 2.2): omits the factor $2$ on the linear term $2\theta_0$ when writing $p_{\alpha,\beta;w}(2\theta_0) = 4w\theta_0^2 + c_{\alpha,\beta}\theta_0$ in place of $4w\theta_0^2 + 2c_{\alpha,\beta}\theta_0$; the proof in [`TruncatedGaussian/Main.lean`](Papers/arxiv_2403_08628/TruncatedGaussian/Main.lean) uses the exact evaluation `gaussP α β w (2 * θ₀) = w * (2 * θ₀)^2 + gaussC α β * (2 * θ₀)`.

## Source & Attribution

- **Title**: *Optimal sub-Gaussian variance proxy for truncated Gaussian and exponential random variables*
- **Author(s)**: Mathias Barreto, Olivier Marchal, Julyan Arbel
- **Copyright**: Copyright © 2024 Mathias Barreto, Olivier Marchal, Julyan Arbel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.08628v2 (`arXiv:2403.08628v2`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Results

All formalizable compiled definitions, theorems, lemmas, and propositions from the source preprint (Sections 1–3 and Appendices A–B; Section 4 proposes future research directions in prose) are formalized with zero `sorry`s in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two compiled statement discrepancies identified during formalization—a reversed root-order inequality in Lemma A.1 and an omitted unimodal branch in Lemma 3.3—are documented with Lean counterexamples and amended statements in `## Formalization Notes`.

Summary of the formalized results:

1. **General optimal variance proxy and strict sub-Gaussianity** (`PaperLib/Probability/Moments/OptimalVarianceProxy.lean`): defines `ProbabilityTheory.optimalVarianceProxy` as the infimum of valid sub-Gaussian variance proxies in `ℝ≥0∞`, proves infimum attainment (`hasSubgaussianMGF_sub_integral_iff_optimalVarianceProxy_le`), the variance lower bound (`variance_le_optimalVarianceProxy`), affine and pushforward/`HasLaw` invariance, and `ProbabilityTheory.IsStrictlySubgaussian`.
2. **Truncated Gaussian distributions (Section 2 and Appendix A)**:
   - Standardizes arbitrary non-degenerate normal laws $N(\mu, \sigma^2)$ truncated to $(a, b) \subseteq \overline{\mathbb{R}}$ with $a < b$ to standard normal laws $N(0, 1)$ truncated to $(\alpha, \beta)$ (`optimalVarianceProxy_truncatedNormalMeasure_eq`, `isStrictlySubgaussian_truncatedNormalMeasure_iff`).
   - Proves strict convexity of $h_{\alpha,\beta}$ on $(-\infty, \theta_0]$ and strict concavity on $[\theta_0, +\infty)$ for $\theta_0 = (\alpha + \beta)/2$ (`strictConvexOn_Iic_gaussh`, `strictConcaveOn_Ici_gaussh`, Lemma 2.4 and Appendix A).
   - Establishes the closed-form optimal variance proxy (`optimalVarianceProxy_truncatedNormal_standard`, `optimalVarianceProxy_truncatedNormal_nonstandard`, `optimalVarianceProxy_of_hasLaw_truncatedNormal`) across finite symmetric, finite asymmetric, and infinite-endpoint regimes, and proves that a truncated Gaussian variable is strictly sub-Gaussian if and only if the truncation interval is symmetric around $\mu$, i.e., $a + b = 2\mu$ (including untruncated $a = -\infty, b = +\infty$).
3. **Truncated exponential distributions (Section 3 and Appendix B)**:
   - Proves non-sub-Gaussianity on half-lines $(a, +\infty)$ (`optimalVarianceProxy_id_truncatedExpMeasure_Ioi`, `not_hasSubgaussianMGF_truncatedExpMeasure_Ioi`) and scales rate-$\lambda$ truncations on $(a, b)$ to rate-$1$ truncations on $(\lambda a, \lambda b)$.
   - Establishes the closed-form optimal variance proxy
     $$\|X_{\mathrm{trunc}}\|_{\mathrm{vp}}^2 = \frac{(b - a)(e^{\lambda b} + e^{\lambda a})}{2\lambda (e^{\lambda b} - e^{\lambda a})} - \frac{1}{\lambda^2}$$
     for $0 \le a < b < +\infty$ and $\lambda > 0$ (`optimalVarianceProxy_id_truncatedExpMeasure_one_Ioo`, `optimalVarianceProxy_id_truncatedExpMeasure_Ioo`, `optimalVarianceProxy_id_truncatedExpMeasure_Ioo_ereal`).
   - Proves that truncated exponential random variables are never strictly sub-Gaussian (`not_isStrictlySubgaussian_id_truncatedExpMeasure_Ioo`, `not_isStrictlySubgaussian_id_truncatedExpMeasure_Ioo_ereal`).

## Module Correspondence

| Source Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (Definition 1.1) | [`OptimalVarianceProxy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/OptimalVarianceProxy.lean) | `optimalVarianceProxy`, `variance_le_optimalVarianceProxy`, `IsStrictlySubgaussian` |
| Sec. 2 (Equations (2)–(4), Lemma 2.3) | [`TruncatedGaussian/Basic.lean`](Papers/arxiv_2403_08628/TruncatedGaussian/Basic.lean) | `gauss_symmetry`, `optimalVarianceProxy_truncatedNormal_infinite`, `truncNormalStdOptVP`, `truncNormalOptVP` |
| App. A (Lemma A.2, Propositions A.3–A.4) | [`TruncatedGaussian/ConcavityPos.lean`](Papers/arxiv_2403_08628/TruncatedGaussian/ConcavityPos.lean) | `gaussR_pos`, `gaussBsZero_pos`, `gaussQ_pos`, `gaussTildeDelta_pos`, `gaussTildeS_pos`, `gaussS_pos` |
| Sec. 2 & App. A (Lemma 2.4, Lemma A.1, Propositions A.1–A.2) | [`TruncatedGaussian/Concavity.lean`](Papers/arxiv_2403_08628/TruncatedGaussian/Concavity.lean) | `lemmaFthird_le_sqrt_three`, `lemmaFthird_gt_sqrt_three`, `gaussZ_neg`, `strictConvexOn_Iic_gaussh`, `strictConcaveOn_Ici_gaussh` |
| Sec. 2 (Theorems 2.1–2.2) | [`TruncatedGaussian/Main.lean`](Papers/arxiv_2403_08628/TruncatedGaussian/Main.lean) | `optimalVarianceProxy_truncatedNormal_standard`, `isStrictlySubgaussian_truncatedNormal_standard_iff`, `optimalVarianceProxy_truncatedNormal_nonstandard`, `isStrictlySubgaussian_truncatedNormal_nonstandard_iff`, `optimalVarianceProxy_of_hasLaw_truncatedNormal` |
| Sec. 3 (Equations (10), (13)–(15)) | [`TruncatedExponential/Basic.lean`](Papers/arxiv_2403_08628/TruncatedExponential/Basic.lean) | `truncatedExpMeasure`, `optimalVarianceProxy_id_truncatedExpMeasure_Ioi`, `optimalVarianceProxy_id_truncatedExpMeasure_Ioo_scaling`, `expoOptVP`, `expo_G`, `expo_h`, `expo_Delta` |
| Sec. 3 & App. B (Theorems 3.1–3.2, Lemma B.1, Appendix B) | [`TruncatedExponential/OptimalVP.lean`](Papers/arxiv_2403_08628/TruncatedExponential/OptimalVP.lean) | `expoEpsilonPoly_pos`, `expoK_pos`, `expoVar_lt_expoOptVP`, `optimalVarianceProxy_id_truncatedExpMeasure_one_Ioo`, `optimalVarianceProxy_id_truncatedExpMeasure_Ioo`, `not_isStrictlySubgaussian_id_truncatedExpMeasure_Ioo` |
| Sec. 3 (Lemma 3.3) | [`TruncatedExponential/Main.lean`](Papers/arxiv_2403_08628/TruncatedExponential/Main.lean) | `expo_G_le_zero_of_expoDelta_nonpos`, `counterexample_char1_unique_localMax`, `expo_G_char_of_expoDelta_pos` |
| Umbrella re-export | [`Papers/arxiv_2403_08628.lean`](Papers/arxiv_2403_08628/) | Re-exports all modules above under `Papers.arxiv_2403_08628` |

## Verification

Build and check the complete formalization from the repository root:

```bash
lake build
lake exe axioms --module Papers.arxiv_2403_08628
```
