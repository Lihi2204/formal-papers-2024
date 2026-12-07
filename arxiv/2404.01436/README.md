# Convergence Guarantees for RMSProp and Adam in Generalized-Smooth Non-Convex Optimization with Affine Noise Variance

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following minor algebraic discrepancy was noted while formalizing Qi Zhang, Yi Zhou, and Shaofeng Zou, *"Convergence Guarantees for RMSProp and Adam in Generalized-smooth Non-convex Optimization with Affine Noise Variance"*, `arXiv:2404.01436v3`.

### 1. Missing Square Root in the Second Branch of $C_5$ (Appendix H)

- **Source location**: `main.tex`, Appendix H (`\label{proof:theorem2}`, `arXiv:2404.01436v3`), line 1160 (definition of $C_5$) and lines 1209–1211 (proof of the quadratic coefficient bound in Theorem 4, the formal version of Theorem 2 / `\label{theorem:2}`).
- **Note**: Appendix H defines
  $$C_5 = \min\!\left(\frac{C_1}{112 C_3 (1 - \beta_1) d D_1},\ \frac{1 - \beta_1 / \beta_2^{1/4}}{168 D_1 C_1 C_4 (1 - \beta_1) d}\right)$$
  and claims on lines 1210–1211 that for $\eta \le C_5 (1 - \beta_2)$ and $1 - \beta_2 = \min\!\left(\frac{2 C_2}{7 \alpha_0 D_1}, C_6 \epsilon^2\right) = C_6 \epsilon^2$,
  $$\left(\frac{14 \eta C_3 (1 - \beta_1) \sqrt{d D_1}}{C_1 \sqrt{1 - \beta_2}} + \frac{42 \eta^2 C_1 C_4 (1 - \beta_1) \sqrt{d D_1}}{(1 - \beta_2)^{3/2} (1 - \beta_1 / \beta_2^{1/4})^2}\right) \frac{2 \sqrt{d D_1}}{\sqrt{1 - \beta_2}} \le \frac{1}{2}.$$
  Because the second summand is quadratic in $\eta$, substituting $\eta = C_5 (1 - \beta_2)$ yields
  $$\frac{84 C_5^2 D_1 C_1 C_4 (1 - \beta_1) d}{(1 - \beta_1 / \beta_2^{1/4})^2}.$$
  Letting $K = D_1 C_1 C_4 (1 - \beta_1) d$, bounding this term by $1/4$ requires $C_5 \le \frac{1 - \beta_1 / \beta_2^{1/4}}{\sqrt{336 K}}$. Under the paper's verbatim second branch $B_2 = \frac{1 - \beta_1 / \beta_2^{1/4}}{168 K}$, whenever $B_2$ attains the minimum and $\eta = B_2 (1 - \beta_2)$ is feasible, the second summand evaluates to
  $$\frac{84 K}{(168 K)^2} = \frac{1}{336 K},$$
  which exceeds $1/4$ whenever $84 K < 1$ and exceeds $1 > 1/2$ whenever $336 K < 1$ (e.g., for sufficiently small smoothness constants $L_0, L_1$).
- **Compiling counterexample**: `Papers.arxiv_2404_01436.appendix_H_C5_paper_counterexample` in `Papers/arxiv_2404_01436/Witnesses.lean` constructs a concrete non-convex, lower-bounded, coordinate-wise $(L_0, L_1)$-smooth objective $f_\delta(x) = \sum_{i=1}^2 (\frac{\delta}{2} x_i^2 + 2 \delta \cos x_i)$ on $\mathbb{R}^2$ ($\delta = 10^{-9}$, $L_0 = 10^{-8}$, $L_1 = 10^{-4}$) with unbounded gradient and an adapted Rademacher stochastic gradient oracle satisfying Assumptions 1, 2 ($D_0 = D_1 = 2$, strictly positive gradient-dependent conditional variance), and 3, together with $\beta_1 = 1/2$, $\beta_2 = 999999/1000000$, $\zeta = 1$, $v_0 = (1, 1)$, $C_5 = \text{adamC5Paper}$, $\epsilon = \sqrt{(1 - \beta_2) / C_6}$, $\eta = C_5 (1 - \beta_2) \le \min(\Lambda_4 \sqrt{1 - \beta_2}, C_5 (1 - \beta_2))$, and $T \ge \max(\dots)$, for which the quantity claimed $\le 1/2$ strictly exceeds $1$.
- **Adjusted formulation and regime validity**:
  1. Replacing the second branch denominator $168 K$ with $\sqrt{336 K}$ (`adamC5Repaired` in `Papers/arxiv_2404_01436/AdamConvergence.lean`) preserves all asymptotic $\mathcal{O}(\epsilon^2)$ / $\mathcal{O}(\epsilon^{-4})$ rates and proves the exact convergence bound of Theorem `\label{theorem:2}` for all positive problem and algorithm parameters (`IsCoordAffineNoiseVariance.adam_convergence` in `Papers/arxiv_2404_01436/AdamMain.lean`).
  2. Whenever $1 \le 84 D_1 C_1 C_4 (1 - \beta_1) d$ (the typical regime when $L_1$ is not tiny), one has $168 K \ge \sqrt{336 K}$, so `adamC5Paper ≤ adamC5Repaired` (`adamC5Paper_le_adamC5Repaired`) and the theorem holds verbatim with the paper's stated $C_5$ (`IsCoordAffineNoiseVariance.adam_convergence_paper_C5`).

## Source & Attribution

- **Title**: *Convergence Guarantees for RMSProp and Adam in Generalized-smooth Non-convex Optimization with Affine Noise Variance*
- **Author(s)**: Qi Zhang, Yi Zhou, Shaofeng Zou
- **Copyright**: Copyright © 2025 Qi Zhang, Yi Zhou, Shaofeng Zou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01436 (`arXiv:2404.01436v3`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical theory in `arXiv:2404.01436v3` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or `sorry`s.

- **Formalized**: All mathematical definitions, assumptions (Assumptions 1–3), Algorithm 1 (modified Adam and its RMSProp specialization $\beta_1 = 0$), Stage I–III RMSProp convergence analysis (Lemmas 1–3, formal Lemma 5, and Theorems 1 & 3, Section 3 and Appendices A–D), auxiliary deterministic moment lemmas (Lemmas 6–8, Appendix E), and Stage I–III Adam convergence analysis (Lemma 4, Lemma 9, and Theorems 2 & 4, Section 4 and Appendices F–H), together with concrete non-convex, unbounded-gradient stochastic optimization witnesses on $\mathbb{R}^2$.
- **Out of scope**: Empirical neural-network experiments in Section 5 (six-layer CNN and Vision Transformer on CIFAR-10, Figures 1–2) and Appendix I (three-layer LSTM language model on Penn Treebank, Figures 3–4).
- **Note**: Appendix H (`arXiv:2404.01436v3`, Theorem 4) omits a square root in the denominator of the second branch of $C_5$. Both the amended theorem (`adam_convergence` using `adamC5Repaired`, valid for all positive parameters) and the verbatim-constant theorem (`adam_convergence_paper_C5` using `adamC5Paper`, valid whenever $1 \le 84 D_1 C_1 C_4 (1 - \beta_1) d$) are proved, along with a compiling counterexample (`appendix_H_C5_paper_counterexample`). See `## Formalization Notes` for details.

All declarations are scoped inside `namespace Papers.arxiv_2404_01436` and stated directly on canonical Mathlib carriers: `EuclideanSpace ℝ (Fin d)`, `gradient`, `MeasureTheory.Measure`, `IsProbabilityMeasure`, Bochner `∫`, `BddBelow`, and `sInf`.

## Section-to-Module Map

| Source section / result (`arXiv:2404.01436v3`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Appendix E (Lemmas 6–8: `\label{lemma:4}`), telescoping & Stage III quadratic bounds | `Papers/arxiv_2404_01436/MomentBounds.lean` | `IsMomentRecurrence`, `moment_sq_div_le`, `sum_sq_moment_div_add_le_log`, `sum_sq_moment_div_sqrt_add_le`, `rmsprop_quadratic_root_le`, `adam_quadratic_root_linear_le` |
| Section 2, Assumptions 1–3, Algorithm 1, Eq. `\label{eq:generalsmooth}`, `\label{eq:u}` | `Papers/arxiv_2404_01436/Defs.lean` | `IsEpsStationaryPoint`, `IsBoundedBelow`, `infVal`, `IsCoordGeneralizedSmooth`, `IsCoordGeneralizedSmooth.descent_le`, `adamFirstMoment`, `adamSecondMoment`, `adamIter`, `rmspropIter`, `adamAuxIter`, `IsCoordAffineNoiseVariance` |
| Trajectory measurability, Bochner integrability, conditional monotonicity, Stage II Hölder bridge | `Papers/arxiv_2404_01436/Integrability.lean` | `IsCoordAffineNoiseVariance.expect_le_of_cond_le`, `norm_grad_sq_le_of_D1_lt_one`, `sq_avg_expect_grad_norm_le` |
| Section 3 / Appendix C (Lemma 3: `\label{lemma:2}`) | `Papers/arxiv_2404_01436/SecondMomentBound.lean` | `rmspropAdamConst`, `expect_sqrt_secondMoment_le`, `expect_log_secondMoment_le`, `avg_expect_sqrt_secondMoment_le` |
| Section 3 / Appendix A (Lemma 1 / Lemma 5 `\label{lemma:1}` / `\label{eq:lemma33}`) | `Papers/arxiv_2404_01436/RMSPropStep.lean` | `rmspropDelta`, `rmspropLambda1`, `rmspropLambda2`, `rmspropLambda3`, `rmsprop_surrogate_error_ge`, `rmsprop_second_order_le`, `rmsprop_additional_term_le` |
| Section 3 / Appendices B, D (Lemma 2 `\label{co:1}`, Theorem 1 / Theorem 3 `\label{theorem:1}`) | `Papers/arxiv_2404_01436/RMSProp.lean` | `rmsprop_weighted_grad_sq_avg_le`, `rmsprop_convergence` |
| Appendix F (Lemma 9: `\label{formal:lemma3}`) | `Papers/arxiv_2404_01436/AdamFirstOrder.lean` | `adamC1`, `adamC2`, `adam_first_order_ge` |
| Appendices G–H constants, schedule bounds, second-order & additional descent terms | `Papers/arxiv_2404_01436/AdamConvergence.lean` | `adamDeltaPrime`, `adamC3`, `adamC4`, `adamC5Paper`, `adamC5Repaired`, `adamC6`, `adamLambda4`, `adamLambda5`, `adamLambda6`, `adam_second_order_le`, `adam_additional_term_le` |
| Appendix G one-step descent | `Papers/arxiv_2404_01436/AdamStep.lean` | `adam_cond_step_le`, `adam_expect_step_le` |
| Appendix G summed telescoping & aggregate Stage I bound | `Papers/arxiv_2404_01436/AdamStageI.lean` | `adam_sum_step_le` |
| Section 4 / Appendices G–H (`\label{eq:7bound}`, Lemma 4 `\label{co:2}`, Theorem 2 / Theorem 4 `\label{theorem:2}`) | `Papers/arxiv_2404_01436/AdamMain.lean` | `adam_weighted_grad_sq_avg_le_raw`, `adam_weighted_grad_sq_avg_le`, `adam_convergence_of_le`, `adam_convergence`, `adam_convergence_paper_C5` |
| Joint non-vacuity witnesses & Appendix H counterexample | `Papers/arxiv_2404_01436/Witnesses.lean` | `witnessObj`, `unifHypercube`, `condHypercube`, `witnessGrad`, `rmsprop_convergence_intended_witness`, `adam_convergence_intended_witness`, `adam_convergence_paper_C5_intended_witness`, `appendix_H_C5_paper_counterexample` |
| Umbrella export | `Papers/arxiv_2404_01436.lean` | Re-exports all modules above |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2404_01436'
```
