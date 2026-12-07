# Generalization Bounds for Contextual Stochastic Optimization using Kernel Regression

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of the finite-sample generalization, suboptimality, and sample complexity bounds for spherical Nadaraya–Watson kernel regression in contextual stochastic optimization, following `Manuscript.tex`.

## Formalization Notes

All citations below refer strictly to the compiled text before `\end{document}` in `Manuscript.tex` (arXiv:2407.10764v1, snapshot dated `2024-07-15`). Formal Lean counterexamples constructed on canonical Euclidean carriers satisfying all standing and local assumptions of the paper are proved in [`Papers/arxiv_2407_10764/Errata.lean`](Papers/arxiv_2407_10764/Errata.lean).

### 1. Spherical Kernel Threshold in Eq. (3)

- **Source location**: Section 1, Eq. (2) and Eq. (3) (`Manuscript.tex`, lines 188–194).
- **Note**: Eq. (2) evaluates the kernel at $\bm\theta = (\bm\gamma - \bm\gamma^i)/h$, while Eq. (3) defines $\mathcal{K}(\bm\theta) = \mathbb{I}(\|\bm\theta\| \le h)$ instead of $\mathbb{I}(\|\bm\theta\| \le 1)$. Substituting $(\bm\gamma - \bm\gamma^i)/h$ into $\mathcal{K}$ produces the acceptance condition $\|\bm\gamma - \bm\gamma^i\| \le h^2$, whereas Section 2, Proposition 1 (`Manuscript.tex`, lines 271–276) uses $\mathbb{I}(\|\bm\gamma - \bm\gamma^i\| \le h)$.
- **Counterexample (`erratum_naive_kernel_scaling` in [`Papers/arxiv_2407_10764/Errata.lean`](Papers/arxiv_2407_10764/Errata.lean))**: At $h = 2$, $\bm\gamma = 0$, and $\bm\gamma' = 3$, $\mathbb{I}(\|\bm\gamma - \bm\gamma'\| / h \le h) = 1 \ne 0 = \mathbb{I}(\|\bm\gamma - \bm\gamma'\| / h \le 1)$.
- **Formalization adjustment**: `Papers.arxiv_2407_10764.sphericalKernel` in [`Papers/arxiv_2407_10764/Setup.lean`](Papers/arxiv_2407_10764/Setup.lean) is defined as $\mathbf{1}_{[0, 1]}$, so for all $h > 0$, `sphericalKernel (dist γ θ / h)` equals $\mathbb{I}(\|\bm\gamma - \bm\theta\| \le h)$ (`sphericalKernel_div_eq_ite`).

### 2. Boundary-Support Condition in Proposition 1, Theorem 1, and Corollary 1

- **Source locations**:
  - Section 2, Assumption (A2) (`Manuscript.tex`, line 225);
  - Section 2, Proposition 1 (`Manuscript.tex`, lines 268–282, and proof lines 387–391);
  - Section 2, Theorem 1 (`Manuscript.tex`, lines 237–248);
  - Section 2, Corollary 1 (`Manuscript.tex`, lines 252–257).
- **Note**: Assumption (A2) requires $0 < \underline{f} \le f(\bm\gamma)$ for all $\bm\gamma$ in the support of the marginal covariate density $f$, without requiring that the closed Euclidean ball $\overline{B}(\bm\gamma, h)$ (respectively $\overline{B}(\bm\gamma, h(n))$) be contained almost everywhere in $\mathrm{supp}(f)$. The proof of Proposition 1 (`Manuscript.tex`, lines 387–391) deduces $c \underline{f} h^p \le p_h := \mathbb{P}(\|\bm\gamma - \tilde{\bm\gamma}\| \le h)$, which relies on $\mathrm{vol}(\overline{B}(\bm\gamma, h) \cap \mathrm{supp}(f)) = c h^p$. Even when $\bm\gamma$ lies in the interior of $\mathrm{supp}(f)$, if $\mathrm{supp}(f)$ has width $w \ll h$ in one coordinate direction, $\overline{B}(\bm\gamma, h) \cap \mathrm{supp}(f)$ can have arbitrarily small volume and probability mass $p_h \le 2 w h$, violating Proposition 1, Theorem 1, and Corollary 1. In addition, on empty-cell outcomes where no covariate falls in $\overline{B}(\bm\gamma, h)$, the Nadaraya–Watson objective (`Manuscript.tex`, lines 271–276) vanishes identically on $\mathcal{X}$, making any feasible decision (such as $\hat{\bm x} = 0$) an empirical minimizer that can incur suboptimality gap $1$.
- **Counterexamples (in [`Papers/arxiv_2407_10764/Errata.lean`](Papers/arxiv_2407_10764/Errata.lean))**: Let $p = 2$, $d = q = 1$, $\mathcal{X} = [0, 1] \subset \mathbb{R}$, $\ell(x, \xi) = 1 - \max(0, \min(1, x_0))$ (with $L_x = 1$), $\xi \equiv 0$, $f = \mathbf{1}_{[0, w] \times [0, 1/w]}$ ($\underline{f} = 1$), and $\bm\gamma = (w/2, 1/(2w)) \in \mathrm{int}(\{f \ne 0\})$:
  - `erratum_prop1_boundary_support`: for $n = 4$, $h = 1$, $\epsilon = 1/2$, $L_\gamma = 1/8$, and $w = 1/100$, the failure probability exceeds $9/10 > 2 \exp(-n c \underline{f} h^p \epsilon^2 / 2)$.
  - `erratum_thm1_boundary_support`: for $n = 10^6$, $\tau = 1/16$, $\delta = 1/8$, $L_x = L_\gamma = 1$, and $w = (8(n+1)(h(n)+1))^{-1}$, an empirical minimizer fails the Theorem 1 suboptimality bound with probability $> 3/4 > \delta$.
  - `erratum_cor1_boundary_support`: for $n = 10^6 \ge N_{\mathrm{sample}}$, $\epsilon = 1/2 \le 8 D L_x$, $\delta = 1/8$, and $w = (8(n+1)(h(n)+1))^{-1}$, the suboptimality gap fails to be at most $\epsilon$ with probability $> 3/4 > \delta$.
- **Amended statements**: Every generalization, suboptimality, and sample complexity theorem in [`Papers/arxiv_2407_10764/GeneralizationBound.lean`](Papers/arxiv_2407_10764/GeneralizationBound.lean) (`generalization_bound_fixed`, `generalization_bound_fixed_prob`) and [`Papers/arxiv_2407_10764/Suboptimality.lean`](Papers/arxiv_2407_10764/Suboptimality.lean) (`generalization_bound_uniform`, `suboptimality_bound_sInf`, `suboptimality_bound`, `sample_complexity_suboptimality_bound_sInf`, `sample_complexity_suboptimality_bound`) includes the explicit hypothesis `∀ᵐ θ ∂volume.restrict (Metric.closedBall γ h), f θ ≠ 0` (at $h$ or $h(n)$), which makes $c \underline{f} h^p \le p_h$ valid (`measureReal_closedBall_ge_of_density_lower` in [`Papers/arxiv_2407_10764/Setup.lean`](Papers/arxiv_2407_10764/Setup.lean)).

## Source & Attribution

- **Title**: *Generalization Bounds for Contextual Stochastic Optimization using Kernel Regression*
- **Authors**: Yijie Wang, Grani A. Hanasusanto, Chin Pang Ho
- **Copyright**: Copyright © 2024 Yijie Wang, Grani A. Hanasusanto, and Chin Pang Ho (retained by the authors under the source license; no explicit copyright notice appears in `Manuscript.tex`).
- **Source**: [arXiv:2407.10764v1](https://arxiv.org/abs/2407.10764v1) (formalized from the compiled LaTeX snapshot dated `2024-07-15` in `Manuscript.tex`; no DOI or journal reference is listed in `SOURCE_LICENSE.txt`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work and this formalization are offered as-is without warranties of any kind (see Section 5 of the CC BY 4.0 license at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & Adaptation Notice**: The Lean 4 modules ([`Papers/arxiv_2407_10764.lean`](Papers/arxiv_2407_10764/) and `Papers/arxiv_2407_10764/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint. Mathematical statements and proofs have been translated into Lean 4, with explicit covering-number constants, measurability and support-containment hypotheses, and counterexample witnesses for statement discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Notes

This formalization covers all compiled mathematical definitions, assumptions, propositions, theorems, and corollaries in `Manuscript.tex` (arXiv:2407.10764v1, snapshot dated `2024-07-15`), proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms or external theorem stubs are used.

The formalization makes the following routine analytical parameters and edge-case conditions explicit:

1. **Covering constant and small-error regime**: The $\mathcal{O}(1)$ covering constant in $\mathbb{R}^d$ (`Manuscript.tex`, Theorem 1 and Corollary 1) is instantiated explicitly as $3^d$ via the internal $\tau$-net covering bound `Papers.arxiv_2407_10764.exists_finset_isCover_diam` (yielding $|\mathcal{X}_\tau| \le 3^d (D/\tau)^d$ whenever $0 < \tau \le D$). Accordingly, Corollary 1 assumes the small-error regime $0 < \epsilon \le 8 D L_x$ so that $\tau = \epsilon / (8 L_x) \le D$ and $\log(2 \cdot 3^d (8 D L_x / \epsilon)^d / \delta) > 0$.
2. **Regular conditional kernel and infimum optimality**: True conditional risk $\mathbb{E}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})]$ is formalized as `Papers.arxiv_2407_10764.conditionalLoss` via a Markov kernel $\kappa$ disintegrating the joint law $\mu_0$ (`μ₀.fst ⊗ₘ κ = μ₀`) and proven almost-surely equal to Mathlib's conditional expectation (`condExp_eq_conditionalLoss_ae`). Theorem 1 and Corollary 1 are proved both relative to the conditional infimum $\inf_{\bm x \in \mathcal{X}} \mathbb{E}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})]$ (`*_sInf`, without assuming attainment of $\bm x^\star$) and relative to any feasible $\bm x^\star \in \mathcal{X}$.
3. **Standard domain and regularity hypotheses**: Theorems explicitly state $n \ge 1$ (where positive denominator is needed), $p \ge 1$ (`[NeZero p]`), $L_\gamma > 0$ (for $h(n) > 0$), $L_x > 0$ (in Corollary 1), $0 < \delta < 1$, nonemptiness of $\mathcal{X}$, measurability of $\ell(\bm x, \cdot)$, and the almost-everywhere ball-support containment hypothesis identified in `## Formalization Notes`.

## Module Map

| Source section / result (`Manuscript.tex`, `2024-07-15`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Eq. (1), Eq. (2), Eq. (3)) & Section 2 algebraic/volume/covering setup | [`Papers/arxiv_2407_10764/Setup.lean`](Papers/arxiv_2407_10764/Setup.lean) | `conditionalLoss`, `condExp_eq_conditionalLoss_ae`, `sphericalKernel`, `nwExpectedLoss`, `conditionalExpectationSurrogate`, `unitBallVolumeConst`, `measureReal_closedBall_ge_of_density_lower`, `exists_finset_isCover_diam`, `optimalBandwidth`, `optimalSuboptimalityError`, `sampleComplexityThreshold` |
| Section 2, Proposition 1 | [`Papers/arxiv_2407_10764/GeneralizationBound.lean`](Papers/arxiv_2407_10764/GeneralizationBound.lean) | `generalization_bound_fixed`, `generalization_bound_fixed_prob` |
| Section 2, Theorem 1 & Corollary 1, plus intended-domain non-vacuity witnesses | [`Papers/arxiv_2407_10764/Suboptimality.lean`](Papers/arxiv_2407_10764/Suboptimality.lean) | `generalization_bound_uniform`, `suboptimality_bound_sInf`, `suboptimality_bound`, `sample_complexity_suboptimality_bound_sInf`, `sample_complexity_suboptimality_bound`, `exists_nondegenerate_suboptimality_model`, `exists_nondegenerate_sample_complexity_model` |
| Discrepancy witnesses (Eq. (3), Proposition 1, Theorem 1, Corollary 1) | [`Papers/arxiv_2407_10764/Errata.lean`](Papers/arxiv_2407_10764/Errata.lean) | `erratum_naive_kernel_scaling`, `erratum_prop1_boundary_support`, `erratum_thm1_boundary_support`, `erratum_cor1_boundary_support` |
| Umbrella re-export | [`Papers/arxiv_2407_10764.lean`](Papers/arxiv_2407_10764/) | Re-exports `Setup`, `GeneralizationBound`, `Suboptimality`, and `Errata` |

## Joint Intended-Domain Non-Vacuity

In [`Papers/arxiv_2407_10764/Suboptimality.lean`](Papers/arxiv_2407_10764/Suboptimality.lean), `exists_nondegenerate_suboptimality_model` and `exists_nondegenerate_sample_complexity_model` verify that all hypotheses of Theorem 1 and Corollary 1 (including joint disintegration, density lower bound, Lipschitz loss and conditional risk, almost-everywhere ball containment, and bandwidth/sample-complexity thresholds) are simultaneously satisfied on a continuous non-degenerate contextual stochastic optimization problem over $\mathcal{X} = [0, 1] \subset \mathbb{R}$, with covariate law $\tilde{\gamma} \sim \mathrm{Unif}(-2, 2)$, covariate-dependent stochastic conditional kernel $\tilde{\xi} \mid \tilde{\gamma} \sim \mathrm{Unif}(g(\tilde{\gamma}), g(\tilde{\gamma}) + 1/2)$, and clipped distance loss $\ell(x, \xi) = \min(1, |x - \xi|)$.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2407_10764
lake exe axioms --module Papers.arxiv_2407_10764
```
