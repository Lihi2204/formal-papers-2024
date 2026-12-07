# On Saturation of the Discrepancy Principle for Nonlinear Tikhonov Regularization in Hilbert Spaces (`arXiv:2405.08269`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Qinian Jin, *"On saturation of the discrepancy principle for nonlinear Tikhonov regularization in Hilbert spaces"* (`arXiv:2405.08269v1`, 2024), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On saturation of the discrepancy principle for nonlinear Tikhonov regularization in Hilbert spaces*
- **Author(s)**: Qinian Jin
- **Copyright**: Copyright © 2024 Qinian Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08269 (`arXiv:2405.08269v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Consider an ill-posed nonlinear operator equation $F(x) = y$ between real Hilbert spaces $X$ and $Y$, with $x^*$-minimum-norm solution $x^\dagger \in \operatorname{dom}(F)$ and noisy observations $y^\delta \in Y$ satisfying $\|y^\delta - y\| \le \delta$. Tikhonov regularization selects a minimizer $x_\alpha^\delta \in \operatorname{dom}(F)$ of

$$
J_{\alpha, y^\delta}(x) := \|F(x) - y^\delta\|^2 + \alpha \|x - x^*\|^2, \qquad \alpha > 0.
$$

This formalization proves that when positive spectral values of $A A^*$ (where $A := F'(x^\dagger)$) accumulate at $0$, neither Morozov's discrepancy principle (Rule 1) nor the sequential discrepancy principle (Rule 2) can achieve the uniform worst-case convergence rate

$$
\sup \left\{ \|x_{\alpha(\delta, y^\delta)}^\delta - x^\dagger\| : \|y^\delta - y\| \le \delta \right\} = o(\delta^{1/2}) \quad \text{as } \delta \to 0^+
$$

unless the initial guess already coincides with the exact solution ($x^\dagger = x^*$). Concretely, the formalization covers:

1. **Saturation under the local range condition (Theorem 2)**: For any $\tau > 0$ and any parameter choice $\alpha(\delta, y^\delta) > 0$ satisfying $\|F(x_{\alpha(\delta, y^\delta)}^\delta) - y^\delta\| \le \tau \delta$, under Assumption 1 (`SatisfiesRangeCondition`) and a sequence $0 < \lambda_k \in \sigma(A A^*)$ with $\lambda_k \to 0$, the uniform rate $o(\delta^{1/2})$ forces $x^\dagger = x^*$.
2. **Sequential discrepancy principle (Rule 2)**: Residual convergence (`eventually_residual_le_of_isTikhonovMinimizer`), well-definedness (`exists_sequentialDiscrepancyPrinciple`) on the geometric grid $\{\alpha_0 \gamma^j : j \in \mathbb{N}\}$ ($0 < \gamma < 1$) directly from the Tikhonov minimizer definition, and saturation (`saturation_sequentialDP_of_rangeCondition`) deduced from the range-condition saturation result (Theorem 2).
3. **Scherzer's saturation theorem for compact infinite-rank derivatives (Theorem 1)**: Deduced directly from Theorem 2 (strengthened to drop Assumption 2, the smallness condition, and the restriction $\tau > 1$, as remarked in Section 2 of the paper) by proving that $A = F'(x^\dagger)$ compact with infinite-dimensional range implies $\sigma(A A^*)$ contains a sequence of strictly positive eigenvalues converging to $0$ (`exists_pos_mem_spectrum_tendsto_zero_of_isCompactOperator`).
4. **Saturation under Lipschitz Fréchet derivatives and source conditions (Theorem 4)**: Under Assumption 3 (`SatisfiesLipschitzFDeriv`) and the source condition $x^\dagger - x^* = F'(x^\dagger)^* u$ with $L\|u\| < 1$, the uniform rate $o(\delta^{1/2})$ for either Rule 1 (`saturation_of_lipschitzFDeriv_DP`) or Rule 2 (`saturation_of_lipschitzFDeriv_SDP`, proved via `saturation_of_lipschitzFDeriv_of_le` without any extra assumption at $\alpha/\gamma$) with $\tau > 1$ implies $x^\dagger = x^*$.
5. **Joint non-vacuity on $\ell^2(\mathbb{N}, \mathbb{R})$**: An explicit nonlinear operator on `lp (fun _ : ℕ ↦ ℝ) 2` (`joint_nonvacuity_witness`, `joint_nonvacuity_regularization_witness`) satisfying all hypotheses of Theorems 1, 2, and 4 simultaneously with $x^\dagger \ne x^*$, together with global Tikhonov minimizers and both Morozov discrepancy principle (Rule 1) and sequential discrepancy principle (Rule 2) parameter choice rules verifying `¬ HasUniformRateLittleOSqrt`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2405_08269.lean` | Top-level entry point re-exporting all formalization modules. |
| `Papers/arxiv_2405_08269/Defs.lean` | Tikhonov functional, $x^*$-minimum-norm solutions, Morozov's discrepancy principle (Rule 1), sequential discrepancy principle (Rule 2), Assumptions 1–3 (`SatisfiesRangeCondition`, `SatisfiesImageCondition`, `SatisfiesLipschitzFDeriv`), and `HasUniformRateLittleOSqrt`. |
| `Papers/arxiv_2405_08269/Linearized.lean` | Coercive invertibility of $\alpha I + A^* A$, operator-norm bounds, intertwining $(\alpha I + A^* A)^{-1} A^* = A^* (\alpha I + A A^*)^{-1}$, Euler optimality equation, and exact decomposition of $x_\alpha^\delta - \hat{x}_\alpha^\delta$. |
| `Papers/arxiv_2405_08269/TaylorEstimates.lean` | Fréchet fundamental theorem of calculus along line segments and quantitative error/residual bounds under Assumption 1 and Assumption 3 (Lemma 3). |
| `Papers/arxiv_2405_08269/Spectral.lean` | Spectral band projections $G_\lambda = E_{(\lambda/2, 3\lambda/2]}(A A^*)$ via complexification and Borel functional calculus, linearized worst-case lower bound, divergence $\alpha_k / \delta_k \to \infty$, and spectral accumulation at $0$ for compact operators with infinite-dimensional range. |
| `Papers/arxiv_2405_08269/Saturation.lean` | Main saturation theorems: Theorem 2 (`saturation_of_rangeCondition`), Rule 2 residual convergence and well-definedness (`eventually_residual_le_of_isTikhonovMinimizer`, `exists_sequentialDiscrepancyPrinciple`), Rule 2 saturation (`saturation_sequentialDP_of_rangeCondition`), Theorem 1 (`saturation_compact_infiniteRank`), and Theorem 4 (`saturation_of_lipschitzFDeriv_of_le`, `saturation_of_lipschitzFDeriv_DP`, `saturation_of_lipschitzFDeriv_SDP`, `saturation_of_lipschitzFDeriv`). |
| `Papers/arxiv_2405_08269/NonVacuity.lean` | Concrete infinite-dimensional Hilbert-space witness on `lp (fun _ : ℕ ↦ ℝ) 2` (`joint_nonvacuity_witness`, `joint_nonvacuity_regularization_witness`) jointly satisfying all hypotheses of Theorems 1, 2, and 4 with $x^\dagger \ne x^*$, global Tikhonov minimizers, and Rule 1 / Rule 2 parameter choice rules. |

## Source Correspondence

| Source Reference | Lean Declaration (`Papers.arxiv_2405_08269`) |
|:--- |:--- |
| Equations (1)–(3) (Section 1) | `IsMinNormSolution`, `tikhonovFunctional`, `IsTikhonovMinimizer` |
| Rule 1 (Section 1) | `SatisfiesDiscrepancyPrinciple` |
| Assumption 1 (Section 2) | `SatisfiesRangeCondition` |
| Assumption 2 (Section 2) | `SatisfiesImageCondition` |
| Theorem 1 (Section 2) | `saturation_compact_infiniteRank` |
| Equations (5)–(6) (Section 2) | `linearizedMinimizer`, `linearizedMinimizer_eq_unique_minimizer` |
| Theorem 2 (Section 2) | `saturation_of_rangeCondition` |
| Rule 2 (Section 2) | `SatisfiesSequentialDiscrepancyPrinciple`, `eventually_residual_le_of_isTikhonovMinimizer`, `exists_sequentialDiscrepancyPrinciple`, `saturation_sequentialDP_of_rangeCondition` |
| Assumption 3 (Section 2) | `SatisfiesLipschitzFDeriv` |
| Lemma 3 (Section 2) | `source_condition_bounds_of_lipschitzFDeriv` |
| Theorem 4 (Section 2) | `saturation_of_lipschitzFDeriv_of_le`, `saturation_of_lipschitzFDeriv_DP`, `saturation_of_lipschitzFDeriv_SDP`, `saturation_of_lipschitzFDeriv` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
```
