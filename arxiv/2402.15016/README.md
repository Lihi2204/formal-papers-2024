# A Stochastic Moving Ball Approximation Method for Smooth Convex Constrained Minimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference: Nitesh Kumar Singh and Ion Necoara, *A stochastic moving ball approximation method for smooth convex constrained minimization*, `arXiv:2402.15016v2` (`Revision3_Sept24.tex`).

All Lean declarations referenced below live in `namespace Papers.arxiv_2402_15016`.

### Statement Discrepancies Verified with Lean Counterexamples

#### 1. Initialization Hypothesis `x_0 ∈ \mathcal{Y}` at `k = 0`

- **Source location**: Algorithm 1 (`Revision3_Sept24.tex:279`) and Lemma 6 (`Revision3_Sept24.tex:506–524`), propagated to Lemma 7 (`Revision3_Sept24.tex:528–584`), Lemma 8 (`Revision3_Sept24.tex:593–627`), and Lemma 10 (`Revision3_Sept24.tex:715–730`).
- **Note**: Algorithm 1 allows any initial point `x_0 ∈ \mathbb{R}^n`, while the proofs of the one-step inequalities rewrite `‖x_k - v_k‖` as `‖\Pi_{\mathcal{Y}}(x_k) - \Pi_{\mathcal{Y}}(u_k)‖` for all `k ≥ 0`, which uses `x_0 ∈ \mathcal{Y}` when `k = 0`. When `x_0 ∉ \mathcal{Y}`, (13) can fail strictly at `k = 0`: on `Y = [0, 1]`, `X = Y`, `f = 0`, `h(x, \xi) = -1`, `\alpha_0 = 1`, `\beta = 1/2`, `x_0 = 2`, we have `v_0 = 1 ∈ X`, giving `\mathrm{dist}^2(v_0, X) = 0 < 1/2 = (1/2) \mathrm{dist}^2(x_0, X) - \alpha_0^2 B_f^2`.
- **Lean counterexample**: `Papers.arxiv_2402_15016.erratum_lemma_feasSMBA_zero` in [Errata.lean](Papers/arxiv_2402_15016/Errata.lean).
- **Amended declarations**:
  - Assuming `hx₀ : x₀ ∈ Y` for all `k ≥ 0`: `lemma_feasSMBA` ([Recurrence.lean](Papers/arxiv_2402_15016/Recurrence.lean)), `lemma_main_reccSMBA` / `lemma_main_reccSMBA_expectation` ([Recurrence.lean](Papers/arxiv_2402_15016/Recurrence.lean)), `lemma_vk_xkSMBA` ([ConvexConvergence.lean](Papers/arxiv_2402_15016/ConvexConvergence.lean)), `lemma_way_strconvSMBA` / `lemma_main_recc_strconvSMBA` ([StrongConvexConvergence.lean](Papers/arxiv_2402_15016/StrongConvexConvergence.lean)).
  - Unconditionally for any `x_0 ∈ E` and all `k ≥ 1`: `lemma_feasSMBA_of_pos`, `lemma_main_reccSMBA_of_pos`, `lemma_main_reccSMBA_expectation_of_pos`, `lemma_vk_xkSMBA_of_pos`, `lemma_way_strconvSMBA_of_pos`, `lemma_main_recc_strconvSMBA_of_pos`. (Because `\mathcal{Y}`-projection invariance gives `x_k ∈ \mathcal{Y}` for every `k ≥ 1` via `smbaSeqX_mem_of_pos` in [Algorithm.lean](Papers/arxiv_2402_15016/Algorithm.lean).)

#### 2. Literal Feasibility Bound in Theorem 9

- **Source location**: Theorem 9 (`Revision3_Sept24.tex:633–638` and proof lines `659–672`).
- **Note**: From
  `2 \mathbb{E}[f(\hat{x}_k) - f^*] + (\beta (1 - \beta) / (\alpha_0 c \mathcal{B}_h^2)) \mathbb{E}[‖\hat{x}_k - \hat{w}_k‖^2] ≤ ‖x_0 - \bar{x}_0‖^2 / S_k + C_{\beta, c, \mathcal{B}_h} B_f^2 (\sum_{t=0}^{k-1} \alpha_t^2) / S_k`,
  line 671 drops the first term to conclude the feasibility bound on `\mathbb{E}[\mathrm{dist}^2(\hat{x}_k, \mathcal{X})]`. Because `\hat{x}_k` lies in `\mathcal{Y}` and need not be feasible in `\mathcal{X}`, `f(\hat{x}_k) - f^*` can be negative. On `Y = [0, 1]`, `X = \{1\}`, `f(x) = x`, `h(x, \xi) = 1 - x`, `\alpha_t = 1/10`, `\beta = 1/10`, `c = 1`, `B_f = \bar{B}_f = B_h = M_h = L_{\max} = 1`, `x_0 = 1/10`, every SMBA iterate stays fixed at `1/10`; at `k = 15`, `\mathbb{E}[\mathrm{dist}^2(\hat{x}_{15}, X)] = 81/100 = 0.81`, strictly exceeding the literal right-hand side `329/450 ≈ 0.7311`.
- **Lean counterexample**: `Papers.arxiv_2402_15016.erratum_th_convex_case2SMBA_feas` in [Errata.lean](Papers/arxiv_2402_15016/Errata.lean).
- **Amended declarations**: Absorbing the negative objective-gap term `-2 \alpha_t (f(x_t) - f^*)` via subgradient boundedness `\bar{B}_f` on `\Pi_{\mathcal{X}}(x_t)` and Young's inequality replaces the prefactor `\alpha_0 c \mathcal{B}_h^2 / (\beta (1 - \beta))` by `2 \alpha_0 c \mathcal{B}_h^2 / (\beta (1 - \beta))` and `C_{\beta, c, \mathcal{B}_h} B_f^2` by `smbaHatConst c B_h M_h L_max B_f B_f_bar β`: `th_convex_case2SMBA_feas`, `th_convex_case2SMBA` ([ConvexConvergence.lean](Papers/arxiv_2402_15016/ConvexConvergence.lean)), `th_convex_case2SMBA_sqrtLog_explicit`, `th_convex_case2SMBA_invSqrt_explicit` ([ConvexRates.lean](Papers/arxiv_2402_15016/ConvexRates.lean)).

#### 3. Squared-Sum Upper Bound for Stepsize Choice (1)

- **Source location**: Section 4.1, stepsize choice (1) (`Revision3_Sept24.tex:688–692`).
- **Note**: For `\alpha_t = \alpha_0 / (\sqrt{t + 2} \ln(t + 2))` (`t ≥ 1`, `\alpha_0 > 0`), line 691 claims `\sum_{t=1}^{k+1} \alpha_t^2 ≤ \alpha_0^2 / \ln(3)`. Splitting out the `t = 1` term `\alpha_0^2 / (3 (\ln 3)^2)` and telescoping the tail shows that `\sum_{t=1}^{k+1} \alpha_t^2 → \alpha_0^2 (1 / (3 (\ln 3)^2) + \dots)` exceeds `\alpha_0^2 / \ln 3` for all sufficiently large `k`.
- **Lean counterexample**: `Papers.arxiv_2402_15016.erratum_schedule1_sq_sum` in [Errata.lean](Papers/arxiv_2402_15016/Errata.lean).
- **Amended declarations**: `sum_smbaStepSqrtLog_sq_le` establishes the sharp bound `\sum_{t=1}^{k+1} \alpha_t^2 ≤ \alpha_0^2 (1 / (3 (\ln 3)^2) + 1 / \ln 3)`, preserving the `\mathcal{O}(\ln(k + 3) / \sqrt{k + 1})` convergence rates in `th_convex_case2SMBA_sqrtLog_explicit` and `th_convex_case2SMBA_sqrtLog_rate` ([ConvexRates.lean](Papers/arxiv_2402_15016/ConvexRates.lean)).

### Minor Notation and Indexing Notes

- In Theorem 9 (`Revision3_Sept24.tex:637`), the displayed feasibility bound prints `C_{\beta, C, \mathcal{B}_h}` in place of `C_{\beta, c, \mathcal{B}_h}`.
- Stepsize choice (1) is written as `\alpha_k = \alpha_0 / (\sqrt{k + 2} \ln(k + 2))` in Section 4.1 (`Revision3_Sept24.tex:688`) and with an explicit `1 / L_f` factor in the prose remark at line 707 and Section 5.1 line 873; for any fixed `L_f > 0`, absorbing `1 / L_f` into `\alpha_0` reduces one form to the other.
- In Section 4.1 (`Revision3_Sept24.tex:688–700`), both schedules index `t ≥ 1` while the ergodic sum in Theorem 9 runs over `0 ≤ t < k`; [ConvexRates.lean](Papers/arxiv_2402_15016/ConvexRates.lean) formalizes both the one-based definitions (`smbaStepSqrtLog`, `smbaStepInvSqrt`) and their zero-based shifted equivalents (`smbaStepSqrtLogShift`, `smbaStepInvSqrtShift`) matching `S_k = \sum_{t=0}^{k-1} \alpha_t > 0` for `k ≥ 1`.
- In Section 4.1 (`Revision3_Sept24.tex:634`) and Section 4.2 (`Revision3_Sept24.tex:808`), ergodic average bounds are stated informally for `k ≥ 0`; the Lean weighted-average theorems carry the positivity guard `1 ≤ k` so `S_k > 0` and `\bar{S}_k > 0`.
- In Section 5.1 (`Revision3_Sept24.tex:869`), the first synthetic QCQP scenario prints `b_i = (1/2) x_0^T Q_i x_0 + q_i^T x + 0.1` for `b_i = (1/2) x_0^T Q_i x_0 + q_i^T x_0 + 0.1` (`mem_qcqpFeasibleSet_of_slack` in [QuadraticPrograms.lean](Papers/arxiv_2402_15016/QuadraticPrograms.lean)).

## Source & Attribution

- **Title**: *A stochastic moving ball approximation method for smooth convex constrained minimization*
- **Author(s)**: Nitesh Kumar Singh, Ion Necoara
- **Copyright**: Copyright © 2024 Nitesh Kumar Singh, Ion Necoara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15016 (`arXiv:2402.15016v2`, `Revision3_Sept24.tex`); DOI: https://doi.org/10.1007/s10589-024-00612-5; *Computational Optimization and Applications*, 89, 659–689, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is, provided without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2402_15016` and are verified under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero
megatheorems, and zero `sorry`s.

- **Formalized**: All mathematical definitions, assumptions, algorithmic identities, compact-domain
  and pathwise envelope bounds, measurability and integrability foundations, and convergence
  theorems in Sections 1–4 and Appendix A, together with the convex QCQP, symmetric-diagonal
  congruence, synthetic feasibility scenarios, and Multiple Kernel Learning SVM (MKL-SVM)
  formulations of Section 5, positive-semidefiniteness proofs for Gaussian RBF and natural-exponent
  polynomial SVM kernel Gram matrices, an `N = 2, m = 2` MKL-SVM example, continuous-index 2D
  Rademacher non-vacuity witnesses invoking the headline convergence theorems, and formal Lean
  counterexamples for the three compiled-source discrepancies recorded in `## Formalization Notes`.
- **Not formalized**: The empirical MATLAB R2023b runtime benchmarks against MBA, MBA-AS, Gurobi,
  and FICO in Section 5.1 (Table 1 and Figure 1) and the UCI dataset empirical evaluations in
  Section 5.2 (Table 2).

## Module Overview

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| [Problem.lean](Papers/arxiv_2402_15016/Problem.lean) | Sections 1–2 | Constrained problem `feasibleSet`/`optSet`, Hilbert projection API, quadratic upper approximation balls, Assumptions 1–3 |
| [Algorithm.lean](Papers/arxiv_2402_15016/Algorithm.lean) | Section 3, Appendix A | Adaptive parameter `smbaParam`, SMBA updates `smbaStep`/`smbaSeqX`/`smbaSeqV`, `lemma_p_defSMBA`, `lemma_bound_pSMBA`, Appendix A projection equivalence, compact-domain and pathwise envelope bounds, measurability |
| [Recurrence.lean](Papers/arxiv_2402_15016/Recurrence.lean) | Section 4 | Strict-prefix filtration adaptedness, conditional expectation step, uniform integrability, `lemma_feasSMBA`, `lemma_main_reccSMBA` |
| [QuadraticPrograms.lean](Papers/arxiv_2402_15016/QuadraticPrograms.lean) | Sections 1, 5.1–5.2 | Symmetric QCQPs satisfying Assumptions 1–2, congruence matrices, synthetic feasibility scenarios, SVM kernels, MKL-SVM embedding, trace normalization, test discriminant, single-kernel QP |
| [WeightedAveraging.lean](Papers/arxiv_2402_15016/WeightedAveraging.lean) | Sections 4.1–4.2 | Ergodic averages `smbaWeightedAvgX` and `smbaWeightedAvgProj`, convergence constants, Jensen inequalities, `μ`-integrability |
| [ConvexConvergence.lean](Papers/arxiv_2402_15016/ConvexConvergence.lean) | Section 4.1 | Convex recurrence `lemma_vk_xkSMBA`, optimality bound `th_convex_case2SMBA_opt`, repaired feasibility bound `th_convex_case2SMBA_feas` |
| [ConvexRates.lean](Papers/arxiv_2402_15016/ConvexRates.lean) | Section 4.1 | Schedules `α₀ / (√(k + 2) ln(k + 2))` and `α₀ / √k`, MVT sum bounds, explicit constants, `O(ln(k + 3) / √(k + 1))` and `O((1 + ln(k + 1)) / √(k + 1))` rates |
| [StrongConvexConvergence.lean](Papers/arxiv_2402_15016/StrongConvexConvergence.lean) | Section 4.2 | Uniqueness of minimizer when `μ > 0`, `α_k = 2 / (μ (k + 1))`, `lemma_main_recc_strconvSMBA`, explicit and `O((k + 1)^{-1})` / `O((k + 1)^{-2})` rates |
| [Examples.lean](Papers/arxiv_2402_15016/Examples.lean) | Sections 2–5 | PSD Gram matrices (`gaussianKernel`, `polyKernel`), Frobenius operator-norm bound, `N = 2, m = 2` MKL-SVM instantiation, 2D Rademacher joint non-vacuity witnesses |
| [Errata.lean](Papers/arxiv_2402_15016/Errata.lean) | Sections 3–4 | Compiling Lean counterexamples (`erratum_lemma_feasSMBA_zero`, `erratum_th_convex_case2SMBA_feas`, `erratum_schedule1_sq_sum`) |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2402_15016'
lake exe axioms --module 'Papers.arxiv_2402_15016'
```
