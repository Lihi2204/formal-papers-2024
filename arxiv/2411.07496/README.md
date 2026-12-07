# Formalization of *ADMM for Structured Fractional Minimization* (`arXiv:2411.07496v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ganzhao Yuan, *ADMM for Structured Fractional Minimization* (`arXiv:2411.07496v2`, `main.tex`). All definitions, assumptions, lemmas, propositions, theorems, remarks, motivating fractional programs, and Appendix G proximal subproblems are formally proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *ADMM for Structured Fractional Minimization*
- **Author(s)**: Ganzhao Yuan
- **Copyright**: Copyright © 2025 Ganzhao Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07496v2 (`arXiv:2411.07496v2`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every mathematical definition, assumption, lemma, proposition, theorem, remark, motivating fractional program, and Appendix G proximal subproblem in `main.tex` (`arXiv:2411.07496v2`) is formalized in `Papers.arxiv_2411_07496`. Experimental plots, benchmark tables, and baseline `FSA` setup details (Section 7 and Appendices H–I) and conclusion prose (Section 8) contain no formal mathematical claims.

For six local statement discrepancies (and two minor typographical slips in Remark 4.1(iii) and Appendix G.1) in `main.tex`, the formalization proves explicit genuine-carrier counterexamples to the literal wording alongside sharp repaired statements on which all downstream proofs proceed:

1. **Lemma 3.9(b) (`main.tex:280, 287`) — Non-strict smoothing gap:**
   The source writes strict $0 < h(\mathbf{y}) - h_\mu(\mathbf{y}) \le \frac{\mu}{2} C_h^2$, whereas $0 \in \partial h(\mathbf{y})$ yields $h(\mathbf{y}) - h_\mu(\mathbf{y}) = 0$ (refuted at $h(\mathbf{y}) = \|\mathbf{y}\|$, $\mathbf{y} = 0$, $\mu = 1$ in `Papers.arxiv_2411_07496.lemma_nesterov_smoothing_strict_pos_counterexample`). The sharp non-strict bound $0 \le h(\mathbf{y}) - h_\mu(\mathbf{y}) \le \frac{\mu}{2} C_h^2$ is proved in `Optimization.sub_nesterovSmooth_nonneg` (`PaperLib/Optimization/FirstOrder/NesterovSmoothing.lean`) and `Papers.arxiv_2411_07496.lemma_nesterov_smoothing`.

2. **Lemma 5.6 (`main.tex:503–505, 1496–1553`) — Upper-bound constant for $\xi > 1$:**
   The source states $U(\mathbf{x}^t, \mathbf{y}^t, \mathbf{z}^t, \beta^t, \mu^t) \le \overline{\mathrm{F}}\,\overline{\mathrm{d}} + \overline{\mathrm{v}}/\beta^t$ with $\overline{\mathrm{v}} = 24 \bar{\mathrm{z}}^2$ derived from $\beta^t \le 2 \beta^{t-1}$ (which holds for $\xi \le 1$, whereas Algorithm 1 allows $\xi \in (0, \infty)$). At $\xi = 100$, $\beta_0 = 20$, $\chi = 21$, $p = 1/2$, $z_0 = 1$, $t = 1$, we have $1 + 24/\beta^1 < U^1 = 141/40$ (`Papers.arxiv_2411_07496.lemma_positive_vUpPaper_counterexample`). The sharp general constant `vUpGen ξ z_up = (4 * (1 + ξ) + 2 * (1 + ξ)^2) * z_up^2` holds for all $\xi > 0$ (`Papers.arxiv_2411_07496.modAugNumReal_le_vUpGen`), and `vUpPaper = 24 * z_up^2` is proved under $\xi \le 1$ (`Papers.arxiv_2411_07496.lemma_positive_paper`).

3. **Lemma 5.9(d) (`main.tex:519–533, 1559–1601`) — Nonzero linear operator $A \neq 0$:**
   The statement omits $A \neq 0$, under which $\ell(\beta^t) = L_f + \lambda^t W_d$ remains bounded while $\beta^t \to \infty$ (`Papers.arxiv_2411_07496.lemma_beta_beta_zero_op_counterexample`); moreover, when $A = 0$ and $L_f = W_d = 0$, the curvature modulus vanishes ($\ell(\beta^t) = 0$), allowing non-convergent oscillating trajectories (such as $x^t = (-1)^t$ on $[-1, 1]$) that violate Theorems 5.13, 5.18, and 6.3. With `hA : A ≠ 0`, `ellLow A = ‖A‖^2 > 0` holds in `Papers.arxiv_2411_07496.lemma_beta_beta_D`, `Papers.arxiv_2411_07496.lemma_beta_beta_Q`, and all downstream convergence and complexity theorems (`theorem_conv_D`, `theorem_conv_Q`, `theorem_complexity_D`, `theorem_complexity_Q`).

4. **Lemma 5.17(a) (`main.tex:631–642, 1887–1916`) — Lower bound sign for $\mathrm{P}^t$:**
   Claims $\exists \underline{\mathrm{P}} > 0, \forall t \ge 1, \mathrm{P}^t \ge \underline{\mathrm{P}}$, whereas $\mathcal{K}(\alpha^t) = -d/U < 0$ at the minimizing $\alpha^t$ makes $\mathrm{P}^t = -1/2 < 0$ on a valid trajectory with $C_h = 0$ (`Papers.arxiv_2411_07496.lemma_suff_dec_QT_quad_pos_counterexample`). The sharp real lower bound `potentialLowQ = -2 ᾱ √d̄ + α_² (F_ d_ - v_ / β^0) ∈ ℝ` is proved in `Papers.arxiv_2411_07496.lemma_suff_dec_QT_quad` and suffices unchanged for the telescoping argument in `theorem_conv_Q` and `theorem_complexity_Q`.

5. **Theorem 6.3 (`main.tex:687–689` vs. `main.tex:2093–2105`) — Free-index vs. ergodic/best-iterate quantifier:**
   The theorem statement writes $\mathrm{Crit}(W^t) \le \mathcal{O}(T^{-p}) + \mathcal{O}(T^{(p-1)/2})$ with free $t$ instead of averaging or taking $\exists \bar{t} \in \{1, \dots, T\}$, whereas the proof in Appendix F establishes the ergodic average and best-iterate existence. Fixed at $t = 1$, a valid `FADMM-D`/`FADMM-Q` trajectory satisfies $\mathrm{Crit}(W^1) \ge 1/8$ (`Papers.arxiv_2411_07496.theorem_complexity_pointwise_counterexample`). Both the ergodic average bound and existential best-iterate `IsEpsCriticalPoint` bound are proved in `Papers.arxiv_2411_07496.theorem_complexity_D` and `Papers.arxiv_2411_07496.theorem_complexity_Q`.

6. **Appendix G.4 (`main.tex:2156–2173`) — Truncated-max proximal reduction condition:**
   Claims that whenever $\max(\mathbf{v}') > 0$, the proximal objective with $\max(0, \max(\mathbf{v}))$ reduces to $\max(\mathbf{v})$ with Fenchel dual over the unit simplex $\Delta_r$, which fails when $0 < \sum_i \max(0, v'_i) < \mu$ (e.g., $r = 1$, $\mu = 1$, $\mathbf{v}' = (1/2)$, refuted in `Papers.arxiv_2411_07496.gen_max_prob_reduce_counterexample`). The exact Fenchel dual over `unitSimplexBall r = {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ 1}` is proved in `Papers.arxiv_2411_07496.existsUnique_genMax_dual` and `Papers.arxiv_2411_07496.isMinOn_genMax_prox`, with reduction to `Optimization.stdSimplex (Fin r)` proved under the sharp condition $\mu \le \sum_i \max(0, v'_i)$ in `Papers.arxiv_2411_07496.genMax_dual_mem_stdSimplex_of_le_sum_pos`.

7. **Remark 4.1(iii) (`main.tex:449`) — Optimal quadratic-transform multiplier:**
   The remark writes $\alpha^* = \mathrm{U}(\mathbf{x}, \mathbf{y}; \mathbf{z}; \beta, \mu) / d(\mathbf{x})$ instead of $\alpha^* = \sqrt{d(\mathbf{x})} / \mathrm{U}(\mathbf{x}, \mathbf{y}; \mathbf{z}; \beta, \mu)$ (as in Algorithm 1 Step (S4), `main.tex:428`), proved together with $\mathrm{L} = -1/\mathrm{K}(\alpha^*)$ in `Papers.arxiv_2411_07496.modAugLagQ_min_alpha_eq_neg_inv_modAugLagD`.

8. **Appendix G.1 (`main.tex:2130`) — Stiefel SVD factor transpose:**
   The text writes $\mathrm{mat}(\mathbf{x}') = \hat{\mathbf{U}}\mathrm{Diag}(\mathbf{s})\hat{\mathbf{U}}^\mathsf{T}$ instead of $\hat{\mathbf{U}}\mathrm{Diag}(\mathbf{s})\hat{\mathbf{V}}^\mathsf{T}$ for the SVD proximal solution $\bar{\mathbf{x}} = \mathrm{vec}(\hat{\mathbf{U}}\hat{\mathbf{V}}^\mathsf{T})$, proved in `Papers.arxiv_2411_07496.isMinOn_prox_stiefel_of_svd`.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2411_07496/Defs.lean` | Problem objective (Equation (1)), Assumptions 3.1–3.4 & 5.1, 5.7, critical points (Definitions 3.6 and 6.1), modified augmented Lagrangians (Equations (3)–(5)), majorization models, schedules, and subdifferential bridges |
| `Papers/arxiv_2411_07496/SubdiffCalculus.lean` | Quotient subdifferential rules (Lemma A.1), Fréchet-to-critical implication (Remark 3.7), `ε = 0` equivalence, extended Moreau decomposition (Lemma A.2), Nesterov smoothing properties (Lemmas 3.9 and 3.10), and `ℓ_p` schedule bounds (Lemmas A.3–A.5) |
| `Papers/arxiv_2411_07496/MajorizationAndTrajectories.lean` | Coupling smoothness, quadratic majorization (Equations (6)–(7)), proximal square completions, schedule bounds, quadratic-transform reciprocity (`modAugLagQ_min_alpha_eq_neg_inv_modAugLagD`), and constructive trajectory existence |
| `Papers/arxiv_2411_07496/IterateBounds.lean` | Dual optimality (Lemma 5.3), dual difference control (Lemma 5.4), uniform iterate boundedness (Lemma 5.5), `modAugNumReal` bounds/positivity (Lemma 5.6), multiplier bounds and curvature scaling (Lemma 5.9), and statement-boundary counterexamples |
| `Papers/arxiv_2411_07496/DinkelbachConvergence.lean` | Sufficient decrease (Lemmas 5.10 and 5.11), Lyapunov potential bounds (Lemma 5.12), and `O(T^{(p-1)/2})` convergence of `FADMM-D` (Theorem 5.13, Remark 5.14) |
| `Papers/arxiv_2411_07496/QuadraticConvergence.lean` | Sufficient decrease (Lemmas 5.15 and 5.16), Lyapunov potential bounds (Lemma 5.17), `O(T^{(p-1)/2})` convergence of `FADMM-Q` (Theorem 5.18, Remark 5.19), and `potentialLowQ` counterexample |
| `Papers/arxiv_2411_07496/ComplexityChainRule.lean` | Square-root limiting subdifferential chain rule (`realSubdiff_sqrt_of_lipschitz`), `x`-subproblem optimality, and stepwise criticality residual bounds `Γ_1^t, Γ_2^t, Γ_3^t` |
| `Papers/arxiv_2411_07496/IterationComplexity.lean` | General `p ∈ (0, 1)`, `p = 1/3`, and `O(1/ε³)` complexity theorems for `FADMM-D` and `FADMM-Q` (Theorem 6.3), pointwise `t = 1` counterexample, and joint intended-domain non-vacuity on `EuclideanSpace ℝ (Fin 2)` |
| `Papers/arxiv_2411_07496/Applications.lean` | Sparse FDA (Equation (2)), Robust Sharpe Ratio (Appendix B), Robust Sparse Recovery (Appendix B), and Appendix G proximal subproblems (Stiefel SVD, boxed `ℓ_1`, simplex projection, and generalized max with counterexample) |

Upstream Nesterov smoothing envelope infrastructure is provided in `PaperLib/Optimization/FirstOrder/NesterovSmoothing.lean`.
