# Fast & Fair: Efficient Second-Order Robust Optimization for Fairness in Machine Learning (`arXiv:2401.02012v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified during the formalization of Allen Minch, Hung Anh Vu, and Anne Marie Warren, *Fast & Fair: Efficient Second-Order Robust Optimization for Fairness in Machine Learning* (`arXiv:2401.02012v1`, `https://arxiv.org/abs/2401.02012`), together with compiling Lean 4 counterexamples on genuine matrix carriers and sharp amended theorems in [TrustRegionSubproblem.lean](Papers/arxiv_2401_02012/TrustRegionSubproblem.lean), and Lagrangian sign-convention bridges in [AffineErrorAnalysis.lean](Papers/arxiv_2401_02012/AffineErrorAnalysis.lean).

All other compiled sections of `arXiv:2401.02012v1` (`02_01_notation.tex`, `02_02_robust_optimization.tex`, `02_03_fairness.tex`, `03_03_other_methods.tex`, and `04_01_synthetic_redone.tex`–`04_04_efficiency.tex`) required no mathematical corrections beyond standard domain hypotheses (such as nonzero denominators in conditional probabilities and positive trust-region radii).

---

### 1. Sign of the Secular Function $g(0)$ and Unconstrained Critical Points

- **Source location**: `03_01_trust_region_subproblem.tex` (`arXiv:2401.02012v1`), Section 3.1.1 (*The Bisection Method Bracket*), lines 66–67:
  > *"If $\lambda = 0$, then constraint is satisfied. Thus, $g(0) \ge 0$ and, in practice, positive, so $\lambda_{\rm low} = 0$ is a good candidate."*
- **Note**:
  By definition (line 52 of `03_01_trust_region_subproblem.tex`),
  $$g(\lambda) := \|\boldsymbol{\delta}_{\mathbf{x}}(\lambda)\|_2 - r, \qquad \boldsymbol{\delta}_{\mathbf{x}}(\lambda) = -(\nabla_{\mathbf{x}}^2 L - \lambda I)^{-1} \nabla_{\mathbf{x}} L.$$
  1. **Reversed inequality sign**: Feasibility of the unconstrained Newton step $\boldsymbol{\delta}_{\mathbf{x}}(0)$ with respect to the trust-region constraint $\|\boldsymbol{\delta}_{\mathbf{x}}(0)\|_2 \le r$ is equivalent to $g(0) \le 0$ (strict feasibility $\|\boldsymbol{\delta}_{\mathbf{x}}(0)\|_2 < r$ corresponds to $g(0) < 0$), rather than $g(0) \ge 0$.
  2. **Indefinite/non-negative-definite Hessian at $\lambda = 0$**: Even when $\|\boldsymbol{\delta}_{\mathbf{x}}(0)\|_2 < r$ (so $g(0) < 0$), $\boldsymbol{\delta}_{\mathbf{x}}(0) = -(\nabla_{\mathbf{x}}^2 L)^{-1} \nabla_{\mathbf{x}} L$ is only the constrained global minimizer of the quadratic trust-region objective (3.1) when $\nabla_{\mathbf{x}}^2 L$ is negative definite (so $-\nabla_{\mathbf{x}}^2 L$ is positive definite). When $\nabla_{\mathbf{x}}^2 L$ has positive eigenvalues, $\boldsymbol{\delta}_{\mathbf{x}}(0)$ can be a saddle point or strict unconstrained *maximizer* of the quadratic objective, while the true constrained global minimizer lies on the boundary $\|\boldsymbol{\delta}\|_2 = r$ with multiplier $\lambda^* > d_{\max} > 0$.
- **Compiling Lean counterexample** (`Optimization.trs_bracket_zero_neg_counterexample` in [TrustRegionSubproblem.lean](Papers/arxiv_2401_02012/TrustRegionSubproblem.lean)):
  For $n = 2$, $H = \mathrm{diag}(2, 1/2)$ (`H.PosDef`), $\mathbf{g} = (1/2, 1/2)$, and $r = 2$:
  - `trsSecular H g r 0 < 0` (explicitly, $\|\boldsymbol{\delta}_{\mathbf{x}}(0)\|_2 = \sqrt{(-1/4)^2 + (-1)^2} = \sqrt{17}/4 < 2$, so $g(0) < 0$);
  - $\boldsymbol{\delta}_{\mathbf{x}}(0) = (-1/4, -1)$ is a strict global *maximizer* of `trsQuadObj L₀ g H` over $\mathbb{R}^2$; and
  - there exists $\lambda^* > 2$ with `trsSecular H g r lamStar = 0` such that `trsResolventStep H g lamStar` is the global minimizer of `trsQuadObj L₀ g H` on $\{\boldsymbol{\delta} : \|\boldsymbol{\delta}\|_2 \le 2\}$.
- **Formalization**:
  - `Optimization.trsResolventStep_zero_isGlobalMax_of_negDef` proves that whenever $(-H).\mathrm{PosDef}$ and $\|\boldsymbol{\delta}_{\mathbf{x}}(0)\|_2 \le r$ (equivalently $g(0) \le 0$), $\lambda^* = 0$ satisfies KKT optimality and gives the unique global minimizer of `trsQuadObj L₀ g H` on $\{\boldsymbol{\delta} : \|\boldsymbol{\delta}\|_2 \le r\}$.
  - `Optimization.exists_trsLambdaLow_gt_trsMaxEig` proves that whenever $r > 0$ and the gradient has a nonzero projection $(Q^\top \mathbf{g})_{i_{\max}} \neq 0$ onto a $d_{\max}$-eigenvector (`hgMax`, excluding the Moré–Sorensen hard case), there exists a pole-free lower bracket endpoint $\lambda_{\mathrm{low}} \in (d_{\max}, \lambda_{\mathrm{high}})$ with $g(\lambda_{\mathrm{low}}) > 0$.

---

### 2. Spurious Secular Roots on $[0, \lambda_{\mathrm{high}}]$ Across Eigenvalue Poles

- **Source location**: `03_01_trust_region_subproblem.tex` (`arXiv:2401.02012v1`), Algorithm 1 line 9 and Section 3.1.1, line 67:
  > *"Set $\lambda_{\text{low}} = 0$, compute $\lambda_{\text{high}}$; solve for $\lambda$ using bisection method on the problem $\|\bm{s}_\lambda\| - \delta = 0$"*
- **Note**:
  In the spectral coordinates $\tilde{\mathbf{g}} = Q^\top \nabla_{\mathbf{x}} L$, the secular function is
  $$g(\lambda) = \sqrt{\sum_{i=1}^{n_{\mathrm{in}}} \frac{\tilde{g}_i^2}{(d_i - \lambda)^2}} - r,$$
  which has vertical asymptotes at every eigenvalue $d_i$ with $\tilde{g}_i \neq 0$. When $d_{\max} > 0$ and $g(0) > 0$, the interval $[0, \lambda_{\mathrm{high}}]$ contains positive eigenvalues $d_i \in (0, d_{\max}]$ in its interior. Because $g$ fails to be continuous or monotone across these poles, $[0, \lambda_{\mathrm{high}}]$ can contain spurious roots $\lambda_{\mathrm{spurious}} < d_{\max}$ where $\lambda_{\mathrm{spurious}} I - H$ fails to be positive semidefinite (violating the second-order optimality condition for maximizing the quadratic loss over $\|\boldsymbol{\delta}\|_2 \le r$).
- **Compiling Lean counterexample** (`Optimization.trs_bracket_zero_pole_spurious_root_counterexample` in [TrustRegionSubproblem.lean](Papers/arxiv_2401_02012/TrustRegionSubproblem.lean)):
  For $n = 2$, $H = \mathrm{diag}(2, 1/2)$ ($d_{\max} = 2$), $\mathbf{g} = (1/10, 3/5)$, and $r = 1$:
  - `trsSecular H g r 0 > 0` ($g(0) = \sqrt{1/400 + 36/25} - 1 > 0$);
  - `trsSecular H g r (5/4) < 0` at $\lambda = 5/4 \in (1/2, 2)$ between the two poles;
  - consequently there exists $\lambda_{\mathrm{spurious}} \in (1/2, 5/4)$ with $\lambda_{\mathrm{spurious}} < d_{\max} = 2$, `trsSecular H g r lamSpurious = 0`, and $\neg (\lambda_{\mathrm{spurious}} I - H).\mathrm{PosSemidef}$; while
  - `trsLambdaHigh > 2` satisfies `trsSecular H g r trsLambdaHigh < 0`.
- **Formalization**:
  Restricting the search domain to $(d_{\max}, \infty)$ eliminates all eigenvalue poles:
  - `Optimization.continuousOn_trsSecular_Ioi` and `Optimization.strictAntiOn_trsSecular_Ioi` prove that $g$ is continuous and strictly antitone on $(d_{\max}, \infty)$ (for $\mathbf{g} \neq 0$).
  - Whenever $r > 0$ and $(Q^\top \mathbf{g})_{i_{\max}} \neq 0$ (`hgMax`, excluding the Moré–Sorensen hard case), `Optimization.exists_trsLambdaLow_gt_trsMaxEig` and `Optimization.existsUnique_trsSecular_eq_zero_Ioi` guarantee a pole-free bracket $[\lambda_{\mathrm{low}}, \lambda_{\mathrm{high}}] \subset (d_{\max}, \infty)$ with a unique root $\lambda^* \in (d_{\max}, \lambda_{\mathrm{high}}]$.
  - `Optimization.tendsto_bisectIter_trsSecular` proves linear convergence of bisection midpoints on $[\lambda_{\mathrm{low}}, \lambda_{\mathrm{high}}]$ to $\lambda^*$, and `Optimization.trsResolventStep_isGlobalMax_trsQuad` proves that $\boldsymbol{\delta}_{\mathbf{x}}(\lambda^*)$ is the strict global minimizer of `trsQuadObj L₀ g H` over $\{\boldsymbol{\delta} : \|\boldsymbol{\delta}\|_2 \le r\}$.

---

### 3. Induced $\ell_2$ Operator Norm vs. Frobenius Norm in Equations `(3.6)`–`(3.7)`

- **Source location**: `03_01_trust_region_subproblem.tex` (`arXiv:2401.02012v1`), Section 3.1.1, lines 70–73 (equations `(3.6)`–`(3.7)`):
  > $$\|(D -\lambda I)^{-1}Q^\top\nabla_{\bfx} L(f_\bftheta(\bfx),\bfy)\|_2 \le \|(D -\lambda I)^{-1}\|_2 \|\nabla_{\bfx} L(f_\bftheta(\bfx),\bfy)\|_2 = \sqrt{\sum_{i=1}^{n_{\rm in}} \frac{1}{(d_i - \lambda)^2}} \|\nabla_{\bfx} L(f_\bftheta(\bfx),\bfy)\|_2.$$
- **Note**:
  For a real diagonal matrix $D - \lambda I = \mathrm{diag}(d_1 - \lambda, \dots, d_{n_{\mathrm{in}}} - \lambda)$ with $d_i \neq \lambda$, its induced Euclidean ($\ell_2 \to \ell_2$) spectral norm is $\|(D - \lambda I)^{-1}\|_2 = \max_{1 \le i \le n_{\mathrm{in}}} |d_i - \lambda|^{-1}$, whereas $\sqrt{\sum_{i=1}^{n_{\mathrm{in}}} (d_i - \lambda)^{-2}}$ is its Frobenius norm $\|(D - \lambda I)^{-1}\|_F$. Whenever $n_{\mathrm{in}} \ge 2$ and $\nabla_{\mathbf{x}} L \neq 0$, the induced $\ell_2$ operator norm is strictly smaller than the Frobenius norm, so the equality sign between `(3.6)` and `(3.7)` should be $\le$. The resulting upper bound on $\|(D - \lambda I)^{-1} Q^\top \nabla_{\mathbf{x}} L\|_2$ and the formula for $\lambda_{\mathrm{high}}$ in equation `(3.8)` (lines 79–85) remain completely valid.
- **Compiling Lean counterexample** (`Optimization.trs_spectral_norm_lt_frobenius_counterexample` in [TrustRegionSubproblem.lean](Papers/arxiv_2401_02012/TrustRegionSubproblem.lean)):
  For $n = 2$, $D = I_2$, and $\lambda = 2$:
  - `‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) ((D - lam • 1)⁻¹)‖ = 1`;
  - `Real.sqrt (∑ i : Fin 2, 1 / (D i i - lam) ^ 2) = Real.sqrt 2`; and
  - `1 < Real.sqrt 2`.
- **Formalization**:
  - `Optimization.norm_trsResolventStep_le_frobenius_mul` establishes the valid Frobenius upper bound $\|\boldsymbol{\delta}_{\mathbf{x}}(\lambda)\|_2 \le \sqrt{\sum_i (d_i - \lambda)^{-2}}\,\|\mathbf{g}\|_2$ directly, and `Optimization.trsSecular_trsLambdaHigh_nonpos` verifies $g(\lambda_{\mathrm{high}}) \le 0$ for $\lambda_{\mathrm{high}} = |d_{\max}| + \frac{\sqrt{n}\,\|\mathbf{g}\|_2}{r}$.

---

### 4. Sign Convention of the Affine Trust-Region Lagrangians in Section 3.2

- **Source location**: `03_02_analysis.tex` (`arXiv:2401.02012v1`), Section 3.2 (*Affine model*), lines 11–47, equations `(3.11)`–`(3.16)`:
  $$\mathcal{L}_{\rm aff}(\boldsymbol{\delta}_{\mathbf{x}},\lambda) = L(f_{\mathbf{w},b}(\mathbf{x} + \boldsymbol{\delta}_{\mathbf{x}}), y) + \frac{1}{2}\lambda(\|\boldsymbol{\delta}_{\mathbf{x}}\|_2^2 - r^2), \qquad \tilde{\mathcal{L}}_{\rm aff}(\boldsymbol{\delta}_{\mathbf{x}},\lambda) = q(\boldsymbol{\delta}_{\mathbf{x}}) + \frac{1}{2}\lambda(\|\boldsymbol{\delta}_{\mathbf{x}}\|^2 - r^2).$$
- **Note**:
  Line 11 introduces `(3.11)` as a specific case of the inner *maximization* problem `(2.2b)`. In Sections 2.2 (`02_02_robust_optimization.tex`, `(2.3)`) and 3.1 (`03_01_trust_region_subproblem.tex`, `(3.2)`), the paper negates $L$ to convert maximization into minimization, giving Lagrangians $-L + \frac{\lambda}{2}(\|\boldsymbol{\delta}_{\mathbf{x}}\|_2^2 - r^2)$ and $-q + \frac{\lambda}{2}(\|\boldsymbol{\delta}_{\mathbf{x}}\|_2^2 - r^2)$ with $\lambda \ge 0$. In contrast, `(3.11)` and `(3.15)` omit the negation on $L$ (and `(3.12)` and `(3.16)` accordingly write $+\nabla L$ instead of $-\nabla L$, with `(3.16)` also writing $\nabla_{\boldsymbol{\delta}_{\mathbf{x}}} \mathcal{L}$ in place of $\nabla_{\boldsymbol{\delta}_{\mathbf{x}}} \tilde{\mathcal{L}}_{\rm aff}$). Consequently, relative to Sections 2.2 and 3.1, the multiplier $\lambda$ in `(3.11)`–`(3.16)` corresponds to $-\lambda$ (so inner maximization requires $\lambda \le 0$ under `+L`, whereas $\lambda \ge 0$ minimizes `+L`).
- **Formalization**:
  - `Optimization.affineExactLagrangian` and `Optimization.affineQuadLagrangian` in [AffineErrorAnalysis.lean](Papers/arxiv_2401_02012/AffineErrorAnalysis.lean) formalize `(3.11)` and `(3.15)` verbatim (`+L + (λ/2)(‖δ‖² - r²)`).
  - `Optimization.neg_affineExactLagrangian_neg_lam` and `Optimization.neg_affineQuadLagrangian_neg_lam` bridge both definitions under $\lambda \mapsto -\lambda$ to the negated inner-maximization Lagrangians `-L + (λ/2)(‖δ‖² - r²)` of Sections 2.2 and 3.1.
  - Because `(λ/2)(‖δ‖² - r²)` cancels in the gradient difference and `‖-v‖ = ‖v‖`, all gradient-discrepancy and Taylor remainder bounds in [AffineErrorAnalysis.lean](Papers/arxiv_2401_02012/AffineErrorAnalysis.lean) are sign-invariant (`Optimization.norm_affineLagrangian_grad_discrepancy_le` and `Optimization.norm_negAffineLagrangian_grad_discrepancy_le`).

## Source & Attribution

- **Title**: *Fast & Fair: Efficient Second-Order Robust Optimization for Fairness in Machine Learning*
- **Authors**: Allen Minch (Allen Joseph Minch), Hung Anh Vu (Hung Anh Dinh Vu), Anne Marie Warren
- **Project Advisor**: Dr. Elizabeth Newman
- **Copyright**: Copyright © 2024 the author(s) (retained under the Creative Commons license)
- **Source**: [arXiv:2401.02012v1](https://arxiv.org/abs/2401.02012) (`https://arxiv.org/abs/2401.02012`, `arXiv:2401.02012v1`, submitted `2024-01-03`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Deed](https://creativecommons.org/licenses/by/4.0/) (`https://creativecommons.org/licenses/by/4.0/`) and [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode) (`https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Disclaimer of Warranties**: Provided without warranties as set forth in Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications & Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2401_02012/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint. Mathematical definitions, statements, and proofs have been translated and formalized in Lean 4, with Section 3.1.1 bracket/norm-inequality discrepancies and Section 3.2 Lagrangian sign-convention notes documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Formalization Boundary

All theorems are formalized and machine-checked in **Lean 4** (`v4.36.0`) in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

This formalization covers all mathematical definitions, optimization problems, optimality conditions, probabilistic fairness criteria, second-order Trust-Region Subproblem (TRS) spectral bisection and global optimality theorems, affine-logistic Taylor error bounds, Projected Gradient Descent (PGD) projection and fixed-point theorems, Table 1 recorded epoch-time comparisons, and a concrete 2D synthetic threshold witness from the compiled manuscript (`main.tex` through `\end{document}`):

- **Covered mathematically**: Empirical risk and minimax robust risk data-average objectives (omitting the additive outer regularizer $R(\boldsymbol{\theta})$ in Eqs. `(2.1)`–`(2.2a)`, which does not enter the inner optimization or envelope derivations), inner KKT necessity, Fréchet gradient expansion and envelope theorem, linear margin-channel geometry (Section 2.1–2.2, Figure 1), Independence / Separation / Sufficiency fairness criteria, gap metrics, and conditional independence characterizations (Section 2.3), together with supplementary textbook impossibility / trade-off identities from the cited Barocas–Hardt–Narayanan monograph, quadratic TRS formulation, spectral diagonalization, secular monotonicity, pole-free bisection convergence, global constrained optimality in both boundary and interior negative-definite regimes (Section 3.1, Algorithm 1), sharp sigmoid derivative bounds, convexity and rank-1 PSD Hessian of affine logistic loss, third-order Taylor error bounds (Section 3.2, Figure 2), Euclidean closed-ball projection, PGD KKT fixed-point characterization, deterministic sphere rescaling for the Random Perturbation control without Gaussian sampling (Section 3.3), Table 1 recorded epoch-time speedup bounds (Section 4.4), and a concrete 2D synthetic threshold witness (Section 4.1).
- **Experimental boundary**: Deep neural network training loops and empirical runs on the external UCI Adult and LSAC datasets (Sections 4.2–4.3) are represented through general optimization and probabilistic fairness specifications together with the recorded Table 1 epoch-time measurements rather than external dataset file ingestion. Un-`\input`ed `supplement.tex` and template files in the source archive are outside the compiled paper scope.

---

## Mathematical Overview & Module Guide

| Compiled Source Section | Module | Mathematical Content & Key Declarations |
|:--- |:--- |:--- |
| Sections 2.1–2.2, Figure 1 (`02_01_notation.tex`, `02_02_robust_optimization.tex`) | [RobustOptimization.lean](Papers/arxiv_2401_02012/RobustOptimization.lean) | Empirical risk (`empiricalRisk`), smooth ball-constraint equivalences, minimax robust risk (`IsAdversarialMaximizer`, `robustRisk`), inner KKT necessity (`innerAdvLagrangian`, `IsInnerAdvKKT`, `exists_isInnerAdvKKT_of_isAdversarialMaximizer`), Fréchet gradient expansion & envelope theorem (`gradient_comp_perturbation`, `gradient_loss_comp_perturbation_eq_of_kkt`), hyperplane margin-channel theorems (`signedMarginDist`, `abs_signedMarginDist_eq_infDist_hyperplane`, `sign_preserved_outside_margin_channel`, `exists_sign_flip_inside_margin_channel`), and `robustOpt_fin2_witness`. |
| Section 2.3 & Section 4 fairness gaps (`02_03_fairness.tex`, `main.tex` §4) | [FairnessMetrics.lean](Papers/arxiv_2401_02012/FairnessMetrics.lean) | Real conditional probability (`condProbReal`), `SatisfiesIndependence`, `SatisfiesSeparation`, `SatisfiesSufficiency`, group disparity gaps (`independenceGap`, `separationGap`, `sufficiencyGap`), conditional independence characterizations (`satisfiesIndependence_iff_indepFun`, `satisfiesSeparation_iff_condIndep`, `satisfiesSufficiency_iff_condIndep`), supplementary Barocas–Hardt–Narayanan impossibility and trade-off identities (`independence_and_sufficiency_implies_equal_base_rates`, `chouldechova_group_identity`, `separation_and_sufficiency_tradeoff`), and `PMF.toMeasure` witnesses (`fairEnsemble_satisfies_all_three`, `unfairThreshold_gap_reduction_witness`). |
| Section 3.1, Algorithm 1 (`03_01_trust_region_subproblem.tex`) | [TrustRegionSubproblem.lean](Papers/arxiv_2401_02012/TrustRegionSubproblem.lean) | Quadratic TRS model (`trsQuadObj`, `trsQuadLagrangian`), resolvent step (`trsResolventStep`), secular function (`trsSecular`), orthogonal spectral decomposition, Frobenius upper bound (`norm_trsResolventStep_le_frobenius_mul`), upper bracket `trsLambdaHigh`, pole-free lower bracket existence (`exists_trsLambdaLow_gt_trsMaxEig`), unique root (`existsUnique_trsSecular_eq_zero_Ioi`), bisection convergence (`bisectIter`, `tendsto_bisectIter_trsSecular`), global constrained optimality (`trsResolventStep_isGlobalMax_trsQuad`, `trsResolventStep_zero_isGlobalMax_of_negDef`), `trs_fin2_bisection_witness`, and three compiling Section 3.1.1 counterexamples. |
| Section 3.2, Figure 2 (`03_02_analysis.tex`) | [AffineErrorAnalysis.lean](Papers/arxiv_2401_02012/AffineErrorAnalysis.lean) | Sharp sigmoid second-derivative bound (`abs_secondDeriv_sigmoid_le_sharp` `≤ √3 / 18`, `abs_secondDeriv_sigmoid_lt_one_tenth`), strict convexity of `logisticLoss`, convexity, gradient, and rank-1 PSD Hessian of `affineLogisticLoss`, Lagrangian gradient discrepancy and sign-convention bridges (`neg_affineExactLagrangian_neg_lam`, `neg_affineQuadLagrangian_neg_lam`, `norm_affineLagrangian_grad_discrepancy_le` `≤ (√3 / 36) ‖w‖³ ‖δ‖²`, `norm_negAffineLagrangian_grad_discrepancy_le`), third-order Taylor remainder (`abs_affineLogisticLoss_sub_quad_taylor_le` `≤ (√3 / 108) ‖w‖³ ‖δ‖³`), radius scaling (`affineError_secondDeriv_radius_one_tenth_bound`), and `affineLogistic_fin2_witness`. |
| Sections 3.3, 4.1, 4.4, Table 1 (`03_03_other_methods.tex`, `04_01_synthetic_redone.tex`, `04_04_efficiency.tex`) | [ProjectedGradientAndBenchmarks.lean](Papers/arxiv_2401_02012/ProjectedGradientAndBenchmarks.lean) | Euclidean closed-ball projection (`closedBallProj`, `closedBallProj_eq_min_one_div_norm`, `closedBallProj_eq_metricProj`, `lipschitzWith_one_closedBallProj`), PGD iterates and KKT fixed-point equivalence (`pgdAdvStep`, `pgdAdvIter`, `pgdAdvStep_eq_self_iff_kkt_eq`), sphere rescaling (`rescaleToSphere`), Table 1 recorded epoch times and speedup bounds (`syntheticEpochSpeedup_bounds`, `adultEpochSpeedup_bounds`, `lsatEpochSpeedup_bounds`, `tableOne_min_at_smallest_radius`, `tableOne_max_at_large_radii`, `tableOne_rnd_fastest`), and 2D synthetic threshold witness (`synthetic2D_unfair_vs_robust_threshold_witness`). |

---
