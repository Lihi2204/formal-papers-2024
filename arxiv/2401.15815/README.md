# Success probability of the $L_0$-regularized box-constrained Babai point and column permutation strategies

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Boundary case $p = \frac{2M}{2M+1}$ in Lemma 4(4) (Section 4.4 and Appendix proof of Lemma 4 in `arXiv:2401.15815v1`)**:
   - **Source statement**: Under the paper's standing parameter assumption $0 < p \le \frac{2M}{2M+1}$, Lemma 4(4) states that when $M \ge 2$, for every $i = 1, \dots, M-1$, $F''(\zeta)$ is continuous on $(\ln \gamma^{(i-1)}, \ln \gamma^{(i)})$ (with $\ln \gamma^{(0)} := -\infty$ and $\ln \gamma^{(M)} := \infty$) and satisfies
     $$\lim_{\zeta \to \ln\gamma^{(i)-}} F''(\zeta) < \lim_{\zeta \to \ln\gamma^{(i)+}} F''(\zeta),$$
     where $\gamma^{(i)} = \sqrt{\frac{\bar{\lambda}}{4(M-i)^2 - 1}}$ and $\bar{\lambda} = \ln\frac{1-p}{p/(2M)}$.
   - **Boundary discrepancy**: At the upper endpoint $p = \frac{2M}{2M+1}$, one has $\frac{1-p}{p/(2M)} = 1$, so $\lambda^* = 0$ and $\bar{\lambda} = 0$. Consequently $\gamma^{(i)} = 0$ for every $i = 1, \dots, M-1$, the finite real points $\ln \gamma^{(i)}$ do not exist ($\ln \gamma^{(i)} = -\infty$), and $F(\zeta) = \ln \rho(e^\zeta)$, where $\rho(e^\zeta) = \frac{1}{2M+1}\bigl(1 + 2(M-1)\operatorname{erf}(e^\zeta) + 2\operatorname{erf}(e^\zeta/2)\bigr)$, is smooth across all of $\mathbb{R}$, so $F''(\zeta)$ is globally continuous on $(-\infty, \infty)$ with equal left and right limits at every point.
   - **Counterexample and formalization**:
     - Counterexample at $M = 2$, $p = 4/5 = \frac{2M}{2M+1}$, $\sigma = 1$, $i = 1$: `Papers.arxiv_2401_15815.lemma4_part4_boundary_counterexample` in `Papers/arxiv_2401_15815/LogConvexityAndLLLP.lean`.
     - Repaired sharp statements under the strict interior condition $0 < p < \frac{2M}{2M+1}$ (where $\bar{\lambda} > 0$ and $0 < \gamma^{(1)} < \cdots < \gamma^{(M-1)}$): `Papers.arxiv_2401_15815.continuousOn_logRhoExpSecondDeriv_interval` and `Papers.arxiv_2401_15815.tendsto_logRhoExpSecondDeriv_nhdsLT_lt_nhdsGT` in `Papers/arxiv_2401_15815/LogConvexityAndLLLP.lean`.

## Source & Attribution

- **Title**: *Success probability of the $L_0$-regularized box-constrained Babai point and column permutation strategies*
- **Authors**: Xiao-Wen Chang, Yingzi XU
- **Archive Identifier**: `arXiv:2401.15815v1` (<https://arxiv.org/abs/2401.15815>)
- **Copyright & License**: Copyright (c) 2024 the author(s), licensed under the Creative Commons Attribution 4.0 International License (CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Adaptation Notice**: This Lean 4 formalization is an AI-generated adaptation in which the mathematical definitions, theorem statements, and proofs of `arXiv:2401.15815v1` have been translated and formalized in Lean 4; no endorsement by the original authors is implied.

## Scope

This formalization covers all theoretical definitions, lemmas, propositions, theorems, and corollaries in **Sections 2–6** of `arXiv:2401.15815v1`, proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Problem formulation & regularized Babai point)**: $L_0$-regularized box-constrained integer least squares ($L_0$-RBILS), equivalence between maximum a posteriori (MAP) estimation and $L_0$-RBILS minimization, QR-reduced problem equivalence, and the closed-form $L_0$-regularized Babai point `babaiRB`.
- **Section 3 (Success probability formula)**: Piecewise interval threshold characterization (Lemma 1), exact product-of-error-functions formula for $P^{\mathrm{RB}}(R)$ and $P^{\mathrm{BB}}(R)$ (Theorem 1), and limiting behavior as $r_{k,k} \to 0^+$ and $r_{k,k} \to \infty$ (Corollary 1).
- **Section 4 (Optimality, monotonicity & geometric-mean bound)**: Differentiability with respect to $r_{k,k}$ and continuity with respect to $\lambda$ and $p$ (Lemmas 2–3), global optimality of the MAP regularization parameter $\lambda^* = \sigma^2 \ln\frac{1-p}{p/(2M)}$ (Theorem 2), strict monotonicity in diagonal entries $r_{k,k}$ (Theorem 3), strict monotonicity and upper bounds on the success probability ratio $P^{\mathrm{RB}}(R)/P^{\mathrm{BB}}(R)$ as a function of $p$ (Theorem 4 and Corollary 2), derivative, asymptotic, piecewise continuity, jump, and convexity/concavity properties of $F(\zeta) = \ln \rho_{\lambda^*}(\sqrt{2} e^\zeta)$ (Lemma 4 in Section 4.4; see `## Formalization Notes` for the boundary refinement $0 < p < 2M/(2M+1)$ in Lemma 4(4)), and geometric-mean bounds on $P^{\mathrm{RB}}(R)$ (Theorem 5 in Section 4.4).
- **Section 5 (LLL-P column-permutation bounds)**: Monotonicity of pairwise factor products $\Phi(\gamma, \beta)$ (Lemma 5), adjacent Lovász-violating swap bounds (Lemma 6), and upper/lower bounds on the success probability after LLL-P reduction (Theorem 6).
- **Section 6 (Column permutation strategies)**: Equivalence between the largest success probability (LSP) and V-BLAST permutation strategies (Section 6.1), greedy success probability (GSP) monotonic improvement (Section 6.2), and the mixed success probability (MSP) strategy guaranteeing non-decreasing $P^{\mathrm{RB}}(R)$ (Section 6.3).

Numerical simulations and figures in Section 7 are empirical evaluations and are outside the formalization scope.

## Module Organization

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2401_15815/Model.lean` | `constellation`, `lambdaStar`, `l0RbilsObj`, `map_maximizer_iff_l0Rbils_minimizer`, `l0RbilsObj_qr_minimizer_iff`, `babaiRB`, `babaiRB_coord_optimal`, `babaiRB_zero_eq_babaiBB` |
| Section 3 | `Papers/arxiv_2401_15815/SuccessProbability.lean` | `alphaKj_ge_one_of_lt_jIndex`, `alphaKj_jIndex_le_one`, `alphaKj_lt_neg_one_of_gt_jIndex` (Lemma 1), `babaiRB_successProb_eq`, `babaiBB_successProb_eq` (Theorem 1), `tendsto_rhoRB_zero`, `tendsto_rhoRB_atTop` (Corollary 1) |
| Sections 4.1–4.3 | `Papers/arxiv_2401_15815/OptimalityAndMonotonicity.lean` | `hasDerivAt_rhoRB_rkk` (Lemma 2), `continuousOn_rhoRB_lam`, `continuousOn_rhoRB_p` (Lemma 3), `successProbRB_le_lambdaStar`, `successProbRB_lt_lambdaStar`, `successProbRB_lambdaStar_ge_successProbBB` (Theorem 2), `successProbRB_strictMono_diag`, `successProbBB_strictMono_diag` (Theorem 3), `strictAntiOn_successProb_ratio_p` (Theorem 4), `successProb_ratio_lt_inv_prod_erf` (Corollary 2) |
| Section 4.4 | `Papers/arxiv_2401_15815/LogConvexityAndLLLP.lean` | `continuous_logRhoExpDeriv` (Lemma 4(1)), `tendsto_logRhoExpSecondDeriv_atBot`/`_atTop` (Lemma 4(2)), `continuous_logRhoExpSecondDeriv_one` (Lemma 4(3)), `continuousOn_logRhoExpSecondDeriv_interval`, `tendsto_logRhoExpSecondDeriv_nhdsLT_lt_nhdsGT` (Lemma 4(4)), `lemma4_part4_boundary_counterexample` |
| Section 4.4 | `Papers/arxiv_2401_15815/GeometricMeanBound.lean` | `strictConvexOn_logRhoExp_Iic_log_muOne`, `strictConcaveOn_logRhoExp_Ici_log_muTwo` (Lemma 4(5)), `successProbRB_ge_geomMean_pow`, `successProbRB_le_geomMean_pow`, `successProbRB_eq_geomMean_pow_iff` (Theorem 5) |
| Section 5 | `Papers/arxiv_2401_15815/LLLPBounds.lean` | `strictAntiOn_phiPair_left`/`_right` (Lemma 5), `lll_adjSwap_successProbRB_ge`/`_le`/`_eq_iff` (Lemma 6), `lllPermReduce_successProbRB_ge`/`_le`/`_eq_iff`, `permutedBabaiRB_lllPermReduce_successProb_ge`/`_le` (Theorem 6) |
| Section 6 | `Papers/arxiv_2401_15815/PermutationStrategies.lean` | `permutedBabaiRB_successProb_eq`, `lspPerm_eq_vblastPerm` (Section 6.1), `permutedBabaiRB_gspPerm_successProb_ge` (Section 6.2), `permutedBabaiRB_mspPerm_successProb_ge` (Section 6.3) |
| Shared QR / LLL-P | `PaperLib/NumericalAnalysis/LinearAlgebra/ColumnPermutedQR.lean` | `Matrix.IsUpperTriangularPosDiag`, `Matrix.qrPermOrth`, `Matrix.qrPermFactor`, `Matrix.givensReflect`, `Matrix.min_diag_adjSwap_lt`, `Matrix.max_diag_adjSwap_lt` |
| Shared QR / LLL-P | `PaperLib/NumericalAnalysis/LinearAlgebra/LovaszPermReduction.lean` | `Matrix.IsLovaszReduced`, `Matrix.qrLllPotential`, `Matrix.lllPermReduce`, `Matrix.lllPermTrace`, `Matrix.isLovaszReduced_qrPermFactor_lllPermReduce`, `Matrix.lllPermReduce_diag_bounds` |
| Root Export | `Papers/arxiv_2401_15815.lean` | Re-exports all paper modules in `namespace Papers.arxiv_2401_15815` |
