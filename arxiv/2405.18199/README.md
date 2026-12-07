# Formalization of `arXiv:2405.18199v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, nonconvex optimization guarantees,
heterogeneous-coordinate separation, and statement discrepancy refutations from Kwangjun Ahn and
Ashok Cutkosky, *"Adam with model exponential moving average is effective for nonconvex
optimization"*.

## Formalization Notes

The notes below record two statement discrepancies identified while formalizing the compiled source
`main_neurips.tex` (`arXiv:2405.18199v2`), together with compiling
Lean 4 counterexamples and amended theorem statements under standard Lean axioms.

### 1. Missing `1 / 2` Factor in the Scale-Free FTRL Quadratic Regularizer

- **Source location**: Section 4, display `\label{ftrl}` and preceding display (`main_neurips.tex`, lines 491–497, `arXiv:2405.18199v2`).
- **Note**: With $\psi_t(\mathbf{z}) = \frac{1}{\eta_t}\|\mathbf{z}\|^2$ and $\eta_t = \frac{D}{\sqrt{\sum_{s=1}^{t-1}\|\mathbf{v}_s\|^2}}$, the equality
  $$\argmin_{\mathbf{z} \in \mathbb{B}_D} \left[\frac{1}{\eta_t}\|\mathbf{z}\|^2 + \sum_{s=1}^{t-1} \langle \mathbf{v}_s, \mathbf{z}\rangle\right] = -\mathrm{clip}_D\!\left(D \frac{\sum_{s=1}^{t-1}\mathbf{v}_s}{\sqrt{\sum_{s=1}^{t-1}\|\mathbf{v}_s\|^2}}\right)$$
  omits a factor of `1 / 2` on the quadratic regularizer $\frac{1}{\eta_t}\|\mathbf{z}\|^2$: differentiating $\frac{A_t}{D}\|\mathbf{z}\|^2 + \langle \mathbf{S}_t, \mathbf{z}\rangle$ yields unconstrained minimizer $-\frac{D}{2 A_t}\mathbf{S}_t$ rather than $-\frac{D}{A_t}\mathbf{S}_t$, whereas replacing $\frac{1}{\eta_t}\|\mathbf{z}\|^2$ by $\frac{1}{2\eta_t}\|\mathbf{z}\|^2$ makes the closed-form clipped update the exact minimizer on $\mathbb{B}_D$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2405_18199.exists_not_isMinOn_without_half_scaleFreeFTRL_finOne` ([`Counterexample.lean`](Papers/arxiv_2405_18199/Counterexample.lean)): on `EuclideanSpace ℝ (Fin 1)` with $D = 1$, $g_s = e_0$, and $t = 2$, `Optimization.scaleFreeFTRL 1 g 2 = -e₀`, whereas the unscaled objective $\sum_{s < 2}\langle g_s, z\rangle + (\sqrt{2}/1)\|z\|^2$ attains its closed-ball minimum at $-(\sqrt{2}/2)e_0$ and `¬ IsMinOn f (Metric.closedBall 0 1) (Optimization.scaleFreeFTRL 1 g 2)`.
  - `Optimization.exists_not_isMinOn_without_half_scaleFreeFTRL` ([`../../PaperLib/Optimization/OnlineConvex/DiscountedFTRL.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/OnlineConvex/DiscountedFTRL.lean)): analogous 1D counterexample on `ℝ` with $D = 1$, $v_s = 1$, and $t = 1$ (unique minimizer `-1 / 2` versus iterate `-1`).
- **Formalized statement**: [`Optimization.isMinOn_scaleFreeFTRLObj`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/OnlineConvex/DiscountedFTRL.lean) proves closed-ball optimality and [`Optimization.scaleFreeFTRLObj_add_norm_sq_le`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/OnlineConvex/DiscountedFTRL.lean) proves the strong-convexity variational inequality for the regularizer `√(∑ s < t, ‖v s‖^2) / (2 * D) * ‖z‖^2`, from which `Optimization.scaleFreeFTRL_regret_le_seven_halves`, `Optimization.scaleFreeFTRL_regret_le`, and `Optimization.discountedFTRL_regret_le` follow.

### 2. Omitted EMA Variance Contribution in Main Stationarity Bounds

- **Source locations**:
  - Section 5, `\label{thm:global}` (`main_neurips.tex`, lines 564–571) and Appendix B.1, `\label{pf:thm:global}` (lines 1035–1055, `arXiv:2405.18199v2`).
  - Section 6.2, `\label{thm:coordinate}` (`main_neurips.tex`, lines 736–743) and Appendix B.2, `\label{pf:thm:coordinate}` (lines 1057–1079, `arXiv:2405.18199v2`).
- **Note**: In Appendix B.1, line 1038 upper-bounds the regularized stationarity by the sum $\mathbb{E}_{t \sim [T]}\|\mathbb{E}_{\mathbf{y}_t}\nabla F(\mathbf{y}_t)\| + \lambda \mathbb{E}_{t \sim [T]}\mathbb{E}_{\mathbf{y}_t}\|\mathbf{y}_t - \overline{\mathbf{x}}_t\|^2$. Line 1045 bounds the second (variance) term by $\frac{12 \lambda D^2}{(1 - \beta)^2} = \frac{3}{4}\varepsilon \le \varepsilon$ (or $\frac{1}{8}\varepsilon$ under the sharp EMA variance constant `2` proved in `averaged_emaVariance_scaleFreeFTRL_le`), and lines 1050–1054 bound the first (gradient-norm) term by $\varepsilon + \frac{G + \sigma}{2C}\varepsilon + \frac{G + \sigma}{2C}\varepsilon = \left(1 + \frac{G + \sigma}{C}\right)\varepsilon$. The conclusion in line 570 and line 1054 drops the variance contribution rather than summing the two terms: under the exact choice of $(\beta, D, T)$ in `\label{thm:global}`, the proof yields $\left(\frac{7}{4} + \frac{G + \sigma}{C}\right)\varepsilon$ (or $\left(\frac{9}{8} + \frac{G + \sigma}{C}\right)\varepsilon$ with sharp variance constant `2`), and similarly `\label{thm:coordinate}` (lines 742 and 1066–1078) drops the $\lambda \mathbb{E}\|\mathbf{y}_t - \overline{\mathbf{x}}_t\|^2$ contribution from $\left(1 + \frac{\|\mathbf{G} + \boldsymbol{\sigma}\|_1}{C}\right)\varepsilon$.
- **Compiling Lean counterexamples** ([`Counterexample.lean`](Papers/arxiv_2405_18199/Counterexample.lean), using [`CounterexampleObjective.lean`](Papers/arxiv_2405_18199/CounterexampleObjective.lean) and [`CounterexampleTrajectory.lean`](Papers/arxiv_2405_18199/CounterexampleTrajectory.lean)):
  - `Papers.arxiv_2405_18199.exists_counterexample_thm_global` and `ce_averaged_regStationNorm_gt`: constructs a smooth ($C^2$, $2$-Hessian-Lipschitz) 1D objective `ceF` on `EuclideanSpace ℝ (Fin 1)` with deterministic oracle `ceStoGrad` (`ν = Measure.dirac ()`), satisfying all fields of `Assump` with $G = \frac{101}{50}$, $\sigma = \frac{1}{100}$, $C = 10^{11}$, $\lambda = 1$, $\varepsilon = 1$, $\Delta = 4 \cdot 10^{11}$, exact $\beta = 1 - (1 / (10C))^2$, exact $D = (1 - \beta)\sqrt{\varepsilon}/(4\sqrt{\lambda})$, and exact integer horizon $T = (1 - \beta)^{-1}\max(4\Delta\sqrt{\lambda}/(\varepsilon^{3/2}), 12C/\varepsilon) = 16 \cdot 10^{35}$, and proves the strict violation
    $$\left(1 + \frac{G + \sigma}{C}\right)\varepsilon < \frac{1}{T}\sum_{k=0}^{T-1}\mathbb{E}\!\left[\|\nabla F(\overline{\mathbf{x}}_{k+1})\|^{[\lambda]}\right].$$
    (A Kolmogorov maximal inequality event `ceGoodEvent` of probability $\ge 1 - 10^{-4}$ keeps the scaled stepsize drift bounded while an oscillating cosine profile forces trough points where the $(1, \cdot)$-regularized stationarity norm exceeds $1.0149$ frequently enough to raise the expectation above $1 + (G + \sigma)/C + 10^{-4}$.)
  - `Papers.arxiv_2405_18199.exists_counterexample_thm_coordinate`: refutes the unadjusted `\label{thm:coordinate}` bound at $d = 1$ using the same objective `ceF`, `ceAssumpCoordinate : AssumpCoordinate ceF 0 ceStoGrad (Measure.dirac ()) Gvec σvec`, and `clippedAdamAlg`.
- **Amended statements**:
  - Under the paper's exact parameters (`T = (1 - β)⁻¹ max(4 Δ √λ / (ε √ε), 12 C / ε)`), [`global_discountedFTRL_stationarity_paper_params`](Papers/arxiv_2405_18199/Global.lean) and [`coordinate_clippedAdam_stationarity_paper_params`](Papers/arxiv_2405_18199/Coordinate.lean) establish the sharp bounds `(9 / 8 + (G + σ) / C) * ε` and `(9 / 8 + l1Norm (Gvec + σvec) / C) * ε`.
  - Tightening only the leading constant in the first branch of `T` from `4` to `8` (or replacing `4` by `8` in `D`'s denominator so the variance contribution is `≤ ε / 8` and the $\Delta$-term is `≤ ε / 2`, leaving `5 / 8 ≤ 1`) recovers the paper's target upper bounds `(1 + (G + σ) / C) * ε` and `(1 + l1Norm (Gvec + σvec) / C) * ε` in [`global_discountedFTRL_stationarity`](Papers/arxiv_2405_18199/Global.lean) and [`coordinate_clippedAdam_stationarity`](Papers/arxiv_2405_18199/Coordinate.lean), preserving the same $O(\cdot)$ asymptotic complexity in `global_discountedFTRL_optimal_complexity` and `coordinate_clippedAdam_optimal_complexity`.

## Source & Attribution

- **Title**: *Adam with model exponential moving average is effective for nonconvex optimization*
- **Author(s)**: Kwangjun Ahn, Ashok Cutkosky
- **Copyright**: Copyright © 2024 Kwangjun Ahn, Ashok Cutkosky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18199 (`arXiv:2405.18199v2`); arXiv cs.LG / math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, main theorems, corollaries, and counterexamples are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no
additional axioms, external hypotheses, or conjectures.

Two statement discrepancies in the compiled source preprint (`main_neurips.tex`, `arXiv:2405.18199v2`) are documented with compiling counterexamples and amended statements in `## Formalization Notes`:
1. The variational FTRL objective in `\label{ftrl}` omits a factor of `1 / 2` in the quadratic regularizer (`Optimization.isMinOn_scaleFreeFTRLObj` proves optimality with the `1 / 2` factor, and `exists_not_isMinOn_without_half_scaleFreeFTRL_finOne` refutes optimality without it).
2. Both main stationarity theorems (`\label{thm:global}` and `\label{thm:coordinate}`) omit the EMA variance contribution from their final `(1 + ... ) ε` sum; under the paper's exact parameters the sharp bound is `(9 / 8 + ... ) ε` (`*_paper_params`), tightening the first branch of `T` from `4` to `8` recovers the exact `(1 + ... ) ε` bound (`global_discountedFTRL_stationarity`, `coordinate_clippedAdam_stationarity`), and `exists_counterexample_thm_global` / `exists_counterexample_thm_coordinate` explicitly refute the unadjusted `(1 + ... ) ε` bound under the paper's exact parameters.

## Section-to-Module Mapping

| Paper Section / Labels | Modules | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 | [`Setting.lean`](Papers/arxiv_2405_18199/Setting.lean) | `Assump`, `exists_nondegenerate_assump`, `admissibleMeasures`, `regStationNorm`, `IsRegStationary`, `norm_gradient_le_two_mul_of_hasLipschitzGrad`, `norm_gradient_le_two_mul_of_hasLipschitzHessian`, `isApproxGoldsteinStationary_of_isRegStationary` |
| Appendix A | [`Setting.lean`](Papers/arxiv_2405_18199/Setting.lean) | `integrable_sub_expMeasure`, `integrable_inner_gradient_expMeasure`, `integral_sub_expMeasure_eq_integral_inner_div` |
| Sec. 3 | [`Trajectory.lean`](Papers/arxiv_2405_18199/Trajectory.lean), [`ConversionBounds.lean`](Papers/arxiv_2405_18199/ConversionBounds.lean) | `o2ncMeasure`, `o2ncPast`, `o2ncPrefix`, `o2ncX`, `o2ncZ`, `o2ncG`, `o2ncXBar`, `emaWeight`, `emaPointMeasure`, `integrable_discountedRegret_o2nc`, `integral_sub_o2ncX_eq_integral_inner` |
| Sec. 3 & Appendix A, Sec. 4.1 | [`Conversion.lean`](Papers/arxiv_2405_18199/Conversion.lean) | `o2ncComparator`, `o2nc_averaged_grad_norm_le`, `integral_emaVariance_o2nc_le`, `integral_emaVariance_o2nc_le_twelve` |
| Sec. 4 | [`PaperLib/Optimization/OnlineConvex/DiscountedFTRL.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/OnlineConvex/DiscountedFTRL.lean) | `Optimization.clipBall`, `Optimization.scaleFreeFTRL`, `Optimization.scaleFreeFTRLObj`, `Optimization.isMinOn_scaleFreeFTRLObj`, `Optimization.scaleFreeFTRL_regret_le_seven_halves`, `Optimization.discountedRegret`, `Optimization.discountedFTRL`, `Optimization.discountedFTRL_regret_le_seven_halves`, `Optimization.discountedFTRL_regret_le` |
| Sec. 5 & Appendix B.1 (`\label{exp:regret_bound}`, Sec. 5.2.1–5.2.2) | [`Global.lean`](Papers/arxiv_2405_18199/Global.lean) | `scaleFreeFTRLAlg`, `integral_discountedRegret_scaleFreeFTRL_le_sqrt_sub`, `averaged_emaVariance_scaleFreeFTRL_le`, `global_discountedFTRL_stationarity_paper_params`, `global_discountedFTRL_stationarity`, `global_discountedFTRL_optimal_complexity`, `global_discountedFTRL_smooth_complexity`, `global_discountedFTRL_hessian_smooth_complexity`, `global_discountedFTRL_unknown_params_complexity` |
| Sec. 6.2 & measurability | [`Stationarity.lean`](Papers/arxiv_2405_18199/Stationarity.lean) | `l1Norm`, `regStationNormL1`, `IsRegStationaryL1`, `regStationNormL1_le_sqrt_mul_regStationNorm`, `isRegStationaryL1_of_isRegStationary`, `upperSemicontinuous_regStationNorm_of_wellBehaved`, `measurable_regStationNorm_of_wellBehaved`, `upperSemicontinuous_regStationNormL1_of_wellBehaved`, `measurable_regStationNormL1_of_wellBehaved` |
| Sec. 6 & Appendix A | [`CoordinateConversion.lean`](Papers/arxiv_2405_18199/CoordinateConversion.lean) | `AssumpCoordinate`, `AssumpCoordinate.toAssump`, `exists_nondegenerate_assumpCoordinate`, `o2ncCoordComparator`, `o2nc_averaged_grad_l1Norm_le_sharp`, `o2nc_averaged_grad_l1Norm_le` |
| Sec. 6.1–6.3 & Appendix B.2 | [`Coordinate.lean`](Papers/arxiv_2405_18199/Coordinate.lean) | `clippedAdam`, `clippedAdam_const_smul`, `clippedAdamAlg`, `clippedAdamAlg_diag_smul`, `integral_discountedRegret_clippedAdam_le_sqrt_sub`, `averaged_emaVariance_clippedAdam_le`, `coordinate_clippedAdam_stationarity_paper_params`, `coordinate_clippedAdam_stationarity`, `coordinate_clippedAdam_optimal_complexity`, `global_via_two_stationary_optimal_complexity`, `coordinate_vs_global_sparse_separation` |
| Counterexamples for `\label{ftrl}`, `\label{thm:coordinate}` | [`CounterexampleObjective.lean`](Papers/arxiv_2405_18199/CounterexampleObjective.lean), [`CounterexampleTrajectory.lean`](Papers/arxiv_2405_18199/CounterexampleTrajectory.lean), [`Counterexample.lean`](Papers/arxiv_2405_18199/Counterexample.lean) | `exists_not_isMinOn_without_half_scaleFreeFTRL_finOne`, `ce_averaged_regStationNorm_gt`, `exists_counterexample_thm_global`, `exists_counterexample_thm_coordinate` |
| Root export | [`../arxiv-2405.18199.lean`](Papers/arxiv_2405_18199/) | Publicly exports all eleven formalization submodules |
