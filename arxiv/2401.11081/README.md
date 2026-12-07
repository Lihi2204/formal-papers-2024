# Learning from Aggregate responses: Instance Level versus Bag Level Loss Functions (`arXiv:2401.11081v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Learning from Aggregate responses: Instance Level versus Bag Level Loss Functions*
- **Author(s)**: Adel Javanmard, Lin Chen, Vahab Mirrokni, Ashwinkumar Badanidiyuru, Gang Fu
- **Copyright**: Copyright © 2024 Adel Javanmard, Lin Chen, Vahab Mirrokni, Ashwinkumar Badanidiyuru, Gang Fu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.11081 (`arXiv:2401.11081v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of every mathematical definition, lemma, theorem, and corollary in `arXiv:2401.11081v1`, proven entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `Matrix (Fin n) (Fin d) ℝ`, `TauCeti.Probability.stdGaussianMatrix`, `MeasureTheory.TendstoInMeasure`, Marchenko–Pastur companion Stieltjes limits, Wishart minimum-eigenvalue tail bounds, quadratic-form concentration, and Laplace differential privacy).

All declarations live strictly in `namespace Papers.arxiv_2401_11081` and are exported via [Papers/arxiv-2401.11081.lean](Papers/arxiv_2401_11081/). Numerical experiment plots in Section 5 (`Sections/Numerical_Experiments.tex`, Figure 1, and Figure 2) are non-theorem empirical/curve visualizations outside the formalized claims.

Two discrepancies found in the compiled text of `arXiv:2401.11081v1`—the missing $(2mk)^{-1}$ normalization factor in Equation (3) and the unclipped mean typo / symmetric clipping factor of $2$ in Algorithm 1 and Lemma 4.2—are formalized alongside their counterexamples and repaired counterparts in [Errata.lean](Papers/arxiv_2401_11081/Errata.lean) and documented in [Formalization Notes](#formalization-notes). In addition, `thm_main`, `thm_main_risk`, `thm_main_bias_unbiased`, `thm_DP`, and `thm_DP_calibrated` assume $k < \psi$ when $\rho = 0$, bag-level asymptotic risk statements (`corollary_bagEstimator`, `lemma_comparison_asymptoticRisk_iff`, `lemma_comparison_prob_instance_le_bag`, and `lemma_comparison_prob_bag_lt_instance`) assume the strict open interior $k < \psi$ so that $\frac{\sigma^2}{\psi / k - 1}$ is finite and well-defined away from the boundary divergence at $\psi = k$, and `lemma_comparison_asymptoticRisk_iff`, `lemma_comparison_prob_instance_le_bag`, and `lemma_comparison_prob_bag_lt_instance` assume $\sigma \neq 0$ so that the signal-to-noise ratio is well-defined.

## Module Map

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| [Defs.lean](Papers/arxiv_2401_11081/Defs.lean) | Sections 2–4, App. B | `IsBagPartition`, `canonicalBagPartition`, `bagLevelLoss`, `instanceLevelLoss`, `withinBagPenalty`, `interpolatingLoss`, `interpolatingEstimator`, `conditionalRisk`, `conditionalBias`, `conditionalVar`, `IsProportionalAsymptoticRegime`, `IsBiasFixedPoint`, `IsVarFixedPoint`, `IsLabelDP`, `labelDPMechanism`, `calibratedLabelDPMechanism` |
| [Regularization.lean](Papers/arxiv_2401_11081/Regularization.lean) | Lemmas 2.1, 2.2; Eq. (5) | `instanceLevelLoss_sqLoss_eq_add_withinBagPenalty`, `instanceLevelLoss_le_bagLevelLoss_add_half_mul_withinBagPenalty`, `bagLevelLoss_le_instanceLevelLoss_of_convex`, `isMinOn_interpolatingLoss_linear_iff`, `conditionalRisk_eq_add_bias_var`, `bagEstimator_eq_instanceEstimator_of_bagSize_one` |
| [FixedPoints.lean](Papers/arxiv_2401_11081/FixedPoints.lean) | Theorem 2.5, App. B.1 | `existsUnique_nonneg_biasFixedPoint`, `existsUnique_isVarFixedPoint`, `biasFixedPoint`, `varFixedPointV`, `varFixedPointU`, `bias_limit_identity_of_fixedPoints` |
| [MinimaxAndComparison.lean](Papers/arxiv_2401_11081/MinimaxAndComparison.lean) | App. B.1; Cor. 3.1; Lem. 3.2 | `asymptoticBiasFormula_eq_minimax_etaSq`, `varFixedPointV_rho_zero`, `varFixedPointV_rho_one`, `biasFixedPoint_rho_one`, `snrThreshold`, `asymptoticInstanceRisk_le_bagRisk_iff_modelSNR_le` |
| [WishartAndBlocks.lean](Papers/arxiv_2401_11081/WishartAndBlocks.lean) | App. B.1–B.2 | `tendstoInMeasure_const_of_fast_subseq`, `tendstoInMeasure_avg_of_identDistrib_on_goodEvent`, `exists_orthogonal_bagBlockBasis`, `exists_wishart_quadratic_floor`, `posDef_quadWeight_of_quadFloor` |
| [ResolventTraceLimits.lean](Papers/arxiv_2401_11081/ResolventTraceLimits.lean) | App. B.2 (MP & Sherman–Morrison) | `tendstoInMeasure_trace_inv_quadWeight`, `tendstoInMeasure_mul_trace_sq_inv_quadWeight`, `diagWeight_row0_limits`, `tendstoInMeasure_dotProduct_mulVec_sub_trace` |
| [VarianceAsymptotics.lean](Papers/arxiv_2401_11081/VarianceAsymptotics.lean) | Lemma B.2 | `lemma_var_quadratic_tendstoInMeasure`, `tendstoInMeasure_frobenius_interpEstimatorMatrix` |
| [BiasAsymptotics.lean](Papers/arxiv_2401_11081/BiasAsymptotics.lean) | Lemma B.1 | `lemma_bias_col0_tendstoInMeasure`, `lemma_bias_frobenius_tendstoInMeasure` |
| [MainTheorem.lean](Papers/arxiv_2401_11081/MainTheorem.lean) | Theorem 2.5, Cor. 3.1, Lem. 3.2 | `thm_main`, `thm_main_iid`, `corollary_bagEstimator`, `corollary_instanceEstimator`, `lemma_comparison_bagSize_one`, `lemma_comparison_asymptoticRisk_iff`, `lemma_comparison_prob_instance_le_bag`, `lemma_comparison_prob_bag_lt_instance`, `exists_joint_nondegenerate_model` |
| [LabelPrivacy.lean](Papers/arxiv_2401_11081/LabelPrivacy.lean) | Def. 4.1, Alg. 1, Lemma 4.2 | `sum_abs_clippedBagMean_sub_le`, `isLabelDP_calibratedLabelDPMechanism`, `isLabelDP_labelDPMechanism_two_mul`, `isLabelDP_labelDPMechanism_of_nonneg`, `isLabelDP_calibrated_dpInterpolatingEstimator`, `isLabelDP_dpInterpolatingEstimator` |
| [DifferentialPrivacyRisk.lean](Papers/arxiv_2401_11081/DifferentialPrivacyRisk.lean) | Theorem 4.3 | `thm_DP_of_frobenius`, `thm_DP_calibrated_of_frobenius`, `thm_DP`, `thm_DP_calibrated` |
| [Errata.lean](Papers/arxiv_2401_11081/Errata.lean) | Eq. (3), Alg. 1, Lemma 4.2 | `literalEq3Penalty`, `exists_counterexample_literalEq3Penalty`, `unclippedLabelDPMechanism`, `not_isLabelDP_unclippedLabelDPMechanism`, `not_isLabelDP_labelDPMechanism` |

## Verification

Verified on the checked-in `HEAD` commit with:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2401_11081'`
- `lake exe axioms --module 'Papers.arxiv_2401_11081'`

## Formalization Notes

Two compiled statements in `ICLR.tex` (`arXiv:2401.11081v1`) are false as written under the paper's standing assumptions. Both are counterexemplified on genuine domain carriers in [Errata.lean](Papers/arxiv_2401_11081/Errata.lean) and paired with sharp repairs below.

### 1. Missing Normalization Factor $(2 m k)^{-1}$ in Equation (3) (Lemma 2.1)

- **Compiled location**: `ICLR.tex` lines 165–167 (Equation (3) in Lemma 2.1), supported by Appendix A.1 lines 385, 396, and Equation (11) (line 400).
- **Statement as printed**: Equation (3) defines
  $$\mathcal{R}(\theta) := \frac{1}{k} \sum_{a=1}^m \sum_{i, j \in B_a} \bigl(f_\theta(x_i) - f_\theta(x_j)\bigr)^2,$$
  and Lemma 2.1 asserts $\mathcal{L}_{\mathrm{ins}}(\theta) = \mathcal{L}_{\mathrm{bag}}(\theta) + \mathcal{R}(\theta)$.
- **Issue**: In Appendix A.1 (`ICLR.tex:385`), the within-bag variance term carries an outer factor $\frac{1}{m k}$, and the ordered-pair variance identity requires an additional $\frac{1}{2}$ factor:
  $$\sum_{i \in B_a} \bigl(g(x_i) - \bar{g}_a\bigr)^2 = \frac{1}{2 k} \sum_{i, j \in B_a} \bigl(g(x_i) - g(x_j)\bigr)^2$$
  rather than $\frac{1}{k} \sum_{i, j \in B_a} (g(x_i) - g(x_j))^2$ (`ICLR.tex:400`). Multiplying $\frac{1}{m k}$ by $\frac{1}{2 k}$ gives prefactor $\frac{1}{2 m k^2}$, so the printed formula omits $\frac{1}{2 m k}$ and overestimates the exact penalty by a factor of $2 m k$.
- **Counterexample (`Errata.lean`)**: `literalEq3Penalty_eq_mul_withinBagPenalty` proves $\mathcal{R}_{\mathrm{eq3}}(\theta) = 2 m k \cdot \mathcal{R}(\theta)$, and `exists_counterexample_literalEq3Penalty` constructs an explicit linear-regression instance on `EuclideanSpace ℝ (Fin 1)` with $m = 2$ bags of size $k = 2$ ($n = 4$, `canonicalBagPartition 2 2`) and nonzero parameter $\theta \neq 0$ where `instanceLevelLoss = bagLevelLoss + withinBagPenalty` holds while `instanceLevelLoss < bagLevelLoss + literalEq3Penalty`.
- **Sharp repair**: Define
  $$\mathcal{R}(\theta) := \frac{1}{2 m k^2} \sum_{a=1}^m \sum_{i, j \in B_a} \bigl(f_\theta(x_i) - f_\theta(x_j)\bigr)^2,$$
  formalized as `withinBagPenalty` in [Defs.lean](Papers/arxiv_2401_11081/Defs.lean) and verified in `instanceLevelLoss_sqLoss_eq_add_withinBagPenalty` ([Regularization.lean](Papers/arxiv_2401_11081/Regularization.lean)). Note that with this corrected $\mathcal{R}(\theta)$, Lemma 2.2 (`ICLR.tex:185`) also holds in the sharper form $\mathcal{L}_{\mathrm{ins}}(\theta) \le \mathcal{L}_{\mathrm{bag}}(\theta) + \frac{C}{2}\mathcal{R}(\theta)$ (`instanceLevelLoss_le_bagLevelLoss_add_half_mul_withinBagPenalty`).

### 2. Unclipped Bag Mean and Clipping Diameter Sensitivity Factor in Algorithm 1 and Lemma 4.2

- **Compiled location**: `ICLR.tex` lines 328–329 (Algorithm 1), lines 341–343 (Lemma 4.2), and Appendix B lines 448–454.
- **Statements as printed**:
  1. Algorithm 1 clips $y_i^c \leftarrow \max(\min(y_i, C\sqrt{\log n}), -C\sqrt{\log n})$ at line 325, then writes $\bar{y}_a \leftarrow \frac{1}{k}\sum_{i \in B_a} y_i$ (unclipped $y_i$) at line 328 and adds $z_a \sim \mathrm{Laplace}\bigl(\frac{C\sqrt{\log n}}{k \varepsilon}\bigr)$ at line 329.
  2. Lemma 4.2 asserts that Algorithm 1 is $\varepsilon$-label DP on $\mathbb{R}^n$, based on the claim $\Delta f := \frac{C\sqrt{\log n}}{k}$ at line 448.
- **Issues**:
  1. Using unclipped $y_i$ at line 328 makes the bag-mean sensitivity unbounded on $\mathbb{R}^n$, so `unclippedLabelDPMechanism` violates $\varepsilon$-label DP for every $C > 0$ and $\varepsilon > 0$.
  2. Even after replacing $y_i$ with $y_i^c \in [-C\sqrt{\log n}, C\sqrt{\log n}]$ (`labelDPMechanism`), changing a single label inside $[-C\sqrt{\log n}, C\sqrt{\log n}]$ changes its bag mean by up to the interval diameter $\frac{2 C\sqrt{\log n}}{k}$ rather than $\frac{C\sqrt{\log n}}{k}$. On $\mathbb{R}^n$, Laplace noise of scale $b = \frac{C\sqrt{\log n}}{k\varepsilon}$ fails `IsLabelDP _ ε` whenever $C, \varepsilon > 0$.
- **Counterexamples (`Errata.lean`)**: `not_isLabelDP_unclippedLabelDPMechanism` and `not_isLabelDP_labelDPMechanism` construct explicit label-adjacent datasets on `canonicalBagPartition 1 2` showing that both mechanisms violate `IsLabelDP _ ε` for all $C > 0$ and $\varepsilon > 0$.
- **Sharp repairs ([LabelPrivacy.lean](Papers/arxiv_2401_11081/LabelPrivacy.lean), [DifferentialPrivacyRisk.lean](Papers/arxiv_2401_11081/DifferentialPrivacyRisk.lean))**:
  - Replace $y_i$ with $y_i^c$ in Algorithm 1 line 328 (`clippedBagMean`).
  - With scale $b = \frac{C\sqrt{\log n}}{k\varepsilon}$ (`labelDPMechanism`), Algorithm 1 satisfies tight $2\varepsilon$-label DP on $\mathbb{R}^n$ (`isLabelDP_labelDPMechanism_two_mul`, `isLabelDP_dpInterpolatingEstimator`), and satisfies $\varepsilon$-label DP when responses are restricted to $\mathbb{R}_{\ge 0}^n$ (`isLabelDP_labelDPMechanism_of_nonneg`). Under this scale $b$, Theorem 4.3 (Equation (10)) holds verbatim with limiting rescaled risk $\frac{2 C^2}{k \varepsilon^2 v_*}$ (`thm_DP`).
  - Calibrating the Laplace scale to $b' = \frac{2 C\sqrt{\log n}}{k\varepsilon}$ (`calibratedLabelDPMechanism`) yields exact $\varepsilon$-label DP on all of $\mathbb{R}^n$ (`isLabelDP_calibratedLabelDPMechanism`, `isLabelDP_calibrated_dpInterpolatingEstimator`), with corresponding asymptotic rescaled risk $\frac{8 C^2}{k \varepsilon^2 v_*}$ (`thm_DP_calibrated`).
