# Decision theory via model-free generalized fiducial inference (`arXiv:2405.10458v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Decision theory via model-free generalized fiducial inference* by Jonathan P. Williams and Yang Liu (`arXiv:2405.10458v1`, `manuscript_mfgf_risk.tex`).

## Formalization Notes

Reference source: `manuscript_mfgf_risk.tex` (`arXiv:2405.10458v1`, submitted 2024-05-16).

### Note

#### 1. Sample-size threshold in Theorem 3.2 (`thm:consistency_uniform`, Section 3.1)

- **Compiled source statement**: Theorem 3.2 (`thm:consistency_uniform` in `manuscript_mfgf_risk.tex:284-289`, Section 3.1) states that under the uniform convergence property (`def:ucp`, `manuscript_mfgf_risk.tex:275-281`, witness function $g$), for every $\varepsilon > 0$, $\alpha > 0$, and all
  $$n \ge \max\{g(\varepsilon, \alpha), \, 3M/\varepsilon - 1\},$$
  one has
  $$\mathsf{P}\Big\{\sup_{\vartheta \in \Theta} |\mathsf{R}_\mu(\vartheta) - \mathsf{R}(\vartheta)| > \varepsilon\Big\} < \alpha.$$
- **Note**: In the triangle-inequality decomposition of Theorem 3.1 (`thm:consistency_pointwise`, `manuscript_mfgf_risk.tex:222-228`),
  $$|\mathsf{R}_\mu(\vartheta) - \mathsf{R}(\vartheta)| \le \Big|\mathsf{R}_\mu(\vartheta) - \frac{n\mathsf{R}_n(\vartheta)}{n+1}\Big| + \frac{\mathsf{R}_n(\vartheta)}{n+1} + |\mathsf{R}_n(\vartheta) - \mathsf{R}(\vartheta)|,$$
  the condition $n \ge 3M/\varepsilon - 1$ bounds each of the first two terms uniformly by $M/(n+1) \le \varepsilon/3$, leaving a remaining error budget of $\varepsilon - 2\varepsilon/3 = \varepsilon/3$ for $\sup_{\vartheta \in \Theta} |\mathsf{R}_n(\vartheta) - \mathsf{R}(\vartheta)|$. Consequently, applying the uniform convergence property (`def:ucp`) requires $n \ge g(\varepsilon/3, \alpha)$ rather than $n \ge g(\varepsilon, \alpha)$. When $n$ only satisfies $n \ge \max\{g(\varepsilon, \alpha), 3M/\varepsilon - 1\}$, the empirical risk deviation $|\mathsf{R}_n(\vartheta) - \mathsf{R}(\vartheta)|$ can lie strictly between $2\varepsilon/3$ and $\varepsilon$ with positive probability while $M/(n+1) \approx \varepsilon/3$, pushing $|\mathsf{R}_\mu(\vartheta) - \mathsf{R}(\vartheta)|$ above $\varepsilon$.
- **Lean counterexample**: `Papers.arxiv_2405_10458.not_uniform_consistency_at_unadjusted_epsilon` in [`Papers/arxiv_2405_10458/Validation.lean`](Papers/arxiv_2405_10458/Validation.lean) instantiates $[a, b] = [0, 1]$, $\Theta = \{\vartheta_0\}$, convex nonnegative loss $\ell(\vartheta_0, y) = y$ (so $M = 1$), and the atomless continuous uniform distribution $\mathsf{P}_0 = \mathrm{Uniform}[0, 1/5]$ supported on $[0, 1]$, together with a valid uniform convergence witness function $g$ for $(\mathsf{P}_0, \ell)$, $\varepsilon = 1/9$, $\alpha = (1/20)^{26}/2$, and $n = 26 = \max\{g(\varepsilon, \alpha), 3M/\varepsilon - 1\}$, proving $\mathsf{P}_0^n\{\sup_\vartheta |\mathsf{R}_\mu(\vartheta) - \mathsf{R}(\vartheta)| > \varepsilon\} \ge (1/20)^{26} > \alpha$.
- **Formalized statement**: `Papers.arxiv_2405_10458.measureReal_iSup_abs_dhUpperRisk_sub_trueRisk_gt_lt` (and its credal-upper-risk wrapper `measureReal_iSup_abs_mfgfCredalUpperRisk_sub_trueRisk_gt_lt`) in [`Papers/arxiv_2405_10458/Consistency.lean`](Papers/arxiv_2405_10458/Consistency.lean) proves the bound under the threshold
  $$n \ge \max\{g(\varepsilon / 3, \alpha), \, 3M / \varepsilon - 1\} \quad (n \ge 1).$$

## Source & Attribution

- **Title**: *Decision theory via model-free generalized fiducial inference*
- **Author(s)**: Jonathan P Williams, Yang Liu
- **Copyright**: Copyright © 2024 Jonathan P Williams, Yang Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10458 (`arXiv:2405.10458v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, identities, nonasymptotic concentration bounds, and consistency theorems in Sections 2–4 of `manuscript_mfgf_risk.tex` (`arXiv:2405.10458v1`, submitted 2024-05-16) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. Section 4's empirical Monte Carlo simulation plots (Figure 2, 1000 replications of truncated normal samples) are numerical experiments rather than formal theorems, while Section 4's analytical squared-error risk minimization property on `[-3, 3]` is proved in `Papers/arxiv_2405_10458/Validation.lean`.

A minor tolerance-scaling discrepancy in the sample-size threshold of Theorem 3.2 (`thm:consistency_uniform`, `manuscript_mfgf_risk.tex:284-289`, requiring $g(\varepsilon/3, \alpha)$ in place of $g(\varepsilon, \alpha)$) is documented with a compiling counterexample and proved repair in `## Formalization Notes`.

## Module Overview

All declarations live in `namespace Papers.arxiv_2405_10458` across the modules in [`Papers/arxiv_2405_10458/`](Papers/arxiv_2405_10458/):

| Paper Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 (`model_free_dge`), Sec. 3.1 (Dempster–Hill setup) | [`Nonconformity.lean`](Papers/arxiv_2405_10458/Nonconformity.lean) | `IsSymmetricNonconformity`, `leaveOneOutScore`, `isExchangeable_leaveOneOutScore`, `isExchangeable_leaveOneOutScore_pi`, `mfgfRank`, `measureReal_mfgfRank_eq_of_isExchangeable`, `dhNonconformity`, `measureReal_mfgfRank_dhNonconformity_pi` |
| Sec. 2 (`imprecise_gf`, `eq:focal_pt_prob`, `def:gf_transducer`) | [`FocalCoverage.lean`](Papers/arxiv_2405_10458/FocalCoverage.lean) | `mfgfFocalSet`, `mfgfFocalSet_eq_setOf_isMinOn_abs_rank`, `mfgfPredictionSet`, `mfgfThreshold`, `measureReal_mem_mfgfPredictionSet_eq`, `measureReal_mem_mfgfPredictionSet_ge`, `mfgfAuxMeasure`, `gfTransducer`, `gfTransducer_eq_of_rank`, `mem_mfgfPredictionSet_iff_gfTransducer` |
| Sec. 2 (`eq:precise_prob`), Sec. 3 (`eq:upper_prev_general`, `eq:upper_prev`) | [`CredalUpperRisk.lean`](Papers/arxiv_2405_10458/CredalUpperRisk.lean) | `mfgfFocalUpperProb`, `mfgfCredalSet`, `mem_mfgfCredalSet_iff_focal`, `mfgfFocalDiracMixture`, `mfgfCredalUpperRisk`, `mfgfUpperRisk`, `mfgfCredalUpperRisk_eq_mfgfUpperRisk` |
| Sec. 3.1 (`eq:upper_prev_intermediate`, `eq:upper_prev_simplified`, `eq:M_bound`, `eq:term_2`) | [`ConvexEndpoint.lean`](Papers/arxiv_2405_10458/ConvexEndpoint.lean) | `sSup_image_Icc_eq_max`, `sSup_image_Ioc_eq_max`, `sSup_image_Ioo_eq_max`, `sum_max_adj_eq_sum_sub_inf'`, `paddedOrderStats`, `sum_max_adj_paddedOrderStats`, `max_endpoints_le_boundaryExcess`, `empiricalMean_le_max_endpoints` |
| Sec. 3 (`eq:true_risk`), Sec. 3.1 (`eq:upper_prev_simplified`, `eq:term_1`, `eq:term_2`) | [`DempsterHillRisk.lean`](Papers/arxiv_2405_10458/DempsterHillRisk.lean) | `trueRisk`, `empiricalRisk`, `dhBoundaryExcess`, `dhUpperRisk`, `mfgfUpperRisk_dhNonconformityIcc_eq_dhUpperRisk`, `mfgfCredalUpperRisk_dhNonconformityIcc_eq_dhUpperRisk`, `dhUpperRisk_sub_scaled_empiricalRisk_bounds`, `empiricalRisk_div_add_one_bounds`, `abs_dhUpperRisk_sub_trueRisk_le` |
| Sec. 3.1 (Theorem 3.1 `thm:consistency_pointwise`, `def:ucp`, Theorem 3.2 `thm:consistency_uniform`) | [`Consistency.lean`](Papers/arxiv_2405_10458/Consistency.lean) | `measureReal_abs_dhUpperRisk_sub_trueRisk_gt_le`, `measureReal_abs_mfgfCredalUpperRisk_sub_trueRisk_gt_le`, `HasUniformConvergenceProperty`, `measureReal_iSup_abs_dhUpperRisk_sub_trueRisk_gt_lt`, `measureReal_iSup_abs_mfgfCredalUpperRisk_sub_trueRisk_gt_lt` |
| Sec. 4 (Numerical illustration) & Sec. 3.1 formalization note witness | [`Validation.lean`](Papers/arxiv_2405_10458/Validation.lean) | `sqLoss`, `convexOn_sqLoss`, `trueRisk_sqLoss_eq`, `isMinOn_trueRisk_sqLoss_zero`, `section4_pointwise_consistency_witness`, `section4_uniform_convergence_witness`, `section4_uniform_consistency_witness`, `not_uniform_consistency_at_unadjusted_epsilon` |
