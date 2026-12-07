# Distribution-Free Expectation Operators for Robust Pricing and Stocking (`arXiv:2409.17962`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pieter Kleer, Johan S. H. van Leeuwaarden, and Bas Verseveldt,
*"Distribution-free expectation operators for robust pricing and stocking with heavy-tailed demand"* (`arXiv:2409.17962`).

## Source & Attribution

- **Title**: *Distribution-free expectation operators for robust pricing and stocking with heavy-tailed demand*
- **Author(s)**: Pieter Kleer, Johan S. H. van Leeuwaarden, Bas Verseveldt
- **Copyright**: Copyright © 2024 Pieter Kleer, Johan S. H. van Leeuwaarden, Bas Verseveldt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.17962 (`arXiv:2409.17962v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, reduction theorems, fundamental bounds, applications, counterexamples, and repaired statements are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axioms.

- **Repaired statement discrepancies**: Statement discrepancies in Section 2 (`TwoPointReduction.tex:152-155, 186-196, 224-234`, requiring the sign / piecewise-affine denominator condition `h_sign`, denominator positivity, and `BddAbove` for `sSup`) and Section 4 (`Applications.tex:59-62, 139, 209`) are refuted by explicit Lean counterexamples under standard Lean axioms and proved in sharply repaired form; see [Formalization Notes](#formalization-notes).
- **Open Conjecture 4.1 (`con:ratio`)**: Stated as the `Prop` definition `Papers.arxiv_2409_17962.RatioTransitionConjecture` (incorporating the feasible MAD regime `δ < 2` and `ρ < 1 - δ / 2` when `p = 1`, where for `1 ≤ δ < 2` `mad_no_intersection_of_one_le` shows `ρ₁` leaves `(0, 1 - δ / 2)` while still solving the intersection equation on `(0, 1)`). Its boundary cases `p = 1` (`mad_pricing_ratio_transition_at_p_one`, `mad_pricing_ratio_transition_at_p_one_conj`) and `p = 2` (`variance_pricing_ratio_transition_at_p_two`) are proved unconditionally.
- **Numerical illustrations**: Numerical plots and empirical parameter-sweep tables in Section 3.4 and Section 4 (`FundamentalQuantities.tex` Figure 1; `Applications.tex` Figures 2–4 and Table 1) are illustrative computations rather than mathematical claims and are not formalized.

## Module Structure

| Module | Source Coverage | Key Formalized Results |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2409_17962/Defs.lean) | Sec. 2 (`TwoPointReduction.tex`) | `meanDispersionAmbiguity`, `powerAmbiguity`, `varianceAmbiguity`, `madAmbiguity`, `twoPointLaw`, `twoPointDispersion`, `twoPointRatio`, `IsAssPsi`, `IsAssPhi`, `IsNormalizedPhi`, `IsCondObjective`, `IsCondMadObjective`, `madTwoPointRight` |
| [`TwoPointReduction.lean`](Papers/arxiv_2409_17962/TwoPointReduction.lean) | Sec. 2.1–2.2 (`prop:zero`, `prop:f_incr`, `prop:two_point`, `thm:reduction_2pt`) | `exists_normalized_of_isAssPhi`, `twoPointDispersion_strictMonoOn_right`, `tendsto_twoPointDispersion_atTop`, `existsUnique_twoPoint_right`, `twoPointRight_strictMonoOn`, `tendsto_twoPointRight_nhdsLT`, `exists_twoPoint_ge_fractionalObjective`, `sSup_fractionalObjective_eq_sSup_twoPointRatio`, `thm_reduction_2pt_erratum_counterexample` |
| [`MadReduction.lean`](Papers/arxiv_2409_17962/MadReduction.lean) | Sec. 2.3 (`prop:two_point_mad`, `thm:reduction_2pt_mad`) | `madTwoPointRight_gt`, `twoPointLaw_madTwoPointRight_mem`, `madTwoPointRight_strictMonoOn`, `tendsto_madTwoPointRight_nhdsLT`, `mad_cond_means_dichotomy`, `exists_twoPoint_mad_ge_fractionalObjective`, `sSup_fractionalObjective_mad_eq_sSup_twoPointRatio`, `thm_reduction_2pt_mad_erratum_counterexample` |
| [`MaxOperator.lean`](Papers/arxiv_2409_17962/MaxOperator.lean) | Sec. 3.3 (`thm:max`, `col:max`, Scarf `p = 2`, `thm:maxoperatormad`) | `existsUnique_maxOperator_params`, `sSup_maxOperator_eq`, `sSup_maxOperator_power_eq`, `sSup_maxOperator_variance_eq`, `sSup_maxOperator_mad_of_lt`, `sSup_maxOperator_mad_of_gt`, `sSup_maxOperator_mad_of_eq` |
| [`ConditionalTailBounds.lean`](Papers/arxiv_2409_17962/ConditionalTailBounds.lean) | Sec. 3.1–3.2 (`thm:cond`, `pthpowercondexpec`, `thmmaddd`, `thm:tail`, `pthpowertailbound`, Cantelli `p = 2`, MAD `p = 1`) | `isAssPhi_rpow_sub`, `integral_cond_Ici_le`, `sSup_integral_cond_Ici_eq`, `sSup_integral_cond_Ici_power_eq`, `sSup_integral_cond_Ici_variance_eq`, `sSup_integral_cond_Ici_mad_eq`, `not_bddAbove_integral_cond_Ici_mad_of_ge`, `probReal_Ici_ge`, `sInf_probReal_Ici_eq`, `sInf_probReal_Ici_power_eq`, `sInf_probReal_Ici_variance_eq`, `sInf_probReal_Ici_mad_eq` |
| [`RobustNewsvendor.lean`](Papers/arxiv_2409_17962/RobustNewsvendor.lean) | Sec. 4.1 (`Applications.tex`) | `newsvendorObj_eq_add_max_sub`, `scarfOrderQty`, `scarfOptimalLaw`, `scarf_worstCase_newsvendorObj_eq`, `isMinOn_scarfOrderQty`, `scarfOrderQty_unique_min`, `newsvendorObj_scarfOptimalLaw_eq`, `mad_worstCase_newsvendorObj_eq`, `isMinOn_mad_newsvendor_mu`, `isMinOn_mad_shifted_newsvendor_mu`, `scarf_newsvendor_erratum_counterexample`, `mad_newsvendor_gt_mu_strictly_suboptimal` |
| [`RobustPricing.lean`](Papers/arxiv_2409_17962/RobustPricing.lean) | Sec. 4.2 (`prop:robustpricing`, Giannakopoulos `p = 2`, MAD pricing, `con:ratio`) | `pricingRatio_le_max`, `sSup_pricingRatio_eq_max_twoPoint`, `sSup_pricingRatio_eq_max_tail_cond`, `sSup_pricingRatio_nonneg_support_eq`, `variance_sSup_pricingRatio_eq`, `isMinOn_variance_pricing_intersection`, `variance_pricing_intersection_lt_right_minimizer`, `mad_sSup_pricingRatio_eq`, `mad_optimal_pricing_at_zero`, `mad_optimal_pricing_of_le`, `mad_optimal_pricing_of_ge`, `not_bddAbove_pricingRatio_mad_of_ge`, `RatioTransitionConjecture`, `mad_no_intersection_of_one_le`, `mad_pricing_ratio_transition_at_p_one`, `variance_pricing_ratio_transition_at_p_two`, `prop_robustpricing_erratum_counterexample`, `mad_pricing_erratum_counterexample` |

The top-level export module is [`Papers/arxiv_2409_17962.lean`](Papers/arxiv_2409_17962/).

## Canonical Mathematical Carriers

- Demand distributions: `MeasureTheory.Measure ℝ` with `MeasureTheory.IsProbabilityMeasure`, `ProbabilityTheory.bernoulliMeasure`, and conditional measures `ProbabilityTheory.cond` (`P[|s]`).
- Convexity and conditional Jensen: `PaperLib.Analysis.IntervalJensen.Basic` (`Convex.integral_mem_real`, `ConvexOn.map_integral_le_real`, `ConcaveOn.le_map_integral_real`, `StrictConvexOn.exists_affine_lt_of_mem_interior`) and `TauCeti.Analysis.Convex.StrictConvexSpace` (`TauCeti.strictConvexOn_norm_rpow`).
- Extremal bounds and inventory cost: `PaperLib.Probability.Concentration.Cantelli` (`ProbabilityTheory.measureReal_integral_add_le_variance_div`, `ProbabilityTheory.cantelliExtremalMeasure`) and `PaperLib.Probability.Decision.Newsvendor` (`ProbabilityTheory.newsvendorLoss`, `ProbabilityTheory.newsvendorObj`, `ProbabilityTheory.newsvendorObj_eq_add_callPriceMeasure`).

## Formalization Notes

All discrepancies below refer to the compiled LaTeX source in `arXiv:2409.17962`. Each is witnessed by a public counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the sharply repaired theorem.

### 1. Robust Newsvendor Formulas (`Applications.tex:59-62`)

- **Source location**: `Applications.tex:59-62` (Section 4.1, *Robust newsvendor*).
- **Printed claims**:
  1. Following Scarf's optimal quantity and extremal two-point distribution, line 59 prints $\mathbb{E} C(q^\star) = \mu + \sigma \sqrt{bh}$ (omitting the holding-cost factor $h$ in $h\mu$ for the shifted objective $hq + (b + h)\mathbb{E}[\max(D - q, 0)]$, whereas the unshifted expected cost $\mathbb{E} C(q)$ equals $\sigma \sqrt{bh}$).
  2. Lines 59–61 state that for $p = 1$ (mean-MAD ambiguity), any order quantity $q \geq \mu$ is optimal and gives the same objective $h\mu + (b + h)d/2$ (with $s$ printed for $d$ in line 61).
- **Lean counterexamples**:
  - `Papers.arxiv_2409_17962.scarf_newsvendor_erratum_counterexample` (`RobustNewsvendor.lean`): at $\mu = 1, \sigma = 1, h = 2, b = 8$, the unshifted `newsvendorObj` is $4$ and the shifted objective is $6$, whereas the printed expression evaluates to $1 + 1 \cdot \sqrt{8 \cdot 2} = 5$.
  - `Papers.arxiv_2409_17962.mad_newsvendor_gt_mu_strictly_suboptimal` (`RobustNewsvendor.lean`): at $\mu = 1, d = 1, h = 1, b = 10$, ordering $q = 2 > \mu = 1$ strictly increases the worst-case expected Newsvendor cost from $11/2$ to $13/2$ (and likewise increases the shifted cost from $13/2$ to $15/2$).
- **Sharp repairs**:
  - `Papers.arxiv_2409_17962.newsvendorObj_scarfOptimalLaw_eq` and `Papers.arxiv_2409_17962.isMinOn_scarfOrderQty` prove optimal unshifted `newsvendorObj` equal to $\sigma \sqrt{bh}$ and shifted objective equal to $h\mu + \sigma \sqrt{bh}$.
  - `Papers.arxiv_2409_17962.mad_worstCase_newsvendorObj_eq`, `Papers.arxiv_2409_17962.isMinOn_mad_newsvendor_mu`, and `Papers.arxiv_2409_17962.isMinOn_mad_shifted_newsvendor_mu` prove that for $h > 0, b > 0$, $q^\star = \mu$ is the **unique** global minimizer for mean-MAD ambiguity, with worst-case unshifted cost $(h + b)d/2$ and shifted cost $h\mu + (b + h)d/2$.

### 2. Inverted Reciprocal Weight in Robust Pricing (`Applications.tex:139`)

- **Source location**: `Applications.tex:139` (Proposition 4.1, Section 4.2, *Robust pricing*).
- **Printed claim**: Substituting $w_2 = (\mu - r)/(v_2 - r)$ into $\max\{1/w_2, v_2/r\}$ (`Applications.tex:180`), the proposition prints $\max\{(\mu - r)/(v_2 - r), v_2/r\}$ in place of $\max\{(v_2 - r)/(\mu - r), v_2/r\}$ (and leaves $0 < r$ implicit).
- **Lean counterexample**: `Papers.arxiv_2409_17962.prop_robustpricing_erratum_counterexample` (`RobustPricing.lean`) evaluates the quadratic instance $\mu = 1, s = 1/100, \varphi(x) = (x - 1)^2, r = 9/10$: here $v_2 = 11/10$ and the true worst-case ratio is $2$, whereas the printed formula gives $\max\{1/2, 11/9\} = 11/9$.
- **Sharp repair**: `Papers.arxiv_2409_17962.sSup_pricingRatio_eq_max_twoPoint` (and nonnegative-support version `sSup_pricingRatio_nonneg_support_eq`) proves that for $0 < r < \mu$, `IsAssPhi μ φ`, and $\varphi(\mu) < s$, the supremum equals $\max((v_2 - r)/(\mu - r), v_2 / r)$ where $v_2 = \mathrm{twoPointRight}\,\mu\,s\,\varphi\,r$.

### 3. Spurious Factor `4` in Mean-MAD Optimal Pricing (`Applications.tex:209`)

- **Source location**: `Applications.tex:209` (Theorem 4.1, Section 4.2, mean-MAD optimal pricing theorem).
- **Printed claim**: For $0 \leq \delta \leq 2(\sqrt{5} - 2)$, the theorem prints the optimal worst-case competitive ratio as $1 + 2\delta / (4\sqrt{\delta^2 + 8\delta} - 3\delta)$, introducing a spurious factor of $4$ before the square root.
- **Lean counterexample**: `Papers.arxiv_2409_17962.mad_pricing_erratum_counterexample` (`RobustPricing.lean`) evaluates $\mu = 1, \delta = 1/3$, where $\rho_1 = 2/3$ achieves optimal worst-case ratio $2$, whereas $1 + 2\delta / (4\sqrt{\delta^2 + 8\delta} - 3\delta) = 19/17$.
- **Sharp repair**: `Papers.arxiv_2409_17962.mad_optimal_pricing_of_le` proves that for $0 < \delta \leq 2(\sqrt{5} - 2)$, $\rho_1 = (4 + \delta - \sqrt{\delta^2 + 8\delta})/4$ uniquely attains the repaired optimal ratio $1 + 2\delta / (\sqrt{\delta^2 + 8\delta} - 3\delta)$ (and `mad_optimal_pricing_at_zero` handles the $\delta = 0, \rho = 1$ degenerate limit with ratio $1$).

### 4. Sign / Piecewise-Affine Denominator Condition in Two-Point Reduction (`TwoPointReduction.tex:152-155, 186-196, 224-234`)

- **Source location**: `TwoPointReduction.tex:152-155`, Theorem 2.1 (`L186-196`), and Theorem 2.2 (`L224-234`) in Section 2.2–2.3.
- **Printed claim**: From $\mathbb{E}_{\mathbb{P}}(\psi_u(X)) \leq \mathbb{E}_{\mathbb{P}_2}(\psi_u(Y))$ and $\mathbb{E}_{\mathbb{P}}(\psi_\ell(X)) \geq \mathbb{E}_{\mathbb{P}_2}(\psi_\ell(Y))$ (`L152-155`), the reduction step concludes $\mathbb{E}(\psi_u(X))/\mathbb{E}(\psi_\ell(X)) \leq \mathbb{E}(\psi_u(Y))/\mathbb{E}(\psi_\ell(Y))$, and states both Theorem 2.1 and Theorem 2.2 assuming only Assumption 2.1, Assumption 2.2 (for general $\varphi$), and Condition 2.1 / Condition 2.2 (leaving sign/affineness, positive denominators, and boundedness unstated). When $\psi_u < 0$ and $\psi_\ell > 0$ is strictly convex, the ratio inequality reverses.
- **Lean counterexamples**:
  - `Papers.arxiv_2409_17962.thm_reduction_2pt_erratum_counterexample` (`TwoPointReduction.lean`): for $\mu = 2, t = 2, \varphi(x) = (x - 2)^2, s = 1/2, \psi_u \equiv -1$, and $\psi_\ell(x) = \max(-4(x - 2) + 1, \max(-2(x - 2) + 2, 1)) \geq 1$, all standing and explicit hypotheses of Theorem 2.1 (`0 < \mu, \varphi(\mu) < s, IsAssPsi, IsAssPhi, IsCondObjective`, positive dispersion denominators, and `BddAbove`) hold, yet the nonnegative-supported law $P = \frac{1}{4}\delta_1 + \frac{1}{2}\delta_2 + \frac{1}{4}\delta_3 \in \mathcal{P}(2, 1/2, \varphi)$ attains objective $-2/5 > -20/49 \geq \sup S_2$, strictly exceeding every feasible two-point ratio.
  - `Papers.arxiv_2409_17962.thm_reduction_2pt_mad_erratum_counterexample` (`MadReduction.lean`): for $\mu = 2, t = 2, d = 1, \psi_u \equiv -1$, and $\psi_\ell(x) = 1 + \max(3/2 - x, 0) + \max(5/2 - x, 0) \geq 1$, all standing and explicit hypotheses of Theorem 2.2 (`0 < \mu, 0 < d, IsAssPsi, IsCondMadObjective`, positive dispersion denominators, and `BddAbove`) hold, yet $P = \frac{1}{4}\delta_0 + \frac{1}{2}\delta_2 + \frac{1}{4}\delta_4 \in \mathcal{P}(2, 1)$ attains objective $-4/9 > -1/2 = \sup S_2$.
- **Sharp repairs**:
  - `Papers.arxiv_2409_17962.exists_twoPoint_ge_fractionalObjective` and `Papers.arxiv_2409_17962.sSup_fractionalObjective_eq_sSup_twoPointRatio` (`TwoPointReduction.lean`), and `Papers.arxiv_2409_17962.exists_twoPoint_mad_ge_fractionalObjective` and `Papers.arxiv_2409_17962.sSup_fractionalObjective_mad_eq_sSup_twoPointRatio` (`MadReduction.lean`), include the sharp regularity hypothesis `h_sign` (either $\forall x,\, 0 \leq \psi_u(x) \land 0 < \psi_\ell(x)$, or $\psi_\ell$ affine on each of $(-\infty, t)$ and $[t, \infty)$), together with explicit denominator positivity (`0 < ∫ x, ψ_l x ∂P` / `0 < twoPointDispersion μ ψ_l v₁ v₂`), `0 < d` in the MAD case, and `BddAbove` for `sSup`. Every Section 3–4 application in the paper satisfies `h_sign`.
