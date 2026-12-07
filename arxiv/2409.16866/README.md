# Risk-Averse Learning with Delayed Feedback (`arXiv:2409.16866v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Risk-averse learning with delayed feedback*
- **Author(s)**: Siyi Wang, Zifan Wang, Karl Henrik Johansson, Sandra Hirche
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.16866 (`arXiv:2409.16866v3`, 2024; `cs.LG`, `math.OC`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, structural lemmas, non-asymptotic and tuned high-probability dynamic regret bounds, rate comparisons, and simulation-model witnesses of Siyi Wang, Zifan Wang, Karl Henrik Johansson, and Sandra Hirche, *Risk-averse learning with delayed feedback* (`arXiv:2409.16866v3`), inside `namespace Papers.arxiv_2409_16866` using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Every theorem is verified by Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero custom axioms.

## Module Architecture

| Module | Role |
| :--- | :--- |
| [`Papers/arxiv-2409.16866.lean`](Papers/arxiv_2409_16866/) | Root export module for the package |
| [`Defs.lean`](Papers/arxiv_2409_16866/Defs.lean) | Decision geometry (`shrunkenSet`, `shrunkenPoint`), Rockafellar–Uryasev `cvarCost`, `smoothedCvar`, `empiricalCvar`, delayed arrival sorting, `cumulativeDelay` ($D_T$) & `cumulativeDelayUpper` ($\bar{D}_T$), and Algorithms 1–2 |
| [`DelayTimeline.lean`](Papers/arxiv_2409_16866/DelayTimeline.lean) | Virtual-timeline bijection (`virtualToReal`), arrival counting, and cumulative delay inequalities (Lemma 4) |
| [`ComparatorMismatch.lean`](Papers/arxiv_2409_16866/ComparatorMismatch.lean) | Virtual projected gradient-descent equivalence, delay state mismatch, Cauchy–Schwarz delay-error bound, and comparator path-length bounds (Lemma 5) |
| [`CvarSmoothing.lean`](Papers/arxiv_2409_16866/CvarSmoothing.lean) | CVaR boundedness, convexity, Lipschitz preservation, ball-smoothed gradient identity, DKW stability (Lemmas 1–3), common-sample bound, and polynomial schedule estimates |
| [`MartingaleConcentration.lean`](Papers/arxiv_2409_16866/MartingaleConcentration.lean) | Joint Carathéodory measurability, projected gradient telescoping, slice integration, and causal sub-Gaussian Azuma–Hoeffding concentration |
| [`OnePointConcentration.lean`](Papers/arxiv_2409_16866/OnePointConcentration.lean) | Deterministic regret decomposition, causality invariance, empirical KS concentration, and martingale concentration for Algorithm 1 |
| [`OnePointRegret.lean`](Papers/arxiv_2409_16866/OnePointRegret.lean) | Expected and $1 - \gamma$ high-probability non-asymptotic regret bounds and Theorem 1 ($0 < a < 1$) for Algorithm 1 |
| [`OnePointRates.lean`](Papers/arxiv_2409_16866/OnePointRates.lean) | Large-sampling Theorem 1 ($1 \le a$), Remarks 1–2, and Eq. `(6)` polynomial-sampling specializations for Algorithm 1 |
| [`TwoPointDecomposition.lean`](Papers/arxiv_2409_16866/TwoPointDecomposition.lean) | Deterministic regret decompositions (general and common-random-samples Remark 4) and causality invariance for Algorithm 2 |
| [`TwoPointConcentration.lean`](Papers/arxiv_2409_16866/TwoPointConcentration.lean) | Product-law pushforward, dual-query empirical KS concentration ($\gamma / 2$ union bound), and causal martingale concentration ($\gamma / 2$) for Algorithm 2 |
| [`TwoPointRegret.lean`](Papers/arxiv_2409_16866/TwoPointRegret.lean) | Antithetic symmetry, expected and $1 - \gamma$ high-probability non-asymptotic bounds, general $P_T \ge 0$ rate, and Theorem 2 ($1 \le P_T$) for Algorithm 2 |
| [`TwoPointRates.lean`](Papers/arxiv_2409_16866/TwoPointRates.lean) | Common-random-samples improvement (Remark 4), Eq. `(6)` polynomial-sampling specializations of Theorem 2, and one-point vs. two-point comparisons (Remark 5) |
| [`SimulationWitness.lean`](Papers/arxiv_2409_16866/SimulationWitness.lean) | Section 4 dynamic parking-pricing instance, Figure 1 out-of-order timeline witness, and joint non-vacuity witnesses for Theorems 1 and 2 |

## Source-to-Lean Coverage

| Source Item | Source Location | Lean Declaration(s) | Module | Axioms | Witness | Status |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| CVaR risk & ball smoothing | `2prelim.tex`, `3one-point.tex:6-15` | `cvar`, `cvarCost`, `smoothedCvar`, `empiricalCvar`, `shrunkenSet`, `shrunkenPoint` | `Defs.lean` | Standard Lean axioms | `parkingPricing_joint_nonvacuity_witness` | Verified |
| Virtual delayed timeline & Algorithms 1–2 | `2prelim.tex`, `3one-point.tex`, `3two-point.tex` | `sortedArrivals`, `virtualTimeline`, `virtualToReal`, `virtualDelayShift`, `cumulativeDelay`, `onePointDynamicRegret`, `twoPointDynamicRegret` | `Defs.lean` | Standard Lean axioms | `fig1_outOfOrder_timeline_witness` | Verified |
| Lemma 1 (`lemma:cvar convex`): CVaR convexity | `3one-point.tex:17-19` | `convexOn_cvarCost`, `convexOn_smoothedCvar` | `CvarSmoothing.lean` | Standard Lean axioms | `parkingPricing_joint_nonvacuity_witness` | Verified |
| Lemma 2 (`lemma:smoothed cvar Lipschitz`) & Eq. `(4)` gradient identity | `3one-point.tex:13-25` | `lipschitzOnWith_cvarCost`, `lipschitzOnWith_smoothedCvar`, `abs_smoothedCvar_sub_cvarCost_le`, `smoothedCvarGrad_eq_twoPoint`, `hasGradientAt_smoothedCvar_of_lipschitzOn` | `CvarSmoothing.lean` | Standard Lean axioms | `parkingPricing_joint_nonvacuity_witness` | Verified |
| Lemma 3 (`lemma:cvar-estimation error bound`), DKW & estimator norm bounds | `3one-point.tex:31-36, 373, 495-527`, `3two-point.tex:232-249` | `abs_cvarMeasure_sub_le_of_abs_le`, `abs_empiricalCvar_sub_cvar_le`, `norm_onePointGradEst_le`, `norm_twoPointGradEst_le`, `norm_twoPointGradEst_le_of_abs_le`, `integral_empiricalCvar_sub_cvarCost_prod_le`, `measureReal_ks_onePoint_prod_le` | `CvarSmoothing.lean`, `OnePointConcentration.lean` | Standard Lean axioms | `parkingPricing_regret_theorems_witness` | Verified |
| Lemma 4 (cumulative delay bounds & $D_T \le \sum d_t$) | `3one-point.tex:236-254`, `6appendix.tex:3-45` | `lemma4_delay_le`, `cumulativeDelay_le_cumulativeDelayUpper`, `cumulativeDelay_le_sum_delays`, `cumulativeDelay_eq_sum_delays`, `cumulativeDelay_eq_zero_of_delays_eq_zero` | `DelayTimeline.lean` | Standard Lean axioms | `fig1_outOfOrder_timeline_witness` | Verified |
| Lemma 5 (out-of-order comparator mismatch) | `3one-point.tex`, `6appendix.tex:49-138` | `abs_virtualToReal_sub_le`, `sum_norm_virtualToReal_adj_le`, `sum_norm_virtualToReal_sub_index_le`, `sum_norm_shrunkenPoint_virtualToReal_sub_index_le` | `ComparatorMismatch.lean`, `OnePointConcentration.lean` | Standard Lean axioms | `parkingPricing_regret_theorems_witness` | Verified |
| Algorithm 1 non-asymptotic bounds | `3one-point.tex:288-590` | `onePointDynamicRegret_le_deterministic`, `onePoint_expectedDynamicRegret_le`, `onePoint_dynamicRegret_highProb_le` | `OnePointConcentration.lean`, `OnePointRegret.lean` | Standard Lean axioms | `parkingPricing_regret_theorems_witness` | Verified |
| Theorem 1 (`theorem:one-point`) | `3one-point.tex:288-305` | `theorem_onePoint_lt_one`, `theorem_onePoint_ge_one` | `OnePointRegret.lean`, `OnePointRates.lean` | Standard Lean axioms | `parkingPricing_regret_theorems_witness` | Verified |
| Remarks 1–2 (clean bound & delay-free case) | `3one-point.tex:593-640` | `onePoint_clean_bound_lt_one`, `remark_clean_bound_domination`, `remark_clean_bound_antitone_sampling`, `remark_clean_bound_monotone_delay_pathLength`, `remark_delay_free_ge_one` | `OnePointRates.lean` | Standard Lean axioms | Algebraic / specialization | Verified |
| Eq. `(6)` polynomial-sampling specialization (Algorithm 1) | `3one-point.tex:52-55, 288-305` | `polySamplingSchedule`, `sum_inv_sqrt_polySamplingSchedule_le`, `theorem_onePoint_poly_lt_one`, `theorem_onePoint_poly_ge_one` | `Defs.lean`, `CvarSmoothing.lean`, `OnePointRates.lean` | Standard Lean axioms | `parkingPricing_regret_theorems_witness` | Verified |
| Algorithm 2 decomposition & concentration | `3two-point.tex:157-389` | `sum_Ico_cumArrivals_virtualToReal_le_sqrt`, `twoPointDynamicRegret_le_deterministic`, `measureReal_ks_twoPoint_exists_prod_le`, `measureReal_twoPointMartingale_prod_ge_le`, `twoPoint_expectedDynamicRegret_le`, `twoPoint_dynamicRegret_highProb_le` | `ComparatorMismatch.lean`, `TwoPointDecomposition.lean`, `TwoPointConcentration.lean`, `TwoPointRegret.lean` | Standard Lean axioms | `parkingPricing_regret_theorems_witness` | Verified |
| Theorem 2 (`theorem:two-point`) | `3two-point.tex:126-146, 387-417` | `theorem_twoPoint_general`, `theorem_twoPoint` | `TwoPointRegret.lean` | Standard Lean axioms | `parkingPricing_regret_theorems_witness`, `parkingPricing_theorem_twoPoint_witness` | Verified |
| Remark 4 (`remark:common random samples`) | `3two-point.tex:419-440` | `norm_twoPointGradEst_common_le`, `twoPointDynamicRegret_common_le_deterministic`, `twoPoint_common_dynamicRegret_highProb_le`, `remark_commonRandomSamples` | `CvarSmoothing.lean`, `TwoPointDecomposition.lean`, `TwoPointRates.lean` | Standard Lean axioms | `parkingPricing_regret_theorems_witness` | Verified |
| Eq. `(6)` polynomial-sampling specialization (Algorithm 2) | `3one-point.tex:52-55`, `3two-point.tex:126-146` | `theorem_twoPoint_poly_general`, `theorem_twoPoint_poly` | `TwoPointRates.lean` | Standard Lean axioms | `parkingPricing_regret_theorems_witness`, `parkingPricing_theorem_twoPoint_witness` | Verified |
| Remark 5 (`remark:one-two comparison`) | `3two-point.tex:442-459` | `remark_twoPoint_dominates_onePoint_ge_one`, `remark_twoPoint_dominates_onePoint_lt_one`, `remark_twoPoint_le_conservative_onePoint_lt_one`, `remark_twoPoint_delay_exponent_le`, `remark_twoPoint_delay_exponent_lt`, `remark_twoPoint_horizon_exponent_lt`, `remark_twoPoint_boundedDelay_horizon_order` | `TwoPointRates.lean` | Standard Lean axioms | Algebraic | Verified |
| Section 4 parking pricing & Figure 1 | `2prelim.tex:46-120`, `3one-point.tex:154-235`, `4simulation.tex` | `parkingDecisionSet`, `parkingNoiseMeasure`, `parkingPricingCost`, `parkingComparator`, `parkingMultiStepComparator`, `parkingPricing_joint_nonvacuity_witness`, `parkingPricing_regret_theorems_witness`, `parkingPricing_theorem_twoPoint_witness`, `fig1_outOfOrder_timeline_witness` | `SimulationWitness.lean` | Standard Lean axioms | Explicit instances | Verified |

## Building

Build the full package with:

```bash
lake build
```

## Formalization Notes

None.
