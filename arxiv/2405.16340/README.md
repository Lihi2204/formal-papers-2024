# Lean 4 Formalization of "A Strong Direct Sum Theorem for Distributional Query Complexity"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes Guy Blanc, Caleb Koch, Carmen Strassle, and Li-Yang Tan, *"A Strong Direct Sum Theorem for Distributional Query Complexity"* (`arXiv:2405.16340v1`), in Lean 4 (`v4.36.0`) inside `namespace Papers.arxiv_2405_16340`, reusing `Cslib.DecisionTree`, `Cslib.RandomizedDecisionTree`, and `Cslib.Probability.PMF` from `CslibFrontier` alongside `Mathlib`.

## Source & Attribution

- **Title**: *A Strong Direct Sum Theorem for Distributional Query Complexity*
- **Author(s)**: Guy Blanc, Caleb Koch, Carmen Strassle, Li-Yang Tan
- **Copyright**: Copyright © 2024–2026 Guy Blanc, Caleb Koch, Carmen Strassle, Li-Yang Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16340 (`arXiv:2405.16340v1`); DOI: https://doi.org/10.1007/s00037-026-00285-y
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [Papers/arxiv_2405_16340.lean](Papers/arxiv_2405_16340/) — Root re-export umbrella.
- [Papers/arxiv_2405_16340/Defs.lean](Papers/arxiv_2405_16340/Defs.lean) — Sign convention, direct product ($f^{\otimes k}$), direct sum ($f^{\oplus k}$), parity ($\mathsf{Par}$), Bernoulli/binomial/Bernoulli-sum distributions, deterministic and randomized distributional expected query complexity, threshold distributional depth, hardcore measures, canonical leaf distribution, hardcore density and advantage, product tree, deterministic-vs-randomized comparison (`claim_connect_det_rand`, `cor_rand_to_det_DP`), and the leaf product-distribution property (`claim_leaf_product`).
- [Papers/arxiv_2405_16340/Hardcore.lean](Papers/arxiv_2405_16340/Hardcore.lean) — Majority repetition of randomized decision trees, error reduction for expected-depth randomized query complexity (`fact_error_reduction_rand`), read-once tree pruning, minimax proof of Impagliazzo's Hardcore Theorem for query complexity (`hardcoreTheorem`), and counterexample to the unguarded zero-depth case (`hardcoreTheorem_counterexample`).
- [Papers/arxiv_2405_16340/Resilience.lean](Papers/arxiv_2405_16340/Resilience.lean) — Multiplicative Chernoff bounds with MGF-domination transfer (`fact_chernoff`), expected total hardcore density (`claim_expected_total_hardcore_density`), general convex Resilience Lemma (`lem_resilience_general`), concentration bounds (`lem_resilience`), and depth amplification for expected total hardcore advantage (`lem_expected_total_hardcore_advantage`).
- [Papers/arxiv_2405_16340/DirectSum.lean](Papers/arxiv_2405_16340/DirectSum.lean) — Threshold accuracy from leaf statistics (`lem_threshold_accuracy_from_stats`, `cor_threshold_from_stats_chernoff`, `lem_accuracy_from_hardcore_density_and_advantage`), zero-advantage bound (`lem_error_no_advantage`), Lipschitz bounds (`prop_lipschitz_bounds_unscaled`, `prop_lipschitz_bounds_scaled`), hardness from a hardcore measure (`thm_bounds_from_hardcore`), strong threshold direct sum theorem (`thm_threshold_direct_sum`, `thm_threshold_direct_sum_forall`), and main strong direct sum theorems (`thm_strong_direct_sum`, `thm_strong_direct_sum_forall`, `thm_main_intro`, `thm_main_intro_of_le`, `thm_main_intro_full_range`).
- [Papers/arxiv_2405_16340/XorAndTightness.lean](Papers/arxiv_2405_16340/XorAndTightness.lean) — Product-tree conversion (`lem_dpt_to_ds`), XOR-to-direct-product reduction (`cor_xor_to_dp`, `claim_equivalence_direct_sum_xor`), strong XOR lemma (`thm_strong_xor`, `thm_strong_xor_forall`), parity leaf-error proposition (`prop_par_query_all`), exact distributional depth of parity (`distDepth_parity_quarter`), linear $\gamma$-dependence (`claim_linear_dependence_on_gamma`), near-1 counterexample for Theorem 1 (`main_intro_counterexample_near_one`), failure of distributional error reduction (`claim_no_boosting`), and joint non-vacuity witness (`nonvacuity_hardcore_and_direct_sum`).

## Main Results Correspondence

| Source label (compiled `.tex`) | Lean declaration |
| :--- | :--- |
| Theorem 1 (`thm:main-intro`, `Intro.tex:46-50`) | `thm_main_intro`, `thm_main_intro_of_le`, `thm_main_intro_full_range` |
| Fact 2.1 (`fact:no-boosting`, `Intro.tex:124-127`) & Claim C.2 (`claim:no-boosting`, `appendix.tex:53-59`) | `claim_no_boosting` |
| Theorem 2 (`thm:main-formal`, `Intro.tex:310-316`) | `thm_strong_direct_sum`, `thm_strong_direct_sum_forall` |
| Theorem 3 (`thm:main-xor`, `Intro.tex:321-327`) | `thm_strong_xor`, `thm_strong_xor_forall` |
| Claim 4.1 (`claim:linear dependence on gamma`, `Intro.tex:333-339`) & Claim 10.1 (`claim:linear-dependence`, `NRS.tex:6-12`) | `claim_linear_dependence_on_gamma`, `distDepth_parity_quarter` |
| Theorem 5 (`thm:hardcore theorem for DTs`, `Intro.tex:388-392`) | `hardcoreTheorem` (repaired), `hardcoreTheorem_counterexample` |
| Lemma 5.2 (`lem:accuracy in terms of hardcore density and advantage`, `Intro.tex:451-456`) | `lem_accuracy_from_hardcore_density_and_advantage` |
| Claim 5.3 (`claim:expected total hardcore density`, `Intro.tex:467-470`) | `claim_expected_total_hardcore_density` |
| Claim 5.4 (`claim:expected total hardcore advantage`, `Intro.tex:477-483`) & Lemma 8.2 (`lem:expected total hardcore advantage body`, `ProofOfLowerBound.tex:103-109`) | `lem_expected_total_hardcore_advantage` |
| Lemma 5.5 (`lem:resilience lemma`, `Intro.tex:517-524`) | `lem_resilience` |
| Fact 7.1 (`fact:chernoff`, `Preliminaries.tex:24-35`) | `fact_chernoff`, `fact_chernoff_lower_of_mgf_le`, `fact_chernoff_upper_of_mgf_le` |
| Claim 7.2 (`claim:connect-det-rand`, `derandomizing-main-result.tex:17-23`) | `claim_connect_det_rand` |
| Corollary 7.3 (`cor:rand-to-det-DP`, `derandomizing-main-result.tex:32-38`) | `cor_rand_to_det_DP` |
| Theorem 14 (`thm:threshold-DPT`, `ProofOfLowerBound.tex:11-17`) | `thm_threshold_direct_sum`, `thm_threshold_direct_sum_forall` |
| Theorem 15 (`thm:bounds-from-hardcore`, `ProofOfLowerBound.tex:27-33`) | `thm_bounds_from_hardcore` |
| Lemma 8.1 (`lem:resilience-general`, `ProofOfLowerBound.tex:60-67`) | `lem_resilience_general` |
| Lemma 8.3 (`lem:threshold-accuracy-from-stats`, `ProofOfLowerBound.tex:171-181`) | `lem_threshold_accuracy_from_stats` |
| Corollary 8.4 (`cor:threshold-from-stats-chernoff`, `ProofOfLowerBound.tex:183-189`) | `cor_threshold_from_stats_chernoff` |
| Claim 8.5 (`claim:leaf-product`, `ProofOfLowerBound.tex:208-211`) | `claim_leaf_product` |
| Lemma 8.6 (`lem:error-no-advantange`, `ProofOfLowerBound.tex:266-272`) | `lem_error_no_advantage` |
| Proposition 8.7 (`prop:lipschitz-bounds`, `ProofOfLowerBound.tex:290-302`) | `prop_lipschitz_bounds_unscaled`, `prop_lipschitz_bounds_scaled` |
| Claim 9.1 (`claim:equivalence between direct product and XOR`, `Direct-product-vs-direct-sum.tex:6-16`) | `claim_equivalence_direct_sum_xor` |
| Lemma 9.2 (`lem:dpt-to-ds`, `Direct-product-vs-direct-sum.tex:31-37`) | `lem_dpt_to_ds` |
| Corollary 9.3 (`cor:xor-to-dp-for-r`, `Direct-product-vs-direct-sum.tex:43-46`) | `cor_xor_to_dp` |
| Proposition 10.2 (`prop:par-query-all`, `NRS.tex:15-21`) | `prop_par_query_all` |
| Fact C.1 (`appendix.tex:46-51`) | `fact_error_reduction_rand` |

## Formalization Notes

1. **Zero-depth case of Theorem 5 (Hardcore Theorem, `thm:hardcore theorem for DTs`, `Intro.tex:388-392`, `arXiv:2405.16340v1`)**:
   The statement in `Intro.tex:388-392` quantifies over all functions $f : \{\pm 1\}^n \to \{\pm 1\}$, distributions $\mu$, and $\gamma, \delta > 0$, asserting the existence of a $(\gamma, d)$-hardcore measure of density $\delta / 2$ with $d = \Theta(\gamma^2 / \log(1/\delta)) \cdot \overline{\mathrm{Depth}}^\mu(f, \delta)$. When $\overline{\mathrm{Depth}}^\mu(f, \delta) = 0$ (for example, when $f \equiv +1$ is constant), $d = 0$, and the depth-$0$ constant tree achieves correlation $\delta / 2 > \gamma \delta / 2$ on every measure of density $\delta / 2 > 0$ whenever $\gamma < 1$. The proof in `appendix.tex:39` strictly requires $r \cdot d < \overline{\mathrm{Depth}}^\mu(f, \delta)$, which holds whenever $0 < \overline{\mathrm{Depth}}^\mu(f, \delta)$. We formalize both the compiling counterexample (`hardcoreTheorem_counterexample`) and the sharp statement under $0 < \overline{\mathrm{Depth}}^\mu(f, \delta)$ (`hardcoreTheorem`). All downstream theorems (`thm_bounds_from_hardcore`, `thm_threshold_direct_sum`, `thm_strong_direct_sum`, `thm_main_intro`, `thm_strong_xor`) hold unconditionally without this restriction because their right-hand side vanishes when $\overline{\mathrm{Depth}}^\mu(f, \delta) = 0$.

2. **Regime $\varepsilon \to 1^-$ of Theorem 1 (`thm:main-intro`, `Intro.tex:46-50`, `arXiv:2405.16340v1`)**:
   In `Intro.tex:46-50`, the informal summary theorem writes $\varepsilon < 1$ with query blowup $\tilde{\Omega}(\varepsilon^2 k)$ and error parameter $\Theta(\varepsilon / k)$. For any fixed ceiling $\varepsilon_0 < 1$, this bound holds for all $\varepsilon \in (0, \varepsilon_0]$ (formalized with explicit constants for $\varepsilon \in (0, 1/2]$ in `thm_main_intro` and parametrically for every $\varepsilon_0 < 1$ in `thm_main_intro_of_le`). However, as $\varepsilon \to 1^-$ with $\delta = C \varepsilon / k$, the parity upper bound (`claim_linear_dependence_on_gamma`) forces $\overline{\mathrm{Depth}}^{\mu^k}(\mathsf{Par}^{\otimes k}, \varepsilon) \le (1 - \varepsilon) k n \to 0$ while the right-hand side remains bounded away from $0$; this is witnessed by `main_intro_counterexample_near_one`. Over the full interval $\varepsilon \in (0, 1)$, `thm_main_intro_full_range` records the direct specialization of `thm_strong_direct_sum` with $(1 - \varepsilon)^2$ depth scaling and $\delta = 20 \log(2 / (1 - \varepsilon)) / k$.
