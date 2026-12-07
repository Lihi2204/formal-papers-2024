# The Sample Complexity of Smooth Boosting and the Tightness of the Hardcore Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *The Sample Complexity of Smooth Boosting and the Tightness of the Hardcore Theorem* by Guy Blanc, Alexandre Hayderi, Caleb Koch, and Li-Yang Tan (`arXiv:2409.11597`).

## Source & Attribution

- **Title**: *The Sample Complexity of Smooth Boosting and the Tightness of the Hardcore Theorem*
- **Author(s)**: Guy Blanc, Alexandre Hayderi, Caleb Koch, Li-Yang Tan
- **Copyright**: Copyright © 2024 Guy Blanc, Alexandre Hayderi, Caleb Koch, Li-Yang Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.11597 (`arXiv:2409.11597v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Shared `PaperLib` Module

- `PaperLib.Combinatorics.BooleanFunction.SoftJunta` (`PaperLib/Combinatorics/BooleanFunction/SoftJunta.lean`): anisotropic product-Bernoulli noise operator `noiseOpVec`, correlated error `corrError`, correlated variance `corrVar`, sandwich inequalities, product-distribution invariance, randomized junta rounding, and the two-sided comparison `(1 / 2) * J(g, 4 * δ) ≤ J̃(g, δ) ≤ J(g, δ)`.

### Paper Modules (`Papers.arxiv_2409_11597`)

- `Papers.arxiv_2409_11597.Defs`: core definitions (`signReal`, `majFun`, `IsKappaSmooth`, `HasDensity`, `pmfExpect`, `pmfProb`, `advantage`, `agreement`, `distPMF`, `IsJunta`, `juntaComplexityOn`, `blockEquiv`, `blockOf`, `liftedFun`, `liftedClass`, `inducedDist`, `IsSubGaussian`, `IsSubExponential`, `IsDistPACLearner`, `IsSmoothWeakLearner`, and the Figure 1 overwrite weak learner primitives `trainEst`, `sumEst`, `thresholdHyp`, `weakLearnerCandidates`, `empiricalLoss`).
- `Papers.arxiv_2409_11597.Juntas`: junta properties of `Maj_k` (`fact_bin_max_p`, `claim_maj_mildly_hard`, `claim_maj_mildly_hard_odd`, `claim_maj_easy_counterexample`, `claim_maj_easy`, `claim_junta_size_loss`).
- `Papers.arxiv_2409_11597.Concentration`: Hoeffding (`fact_hoeffding`), McDiarmid (`fact_bounded_diff`), and sub-Gaussian / sub-exponential toolkit (`fact_dominating`, `fact_sum_symmetric_bernoullis`, `fact_bernstein`, `fact_centering`).
- `Papers.arxiv_2409_11597.MiddleLayer`: middle-layer balanced sampling (`middleLayer`, `flipToBalanced`, `prop_sampling_from_middle_layer`), sub-Gaussian inner-product coupling (`cor_sub_gaussian`), and concentration of sums of squared correlations (`lem_concentration_alphas`, `lem_concentration_alphas_sharp`).
- `Papers.arxiv_2409_11597.Lifting`: junta-to-circuit lifting (`prop_induce`, `fact_lupanov`, `claim_circuit_upper_bound`, `prop_soft_junta_error`, `lem_each_circuit_covers_few_F_soft`, `lem_lower_bound_from_soft`, `thm_lift_formal`, `thm_lift_overview`).
- `Papers.arxiv_2409_11597.Hardcore`: tightness of Impagliazzo's hardcore theorem (`thm_impagliazzo_of_lifting`, `thm_impagliazzo_formal`) and direct refutation of `Cslib.Circuits.Boolean.IsHardCoreMeasure` (`not_isHardCoreMeasure_of_impagliazzo`).
- `Papers.arxiv_2409_11597.DistFreeBoosting`: `Ω(1 / γ)` sample-complexity separation (`memLearner`, `claim_simple_gap_smooth_part1_counterexample`, `claim_simple_gap_smooth_part1_const_prob`, `claim_simple_gap_smooth_part1_high_prob`, `claim_simple_gap_smooth_part2`) and `O(m / γ)` distribution-free boosting upper bound (`weak_sample_ge_gamma_mul_shattered`, `claim_ub_sample_cxty_strong`).
- `Papers.arxiv_2409_11597.SmoothBoostingLower`: covering bound (`cor_maj_covering`), `Ω(k 2^n)` strong-learning lower bound (`lem_boosting_lower`), correlation of block functions (`cor_many_f_correlated_counterexample`, `cor_many_f_correlated`), and `fact_bin_large`.
- `Papers.arxiv_2409_11597.SmoothBoostingUpper`: correlation of `G_S` with `F` (`claim_weak_correlation_expectation`, `lem_weak_correlation`).
- `Papers.arxiv_2409_11597.SmoothBoostingConc`: concentration of `G_S` (`claim_p_concentrate`, `smooth_marginal_l1_le`, `claim_g_concentrates_in_expectation`, `lem_g_concentrates`).
- `Papers.arxiv_2409_11597.SmoothBoostingMain`: threshold rounding (`claim_ev_sign_fctn`, `lem_weakly_correlated_h_exists`), uniform convergence and ERM (`lemma_finite_class_unif_convergence`, `corollary_weak_learner_unif_convergence`, `corollary_erm_learner_is_close`), `figWeakLearner`, `lem_boosting_upper`, `thm_boosting_formal`, and `thm_smooth_intro`.
- `Papers.arxiv_2409_11597.Witnesses`: unconditional non-degenerate joint-hypothesis witnesses for all local predicates and headline theorems.

## Formalization Notes

During formalization of `arXiv:2409.11597`, two edge-case statement conditions in the source preprint were refined with compiling counterexamples and sharp repairs, and two proof steps were tightened:

1. **Even-`k` edge case in `claim:maj-easy` (`Juntas.tex:87-94`) and `cor:many-f-correlated` (`BoostingProofs.tex:170-176`)**:
   As stated for arbitrary `k ≥ 1` and density `c > 0` (respectively smoothness `κ ≥ 1`), when `k` is even and `c * √(k + 1) < 2` (equivalently `2 * κ > √(k + 1)`), a density-`c` distribution supported solely on balanced inputs (`∑_i x_i = 0`) gives zero correlation with every dictator. We formalize explicit counterexamples (`claim_maj_easy_counterexample` at `k = 2, c = 1/2`, and `cor_many_f_correlated_counterexample` at `k = 2, n = 1, κ = 2`) and prove the sharp repaired statements (`claim_maj_easy`, `cor_many_f_correlated`) under `Odd k ∨ 2 ≤ c * √(k + 1)` (respectively `Odd k ∨ 2 * κ ≤ √(k + 1)`).

2. **Small-`m` high-probability regime and distinct-sample assumption in `claim:simple-gap-smooth` Part 1 (`Boosting.tex:9-15, 50`)**:
   - In `Boosting.tex:50`, the informal argument assumes all `m` i.i.d. samples are distinct; we replace this with a direct sequential-dominance proof (`mem_sample_mass_tail`) handling repeated samples unconditionally.
   - For small sample sizes `m` and `γ = 1 / (C₀ * m)`, the memorization learner cannot achieve failure probability `δ < 1 / 2` simultaneously over all `2`-smooth distributions: `claim_simple_gap_smooth_part1_counterexample` proves that for every `C₀ ≥ 1` and even `m ≥ 4`, some `2`-smooth distribution and concept cause the learner to fail with probability at least `1 / 2` (even for `γ = 1 / (C₀ * m)`). We prove the sharp repairs in both regimes: `claim_simple_gap_smooth_part1_const_prob` gives constant confidence (`δ = 1 / 2`) for all `m ≥ 1`, and `claim_simple_gap_smooth_part1_high_prob` gives arbitrary confidence `1 - δ` for all sufficiently large `m`.

3. **Parameter range of `thm:impagliazzo formal` (`Lifting.tex:373-388`) and `claim:g-concentrates-in-expectation` (`BoostingProofs.tex:459`)**:
   - The paper's lifting construction (`thm_impagliazzo_of_lifting`) proves `thm:impagliazzo intro` for all `s ≥ Ω_c(1 / (γ⁴ log(1 / γ)))`. To cover the full stated `s ≥ Ω_c(1 / γ²)` range of `thm:impagliazzo formal`, `thm_impagliazzo_formal` directly analyzes `F = Maj_{4s + 3}` with subsampled majority circuits built from `Cslib.Circuits.Boolean.linearThresholdCircuit`.
   - In `BoostingProofs.tex:459`, the integration of `claim:p-concentrate` is written under `D` rather than the uniform distribution `U`; `smooth_marginal_l1_le` establishes the exact `L²` bound `∑_{i,x} (1 / 2^n)(2^n D_i(x) - 1)² ≤ κ` directly, yielding both the paper's `O(√k κ)` bound and the sharper `O(√(k κ))` bound needed for `lem_g_concentrates` (`u = ⌈10 √(k κ log k)⌉₊`).

## Formalized Results Inventory

| Paper Reference | Source Location | Lean Declaration |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:impagliazzo intro`) | `intro.tex:124-131` | `thm_impagliazzo_of_lifting`, `not_isHardCoreMeasure_of_impagliazzo` |
| Theorem 1.2 (`thm:smooth intro`) | `intro.tex:79-85` | `thm_smooth_intro` |
| Fact 1.3 (`fact:dist-free upper bound`) | `intro.tex:93-97` | `claim_ub_sample_cxty_strong` |
| Fact 2.1 (`fact:hoeffding`) | `prelims.tex` | `fact_hoeffding` |
| Fact 2.2 (`fact:bounded-diff`) | `prelims.tex` | `fact_bounded_diff` |
| Theorem 3.1 (`thm:lift-proof-overview`) | `ProofOverview.tex` | `thm_lift_overview` |
| Claim 3.2 (`claim:junta-size-loss-proof-overview`) | `ProofOverview.tex` | `claim_junta_size_loss` |
| Lemma 3.3 (`lem:each-circuit-covers-few-F-soft`) | `ProofOverview.tex` | `lem_each_circuit_covers_few_F_soft` |
| Lemma 3.4 (`lem:connect-soft-and-hard-juntas`) | `ProofOverview.tex` | `PaperLib.BooleanFunction.half_juntaComplexity_four_mul_le_softJuntaComplexity`, `softJuntaComplexity_le_juntaComplexity` |
| Claim 4.1 (`claim:maj-mildly-hard`) | `Juntas.tex` | `claim_maj_mildly_hard`, `claim_maj_mildly_hard_odd` |
| Claim 4.2 (`claim:maj-easy`) | `Juntas.tex:87-94` | `claim_maj_easy_counterexample`, `claim_maj_easy` |
| Fact 4.3 (`fact:bin-max-p`) | `Juntas.tex` | `fact_bin_max_p` |
| Theorem 5.1 (`thm:lift-proof-formal`) | `Lifting.tex` | `thm_lift_formal` |
| Proposition 5.2 (`prop:induce`) | `Lifting.tex` | `prop_induce` |
| Fact 5.3 (`fact:lupanov`) | `Lifting.tex` | `fact_lupanov` |
| Claim 5.4 (`claim:circuit-upper-bound`) | `Lifting.tex` | `claim_circuit_upper_bound` |
| Proposition 5.5 (`prop:soft-junta-error`) | `Lifting.tex` | `prop_soft_junta_error` |
| Lemma 5.6 (`lem:lower-bound-from-soft`) | `Lifting.tex` | `lem_lower_bound_from_soft` |
| Section 6 sub-Gaussian/sub-exponential facts | `Lifting.tex` | `fact_dominating`, `fact_sum_symmetric_bernoullis`, `fact_bernstein`, `fact_centering` |
| Proposition 6.x (`prop:sampling-from-middle-layer`) | `Lifting.tex` | `prop_sampling_from_middle_layer` |
| Corollary 6.x (`cor:sub-gaussian`) | `Lifting.tex` | `cor_sub_gaussian` |
| Lemma 6.x (`lem:concentration-alphas`) | `Lifting.tex` | `lem_concentration_alphas`, `lem_concentration_alphas_sharp` |
| Theorem 7.1 (`thm:impagliazzo formal`) | `Lifting.tex:373-388` | `thm_impagliazzo_formal` |
| Claim (`claim:simple-gap-smooth`) | `Boosting.tex:9-15` | `claim_simple_gap_smooth_part1_counterexample`, `claim_simple_gap_smooth_part1_const_prob`, `claim_simple_gap_smooth_part1_high_prob`, `claim_simple_gap_smooth_part2` |
| Claim (`claim:ub-sample-cxty-strong`) | `Boosting.tex` | `claim_ub_sample_cxty_strong` |
| Theorem 8.1 (`thm:boosting-formal`) | `BoostingProofs.tex:30-45` | `thm_boosting_formal` |
| Corollary 8.2 (`cor:maj-covering`) | `BoostingProofs.tex:50-56` | `cor_maj_covering` |
| Lemma 8.3 (`lem:boosting-lower`) | `BoostingProofs.tex:59-61` | `lem_boosting_lower` |
| Lemma 8.1 (`lem:boosting-upper`) | `BoostingProofs.tex:136-139, 785-789` | `lem_boosting_upper` |
| Corollary 8.4 (`cor:many-f-correlated`) | `BoostingProofs.tex:170-176` | `cor_many_f_correlated_counterexample`, `cor_many_f_correlated` |
| Fact 8.5 (`fact:bin-large`) | `BoostingProofs.tex:196-201` | `fact_bin_large` |
| Lemma 8.6 (`lem:weak-correlation`) | `BoostingProofs.tex:214-220` | `lem_weak_correlation` |
| Claim 8.7 (`claim:weak-correlation-expectation`) | `BoostingProofs.tex:225-231` | `claim_weak_correlation_expectation` |
| Lemma 8.8 (`lem:g-concentrates`) | `BoostingProofs.tex:336-342` | `lem_g_concentrates` |
| Claim 8.9 (`claim:p-concentrate`) | `BoostingProofs.tex:345-351` | `claim_p_concentrate` |
| Claim 8.10 (`claim:g-concentrates-in-expectation`) | `BoostingProofs.tex:399-405` | `claim_g_concentrates_in_expectation` |
| Claim 8.11 (`claim:ev-sign-fctn`) | `BoostingProofs.tex:577-586` | `claim_ev_sign_fctn`, `ev_sign_int_grid` |
| Lemma 8.12 (`lem:weakly-correlated-h-exists-if-f-low-bias`) | `BoostingProofs.tex:605-611` | `lem_weakly_correlated_h_exists` |
| Lemma 8.13 (`lemma:finite-class-unif-convergence`) | `BoostingProofs.tex:747-753` | `lemma_finite_class_unif_convergence` |
| Corollary 8.14 (`corollary:weak-learner-unif-convergence`) | `BoostingProofs.tex:755-761` | `corollary_weak_learner_unif_convergence` |
| Corollary 8.15 (`corollary:erm-learner-is-close`) | `BoostingProofs.tex:767-773` | `corollary_erm_learner_is_close` |
