# Engineering an Efficient Approximate DNF-Counter (`arXiv:2407.19946`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Engineering an Efficient Approximate DNF-Counter* by Mate Soos, Uddalok Sarkar, Divesh Aggarwal, Sourav Chakraborty, Kuldeep S. Meel, and Maciej Obremski (`arXiv:2407.19946`).

All proofs are verified unconditionally under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems. All formalizations of the source claims live under `namespace Papers.arxiv_2407_19946`. Two minor mathematical discrepancies in Theorem 1 and Algorithm 5 of `arXiv:2407.19946` are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Engineering an Efficient Approximate DNF-Counter*
- **Author(s)**: Mate Soos, Uddalok Sarkar, Divesh Aggarwal, Sourav Chakraborty, Kuldeep S. Meel, Maciej Obremski
- **Copyright**: Copyright © 2024 Mate Soos, Uddalok Sarkar, Divesh Aggarwal, Sourav Chakraborty, Kuldeep S. Meel, Maciej Obremski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19946 (`arXiv:2407.19946v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2407_19946/PoissonTail.lean` | Poisson sum closure (Claim 1), logarithmic lower bound (Fact 1), Canonne's upper/lower Poisson tail bounds (Lemma 3), and Poisson Chernoff bounds (Lemmas 1–2). |
| `Papers/arxiv_2407_19946/PoissonProcesses.lean` | Poisson thinning and splitting identities (`poisson_thin_eq`, `poisson_split_eq_thin`), multiset thinning, Processes 1–3 (Algorithms 1–3), and their exact distributional equivalence (Claim 2). |
| `Papers/arxiv_2407_19946/LazySampling.lean` | DNF solution sets on `Cslib.Logic.PL.DNF`, Algorithm 6 (`GenerateSamples`), lazy partial-assignment representation, and exact equivalence of lazy and eager cube membership tests. |
| `Papers/arxiv_2407_19946/PepinAlgorithm.lean` | Algorithm 5 (`pepin`), canonical coupled Poisson-splitting probability space `PepinSpace`, coupled multiset array `X_j^{(i)}`, Observation 1, Next-set move, and threshold-crossing reduction. |
| `Papers/arxiv_2407_19946/RuntimeBound.lean` | Operation-cost accounting (`pepinLoop1Iters`, `pepinLoop2Iters`, `pepinWork`), geometric Loop 2 thinning decay, expected Loop 2 iteration bound (`≤ 3 * m`), and integrability plus expectation bound for `pepinWork`. |
| `Papers/arxiv_2407_19946/MainTheorem.lean` | Theorem 1 accuracy (both Repair A and Repair B) and explicit-constant asymptotic expected runtime bounds, compiling counterexamples for the two source notes, and a joint non-vacuity witness on an overlapping 10-variable DNF. |

## Formalized Results (1:1 Mapping to `main.tex`)

| Paper item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2407_19946.*`) |
| :--- | :--- |
| Claim 1 (`cl:poissonsum`, lines 214–217) | `poisson_add_hasLaw`, `poisson_sum_hasLaw` |
| Algorithms 1–3 (`algo:rp1`, `algo:rp2`, `algo:rp4`, lines 183–211) | `process1`, `process2`, `process3` |
| Claim 2 (`cl:poissonrp`, lines 220–242) | `process1_eq_process3`, `process2_eq_process1`, `process_equiv` |
| Algorithm 5 (`algo:afinal`, `pepin`, lines 332–373) | `pepinThresh`, `pepinMeasure`, `pepinLevel`, `pepinOutput`, `pepinWork` |
| Algorithm 6 (`alg:generatesamples`, lines 394–404) & lazy evaluation (Section 3.1, `sec:lazy`, lines 407–433) | `LazySample`, `constructLazySample`, `generateSamples`, `realizeLazySample`, `lazyCheckCube`, `lazySurvivesList`, `realizeLazySample_constructLazySample`, `lazyCheckCube_bind_realize`, `lazySurvivesList_constructLazySample` |
| Lemma 1 (`lem:chernoff`, lines 458–467 & 1002–1009) | `poisson_chernoff_abs`, `poisson_chernoff_upper` |
| Observation 1 & coupled array `X_j^{(i)}` (lines 483–495, 509) | `gridMult`, `gridMultiset`, `gridCard`, `mem_gridMultiset_subset`, `gridMult_iIndepFun`, `gridMult_hasLaw`, `gridCard_hasLaw`, `gridMultiset_nextSet` |
| Theorem 1 — Accuracy (`thm:main`, lines 474–527) | `pepin_accuracy_general_third`, `pepin_accuracy_general`, `pepin_accuracy_of_large_sol` (Repair A), `pepin_accuracy_adaptive_init` (Repair B); counterexample: `pepin_literal_accuracy_counterexample`, `pepin_literal_accuracy_counterexample_concrete` |
| Theorem 1 — Expected Runtime (`thm:main`, lines 476–480, 528–533) | `pepinLoop1Iters_le`, `integrable_pepinLoop2Iters`, `pepin_expected_loop2Iters_le`, `integrable_pepinWork`, `pepin_expected_work_le`, `pepin_expected_work_asymptotic`, `pepin_expected_work_asymptotic_adaptive` |
| Lemma 2 (`lem:chernoff2`, lines 990–1000) | `poisson_upper_tail_le`, `poisson_upper_tail_le_nonneg`, `poisson_lower_tail_le_of_lt`, `poisson_lower_tail_le` |
| Fact 1 (`fact:log`, lines 1011–1016) | `poissonTailH`, `log_one_add_ge_two_mul_div`, `poissonTailH_ge_two_div`, `poissonTailH_neg_ge_one` |
| Lemma 3 (`lem:chernoff3`, lines 1019–1029) | `poisson_upper_tail_canonne`, `poisson_lower_tail_canonne` |
| Joint non-vacuity witness | `overlappingTenVarDNF`, `card_solDNF_overlappingTenVarDNF`, `pepin_main_nonvacuity` |

## Upstream Libraries Reused

This formalization builds directly on canonical definitions and theorems from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`:

- **`Cslib` / `CslibFrontier`**: `Cslib.Logic.PL.Term`, `Cslib.Logic.PL.DNF`, `Term.width`, `Term.consistent`, `Term.force`, `DNF.modelCount`, `card_filter_eval_eq_two_pow`, `card_filter_force` (`CslibFrontier.Logics.Propositional.DNF`, `CslibFrontier.Logics.Propositional.DNF.ModelCount`), `Cslib.Probability.PMF.uniformOfFinset`, `Cslib.Probability.PMF.uniformOfFintype` (`Cslib.Probability.PMF`), and `uniformOfFintype_bind_map_fst_equiv` (`CslibFrontier.Probability.PMF.Uniform`).
- **`TauCeti`**: `cgf_id_map_cast_poissonMeasure`, `hasSum_pow_poissonMeasure`, `hasSum_descFactorial_poissonMeasure`, `lintegral_ofReal_poissonMeasure`, `poissonMeasure_zero`, `poissonMeasure_real_singleton_zero` (`TauCeti.Probability.Distributions.Poisson.Basic`), `iIndepFun.hasLaw_sum_poissonMeasure` (`TauCeti.Probability.Distributions.Poisson.Sum`), `ae_finite_support_of_hasLaw_poissonMeasure`, `iIndepFun.hasLaw_tsum_poissonMeasure` (`TauCeti.Probability.Distributions.Poisson.CountableSum`), and `iIndepFun_eval_infinitePi`, `indepFun_domRestrict_infinitePi` (`TauCeti.Probability.Independence.InfinitePi`).
- **`Mathlib`**: `ProbabilityTheory.poissonMeasure`, `IndepFun.hasLaw_add_poissonMeasure`, `ProbabilityTheory.binomial`, `ProbabilityTheory.bernoulliMeasure`, `Measure.infinitePi`, `iIndepFun_infinitePi`, `measurePreserving_eval_infinitePi`, `measure_ge_le_exp_cgf`, `measure_le_le_exp_cgf`, and `lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun`.

## Formalization Notes

During formalization of `arXiv:2407.19946`, we identified two small mathematical discrepancies in Theorem 1 (`thm:main`) and Algorithm 5 (`algo:afinal`), both of which admit clean repairs verified in `Papers/arxiv_2407_19946/MainTheorem.lean`:

1. **Initial sampling probability `p₀ = 1` for small `|Sol(F)|` (`main.tex:341, 474-480, 500, 511`)**:
   Algorithm 5 initializes `p ← 1` (`main.tex:341`) and only halves `p`. In the proof of Theorem 1, `main.tex:500` defines `j*` as the smallest nonnegative integer with `2^{-j*} < Thresh / (4 |S_m|)`, and `main.tex:511` applies `|S_m| / 2^{j* - 1} > Thresh / 4`, which tacitly requires `j* ≥ 1` (equivalently `Thresh / 4 ≤ |S_m|`). When `|Sol(F)|` is small—for example on `F = x₀` (`singleVarDNF`, `n = 1`, `m = 1`, `|Sol(F)| = 1`)—Loop 1 is skipped because `1 < Thresh`, `N₁ ~ Poisson(1)`, and whenever `N₁ = 0` (probability `e^{-1} ≈ 0.3679`), Loop 2 is skipped and Algorithm 5 outputs `0 ∉ ((1 - ε)|Sol(F)|, (1 + ε)|Sol(F)|)`. Thus for every `ε ∈ (0, 1]` and every `δ ∈ (0, e^{-1})` (including `δ = 1/3`), the accuracy probability is strictly below `1 - δ`.
   - **Disproof witnesses (standard Lean axioms)**: `Papers.arxiv_2407_19946.pepin_literal_accuracy_counterexample` and `Papers.arxiv_2407_19946.pepin_literal_accuracy_counterexample_concrete`.
   - **Repairs**:
     - *Repair A (`p₀ = 1`)*: `Papers.arxiv_2407_19946.pepin_accuracy_of_large_sol` proves Theorem 1 with literal initialization `k₀ = 0` under the exact hypothesis `pepinThresh ε δ F.length / 4 ≤ |Sol(F)|`.
     - *Repair B (adaptive initial rate `p₀ = 2^{k₀}`)*: `Papers.arxiv_2407_19946.pepin_accuracy_adaptive_init` initializes at rate `2^{pepinInitExp ε δ F.length}` where `pepinInitExp ε δ m = ⌈log₂ ⌈Thresh / 4⌉⌉`, establishing the `(ε, δ)`-accuracy guarantee for every nonempty consistent DNF without any lower bound on `|Sol(F)|`, while preserving the exact asymptotic expected runtime bound (`Papers.arxiv_2407_19946.pepin_expected_work_asymptotic_adaptive`).

2. **Line 364 fresh-Poisson resampling vs. coupled thinning (`main.tex:364, 483-505`)**:
   Inside Loop 2 (`while N_i + |X| > Thresh`), Algorithm 5 Line 364 (`main.tex:364`) draws a fresh independent `N_i ~ Poisson(t * p / 2)` instead of thinning the current `N_i` via `Binomial(N_i, 1/2)`. However, the Decrease-`p` coupling move in the proof of Theorem 1 (`main.tex:485`, mirroring `MVC` at `main.tex:283`) requires `X_{j+1}^{(i)}` to be obtained by independently thinning every element of `X_j^{(i)}` (both `X` and `N_i`) with probability `1/2`. Under literal fresh resampling on two disjoint cubes of size `t = 4` (`twoDisjointCubesDNF`, `n = 3`, `|Sol(F)| = 8`) with threshold `T = 9/2`, the exact probability of exiting cube 2 at level `j = 1` with empty sample `X = ∅` strictly exceeds `(poissonMeasure 4).real {0} = e^{-4}`, making it impossible for any coupled grid `X_j^{(i)}` with `|X_1^{(2)}| ~ Poisson(|S₂| / 2)` to realize literal fresh Line 364.
   - **Disproof witnesses (standard Lean axioms)**: `Papers.arxiv_2407_19946.pepin_fresh_coupling_counterexample` and `Papers.arxiv_2407_19946.no_single_grid_coupling_for_fresh_line364`.
   - **Repair**: Formalizing Algorithm 5 on the coupled Poisson-splitting grid (`PepinAlgorithm.lean`), where Line 364 corresponds to thinning `N_i` via `Binomial(N_i, 1/2)` (justified by `Papers.arxiv_2407_19946.poisson_split_eq_thin`), makes Observation 1 (`gridMult_iIndepFun`, `gridMult_hasLaw`, `gridCard_hasLaw`) and the Next-set move (`gridMultiset_nextSet`) hold exactly, completing the proof of Theorem 1.

3. **Asymptotic runtime domain & operation-count model (`main.tex:174, 348, 478, 528-533`)**:
   Every cube is assumed consistent (`c.consistent = true`) so that `|Sol(F^i)| = 2 ^ (n - width(F^i))` (`main.tex:348`). The concrete expected operation-count bound `Papers.arxiv_2407_19946.pepin_expected_work_le` holds for all `1 < T` (hence all `ε ∈ (0, 1]`, `δ ∈ (0, 1)`), modeling unit-cost RAM operations along the random trajectory (`pepinWork`, without an absorbed `O(m)` zero-sample outer-loop term or bit-complexity factors). For the explicit-constant asymptotic form `O((1 / ε ^ 2) * m * n * log(1 / δ) * (log(1 / ε) + log(1 / δ) + log m))` (`pepin_expected_work_asymptotic` and `pepin_expected_work_asymptotic_adaptive`), we include the standard non-degenerate domain guards `1 ≤ n`, `F ≠ []` (`m ≥ 1`), and `δ ∈ (0, 1/2]` (ensuring `log₂(1 / δ) ≥ 1`, since `log(1 / δ) → 0` as `δ → 1⁻` while `Thresh > 36`).
