# Formalization of arXiv:2407.06903 — *Left-continuous random walk on $\mathbb{Z}$ and the parity of its hitting times*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Left-continuous random walk on $\mathbb{Z}$ and the parity of its hitting times*
- **Author(s)**: Timo Vilkas
- **Copyright**: Copyright © 2025 Timo Vilkas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06903 (`arXiv:2407.06903v1`); DOI: https://doi.org/10.1007/s10959-025-01440-x; Journal of Theoretical Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Local TeX source**: `left-continuous_RW.tex` (`arXiv:2407.06903`, published 2025-08-26 in *Journal of Theoretical Probability*, DOI `10.1007/s10959-025-01440-x`)
- **Root umbrella & namespace**: `Papers/arxiv-2407.06903.lean` (`namespace Papers.arxiv_2407_06903`)
- **Upstream `Mathlib` & `TauCeti` foundations**:
  - `TauCeti.Probability.MarkovChain.{RandomWalk,MarkovProperty,StrongMarkov.Basic}` (canonical `Measure.additiveWalk`, `markovChainLaw`, and strong Markov stopping-time law identities)
  - `TauCeti.Probability.{GeneratingFunction,HasLaw,Distributions.Poisson.Basic}` (probability generating functions, analyticity/uniqueness, conditioning law transport, and Poisson generating functions/moments)
  - `TauCeti.MeasureTheory.Group.Convolution.{Integrable,MeasureSupport}` (convolution first-moment equivalence and support concentration)
  - `Mathlib.Probability.{StrongLaw,Distributions.Binomial,Process.HittingTime}` (strong law of large numbers, binomial distributions, and hitting times)
- **Axioms**: Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero open-conjecture or preprint hypotheses.

## Mathematical Overview & Highlights

1. **Foundations, Hitting Times, Generating Functions & Canonical Path Laws (`Basic.lean`)**:
   - Models integer-valued random walks `walkFrom`, `walkSum`, left-continuity `IsLeftContinuous`, step probabilities `stepProb`, and the Laurent generating function `stepGenFun` on genuine `MeasureTheory.Measure` and `TauCeti.Probability.markovChainLaw` carriers, proving absolute convergence on `[-1, 0) ∪ (0, 1]`, the TauCeti PGF bridge `stepGenFun_eq_pgf_div`, and `stepGenFun_one_eq_one`.
   - Defines `hittingNegOne`, `returnZeroPos`, `IsEvenTime`, `IsOddTime`, and the five equation `(probs)` probabilities (`rhoProb`, `rhoOddProb`, `sigmaProb`, `tauProb`, `tauOddProb`) together with `HasLaw` transport, stopping-time measurability, spatial shift invariance `walkLaw_map_add`, and deterministic downward discrete IVT / excursion decomposition lemmas (`leftContinuous_start_zero_trichotomy`, `returnZeroPos_lt_hittingNegOne_iff_shift`).
2. **Positive Drift Infimum Lemma (`Drift.lean`)**:
   - Formalizes Section 2 Lemma 2.1 (`lemma_drift`, `lemma_drift_nonneg`) for general `ℝ`-valued i.i.d. increments via `strong_law_ae` and shift invariance on `Measure.infinitePi`, plus the integer-valued specialization `lemma_drift_int`.
3. **Hitting Recurrence & First-Step Calculus (`HittingRecurrence.lean`)**:
   - Uses the strong Markov property at downward level crossings to establish `hittingNegOne_walkFrom_eq_pow` (`ρ ^ (k + 1)`), the fixed-point equation (2) (`eq_rhorec`), strict convexity `strictConvexOn_stepGenFun` on `(0, 1]`, and Lemma 3.1 (`lemma_rhorec`: `0 < ρ < 1` is the unique root of `g(x) = 1` in `(0, 1)`).
   - Proves the `p_{-1} < ρ` observation (`exists_pos_stepProb_pos`, `stepProb_neg_one_lt_rhoProb`), Lemma 3.2 (`lemma_calc_a`, `lemma_calc_b`, `lemma_calc`), and positivity `tauProb_pos`, `sigmaProb_pos`.
4. **Binomial Parity Splitting & Skip-Free Parity Relations (`ParitySplitting.lean`, `SkipFreeParity.lean`)**:
   - Proves even/odd binomial parity identities (`even_binomial_sum`, `odd_binomial_sum`, `binomial_even_prob`, `binomial_odd_prob`) and exact hitting-parity formulas for `-1` starting from `k : ℕ` (`walkLaw_isEvenTime_hittingNegOne`, `isEvenTime_hittingNegOne_walkFrom`, `cond_isEvenTime_hittingNegOne_walkFrom`, and odd counterparts).
   - Proves Theorem 3.1 (`rhoOddProb_gt_half`, `stepGenFun_rho_mul_one_sub_two_rhoOddProb_eq_neg_one`, `tauOddProb_eq`, `theorem_skipfree`) via first-step conditioning for both `T_{-1}` and `T_0^+ < T_{-1}`.
5. **Even/Odd Negativity Events & General Starting State (`EvenOddHitting.lean`)**:
   - Defines `evenNegEvent`, `oddNegEvent`, and `negEvent` and proves Theorem 4.1 (`theorem_even`), Corollary 4.1 (`corollary_odd_prob`, `corollary_odd_inter`, `corollary_odd_inter_eq_div`, `corollary_odd`), and Corollary 4.2 (`corollary_generalstart_even`, `corollary_generalstart_odd`, `corollary_generalstart_inter`, `corollary_generalstart`) via strong-Markov excursion renewal at `returnZeroPos` and `hittingNegOne` plus inclusion-exclusion.
6. **Separable Distributions, Obstructions & Nearly Left-Continuous Walks (`SeparableBasics.lean`, `SeparableWalk.lean`)**:
   - Formalizes Definition 2 (`IsSeparableMeasure`, `IsSeparable`, `isSeparable_iff_exists_indepFun`), the Fubini lattice dichotomy `ae_mem_int_or_half_add_int_of_add_mem_int` (`Y₁ ∈ ℤ` a.s. or `Y₁ ∈ ℤ + 1/2` a.s.), and the explicit `Bin(2, 1/2) - 1` counterexample (`exists_iid_realization_binTwoHalfShifted` over `ℝ` vs. `not_isSeparable_binTwoHalfShifted` over `ℤ`).
   - Proves `ae_neg_one_le_of_conv_sq`, `pos_integral_intCast_of_conv_sq`, analytic uniqueness `eq_of_conv_sq_eq_of_ae_neg_one_le`, `IsSeparable.existsUnique_measure_of_ae_neg_two_le`, even/multi-step subsequence couplings (`hasLaw_walkFrom_even_infinitePi`, `hasLaw_walkFrom_mul_infinitePi`), Corollary 4.3 in all forms (`corollary_asf_of_conv`, `corollary_asf_of_pair`, `corollary_asf_of_iid`, `corollary_asf` covering both non-monotonic and monotonic `ν`), and the `m`-step convolution remark (`remark_convolutionPower`).
7. **Poisson Examples & Joint Intended-Domain Non-Vacuity (`PoissonExamples.lean`)**:
   - Formalizes the Section 3 shifted-Poisson walk `X_n = Y_n - 1` (`Y_n ~ Poi(r)`, `r > 1`) and Section 4 doubly-shifted Poisson walk `X_n + 2 ~ Poi(r)` (`r > 2`), verifying exact PMFs, `g(x) = x⁻¹ exp(r(x - 1))`, transcendental equations for `ρ` and `ρ_odd`, strict numerical enclosures at `r = 3 / 2` (`2 / 5 < ρ < 9 / 20`, `2 / 3 < ρ_odd < 3 / 4`), separability into `poissonShiftedMeasure (r / 2) ∗ poissonShiftedMeasure (r / 2)`, and joint satisfiability of every main theorem at `r = 3 / 2` and `r = 3`.

## Source-to-Lean Correspondence

| Paper Item (`left-continuous_RW.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Def. 1 (`Definition`, lines 128–134) | `Basic.lean` | `IsLeftContinuous`, `stepProb`, `stepGenFun`, `summable_norm_stepProb_mul_zpow`, `stepGenFun_eq_div_add_tsum`, `stepGenFun_eq_pgf_div`, `stepGenFun_one_eq_one` |
| Sec. 2, Lemma 2.1 & integer remark (lines 148–167) | `Drift.lean` | `realWalk`, `lemma_drift_nonneg`, `lemma_drift`, `lemma_drift_int` |
| Sec. 3, eq. (1) (lines 170–185) | `Basic.lean` | `hittingNegOne`, `returnZeroPos`, `IsEvenTime`, `IsOddTime`, `rhoProb`, `rhoOddProb`, `sigmaProb`, `tauProb`, `tauOddProb`, `walkLaw` |
| Sec. 3, Lemma 3.1, eq. (2), & Observation (lines 189–202) | `HittingRecurrence.lean` | `hittingNegOne_walkFrom_eq_pow`, `eq_rhorec`, `strictConvexOn_stepGenFun`, `lemma_rhorec`, `rhoProb_eq_of_stepGenFun_eq_one`, `exists_pos_stepProb_pos`, `stepProb_neg_one_lt_rhoProb` |
| Sec. 3, Lemma 3.2 (lines 205–219) | `HittingRecurrence.lean` | `stepProb_neg_one_add_tauProb_add_sigmaProb_eq_one`, `lemma_calc_a`, `lemma_calc_b`, `lemma_calc`, `tauProb_pos`, `sigmaProb_pos` |
| Sec. 3, Theorem 3.1 (lines 221–274) | `ParitySplitting.lean`, `SkipFreeParity.lean` | `even_binomial_sum`, `binomial_even_prob`, `walkLaw_isEvenTime_hittingNegOne`, `isEvenTime_hittingNegOne_walkFrom`, `cond_isEvenTime_hittingNegOne_walkFrom`, `rhoOddProb_eq_tsum`, `rhoOddProb_gt_half`, `stepGenFun_rho_mul_one_sub_two_rhoOddProb_eq_neg_one`, `tauOddProb_eq`, `theorem_skipfree` |
| Sec. 3, Shifted Poisson Example (`λ > 1`, `λ = 3/2`, lines 276–283) | `PoissonExamples.lean` | `isLeftContinuous_poissonShifted`, `stepProb_poissonShifted_neg_one`, `stepProb_poissonShifted_of_neg_one_le`, `stepGenFun_poissonShifted`, `poissonShiftedStep_joint_theorems`, `poissonShiftedStep_three_halves`, `rhoProb_poissonShiftedStep_three_halves_bounds`, `rhoOddProb_poissonShiftedStep_three_halves_bounds` |
| Sec. 4, Theorem 4.1 (lines 285–328) | `EvenOddHitting.lean` | `evenNegEvent`, `oddNegEvent`, `negEvent`, `theorem_even` |
| Sec. 4, Corollary 4.1 (lines 330–359) | `EvenOddHitting.lean` | `corollary_odd_prob`, `corollary_odd_inter`, `corollary_odd_inter_eq_div`, `corollary_odd` |
| Sec. 4, Corollary 4.2 (lines 364–397) | `EvenOddHitting.lean` | `corollary_generalstart_even`, `corollary_generalstart_odd`, `corollary_generalstart_inter`, `corollary_generalstart` |
| Sec. 4, Def. 2, Fubini dichotomy, & `Bin(2, 1/2) - 1` example (lines 399–413) | `SeparableBasics.lean` | `IsSeparableMeasure`, `IsSeparable`, `isSeparable_iff_exists_indepFun`, `binTwoHalfShifted`, `unifSignedHalf`, `exists_iid_realization_binTwoHalfShifted`, `not_isSeparable_binTwoHalfShifted`, `ae_mem_int_or_half_add_int_of_add_mem_int` |
| Sec. 4, Corollary 4.3 & multi-step remark (lines 414–433) | `SeparableWalk.lean` | `ae_neg_one_le_of_conv_sq`, `pos_integral_intCast_of_conv_sq`, `eq_of_conv_sq_eq_of_ae_neg_one_le`, `IsSeparable.existsUnique_measure_of_ae_neg_two_le`, `hasLaw_walkFrom_even_infinitePi`, `hasLaw_walkFrom_mul_infinitePi`, `corollary_asf_of_conv`, `corollary_asf_of_pair`, `corollary_asf_of_iid`, `corollary_asf`, `remark_convolutionPower` |
| Sec. 4, Doubly-shifted Poisson Example (`λ > 2`, `λ = 3`, lines 435–440) | `PoissonExamples.lean` | `poissonShiftedMeasure`, `map_poissonTwoShifted_eq_conv`, `isSeparable_poissonTwoShifted`, `corollary_asf_poissonTwoShifted`, `corollary_asf_poissonTwoShiftedStep`, `poissonTwoShiftedStep_three` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2407.06903.lean` | 105 |
| `Papers/arxiv-2407.06903/Basic.lean` | 1,014 |
| `Papers/arxiv-2407.06903/Drift.lean` | 271 |
| `Papers/arxiv-2407.06903/HittingRecurrence.lean` | 858 |
| `Papers/arxiv-2407.06903/ParitySplitting.lean` | 666 |
| `Papers/arxiv-2407.06903/SkipFreeParity.lean` | 691 |
| `Papers/arxiv-2407.06903/EvenOddHitting.lean` | 1,120 |
| `Papers/arxiv-2407.06903/SeparableBasics.lean` | 618 |
| `Papers/arxiv-2407.06903/SeparableWalk.lean` | 625 |
| `Papers/arxiv-2407.06903/PoissonExamples.lean` | 1,128 |
| **Total** | **7,096** |
