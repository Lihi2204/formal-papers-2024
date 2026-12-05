# Adaptivity is not helpful for Pauli channel learning (`arXiv:2403.09033`)

Lean 4 (`v4.36.0`) formalization of Xuan Du Trinh and Nengkun Yu,
*"Adaptivity is not helpful for Pauli channel learning"* (`arXiv:2403.09033`,
DOI `10.22331/q-2025-09-24-1864`), proving the Bell-measurement bisimulation,
non-adaptivity of Pauli channel learning/testing/estimation, tight `ℓ_p` learning
complexity, white-noise uniformity testing bounds, sublinear noise-level (Shannon
entropy and support size) estimation, and Magesan–Gambetta–Emerson diamond-distance
estimation unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Adaptivity is not helpful for Pauli channel learning*
- **Author(s)**: Xuan Du Trinh, Nengkun Yu
- **Copyright**: Copyright © 2024 Xuan Du Trinh, Nengkun Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09033 (`arXiv:2403.09033`); DOI: https://doi.org/10.22331/q-2025-09-24-1864
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Formalized Claims

All declarations live under `namespace Papers.arxiv_2403_09033` and are exported via
`Papers/arxiv_2403_09033.lean`. Every cited classical complexity bound (Waggoner 2015,
Valiant–Valiant 2011/2017, Jiao–Venkat–Han–Weissman 2015/2018, Magesan–Gambetta–Emerson
2012, Fannes–Audenaert 2007) is proved directly from first principles in Lean 4 without
axioms or `sorry`s. Where literal statements in `arXiv:2403.09033` require boundary
qualifications or have counterexamples (see [Formalization Notes](#formalization-notes)),
both public refutation theorems and sharp repaired theorems are proved.

### Claim-by-Claim Map (`main.tex`)

| Paper Item | Source Location | Lean Declaration(s) (`Papers.arxiv_2403_09033.*`) |
| --- | --- | --- |
| Def. 1 (Pauli Channel) | `main.tex:90-115` | `pauliMatrix`, `nPauliOp`, `pauliChannel`, `pauliChannelLin`, `QuantumChannel.ofPauli` |
| Def. 2 (Learning Complexity) | `main.tex:121-128` | `AdaptiveQuantumAlgorithm`, `IsClassicalLearner`, `IsPauliLearner` |
| Def. 3 (Channel Distance Metrics) | `main.tex:142-157` | `lpDist` (`1 ≤ p ≤ ∞`) |
| Theorem 1 (Main Bisimulation) | `main.tex:192-199, 357-362` | `pauliChannel_simulated_by_pmf`, `bellSamplingAlgorithm_outputDist`, `tight_bounds_of_sampling`, `bisimulation_one_sample_one_query` |
| Theorem 2 (Adaptivity Is Not Helpful) | `main.tex:204-207, 421-428` | `outputDist_eq_iid_bind`, `nonAdaptiveBellAlgorithm_outputDist`, `adaptivity_not_helpful`, `exists_pauliLearner_iff_exists_classicalLearner`, `exists_pauliWhiteNoiseTester_iff_exists_lpUniformityTester`, `twoChannel_adaptivity_not_helpful` |
| Lemma 1 (Bell Measurement on Choi State) | `main.tex:339-345` | `nBellState`, `nBellPOVM`, `choiState_pauliChannel`, `bellMeasurement_pauliChannel` |
| Lemma 2 (Tight Bounds of Sampling Task) | `main.tex:390-413` | `tight_bounds_of_sampling`, `not_exists_pauli_state_cloner` |
| Algorithm 1 (Learning Pauli Channel) | `main.tex:438-451` | `empiricalDist`, `empiricalLearner`, `pauliLearningAlgorithm` |
| Lemma 3 (Learning Upper Bounds) | `main.tex:453-463` | `lemma_exact_upper_bound_learning` |
| Lemma 4 (Learning Lower Bounds) | `main.tex:465-479` | `lemma_lower_bound_learning`, `exists_zeroSample_pauliLearner_of_ge_sqrt_one_sub` |
| Corollary 1 (Pauli Learning Complexity) | `main.tex:212-223, 484-485` | `corollary_tight_bound_learning_regime1`, `corollary_tight_bound_learning_regime2`, `corollary_tight_bound_learning_regime3`, `corollary_tight_bound_learning_regime4` |
| Lemma 5 & Table 2 (Classical Uniformity Testing) | `main.tex:518-556` | `l2CollisionTester`, `maxFreqTester`, `lemma_uniformity_testing_classical_le_two`, `lemma_uniformity_testing_classical_gt_two`, `isLpUniformityTester_maxFreqTester_top` |
| Corollary 2 & Table 1 (White Noise Testing) | `main.tex:226-233, 265-288` | `corollary_testing_white_noise_le_two`, `corollary_testing_white_noise_gt_two`, `corollary_testing_white_noise_top_repaired` |
| Def. 4 (Shannon Entropy) & Fannes–Audenaert | `main.tex:562-568, 578-583` | `shannonEntropy`, `shannonEntropy_pauli_bounds`, `abs_shannonEntropy_sub_le`, `fannes_audenaert_pauli` |
| Def. 5 (Support Size) | `main.tex:570-572` | `supportSize` |
| Lemma 6 (Estimate Unseen) | `main.tex:605-613` | `supportSizeEstimator`, `entropyEstimator`, `lemma6_supportSize_upper`, `lemma6_entropy_upper`, `lemma6_estimate_unseen`, `lemma6_supportSize_lower`, `lemma6_entropy_lower` |
| Corollaries 3 & 5 (Noise Level Estimation) | `main.tex:241-247, 617-627` | `IsPauliEntropyEstimator`, `IsPauliSupportSizeEstimator`, `corollary3_5_pauli_noise_level_upper`, `corollary3_5_pauli_entropy_lower`, `corollary3_5_pauli_supportSize_lower` |
| Def. 6 (Diamond Distance) & Eq. (645), (650) | `main.tex:633-651` | `diamondDist`, `diamondDist_pauliChannel`, `abs_lpDist_one_sub_le`, `abs_diamondDist_pauliChannel_sub_le` |
| Lemma 7 (Sublinear `ℓ₁`-Distance Estimation) | `main.tex:655-663` | `l1DistanceEstimator`, `lemma7_l1_upper`, `lemma7_l1_lower`, `lemma7_l1_estimation` |
| Corollaries 4 & 6 (Diamond Distance Estimation) | `main.tex:249-252, 667-674` | `TwoChannelAdaptiveAlgorithm`, `IsPauliDiamondEstimator`, `corollary4_6_pauli_diamond_upper`, `corollary4_6_pauli_diamond_lower`, `corollary4_6_pauli_diamond_estimation` |
| Non-Vacuity Witnesses | — | `pauli_diamond_concrete_witness`, `pauli_specifications_jointly_inhabited` |

## Module Structure

| Module | Role |
| --- | --- |
| `Papers/arxiv_2403_09033.lean` | Umbrella module re-exporting all 25 leaf modules. |
| `Defs.lean` | Pauli operators/channels, `QuantumChannel`, `AdaptiveQuantumAlgorithm`, `lpDist`, `shannonEntropy`, `supportSize`, `diamondDist`, and task specifications. |
| `Bisimulation.lean` | Bell basis & POVM, Lemma 1, trajectory multilinearity, `nonAdaptiveBellAlgorithm`, Lemma 2, Theorem 1, Theorem 2, and classical-quantum equivalences. |
| `Learning.lean` | Algorithm 1 (`empiricalDist`, `pauliLearningAlgorithm`), Lemma 3, Lemma 4, large-`ε` boundary counterexample, and Corollary 1 (all 4 regimes). |
| `WhiteNoiseBase.lean` | `l2CollisionTester`, `maxFreqTester`, `1 ≤ p ≤ 2` lower/upper bounds for Lemma 5 and Corollary 2. |
| `WhiteNoise.lean` | `2 < p ≤ ∞` bounds for Lemma 5 and Corollary 2, 4 public `p = ∞` Table 1/2 sufficiency refutations, and repaired `p = ∞` sufficiency. |
| `PolynomialApprox.lean` | Chebyshev `T_K` bounds, `suppIndicatorPoly`, and `xLogXPoly` best-polynomial approximations. |
| `AbsApprox.lean` | Trigonometric Fourier-series and bivariate polynomial approximations `absPoly`, `absSubPoly2DEval` for `|x - y|`. |
| `BinomialEstimators.lean` | Binomial Chernoff/central-moment bounds, unbiased `fallingEst` / `bernsteinCoeff` estimators, McDiarmid bounded-differences concentration, and median-of-means. |
| `MomentMatching.lean` | Poissonization, moment-matching TV bound, histogram fibers, and product-prior lower-bound engine. |
| `JacksonKernel.lean` | Fejér and Jackson kernels, signed measures `jacksonMuP`/`jacksonMuM`, and trigonometric moment identities. |
| `JacksonNoisePairs.lean` | Explicit moment-matching pairs for support size, Shannon entropy, and `ℓ₁` Regime 1. |
| `JacksonL1Regime2.lean` | Explicit moment-matching pair for `ℓ₁` Regime 2 (`Ω(k / (ε² log k))`). |
| `SupportSize.lean` | Sublinear `supportSizeEstimator`, `lemma6_supportSize_upper`, `lemma6_supportSize_lower`, and `disproof_supportSize_literal_inv_eps_sq`. |
| `EntropyBase.lean` | Fannes–Audenaert inequality, plug-in median-of-means entropy estimator, `lemma6_entropy_lower`, and `disproof_entropy_literal_inv_eps_sq`. |
| `EntropySplitAux.lean` | Sample-split smooth-ramp polynomial/plug-in entropy estimator, bounded differences, and bias control. |
| `EntropyEst.lean` | `lemma6_entropy_upper` (`O(k / (ε² log k))` with `1 - exp(-k^α)` success). |
| `NoiseLevel.lean` | Real-estimator derandomization, `lemma6_estimate_unseen`, Corollaries 3 & 5, and Pauli small-`ε` refutations. |
| `PairedEstimators.lean` | Bivariate symmetric unbiased estimators `pairedSymmEst`, exact expectation, variance, and coefficient bounds. |
| `L1EstAux.lean` | Split-sample `l1DistanceEstimator`, smooth ramps, branch polynomials, and step bounds. |
| `L1EstDiffs.lean` | Bounded-differences sensitivity (`l1SplitTotal_bounded_diffs`) for McDiarmid concentration. |
| `L1EstBiasAux.lean` | Paired Bernstein tails and light-branch bias analysis. |
| `L1EstCloseBranch.lean` | Close-branch bivariate polynomial bias analysis. |
| `L1EstLower.lean` | `lemma7_l1_lower` (`Ω(k / (ε² log k))` adaptive lower bound across all `0 < ε ≤ ε₀`). |
| `L1EstUpper.lean` | `lemma7_l1_upper` and `lemma7_l1_estimation` (`Θ(k / (ε² log k))` for Lemma 7). |
| `DiamondEstimation.lean` | Magesan–Gambetta–Emerson identity (`diamondDist_pauliChannel`), triangle reduction, two-channel Bell bisimulation, Corollaries 4 & 6, and joint non-vacuity witnesses. |

## Formalization Notes

During formalization of `arXiv:2403.09033`, five boundary or literal-statement issues in the
source preprint were identified and resolved with explicit Lean counterexamples and sharp
repaired statements under standard Lean axioms:

1. **Table 2 regime boundary for `2 < p < ∞` (`main.tex:545-547`)**:
   Table 2 lists the regime split as `ε ≤ √k` vs. `ε > √k`, whereas `ε ∈ (0, 1)` satisfies
   `ε < √k` for all `k ≥ 1`. Comparing with Table 1 (`main.tex:277-279`, where `k = 4^n`
   has boundary `1 / 2^n = 1 / √k`), the intended boundary is `1 / √k`. We formalize the
   sharp `1 / √k` threshold in `lemma_uniformity_testing_classical_gt_two` and
   `corollary_testing_white_noise_gt_two`.

2. **Table 1 & Table 2 `p = ∞` sufficiency bounds (`main.tex:281-283, 549-551`)**:
   Both tables state that `O(log(k) / (k ε²))` (resp. `O(n / (4^n ε²))`) samples suffice for
   `ε ≤ Θ(log(k) / k)` and `O(1 / ε)` samples suffice for `ε > Θ(log(k) / k)` in `ℓ_∞`
   uniformity testing. However, in the intermediate regime `log(k) / k ≪ ε ≪ 1 / √k` (and
   also near `ε = c · log(k) / k`), testing a single spike of mass `1/k + 2ε` against `U_k`
   requires `Ω(log(k) / ε)` samples, strictly exceeding both `O(1 / ε)` and
   `O(log(k) / (k ε²))` in their respective regimes. We prove all four public refutations:
   - `Papers.arxiv_2403_09033.disproof_classical_top_sufficiency_regime1`
   - `Papers.arxiv_2403_09033.disproof_classical_top_sufficiency_regime2`
   - `Papers.arxiv_2403_09033.disproof_pauli_top_sufficiency_regime1`
   - `Papers.arxiv_2403_09033.disproof_pauli_top_sufficiency_regime2`

   We also prove the sharp repaired `p = ∞` sufficiency bounds via `maxFreqTester`
   (`O(log(k) / (k ε²))` for `ε ≤ 4/k` and `O(log(k) / ε)` for `ε > 4/k`, matching
   `O(1 / ε)` for `ε > 1 / √k` via `l2CollisionTester`) in
   `isLpUniformityTester_maxFreqTester_top` and `corollary_testing_white_noise_top_repaired`.

3. **Large-`ε` boundary in Lemma 4 and Corollary 1 (`main.tex:215-219, 465-479`)**:
   For `2 ≤ p ≤ ∞` and `ε > √(1 - 4⁻ⁿ)` (a nonempty subinterval of `(0, 1)` for every
   `n ≥ 1`), the zero-query constant estimator outputting `U_{4^n}` achieves `ℓ_p` error
   `< ε` with probability `1`, as proved in
   `Papers.arxiv_2403_09033.exists_zeroSample_pauliLearner_of_ge_sqrt_one_sub`. Accordingly,
   our lower bounds in `lemma_lower_bound_learning` and
   `corollary_tight_bound_learning_regime1`–`corollary_tight_bound_learning_regime4` require
   `ε ≤ 1/24` (Regime 1) or `ε ≤ 1/4` (Regimes 2–4), while all upper bounds hold for all
   `ε ∈ (0, 1)`.

4. **Small-`ε` optimality claim in Lemma 6 and Corollaries 3 & 5 (`main.tex:245, 611, 624`)**:
   While `O((1 / ε²) · (k / log k))` (resp. `O((1 / ε²) · (4^n / n))`) samples/queries are
   sufficient for all `ε ∈ (0, 1)` (proved unconditionally in `lemma6_estimate_unseen` and
   `corollary3_5_pauli_noise_level_upper`), the literal optimality claim `Ω((1 / ε²) · (k / log k))`
   does not hold uniformly as `ε → 0⁺` for fixed `k` (or `4^n`):
   - For support size under `P(i) ∉ (0, 1/k)`, the empirical support size recovers `S(P)`
     exactly with probability `≥ 1 - exp(-k^{1/8})` using `O(k (log k + k^{1/8}))` samples,
     independent of `ε`.
   - For Shannon entropy, a median-of-means plug-in estimator achieves additive error `< ε`
     using `O((log k)² / ε² + k / ε)` samples, which is `o(k / (ε² log k))` when
     `ε ≪ 1 / k`.

   We prove all four public refutations:
   - `Papers.arxiv_2403_09033.disproof_supportSize_literal_inv_eps_sq`
   - `Papers.arxiv_2403_09033.disproof_entropy_literal_inv_eps_sq`
   - `Papers.arxiv_2403_09033.disproof_pauliSupportSize_literal_inv_eps_sq`
   - `Papers.arxiv_2403_09033.disproof_pauliEntropy_literal_inv_eps_sq`

   Alongside these refutations, we prove the tight constant-error lower bounds `Ω(k / log k)`
   and `Ω(4^n / n)` for all `0 < ε ≤ ε₀` in `lemma6_supportSize_lower`,
   `lemma6_entropy_lower`, `corollary3_5_pauli_supportSize_lower`, and
   `corollary3_5_pauli_entropy_lower` (whereas for `ℓ₁` / diamond distance, `Ω(k / (ε² log k))`
   and `Ω(4^n / (n ε²))` hold unconditionally for all `0 < ε ≤ ε₀`, as proved in
   `lemma7_l1_lower` and `corollary4_6_pauli_diamond_lower`).

5. **Proof method of Lemma 2 (`main.tex:390-413`)**:
   The informal proof of Lemma 2 appeals to quantum no-cloning on the Choi state; in Lean we
   establish `tight_bounds_of_sampling` directly by comparing polynomial degrees in the
   channel parameters `P(i)` (via `outputDist_eq_iid_bind` and `N > M` degree separation on
   Bernoulli Pauli channels), and we also formalize the quantum no-cloning statement for
   Pauli Choi states in `not_exists_pauli_state_cloner`.

## Upstream Dependencies Reused

- **`Cslib`**: `Cslib.Probability.PMF`, `Cslib.Probability.StatisticalDistance` (`dist` / TV distance).
- **`CslibFrontier`**: `CslibFrontier.Foundations.LinearAlgebra.Matrix.{Kronecker,PolarDecomposition}` (`Matrix.traceNorm`, `Matrix.re_trace_conjTranspose_mul_le_traceNorm`, `Matrix.traceNorm_isometry_conj`), `CslibFrontier.Foundations.Quantum.{Bell,DensityMatrix,Pauli,POVM}` (`IsDensityMatrix`, `pureState`, `maxEntangled`, `POVM`, `pauliX/Y/Z`, `traceDistance`), `CslibFrontier.Probability.{Entropy,IID,PMF}` (`shannonEntropy`, `iid`, `uniformOfFintype`).
- **`Mathlib`**: finite probability (`PMF`), real/complex analysis, Chebyshev polynomials (`Polynomial.Chebyshev`), matrix spectrum & positive semidefiniteness (`Matrix.IsHermitian`, `Matrix.PosSemidef`), and BigOperators.
