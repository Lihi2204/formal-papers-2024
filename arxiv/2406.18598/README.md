# CubeSat-Enabled Free-Space Optics: Joint Data Communication and Fine Beam Tracking

Lean 4 formalization of the mathematical channel model, detection rules, error-rate derivations, generalized likelihood ratio test (GLRT) estimator, and spatial beam tracking proposition from `arXiv:2406.18598v1`.

## Formalization Notes

The following typographical discrepancies were identified in the compiled LaTeX source (`CubeSat_data_detection.tex`, `arXiv:2406.18598v1`) while verifying the derivations and proofs in Lean 4 under standard Lean axioms.

1. **Vertical `Q`-function argument in `\eqref{n4}` and `\eqref{x2}` (`CubeSat_data_detection.tex`, lines 364 and 786)**
   - **Source text**: In the second factor (`j`-index) of `h_{2,ij}` (`\eqref{n4}`, line 364) and `h_{2,ij}^2` (`\eqref{x2}`, line 786), the upper integration limit is written as `Q\left(\frac{(j - N_a/2) w_a - w_f/2 - f_c \theta_x}{\sigma_I}\right)`, repeating `- f_c \theta_x` from the horizontal (`i`-index) factor instead of `- f_c \theta_y`.
   - **Formalization**: Evaluating the vertical Gaussian integral over `[(j - 1 - N_a/2) w_a + w_f/2, (j - N_a/2) w_a - w_f/2]` (lines 353–356) yields `- f_c \theta_y` (`apdOverlapY` and `apdCouplingCoeff` in `Papers/arxiv_2406_18598/ChannelModel.lean`). With `- f_c \theta_x`, the Spatial Beam Tracking Proposition fails whenever `\theta_x` and `\theta_y` lie in different cells; `erratum_n4_counterexample` in `Papers/arxiv_2406_18598/BeamTracking.lean` exhibits `N_a = 2, w_a = 2, w_f = 0, \sigma_I = 1, f_c = 1, (\theta_x, \theta_y) = (1/2, -1/4)` strictly inside cell `(2, 1)` where `apdCouplingCoeffTypo` assigns strictly smaller weight to `(2, 1)` than to `(2, 2)`.

2. **Denominator square roots in conditional BER formulas `\eqref{k3}` and `\eqref{k4}` (`CubeSat_data_detection.tex`, lines 538 and 564)**
   - **Source text**: Line 528 states that `\sum_{i=1}^{N_a} \sum_{j=1}^{N_a} n_{ij}[k]` is zero-mean Gaussian with variance `N_a^2 \sigma_0^2 + \sigma_s^2 \sum_{i=1}^{N_a} \sum_{j=1}^{N_a} h_{ij}` (for `s[k] = 1`) and `N_a^2 \sigma_0^2` (for `s[k] = 0`). Equations `\eqref{k3}` and `\eqref{k4}` divide the `Q`-function numerator by the variance rather than the standard deviation `\sqrt{\cdot}` (compare `\eqref{k6}` on line 656, which includes `\sqrt{\cdot}`).
   - **Formalization**: `gaussianReal_add_lt_zero_eq_gaussianQ`, `gaussianReal_sub_gt_zero_eq_gaussianQ`, `ideal_condErr10_gaussianQ`, and `ideal_condErr01_gaussianQ` in `Papers/arxiv_2406_18598/IdealDetection.lean` formalize the exact standard-deviation normalization; `erratum_k3_counterexample` in `Papers/arxiv_2406_18598/BeamTracking.lean` verifies the discrepancy at `N_a = 1, \sigma_0^2 = 4, \sigma_s^2 = 0, \mu = 2, h = 1` (`Q(1/4) \neq Q(1/2)`).

3. **Per-detector positive weight clearing in `\eqref{k1}` and `\eqref{k2}` (`CubeSat_data_detection.tex`, lines 495–502 and 516–522)**
   - **Source text**: In the high-SNR linearization neglecting `n_{ij}^2[k]`, each `(i, j)` summand inside the double sum in `\eqref{k1}` and `\eqref{k2}` is divided by its detector-dependent positive factor `2\mu h_{ij}(\sigma_0^2 + \sigma_s^2 h_{ij}) > 0` (respectively `2\sigma_0^2 \mu h_{ij} > 0`), replacing a positively weighted sum over `(i, j)` with an unweighted sum.
   - **Formalization**: `idealCondErr10NoQuad_eq_neg_weighted_sum` and `idealCondErr01NoQuad_eq_neg_weighted_sum` in `Papers/arxiv_2406_18598/IdealDetection.lean` prove the exact weighted algebraic identities for general heterogeneous gains `h_{ij} > 0`, `erratum_k1_counterexample` in `Papers/arxiv_2406_18598/BeamTracking.lean` exhibits a `2 \times 2` heterogeneous-gain witness where the weighted and unweighted inequalities disagree, and `ideal_condErr10_linear_iff` and `ideal_condErr01_linear_iff` prove exact equivalence when gains are uniform (`h_{ij} = h_0 > 0`, including `N_a = 1`).

4. **Coefficient inside the second square root of the optimal EGC threshold `\eqref{k7}` (`CubeSat_data_detection.tex`, line 667)**
   - **Source text**: Differentiating `\mathbb{P}_{e \mid h_t}^{\mathrm{EGC}}` (`\eqref{k6}`) with respect to `h_{\mathrm{th,EGC}}` and setting the derivative to zero yields `\sigma_s^2 h_t h_{\mathrm{th}}^2 + 2 v_0 \mu h_t h_{\mathrm{th}} - v_0 (\mu^2 h_t^2 + v_1 \ln(v_1 / v_0)) = 0` with `v_0 = N_a^2 \sigma_0^2` and `v_1 = v_0 + \sigma_s^2 h_t`, whose positive root has `+\sigma_s^2 h_t \ln(v_1 / v_0)` inside the second square root rather than `+2 \sigma_s^2 h_t \ln(v_1 / v_0)` as printed in `\eqref{k7}`.
   - **Formalization**: `hasDerivAt_egcCondBer_zero_iff` in `Papers/arxiv_2406_18598/GlrtDetection.lean` characterizes the exact stationary threshold (`egcOptimalThresholdExact`), and `erratum_k7_counterexample` in `Papers/arxiv_2406_18598/BeamTracking.lean` proves that the derivative of `egcCondBer` at `egcThresholdPaper` is nonzero for `N_a = 1, \mu = 1, \sigma_s^2 = 1, \sigma_0 = 1, h_t = 1`.

5. **Summation and `\mu^2` factor in the concentrated GLRT objective `\eqref{d5}` (`CubeSat_data_detection.tex`, lines 746 and 758)**
   - **Source text**: Substituting `h_{ij}^{\mathrm{opt}}` (`\eqref{d4}`) into the joint negative log-likelihood (`\eqref{d1}`) gives a double sum `\sum_{i=1}^{N_a} \sum_{j=1}^{N_a} \sum_{k'' \in \mathcal{K}''} \frac{|r_{ij}[k'']|^2}{\sigma_0^2}` in the second term (printed as `N_a^2 \sum_{k'' \in \mathcal{K}''} \frac{|r_{ij}[k'']|^2}{\sigma_0^2}` with unsummed `(i, j)`) and `\sqrt{\frac{\sigma_s^4}{4\mu^2} + \frac{\mu^2 \sigma_0^4}{\sigma_s^4} + \mu^2 \mathbb{R}_{ij}}` inside the fourth term (printed with `\mu` instead of `\mu^2` multiplying `\sigma_0^4/\sigma_s^4` and `\mathbb{R}_{ij}`).
   - **Formalization**: `glrt_concentrated_obj_eq` in `Papers/arxiv_2406_18598/GlrtDetection.lean` proves the exact concentrated objective identity (`glrtConcentratedObj`), and `erratum_d5_counterexample` in `Papers/arxiv_2406_18598/BeamTracking.lean` witnesses the discrepancy against `glrtConcentratedObjPaperTypo` for `N_a = 2, L = 2`.

## Source & Attribution

- **Title**: *CubeSat-Enabled Free-Space Optics: Joint Data Communication and Fine Beam Tracking*
- **Author(s)**: Hossein Safi, Mohammad Taghi Dabiri, Julian Cheng, Iman Tavakkolnia, Harald Haas
- **Copyright**: Copyright © 2024 Hossein Safi, Mohammad Taghi Dabiri, Julian Cheng, Iman Tavakkolnia, Harald Haas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18598 (`arXiv:2406.18598v1`); arXiv eess.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, derivations, and theorems are formalized inside `namespace Papers.arxiv_2406_18598` and proved unconditionally from Mathlib, `TauCeti`, and `PaperLib.Probability.GaussianTail.MillsRatio` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical Monte-Carlo simulation plots (Section IV) are empirical simulation figures and outside the mathematical theorem scope; all analytical formulas and propositions in Sections II and III are formalized.

## Module Structure

| Module | Source Coverage (`CubeSat_data_detection.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2406_18598.ChannelModel` | Section II (`\eqref{n2}`–`\eqref{xf1}`) | `linkDistance`, `gaussianBeamIntensity`, `integral_gaussianBeamIntensity`, `pointingLossIntegral`, `pointingLossApprox`, `gammaGammaPdf`, `integral_gammaGammaPdf_eq_one`, `hufnagelValleyCn2`, `rytovVariance`, `solidAngleFov`, `solidAngleFov_mem_Icc`, `apdOverlapX`, `apdOverlapY`, `apdCouplingCoeff`, `apdOverlapX_eq_integral`, `apdCouplingCoeff_eq_integral_prod`, `symbolNoiseVar`, `receivedPhotocurrent`, `conditionalSignalPdf` |
| `Papers.arxiv_2406_18598.IdealDetection` | Section III.A.1 (`\eqref{f1}`–`\eqref{k4}`) | `idealLikelihoodProd`, `idealDecisionStat`, `idealDecisionThreshold`, `ideal_ml_iff_decision_rule`, `idealCondBer`, `ideal_condErr10_linear_iff`, `ideal_condErr01_linear_iff`, `ideal_condErr10_gaussianQ`, `ideal_condErr01_gaussianQ` |
| `Papers.arxiv_2406_18598.IdealSpatialTracking` | Section III.A.2 (`\eqref{f5}`–`\eqref{f8}`) | `onesCount`, `idealTrackingStat`, `idealTrackingNoiseVar`, `idealTrackingStat_eq_signal_add_noise`, `idealTrackingNoiseVar_eq`, `idealTrackingLikelihood`, `idealTrackingObj`, `ideal_spatial_tracking_ml_iff` |
| `Papers.arxiv_2406_18598.GlrtDetection` | Sections III.B–C & III.D GLRT (`\eqref{f9}`–`\eqref{d5}`) | `blindSymbolPdf`, `blindSequenceLikelihood`, `egcTotalPhotocurrent_eq`, `egcCondBer`, `egcOptimalThresholdExact`, `hasDerivAt_egcCondBer`, `hasDerivAt_egcCondBer_zero_iff`, `glrtOptimalChannelEst`, `glrt_radicand_pos`, `glrt_optimal_variance_pos`, `hasDerivAt_glrtOneSlotObj`, `glrtOptimalChannelEst_isGlobalMin`, `glrtConcentratedObj`, `glrt_concentrated_obj_eq`, `rankOrderedCandidate`, `onesCount_rankOrderedCandidate` |
| `Papers.arxiv_2406_18598.BeamTracking` | Section III.D Proposition & `\eqref{g1}`–`\eqref{g3}` | `apdOverlapX_le_of_mem_interior`, `apdOverlapY_le_of_mem_interior`, `spatial_beam_tracking_proposition`, `timeAvgPhotocurrent_eq`, `timeAvgNoiseVar_eq`, `noiseless_tracking_argmax` |
| `Papers.arxiv_2406_18598` | Umbrella module | Re-exports `ChannelModel`, `IdealDetection`, `IdealSpatialTracking`, `GlrtDetection`, and `BeamTracking` |

## Statement Notes

Minor typographical discrepancies in five displayed equations of `arXiv:2406.18598v1` (`\eqref{n4}`/`\eqref{x2}`, `\eqref{k1}`–`\eqref{k2}`, `\eqref{k3}`–`\eqref{k4}`, `\eqref{k7}`, and `\eqref{d5}`) are documented alongside compiling counterexamples in `## Formalization Notes`.
