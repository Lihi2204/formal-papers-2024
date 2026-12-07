# CubeSat-Enabled Free-Space Optics: Joint Data Communication and Fine Beam Tracking

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical channel model, detection rules, error-rate derivations, generalized likelihood ratio test (GLRT) estimator, and spatial beam tracking proposition from `arXiv:2406.18598v1`.

## Formalization Notes

The following typographical discrepancies were identified in the compiled LaTeX source (`CubeSat_data_detection.tex`, `arXiv:2406.18598v1`) while verifying the derivations and proofs in Lean 4 under standard Lean axioms.

1. **Vertical `Q`-function argument in Eqs. (17) (`n4`) and (47) (`x2`) (`CubeSat_data_detection.tex`, lines 364 and 786)**
   - **Source text**: In the second factor (`j`-index) of `h_{2,ij}` (Eq. (17), line 364) and `h_{2,ij}^2` (Eq. (47), line 786), the upper integration limit is written as `Q\left(\frac{(j - N_a/2) w_a - w_f/2 - f_c \theta_x}{\sigma_I}\right)`, repeating `- f_c \theta_x` from the horizontal (`i`-index) factor instead of `- f_c \theta_y`.
   - **Formalization**: Evaluating the vertical Gaussian integral over `[(j - 1 - N_a/2) w_a + w_f/2, (j - N_a/2) w_a - w_f/2]` (lines 353–356) yields `- f_c \theta_y` (`apdOverlapY` and `apdCouplingCoeff` in `Papers/arxiv_2406_18598/ChannelModel.lean`). With `- f_c \theta_x`, the Spatial Beam Tracking Proposition fails whenever `\theta_x` and `\theta_y` lie in different cells; `erratum_n4_counterexample` in `Papers/arxiv_2406_18598/BeamTracking.lean` exhibits `N_a = 2, w_a = 2, w_f = 0, \sigma_I = 1, f_c = 1, (\theta_x, \theta_y) = (1/2, -1/4)` strictly inside cell `(2, 1)` where `apdCouplingCoeffTypo` assigns strictly smaller weight to `(2, 1)` than to `(2, 2)`.

2. **Denominator square roots in conditional BER formulas Eqs. (27) (`k3`) and (28) (`k4`) (`CubeSat_data_detection.tex`, lines 538 and 564)**
   - **Source text**: Line 528 states that `\sum_{i=1}^{N_a} \sum_{j=1}^{N_a} n_{ij}[k]` is zero-mean Gaussian with variance `N_a^2 \sigma_0^2 + \sigma_s^2 \sum_{i=1}^{N_a} \sum_{j=1}^{N_a} h_{ij}` (for `s[k] = 1`) and `N_a^2 \sigma_0^2` (for `s[k] = 0`). Equations (27) and (28) divide the `Q`-function numerator by the variance rather than the standard deviation `\sqrt{\cdot}` (compare Eq. (39) on line 656, which includes `\sqrt{\cdot}`).
   - **Formalization**: `gaussianReal_add_lt_zero_eq_gaussianQ`, `gaussianReal_sub_gt_zero_eq_gaussianQ`, `ideal_condErr10_gaussianQ`, and `ideal_condErr01_gaussianQ` in `Papers/arxiv_2406_18598/IdealDetection.lean` formalize the exact standard-deviation normalization; `erratum_k3_counterexample` in `Papers/arxiv_2406_18598/BeamTracking.lean` verifies the discrepancy at `N_a = 1, \sigma_0^2 = 4, \sigma_s^2 = 0, \mu = 2, h = 1` (`Q(1/4) \neq Q(1/2)`).

3. **Per-detector positive weight clearing in Eqs. (25) (`k1`) and (26) (`k2`) (`CubeSat_data_detection.tex`, lines 487–502 and 507–522)**
   - **Source text**: Moving from Eq. (22) to the first line of Eq. (25) (lines 487–493) already clears the detector-dependent positive denominator `\sigma_0^2 \sigma_s^2 h_{ij} + \sigma_0^4 > 0` inside each `(i, j)` summand of the double sum (whereas the first line of Eq. (26), lines 507–514, preserves that denominator). Then, in the high-SNR linearization neglecting `n_{ij}^2[k]`, each `(i, j)` summand inside the double sum is divided by its detector-dependent positive factor `2\mu h_{ij}(\sigma_0^2 + \sigma_s^2 h_{ij}) > 0` in Eq. (25) (lines 495–502) and `2\sigma_0^2 \mu h_{ij} / (\sigma_0^2 \sigma_s^2 h_{ij} + \sigma_0^4) = 2\mu h_{ij} / (\sigma_s^2 h_{ij} + \sigma_0^2) > 0` in Eq. (26) (lines 516–522; the missing denominator `\sigma_0^2 \sigma_s^2 h_{ij} + \sigma_0^4` appears inverted in the log-term coefficient on line 519), replacing a positively weighted sum over `(i, j)` with an unweighted sum.
   - **Formalization**: `idealDecisionStat_sub_threshold_at_one`, `idealCondErr10NoQuad_eq_neg_weighted_sum`, `idealDecisionStat_sub_threshold_at_zero`, and `idealCondErr01NoQuad_eq_neg_weighted_sum` in `Papers/arxiv_2406_18598/IdealDetection.lean` prove the exact algebraic identities for general positive gains `h_{ij} > 0`, and `ideal_ml_err01_iff` proves equivalence between Eq. (22) and the first line of Eq. (26) for arbitrary gains. Because Eq. (25) already clears `\sigma_0^2 \sigma_s^2 h_{ij} + \sigma_0^4` at lines 487–493, `ideal_ml_err10_iff_uniform` restricts exact Eq. (22) ↔ Eq. (25) (first-line) equivalence to uniform channel gains (`h_{ij} = h_0 \ge 0`, including `N_a = 1`), and `ideal_condErr10_linear_iff` and `ideal_condErr01_linear_iff` prove exact equivalence for the linearized inequalities under uniform positive gains (`h_{ij} = h_0 > 0`, including `N_a = 1`); `erratum_k1_counterexample` in `Papers/arxiv_2406_18598/BeamTracking.lean` exhibits a `2 \times 2` heterogeneous-gain witness where the weighted and unweighted linearized inequalities disagree.

4. **Coefficient inside the second square root of the optimal EGC threshold Eq. (40) (`k7`) (`CubeSat_data_detection.tex`, line 667)**
   - **Source text**: Differentiating `\mathbb{P}_{e \mid h_t}^{\mathrm{EGC}}` (Eq. (39)) with respect to `h_{\mathrm{th,EGC}}` and setting the derivative to zero yields `\sigma_s^2 h_t h_{\mathrm{th}}^2 + 2 v_0 \mu h_t h_{\mathrm{th}} - v_0 (\mu^2 h_t^2 + v_1 \ln(v_1 / v_0)) = 0` with `v_0 = N_a^2 \sigma_0^2` and `v_1 = v_0 + \sigma_s^2 h_t`, whose positive root has `+\sigma_s^2 h_t \ln(v_1 / v_0)` inside the second square root rather than `+2 \sigma_s^2 h_t \ln(v_1 / v_0)` as printed in Eq. (40).
   - **Formalization**: `hasDerivAt_egcCondBer_zero_iff` in `Papers/arxiv_2406_18598/GlrtDetection.lean` characterizes the exact stationary threshold (`egcOptimalThresholdExact`), and `erratum_k7_counterexample` in `Papers/arxiv_2406_18598/BeamTracking.lean` proves that the derivative of `egcCondBer` at `egcThresholdPaper` is nonzero for `N_a = 1, \mu = 1, \sigma_s^2 = 1, \sigma_0 = 1, h_t = 1`.

5. **Summation and `\mu^2` factor in the concentrated GLRT objective Eq. (45) (`d5`) (`CubeSat_data_detection.tex`, lines 746 and 758)**
   - **Source text**: Substituting `h_{ij}^{\mathrm{opt}}` (Eq. (44)) into the joint negative log-likelihood (Eq. (41)) gives a double sum `\sum_{i=1}^{N_a} \sum_{j=1}^{N_a} \sum_{k'' \in \mathcal{K}''} \frac{|r_{ij}[k'']|^2}{\sigma_0^2}` in the second term (printed as `N_a^2 \sum_{k'' \in \mathcal{K}''} \frac{|r_{ij}[k'']|^2}{\sigma_0^2}` with unsummed `(i, j)`) and `\sqrt{\frac{\sigma_s^4}{4\mu^2} + \frac{\mu^2 \sigma_0^4}{\sigma_s^4} + \mu^2 \mathbb{R}_{ij}}` inside the fourth term (printed with `\mu` instead of `\mu^2` multiplying `\sigma_0^4/\sigma_s^4` and `\mathbb{R}_{ij}`).
   - **Formalization**: `glrt_concentrated_obj_eq` in `Papers/arxiv_2406_18598/GlrtDetection.lean` proves the exact concentrated objective identity (`glrtConcentratedObj`), and `erratum_d5_counterexample` in `Papers/arxiv_2406_18598/BeamTracking.lean` witnesses the discrepancy against `glrtConcentratedObjPaperTypo` for `N_a = 2, L = 2`.

## Source & Attribution

- **Title**: *CubeSat-Enabled Free-Space Optics: Joint Data Communication and Fine Beam Tracking*
- **Author(s)**: Hossein Safi, Mohammad Taghi Dabiri, Julian Cheng, Iman Tavakkolnia, Harald Haas
- **Copyright**: Copyright © 2024 Hossein Safi, Mohammad Taghi Dabiri, Julian Cheng, Iman Tavakkolnia, Harald Haas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18598 (`arXiv:2406.18598v1`); arXiv eess.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, derivations, and theorems are formalized inside `namespace Papers.arxiv_2406_18598` and proved unconditionally from Mathlib, `TauCeti`, `PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind`, `PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection`, and `PaperLib.Probability.GaussianTail.MillsRatio` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical Monte-Carlo simulation plots (Section IV) are empirical simulation figures and outside the mathematical theorem scope; all analytical formulas and propositions in Sections II and III are formalized.

## Module Structure

| Module | Source Coverage (`CubeSat_data_detection.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2406_18598.ChannelModel` | Section II (Eqs. (1)–(20)) | `linkDistance`, `gaussianBeamIntensity`, `integral_gaussianBeamIntensity`, `pointingLossIntegral`, `pointingLossApprox`, `gammaGammaPdf`, `integral_gammaGammaPdf_eq_one`, `hufnagelValleyCn2`, `rytovVariance`, `solidAngleFov`, `solidAngleFov_mem_Icc`, `apdOverlapX`, `apdOverlapY`, `apdCouplingCoeff`, `apdOverlapX_eq_integral`, `apdCouplingCoeff_eq_integral_prod`, `symbolNoiseVar`, `receivedPhotocurrent`, `conditionalSignalPdf` |
| `Papers.arxiv_2406_18598.IdealDetection` | Section III.A.1 (Eqs. (21)–(28)) | `idealLikelihoodProd`, `idealDecisionStat`, `idealDecisionThreshold`, `ideal_ml_iff_decision_rule`, `idealCondBer`, `ideal_ml_err10_iff_uniform`, `ideal_ml_err01_iff`, `ideal_condErr10_linear_iff`, `ideal_condErr01_linear_iff`, `ideal_condErr10_gaussianQ`, `ideal_condErr01_gaussianQ` |
| `Papers.arxiv_2406_18598.IdealSpatialTracking` | Section III.A.2 (Eqs. (29)–(32)) | `onesCount`, `idealTrackingStat`, `idealTrackingNoiseVar`, `idealTrackingStat_eq_signal_add_noise`, `idealTrackingNoiseVar_eq`, `idealTrackingLikelihood`, `idealTrackingObj`, `ideal_spatial_tracking_ml_iff` |
| `Papers.arxiv_2406_18598.GlrtDetection` | Sections III.B–C & III.D GLRT (Eqs. (33)–(45)) | `blindSymbolPdf`, `blindSequenceLikelihood`, `egcTotalPhotocurrent_eq`, `egcTotalVariance_eq`, `egcCondBer`, `egcCondBer_eq_avg_error_prob`, `egcOptimalThresholdExact`, `hasDerivAt_egcCondBer`, `hasDerivAt_egcCondBer_zero_iff`, `glrtJointLikelihood`, `neg_two_mul_log_glrtJointLikelihood`, `glrt_joint_ml_iff_nll`, `glrt_channel_ml_iff`, `glrtOptimalChannelEst`, `glrt_radicand_pos`, `glrt_optimal_variance_pos`, `hasDerivAt_glrtOneSlotObj`, `glrtOptimalChannelEst_isGlobalMin`, `glrt_joint_likelihood_le_optimal`, `glrtConcentratedObj`, `glrt_concentrated_obj_eq`, `glrt_concentrated_ml_iff`, `rankOrderedCandidate`, `onesCount_rankOrderedCandidate` |
| `Papers.arxiv_2406_18598.BeamTracking` | Section III.D Proposition & Eqs. (46)–(50) | `apdOverlapX_le_of_mem_interior`, `apdOverlapY_le_of_mem_interior`, `spatial_beam_tracking_proposition`, `timeAvgPhotocurrent_eq`, `timeAvgNoiseVar_eq`, `noiseless_tracking_argmax` |

## Statement Notes

Minor typographical discrepancies in five displayed equations of `arXiv:2406.18598v1` (Eqs. (17)/(47), (25)–(26), (27)–(28), (40), and (45)) are documented alongside compiling counterexamples in `## Formalization Notes`.
