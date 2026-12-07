# LightCode: Light Analytical and Neural Codes for Channels with Feedback (`arXiv:2403.10751v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical feedback coding schemes, neural feedback coding architecture, closed-loop noisy and noiseless channel protocols, error probability bounds, and complexity/interpretability analyses in *LightCode: Light Analytical and Neural Codes for Channels with Feedback* (`arXiv:2403.10751v3`).

## Formalization Notes

The notes below record statement, normalization, and figure-vs.-table accounting discrepancies encountered while formalizing the compiled LaTeX source of Sravan Kumar Ankireddy, Krishna Narayanan, and Hyeji Kim, *LightCode: Light Analytical and Neural Codes for Channels with Feedback* (`arXiv:2403.10751v3`). For each item, the Lean formalization includes both a counterexample or exact discrepancy witness on canonical carriers under the paper's standing hypotheses and the corresponding amended statement.

---

### 1. Ternary MAP Amplitude Factor `1 / p` vs. `1 / √p` and `K ≥ 2` Multi-Step Tail

- **Compiled source locations**:
  - Section III-B, Eq. (11) (`analytical.tex`, line 232):
    $$p_{\mathrm{GN}} = 2(1 - p_{\mathrm{GN1}}) Q\!\left(\gamma \sqrt{\frac{P}{\sigma_{ff}^2}}\right) + p_{\mathrm{GN1}} Q\!\left(\left(\frac{1}{p_{\mathrm{GN1}}} - \gamma\right)\sqrt{\frac{P}{\sigma_{ff}^2}}\right).$$
  - Section IV, Theorem 1, Eq. (13) (`powerblast.tex`, line 89) and proof step Eq. (17) (`powerblast.tex`, line 120):
    $$p_{\mathrm{PB}} = 2(1 - p_{\mathrm{SK}}) Q\!\left(\gamma \sqrt{\frac{P}{\sigma_{ff}^2}}\right) + p_{\mathrm{SK}} Q\!\left(\left(\frac{1}{p_{\mathrm{SK}}} - \gamma\right)\sqrt{\frac{P}{\sigma_{ff}^2}}\right).$$
- **Mathematical note**:
  Under a symmetric ternary distribution $U \in \{-1, 0, +1\}$ with $\mathbb{P}(U = 0) = 1 - p$ and $\mathbb{P}(U = \pm 1) = p / 2$ ($0 < p < 1$), normalizing $\mathbb{E}[X_D^2] = P$ gives transmit amplitude $\sqrt{P / p}$, so after normalizing by forward noise standard deviation $\sigma_{ff}$ ($S = P / \sigma_{ff}^2$), the nonzero constellation points lie at $\pm \sqrt{S / p} = \pm (1 / \sqrt{p})\sqrt{S}$ rather than $\pm (1 / p)\sqrt{S}$ (note that the MAP threshold $\gamma = \frac{1}{2\sqrt{p}} + \frac{\sqrt{p}}{S}\ln\frac{2(1-p)}{p}$ in Section III-B, Eq. (12) already uses midpoint $\frac{1}{2\sqrt{p}}$). Because $0 < p < 1$ implies $1 / \sqrt{p} < 1 / p$ and $Q$ is strictly decreasing, the printed $1 / p$ term strictly underestimates the true ternary MAP error probability whenever $\gamma > 0$. In addition, for $K = 1$ (BPSK), the Phase-1 PAM index error $U = \hat{M} - M$ takes values exclusively in $\{-1, 0, +1\}$, making the repaired ternary MAP formula exact for the unconditioned protocol; for $K \ge 2$ ($2^K \ge 4$), multi-step Phase-1 index errors $\lvert U \rvert \ge 2$ occur with positive probability $2(1 - 2\cdot 2^{-K})\,Q(3\eta_K / \sqrt{v_1})$ (carrying a $9\times$ larger quadratic exponent than single-step errors).
- **Counterexample and formalization**:
  - Strict underestimation counterexamples: `ternaryMapErrProb_inv_arg_lt`, `printedGnErrProb_lt_gnMapErrProb`, `printedGnErrProb_lt_gnMapErrProb_rate_3_9`, `printedPowerBlastErrProb_lt_repaired`, and `printedPowerBlastErrProb_lt_repaired_rate_3_9`.
  - Repaired ternary MAP formulas and Chernoff bound: `InformationTheory.ternaryMapErrProb_eq`, `gnMapErrProb_eq`, `powerBlast_theorem1_repaired`, `powerBlast_chernoff_bound`, `powerBlast_full_protocol_errProb_eq_bpsk` (exact for $K = 1$), `pamIndexDiffGeTwoProb_eq`, `powerBlast_full_protocol_errProb_le`, and `powerBlastCode_full_protocol_errProb_le` (unconditioned upper bounds for $K \ge 2$).

---

### 2. Round-$D$ Transmit Power Normalization in Algorithm 2

- **Source location**: Section IV, Algorithm 2 (`powerblast.tex`, line 42): $x_D = \sqrt{P}\,U / \sigma_{ff}$.
- **Mathematical note**:
  When $U \in \{-1, 0, +1\}$ has non-zero probability $p_1 = \mathbb{P}(U \neq 0)$, the printed signal $x_D = \sqrt{P}\,U / \sigma_{ff}$ has second moment $\mathbb{E}[x_D^2] = (P / \sigma_{ff}^2)\, p_1$, which differs from the round power budget $P$ whenever $p_1 \neq \sigma_{ff}^2$ (for instance at unit power $P = 1$ and unit noise variance $\sigma_{ff}^2 = 1$, where $0 < p_1 < 1$). Scaling by the Phase-1 error standard deviation, $x_D = \sqrt{P / p_1}\,U$, as used in the proof of Theorem 1 (`powerblast.tex`, line 117), achieves exact Round-$D$ average power $P$ and total $D$-round sum power $D P$.
- **Counterexample and formalization**:
  - Counterexamples: `printedAlg2RoundDTx_second_moment`, `printedAlg2RoundDTx_second_moment_ne`, and canonical rate-$3/9$ witness `printedAlg2RoundDTx_rate_3_9_second_moment_ne`.
  - Repaired normalization and end-to-end protocol power conservation: `powerBlastRoundDTx_second_moment`, `powerBlastMvueCode_round_power_eq`, `powerBlastCode_round_power_eq`, `powerBlastMvueCode_satisfiesSumPowerConstraint`, and `powerBlastCode_satisfiesSumPowerConstraint`.

---

### 3. GN Phase-1 Power Budget Split and Algorithm 4 Gain / Sign Accumulation

- **Compiled source locations**:
  - Section III-B (`analytical.tex`, lines 202 and 222, Eq. (10)): $P_1 + (D - 1) P_2 = D P$ with $P_1 = P_2 + \sigma_{ff}^2$ (i.e., $P_2 = P - \sigma_{ff}^2 / D$ and $P_1 = P + (1 - 1 / D)\sigma_{ff}^2$) versus the $(D - 1)$-round Phase-1 effective SNR $\bigl(1 + \frac{P}{\sigma_{ff}^2} - \frac{1}{D - 1}\bigr)^{D - 1}$ in Eq. (10).
  - Appendix C, Algorithm 4 (`appendix.tex`, lines 86, 88, 98, 100): Elias LMMSE gain $\frac{\sigma_i\sqrt{P_2}}{1 + P_2}$ and unalternated sum $\sum_{j=2}^{i} \mathbb{E}[U_j \mid Y_j]$.
- **Mathematical note**:
  1. In Section III-B, solving $P_1 + (D - 1) P_2 = D P$ with $P_1 = P_2 + \sigma_{ff}^2$ yields $P_2 = P - \sigma_{ff}^2 / D$ (`gnTotalEliasPower`) and $P_1 = P + (1 - 1 / D)\sigma_{ff}^2$ (`gnTotalRound1Power`), which spends $P_1 + (D - 2) P_2 = (D - 1) P + \sigma_{ff}^2 / D$ across the $D - 1$ rounds of Phase 1, so transmitting Round $D$ at power $P$ yields total $D$-round energy $D P + \sigma_{ff}^2 / D > D P$ (`gnTotal_plus_roundD_power_gt`). Allocating $(D - 1) P$ across the $D - 1$ rounds of Phase 1 via $P_1 + (D - 2) P_2 = (D - 1) P$ and $P_1 = P_2 + \sigma_{ff}^2$ — namely $P_1 = P + \bigl(1 - \frac{1}{D - 1}\bigr)\sigma_{ff}^2$ (`gnPhase1Round1Power`) and $P_2 = P - \frac{\sigma_{ff}^2}{D - 1}$ (`gnPhase1EliasPower`) — leaves budget $P$ for Round $D$ (`gnPhase1_power_budget`) and reproduces Eq. (10)'s exact $(D - 1)$-round effective SNR $\bigl(1 + \frac{P}{\sigma_{ff}^2} - \frac{1}{D - 1}\bigr)^{D - 1}$ (`gnPhase1_effSnr_eq`).
  2. In Algorithm 4, for general forward noise variance $\sigma_{ff}^2 \neq 1$, the LMMSE denominator for observing $\frac{\sqrt{P_2}}{\sigma_i} U_i + N_i$ with $\mathrm{Var}(U_i) = \sigma_i^2$ and $\mathrm{Var}(N_i) = \sigma_{ff}^2$ is $P_2 + \sigma_{ff}^2$ rather than $1 + P_2$. Moreover, because each Elias residual flips sign ($U_{i} = \mathbb{E}[U_{i-1} \mid Y_{i-1}] - U_{i-1}$), reconstructing $N_1$ telescopes only when weighted by alternating signs $(-1)^k$.
- **Counterexample and formalization**:
  - Counterexamples: `gnTotal_plus_roundD_power_gt`, `gnEliasLmmseGain_general_ne_printed`, and `alg3_unalternated_sum_ne_eliasNoiseEst`.
  - Repairs: `gnPhase1_power_budget`, `gnPhase1_effSnr_eq`, `gnEliasLmmseGain_general`, `sub_eliasNoiseEst_eq`, and `gnPhase1_error_prob_eq`.

---

### 4. MVUE vs. LMMSE Phase-1 Initialization in PowerBlast vs. GN Comparisons

- **Compiled source locations**: Section IV (`powerblast.tex`, Algorithm 2 lines 18 and 34, Theorem 1 Eq. (14) line 92, and comparison remarks on lines 92 and 131).
- **Mathematical note**:
  Algorithm 2 initializes Round 1 with the LMMSE estimator $\hat{\Theta}_1 = \frac{\sqrt{P}}{P + \sigma_{ff}^2} Y_1$, achieving $(D - 1)$-round unbiased rescaled effective SNR $(1 + S)^{D - 1} - 1$ (`powerBlastPhase1LmmseErrProb`), whereas Theorem 1 Eq. (14) displays the MVUE-initialized SK formula $p_{\mathrm{SK}}$ with $(D - 1)$-round effective SNR $S(1 + S)^{D - 2}$ (`powerBlastPhase1ErrProb`). For $D \ge 3$ and $S > 0$, Bernoulli's inequality gives $S(1 + S)^{D - 2} < \bigl(1 + S - \frac{1}{D - 1}\bigr)^{D - 1}$, so GN's $(D - 1)$-round Phase-1 error probability is strictly *smaller* than the MVUE-approximated $p_{\mathrm{SK}}$; conversely, across the entire physical GN feasibility regime $S \ge \frac{1}{D - 1}$ with $D \ge 3$ (including the paper's $-1.0$ dB and $-2.0$ dB operating points), Algorithm 2's actual LMMSE-initialized Phase 1 achieves strictly higher effective SNR $(1 + S)^{D - 1} - 1 > \bigl(1 + S - \frac{1}{D - 1}\bigr)^{D - 1}$ and strictly lower Phase-1 error probability than both MVUE SK and GN Phase 1.
- **Counterexample and formalization**:
  - `gnPhase1_effSnr_gt_mvue` and `gnPhase1_lt_powerBlast_mvue_phase1` (showing GN Phase 1 strictly beats the MVUE formula for $D \ge 3$, $S > 0$).
  - `powerBlastPhase1LmmseErrProb_lt_mvue`, `gnPhase1_effSnr_lt_lmmse`, and `powerBlast_lmmse_phase1_lt_gnPhase1` (proving Algorithm 2's LMMSE Phase 1 strictly beats MVUE SK for $S > 0$ and strictly beats GN Phase 1 for all $S \ge \frac{1}{D - 1}$, $D \ge 3$).

---

### 5. Omitted Minus Sign in Displayed Multi-Class Cross-Entropy Objective

- **Source location**: Section VI-B (`algorithm.tex`, line 244): $\mathcal{L}_{\mathrm{CE}} = \frac{1}{B} \sum_{i=1}^{B} \sum_{j=0}^{2^K - 1} c_{i,j} \log p_{i,j}$.
- **Mathematical note**:
  For one-hot or probability target vectors $c_i$ and SoftMax class probabilities $p_{i,j} \in (0, 1)$, $\log p_{i,j} < 0$, so the displayed unnegated sum is strictly negative rather than a nonnegative loss minimized at $p_i = c_i$. Restoring the standard leading minus sign yields $\mathcal{L}_{\mathrm{CE}} = -\frac{1}{B} \sum_{i=1}^{B} \sum_{j=0}^{2^K - 1} c_{i,j} \log p_{i,j} \ge 0$.
- **Counterexample and formalization**:
  - Counterexamples: `printedCrossEntropyLoss_nonpos`, `printedCrossEntropyLoss_neg`, and canonical rate-$3/9$ SoftMax witness `printedCrossEntropyLoss_canonical_neg`.
  - Repairs: `crossEntropyLoss`, `crossEntropyLoss_nonneg`, `gibbs_inequality_single`, and `pmfShannonEntropyReal_le_singleCrossEntropy`.

---

### 6. Encoder Input Width and Decoder MLP Parameter-Count Conventions Across Fig. 4, Appendix B Figs. 12–13, and Tables V & VII

- **Compiled source locations**: Section VI-A, Eq. (18) & Fig. 4 (`algorithm.tex`, lines 129, 148, `figs/feature_extractor.pdf`), Appendix B, Figs. 12–14 (`appendix.tex`, lines 28–48, `figs/encoder.pdf`, `figs/decoder.pdf`), and Section VIII-C, Table V (`analysis.tex`, line 64) & Table VII (`analysis.tex`, lines 143–146).
- **Mathematical note**:
  1. Equation (18) and Fig. 4 (`figs/feature_extractor.pdf`) specify a zero-padded noiseless encoder input of length $K + D = 12$ at $(K, D) = (3, 9)$, whereas Appendix B, Fig. 12 (`figs/encoder.pdf`) specifies compact input length $K + D - 1 = 11$ (omitting the unused $D$-th feedback slot; analogously $K + 2D = 21$ vs. $K + 2(D - 1) = 19$ for noisy feedback). Both causal input conventions and their closed-loop protocols are formalized (`noiselessRoundInput` / `noiselessCompactRoundInput`, `lightcodeNoiselessCode` / `lightcodeCompactNoiselessCode`).
  2. Appendix B, Fig. 13 (`figs/decoder.pdf`) specifies intermediate MLP head width $d_{\mathrm{MLP}} = 16$ (`Linear (16) → ReLU → Linear (2^K)`), yielding `3,553 + 3,880 = 7,433` affine parameters with biases for $d_{\mathrm{in}} = 11$ (`figure_noiseless_paramCount`; `3,585 + 3,880 = 7,465` for $d_{\mathrm{in}} = 12$ in `padded_figure_noiseless_paramCount`), whereas setting $d_{\mathrm{MLP}} = 2^K = 8$ at $d_{\mathrm{in}} = 12$ yields `3,585 + 3,680 = 7,265` (`≈ 7.3 × 10^3` in Table V, `canonical_noiseless_paramCount`). Across Table VII's decoder widths $d_{\mathrm{dec}} \in \{32, 16, 12, 8\}$ with $d_{\mathrm{MLP}} = d_{\mathrm{feat}} = d_{\mathrm{dec}} / 2$, total affine parameters equal `7,433, 4,665, 4,233, 3,905` for $d_{\mathrm{in}} = 11$ (`decoderComplexityParamCount_figure_values`) and `7,465, 4,697, 4,265, 3,937` for $d_{\mathrm{in}} = 12$ (`decoderComplexityParamCount_padded_figure_values`, rounding to `4.7, 4.3, 3.9 × 10^3` at $d_{\mathrm{dec}} = 16, 12, 8$). Under every parameterization (`7,265`, `7,433`, `7,465`, and `7,865` at $d_{\mathrm{MLP}} = 32$), the total count is strictly below `8,600`, proving the paper's $>10\times$ parameter reduction over GBAF (`9.1 × 10^4`) and Robust Coding (`8.6 × 10^4`).
- **Lean declarations**:
  - Parameterized architecture & counts: `LightCodeDecoder`, `figure_noiseless_paramCount`, `padded_figure_noiseless_paramCount`, `canonical_noiseless_paramCount`, `wide_mlp_noiseless_paramCount`, `decoderComplexityParamCount_figure_values`, `decoderComplexityParamCount_padded_figure_values`, and `decoderComplexityParamCount_fixed_mlp8_values`.
  - Tenfold reduction theorems: `figure_lightcode_tenfold_param_reduction`, `padded_figure_lightcode_tenfold_param_reduction`, `canonical_lightcode_tenfold_param_reduction`, and `wide_mlp_lightcode_tenfold_param_reduction`.

## Source & Attribution

- **Title**: *LightCode: Light Analytical and Neural Codes for Channels with Feedback*
- **Author(s)**: Sravan Kumar Ankireddy, Krishna Narayanan, Hyeji Kim
- **Copyright**: Copyright © 2024 Sravan Kumar Ankireddy, Krishna Narayanan, Hyeji Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.10751 (`arXiv:2403.10751v3`); DOI: https://doi.org/10.1109/JSAC.2025.3531411; IEEE JSAC, 43(4):1230-1245, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All formalized definitions, constructions, lemmas, propositions, and theorems in this directory and its companion `PaperLib` modules are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses.

- **Formalized analytical and architectural content**:
  - Unit-average-power $M$-ary and $2^K$-ary PAM constellations, Borel-measurable nearest-neighbor threshold detection, and exact AWGN symbol error probabilities (`PaperLib.InformationTheory.FeedbackChannel.PamConstellation`).
  - Scalar AWGN LMMSE and MVUE linear estimation, Gaussian pushforward residual laws, multi-round variance and effective-SNR recursions, symmetric ternary $\{-1, 0, +1\}$ MAP decoding over AWGN, and $l$-fold product-block error scaling (`PaperLib.InformationTheory.FeedbackChannel.GaussianFeedback`).
  - Noiseless and noisy passive AWGN feedback channel models, closed-loop causal coding protocols, `Integrable`-guarded sum-power constraints, block error probabilities, exact zero-feedback-noise specialization, and end-to-end Schalkwijk–Kailath (MVUE-initialized and all-LMMSE) schemes (`ChannelModel.lean`, `NoisyFeedback.lean`).
  - Two-phase Gallager–Nakiboğlu (GN) linear-plus-discrete Elias/MAP feedback coding (`GallagerNakiboglu.lean`) and PowerBlast (`PowerBlast.lean`, `PowerBlastIndexDiff.lean`, `PowerBlastProtocol.lean`, `PowerBlastComparisons.lean`), including Theorem 1's repaired Gaussian-tail error formula, exponential Chernoff bound, end-to-end unconditioned protocol power conservation and error bounds, Phase-1 effective-SNR comparisons across the full physical GN regime $S \ge 1/(D - 1)$, and high-SNR error-exponent divergence over SK.
  - Figure-faithful LightCode neural feature extractor (Fig. 4 `feature_extractor.pdf`, with negated-ReLU skip branch and output ReLU), symbol-by-symbol causal encoder (Appendix B Fig. 12 `encoder.pdf`), parameterized two-layer ReLU MLP + SoftMax decoder `LightCodeDecoder (dIn dHidden dFeat dMlp K : ℕ)` (Appendix B Fig. 13 `decoder.pdf`), both compact (`K + D - 1` noiseless, `K + 2(D - 1)` noisy) and zero-padded (`K + D` noiseless, `K + 2D` noisy) causal round inputs, rate-$3/9$ parameter counts and $>10\times$ reductions across Table V and Table VII, canonical `Finset.softmax` and `InformationTheory.pmfCrossEntropy` / `discreteKLDiv` cross-entropy and Gibbs' inequality, gradient clipping, modular sub-block scaling, bit-throughput identities, boundary-vs.-interior PAM error asymmetry, and $L^2$ linear-regression interpretability (`LightCodeArchitecture.lean`, `NoisyFeedback.lean`, `ScalingAndAnalysis.lean`).
- **Empirical boundary**: Monte Carlo BLER simulation curves, empirical neural ablation tables, and CPU/GPU runtime measurements in Sections IV, VII, VIII, and Appendix A report experimental evaluations of trained PyTorch models rather than mathematical theorems; all mathematical definitions, formulas, parameter counts, and analytical claims surrounding those sections are formalized.
- **Statement discrepancies**: Minor formula, normalization, and figure-vs.-table accounting discrepancies in `arXiv:2403.10751v3` are documented with formal counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

### Shared `PaperLib` Foundations

| Module | Mathematical Content |
|:--- |:--- |
| `PaperLib.InformationTheory.FeedbackChannel.PamConstellation` | Unit-power $M$-PAM and $2^K$-PAM constellations (`pamSpacing`, `pamPoint`, `pamScale`, `pamBinaryPoint`), unit average energy (`avg_pamPoint_sq_eq_one`, `avg_pamBinaryPoint_sq_eq_one`), threshold detector (`pamNearestIndex`), Voronoi interval characterizations, Borel measurability (`measurableSet_pamNearestIndex_ne`, `measurable_pamNearestIndex`), squared-distance optimality, and exact AWGN symbol error (`pamSymbolErrProb_eq_gaussianQ`, `pamBinarySymbolErrProb_eq_gaussianQ`). |
| `PaperLib.InformationTheory.FeedbackChannel.GaussianFeedback` | Scalar AWGN LMMSE/MVUE gains and residual laws (`gaussianReal_lmmse_residual`, `gaussianReal_mvue_residual`), multi-round recursions and effective SNRs (`effectiveSnrLMMSE`, `effectiveSnrMVUE`, `effectiveSnrMVUE_lt_effectiveSnrLMMSE`), symmetric ternary MAP threshold/decoder/error formula (`ternaryMapThreshold`, `ternaryMapDecoder`, `ternaryMapErrProb_eq`, `ternaryMapErrProb_eq_of_le_two_thirds`), and product-block error scaling (`productBlockErrProb`, `measureReal_exists_mem_pi_eq_productBlockErrProb`). |

### Paper Modules (`namespace Papers.arxiv_2403_10751`)

| File | Paper Sections | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_10751.lean` | Umbrella | Re-exports all nine modules of `Papers.arxiv_2403_10751`. |
| `ChannelModel.lean` | Sec. II (Eqs. 1–5, Fig. 1), Sec. III-A (Eqs. 6–8, Alg. 1) | Binary-to-$2^K$-PAM bijection (`bitsToPamIndex`, `avg_pamMessageSymbol_sq_eq_one`), AWGN product noise measure (`awgnNoiseMeasure`), `NoisyAwgnFeedbackChannel`, `CausalNoiselessFeedbackCode`, `integrable_pi_linear_sq`, closed-loop causal SK protocols (`skLmmseCode`, `skMvueCode`), exact per-round/sum power `D * P` (`skLmmse_round_power_eq`, `skLmmse_satisfiesSumPowerConstraint`), Gaussian pushforward laws, and exact SK error probabilities (`skMvueCode_blockErrorProb_eq`, `skLmmse_rescaled_error_prob_lt_skMvue`). |
| `GallagerNakiboglu.lean` | Sec. III-B (Eqs. 9–12), App. C (Alg. 4) | GN Phase-1 `(D - 1)`-round and total-budget power splits (`gnPhase1_power_budget`, `gnPhase1_effSnr_eq`), Elias LMMSE noise-cancellation recursion (`eliasNoiseEst`, `gnPhase1Estimate_map_pi`, `gnPhase1_error_prob_eq`), Phase-2 ternary MAP error (`gnMapErrProb_eq`), `ternaryMapErrProb_inv_arg_lt`, and formal discrepancy witnesses for Eq. (11) and Algorithm 4. |
| `PowerBlast.lean` | Sec. IV (Alg. 2, Thm. 1 Eqs. 13–17) | PowerBlast Phase-1 MVUE and LMMSE error probabilities (`powerBlastPhase1_error_prob_eq`, `powerBlastPhase1_lmmse_error_prob_eq`), Round-$D$ ternary power normalization (`powerBlastRoundDTx_second_moment`), Theorem 1 repaired MAP error formula (`powerBlast_theorem1_repaired`, `powerBlast_lmmse_theorem1`), and exponential Chernoff bound (`powerBlast_chernoff_bound`). |
| `PowerBlastIndexDiff.lean` | Sec. IV (Thm. 1 proof, Eqs. 15–17) | Integer PAM index error `pamIndexDiff`, measurability (`measurable_pamIndexDiff`), exact BPSK symmetric ternary law (`powerBlast_bpsk_phase1_indexDiff_probs`, `powerBlast_bpsk_lmmse_phase1_indexDiff_probs`), general $2^K$-PAM index-difference bounds, and multi-step `\|U\| ≥ 2` tail (`pamIndexDiffGeTwoProb_eq`, `pamIndexDiffGeTwoProb_le` with $9\times$ quadratic exponent). |
| `PowerBlastProtocol.lean` | Sec. IV (Alg. 2 & Thm. 1) | End-to-end closed-loop causal protocols `powerBlastMvueCode` and `powerBlastCode` (`CausalNoiselessFeedbackCode K D`), `Integrable`-verified per-round power `P` and sum power `D * P` (`powerBlastMvueCode_satisfiesSumPowerConstraint`, `powerBlastCode_satisfiesSumPowerConstraint`), exact unconditioned BPSK error (`powerBlast_full_protocol_errProb_eq_bpsk`, `powerBlastCode_full_protocol_errProb_eq_bpsk`), and unconditioned $2^K$-PAM upper bounds (`powerBlast_full_protocol_errProb_le`, `powerBlastCode_full_protocol_errProb_le`). |
| `PowerBlastComparisons.lean` | Sec. IV (Fig. 2 & comparisons) | Phase-1 effective-SNR and error-probability comparisons between MVUE PowerBlast, LMMSE PowerBlast, and GN across $S \ge 1/(D - 1)$ (`gnPhase1_lt_powerBlast_mvue_phase1`, `gnPhase1_effSnr_lt_lmmse`, `powerBlast_lmmse_phase1_lt_gnPhase1`), and high-SNR error-exponent divergence of PowerBlast over $D$-round SK (`powerBlast_exponent_dominates_sk`, `powerBlast_exponent_sub_sk_tendsto_atTop`). |
| `LightCodeArchitecture.lean` | Sec. V (Fig. 3), Sec. VI-A–B (Eqs. 18–19, Fig. 4, Alg. 3, Tab. I), App. B (Figs. 12–14) | Figure-faithful `FeatureExtractor`, `LightCodeEncoder`, parameterized `LightCodeDecoder (dIn dHidden dFeat dMlp K : ℕ)`, compact (`noiselessCompactRoundInput`, `noisyCompactRoundInput`) and zero-padded (`noiselessRoundInput`, `noisyRoundInput`) causal round inputs, power reallocation `sum_sq_lightcodeRoundTx_eq`, rate-$3/9$ parameter counts (`figure_noiseless_paramCount` = `7433`, `padded_figure_noiseless_paramCount` = `7465`, `canonical_noiseless_paramCount` = `7265`), canonical `Finset.softmax`-backed `softmaxProb`, `crossEntropyLoss_nonneg`, `gibbs_inequality_single`, and `pmfShannonEntropyReal_le_singleCrossEntropy`. |
| `NoisyFeedback.lean` | Sec. II (Eq. 4, Fig. 1), Sec. VI-A–B (Alg. 3), Sec. VII-C, App. B | Joint forward/feedback noise measure `noisyAwgnNoiseMeasure`, `CausalNoisyFeedbackCode` closed-loop trajectory `(x, y, ỹ)` and uniqueness (`runNoisyTrajectory_eq_of_eq`), unconditional noiseless-to-noisy embedding (`toNoisy_blockErrorProb_zero_vfb`, `toNoisy_satisfiesSumPowerConstraint_zero_vfb`), and end-to-end `lightcodeNoiselessCode`, `lightcodeCompactNoiselessCode`, `lightcodeNoisyCode`, and `lightcodeCompactNoisyCode` protocols (`lightcodeNoisyCode_runNoisyTx_eq`, sum-power conservation). |
| `ScalingAndAnalysis.lean` | Sec. VI-B, Sec. VII-B (Eq. 20), Sec. VIII-C–D (Tabs. V–VII, Eqs. 21–23, Figs. 9–11), App. A (Tab. VIII) | $>10\times$ parameter reduction over GBAF and Robust Coding (`figure_lightcode_tenfold_param_reduction`, `canonical_lightcode_tenfold_param_reduction`, `wide_mlp_lightcode_tenfold_param_reduction`), gradient clipping (`abs_clipGrad_le`), modular sub-block scaling (`modular_subblock_error_prob`, `rate39_block51_errProb_bounds`), throughput scaling (`decoderBitThroughput_div`, `rate39_cpu_dec_throughput_speedup`), Table VII decoder-width parameter counts (`decoderComplexityParamCount_figure_values`, `decoderComplexityParamCount_padded_figure_values`), PAM boundary-vs.-interior error asymmetry (`pamSymbolErr_boundary_lt_interior`), and $L^2$ linear-regression Pythagorean optimality plus non-affine ReLU residual witness (`linearRegression_mse_pythagoras`, `relu_encoder_nonzero_regression_residual`). |
