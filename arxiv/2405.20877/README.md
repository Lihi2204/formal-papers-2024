# Waveform Design for Over-the-Air Computing (`arXiv:2405.20877v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, analytical moment expansions, mean squared error (MSE) derivations, joint transceiver power allocation optimization problems, discrete Fourier waveform design constraints, and deep neural network (DNN) loss architecture from `arXiv:2405.20877v2`.

## Formalization Notes

The notes below record compiled mathematical statement and derivation discrepancies identified in `arXiv:2405.20877v2` (*"Waveform Design for Over-the-Air Computing"*, `Final.tex`), together with their amended Lean formulations and compiling counterexamples on genuine carriers under standard Lean axioms.

---

### 1. Proposition 2 (`\label{lemma:lemma2}`, Eq. (28)) and Appendix B

- **Source location**: Section III-B, Proposition 2, Eq. (28) (`\label{eq:alpha0}`, `Final.tex` lines 327–339) and Appendix B (`\label{app:lemma2}`, Eq. (57), `Final.tex` lines 2352–2355).
- **Source statement**: For the raised cosine waveform with roll-off factor $\alpha = 0$ at adjacent symbol offsets $q = \pm 1$, Proposition 2 states
  $$\tilde{\epsilon}_1 = 1 + \sum_{m=1}^{\infty} \sum_{n=0}^{2m} A_n A_{2m-n} + B_n B_{2m-n} \sigma_{\epsilon}^{2m}(2m-1)!!,$$
  and Appendix B (`Final.tex` line 2355) deduces the leading $1 +$ constant term from $B_0^2 = 1$.
- **Note**:
  1. Evaluating the shifted-sinc Taylor series $\mathrm{sinc}(1 + \epsilon) = \sum_{n=0}^{\infty} (A_n + B_n)\epsilon^n$ at $\epsilon = 0$ gives $B_0 = \mathrm{sinc}(1) = \sin(\pi)/\pi = 0$, rather than $B_0^2 = 1$. Consequently, the $m = 0$ Cauchy-product term $A_0^2 + B_0^2$ vanishes identically and there is no leading $1 +$ constant term.
  2. In the $m \ge 1$ summand, both $A_n A_{2m-n}$ and $B_n B_{2m-n}$ are coefficients of $\epsilon^{2m}$ in Appendix B Eq. (56) (`\label{eq:sincSq}`, `Final.tex` lines 2342–2349), so $(A_n A_{2m-n} + B_n B_{2m-n})$ must be parenthesized as a single factor multiplying $\mathbb{E}[\epsilon^{2m}] = \sigma_{\epsilon}^{2m}(2m-1)!!$. Under either parenthesized or unparenthesized operator precedence, the literal right-hand side of Eq. (28) exceeds $1$ for every $\sigma_{\epsilon} \in \mathbb{R}$ (in particular every $\sigma_{\epsilon} > 0$), whereas $\mathbb{E}_{\epsilon}[\mathrm{sinc}^2(1 + \epsilon)] \le 1$.
  3. Because Eq. (3) (`\label{eq:RC}`, `Final.tex` line 142) defines $z_{\mathrm{RC}}(t) = \frac{1}{T}\mathrm{sinc}(t/T)$ at $\alpha = 0$, general symbol periods $T \ne 0$ also carry an overall prefactor $1/T^2$ (equal to $1$ at normalized unit period $T = 1$).
- **Amended Lean theorems** (`Papers/arxiv_2405_20877/ISIMoments.lean`):
  - `Papers.arxiv_2405_20877.isiEvenCoeff_zero` ($B_0 = 0$) and `Papers.arxiv_2405_20877.isiSqCoeff_zero` ($A_0^2 + B_0^2 = 0$).
  - `Papers.arxiv_2405_20877.integral_normSinc_one_add_sq_gaussianReal` and `Papers.arxiv_2405_20877.hasLaw_integral_normSinc_one_add_sq`: proves $\mathbb{E}_{\epsilon}[\mathrm{sinc}^2(1 + \epsilon)] = \sum_{m=1}^{\infty} \left(\sum_{n=0}^{2m} (A_n A_{2m-n} + B_n B_{2m-n})\right) \sigma_{\epsilon}^{2m}(2m-1)!!$.
  - `Papers.arxiv_2405_20877.integral_rcWaveform_alpha_zero_one_add_sq_gaussianReal`: proves the corresponding formula with the $1/T^2$ prefactor for `rcWaveform T 0` for all $T \ne 0$, alongside reflection symmetry `Papers.arxiv_2405_20877.integral_rcWaveform_alpha_zero_neg_one_add_sq_eq` ($\tilde{\epsilon}_{-1} = \tilde{\epsilon}_1$).
- **Compiling counterexamples** (`Papers/arxiv_2405_20877/ISIMoments.lean`):
  - `Papers.arxiv_2405_20877.isiEvenCoeff_zero_sq_ne_one`: disproves $B_0^2 = 1$.
  - `Papers.arxiv_2405_20877.prop2_literal_parenthesized_false`, `Papers.arxiv_2405_20877.prop2_literal_unparenthesized_false`, and `Papers.arxiv_2405_20877.rcWaveform_alpha_zero_prop2_literal_false`: prove that for `rcWaveform 1 0` ($T = 1 > 0$) and every Gaussian timing standard deviation $\sigma_{\epsilon} \in \mathbb{R}$ (including every $\sigma_{\epsilon} > 0$), both literal readings of Eq. (28) disagree with $\mathbb{E}_{\epsilon}[z_{\mathrm{RC}}(T(1 + \epsilon))^2]$.

---

### 2. Problem (P2) KKT Complementary Slackness Factor (Eq. (32))

- **Source location**: Section III-B, Eq. (32) (`\label{eq:lagrangeKKTISI}`, `Final.tex` lines 366–371).
- **Source statement**: In the KKT optimality conditions for Problem (P2), Eq. (32) writes
  $$\lambda^{\mathrm{ISI}}_k \mathcal{L}^{\mathrm{ISI}} (b_k - \sqrt{P}) = 0, \quad \forall k \in \mathcal{K},$$
  and lines 369–371 state that together with $\partial \mathcal{L}^{\mathrm{ISI}}/\partial a = 0$ and $\partial \mathcal{L}^{\mathrm{ISI}}/\partial b_k = 0$ (Eq. (31)) this equivalently yields $b_k = \check{\epsilon}/(a h_k \hat{\epsilon})$ or $b_k = \sqrt{P}$ (Eq. (33)).
- **Note**: Comparing with the no-ISI complementary slackness condition $\lambda_k (b_k - \sqrt{P}) = 0$ in Eq. (18) (`\label{eq:lagrangeKKTNoISI}`, `Final.tex` line 272), Eq. (32) includes an extraneous factor of the Lagrangian value $\mathcal{L}^{\mathrm{ISI}}$. Whenever $(a, \bm{b}, \bm{\lambda}^{\mathrm{ISI}})$ is an interior primal-dual stationary point ($\partial \mathcal{L}^{\mathrm{ISI}}/\partial a = 0$, $\partial \mathcal{L}^{\mathrm{ISI}}/\partial b_k = 0$, $\lambda_k^{\mathrm{ISI}} > 0$, $|b_k| < \sqrt{P}$) at which $\mathcal{L}^{\mathrm{ISI}}(a, \bm{b}, \bm{\lambda}^{\mathrm{ISI}}) = 0$, literal Eq. (32) holds trivially even though $\lambda_k^{\mathrm{ISI}} > 0$ forces $b_k < \check{\epsilon}/(a h_k \hat{\epsilon})$ and $b_k < \sqrt{P}$, violating Eq. (33) and strict optimality.
- **Amended Lean definitions & theorems** (`Papers/arxiv_2405_20877/PowerAllocationISI.lean`):
  - `Papers.arxiv_2405_20877.IsKKTP2`: formulates KKT optimality for Problem (P2) with standard complementary slackness `lam k * (b k - Real.sqrt P) = 0`.
  - `Papers.arxiv_2405_20877.isKKTP2_iff_optPowerPolicyISI` and `Papers.arxiv_2405_20877.exists_globalMin_p2`: establish the exact KKT characterization and global optimality of $(i^*, a_{i^*}, \bm{b}^*)$ for Problem (P2).
- **Compiling counterexample** (`Papers/arxiv_2405_20877/PowerAllocationISI.lean`):
  - `Papers.arxiv_2405_20877.literal_kkt_slackness_isi_counterexample`: for $K = 2$ devices with strictly increasing positive channels $h = [1, 2]$, $\mu/2 = 1$, noise variance $\sigma^2 = 1$, symbol period $T = 1$, the pulse waveform `cosineFittedWaveform ⟨3/4, 1/8, 0, 0, 0, 0, 0, 1⟩`, and any Gaussian synchronization law $\mathcal{N}(0, \sigma_{\epsilon}^2)$ (including every $\sigma_{\epsilon} > 0$), exhibits $P > 0$, $a > 0$, feasible $b$, and $\lambda^{\mathrm{ISI}} > 0$ satisfying Eq. (31) and literal Eq. (32) while violating Eq. (33) and `optPowerPolicyISI` for every device $k$.

---

### 3. Appendix C Intermediate Display Exponent (`\label{app:lemma3}`, Eq. (61))

- **Source location**: Appendix C, proof of Proposition 3, unnumbered intermediate line (`Final.tex` line 2391) of the Eq. (61) `align` display (`Final.tex` lines 2383–2393).
- **Source statement**: When substituting $\tilde{\epsilon}_q = \mathbb{E}_{\epsilon}[z_k^2(T(q + \epsilon))]$ into $\sum_{q \ne 0} \sum_{k=1}^K (a b_k h_k)^2 \mathbb{E}_{\epsilon}[z_k^2(T(q + \epsilon))]$ (`Final.tex` line 2388), the unnumbered intermediate line (`Final.tex` line 2391) writes $\sum_{q \ne 0} \sum_{k=1}^K (a b_k h_k \tilde{\epsilon}_q)^2$ before concluding $= \mathrm{MSE}^{\mathrm{ISI}}(a, \bm{b})$ on the final numbered line of Eq. (61) (`Final.tex` line 2392, where Eq. (27) / `\label{eq:MSE_ISI_q}` has linear $\tilde{\epsilon}_q$).
- **Note**: Proposition 3 itself holds as stated, because both line 2388 and Eq. (27) are linear in $\tilde{\epsilon}_q$; however, placing $\tilde{\epsilon}_q$ inside the square on `Final.tex` line 2391 changes $\tilde{\epsilon}_q$ to $\tilde{\epsilon}_q^2$, which differs whenever $\tilde{\epsilon}_q \notin \{0, 1\}$.
- **Amended Lean theorems** (`Papers/arxiv_2405_20877/SystemModelAndMSE.lean`):
  - `Papers.arxiv_2405_20877.singleReceiverSync_mse_eq_otaMSEISI` and `Papers.arxiv_2405_20877.singleReceiverSync_mse_eq_multiTransmitterSync_mse`: prove Proposition 3 directly with $(a b_k h_k)^2 \tilde{\epsilon}_q$.
- **Compiling counterexample** (`Papers/arxiv_2405_20877/SystemModelAndMSE.lean`):
  - `Papers.arxiv_2405_20877.appendixC_intermediate_sq_ne`: proves on $K = 2$ devices ($h = [1, 2]$, $b = [1, 1]$, $a = 1$, $\mu/2 = 1$) with `cosineFittedWaveform ⟨1/2, 1/4, 0, 0, 0, 0, 0, 1⟩` under $\mathcal{N}(0, \sigma_{\epsilon}^2)$ that $\sum_{q \ne 0} \sum_k (a b_k h_k \tilde{\epsilon}_q)^2 \ne \sum_{q \ne 0} \sum_k (a b_k h_k)^2 \tilde{\epsilon}_q$ for every $T, \sigma_{\epsilon} \in \mathbb{R}$ (in particular every $T > 0$ and $\sigma_{\epsilon} > 0$).

## Source & Attribution

- **Title**: *Waveform Design for Over-the-Air Computing*
- **Author(s)**: Nikos G. Evgenidis, Nikos A. Mitsiou, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Panagiotis Sarigiannidis, Ioannis T. Rekanos, George K. Karagiannidis
- **Copyright**: Copyright © 2025 Nikos G. Evgenidis, Nikos A. Mitsiou, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Panagiotis Sarigiannidis, Ioannis T. Rekanos, George K. Karagiannidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.20877 (`arXiv:2405.20877v2`); DOI: https://doi.org/10.1109/TWC.2025.3613838; arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations reside inside `namespace Papers.arxiv_2405_20877` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no open-conjecture hypotheses.

- **Formalized analytical scope**:
  - Nomographic function representation and noisy wireless superposition (Section II-A, Eqs. (1)–(2)).
  - Raised cosine (RC) and better-than-raised-cosine (BTRC) pulse waveforms, Nyquist zero-crossing properties, symmetry, continuity, and roll-off utilized bandwidth (Section II-B, Eqs. (3)–(5)).
  - Pulse energy, transmit power normalization, baseband received signals without and with intersymbol interference (ISI), conditional and expected MSE identities (Sections II-C, III-A, and III-B, Eqs. (6)–(9), (15), (26)–(27)).
  - Geometric-series RC denominator approximation with explicit remainder bounds and Proposition 1 closed-form Gaussian expectation series $\bar{\epsilon}_1, \bar{\epsilon}_2$ (Section III-A, Eq. (10), Proposition 1, Eqs. (11)–(14), and Appendix A, Eqs. (50)–(54)).
  - Shifted-sinc binomial/Taylor expansion, amended Proposition 2 Gaussian second-moment series for $\alpha = 0$ at $q = \pm 1$, and reflection symmetry $\tilde{\epsilon}_{-1} = \tilde{\epsilon}_1$ (Section III-B, Proposition 2, Eqs. (28)–(29), and Appendix B, Eqs. (55)–(58)).
  - Joint receiver-gain and per-device transmit-power optimization without ISI (Problem P1, Section III-A, Eqs. (16)–(25)) and with ISI (Problem P2, Section III-B, Eqs. (30)–(39)): Lagrangians, exact partial derivatives, KKT characterizations, closed-form transmit policy $b_k = \min\{\sqrt{P}, \bar{\epsilon}_1 / (a h_k \bar{\epsilon}_2)\}$, reduced threshold subproblems $\mathrm{MSE}_i(a)$, candidate gains $a_i$, admissible index sets, and global optimality of $i^*$.
  - Proposition 3 proving exact MSE equivalence between $K$ independent/identical-law transmitter synchronization errors and a single common receiver synchronization error (Section IV-A, Proposition 3, and Appendix C, Eqs. (59)–(61)), together with the discrete PMF equivalence and combinatorial complexity reduction from $M^K$ to $M$ samples in Remark 1 (Section IV-B).
  - Continuous waveform design feasibility Problem (P3), angular band-limitedness, Plancherel energy identity, time-frequency discretization, zero-padding frequency-resolution condition, discrete DFT Problem (P4), cyclic Plancherel identity, and real-even DFT properties (Sections IV-A and IV-B, Eqs. (40), (43)).
  - Three-hidden-layer ReLU DNN architecture, custom MSE/bandwidth/energy/symmetry training loss functions, test-time dataset waveform averaging, constraint preservation under averaging (Section IV-B, Algorithm 1, Eqs. (41)–(42), (44)–(48)), and six-harmonic cosine-series waveform approximations with Table I parameters (Section V-B, Eq. (49)).
- **Simulation boundary & statement discrepancies**:
  - Numerical Monte Carlo MSE curves, empirical Adam training trajectories, and imperfect-CSI simulation plots in Section V are empirical numerical experiments outside formal theorem scope.
  - Statement discrepancies in `arXiv:2405.20877v2` (Proposition 2 / Appendix B constant term and grouping, Section III-B Eq. (32) / `\label{eq:lagrangeKKTISI}` complementary slackness factor, and the unnumbered intermediate line of the Eq. (61) `align` display in Appendix C) are documented with compiling genuine-carrier counterexamples in `## Formalization Notes`.

## Module Map

| Module | Compiled `Final.tex` coverage | Key Lean declarations |
|:--- |:--- |:--- |
| `Waveforms.lean` | Sec. II-A Eqs. (1)–(2); Sec. II-B Eqs. (3)–(5); Sec. V-B Eq. (49) & Table I | `IsNomographic`, `nomographicEval`, `hasSum_normSinc`, `rcWaveform`, `btrcBeta`, `btrcWaveform`, `utilizedBandwidth`, `CosineSeriesFit`, `cosineFittedWaveform`, `tableCoefAlpha02`, `tableCoefAlpha05`, `tableCoefAlpha08` |
| `SystemModelAndMSE.lean` | Sec. II-C Eqs. (6)–(8) (`\label{eq:RecNoISI}`–`\label{eq:RecIdeal}`); Sec. III-A/B Eqs. (9), (15), (26)–(27); Sec. IV-A Prop. 3 & App. C Eqs. (59)–(61) | `waveformEnergy`, `abs_le_sqrt_div_iff`, `receivedSignalNoISI`, `receivedSignalISI`, `receivedSignalSingleSync`, `condMSENoISI`, `condMSEISI`, `otaMSENoISI`, `otaMSEISI`, `effectiveISIMoment`, `otaMSEISI_eq_otaMSENoISI`, `OTAStochasticVariables`, `IsNormalizedOTAVariables`, `integral_sq_sub_receivedSignalNoISI_eq`, `integral_sq_sub_receivedSignalISI_eq`, `singleReceiverSync_mse_eq_multiTransmitterSync_mse` |
| `GaussianMoments.lean` | Sec. III-A Eq. (10), Prop. 1 Eqs. (11)–(14) (`\label{lemma:lemma1}`, `\label{eq:sincE}`–`\label{eq:coefficientSq}`) & App. A Eqs. (50)–(54) | `inv_one_sub_eq_geomApprox_add_rem`, `abs_rcDenominator_sub_geomApprox_le`, `rcNumer`, `rcKappa`, `rcLambda`, `hasSum_rcNumer`, `hasSum_rcNumer_sq`, `rcMeanApprox`, `rcMeanSqApprox`, `integral_rcApproxFirst_gaussianReal`, `integral_rcApproxSecond_gaussianReal`, `abs_setIntegral_rcWaveform_sub_rcApproxFirst_le` |
| `ISIMoments.lean` | Sec. III-B Prop. 2 Eqs. (28)–(29) & App. B Eqs. (55)–(58) | `isiOddCoeff`, `isiEvenCoeff`, `hasSum_normSinc_one_add`, `isiSqCoeff`, `hasSum_normSinc_sq_evenPart`, `integral_normSinc_one_add_sq_gaussianReal`, `integral_rcWaveform_alpha_zero_one_add_sq_gaussianReal`, `integral_rcWaveform_alpha_zero_neg_one_add_sq_eq`, `rcWaveform_alpha_zero_prop2_literal_false` |
| `PowerAllocation.lean` | Sec. III-A Problem (P1), Eqs. (16)–(25) (`\label{eq:optWithoutISI}`–`\label{eq:criticalNoISI}`) | `lagrangianP1`, `hasDerivAt_lagrangianP1_a`, `hasDerivAt_lagrangianP1_b`, `IsKKTP1`, `optPowerPolicy`, `otaMSENoISI_optPowerPolicy_le`, `isKKTP1_iff_optPowerPolicy`, `subProblemMSE`, `candReceiverGain`, `IsAdmissibleIndex`, `thresholdPolicy`, `subProblemMSE_candReceiverGain_mono`, `exists_globalMin_p1` |
| `PowerAllocationISI.lean` | Sec. III-B Problem (P2), Eqs. (30)–(39) (`\label{eq:optWithISI}`–`\label{eq:criticalISI}`) | `lagrangianP2`, `IsKKTP2`, `optPowerPolicyISI`, `subProblemMSEISI`, `candReceiverGainISI`, `IsAdmissibleIndexISI`, `thresholdPolicyISI`, `otaMSEISI_optPowerPolicy_le`, `isKKTP2_iff_optPowerPolicyISI`, `exists_globalMin_p2`, `literal_kkt_slackness_isi_counterexample` |
| `WaveformDesign.lean` | Sec. IV-A/B Problem (P3), Problem (P4), Eq. (40), Eq. (43), Remark 1 | `IsFeasibleP3`, `IsFeasibleP3.isRealBandLimited`, `plancherel_waveformEnergy`, `timeStep`, `freqResolution_eq_sub`, `zeroPaddingDuration_iff`, `zeroPadWaveform`, `IsFeasibleP4`, `exists_nonconstant_feasibleP4_witness`, `discrete_plancherel_energy`, `dft_even_of_symmetric`, `discreteSingleReceiverMSE_eq_discreteMultiTransmitterMSE`, `card_syncGrid_lt_card_pi` |
| `DNNWaveformDesign.lean` | Sec. IV-B 3-hidden-layer ReLU DNN, Eqs. (41)–(42), (44)–(48) (`\label{eq:dnnSignal}`–`\label{eq:DNNtotloss}`), Algorithm 1 | `ThreeLayerReLUNet`, `exists_nonlinear_threeLayerReLUNet`, `dnnMSELoss`, `dnnBandwidthLoss`, `dnnEnergyLoss`, `dnnSymmetryLoss`, `dnnTotalLoss`, `averagedWaveform`, `averagedWaveform_symmetric`, `dnnEnergy_averagedWaveform_le` |

## Shared Mathematical Foundations Used

- **Sinc & Special Functions**: `Real.sinc` (`Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc`) and `Approximation.normSinc` (`PaperLib.NumericalAnalysis.Approximation.DeSinc`).
- **Gaussian Distributions & Moments**: `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.HasLaw`, and even-moment identities from `TauCeti.Probability.Distributions.Gaussian.Moments`.
- **Continuous & Discrete Fourier Analysis**: `Real.fourierIntegral` (`Mathlib.Analysis.Fourier.FourierTransform`), `TauCeti.Analysis.Fourier.LpSpace`, `MeasureTheory.IsRealBandLimited` (`PaperLib.Analysis.Fourier.BandLimited`), `ZMod.dft` (`Mathlib.Analysis.Fourier.ZMod`), and `ZMod.sum_norm_dft_sq_eq` (`PaperLib.Analysis.Fourier.CyclicPlancherel`).
- **Feedforward Neural Networks**: `NeuralNetwork.AffineLayer`, `NeuralNetwork.ANNChain`, `NeuralNetwork.ANN`, and `NeuralNetwork.relu` (`PaperLib.NumericalAnalysis.NeuralNetwork.Operations`).
