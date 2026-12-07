# Scalable Syndrome-based Neural Decoders for Bit-Interleaved Coded Modulations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical channel models, constellation symmetries, syndrome-based
maximum a posteriori (MAP) decoding and sufficient-statistic theorems, and neural network parameter
complexity analysis from `arXiv:2403.02850v1`.

## Formalization Notes

The notes below record one proof-step discrepancy in Appendix B of `arXiv:2403.02850v1` (*"Scalable
Syndrome-based Neural Decoders for Bit-Interleaved Coded Modulations"* by Gastón De Boni Rovella,
Meryem Benammar, Tarik Benaddi, and Hugo Meric), together with its compiling counterexample and
unconditional Lean 4 theorems inside `namespace Papers.arxiv_2403_02850`.

---

### 1. Appendix B ("Proof of Theorem 2", lines 397–400) Deduction for Theorem 2 ("Sufficient statistics", Eq. (15))

#### Source Location (`arXiv:2403.02850v1`)

- **Section III-C ("Proposed solution: SBND for BICM", Theorem 2 "Sufficient statistics", Eq. (15), lines 192–196)**:
  > *"Considering the problem setting and the result of Theorem 1, we have that*
  > $$P_{\boldsymbol{W}_u^b | \boldsymbol{L}}(\boldsymbol{w}_u^b | \boldsymbol{l}) = P_{\boldsymbol{W}_u^b | |\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b}(\boldsymbol{w}_u^b | |\boldsymbol{l}|, \mathrm{H}\boldsymbol{l}^b).\text{"}$$
- **Appendix B ("Proof of Theorem 2", Eqs. (35)–(37), lines 388–401)**:
  After establishing the exact identity (Eqs. (35)–(36))
  $$P_{\boldsymbol{W}_u^b | \boldsymbol{L}}(\boldsymbol{w}_u^b | \boldsymbol{l}) = P_{\boldsymbol{W}_u^b | |\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b, \mathrm{A}\boldsymbol{L}^b}(\boldsymbol{w}_u^b | |\boldsymbol{l}|, \mathrm{H}\boldsymbol{l}^b, \mathrm{A}\boldsymbol{l}^b)$$
  using the invertibility of $\mathrm{B} = [\mathrm{H}^T, \mathrm{A}^T]$ and the decomposition (Eq. (37))
  $\mathrm{A}\boldsymbol{L}^b = \mathrm{A}\boldsymbol{C} \oplus \boldsymbol{W}_u^b = \boldsymbol{U} \oplus \boldsymbol{W}_u^b$,
  lines 397–400 conclude:
  > *"Since $\boldsymbol{U}$ is i.i.d following a $\mathrm{Bern}(0.5)$ distribution, and since $\boldsymbol{W}_u^b$ is independent of $\boldsymbol{U}$, then $\mathrm{A}\boldsymbol{L}^b$ is $\mathrm{Bern}(0.5)$ and is independent of $\boldsymbol{W}_u^b$. Hence, it follows that*
  > $$P_{\boldsymbol{W}_u^b | |\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b, \mathrm{A}\boldsymbol{L}^b}(\boldsymbol{w}_u^b | |\boldsymbol{l}|, \mathrm{H}\boldsymbol{l}^b, \mathrm{A}\boldsymbol{l}^b) = P_{\boldsymbol{W}_u^b | |\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b}(\boldsymbol{w}_u^b | |\boldsymbol{l}|, \mathrm{H}\boldsymbol{l}^b).\text{"}$$

#### Mathematical Analysis

While $\mathrm{A}\boldsymbol{L}^b = \boldsymbol{U} \oplus \boldsymbol{W}_u^b$ is *unconditionally*
independent of $(\boldsymbol{W}^b, \boldsymbol{W}_u^b)$ whenever $\boldsymbol{U} \sim \mathrm{Bern}(0.5)^k$
is independent of the hard-decision error $\boldsymbol{W}^b = \boldsymbol{L}^b \oplus \boldsymbol{C}$,
dropping $\mathrm{A}\boldsymbol{L}^b$ from the conditional distribution
$P_{\boldsymbol{W}_u^b | |\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b, \mathrm{A}\boldsymbol{L}^b}$
requires that $\mathrm{A}\boldsymbol{L}^b$ and $\boldsymbol{W}_u^b$ be *conditionally* independent
given $(|\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b)$. This does **not** follow from Theorem 1
Eq. (7) and $\boldsymbol{U} \perp \boldsymbol{W}_u^b$ alone, because:

1. Given $\mathrm{H}\boldsymbol{L}^b = s$, $\mathrm{A}\boldsymbol{L}^b = a$, and information-bit
   error $\boldsymbol{W}_u^b = w_u^b$, the transmitted message is $\boldsymbol{U} = a \oplus w_u^b$,
   the transmitted codeword is $\boldsymbol{C} = \mathrm{encode}(a \oplus w_u^b)$, and the channel
   bit-flip vector $\boldsymbol{W}^b = \boldsymbol{L}^b \oplus \boldsymbol{C} =
   \mathrm{encode}(w_u^b) \oplus \mathrm{B}^{-1}(s, \boldsymbol{0})$ depends only on $(s, w_u^b)$
   and not on $a$.
2. If an arbitrary bit-LLR channel satisfies Theorem 1 Eq. (7) while the reliability law
   $P_{|\boldsymbol{L}| | \boldsymbol{C}, \boldsymbol{L}^b}$ varies with the transmitted codeword
   $\boldsymbol{C}$, conditioning on $|\boldsymbol{L}| = r$ weights candidate codewords
   $\boldsymbol{C} = \mathrm{encode}(a \oplus w_u^b)$ differently as $a$ varies, coupling
   $\mathrm{A}\boldsymbol{L}^b$ and $\boldsymbol{W}_u^b$ given $(|\boldsymbol{L}|,
   \mathrm{H}\boldsymbol{L}^b)$ so that Eq. (15) fails.
3. Conversely, for **actual** BICM bit-LLR channels defined by exact bit-LLRs $f^s(y) =
   \log(P^s_{Y|C}(y|0) / P^s_{Y|C}(y|1))$ (Eq. (3)), the single-letter LLR channel satisfies the
   exact Radon–Nikodym consistency relation
   $$P_{L|C}(\cdot|0) = P_{L|C}(\cdot|1).\mathrm{withDensity}(l \mapsto e^l)$$
   for **every** balanced constellation (even asymmetric constellations such as 16-QAM where
   $|\boldsymbol{L}|$ depends on $\boldsymbol{C}$, as noted at Section III-C line 200). Under
   this exact Radon–Nikodym consistency, the product LLR density factors cleanly into a symmetric
   reference measure times a function of $(|\boldsymbol{l}|, \mathrm{H}\boldsymbol{l}^b,
   \boldsymbol{w}_u^b)$ alone, so Theorem 2 Eq. (15) holds unconditionally for all BICM
   constellations.

#### Compiling Counterexample in Lean 4 (Unconditional Independence Step)

In `Papers/arxiv-2403.02850/LinearCodes.lean` and `Papers/arxiv-2403.02850/SyndromeCounterexample.lean`
(inside `namespace Papers.arxiv_2403_02850`):

- **`repetitionCode21 : BinaryBlockCodeWithPseudoInv 2 1`**: the $(2, 1)$ binary linear repetition
  code on `TauCeti.repetitionCode (ZMod 2) (Fin 2)` with $\mathrm{encode}(u) = (u_0, u_0)$,
  parity-check matrix $\mathrm{H}(x_0, x_1) = (x_0 \oplus x_1)$, and pseudo-inverse
  $\mathrm{A}(x_0, x_1) = (x_0)$, satisfying all standing linear-code hypotheses including
  invertibility of $\mathrm{B} = [\mathrm{H}^T, \mathrm{A}^T]$ (`isUnit_combinedSquareMatrix`).
- **`ceJointMeasure`**, **`ceJointMeasure_fst_eq_uniform`**, and
  **`ceJointMeasure_bitFlip_indep_and_bernoulli`**: a `PMF`-backed probability measure on
  `(Fin 1 → ZMod 2) × (Fin 2 → ℝ)` with uniform message $U \sim \mathrm{Unif}(\{0,1\})$ and bit-flip
  error $\boldsymbol{W}^b = \boldsymbol{L}^b \oplus \mathrm{encode}(U) \sim \mathrm{Bern}(1/4)^{\otimes 2}$
  independent of $U$ (satisfying Theorem 1 Eq. (7) identically), while assigning conditional
  reliability probability $P(|\boldsymbol{L}| = (1, 1) \mid U = 0) = 2/3$ and
  $P(|\boldsymbol{L}| = (1, 1) \mid U = 1) = 1/3$.
- **`ce_condDistrib_prod_a0`**, **`ce_condDistrib_prod_a1`**, **`ce_condDistrib_rs`**, and
  **`ce_condDistrib_L`**: exact `ProbabilityTheory.condDistrib` evaluations showing that at nonzero
  syndrome $s = (1)$ and unit reliability $r_0 = (1, 1)$,
  $$P_{\boldsymbol{W}_u^b | |\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b, \mathrm{A}\boldsymbol{L}^b}((1) | r_0, (1), (0)) = \frac{1}{3}, \qquad
    P_{\boldsymbol{W}_u^b | |\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b, \mathrm{A}\boldsymbol{L}^b}((1) | r_0, (1), (1)) = \frac{2}{3},$$
  whereas the marginal conditional posterior given $(|\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b)$ is
  $$P_{\boldsymbol{W}_u^b | |\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b}((1) | r_0, (1)) = \frac{1}{2}.$$
- **`not_sufficient_statistic_of_codeword_dependent_reliability`** and
  **`not_condIndepFun_of_codeword_dependent_reliability`**: refute both the almost-everywhere
  `condDistrib` equality of Theorem 2 Eq. (15) and the conditional independence statement
  `ceA ⟂ᵢ[ceRS, ce_measurable_RS; ceJointMeasure] ceWu` when only Theorem 1 Eq. (7) is assumed.

#### Unconditional Proofs of Theorem 2 in Lean 4

1. **Continuous output-symmetric LLR channels (`Papers/arxiv-2403.02850/SufficientStatistics.lean`)**:
   - **`condDistrib_noise_given_L_eq_syndrome_pseudoInv`**: proves Appendix B Eqs. (35)–(36)
     unconditionally for any finite measure space via `condDistrib_eq_condDistrib_comp_of_leftInverse`.
   - **`sufficient_statistic_condDistrib_iff`**, **`sufficient_statistic_of_condIndepFun`**, and
     **`indepFun_prod_condIndepFun`**: prove Theorem 2 Eq. (15) whenever $\mathrm{A}\boldsymbol{L}^b$
     is conditionally independent of $\boldsymbol{W}_u^b$ given $(|\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b)$
     (following rigorously from joint independence `IndepFun A (RS, W_u)` via `MeasureTheory.condExp_indep_eq`).
   - **`outputSymmetric_product_sufficient_statistic`**, **`psk8_sufficient_statistic`**, and
     **`bpsk_sufficient_statistic`**: prove unconditionally that every continuous output-symmetric
     memoryless LLR channel (`(K 0).map (-·) = K 1`, `K 0 {0} = 0`), including 8-PSK Gray BICM under
     `awgnLLRKernel` and BPSK AWGN under `gaussianReal`, satisfies this joint-independence hypothesis
     and hence Theorem 2 Eq. (15) identically.

2. **Arbitrary BICM bit-LLR channels including asymmetric 16-QAM (`Papers/arxiv-2403.02850/BICMSufficientStatistics.lean`)**:
   - **`posLLRMeasure_zero_eq_withDensity_exp`** and **`bicmLLRChannelMeasure_llrConsistent`**:
     prove unconditionally that for **every** `C : ConstellationLabeling m` and $\sigma^2 > 0$, the
     exact bit-LLR channel satisfies $P_{L|C}(\cdot|0) = P_{L|C}(\cdot|1).\mathrm{withDensity}(l \mapsto e^l)$.
   - **`bicmPosteriorKernel`**, **`llrConsistent_sufficient_statistic`**, **`bicm_sufficient_statistic`**,
     **`qam16_sufficient_statistic`**, and **`qam16Normalized_sufficient_statistic`**: prove
     Theorem 2 Eq. (15) (both `CondIndepFun` and almost-everywhere `condDistrib` equality)
     unconditionally for every balanced BICM constellation under exact `bitLLR` demodulation,
     including parameterized and unit-energy normalized 16-QAM Gray BICM.

## Source & Attribution

- **Title**: *Scalable Syndrome-based Neural Decoders for Bit-Interleaved Coded Modulations*
- **Author(s)**: Gastón De Boni Rovella, Meryem Benammar, Tarik Benaddi, Hugo Meric
- **Copyright**: Copyright © 2024 Gastón De Boni Rovella, Meryem Benammar, Tarik Benaddi, Hugo Meric (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.02850 (`arXiv:2403.02850v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, lemmas, propositions, and theorems in `arXiv:2403.02850v1` reside
inside `namespace Papers.arxiv_2403_02850` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms, megatheorems, or `sorry`:

- **Section II-A & II-B.1**: Complex AWGN channel model (Eq. (1)) built on
  `TauCeti.Probability.properComplexGaussianPDFReal` and
  `InformationTheory.complexGaussian1D`/`complexAWGNKernel`, Euclidean isometry invariances,
  Bit-Error Probability $P_e(g)$ (Eq. (2)), balanced $2^m$-ary complex constellations
  `ConstellationLabeling`, position-specific channel laws $P^s_{Y|C}$, exact bit-LLRs $f^s(y)$
  (Eq. (3), bridged to `MeasureTheory.llr`), max-log approximate bit-LLRs (Eqs. (25)–(28)), hard
  decision $L^b = \mathbb{1}(L < 0)$ and reliability $|L|$, and Lemma 1 (Eqs. (4)–(5)) derived by
  marginalizing the uniform $(S, X)$ BICM mixture.
- **Section II-B.2 & Appendix A**: Theorem 1 memoryless hard-decision factorization (Eq. (6),
  Eqs. (20)–(24), via `Measure.pi_map_pi`), Euclidean linear-isometry symmetry framework
  (`ℂ ≃ₗᵢ[ℝ] ℂ`) and BSC reduction to `InformationTheory.symChannel (ZMod 2)` and
  `ProbabilityTheory.bernoulliMeasure` (Eq. (7), Eq. (29)), concrete 8-PSK Gray constellation
  (Figure 4, Eqs. (29)–(33)) with `volume`-a.e. equivalence of both max-log and exact bit-LLR
  decision regions and continuous LLR output symmetry, and concrete 16-QAM Gray constellation
  (Figure 5, Eq. (34)) with sign-bit symmetry ($s \in \{0, 2\}$) and explicit 2D-to-1D Gaussian
  slab-clipping discrepancy formula, strict positivity (`P00 ≤ P11 ∧ P00 ≠ P11`), and Mill's-ratio
  exponential tail bounds for amplitude bits ($s \in \{1, 3\}$) and aggregate hard-decision PMF.
- **Section III-A, III-B, III-C & Appendix B**: Binary linear block codes on `TauCeti.LinearCode`
  with generator, parity-check, and pseudo-inverse matrices (`BinaryBlockCodeWithPseudoInv`,
  invertibility of $\mathrm{B} = [\mathrm{H}^T, \mathrm{A}^T]$, existence via
  `TauCeti.exists_isInformationSet`, concrete $(2,1)$ and $(4,2)$ codes), measure-level MAP
  equivalence for $\boldsymbol{W}_u^b$ and `InformationTheory.IsMLDecoder` (Eqs. (8)–(10)), BPSK
  multiplicative AWGN model via `ProbabilityTheory.gaussianReal` (Eqs. (11)–(14)), and Theorem 2
  (Eq. (15), Eqs. (35)–(37)) via `ProbabilityTheory.CondIndepFun` and `ProbabilityTheory.condDistrib`.
  As documented in `## Formalization Notes`, Appendix B lines 397–400's deduction via unconditional
  independence of $\mathrm{A}\boldsymbol{L}^b$ fails if one assumes only Theorem 1 Eq. (7)'s BSC
  property when bit-LLR reliabilities depend on the transmitted codeword (counterexample proved on
  `repetitionCode21` in `SyndromeCounterexample.lean`). Nevertheless, Theorem 2 Eq. (15) itself is
  proved unconditionally both for every continuous output-symmetric memoryless LLR channel (including
  8-PSK Gray BICM and BPSK AWGN in `SufficientStatistics.lean`) and for **every** BICM constellation
  labeling under exact `bitLLR` demodulation (including 16-QAM Gray BICM in
  `BICMSufficientStatistics.lean`) via exact Radon–Nikodym consistency
  $P_{L|C}(\cdot|0) = P_{L|C}(\cdot|1).\mathrm{withDensity}(l \mapsto e^l)$.
- **Section IV-C & Table I**: Exact and approximate parameter counts for the GRU-RNN
  ($\mathds{W}_{\mathrm{RNN}}$, Eqs. (16)–(17), including layer-sum derivation and
  `Asymptotics.IsBigO` $\mathcal{O}(r^2)$ growth) and Transformer decoders
  ($\mathds{W}_{\mathrm{T}}$, Eqs. (18)–(19)), and $< 0.5\%$ / $< 2\%$ relative error bounds for
  the $(64, 32)$ and $(128, 64)$ polar codes.
- **Empirical experiments outside formal scope**: Section IV-A–B TensorFlow/Keras training runs,
  Ordered Statistics Decoding (OSD) Monte Carlo BER plots (Figure 6), and empirical decoding latency
  measurements.

## Section-to-Module Mapping

All modules export declarations inside `namespace Papers.arxiv_2403_02850`:

| Paper Section / Result | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section II-A & II-B (constellations, LLR decomposition) | `Papers.arxiv_2403_02850.Defs` | `ConstellationLabeling`, `bpskConstellation`, `llrHardDecision`, `llrReliability`, `reconstructLLR`, `vecHardDecision`, `vecReliability`, `reconstructVecLLR` |
| Section II-A & II-B, Eqs. (1)–(3), Eqs. (25)–(28) | `Papers.arxiv_2403_02850.ChannelModel` | `complexGaussianPDF`, `complexGaussian1D_eq_withDensity`, `awgnVector_eq_add_noise`, `awgnVectorPDF_eq_prod`, `bitErrorProb`, `posChannelPDF`, `posChannelMeasure`, `bitLLR`, `bitLLR_eq_llr`, `approxBitLLR`, `log_maxChannelPDF_sub_eq_approxBitLLR`, `exactDecisionRegion`, `approxDecisionRegion` |
| Section II-B.1 Lemma 1 (Eqs. (4)–(5)), Theorem 1 Part 1 (Eq. (6), Eqs. (20)–(24)) | `Papers.arxiv_2403_02850.BICMChannel` | `bicmChannelMeasure`, `bicmChannelPDF`, `bicmJointSymbolMeasure`, `bicmJointSymbolMeasure_snd_snd`, `bicmChannelPDF_eq_constellation_sum`, `bicmLLRChannelPDF_eq_constellation_sum`, `awgnLLRKernel`, `bicmLLRChannelMeasure_awgn_eq_map`, `bicmBlockLLRMeasure`, `bicmBlockHardDecisionMeasure_eq_pi`, `posHardDecisionProb_exactDecisionRegion_add_eq_one`, `bicmHardDecisionBlockPMF_eq_prod` |
| Section II-B.2 Theorem 1 Part 2 (Eq. (7)), Appendix A Eq. (29) | `Papers.arxiv_2403_02850.ConstellationBSC` | `mulILIE`, `IsPositionSymmetry`, `posChannelMeasure_map_isometry`, `posLLRMeasure_map_neg_isometry`, `sum_integral_subconstellation_eq_of_isometry`, `bicmCrossoverProb`, `bicmHardDecisionPMF_eq_symChannel`, `bicmHardDecisionBlockPMF_eq_pi_symChannel`, `bicmBlockLLRMeasure_vecHardDecision_eq_pi_bernoulli` |
| Appendix A Fig. 4, Eqs. (29)–(33) (8-PSK Gray BICM) | `Papers.arxiv_2403_02850.PSK8Analysis` | `psk8Point`, `psk8GrayConstellation`, `psk8DecisionRegion`, `psk8_approxDecisionRegion_ae_eq`, `psk8_exactDecisionRegion_ae_eq`, `psk8_sum_integral_subconstellation_eq`, `psk8_bicmHardDecisionPMF_exact_eq_symChannel`, `psk8_bicmBlockHardDecisionMeasure_eq_pi_bernoulli`, `psk8_bicmLLRChannelMeasure_symm`, `psk8_bicmLLRChannelMeasure_singleton_zero` |
| Appendix A Fig. 5, Eq. (34) (16-QAM Gray geometry & sign bits) | `Papers.arxiv_2403_02850.QAM16Analysis` | `qam16Constellation`, `qam16GrayConstellation`, `qam16NormalizedConstellation`, `qam16NormalizedConstellation_avgEnergy`, `qam16DecisionRegion`, `qam16_approxDecisionRegion_ae_eq`, `qam16_exactDecisionRegion_ae_eq_sign`, `qam16_posHardDecisionProb_exact_symm_sign`, `qam16_posLLRMeasure_map_neg_sign` |
| Appendix A lines 382–384 (16-QAM amplitude-bit clipping & tail bounds) | `Papers.arxiv_2403_02850.QAM16Clipping` | `varHalf`, `complexGaussianPDF_eq_mul_gaussianPDFReal`, `integral_re_mem_complexGaussianPDF`, `integral_im_mem_complexGaussianPDF`, `qam16_amp_clipping_diff_eq`, `qam16_amp_clipping_diff_pos`, `gaussianReal_zero_Ici_le_exp`, `qam16_amp_clipping_diff_le`, `qam16Normalized_amp_clipping_diff_le`, `qam16Normalized_bicmHardDecisionPMF_diff_le` |
| Section III-A & Appendix B lines 386–392 (linear codes & pseudo-inverse) | `Papers.arxiv_2403_02850.LinearCodes` | `BinaryBlockCodeWithPseudoInv`, `syndromePseudoInvEquiv`, `syndromePseudoInvEquiv_symm_eq_encode_add`, `isUnit_combinedSquareMatrix`, `exists_binaryBlockCodeWithPseudoInv`, `repetitionCode21`, `parityCode42` |
| Section III-A–B, Eqs. (8)–(13) (MAP equivalence & BPSK AWGN) | `Papers.arxiv_2403_02850.SyndromeDecoding` | `messageBitFlipNoise`, `exists_indepFun_messageBitFlipNoise`, `IsMapMaximizer`, `mapDecode_eq_pseudoInv_add_mapNoise`, `condDistrib_message_eq_shift`, `mapDecode_condDistrib_iff`, `isMLDecoder_iff_mapPosterior`, `bpskModulate`, `bpsk_vec_syndrome_eq`, `bpsk_vec_pseudoInv_eq`, `bpsk_awgn_reliability_syndrome_indep` |
| Section III-B Eq. (12)/(14), Section III-C Theorem 2 Eq. (15), Appendix B Eqs. (35)–(37) | `Papers.arxiv_2403_02850.SufficientStatistics` | `condDistrib_eq_condDistrib_comp_of_leftInverse`, `condDistrib_noise_given_L_eq_syndrome_pseudoInv`, `sufficient_statistic_condDistrib_iff`, `sufficient_statistic_of_condIndepFun`, `indepFun_prod_condIndepFun`, `indepFun_add_of_uniform_indepFun`, `symmLLRJointMeasure`, `outputSymmetric_product_indepFun`, `outputSymmetric_product_sufficient_statistic`, `psk8_sufficient_statistic`, `bpsk_sufficient_statistic`, `bpsk_codeword_noise_sufficient_statistic` |
| Section III-C Theorem 2 Eq. (15) (general BICM & 16-QAM via Radon–Nikodym consistency) | `Papers.arxiv_2403_02850.BICMSufficientStatistics` | `posLLRMeasure_zero_eq_withDensity_exp`, `bicmLLRChannelMeasure_llrConsistent`, `llrBitDensity`, `bicmPosteriorPMF`, `bicmPosteriorKernel`, `llrConsistent_sufficient_statistic`, `bicm_sufficient_statistic`, `qam16_sufficient_statistic`, `qam16Normalized_sufficient_statistic` |
| Section III-C & Appendix B lines 397–400 (counterexample) | `Papers.arxiv_2403_02850.SyndromeCounterexample` | `cePMF`, `ceEmbed`, `ceJointMeasure`, `ceJointMeasure_fst_eq_uniform`, `ceJointMeasure_bitFlip_indep_and_bernoulli`, `ce_condDistrib_prod_a0`, `ce_condDistrib_prod_a1`, `ce_condDistrib_rs`, `ce_condDistrib_L`, `not_sufficient_statistic_of_codeword_dependent_reliability`, `not_condIndepFun_of_codeword_dependent_reliability` |
| Section IV-C & Table I, Eqs. (16)–(19) | `Papers.arxiv_2403_02850.Complexity` | `gruCellWeights`, `denseLayerWeights`, `sbndInputSize`, `rnnDecoderWeights`, `rnnDecoderWeights_eq_sum_layers`, `rnnDecoderWeights_cast_eq`, `rnnDecoderWeights_isBigO`, `rnnDecoderWeights_relError_polar64_32`, `rnnDecoderWeights_relError_polar128_64`, `transformerDecoderWeights_relError_polar64_32`, `transformerDecoderWeights_relError_polar128_64` |
