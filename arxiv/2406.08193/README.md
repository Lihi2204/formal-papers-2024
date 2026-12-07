# Minimal Communication-Cost Statistical Learning (`arXiv:2406.08193v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, lemmas, theorems,
remarks, and appendix proofs of **Milad Sefidgaran, Abdellatif Zaidi, and Piotr Krasnowski**,
*Minimal Communication-Cost Statistical Learning* (`arXiv:2406.08193v1`). All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2406_08193`.

## Formalization Notes

### Source Statement Notes and Formalization Repairs (`arXiv:2406.08193v1`)

This document records a statement discrepancy identified while formalizing
`arXiv:2406.08193v1` (*Minimal Communication-Cost Statistical Learning* by Milad Sefidgaran,
Abdellatif Zaidi, and Piotr Krasnowski), together with its compiling counterexample and repaired
statements in `Papers/arxiv_2406_08193/`.

---

### 1. Omitted Mean Quantization Distance Term $\mathfrak{I}(W)$ in Equations (16)–(17) and Theorem 1 Part i

- **Source location (`arXiv:2406.08193v1`)**:
  - Section III, Theorem 1 Part i (`main.tex`, lines 129–136, Eq. (5)).
  - Section V, Proof of Theorem 1 Part i (`main.tex`, lines 250–292, Eqs. (12)–(17)).
  - Section V, Proof of Theorem 1 Part ii (`main.tex`, lines 319–325).

- **Description of discrepancy**:
  In Section V (lines 256–275), the authors define the target mean quantization distance
  $$\mathfrak{I}(W) \coloneqq \mathbb{E}_{\hat{W} \sim P_{\hat{W}|W}}\left[\|W - \hat{W}\|\right]$$
  and the empirical importance-weighted average
  $$\mathfrak{I}_N(\mathbf{U}, W) \coloneqq \frac{1}{N} \sum_{i \in [N]} \|W - \tilde{W}_{\mathbf{U}}[i]\| \rho_W(\tilde{W}_{\mathbf{U}}[i]),$$
  so that the encoder-averaged distance satisfies (Eqs. (12)–(13), lines 273–275):
  $$\mathbb{E}_K\left[\|W - \tilde{W}_{\mathbf{U}}[K]\|\right] = \frac{\mathfrak{I}_N(\mathbf{U}, W)}{\frac{1}{N} \sum_{i \in [N]} \rho_W(\tilde{W}_{\mathbf{U}}[i])}.$$
  On lines 284–287 (Eq. (16)), the proof states that whenever
  $|\mathfrak{I}_N(\mathbf{U}, w) - \mathfrak{I}(w)| \le \tau_w$ and
  $\left|\frac{1}{N} \sum_{i \in [N]} \rho_w(\tilde{W}_{\mathbf{U}}[i]) - 1\right| \le \epsilon_w$
  (with $\epsilon_w < 1$), one has
  $$\mathbb{E}_K\left[\|w - \tilde{W}_{\mathbf{U}}[K]\|\right] \le \frac{\tau_w + \mathfrak{I}(w) \epsilon_w}{1 - \epsilon_w}.$$
  However, under those two concentration bounds, $\frac{\tau_w + \mathfrak{I}(w)\epsilon_w}{1 - \epsilon_w}$
  is the Chatterjee–Diaconis (2018, Theorem 1.1) upper bound on the *importance-sampling estimation
  error*
  $$\left|\mathbb{E}_K\left[\|w - \tilde{W}_{\mathbf{U}}[K]\|\right] - \mathfrak{I}(w)\right| = \left|\frac{\mathfrak{I}_N(\mathbf{U}, w)}{\bar{\rho}_N(\mathbf{U}, w)} - \mathfrak{I}(w)\right| \le \frac{\tau_w + \mathfrak{I}(w) \epsilon_w}{1 - \epsilon_w},$$
  whereas $\mathbb{E}_K[\|w - \tilde{W}_{\mathbf{U}}[K]\|]$ itself is bounded by
  $$\mathbb{E}_K\left[\|w - \tilde{W}_{\mathbf{U}}[K]\|\right] \le \mathfrak{I}(w) + \frac{\tau_w + \mathfrak{I}(w)\epsilon_w}{1 - \epsilon_w} = \frac{\mathfrak{I}(w) + \tau_w}{1 - \epsilon_w}.$$
  As $N \to \infty$ ($t \to \infty$, $b_w \to 0$), the importance-sampled codeword
  $\tilde{W}_{\mathbf{U}}[K]$ converges in distribution to $\hat{W} \sim P_{\hat{W}|W=w}$, so
  $\mathbb{E}_K[\|w - \tilde{W}_{\mathbf{U}}[K]\|] \to \mathfrak{I}(w)$, which is strictly positive
  whenever $P_{\hat{W}|W=w}$ is a non-degenerate quantization kernel ($P_{\hat{W}|W=w} \ne \delta_w$).
  (In addition, in Eq. (5), the precision-gain subtraction $-\mathfrak{L} \mathbb{E}_K[\Delta_{\mathbf{U}}(W, K)]$
  arises from $\hat{\mathcal{L}}(s, \mathcal{D}(K, W_\epsilon)) \le \hat{\mathcal{L}}(s, W) + \mathfrak{L}(\|W - \tilde{W}_{\mathbf{U}}[K]\| - \Delta_{\mathbf{U}}(W, K))$
  on line 250 and therefore sits outside the $1 - \sqrt{b_W}$ denominator.)

- **Compiling Lean 4 counterexample**:
  `Papers.arxiv_2406_08193.errata_thm1_part_i_counterexample` in
  `Papers/arxiv_2406_08193/ImportanceSampling.lean` instantiates Theorem 1 on $\mathcal{W} = \mathbb{R}$,
  $\mathcal{Z} = \mathrm{Unit}$, $\mu = \delta_{()}$, $w = 1$, $Q = \delta_0$,
  $P_{\hat{W}|W=w} = \delta_0$ (so $\rho_w \equiv 1$, $D_{\mathrm{KL}}(P_{\hat{W}|W=w} \| Q) = 0$,
  $\mathfrak{I}(w) = \sigma_{0,w} = 1$), the $1$-Lipschitz `[0, 1]`-valued loss
  $\ell(z, w') = \max(0, \min(1, |w' - 1|))$ ($\mathfrak{L} = 1$), no-precision refinement
  $W_\epsilon = 0$ ($\Delta_{\mathbf{U}} = 0$), and $t = 8 \log 10 > 0$ (so $b_w = 1/100$ and
  $1 - 2\sqrt{b_w} = 4/5 > 0$). Under $Q^{\otimes N} = \delta_{(0, \dots, 0)}$, every codeword is
  $0$ almost surely, so for any index $k \in [N]$,
  $\hat{\mathcal{L}}(s, \mathcal{D}(k, 0)) = 1$, while the unshifted right-hand side of Theorem 1
  Part i evaluates to $0 + \frac{2 \cdot 1 \cdot 1 \cdot (1/10) - 0}{1 - 1/10} = \frac{2}{9} < 1$.

- **Amended statements formalized**:
  - `Papers.arxiv_2406_08193.mrcExpectedDist_sub_quantizationMeanDist_le`,
    `Papers.arxiv_2406_08193.mrcExpectedDist_le_add_div`, and
    `Papers.arxiv_2406_08193.prob_mrcExpectedDist_le` in
    `Papers/arxiv_2406_08193/ImportanceSampling.lean` prove both the centered Chatterjee–Diaconis
    deviation bound for $\mathbb{E}_K[\|w - \tilde{W}_{\mathbf{U}}[K]\|] - \mathfrak{I}(w)$ and the
    repaired upper bound $\mathfrak{I}(w) + \frac{2 \sigma_{0,w} \epsilon_w}{1 - \epsilon_w}$ with
    probability at least $1 - 2 b_w / \epsilon_w$.
  - `Papers.arxiv_2406_08193.thm1_part_i_empiricalRisk` in
    `Papers/arxiv_2406_08193/ImportanceSampling.lean` proves the amended Theorem 1 Part i empirical
    risk bound including $+\mathfrak{L}\mathfrak{I}(w)$ and $-\mathfrak{L}\mathbb{E}_K[\Delta_{\mathbf{U}}(W,K)]$,
    and `Papers.arxiv_2406_08193.thm1_part_i_empiricalRisk_of_meanDist_eq_zero` proves the
    $\mathfrak{I}(w) = 0$ specialization.
  - `Papers.arxiv_2406_08193.orcDistortion_pointwise_bound`,
    `Papers.arxiv_2406_08193.orcDistortion_integrated_bound`, and
    `Papers.arxiv_2406_08193.compressibility_distortion_chain` (together with the variable-size
    and stream-prefix extensions `compressibility_variablePrefix_distortion_chain` and
    `compressibility_streamPrefix_distortion_chain`) in `Papers/arxiv_2406_08193/Compressibility.lean`
    and `Papers/arxiv_2406_08193/StreamORCGeneralization.lean` prove the corresponding repaired
    compressibility distortion bounds in Theorem 1 Part ii, retaining
    $+ 4 \mathfrak{L} \sup_{\nu_W \in \mathcal{G}_\delta(W)} \mathbb{E}_{\nu_W}[\mathfrak{I}(W)]$.

---

### 2. Omitted Mean Quantization Distance Term $\mathfrak{I}(W)$ in Remark 4 Equation (7)

- **Source location (`arXiv:2406.08193v1`)**:
  - Section III, Remark 4, Equation (7) (`main.tex`, lines 172–183).

- **Description of discrepancy**:
  In Remark 4, Eq. (7) (`main.tex`, line 175) states a conditional generalization bound on
  $\mathbb{E}_{P_{W|S}}[\mathrm{gen}(S, W)]$ with error term $\varepsilon'$ matching the
  compressibility error term $\varepsilon$ of Theorem 1 Part ii (`2 * E[b_W] + 8 * sqrt(L * sigma * E[b_W])`,
  without $+ 4 \mathfrak{L} \mathbb{E}_{P_{W|S}}[\mathfrak{I}(W)]$), claiming it follows via
  Theorem 1 Part ii with $t$ replaced by $t_S = \min(t, \log(C_S + 1) + 4)$. However, replacing
  the decoded hypothesis $\mathcal{D}(K, W_\epsilon)$ back by the original hypothesis $W$ incurs
  the quantization approximation error $4\mathfrak{L}\mathfrak{I}(W)$ on $\mathrm{gen}(S, W)^2$,
  which does not vanish as $t \to \infty$ ($b_W \to 0$) when $\mathfrak{I}(W) > 0$.

- **Compiling Lean 4 counterexample**:
  `Papers.arxiv_2406_08193.errata_remark4_counterexample` in
  `Papers/arxiv_2406_08193/InExpectation.lean` instantiates Remark 4 on $\mathcal{Z} = \mathrm{Fin}\, 50$
  with uniform $\mu$, $n = 10$, $\mathcal{W} = \mathrm{Fin}\, 50 \to \mathbb{R}$ (sup-norm),
  $1$-Lipschitz `[0, 1]`-valued loss $\ell(z, w) = \max(0, \min(1, w(z)))$, deterministic
  learning rule $P_{W|S=s} = \delta_{w_s}$ where $w_s(z) = 0$ if $z \in \mathrm{range}(s)$ and $1$
  otherwise, $Q = \delta_0$, $P_{\hat{W}|W} \equiv \delta_0$, $t = 40$, and $\delta = 1/2$. All
  standing hypotheses hold with $\mathbb{E}_{P_{W|S}}[\mathfrak{I}(W)] = 1 > 0$, yet every
  sample $s$ has $\mathbb{E}_{P_{W|S=s}}[\mathrm{gen}(s, W)] \ge 4/5 = 0.8$ while the unshifted
  Eq. (7) right-hand side is strictly below $4/5$, so the stated good event has probability $0 < 1 - \delta$.

- **Amended statement formalized**:
  `Papers.arxiv_2406_08193.remark_original_genError_expectation` in
  `Papers/arxiv_2406_08193/InExpectation.lean` proves the repaired Eq. (7) bound carrying
  $+ 4 \mathfrak{L} \int \mathfrak{I}(w)\,\mathrm{d}P_{W|S=s}(w)$ inside the square root.

---

### 3. Variable Stream-ORC Codebook Size Rounding, Part i Bridge, and Null-Weight Fallback

- **Variable stream codebook size**: The source manuscript (`main.tex`, lines 238–242) sets
  $N_W = e^{L_W + t}$ as a real scale parameter, using $a / N_W = e^{-t/2}$ in Appendix A and
  $\log N_W = L_W + t$ in Theorem 1 Part ii. Taking the integer prefix size
  $M_w = \lceil e^{L_w + t} \rceil$ (`orcStreamSize`) ensures $e^{L_w + t} \le M_w$ (so
  $a / M_w \le e^{-t/2}$, preserving Part i and Part iii literally). In Part ii, rather than
  bounding via $\log M_w$, `klDiv_orcOutputLaw_le` (`StreamORCGeneralization.lean`) proves the
  KL-contraction inequality
  $D_{\mathrm{KL}}(\mathrm{Law}(\tilde{W}_{\mathbf{U}}[K_{\mathrm{ORC}}]) \| Q) \le D_{\mathrm{KL}}(P_{\hat{W}|W=w} \| Q) = L_w$
  for every $M_w \ge 1$, so `thm1_part_ii_genError`, `thm1_part_ii_genError_noPrecision`
  (`StreamORCGeneralization.lean`), and `theorem_expectation` (`InExpectation.lean`) match Eq. (6)
  verbatim without any $\log 2$ ceiling-rounding penalty.
- **Theorem 1 Part i ORC-to-MRC formulation**: Matching Section V (`main.tex`, lines 254–292),
  `theorem_expectation` states Part i via the per-codebook high-probability `mrcExpectation`
  concentration bound (`thm1_part_i_empiricalRisk`) together with the exact
  $(\mathbf{U}, \mathbf{G})$-expectation identity bridging `orcEncoder` to `orcExpectation` under
  permutation-equivariant precision refinement (`IsPermEquivariantPrecision`). Both
  `thm1_part_ii_genError` and `theorem_expectation` hold for all $0 \le \mathfrak{L}$ (matching
  Part i and Theorem 2).
- **Null total importance weight**: When all codewords in a finite prefix have zero density
  $\sum_{i} \rho_w(\tilde{W}_{\mathbf{U}}[i]) = 0$, `orcScore` maps every entry to `⊥` in
  `WithBot ℝ` and `orcEncoder` deterministically returns index `0`, captured by `orcExpectation`
  and `orcPrecisionNorm` (`ORCBridge.lean`, `PACBayesBound.lean`).

## Source & Attribution

- **Title**: *Minimal Communication-Cost Statistical Learning*
- **Author(s)**: Milad Sefidgaran, Abdellatif Zaidi, Piotr Krasnowski
- **Copyright**: Copyright © 2024 Milad Sefidgaran, Abdellatif Zaidi, Piotr Krasnowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.08193 (`arXiv:2406.08193v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The paper analyzes joint local statistical learning and remote source coding between a client with
an $n$-sample training dataset $S = (Z_1, \dots, Z_n) \sim \mu^{\otimes n}$ and a server sharing a
prior distribution $Q$ on the hypothesis space $\mathcal{W}$ and common randomness $\mathbf{U}$
generating an i.i.d. codebook stream $\mathcal{H}_{\mathbf{U}} = (\tilde{W}_{\mathbf{U}}[1],
\tilde{W}_{\mathbf{U}}[2], \dots) \sim Q^{\otimes \mathbb{N}}$ (and finite $N$-prefix $Q^{\otimes N}$).
Given a locally learned hypothesis $W \sim P_{W|S}$, the client transmits a codebook index $K$
together with an optional precision refinement $W_\epsilon \in \mathcal{W}$ satisfying
$\|W_\epsilon\| \le \|W - \tilde{W}_{\mathbf{U}}[K]\|$, and the server reconstructs
$\mathcal{D}(K, W_\epsilon) = \tilde{W}_{\mathbf{U}}[K] + W_\epsilon$.

All definitions and theorems are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib`
measure-theoretic, information-theoretic, and metric carriers (`MeasureTheory.Measure`,
`ProbabilityTheory.Kernel`, `InformationTheory.klDiv`, `MeasureTheory.Measure.rnDeriv`,
`ProbabilityTheory.HasSubgaussianMGF`, `TauCeti.Probability.gumbelMeasure`,
`TauCeti.Probability.expMeasure`, `InformationTheory.shannonEntropyReal`,
`InformationTheory.IsPrefixFreeCode`, and `NormedAddCommGroup`) under standard Lean axioms:

1. **In-Expectation Scheme via Ordered / Minimal Random Coding (Sections III, V, and Appendix A)**:
   Using a single client-chosen quantization Markov kernel $P_{\hat{W}|W}$ (agnostic to $P_{W|S}$)
   with Radon–Nikodym density $\rho_W(\hat{W}) = \frac{\mathrm{d}P_{\hat{W}|W}}{\mathrm{d}Q}(\hat{W})$
   and pointwise Kullback–Leibler divergence $L_W = D_{\mathrm{KL}}(P_{\hat{W}|W} \| Q)$, Theorem 1
   unifies all three parts under the explicit stream-ORC encoder `orcEncoder` with prefix size
   $M_W = \lceil e^{L_W + t} \rceil$: high-probability bounds on the encoder-averaged empirical risk
   (Theorem 1 Part i and Appendix A Claim (12)), the stream-ORC generalization error and
   compressibility distortion envelope $\varepsilon \le \varepsilon_\delta$ over $\mathcal{G}_\delta(W)$
   (Theorem 1 Part ii, Remark 3, and Remark 4 Eq. (7)), and the expected binary prefix-code rate
   $(\log 2)\mathbb{E}[\mathrm{length}] \le C + \log(C + 1) + 4$ (in nats) via Rényi
   order-statistic monotonicity, exponential-race reduction, dominated convergence, and the
   constructive universal binary prefix-free code `natZetaBinaryCode` on `ℕ` (Theorem 1 Part iii
   and Remark 4). See `## Formalization Notes` for discrepancies in Eqs. (16)–(17) and Remark 4
   Eq. (7).
2. **One-Shot Scheme via Vector Quantization (Section III Theorem 2 and Section V)**:
   For the nearest-neighbor vector quantizer encoder
   $\mathcal{E}_{\mathrm{VQ}}(S, W) = \arg\min_{n \in [N]} \|W - \tilde{W}_{\mathbf{U}}[n]\|$, the
   paper proves non-asymptotic single-block and multi-block covering bounds (extending Verdú's
   covering lemma via the polynomial inequality $(x + y)^{N_2} \le x^{N_2} + N_2 y$) to bound the
   quantization failure probability by $\tau_\epsilon$, yielding one-shot high-probability bounds
   on the empirical risk (Theorem 2 Part i, Eq. (8)) and generalization error (Theorem 2 Part ii,
   Eq. (9)).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section II & Fig. 1: Data, learning algorithm, risks, codebook, precision refinement, decoder $\mathcal{D}$, distance gain $\Delta_{\mathbf{U}}$ | `Papers/arxiv_2406_08193/Setup.lean` | `sampleMeasure`, `jointSampleModelMeasure`, `marginalModelMeasure`, `codebookMeasure`, `IsUnitBoundedLoss`, `IsHypothesisLipschitzLoss`, `clippedDistLoss`, `populationRisk`, `empiricalRisk`, `genError`, `decodeModel`, `noPrecision`, `fullPrecision`, `IsValidPrecision`, `precisionGain`, `empiricalRisk_decodeModel_le`, `abs_genError_decodeModel_sub_le`, `sq_genError_decodeModel_sub_sq_le`, `twoPointMeasure`, `sampleMeanKernel` |
| Section V Part i & Appendix A: MRC importance sampling, Claim (12), Theorem 1 Part i | `Papers/arxiv_2406_08193/ImportanceSampling.lean` | `rnDensity`, `pointwiseKL`, `orcCodebookScale`, `orcCutoff`, `orcErrorParam`, `quantizationMeanDist`, `quantizationRMS`, `empiricalWeightedDist`, `empiricalWeightMean`, `mrcExpectation`, `mrcExpectedDist`, `claim_empiricalWeightedDist_l1_bound`, `claim_empiricalWeightMean_l1_bound`, `prob_mrcExpectedDist_le`, `thm1_part_i_empiricalRisk`, `thm1_part_i_empiricalRisk_of_meanDist_eq_zero`, `errata_thm1_part_i_counterexample` |
| Section V Eq. (11): `WithBot ℝ` ORC encoder, Gumbel-Max equivalence, rank-monotonicity, and permutation-equivariant ORC-to-MRC bridge | `Papers/arxiv_2406_08193/ORCBridge.lean` | `orcScore`, `orcGumbelLaw`, `orcGumbelTupleLaw`, `orderedGumbel`, `orcEncoder`, `gumbelMaxEncoder`, `orcIndexLaw`, `orcIndexProb_antitone`, `measurePreserving_sortDesc_codebook`, `gumbelMaxEncoder_eq_firstArgmin`, `integral_orcEncoder_permEquiv_eq_mrcExpectation`, `integral_orcEncoder_eq_mrcExpectation` |
| `Theis & Yosri 2022` Theorem 3.2 (`main.tex`, line 328): Rényi representation, codebook-size monotonicity, exponential race, and $\mathbb{E}[\log(K+1)] \le L_w + 1 + e^{-1}$ | `Papers/arxiv_2406_08193/{ExpectedLogRank,ExpectedLogRankRace,ExpectedLogRankLimit}.lean` | `renyiOrder`, `map_renyiOrder_eq_map_sort`, `expectedLogRank_orcIndexLaw_mono`, `expSurvive`, `integral_log_orcIndexLaw_le_expSurvive`, `expectedLogRank_orcIndexLaw_le` |
| `Theis & Yosri 2022` Theorem 3.3 & Section III Theorem 1 Part iii / Remark 4: Zeta entropy bound, universal `ℕ` binary prefix code, and expected communication rate | `Papers/arxiv_2406_08193/{ZetaPrefixCode,CommunicationRate}.lean` | `zetaWeight`, `shannonEntropyReal_le_of_expectedLogRank_le`, `zetaPrefixCodeLength`, `zetaBinaryCodeLength`, `natZetaBinaryCode`, `isPrefixFreeCode_natZetaBinaryCode`, `commRateBound`, `thm1_part_iii_comm_rate`, `thm1_part_iii_comm_rate_var`, `remark_conditional_comm_rate`, `remark_conditional_comm_rate_var`, `thm1_part_iii_entropy_comm_rate` |
| Section III & Section V Part ii (lines 145–154, 170, 295–326): KL neighborhood $\mathcal{G}_\delta(W)$, variable-size prefix & stream codebooks, compressibility distortion inequalities | `Papers/arxiv_2406_08193/Compressibility.lean` | `klBall`, `snd_mem_klBall_of_klDiv_le`, `cond_snd_mem_klBall_of_measureReal_ge`, `jointQuantizationRMS`, `orcDistortionTerm`, `orcDistortionEnvelope`, `orcPrefixSize`, `orcCeilPrefixSize`, `orcStreamSize`, `streamCodebookMeasure`, `streamPrefix`, `expectedGenSqGap`, `mrcExpectedPrecisionNorm`, `orcBalancing_identity`, `orcDistortion_cauchy_schwarz_bound`, `compressibility_distortion_chain`, `compressibility_streamPrefix_distortion_chain` |
| Section III & Section V Part ii: Sub-Gaussian quadratic MGF, connected stream-ORC Theorem 1 Part ii, Remark 3, repaired Remark 4 + counterexample, Combined Theorem 1 | `Papers/arxiv_2406_08193/{PACBayesBound,StreamORCGeneralization,InExpectation}.lean` | `integral_exp_two_mul_sub_one_sq_genError_le_sqrt_two_mul`, `pacBayesExpMoment`, `IsPermEquivariantPrecision`, `orcExpectation`, `orcPrecisionNorm`, `orcStreamGenError`, `thm1_part_ii_genError`, `thm1_part_ii_genError_noPrecision`, `thm1_part_ii_genError_samplewise`, `condKLMean`, `condRateParam`, `remark_original_genError_expectation`, `errata_remark4_counterexample`, `theorem_expectation`, `exists_nonvacuous_in_expectation_witness` |
| Section III & Section V (One-Shot Proof, Eqs. (18)–(19)): VQ encoder, Verdú's covering lemma, multi-block covering, failure probability $\tau_\epsilon$ | `Papers/arxiv_2406_08193/OneShotCovering.lean` | `distortionBall`, `vqEncoder`, `norm_sub_vqEncoder_le`, `lt_norm_sub_vqEncoder_iff`, `infoSublevelSet`, `logInfoSublevelSet`, `verdu_covering_logInfoSublevelSet`, `verdu_covering_infoSublevelSet`, `add_pow_le_pow_add_mul`, `multiBlock_covering_infoSublevelSet`, `IsAdmissibleOneShotParam`, `oneShotFailureProb`, `prob_vqEncoder_gt_le_oneShotFailureProb` |
| Section III & Section V (Theorem 2, Eqs. (8)–(9)): Theorem 2 Part i, Hoeffding concentration, Theorem 2 Part ii, Combined Theorem 2 | `Papers/arxiv_2406_08193/OneShot.lean` | `empiricalRisk_decodeModel_vqEncoder_le`, `thm2_part_i_empiricalRisk`, `hoeffding_genError_sampleMeasure`, `prob_exists_codeword_genError_gt_le`, `thm2_part_ii_genError`, `theorem_one_shot`, `exists_nonvacuous_one_shot_witness` |
