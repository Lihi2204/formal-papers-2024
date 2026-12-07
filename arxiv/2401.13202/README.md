# PAC Learnability for Reliable Communication over Discrete Memoryless Channels

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jiakun Liu, Wenyi Zhang, and H. Vincent Poor**, *"PAC Learnability for Reliable Communication over Discrete Memoryless Channels"* (`arXiv:2401.13202v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live in `namespace Papers.arxiv_2401_13202`.

## Source & Attribution

- **Title**: PAC Learnability for Reliable Communication over Discrete Memoryless Channels
- **Authors**: Jiakun Liu, Wenyi Zhang, and H. Vincent Poor
- **Copyright**: Copyright © 2024 Jiakun Liu, Wenyi Zhang, and H. Vincent Poor (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2401.13202 (`arXiv:2401.13202v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, full legal code at https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided by the copyright holders without warranties of any kind, as described in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files under `Papers/arxiv-2401.13202/`, `Papers/arxiv-2401.13202.lean`, and `Papers/arxiv-2401.13202/README.md` constitute an AI-generated formalization adapted from the `arXiv:2401.13202v2` preprint, translating the mathematical definitions, lemmas, and theorems into formally verified Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, theorems, and algorithmic techniques from Sections I–V and Appendices A–C of `arXiv:2401.13202v2` under standard Lean axioms (the empirical numerical plots in Figures 2–4 of Section IV are simulation figures; the evaluation DMC, hyperparameter selection formulas, and theoretical guarantees for those experiments are formalized):

1. **Notation, Communication Model, and LM Rate (`Papers/arxiv-2401.13202/Formulation.lean`)**:
   - Symbol occurrence counts $N(x \mid \mathbf{x})$ (`Papers.arxiv_2401_13202.occurrenceNumber`), total conservation, support criteria, and marginalization identities on product alphabets.
   - Codebook rate $\log_2(M)/T$ (`Papers.arxiv_2401_13202.codebookRate`), non-negative decoding metrics (`Papers.arxiv_2401_13202.IsDecodingMetric`), product codeword decoding scores (`Papers.arxiv_2401_13202.codewordMetricProd`), metric decoding optimality (`Papers.arxiv_2401_13202.IsMetricDecodedMessage`), the maximum-likelihood decoding metric (`Papers.arxiv_2401_13202.mlDecodingMetric`), and matched/mismatched metric predicates (`Papers.arxiv_2401_13202.IsMatchedMetric`, `Papers.arxiv_2401_13202.IsMismatchedMetric`).
   - Extended-real expected base-$2$ log-metric (`Papers.arxiv_2401_13202.expectedLogMetric`), the auxiliary channel constraint set $\tilde{W}(p, w)$ (`Papers.arxiv_2401_13202.lmConstraintSet`), and the LM rate $I_{\mathrm{LM}}(p, w, k)$ (`Papers.arxiv_2401_13202.lmRate`), together with minimum attainment (`Papers.arxiv_2401_13202.exists_mem_lmConstraintSet_channelMutualInfo_eq_lmRate`, `Papers.arxiv_2401_13202.isLeast_image_channelMutualInfo_lmConstraintSet`), $0 \le I_{\mathrm{LM}}(p, w, k) \le I(p, w)$, and $I_{\mathrm{LM}}(p, w, k_{\mathrm{ML}}) = I(p, w)$.
   - Lemma 1 (`Papers.arxiv_2401_13202.lmRate_eq_zero_of_pos_of_eq_zero`): if $p(a) w(b \mid a) > 0$ and $k(a, b) = 0$, then $I_{\mathrm{LM}}(p, w, k) = 0$.
   - The $(\theta, a)$ dual lower bound on the LM rate (`Papers.arxiv_2401_13202.sum_logb_rpow_mul_rpow_div_le_lmRate`) and Lemma 3 (`Papers.arxiv_2401_13202.channelMutualInfo_sub_lt_lmRate`) giving a sufficient condition for $I(p, w) - \epsilon < I_{\mathrm{LM}}(p, w, k)$.

2. **Empirical Risk Minimization and Plug-In Algorithms (`Papers/arxiv-2401.13202/PlugIn.lean`)**:
   - Empirical input distribution $p_s$ (`Papers.arxiv_2401_13202.empiricalInputPMF`), empirical channel $w_s$ (`Papers.arxiv_2401_13202.empiricalChannel`), joint count factorization $N(x, y \mid s) = n p_s(x) w_s(y \mid x)$, and empirical risk minimization.
   - Definition 1 (`Papers.arxiv_2401_13202.IsPlugInMetric`, `Papers.arxiv_2401_13202.IsPlugInAlgorithm`), the canonical plug-in algorithm $K_{\mathrm{PI}}$ from Section IV-A (`Papers.arxiv_2401_13202.canonicalPlugInMetric`), its instantiation of `IsPlugInAlgorithm`, and the proof that every plug-in algorithm minimizes empirical risk.
   - Lemma 2 (`Papers.arxiv_2401_13202.sub_pow_le_toReal_toOuterMeasure_plugIn_eq_zero`): for any plug-in algorithm returning $K$ on $n$ i.i.d. samples from $p \times w$, $\mathrm{Pr}[K(a, b) = 0] \ge (1 - p(a) w(b \mid a))^n - (1 - p(a))^n$.
   - Theorem 1 (`Papers.arxiv_2401_13202.exists_pmf_and_channel_plugIn_lmRate_eq_zero`): when $|\mathcal{X}| \ge 2$, $|\mathcal{Y}| \ge 2$, $\epsilon < 1$, $\delta < 1/2$, and $n > 0$, there exist $p$ and $w$ with $I(p, w) > \epsilon$ such that $\mathrm{Pr}[I_{\mathrm{LM}}(p, w, K) = 0] > \delta$ for every plug-in algorithm.

3. **The $\alpha$-Virtual Sample Algorithm and Hyperparameter Optimization (`Papers/arxiv-2401.13202/VirtualSample.lean`)**:
   - Definition 2 (`Papers.arxiv_2401_13202.virtualSampleMetric`): the $\alpha$-virtual sample decoding metric $k(x, y) = N(x, y \mid s) + n^\alpha$.
   - Theorem 2 (`Papers.arxiv_2401_13202.one_sub_lt_prob_channelMutualInfo_sub_lt_lmRate_virtualSampleMetric`): for $1/2 < \alpha < 1$, $\epsilon > 0$, $0 < \delta < 1$, and $n$ satisfying the sample-complexity bounds, $\mathrm{Pr}[I(p, w) - \epsilon < I_{\mathrm{LM}}(p, w, K)] > 1 - \delta$.
   - Section IV-A hyperparameter selection rule (`Papers.arxiv_2401_13202.vsaZeta`, `Papers.arxiv_2401_13202.vsaEta`, `Papers.arxiv_2401_13202.vsaSampleThreshold`, `Papers.arxiv_2401_13202.vsaOptimalAlpha`) and concrete evaluation channel (`Papers.arxiv_2401_13202.evalInputPMF`, `Papers.arxiv_2401_13202.evalChannel`, `Papers.arxiv_2401_13202.eval_prob_channelMutualInfo_sub_lt_lmRate_virtualSampleMetric`).

4. **Miller–Madow Entropy Estimation (`Papers/arxiv-2401.13202/EntropyEstimation.lean`)**:
   - The Miller–Madow corrected discrete entropy estimator $\hat{H}_{\mathrm{MM}}(\mathbf{x}, l)$ (`Papers.arxiv_2401_13202.millerMadowEntropy`).
   - Lemma 4 (`Papers.arxiv_2401_13202.one_sub_le_prob_abs_millerMadowEntropy_sub_le`), proved from the non-asymptotic bias inequality (`Papers.arxiv_2401_13202.neg_logb_one_add_card_sub_one_div_le_bias_millerMadowEntropy`, `Papers.arxiv_2401_13202.bias_millerMadowEntropy_le_zero`), the coordinatewise bounded-differences bound $2 \log_2(n)/n$ (`Papers.arxiv_2401_13202.abs_millerMadowEntropy_sub_le`), and McDiarmid's concentration inequality (`Papers.arxiv_2401_13202.one_sub_le_prob_abs_millerMadowEntropy_sub_expectation_le`).

5. **The $(\alpha, \beta)$-VSEE Algorithm and PAC Learnability (`Papers/arxiv-2401.13202/VSEE.lean`)**:
   - Definition 3 (`Papers.arxiv_2401_13202.vseeMutualInfoEstimate`, `Papers.arxiv_2401_13202.vseeRate`, `Papers.arxiv_2401_13202.vseeAlgorithm`).
   - Theorem 3 (`Papers.arxiv_2401_13202.exists_sampleComplexity_vseeAlgorithm`, `Papers.arxiv_2401_13202.one_sub_lt_prob_vseeAlgorithm_of_vseeSampleComplexity_le`) establishing PAC learnability of discrete memoryless channels, together with the Section IV-B evaluation specialization (`Papers.arxiv_2401_13202.eval_prob_vseeAlgorithm`).

6. **Count-Vector Enumeration (`Papers/arxiv-2401.13202/Techniques.lean`)**:
   - Count vectors $C$ (`Papers.arxiv_2401_13202.countVectorSet`, `Papers.arxiv_2401_13202.countVectorFinset`) and base-$(n + 1)$ integer codes $V$ (`Papers.arxiv_2401_13202.countVectorCode`, `Papers.arxiv_2401_13202.countCodeSet`), with least and greatest elements (`Papers.arxiv_2401_13202.minCountVector`, `Papers.arxiv_2401_13202.maxCountVector`).
   - Lemma 5 (`Papers.arxiv_2401_13202.isLeast_countCodeSet_gt_nextCountCode`, `Papers.arxiv_2401_13202.exists_isLeast_countCodeSet_gt`): exact formula for the next larger element in $V$, together with the constructive Algorithm 1 loop enumeration (`Papers.arxiv_2401_13202.algorithm1CountList`, `Papers.arxiv_2401_13202.algorithm1CountList_pairwise_lt`, `Papers.arxiv_2401_13202.algorithm1CountList_nodup`, `Papers.arxiv_2401_13202.mem_algorithm1CountList_iff`, `Papers.arxiv_2401_13202.toFinset_algorithm1CountList`).

7. **Multinomial Occurrence-Count Law and Algorithm 1 (`Papers/arxiv-2401.13202/Algorithm.lean`)**:
   - Multinomial count distribution (`Papers.arxiv_2401_13202.multinomialCountWeight`, `Papers.arxiv_2401_13202.toReal_toOuterMeasure_occurrenceNumber_eq`) and constructive canonical sample builder (`Papers.arxiv_2401_13202.canonicalCountSeq`, `Papers.arxiv_2401_13202.occurrenceNumber_canonicalCountSeq`).
   - Algorithm 1 PMF accumulator (`Papers.arxiv_2401_13202.algorithm1RateMass`, `Papers.arxiv_2401_13202.algorithm1RateMass_eq_toReal_toOuterMeasure`), exact finite-sum formulas (`Papers.arxiv_2401_13202.toReal_toOuterMeasure_lmRate_mem_eq_sum_countVectorFinset`, `Papers.arxiv_2401_13202.toReal_toOuterMeasure_lmRate_mem_eq_sum_piFinset`, `Papers.arxiv_2401_13202.toReal_toOuterMeasure_lmRate_mem_eq_sum_fin`), and explicit instantiations for the plug-in and virtual sample algorithms (`Papers.arxiv_2401_13202.algorithm1RateMass_canonicalPlugInMetric`, `Papers.arxiv_2401_13202.algorithm1RateMass_virtualSampleMetric`).

## Section-to-Module Mapping

| Source Section (`arXiv:2401.13202v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section I-A (Notation) & Section I-B (Communication Model) | `Papers.arxiv_2401_13202.Formulation` | `occurrenceNumber`, `codebookRate`, `IsDecodingMetric`, `codewordMetricProd`, `IsMetricDecodedMessage`, `mlDecodingMetric`, `IsMatchedMetric`, `IsMismatchedMetric` |
| Section II (Problem Formulation) | `Papers.arxiv_2401_13202.Formulation` | `expectedLogMetric`, `lmConstraintSet`, `lmRate`, `exists_mem_lmConstraintSet_channelMutualInfo_eq_lmRate`, `lmRate_nonneg`, `lmRate_le_channelMutualInfo`, `lmRate_mlDecodingMetric` |
| Section III (Theoretical Results: Def 1 & Thm 1) & Appendix B-A | `Papers.arxiv_2401_13202.PlugIn` | `empiricalInputPMF`, `empiricalChannel`, `IsPlugInMetric`, `IsPlugInAlgorithm`, `exists_pmf_and_channel_plugIn_lmRate_eq_zero` |
| Section III (Theoretical Results: Def 2 & Thm 2) & Appendix B-B | `Papers.arxiv_2401_13202.VirtualSample` | `virtualSampleMetric`, `one_sub_lt_prob_channelMutualInfo_sub_lt_lmRate_virtualSampleMetric` |
| Section III (Theoretical Results: Def 3 & Thm 3) & Appendix B-C | `Papers.arxiv_2401_13202.VSEE` | `vseeMutualInfoEstimate`, `vseeRate`, `vseeAlgorithm`, `vseeErrorRadius`, `vseeSampleComplexity`, `exists_sampleComplexity_vseeAlgorithm` |
| Section IV-A & Section IV-B (Empirical Evaluations of Algorithms) | `Papers.arxiv_2401_13202.PlugIn`, `Papers.arxiv_2401_13202.VirtualSample`, `Papers.arxiv_2401_13202.VSEE` | `canonicalPlugInMetric`, `vsaZeta`, `vsaEta`, `vsaSampleThreshold`, `vsaOptimalAlpha`, `evalInputPMF`, `evalChannel`, `eval_prob_channelMutualInfo_sub_lt_lmRate_virtualSampleMetric`, `eval_prob_vseeAlgorithm` |
| Section V (Proof Sketch: Lemmas 1–3) & Appendix A (Lemma 4 & Lemma Proofs) | `Papers.arxiv_2401_13202.Formulation`, `Papers.arxiv_2401_13202.PlugIn`, `Papers.arxiv_2401_13202.EntropyEstimation` | `lmRate_eq_zero_of_pos_of_eq_zero`, `sub_pow_le_toReal_toOuterMeasure_plugIn_eq_zero`, `channelMutualInfo_sub_lt_lmRate`, `millerMadowEntropy`, `one_sub_le_prob_abs_millerMadowEntropy_sub_le` |
| Appendix C (Techniques for the Evaluations: Lemma 5 & Algorithm 1) | `Papers.arxiv_2401_13202.Techniques`, `Papers.arxiv_2401_13202.Algorithm` | `countVectorSet`, `countVectorCode`, `nextCountVector`, `nextCountCode`, `isLeast_countCodeSet_gt_nextCountCode`, `algorithm1CountList`, `canonicalCountSeq`, `multinomialCountWeight`, `algorithm1RateMass`, `algorithm1RateMass_canonicalPlugInMetric`, `algorithm1RateMass_virtualSampleMetric` |
