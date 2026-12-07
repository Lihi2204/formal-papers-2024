# A Rate-Distortion Analysis for Composite Sources Under Subsource-Dependent Fidelity Criteria

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2405.11818v2`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *A Rate-Distortion Analysis for Composite Sources Under Subsource-Dependent Fidelity Criteria*
- **Author(s)**: Jiakun Liu, H. Vincent Poor, Iickho Song, Wenyi Zhang
- **Copyright**: Copyright © 2024 Jiakun Liu, H. Vincent Poor, Iickho Song, Wenyi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11818 (`arXiv:2405.11818v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

The paper studies lossy source coding of a discrete memoryless composite source $(S_i, X_i)_{i \ge 1}$ drawn i.i.d. from a joint probability mass function $P_{S,X}$ on finite alphabets $\mathcal{S} \times \mathcal{X}$, subject to a family of subsource-dependent fidelity criteria $(d_\lambda, \mathcal{S}_\lambda, D(\lambda))_{\lambda \in \Lambda}$. For each active criterion $\lambda \in \bar{\Lambda}$ (those with $\Pr[S \in \mathcal{S}_\lambda] > 0$), the empirical distortion averaged over positions where $S_i \in \mathcal{S}_\lambda$ must be asymptotically at most $D(\lambda)$ with probability tending to $1$.

Three coding regimes are analyzed and characterized by single-letter rate-distortion functions (measured in bits, i.e., $\log_2$):

1. **General variable-length coding** (`optRD`, $R^*(D)$): unconstrained variable-length codes on $\mathcal{X}^n$.
2. **Classify-then-compress (CTC) coding** (`ctcRD`, $R^{\mathrm{C}}(D)$): variable-length codes relative to a deterministic classifier $c : \mathcal{X} \to \mathcal{U}$ whose codeword uniquely determines the label sequence $c(X^n)$ and decodes each label subsequence independently.
3. **Label-based coding** (`labelRD`, $R^{\mathrm{G}}(D)$): codes that share the label sequence $c(X^n)$ at both encoder and decoder.

All formal definitions (Definitions 1–4), coding theorems (Theorems 1–3), structural rate-distortion properties (Corollaries 1–5, 7), variable-length CTC code-combination optimality (Section III-C, eqs. (27)–(28)), distortion-allocation and perfect-classification characterizations (Theorems 4–5, Corollary 6), supporting lemmas (Lemmas 1–7), and mathematical analyses of Examples 1–3 are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For Example 3 (the 8-bit uniformly quantized two-component Gaussian mixture $\mathcal{N}(0.3, 0.04)$ / $\mathcal{N}(0.7, 0.04)$), the exact quantized mixture model, symmetry, $H(c(X)) = 1$, imperfect classification, large-distortion behavior, and vanishing CTC gap $R^{\mathrm{C}}(D) - R^*(D) \to 0$ as $D(\mu) \to 0^+$ are proved formally; the paper's numerical Blahut–Arimoto plots (Figures 4–8) are empirical illustrations rather than formal theorems and are not plotted in Lean.

## Formalization Notes

None.

## Reusable Supporting Infrastructure

General-purpose information-theoretic foundations developed alongside this formalization reside in eight leaf modules under `PaperLib.InformationTheory.RateDistortion`:

- `PaperLib.InformationTheory.RateDistortion.BitMeasures`: binary-logarithm Shannon entropy, conditional entropy, mutual information, and conditional mutual information (`bitEntropyRV`, `bitCondEntropyRV`, `bitMutualInfo`, `bitMutualInfoRV`, `bitCondMutualInfoRV`), finite-partition KL additivity (`klDiv_eq_sum_restrict`), and mixture convexity (`bitMutualInfo_smul_add_smul_le`).
- `PaperLib.InformationTheory.RateDistortion.BitChainRule`: bit-scaled entropy and mutual-information chain rules (`bitMutualInfoRV_add_bitCondEntropyRV_eq`, `bitMutualInfoRV_eq_bitCondMutualInfoRV_add`, `bitCondMutualInfoRV_add_bitEntropyRV_eq`), conditioning monotonicity, and independence invariance.
- `PaperLib.InformationTheory.RateDistortion.SideInfo`: classical rate-distortion function (`classicalRD`) and finite-alphabet multi-distortion side-information rate-distortion function (`sideInfoJointPMF`, `sideInfoDistortion`, `sideInfoRD`), with antitonicity and convexity (`classicalRD_anti`, `classicalRD_convex`, `sideInfoRD_anti`, `sideInfoRD_convex`).
- `PaperLib.InformationTheory.RateDistortion.Markov`: conditioning, mixture, and piecewise-switching preservation for `SubsigmaCondIndep`, Radon–Nikodym and finite-alphabet characterizations, and finite-state Markov couplings (`markovCoupling`).
- `PaperLib.InformationTheory.RateDistortion.ChannelSimplex`: compactness of the row-stochastic channel polytope (`channelSimplex`, `isCompact_channelSimplex`), continuity of mutual information and distortion functionals, extreme-value attainment (`exists_channel_sideInfoRD_eq`), and Markov-triple characterization (`IsMarkovTriplePMF`, `sideInfoRD_eq_sInf_markov`).
- `PaperLib.InformationTheory.RateDistortion.EliasGamma`: prefix-free Elias gamma integer coding (`eliasGamma`, `isPrefixFreeCode_eliasGamma`, `eliasGammaDecode`), length-prefixed framing (`eliasTag`, `eliasUntag`), and sequential bitstring encoding (`encodeBitSeq`, `decodeBitSeq`).
- `PaperLib.InformationTheory.RateDistortion.SideInfoConverse`: uniform channel mixtures (`uniformChannelMix`), i.i.d. mutual-information subadditivity (`bitMutualInfoRV_pi_ge_sum`), coordinate channels (`coordChannel`), and the multi-distortion side-information converse (`sideInfoRD_le_of_rate_le_add_tendsto`, `sideInfoRD_le_of_limsup_le`).
- `PaperLib.InformationTheory.RateDistortion.Coding`: distortion-typical and information-density random coding (`sideInfoDistVariance`, `rdThresholdSet`), the multi-distortion side-information direct coding theorem (`sideInfoRD_direct`), and operational equivalence (`sideInfoRD_operational_iff`).

## Section-to-Module Map

| Paper Section / Result | Module | Key Declarations |
|---|---|---|
| Sec. II, IV-A; Defs. 1–4, Cor. 7, Lem. 1 | `Papers.arxiv_2405_11818.Defs` | `MeetsFidelityCriterion`, `VariableLengthCode`, `IsLossless`, `subseqByLabel`, `IsCTCCode`, `LabelBasedCode`, `optRD`, `ctcRD`, `labelRD`, `isAdmissibleRV_iff_shiftedDistortion`, `exists_variableLengthCode_of_blockCodes` |
| Sec. III-B; Eqs. (11)–(16), Cors. 1–5 | `Papers.arxiv_2405_11818.Properties` | `bitMutualInfoRV_eq_cond_cls_add`, `labelRD_le_optRD`, `optRD_le_ctcRD`, `ctcRD_eq_labelRD_add_entropy`, `optRD_eq_sInf_effectiveAdmissibleRV`, `classicalRD_eq_sInf_optRD`, `ctcRD_eq_aug_optRD`, `optRD_antitone`, `ctcRD_antitone`, `labelRD_antitone`, `optRD_convex`, `ctcRD_convex`, `labelRD_convex` |
| Sec. III-B, App. A; Lems. 6–7, Thm. 4 | `Papers.arxiv_2405_11818.Allocation` | `subsigmaCondIndep_cond_event`, `subsigmaCondIndep_mixture_family`, `condLabelPMF`, `IsDistortionAllocation`, `labelRD_eq_sInf_allocation` |
| Sec. III-D–E, App. B; Thm. 5, Cor. 6 | `Papers.arxiv_2405_11818.Cases` | `condSubsourceXPMF`, `labelRD_eq_sum_of_perfect_classification`, `labelRD_eq_optRD_of_perfect_classification_unique`, `tendsto_ctcRD_sub_optRD_zero` |
| Sec. IV-B; Lems. 2–4 | `Papers.arxiv_2405_11818.CodingLemmas` | `AchievesVLC`, `AchievesLabelCode`, `subseqByLabel_identDistrib_condLabelPMF`, `tendsto_piProb_subseqByLabel`, `tendsto_prob_subseq_of_indep`, `meetsFidelityCriterion_of_partition`, `not_meetsFidelityCriterion_of_partition` |
| Sec. III-A, IV-B, Apps. C–D; Lem. 5, Thm. 1 | `Papers.arxiv_2405_11818.GeneralCoding` | `exists_lossless_code_rate`, `exists_assembled_vlc_of_labelBasedCode`, `general_direct_coding`, `general_converse_coding` |
| Sec. III-A, III-C, App. E; Thms. 2–3, Eqs. (27)–(28) | `Papers.arxiv_2405_11818.CodingTheorems` | `ctc_converse_coding`, `ctc_converse_coding_of_isCTCCode`, `ctc_direct_coding`, `labelBased_converse_coding`, `labelBased_direct_coding`, `labelBased_of_perClass_codes`, `ctc_of_perClass_codes`, `ctcRD_eq_sInf_combination` |
| Sec. III-B; Example 1 | `Papers.arxiv_2405_11818.Examples` | `hammingDist`, `ex1_classicalRD_eq`, `ex1_optRD_at_optDistLevel`, `ex1_optRD_unique_minimizer`, `ex1_classicalRD_lt_optRD_equal`, `ex1_classicalRD_two_fifths` |
| Sec. III-D; Example 2 & Cor. 1–5, 7, Thm. 5 witnesses | `Papers.arxiv_2405_11818.HammingExample` | `ex2_labelRD_eq_sum`, `ex2_labelRD_diag`, `ex2_ctcRD_diag`, `ex2_optRD_eq_zero_iff`, `ex2_strict_separation`, `nonvacuity_cor1_cor4_cor5`, `nonvacuity_cor2_cor3_cor7`, `nonvacuity_thm5_part1_and_part2` |
| Sec. III-E; Example 3 & Thm. 4, Cor. 6 witnesses | `Papers.arxiv_2405_11818.GaussianMixtureExample` | `ex3_labelEntropy`, `ex3_imperfect_classification`, `ex3_large_distortion`, `ex3_tendsto_ctcRD_sub_optRD_zero`, `nonvacuity_thm4_imperfect`, `nonvacuity_cor6` |
| Top-level umbrella export | `Papers.arxiv_2405_11818` | Re-exports all modules above |

## Building

```bash
lake build
```
