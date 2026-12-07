# Coding Over Coupon Collector Channels for Combinatorial Motif-Based DNA Storage

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, and theorems from:

- **Title**: *Coding Over Coupon Collector Channels for Combinatorial Motif-Based DNA Storage*
- **Authors**: Roman Sokolovskii, Parv Agarwal, Luis Alberto Croquevielle, Zijian Zhou, and Thomas Heinis
- **Preprint / Publication**: `arXiv:2406.04141v3` (`cs.IT`, `math.IT`), *IEEE Transactions on Communications*, DOI `10.1109/TCOMM.2024.3506938`

All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Coverage

This formalization covers the complete analytical and coding-theoretic development in Sections 3 and 4 of `arXiv:2406.04141v3` together with exact verifications of the paper's running numerical parameter instances from Sections 2.1, 4, and 5 (`runningExampleWitnesses`). Empirical wet-lab dataset measurements (Sections 2.2–2.3) and Monte-Carlo / frame-error-rate simulations (Section 5 plots) are outside the scope of deductive theorem-proving.

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3.1, Lemma 3 (Gallager Theorem 4.5.2) | `Papers/arxiv_2406_04141/SymmetricChannel.lean` | `IsSymmetricBlock`, `isSymmetricBlock_of_twoValued`, `IsSymmetricChannel`, `IsSymmetricChannel.channelMutualInfo_le_uniformFintype`, `IsSymmetricChannel.infoCapacity_eq_channelMutualInfo_uniformFintype` |
| Section 3 & 3.1, Lemma 2 | `Papers/arxiv_2406_04141/CouponCollectorChannel.lean` | `CombinatorialSymbol`, `ReadSequence`, `Compatible`, `compatibleOutputsWithUniqueCount`, `card_compatibleOutputsWithUniqueCount`, `sum_Icc_choose_mul_stirlingSecond_mul_factorial` |
| Section 3.1, Theorem 1 | `Papers/arxiv_2406_04141/CouponCollectorChannel.lean` | `ccChannel`, `ccCapacityFormula`, `stirlingSecond_eq_alternating_sum_div_factorial`, `isSymmetricChannel_ccChannel`, `channelMutualInfo_uniformFintype_ccChannel`, `infoCapacity_ccChannel` |
| Section 3.2 | `Papers/arxiv_2406_04141/CouponCollectorChannel.lean` | `couponCollectorCDF`, `nbecErasureProb`, `nbecChannel`, `nbecCapacityFormula`, `infoCapacity_nbecChannel`, `nbecCapacityFormula_le_ccCapacityFormula`, `nbecCapacityFormula_lt_ccCapacityFormula` |
| Section 3.3 | `Papers/arxiv_2406_04141/InterferenceAndTradeoff.lean` | `piIn`, `piOut`, `matchCount`, `ccInterferenceLikelihood`, `ccInterferenceChannel`, `isSymmetricChannel_ccInterferenceChannel`, `infoCapacity_ccInterferenceChannel`, `posteriorProb`, `condEntropyGivenOutput`, `channelMutualInfo_uniformFintype_ccInterferenceChannel`, `nbecThresholdCapacity`, `nbecThresholdChannel`, `isSymmetricChannel_nbecThresholdChannel`, `infoCapacity_nbecThresholdChannel`, `thresholdDecoder`, `thresholdErasureProb`, `thresholdErasureProb_one`, `map_thresholdDecoder_ccChannel`, `infoCapacity_map_thresholdDecoder_ccChannel` |
| Section 3.4 | `Papers/arxiv_2406_04141/InterferenceAndTradeoff.lean` | `totalStorageCost`, `totalStorageCost_eq_ratio`, `hasDerivAt_totalStorageCost`, `rwCost_firstOrder_iff`, `rwCost_optimality_of_isLocalExtr`, `rwCostTangentLine` |
| Section 4 & 4.1 | `Papers/arxiv_2406_04141/DecodersAndSCLDPC.lean` | `primeAlphabetRateLoss`, `ParityCheckCode`, `varNeighbors`, `checkNeighbors`, `tannerGraph`, `setDecoderCNUpdate`, `setDecoderVNUpdate`, `setDecoderRun`, `mem_setDecoderRun_of_mulVec_eq_zero`, `setDecoderRun_antitone`, `exists_setDecoder_fixedPoint` |
| Section 4.2 | `Papers/arxiv_2406_04141/DecodersAndSCLDPC.lean` | `qspaCNUpdate`, `qspaVNUpdateUnnorm`, `qspaPosteriorScore`, `circConv`, `finsetCircConv`, `finsetCircConv_eq_sum`, `qspaCNUpdate_eq_finsetCircConv_neg` |
| Section 4.3 | `Papers/arxiv_2406_04141/DecodersAndSCLDPC.lean` | `SCLDPCParams`, `scProtographAdj`, `card_scProtograph_vn_neighbors`, `card_scProtograph_interior_cn_neighbors`, `scDesignRate`, `SCLDPCParams.one_sub_totalCNs_div_totalVNs`, `tendsto_scDesignRate` |
| Section 4.4 (asymptotics, formulas) & Section 5 | `Papers/arxiv_2406_04141/DecodersAndSCLDPC.lean` | `logb_two_mul_choose_lt`, `lt_logb_two_mul_choose`, `tendsto_logb_two_mul_choose_sub`, `SplitSymbol`, `card_splitSymbol`, `logb_card_splitSymbol`, `splitChannelCapacity`, `runningExampleWitnesses` |
| Section 4.4 (library-splitting channel capacity) | `Papers/arxiv_2406_04141/LibrarySplitting.lean` | `SplitCompatible`, `splitGroups`, `splitGroupMotifs`, `splitGroupUniqueCount`, `splitChannel`, `isSymmetricChannel_splitChannel`, `channelMutualInfo_uniformFintype_splitChannel`, `infoCapacity_splitChannel`, `splitChannelCapacity_one` |

## Formalization Notes

- **Theorem/Lemma numbering**: In `coupon.tex`, the `lemma` environment shares a counter with `theorem`, so the partition-size lemma in Section 3.1 is **Lemma 2** (`card_compatibleOutputsWithUniqueCount`) and Gallager's symmetric-channel theorem (Theorem 4.5.2) is **Lemma 3** (`IsSymmetricChannel.infoCapacity_eq_channelMutualInfo_uniformFintype`).
- **QSPA message index normalization (Section 4.2, Eqs. (25)–(26))**: In the source manuscript (`coupon.tex:746,752`), the incoming check-to-variable message factors inside the products over `t ∈ M_j \ {i}` and `t ∈ M_j` are written as `S_{it}^a` instead of `S_{tj}^a`. `qspaVNUpdateUnnorm` and `qspaPosteriorScore` use the intended check-to-variable indexing `S t j a`.
- **Library-splitting capacity binomial coefficient (Section 4.4, Eq. (33))**: In the source manuscript (`coupon.tex:849`), the binomial coefficient inside the sum over `r = 1, ..., R` is written as `\binom{R}{i}` instead of `\binom{R}{r}`. `splitChannelCapacity` (`DecodersAndSCLDPC.lean`) and `infoCapacity_splitChannel` (`LibrarySplitting.lean`) use `R.choose r`.
- **Threshold-erasure channel derivation (Section 3.3, Eq. (18))**: While the paper estimates the threshold-`t` erasure probability `ε_t` via Monte-Carlo simulation, `InterferenceAndTradeoff.lean` formalizes both the general parametric erasure channel `nbecThresholdChannel` (`infoCapacity_nbecThresholdChannel`) and the exact hard-decision decoder `thresholdDecoder` over the interference-free channel `ccChannel`, showing that its pushforward equals `nbecThresholdChannel` with exact erasure probability `thresholdErasureProb k R t` (`map_thresholdDecoder_ccChannel`, `infoCapacity_map_thresholdDecoder_ccChannel`).

## Source & Attribution

- **Title**: *Coding Over Coupon Collector Channels for Combinatorial Motif-Based DNA Storage*
- **Author(s)**: Roman Sokolovskii, Parv Agarwal, Luis Alberto Croquevielle, Zijian Zhou, Thomas Heinis
- **Copyright**: Copyright © 2024 Roman Sokolovskii, Parv Agarwal, Luis Alberto Croquevielle, Zijian Zhou, Thomas Heinis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04141 (`arXiv:2406.04141v3`); DOI: https://doi.org/10.1109/TCOMM.2024.3506938; arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
