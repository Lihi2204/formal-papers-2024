# Coding Over Coupon Collector Channels for Combinatorial Motif-Based DNA Storage

Lean 4 formalization of the mathematical definitions, lemmas, propositions, and theorems from:

- **Title**: *Coding Over Coupon Collector Channels for Combinatorial Motif-Based DNA Storage*
- **Authors**: Roman Sokolovskii, Parv Agarwal, Luis Alberto Croquevielle, Zijian Zhou, and Thomas Heinis
- **Preprint / Publication**: `arXiv:2406.04141v1` (`cs.IT`, `math.IT`), *IEEE Transactions on Communications*, DOI `10.1109/TCOMM.2024.3506938`

All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Coverage

This formalization covers the complete analytical and coding-theoretic development in Sections 3 and 4 of `arXiv:2406.04141v1` together with exact verifications of the paper's running numerical parameter instances from Sections 2.1, 4, and 5 (`runningExampleWitnesses`). Empirical wet-lab dataset measurements (Sections 2.2–2.3) and Monte-Carlo / frame-error-rate simulations (Section 5 plots) are outside the scope of deductive theorem-proving.

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3.1, Lemma 2 (Gallager Theorem 4.5.2) | `Papers/arxiv_2406_04141/SymmetricChannel.lean` | `IsSymmetricBlock`, `isSymmetricBlock_of_twoValued`, `IsSymmetricChannel`, `IsSymmetricChannel.channelMutualInfo_le_uniformFintype`, `IsSymmetricChannel.infoCapacity_eq_channelMutualInfo_uniformFintype` |
| Section 3 & 3.1, Lemma 1 | `Papers/arxiv_2406_04141/CouponCollectorChannel.lean` | `CombinatorialSymbol`, `ReadSequence`, `Compatible`, `compatibleOutputsWithUniqueCount`, `card_compatibleOutputsWithUniqueCount`, `sum_Icc_choose_mul_stirlingSecond_mul_factorial` |
| Section 3.1, Theorem 1 | `Papers/arxiv_2406_04141/CouponCollectorChannel.lean` | `ccChannel`, `ccCapacityFormula`, `stirlingSecond_eq_alternating_sum_div_factorial`, `isSymmetricChannel_ccChannel`, `channelMutualInfo_uniformFintype_ccChannel`, `infoCapacity_ccChannel` |
| Section 3.2 | `Papers/arxiv_2406_04141/CouponCollectorChannel.lean` | `couponCollectorCDF`, `nbecErasureProb`, `nbecChannel`, `nbecCapacityFormula`, `infoCapacity_nbecChannel`, `nbecCapacityFormula_le_ccCapacityFormula`, `nbecCapacityFormula_lt_ccCapacityFormula` |
| Section 3.3 | `Papers/arxiv_2406_04141/InterferenceAndTradeoff.lean` | `piIn`, `piOut`, `matchCount`, `ccInterferenceLikelihood`, `ccInterferenceChannel`, `isSymmetricChannel_ccInterferenceChannel`, `infoCapacity_ccInterferenceChannel`, `posteriorProb`, `condEntropyGivenOutput`, `channelMutualInfo_uniformFintype_ccInterferenceChannel`, `nbecThresholdCapacity` |
| Section 3.4 | `Papers/arxiv_2406_04141/InterferenceAndTradeoff.lean` | `totalStorageCost`, `totalStorageCost_eq_ratio`, `hasDerivAt_totalStorageCost`, `rwCost_firstOrder_iff`, `rwCost_optimality_of_isLocalExtr`, `rwCostTangentLine` |
| Section 4 & 4.1 | `Papers/arxiv_2406_04141/DecodersAndSCLDPC.lean` | `primeAlphabetRateLoss`, `ParityCheckCode`, `varNeighbors`, `checkNeighbors`, `tannerGraph`, `setDecoderCNUpdate`, `setDecoderVNUpdate`, `setDecoderRun`, `mem_setDecoderRun_of_mulVec_eq_zero`, `setDecoderRun_antitone`, `exists_setDecoder_fixedPoint` |
| Section 4.2 | `Papers/arxiv_2406_04141/DecodersAndSCLDPC.lean` | `qspaCNUpdate`, `qspaVNUpdateUnnorm`, `qspaPosteriorScore`, `circConv`, `finsetCircConv`, `finsetCircConv_eq_sum`, `qspaCNUpdate_eq_finsetCircConv_neg` |
| Section 4.3 | `Papers/arxiv_2406_04141/DecodersAndSCLDPC.lean` | `SCLDPCParams`, `scProtographAdj`, `card_scProtograph_vn_neighbors`, `card_scProtograph_interior_cn_neighbors`, `scDesignRate`, `SCLDPCParams.one_sub_totalCNs_div_totalVNs`, `tendsto_scDesignRate` |
| Section 4.4 & Section 5 | `Papers/arxiv_2406_04141/DecodersAndSCLDPC.lean` | `logb_two_mul_choose_lt`, `lt_logb_two_mul_choose`, `tendsto_logb_two_mul_choose_sub`, `SplitSymbol`, `card_splitSymbol`, `logb_card_splitSymbol`, `splitChannelCapacity`, `runningExampleWitnesses` |

## Source & Attribution

- **Title**: *Coding Over Coupon Collector Channels for Combinatorial Motif-Based DNA Storage*
- **Author(s)**: Roman Sokolovskii, Parv Agarwal, Luis Alberto Croquevielle, Zijian Zhou, Thomas Heinis
- **Copyright**: Copyright © 2024 Roman Sokolovskii, Parv Agarwal, Luis Alberto Croquevielle, Zijian Zhou, Thomas Heinis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04141 (`arXiv:2406.04141v1`); DOI: https://doi.org/10.1109/TCOMM.2024.3506938; arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
