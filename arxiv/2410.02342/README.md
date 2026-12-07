# Capacity Bounds for the Poisson-Repeat Channel (`arXiv:2410.02342v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Mohammad Kazemi and Tolga M. Duman
- **Title**: *Capacity Bounds for the Poisson-Repeat Channel*
- **Source**: `arXiv:2410.02342v1` (2024), <https://arxiv.org/abs/2410.02342>

## Scope & Overview

This directory formalizes the mathematical definitions, constructions, lemmas, equations,
asymptotic limits, and capacity upper and lower bounds in Sections II–VI of `arXiv:2410.02342v1`
inside `namespace Papers.arxiv_2410_02342` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`InformationTheory.DiscreteChannel`, `InformationTheory.channelOutputPMF`,
`InformationTheory.channelMutualInfo`, `InformationTheory.infoCapacity`,
`InformationTheory.channelProd`, `InformationTheory.BoundedBitWord`,
`InformationTheory.binEntropyBase2`, `ProbabilityTheory.poissonMeasure`,
`Real.upperIncompleteGamma`, `TauCeti.regularizedGamma`, `PMF.prod`, `Real.binEntropy`).

All mathematical claims of the paper (Sections II, III, IV, V, and VI, including the Cover–Thomas
Theorem 8.6.5 / Adell–Lekuona–Yu Poisson Shannon entropy upper bound used in Section V, Fekete's
asymptotic capacity and output-entropy rate limits, compactness existence of capacity-achieving
input distributions, and Section IV asymptotic conditioning limits) are formalized and proved under
standard Lean axioms. Section VI numerical Blahut–Arimoto evaluations for specific parameter
choices $(L, \lambda)$ and empirical plots are represented by the proved precision-adjusted
capacity upper and lower bound theorems (`prcCapacity_le_baa_patternConditioned`,
`prcCapacity_le_baa_combinedTruncated`, `prcCapacity_le_baa_perBitTruncated`,
`prcCapacity_le_baa_lengthTruncated`, `prcCapacity_ge_baa_combinedTruncated`,
`prcCapacity_ge_baa_lengthTruncated`).

## Section-to-Module Mapping

| Paper Section | Module | Main Declarations |
| :--- | :--- | :--- |
| Section II & Section III (Channel model, Poisson CDF via `Real.upperIncompleteGamma`, auxiliary channel $C_V$, $C_\lambda \le C_V$) | `Papers/arxiv_2410_02342/ChannelModel.lean` | `poissonPMF`, `toMeasure_poissonPMF`, `poissonCDF`, `poissonCDF_eq_one_sub`, `poissonCDF_eq_sum`, `prcRepeatWord`, `prcRepeatWord_collision_example`, `prcPatternPMF`, `map_sum_prcPatternPMF`, `prcBlockChannel`, `map_length_prcBlockChannel`, `prcBlockChannel_prob_length_le`, `prcOutput_prob_length_le`, `outputInfoTerm`, `countableChannelMutualInfo`, `countableChannelMutualInfo_eq_channelMutualInfo`, `countableChannelMutualInfo_eq_entropy_sub`, `prcAuxBlockCapacity`, `prcAuxCapacity`, `prcBlockCapacityRate`, `prcCapacity`, `prcCapacity_le_prcAuxCapacity` |
| Section III.A, III.B, III.C (Lemma 1 output-set partitioning, Eqs. (1)–(10), DPI derivations via pruned/merged channels $Ch_1, Ch_2$, output-length truncated PRC) | `Papers/arxiv_2410_02342/OutputPartitioning.lean` | `restrictedPMF`, `restrictedChannel`, `countableChannelMutualInfo_eq_tsum_partition`, `countableChannelMutualInfo_eq_sum_partition`, `noiselessBinary_partition_counterexample`, `restrictedChannel_mutualInfo_lower_bound`, `restrictedChannel_mutualInfo_upper_bound`, `restrictedChannel_mutualInfo_lower_bound_via_dpi`, `restrictedChannel_mutualInfo_upper_bound_via_dpi`, `pruneMergeMap`, `countableChannelMutualInfo_map_pruneMergeMap`, `upperStageOneChannel`, `upperStageTwoChannel`, `upperStageOneChannel_bind_upperStageTwoChannel`, `countableChannelMutualInfo_upperStageOneChannel`, `prcLengthTruncatedChannel`, `prcBlockMutualInfo_ge_lengthTruncated`, `prcBlockMutualInfo_le_lengthTruncated`, `prcAuxCapacity_ge_lengthTruncated`, `prcAuxCapacity_le_lengthTruncated_at_input`, `prcAuxCapacity_le_lengthTruncated`, `prcCapacity_le_lengthTruncated` |
| Section IV (General side-information joint channel, intrinsic $I(X^L; S \mid Y^{L'})$, chain-rule identities Eqs. (11)–(14)) | `Papers/arxiv_2410_02342/SideInfoBounds.lean` | `outputInfoTerm_le_subchannel_add_residual`, `subchannel_mutualInfo_upper_bound_entropy`, `subchannel_mutualInfo_upper_bound`, `sideInfoJointChannel`, `sideInfo_mutualInfo_eq_zero`, `countableChannelMutualInfo_sideInfoJointChannel`, `condMutualInfoSideInfoTerm`, `condMutualInfoSideInfo`, `condMutualInfoSideInfo_nonneg`, `condMutualInfoSideInfo_le_binEntropyBase2`, `countableChannelMutualInfo_eq_mix_sub_condMutualInfoSideInfo`, `countableChannelMutualInfo_sideInfoJointChannel_eq_add`, `countableChannelMutualInfo_ge_mix_sub_binEntropyBase2`, `subchannel_mutualInfo_lower_bound` |
| Section IV (Per-bit and combined PRC repetition conditioning, sharp $1/L$-normalized Eqs. (13), (15), (16)) | `Papers/arxiv_2410_02342/PerBitBounds.lean` | `prcEventProb`, `prcConditionedPatternPMF`, `prcPatternConditionedChannel`, `prcBlockChannel_eq_mix_patternConditioned`, `prcBlockMutualInfo_eq_mix_sub_condMutualInfoSideInfo`, `prcBlockMutualInfo_ge_patternConditioned`, `prcBlockMutualInfo_le_patternConditioned`, `prcAuxCapacity_ge_patternConditioned`, `prcAuxCapacity_le_patternConditioned_at_input`, `prcAuxCapacity_le_patternConditioned`, `prcPerBitFinset`, `prcPerBitTruncatedChannel`, `prcCapacity_le_perBitTruncated`, `prcCombinedFinset`, `prcCombinedProb`, `prcCombinedTruncatedChannel`, `prcAuxCapacity_ge_combinedTruncated`, `prcAuxCapacity_le_combinedTruncated_at_input`, `prcAuxCapacity_le_combinedTruncated`, `prcCapacity_le_combinedTruncated` |
| Section V (Countable base-2 Shannon entropy, Poisson entropy upper bound, single-block conditional output entropy series, side-information decompositions Eq. (17)) | `Papers/arxiv_2410_02342/PoissonEntropy.lean` | `countablePMFEntropyBase2`, `poissonEntropyBase2`, `hasSum_poissonPMF_mul_natCast`, `hasSum_poissonPMF_mul_sq_sub`, `summable_negMulLog_poissonPMF`, `poissonEntropyBase2_le_half_logb`, `prcSingleBlockCondEntropyAtLength`, `prcSingleBlockCondEntropyGivenLength`, `summable_prcSingleBlockCondEntropyAtLength`, `summable_negMulLog_prcOutputPMF`, `prcSingleBlockCondEntropyGivenLength_eq_sub`, `rvMutualInfo_sideInfo_decomposition`, `rvMutualInfo_ge_joint_sub_condEntropy`, `rvMutualInfo_ge_joint_add_entropy_sub_condEntropy_sub_entropy`, `rvMutualInfo_ge_joint_sub_entropy`, `countablePMFEntropyBase2_map_fst_le`, `countablePMFEntropyBase2_le_add_map_fst_map_snd`, `countableChannelMutualInfo_fst_ge_add_entropy_fst_sub_entropy_joint`, `countableChannelMutualInfo_fst_ge_sub_entropy_snd` |
| Section IV & Section V (Multi-block side-information and conditional entropy rates Eqs. (19), (20), Section IV asymptotic limits, compactness maximizer $P_1^*(X^L)$) | `Papers/arxiv_2410_02342/MultiBlockEntropy.lean` | `prcSideInfoJointPMF`, `countablePMFEntropyBase2_pi`, `sideInfo_block_entropy_rate`, `tendsto_sideInfo_block_entropy_rate`, `prcMultiBlockTupleChannel`, `prcMultiBlockTupleOutputPMF`, `prcMultiBlockCondEntropyGivenLength`, `prcMultiBlockCondEntropyGivenLength_le_sum`, `prcMultiBlockCondEntropyGivenLength_iid`, `subblock_condEntropy_rate_le`, `tendsto_subblock_condEntropy_rate_iid`, `tendsto_poissonCDF_atTop`, `tendsto_prcPerBitProb_atTop`, `tendsto_binEntropyBase2_prcPerBitProb_atTop`, `tendsto_prcCombinedProb_atTop`, `tendsto_binEntropyBase2_prcCombinedProb_atTop`, `exists_maximizing_input_countableChannelMutualInfo`, `exists_isMaxOn_prcBlockMutualInfo` |
| Section V & Section VI (Multi-block PRC concatenation, subadditivity, finite-block Eq. (21), capacity lower bounds (22)–(23), Blahut–Arimoto bounds (24)–(25)) | `Papers/arxiv_2410_02342/LowerBounds.lean` | `countablePMFEntropyBase2_prod`, `countableChannelMutualInfo_prod_channelProd`, `countableChannelMutualInfo_channelProd_le`, `prcRepeatWord_fin_append`, `prcBlockChannel_fin_append`, `prcAuxBlockCapacity_add_le`, `prcAuxBlockCapacity_mul_le`, `prcAuxBlockCapacity_mul_le`, `prcAuxBlockCapacity_add_ge_sub_poissonEntropy`, `prcAuxBlockCapacity_mul_ge_sub_poissonEntropy`, `prcRepeatedInputPMF`, `prcMultiBlockOutputPMF`, `prcMultiBlockOutputEntropy_ge_mul_condEntropy`, `prcMultiBlockMutualInfo_ge_add_outputEntropy_sub_condEntropy`, `prcAuxCapacity_mul_ge_add_outputEntropy_sub_condEntropy_at_input`, `prcCapacity_ge_prcAuxCapacity_sub_poissonEntropy`, `prcCapacity_ge_patternConditioned`, `prcCapacity_ge_combinedTruncated`, `prcCapacity_ge_perBitTruncated`, `prcCapacity_ge_lengthTruncated`, `prcCapacity_le_baa_patternConditioned`, `prcCapacity_le_baa_combinedTruncated`, `prcCapacity_le_baa_perBitTruncated`, `prcCapacity_le_baa_lengthTruncated`, `prcCapacity_ge_baa_combinedTruncated`, `prcCapacity_ge_baa_lengthTruncated` |
| Section IV & Section V (Fekete asymptotic capacity limit, output-entropy rate `prcOutputEntropyRate` and asymptotic Eq. (21), literal Eq. (13) counterexamples) | `Papers/arxiv_2410_02342/AsymptoticBounds.lean` | `subadditive_prcAuxBlockCapacity`, `subadditive_lim_prcAuxBlockCapacity`, `tendsto_prcBlockCapacityRate`, `tendsto_prcAuxCapacity_mul`, `countablePMFEntropyBase2_map_le`, `prcMultiBlockOutputPMF_add`, `subadditive_prcMultiBlockOutputEntropy`, `prcOutputEntropyRate`, `tendsto_prcMultiBlockOutputEntropyRate`, `prcOutputEntropyRate_ge_condEntropy`, `prcCapacity_ge_add_outputEntropyRate_sub_condEntropy`, `prcCapacity_ge_add_outputEntropyRate_sub_condEntropy_at_input`, `exists_maximizing_input_prcCapacity_ge_LB2`, `prcAuxCapacity_le_one`, `one_lt_prcBlockMutualInfo_four_two`, `literal_eq_new3_perBit_counterexample`, `literal_eq_new3_combined_counterexample` |

## Formalization Notes

During formalization of `arXiv:2410.02342v1` (`Mohammad_ISIT_2023_v13.tex`),
two minor, repairable discrepancies in the stated equations were identified and resolved with
explicit counterexamples and sharp repaired theorems; all downstream capacity bounds of the paper
hold in full:

1. **Input-independent partition mass condition in Section III.A, Lemma 1**
   (`Mohammad_ISIT_2023_v13.tex:177-227`, Lemma 1, Eqs. (1), (3), `arXiv:2410.02342v1`):
   - Lemma 1 states $I(X^L; Y^{L'}) = \sum_k P(\mathcal{B}_k)\, R(Ch(L, \mathcal{B}_k), P(X^L))$
     for an arbitrary output partition $\{\mathcal{B}_k\}$ of a DMC $Ch(L)$. In the proof
     (lines 213–225), each row's transition probabilities in $\mathcal{B}_k$ are normalized by the
     common scalar $P(\mathcal{B}_k)$, which requires the partition row sum
     $\sum_{i \in \mathcal{B}_k} p_{ji}$ to equal $P(\mathcal{B}_k)$ independently of the input
     word $x_j$. Without this condition, the partition index $k$ itself can reveal information
     about $X^L$.
   - **Disproof under literal statement**:
     `Papers.arxiv_2410_02342.noiselessBinary_partition_counterexample`
     (`Papers/arxiv_2410_02342/OutputPartitioning.lean`) exhibits the noiseless binary channel on
     `Bool` ($L = 1$) with uniform input and singleton partitions
     $\mathcal{B}_{\mathrm{false}} = \{\mathrm{false}\}$,
     $\mathcal{B}_{\mathrm{true}} = \{\mathrm{true}\}$, where $I(X; Y) = 1$ while every
     restricted subchannel has mutual information $0$.
   - **Sharp repair & downstream validity**:
     `Papers.arxiv_2410_02342.countableChannelMutualInfo_eq_tsum_partition` and
     `Papers.arxiv_2410_02342.countableChannelMutualInfo_eq_sum_partition` prove Lemma 1 under
     the exact input-independent row-sum hypothesis
     `∀ k x, HasSum (fun y : {y // partOf y = k} ↦ (W x y.1).toReal) (q k)`. In the paper's
     application to the PRC in Section III.C (output-length partition $R = |Y^{L'}| \sim
     \mathrm{Pois}(L\lambda)$, lines 307–322), this hypothesis holds unconditionally
     (`hasSum_boundedBitWord_prcBlockChannel`), so all downstream Section III.C bounds hold without
     modification.

2. **Missing $1/L$ normalization factor in Section IV, Eq. (13) (and Eqs. (15), (16))**
   (`Mohammad_ISIT_2023_v13.tex:346-373`, `arXiv:2410.02342v1`):
   - In Section III.A (Eqs. (7)–(9), lines 244–258) and Section V
     (Eq. (23), lines 511–518), $C_V = \frac{1}{L}\max_{P(X^L)} I(X^L; Y^{L'}) \le 1$ is
     the per-bit auxiliary capacity. In Section IV, Eq. (13) (lines 346–348) writes
     $C_V \ge P_s \bigl(\max_{P(X^L)} I(X^L; Y^{L'} \mid S = 1)\bigr) - H(S)$, omitting the $1/L$
     factor on the right-hand side (writing $C_V$ where $L \cdot C_V$ is intended).
   - **Disproof under literal statement**:
     `Papers.arxiv_2410_02342.literal_eq_new3_perBit_counterexample` and
     `Papers.arxiv_2410_02342.literal_eq_new3_combined_counterexample`
     (`Papers/arxiv_2410_02342/AsymptoticBounds.lean`) show at $(\lambda, L) = (4, 2)$ that
     $C_V(4, 2) \le 1$ (`prcAuxCapacity_le_one`), whereas for sufficiently large truncation
     thresholds $r_m$ (and $R_m = 2 r_m$) the literal right-hand side
     $P_s \cdot f(Ch_4(2, S = 1)) - H(S)$ strictly exceeds $1 > C_V(4, 2)$.
   - **Sharp repair & downstream validity**:
     `Papers.arxiv_2410_02342.prcAuxCapacity_ge_patternConditioned`,
     `Papers.arxiv_2410_02342.prcAuxCapacity_ge_perBitTruncated`, and
     `Papers.arxiv_2410_02342.prcAuxCapacity_ge_combinedTruncated`
     (`Papers/arxiv_2410_02342/PerBitBounds.lean`) prove the sharp $1/L$-normalized inequality
     $C_V \ge \frac{1}{L} P_s\, f(Ch_\lambda(L, S = 1)) - \frac{1}{L} H(S)$ used downstream in
     Section V Eq. (23) (`prcCapacity_ge_combinedTruncated`). Similarly, Eqs.
     (15) and (16) (lines 365–372) omit the $1/L$ factor on the upper bound
     (making the literal upper bounds weaker by a factor of $L$); our formalization proves the
     sharp $1/L$-normalized upper bounds `prcAuxCapacity_le_patternConditioned_at_input`,
     `prcAuxCapacity_le_patternConditioned`, `prcAuxCapacity_le_perBitTruncated`, and
     `prcAuxCapacity_le_combinedTruncated` matching Eq. (9) and Section VI
     Eqs. (24)–(25). (In Section V, the unnumbered intermediate display on line 455 also has a
     parenthetical sign flip that weakens the inequality and is immediately corrected in Eq.
     (21), lines 495–496, which we prove in full asymptotic form in
     `AsymptoticBounds.lean`.)

## Source & Attribution

- **Title**: *Capacity Bounds for the Poisson-Repeat Channel*
- **Authors**: Mohammad Kazemi, Tolga M. Duman
- **Source**: `arXiv:2410.02342v1` (2024), <https://arxiv.org/abs/2410.02342>
- **Copyright**: Copyright © 2024 Mohammad Kazemi, Tolga M. Duman (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license
  (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original work is provided "as-is"
  and "as-available", without representations or warranties of any kind.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2410_02342/`, `Papers/arxiv_2410_02342.lean`,
  and the accompanying `README.md` (`## Formalization Notes`) are an AI-generated formalization
  adapted from the source preprint `arXiv:2410.02342v1`, translating the mathematical definitions,
  lemmas, theorems, and proofs into Lean 4.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies permission to assert or
  imply that the original authors or attribution parties endorse this adaptation or its use.
