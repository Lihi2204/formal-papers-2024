# SLIPT in Joint Dimming Multi-LED OWC Systems with Rate Splitting Multiple Access

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical model, optimization theory, Markov decision process (MDP) and Proximal Policy Optimization (PPO) formulation, and indoor room simulation benchmarks from `arXiv:2402.16629v2`.

## Source & Attribution

- **Title**: *SLIPT in Joint Dimming Multi-LED OWC Systems with Rate Splitting Multiple Access*
- **Author(s)**: Sepideh Javadi, Sajad Faramarzi, Farshad Zeinali, Hosein Zarini, Mohammad Robat Mili, Panagiotis D. Diamantoulakis, Eduard Jorswieck, George K. Karagiannidis
- **Copyright**: Copyright © 2024 Sepideh Javadi, Sajad Faramarzi, Farshad Zeinali, Hosein Zarini, Mohammad Robat Mili, Panagiotis D. Diamantoulakis, Eduard Jorswieck, George K. Karagiannidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16629 (`arXiv:2402.16629v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2402.16629v2` (`ICC2024.tex` and Figs. 1–5, corresponding to `Fig0.pdf`–`Fig4.pdf`).
- **Coverage boundary**: All formal definitions, constraints, analytical propositions, complexity reductions, PPO/MDP update equations, and physical room/parameter instantiations across Sections II–IV are formalized and proved. Fig. 1 (`Fig0.pdf`) illustrates the system architecture, and empirical stochastic RL training curves and numerical plot values in Figs. 2–5 (`Fig1.pdf`–`Fig4.pdf`) are simulation experiments in the source paper rather than formal theorems; their underlying analytical properties (monotonicity with respect to QoS and minimum harvested power, RSMA specialization to SDMA and two-user NOMA, and positive-rate / positive-energy-efficiency feasibility at the `8 m × 8 m × 3 m` room and Table I parameters with dimming ratio `2 / 3`) are proved formally.

## Module Map

| Source Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section II-A (`Signal Model`, Eqs. 1–2) | [ChannelAndDimming.lean](Papers/arxiv_2402_16629/ChannelAndDimming.lean) | `rsmaTransmitSignal`, `dynamicRangeMargin`, `SatisfiesDynamicRange`, `rsmaTransmitSignal_mem_Icc` |
| Section II-B (`Channel Model`, Eqs. 3–4) | [ChannelAndDimming.lean](Papers/arxiv_2402_16629/ChannelAndDimming.lean) | `lambertianOrder`, `concentratorGain`, `losChannelGain`, `linkDistance` |
| Section II-C (`JD Control`, Eqs. 5–7) | [ChannelAndDimming.lean](Papers/arxiv_2402_16629/ChannelAndDimming.lean) | `ledSelectionMatrix`, `activeLedCount`, `jdActiveLedTarget`, `jdReferenceBias`, `jdBiasCurrent`, `jdBiasCurrent_dimming_eq`, `jdBiasCurrent_mem_Icc`, `dynamicRangeMargin_jdBiasCurrent_pos` |
| Section II-D (`Data Rate`, Eqs. 8–11) | [RateAndHarvesting.lean](Papers/arxiv_2402_16629/RateAndHarvesting.lean) | `effectiveChannelInner`, `commonSinr`, `commonRate`, `privateSinr`, `privateRate`, `SatisfiesCommonDecoding`, `minCommonRate`, `aggregateRate`, `exists_commonSplit_eq_minCommon`, `rsma_reduces_to_sdma`, `rsma_embeds_twoUser_noma` |
| Section II-E & IV (`Energy Harvesting`, Eqs. 12–13) | [RateAndHarvesting.lean](Papers/arxiv_2402_16629/RateAndHarvesting.lean) | `harvestedPower`, `totalDCPower`, `totalPower`, `systemEnergyEfficiency`, `harvestedPower_nonneg`, `harvestedPower_mono_iDC`, `harvestedPower_mono_active`, `totalDCPower_jd_eq`, `systemEnergyEfficiency_pos` |
| Section II-F (`Problem Formulation`, `P_1`, `C_1`–`C_7`, Eq. 14) | [OptimizationProblem.lean](Papers/arxiv_2402_16629/OptimizationProblem.lean) | `OWCConfig`, `ResourceAllocation`, `IsFeasibleP1`, `IsFeasibleP1Nonneg`, `p1OptValue`, `c6_iff_activeLedCount_eq`, `objRate_ge_mul_qos_of_feasible`, `isFeasibleP1_antitone_minQoS`, `p1OptValue_antitone_minQoS`, `isFeasibleP1_antitone_minHarvestedPower`, `p1OptValue_antitone_minHarvestedPower`, `isFeasibleP1_monotone_powerBudget`, `p1OptValue_monotone_powerBudget`, `objRate_le_capBound_of_feasible`, `bddAbove_p1Rates`, `exists_isGreatest_p1_of_feasible`, `not_concaveOn_commonRate`, `partitionConfig`, `exists_feasibleP1_partitionConfig_iff`, `exists_feasibleP1_partition_two` |
| Section III-B (`The PPO-Based Analysis`, Eqs. 18–23) | [PPOSurrogate.lean](Papers/arxiv_2402_16629/PPOSurrogate.lean) | `discountedReturn`, `discountedReturn_bellman`, `policyRatio`, `tdAdvantage`, `clipInterval`, `ppoUnclippedIntegrand`, `ppoClipIntegrand`, `ppoSurrogateObj`, `ppoClipSurrogateObj`, `ppoClipSurrogateObj_le`, `criticTarget`, `criticBatchMSE`, `sgdUpdateVec` |
| Section IV (`Simulation Results`, room & Table I) | [RoomGeometry.lean](Papers/arxiv_2402_16629/RoomGeometry.lean) | `IndoorRoom`, `IsInRoomBox`, `IsInUserZone`, `paperRoom`, `paperLedCoords`, `paperLedPos`, `paperLedPos_mem_room`, `paperLedPos_x_spacing`, `paperLedPos_y_spacing`, `paperLedPos_injective`, `paperLed_user_linkDistance_ge`, `verticalCosAngle`, `verticalLosGain`, `table1FOV`–`table1PowerBudget`, `table1RefBias_eq_jdReferenceBias`, `table1LambertianOrder_eq_one`, `table1ConcentratorGain_zero` |
| Section III-A (`MDP formulation`, Eqs. 15–17, Alg. 1) & Section IV benchmarks | [MDPAndBenchmarks.lean](Papers/arxiv_2402_16629/MDPAndBenchmarks.lean) | `MDPState`, `MDPAction`, `mdpStateOfAllocation`, `constraintIndicator`, `constraintIndicators`, `mdpReward`, `mdpReward_of_feasible`, `mdpReward_lt_of_not_feasible`, `MDPTransition`, `observeTransition`, `PPOActorCriticState`, `ppoUpdateStep`, `table1Channel`, `table1OWCConfig`, `paperFourUserPos`, `exists_feasibleP1Nonneg_table1Room`, `p1OptValue_table1Room_ge`, `p1OptValue_table1Room_eh_monotone`, `p1OptValue_table1Room_qos_monotone` |

Umbrella export: [Papers/arxiv_2402_16629.lean](Papers/arxiv_2402_16629/).
