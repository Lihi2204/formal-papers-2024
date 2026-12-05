# QuantumLeak: Stealing Quantum Neural Networks from Cloud-based NISQ Machines (`arXiv:2403.10790`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, equations, algorithmic
structures, and analytical properties in Zhenxiao Fu, Min Yang, Cheng Chu, Yilun Xu, Gang Huang,
and Fan Chen, *QuantumLeak: Stealing Quantum Neural Networks from Cloud-based NISQ Machines*
(`arXiv:2403.10790`).

**Scope:** All formalized results in this package are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Because the source manuscript (accepted at
IJCNN 2024) is primarily an applied study of Quantum Neural Network (QNN) model extraction on IBM
NISQ hardware, its empirical hardware accuracy measurements on MNIST and Fashion-MNIST (Tables
1–3 and Figures 1–8 of `main.tex`) are experimental benchmarks outside the scope of formal proof;
this package formalizes the paper's mathematical framework, Equation (1), Algorithm 1, and stated
analytical properties.

## Source & Attribution

- **Title**: *QuantumLeak: Stealing Quantum Neural Networks from Cloud-based NISQ Machines*
- **Author(s)**: Zhenxiao Fu, Min Yang, Cheng Chu, Yilun Xu, Gang Huang, Fan Chen
- **Copyright**: Copyright © 2024 Zhenxiao Fu, Min Yang, Cheng Chu, Yilun Xu, Gang Huang, Fan Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.10790 (`arXiv:2403.10790`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Correspondence with `main.tex`

All declarations live inside `namespace Papers.arxiv_2403_10790` and are exported through
`Papers/arxiv_2403_10790.lean`.

### 1. `Papers/arxiv_2403_10790/HuberLoss.lean` (§IV-C, Eq. (1), `main.tex:294-300`)

Reuses `Cslib.MachineLearning.empiricalRisk` (`CslibFrontier.MachineLearning.LossMinimization.Basic`)
and `Cslib.median` (`CslibFrontier.Foundations.Data.Finset.Median`):

- **Equation (1) Huber loss (`huberLoss`, `huberDeriv`):** piecewise quadratic/linear formulas
  (`huberLoss_quadratic_of_abs_le`, `huberLoss_linear_of_lt_abs`), boundary value agreement at
  `|a| = δ` (`huberLoss_boundary_pos_eq`, `huberLoss_boundary_neg_eq`), matching slopes and global
  `C¹` smoothness (`huberLoss_hasDerivAt`, `huberLoss_deriv_boundary_pos`,
  `huberLoss_deriv_boundary_neg`, `huberLoss_contDiff_one`), convexity (`huberLoss_convexOn`),
  `δ`-Lipschitzness (`huberLoss_lipschitzWith`), comparison with squared and absolute losses
  (`huberLoss_le_half_squaredLoss`, `huberLoss_le_mul_absLoss`), and the small-`δ` absolute-loss
  limit (`tendsto_huberLoss_div_delta_at_zero`).
- **Squared loss vs. absolute loss estimators (`main.tex:299`):** exact bias-variance decomposition
  and unique mean-unbiased optimality of empirical squared loss
  (`empiricalSquaredLoss_eq_add_sq`, `empiricalSquaredLoss_minimized_iff_eq_sampleMean`), unbounded
  single-outlier shift (`sampleMean_update_sub`, `squaredLoss_outlier_unbounded`), exact sample
  median characterization for empirical absolute loss (`empiricalAbsLoss_minimized_iff_isSampleMedian`,
  `cslib_median_isSampleMedian`, `isMinOn_empiricalAbsLoss_cslib_median`), and single-outlier
  invariance (`absLoss_outlier_invariance`).
- **Huber M-estimators:** empirical risk convexity (`empiricalHuberLoss_convexOn`), first-order
  optimality (`empiricalHuberLoss_isMinOn_iff_sum_deriv_eq_zero`), existence in `[min x, max x]`
  (`exists_min_empiricalHuberLoss`), and uniform `2δ/m` single-outlier gradient bound
  (`empiricalHuberLoss_deriv_single_outlier_bound`).

### 2. `Papers/arxiv_2403_10790/QNNModel.lean` (§II-A, §IV-C, §VI, `main.tex:115-175, 295, 342-356, 422-424`)

Reuses `Cslib.Quantum.{Qubits,Gate,PlacedGate,Circuit,ket,measureProb,IsDensityMatrix,pureState,partialTraceRight}`,
`Cslib.Quantum.Gate.controlled`, and `Cslib.GameTheory.PredictionMarket.{lmsrPrice,lmsrCost}`:

- **Qubits, parameterized gates, and VQC ansatz:** `mkQubit` (`norm_mkQubit_sq`), unitary rotation
  gates `rzGate` (`rzGate_add`), `ryGate`, `rxGate`, two-qubit `crxGate`, and the `L`-layer
  `RZ`–`RY`–`RZ`–ring-`CRX` ansatz `vqcBlock`/`vqcAnsatz` (`vqcBlock_length`, `vqcAnsatz_length`,
  `vqcAnsatz_norm_eval`).
- **QNN composition, softmax, and NLL loss:** `QNN` (`Q = M ∘ U(θ) ∘ E(x)`), normalized Born-rule
  class probabilities (`QNN.rawProb_nonneg`, `QNN.sum_rawProb_eq_one`, `QNN.rawProb_le_one`),
  `softmax`/`logSoftmax`/`nllLoss` (`softmax_pos`, `sum_softmax_eq_one`, `softmax_strictMono_iff`,
  `nllLoss_eq_lmsrCost_sub`, `nllLoss_nonneg`, `nllLoss_add_const`).
- **NISQ noise models:** 2×2 SPAM readout confusion and unfolding matrices (`spamMatrix`,
  `spamMitigateMatrix`, `isColumnStochastic_spamMatrix`, `spam_preserves_simplex`,
  `spamMitigate_mulVec_spam`, `spam_l1_distortion_le`) and the depolarizing channel
  (`depolarizingChannel`, `isDensityMatrix_depolarizingChannel`, `depolarizingChannel_comp`,
  `depolarizingChannel_iter`).
- **Meyer–Wallach entanglement metric (`main.tex:351, 423`):** single-qubit reduced density
  `reducedQubitDensity`, universal 2×2 purity bounds (`purity_mem_Icc_of_isDensityMatrix_bool`),
  `meyerWallach_mem_Icc`, `meyerWallach_ket_eq_zero`, `meyerWallach_bell_eq_one`, and local
  single-qubit unitary invariance (`meyerWallach_invariant_singleQubitGate`).

### 3. `Papers/arxiv_2403_10790/BaggingEnsemble.lean` (§II-B, §III-A, §IV-B–C, §VII-C, Alg. 1, `main.tex:166-186, 247-303, 437-440`)

Reuses `Cslib.majority`, `Cslib.Probability.PMF.{pi,toOuterMeasure_apply_toReal,pi_sum_le_mean_sub_card_mul}`,
and `Cslib.Probability.PMF.uniformOfFintype`:

- **Query dataset & out-of-bag partition:** `queryDataset`, `inBagSet`, `oobSet`, exact partition
  (`disjoint_inBag_oob`, `card_inBag_add_card_oob`), and exact uniform i.i.d. out-of-bag
  probability `(1 - 1 / N)^B` (`oob_prob_eq`, `oob_prob_pos`).
- **Algorithm 1 (`a:bagging_algo`, `main.tex:264-291`):** `BaggingState`, `baggingStep`,
  `baggingTrain`, validation-threshold monotonicity (`baggingStep_lastAcc_le`,
  `baggingTrain_lastAcc_ge`), committee-size bound (`baggingTrain_committee_length_le`), and query
  budget bound (`bagging_query_budget_le`).
- **Ensemble convex-loss & variance reduction:** Jensen reduction for convex and Huber losses
  (`convex_loss_ensembleAvg_le`, `huberLoss_ensembleAvg_le`) and exact `σ² / N_C` variance
  reduction for pairwise uncorrelated base learners (`pmfVar_ensembleAvg_of_uncorrelated`,
  `pmfVar_ensembleAvg_strict_lt`).
- **Majority-vote amplification & diminishing returns:** `majorityVote`, `committeeAccuracy`,
  exact Bernoulli product-measure bridge (`prob_majorityVote_eq_committeeAccuracy`), exact
  Condorcet step-gain identity (`committeeAccuracy_succ_sub`), strict committee-size monotonicity
  (`committeeAccuracy_strictMono`, `committeeAccuracy_gt_single`), universal diminishing marginal
  returns (`committeeAccuracy_diminishing_returns`), and Hoeffding exponential error bound
  (`majorityVote_error_hoeffding_le`).

### 4. `Papers/arxiv_2403_10790/Witnesses.lean`

Unconditional concrete non-degenerate joint witnesses inhabiting the main structures and theorems:
`witness_huber_mean_median_outlier`, `witness_vqc_qnn_4qubit_L2`, `witness_nisq_noise_ibm_auckland`,
and `witness_bagging_committee_3_5_7`.

## Scope & Modeling Notes

- **Algorithm 1 (`a:bagging_algo`, `main.tex:264-291`, `arXiv:2403.10790`):** The source pseudocode
  compares `Acc_i ≥ Acc_{i-1}` inside the loop `for i = 0; i < N_C; i++` without fixing a numeric
  initial value `Acc_{-1}`, and writes a second-stage update on `D_i` when the condition holds.
  Accordingly, `baggingStep` and `baggingTrain` take an explicit initial `BaggingState` (supplying
  the baseline threshold `lastAcc`) and a `refine` operator.
- **Empirical evaluations:** Tables 1–3 and Figures 1–8 of `main.tex` report numerical accuracy
  measurements from executing Qiskit/BQSKit circuits on the `IBM_Auckland` NISQ device over MNIST
  and Fashion-MNIST; these experimental benchmarks are not mathematical theorems and are not encoded
  as axioms or synthetic formulas.
