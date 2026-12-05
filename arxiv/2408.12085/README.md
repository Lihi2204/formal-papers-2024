# Controllability and Observability of Temporal Hypergraphs (`arXiv:2408.12085v1`)

Lean 4 formalization of *Controllability and Observability of Temporal Hypergraphs* by Anqi Dong,
Xin Mao, and Can Chen (`arXiv:2408.12085v1`, https://arxiv.org/abs/2408.12085) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem
axioms.

Several rank criteria and numerical conclusions in Sections III, IV, and V of `arXiv:2408.12085v1`
cannot hold as stated under the paper's standing hypotheses; each is formally refuted by a public
zero-`sorry` standard-Lean-axioms counterexample theorem and accompanied by its sharp repaired
formulation (see [Refuted Key Results](#refuted-key-results) and
[Formalization Notes](#formalization-notes) below).

## Source & Attribution

- **Title**: *Controllability and Observability of Temporal Hypergraphs*
- **Author(s)**: Anqi Dong, Xin Mao, Can Chen
- **Copyright**: Copyright © 2024 Anqi Dong, Xin Mao, Can Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12085 (`arXiv:2408.12085v1`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Refuted Key Results

Each claim below from `arXiv:2408.12085v1` (`manuscript.tex`) does
not hold under the paper's standing hypotheses and is formally refuted by a public zero-`sorry` Lean
theorem using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section III.A, Proposition 1 (`manuscript.tex:202–215, 233`, `arXiv:2408.12085v1`) & Corollary 2 (`manuscript.tex:260–267`, `arXiv:2408.12085v1`) — Sufficiency of the displayed controllability matrix recursion**: the displayed recursion omits $-\frac{\partial \mathbf{m}_{i-1}^{(p)}}{\partial \mathbf{x}}\mathbf{f}(\mathbf{x}, t)$ for $i \ge 2$ and $k \ge 3$, refuted by `Papers.arxiv_2408_12085.refute_prop1_paperControllabilityMatrix_sufficiency`, `Papers.arxiv_2408_12085.refute_cor2_homoPaperControllabilityMatrix_sufficiency`, `Papers.arxiv_2408_12085.not_isLocallyWeaklyControllableAt_errataThree`, `Papers.arxiv_2408_12085.rank_paperControllabilityMatrix_errataThree_eq_three`, and `Papers.arxiv_2408_12085.rank_lieControllabilityMatrix_errataThree_le_two` (see [Formalization Notes](#formalization-notes) §1).

2. **Section III.A, Proposition 1 (`manuscript.tex:202–215`, `arXiv:2408.12085v1`) & Corollary 3 (`manuscript.tex:274–287`, `arXiv:2408.12085v1`) — Necessity of full controllability rank at an isolated instant $t_0 > 0$**: even for linear time-varying systems ($k = 2$), a system can be globally weakly controllable while its finite-step controllability matrix drops rank at an isolated instant $t_0$, refuted by `Papers.arxiv_2408_12085.refute_prop1_cor3_necessity`, `Papers.arxiv_2408_12085.refute_lieControllabilityMatrix_necessity`, `Papers.arxiv_2408_12085.refute_cor3_linearControllabilityMatrix_necessity`, `Papers.arxiv_2408_12085.rank_paperControllabilityMatrix_errataLinear_at_one`, and `Papers.arxiv_2408_12085.isWeaklyControllable_errataLinear` (repaired sufficiency and time-invariant equivalence proved in `Papers.arxiv_2408_12085.isLocallyWeaklyControllableAt_of_rank_linearControllabilityMatrix`, `Papers.arxiv_2408_12085.isWeaklyControllable_of_rank_linearControllabilityMatrix`, and `Papers.arxiv_2408_12085.isWeaklyControllable_const_two_iff_rank`, with non-degenerate witness `Papers.arxiv_2408_12085.isWeaklyControllable_rampLinear`; see [Formalization Notes](#formalization-notes) §2).

3. **Section III.A, Proposition 1 (`manuscript.tex:202–215`, `arXiv:2408.12085v1`) & Corollary 2 (`manuscript.tex:260–267`, `arXiv:2408.12085v1`) vs. Section II.C, Definition 3 (`manuscript.tex:163–165`) — Higher-order unilateral drift obstruction**: even when the full Lie-bracket controllability matrix `lieControllabilityMatrix` (and `homoLieControllabilityMatrix`) has full rank $n$, a polynomial system of degree $k - 1 \ge 2$ can fail forward-time local weak controllability due to sign-definite drift terms, refuted by `Papers.arxiv_2408_12085.refute_lieControllabilityMatrix_sufficiency_for_def3`, `Papers.arxiv_2408_12085.rank_lieControllabilityMatrix_errataDrift_eq_two`, `Papers.arxiv_2408_12085.rank_homoLieControllabilityMatrix_errataDrift_eq_two`, and `Papers.arxiv_2408_12085.not_isLocallyWeaklyControllableAt_errataDrift` (see [Formalization Notes](#formalization-notes) §3).

4. **Section IV, Proposition 4 (`manuscript.tex:371–381, 378`, `arXiv:2408.12085v1`), Corollary 5 (`manuscript.tex:411–418, 415`, `arXiv:2408.12085v1`), and Corollary 6 (`manuscript.tex:423–429`, `arXiv:2408.12085v1`) — Omitted covector Jacobian term in the observability recurrence (both sufficiency and necessity) and isolated-time rank necessity**: the displayed observability recurrence omits $\sum_{j=2}^k (j - 1)\mathbf{N}_{i-1}\mathscr{A}_j(t)\mathbf{x}^{j-2}$, failing both necessity (refuted by `Papers.arxiv_2408_12085.refute_prop4_cor5_paperObservabilityMatrix_necessity`, `Papers.arxiv_2408_12085.paperObservabilityMatrix_errataObs_rank`, `Papers.arxiv_2408_12085.isWeaklyObservable_errataObs`) and sufficiency (refuted by `Papers.arxiv_2408_12085.refute_prop4_paperObservabilityMatrix_sufficiency`, `Papers.arxiv_2408_12085.refute_cor5_homoPaperObservabilityMatrix_sufficiency`, `Papers.arxiv_2408_12085.rank_paperObservabilityMatrix_errataObsSuff_eq_two`, `Papers.arxiv_2408_12085.not_isLocallyWeaklyObservableAt_errataObsSuff`); furthermore, necessity of full rank at an isolated instant $t_0 > 0$ fails even for linear time-varying systems ($k = 2$), refuted by `Papers.arxiv_2408_12085.refute_cor6_necessity`, `Papers.arxiv_2408_12085.refute_lieObservabilityMatrix_necessity`, `Papers.arxiv_2408_12085.rank_linearObservabilityMatrix_errataObsLinear_at_one`, and `Papers.arxiv_2408_12085.isWeaklyObservable_errataObsLinear` (repaired all-order covector recursion and local/global weak observability sufficiency proved in `Papers.arxiv_2408_12085.IsSymmetricTemporalFamily.lieObsBlock_succ_eq_covectorObsStep`, `Papers.arxiv_2408_12085.isLocallyWeaklyObservableAt_of_rank_lieObservabilityMatrix`, `Papers.arxiv_2408_12085.isLocallyWeaklyObservableAt_of_rank_homoLieObservabilityMatrix`, `Papers.arxiv_2408_12085.isLocallyWeaklyObservableAt_of_rank_linearObservabilityMatrix`, and `Papers.arxiv_2408_12085.isWeaklyObservable_const_two_iff_rank`, with non-degenerate nonlinear witness `Papers.arxiv_2408_12085.isLocallyWeaklyObservableAt_obsWitness`; see [Formalization Notes](#formalization-notes) §4).

5. **Section V.A (`manuscript.tex:455`, `arXiv:2408.12085v1`) — Claimed weak controllability for $\mathbf{B}_1(t) = [5t, 2t, 3t, t]^\top$ and local weak controllability for $\mathbf{B}_2(t) = [t, t, t, t]^\top$**: for $\mathbf{B}_1(t)$, the hyperplane $x_0 + 2 x_1 - 3 x_2 = 0$ is forward-invariant, refuted by `Papers.arxiv_2408_12085.not_isWeaklyControllable_syntheticB1`, `Papers.arxiv_2408_12085.not_isLocallyWeaklyControllableAt_syntheticB1_of_orth`, and `Papers.arxiv_2408_12085.syntheticB1_invariant_eq_zero_of_zero`; for $\mathbf{B}_2(t)$, refuted at every $(\mathbf{x}_0, t_0)$ by `Papers.arxiv_2408_12085.not_isLocallyWeaklyControllableAt_syntheticB2`, `Papers.arxiv_2408_12085.not_isWeaklyControllable_syntheticB2`, `Papers.arxiv_2408_12085.syntheticB2_cross_diff_eq_zero`, and `Papers.arxiv_2408_12085.syntheticB2_diff01_eq_zero_of_zero` (see [Formalization Notes](#formalization-notes) §5).

6. **Section V.B (`manuscript.tex:489–490`, Fig. 3, `arXiv:2408.12085v1`) — Reported driver node sets $\mathcal{D}_1 = \{s_1, s_2, s_3\}$ on Ecological Network 1 and $\mathcal{D}_2 = \{s_3, s_7\}$ on Ecological Network 2**: refuted by `Papers.arxiv_2408_12085.not_isLocallyWeaklyControllableAt_ecoNet1B_paper`, `Papers.arxiv_2408_12085.not_isFullRankDriverSet_ecoNet1_paper`, `Papers.arxiv_2408_12085.rank_lieControllabilityMatrix_ecoNet1B_paper`, `Papers.arxiv_2408_12085.not_isLocallyWeaklyControllableAt_ecoNet2B_s3s7`, `Papers.arxiv_2408_12085.not_isFullRankDriverSet_ecoNet2_s3s7`, and `Papers.arxiv_2408_12085.rank_lieControllabilityMatrix_ecoNet2B_s3s7` (with repaired 3-node driver set $\mathcal{D}_1' = \{s_1, s_2, s_4\}$ verified in `Papers.arxiv_2408_12085.rank_lieControllabilityMatrix_ecoNet1B_lie`, `Papers.arxiv_2408_12085.isFullRankDriverSet_ecoNet1_lie`, `Papers.arxiv_2408_12085.minDriverNodeCount_ecoNet1_le_three`, and alternative 2-node sets $\{s_1, s_2\}$ and $\{s_6, s_7\}$ verified in `Papers.arxiv_2408_12085.rank_lieControllabilityMatrix_ecoNet2B_s1s2`, `Papers.arxiv_2408_12085.rank_lieControllabilityMatrix_ecoNet2B_s6s7`, `Papers.arxiv_2408_12085.isFullRankDriverSet_ecoNet2_s1s2`, `Papers.arxiv_2408_12085.isFullRankDriverSet_ecoNet2_s6s7`, `Papers.arxiv_2408_12085.minDriverNodeCount_ecoNet2_le_two`; see [Formalization Notes](#formalization-notes) §6).

Downstream results not formalized (depend on refuted claims): None — all sound definitions, repaired rank sufficiency criteria, exact time-invariant Kalman equivalences, greedy driver/sensor algorithms, and Section V numerical examples are formalized, while every non-holding claim is refuted via a public zero-`sorry` standard-Lean-axioms counterexample theorem.

---

## Scope & Module Structure

This formalization covers Sections II through V of `arXiv:2408.12085v1` across eight Lean 4 modules
exported by the root module `Papers/arxiv_2408_12085.lean`:

| Module | Paper Section(s) | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2408_12085/Preliminaries.lean` | Section II (II.A, II.B, II.C) | Uniform hypergraph adjacency tensors (`uniformAdjTensor`, non-degenerate 3-uniform witness `witnessUniformHypergraph`), edge-weighted temporal hypergraph families (`edgeWeightedTensor`, `IsSymmetricTensorFamily`, `IsSymmetricTemporalFamily`), rectangular mode-$p$ tensor-matrix multiplication (`rectModeMatrixProd`), tensor polynomial drift (`staticHypergraphDrift`, `temporalHypergraphDrift`, `temporalDriftJacobian`), and nonlinear trajectory definitions for local weak and global weak controllability and observability (`IsPiecewiseContinuousOn` via `TauCeti.Semigroups.IsPiecewiseContinuousOn`, `IsControlTrajectoryOn`, `IsLocallyWeaklyControllableAt`, `IsWeaklyControllable`, `IsOutputTrajectoryOn`, `AreOutputsIndistinguishableOn`, `IsLocallyWeaklyObservableAt`, `IsWeaklyObservable`). |
| `Papers/arxiv_2408_12085/Controllability.lean` | Section III (III.A, III.B) | State-space Lie brackets and time-varying drift brackets (`vecFieldJacobian`, `vecLieBracket`, `timeLieBracket`), both the paper's displayed controllability recursion (`paperDriftStep`, `paperCtrlCol`, `paperControllabilityMatrix`, `homoPaperControllabilityMatrix`) and the full time-varying Lie-bracket recursion (`lieDriftStep`, `lieCtrlCol`, `lieControllabilityMatrix`, `homoLieControllabilityMatrix`), linear ($k = 2$) specialization and Kalman rank equivalence (`linearControllabilityMatrix`, `rank_linearControllabilityMatrix_const_eq_iff_isControllable`), first-integral obstruction (`not_isLocallyWeaklyControllableAt_of_conserved_invariant`), counterexamples (`errataThreeA`, `errataThreeB`, `errataLinearA`, `errataLinearB`), and Algorithm 1 for driver node selection, MNDN, basis-matrix equivalence, positivity, and greedy termination (`driverControllabilityRank`, `driverControllabilityRank_image_eq_rank_driverBasisMatrix`, `driverDeltaRank`, `minDriverNodeCount`, `minDriverNodeCount_pos`, `greedyDriverSelection`, `isFullRankDriverSet_greedyDriverSelection`). |
| `Papers/arxiv_2408_12085/TimeLinearColumns.lean` | Section V | Closed-form controllability column evaluation API for time-linear multi-order temporal hypergraph families `timeLinearFamily A₂ A₃` under both time-linear inputs `t • B₀` and constant driver-node inputs `B₀` (`paperCtrlCol_timeLinear_*`, `lieCtrlCol_timeLinear_*`, `paperCtrlCol_constCtrl_*`, `lieCtrlCol_constCtrl_*`). |
| `Papers/arxiv_2408_12085/ControllabilityCriteria.lean` | Section III (III.A, III.B) | Repaired Corollary 3 continuous-time and local/global weak controllability sufficiency for linear time-varying systems (`linearCtrlBlock_eq_neg_one_pow_smul_silvermanMeadows`, `isContinuousControllableOn_of_rank_linearControllabilityMatrix`, `isLocallyWeaklyControllableAt_of_rank_linearControllabilityMatrix`, `isWeaklyControllable_of_rank_linearControllabilityMatrix`), exact time-invariant equivalence (`isWeaklyControllable_const_two_iff_rank`), non-degenerate ramp witness (`rampLinearA`, `rampLinearB`, `isWeaklyControllable_rampLinear`), higher-order unilateral drift obstruction (`errataDriftA`, `errataDriftB`, `errataDrift_coord1_monotone`), and formal refutations (`refute_prop1_paperControllabilityMatrix_sufficiency`, `refute_cor2_homoPaperControllabilityMatrix_sufficiency`, `refute_prop1_cor3_necessity`, `refute_lieControllabilityMatrix_sufficiency_for_def3`, `refute_lieControllabilityMatrix_necessity`, `refute_cor3_linearControllabilityMatrix_necessity`). |
| `Papers/arxiv_2408_12085/Observability.lean` | Section IV | Scalar and covector Lie derivatives and differential commutation (`scalarLieDeriv`, `covectorLieDeriv`, `covectorLieDeriv_fderiv_eq_fderiv_scalarLieDeriv`), extended time-varying Lie derivatives and chain rules (`extScalarLieDeriv`, `extVecLieDeriv`, `hasDerivAt_comp_extScalarLieDeriv`, `hasDerivAt_comp_extVecLieDeriv`), both the paper's literal displayed block recurrence (`paperObsBlock`, `paperObservabilityMatrix`) and the covector Lie-derivative observability matrix (`obsOutputLieDeriv`, `covectorObsStep`, `lieObsBlock`, `lieObservabilityMatrix`, `homoLieObservabilityMatrix`, `linearObservabilityMatrix`), output jet map (`obsOutputJet`, `fderiv_obsOutputJet_apply`), 2-node 2-uniform counterexample (`errataObsA`, `errataObsL`), and sensor node selection / MNSN (`sensorObservabilityRank`, `sensorDeltaRank`, `minSensorNodeCount`). |
| `Papers/arxiv_2408_12085/ObservabilityCriteria.lean` | Section IV | Joint $C^\infty$ smoothness and all-order trajectory jet equality (`contDiff_obsOutputLieDeriv`, `IsOutputTrajectoryOn.hasDerivAt_obsOutputLieDeriv`, `AreOutputsIndistinguishableOn.obsOutputJet_eq`), all-order covector Lie-derivative recursion (`IsSymmetricTemporalFamily.lieObsBlock_succ_eq_covectorObsStep`), repaired Proposition 4, Corollary 5, and Corollary 6 local/global weak observability rank sufficiency criteria (`isLocallyWeaklyObservableAt_of_rank_lieObservabilityMatrix`, `isLocallyWeaklyObservableAt_of_rank_homoLieObservabilityMatrix`, `isLocallyWeaklyObservableAt_of_rank_linearObservabilityMatrix`), exact time-invariant equivalence (`isWeaklyObservable_const_two_iff_rank`), homogeneous literal observability block (`homoPaperObservabilityMatrix`), sufficiency and necessity refutations (`errataObsLinearA`, `errataObsLinearL`, `errataObsSuffA`, `errataObsSuffL`, `refute_prop4_cor5_paperObservabilityMatrix_necessity`, `refute_cor6_necessity`, `refute_lieObservabilityMatrix_necessity`, `refute_prop4_paperObservabilityMatrix_sufficiency`, `refute_cor5_homoPaperObservabilityMatrix_sufficiency`), non-degenerate nonlinear observability witness (`obsWitnessA`, `obsWitnessL`, `isLocallyWeaklyObservableAt_obsWitness`), and greedy sensor node selection termination (`greedySensorSelection`, `isFullRankSensorSet_greedySensorSelection`). |
| `Papers/arxiv_2408_12085/SyntheticExample.lean` | Section V (V.A) | Integer-adjugate rank certification and quadratic invariant/integrating-factor obstruction helpers (`le_rank_of_int_submatrix_mul`, `rank_eq_of_int_submatrix_mul`, `quadInvariant_conserved_of_orth`, `eq_zero_of_hasDerivAt_mul_self_off_finset`), Section V.A 4-node 3-uniform synthetic temporal hypergraph (`syntheticA`, `syntheticB1`, `syntheticB2`) with generic ranks $4$ and $3$, forward-invariant hyperplane $x_0 + 2 x_1 - 3 x_2 = 0$ and formal refutation for $\mathbf{B}_1(t)$ (`not_isWeaklyControllable_syntheticB1`), annihilating covector `syntheticB2Covector`, trajectory difference ODEs (`hasDerivAt_syntheticB2_diff01`, `hasDerivAt_syntheticB2_diff12`), and formal refutation for $\mathbf{B}_2(t)$ (`not_isLocallyWeaklyControllableAt_syntheticB2`, `not_isWeaklyControllable_syntheticB2`). |
| `Papers/arxiv_2408_12085/Examples.lean` | Section V (V.B) | Section V.B(a) 7-node Higher-Order Ecological Network 1 (`ecoNet1A`, `ecoNet1B_paper`, `ecoNet1B_lie`) with paper rank $7$, conserved invariant $x_4^2 - x_7^2$ (1-based species coordinates, `(x 3)^2 - (x 6)^2` on `Fin 7`; `ecoNet1Invariant_conserved`), failure of local weak controllability and `IsFullRankDriverSet` (`not_isLocallyWeaklyControllableAt_ecoNet1B_paper`, `not_isFullRankDriverSet_ecoNet1_paper`), exact Lie-bracket rank $6 < 7$ (`rank_lieControllabilityMatrix_ecoNet1B_paper`), and repaired 3-node driver set $\{s_1, s_2, s_4\}$ achieving full Lie-bracket rank $7$ (`rank_lieControllabilityMatrix_ecoNet1B_lie`, `isFullRankDriverSet_ecoNet1_lie`, `minDriverNodeCount_ecoNet1_le_three`); Section V.B(b) 7-node Higher-Order Ecological Network 2 (`ecoNet2A`, `ecoNet2B_s1s2`, `ecoNet2B_s6s7`, `ecoNet2B_s3s7`) with full Lie-bracket rank $7$ and `IsFullRankDriverSet` for $\{s_1, s_2\}$ and $\{s_6, s_7\}$ (`isFullRankDriverSet_ecoNet2_s1s2`, `isFullRankDriverSet_ecoNet2_s6s7`, `minDriverNodeCount_ecoNet2_le_two`), paper rank $7$ for $\{s_3, s_7\}$ (`rank_paperControllabilityMatrix_ecoNet2B_s3s7`), conserved invariant $x_1^2 - x_5^2 + x_6^2$ (1-based species coordinates, `(x 0)^2 - (x 4)^2 + (x 5)^2` on `Fin 7`; `ecoNet2Invariant_conserved`), failure of local weak controllability and `IsFullRankDriverSet` (`not_isLocallyWeaklyControllableAt_ecoNet2B_s3s7`, `not_isFullRankDriverSet_ecoNet2_s3s7`), and exact Lie-bracket rank $6 < 7$ (`rank_lieControllabilityMatrix_ecoNet2B_s3s7`). |

---

## Section-to-Declaration Correspondence

### Section II — Preliminaries (`Preliminaries.lean`)

- **Definition 1 (`manuscript.tex`, lines 117–130, eq. (1))**:
  - `uniformAdjTensor`, `uniformAdjTensor_apply_ite`, `IsUniform.uniformAdjTensor_apply`
  - `isSymmetric_uniformAdjTensor`, `isNonneg_uniformAdjTensor`
  - `vecContract_uniformAdjTensor_apply`, `vecContract_uniformAdjTensor_one`
  - `degreeSum_uniformAdjTensor`, `degreeSum_uniformAdjTensor_cons`,
    `degreeSum_uniformAdjTensor_sub_one`
  - `witnessUniformHypergraph`, `witnessUniformHypergraph_isUniform`,
    `witnessUniformHypergraph_degree_zero`, `witnessUniformHypergraph_adjTensor_isSymmetric`,
    `witnessUniformHypergraph_degreeSum_zero`
- **Temporal hypergraphs and weighted hyperedges (`manuscript.tex`, lines 133–134, 446–486)**:
  - `edgeWeightedTensor`, `isSymmetric_edgeWeightedTensor`, `edgeWeightedTensor_smul`,
    `edgeWeightedTensor_eq_uniformAdjTensor`
  - `IsSymmetricTensorFamily`, `IsSymmetricTemporalFamily`
- **Mode-$p$ tensor-matrix multiplication and Definition 2 (`manuscript.tex`, lines 137–157,
  eqs. (2)–(3))**:
  - `rectModeMatrixProd`, `rectModeMatrixProd_eq_modeMatrixProd`, `rectModeMatrixProd_col`
  - `firstModesVecContract`, `IsSymmetric.firstModesVecContract_eq_vecContract`
  - `staticHypergraphDrift`, `temporalHypergraphDrift`, `temporalDriftJacobian`
  - `IsSymmetricTemporalFamily.hasFDerivAt_temporalHypergraphDrift`,
    `IsSymmetricTemporalFamily.fderiv_temporalHypergraphDrift_apply`
  - `IsStaticHypergraphTrajectory`, `IsTemporalHypergraphTrajectory`
- **Definitions 3 and 4 (`manuscript.tex`, lines 160–179, 349–355, eqs. (4), (8))**:
  - `temporalControlRHS`, `IsPiecewiseContinuousOn` (backed by
    `TauCeti.Semigroups.IsPiecewiseContinuousOn`), `IsControlTrajectoryOn`,
    `IsSmoothControlTrajectoryOn`, `IsLocallyWeaklyControllableAt`, `IsWeaklyControllable`
  - `temporalOutput`, `IsOutputTrajectoryOn`, `AreOutputsIndistinguishableOn`,
    `IsLocallyWeaklyObservableAt`, `IsWeaklyObservable`

### Section III — Controllability of Temporal Hypergraphs (`Controllability.lean`, `TimeLinearColumns.lean`, `ControllabilityCriteria.lean`)

- **Definition 5 (`manuscript.tex`, lines 183–189, eq. (5))**:
  - `vecFieldJacobian`, `vecFieldJacobian_mulVec`,
    `IsSymmetricTemporalFamily.vecFieldJacobian_temporalHypergraphDrift`
  - `vecLieBracket`, `vecLieBracket_eq_fderiv`, `vecLieBracket_eq_jacobian_sub`,
    `vecLieBracket_const_right`
  - `timeLieBracket`, `IsSymmetricTemporalFamily.timeLieBracket_temporalHypergraphDrift`,
    `IsSymmetricTemporalFamily.timeLieBracket_const_state`
- **Proposition 1 (lines 202–215, eq. (6)), Corollary 2
  (lines 260–267), and Corollary 3 (lines 274–287)**:
  - `CtrlColIdx`, `card_ctrlColIdx`, `paperDriftStep`, `lieDriftStep`, `inputBracketStep`,
    `paperCtrlCol`, `lieCtrlCol`, `paperCtrlBlock`, `lieCtrlBlock`, `paperControllabilityMatrix`,
    `lieControllabilityMatrix`
  - `homoPaperControllabilityMatrix`, `homoLieControllabilityMatrix`,
    `paperControllabilityMatrix_eq_homoPaperControllabilityMatrix`,
    `lieControllabilityMatrix_eq_homoLieControllabilityMatrix`
  - `linearCtrlBlock`, `linearControllabilityMatrix`,
    `lieControllabilityMatrix_two_eq_paperControllabilityMatrix_two`,
    `rank_paperControllabilityMatrix_two`, `rank_lieControllabilityMatrix_two`,
    `rank_linearControllabilityMatrix_const_eq_controllabilityRank`,
    `rank_linearControllabilityMatrix_const_eq_iff_isControllable`
  - `linearCtrlBlock_eq_neg_one_pow_smul_silvermanMeadows`,
    `isContinuousControllableOn_of_rank_linearControllabilityMatrix`,
    `isLocallyWeaklyControllableAt_of_rank_linearControllabilityMatrix`,
    `isWeaklyControllable_of_rank_linearControllabilityMatrix`,
    `isWeaklyControllable_const_two_iff_rank`, `rampLinearA`, `rampLinearB`,
    `isWeaklyControllable_rampLinear`
- **First-integral obstruction, unilateral drift obstruction, and formal refutations**:
  - `rank_lt_of_vecMul_eq_zero`, `conserved_of_isControlTrajectoryOn`,
    `not_isLocallyWeaklyControllableAt_of_conserved_invariant`
  - `errataThreeA`, `errataThreeB`, `errataThree_quadratic_invariant_conserved`,
    `not_isLocallyWeaklyControllableAt_errataThree`,
    `rank_lieControllabilityMatrix_errataThree_le_two`,
    `rank_paperControllabilityMatrix_errataThree_eq_three`
  - `errataLinearA`, `errataLinearB`, `rank_paperControllabilityMatrix_errataLinear_at_one`,
    `isWeaklyControllable_errataLinear`
  - `errataDriftA`, `errataDriftB`, `errataDrift_coord1_monotone`,
    `not_isLocallyWeaklyControllableAt_errataDrift`,
    `rank_lieControllabilityMatrix_errataDrift_eq_two`,
    `rank_homoLieControllabilityMatrix_errataDrift_eq_two`
  - `refute_prop1_paperControllabilityMatrix_sufficiency`,
    `refute_cor2_homoPaperControllabilityMatrix_sufficiency`, `refute_prop1_cor3_necessity`,
    `refute_lieControllabilityMatrix_sufficiency_for_def3`,
    `refute_lieControllabilityMatrix_necessity`,
    `refute_cor3_linearControllabilityMatrix_necessity`
- **Algorithm 1 (`manuscript.tex`, lines 324–344, eq. (7)) and MNDN**:
  - `driverFullMatrix`, `driverBasisMatrix`, `driverControllabilityRank`,
    `rank_lieControllabilityMatrix_eq_of_const_col_set`,
    `driverControllabilityRank_image_eq_rank_driverBasisMatrix`,
    `isFullRankDriverSet_image_iff_rank_driverBasisMatrix`, `driverDeltaRank`,
    `IsFullRankDriverSet`, `isFullRankDriverSet_univ`, `minDriverNodeCount`,
    `minDriverNodeCount_pos`, `greedyDriverNextNode`, `greedyDriverSelection`,
    `isFullRankDriverSet_greedyDriverSelection`

### Section IV — Observability of Temporal Hypergraphs (`Observability.lean`, `ObservabilityCriteria.lean`)

- **Definition 6 (`manuscript.tex`, lines 356–366, eq. (9)) and extended Lie
  derivatives (lines 388–392)**:
  - `scalarLieDeriv`, `scalarLieDeriv_eq_fderiv`, `scalarLieDeriv_eq_dotProduct`,
    `covectorLieDeriv`, `covectorLieDeriv_fderiv_eq_fderiv_scalarLieDeriv`
  - `extScalarLieDeriv`, `extVecLieDeriv`, `extVecLieDeriv_eq_deriv_add_fderiv`,
    `hasDerivAt_comp_extScalarLieDeriv`, `hasDerivAt_comp_extVecLieDeriv`
- **Proposition 4 (lines 371–406, eq. (10)), Corollary 5
  (lines 411–418), and Corollary 6 (lines 423–429)**:
  - `stateJacobianMatrix`, `paperObsStep`, `paperObsBlock`, `paperObservabilityMatrix`,
    `paperObsBlock_one`, `paperObsBlock_const_succ`, `homoPaperObsStep`, `homoPaperObsBlock`,
    `homoPaperObservabilityMatrix`, `paperObservabilityMatrix_eq_homoPaperObservabilityMatrix`
  - `obsOutputLieDeriv`, `covectorObsStep`, `lieObsBlock`, `lieObservabilityMatrix`,
    `IsSymmetricTemporalFamily.lieObsBlock_one_eq_covectorObsStep`,
    `IsSymmetricTemporalFamily.lieObsBlock_succ_eq_covectorObsStep`
  - `homoObsOutputLieDeriv`, `homoLieObsBlock`, `homoLieObservabilityMatrix`,
    `lieObservabilityMatrix_eq_homoLieObservabilityMatrix`
  - `linearObsBlock`, `linearObservabilityMatrix`,
    `lieObservabilityMatrix_two_eq_linearObservabilityMatrix`,
    `linearObsBlock_const`, `linearObservabilityMatrix_const_eq_observabilityMatrix`,
    `linearObservabilityMatrix_const_rank_eq_iff_isObservable`
  - `obsOutputJet`, `fderiv_obsOutputJet_apply`,
    `isLocallyWeaklyObservableAt_of_rank_lieObservabilityMatrix`,
    `isWeaklyObservable_of_rank_lieObservabilityMatrix`,
    `isLocallyWeaklyObservableAt_of_rank_homoLieObservabilityMatrix`,
    `isWeaklyObservable_of_rank_homoLieObservabilityMatrix`,
    `isLocallyWeaklyObservableAt_of_rank_linearObservabilityMatrix`,
    `isWeaklyObservable_of_rank_linearObservabilityMatrix`,
    `isWeaklyObservable_const_two_iff_rank`, `obsWitnessA`, `obsWitnessL`,
    `isLocallyWeaklyObservableAt_obsWitness`
  - `errataObsA`, `errataObsL`, `isWeaklyObservable_errataObs`,
    `lieObservabilityMatrix_errataObs_rank`, `paperObservabilityMatrix_errataObs_rank`,
    `errataObsLinearA`, `errataObsLinearL`, `isWeaklyObservable_errataObsLinear`,
    `errataObsSuffA`, `errataObsSuffL`, `rank_paperObservabilityMatrix_errataObsSuff_eq_two`,
    `rank_homoPaperObservabilityMatrix_errataObsSuff_eq_two`,
    `not_isLocallyWeaklyObservableAt_errataObsSuff`,
    `refute_prop4_cor5_paperObservabilityMatrix_necessity`,
    `refute_prop4_paperObservabilityMatrix_sufficiency`,
    `refute_cor5_homoPaperObservabilityMatrix_sufficiency`,
    `refute_cor6_necessity`, `refute_lieObservabilityMatrix_necessity`
- **Sensor nodes and MNSN (`manuscript.tex`, lines 432–434)**:
  - `sensorFullMatrix`, `sensorObservabilityRank`, `sensorDeltaRank`, `IsFullRankSensorSet`,
    `minSensorNodeCount`, `sensorObservabilityRank_univ`, `minSensorNodeCount_le_n`,
    `greedySensorNextNode`, `greedySensorStep`, `greedySensorSelection`,
    `isFullRankSensorSet_greedySensorSelection`

### Section V — Numerical Examples (`SyntheticExample.lean`, `Examples.lean`)

- **Section V.A — Uniform Temporal Hypergraphs (`manuscript.tex`, lines 445–456, Fig. 2)**:
  - `syntheticEdges`, `syntheticBaseTensor`, `syntheticA`, `syntheticB1`, `syntheticB2`,
    `syntheticSampleX`
  - `rank_paperControllabilityMatrix_syntheticB1`, `rank_lieControllabilityMatrix_syntheticB1`,
    `syntheticB1Covector`, `hasDerivAt_syntheticB1_invariant`,
    `syntheticB1_invariant_eq_zero_of_zero`,
    `not_isLocallyWeaklyControllableAt_syntheticB1_of_orth`,
    `not_isWeaklyControllable_syntheticB1`
  - `syntheticB2Covector`, `syntheticB2Covector_vecMul_paperControllabilityMatrix_eq_zero`,
    `syntheticB2Covector_vecMul_lieControllabilityMatrix_eq_zero`,
    `rank_paperControllabilityMatrix_syntheticB2`, `rank_lieControllabilityMatrix_syntheticB2`
  - `hasDerivAt_syntheticB2_diff01`, `hasDerivAt_syntheticB2_diff12`,
    `syntheticB2_trajectory_cross_diff_deriv`, `syntheticB2_cross_diff_eq_zero`,
    `syntheticB2_diff01_eq_zero_of_zero`, `not_isLocallyWeaklyControllableAt_syntheticB2`,
    `not_isWeaklyControllable_syntheticB2`
- **Section V.B(a) — Higher-Order Ecological Network 1 (`manuscript.tex`, lines 485–489,
  Fig. 3(a))**:
  - `ecoNet1Edges2`, `ecoNet1Edges3`, `ecoNet1A₂`, `ecoNet1A₃`, `ecoNet1A`, `ecoNet1B_paper`,
    `ecoNet1B_lie`, `ecoSampleX`
  - `rank_paperControllabilityMatrix_ecoNet1B_paper`, `ecoNet1Invariant`, `ecoNet1Covector`,
    `hasDerivAt_ecoNet1Invariant_zero`, `ecoNet1Invariant_conserved`,
    `not_isLocallyWeaklyControllableAt_ecoNet1B_paper`, `not_isWeaklyControllable_ecoNet1B_paper`,
    `not_isFullRankDriverSet_ecoNet1_paper`,
    `ecoNet1Covector_vecMul_lieControllabilityMatrix_eq_zero`,
    `rank_lieControllabilityMatrix_ecoNet1B_paper`,
    `rank_lieControllabilityMatrix_ecoNet1B_lie`, `rank_paperControllabilityMatrix_ecoNet1B_lie`,
    `isFullRankDriverSet_ecoNet1_lie`, `minDriverNodeCount_ecoNet1_le_three`
- **Section V.B(b) — Higher-Order Ecological Network 2 (`manuscript.tex`, lines 485–490,
  Fig. 3(b))**:
  - `ecoNet2Edges2`, `ecoNet2Edges3`, `ecoNet2A₂`, `ecoNet2A₃`, `ecoNet2A`, `ecoNet2B_s1s2`,
    `ecoNet2B_s6s7`, `ecoNet2B_s3s7`
  - `rank_lieControllabilityMatrix_ecoNet2B_s1s2`, `rank_paperControllabilityMatrix_ecoNet2B_s1s2`,
    `rank_lieControllabilityMatrix_ecoNet2B_s6s7`, `rank_paperControllabilityMatrix_ecoNet2B_s6s7`,
    `isFullRankDriverSet_ecoNet2_s1s2`, `isFullRankDriverSet_ecoNet2_s6s7`,
    `minDriverNodeCount_ecoNet2_le_two`
  - `rank_paperControllabilityMatrix_ecoNet2B_s3s7`, `ecoNet2Invariant`, `ecoNet2Covector`,
    `hasDerivAt_ecoNet2Invariant_zero`, `ecoNet2Invariant_conserved`,
    `not_isLocallyWeaklyControllableAt_ecoNet2B_s3s7`, `not_isWeaklyControllable_ecoNet2B_s3s7`,
    `not_isFullRankDriverSet_ecoNet2_s3s7`,
    `ecoNet2Covector_vecMul_lieControllabilityMatrix_eq_zero`,
    `rank_lieControllabilityMatrix_ecoNet2B_s3s7`

---

## Formalization Notes

During formalization of `arXiv:2408.12085v1` (`manuscript.tex`),
the following mathematical divergences between the compiled source text and the standing hypotheses
were resolved and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s:

### 1. Section III, Proposition 1 (`manuscript.tex:202–215`) and Corollary 2 (`manuscript.tex:260–267`) — Omitted State-Derivative Term in the Drift-Bracket Recursion

- **Compiled source location (`arXiv:2408.12085v1`)**: `manuscript.tex:202–215` (Section III.A,
  Proposition 1, displayed recursion on `manuscript.tex:211–213` and proof on
  `manuscript.tex:217–252`) and `manuscript.tex:260–267` (Section III.A, Corollary 2,
  displayed recursion on `manuscript.tex:263–265`).
- **Mathematical analysis**:
  In the proof of Proposition 1 (`manuscript.tex:219–235`), the columns of the recursive
  block $\mathbf{M}_i(\mathbf{x}, t)$ are defined via the time-dependent drift bracket
  $\langle \mathbf{m}_{i-1}^{(p)}, \mathbf{f} \rangle_{\mathbf{x}} =
  [\mathbf{m}_{i-1}^{(p)}, \mathbf{f}]_{\mathbf{x}} - \frac{\partial}{\partial t}\mathbf{m}_{i-1}^{(p)}(\mathbf{x}, t)$
  from Definition 5 (eq. (5), `manuscript.tex:186`), where
  $\mathbf{f}(\mathbf{x}, t) = \sum_{j=2}^k \mathscr{A}_j(t)\mathbf{x}^{j-1}$. By Definition 5,
  $$[\mathbf{m}_{i-1}^{(p)}, \mathbf{f}]_{\mathbf{x}}
  = \nabla \mathbf{f}(\mathbf{x}, t)\mathbf{m}_{i-1}^{(p)}(\mathbf{x}, t)
  - \nabla \mathbf{m}_{i-1}^{(p)}(\mathbf{x}, t)\mathbf{f}(\mathbf{x}, t).$$
  For $i = 1$, $\mathbf{m}_0^{(p)}(\mathbf{x}, t) = \mathbf{b}_p(t)$ is independent of
  $\mathbf{x}$, so $\nabla \mathbf{m}_0^{(p)}(\mathbf{x}, t) = \mathbf{0}$ and line 233 holds. For
  $i \ge 2$ and hypergraph order $k \ge 3$, however, $\mathbf{m}_{i-1}^{(p)}(\mathbf{x}, t)$
  depends on $\mathbf{x}$ (already $\mathbf{m}_1^{(p)}(\mathbf{x}, t)$ has degree $k - 2 \ge 1$ in
  $\mathbf{x}$), so $\nabla \mathbf{m}_{i-1}^{(p)}(\mathbf{x}, t)\mathbf{f}(\mathbf{x}, t)$ does
  not vanish in general. The displayed recursion on `manuscript.tex:211–213` (and
  `manuscript.tex:263–265` of Corollary 2) omits $-\nabla \mathbf{m}_{i-1}^{(p)}(\mathbf{x}, t)\mathbf{f}(\mathbf{x}, t)$. (For $k = 2$ in Corollary 3, $\mathbf{m}_i^{(p)}$ remains independent of $\mathbf{x}$ for all $i$, so the two recursions coincide.)
- **Lean counterexample & formal refutations (`Controllability.lean`, `ControllabilityCriteria.lean`)**:
  On the 3-node, 1-edge 3-uniform hypergraph $e = \{0, 1, 2\}$ (`errataThreeA`) with single
  control input at node $0$ (`errataThreeB`, $\mathbf{B} = [1, 0, 0]^\top$), every controlled
  trajectory satisfies $\dot{x}_1 = 2 x_0 x_2$ and $\dot{x}_2 = 2 x_0 x_1$, so
  $I(\mathbf{x}) = x_1^2 - x_2^2$ is conserved (`errataThree_quadratic_invariant_conserved`),
  local weak controllability fails (`not_isLocallyWeaklyControllableAt_errataThree`), the full
  Lie-bracket controllability matrix `lieControllabilityMatrix` is annihilated on the left by
  $[0, x_1, -x_2]^\top$ (`vecMul_lieControllabilityMatrix_errataThree_eq_zero`) and has rank at
  most $2 < 3$ everywhere (`rank_lieControllabilityMatrix_errataThree_le_two`), whereas
  `paperControllabilityMatrix` has rank $3$ at $\mathbf{x}_0 = [1, 1, 2]^\top$
  (`rank_paperControllabilityMatrix_errataThree_eq_three`), yielding
  `Papers.arxiv_2408_12085.refute_prop1_paperControllabilityMatrix_sufficiency` and
  `Papers.arxiv_2408_12085.refute_cor2_homoPaperControllabilityMatrix_sufficiency`.
- **Repaired formulation**: Both `paperDriftStep` / `paperControllabilityMatrix` and the full
  time-varying Lie-bracket recursion `lieDriftStep` / `lieControllabilityMatrix` are formalized,
  with exact agreement at $k = 2$ (`lieControllabilityMatrix_two_eq_paperControllabilityMatrix_two`)
  and step $i = 1$ (`lieCtrlCol_one_eq_paperCtrlCol_one`), plus the first-integral rank obstruction
  (`rank_lt_of_vecMul_eq_zero`).

### 2. Section III, Proposition 1 (`manuscript.tex:202–215`) and Corollary 3 (`manuscript.tex:274–287`) — Isolated Rank Drop at $t_0$ vs. Weak Controllability

- **Compiled source location (`arXiv:2408.12085v1`)**: `manuscript.tex:202–215` (Section III.A,
  Proposition 1) and `manuscript.tex:274–287` (Section III.A, Corollary 3).
- **Mathematical analysis**:
  Proposition 1 and Corollary 3 state an `"if and only if"` rank condition at $(\mathbf{x}, t)$.
  For smooth linear time-varying systems (`k = 2`), full rank of the $n$-step controllability
  matrix at an instant $t_0$ is sufficient for local weak controllability (and full controllability on
  every $[t_0, t_1]$ with $t_1 > t_0$), and full rank on an open set of times is necessary, but at
  an isolated instant $t_0$ where derivatives of $\mathbf{B}(t)$ up to order $n - 1$ vanish, the
  $n$-step controllability matrix at $t_0$ can drop rank while the system remains globally weakly
  controllable from every initial time $t_0$.
- **Lean counterexample & formal refutations (`Controllability.lean`, `ControllabilityCriteria.lean`)**:
  On the 2-node empty graph $\mathscr{A}_2(t) = 0$ (`errataLinearA`) with
  $\mathbf{B}(t) = (t - 1)^2 \mathbf{I}_2$ (`errataLinearB`), both $\mathbf{B}(1) = \mathbf{0}$
  and $\dot{\mathbf{B}}(1) = \mathbf{0}$, so `linearControllabilityMatrix`,
  `paperControllabilityMatrix`, and `lieControllabilityMatrix` vanish and have rank $0 < 2$ at
  $t_0 = 1$ (`linearControllabilityMatrix_errataLinear_at_one`,
  `paperControllabilityMatrix_errataLinear_at_one`,
  `rank_paperControllabilityMatrix_errataLinear_at_one`), while
  $\int_{t_0}^{t_0 + 1} (t - 1)^2\,dt > 0$ makes the system globally weakly controllable
  (`isWeaklyControllable_errataLinear`), yielding
  `Papers.arxiv_2408_12085.refute_prop1_cor3_necessity`,
  `Papers.arxiv_2408_12085.refute_lieControllabilityMatrix_necessity`, and
  `Papers.arxiv_2408_12085.refute_cor3_linearControllabilityMatrix_necessity`.
- **Repaired formulation (`Controllability.lean`, `ControllabilityCriteria.lean`)**: Proves the
  sign-alternating bridge $M_i(t) = (-1)^i K_i(t)$
  (`linearCtrlBlock_eq_neg_one_pow_smul_silvermanMeadows`) to `Matrix.silvermanMeadows`,
  continuous-time LTV controllability on $[t_0, t_1]$
  (`isContinuousControllableOn_of_rank_linearControllabilityMatrix`), local and global weak
  controllability sufficiency for $k = 2$
  (`isLocallyWeaklyControllableAt_of_rank_linearControllabilityMatrix`,
  `isWeaklyControllable_of_rank_linearControllabilityMatrix`), non-degenerate single-input ramp
  witness (`isWeaklyControllable_rampLinear`), and exact time-invariant Kalman equivalence
  (`rank_linearControllabilityMatrix_const_eq_controllabilityRank`,
  `rank_linearControllabilityMatrix_const_eq_iff_isControllable`,
  `isWeaklyControllable_const_two_iff_rank`).

### 3. Section III, Proposition 1 (`manuscript.tex:202–215`) and Corollary 2 (`manuscript.tex:260–267`) vs. Definition 3 (`manuscript.tex:163–165`) — Higher-Order Unilateral Drift Obstruction

- **Compiled source location (`arXiv:2408.12085v1`)**: `manuscript.tex:163–165` (Section II.C,
  Definition 3), `manuscript.tex:202–215` (Proposition 1), and `manuscript.tex:260–267` (Corollary 2).
- **Mathematical analysis**:
  For general nonlinear control-affine systems with drift ($k \ge 3$), full rank of the Lie-bracket
  distribution (`lieControllabilityMatrix` / `homoLieControllabilityMatrix`) implies local
  accessibility (nonempty interior of the reachable set), not local weak controllability in the sense
  of Definition 3 (reachability of a full neighborhood of $\mathbf{x}_0$ in forward time $t_1 > t_0$),
  because higher-degree polynomial drift terms can be sign-definite.
- **Lean counterexample & formal refutation (`ControllabilityCriteria.lean`)**:
  On `errataDriftA` ($n = 2$, $k = 3$) with $\dot{x}_0 = 2 x_0 x_1 + u$, $\dot{x}_1 = x_0^2$
  (`errataDriftB`), $\dot{x}_1 = x_0^2 \ge 0$ forces $x_1(t_0) \le x_1(t_1)$
  (`errataDrift_coord1_monotone`) and refutes local weak controllability everywhere
  (`not_isLocallyWeaklyControllableAt_errataDrift`), even though `lieControllabilityMatrix` and
  `homoLieControllabilityMatrix` have full rank $2$ at $([1, 0]^\top, 1)$
  (`rank_lieControllabilityMatrix_errataDrift_eq_two`,
  `rank_homoLieControllabilityMatrix_errataDrift_eq_two`), yielding
  `Papers.arxiv_2408_12085.refute_lieControllabilityMatrix_sufficiency_for_def3`.

### 4. Section IV, Proposition 4 (`manuscript.tex:378`), Corollary 5 (`manuscript.tex:415`), and Corollary 6 (`manuscript.tex:423–429`) — Omitted Covector Product-Rule Term and Isolated-Time Rank Necessity

- **Compiled source location (`arXiv:2408.12085v1`)**: `manuscript.tex:371–406` (Proposition 4,
  displayed recurrence on `manuscript.tex:378` vs. proof on `manuscript.tex:395–397`),
  `manuscript.tex:411–418` (Corollary 5, displayed recurrence on
  `manuscript.tex:415`), and `manuscript.tex:423–429` (Corollary 6).
- **Mathematical analysis**:
  In the proof of Proposition 4 (`manuscript.tex:384–397`), $\mathbf{N}_i(\mathbf{x}, t) =
  D_{\mathbf{x}}\tilde{\mathcal{L}}_{\mathbf{f}}^i(\mathbf{L}(t)\mathbf{x})$. By
  $D_{\mathbf{x}}(\mathcal{L}_{\mathbf{f}} h) = \mathcal{L}_{\mathbf{f}}(D_{\mathbf{x}} h)$
  (`manuscript.tex:363`), the exact all-order covector recurrence is
  $$\mathbf{N}_i(\mathbf{x}, t) =
  \frac{\partial \mathbf{N}_{i-1}(\mathbf{x}, t)}{\partial \mathbf{x}}\mathbf{f}(\mathbf{x}, t)
  + \sum_{j=2}^k (j - 1)\mathbf{N}_{i-1}(\mathbf{x}, t)\mathscr{A}_j(t)\mathbf{x}^{j-2}
  + \frac{\partial \mathbf{N}_{i-1}(\mathbf{x}, t)}{\partial t}.$$
  The displayed recurrence on `manuscript.tex:378` and `manuscript.tex:415` omits
  $\sum_{j=2}^k (j - 1)\mathbf{N}_{i-1}(\mathbf{x}, t)\mathscr{A}_j(t)\mathbf{x}^{j-2}$ (which is
  restored for $k = 2$ in Corollary 6 on `manuscript.tex:426`). Thus the literal displayed
  recurrence collapses to $\mathbf{N}_1 = d\mathbf{L}/dt$ (`paperObsBlock_one`) and $\mathbf{N}_i = \mathbf{0}$ for $i \ge 1$ when $\mathbf{L}$ is constant (`paperObsBlock_const_succ`), failing both necessity and sufficiency; moreover, isolated-time rank necessity fails even for $k = 2$.
- **Lean counterexamples & formal refutations (`Observability.lean`, `ObservabilityCriteria.lean`)**:
  1. *Necessity of the literal displayed recurrence*: on the 2-node, 1-edge 2-uniform graph
     `errataObsA` with constant sensor $\mathbf{L} = [1, 0]$ (`errataObsL`), the system is globally
     weakly observable (`isWeaklyObservable_errataObs`) and `lieObservabilityMatrix` has rank $2$
     (`lieObservabilityMatrix_errataObs_rank`), whereas `paperObservabilityMatrix` has rank $1 < 2$
     (`paperObservabilityMatrix_errataObs_rank`), yielding
     `Papers.arxiv_2408_12085.refute_prop4_cor5_paperObservabilityMatrix_necessity`.
  2. *Sufficiency of the literal displayed recurrence*: on the 2-node symmetric 2-uniform temporal
     graph $\mathscr{A}_2(t) = \bigl[\begin{smallmatrix} t & -1 \\ -1 & 0 \end{smallmatrix}\bigr]$
     (`errataObsSuffA`) with $\mathbf{L}(t) = [1, t]$ (`errataObsSuffL`), both
     `paperObservabilityMatrix` and `homoPaperObservabilityMatrix` have full rank $2$ everywhere
     (`rank_paperObservabilityMatrix_errataObsSuff_eq_two`,
     `rank_homoPaperObservabilityMatrix_errataObsSuff_eq_two`), yet the nonzero trajectory
     $\mathbf{x}(t) = (-t\varepsilon e^{(t^2 - t_0^2)/2}, \varepsilon e^{(t^2 - t_0^2)/2})^\top$
     produces identically zero output $\mathbf{L}(t)\mathbf{x}(t) = 0$
     (`not_isLocallyWeaklyObservableAt_errataObsSuff`), yielding
     `Papers.arxiv_2408_12085.refute_prop4_paperObservabilityMatrix_sufficiency` and
     `Papers.arxiv_2408_12085.refute_cor5_homoPaperObservabilityMatrix_sufficiency`.
  3. *Isolated-time necessity ($k = 2$)*: on `errataObsLinearA` with
     $\mathbf{L}(t) = (t - 1)^2 \mathbf{I}_2$ (`errataObsLinearL`), the linear and Lie-derivative
     observability matrices vanish at $t_0 = 1$ (`rank_linearObservabilityMatrix_errataObsLinear_at_one`),
     yet the system is globally weakly observable (`isWeaklyObservable_errataObsLinear`), yielding
     `Papers.arxiv_2408_12085.refute_cor6_necessity` and
     `Papers.arxiv_2408_12085.refute_lieObservabilityMatrix_necessity`.
- **Repaired formulation (`Observability.lean`, `ObservabilityCriteria.lean`)**: Formalizes
  `obsOutputLieDeriv` / `covectorObsStep` / `lieObsBlock` / `lieObservabilityMatrix`, proves the
  step-1 and all-order covector recursions
  (`IsSymmetricTemporalFamily.lieObsBlock_one_eq_covectorObsStep`,
  `IsSymmetricTemporalFamily.lieObsBlock_succ_eq_covectorObsStep`) and the $k = 2$ reduction to
  Corollary 6 (`lieObservabilityMatrix_two_eq_linearObservabilityMatrix`), local and global weak
  observability rank sufficiency for Proposition 4, Corollary 5, and Corollary 6
  (`isLocallyWeaklyObservableAt_of_injOn_obsOutputLieDeriv_zero_one`,
  `isWeaklyObservable_of_lieObservabilityMatrix_rank_eq_two`,
  `isLocallyWeaklyObservableAt_of_rank_lieObservabilityMatrix`,
  `isLocallyWeaklyObservableAt_of_rank_homoLieObservabilityMatrix`,
  `isLocallyWeaklyObservableAt_of_rank_linearObservabilityMatrix`), exact time-invariant Kalman
  equivalence (`isWeaklyObservable_const_two_iff_rank`), and the non-degenerate $3$-node,
  $3$-uniform nonlinear witness `isLocallyWeaklyObservableAt_obsWitness`.

### 5. Section V.A (`manuscript.tex:448–456`, Fig. 2) — Synthetic 4-Node 3-Uniform Hypergraph (`B₁` and `B₂`)

- **Compiled source location (`arXiv:2408.12085v1`)**: `manuscript.tex:445–456` (display on
  `manuscript.tex:448–453` and text on `manuscript.tex:455`, plus Fig. 2).
- **Mathematical analysis & display note**:
  Note that `manuscript.tex:448–453` typesets $\mathbf{B}_1(t)$ and $\mathbf{B}_2(t)$ without a
  transpose symbol, whereas the standing input-matrix dimension $\mathbf{B}(t) \in \mathbb{R}^{n \times m}$
  (`manuscript.tex:179`) with $n = 4$ states (`manuscript.tex:446`) and $m = 1$ input confirms they
  are column vectors $[5t, 2t, 3t, t]^\top$ and $[t, t, t, t]^\top$ (and we use 0-based `Fin 4` state
  coordinates $x_0, x_1, x_2, x_3$ in Lean). For `syntheticA` ($e_1 = \{v_1, v_2, v_4\}$,
  $e_2 = \{v_1, v_3, v_4\}$, $e_3 = \{v_2, v_3, v_4\}$, weight $t$):
  1. For $\mathbf{B}_1(t) = [5t, 2t, 3t, t]^\top$, symbolic rank $4$ holds at generic states
     (verified at `syntheticSampleX = ![0, 1, 2, 1]` in `rank_paperControllabilityMatrix_syntheticB1`
     and `rank_lieControllabilityMatrix_syntheticB1`), yet $\mathbf{w}_1 = [1, 2, -3, 0]^\top$
     annihilates $\mathbf{B}_1(t)$ and yields $\dot{h}(t) = -2 t x_3(t) h(t)$ for
     $h(t) = x_0(t) + 2 x_1(t) - 3 x_2(t)$ (`hasDerivAt_syntheticB1_invariant`), making
     $x_0 + 2 x_1 - 3 x_2 = 0$ forward-invariant (`syntheticB1_invariant_eq_zero_of_zero`) and
     refuting weak controllability (`not_isLocallyWeaklyControllableAt_syntheticB1_of_orth`,
     `not_isWeaklyControllable_syntheticB1`).
  2. For $\mathbf{B}_2(t) = [t, t, t, t]^\top$, $\mathrm{rank}(\mathbf{C}_2) = 3$
     (`rank_paperControllabilityMatrix_syntheticB2`, `rank_lieControllabilityMatrix_syntheticB2`),
     while the trajectory coordinate differences satisfy control-independent ODEs
     (`hasDerivAt_syntheticB2_diff01`, `hasDerivAt_syntheticB2_diff12`), conserving
     `syntheticB2Covector x₀ ⬝ᵥ x(t) = 0` (`syntheticB2_cross_diff_eq_zero`) and $x_0 = x_1$
     (`syntheticB2_diff01_eq_zero_of_zero`), refuting local weak controllability at every
     $(\mathbf{x}_0, t_0)$ (`not_isLocallyWeaklyControllableAt_syntheticB2`,
     `not_isWeaklyControllable_syntheticB2`).

### 6. Section V.B (`manuscript.tex:485–490`, Fig. 3) — Driver Node Sets on Higher-Order Ecological Networks 1 and 2

- **Compiled source location (`arXiv:2408.12085v1`)**: `manuscript.tex:485–490` and Fig. 3(a)–(b).
- **Mathematical analysis**:
  1. **Ecological Network 1 (`manuscript.tex:489`, Fig. 3(a))**: on 7 species with 2-edges
     $\{s_2, s_5\}, \{s_3, s_6\}$ and 3-edges $\{s_1, s_3, s_5\}, \{s_2, s_4, s_7\}$ (weight $t$),
     $\mathcal{D}_1 = \{s_1, s_2, s_3\}$ (`ecoNet1B_paper`) attains rank $7$ under
     `paperControllabilityMatrix` (`rank_paperControllabilityMatrix_ecoNet1B_paper`), yet species
     $s_4$ and $s_7$ only interact inside $\{s_2, s_4, s_7\}$, conserving $x_4^2 - x_7^2$
     (1-based species coordinates, `(x 3)^2 - (x 6)^2` on `Fin 7`; `ecoNet1Invariant_conserved`),
     preventing local weak controllability
     (`not_isLocallyWeaklyControllableAt_ecoNet1B_paper`, `not_isFullRankDriverSet_ecoNet1_paper`),
     annihilating `lieControllabilityMatrix` via `ecoNet1Covector`
     (`ecoNet1Covector_vecMul_lieControllabilityMatrix_eq_zero`), and bounding
     `lieControllabilityMatrix` to rank $6 < 7$ (`rank_lieControllabilityMatrix_ecoNet1B_paper`).
     Replacing $s_3$ by $s_4$ yields the repaired 3-node driver set $\mathcal{D}_1' = \{s_1, s_2, s_4\}$
     (`ecoNet1B_lie`), which achieves full rank $7$ under both `lieControllabilityMatrix` and
     `paperControllabilityMatrix` (`rank_lieControllabilityMatrix_ecoNet1B_lie`,
     `rank_paperControllabilityMatrix_ecoNet1B_lie`, `isFullRankDriverSet_ecoNet1_lie`,
     `minDriverNodeCount_ecoNet1_le_three`).
  2. **Ecological Network 2 (`manuscript.tex:489–490`, Fig. 3(b))**: on 7 species with 2-edges
     $\{s_3, s_7\}, \{s_4, s_7\}, \{s_5, s_6\}$ and 3-edges
     $\{s_1, s_3, s_5\}, \{s_2, s_5, s_6\}, \{s_1, s_2, s_5\}$ (weight $t$), the alternative 2-node
     sets $\{s_1, s_2\}$ (`ecoNet2B_s1s2`) and $\{s_6, s_7\}$ (`ecoNet2B_s6s7`) achieve full rank $7$
     under both `lieControllabilityMatrix` and `paperControllabilityMatrix`
     (`rank_lieControllabilityMatrix_ecoNet2B_s1s2`, `rank_paperControllabilityMatrix_ecoNet2B_s1s2`,
     `rank_lieControllabilityMatrix_ecoNet2B_s6s7`, `rank_paperControllabilityMatrix_ecoNet2B_s6s7`,
     `isFullRankDriverSet_ecoNet2_s1s2`, `isFullRankDriverSet_ecoNet2_s6s7`,
     `minDriverNodeCount_ecoNet2_le_two`), whereas $\mathcal{D}_2 = \{s_3, s_7\}$ (`ecoNet2B_s3s7`)
     conserves $x_1^2 - x_5^2 + x_6^2$ (1-based species coordinates, `(x 0)^2 - (x 4)^2 + (x 5)^2`
     on `Fin 7`; `ecoNet2Invariant_conserved`), fails local weak controllability and
     `IsFullRankDriverSet` (`not_isLocallyWeaklyControllableAt_ecoNet2B_s3s7`,
     `not_isFullRankDriverSet_ecoNet2_s3s7`), is annihilated by `ecoNet2Covector`
     (`ecoNet2Covector_vecMul_lieControllabilityMatrix_eq_zero`), and has Lie-bracket rank $6 < 7$
     (`rank_lieControllabilityMatrix_ecoNet2B_s3s7`, while `paperControllabilityMatrix` gives rank
     $7$ in `rank_paperControllabilityMatrix_ecoNet2B_s3s7`).
