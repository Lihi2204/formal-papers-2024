# Formalization of `arXiv:2411.00979v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jelena Diakonikolas, *A Block Coordinate and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type* (`arXiv:2411.00979v2`, 2024-11-01).

## Source & Attribution

- **Title**: *A Block Coordinate and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type*
- **Author(s)**: Jelena Diakonikolas
- **Copyright**: Copyright © 2024 Jelena Diakonikolas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.00979 (`arXiv:2411.00979`, version `arXiv:2411.00979v2`, submitted 2024-11-01); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage (`arXiv:2411.00979v2`)**: Every declaration across all modules in `Papers.arxiv_2411_00979` and its supporting library dependency `PaperLib.Optimization.FirstOrder.BregmanMartingale` is proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The formalization covers all compiled mathematical sections, definitions, Lemmas 1–3, Theorem 1 (Cases 1 and 2 plus step-size schedules, random-index output, and randomized subset averaging), Section 3.2–3.3 sampling/complexity bounds and norm hierarchies, Section 4.1–4.4 applications (with end-to-end convergence bounds), Appendix A (Algorithm 2), and Appendix B (Lemma 4, the martingale–Bregman bound adapted from Alacaoglu & Malitsky (2022), Lemma 16), stopping at `\end{document}` and excluding uncompiled `\iffalse ... \fi` blocks in `main.tex`.
- **Complexity bounds vs. big-`O` prose**: Informal big-`O` arithmetic runtime comparisons in Sections 1.2, 3.2, and 4 are captured via their exact mathematical inequalities: `Lpq` bounds under uniform and floored importance sampling, cumulative weight lower bounds `le_remA_remGreedyStep`, Bregman diameter bounds, and exact per-iteration gap/distance estimates.
- **Verified statement discrepancies**: Where literal intermediate proof steps or preprint formulas fail for corner cases or non-Euclidean norms, the formalization provides compiling counterexamples and repaired or unweakened formulations documented in [Formalization Notes](#formalization-notes).

## Module Inventory & Source Correspondence

| Lean Module | Source Section / References (`main.tex`) | Key Declarations (`Papers.arxiv_2411_00979`) |
| :--- | :--- | :--- |
| [Basic.lean](Papers/arxiv_2411_00979/Basic.lean) | §1.1 (Problem Setup, (P)–Eq. (6)) | `IsMintyGMVISol`, `IsStampacchiaGMVISol`, `gmviGap`, `IsEpsGMVISol`, `isStampacchiaGMVISol_iff_isMintyGMVISol`, `IsFiniteSumDecomp`, `IsBlockPartition`, `blockProj`, `IsBlockSeparable`, `IsCompLipschitz`, `IsFullLipschitz`, `Lpq`, `IsLpqBound` |
| [Algorithm.lean](Papers/arxiv_2411_00979/Algorithm.lean) | §2 (Algorithm 1, Eqs. (9)–(11)) | `remProxObj`, `remProx`, `exists_isMinOn_remProxObj_of_{isCompact,closed}`, `remA`, `remXDet`, `remZDet`, `remFhatDet`, `remFtildeEntryDet`, `remFtildeDet`, `remAvgXDet`, `remZDet_eq_sum`, `blockProj_remZDet_eq_of_not_selected`, `isMinOn_remProxObj_iff_block`, `exists_isBlockSeparable_remProx_witness` |
| [StochasticSchedule.lean](Papers/arxiv_2411_00979/StochasticSchedule.lean) | §2–§3.1 (Algorithm 1, filtrations `ℱ_i`, `ℱ_{i+}`) | `IsRemSampling`, `remCanonMeasure`, `remCanonFiltration`, `remCanonFiltrationPlus`, `isRemSampling_canon`, `remX`, `remZ`, `remFhat`, `remFtildeEntry`, `remFtilde`, `remAvgX`, `stronglyMeasurable_*`, `memLp_*`, `condExp_comp_indep_fin`, `integral_real_comp_indep_fin` |
| [LazyAlgorithm.lean](Papers/arxiv_2411_00979/LazyAlgorithm.lean) | §2 (`main.tex:220`) & Appendix A (Algorithm 2) | `DependsOnBlocks`, `remBlockProxObj`, `remBlockProx`, `LazyRemState`, `lazyRemInit`, `lazyCatchUpBlocks`, `lazyRemStep`, `lazyRemIter`, `lazyRemSubsetAvg`, `lazyRem_equiv_remDet`, `lazyRemSubsetAvg_eq_sum_remXDet`, `exists_lazyRem_sparse_game_witness`, `exists_lazy_*_bug` |
| [SamplingAndVR.lean](Papers/arxiv_2411_00979/SamplingAndVR.lean) | §3.2–§3.3 (Sampling Distributions & Variance Reduction, Eq. (36) and block variance-reduction bound) | `lpQuasiNormVec`, `lhalfNormVec`, `l2NormVec`, `unifProb`, `Lpq_unifProb`, `impWeightQ`, `impProbQ`, `impProbP`, `one_div_two_mul_le_impProbQ`, `exists_pos_impProbQ_gt_one_half`, `isLpqBound_and_Lpq_le_impProbP_impProbQ_of_isCompLipschitz`, `vrBlockComp`, `isLpqBound_and_Lpq_le_vrBlockComp_impProbQ` |
| [PolicyAndGames.lean](Papers/arxiv_2411_00979/PolicyAndGames.lean) | §4.1–§4.2 (Policy Evaluation in RL & Matrix Games) | `rlTransMatrix`, `rl_randPolicyBellmanOp_eq`, `rl_randPolicyValue_eq_bellman`, `rlJointDist`, `rlOpG`, `rl_opG_eq_zero_iff_isMintyGMVISol`, `rlSummand`, `rlActiveSummand`, `isCompLipschitz_rlSummand`, `rl_isLpqBound_and_Lpq_le_impProbQ`, `exists_rowStochastic_stationary_ne_mulVec`, `exists_rl_lipschitz_formula_neg`, `mgPrimal`, `mgDual`, `mgDom`, `mgOp`, `mg_isMintyGMVISol_iff_isSaddlePointOn`, `mgEntropy`, `mgDecompND`, `mgDecompN` |
| [Regression.lean](Papers/arxiv_2411_00979/Regression.lean) | §4.3–§4.4 (Box-Constrained `ℓ_∞` Regression & Least Absolute Deviation) | `boxSimplexDom`, `boxRegBallDom`, `boxRegOp`, `boxRegDecomp`, `boxSimplexPrimalNorm`, `boxSimplexPot`, `isLpqBound_and_Lpq_le_boxSimplex_r25`, `boxReg_linfty_gap_le_gmviGap`, `boxRegEuclidPot`, `isLpqBound_and_Lpq_le_boxRegBall_{r25,half}`, `ladDom`, `ladOp`, `lad_l1_gap_le_gmviGap_and_dist_sq`, `ladSummand`, `isLpqBound_and_Lpq_le_ladSummand_impProbQ`, `exists_boxSimplex_ne_linftyReg`, `exists_argmax_without_abs_gap_lt`, `exists_boxReg_literal_decomp_sum_ne`, `exists_boxRegBall_half_norm_counterexample`, `exists_lad_literal_decomp_sum_ne` |
| [GapAnalysis.lean](Papers/arxiv_2411_00979/GapAnalysis.lean) | §3.1 (Lemmas 1–2, `main.tex:472`) | `remErrDet`, `sum_mul_linearizedGap_le_err_sum`, `sum_mul_gmviGap_le_err_sum`, `gmviGap_remAvgXDet_le`, `integral_qNorm_sub_remFtildeEntry_sq_le`, `integral_qNorm_sub_remFtildeEntry_sq_le_three`, `remCenteredSample`, `remErr`, `remMartingaleInc`, `condExp_remCenteredSample_eq_zero`, `integral_qNorm_remCenteredSample_sq_le_four`, `integral_norm_remCenteredSample_sq_le` |
| [ConvergenceCaseOne.lean](Papers/arxiv_2411_00979/ConvergenceCaseOne.lean) | §3.1 (Lemma 3, Theorem 1 Case 1) & Appendix B (Lemma 4) | `integral_remErr_le`, `sum_integral_remErr_le`, `sum_step_decay_le`, `sum_step_decay_sharp_le`, `integral_gmviGap_remAvgX_le`, `integral_pNorm_sub_remX_sq_le`, `remMartingaleInc_isMartingaleStep`, `integral_sum_inner_remMartingaleInc_le`, `exists_variance_bregman_l2_counterexample`, `exists_dualNorm_variance_gt_second_moment` |
| [StepSizeSchedules.lean](Papers/arxiv_2411_00979/StepSizeSchedules.lean) | §3.1 (Theorem 1 step sizes, Eq. (34), `main.tex:434, 545–556`) | `remConstStep`, `remConstStep_satisfies_conditions`, `remGeomStep`, `remGeomStep_satisfies_conditions`, `remGreedyStep`, `remGreedyStep_satisfies_conditions`, `le_remA_remGreedyStep`, `remLiteralMaxA`, `remLiteralMaxStep`, `exists_literal_max_stepSize_violation` |
| [MainTheoremSetup.lean](Papers/arxiv_2411_00979/MainTheoremSetup.lean) | §3.1 (Theorem 1 setup, finite histories, ghost sequence) | `supGmviGap`, `upperSemicontinuousOn_gmviGap`, `exists_isMaxOn_gmviGap`, `bddAbove_gmviGap_image`, `supGmviGap_nonneg`, `HistType`, `histMid`, `padFin`, `padX`, `padFhat`, `padFtEntry`, `remDet_padMid`, `integrable_comp_remX_prefix`, `integrable_comp_remAvgX`, `exists_remGhostSeq`, `exists_remGhost_minOn_of_closed` |
| [MainTheoremErrorBound.lean](Papers/arxiv_2411_00979/MainTheoremErrorBound.lean) | §3.1 (`main.tex:440–468`, zero-`γ` error bound) | `varDecayInner`, `stepNormSqTerm`, `errBoundZeroRHS`, `DualCsHyp`, `DualVarHyp`, `integral_inner_remMartingaleInc_eq_zero_loc`, `sum_integral_remErr_zero_three_le` |
| [MainTheoremCaseTwo.lean](Papers/arxiv_2411_00979/MainTheoremCaseTwo.lean) | §3.1 (Theorem 1 Case 2, `main.tex:428–432, 462–477, 525–544`) | `sum_step_decay_var_le`, `caseTwo_compact_dual_of`, `integral_gmviGap_remAvgX_random_le`, `integral_supGmviGap_remAvgX_le` |
| [MainTheorem.lean](Papers/arxiv_2411_00979/MainTheorem.lean) | §3.1 (`main.tex:558–566`, random-index output) | `remWeightedGap`, `supRemWeightedGap`, `upperSemicontinuousOn_remWeightedGap`, `exists_isMaxOn_remWeightedGap`, `bddAbove_remWeightedGap_image`, `gmviGap_remAvgXDet_le_remWeightedGap`, `integral_gmviGap_randIndex_{eq,eq_indep,le}`, `integrable_supRemWeightedGap`, `integral_supGmviGap_randIndex_le` |
| [UniformSubsetMeasure.lean](Papers/arxiv_2411_00979/UniformSubsetMeasure.lean) | §3.1 (`main.tex:558–566`, uniform `r`-subset measure) | `subsetWeight`, `unifSubsetMeasure`, `isProbabilityMeasure_unifSubsetMeasure`, `ae_mem_powersetCard_unifSubset`, `unifSubsetMeasure_real_mem`, `integral_unifSubset_weight` |
| [UniformSubsetLift.lean](Papers/arxiv_2411_00979/UniformSubsetLift.lean) | §3.1 (`main.tex:558–566`, product-measure lifting) | `comapFiltration`, `comapFiltration_apply`, `isRemSampling_prod_unifSubset`, `indep_comap_snd_fst`, `ae_prod_snd_unifSubset`, `remA_const_eq`, `ceil_div_pos`, `unifSubset_const_setup`, `remX_prod_fst` |
| [RandomizedSubsetCore.lean](Papers/arxiv_2411_00979/RandomizedSubsetCore.lean) | §3.1 (`main.tex:558–566`, subset averaging core) | `remSubsetAvg`, `remSubsetAvg_eq_of_subset`, `gmviGap_remSubsetAvg_le`, `histMidSub`, `integral_gmviGap_subsetAvg_le_remWeightedGap`, `integral_gmviGap_subsetAvg_le`, `sSup_integral_gmviGap_subsetAvg_le` |
| [UniformSubsetConvergence.lean](Papers/arxiv_2411_00979/UniformSubsetConvergence.lean) | §3.1 (`main.tex:558–566`, uniform subset bounds) | `sSup_integral_gmviGap_unifSubset_le`, `integral_sup_integral_gmviGap_unifSubset_le` |
| [RandomizedSubset.lean](Papers/arxiv_2411_00979/RandomizedSubset.lean) | §3.1 & Appendix A (`main.tex:558–566, 949, 965–967`) | `lazyRemSubsetAvg_eq_remSubsetAvg_remX`, `sSup_integral_gmviGap_lazyRemSubset_unif_le`, `integral_sup_integral_gmviGap_lazyRemSubset_unif_le` |
| [ConvergenceAppsDomain.lean](Papers/arxiv_2411_00979/ConvergenceAppsDomain.lean) | §4 (Applications, cumulative step & domain preservation) | `remA_pos_of_Icc'`, `remAvgX_mem_domG` |
| [ConvergenceAppsHelpers.lean](Papers/arxiv_2411_00979/ConvergenceAppsHelpers.lean) | §4 (Applications, shared regularity & Bregman helpers) | `continuous_sum_univ`, `continuous_sumPair`, `isCompact_box_vec`, `differentiableAt_weighted_half_sq`, `differentiableAt_shiftedNegEntropy_{fst,snd}`, `linear_decomp_sum_euclidean`, `pos_of_isMinOn_shiftedNegEntropy_add_linear` |
| [ConvergenceAppsRL.lean](Papers/arxiv_2411_00979/ConvergenceAppsRL.lean) | §4.1 (RL policy evaluation convergence) | `rl_rem_convergence_le`, `rl_remCanon_convergence_le` |
| [ConvergenceAppsGames.lean](Papers/arxiv_2411_00979/ConvergenceAppsGames.lean) | §4.2 (Matrix games convergence) | `mg_decompND_rem_convergence_le`, `mg_decompND_remCanon_convergence_le`, `mg_decompN_rem_convergence_le`, `mg_decompN_remCanon_convergence_le` |
| [ConvergenceAppsBoxSimplex.lean](Papers/arxiv_2411_00979/ConvergenceAppsBoxSimplex.lean) | §4.3 (Box–simplex `ℓ_∞` regression) | `boxSimplex_rem_convergence_le`, `boxSimplex_remCanon_convergence_le` |
| [ConvergenceAppsBoxBall.lean](Papers/arxiv_2411_00979/ConvergenceAppsBoxBall.lean) | §4.3 (Box–`ℓ₁`-ball `ℓ_∞` regression) | `boxRegBall_rem_convergence_le_{r25,half}`, `boxRegBall_remCanon_convergence_le` |
| [ConvergenceApplications.lean](Papers/arxiv_2411_00979/ConvergenceApplications.lean) | §4.4 (Least absolute deviation convergence) | `lad_rem_convergence_le`, `lad_remCanon_convergence_le` |

General Bregman–martingale machinery (`Optimization.integral_sum_inner_Icc_le_bregmanDivergence_add_sum_dualNorm_sq`, `Optimization.bregmanMirrorSeq`, and the Euclidean-norm counterexample `Optimization.exists_bregman_martingale_euclidean_norm_counterexample`) resides in the shared library module `PaperLib.Optimization.FirstOrder.BregmanMartingale`.

## Formalization Notes

Statement discrepancies and typographical points encountered when formalizing the compiled source `main.tex` (`arXiv:2411.00979v2`, 2024-11-01) in Lean 4 under standard Lean axioms. Every substantive discrepancy below is witnessed by an explicit compiling counterexample inside `Papers.arxiv_2411_00979` and paired with its repaired Lean formulation.

---

### 1. Theorem 1 Case 2: Proof-Step Variance Inequality vs. Full Statement (`main.tex:428–432, 472, 477`)

- **Statement vs. proof step**: Theorem 1 Case 2's **statement** (`main.tex:428–432`) holds **verbatim** for arbitrary dual norm pairs `TauCeti.IsDualNormPair pNorm qNorm`, exact constant `2`, and exact step-size condition `(75 / 2) * L_{p,q}² * a_i² ≤ 1 / 4` (`integral_gmviGap_remAvgX_random_le`, `integral_supGmviGap_remAvgX_le`, `integral_supGmviGap_randIndex_le`, `UniformSubsetConvergence.lean`, `RandomizedSubset.lean`, and all Section 4 applications in `ConvergenceApps*.lean` and `ConvergenceApplications.lean`). By contrast, the intermediate proof step at Eq. (29) (`main.tex:472, 477`) asserting
  `E[‖(p_{j_i})⁻¹ (F_{j_i}(x_{i-1}) - F̃_{i-1,j_i}) - (F(x_{i-1}) - F̃_{i-1})‖_*²] ≤ E[‖(p_{j_i})⁻¹ (F_{j_i}(x_{i-1}) - F̃_{i-1,j_i})‖_*²]`
  ("variance is bounded above by the second moment") holds for Hilbert norms (`integral_norm_remCenteredSample_sq_le` in `GapAnalysis.lean`, where expanding the inner product gives `E[‖Z - E Z‖₂²] = E[‖Z‖₂²] - ‖E Z‖₂² ≤ E[‖Z‖₂²]`) while failing for general dual norms such as `(ℓ₁, ℓ_∞)` on `ℝ³`.
- **Counterexample (`ConvergenceCaseOne.lean`)**: `exists_dualNorm_variance_gt_second_moment` exhibits the `(ℓ₁, ℓ_∞)` dual norm pair on `ℝ³` and the uniform distribution on `{(-1, 1, 1), (1, -1, 1), (1, 1, -1)}`, for which `E[‖Z‖_∞²] = 1 < 16 / 9 = E[‖Z - E Z‖_∞²]`.
- **Formalized proof (`GapAnalysis.lean`, `ConvergenceCaseOne.lean`, `MainTheoremErrorBound.lean`, `MainTheoremCaseTwo.lean`)**: Theorem 1 Case 2 is proved verbatim without narrowing to Hilbert norms or weakening constants/step sizes by combining:
  1. `integral_qNorm_sub_remFtildeEntry_sq_le_three` (`GapAnalysis.lean`, taking `β = q_j / 2` in Lemma 2 to improve the recursive variance factor to `3 / q_j`, propagated into `sum_integral_remErr_zero_three_le` in `MainTheoremErrorBound.lean` with error coefficient `3`);
  2. `integral_qNorm_remCenteredSample_sq_le_four` (`GapAnalysis.lean`, general dual-norm factor `4` via triangle inequality and Cauchy–Schwarz) together with ghost step `η = 1` (`1 + η⁻¹ = 2`), yielding variance weight `3 + (1 / 2) * 12 = 9`; and
  3. the exact contraction `(1 + q_j / 5) * (1 - q_j / 2) = 1 - 3 * q_j / 10 - q_j² / 10 ≤ 1 - 3 * q_j / 10` (`sum_step_decay_sharp_le` in `ConvergenceCaseOne.lean`, geometric sum factor `10 / (3 * q_j)` via `sum_step_decay_var_le` in `MainTheoremCaseTwo.lean`), giving total step-size coefficient `(10 / 3) * (3 + (1 / 2) * 12) = 30 < 75 / 2`.

---

### 2. Appendix B (Lemma 4): Ambient Euclidean Norm vs. Dual Norm (`main.tex:975–982`)

- **Statement discrepancy**: In Appendix B, Lemma 4 (compiled as Lemma 4 in `main.tex`; the lemma header at `main.tex:977` cites Alacaoglu & Malitsky (2022), Lemma 16, whereas the preceding prose at `main.tex:975` cites Lemma 3.5 of the same paper), the final term of the unlabelled display equation (`main.tex:980–982`) writes `‖u_k‖₂²` instead of the squared dual norm `‖u_k‖_*²` dual to the `1`-strongly convex Bregman norm `‖·‖`.
- **Counterexample (`ConvergenceCaseOne.lean`)**: `exists_variance_bregman_l2_counterexample` directly constructs a smooth (`Differentiable ℝ ψ`) weighted `ℓ_2` dual norm pair on `ℝ²` (matching `Optimization.exists_bregman_martingale_euclidean_norm_counterexample`) violating line 981 with `‖u_k‖₂²`.
- **Repair formalized**: `Optimization.integral_sum_inner_Icc_le_bregmanDivergence_add_sum_dualNorm_sq` (`PaperLib.Optimization.FirstOrder.BregmanMartingale`) and `integral_sum_inner_remMartingaleInc_le` (`ConvergenceCaseOne.lean`) prove Lemma 4 for arbitrary `IsDualNormPair pNorm qNorm` with `qNorm (u_k) ^ 2`.

---

### 3. Theorem 1 Step-Size Crossover & Missing `√(2/3)` (`main.tex:434, 555`)

- **Statement discrepancy**:
  1. Line 434 (Theorem 1) claims all Theorem 1 step-size hypotheses hold for the explicit cumulative-weight formula `A_k = A_1 max{k, (1 + α)^{k-1}}` (`remLiteralMaxA`). Because the derivative jumps abruptly when `(1 + α)^{k-1}` overtakes `k`, the step sizes `a_i = A_i - A_{i-1}` (`remLiteralMaxStep`) can violate `a_i² / (A_i γ + 1) ≤ (1 + q_*/5) a_{i-1}² / (A_{i-1} γ + 1)` at the crossover iteration.
  2. Line 555 writes `A_k ≥ (1 / (10 L_{p,q})) (1 + α)^{k-1}`, omitting the factor `√(2/3)` carried by `a_1 = A_1 = √(2/3) / (10 L_{p,q})` at lines 434 and 545.
- **Counterexample (`StepSizeSchedules.lean`)**: `exists_literal_max_stepSize_violation` proves that for `L_{p,q} = 1`, `γ = 1`, `q_* = 1 / 2`, the literal `remLiteralMaxStep 1 1 (1 / 2)` violates the ratio inequality at crossover index `i = 106`.
- **Repair formalized**: `remGreedyStep` (matched to the adaptive rule `min{√(1 + q_*/5) a_{k-1}, (A_{k-1} γ + 1) / (10 L_{p,q})}` in Algorithm 2, lines 952–955) simultaneously satisfies all Theorem 1 step-size conditions (`remGreedyStep_satisfies_conditions`) and achieves `remA (remGreedyStep Lval γ qStar) k ≥ (√(2/3) / (10 Lval)) * max k ((1 + α) ^ (k - 1))` (`le_remA_remGreedyStep`).

---

### 4. Section 3.2 Sampling Shorthands (`main.tex:585, 611, 620`)

- **Formalization notes (`SamplingAndVR.lean`)**:
  1. Line 585 writes `L_{p,q} = m^{3/2} ‖λ‖_2` under Eq. (3), which holds in general as an upper bound `L_{p,q} ≤ m^{3/2} ‖λ‖_2` (`isLpqBound_and_Lpq_le_unifProb_of_isCompLipschitz`).
  2. Line 611 states that in the single-dominant-block regime, `q_j` "can be as high as `1/2`"; for finite `m ≥ 2` the unnormalized ceiling yields `q_j = m / (2m - 1) > 1/2` (`impProbQ_single_pos`; see also `exists_pos_impProbQ_gt_one_half` for strictly positive `L_j > 0`), approaching `1/2` as `m → ∞`.
  3. Line 620 writes `p_j, q_j ≥ √L_j` as shorthand for `C_p p_j ≥ √L_j` and `C_q q_j ≥ √L_j` with normalization constants `C_p, C_q`.

---

### 5. Section 4.1 Policy Evaluation in RL (`main.tex:687, 707`)

- **Statement discrepancies**:
  1. Line 687 defines row-stochastic `P(s, s^+) = ∑_a ν(s, a) p(s, s^+, a)` and writes the stationary equation `π = P π` instead of the left-eigenvector equation `π = Pᵀ π` (`π ᵥ* P = π`).
  2. Line 707 (the Section 4.1 finite-sum RL decomposition) writes the component Lipschitz constant as `L_{s,s^+,a} = Π(s, s^+, a) (‖Φ(s)‖₂ ‖Φ(s) - β Φ(s^+)‖₂ - μ)` with `- μ` instead of `+ μ`, which becomes negative whenever `‖Φ(s)‖₂ ‖Φ(s) - β Φ(s^+)‖₂ < μ` (even with nonzero features `Φ(s) ≠ 0` and `μ`-strong monotonicity of `rlOpG`).
- **Counterexamples (`PolicyAndGames.lean`)**: `exists_rowStochastic_stationary_ne_mulVec` exhibits a `2 × 2` row-stochastic matrix with stationary distribution `π` (`π ᵥ* P = π`) where `P *ᵥ π ≠ π`; `exists_rl_lipschitz_formula_neg` constructs a two-state, single-action, 1D MDP with `p = 1/2`, unique stationary distribution `π = (1/2, 1/2)`, `β = 1/2`, nonzero features `Φ(0) = 1/4, Φ(1) = 1`, and `μ`-strongly monotone `rlOpG(x) = (43/128) x` with `μ = 43/128 > 0`, where `Π(0,0,0) * (‖Φ 0‖ * ‖Φ 0 - β Φ 0‖ - μ) = -39/512 < 0` while `‖F_0(x) - F_0(0)‖ = 39/512 > 0` at `x = 1`.
- **Repairs formalized**: `rlJointDist` / `rl_opG_eq_zero_iff_isMintyGMVISol` use left stationarity (`π ᵥ* P = π`), and `isCompLipschitz_rlSummand` / `rl_isCompLipschitz_rlActiveSummand` prove the repaired Lipschitz constant `Π(s, s^+, a) (‖Φ(s)‖₂ ‖Φ(s) - β Φ(s^+)‖₂ + μ)`.

---

### 6. Section 4.3 Box-Constrained `ℓ_∞` Regression (`main.tex:824, 829, 834, 841, 865, 871`)

- **Statement discrepancies**:
  1. The box–simplex display in Section 4.3 (`main.tex:824`) maximizes over the simplex `Δ^n` instead of the `ℓ₁` unit ball `B_1^n = {y : ‖y‖_1 ≤ 1}` (equivalently lifted `Δ^{2n}`), which strictly understates `‖A z - b‖_∞` when `A z - b < 0` and renders both `y = sign((A z̄_k - b)_{i_*}) e_{i_*}` and `y_0 = 0` (line 871) infeasible in `Δ^n`.
  2. Line 829 writes `j ∈ {1, ..., n}` instead of `j ∈ {1, ..., d}` for the component index of the Section 4.3 finite-sum decomposition (similarly line 865 writes `z_0 ∈ [-1, 1]^n` for `[-1, 1]^d`).
  3. The Section 4.3 finite-sum decomposition (`main.tex:834`) writes the dual block of `F_j(x)` as `-(A_{:j} z_j - b)`, whose sum over `j = 1, ..., d` equals `-(A z - d b)` rather than `-(A z - b)`.
  4. Line 871 writes `i_* = argmax_{1 ≤ i ≤ n} (A z̄_k - b)_i` without absolute values `|(A z̄_k - b)_i|`, which misses the `ℓ_∞` norm when the largest-magnitude entry is negative.
  5. Note at line 841: `‖z - ẑ‖_p² ≤ 4` on `[-1, 1]^d` implies `D_1(z, ẑ) = (1/2) ‖z - ẑ‖_p² ≤ 2`, which holds as stated (`4 / 2 = 2`); formalization additionally verifies the Euclidean-dual Bregman diameter `≤ 5 / 2` on `[-1, 1]^d × B_1^n`.
  6. Line 871 claims `L_{p,q} ≤ ‖σ‖_{1/2}` under unweighted Euclidean dual norm `‖y‖_2` and `p_j ∝ √σ_j`; in fact, the weighted primal / unweighted Euclidean dual pair (`boxRegEuclidPrimalNorm` / `boxRegEuclidDualNorm`) pairs with column `ℓ_2` norms `τ_j = ‖A_{:j}‖_2` (`L_{p,q} ≤ ‖τ‖_{2/5}` under `p_j ∝ τ_j^{2/5}` and `L_{p,q} ≤ √d ‖τ‖_{1/2}` under `p_j ∝ √τ_j`), whereas both `L_{p,q} ≤ ‖σ‖_{1/2}` and `L_{p,q} ≤ ‖τ‖_{1/2}` fail for concrete matrices.
- **Counterexamples (`Regression.lean`)**: `exists_boxSimplex_ne_linftyReg`, `exists_boxReg_literal_decomp_sum_ne`, `exists_argmax_without_abs_gap_lt`, and `exists_boxRegBall_half_norm_counterexample`.
- **Repairs formalized**: Formulation A (`boxSimplexDom` on `[-1, 1]^d × Δ^n`) and Formulation B (`boxRegBallDom` on `[-1, 1]^d × B_1^n` with `boxReg_linfty_gap_le_gmviGap`, `isLpqBound_and_Lpq_le_boxRegBall_r25`, and `isLpqBound_and_Lpq_le_boxRegBall_half`), using the repaired summands `boxRegDecomp` with `d⁻¹ • b`.

---

### 7. Section 4.4 Least Absolute Deviation (`main.tex:889–893`)

- **Statement discrepancy**: Inside Section 4.4 (Least Absolute Deviation, `main.tex:875`), line 889 defines sparse summands `F_{ij}(x) = (A_{ij} y_i e_j^d, -(A_{ij} z_j - b_i) e_i^n)` over nonzero entries `(i, j) : A_{ij} ≠ 0`, which sums `b_i` `nnz(A_{i:})` times in row `i` instead of once.
- **Counterexample (`Regression.lean`)**: `exists_lad_literal_decomp_sum_ne` exhibits a `1 × 2` matrix with `b_0 ≠ 0` where summing the literal display yields `-(A z - 2 b) ≠ -(A z - b)`.
- **Repair formalized**: `ladSummand` divides `b_i` by `nnz(A_{i:})` (`ladRowNnz`), assuming every row with `b_i ≠ 0` has at least one nonzero entry (`∀ i, ladRowNnz A i = 0 → b i = 0`, `isFiniteSumDecomp_ladSummand`), yielding exact Lipschitz parameters `|A_{ij}|` (`isCompLipschitz_ladSummand`) and `Lpq ≤ 4 ‖vec(A)‖_{1/2}` (`isLpqBound_and_Lpq_le_ladSummand_impProbQ`).

---

### 8. Section 2 & Appendix A: Lazy `O(m + d)` Implementation (`main.tex:220, 948–964`)

- **Statement discrepancies**: When read literally, Algorithm 2 (Appendix A) and `main.tex:220` exhibit four bugs:
  1. Lines 948 and 951–955 initialize `a ← 0` and compute `a_- ← a`, `a ← min{√(1 + q_{j_*}/5) a_-, (A γ + 1)/(10 L_{p,q})}` when `γ ≠ 0`, collapsing `a_k = 0` and `A_k = 0` for all `k ≥ 1`.
  2. Lines 957, 958, and 962 store loop counter `k` instead of `A_k` into `A_last[j₁]` (line 958), overwrite `z^{(j)} ← (A - A_last[j]) F̃^{(j)}` rather than accumulating `z^{(j)} + (A - A_last[j]) F̃^{(j)}` (mismatching also `main.tex:220`), and update `x^{(j)}` with `A_k` rather than `A_{k-1}` before computing `F^{(j₁)}(x_{k-1})` (line 957).
  3. Line 962 omits lazy catch-up of `j₂` itself when `j₂ ∉ dep(j₂)` or before overwriting `F̃^{(j₂)}`.
  4. Line 963 updates `F̃_-^{(j₂)} ← F̃^{(j₂)}` only on `j₂`, leaving `F̃_-^{(j)}` stale across unselected iterations when `j ≠ j₂` at the previous step.
- **Counterexamples (`LazyAlgorithm.lean`)**: `exists_lazy_stepSize_init_zero_bug`, `exists_lazy_alast_index_overwrite_bug`, and `exists_lazy_ftilde_minus_stale_bug`.
- **Repair formalized**: `LazyRemState` and `lazyRemStep` store cumulative weights `A_k`, accumulate `z^{(j)}` incrementally using `A_{k-1}` before `F^{(j₁)}` and `A_k` for `F^{(j₂)}`, flush `z^{(j₂)}` before updating `F̃^{(j₂)}`, and maintain a single-block history buffer `(lastPrevIdx, lastPrevBlock)` in `O(m + d)` memory, proving exact iterate-for-iterate equivalence (`lazyRem_equiv_remDet`, `lazyRemSubsetAvg_eq_sum_remXDet`).

---

### 9. Minor Notation Notes in `main.tex`

- `main.tex:208` writes `F̃_k^{(j_k')} = F^{(j_k')}(x_{k-1})` in the prose description of the block estimator update, whereas Algorithm 1 line 10 (`main.tex:178`) evaluates at `x_k`; the formalization follows line 178 (`remFtildeEntryDet_succ`).
- `main.tex:402` writes `α_i = (A_i γ + 1) / 2` in the prose of Lemma 3's proof, whereas `main.tex:380` and the Lemma 3 statement (`main.tex:355`) use `A_{i-1} γ + 1`; the formalization follows the Lemma 3 statement (`integral_remErr_le`).
- `main.tex:445` and `main.tex:463` shift the index inside `F̃` by `1` across Eq. (26) and Eq. (29) relative to Lemma 3 (`F̃_{i-2, j_i}` vs. `F̃_{i-1, j_i}`); `remMartingaleInc` tracks `i - 2` consistently throughout.
