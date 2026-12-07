# Regularized E-Processes: Anytime Valid Inference with Knowledge-Based Efficiency Gains (`arXiv:2410.01427`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryan Martin, *Regularized e-processes: anytime valid inference with
knowledge-based efficiency gains* (`arXiv:2410.01427v4`, *Bernoulli* 32 (2026), 1947–1974;
`imeval.tex`), inside `namespace Papers.arxiv_2410_01427` with
umbrella module `Papers/arxiv_2410_01427.lean`.

Empirical Monte Carlo simulation curves and numerical plots in Figures 1–7 (Sections 3.6, 4.4,
4.5, 5, and Appendix E) are numerical illustrations; all underlying mathematical definitions,
constructions, possibility contours, e-processes, Choquet risk formulas, remarks, lemmas,
propositions, theorems, and corollaries in `imeval.tex` are formalized and proved in full using
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Regularized e-processes: anytime valid inference with knowledge-based efficiency gains*
- **Authors**: Ryan Martin
- **Copyright**: Copyright © 2026 Ryan Martin (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2410.01427 (`arXiv:2410.01427v4`); DOI: https://doi.org/10.3150/25-BEJ1939; *Bernoulli*, volume 32, pages 1947–1974, 2026
- **Source Paper License**: `CC-BY-4.0` — Creative Commons Attribution 4.0 International (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: `Apache-2.0` (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: Adapted work formalized in Lean 4; mathematical statements, definitions, and proofs have been translated and adapted into Lean 4, with statement clarifications, counterexamples, and sharp repairs documented under `## Formalization Notes` below. No endorsement by or affiliation with the original author or copyright holder is implied.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2410_01427`)

| Module | Source Sections Covered | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2410_01427.lean` | Umbrella | Re-exports all 11 submodules of `Papers.arxiv_2410_01427` |
| `Papers/arxiv_2410_01427/Pullback.lean` | Sec. 2.1, Sec. 3.3, App. A (Rem. 1–3), App. G.2 | Pullback credal sets, Prop. 2 convexity/closedness/non-emptiness & Borel counterexamples, induced upper joint expectations/probabilities, vacuous-prior reduction, credal envelope separation |
| `Papers/arxiv_2410_01427/Regularizer.lean` | Sec. 2.2, Sec. 3.1–3.2, App. G.1 | Composite fiber-infimum e-processes, Def. 1 `IsRegularizer`, admissibility & non-triviality, `regularizedEProcess`, `stoppedRegEProcess`, Prop. 1 possibilistic & Vovk–Wang regularizers |
| `Papers/arxiv_2410_01427/RegularizedVille.lean` | Sec. 3.4–3.5, Sec. 4.3, App. G.3 | Thm. 1 regularized Ville inequality, Ramdas–Manole uniformly-randomized Markov inequality, anytime-valid Type I error bounds, `capInvContour`, `ePossContour`, `regEPossContour`, confidence region bounds |
| `Papers/arxiv_2410_01427/PriorModels.lean` | Sec. 2.3, Sec. 3.6, App. A (Rem. 4), App. C, App. E | Threshold-7 contour, Gaussian surprise contour & credal minimality, finite universal regularizers, Huber contamination regularizers, Walley constant-odds-ratio model, moment & tail contours |
| `Papers/arxiv_2410_01427/GaussianSavageDickey.lean` | Sec. 3.6, Sec. 4.6, App. B | Sequence prefix filtration, Gaussian Savage–Dickey Bayes-factor test martingale, closed-form Choquet squared-error risk, unique optimality of sample mean |
| `Papers/arxiv_2410_01427/MedianEProcess.lean` | Sec. 4.5 | Dey–Martin–Williams predictable loss-difference e-process, sharp Hoeffding MGF bound, asymmetric median contour, uniform `[-1, 1]` sequential witness & bimodal counterexample |
| `Papers/arxiv_2410_01427/PossibilisticIM.lean` | Sec. 4.1–4.4, App. A (Rem. 5–6), App. G.4–G.5 | Fixed-sample ranking IM validity, stopping-nuisance contour domination, Thm. 2, Cor. 1–2, Thm. 3, Cor. 3, post-hoc probing safety, likelihood-principle invariance |
| `Papers/arxiv_2410_01427/TemporalCoherence.lean` | Sec. 5, App. F | Ware CMT/ECMO clinical trial contours & sample-proportion minimizer, Zadeh marginalization validity, Walley fixed-data coherence, Thm. 5 avoiding one-sided contraction & sure loss |
| `Papers/arxiv_2410_01427/DecisionRisk.lean` | Sec. 4.6, App. G.6 | Possibilistic IM Choquet action risk, optimal IM actions, Thm. 4 cap-corrected expectation bounds (`≤ 2`, excess `≤ 1`, uncapped `≤ 1`), unconditional Decision Ville bounds, fair-coin & sharpness counterexamples |
| `Papers/arxiv_2410_01427/REMerging.lean` | App. D.1–D.2 | Multiplicative sequential updating coherence, sovereign RE-merging functions, vacuous-prior & attaining-prior product-merger dominance theorems |
| `Papers/arxiv_2410_01427/MergingDominance.lean` | App. D.2, Sec. 3.4, 4.4, & 4.6 | Convex non-singleton `Fin 3` credal counterexample for Prop. 3, separating witnesses, joint sequential main-theorem witness on `ℝ × (ℕ → Bool)` |

### Shared `PaperLib` Foundations Reused

- `PaperLib.Statistics.Sequential.{PVariable,Calibrator,Ville,EProcess,ConfidenceSequence,WaldIdentity}`:
  p-variables (`ProbabilityTheory.IsPVariable`), cumulative/survival tail p-variables
  (`ProbabilityTheory.isPVariable_measureReal_le`), direct and reciprocal p-to-e calibrators
  (`ProbabilityTheory.IsPToECalibrator`, `ProbabilityTheory.IsReciprocalCalibrator`), Vovk–Wang
  incomplete-gamma calibrators (`ProbabilityTheory.vovkWangRecipCalibrator`), test
  supermartingales, e-processes, and Ville's inequality.
- `PaperLib.Statistics.InferentialModel.{PossibilityContour,PossibilityCredal,PossibilityTransform,Choquet,ChoquetDuality}`:
  sub-possibility and normal possibility contours, Dubois–Prade sublevel credal characterization
  (`ProbabilityTheory.mem_possCredalSet_iff_sublevel`), Zadeh extension
  (`ProbabilityTheory.extContour`), probability-to-possibility transform
  (`ProbabilityTheory.probToPossContour`), Choquet layer-cake identities, and credal
  upper-expectation duality (`ProbabilityTheory.iSup_lintegral_possCredalSet_eq_possChoquetLIntegral`,
  `ProbabilityTheory.upperExpectation_possCredalSet_eq_possChoquetIntegral`).
- `PaperLib.Statistics.Robust.Contamination`, `PaperLib.Probability.SublinearExpectation.Capacity`,
  `PaperLib.Statistics.Bayesian.TiltedChannel`, `PaperLib.SetTheory.Ordinal.CocountableMeasure`,
  `PaperLib.SetTheory.Cardinal.UlamMatrix`, and
  `TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic`.

## Coverage & Key Results

| TeX Item / Equation (`imeval.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2410_01427`) |
| :--- | :--- |
| Sec. 2.1 Filtration & setup | `seqPrefixFiltration`, `measurable_seqPrefixFiltration_of_fin` |
| Sec. 2.2 Composite fiber-infimum e-process, Eqs. (1) & (2) | `fiberInfEProcess`, `isEProcess_fiberInfEProcess`, `iSup_integral_stoppedValue_indicator_le_one`, `iSup_measureReal_stoppedValue_indicator_ge_inv_le` |
| Sec. 2.3 Imprecise probability, Eqs. (3)–(7), threshold-7 example | `ProbabilityTheory.lowerProb`, `ProbabilityTheory.upperProb`, `ProbabilityTheory.possChoquetLIntegral`, `ProbabilityTheory.mem_possCredalSet_iff_sublevel`, `exceedanceSevenContour`, `exceedanceSevenContour_evaluations` |
| Sec. 3.1 Definition 1, Eq. (8), vacuous characterization | `IsRegularizer`, `IsAdmissibleRegularizer`, `IsNontrivialRegularizer`, `regularizedEProcess`, `stoppedRegEProcess`, `isRegularizer_iff_le_one_of_dirac_mem`, `not_isNontrivialRegularizer_of_dirac_mem` |
| Sec. 3.2 Proposition 1, Eqs. (9)–(10), Vovk–Wang calibrator | `calibratedRegularizer`, `possChoquetLIntegral_calibratedRegularizer_le_one`, `isRegularizer_possCredalSet_calibratedRegularizer`, `isRegularizer_possCredalSet_vovkWang` |
| Sec. 3.3 Eq. (11), Proposition 2, Eq. (12) | `pullbackPriors`, `pullbackProbMeasures`, `convex_pullbackPriors`, `isClosed_pullbackProbMeasures_of_hasOuterApproxClosed`, `nonempty_pullbackPriors_of_section`, `nonempty_pullbackPriors_of_countable`, `not_isClosed_pullbackProbMeasures_sierpinskiProp`, `not_nonempty_pullbackPriors_cofiniteOmega1`, `upperJointLIntegral`, `upperJointProb`, `upperJointProbReal` |
| Sec. 3.4 Theorem 1, Eqs. (13)–(14), Ramdas–Manole inequality | `upperJointLIntegral_stoppedRegEProcess_le_one`, `upperJointProbReal_stoppedRegEProcess_gt_inv_le`, `upperJointProbReal_stoppedRegEProcess_inv_le`, `measureReal_div_ge_inv_le_mul_integral_of_indepFun` |
| Sec. 3.5 Type I error & confidence sets, Eqs. (15) & (16) | `upperJointProbReal_test_reject_gt_le`, `upperJointProbReal_test_reject_gt_le_min`, `upperJointProbReal_vacuous_test_reject_gt`, `regConfidenceRegion`, `upperJointProbReal_notMem_regConfidenceRegion_le`, `one_sub_le_lowerJointProbReal_mem_regConfidenceRegion`, `iSup_measureReal_notMem_regConfidenceRegion_one_le` |
| Sec. 3.6 Gaussian Savage–Dickey & Gaussian surprise contour | `gaussianSavageDickey`, `gaussianSavageDickey_eq_integral_gaussianReal_div`, `isTestMartingale_gaussianSavageDickey_infinitePi`, `refute_mainTextGaussianSavageDickey`, `gaussianSurpriseContour`, `probToPossContour_gaussianPDFReal_eq`, `possCredalSet_gaussianSurpriseContour_subset` |
| Sec. 4.2 Fixed-sample possibilistic IM (upper probability & validity bounds) | `rankingIMContour`, `relativeProfileLikelihood`, `iSup_measureReal_possUpperProb_rankingIMContour_le`, `iSup_measureReal_one_sub_le_possLowerProb_rankingIMContour` |
| Sec. 4.3 Stopping-nuisance bound, Theorem 2, Corollaries 1 & 2 | `ePossContour`, `ePossUpperProb`, `ePossLowerProb`, `iSup_stoppingTime_measureReal_le_ePossContour`, `iSup_measureReal_ePossUpperProb_le`, `ePossUpperProb_le_iff_le_biInf`, `iSup_measureReal_ePossContour_le`, `exists_mem_ePossUpperProb_le_iff`, `iSup_measureReal_exists_ePossUpperProb_le` |
| Sec. 4.4 Regularized e-possibility contour, Theorem 3, Corollary 3, likelihood principle | `regEPossContour`, `regEPossUpperProb`, `regEPossLowerProb`, `strictRegConfidenceRegion`, `upperJointProbReal_regEPossContour_le`, `upperJointProbReal_exists_regEPossUpperProb_le`, `upperJointProbReal_mem_and_regEPossUpperProb_le`, `regEPoss_eq_of_proportional_likelihood` |
| Sec. 4.5 Median loss-difference e-process | `absLoss`, `lossDiffEProcess`, `integral_exp_neg_mul_le_of_ae_abs_le`, `exists_probMeasure_absLoss_gt_quarter_mgf`, `isEProcess_lossDiffEProcess_of_quad_excess_risk`, `exists_ac_counterexample_median_local_density_eProcess`, `medianSkewContour`, `possLowerProb_medianSkewContour_Ici_zero` |
| Sec. 4.6 Decision assessment, optimal IM action, Gaussian Choquet risk, Theorem 4 (expectation & Decision Ville bounds) | `regIMActionRisk`, `IsOptimalIMAction`, `possChoquetIntegral_gaussianEContour_sq_prefixMean`, `possChoquetIntegral_gaussianEContour_sq_eq_iff`, `actionLossRatio`, `upperJointLIntegral_iSup_actionLossRatio_le_two`, `upperJointLIntegral_iSup_actionLossRatio_sub_one_le_one`, `upperJointProbReal_iSup_actionLossRatio_inv_le`, `exists_fairCoin_counterexample_actionLossRatio` |
| Sec. 5 Ware clinical trial & Zadeh marginalization | `wareCmtContour`, `wareEcmoContour`, `wareJointPriorContour`, `wareBinomEVal`, `wareBinomEVal_min_at_sample_prop`, `upperJointProbReal_extContour_regEPossContour_le`, `upperJointProbReal_exists_extContour_regEPossUpperProb_le` |
| App. A Technical Remarks 1–6 | `pullbackCredal`, `upperJointProbReal_id_pullbackCredal`, `credal_subset_setOf_measureReal_le_upperProb`, `exists_finThree_notMem_credal_forall_measureReal_le_upperProb`, `upperJointLIntegral_vacuous`, `possUpperProb_singleton_le_and_uniform_valid`, `isNormalPossibilityContour_regEPossContour_iff`, `not_isNormalPossibilityContour_regEPossContour_iff_forall_gt_one` |
| App. B Choquet integration | `ProbabilityTheory.possChoquetLIntegral_eq_lintegral_possUpperProb_le`, `ProbabilityTheory.possChoquetLIntegral_indicator_one`, `possChoquetIntegral_gaussianEContour_sq_prefixMean` |
| App. C Non-possibilistic regularizers | `finiteUniversalRegularizer`, `isRegularizer_finiteUniversalRegularizer`, `exists_pmf_eq_of_isAdmissibleRegularizer_singleton`, `iSup_lintegral_contaminationNeighborhood`, `exists_bool_counterexample_contamination_offSupport_bound`, `constOddsLowerProb`, `constOddsUpperProb`, `constOdds_ratio_eq_sq`, `exists_bool_counterexample_constOdds_literal_denom`, `existsUnique_constOdds_root`, `constOddsRootFun_indicator_constOddsUpperProb` |
| App. D Product form & Proposition 3 | `regularizedEProcess_mul`, `stoppedRegEProcess_mul`, `IsSovereignMerger`, `IsREMerging`, `isREMerging_mul`, `not_strictWeaklyDominatesAllEVar`, `exists_finThree_counterexample_reMerging`, `not_strictWeaklyDominatesUnitEVar_of_dirac_mem`, `not_strictWeaklyDominatesUnitEVarAt_of_aemeasurable` |
| App. E Moment & tail contours | `momentPossContour`, `momentCredal_subset_possCredalSet_momentPossContour`, `mem_possCredalSet_momentPossContour_iff`, `exists_mem_possCredalSet_momentPossContour_gt_first_moment`, `momentPossContour_le_of_momentCredal_subset`, `tailPossContour`, `mem_possCredalSet_tailPossContour_iff` |
| App. F Coherence & Theorem 5 | `zero_le_iSup_sum_regEPossUpperProb_sub_indicator`, `HasSureLoss`, `HasOneSidedContraction`, `HasTwoSidedContraction`, `HasUniformDilation`, `upperProb_le_iSup_regEPossUpperProb`, `not_hasOneSidedContraction_regEPoss`, `not_hasTwoSidedContraction_regEPoss`, `not_hasSureLoss_regEPoss` |

## Formalization Notes

### 1. Theorem 4 Expectation Constant (`2` vs. `1`) and Zero-Loss Boundary

- **Source location**: Section 4.6, Theorem 4 (expectation bound display, lines 987–996),
  data-dependent action display (lines 1038–1042), and Appendix G.6 (lines 1710–1739).
- **Analysis**: In Appendix G.6, the case split between $\mathfrak{e}^{\mathrm{reg}}(Z^N, \Theta) > 1$
  and $\mathfrak{e}^{\mathrm{reg}}(Z^N, \Theta) \le 1$ is reversed. When
  $\mathfrak{e}^{\mathrm{reg}}(Z^N, \Theta) \le 1$, the capped contour satisfies
  $\pi_{Z^N}^{\mathfrak{e} \times \rho}(\Theta) = 1 \wedge \mathfrak{e}^{\mathrm{reg}}(Z^N,
  \Theta)^{-1} = 1$, so $\ell_a(\Theta) / \overline{\Pi}_{Z^N}^{\mathfrak{e} \times \rho}(\ell_a)
  \le 1$, which exceeds $\mathfrak{e}^{\mathrm{reg}}(Z^N, \Theta)$ whenever
  $\mathfrak{e}^{\mathrm{reg}}(Z^N, \Theta) < 1$. Pointwise, the ratio is bounded by
  $\max\{1, \mathfrak{e}^{\mathrm{reg}}(Z^N, \Theta)\} \le 1 +
  \mathfrak{e}^{\mathrm{reg}}(Z^N, \Theta)$, yielding sharp upper joint expectation constant $2$.
  Meanwhile, the companion Decision Ville tail bound holds unconditionally at exact
  level $\alpha$ for all $\alpha \in [0, 1]$ because $\alpha \in (0, 1) \implies \alpha^{-1} > 1$,
  where $\max\{1, x\} \ge \alpha^{-1} \iff x \ge \alpha^{-1}$. Rewriting that ratio event as the
  non-strict product $\ell_{\hat{a}(Z^N)}(f(\Omega)) \ge \alpha^{-1}
  \overline{\Pi}_{Z^N}^{\mathfrak{e} \times \rho} \ell_{\hat{a}(Z^N)}$ (line 1041) degenerates to
  $0 \ge 0$ at identically zero loss unless guarded by positive loss/risk or strict inequality.
- **Counterexamples** (`DecisionRisk.lean`):
  `Papers.arxiv_2410_01427.exists_fairCoin_counterexample_actionLossRatio` (fair coin on `Bool`
  with vacuous prior attaining expected ratio $3/2 > 1$),
  `Papers.arxiv_2410_01427.exists_sharpness_family_actionLossRatio` (family attaining
  $2 - \varepsilon \to 2$), and
  `Papers.arxiv_2410_01427.upperJointProbReal_inv_mul_regIMActionRisk_zero_loss_eq_one`.
- **Sharp repairs** (`DecisionRisk.lean`):
  `Papers.arxiv_2410_01427.actionLossRatio_le_max_one`,
  `Papers.arxiv_2410_01427.upperJointLIntegral_iSup_actionLossRatio_le_two`,
  `Papers.arxiv_2410_01427.iSup_lintegral_iSup_actionLossRatio_one_le_two`,
  `Papers.arxiv_2410_01427.upperJointLIntegral_iSup_actionLossRatio_sub_one_le_one`,
  `Papers.arxiv_2410_01427.upperJointLIntegral_iSup_uncappedActionLossRatio_le_one`,
  `Papers.arxiv_2410_01427.upperJointProbReal_iSup_actionLossRatio_inv_le`,
  `Papers.arxiv_2410_01427.upperJointProbReal_actionLossRatio_comp_inv_le`,
  `Papers.arxiv_2410_01427.upperJointProbReal_inv_mul_regIMActionRisk_le`,
  `Papers.arxiv_2410_01427.upperJointProbReal_inv_mul_regIMActionRisk_le_of_risk_pos`, and
  `Papers.arxiv_2410_01427.upperJointProbReal_inv_mul_regIMActionRisk_lt_le`.

### 2. Proposition 2 Weak Closedness and Non-Emptiness Hypotheses

- **Source location**: Section 3.3, Proposition 2 (lines 501–504) and
  Appendix G.2 (lines 1626–1637).
- **Analysis**: Convexity of $\mathscr{R}_{\mathsf{Q}} = \{\mathsf{R} : f_\# \mathsf{R} =
  \mathsf{Q}\}$ holds unconditionally. Weak closedness holds whenever $\{\mathsf{Q}\}$ is weakly
  closed in $\mathcal{P}(\mathbb{T})$ (including all pseudo-metrizable Borel spaces via
  `HasOuterApproxClosed`), whereas on non-$T_1$ Borel spaces such as Sierpiński `Prop`, the weak
  topology on $\mathcal{P}(\mathbb{T})$ is indiscrete and $\{\delta_{\mathrm{true}}\}$ is not
  closed. Non-emptiness in Varadarajan (1963, Lemma 2.2) relies on compact metrizable / Radon or
  measurable-section hypotheses; along the continuous Borel bijection from discrete $\omega_1$ to
  cofinite $\omega_1$, the cocountable Borel probability measure vanishes on singletons while by
  Ulam's theorem no countably additive probability measure on discrete $\omega_1$ vanishes on
  singletons, giving $\mathscr{R}_{\mathsf{Q}} = \emptyset$.
- **Counterexamples** (`Pullback.lean`):
  `Papers.arxiv_2410_01427.not_isClosed_pullbackProbMeasures_sierpinskiProp`,
  `Papers.arxiv_2410_01427.exists_borel_continuous_surjective_not_isClosed_pullbackProbMeasures`,
  `Papers.arxiv_2410_01427.pullbackPriors_cofiniteTopology_eq_empty`,
  `Papers.arxiv_2410_01427.pullbackPriors_cofiniteOmega1_eq_empty`,
  `Papers.arxiv_2410_01427.not_nonempty_pullbackPriors_cofiniteOmega1`, and
  `Papers.arxiv_2410_01427.exists_borel_continuous_surjective_not_nonempty_pullbackPriors`.
- **Sharp repairs** (`Pullback.lean`):
  `Papers.arxiv_2410_01427.convex_pullbackPriors`,
  `Papers.arxiv_2410_01427.smul_add_mem_pullbackPriors`,
  `Papers.arxiv_2410_01427.isClosed_pullbackProbMeasures`,
  `Papers.arxiv_2410_01427.isClosed_pullbackProbMeasures_of_t1Space`,
  `Papers.arxiv_2410_01427.isClosed_pullbackProbMeasures_of_hasOuterApproxClosed`,
  `Papers.arxiv_2410_01427.nonempty_pullbackPriors_of_section`,
  `Papers.arxiv_2410_01427.nonempty_pullbackPriors_of_section_ae`, and
  `Papers.arxiv_2410_01427.nonempty_pullbackPriors_of_countable`.

### 3. Proposition 3 Strict Weak Dominance of the Product Merger

- **Source location**: Appendix D.2, dominance definition (lines 1438–1441) and
  Proposition 3 (lines 1450–1493).
- **Analysis**: First, universal quantification over all e-processes in the Appendix D.2
  dominance definition includes $\mathfrak{e} \equiv 0$, for which
  $\{\mathfrak{e}_\Theta(Z) \ge 1\} = \emptyset$, making literal universal strict dominance
  unsatisfiable for every pair $(m, m')$. Second, even restricted to unit-expectation e-variables
  or existential quantification, on a non-singleton convex credal set where $\mathsf{Q}_1 \rho < 1
  = \mathsf{Q}_2 \rho$ and $\mathsf{Q}_2$ vanishes at a point in the support of $\mathsf{Q}_1$, an
  RE-merging function can increase $m(\rho(\theta), e)$ within $\mathsf{Q}_1$'s slack without
  exceeding upper expectation $1$. Dominance of $(r, e) \mapsto r e$ holds unconditionally under
  vacuous priors ($\rho \equiv 1$ with all point masses in $\mathscr{Q}$) and whenever strict
  dominance is witnessed at an attaining prior $\mathsf{Q}_\star \in \mathscr{Q}$ satisfying
  $\int \rho\, \mathrm{d}\mathsf{Q}_\star = 1$ (including every precise prior $\mathscr{Q} =
  \{\mathsf{Q}_\star\}$).
- **Counterexamples** (`REMerging.lean`, `MergingDominance.lean`):
  `Papers.arxiv_2410_01427.not_strictWeaklyDominatesAllEVar` and
  `Papers.arxiv_2410_01427.exists_finThree_counterexample_reMerging`.
- **Sharp repairs** (`REMerging.lean`):
  `Papers.arxiv_2410_01427.not_strictWeaklyDominatesUnitEVar_of_dirac_mem`,
  `Papers.arxiv_2410_01427.not_strictWeaklyDominatesUnitEVarAt_of_aemeasurable`,
  `Papers.arxiv_2410_01427.not_strictWeaklyDominatesUnitEVarAt_of_measurable_one`,
  `Papers.arxiv_2410_01427.not_strictWeaklyDominatesUnitEVarAt_of_measurable_uncurry`,
  `Papers.arxiv_2410_01427.not_strictWeaklyDominatesUnitEVarAt_of_countable`,
  `Papers.arxiv_2410_01427.not_strictWeaklyDominatesUnitEVar_singleton_of_measurable_uncurry`,
  and `Papers.arxiv_2410_01427.not_strictWeaklyDominatesUnitEVar_singleton_of_countable`.

### 4. Section 4.5 Bounded Loss-Difference MGF Constant and Local Median Density

- **Source location**: Section 4.5 (lines 915–921).
- **Analysis**: Because $|L_t(z) - L_\theta(z)| \le |t - \theta|$ confines the loss difference to
  $[-|t - \theta|, |t - \theta|]$ of width $2|t - \theta|$, Hoeffding's subgaussian MGF exponent on
  line 915 is $+\eta^2 (t - \theta)^2 / 2$ rather than $+\eta^2 (t - \theta)^2 / 4$. Furthermore, a
  local lower bound $p_\omega(\theta) \ge \varepsilon > 0$ on the density at the median $\theta$
  alone does not imply global quadratic excess $L^1$ risk on outer modes visited by predictable
  sample-median lag estimators; global quadratic excess risk on the estimator range $S \subseteq
  \Theta$ with $0 \le \eta \le B$ restores the exact test-supermartingale and e-process guarantees.
- **Counterexamples** (`MedianEProcess.lean`):
  `Papers.arxiv_2410_01427.exists_probMeasure_absLoss_gt_quarter_mgf` and
  `Papers.arxiv_2410_01427.exists_ac_counterexample_median_local_density_eProcess`.
- **Sharp repairs** (`MedianEProcess.lean`):
  `Papers.arxiv_2410_01427.integral_exp_neg_mul_le_of_ae_abs_le`,
  `Papers.arxiv_2410_01427.isTestSupermartingale_lossDiffEProcess`,
  `Papers.arxiv_2410_01427.isEProcess_lossDiffEProcess`,
  `Papers.arxiv_2410_01427.isTestSupermartingale_lossDiffEProcess_of_quad_excess_risk`,
  `Papers.arxiv_2410_01427.isEProcess_lossDiffEProcess_of_quad_excess_risk`,
  `Papers.arxiv_2410_01427.isEProcess_lossDiffEProcess_unifNegOneOne`, and
  `Papers.arxiv_2410_01427.exists_nontrivial_lossDiffEProcess_unifNegOneOne`.

### 5. Secondary Formula, Envelope, and Endpoint Clarifications

- **Gaussian Savage–Dickey exponent sign (`imeval.tex` lines 628 & 955 vs. line 1335)**:
  Lines 628 and 955 print the reciprocal $(nv + 1)^{1/2} \exp\{-\frac{n}{2}(\theta - \bar{z}_n)^2 +
  \frac{1}{2}\frac{n}{nv+1}\bar{z}_n^2\}$, refuted for all $v > 0$ in
  `Papers.arxiv_2410_01427.refute_mainTextGaussianSavageDickey`, whereas Appendix B line 1335
  states the exact Bayes factor proved in
  `Papers.arxiv_2410_01427.gaussianSavageDickey_eq_integral_gaussianReal_div`
  (`GaussianSavageDickey.lean`).
- **Walley constant-odds-ratio denominator and contamination off-support ceiling (`imeval.tex`
  Appendix C, lines 1372 & 1375)**:
  Line 1375 prints $1 - \tau \mathsf{Q}_{\mathrm{cen}}(H)$ rather than
  $1 - \tau \mathsf{Q}_{\mathrm{cen}}(H^c)$ in $\overline{\mathsf{Q}}(H)$; refuted in
  `Papers.arxiv_2410_01427.exists_bool_counterexample_constOdds_literal_denom` and repaired in
  `Papers.arxiv_2410_01427.constOddsUpperProb`, `Papers.arxiv_2410_01427.constOdds_ratio_eq_sq`,
  and `Papers.arxiv_2410_01427.constOddsRootFun_indicator_constOddsUpperProb`. Similarly, solving
  $(1 - \varepsilon) m + \varepsilon M \le 1$ on line 1372 yields the sharp off-support ceiling
  $M = \varepsilon^{-1}(1 - (1 - \varepsilon) m)$ rather than $\varepsilon^{-1}(1 - \varepsilon) m$,
  established alongside a `Bool` counterexample in
  `Papers.arxiv_2410_01427.exists_bool_counterexample_contamination_offSupport_bound`
  (`PriorModels.lean`).
- **Event-only vs. gamble-prevision credal recovery (`imeval.tex` Appendix A, Remark 2, Eq. (30),
  line 1263)**:
  Every probability credal set satisfies
  $\mathscr{Q} \subseteq \{\mathsf{Q} : \forall H,\, \mathsf{Q}(H) \le \overline{\mathsf{Q}}(H)\}$
  (`Papers.arxiv_2410_01427.credal_subset_setOf_measureReal_le_upperProb`), and equality holds for
  possibilistic credal sets (`ProbabilityTheory.possCredalSet`), whereas for general closed convex
  credal sets Walley's envelope theorem requires separation over bounded gambles rather than events
  alone (`Papers.arxiv_2410_01427.exists_finThree_notMem_credal_forall_measureReal_le_upperProb`
  in `Pullback.lean`).
- **Markov first-moment contour (`imeval.tex` Appendix E, lines 1502–1503)**:
  The possibility contour $q_K(\theta) = 1 \wedge K |\theta|^{-1}$ characterizes the weak-$L^1$
  Markov tail class $\{\mathsf{Q} : \forall t > K,\, \mathsf{Q}(|\Theta| \ge t) \le K / t\}$
  (`Papers.arxiv_2410_01427.mem_possCredalSet_momentPossContour_iff`), which strictly contains
  $\{\mathsf{Q} : \mathsf{E}^{\mathsf{Q}}|\Theta| \le K\}$
  (`Papers.arxiv_2410_01427.momentCredal_subset_possCredalSet_momentPossContour` and
  `Papers.arxiv_2410_01427.exists_mem_possCredalSet_momentPossContour_gt_first_moment`) and forms
  its tightest possibilistic outer approximation
  (`Papers.arxiv_2410_01427.momentPossContour_le_of_momentCredal_subset` in `PriorModels.lean`).
- **Endpoint and contour normalization conventions (`imeval.tex` lines 310, 923–924, 1137, 1287)**:
  For `exceedanceSevenContour` ($q(\theta) = 0.05 \cdot \mathbf{1}_{\theta \le 7} +
  \mathbf{1}_{\theta > 7}$), $\underline{\mathsf{Q}}((7, \infty)) = 0.95$ whereas proper subsets
  such as $(8, \infty)$ have $\underline{\mathsf{Q}}((8, \infty)) = 0$
  (`Papers.arxiv_2410_01427.exceedanceSevenContour_evaluations`). For `medianSkewContour`,
  $q(0) = 1$ gives $\underline{\mathsf{Q}}([0, \infty)) = 0.95$ and
  $\underline{\mathsf{Q}}((0, \infty)) = 0$
  (`Papers.arxiv_2410_01427.possLowerProb_medianSkewContour_Ici_zero`,
  `Papers.arxiv_2410_01427.possLowerProb_medianSkewContour_Ioi_zero`). For `wareCmtContour`, 50%
  prior confidence in $\Theta_{\mathrm{cmt}} \le 0.3$ is the lower probability
  $\underline{\mathsf{Q}}_{\mathrm{cmt}}(\Theta_{\mathrm{cmt}} \le 0.3) = 0.5$ while
  $\overline{\mathsf{Q}}_{\mathrm{cmt}}(\Theta_{\mathrm{cmt}} \le 0.3) = 1$
  (`Papers.arxiv_2410_01427.possLowerProb_wareCmtContour_Iic`,
  `Papers.arxiv_2410_01427.possUpperProb_wareCmtContour_Iic`). On general parameter spaces,
  $\pi_{z^n}^{\mathfrak{e} \times \rho}$ fails to be normalized iff
  $\inf_\theta \mathfrak{e}^{\mathrm{reg}}(z^n, \theta) > 1$
  (`Papers.arxiv_2410_01427.not_isNormalPossibilityContour_regEPossContour_iff`), which reduces to
  pointwise strict inequality on finite $\mathbb{T}$
  (`Papers.arxiv_2410_01427.not_isNormalPossibilityContour_regEPossContour_iff_forall_gt_one`).
