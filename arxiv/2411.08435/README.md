# Dynamic Programming–Compatible Uncertainty Sets in Robust Markov Decision Processes

Formalization in Lean 4 (`v4.36.0`) of Julien Grand-Clément, Nian Si, and Shengbo Wang, *Dynamic Programming–Compatible Uncertainty Sets in Robust Markov Decision Processes* (`arXiv:2411.08435v1`, `moor_arxiv.tex`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero external axiomatized theorems.

## Formalization Notes

Source paper: Julien Grand-Clément, Nian Si, and Shengbo Wang, *Dynamic Programming–Compatible Uncertainty Sets in Robust Markov Decision Processes*, `arXiv:2411.08435v1`, DOI `https://doi.org/10.1287/moor.2024.0760`, *Mathematics of Operations Research* (`moor_arxiv.tex`).

All items below are verified in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Appendix E, Figure 6 (Counterexample for Strong Duality): `e → f` Arc Reward Label

- **Location**: `moor_arxiv.tex:1068,1074` (`figures/counterexample_duality_gap_a1.pdf`, `figures/counterexample_duality_gap_a2.pdf`).
- **Note**: Both transition diagrams draw the arc `e → f` with the label `1; 1` (transition probability `1`, instantaneous reward `1`) rather than `1; 0` (transition probability `1`, instantaneous reward `0`).
- **Mathematical impact**: Under the literal `1; 1` reward label (`Papers.arxiv_2411_08435.literalFig6Reward`), the paths `a → b → d → f` and `a → c → e → f` cancel the `ξ(1 - ξ)` concavity term in the discounted value (`Papers.arxiv_2411_08435.rmdpNominalValue_literalFig6`), so maximin and minimax both equal `5 / 16` (`5 / 32` under `(1 - γ)`-normalization) and strong duality holds:
  - `Papers.arxiv_2411_08435.literalFig6_maximin_eq`
  - `Papers.arxiv_2411_08435.literalFig6_minimax_eq`
  - `Papers.arxiv_2411_08435.literalFig6_strong_duality_holds`
- **Resolution**: Assigning reward `1` only to `d → f` and `g → g` (`e → f: 1; 0`, formalized by `Papers.arxiv_2411_08435.dualityGapReward`) recovers the paper's stated closed-form `R(β, ξ)` on `moor_arxiv.tex:1083` and the strict duality gap in Proposition 5 (`Papers.arxiv_2411_08435.dualityGap_normalized_maximin_lt_minimax` and `Papers.arxiv_2411_08435.dualityGap_maximin_lt_minimax`).

### 2. Appendix E, Proposition 5 (Duality Gap): `(1 - γ)` Normalization of `R(β, ξ)`

- **Location**: `moor_arxiv.tex:1083,1091–1092`.
- **Note**: For `γ = 1 / 2`, the formula `R(β, ξ) = (1 / 4) * (ξ * (1 - ξ) + (1 / 4) * (β * ξ + (1 - β) * (1 - ξ)))` (`moor_arxiv.tex:1083`) and the Proposition 5 values `1 / 32 < 1 / 16` (`moor_arxiv.tex:1091–1092`) represent the `(1 - γ)`-normalized return `(1 - γ) * v_a^{π, P}` (matching the convention `(1 - γ) R(π, P)` used in Appendix G, `moor_arxiv.tex:1160`), whereas the unnormalized discounted return `v_a^{π, P}` defined in equation `(2)` (`moor_arxiv.tex:196`) equals `2 * R(β, ξ)`, giving maximin `1 / 16` and minimax `1 / 8`.
- **Resolution**: The formalization proves both the `(1 - γ)`-normalized results (`Papers.arxiv_2411_08435.dualityGapNormalizedReturn_eq`, `Papers.arxiv_2411_08435.dualityGap_normalized_maximin_eq`, `Papers.arxiv_2411_08435.dualityGap_normalized_minimax_eq`, `Papers.arxiv_2411_08435.dualityGap_normalized_maximin_lt_minimax`) and the unnormalized `ProbabilityTheory.rmdpNominalValue` results (`Papers.arxiv_2411_08435.rmdpNominalValue_dualityGap`, `Papers.arxiv_2411_08435.dualityGap_maximin_eq`, `Papers.arxiv_2411_08435.dualityGap_minimax_eq`, `Papers.arxiv_2411_08435.dualityGap_maximin_lt_minimax`).

### 3. Appendix G, Proof of Proposition 7 (Optimal Policy Depends on Initial Distribution): Minimizer Sign and Boundary `β = 1 / 6`

- **Location**: `moor_arxiv.tex:1190–1191`.
- **Note**:
  1. Line `1190` writes the unconstrained minimizer of `p ↦ 1 + p * (β - 3 / 2) + p ^ 2 * (1 - 2 * β)` for `β ≤ 1 / 2` as `p* = (3 / 2 - β) / (2 * (2 * β - 1))`, negating the denominator `2 * (1 - 2 * β)` (and at the endpoint `β = 1 / 2`, where `1 - 2 * β = 0`, the function degenerates to linear `1 - p` already covered by the `β ≥ 1 / 2` case). The true quadratic vertex for `β < 1 / 2` is `p*(β) = (3 / 2 - β) / (2 * (1 - 2 * β))`, which satisfies `p* > 0` and matches lines `1191` and `1197`.
  2. Line `1191` writes `p* ≤ 1 ⇔ β < 1 / 6`, omitting the boundary equality `p*(1 / 6) = 1` at `β = 1 / 6`.
- **Resolution**: Using `p*(β) = (3 / 2 - β) / (2 * (1 - 2 * β))` for `β ≤ 1 / 6`, the formalization verifies the worst-case value across both closed intervals `β ∈ [1 / 6, 1]` (`Papers.arxiv_2411_08435.sInf_piOptDep_state_a_of_one_sixth_le`) and `β ∈ [0, 1 / 6]` (`Papers.arxiv_2411_08435.sInf_piOptDep_state_a_of_le_one_sixth`), proving every item of Proposition 7 (`Papers.arxiv_2411_08435.piOptDep_hist_maximin_state_a`, `Papers.arxiv_2411_08435.piOptDep_stationary_maximin_state_a`, `Papers.arxiv_2411_08435.piOptDep_no_stationary_optimal_both`, and `Papers.arxiv_2411_08435.exists_fiveState_rmdp_stationary_opt_policy_depends_on_initial_state`).

## Source & Attribution

- **Title**: *Dynamic Programming–Compatible Uncertainty Sets in Robust Markov Decision Processes*
- **Author(s)**: Julien Grand-Clément, Nian Si, Shengbo Wang
- **Copyright**: Copyright © 2026 Julien Grand-Clément, Nian Si, Shengbo Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08435v1 (`arXiv:2411.08435v1`); DOI: https://doi.org/10.1287/moor.2024.0760; Mathematics of Operations Research
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Complete coverage**: All definitions (`Definitions 1–5`), `Assumption 1`, `Lemmas 1–5`, `Propositions 1–7`, `Theorems 1–10`, `Corollary 1`, `Examples 1–3`, `Remarks 2–4`, the finite-state inclusion hierarchy (`Figure 4`), and the Appendix E and Appendix G counterexamples (`Figures 6–7`) from `moor_arxiv.tex` are formalized cleanly over canonical finite-state discounted RMDP definitions in `PaperLib.Probability.Decision.RobustMDP`.
- **Axioms**: Every declaration across `Papers.arxiv_2411_08435` and `PaperLib.Probability.Decision.RobustMDP` uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source discrepancies**: Three minor source discrepancies in Appendix E (`Figure 6` arc label and `(1 - γ)` return normalization) and Appendix G (`Proposition 7` quadratic vertex denominator sign and `β = 1 / 6` boundary) are documented and verified in Lean in `## Formalization Notes`.
- **Prose context**: `Remark 1` (average-return RMDPs) discusses unichain average-return Bellman equations as future work, and `Section 5` / `Appendix C` contain informal complexity commentary referencing external optimization literature; all mathematical definitions, theorems, lemmas, propositions, corollaries, and examples are formalized in Lean 4.

## Module Architecture

### Reusable Finite-State RMDP Theory (`PaperLib.Probability.Decision.RobustMDP`)

- `PaperLib.Probability.Decision.RobustMDP.Basic` — Stationary and deterministic policies (`IsStationaryPolicy`, `stationaryPolicySet`, `detStationaryPolicy`), MDP transition kernels (`IsMDPTransitionKernel`, `IsMDPKernelSet`), state-action vs general rewards (`stateActionReward`, `IsStateActionReward`), `s`-/(`s, a`)-marginals and rectangularity (`IsSRectangular`, `IsSARectangular`, `IsRRectangular`), and rectangular extensions (`sRectExt`, `saRectExt`).
- `PaperLib.Probability.Decision.RobustMDP.Bellman` — Contraction operators `rmdpNominalBellmanOp`, `rmdpSBellmanOp`, `rmdpSABellmanOp`, `rmdpSOptBellmanOp`, `rmdpSAOptBellmanOp` and fixed-point value functions `rmdpNominalValue`, `rmdpSValue`, `rmdpSAValue`, `rmdpSOptValue`, `rmdpSAOptValue`, value ordering, and Banach convergence.
- `PaperLib.Probability.Decision.RobustMDP.Compatibility` — Strong/weak `s`- and `(s, a)`-DP-compatibility (`IsStronglySDPCompatible`, `IsStronglySADPCompatible`, `IsWeaklySDPCompatible`, `IsWeaklySADPCompatible`), simultaneous solvability properties (`HasStrongSSSP`, `HasStrongSASSP`, `HasWeakSSSP`, `HasWeakSASSP`), TFAE characterizations, and convex-compact rectangularity theorems via Straszewicz's exposed-point theorem.
- `PaperLib.Probability.Decision.RobustMDP.History` — History-dependent policies and adversaries (`IsHistPolicy`, `IsHistAdversary`), trajectory measures (`rmdpTrajLaw`, `rmdpHistValue`), reduction of MDPs with fixed kernel to stationary policies, and history-adversary collapse theorems.
- `PaperLib.Probability.Decision.RobustMDP.Duality` — Sion minimax strong duality for `T`, stationary and deterministic optimal policy existence independent of initial distribution, generalized / `(s + r)`- / generalized `r`-rectangularity (`IsGeneralizedRectangular`, `IsSPlusRRectangular`, `IsGeneralizedRRectangular`), operator-range characterizations, a posteriori value-iteration error bounds, and finite-state sharpness witnesses.

### Paper Formalization (`Papers/arxiv_2411_08435.lean`)

- `Papers.arxiv_2411_08435.Preliminaries` — Section 2 & Appendix B: expected returns, optimistic evaluation (`Remark 2`), contraction iteration, value ordering (`Lemma 5`), rectangular extensions (`Lemma 1`), strong DP-compatibility definitions (`Definition 1`), corner cases, and downward compatibility (`Proposition 1`).
- `Papers.arxiv_2411_08435.StrongCompatibility` — Section 3 & Appendix A: strong `s`- and `(s, a)`-SSP/DP-compatibility equivalences (`Theorems 1, 3`), five-point nonconvex non-rectangular witness (`Example 1`), convex-compact rectangularity theorems (`Theorems 2, 4`), and downward implications (`Figure 1`).
- `Papers.arxiv_2411_08435.WeakCompatibility` — Sections 4.1, 4.1.1, 4.2, 5 & Appendices C, D, F: `Assumption 1`, `Definition 2`, weak `s`- and `(s, a)`-DP-compatibility (`Theorems 5, 10`), a posteriori VI stopping bounds (`Appendix C`), maximin reduction, strong duality, and stationary/deterministic optimal policies (`Theorems 6–7`, `Corollary 1`, `Lemma 2`, `Propositions 2, 4`), finite-horizon Markovian reduction (`Remark 3`), history-dependent equivalence (`Theorems 8–9`), and operator-feasibility characterizations (`Section 5`, `Figure 5`).
- `Papers.arxiv_2411_08435.GeneralizedModels` — Sections 4.1.2, 4.2: generalized, `(s + r)`-, and generalized `r`-rectangularity (`Definitions 3–5`), compatibility and inclusion lemmas (`Proposition 3`, `Lemmas 3–4`), convexity remarks, and `Example 2` (`Figure 2`, `exSPlusRSet`).
- `Papers.arxiv_2411_08435.GeneralizedRectExample` — Section 4.1.2 `Example 3` (`Figure 3`, `exGenRectSet`).
- `Papers.arxiv_2411_08435.InclusionHierarchy` — Section 4.2 `Figure 4` strict inclusion and cross-branch separation hierarchy (`recModel_strict_hierarchy`) and `Remark 4` (`IsXiEtaRectangular`, `xiEtaWitnessSet`).
- `Papers.arxiv_2411_08435.Counterexamples` — Appendix E `Figure 6` & `Proposition 5` strong-duality counterexample (`dualityGapUncertaintySet`) together with literal-Figure-6 edge-label verification (`literalFig6_strong_duality_holds`).
- `Papers.arxiv_2411_08435.TrajectoryUnrolling` — Trajectory unrolling, absorbing-state evaluation, two-point/point-mass distributions, and affine set helpers for Appendix G.
- `Papers.arxiv_2411_08435.InitialStateDependence` — Appendix G `Proposition 6` (six-state initial-state dependence of stationary optimal policy existence, `statOptMuUncertaintySet`).
- `Papers.arxiv_2411_08435.FiveStateInitialDependence` — Appendix G `Proposition 7` & `Figure 7` (five-state initial-state dependence of stationary optimal policies, `piOptDepUncertaintySet`).

## Source Correspondence

| Source Reference (`moor_arxiv.tex`) | Formal Lean Declaration(s) |
|:--- |:--- |
| Sec. 2, Eqs. (2.1)–(2.4), `rmdpHistValue`, `T^π_P` | `ProbabilityTheory.rmdpHistValue`, `ProbabilityTheory.rmdpNominalBellmanOp`, `ProbabilityTheory.rmdpNominalValue`, `Papers.arxiv_2411_08435.rmdpExpectedReturn`, `Papers.arxiv_2411_08435.rmdpHistExpectedReturn`, `Papers.arxiv_2411_08435.exists_isMinOn_rmdpExpectedReturn` |
| Sec. 2, Rectangular sets & extensions | `ProbabilityTheory.saMarginal`, `ProbabilityTheory.sMarginal`, `ProbabilityTheory.saRectExt`, `ProbabilityTheory.sRectExt`, `ProbabilityTheory.IsSARectangular`, `ProbabilityTheory.IsSRectangular`, `ProbabilityTheory.IsRRectangular`, `Papers.arxiv_2411_08435.rectangular_extension_chain`, `Papers.arxiv_2411_08435.isRRectangular_of_isSARectangular` |
| Sec. 2 & App. B, Eq. (2.12) & Lemma 5 (`lem:ordering u's`) | `Papers.arxiv_2411_08435.ordering_value_functions`, `Papers.arxiv_2411_08435.ordering_expected_returns`, `Papers.arxiv_2411_08435.expected_return_sandwich` |
| Sec. 2, Lemma 1 (`lem:u pi solves PE on s-rec extension`) | `Papers.arxiv_2411_08435.sum_mul_rmdpSValue_eq_sInf_rmdpExpectedReturn_sRectExt`, `Papers.arxiv_2411_08435.sum_mul_rmdpSAValue_eq_sInf_rmdpExpectedReturn_saRectExt`, `Papers.arxiv_2411_08435.exists_rmdpExpectedReturn_eq_rmdpSValue_sRectExt_of_isCompact`, `Papers.arxiv_2411_08435.exists_rmdpExpectedReturn_eq_rmdpSAValue_saRectExt_of_isCompact` |
| Sec. 2, Definition 1 (`def:compatibility`) & corner cases | `ProbabilityTheory.IsStronglySDPCompatible`, `ProbabilityTheory.IsStronglySADPCompatible`, `Papers.arxiv_2411_08435.isStronglySDPCompatible_iff_rmdpExpectedReturn`, `Papers.arxiv_2411_08435.isStronglySADPCompatible_iff_rmdpExpectedReturn`, `Papers.arxiv_2411_08435.sInf_rmdpExpectedReturn_zero_reward`, `Papers.arxiv_2411_08435.sInf_rmdpExpectedReturn_discount_zero_of_isStateActionReward` |
| Sec. 2, Proposition 1 (`prop:sa tractable are s tractable`) | `Papers.arxiv_2411_08435.isStronglySDPCompatible_of_isStronglySADPCompatible`, `ProbabilityTheory.rmdpSAValue_eq_rmdpSValue_of_isStronglySADPCompatible` |
| Sec. 2, Remark 2 (optimistic RMDPs) | `Papers.arxiv_2411_08435.optimistic_policy_evaluation_eq_neg_sInf`, `Papers.arxiv_2411_08435.optimistic_hist_mdp_eq_sup_neg_sInf`, `Papers.arxiv_2411_08435.sSup_rmdpExpectedReturn_of_isStronglySDPCompatible`, `Papers.arxiv_2411_08435.sSup_rmdpExpectedReturn_of_isStronglySADPCompatible` |
| Sec. 3, Theorem 1 (`th:adv DPP, feasible upi, adv SSP equivalent - rsas' - srec`) | `Papers.arxiv_2411_08435.s_dp_compatibility_tfae`, `Papers.arxiv_2411_08435.isStronglySDPCompatible_iff_feasible_rmdpSValue`, `Papers.arxiv_2411_08435.feasible_rmdpSValue_iff_hasStrongSSSP`, `Papers.arxiv_2411_08435.isStronglySDPCompatible_iff_hasStrongSSSP` |
| Sec. 3, Example 1 (`ex:non s-rec satisfy ssp rsas'`) | `Papers.arxiv_2411_08435.nonConvexSSPWitnessSet`, `Papers.arxiv_2411_08435.not_convex_nonConvexSSPWitnessSet`, `Papers.arxiv_2411_08435.not_isSRectangular_nonConvexSSPWitnessSet`, `Papers.arxiv_2411_08435.hasStrongSSSP_nonConvexSSPWitnessSet`, `Papers.arxiv_2411_08435.isStronglySDPCompatible_nonConvexSSPWitnessSet` |
| Sec. 3, Theorem 2 (`th:reformulation adv ssp rsas' - srec`) | `Papers.arxiv_2411_08435.strong_s_ssp_iff_s_rectangular_of_convex_compact`, `Papers.arxiv_2411_08435.strongly_s_dp_compatible_iff_s_rectangular_of_convex_compact` |
| Sec. 3 & App. A, Theorem 3 (`th:adv DPP, feasible upi, adv SSP equivalent - rsas' - sarec`) | `Papers.arxiv_2411_08435.sa_dp_compatibility_tfae`, `Papers.arxiv_2411_08435.isStronglySADPCompatible_iff_feasible_rmdpSAValue`, `Papers.arxiv_2411_08435.feasible_rmdpSAValue_iff_hasStrongSASSP`, `Papers.arxiv_2411_08435.isStronglySADPCompatible_iff_hasStrongSASSP` |
| Sec. 3 & App. A, Theorem 4 (`th:reformulation adv ssp rsas' - sarec`) & Figure 1 | `Papers.arxiv_2411_08435.strong_sa_ssp_iff_sa_rectangular_of_convex_compact`, `Papers.arxiv_2411_08435.strongly_sa_dp_compatible_iff_sa_rectangular_of_convex_compact`, `Papers.arxiv_2411_08435.rmdpSAValue_eq_rmdpSValue_of_feasible`, `Papers.arxiv_2411_08435.feasible_rmdpSValue_of_feasible_rmdpSAValue` |
| Sec. 4, Assumption 1 (`assumption:rewards`) & Definition 2 (`def:weak tractability`) | `Papers.arxiv_2411_08435.rewardIndepOfNextState_iff`, `Papers.arxiv_2411_08435.isWeaklySDPCompatible_iff_isStateActionReward`, `Papers.arxiv_2411_08435.isWeaklySADPCompatible_iff_isStateActionReward` |
| Sec. 4.1, Theorem 5 (`th:adv DPP, feasible upi, adv SSP equivalent - rsa - srec`) | `Papers.arxiv_2411_08435.weak_s_dp_compatibility_tfae`, `Papers.arxiv_2411_08435.isWeaklySDPCompatible_iff_hasWeakSSSP`, `Papers.arxiv_2411_08435.sInf_rmdpExpectedReturn_eq_sRectExt_of_isWeaklySDPCompatible` |
| App. C, Value iteration stopping bounds | `Papers.arxiv_2411_08435.aposteriori_stopping_bound_contractingWith`, `Papers.arxiv_2411_08435.exists_iterate_dist_le_eps`, `Papers.arxiv_2411_08435.norm_iterate_succ_rmdpSBellmanOp_sub_rmdpSValue_le_eps`, `Papers.arxiv_2411_08435.norm_iterate_succ_rmdpSOptBellmanOp_sub_rmdpSOptValue_le_eps` |
| Sec. 4.1.1, Theorem 6 (`th:solving max min`) & Corollary 1 (`cor: adv dpp implies max min opt independent of mu`) | `Papers.arxiv_2411_08435.maxmin_stationary_eq_sum_mul_rmdpSOptValue_of_isWeaklySDPCompatible`, `Papers.arxiv_2411_08435.stationaryPolicy_optimal_of_rmdpSValue_eq_rmdpSOptValue_of_isWeaklySDPCompatible`, `Papers.arxiv_2411_08435.exists_stationaryPolicy_maxmin_optimal_forall_probDist_of_isWeaklySDPCompatible` |
| Sec. 4.1.1 & App. D, Theorem 7, Lemma 2, Proposition 2 | `Papers.arxiv_2411_08435.exists_stationary_optimal_of_isWeaklySDPCompatible`, `Papers.arxiv_2411_08435.stationary_optimal_of_strong_duality`, `Papers.arxiv_2411_08435.strong_duality_of_isWeaklySDPCompatible` |
| Sec. 4.1.1, Remark 3 (`rmk:finite horizon`) | `Papers.arxiv_2411_08435.finiteHorizonValue`, `Papers.arxiv_2411_08435.finiteHorizonValue_eq_rmdpHistValue_augmented`, `Papers.arxiv_2411_08435.hasWeakSSSP_augMarkovKernelSet`, `Papers.arxiv_2411_08435.isWeaklySDPCompatible_augMarkovKernelSet` |
| Sec. 4.1.1, Theorems 8 & 9 (`th:stationary vs history dependent adversaries`, `th:sup inf sup min`) | `Papers.arxiv_2411_08435.sInf_histAdversarySet_eq_sInf_stationary_of_isWeaklySDPCompatible`, `Papers.arxiv_2411_08435.exists_eq_sInf_histAdversarySet_of_isWeaklySDPCompatible`, `Papers.arxiv_2411_08435.sSup_histPolicySet_sInf_histAdversarySet_eq_stationary_of_isWeaklySDPCompatible` |
| Sec. 4.1.2, Definitions 3–4, Proposition 3, Lemmas 3–4 & convexity remark | `ProbabilityTheory.IsGeneralizedRectangular`, `ProbabilityTheory.IsSPlusRRectangular`, `Papers.arxiv_2411_08435.generalizedRectangular_weakly_s_dp_compatible`, `Papers.arxiv_2411_08435.isGeneralizedRectangular_of_isSRectangular`, `Papers.arxiv_2411_08435.isGeneralizedRectangular_of_isRRectangular`, `Papers.arxiv_2411_08435.isSPlusRRectangular_of_isRRectangular`, `Papers.arxiv_2411_08435.isSPlusRRectangular_of_isSRectangular`, `Papers.arxiv_2411_08435.isGeneralizedRectangular_of_isSPlusRRectangular`, `Papers.arxiv_2411_08435.convex_sPlusRRectSet_of_convex`, `Papers.arxiv_2411_08435.exists_not_convex_isGeneralizedRectangular_convex_components` |
| Sec. 4.1.2, Example 2 & Figure 2 (`ex:(s+r)-rectangular`) | `Papers.arxiv_2411_08435.exSPlusRSet`, `Papers.arxiv_2411_08435.isSPlusRRectangular_exSPlusRSet`, `Papers.arxiv_2411_08435.not_isSRectangular_exSPlusRSet`, `Papers.arxiv_2411_08435.not_isWeaklySADPCompatible_exSPlusRSet`, `Papers.arxiv_2411_08435.not_isRRectangular_exSPlusRSet`, `Papers.arxiv_2411_08435.not_isGeneralizedRRectangular_exSPlusRSet` |
| Sec. 4.1.2, Example 3 & Figure 3 (`ex:part 2 generalization 2`) | `Papers.arxiv_2411_08435.exGenRectSet`, `Papers.arxiv_2411_08435.isGeneralizedRectangular_exGenRectSet`, `Papers.arxiv_2411_08435.isWeaklySDPCompatible_exGenRectSet`, `Papers.arxiv_2411_08435.not_isSRectangular_exGenRectSet`, `Papers.arxiv_2411_08435.not_isSPlusRRectangular_exGenRectSet`, `Papers.arxiv_2411_08435.not_isWeaklySADPCompatible_exGenRectSet` |
| Sec. 4.1.2, Remark 4 (`(ξ, η)`-rectangularity) | `Papers.arxiv_2411_08435.IsXiEtaRectangular`, `Papers.arxiv_2411_08435.xiEtaWitnessSet`, `Papers.arxiv_2411_08435.isXiEtaRectangular_xiEtaWitnessSet`, `Papers.arxiv_2411_08435.not_hasWeakSSSP_xiEtaWitnessSet`, `Papers.arxiv_2411_08435.not_isGeneralizedRectangular_xiEtaWitnessSet` |
| Sec. 4.2 & App. F, Theorem 10, Proposition 4, Definition 5 | `Papers.arxiv_2411_08435.weak_sa_dp_compatibility_tfae`, `Papers.arxiv_2411_08435.exists_detStationaryPolicy_optimal_forall_probDist_of_isWeaklySADPCompatible`, `ProbabilityTheory.IsGeneralizedRRectangular`, `Papers.arxiv_2411_08435.generalizedRRectangular_weakly_sa_dp_compatible`, `Papers.arxiv_2411_08435.rRectangular_weakly_sa_dp_compatible` |
| Sec. 4.2 & Sec. 5, Figures 4–5 & operator feasibility | `Papers.arxiv_2411_08435.recModel_strict_hierarchy`, `Papers.arxiv_2411_08435.hasWeakSSSP_iff_rmdpSBellmanOp_mem_range`, `Papers.arxiv_2411_08435.hasWeakSASSP_iff_rmdpSABellmanOp_mem_range` |
| App. E, Figure 6 & Proposition 5 (`prop:duality gap`) | `Papers.arxiv_2411_08435.dualityGapUncertaintySet`, `Papers.arxiv_2411_08435.dualityGap_normalized_maximin_lt_minimax`, `Papers.arxiv_2411_08435.dualityGap_maximin_lt_minimax`, `Papers.arxiv_2411_08435.literalFig6_strong_duality_holds`, `Papers.arxiv_2411_08435.not_hasWeakSSSP_dualityGapUncertaintySet` |
| App. G, Proposition 6 (`prop:existence of stat opt pol depend on mu`) | `Papers.arxiv_2411_08435.statOptMuUncertaintySet`, `Papers.arxiv_2411_08435.statOptMu_no_stationary_optimal_state_zero`, `Papers.arxiv_2411_08435.statOptMu_opt_state_three_iff`, `Papers.arxiv_2411_08435.exists_sixState_rmdp_stationary_opt_depends_on_initial_state` |
| App. G, Proposition 7 & Figure 7 (`prop:piopt depends on mu`) | `Papers.arxiv_2411_08435.piOptDepUncertaintySet`, `Papers.arxiv_2411_08435.piOptDep_opt_stationary_state_b_iff`, `Papers.arxiv_2411_08435.piOptDep_opt_stationary_state_a_iff`, `Papers.arxiv_2411_08435.piOptDep_no_stationary_optimal_both`, `Papers.arxiv_2411_08435.exists_fiveState_rmdp_stationary_opt_policy_depends_on_initial_state` |

## Verification

```bash
lake build PaperLib.Probability.Decision.RobustMDP.{Basic,Bellman,Compatibility,History,Duality}
lake exe runLinter --no-build PaperLib.Probability.Decision.RobustMDP.{Basic,Bellman,Compatibility,History,Duality}
lake exe module-system Papers.arxiv_2411_08435 PaperLib.Probability.Decision.RobustMDP.{Basic,Bellman,Compatibility,History,Duality}
lake exe axioms --module Papers.arxiv_2411_08435
```
