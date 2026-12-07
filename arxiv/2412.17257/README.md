# Asymptotically Optimal Distributionally Robust Solutions through Forecasting and Operations Decentralization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yue Lin, Daniel Zhuoyu Long, Viet Anh Nguyen, and Jin Qi, *"Asymptotically Optimal Distributionally Robust Solutions through Forecasting and Operations Decentralization"* (`arXiv:2412.17257`).

## Formalization Notes

The notes below record mathematical statement and proof-step discrepancies identified in `main.tex` (`arXiv:2412.17257`, submitted 2024-12-22) during formalization in Lean 4, together with compiling Lean counterexamples and amended statements.

### Substantive Discrepancies (with Lean Counterexamples & Repairs)

#### 1. Standard risk coefficient of mean-semideviation risk (`Table 1`, `main.tex:193-198`)

- **Source statement**: For the mean-semideviation risk measure
  $$\varrho_{\mathbb{P}}(\ell(\tilde d)) = \mathbb{E}_{\mathbb{P}}[\ell(\tilde d)] + \lambda\,\mathbb{E}_{\mathbb{P}}\big[\big(\ell(\tilde d) - \mathbb{E}_{\mathbb{P}}[\ell(\tilde d)]\big)_+^{\beta}\big]^{1/\beta}$$
  with parameters $\lambda \in [0, 1]$ and $\beta \in [1, 2]$, Table 1 lists the standard risk coefficient as $\alpha = \lambda$.
- **Note**: On zero-mean, unit-variance random variables $\tilde Z$, the $L^\beta$-semideviation bound satisfies $\mathbb{E}[\tilde Z_+^\beta]^{1/\beta} \le 2^{(\beta - 2)/\beta}$, with equality only at $\beta = 2$ (in the limit $q \downarrow 0$ of standardized Bernoulli laws) and $\mathbb{E}[\tilde Z_+] = 1/2$ at $\beta = 1$. Consequently, for $N_d > 0$ and $\lambda \in (0, 1]$, we have $\alpha = \lambda$ at $\beta = 2$, whereas $\alpha \le \lambda \cdot 2^{(\beta - 2)/\beta} < \lambda$ strictly for all $\beta \in [1, 2)$ (and $\alpha = \lambda / 2$ at $\beta = 1$).
- **Lean counterexample**: `Papers.arxiv_2412_17257.standardRiskCoeff_meanSemideviation_one_one_ne_one` in `RiskExamples.lean` (`standardRiskCoeff (meanSemideviationRisk 1 1) ≠ 1` for `0 < Nd`; more generally `standardRiskCoeff_meanSemideviation_lt_of_lt_two`).
- **Amended Lean statements**: `standardRiskCoeff_meanSemideviation_le` ($\alpha \le \lambda$), `standardRiskCoeff_meanSemideviation_two` ($\alpha = \lambda$ when $\beta = 2$), `standardRiskCoeff_meanSemideviation_one` ($\alpha = \lambda / 2$ when $\beta = 1$), and `standardRiskCoeff_meanSemideviation_lt_of_lt_two` ($\alpha < \lambda$ on $\lambda \in (0, 1], \beta \in [1, 2)$). Note that the asymptotic optimality results (Theorems 1 and 2) depend only on $\alpha < \infty$ and remain completely unaffected.

#### 2. TLDR feasibility equivalence (`Proposition 2`, `prop:HU`, `main.tex:395-401`, `805-830`)

- **Source statement**: For nonnegative matrices $A, H$ and fixed $x \in \mathbb{R}_+^{N_x}$, Proposition 2 states that $\mathbf{y}: d \mapsto \min\{v, Ud\}$ is feasible ($\mathbf{y}(d) \ge 0$, $A\mathbf{y}(d) \le x$, $H\mathbf{y}(d) \le d$ for all $d \ge 0$) if and only if $(v, U) \in \mathbb{R}_+^{N_y} \times \mathbb{R}_+^{N_y \times N_d}$ satisfies $Av \le x$ and $HU \le I$.
- **Note**: While sufficiency ("if") always holds, the unconstrained converse ("only if") fails whenever some coordinate satisfies $v_j = 0$ (which forces $\mathbf{y}_j \equiv 0$ regardless of row $U_j$, allowing $HU \not\le I$) or some row satisfies $U_j = 0$ (which forces $\mathbf{y}_j \equiv 0$ regardless of $v_j$, allowing $Av \not\le x$). Although the proof (`main.tex:816-817`) assumes in prose that $v_j$ and $U_j$ are nonzero for all $j$, that hypothesis is omitted from the theorem statement.
- **Lean counterexamples**: `prop_HU_naive_converse_counterexample_v_pos_U_zero` ($v = ![2], U = 0, x = ![1], A = H = 1$) and `prop_HU_naive_converse_counterexample_v_zero_U_pos` ($v = 0, U = 2 I, x = ![1], A = H = 1$) in `MomentSetup.lean`.
- **Amended Lean statements**: `tldrFeasible_canonicalZero_of_forall_secondStageFeasible` (zeroing any row $j$ with $v_j = 0$ or $U_j = 0$ yields an equivalent policy satisfying `tldrFeasible`) and `tldrFeasible_of_forall_secondStageFeasible` (exact equivalence under $\forall j, 0 < v_j$ and $\forall j, \exists k, U_{jk} \ne 0$).

#### 3. Dual attainment in the SOCP reformulation (`Proposition 6`, `prop:wc-dual`, `eq:risk-reformulation`, `main.tex:559-571`, `1066-1120`)

- **Source statement**: Under Assumption 2 and $H = I$, Eq. `eq:risk-reformulation` states that the worst-case expected TLDR loss equals the minimum (`\min`) of the dual second-order cone program.
- **Note**: Strong duality holds at the value level ($\sup = \inf$) for all nonnegative $(\mu, \sigma, p, v)$, including boundary cases with $\sigma_i = 0$. However, when $\sigma_i = 0$ and $\mu_i = v_i > 0$ with $p_i > 0$, Slater's condition fails and the dual infimum is not attained: dual feasible points require $s_i > 0$ and approach the optimal value $-p_i v_i$ only as $s_i \to +\infty$.
- **Lean counterexample**: `socp_dual_not_attained_counterexample` in `SOCPAndApplications.lean` (at $N = 1, \mu = ![1], \sigma = ![0], p = ![1], v = ![1]$, the dual `sInf` equals $-1$, yet no dual feasible tuple achieves objective $\le -1$).
- **Amended Lean statement**: `wc_expected_loss_eq_sInf_socp` in `SOCPAndApplications.lean`, expressing the reformulation cleanly with `sInf`.

#### 4. Optimal TLDR parameter ordering in the proofs of Propositions 3 and 8 (`main.tex:900, 1350`)

- **Source statement**: In the proofs of Proposition 3 (`main.tex:900`) and Proposition 8 (`main.tex:1350`), the text asserts that any optimal solution $(v_{\varsigma,\tau}^{(k)}, U_{\varsigma,\tau}^{(k)})$ to $\bar V_{\varsigma,\tau}$ must satisfy $v_{\varsigma,\tau}^{(k)} \le U_{\varsigma,\tau}^{(k)} d_h$, arguing that otherwise $(U_{\varsigma,\tau}^{(k)} d_h, U_{\varsigma,\tau}^{(k)})$ is feasible with strictly smaller objective.
- **Note**: Optimality does not force $v \le U d_h$: on coordinates where $p_j = 0$ (or when the risk measure is insensitive to a branch), $v_j > (U d_h)_j$ can persist at optimality; furthermore, replacing $v$ wholesale by $U d_h$ on coordinates where $v_j < (U d_h)_j$ can violate the first-stage capacity constraint $A v \le x$, rendering $(U d_h, U)$ infeasible.
- **Lean counterexample**: `tldrBar_optimal_not_forced_le_high_counterexample` in `MomentOptimality.lean` ($A = H = U = I_2, x = ![1, 3], p = ![0, 1], c = 0, \mu = \varsigma = ![1, 1], \tau = 1/2, v = ![0, 3], d_h = ![2, 2]$: $(v, U)$ attains $\bar V$ while $(U d_h)_1 = 2 < 3 = v_1$, and $(U d_h, U)$ violates $A(U d_h) \le x$ at row $0$).
- **Amended argument**: Replace $v$ by the componentwise truncation $v'_j := \min\{v_j, (U d_h)_j\}$ (`tldrBar_trunc_eq_high` in `MomentSetup.lean`), which preserves $0 \le v' \le v$ and $A v' \le x$, coincides with $\min\{v, U d\}$ on $0 \le d \le d_h$, and satisfies $v' \le U d_h$ componentwise. Propositions 3 and 8 themselves remain true as stated.

#### 5. Risk domination $\varrho_{\mathbb{P}}(\cdot) \ge \mathbb{E}_{\mathbb{P}}[\cdot]$ on Table 1 (`main.tex:522`, `table:risk`)

- **Source statement**: Immediately after Theorem 2 (`thm:W-opt`), `main.tex:522` states that the extra hypothesis $\varrho_{\mathbb{P}}(\cdot) \ge \mathbb{E}_{\mathbb{P}}[\cdot]$ *"is satisfied by many popular risk measures, including those in Table 1"*.
- **Note**: While Conditional Value-at-Risk (`cvarRisk_ge_expectation`) and mean-semideviation (`meanSemideviationRisk_ge_expectation`) satisfy $\varrho_{\mathbb{P}}(\tilde Z) \ge \mathbb{E}_{\mathbb{P}}[\tilde Z]$ for all $\tilde Z \in L^2(\mathbb{P})$, Table 1 (`main.tex:185-192`) also includes Value-at-Risk ($\mathrm{VaR}_{\beta}$ for $\beta \in (0, 1)$), which violates $\varrho_{\mathbb{P}} \ge \mathbb{E}_{\mathbb{P}}$ (for example, on a two-point law placing probability $2/3$ at $0$ and $1/3$ at $3$, $\mathbb{E}[\tilde Z] = 1 > 0 \ge \mathrm{VaR}_{1/2}(\tilde Z)$). Consequently, Proposition 7 (`prop:lower-wass`) and Theorem 2 (`thm:W-opt`), which explicitly assume $\varrho_{\mathbb{P}} \ge \mathbb{E}_{\mathbb{P}}$, apply to CVaR and mean-semideviation from Table 1, but not to VaR.
- **Lean counterexample**: `Papers.arxiv_2412_17257.varRisk_lt_expectation_witness` in `RiskExamples.lean` (for every `0 < Nd`, exhibits a finite-second-moment law `P` and measurable `Z ∈ L²(P)` with `varRisk (1 / 2) P Z < ∫ d, Z d ∂P`).
- **Formalization note**: Proposition 7 (`expectationLPVal_le_droOpt_wass`) and Theorem 2 (`tendsto_droObj_div_droOpt_wass`) retain the explicit hypothesis `∀ P ∈ M₂, ∀ Z ∈ L²(P), ∫ Z ∂P ≤ ρ P Z`, verified for CVaR (`cvarRisk_ge_expectation`) and mean-semideviation (`meanSemideviationRisk_ge_expectation`).

### Minor Presentation & Index Notes

The following minor notational typos appear in `main.tex` without affecting the validity of the main theorems and are handled silently in the Lean statements:

- **Dimensions in Lemmas 2 and 3 (`main.tex:834, 860, 1284`)**: The statements write $p \in \mathbb{R}_+^{N_d}$ and sum over $i \in [N_d]$ instead of $p \in \mathbb{R}_+^{N_y}$ and $j \in [N_y]$ (since $v \in \mathbb{R}^{N_y}$ and $U \in \mathbb{R}_+^{N_y \times N_d}$).
- **Zero-mean coordinate guard in Proposition 4 (`main.tex:939`)**: The definition $(\bar U_0^{(k)})_{ji} := y_{0,j}^{(k)} / (k\mu_i)$ for $H_{ij} > 0$ tacitly presupposes $\mu_i > 0$; when $\mu_i = 0$ and $H_{ij} > 0$, feasibility $H y_0 \le k\mu$ already forces $y_{0,j} = 0$, so setting $(\bar U_0^{(k)})_{ji} = 0$ when $\mu_i = 0$ (`tldrLiftMatrix`) handles zero mean coordinates seamlessly.
- **First-stage variable domain in $\hat V_{\varsigma,\tau}$ (`main.tex:954, 1417`)**: The constraint reads $x \in \mathbb{R}_+^{N_y}$ rather than $x \in \mathcal{X}(b^{(k)}) \subseteq \mathbb{R}_+^{N_x}$.
- **Missing $\lVert \varsigma \rVert$ factor in the proof of Theorem 2 (`main.tex:1486`)**: When summing Propositions 8 and 9, the intermediate display omits $\lVert \varsigma \rVert$ next to $2\sqrt{(1-\tau)/\tau} + \sqrt{\tau/(1-\tau)}$; the formalized proof of Theorem 2 (`tendsto_droObj_div_droOpt_wass` in `WassersteinOptimality.lean`) retains $\lVert \varsigma \rVert$ accurately.

## Source & Attribution

- **Title**: *Asymptotically Optimal Distributionally Robust Solutions through Forecasting and Operations Decentralization*
- **Author(s)**: Yue Lin, Daniel Zhuoyu Long, Viet Anh Nguyen, Jin Qi
- **Copyright**: Copyright © 2024 Yue Lin, Daniel Zhuoyu Long, Viet Anh Nguyen, Jin Qi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.17257 (`arXiv:2412.17257v1`); arXiv math.OC (2024), submitted 2024-12-22
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Proved under standard Lean axioms**: All definitions, assumptions, lemmas, propositions, theorems, and structural applications in Sections 2–6.1 and Appendices A–B are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.
- **Empirical / computational benchmarks out of scope**: Sections 6.2–6.3 and Appendix C (synthetic 320/640-instance CVXPY/MOSEK runs, truncated multivariate normal cross-validation simulations, computational timing comparisons, and the retail-company empirical sales dataset evaluation) are empirical experiments and are out of scope for formal verification.
- **Discrepancies and repairs**: Five statement or intermediate proof-step discrepancies found during formalization (together with compiling Lean counterexamples and amended statements) are documented in `## Formalization Notes`.

## Paper-to-Module Map

All formal declarations live inside `namespace Papers.arxiv_2412_17257` and are exported through [`Papers/arxiv_2412_17257.lean`](Papers/arxiv_2412_17257/).

| Paper Item (`main.tex`) | Module | Key Lean Declarations |
|:--- |:--- |:--- |
| Sec. 2: Risk measure axioms & standard risk coefficient (`def:risk:measure:family`, `def:risk:measure`, `def:standard:risk:coefficient`, `a:risk-measure`) | `RiskMeasures.lean` | `DemandVec`, `nonnegDemandSet`, `IsFiniteSecondMomentProb`, `IsLawInvariantRisk`, `IsTranslationInvariantOnL2`, `IsPosHomogeneousOnL2`, `IsMonotonicOnL2`, `IsL2Closed`, `standardRiskCoeff`, `RiskMeasureAssumption`, `bddAbove_standardRiskCoeffSet`, `rho_le_mean_add_alpha_mul_std`, `gallego_posPart_integral_le_of_var_le` |
| Sec. 2: Two-stage DRO, TLDR, `V₀`, `a:model-param` (`eq:g`, `eq:obj`, `eq:2stage-DRO`, `eq:V-0`, `eq:V-bar`) | `Defs.lean` | `firstStageSet`, `secondStageFeasible`, `HasNoZeroCol`, `HasUniqueNonzeroPerCol`, `secondStageCost`, `exists_secondStageOpt`, `convexOn_secondStageCost`, `measurable_secondStageCost`, `memLp_secondStageCost`, `tldrPolicy`, `tldrFeasible`, `tldrCost`, `tldrBarVal`, `IsTldrBarMin`, `droObj`, `droOpt`, `lowerLevelObj`, `IsLowerLevelMin`, `expectationLPVal`, `exists_expectationLPMin`, `ModelParamAssumption` |
| Sec. 2, Table 1 (`table:risk`): CVaR, VaR, Mean-semideviation | `RiskExamples.lean` | `cvarRisk`, `riskMeasureAssumption_cvarRisk`, `cvarRisk_ge_expectation`, `standardRiskCoeff_cvarRisk`, `varRisk`, `riskMeasureAssumption_varRisk`, `standardRiskCoeff_varRisk`, `varRisk_lt_expectation_witness`, `meanSemideviationRisk`, `riskMeasureAssumption_meanSemideviationRisk`, `meanSemideviationRisk_ge_expectation`, `standardRiskCoeff_meanSemideviation_two`, `standardRiskCoeff_meanSemideviation_one`, `standardRiskCoeff_meanSemideviation_lt_of_lt_two`, `standardRiskCoeff_meanSemideviation_one_one_ne_one` |
| Sec. 4 & App. A.1: Moment ambiguity (`a:ambiguity`), mechanism `M_{ς,τ}` (`eq:Mall`), Prop. 1–3 (`prop:lower`, `prop:HU`, `prop:loss-upper-bound`), Lemma 1–2 (`lemma:risk-pos-homo`, `lemma:risk-upper`) | `MomentSetup.lean` | `momentAmbiguitySet`, `tauMax`, `twoPointLowLoc`, `twoPointHighLoc`, `twoPointMechanism`, `twoPointMechanism_mem_momentAmbiguitySet`, `expectationLPVal_le_droOpt_moment`, `tldrFeasible_canonicalZero_of_forall_secondStageFeasible`, `tldrFeasible_of_forall_secondStageFeasible`, `prop_HU_naive_converse_counterexample_v_pos_U_zero`, `prop_HU_naive_converse_counterexample_v_zero_U_pos`, `expectationLPVal_smul_eq`, `rho_dotProduct_posPart_le_moment`, `tldrBar_trunc_eq_high`, `tldrCost_sub_tldrBarVal_le_moment_zero`, `tldrCost_sub_tldrBarVal_le_moment` |
| Sec. 4 & App. A.1: Attainment (`eq:V-tau-k`, `eq:V-bar`), Prop. 4 (`prop:value-upper-bound`), Theorem 1 (`thm:opt`) | `MomentOptimality.lean` | `singleStageTwoPointVal`, `lowerLevelObj_min_eq_singleStageTwoPointVal`, `exists_isLowerLevelMin_twoPointMechanism`, `exists_isTldrBarMin_twoPointMechanism`, `tldrBar_optimal_not_forced_le_high_counterexample`, `tldrLiftMatrix`, `tldrBarVal_dirac_eq_expectationLPVal`, `tldrBarVal_sub_lowerLevel_twoPoint_le`, `tldrBarVal_sub_expectationLPVal_le`, `eventually_droOpt_lt_zero_moment`, `tendsto_droObj_div_droOpt_moment`, `exists_tendsto_droObj_div_droOpt_moment`, `tendsto_natCast_droObj_div_droOpt_moment`, `thm_opt_nonvacuity_witness_fin1` |
| Sec. 5 & App. A.2: 2-Wasserstein ball (`a:ambiguity-wass`), scaling (`eq:wass-scaling`), Prop. 5 (`prop:outer-approx`), Prop. 7 (`prop:lower-wass`), slope constant `L` (`eq:L`) | `WassersteinSetup.lean` | `IsWassersteinScaling`, `affineWassersteinNominal`, `isWassersteinScaling_affineWassersteinNominal`, `wassSigmaHat`, `outerMeanVarianceSet`, `wassersteinAmbiguityBall_subset_outerMeanVarianceSet`, `expectationLPVal_le_droOpt_wass`, `expectationLPVal_le_droOpt_wass_scaling`, `wassSlopeBound`, `exists_wassSlopeBound_eq`, `dotProduct_mulVec_le_wassSlopeBound_mul_norm` |
| Sec. 5 & App. A.2: Lemma 3 (`lemma:risk-upper-wass`), Prop. 8–9 (`prop:loss-upper-bound-wass`, `prop:value-upper-bound-wass`), Theorem 2 (`thm:W-opt`) | `WassersteinOptimality.lean` | `rho_dotProduct_posPart_le_wass`, `tldrCost_sub_tldrBarVal_le_wass_zero`, `tldrCost_sub_tldrBarVal_le_wass`, `tldrBarVal_dirac_eq_expectationLPVal_wass`, `tldrBarVal_sub_expectationLPVal_le_wass`, `eventually_droOpt_lt_zero_wass`, `tendsto_droObj_div_droOpt_wass`, `exists_tendsto_droObj_div_droOpt_wass`, `tendsto_natCast_droObj_div_droOpt_wass`, `thm_W_opt_nonvacuity_witness_fin1` |
| Sec. 6.1 & App. B: SOCP reformulation Prop. 6 (`prop:wc-dual`), WCR (`eq:tldr-dro`), ATO upgrades (`sec:ato`), two-echelon inventory (`appendix:inventory`) | `SOCPAndApplications.lean` | `tldr_identity_optimal_of_H_eq_one`, `tldrBarVal_eq_sInf_identity_of_H_eq_one`, `socDualObj`, `IsSocDualFeasible`, `wc_expected_loss_eq_sInf_socp`, `socp_dual_not_attained_counterexample`, `tldrDroVal`, `tldrDroVal_le_tldrCost`, `worstCaseRatio`, `worstCaseRatio_le_one`, `atoBlockMatrix`, `hasUniqueNonzeroPerCol_atoBlockMatrix`, `exists_tldrMatrix_of_atoBlockMatrix`, `inventoryTopologyMatrix`, `hasUniqueNonzeroPerCol_one`, `socp_non_vacuity_witness`, `inventory_wcr_non_vacuity_witness` |

## Canonical Library Carriers

The formalization states definitions and theorems directly on shared library carriers so downstream results interoperate:
- Euclidean demand vectors `DemandVec Nd := EuclideanSpace ℝ (Fin Nd)` and coordinatewise orthants `nonnegDemandSet Nd`.
- Finite-second-moment distributions `TauCeti.HasFiniteMoment 2 P`, two-point Bernoulli laws `ProbabilityTheory.bernoulliMeasure`, CVaR `ProbabilityTheory.rvExpectedShortfall`, and VaR `ProbabilityTheory.rvValueAtRisk`.
- Finite-dimensional LP attainment and strong duality via `LinearProgramming.IsIneqPrimalFeasible` and `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow`.
- 2-Wasserstein ambiguity balls `ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) Phat ε`, sample covariance `TauCeti.covMatrix`, Bures/Gaussian Wasserstein distance `TauCeti.gaussianWassersteinSq`, and the Gelbrich inequality `MeasureTheory.gelbrich_le_wassersteinEDist_toReal_sq`.
- Second-order cones `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`.
