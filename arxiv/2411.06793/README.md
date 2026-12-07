# Service Deployment in the On-Demand Economy: Employees, Contractors, or Both?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2411.06793v1` (*Service Deployment in the On-Demand Economy: Employees, Contractors, or Both?*, submitted 2024-11-11).

## Source & Attribution

- **Title**: *Service Deployment in the On-Demand Economy: Employees, Contractors, or Both?*
- **Author(s)**: Lijian Lu, Xin Weng, Li Xiao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.06793 (`arXiv:2411.06793v1`); arXiv math.OC (2024-11-11)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, constructions, welfare identities, propositions, theorems, lemmas, corollaries, Table 1 characterizations, and compiled-source discrepancy counterexamples live strictly in `namespace Papers.arxiv_2411_06793` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms or conjectures.

Mathematical carrier foundations reuse `TauCeti.Probability.uniformMeasure 0 1` for `[0, 1]` reservation-wage and delay-sensitivity heterogeneity, and Mathlib real/convex/calculus APIs (`QuasiconcaveOn`, `QuasiconvexOn`, `ConcaveOn`, `HasDerivAt`).

To preserve exact faithfulness without weakening the uniform-CDF contractor model, both the exact `[0, 1]` uniform-reservation model (`IsFeasibleO`, `IsFeasibleH`, `IsFeasibleFlexible`, requiring `k_o ≤ K`) and the paper's quadratic-cost formulation (`IsFeasibleOQuad`, `IsFeasibleHQuad`, `IsFeasibleFlexibleQuad`, assuming `k_o ^ 2 = lam_o * K * w_o`) are tracked explicitly. Several claims in `arXiv:2411.06793v1` require sharp side conditions or formula repairs documented in [Formalization Notes](#formalization-notes) (`barCo < V` for the System S/O profit-ratio upper bound, `w_s ≤ 1` for labor-welfare threshold quasiconcavity/quasiconvexity, `optStaffO ≤ K` or `μ_o * (sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ` for exact System O interiority, empty interior of Regime `\mathcal{S}`, and the missing `Λ` factor inside `InSetT1Cond`). Numerical illustrations and non-theorem prose discussions (Section 5 extensions and Online Appendix Section EC-3 numerical results) contain no mathematical theorem statements and are outside the theorem scope.

## Module Map

Root export module: [`Papers/arxiv-2411.06793.lean`](Papers/arxiv_2411_06793/)

| Module | Contents |
| :--- | :--- |
| [`UniformAux.lean`](Papers/arxiv_2411_06793/UniformAux.lean) | Uniform `[0, 1]` probability (`unifProb`), expectation (`unifIntegral`), truncated moments, `customerUtility`, `leadTime`, `arrivalRateS` |
| [`Thresholds.lean`](Papers/arxiv_2411_06793/Thresholds.lean) | Equilibrium thresholds `barLo`, `barK`, `barCs`, `barCo`, existence/uniqueness, monotonicity, and limits |
| [`Model.lean`](Papers/arxiv_2411_06793/Model.lean) | Feasibility and optimal profits (`IsFeasible*`, `optProfit*`, `*Quad`), `IsCustomerSplit`, and Flexible-server formulation |
| [`Welfare.lean`](Papers/arxiv_2411_06793/Welfare.lean) | Section 2 `CS`, `LW`, `SW` definitions and exact accounting identities `SW = π + LW + CS` |
| [`SystemS.lean`](Papers/arxiv_2411_06793/SystemS.lean) | Proposition `S-only`, Table 1 S-row, Corollary `cor-staff` (System S), `optCSS`, `optLWS`, `optSWS` |
| [`SystemO.lean`](Papers/arxiv_2411_06793/SystemO.lean) | Proposition `O-only`, Table 1 O-row (exact & quadratic), positivity, monotonicity, and limits |
| [`Flexible.lean`](Papers/arxiv_2411_06793/Flexible.lean) | Online Appendix Section EC-2 (`lem-flexible`): dedicated vs. flexible server profit equivalence |
| [`SystemOWelfare.lean`](Papers/arxiv_2411_06793/SystemOWelfare.lean) | Corollary `cor-staff` (System O), uniqueness (`unique_optOQuad`, `unique_optO_of_le`), `optCSO`, `optLWO*`, `optSWO*`, `optLWS` concavity |
| [`HybridReduction.lean`](Papers/arxiv_2411_06793/HybridReduction.lean) | Online Appendix Section EC-1 (`lem-subproblem`, `lem-solve-ls`), System O dominance below `barCs`, 4- and 3-variable reductions |
| [`HybridBranchOpt.lean`](Papers/arxiv_2411_06793/HybridBranchOpt.lean) | `lem-solve-Ws`, `ol`/`sl` branch regions (`InRegionR1`, `InRegionR2`), maximizer structure |
| [`HybridSubproblem.lean`](Papers/arxiv_2411_06793/HybridSubproblem.lean) | `lem-solve-loWo`, `lem-pi-mono`: `W_o` elimination (`hatLo`, `checkLo`) and parameter monotonicity |
| [`ComparisonSO.lean`](Papers/arxiv_2411_06793/ComparisonSO.lean) | Section 3.3 (`thm-compare-SO`, `thm-compare-LW-CS`, `cor-joint-compare`): profit ratio, welfare thresholds, coordination |
| [`HybridOpt.lean`](Papers/arxiv_2411_06793/HybridOpt.lean) | Section 4.1 (`opt-two`), Section 4.3 (`thm-pi-K-ws`): regime partition, `thresholdKOH`, `checkWo < hatWo`, `Δ_o`, `Δ_s` |
| [`Proliferation.lean`](Papers/arxiv_2411_06793/Proliferation.lean) | Section 4.2 (`pro:compareTS`, `pro:compareTO`) and Section EC-1 (`prop-relation`): proliferation impacts on lead times, prices, `CS` |
| [`Errata.lean`](Papers/arxiv_2411_06793/Errata.lean) | Formal counterexamples on canonical uniform-measure and hybrid-model carriers for all six compiled-source discrepancies |

## Paper-to-Lean Correspondence

- **Section 2 (`sec-model`)**: `customerUtility`, `leadTime`, `arrivalRateS`, `IsFeasibleS`, `IsFeasibleO`, `IsFeasibleH`, `consumerSurplus*`, `laborWelfare*`, `socialWelfare*`, and `socialWelfare{S,O,H}_eq_profit_add_laborWelfare_add_consumerSurplus`.
- **Section 3.1 (`S-only`, Table 1 S-row)**: `isFeasibleS_opt`, `profitS_opt`, `profitS_le_optProfitSFormula`, `optProfitS_eq`, `optProfitS_eq_of_ge`, `optProfitS_eq_of_lt`, `unique_optS_of_gt`.
- **Section 3.2 (`O-only`, Table 1 O-row, `cor-staff`)**: `isFeasibleOQuad_opt`, `profitO_opt`, `optProfitOQuad_eq`, `optProfitOQuad_eq_of_ge`, `optProfitOQuad_eq_of_le`, `isFeasibleO_opt_of_le`, `optProfitO_eq_optProfitOQuad_of_le`, `unique_optOQuad`, `unique_optO_of_le`, `optStaffO_eq_newsvendor`, `optStaffS_eq_newsvendor`.
- **Section 3.3 (`thm-compare-SO`, `thm-compare-LW-CS`, `cor-joint-compare`)**: `profitRatioSO_le_one_iff`, `profitRatioSOExact_le_one_iff_of_cond`, `thresholdKF_strictAnti_w_s`, `one_sub_barCs_div_le_profitRatioSO`, `profitRatioSO_le_div_sub_barCo`, `optLWS_lt_optLWOQuad_iff`, `optCSS_lt_optCSO_iff`, `optSWS_lt_optSWOQuad_iff`, `thresholdKL_lower_quasiconcaveOn_Ioc`, `thresholdKL_upper_quasiconvexOn_Ioc`, `thresholdKC_lower_strictMono_w_s`, `thresholdKC_upper_strictAnti_w_s`, `thresholdKS_strictAnti_w_s`, `incentive_coordination_onDemand_iff_enn`, `incentive_coordination_standard_iff_enn`.
- **Section 4.1 (`opt-two`)**: `optProfitS_lt_optProfitH`, `optProfitS_lt_optProfitHQuad`, `opt_two_partition`, `thresholdWsOH`, `InRegimeO`, `InRegimeH`.
- **Section 4.2 (`pro:compareTS`, `pro:compareTO`)**: `optWaitS_lt_waitSOl`, `optWaitS_lt_waitSSl`, `proliferation_compareTS_quad`, `proliferation_compareTS_exact`, `proliferation_compareTO_ol`, `proliferation_compareTO_ol_exact`, `proliferation_compareTO_sl`, `proliferation_compareTO_sl_exact`.
- **Section 4.3 (`thm-pi-K-ws`)**: `deltaO_mono_K`, `deltaS_antitone_w_s`, `deltaO_pos_and_le`, `deltaS_nonneg_and_le`, `deltaO_tendsto_atTop_K`, `deltaS_tendsto_nhdsGT_zero_ws`, plus exact counterparts `deltaOExact_*`, `deltaSExact_*`.
- **Online Appendix EC-1 (`lem-subproblem`, `lem-solve-ls`, `lem-solve-Ws`, `lem-solve-loWo`, `lem-pi-mono`, `prop-relation`)**: `optProfitHQuad_eq_max_piH4`, `optProfitHQuad_eq_max_piH3`, `optProfitHQuad_eq_max_piH2`, `optProfitHQuad_eq_max_piHSub`, `optProfitHQuad_mono_K`, `optProfitH_mono_K`, `optProfitHQuad_antitone_w_s`, `optProfitH_antitone_w_s`, `consumerSurplusH_gt_optCSS_of_ol`, `consumerSurplusH_gt_optCSS_of_ol_exact`, and `checkWo_lt_hatWo`.
- **Online Appendix EC-2 (`lem-flexible`)**: `optProfitFlexible_eq_optProfitH`, `optProfitFlexibleQuad_eq_optProfitHQuad`.

## Formalization Notes

### Compiled-Source Discrepancies (`arXiv:2411.06793v1`)

All items below concern compiled statements and proofs in `main.tex` (`arXiv:2411.06793v1`, 2024-11-11). Each issue is demonstrated by a formal counterexample inside `namespace Papers.arxiv_2411_06793` in [`Errata.lean`](Papers/arxiv_2411_06793/Errata.lean) on the canonical uniform-measure and hybrid-model carriers, together with the repaired theorem statements in the corresponding formalization modules.

1. **System O uniform-CDF saturation (`k_o ≤ K`)**
   - **Location**: `main.tex:490-499` (Proposition `O-only`), `main.tex:578-592` (Table 1, `ec-table-opt-solutions`), `main.tex:1259` (`2024-May-3`), and `main.tex:1305` (Proof of Proposition `O-only`).
   - **Issue**: Substituting `r ~ Uniform[0, 1]` into `k_o = K * P(r ≤ lam_o * w_o / k_o)` omits the upper cap `k_o ≤ K` (`lam_o * w_o / k_o ≤ 1`), yielding `k_o^2 = lam_o * K * w_o` without verifying `k_o ≤ K`. When `K` is small relative to `Λ / μ_o`, the closed-form solution has `optStaffO > K`, making it infeasible for the exact uniform-reservation System O model (`IsFeasibleO`) and strictly inflating the quadratic-cost relaxation `optProfitOQuad` above `optProfitO`.
   - **Counterexample & Repair**: [`erratum_1_systemO_saturation`](Papers/arxiv_2411_06793/Errata.lean) exhibits `(V, Λ, μ_o, K) = (15, 1, 20, 1 / 100)`, where `barK = 1 / 1350 < K`, `barLo = 1`, `optStaffO = 1 / 10 > K`, the Table 1 / Proposition `O-only` policy violates `IsFeasibleO`, `optProfitO ≤ 3`, yet `optProfitOQuad = 13`. Exact optimality (`isFeasibleO_opt_of_le`, `optProfitO_eq_optProfitOQuad_of_le`, `unique_optO_of_le`) holds under `optStaffO ≤ K`, which holds uniformly whenever `μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ` (`optStaffO_le_K_of_cond`).

2. **Contractor labor-welfare integrand (`lam_o * w_o / k_o` vs. `w_o`)**
   - **Location**: `main.tex:409` (Eq. `LW`, Section 2 `sec-model`).
   - **Issue**: Eq. `LW` integrates `w_o` rather than the per-unit-time contractor earning rate `lam_o * w_o / k_o` over `{r | r ≤ lam_o * w_o / k_o}`. Because contractor payoff per unit time equals `lam_o * w_o = k_o * (lam_o * w_o / k_o)`, substituting `w_o` breaks the accounting identity `SW = π + LW + CS` whenever `lam_o ≠ k_o`. (The proof at `main.tex:1433` implicitly uses the corrected integrand `(lam_o * w_o / k_o - r)^+`.)
   - **Counterexample & Repair**: [`erratum_2_laborWelfareO_printed`](Papers/arxiv_2411_06793/Errata.lean) evaluates both `laborWelfareO` and `laborWelfareOPrinted` at the exact interior optimal System O policy `(V, Λ, K, μ_o) = (3, 1, 4, 1)` with `(p_o, w_o, k_o, lam_o, W_o) = (2, 1, 2, 1, 1)`, showing `laborWelfareO = 1 / 2` and `laborWelfareOPrinted = 3 / 2`, so `profitO + laborWelfareOPrinted + consumerSurplusO ≠ socialWelfareO`. [`Welfare.lean`](Papers/arxiv_2411_06793/Welfare.lean) defines `laborWelfareO` using `max (lam_o * w_o / k_o - r) 0` and proves `socialWelfareO_eq_profit_add_laborWelfare_add_consumerSurplus` and `socialWelfareH_eq_profit_add_laborWelfare_add_consumerSurplus`.

3. **Profit-ratio upper bound (`barCo < V` side condition)**
   - **Location**: `main.tex:614-618` (Theorem `thm-compare-SO`).
   - **Issue**: The upper bound `R(w_s, K) ≤ V / (V - barCo)` becomes false whenever `barCo ≥ V` (which occurs in the partial-coverage regime `K < barK` when `V` is moderate relative to `barCo`), since `V / (V - barCo) ≤ 0` while `R(w_s, K) > 0` whenever `barCs < V`.
   - **Counterexample & Repair**: [`erratum_3_profitRatioSO_upper`](Papers/arxiv_2411_06793/Errata.lean) exhibits `(V, Λ, K, w_s, μ_s, μ_o) = (2, 1, 1 / 10, 1 / 100, 1, 1)`, satisfying `barCs ≤ V`, the exact interiority condition `μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ`, and `optStaffO ≤ K`, while `V < barCo` and `V / (V - barCo) < 0 < profitRatioSOExact = profitRatioSO`. [`ComparisonSO.lean`](Papers/arxiv_2411_06793/ComparisonSO.lean) proves `profitRatioSO_le_div_sub_barCo` under `barCo < V` (and automatically under `barK ≤ K` in `profitRatioSO_le_div_sub_barCo_of_ge`).

4. **Labor-welfare cutoff (`w_s ≤ 1`) and `∞`-fallback quasiconcavity/quasiconvexity**
   - **Location**: `main.tex:646-648` (Theorem `thm-compare-LW-CS`), `main.tex:1428`, and `main.tex:1442` (Proof of Theorem `thm-compare-LW-CS`).
   - **Issue**: (a) The proof formula `LW^S = (1 - w_s / 2) * (sqrt(w_s * Λ / μ_s) + w_s * Λ / μ_s)` at `main.tex:1428` drops the `r ≤ 1` integration bound of `∫_0^1 r I_{r ≤ w_s} dr` when `w_s > 1`, yielding `LW^S = 0` at `w_s = 2` and `LW^S < 0` for `w_s > 2`. Furthermore, without restricting to `w_s ≤ 1`, the true `optLWS`, `thresholdKL_lower`, and `thresholdKL_upper` (both real-valued and `ENNReal`-valued) fail quasiconcavity/quasiconvexity because `optLWS` dips at `w_s = 1` before rising again for `w_s > 1`. (b) Even restricted to `0 < w_s ≤ 1` with `barCs ≤ V`, the proof's `∞` convention at `main.tex:1442` (`thresholdKL_upperENN = ⊤` when `optLWS > LW_max`) breaks quasiconvexity whenever the finite-threshold domain splits across both sides of a `optLWS > LW_max` peak.
   - **Counterexamples & Repair**: [`erratum_4a_optLWS_printed_and_unrestricted_quasi`](Papers/arxiv_2411_06793/Errata.lean) verifies the `optLWSPrinted` sign error at `w_s = 2, 4` and the quasiconcavity/quasiconvexity failures at `(w₁, w_mid, w₂) = (81 / 100, 1, 2)` for `(V, Λ, μ_s, μ_o) = (15, 1, 1, 1 / 5)`. [`erratum_4b_thresholdKL_upperENN_infty`](Papers/arxiv_2411_06793/Errata.lean) verifies that `thresholdKL_upperENN` is finite at `w₁ = 49 / 100` and `w₂ = 1` yet equals `⊤` at the convex combination `81 / 100` for `(V, Λ, μ_s, μ_o) = (56049 / 10000, 1, 1, 1 / 5)`. [`ComparisonSO.lean`](Papers/arxiv_2411_06793/ComparisonSO.lean) proves `thresholdKL_lower_quasiconcaveOn_Ioc` and `thresholdKL_upper_quasiconvexOn_Ioc` on `{w_s | 0 < w_s ∧ w_s ≤ 1 ∧ barCs Λ w_s μ_s ≤ V}` using the `barK`-clamped real thresholds, and characterizes the threshold equivalence unconditionally in `[0, ∞]` via `optLWS_lt_optLWOQuad_iff_enn`.

5. **Emptiness of Regime `\mathcal{S}` and absence of `K_{SH}(w_s) > 0` / `w_{s,SH}(K) > 0`**
   - **Location**: `main.tex:676-697` (Theorem `opt-two`), `main.tex:1499-1520` (Proof of Theorem `opt-two`), and `main.tex:1974-1979` (Proof of Theorem `thm-pi-K-ws`).
   - **Issue**: Theorem `opt-two` introduces a positive switching curve `K_{SH}(w_s)` and Regime `\mathcal{S}` where standard service alone achieves the hybrid optimum, and the proof of `thm-pi-K-ws` likewise asserts a positive intersection `w_{s,SH}(K)` with `π^S ≥ π^H` on `(0, w_{s,SH}(K)]`. In fact, dedicating an arbitrarily small contractor arrival rate `lam_o` with large lead time `W_o` strictly improves profit above `optProfitS` for every choice of `V, Λ, K, w_s, μ_s, μ_o > 0`.
   - **Counterexample & Repair**: [`erratum_5_no_interior_regime_S`](Papers/arxiv_2411_06793/Errata.lean) proves from `optProfitS_lt_optProfitH` and `optProfitS_lt_optProfitHQuad` (`HybridOpt.lean`) that no `K' > 0` or `w' > 0` satisfies `optProfitS = optProfitH` (or `optProfitHQuad`), and strict Regime `\mathcal{S}` on `(0, ∞)^2` is empty in both models. [`HybridOpt.lean`](Papers/arxiv_2411_06793/HybridOpt.lean) formalizes the two-regime partition `opt_two_partition` into `InRegimeO` and `InRegimeH`, and proves the tight bound `deltaS ≤ barCo / V` unconditionally via `optProfitS < optProfitO` in the zero-wage limit.

6. **Missing `Λ` inside the second radical in `compareTO` inequalities `20240923-1` and `20240923-3`**
   - **Location**: `main.tex:1666, 1668` (Eq. `20240923-1`, case `K ≤ barK`) and `main.tex:1684, 1686` (Eq. `20240923-3`, case `K > barK`), Proof of Theorem `pro:compareTO`.
   - **Issue**: Line `main.tex:1665` writes `p_o = V - L_o / Λ - sqrt(w_s * (Λ - lam_o) / (μ_s * Λ * (Λ + lam_o)))`. Multiplying `p_o ≤ optPriceO` by `Λ` yields `sqrt(w_s * Λ * (Λ - lam_o) / (μ_s * (Λ + lam_o)))`, with `Λ` in the numerator inside the radical rather than no `Λ` factor. Both `main.tex:1666, 1668` (`K ≤ barK`) and `main.tex:1684, 1686` (`K > barK`) omit `Λ` inside the second radical, making the printed inequalities strictly weaker when `Λ < 1` (and strictly stronger when `Λ > 1`).
   - **Counterexamples & Repair**: [`erratum_6a_compareTO_printed_le_barK`](Papers/arxiv_2411_06793/Errata.lean) (`K ≤ barK`, `(V, Λ, K, w_s, μ_s, μ_o) = (19584, 1 / 16, 6156 / 41, 5625, 1, 1 / 5184)`) and [`erratum_6b_compareTO_printed_gt_barK`](Papers/arxiv_2411_06793/Errata.lean) (`K > barK`, `(V, Λ, K, w_s, μ_s, μ_o) = (12312, 1 / 9, 308 / 5, 1024, 1, 1 / 900)`) construct exact interior feasible `ol`-branch points satisfying `IsFeasibleH`, `IsFeasibleHQuad`, `OlOptLoEq`, `OlOptLamEq`, `max (optProfitS) (optProfitOQuad) < profitH`, and the printed conditions `PrintedInSetT1LeCond` / `PrintedInSetT1GtCond`, while having `optPriceO < p_o` and `¬ InSetT1Cond`. [`Proliferation.lean`](Papers/arxiv_2411_06793/Proliferation.lean) defines `InSetT1Cond` with the repaired radical `Real.sqrt (w_s * Λ * (Λ - lam_o) / (μ_s * (Λ + lam_o)))` and proves `proliferation_compareTO_ol` and `proliferation_compareTO_ol_exact`.

### Exact-Model Scope Notes

- **Exact `Proliferation.lean` theorems (`*_exact`)**: In `proliferation_compareTS_exact`, `consumerSurplusH_gt_optCSS_of_ol_exact`, `proliferation_compareTO_ol_exact`, and `proliferation_compareTO_sl_exact`, the hypothesis `hfeas : IsFeasibleH ...` already implies `profitH ≤ optProfitH ≤ optProfitHQuad` (via `optProfitH_le_optProfitHQuad`). Thus `hopt : profitH = optProfitHQuad` is equivalent to `profitH = optProfitH ∧ optProfitH = optProfitHQuad`, i.e., that the exact hybrid optimum is interior and coincides with the quadratic-cost optimum.
- **Flexible-server equivalence (`Flexible.lean`)**: `optProfitFlexible_eq_optProfitH` and `optProfitFlexibleQuad_eq_optProfitHQuad` hold across all assignment probabilities `(q_s, q_o) ∈ [0, 1]^2`, including the singular line `q_s + q_o = 1`, `q_s + q_o > 1`, equal wait times `W_s = W_o`, and boundary arrival regimes.
