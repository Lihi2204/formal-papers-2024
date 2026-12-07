# Formalization of `arXiv:2401.03556`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the merchant-regulatory transmission investment model, stakeholder surplus decomposition, H-R-G-V social-welfare alignment at $\kappa = 1$, lower-level DC-OPF wholesale market clearing duality, and bilevel-to-single-level-to-MILP equivalence from Yuxin Xia, Iacopo Savelli, and Thomas Morstyn, *"An Incentive Regulation Approach for Balancing Stakeholder Interests in Transmission Merchant Investment"* (`arXiv:2401.03556`, PSCC 2024).

## Formalization Notes

The notes below record minor typographical and indexing discrepancies observed in the compiled LaTeX source (`pscc2024_template_clean.tex`, `arXiv:2401.03556`) when formalizing the lower-level dual program, the linearized MILP constraints, and the prose summary equations, together with the amended formulations and machine-checked counterexamples in [`InstancesAndErrata.lean`](Papers/arxiv_2401_03556/InstancesAndErrata.lean).

### 1. Lower-Level Phase-Angle Dual Stationarity Equations (Appendix A, `\eqref{eq:WSMduald}`–`\eqref{eq:WSMduale}`)

- **Source text**: In Appendix A (`pscc2024_template_clean.tex`, lines 768–773), the dual stationarity equations with respect to the voltage phase angles $\theta_{t,s,b}$ are written as:
  $$-B_l \sum_{l \in \mathcal{L}} S_{l,b} \gamma_{t,s,m} + B_l \sum_{l \in \mathcal{L}} R_{l,b} \gamma_{t,s,l} + \xi^{\max}_{t,s,b} - \xi^{\min}_{t,s,b} = 0, \quad \forall b \neq 1,$$
  $$-B_l \sum_{l \in \mathcal{L}} S_{l,b} \gamma_{t,s,m} + B_l \sum_{l \in \mathcal{L}} R_{l,b} \gamma_{t,s,l} + \chi_{t,s,b} = 0, \quad b = 1.$$
- **Note**:
  1. In the primal DC-OPF power-flow equality `\eqref{eq:lowere}`, $f_{t,s,l} = B_l (\sum_{b} S_{l,b}\theta_{t,s,b} - \sum_{b} R_{l,b}\theta_{t,s,b})$, the susceptance $B_l$ depends on the line index $l \in \mathcal{L}$ and therefore must appear *inside* the summation over $l \in \mathcal{L}$ (alongside the matching dummy index $\gamma_{t,s,l}$ rather than $\gamma_{t,s,m}$).
  2. In `\eqref{eq:lowerh}`, the phase-angle bounds $-\theta^{\max}_b \le \theta_{t,s,b} \le \theta^{\max}_b$ apply to *all* $b \in \mathcal{B}$ (including the reference bus $b = 1$), so the dual stationarity equation at $b = 1$ (`\eqref{eq:WSMduale}`) also includes $+\xi^{\max}_{t,s,b} - \xi^{\min}_{t,s,b}$.
- **Formalization & counterexamples**:
  - `IsPeriodLowerDualFeasible` in [`Defs.lean`](Papers/arxiv_2401_03556/Defs.lean) implements the exact Lagrangian dual of `\eqref{eq:lower_obj}`–`\eqref{eq:loweri}` with $B_l$ inside the line sum and $+\xi^{\max}_{t,s,\mathrm{ref}} - \xi^{\min}_{t,s,\mathrm{ref}}$ at the reference bus.
  - `erratum_heterogeneous_susceptance_counterexample` in [`InstancesAndErrata.lean`](Papers/arxiv_2401_03556/InstancesAndErrata.lean) exhibits a 3-bus, 2-line DC-OPF network with active generation and elastic demand attaining strong duality (optimal objective $30$) where **every** strong-duality pair violates `IsPaperLiteralDualStationarity` for every $B_0 \in \mathbb{R}$.
  - `erratum_refBus_angle_multiplier_counterexample` exhibits a 2-bus, 1-line DC-OPF network with $\theta^{\max}_0 = 0$ attaining strong duality (optimal objective $10$) where exact Lagrangian dual multipliers fail `\eqref{eq:WSMduale}` for every $B_0 \in \mathbb{R}$ because $+\xi^{\max}_{t,s,\mathrm{ref}} - \xi^{\min}_{t,s,\mathrm{ref}}$ is omitted (note that strong-duality optimal values remain recoverable by setting $\xi^{\max}_{t,s,\mathrm{ref}} = \xi^{\min}_{t,s,\mathrm{ref}} = 0$ and shifting $\chi_{t,s}$, so the discrepancy affects exact dual-multiplier correspondence rather than strong-duality existence).

### 2. Omitted Summation Indices in the Final MILP Equations (Section 3.2, `\eqref{eq:finalb}` and `\eqref{eq:finalf}`)

- **Source text**: In Section 3.2 (`pscc2024_template_clean.tex`, lines 616–638):
  1. Equation `\eqref{eq:finalb}` writes $\sum_{k \in \Omega^G_{t,s,b}}(\varphi^{G,\max}_{t,k,b} g^{\max}_{t,k,b} - \varphi^{G,\min}_{t,k,b} g^{\min}_{t,k,b})$ inside $\sum_{s \in \mathcal{S}}$, omitting the operational-period subscript $s$ on the generator variables and parameters.
  2. Equation `\eqref{eq:finalf}` writes $\sum_{b \in \mathcal{B}} \theta^{\max}(\xi^{\max}_{t,s,b} + \xi^{\min}_{t,s,b})$, omitting the bus subscript $b$ on $\theta^{\max}$ (which is indexed as $\theta^{\max}_b$ in `\eqref{eq:lowerh}` and `\eqref{eq:strong_duality}`).
- **Formalization & counterexample**:
  - `milpSurplusSumRHS` and `milpStrongDualityRHS` in [`Defs.lean`](Papers/arxiv_2401_03556/Defs.lean) retain the full indices $(t, s, k, b)$ on the generator terms and the bus subscript $b$ on `net.maxAngle b`, matching `\eqref{eq:linearise1d}` and `\eqref{eq:strong_duality}`.
  - `erratum_heterogeneous_maxAngle_strongDuality_counterexample` in [`InstancesAndErrata.lean`](Papers/arxiv_2401_03556/InstancesAndErrata.lean) exhibits a 2-bus, 1-line DC-OPF network with heterogeneous angle limits $\theta^{\max}_0 = 2, \theta^{\max}_1 = 1$ (attaining strong duality at objective $10$) where **every** primal-dual optimal pair violates the strong-duality identity if `net.maxAngle b` is replaced by the bus-independent constant `net.maxAngle 0 = 2`.

### 3. Time-Scale Factor $\Psi$ in Informal Summary Formulas (Section 2.1, `\eqref{eq:1}`)

- **Source text**: In Section 2.1 (`pscc2024_template_clean.tex`, lines 407–415), before $\Psi$ is formally introduced in Section 2.3, the prose summary writes $SW = \sum_{t \in \mathcal{T}} \frac{1}{(1+r)^{t-1}}(MS_t + S^L_t + S^G_t - C_t(u_t))$ and $\Phi_t = \Phi_{t-1} + \kappa(\Delta S^G_t + \Delta S^L_t)$ without the operational-period scaling factor $\Psi$, whereas in the formal optimization formulation (`\eqref{eq:upper_obj}`, `\eqref{eq:upperb}`, `\eqref{eq:upperc}`, `\eqref{eq:upperd}`), $S^L_t$ and $S^G_t$ are unscaled operational-period sums while cleared market revenues/costs, line expansion costs, and $\Delta S^L_t + \Delta S^G_t$ in `\eqref{eq:upperd}` are multiplied by $\Psi$.
- **Formalization & counterexample**:
  - `socialWelfare`, `participantBenefit`, `baselineSurplus`, and `IsIncentiveFeasible` in [`Defs.lean`](Papers/arxiv_2401_03556/Defs.lean) apply `spec.scaleFactor` ($\Psi$) consistently with `\eqref{eq:upper_obj}`–`\eqref{eq:upperd}`.
  - `erratum_unscaled_incentive_summary_counterexample` in [`InstancesAndErrata.lean`](Papers/arxiv_2401_03556/InstancesAndErrata.lean) exhibits a bilevel-feasible two-node expansion instance (`IsBilevelFeasible`) with $\Psi = 8760$ and $\kappa = 1/2$ where `\eqref{eq:upperd}` yields $\Phi_1 = 2190000$ while the unscaled prose formula yields $250$.

### 4. Formalization Notes on the MILP Reformulation (Section 3.2, `\eqref{eq:finalb}` and `\eqref{eq:linearise3a}`–`\eqref{eq:linearise3b}`)

- **Individual vs. aggregated surpluses in `\eqref{eq:finalb}`**: Equation `\eqref{eq:finalb}` constrains only the sum $S^L_t + S^G_t$ rather than $S^L_t$ and $S^G_t$ separately (unlike `\eqref{eq:upperb}`–`\eqref{eq:upperc}`). Because $\Phi_t$, $TP$, and $SW$ depend on $S^L_t$ and $S^G_t$ solely through their sum $S^L_t + S^G_t$, `surplusResetUpper` in [`MILPReduction.lean`](Papers/arxiv_2401_03556/MILPReduction.lean) maps any MILP-feasible solution to an `IsIncentiveFeasible` upper decision with identical objective value.
- **Big-$M$ dominance bound**: Equivalence between the MILP optimum and the bilevel optimum (`isBilevelOptimal_surplusResetUpper_of_isMILPOptimal`) holds whenever $M$ dominates the dual line-capacity multipliers $\mu^{\max}_{t,s,l}, \mu^{\min}_{t,s,l}$ of a dominating bilevel-feasible solution, whereas H-R-G-V social-welfare alignment of MILP-optimal solutions at $\kappa = 1$ (`hrgv_kappa_one_milpOptimal_implies_socialWelfareOptimal`) holds unconditionally for every $M \in \mathbb{R}$.

## Source & Attribution

- **Title**: *An Incentive Regulation Approach for Balancing Stakeholder Interests in Transmission Investment*
- **Author(s)**: Yuxin Xia, Iacopo Savelli, Thomas Morstyn
- **Copyright**: Copyright © 2024 Yuxin Xia, Iacopo Savelli, Thomas Morstyn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03556 (`arXiv:2401.03556v2`); 23rd Power Systems Computation Conference, PSCC 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All results are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- All declarations live inside `namespace Papers.arxiv_2401_03556` and are re-exported by [`Papers/arxiv_2401_03556.lean`](Papers/arxiv_2401_03556/).
- **Scope boundary**: All mathematical models, optimality and duality characterizations, exact MILP reformulation equivalences, and H-R-G-V alignment theorems in Sections 2–3 and Appendices A–B of `pscc2024_template_clean.tex` are formalized in full generality, accompanied by a concrete two-node analytical expansion instance in [`InstancesAndErrata.lean`](Papers/arxiv_2401_03556/InstancesAndErrata.lean). The Monte Carlo numerical experiments solved empirically via Pyomo/CPLEX in Section 4 (2-node and Garver's 6-node random-draw tables/plots) are empirical simulation case studies rather than mathematical theorems.

## Module Structure

| Module | Description |
|:--- |:--- |
| [`Papers/arxiv_2401_03556.lean`](Papers/arxiv_2401_03556/) | Root module importing and exporting the entire formalization. |
| [`Defs.lean`](Papers/arxiv_2401_03556/Defs.lean) | Network, expansion, wholesale market, upper/lower primal-dual, and Big-$M$ carriers; discounted objectives and surpluses; bilevel, single-level, and MILP feasibility and optimality predicates. |
| [`MixedLPDuality.lean`](Papers/arxiv_2401_03556/MixedLPDuality.lean) | Weak duality, complementary slackness, and unconditional strong LP duality for mixed equality-and-inequality free-variable linear programs over linearly ordered fields. |
| [`IncentiveMechanism.lean`](Papers/arxiv_2401_03556/IncentiveMechanism.lean) | Telescoping closed-form incentive fee $\Phi_t$, surplus conservation, stakeholder welfare decomposition, H-R-G-V social-welfare alignment at $\kappa = 1$, and lumpy expansion irreversibility/monotonicity. |
| [`LowerLevelDuality.lean`](Papers/arxiv_2401_03556/LowerLevelDuality.lean) | Blockwise duality gap identity, weak duality, complementary slackness, unconditional strong LP duality for the lower-level DC-OPF market clearing problem, and congestion-rent decomposition of merchandising surplus. |
| [`MILPReduction.lean`](Papers/arxiv_2401_03556/MILPReduction.lean) | Exact equivalence between the bilevel problem, single-level KKT/strong-duality reformulation, and Big-$M$ linearized MILP, plus H-R-G-V alignment for MILP-optimal solutions at $\kappa = 1$. |
| [`InstancesAndErrata.lean`](Papers/arxiv_2401_03556/InstancesAndErrata.lean) | Concrete two-node transmission expansion instance illustrating joint optimality and the stakeholder trade-off across $\kappa \in \{0, 3/4, 1\}$, together with compiling counterexamples for `## Formalization Notes`. |

## Key Formalized Results

- **Closed-form incentive fee & stakeholder welfare decomposition (`Section 2.1`, Eq. `(1)`)**:
  - `IsIncentiveFeasible.phi_eq`, `IsIncentiveFeasible.sum_phi_eq`, `IsIncentiveFeasible.phi_eq_zero_of_kappa_zero`, `participantBenefit_eq_zero_of_kappa_one`.
  - `periodMerchSurplus_add_surpluses_eq`, `socialWelfare_eq_transcoProfit_add_baseline_add_participantBenefit`, `socialWelfare_eq_transcoProfit_add_participantBenefit_of_baseZero`.
- **H-R-G-V social-welfare alignment at $\kappa = 1$ (`Section 2.1`, `Section 3.2`)**:
  - `hrgv_kappa_one_bilevelOptimal_implies_socialWelfareOptimal`, `hrgv_kappa_one_singleLevelOptimal_implies_socialWelfareOptimal`, `hrgv_kappa_one_milpOptimal_implies_socialWelfareOptimal`.
- **Structural irreversibility & lumpy expansion (`Section 2.3`, Eqs. `(2e)`–`(2g)`)**:
  - `IsUpperStructuralFeasible.sum_u_le_one`, `IsUpperStructuralFeasible.bF_eq_zero_of_ne`, `IsUpperStructuralFeasible.cumExpansion_mono`, `IsUpperStructuralFeasible.lineCap_mono`, `IsUpperStructuralFeasible.cumExpansion_eq_lumpyCap_of_one`, `IsUpperStructuralFeasible.lineCap_eq_add_lumpyCap_of_one`.
- **Lower-level DC-OPF market clearing LP duality (`Section 2.4`, `Appendices A–B`)**:
  - `period_duality_gap_identity`, `lower_weak_duality`, `complementary_slackness_iff_isLowerStrongDuality`, `exists_isLowerDualOptimal_of_isLowerPrimalOptimal`, `exists_isLowerPrimalOptimal_of_isLowerDualOptimal`, `exists_isLowerPrimalOptimal_and_isLowerDualOptimal_of_feasible`, `merchSurplus_eq_congestion_plus_angle`.
- **Bilevel-to-single-level-to-MILP equivalence (`Section 3`, Eqs. `(4)`–`(9)`)**:
  - `isBilevelFeasible_iff_isSingleLevelFeasible`, `isBilevelOptimal_iff_isSingleLevelOptimal`.
  - `pi_mul_gen_eq_linear_of_isLowerStrongDuality`, `pi_mul_dem_eq_linear_of_isLowerStrongDuality`, `transcoProfit_eq_milpObj_of_isLowerStrongDuality`, `loadSurplusFormula_add_genSurplusFormula_eq_milpSurplusSumRHS`.
  - `IsBigMFeasible.yMax_eq_mul`, `IsBigMFeasible.yMin_eq_mul`, `milpStrongDualityRHS_eq_lowerDualObj`.
  - `isSingleLevelFeasible_surplusResetUpper_of_isMILPFeasible`, `isBilevelFeasible_surplusResetUpper_of_isMILPFeasible`, `isMILPOptimal_bigMAuxOf_of_isBilevelOptimal`, `isBilevelOptimal_surplusResetUpper_of_isMILPOptimal`, `exists_isMILPOptimal_iff_exists_isBilevelOptimal_of_forall_bound`.
