# Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain (`arXiv:2408.09250v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Seungyeop Han, Takumi Noro, and Koki Ho, *"Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain"*, `arXiv:2408.09250v1` (AAS 24-165, 2024; source `AAStemplatev2_0_6.tex`).

All declarations reside strictly inside `namespace Papers.arxiv_2408_09250` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

---

## Overview & Scope

This formalization covers all analytical derivations, Markov-chain stationary distributions, coupled fixed-point formulations, and design-optimization results in `arXiv:2408.09250v1`:

1. **Orbital mechanics, failure process, and launch-vehicle lead time (Section 2 & Section 4 RAAN alignment periods)**:
   - $J_2$-perturbed RAAN drift $\dot{\Omega}$ (`raanDrift`, `raanDriftKepler`) and relative plane-alignment periods $T_{\mathrm{plane}}, T_{\mathrm{park}}$ (`raanAlignmentPeriod`, `raanAlignmentPeriod_pos`, `raanAlignmentPeriod_sync`).
   - State-dependent Poisson failure probabilities $\nu_{ij}$ bridged to `ProbabilityTheory.poissonMeasure` (`failureRate`, `failureProb`, `failureProb_eq_poissonMeasure`) and lower-triangular column-stochastic transition matrix $P_f$ (`failureMatrix`, `failureMatrix_mem_colStochastic`).
   - Shifted-exponential launch-vehicle lead-time density and measure bridged to `ProbabilityTheory.expMeasure` (`shiftedExpDensity`, `shiftedExpMeasure`, `leadTimeProb`, `leadTimeTailProb`, `hasSum_leadTimeProb_one`).
2. **Direct resupply Markov chain (Section 3, Eqs. 16–30)**:
   - Batch replenishment matrix $P_q$ (`replenishMatrix`) and renewal event transition matrices $P_{r/q}, P_{q/r}$ (`directQToRTransition`, `directRToQTransition`).
   - Unichainness and stationary distributions $\pi^q, \pi^r$ (`directPiQ`, `directPiR`), non-reordering and waiting period distributions $\pi^{\mathrm{np}}, \pi^{\mathrm{wp}}$ (`directPiNP`, `directPiWP`), closed-form waiting duration `directWaitDuration_eq`, time-averaged distribution $\pi^{\mathrm{dr}}$ (`directPi`), cycle length $T_{\mathrm{cycle}}^{\mathrm{dr}}$ (`directCycleDuration`), and cumulative stockout probability $P(X < y)$ (`stockBelowProb`).
3. **Indirect resupply: in-plane chain, parking-orbit chain, and coupled fixed-point equilibrium (Section 4, Eqs. 31–54, Algorithm 1)**:
   - In-plane $k_i$-step failure matrix $P_{f_i}$, parking availability probabilities $\kappa_j$, replenishment matrix $P_{q_i}(\kappa)$, stationary distributions $\pi^{q_i}, \pi^{r_i}, \pi^{\mathrm{ir}_i}$, and batch demand distribution $\eta_d$ (`inPlanePiQ`, `inPlanePiR`, `inPlanePiIR`, `inPlaneDemandDist`, `continuousOn_inPlanePiIR_of_parkingAvail`).
   - Parking-orbit demand failure matrix $P_{f_p}(\eta)$, renewal event transitions $P_{r_p/q_p}(\eta)$ and $P_{q_p/r_p}(\eta)$, lead-time boundary weights $\rho_{p_3}, \rho_{p_4}$, stationary distributions $\pi^{q_p}, \pi^{r_p}$, waiting and non-reordering period distributions $\pi^{\mathrm{wp}_p}, \pi^{\mathrm{np}_p}$, time-averaged distribution $\pi^{\mathrm{ir}_p}$, cycle duration $T_{\mathrm{cycle}}^{\mathrm{ir}_p}$, and continuity in $\eta$ (`parkingPiQ`, `parkingPiR`, `parkingPiWP`, `parkingPiNP`, `parkingPiIR`, `continuousOn_parkingPiIR`).
   - Discrete-time fixed-point iteration (`indirectInitParkingDist`, `indirectIter`, `indirectResidual`, Algorithm 1) and unconditional Brouwer fixed-point existence of a self-consistent coupled equilibrium (`IsConsistentIndirectEquilibrium`, `exists_consistentIndirectEquilibrium`).
4. **Simple optimization of direct resupply strategy (Section 5.3, Eqs. 55–61)**:
   - Satellite manufacturing, launch (with full-payload discount $1 - \gamma$), and spare-holding cost models (`directBuildCost`, `directLaunchCost`, `directHoldingCost`, `directTotalCost`), feasibility predicate $P(X < N_{\mathrm{sat}}) \le \xi$ (`IsDirectFeasible`), non-degenerate witness on the Table 1 / Table 3 dimensions with $\xi = 1$ (`exists_isDirectFeasible_nondegenerate`), exact stock-balance cycle bounds and holding-cost coercivity (`directCycleSteps_lower_bound`, `directCycleDuration_lower_bound`, `directHoldingCost_ge_of_drift`), global existence of an optimal $(q, r)$ design over the unbounded Section 5.3.2 feasible set (`exists_direct_optimal_design`), and bounded-box existence matching Section 5.3.3 (`exists_direct_optimal_design_on_box`).

*(Note: Sections 5.1–5.2 and the simulation plots in Section 5.3.3 present empirical Monte Carlo comparisons and numerical case-study figures rather than mathematical theorems.)*

---

## Module Map

| Module | Source Section | Summary |
|:--- |:--- |:--- |
| [`MarkovCore.lean`](Papers/arxiv_2408_09250/MarkovCore.lean) | Section 2.4 | Standard simplex, descending stock indexing, $C_r^\pm$ projectors, weighted $\ell^1$ Neumann series, unichain stationary distributions & continuity |
| [`Preliminaries.lean`](Papers/arxiv_2408_09250/Preliminaries.lean) | Section 2 & Sec. 4 RAAN | RAAN drift & alignment periods, banded Poisson failure matrix $P_f$, shifted-exponential lead times $\rho_k, \rho_k^c$, and Formalization notes 1–2 |
| [`DirectTransitions.lean`](Papers/arxiv_2408_09250/DirectTransitions.lean) | Section 3 (Eqs. 16–21) | Direct replenishment matrix $P_q$ and renewal event transitions $P_{r/q}, P_{q/r}$ |
| [`DirectStationary.lean`](Papers/arxiv_2408_09250/DirectStationary.lean) | Section 3 (Eqs. 22–30) | Direct stationary distributions $\pi^q, \pi^r, \pi^{\mathrm{np}}, \pi^{\mathrm{wp}}, \pi^{\mathrm{dr}}$, $T_{\mathrm{cycle}}^{\mathrm{dr}}$, $P(X < y)$, and Note 3 |
| [`IndirectInPlane.lean`](Papers/arxiv_2408_09250/IndirectInPlane.lean) | Section 4.1 (Eqs. 31–39) | In-plane failure/replenishment matrices, $\kappa_j$, $\pi^{q_i}, \pi^{r_i}, \pi^{\mathrm{ir}_i}$, and demand distribution $\eta_d$ |
| [`IndirectParkingTransitions.lean`](Papers/arxiv_2408_09250/IndirectParkingTransitions.lean) | Section 4.2 (Eqs. 40–45) | Parking failure matrix $P_{f_p}$, transitions $P_{r_p/q_p}, P_{q_p/r_p}$, $\rho_{p_3}, \rho_{p_4}$, $\pi^{q_p}, \pi^{r_p}$, and Formalization notes 4–6 |
| [`IndirectParkingStationary.lean`](Papers/arxiv_2408_09250/IndirectParkingStationary.lean) | Section 4.2 (Eqs. 46–54) | Parking period distributions $\pi^{\mathrm{wp}_p}, \pi^{\mathrm{np}_p}, \pi^{\mathrm{ir}_p}$, $T_{\mathrm{cycle}}^{\mathrm{ir}_p}$, and continuity |
| [`IndirectCoupling.lean`](Papers/arxiv_2408_09250/IndirectCoupling.lean) | Section 4.3 (Algorithm 1) | Coupled demand/parking endomap, Algorithm 1 iteration, and Brouwer fixed-point equilibrium existence |
| [`Optimization.lean`](Papers/arxiv_2408_09250/Optimization.lean) | Section 5.3 (Eqs. 55–61) | Direct resupply cost models, feasibility constraints, cycle coercivity, unbounded Sec. 5.3.2 & bounded-box optimal $(r, q)$ existence |

---

## Formalization Notes

The notes below record mathematical inaccuracies and stability hypotheses observed in the compiled LaTeX source `AAStemplatev2_0_6.tex` (`arXiv:2408.09250v1`, Seungyeop Han, Takumi Noro, and Koki Ho, *Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain*, AAS 24-165, 2024) under the paper's standing assumptions, together with formal counterexamples and amended definitions in `namespace Papers.arxiv_2408_09250`.

---

### Note 1: Banded Failure Support and Band-Bottom Summation Limit in $P_f$

- **Source location**: `arXiv:2408.09250v1`, Section 2.5.1, Eq. (12).
- **Compiled expression**: In the state-dependent failure transition matrix $P_f$, the text specifies $0 \le k \le N_{\mathrm{sat}}$ failures per step and displays zeros in the lower rows of column $\bar{N}_{\mathrm{sat}}$, while writing the band-bottom entries (row $x = \bar{N}_{\mathrm{sat}} - N_{\mathrm{sat}}$ of column $\bar{N}_{\mathrm{sat}}$, and row $0$ of column $N_{\mathrm{sat}}$) as
  $$1 - \sum_{k=0}^{N_{\mathrm{sat}}} \nu_{k, n}$$
  instead of $1 - \sum_{k=0}^{\min(n, N_{\mathrm{sat}}) - 1} \nu_{k, n}$.
- **Note**: Because each column $n$ already places $\nu_{0, n}, \nu_{1, n}, \dots, \nu_{M - 1, n}$ in rows $n, n - 1, \dots, n - M + 1$ (where $M = \min(n, N_{\mathrm{sat}})$ matches the $0 \le k \le N_{\mathrm{sat}}$ failure band, with zeros in all rows $x < n - M$ below the band), summing through $k = N_{\mathrm{sat}}$ at the band bottom $x = n - M$ subtracts $\nu_{M, n} > 0$ twice. In particular, column $N_{\mathrm{sat}}$ sums to $1 - \nu_{N_{\mathrm{sat}}, N_{\mathrm{sat}}} < 1$ whenever $N_{\mathrm{sat}} \ge 1$ and $\lambda_{\mathrm{sat}}, T_{\mathrm{mc}} > 0$, violating column stochasticity of $P_f$. Using the exact band bottom $x = n - \min(n, N_{\mathrm{sat}})$ with complementary probability $1 - \sum_{k=0}^{\min(n, N_{\mathrm{sat}}) - 1} \nu_{k, n}$ preserves both the paper's $0 \le k \le N_{\mathrm{sat}}$ banded support and exact column stochasticity.
- **Formalization**:
  - Printed expression & counterexample (`Papers/arxiv_2408_09250/Preliminaries.lean`): `printedFailureBottomEntry`, `printedFailureCol_sum_lt_one`.
  - Amended banded definition, support lemmas, & stochasticity theorem: `failureMatrix`, `failureMatrix_apply_band_bottom`, `failureMatrix_apply_band_interior`, `failureMatrix_apply_lt_band`, `failureMatrix_mem_colStochastic`.

---

### Note 2: Missing Shift $-T_{\mathrm{LV}}$ in Launch-Vehicle Lead-Time Probability $\rho_k$

- **Source location**: `arXiv:2408.09250v1`, Section 2.5.2, Eq. (15).
- **Compiled expression**: For the shifted-exponential launch-vehicle lead-time model $f_{\mathrm{LV}}(t) = \mu_{\mathrm{LV}} e^{-\mu_{\mathrm{LV}} (t - T_{\mathrm{LV}})}$ ($t \ge T_{\mathrm{LV}}$), the compiled formula for $\rho_k = \int_{k T_{\mathrm{mc}}}^{(k+1) T_{\mathrm{mc}}} f_{\mathrm{LV}}(t)\,dt$ writes
  $$\rho_k = \begin{cases} 0 & \text{if } k T_{\mathrm{mc}} < T_{\mathrm{LV}}, \\ e^{-\mu_{\mathrm{LV}} k T_{\mathrm{mc}}}\bigl(1 - e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}}\bigr) & \text{if } k T_{\mathrm{mc}} \ge T_{\mathrm{LV}}, \end{cases}$$
  omitting $-T_{\mathrm{LV}}$ inside the first exponential (writing $k T_{\mathrm{mc}}$ in place of $k T_{\mathrm{mc}} - T_{\mathrm{LV}}$).
- **Note**: Integrating $\mu_{\mathrm{LV}} e^{-\mu_{\mathrm{LV}}(t - T_{\mathrm{LV}})}$ over $[k T_{\mathrm{mc}}, (k+1) T_{\mathrm{mc}}]$ when $T_{\mathrm{LV}} = m T_{\mathrm{mc}}$ ($m \ge 1$) and $k \ge m$ yields $e^{-\mu_{\mathrm{LV}}(k T_{\mathrm{mc}} - T_{\mathrm{LV}})}(1 - e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}})$. Using $e^{-\mu_{\mathrm{LV}} k T_{\mathrm{mc}}}(1 - e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}})$ for $k \ge m$ gives a strictly smaller value at $k = m$ and leaves the total probability mass across all $k \ge 0$ equal to $e^{-\mu_{\mathrm{LV}} m T_{\mathrm{mc}}} < 1$.
- **Formalization**:
  - Printed expression & counterexamples (`Papers/arxiv_2408_09250/Preliminaries.lean`): `printedLeadTimeProb`, `printedLeadTimeProb_lt_integral`, `printedLeadTimeProb_tsum_lt_one`.
  - Amended definition & normalization theorems: `leadTimeProb`, `leadTimeProb_eq_intervalIntegral`, `hasSum_leadTimeProb_one`.

---

### Note 3: Index Shift in Waiting-Period Geometric Series Coefficient $\rho_0^c$

- **Source location**: `arXiv:2408.09250v1`, Section 3, Eq. (27).
- **Compiled expression**: Under $T_{\mathrm{LV}} = m T_{\mathrm{mc}}$, the compiled analytical summation for the unnormalized waiting-period state vector writes
  $$\sum_{k=0}^{m} P_f^k \pi^r + \rho_0^c P_f^{m+1}\bigl(I - e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}} P_f\bigr)^{-1} \pi^r$$
  with coefficient $\rho_0^c$ instead of $\rho_m^c = e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}}$.
- **Note**: For $k \ge m + 1$, the survival probability of waiting at least $k$ time steps after reorder is $\rho_{k-1}^c = e^{-\mu_{\mathrm{LV}} (k - m) T_{\mathrm{mc}}} = e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}} (e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}})^{k - (m+1)}$. Factoring out $P_f^{m+1}$ therefore leaves prefactor $\rho_m^c = e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}}$, whereas $\rho_0^c = 1$ (for $m \ge 1$) inflates the unnormalized vector sum—and hence the waiting duration $T^{\mathrm{wp}}$—by an extraneous additive term of $+1$.
- **Formalization**:
  - Printed expression & counterexample (`Papers/arxiv_2408_09250/DirectStationary.lean`): `printedDirectWaitUnnorm`, `printedDirectWaitUnnorm_sum_gt`.
  - Amended definition & duration identity: `directWaitUnnorm`, `directWaitDuration_eq`.

---

### Note 4: Matrix Multiplication Order in Parking Non-Reordering Transition $P_{r_p/q_p}$

- **Source location**: `arXiv:2408.09250v1`, Section 4.2, Eq. (42).
- **Compiled expression**: The closed-form transition matrix from post-replenishment state $\pi^{q_p}$ to reorder-trigger state $\pi^{r_p}$ is written as
  $$P_{r_p/q_p} = C_{r_p}^- P_{f_p}\bigl(I - P_{f_p} C_{r_p}^+\bigr)^{-1}$$
  instead of $C_{r_p}^- (I - P_{f_p} C_{r_p}^+)^{-1} P_{f_p} = C_{r_p}^- P_{f_p} (I - C_{r_p}^+ P_{f_p})^{-1}$.
- **Note**: Because $\pi^{q_p}$ can itself lie in the reorder region $C_{r_p}^-$, the first step from $\pi^{q_p}$ must apply $P_{f_p}$ before projecting onto the non-reorder continuation states via $C_{r_p}^+$. Placing $(I - P_{f_p} C_{r_p}^+)^{-1}$ on the right applies $C_{r_p}^+$ to $\pi^{q_p}$ first; for $q_p = 1$, $r_p = 0$, and $\eta_0 \in (0, 1)$, column `0` of the printed matrix sums to $2$ instead of $1$, violating column stochasticity.
- **Formalization**:
  - Printed expression & counterexample (`Papers/arxiv_2408_09250/IndirectParkingTransitions.lean`): `printedParkingQToRTransition`, `printedParkingQToR_twoState_sum_eq_two`.
  - Amended definition, Neumann series, & stochasticity: `parkingQToRTransition`, `parkingQToRTransition_eq_right`, `parkingQToRTransition_mem_colStochastic`.

---

### Note 5: Sign of Exponent in Parking Lead-Time Weights $\rho_{p_3}, \rho_{p_4}$

- **Source location**: `arXiv:2408.09250v1`, Section 4.2, Eq. (44).
- **Compiled expression**: In the boundary weight formulas $\rho_{p_3}$ and $\rho_{p_4}$ for the parking-orbit launch-vehicle lead-time split, the compiled text writes $e^{\mu_{\mathrm{LV}} T_{rp}}$ with a positive exponent instead of $e^{-\mu_{\mathrm{LV}} T_{rp}}$.
- **Note**: Under the shifted-exponential lead-time density $\mu_{\mathrm{LV}} e^{-\mu_{\mathrm{LV}}(t - T_{\mathrm{LV}})}$ on $[T_{\mathrm{LV}}, T_{\mathrm{LV}} + T_{rp}]$, the integrated mass is $1 - e^{-\mu_{\mathrm{LV}} T_{rp}} > 0$. Writing $1 - e^{\mu_{\mathrm{LV}} T_{rp}}$ produces a strictly negative probability weight whenever $\mu_{\mathrm{LV}} > 0$ and $T_{rp} > 0$.
- **Formalization**:
  - Printed expression & counterexample (`Papers/arxiv_2408_09250/IndirectParkingTransitions.lean`): `printedParkingRho3`, `printedParkingRho3_neg`.
  - Amended definitions & measure identities: `parkingRho3`, `parkingRho4`, `parkingRho3_eq_shiftedExpMeasure`, `parkingRho4_eq_shiftedExpMeasure`.

---

### Note 6: Upper Summation Limit in Bottom-Row Entries of $P_{f_p}$

- **Source location**: `arXiv:2408.09250v1`, Section 4.2, Eq. (41).
- **Compiled expression**: In the bottom row (stock level $0$) of column $n \ge 1$ of the parking-orbit demand transition matrix $P_{f_p}$, the compiled matrix displays
  $$1 - \sum_{i=0}^{n} \eta_i$$
  (specifically $1 - \sum_{i=0}^{\bar{N}_p} \eta_i$ in the first column $n = \bar{N}_p$) instead of $1 - \sum_{i=0}^{n-1} \eta_i$.
- **Note**: Because rows $n, n-1, \dots, 1$ of column $n$ already carry $\eta_0, \eta_1, \dots, \eta_{n-1}$, subtracting $\sum_{i=0}^n \eta_i$ in row $0$ subtracts $\eta_n$ twice. When $n = \bar{N}_p \ge 1$ and $\eta_{\bar{N}_p} > 0$, column `0` sums to $1 - \eta_{\bar{N}_p} < 1$, violating column stochasticity of $P_{f_p}$.
- **Formalization**:
  - Printed expression & counterexample (`Papers/arxiv_2408_09250/IndirectParkingTransitions.lean`): `printedParkingFailureBottomCol0`, `printedParkingFailureCol0_sum_lt_one`.
  - Amended definition & stochasticity theorem: `parkingFailureMatrix`, `parkingFailureMatrix_mem_colStochastic`.

---

### Note 7: Stability Condition for Unbounded Direct Resupply Optimization

- **Source location**: `arXiv:2408.09250v1`, Section 5.3.2.
- **Compiled formulation**: The design optimization formulation imposes $1 \le q \le q_{\max}$, $N_{\mathrm{sat}} \le r$ (without an upper bound on $r$), and $P(X < N_{\mathrm{sat}}) \le \xi$, without explicitly stating a non-backlog cycle-drift hypothesis $N_{\mathrm{sat}} \lambda_{\mathrm{sat}} T^{\mathrm{wp}} < q$ or strict positivity of $N_{\mathrm{planes}}$ and $p_{\mathrm{holding}}$ (nor nonnegativity $p_{\mathrm{build}}, p_{\mathrm{launch}} \ge 0$ and $\gamma \le 1$).
- **Note**: Without strict positivity $N_{\mathrm{planes}} > 0$ and $p_{\mathrm{holding}} > 0$ together with the non-backlog cycle-drift condition $N_{\mathrm{sat}} \lambda_{\mathrm{sat}} T^{\mathrm{wp}} < q$, the linear holding-cost coercivity lower bound `directHoldingCost_ge_of_drift` fails (for instance, in an overloaded regime where $N_{\mathrm{sat}} \lambda_{\mathrm{sat}} T^{\mathrm{wp}} \ge q$, the stationary stock distribution remains concentrated near low stock levels and $c_{\mathrm{holding}}(q, r)$ remains bounded as $r \to \infty$ rather than diverging linearly in $r$). Whenever $N_{\mathrm{planes}} > 0$, $p_{\mathrm{holding}} > 0$, $p_{\mathrm{build}}, p_{\mathrm{launch}} \ge 0$, $\gamma \le 1$, and every feasible design satisfies $N_{\mathrm{sat}} \lambda_{\mathrm{sat}} T^{\mathrm{wp}} < q$ (which holds for the paper's Table 1 / Table 3 scenarios), the exact cycle balance $q \le N_{\mathrm{sat}} \lambda_{\mathrm{sat}} (T^{\mathrm{np}} + T^{\mathrm{wp}})$ yields linear holding-cost coercivity in $r$, establishing global optimality over the unbounded domain $N_{\mathrm{sat}} \le r$; bounded-box optimality `exists_direct_optimal_design_on_box` also holds over any $r \le R_{\max}$ (matching Section 5.3.3's finite search) without those extra hypotheses.
- **Formalization**:
  - Cycle balance, coercivity, & optimality (`Papers/arxiv_2408_09250/Optimization.lean`): `directCycleSteps_lower_bound`, `directCycleDuration_lower_bound`, `directHoldingCost_ge_of_drift`, `exists_direct_optimal_design`, `exists_direct_optimal_design_on_box`.

## Source & Attribution

- **Title**: *Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain*
- **Creators / Authors**: Seungyeop Han, Takumi Noro, and Koki Ho
- **Identifier & Links**: `arXiv:2408.09250v1` (AAS 24-165, 2024), <https://arxiv.org/abs/2408.09250>
- **Copyright Notice**: Copyright © 2024 Seungyeop Han, Takumi Noro, and Koki Ho
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical deed <https://creativecommons.org/licenses/by/4.0/>, full legal text <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided as-is without warranties of any kind, in accordance with Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation / Modification Notice**: This repository contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint `arXiv:2408.09250v1`, translating its definitions, theorems, and proofs into machine-checked Lean 4 code and documenting the analytical repairs and stability notes in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors (Seungyeop Han, Takumi Noro, or Koki Ho) or their institutions is implied.
