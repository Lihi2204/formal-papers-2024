# Formalization of `arXiv:2405.16500`: Optimal Intervention Strategies and Cost-Effectiveness Analysis for Tuberculosis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, dynamical analysis, Pontryagin optimal control theory, epidemiological indices, and cost-effectiveness framework of Chhetri et al. (`arXiv:2405.16500`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies were identified while formalizing the compiled source `main.tex` (`arXiv:2405.16500`). Each mathematical discrepancy is witnessed by a formal counterexample in [`Errata.lean`](Papers/arxiv_2405_16500/Errata.lean), and the amended formulations are proved in [`Model.lean`](Papers/arxiv_2405_16500/Model.lean) and [`Pontryagin.lean`](Papers/arxiv_2405_16500/Pontryagin.lean) under standard Lean axioms.

### 1. Section 2.1 (Theorem 1, `main.tex:228–257`): Feasible Region `Ω` and Population Inequality

- **Source statement**: Defines `Ω = {(U(t), T_l(t), T_d(t), T_t(t), R(t)) | N(t) ≤ b/ω, t ≥ 0}` without requiring componentwise nonnegativity `U, T_l, T_d, T_t, R ≥ 0` or `ω > 0`, and writes `N(t) = b/ω + C e^{-ω t}` after integrating `dN/dt ≤ b - ω N`.
- **Note**: Without componentwise nonnegativity, `Ω` is unbounded in norm and is not positively invariant (negative compartment values allow `dN/dt > 0` on the hyperplane `N = b/ω`). Moreover, integrating the differential inequality `dN/dt ≤ b - ω N` yields an upper bound `N(t) ≤ b/ω + (N(0) - b/ω) e^{-ω t}` rather than equality whenever compartment death rates differ (`ω < μ_2` or `ω < μ_3 + σ`).
- **Formalization & witness**: [`Model.lean`](Papers/arxiv_2405_16500/Model.lean) defines `tbFeasibleRegion` with componentwise nonnegativity and proves positive invariance (`tbFeasibleRegion_positivelyInvariant`) and attraction (`tbFeasibleRegion_attracting`, `tendsto_infDist_tbFeasibleRegion_zero`) for `p.Nonneg` and `0 < p.omega`. [`Errata.lean`](Papers/arxiv_2405_16500/Errata.lean) proves `tbNaiveRegion_unbounded`, `tbNaiveRegion_not_positivelyInvariant`, `table2_totalPop_deriv_strict_ineq`, and `table2_totalPop_ne_exp_formula`.

### 2. Section 2.2 (`main.tex:261–264`): Disease-Free Equilibrium `E_0`

- **Source statement**: States that setting `T_l = T_d = T_t = 0` yields the disease-free equilibrium `E_0 = (b / (λ_1 + μ_1), 0, 0, 0, 0)`.
- **Note**: Evaluating equation `(2.3)` (`dT_d/dt = λ_1 U + λ_3 T_l - (λ_4 + μ_3 + σ) T_d + λ_6 T_t + λ_7 R`) at `E_0` gives `λ_1 b / (λ_1 + μ_1)`, which is strictly positive whenever `λ_1 > 0` and `b > 0` (such as `λ_1 = 0.083`, `b = 304.17` in Table 2).
- **Formalization & witness**: `tbDriftVF_tbDFE_eq_zero_iff` in [`Model.lean`](Papers/arxiv_2405_16500/Model.lean) proves `tbDriftVF p (tbDFE p) = 0 ↔ p.lambda1 = 0 ∨ p.b = 0`; `tbDriftVF_table2DFE_coord2_pos` in [`Errata.lean`](Papers/arxiv_2405_16500/Errata.lean) evaluates the `T_d` drift at `tbDFE table2TBParams` as `2524611 / 8380 > 0`.

### 3. Section 2.4 (`main.tex:314–317`): Sign Convention in Next-Generation Matrix `F_j V_j^{-1}`

- **Source statement**: Writes the infectious subsystem with transfer Jacobian `V_j` having negative diagonal entries (`dI/dt = F + V`) and states that `R_0` is the largest eigenvalue of `F_j V_j^{-1}` at `E_0`.
- **Note**: Because `V_j` carries the negative signs of the outflow rates, `F_j V_j^{-1}` at `E_0` has eigenvalues `{-R_0, 0}` (so its largest real eigenvalue is `0` when `R_0 > 0`), whereas the standard next-generation matrix `-F_j V_j^{-1}` has eigenvalues `{0, R_0}` and largest eigenvalue `R_0`.
- **Formalization & witness**: [`Model.lean`](Papers/arxiv_2405_16500/Model.lean) proves `isGreatest_eigenvalue_neg_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE` (for `-F_j V_j^{-1}`) and `isGreatest_eigenvalue_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE` (for `F_j V_j^{-1}`); `table2_ngm_sign_discrepancy` in [`Errata.lean`](Papers/arxiv_2405_16500/Errata.lean) instantiates both on `table2TBParams`.

### 4. Section 2.5 (Theorems 2–3, `main.tex:329–344`): Local ODE Existence Hypotheses and Domain

- **Source statement**: Theorem 2 assumes `|t - t_0| ≤ a`, `‖x - x_0‖ ≤ b`, and a Lipschitz condition in `x`, omitting `a, b > 0` and continuity of `f` in `t`; Theorem 3 concludes existence of a unique solution "within the domain `D`" rather than on a shrunk subinterval `[t_0 - δ, t_0 + δ]` (`0 < δ ≤ a`).
- **Note**: Without continuity in `t`, the `x`-independent function `f(t, x) = if t < 0 then -1 else 1` is globally `1`-Lipschitz in `x` yet admits no continuous solution through `(0, 0)` on any `[-δ, δ]` (`δ > 0`). Furthermore, on the box `|t| ≤ 1`, `‖x - x_0‖ ≤ 1` around `table2ScaledInitialState`, no trajectory can remain inside `closedBall x_0 1` across all of `[-1, 1]`.
- **Formalization & witness**: `local_existence_uniqueness_lipschitz` and `tbUncontrolled_local_existence_uniqueness` in [`Model.lean`](Papers/arxiv_2405_16500/Model.lean) formalize the repaired Picard–Lindelöf theorems on `[t_0 - δ, t_0 + δ]`; `th2_discontinuous_counterexample` and `th3_full_domain_counterexample` in [`Errata.lean`](Papers/arxiv_2405_16500/Errata.lean) prove both counterexamples.

### 5. Section 3.2 (Eq. (3.21), `main.tex:548`) and Section 3.3 (`main.tex:693`): Adjoint Equation for `λ_{T_t}` and Aggregate Control Notation

- **Source statement**: Line 548 writes `dλ_{T_t}/dt = -{1 - λ_{T_t}(λ_5 + λ_6 + μ_{3T} + μ_{3M} + μ_{3D} + μ_4) + λ_R λ_5}`, omitting the term `+ λ_{T_d} λ_6` arising from `+λ_{T_d} λ_6 T_t` in the Hamiltonian. In Section 3.3 (`main.tex:693`), the triple-intervention sum prints `μ_T^* + μ_M^* + = ...` with `μ_D^*` omitted on the left-hand side.
- **Note**: Computing `-∂H/∂T_t` directly from the Hamiltonian gives `-(1 - λ_{T_t}(λ_5 + λ_6 + μ_{3T} + μ_{3M} + μ_{3D} + μ_4) + λ_{T_d} λ_6 + λ_R λ_5)`, which differs from the printed expression by `-λ_{T_d} λ_6` (`-891 / 10000` at `λ = e_2`, `u = 0` for `table2TBParams`).
- **Formalization & witness**: [`Pontryagin.lean`](Papers/arxiv_2405_16500/Pontryagin.lean) includes `lam 2 * p.lambda6` in `tbAdjointRHS` and proves `hasDerivAt_tbHamiltonian_coord3`, alongside `tbAggregateTPT_add_MN_add_D_optimal`; `table2_adjointTT_discrepancy` in [`Errata.lean`](Papers/arxiv_2405_16500/Errata.lean) exhibits the exact `-891 / 10000` discrepancy.

### 6. Section 4 (`main.tex:627–638, 848, 856`): Initial Population `N(0)` and Incidence Formula

- **Source statement**: Table 2 lists `N(0) = 1.1 × 10^9` alongside initial compartment values `U(0) = 7557 × 10^5`, `T_l(0) = 3443 × 10^5`, `T_d(0) = 2310 × 10^4`, `T_t(0) = 1892 × 10^3`, `R(0) = 1608.2 × 10^2`. Line 848 defines incidence as new cases over one year divided by `N(0) * 365`, whereas line 856 computes `(T_l(t) + T_d(t) + T_t(t)) / N(0)` without the `365` factor and reports `183.5` per `100,000` for 2021.
- **Note**: The five Table 2 initial compartments sum to `1,125,152,820 ≠ 1.1 × 10^9`, the two incidence formulas differ by a factor of `365`, and none of the four formula/denominator combinations at `t = 0` equals `183.5 / 100,000`.
- **Formalization & witness**: `table2InitialState_sum_eq` and `table2_incidence_factor365_and_mismatch` in [`Errata.lean`](Papers/arxiv_2405_16500/Errata.lean) prove these exact arithmetic identities.

### 7. Section 5 (`main.tex:1139–1140, 1161–1167, 1180, 1190`): Scaled 2025 Cost-Effectiveness Tables

- **Source statement**: Scales the 2025 costs (Table 11) by `36928638.28` and averted cases by `77056.52` to form Tables 12 and 13, printing `1.2999` for scaled averted cases of `TPT and MN`, printing `1.190` as the ICER of `TPT, MN, and D`, and comparing `1.190` against the `1.190` threshold (`CET`).
- **Note**: Dividing the unrounded 2025 entries yields `100105.45 / 77056.52 ≈ 1.2991 < 1.2992` (rather than `1.2999`) and an exact unrounded ICER for `TPT, MN, and D` vs. `TPT and MN` of `173066624518748 / 151227389836385 ≈ 1.1444 < 1.190`, whereas computing the ICER directly from the printed rounded entries `(1.0113, 1.2999)` and `(1.0356, 1.3203)` yields `81 / 68 ≈ 1.1912 > 1.190`.
- **Formalization & witness**: [`CostEffectiveness.lean`](Papers/arxiv_2405_16500/CostEffectiveness.lean) proves the exact rational values and threshold orderings (`tbStrategyScaledICER_tpt_mn_d_eq`, `tbStrategyScaledICER_tpt_mn_d_lt_cet`, `rounded_table_tpt_mn_d_icer_eq`, `cet_lt_rounded_table_tpt_mn_d_icer`); `table_2025_cea_discrepancies` in [`Errata.lean`](Papers/arxiv_2405_16500/Errata.lean) bundles all three discrepancies.

## Source & Attribution

- **Title**: *Optimal Intervention Strategies and Cost-effectiveness Analysis study of Tuberculosis with reference to TPT, Malnutrition and Diabetes Management*
- **Author(s)**: Sushil Chhetri, Krishna Kiran Vamsi Dasu, K N Kavya, Sharath B N, Uma Shankar S, Somashekar N, Vineet Kumar Chadda
- **Copyright**: Copyright © 2024 Sushil Chhetri, Krishna Kiran Vamsi Dasu, K N Kavya, Sharath B N, Uma Shankar S, Somashekar N, Vineet Kumar Chadda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16500 (`arXiv:2405.16500v1`, submitted 2024-05-26); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, theorems, proofs, and exact algebraic/rational table identities in the compiled preprint `main.tex` (`arXiv:2405.16500v1`), under standard Lean axioms:

- **Section 2 (Compartmental TB Dynamics)**: five-compartment ODE system `(U, T_l, T_d, T_t, R)`, boundary inwardness (`dU/dt|_{U=0} = b > 0`), nonnegativity and strict positivity of solutions from strictly positive initial values (`tbDriftVF_pos_of_pos`, `tbDriftVF_global_pos`, `existsUnique_tbGlobalSolution_pos`), differential inequality `dN/dt ≤ b - ω N`, `limsup_{t → ∞} N(t) ≤ b / ω`, positive invariance and attraction of the biologically feasible region `Ω` (Theorem 1), global `[0, ∞)` existence and uniqueness, disease-free equilibrium candidate `E_0` and endemic equilibrium `E^*`, next-generation matrix `F_j V_j^{-1}` and basic reproduction number `R_0`, local Cauchy–Lipschitz / Picard–Lindelöf existence and uniqueness (Theorems 2–3), and exact partial-derivative signs of `R_0` with respect to `(λ_2, b, λ_1, λ_3, μ_1, μ_2)`.
- **Section 3 (Optimal Control)**: nine-channel control-affine intervention model (`TPT`, `MN`, `D`), compact convex admissible control box `U_c`, quadratic-effort plus disease-burden objective functional `J`, Carathéodory well-posedness and forward invariance on `[0, T]`, convexity and quadratic coercivity of the running Lagrangian, existence of optimal controls via Arzelà–Ascoli and weak-`L²` lower semicontinuity (Theorem 4), Pontryagin Hamiltonian and adjoint ODE system with terminal transversality `λ(T) = 0`, Pontryagin Maximum Principle necessity deriving a unique backward Carathéodory adjoint trajectory and a.e. Hamiltonian minimization from any optimal pair (`pontryagin_tbOptimalControl_necessity`), full classical optimality system combining Theorem 4 with PMP necessity (`exists_tbOptimalControl_with_adjoint`), interior stationarity `∂H/∂u_k = 0`, clamped feedback characterization `μ_{1T}^*`–`μ_{3D}^*` with uniqueness of the pointwise Hamiltonian minimizer on `U_c`, and aggregate single/multiple intervention formulas.
- **Section 4 (Pseudo-Prevalence and Incidence)**: definitions, positivity/nonnegativity, bounds, monotonicity in state variables, antitonicity in `N(0)`, and the exact scaling relation `annualIncidence N0 (T_l + T_d + T_t) = pseudoPrevalence N0 x / 365`.
- **Section 5 (Cost-Effectiveness Analysis)**: `ACER`, `AIR`, and `ICER`, four-quadrant classification (`NE`, `NW`, `SW`, `SE`) on the cost-effectiveness plane, cost-effectiveness threshold (`CET`) vs. frontier-slope criteria, finite-strategy maximum-ICER selection below `CET`, positive column-scaling invariance, and exact rational verification of the 2025 strategy data.

Numerical Runge–Kutta / Forward–Backward Sweep trajectory plots, simulation tables, and Latin hypercube PRCC sampling plots in Sections 2.6, 3.3–3.5, and 4 are empirical simulation outputs rather than deductive theorems (whereas the analytical aggregate-control formulas in Section 3.4, the analytical pseudo-prevalence and incidence formulas in Section 4, the calibrated parameter values from Table 2, and the exact rational entries of the 2025 cost-effectiveness tables in Section 5 are formalized and verified directly). Statement discrepancies found in the compiled preprint are documented with formal counterexamples in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2405_16500/Errata.lean).

## Module Map

- [`Defs.lean`](Papers/arxiv_2405_16500/Defs.lean) — Model parameters (`TBParams`), baseline Table 2 constants (`table2TBParams`, `table2ScaledInitialState`, `table2InitialState`, `table2CostWeights`), vector fields (`tbDriftVF`, `tbControlledVF`), `tbBasicReprodNum`, `tbFeasibleRegion`, `ControlBounds`, `admissibleControlSet`, `CostWeights`, `tbLagrangian`, `tbCostFunctional`, `CEAQuadrant`, and `TBStrategy`.
- [`Model.lean`](Papers/arxiv_2405_16500/Model.lean) — Nonnegativity, strict positivity (`tbDriftVF_pos_of_pos`, `tbDriftVF_global_pos`, `existsUnique_tbGlobalSolution_pos`), boundedness, `limsup` bound, and attraction of `tbFeasibleRegion` (Theorem 1), global `[0, ∞)` well-posedness, equilibria `E_0` and `E^*`, next-generation matrix spectral analysis, local Cauchy–Lipschitz well-posedness (Theorems 2–3), and partial-derivative sensitivity of `tbBasicReprodNum`.
- [`OptimalControl.lean`](Papers/arxiv_2405_16500/OptimalControl.lean) — Admissible controlled processes, Carathéodory existence and uniqueness, forward invariance of the feasible region, convexity and coercivity of `tbLagrangian`, and existence of optimal controls (Theorem 4).
- [`Pontryagin.lean`](Papers/arxiv_2405_16500/Pontryagin.lean) — Pontryagin Hamiltonian `tbHamiltonian`, adjoint system `tbAdjointRHS` and transversality `IsTBAdjointSolution`, coordinate partial derivatives, interior stationarity, pointwise Hamiltonian minimization and clamped feedback characterization `tbOptimalControl` (`μ_{1T}^*`–`μ_{3D}^*`), Pontryagin Maximum Principle necessity (`pontryagin_tbOptimalControl_necessity`) and full classical optimality system (`exists_tbOptimalControl_with_adjoint`), aggregate intervention sums (`tbAggregateTPT`, `tbAggregateMN`, `tbAggregateD`), and cost-functional specializations.
- [`CostEffectiveness.lean`](Papers/arxiv_2405_16500/CostEffectiveness.lean) — `pseudoPrevalence`, `annualIncidence`, `acer`, `air`, `icer`, `icerOrigin`, `CEAQuadrant` classification, `CET` frontier geometry, column-scaling invariance, and exact rational verification of the 2025 strategy tables.
- [`Errata.lean`](Papers/arxiv_2405_16500/Errata.lean) — Formal counterexamples witnessing the compiled-source discrepancies cataloged in `## Formalization Notes`.
