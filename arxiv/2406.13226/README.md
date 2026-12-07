# Formalization of `arXiv:2406.13226v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of I. B. Wadhawan and M. M. Rizvi, *Optimizing Inventory Management through Multiobjective Reverse Logistics with Environmental Impact* (`arXiv:2406.13226v1`).

## Formalization Notes

The notes below record statement discrepancies and formalization notes identified while formalizing the compiled LaTeX source (`main.tex`, `arXiv:2406.13226v1`) in Lean 4.

### 1. Repair-Depot Staircase Holding-Area Coefficient (Section 2 & Appendix Section 7.1)

- **Source location**: `main.tex` lines 201–205 (Section 2, above Eq. (1)) and lines 698–710 (Appendix Section 7.1).
- **Note**: In the Section 2 prose summary preceding Eq. (1), the repair-depot holding area is written as
  $$\mathrm{Area}(\mathrm{XYF}) + m\,\mathrm{Area}(\mathrm{ABC}) + (m - 1)\,\mathrm{Area}(\mathrm{BCDE}) + m\,\mathrm{Area}(\mathrm{DEGF})$$
  (written as $(m - 1)\,\mathrm{BCED}$ in the Section 2 prose), whereas Appendix Section 7.1 lists the six component areas and displays the exact Eq. (1) sum, which evaluates the continuous-time staircase integral over $m$ repair subcycles and carries the triangular-number weight $\frac{m(m - 1)}{2}$ on $\mathrm{Area}(\mathrm{BCDE})$.
- **Formalization & Counterexample**: Both `eq1RepairArea` (Eq. (1)) and `appendixLiteralRepairArea` (the literal Section 2 prose sum) are formalized in [`InventoryTrajectory.lean`](Papers/arxiv_2406_13226/InventoryTrajectory.lean). Theorem `eq1RepairArea_sub_appendixLiteralRepairArea` proves their exact difference $\frac{(m - 1)(m - 2)}{2}\,\mathrm{Area}(\mathrm{BCDE})$, showing they coincide for $m \in \{1, 2\}$ (`eq1RepairArea_eq_appendixLiteralRepairArea_one`, `eq1RepairArea_eq_appendixLiteralRepairArea_two`) and differ strictly whenever $m \ge 3$, $Q_r > 0$, and $R_2(s) < D_r$ (`eq1RepairArea_sub_appendixLiteralRepairArea_pos`).

### 2. Repair-Depot Setup Cost Symbol ($S_n$ vs. $S_r$) (Section 2 & Appendix Sections 7.1, 7.3)

- **Source location**: `main.tex` line 164 (Section 2 parameter table) vs. lines 203, 708, and 774 (Eq. (1) and Eq. (9)).
- **Note**: The parameter table denotes the repair-depot setup cost by $S_r$, whereas Eq. (1) and Eq. (9) typeset the coefficient multiplying $m$ as $S_n$.
- **Formalization**: `ReverseLogisticsParams.setupRepair` uniformly represents $S_r$ across all formulations in [`Defs.lean`](Papers/arxiv_2406_13226/Defs.lean) and [`InventoryTrajectory.lean`](Papers/arxiv_2406_13226/InventoryTrajectory.lean).

### 3. Implicit Unit-Cycle Lower Bound $1 \le T_r$ and Integer Batch Sizes in Models 1–2 (Section 3 & Section 4)

- **Source location**: `main.tex` lines 220–239 (Eq. (3) and Eq. (4), Models 1–2) and lines 318–325 (Table 2).
- **Note**: The displayed mathematical programs Model 1 and Model 2 list only $T_r \le T_p$ and $m, n \in \mathbb{Z}_{\ge 1}$, omitting the lower normalization $1 \le T_r$ (and $Q_p, Q_r \in \mathbb{Z}_{\ge 1}$) used in the Section 4 numerical benchmarks. Without $1 \le T_r$, arbitrarily short repair cycles $T_r \to 0^+$ drive average cost below the reported benchmark optima.
- **Formalization & Counterexample**: Both the literal constraint sets (`model1LiteralSet`, `model2LiteralSet`) and the unit-normalized sets (`model1UnitCycleSet`, `model2UnitCycleSet`) are formalized in [`MipModels.lean`](Papers/arxiv_2406_13226/MipModels.lean). In [`Benchmarks.lean`](Papers/arxiv_2406_13226/Benchmarks.lean), `ex2_literal_without_unit_cycle_lower_bound` exhibits the feasible schedule $(Q_p, Q_r, m, n) = (57, 18, 1, 1) \in \mathrm{model1LiteralSet}$ ($T_r = 0.09 < 1$) achieving strictly lower cost than the Table 2 unit-cycle global optimum $(67, 50, 4, 3)$ (`ex2_qEx2_isModel1UnitCycleOpt_995`).

### 4. Numerical Transcription Notes in Section 4 Tables and Examples

- **Table 1 (`main.tex` lines 283–291)**: Both $T_p = 21/20 = 1.05$ and $T_r = 45/43 \approx 1.04651$ are printed as `1.05` (rounded to two decimal places; `ex1_cycle_lengths_and_unit_feasible` proves $|45/43 - 21/20| = 3/860 < 1/200$).
- **Table 2 Row 1 (`main.tex` line 320)**: Row 1 lists $s = 0.5$ alongside cost `829.6`. Exact rational evaluation at $s = 1/2$ yields $701346801 / 802000 \approx 874.50$, whereas `829.6` is the one-decimal-place rounding of the cost at $s = 0.05 = 1/20$ ($665328801 / 802000 \approx 829.59$), which lies below the no-shortage threshold $s_{\min} = 333/667 \approx 0.49925$ (`ex2_minRecoveryProp_eq`, `ex2_table2_costs`).
- **Example 4.3 (`main.tex` lines 350–353)**: The reported value $s = 0.2$ yields $R_1 + R_2(0.2) = 960 < 1000 = D_r$, violating the no-shortage constraint $D_r \le R_1 + R_2(s)$ whose minimum feasible value is $s_{\min} = 1/4 = 0.25$ (`ex3_admissible_and_minRecoveryProp`, `ex3_s_point_two_shortage`). Furthermore, `scheduleCost` at $(143, 1001, 1, 7)$ and $s = 0.2$ evaluates to $23140807 / 25025 \approx 924.71$ rather than $924.07$ (`ex3_cost_evaluations`).

### 5. Weak vs. Strict Pareto Efficiency in Algorithms 1–2 and Example 4.5 (Section 4.2 & Appendix Section 7.2)

- **Source location**: `main.tex` lines 554–556 (Section 4.2 Analysis) and lines 726–752 (Appendix Section 7.2, Algorithms 1 and 2).
- **Note**: Algorithm 1 Step 5(b) and Algorithm 2 Step 4(b) determine weakly efficient points yet conclude in Step 6 / Step 5 that all recorded points are Pareto points. In Example 4.5, the analytical Pareto front is the line segment $4 y_0 + y_1 = 240$ for $y_0 \in [48.5, 58.5]$ (`ex5_paretoFront_eq`), attained uniquely by $(Q_p, Q_r, m, n) = (40, 50, 1, 5)$ for $s \in [0, 1]$ (`ex5_paretoSet_eq`). The horizontal segment $[59.00, 69.60] \times \{6.00\}$ at $s = 1$ discussed in Section 4.2 consists of weakly Pareto-efficient schedules (`IsModel3WeaklyEfficient`) that minimize $f_2(s)$ at $s = 1$ (`isModel3WeaklyEfficient_of_eq_one`) but are strictly Pareto-dominated in $f_1$ by $((40, 50, 1, 5), 1)$ (`ex5_weak_not_strict_pareto_at_s_one`). Similarly, in general multiobjective problems with non-unique subproblem minimizers, pairwise non-dominance filtering in Algorithm 1 (`alg1RetainsLeft_sharpness_mem_feasible`) and epigraph minimization in Algorithm 2 (`exists_isPsEpigraphOpt_not_isEfficient`) guarantee weak Pareto efficiency (`Multiobjective.IsWeaklyEfficient`) rather than strict Pareto efficiency (`Multiobjective.IsEfficient`).

## Source & Attribution

- **Title**: *Optimizing Inventory Management through Multiobjective Reverse Logistics with Environmental Impact*
- **Author(s)**: I. B. Wadhawan, M. M. Rizvi
- **Copyright**: Copyright © 2024 I. B. Wadhawan, M. M. Rizvi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.13226 (`arXiv:2406.13226v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All compiled analytical formulations, continuous-time depot inventory integrals, single-objective mixed-integer programming models (Models 1 and 2), parameter sensitivity monotonicity laws, multiobjective scalarization methods ($P_{\hat{x}}^k$ and $PS$), bi-objective Model 3 Pareto characterizations, and numerical benchmarks (Sections 2–4 and Appendix Sections 7.1–7.3 of `main.tex`) are formalized. Where the compiled LaTeX source contains minor typographical or normalization discrepancies (such as the unit-cycle lower bound $1 \le T_r$ in discrete MIP tables, the staircase coefficient in prose summaries, or weak vs. strict Pareto efficiency in Algorithms 1–2), both the literal expressions and the exact corrected results are proved and documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2406_13226.lean`](Papers/arxiv_2406_13226/): Top-level umbrella module exporting all seven formalization modules below.
- [`Defs.lean`](Papers/arxiv_2406_13226/Defs.lean): System parameters (`ReverseLogisticsParams`, `AdmissibleParams`), integer batch-and-cycle schedules (`BatchSchedule`, `IsPositiveSchedule`), cycle durations (`newCycleLen`, `repairCycleLen`, `totalCycleLen`), return/loss/waste flow rates and exact mass conservation (`material_flow_conservation`), environmental waste-disposal cost (`wasteCost`), and minimum repair-depot recovery proportion (`minRecoveryProp`).
- [`InventoryTrajectory.lean`](Papers/arxiv_2406_13226/InventoryTrajectory.lean): Supply-depot and repair-depot holding-area decompositions (`areaKLM`–`areaDEGF`), staircase area discrepancy (`eq1RepairArea_sub_appendixLiteralRepairArea`), continuous-time sawtooth inventory trajectories (`supplyInventory`, `repairInventory`) with exact `intervalIntegral` evaluation (`inventoryCost_eq_integral`), and the parallel-flow model (`parallelInventoryCost`, `parallelInventoryCost_eq_inventoryCost_of_eq_cycleLen`).
- [`MipModels.lean`](Papers/arxiv_2406_13226/MipModels.lean): Single-objective MIP feasible sets and global optimality predicates (`model1LiteralSet`, `model1UnitCycleSet`, `IsModel1UnitCycleOpt`, `model2LiteralSet`, `model2UnitCycleSet`, `IsModel2UnitCycleOpt`), exact reduction of variable-$s$ optimization to fixed-$s$ optimization at `minRecoveryProp` (`isModel2UnitCycleOpt_iff`), parameter sensitivity monotonicity laws, continuous EOQ cycle-count minimizers (`optContinuousCyclesNew`, `optContinuousCyclesRepair`), quadratic coercivity (`inventoryCost_ge_setup_add_coercivity`), and global MIP attainment (`exists_isModel1UnitCycleOpt`, `exists_isModel2UnitCycleOpt`).
- [`FvcScalarization.lean`](Papers/arxiv_2406_13226/FvcScalarization.lean): Feasible-value-constraint scalarization ($P_{\hat{x}}^k$), weight equalization (`HasEqualWeightedValues`), equal-weighted-value ray subproblems (`IsRayOptimal`), equivalence with $\varepsilon$-constraint scalarization, unconditional weak Pareto efficiency, strict Pareto efficiency of common solutions (`isEfficient_of_fvcOptimal_fin_two`), non-convex completeness, and pairwise non-dominance filtering (`alg1RetainsLeft`, `alg1RetainsRight`).
- [`PsScalarization.lean`](Papers/arxiv_2406_13226/PsScalarization.lean): Pascoletti–Serafini goal-attainment scalarization ($PS$), epigraph-to-maximum equivalence (`isPsEpigraphOpt_iff_isMinOn_psObj`), Chebyshev objective bridge, unconditional weak Pareto efficiency, strict Pareto efficiency under uniqueness or tie-breaking, non-convex completeness, and sharpness counterexamples.
- [`Benchmarks.lean`](Papers/arxiv_2406_13226/Benchmarks.lean): Section 4 numerical benchmarks (Examples 4.1–4.4, Tables 1–2), exact rational evaluations and decimal rounding bounds, global discrete MIP optimality proofs over all positive integer schedules under $1 \le T_r \le T_p$, Section 4.1(ii) $+72.36\%$ holding-cost sensitivity shift, and source discrepancy witnesses.
- [`MultiobjectiveModel.lean`](Papers/arxiv_2406_13226/MultiobjectiveModel.lean): Bi-objective Model 3 formulation (`model3Obj`, `IsModel3Efficient`, `IsModel3WeaklyEfficient`), general Pareto characterization (`isModel3Efficient_iff`), closed-form analytical Pareto set and Pareto front of Example 4.5 (`ex5_paretoSet_eq`, `ex5_paretoFront_eq`), utopia recovery at $u = (-70, -1000)$, and weak-vs-strict Pareto separation witnesses at $s = 1$.
