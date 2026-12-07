# Formalization of *A Hyper-Transformer model for Controllable Pareto Front Learning with Split Feasibility Constraints*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Mathematical discrepancies identified in `cas-sc-template.tex`
(`arXiv:2402.05955v1`, *"A Hyper-Transformer model for Controllable Pareto Front Learning with
Split Feasibility Constraints"* by Tran Anh Tuan, Nguyen Viet Dung, and Tran Ngoc Thang) during
formalization. Each entry below cites the exact location in `cas-sc-template.tex`, is established
by an explicit counterexample theorem proved under standard Lean axioms in `Papers.arxiv_2402_05955`,
and is accompanied by a sharp amended theorem.

### 1. Section 2 — Pareto Stationarity vs. Pareto Optimality (`cas-sc-template.tex:334-340, 346-348`)

- **Claim in source**: The unlabelled Proposition at `cas-sc-template.tex:346-348` (`arXiv:2402.05955v1`)
  asserts that `x^*` is Pareto optimal for Problem `(MOP)` if and only if `x^*` is Pareto
  stationary (defined at `cas-sc-template.tex:334-340` by `∀ d ∈ X, max_i ∇f_i(x^*)^T d ≥ 0`).
- **Note**:
  1. Even for unconstrained (`X = ℝ^n`) smooth convex `(MOP)`, Pareto stationarity/criticality
     characterizes *weak* Pareto optimality rather than strict Pareto optimality: at `x^* = 1` for
     `F(x) = (0, x^2)` on `ℝ`, `x^*` is smooth, convex, and Pareto stationary/critical yet dominated
     by `x = 0` (`Papers.arxiv_2402_05955.counterexample_prop2_1_stationary_not_efficient`).
  2. When `X` is a constrained subset, quantifying literally over `d ∈ X` instead of feasible
     directions `x - x^*` (`x ∈ X`) allows feasible smooth convex problems to satisfy literal Pareto
     stationarity at points that are neither weakly nor strictly Pareto optimal (`X = [1, 2]`,
     `F(x) = (x, x)`, `x^* = 2`: `Papers.arxiv_2402_05955.counterexample_prop2_1_literal_direction_mismatch`).
- **Formalization**: Using feasible directions `x - x^*` (`IsConstrainedParetoStationary`), constrained
  weak Pareto optimality holds iff `IsConstrainedParetoStationary` for differentiable convex
  objectives (`Papers.arxiv_2402_05955.isWeaklyEfficient_iff_isConstrainedParetoStationary`), and
  strict Pareto optimality holds under strict convexity
  (`Papers.arxiv_2402_05955.isEfficient_iff_isConstrainedParetoStationary_of_strictConvexOn`).

### 2. Section 3.2 — Proposition 3.1 Converse (`cas-sc-template.tex:399, 409-416`)

- **Claim in source**: Proposition 3.1 (`cas-sc-template.tex:409-411`, proof `412-416`,
  `arXiv:2402.05955v1`) states that if `y^*` solves `(OSP)` and `x^* ∈ X` satisfies `F(x^*) ≤ y^*`
  and `F(x^*) ∈ Q`, then `x^*` solves `(SP)`, assuming only that `S` is monotonically increasing on
  `Y` (`x_1 ≻ x_2 ⇒ S(x_1) > S(x_2)`, `cas-sc-template.tex:369, 399`).
- **Note**: In the proof (`cas-sc-template.tex:415`), `F(x^*) ≤ y^*` need not be strict in
  every coordinate (`F(x^*) ⊀ y^*`), so strict-dominance monotonicity alone does not yield
  `S(F(x^*)) ≤ S(y^*)`. On `X = [0, 1]`, `F(x) = (0, x)`, `Q = [0, 1]^2`, `S(y) = y_1 - y_2`,
  `y^* = (0, 1)` is `(OSP)`-optimal while `x^* = 0` (`F(x^*) = (0, 0) ≤ y^*`) fails
  `(SP)`-optimality (`Papers.arxiv_2402_05955.counterexample_prop3_1_monotonicallyIncreasing`).
- **Formalization**: Assuming componentwise nondecreasing `S` (`MonotoneOn S (outcomeSet X F)` /
  `IsNondecreasingOn`), or continuity plus strict dominance monotonicity on `upperImage X F`, yields
  the converse (`Papers.arxiv_2402_05955.IsOspOptimal.to_isSpOptimal_of_monotoneOn`,
  `IsOspOptimal.to_isSpOptimal_of_isNondecreasingOn`,
  `IsOspOptimal.to_isSpOptimal_of_continuousOn_isStrictlyMonotoneDomOn`).

### 3. Section 3.2 — Proposition 3.2 Closedness Without Compactness (`cas-sc-template.tex:419-426`)

- **Claim in source**: Proposition 3.2 (`cas-sc-template.tex:419-426`, `arXiv:2402.05955v1`)
  unqualifiedly asserts `Y^+` is closed and `∂Y^+ = Y^+_{WE}`.
- **Note**: Without compactness of `X` and continuity of `F`, even a closed convex set `X`
  with smooth convex objectives can produce a non-closed `Y^+` with `∂Y^+ ≠ Y^+_{WE}`: for
  `X = [1, ∞)` and `F(x) = (0, 1/x)`, `(0, 0) ∈ ∂Y^+ \ Y^+`
  (`Papers.arxiv_2402_05955.counterexample_prop3_2_noncompact`).
- **Formalization**: Under `IsCompact X` and `ContinuousOn F X`, `Y^+` is closed and `frontier Y^+ = Y^+_{WE}`
  (`Papers.arxiv_2402_05955.isClosed_upperImage`, `frontier_upperImage_eq_weakParetoSet`).

### 4. Section 3.2 — Proposition 3.3 Forward Implication Without Normality of `Q` (`cas-sc-template.tex:433-440`)

- **Claim in source**: Proposition 3.3 (`cas-sc-template.tex:433-435`, proof `436-440`,
  `arXiv:2402.05955v1`) asserts without hypotheses on `Q` that any optimal solution `y^*` of `(OSP)`
  is optimal for `(OSP+)`.
- **Note**: In `cas-sc-template.tex:437`, a point `ȳ ∈ Y^+_{WE} ∩ Q` is dominated by some
  `y ∈ Y_{WE}`, yet `y` need not belong to `Q`. For `X = [0, 1]`, `F(x) = (x, 1-x)`,
  `Q = conv{(1, 0), (0, 2)}`, and `S(y) = 10 y_1 + y_2`, `y^* = (1, 0)` is `(OSP)`-optimal whereas
  `(0, 2) ∈ Y^+_{WE} ∩ Q` strictly lowers `S`
  (`Papers.arxiv_2402_05955.counterexample_prop3_3_without_normal_Q`).
- **Formalization**: Assuming compactness of `X`, continuity of `F`, monotonicity of `S` on `Y^+`, and either
  orthant-normality `IsNormalInNonneg Q` (with `0 ≤ F`) or downward closure `IsLowerSet Q`, every
  `(OSP)`-optimal solution is `(OSP+)`-optimal
  (`Papers.arxiv_2402_05955.IsOspOptimal.to_isOspPlusOptimal_of_isNormalInNonneg`,
  `IsOspOptimal.to_isOspPlusOptimal_of_isLowerSet`).

### 5. Section 3.2 — Normality Definition and Proposition 3.4 Nonnegativity Hypothesis (`cas-sc-template.tex:417, 452-457`)

- **Claim in source**: Line 417 defines `G ⊂ ℝ^m` as normal if `x' ≤ x, x ∈ G ⇒ x' ∈ G` across
  `ℝ^m`, and Proposition 3.4 (`cas-sc-template.tex:452-454`, `arXiv:2402.05955v1`) assumes `Q ⊂ ℝ^m_+`
  is normal and concludes `(OSP+)` and `(\overline{OSP})` have identical optimal solution sets.
- **Note**:
  1. Literally downward-closed subsets of `ℝ^m_+` must be empty
     (`Multiobjective.eq_empty_of_subset_Ici_zero_of_isLowerSet`); Tuy's monotonicity normality
     (`IsNormalInNonneg`) restricts `0 ≤ x' ≤ x`.
  2. Even with `IsNormalInNonneg Q`, Proposition 3.4 omits `Y ⊂ ℝ^m_+` (`∀ x ∈ X, 0 ≤ F x`): for
     `X = [0, 1]`, `F(x) = x - 1`, `Q = [0, 1]`, `S(y) = y`, `(OSP+)` is empty while `0` is
     `(\overline{OSP})`-optimal (`Papers.arxiv_2402_05955.counterexample_prop3_4_negative_outcome`).
- **Formalization**: Assuming `∀ x ∈ X, 0 ≤ F x`, `IsNormalInNonneg Q`, `IsCompact X`, `ContinuousOn F X`,
  and monotonicity/strict dominance monotonicity of `S`, the optimal solution sets of `(OSP+)` and
  `(\overline{OSP})` coincide (`Papers.arxiv_2402_05955.ospPlusMinSet_eq_ospBarMinSet_of_isNormalInNonneg`;
  and without nonnegativity when `IsLowerSet Q`, `ospPlusMinSet_eq_ospBarMinSet_of_isLowerSet`).

### 6. Section 3.2 — Proposition 3.5 Pseudoconvexity of `(\overline{ESP})` (`cas-sc-template.tex:458-465`)

- **Claim in source**: Proposition 3.5 (`cas-sc-template.tex:458-460`, proof `461-465`,
  `arXiv:2402.05955v1`) claims `(\overline{OSP})` is pseudoconvex in `y` and `(\overline{ESP})` is
  pseudoconvex in `(x, y)` (asserting in the proof that `S(F(x))` is convex).
- **Note**:
  1. `S(F(x))` need not be convex when `S` is strictly increasing and pseudoconvex on `Y^+` (`X = [0, 2]`,
     `F(x) = x`, `S(y) = -(y + 1)^{-1}`: `Papers.arxiv_2402_05955.counterexample_prop3_5_comp_not_convex`).
  2. The literal statement fails pseudoconvexity of `p ↦ S(F(p.1))` on `(\overline{ESP})` when `S`
     has a negative partial derivative while remaining strictly dominance-monotone along `outcomeSet X F`
     (`X = [0, 1]`, `F(x) = (x^2, 1 - x)`, `Q = [0, 1]^2`, `S(y) = -(y_1 + 1)^2`:
     `Papers.arxiv_2402_05955.counterexample_prop3_5_literal_espBar_not_pseudoconvex`).
- **Formalization**: Requiring differentiability and nonnegative objective-space partial derivatives
  `0 ≤ ∇S(y)_i` on `outcomeSet X F` (implied by local monotonicity via
  `nonneg_gradient_of_monotoneOn_nhds`) ensures pseudoconvexity of `(\overline{ESP})` on the
  Hilbert product `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`
  (`Papers.arxiv_2402_05955.isPseudoConvexOn_espBar`, alongside `isPseudoConvexOn_ospBar`).

### 7. Section 4 — Box Normality, Problem `(LP)` Lower-Bound Omission, and Theorem 4.1 (`cas-sc-template.tex:471-481`)

- **Claim in source**: Line 471 asserts `Q = ∏ [a_i, b_i]` (`a_i ≥ 0`) is normal; Problem `(LP)`
  (`cas-sc-template.tex:472-476`) enforces only `h(r, φ) ∈ X` and `F(h(r, φ)) ≤ b`; Theorem 4.1
  (`cas-sc-template.tex:478-480`, `arXiv:2402.05955v1`) states that any `(SMOP)` solution `x^*` admits
  `r` (`r_i > 0`) making `x^*` optimal in `(LP)`.
- **Note**:
  1. A nonempty box `∏ [a_i, b_i]` is never normal in `ℝ^m_+` when any `a_{i_0} > 0`
     (`Papers.arxiv_2402_05955.not_isNormalInNonneg_box_of_pos`); normality holds only after the
     coordinate shift `y ↦ y - a` (`Papers.arxiv_2402_05955.isNormalInNonneg_shiftedBox`).
  2. Omitting `a ≤ F(h(r, φ))` allows `(LP)`-optimal policies to lie outside `[a, b]` everywhere
     (`Papers.arxiv_2402_05955.counterexample_lp_lower_bound_violated`).
  3. On `CVX1` with `a = (0, 0)`, `b = (1, 1)`, and `x^* = 0` (`f_1(x^*) = 0 = a_1`), `x^*` is an
     `(SMOP)` solution yet minimizes the shifted or canonical Chebyshev objective for no positive `r`
     (`Papers.arxiv_2402_05955.counterexample_thm4_1_boundary_lower_bound`).
- **Formalization**: Under strict lower bounds `∀ i, a_i < f_i(x^*)`, `r_i:= (f_i(x^*) - a_i)^{-1} / ∑_j
  (f_j(x^*) - a_j)^{-1}` makes `x^*` minimize `chebyshevShiftedObj r a F` over `{x ∈ X | F(x) ≤ b}`
  (`Papers.arxiv_2402_05955.exists_pos_simplex_chebyshevMin_of_isWeaklyEfficient`,
  `exists_pos_simplex_chebyshevMin_of_isSmopSolution`), with converse
  `isWeaklyEfficient_of_isMinOn_chebyshevShiftedObj_upper` and expectation lifting
  `isLpOptimal_of_ae_isMinOn`.

### 8. Section 4.3 — Theorem 4.5 Regularity, Differentiability, and Neighborhood Hypotheses (`cas-sc-template.tex:605-633`)

- **Claim in source**: Theorem 4.5 (`cas-sc-template.tex:605-607`, proof `608-633`,
  `arXiv:2402.05955v1`) concludes from stationarity of `φ^*` in Algorithm 1 and
  `∇_φ x(r̂; φ^*) ≠ 0` that `x(r̂)` is globally optimal in `(LP)` and remains globally optimal across
  a neighborhood `U` of `r̂`.
- **Note**: Three distinct missing hypotheses are witnessed by counterexamples:
  1. `∇_φ h(r̂, φ^*) ≠ 0` without surjectivity allows stationary suboptimal saddle/boundary points
     (`Papers.arxiv_2402_05955.counterexample_thm4_4_nonzero_not_surjective`).
  2. The `max` Chebyshev scalarization is not differentiable at active ties, and boundary minimizers
     on constrained `X` need not have vanishing decision-space gradient
     (`Papers.arxiv_2402_05955.counterexample_thm4_4_chebyshev_nondiff`).
  3. Pointwise stationarity and global optimality at `r̂` with surjective Jacobian do not imply
     optimality on any neighborhood `U` of `r̂`
     (`Papers.arxiv_2402_05955.counterexample_thm4_4_pointwise_not_neighborhood`).
- **Formalization**: Sharp versions assuming surjective Jacobian, differentiability, pseudoconvexity (or
  convexity with interiority), and neighborhood-wide stationarity are proved in
  `Papers.arxiv_2402_05955.thm4_4_repaired_smooth_pseudoconvex`,
  `thm4_4_repaired_constrained_pseudoconvex`, `thm4_4_repaired_constrained_convex`,
  `thm4_4_repaired_neighborhood`, and `thm4_4_repaired_neighborhood_on`.

### 9. Appendix A.1 — Hyper-Transformer Core Parameter Count (`cas-sc-template.tex:1029`)

- **Claim in source**: Appendix A.1 prose (`cas-sc-template.tex:1029`, `arXiv:2402.05955v1`) states
  the Hyper-Transformer core parameter count is `4d^2 + 4d`.
- **Note**: Line 1033 and Table 1 (`cas-sc-template.tex:917-942`) evaluate
  `6d^2 + 6d + 2md + (d+1)n` (six `d × d` weight matrices plus `6d` biases), differing by
  `2d^2 + 2d` whenever `d > 0`
  (`Papers.arxiv_2402_05955.hyperTransStatedFormula_ne_hyperTransTableFormula`,
  `hyperTransTableFormula_sub_hyperTransStatedFormula`, and `table1_paramCounts_verify`).

### 10. Appendix A.2 — Table 3 Benchmark Classification (`cas-sc-template.tex:1052-1053`)

- **Claim in source**: Table 3 (`cas-sc-template.tex:1052-1053`, `arXiv:2402.05955v1`) classifies
  `CVX3` as having a `convex` Pareto-optimal set and `ZDT1` as having `non-convex` objective
  functions.
- **Discrepancy & Verification**:
  1. For `CVX3`, `e_0 = (1, 0, 0)` and `e_1 = (0, 1, 0)` belong to `paretoSet cvx3Set cvx3Obj`,
     yet their midpoint fails `‖x‖_2^2 + ⋯ = 1` (`1/2 ≠ 1`), giving a counterexample to convexity of `cvx3Set`,
     `paretoSet`, and `weakParetoSet`
     (`Papers.arxiv_2402_05955.counterexample_table3_cvx3_not_convex`).
  2. For `ZDT1`, both `f_1(x) = x_0` and `f_2(x) = g(x) - \sqrt{x_0 g(x)}` are convex on `[0, 1]^n`
     (`Papers.arxiv_2402_05955.convexOn_zdt1Obj`, `isConvexMOP_zdt1`).

## Source & Attribution

- **Title**: *A Hyper-Transformer model for Controllable Pareto Front Learning with Split Feasibility Constraints*
- **Author(s)**: Tran Anh Tuan, Nguyen Viet Dung, Tran Ngoc Thang
- **Copyright**: Copyright © 2024 Tran Anh Tuan, Nguyen Viet Dung, Tran Ngoc Thang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.05955 (`arXiv:2402.05955v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, architectures, propositions, theorems,
algorithms, evaluation metrics, multi-task learning formulation, and synthetic benchmarks of
`cas-sc-template.tex` (`arXiv:2402.05955v1`, 1,414 compiled
lines) together with the mathematical diagrams (`GA.pdf`, `Reference_region.pdf`, `WC.pdf`,
`wo_join_input.pdf`, `Disconnected_Pareto_Front.pdf`, `PFL.pdf`, `CPFL.pdf`, `CPFL-SFC.pdf`).
All declarations live strictly in `namespace Papers.arxiv_2402_05955` on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Module Map

| Module | Source Coverage | Key Contents |
| --- | --- | --- |
| [`Papers.arxiv_2402_05955`](Papers/arxiv_2402_05955/) | Umbrella | Re-exports all six paper modules |
| [`Basic`](Papers/arxiv_2402_05955/Basic.lean) | Sec. 2, Sec. 6.2.1 | `(MOP)`, dominance, Pareto efficiency/fronts, Pareto stationarity (counterexamples & repairs), pseudoconvexity (`convexOn_imp_isPseudoConvexOn`, `IsConvexAt.isPseudoConvexAt`, separating witnesses), scalarization monotonicity, `CVX1` |
| [`SplitFeasibility`](Papers/arxiv_2402_05955/SplitFeasibility.lean) | Sec. 3.1–3.2 | `(SFP)`, `(SMOP)`, `(SP)`, `(OSP)`, `(OSP+)`, `(\overline{OSP})`, `(\overline{ESP})`, Propositions 3.1–3.5 (6 counterexamples & adjusted formulations), `exists_cvx1_splitFeasibility_joint_witness` |
| [`HyperNetworks`](Papers/arxiv_2402_05955/HyperNetworks.lean) | Sec. 4.1–4.3, App. A.1–A.2, Table 1 | `hyperMlpEval`, Cybenko & Hanin UATs, `gelu` smoothness, `HyperTransBlock`/`HyperTransPipeline`, `hyperTrans_universal_approx_lp`, ReLU/sigmoid/box-sigmoid/softmax constraint layers, Appendix A.1–A.2 & Table 1 parameter counts |
| [`ControllableLearning`](Papers/arxiv_2402_05955/ControllableLearning.lean) | Sec. 4, Alg. 1, Sec. 4.4 | `chebyshevShiftedObj`, box normality formalization note & shift repair, Problem `(LP)` & Theorem 4.1, Algorithm 1 & Theorem 4.5 (3 counterexamples, 5 adjusted formulations, Sec. 4.4 Remark), `exists_cvx1_lp_joint_witness` |
| [`Benchmarks`](Papers/arxiv_2402_05955/Benchmarks.lean) | Sec. 6.2, Table 3 | `CVX2`, `CVX3`, `ZDT1`, `ZDT2`, `DTLZ2`, `ZDT3`, `ZDT3*`, `DTLZ7`; Pareto set/front & non-convexity results; `not_isConnected_paretoFront_zdt3`; Table 3 formalization notes (`CVX3`, `ZDT1`) |
| [`DisconnectedFront`](Papers/arxiv_2402_05955/DisconnectedFront.lean) | Sec. 5.1–5.2, Alg. 2, Sec. 6.1, App. B.1 | `JointHyperTrans`, `ExpertHyperTrans` (MoE), `alg2OuterLoop`, `meanEuclidDist`, `hvMetric`, `hvdMetric` (including `exists_hvdMetric_neg`), MTL CPFL formulation, `exists_disconnected_hyperTrans_joint_witness` |

## Notational & Reporting Notes

Several minor typographical slips in `cas-sc-template.tex` are disambiguated directly in Lean while
preserving faithful semantics:

- **Hyper-MLP / Hyper-Trans notation**: `(Hyper-MLP)` writes `W^1 a + b^1` for
  `W^1 r + b^1` and omits the final bias `b^k`; Theorem 4.3 writes `h(r)` inside a
  supremum over `x ∈ [0, 1]^{d_in}`; `(Hyper-Trans)` writes `h`, `r`, `1_n^T` where the
  dimensioned block reads `e`, `l`, `1_m^T`; the softmax denominator writes `e^{x_r^i}` in place
  of `e^{x_r^j}`.
- **MoE & HV notation**: Line 651 writes `g : X → ℝ^n` and sums `1..n` for `k` experts (`Fin k` in
  `moeEval`); lines 659 and 661 drop `h` in `x_{trans-expert}`; line 715 writes `m ≺ ρ` in `HV`
  (`hvMetric_eq_filter_le` and `hvMetric_eq_filter_stronglyDominates` verify filtering preserves
  `hvMetric`); Table 2 reports negative `HVD` values (`-0.00472`, `-0.00466` on `ZDT3*`), explained
  mathematically by `exists_hvdMetric_neg` when generated points are not dominated by the reference
  front.
- **Empirical measurements**: The numerical training metrics (`MED`, `HVD` in Tables 1–2 and
  Sections 6.2 and Appendix B.1.3) and training curves (Figures 4–9) are empirical experimental
  outcomes rather than mathematical theorems; the formalization verifies the problem definitions,
  evaluation metrics (`meanEuclidDist`, `hvMetric`, `hvdMetric`), and architectural parameter
  counts (`table1_paramCounts_verify`).
