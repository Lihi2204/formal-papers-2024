# Formalization of *A Fast and Effective Breakpoints Heuristic Algorithm for the Quadratic Knapsack Problem*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors:** Dorit S. Hochbaum, Philipp Baumann, Olivier Goldschmidt, Yiqing Zhang
**Publication:** *European Journal of Operational Research* (2025), DOI [`10.1016/j.ejor.2024.12.019`](https://doi.org/10.1016/j.ejor.2024.12.019)
**Preprint:** [`arXiv:2408.12183v2`](https://arxiv.org/abs/2408.12183v2) (submitted `2024-08-22`, updated/EJOR publication date `2025-02-07`)
**Lean Umbrella:** [`Papers/arxiv-2408.12183.lean`](Papers/arxiv_2408_12183/) (namespace `Papers.arxiv_2408_12183`)

## Formalization Notes

The notes below record the compiled-source statement discrepancies encountered while formalizing Dorit S. Hochbaum, Philipp Baumann, Olivier Goldschmidt, and Yiqing Zhang, *A Fast and Effective Breakpoints Heuristic Algorithm for the Quadratic Knapsack Problem* (`arXiv:2408.12183v2`, submitted `2024-08-22`, updated/EJOR publication date `2025-02-07`).

All Lean counterexamples below are constructed on `Papers.arxiv_2408_12183.erratumWitnessInst` ([`Defs.lean`](Papers/arxiv_2408_12183/Defs.lean)), an oriented complete digraph $K_3$ on `Fin 3` with pairwise utilities $u_{ij} = 1$ ($i < j$), singleton utilities $u_{ii} = 1$, and node costs $q_i = 1$, satisfying every standing assumption of the paper. Counterexamples and amended theorems are proved in [`LagrangianEnvelope.lean`](Papers/arxiv_2408_12183/LagrangianEnvelope.lean).

### 1. Sign Condition $\lambda \ge 0$ for Lagrangian Weak Duality

- **Source location:** Section 1, `main.tex`, line 104:
  > *"Since for any $\lambda$ $L_B(\lambda)$ is an upper bound on the respective value of QKP, $L_B(\lambda^*) = \min_{\lambda \geq 0} L_B(\lambda)$ is the tightest upper bound generated from this relaxation."*
- **Statement discrepancy:** While the dual minimization in the second clause restricts to $\lambda \ge 0$, the first clause asserts that $L_B(\lambda)$ upper-bounds the QKP optimal value for arbitrary $\lambda$. For $\lambda < 0$, the Lagrangian penalty $\lambda (B - q(S))$ can be negative on feasible sets satisfying $q(S) < B$, allowing $L_B(\lambda) < f(B)$.
- **Formal Lean counterexample:** `Papers.arxiv_2408_12183.erratum_neg_lambda_weak_duality_fails` in [`LagrangianEnvelope.lean`](Papers/arxiv_2408_12183/LagrangianEnvelope.lean) proves on `erratumWitnessInst` at $B = 5$ and $\lambda = -1$:
  - `lagrangianRelaxation erratumWitnessInst 5 (-1) = 4` (attained at $S = V$, with objective $6 + (-1)(5 - 3) = 4$; all strictly smaller subsets give at most $3 - (5 - |S|) \le 4$),
  - `qkpOptVal erratumWitnessInst 5 = 6` (attained at $S = V$, feasible since $q(V) = 3 \le 5$),
  - `lagrangianRelaxation erratumWitnessInst 5 (-1) < qkpOptVal erratumWitnessInst 5`.
- **Amended formulation:** Weak duality `Papers.arxiv_2408_12183.qkpObj_le_lagrangianObj` and `Papers.arxiv_2408_12183.qkpOptVal_le_lagrangianRelaxation` require `(hlam : 0 ≤ lam)` (together with `(hB : 0 ≤ B)` ensuring feasibility of $\emptyset$), establishing $f(B) \le L_B(\lambda)$ for all $\lambda \ge 0$ and dual attainment in `Papers.arxiv_2408_12183.exists_lagrangianDual_min`.

### 2. Subset Quantification ($\emptyset \subset S \subset V$ vs. $S \subseteq V$) in Equations `(1)`, `(2)`, and `(4)`

- **Source locations:**
  - Section 3, Equation `(1)`, `main.tex`, line 150: $\max_{\emptyset \subset S \subset V,\, q(S) \le B} C(S, S) + U(S)$.
  - Section 3, Equation `(2)`, `main.tex`, line 156: $\max_{\emptyset \subset S \subset V} C(S, S) + U(S) - \lambda q(S)$.
  - Section 5, unnumbered equation and Equation `(4)` (inside Lemma 1), `main.tex`, lines 238 and 244: $\max_{\emptyset \subset S \subset V} \dots$ (see also $S \subset V$ in prose at lines 76, 171, 251).
- **Statement discrepancy:** By contrast, the binary formulations `(QKP)` (line 88), `(λ-QKP)` (line 169), `(λ-QKP1)` (line 214), and `(λ-QKP2)` (line 271) use $x_i \in \{0, 1\}$, `(s-excess)` (line 264) explicitly maximizes over $S \subseteq V$, and Lemma 2 (line 292) allows the minimum $s,t$-cut source set $S^*$ in Figure 5 (`Figures/figure3.tex`) to equal $\emptyset$ or $V$. Restricting equations `(1)`, `(2)`, and `(4)` to proper nonempty subsets $\emptyset \subset S \subset V$ excludes both $S = V$ (optimal at large budgets or small $\lambda$) and $S = \emptyset$ (optimal at small budgets or large $\lambda$), breaking equality with the binary programs, the concave envelope endpoint $(0, 0)$, and Lemma 2's $s,t$-cut correspondence.
- **Formal Lean counterexamples:** On `erratumWitnessInst` in [`LagrangianEnvelope.lean`](Papers/arxiv_2408_12183/LagrangianEnvelope.lean):
  - `Papers.arxiv_2408_12183.erratum_eqn1_proper_subset_fails_full` (Eq. `(1)` at $S = V$): at $B = 5$, $V$ is feasible with `qkpObj = 6`, whereas every proper nonempty subset $S$ has `qkpObj ≤ 3`.
  - `Papers.arxiv_2408_12183.erratum_eqn1_proper_subset_fails_empty` (Eq. `(1)` at $S = \emptyset$): at $B = 1/2$, $\emptyset$ is feasible with `qkpObj = 0`, whereas no nonempty subset is feasible.
  - `Papers.arxiv_2408_12183.erratum_eqn2_proper_subset_fails_full` (Eq. `(2)` at $S = V$): at $\lambda = 0$, $V$ achieves `relaxedQKPObj = 6`, whereas every proper nonempty subset achieves $\le 3$.
  - `Papers.arxiv_2408_12183.erratum_eqn2_eqn4_proper_subset_fails_empty` (Eqs. `(2)` and `(4)` at $S = \emptyset$): at $\lambda = 10$, $\emptyset$ achieves `relaxedQKPObj = 0` (and $s$-excess objective $0$), whereas every nonempty subset achieves $\le -7$.
- **Amended formulation:** Quantifying `qkpOptVal` and `relaxedQKPVal` over all `S : Finset V` ($S \subseteq V$) restores exact equivalence with the binary formulations (`qkpOptVal_eq_sSup_binary`, `relaxedQKPVal_eq_sSup_binary`), Lemma 1 (`relaxedQKPObj_eq_excessObj`), and Lemma 2 (`isMinimum_qkpStCap_iff`).

## Source & Attribution

- **Title**: *A Fast and Effective Breakpoints Heuristic Algorithm for the Quadratic Knapsack Problem*
- **Author(s)**: Dorit S. Hochbaum, Philipp Baumann, Olivier Goldschmidt, Yiqing Zhang
- **Copyright**: Copyright © 2024 Dorit S. Hochbaum, Philipp Baumann, Olivier Goldschmidt, Yiqing Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12183v2 (`arXiv:2408.12183v2`); DOI: https://doi.org/10.1016/j.ejor.2024.12.019
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Compiled mathematical scope covered:** Formalizes all compiled mathematical definitions, problem formulations, polyhedral/network equivalences, total unimodularity theorems, parametric cut theory, concave-envelope properties, greedy/breakpoints heuristic procedures (`greedy-left`, `greedy-right`, `QKBP`), and the multiplier upper bound across Sections 1, 3–7, and 8.1 (`main.tex` lines 75–342, Figure 4 in `Figures/figure2.tex`, and Figure 5 in `Figures/figure3.tex`), alongside concrete intended-domain instantiations (`erratumWitnessInst`, `mixedSignInst`, `sparseFinFourInst`).
- **Explicit exclusions:** Non-theorem material—Section 2 (literature review), theoretical asymptotic runtime and $O(n)$ space claims for push-relabel and Hochbaum PseudoFlow (HPF) in Sections 1 and 6, implementation runtime discussions of `QKPsimparamHPF.exe` and fixed $p = 1{,}600$ equidistant sampling in Section 8.1, and the empirical benchmark evaluation across 1,000+ test instances (Sections 8.2–8.5, Section 9, Appendix A)—lies outside the formal mathematical scope.
- **Explicit side conditions & formalization notes repairs:**
  - Two compiled-source statement discrepancies are documented in `## Formalization Notes` and formally refuted on `erratumWitnessInst` in [`LagrangianEnvelope.lean`](Papers/arxiv_2408_12183/LagrangianEnvelope.lean): Lagrangian weak duality requires $\lambda \ge 0$, and equations `(1)`, `(2)`, and `(4)` quantify over all subsets $S \subseteq V$ rather than $\emptyset \subset S \subset V$.
  - While canonical parametric cut nestedness (`parametricMinCutSmallest_subset_of_le`) and the $\le n + 1$ / $\le n$ canonical cut bounds hold for arbitrary nonnegative node costs $q_i \ge 0$, strict nestedness across *arbitrary* optimal solutions (`isRelaxedQKPOpt_subset_of_lt`), consecutive breakpoint shared multipliers (`exists_shared_lam_of_isConsecutiveCut`), strictly decreasing consecutive breakpoint slopes (`segment_slope_anti_of_isConsecutiveCut`), piecewise concave envelope interpolation, exact objective-recovery from marginal ratios (`cost_mul_greedyLeftDelta`, `cost_mul_greedyRightDelta`), and the Section 8.1 upper bound $\mathrm{ub} = \max_i (d_i^+ + u_{ii}) / q_i$ explicitly require positive/nonzero node costs (`∀ i, 0 < inst.cost i` or `inst.cost i ≠ 0`).

## Module Architecture

| Module | Mathematical Scope | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2408_12183/Defs.lean) | Directed-graph QKP carrier, undirected orientation constructor, subset and binary objectives, feasibility/optimality, Lagrangian relaxation, weighted out-degree identity `(3)`, undirected weighted degree, node excess weights `w_i(λ)`, symmetric pairwise marginal identities, and concrete benchmark instances | `QKPInstance`, `QKPInstance.ofOriented`, `two_mul_pairUtilSum_ofOriented`, `qkpObj`, `qkpOptVal`, `lagrangianRelaxation`, `relaxedQKPVal`, `outWeightedDegSum_eq_pairUtilSum_add_compl`, `weightedDeg`, `sum_weightedDeg_eq_two_mul_pairUtilSum`, `nodeExcessWeight`, `qkpObj_insert`, `qkpObj_erase`, `erratumWitnessInst`, `mixedSignInst`, `sparseFinFourInst` |
| [`LagrangianEnvelope.lean`](Papers/arxiv_2408_12183/LagrangianEnvelope.lean) | Lagrangian weak duality, binary-vector bridges for `(QKP)`, $L_B(\lambda)$, and `(λ-QKP)`, formal counterexamples on `erratumWitnessInst`, concave envelope $\hat{f}(B)$ dual characterization, concavity/continuity, breakpoint optimality, and densest subgraph at the first positive breakpoint slope $\lambda_1$ | `qkpOptVal_le_lagrangianRelaxation`, `qkpOptVal_eq_sSup_binary`, `relaxedQKPVal_eq_sSup_binary`, `lagrangianRelaxation_eq_sSup_binary`, `erratum_neg_lambda_weak_duality_fails`, `concaveEnvelope`, `exists_lagrangianDual_min`, `concaveOn_concaveEnvelope`, `IsRelaxedQKPOpt.isQKPOptimal`, `exists_densest_at_firstBreakpointSlope` |
| [`CompactMinCut.lean`](Papers/arxiv_2408_12183/CompactMinCut.lean) | `(λ-QKP1)` difference-constraint polyhedron and Figure 4 Picard closure network (including the `u_{ii} - λ q_i ≤ 0` selection specialization), Lemma 1 `(4)`, total unimodularity & zero LP gap of `(λ-QKP2)`, Figure 5 `s`-excess flow graph & Lemma 2, and Section 8.1 multiplier bound `ub` | `qkp1Polytope`, `integerHull_qkp1Polytope_eq`, `qkp1ClosureCapacity`, `maxClosureWeight_qkp1Closure_eq_relaxedQKPVal`, `relaxedQKPObj_eq_excessObj`, `isTotallyUnimodular_qkp2Matrix`, `sSup_qkp2Obj_polytope_eq_relaxedQKPVal`, `qkpStCap`, `isMinimum_qkpStCap_iff`, `isMinimum_qkpStCap_lift_iff_qkp2`, `lambdaUpperBound`, `firstBreakpointSlope_le_max_zero_lambdaUpperBound` |
| [`ParametricBreakpoints.lean`](Papers/arxiv_2408_12183/ParametricBreakpoints.lean) | Gallo–Grigoriadis–Tarjan (GGT) monotone parametric capacity structure of Figure 5, smallest/largest canonical minimum cuts, solution bracketing, supermodularity & weak/strict nestedness, `≤ n + 1` and `≤ n` breakpoint bounds, consecutive breakpoint chain `nonnegCutFinset`, shared breakpoint multipliers, strictly decreasing slopes, piecewise concave envelope segment formula, and exhaustive budget trichotomy | `qkpParamCap`, `isGGTParametricCapacity_qkpParamCap`, `parametricMinCutSmallest`, `parametricMinCutLargest`, `supermodular_qkpObj`, `parametricMinCutSmallest_subset_of_le`, `isRelaxedQKPOpt_subset_of_lt`, `ncard_range_parametricMinCutSmallest_le`, `ncard_range_parametricMinCutSmallest_sdiff_empty_le`, `IsConsecutiveCut`, `exists_shared_lam_of_isConsecutiveCut`, `segment_slope_anti_of_isConsecutiveCut`, `first_positive_breakpoint_densest`, `concaveEnvelope_eq_segment_of_isConsecutiveCut`, `exists_nonnegCutFinset_bracket_or_full` |
| [`GreedyHeuristic.lean`](Papers/arxiv_2408_12183/GreedyHeuristic.lean) | Marginal ratios and $O(1)$ incremental updates for `greedy-left` and `greedy-right`, termination and budget feasibility of both loops, full `qkbpHeuristic` breakpoint/greedy dispatch, and end-to-end verified traces on `mixedSignInst` and `sparseFinFourInst` | `greedyLeftDelta_insert`, `greedyLeft`, `greedyLeft_feasible`, `greedyRightDelta_eq_sum_all`, `greedyRightDelta_erase`, `greedyRight`, `greedyRight_feasible`, `qkbpHeuristic`, `qkbpHeuristic_feasible`, `qkbpHeuristic_isQKPOptimal_of_breakpoint`, `qkbpHeuristic_eq_between_of_isConsecutiveCut`, `qkbpHeuristic_spec_of_cost_pos`, `mixedSignInst_greedy_at_two`, `sparseFinFourInst_greedy_at_three`, `sparseFinFourInst_greedyLeft_at_one` |

## Source Correspondence

| Paper Location (`main.tex`) | Content | Primary Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1 (lines 76–92) | Undirected orientation $i < j$, `(QKP)` binary formulation, & $L_B(\lambda)$ | `QKPInstance.ofOriented`, `two_mul_pairUtilSum_ofOriented`, `qkpOptVal_eq_sSup_binary`, `lagrangianRelaxation_eq_sSup_binary` |
| Section 1 (lines 96–104) | Lagrangian relaxation $L_B(\lambda)$ and weak duality ($\lambda \ge 0$) | `lagrangianRelaxation`, `qkpOptVal_le_lagrangianRelaxation`, `erratum_neg_lambda_weak_duality_fails` |
| Section 3, Eqs. `(1)`–`(2)` | Subset QKP and $\lambda$-QKP formulations ($S \subseteq V$) | `qkpOptVal`, `relaxedQKPVal`, `erratum_eqn1_*`, `erratum_eqn2_*` |
| Section 3, Eq. `(3)` | Out-degree cut decomposition $d^+(S) = C(S, S) + C(S, \bar{S})$ | `outWeightedDegSum_eq_pairUtilSum_add_compl` |
| Section 4 | Concave envelope $\hat{f}(B)$ via dual $\min_{\lambda \ge 0} L_B(\lambda)$, concavity, continuity | `concaveEnvelope`, `concaveEnvelope_eq_sInf_affine_upper`, `exists_lagrangianDual_min`, `concaveOn_concaveEnvelope`, `continuousOn_concaveEnvelope` |
| Section 4 (lines 198–204) | Breakpoint QKP optimality & first positive breakpoint densest subgraph | `IsRelaxedQKPOpt.isQKPOptimal`, `IsRelaxedQKPOpt.qkpOptVal_eq_concaveEnvelope`, `exists_densest_at_firstBreakpointSlope`, `first_positive_breakpoint_densest` |
| Section 5 (`(\lambda-QKP1)`, Figure 4, lines 214–234) | Two-variable difference formulation, binary extreme points, Picard closure graph, selection specialization | `qkp1Polytope`, `integerHull_qkp1Polytope_eq`, `qkp1ClosureCapacity`, `maxClosureWeight_qkp1Closure_eq_relaxedQKPVal`, `qkp1ClosureCapacity_source_inr_eq_zero` |
| Section 5, Lemma 1 and Eq. `(4)` (lines 241–246) | Reformulation of $\lambda$-QKP as `(s-excess)` | `relaxedQKPObj_eq_excessObj` |
| Section 5 (`(\lambda-QKP2)`, lines 269–276) | Compact TU constraint matrix $x_i - x_j \le z_{ij}$, integer hull exactness, zero LP gap | `isTotallyUnimodular_qkp2Matrix`, `extremePoints_qkp2Polytope_subset_isBinaryVec`, `integerHull_qkp2Polytope_eq`, `sSup_qkp2Obj_polytope_eq_relaxedQKPVal` |
| Section 5, Lemma 2 & Figure 5 (lines 278–309) | $O(\lvert V\rvert)$-node network $G_{st}$, cut formula $W^+(\lambda) - g(\lambda; S)$, minimum cut $\iff$ `(λ-QKP2)` optimal | `qkpStCap`, `arrowSum_qkpStCap`, `isMinimum_qkpStCap_iff`, `isMinimum_qkpStCap_lift_iff_qkp2`, `minimumValue_qkpStCap` |
| Section 6 (lines 311–315) | GGT parametric monotonicity, nestedness $S_{\lambda_1} \subseteq S_{\lambda_2}$, $\le n+1$ / $\le n$ breakpoints, decreasing slopes, piecewise envelope | `isGGTParametricCapacity_qkpParamCap`, `parametricMinCutSmallest_subset_of_le`, `isRelaxedQKPOpt_subset_of_lt`, `ncard_range_parametricMinCutSmallest_le`, `ncard_range_parametricMinCutSmallest_sdiff_empty_le`, `segment_slope_anti_of_isConsecutiveCut`, `concaveEnvelope_eq_segment_of_isConsecutiveCut` |
| Section 7 (lines 317–333) | Optimal breakpoints, `greedy-left`, `greedy-right`, incremental $\delta_i$ updates, combined QKBP heuristic | `weightedDeg`, `greedyLeftDelta_insert`, `greedyLeft_feasible`, `greedyRightDelta_erase`, `greedyRight_feasible`, `qkbpHeuristic_feasible`, `qkbpHeuristic_isQKPOptimal_of_breakpoint`, `qkbpHeuristic_eq_between_of_isConsecutiveCut`, `qkbpHeuristic_spec_of_cost_pos` |
| Section 8.1 (line 341) | Lagrange multiplier upper bound $\mathrm{ub} = \max_i (d_i^+ + u_{ii}) / q_i$ | `lambdaUpperBound`, `isRelaxedQKPOpt_iff_empty_of_lambdaUpperBound_lt`, `firstBreakpointSlope_le_max_zero_lambdaUpperBound` |

## Concrete Benchmark Instantiations

All graph-theoretic and algorithmic abstractions are instantiated on three explicit non-degenerate QKP models constructed in [`Defs.lean`](Papers/arxiv_2408_12183/Defs.lean) and evaluated end-to-end in [`LagrangianEnvelope.lean`](Papers/arxiv_2408_12183/LagrangianEnvelope.lean) and [`GreedyHeuristic.lean`](Papers/arxiv_2408_12183/GreedyHeuristic.lean):

- **`erratumWitnessInst` (`Fin 3`):** Oriented $K_3$ with $u_{ij} = 1$, $u_{ii} = 1$, $q_i = 1$; witnesses both discrepancies in `## Formalization Notes`.
- **`mixedSignInst` (`Fin 3`):** Oriented $K_3$ with pairwise weights $(u_{01}, u_{02}, u_{12}) = (1, 4, 1)$, mixed-sign singleton utilities $(3, -1, 0)$, and positive node costs $(1, 1, 2)$. Realizes all $n + 1 = 4$ canonical breakpoint sets $\emptyset \subset \{0\} \subset \{0, 2\} \subset V$ at $\lambda = 4, 5/2, 3/2, 0$ (`mixedSignInst_breakpoints`, `mixedSignInst_nonnegCutFinset_eq`), exact slopes `firstBreakpointSlope = 3` and `lambdaUpperBound = 8`, strict duality gap `qkpOptVal = 3 < 5 = concaveEnvelope` at $B = 2$, and exact greedy/QKBP recovery of optimum $\{0, 1\}$ (`mixedSignInst_greedy_at_two`).
- **`sparseFinFourInst` (`Fin 4`):** Disconnected sparse graph with isolated pairs $(0, 1)$ (utility $6$) and $(2, 3)$ (utility $4$), zero singleton utilities, and costs $(1, 1, 2, 2)$. Realizes $\emptyset \subset \{0, 1\} \subset V$ (`sparseFinFourInst_breakpoints`), exercises highest-`weightedDeg` `greedyLeft` seeding from $\emptyset$ at $B = 1 < B_1 = 2$ (`sparseFinFourInst_greedyLeft_at_one`), and proves that at $B = 3$, both `greedyLeft` and `greedyRight` (independently of arbitrary tie-breaking between $2$ and $3$, updating $\delta$ via `greedyRightDelta_erase`) recover the exact optimum $\{0, 1\}$ (`sparseFinFourInst_greedy_at_three`).

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2408_12183'
```
