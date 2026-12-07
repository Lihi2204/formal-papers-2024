# $\gamma$-Competitiveness: An Approach to Multi-Objective Optimization with High Computation Costs in Lipschitz Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2410.03023v2` (submitted 2024-10-03; *Oper. Res. Forum* 6, 15 (2025)).

## Source & Attribution

- **Title**: *$\gamma$-Competitiveness: An Approach to Multi-Objective Optimization with High Computation Costs in Lipschitz Functions*
- **Author(s)**: Ilgam Latypov, Yuriy Dorn
- **Copyright**: Copyright © 2024 Ilgam Latypov, Yuriy Dorn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03023 (`arXiv:2410.03023v2`); DOI: https://doi.org/10.1007/s43069-024-00411-y; *Oper. Res. Forum* 6, 15 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, construction, optimization problem, proposition, theorem, remark, example, geometric figure, and network/spectral formulation in `main.tex` (`arXiv:2410.03023v2`) is formalized in Lean 4 inside `namespace Papers.arxiv_2410_03023` with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Core theory & geometric figures (Sections 1–4, Figures 1–2)**: Definitions 1–2 (strict and relative $\gamma$-competitiveness), `(SWCM)` scalarization and its reduction to Gembicki–Haimes goal attainment, weak Pareto efficiency and Chebyshev scalarization links, `(T_2)` Lipschitz ball approximation, coordinatewise monotonicity and the clipping/projection operators (`clipLiteral`, `clipSigned`, `projGray`, `InGrayRegion`) with Figure 1, `(CAoLF)`, Lipschitz-gradient smoothness and concavity approximations with `(APPROX)`, convexity of all formulated problems, Theorem 1 (Feasibility, proved over hybrid-closed, global, and box domains), Remarks 1–2 and Theorem 2 (Stability, with the sharp one-sided `(CAoLF)` bound and the two-sided `(T_2)` bound), Remark 3 (asymptotic tightness) with Figure 2 (tangent closed-ball intersection geometry), joint non-vacuity witnesses, and counterexamples documenting the four formalization notes below.
- **Network & spectral applications (Section 5, Figures 3–5)**: All optimization problems, graph invariants, and theoretical properties underlying Section 5—minimum-cost concurrent flow (`MCCF`, Section 5.1) with vertex–arrow incidence matrix and demand-supply formulation, maximum flow (`MaxFlow`, Section 5.2.1) with max-flow min-cut attainment and $\ell_1/\ell_2$ Lipschitz bounds, weighted graph Laplacian $L_G(b)$ and algebraic connectivity $\lambda_2$ (Section 5.2.2) with Rayleigh bounds, monotonicity, and $\ell_1/\ell_2/\ell_\infty$ Lipschitz bounds, budget polytope `budgetSet`, `(CAoLF)` competitiveness guarantees across all three metrics, and a concrete non-degenerate $K_3$ triangle network instantiation (Sections 5.1.1, 5.2.3, and Figures 3–5 present solver runs and experimental plots on the SNDLib `germany50` topology).

## Formalization Notes

Every note below on `main.tex` (`arXiv:2410.03023v2`) is accompanied by a compiling genuine-carrier counterexample in `Papers/arxiv_2410_03023/Counterexamples.lean` and a proved repair in `Papers/arxiv_2410_03023/MainTheorems.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **One-sided vs. two-sided bound in Theorem 2 (`\label{th:stability}`, `main.tex:311-322, 347`, `arXiv:2410.03023v2`)**:
   - *Compiled statement*: Theorem 2 (`main.tex:320`) states $|f(x) - f(x_i)| \le \frac{\kappa_{\max}}{\kappa_i} \gamma^* v_i$ for an optimal solution $x$ of `(\widetilde{T_3})` (omitting the criterion subscript $i$ on $f$, and also omitting the factor $v_i$ on the right-hand side of the display at `main.tex:347`).
   - *Mathematical analysis & counterexample*: Even after restoring $f_i$ and $v_i$ and assuming compact convex $K$, globally positive, globally Lipschitz, globally coordinatewise monotone criteria $f_i$, $\kappa_i > 0$, and $\gamma^* > 0$, the two-sided absolute value bound does not hold for `(CAoLF)`. Because coordinatewise clipping returns $0$ inside the monotone favorable region (`InGrayRegion`), $f_i(x)$ at the optimal solution can decrease strictly below $f_i(x_i)$ by an amount independent of $\gamma^*$. In `Counterexamples.lean`, `Papers.arxiv_2410_03023.stabilityCounter_not_abs_le` and `Papers.arxiv_2410_03023.exists_caolf_stability_abs_counterexample` construct a three-criterion instance on $K = [0, 1]^2 \subset \mathbb{R}^2$ with $\kappa_i = 1$ ($\kappa_{\max} = 1$), globally positive and globally Lipschitz monotone criteria, and unique optimal solution $(x^*, \gamma^*) = ((0, 1/2), 1/2)$ for both `(CAoLF)` and `(\widetilde{T_3})`, where $|f_0(x^*) - f_0(x_0)| = 10 > 11/2 = \frac{\kappa_{\max}}{\kappa_0} \gamma^* v_0$.
   - *Repaired theorems*: In `MainTheorems.lean`, `Papers.arxiv_2410_03023.caolf_stability_sub_le` and `Papers.arxiv_2410_03023.isCaolfOptimal_stability_sub_le` prove the sharp one-sided bound $f_i(\widetilde{x}) - f_i(x_i) \le \frac{\kappa_{\max}}{\kappa_i} \gamma^* v_i$ for `(CAoLF)`, while `Papers.arxiv_2410_03023.t2_stability_abs_sub_le` and `Papers.arxiv_2410_03023.isT2Optimal_stability_abs_sub_le` show that the two-sided absolute value bound holds for the unclipped problem `(T_2)`.

2. **Domain scope of Lipschitzness in Theorem 1 (`\label{th:feasibility}`, `main.tex:154, 297-303`, `arXiv:2410.03023v2`)**:
   - *Compiled statement*: Section 3.1 (`main.tex:154`) assumes each $f_i : \mathbb{R}^n \to \mathbb{R}_{++}$ is Lipschitz *on $K$* ($|f_i(x) - f_i(y)| \le M_i \|x - y\|$ for all $x, y \in K$), and Theorem 1 (`main.tex:297-299`) asserts that every solution $(x, \gamma)$ of `(CAoLF)` is feasible for `(SWCM)` for an arbitrary nonempty compact convex $K \subseteq \mathbb{R}^n$.
   - *Mathematical analysis & counterexample*: The proof (`main.tex:301-303`) projects $x \in K$ onto the monotone favorable region via $y_i = \mathrm{projGray}_{f_i}(x_i, x)$, which need not belong to $K$ when $K$ is not a coordinatewise product set (such as a simplex or diagonal segment). Without Lipschitzness and coordinatewise monotonicity extending to a superset containing $y_i$ and the intermediate coordinate-hybrid points, `(CAoLF)` feasibility does not imply `(SWCM)` feasibility. In `Counterexamples.lean`, `Papers.arxiv_2410_03023.feasibilityCounter_not_swcmFeasible`, `Papers.arxiv_2410_03023.feasibilityCounter_projGray_not_mem`, and `Papers.arxiv_2410_03023.exists_caolf_local_lipschitz_not_swcmFeasible` use $K = \{x \in [0, 1]^2 : x_0 + x_1 = 1\}$ with globally positive, globally monotone functions satisfying the exact Lipschitz constants $(1, 10)$ on $K$, where the unique `(CAoLF)` optimum $(10/11, (10/11, 1/11))$ violates `(SWCM)` ($f_0(x^*) = 25/11 > 21/11 = (1 + \gamma^*) v_0$) because $y_0 = (0, 1/11) \notin K$.
   - *Repaired theorems*: In `MainTheorems.lean`, `Papers.arxiv_2410_03023.caolfFeasible_implies_swcmFeasible` establishes feasibility whenever Lipschitzness and coordinatewise monotonicity hold on supersets $S_i \supseteq K$ closed under coordinate hybrids between $x_i$ and `projGray` (specialized to global functions on $\mathbb{R}^n$ in `Papers.arxiv_2410_03023.caolfFeasible_implies_swcmFeasible_univ`, and to coordinate boxes in `Papers.arxiv_2410_03023.caolfFeasible_implies_swcmFeasible_box`).

3. **Unsigned clipping vs. projection sign in the proof of Theorem 1 (`main.tex:193-199, 302`, `arXiv:2410.03023v2`)**:
   - *Compiled statement*: Equation `(3)` (`main.tex:193-199`) defines $\mathrm{G}_f(x, y)_j = \max(y_j - x_j, 0) \ge 0$ when $f$ decreases with respect to coordinate $j$ (`clipLiteral`), whereas the proof of Theorem 1 (`main.tex:302`) sets $y_i = x - \mathrm{G}_{f_i}(x, x_i)$ and states that $y_i$ is the coordinatewise projection into the gray region illustrated in Figure 1 (`main.tex:201-208`).
   - *Mathematical analysis & counterexample*: Because the arrows in Figure 1 point from the gray region to $x$ (`clipSigned`), subtracting the unsigned `clipLiteral` along a decreasing coordinate when $x_j < x_{i,j}$ gives $x_j - (x_{i,j} - x_j) = 2x_j - x_{i,j} \ne x_{i,j}$, moving away from the gray region and potentially increasing $f_i$. In `Counterexamples.lean`, `Papers.arxiv_2410_03023.projCounter_literal_sign_discrepancy` verifies on a 1D globally decreasing function that `x - clipLiteral dir x xref ≠ projGray dir xref x`, exits `InGrayRegion`, and increases $f$ above $f(x_{\mathrm{ref}})$, whereas `x - clipSigned dir x xref = projGray dir xref x`.
   - *Repaired formalization*: `ClippingAndSmoothness.lean` formalizes both `Papers.arxiv_2410_03023.clipLiteral` and `Papers.arxiv_2410_03023.clipSigned`, proves `Papers.arxiv_2410_03023.sub_projGray_eq_clipSigned`, and establishes norm equality `Papers.arxiv_2410_03023.norm_toLp_clipSigned_eq_clipLiteral` in $\ell_p$ (`1 \le p \le \infty`), while `Papers.arxiv_2410_03023.caolfFeasible_gray_steps` derives Theorem 1 via `clipSigned` and `projGray`.

4. **Non-strict inequalities in the `(T_2)` derivation (`main.tex:173, 178`, `arXiv:2410.03023v2`)**:
   - *Compiled statement*: In Section 3.1 (`main.tex:171-179`), from $|v_i - f_i(x)| \le \gamma v_i$ ($\gamma \ge 0$) the derivation writes strict inequalities $f_i(x) < (1 + \gamma) v_i$ when $v_i \le f_i(x)$ (`main.tex:173`) and $f_i(x) < v_i < (1 + \gamma) v_i$ when $v_i \ge f_i(x)$ (`main.tex:178`).
   - *Mathematical analysis & counterexample*: Equality holds whenever $\gamma = 0$ (e.g., $x = x_i$), or when $f_i(x) = (1 + \gamma) v_i$ on the boundary of the Lipschitz ball $|f_i(x) - v_i| = M_i \|x - x_i\| = \gamma v_i$. In `Counterexamples.lean`, `Papers.arxiv_2410_03023.strictIneq_case1_counterexample`, `Papers.arxiv_2410_03023.strictIneq_case2_counterexample`, and `Papers.arxiv_2410_03023.strictIneq_case2_pos_gamma_counterexample` witness equality in both cases on $[0, 2]$ for $f(x) = 1 + x$.
   - *Repaired theorems*: `Papers.arxiv_2410_03023.t2Feasible_implies_swcmFeasible` (`Basic.lean`) and `Papers.arxiv_2410_03023.t2Feasible_cases_le` (`MainTheorems.lean`) establish the non-strict inequalities $f_i(x) \le (1 + \gamma) v_i$ and $(v_i \le f_i(x) \le (1+\gamma)v_i) \lor (f_i(x) \le v_i \le (1+\gamma)v_i)$.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2410_03023.lean` | Root module re-exporting the full formalization |
| `Papers/arxiv_2410_03023/Basic.lean` | Definitions 1–2, `(SWCM)`, Gembicki–Haimes goal attainment, Pareto/Chebyshev links, `(T_2)` |
| `Papers/arxiv_2410_03023/ClippingAndSmoothness.lean` | `CoordMonotonicity`, `clipLiteral`, `clipSigned`, `projGray`, `(CAoLF)`, `TauCeti.IsLipschitzGradOn`, `(APPROX)` |
| `Papers/arxiv_2410_03023/MainTheorems.lean` | Problem convexity, Theorem 1 (`th:feasibility`), Remarks 1–3, Theorem 2 (`th:stability`), Figure 2, joint witnesses |
| `Papers/arxiv_2410_03023/Counterexamples.lean` | Counterexamples for `## Formalization Notes` and `Basic.lean` sharpness witnesses |
| `Papers/arxiv_2410_03023/Applications/GraphLaplacian.lean` | Weighted graph Laplacian `L_G(b)`, Rayleigh bounds, $\lambda_2$ monotonicity and Lipschitz continuity |
| `Papers/arxiv_2410_03023/Applications/NetworkFlows.lean` | Incidence matrix `A`, `maxFlowValue` attainment & Lipschitzness, `MCCF` antitone monotonicity & Lipschitzness |
| `Papers/arxiv_2410_03023/Applications/BenchmarkInstantiation.lean` | `budgetSet`, `(CAoLF)` competitiveness for `MCCF`, `MaxFlow`, $\lambda_2$, and `Fin 3` triangle instantiation |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2410_03023`) |
| :--- | :--- |
| Definition 1 (`def:strick`) | `IsStrictlyGammaCompetitive`, `isStrictlyGammaCompetitive_nonneg`, `isStrictlyGammaCompetitive_iff_sInf_of_isCompact` |
| Definition 2 (`def:gamma_competitive`) | `IsRelativelyGammaCompetitive`, `isStrictlyGammaCompetitive_iff_isRelativelyGammaCompetitive_of_isMinOn` |
| Problem `(SWCM)` (`opt:T1`) | `SwcmFeasible`, `IsSwcmOptimal`, `swcmObj`, `exists_isSwcmOptimal`, `IsSwcmOptimal.isWeaklyEfficient`, `swcmObj_eq_chebyshevObj_of_le` |
| Goal Attainment Reduction (§2.1) | `GoalAttainmentFeasible`, `IsGoalAttainmentOptimal`, `swcmFeasible_iff_goalAttainmentFeasible`, `isSwcmOptimal_iff_isGoalAttainmentOptimal_of_pos` |
| Problem `(T_2)` (`opt:T2`) | `T2Feasible`, `IsT2Optimal`, `t2Obj`, `t2Feasible_implies_swcmFeasible`, `t2Feasible_abs_sub_le`, `t2Feasible_cases_le`, `exists_isT2Optimal` |
| Clipping Operator `G_f` & Fig. 1 (`fig:clip_demo`) | `CoordMonotonicity`, `HasCoordMonotonicityPiLp`, `clipLiteral`, `clipSigned`, `projGray`, `InGrayRegion`, `sub_projGray_eq_clipSigned` |
| Problem `(CAoLF)` (`opt:T3`) | `CaolfFeasible`, `CaolfSignedFeasible`, `CaolfCoordFeasible`, `IsCaolfOptimal`, `caolfObj`, `caolf_feasible_convex`, `exists_isCaolfOptimal` |
| Smoothness & `(APPROX)` (§3.2, `opt:approx`) | `TauCeti.IsLipschitzGradOn`, `concaveOn_le_one_add_mul_of_hasFDerivAt`, `convexOn_le_one_add_mul_of_isLipschitzGradOn`, `ApproxFeasible`, `IsApproxOptimal`, `approx_feasible_convex`, `approxFeasible_implies_swcmFeasible`, `approx_joint_witness` |
| Problem Convexity (§4) | `t2Feasible_convex`, `swcmFeasible_convex`, `caolf_feasible_convex`, `approx_feasible_convex` |
| Theorem 1 Feasibility (`th:feasibility`) | `caolfFeasible_gray_steps`, `caolfFeasible_implies_swcmFeasible`, `caolfFeasible_implies_swcmFeasible_univ`, `caolfFeasible_implies_swcmFeasible_box`, `isCaolfOptimal_implies_swcmFeasible*`, `isSwcmOptimal_le_isCaolfOptimal*` |
| Theorem 2 Stability (`th:stability`, `opt:T3_wt`, `opt:T4`) & Remarks 1–2 | `scaledLipschitz`, `kappaMax`, `isCaolfOptimal_const_mul_iff`, `caolfFeasible_t4_implies_tildeT3`, `gamma_tilde_le_kappaMax_mul_gamma_star`, `caolf_stability_sub_le*`, `isCaolfOptimal_stability_sub_le*`, `t2_stability_abs_sub_le` |
| Remark 3 & Figure 2 (`fig:theorem_example`) | `tightnessFun`, `isCaolfOptimal_tightness_piLp`, `tightness_gamma_ratio_eq`, `tightness_gamma_ratio_tendsto`, `tightness_obj_ratio_tendsto`, `closedBall_inter_collinear`, `closedBall_inter_eq_singleton_of_ne` |
| `MCCF` (`exp:concurrent`, `opt:MCCF`) | `incidenceMulVec`, `demandSupply`, `MccfFeasible`, `mccfOptCost`, `mccfOptCost_antitone`, `lipschitzWith_mccfOptCost_*`, `budgetSet`, `exists_isCaolfOptimal_mccf_swcm_*` |
| `MaxFlow` (§5.2.1) | `flow_incidence_conservation`, `maxFlowValue`, `exists_isMaximum_flow`, `maxFlowValue_eq_arrowSum_minCut`, `maxFlowValue_mono`, `lipschitzOnWith_maxFlowValue_*`, `maxFlowValue_competitiveness_*` |
| $\lambda_2$ (§5.2.2) & Multi-Metric Benchmarks | `weightedAdj`, `weightedLaplacian`, `weightedAlgebraicConnectivity`, `weightedAlgebraicConnectivity_mono`, `lipschitzWith_weightedAlgebraicConnectivity_*`, `multiMetricCaolf_competitiveness_*`, `triangle_multiMetric_caolf_optimal` |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using scoped `lake build`, `lake exe runLinter --no-build`, and scoped `lake env .lake/build/bin/module-system 'Papers.arxiv_2410_03023'`.
