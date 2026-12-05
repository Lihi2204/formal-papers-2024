# Bounding the Optimal Number of Policies for Robust $K$-Adaptability (`arXiv:2409.12630v2`)

Lean 4 formalization of Jannis Kurtz, *"Bounding the Optimal Number of Policies for Robust
K-Adaptability"* (`arXiv:2409.12630v2`, 2025-09-03).

## Source & Attribution

- **Title**: *Bounding the Optimal Number of Policies for Robust K-Adaptability*
- **Author(s)**: Jannis Kurtz
- **Copyright**: Copyright © 2025 Jannis Kurtz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.12630 (`arXiv:2409.12630v2`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, remarks, and algorithmic
guarantees in Sections 2–5 of `arXiv:2409.12630v2` (`main.tex`) are
formalized inside `namespace Papers.arxiv_2409_12630` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), reusing existing `PaperLib` optimization,
hyperplane-arrangement, and complexity foundations with zero external megatheorems and zero open
conjectures.

Seven compiled statement discrepancies in `arXiv:2409.12630v2` (Section 3 `ex:bound_k_tight_objective`
unboundedness without $\xi \ge 0$; Section 4.1 Tightness Example 1 sign typo, non-recourse-stability
of half-open intervals, and sharp threshold $k^* = n_y$; Tightness Example 2 missing $^{n_\xi}$
exponent and sharp threshold $k^* = n_y(n_\xi - 1)$; `ex:rhs-number-of-values` literal equality;
Capital Budgeting constraint missing $\frac{1}{2}$ factor on $\Phi$; Section 5.1 explicit vs.
implicit $0\text{--}1$ ILP representation; and Section 5.2 unconstrained threshold $v^*$) are
accompanied by standard-Lean-axiom counterexamples/disproofs and sharp repaired theorems in
[Formalization Notes](#formalization-notes).

Figure 2 (`\label{fig:recourse_stable_regions}`, `ex:plot_recourse-stable_regions`) is formalized in
`ConstraintRegions.lean`. Numerical evaluation tables and empirical benchmark plots (Table 1
`\label{tbl:values_facility_location}`, Figure 1 `\label{fig:approximation_guarantee}`, and the
Section 5.2 experimental runtime/bound plots Figures 3–4) are computational illustrations rather than
mathematical theorems and are outside the theorem scope (while the underlying uniform-demand CFL
bound and Algorithm 1 theoretical guarantees are proved in full).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2409_12630.lean` | Public umbrella module re-exporting all nine paper modules. |
| `Papers/arxiv_2409_12630/Defs.lean` | Euclidean and integer carriers (`EuclidVec`, `intToEuclid`, `setDiam`, `finite_of_isBounded_intToEuclid`), Calafiore--Campi support theorem (`calafioreCampi_card_supportConstraints_le`) and epigraph Helly bridge (`exists_subset_isMinOn_concave_epigraph`), `(2RO)` / `(k-ARO)`, `(2RO-C)` / `(k-ARO-C)`, `AffineConstrSystem`, recourse stability (`IsRecourseStable`, `feasibleSecondStageOn`), and DDID, Capital Budgeting, and Capacitated Facility Location structures. |
| `Papers/arxiv_2409_12630/ObjectiveUncertainty.lean` | Section 3 exact policy bound `k ≥ n_ξ + 1` (`isTwoStageOptimal_iff_isKAdaptOptimal_of_ge_succ`), linear-transform rank reduction (`isTwoStageOptimal_iff_isKAdaptOptimal_of_matrix_rank`), `ex:bound_k_tight_objective` counterexample (`ex_tight_unbounded_counterexample`) and repaired simplex tightness (`ex_tight_simplex_opt_eq`, `ex_tight_simplex_opt_sub_one_eq`), DDID concavity/Hoffman-Lipschitz continuity and `k = n_ξ + 1` bound (`ddid_isTwoStageOptimal_iff_isKAdaptOptimal`), Capital Budgeting example (`cb_objective_kAdapt_exact`), and logarithmic approximation bound (`kAdaptOptVal_sub_le_log`) with additive corollary (`kAdaptOptVal_le_twoStageOptVal_add_of_ge`). |
| `Papers/arxiv_2409_12630/ConstraintUncertainty.lean` | Section 4 `EReal` order/feasibility bridges, general recourse-stable cover bound `min (R * (n_ξ + 1)) |Y|` (`isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_cover`), uncertainty-independent objective improvement `min R |Y|` (`isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_obj_indep`), and `k = 1` equivalence for constraint-wise uncertainty with fixed recourse (`isConstrWiseTwoStageOptimal_iff_isConstrWiseKAdaptOptimal_one`). |
| `Papers/arxiv_2409_12630/ConstraintRegions.lean` | Section 4.1 hyperplane family (`hyperplaneSet`), `maxHyperplaneCount` ($\eta$), Buck rank-quotient cover bounds (`sum_choose_le_three_mul_pow`, `exists_recourseStable_cover_of_isConstrFeasible`, `exists_recourseStable_cover_of_fixedRecourse`), general, fixed-recourse, and $\omega$-rank policy bounds (`isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_randomRecourse`, `..._of_fixedRecourse`, `..._of_maxFixedRecourseRank`), and Example / Figure 2 recourse-stable regions (`exPlotD1_isRecourseStable`–`exPlotD3_isRecourseStable`, `exPlot_hyperplaneSet_ncard`). |
| `Papers/arxiv_2409_12630/ConstraintRegionsApps.lean` | Section 4.1 4-step integer hyperplane counting (`fourStep_maxHyperplaneCount_le`), mixed-integer row-wise bounds (`rowWise_maxHyperplaneCount_le`), `ex:rhs-number-of-values` equality disproof (`exRhs_literal_equality_disproof`) and sharp/paper bounds (`rhsBox_maxHyperplaneCount_le_sharp`), hyperplane-exclusion remark (`hyperplaneSet_ncard_le_of_compact_interval`), Capital Budgeting `1/2`-factor disproof (`cbConstrLiteralWrong_disproof`) and policy bounds (`cbConstr_twoStage_eq_kAdapt`), and Capacitated Facility Location rank/hyperplane/cover/policy bounds (`cfl_exists_recourseStable_cover`, `cfl_twoStage_eq_kAdapt`, `cfl_uniformDemand_kAdapt`). |
| `Papers/arxiv_2409_12630/ConstraintApprox.lean` | Section 4.1 tightness Example 1 disproofs (`tightEx1_sign_typo_disproof`, `tightEx1_halfOpen_not_isRecourseStable_of_ge_two`, `tightEx1_kAdapt_ny_eq_zero`) and sharp threshold (`tightEx1_sharp_threshold`), tightness Example 2 repaired domain and threshold `k^* = n_y(n_ξ - 1)` (`tightEx2_twoStage_eq`, `tightEx2_kAdapt_mul_eq`, `tightEx2_kAdapt_lt_mul_gt`), and the constraint-uncertainty approximation bound (`kAdaptConstrOptVal_mul_le_twoStageConstrOptVal_add_log`, `kAdaptConstrOptVal_le_twoStageConstrOptVal_add_log_of_ge`). |
| `Papers/arxiv_2409_12630/FiniteUncertainty.lean` | Section 5.1 explicit finite `(2RO-C)`/`(k-ARO-C)` encoding (`ExplicitFiniteKROInstance`), Euclidean embedding (`twoStageConstrOptVal_explicitFinite`, `kAdaptConstrOptVal_explicitFinite`), and unconditional $\mathrm{NP}$-completeness via Set Cover (`kEquivLanguage_inNP`, `polyTimeManyOneReducible_setCover_kEquiv`, `kEquivLanguage_isNPComplete`). |
| `Papers/arxiv_2409_12630/FiniteUncertaintyImplicit.lean` | Implicit $0\text{--}1$ ILP finite-uncertainty representation (`ImplicitILPKROInstance`) and $\mathrm{coNP}$-hardness reduction from `zeroOneILPLanguageᶜ` (`polyTimeManyOneReducible_zeroOneILPCompl_kEquivImplicit`, `forall_compl_inNP_reducible_kEquivImplicit`). |
| `Papers/arxiv_2409_12630/FiniteUncertaintyGreedy.lean` | Section 5.2 no-first-stage min-max-min reduction to minimum Set Cover (`finiteSetCoverInstance`, `twoStage_eq_kAdapt_iff_minCoverSize_le`), `main.tex:854` unconstrained `v^*` disproof (`erratum854_feasible_and_unconstr_not_isCoverable`) and repair (`erratum854_repaired_isCoverable_and_minCoverSize`), big-$M$ subproblem equivalence (`bigM_maxSetCover_eq`), Algorithm 1 harmonic/logarithmic bounds (`finiteSetCover_greedySetCover_thm`, `finiteSetCover_greedyTrace_thm`), and the first-iteration lower bound (`ceil_div_maxSetCard_le_minCoverSize`, `ceil_div_bigM_le_minCoverSize`). |

## Formalization Notes

This document records compiled mathematical discrepancies observed in Jannis Kurtz,
*"Bounding the Optimal Number of Policies for Robust K-Adaptability"*, `arXiv:2409.12630v2`
(`main.tex`), together with their Lean 4 counterexamples and
repaired statements. All disproofs and repaired theorems are proved under standard Lean axioms.

### 1. Objective-Uncertainty Tightness Example (`main.tex`, line 197)

- **Compiled statement**: Defines $\mathcal{U} = \{ \xi \in \mathbb{R}^{n_\xi} : \sum_{i=1}^n \xi_i = 1 \}$
  and $\mathcal{Y} = \{ y \in \{0, 1\}^{n_y} : \sum y_i = 1 \}$ (with $n_\xi = n_y = n$), omitting
  nonnegativity $\xi \ge 0$, and states $\mathrm{opt}(n_\xi) = \frac{1}{n}$ and
  $\mathrm{opt}(n_\xi - 1) = \frac{1}{n - 1} > \mathrm{opt}(n_\xi)$.
- **Discrepancy on genuine carriers**: Without $\xi \ge 0$, $\mathcal{U}$ is an unbounded affine
  hyperplane rather than a compact uncertainty set. For every $n_\xi \ge 2$, $1 \le k \le n_\xi - 1$,
  and any $y^1, \dots, y^k \in \mathcal{Y}$, at least one coordinate $t \in [n_\xi]$ is omitted, so
  setting $\xi_j = B$ ($j \neq t$) and $\xi_t = 1 - (n_\xi - 1)B$ puts $\xi \in \mathcal{U}$ with
  $\min_i \xi^\top y^i = B$, making the inner worst-case value unbounded above.
- **Verified counterexample**:
  `Papers.arxiv_2409_12630.ex_tight_unbounded_counterexample`
  (`Papers/arxiv_2409_12630/ObjectiveUncertainty.lean`).
- **Repaired statements**: Restricting $\mathcal{U}$ to the standard probability simplex
  `stdSimplexU n_ξ` ($\xi \ge 0$ and $\sum_i \xi_i = 1$) restores compactness and yields exact
  optimal values $\mathrm{opt}(n_\xi) = 1 / n_\xi$ (`ex_tight_simplex_opt_eq`),
  $\mathrm{opt}(n_\xi - 1) = 1 / (n_\xi - 1)$ (`ex_tight_simplex_opt_sub_one_eq`), and
  $\mathrm{opt}(n_\xi) < \mathrm{opt}(n_\xi - 1)$ for $n_\xi \ge 2$ (`ex_tight_simplex_strict_gap`)
  in `Papers/arxiv_2409_12630/ObjectiveUncertainty.lean`.

### 2. Tightness Example 1 for `\label{rem:bound_k_constraint_rank}` (`main.tex`, lines 592–619)

Three discrepancies appear in the first tightness example of Section 4.1:

- **2a. Sign typo (`main.tex`, line 607)**:
  - *Compiled statement*: Rewrites $\xi_1 \le \sum_{i=1}^{n_y} y_i + 1$ as
    $-\xi_1 \ge -\sum_{i=1}^{n_y} y_i + 1$.
  - *Discrepancy*: The constant $+1$ was not negated (`-\sum y_i - 1` is required). For any
    $n_y, n_\xi \ge 1$, $\xi = (1, \dots, 1) \in [0, n_y]^{n_\xi}$ and $y = 0 \in \{0, 1\}^{n_y}$
    satisfy $\xi_1 \le \sum y_i + 1$ ($1 \le 1$) while violating $-\xi_1 \ge -\sum y_i + 1$
    ($-1 \ge 1$).
  - *Verified disproof*: `Papers.arxiv_2409_12630.tightEx1_sign_typo_disproof`
    (`Papers/arxiv_2409_12630/ConstraintApprox.lean`).

- **2b. Non-recourse-stability of half-open intervals (`main.tex`, line 611)**:
  - *Compiled statement*: Claims $\mathcal{D}_j := \{\xi \in \mathcal{U} : \xi_1 \in [j - 1, j)\}$
    ($j = 1, \dots, n_y + 1$) are recourse-stable with
    $\mathcal{Y}_{\mathcal{D}_j} = \{y \in \{0, 1\}^{n_y} : \sum_{i=1}^{n_y} y_i = j - 1\}$.
  - *Discrepancy*: For any $n_y \ge 2$ and $2 \le j \le n_y$, a binary vector $y$ with
    $\sum_{i=1}^{n_y} y_i = j - 2$ is feasible at the closed left endpoint $\xi_1 = j - 1 \in \mathcal{D}_j$
    (since $j - 2 \le j - 1 \le (j - 2) + 1$) yet infeasible at $\xi_1 = j - \frac{1}{2} \in \mathcal{D}_j$,
    so $\mathcal{D}_j$ is not recourse-stable.
  - *Verified disproofs*: `Papers.arxiv_2409_12630.tightEx1_halfOpen_not_isRecourseStable_of_ge_two`
    and `Papers.arxiv_2409_12630.tightEx1_halfOpen_two_not_isRecourseStable`
    (`Papers/arxiv_2409_12630/ConstraintApprox.lean`).
  - *Repaired statements*: Using open intervals `(j - 1, j)` for $j = 1, \dots, n_y$ (`tightEx1Open`)
    gives genuine recourse-stable regions (`tightEx1_open_isRecourseStable`) whose closures cover
    `[0, n_y]^{n_ξ}` (`tightEx1_boxU_subset_iUnion_closure_open`).

- **2c. Exact optimal policy count (`main.tex`, line 618)**:
  - *Compiled statement*: Claims $k^* = n_y + 1$ policies are required for optimality.
  - *Discrepancy*: Every $\xi_1 \in [0, n_y]$ lies in at least one closed interval $[m, m + 1]$ with
    $m \in \{0, \dots, n_y - 1\}$ (since $\xi_1 = n_y$ is already covered by $m = n_y - 1$), so
    $k = n_y$ policies attain optimal value $0$.
  - *Verified disproof and repair*: `Papers.arxiv_2409_12630.tightEx1_kAdapt_ny_eq_zero` proves
    that $k = n_y$ attains $0$, `tightEx1_kAdapt_lt_ny_eq_top` proves $k < n_y$ yields $\top$, and
    `Papers.arxiv_2409_12630.tightEx1_sharp_threshold` establishes the sharp threshold
    $k^* = n_y$ (`= 0 ↔ n_y ≤ k`) in `Papers/arxiv_2409_12630/ConstraintApprox.lean`.

### 3. Tightness Example 2 (`main.tex`, lines 620–631)

- **Compiled statement**: Defines $\mathcal{U}' = \{\xi \in [0, n_y] : \sum_{i=2}^{n_\xi} \xi_i = 1\}$
  (omitting the dimension exponent $^{n_\xi}$ on $[0, n_y]$ at line 621) and writes at line 630
  that *"we have the same $n_y + 1$ recourse-stable regions on the $y$-variables as in the latter
  example"*, obtaining $(n_y + 1)(n_\xi - 1) \in \mathcal{O}(n_\xi n_y)$ policies.
- **Discrepancy on genuine carriers**: Restoring $\xi \in [0, n_y]^{n_\xi}$ (`tightEx2U`), the same
  boundary coverage of $\xi_1 \in [0, n_y]$ by $n_y$ intervals $[m, m + 1]$ ($m = 0, \dots, n_y - 1$)
  means the sharp policy threshold is $k^* = n_y (n_\xi - 1)$ rather than $(n_y + 1)(n_\xi - 1)$.
- **Verified formalization**: For $n_y \ge 1$ and $n_\xi \ge 3$,
  `Papers.arxiv_2409_12630.tightEx2_twoStage_eq` proves the two-stage optimal value is
  $\frac{1}{n_\xi - 1}$, `Papers.arxiv_2409_12630.tightEx2_kAdapt_mul_eq` proves that
  $k = n_y (n_\xi - 1)$ policies already achieve $\frac{1}{n_\xi - 1}$ (refuting necessity of
  $(n_y + 1)(n_\xi - 1)$), and `Papers.arxiv_2409_12630.tightEx2_kAdapt_lt_mul_gt` proves
  strictly worse inner value for every $k < n_y (n_\xi - 1)$ (`ConstraintApprox.lean`).

### 4. Mixed-Integer Row-Wise Box Example (`main.tex`, lines 665–678)

- **Compiled statement**: Assumes $\mathcal{Y} \subseteq \mathbb{Z}_+^{n_y} \cap [0, u]$ with
  $B, B^i \in \mathbb{Z}^{n_y}$ (a matrix dimension typo for $\mathbb{Z}^{m \times n_y}$), and
  writes equalities (`main.tex:668`)
  $$
  \beta_l^i = (2 u^\top |b_l^i| + 1) \ \forall i \in [n_\xi], \quad \beta_l^0 = 2(u^\top |b_l| + 1)
  $$
  for the quantities $\beta_l^i = \max_{y \in \mathcal{Y}} y^\top b_l^i - \min_{y \in \mathcal{Y}} y^\top b_l^i + 1$
  of `\eqref{eq:eta_procedure_betai_definition}`.
- **Discrepancy on genuine carriers**: Because $0 \le y \le u$, for any $y_1, y_2 \in \mathcal{Y}$ we
  have $y_1^\top b - y_2^\top b \le u^\top |b|$, so $\beta_l^i \le u^\top |b_l^i| + 1$ and
  $\beta_l^0 \le u^\top |b_l| + 1$ (without the factor of $2$, and without doubling $+1$ in
  $\beta_l^0$). Even for $m = n_y = n_\xi = 1$, $u = (1)$, and $B = B^0 = (1)$, the exact counts are
  $\beta_0^0 = \beta_0^1 = 2$, strictly below $2(u^\top |b_0| + 1) = 4$ and $2 u^\top |b_0^0| + 1 = 3$.
- **Verified counterexample**:
  `Papers.arxiv_2409_12630.exRhs_literal_equality_disproof`
  (`Papers/arxiv_2409_12630/ConstraintRegionsApps.lean`).
- **Repaired statements**: Sharp upper bounds `y_dot_sub_y_dot_le_abs`,
  `rhsBox_hyperplaneSet_ncard_le_sharp`, `rhsBox_maxHyperplaneCount_le_sharp`, and
  `rhsBox_fixedRecourse_maxHyperplaneCount_le_sharp` (together with the looser paper-stated upper
  bounds `rhsBox_maxHyperplaneCount_le_paper` and
  `rhsBox_fixedRecourse_maxHyperplaneCount_le_paper`) in
  `Papers/arxiv_2409_12630/ConstraintRegionsApps.lean`.

### 5. Capital Budgeting Constraint Reformulation (`main.tex`, lines 683–706)

- **Compiled statement**: Section 2.2 (`main.tex:156`) defines project costs as
  $c_i(\xi) = \bigl(1 + \frac{1}{2} \Phi_i^\top \xi\bigr) c_i^0$ and the second-stage feasible set
  as $\mathcal{Y}(x, \xi) = \{ y \in \{0, 1\}^n : c(\xi)^\top (x + y) \le B,\ x + y \le e \}$.
  Equation `\eqref{eq:constraint_capital_budgeting}` (`main.tex:688`) omits the $\frac{1}{2}$ factor
  on $\Phi$, writing
  $$
  \sum_{j=1}^{\rho} \left( \sum_{i=1}^n c_i^0 (x_i + y_i) \Phi_{ij} \right) \xi_j \le B - \sum_{i=1}^n c_i^0 (x_i + y_i),
  $$
  and lines 692–702 compute $\bar{c}_0 = 4 \sum_{i=1}^n |c_i^0| + 1$ and
  $\bar{c} = 4 \sum_{i=1}^n |c_i^0 \Phi_{ij}| + 1$ assuming $0 \le x_i + y_i \le 2$ on the unscaled
  equation.
- **Discrepancy on genuine carriers**: Omitting $\frac{1}{2}$ changes the feasible set of the budget
  constraint. For $n = \rho = 1$, $c_1^0 = 1$, $\Phi_{11} = 2$, $B = 2$, $x_1 = 1$, $y_1 = 0$, and
  $\xi_1 = 1 \in [-1, 1]$, we have $c(\xi)(x_1 + y_1) = (1 + \frac{1}{2} \cdot 2 \cdot 1) \cdot 1 = 2 \le B$
  and $x_1 + y_1 \le 1$, whereas `\eqref{eq:constraint_capital_budgeting}` requires
  $2 \le 2 - 1 = 1$. Moreover, clearing the $\frac{1}{2}$ denominator by multiplying by $2$ (for
  integer $c^0, \Phi, 2B$) scales the $x_i + y_i$ bounds: enforcing $x_i + y_i \le 1$ yields
  $\eta \le (4 \sum |c_i^0| + 1) \prod_j (4 \sum |c_i^0 \Phi_{ij}| + 1)$, whereas without
  $x_i + y_i \le 1$ ($0 \le x_i + y_i \le 2$) the scaled constant factor in $\bar{v}_0 - \underline{v_0} + 1$
  is $8 \sum |c_i^0| + 1$.
- **Verified counterexample**:
  `Papers.arxiv_2409_12630.cbConstrLiteralWrong_disproof`
  (`Papers/arxiv_2409_12630/ConstraintRegionsApps.lean`).
- **Repaired statements**: The scaled integer system `cbConstrSys` is proved equivalent to the
  Section 2.2 budget constraint in `cbConstr_isFeasible_iff`, with hyperplane bounds
  `cbConstr_maxHyperplaneCount_le` (using $x + y \le e$) and
  `cbConstr_maxHyperplaneCount_le_without_sum_bound` ($8 \sum |c_i^0| + 1$ without $x + y \le e$),
  and Capital Budgeting policy bounds `cbConstr_twoStage_eq_kAdapt`, `cbConstr_isOptimal_iff`,
  `cbConstr_reward_twoStage_eq_kAdapt`, and `cbConstr_obj_indep_twoStage_eq_kAdapt`
  (`ConstraintRegionsApps.lean`).

### 6. Input Representation in `\label{thm:np-completeness}` (`main.tex`, lines 819–845)

- **Compiled statement**: Defines the $k$-equivalence problem without specifying whether the feasible
  sets $\mathcal{X}, \mathcal{Y}$ and finite uncertainty set $\mathcal{U}$ are encoded explicitly as
  finite tables or implicitly by linear/integer inequalities, and states in Theorem
  `\label{thm:np-completeness}` (`main.tex:840–842`) that *"The $k$-equivalence problem is
  NP-complete, even if the uncertainty only appears in the objective function."*
- **Representation discrepancy**: When $\mathcal{X}$, $\mathcal{Y}$, and $\mathcal{U}$ are encoded
  explicitly as finite tables (`ExplicitFiniteKROInstance`), $k$-equivalence is indeed unconditionally
  $\mathrm{NP}$-complete (`Papers.arxiv_2409_12630.kEquivLanguage_isNPComplete` in
  `Papers/arxiv_2409_12630/FiniteUncertainty.lean`). However, if $\mathcal{Y} = \{y \in \{0, 1\}^d : Ay \le b\}$
  is given implicitly by a $0\text{--}1$ integer linear program (`ImplicitILPKROInstance`, even with
  $\mathcal{X} = \{0\}$ and pure objective uncertainty $g(y, \xi) = -\xi^\top y$), deciding
  $k$-equivalence is $\mathrm{coNP}$-hard, since `zeroOneILPLanguageᶜ` reduces in polynomial time to
  `kEquivImplicitLanguage`.
- **Verified counter-complexity theorems**:
  `Papers.arxiv_2409_12630.polyTimeManyOneReducible_zeroOneILPCompl_kEquivImplicit`,
  `Papers.arxiv_2409_12630.forall_compl_inNP_reducible_kEquivImplicit`,
  `Papers.arxiv_2409_12630.inNP_compl_zeroOneILP_of_inNP_kEquivImplicit`, and
  `Papers.arxiv_2409_12630.inP_zeroOneILP_of_inP_kEquivImplicit`
  (`Papers/arxiv_2409_12630/FiniteUncertaintyImplicit.lean`).

### 7. Unconstrained Threshold $v^*$ in Section 5.2 (`main.tex`, line 854)

- **Compiled statement**: For the no-first-stage min-max-min problem `\eqref{eq:min-max-min}`, line 854
  writes the optimal `(2RO-C)` value as
  $$
  v^* := \max_{\xi \in \mathcal{U}} \min_{y \in \mathcal{Y}} g(y, \xi),
  $$
  omitting the second-stage constraint $B(\xi) y \ge h(\xi)$ inside $\min_{y \in \mathcal{Y}}$, before
  defining $\mathcal{S}_y := \{\xi \in \mathcal{U} : B(\xi) y \ge h(\xi),\, g(y, \xi) \le v^*\}$.
- **Discrepancy on genuine carriers**: If some $y \in \mathcal{Y}$ is infeasible for some
  $\xi \in \mathcal{U}$ while attaining a smaller raw objective value $g(y, \xi)$ than every feasible
  policy at $\xi$, the unconstrained expression `twoStageUnconstrVal` drops strictly below the true
  constrained `(2RO-C)` value. Consequently, the Set Cover instance `{S_y}` built with the literal
  line 854 threshold can be uncoverable even on a feasible problem instance.
- **Verified counterexample**: On the concrete feasible 2-scenario, 2-decision instance
  `(erratum854Sys, erratum854Obj, erratum854Xi, erratum854Y)` (`y ≥ ξ`, `g = y_0`,
  `ξ ∈ {0, 1}`, `y ∈ {0, 1}`), `twoStageUnconstrVal = 0` makes `finiteSetCoverInstance` uncoverable,
  proved in `Papers.arxiv_2409_12630.erratum854_feasible_and_unconstr_not_isCoverable`
  (`Papers/arxiv_2409_12630/FiniteUncertaintyGreedy.lean`).
- **Repaired statements**: Defining $v^*$ via `twoStageConstrInnerVal` over `constrObj` (which maps
  infeasible $(y, \xi)$ to $\top$) yields `v^* = 1` and coverability on the same witness
  (`erratum854_repaired_isCoverable_and_minCoverSize`), general coverability
  (`isCoverable_finiteSetCoverInstance`), and exact equivalence with minimum set cover
  (`twoStage_eq_kAdapt_iff_minCoverSize_le`) in
  `Papers/arxiv_2409_12630/FiniteUncertaintyGreedy.lean`.
