# Counterfactual Explanations for Linear Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Counterfactual Explanations for Linear Optimization* (`arXiv:2405.15431v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following notes record seven statement discrepancies identified in the compiled LaTeX source of `arXiv:2405.15431v1` (`paper_main.tex`) during formalization. Each entry cites the exact source location in `arXiv:2405.15431v1`, provides a compiling Lean 4 counterexample on genuine linear programs satisfying the paper's standing assumptions, and points to the amended theorem formalized in this repository.

### 1. Nonempty Optimal Set in Strong CE $\Rightarrow$ Weak CE

- **Source location (`arXiv:2405.15431v1`)**: Section 2, Strong Counterfactual Explanation definition and Proposition (item 1), `paper_main.tex`, lines 313–327.
- **Note**: A strong CE is defined as $(c, A, b) \in \mathcal{H}$ with $\mathcal{X}^* \subset \mathcal{D}(\hat x)$, without requiring $\mathcal{X}^*$ to be nonempty. If $(c, A, b) \in \mathcal{H}$ yields an infeasible or unbounded LP, then $\mathcal{X}^* = \emptyset \subset \mathcal{D}(\hat x)$ holds vacuously, whereas a weak CE requires the existence of an optimal solution in $\mathcal{D}(\hat x)$.
- **Lean counterexample**: `Papers.arxiv_2405_15431.exists_isStrongCE_not_isWeakCE` in [`Defs.lean`](Papers/arxiv_2405_15431/Defs.lean) (compact convex interval mutable space $\mathcal{H} = \{(1, a, 1) : a \in [0, 1]\}$ containing the feasible present problem $(\hat c, \hat A, \hat b) = (1, 1, 1)$ with optimal solution $\hat x = 1 \notin [2, \infty)$, together with the infeasible member $(1, 0, 1) \in \mathcal{H}$).
- **Formalized statement**: Requiring $\mathcal{X}^*$ to be nonempty (`IsNonemptyStrongCE`, or an explicit optimal-solution existence hypothesis) yields the implication: `Papers.arxiv_2405_15431.IsNonemptyStrongCE.to_isWeakCE` and `Papers.arxiv_2405_15431.IsStrongCE.to_isWeakCE_of_exists_optimal` in [`Defs.lean`](Papers/arxiv_2405_15431/Defs.lean).

### 2. Boundary Case $\hat c^\top \hat x = 0$ in Weak CE $\Rightarrow$ Relative CE

- **Source location (`arXiv:2405.15431v1`)**: Section 2, Relative Counterfactual Explanation standing assumption and Proposition (item 2), `paper_main.tex`, lines 336 and 347–353.
- **Note**: The standing assumption is $\hat c^\top \hat x \ge 0$, and the proposition states that for every weak CE there exists $\alpha \ge 0$ making it a relative CE. When $\hat c^\top \hat x = 0$, every $\alpha \ge 0$ gives $\alpha \hat c^\top \hat x = 0$, so any weak CE whose feasible points in $\mathcal{D}(\hat x)$ have strictly positive objective value fails to be a relative CE for all $\alpha \ge 0$.
- **Lean counterexample**: `Papers.arxiv_2405_15431.exists_isWeakCE_not_exists_isRelativeCE_of_zero_optVal` in [`Defs.lean`](Papers/arxiv_2405_15431/Defs.lean) (1D LP with present problem $\hat c = 1, \hat A = 1, \hat b = 0, \hat x = 0$, favored set $x \ge 1$, and weak CE $b = 1$).
- **Formalized statement**: The implication holds whenever $\hat c^\top \hat x > 0$ (`Papers.arxiv_2405_15431.exists_isRelativeCE_of_isWeakCE_of_pos`), or whenever $\hat c^\top \hat x = 0$ implies $c^\top x \le 0$ for the favored optimal solution (`Papers.arxiv_2405_15431.exists_isRelativeCE_of_isWeakCE_of_zero_imp`) in [`Defs.lean`](Papers/arxiv_2405_15431/Defs.lean).

### 3. Connected Intersection in the Disconnected Weak-CE Example

- **Source location (`arXiv:2405.15431v1`)**: Section 3.1, Example `ex:feasible_region_disconnected`, `paper_main.tex`, lines 479–481.
- **Note**: The text sets $\mathcal{H} = \{(c_1, c_2) : 0.5 \le c_1, c_2 \le 1.5\}$ and concludes that $(\mathcal{C}_3 \cup \mathcal{C}_4) \cap \mathcal{H}$ is disconnected. Because $c_2 \ge 0.5 > 0$ throughout $\mathcal{H}$, $\mathcal{C}_4 = \{|c_1| \le -c_2\}$ does not meet $\mathcal{H}$, and the intersection equals the convex triangle $\{(c_1, c_2) : 0.5 \le c_1 \le c_2 \le 1.5\}$, which is connected.
- **Lean counterexample**: `Papers.arxiv_2405_15431.l1Disconnected_literal_inter_eq`, `Papers.arxiv_2405_15431.l1Disconnected_literal_convex`, and `Papers.arxiv_2405_15431.l1Disconnected_literal_isConnected` in [`WeakCE.lean`](Papers/arxiv_2405_15431/WeakCE.lean).
- **Formalized statement**: Allowing negative $c_2$ (e.g. $0.5 \le c_1 \le 1.5$ with $-1.5 \le c_2 \le 1.5$, or the strip $0.5 \le c_1 \le 1.5$) meets both $\mathcal{C}_3$ and $\mathcal{C}_4$ in separated components and is disconnected: `Papers.arxiv_2405_15431.l1Disconnected_repaired_not_isConnected` and `Papers.arxiv_2405_15431.l1Disconnected_strip_not_isConnected` in [`WeakCE.lean`](Papers/arxiv_2405_15431/WeakCE.lean).

### 4. Missing Hypotheses in the `(0, \hat A, \hat b) \in \mathcal{H}` Convexity Proposition

- **Source location (`arXiv:2405.15431v1`)**: Section 3.1, Proposition following `ex:feasible_region_disconnected`, `paper_main.tex`, lines 483–488.
- **Note**: The proposition states that $(0, \hat A, \hat b) \in \mathcal{H}$ implies convexity of the $x$-space projection of `WCEP`. Its proof equates the projection with the intersection of the present LP feasible region and $\mathcal{D}(\hat x)$, which relies on two unstated hypotheses: (a) $\mathcal{D}(\hat x)$ must be convex (mentioned earlier in item 3 on line 409), and (b) $(A, b)$ must remain fixed at $(\hat A, \hat b)$ across $\mathcal{H}$ (otherwise other tuples in $\mathcal{H}$ can introduce optimal solutions outside the present feasible set whose convex combinations fail to be optimal for any $(c, A, b) \in \mathcal{H}$).
- **Lean counterexamples**: `Papers.arxiv_2405_15431.zeroCost_nonconvexD_counterexample` (fixed $(A, b)$ with compact convex $\mathcal{H} = \{(c, 1, 0) : c \in [0, 1]\}$, present optimal $\hat x = 0 \notin \mathcal{D}$, and non-convex $\mathcal{D} = \{1, 2\}$) and `Papers.arxiv_2405_15431.zeroCost_varyingAb_counterexample` (convex half-space $\mathcal{D} = \{x : x_1 \le 1\}$ and compact convex polyhedral $\mathcal{H}$ containing present optimal $\hat x = (2, 0) \notin \mathcal{D}$ with varying $(A, b)$) in [`WeakCE.lean`](Papers/arxiv_2405_15431/WeakCE.lean).
- **Formalized statement**: Assuming $\mathcal{D}$ is convex, $(0, \hat A, \hat b) \in \mathcal{H}$, and every $(c, A, b) \in \mathcal{H}$ satisfies $A = \hat A$ and $b = \hat b$, the $x$-projection equals $\{x : \hat A x \ge \hat b,\; x \ge 0\} \cap \mathcal{D}$ and is convex: `Papers.arxiv_2405_15431.wcep_xProj_eq_feasible_inter_of_zero_mem` and `Papers.arxiv_2405_15431.wcep_xProj_convex_of_zero_mem` in [`WeakCE.lean`](Papers/arxiv_2405_15431/WeakCE.lean).

### 5. Quadrant Sign Reversal in the Strong CE Openness Example

- **Source location (`arXiv:2405.15431v1`)**: Section 3.2, openness example for `SCEP`, `paper_main.tex`, lines 524–531.
- **Note**: For the minimization LP $\min c_1 x_1 + c_2 x_2$ over $0 \le x_1, x_2 \le 1$, the text states that the extreme point $(1, 0)$ is uniquely optimal for $(c_1, c_2) \in (0, \infty) \times (-\infty, 0)$. For minimization, that quadrant uniquely selects $(0, 1) \notin \mathcal{D}$; the extreme point $(1, 0)$ is uniquely optimal precisely for $(c_1, c_2) \in (-\infty, 0) \times (0, \infty)$, which is still an open set.
- **Lean counterexample**: `Papers.arxiv_2405_15431.exists_box_min_neg_x1_counterexample` in [`StrongCE.lean`](Papers/arxiv_2405_15431/StrongCE.lean) (using $c = (1, -1)$).
- **Formalized statement**: `Papers.arxiv_2405_15431.isIneqPrimalOptimal_box_unique_e0_iff`, `Papers.arxiv_2405_15431.isStrongCE_box_set_eq`, and `Papers.arxiv_2405_15431.isOpen_strongCE_box_set` in [`StrongCE.lean`](Papers/arxiv_2405_15431/StrongCE.lean).

### 6. Transpose Typo and Optimal-Solution Existence in Theorem `thm:SCEP`

- **Source location (`arXiv:2405.15431v1`)**: Section 3.2, Theorem `thm:SCEP`, `paper_main.tex`, lines 537–566.
- **Note**:
  1. In the third constraint of `SCEP'`, $-b\tau^\top + A\Gamma \ge 0$, the matrix dimensions $A \in \mathbb{R}^{m \times n}$, $\Gamma \in \mathbb{R}_+^{q \times n}$, and $b\tau^\top \in \mathbb{R}^{m \times q}$ do not conform; the constraint from dualizing row-wise over $q$ rows is $-b\tau^\top + A\Gamma^\top \ge 0$.
  2. The dualization of $\max_{x \in \mathcal{U}} w_i^\top x \le h_i$ relies on $\mathcal{U}$ being nonempty (i.e., the inner LP admitting at least one optimal solution). On compact convex mutable spaces $\mathcal{H}$ containing a feasible present problem $(\hat c, \hat A, \hat b) \in \mathcal{H}$ with $\hat x \notin \mathcal{D}$ and $\hat c^\top \hat x > 0$, an infeasible member $(c, A, b) \in \mathcal{H}$ can create a strict optimal-value gap between literal `SCEP` and `SCEP'` (`sInf SCEP ≤ 1/5 < 3/10 ≤ sInf SCEP'`), and `SCEP'` can remain feasible even when `IsNonemptyStrongCE` is empty across all of $\mathcal{H}$.
- **Lean counterexamples**: `Papers.arxiv_2405_15431.exists_isStrongCE_not_exists_scepDualFeasible` (compact convex interval $\mathcal{H}$ with present problem $\hat A = 1/5$, $\hat x = 5 \notin [1, 2]$, and strict `sInf` gap between literal `SCEP` and `SCEP'`) and `Papers.arxiv_2405_15431.exists_scepDualFeasible_not_isNonemptyStrongCE` (compact convex interval $\mathcal{H}$ with present problem $\hat b = (-1, 1/2)$, $\hat x = 1/2 \notin [2, \infty)$, where `SCEP'` is feasible at $b = (-1, 2)$ while `IsNonemptyStrongCE` is empty on $\mathcal{H}$) in [`StrongCE.lean`](Papers/arxiv_2405_15431/StrongCE.lean).
- **Amended theorems**: `Papers.arxiv_2405_15431.scepDualFeasible` (using $A\Gamma^\top$) in [`Defs.lean`](Papers/arxiv_2405_15431/Defs.lean), and `Papers.arxiv_2405_15431.scepDualFeasible_imp_isStrongCE`, `Papers.arxiv_2405_15431.forall_isIneqPrimalOptimal_mem_poly_iff_exists_scepDualFeasible`, and `Papers.arxiv_2405_15431.scep_sInf_eq_scepDual_sInf` in [`StrongCE.lean`](Papers/arxiv_2405_15431/StrongCE.lean).

### 7. Printed Interval Range in Example `ex:RCEP_non-convex_cAb`

- **Source location (`arXiv:2405.15431v1`)**: Section 3.3, Example `ex:RCEP_non-convex_cAb`, `paper_main.tex`, lines 592–600.
- **Note**: The constraints $x_1 = \beta$, $\alpha x_1 = 1$, $0 \le x_1 \le 1$, $0 \le \alpha \le 2$, $0 \le \beta \le 1$ force $\beta = 1 / \alpha$ with $1 \le \alpha \le 2$, whereas the text prints $\frac{1}{2} \le \alpha \le 1$. For $\alpha = 1/2$, $\beta = 1/\alpha = 2$ violates $\beta \le 1$; conversely, $(\alpha, \beta) = (2, 1/2)$ is feasible yet violates $\alpha \le 1$. The exact projection $\{(\alpha, \beta) : \beta = 1/\alpha,\; 1 \le \alpha \le 2\}$ remains non-convex.
- **Lean counterexample**: `Papers.arxiv_2405_15431.example_rcep_paramProj_erratum_witness` in [`RelativeCE.lean`](Papers/arxiv_2405_15431/RelativeCE.lean).
- **Amended theorems**: `Papers.arxiv_2405_15431.example_rcep_paramProj_eq`, `Papers.arxiv_2405_15431.not_convex_example_rcep_paramProj`, and `Papers.arxiv_2405_15431.example_rcepFeasible_paramProj_not_convex` in [`RelativeCE.lean`](Papers/arxiv_2405_15431/RelativeCE.lean).

## Source & Attribution

- **Title**: *Counterfactual Explanations for Linear Optimization*
- **Author(s)**: Jannis Kurtz, Ş. İlker Birbil, Dick den Hertog
- **Copyright**: Copyright © 2024 Jannis Kurtz, Ş. İlker Birbil, Dick den Hertog (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15431 (`arXiv:2405.15431v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: Every compiled mathematical definition, proposition, theorem, corollary, structural example, convex/linear reformulation, and LP-based feasibility test in Sections 2 and 3 (and the Appendix proof), together with the reduced diet linear program (`eq:toy_dietproblem`) and the `WCEP ≤ SCEP` infimal distance comparison in Section 4.1.1.
- **Outside scope**: The empirical computational benchmarks run with Gurobi on the full Syria diet dataset (Section 4.1.2) and the NETLIB benchmark suite (Section 4.2) are experimental solver timings and empirical tables rather than mathematical theorems and are not formalized.
- **Statement discrepancies**: Seven minor statement discrepancies in `arXiv:2405.15431v1` (missing boundary/nonemptiness hypotheses, a matrix transpose, and sign/interval typos in three examples) are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2405_15431` and are re-exported by [`Papers/arxiv-2405.15431.lean`](Papers/arxiv_2405_15431/).

| Paper section (`arXiv:2405.15431v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 2 (`sec:definitions`, `prop:weak_CEs`, Strong/Weak/Relative CE relations, Section 2.4 feasibility recovery) | [`Defs.lean`](Papers/arxiv_2405_15431/Defs.lean) | `IsWeakCE`, `IsStrongCE`, `IsNonemptyStrongCE`, `IsRelativeCE`, `wcepFeasible`, `wcepDualFeasible`, `scepDualFeasible`, `rcepFeasible`, `ColumnwiseParamSpace`, `IsSeparableDist`, `rcepTransformedFeasible`, Section 2 propositions, `isNonemptyStrongCE_univ_iff_isWeakCE`, `isWeakCE_zero_univ_iff_exists_feasible`, non-vacuity witness, and Section 2 counterexamples |
| Section 3.1 (`sec:results_weakCE`, `thm:weakCE_reformulation`, `thm:openess_weakCE`, `ex:feasible_region_non-convex`, `ex:feasible_region_disconnected`, `(0, \hat A, \hat b) \in \mathcal H` proposition, `ex:nonconvex_region_x`) | [`WeakCE.lean`](Papers/arxiv_2405_15431/WeakCE.lean) | `exists_wcepDualFeasible_iff_wcepFeasible`, `wcep_sInf_eq_wcepDual_sInf`, openness of `(0, 1]` in `[0, 1]`, non-convexity and disconnectedness on the `ℓ₁`-ball LP, counterexamples and repaired convexity theorem for `(0, AHat, bHat) ∈ H`, and non-convex `x`- and `(x, y)`-projection examples (`nonconvexX_xProj_not_convex`, `nonconvexX_xyProj_not_convex`) |
| Section 3.2 (`sec:results_strongCE`, openness example, `thm:SCEP`, `ex:feasible_region_non-convex_strongCE`) & Section 3.4 (`sec:tests`, Strong CE tests) | [`StrongCE.lean`](Papers/arxiv_2405_15431/StrongCE.lean) | `isStrongCE_box_set_eq`, `isOpen_strongCE_box_set`, `scepDualFeasible_imp_isStrongCE`, `forall_isIneqPrimalOptimal_mem_poly_iff_exists_scepDualFeasible`, `scep_sInf_eq_scepDual_sInf`, `l1_strongCE_set_eq_interior_union`, `l1Shifted_strongCE_set_eq_interior_union`, `not_convex_l1_strongCE_set`, `not_isConnected_l1_strongCE_set`, strong CE feasibility tests, and Section 3.2 counterexamples |
| Section 3.3 (`ex:RCEP_non-convex_cAb`, `thm:closedness_relativeCE`, existence corollary, `thm:RCEP_convex`, `x`-projection corollary, necessity examples) & Appendix | [`RelativeCE.lean`](Papers/arxiv_2405_15431/RelativeCE.lean) | `example_rcep_paramProj_eq`, `example_rcepFeasible_paramProj_not_convex`, `isCompact_rcepFeasible`, `isCompact_rcepParamProjection`, `rcep_optimal_or_infeasible`, `convex_closedPerspectiveCone`, `exists_rcepFeasible_iff_exists_rcepTransformedFeasible`, `convex_rcepTransformedFeasible`, `convex_rcepXProjection`, and nonnegativity/columnwise necessity examples |
| Section 3.3 (fixed-column case & four convex/linear `RCEP` objective cases, `eq:xdelta_obj`), Section 3.4 (`sec:tests`, Relative & Weak CE tests), & Section 4.1.1 (`sec:reduced_diet_problem`, `eq:toy_dietproblem`, `tbl:CEs_prices_ToyDiet`) | [`TractableRCEP.lean`](Papers/arxiv_2405_15431/TractableRCEP.lean) | `convex_rcepFeasible_of_fixedCols`, `convexOn_realPerspective_closedCone`, epigraph reformulations for single-column and column-maximum objectives, weighted perspective convexity and `ℓ₁`/`ℓ∞` linear representability, transformed-parameter objective convexity, relative/weak CE feasibility tests, `reducedDiet_present_optimal`, `reducedDiet_price_weakCE_witness`, `reducedDiet_price_relativeCE_witness`, and `sInf_wcep_le_sInf_scep` |
