# Mixed-Integer Linear Optimization for Semi-Supervised Optimal Classification Trees (`arXiv:2401.09848`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, optimization models,
reformulation results, and evaluation metric formulas in *Mixed-Integer Linear Optimization for
Semi-Supervised Optimal Classification Trees* (`arXiv:2401.09848`).

## Formalization Notes

Source: Jan Pablo Burgard, Maria Eduarda Pinheiro, and Martin Schmidt, *Mixed-Integer Linear
Optimization for Semi-Supervised Optimal Classification Trees*, `arXiv:2401.09848`
(`semisupervisedtree-preprint.tex`).

Three minor statement discrepancies were identified in the compiled LaTeX source. Each is
accompanied by a compiling Lean counterexample on genuine Euclidean carriers satisfying all
standing assumptions of the preprint, together with the sharp amended theorem.

---

### 1. Proposition 1 (`MILP-model.tex`, `boundhiperprop`, lines 89–156)

#### Compiled statement

Proposition 1 states that for any dataset $[x^1, \dots, x^N]$ ($x^i \in \mathbb{R}^p$) and $s > 0$,
every optimal solution $(\omega, \gamma, y^R, y^L, \xi)$ to Problem `(P1)` satisfies:
1. $|(\omega^b)^\top x^i - \gamma_b| \le \eta s \sqrt{p}$ for all $i \in [1, N]$,
   $b \in \mathcal{T}_B$, where $\eta := \max_{i, k \in [1, N]} \|x^i - x^k\|$;
2. $(y_b^R)_i \le \eta s \sqrt{p} + 1$ and $(y_b^L)_i \le \eta s \sqrt{p} + 1$ for all
   $i \in [1, n]$, $b \in \mathcal{T}_B$;
3. $0 \le \mathrm{LE}(x^i, t) \le B(s) := D(\eta s \sqrt{p} + 1)$ for all $i \in [1, n]$,
   $t \in \mathcal{T}_L$.

#### Note

The proof invokes the separating-hyperplane distance bound of Blanco, Japón, and Puerto (2022) for
a hyperplane separating the dataset into two nonempty subsets, and implicitly evaluates the exact
branch errors $y_b^R = [-(\omega^b)^\top x^i + \gamma_b + 1]^+$ and
$y_b^L = [(\omega^b)^\top x^i - \gamma_b + 1]^+$. In Problem `(P1)` as formulated, however:
- The intercept $\gamma_b$ is unconstrained, so a non-separating hyperplane (for instance,
  $\omega^b = 0$ and arbitrarily large $\gamma_b > 1$, routing all points to the left branch) can
  still achieve global optimality (objective $0$) while violating
  $|(\omega^b)^\top x^i - \gamma_b| \le \eta s \sqrt{p}$.
- The epigraph variables $(y_b^R)_i, (y_b^L)_i$ only appear under $\min_{t \in \mathcal{T}_L^{c_i}}$,
  so any branch variable not active on a point's minimizing leaf path can be increased arbitrarily
  without changing feasibility or the optimal objective value.

#### Counterexamples and repair

- **Counterexample 1 (unbounded intercept)**:
  `Papers.arxiv_2401_09848.counterexample_prop1_unbounded_intercept`
  (`Papers/arxiv_2401_09848/Witnesses.lean`) constructs a depth-$1$, $1$-dimensional instance with
  $x^1 = 0$ (labeled $\mathcal{A}$), $x^2 = 1$ (unlabeled), $s = 1$, $C = 1$, $\lambda = 1$
  ($\eta = 1$, $\eta s \sqrt{p} = 1$), where $(\omega^1, \gamma_1) = (0, 10)$, $y_1^R = 11$,
  $y_1^L = 0$, $\xi = 0$ is globally optimal for `(P1)` (objective $0$), yet
  $|(\omega^1)^\top x^1 - \gamma_1| = 10 > 1$ and $(y_1^R)_1 = 11 > 2$.
- **Counterexample 2 (inactive branch variable)**:
  `Papers.arxiv_2401_09848.counterexample_prop1_slack_y` (`Papers/arxiv_2401_09848/Witnesses.lean`)
  uses a genuinely separating hyperplane $(\omega^1, \gamma_1) = (1, 0)$ on $x^1 = -1$ (labeled
  $\mathcal{A}$) and $x^2 = 1$ (unlabeled) ($\eta = 2$, $s = 1$, $\eta s \sqrt{p} + 1 = 3$),
  where setting $(y_1^R)_1 = 100$ remains globally optimal for `(P1)` (objective $0$) while violating
  $(y_1^R)_1 \le 3$ and $\mathrm{LE}(x^1, 3) = 100 > B(s) = 3$.
- **Formalized statement**: `Papers.arxiv_2401_09848.prop1_repaired_separating_bounds`
  (`Papers/arxiv_2401_09848/MILPModel.lean`) proves all three bounds under the separating condition
  that for each branch node $b \in \mathcal{T}_B$ there exist $i_-, i_+ \in [1, N]$ with
  $(\omega^b)^\top x^{i_-} - \gamma_b \le 0 \le (\omega^b)^\top x^{i_+} - \gamma_b$ (for exact
  branch and leaf errors).

---

### 2. Proposition 2 (`MILP-model.tex`, `prop:BIGM`, lines 270–298)

#### Compiled statement

Proposition 2 states that for $\eta := \max_{i, k \in [1, N]} \|x^i - x^k\|$, any feasible point for
Problem `(P2)` satisfies the upper and lower big-$M$ branching constraints (`BIGM1` and `BIGM2`)
for $M = \eta s \sqrt{p} + 1$.

#### Note

The proof cites Proposition 1 to bound $|(\omega^b)^\top x^i - \gamma_b| \le \eta s \sqrt{p}$.
Because feasibility (and even global optimality) of `(P2)` at a larger constant $M' > \eta s \sqrt{p} + 1$
does not constrain $\gamma_b$ to keep the hyperplane within the data convex hull, arbitrary
feasible or optimal points of `(P2)` at $M'$ need not satisfy the big-$M$ constraints (`BIGM1`–`BIGM2`)
at $M = \eta s \sqrt{p} + 1$.

#### Counterexample and Formalization

- **Counterexample**: `Papers.arxiv_2401_09848.counterexample_theo2_arbitrary_feasible`
  (`Papers/arxiv_2401_09848/Witnesses.lean`) exhibits a **globally optimal** solution of `(P2)`
  (objective $0$) at $M' = 10$ and exact bound $B = B(1) = 2$ on $x^1 = 0$ (labeled $\mathcal{A}$),
  $x^2 = 1$ (unlabeled) with $s = 1$, $C = 1$, $\lambda = 1$, $\eta = 1$, $M = 2$, taking
  $\omega^1 = 0$, $\gamma_1 = 5$, $y_1^R = 6$, $y_1^L = 0$, $\alpha = 1$, $\beta = 0$,
  $z_1^1 = 0$, $\delta_1^2 = 1$, $\xi = 0$. This solution violates the lower big-$M$ constraint
  (`BIGM2`) at $M = 2$ since $-(1 - 0)\cdot 2 + 1 = -1 \not\le -5 = (\omega^1)^\top x^2 - \gamma_1$.
- **Amended theorems**: `Papers.arxiv_2401_09848.theo2_bigM_repaired_sufficient`,
  `Papers.arxiv_2401_09848.theo2_bigM_repaired_separating`, and
  `Papers.arxiv_2401_09848.theo2_bigM_repaired_separating_all` (`Papers/arxiv_2401_09848/MILPModel.lean`)
  prove that any feasible point of `(P2)` (at any $M'$) satisfying the margin bound
  $|(\omega^b)^\top x^i - \gamma_b| \le \eta s \sqrt{p}$ — in particular any feasible point whose
  branch hyperplanes separate the data — satisfies both big-$M$ constraints (`BIGM1` and `BIGM2`) at
  $M = \eta s \sqrt{p} + 1$.

---

### 3. Coordinate Rescaling Formula (`numerical-results.tex`, Section 4.1, lines 43–47)

#### Compiled statement

Section 4.1 writes the affine coordinate rescaling to $[\underline{v}, \bar{v}] = [-10^2, 10^2]$ as
$\tilde{x}_j^i = (\bar{v} - \underline{v}) \frac{\bar{x}_j^i - \tilde{l}_j}{\tilde{u}_j - \tilde{l}_j} + \bar{v}$.

#### Note

Adding $+\bar{v}$ rather than $+\underline{v}$ shifts the image from $[\underline{v}, \bar{v}] =
[-100, 100]$ to $[\bar{v}, 2\bar{v} - \underline{v}] = [100, 300]$ (verified in
`Papers.arxiv_2401_09848.rescaleCoord_printed_endpoint_exceeds`). With the intended offset
$+\underline{v}$, `Papers.arxiv_2401_09848.rescaleCoord_mem_Icc` and
`Papers.arxiv_2401_09848.centerCoord_rescale_mem_Icc` prove that $[\tilde{l}_j, \tilde{u}_j]$ maps into
$[\underline{v}, \bar{v}]$.

## Source & Attribution

- **Title**: Mixed-Integer Linear Optimization for Semi-Supervised Optimal Classification Trees
- **Authors**: Jan Pablo Burgard, Maria Eduarda Pinheiro, Martin Schmidt
- **Copyright**: Copyright © 2024 Jan Pablo Burgard, Maria Eduarda Pinheiro, Martin Schmidt
  (retained by the authors under the source license below).
- **Source**: [https://arxiv.org/abs/2401.09848](https://arxiv.org/abs/2401.09848) (`arXiv:2401.09848v3`,
  compiled LaTeX preprint `semisupervisedtree-preprint.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 without warranties
  (see Section 5 of the CC BY 4.0 legal code).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (all `.lean` modules under
  `Papers/arxiv-2401.09848/` and `Papers/arxiv-2401.09848.lean`, together with `README.md` and
  `## Formalization Notes`) is an AI-generated adaptation translating the mathematical definitions, statements,
  and proofs from the source preprint into Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every declaration in `Papers.arxiv_2401_09848` and its reusable supporting modules
  (`PaperLib.Optimization.BigM.Sos1McCormick`,
  `PaperLib.Statistics.Classification.ConfusionMetrics`) is proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem`s, and zero
  open-conjecture hypotheses.
- **Mathematical scope**: Covers all mathematical content in Sections 2–4 and Appendix A:
  complete binary tree indexing, branch and leaf errors, unique margin-band leaf routing, Problem
  `(P1)`, Lemma 1 (SOS1–McCormick `min min` reformulation), Proposition 1 (repaired
  separating-hyperplane margin/error bounds plus compiling counterexamples to the unguarded
  statement), MILP model `(P2)` / $\mathrm{S}^2\mathrm{OCT}$, Proposition 2 (repaired big-$M$ validity
  plus compiling counterexample), runtime ECDF profiles, confusion-matrix metrics ($\mathrm{AC},
  \mathrm{MCC}, \mathrm{PR}, \mathrm{RE}$), big-$M$ and depth rules, and coordinate
  centering/rescaling.
- **Unformalized computational experiments**: Empirical Julia/JuMP/Gurobi solver benchmarks,
  runtimes, and boxplots on the 97 PMLB datasets (Section 4.4 and Appendices A–B) are computational
  experiments outside the scope of formal proof.
- **Statement discrepancies**: Three verified statement discrepancies (Proposition 1, Proposition 2,
  and the Section 4.1 rescaling formula) are documented with compiling counterexamples and repaired
  theorems in `## Formalization Notes`.

## Section-to-Module Mapping

Umbrella module: [`Papers/arxiv-2401.09848.lean`](Papers/arxiv_2401_09848/)
(`Papers.arxiv_2401_09848`, namespace `Papers.arxiv_2401_09848`).

| Module | Source section | Key declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2401_09848/Defs.lean) | Section 2 (`preliminary-concepts.tex`, `sec:chapter-1`) | `ClassLabel` |
| [`Preliminaries.lean`](Papers/arxiv_2401_09848/Preliminaries.lean) | Section 2 (`preliminary-concepts.tex`, `sec:chapter-1`) | `branchNodes1`, `leafNodes1`, `classLeafNodes`, `leftAncestors`, `rightAncestors`, `leftAncestors_depth2`, `rightAncestors_depth2`, `margin`, `branchErrorR`, `branchErrorL`, `leafError`, `leafError_eq_zero_iff`, `isCorrectlyClassified_iff_min_leafError_eq_zero`, `existsUnique_satisfiesLeafPath`, `isClassifiedAsA_iff_not_classifiedAsB`, `leafIndicator`, `IsP1Feasible`, `p1Objective`, `IsP1Optimal`, `IsP1Feasible.tight_branchError` |
| [`MILPModel.lean`](Papers/arxiv_2401_09848/MILPModel.lean) | Section 3 (`MILP-model.tex`, `sec:chapter-2`) | `lemma2_min_min_mccormick`, `lemma2_min_min_mccormick_eq_mul` (Lemma 1, `lemma2`), `dataDiameter`, `leafErrorBound`, `bigMValue`, `prop1_repaired_separating_bounds` (Proposition 1, `boundhiperprop`), `IsP2Feasible`, `p2Objective`, `IsP2Optimal`, `IsP2Feasible.beta_eq_alpha_mul_leafError`, `IsP2Feasible.z_iff_margin`, `IsP2Feasible.delta_eq_leafIndicator`, `IsP2Feasible.toP1Feasible`, `IsP1Feasible.exists_p2Feasible_eq_obj`, `IsP2Optimal.p1Objective_le_of_bounded`, `IsP2Optimal.toP1Optimal_of_exists_p1Optimal_bounded`, `IsP2Optimal.toP1Optimal_of_exists_p1Optimal_separating`, `IsP1Optimal.exists_p2Optimal_of_bounded`, `IsP1Optimal.exists_p2Optimal_of_separating`, `IsP1Optimal.exists_tight_p2Optimal_of_separating` (Problem `(P2)`, `eq:MIO`), `theo2_bigM_repaired_sufficient`, `theo2_bigM_repaired_separating`, `theo2_bigM_repaired_separating_all` (Proposition 2, `prop:BIGM`) |
| [`Witnesses.lean`](Papers/arxiv_2401_09848/Witnesses.lean) | Section 3 (`MILP-model.tex`, `sec:chapter-2`) | `pt1`, `pt2`, `counterexample_prop1_unbounded_intercept`, `counterexample_prop1_slack_y`, `counterexample_theo2_arbitrary_feasible`, `p1_p2_joint_nontrivial_witness`, `p1_p2_joint_witness_bridges` |
| [`Evaluation.lean`](Papers/arxiv_2401_09848/Evaluation.lean) | Section 4 & Appendix A (`numerical-results.tex`, `further-numerical-results.tex`) | `performanceProfile`, `performanceProfile_mem_Icc`, `performanceProfile_mono`, `predictLabel`, `predictLabel_eq_iff_isCorrectlyClassified`, `truePosCount`, `trueNegCount`, `falsePosCount`, `falseNegCount`, `sum_confusion_counts`, `evalAccuracy`, `evalPrecision`, `evalRecall`, `evalMCC`, `eval_metrics_mem_Icc`, `metricDiff`, `classification_metrics_ranges`, `tree_confusion_evaluation_witness`, `chosenBoxBound`, `five_hundred_le_bigMValue`, `chosenTreeDepth`, `one_le_chosenTreeDepth`, `coordMin`, `coordMax`, `coordMidpoint`, `centerCoord`, `centerCoord_mem_Icc`, `rescaleCoord`, `rescaleCoord_mem_Icc`, `centerCoord_rescale_mem_Icc`, `rescaleCoord_printed_endpoint_exceeds` |

Supporting reusable library modules:
- `PaperLib.Optimization.BigM.Sos1McCormick`: general SOS1 selector and McCormick linearization
  for finite nested minimization problems (`Optimization.IsSos1`, `Optimization.IsMcCormickBound`,
  `Optimization.isMinMinSolution_iff_exists_isMcCormickMinSolution`,
  `Optimization.isMinMinSolution_iff_exists_isMcCormickMinSolution_eq_mul`).
- `PaperLib.Statistics.Classification.ConfusionMetrics`: binary confusion-matrix metrics
  (`Statistics.binaryAccuracy`, `Statistics.binaryPrecision`, `Statistics.binaryRecall`,
  `Statistics.matthewsCorrCoeff`) and their range/symmetry theorems.
