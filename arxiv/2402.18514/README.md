# A Primal-Dual Frank-Wolfe Algorithm for Linear Programming

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Matthew Hough and Stephen A. Vavasis**, *"A Primal-Dual Frank-Wolfe Algorithm for Linear Programming"*, `arXiv:2402.18514v1` (`arXiv:2402.18514`, 2024).

## Formalization Notes

Source: Matthew Hough and Stephen A. Vavasis, *"A Primal-Dual Frank-Wolfe Algorithm for Linear Programming"*, `arXiv:2402.18514v1` (`arXiv:2402.18514`, submitted February 28, 2024), `fwlp.tex`.

### 1. Omitted Dual Dimension Factor $m$ in Theorem 2 (`fwlp.tex` lines 697–698)

- **Source location**: Section 3.3, Theorem 2 (`fwlp.tex` lines 691–707, equations (45) and (46)), compared with its proof (`fwlp.tex` lines 750–782).
- **Note**: In the compiled statement of Theorem 2 (`arXiv:2402.18514v1`), equations (45) and (46) are printed as
  $$\|b - A x_k\|_1 \le \frac{2 U_k}{\eta} + \frac{\xi^2}{\eta \sqrt{k}} + \frac{\eta}{\sqrt{k - 1}}, \qquad \max\bigl(0, \max_j \{e_j^\top (A^\top y_k - c)\}\bigr) \le \frac{2 U_k}{\xi} + \frac{\xi}{\sqrt{k}} + \frac{\eta^2}{\xi \sqrt{k - 1}}.$$
  In the proof of Theorem 2 (equation (53), line 752, and the final combined inequality on line 779), evaluating the dual subproblem at $s = \eta \cdot \mathrm{sgn}(b - A x_k) \in [-\eta, \eta]^m$ produces $\|s\|_2^2 \le m \eta^2$ and hence
  $$\frac{\xi}{2} \cdot l + \frac{\eta}{2} \|b - A x_k\|_1 \le U_k + \frac{\xi^2}{2\sqrt{k}} + \frac{m \eta^2}{2\sqrt{k - 1}}.$$
  Dividing this inequality by $\eta / 2$ and $\xi / 2$ yields a factor of $m$ in the final term of each bound:
  $$\|b - A x_k\|_1 \le \frac{2 U_k}{\eta} + \frac{\xi^2}{\eta \sqrt{k}} + \frac{m \eta}{\sqrt{k - 1}}, \qquad \max\bigl(0, \max_j \{e_j^\top (A^\top y_k - c)\}\bigr) \le \frac{2 U_k}{\xi} + \frac{\xi}{\sqrt{k}} + \frac{m \eta^2}{\xi \sqrt{k - 1}}.$$
  For $m > 1$, omitting the factor $m$ makes both displayed bounds strictly fail on standard-form linear programs satisfying all standing and local assumptions of the paper (existence of an optimal primal-dual pair $(x^*, y^*)$, $\xi, \eta > 0$, $\xi \ge 2\|x^*\|_1$, $\eta \ge 2\|y^*\|_\infty$, $x_1 \ge 0$, $y_1 \in \Gamma$, and $k \ge 2$). For fixed problem dimension $m$, the $O(1/\sqrt{k})$ convergence rate and $O(1/\epsilon^2)$ iteration complexity in Theorem 3 are unaffected.
- **Lean counterexamples**:
  - `Papers.arxiv_2402_18514.op2_unscaled_counterexample` (`Papers/arxiv_2402_18514/Convergence.lean`): a $2 \times 1$ standard-form LP ($A = [10, 10]^\top$, $b = (1, 1)$, $c = (10)$, unique primal optimum $x^* = (1/10)$, dual optimum $y^* = (1/2, 1/2)$, $\xi = 1/5 = 2\|x^*\|_1$, $\eta = 1 = 2\|y^*\|_\infty$, $x_1 = 0 \in \Delta$, $y_1 = 0 \in \Gamma$) where at $k = 2$, $\|b - A x_2\|_1 = 2$ while the unscaled right-hand side of (45) equals $3 - \frac{49}{25\sqrt{2}} < 2$.
  - `Papers.arxiv_2402_18514.op3_unscaled_counterexample` (`Papers/arxiv_2402_18514/Convergence.lean`): a $6 \times 1$ standard-form LP ($A = [-10, \dots, -10]^\top$, $b = (-1, \dots, -1)$, $c = (-30)$, unique primal optimum $x^* = (1/10)$, dual optimum $y^* = (1/2, \dots, 1/2)$ achieving the minimum possible $\|y^*\|_\infty = 1/2$ among all dual optima, $\xi = 1/5 = 2\|x^*\|_1$, $\eta = 1 = 2\|y^*\|_\infty$, $x_1 = (27/100) \ge 0$, $y_1 = y^* \in \Gamma$) where at $k = 2$, the dual infeasibility equals $9/2$ while the unscaled right-hand side of (46) equals $\frac{127}{20} - \frac{147}{40\sqrt{2}} < \frac{9}{2}$.
- **Sharp repaired Lean theorems**:
  - `Papers.arxiv_2402_18514.fwlpp_l1Infeasibility_le`, `Papers.arxiv_2402_18514.fwlpp_dualInfeasibility_le`, and `Papers.arxiv_2402_18514.fwlpp_optdist_bounds` (`Papers/arxiv_2402_18514/Convergence.lean`), together with the $m = 1$ specialization `Papers.arxiv_2402_18514.fwlpp_optdist_bounds_dim_one`.

### 2. Isolated Third-Term Inequality in Proof of Lemma 1 (`fwlp.tex` lines 395–397)

- **Source location**: Section 3.2, proof of Lemma 1 (`fwlp.tex` lines 395–397 of `arXiv:2402.18514v1`).
- **Proof discrepancy (statement holds as printed)**: When bounding the third term $\epsilon_{k+1}''' = \bigl(\frac{\sqrt{k+1}}{2k} - \frac{1}{2\sqrt{k-1}}\bigr)\|s_{k+1}\|^2$ in isolation, the proof invokes $(k - \frac{1}{3k})^2 \le k^2 - 1$ to claim $\frac{\sqrt{k+1}}{2k} - \frac{1}{2\sqrt{k-1}} \ge -\frac{1}{6 k^2 \sqrt{k-1}}$, whereas $(k - \frac{1}{3k})^2 = k^2 - \frac{2}{3} + \frac{1}{9k^2} > k^2 - 1$ and $\frac{\sqrt{k+1}}{2k} - \frac{1}{2\sqrt{k-1}} < -\frac{1}{6 k^2 \sqrt{k-1}}$ for all $k \ge 2$ (asymptotically $-\frac{1}{4 k^{5/2}} + O(k^{-7/2})$). However, combining the variational optimality inequality of $s_k = \mathrm{proj}_\Gamma(\sqrt{k-1}(b - A x_k))$ directly with the remaining quadratic terms shows that the full perturbation $\epsilon_{k+1}$ is nonnegative ($\epsilon_{k+1} \ge 0$) for every $k \ge 2$, so the stated inequality of Lemma 1 (equation (32)) holds unconditionally as printed.
- **Lean counterexample (for the isolated proof step)**:
  - `Papers.arxiv_2402_18514.lemma1_eps_third_term_counterexample` (`Papers/arxiv_2402_18514/Convergence.lean`): on the standing-assumption-compliant $2 \times 1$ standard-form LP at $k = 2$, $(2 - \frac{1}{6})^2 = \frac{121}{36} > 3 = 2^2 - 1$ and $\epsilon_3''' = \frac{\sqrt{3}}{2} - 1 < -\frac{1}{12} = -\frac{m \eta^2}{6 k^2 \sqrt{k - 1}}$, while $\epsilon_3 \ge 0$ holds.
- **Proved Lean theorems**:
  - `Papers.arxiv_2402_18514.fwlppEps_nonneg` and `Papers.arxiv_2402_18514.fwlppEps_ge_neg_div` (`Papers/arxiv_2402_18514/PotentialDecrease.lean`).

## Source & Attribution

- **Title**: *A Primal-Dual Frank-Wolfe Algorithm for Linear Programming*
- **Author(s)**: Matthew Hough, Stephen A. Vavasis
- **Copyright**: Copyright © 2024 Matthew Hough, Stephen A. Vavasis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.18514 (`arXiv:2402.18514v1` / `arXiv:2402.18514`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, algorithms, lemmas, theorems, and quantitative derivations in Sections 1–5 of `arXiv:2402.18514v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no additional axioms:

- **Carriers**: Primal variables lie in `EuclideanSpace ℝ (Fin n)`, dual variables in `EuclideanSpace ℝ (Fin m)`, and constraint matrices in `Matrix (Fin m) (Fin n) ℝ` equipped with the Euclidean $\ell_2 \to \ell_2$ operator norm (`Matrix.Norms.L2Operator`). Standard-form primal and dual feasibility, optimality, and strong linear programming duality reuse `PaperLib.Optimization.LinearProgramming`, and metric projections onto nonempty complete convex sets reuse `GameTheory.hilbertProjection`.
- **Algorithms**: Both the unperturbed primal-dual Frank-Wolfe method **FWLP** (Algorithm 1) and the quadratically regularized primal-dual method **FWLP-P** (Algorithm 2), together with the sorting-and-thresholding KKT solver (Algorithm 3) for the unit simplex-corner projection subproblem, are formalized with complete closed-form and variational equivalence proofs.
- **Qualitative prose**: Heuristic data-structure runtime remarks in Section 5 and open research questions in Section 6 contain no additional formal theorem statements beyond the incremental matrix-vector identities, safe screening inequalities, and KKT correctness theorems formalized in `SimplexQP.lean`.
- **Statement discrepancy note**: In Theorem 2 (`fwlp.tex` lines 697–698), the displayed bounds (45) and (46) omit the dual dimension factor $m$ derived in the final display of the paper's proof (line 779). Both the sharp $m$-dependent bounds (`fwlpp_optdist_bounds`), the $m = 1$ specialization (`fwlpp_optdist_bounds_dim_one`), and explicit counterexamples to the unscaled formulas for $m > 1$ (`op2_unscaled_counterexample`, `op3_unscaled_counterexample`) are proved in `Convergence.lean`; see `## Formalization Notes` for details.

## Section-to-Module Mapping

| Paper Section (`fwlp.tex`) | Module | Formalized Content |
|:--- |:--- |:--- |
| Sections 1 & 2 (equations (1)–(18), Algorithms 1 & 2) | `Papers/arxiv_2402_18514/Defs.lean` | Truncated simplex $\Delta$ (`primalSimplex`), dual box $\Gamma$ (`dualBox`), modified saddle Lagrangian $\mathcal{L}(x,y)$ (`saddleLagrangian`) and saddle-point optimality, closed-form FWLP oracles (`fwlpPrimalAtom`, `fwlpDualAtom`, `fwlpStep`, `fwlpInitFrom`, `fwlpState`), Hilbert metric projections (`projPrimalSimplex`, `projDualBox`) and coordinatewise clipping (`projDualBox_apply`), regularized subproblem projection equivalences (`isMinOn_fwlppPrimalSubObj_iff_eq_projPrimalSimplex`, `isMaxOn_fwlppDualSubObj_iff_eq_projDualBox`), FWLP-P iterate sequences (`fwlppX`, `fwlppY`, `fwlppR`, `fwlppS`), and potential quantities (`fwlppDelta`, `fwlppEps`, `fwlppPotential`, `fwlppConstD`, `fwlppConstDBar`, `fwlppConstF`). |
| Section 3.1 & 3.2 (equations (19)–(36), Lemmas 1 & 2, Theorem 1) | `Papers/arxiv_2402_18514/PotentialDecrease.lean` | Exact potential recursion $\delta_{k+1} + \epsilon_{k+1} + U_{k+1} = \frac{k}{k+1} U_k$ (`fwlppPotential_recursion`), nonnegativity $\epsilon_{k+1} \ge 0$ (`fwlppEps_nonneg`) and Lemma 1 (`fwlppEps_ge_neg_div`), $1$-Lipschitz projection perturbation bound $\delta_{k+1} \ge -D / k^{3/2}$ (`fwlppDelta_ge_neg_constD_div`, Lemma 2), one-step potential inequality (`fwlppPotential_succ_le`), and Theorem 1 (`fwlppPotential_le_div_sqrt`, `fwlppPotential_succ_le_div_sqrt`). |
| Section 3.3 (Lemmas 3 & 4) & Section 4 (equation (55)) | `Papers/arxiv_2402_18514/InfeasibilityBounds.lean` | Shifted primal and dual LP strong duality and objective-improvement bounds (`primal_obj_ge_sub_linfNorm_mul_l1Norm`, Lemma 3; `dual_obj_le_add_l1Norm_mul_dualInfeasibility`, Lemma 4), general saddle-point primal-dual gap (`primalDualGap`), unboundedness on $\mathbb{R}^n_+ \times \mathbb{R}^m$ (`not_bddAbove_unregularized_saddleLagrangian`), compact FWLP-P saddle gap $\mathcal{M}_k$ (`fwlppSaddleGap`, `fwlppSaddleGap_eq`), and $O(1/\sqrt{k})$ perturbation bounds between $\mathcal{M}_k$ and $U_k$ (`abs_fwlppSaddleGap_sub_potential_le`, `abs_fwlppSaddleGap_sub_potential_le_explicit`). |
| Section 3.3 (Theorems 2 & 3) | `Papers/arxiv_2402_18514/Convergence.lean` | Potential-to-optimality bounds (`fwlpp_optdist_bounds`, `fwlpp_optdist_bounds_dim_one`, Theorem 2), standing-assumption-compliant counterexamples to the omitted-$m$ displays (`op2_unscaled_counterexample`, `op3_unscaled_counterexample`), explicit $O(1/\sqrt{k})$ convergence rates (`fwlpp_convergence_rate`), $O(1/\epsilon^2)$ iteration complexity (`fwlpp_epsilon_optimal_complexity`, `fwlpp_epsilon_optimal_complexity_init`, Theorem 3), asymptotic convergence (`tendsto_fwlpp_infeasibility_and_gap_zero`), end-to-end Algorithm 3 step integration (`fwlpp_algRk1_step_convergence`), and a $2 \times 3$ non-degenerate LP witness (`exists_nondegenerate_fwlpp_witness`). |
| Section 5 (Lemma 5, Algorithm 3, Theorem 4) | `Papers/arxiv_2402_18514/SimplexQP.lean` | Single-column incremental `A x_{k+1}` updates (`fwlp_toEuclideanLin_succ_eq`) and safe dual-constraint screening (`fwlp_dualSlack_screening_lt`), unit simplex-corner QP and KKT system (`unitSimplexQPObj`, `IsUnitSimplexKKT`, `IsUnitSimplexKKT.eq_projPrimalSimplex`), KKT sign cases (Lemma 5: `IsUnitSimplexKKT.exists_gt_of_sum_eq_one`, `pos_and_eq_zero_of_gt`, `eq_zero_and_pos_of_lt`, `eq_zero_of_eq`), descending-sort cumulative-sum solver (`rk1BreakIndex`, `algRk1`), and finite-time KKT correctness (Theorem 4: `isUnitSimplexKKT_algRk1`, `fwlppR_succ_eq_smul_algRk1`). |
| Umbrella | `Papers/arxiv_2402_18514.lean` | Re-exports all modules under `namespace Papers.arxiv_2402_18514`. |
