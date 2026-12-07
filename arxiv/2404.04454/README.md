# Implicit Bias of AdamW: $\ell_\infty$ Norm Constrained Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2404.04454v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

## Formalization Notes

The notes below record minor boundary and hypothesis clarifications identified while formalizing the compiled LaTeX source of `arXiv:2404.04454v1` under standard Lean axioms, together with the corresponding Lean counterexamples and amended statements.

### 1. Subdifferential of a Norm at the Origin

- **Source location**: `arXiv:2404.04454v1`, Section 2 (`sections/notations.tex`, lines 5–7, Lemma 2.1 / `\label{lem:norm_subgradient}`).
- **Note**: Lemma 2.1 states that for any norm $\|\cdot\|$ and $\mathbf{x} \in \mathbb{R}^d$,
  $$\partial \|\mathbf{x}\| = \{\mathbf{\Delta} \in \mathbb{R}^d \mid \|\mathbf{\Delta}\|_* = 1,\ \langle \mathbf{\Delta}, \mathbf{x} \rangle = \|\mathbf{x}\|\}.$$
  At $\mathbf{x} = \mathbf{0}$, the convex subgradient condition $\|\mathbf{z}\| \ge \|\mathbf{0}\| + \langle \mathbf{\Delta}, \mathbf{z} \rangle$ holds for every dual vector in the closed unit dual ball $\|\mathbf{\Delta}\|_* \le 1$, including $\mathbf{\Delta} = \mathbf{0}$ (which has $\|\mathbf{0}\|_* = 0 \ne 1$). In particular, Lemma 2.2 (`\label{lem:subgradient_of_dual_norm_is_steepest_descent_direction}`, `sections/notations.tex`, lines 17–19) relies on $\partial \|\mathbf{0}\|_* = \{\mathbf{\Delta} \mid \|\mathbf{\Delta}\| \le 1\}$ when $\nabla L(\mathbf{x}) = \mathbf{0}$.
- **Lean counterexample & amended statements**:
  - Counterexamples at the origin: `Papers.arxiv_2404_04454.norm_subgradient_zero_counterexample` and `Papers.arxiv_2404_04454.norm_subgradient_real_counterexample` (`Preliminaries.lean`).
  - Repaired general characterization valid for all $x$: `Papers.arxiv_2404_04454.mem_normSubdifferential_iff` (`‖xStar‖ ≤ 1 ∧ xStar x = ‖x‖`), specializing away from the origin (`x ≠ 0`) to `‖xStar‖ = 1 ∧ xStar x = ‖x‖` in `Papers.arxiv_2404_04454.mem_normSubdifferential_iff_norm_eq_one_of_ne_zero` (`Preliminaries.lean`).

### 2. Nonnegativity Hypothesis in the Step-Size Recurrence Lemma

- **Source location**: `arXiv:2404.04454v1`, Appendix A.2 (`sections/normalized_sd_wd.tex`, lines 57–68, Lemma A.1 / `\label{lem:lr_convergence}`).
- **Note**: Lemma A.1 assumes $\eta_t \ge 0$, $\lim_{t \to \infty} \eta_t = 0$, $\sum_{t=1}^\infty \eta_t = \infty$, $C > 0$, $a_0 \ge 0$, and $a_t \le (1 - \eta_t) a_{t-1} + C \eta_t^2$ for $t \ge 1$, and concludes $\lim_{t \to \infty} a_t = 0$. Two points arise in its statement and application:
  1. Without assuming $a_t \ge 0$ for all $t$, the inequality $(1 - \eta_t) a_{t-1} \le e^{-\eta_t} a_{t-1}$ on line 64 reverses direction whenever $a_{t-1} < 0$, and $a_t$ can stay strictly negative (for instance $a_0 = 0$ and $a_t = -1$ for all $t \ge 1$ with $\eta_t = \frac{1}{t+1}$ and $C = 1$).
  2. When Lemma A.1 is applied to $L(\mathbf{x}_t) - L(\mathbf{x}^*)$ in the proof of Theorem 3.4 (`\label{thm:any_rate_convergence}`, `sections/warm_up.tex`, lines 45–47; `sections/normalized_sd_wd.tex`, lines 53–55) from an initialization with $\|\mathbf{x}_0\| > \frac{1}{\lambda}$, $L(\mathbf{x}_t) - L(\mathbf{x}^*)$ need not be nonnegative while $\mathbf{x}_t$ lies outside the feasible ball $\|\mathbf{x}\| \le \frac{1}{\lambda}$.
- **Lean counterexample & amended statements**:
  - Counterexample to Lemma A.1 without `∀ t, 0 ≤ a t`: `Papers.arxiv_2404_04454.lr_convergence_neg_counterexample` (`NsdWdConvex.lean`).
  - Repaired recurrence lemma with `∀ t, 0 ≤ a t`: `Papers.arxiv_2404_04454.tendsto_zero_of_step_rec` (`NsdWdConvex.lean`).
  - Full proof of Theorem 3.4 without any extra hypothesis on $\mathbf{x}_0$: `Papers.arxiv_2404_04454.tendsto_nsdWd_of_convexOn` (`NsdWdConvex.lean`) applies `tendsto_zero_of_step_rec` to $\max(L(\mathbf{x}_t) - L(\mathbf{x}^*), 0)$ once $\lambda \eta_t < 1$ and establishes the matching lower bound via radial projection onto the closed $\lambda^{-1}$-ball.

### 3. Step-Size Contraction Range in the Constant-LR Iterate Bound

- **Source location**: `arXiv:2404.04454v1`, Section 4.1 (`sections/adamw.tex`, lines 39–45, Lemma 4.3 / `\label{lem:iterate_norm_bound}`) and Appendix B.4 (`sections/ANSDW.tex`, lines 145–186).
- **Note**: The display of Lemma 4.3 (`sections/adamw.tex`, lines 39–44) does not explicitly restrict $\lambda \eta \le 1$ (which is noted immediately afterward on line 45: *"for any $\lambda \eta \le 1$"*). In the proof (`sections/ANSDW.tex`, lines 152–154 and 179), nonnegativity of the weights $\eta_t = \eta (1 - \lambda \eta)^{T-t}$, the bound $\sum_{t=1}^T \eta_t = \frac{1 - (1 - \lambda \eta)^T}{\lambda} \le \frac{1}{\lambda}$, and $|(1 - \lambda \eta)^T x_{0,j}| = (1 - \lambda \eta)^T |x_{0,j}|$ require $0 \le \eta$ and $\lambda \eta \le 1$ (along with $1 - \lambda \eta - \beta_1 \ne 0$ and $v_{1,j} > 0$ when dividing by $|1 - \lambda \eta - \beta_1|$ and forming $\ln(v_{t,j} / v_{1,j})$). When $\lambda \eta > 1$, $(1 - \lambda \eta)$ is negative and at $T = 1$ the right-hand side can be negative while $\lambda |x_{1,j}| - 1 > 0$.
- **Lean counterexample & amended statements**:
  - Counterexample for $1 < \lambda \eta$: `Papers.arxiv_2404_04454.iterate_norm_bound_large_lr_counterexample` (`IterateBoundAndExamples.lean`).
  - Amended bounds with explicit `0 < lam`, `0 ≤ η`, `lam * η ≤ 1`, `1 - lam * η - β₁ ≠ 0`, and `0 < v 1 j` (plus the unconditional equal-momentum case $\beta_1 = \beta_2$): `Papers.arxiv_2404_04454.adamw_const_lr_iterate_norm_bound_eq_beta`, `Papers.arxiv_2404_04454.adamw_const_lr_iterate_norm_bound`, and `Papers.arxiv_2404_04454.adamw_const_lr_norm_bound` (`IterateBoundAndExamples.lean`).

## Source & Attribution

- **Title**: *Implicit Bias of AdamW: $\ell_\infty$ Norm Constrained Optimization*
- **Author(s)**: Shuo Xie, Zhiyuan Li
- **Copyright**: Copyright © 2024 Shuo Xie, Zhiyuan Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.04454 (`arXiv:2404.04454v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every mathematical definition, algorithm recurrence, lemma, theorem, synthetic construction, and counterexample in `arXiv:2404.04454v1` is formalized under standard Lean axioms inside `namespace Papers.arxiv_2404_04454`:

- **General normed-space analysis of normalized steepest descent with weight decay (`NSD-WD`)**: Sections 2–3 and Appendix A are formalized over arbitrary real normed spaces `E` (`[NormedAddCommGroup E] [NormedSpace ℝ E]`), reserving `[FiniteDimensional ℝ E]` strictly for compactness-based existence of steepest descent directions and constrained minimizers and for surjectivity of the canonical bidual embedding `NormedSpace.inclusionInDoubleDualLi ℝ E`.
- **Deterministic `AdamW` implicit bias on $\ell_\infty$ spaces**: Sections 1 and 4 and Appendix B are formalized on `PiLp ⊤ (fun _ : ι ↦ ℝ)` (`[Fintype ι]`), identifying the operator norm of `fderiv ℝ L x` with the $\ell_1$ norm of the coordinate gradient `coordGrad L x` and proving that any convergent `AdamW` trajectory with `0 ≤ β₁ ≤ β₂ < 1`, `0 < λ`, and a non-increasing nonnegative step-size schedule whose partial sums diverge converges to a KKT point (and, when `L` is convex, a constrained global minimizer) on `Metric.closedBall 0 λ⁻¹`.
- **Empirical neural-network plots**: The Penn Treebank two-layer Transformer training curves in Section 5.1 and Appendix C are empirical illustrations rather than mathematical theorems; the analytical synthetic quadratic model in Sections 3.1 and 5.2 is formalized in full in `IterateBoundAndExamples.lean`.

Statement boundary notes and minor hypothesis clarifications relative to `arXiv:2404.04454v1` are documented with compiling Lean counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:2404.04454v1`) | Key source labels | Lean module | Main Lean declarations |
|:--- |:--- |:--- |:--- |
| §1 Introduction (`sections/intro.tex`) | `alg:adamw`, `thm:main` | `AdamWDefs.lean`, `AdamWMain.lean` | `IsAdamWRecurrence`, `IsAdamWTraj`, `adamWTraj`, `IsAdamL2RegTraj`, `isNormBallKKT_of_tendsto_adamW`, `isNormBallKKT_of_tendsto_isAdamWTraj`, `isMinOn_of_tendsto_adamW_of_convexOn`, `isMinOn_of_tendsto_isAdamWTraj_of_convexOn` |
| §2 Preliminaries and Notations (`sections/notations.tex`) | `lem:norm_subgradient`, `eq:def_nsd_wd`, `lem:subgradient_of_dual_norm_is_steepest_descent_direction`, `eq:def_sd_wd` | `Preliminaries.lean` | `HasLipschitzGradWrt`, `smoothnessConst`, `subdifferential_coe_eq_singleton_of_convexOn`, `normSubdifferential`, `mem_normSubdifferential_iff`, `dualNormSubdifferential`, `setOf_isNormalizedSteepestUpdate_eq_dualNormSubdifferential`, `IsSteepestDescentDir`, `IsNsdWdSeq`, `IsSdWdSeq`, `IsUnnormalizedSteepestUpdate.exists_normalized` |
| §3.1 Convex `NSD-WD` & Appendix A.1–A.2 (`sections/warm_up.tex`, `sections/normalized_sd_wd.tex`) | `lem:convergence_to_ball`, `alg:frank_wolfe`, `lem:one_step_nsd`, `lem:lr_convergence`, `thm:any_rate_convergence`, `thm:1/t_convergence` | `NsdWdConvex.lean` | `norm_sub_inv_le_of_wd_bounded`, `IsFrankWolfeStep`, `IsFrankWolfeSeq`, `isNsdWdStep_iff_isFrankWolfeStep`, `isNsdWdSeq_iff_isFrankWolfeSeq`, `nsdWd_one_step_descent`, `tendsto_zero_of_step_rec`, `tendsto_nsdWd_of_convexOn`, `nsdWd_suboptimality_le_div` |
| §3.2 Non-convex `NSD-WD` & Appendix A.3 (`sections/warm_up.tex`, `sections/normalized_sd_wd.tex`) | `defi:KKT_points`, `thm:nsd_wd_main`, `lem:alternative_KKT`, `lem:nsd_wd_KKT` | `NsdWdKKT.lean` | `IsNormBallKKT`, `IsNormBallKKT.isMinOn_of_convexOn`, `isNormBallKKT_iff`, `nsdWd_weightedAvg_kkt_properties`, `isNormBallKKT_of_tendsto_isNsdWdSeq`, `isMinOn_of_tendsto_isNsdWdSeq_of_convexOn` |
| §4 & Appendix B.1–B.2 (`sections/adamw.tex`, `sections/ANSDW.tex`) | `lem:property_converged_point`, `lem:amortized_update_bound`, `eq:amortized_bound` | `AmortizedBound.lean`, `AdamWDefs.lean`, `AdamWMain.lean` | `adamRatio`, `IsAdamScalarSeq`, `abs_adamRatio_le_one_of_eq`, `abs_sum_mul_adamRatio_div_le`, `eps_stabilized_v_bound`, `isAdamScalarSeq_eps_stabilized`, `adamW_converged_point_properties` |
| §3.1, §4.1, §5.2 & Appendix B.3–B.4 (`sections/warm_up.tex`, `sections/adamw.tex`, `sections/ANSDW.tex`, `sections/experiments.tex`) | `eq:synthetic_example`, `lem:iterate_norm_bound`, `sec:counter_example`, `sec:iterate_norm_bound` | `IterateBoundAndExamples.lean` | `adamw_const_lr_iterate_norm_bound`, `adamw_const_lr_norm_bound`, `counterexample_closed_form`, `counterexample_beta1_gt_beta2_exists`, `counterexample_numerical_check`, `smoothnessConst_syntheticLossL2`, `smoothnessConst_syntheticLossLinf`, `synthetic_suboptimality_bound_linf`, `synthetic_suboptimality_bound_l2` |
