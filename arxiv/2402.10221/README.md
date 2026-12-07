# Convergence Rate of Projected Subgradient Method with Time-varying Step-sizes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Title**: *Convergence Rate of Projected Subgradient Method with Time-varying Step-sizes*
- **Authors**: Zhihan Zhu, Yanhao Zhang, and Yong Xia
- **Source Version**: `arXiv:2402.10221` (*Optimization Letters*, 19(5): 1027–1031, 2025, DOI `10.1007/s11590-024-02142-9`)

None.

## Source & Attribution

- **Title**: *Convergence Rate of Projected Subgradient Method with Time-varying Step-sizes*
- **Author(s)**: Zhihan Zhu, Yanhao Zhang, and Yong Xia
- **Copyright**: Copyright © 2024 Zhihan Zhu, Yanhao Zhang, and Yong Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10221 (`arXiv:2402.10221v1`); DOI: https://doi.org/10.1007/s11590-024-02142-9; *Optimization Letters*, 19(5): 1027–1031 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

- **Umbrella Module**: `Papers.arxiv_2402_10221` (`Papers/arxiv_2402_10221.lean`)
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

This directory formalizes every theorem, equation, footnote, and remark of `arXiv:2402.10221`. The constrained nonsmooth convex optimization problem

$$x^* \in \mathrm{argmin}_{x \in \mathcal{X}} f(x)$$

is modeled directly on compact convex subsets $\mathcal{X} \subseteq \mathbb{R}^n$ (`X : Set (EuclideanSpace ℝ (Fin n))` with `IsCompact X` and `Convex ℝ X`) contained in the closed Euclidean ball $\overline{B(x^*, R)}$ (`Metric.closedBall x_star R`), built on the Hilbert-space metric projection `Optimization.metricProj` (`PaperLib.Optimization.TrustRegion.ProjectedGradient`), convex subdifferential `Optimization.hilbertSubdiff` (`PaperLib.Optimization.FirstOrder.BregmanIteration`), and Abel summation / discrete power-sum bounds (`PaperLib.Optimization.FirstOrder.UniversalWeights`). All declarations in this formalization live inside `namespace Papers.arxiv_2402_10221`.

## Section-to-Module Mapping

| Paper Section / Result | Informal Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| **Section 1** (lines 122–136) | Nonsmooth convex problem on compact convex $\mathcal{X} \subset \mathbb{R}^n$, bounded nonempty subgradients $\Vert g \Vert \le L$, and two-step PSG iteration $y_{t+1} = x_t - \eta_t g_t$, $x_{t+1} = \mathrm{argmin}_{x \in \mathcal{X}} \Vert x - y_{t+1} \Vert$ | `Papers.arxiv_2402_10221.ProjectedSubgradient`: `eq_metricProj_iff_isMinOn_norm_sub`, `projSubgradStep`, `IsProjSubgradTraj`, `projSubgradIter`, `exists_isProjSubgradTraj`; `Papers.arxiv_2402_10221.GeneralConvergence`: `isProjSubgradTraj_iff_exists_unprojected`, `exists_isMinOn_and_isProjSubgradTraj_of_isCompact` |
| **Section 1**, Eqs. `(1)`–`(2)` & Footnote 1 (lines 137–144) | Fixed-horizon constant step size $\eta_s \equiv \frac{R}{L\sqrt{t}}$ achieving $f\bigl(\frac{1}{t}\sum_{s=1}^t x_s\bigr) - f(x^*) \le \frac{RL}{\sqrt{t}}$ and $\min_{1 \le s \le t} f(x_s) - f(x^*) \le \frac{RL}{\sqrt{t}}$ | `Papers.arxiv_2402_10221.ProjectedSubgradient`: `psgConstStepsize`; `Papers.arxiv_2402_10221.GeneralConvergence`: `psg_euclid_constStepsize_ergodic_sub_le`, `psg_euclid_constStepsize_ergodic_gap_bounds`, `psg_euclid_constStepsize_inf_sub_le`, `psg_euclid_constStepsize_inf_gap_bounds` |
| **Section 1**, Eq. `(3)` & **Theorem 1** (`\label{main}`, lines 148–161); **Section 2**, **Remark 2** (`\label{r3}`, lines 260–262) | Time-varying step size $\eta_s = \frac{R}{L\sqrt{s}}$ achieving the optimal uniform ergodic convergence rate $f\bigl(\frac{1}{t}\sum_{s=1}^t x_s\bigr) - f(x^*) \le \frac{3RL}{2\sqrt{t}}$ via $k = 0$ | `Papers.arxiv_2402_10221.ProjectedSubgradient`: `psgTimeVaryingStepsize`; `Papers.arxiv_2402_10221.TimeVaryingRates`: `psg_euclid_timeVarying_optimal_ergodic_sub_le`, `psg_euclid_timeVarying_optimal_ergodic_gap_bounds` |
| **Section 2**, **Theorem 2** (`\label{Convergence}`, Eq. `(4)`) & Eqs. `(5)`–`(8)` (lines 187–234) | Parameterized weighted ergodic convergence for $k \ge -1$ and positive non-increasing $\{\eta_s\}$: $f\bigl(\frac{\sum_{s=1}^t \eta_s^{-k} x_s}{\sum_{s=1}^t \eta_s^{-k}}\bigr) - f(x^*) \le \frac{R^2 / \eta_t^{k+1} + L^2 \sum_{s=1}^t \eta_s^{-(k-1)}}{2 \sum_{s=1}^t \eta_s^{-k}}$, via polarization, projection contraction, and summation by parts | `Papers.arxiv_2402_10221.GeneralConvergence`: `psg_euclid_step_inner_eq_polar`, `psg_euclid_one_step_sub_le`, `psg_euclid_weighted_regret_le`, `psg_euclid_weighted_ergodic_sub_le`, `psg_euclid_weighted_ergodic_gap_bounds` |
| **Section 2**, **Remark 1** (`\label{r1}` & Eq. `(9)`, lines 236–246) | Classical $k = -1$ step-weighted bound $\frac{R^2 + L^2 \sum_{s=1}^t \eta_s^2}{2 \sum_{s=1}^t \eta_s}$ and logarithmic rate $f\bigl(\frac{\sum_{s=1}^t x_s / \sqrt{s}}{\sum_{s=1}^t 1 / \sqrt{s}}\bigr) - f(x^*) \le \frac{2RL + RL\log t}{4(\sqrt{t+1} - 1)}$ under $\eta_s = \frac{R}{L\sqrt{s}}$ | `Papers.arxiv_2402_10221.TimeVaryingRates`: `psg_euclid_stepWeighted_ergodic_sub_le`, `psgTimeVarying_stepWeighted_avg_eq_inv_sqrt_avg`, `psg_euclid_timeVarying_inv_sqrt_ergodic_sub_le` |
| **Section 2**, **Remark 3** (lines 273–276) | Log-free $\mathcal{O}(1/\sqrt{t})$ weak ergodic convergence rate for every $k > -1$ under $\eta_s = \frac{R}{L\sqrt{s}}$, with strictly increasing iterate weights for $k > 0$ (contrasted with strictly decreasing weights for $k < 0$) | `Papers.arxiv_2402_10221.TimeVaryingRates`: `psg_euclid_timeVarying_weak_ergodic_sub_le`, `psg_euclid_timeVarying_weak_ergodic_isBigO`, `psg_timeVarying_weight_lt_of_pos`, `psg_timeVarying_weight_gt_of_neg` |
| **Section 2**, **Remark 4** (`\label{r4}`, lines 278–281) | Extension of weighted Abel summation to general nonnegative Lyapunov / Bregman-divergence potentials (e.g., mirror descent and dual averaging) | `Papers.arxiv_2402_10221.TimeVaryingRates`: `lyapunov_weighted_ergodic_sub_le` |
| **Concrete Benchmark Witness & Sharpness** | Non-degenerate nonsmooth problem $\min_{\Vert x \Vert \le 1} \Vert x \Vert$ on $\mathbb{R}^2$ simultaneously instantiating all standing hypotheses and convergence bounds, plus a counterexample showing step-size monotonicity is necessary for $k = 0$ | `Papers.arxiv_2402_10221.TimeVaryingRates`: `euclidNormBallIter`, `euclid_norm_ball_joint_rates_witness`, `exists_not_uniform_ergodic_sub_le_without_antitone` |

## Verification

Build and verify the formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2402_10221'
```
