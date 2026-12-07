# Flexible Block-Iterative Analysis for the Frank-Wolfe Algorithm

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2409.06931v3` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero megatheorems and zero open-conjecture assumptions.

## Formalization Notes

All line numbers below refer to the compiled LaTeX source
`block-arxiv3.tex` of `arXiv:2409.06931v3` (*Flexible block-iterative
analysis for the Frank-Wolfe algorithm*, Gábor Braun, Jannis Halbey, Sebastian Pokutta, and Zev
Woodstock).

### 1. Transition Cycle `n = n_0 + 1` in Theorem 2.2 (lines 1500–1513)

- **Compiled statement (`block-arxiv3.tex`, lines 1498–1513)**:
  The displayed primal gap bound in Theorem 2.2 splits the bound for `f(x_{n K}) - f(x^*)` into two cases:
  - for `1 ≤ n ≤ n_0 + 1`, `\min_{0 ≤ p ≤ n - 1} \{ K \eta^{p K} M_0 D^2 / 2 - A_{p K} \}`; and
  - for `n > n_0 + 1`, the inverse-linear bound with numerator `2 K \tau L_f D^2`.
- **Note**:
  In the proof (`lines 1544–1582`), the geometric smoothness bound
  `M_{(n - 1) K + 1} = \eta^{(n - 1) K + 1} M_0 > \tau L_f` holds for `1 ≤ n ≤ n_0` (`0 ≤ p < n_0`),
  yielding `f(x_{n K}) - f(x^*) ≤ K \eta^{(n - 1) K + 1} M_0 D^2 / 2 - A_{(n - 1) K}` for
  `1 ≤ n ≤ n_0`. At the transition index `n = n_0 + 1` (`p = n_0`), however, `\eta^{n_0 K + 1} M_0 ≤ \tau L_f`,
  so backtracking in Algorithm 2 can increase `M_{n_0 K + k}` up to `\tau L_f`.
  As shown in lines 1580–1601 of the proof, `n ≥ n_0 + 1` belongs to the `\tau L_f`-bounded regime,
  where Lemma 3 at step `1` (`n = n_0 + 1`) gives
  `f(x_{(n_0 + 1) K}) - f(x^*) ≤ K \tau L_f D^2 / 2 - A_{n_0 K}` rather than
  `K \eta^{n_0 K} M_0 D^2 / 2 - A_{n_0 K}` when `M_0` underestimates `L_f`.
- **Counterexample and amended theorem**:
  `Papers.arxiv_2409_06931.counterexample_adaptive_cv_rate_at_succ_n0`
  (`Papers/arxiv_2409_06931/AdaptiveConvergence.lean`) instantiates `m = 1`, `C_1 = [-1, 1]`
  (`D = 2`), `f(x) = 2 x^2` (`L_f = 4`, unique minimizer `x^* = 0` with `f(x^*) = 0`), `K = 1`,
  `I_t = \{1\}`, `M_0 = 1 / 10`, `\eta = 1 / 2`, `\tau = 2`, and `x_0 = 1`. Every standing and local
  hypothesis of Theorem 2.2 holds with `n_0 = 0` and `A_0 = 0`. At `n = 1 = n_0 + 1`, Algorithm 2
  accepts `M_1 = 32 / 5`, producing `x_1 = 3 / 8` and `f(x_1) - f(x^*) = 9 / 32`, whereas the
  `1 ≤ n ≤ n_0 + 1` branch of Theorem 2.2 evaluates to
  `K \eta^0 M_0 D^2 / 2 - A_0 = 1 / 5 < 9 / 32`.
  `Papers.arxiv_2409_06931.adaptiveIter_primalGap_rate` (together with
  `adaptiveIter_primalGap_le_of_lt_cycleThreshold`,
  `adaptiveIter_primalGap_le_at_succ_cycleThreshold`, and
  `adaptiveIter_primalGap_le_of_gt_succ_cycleThreshold`) proves the sharp three-regime bound:
  `\min_{0 ≤ p ≤ n - 1} (K \eta^{p K} M_0 D^2 / 2 - A_{p K})` for `1 ≤ n ≤ n_0`,
  `K \tau L_f D^2 / 2 - A_{n_0 K}` at `n = n_0 + 1`, and the exact `n > n_0 + 1` bound of
  Theorem 2.2 for `n > n_0 + 1`.

## Source & Attribution

- **Title**: *Flexible block-iterative analysis for the Frank-Wolfe algorithm*
- **Author(s)**: Gábor Braun, Jannis Halbey, Sebastian Pokutta, Zev Woodstock
- **Copyright**: Copyright © 2025 Gábor Braun, Jannis Halbey, Sebastian Pokutta, Zev Woodstock (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06931 (`arXiv:2409.06931v3`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, algorithms, remarks, examples, lemmas, theorems, and corollaries of
Sections 1–3 of `arXiv:2409.06931v3` (`block-arxiv3.tex`), together
with concrete analytical problem models from Section 4, are formalized inside
`namespace Papers.arxiv_2409_06931` on Hilbert direct sums `PiLp 2 H` under standard Lean axioms:

- **Hilbert direct-sum geometry and duality gaps (`Geometry.lean`, `GapsAndSchedules.lean`)**:
  orthogonal coordinate projections `x^J`, Cartesian product and partial product sets, Pythagorean
  `L²` block diameter identities `D_J^2 = ∑_{i ∈ J} diam(C_i)^2`, coordinate and Cartesian block
  linear minimization oracles, partial and full Frank–Wolfe duality gaps `G_J` and `G_I` (bridged
  to `TauCeti.frankWolfeGap`), variational stationarity equivalences, co-coercive Bregman
  smoothness (`Fact 2.1`), coordinate-slice primal progress (`Lemma 1`), and bounded-window
  block-iterative activation schedules (`Assumption 1.1`, full, singleton/essentially cyclic,
  cyclic, and `q`-lazy schedules).
- **Generic BCFW, non-convergent step-size counterexamples, and Huber progress (`GenericProgress.lean`, `ComponentwiseExamples.lean`)**:
  generic block-coordinate Frank–Wolfe updates (`Algorithm 1`), short-step quadratic motivation
  (`Remark 1`), explicit non-convergence of componentwise exact line search and componentwise
  short-steps on `[-1, 1]^2` (`Examples 1–2`), periodic full-refresh schedules (`(53)`),
  single-step and `K`-window Huber perspective progress inequalities (`Lemma 4`), and
  coordinate-slice lower bounds for reactivation gaps `A_t` (`Remark 2`).
- **Adaptive BCFW for smooth convex objectives (`AdaptiveProgress.lean`, `AdaptiveConvergence.lean`)**:
  backtracking smoothness estimation (`Algorithm 2`), finite loop termination, smoothness-estimate
  threshold bounds (`Remark 3`), LMO savings (`Remark 4`), `K`-step Huber primal recurrence
  (`Lemma 5`), function/gradient evaluation bounds and primal gap convergence rates across
  pre-threshold, transition, and post-threshold `O(K / t)` regimes (`Theorem 2.2`, with a
  repaired `n = n_0 + 1` transition bound documented in `## Formalization Notes`), reactivation-free LMO and
  gradient evaluation complexity (`Corollary 1`), and exact trajectory coincidence with
  short-step BCFW when `M_0 = L_f` and `η = 1`.
- **Short-step BCFW for convex and nonconvex objectives (`ConvexShortStep.lean`, `NonconvexShortStep.lean`)**:
  single-gradient-per-step localization and `O(K / t)` primal gap convergence of short-step BCFW on
  smooth convex objectives (`Algorithm 3`, `Corollary 2`), nonconvex blockwise descent
  (`Lemma 6`), `K`-window Huber gap progress (`Lemma 7`), finite-horizon `O(\sqrt{K / n})`
  minimum/average Frank–Wolfe gap bounds and stationarity of accumulation points along vanishing-gap
  subsequences (`Theorem 3.1`), and concrete multi-block `q`-lazy instantiations for convex set
  intersection (`(50)`) and indefinite quadratic difference-of-convex minimization (`(52)`).

Empirical wall-clock benchmarks and numerical plots in Section 4 (`FrankWolfe.jl` and MATLAB OCR
structural SVM experiments, Figures 1–4) are computational illustrations rather than mathematical
theorems and are outside the formalization scope; the underlying deterministic activation schedules
(`q`-lazy `(51)` and periodic refresh `(53)`) and representative objective models are formalized.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2409_06931/Geometry.lean` | `PiLp 2 H` block projections `blockProj`, `singleBlock`, `blockLMO`, `partialGrad`, `prodSet`, `partialProdSet`, and Pythagorean `L²` diameters `blockDiam`, `fullDiam` |
| `Papers/arxiv_2409_06931/GapsAndSchedules.lean` | `IsCoordLMO`, `IsBlockLMO`, `HasGradOn`, `IsSmoothOn`, `norm_grad_sub_sq_div_two_le_bregman`, `partialFWGap`, `fwGap`, `IsStationaryOn`, `IsBlockIterative`, concrete schedules, and `sub_sInf_blockSlice_le_partialFWGap` |
| `Papers/arxiv_2409_06931/GenericProgress.lean` | `bcfwNext`, `IsBCFWSeq`, `coordShortStep`, `shortStepNext`, `shortStepBCFWIter`, `progressP`, `extraGap`, `huberPerspective_le_progressP`, `huberPerspective_le_sum_progressP`, and `sum_sub_sInf_blockSlice_le_extraGap` |
| `Papers/arxiv_2409_06931/ComponentwiseExamples.lean` | Non-convergent componentwise exact line-search and componentwise short-step trajectories on `[-1, 1]^2` (`sumSqObj`, `oscillatingIter`) and `periodicRefreshBlocks` |
| `Papers/arxiv_2409_06931/AdaptiveProgress.lean` | Adaptive BCFW (`adaptiveCandSmooth`, `AdaptiveAccepts`, `adaptiveState`, `adaptiveIter`, `adaptiveSmooth`), `adaptiveThreshold` bounds, and `huberPerspective_le_sub_adaptiveIter` |
| `Papers/arxiv_2409_06931/AdaptiveConvergence.lean` | `adaptiveEvalCount_le`, `adaptiveCycleThreshold`, `adaptiveIter_primalGap_rate`, `counterexample_adaptive_cv_rate_at_succ_n0`, reactivation-free complexity, and `adaptiveIter_eq_shortStepBCFWIter` |
| `Papers/arxiv_2409_06931/ConvexShortStep.lean` | Gradient-evaluation localization (`exists_grad_eval_finset_shortStepBCFWIter`), convex short-step BCFW convergence (`shortStepBCFWIter_sub_le`), and multi-block `q`-lazy convex intersection instantiation |
| `Papers/arxiv_2409_06931/NonconvexShortStep.lean` | Nonconvex descent (`shortStepBCFWIter_descent_bounds`), batch Huber progress, `nonconvex_shortStepBCFWIter_rate`, `exists_subseq_fwGap_tendsto_zero_and_stationary`, and indefinite difference-of-quadratics instantiation |
| `Papers/arxiv_2409_06931.lean` | Top-level umbrella re-exporting all modules of the paper formalization |

Reusable scalar convex-analysis prerequisites on the unit Huber loss, its two-variable perspective
function, clipped short-step quadratic minimization, sublevel inversion, and extra-progress scalar
recurrences (`Fact 1.2`, `Lemmas 2–3`) live in
`PaperLib/Optimization/FirstOrder/HuberPerspective.lean` and
`PaperLib/Optimization/FirstOrder/HuberRecurrence.lean`.
