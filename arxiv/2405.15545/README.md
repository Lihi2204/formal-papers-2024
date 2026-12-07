# Freya PAGE (`arXiv:2405.15545v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **Freya PAGE**, **Freya SGD**, asynchronous batch collection, and minimax asynchronous time-complexity lower bounds from the NeurIPS 2024 camera-ready source `neurips_2024.tex` (`arXiv:2405.15545v2`, 2024-11-02), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Component Index Range `[n]` vs. `[m]` in Assumptions 5 and 6 and Importance Sampling

- **Compiled source location (`arXiv:2405.15545v2`)**:
  - `neurips_2024.tex`, Appendix E.2 (Importance Sampling), Assumption 5: defines $L_{\max} := \max_{i \in [n]} L_i$ and writes the importance-sampling selection probability for component $j$ as $\frac{L_j}{\sum_{i=1}^n L_j}$.
  - `neurips_2024.tex`, Appendix H (Freya SGD), Assumption 6 and Theorem 24: assumes component lower bounds $f_i(x) \ge f_i^*$ for $i \in [n]$ and defines $\Delta^* := \frac{1}{n} \sum_{i=1}^n (f^* - f_i^*)$.
- **Note**:
  Throughout `arXiv:2405.15545v2`, $m$ denotes the number of finite-sum objective components in $f(x) = \frac{1}{m} \sum_{i=1}^m f_i(x)$, whereas $n$ denotes the number of parallel workers (for instance, Assumption 4 considers $m \ge n \log n$). When $n < m$:
  1. Bounding component smoothness constants $L_i$ only over $i \in [n]$ does not control the smoothness of $f_i$ for $i > n$ or the global smoothness of $f$, and normalizing importance sampling by $\sum_{i=1}^n L_j$ does not sum to $1$ over $[m]$.
  2. Defining $\Delta^* = \frac{1}{n} \sum_{i=1}^n (f^* - f_i^*)$ over $[n]$ rather than $[m]$ allows $\Delta^* < 0$ even when $f^* = \inf_x f(x)$ and $f_i^* = \inf_x f_i(x)$ are the exact global infima. For example, with $m = 2$ components and $n = 1$ worker on $\mathbb{R}^1$ ($m \ge n \log n$), setting $f_0(x) = \frac{1}{2}\|x\|^2 + 10$ ($f_0^* = 10$, $L_0 = 1$) and $f_1(x) = \frac{1}{2}\|x\|^2 - 10$ ($f_1^* = -10$, $L_1 = 1$) yields $f(x) = \frac{1}{2}\|x\|^2$ ($f^* = 0$, $L_- = 1$). Under the `[n]`-indexed formula, $\Delta_{\text{worker}}^* = 0 - 10 = -10 < 0$, so for $x^0 = 2$ ($\delta^0 = 2$), $S = 2$, and $\varepsilon = 1$, the prescribed stepsize $\gamma = \min\{\dots, \frac{S \varepsilon}{4 L_- L_{\max} \Delta^*}\}$ in Theorem 24 evaluates to $-\frac{1}{20} < 0$, causing the iterates of `Freya SGD` to move uphill with $\|\nabla f(x^k)\|^2 \ge 4 > 1 = \varepsilon$ for all $k \ge 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2405_15545.not_hasLipschitzGrad_of_index_mismatch` in `Papers/arxiv_2405_15545/Assumptions.lean`.
  - `Papers.arxiv_2405_15545.not_freyaSGD_stationary_of_worker_deltaStar` in `Papers/arxiv_2405_15545/FreyaSGD.lean`.
- **Amended formalization**:
  `IsComponentSmooth`, `avgSmoothConst`, `maxSmoothConst`, `importanceWeight`, `importanceSampling`, `importanceSamplingOfNonneg`, `IsComponentLowerBounded`, and `deltaStar` index components over `Fin m` ($[m]$). Under `[m]`-indexing, `deltaStar_sInf_nonneg` proves $\Delta^* \ge 0$ whenever $f^* = \inf_x f(x)$, and Theorem 21 (`freyaPAGE_importance_iter_complexity` and `freyaPAGE_importance_time_complexity`), Theorem 24 (`freyaSGD_iter_complexity`), and Theorem 25 (`freyaSGD_time_complexity`) are proved in full generality.

### 2. Unbounded Minimization Domain $S \in \mathbb{N}$ vs. $S \in [m]$ in Theorem 6 When $L_- = 0 < L_\pm$

- **Compiled source location (`arXiv:2405.15545v2`)**:
  - `neurips_2024.tex`, Section 4.1 (Optimal parameters $S$ and $p$), Theorem 6: defines
    $$F(S) := L_- t^*(S, [\tau_i]_{i=1}^n) + L_\pm \frac{\sqrt{t^*(m, [\tau_i]_{i=1}^n)\, t^*(S, [\tau_i]_{i=1}^n)}}{\sqrt{S}}$$
    and states that the optimal time-complexity bound is achieved with $S^* = \arg\min_{S \in \mathbb{N}} F(S)$ and $p^* = p^*(S^*)$.
- **Note**:
  Under Assumption 1, $L_- \ge 0$ is permitted to vanish ($L_- = 0$, e.g. when $f(x) = \frac{1}{m}\sum_{i=1}^m f_i(x)$ is affine or constant while individual components $f_i$ have nontrivial Lipschitz gradients, so $L_\pm > 0$). When $L_- = 0 < L_\pm$, the linear penalty $L_- t^*(S, [\tau_i]_{i=1}^n)$ disappears and $F(S)$ is strictly decreasing for all $S \in \mathbb{N}$ ($S \ge 1$), so $\arg\min_{S \in \mathbb{N}} F(S)$ is empty. Specifically, for $n = 1$ worker with $\tau_1 = 1$, $m = 2$ components, $L_- = 0$, and $L_\pm = 1$, $t^*(W, (1)) = W + 1$ for all $W > 0$, whence
  $$F(S) = \sqrt{3\left(1 + \frac{1}{S}\right)} > \sqrt{3\left(1 + \frac{1}{S + 1}\right)} = F(S + 1) \qquad \forall S \in \mathbb{N},\; S \ge 1,$$
  so no minimizer $S^* \in \mathbb{N}$ of $F(S)$ exists over $\mathbb{N}$. By contrast, the detailed statement in Appendix D (Theorem 14) takes the minimum over the finite domain $S \in [m] = \{1, \dots, m\}$, where a minimizer $S^* \in [m]$ always exists for all $L_- \ge 0$ (and when $L_- = 0$, the outer $\min\{L_- t^*(m), \min_{S \in [m]} F(S)\}$ equals $0$, achieved at $S^* = m$, $p^*(m) = 1$).
- **Lean counterexample**:
  - `Papers.arxiv_2405_15545.not_exists_argmin_pageObjectiveF_of_L_minus_zero` in `Papers/arxiv_2405_15545/ParameterOptimization.lean`.
- **Amended formalization**:
  Both regimes are formalized faithfully in `ParameterOptimization.lean` and `FreyaPAGETime.lean`:
  - `exists_opt_S_in_Icc` and `freyaPAGE_opt_params_time_complexity` establish existence of $S^* \in \{1, \dots, m\}$ and $p^* = p^*(S^*)$ achieving $\le 96 \cdot \mathrm{pageBestBound}$ for **all** $L_- \ge 0$ (including $L_- = 0$, matching Theorem 14).
  - `exists_argmin_pageObjectiveF` and `freyaPAGE_opt_params_global_time_complexity` establish existence of a global minimizer $S^* \in \mathbb{N}$ ($S^* \ge 1$) of $F(S)$ over all $S \ge 1$ under the additional positivity hypothesis $0 < L_-$.

## Source & Attribution

- **Title**: *Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum Optimization with Heterogeneous Asynchronous Computations*
- **Author(s)**: Alexander Tyurin, Kaja Gruntkowska, Peter Richtárik
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2405.15545 (`arXiv:2405.15545v2`, NeurIPS 2024 camera-ready, 2024-11-02); arXiv math.OC (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every theoretical definition, assumption, lemma, proposition, theorem, corollary, algorithm, and analytical example** in `neurips_2024.tex` (`arXiv:2405.15545v2`), built directly on canonical `Mathlib` / `TauCeti` / `PaperLib` carriers (`TauCeti.finiteSumObj`, `TauCeti.HasLipschitzGrad`, `ProbabilityTheory.miniBatchAvg`, `PMF`, `Measure.infinitePi`, `EuclideanSpace`, `Equiv.Perm`, `Tuple.sort`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

- **Included**:
  - Finite-sum smoothness assumptions (Assumptions 1–3, 5, and 6), smoothness constant inequalities (Lemma 2), the lower-bound function class, and concrete quadratic non-vacuity and `[n]`-vs-`[m]` counterexamples (`Assumptions.lean`).
  - Sampling distributions and exact variance identities for uniform sampling with replacement, nice sampling, and importance sampling (`Sampling.lean`).
  - The Carmon–Duchi–Hinder–Sidford nonconvex zero-chain hard function $F_T$ and all five properties of Lemma 1 (`CarmonPsiPhi.lean`, `CarmonFunction.lean`).
  - Equilibrium time $t^*(S, \tau)$ in `ℝ≥0∞` and `ℝ` (Definition 3), large-dataset assumption $m \ge n \log n$ (Assumption 4), sum-product inequality (Lemma 3), baseline comparison bounds (Theorem 31), straggler limit (Remark 32), argmin sandwich bounds (Lemma 4), large-scale scaling, and Examples 1–4 (`EquilibriumTime.lean`, `EquilibriumExamples.lean`).
  - Parameter optimization over $p$ and $S$ (Theorems 6–8 and 13–15), explicit parameter regimes, large-scale parameter choices, `Freya SGD` minibatch optimization (Theorem 25), and the $L_- = 0$ argmin counterexample (`ParameterOptimization.lean`).
  - Asynchronous parallel worker schedules, deterministic and randomized collection algorithms (`ComputeGradient`, `ComputeBatchDifference`, `ComputeBatch`, `ComputeBatchAnySampling`, `ComputeBatchDifferenceAnySampling`; Theorems 1, 2, 11, 12, and 17), Markov-chain execution semantics, martingale concentration, and coupon-collector expected time bounds (`BatchCollection.lean`, `AsyncCollectionExec.lean`, `AsyncCollectionMartingale.lean`, `AsyncCollectionTime.lean`).
  - Coupled execution traces and end-to-end expected stationarity and wall-clock time complexities for `Freya PAGE` (with uniform with-replacement, nice, and importance sampling; Theorems 4–9, 14, 18, 19, 21, and 22) and dynamic worker speed bounds (`FreyaPAGE.lean`, `FreyaPAGEExec.lean`, `FreyaPAGETime.lean`).
  - `Freya SGD`, the Khaled–Richtárik geometric weight recursion, guarded stepsize analysis (Theorems 24 and 25), and `[n]`-vs-`[m]` counterexample (`FreyaSGD.lean`).
  - Time multiple oracles protocol, zero-respecting algorithm class, both nonconvex finite-sum lower bounds (Theorems 29 and 30), their combined lower bound (Theorem 10), and large-scale minimax optimality (`LowerBound.lean`).
- **Omitted (empirical/experimental sections)**:
  - Appendix A (Experiments: synthetic quadratic optimization and logistic regression on MNIST, Figures 1–2 and Table 2) and its synthetic matrix-generation procedure report empirical Python simulations and are outside the theoretical formalization.
- **Discrepancies documented in `## Formalization Notes`**:
  - Appendices E.2 and H (Assumptions 5 and 6, importance sampling, and Theorems 21, 24, and 25) write `[n]` (workers) instead of `[m]` (data samples); formal theorems index over `Fin m`.
  - Section 4.1 (Theorem 6) minimizes $F(S)$ over $S \in \mathbb{N}$ without requiring $L_- > 0$; when $L_- = 0 < L_\pm$, $F(S)$ is strictly decreasing over $\mathbb{N}$ and attains its minimum on $\{1, \dots, m\}$ (`freyaPAGE_opt_params_time_complexity`, matching Appendix D Theorem 14), whereas global existence over $S \ge 1$ holds for $0 < L_-$ (`freyaPAGE_opt_params_global_time_complexity`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 1.1 (Assumptions 1–3), Appendix E.2 (Assumption 5), Appendix H (Assumption 6), Lemma 2, and lower-bound function class | [Assumptions.lean](Papers/arxiv_2405_15545/Assumptions.lean) | `IsSmoothLowerBounded`, `IsMeanSquaredSmooth`, `IsHessianVarianceBounded`, `InFuncClass`, `witnessQuad`, `not_hasLipschitzGrad_of_index_mismatch` |
| Appendix E (sampling distributions), Appendices E.1–E.2 (nice and importance sampling) | [Sampling.lean](Papers/arxiv_2405_15545/Sampling.lean) | `Sampling`, `uniformWithReplacementSampling`, `NiceSampling`, `uniformNiceSampling`, `importanceSampling`, `importanceSamplingOfNonneg`, `importanceAvg` |
| Lower-bound hard-function construction, Lemma 1 | [CarmonPsiPhi.lean](Papers/arxiv_2405_15545/CarmonPsiPhi.lean), [CarmonFunction.lean](Papers/arxiv_2405_15545/CarmonFunction.lean) | `prog`, `carmonPsi`, `carmonPhi`, `carmonF`, `carmonFGrad`, `hasLipschitzGrad_carmonF`, `one_lt_norm_gradient_carmonF_of_prog_lt` |
| Section 4 (Definition 3), Section 3 (Assumption 4), Lemma 3, Theorem 31, Remark 32 | [EquilibriumTime.lean](Papers/arxiv_2405_15545/EquilibriumTime.lean) | `equilTime`, `equilTimeReal`, `IsLargeDataset`, `one_sub_sum_le_prod_one_sub`, `tendsto_equilTime_last_top` |
| Lemma 4, Section 4.3 (Examples 1–4) | [EquilibriumExamples.lean](Papers/arxiv_2405_15545/EquilibriumExamples.lean) | `equilTimeReal_lt_succ_maxArgmin`, `lt_equilTimeReal_minArgmin`, `largeScaleTimeBound`, `equilTime_sqrt_le_two_div_sqrt_mul` |
| Sections 4.1–4.2 (Theorems 6–8), Appendix D (Theorems 13–15), Appendix H (Theorem 25 parameter optimization) | [ParameterOptimization.lean](Papers/arxiv_2405_15545/ParameterOptimization.lean) | `pageTimeBound`, `optimalProb`, `pageBestBound`, `exists_opt_S_in_Icc`, `exists_argmin_pageObjectiveF`, `not_exists_argmin_pageObjectiveF_of_L_minus_zero`, `sgdTimeBound` |
| Algorithms 2–5 and batch-difference variants; Theorems 1, 2, 11, 12, 17 | [BatchCollection.lean](Papers/arxiv_2405_15545/BatchCollection.lean), [AsyncCollectionExec.lean](Papers/arxiv_2405_15545/AsyncCollectionExec.lean), [AsyncCollectionMartingale.lean](Papers/arxiv_2405_15545/AsyncCollectionMartingale.lean), [AsyncCollectionTime.lean](Papers/arxiv_2405_15545/AsyncCollectionTime.lean) | `batchFinishTime`, `computeBatch_finishTime_le`, `computeBatchDiff_finishTime_le`, `computeBatchAnyExec`, `computeBatchAnyExpectedTimeENN`, `computeGradient_expectedTimeENN_le_of_isLargeDataset`, `computeBatchDiffAny_expectedTimeENN_le` |
| Algorithm 1 and general-sampling variant; Theorems 4–9, 14, 18, 19, 21, 22 (Section 4.4 dynamic bounds) | [FreyaPAGE.lean](Papers/arxiv_2405_15545/FreyaPAGE.lean), [FreyaPAGEExec.lean](Papers/arxiv_2405_15545/FreyaPAGEExec.lean), [FreyaPAGETime.lean](Papers/arxiv_2405_15545/FreyaPAGETime.lean) | `pageState`, `pageLyapunov`, `freyaPAGE_iter_complexity`, `freyaPAGEDetDiffPMF`, `freyaPAGEAnyExecPMF`, `freyaPAGE_time_complexity`, `freyaPAGE_opt_params_time_complexity`, `freyaPAGE_largeScale_time_complexity`, `freyaPAGE_nice_time_complexity`, `freyaPAGE_importance_time_complexity`, `freyaPAGE_dynamic_largeScale_time_complexity` |
| Appendix H (Freya SGD; Assumption 6; Theorems 24, 25) | [FreyaSGD.lean](Papers/arxiv_2405_15545/FreyaSGD.lean) | `freyaSGDState`, `sgdStepsize`, `khaledWeight`, `freyaSGD_iter_complexity`, `freyaSGD_time_complexity`, `not_freyaSGD_stationary_of_worker_deltaStar` |
| Section 5 (Theorem 10) and Lower-Bound Appendix (time multiple oracles protocol; Theorems 29, 30) | [LowerBound.lean](Papers/arxiv_2405_15545/LowerBound.lean) | `compOracleStep`, `ZeroRespectingAlg`, `protocolState`, `timeComplexityMeasure`, `theorem_second_lower_bound`, `theorem_lower_bound`, `thm_lower_bound_simple`, `largeScale_minimax_optimality` |
