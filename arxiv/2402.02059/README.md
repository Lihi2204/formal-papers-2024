# Multiple Sequences Prophet Inequality Under Observation Constraints (`arXiv:2402.02059v1`)

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, and
`Quot.sound`) of Aristomenis Tsopelakos and Olgica Milenkovic, *Multiple sequences Prophet
Inequality Under Observation Constraints* (`arXiv:2402.02059v1`).

> **Note on Refuted Claims and Repairs (`arXiv:2402.02059v1`):** Three key claims in
> `multi_prophet.tex` fail in full generality and are refuted by
> machine-checked standard-Lean-axioms counterexamples (see the Refuted Key Results and
> Formalization Notes sections below): (1) Section III Theorem III.1 (`lines 216–218`) and its proof
> steps Eq. `(9)` and Eq. `(16)` (`lines 222–281`) fail when adaptive sampling
> rules are allowed (`Papers.arxiv_2402_02059.not_decoupling_approx_ratio_of_adaptive`,
> `Papers.arxiv_2402_02059.not_forall_decoupling_approx_ratio`), and are repaired for all
> deterministic sampling schedules; (2) Section IV.B's global boundary differentiability assumption
> and convergence Remark (`lines 313–317, 352–357, 389–393`) fail at boundary coordinates `c_i = 0`
> of `domainD M K` (`Papers.arxiv_2402_02059.not_continuousAt_singleG_uniformPDFReal_zero`,
> `Papers.arxiv_2402_02059.not_continuousWithinAt_objG_domainD`,
> `Papers.arxiv_2402_02059.not_tendsto_maxGradNorm_div_zeroUniform`) and are repaired on compact
> convex interior subsets; and (3) Section IV.D Eq. `(33)`–`(34)` (`lines 412–418`) writes `\max`
> instead of `\min` for the convex Blom objective and omits the trailing `- 0.25 / n` shift
> (`Papers.arxiv_2402_02059.gaussianPaperC_notMem_domainD`,
> `Papers.arxiv_2402_02059.not_isMaxOn_gaussianApproxObj_gaussianOptimalC`,
> `Papers.arxiv_2402_02059.not_isMaxOn_gaussianBlomObj_gaussianOptimalC`).

## Refuted Key Results

1. **Theorem III.1, Eq. `(9)`, and Eq. `(16)` (`multi_prophet.tex:216-281`, `arXiv:2402.02059v1`)** — formally disproved in `Papers.arxiv_2402_02059.not_le_decoupledMaxSum_counterexample` (`¬ LE.le jointOptValue decoupledMaxSum` on `M = 2, n = 3, K = 1`), `Papers.arxiv_2402_02059.jointOptValue_ne_decoupledMaxSum_counterexample`, `Papers.arxiv_2402_02059.not_jointOptValue_le_decoupledMaxSum` (negated universal refutation of `jointOptValue ≤ decoupledMaxSum`), `Papers.arxiv_2402_02059.not_le_decoupledMaxSum_10x100` (`¬ LE.le (0.745 * jointOptValue) decoupledMaxSum` on `M = 10, n = 100, K = 1`), `Papers.arxiv_2402_02059.iidProphetRatio_mul_jointOptValue_ne_decoupledMaxSum_10x100`, `Papers.arxiv_2402_02059.not_forall_decoupling_approx_ratio` (negated universal refutation of the `0.745` adaptive ratio), `Papers.arxiv_2402_02059.not_decoupling_approx_ratio_of_adaptive`, `Papers.arxiv_2402_02059.decoupledMaxSum_lt_jointOptValue_counterexample` (`M = 2, n = 3, K = 1` i.i.d. $\mathrm{Bernoulli}(1/2)$ witness showing `decoupledMaxSum = 5/4 < 11/8 ≤ jointOptValue`), `Papers.arxiv_2402_02059.decoupledMaxSum_lt_jointOptValue_counterexample3x6` (`M = 3, n = 6, K = 1` i.i.d. $\mathrm{Bernoulli}(1/2)$ witness with `decoupledMaxSum ≤ 9/4 < 81/32 ≤ jointOptValue`), and `Papers.arxiv_2402_02059.decoupledMaxSum_lt_iidProphetRatio_mul_jointOptValue_10x100` (`M = 10, n = 100, K = 1` i.i.d. $\mathrm{Bernoulli}(1/10)$ witness refuting the `0.745` approximation bound), with standing-hypothesis non-vacuity witnesses `Papers.arxiv_2402_02059.isMultiSeqModel_counterexampleProcess`, `Papers.arxiv_2402_02059.isMultiSeqModel_counterexample3x6Process`, `Papers.arxiv_2402_02059.isMultiSeqModel_counterexample10x100Process`, and `Papers.arxiv_2402_02059.isMultiSeqModel_benchmarkUniform`. See Formalization Notes §1 below; repaired for all deterministic sampling schedules (`constSamplingRule`) in `Papers.arxiv_2402_02059.policyReward_le_decoupledMaxSum_of_constSamplingRule`, `Papers.arxiv_2402_02059.decoupling_approx_ratio_singleDp_of_constSamplingRule`, `Papers.arxiv_2402_02059.decoupling_approx_ratio_piThreshold_of_constSamplingRule`, `Papers.arxiv_2402_02059.decoupling_approx_ratio_singleDp_sup_of_constSamplingRule`, `Papers.arxiv_2402_02059.decoupling_approx_ratio_piThreshold_sup_of_constSamplingRule`, `Papers.arxiv_2402_02059.decoupling_approx_ratio_singleDp_of_isMaxOn`, and `Papers.arxiv_2402_02059.decoupling_approx_ratio_piThreshold_of_isMaxOn`. Dependent downstream results (depend on refuted Eq. `(9)` / Eq. `(16)` / adaptive Theorem III.1; kept outside the formalization): unrestricted adaptive upper bound `jointOptValue X P K ≤ decoupledMaxSum X P K` (Eq. `(9)`, `multi_prophet.tex:222-227`, and Eq. `(16)`, `multi_prophet.tex:270-275`), and unrestricted adaptive `0.745` approximation guarantee of Theorem III.1 (`multi_prophet.tex:216-218`) over all adaptive policies `(R, T) ∈ C(K)`.

2. **Section IV.B Global Differentiability Assumption on $\mathcal{D}$ and Convergence Remark on Eq. `(25)` (`multi_prophet.tex:313-317, 352-357, 389-393`, `arXiv:2402.02059v1`)** — formally disproved in `Papers.arxiv_2402_02059.not_continuousAt_singleG_uniformPDFReal_zero` (jump discontinuity of size `a` at `c = 0` on `U[a, b]` with `0 < a < b`), `Papers.arxiv_2402_02059.not_continuousWithinAt_objG_domainD` (subspace discontinuity and non-differentiability of `objG` on `domainD 2 1` at `![1, 0]`), `Papers.arxiv_2402_02059.not_tendsto_maxGradNorm_div_zeroUniform` (boundary gradient growth `maxGradNorm / n ≥ b_K > 0` on `U[0, b_i]` refuting `maxGradNorm / n → 0` on the full closed domain `domainD M K`), `Papers.arxiv_2402_02059.zeroUniform_smooth_and_not_tendsto`, and `Papers.arxiv_2402_02059.div_le_maxGradNorm_div_zeroUniform`. See Formalization Notes §2 below; Theorem IV.1 itself (`C ≤ Q * e` under global differentiability) is proved in `Papers.arxiv_2402_02059.approxCost_le_maxGradNorm_mul_err` (with non-vacuity witness `Papers.arxiv_2402_02059.exists_zeroUniform_approxCost_bound`), and the boundary-discontinuous convergence Remark is repaired on compact convex interior subsets in `Papers.arxiv_2402_02059.approxCost_le_maxGradNormOn_mul_err`, `Papers.arxiv_2402_02059.tendsto_approxCost_atTop_zero`, and `Papers.arxiv_2402_02059.tendsto_benchmarkUniform_approxCost_atTop_zero`. Dependent downstream results (depend on refuted Section IV.B Remark / global boundary smoothness; kept outside the formalization): global differentiability of `objG` on the full closed simplex slice `domainD M K` (`multi_prophet.tex:317, 353`) for distributions with positive essential infimum (`a_i > 0`), and unconditional convergence `C → 0` via the global boundary gradient supremum `Q = maxGradNorm` (`multi_prophet.tex:355, 389-393`) without restricting to an interior subset.

3. **Section IV.D Unnumbered Blom Display, Eq. `(33)`, and Eq. `(34)` (`multi_prophet.tex:408-418`, `arXiv:2402.02059v1`)** — formally disproved in `Papers.arxiv_2402_02059.gaussianPaperC_notMem_domainD` (`sum_gaussianPaperC_eq` shows the unshifted Eq. `(34)` expression sums to `K + M / (4 n) > K` and lies outside `domainD M K`), `Papers.arxiv_2402_02059.not_isMaxOn_gaussianApproxObj_gaussianOptimalC`, and `Papers.arxiv_2402_02059.not_isMaxOn_gaussianBlomObj_gaussianOptimalC` (for `M = 2, K = 1`, every `n ≥ 2` satisfying `1 ≤ K < M ≤ K * n`, and `σ = ![4, 1]`, the stationary point fails to maximize the convex Blom objective written with `\max` in Eq. `(33)`). See Formalization Notes §3 below; repaired by restoring `- 0.25 / n` in `gaussianOptimalC` / `gaussianCorrectedC` and proving global minimization on `domainD M K` in `Papers.arxiv_2402_02059.isMinOn_gaussianApproxObj_gaussianOptimalC` and `Papers.arxiv_2402_02059.isMinOn_gaussianBlomObj_gaussianOptimalC`. Dependent downstream results (depend on refuted Eq. `(33)`–`(34)`; kept outside the formalization): feasibility of the unshifted Eq. `(34)` formula (`gaussianPaperC`) in `domainD M K` (`multi_prophet.tex:416-418`), and maximization optimality of `gaussianOptimalC` for Eq. `(33)` (`multi_prophet.tex:412-414`).

## Formalization Notes

Three mathematical discrepancies in `multi_prophet.tex`
(`arXiv:2402.02059v1`) were identified during formalization and verified with machine-checked
counterexamples, standing-hypothesis non-vacuity witnesses, and sharp repairs under standard Lean
axioms in `Papers/arxiv_2402_02059/Errata.lean`, `Papers/arxiv_2402_02059/ErrataAdaptive.lean`,
`Papers/arxiv_2402_02059/ErrataRatio.lean`, `Papers/arxiv_2402_02059/Decoupling.lean`,
`Papers/arxiv_2402_02059/Maximization.lean`, and `Papers/arxiv_2402_02059/Examples.lean`.

### 1. Decoupled Upper Bound & `0.745` Ratio for Adaptive Policies (Section III, Theorem III.1)

- **Compiled location**: `multi_prophet.tex:216` (`multi_prophet.tex:216-218`
  Theorem III.1, `multi_prophet.tex:222-227` Eq. `(9)`, and `multi_prophet.tex:270-275` Eq. `(16)`).
- **Mathematical analysis**: In the proof of Theorem III.1, the authors compare an optimal adaptive
  policy $(R^*, \tau^{R^*})$ for the joint optimization problem Eq. `(3)` against the static
  decoupled maximum
  \[
    \max_{(n_1, \dots, n_M) \in \mathfrak{C}(K)}
      \sum_{i=1}^{M} \mathsf{E}\!\left[\max_{1 \le m \le n_i} X_i(m)\right],
  \]
  treating the random stopping-time observation counts $N_i^{R^*}(\tau_i^{R^*})$ as if they were
  deterministic integers in $\mathfrak{C}(K)$ (Eq. `(16)`). When the sampling rule
  $R^*$ adapts to observed values across sequences, both the intermediate upper bound Eq. `(9)` /
  Eq. `(16)` (`jointOptValue ≤ decoupledMaxSum`) and the headline $0.745$ approximation ratio of
  Theorem III.1 (`0.745 * jointOptValue ≤ decoupledMaxSum`) fail in general.
- **Counterexamples & non-vacuity witnesses (`Errata.lean`, `ErrataAdaptive.lean`,
  `ErrataRatio.lean`)**:
  1. *Minimal `M = 2, n = 3, K = 1` upper-bound violation (`Errata.lean`)*: Take $M = 2$ sequences
     of length $n = 3$ with per-step observation budget $K = 1$, where all $X_i(m)$ are mutually
     independent $\mathrm{Bernoulli}(1/2)$ random variables in $\{0, 1\}$
     (`Papers.arxiv_2402_02059.CounterexampleSampleSpace`, `counterexampleMeasure`,
     `counterexampleProcess`, standing-hypothesis witness `isMultiSeqModel_counterexampleProcess`).
     Every static budget in $\mathfrak{C}(1) = \{(1, 2), (2, 1)\}$ yields expected maximum sum
     $\frac{1}{2} + \frac{3}{4} = \frac{5}{4}$ (`decoupledMaxSum_counterexampleProcess`), whereas
     the admissible adaptive policy `(counterexampleRule, counterexampleStop)`
     (`isAdmissiblePolicy_counterexample`) achieves expected reward $\frac{11}{8}$
     (`policyReward_counterexample`), strictly exceeding $\frac{5}{4}$
     (`Papers.arxiv_2402_02059.decoupledMaxSum_lt_jointOptValue_counterexample`,
     `Papers.arxiv_2402_02059.not_le_decoupledMaxSum_counterexample`,
     `Papers.arxiv_2402_02059.jointOptValue_ne_decoupledMaxSum_counterexample`, and the negated
     universal refutation `Papers.arxiv_2402_02059.not_jointOptValue_le_decoupledMaxSum`).
  2. *Larger-gap `M = 3, n = 6, K = 1` upper-bound violation (`ErrataAdaptive.lean`)*: On $M = 3$
     independent sequences of length $n = 6$ with $K = 1$ and i.i.d. $\mathrm{Bernoulli}(1/2)$
     rewards (`Counterexample3x6Space`, `counterexample3x6Measure`, `counterexample3x6Process`,
     witness `isMultiSeqModel_counterexample3x6Process`), every static allocation in
     $\mathfrak{C}(1)$ has expected maximum sum at most $\frac{9}{4}$
     (`decoupledMaxSum_counterexample3x6Process_le`), whereas the admissible adaptive policy
     `(counterexample3x6Rule, counterexample3x6Stop)` achieves $\frac{81}{32}$
     (`policyReward_counterexample3x6`), exceeding `decoupledMaxSum` by $12.5\%$
     (`Papers.arxiv_2402_02059.decoupledMaxSum_lt_jointOptValue_counterexample3x6`).
  3. *Full `M = 10, n = 100, K = 1` refutation of the Section III `0.745` approximation claim
     (`ErrataRatio.lean`)*: Take $M = 10$ independent sequences of length $n = 100$ with $K = 1$
     and i.i.d. $\mathrm{Bernoulli}(1/10)$ rewards (`Counterexample10x100Space`,
     `counterexample10x100Measure`, `counterexample10x100Process`, witness
     `isMultiSeqModel_counterexample10x100Process`). By concavity of $c \mapsto 1 - (9/10)^c$,
     every static allocation in $\mathfrak{C}(1)$ achieves sum at most
     $10 \bigl(1 - (9/10)^{10}\bigr) \approx 6.513216$
     (`decoupledMaxSum_counterexample10x100Process_le`). Meanwhile, the admissible greedy adaptive
     policy `(counterexample10x100Rule, counterexample10x100Stop)`
     (`isAdmissiblePolicy_counterexample10x100`) tracks how many sequences have already stopped and
     achieves expected reward at least $\mathsf{E}[\min(10, \mathrm{Bin}(100, 1/10))] > 881 / 100$
     (`policyReward_counterexample10x100_ge`). Therefore
     \[
       \mathrm{decoupledMaxSum}
       \le 10\!\left(1 - \left(\frac{9}{10}\right)^{10}\right)
       < \frac{149}{200} \cdot \frac{881}{100}
       < \frac{149}{200} \cdot \mathrm{jointOptValue}
     \]
     (`Papers.arxiv_2402_02059.decoupledMaxSum_lt_iidProphetRatio_mul_jointOptValue_10x100`,
     `Papers.arxiv_2402_02059.not_le_decoupledMaxSum_10x100`,
     `Papers.arxiv_2402_02059.iidProphetRatio_mul_jointOptValue_ne_decoupledMaxSum_10x100`), so
     no deterministic-schedule policy (including Single-DP and PI-thresholding) achieves $0.745$ of
     the unrestricted adaptive joint optimum across all `IsMultiSeqModel` instances
     (`Papers.arxiv_2402_02059.not_decoupling_approx_ratio_of_adaptive` and
     `Papers.arxiv_2402_02059.not_forall_decoupling_approx_ratio`).
- **Sharp repair (`Decoupling.lean`)**:
  1. The lower-bound inequality (Eq. `(8)`) holds for all adaptive policies (for
     all models with $K \le M$ and $M \le K n$):
     `jointOptValue X P K ≥ (149 / 200) * decoupledMaxSum X P K`, attained by both the decoupled
     Single-DP policy (`exists_decoupledSingleDpPolicy_ge`) and the decoupled PI-thresholding
     policy (`exists_decoupledPiThresholdPolicy_ge`, under atomless marginals).
  2. When the comparison class is restricted to deterministic (non-adaptive) sampling schedules
     `constSamplingRule S` satisfying `(S m).card = K`, the upper bound
     `policyReward X P T ≤ decoupledMaxSum X P K` holds
     (`policyReward_le_decoupledMaxSum_of_constSamplingRule`), yielding the sharp $0.745$
     approximation guarantee against all non-adaptive joint policies
     (`decoupling_approx_ratio_singleDp_of_constSamplingRule`,
     `decoupling_approx_ratio_piThreshold_of_constSamplingRule`,
     `decoupling_approx_ratio_singleDp_sup_of_constSamplingRule`,
     `decoupling_approx_ratio_piThreshold_sup_of_constSamplingRule`,
     `decoupling_approx_ratio_singleDp_of_isMaxOn`, and
     `decoupling_approx_ratio_piThreshold_of_isMaxOn`).

### 2. Boundary Discontinuity and Non-Vanishing Gradient Ratio on $\mathcal{D}$ (Section IV.B)

- **Compiled location**: `multi_prophet.tex:317` (Problem $\mathbf{P_2}$
  at `multi_prophet.tex:313-317`, Theorem IV.1 / Eq. `(25)` at `multi_prophet.tex:352-357`,
  and the Remark at `multi_prophet.tex:389-393`).
- **Mathematical analysis**: The Remark at `multi_prophet.tex:389-393` implicitly treats $Q$ as
  $n$-independent and treats $G$ as globally differentiable on the closed simplex slice $\mathcal{D}$.
  At boundary coordinates $c_i = 0$ of $\mathcal{D}$, however:
  (a) the continuous single-sequence objective
  $g_i(c_i) = c_i n \int_0^\infty x F_i(x)^{c_i n - 1} f_i(x)\,dx$ evaluates to $0$ at $c_i = 0$
  while $\lim_{c_i \to 0^+} g_i(c_i)$ equals the essential infimum of the support (causing a jump
  discontinuity whenever the essential infimum is positive, breaking the global differentiability
  assumption of Problem $\mathbf{P_2}$ and Theorem IV.1); and
  (b) even when the support starts at $0$ (where $g_i$ is continuous at $0$),
  $\partial g_i / \partial c_i(0^+)$ scales linearly with $n$, so the implicitly $n$-dependent
  gradient bound satisfies $\|\nabla G(\mathbf{c})\|_2 / n \ge b_K > 0$ on $\partial \mathcal{D}$,
  preventing $Q e \to 0$ over the full closed set $\mathcal{D}$.
- **Counterexamples (`Errata.lean`)**:
  1. For any uniform distribution $U[a, b]$ with $0 < a < b$ and $n \ge 1$,
     `singleG (uniformPDFReal a b) (densityCDF (uniformPDFReal a b)) n` has a jump discontinuity of
     size $a$ at $c = 0$ (`Papers.arxiv_2402_02059.not_continuousAt_singleG_uniformPDFReal_zero`),
     and for $M = 2, K = 1, n \ge 1$ with $U[1, 2]$ densities, `objG` fails both subspace
     continuity `ContinuousWithinAt` and differentiability `DifferentiableAt` on `domainD 2 1` at
     `WithLp.toLp 2 ![1, 0]` (`Papers.arxiv_2402_02059.not_continuousWithinAt_objG_domainD`).
  2. For zero-anchored uniform distributions $U[0, b_i]$ ($0 < b_i$) with $1 \le K < M$, evaluating
     at a boundary point $\mathbf{c}_0 \in \mathcal{D}$ with $c_{0, K} = 0$ yields
     `‖gradient (objG ...) c₀‖ / n ≥ b_K > 0` (and hence `b_K ≤ maxGradNorm (objG ...) K / n`) for
     every $n \ge 1$ (`Papers.arxiv_2402_02059.div_le_maxGradNorm_div_zeroUniform`,
     `Papers.arxiv_2402_02059.not_tendsto_maxGradNorm_div_zeroUniform`, and
     `Papers.arxiv_2402_02059.zeroUniform_smooth_and_not_tendsto`).
- **Sharp repair (`Maximization.lean`, `Examples.lean`)**:
  Restricting the gradient supremum `maxGradNormOn (objG f F n) S` to any compact convex interior
  subset $S \subseteq \mathcal{D} \cap \{\mathbf{c} \mid \forall i,\, c_i > 0\}$ on which
  `objG f F n` is differentiable gives
  `approxCost f F nStar nCheck ≤ maxGradNormOn (objG f F n) S * roundingError n cHat nCheck`
  (`approxCost_le_maxGradNormOn_mul_err`) and $\lim_{n \to \infty} C_n = 0$ whenever
  `maxGradNormOn (objG f F n) S / n → 0` (`tendsto_approxCost_atTop_zero`, instantiated for the
  Section V uniform benchmark on `benchmarkUniformInteriorBox` in
  `benchmarkUniform_approxCost_le`, `tendsto_benchmarkUniform_approxCost_atTop_zero`, and
  `exists_tendsto_benchmarkUniform_approxCost_atTop_zero`, while `exists_zeroUniform_approxCost_bound`
  verifies non-vacuity of the global `approxCost_le_maxGradNorm_mul_err` theorem on $U[0, b_i]$).

### 3. Gaussian-Density Formula & Convex Blom Objective (Section IV.D, Eq. `(33)`–`(34)`)

- **Compiled location**: `multi_prophet.tex:412` (unnumbered Blom
  display at `multi_prophet.tex:408-410`, Eq. `(33)` at `multi_prophet.tex:412-414`, and Eq. `(34)`
  at `multi_prophet.tex:416-418`).
- **Mathematical analysis**:
  1. *Omitted `- 0.25 / n` shift (`Eq. (34)`, line 417)*: Solving
     $c_i n + 0.25 \propto \sqrt{\sigma_i}$ subject to $\sum_{i=1}^M c_i = K$ yields
     \[
       \hat{c}_i
       = \frac{\sqrt{\sigma_i}}{\bigl(\sum_{j=1}^{M} \sqrt{\sigma_j}\bigr) / M}
         \left(\frac{K}{M} + \frac{0.25}{n}\right) - \frac{0.25}{n}.
     \]
     Equation `(34)` omits the trailing $- 0.25 / n$ shift (and prints the denominator sum upper
     limit as $n$ rather than $M$).
  2. *Minimization vs. maximization of the convex Blom objective (`Eq. (33)`, lines 408–414)*:
     Blom's approximation (lines 408–410) inserts
     $+\sigma_i \sqrt{\pi / 2} \frac{10}{8} \bigl(\frac{1}{n_i + 0.25} - 0.8\bigr)$
     inside $\max$, producing the convex, strictly decreasing objective
     $\sum_{i=1}^M \frac{\sigma_i}{c_i n + 0.25}$ in Eq. `(33)`. Consequently, writing $\max$ instead
     of $\min$ causes the KKT stationary point `gaussianOptimalC` to give the global **minimizer**
     rather than maximizer of `gaussianApproxObj` and `gaussianBlomObj` on $\mathcal{D}$.
- **Counterexamples (`Errata.lean`)**:
  1. For every $M \ge 1$, $n \ge 1$, and strictly positive standard deviation vector
     $\sigma \in (0, \infty)^M$, the unshifted expression `gaussianPaperC σ n K` satisfies
     $\sum_{i=1}^{M} \hat{c}_i = K + \frac{M}{4 n} > K$ (`sum_gaussianPaperC_eq`), so
     `gaussianPaperC σ n K` never lies in $\mathcal{D}$
     (`Papers.arxiv_2402_02059.gaussianPaperC_notMem_domainD`).
  2. For $M = 2$, $K = 1$, every $n \ge 2$ (satisfying $1 \le K < M \le K n$), and distinct
     standard deviations $\sigma = (4, 1)$, `gaussianOptimalC σ n 1` is feasible in $\mathcal{D}$
     but fails to maximize `gaussianApproxObj σ n` or `gaussianBlomObj μ σ n` on $\mathcal{D}$
     (`Papers.arxiv_2402_02059.not_isMaxOn_gaussianApproxObj_gaussianOptimalC`,
     `Papers.arxiv_2402_02059.not_isMaxOn_gaussianBlomObj_gaussianOptimalC`).
- **Sharp repair (`Errata.lean`, `Examples.lean`)**:
  Restoring the $- 0.25 / n$ shift (`gaussianCorrectedC` / `gaussianOptimalC`) restores the exact
  budget constraint $\sum_{i=1}^M \hat{c}_i = K$ (`sum_gaussianCorrectedC_eq`,
  `sum_gaussianOptimalC_eq`) and global optimality of the stationary point for minimizing the
  convex Blom objective on $\mathcal{D}$ (`isMinOn_gaussianApproxObj_gaussianOptimalC`,
  `isMinOn_gaussianBlomObj_gaussianOptimalC`, and unequal-variance witness
  `exists_gaussianOptimalC_distinct_witness`).

## Scope and Verification Summary

- **Compiled source**: `multi_prophet.tex` (`arXiv:2402.02059v1`) and
  companion simulation figures `fig3.pdf` (Figure 1(a), $M = 3, K = 1$)
  and `fig5.pdf` (Figure 1(b), $M = 3, K = 2$).
- **Supporting optimal-stopping library**: `PaperLib.Probability.OptimalStopping.ProphetCascade`
  and `PaperLib.Probability.OptimalStopping.ProphetInequality`, proved under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.
- **Note on PI-thresholding atomlessness**: In `Papers/arxiv_2402_02059/Decoupling.lean`,
  `decoupledSingleDpStop` establishes the `0.745` approximation bound for arbitrary nonnegative
  integrable distributions (including discrete ones) and dominates `decoupledPiThresholdStop` on
  every budget (`policyReward_decoupledPiThreshold_le_decoupledSingleDp`), whereas the unrandomized
  quantile-thresholding rule `decoupledPiThresholdStop` (Correa et al. 2017, Corollary 4.7)
  includes the necessary atomlessness hypothesis `NullSingletonClass (P.map (X i m))` (satisfied
  automatically by all absolutely continuous distributions in Sections IV–V, as instantiated in
  `exists_decoupled_policies_benchmarkUniform` and `exists_decoupled_policies_sup_benchmarkUniform`).
- **Section V benchmark and figures (`fig3.pdf`, `fig5.pdf`)**: Section V plots empirical
  `Decoupled/Joint` reward ratios for the three-sequence uniform benchmark $U[0, 3]$, $U[0.5, 2.5]$,
  $U[1, 2]$ with $n \in \{5, \dots, 10\}$ and $K \in \{1, 2\}$ (`fig3.pdf`: $K = 1$, ratios
  $\approx 0.929\text{--}0.952$ for Single-DP and $\approx 0.9195\text{--}0.9486$ for
  PI-thresholding, gap $\le 1\%$; `fig5.pdf`: $K = 2$, ratios $\approx 0.883\text{--}0.908$ for
  Single-DP and $\approx 0.870\text{--}0.8925$ for PI-thresholding, gap $\le 10\%$). In
  `Papers/arxiv_2402_02059/Examples.lean`, we formalize this exact benchmark family, verify
  equal means, strictly decreasing variances, interior feasibility and global optimality of the
  closed-form Lagrange allocation, existence of both `0.745` decoupled policies
  (`exists_decoupled_policies_benchmarkUniform`, `exists_decoupled_policies_sup_benchmarkUniform`),
  finite-`n` $O(1 / n^2)$ exact approximation-cost bounds (`benchmarkUniform_approxCost_le`), and
  $O(1 / n)$ approximation-cost convergence (`tendsto_benchmarkUniform_approxCost_atTop_zero`,
  `exists_tendsto_benchmarkUniform_approxCost_atTop_zero`).

## Module Map

- **Supporting optimal-stopping library (`PaperLib/Probability/OptimalStopping/`)**:
  - `ProphetCascade.lean`: discrete power-cascade sequence $(z_{n,m})$, continuation probabilities
    $r_{n,k} \in [0, 1)$, pointwise kernel bound, and backward dynamic-programming lower bound for
    the $149 / 200 = 0.745$ i.i.d. prophet inequality.
  - `ProphetInequality.lean`: finite-horizon i.i.d. prophet inequalities for both deterministic
    dynamic-programming / quantile thresholds (`iid_prophet_inequality_threshold`,
    `iid_prophet_inequality_quantile_threshold`) and Snell-envelope optimal stopping
    (`iid_prophet_inequality`).
- **Paper formalization (`Papers/arxiv_2402_02059/`)**:
  - `Papers/arxiv_2402_02059.lean`: top-level umbrella importing all paper modules.
  - `Papers/arxiv_2402_02059/Defs.lean`: Section II multi-sequence i.i.d. probability model
    (`IsMultiSeqModel`), sequential observation filtrations (`obsFiltration`), admissible policies
    (`IsAdmissiblePolicy`), policy reward (`policyReward`), joint supremum (`jointOptValue`), and
    decoupled budget sets (`BudgetSet`, `ZeroBudgetSet`, `seqPrefixMax`, `seqMaxReward`,
    `decoupledMaxSum`).
  - `Papers/arxiv_2402_02059/Schedule.lean`: Section III deterministic McNaughton wraparound
    schedule (`roundRobinSchedule`), subsequence extraction (`subseqProcess`), and lifting of
    single-sequence stopping rules to admissible joint policies.
  - `Papers/arxiv_2402_02059/Decoupling.lean`: Section II–III single-sequence optimal stopping
    (`exists_singleSeq_optStopping_ge`), decoupling lower bounds for both Single-DP and
    PI-thresholding (`exists_decoupledSingleDpPolicy_ge`, `exists_decoupledPiThresholdPolicy_ge`,
    `iidProphetRatio_mul_decoupledMaxSum_le_jointOptValue`), Single-DP dominance over
    PI-thresholding (`policyReward_decoupledPiThreshold_le_decoupledSingleDp`),
    deterministic-schedule upper bound (`policyReward_le_decoupledMaxSum_of_constSamplingRule`), and
    repaired Theorem III.1 (`decoupling_approx_ratio_singleDp_of_constSamplingRule`,
    `decoupling_approx_ratio_piThreshold_of_constSamplingRule`,
    `decoupling_approx_ratio_singleDp_sup_of_constSamplingRule`,
    `decoupling_approx_ratio_piThreshold_sup_of_constSamplingRule`,
    `decoupling_approx_ratio_singleDp_of_isMaxOn`,
    `decoupling_approx_ratio_piThreshold_of_isMaxOn`).
  - `Papers/arxiv_2402_02059/Maximization.lean`: Section IV continuous relaxation $\mathbf{P_2}$ on
    the capped simplex `domainD`, localized integer rounding subproblem $\mathbf{P_3}$,
    existence of optima, interior Lipschitz approximation-cost bound $C \le Q \cdot e$
    (`approxCost_le_maxGradNormOn_mul_err`, Theorem IV.1), and $O(1 / n)$ convergence as
    $n \to \infty$ (`tendsto_approxCost_atTop_zero`).
  - `Papers/arxiv_2402_02059/Examples.lean`: Section IV.C uniform-density solution and variance
    monotonicity (`uniformOptimalC_mono_variance`), Section IV.D Blom-approximated Gaussian
    solution (`gaussianOptimalC_mono_variance`, `exists_gaussianOptimalC_distinct_witness`),
    zero-anchored uniform global differentiability witness (`exists_zeroUniform_approxCost_bound`),
    and Section V three-sequence uniform benchmark (`exists_decoupled_policies_benchmarkUniform`,
    `exists_decoupled_policies_sup_benchmarkUniform`, `benchmarkUniform_approxCost_le`,
    `exists_tendsto_benchmarkUniform_approxCost_atTop_zero`).
  - `Papers/arxiv_2402_02059/Errata.lean`: machine-checked counterexamples and sharp repairs for
    Section III (`M = 2, n = 3, K = 1`, `not_jointOptValue_le_decoupledMaxSum`,
    `not_le_decoupledMaxSum_counterexample`, `jointOptValue_ne_decoupledMaxSum_counterexample`),
    Section IV.B (`c_i = 0` boundary discontinuity `not_continuousWithinAt_objG_domainD`,
    `not_tendsto_maxGradNorm_div_zeroUniform`, and `zeroUniform_smooth_and_not_tendsto`), and
    Section IV.D (Eq. `(33)` and Eq. `(34)`).
  - `Papers/arxiv_2402_02059/ErrataAdaptive.lean`: larger-gap `M = 3, n = 6, K = 1` adaptive
    counterexample to the Section III decoupled upper bound.
  - `Papers/arxiv_2402_02059/ErrataRatio.lean`: `M = 10, n = 100, K = 1` adaptive `Bernoulli(1/10)`
    counterexample refuting the headline `0.745` approximation ratio of Theorem III.1 against
    general adaptive policies (`not_decoupling_approx_ratio_of_adaptive`,
    `not_forall_decoupling_approx_ratio`, `not_le_decoupledMaxSum_10x100`,
    `iidProphetRatio_mul_jointOptValue_ne_decoupledMaxSum_10x100`).

## Source & Attribution

- **Title**: *Multiple sequences Prophet Inequality Under Observation Constraints*
- **Author(s)**: Aristomenis Tsopelakos, Olgica Milenkovic
- **Copyright**: Copyright © 2024 Aristomenis Tsopelakos, Olgica Milenkovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.02059 (`arXiv:2402.02059v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
