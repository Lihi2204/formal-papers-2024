# Formalization of `arXiv:2405.20500v1` — *Hybrid Reinforcement Learning Framework for Mixed-Variable Problems*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered when formalizing
`arXiv:2405.20500v1` (Haoyan Zhai, Qianli Hu, and Jiangning Chen, *Hybrid Reinforcement Learning
Framework for Mixed-Variable Problems*).

Routine formalization conventions — including 0-based finite indexing (`Fin n`), explicit
nonemptiness and positivity guards, and the pseudocode notation in Algorithm 1 (*Hybrid RL
Optimizer*), where the cached reward is modeled via the Section 3.2.2 reward equation
$R_t(A_t) = \max_s f(A_t, X_s)$ (`Papers.arxiv_2405_20500.Optimization.cachedBestReward`,
maximizing over all evaluated points in `Cache[A_t]`, cf.
`Papers.arxiv_2405_20500.Optimization.left_lt_cachedBestReward_pair` and
`Papers.arxiv_2405_20500.Optimization.right_lt_cachedBestReward_pair`) and the stopping window
tracks `m` appearances in the last `T` iterations
(`Papers.arxiv_2405_20500.Optimization.appearsAtLeastInLast`) — are handled directly in the Lean
definitions.

---

### 1. Outer Summation Limit and Continuous Perturbation in the Shekel Benchmark (Section 4.2.1, Item 1)

- **Source location**: `arXiv:2405.20500v1`, Section 4.2.1, Item 1 (*Shekel Function*, $f_1$).
- **Printed statement**:
  The displayed definition of $f_1$ writes
  $$f_1(x_1, x_2, x_3, x_4) = \sum_{i=1}^4 \left(c_i + \sum_{j=1}^4 (x_j - a_{ji})^2\right)^{-1},$$
  immediately followed by the 10-element vector $C = (c_1, \dots, c_{10}) = \frac{1}{10}(1, 2, 2,
  4, 4, 6, 3, 7, 5, 5)$, the $4 \times 10$ matrix $A = (a_{ji})$, and the statement: *"This
  function has 10 local maximums and the global maximum is around $10.536283726219603$ at
  $(4,4,4,4)$, and the searching region is
  $\{0,1,2,3,4,5,6,7,8,9,10\} \times \{0,1,2,3,4,5,6,7,8,9,10\} \times [0,10] \times [0,10]$."*
- **Mathematical note**:
  1. **Summation upper bound (`4` vs. `10`)**: With the printed upper limit $\sum_{i=1}^4$
     (`Papers.arxiv_2405_20500.Optimization.shekelFour`), only the first four columns of $A$ and
     entries of $C$ contribute. At $(4, 4, 4, 4)$,
     $f_1^{(4)}(4, 4, 4, 4) = 48139145 / 4764282 \approx 10.104176243$, and in fact
     $f_1^{(4)}(x) < 10.2$ for every $x \in \mathbb{R}^4$, so the 4-term sum remains more than
     $0.33$ below $10.536283726219603$ everywhere on $\mathbb{R}^4$. Using the standard 10-term
     Shekel sum $\sum_{i=1}^{10}$ (`Papers.arxiv_2405_20500.Optimization.shekelTen`) incorporates
     all 10 specified local centers and evaluates at $(4, 4, 4, 4)$ to
     $9403920121799828303 / 892527229349198157 \approx 10.536283726219603$, matching all 16 digits
     reported in Section 4.2.1.
  2. **Integer-lattice maximizer vs. mixed-domain continuous shift**: Consistent with the wording
     *"around $10.536283726219603$ at $(4,4,4,4)$"*, $(4, 4, 4, 4)$ is the strict unique global
     maximizer of $f_1^{(10)}$ over the integer lattice $\mathbb{Z}^4$. On the mixed-variable
     domain $\{0, \dots, 10\}^2 \times [0, 10]^2$, however, the secondary terms $i = 2, \dots, 10$
     exert a small nonzero gradient at $(4, 4, 4, 4)$ along the continuous coordinates $(x_3, x_4)$,
     so $(4, 4, 4, 4)$ is slightly exceeded inside $\{4\} \times \{4\} \times [0, 10]^2$ (for both
     $f_1^{(10)}$ and $f_1^{(4)}$), while every global maximizer on the mixed domain still uniquely
     selects discrete coordinates $(x_1^*, x_2^*) = (4, 4)$.
- **Compiling Lean counterexamples (`Papers/arxiv_2405_20500/ShekelBenchmark.lean`)**:
  - `Papers.arxiv_2405_20500.Optimization.shekelFour_const_four`,
    `Papers.arxiv_2405_20500.Optimization.shekelFour_lt_of_all`, and
    `Papers.arxiv_2405_20500.Optimization.abs_shekelFour_sub_reported_gt`: prove
    $f_1^{(4)}(4, 4, 4, 4) = 48139145 / 4764282$ and
    $\lvert f_1^{(4)}(x) - 10.536283726219603\rvert > 33 / 100$ for all $x \in \mathbb{R}^4$.
  - `Papers.arxiv_2405_20500.Optimization.shekelTen_const_four_lt_perturbed` and
    `Papers.arxiv_2405_20500.Optimization.not_isMaxOn_shekelTen_shekelSearchRegion_const_four`
    (plus `Papers.arxiv_2405_20500.Optimization.shekelFour_const_four_lt_perturbed` and
    `Papers.arxiv_2405_20500.Optimization.not_isMaxOn_shekelFour_shekelSearchRegion_const_four`):
    exhibit feasible points $(4, 4, 4.0007, 3.9995)$ and $(4, 4, 4.00006, 4.00006)$ in
    `shekelSearchRegion` strictly exceeding the value at $(4, 4, 4, 4)$.
- **Amended Lean statements (`Papers/arxiv_2405_20500/ShekelBenchmark.lean`)**:
  - `Papers.arxiv_2405_20500.Optimization.shekelTen`,
    `Papers.arxiv_2405_20500.Optimization.shekelTen_const_four`, and
    `Papers.arxiv_2405_20500.Optimization.abs_shekelTen_const_four_sub_reported_lt`: establish
    exact 16-digit agreement of the 10-term Shekel function at $(4, 4, 4, 4)$.
  - `Papers.arxiv_2405_20500.Optimization.shekelTen_lt_const_four_of_int_ne` and
    `Papers.arxiv_2405_20500.Optimization.isMaxOn_shekelTen_int_const_four`: prove $(4, 4, 4, 4)$
    is the strict unique global maximizer of `shekelTen` on $\mathbb{Z}^4$.
  - `Papers.arxiv_2405_20500.Optimization.exists_isMaxOn_shekelTen_shekelSearchRegion` and
    `Papers.arxiv_2405_20500.Optimization.eq_four_of_isMaxOn_shekelTen_shekelSearchRegion`: prove
    global maximum attainment on `shekelSearchRegion`, unique optimal discrete coordinates
    $(x^*_0, x^*_1) = (4, 4)$, tight localization $(x^*_2 - 4)^2 + (x^*_3 - 4)^2 < 1 / 2500$, and
    the value bounds $f_1^{(10)}(4, 4, 4, 4) < f_1^{(10)}(x^*) < 10.544$.

---

### 2. Omitted Equality Sign in the Softmax Action-Selection Formula (Section 3.2.1)

- **Source location**: `arXiv:2405.20500v1`, Section 3.2.1, Softmax policy equation.
- **Printed statement**:
  $$\mathrm{Pr}\{A_t = a\}\frac{\exp(H_t(a))}{\sum_{b=1}^n \exp(H_t(b))} = \pi_t(a).$$
- **Mathematical note**:
  An equality sign between $\mathrm{Pr}\{A_t = a\}$ and the Softmax ratio is omitted
  typographically; the text immediately following specifies that $\pi_t(a)$ is the probability of
  taking action $a$ at time $t$ ($\mathrm{Pr}\{A_t = a\} = \pi_t(a)$). If the juxtaposition on the
  left-hand side is read literally as multiplication, then since
  $0 < \exp(H_t(a)) / \sum_{b=1}^n \exp(H_t(b)) < 1$ whenever the discrete action space has at
  least two actions ($n \ge 2$), the relation $\pi_t(a) \cdot \mathrm{softmax}(H_t, a) = \pi_t(a)$
  forces $\pi_t(a) = 0$ for every action $a$, contradicting $\sum_{a=1}^n \pi_t(a) = 1$.
- **Compiling Lean counterexamples (`Papers/arxiv_2405_20500/GradientBandit.lean`)**:
  - `Papers.arxiv_2405_20500.Optimization.not_exists_pmf_mul_softmaxProb_eq_self` and
    `Papers.arxiv_2405_20500.Optimization.not_exists_pmf_mul_softmaxProb_eq_self_fin2`: prove on
    every finite action type `A` with `[Nontrivial A]` (and concretely on `Fin 2`) that no
    `p : PMF A` satisfies `(p a).toReal * softmaxProb H a = (p a).toReal` for all `a : A`.
- **Amended Lean statements (`Papers/arxiv_2405_20500/GradientBandit.lean`)**:
  - `Papers.arxiv_2405_20500.Optimization.softmaxProb`,
    `Papers.arxiv_2405_20500.Optimization.softmaxPolicy`,
    `Papers.arxiv_2405_20500.Optimization.softmaxProb_eq_exp_div_sum_exp`, and
    `Papers.arxiv_2405_20500.Optimization.toReal_softmaxPolicy_apply`: formalize the Softmax
    distribution $\mathrm{Pr}\{A_t = a\} = \pi_t(a) = \exp(H_t(a)) / \sum_b \exp(H_t(b))$ as a
    genuine probability mass function `PMF A`.

## Source & Attribution

- **Title**: *Hybrid Reinforcement Learning Framework for Mixed-Variable Problems*
- **Authors**: Haoyan Zhai (School of Mathematics, Georgia Institute of Technology), Qianli Hu (School of Mathematics, Georgia Institute of Technology), and Jiangning Chen (UKG AI, Ultimate Kronos Group)
- **Copyright**: Copyright © 2024 Haoyan Zhai, Qianli Hu, and Jiangning Chen, retained under the license below.
- **Source**: [https://arxiv.org/abs/2405.20500](https://arxiv.org/abs/2405.20500) (`arXiv:2405.20500v1`, submitted 2024-05-30).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2405_20500.lean` and `Papers/arxiv_2405_20500/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from the source preprint, translating its mixed-variable optimization formulation, Gradient Bandit Softmax policy and preference dynamics, Gaussian-process / Expected Improvement cached continuous optimization loop, synthetic benchmark functions, baseline discretization and rounding operators, and evaluation metrics into machine-checked Lean 4 theorems under standard Lean axioms. No endorsement by or affiliation with Haoyan Zhai, Qianli Hu, Jiangning Chen, Georgia Institute of Technology, or Ultimate Kronos Group is implied.

---

## Scope

- **Root umbrella**: `Papers/arxiv_2405_20500.lean` (`Papers.arxiv_2405_20500`), namespace `Papers.arxiv_2405_20500.Optimization`.
- **Mathematical scope**: Covers every formalizable mathematical definition, update equation, algorithm invariant, benchmark global-optimum characterization, baseline transformation, and statistical evaluation metric across Sections 3 and 4 of `arXiv:2405.20500v1`. Empirical Python execution traces, figure plots (Figures 1–4), and Kaggle Walmart XGBoost training/validation dataset runs are computational experiments rather than mathematical theorems; all underlying mathematical objectives (including the rescaled validation error objective $-\mathrm{MAE}/10^5$, 50-point rolling window averages, and multi-seed sample standard deviations) are formalized in full under standard Lean axioms.
- **Statement discrepancies**: Two typographical/statement discrepancies in `arXiv:2405.20500v1` (the outer summation limit $\sum_{i=1}^4$ vs. $\sum_{i=1}^{10}$ and continuous off-center shift in the Shekel benchmark of Section 4.2.1, Item 1, and an omitted `=` sign in the Softmax policy equation of Section 3.2.1) are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

---

## Section-to-Module Mapping

| Paper Section (`arXiv:2405.20500v1`) | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Sections 3.1 & 3.2.1 (Softmax policy equation and Gradient Bandit preference updates) | [`GradientBandit.lean`](Papers/arxiv_2405_20500/GradientBandit.lean) | Mixed-variable global maximization `IsMixedGlobalMaxOn` and bilevel fiber supremum decomposition `fiberSup`; Softmax bandit policy `softmaxPolicy` (`PMF A`) and `softmaxProb`, exploration bounds, shift invariance, and missing-`=` counterexample; inclusive running-average baseline `runningRewardAvg`; Gradient Bandit preference update `gradientBanditUpdate`, zero-sum trajectory invariant, action-probability reinforcement & `Fin 3` non-uniform sharpness witness, and exact Sutton–McAllester–Singh–Mansour policy-gradient ascent identities. |
| Section 3.2.2 & Algorithm 1 (*Hybrid RL Optimizer*, cached reward equation) | [`HybridOptimizer.lean`](Papers/arxiv_2405_20500/HybridOptimizer.lean) | Simple-kriging / Gaussian-process posterior mean and standard deviation (`gpPosteriorMean`, `gpPosteriorStd`), maximization Expected Improvement (`maxExpectedImprovement`, `gpMaxEIAcquisition`), 1D RBF Gram positive definiteness (`rbfKernel1D`), `n`-step continuous iteration `iterateContSteps`, monotonic per-action cached reward `cachedBestReward`, stateful `HybridOptimizerState` / `hybridRLStep` / `hybridRLRun` (zero-sum preferences, persistent Softmax support, `t * n` evaluation budget), `m`-in-last-`T` stopping criterion `appearsAtLeastInLast` with finite-candidate pigeonhole termination, and concrete `n = 3` instantiation on `compositionBench`. |
| Section 4.2.1, Item 1 (Shekel function $f_1$) | [`ShekelBenchmark.lean`](Papers/arxiv_2405_20500/ShekelBenchmark.lean) | Exact rational Shekel weights `shekelC` and center matrix `shekelA`, printed 4-term sum `shekelFour` (proved globally $< 10.2$ on $\mathbb{R}^4$) vs. repaired 10-term Shekel function `shekelTen` (matching $10.536283726219603$ at $(4, 4, 4, 4)$ within $10^{-15}$), strict integer-lattice uniqueness on $\mathbb{Z}^4$, continuous perturbation counterexamples on `shekelSearchRegion`, and repaired mixed-variable global optimum existence, unique discrete $(4, 4)$ selection, and tight localization. |
| Section 4.2.1, Items 2 & 3 (Composition function $f_2$ and Sine Permutation function $f_3$) | [`SyntheticBenchmarks.lean`](Papers/arxiv_2405_20500/SyntheticBenchmarks.lean) | Multivariate `rastrigin`, `sphere2`, and `ackley2` unique global minima at the origin; piecewise `compositionBench` (`f_2`) unique global maximum $20$ at $(2, 0, 0)$; two-variable `sinePermKernel`, 5-cycle permutations `permU`, `permV`, `permW` on $\{1, 4, 7, 10, 13\}$, and exact closed-form global maximum $(5 + \sqrt{26}) / 2$ of `sinePermBench` (`f_3`) with unique optimal discrete triple $(7, 13, 10)$ and $x^* = \sqrt{26} - 3$. |
| Sections 4.2, 4.2.2 & 4.3 (*Results*, Figures 2–4) | [`EvaluationMetrics.lean`](Papers/arxiv_2405_20500/EvaluationMetrics.lean) | Discretized Gradient Bandit action-space blowup (`|A| * m^d`) and strict suboptimality of `sinePermBench` on every finite rational grid (`irrational_sinePermOptX`); continuous box relaxation with metric-projection rounding `roundToIntIcc` and `nearestInFinset` (preserving global suprema with zero interior derivative); rescaled validation MAE objective `rescaledMAEObjective` ($-\mathrm{MAE}/10^5$) and exact minimizer equivalence; absolute optimality gap `absOptimalityGap`, 50-step rolling average `rollingWindowAvg` (Cesàro limit preservation), and multi-seed `runSampleStd` zero-dispersion characterization. |
