# Topological Foundations of Reinforcement Learning (`arXiv:2410.03706v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **David Krame Kadurha**, *Topological Foundations of Reinforcement Learning*, `arXiv:2410.03706v1` (2024).

## Formalization Notes

The notes below record nine mathematical boundary conditions, parameter regimes, and statement clarifications identified while formalizing compiled Chapters 2–5 of David Krame Kadurha, *Topological Foundations of Reinforcement Learning* (`arXiv:2410.03706v1`). In `main.tex` (`aimsessay.cls`), `introduction.tex` compiles as Chapter 1, so `chapter1.tex`–`chapter4.tex` compile as Chapters 2–5 with `[subsection]` theorem numbering. For each item below, both the formal witness/counterexample to the unrestricted literal text and the sharp amended theorem are verified under standard Lean axioms.

---

### 1. Converse Direction of Iterated Fixed-Point Uniqueness

- **Source location (`arXiv:2410.03706v1`)**: Compiled Chapter 2, Proposition 2.2.2 (`chapter1.tex:184–194`).
- **Source statement**: For a nonempty set $X$, a self-mapping $f : X \to X$, and $n > 1$, Proposition 2.2.2 states the equivalence $\mathrm{Fix}(f^n) = \{x\} \iff \mathrm{Fix}(f) = \{x\}$ ("and reversely"). The proof in `chapter1.tex:188–194` establishes the forward implication $\mathrm{Fix}(f^n) = \{x\} \implies \mathrm{Fix}(f) = \{x\}$.
- **Note**: For a general mapping $f : X \to X$ and $n > 1$, the reverse implication $\mathrm{Fix}(f) = \{x\} \implies \mathrm{Fix}(f^n) = \{x\}$ need not hold when $f$ admits nontrivial periodic points of period dividing $n$. On $X = \mathbb{R}$, the reflection $f(t) = -t$ has $\mathrm{Fix}(f) = \{0\}$, whereas $f^2 = \mathrm{id}_{\mathbb{R}}$ has $\mathrm{Fix}(f^2) = \mathbb{R} \neq \{0\}$ (in particular, $1 \in \mathrm{Fix}(f^2)$).
- **Lean counterexample**: `Papers.arxiv_2410_03706.fixedPoints_neg_real`, `Papers.arxiv_2410_03706.one_mem_fixedPoints_neg_iterate_two`, `Papers.arxiv_2410_03706.fixedPoints_neg_iterate_two_ne_singleton_zero`, and `Papers.arxiv_2410_03706.not_fixedPoints_neg_iterate_two_iff` in `Papers/arxiv_2410_03706/ContractionMappings.lean`.
- **Amended Lean statements**:
  - Forward implication (unconditional for all $n \in \mathbb{N}$): `Papers.arxiv_2410_03706.fixedPoints_eq_singleton_of_iterate` and `Papers.arxiv_2410_03706.existsUnique_isFixedPt_of_iterate` in `Papers/arxiv_2410_03706/ContractionMappings.lean`.
  - Exact bidirectional characterization ($\mathrm{Fix}(f^n) = \{x\} \iff \mathrm{Fix}(f) = \{x\} \land \forall y,\; f^n(y) = y \to f(y) = y$) and unconditional equivalence for contractive/contraction mappings: `Papers.arxiv_2410_03706.fixedPoints_iterate_eq_singleton_iff`, `Papers.arxiv_2410_03706.IsContractive.fixedPoints_iterate_eq_singleton_iff`, and `Papers.arxiv_2410_03706.fixedPoints_iterate_eq_singleton_iff_of_contractingWith` in `Papers/arxiv_2410_03706/ContractionMappings.lean`.

---

### 2. Local Lipschitz Hypothesis in the Open-Domain Picard–Lindelöf Statement

- **Source location (`arXiv:2410.03706v1`)**: Compiled Chapter 2, Theorem 2.3.1 (*Picard-Lindelof Theorem*, `chapter1.tex:262–270`).
- **Source statement**: Theorem 2.3.1 states that if $D \subset \mathbb{R} \times \mathbb{R}^n$ is open, $F : D \to \mathbb{R}^n$ is continuous, and $(x_0, \mathbf{y}_0) \in D$, then the initial value problem $\mathbf{y}'(x) = F(x, \mathbf{y}(x))$, $\mathbf{y}(x_0) = \mathbf{y}_0$ has a unique solution on closed intervals $I = [x_0 - \varepsilon, x_0 + \varepsilon]$ with $\varepsilon > 0$.
- **Note**: Continuity of $F$ alone ensures local existence in finite dimensions (Peano's theorem) but does not guarantee uniqueness without local Lipschitz continuity in the state variable $\mathbf{y}$ (included in Proposition 2.3.2 immediately afterward). For $n = 1$, $D = \mathbb{R} \times \mathbb{R}$, $(x_0, y_0) = (0, 0)$, and $F(x, y) = 2\sqrt{|y|}$, $F$ is continuous on all of $D$, yet for every $\varepsilon > 0$ both $y_1(x) = 0$ and $y_2(x) = \max(x, 0)^2$ satisfy $y'(x) = F(x, y(x))$ on $\mathbb{R}$ with $y(0) = 0$ while $y_2(\varepsilon) = \varepsilon^2 \neq 0 = y_1(\varepsilon)$.
- **Lean counterexample**: `Papers.arxiv_2410_03706.continuous_uncurry_peanoField`, `Papers.arxiv_2410_03706.hasDerivAt_peanoBranch`, and `Papers.arxiv_2410_03706.peanoBranch_ne_zero_on_Icc` in `Papers/arxiv_2410_03706/PicardOde.lean`.
- **Amended Lean statement**: `Papers.arxiv_2410_03706.picard_lindelof_open_domain` in `Papers/arxiv_2410_03706/PicardOde.lean` (adding local Lipschitz continuity in $\mathbf{y}$ around $(x_0, \mathbf{y}_0)$).

---

### 3. Strict Contraction Bound $hL < 1$ in Proposition 2.3.2 and Example 2.3.3 on $[0, 4]$

- **Source location (`arXiv:2410.03706v1`)**: Compiled Chapter 2, Proposition 2.3.2 (`chapter1.tex:272–316`) and Example 2.3.3 (`chapter1.tex:317–331`).
- **Source statement**: Assumption 3 of Proposition 2.3.2 (`chapter1.tex:280`) writes $0 < h \le a$, $hc \le b$, and $hL \le 1$, while the proof (`chapter1.tex:314`) invokes $k := hL < 1$ to conclude that the Picard integral operator $T$ is a contraction on the closed supremum-norm ball and to deduce the Banach error bounds with denominator $1 - k$ in (iii) (`chapter1.tex:288–290`). Example 2.3.3 then solves $x'(t) = \frac{1}{2}x(t) - t$, $x(0) = 0$ by Picard iteration on $[0, 4]$ referencing Proposition 2.3.2.
- **Note**:
  - At the boundary $k = hL = 1$, the single-step Picard operator $T$ on the closed supremum-norm ball need not be a contraction (and $1 - k = 0$ in (iii)): for $x_0 = y_0 = 0$, $a = b = c = L = h = 1$, and $F(x, y) = y$, the constant functions $g_1 \equiv 1$ and $g_2 \equiv 0$ satisfy $\|T g_1 - T g_2\|_\infty = \sup_{x \in [-1, 1]} |x| = 1 = \|g_1 - g_2\|_\infty$.
  - In Example 2.3.3 on $[0, 4]$, $L = \frac{1}{2}$ and $h = 4$ (from $t_0 = 0$ rightward) give $hL = 2 > 1$: $\|T(1) - T(0)\|_\infty = 2 > 1 = \|1 - 0\|_\infty$, so the single-step operator $T$ is not contractive in $\|\cdot\|_\infty$ on $[0, 4]$. Global convergence still holds because $|(T^{[n]} g)(t) - (T^{[n]} g_1)(t)| \le \frac{(t/2)^n}{n!}\|g - g_1\|_\infty$, making $T^{[4]}$ a $(2/3)$-contraction on $C([0, 4], \mathbb{R})$.
- **Lean counterexamples**: `Papers.arxiv_2410_03706.not_contractingWith_picardBallOp_boundary` and `Papers.arxiv_2410_03706.not_isContractive_exampleOdePicardOp` in `Papers/arxiv_2410_03706/PicardOde.lean`.
- **Amended Lean statements**: `Papers.arxiv_2410_03706.dist_picardBallOp_le_mul`, `Papers.arxiv_2410_03706.contractingWith_picardBallOp`, `Papers.arxiv_2410_03706.picard_ball_convergence_and_uniqueness`, `Papers.arxiv_2410_03706.abs_iterate_exampleOdePicardOp_sub_le`, `Papers.arxiv_2410_03706.contractingWith_iterate_four_exampleOdePicardOp`, and `Papers.arxiv_2410_03706.tendsto_iterate_exampleOdePicardOp` in `Papers/arxiv_2410_03706/PicardOde.lean`.

---

### 4. Mechanism of Bellman Optimality Non-Uniqueness in Infinite MDPs

- **Source location (`arXiv:2410.03706v1`)**: Compiled Chapter 3, Section 3.2 (`chapter2.tex:180`).
- **Source statement**: Section 3.2 states that "in the case of infinite MDPs, the Bellman optimality equation may not have a unique solution because infinite MDPs can have multiple optimal policies that lead to the same value function."
- **Note**: Even when an MDP has multiple optimal policies sharing the optimal value function $v_*$ (which also happens on finite MDPs), all optimal policies induce the same unique value function $v_*$. Moreover, even on arbitrary (possibly countably infinite) state spaces $\mathcal{S}$ with bounded rewards and $\gamma \in [0, 1)$, the Bellman optimality equation still admits a unique **bounded** solution in $\ell^\infty(\mathcal{S}, \mathbb{R})$. Non-uniqueness of solutions in infinite-state MDPs occurs only when **unbounded** candidate functions are permitted: on $\mathcal{S} = \mathbb{N}$ with deterministic shift $s \mapsto s + 1$, reward $r = 0$, and $\gamma = 1/2$, both $v_1 \equiv 0$ and $v_2(n) = 2^n$ solve the Bellman optimality equation.
- **Lean witness & uniqueness proof**: `Papers.arxiv_2410_03706.exists_unbounded_bellman_opt_nonunique_nat` (in `Papers/arxiv_2410_03706/MarkovDecisionProcess.lean`) and `Papers.arxiv_2410_03706.boundedBellmanOptVFixedPoint_unique` (on `BoundedRealFn S` for arbitrary `S`, in `Papers/arxiv_2410_03706/BellmanContractionOperators.lean`).

---

### 5. Step-Size Factor $\lambda$ in TD(0) Algorithm 4

- **Source location (`arXiv:2410.03706v1`)**: Compiled Chapter 3, Section 3.3.3, Algorithm 4 (*Temporal Difference TD(0)*) line 9 (`chapter2.tex:440, 452`), compared with Equation (3.3.5) (`chapter2.tex:432`).
- **Source statement**: Algorithm 4 declares step size $\lambda$ among its inputs (`chapter2.tex:440`), and Equation (3.3.5) gives $v_\pi(S_t) \leftarrow v_\pi(S_t) + \lambda(\delta_t - v_\pi(S_t))$, whereas line 9 (`chapter2.tex:452`) omits $\lambda$ and writes $v_\pi(S_t) \leftarrow v_\pi(S_t) + (\delta_t - v_\pi(S_t))$.
- **Note**: Omitting $\lambda$ corresponds to unit step size $\lambda = 1$ (direct replacement by the bootstrap target $\delta_t$) rather than the general step-size update of Equation (3.3.5).
- **Lean formalizations**: `Papers.arxiv_2410_03706.tdZeroUpdate` (general `stepSize`) and `Papers.arxiv_2410_03706.tdZeroUpdate_one` ($\lambda = 1$ reduction) in `Papers/arxiv_2410_03706/MonteCarloTD.lean`.

---

### 6. Monotonicity Condition $f_0 \le \mathcal{T}^* f_0$ for Value Iteration

- **Source location (`arXiv:2410.03706v1`)**: Compiled Chapter 4, Section 4.2 (`chapter3.tex:100–101`).
- **Source statement**: The text asserts that for any starting function $f_0 \in \mathcal{V}$, the fixed point of $\mathcal{T}^*$ is obtained from $f_{n+1} = \mathcal{T}^* f_n$ and adds "(in fact, this sequence is monotonically increasing by our definition of the problem)".
- **Note**: Pointwise monotonicity of $n \mapsto (\mathcal{T}^*_v)^{[n]} f_0$ holds whenever $f_0 \le \mathcal{T}^*_v f_0$ (e.g., if $r \ge 0$ and $f_0 \le 0$), but does not hold for an arbitrary initialization $f_0 \in \mathcal{V}$. On a two-state MDP with $r = 0$, $\gamma = 1/2$, and $f_0 \equiv 1$, one obtains $(\mathcal{T}^*_v)^1 f_0 \equiv 1/2 < 1 = (\mathcal{T}^*_v)^0 f_0$.
- **Lean counterexample**: `Papers.arxiv_2410_03706.not_monotone_iterate_bellmanOptVOp_unconditional` in `Papers/arxiv_2410_03706/BellmanContractionOperators.lean`.
- **Amended Lean statement**: `Papers.arxiv_2410_03706.monotone_iterate_bellmanOptVOp_of_le` in `Papers/arxiv_2410_03706/BellmanContractionOperators.lean`.

---

### 7. Parameter Dependence of Contraction for the Modified Robust Stochastic Operator $\mathcal{T}_a(\beta)$

- **Source location (`arXiv:2410.03706v1`)**: Compiled Chapter 5, Section 5.1.3, Equation (5.1.6) and Proposition 5.1.4 with its proof (`chapter4.tex:70–85`).
- **Source statement**: Equation (5.1.6) defines the modified robust stochastic operator $\mathcal{T}_a(\beta)$, Proposition 5.1.4 states that $\mathcal{T}_a$ is not a contraction mapping, and the concluding line of its proof (`chapter4.tex:84`) remarks that "whatever $\beta$ will be, there exist situations where the operator $\mathcal{T}_a$ is not a contraction."
- **Note**: While $\mathcal{T}_a(\beta)$ fails to be a supremum-norm contraction on every finite MDP with $|\mathcal{S}| \ge 1$ and $|\mathcal{A}| \ge 2$ whenever $|\beta| \ge 1$ (and can also fail to be a contraction for $\beta \in [0, 1)$ when $\gamma + \beta > 1$, e.g. at $\gamma = \beta = 3/4$), it is not non-contractive for *every* real $\beta$: since $\|A_\pi u - A_\pi v\|_\infty \le 2\|u - v\|_\infty$, whenever $\gamma \in [0, 1)$ and $\gamma + 2|\beta| < 1$ (including $\beta = 0$, where $\mathcal{T}_a(0) = \mathcal{T}^\pi_Q$), $\mathcal{T}_a(\beta)$ is a $(\gamma + 2|\beta|)$-contraction for every MDP $(P, r, \gamma)$ and policy $\pi$.
- **Lean contraction theorem**: `Papers.arxiv_2410_03706.isNormContraction_modifiedRobustOp` in `Papers/arxiv_2410_03706/ConsistentAndRobustOperators.lean`.
- **Amended non-contraction theorems**: `Papers.arxiv_2410_03706.not_exists_isNormContraction_modifiedRobustOp_of_le_abs` (universal non-contraction for $|\beta| \ge 1$ on `[Nonempty S] [Nontrivial A]`), `Papers.arxiv_2410_03706.not_forall_exists_isNormContraction_modifiedRobustOp`, and `Papers.arxiv_2410_03706.exists_not_isNormContraction_and_wellBehaving_fin_two` (non-contraction witness inside $\beta \in [0, 1)$ at $\gamma = \beta = 3/4$) in `Papers/arxiv_2410_03706/ConsistentAndRobustOperators.lean`.

---

### 8. Range $\beta \in [0, 1)$ for Optimality Preservation and Gap Increasing in Proposition 5.1.7

- **Source location (`arXiv:2410.03706v1`)**: Compiled Chapter 5, Section 5.1.3, Definition 5.1.5 (*Optimality preservation*), Definition 5.1.6 (*Gap increasing*), and Proposition 5.1.7 (`chapter4.tex:73, 88–142`).
- **Source statement**: With $\beta \in \mathbb{R}$ unrestricted at this point (`chapter4.tex:73`: "The coefficient $\beta$ is any real now"), Proposition 5.1.7 claims that $\mathcal{T}_a(\beta)$ satisfies both Definition 5.1.5 (optimality preservation) and Definition 5.1.6 (gap increasing).
- **Note**: For every $|\beta| < 1$, the iterates of $\mathcal{T}_a(\beta)$ satisfy $V_\pi(\mathcal{T}_a(\beta)^k Q_0) = V_\pi((\mathcal{T}^\pi_Q)^k Q_0) \to v_\pi$ and converge from every $Q_0 \in \mathcal{Q}$ to $q_{a,\beta}^*(s, a) = v_\pi(s) + \frac{q_\pi(s, a) - v_\pi(s)}{1 - \beta}$, so the asymptotic advantage gap scales by $\frac{1}{1 - \beta}$:
  - When $\beta \in [0, 1)$, $\frac{1}{1 - \beta} \ge 1 > 0$, so both optimality preservation and gap increasing hold unconditionally (even when $\mathcal{T}_a(\beta)$ is not a contraction, e.g. at $\gamma = \beta = 3/4$).
  - When $\beta < 0$ (e.g. $\beta = -1/2 \in (-1, 0)$, where all iterate trajectories still converge), $0 < \frac{1}{1 - \beta} = \frac{2}{3} < 1$, strictly shrinking every nonzero asymptotic action gap and violating Definition 5.1.6.
  - When $\beta > 1$ (e.g. $\beta = 3$, evaluated along the convergent stationary initialization $Q_0 = q_{a,3}^*$), $\frac{1}{1 - \beta} = -\frac{1}{2} < 0$, reversing the sign of negative advantages ($L_b = -1 < 0$ while $L_a = +1/2 > 0$) and shrinking their magnitude ($|L_a| = 1/2 < 1 = |L_b|$).
- **Lean counterexamples**: `Papers.arxiv_2410_03706.exists_neg_beta_not_isGapIncreasing_fin_two` ($\beta = -1/2$) and `Papers.arxiv_2410_03706.exists_gt_one_beta_stationary_sign_flip_fin_two` ($\beta = 3$) in `Papers/arxiv_2410_03706/ConsistentAndRobustOperators.lean`.
- **Amended Lean statements**: `Papers.arxiv_2410_03706.isOptimalityPreserving_modifiedRobustOp`, `Papers.arxiv_2410_03706.eventually_lt_policyStateAvg_iterate_modifiedRobustOp`, `Papers.arxiv_2410_03706.exists_eventually_lt_policyStateAvg_iterate_modifiedRobustOp_fin_two`, `Papers.arxiv_2410_03706.isGapIncreasing_modifiedRobustOp`, and `Papers.arxiv_2410_03706.exists_not_isNormContraction_and_wellBehaving_fin_two` in `Papers/arxiv_2410_03706/ConsistentAndRobustOperators.lean`.

---

### 9. Iteration Index $j \ge 2$ in Example 5.1.9

- **Source location (`arXiv:2410.03706v1`)**: Compiled Chapter 5, Section 5.1.3, Equation (5.1.10) and Example 5.1.9 (`chapter4.tex:178–199`).
- **Source statement**: Equation (5.1.10) indexes iterations by $j \ge 1$ ($\sum_{j=1}^\infty \beta_{i,j} < \infty$ and $\beta_{i,j} \to 0$ as $i \to \infty$ with $j$ fixed), and Example 5.1.9 defines $\beta_{k,j} = \frac{1}{j^{k+1}}$ as fulfilling both conditions.
- **Note**: For every $k \ge 1$, the series $\sum_{j=1}^\infty \frac{1}{j^{k+1}}$ converges, and for every fixed $j \ge 2$, $\lim_{k \to \infty} \frac{1}{j^{k+1}} = 0$. At the initial index $j = 1$, however, $\beta_{k,1} = \frac{1}{1^{k+1}} = 1$ for all $k \in \mathbb{N}$, which converges to $1 \neq 0$ as $k \to \infty$ (requiring $j \ge 2$, or shifting the base to $(j + 1)^{-(k+1)}$). Along a fixed operator $i \ge 0$, the step schedule $j \mapsto \beta_{i, j+1} = (j+1)^{-(i+1)}$ converges to $0$ as $j \to \infty$ and yields time-varying iterate convergence of $\mathcal{T}_a$ to $q_\pi$.
- **Lean counterexample**: `Papers.arxiv_2410_03706.powerBetaSchedule_one` and `Papers.arxiv_2410_03706.not_tendsto_powerBetaSchedule_one` in `Papers/arxiv_2410_03706/RobustSchedulesAndMonotoneOp.lean`.
- **Amended Lean statements**: `Papers.arxiv_2410_03706.summable_powerBetaSchedule` (for $k \ge 1$, summing over $j \ge 1$), `Papers.arxiv_2410_03706.tendsto_powerBetaSchedule_zero` (for $j \ge 2$), `Papers.arxiv_2410_03706.tendsto_modifiedRobustScheduleIter`, and `Papers.arxiv_2410_03706.tendsto_modifiedRobustScheduleIter_powerBetaSchedule` in `Papers/arxiv_2410_03706/RobustSchedulesAndMonotoneOp.lean`.

## Source & Attribution

- **Title**: *Topological Foundations of Reinforcement Learning*
- **Author(s)**: David Krame Kadurha
- **Copyright**: Copyright © 2024 David Krame Kadurha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03706 (`arXiv:2410.03706v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2410.03706v1`
- **Mathematical scope**: In `main.tex` (`aimsessay.cls`), `introduction.tex` compiles as Chapter 1, `chapter1.tex`–`chapter4.tex` compile as Chapters 2–5 (with `[subsection]` shared theorem numbering), and `conclusion.tex` compiles as Chapter 6. Every mathematical definition, example, proposition, theorem, algorithm, and operator construction across compiled Chapters 2–5 (`chapter1.tex`–`chapter4.tex:203`) is formalized in `namespace Papers.arxiv_2410_03706` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MetricSpace`, `PiLp`, `lp`, `UniformSpace.Completion`, `ODE.picard`, `IsPicardLindelof`, `PMF`, `TauCeti.Probability.markovChainLaw`, and `ProbabilityTheory` discounted MDP operators).
- **Empirical section outside formalization scope**: Compiled Section 5.2 (`chapter4.tex:204–241`, *Practical implementation and analysis*) reports empirical Python Q-learning curves on discretized OpenAI Gymnasium environments (MountainCar, CartPole, and Acrobot) and contains no mathematical statements or proofs. Chapters 1 and 6 (`introduction.tex` and `conclusion.tex`) are narrative overview and summary chapters.
- **Statement boundary notes**: Nine boundary conditions, parameter regimes, and hypothesis/notation clarifications identified during formalization (Proposition 2.2.2, Theorem 2.3.1, Proposition 2.3.2 & Example 2.3.3, Section 3.2 unbounded non-uniqueness, Algorithm 4 step size, Section 4.2 value-iteration monotonicity, and Propositions 5.1.4 & 5.1.7 and Example 5.1.9) are documented in `## Formalization Notes` alongside both compiling counterexamples and amended theorems.

## Chapter-to-Module Mapping

| Compiled Chapter & Section (`arXiv:2410.03706v1`) | Source `.tex` File | Lean Module | Highlights |
|:--- |:--- |:--- |:--- |
| Chapter 2, Section 2.1 | `chapter1.tex:1–174` | `Papers/arxiv_2410_03706/MetricBanachSpaces.lean` | Metric axioms (`IsMetricFn`), $(\mathbb{R}^n, d_p)$ via `PiLp` and Minkowski's inequality (`minkowski_sum_rpow_le`), $d_p \to d_\infty$ (`tendsto_lp_dist_infty`), bounded function space $B(S) = \ell^\infty(S, \mathbb{R})$ (`BoundedRealFn`), sequential convergence & limit uniqueness (`seq_limit_unique`), Cauchy completeness, uniform Cauchy characterization (`boundedRealFn_cauchySeq_iff_isUniformlyCauchy`), Banach completeness of $B(X)$, and metric completions (`isMetricCompletion_uniformSpaceCompletion`, `exists_isMetricCompletion`). |
| Chapter 2, Section 2.2 | `chapter1.tex:175–244` | `Papers/arxiv_2410_03706/ContractionMappings.lean` | Iterated fixed points (`fixedPoints_eq_singleton_of_iterate`, `fixedPoints_iterate_eq_singleton_iff`), reflection counterexample (`not_fixedPoints_neg_iterate_two_iff`), contraction hierarchy (`IsContractive`), and Banach Contraction Principle (`banach_contraction_principle`) with a priori (`apriori_dist_iterate_le`) and a posteriori (`aposteriori_dist_iterate_succ_le`) error bounds. |
| Chapter 2, Section 2.3 | `chapter1.tex:245–335` | `Papers/arxiv_2410_03706/PicardOde.lean` | ODE–Volterra equivalence (`ivp_hasDerivWithinAt_iff_picard_Icc`), open-domain Picard–Lindelöf (`picard_lindelof_open_domain`), Peano counterexample (`peanoBranch_ne_zero_on_Icc`), supremum-ball Picard iteration (`picard_ball_convergence_and_uniqueness`, $hL = 1$ boundary witness `not_contractingWith_picardBallOp_boundary`), and Example 2.3.3 on $[0, 4]$ (`not_isContractive_exampleOdePicardOp`, `abs_iterate_exampleOdePicardOp_sub_le`, `contractingWith_iterate_four_exampleOdePicardOp`, `tendsto_iterate_exampleOdePicardOp`). |
| Chapter 3, Sections 3.1–3.2 (defs) | `chapter2.tex:5–183` | `Papers/arxiv_2410_03706/MdpDefs.lean` | Markov chain kernels (`MarkovChainKernel`), 5-tuple `MDP`, deterministic/stochastic/non-stationary policies, joint state-reward environment dynamics $p(s', r \mid s, a)$ (`envToMDP`), value functions (`stateValueFn`, `actionValueFn`), policy preorder (`PolicyLe`), and optimal value functions/policy (`optimalStateValueFn`, `optimalActionValueFn`, `optimalPolicy`). |
| Chapter 3, Sections 3.1–3.2 (theorems) | `chapter2.tex:91–183` | `Papers/arxiv_2410_03706/MarkovDecisionProcess.lean` | Infinite-horizon discounted returns (`discountedReturn`), `TauCeti.Probability.markovChainLaw` trajectory return identities (`stateValueFn_eq_integral_markovChainLaw_tsum`), Bellman consistency & uniqueness (`bellman_state_consistency`, `bellman_action_consistency`), Bellman optimality & finite uniqueness (`optimalStateValueFn_unique`, `optimalActionValueFn_unique`), and countably infinite unbounded Bellman non-uniqueness on $\mathbb{N}$ (`exists_unbounded_bellman_opt_nonunique_nat`). |
| Chapter 3, Section 3.3.1 | `chapter2.tex:193–340` | `Papers/arxiv_2410_03706/DynamicProgramming.lean` | Synchronous policy evaluation (`policyEvalIter`, `norm_policyEvalIter_sub_stateValueFn_le_of_step_lt`), Gauss–Seidel in-place sweep (`policyEvalInPlaceSweep`, `contractingWith_policyEvalInPlaceSweep`, loop residual bound `norm_policyEvalInPlaceIter_sub_stateValueFn_le_of_delta_lt`), greedy policy improvement (`improvedPolicy`, `policyLe_improvedPolicy`), policy iteration (`policyIter`), and value iteration (`valueIter`, `tendsto_valueIter`). |
| Chapter 3, Sections 3.3.2–3.3.3 | `chapter2.tex:342–513` | `Papers/arxiv_2410_03706/MonteCarloTD.lean` | Incremental Monte Carlo sample-mean identity (`mcIncrementalUpdate_sampleMean`), first-visit MC episode fold (`mcFirstVisitEval`, `mcFirstVisitEval_invariant`, `mcFirstVisitEval_visits_eq_count`), TD(0) updates (`tdZeroUpdate`, unit step-size `tdZeroUpdate_one`), $n$-step TD telescoping identity (`nStepTDTarget_sub_eq_sum_tdError`), $\varepsilon$-greedy policies (`epsGreedyPolicy`), SARSA (`expectedSarsaPointUpdate_eq_self_iff_eq_actionValueFn`), and Q-learning (`expectedQLearningPointUpdate_eq_self_iff_eq_optimalActionValueFn`). |
| Chapter 4, Sections 4.1–4.2 | `chapter3.tex:1–136` | `Papers/arxiv_2410_03706/BellmanContractionOperators.lean` | Normed-space $\gamma$-contractions (`IsNormContraction`) and refined Banach Contraction Principle, supremum-norm formulas on $\mathcal{V}$ and $\mathcal{Q}$, Bellman optimality operators $\mathcal{T}^*_v$ and $\mathcal{T}^*_Q$ (`bellmanOptVOp`, `bellmanOptQOp`), infinite-state `BoundedRealFn S` contraction & uniqueness (`boundedBellmanOptVOp`, `boundedBellmanOptVFixedPoint_unique`), and conditional value-iteration monotonicity (`monotone_iterate_bellmanOptVOp_of_le`, `not_monotone_iterate_bellmanOptVOp_unconditional`). |
| Chapter 4, Sections 4.3–4.4 | `chapter3.tex:137–215` | `Papers/arxiv_2410_03706/BellmanExpectationIteration.lean` | Bellman expectation operators $\mathcal{T}^\pi_v$ and $\mathcal{T}^\pi_Q$ (`bellmanExpVOp`, `bellmanExpQOp`), bridges to Chapter 3 value functions, operator policy evaluation (`policyEvalVIterate`, `policyEvalQIterate`), finite-step convergence of policy iteration (`bellmanExpVFixedPoint_iterate_greedyImprovePolicy_eq_opt`), and two-state MDP non-vacuity benchmarks (`exists_bellmanOptFixedPoints_fin_two`). |
| Chapter 5, Subsections 5.1.1–5.1.3 | `chapter4.tex:1–144` | `Papers/arxiv_2410_03706/ConsistentAndRobustOperators.lean` | Consistent Bellman Operator $\mathcal{T}_c$ (`isNormContraction_consistentBellmanOp`, `consistentBellmanFixedPoint_le_bellmanOptQFixedPoint`), advantage operator $A_\pi$ and Modified Robust Stochastic Operator $\mathcal{T}_a(\beta)$ (`modifiedRobustOp`), non-contraction vs $(\gamma + 2|\beta|)$-contraction regimes, iterate convergence for $|\beta| < 1$ (`tendsto_iterate_modifiedRobustOp`), optimality preservation and gap increasing for $\beta \in [0, 1)$, and `Fin 2` witnesses (`exists_eventually_lt_policyStateAvg_iterate_modifiedRobustOp_fin_two`, `exists_neg_beta_not_isGapIncreasing_fin_two`, `exists_gt_one_beta_stationary_sign_flip_fin_two`). |
| Chapter 5, Subsection 5.1.3 | `chapter4.tex:145–203` | `Papers/arxiv_2410_03706/RobustSchedulesAndMonotoneOp.lean` | Bounded linear operator $\mathcal{T}_{\mathrm{small}}$ (`smallBellmanQOp`), boundedness and Lipschitz continuity of $\mathcal{T}_a(\beta)$, schedule conditions and time-varying convergence (`modifiedRobustScheduleIter`, `tendsto_modifiedRobustScheduleIter`), Example 5.1.9 inverse-power schedules (`powerBetaSchedule`, `tendsto_modifiedRobustScheduleIter_powerBetaSchedule`), and the abstract monotone policy-contraction principle (`monotonePolicyOp`, `monotoneOptOp`, `monotonePolicyFixedPoint_greedyAction_eq`) instantiated via `bellmanActionFamily`. |
