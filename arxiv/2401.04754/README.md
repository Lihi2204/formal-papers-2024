# Optimal Convergence Rate for Mirror Descent Methods with Special Time-Varying Step Sizes Rules

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, lemmas, convergence theorems,
complexity corollaries, and benchmark optimization problems of `arXiv:2401.04754` (first posted
January 2024; revised `2025-06-02`, updated `2025-06-04`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five mathematical statement clarifications identified while formalizing
`mainFullpaper.tex` (`arXiv:2401.04754`, revised `2025-06-02`, updated `2025-06-04`).
For each item, the formalization provides both a compiling Lean counterexample on genuine convex
carriers satisfying all standing assumptions of the preprint and the corresponding repaired
statement proved under standard Lean axioms.

---

### 1. Boundary Subgradient Norms under Assumption 4.1 in Corollaries 4.4 and 4.5

- **Compiled source location (`arXiv:2401.04754`)**: Section 4, Assumption 4.1 (lines 451–457),
  Corollary 4.4 (lines 655–694), and Corollary 4.5 (lines 698–721) of `mainFullpaper.tex`.
- **Mathematical note**: Assumption 4.1 assumes that $f$ and $h$ are proper, closed, and convex,
  $\mathrm{dom}(h) \subseteq \mathrm{int}(\mathrm{dom}(f))$, and $f$ is $M_f$-Lipschitz continuous
  on $\mathrm{dom}(h)$. In the proofs of Corollaries 4.4 and 4.5 (lines 674 and 713), the argument
  substitutes $\|\nabla f(x^k)\|_* \le M_f$ for arbitrary subgradients
  $\nabla f(x^k) \in \partial f(x^k)$ selected by Algorithm 2 at $x^k \in Q \subseteq \mathrm{dom}(h)$.
  While Lipschitz continuity of $f$ on $\mathrm{dom}(h)$ bounds constrained subgradients on
  $\mathrm{dom}(h)$, the full convex subdifferential $\partial f(x^k)$ of $f : \mathbf{E} \to (-\infty, \infty]$
  at a boundary point $x^k \in \partial(\mathrm{dom}(h)) \cap \mathrm{int}(\mathrm{dom}(f))$
  depends on the growth of $f$ outside $\mathrm{dom}(h)$ and can contain subgradients of arbitrarily
  large dual norm even when $f|_{\mathrm{dom}(h)}$ has Lipschitz constant $M_f$.
- **Lean counterexamples**:
  - `Papers.arxiv_2401_04754.corollary_mirror_m_0_C_unamended_counterexample`
    (`Papers/arxiv_2401_04754/CompositeMirror.lean`): on `EuclideanSpace ℝ (Fin 2)` with the
    Euclidean potential $\psi(x) = \frac{1}{2}\|x\|_2^2$ ($\sigma = 1$), $h$ the convex indicator
    of the compact triangle $\{x \in \mathbb{R}^2 : |x_0| \le x_1 \le 1\}$ ($h(x^1) = 0$,
    $x^* = 0$, $\theta = 1$), and a finite-everywhere proper closed convex $f$ equal to $x_1$ on
    $\mathrm{dom}(h)$ (hence $1$-Lipschitz on $\mathrm{dom}(h)$ with $M_f = 1$) and having steep
    outer affine pieces outside $\mathrm{dom}(h)$, a valid run of Algorithm 2 at $N = 9$ violates
    the $m = 0$ rate bound of Corollary 4.5.
  - `Papers.arxiv_2401_04754.corollary_mirror_m_minus1_C_unamended_counterexample`
    (`Papers/arxiv_2401_04754/CompositeMirror.lean`): on the same genuine Euclidean triangular
    carrier (with steeper outer slope outside $\mathrm{dom}(h)$) at $N = 100$, a valid run of
    Algorithm 2 violates the $m = -1$ rate bound of Corollary 4.4.
- **Amended Lean theorems**:
  - `Papers.arxiv_2401_04754.corollary_mirror_m_minus1_C` and
    `Papers.arxiv_2401_04754.corollary_mirror_m_0_C` prove the exact bounds of Corollaries 4.4
    and 4.5 under the explicit subgradient-norm bound `∀ k ∈ Finset.Icc 1 N, ‖df k‖ ≤ M_f`.
  - `Papers.arxiv_2401_04754.corollary_mirror_m_minus1_C_of_lipschitzOn_open` and
    `Papers.arxiv_2401_04754.corollary_mirror_m_0_C_of_lipschitzOn_open` prove the same bounds
    with zero subgradient-norm binder whenever $f$ is $M_f$-Lipschitz on an open set $U$ containing
    $\mathrm{dom}(h)$ (which forces $\|\nabla f(x)\|_* \le M_f$ for every $\nabla f(x) \in \partial f(x)$
    at every $x \in \mathrm{dom}(h)$).

---

### 2. Combined Step-Size Monotonicity, Empty-`J` Equality, and Productive-Step Nonemptiness in Theorem 5.1, Remark 5.2, and Remark 5.3

- **Compiled source location (`arXiv:2401.04754`)**: Section 5, Theorem 5.1 (Equations (5.3),
  (5.8), and (5.9), lines 773–860), Remark 5.2 (lines 863–870), and Remark 5.3 (stopping
  criterion (5.11), lines 876–913) of `mainFullpaper.tex`.
- **Mathematical note**: Three distinct points arise in Theorem 5.1 and Remarks 5.2–5.3:
  1. *Combined step-size monotonicity for $m > -1$*: Theorem 5.1 (and Remark 5.3, which derives
     stopping criterion `(5.11)` from `(5.7)`/`(5.3)`) assumes $\{\gamma_k^f\}_{k \ge 1}$ and
     $\{\gamma_k^g\}_{k \ge 1}$ are individually positive and non-increasing, and then applies the
     weighted Bregman telescoping bound (`lines 798–811`) to the interleaved sequence
     $\gamma_k = \gamma_k^f$ ($k \in I$), $\gamma_k = \gamma_k^g$ ($k \in J$). When
     $\gamma_k^f \neq \gamma_k^g$ and $m > -1$, switching between $I$ and $J$ can make $\gamma_k$
     strictly increase from one step to the next, so the telescoping bound does not apply directly.
  2. *Strict inequality `<` when $J = \emptyset$*: Inequality `(5.3)` is stated with strict `<`
     derived from $g(x^k) - g(x^*) > \varepsilon$ for $k \in J$ (`line 805`). When every step is
     productive ($J = \emptyset$), the sum over $J$ is empty and exact equality can hold in `(5.3)`
     (and correspondingly $f(\hat{x}) - f(x^*) \le \varepsilon$ rather than strict $<$ under
     `(5.11)`, as written on `line 905`).
  3. *Productive-step nonemptiness ($I \neq \emptyset$)*: Dividing by
     $\sum_{k \in I} (\gamma_k^f)^{-m}$ requires $I \neq \emptyset$. The proof (`lines 837–859`)
     derives a contradiction with `(5.8)` under canonical step sizes for sufficiently large $N$
     satisfying threshold `(5.9)`. Remark 5.2 (`lines 863–870`) observes that for
     $\varepsilon \le M / \sqrt{2\sigma}$ the reverse inequality of `(5.9)` holds at $N = 1$ and
     concludes from this that at least one productive step occurs; however, the reverse of `(5.9)`
     removes rather than produces the contradiction with `(5.8)` needed to rule out $I = \emptyset$.
- **Lean counterexamples**:
  - `Papers.arxiv_2401_04754.theorem_alg3_unamended_counterexample_m_pos`
    (`Papers/arxiv_2401_04754/FunctionalConstraintsRatesExamples.lean`): on $Q = [-1, 1]$ with
    $\psi(z) = z^2$ ($\sigma = 2$), $f(z) = 2z$ ($M_f = 2$), $g(z) = -z$ ($M_g = 1$), $x^* = 0$,
    $x^1 = 1$, $\varepsilon = 1/10$, $m = 2$, $N = 3$, and constant (hence positive non-increasing)
    sequences $\gamma_k^f = 5/4$ and $\gamma_k^g = 10$, both $I = \{1, 3\}$ and $J = \{2\}$ are
    nonempty, yet $f(\hat{x}) - f(x^*) = 2 > 267/160$ strictly exceeds the right-hand side of
    `(5.3)`.
  - `Papers.arxiv_2401_04754.theorem_alg3_unamended_counterexample_strict_lt`
    (`Papers/arxiv_2401_04754/FunctionalConstraintsRatesExamples.lean`): on $Q = [0, 1]$ with
    $\psi(z) = z^2$ ($\sigma = 2$), $f(z) = z$, $g(z) = z - 1$, $x^* = 0$, $x^1 = 1$,
    $\varepsilon = 1$, $N = 1$, and $\gamma^f = \gamma^g = 2$, one has $I = \{1\}$,
    $J = \emptyset$, and exact equality $f(\hat{x}) - f(x^*) = 1$ in `(5.3)` for every
    $m \in \mathbb{R}$.
  - `Papers.arxiv_2401_04754.theorem_alg3_unamended_counterexample_I_empty`
    (`Papers/arxiv_2401_04754/FunctionalConstraintsRatesExamples.lean`): on $Q = [0, 1]$ with
    $\psi(z) = z^2$ ($\sigma = 2$), $f(z) = g(z) = z$ ($M = 1$), $x^* = 0$, $x^1 = 1$ ($\theta = 1$),
    $\varepsilon = 1/2 \le M / \sqrt{2\sigma}$, and $N = 1$, the reverse inequality of `(5.9)` holds
    for every $m \in \mathbb{R}$, yet $g(x^1) = 1 > 1/2 = \varepsilon$ so $I = \emptyset$.
- **Amended Lean theorems**:
  - `Papers.arxiv_2401_04754.theorem_alg3_le` proves `(5.3)` with $\le$ whenever the realized
    combined sequence `combinedStepSize` is positive and non-increasing on $\{1, \dots, N\}$,
    $-1 \le m$, `(3.3)` holds, and $I$ is nonempty; `theorem_alg3_lt_of_nonempty_J` upgrades this
    to strict $<$ whenever $J$ is also nonempty; and `theorem_alg3_m_neg_one_le` proves the
    $m = -1$ case unconditionally without combined step-size monotonicity or `(3.3)`.
  - `Papers.arxiv_2401_04754.stopping_criterion_alg3_eps_solution` and
    `Papers.arxiv_2401_04754.stopping_criterion_alg3_strict_of_nonempty_J` prove Remark 5.3
    (stopping criterion `(5.11)`), establishing automatic nonemptiness $I \neq \emptyset$ and
    $\varepsilon$-optimality (strict $< \varepsilon$ when $J \neq \emptyset$) under non-increasing
    `combinedStepSize`.
  - `Papers.arxiv_2401_04754.productiveSteps_nonempty_of_threshold` and
    `Papers.arxiv_2401_04754.exists_N_threshold_productive` prove that threshold `(5.9)` holds
    for all sufficiently large $N$ across every $-1 \le m$ and forces $I \neq \emptyset$, while
    `reverse_threshold_at_one` records the algebraic $N = 1$ reverse inequality from Remark 5.2.

---

### 3. Missing `(m + 2)² / 4` Factor in the `m ≥ 1` Iteration Bound (Corollary 5.4)

- **Compiled source location (`arXiv:2401.04754`)**: Section 5, Corollary 5.4 (step-size rule
  (5.12) and iteration bound (5.13), lines 916–958) of `mainFullpaper.tex`.
- **Mathematical note**: On lines 935–941, to ensure
  $\frac{M(1 + \theta_1)(\sqrt{N})^{m+1}}{\sqrt{2\sigma} \sum_{k \in I} (\sqrt{k})^m} \le \varepsilon$,
  the derivation uses $|I| \le N$ to write
  $\frac{M(1+\theta_1)(\sqrt{N})^{m+1}}{\sqrt{2\sigma}\, N (\sqrt{N})^m} \le \frac{M(1+\theta_1)(\sqrt{N})^{m+1}}{\sqrt{2\sigma} \sum_{k \in I} (\sqrt{k})^m} \le \varepsilon$
  and solves the smaller left-hand expression $\le \varepsilon$ to obtain `(5.13)`
  $N = \lceil \frac{M^2(1+\theta_1)^2}{2\sigma \varepsilon^2} \rceil$. Because
  $\sum_{k=1}^N (\sqrt{k})^m \sim \frac{2}{m+2} N^{(m+2)/2}$ rather than $N^{(m+2)/2}$ (even when
  $I = \{1, \dots, N\}$ and $M_f = M_g = M$), the sharp iteration count carries an additional
  factor $\frac{(m+2)^2}{4}$ (matching the $\frac{m+2}{2}$ constant in Corollary 3.4). Rescaling
  productive and non-productive one-step bounds by $M_f^{-1}$ and $M_g^{-1}$ makes the Bregman
  telescoping weights equal to $(\sqrt{k} / \sqrt{2\sigma})^{m+1}$ across all $k$, so step-size rule
  `(5.12)` holds directly for arbitrary $0 < M_f, 0 < M_g$ without requiring $M_f = M_g$ (and
  Corollary 5.5 for $m = 0$, lines 982–992, holds unconditionally as stated even when
  $M_f \neq M_g$; see `corollary_alg3_m_zero` and `corollary_alg3_m_zero_ceil`).
- **Lean counterexample**:
  - `Papers.arxiv_2401_04754.corollary_alg3_m_ge_one_unamended_counterexample`
    (`Papers/arxiv_2401_04754/FunctionalConstraintsRatesExamples.lean`): on $Q = [-1, 1]$ with
    $\psi(z) = z^2 / 8$ ($\sigma = 1/4$), $f(z) = |z|$, $g(z) = |z| - 1$ ($M_f = M_g = M = 1$, so
    `combinedStepSize` is strictly decreasing), $x^* = 0$, $x^1 = 1$ ($\theta_1 = 1/8$),
    $\varepsilon = 19/20$, and $m = 20$, the unamended ceiling formula `(5.13)` gives
    $N = \lceil 2025/722 \rceil = 3$, whereas $f(\hat{x}) - f(x^*) = 29013/30037 > 19/20 = \varepsilon$.
- **Amended Lean theorems**:
  - `Papers.arxiv_2401_04754.corollary_alg3_m_ge_one` and
    `Papers.arxiv_2401_04754.corollary_alg3_m_ge_one_ceil` prove that under distinct canonical
    step sizes `(5.12)` (`canonicalStepSize σ Mf` on $I$ and `canonicalStepSize σ Mg` on $J$, with
    $M = \max\{M_f, M_g\}$) and
    $N \ge \frac{(m+2)^2}{4} \cdot \frac{M^2(1+\theta_1)^2}{2\sigma \varepsilon^2}$, the productive
    set $I$ is nonempty and the ergodic output satisfies $f(\hat{x}) - f(x^*) < \varepsilon$ and
    $g(\hat{x}) \le \varepsilon$.

---

### 4. Productive-Index Concentration in the `m = -1` Convergence Rate (Remark 5.6)

- **Compiled source location (`arXiv:2401.04754`)**: Section 5, Remark 5.6 (lines 994–1004) of
  `mainFullpaper.tex`.
- **Mathematical note**: Setting $m = -1$ in `(5.3)` under canonical step sizes `(5.12)` gives
  $(\gamma_k^f)^{-(-1)} = \gamma_k^f = \frac{\sqrt{2\sigma}}{M_f \sqrt{k}}$, so the exact
  denominator sum is $\sum_{k \in I} k^{-1/2}$ (printed with a typographical $\sum_{k \in I}\sqrt{k}$
  on `line 998`). On `lines 999–1000`, the display lower-bounds this denominator via
  $\sum_{k \in I} k^{-1/2} \ge 2\sqrt{|I| + 1} - 2$ to conclude
  $f(\tilde{x}) - f(x^*) \le \frac{M(\theta_1 + 1 + \log N)}{\sqrt{\sigma}\sqrt{|I|}}$. That
  integral lower bound holds when $I$ is the initial prefix $\{1, \dots, |I|\}$, whereas if $I$
  occurs near the end of a long horizon $\{1, \dots, N\}$, $\sum_{k \in I} k^{-1/2} \approx |I| / \sqrt{N}$
  can be strictly smaller than $\sqrt{|I| / 2}$ and the closed-form $1/\sqrt{|I|}$ bound need not
  hold.
- **Lean counterexample**:
  - `Papers.arxiv_2401_04754.remark_alg3_m_neg_one_unamended_counterexample`
    (`Papers/arxiv_2401_04754/FunctionalConstraintsRatesExamples.lean`): on $Q = [-1/10, 6]$ with
    $\psi(z) = \frac{1}{2} z^2$ ($\sigma = 1$), $f(z) = \max(0, z)$ ($M_f = 1$),
    $g(z) = \max(10^{-6}(z - 59/10), -z - 1/20)$ ($M_g = 1, M = 1$), Slater minimizer $x^* = 0$
    ($g(0) < 0$), $x^1 = 6$ ($\theta_1 = 18$), $N = 4096$, and canonical step size
    $\gamma_k^f = \gamma_k^g = \sqrt{2}/\sqrt{k}$, the productive set is the late block
    $I = \{4061, \dots, 4096\}$ ($|I| = 36$), for which
    $\frac{M(\theta_1 + 1 + \log N)}{\sqrt{\sigma}\sqrt{|I|}} < 14/3 < 479/100 \le f(\tilde{x}) - f(x^*)$.
- **Amended Lean theorems**:
  - `Papers.arxiv_2401_04754.remark_alg3_m_neg_one` proves the exact general $m = -1$ bound
    $f(\tilde{x}) - f(x^*) \le \frac{M}{\sqrt{2\sigma}} \cdot \frac{\theta_1 + 1 + \log N}{\sum_{k \in I} k^{-1/2}}$
    for arbitrary nonempty $I$ (even when $M_f \neq M_g$ and without `(3.3)`).
  - `Papers.arxiv_2401_04754.remark_alg3_m_neg_one_prefix` (together with `sum_inv_sqrt_ge_of_eq_Icc`)
    proves the closed-form bound $\frac{M(\theta_1 + 1 + \log N)}{\sqrt{\sigma}\sqrt{|I|}}$
    whenever $I = \{1, \dots, |I|\}$, and
    `Papers.arxiv_2401_04754.remark_alg3_m_neg_one_worst_case` proves the unconditional
    worst-case bound $\frac{M\sqrt{N}(\theta_1 + 1 + \log N)}{\sqrt{2\sigma}\,|I|}$ for arbitrary
    nonempty $I \subseteq \{1, \dots, N\}$.

---

### 5. Adaptive Step-Size Monotonicity, Empty-`J` Equality, and Subgradient-Norm Scaling in Theorem 5.7 and Remark 5.8

- **Compiled source location (`arXiv:2401.04754`)**: Section 5.1, Algorithm 4 (lines 1011–1038),
  Theorem 5.7 (Equation (5.14), lines 1043–1104), and Remark 5.8 (lines 1107–1130) of
  `mainFullpaper.tex`.
- **Mathematical note**:
  1. *Adaptive step-size monotonicity for $m > -1$*: Algorithm 4 uses adaptive step sizes
     $\gamma_i = \frac{\sqrt{2\sigma}}{L_i \sqrt{i}}$ where $L_i = \|\nabla f(x^i)\|_*$ ($i \in I$)
     or $L_i = \|\nabla g_{q(i)}(x^i)\|_*$ ($i \in J$). As noted by the authors for Algorithm 1 in
     Section 6 (`lines 1138–1141`), this adaptive sequence is not guaranteed to be non-increasing
     when $L_i$ decreases between steps. For $m = -1$ the Bregman telescoping weights
     $\gamma_i^{-(m+1)} = 1$ are constant so monotonicity is unnecessary, whereas for $m > -1$
     non-monotonicity of $\gamma_i$ can cause Algorithm 4 to terminate with
     $f(\hat{x}) - f(x^*) > \varepsilon$.
  2. *Strict inequality `<` when $J = \emptyset$*: As in Theorem 5.1 (and as noted with $\le$ in
     Remark 5.3 on `line 905`), when $J = \emptyset$ at termination, equality
     $f(\hat{x}) - f(x^*) = \varepsilon$ can hold in `(5.14)`.
  3. *Subgradient norms and `(m + 2)² / 4` in Remark 5.8 (`lines 1107–1130`)*: Beyond the same
     $\frac{(m+2)^2}{4}$ summation factor as in Corollary 5.4, replacing
     $(\gamma_k^f)^{-m} = (L_k \sqrt{k} / \sqrt{2\sigma})^m$ in the denominator by
     $(M \sqrt{k} / \sqrt{2\sigma})^m$ (`line 1111`) requires $L_k = M$ (or a positive lower bound
     on $L_k$ across $k \in I$).
- **Lean counterexamples**:
  - `Papers.arxiv_2401_04754.theorem_alg4_unamended_counterexample`
    (`Papers/arxiv_2401_04754/FunctionalConstraintsManyExamples.lean`): on $Q = [-1/100, 14/5]$ with
    $\psi(z) = z^2 / 16$ ($\sigma = 1/8$), $p = 1$, $f(z) = \max(-z/1000, z)$ ($M_f = 1$),
    $g_0(z) = z - 14/5$ ($M_g = 1, M = 1$), $x^* = 0$, $x^1 = 14/5$ ($\theta_1 = 49/100$),
    $\varepsilon = 33/20$, and $m = 0 > -1$, the stopping criterion of Algorithm 4 fails at
    $k = 1$ and $k = 2$ and holds for the first time at $k = 3$, where
    $f(\hat{x}) - f(x^*) = 559/300 > 33/20 = \varepsilon$.
  - `Papers.arxiv_2401_04754.theorem_alg4_unamended_counterexample_strict_lt`
    (`Papers/arxiv_2401_04754/FunctionalConstraintsManyExamples.lean`): on $Q = [0, 1]$ with
    $\psi(z) = z^2$ ($\sigma = 2$), $p = 1$, $f(z) = z$, $g_0(z) = z - 1$, $x^* = 0$, $x^1 = 1$
    ($\theta_1 = 1$), $\varepsilon = 1$, and $m = -1$, Algorithm 4 stops at $k = 1$ with
    $J = \emptyset$ and $f(\hat{x}) - f(x^*) = 1 = \varepsilon$.
  - `Papers.arxiv_2401_04754.remark_alg4_m_ge_one_unamended_counterexample_horizon`
    (`Papers/arxiv_2401_04754/FunctionalConstraintsManyExamples.lean`): on $Q = [-1, 1]$ with
    $\psi(z) = z^2 / 8$ ($\sigma = 1/4$), $p = 1$, $f(z) = |z|$, $g_0(z) = |z| - 1$ ($M = 1$),
    $x^* = 0$, $x^1 = 1$ ($\theta_1 = 1/8$), $\varepsilon = 19/20$, and $m = 20$, even when
    $L_i = M = 1$ on every step so `adaptiveStepSize` is strictly decreasing, the unamended ceiling
    $N = \lceil 2025/722 \rceil = 3$ yields $f(\hat{x}) - f(x^*) = 29013/30037 > 19/20 = \varepsilon$.
  - `Papers.arxiv_2401_04754.remark_alg4_m_ge_one_unamended_counterexample_var_norm`
    (`Papers/arxiv_2401_04754/FunctionalConstraintsManyExamples.lean`): on $Q = [-1/100, 14/5]$
    with $\psi(z) = z^2 / 16$ ($\sigma = 1/8$), $p = 1$, $f(z) = \max(-z/1000, z)$,
    $g_0(z) = z - 14/5$ ($M = 1$), $x^* = 0$, $x^1 = 14/5$ ($\theta_1 = 49/100$), $m = 1$, and
    $\varepsilon = 27/10$, even at the $\frac{(m+2)^2}{4}$-adjusted ceiling $N = 3$, varying
    subgradient norms $\|\nabla f(x^1)\|_* = 1$, $\|\nabla f(x^2)\|_* = 1/1000$,
    $\|\nabla f(x^3)\|_* = 1$ yield $f(\hat{x}) - f(x^*) > 27/10 = \varepsilon$.
- **Amended Lean theorems**:
  - `Papers.arxiv_2401_04754.theorem_alg4_m_neg_one` proves Theorem 5.7 unconditionally at
    $m = -1$ ($f(\hat{x}) - f(x^*) \le \varepsilon$, upgraded to $< \varepsilon$ whenever
    $J \neq \emptyset$, and $g_s(\hat{x}) \le \varepsilon$ for all $s$), together with the
    zero-subgradient optimality guard `isEpsSolution_of_mem_manyProductiveSteps_norm_zero`.
  - `Papers.arxiv_2401_04754.theorem_alg4_of_anti` and
    `Papers.arxiv_2401_04754.theorem_alg4_strict_of_anti_of_lt` prove Theorem 5.7 for general
    $-1 \le m$ whenever the realized sequence `adaptiveStepSize` is non-increasing on
    $\{1, \dots, k\}$ and `(3.3)` holds.
  - `Papers.arxiv_2401_04754.remark_alg4_intermediate_le`,
    `Papers.arxiv_2401_04754.remark_alg4_m_ge_one_of_lower_bound`, and
    `Papers.arxiv_2401_04754.remark_alg4_m_ge_one` formalize Remark 5.8 ($m \ge 1$) both with
    exact denominator weights $\|\nabla f(x^i)\|_*^m$ and with the repaired $\frac{(m+2)^2}{4}$
    iteration factor.

## Source & Attribution

- **Title**: *Optimal Convergence Rate for Mirror Descent Methods with special Time-Varying Step Sizes Rules*
- **Author(s)**: Mohammad Alkousa, Fedor Stonyakin, Asmaa Abdo, Mohammad Alcheikh
- **Copyright**: Copyright © 2024–2025 Mohammad Alkousa, Fedor Stonyakin, Asmaa Abdo, Mohammad Alcheikh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.04754 (`arXiv:2401.04754v6`, first posted January 2024; revised `2025-06-02`, updated `2025-06-04`); arXiv math.OC (2024/2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2401_04754` and are verified in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external
pillar assumptions:

- **Sections 2–5 (Theory & Algorithms)**: Every mathematical definition, algorithm recurrence,
  lemma, theorem, corollary, and quantitative convergence-rate remark in Sections 2–5 of
  `mainFullpaper.tex` is formalized on real normed spaces (`NormedAddCommGroup E`,
  `NormedSpace ℝ E`, and `[FiniteDimensional ℝ E]` where finite-dimensional convex subdifferential
  attainment or compactness is invoked). Where a statement in the preprint requires an explicit
  boundary-subgradient, step-size monotonicity, or productive-prefix hypothesis or an
  integral-comparison factor (Corollaries 4.4–4.5, Theorem 5.1, Remarks 5.2–5.3, Corollary 5.4,
  Remark 5.6, Theorem 5.7, and Remark 5.8), both a compiling counterexample on genuine convex
  carriers satisfying all standing assumptions and the sharp amended theorem are proved; see
  `## Formalization Notes`. Both amended Corollary 5.4 (`m ≥ 1` with the `(m + 2)² / 4` factor) and
  unamended Corollary 5.5 (`m = 0`) hold under distinct step sizes `(5.12)` even when $M_f \neq M_g$.
- **Section 6 (Benchmark Optimization Problems & Numerical Experiments)**: All five mathematical
  benchmark optimization models from Sections 6.1–6.5 — best Euclidean approximation (including the
  exact optimal value $f^* = 9$ when $\|A\|_2 = 10$), the Fermat–Torricelli–Steiner problem, the
  smallest covering ball problem, minimizing the pointwise maximum of finitely many affine
  functions, and problems on the Euclidean unit ball with finitely many affine inequality
  constraints — are formalized on `EuclideanSpace ℝ (Fin n)` with proved $O(1/\sqrt{N})$
  convergence bounds and concrete non-vacuity witnesses. Empirical wall-clock timing tables
  (Tables 2–3) and Matplotlib simulation curves (Figures 1–10) are numerical comparisons rather
  than theorem statements and are outside formal scope.

## Section-to-Module Mapping

| Paper Section | Module(s) | Principal Declarations |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2401_04754.lean` | Re-exports all modules of `Papers.arxiv_2401_04754` |
| Section 2: Fundamentals & Summation Toolkit | `Papers/arxiv_2401_04754/Fundamentals.lean` | `norm_strongDual_eq_sSup_closedUnitBall`, `exists_isGreatest_dual_apply_closedUnitBall`, `bregmanDivergence_ge_half_sigma_norm_sq`, `three_points_lemma`, `three_points_lemma_ereal`, `fenchel_young_ineq`, `subdiffOn`, `convexOn_and_lipschitz_iff_subdiffOn_norm_le`, `chooseSubgrad`, `mirror_step_subgrad_le`, `weightedAvg`, `weighted_bregman_telescope_le`, `canonicalStepSize`, `sum_inv_le_one_add_log`, `two_mul_sqrt_rpow_div_lt_sum_sqrt_rpow` |
| Section 3: Constrained Mirror Descent | `Papers/arxiv_2401_04754/ConstrainedMirror.lean` | `mirrorAvg`, `IsMirrorDescentRun`, `mirrorDescentRun`, `mirrorDescentRun_isMirrorDescentRun`, `theo_main_ineq_mirror_desc`, `corollary_mirror_m_minus1`, `corollary_mirror_m_0`, `corollary_mirror_m_all` |
| Section 4: Composite Mirror-C Descent | `Papers/arxiv_2401_04754/CompositeMirrorProx.lean`, `Papers/arxiv_2401_04754/CompositeMirrorCore.lean`, `Papers/arxiv_2401_04754/CompositeMirror.lean` | `mirrorCProx`, `lemma_mirrorC_existsUnique`, `lemma_mirrorC`, `compositeDom`, `compositeObj`, `IsCompositeAssumption`, `mirrorCDescentRun`, `theo_main_ineq_mirrorC`, `corollary_mirror_m_minus1_C`, `corollary_mirror_m_0_C`, `corollary_mirror_m_minus1_C_of_lipschitzOn_open`, `corollary_mirror_m_0_C_of_lipschitzOn_open`, `compositeHingeBall_witness` |
| Section 5: Functional Constraints & Algorithm 3 | `Papers/arxiv_2401_04754/FunctionalConstraintsCore.lean`, `Papers/arxiv_2401_04754/FunctionalConstraintsRates.lean`, `Papers/arxiv_2401_04754/FunctionalConstraintsRatesExamples.lean` | `maxConstraint`, `feasibleSet_eq_maxConstraint_le_zero`, `IsEpsSolution`, `productiveSteps`, `nonproductiveSteps`, `combinedStepSize`, `funcConstrMirrorRun`, `theorem_alg3_le`, `theorem_alg3_lt_of_nonempty_J`, `theorem_alg3_m_neg_one_le`, `productiveSteps_nonempty_of_threshold`, `exists_N_threshold_productive`, `stopping_criterion_alg3_eps_solution`, `stopping_criterion_alg3_strict_of_nonempty_J`, `corollary_alg3_m_ge_one`, `corollary_alg3_m_zero`, `remark_alg3_m_neg_one`, `remark_alg3_m_neg_one_prefix`, `remark_alg3_m_neg_one_worst_case`, `theorem_alg3_unamended_counterexample_m_pos`, `corollary_alg3_m_ge_one_unamended_counterexample`, `remark_alg3_m_neg_one_unamended_counterexample` |
| Section 5.1 (Algorithm 4, Theorem 5.7): Adaptive Many-Constraint Method | `Papers/arxiv_2401_04754/FunctionalConstraintsMany.lean`, `Papers/arxiv_2401_04754/FunctionalConstraintsManyExamples.lean` | `manyProductiveSteps`, `manyNonproductiveSteps`, `adaptiveStepSize`, `IsAdaptiveManyConstrRun`, `adaptiveManyConstrRun_isEpsSolution_or_run`, `adaptiveStoppingCriterion`, `theorem_alg4_m_neg_one`, `theorem_alg4_of_anti`, `remark_alg4_m_ge_one`, `theorem_alg4_unamended_counterexample`, `remark_alg4_m_ge_one_unamended_counterexample_horizon`, `remark_alg4_m_ge_one_unamended_counterexample_var_norm` |
| Sections 6.1–6.5: Euclidean Benchmark Problems | `Papers/arxiv_2401_04754/ConstrainedMirror.lean`, `Papers/arxiv_2401_04754/FunctionalConstraintsManyExamples.lean` | `euclideanUnitBall`, `euclideanProx`, `bestApproxObj`, `bestApprox_mirrorDescent_rate`, `bestApprox_norm_ten_rates`, `fermatSteinerObj`, `fermatSteiner_mirrorDescent_rate`, `smallestCoveringObj`, `smallestCovering_mirrorDescent_rate`, `maxLinearObj`, `maxLinear_mirrorDescent_rate`, `affineConstraintFamily`, `functional_constraints_euclidean_R2_witness` |
