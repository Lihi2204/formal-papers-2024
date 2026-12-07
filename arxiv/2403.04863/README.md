# Modifications of the Frank-Wolfe Algorithm in Traffic Equilibrium Assignment (`arXiv:2403.04863v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, optimization algorithms, Hessian-conjugacy
recurrences, sublinear convergence bounds, and relative-gap optimality certificates from
`arXiv:2403.04863v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing the compiled
LaTeX source `template.tex` of Igor N. Ignashin and Demyan V.
Yarmoshik, *"Modifications of the Frank-Wolfe algorithm in the problem of finding the equilibrium
distribution of traffic flows"*, `arXiv:2403.04863v1`. Every entry cites the exact location in
`arXiv:2403.04863v1` and pairs a machine-checked counterexample on genuine road-network or
Euclidean flow carriers with the corresponding amended theorem.

---

### 1. Minimum vs. Maximum Numerator in `\tag{FW gap convergence}` (`template.tex`, line 257, `arXiv:2403.04863v1`)

* **Compiled source statement**: In `\subparagraph{Frank-Wolfe}` (`template.tex`, line 257,
  `arXiv:2403.04863v1`), citing Pedregosa et al. (2020, `arXiv:1806.05123`), the minimum
  Frank-Wolfe duality-gap bound is written as
  $$g_k^* \le \frac{\min\{2 h_0,\, L \mathrm{diam}(C)^2\}}{\sqrt{k + 1}}.$$
* **Note**: In Lacoste-Julien (2016, Theorem 1) and Pedregosa et al. (2020, Theorem 2), the
  numerator of the universal $O(1 / \sqrt{k + 1})$ duality-gap bound is
  $\max\{2 h_0, L \mathrm{diam}(C)^2\}$ rather than $\min\{2 h_0, L \mathrm{diam}(C)^2\}$.
  When the initial flow $f^0$ has small primal suboptimality $h_0 = \Psi(f^0) - \Psi(f^*)$ on a road
  network containing a low-capacity link (large curvature $L$), the Frank-Wolfe gap $g_k$ can exceed
  $2 h_0 / \sqrt{k + 1}$ even under exact line search initialized at the shortest-path free-flow
  solution of Algorithm 1.
* **Counterexample in Lean**: `Papers.arxiv_2403_04863.fw_gap_min_numerator_discrepancy_beckmann_witness`
  (`Papers/arxiv_2403_04863/FrankWolfe.lean`) constructs a three-link parallel BPR road network
  ($\rho = 1$, $\mu = 1$, $\bar{t} = (1, 3/2, 199/100)$, $\bar{f} = (1, 1/1000, 1)$, unit demand)
  satisfying all standing assumptions of the Beckmann model, where $f^0 = (1, 0, 0)$ is the unique
  free-flow shortest-path initialization, $f^1$ is the unique exact-line-search step, and at $k = 1$
  both the $0$-indexed minimum gap $\min(g_0, g_1)$ and the $1$-indexed gap $g_1$ strictly exceed
  $\min\{2(\Psi(f^0) - \Psi(f^*)), L \mathrm{diam}(C)^2\} / \sqrt{1 + 1}$ for every real
  constant $L$.
* **Amended statements**: `Papers.arxiv_2403_04863.minFWGapZero_le_of_lipschitzOnWith_grad` (proving the
  $\max\{2 h_0, L \mathrm{diam}(C)^2\} / \sqrt{k + 1}$ bound without requiring convexity of
  $\Psi$), `Papers.arxiv_2403_04863.minFWGapOne_le_geom_mean_of_convex_lipschitzOnWith_grad` (proving the
  convex geometric-mean bound $\min\{L \mathrm{diam}(C)^2, \sqrt{2 h_0 L \mathrm{diam}(C)^2}\} / \sqrt{k}$
  for $k \ge 1$), and `Papers.arxiv_2403_04863.beckmann_exactLineSearch_convergence_edgeFlowPolytope`.

---

### 2. Open-Loop Step Size $2 / (k + 1)$ with $k := 0$ in Algorithm 1 (`template.tex`, lines 266 and 269, `arXiv:2403.04863v1`)

* **Compiled source statement**: Algorithm 1 (`\label{alg::frank-wolfe}`, `template.tex`, lines 266
  and 269, `arXiv:2403.04863v1`) initializes $k \coloneqq 0$ before the `repeat` loop and specifies
  the step size as $\gamma_k \coloneqq \arg\min_{\gamma \in [0, 1]} \Psi((1 - \gamma) f^k + \gamma s^k)$
  or $2 / (k + 1)$, updating $f^{k+1} \coloneqq (1 - \gamma_k) f^k + \gamma_k s^k$.
* **Note**: Because $k$ starts at $0$ rather than $1$, the open-loop alternative evaluates at
  $k = 0$ to $\gamma_0 = 2 / (0 + 1) = 2 \notin [0, 1]$, so $f^1 = 2 s^0 - f^0$ extrapolates past
  the vertex $s^0$ and can leave both the feasible flow polytope and the nonnegative orthant. Under
  $0$-based indexing, the standard conditional-gradient open-loop step size is $\gamma_k = 2 / (k + 2)$
  (matching $2 / (m + 1)$ under $1$-based indexing $m = k + 1$).
* **Counterexample in Lean**: `Papers.arxiv_2403_04863.alg1_open_loop_step_zero_leaves_polytope_witness`
  (`Papers/arxiv_2403_04863/FrankWolfe.lean`) constructs a two-link parallel quartic-BPR road
  network ($\rho = 1$, $\mu = 1/4$, $\bar{t} = (1, 2)$, $\bar{f} = (1, 1)$, demand $2$) on which the
  unique free-flow initialization $f^0 = (2, 0)$ and unique step-$0$ LP solution $s^0 = (0, 2)$
  produce $f^1 = (-2, 4) \notin \mathbb{R}_+^{\mathcal{E}}$ under $\gamma_0 = 2 / (0 + 1)$.
* **Amended statements**: `Papers.arxiv_2403_04863.exists_beckmann_openLoop_fw_trajectory` and
  `Papers.arxiv_2403_04863.beckmann_openLoop_primal_convergence_edgeFlowPolytope` using
  `TauCeti.frankWolfeStepSize k = 2 / (k + 2) ∈ (0, 1]`.

---

### 3. Denominator in Algorithm 2 (`\label{alg::conjugate-frank-wolfe}`, `template.tex`, line 313, `arXiv:2403.04863v1`)

* **Compiled source statement**: Line 313 of Algorithm 2 (`template.tex`, `arXiv:2403.04863v1`)
  writes the Conjugate Frank-Wolfe mixing weight as
  $$\alpha \coloneqq \frac{(x^* - f^k)^T H^k (s^k - f^k)}{(x^* - f^k)^T H^k (s^k - f^{k-1})}, \qquad
  x^* \coloneqq \alpha x^* + (1 - \alpha) s^k.$$
* **Note**: For the updated direction $d^k = (\alpha x^* + (1 - \alpha) s^k) - f^k =
  (s^k - f^k) - \alpha (s^k - x^*)$ to satisfy the Hessian conjugacy equation
  $(d^k)^T \nabla^2 \Psi(f^k) d^{k-1} = 0$ of line 289 (where $x^* - f^k = (1 - \gamma_{k-1}) d^{k-1}$,
  matching Mitradjieva and Lindberg 2012 and the $N_{\mathrm{curr}} = 1$ case of equations
  (16)--(18)), the denominator must use $(s^k - x^*)$ rather than $(s^k - f^{k-1})$. When
  $\gamma_{k-1} \in (0, 1)$ and $x^* \neq f^{k-1}$, substituting $f^{k-1}$ for $x^*$ changes the
  denominator and breaks $H^k$-conjugacy even when the true Mitradjieva-Lindberg weight lies
  strictly inside $(0, 1)$.
* **Counterexample in Lean**: `Papers.arxiv_2403_04863.cfw_alg2_denom_discrepancy_witness`
  (`Papers/arxiv_2403_04863/NConjugate.lean`) exhibits a trajectory in `EuclideanSpace ℝ (Fin 2)`
  with positive-definite symmetric $H^1 = I$, $f^0 = (0, 0)$, $x^* = (1, 1)$, $\gamma_0 = 1/2$,
  $f^1 = (1/2, 1/2)$, and $s^1 = (1/2, 0)$ where the repaired weight $\alpha = 1/3 \in (0, 1)$
  achieves exact $H^1$-conjugacy whereas the printed $(s^1 - f^0)$ denominator evaluates to $-1$
  and fails $H^1$-conjugacy both before clamping and after clamping onto $[0, \alpha_0]$ for every
  $\alpha_0 \in [0, 1]$.
* **Amended statements**: `Papers.arxiv_2403_04863.cfwAlpha`, `Papers.arxiv_2403_04863.cfwTarget_isHConjugate`, and
  `Papers.arxiv_2403_04863.cfwAlpha_eq_nfwAlpha_one` (`Papers/arxiv_2403_04863/NConjugate.lean`).

---

### 4. Initial Window Lag $q = \min(k, l) - 1$ at $k = 0$ in Algorithm 3 (`template.tex`, lines 338 and 341--342, `arXiv:2403.04863v1`)

* **Compiled source statement**: Algorithm 3 (`\label{alg::fukushima-frank-wolfe}`, `template.tex`,
  lines 338 and 341--342, `arXiv:2403.04863v1`) initializes $k \coloneqq 0$ and sets
  $q = \min(k, l) - 1$, then forms $\nu_k = \sum_{i = k - q}^k \mu_i s^i - f^k$ subject to
  $\sum_{i = k - q}^k \mu_i = 1$ and $\mu_i \ge 0$.
* **Note**: At the initial iteration $k = 0$ (for any $l \ge 1$), integer evaluation gives
  $q = \min(0, l) - 1 = -1$, so the summation interval $[k - q, k] = [1, 0]$ is empty and its weight
  sum equals $0 \neq 1$, leaving the convex-combination constraint unsatisfiable at $k = 0$ (resulting
  from carrying a $1$-indexed lag formula into a $0$-indexed loop).
* **Counterexample in Lean**: `Papers.arxiv_2403_04863.fukushima_alg3_initial_lag_discrepancy`
  (`Papers/arxiv_2403_04863/Fukushima.lean`).
* **Amended statements**: `Papers.arxiv_2403_04863.fukushimaWindowLag` (`q = min k (l - 1)`, storing
  $\min(k + 1, l)$ vertices for $l \ge 1$), `Papers.arxiv_2403_04863.fukushimaWindowLag_le_left`, and
  `Papers.arxiv_2403_04863.fukushimaWindowLag_nonempty_Icc` (`Papers/arxiv_2403_04863/Fukushima.lean`).

---

### 5. Flipped Difference in the Middle Step of `\tag{LB with FW gap}` (`template.tex`, line 532, `arXiv:2403.04863v1`)

* **Compiled source statement**: Line 532 (`template.tex`, `arXiv:2403.04863v1`) defines
  $g^k \equiv \langle \nabla \Psi(f^k), f^k - s_k^{FW} \rangle$ (line 531) and writes
  $$LB_k = \Psi(f^k) + \langle \nabla \Psi(f^k), f^k - s_k^{FW} \rangle = \Psi(f^k) - g^k.$$
* **Note**: Evaluating $LB_k = \min_{y = \Theta x, x \in X} \{\Psi(f^k) +
  \langle \nabla \Psi(f^k), y - f^k \rangle\}$ at $y = s_k^{FW}$ produces the middle expression
  $\Psi(f^k) + \langle \nabla \Psi(f^k), s_k^{FW} - f^k \rangle$, which equals $\Psi(f^k) - g^k$.
  With $f^k - s_k^{FW}$ instead of $s_k^{FW} - f^k$, the middle expression equals $\Psi(f^k) + g^k$
  and differs from both $LB_k$ and $\Psi(f^k) - g^k$ whenever $g^k \neq 0$.
* **Counterexample in Lean**: `Papers.arxiv_2403_04863.add_inner_curr_sub_eq_add_fwGap` and
  `Papers.arxiv_2403_04863.add_inner_curr_sub_ne_linearizationLowerBound`
  (`Papers/arxiv_2403_04863/RelativeGap.lean`).
* **Amended statements**: `Papers.arxiv_2403_04863.linearizationLowerBound_eq_add_inner_sub` and
  `Papers.arxiv_2403_04863.linearizationLowerBound_eq_sub_fwGap` (`Papers/arxiv_2403_04863/RelativeGap.lean`).

---

### 6. Positivity of $BLB_k$ and Step Non-Increase in Relative-Gap Bounds (`template.tex`, lines 546 and 551, `arXiv:2403.04863v1`)

* **Compiled source statement**: From $LB_k \le \Psi(f^*)$ and $BLB_k = \max_{m \in \{1, \dots, k\}} LB_m
  \le \Psi(f^*)$, lines 546 and 551 (`template.tex`, `arXiv:2403.04863v1`) deduce
  $$\frac{\Psi(f^{k+1}) - \Psi(f^*)}{\Psi(f^*)} \le \frac{\Psi(f^{k+1}) - BLB_k}{BLB_k} \equiv RG_k
  \qquad\text{and}\qquad RG_k \le \frac{\Psi(f^k) - LB_k}{BLB_k} = \frac{g^k}{BLB_k}.$$
* **Note**:
  1. Dividing by $BLB_k$ while preserving inequality direction requires $0 < BLB_k$. On standard
     quartic-BPR road networks ($\mu = 1/4$, $\rho = 0.15$), the raw first-order Taylor lower bound
     $LB_1 = \Psi(f^1) - g^1$ at a congested feasible flow $f^1$ can be strictly negative while
     $\Psi(f^*) > 0$, making $BLB_1 < 0$ and $RG_1 < 0 < (\Psi(f^2) - \Psi(f^*)) / \Psi(f^*)$.
     Augmenting $BLB_k$ with the Mitradjieva-Lindberg free-flow lower bound
     $\min_{y \in C} \langle \bar{t}, y \rangle$ guarantees strict positivity unconditionally whenever
     some origin-destination pair with distinct endpoints has positive demand.
  2. The inequality $RG_k = (\Psi(f^{k+1}) - BLB_k) / BLB_k \le (\Psi(f^k) - LB_k) / BLB_k$
     additionally uses $\Psi(f^{k+1}) \le \Psi(f^k)$ (which holds for exact line search on $[0, 1]$,
     whereas non-monotone open-loop or exponential-smoothing steps can increase $\Psi$ on individual
     iterations).
* **Counterexamples in Lean**: `Papers.arxiv_2403_04863.exists_beckmann_neg_lb_and_pos_augmented_fin2`,
  `Papers.arxiv_2403_04863.relativeGap_neg_of_bestLowerBound_neg`, and
  `Papers.arxiv_2403_04863.fwGap_div_bestLowerBound_lt_relativeGap_of_ascent`
  (`Papers/arxiv_2403_04863/RelativeGap.lean`).
* **Amended statements**: `Papers.arxiv_2403_04863.rel_suboptimality_le_relativeGap`,
  `Papers.arxiv_2403_04863.relativeGap_le_fwGap_div_bestLowerBound`,
  `Papers.arxiv_2403_04863.rel_suboptimality_beckmannPotential_le_augmented_relativeGap`, and
  `Papers.arxiv_2403_04863.augmented_relativeGap_le_fwGap_div` (`Papers/arxiv_2403_04863/RelativeGap.lean`).

---

### Routine Formalization Notes (Not Differences from the source text)

* **Scalar objective symbol in one-dimensional line-search notation**: Line 242 and Algorithms 1--5
  (lines 269, 316, 354, 393, 488) write $\gamma_k = \arg\min_{\gamma \in [0, 1]} (f^k + \gamma d^k)$
  as shorthand for $\arg\min_{\gamma \in [0, 1]} \Psi(f^k + \gamma d^k)$; `Papers.arxiv_2403_04863.IsExactLineSearchStep`
  evaluates $\Psi$ explicitly along the segment.
* **Non-degeneracy and domain guards**: Division-by-zero and boundary cases in the `N`-conjugate
  recurrence ($B_{k-m} \neq 0$, $\gamma_{k-m} \neq 1$, $1 + \sum_{i=1}^{N_{\mathrm{curr}}} \beta_i \neq 0$)
  and zero-vector norms in Fukushima's normalized directional derivative ($\nu_k \neq 0$, $w_k \neq 0$)
  are stated explicitly in the corresponding Lean signatures.

## Source & Attribution

* **Title**: *Модификации алгоритма Frank-Wolfe в задаче поиска равновесного распределения
  транспортных потоков* (*Modifications of the Frank-Wolfe algorithm in the problem of finding the
  equilibrium distribution of traffic flows*; arXiv metadata title: *Modifications of the
  Frank-Wolfe algorithm in the problem of finding an equilibrium distribution of traffic flows*)
* **Authors**: Igor N. Ignashin (Игорь Николаевич Игнашин; Moscow Institute of Physics and
  Technology) and Demyan V. Yarmoshik (Демьян Валерьевич Ярмошик; Moscow Institute of Physics and
  Technology; Kharkevich Institute for Information Transmission Problems, RAS)
* **Copyright**: Copyright © 2024 Igor N. Ignashin and Demyan V. Yarmoshik (retained under the
  source license)
* **Source**: <https://arxiv.org/abs/2403.04863>, formalized version `arXiv:2403.04863v1`
  (submitted 2024-03-07, `math.OC`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: The original paper is provided "as-is" and "as-available" without
  representations or warranties of any kind, as set forth in Section 5 (*Disclaimer of Warranties
  and Limitation of Liability*) of the `CC BY 4.0` legal code
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2403_04863.lean` and
  `Papers/arxiv_2403_04863/*.lean`) together with `Papers/arxiv_2403_04863/README.md` and
  `## Formalization Notes` constitute an AI-generated mathematical formalization adapted
  from the `arXiv:2403.04863v1` preprint, translating the mathematical definitions, algorithmic
  recurrences, and optimality/convergence statements into machine-checked Lean 4 proofs. No
  endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

* **Axiomatic foundation**: Every declaration exported by `Papers.arxiv_2403_04863` is proved in
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external `megatheorem`
  pillars or open-conjecture hypotheses are used.
* **Formalized content**:
  1. **Beckmann traffic equilibrium model (`\paragraph{Постановка задачи}`)**: directed road graphs,
     origin-destination simple-path flow polytopes $X$, continuous linear edge-path incidence map
     $\Theta$, compact convex edge-flow polytope $\{f = \Theta x \mid x \in X\}$, Bureau of Public
     Roads (BPR) link travel-time functions $\tau_e(f_e) = \bar{t}_e (1 + \rho (f_e / \bar{f}_e)^{1/\mu})$,
     separable potential $\Psi(f) = \sum_{e \in \mathcal{E}} \int_0^{f_e} \tau_e(z)\,dz$, closed-form
     integration, convexity and strict convexity, Fréchet gradient $\nabla \Psi(f) = \tau(f)$,
     analytical diagonal Hessian $\nabla^2 \Psi(f)$, Lipschitz smoothness on bounded flow sets,
     variational-inequality characterization of equilibrium flows, and shortest-path solution of the
     linearized subproblem.
  2. **Classical Frank-Wolfe and sublinear convergence (`\subparagraph{Frank-Wolfe}`, Algorithm 1)**:
     first-order Taylor approximation $\Psi_k(y)$, equivalence of minimizing $\Psi_k(y)$ and
     $\langle \nabla \Psi(f^k), y \rangle$, exact `[0, 1]` line search, running minimum Frank-Wolfe
     duality gap, `O(1 / \sqrt{k + 1})` minimum duality-gap convergence, `O(1 / (k + 1))` primal
     suboptimality convergence (for both exact line search and `2 / (k + 2)` open-loop steps), and
     specialization to `edgeFlowPolytope`.
  3. **Conjugate, Bi-conjugate, and `N`-conjugate Frank-Wolfe (`\subparagraph{Conjugate Frank-Wolfe}`,
     Algorithm 2, `\subparagraph{N-conjugate Frank-Wolfe}`, equations (1)--(18), Algorithm 5)**:
     residual directions $\overline{d^{k-m}} = (1 - \gamma_{k-m}) d^{k-m}$, telescoping target-sum
     and residual-difference expansions of $d^k$, off-diagonal cancellation under pairwise
     $H^k$-conjugacy, backward recurrence for $(\beta_m, \alpha_0, \alpha_m)$, extension of pairwise
     $H^k$-conjugacy from $\{1, \dots, N_{\mathrm{curr}}\}$ to $\{0, \dots, N_{\mathrm{curr}}\}$,
     uniqueness and solvability criterion (`1 + \sum_{i=1}^{N_{\mathrm{curr}}} \beta_i \neq 0`),
     specializations to CFW (`N = 1`, including `[0, \alpha_0]` clamping) and BFW (`N = 2`), and the
     active-window reset update (`\gamma_k > \gamma_{\max}`).
  4. **Fukushima and Weighted Fukushima Frank-Wolfe (`\subparagraph{Fukushima Frank-Wolfe}`,
     Algorithm 3, `\subparagraph{Weighted Fukushima Frank-Wolfe}`, Algorithm 4)**:
     sliding-window mean and weighted candidate directions, normalized directional-derivative
     comparison rule, equivalence between strict descent of the Fukushima direction and
     non-stationarity of the Frank-Wolfe iterate, one-step `L`-smoothness decrease, WFFW exponential
     smoothing recurrence $Q^k = (1 - W) Q^{k-1} + W s^k$ (and $\beta = 1 - W$ equivalence), closed
     geometric-weight formula, unit-sum normalization, small-`W` trajectory lag bound, and Beckmann
     specializations.
  5. **Relative-gap optimality bounds (`\paragraph{Эксперименты}`, lines 509--553)**:
     primal upper bound $UBD_k = \Psi(f^{k+1})$, linearization lower bound $LB_k$, Frank-Wolfe gap
     decomposition $LB_k = \Psi(f^k) - g^k$, running best lower bound $BLB_k$, relative-gap bound on
     relative primal suboptimality, comparison $RG_k \le g^k / BLB_k$, and unconditional positivity
     via the Mitradjieva-Lindberg free-flow lower bound.
* **Empirical benchmarks out of formal scope (`\paragraph{Эксперименты}`, lines 554--651)**:
  empirical wall-clock convergence plots (`Figures 1--7`) on public urban road-network datasets
  (`Anaheim`, `SiouxFalls`, `Barcelona`, `Chicago-Sketch`, `Terrassa-Asymmetric`, `Berlin-*`) report
  numerical experiments without mathematical theorem statements and are outside formal proof scope.
* **Statement discrepancies & formalization notes**: Six minor indexing, sign, denominator, and
  positivity/descent discrepancies in `arXiv:2403.04863v1` (plus routine typographical restorations
  such as supplying $\Psi$ inside $\arg\min_{\gamma \in [0, 1]} \Psi(\cdot)$) are documented in
  `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`template.tex`, `arXiv:2403.04863v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| `\paragraph{Постановка задачи}` (lines 172--215), analytical Hessian (line 292), shortest-path LP (lines 237, 249--262) | `Papers/arxiv_2403_04863/Beckmann.lean` | `Papers.arxiv_2403_04863.pathFlowPolytope`, `Papers.arxiv_2403_04863.edgeFlowMap`, `Papers.arxiv_2403_04863.edgeFlowPolytope`, `Papers.arxiv_2403_04863.bprEdgeCost`, `Papers.arxiv_2403_04863.beckmannPotential`, `Papers.arxiv_2403_04863.strictConvexOn_beckmannPotential`, `Papers.arxiv_2403_04863.hasFDerivWithinAt_beckmannPotential`, `Papers.arxiv_2403_04863.isMinOn_beckmannPotential_iff_variational`, `Papers.arxiv_2403_04863.bprHessianCLM`, `Papers.arxiv_2403_04863.lipschitzOnWith_bprTravelTime`, `Papers.arxiv_2403_04863.exists_shortestPath_isMinOn_edgeFlowPolytope` |
| `\subparagraph{Frank-Wolfe}` & Algorithm 1 `\label{alg::frank-wolfe}` (lines 217--277) | `Papers/arxiv_2403_04863/FrankWolfe.lean` | `Papers.arxiv_2403_04863.fwLinearApprox`, `Papers.arxiv_2403_04863.isMinOn_fwLinearApprox_iff`, `Papers.arxiv_2403_04863.fwStepDirection`, `Papers.arxiv_2403_04863.IsExactLineSearchStep`, `Papers.arxiv_2403_04863.minFWGapZero`, `Papers.arxiv_2403_04863.minFWGapOne`, `Papers.arxiv_2403_04863.minFWGapZero_le_of_lipschitzOnWith_grad`, `Papers.arxiv_2403_04863.primal_sub_le_of_lipschitzOnWith_grad_exactLineSearch`, `Papers.arxiv_2403_04863.beckmann_exactLineSearch_convergence_edgeFlowPolytope` |
| `\subparagraph{Conjugate Frank-Wolfe}`, Algorithm 2 `\label{alg::conjugate-frank-wolfe}`, `\subparagraph{N-conjugate Frank-Wolfe}` eqs. (1)--(18) & Algorithm 5 `\label{alg::N-conjugate-frank-wolfe}` (lines 279--323, 404--503) | `Papers/arxiv_2403_04863/NConjugate.lean` | `Papers.arxiv_2403_04863.residualDir`, `Papers.arxiv_2403_04863.nfwTarget`, `Papers.arxiv_2403_04863.nfwDirection`, `Papers.arxiv_2403_04863.nfwDirection_eq_expanded_traj`, `Papers.arxiv_2403_04863.inner_H_nfwDirection_eq_add_pairings`, `Papers.arxiv_2403_04863.nfwBeta`, `Papers.arxiv_2403_04863.nfwAlphaZero`, `Papers.arxiv_2403_04863.nfwAlpha`, `Papers.arxiv_2403_04863.isHConjugate_nfwDirection`, `Papers.arxiv_2403_04863.isPairwiseHConjugateOn_cons_nfwDirection`, `Papers.arxiv_2403_04863.eq_nfwAlpha_of_isHConjugate`, `Papers.arxiv_2403_04863.cfwAlpha`, `Papers.arxiv_2403_04863.isBiHConjugate_nfwDirection_two`, `Papers.arxiv_2403_04863.nfwWindowNext` |
| `\subparagraph{Fukushima Frank-Wolfe}`, Algorithm 3 `\label{alg::fukushima-frank-wolfe}`, `\subparagraph{Weighted Fukushima Frank-Wolfe}` & Algorithm 4 `\label{alg::weighted-fukushima-frank-wolfe}` (lines 325--401, 634--646) | `Papers/arxiv_2403_04863/Fukushima.lean` | `Papers.arxiv_2403_04863.fukushimaMeanTarget`, `Papers.arxiv_2403_04863.fukushimaWeightedTarget`, `Papers.arxiv_2403_04863.fukushimaWindowLag`, `Papers.arxiv_2403_04863.fukushimaDirection`, `Papers.arxiv_2403_04863.inner_fukushimaDirection_neg_iff_of_isMinOn`, `Papers.arxiv_2403_04863.fukushimaDirection_smooth_decrease`, `Papers.arxiv_2403_04863.wffwSmoothStep`, `Papers.arxiv_2403_04863.wffwSmoothSeq`, `Papers.arxiv_2403_04863.wffwSmoothSeq_eq_closed_form`, `Papers.arxiv_2403_04863.norm_wffwSmoothSeq_sub_le` |
| `\paragraph{Эксперименты}` relative-gap definitions & convexity bounds (lines 509--553) | `Papers/arxiv_2403_04863/RelativeGap.lean` | `Papers.arxiv_2403_04863.upperBoundVal`, `Papers.arxiv_2403_04863.linearizationLowerBound`, `Papers.arxiv_2403_04863.linearizationFWGap`, `Papers.arxiv_2403_04863.bestLowerBound`, `Papers.arxiv_2403_04863.relativeGap`, `Papers.arxiv_2403_04863.rel_suboptimality_le_relativeGap`, `Papers.arxiv_2403_04863.relativeGap_le_fwGap_div_bestLowerBound`, `Papers.arxiv_2403_04863.freeFlowLowerBound`, `Papers.arxiv_2403_04863.augmentedBestLowerBound` |
| Paper umbrella | `Papers/arxiv_2403_04863.lean` | Re-exports all five modules above |
