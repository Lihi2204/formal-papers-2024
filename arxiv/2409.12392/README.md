# Formalization of `arxiv-2409.12392`: Distributed Optimization Algorithm with Superlinear Convergence Rate

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of:

> Yeming Xu, Ziyuan Guo, Kaihong Lu, and Huanshui Zhang,
> *Distributed Optimization Algorithm with Superlinear Convergence Rate*, `arXiv:2409.12392v3`
> (`Superlinear_optimization_based_on_optimal_control.tex`).

## Formalization Notes

**Paper**: *Distributed Optimization Algorithm with Superlinear Convergence Rate*
(Yeming Xu, Ziyuan Guo, Kaihong Lu, Huanshui Zhang, `arXiv:2409.12392v3`)
**Staged source**: `Superlinear_optimization_based_on_optimal_control.tex`

Each entry below provides (with all Lean declarations scoped inside `namespace Papers.arxiv_2409_12392`):
(1) the exact source location, (2) a mathematical explanation of the discrepancy and counterexample,
(3) a compiling Lean disproof satisfying all remaining hypotheses, and
(4) a sharp amended Lean theorem or definition.

---

### Note 1 — Unguarded Diagonal Zero-Entry Equivalence for Network Weights

1. **Source location**: Section II, line 118:
   > "The weight $w_{ij} = 0$ if and only if $j \notin \mathcal{N}_i$, and $w_{ii} = 1 - \sum_{j \in \mathcal{N}_i} w_{ij} > 0$."
2. **Mathematical counterexample**: On any simple (loopless) graph $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ with $n \ge 1$ vertices, $i \notin \mathcal{N}_i$ for every node $i$. Applying the unguarded equivalence "$w_{ij} = 0 \iff j \notin \mathcal{N}_i$" at $j = i$ forces $w_{ii} = 0$, directly contradicting $w_{ii} > 0$.
3. **Lean 4 counterexample and formalization**:
   `not_forall_zero_iff_notMem_neighborSet_of_diag_pos`
   (`Papers/arxiv_2409_12392/ControlAlgorithm.lean`) proves that for every `[NeZero n]`, every `G : SimpleGraph (Fin n)`, and every `W : Matrix (Fin n) (Fin n) ℝ` with `∀ i, 0 < W i i`, one has `¬ ∀ i j, (W i j = 0 ↔ j ∉ G.neighborSet i)`.
4. **Formalization**:
   `IsConsensusWeight` (`Papers/arxiv_2409_12392/PenaltyObjective.lean`) restricts the zero-entry characterization to off-diagonal pairs `∀ i j, j ≠ i → (W i j = 0 ↔ j ∉ G.neighborSet i)`, from which both closed-neighborhood localization (`IsConsensusWeight.sum_insert_neighborFinset_smul`) and the diagonal balance formula $w_{ii} = 1 - \sum_{j \in \mathcal{N}_i} w_{ij}$ (`IsConsensusWeight.diag_eq_one_sub_sum_neighborFinset`) follow unconditionally.

---

### Note 2 — Misplaced Gradient Evaluation and Summation Scope in Decentralized Gradient Descent

1. **Source location**: Section II, Equation (4) (line 132):
   $$x_{k+1}^i = \sum_{j \in \mathcal{N}_i \cup \{i\}} w_{ij} x_k^j - \lambda \nabla f_i(x_k^j), \quad i = 1, \dots, n.$$
2. **Mathematical counterexample**: Expanding the $i$-th block of centralized penalty gradient descent $x_{k+1} = x_k - \lambda \nabla F(x_k) = Z x_k - \lambda \nabla h(x_k)$ (Equation (3), lines 128–129) yields $\left(\sum_{j \in \mathcal{N}_i \cup \{i\}} w_{ij} x_k^j\right) - \lambda \nabla f_i(x_k^i)$, where agent $i$ evaluates $\nabla f_i$ once at its own local state $x_k^i$ outside the neighbor sum. Placing $-\lambda \nabla f_i(x_k^j)$ inside $\sum_{j \in \mathcal{N}_i \cup \{i\}}$ evaluates $\nabla f_i$ at neighbor states $x_k^j$ and repeats the gradient subtraction across the closed neighborhood. On the two-agent complete graph $K_2$ with $W = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$, $\lambda = 1$, $f_0(y) = y^2$, $f_1(y) = 2y^2$, and $x = (1, 2)$, the true DGD step at agent $0$ equals $(\frac{1}{2}\cdot 1 + \frac{1}{2}\cdot 2) - 2 = -\frac{1}{2}$, whereas the literal summed formula gives $(\frac{1}{2}\cdot 1 - 2) + (\frac{1}{2}\cdot 2 - 4) = -\frac{9}{2}$.
3. **Lean 4 counterexample and formalization**:
   `Optimization.exists_dgdStep_ne_paperSumFormula` (`Papers/arxiv_2409_12392/ControlAlgorithm.lean`) exhibits the two-agent consensus network above satisfying `IsConsensusWeight G W` and smooth local objectives where `dgdStep f W 1 xOff 0 ≠ ∑ j ∈ insert 0 (G.neighborFinset 0), (W 0 j • xOff j - (1 : ℝ) • gradient (f 0) (xOff j))`.
4. **Formalization**:
   `Optimization.dgdStep_apply_of_isConsensusWeight` (`Papers/arxiv_2409_12392/PenaltyObjective.lean`) proves `dgdStep f W lam x i = (∑ j ∈ insert i (G.neighborFinset i), W i j • x j) - lam • gradient (f i) (x i)` for every `IsConsensusWeight G W` and differentiable `f`.

---

### Note 3 — Sign Discrepancy Before the Future-Step Hessian Sum in Lemma 1

1. **Source location**: Section III-A, Lemma 1, Equation (13) (line 210):
   $$g_k = -\left[R + \nabla^2 h(x_k) + \frac{1}{\lambda}(I - Z)\right]^{-1} \left[\nabla h(x_k) + \frac{1}{\lambda}(I - Z)x_k + \sum_{t=k+1}^{N}\left(\nabla h(x_t) + \frac{1}{\lambda}(I - Z)x_t - \left(\nabla^2 h(x_t) + \frac{1}{\lambda}(I - Z)\right)g_t\right)\right].$$
2. **Mathematical counterexample**: Under $x_{t+1} = x_t + g_t$ (Equation (12), line 208), the index-$s$ summand ($s = t + 1 \in \{k + 2, \dots, N + 1\}$) in the Taylor control law (11) (line 203) is
   $$\nabla h(x_t) + \nabla^2 h(x_t)(x_{t+1} - x_t) + \frac{1}{\lambda}(I - Z)x_{t+1} = \nabla h(x_t) + \frac{1}{\lambda}(I - Z)x_t + \left(\nabla^2 h(x_t) + \frac{1}{\lambda}(I - Z)\right)g_t,$$
   carrying a **$+$ sign** before $(\nabla^2 h(x_t) + \frac{1}{\lambda}(I - Z))g_t$ rather than the printed $-$ sign. For $n = p = 1$, $N = 1$, $R = I$, $W = [1]$, $\lambda = 1$, $f_0(y) = \frac{1}{2}y^2$, $x_0 = 5$, $g_0 = -3$, and $g_1 = -1$ (so $x_1 = 2, x_2 = 1$), both $g_1 = -1$ and $g_0 = -3$ satisfy $g_k = \text{taylorControlLaw}_k$, whereas evaluating the printed minus-sign formula at $k = 0$ yields $-\frac{1}{2}(5 + (2 - (-1))) = -4 \ne -3$.
3. **Lean 4 counterexample and formalization**:
   `Optimization.exists_taylorControlLaw_ne_paperMinusFormula` (`Papers/arxiv_2409_12392/ControlAlgorithm.lean`) constructs this smooth strongly convex scalar instance satisfying $x_{t+1} = x_t + g_t$ and $g_k = \text{taylorControlLaw}_k$ for all $k \le 1$ on which the printed minus-sign right-hand side evaluates to $-4 \ne -3 = g_0$.
4. **Formalization**:
   `Optimization.forall_eq_taylorControlLaw_iff_recursion` (`Papers/arxiv_2409_12392/ControlAlgorithm.lean`) proves the exact two-way equivalence between $g_k = \text{taylorControlLaw}_k$ (Equation (11)) and the backward recursion with $+$ before $(\nabla^2 h(x_t) + \frac{1}{\lambda}(I - Z))g_t$ along any trajectory $x_{t+1} = x_t + g_t$.

---

### Note 4 — Omitted Peano/Taylor Remainder in the Non-Asymptotic Bound of Theorem 1

1. **Source location**: Section IV, Theorem 1 statement (lines 346–351) and proof step (line 362):
   > "Under Assumption 1, if $\eta$ satisfies $0 < \eta < \frac{2}{a}$ and the sequence $\{x_k\}$ generated by the DOBOC algorithm converges, then $\|x_{k+1} - x_*\| \le c^{k+1}\|x_k - x_*\|$, where $c = \|I - \eta \nabla^2 F(x_*)\| < 1$."
2. **Mathematical counterexample**: Line 362 of the paper's proof replaces $\hat{g}_k(x_k)$ by its first-order Taylor expansion $\hat{g}_k(x_*) + \nabla \hat{g}_k(x_*)(x_k - x_*)$ via `$\approx$` and drops the Peano remainder $o(\|x_k - x_*\|)$ on line 367 to assert the literal remainderless inequality $\|x_{k+1} - x_*\| \le c^{k+1}\|x_k - x_*\|$. On smooth non-quadratic objectives satisfying every hypothesis of Theorem 1 (including $x_k \to x_*$):
   - When $\eta = \frac{1}{6}$ and $F''(0) = 6$, one has $c = |1 - \eta F''(0)| = 0 \in [0, 1)$, so $c^{k+1}\|x_k - x_*\| = 0$, while for $F(t) = \frac{7}{2}t^2 - \frac{1}{4}(1 - \cos(2t))$ ($F''(t) = 7 - \cos(2t) \in [6, 8]$) starting at $x_0 = \frac{1}{4}$, the DOBOC iterates satisfy $x_k \to 0$ with $x_{k+1} > 0$ for **every** $k \in \mathbb{N}$ — refuting both the universal bound ($\forall k$) and the eventual bound ($\forall^\infty k$).
   - Even when $0 < c < 1$, for $F(t) = \frac{7}{2}t^2 + \frac{1}{4}(1 - \cos(2t))$ ($F''(t) = 7 + \cos(2t) \in [6, 8]$) with $\eta = \frac{1}{16}$ ($c = \frac{1}{2}$) and $x_0 = \frac{\pi}{2}$, the DOBOC iterates converge globally to $x_* = 0$, yet $\|x_1 - x_*\| = \frac{9\pi}{32} > \frac{\pi}{4} = c^1 \|x_0 - x_*\|$.
3. **Lean 4 counterexample and formalization**:
   - `Optimization.exists_dobocIter_not_le_pow_opNorm_pos` (`Papers/arxiv_2409_12392/SuperlinearConvergence.lean`): refutes `∀ k, ‖x_{k+1} - x_*‖ ≤ c ^ (k + 1) * ‖x_k - x_*‖` with $0 < c = \frac{1}{2} < 1$ under all unmodified Theorem 1 hypotheses.
   - `Optimization.exists_dobocIter_not_eventually_le_pow_opNorm` (`Papers/arxiv_2409_12392/SuperlinearConvergence.lean`): refutes both `∀ k` and `∀ᶠ k in atTop` when $c = 0$ under all unmodified Theorem 1 hypotheses.
4. **Adjusted formulations**:
   - **Unmodified hypotheses ($C^2$ Assumption 1 only)**: `Optimization.dobocIter_sub_linearized_isLittleO`, `Optimization.dobocIter_sub_isLittleO`, and `Optimization.convergesQSuperlinearlyTo_dobocIter` (`Papers/arxiv_2409_12392/SuperlinearConvergence.lean`) prove both the exact Peano asymptotic $x_{k+1} - x_* - (I - \eta \nabla^2 F(x_*))^{k+1}(x_k - x_*) = o(\|x_k - x_*\|)$ and local $Q$-superlinear convergence `ConvergesQSuperlinearlyTo (dobocIter f W lam eta x₀) xStar` under the exact Theorem 1 hypotheses (assuming $x_k \to x_*$, since Theorem 1 writes "converges" and $x_*$ is the unique fixed point of the limit Newton operator; note `dobocIter` converges to $x_*$ on the intended domain).
   - **Exact constant-Hessian case**: `Optimization.norm_dobocIter_sub_le_pow_of_hessianOperator_const` proves the literal global inequality `‖x_{k+1} - x_*‖ ≤ c ^ (k + 1) * ‖x_k - x_*‖` whenever each $f_i$ has constant Hessian.
   - **Quantitative Lipschitz-Hessian bound**: `Optimization.norm_dobocIter_sub_le_of_hasLipschitzHessian` proves the global non-asymptotic inequality `‖x_{k+1} - x_*‖ ≤ ‖1 - eta • ∇² F(x_k)‖ ^ (k + 1) * ‖x_k - x_*‖ + (L / (2 * m)) * ‖x_k - x_*‖ ^ 2` under Assumption 2.

---

### Note 5 — Exponent Misprint $(2a)^{2/3}$ vs $(2a)^{3/2}$ and Zero-Denominator Degeneracy in Theorem 2

1. **Source location**: Section IV, Theorem 2, lines 435 and 461:
   $$\eta < \min\left\{\frac{m}{a^2 K^2}, \left[\frac{6m^5}{a^4 (2a)^{\frac{2}{3}} K^3 L (F(x_0) - F(x_*))^{\frac{1}{2}}}\right]^{\frac{1}{2}}\right\}.$$
2. **Mathematical counterexamples**:
   - **(5a) Exponent misprint $(2a)^{2/3}$ vs $(2a)^{3/2}$**: In line 441 and line 459, the cubic error coefficient in $\epsilon = \beta_0$ is $\frac{a^3 (2a)^{3/2} \eta^3 K^3 L}{6 m^3}(F(x_0) - F(x_*))^{1/2}$ (inherited from Lemma 5, Equation (30)). Requiring $\frac{m^2 \eta}{a}$ to dominate that cubic term yields $(2a)^{3/2}$ in the denominator of $\eta^2$, whereas lines 435 and 461 misprint $(2a)^{2/3}$. Whenever $2a > 1$, the printed bound is larger by a factor of $(2a)^{5/12}$. On $K_2$ with $W = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$, $\lambda = 1$, $f_i(y) = 15 y^2 + \frac{1}{4}(1 - \cos(2y))$ ($m = 29, M = 31, a = 32$, so $(2a)^{2/3} = 16$ while $(2a)^{3/2} = 512$, $L = 2$), $K = 1$, $x_* = 0$, $x_0 = (10^5, 10^5)$, and $\eta = 10^{-3}$, every printed inequality in Lemma 5 (Equation (29)) and Theorem 2 (line 435) holds strictly, yet $\epsilon < 0$, giving a counterexample to $0 < \epsilon < 1$ and causing $(1 - \epsilon)(F(x_0) - F(x_*)) > F(x_0) - F(x_*)$.
   - **(5b) Degenerate denominator when $L = 0$ or $x_0 = x_*$**: Assumption 2 allows $L = 0$ (e.g., quadratic $f_i$) and initialization allows $x_0 = x_*$ ($F(x_0) = F(x_*)$), making the literal denominator $a^4 (2a)^{3/2} K^3 L (F(x_0) - F(x_*))^{1/2} = 0$ (which totalizes the quotient to $0$ in Lean and makes $0 < \eta < \min(\dots, 0)$ inconsistent).
3. **Lean 4 counterexample and formalization**:
   - `Optimization.exists_dobocKLinearRate_neg_of_two_thirds_exponent` (`Papers/arxiv_2409_12392/LinearConvergence.lean`): exhibits the two-agent smooth non-quadratic instance above satisfying all printed bounds with $(2a)^{2/3}$ while proving `dobocKLinearRate m a eta K L (F x₀ - F xStar) < 0`.
   - `Optimization.dobocKStepBound_eq_zero_and_not_exists_pos_of_degenerate` (`Papers/arxiv_2409_12392/LinearConvergence.lean`): proves that when `L = 0 ∨ fx₀ = fxStar`, the literal step-size quotient evaluates to `0` and admits no `0 < eta`.
4. **Adjusted formulations**:
   - `Optimization.dobocKIter_linear_convergence` (`Papers/arxiv_2409_12392/LinearConvergence.lean`): proves Theorem 2 (`0 < ε < 1`, monotone rates `ε ≤ β_k ≤ β_{k+1} < 1` without requiring $m < a$, global geometric bound `F(x_k) - F(x_*) ≤ (1 - ε)^k (F(x_0) - F(x_*))`, `F(x_k) → F(x_*)`, and `x_k → x_*`) under the repaired `(2 * a) ^ (3 / 2 : ℝ)` quotient bound with explicit positivity guards `0 < L` and `x₀ ≠ xStar`.
   - `Optimization.dobocKIter_linear_convergence_of_mul_sq_lt` (`Papers/arxiv_2409_12392/LinearConvergence.lean`): proves the cleared-denominator generalization `a ^ 4 * (2 * a) ^ (3 / 2) * K ^ 3 * L * (F x₀ - F xStar) ^ (1 / 2) * eta ^ 2 < 6 * m ^ 5`, which requires neither `0 < L` nor `x₀ ≠ xStar` and covers quadratic objectives (`L = 0`) and `x₀ = xStar` seamlessly.

## Source & Attribution

- **Title**: *Distributed Optimization Algorithm with Superlinear Convergence Rate*
- **Author(s)**: Yeming Xu, Ziyuan Guo, Kaihong Lu, Huanshui Zhang
- **Copyright**: Copyright © 2024 Yeming Xu, Ziyuan Guo, Kaihong Lu, Huanshui Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.12392v3 (`arXiv:2409.12392v3`); DOI: https://doi.org/10.1007/s11432-025-4848-2; Sci China Inf Sci, 2026, 69: 199203
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

The paper studies cooperative consensus minimization $f(y) = \sum_{i=1}^n f_i(y)$ on $\mathbb{R}^p$ over an $n$-agent undirected network $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ equipped with a symmetric doubly stochastic consensus matrix $W$. Passing to the quadratic penalty function
$$F(x) = \sum_{i=1}^n f_i(x^i) + \frac{1}{2\lambda} x^\top (I - (W \otimes I_p)) x$$
on the product Hilbert space $(\mathbb{R}^p)^n$ (`Optimization.MultiAgentSpace n p`), the paper casts iterative optimization $x_{k+1} = x_k + u_k$ as a finite-horizon optimal control problem, derives costate forward-backward difference equations via the discrete Pontryagin maximum principle, linearizes the noncausal optimal control law via first-order Taylor expansion, and introduces two distributed second-order algorithms that avoid inverting the dense penalty Hessian:

1. **DOBOC** (`Optimization.dobocIter`, Algorithm 1): performs $k$ inner neighbor-communication rounds at outer iteration $k$ to approximate the Newton direction via truncated Neumann series, achieving local **$Q$-superlinear convergence** to the unique global minimizer $x_*$ of $F$ under $C^2$ strong convexity/smoothness alone (`0 < eta < 2 / a`).
2. **DOBOC-$K$** (`Optimization.dobocKIter`, Algorithm 2): fixes the inner communication budget to $K \ge 1$ rounds per outer step (recovering decentralized gradient descent at $K = 1, \eta = \lambda$), achieving **global linear convergence** $F(x_k) - F(x_*) \le (1 - \epsilon)^k (F(x_0) - F(x_*))$ under $L$-Lipschitz local Hessians.

## Module Structure

All formal declarations are scoped inside `namespace Papers.arxiv_2409_12392` (with sub-namespaces `Papers.arxiv_2409_12392` and `Papers.arxiv_2409_12392.Optimization`).

* `Papers/arxiv_2409_12392.lean` — Top-level umbrella re-exporting all five modules.
* `Papers/arxiv_2409_12392/PenaltyObjective.lean` — Sections I–II: `IsConsensusWeight`, `Optimization.MultiAgentSpace` (`PiLp 2`), `Optimization.consensusObj`, `Optimization.networkCost`, `Optimization.networkHess`, `Optimization.consensusMix`, `Optimization.penaltyObj`, Fréchet gradient/Hessian formulas, `Optimization.dgdStep`, and finite-horizon optimal control (`Optimization.ocpState`, `Optimization.ocpCost`, dynamic-programming tail split).
* `Papers/arxiv_2409_12392/ControlAlgorithm.lean` — Section III + Sections II–III formalization notes disproofs: Pontryagin costate recursion and convex sufficiency (`Optimization.ocpCostate`, `Optimization.ocpCost_pontryagin_eq_zero_of_isLocalMin`, `Optimization.isMinOn_ocpCost_of_pontryagin`), Taylor control law (`Optimization.taylorControlLaw`, `Optimization.forall_eq_taylorControlLaw_iff_recursion`), centralized Newton limit at $R = 0$, DOBOC and DOBOC-$K$ distributed closed-neighborhood updates, geometric/inverse-Hessian identities, DGD specializations, and convergence of `dobocDir` to the Newton step.
* `Papers/arxiv_2409_12392/PenaltySpectrum.lean` — Section IV spectral & calculus foundations: `Optimization.HasBoundedLocalHessians` (Assumption 1), `Optimization.minDiagWeight`, `Optimization.penaltySmoothConst`, consensus Laplacian quadratic-form identity, Loewner and eigenvalue confinement in $[m, a]$ (Proposition 1), strong convexity, smoothness, unique `Optimization.penaltyMinimizer`, Polyak–Łojasiewicz bounds, `Optimization.penaltyHessEquiv`, strict contraction $\|I - \eta \nabla^2 F(x)\| < 1$ for $0 < \eta < 2/a$, and cubic Taylor upper bound under Assumption 2 (Lemma 4).
* `Papers/arxiv_2409_12392/SuperlinearConvergence.lean` — Section IV, Theorem 1: exact Fréchet derivative $(I - \eta \nabla^2 F(x_*))^{k+1}$ of `dobocStep` at $x_*$ under $C^2$ regularity, Peano remainder asymptotic, local $Q$-superlinear convergence (`Optimization.convergesQSuperlinearlyTo_dobocIter`), global $c^{k+1}$ contraction for constant-Hessian objectives, quantitative quadratic remainder under Lipschitz Hessians, and Note 4 disproofs.
* `Papers/arxiv_2409_12392/LinearConvergence.lean` — Section IV, Lemma 5 & Theorem 2: spectral filter and preconditioned inverse-Hessian positivity, one-step suboptimality inequality (`Optimization.dobocKIter_sub_min_le`), contraction rate `Optimization.dobocKLinearRate`, division-free and guarded-quotient global linear convergence (`Optimization.dobocKIter_linear_convergence_of_mul_sq_lt`, `Optimization.dobocKIter_linear_convergence`), Note 5 disproofs, and a 3-agent sparse path-graph non-quadratic witness.

## Formalization Context

* **Formalization notes (`## Formalization Notes`)**: Five localized source inaccuracies (diagonal vs off-diagonal neighbor support on line 118, gradient summation scope in Equation (4), minus-sign typo in Lemma 1 line 210, omitted Peano remainder in Theorem 1 line 349, and exponent misprint $(2a)^{2/3}$ vs $(2a)^{3/2}$ plus zero-denominator guard in Theorem 2 line 435) are accompanied by compiling Lean counterexamples and sharp amended theorems.
* **Intended-domain joint witnesses**:
  - `Optimization.linearConvergence_threeAgent_sparse_witness`: connected 3-agent sparse path graph $0 - 1 - 2$ ($G \ne \top, G \ne \bot, W_{02} = 0$), heterogeneous non-quadratic $C^2$ local costs ($m = 4, M = 7, a = 8, L = 2 > 0$), multi-round inner communication $K = 2$, and off-consensus initial state $x_0 \ne x_*$, jointly satisfying all hypotheses of Lemma 5 and Theorem 2.
  - `Optimization.superlinearConvergence_twoAgent_witness` and `Optimization.penaltySpectrum_twoAgent_witness`: heterogeneous multi-agent network witnesses for Proposition 1 and Theorem 1.
