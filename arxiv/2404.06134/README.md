# The Turnpike Property for High-Dimensional Interacting Agent Systems in Discrete Time

Lean 4 formalization of Martin Gugat, Michael Herty, Jiehong Liu, and Chiara Segala, *The turnpike property for high-dimensional interacting agent systems in discrete time* (`arXiv:2404.06134v1`).

## Formalization Notes

Formalization notes for Martin Gugat, Michael Herty, Jiehong Liu, and Chiara Segala, *The turnpike property for high-dimensional interacting agent systems in discrete time* (`arXiv:2404.06134v1`, `ghls24_turnpikenumerics.tex`, compiled lines 1–657). All statements below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Uniform Kernel Bound Misprint in Section 2, Eq. (5)

- **Source statement**: Section 2, Eq. (5) writes
  $$P \in C^1(\mathbb{R}^{d\times d}), \; P(0,0) = 0, \; \|P\|_\infty \le 0.$$
- **Note**: Because $\|P\|_\infty = \sup_{x,y} |P(x, y)| \ge 0$, requiring $\|P\|_\infty \le 0$ forces $P(x, y) = 0$ identically for all $x, y \in \mathbb{R}^d$, excluding every non-trivial interacting agent kernel (including the kernels used in Section 5 and bounded kernels used in Lemma 3.2 via $\|P\|$).
- **Compiling counterexample & formalization**:
  - `Papers.arxiv_2404_06134.isBoundedKernel_zero_implies_eq_zero` (`TurnpikeAndUniformity.lean`) proves `IsBoundedKernel P 0 → ∀ x y, P x y = 0`.
  - `Papers.arxiv_2404_06134.IsBoundedKernel P C_P` (`Defs.lean`) captures the intended uniform bound `0 ≤ C_P ∧ ∀ x y, |P x y| ≤ C_P` used throughout Lemma 3.2 (`discreteCost_cheapControlSeq_le`, `cheap_controllable`) and Section 4 (`uniform_turnpike_on_Ioo`).

### 2. Parameter Range in Strict Dissipativity (Section 3.1, Lemma 3.1)

- **Source statement**: Lemma 3.1 (Section 3.1) asserts that for any $\gamma > 0$, the discrete-time optimal control problem is strictly dissipative with storage $S = 0$, supply rate $\omega(\psi^i, u^i) = g(\psi^i, u^i) - g(\psi^{(\sigma)}, u^{(\sigma)})$, and comparison function $\alpha(x) = \frac{\gamma}{2 N} x^2$. In the proof, the bound
  $$\frac{\gamma}{N} \sum_{k=1}^N \left( \|\psi_k^i - \psi_k^{(\sigma)}\|^2 + \|u_k^i - u_k^{(\sigma)}\|^2 \right) \le \frac{1}{N} \left( \|\psi^i - \bar{\psi}\|_N^2 + \gamma \|u^i\|_N^2 \right)$$
  is applied without stating $\gamma \le 1$.
- **Note**: For $\gamma > 2$ (and $d \ge 1$), taking $u^i = 0$ and $\psi_k^i = \bar{\psi} + e_1$ for every agent $k \in \{1, \dots, N\}$ gives $\|\psi^i - \bar{\psi}\|_N^2 = N$, so
  $$h \, \alpha(\|\psi^i - \bar{\psi}\|_N + \|0\|_N) = h \frac{\gamma}{2 N} N = h \frac{\gamma}{2} > h = h \, \omega(\psi^i, 0),$$
  violating the strict dissipativity inequality when $S = 0$.
- **Compiling counterexample & formalization**:
  - `Papers.arxiv_2404_06134.not_strict_dissipativity_of_gt_two` (`DissipativityAndCheapControl.lean`) proves `¬ IsStrictlyDissipative P γ ψBar h (fun _ ↦ 0) (fun x ↦ (γ / (2 * N)) * x ^ 2)` whenever `0 < d`, `0 < N`, `0 < h`, and `2 < γ`.
  - `Papers.arxiv_2404_06134.strict_dissipativity_general` (`DissipativityAndCheapControl.lean`) establishes strict dissipativity for all $\gamma > 0$ using $\alpha(x) = \frac{\min(1, \gamma)}{2 N} x^2$, and `strict_dissipativity` recovers $\alpha(x) = \frac{\gamma}{2 N} x^2$ under the exact hypothesis $0 < \gamma \le 1$.

### 3. Lower Bound on $h r_1$ in the Proof of Theorem 2.2 (Section 3.3)

- **Source statement**: For $r_1 = \lfloor (1 - \lambda) M \rfloor$ with $M = (T - t_0)/h$ and $\lambda \in (0, 1)$, the end of the proof of Theorem 2.2 in Section 3.3 states that "the product $h r_1$ is bounded from below by $(1 - \lambda) T$."
- **Note**: Because $r_1 = \lfloor (1 - \lambda) M \rfloor \le (1 - \lambda) M$ and $M h = T - t_0$, $h r_1$ is bounded *above* by $(1 - \lambda)(T - t_0)$, not below by $(1 - \lambda) T$. In particular, whenever $(1 - \lambda) M < 1$ (for example, $t_0 = 0$, $T = 1$, $h = 1$, $M = 1$, $\lambda = 1/2$), we have $r_1 = 0$, so $h r_1 = 0 < (1 - \lambda) T = 1/2$ and Section 3.3, Eq. (27) ($\tilde{C}_1 = \tilde{C}_0^2 / (h r_1)$) divides by zero.
- **Compiling counterexample & formalization**:
  - `Papers.arxiv_2404_06134.floor_step_product_lt_target_example` (`TurnpikeAndUniformity.lean`) verifies $h \lfloor (1 - \lambda) M \rfloor = 0 < (1 - \lambda) T$ for $t_0 = 0, T = 1, h = 1, M = 1, \lambda = 1/2$.
  - `Papers.arxiv_2404_06134.turnpike_bound_of_horizon_ge` (`TurnpikeAndUniformity.lean`) handles all horizons $T - t_0 \ge \tau_0 > 0$: when $(1 - \lambda) M \ge 2$, the floor inequality $r_1 > (1 - \lambda) M - 1 \ge \frac{1}{2}(1 - \lambda) M$ yields $h r_1 \ge \frac{1}{2}(1 - \lambda)(T - t_0) > 0$; when $(1 - \lambda) M < 2$, the tail sum is bounded directly by the full-horizon cheap-control estimate $C_0 \alpha(\|\psi^0 - \bar{\psi}\|_N)$. Setting $\tau_0 = h$ covers every grid horizon $T > t_0$ with $T - t_0 = M h$ (`hasInteriorTurnpikeDecay_of_turnpike_property`).

### 4. Monotonicity Direction of $\tilde{C}_0(h)$ on $(0, 1/\beta)$ (Section 4)

- **Source statement**: For
  $$\tilde{C}_0(h) = \frac{1}{2\beta - h\beta^2}\left[\frac{2}{\gamma} + 4\left(\beta^2 + 2\beta\|P\| + 2\|P\|^2\right)\right]$$
  and $\tilde{D}_0 = \lim_{h \to 0^+} \tilde{C}_0(h)$, Section 4 writes that "$\tilde{C}_0(\cdot)$ is strictly decreasing with respect to $h$. Hence, for all $h \in (0, \frac{1}{\beta})$ we have the inequality $\tilde{D}_0 < \tilde{C}_0(h) \le 2\tilde{D}_0$."
- **Note**: On $(0, 1/\beta)$, the denominator $h \mapsto 2\beta - h\beta^2$ is positive and strictly *decreasing* (from $2\beta$ down to $\beta$), so its reciprocal $\tilde{C}_0(h)$ is strictly *increasing* with respect to $h$, which is the direction consistent with the paper's immediately following inequality $\tilde{D}_0 < \tilde{C}_0(h) \le 2\tilde{D}_0$.
- **Formalization**:
  - `Papers.arxiv_2404_06134.strictMonoOn_cheapControlConst` (`TurnpikeAndUniformity.lean`) proves `StrictMonoOn (cheapControlConst γ C_P β) (Set.Ioo 0 (1 / β))`, and `cheapControlLimitConst_lt_cheapControlConst` and `cheapControlConst_le_two_mul_limit` prove $\tilde{D}_0 < \tilde{C}_0(h) \le 2\tilde{D}_0$ for all $h \in (0, 1/\beta)$.

## Source & Attribution

- **Title**: *The turnpike property for high-dimensional interacting agent systems in discrete time*
- **Author(s)**: Martin Gugat, Michael Herty, Jiehong Liu, Chiara Segala
- **Copyright**: Copyright © 2024 Martin Gugat, Michael Herty, Jiehong Liu, Chiara Segala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06134 (`arXiv:2404.06134v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, and theorems in Sections 2–4 of `arXiv:2404.06134v1` (`ghls24_turnpikenumerics.tex`, lines 1–657) are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Discrete-time multi-agent optimal control & Bellman optimality (Section 2)**: explicit-Euler discretization of $N$-agent interacting dynamics in $\mathbb{R}^d$, multi-agent Euclidean norm $\|\cdot\|_N$, running tracking-plus-Tikhonov cost $g$, finite-horizon cost $J_N^{(h, t_0, T)}$, existence of finite-horizon optimal controls via finite-dimensional compactness and coercivity, static consensus optimality at $(\bar{\psi}, 0)$, and the discrete dynamic programming principle.
- **Strict dissipativity, stabilizing feedback, and cheap controllability (Section 3)**: strict dissipativity with storage $S = 0$ and quadratic comparison function $\alpha(x) = \frac{\min(1, \gamma)}{2 N} x^2$ (reducing to $\frac{\gamma}{2 N} x^2$ for $0 < \gamma \le 1$), geometric contraction and exponential decay of the discrete Lyapunov functional $L_N^i$ at rate $(1 - h\beta)^2$ under the drift-cancelling consensus feedback law, and cheap controllability with $\varepsilon_0 = 0$.
- **Interior turnpike property and vanishing step-size limit (Sections 2, 3.3, and 4)**: interior turnpike decay on $[\lfloor (1-\lambda)M \rfloor, M - 1]$ for all horizons $T - t_0 \ge \tau_0 > 0$, limit $\lim_{h \to 0^+} \tilde{C}_0(h) = \tilde{D}_0$, strict monotonicity and sandwiching $\tilde{D}_0 < \tilde{C}_0(h) \le 2\tilde{D}_0$ on $(0, 1/\beta)$, and $h$-uniform cheap controllability and interior turnpike estimates.
- **Boundary of formalization**: Section 5 (*Numerical experiments*, lines 471–623) presents Matlab/IPOPT computational simulations and plots rather than formal theorems; its analytical observation that uncontrolled dynamics with a symmetric interaction kernel $P(x, y) = P(y, x)$ conserves the total agent sum $\sum_{k=1}^N \psi_k^i$ is formalized in `DynamicProgramming.lean`.

Minor mathematical discrepancies in the preprint statements (such as the parameter restriction $0 < \gamma \le 1$ for $\alpha(x) = \frac{\gamma}{2 N} x^2$, the floor/initial-time bound on $h r_1$, and the monotonicity direction of $\tilde{C}_0(h)$) are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

| Module | Key Declarations | Preprint Reference |
|:--- |:--- |:--- |
| [`Papers/arxiv_2404_06134.lean`](Papers/arxiv_2404_06134/) | Public re-export of all paper modules | `arXiv:2404.06134v1` |
| [`Defs.lean`](Papers/arxiv_2404_06134/Defs.lean) | `AgentState`, `agentNormSq`, `agentNorm`, `discreteLyapunov`, `IsBoundedKernel`, `IsSymmetricKernel`, `agentDrift`, `eulerStep`, `eulerTrajectory`, `runningCost`, `discreteCost`, `optimalValue`, `IsOptimalControl`, `IsStationaryPair`, `supplyRate`, `HasInteriorTurnpikeDecay`, `IsStrictlyDissipative`, `IsCheaplyControllable` | Section 2, Eqs. (3)–(12), Definition 2.1; Section 3.1, Definition 3.1; Section 3.2, Definition 3.2; Section 3.3, Lemma 3.3 |
| [`DynamicProgramming.lean`](Papers/arxiv_2404_06134/DynamicProgramming.lean) | `static_problem_optimal`, `runningCost_eq_zero_iff`, `eulerTrajectory_constAgentState_zero`, `optimalValue_constAgentState_eq_zero`, `uncontrolled_sum_eq_of_symmetric`, `discreteCost_add`, `optimalValue_le_add`, `isOptimalControl_shift`, `isOptimalControl_shift_of_times`, `exists_isOptimalControl` | Section 2, Lemma 2.1, Eqs. (11)–(13); Section 5 (symmetric-kernel sum conservation) |
| [`DissipativityAndCheapControl.lean`](Papers/arxiv_2404_06134/DissipativityAndCheapControl.lean) | `strict_dissipativity_general`, `strict_dissipativity`, `not_strict_dissipativity_of_gt_two`, `cheapFeedbackControl`, `cheapClosedLoopTrajectory`, `cheapControlSeq`, `discreteLyapunov_cheapClosedLoop_succ`, `discreteLyapunov_cheapClosedLoop`, `agentNormSq_cheapControlSeq_le`, `discreteCost_cheapControlSeq_le`, `cheapControlConst`, `cheapControlConstGeneral`, `cheap_controllable_general`, `cheap_controllable` | Section 3.1, Lemma 3.1; Section 3.2, Lemma 3.2, Eqs. (18)–(20); Section 3.3, Lemma 3.3 |
| [`TurnpikeAndUniformity.lean`](Papers/arxiv_2404_06134/TurnpikeAndUniformity.lean) | `integral_bound_of_dissipative_cheap`, `exists_small_interior_step`, `interior_turnpike_bound_of_dissipative_cheap`, `turnpike_bound_of_horizon_ge`, `turnpike_interior_bound`, `turnpike_interior_bound_general`, `turnpike_property`, `hasInteriorTurnpikeDecay_of_turnpike_property`, `hasInteriorTurnpikeDecay_general`, `cheapControlConst_eq_inv_quad`, `cheapControlLimitConst`, `tendsto_cheapControlConst_nhdsWithin_zero`, `strictMonoOn_cheapControlConst`, `cheapControlLimitConst_lt_cheapControlConst`, `cheapControlConst_le_two_mul_limit`, `uniform_cheap_controllable_on_Ioo`, `uniform_turnpike_on_Ioo`, `intendedDomain_turnpike_witness` | Section 2, Theorem 2.2; Section 3.3; Section 4 |
