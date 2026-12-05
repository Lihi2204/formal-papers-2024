# Distributed Alternating Gradient Descent for Convex Semi-Infinite Programs over a Network

Lean 4 formalization of *Distributed alternating gradient descent for convex semi-infinite programs over a network* (`arXiv:2408.11937`) by Ashwin Aravind, Debasish Chatterjee, and Ashish Cherukuri.

## Formalization Notes

The items below record the boundary, regularity, and formula adjustments made explicit during the Lean 4 formalization of Ashwin Aravind, Debasish Chatterjee, and Ashish Cherukuri, *Distributed alternating gradient descent for convex semi-infinite programs over a network* (`arXiv:2408.11937`). Each item cites the exact compiled source location; items 1–4 are accompanied by compiling Lean counterexamples on genuine mathematical carriers, while items 5–6 document algebraic scaling corrections.

### 1. Self-Loop Condition in Network Transition Convergence (`lem:graph_flow`)

- **Source location**: `S1_Pre_Network.tex` (Assumption `asmp:graph`, `(G1)`–`(G3)`, lines 3–12) and `S3_Lemmas.tex` (Lemma `lem:graph_flow`, lines 227–238).
- **Note**: Assumption `asmp:graph` stipulates `(G1)` doubly stochastic weight matrices $A^k$, `(G2)` positive entry lower bound $a^k_{ij} > 0 \implies a^k_{ij} \ge \epsilon \in (0, 1)$, and `(G3)` $T$-strong connectivity of the union graphs $\mathcal{G}^k_T$, omitting the diagonal self-loop positivity condition $a^k_{ii} \ge \epsilon$ (present in the cited references Nedić–Ozdaglar 2009, Assumption 2(b), and Li et al. 2018, Assumption 1(b)). Without self-loops, periodic permutation matrices satisfy `(G1)`–`(G3)` with $T = 1$ without converging to $\frac{1}{V}\mathbf{1}\mathbf{1}^\top$.
- **Lean counterexample**: `Papers.arxiv_2408_11937.counterexample_graph_flow_no_self_loops` in `Papers/arxiv-2408.11937/NetworkConsensus.lean` constructs the 2-node swap network $A^k = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$, proves `NetworkAssumptions net (1 / 2) 1`, and shows that $|[\phi(t, 1)]_{0,0} - \frac{1}{2}| = \frac{1}{2}$ for all $t \ge 1$ while the geometric upper bound $\Gamma \gamma^{t-1}$ decays to $0$ (and falls below $\frac{1}{2}$ at $t = 30$).
- **Formalized statement**: Adding `HasSelfLoops net ε` ($\forall k \ge 1, \forall i, \epsilon \le a^k_{ii}$), `lemma_graph_flow_uncond` proves $|[\phi(t, s)]_{ij} - \frac{1}{V}| \le \Gamma (1 - \epsilon / V^3)^{(t - s)/T}$ for all $V \ge 1$ and $t \ge s \ge 1$, and `lemma_graph_flow_exact` proves the exact rate $\Gamma (1 - \epsilon / (4 V^2))^{(t - s)/T}$ for $1 \le V \le 5$.

### 2. Initial Feasibility Tolerance and Boundary Normal Cone in Ball Intersection (`lem:ball`)

- **Source location**: `S3_Algorithm.tex` (Algorithm `algo:dis_com`, line 15) and `S3_Lemmas.tex` (Lemma `lem:ball`, lines 79–87).
- **Note**: Lemma `lem:ball` asserts $\mathbb{B}^k_i \cap \mathbb{F} \neq \emptyset$ for every outer iteration $k \ge 1$. Two boundary issues affect the unguarded statement:
  1. At $k = 1$, Algorithm `algo:dis_com` allows any initial point $x^1_i \in \mathbb{X}$ without requiring $\max_{u \in \mathbb{U}} f(x^1_i, u) \le \eta_1 = 1$ (whereas for $k \ge 2$ the inner loop exit condition guarantees $\max_{u \in \mathbb{U}} f(x^k_i, u) \le \eta_k$).
  2. Even when $\max_{u \in \mathbb{U}} f(x^k_i, u) \le \eta_k$ holds, the proof invokes $\mathcal{N}_{\mathbb{F}}(\hat{y}^k_i) = \bigcup_{\lambda \ge 0} \lambda \partial \bar{f}(\hat{y}^k_i)$ for $\hat{y}^k_i = P_{\mathbb{F}}(y^k_i)$. Because $\mathbb{F} = \mathbb{X} \cap \{x : \bar{f}(x) \le 0\}$, the full normal cone is $\mathcal{N}_{\mathbb{F}}(\hat{y}^k_i) = \mathcal{N}_{\mathbb{X}}(\hat{y}^k_i) + \bigcup_{\lambda \ge 0} \lambda \partial \bar{f}(\hat{y}^k_i)$, so $\mathcal{N}_{\mathbb{X}}(\hat{y}^k_i)$ can contribute a nontrivial component when $\hat{y}^k_i \in \partial \mathbb{X}$.
- **Lean counterexample**: `Papers.arxiv_2408_11937.counterexample_lemma_ball_boundary` in `Papers/arxiv-2408.11937/LocalStepAndBall.lean` constructs the 2-simplex $\mathbb{X} = \{(x_0, x_1) \in \mathbb{R}^2 : x_0 \ge 0,\, x_1 \ge 0,\, x_0 + x_1 \le 1\}$, $\mathbb{U} = \{0\}$, $f(x, 0) = x_0 + 2 x_1 - 1$, $F_i \equiv 0$, and $x^1_0 = (0, 1) \in \mathbb{X}$. All standing problem and regularity assumptions hold ($G_0 = \sqrt{5}$, $F_{\mathbb{X}} = 0$, $\bar{f}(x^1_0) = 1 = \eta_1$), yet $\mathrm{dist}(x^1_0, \mathbb{F}) = \frac{1}{2} > \frac{1}{\sqrt{5}} = t_1 F_{\mathbb{X}} + \frac{\eta_1}{G_0}$, so $\mathbb{B}^1_0 \cap \mathbb{F} = \emptyset$.
- **Formalized statement**: `lemma_ball_inter_feasible_nonempty` proves $\|y^k_i - \hat{y}^k_i\| \le \eta_k / G_0$ and $\hat{y}^k_i \in \mathbb{B}^k_i \cap \mathbb{F}$ whenever $\max_{u \in \mathbb{U}} f(x^k_j, u) \le \eta_k$ for all $j$ and either $y^k_i \in \mathbb{F}$ or $P_{\mathbb{F}}(y^k_i) \in \mathrm{int}(\mathbb{X})$.

### 3. Horizon Lower Bound `K ≥ 4` in the Harmonic Averaging Window Estimate (`thm:optimality`)

- **Source location**: `S3_Lemmas.tex` (Theorem `thm:optimality`, parts `(b)` and `(c)`, lines 324–335, and proof lines 366 and 455).
- **Note**: Parts `(b)` and `(c)` of Theorem `thm:optimality` apply the bound $\sum_{k \in \mathbb{L}} \frac{1}{k} = \sum_{k = \lfloor K/2 \rfloor}^K \frac{1}{k} \le 2 \ln 2$. For $K = 1$, $\lfloor 1/2 \rfloor = 0$ falls outside $\{1, \dots, K\}$; for $K = 2$ and $K = 3$, $\lfloor K/2 \rfloor = 1$, giving $\sum_{k=1}^2 \frac{1}{k} = \frac{3}{2} > 2 \ln 2 \approx 1.3863$ and $\sum_{k=1}^3 \frac{1}{k} = \frac{11}{6} > 2 \ln 2$. For all $K \ge 4$, the inequality $\sum_{k = \lfloor K/2 \rfloor}^K \frac{1}{k} \le 2 \ln 2$ holds.
- **Lean counterexample**: `Papers.arxiv_2408_11937.counterexample_harmonic_window_small_K` in `Papers/arxiv-2408.11937/ConsensusAndOptimality.lean` proves $2 \ln 2 < \sum_{k \in \mathbb{L}(2)} \frac{1}{k}$ and $2 \ln 2 < \sum_{k \in \mathbb{L}(3)} \frac{1}{k}$.
- **Formalized statement**: `theorem_optimality_and_feasibility` establishes parts `(a)`–`(c)` with the exact $2 \ln 2$ constant for all $K \ge 4$, while `theorem_optimality_and_feasibility_ge_two` establishes the same bounds with $\frac{11}{6}$ in place of $2 \ln 2$ for all $K \ge 2$.

### 4. Optimizer Ball-Membership Condition in the Cumulative Subgradient Bound (`lem:sum_grad` and `thm:optimality`)

- **Source location**: `S3_Lemmas.tex` (Lemma `lem:sum_grad`, lines 144–223, specifically inequality `eq:pgd2` at lines 174 and 195) and Theorem `thm:optimality` (lines 317–338).
- **Note**: In the proof of Lemma `lem:sum_grad` (`S3_Lemmas.tex:174`), the projection inequality `[Beck 2017, Lemma 8.11]` for projection onto the local ball $\mathbb{B}^k_i$ is stated for every feasible reference point $\nu \in \mathbb{F}$ and specialized to $\nu = x^* \in \mathbb{X}^*$ at line 195. Because Step 10 of Algorithm `algo:dis_com` projects onto $\mathbb{B}^k_i$ rather than onto $\mathbb{X}$, that Fejér projection inequality holds at $\nu = x^*$ only when $x^* \in \mathbb{B}^k_i$ (whereas `S3_Lemmas.tex:460` notes that iterate convergence to $x^*$ is not assumed).
- **Lean counterexample**: `Papers.arxiv_2408_11937.counterexample_pgd2_outside_ball` in `Papers/arxiv-2408.11937/NonVacuityAndExamples.lean` constructs $\mathbb{X} = [-2, 2] \subset \mathbb{R}$, $\mathbb{U} = \{0\}$, $f(x, 0) = x$, $F_1(x) = x$ (with global minimizer $x^* = -2 \in \mathbb{X}^*$), $z = 1$, and $\mathbb{B} = [1/2, 3/2]$, proving that $z_{\mathrm{next}} = P_{\mathbb{B}}(1 - 1 \cdot 1) = \frac{1}{2}$ violates `eq:pgd2` at $\nu = x^* \notin \mathbb{B}$: $2 \bar{t} \langle \nabla_x f(1, 0), 1 - x^* \rangle = 6 > \frac{15}{4} = \|x^* - 1\|^2 - \|x^* - z_{\mathrm{next}}\|^2 + \bar{t}^2 \|\nabla_x f(1, 0)\|^2$.
- **Formalized statement**: `lemma_sum_grad_bound` and `theorem_optimality_and_feasibility` make the reference-ball membership hypothesis `hxStar_ball` ($x^* \in \mathbb{B}^k_i$) explicit for Algorithm `algo:dis_com` as written.

### 5. Diameter Scaling in `lem:sum_grad` and `thm:optimality` ($V R^2 / 2$ vs. $V R / 2$)

- **Source location**: `S3_Lemmas.tex` (Lemma `lem:sum_grad`, line 152, and Theorem `thm:optimality`, proof line 361).
- **Note**: The source paper writes $\frac{V R}{2}$ for the initial-distance term $\frac{1}{2} \sum_{i \in [V]} \|x^* - x^{L_0}_i\|^2$ in `lem:sum_grad` (`S3_Lemmas.tex:152`) and in the bound for $A$ in `thm:optimality` (`S3_Lemmas.tex:361`). Because $\|x^* - x^{L_0}_i\| \le R = \mathrm{diam}(\mathbb{X})$, squaring gives $\|x^* - x^{L_0}_i\|^2 \le R^2$, so the sharp bound is $\frac{V R^2}{2}$ (which is bounded by $\frac{V R}{2}$ when $R \le 1$).
- **Formalized statement**: `lemma_sum_grad_bound` and `suboptimalityConst` (used in `theorem_optimality_and_feasibility`) replace `V * R / 2` with `V * R ^ 2 / 2`, while `lemma_sum_grad_bound_paper` establishes the paper's `(V * P.diameter) / 2` bound under the explicit hypothesis `hR_le_one : P.diameter ≤ 1`.

### 6. Diameter Cancellation in the Feasibility Rate (`thm:optimality`, part `(c)`)

- **Source location**: `S3_Lemmas.tex` (Theorem `thm:optimality`, part `(c)`, line 334, and proof lines 448–457).
- **Note**: Part `(c)` of Theorem `thm:optimality` states $\sup_{u \in \mathbb{U}} f(\bar{x}^K_i, u) \le \frac{2 R \ln 2}{(2 - \sqrt{2})\sqrt{K}}$. In the proof (`S3_Lemmas.tex:455`), both the numerator $\sum_{k \in \mathbb{L}} t_k \eta_{k+1} \le R \sum_{k \in \mathbb{L}} \frac{1}{k}$ and the denominator $\sum_{k \in \mathbb{L}} t_k = R \sum_{k \in \mathbb{L}} \frac{1}{\sqrt{k}}$ carry a factor of $R = \mathrm{diam}(\mathbb{X})$ from $t_k = R / \sqrt{k}$, so $R$ cancels whenever $R > 0$.
- **Formalized statement**: `theorem_optimality_and_feasibility` (and `theorem_optimality_and_feasibility_ge_two`) adds `hR_pos : 0 < P.diameter` and proves the scale-invariant bound `P.maxConstraint (exec.output i) ≤ (2 * Real.log 2) / ((2 - Real.sqrt 2) * Real.sqrt (K : ℝ))` (with `11 / 6` in place of `2 * Real.log 2` for `K ≥ 2`).

## Source & Attribution

- **Title**: *Distributed alternating gradient descent for convex semi-infinite programs over a network*
- **Author(s)**: Ashwin Aravind, Debasish Chatterjee, Ashish Cherukuri
- **Copyright**: Copyright © 2025 Ashwin Aravind, Debasish Chatterjee, Ashish Cherukuri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.11937 (`arXiv:2408.11937`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, and theorems in `Papers.arxiv_2408_11937` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms.

- **Theoretical results (`Sections 1–3`)**: Every formalizable definition, algorithm recurrence, lemma, proposition, and theorem (`asmp:graph`, `eq:sip_central`, `asmp:data`, `algo:dis_com`, `rem:projection`, `lem:strict`, `lem:loc_consensus`, `lem:ball`, `prop:maxstep`, `lem:sum_grad`, `lem:graph_flow`, `lem:consensus`, and `thm:optimality`) is formalized in full, including constructive existence of algorithm executions (`exists_dagdExecution`) and four sharp boundary/regularity clarifications documented in `## Formalization Notes` (self-loops `HasSelfLoops` for `lem:graph_flow`, initial tolerance and interior-projection regularity for `lem:ball`, horizon `K ≥ 4` for the `2 ln 2` harmonic window bound in `thm:optimality` alongside an all-horizon `K ≥ 2` bound, and optimizer ball-membership `x* ∈ 𝔹^k_i` for inequality `eq:pgd2` in `lem:sum_grad` and `thm:optimality`).
- **Numerical examples (`Section 4`)**: The 10-node, 2-dimensional distributed convex semi-infinite program from Section 4.1 (`eq:sip_numerical` in `S4_Simulations.tex`) and its cycle communication network are formalized in `NonVacuityAndExamples.lean` to verify joint satisfiability of all hypotheses on a concrete non-degenerate problem with uncountably many constraints (`simOptSIP_joint_execution_nonvacuous`, `simOptSIP_optimizerSet_nonempty`, and `simOptSIP_concrete_guarantees`). Empirical simulation plots and timing comparisons (`Sections 4.2–4.3`) are numerical experiments and are not formalized as theorems.

## Module Structure

| Source Section / Label | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| `S1_Pre_Network.tex` (`asmp:graph`), `S2_Problem_Statement.tex` (`eq:sip_central`, `asmp:data`), `S3_Algorithm.tex` (`algo:dis_com`) | `Papers/arxiv-2408.11937/Defs.lean` | `TimeVaryingNetwork`, `NetworkAssumptions`, `HasSelfLoops`, `DistConvexSIP`, `IsConvexSIPProblem`, `RegularityAssumptions`, `DAGDExecution`, `averagingWindow`, `innerBall` |
| `S3_Lemmas.tex` (`lem:graph_flow`) | `Papers/arxiv-2408.11937/NetworkConsensus.lean` | `transitionMatrix_mem_doublyStochastic`, `doublyStochastic_sum_sq_sub_mulVec`, `lemma_graph_flow_uncond`, `lemma_graph_flow_exact`, `counterexample_graph_flow_no_self_loops` |
| `S3_Algorithm.tex` (`rem:projection`), `S3_Lemmas.tex` (`lem:strict`, `lem:loc_consensus`, `lem:ball`, `prop:maxstep`) | `Papers/arxiv-2408.11937/LocalStepAndBall.lean` | `lemma_strict_feasibility_grad_lower_bound`, `lemma_loc_consensus_step_bound`, `remark_projection_closed_ball`, `lemma_ball_inter_feasible_nonempty`, `prop_maxstep_inner_iter_bound`, `exists_dagdExecution`, `counterexample_lemma_ball_boundary` |
| `S3_Lemmas.tex` (`lem:sum_grad`, `lem:consensus`, `thm:optimality`) | `Papers/arxiv-2408.11937/ConsensusAndOptimality.lean` | `lemma_sum_grad_bound`, `consensusDisagreementBound`, `lemma_consensus_disagreement_bound`, `theorem_optimality_and_feasibility`, `theorem_optimality_uncond`, `theorem_optimality_small_network`, `counterexample_harmonic_window_small_K` |
| `S4_Simulations.tex` (`eq:sip_numerical`, §4.1) | `Papers/arxiv-2408.11937/NonVacuityAndExamples.lean` | `simOptSIP`, `simOptSIP_isConvexSIPProblem`, `simOptSIP_regularityAssumptions`, `simCycleNetwork`, `simOptSIP_joint_execution_nonvacuous`, `simOptSIP_concrete_guarantees`, `counterexample_pgd2_outside_ball` |
| Top-level export | `Papers/arxiv-2408.11937.lean` | Re-exports all five modules under `Papers.arxiv_2408_11937` |
