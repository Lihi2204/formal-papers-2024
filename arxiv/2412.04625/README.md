# Global Minimization of a Minimum of a Finite Collection of Functions (`arXiv:2412.04625v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, problem families, reformulations,
local-optimality theory, Upper-Lower Optimization (`ULO`) algorithm, directed acyclic graph (DAG)
and oracle complexity models, and benchmark formulations of Guillaume Van Dessel and François
Glineur, *"Global minimization of a minimum of a finite collection of functions"*
(`arXiv:2412.04625v1`), inside `namespace Papers.arxiv_2412_04625`.

## Formalization Notes

The notes below record seven minor statement, prose, table, and pseudocode discrepancies
encountered while formalizing Guillaume Van Dessel and François Glineur, *"Global minimization
of a minimum of a finite collection of functions"*, `arXiv:2412.04625v1`
(`interacttfssample.tex`). Each item cites the exact compiled location in `arXiv:2412.04625v1` and
explains the mathematical point in `namespace Papers.arxiv_2412_04625`.

---

### 1. Section 1.3, Remark 1 (`interacttfssample.tex:265`)

- **Compiled statement**: For a locally Lipschitz function $h : \mathbb{R}^d \to \mathbb{R}$ with
  Clarke subdifferential $\partial_C h(x) = \mathrm{conv}(D_h(x))$ (Eq. (17), `interacttfssample.tex:256–264`),
  Remark 1 states: *"If $\partial_C h(x)$ is not a singleton then $h$ is not
  differentiable at $x$."*
- **Note**: Under plain Fréchet differentiability (`DifferentiableAt ℝ h x`), a locally
  Lipschitz function can be differentiable at $x$ while nearby gradients oscillate, producing a
  non-singleton Clarke subdifferential. Specifically, on $\mathbb{R}^1$,
  $h(x) = x_0^2 \sin(1 / x_0)$ (with $h(0) = 0$) is globally Lipschitz on compact neighborhoods of
  $0$ and Fréchet differentiable at $0$ with $h'(0) = 0$, while
  $\{-e_0, e_0\} \subseteq \partial_C h(0)$. The intended implication holds under strict Fréchet
  differentiability (`HasStrictFDerivAt`) or $C^1$ regularity (`ContDiffAt ℝ 1`), and also holds
  directly for the paper's smooth-piece minimum objective whenever two active pieces have distinct
  gradients at $\hat{x}$.
- **Counterexample**: `exists_locallyLipschitz_differentiableAt_nontrivial_clarkeGradSubdiff`
  (`Papers/arxiv_2412_04625/Problem.lean`).
- **Amended statements**: `not_hasStrictFDerivAt_of_nontrivial_clarkeGradSubdiff`,
  `not_contDiffAt_one_of_nontrivial_clarkeGradSubdiff`, and
  `MSProblem.not_differentiableAt_minPiece_of_active_grad_ne`
  (`Papers/arxiv_2412_04625/Problem.lean`).

---

### 2. Section 3.1, Passive-Constraint Neutrality (Eq. (39), `interacttfssample.tex:510–519`)

- **Compiled statement**: Under Assumption 1 (`interacttfssample.tex:297–321`, where part (C) assumes
  convex continuous objective pieces $f^{(i)}$ on $\mathbb{R}^d$ without assuming convexity or
  quasiconvexity of the constraint functions $c^{(j)}$ or convexity of $\mathcal{X}$; see also
  Section 2.1, which explicitly allows nonconvex constraints
  $c^{(j)}$), Section 3.1 states in Eq. (39) (`interacttfssample.tex:511`) and line 519 that removing
  passive constraints does not alter single-piece optimization:
  $$\min_{x \in \mathcal{X} \cap \mathcal{D}^{([m])}} f^{(i)}(x) = \nu^{(i)} =
    \min_{x \in \mathcal{X} \cap \mathcal{D}^{(\mathcal{C}(i))}} f^{(i)}(x)$$
  and analogously over $\mathcal{X} \cap \mathcal{D}^{(\bar{\mathcal{C}})}$.
- **Note**: When constraints $c^{(j)}$ are nonconvex, a constraint $c^{(j)}(x^*(i)) < 0$ that
  is strictly inactive at the global minimizer $x^*(i)$ on $\mathcal{X} \cap \mathcal{D}^{([m])}$
  can cut off another disconnected component of $\mathcal{X} \cap \mathcal{D}^{(\mathcal{C}(i))}$
  with strictly smaller objective value $f^{(i)}(x) < \nu^{(i)}$. Concretely, on
  $\mathcal{X} = [-3, 3] \subset \mathbb{R}^1$ with convex linear piece $f^{(0)}(x) = x_0$,
  quadratic constraint $c^{(0)}(x) = 1 - x_0^2$, and linear constraint $c^{(1)}(x) = -x_0$, the
  full feasible set is $[1, 3]$ with unique minimizer $x^*(0) = 1$ and $\nu^{(0)} = 1$, where
  $\mathcal{C}(0) = \{0\}$ because $c^{(0)}(1) = 0$ and $c^{(1)}(1) = -1 < 0$; dropping the passive
  constraint $c^{(1)}$ enlarges $\mathcal{X} \cap \mathcal{D}^{(\mathcal{C}(0))}$ to
  $[-3, -1] \cup [1, 3]$ and lowers the minimum to $\nu(\{0\}, \mathcal{C}(0)) = -3 < 1 = \nu^{(0)}$.
  Neutrality holds whenever $\mathcal{X}$ is convex, $f^{(i)}$ is convex on $\mathcal{X}$, and the
  constraints $c^{(j)}$ are continuous and quasiconvex (in particular, convex) on $\mathcal{X}$ (as
  suggested by the affine/LP discussion in Section 3.1, line 514). Note that Theorem 3.2 itself
  uses only the unconditional relaxation inequality $\nu(\{i\}, S) \le \nu^{(i)}$ and does not
  depend on Eq. (39).
- **Counterexample**: `exists_assumption1_passive_constraint_strict_lt` via
  `passiveConstraintCounterexample` and `passiveConstraintCounterexampleFullOracle`
  (`Papers/arxiv_2412_04625/PassiveNeutrality.lean`).
- **Amended statements**: `oracleVal_singleton_eq_pieceVal_of_quasiconvex`,
  `oracleVal_singleton_eq_pieceVal_of_convex`,
  `oracleVal_singleton_activeConstraints_eq_pieceVal_of_convex`,
  `oracleVal_singleton_activeConstraintUnion_eq_pieceVal_of_convex`, and
  `SubproblemOracle.singleSubOpt_eq_pieceOpt_of_convex`
  (`Papers/arxiv_2412_04625/PassiveNeutrality.lean`).

---

### 3. Section 3.2, Algorithm 1 Initialization and Algorithm 3 (`phase-(b)`) Specifications (`interacttfssample.tex:530, 534, 602`)

- **Compiled pseudocode**:
  1. Line 530 initializes $(\hat{F}_0, \check{F}_0) = (-\infty, \infty)$ before the outer loop
     `while \hat{F}_k - \check{F}_k > \max\{\epsilon, \max\{1, |\hat{F}_k|\} \cdot \tilde{\epsilon}\}`
     (line 532).
  2. Line 534 calls `phase-(b)(i^*_k, S_k, \check{F}_k, H_k)` with $H_k$ rather than the updated
     visited set $H_{k+1}$ returned by `phase-(a)` on line 533 (whereas Algorithm 3,
     `interacttfssample.tex:598–604`, and line 609 specify $H_+ = H_{k+1}$).
  3. Algorithm 3 line 1 (`interacttfssample.tex:602`) samples $\bar{j} \sim \mathrm{Uni}([m] \setminus S)$
     unconditionally without specifying the behavior when $S = [m]$.
- **Note**:
  1. With $\hat{F}_0 = -\infty$ and $\check{F}_0 = +\infty$, the difference
     $\hat{F}_0 - \check{F}_0 = -\infty$ is strictly negative while the right-hand side tolerance
     is nonnegative, so the `while` condition on line 532 is false at $k = 0$ and Algorithm 1 would
     terminate after $0$ iterations without computing $x_1$. Initializing the upper bound at
     $\hat{F}_0 = +\infty$ and the lower bound at $\check{F}_0 = -\infty$ makes
     $\hat{F}_0 - \check{F}_0 = +\infty$ and enters the loop unconditionally.
  2. Passing stale $H_k$ instead of $H_{k+1}$ to `phase-(b)` evaluates pieces in
     $H_{k+1} \setminus H_k$ using their relaxed lower model $\nu(\{i\}, S_{k+1})$ instead of their
     already-known exact values $\nu^{(i)}$, which can fail to trigger exact global certification
     and return an already-visited piece $\hat{i}_{k+1} \in H_{k+1}$.
  3. When $S = [m]$ (which occurs at $k = 0$ for every unconstrained $m = 0$ problem and on the
     $(m + 1)$-th outer iteration of constrained $m \ge 1$ instances reaching $K = m + 1$), the
     difference $[m] \setminus S$ is empty, so $\mathrm{Uni}([m] \setminus S)$ is undefined.
     `IsPhaseBRun` and `phaseBPMF` guard this case via an explicit `S = Finset.univ` no-op branch
     that keeps $S_+ = [m]$ and evaluates $\check{\nu}$ directly.
- **Counterexamples**: `alg1_swapped_init_not_continue`,
  `exists_canonicalWitness_swapped_init_suboptimal`
  (`Papers/arxiv_2412_04625/PassiveNeutrality.lean`), and
  `exists_alg1_stale_H_repeats_visited_piece`
  (`Papers/arxiv_2412_04625/AlgorithmPhases.lean`).
- **Amended specifications**: `uloContinue_top_bot` (`PassiveNeutrality.lean`), `IsPhaseBRun` /
  `phaseBPMF` receiving $H_+ = H_{k+1}$ and guarding `S = Finset.univ` (`AlgorithmPhases.lean`),
  and `ULOLoopRun` / `IsULORun` / `uloPMF` initialized at $(\hat{F}_0, \check{F}_0) = (\top, \bot)$
  (`Algorithm.lean`).

---

### 4. Section 3.2, Theorem 3.2 Iteration Bound at $m = 0$ (`interacttfssample.tex:654–660`)

- **Compiled statement**: Theorem 3.2 states that `ULO` terminates in
  $K \le \min\{n, m + 1\}$ outer iterations. Earlier in Section 1.1 (lines 195–200, specifically
  line 199), unconstrained $\lambda$-truncated convex problems (Eq. (9)) on
  $\mathcal{X} = \mathbb{R}^d$ are explicitly cast into `(MS)` by taking an empty set of functional
  constraints ($m = 0$).
- **Note**: For every constrained problem ($m \ge 1$), the bound $K \le \min\{n, m + 1\}$
  holds as stated. When $m = 0$ and $n \ge 2$ with exact tolerances $\tilde{\epsilon} = \epsilon = 0$
  and a suboptimal starting piece $\hat{i}_0$ that is already a strict local minimum with disjoint
  active set $\mathcal{A}_\rho(x^*(\hat{i}_0)) = \{\hat{i}_0\}$, Iteration 1 finishes Phase (a) at
  $\hat{F}_1 = \nu^{(\hat{i}_0)} > F^*$ and finishes Phase (b) with $S_1 = \emptyset = [0]$,
  $\check{F}_1 = F^*$, and $\hat{i}_1 \notin H_1$ achieving $F^*$; because
  $\check{F}_1 = F^* < \hat{F}_1$, line 535 does not exit during Iteration 1, and a second outer
  iteration ($K = 2 > 1 = \min\{n, 0 + 1\}$) is executed to evaluate $x^*(\hat{i}_1)$ in Phase (a),
  matching the mechanism noted in the proof of Theorem 3.2 itself (lines 663–664) when $S_k = [m]$
  already holds at $k = 0$. Thus the sharp general bound across all $m \ge 0$ is
  $K \le \min\{n, \max\{2, m + 1\}\}$, specializing to $K \le \min\{n, m + 1\}$ for all $m \ge 1$.
- **Counterexample**: `exists_ulo_m_zero_iters_eq_two` via `unconstrainedTwoPieceProblem` and
  `unconstrainedTwoPieceFullOracle` (`Papers/arxiv_2412_04625/Algorithm.lean`).
- **Amended statements**: `IsULORun.optimality_and_iter_bound`,
  `IsULORun.optimality_and_iter_bound_of_convexPieces`, and
  `uloPMF_support_optimality_and_iter_bound` (`Papers/arxiv_2412_04625/Algorithm.lean`).

---

### 5. Section 3.3, Example 3.3 / Table 4 Off-Diagonal Entry (`interacttfssample.tex:688, 690`)

- **Compiled table**: In Example 3.3 (Table 4, $n = 9$, $\rho \in
  [0, 1/10]$), row $i = 2$ (line 688) lists $\mathcal{A}_\rho(x^*(2)) = \{4\}$,
  $f^{(4)}(x^*(2)) = 5/2$, and $\nu^{(2)} = 16/5$, while row $i = 4$ (line 690) lists
  $\nu^{(4)} = 3$.
- **Note**: Because $x^*(2) \in \mathcal{X} \cap \mathcal{D}^{([m])}$ is feasible and
  $\nu^{(4)} = \min_{x \in \mathcal{X} \cap \mathcal{D}^{([m])}} f^{(4)}(x)$ is the global minimum
  of piece $4$ on the same feasible set (cf. Lemma 3.1), every `(MS)` instance must satisfy
  $\nu^{(4)} \le f^{(4)}(x^*(2))$. Hence $f^{(4)}(x^*(2)) = 5/2 < 3 = \nu^{(4)}$ cannot occur in
  any `(MS)` instance. Replacing that single off-diagonal entry by $f^{(4)}(x^*(2)) = 61/20 \in
  (3, 16/5)$ preserves $\nu^{(4)} = 3 < 61/20 = F(x^*(2)) < 16/5 = \nu^{(2)}$, all nine piece
  optima $\nu^{(1)}, \dots, \nu^{(9)}$, all $\rho$-active sets $\mathcal{A}_\rho(x^*(i))$ uniformly
  for $\rho \in [0, 1/10]$, and every arc of both transition digraphs (Figures 3 and 4).
- **Counterexample**: `not_exists_table4_unrepaired` (`Papers/arxiv_2412_04625/DagComplexity.lean`).
- **Amended realization**: `table4RepairedProblem`, `table4RepairedFullOracle`,
  `pieceOpt_table4RepairedOracle`, `activeSet_table4RepairedProblem`,
  `isStrictActiveImproving_table4RepairedOracle`, `uloDigraph_adj_table4Repaired_iff`, and
  `induce_uloDigraph_table4Repaired_adj_iff` (`Papers/arxiv_2412_04625/DagComplexity.lean`).

---

### 6. Section 3.2, Phase (a) Exit Claim $\nu^{(i^*)} = F(\bar{x})$ (`interacttfssample.tex:585`)

- **Compiled statement**: At the end of the first bullet analyzing Phase (a) (`interacttfssample.tex:585`),
  the paper asserts: *"As pointed out in Remark 2, it also holds $\nu^{(i^*)} = F(\bar{x})$"*
  whenever $F(\bar{x}) < \hat{F}$.
- **Note**: Remark 2 requires $\nu^{(i)} \ge \nu^{(i^*)}$ for all $i \in \mathcal{A}_\rho(x^*)$,
  whereas Phase (a) only rejects pieces with $\nu^{(i)} \ge R = F(\bar{x})$ and does not switch
  $i^*$ on ties $\nu^{(i)} = F(\bar{x})$. On the two-piece constant convex problem
  $f^{(0)} \equiv 1$, $f^{(1)} \equiv 0$ on $[-1, 1]$ ($m = 0$) starting from $\hat{i} = 0$, Phase (a)
  sets $i^* = 0, \bar{x} = 0, R = F(0) = 0$, tests $1 \in \mathcal{A}_0(0)$ and rejects it because
  $\nu^{(1)} = 0 \ge R$, returning $i^* = 0$ with $F(\bar{x}) = 0 < \hat{F} = \infty$ while
  $\nu^{(i^*)} = 1 \neq 0 = F(\bar{x})$ and $i^* \notin \mathcal{A}_0(\bar{x})$.
  `IsPhaseARun.isLocalMin_xBar_of_lt` avoids this slip by proving local optimality of $\bar{x}$
  directly from $\nu^{(i)} \ge F(\bar{x})$ on $\mathcal{A}_\rho(\bar{x})$.
- **Counterexample**: `exists_phaseA_lt_fHat_pieceOpt_ne_minPiece`
  (`Papers/arxiv_2412_04625/AlgorithmPhases.lean`).
- **Amended statement**: `IsPhaseARun.isLocalMin_xBar_of_lt`
  (`Papers/arxiv_2412_04625/AlgorithmPhases.lean`).

---

### 7. Section 2.1, Sublevel-Difference Nonconvexity Remark (`interacttfssample.tex:351`)

- **Compiled statement**: In the *Nonconvexity* paragraph of Section 2.1 (`interacttfssample.tex:351`),
  the prose states that $\mathcal{S}_{[n], \nu}$ fails to be convex *"when there exists
  $\tilde{i} \in [n]$ such that $\mathcal{S}_{\{\tilde{i}\}, \nu} \setminus
  \mathcal{S}_{[n] \setminus \{\tilde{i}\}, \nu}$ is not convex."*
- **Note**: Nonconvexity of the set difference $\mathcal{S}_{\{\tilde{i}\}, \nu} \setminus
  \mathcal{S}_{[n] \setminus \{\tilde{i}\}, \nu}$ does not imply nonconvexity of
  $\mathcal{S}_{[n], \nu}$ (for example, when $\mathcal{S}_{[n] \setminus \{\tilde{i}\}, \nu}$
  lies strictly inside a convex set $\mathcal{S}_{\{\tilde{i}\}, \nu}$, as with $f^{(0)}(x) = |x|$
  and $f^{(1)}(x) = |x| + 1$ at $\nu = 2$). The formalization omits this intermediate prose step
  and proves nonconvexity directly from the valid segment-witness characterization in the next
  sentence (`not_convex_pieceSublevel_of_not_segment_subset` in `Problem.lean`).

## Source & Attribution

- **Title**: *Global minimization of a minimum of a finite collection of functions*
- **Author(s)**: Guillaume Van Dessel, François Glineur
- **Copyright**: Copyright © 2024 Guillaume Van Dessel, François Glineur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.04625 (`arXiv:2412.04625v1`, formalized version `arXiv:2412.04625v1`, submitted 2024-12-05); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical and empirical boundary**: All mathematical definitions, problem reformulations,
  analytical examples, remarks, lemmas, propositions, algorithms (`ULO`, `phase-(a)`, `phase-(b)`,
  `ES`, and `RAM` alternating-minimization steps), complexity recurrences, abstract simulator
  linear programs, `POPLP` investment models, and timestamp trace aggregation properties in
  `arXiv:2412.04625v1` are formalized in Lean 4. Empirical Monte Carlo trend plots (Section 3.4,
  Figures 5 and 6 under the nominal parameter Table 7, `interacttfssample.tex:877–929`) and
  empirical solver wall-clock plots on randomly generated `POPLP` instances (Section 4.1, Figures 7
  and 8 under Table 9, `interacttfssample.tex:1032–1102`) are numerical benchmark illustrations rather
  than mathematical claims.
- **Formalization notes**: Seven compiled statement, prose, table, or pseudocode discrepancies in
  `arXiv:2412.04625v1` are documented in `## Formalization Notes`, together with compiling
  counterexamples and sharp amended statements in `namespace Papers.arxiv_2412_04625`.

## Module Map

| Module | Sections in `arXiv:2412_04625v1` | Mathematical Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_04625/Problem.lean` | §§1, 1.3, 2.1, 2.3 | $\ell_p$ balls, simplices (`Convexity.StdSimplex`), Clarke subdifferentials (`VariationalAnalysis.clarkeGradSubdiff`), extended-real subproblems $F^{(H,S)}$, upper/lower bounds, `MSProblem`, $\rho$-active sets, Proposition 1.4 local non-expansiveness, feasible partition, nonsmoothness & Clarke subdifferential of piecewise-$C^1$ minima, nonconvexity sublevels, and Remark 1 analysis. |
| `Papers/arxiv_2412_04625/LocalOptimality.lean` | §§1.3, 2.4 | Definition 1.2 local optimality (`MSProblem.IsLocalMin`), global subproblem oracles (`SubproblemOracle`, `FullSubproblemOracle`), Assumption 1 (`HasConvexContinuousPieces`), Weierstrass oracle existence on compact sets, Lemma 2.3 local-optimality sufficient condition, Remark 2 active-set tightness, and `canonicalWitnessProblem`. |
| `Papers/arxiv_2412_04625/PassiveNeutrality.lean` | §§3.1, 3.2 | Active-constraint sets $\mathcal{C}(i)$ and union $\bar{\mathcal{C}}$, passive-constraint neutrality under quasiconvex/convex constraints + nonconvex counterexample, Lemma 3.1 upper-model decrease bound, uniform finite `PMF`, `uloTol`, `uloContinue`, and Algorithm 1 initialization analysis. |
| `Papers/arxiv_2412_04625/AlgorithmPhases.lean` | §3.2 | Phase (a) local search (`PhaseAInnerRun`, `IsPhaseARun`, `phaseAPMF`, master invariants) and Phase (b) lower-model suggestion (`SubproblemOracle.checkNu`, `IsPhaseBRun`, `phaseBPMF`, exact global certificate when $\hat{i}_{k+1} \in H_{k+1}$, and stale-$H_k$ counterexample). |
| `Papers/arxiv_2412_04625/Algorithm.lean` | §§3.2, 3.4 | Outer `ULO` loop (`ULOLoopRun`, `IsULORun`, `uloPMF`), Theorem 3.2 convergence, local optimality, iteration bound $\min\{n, \max\{2, m+1\}\}$ ($\min\{n, m+1\}$ for $m \ge 1$), finite oracle calls, early-exit after Phase (a), compact-domain Weierstrass corollary, and $m = 0$ two-iteration sharpness witness. |
| `Papers/arxiv_2412_04625/DagComplexity.lean` | §§3.3, 3.4, 4.0 | Transition digraph `uloDigraph` (`Digraph.IsAcyclic`), sink local optimality, complement walks to sinks, Example 3.3 / Table 4 impossibility + repaired 9-piece $\Delta^9$ realization, Assumptions 2–3 (`enumRunTime`, `uloRunTime`, `powerLawCost`, `gammaES`, `gammaULO`, `perfRatio`, `normalizedPerfRatio`), simulator LP (`exists_optimal_abstractAssignLP`), simplex biconvex formulation (`simplexBiconvexObj`), alternating minimization, and permutation enumeration traces. |
| `Papers/arxiv_2412_04625/Examples.lean` | §§1, 1.1, 2.1, 2.2 | Example 1.1 Optimistic Robust LP (`orlpMSProblem`), `SMC` (`smcMSProblem`), $\lambda$-truncated convex (`truncCvxMSProblem`), Section 2.1 1D analytical benchmark (`toy1DMSProblem`, unique global minimizer $\sqrt{3/2}$), Example 2.1 piecewise-linear DC (`plProgMSProblem`), and Example 2.2 Relaxed Disjunctive Programming (`rdpProgMSProblem`). |
| `Papers/arxiv_2412_04625/Benchmarks.lean` | §§3.2, 4.1 | Section 3.2 6-piece Tikhonov piecewise-linear visual trace (`illus32MSProblem`, Iteration 1 local min $(2,2)$ with $\hat{F}_1 = -3, \check{F}_1 = -11$, Iteration 2 exact global certificate $(-3/2, -1/4)$ with $\hat{F}_2 = \check{F}_2 = -25/8$), `POPLP` investment family (`poplpMSProblem`, equivalence, $\omega = 1$ convexity, $\omega$-monotonicity, Weierstrass oracle existence), and Remark 8 timestamp trace aggregation. |

## Main Formalized Results

1. **Active-set local non-expansiveness & Clarke subdifferential (`Problem.lean`)**:
   - `MSProblem.exists_ball_exactActiveSet_subset_activeSet` (Proposition 1.4): for every
     $\hat{x} \in \mathcal{X}$ and $\rho \ge 0$, there exists $\alpha > 0$ such that
     $\mathcal{A}_0(x) \subseteq \mathcal{A}_\rho(\hat{x})$ on
     $\mathcal{X} \cap \mathbb{B}_2(\hat{x}; \alpha)$.
   - `MSProblem.clarkeGradSubdiff_minPiece_eq_convexHull` and
     `MSProblem.not_differentiableAt_minPiece_of_active_grad_ne`: exact convex-hull representation
     of $\partial_C(\min_{i \in [n]} f^{(i)})(\hat{x})$ for $C^1$ pieces and nondifferentiability at
     multi-gradient active kinks.
2. **Sufficient condition for local optimality & tightness (`LocalOptimality.lean`)**:
   - `MSProblem.isLocalMin_of_forall_activeSet_pieceVal_ge` (Lemma 2.3) and
     `MSProblem.mem_exactActiveSet_of_forall_activeSet_pieceVal_ge` (Remark 2): if $x^*$ globally
     minimizes piece $i^*$ over $\mathcal{X} \cap \mathcal{D}^{([m])}$ and
     $\nu^{(i)} \ge \nu^{(i^*)} = F^{(\{i^*\}, [m])}(x^*)$ for all $i \in \mathcal{A}_\rho(x^*)$,
     then $x^*$ is a local minimum of `(MS)` and $i^* \in \mathcal{A}_0(x^*)$.
3. **Passive-constraint neutrality & `ULO` global convergence (`PassiveNeutrality.lean`, `AlgorithmPhases.lean`, `Algorithm.lean`)**:
   - `oracleVal_singleton_eq_pieceVal_of_quasiconvex` / `oracleVal_singleton_eq_pieceVal_of_convex`:
     dropping passive constraints preserves $\nu^{(i)}$ under continuous quasiconvex/convex
     constraints on a convex domain $\mathcal{X}$.
   - `IsULORun.optimality_and_iter_bound` & `uloPMF_support_optimality_and_iter_bound`
     (Theorem 3.2): for every starting piece $\hat{i}$ and tolerances
     $\tilde{\epsilon}, \epsilon \ge 0$, every relational execution and every point in the support
     of the monadic distribution `uloPMF` returns a feasible local minimum $x_K$ satisfying
     $F(x_K) - F^* \le \max\{\epsilon, \max\{1, |F(x_K)|\} \tilde{\epsilon}\}$ in
     $K \le \min\{n, \max\{2, m+1\}\}$ outer iterations ($K \le \min\{n, m+1\}$ whenever $m \ge 1$)
     with at most $K n$ oracle calls, and `uloPMF` has total probability mass $1$
     (`uloPMF_toOuterMeasure_eq_one`).
4. **DAG transition model, complexity analysis & problem families (`DagComplexity.lean`, `Examples.lean`, `Benchmarks.lean`)**:
   - `isAcyclic_uloDigraph`, `isLocalMin_pieceMin_of_outDegree_eq_zero`,
     `exists_directed_walk_to_sink_in_complement`, `exists_optimal_abstractAssignLP`, and
     `optVal_eq_iInf_simplexBiconvexObj`.
   - Exact equivalence theorems `orlpMSProblem_optVal_eq_robust`, `smcMSProblem_optVal_eq`,
     `truncCvxMSProblem_optVal_eq`, `plProgMSProblem_optVal_eq`, `rdpProgMSProblem_optVal_eq`,
     `illus32MSProblem_optVal_eq_raw`, and `poplpMSProblem_optVal_eq_neg_iSup`.
