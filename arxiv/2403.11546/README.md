# Norm-Induced Cuts: Outer Approximation for Lipschitzian Constraint Functions (`arXiv:2403.11546`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint
Functions* by Adrian Göß, Alexander Martin, Sebastian Pokutta, and Kartikey Sharma
(`arXiv:2403.11546`). All results across Sections 1–5 and Appendices A–B are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or
megatheorems, isolated inside `namespace Papers.arxiv_2403_11546` and exported via
`Papers/arxiv_2403_11546.lean`.

## Formalization Notes

The notes below record statement discrepancies and proof-step notes identified while formalizing
*Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint Functions* by Adrian Göß,
Alexander Martin, Sebastian Pokutta, and Kartikey Sharma (`arXiv:2403.11546`, DOI
`10.1007/s10898-025-01563-9`, *Journal of Global Optimization* 94, 35–63, 2026). All Lean
declarations listed below reside in `namespace Papers.arxiv_2403_11546`.

---

### 1. Modified Cut Floor Radius After Constraint Normalization (Section 4.2, Theorem 4.6)

- **Source location**: Section 4.2, Theorem 4.6 (`termination.tex`, lines 90–93,
  112–123, and 140–157).
- **Source statement**: In Section 4.2, the paper assumes $\mathrm{int}(\Omega) \neq \emptyset$,
  assumes an optimal solution $\mathbf{x}^*$ to `(P)` is contained in an open $\varepsilon$-ball
  inside $\Omega$ (`lines 90–93`), normalizes the $L$-Lipschitz constraint map by dividing by
  $\rho(\Omega) L$ (`line 113`, $\tilde{\mathbf{r}} \coloneqq \mathbf{r} / (\rho(\Omega) L)$), and
  modifies Method NIC (`lines 120–123`) by:
  - step (a): stopping when $\tilde{r}_q(\mathbf{x}^k) \le \varepsilon$ for all $q = 1, \dots, m$,
    and
  - step (b): adding cuts with floor radius $\max(\|\tilde{\mathbf{r}}(\mathbf{x}^k)_+\| / L, \varepsilon)$,
  concluding (`lines 140–145`) that the number of subproblem oracle calls $T(\varepsilon)$ until an
  $\varepsilon$-approximate solution is returned satisfies
  $$T(\varepsilon) \le (2\rho(\Omega) + \varepsilon)^n \frac{1}{\varepsilon^n}.$$
- **Note**: Dividing an $L$-Lipschitz map $\mathbf{r}$ by $\rho(\Omega) L$ yields a map
  $\tilde{\mathbf{r}}$ with Lipschitz constant $\tilde{L} = 1 / \rho(\Omega)$. When
  $\rho(\Omega) < 1$ ($\tilde{L} > 1$), an iterate $\mathbf{x}^k \in \Omega$ failing step (a)
  ($\tilde{r}_q(\mathbf{x}^k) > \varepsilon$) need only satisfy
  $$\|\mathbf{x}^k - \mathbf{x}^*\| \ge \rho(\Omega)\,(\tilde{r}_q(\mathbf{x}^k) - \tilde{r}_q(\mathbf{x}^*)) > \varepsilon \rho(\Omega),$$
  which can be strictly smaller than the unscaled floor radius $\varepsilon$ in step (b). Even when
  $B_\varepsilon(\mathbf{x}^*) \subseteq \Omega$, two such cuts can eliminate $\mathbf{x}^*$ together
  with the entire domain $\Omega$, causing modified Method NIC to halt with an empty relaxed set
  before returning any $\varepsilon$-approximate solution.
- **Compiling counterexample**: `approxNicRun_stepB_infeasible_counterexample`
  (`Papers/arxiv_2403_11546/ApproximateComplexity.lean`) takes $\Omega = [0, 1] \subseteq \mathbb{R}^1$
  ($\rho(\Omega) = 1/2$, $\mathrm{int}(\Omega) = (0, 1) \neq \emptyset$), $1$-Lipschitz objective
  $f(x) = ||x_0 - 1/2| - 1/4|$, $1$-Lipschitz constraint $r_{\mathrm{orig}}(x) = |x_0 - 1/2|$,
  normalized $2$-Lipschitz constraint $\tilde{r}(x) = 2|x_0 - 1/2|$ with unique feasible (hence
  optimal) solution $x^* = 1/2$, and $\varepsilon = 2/5$ satisfying
  $B_{2/5}(1/2) = (1/10, 9/10) \subseteq \Omega$. Every global-minimizing subproblem oracle visits
  $\{1/4, 3/4\}$ (where $\tilde{r} = 1/2 > 2/5$) and halts with `.infeasible 2`
  (`approxOracleCalls = ⊤`) under both $L = \tilde{L} = 2$ and $L = 1$.
- **Formalized statements and repairs**:
  1. **Unconditional bound on returning runs** (`approxNicRun_returned_oracleCalls_le`): whenever
     step-(b) modified Method NIC (`η = ε`) returns at iteration $k$, the literal bound
     $k + 1 \le (2\rho(\Omega) + \varepsilon)^n / \varepsilon^n$ holds unconditionally via
     `closedBall_add_ball_zero`, `volumeRatioBound_closedBall`, and `volumeRatioBound_le_domainRadius`.
  2. **Exact step-(b) regime $0 < L \le 1$** (`exists_approxNicRun_returned_stepB_of_le_one`): when
     $0 < L \le 1$ (in particular on $\tilde{\mathbf{r}}$ whenever $\rho(\Omega) \ge 1$), step-(b)
     floor $\eta = \varepsilon$ never cuts off feasible points and returns an $\varepsilon$-approximate
     solution within $(2\rho(\Omega) + \varepsilon)^n / \varepsilon^n$ oracle calls.
  3. **Scale-consistent floor radius $\eta = \varepsilon / L$**
     (`exists_approxNicRun_returned_unnormalized`, `exists_approxNicRun_returned_normalized`): for
     arbitrary $L > 0$ and $\rho(\Omega) > 0$, using floor radius $\eta = \varepsilon / L$ on
     unnormalized $\mathbf{r}$ ($\eta = \varepsilon \rho(\Omega)$ on normalized $\tilde{\mathbf{r}}$)
     preserves outer approximation (`feasibleSet_subset_approxRelaxedSet_div`) and returns an
     $\varepsilon$-approximate solution in at most $(2 L \rho(\Omega) + \varepsilon)^n / \varepsilon^n$
     (respectively scale-invariant $(2 + \varepsilon)^n / \varepsilon^n$) oracle calls.

---

### 2. Worst-Case Quantifier in the Complexity Lower Bound (Section 4.2, Theorem 4.5)

- **Source location**: Section 4.2, Theorem 4.5 (`termination.tex`, lines 126–133).
- **Source statement**: Citing Nemirovsky and Yudin (1983), the theorem states that for
  $\varepsilon > 0$ and $\Omega$ with nonempty interior,
  $$T(\varepsilon) \ge \left(\frac{c}{\alpha(\Omega)}\right)^n \frac{1}{\varepsilon^n}$$
  with some constant $c > 0$, without explicitly writing a worst-case supremum over problem
  instances in the class.
- **Note**: Read literally for a fixed problem instance `(P)`, a single feasible instance
  whose unconstrained objective minimizer on $\Omega$ is already feasible terminates at the first
  oracle call ($T(\varepsilon) = 1$) for every $\varepsilon > 0$, which cannot be bounded below by
  $(c / \alpha(\Omega))^n / \varepsilon^n$ as $\varepsilon \downarrow 0$. In Nemirovsky and Yudin
  (1983), complexity is defined as the minimax (worst-case) oracle count over the normalized
  Lipschitz problem class against any deterministic zero-order causal method.
- **Compiling counterexample**: `approxNicRun_single_call_counterexample`
  (`Papers/arxiv_2403_11546/ApproximateComplexity.lean`) shows in arbitrary dimension $n \ge 1$ on
  $\Omega = [-1, 1]^n$ ($\rho(\Omega) = \alpha(\Omega) = 1$), with $1$-Lipschitz $f(\mathbf{x}) = \|\mathbf{x}\|_\infty$
  and normalized $1$-Lipschitz $r_q(\mathbf{x}) = \|\mathbf{x}\|_\infty - 1/2$
  ($B_{1/2}(\mathbf{0}) \subseteq Q \subseteq \Omega$), that modified Method NIC with
  `globalMinOracle f` returns $\mathbf{0}$ in $T(\varepsilon) = 1$ oracle call for all
  $\varepsilon > 0$, so no constant $c > 0$ satisfies $(c / \alpha(\Omega))^n / \varepsilon^n \le 1$
  for all $0 < \varepsilon \le 1/2$.
- **Formalized minimax lower bound**: `nemirovsky_yudin_causal_lower_bound` and
  `nemirovsky_yudin_approxNic_lower_bound` (`Papers/arxiv_2403_11546/ApproximateComplexity.lean`)
  prove from first principles under standard Lean axioms (via additive Haar measure and a resisting
  zero-order adversary) that for every compact $\Omega \subseteq E$ with $\mathrm{int}(\Omega) \neq \emptyset$
  in any nontrivial finite-dimensional real normed space $E$, every $\varepsilon > 0$, and any
  constraint-causal oracle sequence (in particular `approxNicRun` with arbitrary parameters
  $(L, \eta, \mathrm{solve})$), there exists a feasible normalized $(1 / \rho(\Omega))$-Lipschitz
  instance $\mathbf{r} = \mathrm{normalizedConstraint}\;\Omega\;1\;\mathbf{r}_{\mathrm{orig}}$ with
  unique interior optimum $\mathbf{x}^* \in \mathrm{int}(\Omega)$ forcing
  $$T(\varepsilon) \ge \left(\frac{1/4}{\alpha(\Omega)}\right)^n \frac{1}{\varepsilon^n}.$$
  On $[-1, 1]^2$, `approxNic_complexity_sandwich_boxSet_fin_two` combines both bounds on a single
  instance.

---

### 3. Diameter Big-$M$ Constant in the MIP Cut Reformulations (Appendix A)

- **Source location**: Appendix A (`appendix.tex`, line 85, referring to the unnumbered $p = 1$
  and $p = \infty$ big-$M$ MIP displays on lines 19–27 and 60–73).
- **Source statement**: After proving equivalence of $\|\mathbf{x} - \mathbf{a}\|_p \ge b$
  ($p \in \{1, \infty\}$) with the big-$M$ mixed-integer linear systems for a sufficiently large
  constant $M > 0$, line 85 remarks that $M$ can always be chosen equal to the diameter of the
  feasible region $\Omega$ (or an upper bound thereof).
- **Note**: In the coordinatewise absolute-value linearization
  $$y_i \ge x_i - a_i,\quad y_i \ge -(x_i - a_i),\quad y_i \le (x_i - a_i) + M z_i,\quad y_i \le -(x_i - a_i) + M(1 - z_i)$$
  with $z_i \in \{0, 1\}$, setting $z_i = 0$ yields $2(x_i - a_i) \le M$ and setting $z_i = 1$
  yields $2(a_i - x_i) \le M$. Feasibility for $\mathbf{x}, \mathbf{a} \in \Omega$ therefore
  requires $2|x_i - a_i| \le M$ for every coordinate $i$, so the sharp diameter constant is
  $2\,\mathrm{diam}(\Omega)$ rather than $\mathrm{diam}(\Omega)$.
- **Compiling counterexamples and adjusted formulation**: On the compact unit interval
  $\Omega = [0, 1] \subseteq \mathbb{R}^1$ (`unitIntervalBox`, $\mathrm{diam}(\Omega) = 1$), taking
  $x = 1 \in \Omega$, $a = 0 \in \Omega$, $b = 1/2$, and $M = \mathrm{diam}(\Omega) = 1$ satisfies
  $\|x - a\|_1 = \|x - a\|_\infty = 1 \ge 1/2$, yet both MIP systems are infeasible
  (`l1Cut_diam_counterexample`, `lInfCut_diam_counterexample` in
  `Papers/arxiv_2403_11546/LinearReformulation.lean`); moreover, no $M < 2\,\mathrm{diam}(\Omega)$
  suffices (`not_exists_isAbsBigMLinearization_unitIntervalBox_of_lt_two`). The sharp repaired
  equivalences for $2\,\mathrm{diam}(\Omega) \le M$ are proved in
  `norm_sub_piLp_one_ge_iff_exists_isL1CutMIP_of_diam` and
  `norm_sub_pi_ge_iff_exists_isLInfCutMIP_of_diam`.

---

### 4. Contraction Proof Step in Example 5.2 (Section 5, Example 5.2)

- **Source location**: Section 5, Example 5.2 (`examples.tex`, lines 164–169).
- **Source statement**: For problem `(P_bad)` on $\Omega = [-1, 1]$, the local-oracle iteration
  satisfies $x^{k+1} = \nu(x^k)$ with $\nu(x) = x - \frac{1}{3}x^3$ on $[-1, 0]$. Lines 166–169
  state that $\nu$ is a contraction on $[-1, 0]$ and apply Banach's fixed-point theorem to conclude
  $\lim_{k \to \infty} x^k = 0$.
- **Proof-step note**: The claimed conclusion $\lim_{k \to \infty} x^k = 0$ is true without any
  change of hypotheses, and is proved unconditionally in `tendsto_badLocalIter_zero` and
  `tendsto_badLocalIter_neg_one` (`Papers/arxiv_2403_11546/Examples.lean`) via monotone bounded
  convergence to the unique fixed point $0$ (`badNu_fixedPt_iff`). Because $\nu'(0) = 1$, $\nu$ is
  $1$-Lipschitz (`lipschitzOnWith_one_badNu`) rather than a uniform $K$-contraction with $K < 1$ on
  $[-1, 0]$ (`not_exists_contracting_badNu`).

## Source & Attribution

- **Title**: *Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint Functions*
- **Author(s)**: Adrian Göß, Alexander Martin, Sebastian Pokutta, Kartikey Sharma
- **Copyright**: Copyright © 2025 Adrian Göß, Alexander Martin, Sebastian Pokutta, Kartikey Sharma
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.11546 (`arXiv:2403.11546v3`); DOI:
  https://doi.org/10.1007/s10898-025-01563-9; *Journal of Global Optimization*, Volume 94,
  pp. 35–63 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are
  an AI-generated mathematical formalization adapted from the source preprint. No endorsement
  by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Structure

Every formalizable definition, lemma, proposition, theorem, remark, table bound, example, and
appendix derivation in the compiled LaTeX source (`ms.tex`) is
formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` normed-lattice, metric, convex, and
additive-Haar measure carriers under standard Lean axioms:

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_11546/Preliminaries.lean` | Sections 1–2 (`introduction.tex`, `algorithm.tex`), Section 3 compactness remark | Solid-lattice positive-part norm calculus (`HasSolidNorm`), `cutRadius`, `IsNormInducedCut`, `feasibleSet`, `relaxedSet`, oracle-driven `nicSeq` / `nicRun`, `globalMinOracle`, `C^1` operator-norm Lipschitz bounds (`lipschitz_convexHull_of_contDiffOn`), `openInternalCoveringNumber`, `normPackingNumber`, and Tikhomirov's covering–packing inequality (`normPackingNumber_le_openInternalCoveringNumber_half`). |
| `Papers/arxiv_2403_11546/Convergence.lean` | Section 3 (`convergence.tex`) | Cut-off and outer-approximation lemmas (`notMem_relaxedSet_succ_of_not_le_zero`, `feasibleSet_subset_relaxedSet`), feasibility convergence (`nic_feasibility`), point-dependent and `Q_k`-relative Lipschitz extensions (`pointDep_infinite_clusterPt_feasible`), global optimality convergence (`nic_global_optimality`, `nic_global_optimality_globalMinOracle`), multi-component and product-subspace cuts (`multiComponent_subseq_and_clusterPt_isMinOn`, `cutRadius_le_norm_fst_sub_of_mem_feasibleSet`), local optimality preservation (`nic_local_optimality`), and mixed-integer / pure-integer specializations (`nic_global_optimality_mixedInteger`, `nic_global_optimality_integer`). |
| `Papers/arxiv_2403_11546/InfeasibleTermination.lean` | Section 4.1 & Table 2 (`termination.tex:7-71`), Appendix B (`appendix.tex:88-136`) | Minimum positive-part violation `minViolation`, finite termination bounds via packing numbers, covering numbers, and finite cardinality (`exists_nicRun_infeasible_le_packingNumber`, `exists_nicRun_infeasible_le_encard`), additive-Haar `volumeRatioBound` (`exists_nicRun_infeasible_le_volumeRatioBound`), and exact volume ratios for `L^∞` boxes (`volumeRatioBound_boxSet`), integer lattice boxes (`volumeRatioBound_intBoxSet_eq_prod`), and Euclidean balls (`volumeRatioBound_euclideanBall`). |
| `Papers/arxiv_2403_11546/DomainGeometry.lean` | Section 4.2 part 1 (`termination.tex:73-125`) | Componentwise `ε`-approximate solutions (`IsApproxSolution`, `approxFeasibleSet`, `lt_norm_sup_zero_piLp_of_not_isApproxSolution`), `domainRadius` and `domainAsphericity` with exact bridges to `Convex.circumradius`, `Convex.inradius`, and `Convex.eccentricity`, general normed-lattice and `Fin m → ℝ` constraint normalizations (`normalizedConstraintNormed`, `normalizedConstraint`), modified Method NIC on coordinate-equipped normed lattices, `PiLp p` (`1 ≤ p ≤ ∞`), and `Fin m → ℝ` (`approxNicSeq`, `approxNicRunCoord`, `approxNicRunPiLp`, `approxNicRun`, `approxOracleCallsCoord`, `approxOracleCallsPiLp`, `approxOracleCalls`), and zero-order constraint causality (`IsConstraintZeroOrderCausal`, `isConstraintZeroOrderCausal_approxNicSeq`). |
| `Papers/arxiv_2403_11546/ApproximateComplexity.lean` | Section 4.2 part 2 (`termination.tex:125-159`) | Closed-ball Minkowski volume ratio (`volumeRatioBound_closedBall`), volumetric upper complexity bounds over general normed lattices, `PiLp p` (`1 ≤ p ≤ ∞`), and `Fin m → ℝ` (`approxNicRunCoord_returned_oracleCalls_le`, `approxNicRunPiLp_returned_oracleCalls_le`, `approxNicRun_returned_oracleCalls_le`, `exists_approxNicRunPiLp_returned_stepB_of_le_one`, `exists_approxNicRun_returned_stepB_of_le_one`), scale-consistent floor-radius repairs (`exists_approxNicRunPiLp_returned_unnormalized`, `exists_approxNicRunPiLp_returned_normalized`, `exists_approxNicRun_returned_unnormalized`, `exists_approxNicRun_returned_normalized`), first-principles Nemirovsky–Yudin minimax lower bounds (`nemirovsky_yudin_causal_lower_bound_piLp`, `nemirovsky_yudin_approxNicPiLp_lower_bound`, `nemirovsky_yudin_causal_lower_bound`, `nemirovsky_yudin_approxNic_lower_bound`), two-sided `Θ(ε^{-2})` complexity sandwiches (`approxNicPiLp_complexity_sandwich_boxSet_fin_two`, `approxNic_complexity_sandwich_boxSet_fin_two`), and Section 4.2 counterexamples. |
| `Papers/arxiv_2403_11546/Examples.lean` | Section 5 (`examples.tex`) | Trigonometric benchmark `(P_sin)` and joint Section 3 non-vacuity witness (`sinProblem_joint_nic_convergence`), local-vs-global oracle suboptimality benchmark `(P_bad)` (`tendsto_badLocalIter_zero`, `badProblem_globalMinOracle_returns_one`), and Berthold's cut-comparison benchmark `(P_comp)` with proven Euclidean Lipschitz bounds (`lipschitz_bertholdR1`, `lipschitz_bertholdR2`, `lipschitz_bertholdOrigVec`, `lipschitz_bertholdManipVec`), minimal Lipschitz optimality `L = √20` (`sqrt_twenty_le_of_lipschitz_bertholdManipVec`), nonemptiness (`nonempty_feasibleSet_bertholdOrigVec`), and both cut-radius dominance regimes (`berthold_separate_gt_combined_at_init_verified`, `berthold_combined_gt_separate_at_init`). |
| `Papers/arxiv_2403_11546/LinearReformulation.lean` | Appendix A (`appendix.tex:3-86`) | Exact big-`M` mixed-integer linear reformulations of `1`-norm and `∞`-norm cuts over ordered fields (`ℝ` and `ℚ`, `l1Cut_iff_exists_isL1CutMIP`, `lInfCut_iff_exists_isLInfCutMIP`), normed equivalences on `PiLp 1` and `Fin n → ℝ`, rational witness `exists_isL1CutMIP_and_isLInfCutMIP_fin_two_rat`, diameter big-`M` counterexamples (`l1Cut_diam_counterexample`, `lInfCut_diam_counterexample`), and sharp `2 * diam(Ω) ≤ M` repairs. |
