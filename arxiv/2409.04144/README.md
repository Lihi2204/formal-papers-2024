# Decentralized Optimal Control (`arxiv-2409.04144`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms of:

> Hongdan Li, Yawen Sun, and Huanshui Zhang,
> *A General Method for Optimal Decentralized Control with Current State/Output Feedback
> Strategy*, `arXiv:2409.04144v1` (2024).

## Formalization Notes

The notes below record verified mathematical statement discrepancies encountered while formalizing Hongdan Li, Yawen Sun, and Huanshui Zhang, *A General Method for Optimal Decentralized Control with Current State/Output Feedback Strategy* (`arXiv:2409.04144v1`, compiled source `arXivdecentralized08.tex`) in Lean 4, together with explicit Lean counterexamples on canonical positive-semidefinite/positive-definite matrix carriers and the exact amended theorems proved in the formalization.

---

### Statement Discrepancies (with Lean Counterexamples)

#### 1. Section 2.2, Eq. (`2.5`), trace formula for $J_N$ (`arXiv:2409.04144v1`, p. 3)

- **Printed statement**:
  $$J_N = \mathrm{tr} \sum_{k=0}^N \left\{ [Q_{11} + K_1(k)' R_{11} K_1(k)] X_{11}(k) + 2[Q_{12} + K_1(k)' R_{12} K_2(k)] X_{12}(k) + [Q_{22} + K_2(k)' R_{22} K_2(k)] X_{22}(k) \right\}.$$
- **Note**:
  1. The printed trace formula omits the terminal state penalty $\mathrm{tr}(P_{N+1} X(N+1)) = x(N+1)' P_{N+1} x(N+1)$ present in the preceding quadratic sum and in Eq. (`f2.3`).
  2. The middle cross term multiplies $[Q_{12} + K_1(k)' R_{12} K_2(k)] \in \mathbb{R}^{n_1 \times n_2}$ by $X_{12}(k) = x_1(k) x_2(k)' \in \mathbb{R}^{n_1 \times n_2}$ instead of $X_{12}(k)' = x_2(k) x_1(k)' \in \mathbb{R}^{n_2 \times n_1}$. When $n_1 \neq n_2$ the matrix product is ill-typed, and even when $n_1 = n_2$ with positive-semidefinite weighting matrices, its trace differs from $2\, x_1(k)' [Q_{12} + K_1(k)' R_{12} K_2(k)] x_2(k)$ when $Q_{12}$ is asymmetric.
- **Lean counterexamples**:
  - [`exists_posSemidef_terminal_term_omission_ne`](Papers/arxiv_2409_04144/StateFeedback.lean) (`n₁ = n₂ = Fin 1`, $Q = R = 0$, $P_{N+1} = I_2 \succeq 0$, $x_0 = [1, 1]'$, $N = 0$): `decentralizedCost = 2` while the trace expression without the terminal term equals `0`.
  - [`exists_posSemidef_untransposed_trace_ne`](Papers/arxiv_2409_04144/StateFeedback.lean) (`n₁ = n₂ = Fin 2`, $Q \succeq 0$, $R = 0$, $P_{N+1} = 0$): the untransposed trace term yields a different cost value than `decentralizedCost`.
- **Formalized statement**: [`decentralizedCost_eq_block_trace`](Papers/arxiv_2409_04144/StateFeedback.lean) replaces $X_{12}(k)$ with $X_{12}(k)^\top$ and restores $+\,\mathrm{tr}(P_{N+1} X(N+1))$.

#### 2. Section 3.1, Theorem 1, multi-stage global sufficiency (`arXiv:2409.04144v1`, pp. 3–4)

- **Printed statement**: Theorem 1 states that "The solution of Problem 1 is given by" the coupled first-order equations (`3.1`)–(`3.2`) together with (`x11`)–(`x22`) and the backward Riccati recursion (`3.5`).
- **Note**: Because the cost functional $J_N(K_1, K_2; x_0)$ on a multi-stage horizon $N \ge 1$ is coupled nonlinearly across stages through $x(k)$, Eqs. (`3.1`)–(`3.2`) are first-order stationarity conditions: they are necessary for global optimality ([`theorem1_necessary_of_isOptimal`](Papers/arxiv_2409_04144/StateFeedbackStationarity.lean)), necessary and sufficient for single-step coordinate optimality at every stage $k \le N$ ([`isStepOptimalDecentralizedGain_iff_stationarity`](Papers/arxiv_2409_04144/StateFeedbackStationarity.lean)), and necessary and sufficient for global optimality at horizon $N = 0$ ([`isOptimalDecentralizedGain_zero_iff`](Papers/arxiv_2409_04144/StateFeedbackStationarity.lean)), but they are **not sufficient** for global optimality in Problem 1 when $N \ge 1$.
- **Lean counterexample**: [`exists_stationarity_not_isOptimalDecentralizedGain`](Papers/arxiv_2409_04144/StateFeedbackStationarity.lean) constructs an explicit $N = 1$ system on `Fin 1 ⊕ Fin 1` with $Q, P_2 \succeq 0$ and $R = I_2 \succ 0$ where $(K_1, K_2) \equiv (0, 0)$ satisfies both stationarity equations at $k = 0$ and $k = 1$ yet achieves strictly higher cost than a joint modification of $K_1(0)$ and $K_2(1)$.
- **Amended theorems**: Necessity for global optimality ([`theorem1_necessary_of_isOptimal`](Papers/arxiv_2409_04144/StateFeedbackStationarity.lean)), exact characterization of single-step optimality ([`isStepOptimalDecentralizedGain_iff_stationarity`](Papers/arxiv_2409_04144/StateFeedbackStationarity.lean)), and exact global optimality equivalence for $N = 0$ ([`isOptimalDecentralizedGain_zero_iff`](Papers/arxiv_2409_04144/StateFeedbackStationarity.lean)).

#### 3. Section 3.3, second output-feedback optimality equation (`arXiv:2409.04144v1`, p. 6)

- **Printed statement**: The simplified form of the second optimality condition (`∂H^y_N / ∂K_2^y = 0`) reads:
  $$0 = \Upsilon_{12}^{y\prime} K_1^y H_1 X_{11} H_2' + M_{21}^y(k) X_{12}(k) H_2' + \Upsilon_{22}^y(k) K_2^y(k) H_2 X_{22}(k) H_2' + M_{22}^y(k) X_{22}(k)' H_2'.$$
- **Note**: The leading term writes $X_{11}$ instead of $X_{12}(k)$. When $n_1 \neq n_2$ this product is dimensionally mismatched ($H_1 X_{11} H_2'$ has $n_1 \times n_2$ incompatibility on the middle multiplication), and even when $n_1 = n_2$ and $H_1 = H_2 = I_1$, the literal $X_{11}$ formula fails at a globally optimal output-feedback controller. (The preceding expanded derivative line similarly wrote $X_{22}'$ in the final term, which equals $X_{22}$ by symmetry.)
- **Lean counterexample**: [`outputOptEq₂_literal_X₁₁_counterexample`](Papers/arxiv_2409_04144/OutputFeedback.lean) exhibits an explicit `Fin 1 ⊕ Fin 1` system with $Q = R = P_1 = H_1 = H_2 = I_1 \succ 0$ and globally optimal horizon-0 gains $(K_1^y, K_2^y)$ satisfying both amended equations (`outputOptEq₁`, `outputOptEq₂`) while the literal $X_{11}$ expression is nonzero.
- **Amended definition & theorems**: [`outputOptExpr₂`](Papers/arxiv_2409_04144/OutputFeedback.lean), [`outputOptEqs_of_isOptimalOutputGain`](Papers/arxiv_2409_04144/OutputFeedback.lean), [`isStepOptimalOutputGain_iff_outputOptEqs`](Papers/arxiv_2409_04144/OutputFeedback.lean), and [`isOptimalOutputGain_zero_iff`](Papers/arxiv_2409_04144/OutputFeedback.lean).

---

### Formalization Notes (Minor Notation & Intermediate Typographic Slips)

- **Section 3.1, Theorem 1 proof lines (`arXiv:2409.04144v1`, p. 4)**: The intermediate expanded derivative calculations write $P_{12}(k+1)$ and $R_{12}$ without transposes in several slots before collecting into the block formulas (`3.1`)–(`3.2`); the block formulas themselves use the exact transposed blocks `P.toBlocks₁₂ᵀ` and `R.toBlocks₁₂ᵀ` established in [`toBlocks₁₁_upsilonMat`](Papers/arxiv_2409_04144/StateFeedbackStationarity.lean)–[`toBlocks₂₂_mMat`](Papers/arxiv_2409_04144/StateFeedbackStationarity.lean).
- **Section 3.2, Kronecker block matrix `\bar{A}(k)` (`arXiv:2409.04144v1`, p. 5)**: In [`kroneckerSysMat`](Papers/arxiv_2409_04144/ForwardRiccatiAndKronecker.lean), the `(2, 2)` block is written $X_{22}(k) \otimes \Upsilon_{22}(k)$ verbatim, matching $X_{22}(k)^\top \otimes \Upsilon_{22}(k)$ since $X_{22}(k) = x_2(k) x_2(k)^\top$ is symmetric (`X₂₂.IsSymm` in [`kroneckerSysMat_mulVec_gainStack`](Papers/arxiv_2409_04144/ForwardRiccatiAndKronecker.lean)).
- **Section 3.3, Output equation (`o1`, `arXiv:2409.04144v1`, p. 5)**: Eq. (`o1`) writes $y_i(k) = H_i x(k)$ with full state $x(k)$, whereas $H = \mathrm{diag}(H_1, H_2)$ (`o2`, `s1`, and the subsequent optimality equations) requires $H_i$ to act on the $i$-th subsystem state $x_i(k)$, as formalized in [`outputSignal`](Papers/arxiv_2409_04144/OutputFeedback.lean) and [`outputMatrix`](Papers/arxiv_2409_04144/OutputFeedback.lean).
- **Section 3.3, expanded derivative lines (`arXiv:2409.04144v1`, p. 6)**: Several expanded occurrences of $P_{12}^y(k+1)'$ omit the transpose on the off-diagonal block $P_{12}^y(k+1)$; the formalization preserves symmetry throughout (`isSymm_outputBackwardRiccati`).

## Source & Attribution

- **Title**: *A General Method for Optimal Decentralized Control with Current State/Output Feedback Strategy*
- **Author(s)**: Hongdan Li, Yawen Sun, Huanshui Zhang
- **Copyright**: Copyright © 2024 Hongdan Li, Yawen Sun, Huanshui Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04144 (`arXiv:2409.04144v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All theorems in `Papers.arxiv_2409_04144` depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over canonical Mathlib `Matrix` carriers and the `PaperLib.Optimization.Control.Riccati.Basic` trajectory/cost interface (`Matrix.controlTrajectory`, `Matrix.lqrFiniteCost`, `Matrix.lqrControlHessian`).

- **State-Feedback Formulation & Stationarity (Sections 2 & 3.1, Problem 1, Theorem 1)**:
  - Subsystem block dynamics `f2.4`, outer-product recursions `x11`–`x22`, quadratic block cost, and the repaired block-trace representation of `2.5` (discrepancy counterexamples in `## Formalization Notes`) are proved unconditionally.
  - Under $Q, R, P_{N+1} \succeq 0$, the coupled matrix equations (`3.1`)–(`3.2`) are proved necessary for global optimality (`theorem1_necessary_of_isOptimal`), necessary and sufficient for single-step coordinate optimality at every stage $k \le N$ (`isStepOptimalDecentralizedGain_iff_stationarity`), and necessary and sufficient for Problem 1 at horizon $N = 0$ (`isOptimalDecentralizedGain_zero_iff`). For multi-stage horizons $N \ge 1$, an explicit positive-definite witness (`exists_stationarity_not_isOptimalDecentralizedGain`) shows that stationarity alone is not globally sufficient.
- **Forward Riccati Iteration, Kronecker System, & Algorithm 1 (Section 3.2)**:
  - Forward Riccati iteration (`3.05`), Remark 2 equivalence and convergence of forward and backward Riccati sequences to the steady-state algebraic Riccati solution when closed-loop powers $(A + B K)^k \to 0$, and the Kronecker vectorization equivalence (Lemma 1) are proved in general.
  - Exact Taylor expansion, global minimality, and Fréchet derivatives of the least-squares residual $f(\bar{x}) = \|\bar{A}\bar{x} - \bar{b}\|_2^2$ are proved. For the auxiliary optimal-control subproblem (`a1`)–(`a2`), global minimality of the initial feedback step $v^0 = -g_0(\bar{x}^0)$ is proved explicitly at $I = 0$ (`isMin_optControlCost_zero`); Algorithm 1 is implemented directly via `alg1Inner`, `alg1OuterSeq` ($\bar{x}^{i+1} = \bar{x}^i - g_i(\bar{x}^i)$), and `alg1TimeSeq` ($\bar{x}(k) = \bar{x}^I(k)$) with exact quadratic residual decrease (`lsResidual_alg1Step_eq`), monotonic outer descent (`lsResidual_alg1OuterSeq_antitone`), exact error propagation (`alg1OuterSeq_sub_sol_eq`), inner geometric convergence to the Newton step (`tendsto_alg1Inner`), and superlinear outer convergence (`tendsto_alg1OuterSeq`) under positive definiteness of $\bar{R}$ and injectivity of $\bar{A}$.
- **Output-Feedback Extension (Section 3.3)**:
  - Measurement and control equations (`o1`–`o2`), outer-product dynamics (`s1`), Hamiltonian and backward Riccati recursion (`o3.3`–`o3.5`), equivalence to induced block-diagonal state feedback $K(k) = K^y(k) H$, and necessity/step-optimality of the coupled output-feedback equations (with $X_{12}$ in the leading term of the second equation) are mechanized in full, alongside a positive-definite intended-domain witness and a counterexample to the printed $X_{11}$ term.
- **Four-Dimensional Example (Section 4)**:
  - The four `.eps` plot files referenced in Section 4 (`K1.eps`, `K2.eps`, `Error.eps`, `trX.eps`) are not present in the staged arXiv source bundle (`arXiv:2409.04144v1`). Rather than plotting trajectories, the formalization establishes the exact structural properties of the 4D benchmark parameters (`exampleA`, `exampleB`, `exampleQ`, `exampleR`, `exampleP₀`, `examplex₀`): explicit invertibility of $A$ and $B$, positive definiteness of all forward Riccati iterates, rank deficiency/singularity of $\bar{A}(0)$ (explaining why $\bar{R} \succ 0$ is needed), invertibility and monotonic residual descent under Algorithm 1, and exact equivalence between $\bar{A}(0)\bar{x}(0) = \bar{b}(0)$ and global optimality at horizon $N = 0$.

## Module Organization

- [`StateFeedback.lean`](Papers/arxiv_2409_04144/StateFeedback.lean): Problem 1 (`f2.1`–`f2.3`), block state dynamics (`f2.4`), outer products (`x11`–`x22`), quadratic/trace cost formulas (`2.5`), and PSD counterexamples for the trace cost formula.
- [`StateFeedbackStationarity.lean`](Papers/arxiv_2409_04144/StateFeedbackStationarity.lean): Backward Riccati recursion (`3.5`), control-Hessian `upsilonMat` and cross-coupling `mMat`, single-step cost variation, Theorem 1 (`3.1`–`3.2`), $N = 0$ characterization, and multi-step non-sufficiency witness.
- [`ForwardRiccatiAndKronecker.lean`](Papers/arxiv_2409_04144/ForwardRiccatiAndKronecker.lean): Forward Riccati iteration (`3.05`), steady-state ARE consistency and convergence (Remark 2), Kronecker vectorization (Lemma 1), and symmetry/positive definiteness of the Kronecker block matrix $\bar{A}$.
- [`AlgorithmAndExamples.lean`](Papers/arxiv_2409_04144/AlgorithmAndExamples.lean): Least-squares residual $f(\bar{x})$, optimal-control subproblem (`a1`–`a2`), Algorithm 1 convergence theorems, and Section 4 4D matrix definitions and properties.
- [`OutputFeedback.lean`](Papers/arxiv_2409_04144/OutputFeedback.lean): Output-feedback dynamics (`o1`–`o2`, `s1`), Riccati/Hamiltonian framework (`o3.3`–`o3.5`), optimality equations, intended-domain witness, and counterexample to the literal $X_{11}$ term in the second optimality equation.
- [`Bridge.lean`](Papers/arxiv_2409_04144/Bridge.lean): Cross-section unifications linking state-feedback stationarity, backward/forward Riccati iterations, Kronecker systems, Algorithm 1 convergence, output-feedback reduction to state feedback, and the 4D benchmark example.
- `## Formalization Notes`: Verified mathematical discrepancies in the compiled preprint with Lean counterexamples and formalization notes.
