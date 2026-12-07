# Output Feedback Minimax Adaptive Control (`arXiv:2409.04115v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Olle Kjellqvist, Anders Rantzer
- **Title**: *Output Feedback Minimax Adaptive Control*
- **Preprint**: `arXiv:2409.04115v1` (https://arxiv.org/abs/2409.04115)

## Formalization Notes

During the formalization of Olle Kjellqvist and Anders Rantzer, *"Output Feedback Minimax Adaptive
Control"* (`arXiv:2409.04115v1`), four minor statement discrepancies were identified in the compiled
TeX source. Each item below cites the exact compiled source location in `arXiv:2409.04115v1`,
explains the discrepancy concisely, references the compiling counterexample in
`Papers/arxiv_2409_04115/StabilityAndTransfer.lean`, and points to the amended statement proved
under standard Lean axioms.

### 1. Transposed Row-Rank and Column-Rank Conditions in Assumption 1

- **Source location**: `tex/output_feedback.tex`, lines 28–35
  (`\label{assumption:output_feedback:problem}`, Section 2.3 of `arXiv:2409.04115v1`).
- **Note**: Assumption 1 states that for each $M = (A, B, G, C, D) \in \mathcal{M}$,
  $\begin{bmatrix} A & G \end{bmatrix} \in \mathbb{R}^{n_x \times (n_x + n_w)}$ and
  $D \in \mathbb{R}^{n_y \times n_v}$ have full *column* rank and
  $\begin{bmatrix} A^\top & \sqrt{Q} \end{bmatrix}^\top \in \mathbb{R}^{2 n_x \times n_x}$ has full
  *row* rank. The terms "column rank" and "row rank" are swapped:
  1. Whenever $n_x \ge 1$ and $n_w \ge 1$, $\operatorname{rank}\begin{bmatrix} A & G \end{bmatrix}
     \le n_x < n_x + n_w$ cannot have full column rank, and $\operatorname{rank}\begin{bmatrix} A \\
     \sqrt{Q} \end{bmatrix} \le n_x < 2 n_x$ cannot have full row rank.
  2. When $n_y > n_v$ (e.g., $D = \begin{bmatrix} 1 \\ 0 \end{bmatrix} \in \mathbb{R}^{2 \times 1}$),
     $D$ has full column rank while $D D^\top$ is singular, so $(D D^\top)^{-1}$ in the forward
     Riccati recursion `\eqref{eq:certain:output_feedback:forward_riccati}` is undefined.
- **Counterexample & amended statement**:
  - Counterexample: `Papers.arxiv_2409_04115.errata_assumption1_rank_swap` in
    `Papers/arxiv_2409_04115/StabilityAndTransfer.lean`.
  - Amended condition: `Papers.arxiv_2409_04115.IsRegularOutputFeedbackModel` in
    `Papers/arxiv_2409_04115/OutputFeedbackRiccati.lean` requires full row rank of
    $\begin{bmatrix} A & G \end{bmatrix}$ and $D$ (`(M.A * M.Aᵀ + M.G * M.Gᵀ).PosDef` and
    `(M.D * M.Dᵀ).PosDef`; full column rank of $\begin{bmatrix} A^\top & \sqrt{Q} \end{bmatrix}^\top$
    is automatic under the standing assumption $Q \succ 0$), which is satisfied by the Section 4.2
    models (`isRegularOutputFeedbackModel_mpOutputModel`,
    `isRegularOutputFeedbackModel_nmpOutputModel`).

### 2. Semidefinite Boundary Case $S_t - Q \succeq 0$ in the Unboundedness Clause of Lemma 1

- **Source location**: `tex/output_feedback.tex`, line 92
  (`\label{lemma:prel:output_feedback:W}`, Section 2.3 of `arXiv:2409.04115v1`).
- **Note**: The final sentence of Lemma 1 states that if $S_t \nsucc Q$ for any $t \ge 0$,
  then the minimax value `\eqref{eq:output_feedback:objective}` of Problem 3 is unbounded. At the
  positive semidefinite boundary $S_t - Q \succeq 0$ with $S_t \nsucc Q$ (for example, $n_x = n_u =
  n_w = n_y = n_v = 1$ with $A = 0$, $B = 1$, $G = 1$, $C = 1$, $D = 1$, $Q = 1$, $R = 1$,
  $\gamma = 2$, $\hat{x}_0 = 0$, and $S_0 = 1 = Q$), every standing assumption of Problem 3 and
  amended Assumption 1 holds, every forward Riccati matrix $X_t \succ 0$ is nonsingular ($X_0 = 4$,
  $S_t = 4 \succ Q$ for all $t \ge 1$), $S_0 \nsucc Q$ holds, yet the minimax value of Problem 3 is
  $0 < +\infty$ (achieved by $\mu \equiv 0$).
- **Counterexample & amended statement**:
  - Counterexample: `Papers.arxiv_2409_04115.errata_lemma1_semidefinite_boundary` in
    `Papers/arxiv_2409_04115/StabilityAndTransfer.lean`.
  - Amended theorem: `Papers.arxiv_2409_04115.outputFeedbackWorstCost_eq_top_of_not_posSemidef`
    and `Papers.arxiv_2409_04115.outputFeedbackValue_eq_top_of_not_posSemidef` in
    `Papers/arxiv_2409_04115/OutputFeedback.lean` establish that if $S_s \succ Q$ for all $s < t$
    and $S_t - Q \nsucceq 0$ (`¬ (riccatiSeq ... t - Q).PosSemidef`), then the worst-case cost is
    $+\infty$ (`⊤`) for every policy $\mu$.

### 3. Omitted Lower-Bound Hypothesis $\bar{V} \ge V_0$ in the 1-Periodic Bellman Corollary

- **Source location**: `tex/bellman_inequalities.tex`, lines 101–115
  (`\label{col:periodic_1}`, Section 3.1 of `arXiv:2409.04115v1`).
- **Note**: The `1`-periodic corollary specializes `\label{thm:periodic}` to $\tau = 1$,
  stating that if $\mathcal{B}_{\bar{\eta}} \bar{V} \le \bar{V}$ for some real-valued $\bar{V}$ and
  feedback law $\bar{\eta}$, then the value iteration $V_0, V_1, \dots$ is bounded and
  $u_t = \bar{\eta}(z_t, r_t)$ achieves a worst-case cost at most $\bar{V}(z_0, 0)$, without
  carrying forward the lower-bound assumption $\bar{V} \ge V_0$ from `\label{thm:periodic}`. Without
  $\bar{V} \ge V_0$, the constant function $\bar{V}(z, r) \equiv -1$ satisfies
  $\mathcal{B}_{\bar{\eta}} \bar{V} = -1 \le \bar{V}$ on an unstable uncontrollable instance of
  Problem 1 ($\hat{A} = 2$, $\hat{B} = 0$, $\hat{G} = 0$, $H = \operatorname{diag}(1, 1, -1)$) whose
  value iteration diverges to $+\infty$ at $z_0 = 1$ and whose zero-horizon cost $0$ exceeds
  $\bar{V}(0, 0) = -1$.
- **Counterexample & amended statement**:
  - Counterexample: `Papers.arxiv_2409_04115.errata_corollary_periodic1_missing_lower_bound` in
    `Papers/arxiv_2409_04115/StabilityAndTransfer.lean`.
  - Amended theorems: `Papers.arxiv_2409_04115.valueIter_le_of_bellmanLawOp_le`,
    `Papers.arxiv_2409_04115.principalWorstCost_of_bellmanLawOp_le`, and
    `Papers.arxiv_2409_04115.exists_bound_valueIter_of_bellmanLawOp_le` in
    `Papers/arxiv_2409_04115/PeriodicBellman.lean` include `valueInit P ≤ Vbar` explicitly.

### 4. State-Matrix $(2, 2)$ Entry and Feedback Sign in Appendix Lemma 2

- **Source location**: `tex/appendix.tex`, lines 45–64
  (`\label{lemma:stability_conditions}`, Appendix of `arXiv:2409.04115v1`).
- **Note**: Appendix Lemma 2 is invoked in the proof of Proposition 1 (`tex/examples.tex`,
  line 32) to characterize Schur stability of the delayed-integrator closed-loop matrix
  $A_i - B K_i = \begin{bmatrix} 1 & i \\ 0 & 0 \end{bmatrix} - \begin{bmatrix} 0 \\ 1 \end{bmatrix}
  K_i$, whose characteristic polynomial is $(z - 1)(z + k_2^i) + i k_1^i$ as computed in the proof
  (`tex/appendix.tex`, line 69). However, the displayed system in the statement of Lemma 2 prints
  the $(2, 2)$ entry of the state matrix as $1$ instead of $0$ and writes $u[t] = K_i x[t]$ instead
  of $u[t] = -K_i x[t]$. For $i = 1$ and $K_1 = \begin{bmatrix} 1/2 & 0 \end{bmatrix}$, the Jury
  inequalities `\eqref{eq:stability_conditions}` ($1/2 > 0$ and $-1/2 < 0 < 5/4$) hold, while
  neither $\begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix} + \begin{bmatrix} 0 \\ 1 \end{bmatrix} K_1$
  nor $\begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix} - \begin{bmatrix} 0 \\ 1 \end{bmatrix} K_1$ is
  Schur stable.
- **Counterexample & amended statement**:
  - Counterexample: `Papers.arxiv_2409_04115.errata_appendix_lemma2_literal_matrix` in
    `Papers/arxiv_2409_04115/StabilityAndTransfer.lean`.
  - Amended theorem: `Papers.arxiv_2409_04115.isSchurStable_delayedIntegrator_sub_iff` in
    `Papers/arxiv_2409_04115/StabilityAndTransfer.lean` proves that for $s \in \{1, -1\}$,
    `delayedIntegratorA s - delayedIntegratorB * K` is Schur stable if and only if
    $0 < s K_{0,0}$ and $s K_{0,0} - 1 < K_{0,1} < 1 + s K_{0,0} / 2$.

## Source & Attribution

- **Title**: *Output Feedback Minimax Adaptive Control*
- **Author(s)**: Olle Kjellqvist, Anders Rantzer
- **Copyright**: Copyright © 2024 Olle Kjellqvist, Anders Rantzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04115 (`arXiv:2409.04115v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, problems, assumptions, lemmas, propositions, theorems, corollaries,
and analytical examples from the compiled TeX source of `arXiv:2409.04115v1` are formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or
megatheorems. Four minor statement discrepancies in `arXiv:2409.04115v1` are documented with
compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

Empirical MOSEK semidefinite-programming solves for `τ = 2` / `τ = 4` and stochastic time-series
simulation plots in Section 4 are numerical illustrations rather than mathematical theorems; all
analytical statements in Section 4 (including the `τ = 1` impossibility proposition for the
state-delayed integrator, an explicit `τ = 1`, `γ = 6` synthesis certificate for the input-delayed
integrator, and the exact transfer functions, zeros, Bode magnitude identity, and regularity of the
Section 4.2 minimum-phase and nonminimum-phase double-integrator models) are proved in Lean.

## Section-to-Module Mapping

| Paper Section (`arXiv:2409.04115v1`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| §1.2 Notation & §2.1 Principal Problem (`Problem 1`) | `Papers/arxiv_2409_04115/Defs.lean` | `vecQuadForm`, `quadForm₃`, `schurComplementDD`, `IsAdmissibleHessian`, `PrincipalProblem`, `CausalPolicy`, `infoState`, `bellmanPolicyOp`, `bellmanOp`, `valueIter`, `valueLimit` |
| §2.1 Dynamic Programming (`Theorem 1`, items 1–8) | `Papers/arxiv_2409_04115/PrincipalBellman.lean` | Finite-horizon dynamic programming (`iInf_iSup_principalCost_eq_valueIter`), coercive lower-semicontinuous attainment (`optimalFeedbackLaw`), `monotone_valueIter`, `exists_tendsto_valueIter_iff_bddAbove`, `principalValue_lt_top_iff_tendsto_valueIter`, `principalValue_eq_valueLimit`, `bellmanOp_valueLimit_eq`, `valueLimit_le_of_isFixedPoint`, `principalWorstCost_optimalCausalPolicy_eq_principalValue` |
| §2.2 State Feedback (`Problem 2`, `Theorem 2`) | `Papers/arxiv_2409_04115/StateFeedback.lean` | `StateFeedbackProblem`, `stateFeedbackHessian`, `isAdmissibleHessian_stateFeedbackHessian`, `StateFeedbackProblem.toPrincipalProblem`, `principalWorstCost_toPrincipalProblem`, `stateFeedbackValue_eq_principalValue` |
| §2.3 Output Feedback Preliminaries (`Problem 3`, `Assumption 1`, forward Riccati) | `Papers/arxiv_2409_04115/OutputFeedbackRiccati.lean` | `OutputFeedbackModel`, `OutputFeedbackProblem`, `worstPastValue`, `outputFeedbackWorstCost_eq_iSup_worstPastValue`, repaired `IsRegularOutputFeedbackModel`, `riccatiX`, `riccatiL`, `riccatiNextS`, `riccatiSeq`, `hinfObserverState`, `outputFeedbackStageHessian`, `quadForm₃_outputFeedbackStageHessian` |
| §2.3 Output Feedback Reductions (`Lemma 1`, `Assumption 2`, `Theorem 3`, `Theorem 4`) | `Papers/arxiv_2409_04115/OutputFeedback.lean` | `worstPastValue_eq`, `outputFeedbackWorstCost_eq_top_of_not_posSemidef`, `IsRiccatiFixedPoint`, `IsStabilizingRiccatiFixedPoint`, `knownDynamics_principalWorstCost_eq`, `knownDynamics_outputFeedbackValue_eq`, `stackedModelHessian`, `adaptive_principalWorstCost_eq`, `adaptive_outputFeedbackValue_eq`, `adaptive_stabilizing_reduction` |
| §3.1 Periodic Bellman Inequalities (`Theorem 5`, `Corollaries 5.1–5.3`) | `Papers/arxiv_2409_04115/PeriodicBellman.lean` | `PeriodicSupervisor`, `periodicBellmanOp`, `periodicCausalPolicy`, `periodicCostBound`, `valueLimit_le_of_periodic_bellman_ineq`, `principalWorstCost_periodicCausalPolicy_le_bound`, `eq_valueLimit_of_isLeast_periodic_fixedPoint_boundedInfo`, `principalWorstCost_periodicOptimalComponents_le`, `principalWorstCost_of_bellmanLawOp_le` |
| §3.2 Explicit Synthesis (`Theorem 6`) | `Papers/arxiv_2409_04115/ExplicitSynthesis.lean` | `piecewiseQuadPair`, `piecewiseQuadVal`, `IsCEArgmaxSelector`, `ceArgmaxSelector`, `cePeriodicSupervisor`, `lmiOperatorG`, `explicitCostBound`, `explicit_periodic_synthesis`, `explicit_periodic_synthesis_ceArgmax` |
| §1.1, §4.2, Appendix (`Lemma 2`) & Discrepancy Counterexamples | `Papers/arxiv_2409_04115/StabilityAndTransfer.lean` | `isSchurStable_fin2_iff`, `isSchurStable_delayedIntegrator_sub_iff`, `sisoTransferFun_doubleIntegrator_mp`, `sisoTransferFun_doubleIntegrator_nmp`, `norm_sisoTransferFun_doubleIntegrator_mp_eq_nmp`, `errata_assumption1_rank_swap`, `errata_lemma1_semidefinite_boundary`, `errata_corollary_periodic1_missing_lower_bound`, `errata_appendix_lemma2_literal_matrix` |
| §4.1 Delayed Integrator (`Proposition 1` & `τ = 1` input-delay synthesis) & Multi-Model Unstable Witness | `Papers/arxiv_2409_04115/DelayedExamples.lean` | `not_exists_tau1_stateDelayed_lmi_posSemidef`, `not_exists_tau1_stateDelayed_lmi`, `not_exists_tau1_stateDelayed_lmi_scalarR`, `exists_tau1_inputDelayed_synthesis`, `unstableOutput_stabilizing_reduction` |
| Top-level export | `Papers/arxiv_2409_04115.lean` | Re-exports all modules in `Papers.arxiv_2409_04115` |
