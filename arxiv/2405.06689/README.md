# Policy Iteration for Two-Player General-Sum Stochastic Stackelberg Games

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mikoto Kudo and Youhei Akimoto,
*Policy Iteration for Two-Player General-Sum Stochastic Stackelberg Games* (`arXiv:2405.06689v2`).

## Scope

- Every compiled definition, example, proposition, theorem, and algorithm specification in `arvix_submission.tex` (`arXiv:2405.06689v2`) is formalized inside `namespace Papers.arxiv_2405_06689` and exported via `Papers/arxiv_2405_06689.lean`.
- All proofs depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`s.
- Three source-paper statements in `arXiv:2405.06689v2` require mild corrections documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`: Table 1 (`\label{tbl:sevalues}`, rows 1–2), the sufficient condition for Pareto-optimal policies, and the myopic part of the convergence theorem (`\label{thrm:thrm_algo}` (d), together with Algorithm 3 line `\label{algo:l9}` which invokes `\label{thrm:lemma_impliesPO}`).
- Non-theorem illustrative figures (`figures/paretoOptimality.pdf`, `figures/theorem6_6.pdf`) and qualitative discussion in Section 7 are outside theorem scope; Figure 1, which defines Jean-Marie's game, is fully formalized in `NoSSEExample.lean`.

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2405_06689/Defs.lean` | Section 3 | `StochasticStackelbergGame`, stationary policies, marginalized rewards/transitions, `followerValue`, `leaderValue`, `followerOptValue`, `bestResponse`, `leaderBestResponseValue`, `seValue`, `IsSSEPolicy` |
| `Papers/arxiv_2405_06689/NoSSEExample.lean` | Section 3 | `jeanMarieGame`, exact three-regime follower/leader value formulas, `jeanMarie_table1_counterexample`, `jeanMarie_seValue`, `jeanMarie_paretoFront`, `jeanMarie_not_exists_ssePolicy`, `exists_game_without_ssePolicy` |
| `Papers/arxiv_2405_06689/BucareyOperator.lean` | Section 5, Appendix A | `bucareyOp`, `IsBucareyFPE`, `bucarey_fpe_characterization`, `bucarey_fpe_isSSEPolicy_of_myopic_follower`, `bucarey_fpe_isSSEPolicy_of_follower_indep_trans` |
| `Papers/arxiv_2405_06689/ZhangComparison.lean` | Section 5, Appendix I | `exists_bucarey_fpe_suboptimal`, `IsZhangFixedPoint`, `IsDetBucareyFixedPoint`, `isZhangFixedPoint_iff_isDetBucareyFixedPoint`, `detBucarey_fpe_characterization`, `exists_zhang_fp_suboptimal` |
| `Papers/arxiv_2405_06689/ParetoOptimality.lean` | Section 6.1, Appendix B | `valEq`, `weakDom`, `strictDom`, `reachableValues`, `closureReachableValues`, `paretoFront`, `IsPOPolicy`, compactness/boundary theorems, `seValue_mem_paretoFront_iff_singleton`, `exists_ssePolicy_iff_paretoFront_singleton_subset` |
| `Papers/arxiv_2405_06689/PolicyImprovement.lean` | Section 6.2, Appendices C–E | `leaderQValue`, `policyImprovement_weak`, `policyImprovement_eq_iff`, `policyImprovement_strict_iff`, `no_improvement_of_isPOPolicy`, `lemma_impliesPO_reachable`, `lemma_impliesPO_of_isClosed`, `lemma_impliesPO_myopic_iff` |
| `Papers/arxiv_2405_06689/PolicyIteration.lean` | Section 6.3, Algorithm 1, Appendix F | `ParetoScalarization`, `weightedSumScalarization`, `improvingSet`, `epsOptimalSet`, `exactOptimalSet`, `algo_monotone_and_converges`, `algo_stabilization_iff`, `algo_limit_cone_and_frontier`, `algo_myopic_reachable`, `algo_myopic_of_isClosed`, `policyIteration_convergence`, `runAlgo1`, `runAlgo1_spec` |
| `Papers/arxiv_2405_06689/AlgorithmVariants.lean` | Appendices G, H, J | Convex mixtures, `bestResponseRegion`, `IsPracticalFeasible`, `runAlgo2`, `runAlgo2_spec`, `satisfiesPOSufficientCond`, `runAlgo3`, `runAlgo3_spec`, `policyTeachingObj`, `policyTeachingScalarization`, `isSSEPolicy_maximizes_policyTeachingObj`, `exists_isPOPolicy_maximizes_policyTeachingObj` |
| `Papers/arxiv_2405_06689/Errata.lean` | Section 6.2–6.3, Appendices E–F | `errataGame`, `errata_lemma_impliesPO_counterexample`, `errata_appendixF_sup_strict_lt`, `errata_algo_myopic_counterexample`, `closedNonvacuousGame`, `nonvacuous_lemma_impliesPO_of_isClosed`, `nonvacuous_algo_myopic_of_isClosed`, `nonvacuous_policyIteration_convergence` |

## Canonical Upstream Carriers

- `PMF` (`Mathlib.Probability.ProbabilityMassFunction.Constructions`, `TauCeti.Probability.ProbabilityMassFunction.Finite`)
- `ProbabilityTheory.policyValue`, `optValue`, `policyBellmanOp`, `optBellmanOp`, `bellmanActionVal`, `IsGreedyPolicy` (`PaperLib.Probability.Decision.MarkovDecisionProcess.Basic`)
- `ProbabilityTheory.mgRegPolicyValue`, `mgPolicyTransitionMatrix`, `mgPolicyCost`, `IsMarkovGameKernel` (`PaperLib.Probability.MarkovGame.Basic`)
- `Multiobjective.IsEfficient` (`PaperLib.Optimization.Multiobjective.Basic`)

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source `arvix_submission.tex` (`arXiv:2405.06689v2`, Mikoto Kudo and Youhei Akimoto, *Policy Iteration for Two-Player General-Sum Stochastic Stackelberg Games*) under the paper's standing Section 3 assumptions, together with compiling counterexamples and amended statements in Lean 4.

### 1. Table 1 (`\label{tbl:sevalues}`, lines 503–504): Missing Two-Step Return Factor in Rows 1–2

- **Location**: Section 3, Table 1 (`\label{tbl:sevalues}`, lines 503–504 of `arvix_submission.tex`).
- **Source claim**: In Jean-Marie's two-state game, when $\gamma_B V_B^*(s_1) > x + \gamma_B V_B^*(s_2)$ (so $R_B^*(s_1, f) = b_1$ and $R_B^*(s_2, f) = b_2$), Table 1 lists
  $$V_A^{f\dag}(s_1) = \frac{p}{1 - \gamma_A}, \qquad V_A^{f\dag}(s_2) = \frac{p \gamma_A}{1 - \gamma_A},$$
  and symmetrically in row 2 when $\gamma_B V_B^*(s_2) > x + \gamma_B V_B^*(s_1)$,
  $$V_A^{f\dag}(s_1) = \frac{q \gamma_A}{1 - \gamma_A}, \qquad V_A^{f\dag}(s_2) = \frac{q}{1 - \gamma_A}.$$
- **Note**: Under $(R_B^*(s_1, f), R_B^*(s_2, f)) = (b_1, b_2)$, choosing $a_2$ in $s_1$ (with probability $1 - p$) transitions deterministically to $s_2$, from which $b_2$ transitions deterministically back to $s_1$ in one step with reward $0$. The leader's Bellman equations are therefore
  $$V_A^{f\dag}(s_1) = p\bigl(1 + \gamma_A V_A^{f\dag}(s_1)\bigr) + (1 - p)\gamma_A V_A^{f\dag}(s_2), \qquad V_A^{f\dag}(s_2) = \gamma_A V_A^{f\dag}(s_1),$$
  whose unique solution is
  $$V_A^{f\dag}(s_1) = \frac{p}{(1 - \gamma_A)\bigl(1 + \gamma_A(1 - p)\bigr)}, \qquad V_A^{f\dag}(s_2) = \frac{p \gamma_A}{(1 - \gamma_A)\bigl(1 + \gamma_A(1 - p)\bigr)}$$
  (and symmetrically with $q$ in row 2). The table formula omits the denominator factor $1 + \gamma_A(1 - p)$ (respectively $1 + \gamma_A(1 - q)$) whenever $\gamma_A > 0$ and $0 < p < 1$ (respectively $0 < q < 1$). At the extreme policies $(p, q) = (1, 0)$ and $(0, 1)$, this factor equals $1$, so the Pareto front and SSE non-existence conclusions in lines 486–489 are unaffected.
- **Counterexample**: `Papers.arxiv_2405_06689.jeanMarie_table1_counterexample` (`Papers/arxiv_2405_06689/NoSSEExample.lean`) evaluates `jeanMarieGame` at $x = 1$, $y = 10$, $\gamma_A = \gamma_B = 1/2$, and $(p, q) = (4/5, 0)$, where the row-1 condition holds and $V_A^{f\dag}(s_1) = 16/11 \ne 8/5 = p / (1 - \gamma_A)$.
- **Amended theorems**: `jeanMarie_regime1_leaderBestResponseValue`, `jeanMarie_regime2_leaderBestResponseValue`, and `jeanMarie_regime1_eq_table1_iff` (`Papers/arxiv_2405_06689/NoSSEExample.lean`).

### 2. Sufficient Condition for PO Policies (`\label{thrm:lemma_impliesPO}`, lines 795–806; Appendix E, line 1381): Non-Closed Reachable Set $\mathcal{V}$

- **Location**: Section 6.2, Theorem (`\label{thrm:lemma_impliesPO}`, lines 795–806), Appendix E (`\label{apdx:lemma_impliesPO}`, line 1381), and Algorithm 3 (`\label{algo:proposed_2}`, line `\label{algo:l9}`, lines 1638–1642).
- **Source claim**: If for every $f \in \mathcal{W}_A$ either (i) $Q_A^{f'\dag}(\cdot, f) \eqs V_A^{f'\dag}$ or (ii) $\exists s \in \mathcal{S},\, Q_A^{f'\dag}(s, f) < V_A^{f'\dag}(s) - \frac{\gamma_A}{1 - \gamma_A} \delta(f, f')$, then $f'$ is a Pareto-optimal (PO) policy, i.e., $V_A^{f'\dag} \in \mathcal{PV}$ (undominated in $\mathrm{cl}\,\mathcal{V}$).
- **Note**: Appendix E correctly deduces from (i) or (ii) that no reachable value $V_A^{f\dag} \in \mathcal{V}$ strictly dominates $V_A^{f'\dag}$. However, Definition defines $\mathcal{PV}$ as the undominated points of the closure $\mathrm{cl}\,\mathcal{V}$. Because the follower's tie-broken best response $R_B^*(f)$ can jump discontinuously as $f$ varies continuously in $\mathcal{W}_A$, the reachable set $\mathcal{V}$ of a finite general-sum stochastic Stackelberg game need not be closed, and a limit point in $\mathrm{cl}\,\mathcal{V} \setminus \mathcal{V}$ can strictly dominate a policy that is undominated within $\mathcal{V}$. The same caveat applies where Algorithm 3 invokes `\label{thrm:lemma_impliesPO}` as a termination certificate.
- **Counterexample**: `Papers.arxiv_2405_06689.errata_lemma_impliesPO_counterexample` (`Papers/arxiv_2405_06689/Errata.lean`) constructs `errataGame` (a two-state, two-action general-sum SSG with $\gamma_A = 0$, $\gamma_B = 1/2$, and deterministic `Finset.min'` tie-breaking) whose reachable set is $\mathcal{V} = \{(1, 0)\} \cup \{(p, 1) \mid 0 \le p < 1\}$, so $(1, 1) \in \mathrm{cl}\,\mathcal{V} \setminus \mathcal{V}$. The policy $f' = \text{det}(a_1)$ achieves $(1, 0)$ and satisfies (i) or (ii) for every $f \in \mathcal{W}_A$, yet $(1, 1) \succ (1, 0)$, so $f'$ is not a PO policy.
- **Amended theorems**:
  - Unconditional reachable-front sufficiency: `lemma_impliesPO_reachable` (`Papers/arxiv_2405_06689/PolicyImprovement.lean`).
  - Full PO sufficiency under closedness `IsClosed (reachableValues G)`: `lemma_impliesPO_of_isClosed` and `lemma_impliesPO_myopic_iff` (`Papers/arxiv_2405_06689/PolicyImprovement.lean`), with closed-reachability non-vacuity witness `nonvacuous_lemma_impliesPO_of_isClosed` (`Papers/arxiv_2405_06689/Errata.lean`) and Algorithm 3 certificate `runAlgo3_spec` (`Papers/arxiv_2405_06689/AlgorithmVariants.lean`).

### 3. Convergence Theorem Part (d) (`\label{thrm:thrm_algo}`, line 867; Appendix F, lines 1530–1536): Supremum Over $\mathcal{V}_\succcurlyeq(v_t)$ vs. $\{v \in \mathrm{cl}\,\mathcal{V} \mid v \succcurlyeq v_t\}$

- **Location**: Section 6.3, Theorem part (d) (line 867), and Appendix F (`\label{apdx:thrm_algo}`, lines 1528–1539).
- **Source claim**: When $\gamma_A = 0$, the limit $v_\infty = \lim_{t \to \infty} v_t$ of policy iteration satisfies $v_\infty \in \mathcal{PV}$.
- **Note**: In Appendix F lines 1528–1536, the proof defines $\mathcal{V}_\succcurlyeq(v_t) := \{v \in \mathcal{V} \mid v \succcurlyeq v_t\}$ and $\mathrm{cl}\mathcal{V}_\succcurlyeq(v_t) := \{v \in \mathrm{cl}\,\mathcal{V} \mid v \succcurlyeq v_t\}$, and asserts $\sup_{v \in \mathcal{V}_\succcurlyeq(v_t)} \mathcal{L}[v] = \max_{v \in \mathrm{cl}\mathcal{V}_\succcurlyeq(v_t)} \mathcal{L}[v]$. In general, $\mathrm{cl}(\mathcal{V}_\succcurlyeq(v_t))$ can be strictly smaller than $\{v \in \mathrm{cl}\,\mathcal{V} \mid v \succcurlyeq v_t\}$ when $\mathcal{V}$ is not closed, because a sequence in $\mathcal{V}$ converging to $v^* \in \mathrm{cl}\,\mathcal{V}$ with $v^* \succ v_t$ may approach $v^*$ from strictly below $v_t$ in some coordinate and therefore never enter $\mathcal{V}_\succcurlyeq(v_t)$.
- **Counterexample**: On `errataGame` with $\gamma_A = 0$, equal-weight scalarization $\mathcal{L}[v] = \frac{1}{2}(v(0) + v(1))$, and initial policy $f_0 = \text{det}(a_1)$ (value $v_0 = (1, 0)$), we have $\mathcal{V}_\succcurlyeq(v_0) = \{(1, 0)\}$, so $\sup_{v \in \mathcal{V}_\succcurlyeq(v_0)} \mathcal{L}[v] = 1/2 < 1 = \max_{v \in \mathrm{cl}\,\mathcal{V},\, v \succcurlyeq v_0} \mathcal{L}[v]$ (`errata_appendixF_sup_strict_lt`). The constant sequence $f_t = f_0$ satisfies both exact optimality `\label{eq:update}` and $\epsilon$-optimality `\label{eq:Wcond}` for all $\epsilon \in [0, 1)$, converges to $v_\infty = (1, 0)$, and yet $v_\infty \notin \mathcal{PV}$ (`errata_algo_myopic_counterexample`, `Papers/arxiv_2405_06689/Errata.lean`).
- **Amended theorems**:
  - Unconditional reachable-front optimality at $\gamma_A = 0$: `algo_myopic_reachable` (`Papers/arxiv_2405_06689/PolicyIteration.lean`).
  - Full Pareto-front optimality $v_\infty \in \mathcal{PV}$ under `IsClosed (reachableValues G)`: `algo_myopic_of_isClosed` and `policyIteration_convergence` (`Papers/arxiv_2405_06689/PolicyIteration.lean`), with non-vacuity witness `nonvacuous_algo_myopic_of_isClosed` (`Papers/arxiv_2405_06689/Errata.lean`).

## Source & Attribution

- **Title**: *Policy Iteration for Two-Player General-Sum Stochastic Stackelberg Games*
- **Author(s)**: Mikoto Kudo, Youhei Akimoto
- **Copyright**: Copyright © 2026 Mikoto Kudo, Youhei Akimoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.06689 (`arXiv:2405.06689v2`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
