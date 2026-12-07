# Formalization of `arXiv:2408.04385v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern compiled claims in `MAIN.tex` (`arXiv:2408.04385v2`, strictly preceding `\end{document}`). In each case, a formal counterexample and adjusted formulation are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2408_04385`.

### 1. Greedy Equation (11) Reference-Policy Search Can Loop (`MAIN.tex:551`)

- **Compiled source statement** (`MAIN.tex`, Section 5, line 551):
  > "Assuming that $x \in \mathcal{V}(s_0)$ and because of the hyperplane separation theorem, choosing directions like this ensures that the algorithm doesn't loop with $v_{l+1} = v_l$ for some $l$."
- **Note**: The backwards-induction policy $\pi_k$ in Equation (11) (`MAIN.tex:545–548`) maximizes the *local* state-action cosine score $\langle y_k, z(s, a) \rangle / \|z(s, a)\|_2$ at each state independently, rather than the *global* cosine score $\langle y_k, V^\pi(s_0) - x \rangle / \|V^\pi(s_0) - x\|_2$ over all policies. Even when $x \in \mathrm{int}\,\mathcal{V}(s_0)$, local backwards-induction choices can repeatedly select a policy whose initial value $v_k = V^{\pi_k}(s_0)$ does not vary with $k$, yielding $v_{l+1} = v_l$ for every $l$.
- **Formal counterexample** (`Papers/arxiv_2408_04385/ReferencePolicies.lean`):
  `Papers.arxiv_2408_04385.exists_greedyDirectional_loop_twoStep2D` constructs a deterministic two-step 2D environment (`twoStepLoopEnv`, `twoStepLoopEval`) with $x = (10, 0) \in \mathrm{int}\,\mathcal{V}(s_0)$ and unit initial direction $y_1 = (1, 0)$ for which every pure Markov policy satisfying Equation (11) gives $v_k = (-10, 0) \neq x$ and $y_k = (1, 0)$ for all $k \in \mathbb{N}$.
- **Adjusted formulation** (`Papers/arxiv_2408_04385/ReferencePolicies.lean`):
  When exact global cosine maximization over $S \subseteq \mathbb{R}^d$ with $x \in \mathrm{int}\,\mathrm{conv}(S)$ (`IsGlobalCosineMax`, `IsStrictGlobalCosineMax`) replaces local backwards induction, immediate repetition is impossible at steps 2 and 3 (`globalCosine_step2_ne`, `globalCosine_step3_ne`), strict global maximizers never repeat consecutively (`globalCosine_succ_ne_of_strict`), and eventual stabilization $\forall m \ge l,\, v_m = v_l$ is impossible even without tie-breaking uniqueness (`not_forall_ge_globalCosine_eq`). Non-consecutive revisits such as $v_4 = v_1$ can still occur in $\mathbb{R}^3$ (`exists_globalCosine_revisit_step4_eq_step1_in_fin3`).

### 2. State-Sequence vs. Action-State Trajectory Entropy in Equations (14)–(16) (`MAIN.tex:876–881`)

- **Compiled source statement** (`MAIN.tex`, Section 6.2, lines 874–882):
  Equation (14) (`MAIN.tex:876`) defines $H^\pi(s_t) := \mathbb{E}_{s_{>t} \mid s_t, \pi}(-\log \Pr(s_{>t} \mid s_t, \pi))$ as the Shannon entropy of the future state trajectory $S_{>t} = (S_{t+1}, S_{t+2}, \dots)$, while Equations (15)–(16) (`MAIN.tex:880–881`) give the Bellman recursion
  $H^\pi(s) = \mathbf{1}_{s \notin \mathcal{S}_\top}\,\mathbb{E}_{a \sim \pi(s)}(-\log \pi(s)(a) + H^\pi(s, a))$ and
  $H^\pi(s, a) = \mathbb{E}_{s' \sim s, a}(-\log \mathcal{T}(s, a)(s') + H^\pi(s'))$.
- **Note**: Equations (15)–(16) compute the Shannon entropy of the joint *action-state* trajectory $(A_t, S_{t+1}, A_{t+1}, \dots)$ (`fullTrajEntropy`), which can strictly exceed the state-sequence Shannon entropy (`stateTrajEntropy`) whenever distinct actions lead to the same state sequence with positive probability.
- **Formal counterexample** (`Papers/arxiv_2408_04385/Criteria.lean`):
  `Papers.arxiv_2408_04385.exists_stateTrajEntropy_ne_fullTrajEntropy` exhibits a one-step two-action environment (`twoActionOneStepEnv`) and uniform Markovian policy $\pi$ satisfying `stateTrajEntropy π 0 = 0` whereas `fullTrajEntropy π 0 = Real.log 2`.
- **Adjusted formulation and equality criterion** (`Papers/arxiv_2408_04385/Criteria.lean`):
  Equations (15)–(18) hold for `fullTrajEntropy` (`fullTrajEntropy_eq_bellman`, `fullTrajEntropy_eq_expect_neg_log_add`, `actionTrajEntropy_eq_expect_neg_log_add`, `fullTrajEntropy_maxDisorderingPolicy`, `fullTrajEntropy_le_maxDisorderingPolicy`). In general, `stateTrajEntropy π s ≤ fullTrajEntropy π s` (`stateTrajEntropy_le_fullTrajEntropy`), with equality if and only if the state-sequence projection is injective on the positive-probability trajectory support (`stateTrajEntropy_eq_fullTrajEntropy_iff_injOn`), which holds whenever distinct actions have disjoint transition supports (`stateTrajEntropy_eq_fullTrajEntropy_of_disjoint_support`).

### 3. Unprimed State Argument in Equation (19) (`MAIN.tex:895`)

- **Compiled source statement** (`MAIN.tex`, Section 6.2, line 895):
  Equation (19) writes
  $\mathrm{KLdiv}(s, \hat{p}_a, a, \mathcal{E}_a) = \log(\hat{p}_a / \pi^0(s)(a)) + \mathbb{E}_{s' \sim s, a}\mathrm{KLdiv}(s, g(s, a, \mathcal{E}_a, s'))$,
  with an unprimed first argument $s$ in the recursive call on the right-hand side.
- **Note**: Evaluating the continuation term at the current state $s$ instead of the successor state $s'$ makes the equation self-referential at $s$, so no real-valued function $K$ satisfies the recursion whenever the single-step KL term is positive (for example, under a state-independent memoryless policy).
- **Formal counterexample** (`Papers/arxiv_2408_04385/Criteria.lean`):
  `Papers.arxiv_2408_04385.not_exists_unprimed_klDiv_fixedPoint` shows that on `twoActionOneStepEnv` with $\pi(0) = \delta_0$ and uniform default policy $\pi^0(0)$, no function `K : Fin 2 → Unit → ℝ` satisfies the unprimed Equation (19)–(20) fixed-point relation.
- **Adjusted formulation** (`Papers/arxiv_2408_04385/Criteria.lean`):
  Evaluating the continuation term at successor state `s'.1` defines `stateKLDiv` and `actionKLDivEst` uniquely by well-founded backwards induction (`stateKLDiv_eq_pmfExpect`, `stateKLDiv_eq_notMem`), which are nonnegative under action-support inclusion (`stateKLDiv_nonneg`) and agree identically with `InformationTheory.discreteKLDiv` between the induced finite-horizon trajectory distributions (`stateKLDiv_eq_discreteKLDiv`).

### 4. Same-Side Zero-Mass Claim for $d = 1$ Optimal Mixtures (`MAIN.tex:908`)

- **Compiled source statement** (`MAIN.tex`, Section 7.1, line 908):
  > "To maximize $p_{a_0}$, the linear program for $p$ will assign zero probability to that 'directional' action $a_1$ or $a_2$ whose $\mathcal{E}_a$ lies in the same direction from $\mathcal{E}$ as $\mathcal{E}_{a_0}$ does."
- **Note**: In $d = 1$ with $\mathcal{E} = [x - w, x + w]$ and $\mathcal{E}_{a_i} = [x + \Delta_i - R_i, x + \Delta_i + R_i]$ ($0 \le R_i \le w$, $\Delta_0 \ge 0$, $\Delta_1 \ge 0$, $\Delta_2 \le 0$), when the same-side interval is narrower than the counteracting interval ($R_1 < R_2$) and the counteracting bound is also active, placing positive mass on $a_1$ can permit a strictly larger $p_0$ than any mixture with $p_1 = 0$.
- **Formal counterexample** (`Papers/arxiv_2408_04385/SpecialCasesAndInvariance.lean`):
  `Papers.arxiv_2408_04385.exists_d1_same_side_positive_opt` constructs the explicit instance $x = 0, w = 1$, $\Delta = (6/5, 1/10, -1/2)$, $R = (1, 0, 1)$, proving that every feasible mixture with $p_1 = 0$ has $p_0 \le 5/17$, whereas $p^* = (3/7, 4/7, 0)$ is feasible with $p^*_1 = 4/7 > 0$ and $p^*_0 = 3/7 > 5/17$.
- **Adjusted formulations** (`Papers/arxiv_2408_04385/SpecialCasesAndInvariance.lean`):
  - `Papers.arxiv_2408_04385.exists_optimal_d1_mixture_p1_zero`: whenever $R_2 \le R_1$, there exists a $p_0$-optimal feasible mixture assigning zero probability to $a_1$.
  - `Papers.arxiv_2408_04385.p1_eq_zero_of_optimal_d1_mixture`: whenever $R_2 - R_1 < \Delta_1 - \Delta_2$, every $p_0$-optimal feasible mixture satisfies $p_1 = 0$.

## Source & Attribution

- **Title**: *Non-maximizing policies that fulfill multi-criterion aspirations in expectation*
- **Author(s)**: Simon Dima, Simon Fischer, Jobst Heitzig, Joss Oliver
- **Copyright**: Copyright © 2024 Simon Dima, Simon Fischer, Jobst Heitzig, Joss Oliver (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04385 (`arXiv:2408.04385v2`); DOI: https://doi.org/10.1007/978-3-031-73903-3_8; In: Freeman, R., Mattei, N. (eds) Algorithmic Decision Theory. ADT 2024. Lecture Notes in Computer Science, vol 15248. Springer, Cham (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source scope**: Formalizes all compiled mathematical definitions, constructions, lemmas, propositions, algorithms, complexity matrix/asymptotic reductions, footnotes, and special-case/invariance theorems in `MAIN.tex` (`arXiv:2408.04385v2`, strictly preceding `\end{document}`, excluding `%`-commented draft material, uncompiled `supplement.tex`, and purely qualitative commentary in Sections 1 and 7.2). Four compiled statement discrepancies in `MAIN.tex` (`551`, `876–881`, `895`, `908`) have standard-Lean-axiom counterexamples proved and are given adjusted formulations in `## Formalization Notes`.
- **Modeling notes**:
  - `IsNondegenerateRefTuple` scopes `markovActionVal` affine independence to state-action pairs admitting at least one positive-probability non-terminal successor, since pairs transitioning solely to terminal states have singleton `refActionSimplex` (independent of reference policy).
  - Propositions 1 and 2 (`Papers/arxiv_2408_04385/Complexity.lean`) verify the exact H/V polytope matrix dimensions for every linear system and inequality-form LP reduction together with `Asymptotics.IsBigO` bounds for the Vaidya LP-complexity formula `(m + n)^{3/2} n L`, rather than constructing a concrete bit-complexity Turing-machine LP solver. Including $r \le 1$ in `stateShrinkMatrix` gives $(d + 1) k_v + 1$ rows (for $r_{s'} \in [0, 1]$ at `MAIN.tex:384`); in `prop2TotalCost`, computing $x = C(\mathcal{E})$ uses `chebyshevMatrix` of size $(k_c + 1) \times (d + 1)$ (correcting the minor `MAIN.tex:526` typo $f(k_v, d)$ relative to Proposition 1 at `MAIN.tex:397`), and `ShrinkAspiration` is counted across all $d + 2$ directions $i = 0, \dots, d + 1$ of Algorithm 2 (neither affects `prop1_complexity_isBigO` or `prop2_complexity_isBigO`).

## Module Architecture (`Papers.arxiv_2408_04385`)

- `Papers/arxiv_2408_04385/Defs.lean` — Discrete `PMF` expectations, finite acyclic `Environment`, step bounds `maxStepsToTerm` ($\ell(s)$) and `minStepsFromInit` ($\rho(s)$), `MemoryPolicy`, `MarkovPolicy`, `PureMarkovPolicy`, and `EvalFn` (§2).
- `Papers/arxiv_2408_04385/Bellman.lean` — Finite valid trajectories (`TrajectoryFrom`), cumulative total $\tau(h)$, `trajPMF`, Bellman equations and uniqueness for `stateVal`/`actionVal` (Eqs. 1–3), `FulfillsAspiration`, `pmfSetExpect`, and reference simplices $\mathcal{V}^\mathcal{R}, \mathcal{Q}^\mathcal{R}$ with Eqs. (6)–(7) (§§2–3).
- `Papers/arxiv_2408_04385/Feasibility.lean` — Feasibility sets $\mathcal{V}(s), \mathcal{Q}(s, a)$, recursive Eqs. (4)–(5), Algorithm 1 (`AspirationPropagationScheme`) soundness and existence, Feinberg–Sonin occupancy-measure reduction (`stateActionOccupancy`), directional pure maximizers, Lemma 1 ($\mathcal{V}(s) = \mathrm{conv}\{V^\pi(s) \mid \pi \in \Pi^p\}$), polytopality, and Carathéodory reference-policy existence (§3).
- `Papers/arxiv_2408_04385/Propagation.lean` — Extreme-point center $C(\mathcal{E})$, `IsNondegenerateRefTuple`, affine tracing maps $\rho_{s,a,s'}$, and action-to-state shifting/shrinking propagation (`stateShrinkFactor`, `shrinkStateAspiration`, Eqs. 8–9) (§4.1).
- `Papers/arxiv_2408_04385/ActionSelection.lean` — Algorithm 2 (`directionalActionSet`, `actionShiftTarget`, `actionShiftDir`, `actionShrinkFactor`, `actionShiftDist`, `shrinkActionAspiration`), Lemma 2 (`exists_candidate_mixture_pmf`, Eq. 10), and existence of a $p_0$-optimal candidate mixture (§4.2).
- `Papers/arxiv_2408_04385/ShrinkingPolicy.lean` — Finite-memory `shrinkingPolicy`, end-to-end fulfillment theorem `fulfillsAspiration_shrinkingPolicy`, concrete non-degenerate 2-step $d=2$ joint witness `joint_shrinkingPolicy_witness_twoStep2D`, and strict tracing-image witness (§4).
- `Papers/arxiv_2408_04385/Complexity.lean` — Dual `HVPolytope`, `simplexToHVPolytope`, `HVPolytope.homothetyTranslate`, exact matrix/LP reductions for Propositions 1–2 (`tracingMatrix`, `chebyshevMatrix`, `stateShrinkMatrix`, `dirActionMatrix`, `actionShrinkDistLPMatrix`, `actionShiftLPMatrix`, `candidateMixtureMatrix`), and Vaidya `Asymptotics.IsBigO` bounds (§4, Props. 1–2).
- `Papers/arxiv_2408_04385/ReferencePolicies.lean` — Greedy backwards-induction directional policy (Eq. 11, `greedyDirectionalPolicy`), cone sufficiency criterion, Note #1 loop counterexample `exists_greedyDirectional_loop_twoStep2D` and global-cosine analysis, and Footnote 3 Wendel sums (`hasSum_wendelF`, `hasSum_wendel_expected`) (§5).
- `Papers/arxiv_2408_04385/Criteria.lean` — Myopic Hausdorff distance, second moment and total variance (Eqs. 12–13), `softminActionPMF`, disordering potential (`stateTrajEntropy` vs. `fullTrajEntropy`, `maxDisorderingPolicy`, Eqs. 14–18), and default-policy KL divergence (`not_exists_unprimed_klDiv_fixedPoint`, `stateKLDiv`, Eqs. 19–20) (§6).
- `Papers/arxiv_2408_04385/SpecialCasesAndInvariance.lean` — Single-metric ($d=1$) intervals, counteracting mixtures with Note #4 disproof (`exists_d1_same_side_positive_opt`) and adjusted formulations, satisficing strict shrinking and 1D exact tracing, event-probability indicator boxes, affine/linear equivariance, orthogonal invariance, and $\mathrm{diag}(2, 1)$ counterexamples (§§7.1, 7.3).
