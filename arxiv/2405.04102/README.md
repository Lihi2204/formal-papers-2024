# Analysis of Markovian Arrivals and Service with Applications to Intermittent Overload (`arXiv:2405.04102v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Analysis of Markovian Arrivals and Service with Applications to Intermittent Overload* by Isaac Grosof, Yige Hong, and Mor Harchol-Balter (`arXiv:2405.04102v4`, 2024-05-07), isolated inside `namespace Papers.arxiv_2405_04102` across the six modules under `Papers/arxiv_2405_04102/`.

## Formalization Notes

**Source**: Isaac Grosof, Yige Hong, Mor Harchol-Balter,
*Analysis of Markovian Arrivals and Service with Applications to Intermittent Overload*,
`arXiv:2405.04102v4` (2024-05-07), https://arxiv.org/abs/2405.04102.

All headline results of `arXiv:2405.04102v4` — `Theorem 3.1`, `Corollary 3.1`, `Theorem 5.1`,
`Corollary 5.1`, `Corollary 5.2`, `Theorem 7.1`, `Corollary 7.1`, and `Lemma C.2` — hold as
stated. One intermediate auxiliary lemma in Appendix C (`Lemma C.1`, restating Hajek 1982,
Theorem 2.3) omits the downward jump bound in its displayed jump hypothesis; this does not affect
`Lemma C.2` or any downstream result because the MAMS queue has unit-bounded jumps in both
directions.

---

### 1. Lemma C.1 (`appendix_lemmas.tex:243-254`, `arXiv:2405.04102v4`)

#### Statement in `arXiv:2405.04102v4`
Consider a Markov chain with uniformly bounded total transition rates and a Lyapunov function
$V(q, i_A, i_C) \ge 0$ for which there exist $b, \gamma > 0$ such that
$G \circ V(q, i_A, i_C) \le -\gamma$ whenever $V(q, i_A, i_C) \ge b$, and there exists $d > 0$
such that for any initial state $(q, i_A, i_C)$ and any state $(q', j_A, j_C)$ reachable in one
transition (`appendix_lemmas.tex:251`),
\[
  V(q', j_A, j_C) - V(q, i_A, i_C) \le d.
\]
Then there exists $\theta > 0$ such that $\mathbb{E}[e^{\theta V(Q, Y_A, Y_C)}] < \infty$.

#### Observation
The bounded-jump display (`appendix_lemmas.tex:251`) bounds only positive upward increments
$V(q', j_A, j_C) - V(q, i_A, i_C) \le d$ and omits control of downward jumps
$V(q, i_A, i_C) - V(q', j_A, j_C)$ (compare B. Hajek, *Adv. in Appl. Probab.* 14 (1982),
502–525, Theorem 2.3 / Condition C1, which requires two-sided bounded jumps
$|V(q', j_A, j_C) - V(q, i_A, i_C)| \le d$ or exponential downward tail majorization). Without
downward jump control, large downward resets from high states can create uniform negative drift
$-\gamma < 0$ while stationary mass decays only polynomially, causing
$\mathbb{E}[e^{\theta V(Q, Y_A, Y_C)}] = \infty$ for every $\theta > 0$ (and even
$\mathbb{E}[V(Q, Y_A, Y_C)] = \infty$).

#### Counterexample on Genuine Carriers (`Papers/arxiv_2405_04102/MamsIrreducibility.lean`)
On the MAMS state space $\mathbb{N} \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ with
$V(q, i_A, i_C) = q$, define the irreducible pure-jump kernel
`Papers.arxiv_2405_04102.resetModulatedKernel` whose queue coordinate evolves via
`ProbabilityTheory.resetBirthRate` ($0 \to 1$ at rate $1$; for $q \ge 1$, $q \to q + 1$ at rate $1$
and $q \to 0$ at rate $2 / (q + 1)$) while the two phase coordinates flip independently at
rate $1$, with unique stationary probability distribution
`Papers.arxiv_2405_04102.resetModulatedDist` given by
\[
  \pi(q, i_A, i_C) = \frac{1}{2(q + 2)(q + 3)}.
\]
As verified in `Papers.arxiv_2405_04102.not_lyapunov_moment_bound_of_oneSidedJump`:
1. `resetModulatedKernel` is an irreducible bounded jump kernel with uniform exit-rate bound
   $\Lambda = 4$ (`IsBoundedJumpKernel resetModulatedKernel 4`) and stationary distribution
   `resetModulatedDist` (`IsCountableJumpStationary resetModulatedKernel resetModulatedDist`);
2. $V(q, i_A, i_C) = q \ge 0$ satisfies uniform negative drift
   $(G \circ V)(q, i_A, i_C) \le -1 / 2$ for all $V(q, i_A, i_C) \ge 3$ ($b = 3$, $\gamma = 1 / 2$)
   and the one-sided upward jump bound $V(s') - V(s) \le 1$ ($d = 1$) on every positive-rate
   transition;
3. Yet $\sum_s \pi(s) e^{\theta V(s)}$ diverges for every $\theta > 0$ (and $\sum_s \pi(s) V(s)$
   already diverges by `ProbabilityTheory.not_summable_resetBirthDist_mul_id`).

#### Amended Statement and Impact on Downstream Results
Replacing the one-sided bound $V(q', j_A, j_C) - V(q, i_A, i_C) \le d$ in Lemma C.1 by the
two-sided bounded-jump condition $|V(q', j_A, j_C) - V(q, i_A, i_C)| \le d$ restores the
exponential moment conclusion $\exists \theta > 0,\ \mathbb{E}[e^{\theta V(Q, Y_A, Y_C)}] < \infty$
(`Papers.arxiv_2405_04102.lyapunov_moment_bound` and
`Papers.arxiv_2405_04102.MamsQueue.lyapunov_moment_bound`, backed by
`ProbabilityTheory.exists_pos_summable_mul_exp_of_lyapunov` in
`PaperLib.Probability.MarkovProcess.CountableDrift`). In the MAMS queue itself, every
transition changes the queue length by at most $1$ in either direction
(`MamsQueue.abs_queue_sub_le_one_of_jumpKernel_pos`), so $V(q, i_A, i_C) = (q + \Delta_A(i_A) - \Delta_C(i_C))^+$
satisfies $|V(s') - V(s)| \le 1 + 4\Delta_{\max}$ (`MamsQueue.abs_lyapunovFunc_sub_le`), and
`Lemma C.2` as well as all main theorems and corollaries hold without modification.

## Source & Attribution

- **Title**: *Analysis of Markovian Arrivals and Service with Applications to Intermittent Overload*
- **Author(s)**: Isaac Grosof, Yige Hong, Mor Harchol-Balter
- **Copyright**: Copyright © 2024 Isaac Grosof, Yige Hong, Mor Harchol-Balter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04102 (`arXiv:2405.04102v4`); arXiv cs.PF (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

Every mathematical definition, construction, lemma, proposition, theorem, and corollary in the compiled source (`main.tex` and `appendix_lemmas.tex`, `arXiv:2405.04102v4`) is formalized:

- **Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  All declarations across all six paper modules (`Defs.lean`, `DriftAlgebra.lean`, `MamsIrreducibility.lean`, `MamsResults.lean`, `TwoLevelDefs.lean`, and `TwoLevelResults.lean`) and both supporting `PaperLib` modules are proved in full under standard Lean axioms, with zero additional axioms or external conjecture hypotheses. In particular, the cited continuous-time MDP Poisson equation (Puterman 1994, Section 8.2.1), stationary drift identity (Glynn–Zeevi 2008, Proposition 3), exponential Lyapunov moment bound (Hajek 1982, Theorem 2.3), Foster–Lyapunov positive recurrence (Meyn–Tweedie 1993), and Yechiali–Naor (1971) / Gupta et al. (2006) generating-function root characterization are proved from first principles under standard Lean axioms.
- **Source statement notes (`## Formalization Notes`)**:
  In Appendix C (`Lemma C.1`, `appendix_lemmas.tex:243-254`), the bounded-jump display states the one-sided upward jump bound $V(q', j_A, j_C) - V(q, i_A, i_C) \le d$ rather than the two-sided bounded-jump condition $|V(q', j_A, j_C) - V(q, i_A, i_C)| \le d$ required by Hajek (1982, Condition C1). `MamsIrreducibility.lean` formalizes both the repaired two-sided theorem (`lyapunov_moment_bound`, `MamsQueue.lyapunov_moment_bound`) and an explicit compiling counterexample on $\mathbb{N} \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ (`not_lyapunov_moment_bound_of_oneSidedJump`). All headline results of the paper hold unchanged. See `## Formalization Notes`.
- **Empirical simulation plots (`Section 8`, `main.tex:1505-1567`)**:
  Section 8 presents Monte Carlo discrete-event simulation figures (`10^8`–`10^9` simulated arrivals) comparing simulated mean queue lengths against the analytical bounds. The mathematical systems, parameter families, and certified analytical bounds from Section 8 (`intermittentOverloadTwoLevel`, `TwoLevelQueue.scaleLoad`, `cyclic3Queue`, and their exact/interval bounds) are formalized; empirical simulation runs themselves are outside the mathematical theorem scope.

---

## Reusable `PaperLib` Foundations

Two general, paper-independent `PaperLib` leaf modules support the formalization under standard Lean axioms:

- `PaperLib.Probability.MarkovProcess.DeviationMatrix`: uniformized primitivity and unichain properties for `Matrix.IsIrreducibleGenerator`, stationary distribution (`ctmcStationary`, bridged to `Q.stationaryWeight`), ergodic projection (`ctmcStationaryMatrix`), deviation matrix / group inverse (`ctmcDeviationMatrix`), continuous-time Poisson equation (`mulVec_ctmcDeviationMatrix_mulVec`, `eq_ctmcDeviationMatrix_mulVec_of_poisson`), finite-horizon and asymptotic cumulative reward bias integrals (`tendsto_integral_exp_smul_mulVec_sub_mul`), and closed forms for `Matrix.twoStateGenerator`.
- `PaperLib.Probability.MarkovProcess.CountableDrift`: countable-state bounded-rate pure-jump Markov kernels (`ProbabilityTheory.IsBoundedJumpKernel`, `ProbabilityTheory.countableJumpGen`, `ProbabilityTheory.IsCountableJumpStationary`), Glynn–Zeevi stationary zero-drift identity (`ProbabilityTheory.tsum_mul_countableJumpGen_eq_zero`), Hajek exponential stationary moment bound (`ProbabilityTheory.exists_pos_summable_mul_exp_of_lyapunov`) and polynomial integrability (`ProbabilityTheory.summable_mul_abs_of_poly_bound_lyapunov`), sharpness counterexample (`ProbabilityTheory.resetBirthRate`, `ProbabilityTheory.not_summable_resetBirthDist_mul_exp`), and Foster–Lyapunov stationary existence and irreducible uniqueness (`ProbabilityTheory.existsUnique_isCountableJumpStationary_of_lyapunov_of_irreducible`).

---

## Section-by-Section Module Map (`namespace Papers.arxiv_2405_04102`)

| Paper Section | Module | Key Formalized Results |
|:--- |:--- |:--- |
| **Section 3.1–3.5**: Two-Level Model, Relative Arrivals & Drift (`main.tex:337-584`) | `TwoLevelDefs.lean` | `TwoLevelQueue`, average arrival rate (Eq. (1), `TwoLevelQueue.avgArrivalRate`, `avgArrivalRate_eq_holding_ratio`), MAMS embedding (`toMamsQueue`), phase laws (Eqs. (2)–(3), `phaseDist`, `arrivalWeightedDist`), relative arrivals (Definition 3.1, `relArrival`, `tendsto_expectedArrivals_sub`), Poisson equations & closed forms (Eqs. (5)–(6), `relArrival_eq_poisson`, `relArrival_high`, `relArrival_low`, `expectedRelArrivalAtArrival_eq`), test function (Definition 3.2, `testFunc`), generator lemmas (Lemma 3.2 `gen_eq`, Lemma 3.3 `gen_testFunc`). |
| **Section 3.2, 3.6, 7, 8**: Two-Level Exact Mean Queue Length, Heavy Traffic & Bounds (`main.tex:162-178, 405-412, 586-666, 1277-1543`) | `TwoLevelResults.lean` | Stationary distribution (`TwoLevelQueue.stationary`, `eq_stationary`), two-level drift lemma (Lemma 3.1 `expected_gen_eq_zero`), empty-queue probability $P(Q = 0) = 1 - \rho$ (`probQueueZero_eq`), exact mean queue length (Theorem 3.1 `meanQueueLength_eq`, `meanQueueLength_eq_closed`), heavy-traffic limit (Corollary 3.1 `tendsto_one_sub_load_mul_meanQueueLength`, `tendsto_one_sub_load_mul_meanQueueLength_withServiceRate`, `tendsto_one_sub_load_mul_meanQueueLength_scaleLoad`), Yechiali–Naor / Gupta root $\chi \in (0, 1)$ (`exists_yechialiNaor_root`), empty-queue conditional bounds (Theorem 7.1 `probHighGivenQueueZero_le_fast`, `probHighGivenQueueZero_le_of_overload`, `two_level_bounds`), mean queue length bounds (Corollary 7.1 `meanQueueLength_bounds`, `meanQueueLength_bounds_of_overload`), and intermittent-overload benchmark (`intermittentOverloadTwoLevel`, `intermittentOverloadTwoLevel_tenth_bounds`). |
| **Section 4 & Appendix B**: MAMS Model, Relative Events & Poisson System (`main.tex:681-879`; `appendix_lemmas.tex:44-212`) | `Defs.lean` | Guarded unused service (`unusedService`, `postCompQueue`), `MarkovEventChain`, `MamsQueue`, generic generator formula (Lemma 4.2 `MamsQueue.gen_eq`), relative arrivals/completions (Definition 4.1 `relArrival`, `relCompletion`), zero stationary mean (Lemma 4.3 `expected_relArrival_eq_zero`, `expected_relCompletion_eq_zero`), Poisson system (Lemma B.1 `relArrival_poisson_eq`, `relCompletion_poisson_eq`), transition-drift identities (Corollary B.1 `effect_arrival_on_relArrival`, `effect_completion_on_relCompletion`, `gen_relArrival`, `gen_relCompletion`), quadratic test function (Definition 4.2 `MamsQueue.testFunc`), and drift components (`arrivalDriftTerm`, `completionDriftTerm`). |
| **Section 6.1 & Appendix C**: MAMS Drift Simplification & Lyapunov Bounds (`main.tex:954-1166`; `appendix_lemmas.tex:282-307`) | `DriftAlgebra.lean` | Drift decomposition (Lemma 6.1 `MamsQueue.gen_testFunc_eq_add`), arrival drift simplification (Lemma 6.2 `arrivalDriftTerm_eq`), completion drift simplification (Lemma 6.4 `completionDriftTerm_eq`, `gen_testFunc_eq`), quadratic Foster–Lyapunov coercivity (`testFunc_bddBelow`, `exists_gen_testFunc_drift_bound`), and piecewise-linear Hajek Lyapunov function (`lyapunovFunc`, `relMaxAbs`, `gen_lyapunovFunc_le`, `abs_lyapunovFunc_sub_le`, `queue_pow_le_mul_one_add_lyapunovFunc_pow`). |
| **Appendix C**: MAMS Kernel Irreducibility & Exponential Moments (`appendix_lemmas.tex:216-255`) | `MamsIrreducibility.lean` | Uniform transition-rate bound (`uniformRateBound`, `isBoundedJumpKernel_jumpKernel`), local finiteness (`finite_jumpKernel_out`, `finite_jumpKernel_in`), full 3D irreducibility on $\mathbb{N} \times A \times C$ (`jumpKernel_irreducible`), repaired two-sided Hajek exponential moment bound (Lemma C.1 `lyapunov_moment_bound`, `MamsQueue.lyapunov_moment_bound`), and one-sided jump counterexample (`resetModulatedKernel`, `not_lyapunov_moment_bound_of_oneSidedJump`). |
| **Section 5, 6.1–6.2, 8 & Appendix A, C**: MAMS Stationary Expectations & Main Theorems (`main.tex:788-794, 881-935, 1038-1087, 1169-1271, 1544-1567`; `appendix_lemmas.tex:1-42, 217-230, 282-307`) | `MamsResults.lean` | Stationary existence and uniqueness (`MamsQueue.existsUnique_stationary`, `MamsQueue.stationary`, `eq_stationary`), polynomial integrability (Lemma C.2 `summable_stationary_mul_poly`), stationary drift identity (Lemma 4.1 `expected_gen_eq_zero`), product phase marginal $(Y_A, Y_C) \sim \pi_A \otimes \pi_C$ (`phaseMarginal_eq`, `expected_phase_mul_eq`), unused service rate (Lemma A.1 `unused_service_rate_eq`, `unusedServiceExpect`), expected drift terms (Lemma 6.3 `expected_arrivalDriftTerm`, Lemma 6.5 `expected_completionDriftTerm`), exact MAMS mean queue length (Theorem 5.1 `meanQueueLength_eq`), all-load bounds (Corollary 5.1 `meanQueueLength_bounds`), heavy-traffic limit (Corollary 5.2 `tendsto_one_sub_load_mul_meanQueueLength`, `tendsto_one_sub_load_mul_meanQueueLength_scaleComp`), and $3 \times 3$ cyclic benchmark (Section 8 `cyclicChain`, `cyclic3Queue`, `cyclic3Queue_half_bounds`). |
