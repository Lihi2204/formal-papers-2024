# Exponentially Weighted Algorithm for Online Network Resource Allocation with Long-Term Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three mathematical discrepancies identified in `arXiv:2405.02373v1` during formalization, together with compiling Lean 4 counterexamples on single-server networks satisfying all standing assumptions of the paper and the corresponding amended theorems.

### 1. Asymptotic Constraint Violation Limit and Horizon Index (Section V-B, Theorem V.2, eqs. (15)–(16))

- **Source location**: Section V-B, Theorem V.2, eqs. (15)–(16).
- **Note**:
  1. In eq. (16), Theorem V.2 states that if $\eta = \frac{1}{\sqrt{T}}$ and $\lambda = o(T^{1/4})$, then
     $$\lim_{T \to \infty} \frac{1}{T} \sum_{t=1}^T \mathbb{E}_{P^t}[\digamma(t, a)] = 0.$$
     The condition $\lambda = o(T^{1/4})$ restricts only the upper growth rate of $\lambda(T)$ as $T \to \infty$ and does not require $\lambda(T) \to \infty$. When $\lambda(T)$ remains bounded (for instance, constant $\lambda(T) = 2$), the leading term $\frac{1}{\lambda} \min_{a \in \mathcal{G}_T} C(a)$ in eq. (15) does not converge to $0$ whenever all hindsight-feasible reservations incur positive reservation cost.
  2. In eq. (15), the feasible set in $\min_{a \in \mathcal{G}_t} C(a)$ is indexed by $t$ (colliding with the summation index on the left-hand side) rather than the time horizon $T$. Since $\mathcal{G}_1 \supseteq \mathcal{G}_T$, evaluating at $t < T$ can yield a strictly smaller minimum cost than over $\mathcal{G}_T$.
- **Compiling counterexample**: `Papers.arxiv_2405_02373.erratum_lim_const_counterexample` in [`WitnessesAndErrata.lean`](Papers/arxiv_2405_02373/WitnessesAndErrata.lean) constructs a single-server network (`counterexampleNetworkModel`, $N = 1$, $m_1 = 2$) with strictly positive cost functions ($f^R_1(1) = 1$, $f^R_1(2) = 2$, $f^V_1(x) = 1/2$ for $x \le 0$ and $3/2$ for $x > 0$, $f^T_1(x) = 1$), threshold $v = 1$, cost bound $\Theta = 2$, constant job requests $B^t = 2$, $\eta(T) = T^{-1/2}$, and $\lambda(T) = 2 = o(T^{1/4})$. All standing assumptions of Sections II and V hold ($\mathcal{G}_t = \{2\} \neq \emptyset$ for all $t \ge 1$), yet for every $T \ge 1$,
  $$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}_{P_t}[\digamma(t + 1, a)] = \frac{1}{4},$$
  so the time-averaged expected violation penalty converges to $1/4 \neq 0$.
- **Formalized statement**: Indexing the feasible set by the horizon $\mathcal{G}_T$ in `constraint_violation_bound` and adding the lower growth condition $\lambda(T) \to \infty$ alongside $\lambda(T) = o(T^{1/4})$ (or more generally $\lambda(T) = o(T^{1/2})$) in `constraint_violation_tendsto_zero` and `constraint_violation_tendsto_zero_of_sqrt_o` ([`ConstraintBounds.lean`](Papers/arxiv_2405_02373/ConstraintBounds.lean)) yields convergence to $0$ as $T \to \infty$.

### 2. Deterministic vs. Randomized Benchmark in the Intermediate Expected Regret Bound (Section V-A, eq. (11))

- **Source location**: Section V-A, proof of Theorem V.1, eq. (11) (see also eqs. (13)–(14)).
- **Note**: In the proof of Theorem V.1, the derivation states $C(A^*) = \mathbb{E}_{P^*}[C(a)]$, equating the minimum cost over deterministic feasible reservations $A^* \in \arg\min_{a \in \mathcal{G}_T} C(a)$ with the minimum expected cost over randomized feasible distributions $P^* \in \arg\min_{P \in \mathcal{E}_T} \mathbb{E}_P[C(a)]$, and concludes in eq. (11) that $\tilde{R}_T \le \kappa T + \frac{\log |\mathcal{A}|}{\eta}$. Because $\mathcal{E}_T$ permits convex mixtures of low-cost constraint-violating actions with higher-cost actions that have constraint slack, $\mathbb{E}_{P^*}[C(a)]$ can be strictly less than $\min_{a \in \mathcal{G}_T} C(a)$, causing $\tilde{R}_T$ measured against $P^*$ to grow linearly in $T$ while $\kappa T + \frac{\log |\mathcal{A}|}{\eta} = \mathcal{O}(\sqrt{T})$. (Note also that the intermediate Hoeffding steps in the proofs of Theorems V.1 and V.2 omit a factor of $\eta$ on $\kappa$ and omit division by $\eta$ on the corresponding term in the next step, leaving the final bounds unchanged.)
- **Compiling counterexample**: `Papers.arxiv_2405_02373.erratum_exp_regret_randomized_counterexample` in [`WitnessesAndErrata.lean`](Papers/arxiv_2405_02373/WitnessesAndErrata.lean) uses the same strictly positive single-server network `counterexampleNetworkModel` ($v = 1$, $\Theta = 2$, $B^t = 2$) and the uniform mixture $P^* = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2 \in \mathcal{E}_T$, showing that $\mathbb{E}_{P^*}[C] = \frac{3}{2} < 2 = \min_{a \in \mathcal{G}_T} C(a)$ for all $T \ge 1$, and that at $T = 10000$, $\eta = 1/100$, and $\lambda = 4$,
  $$\kappa T + \frac{\log |\mathcal{A}|}{\eta} < \tilde{R}_T.$$
- **Formalized statement**: The expected regret bound $\kappa T + \frac{\log |\mathcal{A}|}{\eta}$ holds against every deterministic hindsight-feasible action $a^* \in \mathcal{G}_T$ (`expectedStaticRegret_le`) and against the deterministic hindsight optimum $\min_{a \in \mathcal{G}_T} C(a)$ (`expectedRegret_optimalStatic_le` in [`RegretBounds.lean`](Papers/arxiv_2405_02373/RegretBounds.lean)). Since eq. (4) defines $R_T = \sum_{t=1}^T (C(A^t) - C(A^*))$ relative to the deterministic static benchmark $A^* \in \mathcal{G}_T$, the high-probability regret bound of Theorem V.1 (eq. (9), formalized as `regret_high_prob`) holds unconditionally under the paper's standing assumptions.

### 3. Time-Horizon Scaling in the Offline Hindsight Constraint (Section II, eq. (3))

- **Source location**: Section II, eq. (3).
- **Note**: Eq. (3) writes the hindsight prefix constraints as $\sum_{s=1}^t C_0(A, B^s) \le v$ for all $t \le T$, omitting the factor $t$ on the right-hand side ($\sum_{s=1}^t C_0(A, B^s) \le v t$, i.e., $A \in \mathcal{G}_T$, as used in Theorem V.1, eq. (9), and in the offline hindsight problem eq. (12)). Under strictly positive combined costs $C_0$, the unscaled constraint $\sum_{s=1}^t C_0(A, B^s) \le v$ can render eq. (3) infeasible for $T \ge 2$ even when $\mathcal{G}_t$ is nonempty for all $t \ge 1$.
- **Compiling counterexample**: `Papers.arxiv_2405_02373.erratum_hindsight_constraint_infeasible_counterexample` in [`WitnessesAndErrata.lean`](Papers/arxiv_2405_02373/WitnessesAndErrata.lean) exhibits a single-server network with unit cost functions ($f^R_1 = f^V_1 = f^T_1 = 1$) and threshold $v = 1$, where $\mathcal{G}_t$ is nonempty for every $t \ge 1$ while the unscaled hindsight feasible set `strictHindsightFeasibleSet` is empty at $T = 2$.
- **Formalized statement**: Defining the hindsight static benchmark over $\mathcal{G}_T$ (`hindsightFeasibleSet`) ensures nonemptiness under the standing feasibility assumption; moreover, when $C_0 \ge 0$, `strictHindsightFeasibleSet_subset_hindsightFeasibleSet` ([`NetworkModel.lean`](Papers/arxiv_2405_02373/NetworkModel.lean)) shows that any solution to eq. (3) belongs to $\mathcal{G}_T$, so the regret bound relative to $\min_{a \in \mathcal{G}_T} C(a)$ upper-bounds the regret relative to any feasible solution of eq. (3).

## Source & Attribution

- **Title**: *Exponentially Weighted Algorithm for Online Network Resource Allocation with Long-Term Constraints*
- **Author(s)**: Ahmed Sid-Ali, Ioannis Lambadaris, Yiqiang Q. Zhao, Gennady Shaikhet, Amirhossein Asgharnia
- **Copyright**: Copyright © 2024 Ahmed Sid-Ali, Ioannis Lambadaris, Yiqiang Q. Zhao, Gennady Shaikhet, Amirhossein Asgharnia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.02373 (`arXiv:2405.02373v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical model, randomized algorithm, performance guarantees, and analytical benchmark instantiation of `arXiv:2405.02373v1` in Lean 4 (`v4.36.0`), proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Covered**: All mathematical definitions, constructions, and theorems from Sections II–V of the preprint, together with the analytical three-node quadratic communication network benchmark from Section VI-B (Table I).
- **Not formalized**: The numerical simulation experiments and figures in Section VI (which compare simulated trajectories against a discrete fuzzy actor-critic reinforcement learning heuristic and MATLAB's genetic-algorithm solver) are empirical experiments rather than formal mathematical theorems and are omitted.
- **Statement discrepancies & repairs**: Three mathematical discrepancies in the compiled source statements/proofs (concerning the asymptotic growth condition $\lambda_T \to \infty$ in the constraint-violation limit, the distinction between deterministic and randomized static benchmarks in the intermediate expected regret bound, and the horizon scaling factor $t$ in the offline hindsight constraint) are documented with compiling single-server network counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Module | Paper Section | Key Formalized Declarations (`Papers.arxiv_2405_02373`) |
|:--- |:--- |:--- |
| [`NetworkModel.lean`](Papers/arxiv_2405_02373/NetworkModel.lean) | Section II (eqs. (1)–(4)) | `ServerReservation`, `NetworkReservation`, `NetworkCostModel`, `IsFeasibleTransfer`, `transferCost`, `violationCost`, `transferObjective`, `optimalTransferCost`, `exists_isMinOn_transferObjective`, `reservationCost`, `combinedCost`, `SatisfiesTimeAvgConstraint`, `hindsightFeasibleSet`, `strictHindsightFeasibleSet`, `optimalStaticCost`, `staticRegret` |
| [`Algorithm.lean`](Papers/arxiv_2405_02373/Algorithm.lean) | Sections III–IV (eqs. (5)–(8), Algorithm 1) | `simplexEquiv`, `expectedCost`, `expectedPairCost`, `randFeasibleSet`, `expectedRegret`, `cumViolationPenalty`, `penalizedLoss`, `expWeight`, `expWeight_succ`, `expAlgoDist`, `toReal_expAlgoDist_eq`, `kappaParam` |
| [`RegretBounds.lean`](Papers/arxiv_2405_02373/RegretBounds.lean) | Section V-A (Theorem V.1, eqs. (9)–(14)) | `log_sum_expWeight_div_card_eq_sum`, `log_sum_expWeight_step_eq`, `penalized_cumExpectedCost_sub_le`, `expectedStaticRegret_le`, `expectedRegret_optimalStatic_le`, `regret_high_prob_of_condLaw`, `TrajSpace`, `trajMeasure`, `regret_high_prob`, `regret_sublinear_sqrt_T`, `network_regret_high_prob` |
| [`ConstraintBounds.lean`](Papers/arxiv_2405_02373/ConstraintBounds.lean) | Section V-B (Theorem V.2, eqs. (15)–(16)) | `timeAvgExpectedViolation`, `constraint_violation_bound_sharp`, `constraint_violation_bound`, `constraint_violation_tendsto_zero_of_sqrt_o`, `constraint_violation_tendsto_zero`, `network_constraint_violation_bound`, `network_constraint_violation_tendsto_zero` |
| [`WitnessesAndErrata.lean`](Papers/arxiv_2405_02373/WitnessesAndErrata.lean) | Section VI-B (Table I) & Formalization notes | `threeNodeCapacities`, `threeNodeTransferCoeff`, `threeNodeBenchmarkModel`, `threeNodeBenchmark_joint_nonvacuity`, `threeNodeBenchmark_regret_and_violation_bounds`, `counterexampleNetworkModel`, `erratum_lim_const_counterexample`, `erratum_exp_regret_randomized_counterexample`, `erratum_hindsight_constraint_infeasible_counterexample` |
