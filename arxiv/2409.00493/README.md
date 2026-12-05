# Evaluation of Prosumer Networks for Peak Load Management in Iran: A Distributed Contextual Stochastic Optimization Approach

Lean 4 formalization of Amir Noori, Babak Tavassoli, and Alireza Fereidunian, *Evaluation of Prosumer Networks for Peak Load Management in Iran: A Distributed Contextual Stochastic Optimization Approach* (`arXiv:2409.00493v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All theorem, section, and equation references below refer to the compiled LaTeX source `MyManuscript25.tex` (`arXiv:2409.00493v1`).

### 1. Section III-C Distributed Collaborative $k$-NN (CKNN) Weight Formula

- **Compiled location**: `MyManuscript25.tex`, Section III-C ("Distributed Model Parameters Tuning").
- **Printed statement**: The printed display for the distributed CKNN weights writes:
  $$w_n^i(x_n) = \gamma_n \sum_{j=1}^S \frac{1}{k} \mathbbm{1}_{\mathcal{N}_k(x_n)}(X_n^j) + (1 - \gamma_n) \sum_{j=1}^S \frac{1}{|\mathcal{N}_n|} \mathbbm{1}_{\mathcal{N}_k(\hat{x}_{mn})}(X_n^j).$$
- **Note**: The printed neighbor term omits both the $\frac{1}{k}$ normalization factor and the summation over neighbors $m \in \mathcal{N}_n$ (and both the standard $k$-NN and distributed CKNN displays write $\sum_{j=1}^S$ on the right-hand side for the single-sample weight $w_n^i(x_n)$ instead of evaluating the indicator at sample $X_n^i$). Without the $\frac{1}{k}$ factor and averaging over $m \in \mathcal{N}_n$, the weights do not form a convex combination of $k$-NN simplex weights summing to $1$ over $i = 1, \dots, S$.
- **Amended formalization**: In `Papers/arxiv_2409_00493/ContextualOpt.lean`, `Papers.arxiv_2409_00493.distributedKnnFixedWeights` (with fixed denominator $1/k$) and `Papers.arxiv_2409_00493.distributedKnnWeights` (the tie-safe self-normalized $1/|\mathcal{N}_k|$ counterpart) define the per-sample weight as the convex mixture of the prosumer's own $k$-NN weight and the uniform average of its neighbors' $k$-NN weights over $m \in \mathcal{N}_n$:
  $$w_n^i(x_n) = \gamma_n \frac{1}{k} \mathbbm{1}_{\mathcal{N}_k(x_n)}(X_n^i) + (1 - \gamma_n) \frac{1}{|\mathcal{N}_n|} \sum_{m \in \mathcal{N}_n} \frac{1}{k} \mathbbm{1}_{\mathcal{N}_k(\hat{x}_{mn})}(X_n^i)$$
  (with $1/k$ replaced by $1/|\mathcal{N}_k(\cdot)|$ in `distributedKnnWeights`), restoring nonnegativity (`distributedKnnWeights_nonneg`) and exact simplex normalization (`sum_distributedKnnWeights_eq_one`, `sum_distributedKnnFixedWeights_eq_one_of_injective_dist`).

### 2. Appendix A.1 Lower-Level KKT Stationarity Equations

- **Compiled location**: `MyManuscript25.tex`, Appendix A.1 ("Lower-level problem").
- **Printed statement**: Following the lower-level Lagrangian $\mathcal{L}_n$, the printed stationarity equations for $q_n^{mt}$, $p_n^b$, and $p_n^s$ write:
  $$\frac{\gamma}{k} \sum_{j: X_n^j \in \mathcal{N}_k(\hat{x}_n)} c_q^{mt}(x_n) + \sum_{j: X_n^j \in \mathcal{N}_k(\hat{x}_{mn})} \frac{1-\gamma}{|\mathcal{N}_n|} c_q^{mt}(x_{nm}) - \mu_q^i - \underline{\mu}_q^i + \overline{\mu}_q^i = 0,$$
  $$2\alpha_n^b p_n^b - \underline{\mu}_b + \overline{\mu}_b = 0, \qquad 2\alpha_n^s p_n^s - \underline{\mu}_s + \overline{\mu}_s = 0,$$
  and the primal feasibility block prints the nodal power balance as an inequality ($\leq 0$) rather than the equality of Eq. (1).
- **Note**:
  1. In the $q_n^{mt}$ stationarity equation, the nodal power-balance multiplier appears as $-\mu_q^i$ instead of $-\mu_p^i$ (both $p_n^{mt}$ and $q_n^{mt}$ enter the same nodal power-balance constraint multiplied by $\mu_p$).
  2. The $p_n^b$ stationarity equation omits the nodal power-balance coupling term ($+\mu_p$) and the backward-summed SoC constraint multiplier terms induced by $e_{n,h+1} = e_{n,h} + \eta_n p_{n,h}^b$.
  3. The $p_n^s$ stationarity equation omits the nodal power-balance coupling term ($+\mu_p$), the total-energy shift equality multiplier, and the backward-summed cumulative shift-state gradient terms from $\alpha_n^s \|s_n\|^2$ (where $s_{n,h+1} = s_{n,h} + (p_{n,h}^s - p_{n,h}^{s,r})$).
- **Amended formalization**: In `Papers/arxiv_2409_00493/KKTAndErrata.lean`, `Papers.arxiv_2409_00493.IsLowerLevelStationary` and `Papers.arxiv_2409_00493.IsLowerLevelKKT` formalize the exact first-order stationarity conditions of `lowerLevelLagrangian`—replacing $-\mu_q$ with $-\mu_p$, including the SoC, shift-state, and coupling multiplier terms in the $p_n^b$ and $p_n^s$ equations, and enforcing nodal power-balance equality. This is algebraically verified by the quadratic Bregman identity `lowerLevelLagrangian_sub_eq_quad`, which yields global optimality (`IsLowerLevelKKT.isMinOn_prosumerTotalCost`, `IsLowerLevelKKT.isMinOn_communityTotalCost`).

### 3. Appendix A.1 Big-$M$ Complementarity Linearization Inequalities

- **Compiled location**: `MyManuscript25.tex`, Appendix A.1 (lines 681–688).
- **Printed statement**: To linearize the complementary slackness conditions $\underline{\mu}_e^{\top}(\underline{e}_n^i - e_n^i) = 0$ and $\overline{\mu}_e^{\top}(e_n^i - \overline{e}_n^i) = 0$ (and the analogous BESS power $p_n^b$ and shiftable-load $s_n$ box constraints), the printed display writes:
  $$-\underline{\mu}_e \leq M z_5, \quad e_n + \overline{e}_n \leq M(1 - z_5), \quad -\underline{\mu}_e + e_n + \overline{e}_n \leq M,$$
  $$\overline{\mu}_e \leq M z_6, \quad e_n - \overline{e}_n \leq M(1 - z_6), \quad \overline{\mu}_e + e_n - \overline{e}_n \leq M.$$
- **Note**:
  1. In the lower-bound pair, the multiplier inequality has an inverted sign ($-\underline{\mu}_e \leq M z_5$ rather than $\underline{\mu}_e \leq M z_5$), which is automatically satisfied for every $\underline{\mu}_e \geq 0$ when $M \geq 0$ and $z_5 \in \{0, 1\}$, and the primal slack uses $e_n + \overline{e}_n$ instead of $e_n - \underline{e}_n$ (and similarly for $p_n^b$ and $s_n$, with $+\overline{s}_n$ also omitted in the third inequality of the $s_n$ lower-bound row).
  2. In the upper-bound pair, the primal slack is written as $e_n - \overline{e}_n \leq M(1 - z_6)$ instead of $\overline{e}_n - e_n \leq M(1 - z_6)$ (since $e_n \leq \overline{e}_n$ makes $e_n - \overline{e}_n \leq 0$, which fails to enforce $e_n = \overline{e}_n$ when $z_6 = 1$).
- **Formal counterexample**: Formalized in `Papers/arxiv_2409_00493/KKTAndErrata.lean` as `Papers.arxiv_2409_00493.PrintedAppendixSocBigM` and `Papers.arxiv_2409_00493.printedAppendixSocBigM_counterexample`. Using Table I's battery state-of-charge bounds ($\underline{e} = 10$, $\overline{e} = 200$) at the strictly interior state $e = 50 \in (10, 200)$ with strictly positive dual multipliers $\underline{\mu}_e = 1 > 0$, $\overline{\mu}_e = 1 > 0$, binary indicators $z_5 = 0$, $z_6 = 1$, and $M = 300 > 0$, all six printed inequalities in `PrintedAppendixSocBigM` hold, whereas complementary slackness fails ($1 \cdot (50 - 10) = 40 \neq 0$ and $1 \cdot (200 - 50) = 150 \neq 0$).
- **Amended formalization**: Using the Fortuny-Amat--McCarl formulation `Optimization.SatisfiesComplBigM` (`PaperLib/Optimization/BigM/Complementarity.lean`), `Papers.arxiv_2409_00493.SatisfiesProsumerComplBigM` and `Papers.arxiv_2409_00493.exists_binary_satisfiesProsumerComplBigM_iff` (`Papers/arxiv_2409_00493/KKTAndErrata.lean`) pair each nonnegative dual multiplier $\mu \geq 0$ with the corresponding nonnegative primal slack ($e_n - \underline{e}_n$ and $\overline{e}_n - e_n$, and analogously for $p_n^{mt}$, $q_n^{mt}$, $p_{nm}$, $p_n^b$, and $p_n^s$), restoring exact equivalence with dual feasibility, complementary slackness, and multiplier bounds.

## Source & Attribution

- **Title**: *Evaluation of Prosumer Networks for Peak Load Management in Iran: A Distributed Contextual Stochastic Optimization Approach*
- **Author(s)**: Amir Noori, Babak Tavassoli, Alireza Fereidunian
- **Copyright**: Copyright © 2024 Amir Noori, Babak Tavassoli, Alireza Fereidunian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.00493 (`arXiv:2409.00493v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every mathematical model, structural property, optimization reformulation, KKT optimality proof, MILP Big-$M$ linearization, and distributed ADMM step in `MyManuscript25.tex` (`arXiv:2409.00493v1`) is formalized in `namespace Papers.arxiv_2409_00493` and checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section II (Prosumer & Community Energy Management Model)**: nodal power balance, battery energy storage system (BESS) state-of-charge dynamics and degradation cost, shiftable-load (SL) cumulative shift dynamics and discomfort cost, bilateral peer-to-peer (P2P) reciprocity and no-arbitrage bounds, convexity and compactness of local and coupled feasible sets, Weierstrass existence of optimal schedules, community P2P/grid power conservation, and an explicit non-degenerate witness instantiated from Table I.
- **Sections III-A–III-C (Contextual Stochastic Optimization, Bi-level Prediction-Optimization, and Collaborative $k$-NN)**: empirical weighted CSO objective, concavity of optimal value in price scenarios, value of covariate information under partitions, bi-level lower-level optimality and hindsight oracle bounds, and collaborative $k$-nearest neighbor (CKNN) weight mixtures (`PaperLib.Statistics.Nonparametric.NearestNeighbors`) with simplex normalization and an explicit out-of-sample advantage witness.
- **Section III-D, Algorithm 1, and Appendix A.2 (Distributed Consensus ADMM with Goldstein Acceleration)**: split-consensus equivalence, convexity and attainment of single- and multi-scenario augmented Lagrangians, closed-form auxiliary variable update and Appendix A.2 KKT uniqueness proof, edge-symmetry invariance of dual updates, Goldstein acceleration sequence monotonicity and exponential growth, primal/dual consensus residuals, and global social optimality of stationary consensus points.
- **Appendix A.1 (Lower-Level KKT System and Big-$M$ Complementarity Linearization)**: Lagrangian weak and strong duality, exact quadratic Bregman identity, single-prosumer and coupled-community global KKT optimality, Fortuny-Amat--McCarl Big-$M$ MILP complementarity equivalence and binary clique cuts (`PaperLib.Optimization.BigM.Complementarity`), and a formal counterexample and repair for the printed lower-bound Big-$M$ inequalities (see `## Formalization Notes`).

Section IV's empirical simulations on Tehran/Los Angeles meteorological, price, and load datasets (Figures 3–12 and Table II numerical experiments) are empirical case studies outside the formal theorem scope; Table I's model parameters are instantiated in `ProsumerModel.lean` and `ContextualOpt.lean`.

## Module Map

- `Papers/arxiv_2409_00493.lean`: Umbrella export module re-exporting all paper submodules.
- `Papers/arxiv_2409_00493/Defs.lean`: Core parameter, schedule, price-scenario, trajectory, cost, and feasibility definitions (Notation and Section II).
- `Papers/arxiv_2409_00493/ProsumerModel.lean`: Convexity, compactness, existence of global minimizers, community power conservation, and the Table I witness (Section II and Table I).
- `Papers/arxiv_2409_00493/ContextualOpt.lean`: Contextual stochastic optimization, value of information, bi-level prediction-optimization, and distributed CKNN weights (Sections III-A–III-C).
- `Papers/arxiv_2409_00493/DistributedADMM.lean`: Split-consensus ADMM, augmented Lagrangian optimization, closed-form auxiliary update, Goldstein acceleration, and global convergence optimality (Section III-D, Algorithm 1, and Appendix A.2).
- `Papers/arxiv_2409_00493/KKTAndErrata.lean`: Lower-level KKT optimality, Fortuny-Amat--McCarl Big-$M$ MILP equivalence, binary clique cuts, and the Appendix A.1 Big-$M$ counterexample (Appendix A.1).
- `## Formalization Notes`: Formalization notes for Section III-C CKNN weights and Appendix A.1 KKT stationarity and Big-$M$ complementarity expressions.
