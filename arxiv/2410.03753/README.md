# A Brief Tutorial on Consensus ADMM for Distributed Optimization with Applications in Robotics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jushan Chen, *A Brief Tutorial on Consensus ADMM for Distributed Optimization with Applications in Robotics* (`arXiv:2410.03753v1`, submitted 2024-10-01).

## Formalization Notes

The notes below record two algebraic discrepancies in the compiled derivation of Section III-A of Jushan Chen, *A Brief Tutorial on Consensus ADMM for Distributed Optimization with Applications in Robotics* (`arXiv:2410.03753v1`, `main.tex`), together with concrete three-agent counterexamples satisfying all standing assumptions of the paper and the corresponding amended statements proved under standard Lean axioms.

---

### 1. Missing Neighbor-Degree Factor $|\mathcal{N}_i|$ in the Quadratic Grouping of the Local Augmented Lagrangian

- **Source location**: `arXiv:2410.03753v1`, Section III-A (Augmented Lagrangian), `main.tex` lines 91–95 (Equation (7), an unlabeled numbered `align` equation immediately following Equation (6) on lines 88–90).
- **Note**: Starting from the local augmented Lagrangian (Equation (3), lines 67–71)
  $$\mathcal{L}_\rho(\theta_i, \theta_{-i}, \lambda_i) = g_i(\theta_i) + \sum_{j \in \mathcal{N}_i} \lambda_{ij}^\top (\theta_i - \theta_j) + \frac{\rho}{2} \sum_{j \in \mathcal{N}_i} \|\theta_i - \theta_j\|^2$$
  and expanding $\frac{\rho}{2} \sum_{j \in \mathcal{N}_i} (\|\theta_i\|^2 - 2\theta_i^\top \theta_j + \|\theta_j\|^2)$, lines 92–95 write
  $$\mathcal{L}_\rho(\theta_i, \theta_{-i}, \lambda_i) = g_i(\theta_i) + \left(\sum_{j \in \mathcal{N}_i} \lambda_{ij} - \rho \sum_{j \in \mathcal{N}_i} \theta_j\right)^\top \theta_i + \frac{\rho}{2} \|\theta_i\|^2.$$
  In addition to omitting the $\theta_i$-independent constant $\sum_{j \in \mathcal{N}_i} (\frac{\rho}{2}\|\theta_j\|^2 - \lambda_{ij}^\top \theta_j)$, summing $\frac{\rho}{2}\|\theta_i\|^2$ over $j \in \mathcal{N}_i$ produces $\frac{\rho |\mathcal{N}_i|}{2}\|\theta_i\|^2$ rather than $\frac{\rho}{2}\|\theta_i\|^2$. Whenever agent $i$ has degree $|\mathcal{N}_i| \neq 1$ and $\rho > 0$, omitting the factor $|\mathcal{N}_i|$ alters both the Lagrangian value and the unique minimizer with respect to $\theta_i$ (note that the gradient expression on line 98 immediately below retains the full sum $\rho \sum_{j \in \mathcal{N}_i} (\theta_i - \theta_j)$).
- **Counterexample in Lean**: `Papers.arxiv_2410_03753.erratum_eq7_missing_degree_counterexample` (`Papers/arxiv_2410_03753/AugmentedLagrangian.lean`), constructed on the connected three-agent path graph `pathGraph3` (`Fin 3`, edges $0\text{--}1\text{--}2$, $|\mathcal{N}_1| = 2$) over `EuclideanSpace ℝ (Fin 1)` with penalty $\rho = 1 > 0$, smooth strongly convex local objectives $g_i(\theta_i) = \frac{1}{2}\|\theta_i - c_i\|^2$, $\theta = 0$, and $\lambda = 0$, showing that `localAugLagrangian` and `paperEq7SimplifiedLagrangian` differ both in value and in their unique global minimizers ($1$ vs. $3/2$).
- **Amended statements in Lean**: `Papers.arxiv_2410_03753.localAugLagrangianGroupedQuad`, `Papers.arxiv_2410_03753.localAugLagrangian_eq_groupedQuad_add_const`, and `Papers.arxiv_2410_03753.isMinOn_localAugLagrangian_iff_groupedQuad` (`Papers/arxiv_2410_03753/AugmentedLagrangian.lean`).

---

### 2. Transition from the Unsplit Local Augmented Lagrangian Gradient to the Consensus ADMM Midpoint Subproblem

- **Source location**: `arXiv:2410.03753v1`, Section III-A (Augmented Lagrangian), `main.tex` lines 96–106 (unnumbered stationarity condition on line 98 and Equation (8), an unlabeled numbered `align` equation on lines 102–106, carried into Equation (9) in Section III-B).
- **Note**: Line 98 sets the gradient of the unsplit local augmented Lagrangian (Equation (3)) with respect to $\theta_i$ to zero:
  $$\nabla g_i(\theta_i) + \sum_{j \in \mathcal{N}_i} \lambda_{ij} + \rho \sum_{j \in \mathcal{N}_i} (\theta_i - \theta_j) = 0,$$
  and lines 101–106 state that solving this equation for $\theta_i^{k+1}$ gives
  $$\theta_i^{k+1} = \arg\min_{\theta_i} \left( g_i(\theta_i) + \left(\sum_{j \in \mathcal{N}_i} \lambda_{ij}\right)^\intercal \theta_i + \rho \sum_{j \in \mathcal{N}_i} \left\| \theta_i - \frac{\theta_i^k + \theta_j^k}{2} \right\|^2 \right).$$
  Differentiating the midpoint-proximal objective in Equation (8)/(9) with respect to $\theta_i$ yields $\nabla g_i(\theta_i) + \lambda_i^k + 2\rho \sum_{j \in \mathcal{N}_i} (\theta_i - \frac{\theta_i^k + \theta_j^k}{2}) = \nabla g_i(\theta_i) + \lambda_i^k + \rho \sum_{j \in \mathcal{N}_i} (2\theta_i - \theta_i^k - \theta_j^k)$, which carries curvature $2\rho |\mathcal{N}_i|$ rather than $\rho |\mathcal{N}_i|$ and centers the quadratic penalty at the neighbor midpoints $\frac{\theta_i^k + \theta_j^k}{2}$ rather than $\theta_j^k$. Although the two first-order conditions coincide at any primal fixed point $\theta_i = \theta_i^k$, their one-step minimizers $\theta_i^{k+1}$ disagree away from stationarity whenever $|\mathcal{N}_i| \ge 1$ and $\rho > 0$. As established in the cited ADMM literature (Boyd et al., 2011; Shorinwa et al., 2020), the Consensus ADMM updates in Equations (9)–(10) arise instead by introducing auxiliary edge variables $z_{ij}$ ($\theta_i = z_{ij}$, $\theta_j = z_{ij}$), eliminating $z_{ij}^k = \frac{\theta_i^k + \theta_j^k}{2}$ under antisymmetric edge multipliers $\mu_{ij}^k + \nu_{ij}^k = 0$, and aggregating $\lambda_i^k = \sum_{j \in \mathcal{N}_i} (\mu_{ij}^k + \nu_{ji}^k)$.
- **Counterexample in Lean**: `Papers.arxiv_2410_03753.erratum_direct_lagrangian_vs_consensus_primal_counterexample` (`Papers/arxiv_2410_03753/ConsensusADMM.lean`), showing on the connected three-agent path graph `pathGraph3` over `EuclideanSpace ℝ (Fin 1)` with $\rho = 1 > 0$, smooth strongly convex $g_i(\theta_i) = \frac{1}{2}\|\theta_i - c_i\|^2$, $\theta^0 = 0$, and $\lambda^0 = 0$ that the unique minimizer of `localAugLagrangian` ($1$) and the unique Consensus ADMM primal update ($3/5$) are strictly distinct.
- **Amended statements in Lean**: `Papers.arxiv_2410_03753.hasGradientAt_consensusPrimalObj`, `Papers.arxiv_2410_03753.isConsensusPrimalUpdate_univ_iff_grad_eq_zero`, `Papers.arxiv_2410_03753.consensusPrimalGrad_self_eq_localAugLagrangianGrad`, and the exact two-block edge-auxiliary ADMM derivation `Papers.arxiv_2410_03753.isAdmmZMin_zero_iff_midpoint`, `Papers.arxiv_2410_03753.admmDualUpdate_antisymm_of_midpoint`, and `Papers.arxiv_2410_03753.isAdmmXMin_iff_forall_isConsensusPrimalUpdate_univ` (`Papers/arxiv_2410_03753/ConsensusADMM.lean`).

## Source & Attribution

- **Title**: *A Brief Tutorial on Consensus ADMM for Distributed Optimization with Applications in Robotics*
- **Author(s)**: Jushan Chen
- **Copyright**: Copyright © 2024 Jushan Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03753 (`arXiv:2410.03753`, version `arXiv:2410.03753v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every mathematical problem formulation, algebraic identity, primal-dual update equation, and optimal control model in compiled Sections II–IV of `arXiv:2410.03753v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero unproved hypotheses. All paper-specific declarations are placed inside `namespace Papers.arxiv_2410_03753`.

Beyond the algebraic steps displayed in the tutorial text, the formalization proves:

1. **Connected-graph consensus equivalence**: equivalence on any connected `SimpleGraph` between neighbor-wise agreement $\theta_i = \theta_j$ ($j \in \mathcal{N}_i$) and global consensus, reducing the constrained distributed program to unconstrained minimization of $\sum_{i=1}^N g_i(\theta)$ (with a disconnected two-node sharpness example).
2. **Exact edge-auxiliary two-block ADMM derivation, KKT optimality, and $O(1/K)$ ergodic convergence**: rigorous derivation of the Consensus ADMM primal-dual updates from two-block edge-splitting ADMM ($\theta_i = z_{ij}$, $\theta_j = z_{ij}$) via neighbor-midpoint elimination $z_{ij}^k = \frac{\theta_i^k + \theta_j^k}{2}$ under antisymmetric edge multipliers, dual zero-sum conservation $\sum_i \lambda_i^k = \sum_i \lambda_i^0$, derivative-free global constrained optimality of fixed points under convexity, and an explicit $O(1/K)$ ergodic convergence bound.
3. **12-DOF RK4 drone dynamics and multi-drone Distributed MPC**: Euclidean representations of the 12-DOF state $x_i = [p_i^\top, v_i^\top, \theta_i^\top, \omega_i^\top]^\top \in \mathbb{R}^{12}$ and 4D thrust-torque input $u_i = [F_i, \tau_i^\top]^\top \in \mathbb{R}^4$, classical fourth-order Runge–Kutta discretization (`droneRK4Step`) with exact 12-DOF ballistic double-integrator integration, positive-(semi)definite quadratic tracking cost ($Q \succeq 0$, $R \succ 0$), stacked multi-agent horizon space $\mathbb{R}^{(H+1)(12N) + H(4N)}$, nonconvex collision-avoidance constraints $\|p_i(k) - p_j(k)\| \ge d_{\min}$, connected-graph equivalence with globally coupled multi-drone optimal control, compact primal subproblem attainment, and a joint three-drone 3D waypoint-navigation witness.

Two statement discrepancies in the intermediate algebraic derivation of Section III-A are recorded with standing-assumption-compliant three-agent counterexamples and sharp amended identities in `## Formalization Notes`. Minor typographical slips in variable symbols (such as $\underset{x_1, \dots, x_N}{\mathrm{minimize}}$ for $\theta_1, \dots, \theta_N$ in Eq. (1), $f_i$ for $g_i$ in Eq. (8), and $t+1$/$p_i^t$ alongside $k+1$/$\tilde{\lambda}_i^k$ in Section IV-D) are normalized quietly to consistent variable names.

## Section-to-Module Mapping

| Source section (`arXiv:2410.03753v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_2410_03753.lean` | Re-exports all modules below |
| Section II (Eq. (1)) & Section III-A (Eqs. (2)–(7) and stationarity condition) | `Papers/arxiv_2410_03753/AugmentedLagrangian.lean` | `distributedObjective`, `consensusFeasibleSet`, `mem_consensusFeasibleSet_iff_const_of_connected`, `isMinOn_distributedObjective_consensusFeasibleSet_const_iff`, `globalAugLagrangian`, `localAugLagrangian`, `localAugLagrangian_eq_rearranged`, `isMinOn_localAugLagrangian_iff_reduced`, `neighborPenaltySum_eq_expanded`, `localAugLagrangianGroupedQuad`, `localAugLagrangian_eq_groupedQuad_add_const`, `hasGradientAt_localAugLagrangian`, `isMinOn_univ_localAugLagrangian_iff_grad_eq_zero`, `neighborMidpoint`, `consensusPrimalObj`, `IsConsensusPrimalUpdate`, `consensusDualUpdate` |
| Section III-B (Eqs. (8)–(10), edge-auxiliary ADMM derivation & convergence) | `Papers/arxiv_2410_03753/ConsensusADMM.lean` | `consensusPrimalGrad`, `hasGradientAt_consensusPrimalObj`, `consensusPrimalGrad_self_eq_localAugLagrangianGrad`, `existsUnique_isConsensusPrimalUpdate_sqDist`, `sum_consensusDualUpdate_eq`, `IsConsensusAdmmTrajectory`, `IsConsensusAdmmFixedPoint`, `mem_consensusFeasibleSet_of_isConsensusAdmmFixedPoint`, `isMinOn_distributedObjective_of_isConsensusAdmmFixedPoint`, `isAdmmZMin_zero_iff_midpoint`, `admmDualUpdate_antisymm_of_midpoint`, `isAdmmXMin_iff_forall_isConsensusPrimalUpdate_univ`, `consensusAdmm_ergodic_telescoping_le`, `consensusAdmm_ergodic_rate_of_saddle` |
| Section IV (Eqs. (11)–(20): 12-DOF RK4 dynamics, DMPC formulation & Consensus ADMM embedding) | `Papers/arxiv_2410_03753/DistributedMPC.lean` | `DroneState`, `DroneInput`, `packDroneState`, `packDroneInput`, `IsContinuousDroneTrajectory`, `droneRK4Step`, `droneDoubleIntegrator`, `weightedNormSq`, `mpcTrackingCost`, `MPCStackedVec`, `packMPCStacked`, `mpcLocalFeasibleSet`, `extractMPCState_eq_stateRollout_iff`, `not_convex_collisionKeepOut`, `dmpcLocalCost`, `isConsensusPrimalUpdate_dmpc_zero_iff`, `dmpc_consensus_iff_coupledMultiDroneFeasible`, `isCompact_mpcLocalFeasibleSet`, `exists_isConsensusPrimalUpdate_dmpc`, `threeDrone_dmpc_intended_domain_witness` |
