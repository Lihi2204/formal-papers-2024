# Resilience to Non-Compliance in Coupled Cooperating Systems (`arXiv:2410.16280v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Brooks A. Butler and Philip E. Paré**, *"Resilience to Non-Compliance in
Coupled Cooperating Systems"* (`arXiv:2410.16280v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing
Brooks A. Butler and Philip E. Paré, *"Resilience to Non-Compliance in Coupled Cooperating
Systems"* (`arXiv:2410.16280v1`, `main.tex`). Each item cites the
compiled TeX location, describes the discrepancy in terms of the paper's standing assumptions,
references a verified Lean counterexample on genuine `ControlAffineNetwork` carriers, and points to
the corresponding sharp amended statement.

---

### 1. Compactness and Multi-Input Polytope Uniqueness in Lemma 1

- **Source location**: `arXiv:2410.16280v1`, Section IV, Assumption IV.2
  (`\label{assume:U_i_closed}`, lines 296–298) and Lemma 1 (`\label{lem:unique_max}`, lines 344–358).
- **Note**:
  1. Lemma 1 assumes only that $\mathcal{U}_i \subset \mathbb{R}^{M_i}$ is closed
     (Assumption IV.2), $\overline{\mathcal{U}}_i \neq \emptyset$, and
     $|\mathcal{L}_{g_i} h_i(x_i)| > 0$, concluding that
     $\max_{u_i \in \overline{\mathcal{U}}_i} \mathcal{L}_{g_i} h_i(x_i) u_i$ attains a maximal
     solution $u_i^* \in \partial \overline{\mathcal{U}}_i$. Every maximizer (when one exists) does
     lie in $\partial \overline{\mathcal{U}}_i$, but closedness without boundedness allows unbounded
     feasible rays on which the linear objective is unbounded above.
  2. For uniqueness under Assumption IV.3 (`AllEntriesNonzero`), the proof of Lemma 1 (lines
     353–356) writes $\overline{\mathcal{U}}_i = \overline{\mathcal{U}}_i^1 \times \dots \times
     \overline{\mathcal{U}}_i^{M_i}$ after intersecting $\mathcal{U}_i$ with outgoing-neighbor
     half-spaces $\overline{\mathcal{U}}_{ki} = \{u_i \in \mathbb{R}^{M_i}:
     a_{ki}(\mathbf{x}_k) u_i + \bar{c}_{ki} + \delta_{ki} \ge 0\}$. In dimension $M_i = 1$,
     intersecting a compact interval with closed half-spaces always yields a compact interval, so
     uniqueness holds automatically. In dimension $M_i \ge 2$, however, an oblique half-space
     $\overline{\mathcal{U}}_{ki}$ can cut a compact box $\mathcal{U}_i$ into a non-product polytope
     with a face orthogonal to $\mathcal{L}_{g_i} h_i(x_i)$ even when every entry of
     $\mathcal{L}_{g_i} h_i(x_i)$ is nonzero.
- **Lean counterexamples** (`Papers/arxiv_2410_16280/CapabilityOptimization.lean`):
  - `Papers.arxiv_2410_16280.counterexample_lemma1_unbounded_closed`: a locally Lipschitz 1-node,
    1-input network with smooth barrier, $d = 0$, closed nonempty control set
    $\mathcal{U}_0 = [0, \infty)$, and $\mathcal{L}_{g_0} h_0 = 1 \neq 0$ admitting no maximizer on
    $\overline{\mathcal{U}}_0$.
  - `Papers.arxiv_2410_16280.counterexample_lemma1_polytope_nonunique`: a locally Lipschitz
    2-node, 2-input coupled network with compact box $\mathcal{U}_0 = [0, 1]^2$, one outgoing
    neighbor half-space producing the simplex
    $\overline{\mathcal{U}}_0 = \{u \in [0, 1]^2 : u_0 + u_1 \le 1\}$, and
    $\mathcal{L}_{g_0} h_0 = (1, 1)$ (all entries nonzero), for which both $(1, 0)$ and $(0, 1)$
    maximize $\mathcal{L}_{g_0} h_0(x_0) u_0$ on $\overline{\mathcal{U}}_0$.
- **Amended statements** (`Papers/arxiv_2410_16280/CapabilityOptimization.lean`):
  - `Papers.arxiv_2410_16280.mem_frontier_of_isMaxOn_trueSafetyObjective` (unconditional frontier
    membership of every maximizer),
  - `Papers.arxiv_2410_16280.exists_mem_frontier_isMaxOn_trueSafetyObjective` (existence on any
    nonempty compact allowable set),
  - `Papers.arxiv_2410_16280.existsUnique_isMaxOn_trueSafetyObjective_of_box` (uniqueness and
    coordinate formula on compact boxes `boxControlSet lo hi`), and
  - `Papers.arxiv_2410_16280.existsUnique_isMaxOn_trueSafetyObjective_allowable_dim_one`
    (automatic uniqueness on nonempty `allowableControlSet` when $M_i = 1$ and $\mathcal{U}_i$ is a
    compact interval, as in Section V).

---

### 2. Asymptotic Convergence vs. Finite-Gain Stabilization in Lemma 2

- **Source location**: `arXiv:2410.16280v1`, Section IV, Lemma 2 (`\label{lem:nu_star}`, lines 361–391) and the definition of
  $\nu_i^*$ preceding Theorem 1 (line 406).
- **Note**: Lemma 2 writes that *"as $\nu_i \to \infty$, we have that
  $u_i^* = u_i^c$"*, and line 406 defines $\nu_i^*$ as *"the minimum $\nu_i$ such that
  $u_i^c = u_i^*$"*. On a general compact allowable set with a unique linear maximizer $u_i^*$,
  maximizers $u_i^c(\nu_i)$ converge to $u_i^*$ in the limit $\nu_i \to +\infty$, but on smooth
  strictly convex sets (where the normal cone at $u_i^*$ is a single ray) $u_i^c(\nu_i)$ need never
  equal $u_i^*$ at any finite $\nu_i \in \mathbb{R}$. Exact finite-gain stabilization holds on
  compact boxes `boxControlSet lo hi` because `AllEntriesNonzero` provides a uniform linear growth
  cone bound against the Lipschitz base objective.
- **Lean counterexample** (`Papers/arxiv_2410_16280/CapabilityOptimization.lean`):
  - `Papers.arxiv_2410_16280.counterexample_lemma2_smooth_disk_no_finite_threshold`: on the
    compact closed unit disk $\overline{B}(0, 1) \subset \mathbb{R}^2$ with locally Lipschitz
    dynamics, $d = 0$, $Q_0 = 0$, $q_0 = (1, -1)$, and $\mathcal{L}_{g_0} h_0 = (1, 1)$
    (`AllEntriesNonzero`), $u_0^* = (1/\sqrt{2}, 1/\sqrt{2})$ is the unique maximizer of
    `trueSafetyObjective` yet fails to maximize `quadCapabilityObjective` for every finite
    $\nu \in \mathbb{R}$.
- **Amended statements** (`Papers/arxiv_2410_16280/CapabilityOptimization.lean`):
  - `Papers.arxiv_2410_16280.tendsto_quadMaximizer_atTop` (asymptotic convergence
    $u_i^c(\nu_i) \to u_i^*$ as $\nu_i \to +\infty$ on arbitrary compact sets with a unique linear
    maximizer), and
  - `Papers.arxiv_2410_16280.isLeast_resilienceBoundary_of_box` and
    `Papers.arxiv_2410_16280.eq_uStar_of_isMaxOn_of_gt_resilienceBoundary_of_box` (exact
    finiteness, nonnegativity, `IsLeast` optimality, and strict uniqueness for $\nu_i > \nu_i^*$ of
    `resilienceBoundary` on compact boxes).

---

### 3. Sign Orientation of Neighbor Non-Compliance in Equation (24) and Definition 2

- **Source location**: `arXiv:2410.16280v1`, Section IV, Equation (24)
  (`\label{eq:compliance}`, lines 398–402), Definition 2 (lines 403–405), and Theorem 1
  (`\label{thm:neighbor_error_tol}`, line 408).
- **Note**: Equation (23) defines the minimum requested assistance set
  $U_j^m(\mathbf{x}_i) = \{u_j \in \overline{\mathcal{U}}_j: a_{ij}(\mathbf{x}_i) u_j +
  \bar{c}_{ij} = 0\}$, and Equation (24) defines
  $e_{ij}(\mathbf{x}_i) := a_{ij}(\mathbf{x}_i)(u_j^m - u_j)$, while Definition 2 and Theorem 1
  classify neighbor $j$ (respectively, the incoming neighborhood) as non-compliant when
  $e_{ij}(\mathbf{x}_i) < 0$ (respectively, $e_i(\mathbf{x}_i) < 0$). Because
  $a_{ij}(\mathbf{x}_i) u_j = a_{ij}(\mathbf{x}_i) u_j^m - e_{ij}(\mathbf{x}_i)$, a negative value
  $e_i(\mathbf{x}_i) < 0$ under Equation (24) means that incoming neighbors contribute *more* safety
  assistance than requested ($\sum_j a_{ij} u_j > \sum_j a_{ij} u_j^m$), which preserves
  $\psi_i^2 \ge 0$ for arbitrarily large $|e_i|$; conversely, genuine under-delivery of assistance
  ($a_{ij} u_j < a_{ij} u_j^m$, as in the Section V epidemic failure at $t = 10$ where
  $a_{ij}(\mathbf{x}_i) = (1 - x_i) \beta_{ij} x_j > 0$ and $u_j < u_j^m$) yields
  $a_{ij}(u_j^m - u_j) > 0$, i.e., $a_{ij}(u_j - u_j^m) < 0$.
- **Lean counterexample** (`Papers/arxiv_2410_16280/Resilience.lean`):
  - `Papers.arxiv_2410_16280.counterexample_eq24_sign_on_sisThreeNode`: on the paper's 3-node SIS
    benchmark `sisThreeNodeNetwork` at `sisThreeNodeBoundaryState` ($x = [1/10, 1/10, 1/10]$,
    $\mathcal{U}_i = [0, 3/4]$), reducing neighbor healing from $u_j^m = 431/720$ to
    $u_j = 271/720$ produces `paperNeighborhoodCompliance = +1/100 > 0` while violating
    $\psi_0^2 \ge 0$ for all $u_0 \in [0, 3/4]$; conversely, at $\eta_0 = \kappa_0 = 2/5$,
    increasing neighbor healing from $u_j^m = 407/720$ to $u_j = 3/4 \in [0, 3/4]$ produces
    `paperNeighborhoodCompliance = -133/16000 < 0` with $|e_0| > 117/16000 = \epsilon_0^{\mathrm{paper}}$
    while $\psi_0^2 > 0$ remains strictly satisfied.
- **Amended definitions** (`Papers/arxiv_2410_16280/Resilience.lean`):
  - `Papers.arxiv_2410_16280.signedNeighborCompliance`
    ($\tilde{e}_{ij} = \langle a_{ij}(\mathbf{x}_i), u_j - u_j^m \rangle_{\mathbb{R}} = -e_{ij}$),
    `Papers.arxiv_2410_16280.signedNeighborhoodCompliance`,
    `Papers.arxiv_2410_16280.IsNeighborUnderCompliant`, and
    `Papers.arxiv_2410_16280.IsNeighborhoodUnderCompliant`.

---

### 4. Capability Difference Formula and First-Order Feasibility in Theorem 1

- **Source location**: `arXiv:2410.16280v1`, Section IV, Theorem 1
  (`\label{thm:neighbor_error_tol}`, lines 407–417) and its proof
  (`\label{eq:greater_capability}`, lines 420–450).
- **Note**:
  1. Equations (25) and (29) express the capability difference
     $c_i(\mathbf{x}_i^+, u_i^*, \eta_i^*, \kappa_i^*) - c_i(\mathbf{x}_i^+, u_i^c, \eta_i, \kappa_i)$
     with quadratic term $(u_i^* - u_i^c)^\top Q_i(x_i)(u_i^* - u_i^c)$ instead of
     $(u_i^*)^\top Q_i(x_i) u_i^* - (u_i^c)^\top Q_i(x_i) u_i^c$, and omit the $u_i$-independent
     gain terms $(\kappa_i^* \eta_i^* - \kappa_i \eta_i) h_i(x_i) + (\nu_i^* - \nu_i)
     \mathcal{L}_{f_i} h_i(\mathbf{x}_i)$ from Equation (17). On the Section V 3-node SIS benchmark
     (where $Q_0(x_0) = -x_0 < 0$ and $\mathcal{L}_{f_0} h_0(\mathbf{x}_0) < 0$), Equation (25)
     strictly overestimates the true capability reserve, permitting neighbor deficiencies under
     which no admissible control $u_0 \in \mathcal{U}_0$ can satisfy $\psi_0^2 \ge 0$.
  2. Equation (26) asserts $c_i(\mathbf{x}_i^+, u_i^*, \nu_i^*) \ge c_i(\mathbf{x}_i^+, u_i^c, \nu_i)$
     (and Equation (29) asserts $\epsilon_i \ge 0$) for all $\nu_i \le \nu_i^*$ without assuming
     first-order barrier feasibility $\psi_i^1(\mathbf{x}_i, u_i^c) \ge 0$. When
     $\dot{h}_i(\mathbf{x}_i, u_i^c) + \eta_i h_i(x_i) < 0$ (or $\mathcal{L}_{g_i} h_i(x_i) u_i^* < 0$),
     increasing $\nu_i$ to $\nu_i^*$ can strictly decrease $c_i$ and make Equation (25)'s
     right-hand side strictly negative. Keeping $\eta_i^* = \eta_i$ and raising $\kappa_i$ to
     $\kappa_i^* = \nu_i^* - \eta_i$ yields the exact decomposition
     $\Delta c_i = (J_i(u_i^*, \nu_i^*) - J_i(u_i^c, \nu_i^*)) + (\nu_i^* - \nu_i)
     \psi_i^1(\mathbf{x}_i, u_i^c) \ge 0$ whenever $\psi_i^1(\mathbf{x}_i, u_i^c) \ge 0$ (matching
     the $\mathcal{C}_i^2$ domain of Definition 1).
- **Lean counterexamples** (`Papers/arxiv_2410_16280/Resilience.lean`):
  - `Papers.arxiv_2410_16280.counterexample_thm1_eq25_overestimate_on_sisThreeNode`: on the
    exact 3-node SIS benchmark `sisThreeNodeNetwork` at `sisThreeNodeBoundaryState`
    ($x = [1/10, 1/10, 1/10]$) with $\eta_0 = \kappa_0 = 3/10$ ($\nu_0 = 3/5 \le \nu_0^* = 17/20$),
    $\mathcal{U}_i = [0, 3/4]$, $d = 0$, $u_j^m = 431/720 \in U_j^m$, and
    $u_j = 271/720 \in [0, 3/4]$, every standing and local assumption of Theorem 1 holds and
    $|\tilde{e}_0| = 1/100 \le 21/640 = \epsilon_0^{\mathrm{paper}}$ (whereas the true reserve is
    $7/3200$), yet $\psi_0^2 < 0$ for every $u_0 \in [0, 3/4]$ both at $(3/10, 3/10)$ and for every
    nonnegative split $\eta_0^* + \kappa_0^* = 17/20$.
  - `Papers.arxiv_2410_16280.counterexample_thm1_eq26_negative_rhs`: a 2-node `sisNetwork`
    instance with compact control interval $\mathcal{U}_0 = [-2, -1]$, $d = 0$,
    $\mathcal{L}_{g_0} h_0 = 1$, $Q_0 = -1$, $q_0 = -3$, and $\nu_0 = 0 \le \nu_0^* = 1$, where
    $c_0(\mathbf{x}_0^+, u_0^*, \eta_0^*, \kappa_0^*) < c_0(\mathbf{x}_0^+, u_0^c, 0, 0)$ for every
    split $\eta_0^* + \kappa_0^* = 1$ and $\epsilon_0^{\mathrm{paper}} = -11/4 < 0$.
- **Amended statements** (`Papers/arxiv_2410_16280/Resilience.lean`):
  - `Papers.arxiv_2410_16280.capabilityReserve`,
    `Papers.arxiv_2410_16280.nodeCapability_linear_sub_eq_capabilityReserve`,
    `Papers.arxiv_2410_16280.capabilityReserve_eq_quadGap_add_psi1`, and
    `Papers.arxiv_2410_16280.capabilityReserve_nonneg_of_psi1_nonneg`,
  - `Papers.arxiv_2410_16280.resilience_to_neighbor_noncompliance` and
    `Papers.arxiv_2410_16280.resilience_to_neighbor_noncompliance_of_box`,
  - `Papers.arxiv_2410_16280.not_psi2_nonneg_of_gt_capabilityReserve` (proving exact tightness at
    zero collaborative surplus), and
  - `Papers.arxiv_2410_16280.sisThreeNode_joint_resilience_witness` (verifying all hypotheses
    jointly on the 3-node SIS benchmark at $\eta_0 = \kappa_0 = 3/10$ with positive reserve
    $7/3200$).

## Source & Attribution

- **Title**: *Resilience to Non-Compliance in Coupled Cooperating Systems*
- **Author(s)**: Brooks A. Butler, Philip E. Paré
- **Copyright**: Copyright © 2024 Brooks A. Butler, Philip E. Paré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.16280 (`arXiv:2410.16280v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations live in `namespace Papers.arxiv_2410_16280` and are proved in Lean with standard
axioms without external axiomatized theorems or open-conjecture hypotheses:

- **Sections II–III (Coupled Control-Affine Networks & Collaborative Control Barrier Functions)**:
  Formalizes extended class-$\mathcal{K}$ comparison functions, directed graph incoming/outgoing
  neighborhoods, Euclidean $L^2$ 1-hop and 2-hop state and control spaces, coupled control-affine
  dynamics $\dot{x}_i = f_i(\mathbf{x}_i) + g_i(x_i) u_i$, exact first- and second-order coupled
  Lie-derivative trajectory chain rules for $\dot{h}_i$ and $\ddot{h}_i$, the high-order barrier
  cascade $(\psi_i^0, \psi_i^1, \psi_i^2)$ under $\dot{u}_i = d(u_i)$, affine decomposition into
  neighbor control effects $a_{ij}(\mathbf{x}_i)$ and node self-capability $c_i(\mathbf{x}_i^+, u_i)$,
  collaborative control barrier functions (CCBFs), and high-order forward safety invariance along
  coupled trajectories. For Algorithm 1, the single-round maximum capability input $\bar{c}_i$,
  outgoing-neighbor half-space action sets $\overline{\mathcal{U}}_i$, and minimum-assistance
  commitment sets $U_j^m(\mathbf{x}_i)$ are formalized directly; the external iterative
  `Collaborate` message-passing routine cited from Butler and Paré (`arXiv:2310.03289`) lies outside
  the self-contained scope of `arXiv:2410.16280v1`.
- **Section IV (Capability Maximization, Resilience Boundary $\nu_i^*$, and Non-Compliance Bounds)**:
  Formalizes linear-gain capability maximization as a constrained quadratic-nonlinear program,
  frontier membership and compact existence of true-safety maximizers $u_i^*$, uniqueness on box
  control sets (and automatically on nonempty compact convex allowable sets in dimension
  $M_i = 1$), asymptotic convergence $u_i^c(\nu_i) \to u_i^*$ as $\nu_i \to +\infty$, exact
  finiteness and `IsLeast` optimality of the resilience boundary $\nu_i^*$ on boxes, neighbor
  compliance and under-compliance metrics, the exact self-capability reserve, and repaired
  Theorem 1 together with its exact tightness at zero collaborative surplus. Four statement
  discrepancies in Section IV (compactness and multi-input polytope uniqueness in Lemma 1, smooth
  strictly convex vs. box domains for finite $\nu_i^*$ in Lemma 2, sign orientation of compliance in
  Equation (24) and Definition 2, and the quadratic difference, drift/barrier gain terms, and
  first-order feasibility condition in Theorem 1) are documented with concrete counterexamples in
  `## Formalization Notes`.
- **Section V (Networked SIS Epidemic Model & 3-Node Benchmark)**:
  Instantiates the general $n$-node coupled Susceptible-Infected-Susceptible (SIS) epidemic process
  as a `ControlAffineNetwork`, proves closed-form formulas for all first- and second-order coupled
  Lie derivatives ($a_{ij}(\mathbf{x}_i) = (1 - x_i)\beta_{ij} x_j$, $Q_i(x_i) = -x_i$, and
  $q_i(\mathbf{x}_i)$), derives the closed-form scalar resilience threshold
  $\nu_i^* = \max(0, 2 \bar{u}_i - q_i(\mathbf{x}_i) / x_i)$ and proves its identity with the
  general `resilienceBoundary`, establishes small-infection vanishing ($\nu_i^* = 0$) and reserve
  antitonicity in $\kappa_i$, and verifies all main-theorem hypotheses simultaneously on the paper's
  concrete 3-node SIS benchmark (`sisThreeNodeNetwork`). Numerical ODE simulation plots in Figures
  1–4 are represented analytically via these exact symbolic evaluations, threshold theorems, and
  feasibility/resilience contrasts at the benchmark parameters.

## Module Mapping

| Source Section (`arXiv:2410.16280v1`) | Module | Principal Contents |
|:--- |:--- |:--- |
| Sections II & III | [`CollaborativeSafety.lean`](Papers/arxiv_2410_16280/CollaborativeSafety.lean) | `IsExtendedClassK`, `inNeighbors`/`outNeighbors`, Euclidean $L^2$ 1-hop/2-hop carriers, `ControlAffineNetwork`, coupled Lie calculus, `hasDerivAt_hDot_eq_hDDot`, `psi0`/`psi1`/`psi2`, `nodeCapability`, `IsCollaborativeCBF`, `psi1_and_barrier_nonneg_of_psi2_nonneg` |
| Section IV, Lemmas 1–2 | [`CapabilityOptimization.lean`](Papers/arxiv_2410_16280/CapabilityOptimization.lean) | `quadCapabilityObjective`, `trueSafetyObjective`, `allowableControlSet`, `mem_frontier_of_isMaxOn_trueSafetyObjective`, `existsUnique_isMaxOn_trueSafetyObjective_of_box`, `tendsto_quadMaximizer_atTop`, `resilienceBoundary`, `isLeast_resilienceBoundary_of_box`, Lemma 1–2 counterexamples |
| Section V, Model & Calculus (`\label{sec:simulations}`, `\label{eq:sis_networked}`–`\label{eq:sis_indv_safe_set}`) | [`EpidemicNetwork.lean`](Papers/arxiv_2410_16280/EpidemicNetwork.lean) | `sisNetwork`, `sisBarrier`, `sisJointSafeSet`, `isLocallyLipschitzNetwork_sisNetwork`, closed-form coupled SIS Lie derivatives, `sisCapabilityMaxControl_unique_max`, `sisResilienceThreshold`, `sisThreeNodeNetwork` |
| Section IV, Theorem 1 & Section V, Resilience (`\label{thm:neighbor_error_tol}`, `\label{fig:eta10_kappa1}`–`\label{fig:neighbor_error_tol_surf}`) | [`Resilience.lean`](Papers/arxiv_2410_16280/Resilience.lean) | `minAssistanceSet`, `signedNeighborCompliance`, `capabilityReserve`, `resilience_to_neighbor_noncompliance`, `resilience_to_neighbor_noncompliance_of_box`, `not_psi2_nonneg_of_gt_capabilityReserve`, `resilienceBoundary_sisNetwork_eq_sisResilienceThreshold`, `sisThreeNode_joint_resilience_witness`, Section IV–V counterexamples |
| Umbrella Re-export | [`../arxiv-2410.16280.lean`](Papers/arxiv_2410_16280/) | Public re-export of all four modules for `Papers.arxiv_2410_16280` |
