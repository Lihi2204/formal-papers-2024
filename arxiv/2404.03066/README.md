# Traffic Divergence Theory: An Analysis Formalism for Dynamic Networks (`arXiv:2404.03066v1`)

## Formalization Notes

The notes below record statement discrepancies and intermediate proof notes encountered while
formalizing Matin Macktoobian, Zhan Shu, and Qing Zhao, *"Traffic Divergence Theory: An Analysis
Formalism for Dynamic Networks"*, `arXiv:2404.03066v1` (`paper.tex`
and `alg.pdf`). In `paper.tex:63–73`, `defn`, `lem`, `plm`, and `rem`
share the `thm` counter (`Definition 1–4`, `Theorem 5`, `Definition 6–7`, `Theorem 8`,
`Definition 9`, `Lemma 10`, `Theorem 11`, `Remark 12–13`, `Theorem 14`, `Remark 15`), while `prop`
(`Proposition 1–5`) and `exmp` (`Example 1–5`) use independent counters. Every item below is
accompanied by a compiling verification or counterexample on genuine `SimpleGraph` carriers in
`Papers/arxiv_2404_03066/`.

---

### 1. Section 2.2, Example 3 (`paper.tex:189–192`) — Arithmetic Typo

- **Source statement (`arXiv:2404.03066v1`)**: For $\mathscr{V} = \{u, v, w, z_1, z_2, z_3\}$ with
  route $\Omega = \{u, v, w\}$ and nonzero flows $f_{u,z_1} = 1$, $f_{z_2,v} = 2$, and
  $f_{w,z_3} = 3$, Example 3 writes $\nabla_\Omega = 2 - (1 + 1) = 0$.
- **Note**: With $f_{w,z_3} = 3$, the outgoing flow sum from $\{u, v, w\}$ is $1 + 3 = 4$,
  giving $\nabla_\Omega = 2 - (1 + 3) = -2$; the value $0$ corresponds to $f_{w,z_3} = 1$.
- **Lean formalization (`Basic.lean`)**: `routeTD_exampleThree` proves that the literal flow values
  evaluate to `-2`, and `routeTD_exampleThreeBalanced` proves that setting $f_{w,z_3} = 1$ yields
  `0`.

---

### 2. Section 2.3, Theorem 5, Eq. (8), & Appendix D (`paper.tex:223–233, 516–535`) — Higher-Order Constant Term Cancellation

- **Source proof note (`arXiv:2404.03066v1`)**: For $n \in \mathbb{Z}^+$, Appendix D Eqs. (26)–(27)
  (`paper.tex:530–534`) write
  $\frac{\partial^n(\nabla_u + \nabla_v)}{\partial \nabla_u^n} = 1 + \frac{\partial^n \nabla_v}{\partial \nabla_u^n}$
  and
  $\frac{\partial^n(\nabla_u + \nabla_v)}{\partial \nabla_v^n} = 1 + \frac{\partial^n \nabla_u}{\partial \nabla_v^n}$,
  and subtract the two equations to obtain Eq. (8) of Theorem 5.
- **Note**: For $n \ge 2$, the $n$-th derivative of the identity term $\nabla_u \mapsto \nabla_u$
  is $0$ rather than $1$. Because the spurious $1$ appears symmetrically in both equations and
  cancels upon subtraction, the conclusion of Theorem 5 (namely, Eq. (8)) remains true
  for every $n \ge 1$ under $C^n$ regularity of the coupling functions.
- **Lean formalization (`SpatialTemporal.lean`)**:
  `spatialDeriv_id_add` and `spatialDeriv_id_add_of_two_le` record the exact `(if n = 1 then 1 else 0)`
  identity derivative; `appendix_d_erratum_counterexample` refutes the `1 + ...` intermediate step
  at $n = 2$ for $h(s) = s^2$; and `spatialTD_dynamics` and `linkTD_spatialTD_dynamics` prove
  Theorem 5 for all $n \ge 1$.

---

### 3. Section 2.4, Theorem 8, Eq. (11), & Appendix E (`paper.tex:269–278, 536–632`) — Variance Drop and Sign in Temporal Rate Bound

- **Source statement (`arXiv:2404.03066v1`)**: For a node $u \in \mathscr{V}$ with
  $n = |\mathscr{N}_u|$, Eq. (11) of Theorem 8 (`paper.tex:272`) states
  $$-n^{-1}[\square_u \boxplus_u] \le \frac{\partial \nabla_u}{\partial t} \le n^{-1}[\square_u \boxplus_u].$$
- **Note**:
  1. In Appendix E (`paper.tex:559–624`), expanding the variance decomposition of
     $\sum_{z \in \mathscr{N}_u} (\partial \nabla_u / \partial \nabla_z)^2$ leads to an identity in
     which $\sum x_z^2$ cancels on both sides, and Eqs. (34)–(35) (`paper.tex:618–624`) replace
     $\sum_{z \in \mathscr{N}_u} x_z^2$ with $n^{-1}(\sum_{z \in \mathscr{N}_u} x_z)^2$. In fact,
     $\sum_{z \in \mathscr{N}_u} x_z^2 = n^{-1}(\sum_{z \in \mathscr{N}_u} x_z)^2 + \sum_{z \in \mathscr{N}_u}(x_z - \bar{x})^2 \ge n^{-1}(\sum_{z \in \mathscr{N}_u} x_z)^2$,
     so substituting $n^{-1}\square_u^2$ and $n^{-1}\boxplus_u^2$ into the Cauchy–Schwarz upper
     bound reverses the inequality direction whenever neighbor sensitivities and temporal rates vary
     across $\mathscr{N}_u$.
  2. Taking square roots of $(\partial_t \nabla_u)^2 \le (n^{-1}\square_u \boxplus_u)^2$ (Eq. (36),
     `paper.tex:627`) yields $|\partial_t \nabla_u| \le n^{-1}|\square_u \boxplus_u|$; the two-sided
     inequality without absolute values (Eq. (37), `paper.tex:631`) requires
     $\square_u \boxplus_u \ge 0$.
- **Lean formalization (`SpatialTemporal.lean`)**:
  - `thm_nttr_counterexample_nonuniform`: on the connected five-vertex path `pathFiveGraph`
    (`3 - 1 - 0 - 2 - 4`, $n = 2$), at $t = 1 > 0$, a smooth strictly positive, uniformly bounded
    link-flow family (`∀ s, IsPosLinkFlow pathFiveGraph (f s)` and
    `IsUniformlyBoundedFlow pathFiveGraph f`, verified via
    `exists_posLinkFlow_realizing_pathFive_coupling` for independent 2D neighbor variation
    $(\nabla_1, \nabla_2)$) realizes $\nabla_0 = 2\nabla_1 - \nabla_2$ with
    $\square_0 = 1 > 0$, $\boxplus_0 = 1 > 0$, and $\partial_t \nabla_0 = -4$, violating both
    $-1/2 \le -4 \le 1/2$ and $|-4| \le 1/2$.
  - `thm_nttr_counterexample_neg`: on the connected three-vertex star `exampleOneGraph` (`Fin 3`,
    $n = 2$), at $t = 1 > 0$, a smooth strictly positive, uniformly bounded link-flow family
    (`∀ s, IsPosLinkFlow exampleOneGraph (f s)`, `IsUniformlyBoundedFlow exampleOneGraph f`)
    satisfying global conservation $\nabla_0 = -(\nabla_1 + \nabla_2)$ (uniform spatial
    sensitivities $-1$, $\square_0 = -2$, $\boxplus_0 = 2$, so $\square_0 \boxplus_0 = -4 < 0$) has
    $-n^{-1}[\square_0 \boxplus_0] = 2 \not\le -2 = \partial_t \nabla_0$.
  - `nodeTD_temporal_cauchy_schwarz` proves the unconditional Cauchy–Schwarz bound, and
    `nodeTD_temporal_rate_uniform_spatial` / `nodeTD_temporal_rate_uniform_temporal` prove the
    paper's bound under uniform spatial sensitivities (or uniform neighbor temporal rates) and
    $0 \le \square_u \boxplus_u$.

---

### 4. Section 3, Proposition 4 & Appendix F (`paper.tex:291–300, 633–640`) — Sign of the Link-Node Spatial Derivative Difference

- **Source statement (`arXiv:2404.03066v1`)**: Proposition 4 (`paper.tex:295`) and Appendix F
  Eqs. (38)–(39) (`paper.tex:636–639`) rearrange Eq. (8) of Theorem 5 at $n = 1$ to
  express $\frac{\partial \nabla_u}{\partial \nabla_z}$ as
  $$\frac{\partial \nabla_z}{\partial \nabla_u} + \Bigl[\frac{\partial}{\partial \nabla_u} - \frac{\partial}{\partial \nabla_z}\Bigr]\nabla_{u,z}.$$
- **Note**: Theorem 5 at $n = 1$ (Appendix D, Eq. (25), `paper.tex:527`) gives
  $\bigl[\frac{\partial}{\partial \nabla_u} - \frac{\partial}{\partial \nabla_z}\bigr]\nabla_{u,z} = \frac{\partial \nabla_z}{\partial \nabla_u} - \frac{\partial \nabla_u}{\partial \nabla_z}$.
  Solving for $\frac{\partial \nabla_u}{\partial \nabla_z}$ requires flipping the sign of the bracket
  to
  $$\frac{\partial \nabla_u}{\partial \nabla_z} = \frac{\partial \nabla_z}{\partial \nabla_u} - \Bigl[\frac{\partial}{\partial \nabla_u} - \frac{\partial}{\partial \nabla_z}\Bigr]\nabla_{u,z} = \frac{\partial \nabla_z}{\partial \nabla_u} + \Bigl[\frac{\partial}{\partial \nabla_z} - \frac{\partial}{\partial \nabla_u}\Bigr]\nabla_{u,z},$$
  whereas the literal `+` expression in Proposition 4 and Appendix F evaluates to
  $2\frac{\partial \nabla_z}{\partial \nabla_u} - \frac{\partial \nabla_u}{\partial \nabla_z}$.
- **Lean formalization (`MaximalDistribution.lean`)**:
  - `equivSpatialTDRate`, `equivSpatialTDRate_eq_spatialTDRate`, `isMaximallyDistributed_iff_equiv`,
    and `linkTD_isMaximallyDistributed_iff_equiv` formalize and prove Proposition 4 with the
    sign-repaired link-node derivative difference
    $\frac{\partial \nabla_{u,z}}{\partial \nabla_z} - \frac{\partial \nabla_{u,z}}{\partial \nabla_u}$.
  - `prop_mtdc_literal_sign_counterexample` constructs smooth mutually inverse linear couplings
    $h_{0z}(s) = \frac{1}{2}s$, $h_{z0}(s) = 2s$ realized by strictly positive link flows
    (`∀ u z s, IsPosLinkFlow starFiveGraph (F u z s)`) on the connected five-vertex star
    `starFiveGraph` ($K_{1,4}$ on `Fin 5`), where $\square_u = 2$ for every $u$ satisfies
    `IsMaximallyDistributed`, yet the literal Proposition 4 ratio at $(0, 1)$ evaluates to
    $14 / (-1) = -14 \ne 1$.

---

### 5. Section 3, Theorem 11, Eq. (14), & Appendix H (`paper.tex:315–324, 644–646`) — Connectivity Hypothesis for Localization

- **Source statement (`arXiv:2404.03066v1`)**: Theorem 11 (specifically, Eq. (14), `paper.tex:318`)
  asserts that global maximal traffic distribution $\Delta_{u,v} = 1$ ($\forall u, v \in \mathscr{V}$)
  is equivalent to the localized neighborhood condition $\Delta_{u,v} = 1$
  ($\forall u \in \mathscr{V}, \forall v \in \mathscr{N}_u$).
- **Note**: Edge-local equality propagates only within connected components: on a
  disconnected network, distinct connected components can carry different positive spatial TD rates
  while satisfying $\Delta_{u,v} = 1$ on every edge.
- **Lean formalization (`MaximalDistribution.lean`)**:
  - `disconnected_local_not_global_counterexample`: on `disconnectedGraph` (`Fin 4` with disjoint
    edges $\{0, 1\}$ and $\{2, 3\}$), smooth linear couplings realize `spatialTDRate = ![1, 1, 2, 2]`,
    satisfying `IsLocallyMaximallyDistributed` while failing `IsMaximallyDistributed`
    ($\Delta_{0,2} = 1/2 \ne 1$).
  - `isMaximallyDistributed_iff_local_of_connected` (with `[Nontrivial V]` as the standard
    $\ge 2$-node network guard ensuring nonempty neighbor sets) and
    `isMaximallyDistributed_iff_local_of_adj_or_ne_zero` prove the equivalence for connected
    networks.

---

### 6. Section 4.1, Algorithm 1, Proposition 5, & Appendix I (`alg.pdf`, `paper.tex:386–392, 647–653`, Eq. (40)) — Full Matrix Powers vs. Row-Vector Reachability

- **Source statement (`arXiv:2404.03066v1`)**: Lines 5–7 of `alg.pdf` accumulate powers
  $\mathscr{A}^n$ while $\mathscr{A}^n_{uv} = 0$, and Proposition 5 / Appendix I state that the
  worst-case computational complexity of Algorithm 1 is $\mathcal{O}(n^3)$ for $n = |\mathscr{K}|$.
- **Note**: Materializing up to $n$ full $n \times n$ matrix powers $\mathscr{A}^k$ via
  standard $\mathcal{O}(n^3)$ matrix multiplication requires $\Theta(n^4)$ arithmetic operations in
  the worst case (diameter $\Theta(n)$). Propagating the single $1 \times n$ source reachability row
  vector $r_{k+1} = r_k \mathscr{A}$ takes $\mathcal{O}(n^2)$ operations per hop and $\mathcal{O}(n^3)$
  total operations across at most $n$ hops, matching Proposition 5. In addition, Line 10 of `alg.pdf`
  writes $\arg\min_{z \in \Omega} |\Delta_{z,y} - 1|\ (\forall y \in \mathscr{N}_z)$ without fixing
  the scalar aggregation across $y \in \mathscr{N}_z$.
- **Lean formalization (`Routing.lean`, `RoutingComplexity.lean`)**:
  - `nodeDiscrepancy` (sum over $y \in \mathscr{N}_z$, matching the $Y = \max_z |\mathscr{N}_z|$
    operation count in Appendix I, Eq. (40), `paper.tex:651`) and `maxNeighborDiscrepancy`
    ($\ell^\infty$ maximum) are both formalized, and `congestionAvoidingRouter` is proved correct
    for any node score `score : V → ℝ`.
  - `rowVectorRouterOps_isBigO_cube`, `appendixIOps_isBigO_cube`, and
    `routerOps_maxDegree_isBigO_cube` prove the $\mathcal{O}(n^3)$ bound under row-vector
    propagation, while `matrixPowerRouterOps_isTheta_fourth` and
    `not_matrixPowerRouterOps_isBigO_cube` prove that full matrix-power materialization is
    $\Theta(n^4)$ and not $\mathcal{O}(n^3)$.

---

### 7. Section 4.1, Theorem 14, Remark 15, & Appendix J (`paper.tex:393–411, 654–717`, Eqs. (16)–(17)) — Traffic-Matrix Weighting and Split-Ratio Cancellation

- **Source statement (`arXiv:2404.03066v1`)**: Eq. (16) of Theorem 14 (`paper.tex:396`) states
  $$\theta^{\mathscr{T}} = \frac{2\mathscr{E}}{\mathscr{H}}\Bigg[1 + \sum_{\substack{u \in \mathscr{K},\, v \in \mathscr{K}\setminus\{u\},\\ \rho \in \psi_{u,v}}} \alpha_\rho |\rho|\Big[\sum_{w \in \rho} \nabla_w\Big]^{-1} - |\psi_{u,v}|\Bigg]^{-1},$$
  where Eq. (17) of Remark 15 (`paper.tex:406`) specifies
  $0 \le \alpha_\rho < 1$.
- **Note**: In Appendix J (Eqs. (41)–(52), `paper.tex:657–716`), equating switch-capacity
  transient balance (Eq. (43), `paper.tex:668`)
  $\sum_{u \in \mathscr{K}} \Lambda_u^{\mathscr{T}} = 2\mathscr{E} - \theta^{\mathscr{T}} \sum_{u \ne v} \mathscr{T}_{uv}$
  with route-level transient traffic (Eq. (44), `paper.tex:673`, and Eq. (48),
  `paper.tex:690`)
  $\sum_{u \in \mathscr{K}} \Lambda_u^{\mathscr{T}} = \theta^{\mathscr{T}} \sum_{u \ne v} \mathscr{T}_{uv} \sum_{\rho \in \psi_{u,v}} \beta_\rho^{\mathscr{T}}(|\rho| - 1)$
  under normalized split ratios $\sum_{\rho \in \psi_{u,v}} \beta_\rho^{\mathscr{T}} = 1$
  (Eq. (47), `paper.tex:686`, writing $\beta_\rho^{\mathscr{T}} = \alpha_\rho (\sum_{w \in \rho} \nabla_w)^{-1}$
  with a missing outer summation over $\rho$ in the middle term) cancels the $-1$ hop terms against
  $+\sum_{u \ne v} \mathscr{T}_{uv}$ and yields the $\mathscr{T}_{uv}$-weighted denominator
  $$\theta^{\mathscr{T}} = \frac{2\mathscr{E}}{\sum_{u \in \mathscr{K}} \sum_{v \in \mathscr{K}\setminus\{u\}} \mathscr{T}_{uv} \sum_{\rho \in \psi_{u,v}} \alpha_\rho |\rho|\big(\sum_{w \in \rho} \nabla_w\big)^{-1}}$$
  (where $|\rho|$ in Eq. (44) counts route vertices if $|\rho| - 1$ counts transit switches, or
  $|\rho| + 1$ if $|\rho|$ counts edges). Dropping the $\mathscr{T}_{uv}$ weights inside the route
  sum, replacing $\sum_{u \ne v} \mathscr{T}_{uv} = |\mathscr{K}|\mathscr{H}$ by $\mathscr{H}$, and
  retaining $1 - |\psi_{u,v}|$ in Eq. (49) (`paper.tex:697`) and Eq. (16) produces values
  inconsistent with the conservation equations.
- **Lean formalization (`Throughput.lean`)**: `throughput_repaired` and
  `throughput_repaired_uniform` prove the exact closed-form identity for both uni-regular and
  bi-regular switch topologies, and `thm_throughput_literal_counterexample` constructs an explicit
  five-switch complete-graph witness (`⊤ : SimpleGraph (Fin 5)`, $\mathscr{E} = 10$,
  $\mathscr{H} = 4$, $(4^{-1} \cdot \mathscr{T}) \in \mathrm{doublyStochastic}\;\mathbb{R}\;(\mathrm{Fin}\;5)$)
  satisfying all standing assumptions simultaneously (`IsPosLinkFlow`, `IsAdmissibleSplitCoeff`
  with $\alpha_\rho \in \{1/5, 2/5, 4/5\} \subset [0, 1)$, genuine simple-path routes with
  strictly positive route TDs and normalized positive split ratios, strictly positive transient
  traffic $\Lambda_u > 0$, and strictly positive true throughput $\theta > 0$) while giving a counterexample to the
  literal Eq. (16) formula under both hop-count and vertex-cardinality conventions and all three
  scopes of $-|\psi_{u,v}|$.

## Source & Attribution

- **Title**: *Traffic Divergence Theory: An Analysis Formalism for Dynamic Networks*
- **Author(s)**: Matin Macktoobian, Zhan Shu, Qing Zhao
- **Copyright**: Copyright © 2024 Matin Macktoobian, Zhan Shu, Qing Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03066 (`arXiv:2404.03066v1`); DOI: https://doi.org/10.1109/ACCESS.2024.3383436; IEEE Access, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, examples, lemmas, propositions, theorems,
algorithmic routing specification, asymptotic complexity analysis, closed-form datacenter throughput
derivation, and ad-hoc robot communication planning optimization model of `arXiv:2404.03066v1`
inside `namespace Papers.arxiv_2404_03066`.

- **Canonical carriers**: Stated directly on Mathlib's `SimpleGraph V`, `SimpleGraph.adjMatrix`,
  `SimpleGraph.Walk` / `SimpleGraph.dist` / `SimpleGraph.Connected`, `iteratedDeriv`, `deriv`,
  `HasFDerivAt`, `Asymptotics.IsBigO` / `Asymptotics.IsTheta`, and `doublyStochastic`.
- **Statement discrepancies**: Where the literal wording of `arXiv:2404.03066v1` requires
  regularity, uniform-sensitivity, connectivity, row-vector propagation, or traffic-matrix weighting
  adjustments, we formalize both the amended theorem proved under standard Lean axioms and a
  compiling counterexample on genuine `SimpleGraph` carriers; see `## Formalization Notes`. Numerical NetworkX /
  Gekko simulation plots in Section 4 (`gap-jelly.pdf`, `gap-fatt.pdf`, `rad-jelly.pdf`,
  `rad-fatt.pdf`, `opt.pdf`) are empirical benchmarks illustrating the theoretical results.

## Module Overview

| Module | Contents (`arXiv:2404.03066v1`) |
|:--- |:--- |
| `Papers/arxiv_2404_03066/Basic.lean` | Section 2.1–2.2 & Appendices A–C: undirected `SimpleGraph V` model, `IsLinkFlow`, `IsPosLinkFlow`, `IsUniformlyBoundedFlow`, `avgLinkFlow`, Definitions 1–3 (`nodeTD`, `linkTD`, `routeTD`), Propositions 1–3 (`linkTD_eq_nodeTD_add`, `routeTD_eq_sum_nodeTD`, `isPath_routeTD_eq_sum_map`, `routeTD_triple_eq`), and Examples 1–3. |
| `Papers/arxiv_2404_03066/SpatialTemporal.lean` | Section 2.3–2.4 & Appendices D–E: Definition 4 (`spatialDeriv`, `spatialInvDeriv`), Theorem 5 (`spatialTD_dynamics`, `linkTD_spatialTD_dynamics`), Example 4 (`exampleFour_spatialTD_dynamics`), Definitions 6–7 (`spatialTDRate`, `temporalTDRate`), neighbor-local chain rule (`nodeTD_deriv_of_coupling`), Example 5 (`temporalTDRate_exampleFive`), and Theorem 8 (`nodeTD_temporal_cauchy_schwarz`, `nodeTD_temporal_rate_uniform_spatial`, `nodeTD_temporal_rate_uniform_temporal`, plus positive uniformly bounded flow counterexamples at `t = 1` on `pathFiveGraph` and `exampleOneGraph`). |
| `Papers/arxiv_2404_03066/MaximalDistribution.lean` | Section 3 & Appendices F–H: Definition 9 (`relTrafficRate`, `IsMaximallyDistributed`), Proposition 4 (`equivSpatialTDRate_eq_spatialTDRate`, `isMaximallyDistributed_iff_equiv`, `linkTD_isMaximallyDistributed_iff_equiv`, plus `starFiveGraph` counterexample `prop_mtdc_literal_sign_counterexample`), Lemma 10 (`symm_maximal_distribution`), Theorem 11 (`IsLocallyMaximallyDistributed`, `isMaximallyDistributed_iff_local_of_connected` plus `Fin 4` disconnected counterexample `disconnected_local_not_global_counterexample`), and Remarks 12–13 (`IsEpsilonDistributed`, `walk_relTrafficRate_bounds_of_epsilon`). |
| `Papers/arxiv_2404_03066/Routing.lean` | Section 4.1 (`alg.pdf`): `phaseOneHopCount` (`phaseOneHopCount_eq_dist`), `candidateSet` (`candidateSet_nonempty`, `mem_candidateSet_spec`), `nodeDiscrepancy`, `maxNeighborDiscrepancy`, `selectNextHop`, `congestionAvoidingRouter`, shortest simple path correctness (`congestionAvoidingRouter_isShortestPath`, `congestionAvoidingRouter_exists_isPath`), stepwise discrepancy optimality (`congestionAvoidingRouter_step_minimal`), and worked routing examples. |
| `Papers/arxiv_2404_03066/RoutingComplexity.lean` | Section 4.1 (Proposition 5) & Appendix I: `rowVectorRouterOps`, `appendixIOps`, `matrixPowerRouterOps`, `O(n^3)` row-vector complexity (`rowVectorRouterOps_isBigO_cube`, `routerOps_maxDegree_isBigO_cube`), and `Θ(n^4)` full matrix-power bound (`matrixPowerRouterOps_isTheta_fourth`, `not_matrixPowerRouterOps_isBigO_cube`). |
| `Papers/arxiv_2404_03066/Throughput.lean` | Section 4.1 (Theorem 14 & Remark 15), Section 4.2 (`topo.pdf`), & Appendix J: uni-regular and bi-regular switch port balances, doubly-stochastic hose-model off-diagonal sums, `splitRatio`, `IsAdmissibleSplitCoeff`, repaired throughput (`throughput_repaired`, `throughput_repaired_uniform`) with a `Fin 5` complete-graph counterexample (`thm_throughput_literal_counterexample`), 19-node `robotRingGraph`, and `IsPowerPlanFeasible` (`isPowerPlanFeasible_of_cauchy_schwarz`). |
