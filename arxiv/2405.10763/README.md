# Integer Traffic Assignment Problem: Algorithms and Insights on Random Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rayan Harfouche, Giovanni Piccioli, and Lenka Zdeborová, *"Integer Traffic Assignment Problem: Algorithms and Insights on Random Graphs"* (`arXiv:2405.10763v1`, *Physical Review E* 111.1 (2025): 014316).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2405.10763v1`) of Rayan Harfouche, Giovanni Piccioli, and Lenka Zdeborová, *"Integer Traffic Assignment Problem: Algorithms and Insights on Random Graphs"*, together with compiling Lean 4 counterexamples on genuine carriers and the repaired formal statements.

---

### 1. Edge-Flow Uniqueness Requires Strict Convexity

- **Source location**: `arXiv:2405.10763v1`, Section 1.3.1, Theorem I.1 item 4 (`main.tex`, lines 217–224).
- **Note**: The theorem assumes only that the edge cost $\phi : \mathbb{R} \to \mathbb{R}$ is convex (together with the standing assumptions in Section 1.2 that $\phi$ is increasing and nonnegative, typically with $\phi(0) = 0$), and item 4 asserts that at optimality the edge flows $\{I_e\}_{e \in E}$ are unique. When $\phi$ is convex and strictly increasing on $[0, \infty)$ with $\phi(0) = 0$ — in particular for the linear cost $\phi(x) = x$ — any two feasible edge flows that route demand along distinct parallel paths of equal length attain the same total congestion energy $\sum_{e \in E} I_e$.
- **Lean counterexample**: `Papers.arxiv_2405_10763.tapOptimalEdgeFlow_nonunique_of_convex_counterexample` in [`Papers/arxiv_2405_10763/ConvexConcave.lean`](Papers/arxiv_2405_10763/ConvexConcave.lean). On the 4-cycle $G = C_4$ (`SimpleGraph.cycleGraph 4`) with linear cost $\phi(x) = x$ (satisfying `ConvexOn ℝ (Set.Ici 0) φ`, `StrictMonoOn φ (Set.Ici 0)`, and `φ 0 = 0`) and unit demand $D_{0,2} = 1$ between antipodal vertices $0$ and $2$ ($D_{xy} = 0$ otherwise), routing all demand along $0 - 1 - 2$ versus $0 - 3 - 2$ yields two distinct edge flows $I_1 \neq I_2$ ($I_1(\{0,1\}) = 1 \neq 0 = I_2(\{0,1\})$) that both attain the global minimum energy $2$.
- **Amended formal statements**: `Papers.arxiv_2405_10763.tapGlobalMin_edgeFlow_eqOn_of_strictConvex` and `Papers.arxiv_2405_10763.tapGlobalMin_edgeFlow_eq_of_strictConvex` in [`Papers/arxiv_2405_10763/ConvexConcave.lean`](Papers/arxiv_2405_10763/ConvexConcave.lean), which establish uniqueness of optimal TAP edge flows under `StrictConvexOn ℝ (Set.Ici 0) φ`.

---

### 2. Absence of Flow Splitting at Every Local Minimum Requires Strict Concavity

- **Source location**: `arXiv:2405.10763v1`, Section 1.3.2, Proposition I.3 and its proof (`main.tex`, lines 241–252).
- **Note**: The proposition assumes only that $\phi$ is concave and asserts that for every pair $(x, y)$ with $D_{xy} > 0$, at *every* TAP local minimum of $H$, all flow from $x$ to $y$ is routed through a single path ($R_{xy} = 1$). Its proof argues that $H(\mathbf{I}^\lambda)$ is concave on $\lambda \in [0, 1]$ and therefore can have local minima only at $\lambda \in \{0, 1\}$. However, a merely concave function on $[0, 1]$ can be constant, in which case every $\lambda \in (0, 1)$ is a global (and hence local) minimum.
- **Lean counterexample**: `Papers.arxiv_2405_10763.tapLocalMin_splitting_of_concave_counterexample` in [`Papers/arxiv_2405_10763/ConvexConcave.lean`](Papers/arxiv_2405_10763/ConvexConcave.lean). On $G = C_4$ (`SimpleGraph.cycleGraph 4`) with linear cost $\phi(x) = x$ (satisfying `ConcaveOn ℝ (Set.Ici 0) φ`, `StrictMonoOn φ (Set.Ici 0)`, and `φ 0 = 0`) and unit demand $D_{0,2} = 1$, splitting flow equally with $1/2$ along $0 - 1 - 2$ and $1/2$ along $0 - 3 - 2$ produces a TAP global (hence local) minimum of energy $2$ with `supportPathCount h 0 2 = 2`.
- **Amended formal statements**:
  - `Papers.arxiv_2405_10763.tapLocalMin_no_splitting_of_strictConcave` and `Papers.arxiv_2405_10763.tapLocalMin_existsUnique_pos_flow_of_strictConcave` in [`Papers/arxiv_2405_10763/ConvexConcave.lean`](Papers/arxiv_2405_10763/ConvexConcave.lean), proving $R_{xy} = 1$ at every TAP local minimum under `StrictConcaveOn ℝ (Set.Ici 0) φ`.
  - `Papers.arxiv_2405_10763.exists_singlePath_tapPathFlow_le_of_concave` and `Papers.arxiv_2405_10763.exists_itapGlobalMin_eq_tapGlobalMin_of_concave` in [`Papers/arxiv_2405_10763/ConvexConcave.lean`](Papers/arxiv_2405_10763/ConvexConcave.lean), proving that for *general* concave $\phi$ on $[0, \infty)$ (without strict concavity), every TAP path flow is dominated in energy by a single-path integer assignment, so TAP and ITAP still share a common global minimizer.

---

### 3. Missing Edge-Cost Exponential Factor in the Normalized BP Update

- **Source location**: `arXiv:2405.10763v1`, Appendix B, normalized $\tilde{z}$-update equation (`main.tex`, line 683).
- **Note**: Using the BP change of variables in Appendix B (`main.tex`, line 674),
  $$z^\nu_{i \to j} = \frac{\chi^\nu_{i \to j}(1, 0)}{\chi^\nu_{i \to j}(0, 0)}, \qquad \tilde{z}^\nu_{i \to j} = \frac{\chi^\nu_{i \to j}(0, 1)}{\chi^\nu_{i \to j}(0, 0)} e^{-\beta H^\nu_{ji}},$$
  and the unnormalized $\chi$-message equations in Appendix B (`main.tex`, lines 651–669), the ratio $\chi^\nu_{i \to j}(0, 1) / \chi^\nu_{i \to j}(0, 0)$ equals $\frac{\sum_{k \in \partial i \setminus j} \tilde{z}^\nu_{k \to i}}{1 + \sum_{k \neq l} z^\nu_{k \to i} \tilde{z}^\nu_{l \to i}}$ for internal nodes $i \notin \{s^\nu, e^\nu\}$ and $\frac{1}{\sum_{k \in \partial e^\nu \setminus j} z^\nu_{k \to e^\nu}}$ for the destination node $i = e^\nu$. Multiplying by $e^{-\beta H^\nu_{ji}}$ as required by the change of variables therefore introduces a factor $e^{-\beta H^\nu_{ji}}$ in *both* non-zero branches of $\tilde{z}^\nu_{i \to j}$:
  $$\tilde{z}^\nu_{i \to j} = \mathbb{I}(i \neq s^\nu)\mathbb{I}(i \neq e^\nu)\frac{e^{-\beta H^\nu_{ji}}\sum_{k \in \partial i \setminus j}\tilde{z}^\nu_{k \to i}}{1 + \sum_{\substack{k, l \in \partial i \setminus j \\ k \neq l}} z^\nu_{k \to i}\tilde{z}^\nu_{l \to i}} + \mathbb{I}(i = e^\nu)\frac{e^{-\beta H^\nu_{ji}}}{\sum_{k \in \partial e^\nu \setminus j} z^\nu_{k \to e^\nu}}.$$
  The printed $\tilde{z}$-update equation omits $e^{-\beta H^\nu_{ji}}$ from both branches, even though the zero-temperature limit $b^\nu_{i \to j} = -\frac{1}{\beta}\log \tilde{z}^\nu_{i \to j}$ in Eq. (10) includes $+H^\nu_{ji}$ in both branches.
- **Lean counterexample**: `Papers.arxiv_2405_10763.bpZTildeUpdate_printed_counterexample` in [`Papers/arxiv_2405_10763/GreedyAndCbp.lean`](Papers/arxiv_2405_10763/GreedyAndCbp.lean). On $G = C_4$ with $\beta = 1$, uniform edge weights $H \equiv 1$, $s = 0$, $t = 2$, and $\chi_{00} = \chi_{10} = \chi_{01} \equiv 1$, the exact $\chi$-update ratio yields $e^{-2}$ at the internal directed edge $(1, 2)$ and $e^{-1}$ at the target-incident directed edge $(2, 1)$, whereas the unadjusted formula evaluates to $e^{-1} \neq e^{-2}$ at $(1, 2)$ and $1 \neq e^{-1}$ at $(2, 1)$.
- **Amended formal statements**: `Papers.arxiv_2405_10763.bpZTildeUpdate` and `Papers.arxiv_2405_10763.bpZTildeUpdate_of_chi` in [`Papers/arxiv_2405_10763/GreedyAndCbp.lean`](Papers/arxiv_2405_10763/GreedyAndCbp.lean).

---

### 4. Sign of the Nonnegativity Multipliers in the TAP Lagrangian

- **Source location**: `arXiv:2405.10763v1`, Appendix H.1, Proposition H.1 (`main.tex`, lines 1147–1170).
- **Note**: In the proof of Wardrop's second principle (Proposition H.1), the TAP minimization Lagrangian is written with $+\sum_{x,y}\sum_{\pi \in \Pi_{xy}} \mu_{xy}^\pi h_{xy}^\pi$ for the inequality constraints $h_{xy}^\pi \ge 0$ with dual feasibility $\mu_{xy}^\pi \ge 0$ (line 1161) and complementary slackness $\mu_{xy}^\pi h_{xy}^\pi = 0$ (line 1162). Stationarity with respect to $h_{xy}^\pi$ (line 1154) is then printed as
  $$\sum_{e \in \pi} \phi'(I_e) + \lambda_{xy} + \mu_{xy}^\pi = 0.$$
  For an inactive path ($\mu_{xy}^\pi \ge 0$), this implies $\sum_{e \in \pi} \phi'(I_e) = -\lambda_{xy} - \mu_{xy}^\pi \le -\lambda_{xy}$, reversing the optimality inequality so that active paths have *maximal* rather than *minimal* marginal cost among $\pi \in \Pi_{xy}$. Subtracting the nonnegativity multiplier term ($-\sum_{x,y}\sum_{\pi \in \Pi_{xy}} \mu_{xy}^\pi h_{xy}^\pi$) yields stationarity $\sum_{e \in \pi} \phi'(I_e) + \lambda_{xy} - \mu_{xy}^\pi = 0$, so inactive paths satisfy $\sum_{e \in \pi} \phi'(I_e) = -\lambda_{xy} + \mu_{xy}^\pi \ge -\lambda_{xy}$ and first-order KKT stationarity alone is equivalent to Wardrop's second principle.
- **Lean counterexample**: `Papers.arxiv_2405_10763.tapKkt_printed_sign_counterexample` in [`Papers/arxiv_2405_10763/WardropKkt.lean`](Papers/arxiv_2405_10763/WardropKkt.lean). On the 3-cycle $G = C_3$ (`SimpleGraph.cycleGraph 3`) with $\phi(x) = x$ ($\phi'(x) = 1$) and unit demand $D_{0,2} = 1$, routing all flow along the 2-edge path $0 - 1 - 2$ (rather than the 1-edge path $0 - 2$) satisfies the printed KKT conditions for all $(x, y)$ and all simple paths $p \in \Pi_{xy}$ with $\lambda_{xy} = -2$ and $\mu_{xy}^p = 2 - \mathrm{length}(p) \ge 0$, yet violates both `SatisfiesTapKkt` and `IsTapLocalMin` (having energy $2 > 1$).
- **Amended formal statements**: `Papers.arxiv_2405_10763.SatisfiesTapKkt`, `Papers.arxiv_2405_10763.satisfiesTapKkt_iff_wardrop`, `Papers.arxiv_2405_10763.isTapGlobalMin_iff_kkt`, and `Papers.arxiv_2405_10763.wardrop_second_principle_iff_kkt` in [`Papers/arxiv_2405_10763/WardropKkt.lean`](Papers/arxiv_2405_10763/WardropKkt.lean).

## Source & Attribution

- **Title**: *Integer Traffic Assignment Problem: Algorithms and Insights on Random Graphs*
- **Authors**: Rayan Harfouche, Giovanni Piccioli, and Lenka Zdeborová
- **Copyright**: Copyright © 2024 Rayan Harfouche, Giovanni Piccioli, and Lenka Zdeborová (retained by the original authors under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2405.10763](https://arxiv.org/abs/2405.10763) (`arXiv:2405.10763v1`), published in *Physical Review E* 111.1 (2025): 014316, DOI [https://doi.org/10.1103/PhysRevE.111.014316](https://doi.org/10.1103/PhysRevE.111.014316)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is provided as-is without warranties or representations of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2405_10763.lean` and `Papers/arxiv_2405_10763/*.lean`) and companion documentation (`Papers/arxiv_2405_10763/README.md`) are an AI-generated formalization adapted from `arXiv:2405.10763v1`, translating its mathematical definitions, theorems, algorithms, and proofs into Lean 4 (with statement refinements and counterexamples documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Foundational assumptions**: All definitions, theorems, algorithms, and counterexamples are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Conditional thermodynamic limit theorem**: The convergence of the ensemble-averaged integer-path fraction $\mathbb{E}_{G, D}[F_{\mathrm{int}}] \to 1$ as $\eta \to \infty$ (`tendsto_expectedFracIntPaths_of_degeneracyLimitConjecture` and `tendsto_expectedFracIntPaths_limit_of_degeneracyLimitConjecture`) takes the paper's degeneracy-limit conjecture (`DegeneracyLimitConjecture`, Section 3.2) as an explicit hypothesis.
- **Out-of-scope empirical content**: Empirical Monte Carlo plots and real-world road-network benchmarks (Section 3 figures and Section 4.2) lie outside the scope of this formalization.
- **Statement discrepancies**: Four mathematical discrepancies in `arXiv:2405.10763v1` (edge-flow uniqueness under convexity, absence of path splitting under concavity, a missing edge-cost exponential factor in the normalized BP update, and the sign of the nonnegativity multipliers in the TAP Lagrangian) are amended in the formalization and accompanied by compiling Lean counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Appendix | Formalized Content | Lean Module |
|:--- |:--- |:--- |
| Umbrella export | Re-exports all nine formalization modules | [`Papers/arxiv_2405_10763.lean`](Papers/arxiv_2405_10763/) |
| Section 1.2 & Section 1.3 | Simple-path edge indicators, congestion energy `energy`, leave-one-out decomposition, joint and conditional SAW Gibbs measures, `TapPathFlow`, `ItapPathFlow`, path configurations, `IsTapLocalMin`, `IsTapGlobalMin`, `IsItapGlobalMin`, and `C_4` witness | [`Defs.lean`](Papers/arxiv_2405_10763/Defs.lean) |
| Section 1.3.1 & Section 1.3.2 | Convexity/concavity of `energy`, local-to-global equivalence and existence of TAP optima, edge-flow uniqueness under `StrictConvexOn` (plus `C_4` counterexample), path-flow non-uniqueness under `x^2`, single-path routing under `StrictConcaveOn` (plus `C_4` counterexample), and TAP = ITAP equality under general concavity | [`ConvexConcave.lean`](Papers/arxiv_2405_10763/ConvexConcave.lean) |
| Section 2.1–2.2 & Appendices A–B | Greedy single-path descent (`greedyAlgorithm_isSinglePathLocalMin`), bipartite factor graph acyclicity (`cbpFactorGraph_isAcyclic`), directed flow conservation, and finite-`β` BP variable change (`bpZUpdate_of_chi`, `bpZTildeUpdate_of_chi`, plus counterexample) | [`GreedyAndCbp.lean`](Papers/arxiv_2405_10763/GreedyAndCbp.lean) |
| Section 2.2 & Appendix B.1 | Zero-temperature min-sum CBP equations (`cbpUpdateA`, `cbpUpdateB`, `cbpDirectedMarginal`), shift invariances, and exact Yeung–Saad equivalence (`cbpUpdateB_target_eq_yeung_sub`, `yeungCbpUndirectedMarginal_eq_cbpDirectedMarginal`) | [`YeungCbp.lean`](Papers/arxiv_2405_10763/YeungCbp.lean) |
| Section 2.3 & Appendices C–D | Annealing schedule `annealingSchedule`, weighted SAW Gibbs measure, autoregressive SAW proposal (`sawProposalProb_eq_prod`, `sum_sawProposalProb_eq_one`), Metropolis–Hastings detailed balance and stationarity, high-`β` expansion and `β → ∞` limit, single-site and full-sweep Gibbs stationarity | [`SimulatedAnnealing.lean`](Papers/arxiv_2405_10763/SimulatedAnnealing.lean) |
| Section 2.4 & Appendix E | Frank–Wolfe linearized subproblem, two-phase step-size schedule, all-or-nothing shortest-path optimality, Frank–Wolfe lower bound `fwLowerBound_le_tapGlobalMin`, demand-grouped and commuter-level RITAP projections (`ritapProject`, `ritapGreedyProject`, `ritapGreedyConfig`), equivalence proof, and `C_4` witness | [`Ritap.lean`](Papers/arxiv_2405_10763/Ritap.lean) |
| Section 3.2, Appendices F.2, G.1 & H.1 | Scaling parameters `rhoParam` and `etaParam`, shortest-path baseline `H_SP`, BPR cost strict convexity and right derivative at `0`, Wardrop's second principle (`wardrop_second_principle`), KKT equivalence (`SatisfiesTapKkt`, `wardrop_second_principle_iff_kkt`), and `C_3` KKT sign counterexample | [`WardropKkt.lean`](Papers/arxiv_2405_10763/WardropKkt.lean) |
| Section 3.2 & Appendices H.2–H.4 | Maximum fractional flow bound and tightness (`max_noninteger_flow_le`, `exists_max_noninteger_flow_eq`), `F_int` bounds in terms of support cardinality and average degeneracy `K`, TAP energy lower bound `lower_bound_H_TAP`, `H_ITAP / H_TAP` energy ratio bound and limit, and power-law demand-scaling invariance | [`ScalingCore.lean`](Papers/arxiv_2405_10763/ScalingCore.lean) |
| Section 3.2 (Conjecture III.2) | Uniform `d`-regular random graph ensemble `rrgPMF`, i.i.d. uniform distinct-pair demand `randomDemandPMF`, ensemble-averaged `F_int` bounds (`expectedFracIntPaths_bounds`), `DegeneracyLimitConjecture`, and `𝔼[F_int] → 1` limit as `η → ∞` | [`ScalingAndWardrop.lean`](Papers/arxiv_2405_10763/ScalingAndWardrop.lean) |
