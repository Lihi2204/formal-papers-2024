# Exact Minimum Weight Spanners via Column Generation (`arXiv:2406.19164v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the path-based column generation ILP `(PB)`, the arc-based multicommodity flow ILP `(AB)`, preprocessing and pricing soundness results, and polyhedral LP-relaxation comparisons for the Minimum Weight Spanner Problem (`MWSP`), **verified under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound` — no custom axioms or unproved conjectures).

## Formalization Notes

The notes below record three mathematical discrepancies observed in the compiled source `paper.tex` (`arXiv:2406.19164v1`), together with compiling Lean counterexamples under all standing assumptions of the paper and the amended statements proved in this formalization.

---

### 1. Reversed Dual Inequality and Reduced Cost in `(PB-D)` (`paper.tex:258, 265`)

- **Source location**: Section 2, equation `(PB-D)` (`paper.tex:258`) and reduced-cost definition (`paper.tex:265`).
- **Source statement**: For dual variables $\sigma_{uv} \ge 0$ and $\pi^{uv}_e \ge 0$ satisfying $\sum_{\{u,v\} \in K} \pi^{uv}_e \le w_e$, the printed dual constraint reads
  $$\sum_{e \in P} \pi^{uv}_e \le \sigma_{uv} \qquad \forall P \in \mathcal{P}_{uv},\; \forall \{u,v\} \in K,$$
  and the reduced cost is defined as $r^\pi_\sigma(P) := \sigma_{uv} - \sum_{e \in P} \pi^{uv}_e$.
- **Note**: Because `(PB)` is a minimization LP with covering constraint $\sum_{P \in \mathcal{P}_{uv}} y_P \ge 1$ and packing constraint $x_e - \sum_{P \in \mathcal{P}_{uv} : e \in P} y_P \ge 0$, its dual is a maximization problem $\max \sum_{\{u,v\} \in K} \sigma_{uv}$ whose path constraints require $\sigma_{uv} \le \sum_{e \in P} \pi^{uv}_e$ (with reduced cost $\sum_{e \in P} \pi^{uv}_e - \sigma_{uv}$), as indeed used implicitly in the paper's subsequent pricing description (`paper.tex:267–269, 279–280, 354–357`). Under the literally printed inequality $\sum_{e \in P} \pi^{uv}_e \le \sigma_{uv}$, choosing $\pi \equiv 0$ and $\sigma_{uv} = 2$ makes weak duality fail even on the single-edge graph $K_2$ with unit weights and $\alpha = 1$: the primal optimum is $1$, whereas the dual objective is $2 > 1$ with strictly positive reduced cost $2 > 0$.
- **Lean counterexample**: `Papers.arxiv_2406_19164.pb_dual_literal_violates_weak_duality` (`Papers/arxiv_2406_19164/GapExamples.lean`).
- **Repair formalized**: `IsPBDualFeasible`, `IsRMPDualFeasible`, and `reducedCost` in `Papers/arxiv_2406_19164/PathFormulation.lean` use $\sigma_k \le \sum_{e \in P} \pi^k_e$ and $(\sum_{e \in P} \pi^k_e) - \sigma_k$, establishing weak duality (`pb_weak_duality`), RMP stopping optimality (`isPBFractionalOptimal_of_rmp`), B&B pruning (`pb_branch_zero_edge_pruning`), and $\mu$-CSP call pruning (`muCSP_pruning_sound`).

---

### 2. `(PB)` LP Optimum on the Unweighted $4$-Cycle at $\alpha = 2$ (`paper.tex:406`)

- **Source location**: Section 4 (`paper.tex:406`).
- **Source statement**: The text states that without fixing unreachable variables on the unweighted $4$-cycle $C_4$ at stretch factor $\alpha = 2$, "(AB) yields an LP-solution with all $x_e = 0.5$ (yielding a dual bound of $2$), while (PB) gives the optimum value of $3$."
- **Note**: Because $C_4$ is triangle-free, no adjacent pair $\{u,v\} \in E(C_4)$ admits a $u$–$v$ walk of length $2$. Every simple $u$–$v$ path of length at most $\alpha \cdot d_{C_4}(u,v) = 2 \cdot 1 = 2$ is therefore the single edge $\{u,v\}$ itself ($\mathcal{P}_{\{u,v\}} = \{\{\{u,v\}\}\}$). Consequently, every fractional `(PB)` solution forces $y_{\{u,v\},\{\{u,v\}\}} = 1$ and $x_{\{u,v\}} = 1$ on all four edges of $C_4$, giving a `(PB)` LP (and ILP) optimal value of $4$, rather than $3$.
- **Lean counterexample and verification**: `Papers.arxiv_2406_19164.c4_ab_unfixed_feasible_two` (verifying unfixed `(AB)` achieves $2$ via $x \equiv 1/2$), `Papers.arxiv_2406_19164.c4_pbPairPaths_singleton` (showing $\mathcal{P}_k = \{\{k\}\}$ for all $k \in E(C_4)$), and `Papers.arxiv_2406_19164.c4_pb_opt_eq_four_ne_three` (proving `(PB)` optimum equals $4 \ne 3$ for any reachable $K \supseteq E(C_4)$) in `Papers/arxiv_2406_19164/GapExamples.lean`.
- **Repair formalized**: The strict gap $(AB) = 2 < 4 = (PB)$ on $C_4$ at $\alpha = 2$ without unreachable variable fixing holds with exact `(PB)` optimum $4$.

---

### 3. Unreachable Variable Fixing and `(AB)` Witness on Subdivided $K_5$ in Theorem 1 (`paper.tex:413–414`)

- **Source location**: Section 4, proof of Theorem 1 (`paper.tex:413–414`).
- **Source statement**: For unweighted subdivided $K_5$ (with $10$-cycle $C$ and $5$ chords $E \setminus C$) at $\alpha = 5$, the proof claims that *"For any pair of nodes $u \neq v$, every edge $e \in C$ lies on a $u$-$v$-path of length at most $5$, and thus no flow variables can be fixed. Setting $x_e = 0.5$ for all $e \in C$, and $x_e = 0$ otherwise, allows a fractional LP-solution for (AB) of weight $5$."*
- **Note**: Two issues arise in this paragraph:
  1. Unreachable variable fixing (`paper.tex:391`) inspects *directed* arcs $(i, j)$ via $d_G(u, i) + 1 + d_G(j, v) > 5 \cdot d_G(u, v)$, not merely undirected membership on a path of length $\le 5$. For the terminal pair $k = \{0, 5\}$ ($d_G(0, 5) = 1$) and the cycle edge $\{4, 8\} \in C$, the directed arc $(4, 8)$ (or $(8, 4)$ when oriented $5 \to 0$) satisfies $d_G(0, 4) + 1 + d_G(8, 5) = 2 + 1 + 3 = 6 > 5$, so its flow variable $f^{0,5}_{(4,8)}$ is fixed to $0$ (whereas no *mandatory* arc variable can be fixed).
  2. With $x_e = 0$ for all chord edges $e \in E \setminus C$ and $x_e = 1/2$ on $C$, all chord arc flows vanish for commodity $k = \{0, 5\}$. When $(s(0,5)).\mathrm{out} = (0, 5)$ (and dually with signs reversed when $(5, 0)$), we have $f^{0,5}_{(4,8)} = 0$ and summing Kirchhoff flow conservation over $S = \{0, 9, 4\}$ cancels internal edges $\{0,9\}, \{9,4\}$ and chord edges, leaving
     $$(f^{0,5}_{(0,5)} - f^{0,5}_{(5,0)}) + (f^{0,5}_{(4,8)} - f^{0,5}_{(8,4)}) = 1.$$
     Since $f^{0,5}_{(4,8)} = 0$, $f^{0,5}_{(8,4)} \ge 0$, $f^{0,5}_{(5,0)} \ge 0$, and $f^{0,5}_{(0,5)} \le x_{\{0,5\}} = 1/2$, the left-hand side is at most $1/2 < 1$, a contradiction. Thus $x_C = 1/2, x_{E \setminus C} = 0$ is feasible for *unfixed* `(AB)`, but **infeasible** once unreachable variable fixing is applied.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_19164.subdividedK5_no_mandatory_dirs` (`Papers/arxiv_2406_19164/SubdividedK5.lean`) confirms no mandatory directed arcs exist at $\alpha = 5$.
  - `Papers.arxiv_2406_19164.subdividedK5_paper_assignment_unfixed_feasible_five` confirms $x_C = 1/2, x_{E \setminus C} = 0$ is feasible with weight $5$ for unfixed `(AB)`.
  - `Papers.arxiv_2406_19164.subdividedK5_exists_unreachable_cycle_arc` and `Papers.arxiv_2406_19164.subdividedK5_paper_assignment_infeasible_under_fixing` (`Papers/arxiv_2406_19164/GapExamples.lean`) verify that $\{4,8\}$ gives an unreachable directed arc for $\{0,5\}$ and rule out any fixed `(AB)` solution with $x_C = 1/2, x_{E \setminus C} = 0$.
- **Repair formalized**: Theorem 1 remains true on the identical graph `subdividedK5` at $\alpha = 5$ even with **both** unreachable and mandatory variable fixing enforced (`IsABUnreachableFixed` and `IsABMandatoryFixed`), using the $D_5$-symmetric edge assignment `xRep` with $x_e = 1/2$ on $C$ and $x_e = 1/8$ on $E \setminus C$ of total weight $45/8 = 5.625$:
  - `Papers.arxiv_2406_19164.subdividedK5_ab_repaired_feasible` and `xRep_pbObjective` establish `(AB_fixed)` feasibility at objective $45/8$.
  - `Papers.arxiv_2406_19164.subdividedK5_pb_gt_five_primal` preserves the paper's primal lower bound `(PB) > 5`, while `Papers.arxiv_2406_19164.subdividedK5_pb_ge_35_div_6` proves the sharper dual lower bound $35/6 \approx 5.833 \le \mathrm{OPT}_{\mathrm{LP}}(\mathrm{PB})$ via an explicit $D_5$-invariant dual certificate.
  - `Papers.arxiv_2406_19164.subdividedK5_ab_lp_lt_pb_lp` and `Papers.arxiv_2406_19164.ab_lp_strictly_weaker_than_pb_lp` prove the strict separation $\mathrm{OPT}_{\mathrm{LP}}(\mathrm{AB}_{\mathrm{fixed}}) \le 45/8 < 35/6 \le \mathrm{OPT}_{\mathrm{LP}}(\mathrm{PB})$ for both $K = E$ and $K = \binom{V}{2}$.

## Source & Attribution

- **Title**: *Exact Minimum Weight Spanners via Column Generation*
- **Author(s)**: Fritz Bökler, Markus Chimani, Henning Jasper, Mirko H. Wagner
- **Copyright**: `\Copyright{Fritz Bökler, Markus Chimani, Henning Jasper and Mirko H. Wagner}`
- **Source**: https://arxiv.org/abs/2406.19164 (`arXiv:2406.19164v1`); arXiv cs.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, formulations, and theoretical claims in Sections 1–4 of `paper.tex` (`arXiv:2406.19164v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), inside `namespace Papers.arxiv_2406_19164` on canonical `SimpleGraph` and weighted spanner carriers:

- **Formulations and exactness**: Integer linear programs `(PB)` (`IsPBIntegralFeasible`) and `(AB)` (`IsABIntegralFeasible`) with strengthened outflow constraint `≤ 1_{i ≠ v}`, exact bijective correspondence with weighted multiplicative `α`-spanners (`SimpleGraph.IsWeightedMultSpanner`), and equivalence between `K = E` (`adjTerminalPairs G`) and `K = \binom{V}{2}` (`allTerminalPairs V`) on preconnected finite graphs (`pb_adjTerminalPairs_eq_allTerminalPairs`, `ab_adjTerminalPairs_eq_allTerminalPairs`).
- **Column generation, preprocessing, and pricing**: Restricted Master Problem (`IsRMPPrimalFeasible`), corrected dual `(PB-D)` (`IsPBDualFeasible`), weak duality (`pb_weak_duality`), stopping criterion (`isPBFractionalOptimal_of_rmp`), branch-and-bound zero-edge pruning (`pb_branch_zero_edge_pruning`, `pb_branch_zero_edge_forces_path_zero`), heuristic and `1`-SP initializations (`heuristicInit_feasible_and_upperBound`, `kSP1Init_feasible`), metrication invariance (`pb_opt_metricize_eq`, `ab_opt_metricize_eq`), mandatory and unreachable variable fixing (`pb_mandatory_var_fixing`, `ab_unreachable_fixing_sound`, `ab_mandatory_var_fixing`), and Pareto-front / `\mu`-CSP pricing pruning soundness (`exists_inParetoFront_le_reducedCost`, `muCSP_pruning_sound`).
- **Polyhedral comparison and `α = 2` equivalence**: Path-to-arc projection preserving `x` with both unreachable and mandatory variable fixing (`isABFractionalFeasible_of_isPBFractionalFeasible`, `isABFractionalFeasible_with_fixing_of_isPBFractionalFeasible`, `ab_both_fixed_opt_le_pb_opt`), and unweighted `α = 2` LP-relaxation equivalence `(AB_fixed) = (PB)` across `K = E`, arbitrary reachable `K ⊇ E`, and `K = \binom{V}{2}` (`isPBFractionalFeasible_of_isABFractionalFeasible_two`, `ab_fixed_opt_eq_pb_opt_two_of_subset`, `ab_fixed_opt_eq_pb_opt_two_allTerminalPairs`).
- **Strict LP separation (`Theorem 1`) and verified counterexamples**: Strict separation `(AB_fixed) ≤ 45/8 < 35/6 ≤ (PB)` on `subdividedK5` at `α = 5` for both `K = E` and `K = \binom{V}{2}` (`subdividedK5_ab_lp_lt_pb_lp`, `ab_lp_strictly_weaker_than_pb_lp`), alongside verified counterexamples and repairs for three minor discrepancies in the compiled source (see `## Formalization Notes`).

**Out of mathematical theorem scope**: Section 5 and the Appendix consist of experimental runtime/gap studies (`ER`, `WM`, `CMP`, `SteinLib`, `Road`, `Bundling`) comparing C++ implementations (`SCIP`/`CPLEX`/`OGDF`) and `Basic Greedy` heuristic gaps, plus cited literature NP-hardness remarks (`Garey1979`, `CAI1994187`, `bokler2017`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2406_19164.lean` | Umbrella module exporting all seven paper modules |
| `Papers/arxiv_2406_19164/PathFormulation.lean` | `(PB)` ILP/LP, RMP, dual `(PB-D)`, duality, pruning, metrication, Pareto/pricing soundness |
| `Papers/arxiv_2406_19164/ArcFormulation.lean` | `(AB)` multicommodity flow ILP/LP, fixing rules, orientation & isomorphism symmetry |
| `Papers/arxiv_2406_19164/PolyhedralComparison.lean` | `(PB) ≥ (AB)` LP domination (with fixing), `(AB)` metrication, `α = 2` equivalence on `K = E` |
| `Papers/arxiv_2406_19164/TwoSpannerEquivalence.lean` | Unweighted `α = 2` `(AB_fixed) = (PB)` LP equivalence for general reachable `K ⊇ E` and `\binom{V}{2}` |
| `Papers/arxiv_2406_19164/SubdividedK5.lean` | 10-vertex subdivided `K_5` graph, exact distances, `D_5` symmetries, non-mandatory arcs |
| `Papers/arxiv_2406_19164/GapExamples.lean` | Concrete counterexamples (`K_2` dual, `C_4` at `α = 2`, unfixed vs fixed `subdividedK5`) |
| `Papers/arxiv_2406_19164/PolyhedralGap.lean` | Theorem 1 strict separation `45/8 < 35/6` on `subdividedK5` (`K = E` and `\binom{V}{2}`) |
| `## Formalization Notes` | Formalization notes and verified counterexamples for three source discrepancies |

## Reusable Library Infrastructure

Paper-independent weighted spanner and metrication definitions and theorems live in `PaperLib.Combinatorics.SimpleGraph.Spanner.Weighted` (`SimpleGraph.IsWeightedMultSpanner`, `SimpleGraph.isWeightedMultSpanner_iff_forall_adj`, `SimpleGraph.IsMinWeightSpanner`, `SimpleGraph.metricize`, `SimpleGraph.weightedDist_metricize_eq`, `SimpleGraph.isMinWeightSpanner_metricize_iff`), built on `Mathlib.Combinatorics.SimpleGraph.*`, `PaperLib.Combinatorics.SimpleGraph.Spanner.Basic`, `PaperLib.Combinatorics.PlanarExtremal.EdgeWeights` (`SimpleGraph.totalEdgeWeight`), and `PaperLib.Combinatorics.WeightedGraph.*`.
