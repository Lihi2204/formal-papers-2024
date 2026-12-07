# Operator Splitting for Convex Constrained Markov Decision Processes (`arXiv:2412.14002`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors:** Panagiotis D. Grontas, Anastasios Tsiamis, John Lygeros
- **Title:** *Operator Splitting for Convex Constrained Markov Decision Processes*
- **Source:** `arXiv:2412.14002` (https://arxiv.org/abs/2412.14002)

All definitions, lemmas, propositions, algorithmic derivations, termination criteria, non-vacuity
witnesses, and counterexamples to minor source typos are proved in Lean 4 with zero `sorry`s and
solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

### Reusable `PaperLib` Modules

- `PaperLib/Optimization/FirstOrder/PolyhedralProjectedGradient.lean` — Projected gradient
  descent on least-squares objectives $\frac{1}{2}\|Ax - b\|^2$ over a convex polyhedron, with
  Q-linear objective and R-linear iterate convergence via the polyhedral error bound.
- `PaperLib/Optimization/FirstOrder/PolyhedralQuadraticPGD.lean` — Projected gradient descent on
  positive semidefinite quadratic objectives $\frac{1}{2}\langle Qx, x \rangle + \langle r, x \rangle$
  over a convex polyhedron, establishing Q-linear objective and R-linear iterate convergence.
- `PaperLib/Optimization/MonotoneOperator/ProxDouglasRachford.lean` — Exact and relaxed
  proximal Douglas–Rachford operators, proximal-reflection nonexpansiveness, two-point
  firm-nonexpansiveness and Fejér inequalities, KKT/fixed-point equivalence, finite-dimensional
  convergence with relaxation $\omega \in (0, 2)$ and summable inexactness, minimal displacement
  vector $v$, and strong hyperplane separation.
- `PaperLib/Optimization/MonotoneOperator/DouglasRachfordInfeasible.lean` — Asymptotic analysis
  of the proximal Douglas–Rachford algorithm for infeasible composite problems (compact $C_1$,
  closed convex $C_2$), proving $w_k - w_{k+1} \to v$, primal shadow asymptotic regularity
  $d_{k+1} - d_k \to 0$, minimum-distance limit points, and polyhedral best-approximation
  convergence onto $C_1 \cap (C_2 + v)$.

### Paper Modules (`Papers/arxiv_2412_14002/`)

- `Papers/arxiv_2412_14002.lean` — Umbrella re-exporting all paper modules.
- `Papers/arxiv_2412_14002/Basic.lean` — Infinite-horizon discounted tabular MDPs, occupancy
  polytope $\mathcal{D}$ (nonemptiness, compactness, convexity, polyhedrality), bidirectional
  policy–occupancy correspondence, convex-constrained MDPs under Standing Assumption 1, composite
  splitting $f + g$, and constraint Examples 1–4.
- `Papers/arxiv_2412_14002/Algorithm.lean` — Matrix/operator formulation ($\Xi$, $P$,
  $\gamma P - \Xi$), trivial nullspace (Lemma 1), positive definiteness and Cholesky factorization
  of $(\gamma P - \Xi)^\top(\gamma P - \Xi)$, regularized MDP Lagrangian and dual $\kappa(V, \varphi)$,
  coordinate maximizers, advantage decomposition, polyhedral projection dual QP, inner QRPI loop,
  and outer OS-CMDP algorithm (Algorithm 1, exact and relaxed variants).
- `Papers/arxiv_2412_14002/QrpiConvergence.lean` — Cyclic block coordinate ascent characterization,
  polyhedral quadratic projected-gradient reformulation of QRPI, strong duality and primal-dual
  existence, R-linear convergence of QRPI (Proposition 1), and a concrete witness.
- `Papers/arxiv_2412_14002/FeasibleConvergence.lean` — Feasible constraint qualification
  (Assumption 1), KKT optimality characterization, exact/relaxed/inexact convergence of OS-CMDP in
  the feasible regime (Proposition 2 and Section V extensions), plus non-degenerate witnesses for
  both branches of Assumption 1.
- `Papers/arxiv_2412_14002/InfeasibleConvergence.lean` — Minimal displacement vector $v$, governing
  sequence difference convergence (Proposition 3), strong hyperplane separation (Lemma 2), primal
  shadow asymptotic regularity, minimum-distance limit points, and polyhedral best-approximation
  convergence (Proposition 4), feasible and infeasible termination criteria, counterexamples to the
  minor typos in Eq. (16) and Eq. (19), and the Grid World CMDP model (Section VI.B) with feasible
  and infeasible witnesses.

## Formalization Map

| Source Item (`oscmdp_arxiv.tex`) | Lean Declaration (`Papers.arxiv_2412_14002.*`) |
| --- | --- |
| Sec. II.A: Tabular MDP & occupancy polytope $\mathcal{D}$ (L179–238) | `TabularMDP`, `occupancySet`, `occupancySet_isConvexPolyhedron`, `occupancySet_isCompact`, `policyOccupancy`, `occupancyPolicy`, `mem_occupancySet_iff_exists_policy`, `isMdpOptimalPolicy_iff_isMinOn_occupancySet` |
| Standing Assumption 1 (`stassumption:setc`, L253–255) | `ConstrainedMDP`, `IsCmdpOptimalOccupancy`, `exists_isCmdpOptimalOccupancy` |
| Example 1: Polytopic constraints (L263–270) | `polytopicConstraintSet`, `polytopicConstraintSet_isConvexPolyhedron` |
| Example 2: $\ell_p$-ball constraints (L273–280) | `lpBallConstraintSet`, `lpBallConstraintSet_isClosed`, `lpBallConstraintSet_convex` |
| Example 3: Entropy constraints (L282–285) | `entropyConstraintSet`, `entropyConstraintSet_isClosed`, `entropyConstraintSet_convex`, `unrepairedEntropyConstraintSet`, `not_convex_unrepairedEntropyConstraintSet` |
| Example 4: Robust cost constraints (L289–292) | `robustCostConstraintSet`, `robustCostConstraintSet_isClosed`, `robustCostConstraintSet_convex` |
| Sec. III: Composite splitting $f + g$ & DRA (L316–335) | `cmdpPrimalF`, `cmdpPrimalG`, `isProper_cmdpPrimalF`, `convex_epigraph_cmdpPrimalF`, `lowerSemicontinuous_cmdpPrimalF`, `isProper_cmdpPrimalG`, `convex_epigraph_cmdpPrimalG`, `lowerSemicontinuous_cmdpPrimalG` |
| Lemma 1 (`lemma:trivial_nullspace`, L1119–1121) & Cholesky (L813–814) | `trivial_nullspace_gammaP_sub_xi`, `bellmanMatOp_injective`, `posDef_bellmanNormalMat`, `exists_cholesky_bellmanNormalMat` |
| Sec. III.A–B: Regularized MDP dual $\kappa$, QRPI, polyhedral dual QP (L347–514) | `regMdpLagrangian`, `regMdpDualKappa`, `regMdpLagrangian_minimizer`, `regMdpDualKappa_weak_duality`, `regMdpVMaximizer_isMaxOn`, `regMdpPhiMaximizer_isMaxOn`, `regMdp_advantage_decomposition`, `proximalMap_cmdpPrimalF_of_dual_pair`, `polytopic_proj_from_dual_qp` |
| Algorithm 1 (`alg:os-cmdp`, L528–579) | `qrpiStep`, `qrpiIter`, `exactOsCmdpStep`, `exactOsCmdpIter`, `relaxedOsCmdpStep`, `relaxedOsCmdpIter`, `osCmdpStep`, `osCmdpStateIter`, `osCmdpPrimalIter`, `osCmdpProjIter`, `osCmdpDualIter` |
| Proposition 1 (`prop:qrpi_convergence`, L599–604) | `qrpi_block_coordinate_ascent`, `exists_regMdp_primal_dual_solution`, `prop_qrpi_convergence`, `qrpiConvergence_witness` |
| Assumption 1 (`assum:feasible_constraint_qualification`, L608–613) | `HasFeasibleConstraintQualification`, `caseI_witness`, `caseII_witness` |
| Proposition 2 (`prop:nominal_exact_convergence`, L619–624) & Sec. V extensions (L792–843) | `IsCmdpKKTPair`, `exists_isCmdpKKTPair_of_assumption1`, `prop_nominal_exact_convergence`, `prop_nominal_relaxed_convergence`, `prop_inexact_qrpi_convergence`, `prop_inexact_qrpi_iter_convergence_of_geometric_error` |
| Proposition 3 (`prop:infeasibility_governing_sequence`, L641–644) | `minimalDisplacementVec`, `minimalDisplacementVec_isMinOn`, `minimalDisplacementVec_eq_zero_iff`, `prop_infeasibility_governing_sequence` |
| Lemma 2 (`lemma:strongly_separating_hyperplane`, L1233–1240) | `strongly_separating_hyperplane`, `strongly_separating_hyperplane_exists_threshold` |
| Proposition 4 (`prop:primal_shadow_infeasibility_properties`, L669–684) | `prop_primal_shadow_sub_succ_tendsto_zero`, `prop_primal_shadow_clusterPt_argmin_dist`, `exists_clusterPt_primal_proj_shadow`, `prop_primal_shadow_polyhedral_best_approx` |
| Sec. IV.D: Termination criteria (L739–790) | `SatisfiesFeasibleTermination`, `eventually_feasibleTermination_of_tendsto`, `SatisfiesInfeasibleTermination`, `eventually_infeasibleTermination_of_disjoint` |
| Sec. VI.B: Grid World CMDP model (L969–1000) | `GridAction`, `GridWorldSpec`, `gridWorldMDP`, `gridWorldCMDP`, `gridWorldSample_feasible_witness`, `gridWorldSample_infeasible_witness` |

Section VI also presents numerical simulation benchmarks (Garnet MDPs and Grid World empirical
plots) and Appendix C–D compare finite-step inexact QRPI empirically against a primal-dual baseline;
these empirical experiments have no additional theorem claims beyond the Grid World CMDP model
formalized above.

## Formalization Notes

Three minor sign/quantifier discrepancies in the compiled source `oscmdp_arxiv.tex` (`arXiv:2412.14002`)
were identified during formalization; for each, both a concrete counterexample to the literal
formula and a proof of the sharp mathematical repair are formalized under standard Lean axioms:

1. **Example 3 — Shannon entropy constraint sign (`oscmdp_arxiv.tex:283`, `arXiv:2412.14002`):**
   The text writes $\mathcal{C} = \{ d \in \mathbb{R}^{SA} \mid \sum_{s,a} d(s,a)\log d(s,a) \ge \varepsilon \}$
   to promote exploratory high-entropy occupancy measures. Because $t \mapsto t \log t$ is convex on
   $[0, \infty)$, this superlevel set is not convex; `Papers.arxiv_2412_14002.not_convex_unrepairedEntropyConstraintSet`
   disproves convexity on `Fin 2 × Unit` for $\varepsilon = 0$ via the midpoint of the two standard
   basis vectors. The intended Shannon entropy lower-bound constraint
   $-\sum_{s,a} d(s,a)\log d(s,a) \ge \varepsilon$ (on $d \ge 0$) is formalized as
   `Papers.arxiv_2412_14002.entropyConstraintSet` and proved closed and convex in
   `Papers.arxiv_2412_14002.entropyConstraintSet_isClosed` and
   `Papers.arxiv_2412_14002.entropyConstraintSet_convex`.

2. **Proposition 4, Eq. (16) — minimal displacement translation sign (`oscmdp_arxiv.tex:679`, `arXiv:2412.14002`):**
   With $v := \arg\min_{\beta \in \mathcal{D} - \mathcal{C}} \|\beta\|$ (so $v = \bar{d} - \bar{z}$
   for closest points $\bar{d} \in \mathcal{D}$ and $\bar{z} \in \mathcal{C}$), the displayed
   constraint set in Eq. (16) is written $\mathcal{D} \cap (\mathcal{C} - v)$ rather than
   $\mathcal{D} \cap (\mathcal{C} + v)$ (whereas the appendix proof at `oscmdp_arxiv.tex:1301–1302`
   uses $\operatorname{dom} f \cap \operatorname{dom} g(\cdot - v) = \mathcal{D} \cap (\mathcal{C} + v)$).
   On the concrete infeasible polytopic CMDP `Papers.arxiv_2412_14002.infeasibleFinTwoCMDP`,
   `Papers.arxiv_2412_14002.literal_eq16_infeasibleFinTwoCMDP_inter_empty` proves that
   $\mathcal{D} \cap (\mathcal{C} - v) = \emptyset$, while
   `Papers.arxiv_2412_14002.prop_primal_shadow_polyhedral_best_approx` and
   `Papers.arxiv_2412_14002.repaired_eq16_infeasibleFinTwoCMDP_convergence` establish convergence
   to an optimal solution over $\mathcal{D} \cap (\mathcal{C} + v)$.

3. **Equation (19) — infeasible termination quantifier (`oscmdp_arxiv.tex:787`, `arXiv:2412.14002`):**
   The infeasible termination criterion requires
   $\max(C_i(d_k) - b_i, 0) > \varepsilon_{\mathrm{con}}(1 + |b_i|)$ for all $i = 1, \dots, n_c$
   (`∀ i`), whereas an infeasible instance need only violate at least one constraint (`∃ i`). On
   the two-constraint infeasible polytopic CMDP `Papers.arxiv_2412_14002.infeasibleTwoConstraintCMDP`,
   `Papers.arxiv_2412_14002.not_eventually_literal_infeasibleTermination_witness` proves that the
   literal `∀ i` criterion never holds for any $\varepsilon_{\mathrm{inf}}, \varepsilon_{\mathrm{con}} > 0$,
   while the repaired `∃ i` criterion `Papers.arxiv_2412_14002.SatisfiesInfeasibleTermination`
   holds eventually whenever $\varepsilon_{\mathrm{con}}$ is below the strict relative violation gap
   (`Papers.arxiv_2412_14002.eventually_infeasibleTermination_of_disjoint`).

Additionally, as a minor dimensional typo in Proposition 1 (`oscmdp_arxiv.tex:600`), the initial
dual occupancy $\varphi_0$ is written in $\mathbb{R}^S$ instead of $\mathbb{R}^{SA}$; consistent
with Eq. (8)–(11) and Algorithm 1, `Papers.arxiv_2412_14002.prop_qrpi_convergence` takes
$\varphi_0 \in \mathbb{R}^{SA}$.

## Source & Attribution

- **Title**: *Operator Splitting for Convex Constrained Markov Decision Processes*
- **Author(s)**: Panagiotis D. Grontas, Anastasios Tsiamis, John Lygeros
- **Copyright**: Copyright © 2024 Panagiotis D. Grontas, Anastasios Tsiamis, John Lygeros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.14002 (`arXiv:2412.14002v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
