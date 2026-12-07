# Formalization of `arXiv:2403.00358v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A game-theoretic approach to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow equation*
- **Author(s)**: Kuniyasu Misu
- **Copyright**: Copyright © 2024 Kuniyasu Misu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00358v1 (`arXiv:2403.00358v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of every compiled definition, lemma, proposition,
theorem, corollary, and mathematical construction in
`0_main.tex` (`arXiv:2403.00358v1`, `2024-03-01`) inside
`namespace Papers.arxiv_2403_00358`, exported by [`Papers/arxiv_2403_00358.lean`](Papers/arxiv_2403_00358/).

## Formalized Scope, Open Expectations, and Formalization Notes

- **Direct proof of geometric uniqueness**: The remark at `0_main.tex:389–392` citing the
  unpublished preprint of Mercier for uniqueness of open and closed evolutions is proved
  directly via parabolic doubling estimates, Ishii-type comparison in `K_a`, and smooth
  sigmoidal rescaling (`ComparisonPrinciple.lean`, `RescalingInvariance.lean`,
  `EvolutionUniqueness.lean`), together with constructive existence via game convergence
  (`exists_open_and_closed_evolution` in `GameInitialAndConvergence.lean`).
- **Repaired minor source discrepancies**: Six compiled statements omit side conditions
  or carry formula discrepancies relative to their proofs and figures; each is documented
  in [Formalization Notes](#formalization-notes) (with genuine-carrier counterexamples for
  items 1–5 and repaired theorems for all six):
  1. `2 ≤ d` required in `lem_elgeom` (Lemma 3.1) and `thm_stick` (Theorem 3.7)
     (`lem_elgeom_d1_counterexample`).
  2. Endpoint exclusion radius `r > δ` required in `lem_ghose_repaired` (Lemma 4.9)
     (`lem_ghose_literal_counterexample`).
  3. Missing `1 / √2` shift factor in the Small Pac-Man `A^{int}` formula (Proposition 4.13)
     (`pacman_formula_literal_counterexample`, `pacman_interior_nuHull_eq`).
  4. Bounded interior diamond `squareDiamond R` vs. literal unbounded complement in Square Boxes
     (Proposition 4.16) (`prop_squareBoxes_exterior_counterexample`, `prop_squareBoxes`).
  5. Initial compatibility `ψMinus ≤ u0 ≤ ψPlus` in `lem_inigame` (Proposition A.11),
     `prop_gconv_gene` (Proposition A.3), and `prop_gconv_cor` (Proposition 1.1)
     (`lem_inigame_counterexample_without_compat`, `barU_zero_eq`, `underU_zero_eq`).
  6. Affine `a * t` reparametrization scaling in curve subdivision under `(A1)` in
     Proposition D.4 (`curveSubdivision_mem_A1`).
- **Heuristic expectations and qualitative discussion remarks**:
  - `0_main.tex:175–192` (Figure 1) states heuristic visual expectations for general
    initial/obstacle pairs prior to Theorem 3.2.
  - `0_main.tex:1210–1216` defines the bounded-curvature component connectivity graph `G = (V, E)`
    and conjectures a general `0 < ν` convergence analogue of Theorem 3.2. The graph
    `curvObstacleGraph` and its connectedness under `(A2)` (`curvObstacleGraph_connected_of_condA2`)
    are formalized in `TwoBallsAndCurvatureGraph.lean`; the conjectural evolution statement itself
    is left open as in the paper.
  - Non-theorem discussion remarks on level-set fattening (`0_main.tex:608–610`) and the
    hair-clip solution (`0_main.tex:787–789`) summarize background context rather than proved
    claims of the paper.
  - Commented-out `\begin{comment}...\end{comment}` blocks in `0_main.tex` (including the unused
    journal template at `0_main.tex:1307–1729`) and `%`-comments are outside the compiled
    paper, whereas all 20 figure `.tex` files in `arXiv:2403.00358v1` are compiled
    via `\input` inside `figure` environments.
- **Figure witnesses**: Concrete joint non-vacuity and TikZ-figure witnesses (including
  `fig:complex_obstacle`, `fig:complex_obstacle_gngn`, `fig:pacman`, `fig:twoball_limitshape`, and
  `fig:shikaku_waku`) are proved in `ExamplesNonvacuity.lean`.

## Module Map

- [`Papers/arxiv_2403_00358.lean`](Papers/arxiv_2403_00358/) — root barrel module exporting all 28 leaves below.
- [`Defs.lean`](Papers/arxiv_2403_00358/Defs.lean) — MCF operator envelopes (`mcfOp`, `mcfOpUpper`, `mcfOpLower`), viscosity solutions (`IsViscositySubsol`, `IsViscositySupersol`, `IsViscositySol`), `InKa`, `IsOpenEvolution`, `IsClosedEvolution`, `limsupSets`, `liminfSets`.
- [`SemijetBridge.lean`](Papers/arxiv_2403_00358/SemijetBridge.lean) — translation between `Defs.lean` test-function viscosity inequalities and `PaperLib` parabolic semijets.
- [`DoublingEstimates.lean`](Papers/arxiv_2403_00358/DoublingEstimates.lean) — parabolic Crandall–Ishii doubling matrix bounds and barrier comparison setup.
- [`ComparisonPrinciple.lean`](Papers/arxiv_2403_00358/ComparisonPrinciple.lean) — comparison principle `obstacle_comparison_Ka` and `obstacle_comparison_of_inKa` in `K_a`.
- [`RescalingInvariance.lean`](Papers/arxiv_2403_00358/RescalingInvariance.lean) — smooth sigmoidal rescaling `sigmoidRescale` and level-set invariance.
- [`EvolutionUniqueness.lean`](Papers/arxiv_2403_00358/EvolutionUniqueness.lean) — monotonicity, `D_t ⊆ E_t`, and geometric uniqueness `isOpenEvolution_unique` / `isClosedEvolution_unique`.
- [`GameDefs.lean`](Papers/arxiv_2403_00358/GameDefs.lean) — discrete optimal-stopping game value (`gameValueRounds`, `gameValue`), DPP, half-relaxed limits `barU`/`underU`, concentric strategies (`IsPaulConcentric`, `IsCarolConcentric`, `IsCarolRevConcentric`).
- [`RadialRecurrence.lean`](Papers/arxiv_2403_00358/RadialRecurrence.lean) — exact recurrence `T_op` / `revT_op`, monotonicity (Lemma 4.3), trajectories, and shortcut inequalities (Lemma 4.2).
- [`ExitTimes.lean`](Papers/arxiv_2403_00358/ExitTimes.lean) — radial exit counts (`exitTime`, `revExitTime`) and time bounds (Lemmas 4.4, 4.5, A.8, A.10).
- [`MovingCircles.lean`](Papers/arxiv_2403_00358/MovingCircles.lean) — moving-circle push strategies (`IsPushMovingCirclePaul`, `IsPushMovingCircleCarol`) and invariance (Lemma 4.7).
- [`KohnSerfatyLemma.lean`](Papers/arxiv_2403_00358/KohnSerfatyLemma.lean) — orthonormal eigenframe construction and discrete Taylor minimax lemma (Lemma A.6).
- [`GameConvergenceSemilimits.lean`](Papers/arxiv_2403_00358/GameConvergenceSemilimits.lean) — local boundedness, semicontinuity envelopes, and PDE viscosity sub-/supersolution properties (Propositions A.5, A.7).
- [`GameInitialAndConvergence.lean`](Papers/arxiv_2403_00358/GameInitialAndConvergence.lean) — initial-time limits (`barU_zero_eq`, `underU_zero_eq`, `lem_inigame`, counterexample), `prop_gconv_gene`, `prop_gconv_cor`, locally uniform convergence, and `exists_open_and_closed_evolution`.
- [`SetAndGraphProps.lean`](Papers/arxiv_2403_00358/SetAndGraphProps.lean) — tubular neighborhoods (Lemma B.1), Carathéodory two-point theorem (Lemma B.2, Proposition B.3), strict convexity from inball (`SatisfiesInballCondition`, Proposition B.4), graph edge-path theorem (Proposition C.2).
- [`SignedDistData.lean`](Papers/arxiv_2403_00358/SignedDistData.lean) — capped signed-distance plateau functions `signedDistPlateau` and Lipschitz/ball bounds.
- [`PolygonalAndCurveClass.lean`](Papers/arxiv_2403_00358/PolygonalAndCurveClass.lean) — polygonal connectedness equivalence (Proposition D.2), curve-class axioms `CurveClassCondition` / `ClosedCurveCondition` (`A1`, `A2`), and curve subdivision invariance `curveSubdivision_mem_A1` (Proposition D.4).
- [`CurveLoopExcision.lean`](Papers/arxiv_2403_00358/CurveLoopExcision.lean) — greedy loop-excision algorithm (`seqT`, `seqS`, `exists_greedy_exit`, `isJordanCurve_excisedCurve`).
- [`JordanSideSeparation.lean`](Papers/arxiv_2403_00358/JordanSideSeparation.lean) — segment/arc curve-class membership, Jordan inside/outside separation, and half-disk cap side dichotomies.
- [`JordanArcTrap.lean`](Papers/arxiv_2403_00358/JordanArcTrap.lean) — switching arc orientation so the bounded Jordan domain lies on the inward side of the concentric arc (`exists_jordan_arc_trap_for_concentric`).
- [`AsymptoticsNoForce.lean`](Papers/arxiv_2403_00358/AsymptoticsNoForce.lean) — Section 3 zero-force theorems (`lem_elgeom`, `lem_elgeom_d1_counterexample`, `obstacleGraph`, `thm_conv_general`, `thm_conv`, `cor_conv_connected`, `thm_stick`).
- [`CircleRemarks.lean`](Papers/arxiv_2403_00358/CircleRemarks.lean) — tangential non-control counterexample (`rem_carol_concentric_tangential_counterexample`) and circle shrinking/spreading remark (`rem_circle_shrink_and_spread`).
- [`TubeStrategy.lean`](Papers/arxiv_2403_00358/TubeStrategy.lean) — curvature-bounded curves `curveClassL`, `IsGammaTubeStrategy`, `lem_ghose_literal_counterexample`, and `lem_ghose_repaired`.
- [`PacmanGame.lean`](Papers/arxiv_2403_00358/PacmanGame.lean) — `nuHull`, condition `(A1)` (`CondA1`), `lem_0924`, `lem_1011`, Carol complement bound, `pacmanObstacle`, and Paul Pac-Man game-value bound.
- [`PacmanEvolution.lean`](Papers/arxiv_2403_00358/PacmanEvolution.lean) — `lem_gote1011`, exact interior hull `pacman_interior_nuHull_eq`, `pacman_formula_literal_counterexample`, and `prop_pacman`.
- [`TwoBallsGame.lean`](Papers/arxiv_2403_00358/TwoBallsGame.lean) — `twoBallsObstacle`, condition `(A2)` (`CondA2`), and Paul's game-value bound for two balls.
- [`TwoBallsAndCurvatureGraph.lean`](Papers/arxiv_2403_00358/TwoBallsAndCurvatureGraph.lean) — `prop_twoBalls`, bounded-curvature graph `curvObstacleGraph`, and `curvObstacleGraph_connected_of_condA2`.
- [`SquareBoxesGame.lean`](Papers/arxiv_2403_00358/SquareBoxesGame.lean) — `squareDiamond`, `squareBoxesLiteralExterior`, `squareBoxesAsymptotic`, `prop_squareBoxes_exterior_counterexample`, and `prop_squareBoxes`.
- [`ExamplesNonvacuity.lean`](Papers/arxiv_2403_00358/ExamplesNonvacuity.lean) — joint non-vacuity and figure witnesses (`thm_conv_general_nonvacuous`, `fig_complex_obstacle_gngn_disconnected`, `thm_stick_nonvacuous`, `prop_pacman_nonvacuous`, `prop_twoBalls_nonvacuous`, `prop_squareBoxes_nonvacuous`).

## Source Correspondence

| Source item (`0_main.tex`) | Lean declarations | Module |
|---|---|---|
| Proposition 1.1 (`L257–260`) | `prop_gconv_cor`, `barU_eq_underU_of_plateau` | [`GameInitialAndConvergence.lean`](Papers/arxiv_2403_00358/GameInitialAndConvergence.lean) |
| Definition 2.1 (`L333–357`) | `mcfOp`, `mcfOpUpper`, `mcfOpLower`, `IsViscositySubsol`, `IsViscositySupersol`, `IsViscositySol` | [`Defs.lean`](Papers/arxiv_2403_00358/Defs.lean) |
| Definition 2.2 (`L381–388`) | `InKa`, `IsOpenEvolution`, `IsClosedEvolution`, `limsupSets`, `liminfSets` | [`Defs.lean`](Papers/arxiv_2403_00358/Defs.lean) |
| Remark on uniqueness (`L389–392`, Mercier) | `obstacle_comparison_Ka`, `isOpenEvolution_mono`, `isOpenEvolution_subset_isClosedEvolution`, `isOpenEvolution_unique`, `isClosedEvolution_unique` | [`ComparisonPrinciple.lean`](Papers/arxiv_2403_00358/ComparisonPrinciple.lean), [`EvolutionUniqueness.lean`](Papers/arxiv_2403_00358/EvolutionUniqueness.lean) |
| Definition 2.5 (`L407–415`) & driving-force concentric strategies (`L832–841`, `L2100–2103`) | `IsPaulConcentric`, `IsCarolConcentric`, `IsCarolRevConcentric` | [`GameDefs.lean`](Papers/arxiv_2403_00358/GameDefs.lean) |
| Tangential non-control remark (`L448–450`) | `rem_carol_concentric_tangential_counterexample` | [`CircleRemarks.lean`](Papers/arxiv_2403_00358/CircleRemarks.lean) |
| Lemma 3.1 (`L457–472`) | `lem_elgeom`, `lem_elgeom_d1_counterexample` | [`AsymptoticsNoForce.lean`](Papers/arxiv_2403_00358/AsymptoticsNoForce.lean) |
| Connectivity graph & Theorem 3.2 (`L532–606`) | `ObstacleComponent`, `obstacleGraph`, `obstacleGraph_adj_iff`, `thm_conv_general` | [`AsymptoticsNoForce.lean`](Papers/arxiv_2403_00358/AsymptoticsNoForce.lean) |
| Corollaries 3.5 & 3.6 (`L612–615`; `L634–637`) | `thm_conv`, `cor_conv_connected` | [`AsymptoticsNoForce.lean`](Papers/arxiv_2403_00358/AsymptoticsNoForce.lean) |
| Inball condition (`L764–766`) & Theorem 3.7 (`L769–786`) | `SatisfiesInballCondition`, `thm_stick` | [`SetAndGraphProps.lean`](Papers/arxiv_2403_00358/SetAndGraphProps.lean), [`AsymptoticsNoForce.lean`](Papers/arxiv_2403_00358/AsymptoticsNoForce.lean) |
| Circle shrink/spread remark (`L822`) | `rem_circle_shrink_and_spread` | [`CircleRemarks.lean`](Papers/arxiv_2403_00358/CircleRemarks.lean) |
| Lemma 4.2 (`L848–884`) & Lemma 4.3 (`L889–898`) | `T_op`, `T_op_strictMono`, `T_op_half_twice_lt`, `concentric_carol_trajectory`, `concentric_paul_trajectory`, `T_op_sub_le`, `le_T_op_sub` | [`RadialRecurrence.lean`](Papers/arxiv_2403_00358/RadialRecurrence.lean) |
| Lemmas 4.4 & 4.5 (`L905–956`; `L958–974`) | `exitTime`, `lem_0815`, `lem_1109` | [`ExitTimes.lean`](Papers/arxiv_2403_00358/ExitTimes.lean) |
| Push by moving circle & Lemma 4.7 (`L976–1012`) | `IsPushMovingCirclePaul`, `IsPushMovingCircleCarol`, `lem_pmds_part1_paul`, `lem_pmds_part1_carol`, `lem_pmds_part2` | [`MovingCircles.lean`](Papers/arxiv_2403_00358/MovingCircles.lean) |
| Definition 4.8 (`L1015–1030`) & Lemma 4.9 (`L1032–1040`) | `HasBoundedCurvatureCurve`, `curveClassL`, `IsGammaTubeStrategy`, `lem_ghose_literal_counterexample`, `lem_ghose_repaired` | [`TubeStrategy.lean`](Papers/arxiv_2403_00358/TubeStrategy.lean) |
| Condition `(A1)` & Lemmas 4.10, 4.11, 4.12 (`L1051–1059`; `L1061–1077`; `L1078–1092`) | `nuHull`, `CondA1`, `lem_0924`, `lem_1011`, `lem_gote1011` | [`PacmanGame.lean`](Papers/arxiv_2403_00358/PacmanGame.lean), [`PacmanEvolution.lean`](Papers/arxiv_2403_00358/PacmanEvolution.lean) |
| Small Pac-Man & Proposition 4.13 (`L1095`, `L1105–1134`) | `pacmanObstacle`, `pacman_interior_nuHull_eq`, `pacman_formula_literal_counterexample`, `prop_pacman` | [`PacmanGame.lean`](Papers/arxiv_2403_00358/PacmanGame.lean), [`PacmanEvolution.lean`](Papers/arxiv_2403_00358/PacmanEvolution.lean) |
| Two small balls & Proposition 4.14 (`L1144–1209`) & graph remark (`L1210–1216`) | `twoBallsObstacle`, `CondA2`, `prop_twoBalls`, `curvObstacleGraph`, `curvObstacleGraph_connected_of_condA2` | [`TwoBallsGame.lean`](Papers/arxiv_2403_00358/TwoBallsGame.lean), [`TwoBallsAndCurvatureGraph.lean`](Papers/arxiv_2403_00358/TwoBallsAndCurvatureGraph.lean) |
| Square boxes & Proposition 4.16 (`L1232–1305`) | `squareDiamond`, `squareBoxesLiteralExterior`, `squareBoxesAsymptotic`, `prop_squareBoxes_exterior_counterexample`, `prop_squareBoxes` | [`SquareBoxesGame.lean`](Papers/arxiv_2403_00358/SquareBoxesGame.lean) |
| Proposition A.3 (`L1779–1782`) | `prop_gconv_gene`, `gameValue_tendstoUniformlyOn`, `exists_open_and_closed_evolution` | [`GameInitialAndConvergence.lean`](Papers/arxiv_2403_00358/GameInitialAndConvergence.lean) |
| Propositions A.5 & A.7 (`L1821–1951`; `L1969–2085`) & Lemma A.6 (`L1954–1968`) | `lem_kohn`, `underU_isViscositySupersol_pde`, `barU_isViscositySubsol_pde` | [`KohnSerfatyLemma.lean`](Papers/arxiv_2403_00358/KohnSerfatyLemma.lean), [`GameConvergenceSemilimits.lean`](Papers/arxiv_2403_00358/GameConvergenceSemilimits.lean) |
| Lemmas A.8 & A.10 (`L2087–2099`; `L2111–2119`) & Proposition A.11 (`L2120–2196`) | `lem_seqconti`, `revExitTime`, `lem_4`, `barU_zero_eq`, `underU_zero_eq`, `lem_inigame`, `lem_inigame_counterexample_without_compat` | [`ExitTimes.lean`](Papers/arxiv_2403_00358/ExitTimes.lean), [`GameInitialAndConvergence.lean`](Papers/arxiv_2403_00358/GameInitialAndConvergence.lean) |
| Appendix B (Lemmas B.1, B.2; Propositions B.3, B.4; `L2203–2243`) | `exists_thickening_subset_of_isCompact_isOpen`, `mem_convexHull_open_connected_fin2_iff`, `isOpen_convexHull`, `strictConvex_closure_of_inball` | [`SetAndGraphProps.lean`](Papers/arxiv_2403_00358/SetAndGraphProps.lean) |
| Appendix C (Proposition C.2; `L2252–2274`) | `exists_subgraph_path_containing_edges` | [`SetAndGraphProps.lean`](Papers/arxiv_2403_00358/SetAndGraphProps.lean) |
| Appendix D (Propositions D.2, D.4, D.6, D.7; `L2279–2378`) | `IsPolygonalLineConnected`, `open_connected_iff_polygonalLineConnected`, `CurveClassCondition`, `ClosedCurveCondition`, `curveSubdivision_mem_A1`, `exists_greedy_exit`, `isJordanCurve_excisedCurve`, `exists_jordan_arc_trap_for_concentric` | [`PolygonalAndCurveClass.lean`](Papers/arxiv_2403_00358/PolygonalAndCurveClass.lean), [`CurveLoopExcision.lean`](Papers/arxiv_2403_00358/CurveLoopExcision.lean), [`JordanSideSeparation.lean`](Papers/arxiv_2403_00358/JordanSideSeparation.lean), [`JordanArcTrap.lean`](Papers/arxiv_2403_00358/JordanArcTrap.lean) |
| TikZ figures & joint non-vacuity (`fig:complex_obstacle`, `fig:complex_obstacle_gngn`, `fig:pacman`, `fig:twoball_limitshape`, `fig:shikaku_waku`) | `thm_conv_general_nonvacuous`, `fig_complex_obstacle_gngn_disconnected`, `thm_stick_nonvacuous`, `prop_pacman_nonvacuous`, `prop_twoBalls_nonvacuous`, `prop_squareBoxes_nonvacuous` | [`ExamplesNonvacuity.lean`](Papers/arxiv_2403_00358/ExamplesNonvacuity.lean) |

## Formalization Notes

All source-line citations refer to the compiled LaTeX file
`0_main.tex` of Kuniyasu Misu, *"A game-theoretic approach to the
asymptotic behavior of solutions to an obstacle problem for the mean curvature flow equation"*
(`arXiv:2403.00358v1`, `2024-03-01`). All counterexample and repaired theorems below are proved
in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2403_00358`.

1. **Missing dimension hypothesis `2 ≤ d` in Lemma 3.1 (`0_main.tex:457-472`) and
   Theorem 3.7 (`0_main.tex:769-786`, `arXiv:2403.00358v1`)**
   - **Discrepancy**: Lemma 3.1 omits `2 ≤ d` from its hypotheses even though its
     proof (`0_main.tex:464`) defines `\tau = 2R(R + r)/(d - 1)`. Theorem 3.7 relies
     on the same radial escape estimate and explicitly notes at `0_main.tex:768` that `d = 2` is
     not needed, without stating `2 ≤ d`. When `d = 1`, the `(d - 1)`-dimensional orthogonal move
     space is zero-dimensional, so concentric evolutions remain stationary (`D_t = D_0` and
     `E_t = E_0` for all `t ≥ 0`), and neither the convex-hull upper bound nor sticking to `O_-`
     holds.
   - **Counterexample**: `Papers.arxiv_2403_00358.lem_elgeom_d1_counterexample`
     (`Papers/arxiv_2403_00358/AsymptoticsNoForce.lean`), constructed on `EuclideanSpace ℝ (Fin 1)`
     with `O_- = Metric.ball 0 1` and `D_0 = Metric.ball 0 2` (satisfying
     `SatisfiesInballCondition O_-`).
   - **Repair**: Both `Papers.arxiv_2403_00358.lem_elgeom` and
     `Papers.arxiv_2403_00358.thm_stick` (`Papers/arxiv_2403_00358/AsymptoticsNoForce.lean`)
     include the hypothesis `2 ≤ d` and establish the full conclusions.

2. **Sharpness of endpoint exclusion radius in Lemma 4.9 (`0_main.tex:1032-1040`,
   `arXiv:2403.00358v1`)**
   - **Discrepancy**: Lemma 4.9 asserts that if Paul uses a `Γ`-tube strategy
     (Definition 4.8) and `x_n ∈ B_δ(Γ) \ (B_δ(γ(0)) ∪ B_δ(γ(1)))`, then `x_{n+1} ∈ B_δ(Γ)`
     for sufficiently small `ε > 0`. However, points `x_n` close to `∂B_δ(γ(0))` whose projection
     onto `Γ` lies within distance `O(ε²)` of `γ(0)` can step tangentially beyond the endpoint
     `γ(0)` and exit `B_δ(Γ)` for arbitrarily small `ε > 0`. (In the paper's subsequent
     application in Proposition 4.14 (Two small balls) at `0_main.tex:1163, 1188`, `x_n` actually
     lies outside `B_{2δ}(endpoints)`, where `2δ > δ`.)
   - **Counterexample**: `Papers.arxiv_2403_00358.lem_ghose_literal_counterexample`
     (`Papers/arxiv_2403_00358/TubeStrategy.lean`), using `ν = 1`, `δ = 1/2`, the unit-speed
     segment `γ(t) = (2t - 1)e_1`, and every step size `ε ∈ (0, 1/3)`.
   - **Repair**: `Papers.arxiv_2403_00358.lem_ghose_repaired`
     (`Papers/arxiv_2403_00358/TubeStrategy.lean`) replaces the endpoint exclusion radius `δ` by
     any strictly larger radius `r > δ` (`x ∈ thickening δ Γ \ (ball (γ 0) r ∪ ball (γ 1) r)`),
     which preserves `thickening δ Γ` uniformly for sufficiently small `ε > 0`.

3. **Missing `1 / √2` factor in Proposition 4.13 (Small Pac-Man `A^{int}` formula, `0_main.tex:1095`,
   `arXiv:2403.00358v1`)**
   - **Discrepancy**: Line `0_main.tex:1095` displays
     `A^{int} = B_{R'}((0,0)) \setminus \{(p,q) \mid q \ge \sqrt{\nu^{-2}-p^2} + R' - \sqrt{\nu^{-2}-R'^2}\}`,
     omitting the factor `1 / √2` on `R'` in both shift terms (the upper corners of the Pac-Man
     sector `O_- = B_{R'}(0) \ {(p,q) | q ≥ |p|}` lie at `(±R'/√2, R'/√2)`, not at `(±R', R')`).
   - **Counterexample**: `Papers.arxiv_2403_00358.pacman_formula_literal_counterexample`
     (`Papers/arxiv_2403_00358/PacmanEvolution.lean`), showing at `ν = 1`, `R' = 1/2` that
     `x = (0, 9/20)` lies in the literal displayed set while
     `x ∉ nuHull 1 (pacmanObstacle (1 / 2))`.
   - **Repair**: `Papers.arxiv_2403_00358.pacman_interior_nuHull_eq`
     (`Papers/arxiv_2403_00358/PacmanEvolution.lean`) establishes the exact identity
     `interior (nuHull ν (pacmanObstacle R')) = Metric.ball 0 R' ∩ Metric.ball !₂[0, y_pac] ν⁻¹`
     with `y_pac = R' / Real.sqrt 2 - Real.sqrt ((ν⁻¹) ^ 2 - R' ^ 2 / 2)`, and
     `Papers.arxiv_2403_00358.prop_pacman` proves the full asymptotic evolution theorem for
     `A = nuHull ν (pacmanObstacle R')`.

4. **Sign/complement reversal in Proposition 4.16 (Square Boxes obstacle `O_+` definition, `0_main.tex:1232`,
   `arXiv:2403.00358v1`)**
   - **Discrepancy**: Line `0_main.tex:1232` defines
     `O_+ = \mathbb{R}^2 \setminus \{(p,q) \in \mathbb{R}^2 \mid |p| + |q| \le R\}` (the
     unbounded exterior of the closed diamond), whereas Figure 13, line
     `0_main.tex:1236` (`A = B_{ν⁻¹}((0,0))` for `R = √2 ν⁻¹` and `A = ∅` for `R < √2 ν⁻¹`),
     and the entire proof (`0_main.tex:1250-1305`) use the bounded interior rotated square
     `\{(p,q) \in \mathbb{R}^2 \mid |p| + |q| < R\}`.
   - **Counterexample**: `Papers.arxiv_2403_00358.prop_squareBoxes_exterior_counterexample`
     (`Papers/arxiv_2403_00358/SquareBoxesGame.lean`), proving at `ν = 1` that for the literal
     unbounded exterior `squareBoxesLiteralExterior`: (i) at `R = √2`, `squareBoxesAsymptotic 1`
     does not equal `Metric.ball 0 1`; and (ii) at `R = 1 < √2`, `squareBoxesAsymptotic 1` is
     nonempty yet fails to lie in `liminfSets D` for an explicit nonempty bounded open evolution `D`
     contained in `squareBoxesLiteralExterior 1`.
   - **Repair**: `Papers.arxiv_2403_00358.squareDiamond`,
     `squareBoxesAsymptotic_eq_ball_of_eq`, `squareBoxesAsymptotic_eq_empty_of_lt`,
     `closure_squareBoxesAsymptotic_eq_of_gt`, and `prop_squareBoxes`
     (`Papers/arxiv_2403_00358/SquareBoxesGame.lean`) prove all three regimes on the intended
     bounded diamond `squareDiamond R = {x | |x 0| + |x 1| < R}`.

5. **Omitted initial-obstacle compatibility `Ψ_- ≤ u_0 ≤ Ψ_+` in Propositions 1.1, A.3, and A.11
   (`0_main.tex:257-260`, `1779-1782`, `2120-2123`, `arXiv:2403.00358v1`)**
   - **Discrepancy**: The statements of Propositions 1.1, A.3, and A.11 omit the condition
     `Ψ_- ≤ u_0 ≤ Ψ_+`, which is used explicitly at `0_main.tex:2178` (`\Psi_+(x) \ge u_0(x)`).
     In general, stopping options clamp the value functions to `max (Ψ_- x) (u_0 x)` and
     `min (Ψ_+ x) (u_0 x)` at `t = 0`.
   - **Counterexample**: `Papers.arxiv_2403_00358.lem_inigame_counterexample_without_compat`
     (`Papers/arxiv_2403_00358/GameInitialAndConvergence.lean`), where constant Lipschitz obstacles
     `ψMinus ≡ 1`, `ψPlus ≡ 2`, continuous `u0 ≡ 0`, `f ≡ 0`, and `ν = 0` satisfy `ψMinus ≤ ψPlus`,
     yet `barU 0 ψMinus ψPlus u0 f 0 0 = 1 ≠ u0 0`.
   - **Repair**: `Papers.arxiv_2403_00358.barU_zero_eq` and `underU_zero_eq` characterize the
     exact initial limits without compatibility, while `lem_inigame`, `prop_gconv_gene`, and
     `prop_gconv_cor` (`Papers/arxiv_2403_00358/GameInitialAndConvergence.lean`) state and prove the
     results with `∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x`.

6. **Affine `a * t` scaling in curve subdivision under `(A1)` in Proposition D.4
   (`arXiv:2403.00358v1`)**
   - **Discrepancy**: The subdivision reparametrization in Proposition D.4 requires affine
     `a * t` scaling to map `[0, 1]` onto the subdivided parameter subintervals while preserving
     curve-class condition `(A1)`.
   - **Repair**: `Papers.arxiv_2403_00358.curveSubdivision_mem_A1`
     (`Papers/arxiv_2403_00358/PolygonalAndCurveClass.lean`) proves curve-subdivision invariance
     under `(A1)` with the repaired affine `a * t` scaling.
