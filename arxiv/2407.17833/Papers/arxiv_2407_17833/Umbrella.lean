module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Halser, Elisabeth Finhold, Neele
   Leithäuser, Tobias Seidel, Karl-Heinz Küfer, "Multicriteria Adjustable Regret Robust
   Optimization for Building Energy Supply Design", arXiv:2407.17833,
   https://arxiv.org/abs/2407.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17833.Model
public import Papers.arxiv_2407_17833.Monotonicity
public import Papers.arxiv_2407_17833.Algorithm
public import Papers.arxiv_2407_17833.Convergence
public import Papers.arxiv_2407_17833.EnergyPlant
public import Papers.arxiv_2407_17833.EnergyEmbedding
public import Papers.arxiv_2407_17833.SamplePlant
public import Papers.arxiv_2407_17833.CoupledRegretInstance
public import Papers.arxiv_2407_17833.ErrataCounterexamples

/-!
# Multicriteria Adjustable Regret Robust Optimization for Building Energy Supply Design

Formalization of `arXiv:2407.17833` (*"Multicriteria Adjustable Regret Robust
Optimization for Building Energy Supply Design"* by Elisabeth Halser, Elisabeth Finhold, Neele
Leithäuser, Tobias Seidel, Karl-Heinz Küfer) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `Papers.arxiv_2407_17833.Model`: two-stage adjustable energy supply design model
  `TwoStageEnergyProblem`, unconstrained and carbon-constrained benchmark regret (`costRegret`,
  `carbonConstrainedRegret`), scalarized `\varepsilon`-constraint problem (`secondStageRegret`,
  `worstCaseRegret`, `optRegretVal`), second-stage recourse guarantee
  (`exists_control_le_optRegretVal_of_isConstraintMAROOpt`), and constraint MARO-efficiency theorems
  (`isWeaklyEfficient_of_isConstraintMAROOpt`, `isWeaklyEfficient_pair_of_isConstraintMAROOpt`,
  `isWeaklyEfficient_epsConstraint_of_isConstraintMAROOpt`,
  `isEfficient_of_unique_isConstraintMAROOpt`).
- `Papers.arxiv_2407_17833.Monotonicity`: comparative statics in carbon limit `c` and
  uncertainty set radius `α` (`optRegretVal_antitone_carbon`, `optRegretVal_mono_alpha`,
  `optCarbonRegretVal_mono_alpha`), carbon-constrained benchmark dominance
  (`optCarbonRegretVal_le_optRegretVal`), and alignment between carbon minimization and
  carbon-constrained regret minimization (`isMinOn_co2_and_carbonRegret_of_unique_feasible`).
- `Papers.arxiv_2407_17833.Algorithm`: general minimax regret linear program
  `MinimaxRegretLP`, three-stage minimax regret equivalence (`primalMinimax_eq_reformulated`,
  `totalObj_eq_threeStageMinimaxRegret`), second-stage weak and strong LP duality
  (`secondStage_weak_duality`, `secondStage_strong_duality`), and bilinear subproblem polyhedral
  vertex attainment (`exists_extremePoint_isMaxOn_subproblem`,
  `isEpigraphFeasible_iff_forall_extremePoint`) via `PaperLib.Optimization.LinearProgramming`.
- `Papers.arxiv_2407_17833.Convergence`: Constraint Generation (CG) and Column-and-Constraint
  Generation (C&CG) master problems (`IsCGMasterOptimal`, `IsCCGMasterOptimal`), finite-step
  termination and incumbent `ε`-optimality for continuous first-stage variables
  (`cg_finite_termination_and_eps_optimal`, `ccg_finite_termination_and_step_bound`,
  Theorem `\ref{dualconv}` and Remark `\ref{primalcon}`), and mixed-integer extension
  (`cg_ccg_mixedInteger_finite_termination`).
- `Papers.arxiv_2407_17833.EnergyPlant`: polyhedral box uncertainty set (`boxUncertaintySet`,
  `boxUncertaintySet_eq_polyhedron`, `boxUncertaintySet_eq_halfspacePolyhedron`), nominal
  case-study prices (`caseStudyNominalPrices`), full building energy supply LP
  `BuildingEnergyPlant`, and constructive proof of relatively complete recourse via dummy heating
  and cooling generators (`energyPlant_relativelyCompleteRecourse`).
- `Papers.arxiv_2407_17833.EnergyEmbedding`: canonical linear-programming embedding
  `BuildingEnergyPlant.toTwoStageEnergyProblem`, exact feasibility and objective preservation
  (`isPairFeasible_toTwoStageEnergyProblem_iff`, `recourse_toTwoStageEnergyProblem`), and
  reduced-design recourse (`hasRelativelyCompleteRecourse_toReducedTwoStageEnergyProblem`).
- `Papers.arxiv_2407_17833.SamplePlant`: concrete 2-converter, 2-step, 2-day building energy
  supply instance (`caseStudySamplePlant`, `caseStudySample_joint_nonvacuity`).
- `Papers.arxiv_2407_17833.CoupledRegretInstance`: coupled `2 × 2` minimax regret LP
  (`coupledMinimaxRegretLP`) and explicit multi-step CG/C&CG convergence trace
  (`exists_coupled_cg_and_ccg_sequences`).
- `Papers.arxiv_2407_17833.ErrataCounterexamples`: formal counterexamples for three source
  discrepancies (`erratum_ccg_missing_recourse_nonnegativity_counterexample`,
  `erratum_cg_last_iterate_not_eps_optimal_counterexample`,
  `erratum_constraint_maro_benchmark_leakage_counterexample`).

## Main declarations

- `arxiv_2407_17833_main_results`: summary theorem combining constraint MARO weak efficiency and
  second-stage recourse guarantee, bilinear subproblem vertex attainment, CG/C&CG finite
  convergence, and relatively complete recourse for `BuildingEnergyPlant`.

## Source correspondence

Formalizes the theoretical results in `paper.tex`
(`arXiv:2407.17833`) across Sections 2–4 and Appendices A–B (numerical Gurobi/MATLAB solver
experiments on historical German price data in Section 4 are empirical computations outside
formal proof scope).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2407_17833/ErrataCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2407_17833

/-- Summary of the main theoretical guarantees established across `arXiv:2407.17833` under
standard Lean axioms:
1. Any constraint MARO-optimal solution `dStar` of `$P(\alpha, c)$` admits a second-stage
   recourse control attaining worst-case regret at most `optRegretVal prob α c` and is weakly
   efficient for the two-objective minimax regret and carbon problem.
2. For any `MinimaxRegretLP` with nonempty subproblem polyhedron blocks and bounded subproblem
   objective, `SP(x)` attains its maximum at an extreme point of `P.subproblemPolyhedron`.
3. Both CG and C&CG sequences terminate in finitely many iterations with `ub T - lb T ≤ ε` and
   an `ε`-optimal incumbent `x (inc T)` (with C&CG step bound at most the CG vertex bound).
4. Any `BuildingEnergyPlant` equipped with unit-efficiency dummy heating and cooling generators
   satisfying load bounds satisfies relatively complete recourse for every positive carbon limit. -/
theorem arxiv_2407_17833_main_results :
    (∀ {m nd ns np : ℕ} {prob : TwoStageEnergyProblem m nd ns np} {α c : ℝ}
      {p : Fin np → ℝ} {dStar : Fin nd → ℝ},
      IsConstraintMAROOpt prob α c dStar →
      p ∈ prob.uncertSet α →
      BddAbove ((fun p' ↦ secondStageRegret prob c p' dStar) '' prob.uncertSet α) →
      (∃ s ∈ {s' | IsCarbonFeasible prob c dStar s'},
        IsMinOn (costRegret prob p dStar) {s' | IsCarbonFeasible prob c dStar s'} s) →
      (∃ s, IsPairFeasible prob dStar s ∧
        costRegret prob p dStar s ≤ optRegretVal prob α c ∧
        prob.co2 dStar s ≤ c) ∧
      Multiobjective.IsWeaklyEfficient {d' | IsFirstStageCarbonFeasible prob c d'}
        (fun d' ↦ ![worstCaseRegret prob α c d', worstCaseCo2 prob α d']) dStar) ∧
    (∀ {nx np ny nd nf nh : ℕ} (P : MinimaxRegretLP nx np ny nd nf nh) (x : Fin nx → ℝ),
      P.subproblemLeftPolyhedron.Nonempty →
      P.subproblemRightPolyhedron.Nonempty →
      BddAbove ((fun v ↦ P.subproblemEval v x) '' P.subproblemPolyhedron) →
      ∃ vStar ∈ Set.extremePoints ℝ P.subproblemPolyhedron,
        IsMaxOn (fun v ↦ P.subproblemEval v x) P.subproblemPolyhedron vStar) ∧
    (∀ {nx np ny nd nf nh : ℕ} (P : MinimaxRegretLP nx np ny nd nf nh) {ε : ℝ}
      {x : ℕ → Fin nx → ℝ} {η : ℕ → ℝ} {v : ℕ → SubproblemVar nd np nx ny}
      {lb ub : ℕ → ℝ} {inc : ℕ → ℕ},
      IsCCGSequence P ε x η v lb ub inc →
      P.HasRelativelyCompleteRecourse →
      (∀ x', P.IsFirstStageFeasible x' →
        BddAbove ((fun w ↦ P.subproblemEval w x') '' P.subproblemPolyhedron)) →
      ∃ T ≤ (Set.extremePoints ℝ P.subproblemPolyhedron).ncard,
        ub T - lb T ≤ ε ∧ P.totalObj (x (inc T)) ≤ P.epigraphOptVal + ε) ∧
    (∀ {nConv nSteps nDays : ℕ} (plant : BuildingEnergyPlant nConv nSteps nDays),
      (∀ t k, plant.heatOut (Sum.inr 0) t k = 1 ∧
        plant.coldOut (Sum.inr 0) t k = 0 ∧ plant.dhIn (Sum.inr 0) t k = 0) →
      (∀ t k, plant.heatOut (Sum.inr 1) t k = 0 ∧
        plant.coldOut (Sum.inr 1) t k = 1 ∧ plant.dhIn (Sum.inr 1) t k = 0) →
      (∀ t k, 0 ≤ plant.heatLoad t k ∧ plant.heatLoad t k ≤ plant.dummySize) →
      (∀ t k, 0 ≤ plant.coldLoad t k ∧ plant.coldLoad t k ≤ plant.dummySize) →
      ∀ c : ℝ, plant.HasPlantRecourse c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m nd ns np prob α c p dStar hOpt hp hBdd hAtt
    exact ⟨exists_control_le_optRegretVal_of_isConstraintMAROOpt hOpt hp hBdd hAtt,
      isWeaklyEfficient_of_isConstraintMAROOpt hOpt⟩
  · intro nx np ny nd nf nh P x hL hR hBdd
    exact exists_extremePoint_isMaxOn_subproblem P x hL hR hBdd
  · intro nx np ny nd nf nh P ε x η v lb ub inc hCCG hRcr hBdd
    obtain ⟨_, _, _, hCard, ⟨T, hTLe, hGap⟩, hTerm⟩ :=
      ccg_finite_termination_and_step_bound P hCCG hRcr hBdd
    exact ⟨T, le_trans hTLe hCard, hGap, (hTerm T hGap).2.2⟩
  · intro nConv nSteps nDays plant h0 h1 hH hC c
    exact energyPlant_relativelyCompleteRecourse plant h0 h1 hH hC c

end Papers.arxiv_2407_17833
