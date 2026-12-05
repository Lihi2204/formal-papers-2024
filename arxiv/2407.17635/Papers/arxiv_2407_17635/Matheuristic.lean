module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio-Mario Daza-Escorcia and
   David Álvarez-Martínez, "A Matheuristic Multi-Start Algorithm for a Novel Static
   Repositioning Problem in Public Bike-Sharing Systems", arXiv:2407.17635 (v1),
   https://arxiv.org/abs/2407.17635v1 (DOI: 10.1007/978-3-031-62922-8_13).
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch
public import Papers.arxiv_2407_17635.OptimalLoading
public import Papers.arxiv_2407_17635.RMSExamples

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Matheuristic Multi-Start Algorithm and Dual-Bound Evaluation (`arXiv:2407.17635v1`)

Formalization of Section `\label{sec:Solution_Methodology}` (Algorithm 1) and the structural
properties of Section `\label{sec:Computational_Experiments}` in Julio-Mario Daza-Escorcia and
David Álvarez-Martínez (`arXiv:2407.17635v1`, `MIC2024-JMD.tex`):

1. **Two-phase matheuristic multi-start loop (`Algorithm 1`)**:
   repeatedly applies a Phase I randomized multi-start constructor and a Phase II optimal-loading
   refinement, updating the incumbent via `Optimization.acceptIfBetter`
   (`PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch`) strictly on improvement and
   checking the termination condition `Iter = MaxIter` **after** each iteration
   (`repeat ... until Iter = MaxIter`, matching lines 160–169 of `MIC2024-JMD.tex`).
2. **End-to-end SSBRP instantiation using `rmsConstruct` and `optimizeSolutionLoading`**:
   connects Algorithm 2 (`Papers.arxiv_2407_17635.rmsConstruct`) directly with the Phase II exact
   solver
   (`Papers.arxiv_2407_17635.optimizeSolutionLoading`), proving global feasibility, per-iteration
   improvement
   over Phase I, monotone descent across iterations
   (`matheuristicRun_ssbrp_optimal_loading_bridge`), and a concrete witness on
   `Papers.arxiv_2407_17635.sampleInstance` (`matheuristicRun_sample_witness`).
3. **Experimental configuration, single-bike specialization, and dual-bound evaluation**:
   parameter grid $(\theta, \mu) \in \{0.3, 0.5, 0.8\} \times \{1.0, 1.5, 2.0\}$ with
   $MaxIter = 500$ and $\gamma_d = \gamma_a = \gamma_t = 1$ (`card_construction_grid`,
   `weightedObjective_bounds_of_unit_gammas`), single-bike-type undamaged specialization
   ($a_v = 0$, `weightedObjective_eq_of_isUndamaged`), and solution-level relative dual-bound gap /
   benchmark difference (`SSBRPSolution.dualGap`, `SSBRPSolution.benchmarkDiff`) linked to
   `Optimization.optimalityGap`, `Optimization.objectiveRatio`, and monotone improvement under
   `matheuristicRun`.

## Main declarations

- **Two-phase matheuristic state & loop (Algorithm `\label{alg.Matheuristic}`)**:
  `Papers.arxiv_2407_17635.MatheuristicState`, `Papers.arxiv_2407_17635.matheuristicStep`,
  `Papers.arxiv_2407_17635.matheuristicRun`, `Papers.arxiv_2407_17635.matheuristicRun_zero`,
  `Papers.arxiv_2407_17635.matheuristicRun_succ`,
  `Papers.arxiv_2407_17635.matheuristicStep_preserves_and_obj_le`,
  `Papers.arxiv_2407_17635.matheuristicRun_preserves_and_obj_le`,
  `Papers.arxiv_2407_17635.matheuristicRun_from_empty_feasible_le_first`,
  `Papers.arxiv_2407_17635.matheuristicRun_ssbrp_optimal_loading_bridge`,
  `Papers.arxiv_2407_17635.matheuristicRun_sample_witness`.
- **Experimental parameter analysis, undamaged specialization, & dual-bound metrics (Section 7)**:
  `Papers.arxiv_2407_17635.constructionThetaGrid`, `Papers.arxiv_2407_17635.constructionMuGrid`,
  `Papers.arxiv_2407_17635.card_construction_grid`,
  `Papers.arxiv_2407_17635.weightedObjective_bounds_of_unit_gammas`,
  `Papers.arxiv_2407_17635.weightedObjective_eq_of_isUndamaged`,
  `Papers.arxiv_2407_17635.SSBRPSolution.dualGap`,
  `Papers.arxiv_2407_17635.SSBRPSolution.benchmarkDiff`,
  `Papers.arxiv_2407_17635.SSBRPSolution.dualGap_eq_inv_ratio_sub_one`,
  `Papers.arxiv_2407_17635.SSBRPSolution.dualGap_nonneg_and_mono`,
  `Papers.arxiv_2407_17635.SSBRPSolution.dualGap_matheuristicRun_le`,
  `Papers.arxiv_2407_17635.SSBRPSolution.benchmarkDiff_nonpos_iff`,
  `Papers.arxiv_2407_17635.SSBRPSolution.benchmarkDiff_matheuristicRun_le`.

## Source correspondence

Corresponds to `MIC2024-JMD.tex` (`arXiv:2407.17635v1`),
Sections `\label{sec:Solution_Methodology}` and `\label{sec:Computational_Experiments}`:

- Algorithm `\label{alg.Matheuristic}`: `MatheuristicState`, `matheuristicStep`,
  `matheuristicRun`, `matheuristicRun_preserves_and_obj_le`,
  `matheuristicRun_ssbrp_optimal_loading_bridge`, `matheuristicRun_sample_witness`.
- Parameter grid ($\theta, \mu$) and scaling $\gamma_d = \gamma_a = \gamma_t = 1$ (line 378 and
  Table `\label{Table.ConstructionParam}`):
  `constructionThetaGrid`, `constructionMuGrid`, `card_construction_grid`,
  `weightedObjective_bounds_of_unit_gammas`.
- Undamaged single-bike-type specialization for comparison with Rainer-Harbach et al. (2015)
  (lines 414–416): `weightedObjective_eq_of_isUndamaged`.
- Dual-bound `gap` and `dif` metrics (Section 7): `SSBRPSolution.dualGap`,
  `SSBRPSolution.benchmarkDiff`, `SSBRPSolution.dualGap_eq_inv_ratio_sub_one`,
  `SSBRPSolution.dualGap_nonneg_and_mono`, `SSBRPSolution.dualGap_matheuristicRun_le`,
  `SSBRPSolution.benchmarkDiff_nonpos_iff`, `SSBRPSolution.benchmarkDiff_matheuristicRun_le`.

## Formalization Notes

Table `\label{Table.ResulRainer}` caption refers to "12 instances for each group of
$|V| \in \{10, 20\}$", whereas the body text explicitly specifies 12 parameter sets of 30 cases
each ($12 \times 30 = 360$ instances total, 6 sets for $|V| = 10$ and 6 sets for $|V| = 20$).
-/

@[expose] public section

namespace Papers.arxiv_2407_17635

open PaperLib

/-! ### Algorithm 1: Two-Phase Matheuristic Multi-Start Loop -/

section MatheuristicAlgorithm

/-- State of the two-phase matheuristic multi-start loop: the non-improvement counter `iter : ℕ`
(initialized to `1` and reset to `1` on strict objective improvement, incremented by `1`
otherwise) and the current best solution `incumbent : Option S`. -/
@[ext]
structure MatheuristicState (S : Type*) where
  /-- Current non-improvement iteration counter `Iter` ($1$-based). -/
  iter : ℕ
  /-- Best solution $\mathcal{S}$ found so far (`none` represents $\emptyset$). -/
  incumbent : Option S

/-- One iteration of the two-phase matheuristic loop: given Phase I candidate `s1` and Phase II
optimal-loading refinement `s2 = phaseTwo s1`, adopt `s2` and reset `iter := 1` if `s2` strictly
improves the incumbent objective (or initializes an empty incumbent), otherwise keep the incumbent
and increment `iter := iter + 1`. Uses `Optimization.acceptIfBetter`. -/
noncomputable def matheuristicStep {S : Type*} (obj : S → ℝ) (phaseOne : ℕ → S)
    (phaseTwo : S → S) (stepIdx : ℕ) (st : MatheuristicState S) : MatheuristicState S :=
  let s2 := phaseTwo (phaseOne stepIdx)
  match st.incumbent with
  | none => ⟨1, some s2⟩
  | some s =>
    let res := Optimization.acceptIfBetter obj (fun _ ↦ s2) s
    if res.1 then ⟨1, some res.2⟩ else ⟨st.iter + 1, some res.2⟩

/-- Definitional formula for `matheuristicStep`. -/
theorem matheuristicStep_def {S : Type*} (obj : S → ℝ) (phaseOne : ℕ → S)
    (phaseTwo : S → S) (stepIdx : ℕ) (st : MatheuristicState S) :
    matheuristicStep obj phaseOne phaseTwo stepIdx st =
      let s2 := phaseTwo (phaseOne stepIdx)
      match st.incumbent with
      | none => ⟨1, some s2⟩
      | some s =>
        let res := Optimization.acceptIfBetter obj (fun _ ↦ s2) s
        if res.1 then ⟨1, some res.2⟩ else ⟨st.iter + 1, some res.2⟩ := rfl

/-- Post-step `repeat ... until Iter = MaxIter` execution of Algorithm 1: executes
`st' := matheuristicStep ... st` first and then terminates iff `st'.iter = maxIter` (or `fuel`
reaches `0`). -/
noncomputable def matheuristicRun {S : Type*} (obj : S → ℝ) (phaseOne : ℕ → S)
    (phaseTwo : S → S) (maxIter : ℕ) : ℕ → ℕ → MatheuristicState S → MatheuristicState S
  | 0, _, st => st
  | fuel + 1, stepIdx, st =>
    let st' := matheuristicStep obj phaseOne phaseTwo stepIdx st
    if st'.iter = maxIter then st'
    else matheuristicRun obj phaseOne phaseTwo maxIter fuel (stepIdx + 1) st'

/-- Base equation for `matheuristicRun` at fuel `0`. -/
@[simp, grind =]
theorem matheuristicRun_zero {S : Type*} (obj : S → ℝ) (phaseOne : ℕ → S)
    (phaseTwo : S → S) (maxIter stepIdx : ℕ) (st : MatheuristicState S) :
    matheuristicRun obj phaseOne phaseTwo maxIter 0 stepIdx st = st := rfl

/-- Step equation for `matheuristicRun` at `fuel + 1`. -/
theorem matheuristicRun_succ {S : Type*} (obj : S → ℝ) (phaseOne : ℕ → S)
    (phaseTwo : S → S) (maxIter fuel stepIdx : ℕ) (st : MatheuristicState S) :
    matheuristicRun obj phaseOne phaseTwo maxIter (fuel + 1) stepIdx st =
      let st' := matheuristicStep obj phaseOne phaseTwo stepIdx st
      if st'.iter = maxIter then st'
      else matheuristicRun obj phaseOne phaseTwo maxIter fuel (stepIdx + 1) st' := rfl

/-- When `st.incumbent = some s`, one `matheuristicStep` preserves any feasibility invariant
`Feas` preserved by `phaseTwo ∘ phaseOne` and never worsens the objective value. -/
theorem matheuristicStep_preserves_and_obj_le {S : Type*} (obj : S → ℝ)
    (phaseOne : ℕ → S) (phaseTwo : S → S) (stepIdx : ℕ) {Feas : S → Prop}
    (hCand : Feas (phaseTwo (phaseOne stepIdx))) {s : S} (hs : Feas s)
    {st : MatheuristicState S} (hst : st.incumbent = some s) :
    ∃ s' : S, (matheuristicStep obj phaseOne phaseTwo stepIdx st).incumbent = some s' ∧
      Feas s' ∧ obj s' ≤ obj s ∧
      obj s' ≤ obj (phaseTwo (phaseOne stepIdx)) := by
  classical
  rw [matheuristicStep_def, hst]
  dsimp only
  by_cases hlt : obj (phaseTwo (phaseOne stepIdx)) < obj s
  · have hfst : (Optimization.acceptIfBetter obj (fun _ ↦ phaseTwo (phaseOne stepIdx)) s).1 =
        true := Optimization.acceptIfBetter_fst_eq_true_iff.mpr hlt
    have hsnd : (Optimization.acceptIfBetter obj (fun _ ↦ phaseTwo (phaseOne stepIdx)) s).2 =
        phaseTwo (phaseOne stepIdx) := Optimization.acceptIfBetter_snd_of_lt hlt
    simp only [hfst, ↓reduceIte, hsnd]
    exact ⟨phaseTwo (phaseOne stepIdx), rfl, hCand, hlt.le, le_rfl⟩
  · have hfst : (Optimization.acceptIfBetter obj (fun _ ↦ phaseTwo (phaseOne stepIdx)) s).1 =
        false := Optimization.acceptIfBetter_fst_eq_false_iff.mpr hlt
    have hsnd : (Optimization.acceptIfBetter obj (fun _ ↦ phaseTwo (phaseOne stepIdx)) s).2 = s :=
      Optimization.acceptIfBetter_snd_of_le (not_lt.mp hlt)
    simp only [hfst, Bool.false_eq_true, ↓reduceIte, hsnd]
    exact ⟨s, rfl, hs, le_rfl, not_lt.mp hlt⟩

/-- Multi-step monotonicity and feasibility preservation for `matheuristicRun` from a nonempty
incumbent `st.incumbent = some s`. -/
theorem matheuristicRun_preserves_and_obj_le {S : Type*} (obj : S → ℝ)
    (phaseOne : ℕ → S) (phaseTwo : S → S) (maxIter : ℕ) {Feas : S → Prop}
    (hCand : ∀ k, Feas (phaseTwo (phaseOne k))) :
    ∀ (fuel stepIdx : ℕ) {st : MatheuristicState S} {s : S},
      st.incumbent = some s → Feas s →
      ∃ s' : S, (matheuristicRun obj phaseOne phaseTwo maxIter fuel stepIdx st).incumbent =
        some s' ∧ Feas s' ∧ obj s' ≤ obj s
  | 0, _, _, s, hst, hs => ⟨s, hst, hs, le_rfl⟩
  | fuel + 1, stepIdx, st, s, hst, hs => by
    rw [matheuristicRun_succ]
    dsimp only
    obtain ⟨s1, hs1_eq, hs1_feas, hs1_le, _⟩ :=
      matheuristicStep_preserves_and_obj_le obj phaseOne phaseTwo stepIdx (hCand stepIdx) hs hst
    split_ifs with hstop
    · exact ⟨s1, hs1_eq, hs1_feas, hs1_le⟩
    · obtain ⟨s', hs'_eq, hs'_feas, hs'_le⟩ :=
        matheuristicRun_preserves_and_obj_le obj phaseOne phaseTwo maxIter hCand fuel
          (stepIdx + 1) hs1_eq hs1_feas
      exact ⟨s', hs'_eq, hs'_feas, le_trans hs'_le hs1_le⟩

/-- Starting from the initial empty state `⟨1, none⟩` with `0 < fuel` and arbitrary `maxIter`
(even `maxIter = 1`, since the `until Iter = MaxIter` check occurs after the first step),
`matheuristicRun` outputs a feasible incumbent whose objective value is at most the first Phase II
candidate `phaseTwo (phaseOne 0)`. -/
theorem matheuristicRun_from_empty_feasible_le_first {S : Type*} (obj : S → ℝ)
    (phaseOne : ℕ → S) (phaseTwo : S → S) (maxIter : ℕ) {fuel : ℕ}
    (hfuel : 0 < fuel) {Feas : S → Prop} (hCand : ∀ k, Feas (phaseTwo (phaseOne k))) :
    ∃ s' : S,
      (matheuristicRun obj phaseOne phaseTwo maxIter fuel 0 ⟨1, none⟩).incumbent = some s' ∧
      Feas s' ∧ obj s' ≤ obj (phaseTwo (phaseOne 0)) := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  rw [matheuristicRun_succ]
  dsimp only [matheuristicStep_def]
  split_ifs with hstop
  · exact ⟨phaseTwo (phaseOne 0), rfl, hCand 0, le_rfl⟩
  · exact matheuristicRun_preserves_and_obj_le obj phaseOne phaseTwo maxIter hCand k 1 rfl (hCand 0)

/-- End-to-end two-phase optimality and feasibility guarantee on `SSBRPInstance`: instantiating
Phase I with Algorithm 2 (`rmsConstruct`) and Phase II with `optimizeSolutionLoading`,
1. at every iteration `k`, `optimizeSolutionLoading I (rmsConstruct I theta mu (eps k) (choices k))`
   is globally `IsFeasible`, preserves the Phase I routes, and achieves `weightedObjective` at most
   any `IsCapRepairedFeasible` loading plan along those routes (in particular at most Phase I's
   solution when `∀ v, stationTarget v + stationInitDam v ≤ stationCap v`);
2. running `matheuristicRun` from `⟨1, none⟩` with any `0 < fuel` returns a globally feasible
   incumbent `s' : SSBRPSolution I` whose `weightedObjective` is at most the initial Phase I
   solution `rmsConstruct I theta mu (eps 0) (choices 0)`. -/
theorem matheuristicRun_ssbrp_optimal_loading_bridge {V L : Type*} [Fintype V] [Fintype L]
    {I : SSBRPInstance V L} (hI : I.IsWellPosed) {w0 g0 : ℝ}
    (hw : ∀ v : V, I.stationWeight v = w0) (hw0 : 0 ≤ w0)
    (hgd : I.weightImbalance = g0) (hga : I.weightDamaged = g0) (hg0 : 0 ≤ g0)
    (htarg : ∀ v : V, I.stationTarget v + I.stationInitDam v ≤ I.stationCap v)
    (theta mu : ℝ) (eps : ℕ → L → ℕ → ℝ) (choices : ℕ → L → ℕ → Option V)
    (maxIter : ℕ) {fuel : ℕ} (hfuel : 0 < fuel) :
    let phaseOne : ℕ → SSBRPSolution I := fun k ↦ rmsConstruct I theta mu (eps k) (choices k)
    let phaseTwo : SSBRPSolution I → SSBRPSolution I := optimizeSolutionLoading I
    (∀ k, (phaseTwo (phaseOne k)).IsFeasible ∧
      (phaseTwo (phaseOne k)).route = (phaseOne k).route ∧
      (phaseTwo (phaseOne k)).weightedObjective ≤ (phaseOne k).weightedObjective) ∧
    ∃ s' : SSBRPSolution I,
      (matheuristicRun SSBRPSolution.weightedObjective phaseOne phaseTwo maxIter fuel 0
        ⟨1, none⟩).incumbent = some s' ∧
      s'.IsFeasible ∧
      s'.weightedObjective ≤ (phaseOne 0).weightedObjective := by
  intro phaseOne phaseTwo
  have hstep : ∀ k, (phaseTwo (phaseOne k)).IsFeasible ∧
      (phaseTwo (phaseOne k)).route = (phaseOne k).route ∧
      (phaseTwo (phaseOne k)).weightedObjective ≤ (phaseOne k).weightedObjective := by
    intro k
    have hrt : (phaseOne k).IsRouteFeasible :=
      rmsConstruct_isRouteFeasible hI theta mu (eps k) (choices k)
    have hclosed : ∀ l : L, (rmsRoutes I theta mu (eps k) (choices k) l).IsClosed := fun l ↦
      (rmsRoutes_feasible hI theta mu (eps k) (choices k) l).1
    have hcap : (rmsLoadingPlan I theta mu (eps k) (choices k)).IsCapRepairedFeasible :=
      rmsLoadingPlan_isCapRepairedFeasible hI htarg theta mu (eps k) (choices k)
    refine ⟨optimizeSolutionLoading_isFeasible hI hrt,
      optimizeSolutionLoading_route I (phaseOne k), ?_⟩
    exact optimizeSolutionLoading_toSSBRPSolution_weightedObjective_le hI hw hw0 hgd hga hg0
      hclosed hcap
  refine ⟨hstep, ?_⟩
  obtain ⟨s', hs'_eq, hs'_feas, hs'_le⟩ :=
    matheuristicRun_from_empty_feasible_le_first SSBRPSolution.weightedObjective
      phaseOne phaseTwo maxIter hfuel (fun k ↦ (hstep k).1)
  exact ⟨s', hs'_eq, hs'_feas, le_trans hs'_le (hstep 0).2.2⟩

/-- Concrete non-vacuity witness for the full two-phase matheuristic on `sampleInstance`:
running `matheuristicRun` with real Phase I (`rmsConstruct sampleInstance 1 1`) and real Phase II
(`optimizeSolutionLoading sampleInstance`) from `⟨1, none⟩` for `maxIter = 500`, `fuel = 5`
produces a globally `IsFeasible` solution strictly beating `SSBRPSolution.trivial sampleInstance`.
-/
theorem matheuristicRun_sample_witness :
    let phaseOne : ℕ → SSBRPSolution sampleInstance :=
      fun _ ↦ rmsConstruct sampleInstance 1 1 (fun _ _ ↦ 1) (fun _ _ ↦ none)
    let phaseTwo : SSBRPSolution sampleInstance → SSBRPSolution sampleInstance :=
      optimizeSolutionLoading sampleInstance
    ∃ s' : SSBRPSolution sampleInstance,
      (matheuristicRun SSBRPSolution.weightedObjective phaseOne phaseTwo 500 5 0
        ⟨1, none⟩).incumbent = some s' ∧
      s'.IsFeasible ∧
      s'.weightedObjective < (SSBRPSolution.trivial sampleInstance).weightedObjective := by
  intro phaseOne phaseTwo
  have hI := sampleInstance_isWellPosed
  have htarg : ∀ v : Fin 3,
      sampleInstance.stationTarget v + sampleInstance.stationInitDam v ≤
        sampleInstance.stationCap v := by
    intro v; fin_cases v <;> decide
  obtain ⟨_, s', hs'_eq, hs'_feas, hs'_le⟩ :=
    matheuristicRun_ssbrp_optimal_loading_bridge hI (w0 := 1) (g0 := 1) (fun _ ↦ rfl)
      zero_le_one rfl rfl zero_le_one htarg 1 1 (fun _ _ _ ↦ 1) (fun _ _ _ ↦ none)
      500 (by decide : 0 < 5)
  have htriv : (SSBRPSolution.trivial sampleInstance).weightedObjective = 1 :=
    SSBRPSolution.weightedObjective_trivial_eq_one hI sampleInstance_weightedNormDenom_pos rfl rfl
  have hphase1_lt := (rmsConstruct_sampleInstance_isFeasible 1 1 (fun _ _ ↦ 1) (fun _ _ ↦ none)).2
  refine ⟨s', hs'_eq, hs'_feas, ?_⟩
  rw [htriv]
  exact lt_of_le_of_lt hs'_le hphase1_lt

end MatheuristicAlgorithm

/-! ### Section 7: Parameter Grid, Undamaged Reduction, and Dual-Bound Evaluation Metrics -/

section ComputationalExperiments

/-- Tested `θ ∈ (0, 1]` parameter grid `{3/10, 1/2, 4/5}`. -/
def constructionThetaGrid : Finset ℚ := {3 / 10, 1 / 2, 4 / 5}

/-- Tested `μ ≥ 1` parameter grid `{1, 3/2, 2}`. -/
def constructionMuGrid : Finset ℚ := {1, 3 / 2, 2}

/-- The `(θ, μ)` construction parameter grid contains `3 × 3 = 9` combinations with every
`θ ∈ (0, 1]` and `1 ≤ μ`. -/
theorem card_construction_grid :
    (constructionThetaGrid ×ˢ constructionMuGrid).card = 9 ∧
    (∀ θ ∈ constructionThetaGrid, 0 < θ ∧ θ ≤ 1) ∧
    (∀ μ ∈ constructionMuGrid, 1 ≤ μ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_product]
    have h1 : constructionThetaGrid.card = 3 := by
      simp only [constructionThetaGrid]
      rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
    have h2 : constructionMuGrid.card = 3 := by
      simp only [constructionMuGrid]
      rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
    rw [h1, h2]
  · intro θ hθ
    simp only [constructionThetaGrid, Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl | rfl <;> norm_num
  · intro μ hμ
    simp only [constructionMuGrid, Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl | rfl <;> norm_num

/-- Under the experimental scaling weights $\gamma_d = \gamma_a = \gamma_t = 1$ (Section 7,
`MIC2024-JMD.tex:378`), any feasible solution `S : SSBRPSolution I` on a well-posed instance with
nonempty fleet `L` satisfies:
1. $0 \le \mathrm{timeTerm}(S) \le 1$;
2. improving the normalized imbalance and unremoved damaged bike counts by $\Delta$ outweighs any
   tradeoff in the time term when $\Delta > 1 - \mathrm{timeTerm}(S)$ (in particular, every full
   rebalancing solution with `imbalanceTerm = 0` and `damagedTerm = 0` has
   `weightedObjective S ≤ 1`). -/
theorem weightedObjective_bounds_of_unit_gammas {V L : Type*} [Fintype V] [Fintype L]
    [Nonempty L] {I : SSBRPInstance V L} (hI : I.IsWellPosed)
    (hgd : I.weightImbalance = 1) (hga : I.weightDamaged = 1) (hgt : I.weightTime = 1)
    {S : SSBRPSolution I} (hS : S.IsFeasible) :
    0 ≤ S.timeTerm ∧ S.timeTerm ≤ 1 ∧
    S.weightedObjective =
      (∑ v : V, I.stationWeight v *
        (|(I.stationTarget v : ℝ) - S.finalOper v| + (S.finalDam v : ℝ))) /
        I.weightedNormDenom + S.timeTerm := by
  have hden_pos_L : 0 < I.maxTime * Fintype.card L :=
    mul_pos hI.maxTime_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have htime_nn : 0 ≤ S.timeTerm := by
    rw [SSBRPSolution.timeTerm_def, hgt, mul_one]
    exact div_nonneg (Finset.sum_nonneg fun l _ ↦ (S.route l).travelTime_nonneg hI) hden_pos_L.le
  have htime_le : S.timeTerm ≤ 1 := by
    rw [SSBRPSolution.timeTerm_def, hgt, mul_one, div_le_one hden_pos_L]
    have hsum : (∑ l : L, (S.route l).travelTime I) ≤ ∑ _l : L, I.maxTime :=
      Finset.sum_le_sum fun l _ ↦ (hS.1 l).2
    simpa [mul_comm] using hsum
  refine ⟨htime_nn, htime_le, ?_⟩
  rw [SSBRPSolution.weightedObjective_def, SSBRPSolution.imbalanceTerm_def,
    SSBRPSolution.damagedTerm_def, hgd, hga, mul_one, mul_one, ← add_div]
  have hnum :
      (∑ v : V, I.stationWeight v * |(I.stationTarget v : ℝ) - S.finalOper v|) +
        (∑ v : V, I.stationWeight v * (S.finalDam v : ℝ)) =
      ∑ v : V, I.stationWeight v *
        (|(I.stationTarget v : ℝ) - S.finalOper v| + (S.finalDam v : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hnum]

/-- Undamaged single-bike-type reduction (`MIC2024-JMD.tex:414–416`, adapting the model to
Rainer-Harbach et al. 2015): when `I.IsUndamaged` ($a_v = 0$ for all $v$), every Phase II repaired
loading plan `P` has zero damaged-bike movements (`damMove = 0`), `P.toSSBRPSolution.finalDam v =
0`,
and `weightedObjective` simplifies to the operative imbalance term plus `timeTerm` normalized by
$\sum_v w_v |q_v - p_v|$. -/
theorem weightedObjective_eq_of_isUndamaged {V L : Type*} [Fintype V] [Fintype L]
    {I : SSBRPInstance V L} (hundam : I.IsUndamaged)
    {route : L → VehicleRoute V} (hclosed : ∀ l : L, (route l).IsClosed)
    {P : LoadingPlan I Finset.univ route} (hP : P.IsRepairedFeasible) :
    (∀ l : L, ∀ i : Fin (route l).stops.length, P.damMove l i = 0) ∧
    (∀ v : V, P.toSSBRPSolution.finalDam v = 0) ∧
    P.toSSBRPSolution.damagedTerm I.weightedNormDenom = 0 ∧
    P.toSSBRPSolution.weightedObjective =
      P.toSSBRPSolution.imbalanceTerm
        (∑ v : V, I.stationWeight v * |(I.stationTarget v : ℝ) - I.stationInitOper v|) +
        P.toSSBRPSolution.timeTerm := by
  have hdam_mv : ∀ l : L, ∀ i : Fin (route l).stops.length, P.damMove l i = 0 :=
    fun l i ↦ LoadingPlan.damMove_eq_zero_of_isUndamaged hP hundam (fun l' _ ↦ hclosed l')
      (Finset.mem_univ l) i
  have hnod_dm : ∀ v : V, P.nodeDamMove (some v) = 0 := by
    intro v
    rw [LoadingPlan.nodeDamMove_def]
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun i _ ↦ hdam_mv l i
  have hfin_dm : ∀ v : V, P.toSSBRPSolution.finalDam v = 0 := by
    intro v
    rw [SSBRPSolution.finalDam_def,
      LoadingPlan.toSSBRPSolution_sum_totalNodeDam (P := P) (some v), hnod_dm v, hundam v]
    simp
  have hterm : P.toSSBRPSolution.damagedTerm I.weightedNormDenom = 0 := by
    simp [SSBRPSolution.damagedTerm_def, hfin_dm]
  refine ⟨hdam_mv, hfin_dm, hterm, ?_⟩
  rw [SSBRPSolution.weightedObjective_def, hterm, add_zero,
    I.weightedNormDenom_eq_of_isUndamaged hundam]

namespace SSBRPSolution

/-- Relative dual-bound optimality gap `(S.weightedObjective - lb) / lb` of solution `S` against
a lower bound `lb`, defined via `Optimization.optimalityGap`. -/
noncomputable def dualGap {V L : Type*} [Fintype V] [Fintype L] {I : SSBRPInstance V L}
    (S : SSBRPSolution I) (lb : ℝ) : ℝ :=
  Optimization.optimalityGap S.weightedObjective lb

/-- Difference `S.weightedObjective - bks` between solution `S` and a reference benchmark
objective `bks`. -/
noncomputable def benchmarkDiff {V L : Type*} [Fintype V] [Fintype L] {I : SSBRPInstance V L}
    (S : SSBRPSolution I) (bks : ℝ) : ℝ :=
  S.weightedObjective - bks

/-- Definitional formula for `SSBRPSolution.dualGap`. -/
theorem dualGap_def {V L : Type*} [Fintype V] [Fintype L] {I : SSBRPInstance V L}
    (S : SSBRPSolution I) (lb : ℝ) :
    S.dualGap lb = (S.weightedObjective - lb) / lb :=
  Optimization.optimalityGap_def S.weightedObjective lb

/-- Definitional formula for `SSBRPSolution.benchmarkDiff`. -/
theorem benchmarkDiff_def {V L : Type*} [Fintype V] [Fintype L] {I : SSBRPInstance V L}
    (S : SSBRPSolution I) (bks : ℝ) :
    S.benchmarkDiff bks = S.weightedObjective - bks := rfl

/-- Exact bridge between `SSBRPSolution.dualGap` and `Optimization.objectiveRatio` from
`PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch`. -/
theorem dualGap_eq_inv_ratio_sub_one {V L : Type*} [Fintype V] [Fintype L]
    {I : SSBRPInstance V L} {S : SSBRPSolution I} {lb : ℝ}
    (hlb : 0 < lb) (hobj : 0 < S.weightedObjective) :
    S.dualGap lb = (Optimization.objectiveRatio lb S.weightedObjective)⁻¹ - 1 :=
  Optimization.optimalityGap_eq_inv_objectiveRatio_sub_one hlb hobj

/-- `S.dualGap` is nonnegative whenever `0 < lb ≤ S.weightedObjective` and monotone decreasing in
tighter lower bounds `lb ≤ zStar ≤ S.weightedObjective`. -/
theorem dualGap_nonneg_and_mono {V L : Type*} [Fintype V] [Fintype L]
    {I : SSBRPInstance V L} {S : SSBRPSolution I} {zStar lb : ℝ}
    (hlb : 0 < lb) (h1 : lb ≤ zStar) (h2 : zStar ≤ S.weightedObjective) :
    0 ≤ S.dualGap zStar ∧ S.dualGap zStar ≤ S.dualGap lb :=
  ⟨Optimization.optimalityGap_nonneg (lt_of_lt_of_le hlb h1) h2,
   Optimization.optimalityGap_le_of_le hlb h1 h2⟩

/-- Executing `matheuristicRun` on `SSBRPSolution I` from any nonempty incumbent `s₀` never
increases `dualGap · lb` for any positive lower bound `lb > 0`. -/
theorem dualGap_matheuristicRun_le {V L : Type*} [Fintype V] [Fintype L]
    {I : SSBRPInstance V L} (phaseOne : ℕ → SSBRPSolution I)
    (phaseTwo : SSBRPSolution I → SSBRPSolution I) (maxIter fuel stepIdx : ℕ)
    {Feas : SSBRPSolution I → Prop} (hCand : ∀ k, Feas (phaseTwo (phaseOne k)))
    {st : MatheuristicState (SSBRPSolution I)} {s : SSBRPSolution I}
    (hst : st.incumbent = some s) (hs : Feas s) {lb : ℝ} (hlb : 0 < lb) :
    ∃ s' : SSBRPSolution I,
      (matheuristicRun SSBRPSolution.weightedObjective phaseOne phaseTwo maxIter fuel stepIdx
        st).incumbent = some s' ∧
      Feas s' ∧ s'.dualGap lb ≤ s.dualGap lb := by
  obtain ⟨s', hs'_eq, hs'_feas, hs'_le⟩ :=
    matheuristicRun_preserves_and_obj_le SSBRPSolution.weightedObjective
      phaseOne phaseTwo maxIter hCand fuel stepIdx hst hs
  exact ⟨s', hs'_eq, hs'_feas, Optimization.optimalityGap_mono_left hlb hs'_le⟩

/-- `S.benchmarkDiff bks ≤ 0` if and only if solution `S` matches or beats the reference
benchmark objective (`S.weightedObjective ≤ bks`). -/
theorem benchmarkDiff_nonpos_iff {V L : Type*} [Fintype V] [Fintype L]
    {I : SSBRPInstance V L} (S : SSBRPSolution I) (bks : ℝ) :
    S.benchmarkDiff bks ≤ 0 ↔ S.weightedObjective ≤ bks :=
  sub_nonpos

/-- Executing `matheuristicRun` on `SSBRPSolution I` from any nonempty incumbent `s₀` never
worsens `benchmarkDiff` against any benchmark reference value `bks`. -/
theorem benchmarkDiff_matheuristicRun_le {V L : Type*} [Fintype V] [Fintype L]
    {I : SSBRPInstance V L} (phaseOne : ℕ → SSBRPSolution I)
    (phaseTwo : SSBRPSolution I → SSBRPSolution I) (maxIter fuel stepIdx : ℕ)
    {Feas : SSBRPSolution I → Prop} (hCand : ∀ k, Feas (phaseTwo (phaseOne k)))
    {st : MatheuristicState (SSBRPSolution I)} {s : SSBRPSolution I}
    (hst : st.incumbent = some s) (hs : Feas s) (bks : ℝ) :
    ∃ s' : SSBRPSolution I,
      (matheuristicRun SSBRPSolution.weightedObjective phaseOne phaseTwo maxIter fuel stepIdx
        st).incumbent = some s' ∧
      Feas s' ∧ s'.benchmarkDiff bks ≤ s.benchmarkDiff bks := by
  obtain ⟨s', hs'_eq, hs'_feas, hs'_le⟩ :=
    matheuristicRun_preserves_and_obj_le SSBRPSolution.weightedObjective
      phaseOne phaseTwo maxIter hCand fuel stepIdx hst hs
  exact ⟨s', hs'_eq, hs'_feas, sub_le_sub_right hs'_le bks⟩

end SSBRPSolution

end ComputationalExperiments

end Papers.arxiv_2407_17635
