module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Álvarez-Miranda, Markus Sinnl,
   Kübra Tanınmış, "Competing for the most profitable tour: The orienteering interdiction game",
   arXiv:2407.02959, https://arxiv.org/abs/2407.02959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02959.Algorithms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Genetic Algorithm and Objective Estimation (Section 3, Algorithm 3)

This module formalizes the genetic algorithm (`GeneticAlgorithm`) and all of its operators from
Section 3 of Eduardo Álvarez-Miranda, Markus Sinnl, and Kübra Tanınmış (`arXiv:2407.02959`,
`IOG.tex` lines 511–561):

- **Objective estimation and dynamic pool updates**: `improveTourForEstimate`,
  `estimateObjectiveWithTour`, `estimateObjective`, `addTourToPool`,
  `estimateObjectiveUpdatePool`, and `estimateObjective_le_valueFn`.
- **Crossover, mutation, and smallest-prize repair**: `onePointCrossover`, `mutateFlip` (with
  `flipSet.card ≤ 2` in `GAStepSpec`), `prizeDropOrder`, `repairStep`, `repairLeader`,
  `repairLeader_leaderFeasible`, and `repairLeader_drops_smallest_prize`.
- **Selection and lazy marginal-gain greedy initializer**: `kTournamentSelect`, `GreedyEntry`,
  `GreedySpec`, `greedyLeader`, `greedyLeader_inv`, and `greedyLeader_leaderFeasible`.
- **Steady-state GA with periodic re-evaluation and `(SEP)` post-processing**: `GAInd`,
  `GAStepSpec`, `GAState`, `reevalTopK`, `reevalAll`, `gaStep`, `geneticAlgorithm`,
  `geneticAlgorithm_bilevel_feasible_and_upper_bound`, and
  `geneticAlgorithm_postprocess_optimalSEP`.

## Source correspondence

Corresponds to Section 3 (`Algorithm 3: GeneticAlgorithm`, procedures `EstimateObjective`,
`Greedy`, `K-Tournament`, `Crossover`, `Mutation`, `Repair`, periodic `it ≡ 0 (mod 10)`
re-evaluation of the `k` fittest individuals, dynamic pool updates capped at `poolMax`, final
all-individual re-evaluation, and exact `(SEP)` post-processing) of `IOG.tex`.

## Formalization Notes

Randomized choices (skipping coin flips with probability $p_s$ in `Greedy`, tournament index
samples, crossover cutpoint, and $0/1/2$-bit mutation flip set) are parameterized explicitly via
deterministic trace inputs (`GreedySpec` and `GAStepSpec`), while marginal-gain computation via
`EstimateObjective`, lazy skipping, smallest-prize bit-clearing order in `Repair`, dynamic pool
insertion, and periodic $10$-iteration re-evaluation of the $k$ fittest individuals are modeled
directly.
-/

public section

namespace Papers.arxiv_2407_02959

section AlgorithmThree

/-! ### `EstimateObjective` and dynamic follower solution pool updates -/

/-- Local-search improvement pipeline used inside `EstimateObjective`: runs each round of
`FolImprovementOp` without a target threshold cutoff. -/
@[expose] noncomputable def improveTourForEstimate {V : Type*}
    [Fintype V] (inst : OIGInstance V) (z : V → ℝ) (rounds : List (List (FolImprovementOp V)))
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) :=
  rounds.foldl (fun c ops ↦ ops.foldl (fun c' op ↦ applyFolOp inst z op c') c) γ

theorem improveTourForEstimate_feasibleTour {V : Type*} [Fintype V] (inst : OIGInstance V)
    (z : V → ℝ) (rounds : List (List (FolImprovementOp V)))
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hγ : inst.FeasibleTour γ) :
    inst.FeasibleTour (improveTourForEstimate inst z rounds γ) := by
  induction rounds generalizing γ with
  | nil => exact hγ
  | cons ops _ ih => exact ih (foldl_applyFolOp_feasibleTour inst z ops hγ)

/-- Repairs and locally improves a single tour `c` under `z`, returning `(c', tourProfit z c')`. -/
@[expose] noncomputable def evalPoolPair {V : Type*} [Fintype V]
    (inst : OIGInstance V) (z : V → ℝ) (repairOrder : List V)
    (rounds : List (List (FolImprovementOp V)))
    (c : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) × ℝ :=
  let c' := improveTourForEstimate inst z rounds (heuristicRepairTour inst z repairOrder c)
  (c', inst.tourProfit z c')

/-- Heuristic objective estimator returning both the best repaired/improved tour found from `pool`
(or `none` on an empty pool) and its collected profit under `z`. -/
@[expose] noncomputable def estimateObjectiveWithTour {V : Type*}
    [Fintype V] (inst : OIGInstance V) (z : V → ℝ)
    (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) (repairOrder : List V)
    (rounds : List (List (FolImprovementOp V))) :
    Option (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) × ℝ :=
  match pool with
  | [] => (none, 0)
  | c₀ :: rest =>
    let init := evalPoolPair inst z repairOrder rounds c₀
    let best := rest.foldl
      (fun (acc : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) × ℝ) c ↦
        let cand := evalPoolPair inst z repairOrder rounds c
        if acc.2 < cand.2 then cand else acc)
      init
    (some best.1, best.2)

/-- Heuristic objective estimator `EstimateObjective`: repairs and locally improves each tour in
`pool` under interdiction vector `z` and returns the maximum collected profit (`0` on `[]`). -/
@[expose] noncomputable def estimateObjective {V : Type*} [Fintype V]
    (inst : OIGInstance V) (z : V → ℝ) (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) : ℝ :=
  (estimateObjectiveWithTour inst z pool repairOrder rounds).2

private lemma foldl_best_evalPoolPair {V : Type*} [Fintype V] (inst : OIGInstance V)
    (z : V → ℝ) (repairOrder : List V) (rounds : List (List (FolImprovementOp V)))
    (l : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (hl : ∀ c ∈ l, inst.FeasibleTour c)
    (acc : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) × ℝ)
    (hacc : inst.FeasibleTour acc.1 ∧ acc.2 = inst.tourProfit z acc.1) :
    let res := l.foldl (fun (a : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) × ℝ) c ↦
      let cand := evalPoolPair inst z repairOrder rounds c
      if a.2 < cand.2 then cand else a) acc
    inst.FeasibleTour res.1 ∧ res.2 = inst.tourProfit z res.1 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons c cs ih =>
    apply ih (fun x hx ↦ hl x (List.mem_cons_of_mem c hx))
    dsimp only
    have hcand : inst.FeasibleTour (evalPoolPair inst z repairOrder rounds c).1 ∧
        (evalPoolPair inst z repairOrder rounds c).2 =
          inst.tourProfit z (evalPoolPair inst z repairOrder rounds c).1 :=
      ⟨improveTourForEstimate_feasibleTour inst z rounds
        (heuristicRepairTour_feasibleTour inst z repairOrder (hl c (List.mem_cons_self ..))), rfl⟩
    split_ifs
    · exact hcand
    · exact hacc

theorem estimateObjectiveWithTour_feasibleTour {V : Type*} [Fintype V] (inst : OIGInstance V)
    (z : V → ℝ) {pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hpool : ∀ c ∈ pool, inst.FeasibleTour c) (repairOrder : List V)
    (rounds : List (List (FolImprovementOp V)))
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)}
    (hγ : (estimateObjectiveWithTour inst z pool repairOrder rounds).1 = some γ) :
    inst.FeasibleTour γ ∧
      (estimateObjectiveWithTour inst z pool repairOrder rounds).2 = inst.tourProfit z γ := by
  cases pool with
  | nil => simp [estimateObjectiveWithTour] at hγ
  | cons c₀ rest =>
    dsimp only [estimateObjectiveWithTour] at hγ ⊢
    have hinit : inst.FeasibleTour (evalPoolPair inst z repairOrder rounds c₀).1 ∧
        (evalPoolPair inst z repairOrder rounds c₀).2 =
          inst.tourProfit z (evalPoolPair inst z repairOrder rounds c₀).1 :=
      ⟨improveTourForEstimate_feasibleTour inst z rounds
        (heuristicRepairTour_feasibleTour inst z repairOrder (hpool c₀ (List.mem_cons_self ..))),
        rfl⟩
    have hres := foldl_best_evalPoolPair inst z repairOrder rounds rest
      (fun x hx ↦ hpool x (List.mem_cons_of_mem c₀ hx))
      (evalPoolPair inst z repairOrder rounds c₀) hinit
    injection hγ with heq
    rw [← heq]
    exact hres

/-- `estimateObjective` over any pool of feasible tours on a nonempty-tour instance never exceeds
the exact follower value `inst.valueFn z`. -/
theorem estimateObjective_le_valueFn {V : Type*} [Fintype V] (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty) {z : V → ℝ} (hz : ∀ v, z v ≤ 1)
    {pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hpool : ∀ c ∈ pool, inst.FeasibleTour c) (repairOrder : List V)
    (rounds : List (List (FolImprovementOp V))) :
    estimateObjective inst z pool repairOrder rounds ≤ inst.valueFn z := by
  cases pool with
  | nil =>
    obtain ⟨γ₀, hγ₀⟩ := hft
    have hfeas0 := (inst.mem_feasibleTourFinset_iff γ₀).mp hγ₀
    have hnn : 0 ≤ inst.tourProfit z γ₀ := by
      rw [OIGInstance.tourProfit_def]
      exact Finset.sum_nonneg fun v _ ↦
        mul_nonneg (inst.prize_pos v).le (sub_nonneg.mpr (hz v))
    exact hnn.trans (inst.tourProfit_le_valueFn hfeas0)
  | cons c₀ rest =>
    dsimp only [estimateObjective]
    let best := rest.foldl
      (fun (acc : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) × ℝ) c ↦
        let cand := evalPoolPair inst z repairOrder rounds c
        if acc.2 < cand.2 then cand else acc)
      (evalPoolPair inst z repairOrder rounds c₀)
    have hsome : (estimateObjectiveWithTour inst z (c₀ :: rest) repairOrder rounds).1 =
        some best.1 := rfl
    obtain ⟨hfeas, heq⟩ := estimateObjectiveWithTour_feasibleTour inst z hpool repairOrder rounds
      hsome
    rw [heq]
    exact inst.tourProfit_le_valueFn hfeas

/-- Dynamic pool insertion (`IOG.tex`, line 560): appends the tour returned by `EstimateObjective`
to `pool` if it is not already present and `pool.length < poolMax`. -/
@[expose] noncomputable def addTourToPool {V : Type*}
    (poolMax : ℕ) (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (cOpt : Option (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) :
    List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) := by
  classical
  exact match cOpt with
  | none => pool
  | some c => if pool.length < poolMax ∧ c ∉ pool then c :: pool else pool

private lemma addTourToPool_feasible {V : Type*} [Fintype V] (inst : OIGInstance V) (poolMax : ℕ)
    {pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hpool : ∀ c ∈ pool, inst.FeasibleTour c)
    {cOpt : Option (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hc : ∀ c, cOpt = some c → inst.FeasibleTour c) :
    ∀ c ∈ addTourToPool poolMax pool cOpt, inst.FeasibleTour c := by
  classical
  cases cOpt with
  | none => exact hpool
  | some c =>
    dsimp only [addTourToPool]
    split_ifs
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hc x rfl
      · exact hpool x hx'
    · exact hpool

/-- Evaluates `EstimateObjective` on `z` and dynamically updates the follower solution pool
`pool` (respecting `poolMax`). -/
@[expose] noncomputable def estimateObjectiveUpdatePool {V : Type*}
    [Fintype V] (inst : OIGInstance V) (z : V → ℝ)
    (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) (repairOrder : List V)
    (rounds : List (List (FolImprovementOp V))) (poolMax : ℕ) :
    ℝ × List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :=
  let res := estimateObjectiveWithTour inst z pool repairOrder rounds
  (res.2, addTourToPool poolMax pool res.1)

lemma estimateObjectiveUpdatePool_feasible {V : Type*} [Fintype V] (inst : OIGInstance V)
    (z : V → ℝ) {pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hpool : ∀ c ∈ pool, inst.FeasibleTour c) (repairOrder : List V)
    (rounds : List (List (FolImprovementOp V))) (poolMax : ℕ) :
    ∀ c ∈ (estimateObjectiveUpdatePool inst z pool repairOrder rounds poolMax).2,
      inst.FeasibleTour c := by
  refine addTourToPool_feasible inst poolMax hpool fun c hc ↦ ?_
  exact (estimateObjectiveWithTour_feasibleTour inst z hpool repairOrder rounds hc).1

private lemma foldl_best_le_acc {V : Type*} [Fintype V] (inst : OIGInstance V)
    (z : V → ℝ) (repairOrder : List V) (rounds : List (List (FolImprovementOp V)))
    (l : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (acc : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) × ℝ) :
    acc.2 ≤ (l.foldl (fun (a : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) × ℝ) c ↦
      let cand := evalPoolPair inst z repairOrder rounds c
      if a.2 < cand.2 then cand else a) acc).2 := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    split_ifs with h
    · exact le_trans h.le (ih _)
    · exact ih acc

private lemma le_foldl_best_of_mem {V : Type*} [Fintype V] (inst : OIGInstance V)
    (z : V → ℝ) (repairOrder : List V) (rounds : List (List (FolImprovementOp V)))
    (l : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (acc : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) × ℝ)
    {c : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hc : c ∈ l) :
    (evalPoolPair inst z repairOrder rounds c).2 ≤
      (l.foldl (fun (a : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) × ℝ) c ↦
        let cand := evalPoolPair inst z repairOrder rounds c
        if a.2 < cand.2 then cand else a) acc).2 := by
  induction l generalizing acc with
  | nil => cases hc
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hc with rfl | htl
    · split_ifs with h
      · exact foldl_best_le_acc inst z repairOrder rounds tl _
      · exact le_trans (not_lt.mp h) (foldl_best_le_acc inst z repairOrder rounds tl acc)
    · exact ih _ htl

/-- Any tour `c ∈ pool` lower-bounds `estimateObjective inst z pool repairOrder rounds` via its
repaired and locally improved profit. -/
theorem le_estimateObjective_of_mem {V : Type*} [Fintype V] (inst : OIGInstance V)
    (z : V → ℝ) {pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V)))
    {c : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hc : c ∈ pool) :
    inst.tourProfit z (improveTourForEstimate inst z rounds
      (heuristicRepairTour inst z repairOrder c)) ≤
      estimateObjective inst z pool repairOrder rounds := by
  cases pool with
  | nil => cases hc
  | cons c₀ rest =>
    dsimp only [estimateObjective, estimateObjectiveWithTour]
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact foldl_best_le_acc inst z repairOrder rounds rest
        (evalPoolPair inst z repairOrder rounds c)
    · exact le_foldl_best_of_mem inst z repairOrder rounds rest _ hrest

lemma mem_addTourToPool_of_mem {V : Type*} (poolMax : ℕ)
    {pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (cOpt : Option (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    {c₀ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hc₀ : c₀ ∈ pool) :
    c₀ ∈ addTourToPool poolMax pool cOpt := by
  classical
  cases cOpt with
  | none => exact hc₀
  | some c =>
    dsimp only [addTourToPool]
    split_ifs
    · exact List.mem_cons_of_mem c hc₀
    · exact hc₀

private lemma mem_estimateObjectiveUpdatePool_of_mem {V : Type*} [Fintype V] (inst : OIGInstance V)
    (z : V → ℝ) {pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) (poolMax : ℕ)
    {c₀ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hc₀ : c₀ ∈ pool) :
    c₀ ∈ (estimateObjectiveUpdatePool inst z pool repairOrder rounds poolMax).2 :=
  mem_addTourToPool_of_mem poolMax _ hc₀

/-! ### Crossover, mutation, and smallest-prize repair -/

/-- One-point crossover operator `Crossover(parent₁, parent₂)` along ordering `σ` at cutoff
`cut`. -/
@[expose] def onePointCrossover {V : Type*} [Fintype V] (σ : Fin (Fintype.card V) ≃ V) (cut : ℕ)
    (z₁ z₂ : V → ℝ) (v : V) : ℝ := if (σ.symm v).val < cut then z₁ v else z₂ v

theorem isBinaryVec_onePointCrossover {V : Type*} [Fintype V] (σ : Fin (Fintype.card V) ≃ V)
    (cut : ℕ) {z₁ z₂ : V → ℝ} (hz₁ : Optimization.IsBinaryVec z₁)
    (hz₂ : Optimization.IsBinaryVec z₂) :
    Optimization.IsBinaryVec (onePointCrossover σ cut z₁ z₂) := fun v ↦ by
  dsimp only [onePointCrossover]; split_ifs <;> [exact hz₁ v; exact hz₂ v]

/-- Bit-flip mutation operator `Mutation(z)` flipping entries in `flipSet` (constrained to at most
`2` bits in `GAStepSpec`). -/
@[expose] def mutateFlip {V : Type*} [DecidableEq V] (flipSet : Finset V)
    (z : V → ℝ) (v : V) : ℝ := if v ∈ flipSet then 1 - z v else z v

theorem isBinaryVec_mutateFlip {V : Type*} [DecidableEq V] (flipSet : Finset V) {z : V → ℝ}
    (hz : Optimization.IsBinaryVec z) :
    Optimization.IsBinaryVec (mutateFlip flipSet z) := fun v ↦ by
  dsimp only [mutateFlip]; split_ifs
  · rcases hz v with h0 | h1
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · exact hz v

/-- Single bit-clearing step of the `Repair` operator when the interdiction budget is exceeded. -/
@[expose] noncomputable def repairStep {V : Type*} [Fintype V]
    (inst : OIGInstance V) (z : V → ℝ) (v : V) : V → ℝ := by
  classical exact if inst.leaderBudget < ∑ u : V, z u then Function.update z v 0 else z

/-- Canonical vertex drop order sorting `V` by nondecreasing `inst.prize` (tie-broken by `σ`). -/
@[expose] noncomputable def prizeDropOrder {V : Type*} [Fintype V]
    (inst : OIGInstance V) (σ : Fin (Fintype.card V) ≃ V) : List V := by
  classical exact (List.ofFn σ).mergeSort (fun u v ↦ decide (inst.prize u ≤ inst.prize v))

/-- Leader budget-repair operator `Repair(z)` of `GeneticAlgorithm`: resets `1`-bits in
nondecreasing order of `inst.prize` (`prizeDropOrder inst σ`) until `∑ v, z v ≤ inst.leaderBudget`.
-/
@[expose] noncomputable def repairLeader {V : Type*} [Fintype V]
    (inst : OIGInstance V) (σ : Fin (Fintype.card V) ≃ V) (z : V → ℝ) : V → ℝ :=
  (prizeDropOrder inst σ).foldl (repairStep inst) z

private lemma mem_prizeDropOrder {V : Type*} [Fintype V] (inst : OIGInstance V)
    (σ : Fin (Fintype.card V) ≃ V) (v : V) : v ∈ prizeDropOrder inst σ := by
  classical
  rw [prizeDropOrder, (List.mergeSort_perm (List.ofFn σ) _).mem_iff]
  exact List.mem_ofFn.mpr ⟨σ.symm v, σ.apply_symm_apply v⟩

private lemma pairwise_prizeDropOrder {V : Type*} [Fintype V] (inst : OIGInstance V)
    (σ : Fin (Fintype.card V) ≃ V) :
    (prizeDropOrder inst σ).Pairwise (fun u v ↦ inst.prize u ≤ inst.prize v) := by
  classical
  have hpw := List.pairwise_mergeSort
    (le := fun u v : V ↦ decide (inst.prize u ≤ inst.prize v))
    (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (fun a b ↦ by
      rcases le_total (inst.prize a) (inst.prize b) with h | h
      · simp [h]
      · simp [h])
    (List.ofFn σ)
  exact hpw.imp fun h ↦ of_decide_eq_true h

private lemma isBinaryVec_repairStep {V : Type*} [Fintype V] (inst : OIGInstance V) {z : V → ℝ}
    (hz : Optimization.IsBinaryVec z) (v : V) :
    Optimization.IsBinaryVec (repairStep inst z v) := by
  classical
  intro u; dsimp only [repairStep]; split_ifs
  · by_cases huv : u = v
    · left; simp [huv]
    · rw [Function.update_of_ne huv]; exact hz u
  · exact hz u

private lemma isBinaryVec_foldl_repairStep {V : Type*} [Fintype V] (inst : OIGInstance V)
    (l : List V) {z : V → ℝ} (hz : Optimization.IsBinaryVec z) :
    Optimization.IsBinaryVec (l.foldl (repairStep inst) z) := by
  induction l generalizing z with
  | nil => exact hz
  | cons a _ ih => exact ih (isBinaryVec_repairStep inst hz a)

private lemma foldl_repairStep_eq_self {V : Type*} [Fintype V] (inst : OIGInstance V)
    (l : List V) (z : V → ℝ) (hle : ∑ u : V, z u ≤ inst.leaderBudget) :
    l.foldl (repairStep inst) z = z := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    classical simpa [repairStep, not_lt.mpr hle] using ih

private lemma foldl_repairStep_eq_zero_of_eq_zero {V : Type*} [Fintype V] (inst : OIGInstance V)
    (l : List V) (z : V → ℝ) {x : V} (hx : z x = 0) :
    l.foldl (repairStep inst) z x = 0 := by
  induction l generalizing z with
  | nil => exact hx
  | cons a _ ih =>
    refine ih _ ?_
    classical dsimp only [repairStep]; split_ifs
    · by_cases hxa : x = a <;> simp [Function.update, hxa, hx]
    · exact hx

private lemma foldl_repairStep_eq_zero_of_mem {V : Type*} [Fintype V] (inst : OIGInstance V)
    (l : List V) (z : V → ℝ) (hlt : inst.leaderBudget < ∑ u : V, l.foldl (repairStep inst) z u)
    {v : V} (hv : v ∈ l) : l.foldl (repairStep inst) z v = 0 := by
  induction l generalizing z with
  | nil => cases hv
  | cons a rest ih =>
    by_cases hle : ∑ u : V, z u ≤ inst.leaderBudget
    · rw [foldl_repairStep_eq_self inst (a :: rest) z hle] at hlt; linarith
    · rcases List.mem_cons.mp hv with rfl | hv_rest
      · refine foldl_repairStep_eq_zero_of_eq_zero inst rest _ (by
          classical simp [repairStep, not_le.mp hle])
      · exact ih _ hlt hv_rest

theorem repairLeader_leaderFeasible {V : Type*} [Fintype V] (inst : OIGInstance V)
    (σ : Fin (Fintype.card V) ≃ V) {z : V → ℝ} (hz : Optimization.IsBinaryVec z) :
    inst.LeaderFeasible (repairLeader inst σ z) := by
  refine ⟨isBinaryVec_foldl_repairStep inst _ hz, ?_⟩
  by_contra hlt
  have hlt' : inst.leaderBudget < ∑ u : V, repairLeader inst σ z u := not_le.mp hlt
  have hall0 : ∀ v : V, repairLeader inst σ z v = 0 := fun v ↦
    foldl_repairStep_eq_zero_of_mem inst _ z hlt' (mem_prizeDropOrder inst σ v)
  linarith [inst.leaderBudget_nonneg, show ∑ u : V, repairLeader inst σ z u = 0 from
    Finset.sum_eq_zero fun u _ ↦ hall0 u]

theorem repairLeader_eq_zero_of_eq_zero {V : Type*} [Fintype V] (inst : OIGInstance V)
    (σ : Fin (Fintype.card V) ≃ V) (z : V → ℝ) {x : V} (hx : z x = 0) :
    repairLeader inst σ z x = 0 :=
  foldl_repairStep_eq_zero_of_eq_zero inst (prizeDropOrder inst σ) z hx

private lemma sum_eq_card_filter_of_isBinaryVec {V : Type*} [Fintype V] {z : V → ℝ}
    (hz : Optimization.IsBinaryVec z) :
    ∑ u : V, z u = ((Finset.univ.filter (fun u ↦ z u = 1)).card : ℝ) := by
  classical
  have hcongr : ∑ u : V, z u = ∑ u : V, (if z u = 1 then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rcases hz u with h0 | h1
      · simp [h0]
      · simp [h1]
  rw [hcongr, Finset.sum_boole]

private lemma one_le_sum_foldl_repairStep {V : Type*} [Fintype V] (inst : OIGInstance V)
    (hb : 1 ≤ inst.leaderBudget) (l : List V) :
    ∀ {z : V → ℝ}, Optimization.IsBinaryVec z → 1 ≤ ∑ u : V, z u →
      1 ≤ ∑ u : V, l.foldl (repairStep inst) z u := by
  classical
  induction l with
  | nil => intro z _ hsum; exact hsum
  | cons a _ ih =>
    intro z hz hsum
    refine ih (isBinaryVec_repairStep inst hz a) ?_
    dsimp only [repairStep]; split_ifs with hgt
    · have hcard_gt : 1 < (Finset.univ.filter (fun u ↦ z u = 1)).card := by
        have hlt_real : (1 : ℝ) < ((Finset.univ.filter (fun u ↦ z u = 1)).card : ℝ) := by
          rw [← sum_eq_card_filter_of_isBinaryVec hz]; linarith
        exact_mod_cast hlt_real
      have hge2 : 2 ≤ ∑ u : V, z u := by
        rw [sum_eq_card_filter_of_isBinaryVec hz]
        exact_mod_cast hcard_gt
      have h1 := Finset.add_sum_erase Finset.univ (Function.update z a 0) (Finset.mem_univ a)
      have h2 := Finset.add_sum_erase Finset.univ z (Finset.mem_univ a)
      have hcongr : ∑ u ∈ Finset.univ.erase a, Function.update z a 0 u =
          ∑ u ∈ Finset.univ.erase a, z u :=
        Finset.sum_congr rfl fun u hu ↦
          Function.update_of_ne (Finset.ne_of_mem_erase hu) 0 z
      simp only [Function.update_self, zero_add] at h1
      rw [hcongr] at h1
      linarith [(hz a).le_one]
    · exact hsum

theorem one_le_sum_repairLeader {V : Type*} [Fintype V] (inst : OIGInstance V)
    (hb : 1 ≤ inst.leaderBudget) (σ : Fin (Fintype.card V) ≃ V) {z : V → ℝ}
    (hz : Optimization.IsBinaryVec z) (hsum : 1 ≤ ∑ u : V, z u) :
    1 ≤ ∑ u : V, repairLeader inst σ z u :=
  one_le_sum_foldl_repairStep inst hb (prizeDropOrder inst σ) hz hsum

private lemma foldl_repairStep_drops_rel {V : Type*} [Fintype V] (inst : OIGInstance V)
    {R : V → V → Prop} :
    ∀ (l : List V), l.Pairwise R → ∀ {z : V → ℝ}, Optimization.IsBinaryVec z →
      ∀ {u v : V}, u ∈ l → v ∈ l → z u = 1 → z v = 1 →
      l.foldl (repairStep inst) z u = 0 → l.foldl (repairStep inst) z v = 1 → R u v
  | [], _, _, _, _, _, hu, _, _, _, _, _ => by cases hu
  | a :: rest, hpw, z, hz, u, v, hu, hv, hzu, hzv, hfu, hfv => by
    have hpw' := List.pairwise_cons.mp hpw
    by_cases hle : ∑ w : V, z w ≤ inst.leaderBudget
    · rw [foldl_repairStep_eq_self inst (a :: rest) z hle] at hfu
      linarith
    · have hgt : inst.leaderBudget < ∑ w : V, z w := not_le.mp hle
      by_cases hva : v = a
      · subst hva
        have hz0 : repairStep inst z v v = 0 := by classical simp [repairStep, hgt]
        have hf0 := foldl_repairStep_eq_zero_of_eq_zero inst rest (repairStep inst z v) hz0
        change rest.foldl (repairStep inst) (repairStep inst z v) v = 1 at hfv
        linarith
      · have hv_rest : v ∈ rest := (List.mem_cons.mp hv).resolve_left hva
        by_cases hua : u = a
        · subst hua
          exact hpw'.1 v hv_rest
        · have hu_rest : u ∈ rest := (List.mem_cons.mp hu).resolve_left hua
          have hzu' : repairStep inst z a u = 1 := by
            classical simp [repairStep, hgt, Function.update_of_ne hua, hzu]
          have hzv' : repairStep inst z a v = 1 := by
            classical simp [repairStep, hgt, Function.update_of_ne hva, hzv]
          exact foldl_repairStep_drops_rel inst rest hpw'.2
            (isBinaryVec_repairStep inst hz a) hu_rest hv_rest hzu' hzv' hfu hfv

/-- `repairLeader` clears `1`-bits in smallest-prize order: any vertex `u` dropped from `1` to `0`
has `inst.prize u ≤ inst.prize v` for every vertex `v` retained at `1`. -/
theorem repairLeader_drops_smallest_prize {V : Type*} [Fintype V] (inst : OIGInstance V)
    (σ : Fin (Fintype.card V) ≃ V) {z : V → ℝ} (hz : Optimization.IsBinaryVec z) {u v : V}
    (hzu : z u = 1) (hzv : z v = 1) (hdu : repairLeader inst σ z u = 0)
    (hdv : repairLeader inst σ z v = 1) : inst.prize u ≤ inst.prize v :=
  foldl_repairStep_drops_rel inst (prizeDropOrder inst σ) (pairwise_prizeDropOrder inst σ)
    hz (mem_prizeDropOrder inst σ u) (mem_prizeDropOrder inst σ v) hzu hzv hdu hdv

/-! ### `K`-Tournament selection and lazy `Greedy` initializer -/

/-- `K`-way tournament selection over candidate elements: picks an individual with smallest
objective estimate `eval` (falling back to `default` if the tournament list is empty). -/
@[expose] noncomputable def kTournamentSelect {α : Type*}
    (eval : α → ℝ) (default : α) : List α → α
  | [] => default
  | x₀ :: rest => rest.foldl (fun best x ↦ if eval x < eval best then x else best) x₀

lemma kTournamentSelect_prop {α : Type*} (eval : α → ℝ) (P : α → Prop) {default : α}
    (hdef : P default) {cands : List α} (hcands : ∀ x ∈ cands, P x) :
    P (kTournamentSelect eval default cands) := by
  cases cands with
  | nil => exact hdef
  | cons x₀ rest =>
    dsimp only [kTournamentSelect]
    have hfold : ∀ (l : List α) (acc : α), P acc → (∀ x ∈ l, P x) →
        P (l.foldl (fun best x ↦ if eval x < eval best then x else best) acc) := by
      intro l; induction l with
      | nil => intro acc hacc _; exact hacc
      | cons a l ih =>
        intro acc hacc hl; refine ih _ ?_ (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
        dsimp only; split_ifs <;> [exact hl a (List.mem_cons_self ..); exact hacc]
    exact hfold rest x₀ (hcands x₀ (List.mem_cons_self ..))
      fun x hx ↦ hcands x (List.mem_cons_of_mem _ hx)

/-- `K`-way tournament selection preserves leader feasibility when the fallback and all
tournament candidates are leader-feasible. -/
theorem kTournamentSelect_leaderFeasible {V : Type*} [Fintype V] (inst : OIGInstance V)
    (eval : (V → ℝ) → ℝ) {default : V → ℝ} (hdef : inst.LeaderFeasible default)
    {cands : List (V → ℝ)} (hcands : ∀ z ∈ cands, inst.LeaderFeasible z) :
    inst.LeaderFeasible (kTournamentSelect eval default cands) :=
  kTournamentSelect_prop eval inst.LeaderFeasible hdef hcands

/-- Candidate entry in the lazy priority queue of `Greedy` (`IOG.tex`, line 556). -/
structure GreedyEntry (V : Type*) where
  /-- Candidate vertex. -/
  v : V
  /-- Cached marginal gain (estimated reduction in follower profit upon interdicting `v`). -/
  gain : ℝ
  /-- Whether `gain` was computed after the most recent interdiction decision. -/
  updated : Bool

/-- Trace specification for one call to `Greedy`: tie-breaking vertex enumeration `perm` and
sequence `skips` of coin-flip decisions (`true` = skip with probability `p_s`, `false` = recompute
marginal gain and re-insert). -/
structure GreedySpec (V : Type*) [Fintype V] where
  /-- Vertex enumeration order used for initial marginal-gain computation. -/
  perm : Fin (Fintype.card V) ≃ V
  /-- Lazy skipping decisions (`true` drops an outdated candidate; `false` recomputes). -/
  skips : List Bool

/-- Inserts `e` into a `GreedyEntry` list sorted in nonincreasing order of `gain`. -/
@[expose] noncomputable def insertGreedyDesc {V : Type*} (e : GreedyEntry V) :
    List (GreedyEntry V) → List (GreedyEntry V)
  | [] => [e]
  | h :: t => by
    classical exact if h.gain ≤ e.gain then e :: h :: t else h :: insertGreedyDesc e t

private lemma insertGreedyDesc_perm {V : Type*} (e : GreedyEntry V) (l : List (GreedyEntry V)) :
    (insertGreedyDesc e l).Perm (e :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons h t ih =>
    classical
    dsimp only [insertGreedyDesc]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons h).trans (List.Perm.swap e h t)

private lemma insertGreedyDesc_filter_not_updated {V : Type*} {e : GreedyEntry V}
    (he : e.updated = true) (l : List (GreedyEntry V)) :
    ((insertGreedyDesc e l).filter (fun x ↦ !x.updated)).length =
      (l.filter (fun x ↦ !x.updated)).length := by
  have hp : ((insertGreedyDesc e l).filter (fun x ↦ !x.updated)).Perm
      ((e :: l).filter (fun x ↦ !x.updated)) :=
    (insertGreedyDesc_perm e l).filter _
  rw [hp.length_eq, List.filter_cons, he]
  simp

/-- Computes initial marginal gains via `EstimateObjective` for all vertices along `σ` and sorts
them in decreasing order of gain. -/
@[expose] noncomputable def greedyInitQueue {V : Type*} [Fintype V] (inst : OIGInstance V)
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) (poolMax : ℕ)
    (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) (σ : Fin (Fintype.card V) ≃ V) :
    List (GreedyEntry V) × List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) := by
  classical
  let r₀ := estimateObjectiveUpdatePool inst 0 pool repairOrder rounds poolMax
  let built := (List.ofFn σ).foldl
    (fun (acc : List (GreedyEntry V) × List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) v ↦
      let rv := estimateObjectiveUpdatePool inst (Function.update (0 : V → ℝ) v 1) acc.2
        repairOrder rounds poolMax
      (⟨v, r₀.1 - rv.1, true⟩ :: acc.1, rv.2))
    ([], r₀.2)
  exact (built.1.mergeSort (fun a b ↦ decide (b.gain ≤ a.gain)), built.2)

private lemma greedyInitQueue_inv {V : Type*} [Fintype V] (inst : OIGInstance V)
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) (poolMax : ℕ)
    {pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hpool : ∀ c ∈ pool, inst.FeasibleTour c) (σ : Fin (Fintype.card V) ≃ V) :
    let res := greedyInitQueue inst repairOrder rounds poolMax pool σ
    (∀ c ∈ res.2, inst.FeasibleTour c) ∧ (res.1.map (·.v)).Nodup := by
  classical
  dsimp only [greedyInitQueue]
  have hr₀ : ∀ c ∈ (estimateObjectiveUpdatePool inst 0 pool repairOrder rounds poolMax).2,
      inst.FeasibleTour c :=
    estimateObjectiveUpdatePool_feasible inst 0 hpool repairOrder rounds poolMax
  have hfold : ∀ (l : List V) (acc : List (GreedyEntry V))
      (pl : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))),
      (∀ c ∈ pl, inst.FeasibleTour c) → (acc.map (·.v)).Nodup → l.Nodup →
      (∀ x ∈ l, x ∉ acc.map (·.v)) →
      let res := l.foldl (fun (a : List (GreedyEntry V) × _) v ↦
        let rv := estimateObjectiveUpdatePool inst (Function.update (0 : V → ℝ) v 1) a.2
          repairOrder rounds poolMax
        (⟨v, (estimateObjectiveUpdatePool inst 0 pool repairOrder rounds poolMax).1 - rv.1,
          true⟩ :: a.1, rv.2)) (acc, pl)
      (∀ c ∈ res.2, inst.FeasibleTour c) ∧ (res.1.map (·.v)).Nodup := by
    intro l
    induction l with
    | nil => intro acc pl hpl hnd _ _; exact ⟨hpl, hnd⟩
    | cons v vs ih =>
      intro acc pl hpl hnd hnodup hdisj
      have hnodup' := List.nodup_cons.mp hnodup
      refine ih _ _ (estimateObjectiveUpdatePool_feasible inst _ hpl repairOrder rounds poolMax)
        (by
          simp only [List.map_cons, List.nodup_cons]
          exact ⟨hdisj v (List.mem_cons_self ..), hnd⟩)
        hnodup'.2 (fun x hx hmem ↦ by
          simp only [List.map_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · exact hnodup'.1 hx
          · exact hdisj x (List.mem_cons_of_mem v hx) hmem')
  have hnodup_ofFn : (List.ofFn σ).Nodup :=
    List.nodup_ofFn.mpr σ.injective
  have hbuilt := hfold (List.ofFn σ) [] _ hr₀ List.nodup_nil hnodup_ofFn (fun _ _ h ↦ by simp at h)
  refine ⟨hbuilt.1, ?_⟩
  exact ((List.mergeSort_perm _ _).map (fun x : GreedyEntry V ↦ x.v)).nodup_iff.mpr hbuilt.2

/-- Lazy marginal-gain greedy loop: interdicts updated head candidates, or skips/recomputes outdated
candidates according to `skips` until `leaderBudget` is reached or `queue` empties. -/
@[expose] noncomputable def greedyLoop {V : Type*} [Fintype V] (inst : OIGInstance V)
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) (poolMax : ℕ)
    (z : V → ℝ) (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (queue : List (GreedyEntry V)) (skips : List Bool) :
    (V → ℝ) × List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) := by
  classical
  exact match queue with
  | [] => (z, pool)
  | e :: rest =>
    if ∑ u : V, z u + 1 ≤ inst.leaderBudget then
      if e.updated then
        let z' := Function.update z e.v 1
        let rest' := rest.map fun x ↦ ⟨x.v, x.gain, false⟩
        greedyLoop inst repairOrder rounds poolMax z' pool rest' skips
      else
        match skips with
        | true :: skips' =>
          greedyLoop inst repairOrder rounds poolMax z pool rest skips'
        | false :: skips' =>
          let (estCur, pool₁) :=
            estimateObjectiveUpdatePool inst z pool repairOrder rounds poolMax
          let (estNext, pool₂) :=
            estimateObjectiveUpdatePool inst (Function.update z e.v 1) pool₁ repairOrder
              rounds poolMax
          let e' : GreedyEntry V := ⟨e.v, estCur - estNext, true⟩
          greedyLoop inst repairOrder rounds poolMax z pool₂ (insertGreedyDesc e' rest) skips'
        | [] =>
          let (estCur, pool₁) :=
            estimateObjectiveUpdatePool inst z pool repairOrder rounds poolMax
          let (estNext, pool₂) :=
            estimateObjectiveUpdatePool inst (Function.update z e.v 1) pool₁ repairOrder
              rounds poolMax
          let e' : GreedyEntry V := ⟨e.v, estCur - estNext, true⟩
          greedyLoop inst repairOrder rounds poolMax z pool₂ (insertGreedyDesc e' rest) []
    else (z, pool)
termination_by (queue.length, (queue.filter (fun x ↦ !x.updated)).length)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp)
  · exact Prod.Lex.left _ _ (by simp)
  · rw [(insertGreedyDesc_perm _ _).length_eq]
    refine Prod.Lex.right _ ?_
    have huf : e.updated = false := Bool.eq_false_iff.mpr ‹¬e.updated = true›
    rw [insertGreedyDesc_filter_not_updated rfl rest, List.filter_cons, huf]
    simp
  · rw [(insertGreedyDesc_perm _ _).length_eq]
    refine Prod.Lex.right _ ?_
    have huf : e.updated = false := Bool.eq_false_iff.mpr ‹¬e.updated = true›
    rw [insertGreedyDesc_filter_not_updated rfl rest, List.filter_cons, huf]
    simp

private lemma greedyLoop_inv {V : Type*} [Fintype V] (inst : OIGInstance V)
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) (poolMax : ℕ) :
    ∀ (n k : ℕ) (queue : List (GreedyEntry V)) (z : V → ℝ)
      (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) (skips : List Bool),
      queue.length = n → (queue.filter (fun x ↦ !x.updated)).length = k →
      inst.LeaderFeasible z → (∀ c ∈ pool, inst.FeasibleTour c) →
      (queue.map (·.v)).Nodup → (∀ e ∈ queue, z e.v = 0) →
      inst.LeaderFeasible
        (greedyLoop inst repairOrder rounds poolMax z pool queue skips).1 ∧
      ∀ c ∈ (greedyLoop inst repairOrder rounds poolMax z pool queue skips).2,
        inst.FeasibleTour c := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih_len =>
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih_upd =>
      intro queue z pool skips hn hk hz hpool hnodup hz0
      cases queue with
      | nil =>
        rw [greedyLoop.eq_def]
        exact ⟨hz, hpool⟩
      | cons e rest =>
        rw [greedyLoop.eq_def]
        dsimp only
        by_cases hbud : ∑ u : V, z u + 1 ≤ inst.leaderBudget
        · simp only [hbud, ↓reduceIte]
          have hnodup' : e.v ∉ rest.map (·.v) ∧ (rest.map (·.v)).Nodup := by
            simpa [List.map_cons, List.nodup_cons] using hnodup
          by_cases hupd : e.updated = true
          · simp only [hupd, ↓reduceIte]
            have hzev : z e.v = 0 := hz0 e (List.mem_cons_self ..)
            have hz'_bin : Optimization.IsBinaryVec (Function.update z e.v 1) := fun u ↦ by
              by_cases hu : u = e.v
              · subst hu; simp
              · rw [Function.update_of_ne hu]; exact hz.1 u
            have hz'_sum : ∑ u : V, Function.update z e.v 1 u ≤ inst.leaderBudget := by
              have h1 := Finset.add_sum_erase Finset.univ (Function.update z e.v 1)
                (Finset.mem_univ e.v)
              have h2 := Finset.add_sum_erase Finset.univ z (Finset.mem_univ e.v)
              have hcongr : ∑ u ∈ Finset.univ.erase e.v, Function.update z e.v 1 u =
                  ∑ u ∈ Finset.univ.erase e.v, z u :=
                Finset.sum_congr rfl fun u hu ↦
                  Function.update_of_ne (Finset.ne_of_mem_erase hu) 1 z
              simp only [Function.update_self] at h1
              rw [hcongr] at h1
              linarith
            have hrest'_nodup :
                ((rest.map fun x ↦ (⟨x.v, x.gain, false⟩ : GreedyEntry V)).map (·.v)).Nodup := by
              simpa [List.map_map, Function.comp_def] using hnodup'.2
            have hrest'_z0 :
                ∀ x ∈ rest.map (fun x ↦ (⟨x.v, x.gain, false⟩ : GreedyEntry V)),
                Function.update z e.v 1 x.v = 0 := by
              intro x hx
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              have hne : y.v ≠ e.v := fun heq ↦ hnodup'.1 (heq ▸ List.mem_map_of_mem hy)
              rw [Function.update_of_ne hne]
              exact hz0 y (List.mem_cons_of_mem e hy)
            exact ih_len rest.length (by rw [← hn]; simp) _
              (rest.map fun x ↦ (⟨x.v, x.gain, false⟩ : GreedyEntry V))
              (Function.update z e.v 1) pool skips
              (by simp) rfl ⟨hz'_bin, hz'_sum⟩ hpool hrest'_nodup hrest'_z0
          · simp only [hupd]
            have huf : e.updated = false := Bool.eq_false_iff.mpr hupd
            have hrecomp : ∀ skips_next : List Bool,
                let r₁ := estimateObjectiveUpdatePool inst z pool repairOrder rounds poolMax
                let r₂ := estimateObjectiveUpdatePool inst (Function.update z e.v 1) r₁.2
                  repairOrder rounds poolMax
                let e' : GreedyEntry V := ⟨e.v, r₁.1 - r₂.1, true⟩
                inst.LeaderFeasible (greedyLoop inst repairOrder rounds poolMax z r₂.2
                  (insertGreedyDesc e' rest) skips_next).1 ∧
                ∀ c ∈ (greedyLoop inst repairOrder rounds poolMax z r₂.2
                  (insertGreedyDesc e' rest) skips_next).2, inst.FeasibleTour c := by
              intro skips_next
              set r₁ := estimateObjectiveUpdatePool inst z pool repairOrder rounds poolMax
              set r₂ := estimateObjectiveUpdatePool inst (Function.update z e.v 1) r₁.2
                repairOrder rounds poolMax
              let e' : GreedyEntry V := ⟨e.v, r₁.1 - r₂.1, true⟩
              have hpool₁ := estimateObjectiveUpdatePool_feasible inst z hpool repairOrder
                rounds poolMax
              have hpool₂ := estimateObjectiveUpdatePool_feasible inst (Function.update z e.v 1)
                hpool₁ repairOrder rounds poolMax
              have hperm := insertGreedyDesc_perm e' rest
              have hnodup'' : ((insertGreedyDesc e' rest).map (·.v)).Nodup :=
                (hperm.map (·.v)).nodup_iff.mpr hnodup
              have hz0' : ∀ x ∈ insertGreedyDesc e' rest, z x.v = 0 := by
                intro x hx
                rcases List.mem_cons.mp (hperm.subset hx) with rfl | hx'
                · exact hz0 e (List.mem_cons_self ..)
                · exact hz0 x (List.mem_cons_of_mem e hx')
              have hk_lt : ((insertGreedyDesc e' rest).filter (fun x ↦ !x.updated)).length < k := by
                rw [← hk, insertGreedyDesc_filter_not_updated rfl rest, List.filter_cons, huf]
                simp
              exact ih_upd _ hk_lt (insertGreedyDesc e' rest) z r₂.2 skips_next
                (by rw [← hn, hperm.length_eq]; simp) rfl hz hpool₂ hnodup'' hz0'
            cases skips with
            | nil => exact hrecomp []
            | cons b skips' =>
              cases b
              · exact hrecomp skips'
              · exact ih_len rest.length (by rw [← hn]; simp) _ rest z pool skips'
                  rfl rfl hz hpool hnodup'.2 (fun x hx ↦ hz0 x (List.mem_cons_of_mem e hx))
        · simp only [hbud, ↓reduceIte]
          exact ⟨hz, hpool⟩

/-- Lazy marginal-gain greedy initializer `Greedy()` of `GeneticAlgorithm` (`IOG.tex`, line 556):
computes initial `EstimateObjective` marginal gains for all vertices, sorts in decreasing order,
and lazily recomputes or skips outdated candidates according to `spec.skips` until `leaderBudget`
is reached or the list is exhausted, returning `(z, updatedPool)`. -/
@[expose] noncomputable def greedyLeader {V : Type*} [Fintype V]
    (inst : OIGInstance V) (repairOrder : List V)
    (rounds : List (List (FolImprovementOp V))) (poolMax : ℕ)
    (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) (spec : GreedySpec V) :
    (V → ℝ) × List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :=
  let init := greedyInitQueue inst repairOrder rounds poolMax pool spec.perm
  greedyLoop inst repairOrder rounds poolMax 0 init.2 init.1 spec.skips

theorem greedyLeader_inv {V : Type*} [Fintype V] (inst : OIGInstance V)
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) (poolMax : ℕ)
    {pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hpool : ∀ c ∈ pool, inst.FeasibleTour c) (spec : GreedySpec V) :
    inst.LeaderFeasible (greedyLeader inst repairOrder rounds poolMax pool spec).1 ∧
    ∀ c ∈ (greedyLeader inst repairOrder rounds poolMax pool spec).2, inst.FeasibleTour c := by
  have hinit := greedyInitQueue_inv inst repairOrder rounds poolMax hpool spec.perm
  exact greedyLoop_inv inst repairOrder rounds poolMax _ _ _ 0 _ spec.skips
    rfl rfl inst.leaderFeasible_zero hinit.1 hinit.2 (fun _ _ ↦ rfl)

theorem greedyLeader_leaderFeasible {V : Type*} [Fintype V] (inst : OIGInstance V)
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) (poolMax : ℕ)
    {pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hpool : ∀ c ∈ pool, inst.FeasibleTour c) (spec : GreedySpec V) :
    inst.LeaderFeasible (greedyLeader inst repairOrder rounds poolMax pool spec).1 :=
  (greedyLeader_inv inst repairOrder rounds poolMax hpool spec).1

/-! ### Steady-state `GeneticAlgorithm` with periodic re-evaluation and `(SEP)` post-processing -/

/-- Individual in `GeneticAlgorithm`: leader interdiction vector paired with its cached
`EstimateObjective` fitness. -/
abbrev GAInd (V : Type*) := (V → ℝ) × ℝ

/-- Parameters for one steady-state iteration of `GeneticAlgorithm`: two tournament index lists,
crossover permutation and cutoff, and `0/1/2`-bit mutation flip set (`flipCard : flipSet.card ≤ 2`).
-/
structure GAStepSpec (V : Type*) [Fintype V] where
  /-- Population indices sampled for the first `K`-way tournament. -/
  tourn1 : List ℕ
  /-- Population indices sampled for the second `K`-way tournament. -/
  tourn2 : List ℕ
  /-- Vertex ordering used by one-point crossover and tie-breaking in smallest-prize repair. -/
  perm : Fin (Fintype.card V) ≃ V
  /-- One-point crossover cutoff index. -/
  cut : ℕ
  /-- Vertex subset whose interdiction bits are flipped by mutation (`0`, `1`, or `2` bits). -/
  flipSet : Finset V
  /-- Bound enforcing `0`, `1`, or `2` bit flips per mutation (`IOG.tex`, line 558). -/
  flipCard : flipSet.card ≤ 2

/-- Steady-state state of `GeneticAlgorithm`: population `pop` of `(z, cachedEst)` pairs,
dynamically updated follower tour pool `pool`, and `1`-indexed iteration counter `iter`. -/
structure GAState (V : Type*) where
  /-- Current population of `(z, est)` pairs. -/
  pop : List (GAInd V)
  /-- Dynamically updated pool $\mathcal{C}$ of feasible follower tours. -/
  pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))
  /-- Iteration index `it` (for periodic `it % 10 == 0` re-evaluation). -/
  iter : ℕ

private lemma mem_of_mem_eraseIdx {α : Type*} {l : List α} {n : ℕ} {a : α}
    (h : a ∈ l.eraseIdx n) : a ∈ l := by
  induction l generalizing n with
  | nil => simp at h
  | cons _ _ ih => cases n with
    | zero => exact List.mem_cons_of_mem _ (by simpa using h)
    | succ n => rcases List.mem_cons.mp (by simpa using h) with rfl | h' <;>
        [exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (ih h')]

/-- Re-evaluates all individuals in a list using `estimateObjectiveUpdatePool`, threading the
dynamic tour pool `pool`. -/
@[expose] noncomputable def reevalAll {V : Type*} [Fintype V]
    (inst : OIGInstance V) (repairOrder : List V) (rounds : List (List (FolImprovementOp V)))
    (poolMax : ℕ) (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) :
    List (GAInd V) → List (GAInd V) × List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))
  | [] => ([], pool)
  | ind :: rest =>
    let (est, pool₁) := estimateObjectiveUpdatePool inst ind.1 pool repairOrder rounds poolMax
    let (rest', pool₂) := reevalAll inst repairOrder rounds poolMax pool₁ rest
    ((ind.1, est) :: rest', pool₂)

private lemma reevalAll_inv {V : Type*} [Fintype V] (inst : OIGInstance V)
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) (poolMax : ℕ)
    (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (hpool : ∀ c ∈ pool, inst.FeasibleTour c) (l : List (GAInd V))
    (hl : ∀ ind ∈ l, inst.LeaderFeasible ind.1) :
    (∀ ind ∈ (reevalAll inst repairOrder rounds poolMax pool l).1, inst.LeaderFeasible ind.1) ∧
    (∀ c ∈ (reevalAll inst repairOrder rounds poolMax pool l).2, inst.FeasibleTour c) := by
  induction l generalizing pool with
  | nil => exact ⟨(fun _ h ↦ by cases h), hpool⟩
  | cons ind rest ih =>
    dsimp only [reevalAll]
    have hpool₁ := estimateObjectiveUpdatePool_feasible inst ind.1 hpool repairOrder rounds poolMax
    have hrec := ih _ hpool₁ (fun x hx ↦ hl x (List.mem_cons_of_mem ind hx))
    refine ⟨fun x hx ↦ ?_, hrec.2⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hl ind (List.mem_cons_self ..)
    · exact hrec.1 x hx'

/-- Re-evaluates the `k` fittest individuals in `pop` (smallest cached `.2`) using
`estimateObjectiveUpdatePool` and leaves the remaining individuals untouched (`IOG.tex`, line 540).
-/
@[expose] noncomputable def reevalTopK {V : Type*} [Fintype V]
    (inst : OIGInstance V) (repairOrder : List V) (rounds : List (List (FolImprovementOp V)))
    (poolMax k : ℕ) (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (pop : List (GAInd V)) :
    List (GAInd V) × List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) := by
  classical
  let sorted := pop.mergeSort (fun a b ↦ decide (a.2 ≤ b.2))
  let (top', pool') := reevalAll inst repairOrder rounds poolMax pool (sorted.take k)
  exact (top' ++ sorted.drop k, pool')

private lemma reevalTopK_inv {V : Type*} [Fintype V] (inst : OIGInstance V)
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) (poolMax k : ℕ)
    (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (hpool : ∀ c ∈ pool, inst.FeasibleTour c) (pop : List (GAInd V))
    (hpop : ∀ ind ∈ pop, inst.LeaderFeasible ind.1) :
    (∀ ind ∈ (reevalTopK inst repairOrder rounds poolMax k pool pop).1,
      inst.LeaderFeasible ind.1) ∧
    (∀ c ∈ (reevalTopK inst repairOrder rounds poolMax k pool pop).2, inst.FeasibleTour c) := by
  classical
  dsimp only [reevalTopK]
  set sorted := pop.mergeSort (fun a b ↦ decide (a.2 ≤ b.2))
  have hsorted : ∀ ind ∈ sorted, inst.LeaderFeasible ind.1 := fun ind hind ↦
    hpop ind ((List.mergeSort_perm pop _).mem_iff.mp hind)
  have htake : ∀ ind ∈ sorted.take k, inst.LeaderFeasible ind.1 := fun ind hind ↦
    hsorted ind (List.mem_of_mem_take hind)
  have hdrop : ∀ ind ∈ sorted.drop k, inst.LeaderFeasible ind.1 := fun ind hind ↦
    hsorted ind (List.mem_of_mem_drop hind)
  have hre := reevalAll_inv inst repairOrder rounds poolMax pool hpool (sorted.take k) htake
  refine ⟨fun ind hind ↦ ?_, hre.2⟩
  rcases List.mem_append.mp hind with h1 | h2
  · exact hre.1 ind h1
  · exact hdrop ind h2

/-- Single steady-state iteration of `GeneticAlgorithm`: periodically re-evaluates the `kReeval`
fittest individuals when `iter % 10 == 0`, selects two parents via `K-Tournament`, applies
one-point crossover, `0/1/2`-bit mutation, and smallest-prize repair, evaluates fitness with
dynamic pool insertion, and performs steady-state worst-individual replacement. -/
@[expose] noncomputable def gaStep {V : Type*} [Fintype V]
    (inst : OIGInstance V) (repairOrder : List V) (rounds : List (List (FolImprovementOp V)))
    (poolMax kReeval pMax : ℕ) (st : GAState V) (step : GAStepSpec V) : GAState V := by
  classical
  let (pop₁, pool₁) := if st.iter % 10 == 0 then
    reevalTopK inst repairOrder rounds poolMax kReeval st.pool st.pop
    else (st.pop, st.pool)
  let fallback : GAInd V := pop₁.headD (0, 0)
  let p₁ := kTournamentSelect (·.2) fallback (step.tourn1.filterMap (pop₁[·]?))
  let p₂ := kTournamentSelect (·.2) fallback (step.tourn2.filterMap (pop₁[·]?))
  let zChild := repairLeader inst step.perm
    (mutateFlip step.flipSet (onePointCrossover step.perm step.cut p₁.1 p₂.1))
  let (estChild, pool₂) :=
    estimateObjectiveUpdatePool inst zChild pool₁ repairOrder rounds poolMax
  let worstIdx : ℕ := match pop₁ with
    | [] => 0
    | x :: xs => ((xs.zipIdx 1).foldl
        (fun best (p : GAInd V × ℕ) ↦ if best.1.2 < p.1.2 then p else best) (x, 0)).2
  let pop₂ :=
    if pop₁.length < pMax then (zChild, estChild) :: pop₁
    else (zChild, estChild) :: pop₁.eraseIdx worstIdx
  exact ⟨pop₂, pool₂, st.iter + 1⟩

private lemma gaStep_inv {V : Type*} [Fintype V] (inst : OIGInstance V)
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V)))
    (poolMax kReeval pMax : ℕ) {st : GAState V}
    (hpop : ∀ ind ∈ st.pop, inst.LeaderFeasible ind.1)
    (hpool : ∀ c ∈ st.pool, inst.FeasibleTour c) (step : GAStepSpec V) :
    (∀ ind ∈ (gaStep inst repairOrder rounds poolMax kReeval pMax st step).pop,
      inst.LeaderFeasible ind.1) ∧
    (∀ c ∈ (gaStep inst repairOrder rounds poolMax kReeval pMax st step).pool,
      inst.FeasibleTour c) := by
  classical
  dsimp only [gaStep]
  have h1 : (∀ ind ∈ (if st.iter % 10 == 0 then
        reevalTopK inst repairOrder rounds poolMax kReeval st.pool st.pop
        else (st.pop, st.pool)).1, inst.LeaderFeasible ind.1) ∧
      (∀ c ∈ (if st.iter % 10 == 0 then
        reevalTopK inst repairOrder rounds poolMax kReeval st.pool st.pop
        else (st.pop, st.pool)).2, inst.FeasibleTour c) := by
    split_ifs
    · exact reevalTopK_inv inst repairOrder rounds poolMax kReeval st.pool hpool st.pop hpop
    · exact ⟨hpop, hpool⟩
  set pop₁ := (if st.iter % 10 == 0 then
    reevalTopK inst repairOrder rounds poolMax kReeval st.pool st.pop
    else (st.pop, st.pool)).1
  set pool₁ := (if st.iter % 10 == 0 then
    reevalTopK inst repairOrder rounds poolMax kReeval st.pool st.pop
    else (st.pop, st.pool)).2
  have hfb : inst.LeaderFeasible (pop₁.headD ((0 : V → ℝ), (0 : ℝ))).1 := by
    cases h : pop₁ with
    | nil => exact inst.leaderFeasible_zero
    | cons x xs => exact h1.1 x (h ▸ List.mem_cons_self ..)
  have hfm : ∀ l : List ℕ, ∀ ind ∈ l.filterMap (pop₁[·]?), inst.LeaderFeasible ind.1 := by
    intro l ind hind; obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hind
    exact h1.1 ind (List.mem_of_getElem? hi)
  have hp₁ := kTournamentSelect_prop (·.2) (fun ind : GAInd V ↦ inst.LeaderFeasible ind.1)
    hfb (hfm step.tourn1)
  have hp₂ := kTournamentSelect_prop (·.2) (fun ind : GAInd V ↦ inst.LeaderFeasible ind.1)
    hfb (hfm step.tourn2)
  set zChild := repairLeader inst step.perm
    (mutateFlip step.flipSet (onePointCrossover step.perm step.cut
      (kTournamentSelect (·.2) (pop₁.headD (0, 0)) (step.tourn1.filterMap (pop₁[·]?))).1
      (kTournamentSelect (·.2) (pop₁.headD (0, 0)) (step.tourn2.filterMap (pop₁[·]?))).1))
  have hchild : inst.LeaderFeasible zChild :=
    repairLeader_leaderFeasible inst step.perm
      (isBinaryVec_mutateFlip step.flipSet
        (isBinaryVec_onePointCrossover step.perm step.cut hp₁.1 hp₂.1))
  have hpool₂ := estimateObjectiveUpdatePool_feasible inst zChild h1.2 repairOrder rounds poolMax
  refine ⟨fun ind hind ↦ ?_, hpool₂⟩
  split_ifs at hind
  · rcases List.mem_cons.mp hind with rfl | hmem
    · exact hchild
    · exact h1.1 ind hmem
  · rcases List.mem_cons.mp hind with rfl | hmem
    · exact hchild
    · exact h1.1 ind (mem_of_mem_eraseIdx hmem)

/-- Full `GeneticAlgorithm` procedure (`IOG.tex`, Algorithm 3, lines 522–554):
1. Builds initial population via `greedyLeader` on `greedySpecs` (threading the dynamic pool).
2. Evaluates initial individuals via `estimateObjectiveUpdatePool`.
3. Executes steady-state iterations `steps` (`gaStep`, with every-10-iteration top-`kReeval`
   re-evaluation and dynamic pool insertion up to `poolMax`).
4. Re-evaluates all individuals on the final pool and returns the fittest `zBest` together with
   `estimateObjective inst zBest finalPool repairOrder rounds`. -/
@[expose] noncomputable def geneticAlgorithm {V : Type*} [Fintype V]
    (inst : OIGInstance V) (initPool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V)))
    (poolMax kReeval pMax : ℕ) (greedySpecs : List (GreedySpec V))
    (steps : List (GAStepSpec V)) : (V → ℝ) × ℝ :=
  let (initVecs, pool₁) := greedySpecs.foldl
    (fun (acc : List (V → ℝ) × List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) spec ↦
      let (z, pool') := greedyLeader inst repairOrder rounds poolMax acc.2 spec
      (z :: acc.1, pool'))
    ([], initPool)
  let (initPop, pool₂) := reevalAll inst repairOrder rounds poolMax pool₁
    (initVecs.map fun z ↦ (z, 0))
  let finalSt := steps.foldl (gaStep inst repairOrder rounds poolMax kReeval pMax)
    ⟨initPop, pool₂, 1⟩
  let (finalPop, finalPool) := reevalAll inst repairOrder rounds poolMax finalSt.pool finalSt.pop
  let evalFinal : (V → ℝ) → ℝ := fun z ↦
    estimateObjective inst z finalPool repairOrder rounds
  let zBest := kTournamentSelect evalFinal 0 (finalPop.map (·.1))
  (zBest, evalFinal zBest)

/-- Bilevel soundness and bounding theorem for `GeneticAlgorithm`: on any nonempty-tour instance
and feasible initial pool, the returned leader vector `zBest` is `LeaderFeasible`, provides a valid
upper bound `inst.optValOIGB ≤ inst.valueFn zBest`, and its estimated value `estVal` satisfies
`estVal ≤ inst.valueFn zBest`. -/
theorem geneticAlgorithm_bilevel_feasible_and_upper_bound {V : Type*} [Fintype V]
    (inst : OIGInstance V) (hft : inst.feasibleTourFinset.Nonempty)
    {initPool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hpool : ∀ c ∈ initPool, inst.FeasibleTour c) (repairOrder : List V)
    (rounds : List (List (FolImprovementOp V))) (poolMax kReeval pMax : ℕ)
    (greedySpecs : List (GreedySpec V)) (steps : List (GAStepSpec V)) :
    let res := geneticAlgorithm inst initPool repairOrder rounds poolMax kReeval pMax
      greedySpecs steps
    inst.LeaderFeasible res.1 ∧ inst.optValOIGB ≤ inst.valueFn res.1 ∧
      res.2 ≤ inst.valueFn res.1 := by
  intro res
  have hgreedy : ∀ (gs : List (GreedySpec V))
      (acc : List (V → ℝ) × List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))),
      (∀ z ∈ acc.1, inst.LeaderFeasible z) → (∀ c ∈ acc.2, inst.FeasibleTour c) →
      let out := gs.foldl
        (fun (a : List (V → ℝ) × List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) spec ↦
          let (z, p') := greedyLeader inst repairOrder rounds poolMax a.2 spec
          (z :: a.1, p')) acc
      (∀ z ∈ out.1, inst.LeaderFeasible z) ∧ (∀ c ∈ out.2, inst.FeasibleTour c) := by
    intro gs
    induction gs with
    | nil => intro acc h1 h2; exact ⟨h1, h2⟩
    | cons spec _ ih =>
      intro acc h1 h2
      have hg := greedyLeader_inv inst repairOrder rounds poolMax h2 spec
      refine ih _ (fun z hz ↦ ?_) hg.2
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hg.1
      · exact h1 z hz'
  set initPair := greedySpecs.foldl
    (fun (acc : List (V → ℝ) × List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) spec ↦
      let (z, pool') := greedyLeader inst repairOrder rounds poolMax acc.2 spec
      (z :: acc.1, pool'))
    ([], initPool)
  have hinit_greedy := hgreedy greedySpecs ([], initPool) (fun _ h ↦ by cases h) hpool
  have hinit_re := reevalAll_inv inst repairOrder rounds poolMax initPair.2 hinit_greedy.2
    (initPair.1.map fun z ↦ (z, (0 : ℝ))) (fun ind hind ↦ by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hind
      exact hinit_greedy.1 z hz)
  have hsteps : ∀ (l : List (GAStepSpec V)) (st : GAState V),
      (∀ ind ∈ st.pop, inst.LeaderFeasible ind.1) → (∀ c ∈ st.pool, inst.FeasibleTour c) →
      (∀ ind ∈ (l.foldl (gaStep inst repairOrder rounds poolMax kReeval pMax) st).pop,
        inst.LeaderFeasible ind.1) ∧
      (∀ c ∈ (l.foldl (gaStep inst repairOrder rounds poolMax kReeval pMax) st).pool,
        inst.FeasibleTour c) := by
    intro l
    induction l with
    | nil => intro st h1 h2; exact ⟨h1, h2⟩
    | cons s _ ih =>
      intro st h1 h2
      have hs := gaStep_inv inst repairOrder rounds poolMax kReeval pMax h1 h2 s
      exact ih _ hs.1 hs.2
  have hfinSt := hsteps steps ⟨_, _, 1⟩ hinit_re.1 hinit_re.2
  have hfinRe := reevalAll_inv inst repairOrder rounds poolMax _ hfinSt.2 _ hfinSt.1
  have hzBest : inst.LeaderFeasible res.1 :=
    kTournamentSelect_prop _ inst.LeaderFeasible inst.leaderFeasible_zero
      (fun z hz ↦ by
        obtain ⟨ind, hind, rfl⟩ := List.mem_map.mp hz
        exact hfinRe.1 ind hind)
  exact ⟨hzBest, inst.optValOIGB_le_valueFn hzBest,
    estimateObjective_le_valueFn inst hft (fun v ↦ (hzBest.1 v).le_one) hfinRe.2
      repairOrder rounds⟩

/-- Exact `(SEP)` post-processing of `GeneticAlgorithm` (`IOG.tex`, Algorithm 3, lines 552–553):
when a feasible tour exists, solving `(SEP)` at `res.1` gives an optimal tour `γPost` attaining
`inst.valueFn res.1` with `inst.optValOIGB ≤ inst.tourProfit res.1 γPost` and `res.2 ≤ ...`. -/
theorem geneticAlgorithm_postprocess_optimalSEP {V : Type*} [Fintype V] (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty)
    {initPool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hpool : ∀ c ∈ initPool, inst.FeasibleTour c) (repairOrder : List V)
    (rounds : List (List (FolImprovementOp V))) (poolMax kReeval pMax : ℕ)
    (greedySpecs : List (GreedySpec V)) (steps : List (GAStepSpec V)) :
    let res := geneticAlgorithm inst initPool repairOrder rounds poolMax kReeval pMax
      greedySpecs steps
    ∃ γPost, inst.IsOptimalSEP res.1 γPost ∧ inst.tourProfit res.1 γPost = inst.valueFn res.1 ∧
      inst.optValOIGB ≤ inst.tourProfit res.1 γPost ∧
      res.2 ≤ inst.tourProfit res.1 γPost := by
  intro res
  have hga := geneticAlgorithm_bilevel_feasible_and_upper_bound
    inst hft hpool repairOrder rounds poolMax kReeval pMax greedySpecs steps
  obtain ⟨γPost, hopt⟩ := inst.exists_isOptimalSEP hft res.1
  have hprof := ((inst.isOptimalSEP_iff_tourProfit_eq_valueFn hft res.1 γPost).mp hopt).2
  exact ⟨γPost, hopt, hprof, hprof ▸ hga.2.1, hprof ▸ hga.2.2⟩

private lemma greedyInitQueue_pool_mono {V : Type*} [Fintype V] (inst : OIGInstance V)
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) (poolMax : ℕ)
    (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) (σ : Fin (Fintype.card V) ≃ V)
    {c₀ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hc₀ : c₀ ∈ pool) :
    c₀ ∈ (greedyInitQueue inst repairOrder rounds poolMax pool σ).2 := by
  classical
  dsimp only [greedyInitQueue]
  have hr₀ := mem_estimateObjectiveUpdatePool_of_mem inst 0 repairOrder rounds poolMax hc₀
  have hfold : ∀ (l : List V) (acc : List (GreedyEntry V))
      (pl : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))),
      c₀ ∈ pl →
      c₀ ∈ (l.foldl (fun (a : List (GreedyEntry V) × _) v ↦
        let rv := estimateObjectiveUpdatePool inst (Function.update (0 : V → ℝ) v 1) a.2
          repairOrder rounds poolMax
        (⟨v, (estimateObjectiveUpdatePool inst 0 pool repairOrder rounds poolMax).1 - rv.1,
          true⟩ :: a.1, rv.2)) (acc, pl)).2 := by
    intro l
    induction l with
    | nil => intro _ _ h; exact h
    | cons _ _ ih =>
      intro _ _ h
      exact ih _ _ (mem_estimateObjectiveUpdatePool_of_mem inst _ repairOrder rounds poolMax h)
  exact hfold (List.ofFn σ) [] _ hr₀

private lemma greedyLoop_pool_mono {V : Type*} [Fintype V] (inst : OIGInstance V)
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) (poolMax : ℕ)
    {c₀ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} :
    ∀ (n k : ℕ) (queue : List (GreedyEntry V)) (z : V → ℝ)
      (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) (skips : List Bool),
      queue.length = n → (queue.filter (fun x ↦ !x.updated)).length = k → c₀ ∈ pool →
      c₀ ∈ (greedyLoop inst repairOrder rounds poolMax z pool queue skips).2 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih_len =>
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih_upd =>
      intro queue z pool skips hn hk hc₀
      cases queue with
      | nil => rw [greedyLoop.eq_def]; exact hc₀
      | cons e rest =>
        rw [greedyLoop.eq_def]; dsimp only
        by_cases hbud : ∑ u : V, z u + 1 ≤ inst.leaderBudget
        · simp only [hbud, ↓reduceIte]
          by_cases hupd : e.updated = true
          · simp only [hupd, ↓reduceIte]
            exact ih_len rest.length (by rw [← hn]; simp) _ _ _ _ _ (by simp) rfl hc₀
          · simp only [hupd]
            have huf : e.updated = false := Bool.eq_false_iff.mpr hupd
            have hrecomp : ∀ skips_next : List Bool,
                let r₁ := estimateObjectiveUpdatePool inst z pool repairOrder rounds poolMax
                let r₂ := estimateObjectiveUpdatePool inst (Function.update z e.v 1) r₁.2
                  repairOrder rounds poolMax
                let e' : GreedyEntry V := ⟨e.v, r₁.1 - r₂.1, true⟩
                c₀ ∈ (greedyLoop inst repairOrder rounds poolMax z r₂.2
                  (insertGreedyDesc e' rest) skips_next).2 := by
              intro skips_next
              set r₁ := estimateObjectiveUpdatePool inst z pool repairOrder rounds poolMax
              set r₂ := estimateObjectiveUpdatePool inst (Function.update z e.v 1) r₁.2
                repairOrder rounds poolMax
              let e' : GreedyEntry V := ⟨e.v, r₁.1 - r₂.1, true⟩
              have hc₀₁ := mem_estimateObjectiveUpdatePool_of_mem inst z repairOrder rounds
                poolMax hc₀
              have hc₀₂ := mem_estimateObjectiveUpdatePool_of_mem inst (Function.update z e.v 1)
                repairOrder rounds poolMax hc₀₁
              have hperm := insertGreedyDesc_perm e' rest
              have hk_lt : ((insertGreedyDesc e' rest).filter (fun x ↦ !x.updated)).length < k := by
                rw [← hk, insertGreedyDesc_filter_not_updated rfl rest, List.filter_cons, huf]
                simp
              exact ih_upd _ hk_lt _ z r₂.2 skips_next
                (by rw [← hn, hperm.length_eq]; simp) rfl hc₀₂
            cases skips with
            | nil => exact hrecomp []
            | cons b skips' =>
              cases b
              · exact hrecomp skips'
              · exact ih_len rest.length (by rw [← hn]; simp) _ _ z pool skips' rfl rfl hc₀
        · simp only [hbud, ↓reduceIte]; exact hc₀

private lemma reevalAll_pool_mono {V : Type*} [Fintype V] (inst : OIGInstance V)
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V))) (poolMax : ℕ)
    {c₀ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)}
    (pool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) (l : List (GAInd V))
    (hc₀ : c₀ ∈ pool) :
    c₀ ∈ (reevalAll inst repairOrder rounds poolMax pool l).2 := by
  induction l generalizing pool with
  | nil => exact hc₀
  | cons ind _ ih =>
    exact ih _ (mem_estimateObjectiveUpdatePool_of_mem inst ind.1 repairOrder rounds poolMax hc₀)

private lemma gaStep_pool_mono {V : Type*} [Fintype V] (inst : OIGInstance V)
    (repairOrder : List V) (rounds : List (List (FolImprovementOp V)))
    (poolMax kReeval pMax : ℕ) {st : GAState V}
    {c₀ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hc₀ : c₀ ∈ st.pool)
    (step : GAStepSpec V) :
    c₀ ∈ (gaStep inst repairOrder rounds poolMax kReeval pMax st step).pool := by
  classical
  dsimp only [gaStep]
  have h1 : c₀ ∈ (if st.iter % 10 == 0 then
      reevalTopK inst repairOrder rounds poolMax kReeval st.pool st.pop
      else (st.pop, st.pool)).2 := by
    split_ifs
    · exact reevalAll_pool_mono inst repairOrder rounds poolMax st.pool _ hc₀
    · exact hc₀
  exact mem_estimateObjectiveUpdatePool_of_mem inst _ repairOrder rounds poolMax h1

/-- Any tour `c₀ ∈ initPool` remains in the final dynamic tour pool of `geneticAlgorithm`, so
any uniform lower bound over `LeaderFeasible z` on `c₀` lower-bounds `(geneticAlgorithm ...).2`.
-/
theorem geneticAlgorithm_lower_bound_of_mem_initPool {V : Type*} [Fintype V] (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty)
    {initPool : List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hpool : ∀ c ∈ initPool, inst.FeasibleTour c) (repairOrder : List V)
    (rounds : List (List (FolImprovementOp V))) (poolMax kReeval pMax : ℕ)
    (greedySpecs : List (GreedySpec V)) (steps : List (GAStepSpec V))
    {c₀ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hc₀ : c₀ ∈ initPool) {B : ℝ}
    (hB : ∀ z : V → ℝ, inst.LeaderFeasible z →
      B ≤ inst.tourProfit z (improveTourForEstimate inst z rounds
        (heuristicRepairTour inst z repairOrder c₀))) :
    B ≤ (geneticAlgorithm inst initPool repairOrder rounds poolMax kReeval pMax
      greedySpecs steps).2 := by
  have hzBest := (geneticAlgorithm_bilevel_feasible_and_upper_bound inst hft hpool repairOrder
    rounds poolMax kReeval pMax greedySpecs steps).1
  have hg : ∀ (gs : List (GreedySpec V))
      (acc : List (V → ℝ) × List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))),
      c₀ ∈ acc.2 →
      c₀ ∈ (gs.foldl (fun (a : List (V → ℝ) × _) spec ↦
        let (z, p') := greedyLeader inst repairOrder rounds poolMax a.2 spec
        (z :: a.1, p')) acc).2 := by
    intro gs
    induction gs with
    | nil => intro _ h; exact h
    | cons spec _ ih =>
      intro acc h
      exact ih _ (greedyLoop_pool_mono inst repairOrder rounds poolMax _ _ _ _ _ _ rfl rfl
        (greedyInitQueue_pool_mono inst repairOrder rounds poolMax acc.2 spec.perm h))
  set initPair := greedySpecs.foldl
    (fun (a : List (V → ℝ) × List (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))) spec ↦
      let (z, p') := greedyLeader inst repairOrder rounds poolMax a.2 spec
      (z :: a.1, p'))
    ([], initPool)
  have hc₀₁ : c₀ ∈ initPair.2 := hg greedySpecs ([], initPool) hc₀
  have hc₀₂ := reevalAll_pool_mono inst repairOrder rounds poolMax initPair.2
    (initPair.1.map fun z ↦ (z, (0 : ℝ))) hc₀₁
  have hs : ∀ (l : List (GAStepSpec V)) (st : GAState V), c₀ ∈ st.pool →
      c₀ ∈ (l.foldl (gaStep inst repairOrder rounds poolMax kReeval pMax) st).pool := by
    intro l
    induction l with
    | nil => intro _ h; exact h
    | cons s _ ih => intro st h; exact ih _ (gaStep_pool_mono inst repairOrder rounds poolMax
        kReeval pMax h s)
  set initRe := reevalAll inst repairOrder rounds poolMax initPair.2
    (initPair.1.map fun z ↦ (z, (0 : ℝ)))
  set finalSt := steps.foldl (gaStep inst repairOrder rounds poolMax kReeval pMax)
    ⟨initRe.1, initRe.2, 1⟩
  have hc₀₃ : c₀ ∈ finalSt.pool := hs steps ⟨initRe.1, initRe.2, 1⟩ hc₀₂
  have hc₀₄ := reevalAll_pool_mono inst repairOrder rounds poolMax finalSt.pool finalSt.pop hc₀₃
  exact (hB _ hzBest).trans (le_estimateObjective_of_mem inst _ repairOrder rounds hc₀₄)

end AlgorithmThree

end Papers.arxiv_2407_02959
