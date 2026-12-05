module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, Philipp Baumann, Olivier
   Goldschmidt, Yiqing Zhang, "A Fast and Effective Breakpoints Heuristic Algorithm for the
   Quadratic Knapsack Problem", arXiv:2408.12183v2, https://arxiv.org/abs/2408.12183v2, DOI:
   https://doi.org/10.1016/j.ejor.2024.12.019. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2408_12183.ParametricBreakpoints

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The QKBP Breakpoints Heuristic (`greedy-left`, `greedy-right`) and Benchmark Witnesses

This module formalizes Section 7 (`\label{sec:envelope}`, `main.tex` lines 317–333) of
Hochbaum–Baumann–Goldschmidt–Zhang (`arXiv:2408.12183`) and validates the end-to-end theory on
two concrete intended-domain QKP instances (`mixedSignInst` on `Fin 3` and `sparseFinFourInst`
on `Fin 4`):

1. **Exact marginal gain/loss ratios and $O(1)$ incremental updates**: Defines `greedyLeftDelta`
   and `greedyRightDelta`, proves both agree with `(qkpObj inst S' - qkpObj inst S) / q_i`,
   and proves exact algebraic equivalence of the incremental updates
   `δ_i := δ_i + u_{i_max, i} / q_i` (`main.tex` lines 323 and 330).
2. **`greedyLeft` and `greedyRight` procedures (`main.tex` lines 321–331)**: Formalizes total,
   terminating `greedyLeftLoop`, `greedyLeft` (including the `B < B₁` maximum-`weightedDeg` seed
   step with feasibility guard), `greedyRightRemoveLoop`, and `greedyRight` (calling `greedyLeft`
   whenever `B* < B`), proving subset invariants, budget feasibility, and empty candidate-set
   termination.
3. **Combined QKBP breakpoints heuristic (`qkbpBetweenBreakpoints`, `qkbpHeuristic`)**: Exact
   optimality at breakpoints (`main.tex` line 318), unique consecutive breakpoint pair selection
   between adjacent breakpoints (`main.tex` line 319), feasibility for all `B ≥ 0`, and upper
   bounding by `qkpOptVal inst B`.
4. **End-to-end benchmark instantiations**: Computes all nested parametric breakpoints (`∅ ⊂ {0}
   ⊂ {0, 2} ⊂ Finset.univ`, attaining the tight `n + 1 = 4` chain bound and `n = 3` nonempty
   bound), `firstBreakpointSlope = 3`, Figure 5 (`\label{fig:graph3}`) minimum-cut certificates,
   strict duality gap `qkpOptVal = 3 < 5 = concaveEnvelope` at `B = 2`, `B < B₁`
   maximum-`weightedDeg` seeding on `sparseFinFourInst` (`B = 1`, `qkpOptVal = 0`), and full
   `greedyLeft`/`greedyRight` traces recovering QKP optima on both `mixedSignInst` (`B = 2`,
   optimum `{0, 1}` = `3`) and `sparseFinFourInst` (`B = 3`, optimum `{0, 1}` = `6` regardless of
   symmetric tie-breaking).

## Main declarations

- **Argmax selection**: `Papers.arxiv_2408_12183.argMaxFinset`,
  `Papers.arxiv_2408_12183.argMaxFinset_mem`, `Papers.arxiv_2408_12183.le_argMaxFinset`,
  `Papers.arxiv_2408_12183.argMaxFinset_eq_of_strict_max`.
- **Greedy-left algorithm**: `Papers.arxiv_2408_12183.greedyLeftDelta`,
  `greedyLeftDelta_eq_div`, `cost_mul_greedyLeftDelta`,
  `Papers.arxiv_2408_12183.greedyLeftDelta_insert`, `Papers.arxiv_2408_12183.greedyLeftCandidates`,
  `Papers.arxiv_2408_12183.greedyLeftLoop`, `Papers.arxiv_2408_12183.greedyLeft`,
  `greedyLeftLoop_subset`, `greedyLeftLoop_feasible`,
  `Papers.arxiv_2408_12183.greedyLeft_feasible`.
- **Greedy-right algorithm**: `Papers.arxiv_2408_12183.greedyRightDelta`,
  `greedyRightDelta_eq_sum_all`, `greedyRightDelta_eq_div`,
  `cost_mul_greedyRightDelta`, `greedyRightDelta_erase`,
  `Papers.arxiv_2408_12183.greedyRightRemoveLoop`, `Papers.arxiv_2408_12183.greedyRight`,
  `greedyRightRemoveLoop_subset`, `greedyRight_feasible`,
  `Papers.arxiv_2408_12183.greedyRight_candidates_empty_of_lt`.
- **QKBP heuristic**: `Papers.arxiv_2408_12183.qkbpBetweenBreakpoints`,
  `Papers.arxiv_2408_12183.qkbpHeuristic`, `Papers.arxiv_2408_12183.qkbpHeuristic_feasible`,
  `Papers.arxiv_2408_12183.qkbpHeuristic_isQKPOptimal_of_breakpoint`,
  `Papers.arxiv_2408_12183.qkbpHeuristic_eq_between_of_isConsecutiveCut`,
  `Papers.arxiv_2408_12183.qkbpHeuristic_spec_of_cost_pos`.
- **Benchmark instantiations**: `Papers.arxiv_2408_12183.mixedSignInst_breakpoints`,
  `Papers.arxiv_2408_12183.mixedSignInst_firstBreakpointSlope_eq`,
  `Papers.arxiv_2408_12183.mixedSignInst_lambdaUpperBound_eq`,
  `Papers.arxiv_2408_12183.mixedSignInst_nonnegCutFinset_eq`,
  `Papers.arxiv_2408_12183.mixedSignInst_greedy_at_two`,
  `Papers.arxiv_2408_12183.sparseFinFourInst_breakpoints`,
  `Papers.arxiv_2408_12183.sparseFinFourInst_greedy_at_three`,
  `Papers.arxiv_2408_12183.sparseFinFourInst_greedyLeft_at_one`.

## Source correspondence

Corresponds to Section 7 (`\label{sec:envelope}`, `main.tex` lines 317–333) and Section 8.1
(`ub`, `main.tex` line 341) of Hochbaum–Baumann–Goldschmidt–Zhang (`arXiv:2408.12183`), plus
intended-domain benchmark instantiations.
-/

@[expose] public section

namespace Papers.arxiv_2408_12183

open Finset

/-! ### Finite argmax selection helper -/

section ArgMax

variable {V : Type*}

/-- Choice of an element in a nonempty finset `C` attaining the maximum of `f : V → ℝ`. -/
noncomputable def argMaxFinset (C : Finset V) (hC : C.Nonempty) (f : V → ℝ) : V :=
  Classical.choose (Finset.exists_mem_eq_sup' hC f)

lemma argMaxFinset_mem (C : Finset V) (hC : C.Nonempty) (f : V → ℝ) :
    argMaxFinset C hC f ∈ C :=
  (Classical.choose_spec (Finset.exists_mem_eq_sup' hC f)).1

lemma argMaxFinset_eq_sup' (C : Finset V) (hC : C.Nonempty) (f : V → ℝ) :
    f (argMaxFinset C hC f) = C.sup' hC f :=
  (Classical.choose_spec (Finset.exists_mem_eq_sup' hC f)).2.symm

lemma le_argMaxFinset (C : Finset V) (hC : C.Nonempty) (f : V → ℝ) {i : V} (hi : i ∈ C) :
    f i ≤ f (argMaxFinset C hC f) := by
  rw [argMaxFinset_eq_sup' C hC f]
  exact Finset.le_sup' f hi

/-- When `i₀ ∈ C` strictly maximizes `f` on `C`, `argMaxFinset C hC f = i₀` independently of
any choice of tie-breaking rule. -/
theorem argMaxFinset_eq_of_strict_max (C : Finset V) (hC : C.Nonempty) (f : V → ℝ)
    {i₀ : V} (hi₀ : i₀ ∈ C) (hstrict : ∀ i ∈ C, i ≠ i₀ → f i < f i₀) :
    argMaxFinset C hC f = i₀ := by
  by_contra hne
  have hlt : f (argMaxFinset C hC f) < f i₀ := hstrict _ (argMaxFinset_mem C hC f) hne
  exact hlt.not_ge (le_argMaxFinset C hC f hi₀)

end ArgMax

/-! ### `greedy-left` marginal ratios, incremental updates, and termination -/

section GreedyLeft

variable {V : Type*}

/-- Relative utility gain upon inserting node `i` into `S`:
`δ_i = (u_{ii} + ∑_{j ∈ S} u_{ij}) / q_i`. Intended for `0 < inst.cost i`. -/
noncomputable def greedyLeftDelta (inst : QKPInstance V) (S : Finset V) (i : V) : ℝ :=
  (inst.diagUtil i + ∑ j ∈ S, symmPairUtil inst i j) / inst.cost i

lemma greedyLeftDelta_def (inst : QKPInstance V) (S : Finset V) (i : V) :
    greedyLeftDelta inst S i =
      (inst.diagUtil i + ∑ j ∈ S, symmPairUtil inst i j) / inst.cost i := rfl

/-- When `i ∉ S`, `greedyLeftDelta inst S i` equals `(qkpObj inst (insert i S) - qkpObj inst S) /
inst.cost i`. -/
theorem greedyLeftDelta_eq_div [DecidableEq V] (inst : QKPInstance V) {S : Finset V} {i : V}
    (hi : i ∉ S) :
    greedyLeftDelta inst S i = (qkpObj inst (insert i S) - qkpObj inst S) / inst.cost i := by
  rw [greedyLeftDelta_def, qkpObj_insert inst hi]
  ring_nf

/-- Whenever `i ∉ S` and `inst.cost i ≠ 0`, `q_i * δ_i` recovers the exact objective increment
`qkpObj inst (insert i S) - qkpObj inst S`. -/
theorem cost_mul_greedyLeftDelta [DecidableEq V] (inst : QKPInstance V) {S : Finset V} {i : V}
    (hi : i ∉ S) (hcost : inst.cost i ≠ 0) :
    inst.cost i * greedyLeftDelta inst S i = qkpObj inst (insert i S) - qkpObj inst S := by
  rw [greedyLeftDelta_eq_div inst hi, mul_div_cancel₀ _ hcost]

/-- Incremental `greedy-left` update rule: inserting `iMax ∉ S` shifts `δ_i` by
`symmPairUtil inst iMax i / inst.cost i`. -/
theorem greedyLeftDelta_insert [DecidableEq V] (inst : QKPInstance V) {S : Finset V}
    {iMax i : V} (hiMax : iMax ∉ S) :
    greedyLeftDelta inst (insert iMax S) i =
      greedyLeftDelta inst S i + symmPairUtil inst iMax i / inst.cost i := by
  rw [greedyLeftDelta_def, greedyLeftDelta_def, Finset.sum_insert hiMax,
    symmPairUtil_comm inst i iMax]
  ring

/-- Budget-feasible candidate nodes `S^C = {i ∈ V \ S | costSum inst S + q_i ≤ B}`. -/
noncomputable def greedyLeftCandidates [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (B : ℝ) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun i ↦ i ∉ S ∧ costSum inst S + inst.cost i ≤ B

@[simp, grind =]
lemma mem_greedyLeftCandidates_iff [Fintype V] [DecidableEq V] {inst : QKPInstance V}
    {B : ℝ} {S : Finset V} {i : V} :
    i ∈ greedyLeftCandidates inst B S ↔ i ∉ S ∧ costSum inst S + inst.cost i ≤ B := by
  classical simp [greedyLeftCandidates]

/-- Core `greedy-left` augmentation loop starting from `S`, repeatedly adding
`argmax_{i ∈ S^C} δ_i` until `S^C = ∅`. -/
noncomputable def greedyLeftLoop [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (B : ℝ) (S : Finset V) : Finset V :=
  if hne : (greedyLeftCandidates inst B S).Nonempty then
    let iMax := argMaxFinset (greedyLeftCandidates inst B S) hne (greedyLeftDelta inst S)
    greedyLeftLoop inst B (insert iMax S)
  else
    S
termination_by Fintype.card V - S.card
decreasing_by
  have hiMem := argMaxFinset_mem (greedyLeftCandidates inst B S) hne (greedyLeftDelta inst S)
  have hiNot : argMaxFinset (greedyLeftCandidates inst B S) hne (greedyLeftDelta inst S) ∉ S :=
    (mem_greedyLeftCandidates_iff.mp hiMem).1
  have hlt : S.card < Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card
      (Finset.ssubset_def.mpr ⟨Finset.subset_univ S, fun hsub ↦ hiNot (hsub (Finset.mem_univ _))⟩)
  rw [Finset.card_insert_of_notMem hiNot]
  omega

/-- Full `greedy-left` algorithm: when `S = ∅` (below the first positive breakpoint), seeds
`S*` with a highest-weighted-degree node (`weightedDeg inst`) when budget-feasible before running
`greedyLeftLoop`. -/
noncomputable def greedyLeft [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (B : ℝ) (S : Finset V) : Finset V :=
  if S = ∅ then
    if hne : (Finset.univ : Finset V).Nonempty then
      let iSeed := argMaxFinset Finset.univ hne (weightedDeg inst)
      if inst.cost iSeed ≤ B then greedyLeftLoop inst B {iSeed}
      else greedyLeftLoop inst B ∅
    else ∅
  else greedyLeftLoop inst B S

lemma greedyLeft_def [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (B : ℝ) (S : Finset V) :
    greedyLeft inst B S =
      if S = ∅ then
        if hne : (Finset.univ : Finset V).Nonempty then
          let iSeed := argMaxFinset Finset.univ hne (weightedDeg inst)
          if inst.cost iSeed ≤ B then greedyLeftLoop inst B {iSeed}
          else greedyLeftLoop inst B ∅
        else ∅
      else greedyLeftLoop inst B S := rfl

/-- Base case for `greedyLeftLoop` when no budget-feasible candidate remains (`S^C = ∅`). -/
theorem greedyLeftLoop_eq_self_of_empty [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    {B : ℝ} {S : Finset V} (h : greedyLeftCandidates inst B S = ∅) :
    greedyLeftLoop inst B S = S := by
  rw [greedyLeftLoop]
  simp [h]

/-- One augmentation step of `greedyLeftLoop` when `S^C` is nonempty. -/
theorem greedyLeftLoop_step_eq [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    {B : ℝ} {S : Finset V} (hne : (greedyLeftCandidates inst B S).Nonempty) :
    greedyLeftLoop inst B S =
      greedyLeftLoop inst B
        (insert (argMaxFinset (greedyLeftCandidates inst B S) hne (greedyLeftDelta inst S)) S) := by
  conv_lhs => rw [greedyLeftLoop]
  exact dite_eq_left hne

/-- `greedyLeftLoop` only adds elements to the initial set `S`. -/
theorem greedyLeftLoop_subset [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (B : ℝ) (S : Finset V) :
    S ⊆ greedyLeftLoop inst B S := by
  fun_induction greedyLeftLoop inst B S with
  | case1 S hne iMax ih => exact Finset.Subset.trans (Finset.subset_insert _ S) ih
  | case2 S _ => exact Subset.rfl

/-- Starting from a `B`-feasible set `S`, `greedyLeftLoop inst B S` remains `B`-feasible. -/
theorem greedyLeftLoop_feasible [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    {B : ℝ} {S : Finset V} (hS : IsQKPFeasible inst B S) :
    IsQKPFeasible inst B (greedyLeftLoop inst B S) := by
  fun_induction greedyLeftLoop inst B S with
  | case1 S hne iMax ih =>
    apply ih
    have hiMem := argMaxFinset_mem (greedyLeftCandidates inst B S) hne (greedyLeftDelta inst S)
    obtain ⟨hiNot, hiCost⟩ := mem_greedyLeftCandidates_iff.mp hiMem
    rw [isQKPFeasible_iff, costSum_insert inst hiNot]
    linarith
  | case2 S _ => exact hS

/-- At termination of `greedyLeftLoop`, no budget-feasible candidate remains outside the output. -/
theorem greedyLeftLoop_candidates_empty [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (B : ℝ) (S : Finset V) :
    greedyLeftCandidates inst B (greedyLeftLoop inst B S) = ∅ := by
  fun_induction greedyLeftLoop inst B S with
  | case1 S hne iMax ih => exact ih
  | case2 S hno => exact Finset.not_nonempty_iff_eq_empty.mp hno

/-- For any `0 ≤ B` and `B`-feasible `S`, `greedyLeft inst B S` is `B`-feasible. -/
theorem greedyLeft_feasible [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    {B : ℝ} (hB : 0 ≤ B) {S : Finset V} (hS : IsQKPFeasible inst B S) :
    IsQKPFeasible inst B (greedyLeft inst B S) := by
  dsimp only [greedyLeft]
  split_ifs with h0 hne hseed
  · refine greedyLeftLoop_feasible inst ?_
    rwa [isQKPFeasible_iff, costSum_def, Finset.sum_singleton]
  · exact greedyLeftLoop_feasible inst (isQKPFeasible_empty hB)
  · exact isQKPFeasible_empty hB
  · exact greedyLeftLoop_feasible inst hS

/-- At termination of `greedyLeft`, the remaining candidate set `S^C` is empty. -/
theorem greedyLeft_candidates_empty [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (B : ℝ) (S : Finset V) :
    greedyLeftCandidates inst B (greedyLeft inst B S) = ∅ := by
  dsimp only [greedyLeft]
  split_ifs with h0 hne hseed
  · exact greedyLeftLoop_candidates_empty inst B _
  · exact greedyLeftLoop_candidates_empty inst B ∅
  · ext i
    exact False.elim (hne ⟨i, Finset.mem_univ i⟩)
  · exact greedyLeftLoop_candidates_empty inst B S

end GreedyLeft

/-! ### `greedy-right` marginal ratios, incremental updates, and termination -/

section GreedyRight

variable {V : Type*}

/-- Relative utility change upon removing node `i ∈ S`:
`δ_i = -(u_{ii} + ∑_{j ∈ S \ {i}} symmPairUtil inst i j) / q_i`.
Intended for `0 < inst.cost i`. -/
noncomputable def greedyRightDelta [DecidableEq V] (inst : QKPInstance V) (S : Finset V)
    (i : V) : ℝ :=
  -(inst.diagUtil i + ∑ j ∈ S.erase i, symmPairUtil inst i j) / inst.cost i

lemma greedyRightDelta_def [DecidableEq V] (inst : QKPInstance V) (S : Finset V) (i : V) :
    greedyRightDelta inst S i =
      -(inst.diagUtil i + ∑ j ∈ S.erase i, symmPairUtil inst i j) / inst.cost i := rfl

/-- Exact agreement with `-(u_{ii} + ∑_{j ∈ S} symmPairUtil inst i j) / q_i`, including the
singleton utility `u_{ii}` alongside the off-diagonal interactions in `S`. -/
theorem greedyRightDelta_eq_sum_all [DecidableEq V] (inst : QKPInstance V) (S : Finset V)
    (i : V) :
    greedyRightDelta inst S i =
      -(inst.diagUtil i + ∑ j ∈ S, symmPairUtil inst i j) / inst.cost i := by
  rw [greedyRightDelta_def, sum_symmPairUtil_erase]

/-- When `i ∈ S`, `greedyRightDelta inst S i` equals `(qkpObj inst (S.erase i) - qkpObj inst S) /
inst.cost i`. -/
theorem greedyRightDelta_eq_div [DecidableEq V] (inst : QKPInstance V) {S : Finset V} {i : V}
    (hi : i ∈ S) :
    greedyRightDelta inst S i = (qkpObj inst (S.erase i) - qkpObj inst S) / inst.cost i := by
  rw [greedyRightDelta_def, qkpObj_erase inst hi]
  ring_nf

/-- Whenever `i ∈ S` and `inst.cost i ≠ 0`, `q_i * δ_i` recovers the exact objective change
`qkpObj inst (S.erase i) - qkpObj inst S`. -/
theorem cost_mul_greedyRightDelta [DecidableEq V] (inst : QKPInstance V) {S : Finset V} {i : V}
    (hi : i ∈ S) (hcost : inst.cost i ≠ 0) :
    inst.cost i * greedyRightDelta inst S i = qkpObj inst (S.erase i) - qkpObj inst S := by
  rw [greedyRightDelta_eq_div inst hi, mul_div_cancel₀ _ hcost]

/-- Incremental `greedy-right` update rule: removing `iMax ∈ S` increases `δ_i` for every
remaining `i ∈ S.erase iMax` by `symmPairUtil inst iMax i / inst.cost i`. -/
theorem greedyRightDelta_erase [DecidableEq V] (inst : QKPInstance V) {S : Finset V}
    {iMax i : V} (hiMax : iMax ∈ S) (hi : i ∈ S.erase iMax) :
    greedyRightDelta inst (S.erase iMax) i =
      greedyRightDelta inst S i + symmPairUtil inst iMax i / inst.cost i := by
  have hne : iMax ≠ i := (Finset.mem_erase.mp hi).1.symm
  have hiMax_erase : iMax ∈ S.erase i := Finset.mem_erase.mpr ⟨hne, hiMax⟩
  have hsum : ∑ j ∈ S.erase i, symmPairUtil inst i j =
      symmPairUtil inst i iMax + ∑ j ∈ (S.erase i).erase iMax, symmPairUtil inst i j :=
    (Finset.add_sum_erase (S.erase i) (fun j ↦ symmPairUtil inst i j) hiMax_erase).symm
  rw [greedyRightDelta_def, greedyRightDelta_def, Finset.erase_right_comm, hsum,
    symmPairUtil_comm inst i iMax]
  ring

/-- Core `greedy-right` deletion loop starting from `S` (`costSum inst S > B`), repeatedly
removing `argmin_{i ∈ S} |δ_i|` (`= argmax_{i ∈ S} (-|δ_i|)`) until `costSum inst S ≤ max B 0`. -/
noncomputable def greedyRightRemoveLoop [DecidableEq V] (inst : QKPInstance V) (B : ℝ)
    (S : Finset V) : Finset V :=
  if hgt : max B 0 < costSum inst S then
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ by
      rw [h0, costSum_empty] at hgt
      exact (le_max_right B 0).not_gt hgt
    let iMax := argMaxFinset S hne fun i ↦ -|greedyRightDelta inst S i|
    greedyRightRemoveLoop inst B (S.erase iMax)
  else
    S
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (argMaxFinset_mem S hne fun i ↦ -|greedyRightDelta inst S i|)

/-- Full `greedy-right` algorithm: runs the deletion loop `greedyRightRemoveLoop inst B S` and,
whenever `costSum inst S' < B`, calls `greedyLeft` to check if additional nodes can be added. -/
noncomputable def greedyRight [Fintype V] [DecidableEq V] (inst : QKPInstance V) (B : ℝ)
    (S : Finset V) : Finset V :=
  let S' := greedyRightRemoveLoop inst B S
  if costSum inst S' < B then greedyLeft inst B S' else S'

lemma greedyRight_def [Fintype V] [DecidableEq V] (inst : QKPInstance V) (B : ℝ)
    (S : Finset V) :
    greedyRight inst B S =
      let S' := greedyRightRemoveLoop inst B S
      if costSum inst S' < B then greedyLeft inst B S' else S' := rfl

/-- Base case for `greedyRightRemoveLoop` once `costSum inst S ≤ max B 0`. -/
theorem greedyRightRemoveLoop_eq_self [DecidableEq V] (inst : QKPInstance V) {B : ℝ}
    {S : Finset V} (h : costSum inst S ≤ max B 0) :
    greedyRightRemoveLoop inst B S = S := by
  rw [greedyRightRemoveLoop]
  exact dite_eq_right h.not_gt

/-- One deletion step of `greedyRightRemoveLoop` when `max B 0 < costSum inst S`. -/
theorem greedyRightRemoveLoop_step_eq [DecidableEq V] (inst : QKPInstance V) {B : ℝ}
    {S : Finset V} (hgt : max B 0 < costSum inst S) :
    greedyRightRemoveLoop inst B S =
      greedyRightRemoveLoop inst B
        (S.erase (argMaxFinset S (Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ by
          rw [h0, costSum_empty] at hgt; exact (le_max_right B 0).not_gt hgt)
          fun i ↦ -|greedyRightDelta inst S i|)) := by
  conv_lhs => rw [greedyRightRemoveLoop]
  exact dite_eq_left hgt

/-- `greedyRightRemoveLoop` only removes elements from the starting set `S`. -/
theorem greedyRightRemoveLoop_subset [DecidableEq V] (inst : QKPInstance V) (B : ℝ)
    (S : Finset V) :
    greedyRightRemoveLoop inst B S ⊆ S := by
  fun_induction greedyRightRemoveLoop inst B S with
  | case1 S hgt hne iMax ih => exact ih.trans (Finset.erase_subset _ S)
  | case2 S _ => exact Subset.rfl

/-- For `0 ≤ B`, `greedyRightRemoveLoop inst B S` always terminates at a `B`-feasible subset. -/
theorem greedyRightRemoveLoop_feasible [DecidableEq V] (inst : QKPInstance V) {B : ℝ}
    (hB : 0 ≤ B) (S : Finset V) :
    IsQKPFeasible inst B (greedyRightRemoveLoop inst B S) := by
  fun_induction greedyRightRemoveLoop inst B S with
  | case1 S hgt hne iMax ih => exact ih
  | case2 S hle =>
    rw [isQKPFeasible_iff]
    exact (le_of_not_gt hle).trans (max_le le_rfl hB)

/-- For `0 ≤ B`, `greedyRight inst B S` returns a `B`-feasible subset. -/
theorem greedyRight_feasible [Fintype V] [DecidableEq V] (inst : QKPInstance V) {B : ℝ}
    (hB : 0 ≤ B) (S : Finset V) :
    IsQKPFeasible inst B (greedyRight inst B S) := by
  dsimp only [greedyRight]
  split_ifs with hlt
  · exact greedyLeft_feasible inst hB (greedyRightRemoveLoop_feasible inst hB S)
  · exact greedyRightRemoveLoop_feasible inst hB S

/-- Whenever `greedyRightRemoveLoop` ends strictly below `B`, the follow-up `greedyLeft` call
leaves no remaining budget-feasible candidates. -/
theorem greedyRight_candidates_empty_of_lt [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    {B : ℝ} (S : Finset V) (hlt : costSum inst (greedyRightRemoveLoop inst B S) < B) :
    greedyLeftCandidates inst B (greedyRight inst B S) = ∅ := by
  dsimp only [greedyRight]
  rw [ite_eq_left hlt]
  exact greedyLeft_candidates_empty inst B _

end GreedyRight

/-! ### Combined QKBP breakpoints heuristic -/

section QKBPHeuristic

variable {V : Type*}

/-- Better of the two greedy candidates produced between consecutive breakpoints `S₁ ⊂ S₂`. -/
noncomputable def qkbpBetweenBreakpoints [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (B : ℝ) (S₁ S₂ : Finset V) : Finset V :=
  let S_L := greedyLeft inst B S₁
  let S_R := greedyRight inst B S₂
  if qkpObj inst S_L ≤ qkpObj inst S_R then S_R else S_L

lemma qkbpBetweenBreakpoints_def [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (B : ℝ) (S₁ S₂ : Finset V) :
    qkbpBetweenBreakpoints inst B S₁ S₂ =
      if qkpObj inst (greedyLeft inst B S₁) ≤ qkpObj inst (greedyRight inst B S₂)
      then greedyRight inst B S₂
      else greedyLeft inst B S₁ := rfl

/-- For `0 ≤ B` and `B`-feasible `S₁`, `qkbpBetweenBreakpoints inst B S₁ S₂` is `B`-feasible. -/
theorem qkbpBetweenBreakpoints_feasible [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    {B : ℝ} (hB : 0 ≤ B) {S₁ S₂ : Finset V} (hS₁ : IsQKPFeasible inst B S₁) :
    IsQKPFeasible inst B (qkbpBetweenBreakpoints inst B S₁ S₂) := by
  rw [qkbpBetweenBreakpoints_def]
  split_ifs
  · exact greedyRight_feasible inst hB S₂
  · exact greedyLeft_feasible inst hB hS₁

/-- Objective attained by `qkbpBetweenBreakpoints inst B S₁ S₂` equals the maximum of the
`greedyLeft` and `greedyRight` objectives. -/
theorem qkpObj_qkbpBetweenBreakpoints [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (B : ℝ) (S₁ S₂ : Finset V) :
    qkpObj inst (qkbpBetweenBreakpoints inst B S₁ S₂) =
      max (qkpObj inst (greedyLeft inst B S₁)) (qkpObj inst (greedyRight inst B S₂)) := by
  rw [qkbpBetweenBreakpoints_def]
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

/-- Full Breakpoints Heuristic Algorithm (`QKBP`): returns the optimal breakpoint cut whenever `B`
hits or exceeds a breakpoint budget, and otherwise selects the better of `greedyLeft` and
`greedyRight` across the unique consecutive breakpoint bracket `(S₁, S₂)`. -/
noncomputable def qkbpHeuristic [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (B : ℝ) : Finset V := by
  classical
  exact
    if costSum inst (parametricMinCutSmallest inst 0) ≤ B then
      parametricMinCutSmallest inst 0
    else if hEx : ∃ S ∈ nonnegCutFinset inst, costSum inst S = B then
      Classical.choose hEx
    else if hBr : ∃ p : Finset V × Finset V,
        IsConsecutiveCut inst p.1 p.2 ∧ costSum inst p.1 < B ∧ B < costSum inst p.2 then
      qkbpBetweenBreakpoints inst B (Classical.choose hBr).1 (Classical.choose hBr).2
    else
      ∅

lemma qkbpHeuristic_def [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (B : ℝ) :
    qkbpHeuristic inst B =
      (by
        classical
        exact
          if costSum inst (parametricMinCutSmallest inst 0) ≤ B then
            parametricMinCutSmallest inst 0
          else if hEx : ∃ S ∈ nonnegCutFinset inst, costSum inst S = B then
            Classical.choose hEx
          else if hBr : ∃ p : Finset V × Finset V,
              IsConsecutiveCut inst p.1 p.2 ∧ costSum inst p.1 < B ∧ B < costSum inst p.2 then
            qkbpBetweenBreakpoints inst B (Classical.choose hBr).1 (Classical.choose hBr).2
          else
            ∅) := rfl

/-- `qkbpHeuristic inst B` always returns a budget-feasible subset for every `B ≥ 0`. -/
theorem qkbpHeuristic_feasible [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    {B : ℝ} (hB : 0 ≤ B) :
    IsQKPFeasible inst B (qkbpHeuristic inst B) := by
  classical
  dsimp only [qkbpHeuristic]
  split_ifs with hfull hEx hBr
  · exact hfull
  · rw [isQKPFeasible_iff, (Classical.choose_spec hEx).2]
  · exact qkbpBetweenBreakpoints_feasible inst hB
      ((isQKPFeasible_iff inst B _).mpr (Classical.choose_spec hBr).2.1.le)
  · exact isQKPFeasible_empty hB

/-- Objective value achieved by `qkbpHeuristic inst B` never exceeds `qkpOptVal inst B`. -/
theorem qkbpHeuristic_le_qkpOptVal [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    {B : ℝ} (hB : 0 ≤ B) :
    qkpObj inst (qkbpHeuristic inst B) ≤ qkpOptVal inst B :=
  qkpObj_le_qkpOptVal inst (qkbpHeuristic_feasible inst hB)

/-- Breakpoint optimality: if `B` meets or exceeds `costSum (smallest 0)` or matches any
breakpoint budget `costSum inst S` (`S ∈ nonnegCutFinset inst`), `qkbpHeuristic` returns an exact
optimal QKP solution attaining `concaveEnvelope inst B`. -/
theorem qkbpHeuristic_isQKPOptimal_of_breakpoint [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) {B : ℝ} (hB : 0 ≤ B)
    (hbp : costSum inst (parametricMinCutSmallest inst 0) ≤ B ∨
      ∃ S ∈ nonnegCutFinset inst, costSum inst S = B) :
    IsQKPOptimal inst B (qkbpHeuristic inst B) ∧ qkpOptVal inst B = concaveEnvelope inst B := by
  classical
  dsimp only [qkbpHeuristic]
  split_ifs with hfull hEx hBr
  · refine ⟨⟨hfull, fun T _ ↦ ?_⟩, ?_⟩
    · have h0 := (isRelaxedQKPOpt_parametricMinCutSmallest inst 0) T
      simpa [relaxedQKPObj_def] using h0
    · refine le_antisymm (qkpOptVal_le_concaveEnvelope inst hB) ?_
      have hle_L := concaveEnvelope_le_lagrangianRelaxation inst hB le_rfl
      rw [lagrangianRelaxation_eq_relaxedQKPVal_add, zero_mul, add_zero,
        ← (isRelaxedQKPOpt_parametricMinCutSmallest inst 0).relaxedQKPObj_eq_relaxedQKPVal,
        relaxedQKPObj_def, zero_mul, sub_zero] at hle_L
      exact hle_L.trans (qkpObj_le_qkpOptVal inst hfull)
  · obtain ⟨hS_mem, hcost_eq⟩ := Classical.choose_spec hEx
    obtain ⟨lam, hlam, hlam_eq⟩ := mem_nonnegCutFinset_iff.mp hS_mem
    have hopt := isQKPOptimal_parametricMinCutSmallest inst hlam
    have henv := qkpOptVal_eq_concaveEnvelope_parametricMinCutSmallest inst hlam
    rw [hlam_eq, hcost_eq] at hopt henv
    exact ⟨hopt, henv⟩
  · exact False.elim (hbp.elim hfull hEx)
  · exact False.elim (hbp.elim hfull hEx)

/-- Unique bracket selection: when `B` lies strictly between consecutive breakpoint cuts `S₁ ⊂ S₂`,
`qkbpHeuristic inst B` reduces to `qkbpBetweenBreakpoints inst B S₁ S₂` and attains at least both
`greedyLeft inst B S₁` and `greedyRight inst B S₂`. -/
theorem qkbpHeuristic_eq_between_of_isConsecutiveCut [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) {B : ℝ} {S₁ S₂ : Finset V}
    (hcon : IsConsecutiveCut inst S₁ S₂) (hlo : costSum inst S₁ < B)
    (hhi : B < costSum inst S₂) :
    qkbpHeuristic inst B = qkbpBetweenBreakpoints inst B S₁ S₂ ∧
      qkpObj inst (greedyLeft inst B S₁) ≤ qkpObj inst (qkbpHeuristic inst B) ∧
      qkpObj inst (greedyRight inst B S₂) ≤ qkpObj inst (qkbpHeuristic inst B) := by
  classical
  have hchain := (nonnegCutFinset_isChain_and_card_le inst).1
  have hnot_full : ¬costSum inst (parametricMinCutSmallest inst 0) ≤ B := by
    intro hle
    have hsub0 : S₂ ⊆ parametricMinCutSmallest inst 0 := by
      obtain ⟨lam₂, hlam₂, rfl⟩ := mem_nonnegCutFinset_iff.mp hcon.2.1
      exact parametricMinCutSmallest_subset_of_le inst hlam₂
    have hc20 : costSum inst S₂ ≤ costSum inst (parametricMinCutSmallest inst 0) := by
      simp only [costSum_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun j _ _ ↦ inst.cost_nonneg j
    linarith
  have hnot_ex : ¬∃ S ∈ nonnegCutFinset inst, costSum inst S = B := by
    rintro ⟨S, hS, rfl⟩
    have hne1 : S ≠ S₁ := fun heq ↦ by rw [heq] at hlo; exact hlo.false
    have hne2 : S ≠ S₂ := fun heq ↦ by rw [heq] at hhi; exact hhi.false
    have h1S : S₁ ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, hne1.symm⟩
      rcases hchain hcon.1 hS hne1.symm with h1 | h2
      · exact h1
      · exfalso
        have hc : costSum inst S ≤ costSum inst S₁ := by
          simp only [costSum_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg h2 fun j _ _ ↦ inst.cost_nonneg j
        linarith
    have hS2 : S ⊂ S₂ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, hne2⟩
      rcases hchain hS hcon.2.1 hne2 with h1 | h2
      · exact h1
      · exfalso
        have hc : costSum inst S₂ ≤ costSum inst S := by
          simp only [costSum_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg h2 fun j _ _ ↦ inst.cost_nonneg j
        linarith
    exact hcon.2.2.2 S hS ⟨h1S, hS2⟩
  have hBr : ∃ p : Finset V × Finset V,
      IsConsecutiveCut inst p.1 p.2 ∧ costSum inst p.1 < B ∧ B < costSum inst p.2 :=
    ⟨(S₁, S₂), hcon, hlo, hhi⟩
  have hspec := Classical.choose_spec hBr
  have hpair_eq : Classical.choose hBr = (S₁, S₂) := by
    let p := Classical.choose hBr
    have hp1 : p.1 = S₁ := by
      by_contra hne
      rcases hchain hspec.1.1 hcon.1 hne with h1 | h2
      · have hss : p.1 ⊂ S₁ := Finset.ssubset_iff_subset_ne.mpr ⟨h1, hne⟩
        have hss2 : S₁ ⊂ p.2 := by
          refine Finset.ssubset_iff_subset_ne.mpr
            ⟨?_, fun heq ↦ by rw [heq] at hlo; linarith [hspec.2.2]⟩
          rcases hchain hcon.1 hspec.1.2.1
              (fun heq ↦ by rw [heq] at hlo; linarith [hspec.2.2]) with a | b
          · exact a
          · exfalso
            have hc : costSum inst p.2 ≤ costSum inst S₁ := by
              simp only [costSum_def]
              exact Finset.sum_le_sum_of_subset_of_nonneg b fun j _ _ ↦ inst.cost_nonneg j
            linarith [hspec.2.2]
        exact hspec.1.2.2.2 S₁ hcon.1 ⟨hss, hss2⟩
      · have hss : S₁ ⊂ p.1 := Finset.ssubset_iff_subset_ne.mpr ⟨h2, Ne.symm hne⟩
        have hss2 : p.1 ⊂ S₂ := by
          refine Finset.ssubset_iff_subset_ne.mpr
            ⟨?_, fun heq ↦ by rw [heq] at hspec; linarith⟩
          rcases hchain hspec.1.1 hcon.2.1
              (fun heq ↦ by rw [heq] at hspec; linarith) with a | b
          · exact a
          · exfalso
            have hc : costSum inst S₂ ≤ costSum inst p.1 := by
              simp only [costSum_def]
              exact Finset.sum_le_sum_of_subset_of_nonneg b fun j _ _ ↦ inst.cost_nonneg j
            linarith [hspec.2.1]
        exact hcon.2.2.2 p.1 hspec.1.1 ⟨hss, hss2⟩
    have hp2 : p.2 = S₂ := by
      by_contra hne
      rcases hchain hspec.1.2.1 hcon.2.1 hne with h1 | h2
      · have hss : S₁ ⊂ p.2 := by rw [← hp1]; exact hspec.1.2.2.1
        have hss2 : p.2 ⊂ S₂ := Finset.ssubset_iff_subset_ne.mpr ⟨h1, hne⟩
        exact hcon.2.2.2 p.2 hspec.1.2.1 ⟨hss, hss2⟩
      · have hss : S₁ ⊂ S₂ := hcon.2.2.1
        have hss2 : S₂ ⊂ p.2 := Finset.ssubset_iff_subset_ne.mpr ⟨h2, Ne.symm hne⟩
        have hss' : p.1 ⊂ S₂ := hp1.symm ▸ hss
        exact hspec.1.2.2.2 S₂ hcon.2.1 ⟨hss', hss2⟩
    exact Prod.ext hp1 hp2
  have heq_heur : qkbpHeuristic inst B = qkbpBetweenBreakpoints inst B S₁ S₂ := by
    dsimp only [qkbpHeuristic]
    rw [ite_eq_right hnot_full, dite_eq_right hnot_ex, dite_eq_left hBr, hpair_eq]
  refine ⟨heq_heur, ?_, ?_⟩
  · rw [heq_heur, qkpObj_qkbpBetweenBreakpoints]
    exact le_max_left _ _
  · rw [heq_heur, qkpObj_qkbpBetweenBreakpoints]
    exact le_max_right _ _

/-- Complete case specification of `qkbpHeuristic inst B` for every nonnegative budget `0 ≤ B`
under positive node costs `∀ i, 0 < inst.cost i`: either `qkbpHeuristic inst B` is an exact
QKP optimum attaining `concaveEnvelope inst B`, or `B` lies strictly between consecutive breakpoint
cuts `S₁ ⊂ S₂` and `qkbpHeuristic inst B` evaluates `qkbpBetweenBreakpoints inst B S₁ S₂`. -/
theorem qkbpHeuristic_spec_of_cost_pos [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (hcost_pos : ∀ i, 0 < inst.cost i) {B : ℝ} (hB : 0 ≤ B) :
    (IsQKPOptimal inst B (qkbpHeuristic inst B) ∧
        qkpOptVal inst B = concaveEnvelope inst B) ∨
      (∃ S₁ S₂ : Finset V, IsConsecutiveCut inst S₁ S₂ ∧
        costSum inst S₁ < B ∧ B < costSum inst S₂ ∧
        qkbpHeuristic inst B = qkbpBetweenBreakpoints inst B S₁ S₂) := by
  rcases exists_nonnegCutFinset_bracket_or_full inst hcost_pos hB with
    ⟨hfull, _⟩ | ⟨S, hS, hcost_eq, _⟩ | ⟨S₁, S₂, hcon, hlo, hhi⟩
  · exact Or.inl (qkbpHeuristic_isQKPOptimal_of_breakpoint inst hB (Or.inl hfull))
  · exact Or.inl (qkbpHeuristic_isQKPOptimal_of_breakpoint inst hB (Or.inr ⟨S, hS, hcost_eq⟩))
  · exact Or.inr ⟨S₁, S₂, hcon, hlo, hhi,
      (qkbpHeuristic_eq_between_of_isConsecutiveCut inst hcon hlo hhi).1⟩

end QKBPHeuristic

/-! ### Concrete intended-domain verifications (`mixedSignInst` and `sparseFinFourInst`) -/

section ConcreteVerifications

private lemma symmPairUtil_mixedSignInst (i j : Fin 3) :
    symmPairUtil mixedSignInst i j =
      (if i < j then mixedSignInst.pairUtil i j else 0) +
        (if j < i then mixedSignInst.pairUtil j i else 0) := by
  classical
  rw [symmPairUtil_eq_ite]
  simp only [mixedSignInst_adj]

private lemma symmPairUtil_sparseFinFourInst (i j : Fin 4) :
    symmPairUtil sparseFinFourInst i j =
      (if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then sparseFinFourInst.pairUtil i j else 0) +
        (if (j = 0 ∧ i = 1) ∨ (j = 2 ∧ i = 3) then sparseFinFourInst.pairUtil j i else 0) := by
  classical
  rw [symmPairUtil_eq_ite]
  simp only [sparseFinFourInst_adj]

private lemma qkpObj_mixedSignInst (S : Finset (Fin 3)) :
    qkpObj mixedSignInst S =
      (if (0 : Fin 3) ∈ S then 3 else 0) +
      (if (1 : Fin 3) ∈ S then -1 else 0) +
      (if (2 : Fin 3) ∈ S then 0 else 0) +
      (if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S then 1 else 0) +
      (if (0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then 4 else 0) +
      (if (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then 1 else 0) := by
  classical
  rw [qkpObj_def, pairUtilSum_eq_sum, diagUtilSum_def]
  have hsum : ∀ f : Fin 3 → ℝ, ∑ i ∈ S, f i =
      ∑ i : Fin 3, if i ∈ S then f i else 0 := fun f ↦ by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Fin 3)).filter (· ∈ S) = S := by ext i; simp
    rw [hfilt]
  have hp_eq :
      (∑ i ∈ S, ∑ j ∈ S,
          if mixedSignInst.graph.Adj i j then mixedSignInst.pairUtil i j else 0) =
        (if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S then 1 else 0) +
        (if (0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then 4 else 0) +
        (if (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then 1 else 0) := by
    rw [hsum fun i ↦ ∑ j ∈ S, if mixedSignInst.graph.Adj i j then mixedSignInst.pairUtil i j else 0]
    simp_rw [hsum fun j ↦ if mixedSignInst.graph.Adj _ j then mixedSignInst.pairUtil _ j else 0]
    simp only [Fin.sum_univ_three, mixedSignInst_adj, mixedSignInst_pairUtil, Fin.isValue]
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2]
  have hd_eq : ∑ i ∈ S, mixedSignInst.diagUtil i =
      (if (0 : Fin 3) ∈ S then 3 else 0) +
      (if (1 : Fin 3) ∈ S then -1 else 0) +
      (if (2 : Fin 3) ∈ S then 0 else 0) := by
    rw [hsum mixedSignInst.diagUtil, Fin.sum_univ_three]
    simp [Fin.isValue]
  rw [hp_eq, hd_eq]
  ring

private lemma costSum_mixedSignInst (S : Finset (Fin 3)) :
    costSum mixedSignInst S =
      (if (0 : Fin 3) ∈ S then 1 else 0) +
      (if (1 : Fin 3) ∈ S then 1 else 0) +
      (if (2 : Fin 3) ∈ S then 2 else 0) := by
  classical
  rw [costSum_def]
  have hsum : ∑ i ∈ S, mixedSignInst.cost i =
      ∑ i : Fin 3, if i ∈ S then mixedSignInst.cost i else 0 := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Fin 3)).filter (· ∈ S) = S := by ext i; simp
    rw [hfilt]
  rw [hsum, Fin.sum_univ_three]
  simp [Fin.isValue]

private lemma mixedSignInst_cost_pos (i : Fin 3) : 0 < mixedSignInst.cost i := by
  fin_cases i <;> simp

/-- All four nested parametric cuts of `mixedSignInst` (`∅ ⊂ {0} ⊂ {0, 2} ⊂ Finset.univ`)
are realized cleanly at `λ = 4, 5/2, 3/2, 0`, matching both `n + 1 = 4` and `n = 3` chain
cardinality bounds tightly. -/
theorem mixedSignInst_breakpoints :
    parametricMinCutSmallest mixedSignInst 4 = ∅ ∧
      parametricMinCutSmallest mixedSignInst (5 / 2) = {0} ∧
      parametricMinCutSmallest mixedSignInst (3 / 2) = {0, 2} ∧
      parametricMinCutSmallest mixedSignInst 0 = Finset.univ := by
  have h4 : ∀ T : Finset (Fin 3), IsRelaxedQKPOpt mixedSignInst 4 T ↔ T = ∅ := fun T ↦ by
    constructor
    · intro hT
      have h0 := hT ∅
      rw [relaxedQKPObj_empty, relaxedQKPObj_def, qkpObj_mixedSignInst,
        costSum_mixedSignInst] at h0
      ext i
      by_cases hi0 : (0 : Fin 3) ∈ T <;> by_cases hi1 : (1 : Fin 3) ∈ T <;>
        by_cases hi2 : (2 : Fin 3) ∈ T <;>
        · simp only [hi0, hi1, hi2, and_true, and_false, ite_true, ite_false] at h0
          first
          | linarith
          | (fin_cases i <;> simp [hi0, hi1, hi2])
    · rintro rfl S
      rw [relaxedQKPObj_empty, relaxedQKPObj_def, qkpObj_mixedSignInst, costSum_mixedSignInst]
      by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
        by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2] <;> norm_num
  have h52 : ∀ T : Finset (Fin 3), IsRelaxedQKPOpt mixedSignInst (5 / 2) T ↔ T = {0} := fun T ↦ by
    have hval : relaxedQKPObj mixedSignInst (5 / 2) {0} = 1 / 2 := by
      rw [relaxedQKPObj_def, qkpObj_mixedSignInst, costSum_mixedSignInst]
      simp [Fin.isValue]; norm_num
    constructor
    · intro hT
      have h0 := hT {0}
      rw [hval, relaxedQKPObj_def, qkpObj_mixedSignInst, costSum_mixedSignInst] at h0
      ext i
      by_cases hi0 : (0 : Fin 3) ∈ T <;> by_cases hi1 : (1 : Fin 3) ∈ T <;>
        by_cases hi2 : (2 : Fin 3) ∈ T <;>
        · simp only [hi0, hi1, hi2, and_true, and_false, ite_true, ite_false] at h0
          first
          | linarith
          | (fin_cases i <;> simp [hi0, hi1, hi2])
    · rintro rfl S
      rw [hval, relaxedQKPObj_def, qkpObj_mixedSignInst, costSum_mixedSignInst]
      by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
        by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2] <;> norm_num
  have h32 : ∀ T : Finset (Fin 3),
      IsRelaxedQKPOpt mixedSignInst (3 / 2) T ↔ T = {0, 2} := fun T ↦ by
    have hval : relaxedQKPObj mixedSignInst (3 / 2) {0, 2} = 5 / 2 := by
      rw [relaxedQKPObj_def, qkpObj_mixedSignInst, costSum_mixedSignInst]
      simp [Fin.isValue]; norm_num
    constructor
    · intro hT
      have h0 := hT {0, 2}
      rw [hval, relaxedQKPObj_def, qkpObj_mixedSignInst, costSum_mixedSignInst] at h0
      ext i
      by_cases hi0 : (0 : Fin 3) ∈ T <;> by_cases hi1 : (1 : Fin 3) ∈ T <;>
        by_cases hi2 : (2 : Fin 3) ∈ T <;>
        · simp only [hi0, hi1, hi2, and_true, and_false, ite_true, ite_false] at h0
          first
          | linarith
          | (fin_cases i <;> simp [hi0, hi1, hi2])
    · rintro rfl S
      rw [hval, relaxedQKPObj_def, qkpObj_mixedSignInst, costSum_mixedSignInst]
      by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
        by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2] <;> norm_num
  have h0u : ∀ T : Finset (Fin 3),
      IsRelaxedQKPOpt mixedSignInst 0 T ↔ T = Finset.univ := fun T ↦ by
    have hval : relaxedQKPObj mixedSignInst 0 Finset.univ = 8 := by
      rw [relaxedQKPObj_def, qkpObj_mixedSignInst, costSum_mixedSignInst]
      simp; norm_num
    constructor
    · intro hT
      have h0 := hT Finset.univ
      rw [hval, relaxedQKPObj_def, qkpObj_mixedSignInst, costSum_mixedSignInst] at h0
      ext i
      by_cases hi0 : (0 : Fin 3) ∈ T <;> by_cases hi1 : (1 : Fin 3) ∈ T <;>
        by_cases hi2 : (2 : Fin 3) ∈ T <;>
        · simp only [hi0, hi1, hi2, and_true, and_false, ite_true, ite_false] at h0
          first
          | linarith
          | (fin_cases i <;> simp [hi0, hi1, hi2])
    · rintro rfl S
      rw [hval, relaxedQKPObj_def, qkpObj_mixedSignInst, costSum_mixedSignInst]
      by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
        by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2] <;> norm_num
  exact ⟨(parametricMinCut_eq_of_unique mixedSignInst h4).1,
    (parametricMinCut_eq_of_unique mixedSignInst h52).1,
    (parametricMinCut_eq_of_unique mixedSignInst h32).1,
    (parametricMinCut_eq_of_unique mixedSignInst h0u).1⟩

/-- Exact first positive breakpoint slope `firstBreakpointSlope mixedSignInst = 3`, attained on the
singleton densest set `{0}`. -/
theorem mixedSignInst_firstBreakpointSlope_eq :
    firstBreakpointSlope mixedSignInst = 3 := by
  refine le_antisymm ?_ ?_
  · refine (isRelaxedQKPOpt_empty_iff mixedSignInst
      (fun _ hS ↦ qkpObj_nonpos_of_costSum_eq_zero_of_cost_pos mixedSignInst
        mixedSignInst_cost_pos hS) (by norm_num : (0 : ℝ) ≤ 3)).mp fun S ↦ ?_
    rw [relaxedQKPObj_empty, relaxedQKPObj_def, qkpObj_mixedSignInst, costSum_mixedSignInst]
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2] <;> norm_num
  · have h3 := firstBreakpointSlope_ge_div mixedSignInst (S := {0}) (by
      rw [costSum_mixedSignInst]; norm_num)
    rw [mixedSign_and_sparseFinFour_sanity.1, costSum_mixedSignInst] at h3
    simpa using h3

/-- Evaluation of `lambdaUpperBound` on `mixedSignInst` (`8`, strictly bounding
`firstBreakpointSlope mixedSignInst = 3`). -/
theorem mixedSignInst_lambdaUpperBound_eq :
    lambdaUpperBound mixedSignInst = 8 ∧
      firstBreakpointSlope mixedSignInst ≤ max 0 (lambdaUpperBound mixedSignInst) := by
  classical
  have hout : ∀ i : Fin 3, outWeightedDeg mixedSignInst i =
      match i with | 0 => 5 | 1 => 1 | 2 => 0 := fun i ↦ by
    rw [outWeightedDeg_eq_sum, Fin.sum_univ_three]
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl <;>
      first
      | (simp [Fin.isValue]; norm_num)
      | simp [Fin.isValue]
  have hub : lambdaUpperBound mixedSignInst = 8 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl
      · rw [hout 0]; simp [Fin.isValue]; norm_num
      · rw [hout 1]; simp [Fin.isValue]
      · rw [hout 2]; simp [Fin.isValue]
    · have h0 := le_lambdaUpperBound mixedSignInst 0
      rw [hout 0] at h0
      simp only [mixedSignInst_diagUtil, mixedSignInst_cost, Fin.isValue] at h0
      norm_num at h0
      exact h0
  exact ⟨hub,
    firstBreakpointSlope_le_max_zero_lambdaUpperBound mixedSignInst mixedSignInst_cost_pos⟩

/-- Complete classification of `nonnegCutFinset mixedSignInst = {∅, {0}, {0, 2}, Finset.univ}`
(`card = 4`) and verification that `{0} ⊂ {0, 2}` are consecutive breakpoints. -/
theorem mixedSignInst_nonnegCutFinset_eq :
    nonnegCutFinset mixedSignInst = {∅, {0}, {0, 2}, Finset.univ} ∧
      (nonnegCutFinset mixedSignInst).card = 4 ∧
      IsConsecutiveCut mixedSignInst {0} {0, 2} := by
  rcases mixedSignInst_breakpoints with ⟨hb4, hb52, hb32, hb0⟩
  have hsub : {∅, {0}, {0, 2}, (Finset.univ : Finset (Fin 3))} ⊆ nonnegCutFinset mixedSignInst := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact mem_nonnegCutFinset_iff.mpr ⟨4, by norm_num, hb4⟩
    · exact mem_nonnegCutFinset_iff.mpr ⟨5 / 2, by norm_num, hb52⟩
    · exact mem_nonnegCutFinset_iff.mpr ⟨3 / 2, by norm_num, hb32⟩
    · exact mem_nonnegCutFinset_iff.mpr ⟨0, le_rfl, hb0⟩
  have hcard_distinct : ({∅, {0}, {0, 2}, (Finset.univ : Finset (Fin 3))} :
      Finset (Finset (Fin 3))).card = 4 := by
    decide
  have hle_four : (nonnegCutFinset mixedSignInst).card ≤ 4 := by
    have := (nonnegCutFinset_isChain_and_card_le mixedSignInst).2.1
    simpa using this
  have hge_four : 4 ≤ (nonnegCutFinset mixedSignInst).card :=
    hcard_distinct ▸ Finset.card_le_card hsub
  have heq : nonnegCutFinset mixedSignInst = {∅, {0}, {0, 2}, Finset.univ} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_distinct]; exact hle_four)).symm
  have hcon : IsConsecutiveCut mixedSignInst {0} {0, 2} := by
    refine ⟨?_, ?_, by decide, fun S hS ⟨h1S, hS2⟩ ↦ ?_⟩
    · rw [heq]; decide
    · rw [heq]; decide
    · rw [heq] at hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl <;> revert h1S hS2 <;> decide
  exact ⟨heq, le_antisymm hle_four hge_four, hcon⟩

/-- Between breakpoints `{0}` (`B = 1`) and `{0, 2}` (`B = 3`) on `mixedSignInst` at `B = 2`:
both `greedyLeft` and `greedyRight` recover the exact QKP optimum `{0, 1}` with objective `3`,
`qkpOptVal mixedSignInst 2 = 3`, and `concaveEnvelope mixedSignInst 2 = 5` (strict positive
duality gap `3 < 5`). -/
theorem mixedSignInst_greedy_at_two :
    greedyLeft mixedSignInst 2 {0} = {0, 1} ∧
      greedyRight mixedSignInst 2 {0, 2} = {0, 1} ∧
      qkbpHeuristic mixedSignInst 2 = {0, 1} ∧
      IsQKPOptimal mixedSignInst 2 {0, 1} ∧
      qkpOptVal mixedSignInst 2 = 3 ∧
      concaveEnvelope mixedSignInst 2 = 5 := by
  have hgl_from0 : greedyLeftLoop mixedSignInst 2 {0} = {0, 1} := by
    have hc1 : greedyLeftCandidates mixedSignInst 2 {0} = {1} := by
      ext i
      rw [mem_greedyLeftCandidates_iff, costSum_mixedSignInst]
      fin_cases i
      · simp
      · simp; norm_num
      · simp
    have hc2 : greedyLeftCandidates mixedSignInst 2 {0, 1} = ∅ := by
      ext i
      rw [mem_greedyLeftCandidates_iff, costSum_mixedSignInst]
      fin_cases i <;> simp
    have hne : (greedyLeftCandidates mixedSignInst 2 {0}).Nonempty := by rw [hc1]; simp
    have harg1 := argMaxFinset_eq_of_strict_max _ hne (greedyLeftDelta mixedSignInst {0})
      (i₀ := 1) (by rw [hc1]; simp) fun i hi hne1 ↦ by
        rw [hc1] at hi; exact absurd (Finset.mem_singleton.mp hi) hne1
    have h01 : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
    rw [greedyLeftLoop_step_eq _ hne, harg1, h01]
    exact greedyLeftLoop_eq_self_of_empty _ hc2
  have hgl : greedyLeft mixedSignInst 2 {0} = {0, 1} := by
    dsimp only [greedyLeft]
    rw [ite_eq_right (by decide), hgl_from0]
  have hgr : greedyRight mixedSignInst 2 {0, 2} = {0, 1} := by
    have hcost02 : costSum mixedSignInst {0, 2} = 3 := by
      rw [costSum_mixedSignInst]; norm_num
    have hcost0 : costSum mixedSignInst {0} = 1 := by
      rw [costSum_mixedSignInst]; norm_num
    have hd0 : greedyRightDelta mixedSignInst {0, 2} 0 = -7 := by
      have her0 : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide
      rw [greedyRightDelta_def, her0, Finset.sum_singleton, symmPairUtil_mixedSignInst]
      simp; norm_num
    have hd2 : greedyRightDelta mixedSignInst {0, 2} 2 = -2 := by
      have her2 : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
      rw [greedyRightDelta_def, her2, Finset.sum_singleton, symmPairUtil_mixedSignInst]
      simp; norm_num
    have hgt : max (2 : ℝ) 0 < costSum mixedSignInst {0, 2} := by rw [hcost02]; norm_num
    have harg : argMaxFinset ({0, 2} : Finset (Fin 3)) (by decide)
        (fun i ↦ -|greedyRightDelta mixedSignInst {0, 2} i|) = 2 :=
      argMaxFinset_eq_of_strict_max _ _ _ (i₀ := 2) (by decide) fun i hi hne2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · rw [hd0, hd2]; norm_num
        · exact absurd rfl hne2
    have hloop : greedyRightRemoveLoop mixedSignInst 2 {0, 2} = {0} := by
      rw [greedyRightRemoveLoop_step_eq _ hgt]
      convert greedyRightRemoveLoop_eq_self mixedSignInst (B := 2) (S := {0}) (by
        rw [hcost0]; norm_num) using 2
      rw [harg]
      decide
    dsimp only [greedyRight]
    rw [hloop, ite_eq_left (by rw [hcost0]; norm_num), hgl]
  have hheur : qkbpHeuristic mixedSignInst 2 = {0, 1} := by
    have hlt1 : costSum mixedSignInst {0} < 2 := by rw [costSum_mixedSignInst]; norm_num
    have hgt3 : (2 : ℝ) < costSum mixedSignInst {0, 2} := by rw [costSum_mixedSignInst]; norm_num
    have hbr := (qkbpHeuristic_eq_between_of_isConsecutiveCut mixedSignInst
      mixedSignInst_nonnegCutFinset_eq.2.2 hlt1 hgt3).1
    rw [hbr, qkbpBetweenBreakpoints_def, hgl, hgr, ite_eq_left le_rfl]
  have hopt : IsQKPOptimal mixedSignInst 2 {0, 1} := by
    refine ⟨?_, fun T hT ↦ ?_⟩
    · rw [isQKPFeasible_iff, costSum_mixedSignInst]; norm_num
    · rw [isQKPFeasible_iff, costSum_mixedSignInst] at hT
      rw [qkpObj_mixedSignInst, qkpObj_mixedSignInst]
      by_cases h0 : (0 : Fin 3) ∈ T <;> by_cases h1 : (1 : Fin 3) ∈ T <;>
        by_cases h2 : (2 : Fin 3) ∈ T <;> simp_all <;> linarith
  have hval : qkpOptVal mixedSignInst 2 = 3 := by
    rw [← hopt.qkpObj_eq_qkpOptVal, qkpObj_mixedSignInst]
    norm_num
  have henv : concaveEnvelope mixedSignInst 2 = 5 := by
    have hseg := concaveEnvelope_eq_segment_of_isConsecutiveCut mixedSignInst
      mixedSignInst_cost_pos mixedSignInst_nonnegCutFinset_eq.2.2 (B := 2)
      (by rw [costSum_mixedSignInst]; norm_num) (by rw [costSum_mixedSignInst]; norm_num)
    rw [hseg, mixedSign_and_sparseFinFour_sanity.1, mixedSign_and_sparseFinFour_sanity.2.1,
      costSum_mixedSignInst, costSum_mixedSignInst]
    norm_num
  exact ⟨hgl, hgr, hheur, hopt, hval, henv⟩

private lemma qkpObj_sparseFinFourInst (S : Finset (Fin 4)) :
    qkpObj sparseFinFourInst S =
      (if (0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S then 6 else 0) +
      (if (2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S then 4 else 0) := by
  classical
  rw [qkpObj_def, pairUtilSum_eq_sum, diagUtilSum_def]
  have hsum : ∀ f : Fin 4 → ℝ, ∑ i ∈ S, f i =
      ∑ i : Fin 4, if i ∈ S then f i else 0 := fun f ↦ by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Fin 4)).filter (· ∈ S) = S := by ext i; simp
    rw [hfilt]
  have hd : ∑ i ∈ S, sparseFinFourInst.diagUtil i = 0 := by simp
  rw [hd, add_zero, hsum fun i ↦ ∑ j ∈ S,
    if sparseFinFourInst.graph.Adj i j then sparseFinFourInst.pairUtil i j else 0]
  simp_rw [hsum fun j ↦
    if sparseFinFourInst.graph.Adj _ j then sparseFinFourInst.pairUtil _ j else 0]
  simp only [Fin.sum_univ_four, sparseFinFourInst_adj, sparseFinFourInst_pairUtil, Fin.isValue]
  by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
    simp [h0, h1, h2, h3]

private lemma costSum_sparseFinFourInst (S : Finset (Fin 4)) :
    costSum sparseFinFourInst S =
      (if (0 : Fin 4) ∈ S then 1 else 0) +
      (if (1 : Fin 4) ∈ S then 1 else 0) +
      (if (2 : Fin 4) ∈ S then 2 else 0) +
      (if (3 : Fin 4) ∈ S then 2 else 0) := by
  classical
  rw [costSum_def]
  have hsum : ∑ i ∈ S, sparseFinFourInst.cost i =
      ∑ i : Fin 4, if i ∈ S then sparseFinFourInst.cost i else 0 := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Fin 4)).filter (· ∈ S) = S := by ext i; simp
    rw [hfilt]
  rw [hsum, Fin.sum_univ_four]
  simp [Fin.isValue]

/-- Nested parametric cuts `∅ ⊂ {0, 1} ⊂ Finset.univ` on disconnected 4-node `sparseFinFourInst`,
realized at `λ = 4, 2, 0`. -/
theorem sparseFinFourInst_breakpoints :
    parametricMinCutSmallest sparseFinFourInst 4 = ∅ ∧
      parametricMinCutSmallest sparseFinFourInst 2 = {0, 1} ∧
      parametricMinCutSmallest sparseFinFourInst 0 = Finset.univ := by
  have h4 : ∀ T : Finset (Fin 4), IsRelaxedQKPOpt sparseFinFourInst 4 T ↔ T = ∅ := fun T ↦ by
    constructor
    · intro hT
      have h0 := hT ∅
      rw [relaxedQKPObj_empty, relaxedQKPObj_def, qkpObj_sparseFinFourInst,
        costSum_sparseFinFourInst] at h0
      ext i
      by_cases hi0 : (0 : Fin 4) ∈ T <;> by_cases hi1 : (1 : Fin 4) ∈ T <;>
        by_cases hi2 : (2 : Fin 4) ∈ T <;> by_cases hi3 : (3 : Fin 4) ∈ T <;>
        · simp only [hi0, hi1, hi2, hi3, and_true, and_false, ite_true, ite_false] at h0
          first
          | linarith
          | (fin_cases i <;> simp [hi0, hi1, hi2, hi3])
    · rintro rfl S
      rw [relaxedQKPObj_empty, relaxedQKPObj_def, qkpObj_sparseFinFourInst,
        costSum_sparseFinFourInst]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [h0, h1, h2, h3] <;> norm_num
  have h2 : ∀ T : Finset (Fin 4), IsRelaxedQKPOpt sparseFinFourInst 2 T ↔ T = {0, 1} := fun T ↦ by
    have hval : relaxedQKPObj sparseFinFourInst 2 {0, 1} = 2 := by
      rw [relaxedQKPObj_def, qkpObj_sparseFinFourInst, costSum_sparseFinFourInst]
      simp [Fin.isValue]; norm_num
    constructor
    · intro hT
      have h0 := hT {0, 1}
      rw [hval, relaxedQKPObj_def, qkpObj_sparseFinFourInst, costSum_sparseFinFourInst] at h0
      ext i
      by_cases hi0 : (0 : Fin 4) ∈ T <;> by_cases hi1 : (1 : Fin 4) ∈ T <;>
        by_cases hi2 : (2 : Fin 4) ∈ T <;> by_cases hi3 : (3 : Fin 4) ∈ T <;>
        · simp only [hi0, hi1, hi2, hi3, and_true, and_false, ite_true, ite_false] at h0
          first
          | linarith
          | (fin_cases i <;> simp [hi0, hi1, hi2, hi3])
    · rintro rfl S
      rw [hval, relaxedQKPObj_def, qkpObj_sparseFinFourInst, costSum_sparseFinFourInst]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [h0, h1, h2, h3] <;> norm_num
  have h0u : ∀ T : Finset (Fin 4),
      IsRelaxedQKPOpt sparseFinFourInst 0 T ↔ T = Finset.univ := fun T ↦ by
    have hval : relaxedQKPObj sparseFinFourInst 0 Finset.univ = 10 := by
      rw [relaxedQKPObj_def, qkpObj_sparseFinFourInst, costSum_sparseFinFourInst]
      simp; norm_num
    constructor
    · intro hT
      have h0 := hT Finset.univ
      rw [hval, relaxedQKPObj_def, qkpObj_sparseFinFourInst, costSum_sparseFinFourInst] at h0
      ext i
      by_cases hi0 : (0 : Fin 4) ∈ T <;> by_cases hi1 : (1 : Fin 4) ∈ T <;>
        by_cases hi2 : (2 : Fin 4) ∈ T <;> by_cases hi3 : (3 : Fin 4) ∈ T <;>
        · simp only [hi0, hi1, hi2, hi3, and_true, and_false, ite_true, ite_false] at h0
          first
          | linarith
          | (fin_cases i <;> simp [hi0, hi1, hi2, hi3])
    · rintro rfl S
      rw [hval, relaxedQKPObj_def, qkpObj_sparseFinFourInst, costSum_sparseFinFourInst]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [h0, h1, h2, h3] <;> norm_num
  exact ⟨(parametricMinCut_eq_of_unique sparseFinFourInst h4).1,
    (parametricMinCut_eq_of_unique sparseFinFourInst h2).1,
    (parametricMinCut_eq_of_unique sparseFinFourInst h0u).1⟩

/-- Between `{0, 1}` (`B = 2`) and `Finset.univ` (`B = 6`) on `sparseFinFourInst` at budget
`B = 3`: `greedyLeft` stops with `{0, 1}`, and `greedyRight` removes `{2, 3}` in either tie-break
order (updating remaining `δ` from `-2` to `-2 + 4/2 = 0` via `greedyRightDelta_erase`) and
calls `greedyLeftLoop`, recovering the true QKP optimum `{0, 1}` (`qkpOptVal = 6`). -/
theorem sparseFinFourInst_greedy_at_three :
    greedyLeft sparseFinFourInst 3 {0, 1} = {0, 1} ∧
      greedyRight sparseFinFourInst 3 Finset.univ = {0, 1} ∧
      IsQKPOptimal sparseFinFourInst 3 {0, 1} ∧
      qkpOptVal sparseFinFourInst 3 = 6 := by
  have hc01 : greedyLeftCandidates sparseFinFourInst 3 {0, 1} = ∅ := by
    ext i
    rw [mem_greedyLeftCandidates_iff, costSum_sparseFinFourInst]
    fin_cases i
    · simp
    · simp
    · simp; norm_num
    · simp; norm_num
  have hgl : greedyLeft sparseFinFourInst 3 {0, 1} = {0, 1} := by
    dsimp only [greedyLeft]
    rw [ite_eq_right (by decide)]
    exact greedyLeftLoop_eq_self_of_empty _ hc01
  have hgr : greedyRight sparseFinFourInst 3 Finset.univ = {0, 1} := by
    have hd_eval : ∀ i : Fin 4, greedyRightDelta sparseFinFourInst Finset.univ i =
        match i with | 0 => -6 | 1 => -6 | 2 => -2 | 3 => -2 := by
      intro i
      rw [greedyRightDelta_def]
      rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) i with
        rfl | rfl | rfl | rfl
      · have he : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
        rw [he, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        simp [symmPairUtil_sparseFinFourInst]
      · have he : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
        rw [he, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        simp [symmPairUtil_sparseFinFourInst]
      · have he : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
        rw [he, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        simp [symmPairUtil_sparseFinFourInst]; norm_num
      · have he : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
        rw [he, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        simp [symmPairUtil_sparseFinFourInst]; norm_num
    let f₀ : Fin 4 → ℝ := fun i ↦ -|greedyRightDelta sparseFinFourInst Finset.univ i|
    have hchoice : argMaxFinset Finset.univ Finset.univ_nonempty f₀ = 2 ∨
        argMaxFinset Finset.univ Finset.univ_nonempty f₀ = 3 := by
      generalize hm : argMaxFinset Finset.univ Finset.univ_nonempty f₀ = m
      have hge := le_argMaxFinset Finset.univ Finset.univ_nonempty f₀ (Finset.mem_univ 2)
      rw [hm] at hge
      rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) m with
        rfl | rfl | rfl | rfl
      · exfalso; dsimp only [f₀] at hge; rw [hd_eval 0, hd_eval 2] at hge; norm_num at hge
      · exfalso; dsimp only [f₀] at hge; rw [hd_eval 1, hd_eval 2] at hge; norm_num at hge
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hgt_u : max (3 : ℝ) 0 < costSum sparseFinFourInst Finset.univ := by
      rw [costSum_sparseFinFourInst]; norm_num
    have hloop_u : greedyRightRemoveLoop sparseFinFourInst 3 Finset.univ = {0, 1} := by
      rw [greedyRightRemoveLoop_step_eq _ hgt_u]
      rcases hchoice with h2 | h3
      · rw [show argMaxFinset _ _ _ = (2 : Fin 4) from h2]
        have hu2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
        have hgt013 : max (3 : ℝ) 0 < costSum sparseFinFourInst {0, 1, 3} := by
          rw [costSum_sparseFinFourInst]; norm_num
        have harg3 : argMaxFinset ({0, 1, 3} : Finset (Fin 4)) (by decide)
            (fun i ↦ -|greedyRightDelta sparseFinFourInst {0, 1, 3} i|) = 3 := by
          refine argMaxFinset_eq_of_strict_max _ _ _ (i₀ := 3) (by decide) fun i hi hne3 ↦ ?_
          have heq013 : ({0, 1, 3} : Finset (Fin 4)) = (Finset.univ : Finset (Fin 4)).erase 2 :=
            hu2.symm
          have hi' : i ∈ (Finset.univ : Finset (Fin 4)).erase 2 := heq013 ▸ hi
          have h3' : (3 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)).erase 2 := heq013 ▸ by decide
          rw [heq013, greedyRightDelta_erase sparseFinFourInst (Finset.mem_univ 2) hi',
            greedyRightDelta_erase sparseFinFourInst (Finset.mem_univ 2) h3', hd_eval 3]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          · rw [hd_eval 0, symmPairUtil_sparseFinFourInst, symmPairUtil_sparseFinFourInst]
            simp; norm_num
          · rw [hd_eval 1, symmPairUtil_sparseFinFourInst, symmPairUtil_sparseFinFourInst]
            simp; norm_num
          · exact absurd rfl hne3
        rw [hu2, greedyRightRemoveLoop_step_eq _ hgt013]
        convert greedyRightRemoveLoop_eq_self sparseFinFourInst (B := 3) (S := {0, 1}) (by
          rw [costSum_sparseFinFourInst]; norm_num) using 2
        rw [harg3]; decide
      · rw [show argMaxFinset _ _ _ = (3 : Fin 4) from h3]
        have hu3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
        have hgt012 : max (3 : ℝ) 0 < costSum sparseFinFourInst {0, 1, 2} := by
          rw [costSum_sparseFinFourInst]; norm_num
        have harg2 : argMaxFinset ({0, 1, 2} : Finset (Fin 4)) (by decide)
            (fun i ↦ -|greedyRightDelta sparseFinFourInst {0, 1, 2} i|) = 2 := by
          refine argMaxFinset_eq_of_strict_max _ _ _ (i₀ := 2) (by decide) fun i hi hne2 ↦ ?_
          have heq012 : ({0, 1, 2} : Finset (Fin 4)) = (Finset.univ : Finset (Fin 4)).erase 3 :=
            hu3.symm
          have hi' : i ∈ (Finset.univ : Finset (Fin 4)).erase 3 := heq012 ▸ hi
          have h2' : (2 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)).erase 3 := heq012 ▸ by decide
          rw [heq012, greedyRightDelta_erase sparseFinFourInst (Finset.mem_univ 3) hi',
            greedyRightDelta_erase sparseFinFourInst (Finset.mem_univ 3) h2', hd_eval 2]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          · rw [hd_eval 0, symmPairUtil_sparseFinFourInst, symmPairUtil_sparseFinFourInst]
            simp; norm_num
          · rw [hd_eval 1, symmPairUtil_sparseFinFourInst, symmPairUtil_sparseFinFourInst]
            simp; norm_num
          · exact absurd rfl hne2
        rw [hu3, greedyRightRemoveLoop_step_eq _ hgt012]
        convert greedyRightRemoveLoop_eq_self sparseFinFourInst (B := 3) (S := {0, 1}) (by
          rw [costSum_sparseFinFourInst]; norm_num) using 2
        rw [harg2]; decide
    dsimp only [greedyRight]
    rw [hloop_u, ite_eq_left (by rw [costSum_sparseFinFourInst]; norm_num)]
    exact hgl
  have hopt : IsQKPOptimal sparseFinFourInst 3 {0, 1} := by
    refine ⟨?_, fun T hT ↦ ?_⟩
    · rw [isQKPFeasible_iff, costSum_sparseFinFourInst]; norm_num
    · rw [isQKPFeasible_iff, costSum_sparseFinFourInst] at hT
      rw [qkpObj_sparseFinFourInst, qkpObj_sparseFinFourInst]
      by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
        by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T <;>
        simp_all <;> linarith
  have hval : qkpOptVal sparseFinFourInst 3 = 6 := by
    rw [← hopt.qkpObj_eq_qkpOptVal, qkpObj_sparseFinFourInst]
    norm_num
  exact ⟨hgl, hgr, hopt, hval⟩

/-- For budget `B = 1 < B₁ = 2` on `sparseFinFourInst`, `greedyLeft` starts from `∅`, selects
a maximum-`weightedDeg` seed in `{0, 1}` (attaining weighted degree `6` vs `4` on `{2, 3}`),
and returns an optimal singleton solution `{0}` or `{1}` (`qkpOptVal = 0`). -/
theorem sparseFinFourInst_greedyLeft_at_one :
    (greedyLeft sparseFinFourInst 1 ∅ = {0} ∨ greedyLeft sparseFinFourInst 1 ∅ = {1}) ∧
      IsQKPOptimal sparseFinFourInst 1 (greedyLeft sparseFinFourInst 1 ∅) ∧
      qkpOptVal sparseFinFourInst 1 = 0 := by
  have hw : ∀ i : Fin 4, weightedDeg sparseFinFourInst i =
      match i with | 0 => 6 | 1 => 6 | 2 => 4 | 3 => 4 := fun i ↦ by
    rw [weightedDeg_def, Fin.sum_univ_four]
    fin_cases i <;> simp [symmPairUtil_sparseFinFourInst]
  let iSeed := argMaxFinset Finset.univ Finset.univ_nonempty (weightedDeg sparseFinFourInst)
  have hge : weightedDeg sparseFinFourInst 0 ≤ weightedDeg sparseFinFourInst iSeed :=
    le_argMaxFinset Finset.univ Finset.univ_nonempty (weightedDeg sparseFinFourInst)
      (Finset.mem_univ 0)
  have hseed : iSeed = 0 ∨ iSeed = 1 := by
    rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) iSeed with
      h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; rw [h, hw 2, hw 0] at hge; norm_num at hge
    · exfalso; rw [h, hw 3, hw 0] at hge; norm_num at hge
  have hc0 : greedyLeftCandidates sparseFinFourInst 1 {0} = ∅ := by
    ext j
    rw [mem_greedyLeftCandidates_iff, costSum_sparseFinFourInst]
    fin_cases j <;> simp
  have hc1 : greedyLeftCandidates sparseFinFourInst 1 {1} = ∅ := by
    ext j
    rw [mem_greedyLeftCandidates_iff, costSum_sparseFinFourInst]
    fin_cases j <;> simp
  have hres : greedyLeft sparseFinFourInst 1 ∅ = {0} ∨
      greedyLeft sparseFinFourInst 1 ∅ = {1} := by
    dsimp only [greedyLeft]
    rw [ite_eq_left rfl, dite_eq_left Finset.univ_nonempty]
    change (if sparseFinFourInst.cost iSeed ≤ 1 then greedyLeftLoop sparseFinFourInst 1 {iSeed}
      else greedyLeftLoop sparseFinFourInst 1 ∅) = {0} ∨
      (if sparseFinFourInst.cost iSeed ≤ 1 then greedyLeftLoop sparseFinFourInst 1 {iSeed}
        else greedyLeftLoop sparseFinFourInst 1 ∅) = {1}
    rcases hseed with h0 | h1
    · left
      rw [h0, ite_eq_left (by simp), greedyLeftLoop_eq_self_of_empty _ hc0]
    · right
      rw [h1, ite_eq_left (by simp), greedyLeftLoop_eq_self_of_empty _ hc1]
  have hopt0 : IsQKPOptimal sparseFinFourInst 1 {0} := by
    refine ⟨by rw [isQKPFeasible_iff, costSum_sparseFinFourInst]; norm_num, fun T hT ↦ ?_⟩
    rw [isQKPFeasible_iff, costSum_sparseFinFourInst] at hT
    rw [qkpObj_sparseFinFourInst, qkpObj_sparseFinFourInst]
    by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
      by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T <;>
      simp_all <;> linarith
  have hopt1 : IsQKPOptimal sparseFinFourInst 1 {1} := by
    refine ⟨by rw [isQKPFeasible_iff, costSum_sparseFinFourInst]; norm_num, fun T hT ↦ ?_⟩
    rw [isQKPFeasible_iff, costSum_sparseFinFourInst] at hT
    rw [qkpObj_sparseFinFourInst, qkpObj_sparseFinFourInst]
    by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
      by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T <;>
      simp_all <;> linarith
  have hopt : IsQKPOptimal sparseFinFourInst 1 (greedyLeft sparseFinFourInst 1 ∅) := by
    rcases hres with h | h <;> rw [h]
    · exact hopt0
    · exact hopt1
  have hval : qkpOptVal sparseFinFourInst 1 = 0 := by
    rw [← hopt0.qkpObj_eq_qkpOptVal, qkpObj_sparseFinFourInst]
    norm_num
  exact ⟨hres, hopt, hval⟩

end ConcreteVerifications

end Papers.arxiv_2408_12183
