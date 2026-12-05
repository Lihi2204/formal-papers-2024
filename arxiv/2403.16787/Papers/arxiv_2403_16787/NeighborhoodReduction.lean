module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennedy A. G. Araújo, Ernesto G. Birgin,
   Débora P. Ronconi, "Local search and trajectory metaheuristics for the flexible job shop
   scheduling problem with sequencing flexibility and position-based learning effect",
   arXiv:2403.16787 (v1), https://arxiv.org/abs/2403.16787v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16787.CycleFreeInsertion

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Exact Neighborhood Reduction, Zero-Learning Baseline, and Learning Counterexample

This module formalizes the exact neighborhood reduction criterion for single-operation relocation,
the classical zero-learning critical-path relocation lower bound, and the concrete 5-operation,
2-machine counterexample under position-based learning from Section 2 of Araújo, Birgin, and
Ronconi (`arXiv:2403.16787v1`):

1. **Exact neighborhood reduction
   (`Schedule.makespan_le_insertSchedule_of_xi_ge_of_gt_lastCriticalPos`,
   `Schedule.le_min_upperGamma_lastCriticalPos_of_makespan_insertSchedule_lt`)**: whenever the
   reduced critical-walk length `ξ` is at least the current makespan and `γ > lastCriticalPos`,
   reinserting `v` at `(κ, γ)` yields makespan at least `ξ` (and hence cannot strictly improve the
   current makespan).
2. **Zero-learning critical-path lower bound
   (`Schedule.makespan_le_insertSchedule_of_not_mem_criticalPath_zero_learning`)**: when
   `learningRate = 0`, relocating any operation absent from a critical path cannot strictly reduce
   the makespan.
3. **Position-based learning counterexample (`fig1Instance`, `fig2aSchedule`, `fig2bSchedule`,
   `counterexample_learning_noncritical_relocation`)**: on the 5-operation, 2-machine instance with
   `learningRate = 1`, operation `1` is absent from every critical path of `fig2aSchedule`, yet
   relocating it to position `2` on machine `1` produces the feasible schedule `fig2bSchedule` and
   strictly reduces the makespan from `658` to `528`.

## Main declarations (in `Papers.arxiv_2403_16787`)

- `Schedule.makespan_le_insertSchedule_of_xi_ge_of_gt_lastCriticalPos`,
  `Schedule.le_min_upperGamma_lastCriticalPos_of_makespan_insertSchedule_lt`
- `Schedule.makespan_le_insertSchedule_of_not_mem_criticalPath_zero_learning`
- `fig1Instance`, `isWellFormed_fig1Instance`, `fig2aSchedule`, `isFeasible_fig2aSchedule`,
  `makespan_fig2aSchedule`, `not_mem_criticalPath_fig2aSchedule`, `fig2bSchedule`,
  `fig2bSchedule_eq_insertSchedule`, `isFeasible_fig2bSchedule`, `makespan_fig2bSchedule`,
  `counterexample_learning_noncritical_relocation`

## Source correspondence

- `arbro2024.tex` (`arXiv:2403.16787v1`):
  - Section 2 (`\label{ls}`, lines 194–195, 290, 330–334):
    `Schedule.makespan_le_insertSchedule_of_xi_ge_of_gt_lastCriticalPos`,
    `Schedule.le_min_upperGamma_lastCriticalPos_of_makespan_insertSchedule_lt`.
  - Section 2 (`\label{ls}`, lines 186–188):
    `Schedule.makespan_le_insertSchedule_of_not_mem_criticalPath_zero_learning`.
  - Section 2, Figures 1 and 2 (`\label{fig1}`, lines 93–186):
    `fig1Instance`, `isWellFormed_fig1Instance`, `fig2aSchedule`, `isFeasible_fig2aSchedule`,
    `makespan_fig2aSchedule`, `not_mem_criticalPath_fig2aSchedule`, `fig2bSchedule`,
    `fig2bSchedule_eq_insertSchedule`, `isFeasible_fig2bSchedule`, `makespan_fig2bSchedule`,
    `counterexample_learning_noncritical_relocation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_16787

open Digraph Relation Scheduling TauCeti

universe u v

/-! ### Main exact neighborhood reduction theorem -/

section NeighborhoodReduction

variable {O : Type u} {F : Type v}

/-- **Exact neighborhood reduction theorem**: if `P_minus` is a critical walk of
`S.reducedDigraph I v` under `S.reducedWeight I v` with length `ξ ≥ S.makespan`, and `v` is
reinserted on an eligible machine `κ` at a cycle-free position `γ > S.lastCriticalPos`, then the
resulting schedule has makespan at least `ξ` (and hence at least `S.makespan`). -/
theorem Schedule.makespan_le_insertSchedule_of_xi_ge_of_gt_lastCriticalPos
    [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    {S : Schedule O F} (hS : S.IsFeasible I) (v : O)
    (P_minus : ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode)
    (hP_minus : (S.reducedDigraph I v).IsCriticalWalk (S.reducedWeight I v) P_minus)
    {κ : F} (hκ : κ ∈ I.eligible v) {γ : ℕ}
    (hlow : S.lowerGamma I v κ + 1 ≤ γ) (hup : γ ≤ S.upperGamma I v κ)
    (hxi : S.makespan I hprec hS.digraph_isAcyclic ≤
      S.reducedCriticalLength I v hprec
        (S.isAcyclic_reducedDigraph hS.queueConsistent hS.digraph_isAcyclic v))
    (hgt : S.lastCriticalPos v P_minus.vertices κ < γ) :
    let hacyc_red := S.isAcyclic_reducedDigraph hS.queueConsistent hS.digraph_isAcyclic v
    let hacyc_ins := (S.isAcyclic_insertSchedule_iff hS.queueConsistent hS.digraph_isAcyclic v κ
      (by omega) (hup.trans (S.upperGamma_le_length_add_one I v κ))).mpr ⟨hlow, hup⟩
    S.reducedCriticalLength I v hprec hacyc_red ≤
      (S.insertSchedule v κ γ).makespan I hprec hacyc_ins ∧
    S.makespan I hprec hS.digraph_isAcyclic ≤
      (S.insertSchedule v κ γ).makespan I hprec hacyc_ins := by
  intro hacyc_red hacyc_ins
  have hγ1 : 1 ≤ γ := by omega
  have hγ2 : γ ≤ (S.removeQueues v κ).length + 1 :=
    hup.trans (S.upperGamma_le_length_add_one I v κ)
  have hv_nonneg : 0 ≤ (S.insertSchedule v κ γ).vertexWeight I (Sum.inr v) := by
    rw [Schedule.vertexWeight_inr]
    exact Schedule.opWeight_nonneg (by simpa using hp v κ hκ)
  have hw_dom : ∀ x ∈ P_minus.vertices,
      S.reducedWeight I v x ≤ (S.insertSchedule v κ γ).vertexWeight I x := by
    intro x hx
    cases x with
    | inl _ => simp
    | inr u =>
      by_cases huv : u = v
      · subst huv; simpa using hv_nonneg
      · rw [Schedule.vertexWeight_inr]
        by_cases huκ : S.assign u = κ
        · have hu_mem : u ∈ S.removeQueues v κ :=
            hS.queueConsistent.mem_removeQueues_iff.mpr ⟨huv, huκ⟩
          have hpos_lt : queuePos (S.removeQueues v κ) u < γ :=
            (S.queuePos_le_lastCriticalPos_of_mem hu_mem hx).trans_lt hgt
          rw [S.opWeight_insertSchedule_eq_reducedWeight_of_queuePos_lt
            hS.queueConsistent I hγ2 huv huκ hpos_lt]
        · rw [S.opWeight_insertSchedule_eq_reducedWeight_of_assign_ne I γ huv huκ]
  obtain ⟨Q_plus, hQ_plus⟩ := S.exists_walk_insertSchedule_ge_walk_reducedDigraph
    hγ1 hγ2 hv_nonneg P_minus hw_dom
  have hP_eq : (S.reducedDigraph I v).walkVertexWeight (S.reducedWeight I v) P_minus =
      S.reducedCriticalLength I v hprec hacyc_red :=
    hP_minus.walkVertexWeight_eq hacyc_red _
  have hxi_le : S.reducedCriticalLength I v hprec hacyc_red ≤
      (S.insertSchedule v κ γ).makespan I hprec hacyc_ins := by
    rw [← hP_eq]
    exact hQ_plus.trans ((S.insertSchedule v κ γ).walkVertexWeight_le_makespan hprec hacyc_ins _)
  exact ⟨hxi_le, hxi.trans hxi_le⟩

/-- **Strict-improvement upper-bound pruning corollary**: when `S.makespan` does not exceed
`S.reducedCriticalLength`, any cycle-free insertion position `γ` on `κ ∈ I.eligible v` that
strictly decreases the makespan must satisfy
`γ ≤ min (S.upperGamma I v κ) (S.lastCriticalPos v P_minus.vertices κ)`. -/
theorem Schedule.le_min_upperGamma_lastCriticalPos_of_makespan_insertSchedule_lt
    [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    {S : Schedule O F} (hS : S.IsFeasible I) (v : O)
    (P_minus : ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode)
    (hP_minus : (S.reducedDigraph I v).IsCriticalWalk (S.reducedWeight I v) P_minus)
    {κ : F} (hκ : κ ∈ I.eligible v) {γ : ℕ}
    (hlow : S.lowerGamma I v κ + 1 ≤ γ) (hup : γ ≤ S.upperGamma I v κ)
    (hxi : S.makespan I hprec hS.digraph_isAcyclic ≤
      S.reducedCriticalLength I v hprec
        (S.isAcyclic_reducedDigraph hS.queueConsistent hS.digraph_isAcyclic v))
    (hlt : (S.insertSchedule v κ γ).makespan I hprec
        ((S.isAcyclic_insertSchedule_iff hS.queueConsistent hS.digraph_isAcyclic v κ
          (by omega) (hup.trans (S.upperGamma_le_length_add_one I v κ))).mpr ⟨hlow, hup⟩) <
      S.makespan I hprec hS.digraph_isAcyclic) :
    γ ≤ min (S.upperGamma I v κ) (S.lastCriticalPos v P_minus.vertices κ) := by
  refine le_min hup ?_
  by_contra hgt
  push Not at hgt
  have hge := (S.makespan_le_insertSchedule_of_xi_ge_of_gt_lastCriticalPos hprec hp hS v
    P_minus hP_minus hκ hlow hup hxi hgt).2
  exact hlt.not_ge hge

end NeighborhoodReduction

/-! ### Zero-learning baseline vs. position-based learning counterexample -/

section ZeroLearningAndCounterexample

section ZeroLearning

variable {O : Type u} {F : Type v}

private lemma isConsecutiveIn_erase_of_ne [DecidableEq O] {q : List O} {a b v : O}
    (ha : a ≠ v) (hb : b ≠ v) (h : IsConsecutiveIn a b q) :
    IsConsecutiveIn a b (q.erase v) := by
  rcases h with ⟨l₁, l₂, rfl⟩
  induction l₁ with
  | nil =>
    rw [List.nil_append, List.erase_cons_tail (by simp [ha]),
      List.erase_cons_tail (by simp [hb])]
    exact ⟨[], l₂.erase v, rfl⟩
  | cons c cs ih =>
    by_cases hcv : c = v
    · subst hcv; simpa using ⟨cs, l₂, rfl⟩
    · rw [List.cons_append, List.erase_cons_tail (by simp [hcv])]
      rcases ih with ⟨m₁, m₂, hm⟩
      exact ⟨c :: m₁, m₂, by simp [hm]⟩

private lemma end_mem_arrowWalk_vertices {V : Type*} {D : Digraph V} {s z : V}
    (W : ArrowWalk D.AdjHom s z) : z ∈ W.vertices := by
  cases W with
  | nil => simp
  | @cons x _ W' e =>
    let W₀ : ArrowWalk D.AdjHom s x := W'
    change z ∈ (W₀.cons e).vertices
    rw [(ArrowWalk.vertices_cons W₀ e).trans List.concat_eq_append]
    simp

private lemma exists_walk_reducedDigraph_of_not_mem [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} {v : O} {z : Bool ⊕ O}
    (W : ArrowWalk (S.digraph I).AdjHom sourceNode z) (hv : Sum.inr v ∉ W.vertices) :
    ∃ W_red : ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode z,
      W_red.vertices = W.vertices := by
  induction W with
  | nil => exact ⟨.nil sourceNode, rfl⟩
  | @cons x y W' e ih =>
    let W₀ : ArrowWalk (S.digraph I).AdjHom sourceNode x := W'
    have hverts : (W₀.cons e).vertices = W₀.vertices ++ [y] :=
      (ArrowWalk.vertices_cons W₀ e).trans List.concat_eq_append
    have hv₀ : Sum.inr v ∉ W₀.vertices := fun h ↦ hv (hverts ▸ List.mem_append_left _ h)
    have hvy : y ≠ Sum.inr v := fun h ↦ hv (h ▸ hverts ▸ List.mem_append_right _ (by simp))
    have hvx : x ≠ Sum.inr v := fun h ↦ hv₀ (h ▸ end_mem_arrowWalk_vertices W₀)
    obtain ⟨W'_red, hW'_eq⟩ := ih hv₀
    have hadj_red : (S.reducedDigraph I v).Adj x y := by
      rcases e.down with hbase | ⟨k, a, b, rfl, rfl, hcon⟩
      · exact Or.inl hbase
      · refine Or.inr ⟨k, a, b, rfl, rfl, ?_⟩
        rw [Schedule.removeQueues_def]
        split_ifs
        · exact isConsecutiveIn_erase_of_ne (fun h ↦ hvx (congrArg Sum.inr h))
            (fun h ↦ hvy (congrArg Sum.inr h)) hcon
        · exact hcon
    refine ⟨W'_red.cons ⟨hadj_red⟩, ?_⟩
    rw [(ArrowWalk.vertices_cons W'_red ⟨hadj_red⟩).trans List.concat_eq_append, hW'_eq, hverts]

/-- **Classical zero-learning non-critical relocation lower bound**: when `I.learningRate = 0` and
processing times are nonnegative on eligible machines, relocating any operation `v` absent from a
critical path `P` of `S` to any cycle-free position `(κ, γ)` cannot strictly reduce the makespan. -/
theorem Schedule.makespan_le_insertSchedule_of_not_mem_criticalPath_zero_learning
    [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} (hprec : I.prec.IsAcyclic) (hrate : I.learningRate = 0)
    (hp : ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k)
    {S : Schedule O F} (hS : S.IsFeasible I)
    {P : ArrowWalk (S.digraph I).AdjHom sourceNode sinkNode} (hP : S.IsCriticalPath I P)
    {v : O} (hv : Sum.inr v ∉ P.vertices)
    {κ : F} (hκ : κ ∈ I.eligible v) {γ : ℕ}
    (hlow : S.lowerGamma I v κ + 1 ≤ γ) (hup : γ ≤ S.upperGamma I v κ) :
    let hacyc_ins := (S.isAcyclic_insertSchedule_iff hS.queueConsistent hS.digraph_isAcyclic v κ
      (by omega) (hup.trans (S.upperGamma_le_length_add_one I v κ))).mpr ⟨hlow, hup⟩
    S.makespan I hprec hS.digraph_isAcyclic ≤
      (S.insertSchedule v κ γ).makespan I hprec hacyc_ins := by
  intro hacyc_ins
  obtain ⟨P_minus, hP_verts⟩ := exists_walk_reducedDigraph_of_not_mem P hv
  have hv_nonneg : 0 ≤ (S.insertSchedule v κ γ).vertexWeight I (Sum.inr v) := by
    rw [Schedule.vertexWeight_inr]
    exact Schedule.opWeight_nonneg (by simpa using hp v κ hκ)
  have hw_dom : ∀ x ∈ P_minus.vertices,
      S.vertexWeight I x ≤ (S.insertSchedule v κ γ).vertexWeight I x := by
    intro x hx
    rw [hP_verts] at hx
    cases x with
    | inl _ => simp
    | inr u =>
      have huv : u ≠ v := fun h ↦ hv (h ▸ hx)
      simp [Schedule.opWeight_def, hrate, huv]
  obtain ⟨Q_plus, hQ_plus⟩ := S.exists_walk_insertSchedule_ge_walk_reducedDigraph
    (by omega) (hup.trans (S.upperGamma_le_length_add_one I v κ)) hv_nonneg P_minus hw_dom
  have hP_eq : (S.digraph I).walkVertexWeight (S.vertexWeight I) P =
      S.makespan I hprec hS.digraph_isAcyclic :=
    (S.isCriticalPath_iff_walkVertexWeight_eq_makespan hprec hS.digraph_isAcyclic P).mp hP
  have hred_eq : (S.reducedDigraph I v).walkVertexWeight (S.vertexWeight I) P_minus =
      (S.digraph I).walkVertexWeight (S.vertexWeight I) P := by
    simp [Digraph.walkVertexWeight_def, hP_verts]
  rw [← hP_eq, ← hred_eq]
  exact hQ_plus.trans ((S.insertSchedule v κ γ).walkVertexWeight_le_makespan hprec hacyc_ins _)

end ZeroLearning

section Counterexample

private lemma walkVertexWeight_le_and_slack {V : Type*} [DecidableEq V] {D : Digraph V}
    {w d : V → ℤ} {s x₀ : V} {Δ : ℤ} (hΔ : 0 ≤ Δ) (hs : w s ≤ d s)
    (hstep : ∀ u y, D.Adj u y → d u + w y + (if u = x₀ then Δ else 0) ≤ d y) :
    (∀ {z : V} (p : ArrowWalk D.AdjHom s z), D.walkVertexWeight w p ≤ d z) ∧
    (∀ {z : V} (p : ArrowWalk D.AdjHom s z),
      x₀ ≠ z → x₀ ∈ p.vertices → D.walkVertexWeight w p + Δ ≤ d z) := by
  have hub : ∀ {z : V} (p : ArrowWalk D.AdjHom s z), D.walkVertexWeight w p ≤ d z := by
    intro z p
    induction p with
    | nil => simpa using hs
    | @cons u y p' e ih =>
      let p₀ : ArrowWalk D.AdjHom s u := p'
      have ih₀ : D.walkVertexWeight w p₀ ≤ d u := ih
      have hadj := hstep u y e.down
      have h0 : 0 ≤ (if u = x₀ then Δ else 0) := by split_ifs <;> omega
      change D.walkVertexWeight w (p₀.cons e) ≤ d y
      rw [Digraph.walkVertexWeight_cons]; omega
  refine ⟨hub, fun {z} p hne hmem ↦ ?_⟩
  induction p with
  | nil => simp [hne] at hmem
  | @cons u y p' e ih =>
    let p₀ : ArrowWalk D.AdjHom s u := p'
    have hverts : (p₀.cons e).vertices = p₀.vertices ++ [y] :=
      (ArrowWalk.vertices_cons p₀ e).trans List.concat_eq_append
    have hmem₀ : x₀ ∈ p₀.vertices := by
      rcases List.mem_append.mp (hverts ▸ hmem) with h1 | h2
      · exact h1
      · exact (hne (List.mem_singleton.mp h2)).elim
    have hadj := hstep u y e.down
    change D.walkVertexWeight w (p₀.cons e) + Δ ≤ d y
    rw [Digraph.walkVertexWeight_cons]
    by_cases hu : u = x₀
    · subst hu; have := hub p₀; simp only [↓reduceIte] at hadj; omega
    · have ih₀ : D.walkVertexWeight w p₀ + Δ ≤ d u := ih (Ne.symm hu) hmem₀
      simp only [hu, ↓reduceIte] at hadj; omega

private lemma isAcyclic_of_rank {V : Type*} {D : Digraph V} (r : V → ℕ)
    (hr : ∀ u y, D.Adj u y → r u < r y) : D.IsAcyclic := by
  have htr : ∀ {u y : V}, TransGen D.Adj u y → r u < r y := by
    intro u y ht
    induction ht with
    | single hadj => exact hr _ _ hadj
    | tail _ hadj ih => exact ih.trans (hr _ _ hadj)
  exact fun v hvv ↦ Nat.lt_irrefl (r v) (htr hvv)

/-- 5-operation, 2-machine FJS-SF-LE benchmark instance with learning rate `α = 1`, full machine
eligibility, standard processing time `10` at operation `3` and `1` elsewhere, and precedence arcs
`(0, 1)`, `(1, 2)`, and `(3, 4)`. -/
def fig1Instance : FJSInstance (Fin 5) (Fin 2) where
  eligible _ := Set.univ
  procTime i _ := if i = 3 then 10 else 1
  prec := ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4)⟩
  learningRate := 1

/-- Definitional unfolding of `fig1Instance`. -/
lemma fig1Instance_def :
    fig1Instance =
      { eligible := fun _ ↦ Set.univ
        procTime := fun i _ ↦ if i = 3 then 10 else 1
        prec := ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4)⟩
        learningRate := 1 } := rfl

/-- `fig1Instance` satisfies `FJSInstance.IsWellFormed`. -/
theorem isWellFormed_fig1Instance : fig1Instance.IsWellFormed := by
  refine ⟨isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun i j h ↦ ?_⟩,
    by norm_num [fig1Instance_def], fun _ ↦ ⟨0, Set.mem_univ 0⟩,
    fun i _ _ ↦ by rw [fig1Instance_def]; dsimp only; split_ifs <;> norm_num⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Initial feasible schedule on `Fin 5` and `Fin 2` in which machine `0` processes `[1]` and
machine `1` processes `[0, 3, 4, 2]`. -/
def fig2aSchedule : Schedule (Fin 5) (Fin 2) where
  assign i := if i = 1 then 0 else 1
  queues k := if k = 0 then [1] else [0, 3, 4, 2]

/-- Definitional unfolding of `fig2aSchedule`. -/
lemma fig2aSchedule_def :
    fig2aSchedule =
      { assign := fun i ↦ if i = 1 then 0 else 1
        queues := fun k ↦ if k = 0 then [1] else [0, 3, 4, 2] } := rfl

/-- Relocated feasible schedule on `Fin 5` and `Fin 2` in which machine `0` is empty and machine
`1` processes `[0, 1, 3, 4, 2]`. -/
def fig2bSchedule : Schedule (Fin 5) (Fin 2) where
  assign _ := 1
  queues k := if k = 0 then [] else [0, 1, 3, 4, 2]

/-- Definitional unfolding of `fig2bSchedule`. -/
lemma fig2bSchedule_def :
    fig2bSchedule =
      { assign := fun _ ↦ 1
        queues := fun k ↦ if k = 0 then [] else [0, 1, 3, 4, 2] } := rfl

/-- `fig2bSchedule` is obtained from `fig2aSchedule` by relocating operation `1` to machine `1` at
1-based position `2`. -/
theorem fig2bSchedule_eq_insertSchedule :
    fig2bSchedule = fig2aSchedule.insertSchedule 1 1 2 := by
  ext x : 2
  · fin_cases x <;> decide
  · fin_cases x <;> decide

private def figRank : Bool ⊕ Fin 5 → ℕ
  | Sum.inl false => 0
  | Sum.inl true => 6
  | Sum.inr 0 => 1
  | Sum.inr 1 => 2
  | Sum.inr 3 => 3
  | Sum.inr 4 => 4
  | Sum.inr 2 => 5

private lemma baseDigraph_fig1_cases {u v : Bool ⊕ Fin 5}
    (h : (baseDigraph fig1Instance.prec).Adj u v) :
    (u = Sum.inr 0 ∧ v = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ v = Sum.inr 2) ∨
    (u = Sum.inr 3 ∧ v = Sum.inr 4) ∨ (u = sourceNode ∧ v = Sum.inr 0) ∨
    (u = sourceNode ∧ v = Sum.inr 3) ∨ (u = Sum.inr 2 ∧ v = sinkNode) ∨
    (u = Sum.inr 4 ∧ v = sinkNode) := by
  rcases h with ⟨i, j, rfl, rfl, hp⟩ | ⟨j, rfl, rfl, hsrc⟩ | ⟨i, rfl, rfl, hsnk⟩
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr (.inl ⟨rfl, rfl⟩))]
  · fin_cases j
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact (hsrc 0 (.inl ⟨rfl, rfl⟩)).elim
    · exact (hsrc 1 (.inr (.inl ⟨rfl, rfl⟩))).elim
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    · exact (hsrc 3 (.inr (.inr ⟨rfl, rfl⟩))).elim
  · fin_cases i
    · exact (hsnk 1 (.inl ⟨rfl, rfl⟩)).elim
    · exact (hsnk 2 (.inr (.inl ⟨rfl, rfl⟩))).elim
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    · exact (hsnk 4 (.inr (.inr ⟨rfl, rfl⟩))).elim
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))

private lemma digraph_fig2a_cases {u v : Bool ⊕ Fin 5}
    (h : (fig2aSchedule.digraph fig1Instance).Adj u v) :
    (u = sourceNode ∧ v = Sum.inr 0) ∨ (u = sourceNode ∧ v = Sum.inr 3) ∨
    (u = Sum.inr 0 ∧ v = Sum.inr 1) ∨ (u = Sum.inr 0 ∧ v = Sum.inr 3) ∨
    (u = Sum.inr 1 ∧ v = Sum.inr 2) ∨ (u = Sum.inr 3 ∧ v = Sum.inr 4) ∨
    (u = Sum.inr 4 ∧ v = Sum.inr 2) ∨ (u = Sum.inr 2 ∧ v = sinkNode) ∨
    (u = Sum.inr 4 ∧ v = sinkNode) := by
  rcases h with hbase | ⟨k, a, b, rfl, rfl, hcon⟩
  · rcases baseDigraph_fig1_cases hbase with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))))
  · fin_cases k
    · simp only [Fin.zero_eta, fig2aSchedule_def, Fin.isValue, ↓reduceIte,
        not_isConsecutiveIn_singleton] at hcon
    · simp only [Fin.mk_one, fig2aSchedule_def, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        isConsecutiveIn_cons_cons, not_isConsecutiveIn_singleton, or_false] at hcon
      rcases hcon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))

private lemma digraph_fig2b_cases {u v : Bool ⊕ Fin 5}
    (h : (fig2bSchedule.digraph fig1Instance).Adj u v) :
    (u = sourceNode ∧ v = Sum.inr 0) ∨ (u = sourceNode ∧ v = Sum.inr 3) ∨
    (u = Sum.inr 0 ∧ v = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ v = Sum.inr 2) ∨
    (u = Sum.inr 1 ∧ v = Sum.inr 3) ∨ (u = Sum.inr 3 ∧ v = Sum.inr 4) ∨
    (u = Sum.inr 4 ∧ v = Sum.inr 2) ∨ (u = Sum.inr 2 ∧ v = sinkNode) ∨
    (u = Sum.inr 4 ∧ v = sinkNode) := by
  rcases h with hbase | ⟨k, a, b, rfl, rfl, hcon⟩
  · rcases baseDigraph_fig1_cases hbase with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))))
  · fin_cases k
    · simp only [Fin.zero_eta, fig2bSchedule_def, Fin.isValue, ↓reduceIte,
        not_isConsecutiveIn_nil] at hcon
    · simp only [Fin.mk_one, fig2bSchedule_def, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        isConsecutiveIn_cons_cons, not_isConsecutiveIn_singleton, or_false] at hcon
      rcases hcon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))

/-- `fig2aSchedule` is feasible for `fig1Instance`. -/
theorem isFeasible_fig2aSchedule : fig2aSchedule.IsFeasible fig1Instance := by
  refine ⟨fun _ ↦ Set.mem_univ _, ⟨fun k ↦ by fin_cases k <;> decide,
    fun i k ↦ by fin_cases i <;> fin_cases k <;> decide⟩,
    isAcyclic_of_rank figRank fun u v h ↦ ?_⟩
  rcases digraph_fig2a_cases h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- `fig2bSchedule` is feasible for `fig1Instance`. -/
theorem isFeasible_fig2bSchedule : fig2bSchedule.IsFeasible fig1Instance := by
  refine ⟨fun _ ↦ Set.mem_univ _, ⟨fun k ↦ by fin_cases k <;> decide,
    fun i k ↦ by fin_cases i <;> fin_cases k <;> decide⟩,
    isAcyclic_of_rank figRank fun u v h ↦ ?_⟩
  rcases digraph_fig2b_cases h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private def w2aVal : Bool ⊕ Fin 5 → ℤ
  | Sum.inl _ => 0
  | Sum.inr 0 => 100
  | Sum.inr 1 => 100
  | Sum.inr 2 => 25
  | Sum.inr 3 => 500
  | Sum.inr 4 => 33

private lemma vertexWeight_fig2a (v : Bool ⊕ Fin 5) :
    fig2aSchedule.vertexWeight fig1Instance v = w2aVal v := by
  cases v with
  | inl _ => rfl
  | inr i =>
    rw [Schedule.vertexWeight_inr, Schedule.opWeight_def, learningTime_def]
    fin_cases i
    · simp only [Fin.zero_eta]
      have hq : queuePos (fig2aSchedule.queues (fig2aSchedule.assign 0)) 0 = 1 := by decide
      rw [hq, fig1Instance_def]; dsimp only [w2aVal]
      rw [Real.rpow_one, Int.floor_eq_iff]; norm_num
    · simp only [Fin.mk_one]
      have hq : queuePos (fig2aSchedule.queues (fig2aSchedule.assign 1)) 1 = 1 := by decide
      rw [hq, fig1Instance_def]; dsimp only [w2aVal]
      rw [Real.rpow_one, Int.floor_eq_iff]; norm_num
    · simp only [Fin.reduceFinMk]
      have hq : queuePos (fig2aSchedule.queues (fig2aSchedule.assign 2)) 2 = 4 := by decide
      rw [hq, fig1Instance_def]; dsimp only [w2aVal]
      rw [Real.rpow_one, Int.floor_eq_iff]; norm_num
    · simp only [Fin.reduceFinMk]
      have hq : queuePos (fig2aSchedule.queues (fig2aSchedule.assign 3)) 3 = 2 := by decide
      rw [hq, fig1Instance_def]; dsimp only [w2aVal]
      rw [Real.rpow_one, Int.floor_eq_iff]; norm_num
    · simp only [Fin.reduceFinMk]
      have hq : queuePos (fig2aSchedule.queues (fig2aSchedule.assign 4)) 4 = 3 := by decide
      rw [hq, fig1Instance_def]; dsimp only [w2aVal]
      rw [Real.rpow_one, Int.floor_eq_iff]; norm_num

private def d2a : Bool ⊕ Fin 5 → ℤ
  | Sum.inl false => 0
  | Sum.inl true => 658
  | Sum.inr 0 => 100
  | Sum.inr 1 => 200
  | Sum.inr 3 => 600
  | Sum.inr 4 => 633
  | Sum.inr 2 => 658

private lemma fig2a_upper_and_slack :
    (∀ {z : Bool ⊕ Fin 5} (p : ArrowWalk (fig2aSchedule.digraph fig1Instance).AdjHom sourceNode z),
      (fig2aSchedule.digraph fig1Instance).walkVertexWeight
        (fig2aSchedule.vertexWeight fig1Instance) p ≤ d2a z) ∧
    (∀ {z : Bool ⊕ Fin 5} (p : ArrowWalk (fig2aSchedule.digraph fig1Instance).AdjHom sourceNode z),
      Sum.inr (1 : Fin 5) ≠ z → Sum.inr (1 : Fin 5) ∈ p.vertices →
        (fig2aSchedule.digraph fig1Instance).walkVertexWeight
          (fig2aSchedule.vertexWeight fig1Instance) p + 433 ≤ d2a z) := by
  refine walkVertexWeight_le_and_slack (by decide) (by simp [sourceNode_def, d2a]) fun u y h ↦ ?_
  rw [vertexWeight_fig2a]
  rcases digraph_fig2a_cases h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [sourceNode_def, sinkNode_def, d2a, w2aVal]

private lemma isSource_zero_fig1Instance : fig1Instance.prec.IsSource 0 := by
  rw [isSource_iff, fig1Instance_def]
  intro i h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)

private lemma isSink_two_fig1Instance : fig1Instance.prec.IsSink 2 := by
  rw [isSink_iff, fig1Instance_def]
  intro j h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- The initial schedule `fig2aSchedule` on `fig1Instance` has makespan `658`. -/
theorem makespan_fig2aSchedule :
    fig2aSchedule.makespan fig1Instance isWellFormed_fig1Instance.prec_isAcyclic
      isFeasible_fig2aSchedule.digraph_isAcyclic = 658 := by
  refine le_antisymm ?_ ?_
  · rw [Schedule.makespan_le_iff]
    intro p
    simpa [sinkNode_def, d2a] using fig2a_upper_and_slack.1 p
  · have hs0 : (fig2aSchedule.digraph fig1Instance).Adj sourceNode (Sum.inr 0) :=
      (Schedule.digraph_adj _ _ _ _).mpr
        (.inl ((baseDigraph_adj_sourceNode_inr _ _).mpr isSource_zero_fig1Instance))
    have h03 : (fig2aSchedule.digraph fig1Instance).Adj (Sum.inr 0) (Sum.inr 3) :=
      Or.inr ⟨1, 0, 3, rfl, rfl, ⟨[], [4, 2], rfl⟩⟩
    have h34 : (fig2aSchedule.digraph fig1Instance).Adj (Sum.inr 3) (Sum.inr 4) :=
      Or.inl (.inl ⟨3, 4, rfl, rfl, .inr (.inr ⟨rfl, rfl⟩)⟩)
    have h42 : (fig2aSchedule.digraph fig1Instance).Adj (Sum.inr 4) (Sum.inr 2) :=
      Or.inr ⟨1, 4, 2, rfl, rfl, ⟨[0, 3], [], rfl⟩⟩
    have h2t : (fig2aSchedule.digraph fig1Instance).Adj (Sum.inr 2) sinkNode :=
      (Schedule.digraph_adj _ _ _ _).mpr
        (.inl ((baseDigraph_adj_inr_sinkNode _ _).mpr isSink_two_fig1Instance))
    let p : ArrowWalk (fig2aSchedule.digraph fig1Instance).AdjHom sourceNode sinkNode :=
      (((((ArrowWalk.nil (Q := (fig2aSchedule.digraph fig1Instance).AdjHom) sourceNode).cons
        ⟨hs0⟩).cons ⟨h03⟩).cons ⟨h34⟩).cons ⟨h42⟩).cons ⟨h2t⟩
    have hp : (fig2aSchedule.digraph fig1Instance).walkVertexWeight
        (fig2aSchedule.vertexWeight fig1Instance) p = 658 := by
      simp only [p, Digraph.walkVertexWeight_cons, Digraph.walkVertexWeight_nil,
        vertexWeight_fig2a]
      rfl
    exact hp ▸ fig2aSchedule.walkVertexWeight_le_makespan isWellFormed_fig1Instance.prec_isAcyclic
      isFeasible_fig2aSchedule.digraph_isAcyclic p

/-- Operation `1` does not belong to any critical path of `fig2aSchedule` on `fig1Instance`. -/
theorem not_mem_criticalPath_fig2aSchedule :
    ∀ P : ArrowWalk (fig2aSchedule.digraph fig1Instance).AdjHom sourceNode sinkNode,
      fig2aSchedule.IsCriticalPath fig1Instance P → Sum.inr (1 : Fin 5) ∉ P.vertices := by
  intro P hP hmem
  have hwt := (fig2aSchedule.isCriticalPath_iff_walkVertexWeight_eq_makespan
    isWellFormed_fig1Instance.prec_isAcyclic isFeasible_fig2aSchedule.digraph_isAcyclic P).mp hP
  rw [makespan_fig2aSchedule] at hwt
  have hslack := fig2a_upper_and_slack.2 P (inr_ne_sinkNode 1) hmem
  rw [hwt] at hslack
  simp only [sinkNode_def, d2a] at hslack
  omega

private def w2bVal : Bool ⊕ Fin 5 → ℤ
  | Sum.inl _ => 0
  | Sum.inr 0 => 100
  | Sum.inr 1 => 50
  | Sum.inr 2 => 20
  | Sum.inr 3 => 333
  | Sum.inr 4 => 25

private lemma vertexWeight_fig2b (v : Bool ⊕ Fin 5) :
    fig2bSchedule.vertexWeight fig1Instance v = w2bVal v := by
  cases v with
  | inl _ => rfl
  | inr i =>
    rw [Schedule.vertexWeight_inr, Schedule.opWeight_def, learningTime_def]
    fin_cases i
    · simp only [Fin.zero_eta]
      have hq : queuePos (fig2bSchedule.queues (fig2bSchedule.assign 0)) 0 = 1 := by decide
      rw [hq, fig1Instance_def]; dsimp only [w2bVal]
      rw [Real.rpow_one, Int.floor_eq_iff]; norm_num
    · simp only [Fin.mk_one]
      have hq : queuePos (fig2bSchedule.queues (fig2bSchedule.assign 1)) 1 = 2 := by decide
      rw [hq, fig1Instance_def]; dsimp only [w2bVal]
      rw [Real.rpow_one, Int.floor_eq_iff]; norm_num
    · simp only [Fin.reduceFinMk]
      have hq : queuePos (fig2bSchedule.queues (fig2bSchedule.assign 2)) 2 = 5 := by decide
      rw [hq, fig1Instance_def]; dsimp only [w2bVal]
      rw [Real.rpow_one, Int.floor_eq_iff]; norm_num
    · simp only [Fin.reduceFinMk]
      have hq : queuePos (fig2bSchedule.queues (fig2bSchedule.assign 3)) 3 = 3 := by decide
      rw [hq, fig1Instance_def]; dsimp only [w2bVal]
      rw [Real.rpow_one, Int.floor_eq_iff]; norm_num
    · simp only [Fin.reduceFinMk]
      have hq : queuePos (fig2bSchedule.queues (fig2bSchedule.assign 4)) 4 = 4 := by decide
      rw [hq, fig1Instance_def]; dsimp only [w2bVal]
      rw [Real.rpow_one, Int.floor_eq_iff]; norm_num

private def d2b : Bool ⊕ Fin 5 → ℤ
  | Sum.inl false => 0
  | Sum.inl true => 528
  | Sum.inr 0 => 100
  | Sum.inr 1 => 150
  | Sum.inr 3 => 483
  | Sum.inr 4 => 508
  | Sum.inr 2 => 528

/-- The relocated schedule `fig2bSchedule` on `fig1Instance` has makespan `528`. -/
theorem makespan_fig2bSchedule :
    fig2bSchedule.makespan fig1Instance isWellFormed_fig1Instance.prec_isAcyclic
      isFeasible_fig2bSchedule.digraph_isAcyclic = 528 := by
  refine le_antisymm ?_ ?_
  · rw [Schedule.makespan_le_iff]
    intro p
    have hub := (walkVertexWeight_le_and_slack (D := fig2bSchedule.digraph fig1Instance)
      (w := fig2bSchedule.vertexWeight fig1Instance) (d := d2b) (s := sourceNode)
      (x₀ := sourceNode) (Δ := 0) le_rfl (by simp [sourceNode_def, d2b]) fun u y h ↦ ?_).1 p
    · simpa [sinkNode_def, d2b] using hub
    · rw [vertexWeight_fig2b]
      rcases digraph_fig2b_cases h with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [sourceNode_def, sinkNode_def, d2b, w2bVal]
  · have hs0 : (fig2bSchedule.digraph fig1Instance).Adj sourceNode (Sum.inr 0) :=
      (Schedule.digraph_adj _ _ _ _).mpr
        (.inl ((baseDigraph_adj_sourceNode_inr _ _).mpr isSource_zero_fig1Instance))
    have h01 : (fig2bSchedule.digraph fig1Instance).Adj (Sum.inr 0) (Sum.inr 1) :=
      Or.inl (.inl ⟨0, 1, rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
    have h13 : (fig2bSchedule.digraph fig1Instance).Adj (Sum.inr 1) (Sum.inr 3) :=
      Or.inr ⟨1, 1, 3, rfl, rfl, ⟨[0], [4, 2], rfl⟩⟩
    have h34 : (fig2bSchedule.digraph fig1Instance).Adj (Sum.inr 3) (Sum.inr 4) :=
      Or.inl (.inl ⟨3, 4, rfl, rfl, .inr (.inr ⟨rfl, rfl⟩)⟩)
    have h42 : (fig2bSchedule.digraph fig1Instance).Adj (Sum.inr 4) (Sum.inr 2) :=
      Or.inr ⟨1, 4, 2, rfl, rfl, ⟨[0, 1, 3], [], rfl⟩⟩
    have h2t : (fig2bSchedule.digraph fig1Instance).Adj (Sum.inr 2) sinkNode :=
      (Schedule.digraph_adj _ _ _ _).mpr
        (.inl ((baseDigraph_adj_inr_sinkNode _ _).mpr isSink_two_fig1Instance))
    let p : ArrowWalk (fig2bSchedule.digraph fig1Instance).AdjHom sourceNode sinkNode :=
      ((((((ArrowWalk.nil (Q := (fig2bSchedule.digraph fig1Instance).AdjHom) sourceNode).cons
        ⟨hs0⟩).cons ⟨h01⟩).cons ⟨h13⟩).cons ⟨h34⟩).cons ⟨h42⟩).cons ⟨h2t⟩
    have hp : (fig2bSchedule.digraph fig1Instance).walkVertexWeight
        (fig2bSchedule.vertexWeight fig1Instance) p = 528 := by
      simp only [p, Digraph.walkVertexWeight_cons, Digraph.walkVertexWeight_nil,
        vertexWeight_fig2b]
      rfl
    exact hp ▸ fig2bSchedule.walkVertexWeight_le_makespan isWellFormed_fig1Instance.prec_isAcyclic
      isFeasible_fig2bSchedule.digraph_isAcyclic p

/-- **Position-based learning counterexample to critical-path-only relocation**: on the well-formed
positive-learning instance `fig1Instance`, `fig2aSchedule` is feasible and operation `1` lies on
zero critical paths, yet relocating operation `1` to machine `1` at position `2` yields the
feasible schedule `fig2bSchedule` with strictly smaller makespan (`528 < 658`). -/
theorem counterexample_learning_noncritical_relocation :
    fig1Instance.IsWellFormed ∧
    fig2aSchedule.IsFeasible fig1Instance ∧
    fig2bSchedule = fig2aSchedule.insertSchedule 1 1 2 ∧
    fig2bSchedule.IsFeasible fig1Instance ∧
    (∀ P : ArrowWalk (fig2aSchedule.digraph fig1Instance).AdjHom sourceNode sinkNode,
      fig2aSchedule.IsCriticalPath fig1Instance P → Sum.inr (1 : Fin 5) ∉ P.vertices) ∧
    fig2bSchedule.makespan fig1Instance isWellFormed_fig1Instance.prec_isAcyclic
      isFeasible_fig2bSchedule.digraph_isAcyclic <
    fig2aSchedule.makespan fig1Instance isWellFormed_fig1Instance.prec_isAcyclic
      isFeasible_fig2aSchedule.digraph_isAcyclic := by
  refine ⟨isWellFormed_fig1Instance, isFeasible_fig2aSchedule, fig2bSchedule_eq_insertSchedule,
    isFeasible_fig2bSchedule, not_mem_criticalPath_fig2aSchedule, ?_⟩
  rw [makespan_fig2bSchedule, makespan_fig2aSchedule]
  decide

end Counterexample

end ZeroLearningAndCounterexample

end Papers.arxiv_2403_16787
