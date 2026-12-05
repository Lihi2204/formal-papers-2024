module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Ashlesha Hota, Sudeshna Kolay,
   Sipra Singh, "Knapsack with Vertex Cover, Set Cover, and Hitting Set", arXiv:2406.01057,
   https://arxiv.org/abs/2406.01057, DOI: https://doi.org/10.1016/j.tcs.2026.116321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.Knapsack
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2406_01057.Defs
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Classical NP-Completeness for Knapsack Vertex Cover Variants

Formalization of Section 3 of Dey, Hota, Kolay, and Singh, *Knapsack with
Vertex Cover, Set Cover, and Hitting Set* (`arXiv:2406.01057`), covering general graphs
(`VCKnapsack`, `VCKBudget`, `MaxMinimalVertexCover`, and `MinimalVCKnapsack`). Tree graphs
(`MinimalVCKnapsackTree`) and `MinVCKnapsack` are formalized in
`Papers.arxiv_2406_01057.NPCompletenessTreeMin`.

## Main definitions

* `MaxMinimalVertexCover`: the decision problem asking whether a graph admits an inclusion-minimal
  vertex cover of cardinality at least `k`.
* `isMinimalCoverBool`: polynomial-time check for inclusion-minimal vertex covers.
* `vertexCoverToVCKnapsack`, `vertexCoverToVCKBudget`, `satToMaxMinimalVC`,
  `satToMinimalVCKnapsack`: polynomial-time reductions.

## Main results

* `VCKnapsack_npComplete_unary`, `VCKnapsack_npComplete` (Theorem `\label{thm:vckp-gen-npc}`):
  `VCKnapsack` is strongly NP-complete (and hence NP-complete under binary encoding).
* `VCKBudget_npComplete_unary`, `VCKBudget_npComplete` (Theorem `\label{thm:vckb-gen-npc}`):
  `VCKBudget` is strongly NP-complete.
* `MaxMinimalVertexCover_npComplete`: `MaxMinimalVertexCover` is NP-complete (from `SAT` via a
  3-vertex triangle gadget per variable).
* `MinimalVCKnapsack_npComplete_unary`, `MinimalVCKnapsack_npComplete`
  (Theorem `\label{thm:minimalvckp-gen-npc}`): `MinimalVCKnapsack` is strongly NP-complete.
* `minimalVCKnapsack_unit_reduction_counterexample`: counterexample on `K_{1,3}` to the source's
  unit-weight reduction sketch (`main.tex:715–726`), repaired by `satToMinimalVCKnapsack`.
-/

public section

namespace Papers.arxiv_2406_01057

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 1: Unary-to-Binary Identity Transfer and NP Verifiers -/

/-- Converting `VCKnapsackInst` from unary numerical encoding to binary numerical encoding is
polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_id_encVCKnapsackUnary :
    ComputableInPolyTime (id : VCKnapsackInst → VCKnapsackInst)
      encVCKnapsackUnary encVCKnapsack := by
  have h : (id : VCKnapsackInst → VCKnapsackInst) = fun I ↦
      ⟨I.graph, I.weights.map id, I.values.map id, I.size, I.target⟩ := by
    funext I; simp
  rw [h]
  exact encVCKnapsack_mk_polyTime
    (encVCKnapsackUnary_graph_polyTime id')
    ((map unary_to_binary).comp (encVCKnapsackUnary_weights_polyTime id'))
    ((map unary_to_binary).comp (encVCKnapsackUnary_values_polyTime id'))
    (unary_to_binary.comp (encVCKnapsackUnary_size_polyTime id'))
    (unary_to_binary.comp (encVCKnapsackUnary_target_polyTime id'))

/-- Converting `VCKBudgetInst` from unary numerical encoding to binary numerical encoding is
polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_id_encVCKBudgetUnary :
    ComputableInPolyTime (id : VCKBudgetInst → VCKBudgetInst) encVCKBudgetUnary encVCKBudget := by
  have h : (id : VCKBudgetInst → VCKBudgetInst) = fun I ↦ ⟨id I.inst, I.budget⟩ := rfl
  rw [h]
  exact encVCKBudget_mk_polyTime
    (computableInPolyTime_id_encVCKnapsackUnary.comp (encVCKBudgetUnary_inst_polyTime id'))
    (unary_to_binary.comp (encVCKBudgetUnary_budget_polyTime id'))

/-- Identity polynomial-time reduction from unary to binary `VCKnapsackInst` encoding. -/
theorem polyTimeReducible_id_unary_binary (L : Set VCKnapsackInst) :
    PolyTimeReducible encVCKnapsackUnary encVCKnapsack L L :=
  ⟨id, computableInPolyTime_id_encVCKnapsackUnary, fun _ ↦ Iff.rfl⟩

/-- Identity polynomial-time reduction from unary to binary `VCKBudgetInst` encoding. -/
theorem polyTimeReducible_id_budget_unary_binary (L : Set VCKBudgetInst) :
    PolyTimeReducible encVCKBudgetUnary encVCKBudget L L :=
  ⟨id, computableInPolyTime_id_encVCKBudgetUnary, fun _ ↦ Iff.rfl⟩

/-- Executable weight sum of a vertex list under `I : VCKnapsackInst`. -/
@[expose] def sumWeightNat (I : VCKnapsackInst) (l : List ℕ) : ℕ :=
  (l.map I.weightNat).sum

/-- Executable value sum of a vertex list under `I : VCKnapsackInst`. -/
@[expose] def sumValueNat (I : VCKnapsackInst) (l : List ℕ) : ℕ :=
  (l.map I.valueNat).sum

private lemma sumWeightNat_eq_sum {I : VCKnapsackInst} {l : List ℕ} (hl : l.Nodup) :
    sumWeightNat I l = ∑ v ∈ l.toFinset, I.weightNat v :=
  (List.sum_toFinset _ hl).symm

private lemma sumValueNat_eq_sum {I : VCKnapsackInst} {l : List ℕ} (hl : l.Nodup) :
    sumValueNat I l = ∑ v ∈ l.toFinset, I.valueNat v :=
  (List.sum_toFinset _ hl).symm

@[fun_prop]
private theorem computableInPolyTime_sumWeightNat :
    ComputableInPolyTime (fun p : VCKnapsackInst × List ℕ ↦ sumWeightNat p.1 p.2)
      (encPair encVCKnapsack (encList encNat)) encNat := by
  have hwt : ComputableInPolyTime
      (fun q : (VCKnapsackInst × List ℕ) × ℕ ↦ q.1.1.weightNat q.2)
      (encPair (encPair encVCKnapsack (encList encNat)) encNat) encNat := by
    rw [show (fun q : (VCKnapsackInst × List ℕ) × ℕ ↦ q.1.1.weightNat q.2) =
        (fun q ↦ q.1.1.weights.getD (q.1.1.graph.vertices.idxOf q.2) 0) from
      funext fun q ↦ q.1.1.weightNat_eq_getD q.2]
    have hidx : ComputableInPolyTime
        (fun q : (VCKnapsackInst × List ℕ) × ℕ ↦ q.1.1.graph.vertices.idxOf q.2)
        (encPair (encPair encVCKnapsack (encList encNat)) encNat) encUnary :=
      idxOfWithInput
        (encGraph_vertices_polyTime (encVCKnapsack_graph_polyTime ((fst _ _).comp (fst _ _))))
        (snd _ _)
    exact listGetDWithInput
      (encVCKnapsack_weights_polyTime ((fst _ _).comp (fst _ _))) hidx 0
  exact binary_sum.comp (mapWithInput (snd _ _) hwt)

@[fun_prop]
private theorem computableInPolyTime_sumValueNat :
    ComputableInPolyTime (fun p : VCKnapsackInst × List ℕ ↦ sumValueNat p.1 p.2)
      (encPair encVCKnapsack (encList encNat)) encNat := by
  have hval : ComputableInPolyTime
      (fun q : (VCKnapsackInst × List ℕ) × ℕ ↦ q.1.1.valueNat q.2)
      (encPair (encPair encVCKnapsack (encList encNat)) encNat) encNat := by
    rw [show (fun q : (VCKnapsackInst × List ℕ) × ℕ ↦ q.1.1.valueNat q.2) =
        (fun q ↦ q.1.1.values.getD (q.1.1.graph.vertices.idxOf q.2) 0) from
      funext fun q ↦ q.1.1.valueNat_eq_getD q.2]
    have hidx : ComputableInPolyTime
        (fun q : (VCKnapsackInst × List ℕ) × ℕ ↦ q.1.1.graph.vertices.idxOf q.2)
        (encPair (encPair encVCKnapsack (encList encNat)) encNat) encUnary :=
      idxOfWithInput
        (encGraph_vertices_polyTime (encVCKnapsack_graph_polyTime ((fst _ _).comp (fst _ _))))
        (snd _ _)
    exact listGetDWithInput
      (encVCKnapsack_values_polyTime ((fst _ _).comp (fst _ _))) hidx 0
  exact binary_sum.comp (mapWithInput (snd _ _) hval)

/-- Executable check that `C` is an inclusion-minimal vertex cover of `G` (every edge between
declared vertices is covered, and every `u ∈ C` has a declared neighbor outside `C`). -/
@[expose] def isMinimalCoverBool (G : Cslib.Complexity.Graph) (C : List ℕ) : Bool :=
  VertexCover.isCover G C &&
    C.all fun u ↦ G.vertices.any fun v ↦ G.adjBool u v && !decide (v ∈ C)

/-- `isMinimalCoverBool` characterizes coverability plus private neighbors. -/
theorem isMinimalCoverBool_eq_true_iff {G : Cslib.Complexity.Graph} {C : List ℕ} :
    isMinimalCoverBool G C = true ↔
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ C ∨ v ∈ C) ∧
        ∀ u ∈ C, ∃ v ∈ G.vertices, G.toSimpleGraph.Adj u v ∧ v ∉ C := by
  simp [isMinimalCoverBool, VertexCover.isCover_eq_true_iff]

/-- Testing whether `C` is a minimal vertex cover of `G` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isMinimalCoverBool :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ ↦ isMinimalCoverBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isMinimalCoverBool
  fun_prop

/-- `VCKnapsack` belongs to `NP` under binary encoding. -/
theorem VCKnapsack_mem_NP : VCKnapsack ∈ NP encVCKnapsack := by
  let check : VCKnapsackInst × List ℕ → Bool := fun p ↦
    VertexCover.isCover p.1.graph p.2 &&
      decide (sumWeightNat p.1 p.2 ≤ p.1.size) &&
      decide (p.1.target ≤ sumValueNat p.1 p.2)
  have hcheck : ComputableInPolyTime check (encWithEntries encVCKnapsack encNat) encBool :=
    bool_and' (bool_and'
      (VertexCover.computableInPolyTime_isCover.comp
        ((encVCKnapsack_graph_polyTime (fst _ _)).prod (snd _ _)))
      (binary_le' computableInPolyTime_sumWeightNat (encVCKnapsack_size_polyTime (fst _ _))))
      (binary_le' (encVCKnapsack_target_polyTime (fst _ _)) computableInPolyTime_sumValueNat)
  have hP : ∀ (I : VCKnapsackInst) (l : List ℕ), l.Nodup → (∀ v ∈ l, v ∈ I.graph.vertices) →
      (check (I, l) = true ↔
        (∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
          I.graph.toSimpleGraph.Adj u v → u ∈ l.toFinset ∨ v ∈ l.toFinset) ∧
        ∑ v ∈ l.toFinset, I.weightNat v ≤ I.size ∧
        I.target ≤ ∑ v ∈ l.toFinset, I.valueNat v) := by
    intro I l hl _
    simp [check, VertexCover.isCover_eq_true_iff, sumWeightNat_eq_sum hl, sumValueNat_eq_sum hl,
      and_assoc]
  have hmem := mem_NP_of_subsetWitness (encγ := encNat)
    (P := fun (I : VCKnapsackInst) (S : Finset ℕ) ↦
      (∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
        I.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
      ∑ v ∈ S, I.weightNat v ≤ I.size ∧ I.target ≤ ∑ v ∈ S, I.valueNat v)
    (vs := fun I : VCKnapsackInst ↦ I.graph.vertices)
    (encGraph_vertices_polyTime (encVCKnapsack_graph_polyTime id')) hcheck hP
  have hEq : VCKnapsack = {I : VCKnapsackInst | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ I.graph.vertices) ∧
      (∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
        I.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
      ∑ v ∈ S, I.weightNat v ≤ I.size ∧ I.target ≤ ∑ v ∈ S, I.valueNat v} :=
    Set.ext fun _ ↦ mem_VCKnapsack_iff
  rwa [hEq]

/-- `VCKnapsack` belongs to `NP` under unary numerical encoding. -/
theorem VCKnapsack_mem_NP_unary : VCKnapsack ∈ NP encVCKnapsackUnary :=
  (polyTimeReducible_id_unary_binary VCKnapsack).mem_NP VCKnapsack_mem_NP

/-- `VCKBudget` belongs to `NP` under binary encoding. -/
theorem VCKBudget_mem_NP : VCKBudget ∈ NP encVCKBudget := by
  let check : VCKBudgetInst × List ℕ → Bool := fun p ↦
    VertexCover.isCover p.1.inst.graph p.2 &&
      decide (p.2.length ≤ p.1.budget) &&
      decide (sumWeightNat p.1.inst p.2 ≤ p.1.inst.size) &&
      decide (p.1.inst.target ≤ sumValueNat p.1.inst p.2)
  have hcheck : ComputableInPolyTime check (encWithEntries encVCKBudget encNat) encBool := by
    unfold check
    have hlen : ComputableInPolyTime (fun p : VCKBudgetInst × List ℕ ↦ p.2.length)
        (encPair encVCKBudget (encList encNat)) encNat :=
      unary_to_binary.comp ((length_list encNat).comp (snd _ _))
    exact bool_and' (bool_and' (bool_and'
      (VertexCover.computableInPolyTime_isCover.comp
        ((encVCKnapsack_graph_polyTime (encVCKBudget_inst_polyTime (fst _ _))).prod (snd _ _)))
      (binary_le' hlen (encVCKBudget_budget_polyTime (fst _ _))))
      (binary_le' (computableInPolyTime_sumWeightNat.comp
        ((encVCKBudget_inst_polyTime (fst _ _)).prod (snd _ _)))
        (encVCKnapsack_size_polyTime (encVCKBudget_inst_polyTime (fst _ _)))))
      (binary_le' (encVCKnapsack_target_polyTime (encVCKBudget_inst_polyTime (fst _ _)))
        (computableInPolyTime_sumValueNat.comp
          ((encVCKBudget_inst_polyTime (fst _ _)).prod (snd _ _))))
  have hP : ∀ (I : VCKBudgetInst) (l : List ℕ), l.Nodup →
      (∀ v ∈ l, v ∈ I.inst.graph.vertices) →
      (check (I, l) = true ↔
        (∀ u ∈ I.inst.graph.vertices, ∀ v ∈ I.inst.graph.vertices,
          I.inst.graph.toSimpleGraph.Adj u v → u ∈ l.toFinset ∨ v ∈ l.toFinset) ∧
        l.toFinset.card ≤ I.budget ∧
        ∑ v ∈ l.toFinset, I.inst.weightNat v ≤ I.inst.size ∧
        I.inst.target ≤ ∑ v ∈ l.toFinset, I.inst.valueNat v) := by
    intro I l hl _
    simp [check, VertexCover.isCover_eq_true_iff, List.toFinset_card_of_nodup hl,
      sumWeightNat_eq_sum hl, sumValueNat_eq_sum hl, and_assoc]
  have hmem := mem_NP_of_subsetWitness (encγ := encNat)
    (P := fun (I : VCKBudgetInst) (S : Finset ℕ) ↦
      (∀ u ∈ I.inst.graph.vertices, ∀ v ∈ I.inst.graph.vertices,
        I.inst.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
      S.card ≤ I.budget ∧ ∑ v ∈ S, I.inst.weightNat v ≤ I.inst.size ∧
      I.inst.target ≤ ∑ v ∈ S, I.inst.valueNat v)
    (vs := fun I : VCKBudgetInst ↦ I.inst.graph.vertices)
    (encGraph_vertices_polyTime (encVCKnapsack_graph_polyTime (encVCKBudget_inst_polyTime id')))
    hcheck hP
  have hEq : VCKBudget = {I : VCKBudgetInst | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ I.inst.graph.vertices) ∧
      (∀ u ∈ I.inst.graph.vertices, ∀ v ∈ I.inst.graph.vertices,
        I.inst.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
      S.card ≤ I.budget ∧ ∑ v ∈ S, I.inst.weightNat v ≤ I.inst.size ∧
      I.inst.target ≤ ∑ v ∈ S, I.inst.valueNat v} :=
    Set.ext fun _ ↦ mem_VCKBudget_iff
  rwa [hEq]

/-- `VCKBudget` belongs to `NP` under unary numerical encoding. -/
theorem VCKBudget_mem_NP_unary : VCKBudget ∈ NP encVCKBudgetUnary :=
  (polyTimeReducible_id_budget_unary_binary VCKBudget).mem_NP VCKBudget_mem_NP

/-- `MinimalVCKnapsack` belongs to `NP` under binary encoding. -/
theorem MinimalVCKnapsack_mem_NP : MinimalVCKnapsack ∈ NP encVCKnapsack := by
  let check : VCKnapsackInst × List ℕ → Bool := fun p ↦
    isMinimalCoverBool p.1.graph p.2 &&
      decide (sumWeightNat p.1 p.2 ≤ p.1.size) &&
      decide (p.1.target ≤ sumValueNat p.1 p.2)
  have hcheck : ComputableInPolyTime check (encWithEntries encVCKnapsack encNat) encBool :=
    bool_and' (bool_and'
      (computableInPolyTime_isMinimalCoverBool.comp
        ((encVCKnapsack_graph_polyTime (fst _ _)).prod (snd _ _)))
      (binary_le' computableInPolyTime_sumWeightNat (encVCKnapsack_size_polyTime (fst _ _))))
      (binary_le' (encVCKnapsack_target_polyTime (fst _ _)) computableInPolyTime_sumValueNat)
  have hP : ∀ (I : VCKnapsackInst) (l : List ℕ), l.Nodup → (∀ v ∈ l, v ∈ I.graph.vertices) →
      (check (I, l) = true ↔
        (∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
          I.graph.toSimpleGraph.Adj u v → u ∈ l.toFinset ∨ v ∈ l.toFinset) ∧
        (∀ u ∈ l.toFinset, ∃ v ∈ I.graph.vertices,
          I.graph.toSimpleGraph.Adj u v ∧ v ∉ l.toFinset) ∧
        ∑ v ∈ l.toFinset, I.weightNat v ≤ I.size ∧
        I.target ≤ ∑ v ∈ l.toFinset, I.valueNat v) := by
    intro I l hl _
    simp [check, isMinimalCoverBool_eq_true_iff, sumWeightNat_eq_sum hl, sumValueNat_eq_sum hl,
      and_assoc]
  have hmem := mem_NP_of_subsetWitness (encγ := encNat)
    (P := fun (I : VCKnapsackInst) (S : Finset ℕ) ↦
      (∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
        I.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
      (∀ u ∈ S, ∃ v ∈ I.graph.vertices, I.graph.toSimpleGraph.Adj u v ∧ v ∉ S) ∧
      ∑ v ∈ S, I.weightNat v ≤ I.size ∧ I.target ≤ ∑ v ∈ S, I.valueNat v)
    (vs := fun I : VCKnapsackInst ↦ I.graph.vertices)
    (encGraph_vertices_polyTime (encVCKnapsack_graph_polyTime id')) hcheck hP
  have hEq : MinimalVCKnapsack =
      {I : VCKnapsackInst | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ I.graph.vertices) ∧
        (∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
          I.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        (∀ u ∈ S, ∃ v ∈ I.graph.vertices, I.graph.toSimpleGraph.Adj u v ∧ v ∉ S) ∧
        ∑ v ∈ S, I.weightNat v ≤ I.size ∧ I.target ≤ ∑ v ∈ S, I.valueNat v} :=
    Set.ext fun _ ↦ mem_MinimalVCKnapsack_iff
  rwa [hEq]

/-- `MinimalVCKnapsack` belongs to `NP` under unary numerical encoding. -/
theorem MinimalVCKnapsack_mem_NP_unary : MinimalVCKnapsack ∈ NP encVCKnapsackUnary :=
  (polyTimeReducible_id_unary_binary MinimalVCKnapsack).mem_NP MinimalVCKnapsack_mem_NP

/-! ### Section 3: Strong NP-Completeness of `VCKnapsack` and `VCKBudget` -/

/-- Canonical unsatisfiable `VCKnapsackInst` used as a fallback for out-of-range parameters. -/
@[expose] def trivialNoVCKnapsack : VCKnapsackInst := ⟨⟨[], []⟩, [], [], 0, 1⟩

/-- `trivialNoVCKnapsack` is not in `VCKnapsack`. -/
theorem trivialNoVCKnapsack_not_mem : trivialNoVCKnapsack ∉ VCKnapsack := by
  rw [mem_VCKnapsack_iff]
  rintro ⟨S, hSV, _, _, hSv⟩
  have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    simpa [trivialNoVCKnapsack] using hSV v hv
  subst hS0; simp [trivialNoVCKnapsack] at hSv

/-- Reduction from `VertexCover` to `VCKnapsack`, capping `k` by
`G.distinctVertices.length` so all numerical parameters are polynomial in unary. -/
@[expose] def vertexCoverToVCKnapsack (x : VertexCoverInstance) : VCKnapsackInst :=
  let n := x.graph.distinctVertices.length
  let m := min n x.k
  if decide (m = x.k) then
    ⟨x.graph, List.replicate x.graph.vertices.length 1,
      List.replicate x.graph.vertices.length 1, m, m⟩
  else trivialNoVCKnapsack

/-- Correctness of `vertexCoverToVCKnapsack`. -/
theorem vertexCoverToVCKnapsack_mem_iff (x : VertexCoverInstance) :
    vertexCoverToVCKnapsack x ∈ VCKnapsack ↔ x ∈ VertexCover := by
  unfold vertexCoverToVCKnapsack
  dsimp only
  split_ifs with hmk
  · have hkn : x.k ≤ x.graph.vertices.toFinset.card := by
      have hm : x.k = min x.graph.distinctVertices.length x.k :=
        (of_decide_eq_true hmk).symm
      rw [← x.graph.length_distinctVertices]; omega
    have hmeq : min x.graph.distinctVertices.length x.k = x.k := of_decide_eq_true hmk
    rw [mem_VCKnapsack_iff, mem_VertexCover_iff]
    refine exists_congr fun S ↦ and_congr_right fun hSV ↦ and_congr_right fun _ ↦ ?_
    have hsum : ∀ v ∈ S,
        (List.replicate x.graph.vertices.length 1).getD (x.graph.vertices.idxOf v) 0 = 1 :=
      fun v hv ↦ by
        have hlt : x.graph.vertices.idxOf v < x.graph.vertices.length :=
          List.idxOf_lt_length_iff.mpr (hSV v hv)
        simp [hlt]
    simp only [VCKnapsackInst.weightNat_eq_getD, VCKnapsackInst.valueNat_eq_getD,
      Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, mul_one, hmeq]
    omega
  · have hlt : x.graph.vertices.toFinset.card < x.k := by
      have hne : min x.graph.distinctVertices.length x.k ≠ x.k := fun h ↦ hmk (decide_eq_true h)
      rw [← x.graph.length_distinctVertices]; omega
    refine ⟨fun h ↦ (trivialNoVCKnapsack_not_mem h).elim, fun h ↦ ?_⟩
    have := (mem_VertexCover_iff_exists_card_le.mp h).1; omega

/-- `vertexCoverToVCKnapsack` is polynomial-time into the unary numerical encoding. -/
@[fun_prop]
theorem computableInPolyTime_vertexCoverToVCKnapsack :
    ComputableInPolyTime vertexCoverToVCKnapsack encVertexCoverInstance encVCKnapsackUnary := by
  have hn : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := by fun_prop
  have hm : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ min x.graph.distinctVertices.length x.k)
      encVertexCoverInstance encUnary :=
    binary_min_unary' hn (encVertexCoverInstance_k_polyTime id')
  have hcond : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ decide (min x.graph.distinctVertices.length x.k = x.k))
      encVertexCoverInstance encBool :=
    decide_eq' (unary_to_binary.comp hm) (encVertexCoverInstance_k_polyTime id')
  have hones : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ List.replicate x.graph.vertices.length 1)
      encVertexCoverInstance (encList encUnary) :=
    replicate (by fun_prop) (const 1)
  have hbody : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (⟨x.graph, List.replicate x.graph.vertices.length 1,
          List.replicate x.graph.vertices.length 1,
          min x.graph.distinctVertices.length x.k,
          min x.graph.distinctVertices.length x.k⟩ : VCKnapsackInst))
      encVertexCoverInstance encVCKnapsackUnary :=
    encVCKnapsackUnary_mk_polyTime (by fun_prop) hones hones hm hm
  unfold vertexCoverToVCKnapsack
  exact hcond.ite' hbody (const trivialNoVCKnapsack)

/-- **Theorem**: `VCKnapsack` is strongly NP-complete. -/
theorem VCKnapsack_npComplete_unary : NPComplete encVCKnapsackUnary VCKnapsack :=
  ⟨VCKnapsack_mem_NP_unary,
    VertexCover_npHard.trans
      ⟨vertexCoverToVCKnapsack, computableInPolyTime_vertexCoverToVCKnapsack,
        fun x ↦ (vertexCoverToVCKnapsack_mem_iff x).symm⟩⟩

/-- Binary NP-completeness of `VCKnapsack`. -/
theorem VCKnapsack_npComplete : NPComplete encVCKnapsack VCKnapsack :=
  ⟨VCKnapsack_mem_NP,
    VCKnapsack_npComplete_unary.2.trans (polyTimeReducible_id_unary_binary VCKnapsack)⟩

/-- Reduction from `VertexCover` to `VCKBudget`. -/
@[expose] def vertexCoverToVCKBudget (x : VertexCoverInstance) : VCKBudgetInst :=
  ⟨vertexCoverToVCKnapsack x, min x.graph.distinctVertices.length x.k⟩

/-- Correctness of `vertexCoverToVCKBudget`. -/
theorem vertexCoverToVCKBudget_mem_iff (x : VertexCoverInstance) :
    vertexCoverToVCKBudget x ∈ VCKBudget ↔ x ∈ VertexCover := by
  constructor
  · intro h; exact (vertexCoverToVCKnapsack_mem_iff x).mp (vckbudget_mem_vcknapsack h)
  · intro hx
    have hkn : x.k ≤ x.graph.distinctVertices.length := by
      rw [x.graph.length_distinctVertices]; exact (mem_VertexCover_iff_exists_card_le.mp hx).1
    have hmeq : min x.graph.distinctVertices.length x.k = x.k := min_eq_right hkn
    obtain ⟨S, hSV, hScov, hScard⟩ := mem_VertexCover_iff.mp hx
    rw [mem_VCKBudget_iff]
    have hinst : (vertexCoverToVCKBudget x).inst =
        ⟨x.graph, List.replicate x.graph.vertices.length 1,
          List.replicate x.graph.vertices.length 1, x.k, x.k⟩ := by
      simp [vertexCoverToVCKBudget, vertexCoverToVCKnapsack, hmeq]
    rw [hinst]
    have hsum : ∀ v ∈ S,
        (List.replicate x.graph.vertices.length 1).getD (x.graph.vertices.idxOf v) 0 = 1 :=
      fun v hv ↦ by simp [List.idxOf_lt_length_iff.mpr (hSV v hv)]
    refine ⟨S, hSV, hScov, by simpa [vertexCoverToVCKBudget, hmeq] using hScard.le, ?_, ?_⟩
    · simp only [VCKnapsackInst.weightNat_eq_getD, Finset.sum_congr rfl hsum, Finset.sum_const,
        smul_eq_mul, mul_one, hScard, le_refl]
    · simp only [VCKnapsackInst.valueNat_eq_getD, Finset.sum_congr rfl hsum, Finset.sum_const,
        smul_eq_mul, mul_one, hScard, le_refl]

/-- **Theorem**: `VCKBudget` is strongly NP-complete. -/
theorem VCKBudget_npComplete_unary : NPComplete encVCKBudgetUnary VCKBudget := by
  have hm : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ min x.graph.distinctVertices.length x.k)
      encVertexCoverInstance encUnary :=
    binary_min_unary' (by fun_prop) (encVertexCoverInstance_k_polyTime id')
  have hred : ComputableInPolyTime vertexCoverToVCKBudget
      encVertexCoverInstance encVCKBudgetUnary :=
    encVCKBudgetUnary_mk_polyTime computableInPolyTime_vertexCoverToVCKnapsack hm
  exact ⟨VCKBudget_mem_NP_unary,
    VertexCover_npHard.trans
      ⟨vertexCoverToVCKBudget, hred, fun x ↦ (vertexCoverToVCKBudget_mem_iff x).symm⟩⟩

/-- Binary NP-completeness of `VCKBudget`. -/
theorem VCKBudget_npComplete : NPComplete encVCKBudget VCKBudget :=
  ⟨VCKBudget_mem_NP,
    VCKBudget_npComplete_unary.2.trans (polyTimeReducible_id_budget_unary_binary VCKBudget)⟩

/-! ### Section 4: `MaxMinimalVertexCover` and Strong NP-Completeness of `MinimalVCKnapsack` -/

/-- The **Maximum Minimal Vertex Cover** decision problem: given `(G, k)`, does `G` admit an
inclusion-minimal vertex cover of cardinality at least `k`? -/
@[expose] def MaxMinimalVertexCover : Set VertexCoverInstance :=
  {x | ∃ S : Finset {v // v ∈ x.graph.vertices},
    IsMinimalVertexCover x.graph.induced (S : Set {v // v ∈ x.graph.vertices}) ∧ x.k ≤ S.card}

/-- Subtype-free private-neighbor characterization of `MaxMinimalVertexCover`. -/
theorem mem_MaxMinimalVertexCover_iff {x : VertexCoverInstance} :
    x ∈ MaxMinimalVertexCover ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ x.graph.vertices) ∧
        (∀ u ∈ x.graph.vertices, ∀ v ∈ x.graph.vertices,
          x.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        (∀ u ∈ S, ∃ v ∈ x.graph.vertices, x.graph.toSimpleGraph.Adj u v ∧ v ∉ S) ∧
        x.k ≤ S.card := by
  constructor
  · rintro ⟨U, hUmin, hUcard⟩
    obtain ⟨hUcov, hUpriv⟩ := isMinimalVertexCover_iff_exists_adj_notMem.mp hUmin
    refine ⟨U.map (.subtype _),
      fun v hv ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv; exact u.2,
      fun u hu v hv huv ↦
        (@hUcov ⟨u, hu⟩ ⟨v, hv⟩ huv).imp (Finset.mem_map_of_mem _) (Finset.mem_map_of_mem _),
      fun u hu ↦ ?_, by simpa using hUcard⟩
    obtain ⟨u', hu'U, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨v', huv', hv'U⟩ := hUpriv u' hu'U
    exact ⟨v'.1, v'.2, huv', fun hv'm ↦ hv'U (by
      obtain ⟨w, hw, hweq⟩ := Finset.mem_map.mp hv'm; exact Subtype.ext hweq ▸ hw)⟩
  · rintro ⟨S, hSV, hScov, hSpriv, hScard⟩
    have hmap : (S.subtype (· ∈ x.graph.vertices)).map (.subtype _) = S :=
      (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hSV)
    refine ⟨S.subtype (· ∈ x.graph.vertices), ?_,
      by rw [← Finset.card_map (.subtype _), hmap]; exact hScard⟩
    rw [isMinimalVertexCover_iff_exists_adj_notMem]
    refine ⟨fun u v huv ↦ by simpa [Finset.mem_subtype] using hScov u.1 u.2 v.1 v.2 huv,
      fun u hu ↦ ?_⟩
    obtain ⟨v, hvV, huv, hvS⟩ := hSpriv u.1 (by simpa [Finset.mem_subtype] using hu)
    exact ⟨⟨v, hvV⟩, huv, by simpa [Finset.mem_subtype] using hvS⟩

/-- `MaxMinimalVertexCover` belongs to `NP`. -/
theorem MaxMinimalVertexCover_mem_NP : MaxMinimalVertexCover ∈ NP encVertexCoverInstance := by
  let check : VertexCoverInstance × List ℕ → Bool := fun p ↦
    isMinimalCoverBool p.1.graph p.2 && decide (p.1.k ≤ p.2.length)
  have hcheck :
      ComputableInPolyTime check (encWithEntries encVertexCoverInstance encNat) encBool := by
    unfold check
    have hlen : ComputableInPolyTime (fun p : VertexCoverInstance × List ℕ ↦ p.2.length)
        (encPair encVertexCoverInstance (encList encNat)) encNat :=
      unary_to_binary.comp ((length_list encNat).comp (snd _ _))
    exact bool_and'
      (computableInPolyTime_isMinimalCoverBool.comp
        ((encVertexCoverInstance_graph_polyTime (fst _ _)).prod (snd _ _)))
      (binary_le' (encVertexCoverInstance_k_polyTime (fst _ _)) hlen)
  have hP : ∀ (x : VertexCoverInstance) (l : List ℕ), l.Nodup →
      (∀ v ∈ l, v ∈ x.graph.vertices) →
      (check (x, l) = true ↔
        (∀ u ∈ x.graph.vertices, ∀ v ∈ x.graph.vertices,
          x.graph.toSimpleGraph.Adj u v → u ∈ l.toFinset ∨ v ∈ l.toFinset) ∧
        (∀ u ∈ l.toFinset, ∃ v ∈ x.graph.vertices,
          x.graph.toSimpleGraph.Adj u v ∧ v ∉ l.toFinset) ∧
        x.k ≤ l.toFinset.card) := by
    intro x l hl _
    simp [check, isMinimalCoverBool_eq_true_iff, List.toFinset_card_of_nodup hl, and_assoc]
  have hmem := mem_NP_of_subsetWitness (encγ := encNat)
    (P := fun (x : VertexCoverInstance) (S : Finset ℕ) ↦
      (∀ u ∈ x.graph.vertices, ∀ v ∈ x.graph.vertices,
        x.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
      (∀ u ∈ S, ∃ v ∈ x.graph.vertices, x.graph.toSimpleGraph.Adj u v ∧ v ∉ S) ∧
      x.k ≤ S.card)
    (vs := fun x : VertexCoverInstance ↦ x.graph.vertices)
    (encGraph_vertices_polyTime (encVertexCoverInstance_graph_polyTime id')) hcheck hP
  have hEq : MaxMinimalVertexCover =
      {x : VertexCoverInstance | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ x.graph.vertices) ∧
        (∀ u ∈ x.graph.vertices, ∀ v ∈ x.graph.vertices,
          x.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        (∀ u ∈ S, ∃ v ∈ x.graph.vertices, x.graph.toSimpleGraph.Adj u v ∧ v ∉ S) ∧
        x.k ≤ S.card} :=
    Set.ext fun _ ↦ mem_MaxMinimalVertexCover_iff
  rwa [hEq]

/-- Reduction from `SAT` to `MaxMinimalVertexCover`: for each distinct variable `i < v`, create a
triangle `{3*i, 3*i + 1, 3*i + 2}` (`pos`, `neg`, `aux`), and for each clause `j < c`, create a
vertex `3*v + j` adjacent to its literals. Every maximal independent set chooses one vertex from
each triangle (forced by `aux`), so size `≤ v` iff no clause vertex is chosen iff `φ ∈ SAT`. -/
@[expose] def satToMaxMinimalVC (φ : CNF ℕ) : VertexCoverInstance :=
  let V := φ.distinctVars
  let v := V.length
  let c := φ.length
  let triEdges := (List.range v).flatMap fun i ↦
    [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2), (3 * i, 3 * i + 2)]
  let clauseEdges := φ.zipIdx.flatMap fun p ↦
    p.1.map fun lit ↦
      (3 * v + p.2, if lit.2 then 3 * (V.idxOf lit.1) else 3 * (V.idxOf lit.1) + 1)
  ⟨⟨List.range (3 * v + c), triEdges ++ clauseEdges⟩, 2 * v + c⟩

private lemma satToMaxMinimalVC_adj_iff (φ : CNF ℕ) {u w : ℕ} :
    (satToMaxMinimalVC φ).graph.toSimpleGraph.Adj u w ↔
      u ≠ w ∧
        ((∃ i < φ.distinctVars.length,
            (u = 3 * i ∧ w = 3 * i + 1) ∨ (u = 3 * i + 1 ∧ w = 3 * i) ∨
            (u = 3 * i + 1 ∧ w = 3 * i + 2) ∨ (u = 3 * i + 2 ∧ w = 3 * i + 1) ∨
            (u = 3 * i ∧ w = 3 * i + 2) ∨ (u = 3 * i + 2 ∧ w = 3 * i)) ∨
          (∃ (j : ℕ) (hj : j < φ.length) (i : ℕ) (_ : i < φ.distinctVars.length),
            ((u = 3 * φ.distinctVars.length + j ∧
                (w = 3 * i ∧ (φ.distinctVars[i], true) ∈ φ[j] ∨
                 w = 3 * i + 1 ∧ (φ.distinctVars[i], false) ∈ φ[j])) ∨
              (w = 3 * φ.distinctVars.length + j ∧
                (u = 3 * i ∧ (φ.distinctVars[i], true) ∈ φ[j] ∨
                 u = 3 * i + 1 ∧ (φ.distinctVars[i], false) ∈ φ[j]))))) := by
  let V := φ.distinctVars
  have hmem_edge (a b : ℕ) : (a, b) ∈ (satToMaxMinimalVC φ).graph.edges ↔
      (∃ i < V.length, (a = 3 * i ∧ b = 3 * i + 1) ∨ (a = 3 * i + 1 ∧ b = 3 * i + 2) ∨
        (a = 3 * i ∧ b = 3 * i + 2)) ∨
      (∃ (j : ℕ) (hj : j < φ.length) (i : ℕ) (_ : i < V.length),
        a = 3 * V.length + j ∧
          ((b = 3 * i ∧ (V[i], true) ∈ φ[j]) ∨ (b = 3 * i + 1 ∧ (V[i], false) ∈ φ[j]))) := by
    simp only [satToMaxMinimalVC, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.mem_map, V]
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨⟨cl, j⟩, hzip, ⟨x, pol⟩, hlit, ha, hb⟩)
      · exact Or.inl ⟨i, hi, h⟩
      · obtain ⟨hj, hcl_eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hzip)
        dsimp only at hj hcl_eq hlit ha hb
        subst hcl_eq
        have hxV : x ∈ φ.distinctVars :=
          CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, pol, hlit⟩)
        have hi : φ.distinctVars.idxOf x < φ.distinctVars.length :=
          List.idxOf_lt_length_iff.mpr hxV
        have hget : φ.distinctVars[φ.distinctVars.idxOf x] = x := List.getElem_idxOf hi
        refine Or.inr ⟨j, hj, φ.distinctVars.idxOf x, hi, ha.symm, ?_⟩
        cases pol
        · exact Or.inr ⟨hb.symm, by simpa [hget] using hlit⟩
        · exact Or.inl ⟨hb.symm, by simpa [hget] using hlit⟩
    · rintro (⟨i, hi, h⟩ | ⟨j, hj, i, hi, rfl, h⟩)
      · exact Or.inl ⟨i, hi, h⟩
      · refine Or.inr ⟨(φ[j], j), List.mem_zipIdx_iff_getElem?.mpr (by simp [hj]), ?_⟩
        rcases h with ⟨rfl, hlit⟩ | ⟨rfl, hlit⟩
        · exact ⟨(φ.distinctVars[i], true), hlit, rfl,
            by simp [(CNF.nodup_distinctVars φ).idxOf_getElem]⟩
        · exact ⟨(φ.distinctVars[i], false), hlit, rfl,
            by simp [(CNF.nodup_distinctVars φ).idxOf_getElem]⟩
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj, hmem_edge, hmem_edge]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ((⟨i, hi, h⟩ | ⟨j, hj, i, hi, ha, hb⟩) | (⟨i, hi, h⟩ | ⟨j, hj, i, hi, ha, hb⟩))
    · exact Or.inl ⟨i, hi, by tauto⟩
    · exact Or.inr ⟨j, hj, i, hi, Or.inl ⟨ha, hb⟩⟩
    · exact Or.inl ⟨i, hi, by tauto⟩
    · exact Or.inr ⟨j, hj, i, hi, Or.inr ⟨ha, hb⟩⟩
  · rintro (⟨i, hi, h⟩ | ⟨j, hj, i, hi, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩)
    · rcases h with h | h | h | h | h | h
      · exact Or.inl (Or.inl ⟨i, hi, Or.inl h⟩)
      · exact Or.inr (Or.inl ⟨i, hi, Or.inl ⟨h.2, h.1⟩⟩)
      · exact Or.inl (Or.inl ⟨i, hi, Or.inr (Or.inl h)⟩)
      · exact Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inl ⟨h.2, h.1⟩)⟩)
      · exact Or.inl (Or.inl ⟨i, hi, Or.inr (Or.inr h)⟩)
      · exact Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr ⟨h.2, h.1⟩)⟩)
    · exact Or.inl (Or.inr ⟨j, hj, i, hi, ha, hb⟩)
    · exact Or.inr (Or.inr ⟨j, hj, i, hi, ha, hb⟩)

/-- Correctness of `satToMaxMinimalVC`: `satToMaxMinimalVC φ ∈ MaxMinimalVertexCover ↔ φ ∈ SAT`. -/
theorem satToMaxMinimalVC_mem_iff (φ : CNF ℕ) :
    satToMaxMinimalVC φ ∈ MaxMinimalVertexCover ↔ φ ∈ SAT := by
  let G := (satToMaxMinimalVC φ).graph
  let V := φ.distinctVars
  let v := V.length
  let c := φ.length
  have hv_eq : v = φ.distinctVars.length := rfl
  have hc_eq : c = φ.length := rfl
  have hk_eq : (satToMaxMinimalVC φ).k = 2 * v + c := rfl
  let U : Finset ℕ := Finset.range (3 * v + c)
  have hverts : ∀ u, u ∈ G.vertices ↔ u < 3 * v + c := fun u ↦ by
    simp [G, satToMaxMinimalVC, V, v, c]
  rw [mem_MaxMinimalVertexCover_iff, mem_SAT]
  constructor
  · rintro ⟨S, hSV, hScov, hSpriv, hScard⟩
    let I : Finset ℕ := U \ S
    have hI_card : I.card ≤ v := by
      have hSU : S ⊆ U := fun u hu ↦ Finset.mem_range.mpr ((hverts u).mp (hSV u hu))
      have hadd := Finset.card_sdiff_add_card_eq_card hSU
      have hUcard : U.card = 3 * v + c := Finset.card_range _
      change (U \ S).card ≤ v; omega
    have hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬G.toSimpleGraph.Adj x y := by
      intro x hx y hy hxy
      rcases hScov x ((hverts x).mpr (Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1))
          y ((hverts y).mpr (Finset.mem_range.mp (Finset.mem_sdiff.mp hy).1)) hxy with hxS | hyS
      · exact (Finset.mem_sdiff.mp hx).2 hxS
      · exact (Finset.mem_sdiff.mp hy).2 hyS
    have hI_max : ∀ u < 3 * v + c, u ∉ I → ∃ w ∈ I, G.toSimpleGraph.Adj u w := by
      intro u hu huI
      have huS : u ∈ S := by
        by_contra huS; exact huI (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu, huS⟩)
      obtain ⟨w, hwV, huw, hwS⟩ := hSpriv u huS
      exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ((hverts w).mp hwV), hwS⟩, huw⟩
    have htri : ∀ i < v, (I ∩ {3 * i, 3 * i + 1, 3 * i + 2}).Nonempty := by
      intro i hi
      by_cases h2 : 3 * i + 2 ∈ I
      · exact ⟨3 * i + 2, Finset.mem_inter.mpr ⟨h2, by simp⟩⟩
      · obtain ⟨w, hwI, hadj⟩ := hI_max (3 * i + 2) (by omega) h2
        rw [satToMaxMinimalVC_adj_iff] at hadj
        rcases hadj.2 with ⟨i', _, h⟩ | ⟨j, _, i', _, ⟨ha, _⟩ | ⟨ha, hb⟩⟩
        · have hi' : i' = i := by omega
          subst i'
          rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> try omega
          · exact ⟨3 * i + 1, Finset.mem_inter.mpr ⟨hwI, by simp⟩⟩
          · exact ⟨3 * i, Finset.mem_inter.mpr ⟨hwI, by simp⟩⟩
        · omega
        · rcases hb with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    let pick : Fin v → ℕ := fun i ↦ (htri i.1 i.2).choose
    have hpick_mem : ∀ i : Fin v, pick i ∈ I := fun i ↦
      (Finset.mem_inter.mp (htri i.1 i.2).choose_spec).1
    have hpick_tri : ∀ i : Fin v, pick i = 3 * i.1 ∨ pick i = 3 * i.1 + 1 ∨ pick i = 3 * i.1 + 2 :=
      fun i ↦ by simpa using (Finset.mem_inter.mp (htri i.1 i.2).choose_spec).2
    have hpick_inj : Function.Injective pick := fun a b hab ↦ by
      have ha := hpick_tri a; have hb := hpick_tri b; rw [hab] at ha; exact Fin.ext (by omega)
    have hI_eq : I = Finset.univ.image pick := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hpick_mem i
      · rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin]
        exact hI_card
    let σ : ℕ → Bool := fun x ↦ decide (3 * (V.idxOf x) ∈ I)
    refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun cl hcl ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
    have hcl_notI : 3 * v + j ∉ I := by
      rw [hI_eq, Finset.mem_image]; rintro ⟨i, _, hi⟩
      have := hpick_tri i; omega
    obtain ⟨w, hwI, hadj⟩ := hI_max (3 * v + j) (by omega) hcl_notI
    rw [satToMaxMinimalVC_adj_iff] at hadj
    rcases hadj.2 with ⟨i, hi, h⟩ | ⟨j', hj', i, hi, ⟨ha, hb⟩ | ⟨ha, _⟩⟩
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have hjj : j' = j := by omega
      subst j'
      have hidx : V.idxOf V[i] = i := (CNF.nodup_distinctVars φ).idxOf_getElem i hi
      rw [Clause.eval_eq_true_iff]
      rcases hb with ⟨rfl, hlit⟩ | ⟨rfl, hlit⟩
      · refine ⟨(V[i], true), hlit, ?_⟩
        dsimp only [σ]; rw [hidx]; exact decide_eq_true hwI
      · refine ⟨(V[i], false), hlit, ?_⟩
        dsimp only [σ]; rw [hidx, decide_eq_false_iff_not]
        intro h3i
        exact hI_ind (3 * i) h3i (3 * i + 1) hwI
          ((satToMaxMinimalVC_adj_iff φ).mpr ⟨by omega, Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩⟩)
    · omega
  · rintro ⟨σ, hσ⟩
    let I : Finset ℕ := (Finset.range v).image fun i ↦ if σ (V.getD i 0) then 3 * i else 3 * i + 1
    let S : Finset ℕ := U \ I
    have hIU : I ⊆ U := fun u hu ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.mem_range] at hi ⊢; split_ifs <;> omega
    have hI_card : I.card = v := by
      rw [Finset.card_image_of_injOn (fun a _ b _ hab ↦ by split_ifs at hab <;> omega),
        Finset.card_range]
    have hS_card : 2 * v + c ≤ S.card := by
      have hadd := Finset.card_sdiff_add_card_eq_card hIU
      have hUcard : U.card = 3 * v + c := Finset.card_range _
      change 2 * v + c ≤ (U \ I).card; omega
    have hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬G.toSimpleGraph.Adj x y := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range] at ha hb
      rw [satToMaxMinimalVC_adj_iff] at hxy
      rcases hxy.2 with ⟨i, hi, h⟩ | ⟨j, hj, i, hi, ⟨ha', _⟩ | ⟨ha', _⟩⟩
      · by_cases hab : a = b
        · subst hab
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            split_ifs at h1 h2 <;> omega
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            split_ifs at h1 h2 <;> omega
      · split_ifs at ha' <;> omega
      · split_ifs at ha' <;> omega
    have hI_max : ∀ u < 3 * v + c, u ∉ I → ∃ w ∈ I, G.toSimpleGraph.Adj u w := by
      intro u hu huI
      by_cases huv : u < 3 * v
      · let i := u / 3
        have hi : i < v := by omega
        let w := if σ (V.getD i 0) then 3 * i else 3 * i + 1
        have hwI : w ∈ I := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
        have huw : u ≠ w := fun h ↦ huI (h ▸ hwI)
        refine ⟨w, hwI, (satToMaxMinimalVC_adj_iff φ).mpr ⟨huw, Or.inl ⟨i, hi, ?_⟩⟩⟩
        have hcases : u = 3 * i ∨ u = 3 * i + 1 ∨ u = 3 * i + 2 := by omega
        dsimp only [w] at huw ⊢
        rcases hcases with h | h | h <;> rw [h] at huw ⊢ <;> split_ifs at huw ⊢ <;> omega
      · let j := u - 3 * v
        have hj : j < c := by omega
        have hu_eq : u = 3 * v + j := by omega
        have hcl : (φ[j]).eval σ = true :=
          (CNF.eval_eq_true_iff σ φ).mp hσ _ (List.getElem_mem hj)
        obtain ⟨⟨x, pol⟩, hlit, hσx⟩ := (Clause.eval_eq_true_iff σ φ[j]).mp hcl
        have hxV : x ∈ V :=
          CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, pol, hlit⟩)
        let i := V.idxOf x
        have hi : i < v := List.idxOf_lt_length_iff.mpr hxV
        have hget : φ.distinctVars[i] = x := List.getElem_idxOf hi
        have hgetD : V.getD i 0 = x := by rw [List.getD_eq_getElem _ _ hi, hget]
        let w := if σ (V.getD i 0) then 3 * i else 3 * i + 1
        have hwI : w ∈ I := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
        refine ⟨w, hwI, (satToMaxMinimalVC_adj_iff φ).mpr ⟨by dsimp [w]; split_ifs <;> omega,
          Or.inr ⟨j, hj, i, hi, Or.inl ⟨hu_eq, ?_⟩⟩⟩⟩
        dsimp [w]; rw [hgetD, hσx]
        cases pol
        · exact Or.inr ⟨rfl, by simpa [hget] using hlit⟩
        · exact Or.inl ⟨rfl, by simpa [hget] using hlit⟩
    refine ⟨S, fun u hu ↦ (hverts u).mpr (Finset.mem_range.mp (Finset.mem_sdiff.mp hu).1),
      fun u hu w hw huw ↦ ?_, fun u hu ↦ ?_, hS_card⟩
    · by_contra hno; push Not at hno
      have huI : u ∈ I := by
        by_contra huI
        exact hno.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ((hverts u).mp hu), huI⟩)
      have hwI : w ∈ I := by
        by_contra hwI
        exact hno.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ((hverts w).mp hw), hwI⟩)
      exact hI_ind u huI w hwI huw
    · obtain ⟨w, hwI, huw⟩ := hI_max u (Finset.mem_range.mp (Finset.mem_sdiff.mp hu).1)
        (Finset.mem_sdiff.mp hu).2
      exact ⟨w, (hverts w).mpr (Finset.mem_range.mp (hIU hwI)), huw,
        fun hwS ↦ (Finset.mem_sdiff.mp hwS).2 hwI⟩

/-- `satToMaxMinimalVC` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_satToMaxMinimalVC :
    ComputableInPolyTime satToMaxMinimalVC encCNF encVertexCoverInstance := by
  have hV : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) := by fun_prop
  have hv : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary := by
    fun_prop
  have hc : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary := by fun_prop
  have hverts : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ List.range (3 * φ.distinctVars.length + φ.length))
      encCNF (encList encNat) := by
    simpa [Function.comp_def] using
      (map unary_to_binary).comp (range.comp (unary_add' (unary_mul' (const 3) hv) hc))
  have htri : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.distinctVars.length).flatMap fun i ↦
        [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2), (3 * i, 3 * i + 2)])
      encCNF (encList (encPair encNat encNat)) := by
    have hstep : ComputableInPolyTime
        (fun i : ℕ ↦ [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2), (3 * i, 3 * i + 2)])
        encUnary (encList (encPair encNat encNat)) := by
      have hp1 : ComputableInPolyTime (fun i : ℕ ↦ (3 * i, 3 * i + 1)) encUnary
          (encPair encNat encNat) :=
        (unary_to_binary.comp (unary_mul' (const 3) id')).prod
          (unary_to_binary.comp (unary_add' (unary_mul' (const 3) id') (const 1)))
      have hp2 : ComputableInPolyTime (fun i : ℕ ↦ (3 * i + 1, 3 * i + 2)) encUnary
          (encPair encNat encNat) :=
        (unary_to_binary.comp (unary_add' (unary_mul' (const 3) id') (const 1))).prod
          (unary_to_binary.comp (unary_add' (unary_mul' (const 3) id') (const 2)))
      have hp3 : ComputableInPolyTime (fun i : ℕ ↦ (3 * i, 3 * i + 2)) encUnary
          (encPair encNat encNat) :=
        (unary_to_binary.comp (unary_mul' (const 3) id')).prod
          (unary_to_binary.comp (unary_add' (unary_mul' (const 3) id') (const 2)))
      exact (cons _).comp
        (hp1.prod ((cons _).comp (hp2.prod ((cons _).comp (hp3.prod (const []))))))
    exact flatMapWithInput (range.comp hv) (hstep.comp (snd _ _))
  have hclause : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.zipIdx.flatMap fun p ↦
        p.1.map fun lit ↦
          (3 * φ.distinctVars.length + p.2,
            if lit.2 then 3 * (φ.distinctVars.idxOf lit.1)
            else 3 * (φ.distinctVars.idxOf lit.1) + 1))
      encCNF (encList (encPair encNat encNat)) := by
    have hzip : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.zipIdx) encCNF
        (encList (encPair (encList (encPair encNat encBool)) encUnary)) :=
      (zipIdx _).comp id'
    refine flatMapWithInput hzip ?_
    refine mapWithInput ((fst _ _).comp (snd _ _)) ?_
    have hidx : ComputableInPolyTime
        (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ ↦ q.1.1.distinctVars.idxOf q.2.1)
        (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encPair encNat encBool)) encUnary :=
      idxOfWithInput (hV.comp ((fst _ _).comp (fst _ _))) ((fst encNat encBool).comp (snd _ _))
    have hleft : ComputableInPolyTime
        (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ ↦
          3 * q.1.1.distinctVars.length + q.1.2.2)
        (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encPair encNat encBool)) encNat :=
      unary_to_binary.comp
        (unary_add' (unary_mul' (const 3) (hv.comp ((fst _ _).comp (fst _ _))))
          ((snd _ _).comp ((snd _ _).comp (fst _ _))))
    have hright : ComputableInPolyTime
        (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ ↦
          if q.2.2 then 3 * (q.1.1.distinctVars.idxOf q.2.1)
          else 3 * (q.1.1.distinctVars.idxOf q.2.1) + 1)
        (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encPair encNat encBool)) encNat :=
      unary_to_binary.comp
        (((snd encNat encBool).comp (snd _ _)).ite'
          (unary_mul' (const 3) hidx)
          (unary_add' (unary_mul' (const 3) hidx) (const 1)))
    exact hleft.prod hright
  have hk : ComputableInPolyTime (fun φ : CNF ℕ ↦ 2 * φ.distinctVars.length + φ.length)
      encCNF encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 2) hv) hc)
  have hG : ComputableInPolyTime (fun φ : CNF ℕ ↦ (satToMaxMinimalVC φ).graph) encCNF encGraph :=
    encGraph_mk_polyTime hverts ((listAppend _).comp (htri.prod hclause))
  exact encVertexCoverInstance_mk_polyTime hG hk

/-- **NP-completeness of `MaxMinimalVertexCover`**. -/
theorem MaxMinimalVertexCover_npComplete :
    NPComplete encVertexCoverInstance MaxMinimalVertexCover :=
  ⟨MaxMinimalVertexCover_mem_NP,
    CookLevin.SAT_npHard.trans
      ⟨satToMaxMinimalVC, computableInPolyTime_satToMaxMinimalVC,
        fun φ ↦ (satToMaxMinimalVC_mem_iff φ).symm⟩⟩

/-- Reduction from `SAT` to `MinimalVCKnapsack` (all weights `0`, all values `1`, `size = 0`,
`target = 2 * v + c` in unary). -/
@[expose] def satToMinimalVCKnapsack (φ : CNF ℕ) : VCKnapsackInst :=
  let x := satToMaxMinimalVC φ
  ⟨x.graph, List.replicate x.graph.vertices.length 0,
    List.replicate x.graph.vertices.length 1, 0, x.k⟩

/-- Correctness of `satToMinimalVCKnapsack`. -/
theorem satToMinimalVCKnapsack_mem_iff (φ : CNF ℕ) :
    satToMinimalVCKnapsack φ ∈ MinimalVCKnapsack ↔ φ ∈ SAT := by
  rw [← satToMaxMinimalVC_mem_iff, mem_MinimalVCKnapsack_iff, mem_MaxMinimalVertexCover_iff]
  dsimp only [satToMinimalVCKnapsack]
  refine exists_congr fun S ↦ and_congr_right fun hSV ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  have hsum0 : ∀ v ∈ S,
      (List.replicate (satToMaxMinimalVC φ).graph.vertices.length 0).getD
        ((satToMaxMinimalVC φ).graph.vertices.idxOf v) 0 = 0 :=
    fun v hv ↦ by simp [List.idxOf_lt_length_iff.mpr (hSV v hv)]
  have hsum1 : ∀ v ∈ S,
      (List.replicate (satToMaxMinimalVC φ).graph.vertices.length 1).getD
        ((satToMaxMinimalVC φ).graph.vertices.idxOf v) 0 = 1 :=
    fun v hv ↦ by simp [List.idxOf_lt_length_iff.mpr (hSV v hv)]
  simp only [VCKnapsackInst.weightNat_eq_getD, VCKnapsackInst.valueNat_eq_getD]
  rw [Finset.sum_congr rfl hsum0, Finset.sum_congr rfl hsum1]
  simp

/-- **Theorem**: `MinimalVCKnapsack` is strongly NP-complete. -/
theorem MinimalVCKnapsack_npComplete_unary : NPComplete encVCKnapsackUnary MinimalVCKnapsack := by
  have hv : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary := by
    fun_prop
  have hc : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary := by fun_prop
  have hG : ComputableInPolyTime (fun φ : CNF ℕ ↦ (satToMaxMinimalVC φ).graph) encCNF encGraph :=
    (encVertexCoverInstance_graph_polyTime computableInPolyTime_satToMaxMinimalVC)
  have hlen : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (satToMaxMinimalVC φ).graph.vertices.length) encCNF encUnary := by
    have := (length_list encNat).comp (encGraph_vertices_polyTime hG)
    exact this
  have hred : ComputableInPolyTime satToMinimalVCKnapsack encCNF encVCKnapsackUnary :=
    encVCKnapsackUnary_mk_polyTime hG (replicate hlen (const 0)) (replicate hlen (const 1))
      (const 0) (unary_add' (unary_mul' (const 2) hv) hc)
  exact ⟨MinimalVCKnapsack_mem_NP_unary,
    CookLevin.SAT_npHard.trans
      ⟨satToMinimalVCKnapsack, hred, fun φ ↦ (satToMinimalVCKnapsack_mem_iff φ).symm⟩⟩

/-- Binary NP-completeness of `MinimalVCKnapsack`. -/
theorem MinimalVCKnapsack_npComplete : NPComplete encVCKnapsack MinimalVCKnapsack :=
  ⟨MinimalVCKnapsack_mem_NP,
    MinimalVCKnapsack_npComplete_unary.2.trans
      (polyTimeReducible_id_unary_binary MinimalVCKnapsack)⟩

/-- Counterexample on the 4-vertex star graph `K_{1,3}` (`starFourGraph`) showing that the
source's unit-weight (`w = 1, α = 1, s = k, d = k`) reduction from `MaxMinimalVertexCover` to
`MinimalVCKnapsack` (`main.tex:715–726`) fails for `k = 2`: `{0, 1, 3}` is a minimal vertex cover
of size `3 ≥ 2`, yet no minimal vertex cover has size `≤ 2` and `≥ 2`. Setting `w = 0, s = 0`
repairs the reduction. -/
theorem minimalVCKnapsack_unit_reduction_counterexample :
    let G : SimpleGraph (Fin 4) :=
      SimpleGraph.fromRel fun u v ↦ u = 2 ∧ v ≠ 2
    ∃ (C : Finset (Fin 4)),
      IsMinimalVertexCover G (C : Set (Fin 4)) ∧ 2 ≤ C.card ∧
      ¬ ∃ (D : Finset (Fin 4)),
        IsMinimalVertexCover G (D : Set (Fin 4)) ∧ D.card ≤ 2 ∧ 2 ≤ D.card := by
  intro G
  have hadj : ∀ u v : Fin 4, G.Adj u v ↔ (u = 2 ∧ v ≠ 2) ∨ (v = 2 ∧ u ≠ 2) := fun u v ↦ by
    simp only [G, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, ⟨rfl, hv⟩ | ⟨rfl, hu⟩⟩
      · exact Or.inl ⟨rfl, hv⟩
      · exact Or.inr ⟨rfl, hu⟩
    · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
      · exact ⟨hv.symm, Or.inl ⟨rfl, hv⟩⟩
      · exact ⟨hu, Or.inr ⟨rfl, hu⟩⟩
  refine ⟨{0, 1, 3}, ?_, by decide, ?_⟩
  · rw [isMinimalVertexCover_iff_exists_adj_notMem]
    refine ⟨fun u v huv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [hadj] at huv; fin_cases u <;> fin_cases v <;> simp_all
    · refine ⟨2, ?_, by decide⟩
      rw [hadj]; fin_cases v <;> simp_all
  · rintro ⟨D, hDmin, hDle, hDge⟩
    have hD2 : D.card = 2 := by omega
    obtain ⟨hDcov, hDpriv⟩ := isMinimalVertexCover_iff_exists_adj_notMem.mp hDmin
    by_cases h2 : (2 : Fin 4) ∈ D
    · obtain ⟨w, h2w, hwD⟩ := hDpriv 2 h2
      have hsub : D ⊆ ({2} : Finset (Fin 4)) := fun u hu ↦ by
        by_contra hu2
        obtain ⟨y, huy, hyD⟩ := hDpriv u hu
        rw [hadj] at huy
        rcases huy with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hu2 (Finset.mem_singleton.mpr rfl)
        · exact hyD h2
      have := Finset.card_le_card hsub; simp at this; omega
    · have h0 : (0 : Fin 4) ∈ D :=
        (hDcov ((hadj 0 2).mpr (Or.inr ⟨rfl, by decide⟩))).resolve_right h2
      have h1 : (1 : Fin 4) ∈ D :=
        (hDcov ((hadj 1 2).mpr (Or.inr ⟨rfl, by decide⟩))).resolve_right h2
      have h3 : (3 : Fin 4) ∈ D :=
        (hDcov ((hadj 3 2).mpr (Or.inr ⟨rfl, by decide⟩))).resolve_right h2
      have hsub : ({0, 1, 3} : Finset (Fin 4)) ⊆ D := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have := Finset.card_le_card hsub; simp at this; omega


end Papers.arxiv_2406_01057
