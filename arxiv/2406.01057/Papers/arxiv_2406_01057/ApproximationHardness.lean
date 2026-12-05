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

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Papers.arxiv_2406_01057.NPCompleteness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Hardness of Approximation for Budgeted-Weight Knapsack Cover Problems

Formalization of Section 4 inapproximability results (lines 1138–1156) of Dey, Hota, Kolay, and
Singh, *Knapsack with Vertex Cover, Set Cover, and Hitting Set* (`arXiv:2406.01057`). The minimal
vertex cover knapsack variants (Theorem `\label{minimalvcknapssackhoa}`) are formalized in
`Papers.arxiv_2406_01057.MinimalApproximationHardness`.

Each hardness result is proved in the strong **always-feasible `0/1`-gap** model: every reduced
instance is guaranteed to possess a feasible solution, and any polynomial-time `ρ`-approximation
algorithm (for any `ρ : Instance → ℝ`, including every constant `ρ > 1`) running on feasible
instances distinguishes `OPT = 0` from `OPT = 1`, collapsing `P = NP`.

## Main definitions

* `SetCoverKBWInst`, `encSetCoverKBW`: encoded carrier for `\setcks` (Set Cover Knapsack with
  Budgeted Weight), with feasibility `SetCoverKBWInst.Feasible` and optimum `SetCoverKBWInst.opt`.
* `HittingSetKBWInst`, `encHittingSetKBW`: encoded carrier for `\hsmb` (`d`-Hitting Set Knapsack
  with Budgeted Weight), with `HittingSetKBWInst.HasRank`, `Feasible`, and `opt`.
* `VCKnapsackInst.KBWFeasible`, `VCKnapsackInst.kbwOpt`, `VCKnapsackInst.MinimalKBWFeasible`,
  `VCKnapsackInst.minimalKBWOpt`, `VCKnapsackInst.MinimalKTVFeasible`,
  `VCKnapsackInst.minimalKTVOpt`: encoded optimization semantics on `VCKnapsackInst`.

## Main results

* `P_eq_NP_of_setCoverKBW_approx` (Theorem `\label{hardnessofapprox}`): no polynomial-time
  `ρ`-approximation for `\setcks` unless `P = NP`.
* `P_eq_NP_of_hittingSetKBW_approx` (Corollary `\label{hoa:dhs}`): no polynomial-time
  `ρ`-approximation for `d`-`\hsmb` (`2 ≤ d`) unless `P = NP`.
* `P_eq_NP_of_vckbw_approx` (Corollary `\label{vc-no-poly-approx}`): no polynomial-time
  `ρ`-approximation for `\vckmb` unless `P = NP`.
-/

public section

namespace Papers.arxiv_2406_01057

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 1: Optimization Semantics on Encoded Carriers -/

/-- Encoded instance of **Set Cover Knapsack with Budgeted Weight**. -/
@[ext]
structure SetCoverKBWInst where
  /-- Underlying finite set system `(ground, sets)`. -/
  system : SetSystem
  /-- Weight assigned to set index `i` (default `0`). -/
  weights : List ℕ
  /-- Value assigned to set index `i` (default `0`). -/
  values : List ℕ
  /-- Knapsack weight budget `s`. -/
  budget : ℕ
  deriving DecidableEq, Repr

/-- Framed binary encoding of `SetCoverKBWInst`. -/
enc_structure encSetCoverKBW : SetCoverKBWInst where
  system : encSetSystem,
  weights : (encList encNat),
  values : (encList encNat),
  budget : encNat

/-- Weight of set index `i` in `I : SetCoverKBWInst`. -/
@[expose] def SetCoverKBWInst.weightAt (I : SetCoverKBWInst) (i : ℕ) : ℕ :=
  I.weights.getD i 0

/-- Value of set index `i` in `I : SetCoverKBWInst`. -/
@[expose] def SetCoverKBWInst.valueAt (I : SetCoverKBWInst) (i : ℕ) : ℕ :=
  I.values.getD i 0

/-- Feasibility of an index list `L` for `SetCoverKBWInst`: indices are in range, cover `ground`,
and have deduplicated total weight at most `budget`. -/
@[expose] def SetCoverKBWInst.Feasible (I : SetCoverKBWInst) (L : List ℕ) : Prop :=
  (∀ i ∈ L, i < I.system.sets.length) ∧
    I.system.IsCover (Finset.univ.filter fun i : Fin I.system.sets.length ↦ (i : ℕ) ∈ L.toFinset) ∧
    ∑ i ∈ L.toFinset, I.weightAt i ≤ I.budget

/-- Deduplicated total value of an index list `L` for `SetCoverKBWInst`. -/
@[expose] def SetCoverKBWInst.solValue (I : SetCoverKBWInst) (L : List ℕ) : ℕ :=
  ∑ i ∈ L.toFinset, I.valueAt i

/-- Optimal value (as a real number) of `I : SetCoverKBWInst`, using `setCoverKBWOpt`. -/
noncomputable def SetCoverKBWInst.opt (I : SetCoverKBWInst) : ℝ :=
  setCoverKBWOpt I.system.ground.toFinset
    (fun i : Fin I.system.sets.length ↦ (I.system.sets[i]).toFinset)
    (fun i ↦ (I.weightAt i.1 : ℝ)) (fun i ↦ (I.valueAt i.1 : ℝ)) (I.budget : ℝ)

/-- Encoded instance of **`d`-Hitting Set Knapsack with Budgeted Weight**. -/
@[ext]
structure HittingSetKBWInst where
  /-- Ground set of elements (possibly with repetitions). -/
  ground : List ℕ
  /-- Hyperedge family as lists of ground elements. -/
  hyperedges : List (List ℕ)
  /-- Weights aligned with `ground` (first occurrence via `idxOf`, default `0`). -/
  weights : List ℕ
  /-- Values aligned with `ground` (first occurrence via `idxOf`, default `0`). -/
  values : List ℕ
  /-- Knapsack weight budget `s`. -/
  budget : ℕ
  deriving DecidableEq, Repr

/-- Framed binary encoding of `HittingSetKBWInst`. -/
enc_structure encHittingSetKBW : HittingSetKBWInst where
  ground : (encList encNat),
  hyperedges : (encList (encList encNat)),
  weights : (encList encNat),
  values : (encList encNat),
  budget : encNat

/-- Weight of element `v` in `I : HittingSetKBWInst`. -/
@[expose] def HittingSetKBWInst.weightAt (I : HittingSetKBWInst) (v : ℕ) : ℕ :=
  I.weights.getD (I.ground.idxOf v) 0

/-- Value of element `v` in `I : HittingSetKBWInst`. -/
@[expose] def HittingSetKBWInst.valueAt (I : HittingSetKBWInst) (v : ℕ) : ℕ :=
  I.values.getD (I.ground.idxOf v) 0

/-- Rank bound `≤ d`: every hyperedge in `I` has at most `d` elements. -/
@[expose] def HittingSetKBWInst.HasRank (I : HittingSetKBWInst) (d : ℕ) : Prop :=
  ∀ e ∈ I.hyperedges, e.length ≤ d

/-- Feasibility of an element list `L` for `HittingSetKBWInst`. -/
@[expose] def HittingSetKBWInst.Feasible (I : HittingSetKBWInst) (L : List ℕ) : Prop :=
  (∀ v ∈ L, v ∈ I.ground) ∧
    (∀ e ∈ I.hyperedges, ∃ x ∈ e, x ∈ L) ∧
    ∑ v ∈ L.toFinset, I.weightAt v ≤ I.budget

/-- Deduplicated total value of an element list `L` for `HittingSetKBWInst`. -/
@[expose] def HittingSetKBWInst.solValue (I : HittingSetKBWInst) (L : List ℕ) : ℕ :=
  ∑ v ∈ L.toFinset, I.valueAt v

/-- Optimal value (as a real number) of `I : HittingSetKBWInst`, using `hittingSetKBWOpt`. -/
noncomputable def HittingSetKBWInst.opt (I : HittingSetKBWInst) : ℝ :=
  hittingSetKBWOpt I.ground.toFinset
    (fun i : Fin I.hyperedges.length ↦ (I.hyperedges[i]).toFinset)
    (fun v ↦ (I.weightAt v : ℝ)) (fun v ↦ (I.valueAt v : ℝ)) (I.budget : ℝ)

/-- Feasibility of a vertex list `L` for budgeted-weight `\vckmb` on `I : VCKnapsackInst`. -/
@[expose] def VCKnapsackInst.KBWFeasible (I : VCKnapsackInst) (L : List ℕ) : Prop :=
  (∀ v ∈ L, v ∈ I.graph.vertices) ∧
    (∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
      I.graph.toSimpleGraph.Adj u v → u ∈ L ∨ v ∈ L) ∧
    ∑ v ∈ L.toFinset, I.weightNat v ≤ I.size

/-- Deduplicated total value of a vertex list `L` for `I : VCKnapsackInst`. -/
@[expose] def VCKnapsackInst.solValue (I : VCKnapsackInst) (L : List ℕ) : ℕ :=
  ∑ v ∈ L.toFinset, I.valueNat v

/-- Sum characterization of `VCKnapsackInst.solValue`. -/
theorem VCKnapsackInst.solValue_eq_sum (I : VCKnapsackInst) (L : List ℕ) :
    I.solValue L = ∑ v ∈ L.toFinset, I.valueNat v :=
  rfl

/-- Deduplicated total weight of a vertex list `L` for `I : VCKnapsackInst`. -/
@[expose] def VCKnapsackInst.solWeight (I : VCKnapsackInst) (L : List ℕ) : ℕ :=
  ∑ v ∈ L.toFinset, I.weightNat v

/-- Sum characterization of `VCKnapsackInst.solWeight`. -/
theorem VCKnapsackInst.solWeight_eq_sum (I : VCKnapsackInst) (L : List ℕ) :
    I.solWeight L = ∑ v ∈ L.toFinset, I.weightNat v :=
  rfl

/-- Optimal value (as a real number) for `\vckmb` on `I : VCKnapsackInst`. -/
noncomputable def VCKnapsackInst.kbwOpt (I : VCKnapsackInst) : ℝ :=
  vckbwOpt I.graph.induced (fun v ↦ (I.weightOf v : ℝ)) (fun v ↦ (I.valueOf v : ℝ)) (I.size : ℝ)

/-- Feasibility of a vertex list `L` for budgeted-weight `\minimalvcknapsack`. -/
@[expose] def VCKnapsackInst.MinimalKBWFeasible (I : VCKnapsackInst) (L : List ℕ) : Prop :=
  I.KBWFeasible L ∧ ∀ u ∈ L, ∃ v ∈ I.graph.vertices, I.graph.toSimpleGraph.Adj u v ∧ v ∉ L

/-- Optimal value (as a real number) for budgeted-weight `\minimalvcknapsack`. -/
@[expose] noncomputable def VCKnapsackInst.minimalKBWOpt (I : VCKnapsackInst) : ℝ :=
  minimalVCKBWOpt I.graph.induced (fun v ↦ (I.weightOf v : ℝ)) (fun v ↦ (I.valueOf v : ℝ))
    (I.size : ℝ)

/-- Feasibility of a vertex list `L` for target-value `\minimalvcknapsack`. -/
@[expose] def VCKnapsackInst.MinimalKTVFeasible (I : VCKnapsackInst) (L : List ℕ) : Prop :=
  (∀ v ∈ L, v ∈ I.graph.vertices) ∧
    (∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
      I.graph.toSimpleGraph.Adj u v → u ∈ L ∨ v ∈ L) ∧
    (∀ u ∈ L, ∃ v ∈ I.graph.vertices, I.graph.toSimpleGraph.Adj u v ∧ v ∉ L) ∧
    I.target ≤ ∑ v ∈ L.toFinset, I.valueNat v

/-- Optimal weight (as a real number) for target-value `\minimalvcknapsack`. -/
@[expose] noncomputable def VCKnapsackInst.minimalKTVOpt (I : VCKnapsackInst) : ℝ :=
  minimalVCKTVOpt I.graph.induced (fun v ↦ (I.weightOf v : ℝ)) (fun v ↦ (I.valueOf v : ℝ))
    (I.target : ℝ)

/-! ### Section 2: Shared Helper Lemmas for `0/1`-Gap Graphs -/

private lemma sum_pos_iff_any_pos {α : Type*} (L : List α) (f : α → ℕ) [DecidableEq α] :
    (0 < ∑ x ∈ L.toFinset, f x) ↔ L.any (fun x ↦ decide (0 < f x)) = true := by
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _), List.any_eq_true]
  simp only [List.mem_toFinset, decide_eq_true_eq]

/-- Declared non-loop edges of `G : Cslib.Complexity.Graph`. -/
@[expose] def declaredNonLoopEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  G.edges.filter fun e ↦
    decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) && decide (e.1 ≠ e.2)

@[fun_prop]
private theorem computableInPolyTime_declaredNonLoopEdges :
    ComputableInPolyTime declaredNonLoopEdges encGraph (encList (encPair encNat encNat)) := by
  unfold declaredNonLoopEdges; fun_prop

private lemma mem_declaredNonLoopEdges {G : Cslib.Complexity.Graph} {e : ℕ × ℕ} :
    e ∈ declaredNonLoopEdges G ↔
      e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp [declaredNonLoopEdges, and_assoc]

/-! ### Section 3: Theorem `\label{hardnessofapprox}` (`\setcks`) -/

/-- Trivial feasible `SetCoverKBWInst` with optimal value `0`. -/
@[expose] def trivialZeroSetCoverKBW : SetCoverKBWInst := ⟨⟨[], []⟩, [], [], 0⟩

/-- Always-feasible `0/1`-gap reduction from `VertexCover` to `SetCoverKBWInst`:
set `0` is empty with weight `n - k` and value `1`; sets `1..n` correspond to the distinct
vertices of `G` with weight `1` and value `0`; budget is `n`. -/
@[expose] def vertexCoverToSetCoverKBW (x : VertexCoverInstance) : SetCoverKBWInst :=
  let V := x.graph.distinctVertices
  let n := V.length
  let m := min n x.k
  if decide (m = x.k) then
    let E := declaredNonLoopEdges x.graph
    let vSets : List (List ℕ) := V.map fun v ↦
      (List.range E.length).filter fun j ↦
        decide ((E.getD j (0, 0)).1 = v) || decide ((E.getD j (0, 0)).2 = v)
    ⟨⟨List.range E.length, [] :: vSets⟩,
      (n - m) :: List.replicate n 1,
      1 :: List.replicate n 0,
      n⟩
  else trivialZeroSetCoverKBW

private lemma vertexCoverToSetCoverKBW_always_feasible (x : VertexCoverInstance) :
    ∃ L : List ℕ, (vertexCoverToSetCoverKBW x).Feasible L := by
  unfold vertexCoverToSetCoverKBW; dsimp only
  split_ifs with hmk
  · let V := x.graph.distinctVertices
    let E := declaredNonLoopEdges x.graph
    refine ⟨(List.range V.length).map (· + 1), ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
      rw [List.mem_range] at ht; simp [List.length_map]; omega
    · intro j hj
      rw [List.mem_range] at hj
      have he := mem_declaredNonLoopEdges.mp (List.getElem_mem hj)
      have h1 : E[j].1 ∈ V := x.graph.mem_distinctVertices.mpr he.2.1
      obtain ⟨t, ht, hvt⟩ := List.mem_iff_getElem.mp h1
      refine ⟨⟨t + 1, by simp [List.length_map]; omega⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mpr ?_⟩
        exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩
      · simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_map, List.mem_filter,
          List.mem_range, Bool.or_eq_true, decide_eq_true_eq, List.getD_eq_getElem _ _ hj]
        exact ⟨hj, Or.inl hvt.symm⟩
    · have hsub : ((List.range V.length).map (· + 1)).toFinset ⊆
          (Finset.range V.length).image (· + 1) := by
        intro i hi; rw [List.mem_toFinset, List.mem_map] at hi
        obtain ⟨t, ht, rfl⟩ := hi
        exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (List.mem_range.mp ht), rfl⟩
      calc ∑ i ∈ ((List.range V.length).map (· + 1)).toFinset,
              ((V.length - min V.length x.k) :: List.replicate V.length 1).getD i 0
          ≤ ∑ i ∈ (Finset.range V.length).image (· + 1),
              ((V.length - min V.length x.k) :: List.replicate V.length 1).getD i 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
        _ = V.length := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
            trans ∑ _t ∈ Finset.range V.length, 1
            · refine Finset.sum_congr rfl fun t ht ↦ ?_
              have ht' := Finset.mem_range.mp ht
              simp [ht']
            · simp
  · refine ⟨[], fun _ h ↦ by simp at h, fun _ h ↦ by simp [trivialZeroSetCoverKBW] at h,
      by simp [trivialZeroSetCoverKBW]⟩

private lemma vertexCoverToSetCoverKBW_gap (x : VertexCoverInstance) :
    (x ∈ VertexCover → 1 ≤ (vertexCoverToSetCoverKBW x).opt) ∧
      (x ∉ VertexCover → (vertexCoverToSetCoverKBW x).opt ≤ 0) := by
  unfold vertexCoverToSetCoverKBW; dsimp only
  split_ifs with hmk
  · have hmeq : min x.graph.distinctVertices.length x.k = x.k := of_decide_eq_true hmk
    have hkn : x.k ≤ x.graph.vertices.toFinset.card := by
      rw [← x.graph.length_distinctVertices]; omega
    let V := x.graph.distinctVertices
    let n := V.length
    let E := declaredNonLoopEdges x.graph
    let I := (⟨⟨List.range E.length, [] :: V.map fun v ↦
        (List.range E.length).filter fun j ↦
          decide ((E.getD j (0, 0)).1 = v) || decide ((E.getD j (0, 0)).2 = v)⟩,
      (n - x.k) :: List.replicate n 1, 1 :: List.replicate n 0, n⟩ : SetCoverKBWInst)
    rw [hmeq]
    change (x ∈ VertexCover → 1 ≤ I.opt) ∧ (x ∉ VertexCover → I.opt ≤ 0)
    constructor
    · intro hx
      obtain ⟨S, hSV, hScov, hScard⟩ := mem_VertexCover_iff.mp hx
      let C : Finset (Fin I.system.sets.length) :=
        insert ⟨0, by simp [I]⟩ (Finset.univ.filter fun i : Fin I.system.sets.length ↦
          0 < i.1 ∧ V.getD (i.1 - 1) 0 ∈ S)
      have hC_cov : IsSetCover I.system.ground.toFinset
          (fun i : Fin I.system.sets.length ↦ (I.system.sets[i]).toFinset) C := by
        intro j hj
        rw [List.mem_toFinset, List.mem_range] at hj
        have he := mem_declaredNonLoopEdges.mp (List.getElem_mem hj)
        have hadj : x.graph.toSimpleGraph.Adj E[j].1 E[j].2 :=
          x.graph.toSimpleGraph_adj.mpr ⟨he.2.2.2, Or.inl he.1⟩
        have h12 : E[j].1 ∈ S ∨ E[j].2 ∈ S := hScov _ he.2.1 _ he.2.2.1 hadj
        have hpick : ∃ v ∈ S, v ∈ V ∧ (E[j].1 = v ∨ E[j].2 = v) := by
          rcases h12 with h1 | h2
          · exact ⟨E[j].1, h1, x.graph.mem_distinctVertices.mpr he.2.1, Or.inl rfl⟩
          · exact ⟨E[j].2, h2, x.graph.mem_distinctVertices.mpr he.2.2.1, Or.inr rfl⟩
        obtain ⟨v, hvS, hvV, hve⟩ := hpick
        obtain ⟨t, ht, hvt⟩ := List.mem_iff_getElem.mp hvV
        let idx : Fin I.system.sets.length := ⟨t + 1, by simp [I]; omega⟩
        refine ⟨idx, Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.succ_pos t, by simp [idx, ht, hvt, hvS]⟩),
          ?_⟩
        simp only [I, idx, Fin.getElem_fin, List.mem_toFinset, List.getElem_cons_succ,
          List.getElem_map, List.mem_filter, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
          List.getD_eq_getElem _ _ hj]
        exact ⟨hj, hve.imp (·.trans hvt.symm) (·.trans hvt.symm)⟩
      have hC_wt : ∑ i ∈ C, (I.weightAt i.1 : ℝ) ≤ (I.budget : ℝ) := by
        have h0not : (⟨0, by simp [I]⟩ : Fin I.system.sets.length) ∉
            Finset.univ.filter (fun i : Fin I.system.sets.length ↦
              0 < i.1 ∧ V.getD (i.1 - 1) 0 ∈ S) := by simp
        rw [Finset.sum_insert h0not]
        have hrest : (Finset.univ.filter fun i : Fin I.system.sets.length ↦
            0 < i.1 ∧ V.getD (i.1 - 1) 0 ∈ S).card = S.card := by
          refine Finset.card_bij (fun i _ ↦ V.getD (i.1 - 1) 0)
            (fun _ hi ↦ (Finset.mem_filter.mp hi).2.2) ?_ ?_
          · intro a ha b hb hab
            have ha1 := (Finset.mem_filter.mp ha).2.1
            have hb1 := (Finset.mem_filter.mp hb).2.1
            have halt : a.1 - 1 < n := by have := a.2; simp [I, n] at this; omega
            have hblt : b.1 - 1 < n := by have := b.2; simp [I, n] at this; omega
            rw [List.getD_eq_getElem _ _ halt, List.getD_eq_getElem _ _ hblt] at hab
            have heq := (x.graph.nodup_distinctVertices.getElem_inj_iff).mp hab
            exact Fin.ext (by omega)
          · intro v hv
            obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp
              (x.graph.mem_distinctVertices.mpr (hSV v hv))
            refine ⟨⟨t + 1, by simp [I]; omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Nat.succ_pos t,
                by dsimp only; rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ ht]; exact hv⟩,
              by dsimp only; rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ ht]⟩
        have hsum_rest : ∑ i ∈ Finset.univ.filter (fun i : Fin I.system.sets.length ↦
            0 < i.1 ∧ V.getD (i.1 - 1) 0 ∈ S), (I.weightAt i.1 : ℝ) = (S.card : ℝ) := by
          trans ∑ _i ∈ Finset.univ.filter (fun i : Fin I.system.sets.length ↦
              0 < i.1 ∧ V.getD (i.1 - 1) 0 ∈ S), (1 : ℝ)
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi1 := (Finset.mem_filter.mp hi).2.1
            have hilt : i.1 - 1 < n := by have := i.2; simp [I, n] at this; omega
            obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hi1
            simp [I, SetCoverKBWInst.weightAt, ht, show t < n by omega]
          · rw [Finset.sum_const, nsmul_eq_mul, mul_one, hrest]
        rw [hsum_rest]
        have h0wt : (I.weightAt 0 : ℝ) = ((n - x.k : ℕ) : ℝ) := by
          simp [I, SetCoverKBWInst.weightAt]
        rw [h0wt, hScard]
        have hle : (n - x.k : ℕ) + x.k = n :=
          Nat.sub_add_cancel (by rw [← x.graph.length_distinctVertices] at hkn; exact hkn)
        exact_mod_cast hle.le
      have hC_val : (1 : ℝ) ≤ ∑ i ∈ C, (I.valueAt i.1 : ℝ) := by
        have h0mem : (⟨0, by simp [I]⟩ : Fin I.system.sets.length) ∈ C :=
          Finset.mem_insert_self _ _
        have h0val : (I.valueAt 0 : ℝ) = 1 := by simp [I, SetCoverKBWInst.valueAt]
        exact h0val ▸ Finset.single_le_sum (f :=
          fun i : Fin I.system.sets.length ↦ (I.valueAt i.1 : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) h0mem
      exact hC_val.trans (le_setCoverKBWOpt ⟨hC_cov, hC_wt⟩)
    · intro hnotVC
      obtain ⟨L₀, hL₀⟩ := vertexCoverToSetCoverKBW_always_feasible x
      have hL₀' : I.Feasible L₀ := by
        simpa [vertexCoverToSetCoverKBW, hmk, hmeq, I, V, n, E] using hL₀
      have hfeas : ∃ C : Finset (Fin I.system.sets.length),
          IsSetCoverKBWFeasible I.system.ground.toFinset
            (fun i : Fin I.system.sets.length ↦ (I.system.sets[i]).toFinset)
            (fun i ↦ (I.weightAt i.1 : ℝ)) (I.budget : ℝ) C := by
        refine ⟨Finset.univ.filter fun i : Fin I.system.sets.length ↦ (i : ℕ) ∈ L₀.toFinset, ?_, ?_⟩
        · intro j hj
          obtain ⟨i, hi, hij⟩ := hL₀'.2.1 j (List.mem_toFinset.mp hj)
          exact ⟨i, hi, List.mem_toFinset.mpr hij⟩
        · dsimp only
          exact_mod_cast (by
            have hle :
                ∑ i ∈ Finset.univ.filter (fun i : Fin I.system.sets.length ↦ (i : ℕ) ∈ L₀.toFinset),
                I.weightAt i.1 ≤ ∑ i ∈ L₀.toFinset, I.weightAt i := by
              rw [← Finset.sum_image (f := I.weightAt) (fun _ _ _ _ h ↦ Fin.ext h)]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun z hz ↦ by obtain ⟨i, hi, rfl⟩ :=
                  Finset.mem_image.mp hz; exact (Finset.mem_filter.mp hi).2)
                (fun _ _ _ ↦ Nat.zero_le _)
            exact hle.trans hL₀'.2.2)
      refine setCoverKBWOpt_le hfeas fun C hC ↦ ?_
      -- Show `⟨0, _⟩ ∉ C`: otherwise the vertex sets in `C` form a cover of size `≤ k`.
      have h0not : (⟨0, by simp [I]⟩ : Fin I.system.sets.length) ∉ C := by
        intro h0C
        let S : Finset ℕ := (C.erase ⟨0, by simp [I]⟩).image fun i ↦ V.getD (i.1 - 1) 0
        have hSV : ∀ v ∈ S, v ∈ x.graph.vertices := fun v hv ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          have hi0 : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦
            (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have hilt : i.1 - 1 < n := by have := i.2; simp [I, n] at this; omega
          exact x.graph.mem_distinctVertices.mp
            (by rw [List.getD_eq_getElem _ _ hilt]; exact List.getElem_mem hilt)
        have hScov : ∀ u ∈ x.graph.vertices, ∀ v ∈ x.graph.vertices,
            x.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S := by
          intro u hu v hv huv
          obtain ⟨huv_ne, he | he⟩ := x.graph.toSimpleGraph_adj.mp huv
          · have hmem : (u, v) ∈ E := mem_declaredNonLoopEdges.mpr ⟨he, hu, hv, huv_ne⟩
            obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem
            obtain ⟨i, hiC, hji⟩ := hC.1 j (List.mem_toFinset.mpr (List.mem_range.mpr hj))
            have hi0 : i.1 ≠ 0 := by
              intro h; have hi' : i = ⟨0, by simp [I]⟩ := Fin.ext h
              subst hi'; simp [I] at hji
            have hilt : i.1 - 1 < n := by have := i.2; simp [I, n] at this; omega
            have hji' : E[j].1 = V[i.1 - 1] ∨ E[j].2 = V[i.1 - 1] := by
              obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hi0)
              have hi_eq : i.1 = t + 1 := by omega
              simp only [I, Fin.getElem_fin, hi_eq, List.mem_toFinset, List.getElem_cons_succ,
                List.getElem_map, List.mem_filter, List.mem_range, Bool.or_eq_true,
                decide_eq_true_eq, List.getD_eq_getElem _ _ hj] at hji
              simpa [hi_eq] using hji.2
            rw [hje] at hji'
            have hvS : V[i.1 - 1] ∈ S := Finset.mem_image.mpr
              ⟨i, Finset.mem_erase.mpr ⟨fun h ↦ hi0 (congrArg Fin.val h), hiC⟩,
                by rw [List.getD_eq_getElem _ _ hilt]⟩
            rcases hji' with rfl | rfl; exacts [Or.inl hvS, Or.inr hvS]
          · have hmem : (v, u) ∈ E := mem_declaredNonLoopEdges.mpr ⟨he, hv, hu, huv_ne.symm⟩
            obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem
            obtain ⟨i, hiC, hji⟩ := hC.1 j (List.mem_toFinset.mpr (List.mem_range.mpr hj))
            have hi0 : i.1 ≠ 0 := by
              intro h; have hi' : i = ⟨0, by simp [I]⟩ := Fin.ext h
              subst hi'; simp [I] at hji
            have hilt : i.1 - 1 < n := by have := i.2; simp [I, n] at this; omega
            have hji' : E[j].1 = V[i.1 - 1] ∨ E[j].2 = V[i.1 - 1] := by
              obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hi0)
              have hi_eq : i.1 = t + 1 := by omega
              simp only [I, Fin.getElem_fin, hi_eq, List.mem_toFinset, List.getElem_cons_succ,
                List.getElem_map, List.mem_filter, List.mem_range, Bool.or_eq_true,
                decide_eq_true_eq, List.getD_eq_getElem _ _ hj] at hji
              simpa [hi_eq] using hji.2
            rw [hje] at hji'
            have hvS : V[i.1 - 1] ∈ S := Finset.mem_image.mpr
              ⟨i, Finset.mem_erase.mpr ⟨fun h ↦ hi0 (congrArg Fin.val h), hiC⟩,
                by rw [List.getD_eq_getElem _ _ hilt]⟩
            rcases hji' with rfl | rfl; exacts [Or.inr hvS, Or.inl hvS]
        have hScard : S.card ≤ x.k := by
          have hcard_le : S.card ≤ (C.erase ⟨0, by simp [I]⟩).card := Finset.card_image_le
          have hsum_C : ∑ i ∈ C, (I.weightAt i.1 : ℝ) =
              ((n - x.k : ℕ) : ℝ) + ((C.erase ⟨0, by simp [I]⟩).card : ℝ) := by
            rw [← Finset.add_sum_erase C _ h0C]
            congr 1
            trans ∑ _i ∈ C.erase ⟨0, by simp [I]⟩, (1 : ℝ)
            · refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi0 : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦
                (Finset.mem_erase.mp hi).1 (Fin.ext h)
              have hilt : i.1 - 1 < n := by have := i.2; simp [I, n] at this; omega
              obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hi0
              simp [I, SetCoverKBWInst.weightAt, ht, show t < n by omega]
            · simp
          have hwt_nat : (n - x.k) + (C.erase ⟨0, by simp [I]⟩).card ≤ n := by
            have := hC.2; rw [hsum_C] at this; exact_mod_cast this
          omega
        exact hnotVC (mem_VertexCover_iff_exists_card_le.mpr ⟨hkn, S, hSV, hScov, hScard⟩)
      have hval0 : ∑ i ∈ C, (I.valueAt i.1 : ℝ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi0 : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦
            h0not ((Fin.ext h : i = ⟨0, by simp [I]⟩) ▸ hi)
          have hilt : i.1 - 1 < n := by have := i.2; simp [I, n] at this; omega
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hi0
          simp [I, SetCoverKBWInst.valueAt, ht, show t < n by omega]
      exact hval0.le
  · have hlt : x.graph.vertices.toFinset.card < x.k := by
      have hne : min x.graph.distinctVertices.length x.k ≠ x.k := fun h ↦ hmk (decide_eq_true h)
      rw [← x.graph.length_distinctVertices]; omega
    refine ⟨fun h ↦ by have := (mem_VertexCover_iff_exists_card_le.mp h).1; omega, fun _ ↦ ?_⟩
    refine setCoverKBWOpt_le ⟨∅, fun _ h ↦ by simp [trivialZeroSetCoverKBW] at h,
      by rw [Finset.sum_empty]; simp [trivialZeroSetCoverKBW]⟩ fun C _ ↦ ?_
    have : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i _ ↦ by
      have := i.2; simp [trivialZeroSetCoverKBW] at this
    subst this; simp

private theorem computableInPolyTime_vertexCoverToSetCoverKBW :
    ComputableInPolyTime vertexCoverToSetCoverKBW encVertexCoverInstance encSetCoverKBW := by
  have hV : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices)
      encVertexCoverInstance (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
      (encVertexCoverInstance_graph_polyTime id')
  have hn : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := (length_list encNat).comp hV
  have hm : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ min x.graph.distinctVertices.length x.k)
      encVertexCoverInstance encUnary :=
    binary_min_unary' hn (encVertexCoverInstance_k_polyTime id')
  have hcond : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ decide (min x.graph.distinctVertices.length x.k = x.k))
      encVertexCoverInstance encBool :=
    decide_eq' (unary_to_binary.comp hm) (encVertexCoverInstance_k_polyTime id')
  have hE : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ declaredNonLoopEdges x.graph)
      encVertexCoverInstance (encList (encPair encNat encNat)) :=
    computableInPolyTime_declaredNonLoopEdges.comp (encVertexCoverInstance_graph_polyTime id')
  have hElen : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ (declaredNonLoopEdges x.graph).length)
      encVertexCoverInstance encUnary := (length_list _).comp hE
  have hground : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ List.range (declaredNonLoopEdges x.graph).length)
      encVertexCoverInstance (encList encNat) := by
    simpa [Function.comp_def] using (map unary_to_binary).comp (range.comp hElen)
  have hvSets : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.map fun v ↦
        (List.range (declaredNonLoopEdges x.graph).length).filter fun j ↦
          decide (((declaredNonLoopEdges x.graph).getD j (0, 0)).1 = v) ||
            decide (((declaredNonLoopEdges x.graph).getD j (0, 0)).2 = v))
      encVertexCoverInstance (encList (encList encNat)) := by
    refine mapWithInput hV ?_
    have hfilt : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦
          (List.range (declaredNonLoopEdges p.1.graph).length).filter fun j ↦
            decide (((declaredNonLoopEdges p.1.graph).getD j (0, 0)).1 = p.2) ||
              decide (((declaredNonLoopEdges p.1.graph).getD j (0, 0)).2 = p.2))
        (encPair encVertexCoverInstance encNat) (encList encUnary) := by
      refine filterWithInput (range.comp (hElen.comp (fst _ _))) ?_
      have hget : ComputableInPolyTime
          (fun q : (VertexCoverInstance × ℕ) × ℕ ↦
            (declaredNonLoopEdges q.1.1.graph).getD q.2 (0, 0))
          (encPair (encPair encVertexCoverInstance encNat) encUnary) (encPair encNat encNat) :=
        listGetDWithInput (hE.comp ((fst _ _).comp (fst _ _))) (snd _ _) (0, 0)
      exact bool_or'
        (decide_eq' ((fst encNat encNat).comp hget) ((snd _ _).comp (fst _ _)))
        (decide_eq' ((snd encNat encNat).comp hget) ((snd _ _).comp (fst _ _)))
    simpa [Function.comp_def] using (map unary_to_binary).comp hfilt
  have hsets : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ [] :: x.graph.distinctVertices.map fun v ↦
        (List.range (declaredNonLoopEdges x.graph).length).filter fun j ↦
          decide (((declaredNonLoopEdges x.graph).getD j (0, 0)).1 = v) ||
            decide (((declaredNonLoopEdges x.graph).getD j (0, 0)).2 = v))
      encVertexCoverInstance (encList (encList encNat)) :=
    cons' (const []) hvSets
  have hsys : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ (⟨List.range (declaredNonLoopEdges x.graph).length,
        [] :: x.graph.distinctVertices.map fun v ↦
          (List.range (declaredNonLoopEdges x.graph).length).filter fun j ↦
            decide (((declaredNonLoopEdges x.graph).getD j (0, 0)).1 = v) ||
              decide (((declaredNonLoopEdges x.graph).getD j (0, 0)).2 = v)⟩ : SetSystem))
      encVertexCoverInstance encSetSystem :=
    computableInPolyTime_setSystemMk hground hsets
  have hw : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.k) ::
          List.replicate x.graph.distinctVertices.length 1)
      encVertexCoverInstance (encList encNat) :=
    cons' (unary_to_binary.comp (unary_sub' hn hm)) (replicate hn (const 1))
  have hv : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ 1 :: List.replicate x.graph.distinctVertices.length 0)
      encVertexCoverInstance (encList encNat) :=
    cons' (const 1) (replicate hn (const 0))
  have hbody : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (⟨⟨List.range (declaredNonLoopEdges x.graph).length,
            [] :: x.graph.distinctVertices.map fun v ↦
              (List.range (declaredNonLoopEdges x.graph).length).filter fun j ↦
                decide (((declaredNonLoopEdges x.graph).getD j (0, 0)).1 = v) ||
                  decide (((declaredNonLoopEdges x.graph).getD j (0, 0)).2 = v)⟩,
          (x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.k) ::
            List.replicate x.graph.distinctVertices.length 1,
          1 :: List.replicate x.graph.distinctVertices.length 0,
          x.graph.distinctVertices.length⟩ : SetCoverKBWInst))
      encVertexCoverInstance encSetCoverKBW :=
    encSetCoverKBW_mk_polyTime hsys hw hv (unary_to_binary.comp hn)
  unfold vertexCoverToSetCoverKBW
  exact hcond.ite' hbody (const trivialZeroSetCoverKBW)

/-- **Theorem**: If `\setcks` admits a polynomial-time
`ρ`-approximation algorithm on feasible instances (for any `ρ : SetCoverKBWInst → ℝ`, including
every constant `ρ > 1`), then `P = NP`. -/
theorem P_eq_NP_of_setCoverKBW_approx {ρ : SetCoverKBWInst → ℝ}
    {A : SetCoverKBWInst → List ℕ}
    (hA : ComputableInPolyTime A encSetCoverKBW (encList encNat))
    (happrox : ∀ I, (∃ L, I.Feasible L) →
      I.Feasible (A I) ∧ I.opt ≤ ρ I * (I.solValue (A I) : ℝ)) :
    ∀ {γ : Type} (enc : γ ↪ List Bool), P enc = NP enc := by
  intro γ enc
  refine VertexCover_npComplete.P_eq_NP_of_mem_P ⟨fun x ↦
    (A (vertexCoverToSetCoverKBW x)).any fun i ↦
      decide (0 < (vertexCoverToSetCoverKBW x).valueAt i),
    ?_, fun x ↦ ?_⟩ enc
  · refine anyWithInput (hA.comp computableInPolyTime_vertexCoverToSetCoverKBW) ?_
    have hval : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦ (vertexCoverToSetCoverKBW p.1).valueAt p.2)
        (encPair encVertexCoverInstance encNat) encNat := by
      unfold SetCoverKBWInst.valueAt
      have hvals := encSetCoverKBW_values_polyTime
        (computableInPolyTime_vertexCoverToSetCoverKBW.comp (fst encVertexCoverInstance encNat))
      exact listGetD_binary 0 hvals (snd _ _)
    exact binary_lt' (const 0) hval
  · rw [← sum_pos_iff_any_pos]
    obtain ⟨hfeas, hratio⟩ := happrox (vertexCoverToSetCoverKBW x)
      (vertexCoverToSetCoverKBW_always_feasible x)
    obtain ⟨hyes, hno⟩ := vertexCoverToSetCoverKBW_gap x
    constructor
    · intro hx
      have h1 : (1 : ℝ) ≤ ρ (vertexCoverToSetCoverKBW x) *
          ((vertexCoverToSetCoverKBW x).solValue (A (vertexCoverToSetCoverKBW x)) : ℝ) :=
        (hyes hx).trans hratio
      by_contra h0
      have h0' : (vertexCoverToSetCoverKBW x).solValue (A (vertexCoverToSetCoverKBW x)) = 0 := by
        change ∑ i ∈ (A (vertexCoverToSetCoverKBW x)).toFinset, _ = 0; omega
      rw [h0', Nat.cast_zero, mul_zero] at h1; linarith
    · intro hpos
      by_contra hnot
      have hle : ((vertexCoverToSetCoverKBW x).solValue (A (vertexCoverToSetCoverKBW x)) : ℝ) ≤
          (vertexCoverToSetCoverKBW x).opt := by
        let I := vertexCoverToSetCoverKBW x
        let C : Finset (Fin I.system.sets.length) :=
          Finset.univ.filter fun i : Fin I.system.sets.length ↦
            (i : ℕ) ∈ (A I).toFinset
        have hC_feas : IsSetCoverKBWFeasible I.system.ground.toFinset
            (fun i : Fin I.system.sets.length ↦ (I.system.sets[i]).toFinset)
            (fun i ↦ (I.weightAt i.1 : ℝ)) (I.budget : ℝ) C := by
          refine ⟨fun u hu ↦ ?_, ?_⟩
          · obtain ⟨i, hi, hui⟩ := hfeas.2.1 u (List.mem_toFinset.mp hu)
            exact ⟨i, hi, List.mem_toFinset.mpr hui⟩
          · have hsum_le : ∑ i ∈ C, I.weightAt i.1 ≤ ∑ i ∈ (A I).toFinset, I.weightAt i := by
              rw [← Finset.sum_image (f := I.weightAt) (fun _ _ _ _ h ↦ Fin.ext h)]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun z hz ↦ by obtain ⟨i, hi, rfl⟩ :=
                  Finset.mem_image.mp hz; exact (Finset.mem_filter.mp hi).2)
                (fun _ _ _ ↦ Nat.zero_le _)
            dsimp only
            exact_mod_cast hsum_le.trans hfeas.2.2
        have hval_eq : ∑ i ∈ C, (I.valueAt i.1 : ℝ) = (I.solValue (A I) : ℝ) := by
          rw [SetCoverKBWInst.solValue, Nat.cast_sum,
            ← Finset.sum_image (f := fun i ↦ (I.valueAt i : ℝ)) (fun _ _ _ _ h ↦ Fin.ext h)]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext z; simp only [C, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi, hiz⟩ ↦ hiz ▸ hi, fun hz ↦
            ⟨⟨z, hfeas.1 z (List.mem_toFinset.mp hz)⟩, hz, rfl⟩⟩
        exact hval_eq ▸ le_setCoverKBWOpt hC_feas
      have h0 : ((vertexCoverToSetCoverKBW x).solValue (A (vertexCoverToSetCoverKBW x)) : ℝ) ≤ 0 :=
        hle.trans (hno hnot)
      have hpos' : (0 : ℝ) <
          ((vertexCoverToSetCoverKBW x).solValue (A (vertexCoverToSetCoverKBW x)) : ℝ) := by
        exact_mod_cast hpos
      linarith

/-! ### Section 4: Corollaries `\label{hoa:dhs}` (`d`-`\hsmb`) & `\label{vc-no-poly-approx}` -/

/-- Trivial feasible `VCKnapsackInst` with optimal budgeted-weight value `0`. -/
@[expose] def trivialZeroVCKBW : VCKnapsackInst := ⟨⟨[0], []⟩, [0], [0], 0, 0⟩

/-- Always-feasible `0/1`-gap reduction from `VertexCover` to budgeted-weight `\vckmb`:
relabel each vertex `v` to `2 * v` (even) with weight `1` and value `0`, add isolated vertex `1`
(odd) with weight `n - k` and value `1`, and set budget `size = n`. -/
@[expose] def vertexCoverToVCKBW (x : VertexCoverInstance) : VCKnapsackInst :=
  let n := x.graph.distinctVertices.length
  let m := min n x.k
  if decide (m = x.k) then
    ⟨⟨1 :: x.graph.vertices.map (2 * ·),
      x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩,
      (n - m) :: List.replicate x.graph.vertices.length 1,
      1 :: List.replicate x.graph.vertices.length 0,
      n, 0⟩
  else trivialZeroVCKBW

private lemma vertexCoverToVCKBW_always_feasible (x : VertexCoverInstance) :
    ∃ L : List ℕ, (vertexCoverToVCKBW x).KBWFeasible L := by
  unfold vertexCoverToVCKBW; dsimp only
  split_ifs with hmk
  · refine ⟨x.graph.vertices.map (2 * ·),
      fun v hv ↦ List.mem_cons_of_mem 1 hv, fun u hu v hv huv ↦ ?_, ?_⟩
    · rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
      obtain ⟨huv_ne, he | he⟩ := huv
      · obtain ⟨e, _, h⟩ := List.mem_map.mp he
        exact Or.inl (List.mem_map.mpr ⟨e.1, by
          rcases List.mem_cons.mp hu with h1 | h2
          · exfalso; have := (Prod.mk.inj h).1; omega
          · obtain ⟨w, hw, hw2⟩ := List.mem_map.mp h2
            have : e.1 = w := by have := (Prod.mk.inj h).1; omega
            exact this ▸ hw, (Prod.mk.inj h).1⟩)
      · obtain ⟨e, _, h⟩ := List.mem_map.mp he
        exact Or.inr (List.mem_map.mpr ⟨e.1, by
          rcases List.mem_cons.mp hv with h1 | h2
          · exfalso; have := (Prod.mk.inj h).1; omega
          · obtain ⟨w, hw, hw2⟩ := List.mem_map.mp h2
            have : e.1 = w := by have := (Prod.mk.inj h).1; omega
            exact this ▸ hw, (Prod.mk.inj h).1⟩)
    · have hcard : (x.graph.vertices.map (2 * ·)).toFinset.card =
          x.graph.distinctVertices.length := by
        rw [show (x.graph.vertices.map (2 * ·)).toFinset =
          x.graph.vertices.toFinset.image (2 * ·) by
              ext z; simp,
          Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), x.graph.length_distinctVertices]
      have hsum : ∑ v ∈ (x.graph.vertices.map (2 * ·)).toFinset,
          (⟨⟨1 :: x.graph.vertices.map (2 * ·), x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩,
            (x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.k) ::
              List.replicate x.graph.vertices.length 1,
            1 :: List.replicate x.graph.vertices.length 0,
            x.graph.distinctVertices.length, 0⟩ : VCKnapsackInst).weightNat v =
          (x.graph.vertices.map (2 * ·)).toFinset.card := by
        trans ∑ _v ∈ (x.graph.vertices.map (2 * ·)).toFinset, 1
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [List.mem_toFinset] at hv
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
          have hne1 : (1 : ℕ) ≠ 2 * w := by omega
          have hidx_pos : 0 < (1 :: x.graph.vertices.map (2 * ·)).idxOf (2 * w) := by
            rw [List.idxOf_cons_ne _ hne1]; exact Nat.succ_pos _
          have hidx_lt : (1 :: x.graph.vertices.map (2 * ·)).idxOf (2 * w) - 1 <
              x.graph.vertices.length := by
            rw [List.idxOf_cons_ne _ hne1, Nat.succ_sub_one, ← List.length_map (2 * ·)]
            exact List.idxOf_lt_length_iff.mpr hv
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hidx_pos
          have hlt' : t < x.graph.vertices.length := by omega
          simp [VCKnapsackInst.weightNat_eq_getD, ht, hlt']
        · simp
      rw [hsum, hcard]
  · refine ⟨[], fun _ h ↦ by simp at h, fun u _ v _ huv ↦ ?_, by simp [trivialZeroVCKBW]⟩
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv; simp [trivialZeroVCKBW] at huv

private lemma vertexCoverToVCKBW_gap (x : VertexCoverInstance) :
    (x ∈ VertexCover → 1 ≤ (vertexCoverToVCKBW x).kbwOpt) ∧
      (x ∉ VertexCover → (vertexCoverToVCKBW x).kbwOpt ≤ 0) := by
  unfold vertexCoverToVCKBW; dsimp only
  split_ifs with hmk
  · have hmeq : min x.graph.distinctVertices.length x.k = x.k := of_decide_eq_true hmk
    have hkn : x.k ≤ x.graph.vertices.toFinset.card := by
      rw [← x.graph.length_distinctVertices]; omega
    let n := x.graph.distinctVertices.length
    let I : VCKnapsackInst :=
      ⟨⟨1 :: x.graph.vertices.map (2 * ·), x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩,
        (n - x.k) :: List.replicate x.graph.vertices.length 1,
        1 :: List.replicate x.graph.vertices.length 0, n, 0⟩
    rw [hmeq]
    have hwt_even : ∀ v ∈ x.graph.vertices, I.weightNat (2 * v) = 1 := fun v hv ↦ by
      have hne1 : (1 : ℕ) ≠ 2 * v := by omega
      have hv' : 2 * v ∈ x.graph.vertices.map (2 * ·) := List.mem_map.mpr ⟨v, hv, rfl⟩
      have hlt : (x.graph.vertices.map (2 * ·)).idxOf (2 * v) < x.graph.vertices.length := by
        rw [← List.length_map (2 * ·)]; exact List.idxOf_lt_length_iff.mpr hv'
      simp [I, VCKnapsackInst.weightNat_eq_getD, List.idxOf_cons_ne _ hne1, hlt]
    have hval_even : ∀ v ∈ x.graph.vertices, I.valueNat (2 * v) = 0 := fun v hv ↦ by
      have hne1 : (1 : ℕ) ≠ 2 * v := by omega
      have hv' : 2 * v ∈ x.graph.vertices.map (2 * ·) := List.mem_map.mpr ⟨v, hv, rfl⟩
      have hlt : (x.graph.vertices.map (2 * ·)).idxOf (2 * v) < x.graph.vertices.length := by
        rw [← List.length_map (2 * ·)]; exact List.idxOf_lt_length_iff.mpr hv'
      simp [I, VCKnapsackInst.valueNat_eq_getD, List.idxOf_cons_ne _ hne1, hlt]
    have hwt1 : I.weightNat 1 = n - x.k := by simp [I, VCKnapsackInst.weightNat_eq_getD]
    have hval1 : I.valueNat 1 = 1 := by simp [I, VCKnapsackInst.valueNat_eq_getD]
    constructor
    · intro hx
      obtain ⟨S, hSV, hScov, hScard⟩ := mem_VertexCover_iff.mp hx
      let T : Finset ℕ := insert 1 (S.image (2 * ·))
      have hTV : ∀ v ∈ T, v ∈ I.graph.vertices := fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact List.mem_cons_self
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv'
          exact List.mem_cons_of_mem 1 (List.mem_map.mpr ⟨w, hSV w hw, rfl⟩)
      let U : Finset {v // v ∈ I.graph.vertices} := T.subtype (· ∈ I.graph.vertices)
      have hUmap : U.map (.subtype _) = T :=
        (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hTV)
      have hUcov : I.graph.induced.IsVertexCover (U : Set {v // v ∈ I.graph.vertices}) := by
        intro u v huv
        change I.graph.toSimpleGraph.Adj u.1 v.1 at huv
        rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
        have hmem_even : ∀ {z : ℕ}, 2 * z ∈ I.graph.vertices → z ∈ x.graph.vertices := by
          intro z hz
          rcases List.mem_cons.mp hz with h | h
          · omega
          · obtain ⟨w, hw, hw2⟩ := List.mem_map.mp h; exact (show z = w by omega) ▸ hw
        rcases huv.2 with he | he
        · obtain ⟨⟨a, b⟩, hab, hpair⟩ := List.mem_map.mp he
          obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj hpair
          have ha : a ∈ x.graph.vertices := hmem_even (ha_eq ▸ u.2)
          have hb : b ∈ x.graph.vertices := hmem_even (hb_eq ▸ v.2)
          have hadj : x.graph.toSimpleGraph.Adj a b :=
            x.graph.toSimpleGraph_adj.mpr ⟨by omega, Or.inl hab⟩
          have h12 : 2 * a ∈ T ∨ 2 * b ∈ T := (hScov a ha b hb hadj).imp
            (fun h ↦ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, h, rfl⟩))
            (fun h ↦ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, h, rfl⟩))
          rw [ha_eq, hb_eq] at h12
          simpa [U, Finset.mem_subtype] using h12
        · obtain ⟨⟨a, b⟩, hab, hpair⟩ := List.mem_map.mp he
          obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj hpair
          have ha : a ∈ x.graph.vertices := hmem_even (ha_eq ▸ v.2)
          have hb : b ∈ x.graph.vertices := hmem_even (hb_eq ▸ u.2)
          have hadj : x.graph.toSimpleGraph.Adj a b :=
            x.graph.toSimpleGraph_adj.mpr ⟨by omega, Or.inl hab⟩
          have h12 : 2 * a ∈ T ∨ 2 * b ∈ T := (hScov a ha b hb hadj).imp
            (fun h ↦ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, h, rfl⟩))
            (fun h ↦ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, h, rfl⟩))
          rw [ha_eq, hb_eq] at h12
          simpa [U, Finset.mem_subtype] using h12.symm
      have hUwt : ∑ u ∈ U, (I.weightOf u : ℝ) ≤ (I.size : ℝ) := by
        have hsumT : ∑ v ∈ T, I.weightNat v = (n - x.k) + S.card := by
          have h1not : 1 ∉ S.image (2 * ·) := by
            intro h; obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h; omega
          rw [Finset.sum_insert h1not, hwt1,
            Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
          congr 1
          trans ∑ _w ∈ S, 1
          · exact Finset.sum_congr rfl fun w hw ↦ hwt_even w (hSV w hw)
          · simp
        have hUeq : ∑ u ∈ U, I.weightOf u = ∑ v ∈ T, I.weightNat v := by
          have := Finset.sum_map U (.subtype _) I.weightNat
          rw [hUmap] at this; exact this.symm
        have hle : (n - x.k) + S.card ≤ n := by
          rw [hScard]
          exact (Nat.sub_add_cancel
            (by rw [← x.graph.length_distinctVertices] at hkn; exact hkn)).le
        exact_mod_cast (show ∑ u ∈ U, I.weightOf u ≤ n by rw [hUeq, hsumT]; exact hle)
      have hUval : (1 : ℝ) ≤ ∑ u ∈ U, (I.valueOf u : ℝ) := by
        have h1U : (⟨1, List.mem_cons_self⟩ : {v // v ∈ I.graph.vertices}) ∈ U := by
          simp [U, T]
        have := Finset.single_le_sum (f := fun u : {v // v ∈ I.graph.vertices} ↦ (I.valueOf u : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) h1U
        simpa [VCKnapsackInst.valueOf_eq_valueNat, hval1] using this
      exact hUval.trans (le_vckbwOpt ⟨hUcov, hUwt⟩)
    · intro hnotVC
      obtain ⟨L₀, hL₀⟩ := vertexCoverToVCKBW_always_feasible x
      have hL₀' : I.KBWFeasible L₀ := by
        simpa [vertexCoverToVCKBW, hmk, hmeq, I, n] using hL₀
      have hfeas : ∃ U : Finset {v // v ∈ I.graph.vertices},
          IsVCKBWFeasible I.graph.induced (fun v ↦ (I.weightOf v : ℝ)) (I.size : ℝ) U := by
        let U := L₀.toFinset.subtype (· ∈ I.graph.vertices)
        have hUmap : U.map (.subtype _) = L₀.toFinset :=
          (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr fun v hv ↦
            hL₀'.1 v (List.mem_toFinset.mp hv))
        refine ⟨U, fun u v huv ↦ ?_, ?_⟩
        · simpa [U, Finset.mem_subtype] using hL₀'.2.1 u.1 u.2 v.1 v.2 huv
        · have hsum_w : ∑ u ∈ U, I.weightOf u = ∑ v ∈ L₀.toFinset, I.weightNat v := by
            rw [← hUmap, Finset.sum_map]; rfl
          dsimp only
          exact_mod_cast hsum_w.le.trans hL₀'.2.2
      refine vckbwOpt_le hfeas fun U hU ↦ ?_
      have h1not : (⟨1, List.mem_cons_self⟩ : {v // v ∈ I.graph.vertices}) ∉ U := by
        intro h1U
        let S : Finset ℕ := (U.erase ⟨1, List.mem_cons_self⟩).image fun u ↦ u.1 / 2
        have hSV : ∀ v ∈ S, v ∈ x.graph.vertices := fun v hv ↦ by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          have hu1 : u.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h)
          rcases List.mem_cons.mp u.2 with h | h
          · exact (hu1 h).elim
          · obtain ⟨w, hw, hw2⟩ := List.mem_map.mp h
            have : w = u.1 / 2 := by omega
            exact this ▸ hw
        have hScov : ∀ u ∈ x.graph.vertices, ∀ v ∈ x.graph.vertices,
            x.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S := by
          intro u hu v hv huv
          have hadj : I.graph.induced.Adj ⟨2 * u, List.mem_cons_of_mem 1 (List.mem_map.mpr ⟨u, hu,
            rfl⟩)⟩
              ⟨2 * v, List.mem_cons_of_mem 1 (List.mem_map.mpr ⟨v, hv, rfl⟩)⟩ := by
            change I.graph.toSimpleGraph.Adj (2 * u) (2 * v)
            rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv ⊢
            refine ⟨by omega, huv.2.imp (fun h ↦ List.mem_map.mpr ⟨(u, v), h, rfl⟩)
              (fun h ↦ List.mem_map.mpr ⟨(v, u), h, rfl⟩)⟩
          rcases hU.1 hadj with huU | hvU
          · exact Or.inl (Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr
              ⟨fun h ↦ by have := congrArg Subtype.val h; dsimp only at this; omega, huU⟩,
              by dsimp only; omega⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr
              ⟨fun h ↦ by have := congrArg Subtype.val h; dsimp only at this; omega, hvU⟩,
              by dsimp only; omega⟩)
        have hScard : S.card ≤ x.k := by
          have hcard_le : S.card ≤ (U.erase ⟨1, List.mem_cons_self⟩).card := Finset.card_image_le
          have hsum_U : ∑ u ∈ U, (I.weightOf u : ℝ) =
              ((n - x.k : ℕ) : ℝ) + ((U.erase ⟨1, List.mem_cons_self⟩).card : ℝ) := by
            rw [← Finset.add_sum_erase U _ h1U]
            congr 1
            trans ∑ _u ∈ U.erase ⟨1, List.mem_cons_self⟩, (1 : ℝ)
            · refine Finset.sum_congr rfl fun u hu ↦ ?_
              have hu1 : u.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h)
              rcases List.mem_cons.mp u.2 with h | h
              · exact (hu1 h).elim
              · obtain ⟨w, hw, hw2⟩ := List.mem_map.mp h
                change (I.weightNat u.1 : ℝ) = 1
                rw [← hw2, hwt_even w hw]; simp
            · simp
          have hwt_nat : (n - x.k) + (U.erase ⟨1, List.mem_cons_self⟩).card ≤ n := by
            have := hU.2; rw [hsum_U] at this; exact_mod_cast this
          omega
        exact hnotVC (mem_VertexCover_iff_exists_card_le.mpr ⟨hkn, S, hSV, hScov, hScard⟩)
      have hval0 : ∑ u ∈ U, (I.valueOf u : ℝ) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have hu1 : u.1 ≠ 1 := fun h ↦ h1not ((Subtype.ext h : u = ⟨1, List.mem_cons_self⟩) ▸ hu)
          rcases List.mem_cons.mp u.2 with h | h
          · exact (hu1 h).elim
          · obtain ⟨w, hw, hw2⟩ := List.mem_map.mp h
            change (I.valueNat u.1 : ℝ) = 0
            rw [← hw2, hval_even w hw]; simp
      exact hval0.le
  · have hlt : x.graph.vertices.toFinset.card < x.k := by
      have hne : min x.graph.distinctVertices.length x.k ≠ x.k := fun h ↦ hmk (decide_eq_true h)
      rw [← x.graph.length_distinctVertices]; omega
    refine ⟨fun h ↦ by have := (mem_VertexCover_iff_exists_card_le.mp h).1; omega, fun _ ↦ ?_⟩
    refine vckbwOpt_le ⟨∅, fun u v huv ↦ by
        change trivialZeroVCKBW.graph.toSimpleGraph.Adj u.1 v.1 at huv
        rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv; simp [trivialZeroVCKBW] at huv,
      by rw [Finset.sum_empty]; simp [trivialZeroVCKBW]⟩ fun U _ ↦ ?_
    have hval0 : ∑ u ∈ U, (trivialZeroVCKBW.valueOf u : ℝ) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by
        have hu0 : u.1 = 0 := by simpa [trivialZeroVCKBW] using u.2
        change (trivialZeroVCKBW.valueNat u.1 : ℝ) = 0
        rw [hu0]; simp [VCKnapsackInst.valueNat_eq_getD, trivialZeroVCKBW]
    exact hval0.le

private theorem computableInPolyTime_vertexCoverToVCKBW :
    ComputableInPolyTime vertexCoverToVCKBW encVertexCoverInstance encVCKnapsack := by
  have hV : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices)
      encVertexCoverInstance (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
      (encVertexCoverInstance_graph_polyTime id')
  have hn : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := (length_list encNat).comp hV
  have hm : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ min x.graph.distinctVertices.length x.k)
      encVertexCoverInstance encUnary :=
    binary_min_unary' hn (encVertexCoverInstance_k_polyTime id')
  have hcond : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ decide (min x.graph.distinctVertices.length x.k = x.k))
      encVertexCoverInstance encBool :=
    decide_eq' (unary_to_binary.comp hm) (encVertexCoverInstance_k_polyTime id')
  have hvlen : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.vertices.length)
      encVertexCoverInstance encUnary :=
    (length_list encNat).comp
      (encGraph_vertices_polyTime (encVertexCoverInstance_graph_polyTime id'))
  have hverts : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ 1 :: x.graph.vertices.map (2 * ·))
      encVertexCoverInstance (encList encNat) :=
    cons' (const 1) ((map (binary_mul' (const 2) id')).comp
      (encGraph_vertices_polyTime (encVertexCoverInstance_graph_polyTime id')))
  have hedges : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2))
      encVertexCoverInstance (encList (encPair encNat encNat)) :=
    (map ((binary_mul' (const 2) (fst encNat encNat)).prod
      (binary_mul' (const 2) (snd encNat encNat)))).comp
      (encGraph_edges_polyTime (encVertexCoverInstance_graph_polyTime id'))
  have hG : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (⟨1 :: x.graph.vertices.map (2 * ·), x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩ :
          Cslib.Complexity.Graph))
      encVertexCoverInstance encGraph := encGraph_mk_polyTime hverts hedges
  have hw : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.k) ::
          List.replicate x.graph.vertices.length 1)
      encVertexCoverInstance (encList encNat) :=
    cons' (unary_to_binary.comp (unary_sub' hn hm)) (replicate hvlen (const 1))
  have hv : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ 1 :: List.replicate x.graph.vertices.length 0)
      encVertexCoverInstance (encList encNat) :=
    cons' (const 1) (replicate hvlen (const 0))
  have hbody : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (⟨⟨1 :: x.graph.vertices.map (2 * ·), x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩,
          (x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.k) ::
            List.replicate x.graph.vertices.length 1,
          1 :: List.replicate x.graph.vertices.length 0,
          x.graph.distinctVertices.length, 0⟩ : VCKnapsackInst))
      encVertexCoverInstance encVCKnapsack :=
    encVCKnapsack_mk_polyTime hG hw hv (unary_to_binary.comp hn) (const 0)
  unfold vertexCoverToVCKBW
  exact hcond.ite' hbody (const trivialZeroVCKBW)

/-- **Corollary**: If `\vckmb` admits a polynomial-time
`ρ`-approximation algorithm on feasible instances (for any `ρ : VCKnapsackInst → ℝ`, including
every constant `ρ > 1`), then `P = NP`. -/
theorem P_eq_NP_of_vckbw_approx {ρ : VCKnapsackInst → ℝ}
    {A : VCKnapsackInst → List ℕ}
    (hA : ComputableInPolyTime A encVCKnapsack (encList encNat))
    (happrox : ∀ I, (∃ L, I.KBWFeasible L) →
      I.KBWFeasible (A I) ∧ I.kbwOpt ≤ ρ I * (I.solValue (A I) : ℝ)) :
    ∀ {γ : Type} (enc : γ ↪ List Bool), P enc = NP enc := by
  intro γ enc
  refine VertexCover_npComplete.P_eq_NP_of_mem_P ⟨fun x ↦
    (A (vertexCoverToVCKBW x)).any fun v ↦ decide (0 < (vertexCoverToVCKBW x).valueNat v),
    ?_, fun x ↦ ?_⟩ enc
  · refine anyWithInput (hA.comp computableInPolyTime_vertexCoverToVCKBW) ?_
    have hval : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦ (vertexCoverToVCKBW p.1).valueNat p.2)
        (encPair encVertexCoverInstance encNat) encNat := by
      rw [show (fun p : VertexCoverInstance × ℕ ↦ (vertexCoverToVCKBW p.1).valueNat p.2) =
          (fun p ↦ (vertexCoverToVCKBW p.1).values.getD
            ((vertexCoverToVCKBW p.1).graph.vertices.idxOf p.2) 0) from
        funext fun p ↦ (vertexCoverToVCKBW p.1).valueNat_eq_getD p.2]
      have hidx : ComputableInPolyTime
          (fun p : VertexCoverInstance × ℕ ↦ (vertexCoverToVCKBW p.1).graph.vertices.idxOf p.2)
          (encPair encVertexCoverInstance encNat) encUnary :=
        idxOfWithInput (encGraph_vertices_polyTime
          (encVCKnapsack_graph_polyTime (computableInPolyTime_vertexCoverToVCKBW.comp (fst _ _))))
          (snd _ _)
      exact listGetDWithInput
        (encVCKnapsack_values_polyTime (computableInPolyTime_vertexCoverToVCKBW.comp (fst _ _)))
        hidx 0
    exact binary_lt' (const 0) hval
  · rw [← sum_pos_iff_any_pos]
    obtain ⟨hfeas, hratio⟩ := happrox (vertexCoverToVCKBW x)
      (vertexCoverToVCKBW_always_feasible x)
    obtain ⟨hyes, hno⟩ := vertexCoverToVCKBW_gap x
    constructor
    · intro hx
      have h1 : (1 : ℝ) ≤ ρ (vertexCoverToVCKBW x) *
          ((vertexCoverToVCKBW x).solValue (A (vertexCoverToVCKBW x)) : ℝ) :=
        (hyes hx).trans hratio
      by_contra h0
      have h0' : (vertexCoverToVCKBW x).solValue (A (vertexCoverToVCKBW x)) = 0 := by
        change ∑ v ∈ (A (vertexCoverToVCKBW x)).toFinset, _ = 0; omega
      rw [h0', Nat.cast_zero, mul_zero] at h1; linarith
    · intro hpos
      by_contra hnot
      have hle : ((vertexCoverToVCKBW x).solValue (A (vertexCoverToVCKBW x)) : ℝ) ≤
          (vertexCoverToVCKBW x).kbwOpt := by
        let I := vertexCoverToVCKBW x
        let U := (A I).toFinset.subtype (· ∈ I.graph.vertices)
        have hUmap : U.map (.subtype _) = (A I).toFinset :=
          (Finset.subtype_map _).trans
            (Finset.filter_eq_self.mpr fun v hv ↦ hfeas.1 v (List.mem_toFinset.mp hv))
        have hUfeas : IsVCKBWFeasible I.graph.induced (fun v ↦ (I.weightOf v : ℝ))
          (I.size : ℝ) U := by
          refine ⟨fun u v huv ↦ ?_, ?_⟩
          · simpa [U, Finset.mem_subtype] using hfeas.2.1 u.1 u.2 v.1 v.2 huv
          · have hsum_w : ∑ u ∈ U, I.weightOf u = ∑ v ∈ (A I).toFinset, I.weightNat v := by
              rw [← hUmap, Finset.sum_map]; rfl
            dsimp only
            exact_mod_cast hsum_w.le.trans hfeas.2.2
        have hval_eq : ∑ u ∈ U, (I.valueOf u : ℝ) = (I.solValue (A I) : ℝ) := by
          have hsum_v : ∑ u ∈ U, I.valueOf u = I.solValue (A I) := by
            rw [VCKnapsackInst.solValue, ← hUmap, Finset.sum_map]; rfl
          exact_mod_cast hsum_v
        exact hval_eq ▸ le_vckbwOpt hUfeas
      have h0 : ((vertexCoverToVCKBW x).solValue (A (vertexCoverToVCKBW x)) : ℝ) ≤ 0 :=
        hle.trans (hno hnot)
      have hpos' : (0 : ℝ) < ((vertexCoverToVCKBW x).solValue (A (vertexCoverToVCKBW x)) : ℝ) := by
        exact_mod_cast hpos
      linarith

/-- Always-feasible `0/1`-gap reduction from `VertexCover` to `d`-`\hsmb` (`d ≥ 2`), viewing
every declared non-loop edge as a rank-`2` hyperedge. -/
@[expose] def vertexCoverToHittingSetKBW (x : VertexCoverInstance) : HittingSetKBWInst :=
  let I := vertexCoverToVCKBW x
  ⟨I.graph.vertices,
    (declaredNonLoopEdges I.graph).map fun e ↦ [e.1, e.2],
    I.weights, I.values, I.size⟩

private lemma vertexCoverToHittingSetKBW_rank (x : VertexCoverInstance) {d : ℕ} (hd : 2 ≤ d) :
    (vertexCoverToHittingSetKBW x).HasRank d := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  simpa using hd

private lemma vertexCoverToHittingSetKBW_feasible_iff (x : VertexCoverInstance) (L : List ℕ) :
    (vertexCoverToHittingSetKBW x).Feasible L ↔ (vertexCoverToVCKBW x).KBWFeasible L := by
  let I := vertexCoverToVCKBW x
  change ((∀ v ∈ L, v ∈ I.graph.vertices) ∧
      (∀ e ∈ (declaredNonLoopEdges I.graph).map fun e ↦ [e.1, e.2], ∃ z ∈ e, z ∈ L) ∧
      ∑ v ∈ L.toFinset, I.weightNat v ≤ I.size) ↔
    ((∀ v ∈ L, v ∈ I.graph.vertices) ∧
      (∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
        I.graph.toSimpleGraph.Adj u v → u ∈ L ∨ v ∈ L) ∧
      ∑ v ∈ L.toFinset, I.weightNat v ≤ I.size)
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h u hu v hv huv
    obtain ⟨huv_ne, he | he⟩ := I.graph.toSimpleGraph_adj.mp huv
    · obtain ⟨z, hz, hzL⟩ := h [u, v] (List.mem_map.mpr
        ⟨(u, v), mem_declaredNonLoopEdges.mpr ⟨he, hu, hv, huv_ne⟩, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl; exacts [Or.inl hzL, Or.inr hzL]
    · obtain ⟨z, hz, hzL⟩ := h [v, u] (List.mem_map.mpr
        ⟨(v, u), mem_declaredNonLoopEdges.mpr ⟨he, hv, hu, huv_ne.symm⟩, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl; exacts [Or.inr hzL, Or.inl hzL]
  · intro h e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    obtain ⟨hpE, hp1, hp2, hpne⟩ := mem_declaredNonLoopEdges.mp hp
    rcases h p.1 hp1 p.2 hp2 (I.graph.toSimpleGraph_adj.mpr ⟨hpne, Or.inl hpE⟩) with h1 | h2
    · exact ⟨p.1, by simp, h1⟩
    · exact ⟨p.2, by simp, h2⟩

private lemma vertexCoverToHittingSetKBW_opt_eq (x : VertexCoverInstance) :
    (vertexCoverToHittingSetKBW x).opt = (vertexCoverToVCKBW x).kbwOpt := by
  let I := vertexCoverToVCKBW x
  let H := vertexCoverToHittingSetKBW x
  have hfeasVC : ∃ U : Finset {v // v ∈ I.graph.vertices},
      IsVCKBWFeasible I.graph.induced (fun v ↦ (I.weightOf v : ℝ)) (I.size : ℝ) U := by
    obtain ⟨L₀, hL₀⟩ := vertexCoverToVCKBW_always_feasible x
    let U := L₀.toFinset.subtype (· ∈ I.graph.vertices)
    have hUmap : U.map (.subtype _) = L₀.toFinset :=
      (Finset.subtype_map _).trans
        (Finset.filter_eq_self.mpr fun v hv ↦ hL₀.1 v (List.mem_toFinset.mp hv))
    refine ⟨U, fun u v huv ↦ by simpa [U, Finset.mem_subtype] using hL₀.2.1 u.1 u.2 v.1 v.2 huv, ?_⟩
    have hsum_w : ∑ u ∈ U, I.weightOf u = ∑ v ∈ L₀.toFinset, I.weightNat v := by
      rw [← hUmap, Finset.sum_map]; rfl
    dsimp only
    exact_mod_cast hsum_w.le.trans hL₀.2.2
  have hlift : ∀ U : Finset {v // v ∈ I.graph.vertices},
      IsVCKBWFeasible I.graph.induced (fun v ↦ (I.weightOf v : ℝ)) (I.size : ℝ) U →
      ∃ J : Finset ℕ, IsHittingSetKBWFeasible I.graph.vertices.toFinset
        (fun i : Fin ((declaredNonLoopEdges I.graph).map fun e ↦ [e.1, e.2]).length ↦
          (((declaredNonLoopEdges I.graph).map fun e ↦ [e.1, e.2])[i]).toFinset)
        (fun v ↦ (I.weightNat v : ℝ)) (I.size : ℝ) J ∧
        ∑ v ∈ J, (I.valueNat v : ℝ) = ∑ u ∈ U, (I.valueOf u : ℝ) := by
    rintro U ⟨hUcov, hUwt⟩
    let J := U.map (.subtype _)
    refine ⟨J, ⟨fun v hv ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
        exact List.mem_toFinset.mpr u.2,
      fun i ↦ ?_, ?_⟩, ?_⟩
    · have hget := List.getElem_mem i.2
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hget
      obtain ⟨hpE, hp1, hp2, hpne⟩ := mem_declaredNonLoopEdges.mp hp
      have hadj : I.graph.induced.Adj ⟨p.1, hp1⟩ ⟨p.2, hp2⟩ :=
        I.graph.toSimpleGraph_adj.mpr ⟨hpne, Or.inl hpE⟩
      rcases hUcov hadj with h1 | h2
      · exact ⟨p.1, by simp [Fin.getElem_fin, ← hpe], Finset.mem_map_of_mem _ h1⟩
      · exact ⟨p.2, by simp [Fin.getElem_fin, ← hpe], Finset.mem_map_of_mem _ h2⟩
    · simpa [J, VCKnapsackInst.weightOf_eq_weightNat] using hUwt
    · simp [J, VCKnapsackInst.valueOf_eq_valueNat]
  have hdrop : ∀ J : Finset ℕ,
      IsHittingSetKBWFeasible I.graph.vertices.toFinset
        (fun i : Fin ((declaredNonLoopEdges I.graph).map fun e ↦ [e.1, e.2]).length ↦
          (((declaredNonLoopEdges I.graph).map fun e ↦ [e.1, e.2])[i]).toFinset)
        (fun v ↦ (I.weightNat v : ℝ)) (I.size : ℝ) J →
      ∃ U : Finset {v // v ∈ I.graph.vertices},
        IsVCKBWFeasible I.graph.induced (fun v ↦ (I.weightOf v : ℝ)) (I.size : ℝ) U ∧
        ∑ u ∈ U, (I.valueOf u : ℝ) = ∑ v ∈ J, (I.valueNat v : ℝ) := by
    rintro J ⟨hJsub, hJhit, hJwt⟩
    let U := J.subtype (· ∈ I.graph.vertices)
    have hUmap : U.map (.subtype _) = J :=
      (Finset.subtype_map _).trans
        (Finset.filter_eq_self.mpr fun v hv ↦ List.mem_toFinset.mp (hJsub hv))
    refine ⟨U, ⟨fun u v huv ↦ ?_, ?_⟩, ?_⟩
    · obtain ⟨huv_ne, he | he⟩ := I.graph.toSimpleGraph_adj.mp huv
      · have hmem : [u.1, v.1] ∈ (declaredNonLoopEdges I.graph).map fun e ↦ [e.1, e.2] :=
          List.mem_map.mpr ⟨(u.1, v.1), mem_declaredNonLoopEdges.mpr ⟨he, u.2, v.2, huv_ne⟩, rfl⟩
        obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmem
        obtain ⟨w, hw, hwJ⟩ := hJhit ⟨i, hi⟩
        simp only [Fin.getElem_fin] at hw; rw [hie, List.mem_toFinset] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact Or.inl (by simpa [U, Finset.mem_subtype] using hwJ)
        · exact Or.inr (by simpa [U, Finset.mem_subtype] using hwJ)
      · have hmem : [v.1, u.1] ∈ (declaredNonLoopEdges I.graph).map fun e ↦ [e.1, e.2] :=
          List.mem_map.mpr
            ⟨(v.1, u.1), mem_declaredNonLoopEdges.mpr ⟨he, v.2, u.2, huv_ne.symm⟩, rfl⟩
        obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmem
        obtain ⟨w, hw, hwJ⟩ := hJhit ⟨i, hi⟩
        simp only [Fin.getElem_fin] at hw; rw [hie, List.mem_toFinset] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact Or.inr (by simpa [U, Finset.mem_subtype] using hwJ)
        · exact Or.inl (by simpa [U, Finset.mem_subtype] using hwJ)
    · have hsum_w : ∑ u ∈ U, (I.weightOf u : ℝ) = ∑ v ∈ J, (I.weightNat v : ℝ) := by
        rw [← hUmap, Finset.sum_map]; rfl
      exact hsum_w.symm ▸ hJwt
    · rw [← hUmap, Finset.sum_map]; rfl
  obtain ⟨U₀, hU₀⟩ := hfeasVC
  obtain ⟨J₀, hJ₀, _⟩ := hlift U₀ hU₀
  change hittingSetKBWOpt I.graph.vertices.toFinset
      (fun i : Fin ((declaredNonLoopEdges I.graph).map fun e ↦ [e.1, e.2]).length ↦
        (((declaredNonLoopEdges I.graph).map fun e ↦ [e.1, e.2])[i]).toFinset)
      (fun v ↦ (I.weightNat v : ℝ)) (fun v ↦ (I.valueNat v : ℝ)) (I.size : ℝ) =
    vckbwOpt I.graph.induced (fun v ↦ (I.weightOf v : ℝ)) (fun v ↦ (I.valueOf v : ℝ)) (I.size : ℝ)
  refine le_antisymm ?_ ?_
  · refine hittingSetKBWOpt_le ⟨J₀, hJ₀⟩ fun J hJ ↦ ?_
    obtain ⟨U, hU, hval⟩ := hdrop J hJ
    exact hval ▸ le_vckbwOpt hU
  · refine vckbwOpt_le ⟨U₀, hU₀⟩ fun U hU ↦ ?_
    obtain ⟨J, hJ, hval⟩ := hlift U hU
    exact hval ▸ le_hittingSetKBWOpt hJ

/-- **Corollary**: For every `d ≥ 2`, if `d`-`\hsmb` admits a polynomial-time
`ρ`-approximation algorithm on rank-`≤ d` feasible instances (for any `ρ : HittingSetKBWInst → ℝ`),
then `P = NP`. -/
theorem P_eq_NP_of_hittingSetKBW_approx {d : ℕ} (hd : 2 ≤ d)
    {ρ : HittingSetKBWInst → ℝ}
    {A : HittingSetKBWInst → List ℕ}
    (hA : ComputableInPolyTime A encHittingSetKBW (encList encNat))
    (happrox : ∀ I, I.HasRank d → (∃ L, I.Feasible L) →
      I.Feasible (A I) ∧ I.opt ≤ ρ I * (I.solValue (A I) : ℝ)) :
    ∀ {γ : Type} (enc : γ ↪ List Bool), P enc = NP enc := by
  have hred : ComputableInPolyTime vertexCoverToHittingSetKBW
      encVertexCoverInstance encHittingSetKBW := by
    have hI := computableInPolyTime_vertexCoverToVCKBW
    have hG := encVCKnapsack_graph_polyTime hI
    have hE := computableInPolyTime_declaredNonLoopEdges.comp hG
    have hhyp : ComputableInPolyTime
        (fun x : VertexCoverInstance ↦
          (declaredNonLoopEdges (vertexCoverToVCKBW x).graph).map fun e ↦ [e.1, e.2])
        encVertexCoverInstance (encList (encList encNat)) := by
      have hpair : ComputableInPolyTime (fun e : ℕ × ℕ ↦ [e.1, e.2])
          (encPair encNat encNat) (encList encNat) :=
        (cons _).comp
          ((fst encNat encNat).prod ((cons _).comp ((snd encNat encNat).prod (const []))))
      exact (map hpair).comp hE
    exact encHittingSetKBW_mk_polyTime (encGraph_vertices_polyTime hG) hhyp
      (encVCKnapsack_weights_polyTime hI) (encVCKnapsack_values_polyTime hI)
      (encVCKnapsack_size_polyTime hI)
  intro γ enc
  refine VertexCover_npComplete.P_eq_NP_of_mem_P ⟨fun x ↦
    (A (vertexCoverToHittingSetKBW x)).any fun v ↦
      decide (0 < (vertexCoverToHittingSetKBW x).valueAt v),
    ?_, fun x ↦ ?_⟩ enc
  · refine anyWithInput (hA.comp hred) ?_
    have hval : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦ (vertexCoverToHittingSetKBW p.1).valueAt p.2)
        (encPair encVertexCoverInstance encNat) encNat := by
      unfold HittingSetKBWInst.valueAt
      have hidx : ComputableInPolyTime
          (fun p : VertexCoverInstance × ℕ ↦ (vertexCoverToHittingSetKBW p.1).ground.idxOf p.2)
          (encPair encVertexCoverInstance encNat) encUnary :=
        idxOfWithInput (encHittingSetKBW_ground_polyTime (hred.comp (fst _ _))) (snd _ _)
      exact listGetDWithInput (encHittingSetKBW_values_polyTime (hred.comp (fst _ _))) hidx 0
    exact binary_lt' (const 0) hval
  · rw [← sum_pos_iff_any_pos]
    obtain ⟨L₀, hL₀⟩ := vertexCoverToVCKBW_always_feasible x
    obtain ⟨hfeas, hratio⟩ := happrox (vertexCoverToHittingSetKBW x)
      (vertexCoverToHittingSetKBW_rank x hd)
      ⟨L₀, (vertexCoverToHittingSetKBW_feasible_iff x L₀).mpr hL₀⟩
    have hfeas' : (vertexCoverToVCKBW x).KBWFeasible (A (vertexCoverToHittingSetKBW x)) :=
      (vertexCoverToHittingSetKBW_feasible_iff x _).mp hfeas
    have hopt_eq := vertexCoverToHittingSetKBW_opt_eq x
    obtain ⟨hyes, hno⟩ := vertexCoverToVCKBW_gap x
    constructor
    · intro hx
      have h1 : (1 : ℝ) ≤ ρ (vertexCoverToHittingSetKBW x) *
          ((vertexCoverToHittingSetKBW x).solValue (A (vertexCoverToHittingSetKBW x)) : ℝ) :=
        ((hyes hx).trans_eq hopt_eq.symm).trans hratio
      by_contra h0
      have h0' : (vertexCoverToHittingSetKBW x).solValue (A (vertexCoverToHittingSetKBW x)) =
        0 := by
        change ∑ v ∈ (A (vertexCoverToHittingSetKBW x)).toFinset, _ = 0; omega
      rw [h0', Nat.cast_zero, mul_zero] at h1; linarith
    · intro hpos
      by_contra hnot
      have hle : ((vertexCoverToHittingSetKBW x).solValue (A (vertexCoverToHittingSetKBW x)) : ℝ) ≤
          (vertexCoverToVCKBW x).kbwOpt := by
        let I := vertexCoverToVCKBW x
        let L := A (vertexCoverToHittingSetKBW x)
        let U := L.toFinset.subtype (· ∈ I.graph.vertices)
        have hUmap : U.map (.subtype _) = L.toFinset :=
          (Finset.subtype_map _).trans
            (Finset.filter_eq_self.mpr fun v hv ↦ hfeas'.1 v (List.mem_toFinset.mp hv))
        have hUfeas : IsVCKBWFeasible I.graph.induced (fun v ↦ (I.weightOf v : ℝ))
          (I.size : ℝ) U := by
          refine ⟨fun u v huv ↦ ?_, ?_⟩
          · simpa [U, Finset.mem_subtype] using hfeas'.2.1 u.1 u.2 v.1 v.2 huv
          · have hsum_w : ∑ u ∈ U, I.weightOf u = ∑ v ∈ L.toFinset, I.weightNat v := by
              rw [← hUmap, Finset.sum_map]; rfl
            dsimp only
            exact_mod_cast hsum_w.le.trans hfeas'.2.2
        have hval_eq : ∑ u ∈ U, (I.valueOf u : ℝ) =
            ((vertexCoverToHittingSetKBW x).solValue L : ℝ) := by
          have hsum_v : ∑ u ∈ U, I.valueOf u = (vertexCoverToHittingSetKBW x).solValue L := by
            rw [HittingSetKBWInst.solValue, ← hUmap, Finset.sum_map]; rfl
          exact_mod_cast hsum_v
        exact hval_eq ▸ le_vckbwOpt hUfeas
      have h0 : ((vertexCoverToHittingSetKBW x).solValue (A (vertexCoverToHittingSetKBW x)) : ℝ) ≤
        0 :=
        hle.trans (hno hnot)
      have hpos' : (0 : ℝ) <
          ((vertexCoverToHittingSetKBW x).solValue (A (vertexCoverToHittingSetKBW x)) : ℝ) := by
        exact_mod_cast hpos
      linarith

end Papers.arxiv_2406_01057
