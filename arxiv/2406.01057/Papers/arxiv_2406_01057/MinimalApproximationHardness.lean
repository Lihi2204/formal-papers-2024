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
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Papers.arxiv_2406_01057.ApproximationHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Hardness of Approximation for Minimal Vertex Cover Knapsack

Formalization of Theorem `\label{minimalvcknapssackhoa}` (Section 4, lines 1157–1162) of Dey,
Hota, Kolay, and Singh, *Knapsack with Vertex Cover, Set Cover, and Hitting Set*
(`arXiv:2406.01057`).

Both the budgeted-weight (`\minimalvcknapsack` maximizing value under a weight budget) and
target-value (`\minimalvcknapsack` minimizing weight under a value target) variants are shown to
admit no polynomial-time `ρ`-approximation algorithm for any `ρ : VCKnapsackInst → ℝ` (with
`0 ≤ ρ I`), unless `P = NP`, using always-feasible `0/1`-gap reductions from `VertexCover` and
`MaxMinimalVertexCover` respectively.

## Main definitions

* `vertexCoverToMinimalVCKBW`: always-feasible `0/1`-gap reduction from `VertexCover` to
  budgeted-weight `\minimalvcknapsack`.
* `maxMinimalVCToMinimalVCKTV`: always-feasible `0/1`-gap reduction from `MaxMinimalVertexCover`
  to target-value `\minimalvcknapsack`.

## Main results

* `P_eq_NP_of_minimalVCKBW_approx`: Theorem `\label{minimalvcknapssackhoa}` (budgeted weight).
* `P_eq_NP_of_minimalVCKTV_approx`: Theorem `\label{minimalvcknapssackhoa}` (target value).
-/

public section

namespace Papers.arxiv_2406_01057

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Trivial feasible `VCKnapsackInst` with optimal budgeted-weight minimal-VC value `0`. -/
@[expose] def trivialZeroMinimalVCK : VCKnapsackInst := ⟨⟨[0], []⟩, [0], [0], 0, 0⟩

/-- Trivial feasible `VCKnapsackInst` (single edge) with optimal target-value minimal-VC weight
`1`. -/
@[expose] def trivialOneVCKTV : VCKnapsackInst := ⟨⟨[0, 1], [(0, 1)]⟩, [1, 1], [1, 1], 0, 1⟩

private lemma sum_pos_iff_any_pos_min {α : Type*} (L : List α) (f : α → ℕ) [DecidableEq α] :
    (0 < ∑ x ∈ L.toFinset, f x) ↔ L.any (fun x ↦ decide (0 < f x)) = true := by
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _), List.any_eq_true]
  simp only [List.mem_toFinset, decide_eq_true_eq]

private lemma sum_eq_zero_iff_all_zero_min {α : Type*} (L : List α) (f : α → ℕ) [DecidableEq α] :
    (∑ x ∈ L.toFinset, f x = 0) ↔ L.all (fun x ↦ decide (f x = 0)) = true := by
  rw [Finset.sum_eq_zero_iff, List.all_eq_true]
  simp only [List.mem_toFinset, decide_eq_true_eq]

/-- Always-feasible `0/1`-gap reduction from `VertexCover` to budgeted-weight `\minimalvcknapsack`:
relabel `v ∈ V` to `2 * v` (weight `1`, value `0`), add disjoint edge `(1, 3)` with
`w(1) = n - k, α(1) = 1`, `w(3) = 0, α(3) = 0`, and budget `size = n`. -/
@[expose] def vertexCoverToMinimalVCKBW (x : VertexCoverInstance) : VCKnapsackInst :=
  let n := x.graph.distinctVertices.length
  let m := min n x.k
  if decide (m = x.k) then
    ⟨⟨1 :: 3 :: x.graph.vertices.map (2 * ·),
      (1, 3) :: x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩,
      (n - m) :: 0 :: List.replicate x.graph.vertices.length 1,
      1 :: 0 :: List.replicate x.graph.vertices.length 0,
      n, 0⟩
  else trivialZeroMinimalVCK

/-- Always-feasible `0/1`-gap reduction from `MaxMinimalVertexCover` to target-value
`\minimalvcknapsack`: relabel `v ∈ V` to `2 * v` (weight `0`, value `1`), add disjoint edge
`(1, 3)` with `w(1) = 1, α(1) = k`, `w(3) = 0, α(3) = 0`, and target `d = k`. When `k > |V|`,
return the feasible `OPT = 1` gadget `trivialOneVCKTV`. -/
@[expose] def maxMinimalVCToMinimalVCKTV (x : VertexCoverInstance) : VCKnapsackInst :=
  let n := x.graph.distinctVertices.length
  let m := min n x.k
  if decide (m = x.k) then
    ⟨⟨1 :: 3 :: x.graph.vertices.map (2 * ·),
      (1, 3) :: x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩,
      1 :: 0 :: List.replicate x.graph.vertices.length 0,
      m :: 0 :: List.replicate x.graph.vertices.length 1,
      0, m⟩
  else trivialOneVCKTV

private lemma graph_disjoint_edge_adj {G : Cslib.Complexity.Graph} {u v : ℕ} :
    (⟨1 :: 3 :: G.vertices.map (2 * ·),
        (1, 3) :: G.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩ :
        Cslib.Complexity.Graph).toSimpleGraph.Adj u v ↔
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
        (∃ a b, u = 2 * a ∧ v = 2 * b ∧ G.toSimpleGraph.Adj a b) := by
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [List.mem_cons, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, (⟨rfl, rfl⟩ | ⟨⟨a, b⟩, hab, rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨⟨a, b⟩, hab, rfl, rfl⟩)⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨a, b, rfl, rfl, G.toSimpleGraph_adj.mpr ⟨by omega, Or.inl hab⟩⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨b, a, rfl, rfl, G.toSimpleGraph_adj.mpr ⟨by omega, Or.inr hab⟩⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩)
    · exact ⟨by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · obtain ⟨hne, h | h⟩ := G.toSimpleGraph_adj.mp hab
      · exact ⟨by omega, Or.inl (Or.inr ⟨(a, b), h, rfl, rfl⟩)⟩
      · exact ⟨by omega, Or.inr (Or.inr ⟨(b, a), h, rfl, rfl⟩)⟩

private lemma minimalVC_disjoint_edge_lift {G : Cslib.Complexity.Graph}
    {M : Finset {v // v ∈ G.vertices}}
    (hM : IsMinimalVertexCover G.induced (M : Set {v // v ∈ G.vertices})) (c : ℕ)
    (hc : c = 1 ∨ c = 3) :
    let H : Cslib.Complexity.Graph :=
      ⟨1 :: 3 :: G.vertices.map (2 * ·), (1, 3) :: G.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩
    let U : Finset {v // v ∈ H.vertices} :=
      insert ⟨c, by rcases hc with rfl | rfl <;> simp [H]⟩
        (M.image fun v ↦ ⟨2 * v.1, List.mem_cons_of_mem 1 (List.mem_cons_of_mem 3
          (List.mem_map.mpr ⟨v.1, v.2, rfl⟩))⟩)
    IsMinimalVertexCover H.induced (U : Set {v // v ∈ H.vertices}) := by
  intro H U
  obtain ⟨hMcov, hMpriv⟩ := isMinimalVertexCover_iff_exists_adj_notMem.mp hM
  rw [isMinimalVertexCover_iff_exists_adj_notMem]
  refine ⟨fun u v huv ↦ ?_, fun u hu ↦ ?_⟩
  · change H.toSimpleGraph.Adj u.1 v.1 at huv
    rw [graph_disjoint_edge_adj] at huv
    rcases huv with ⟨hu1, hv3⟩ | ⟨hu3, hv1⟩ | ⟨a, b, ha, hb, hab⟩
    · rcases hc with rfl | rfl
      · exact Or.inl (Finset.mem_coe.mpr (by convert Finset.mem_insert_self _ _))
      · exact Or.inr (Finset.mem_coe.mpr (by convert Finset.mem_insert_self _ _))
    · rcases hc with rfl | rfl
      · exact Or.inr (Finset.mem_coe.mpr (by convert Finset.mem_insert_self _ _))
      · exact Or.inl (Finset.mem_coe.mpr (by convert Finset.mem_insert_self _ _))
    · have haV : a ∈ G.vertices := by
        rcases List.mem_cons.mp u.2 with h | h; · omega
        rcases List.mem_cons.mp h with h | h; · omega
        obtain ⟨w, hw, hw2⟩ := List.mem_map.mp h; exact (show a = w by omega) ▸ hw
      have hbV : b ∈ G.vertices := by
        rcases List.mem_cons.mp v.2 with h | h; · omega
        rcases List.mem_cons.mp h with h | h; · omega
        obtain ⟨w, hw, hw2⟩ := List.mem_map.mp h; exact (show b = w by omega) ▸ hw
      rcases @hMcov ⟨a, haV⟩ ⟨b, hbV⟩ hab with h | h
      · refine Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨a, haV⟩, h, Subtype.ext ha.symm⟩)))
      · refine Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨b, hbV⟩, h, Subtype.ext hb.symm⟩)))
  · rw [Finset.mem_coe] at hu
    rcases Finset.mem_insert.mp hu with rfl | huM
    · rcases hc with rfl | rfl
      · refine ⟨⟨3, by simp [H]⟩, graph_disjoint_edge_adj.mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
        intro h3; rw [Finset.mem_coe] at h3
        rcases Finset.mem_insert.mp h3 with h | h
        · have := congrArg Subtype.val h; dsimp only at this; omega
        · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h
          have := congrArg Subtype.val hw; dsimp only at this; omega
      · refine ⟨⟨1, by simp [H]⟩, graph_disjoint_edge_adj.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
        intro h1; rw [Finset.mem_coe] at h1
        rcases Finset.mem_insert.mp h1 with h | h
        · have := congrArg Subtype.val h; dsimp only at this; omega
        · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h
          have := congrArg Subtype.val hw; dsimp only at this; omega
    · obtain ⟨v, hvM, rfl⟩ := Finset.mem_image.mp huM
      obtain ⟨w, hvw, hwM⟩ := hMpriv v hvM
      refine ⟨⟨2 * w.1, List.mem_cons_of_mem 1 (List.mem_cons_of_mem 3
          (List.mem_map.mpr ⟨w.1, w.2, rfl⟩))⟩,
        graph_disjoint_edge_adj.mpr (Or.inr (Or.inr ⟨v.1, w.1, rfl, rfl, hvw⟩)), ?_⟩
      intro hwU; rw [Finset.mem_coe] at hwU
      rcases Finset.mem_insert.mp hwU with h | h
      · have := congrArg Subtype.val h; dsimp only at this; rcases hc with rfl | rfl <;> omega
      · obtain ⟨w', hw'M, hw'eq⟩ := Finset.mem_image.mp h
        have : w' = w := Subtype.ext (by
          have := congrArg Subtype.val hw'eq; dsimp only at this; omega)
        exact hwM (this ▸ hw'M)

private lemma vertexCoverToMinimalVCKBW_always_feasible (x : VertexCoverInstance) :
    ∃ L : List ℕ, (vertexCoverToMinimalVCKBW x).MinimalKBWFeasible L := by
  unfold vertexCoverToMinimalVCKBW; dsimp only
  split_ifs with hmk
  · obtain ⟨M, _, hM⟩ := exists_finset_isMinimalVertexCover_subset
      (G := x.graph.induced) (U := Finset.univ) (by simp)
    let H : Cslib.Complexity.Graph :=
      ⟨1 :: 3 :: x.graph.vertices.map (2 * ·),
        (1, 3) :: x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩
    let fLift : {v // v ∈ x.graph.vertices} → {v // v ∈ H.vertices} :=
      fun v ↦ ⟨2 * v.1, List.mem_cons_of_mem 1 (List.mem_cons_of_mem 3
        (List.mem_map.mpr ⟨v.1, v.2, rfl⟩))⟩
    let U : Finset {v // v ∈ H.vertices} := insert ⟨3, by simp [H]⟩ (M.image fLift)
    have hUmin := minimalVC_disjoint_edge_lift hM 3 (Or.inr rfl)
    obtain ⟨hUcov, hUpriv⟩ := isMinimalVertexCover_iff_exists_adj_notMem.mp hUmin
    let L := (U.map (.subtype _)).toList
    have hLset : L.toFinset = U.map (.subtype _) := Finset.toList_toFinset _
    refine ⟨L, ⟨fun v hv ↦ by
        rw [← List.mem_toFinset, hLset] at hv
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2,
      fun u hu v hv huv ↦ by
        rcases @hUcov ⟨u, hu⟩ ⟨v, hv⟩ huv with h | h
        · exact Or.inl (List.mem_toFinset.mp (hLset ▸ Finset.mem_map_of_mem _ h))
        · exact Or.inr (List.mem_toFinset.mp (hLset ▸ Finset.mem_map_of_mem _ h)), ?_⟩,
      fun u hu ↦ by
        rw [← List.mem_toFinset, hLset] at hu
        obtain ⟨u', hu'U, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨v', huv', hv'U⟩ := hUpriv u' hu'U
        exact ⟨v'.1, v'.2, huv', fun hv'L ↦ hv'U (by
          rw [← List.mem_toFinset, hLset, Finset.mem_map] at hv'L
          obtain ⟨w, hwU, hwv⟩ := hv'L; exact (Subtype.ext hwv) ▸ hwU)⟩⟩
    rw [hLset]
    let I : VCKnapsackInst :=
      ⟨H, (x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.k) ::
        0 :: List.replicate x.graph.vertices.length 1,
        1 :: 0 :: List.replicate x.graph.vertices.length 0,
        x.graph.distinctVertices.length, 0⟩
    have hwt : ∑ v ∈ U.map (.subtype _), I.weightNat v ≤ x.graph.distinctVertices.length := by
      rw [Finset.sum_map]
      have h3not : (⟨3, by simp [H]⟩ : {v // v ∈ H.vertices}) ∉ M.image fLift := by
        intro h; obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h
        have := congrArg Subtype.val hw; dsimp only [fLift] at this; omega
      rw [Finset.sum_insert h3not]
      have hw3 : I.weightNat 3 = 0 := by simp [I, H, VCKnapsackInst.weightNat_eq_getD]
      dsimp only [Function.Embedding.subtype_apply]
      rw [hw3, Nat.zero_add, Finset.sum_image (fun a _ b _ h ↦ Subtype.ext (by
        have := congrArg Subtype.val h; dsimp only [fLift] at this; omega))]
      have hsumM : ∑ v ∈ M, I.weightNat (fLift v).1 = M.card := by
        trans ∑ _v ∈ M, 1
        · refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hv' : 2 * v.1 ∈ x.graph.vertices.map (2 * ·) := List.mem_map.mpr ⟨v.1, v.2, rfl⟩
          have hlt : (x.graph.vertices.map (2 * ·)).idxOf (2 * v.1) < x.graph.vertices.length := by
            rw [← List.length_map (2 * ·)]; exact List.idxOf_lt_length_iff.mpr hv'
          simp [fLift, I, H, VCKnapsackInst.weightNat_eq_getD,
            List.idxOf_cons_ne _ (by omega : 1 ≠ 2 * v.1),
            List.idxOf_cons_ne _ (by omega : 3 ≠ 2 * v.1), hlt]
        · simp
      rw [hsumM, x.graph.length_distinctVertices, ← x.graph.card_vertexSubtype]
      exact Finset.card_le_univ M
    exact hwt
  · refine ⟨[], ⟨fun _ h ↦ by simp at h, fun u _ v _ huv ↦ ?_, by simp [trivialZeroMinimalVCK]⟩,
      fun _ h ↦ by simp at h⟩
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv; simp [trivialZeroMinimalVCK] at huv

private lemma vertexCoverToMinimalVCKBW_gap (x : VertexCoverInstance) :
    (x ∈ VertexCover → 1 ≤ (vertexCoverToMinimalVCKBW x).minimalKBWOpt) ∧
      (x ∉ VertexCover → (vertexCoverToMinimalVCKBW x).minimalKBWOpt ≤ 0) := by
  unfold vertexCoverToMinimalVCKBW; dsimp only
  split_ifs with hmk
  · have hmeq : min x.graph.distinctVertices.length x.k = x.k := of_decide_eq_true hmk
    have hkn : x.k ≤ x.graph.vertices.toFinset.card := by
      rw [← x.graph.length_distinctVertices]; omega
    let n := x.graph.distinctVertices.length
    let H : Cslib.Complexity.Graph :=
      ⟨1 :: 3 :: x.graph.vertices.map (2 * ·),
        (1, 3) :: x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩
    let I : VCKnapsackInst :=
      ⟨H, (n - x.k) :: 0 :: List.replicate x.graph.vertices.length 1,
        1 :: 0 :: List.replicate x.graph.vertices.length 0, n, 0⟩
    rw [hmeq]
    have hwt_even : ∀ v ∈ x.graph.vertices, I.weightNat (2 * v) = 1 := fun v hv ↦ by
      have hv' : 2 * v ∈ x.graph.vertices.map (2 * ·) := List.mem_map.mpr ⟨v, hv, rfl⟩
      have hlt : (x.graph.vertices.map (2 * ·)).idxOf (2 * v) < x.graph.vertices.length := by
        rw [← List.length_map (2 * ·)]; exact List.idxOf_lt_length_iff.mpr hv'
      simp [I, H, VCKnapsackInst.weightNat_eq_getD, List.idxOf_cons_ne _ (by omega : 1 ≠ 2 * v),
        List.idxOf_cons_ne _ (by omega : 3 ≠ 2 * v), hlt]
    have hval_even : ∀ v ∈ x.graph.vertices, I.valueNat (2 * v) = 0 := fun v hv ↦ by
      have hv' : 2 * v ∈ x.graph.vertices.map (2 * ·) := List.mem_map.mpr ⟨v, hv, rfl⟩
      have hlt : (x.graph.vertices.map (2 * ·)).idxOf (2 * v) < x.graph.vertices.length := by
        rw [← List.length_map (2 * ·)]; exact List.idxOf_lt_length_iff.mpr hv'
      simp [I, H, VCKnapsackInst.valueNat_eq_getD, List.idxOf_cons_ne _ (by omega : 1 ≠ 2 * v),
        List.idxOf_cons_ne _ (by omega : 3 ≠ 2 * v), hlt]
    have hwt1 : I.weightNat 1 = n - x.k := by simp [I, H, VCKnapsackInst.weightNat_eq_getD]
    have hval1 : I.valueNat 1 = 1 := by simp [I, H, VCKnapsackInst.valueNat_eq_getD]
    have hval3 : I.valueNat 3 = 0 := by simp [I, H, VCKnapsackInst.valueNat_eq_getD]
    constructor
    · intro hx
      obtain ⟨S, hSV, hScov, hScard⟩ := mem_VertexCover_iff.mp hx
      let Ssub : Finset {v // v ∈ x.graph.vertices} := S.subtype (· ∈ x.graph.vertices)
      have hSsub_cov : x.graph.induced.IsVertexCover (Ssub : Set {v // v ∈ x.graph.vertices}) :=
        fun u v huv ↦ by simpa [Ssub, Finset.mem_subtype] using hScov u.1 u.2 v.1 v.2 huv
      obtain ⟨M, hMS, hMmin⟩ := exists_finset_isMinimalVertexCover_subset hSsub_cov
      have hMcard : M.card ≤ x.k := by
        have h1 := Finset.card_le_card hMS
        have hmap : Ssub.map (.subtype _) = S :=
          (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hSV)
        have hScard_sub : Ssub.card = S.card := by rw [← Finset.card_map (.subtype _), hmap]
        omega
      let fLift : {v // v ∈ x.graph.vertices} → {v // v ∈ H.vertices} :=
        fun v ↦ ⟨2 * v.1, List.mem_cons_of_mem 1 (List.mem_cons_of_mem 3
          (List.mem_map.mpr ⟨v.1, v.2, rfl⟩))⟩
      let U : Finset {v // v ∈ H.vertices} := insert ⟨1, by simp [H]⟩ (M.image fLift)
      have hUmin := minimalVC_disjoint_edge_lift hMmin 1 (Or.inl rfl)
      have hUwt : ∑ u ∈ U, (I.weightOf u : ℝ) ≤ (I.size : ℝ) := by
        have h1not : (⟨1, by simp [H]⟩ : {v // v ∈ H.vertices}) ∉ M.image fLift := by
          intro h; obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h
          have := congrArg Subtype.val hw; dsimp only [fLift] at this; omega
        rw [Finset.sum_insert h1not, Finset.sum_image (fun a _ b _ h ↦ Subtype.ext (by
          have := congrArg Subtype.val h; dsimp only [fLift] at this; omega))]
        have hsumM : ∑ v ∈ M, (I.weightOf (fLift v) : ℝ) = (M.card : ℝ) := by
          trans ∑ _v ∈ M, (1 : ℝ)
          · exact Finset.sum_congr rfl fun v _ ↦ by
              simp [fLift, VCKnapsackInst.weightOf_eq_weightNat, hwt_even v.1 v.2]
          · simp
        rw [hsumM, VCKnapsackInst.weightOf_eq_weightNat, hwt1]
        have hle : (n - x.k) + M.card ≤ n := by
          have := Nat.sub_add_cancel (show x.k ≤ n by
            simpa [n, x.graph.length_distinctVertices] using hkn)
          omega
        exact_mod_cast hle
      have hUval : (1 : ℝ) ≤ ∑ u ∈ U, (I.valueOf u : ℝ) := by
        have := Finset.single_le_sum (f := fun u : {v // v ∈ H.vertices} ↦ (I.valueOf u : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _)
          (Finset.mem_insert_self ⟨1, by simp [H]⟩ (M.image fLift))
        simpa [VCKnapsackInst.valueOf_eq_valueNat, hval1] using this
      exact hUval.trans (le_minimalVCKBWOpt ⟨hUmin, hUwt⟩)
    · intro hnotVC
      obtain ⟨L₀, hL₀⟩ := vertexCoverToMinimalVCKBW_always_feasible x
      have hL₀' : I.MinimalKBWFeasible L₀ := by
        simpa [vertexCoverToMinimalVCKBW, hmk, hmeq, I, H, n] using hL₀
      have hfeas : ∃ U : Finset {v // v ∈ H.vertices},
          IsMinimalVCKBWFeasible H.induced (fun v ↦ (I.weightOf v : ℝ)) (I.size : ℝ) U := by
        let U := L₀.toFinset.subtype (· ∈ H.vertices)
        have hUmap : U.map (.subtype _) = L₀.toFinset :=
          (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr fun v hv ↦
            hL₀'.1.1 v (List.mem_toFinset.mp hv))
        refine ⟨U, ⟨?_, ?_⟩⟩
        · rw [isMinimalVertexCover_iff_exists_adj_notMem]
          refine ⟨fun u v huv ↦ by
              simpa [U, Finset.mem_subtype] using hL₀'.1.2.1 u.1 u.2 v.1 v.2 huv,
            fun u hu ↦ ?_⟩
          obtain ⟨v, hvV, huv, hvL⟩ := hL₀'.2 u.1
            (List.mem_toFinset.mp (by simpa [U, Finset.mem_subtype] using hu))
          exact ⟨⟨v, hvV⟩, huv, by simpa [U, Finset.mem_subtype] using hvL⟩
        · have hsum_w : ∑ u ∈ U, I.weightOf u = ∑ v ∈ L₀.toFinset, I.weightNat v := by
            rw [← hUmap, Finset.sum_map]; rfl
          dsimp only
          exact_mod_cast hsum_w.le.trans hL₀'.1.2.2
      refine minimalVCKBWOpt_le hfeas fun U hU ↦ ?_
      have h1not : (⟨1, by simp [H]⟩ : {v // v ∈ H.vertices}) ∉ U := by
        intro h1U
        let S : Finset ℕ := (U.filter fun u ↦ u.1 ≠ 1 ∧ u.1 ≠ 3).image fun u ↦ u.1 / 2
        have hSV : ∀ v ∈ S, v ∈ x.graph.vertices := fun v hv ↦ by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          have hu' := (Finset.mem_filter.mp hu).2
          rcases List.mem_cons.mp u.2 with h | h; · exact (hu'.1 h).elim
          rcases List.mem_cons.mp h with h | h; · exact (hu'.2 h).elim
          obtain ⟨w, hw, hw2⟩ := List.mem_map.mp h
          exact (show w = u.1 / 2 by omega) ▸ hw
        have hScov : ∀ u ∈ x.graph.vertices, ∀ v ∈ x.graph.vertices,
            x.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S := by
          intro u hu v hv huv
          have hadj : H.induced.Adj
              ⟨2 * u, List.mem_cons_of_mem 1 (List.mem_cons_of_mem 3
                (List.mem_map.mpr ⟨u, hu, rfl⟩))⟩
              ⟨2 * v, List.mem_cons_of_mem 1 (List.mem_cons_of_mem 3
                (List.mem_map.mpr ⟨v, hv, rfl⟩))⟩ :=
            graph_disjoint_edge_adj.mpr (Or.inr (Or.inr ⟨u, v, rfl, rfl, huv⟩))
          rcases hU.1.isVertexCover hadj with huU | hvU
          · exact Or.inl (Finset.mem_image.mpr
              ⟨_, Finset.mem_filter.mpr ⟨huU, by dsimp only; omega, by dsimp only; omega⟩,
                by dsimp only; omega⟩)
          · exact Or.inr (Finset.mem_image.mpr
              ⟨_, Finset.mem_filter.mpr ⟨hvU, by dsimp only; omega, by dsimp only; omega⟩,
                by dsimp only; omega⟩)
        have hScard : S.card ≤ x.k := by
          have hsub : insert ⟨1, by simp [H]⟩ (U.filter fun u ↦ u.1 ≠ 1 ∧ u.1 ≠ 3) ⊆ U :=
            Finset.insert_subset h1U (Finset.filter_subset _ _)
          have h1notf : (⟨1, by simp [H]⟩ : {v // v ∈ H.vertices}) ∉
              U.filter (fun u ↦ u.1 ≠ 1 ∧ u.1 ≠ 3) := by simp
          have hsum_le : ∑ u ∈ insert ⟨1, by simp [H]⟩ (U.filter fun u ↦ u.1 ≠ 1 ∧ u.1 ≠ 3),
              (I.weightOf u : ℝ) ≤ (I.size : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans hU.2
          rw [Finset.sum_insert h1notf] at hsum_le
          have hsumf : ∑ u ∈ U.filter (fun u ↦ u.1 ≠ 1 ∧ u.1 ≠ 3), (I.weightOf u : ℝ) =
              ((U.filter fun u ↦ u.1 ≠ 1 ∧ u.1 ≠ 3).card : ℝ) := by
            trans ∑ _u ∈ U.filter (fun u ↦ u.1 ≠ 1 ∧ u.1 ≠ 3), (1 : ℝ)
            · refine Finset.sum_congr rfl fun u hu ↦ ?_
              have hu' := (Finset.mem_filter.mp hu).2
              rcases List.mem_cons.mp u.2 with h | h; · exact (hu'.1 h).elim
              rcases List.mem_cons.mp h with h | h; · exact (hu'.2 h).elim
              obtain ⟨w, hw, hw2⟩ := List.mem_map.mp h
              change (I.weightNat u.1 : ℝ) = 1
              rw [← hw2, hwt_even w hw]; simp
            · simp
          rw [hsumf] at hsum_le
          rw [VCKnapsackInst.weightOf_eq_weightNat, hwt1] at hsum_le
          have hnat : (n - x.k) + (U.filter fun u ↦ u.1 ≠ 1 ∧ u.1 ≠ 3).card ≤ n := by
            exact_mod_cast hsum_le
          have hS_le : S.card ≤ (U.filter fun u ↦ u.1 ≠ 1 ∧ u.1 ≠ 3).card :=
            Finset.card_image_le
          omega
        exact hnotVC (mem_VertexCover_iff_exists_card_le.mpr ⟨hkn, S, hSV, hScov, hScard⟩)
      have hval0 : ∑ u ∈ U, (I.valueOf u : ℝ) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have hu1 : u.1 ≠ 1 := fun h ↦ h1not ((Subtype.ext h : u = ⟨1, by simp [H]⟩) ▸ hu)
          rcases List.mem_cons.mp u.2 with h | h; · exact (hu1 h).elim
          rcases List.mem_cons.mp h with h3 | h
          · change (I.valueNat u.1 : ℝ) = 0; rw [h3, hval3]; simp
          · obtain ⟨w, hw, hw2⟩ := List.mem_map.mp h
            change (I.valueNat u.1 : ℝ) = 0; rw [← hw2, hval_even w hw]; simp
      exact hval0.le
  · have hlt : x.graph.vertices.toFinset.card < x.k := by
      have hne : min x.graph.distinctVertices.length x.k ≠ x.k := fun h ↦ hmk (decide_eq_true h)
      rw [← x.graph.length_distinctVertices]; omega
    refine ⟨fun h ↦ by have := (mem_VertexCover_iff_exists_card_le.mp h).1; omega, fun _ ↦ ?_⟩
    refine minimalVCKBWOpt_le ⟨∅, ?_, by rw [Finset.sum_empty]; simp⟩ fun U _ ↦ ?_
    · rw [isMinimalVertexCover_iff_exists_adj_notMem]
      exact ⟨fun u v huv ↦ by
          change trivialZeroMinimalVCK.graph.toSimpleGraph.Adj u.1 v.1 at huv
          rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
          simp [trivialZeroMinimalVCK] at huv,
        fun _ h ↦ by simp at h⟩
    · have hval0 : ∑ u ∈ U, (trivialZeroMinimalVCK.valueOf u : ℝ) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by
          have hu0 : u.1 = 0 := by simpa [trivialZeroMinimalVCK] using u.2
          change (trivialZeroMinimalVCK.valueNat u.1 : ℝ) = 0
          rw [hu0]; simp [VCKnapsackInst.valueNat_eq_getD, trivialZeroMinimalVCK]
      exact hval0.le

private lemma maxMinimalVCToMinimalVCKTV_always_feasible (x : VertexCoverInstance) :
    ∃ L : List ℕ, (maxMinimalVCToMinimalVCKTV x).MinimalKTVFeasible L := by
  unfold maxMinimalVCToMinimalVCKTV; dsimp only
  split_ifs with hmk
  · obtain ⟨M, _, hM⟩ := exists_finset_isMinimalVertexCover_subset
      (G := x.graph.induced) (U := Finset.univ) (by simp)
    let H : Cslib.Complexity.Graph :=
      ⟨1 :: 3 :: x.graph.vertices.map (2 * ·),
        (1, 3) :: x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩
    let U : Finset {v // v ∈ H.vertices} :=
      insert ⟨1, by simp [H]⟩ (M.image fun v ↦ ⟨2 * v.1, List.mem_cons_of_mem 1
        (List.mem_cons_of_mem 3 (List.mem_map.mpr ⟨v.1, v.2, rfl⟩))⟩)
    have hUmin := minimalVC_disjoint_edge_lift hM 1 (Or.inl rfl)
    obtain ⟨hUcov, hUpriv⟩ := isMinimalVertexCover_iff_exists_adj_notMem.mp hUmin
    let L := (U.map (.subtype _)).toList
    have hLset : L.toFinset = U.map (.subtype _) := Finset.toList_toFinset _
    let I : VCKnapsackInst :=
      ⟨H, 1 :: 0 :: List.replicate x.graph.vertices.length 0,
        (min x.graph.distinctVertices.length x.k) :: 0 ::
          List.replicate x.graph.vertices.length 1,
        0, min x.graph.distinctVertices.length x.k⟩
    refine ⟨L, fun v hv ↦ by
        rw [← List.mem_toFinset, hLset] at hv
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2,
      fun u hu v hv huv ↦ by
        rcases @hUcov ⟨u, hu⟩ ⟨v, hv⟩ huv with h | h
        · exact Or.inl (List.mem_toFinset.mp (hLset ▸ Finset.mem_map_of_mem _ h))
        · exact Or.inr (List.mem_toFinset.mp (hLset ▸ Finset.mem_map_of_mem _ h)),
      fun u hu ↦ by
        rw [← List.mem_toFinset, hLset] at hu
        obtain ⟨u', hu'U, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨v', huv', hv'U⟩ := hUpriv u' hu'U
        exact ⟨v'.1, v'.2, huv', fun hv'L ↦ hv'U (by
          rw [← List.mem_toFinset, hLset, Finset.mem_map] at hv'L
          obtain ⟨w, hwU, hwv⟩ := hv'L; exact (Subtype.ext hwv) ▸ hwU)⟩, ?_⟩
    rw [hLset]
    have h1mem : (1 : ℕ) ∈ U.map (.subtype _) :=
      Finset.mem_map_of_mem _ (Finset.mem_insert_self (⟨1, by simp [H]⟩ : {v // v ∈ H.vertices}) _)
    have := Finset.single_le_sum (f := I.valueNat) (fun _ _ ↦ Nat.zero_le _) h1mem
    simpa [I, H, VCKnapsackInst.valueNat_eq_getD] using this
  · refine ⟨[0], fun v hv ↦ by simp only [List.mem_singleton] at hv; simp [trivialOneVCKTV, hv],
      fun u hu v hv huv ↦ ?_, fun u hu ↦ ?_,
      by simp [trivialOneVCKTV, VCKnapsackInst.valueNat_eq_getD]⟩
    · rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
      simp only [trivialOneVCKTV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
      rcases huv.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
    · simp only [List.mem_singleton] at hu; subst hu
      exact ⟨1, by simp [trivialOneVCKTV],
        trivialOneVCKTV.graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by simp [trivialOneVCKTV])⟩,
        by simp⟩

private lemma maxMinimalVCToMinimalVCKTV_gap (x : VertexCoverInstance) :
    (x ∈ MaxMinimalVertexCover → (maxMinimalVCToMinimalVCKTV x).minimalKTVOpt ≤ 0) ∧
      (x ∉ MaxMinimalVertexCover → 1 ≤ (maxMinimalVCToMinimalVCKTV x).minimalKTVOpt) := by
  unfold maxMinimalVCToMinimalVCKTV; dsimp only
  split_ifs with hmk
  · have hmeq : min x.graph.distinctVertices.length x.k = x.k := of_decide_eq_true hmk
    let H : Cslib.Complexity.Graph :=
      ⟨1 :: 3 :: x.graph.vertices.map (2 * ·),
        (1, 3) :: x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩
    let I : VCKnapsackInst :=
      ⟨H, 1 :: 0 :: List.replicate x.graph.vertices.length 0,
        x.k :: 0 :: List.replicate x.graph.vertices.length 1, 0, x.k⟩
    rw [hmeq]
    have hwt_even : ∀ v ∈ x.graph.vertices, I.weightNat (2 * v) = 0 := fun v hv ↦ by
      have hv' : 2 * v ∈ x.graph.vertices.map (2 * ·) := List.mem_map.mpr ⟨v, hv, rfl⟩
      have hlt : (x.graph.vertices.map (2 * ·)).idxOf (2 * v) < x.graph.vertices.length := by
        rw [← List.length_map (2 * ·)]; exact List.idxOf_lt_length_iff.mpr hv'
      simp [I, H, VCKnapsackInst.weightNat_eq_getD, List.idxOf_cons_ne _ (by omega : 1 ≠ 2 * v),
        List.idxOf_cons_ne _ (by omega : 3 ≠ 2 * v), hlt]
    have hval_even : ∀ v ∈ x.graph.vertices, I.valueNat (2 * v) = 1 := fun v hv ↦ by
      have hv' : 2 * v ∈ x.graph.vertices.map (2 * ·) := List.mem_map.mpr ⟨v, hv, rfl⟩
      have hlt : (x.graph.vertices.map (2 * ·)).idxOf (2 * v) < x.graph.vertices.length := by
        rw [← List.length_map (2 * ·)]; exact List.idxOf_lt_length_iff.mpr hv'
      simp [I, H, VCKnapsackInst.valueNat_eq_getD, List.idxOf_cons_ne _ (by omega : 1 ≠ 2 * v),
        List.idxOf_cons_ne _ (by omega : 3 ≠ 2 * v), hlt]
    have hwt1 : I.weightNat 1 = 1 := by simp [I, H, VCKnapsackInst.weightNat_eq_getD]
    have hwt3 : I.weightNat 3 = 0 := by simp [I, H, VCKnapsackInst.weightNat_eq_getD]
    have hval3 : I.valueNat 3 = 0 := by simp [I, H, VCKnapsackInst.valueNat_eq_getD]
    constructor
    · rintro ⟨M, hMmin, hMcard⟩
      let fLift : {v // v ∈ x.graph.vertices} → {v // v ∈ H.vertices} :=
        fun v ↦ ⟨2 * v.1, List.mem_cons_of_mem 1 (List.mem_cons_of_mem 3
          (List.mem_map.mpr ⟨v.1, v.2, rfl⟩))⟩
      let U : Finset {v // v ∈ H.vertices} := insert ⟨3, by simp [H]⟩ (M.image fLift)
      have hUmin := minimalVC_disjoint_edge_lift hMmin 3 (Or.inr rfl)
      have hUval : (x.k : ℝ) ≤ ∑ u ∈ U, (I.valueOf u : ℝ) := by
        have h3not : (⟨3, by simp [H]⟩ : {v // v ∈ H.vertices}) ∉ M.image fLift := by
          intro h; obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h
          have := congrArg Subtype.val hw; dsimp only [fLift] at this; omega
        rw [Finset.sum_insert h3not, Finset.sum_image (fun a _ b _ h ↦ Subtype.ext (by
          have := congrArg Subtype.val h; dsimp only [fLift] at this; omega))]
        have hsumM : ∑ v ∈ M, (I.valueOf (fLift v) : ℝ) = (M.card : ℝ) := by
          trans ∑ _v ∈ M, (1 : ℝ)
          · exact Finset.sum_congr rfl fun v _ ↦ by
              simp [fLift, VCKnapsackInst.valueOf_eq_valueNat, hval_even v.1 v.2]
          · simp
        rw [hsumM, VCKnapsackInst.valueOf_eq_valueNat, hval3]
        simp only [Nat.cast_zero, zero_add]
        exact_mod_cast hMcard
      have hUwt : ∑ u ∈ U, (I.weightOf u : ℝ) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          rcases Finset.mem_insert.mp hu with rfl | huM
          · simp [VCKnapsackInst.weightOf_eq_weightNat, hwt3]
          · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp huM
            simp [fLift, VCKnapsackInst.weightOf_eq_weightNat, hwt_even v.1 v.2]
      exact hUwt ▸ minimalVCKTVOpt_le ⟨hUmin, hUval⟩
    · intro hnot
      obtain ⟨L₀, hL₀⟩ := maxMinimalVCToMinimalVCKTV_always_feasible x
      have hL₀' : I.MinimalKTVFeasible L₀ := by
        simpa [maxMinimalVCToMinimalVCKTV, hmk, hmeq, I, H] using hL₀
      have hfeas : ∃ U : Finset {v // v ∈ H.vertices},
          IsMinimalVCKTVFeasible H.induced (fun v ↦ (I.valueOf v : ℝ)) (I.target : ℝ) U := by
        let U := L₀.toFinset.subtype (· ∈ H.vertices)
        have hUmap : U.map (.subtype _) = L₀.toFinset :=
          (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr fun v hv ↦
            hL₀'.1 v (List.mem_toFinset.mp hv))
        refine ⟨U, ⟨?_, ?_⟩⟩
        · rw [isMinimalVertexCover_iff_exists_adj_notMem]
          refine ⟨fun u v huv ↦ by
              simpa [U, Finset.mem_subtype] using hL₀'.2.1 u.1 u.2 v.1 v.2 huv,
            fun u hu ↦ ?_⟩
          obtain ⟨v, hvV, huv, hvL⟩ := hL₀'.2.2.1 u.1
            (List.mem_toFinset.mp (by simpa [U, Finset.mem_subtype] using hu))
          exact ⟨⟨v, hvV⟩, huv, by simpa [U, Finset.mem_subtype] using hvL⟩
        · have hsum_v : ∑ u ∈ U, I.valueOf u = ∑ v ∈ L₀.toFinset, I.valueNat v := by
            rw [← hUmap, Finset.sum_map]; rfl
          dsimp only
          exact_mod_cast hL₀'.2.2.2.trans hsum_v.symm.le
      refine le_minimalVCKTVOpt hfeas fun U hU ↦ ?_
      have h1U : (⟨1, by simp [H]⟩ : {v // v ∈ H.vertices}) ∈ U := by
        by_contra h1not
        let M : Finset {v // v ∈ x.graph.vertices} :=
          Finset.univ.filter fun v ↦
            (⟨2 * v.1, List.mem_cons_of_mem 1 (List.mem_cons_of_mem 3
              (List.mem_map.mpr ⟨v.1, v.2, rfl⟩))⟩ : {v // v ∈ H.vertices}) ∈ U
        have hMmin :
            IsMinimalVertexCover x.graph.induced (M : Set {v // v ∈ x.graph.vertices}) := by
          rw [isMinimalVertexCover_iff_exists_adj_notMem]
          refine ⟨fun u v huv ↦ ?_, fun u hu ↦ ?_⟩
          · have hadj : H.induced.Adj
                ⟨2 * u.1, List.mem_cons_of_mem 1 (List.mem_cons_of_mem 3
                  (List.mem_map.mpr ⟨u.1, u.2, rfl⟩))⟩
                ⟨2 * v.1, List.mem_cons_of_mem 1 (List.mem_cons_of_mem 3
                  (List.mem_map.mpr ⟨v.1, v.2, rfl⟩))⟩ :=
              graph_disjoint_edge_adj.mpr (Or.inr (Or.inr ⟨u.1, v.1, rfl, rfl, huv⟩))
            rcases hU.1.isVertexCover hadj with h | h
            · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          · obtain ⟨w, hwu, hwU⟩ := (isMinimalVertexCover_iff_exists_adj_notMem.mp hU.1).2 _
              (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
            change H.toSimpleGraph.Adj (2 * u.1) w.1 at hwu
            rw [graph_disjoint_edge_adj] at hwu
            rcases hwu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨a, b, ha, hb, hab⟩
            · omega
            · omega
            · have ha_eq : a = u.1 := by omega
              subst ha_eq
              have hbV : b ∈ x.graph.vertices := by
                rcases List.mem_cons.mp w.2 with h | h; · omega
                rcases List.mem_cons.mp h with h | h; · omega
                obtain ⟨z, hz, hz2⟩ := List.mem_map.mp h; exact (show b = z by omega) ▸ hz
              refine ⟨⟨b, hbV⟩, hab, fun hbM ↦ hwU ?_⟩
              have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hbM)).2
              exact (Subtype.ext hb : w = ⟨2 * b, List.mem_cons_of_mem 1 (List.mem_cons_of_mem 3
                (List.mem_map.mpr ⟨b, hbV, rfl⟩))⟩) ▸ hb'
        have hMcard : x.k ≤ M.card := by
          have hsumU : ∑ u ∈ U, (I.valueOf u : ℝ) = (M.card : ℝ) := by
            have hpart : ∑ u ∈ U, (I.valueOf u : ℝ) =
                ∑ u ∈ U.filter (fun u ↦ u.1 ≠ 1 ∧ u.1 ≠ 3), (I.valueOf u : ℝ) := by
              rw [← Finset.sum_filter_add_sum_filter_not U (fun u ↦ u.1 ≠ 1 ∧ u.1 ≠ 3)]
              have hz :
                  ∑ u ∈ U.filter (fun u ↦ ¬(u.1 ≠ 1 ∧ u.1 ≠ 3)), (I.valueOf u : ℝ) = 0 :=
                Finset.sum_eq_zero fun u hu ↦ by
                  have hu' := Finset.mem_filter.mp hu
                  have : u.1 = 3 := by
                    by_cases h1 : u.1 = 1
                    · exact (h1not ((Subtype.ext h1 : u = ⟨1, by simp [H]⟩) ▸ hu'.1)).elim
                    · have := hu'.2; push Not at this; exact this h1
                  change (I.valueNat u.1 : ℝ) = 0; rw [this, hval3]; simp
              linarith
            rw [hpart]
            trans ∑ _u ∈ U.filter (fun u ↦ u.1 ≠ 1 ∧ u.1 ≠ 3), (1 : ℝ)
            · refine Finset.sum_congr rfl fun u hu ↦ ?_
              have hu' := (Finset.mem_filter.mp hu).2
              rcases List.mem_cons.mp u.2 with h | h; · exact (hu'.1 h).elim
              rcases List.mem_cons.mp h with h | h; · exact (hu'.2 h).elim
              obtain ⟨w, hw, hw2⟩ := List.mem_map.mp h
              change (I.valueNat u.1 : ℝ) = 1; rw [← hw2, hval_even w hw]; simp
            · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 1
              refine Finset.card_bij (fun u _ ↦ ⟨u.1 / 2, by
                  have hu' := (Finset.mem_filter.mp ‹_›).2
                  rcases List.mem_cons.mp u.2 with h | h; · exact (hu'.1 h).elim
                  rcases List.mem_cons.mp h with h | h; · exact (hu'.2 h).elim
                  obtain ⟨w, hw, hw2⟩ := List.mem_map.mp h; exact (show w = u.1 / 2 by omega) ▸ hw⟩)
                (fun u hu ↦ by
                  have hu' := Finset.mem_filter.mp hu
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  have heven : 2 * (u.1 / 2) = u.1 := by
                    rcases List.mem_cons.mp u.2 with h | h; · exact (hu'.2.1 h).elim
                    rcases List.mem_cons.mp h with h | h; · exact (hu'.2.2 h).elim
                    obtain ⟨w, _, hw2⟩ := List.mem_map.mp h; omega
                  convert hu'.1)
                (fun a ha b hb hab ↦ by
                  have ha' := (Finset.mem_filter.mp ha).2
                  have hb' := (Finset.mem_filter.mp hb).2
                  have hea : 2 * (a.1 / 2) = a.1 := by
                    rcases List.mem_cons.mp a.2 with h | h; · exact (ha'.1 h).elim
                    rcases List.mem_cons.mp h with h | h; · exact (ha'.2 h).elim
                    obtain ⟨w, _, hw2⟩ := List.mem_map.mp h; omega
                  have heb : 2 * (b.1 / 2) = b.1 := by
                    rcases List.mem_cons.mp b.2 with h | h; · exact (hb'.1 h).elim
                    rcases List.mem_cons.mp h with h | h; · exact (hb'.2 h).elim
                    obtain ⟨w, _, hw2⟩ := List.mem_map.mp h; omega
                  have := congrArg Subtype.val hab; dsimp only at this
                  exact Subtype.ext (by omega))
                (fun v hv ↦ ⟨⟨2 * v.1, List.mem_cons_of_mem 1 (List.mem_cons_of_mem 3
                    (List.mem_map.mpr ⟨v.1, v.2, rfl⟩))⟩,
                  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2,
                    by dsimp only; omega, by dsimp only; omega⟩,
                  Subtype.ext (by dsimp only; omega)⟩)
          have := hU.2; rw [hsumU] at this; exact_mod_cast this
        exact hnot ⟨M, hMmin, hMcard⟩
      have := Finset.single_le_sum (f := fun u : {v // v ∈ H.vertices} ↦ (I.weightOf u : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) h1U
      simpa [VCKnapsackInst.weightOf_eq_weightNat, hwt1] using this
  · have hlt : x.graph.vertices.toFinset.card < x.k := by
      have hne : min x.graph.distinctVertices.length x.k ≠ x.k := fun h ↦ hmk (decide_eq_true h)
      rw [← x.graph.length_distinctVertices]; omega
    constructor
    · rintro ⟨M, _, hMcard⟩
      have hle : M.card ≤ x.graph.vertices.toFinset.card := by
        rw [← x.graph.card_vertexSubtype]; exact Finset.card_le_univ M
      omega
    · intro _
      have hfeas : ∃ U : Finset {v // v ∈ trivialOneVCKTV.graph.vertices},
          IsMinimalVCKTVFeasible trivialOneVCKTV.graph.induced
            (fun v ↦ (trivialOneVCKTV.valueOf v : ℝ)) (trivialOneVCKTV.target : ℝ) U := by
        refine ⟨{⟨0, by simp [trivialOneVCKTV]⟩}, ⟨?_,
          by rw [Finset.sum_singleton]
             simp [trivialOneVCKTV, VCKnapsackInst.valueOf_eq_valueNat,
               VCKnapsackInst.valueNat_eq_getD]⟩⟩
        rw [isMinimalVertexCover_iff_exists_adj_notMem]
        refine ⟨fun u v huv ↦ ?_, fun u hu ↦ ?_⟩
        · change trivialOneVCKTV.graph.toSimpleGraph.Adj u.1 v.1 at huv
          rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
          simp only [trivialOneVCKTV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at huv
          rcases huv.2 with ⟨hu0, _⟩ | ⟨hv0, _⟩
          · exact Or.inl (by simpa using Subtype.ext hu0)
          · exact Or.inr (by simpa using Subtype.ext hv0)
        · have hu0 : u = ⟨0, by simp [trivialOneVCKTV]⟩ := by simpa using hu
          subst hu0
          refine ⟨⟨1, by simp [trivialOneVCKTV]⟩, ?_, by decide⟩
          change trivialOneVCKTV.graph.toSimpleGraph.Adj 0 1
          rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
          exact ⟨by decide, Or.inl (by simp [trivialOneVCKTV])⟩
      refine le_minimalVCKTVOpt hfeas fun U hU ↦ ?_
      have hadj : trivialOneVCKTV.graph.induced.Adj
          ⟨0, by simp [trivialOneVCKTV]⟩ ⟨1, by simp [trivialOneVCKTV]⟩ := by
        change trivialOneVCKTV.graph.toSimpleGraph.Adj 0 1
        rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
        exact ⟨by decide, Or.inl (by simp [trivialOneVCKTV])⟩
      rcases hU.1.isVertexCover hadj with h0 | h1
      · have := Finset.single_le_sum
          (f := fun u : {v // v ∈ trivialOneVCKTV.graph.vertices} ↦
            (trivialOneVCKTV.weightOf u : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) h0
        simpa [VCKnapsackInst.weightOf_eq_weightNat, VCKnapsackInst.weightNat_eq_getD,
          trivialOneVCKTV] using this
      · have := Finset.single_le_sum
          (f := fun u : {v // v ∈ trivialOneVCKTV.graph.vertices} ↦
            (trivialOneVCKTV.weightOf u : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) h1
        simpa [VCKnapsackInst.weightOf_eq_weightNat, VCKnapsackInst.weightNat_eq_getD,
          trivialOneVCKTV] using this

private theorem computableInPolyTime_vertexCoverToMinimalVCKBW :
    ComputableInPolyTime vertexCoverToMinimalVCKBW encVertexCoverInstance encVCKnapsack := by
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
      (fun x : VertexCoverInstance ↦ 1 :: 3 :: x.graph.vertices.map (2 * ·))
      encVertexCoverInstance (encList encNat) :=
    cons' (const 1) (cons' (const 3) ((map (binary_mul' (const 2) id')).comp
      (encGraph_vertices_polyTime (encVertexCoverInstance_graph_polyTime id'))))
  have hedges : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ (1, 3) :: x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2))
      encVertexCoverInstance (encList (encPair encNat encNat)) :=
    cons' (const (1, 3)) ((map ((binary_mul' (const 2) (fst encNat encNat)).prod
      (binary_mul' (const 2) (snd encNat encNat)))).comp
      (encGraph_edges_polyTime (encVertexCoverInstance_graph_polyTime id')))
  have hG : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (⟨1 :: 3 :: x.graph.vertices.map (2 * ·),
          (1, 3) :: x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩ : Cslib.Complexity.Graph))
      encVertexCoverInstance encGraph := encGraph_mk_polyTime hverts hedges
  have hw : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.k) ::
          0 :: List.replicate x.graph.vertices.length 1)
      encVertexCoverInstance (encList encNat) :=
    cons' (unary_to_binary.comp (unary_sub' hn hm)) (cons' (const 0) (replicate hvlen (const 1)))
  have hv : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ 1 :: 0 :: List.replicate x.graph.vertices.length 0)
      encVertexCoverInstance (encList encNat) :=
    cons' (const 1) (cons' (const 0) (replicate hvlen (const 0)))
  have hbody : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (⟨⟨1 :: 3 :: x.graph.vertices.map (2 * ·),
            (1, 3) :: x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩,
          (x.graph.distinctVertices.length - min x.graph.distinctVertices.length x.k) ::
            0 :: List.replicate x.graph.vertices.length 1,
          1 :: 0 :: List.replicate x.graph.vertices.length 0,
          x.graph.distinctVertices.length, 0⟩ : VCKnapsackInst))
      encVertexCoverInstance encVCKnapsack :=
    encVCKnapsack_mk_polyTime hG hw hv (unary_to_binary.comp hn) (const 0)
  unfold vertexCoverToMinimalVCKBW
  exact hcond.ite' hbody (const trivialZeroMinimalVCK)

private theorem computableInPolyTime_maxMinimalVCToMinimalVCKTV :
    ComputableInPolyTime maxMinimalVCToMinimalVCKTV encVertexCoverInstance encVCKnapsack := by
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
      (fun x : VertexCoverInstance ↦ 1 :: 3 :: x.graph.vertices.map (2 * ·))
      encVertexCoverInstance (encList encNat) :=
    cons' (const 1) (cons' (const 3) ((map (binary_mul' (const 2) id')).comp
      (encGraph_vertices_polyTime (encVertexCoverInstance_graph_polyTime id'))))
  have hedges : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ (1, 3) :: x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2))
      encVertexCoverInstance (encList (encPair encNat encNat)) :=
    cons' (const (1, 3)) ((map ((binary_mul' (const 2) (fst encNat encNat)).prod
      (binary_mul' (const 2) (snd encNat encNat)))).comp
      (encGraph_edges_polyTime (encVertexCoverInstance_graph_polyTime id')))
  have hG : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (⟨1 :: 3 :: x.graph.vertices.map (2 * ·),
          (1, 3) :: x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩ : Cslib.Complexity.Graph))
      encVertexCoverInstance encGraph := encGraph_mk_polyTime hverts hedges
  have hw : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ 1 :: 0 :: List.replicate x.graph.vertices.length 0)
      encVertexCoverInstance (encList encNat) :=
    cons' (const 1) (cons' (const 0) (replicate hvlen (const 0)))
  have hv : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (min x.graph.distinctVertices.length x.k) ::
          0 :: List.replicate x.graph.vertices.length 1)
      encVertexCoverInstance (encList encNat) :=
    cons' (unary_to_binary.comp hm) (cons' (const 0) (replicate hvlen (const 1)))
  have hbody : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (⟨⟨1 :: 3 :: x.graph.vertices.map (2 * ·),
            (1, 3) :: x.graph.edges.map fun e ↦ (2 * e.1, 2 * e.2)⟩,
          1 :: 0 :: List.replicate x.graph.vertices.length 0,
          (min x.graph.distinctVertices.length x.k) ::
            0 :: List.replicate x.graph.vertices.length 1,
          0, min x.graph.distinctVertices.length x.k⟩ : VCKnapsackInst))
      encVertexCoverInstance encVCKnapsack :=
    encVCKnapsack_mk_polyTime hG hw hv (const 0) (unary_to_binary.comp hm)
  unfold maxMinimalVCToMinimalVCKTV
  exact hcond.ite' hbody (const trivialOneVCKTV)

/-- **Theorem (`\label{minimalvcknapssackhoa}`, budgeted-weight)**: If budgeted-weight
`\minimalvcknapsack` admits a polynomial-time `ρ`-approximation algorithm on feasible instances
(for any `ρ : VCKnapsackInst → ℝ`), then `P = NP`. -/
theorem P_eq_NP_of_minimalVCKBW_approx {ρ : VCKnapsackInst → ℝ}
    {A : VCKnapsackInst → List ℕ}
    (hA : ComputableInPolyTime A encVCKnapsack (encList encNat))
    (happrox : ∀ I, (∃ L, I.MinimalKBWFeasible L) →
      I.MinimalKBWFeasible (A I) ∧ I.minimalKBWOpt ≤ ρ I * (I.solValue (A I) : ℝ)) :
    ∀ {γ : Type} (enc : γ ↪ List Bool), P enc = NP enc := by
  intro γ enc
  refine VertexCover_npComplete.P_eq_NP_of_mem_P ⟨fun x ↦
    (A (vertexCoverToMinimalVCKBW x)).any fun v ↦
      decide (0 < (vertexCoverToMinimalVCKBW x).valueNat v),
    ?_, fun x ↦ ?_⟩ enc
  · refine anyWithInput (hA.comp computableInPolyTime_vertexCoverToMinimalVCKBW) ?_
    have hval : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦ (vertexCoverToMinimalVCKBW p.1).valueNat p.2)
        (encPair encVertexCoverInstance encNat) encNat := by
      rw [show (fun p : VertexCoverInstance × ℕ ↦ (vertexCoverToMinimalVCKBW p.1).valueNat p.2) =
          (fun p ↦ (vertexCoverToMinimalVCKBW p.1).values.getD
            ((vertexCoverToMinimalVCKBW p.1).graph.vertices.idxOf p.2) 0) from
        funext fun p ↦ (vertexCoverToMinimalVCKBW p.1).valueNat_eq_getD p.2]
      have hidx : ComputableInPolyTime
          (fun p : VertexCoverInstance × ℕ ↦
            (vertexCoverToMinimalVCKBW p.1).graph.vertices.idxOf p.2)
          (encPair encVertexCoverInstance encNat) encUnary :=
        idxOfWithInput (encGraph_vertices_polyTime (encVCKnapsack_graph_polyTime
          (computableInPolyTime_vertexCoverToMinimalVCKBW.comp (fst _ _)))) (snd _ _)
      exact listGetDWithInput (encVCKnapsack_values_polyTime
        (computableInPolyTime_vertexCoverToMinimalVCKBW.comp (fst _ _))) hidx 0
    exact binary_lt' (const 0) hval
  · rw [← sum_pos_iff_any_pos_min]
    obtain ⟨hfeas, hratio⟩ := happrox (vertexCoverToMinimalVCKBW x)
      (vertexCoverToMinimalVCKBW_always_feasible x)
    obtain ⟨hyes, hno⟩ := vertexCoverToMinimalVCKBW_gap x
    constructor
    · intro hx
      have h1 : (1 : ℝ) ≤ ρ (vertexCoverToMinimalVCKBW x) *
          ((vertexCoverToMinimalVCKBW x).solValue (A (vertexCoverToMinimalVCKBW x)) : ℝ) :=
        (hyes hx).trans hratio
      by_contra h0
      have h0' : (vertexCoverToMinimalVCKBW x).solValue
          (A (vertexCoverToMinimalVCKBW x)) = 0 := by
        change ∑ v ∈ (A (vertexCoverToMinimalVCKBW x)).toFinset, _ = 0; omega
      rw [h0', Nat.cast_zero, mul_zero] at h1; linarith
    · intro hpos
      by_contra hnot
      have hle : ((vertexCoverToMinimalVCKBW x).solValue (A (vertexCoverToMinimalVCKBW x)) : ℝ) ≤
          (vertexCoverToMinimalVCKBW x).minimalKBWOpt := by
        let I := vertexCoverToMinimalVCKBW x
        let U := (A I).toFinset.subtype (· ∈ I.graph.vertices)
        have hUmap : U.map (.subtype _) = (A I).toFinset :=
          (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr fun v hv ↦
            hfeas.1.1 v (List.mem_toFinset.mp hv))
        have hUfeas : IsMinimalVCKBWFeasible I.graph.induced
            (fun v ↦ (I.weightOf v : ℝ)) (I.size : ℝ) U := by
          refine ⟨?_, ?_⟩
          · rw [isMinimalVertexCover_iff_exists_adj_notMem]
            refine ⟨fun u v huv ↦ by
                simpa [U, Finset.mem_subtype] using hfeas.1.2.1 u.1 u.2 v.1 v.2 huv,
              fun u hu ↦ ?_⟩
            obtain ⟨v, hvV, huv, hvL⟩ := hfeas.2 u.1
              (List.mem_toFinset.mp (by simpa [U, Finset.mem_subtype] using hu))
            exact ⟨⟨v, hvV⟩, huv, by simpa [U, Finset.mem_subtype] using hvL⟩
          · have hsum_w : ∑ u ∈ U, I.weightOf u = ∑ v ∈ (A I).toFinset, I.weightNat v := by
              rw [← hUmap, Finset.sum_map]; rfl
            dsimp only
            exact_mod_cast hsum_w.le.trans hfeas.1.2.2
        have hval_eq : ∑ u ∈ U, (I.valueOf u : ℝ) = (I.solValue (A I) : ℝ) := by
          have hsum_v : ∑ u ∈ U, I.valueOf u = I.solValue (A I) := by
            rw [VCKnapsackInst.solValue_eq_sum, ← hUmap, Finset.sum_map]; rfl
          exact_mod_cast hsum_v
        exact hval_eq ▸ le_minimalVCKBWOpt hUfeas
      have h0 : ((vertexCoverToMinimalVCKBW x).solValue (A (vertexCoverToMinimalVCKBW x)) : ℝ) ≤
          0 :=
        hle.trans (hno hnot)
      have hpos' : (0 : ℝ) <
          ((vertexCoverToMinimalVCKBW x).solValue (A (vertexCoverToMinimalVCKBW x)) : ℝ) := by
        exact_mod_cast hpos
      linarith

/-- **Theorem (`\label{minimalvcknapssackhoa}`, target-value)**: If target-value
`\minimalvcknapsack` admits a polynomial-time `ρ`-approximation algorithm on feasible instances
(for any `ρ : VCKnapsackInst → ℝ` with `∀ I, 0 ≤ ρ I`), then `P = NP`. -/
theorem P_eq_NP_of_minimalVCKTV_approx {ρ : VCKnapsackInst → ℝ} (hρ : ∀ I, 0 ≤ ρ I)
    {A : VCKnapsackInst → List ℕ}
    (hA : ComputableInPolyTime A encVCKnapsack (encList encNat))
    (happrox : ∀ I, (∃ L, I.MinimalKTVFeasible L) →
      I.MinimalKTVFeasible (A I) ∧ (I.solWeight (A I) : ℝ) ≤ ρ I * I.minimalKTVOpt) :
    ∀ {γ : Type} (enc : γ ↪ List Bool), P enc = NP enc := by
  intro γ enc
  refine MaxMinimalVertexCover_npComplete.P_eq_NP_of_mem_P ⟨fun x ↦
    (A (maxMinimalVCToMinimalVCKTV x)).all fun v ↦
      decide ((maxMinimalVCToMinimalVCKTV x).weightNat v = 0),
    ?_, fun x ↦ ?_⟩ enc
  · refine allWithInput (hA.comp computableInPolyTime_maxMinimalVCToMinimalVCKTV) ?_
    have hwt : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦ (maxMinimalVCToMinimalVCKTV p.1).weightNat p.2)
        (encPair encVertexCoverInstance encNat) encNat := by
      rw [show (fun p : VertexCoverInstance × ℕ ↦ (maxMinimalVCToMinimalVCKTV p.1).weightNat p.2) =
          (fun p ↦ (maxMinimalVCToMinimalVCKTV p.1).weights.getD
            ((maxMinimalVCToMinimalVCKTV p.1).graph.vertices.idxOf p.2) 0) from
        funext fun p ↦ (maxMinimalVCToMinimalVCKTV p.1).weightNat_eq_getD p.2]
      have hidx : ComputableInPolyTime
          (fun p : VertexCoverInstance × ℕ ↦
            (maxMinimalVCToMinimalVCKTV p.1).graph.vertices.idxOf p.2)
          (encPair encVertexCoverInstance encNat) encUnary :=
        idxOfWithInput (encGraph_vertices_polyTime (encVCKnapsack_graph_polyTime
          (computableInPolyTime_maxMinimalVCToMinimalVCKTV.comp (fst _ _)))) (snd _ _)
      exact listGetDWithInput (encVCKnapsack_weights_polyTime
        (computableInPolyTime_maxMinimalVCToMinimalVCKTV.comp (fst _ _))) hidx 0
    exact decide_eq' hwt (const 0)
  · rw [← sum_eq_zero_iff_all_zero_min]
    obtain ⟨hfeas, hratio⟩ := happrox (maxMinimalVCToMinimalVCKTV x)
      (maxMinimalVCToMinimalVCKTV_always_feasible x)
    obtain ⟨hyes, hno⟩ := maxMinimalVCToMinimalVCKTV_gap x
    constructor
    · intro hx
      have hle : ((maxMinimalVCToMinimalVCKTV x).solWeight
          (A (maxMinimalVCToMinimalVCKTV x)) : ℝ) ≤ 0 :=
        hratio.trans (by
          have := mul_le_mul_of_nonneg_left (hyes hx) (hρ (maxMinimalVCToMinimalVCKTV x))
          simpa using this)
      have hnat : (maxMinimalVCToMinimalVCKTV x).solWeight (A (maxMinimalVCToMinimalVCKTV x)) = 0 :=
        Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
      exact hnat
    · intro hzero
      by_contra hnot
      have hge : (maxMinimalVCToMinimalVCKTV x).minimalKTVOpt ≤
          ((maxMinimalVCToMinimalVCKTV x).solWeight (A (maxMinimalVCToMinimalVCKTV x)) : ℝ) := by
        let I := maxMinimalVCToMinimalVCKTV x
        let U := (A I).toFinset.subtype (· ∈ I.graph.vertices)
        have hUmap : U.map (.subtype _) = (A I).toFinset :=
          (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr fun v hv ↦
            hfeas.1 v (List.mem_toFinset.mp hv))
        have hUfeas : IsMinimalVCKTVFeasible I.graph.induced
            (fun v ↦ (I.valueOf v : ℝ)) (I.target : ℝ) U := by
          refine ⟨?_, ?_⟩
          · rw [isMinimalVertexCover_iff_exists_adj_notMem]
            refine ⟨fun u v huv ↦ by
                simpa [U, Finset.mem_subtype] using hfeas.2.1 u.1 u.2 v.1 v.2 huv,
              fun u hu ↦ ?_⟩
            obtain ⟨v, hvV, huv, hvL⟩ := hfeas.2.2.1 u.1
              (List.mem_toFinset.mp (by simpa [U, Finset.mem_subtype] using hu))
            exact ⟨⟨v, hvV⟩, huv, by simpa [U, Finset.mem_subtype] using hvL⟩
          · have hsum_v : ∑ u ∈ U, I.valueOf u = ∑ v ∈ (A I).toFinset, I.valueNat v := by
              rw [← hUmap, Finset.sum_map]; rfl
            dsimp only
            exact_mod_cast hfeas.2.2.2.trans hsum_v.symm.le
        have hwt_eq : ∑ u ∈ U, (I.weightOf u : ℝ) = (I.solWeight (A I) : ℝ) := by
          have hsum_w : ∑ u ∈ U, I.weightOf u = I.solWeight (A I) := by
            rw [VCKnapsackInst.solWeight_eq_sum, ← hUmap, Finset.sum_map]; rfl
          exact_mod_cast hsum_w
        exact hwt_eq ▸ minimalVCKTVOpt_le hUfeas
      have h0 : (maxMinimalVCToMinimalVCKTV x).solWeight (A (maxMinimalVCToMinimalVCKTV x)) = 0 :=
        hzero
      have h1 : (1 : ℝ) ≤ 0 := by
        have := (hno hnot).trans hge
        simpa [h0] using this
      linarith

end Papers.arxiv_2406_01057
