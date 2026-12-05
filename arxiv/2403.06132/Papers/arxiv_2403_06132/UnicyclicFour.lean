module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Musawi, S. H. Jafari, "Connectivity
   of $3$-distance graphs", arXiv:2403.06132v1, https://arxiv.org/abs/2403.06132v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2403_06132.SmallCycleProjection

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith

/-!
# Characterization of $C_4$-Unicyclic Graphs with Connected $3$-Distance Graph

Formalization under standard Lean axioms of the adjacent-degree-$3$ inner-node criterion and the
complete characterization of finite $C_4$-unicyclic graphs whose $3$-distance graph is connected,
following S. R. Musawi and S. H. Jafari, *Connectivity of $3$-distance graphs*
(`arXiv:2403.06132v1`).

## Main declarations

- Adjacent-degree-$3$ criterion: `hasThreeInducedCopy_htGraph_of_c4_adj_innerNode`,
  `distGraph_three_connected_of_c4_adj_innerNode`.
- $C_4$ pattern graphs $G_1, G_2, G_3$ & characterization: `c4G1Pairs`, `c4G1Graph`, `c4G2Pairs`,
  `c4G2Graph`, `c4G3Pairs`, `c4G3Graph`, `distGraph_three_c4G1Graph_connected`,
  `distGraph_three_c4G2Graph_connected`, `distGraph_three_c4G3Graph_connected`,
  `distGraph_three_connected_c4_iff`.

## Source correspondence

Section 2 (`main.tex`, lines 446–504):
- `\label{lem214}` (lines 448–453): `hasThreeInducedCopy_htGraph_of_c4_adj_innerNode`,
  `distGraph_three_connected_of_c4_adj_innerNode`.
- `\label{the215}` (lines 455–504): `c4G1Graph`, `c4G2Graph`, `c4G3Graph`,
  `distGraph_three_connected_c4_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_06132

open SimpleGraph

/-! ### 1. Unicyclic Graphs with $C_4$: Adjacent-Degree-$3$ Lemma and Characterization -/

section UnicyclicC4

private lemma c4_zero_mem_compl {V : Type*} {G : SimpleGraph V} (f : cycleGraph 4 ↪g G) :
    f 0 ∈ ({f 1, f 2, f 3}ᶜ : Set V) := by
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide)⟩

private lemma c4_dist_zero_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (fc : cycleGraph 4 ↪g G) :
    G.dist (fc 0) (fc 2) = 2 := by
  refine le_antisymm ((G.dist_le (Walk.cons
    (fc.map_rel_iff.mpr (by decide : (cycleGraph 4).Adj 0 1))
    (fc.map_rel_iff.mpr (by decide : (cycleGraph 4).Adj 1 2)).toWalk)).trans_eq (by simp)) ?_
  have := hG.1.pos_dist_of_ne (fc.injective.ne (by decide : (0 : Fin 4) ≠ 2))
  have : G.dist (fc 0) (fc 2) ≠ 1 := fun h1 ↦
    (by decide : ¬(cycleGraph 4).Adj 0 2) (fc.map_rel_iff.mp (dist_eq_one_iff_adj.mp h1))
  omega

private lemma c4_compl_not_cycleEdge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 4 ↪g G)
    (x y : ({f 1, f 2, f 3}ᶜ : Set V)) : s(x.1, y.1) ∉ cycleEdges G := by
  let cG := (cycleGraph.cycle 1).map f.toHom
  have hcG : cG.IsCycle := cycleGraph.isCycle_cycle.map f.injective
  intro he
  rw [mem_cycleEdges_iff_of_isCycle hG hcG] at he
  obtain ⟨e, he0, heq⟩ := List.mem_map.mp (Walk.edges_map f.toHom _ ▸ he)
  induction e using Sym2.ind with
  | _ i j =>
    have hij : (cycleGraph 4).Adj i j := (cycleGraph.cycle 1).adj_of_mem_edges he0
    have h123 : i ∈ ({1, 2, 3} : Set (Fin 4)) ∨ j ∈ ({1, 2, 3} : Set (Fin 4)) := by
      by_cases hi0 : i = 0
      · subst hi0; have := hij.ne'; right; fin_cases j <;> simp_all
      · left; fin_cases i <;> simp_all
    change s(f i, f j) = s(x.1, y.1) at heq
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases h123 with hi | hj
    · exact x.2 (hx ▸ by rcases hi with rfl | rfl | rfl <;> simp)
    · exact y.2 (hy ▸ by rcases hj with rfl | rfl | rfl <;> simp)
    · exact y.2 (hx ▸ by rcases hi with rfl | rfl | rfl <;> simp)
    · exact x.2 (hy ▸ by rcases hj with rfl | rfl | rfl <;> simp)

private lemma c4_proj_zero_iff_reachable_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 4 ↪g G)
    {u : V} :
    unicyclicProj hG u = f 0 ↔
      ∃ hu_not : u ∉ ({f 1, f 2, f 3} : Set V),
        (G.induce ({f 1, f 2, f 3}ᶜ)).Reachable ⟨u, hu_not⟩ ⟨f 0, c4_zero_mem_compl f⟩ := by
  have notMem : ∀ a : V, unicyclicProj hG a = f 0 → a ∉ ({f 1, f 2, f 3} : Set V) := by
    rintro a ha (rfl | rfl | rfl) <;>
      rw [unicyclicProj_eq_self_of_mem hG (mem_cycleVerts_cycleEmbedding hG (n := 1) f _)] at ha <;>
      exact f.injective.ne (by decide) ha
  refine ⟨fun hu_proj ↦ ?_, fun ⟨hu_not, ⟨p⟩⟩ ↦ ?_⟩
  · obtain ⟨pDel⟩ := reachable_deleteEdges_unicyclicProj hG u; rw [hu_proj] at pDel
    have hLift : ∀ {a b : V} (w : (G.deleteEdges (cycleEdges G)).Walk a b)
        (ha : unicyclicProj hG a = f 0) (hb : unicyclicProj hG b = f 0),
        (G.induce ({f 1, f 2, f 3}ᶜ)).Reachable ⟨a, notMem a ha⟩ ⟨b, notMem b hb⟩ := by
      intro a b w; induction w with
      | nil => exact fun _ _ ↦ Reachable.refl _
      | @cons a a' b hadj _ ih =>
        intro ha hb
        have ha' := ((reachable_deleteEdges_cycleEdges_iff hG).mp hadj.reachable).symm.trans ha
        exact (show (G.induce _).Adj ⟨a, notMem a ha⟩ ⟨a', notMem a' ha'⟩ from
          (deleteEdges_adj.mp hadj).1).reachable.trans (ih ha' hb)
    exact ⟨notMem u hu_proj, hLift pDel hu_proj
      (unicyclicProj_eq_self_of_mem hG (mem_cycleVerts_cycleEmbedding hG (n := 1) f 0))⟩
  · have hdel : ∀ {a b : ({f 1, f 2, f 3}ᶜ : Set V)},
        (G.induce ({f 1, f 2, f 3}ᶜ)).Walk a b →
          (G.deleteEdges (cycleEdges G)).Reachable a.1 b.1 := by
      intro a b w; induction w with
      | nil => exact Reachable.refl _
      | @cons x y _ hadj _ ih =>
        have hadj_del : (G.deleteEdges (cycleEdges G)).Adj x.1 y.1 :=
          deleteEdges_adj.mpr ⟨hadj, c4_compl_not_cycleEdge hG f x y⟩
        exact hadj_del.reachable.trans ih
    exact ((eq_unicyclicProj_iff hG).mpr
      ⟨mem_cycleVerts_cycleEmbedding hG (n := 1) f 0, hdel p⟩).symm

/-- If a unicyclic graph `G` with $4$-cycle `f 0 - f 1 - f 2 - f 3 - f 0` has `3 ≤ G.degree (f 0)`
and `3 ≤ G.degree (f 1)`, and `u` in the component of `G - {f 1, f 2, f 3}` containing `f 0` is an
inner node of `G` at positive distance `t = G.dist u (f 0)` from `f 0`, then `G` contains a
$3$-induced copy of `htGraph t`. -/
theorem hasThreeInducedCopy_htGraph_of_c4_adj_innerNode {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 4 ↪g G)
    (hdeg0 : 3 ≤ G.degree (f 0)) (hdeg1 : 3 ≤ G.degree (f 1))
    {u : V} (hu_not : u ∉ ({f 1, f 2, f 3} : Set V))
    (hu_comp : (G.induce ({f 1, f 2, f 3}ᶜ)).Reachable ⟨u, hu_not⟩
      ⟨f 0, by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨f.injective.ne (by decide), f.injective.ne (by decide),
          f.injective.ne (by decide)⟩⟩)
    (hu_inner : IsInnerNode G u) (ht_pos : 1 ≤ G.dist u (f 0)) :
    HasThreeInducedCopy (htGraph (G.dist u (f 0))) G := by
  have hu_proj : unicyclicProj hG u = f 0 :=
    (c4_proj_zero_iff_reachable_compl hG f).mpr ⟨hu_not, hu_comp⟩
  let H : G.Subgraph := (⊤ : G.Subgraph).induce {v : V | unicyclicProj hG v ≠ f 2}
  obtain ⟨hTree, hDistEq, hInd⟩ := deleteProjFiber_isTree_and_isometric hG (le_rfl : 1 ≤ 1) f 2
  have hMemH : ∀ v : V, unicyclicProj hG v ≠ f 2 → v ∈ H.verts := fun _ h ↦ by simpa [H] using h
  have hf_mem : ∀ i : Fin 4, i ≠ 2 → f i ∈ H.verts := fun i hi ↦ hMemH _ (by
    rw [unicyclicProj_eq_self_of_mem hG (mem_cycleVerts_cycleEmbedding hG (n := 1) f i)]
    exact f.injective.ne hi)
  have hf0_mem := hf_mem 0 (by decide)
  have hf1_mem := hf_mem 1 (by decide)
  have hf3_mem := hf_mem 3 (by decide)
  have hu_mem : u ∈ H.verts := hMemH _ (by rw [hu_proj]; exact f.injective.ne (by decide))
  have hBall2 : ∀ z : V, G.dist u z ≤ 2 → z ∈ H.verts := fun z hdz ↦ hMemH z fun hzp ↦ by
    have hne : unicyclicProj hG u ≠ unicyclicProj hG z := by
      rw [hu_proj, hzp]; exact f.injective.ne (by decide)
    have heq := unicyclic_dist_eq_of_proj_ne hG hne
    rw [hu_proj, hzp, c4_dist_zero_two hG f] at heq; omega
  have hu_inner_H : IsInnerNode H.coe ⟨u, hu_mem⟩ := by
    obtain ⟨⟨v₁, v₂, v₃, h12, h13, h23, ha1, ha2, ha3⟩,
      ⟨w₁, w₂, hw12, hwa1, hwa2, ⟨z₁, hz1, hza1⟩, ⟨z₂, hz2, hza2⟩⟩⟩ := hu_inner
    have m1 : ∀ v : V, G.Adj u v → v ∈ H.verts :=
      fun v hv ↦ hBall2 v (by rw [dist_eq_one_iff_adj.mpr hv]; omega)
    have m2 : ∀ w z : V, G.Adj u w → G.Adj w z → z ∈ H.verts := fun w z hw hz ↦
      hBall2 z ((G.dist_le (Walk.cons hw hz.toWalk)).trans_eq (by simp))
    exact ⟨⟨⟨v₁, m1 v₁ ha1⟩, ⟨v₂, m1 v₂ ha2⟩, ⟨v₃, m1 v₃ ha3⟩,
        fun h ↦ h12 (Subtype.mk.inj h), fun h ↦ h13 (Subtype.mk.inj h),
        fun h ↦ h23 (Subtype.mk.inj h), ⟨hu_mem, m1 v₁ ha1, ha1⟩,
        ⟨hu_mem, m1 v₂ ha2, ha2⟩, ⟨hu_mem, m1 v₃ ha3, ha3⟩⟩,
      ⟨⟨w₁, m1 w₁ hwa1⟩, ⟨w₂, m1 w₂ hwa2⟩, fun h ↦ hw12 (Subtype.mk.inj h),
        ⟨hu_mem, m1 w₁ hwa1, hwa1⟩, ⟨hu_mem, m1 w₂ hwa2, hwa2⟩,
        ⟨⟨z₁, m2 w₁ z₁ hwa1 hza1⟩, fun h ↦ hz1 (Subtype.mk.inj h),
          ⟨m1 w₁ hwa1, m2 w₁ z₁ hwa1 hza1, hza1⟩⟩,
        ⟨⟨z₂, m2 w₂ z₂ hwa2 hza2⟩, fun h ↦ hz2 (Subtype.mk.inj h),
          ⟨m1 w₂ hwa2, m2 w₂ z₂ hwa2 hza2, hza2⟩⟩⟩⟩
  obtain ⟨y₀, hy₀_not, hy₀_adj⟩ :=
    (exists_offCycle_neighbor_iff_three_le_degree hG (n := 1) f 0).mpr hdeg0
  obtain ⟨y₁, hy₁_not, hy₁_adj⟩ :=
    (exists_offCycle_neighbor_iff_three_le_degree hG (n := 1) f 1).mpr hdeg1
  have hy₀_mem : y₀ ∈ H.verts := hMemH _ (by
    rw [(offCycle_neighbor_proj_and_dist hG
      (mem_cycleVerts_cycleEmbedding hG (n := 1) f 0) hy₀_not hy₀_adj).1]
    exact f.injective.ne (by decide))
  have hy₁_mem : y₁ ∈ H.verts := hMemH _ (by
    rw [(offCycle_neighbor_proj_and_dist hG
      (mem_cycleVerts_cycleEmbedding hG (n := 1) f 1) hy₁_not hy₁_adj).1]
    exact f.injective.ne (by decide))
  have hf0_inner_H : IsInnerNode H.coe ⟨f 0, hf0_mem⟩ := by
    obtain ⟨qH, hqH, hqH_len⟩ := hTree.1.exists_path_of_dist ⟨f 0, hf0_mem⟩ ⟨u, hu_mem⟩
    have hq_eq : qH.length = G.dist u (f 0) := by
      rw [hqH_len, hDistEq, SimpleGraph.dist_comm]
    let w₀ : H.verts := qH.getVert 1
    have hw₀_adj : H.coe.Adj ⟨f 0, hf0_mem⟩ w₀ := by
      have h01 := qH.adj_getVert_succ (by omega : 0 < qH.length)
      rwa [Walk.getVert_zero] at h01
    have hw₀_dist_u : G.dist w₀.1 u ≤ G.dist u (f 0) - 1 := by
      rw [← hDistEq w₀ ⟨u, hu_mem⟩]; exact (H.coe.dist_le (qH.drop 1)).trans (by simp [hq_eq])
    have hd_f1_u : 1 + G.dist u (f 0) ≤ G.dist (f 1) u := by
      have hfi_CV := mem_cycleVerts_cycleEmbedding hG (n := 1) f 1
      have heq := unicyclic_dist_eq_of_proj_ne hG (u := f 1) (v := u) (by
        rw [unicyclicProj_eq_self_of_mem hG hfi_CV, hu_proj]; exact f.injective.ne (by decide))
      rw [unicyclicProj_eq_self_of_mem hG hfi_CV, hu_proj, SimpleGraph.dist_self, zero_add] at heq
      have := hG.1.pos_dist_of_ne (f.injective.ne (by decide : (1 : Fin 4) ≠ 0)); omega
    have hw₀_ne_f1 : (⟨f 1, hf1_mem⟩ : H.verts) ≠ w₀ := fun h ↦ by
      have hval : f 1 = w₀.1 := congrArg Subtype.val h
      have h1 : G.dist (f 1) u ≤ G.dist u (f 0) - 1 := hval ▸ hw₀_dist_u
      omega
    have hw₀_deg : ∃ zH : H.verts, zH ≠ ⟨f 0, hf0_mem⟩ ∧ H.coe.Adj w₀ zH := by
      by_cases hlen1 : qH.length = 1
      · have hw₀_eq_u : w₀ = ⟨u, hu_mem⟩ := by
          simpa [w₀, hlen1] using (qH.getVert_length : qH.getVert qH.length = ⟨u, hu_mem⟩)
        obtain ⟨⟨v₁, v₂, _, hv12, _, _, ha1, ha2, _⟩, _⟩ := hu_inner_H
        by_cases hv1 : v₁ = ⟨f 0, hf0_mem⟩
        · exact ⟨v₂, fun h ↦ hv12 (hv1.trans h.symm), hw₀_eq_u ▸ ha2⟩
        · exact ⟨v₁, hv1, hw₀_eq_u ▸ ha1⟩
      · refine ⟨qH.getVert 2, fun h ↦ ?_, qH.adj_getVert_succ (by omega : 1 < qH.length)⟩
        have := hqH.getVert_injOn (by omega : 2 ≤ qH.length) (by omega : 0 ≤ qH.length)
          (h.trans (Walk.getVert_zero qH).symm); omega
    have hf1_adj : H.coe.Adj ⟨f 0, hf0_mem⟩ ⟨f 1, hf1_mem⟩ :=
      ⟨hf0_mem, hf1_mem, f.map_rel_iff.mpr (by decide)⟩
    exact ⟨⟨⟨f 1, hf1_mem⟩, ⟨f 3, hf3_mem⟩, ⟨y₀, hy₀_mem⟩,
        fun h ↦ f.injective.ne (by decide) (Subtype.mk.inj h),
        fun h ↦ hy₀_not (Subtype.mk.inj h ▸ mem_cycleVerts_cycleEmbedding hG (n := 1) f 1),
        fun h ↦ hy₀_not (Subtype.mk.inj h ▸ mem_cycleVerts_cycleEmbedding hG (n := 1) f 3),
        hf1_adj, ⟨hf0_mem, hf3_mem, f.map_rel_iff.mpr (by decide)⟩,
        ⟨hf0_mem, hy₀_mem, hy₀_adj⟩⟩,
      ⟨⟨f 1, hf1_mem⟩, w₀, hw₀_ne_f1, hf1_adj, hw₀_adj,
        ⟨⟨y₁, hy₁_mem⟩, fun h ↦ hy₁_not (Subtype.mk.inj h ▸
          mem_cycleVerts_cycleEmbedding hG (n := 1) f 0), ⟨hf1_mem, hy₁_mem, hy₁_adj⟩⟩,
        hw₀_deg⟩⟩
  exact hInd.hasThreeInducedCopy (hasThreeInducedCopy_htGraph_of_isInnerNode hTree hu_inner_H
    hf0_inner_H ht_pos (hDistEq ⟨u, hu_mem⟩ ⟨f 0, hf0_mem⟩))

/-- If a unicyclic graph `G` with $4$-cycle `f 0 - f 1 - f 2 - f 3 - f 0` satisfies
`3 ≤ G.degree (f 0)` and `3 ≤ G.degree (f 1)`, and the connected component of
`G - {f 1, f 2, f 3}` containing `f 0` has an inner node `u` of `G` with
`G.dist u (f 0) = 3 * k + 1` or `3 * k + 2`, then `(G.distGraph 3).Connected`. -/
theorem distGraph_three_connected_of_c4_adj_innerNode {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 4 ↪g G)
    (hdeg0 : 3 ≤ G.degree (f 0)) (hdeg1 : 3 ≤ G.degree (f 1))
    {u : V} (hu_not : u ∉ ({f 1, f 2, f 3} : Set V))
    (hu_comp : (G.induce ({f 1, f 2, f 3}ᶜ)).Reachable ⟨u, hu_not⟩
      ⟨f 0, by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨f.injective.ne (by decide), f.injective.ne (by decide),
          f.injective.ne (by decide)⟩⟩)
    (hu_inner : IsInnerNode G u)
    (hdist : ∃ k : ℕ, G.dist u (f 0) = 3 * k + 1 ∨ G.dist u (f 0) = 3 * k + 2) :
    (G.distGraph 3).Connected := by
  obtain ⟨k, hk⟩ := hdist
  exact distGraph_three_connected_of_hasThreeInducedCopy_htGraph_smallCycle hG (le_rfl : 1 ≤ 1) f
    (by omega) (gcd_three_eq_one_of_not_dvd (by omega))
    (hasThreeInducedCopy_htGraph_of_c4_adj_innerNode hG f hdeg0 hdeg1 hu_not hu_comp hu_inner
      (by omega))

/-! #### Pattern Graphs $G_1, G_2, G_3$ and Complete $C_4$ Characterization -/

/-- Directed edge pairs defining $G_1$ ($4$-cycle `0-1-2-3-0` with leaves `0-4,1-5,2-6,3-7`). -/
def c4G1Pairs : List (Fin 8 × Fin 8) :=
  [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 5), (2, 6), (3, 7)]

/-- Unicyclic $C_4$ pattern graph $G_1$ ($4$-cycle with a pendant leaf at every cycle vertex). -/
def c4G1Graph : SimpleGraph (Fin 8) where
  Adj u v := pairAdjBool c4G1Pairs u v = true
  symm := ⟨fun _ _ h ↦ pairAdjBool_iff.mpr (by rw [Sym2.eq_swap]; exact pairAdjBool_iff.mp h)⟩
  loopless := ⟨fun x h ↦ by revert x h; decide⟩

/-- Definitional expansion of `c4G1Graph`. -/
theorem c4G1Graph_def {u v : Fin 8} :
    c4G1Graph.Adj u v ↔ s(u, v) ∈ c4G1Pairs.map fun p ↦ s(p.1, p.2) := pairAdjBool_iff

@[simp, grind =]
theorem c4G1Graph_adj {u v : Fin 8} :
    c4G1Graph.Adj u v ↔ s(u, v) ∈ c4G1Pairs.map fun p ↦ s(p.1, p.2) := pairAdjBool_iff

/-- Decidable adjacency instance on `c4G1Graph`. -/
instance instDecidableRelC4G1GraphAdj : DecidableRel c4G1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (pairAdjBool c4G1Pairs u v = true))

/-- Directed edge pairs defining $G_2$ ($4$-cycle `0-1-2-3-0`, leaves `0-4,1-5`, path `2-6-7`). -/
def c4G2Pairs : List (Fin 8 × Fin 8) :=
  [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 5), (2, 6), (6, 7)]

/-- Unicyclic $C_4$ pattern graph $G_2$ ($4$-cycle with leaves at `0, 1` and $P_3$ at `2`). -/
def c4G2Graph : SimpleGraph (Fin 8) where
  Adj u v := pairAdjBool c4G2Pairs u v = true
  symm := ⟨fun _ _ h ↦ pairAdjBool_iff.mpr (by rw [Sym2.eq_swap]; exact pairAdjBool_iff.mp h)⟩
  loopless := ⟨fun x h ↦ by revert x h; decide⟩

/-- Definitional expansion of `c4G2Graph`. -/
theorem c4G2Graph_def {u v : Fin 8} :
    c4G2Graph.Adj u v ↔ s(u, v) ∈ c4G2Pairs.map fun p ↦ s(p.1, p.2) := pairAdjBool_iff

@[simp, grind =]
theorem c4G2Graph_adj {u v : Fin 8} :
    c4G2Graph.Adj u v ↔ s(u, v) ∈ c4G2Pairs.map fun p ↦ s(p.1, p.2) := pairAdjBool_iff

/-- Decidable adjacency instance on `c4G2Graph`. -/
instance instDecidableRelC4G2GraphAdj : DecidableRel c4G2Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (pairAdjBool c4G2Pairs u v = true))

/-- Directed edge pairs defining $G_3$ ($4$-cycle `0-1-2-3-0`, paths `1-4-5` and `2-6-7`). -/
def c4G3Pairs : List (Fin 8 × Fin 8) :=
  [(0, 1), (1, 2), (2, 3), (3, 0), (1, 4), (4, 5), (2, 6), (6, 7)]

/-- Unicyclic $C_4$ pattern graph $G_3$ ($4$-cycle with length-$2$ paths at `1` and `2`). -/
def c4G3Graph : SimpleGraph (Fin 8) where
  Adj u v := pairAdjBool c4G3Pairs u v = true
  symm := ⟨fun _ _ h ↦ pairAdjBool_iff.mpr (by rw [Sym2.eq_swap]; exact pairAdjBool_iff.mp h)⟩
  loopless := ⟨fun x h ↦ by revert x h; decide⟩

/-- Definitional expansion of `c4G3Graph`. -/
theorem c4G3Graph_def {u v : Fin 8} :
    c4G3Graph.Adj u v ↔ s(u, v) ∈ c4G3Pairs.map fun p ↦ s(p.1, p.2) := pairAdjBool_iff

@[simp, grind =]
theorem c4G3Graph_adj {u v : Fin 8} :
    c4G3Graph.Adj u v ↔ s(u, v) ∈ c4G3Pairs.map fun p ↦ s(p.1, p.2) := pairAdjBool_iff

/-- Decidable adjacency instance on `c4G3Graph`. -/
instance instDecidableRelC4G3GraphAdj : DecidableRel c4G3Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (pairAdjBool c4G3Pairs u v = true))

private lemma c4G1Graph_isUnicyclic : c4G1Graph.IsUnicyclic :=
  isUnicyclic_of_finDegBool (fun _ _ ↦ Iff.rfl)
    (connected_of_chainBool (fun _ _ h ↦ h)
      0 [1, 2, 3, 0, 4, 0, 1, 5, 1, 2, 6, 2, 3, 7] rfl (by decide)) rfl

private lemma c4G2Graph_isUnicyclic : c4G2Graph.IsUnicyclic :=
  isUnicyclic_of_finDegBool (fun _ _ ↦ Iff.rfl)
    (connected_of_chainBool (fun _ _ h ↦ h)
      0 [1, 2, 3, 0, 4, 0, 1, 5, 1, 2, 6, 7] rfl (by decide)) rfl

private lemma c4G3Graph_isUnicyclic : c4G3Graph.IsUnicyclic :=
  isUnicyclic_of_finDegBool (fun _ _ ↦ Iff.rfl)
    (connected_of_chainBool (fun _ _ h ↦ h)
      0 [1, 2, 3, 0, 1, 4, 5, 4, 1, 2, 6, 7] rfl (by decide)) rfl

/-- The $3$-distance graph $D_3(G_1)$ is connected. -/
theorem distGraph_three_c4G1Graph_connected : (c4G1Graph.distGraph 3).Connected :=
  fin_distGraph_three_connected_of_chainBool (fun _ _ ↦ Iff.rfl)
    0 [6, 5, 3, 5, 4, 2, 4, 7, 1] rfl (by decide)

/-- The $3$-distance graph $D_3(G_2)$ is connected. -/
theorem distGraph_three_c4G2Graph_connected : (c4G2Graph.distGraph 3).Connected :=
  fin_distGraph_three_connected_of_chainBool (fun _ _ ↦ Iff.rfl)
    0 [6, 5, 4, 2, 4, 5, 3, 7, 1] rfl (by decide)

/-- The $3$-distance graph $D_3(G_3)$ is connected. -/
theorem distGraph_three_c4G3Graph_connected : (c4G3Graph.distGraph 3).Connected :=
  fin_distGraph_three_connected_of_chainBool (fun _ _ ↦ Iff.rfl)
    0 [5, 2, 5, 0, 6, 4, 3, 7, 1] rfl (by decide)

private lemma c4Pattern_rad {P : SimpleGraph (Fin 8)} [DecidableRel P.Adj] (hP : P.IsUnicyclic)
    (L : List (Fin 8 × Fin 8)) (hAdj : ∀ u v : Fin 8, pairAdjBool L u v = true ↔ P.Adj u v)
    (hCyc : (List.finRange 4).all (fun i ↦ (List.finRange 4).all fun j ↦
      (pairAdjBool L ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ==
        ((i - j).val == 1 || (j - i).val == 1))) = true) :
    ∀ w ∈ cycleVerts P, ∃ u : Fin 8, unicyclicProj hP u ≠ w ∧ 2 ≤ P.dist w u := by
  have hEmb : ∀ i j : Fin 4, P.Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ↔ (cycleGraph 4).Adj i j := by
    intro i j
    simp only [List.all_eq_true, List.mem_finRange, beq_iff_eq] at hCyc
    have h0 := hCyc i trivial j trivial
    rw [← hAdj, cycleGraph_adj']
    cases hb : pairAdjBool L ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ <;> simp_all
  let fc : cycleGraph 4 ↪g P :=
    ⟨⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩, hEmb _ _⟩
  intro w hw; obtain ⟨i, rfl⟩ := exists_index_of_mem_cycleVerts hP (n := 1) fc hw
  refine ⟨fc (i + 2), ?_, ?_⟩
  · rw [unicyclicProj_eq_self_of_mem hP (mem_cycleVerts_cycleEmbedding hP (n := 1) fc (i + 2))]
    exact fc.injective.ne (by fin_cases i <;> decide)
  · have hne : fc i ≠ fc (i + 2) := fc.injective.ne (by fin_cases i <;> decide)
    have hnot : ¬P.Adj (fc i) (fc (i + 2)) := fun h ↦ by
      have hc : (cycleGraph 4).Adj i (i + 2) := fc.map_rel_iff.mp h
      fin_cases i <;> exact absurd hc (by decide)
    have hpos := hP.1.pos_dist_of_ne hne
    have hne1 : P.dist (fc i) (fc (i + 2)) ≠ 1 := fun h1 ↦ hnot (dist_eq_one_iff_adj.mp h1)
    omega

private def rotC4 (k : Fin 4) : cycleGraph 4 ≃g cycleGraph 4 where
  toEquiv := Equiv.addRight k
  map_rel_iff' := fun {i j} ↦ by fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

private def reflC4 : cycleGraph 4 ≃g cycleGraph 4 where
  toEquiv := Equiv.neg (Fin 4)
  map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide

private def swapC4 : cycleGraph 4 ≃g cycleGraph 4 where
  toEquiv :=
    { toFun := fun i ↦ 1 - i
      invFun := fun i ↦ 1 - i
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide

private lemma c4_opposite_deg_two_case {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (fc : cycleGraph 4 ↪g G) (hD3 : (G.distGraph 3).Connected)
    (hd0 : G.degree (fc 0) = 2) (hd2 : G.degree (fc 2) = 2) :
    ∃ k : ℕ, HasThreeInducedCopy (htGraph (3 * k + 1)) G ∨
      HasThreeInducedCopy (htGraph (3 * k + 2)) G := by
  classical
  let H : G.Subgraph := (⊤ : G.Subgraph).induce {v : V | unicyclicProj hG v ≠ fc 2}
  obtain ⟨hTree, _, hInd⟩ := deleteProjFiber_isTree_and_isometric hG (le_rfl : 1 ≤ 1) fc 2
  have hMemH : ∀ v : V, v ≠ fc 2 → v ∈ H.verts := fun v hv ↦ by
    simpa [H, projFiber_eq_singleton_of_degree_eq_two hG (n := 1) fc hd2] using hv
  have hf0_mem : fc 0 ∈ H.verts := hMemH _ (fc.injective.ne (by decide))
  let _ : Nontrivial H.verts := ⟨⟨fc 0, hf0_mem⟩, ⟨fc 1, hMemH _ (fc.injective.ne (by decide))⟩,
    fun h ↦ fc.injective.ne (by decide) (Subtype.mk.inj h)⟩
  have hTwin : ∀ v : V, (G.distGraph 3).Adj (fc 2) v → (G.distGraph 3).Adj (fc 0) v := by
    intro v hv
    have hd2v : G.dist (fc 2) v = 3 := (hG.1.distGraph_adj_iff_of_pos (by omega)).mp hv
    have hvf0 : v ≠ fc 0 := fun h ↦ by
      subst h; have := c4_dist_zero_two hG fc; rw [SimpleGraph.dist_comm] at this; omega
    have hr_ne0 := (projFiber_eq_singleton_of_degree_eq_two hG (n := 1) fc hd0).not.mpr hvf0
    have hr_ne2 := (projFiber_eq_singleton_of_degree_eq_two hG (n := 1) fc hd2).not.mpr hv.ne'
    obtain ⟨ir, hir⟩ := exists_index_of_mem_cycleVerts hG (n := 1) fc
      (unicyclicProj_mem_cycleVerts hG v)
    have hir13 : ir = 1 ∨ ir = 3 := by
      fin_cases ir
      · exact False.elim (hr_ne0 hir.symm)
      · exact Or.inl rfl
      · exact False.elim (hr_ne2 hir.symm)
      · exact Or.inr rfl
    have eq2 := unicyclic_dist_eq_of_proj_ne hG (u := fc 2) (v := v) (by
      rw [unicyclicProj_eq_self_of_mem hG (mem_cycleVerts_cycleEmbedding hG (n := 1) fc 2)]
      exact Ne.symm hr_ne2)
    have eq0 := unicyclic_dist_eq_of_proj_ne hG (u := fc 0) (v := v) (by
      rw [unicyclicProj_eq_self_of_mem hG (mem_cycleVerts_cycleEmbedding hG (n := 1) fc 0)]
      exact Ne.symm hr_ne0)
    rw [unicyclicProj_eq_self_of_mem hG (mem_cycleVerts_cycleEmbedding hG (n := 1) fc 2), ← hir,
      SimpleGraph.dist_self, zero_add, dist_eq_one_iff_adj.mpr (fc.map_rel_iff.mpr (by
        rcases hir13 with rfl | rfl <;> decide))] at eq2
    rw [unicyclicProj_eq_self_of_mem hG (mem_cycleVerts_cycleEmbedding hG (n := 1) fc 0), ← hir,
      SimpleGraph.dist_self, zero_add, dist_eq_one_iff_adj.mpr (fc.map_rel_iff.mpr (by
        rcases hir13 with rfl | rfl <;> decide))] at eq0
    exact (hG.1.distGraph_adj_iff_of_pos (by omega)).mpr (by omega)
  let ret : G.distGraph 3 →g H.coe.distGraph 3 :=
    { toFun := fun v ↦ if hv : v = fc 2 then ⟨fc 0, hf0_mem⟩ else ⟨v, hMemH v hv⟩
      map_rel' := fun {a b} hab ↦ by
        split_ifs with ha hb hb
        · exact False.elim (hab.ne (ha.trans hb.symm))
        · subst ha; exact (hInd.distGraph_adj_iff (le_rfl : 3 ≤ 3)).mpr (hTwin b hab)
        · subst hb
          exact ((hInd.distGraph_adj_iff (le_rfl : 3 ≤ 3)).mpr (hTwin a hab.symm)).symm
        · exact (hInd.distGraph_adj_iff (le_rfl : 3 ≤ 3)).mpr hab }
  have hD3H : (H.coe.distGraph 3).Connected := ⟨fun x y ↦ by
    have hx2 : x.1 ≠ fc 2 := fun h ↦
      (by simpa [H] using x.2 : unicyclicProj hG x.1 ≠ fc 2)
        ((projFiber_eq_singleton_of_degree_eq_two hG (n := 1) fc hd2).mpr h)
    have hy2 : y.1 ≠ fc 2 := fun h ↦
      (by simpa [H] using y.2 : unicyclicProj hG y.1 ≠ fc 2)
        ((projFiber_eq_singleton_of_degree_eq_two hG (n := 1) fc hd2).mpr h)
    have hx : ret x.1 = x := by simp [ret, hx2]
    have hy : ret y.1 = y := by simp [ret, hy2]
    rw [← hx, ← hy]; exact (hD3 x.1 y.1).map ret⟩
  obtain ⟨k, hk | hk⟩ := hasThreeInducedCopy_htGraph_of_isTree_connected hTree hD3H
  · exact ⟨k, Or.inl (hInd.hasThreeInducedCopy hk)⟩
  · exact ⟨k, Or.inr (hInd.hasThreeInducedCopy hk)⟩

private lemma c4_leaf_fibers_one_three_htGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (fc : cycleGraph 4 ↪g G) (hD3 : (G.distGraph 3).Connected)
    (hd0 : 3 ≤ G.degree (fc 0)) (hd1 : 3 ≤ G.degree (fc 1)) (hd2 : G.degree (fc 2) = 2)
    (hleaf1 : ∀ v : V, unicyclicProj hG v = fc 1 → G.dist v (fc 1) ≤ 1)
    (hleaf3 : ∀ v : V, unicyclicProj hG v = fc 3 → G.dist v (fc 3) ≤ 1) :
    ∃ k : ℕ, HasThreeInducedCopy (htGraph (3 * k + 1)) G ∨
      HasThreeInducedCopy (htGraph (3 * k + 2)) G := by
  let H : G.Subgraph := (⊤ : G.Subgraph).induce {v : V | unicyclicProj hG v ≠ fc 2}
  obtain ⟨hTree, hDistEq, hInd⟩ := deleteProjFiber_isTree_and_isometric hG (le_rfl : 1 ≤ 1) fc 2
  have hMemH : ∀ v : V, v ≠ fc 2 → v ∈ H.verts := fun v hv ↦ by
    simpa [H, projFiber_eq_singleton_of_degree_eq_two hG (n := 1) fc hd2] using hv
  have hf0_m : fc 0 ∈ H.verts := hMemH _ (fc.injective.ne (by decide))
  by_cases hex_in : ∃ u : H.verts, IsInnerNode H.coe u ∧ H.coe.dist ⟨fc 0, hf0_m⟩ u % 3 ≠ 0
  · obtain ⟨u, hu_in, hu_mod⟩ := hex_in
    have ht_pos : 1 ≤ H.coe.dist ⟨fc 0, hf0_m⟩ u := by
      by_contra h0; have : H.coe.dist ⟨fc 0, hf0_m⟩ u = 0 := by omega
      rw [this] at hu_mod; exact hu_mod rfl
    obtain ⟨iu, hiu⟩ := exists_index_of_mem_cycleVerts hG (n := 1) fc
      (unicyclicProj_mem_cycleVerts hG u.1)
    have hu_proj0 : unicyclicProj hG u.1 = fc 0 := by
      fin_cases iu
      · exact hiu.symm
      · exact False.elim (not_isInnerNode_of_leaf_fiber hG (n := 1) fc (rIdx := 2) (j := 1)
          (k₀ := 0) (fun iu hne hadj ↦ by
            fin_cases iu
            · rfl
            · exact absurd hadj (by decide)
            · exact False.elim (hne rfl)
            · exact absurd hadj (by decide))
          hleaf1 hiu.symm hu_in)
      · exact False.elim ((by simpa [H] using u.2 : unicyclicProj hG u.1 ≠ fc 2) hiu.symm)
      · exact False.elim (not_isInnerNode_of_leaf_fiber hG (n := 1) fc (rIdx := 2) (j := 3)
          (k₀ := 0) (fun iu hne hadj ↦ by
            fin_cases iu
            · rfl
            · exact absurd hadj (by decide)
            · exact False.elim (hne rfl)
            · exact absurd hadj (by decide))
          hleaf3 hiu.symm hu_in)
    obtain ⟨hu_not, hu_comp⟩ := (c4_proj_zero_iff_reachable_compl hG fc).mp hu_proj0
    have hd_eq : G.dist u.1 (fc 0) = H.coe.dist ⟨fc 0, hf0_m⟩ u := by
      rw [hDistEq, SimpleGraph.dist_comm]
    have hCopy := hasThreeInducedCopy_htGraph_of_c4_adj_innerNode hG fc hd0 hd1 hu_not hu_comp
      (isInnerNode_of_copy H.coeCopy hu_in) (hd_eq ▸ ht_pos)
    refine ⟨G.dist u.1 (fc 0) / 3, ?_⟩; rw [← hd_eq] at hu_mod
    rcases (by omega : G.dist u.1 (fc 0) % 3 = 1 ∨ G.dist u.1 (fc 0) % 3 = 2) with h1 | h2
    · left; rwa [show 3 * (G.dist u.1 (fc 0) / 3) + 1 = G.dist u.1 (fc 0) by omega]
    · right; rwa [show 3 * (G.dist u.1 (fc 0) / 3) + 2 = G.dist u.1 (fc 0) by omega]
  · exfalso; push Not at hex_in
    let S : V → Prop := fun v ↦ v ≠ fc 2 ∧ 3 ∣ G.dist (fc 0) v
    have hClosed : ∀ ⦃x y : V⦄, (G.distGraph 3).Adj x y → S x → S y := by
      intro x y hxy ⟨hx_ne2, hx_dvd⟩
      have hy_ne2 : y ≠ fc 2 := fun hy2 ↦ by
        subst hy2
        have hd3G : G.dist x (fc 2) = 3 := (hG.1.distGraph_adj_iff_of_pos (by omega)).mp hxy
        obtain ⟨ix, hix⟩ := exists_index_of_mem_cycleVerts hG (n := 1) fc
          (unicyclicProj_mem_cycleVerts hG x)
        have heq := unicyclic_dist_eq_of_proj_ne hG (u := x) (v := fc 2) (by
          rw [unicyclicProj_eq_self_of_mem hG (mem_cycleVerts_cycleEmbedding hG (n := 1) fc 2)]
          exact (projFiber_eq_singleton_of_degree_eq_two hG (n := 1) fc hd2).not.mpr hx_ne2)
        rw [unicyclicProj_eq_self_of_mem hG (mem_cycleVerts_cycleEmbedding hG (n := 1) fc 2),
          SimpleGraph.dist_self, add_zero, ← hix] at heq
        fin_cases ix
        · change G.dist x (fc 2) = G.dist x (fc 0) + G.dist (fc 0) (fc 2) at heq
          rw [SimpleGraph.dist_comm (G := G) (u := x) (v := fc 0), c4_dist_zero_two hG fc] at heq
          omega
        · have := hleaf1 x hix.symm
          change G.dist x (fc 2) = G.dist x (fc 1) + G.dist (fc 1) (fc 2) at heq
          rw [dist_eq_one_iff_adj.mpr (fc.map_rel_iff.mpr (by decide))] at heq; omega
        · exact hx_ne2 ((projFiber_eq_singleton_of_degree_eq_two hG (n := 1) fc hd2).mp hix.symm)
        · have := hleaf3 x hix.symm
          change G.dist x (fc 2) = G.dist x (fc 3) + G.dist (fc 3) (fc 2) at heq
          rw [dist_eq_one_iff_adj.mpr (fc.map_rel_iff.mpr (by decide))] at heq; omega
      have hf1_m := hMemH _ (fc.injective.ne (by decide : (1 : Fin 4) ≠ 2))
      have hf3_m := hMemH _ (fc.injective.ne (by decide : (3 : Fin 4) ≠ 2))
      have hr1 : H.coe.Adj ⟨fc 0, hf0_m⟩ ⟨fc 1, hf1_m⟩ :=
        ⟨by simpa [H] using hf0_m, by simpa [H] using hf1_m, fc.map_rel_iff.mpr (by decide)⟩
      have hr3 : H.coe.Adj ⟨fc 0, hf0_m⟩ ⟨fc 3, hf3_m⟩ :=
        ⟨by simpa [H] using hf0_m, by simpa [H] using hf3_m, fc.map_rel_iff.mpr (by decide)⟩
      have hdvdH := isTree_mod_three_step hTree
        (fun h ↦ fc.injective.ne (by decide) (Subtype.mk.inj h)) hr1 hr3
        (fun w hw ↦ Nat.dvd_of_mod_eq_zero (hex_in w hw))
        ((hInd.distGraph_adj_iff (le_rfl : 3 ≤ 3)).mpr hxy :
          (H.coe.distGraph 3).Adj ⟨x, hMemH x hx_ne2⟩ ⟨y, hMemH y hy_ne2⟩)
        (by rwa [hDistEq])
      rw [hDistEq] at hdvdH; exact ⟨hy_ne2, hdvdH⟩
    exact not_connected_of_closed_pred S (x₀ := fc 0) (y₀ := fc 2)
      ⟨fc.injective.ne (by decide), by simp⟩ (fun h ↦ h.1 rfl) hClosed hD3

private lemma c4_single_deg_two_case {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (fc : cycleGraph 4 ↪g G) (hD3 : (G.distGraph 3).Connected)
    (hd0 : 3 ≤ G.degree (fc 0)) (hd1 : 3 ≤ G.degree (fc 1))
    (hd2 : G.degree (fc 2) = 2) (hd3 : 3 ≤ G.degree (fc 3)) :
    (∃ k : ℕ, HasThreeInducedCopy (htGraph (3 * k + 1)) G ∨
      HasThreeInducedCopy (htGraph (3 * k + 2)) G) ∨ HasThreeInducedCopy c4G2Graph G := by
  have buildG2 : ∀ fc' : cycleGraph 4 ↪g G, 3 ≤ G.degree (fc' 0) → 3 ≤ G.degree (fc' 3) →
      (∃ a b : V, a ∉ cycleVerts G ∧ G.Adj (fc' 1) a ∧ b ≠ fc' 1 ∧ G.Adj a b) →
      HasThreeInducedCopy c4G2Graph G := by
    intro fc' h0' h3' ⟨a, b, ha_not, ha_adj, hbf1, hab⟩
    obtain ⟨y₀, hy₀_not, hy₀_adj⟩ :=
      (exists_offCycle_neighbor_iff_three_le_degree hG (n := 1) fc' 0).mpr h0'
    obtain ⟨y₃, hy₃_not, hy₃_adj⟩ :=
      (exists_offCycle_neighbor_iff_three_le_degree hG (n := 1) fc' 3).mpr h3'
    have hCV' := mem_cycleVerts_cycleEmbedding hG (n := 1) fc'
    obtain ⟨hy₀p, hy₀d⟩ := offCycle_neighbor_proj_and_dist hG (hCV' 0) hy₀_not hy₀_adj
    obtain ⟨hy₃p, hy₃d⟩ := offCycle_neighbor_proj_and_dist hG (hCV' 3) hy₃_not hy₃_adj
    obtain ⟨hap, had, hbp, hbd⟩ :=
      offCycle_two_step_proj_and_dist hG (hCV' 1) ha_not ha_adj hbf1 hab
    let g : Fin 8 → V := ![fc' 3, fc' 0, fc' 1, fc' 2, y₃, y₀, a, b]
    let idx : Fin 8 → Fin 4 × ℕ :=
      ![(3, 0), (0, 0), (1, 0), (2, 0), (3, 1), (0, 1), (1, 1), (1, 2)]
    exact hasThreeInducedCopy_of_unicyclic_copy c4G2Graph_isUnicyclic hG
      (copyOfPairsAndProjDist hG fc' c4G2Graph c4G2Pairs (fun _ _ h ↦ pairAdjBool_iff.mp h) g
        (by
          simp only [c4G2Pairs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq]
          exact ⟨fc'.map_rel_iff.mpr (by decide), fc'.map_rel_iff.mpr (by decide),
            fc'.map_rel_iff.mpr (by decide), fc'.map_rel_iff.mpr (by decide),
            hy₃_adj, hy₀_adj, ha_adj, hab⟩)
        idx (by decide) fun i ↦ by
          fin_cases i <;> simp [g, idx, unicyclicProj_eq_self_of_mem hG (hCV' _),
            hy₃p, hy₃d, hy₀p, hy₀d, hap, had, hbp, hbd])
  rcases exists_nonleaf_or_fiber_dist_le_one hG (n := 1) fc 1 with hnl1 | hleaf1
  · exact Or.inr (buildG2 fc hd0 hd3 hnl1)
  · rcases exists_nonleaf_or_fiber_dist_le_one hG (n := 1) fc 3 with hnl3 | hleaf3
    · exact Or.inr (buildG2 (reflC4.toEmbedding.trans fc) hd0 hd1 hnl3)
    · exact Or.inl (c4_leaf_fibers_one_three_htGraph hG fc hD3 hd0 hd1 hd2 hleaf1 hleaf3)

private lemma c4_adj_deg_two_case {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (fc : cycleGraph 4 ↪g G) (hD3 : (G.distGraph 3).Connected)
    (hd0 : 3 ≤ G.degree (fc 0)) (hd1 : 3 ≤ G.degree (fc 1))
    (hd2 : G.degree (fc 2) = 2) (hd3 : G.degree (fc 3) = 2) :
    (∃ k : ℕ, HasThreeInducedCopy (htGraph (3 * k + 1)) G ∨
      HasThreeInducedCopy (htGraph (3 * k + 2)) G) ∨ HasThreeInducedCopy c4G3Graph G := by
  have deg2_leaf : ∀ (fc' : cycleGraph 4 ↪g G), G.degree (fc' 3) = 2 →
      ∀ v : V, unicyclicProj hG v = fc' 3 → G.dist v (fc' 3) ≤ 1 := fun fc' h3' v hv ↦ by
    rw [(projFiber_eq_singleton_of_degree_eq_two hG (n := 1) fc' h3').mp hv, SimpleGraph.dist_self]
    omega
  rcases exists_nonleaf_or_fiber_dist_le_one hG (n := 1) fc 1 with
      ⟨a₁, b₁, ha₁_not, ha₁_adj, hb₁_ne, hab₁⟩ | hleaf1
  · rcases exists_nonleaf_or_fiber_dist_le_one hG (n := 1) fc 0 with
        ⟨a₀, b₀, ha₀_not, ha₀_adj, hb₀_ne, hab₀⟩ | hleaf0
    · right
      have hCV := mem_cycleVerts_cycleEmbedding hG (n := 1) fc
      obtain ⟨ha₀p, ha₀d, hb₀p, hb₀d⟩ :=
        offCycle_two_step_proj_and_dist hG (hCV 0) ha₀_not ha₀_adj hb₀_ne hab₀
      obtain ⟨ha₁p, ha₁d, hb₁p, hb₁d⟩ :=
        offCycle_two_step_proj_and_dist hG (hCV 1) ha₁_not ha₁_adj hb₁_ne hab₁
      let g : Fin 8 → V := ![fc 3, fc 0, fc 1, fc 2, a₀, b₀, a₁, b₁]
      let idx : Fin 8 → Fin 4 × ℕ :=
        ![(3, 0), (0, 0), (1, 0), (2, 0), (0, 1), (0, 2), (1, 1), (1, 2)]
      exact hasThreeInducedCopy_of_unicyclic_copy c4G3Graph_isUnicyclic hG
        (copyOfPairsAndProjDist hG fc c4G3Graph c4G3Pairs (fun _ _ h ↦ pairAdjBool_iff.mp h) g
          (by
            simp only [c4G3Pairs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
              forall_eq]
            exact ⟨fc.map_rel_iff.mpr (by decide), fc.map_rel_iff.mpr (by decide),
              fc.map_rel_iff.mpr (by decide), fc.map_rel_iff.mpr (by decide),
              ha₀_adj, hab₀, ha₁_adj, hab₁⟩)
          idx (by decide) fun i ↦ by
            fin_cases i <;> simp [g, idx, unicyclicProj_eq_self_of_mem hG (hCV _),
              ha₀p, ha₀d, hb₀p, hb₀d, ha₁p, ha₁d, hb₁p, hb₁d])
    · let fcS : cycleGraph 4 ↪g G := swapC4.toEmbedding.trans fc
      exact Or.inl (c4_leaf_fibers_one_three_htGraph hG fcS hD3 hd1 hd0 hd3 hleaf0
        (deg2_leaf fcS hd2))
  · exact Or.inl (c4_leaf_fibers_one_three_htGraph hG fc hD3 hd0 hd1 hd2 hleaf1
      (deg2_leaf fc hd3))

/-- Complete characterization of unicyclic graphs with unique cycle of length $4$ whose
$3$-distance graph is connected. -/
theorem distGraph_three_connected_c4_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) (hlen : c.length = 4) :
    (G.distGraph 3).Connected ↔
      (∃ k : ℕ, HasThreeInducedCopy (htGraph (3 * k + 1)) G ∨
        HasThreeInducedCopy (htGraph (3 * k + 2)) G) ∨
      HasThreeInducedCopy c4G1Graph G ∨
      HasThreeInducedCopy c4G2Graph G ∨
      HasThreeInducedCopy c4G3Graph G := by
  let fc : cycleGraph 4 ↪g G := cycleEmbeddingOfIsCycle hG hc hlen
  refine ⟨fun hD3 ↦ ?_, ?_⟩
  · have tri : ∀ i : Fin 4, G.degree (fc i) = 2 ∨ 3 ≤ G.degree (fc i) := fun i ↦ by
      have := two_le_degree_cycleEmbedding (n := 1) fc i; omega
    by_cases hopp02 : G.degree (fc 0) = 2 ∧ G.degree (fc 2) = 2
    · exact Or.inl (c4_opposite_deg_two_case hG fc hD3 hopp02.1 hopp02.2)
    · by_cases hopp13 : G.degree (fc 1) = 2 ∧ G.degree (fc 3) = 2
      · exact Or.inl (c4_opposite_deg_two_case hG ((rotC4 1).toEmbedding.trans fc) hD3
          hopp13.1 hopp13.2)
      · by_cases hall3 : ∀ i : Fin 4, 3 ≤ G.degree (fc i)
        · right; left
          have hCV := mem_cycleVerts_cycleEmbedding hG (n := 1) fc
          obtain ⟨y₀, hy₀_not, hy₀_adj⟩ :=
            (exists_offCycle_neighbor_iff_three_le_degree hG (n := 1) fc 0).mpr (hall3 0)
          obtain ⟨y₁, hy₁_not, hy₁_adj⟩ :=
            (exists_offCycle_neighbor_iff_three_le_degree hG (n := 1) fc 1).mpr (hall3 1)
          obtain ⟨y₂, hy₂_not, hy₂_adj⟩ :=
            (exists_offCycle_neighbor_iff_three_le_degree hG (n := 1) fc 2).mpr (hall3 2)
          obtain ⟨y₃, hy₃_not, hy₃_adj⟩ :=
            (exists_offCycle_neighbor_iff_three_le_degree hG (n := 1) fc 3).mpr (hall3 3)
          obtain ⟨hy₀p, hy₀d⟩ := offCycle_neighbor_proj_and_dist hG (hCV 0) hy₀_not hy₀_adj
          obtain ⟨hy₁p, hy₁d⟩ := offCycle_neighbor_proj_and_dist hG (hCV 1) hy₁_not hy₁_adj
          obtain ⟨hy₂p, hy₂d⟩ := offCycle_neighbor_proj_and_dist hG (hCV 2) hy₂_not hy₂_adj
          obtain ⟨hy₃p, hy₃d⟩ := offCycle_neighbor_proj_and_dist hG (hCV 3) hy₃_not hy₃_adj
          let g : Fin 8 → V := ![fc 0, fc 1, fc 2, fc 3, y₀, y₁, y₂, y₃]
          let idx : Fin 8 → Fin 4 × ℕ :=
            ![(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1), (2, 1), (3, 1)]
          exact hasThreeInducedCopy_of_unicyclic_copy c4G1Graph_isUnicyclic hG
            (copyOfPairsAndProjDist hG fc c4G1Graph c4G1Pairs (fun _ _ h ↦ pairAdjBool_iff.mp h) g
              (by
                simp only [c4G1Pairs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
                  forall_eq]
                exact ⟨fc.map_rel_iff.mpr (by decide), fc.map_rel_iff.mpr (by decide),
                  fc.map_rel_iff.mpr (by decide), fc.map_rel_iff.mpr (by decide),
                  hy₀_adj, hy₁_adj, hy₂_adj, hy₃_adj⟩)
              idx (by decide) fun i ↦ by
                fin_cases i <;> simp [g, idx, unicyclicProj_eq_self_of_mem hG (hCV _),
                  hy₀p, hy₀d, hy₁p, hy₁d, hy₂p, hy₂d, hy₃p, hy₃d])
        · have single_or_adj :
              (∃ r : Fin 4, G.degree (fc (2 + r)) = 2 ∧ 3 ≤ G.degree (fc (0 + r)) ∧
                3 ≤ G.degree (fc (1 + r)) ∧ 3 ≤ G.degree (fc (3 + r))) ∨
              (∃ r : Fin 4, G.degree (fc (2 + r)) = 2 ∧ G.degree (fc (3 + r)) = 2 ∧
                3 ≤ G.degree (fc (0 + r)) ∧ 3 ≤ G.degree (fc (1 + r))) := by
            rcases tri 0 with h0 | h0 <;> rcases tri 1 with h1 | h1 <;>
              rcases tri 2 with h2 | h2 <;> rcases tri 3 with h3 | h3 <;>
              first
              | exact False.elim (hopp02 ⟨h0, h2⟩) | exact False.elim (hopp13 ⟨h1, h3⟩)
              | exact Or.inl ⟨0, h2, h0, h1, h3⟩ | exact Or.inl ⟨1, h3, h1, h2, h0⟩
              | exact Or.inl ⟨2, h0, h2, h3, h1⟩ | exact Or.inl ⟨3, h1, h3, h0, h2⟩
              | exact Or.inr ⟨0, h2, h3, h0, h1⟩ | exact Or.inr ⟨1, h3, h0, h1, h2⟩
              | exact Or.inr ⟨2, h0, h1, h2, h3⟩ | exact Or.inr ⟨3, h1, h2, h3, h0⟩
              | exact False.elim (hall3 fun i ↦ by fin_cases i <;> dsimp <;> assumption)
          rcases single_or_adj with ⟨r, h2, h0, h1, h3⟩ | ⟨r, h2, h3, h0, h1⟩
          · rcases c4_single_deg_two_case hG ((rotC4 r).toEmbedding.trans fc) hD3 h0 h1 h2 h3
              with hHt | hG2
            · exact Or.inl hHt
            · exact Or.inr (Or.inr (Or.inl hG2))
          · rcases c4_adj_deg_two_case hG ((rotC4 r).toEmbedding.trans fc) hD3 h0 h1 h2 h3
              with hHt | hG3
            · exact Or.inl hHt
            · exact Or.inr (Or.inr (Or.inr hG3))
  · rintro (⟨k, hk | hk⟩ | ⟨f, _⟩ | ⟨f, _⟩ | ⟨f, _⟩)
    · exact distGraph_three_connected_of_hasThreeInducedCopy_htGraph_smallCycle hG (le_rfl : 1 ≤ 1)
        fc (by omega) (gcd_three_eq_one_of_not_dvd (by omega)) hk
    · exact distGraph_three_connected_of_hasThreeInducedCopy_htGraph_smallCycle hG (le_rfl : 1 ≤ 1)
        fc (by omega) (gcd_three_eq_one_of_not_dvd (by omega)) hk
    · exact distGraph_three_connected_of_unicyclic_copy_of_cycle_dist c4G1Graph_isUnicyclic hG
        distGraph_three_c4G1Graph_connected
        (c4Pattern_rad c4G1Graph_isUnicyclic c4G1Pairs (fun _ _ ↦ Iff.rfl) rfl) f
    · exact distGraph_three_connected_of_unicyclic_copy_of_cycle_dist c4G2Graph_isUnicyclic hG
        distGraph_three_c4G2Graph_connected
        (c4Pattern_rad c4G2Graph_isUnicyclic c4G2Pairs (fun _ _ ↦ Iff.rfl) rfl) f
    · exact distGraph_three_connected_of_unicyclic_copy_of_cycle_dist c4G3Graph_isUnicyclic hG
        distGraph_three_c4G3Graph_connected
        (c4Pattern_rad c4G3Graph_isUnicyclic c4G3Pairs (fun _ _ ↦ Iff.rfl) rfl) f

end UnicyclicC4

end Papers.arxiv_2403_06132
