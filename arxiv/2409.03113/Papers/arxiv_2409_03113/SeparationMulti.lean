/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Sym2
public import Papers.arxiv_2409_03113.GraphCoding

import PaperLib.Combinatorics.Graph.Degree
import PaperLib.Combinatorics.SimpleGraph.MetricBall
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# Multigraph Separation Approximation `compApproxMulti` (`arXiv:2409.03113`, Section 5 Remark)

Mathematical properties of the stage-`n` upper-semicomputable approximation `compApproxMulti`
for countable locally finite multigraphs (`NatMultiGraph`), proving monotonicity, lower bound,
stabilization (`exists_compApproxMulti_eq_comp`), and distance characterizations (`Remark 3.2`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence & errata

* `main.tex`: Sec. 3.1 (Prop. 3.1 & Remark 3.2, L242–262) via
  Sec. 5 Remark (`L744–L746`). Errata: None.
-/

public section

open Encodable Denumerable Set
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Multigraph Degree Sum, Edge Balls, and `compApproxMulti` -/

section MultigraphMath

/-- Graph obtained by deleting an edge set `F` from `M.toGraph`. -/
abbrev delM (M : NatMultiGraph) (F : Set (Sym2 ℕ × ℕ)) : Graph ℕ (Sym2 ℕ × ℕ) :=
  M.toGraph.deleteEdges F

theorem mem_delM_verts {M : NatMultiGraph} {F : Set (Sym2 ℕ × ℕ)} {v : ℕ} :
    v ∈ V(delM M F) ↔ v ∈ M.verts := by
  rw [Graph.vertexSet_deleteEdges, M.vertexSet_toGraph]

/-- Unfolding of links in `M.toGraph.deleteEdges E`. -/
theorem NatMultiGraph.deleteEdges_isLink_iff (M : NatMultiGraph) (E : Set (Sym2 ℕ × ℕ))
    {e : Sym2 ℕ × ℕ} {x y : ℕ} :
    (M.toGraph.deleteEdges E).IsLink e x y ↔ e.1 = s(x, y) ∧ e.2 < M.mult x y ∧ e ∉ E := by
  simp [Graph.deleteEdges_isLink, NatMultiGraph.toGraph_isLink, and_assoc]
/-- On `M.toGraph`, `M.toGraph.loopSet v` consists of `(s(v, v), k)` for `k < M.mult v v`. -/
theorem NatMultiGraph.loopSet_toGraph_eq (M : NatMultiGraph) (v : ℕ) :
    M.toGraph.loopSet v = (fun k ↦ (s(v, v), k)) '' {k : ℕ | k < M.mult v v} := by
  ext ⟨s, k⟩; simp only [Graph.mem_loopSet, ← Graph.isLink_self_iff, NatMultiGraph.toGraph_isLink,
    Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
  exact ⟨fun ⟨hs, hk⟩ ↦ ⟨k, hk, hs.symm, rfl⟩, fun ⟨_, hk', hs, hk⟩ ↦ ⟨hs.symm, hk ▸ hk'⟩⟩
/-- Incidence set at `v` in `M.toGraph` as the union over neighbors `w`. -/
theorem NatMultiGraph.incidenceSet_toGraph_eq (M : NatMultiGraph) (v : ℕ) :
    M.toGraph.incidenceSet v = ⋃ w : ℕ, (fun k ↦ (s(v, w), k)) '' {k : ℕ | k < M.mult v w} := by
  ext ⟨s, k⟩; simp only [Graph.mem_incidenceSet, Graph.Inc, NatMultiGraph.toGraph_isLink,
    Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
  exact ⟨fun ⟨w, hs, hk⟩ ↦ ⟨w, k, hk, hs.symm, rfl⟩,
    fun ⟨w, _, hk', hs, hk⟩ ↦ ⟨w, hs.symm, hk ▸ hk'⟩⟩
private theorem sym2_mk_left_injective (v : ℕ) : Function.Injective (fun w : ℕ ↦ s(v, w)) :=
  fun _ _ h ↦ (Sym2.eq_iff.mp h).elim (·.2) fun ⟨h1, h2⟩ ↦ h2.trans h1

/-- When `∀ w ≥ B, M.mult v w = 0`, `M.toGraph.degree v` equals the loop-doubled sum over
`Finset.range B`. -/
theorem NatMultiGraph.degree_toGraph_eq_sum (M : NatMultiGraph) (v : ℕ) {B : ℕ}
    (hB : ∀ w ≥ B, M.mult v w = 0) :
    M.toGraph.degree v = ∑ w ∈ Finset.range B, (if w = v then 2 else 1) * M.mult v w := by
  let emb (w : ℕ) : ℕ ↪ Sym2 ℕ × ℕ := ⟨fun k ↦ (s(v, w), k), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let F := (Finset.range B).biUnion fun w ↦ (Finset.range (M.mult v w)).map (emb w)
  have hinc_eq : M.toGraph.incidenceSet v = (F : Set (Sym2 ℕ × ℕ)) := by
    ext ⟨s, k⟩; simp only [F, M.incidenceSet_toGraph_eq, Set.mem_iUnion, Set.mem_image,
      Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_map, Finset.mem_range,
      Prod.mk.injEq]
    exact ⟨fun ⟨w, k', hk', hs, hk⟩ ↦ ⟨w, by_contra fun hge ↦ absurd
      (hB w (Nat.le_of_not_lt hge) ▸ hk') (Nat.not_lt_zero k'), k', hk', by simp [emb, hs, hk]⟩,
      fun ⟨w, _, k', hk', he⟩ ↦ ⟨w, k', hk', Prod.mk.inj he⟩⟩
  rw [M.toGraph.degree_eq_ncard_add_ncard (hinc_eq ▸ F.finite_toSet)]
  have hloop : (M.toGraph.loopSet v).ncard = M.mult v v := by
    rw [M.loopSet_toGraph_eq, Set.ncard_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
      show {k : ℕ | k < M.mult v v} = ((Finset.range (M.mult v v) : Finset ℕ) : Set ℕ) from by
        ext; simp, Set.ncard_coe_finset, Finset.card_range]
  have hinc : (M.toGraph.incidenceSet v).ncard = ∑ w ∈ Finset.range B, M.mult v w := by
    rw [hinc_eq, Set.ncard_coe_finset, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun w _ ↦ by rw [Finset.card_map, Finset.card_range]
    · intro _ _ _ _ hne; refine Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ ?_
      obtain ⟨_, _, h1⟩ := Finset.mem_map.mp h₁; obtain ⟨_, _, h2⟩ := Finset.mem_map.mp h₂
      exact hne (sym2_mk_left_injective v ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm))
  rw [hinc, hloop, show (∑ w ∈ Finset.range B, (if w = v then 2 else 1) * M.mult v w) =
      ∑ w ∈ Finset.range B, (M.mult v w + if w = v then M.mult v w else 0) from
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  split_ifs with hvB; · rfl
  · rw [hB v (Nat.le_of_not_lt (Finset.mem_range.not.mp hvB)), add_zero]

theorem NatMultiGraph.incidenceSet_finite {M : NatMultiGraph}
    (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite) (v : ℕ) :
    (M.toGraph.incidenceSet v).Finite := by
  classical
  exact if hv : v ∈ M.verts then hloc v (M.vertexSet_toGraph ▸ hv) else by
    rw [Graph.incidenceSet_eq_empty_of_notMem (M.vertexSet_toGraph ▸ hv)]; exact Set.finite_empty

theorem NatMultiGraph.exists_neighbor_bound {M : NatMultiGraph} {v : ℕ}
    (hfin : (M.toGraph.incidenceSet v).Finite) : ∃ B₀ : ℕ, ∀ w ≥ B₀, M.mult v w = 0 := by
  have hS : ({w : ℕ | 0 < M.mult v w} : Set ℕ).Finite :=
    (hfin.preimage (f := fun w ↦ (s(v, w), 0)) fun _ _ _ _ h ↦
      sym2_mk_left_injective v (congrArg Prod.fst h)).subset
      fun w hw ↦ ⟨w, M.toGraph_isLink.mpr ⟨rfl, hw⟩⟩
  obtain ⟨B₀, hB₀⟩ := hS.bddAbove
  exact ⟨B₀ + 1, fun w hw ↦ Nat.eq_zero_of_not_pos fun hp ↦ absurd (hB₀ hp) (by omega)⟩

/-- Vertices of `M` incident in `M.toGraph` to at least one edge of `E`. -/
def multiIncidentVerts (M : NatMultiGraph) (E : Finset (Sym2 ℕ × ℕ)) : Finset ℕ :=
  E.biUnion fun e ↦ let p := sym2NatEquiv e.1
    if e.2 < M.mult p.1 (p.1 + p.2) then {p.1, p.1 + p.2} else ∅

@[simp]
theorem mem_multiIncidentVerts_iff {M : NatMultiGraph} {E : Finset (Sym2 ℕ × ℕ)} {v : ℕ} :
    v ∈ multiIncidentVerts M E ↔ ∃ e ∈ E, M.toGraph.Inc e v := by
  simp only [multiIncidentVerts, Finset.mem_biUnion]; constructor
  · rintro ⟨⟨s, k⟩, heE, hv⟩; have hs := (sym2NatEquiv.symm_apply_apply s).symm
    dsimp only at hv; split_ifs at hv with hk
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact ⟨(s, k), heE, _, M.toGraph_isLink.mpr ⟨hs, hk⟩⟩
      · rw [Finset.mem_singleton] at hv'; subst hv'
        exact ⟨(s, k), heE, _, M.toGraph_isLink.mpr ⟨hs.trans Sym2.eq_swap, M.mult_symm _ _ ▸ hk⟩⟩
    · simp at hv
  · rintro ⟨⟨s, k⟩, heE, w, hlink⟩; obtain ⟨hs, hk⟩ := M.toGraph_isLink.mp hlink; subst hs
    refine ⟨(s(v, w), k), heE, ?_⟩; dsimp only; rw [sym2NatEquiv_mk]
    rcases le_total v w with h | h <;> simp [h, Nat.add_sub_cancel' h, M.mult_symm, hk]

theorem multiIncidentVerts_subset_verts (M : NatMultiGraph) (E : Finset (Sym2 ℕ × ℕ)) :
    (multiIncidentVerts M E : Set ℕ) ⊆ M.verts := fun _ hv ↦
  M.vertexSet_toGraph ▸ (mem_multiIncidentVerts_iff.mp hv).choose_spec.2.vertex_mem

/-- Edges of `M \ F` visited within walks of length `≤ k` starting at `u`. -/
def multiWalkEdgeSet (M : NatMultiGraph) (F : Set (Sym2 ℕ × ℕ)) (u : ℕ) :
    ℕ → Set (Sym2 ℕ × ℕ)
  | 0 => ∅
  | k + 1 => let H := M.toGraph.deleteEdges F
    {e | ∃ (hu : u ∈ V(H)) (w : V(H)), H.toSimpleGraph.edist ⟨u, hu⟩ w ≤ k ∧ H.Inc e w.1}

@[simp] theorem multiWalkEdgeSet_zero (M : NatMultiGraph) (F : Set (Sym2 ℕ × ℕ)) (u : ℕ) :
    multiWalkEdgeSet M F u 0 = ∅ := multiWalkEdgeSet.eq_1 M F u

@[simp] theorem multiWalkEdgeSet_succ (M : NatMultiGraph) (F : Set (Sym2 ℕ × ℕ)) (u k : ℕ) :
    multiWalkEdgeSet M F u (k + 1) = let H := M.toGraph.deleteEdges F
      {e | ∃ (hu : u ∈ V(H)) (w : V(H)), H.toSimpleGraph.edist ⟨u, hu⟩ w ≤ k ∧ H.Inc e w.1} :=
  multiWalkEdgeSet.eq_2 M F u k

theorem multiWalkEdgeSet_mono (M : NatMultiGraph) (F : Set (Sym2 ℕ × ℕ)) (u : ℕ)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : multiWalkEdgeSet M F u k₁ ⊆ multiWalkEdgeSet M F u k₂ := by
  cases k₁ with | zero => exact empty_subset _ | succ _ => cases k₂ with
    | zero => omega
    | succ _ => exact fun _ ⟨hu, w, hle, hinc⟩ ↦
      ⟨hu, w, hle.trans (by exact_mod_cast Nat.le_of_succ_le_succ h), hinc⟩

theorem delM_inter_edgeSet (M : NatMultiGraph) (F : Set (Sym2 ℕ × ℕ)) :
    delM M (F ∩ E(M.toGraph)) = delM M F := Graph.ext (by simp [Graph.vertexSet_deleteEdges])
  fun _ _ _ ↦ by simp only [Graph.deleteEdges_isLink, Set.mem_inter_iff]; exact
    ⟨fun ⟨h, hn⟩ ↦ ⟨h, fun he ↦ hn ⟨he, h.edge_mem⟩⟩, fun ⟨h, hn⟩ ↦ ⟨h, (hn ·.1)⟩⟩

theorem multiWalkEdgeSet_inter_edgeSet (M : NatMultiGraph) (F : Set (Sym2 ℕ × ℕ))
    (u k : ℕ) : multiWalkEdgeSet M (F ∩ E(M.toGraph)) u k = multiWalkEdgeSet M F u k := by
  cases k with | zero => rfl | succ n =>
    exact congrArg (fun H : Graph ℕ (Sym2 ℕ × ℕ) ↦ {e | ∃ (hu : u ∈ V(H)) (w : V(H)),
      H.toSimpleGraph.edist ⟨u, hu⟩ w ≤ n ∧ H.Inc e w.1}) (delM_inter_edgeSet M F)

theorem multi_split_walk {V : Type*} {G : SimpleGraph V} {u w : V} (p : G.Walk u w)
    (k : ℕ) (hk : k ≤ p.length) :
    ∃ z, ∃ q₁ : G.Walk u z, ∃ q₂ : G.Walk z w, q₁.length = k ∧ q₂.length + k = p.length := by
  induction p generalizing k with
  | nil => cases k with | zero => exact ⟨_, .nil, .nil, rfl, rfl⟩ | succ _ => simp at hk
  | cons h p ih =>
    cases k with
    | zero => exact ⟨_, .nil, .cons h p, rfl, by simp⟩
    | succ k => obtain ⟨z, q₁, q₂, h1, _⟩ := ih k (Nat.le_of_succ_le_succ hk)
                exact ⟨z, .cons h q₁, q₂, by simp [h1], by simp; omega⟩

private theorem multi_exists_edist_eq_of_le {V : Type*} {H : SimpleGraph V} {u w : V} {k : ℕ}
    (hk : (k : ℕ∞) ≤ H.edist u w) (hne : H.edist u w ≠ ⊤) : ∃ z, H.edist u z = k := by
  obtain ⟨p, hp⟩ := H.exists_walk_of_edist_ne_top hne
  obtain ⟨z, q₁, q₂, h1, h2⟩ := multi_split_walk p k (by rw [← hp] at hk; exact_mod_cast hk)
  refine ⟨z, le_antisymm (h1 ▸ H.edist_le q₁) (le_of_not_gt fun hlt ↦ ?_)⟩
  have hlen : (k : ℕ∞) + (q₂.length : ℕ∞) = H.edist u w := by
    rw [← hp]; exact_mod_cast (Nat.add_comm q₂.length k ▸ h2)
  have hlt2 : H.edist u z + H.edist z w < H.edist u w := hlen ▸
    ENat.add_lt_add_of_lt_of_le ((H.edist_le q₂).trans_lt (ENat.natCast_lt_top _)).ne
      hlt (H.edist_le q₂)
  exact lt_irrefl _ ((H.edist_triangle (v := z)).trans_lt hlt2)

theorem exists_mem_multiWalkEdgeSet_sdiff_of_edist {M : NatMultiGraph}
    {F : Set (Sym2 ℕ × ℕ)} {v : ℕ} (hv : v ∈ V(delM M F)) {w : V(delM M F)} {n : ℕ}
    (hed : (delM M F).toSimpleGraph.edist ⟨v, hv⟩ w = (n + 1 : ℕ)) :
    ∃ e ∈ multiWalkEdgeSet M F v (n + 1), e ∉ multiWalkEdgeSet M F v n := by
  obtain ⟨p, hp⟩ := (delM M F).toSimpleGraph.exists_walk_of_edist_ne_top
    (by rw [hed]; exact ENat.natCast_ne_top _)
  have hplen : p.length = n + 1 := by exact_mod_cast hp.symm ▸ hed
  obtain ⟨u, q₁, q₂, hq1, hq2⟩ := multi_split_walk p n (by omega)
  cases q₂ with | nil => simp at hq2; omega | @cons _ _ _ hadj q₂' =>
    have hq20 : q₂'.length = 0 := by simp only [SimpleGraph.Walk.length_cons] at hq2; omega
    have hadj' : (delM M F).toSimpleGraph.Adj u w :=
      SimpleGraph.Walk.eq_of_length_eq_zero hq20 ▸ hadj
    obtain ⟨e, he⟩ := hadj'.2
    refine ⟨e, ⟨hv, u, ((delM M F).toSimpleGraph.edist_le q₁).trans (by exact_mod_cast hq1.le),
      he.inc_left⟩, fun hmem ↦ ?_⟩
    cases n with | zero => simp at hmem | succ n' =>
      obtain ⟨_, z, hz, _, hlz⟩ := hmem
      rcases (delM M F).eq_or_eq_of_isLink_of_isLink hlz he with hzu | hzw
      · obtain rfl : z = u := Subtype.ext hzu
        have htri := ((delM M F).toSimpleGraph.edist_triangle (v := z)).trans
          (add_le_add hz ((delM M F).toSimpleGraph.edist_le (SimpleGraph.Walk.cons hadj' .nil)))
        rw [hed] at htri; exact absurd (by exact_mod_cast htri : n' + 2 ≤ n' + 1) (by omega)
      · obtain rfl : z = w := Subtype.ext hzw
        rw [hed] at hz; exact absurd (by exact_mod_cast hz : n' + 2 ≤ n') (by omega)

theorem multiWalkEdgeSet_stable_imp {M : NatMultiGraph} {F : Set (Sym2 ℕ × ℕ)} {v : ℕ}
    (hv : v ∈ V(delM M F)) {n : ℕ}
    (heq : multiWalkEdgeSet M F v (n + 1) = multiWalkEdgeSet M F v n) :
    (∀ w : V(delM M F), (delM M F).toSimpleGraph.edist ⟨v, hv⟩ w ≠ (n + 1 : ℕ)) ∧
    (∀ w : V(delM M F), (delM M F).toSimpleGraph.Reachable ⟨v, hv⟩ w →
      (delM M F).toSimpleGraph.edist ⟨v, hv⟩ w ≤ n) ∧
    (∀ m ≥ n, multiWalkEdgeSet M F v m = multiWalkEdgeSet M F v n) := by
  have hno : ∀ w, (delM M F).toSimpleGraph.edist ⟨v, hv⟩ w ≠ (n + 1 : ℕ) := fun w hed ↦
    let ⟨_, he1, he0⟩ := exists_mem_multiWalkEdgeSet_sdiff_of_edist hv hed; he0 (heq ▸ he1)
  have hle : ∀ w, (delM M F).toSimpleGraph.Reachable ⟨v, hv⟩ w →
      (delM M F).toSimpleGraph.edist ⟨v, hv⟩ w ≤ n := fun w hr ↦ by
    by_contra hgt; push Not at hgt; obtain ⟨z, hz⟩ := multi_exists_edist_eq_of_le
      (Order.add_one_le_of_lt hgt) (SimpleGraph.edist_ne_top_iff_reachable.mpr hr); exact hno z hz
  refine ⟨hno, hle, fun m hm ↦ ?_⟩
  induction m, hm using Nat.le_induction with | base => rfl | succ _ _ _ =>
    refine Subset.antisymm (fun _ ⟨_, u, hu, hinc⟩ ↦ ?_) (multiWalkEdgeSet_mono M F v (by omega))
    rw [← heq]; exact ⟨hv, u, hle u (SimpleGraph.edist_ne_top_iff_reachable.mp
      (lt_of_le_of_lt hu (ENat.natCast_lt_top _)).ne), hinc⟩

/-- Edges of `M` whose endpoints both lie within graph distance `r` from `v₀`. -/
def ballEdgesM (M : NatMultiGraph) (v₀ r : ℕ) : Set (Sym2 ℕ × ℕ) :=
  {e | ∃ (hv : v₀ ∈ V(M.toGraph)) (x y : V(M.toGraph)),
    M.toGraph.toSimpleGraph.edist ⟨v₀, hv⟩ x ≤ r ∧
    M.toGraph.toSimpleGraph.edist ⟨v₀, hv⟩ y ≤ r ∧ M.toGraph.IsLink e x.1 y.1}

@[simp]
theorem mem_ballEdgesM_iff {M : NatMultiGraph} {v₀ r : ℕ} {e : Sym2 ℕ × ℕ} :
    e ∈ ballEdgesM M v₀ r ↔ ∃ (hv : v₀ ∈ V(M.toGraph)) (x y : V(M.toGraph)),
      M.toGraph.toSimpleGraph.edist ⟨v₀, hv⟩ x ≤ r ∧
      M.toGraph.toSimpleGraph.edist ⟨v₀, hv⟩ y ≤ r ∧ M.toGraph.IsLink e x.1 y.1 := Iff.rfl

/-- Active vertices in `multiIncidentVerts M E` at approximation stage `n`. -/
noncomputable def compApproxActiveMulti (M : NatMultiGraph) (n : ℕ) (E : Finset (Sym2 ℕ × ℕ)) :
    Finset ℕ := by
  classical
  exact (multiIncidentVerts M E).filter fun v ↦
    multiWalkEdgeSet M E v (n + 1) ≠ multiWalkEdgeSet M E v n

@[simp]
theorem mem_compApproxActiveMulti {M : NatMultiGraph} {n : ℕ} {E : Finset (Sym2 ℕ × ℕ)} {v : ℕ} :
    v ∈ compApproxActiveMulti M n E ↔ v ∈ multiIncidentVerts M E ∧
      multiWalkEdgeSet M E v (n + 1) ≠ multiWalkEdgeSet M E v n := by
  classical
  simp [compApproxActiveMulti]

/-- Ball-overlap relation generating equivalence classes at stage `n`. -/
def compApproxRelMulti (M : NatMultiGraph) (n : ℕ) (E : Finset (Sym2 ℕ × ℕ)) (u v : ℕ) : Prop :=
  (multiWalkEdgeSet M E u (n + 1) ∩ multiWalkEdgeSet M E v (n + 1)).Nonempty

@[simp]
theorem compApproxRelMulti_iff {M : NatMultiGraph} {n : ℕ} {E : Finset (Sym2 ℕ × ℕ)} {u v : ℕ} :
    compApproxRelMulti M n E u v ↔
      (multiWalkEdgeSet M E u (n + 1) ∩ multiWalkEdgeSet M E v (n + 1)).Nonempty := Iff.rfl

/-- Setoid generated by `compApproxRelMulti` on `compApproxActiveMulti`. -/
noncomputable def compApproxSetoidMulti (M : NatMultiGraph) (n : ℕ)
    (E : Finset (Sym2 ℕ × ℕ)) : Setoid {v : ℕ // v ∈ compApproxActiveMulti M n E} where
  r u v := Relation.EqvGen
    (fun a b : {v : ℕ // v ∈ compApproxActiveMulti M n E} ↦ compApproxRelMulti M n E a.1 b.1) u v
  iseqv := Relation.EqvGen.is_equivalence _

@[simp]
theorem compApproxSetoidMulti_r (M : NatMultiGraph) (n : ℕ) (E : Finset (Sym2 ℕ × ℕ))
    (u v : {v : ℕ // v ∈ compApproxActiveMulti M n E}) :
    (compApproxSetoidMulti M n E).r u v ↔ Relation.EqvGen
      (fun a b : {v : ℕ // v ∈ compApproxActiveMulti M n E} ↦ compApproxRelMulti M n E a.1 b.1)
      u v := Iff.rfl

private theorem natFind_eq_sInf {S : Set ℕ} [DecidablePred (· ∈ S)] (h : S.Nonempty) :
    Nat.find h = sInf S :=
  le_antisymm (Nat.find_min' h (Nat.sInf_mem h)) (Nat.sInf_le (Nat.find_spec h))

/-- Mathematical stage-`n` upper approximation `comp_{M, n}(E)` to `M.comp E`. -/
noncomputable def compApproxMulti (M : NatMultiGraph) (n : ℕ) (E : Finset (Sym2 ℕ × ℕ)) : ℕ := by
  classical
  exact if (multiIncidentVerts M E).Nonempty then
    Nat.card (Quotient (compApproxSetoidMulti M n E))
  else if h : M.verts.Nonempty then
    if multiWalkEdgeSet M E (Nat.find h) (n + 1) ≠ multiWalkEdgeSet M E (Nat.find h) n
    then 1 else 0
  else 0

theorem compApproxMulti_eq_of_nonempty {M : NatMultiGraph} (n : ℕ) {E : Finset (Sym2 ℕ × ℕ)}
    (hinc : (multiIncidentVerts M E).Nonempty) :
    compApproxMulti M n E = Nat.card (Quotient (compApproxSetoidMulti M n E)) := by
  classical
  simp only [compApproxMulti, ite_eq_left_iff.mpr fun h ↦ absurd hinc h]

theorem compApproxMulti_eq_zero_of_empty_verts {M : NatMultiGraph} (n : ℕ)
    {E : Finset (Sym2 ℕ × ℕ)} (hinc : ¬ (multiIncidentVerts M E).Nonempty)
    (hV : ¬ M.verts.Nonempty) : compApproxMulti M n E = 0 := by
  classical
  simp only [compApproxMulti, hinc, hV, ↓reduceIte, ↓reduceDIte]

theorem compApproxMulti_eq_zero_of_stable {M : NatMultiGraph} (n : ℕ) {E : Finset (Sym2 ℕ × ℕ)}
    (hinc : ¬ (multiIncidentVerts M E).Nonempty) (hV : M.verts.Nonempty)
    (hst : multiWalkEdgeSet M E (sInf M.verts) (n + 1) =
      multiWalkEdgeSet M E (sInf M.verts) n) : compApproxMulti M n E = 0 := by
  classical
  simp only [compApproxMulti, hinc, hV, ↓reduceIte, ↓reduceDIte, natFind_eq_sInf hV, hst,
    ne_eq, not_true_eq_false]

theorem compApproxMulti_eq_one_of_unstable {M : NatMultiGraph} (n : ℕ) {E : Finset (Sym2 ℕ × ℕ)}
    (hinc : ¬ (multiIncidentVerts M E).Nonempty) (hV : M.verts.Nonempty)
    (hst : multiWalkEdgeSet M E (sInf M.verts) (n + 1) ≠
      multiWalkEdgeSet M E (sInf M.verts) n) : compApproxMulti M n E = 1 := by
  classical
  simp only [compApproxMulti, hinc, hV, ↓reduceIte, ↓reduceDIte, natFind_eq_sInf hV,
    ne_eq, hst, not_false_eq_true]

private theorem reachable_of_compApproxRelMulti {M : NatMultiGraph} {E : Finset (Sym2 ℕ × ℕ)}
    {n u v : ℕ} (h : compApproxRelMulti M n E u v) : (delM M E).Reachable u v := by
  obtain ⟨e, ⟨_, x, hx, a, ha⟩, ⟨_, y, hy, b, hb⟩⟩ := h
  have r1 := Graph.toSimpleGraph_reachable_iff.mp (SimpleGraph.edist_ne_top_iff_reachable.mp
    (lt_of_le_of_lt hx (ENat.natCast_lt_top n)).ne)
  have r3 := (Graph.toSimpleGraph_reachable_iff.mp (SimpleGraph.edist_ne_top_iff_reachable.mp
    (lt_of_le_of_lt hy (ENat.natCast_lt_top n)).ne)).symm
  rcases (delM M E).eq_or_eq_of_isLink_of_isLink ha hb with hxy | hxy
  · obtain rfl : x = y := Subtype.ext hxy; exact r1.trans r3
  · exact (r1.trans (hxy ▸ hb.symm.reachable)).trans r3
private theorem same_component_of_eqvGen_active {M : NatMultiGraph} {E : Finset (Sym2 ℕ × ℕ)}
    {n : ℕ} {u v : {x : ℕ // x ∈ compApproxActiveMulti M n E}}
    (h : (compApproxSetoidMulti M n E).r u v) : (delM M E).Reachable u.1 v.1 := by
  have hu : u.1 ∈ V(delM M E) :=
    mem_delM_verts.mpr (multiIncidentVerts_subset_verts M E (Finset.mem_filter.mp u.2).1)
  have hN : Relation.EqvGen (compApproxRelMulti M n E) u.1 v.1 := by
    change Relation.EqvGen _ u v at h; clear hu; induction h with
    | rel _ _ hab => exact .rel _ _ hab | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih | trans _ _ _ _ _ i1 i2 => exact .trans _ _ _ i1 i2
  exact eqvGen_imp_reachable (fun r ↦ reachable_of_compApproxRelMulti r) hu hN
private theorem compApproxRelMulti_of_edist_le {M : NatMultiGraph} {E : Finset (Sym2 ℕ × ℕ)}
    {k : ℕ} {u v : ℕ} {hu : u ∈ V(delM M E)} {hv : v ∈ V(delM M E)} (hne : u ≠ v)
    (hed : (delM M E).toSimpleGraph.edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ 2 * k + 1) :
    compApproxRelMulti M k E u v := by
  obtain ⟨q, hq⟩ := (delM M E).toSimpleGraph.exists_walk_of_edist_ne_top
    (lt_of_le_of_lt hed (ENat.natCast_lt_top _)).ne
  have hqlen : q.length ≤ 2 * k + 1 := by exact_mod_cast (hq.symm ▸ hed)
  obtain ⟨z, q₁, q₂, h1, h2⟩ := multi_split_walk q (min k (q.length - 1))
    (by cases q with | nil => exact absurd rfl hne | cons _ _ => simp)
  cases q₂ with
  | nil => cases q with | nil => exact absurd rfl hne | cons _ _ => simp at h2; omega
  | @cons _ w _ hadj q₂' =>
    simp only [SimpleGraph.Walk.length_cons] at h2
    have h2' : q₂'.length ≤ k := by
      rcases min_choice k (q.length - 1) with hm | hm <;> rw [hm] at h2 <;> omega
    obtain ⟨e, he⟩ := hadj.2
    exact ⟨e, ⟨hu, z, ((delM M E).toSimpleGraph.edist_le q₁).trans
      (by exact_mod_cast h1.symm ▸ min_le_left _ _), he.inc_left⟩, ⟨hv, w, by
        rw [SimpleGraph.edist_comm]; exact ((delM M E).toSimpleGraph.edist_le q₂').trans
          (by exact_mod_cast h2'), he.inc_right⟩⟩
private theorem compApproxActiveMulti_antitone (M : NatMultiGraph) (E : Finset (Sym2 ℕ × ℕ))
    {m n : ℕ} (h : m ≤ n) : compApproxActiveMulti M n E ⊆ compApproxActiveMulti M m E :=
  fun _ hv ↦ by
  simp only [compApproxActiveMulti, Finset.mem_filter] at hv ⊢; refine ⟨hv.1, fun heq ↦ hv.2 ?_⟩
  have hst := (multiWalkEdgeSet_stable_imp (mem_delM_verts.mpr
    (multiIncidentVerts_subset_verts M E hv.1)) heq).2.2
  exact (hst (n + 1) (by omega)).trans (hst n h).symm

/-- `compApproxMulti M n E` is non-increasing in `n` (Proposition 3.1). -/
theorem compApproxMulti_antitone (M : NatMultiGraph) (E : Finset (Sym2 ℕ × ℕ)) :
    Antitone (fun n ↦ compApproxMulti M n E) := by
  classical
  refine antitone_nat_of_succ_le fun n ↦ ?_; by_cases hinc : (multiIncidentVerts M E).Nonempty
  · simp only [compApproxMulti, ite_eq_left_iff.mpr fun h ↦ absurd hinc h,
      Nat.card_eq_fintype_card]
    refine Fintype.card_le_of_injective (fun q : Quotient (compApproxSetoidMulti M (n + 1) E) ↦
        (⟦⟨q.out.1, compApproxActiveMulti_antitone M E (Nat.le_succ n) q.out.2⟩⟧ :
          Quotient (compApproxSetoidMulti M n E))) fun q₁ q₂ heq ↦ ?_
    have hrn := Quotient.exact heq; rw [← q₁.out_eq, ← q₂.out_eq]; apply Quotient.sound
    by_cases hall : ∀ w : {x // x ∈ compApproxActiveMulti M n E}, (compApproxSetoidMulti M n E).r
        ⟨q₁.out.1, compApproxActiveMulti_antitone M E (Nat.le_succ n) q₁.out.2⟩ w →
        w.1 ∈ compApproxActiveMulti M (n + 1) E
    · have hrec : ∀ a b : {x // x ∈ compApproxActiveMulti M n E},
          (compApproxSetoidMulti M n E).r a b → (compApproxSetoidMulti M n E).r
            ⟨q₁.out.1, compApproxActiveMulti_antitone M E (Nat.le_succ n) q₁.out.2⟩ a →
          ∀ ha hb, (compApproxSetoidMulti M (n + 1) E).r ⟨a.1, ha⟩ ⟨b.1, hb⟩ :=
        fun a b hab hqa ha hb ↦ by
        change Relation.EqvGen _ a b at hab
        induction hab with
        | refl _ => exact .refl _
        | rel _ _ hxy =>
          exact .rel _ _ ⟨hxy.choose, multiWalkEdgeSet_mono M _ _ (Nat.le_succ _)
            hxy.choose_spec.1, multiWalkEdgeSet_mono M _ _ (Nat.le_succ _) hxy.choose_spec.2⟩
        | symm _ _ hxy ih => exact .symm _ _ (ih (.trans _ _ _ hqa (.symm _ _ hxy)) hb ha)
        | trans _ y _ hxy _ i1 i2 =>
          have hqy : (compApproxSetoidMulti M n E).r ⟨q₁.out.1, _⟩ y := .trans _ _ _ hqa hxy
          exact .trans _ _ _ (i1 hqa ha (hall y hqy)) (i2 hqy (hall y hqy) hb)
      exact hrec _ _ hrn (.refl _) q₁.out.2 q₂.out.2
    · push Not at hall; obtain ⟨w, hqw, hw_not⟩ := hall
      have hw_stab : multiWalkEdgeSet M E w.1 (n + 2) = multiWalkEdgeSet M E w.1 (n + 1) := by
        have hmem := w.2; simp only [compApproxActiveMulti, Finset.mem_filter] at hmem hw_not
        by_contra hne; exact hw_not ⟨hmem.1, hne⟩
      have hr₁ := same_component_of_eqvGen_active hqw
      have hr₂ := same_component_of_eqvGen_active (.trans _ _ _ (.symm _ _ hqw) hrn)
      have hst := (multiWalkEdgeSet_stable_imp hr₁.right_mem hw_stab).2.1
      have hed12 : (delM M E).toSimpleGraph.edist ⟨q₁.out.1, hr₁.left_mem⟩
          ⟨q₂.out.1, hr₂.right_mem⟩ ≤ 2 * (n + 1) + 1 :=
        (delM M E).toSimpleGraph.edist_triangle.trans ((add_le_add (SimpleGraph.edist_comm
          (G := (delM M E).toSimpleGraph) ▸ hst _ hr₁.symm.toSimpleGraph_reachable)
          (hst _ hr₂.toSimpleGraph_reachable)).trans (by norm_cast; omega))
      by_cases huv : q₁.out.1 = q₂.out.1
      · exact Subtype.ext huv ▸ .refl _
      · exact .rel _ _ (compApproxRelMulti_of_edist_le huv hed12)
  · simp only [compApproxMulti, ite_eq_right_iff.mpr fun h ↦ absurd h hinc]
    split_ifs with hv h1 h2 <;> try omega
    have hst := (multiWalkEdgeSet_stable_imp (mem_delM_verts.mpr (Nat.find_spec hv))
      (not_not.mp h2)).2.2
    exact absurd ((hst (n + 2) (by omega)).trans (hst (n + 1) (by omega)).symm) h1

theorem delM_incidenceSet_finite {M : NatMultiGraph}
    (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite) (F : Set (Sym2 ℕ × ℕ))
    (v : ℕ) : ((delM M F).incidenceSet v).Finite :=
  (M.incidenceSet_finite hloc v).subset fun _ he ↦ (Graph.deleteEdges_inc.mp he).1

theorem multi_toSimpleGraph_neighborSet_finite {G : Graph ℕ (Sym2 ℕ × ℕ)}
    (hloc : ∀ v ∈ V(G), (G.incidenceSet v).Finite) (x : V(G)) :
    (G.toSimpleGraph.neighborSet x).Finite := by
  have _ : Finite (G.incidenceSet x.1) := (hloc x.1 x.2).to_subtype
  refine Finite.of_injective (fun y : G.toSimpleGraph.neighborSet x ↦ (⟨Classical.choose y.2.2,
    ⟨y.1.1, Classical.choose_spec y.2.2⟩⟩ : G.incidenceSet x.1)) fun ⟨_, hy₁⟩ ⟨_, hy₂⟩ h ↦ ?_
  have h1 := Classical.choose_spec hy₁.2; have h2 := Classical.choose_spec hy₂.2
  rw [show Classical.choose hy₁.2 = Classical.choose hy₂.2 from congrArg Subtype.val h] at h1
  exact Subtype.ext (Subtype.ext (h1.right_unique h2))

theorem ballEdgesM_finite {M : NatMultiGraph}
    (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite) (v₀ r : ℕ) :
    (ballEdgesM M v₀ r).Finite := by
  by_cases hv₀ : v₀ ∈ V(M.toGraph)
  · let _ : M.toGraph.toSimpleGraph.LocallyFinite := fun x ↦
      (multi_toSimpleGraph_neighborSet_finite hloc x).fintype
    exact ((M.toGraph.toSimpleGraph.finite_metricBall ⟨v₀, hv₀⟩ r).biUnion fun x _ ↦
      hloc x.1 x.2).subset fun _ ⟨_, x, _, hx, _, hl⟩ ↦
        Set.mem_biUnion (SimpleGraph.mem_metricBall_iff.mpr hx) hl.inc_left
  · have : ballEdgesM M v₀ r = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h, _⟩ ↦ hv₀ h
    rw [this]; exact Set.finite_empty

theorem multi_exists_edist_eq_of_infinite_component {M : NatMultiGraph}
    (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite) (F : Set (Sym2 ℕ × ℕ))
    {u : ℕ} (hu : u ∈ V(delM M F)) (hinf : E(((delM M F).connectedComponentOf u hu).1).Infinite)
    (k : ℕ) :
    ∃ (w : ℕ) (hw : w ∈ V(delM M F)), (delM M F).toSimpleGraph.edist ⟨u, hu⟩ ⟨w, hw⟩ = k := by
  let H := delM M F; let C := H.connectedComponentOf u hu
  let _ : H.toSimpleGraph.LocallyFinite := fun x ↦
    (multi_toSimpleGraph_neighborSet_finite
      (fun v _ ↦ delM_incidenceSet_finite hloc _ v) x).fintype
  have hVinf : V(C.1).Infinite := Graph.infinite_vertexSet_of_infinite_edgeSet_of_locallyFinite
    (fun x _ ↦ (delM_incidenceSet_finite hloc _ x).subset fun _ he ↦ he.mono C.2.le) hinf
  obtain ⟨w, hw_diff⟩ := (hVinf.sdiff
    ((SimpleGraph.finite_metricBall H.toSimpleGraph ⟨u, hu⟩ k).image Subtype.val)).nonempty
  have hw : w ∈ V(H) := C.2.le.vertexSet_mono hw_diff.1
  obtain ⟨z, hz⟩ := multi_exists_edist_eq_of_le (le_of_not_gt fun hlt ↦ hw_diff.2 ⟨⟨w, hw⟩,
    H.toSimpleGraph.mem_metricBall_iff.mpr hlt.le, rfl⟩)
    (SimpleGraph.edist_ne_top_iff_reachable.mpr
      ((Graph.toSimpleGraph_reachable_iff (u := ⟨u, hu⟩) (v := ⟨w, hw⟩)).mpr
        ((H.mem_vertexSet_connectedComponentOf_iff hu).mp hw_diff.1)))
  exact ⟨z.1, z.2, hz⟩
private theorem exists_incident_in_component {M : NatMultiGraph} (hconn : M.toGraph.Connected)
    {E : Finset (Sym2 ℕ × ℕ)} (hinc : (multiIncidentVerts M E).Nonempty)
    (C : (delM M E).ConnectedComponent) : ∃ u ∈ V(C.1), u ∈ multiIncidentVerts M E := by
  obtain ⟨u₀, hu₀C⟩ := C.2.nonempty; obtain ⟨vE, hvE⟩ := hinc
  have aux : ∀ {a b : ℕ}, M.toGraph.Walk a b → a ∈ V(C.1) → b ∈ multiIncidentVerts M E →
      ∃ u ∈ V(C.1), u ∈ multiIncidentVerts M E := fun p ↦ by
    induction p with | nil => exact fun ha hb ↦ ⟨_, ha, hb⟩ | @cons a _ _ e hax _ ih =>
      intro ha hb; by_cases heE : e ∈ E
      · exact ⟨a, ha, mem_multiIncidentVerts_iff.mpr ⟨e, heE, hax.inc_left⟩⟩
      · exact ih (C.2.isClosedSubgraph.mem_vertexSet_of_reachable ha ((M.deleteEdges_isLink_iff
          (E : Set _)).mpr ⟨(M.toGraph_isLink.mp hax).1, (M.toGraph_isLink.mp hax).2,
            heE⟩).reachable) hb
  exact (hconn.reachable (C.2.le.vertexSet_mono hu₀C)
    (M.vertexSet_toGraph ▸ multiIncidentVerts_subset_verts M E hvE)).elim fun p ↦ aux p hu₀C hvE
private theorem exists_active_in_infComp {M : NatMultiGraph} (hconn : M.toGraph.Connected)
    (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite)
    {E : Finset (Sym2 ℕ × ℕ)} (hinc : (multiIncidentVerts M E).Nonempty) (n : ℕ)
    (C : {C : (delM M E).ConnectedComponent // E(C.1).Infinite}) :
    ∃ u ∈ compApproxActiveMulti M n E, u ∈ V(C.1.1) := by
  obtain ⟨u, huC, huinc⟩ := exists_incident_in_component hconn hinc C.1
  obtain ⟨_, _, hdw⟩ := multi_exists_edist_eq_of_infinite_component hloc E
    (C.1.2.le.vertexSet_mono huC) (C.1.eq_connectedComponentOf huC ▸ C.2) (n + 1)
  exact ⟨u, Finset.mem_filter.mpr ⟨huinc, fun heq ↦
    let ⟨_, he1, he0⟩ := exists_mem_multiWalkEdgeSet_sdiff_of_edist _ hdw; he0 (heq ▸ he1)⟩, huC⟩
private theorem inf_comp_disjoint_multiIncident {M : NatMultiGraph} (hconn : M.toGraph.Connected)
    {E : Finset (Sym2 ℕ × ℕ)} (hinc : ¬ (multiIncidentVerts M E).Nonempty) :
    ((E : Set (Sym2 ℕ × ℕ)) ∩ E(M.toGraph) = ∅) ∧
      (E(M.toGraph).Finite → M.comp E = 0) ∧ (E(M.toGraph).Infinite → M.comp E = 1) := by
  have hinter : (E : Set (Sym2 ℕ × ℕ)) ∩ E(M.toGraph) = ∅ := by
    ext e; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_empty_iff_false, iff_false]
    rintro ⟨heE, heM⟩; obtain ⟨u, _, huv⟩ := M.toGraph.exists_isLink_of_mem_edgeSet heM
    exact hinc ⟨u, mem_multiIncidentVerts_iff.mpr ⟨e, heE, huv.inc_left⟩⟩
  refine ⟨hinter, fun hEfin ↦ ?_, fun hEinf ↦ ?_⟩
  · rw [NatMultiGraph.comp_def, Graph.compCountNat_def, ← Graph.infCompCount_inter_edgeSet,
      hinter, Graph.infCompCount_empty]
    have _ : IsEmpty {C : M.toGraph.ConnectedComponent // E(C.1).Infinite} :=
      ⟨fun ⟨C, hC⟩ ↦ hC (hEfin.subset C.2.le.edgeSet_mono)⟩; simp
  · rw [NatMultiGraph.comp_def, Graph.compCountNat_def, ← Graph.infCompCount_inter_edgeSet,
      hinter, ← Graph.compCountNat_def]
    have h1 := hconn.one_le_compCountNat hEinf Set.finite_empty
    have hle : M.toGraph.infCompCount ∅ ≤ 1 := by
      rw [Graph.infCompCount_empty]
      have _ : Subsingleton {C : M.toGraph.ConnectedComponent // E(C.1).Infinite} :=
        ⟨fun ⟨C₁, _⟩ ⟨C₂, _⟩ ↦ Subtype.ext <| by
          obtain ⟨x, hx₁⟩ := C₁.2.nonempty; obtain ⟨y, hy₂⟩ := C₂.2.nonempty
          exact Graph.ConnectedComponent.eq_of_mem_of_mem hx₁
            (C₂.2.isClosedSubgraph.mem_vertexSet_of_reachable hy₂
              (hconn.reachable (C₂.2.le.vertexSet_mono hy₂) (C₁.2.le.vertexSet_mono hx₁)))⟩
      exact ENat.card_le_one
    rw [← hconn.cast_compCountNat_eq Set.finite_empty] at hle
    exact le_antisymm (by exact_mod_cast hle) h1
private theorem compApproxMulti_eq_one_of_disjoint_infinite {M : NatMultiGraph}
    (hconn : M.toGraph.Connected) (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite)
    {E : Finset (Sym2 ℕ × ℕ)} (hinc : ¬ (multiIncidentVerts M E).Nonempty)
    (hinter : (E : Set (Sym2 ℕ × ℕ)) ∩ E(M.toGraph) = ∅) (hEinf : E(M.toGraph).Infinite)
    (n : ℕ) : compApproxMulti M n E = 1 := by
  classical
  have hv : M.verts.Nonempty := M.vertexSet_toGraph ▸ hconn.nonempty
  have hv0 : Nat.find hv ∈ V(delM M E) := mem_delM_verts.mpr (Nat.find_spec hv)
  have heqH : ((delM M E).connectedComponentOf (Nat.find hv) hv0).1 = M.toGraph :=
    Graph.Connected.ext_of_isClosedSubgraph (Graph.IsClosedSubgraph.mk'
      (((delM M E).connectedComponentOf _ hv0).2.le.trans Graph.deleteEdges_le)
      fun e _ hinc_e hxC ↦ ((delM M E).connectedComponentOf _ hv0).2.isClosedSubgraph.closed
        (Graph.deleteEdges_inc.mpr ⟨hinc_e, fun h ↦ by
          have h' : e ∈ (E : Set _) ∩ E(M.toGraph) := ⟨h, hinc_e.edge_mem⟩; rwa [hinter] at h'⟩)
        hxC) ((delM M E).connectedComponentOf _ hv0).2.nonempty hconn
  obtain ⟨_, _, hdw⟩ :=
    multi_exists_edist_eq_of_infinite_component hloc E hv0 (heqH.symm ▸ hEinf) (n + 1)
  have hne : multiWalkEdgeSet M E (Nat.find hv) (n + 1) ≠ multiWalkEdgeSet M E (Nat.find hv) n :=
    fun heq ↦ let ⟨_, he1, he0⟩ := exists_mem_multiWalkEdgeSet_sdiff_of_edist hv0 hdw
    he0 (heq ▸ he1)
  simp only [compApproxMulti, ite_eq_right_iff.mpr fun h ↦ absurd h hinc]; split_ifs; rfl
private noncomputable def infCompToQuot {M : NatMultiGraph} (hconn : M.toGraph.Connected)
    (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite)
    {E : Finset (Sym2 ℕ × ℕ)} (hinc : (multiIncidentVerts M E).Nonempty) (n : ℕ)
    (C : {C : (delM M E).ConnectedComponent // E(C.1).Infinite}) :
    Quotient (compApproxSetoidMulti M n E) :=
  ⟦⟨(exists_active_in_infComp hconn hloc hinc n C).choose,
    (exists_active_in_infComp hconn hloc hinc n C).choose_spec.1⟩⟧
private theorem injective_infCompToQuot {M : NatMultiGraph} (hconn : M.toGraph.Connected)
    (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite)
    {E : Finset (Sym2 ℕ × ℕ)} (hinc : (multiIncidentVerts M E).Nonempty) (n : ℕ) :
    Function.Injective (infCompToQuot hconn hloc hinc n) := fun C₁ C₂ heq ↦
  Subtype.ext <| Graph.ConnectedComponent.eq_of_mem_of_mem
    (exists_active_in_infComp hconn hloc hinc n C₁).choose_spec.2
    (C₂.1.2.isClosedSubgraph.mem_vertexSet_of_reachable
      (exists_active_in_infComp hconn hloc hinc n C₂).choose_spec.2
      (same_component_of_eqvGen_active (Quotient.exact heq)).symm)

theorem multi_comp_eq_natCard_infComp (M : NatMultiGraph) (E : Finset (Sym2 ℕ × ℕ))
    [Finite {C : (delM M E).ConnectedComponent // E(C.1).Infinite}] :
    M.comp E = Nat.card {C : (delM M E).ConnectedComponent // E(C.1).Infinite} := by
  let _ := Fintype.ofFinite {C : (delM M E).ConnectedComponent // E(C.1).Infinite}
  rw [NatMultiGraph.comp_def, Graph.compCountNat_def, Graph.infCompCount_def,
    ENat.card_eq_coe_fintype_card, ENat.toNat_natCast, Nat.card_eq_fintype_card]

theorem multi_card_le_of_injective_finite {α β : Type*} [Finite β] (f : α → β)
    (hf : Function.Injective f) : Nat.card α ≤ Nat.card β := by
  have _ : Finite α := Finite.of_injective f hf
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hf

private theorem surjective_infCompToQuot {M : NatMultiGraph} (hconn : M.toGraph.Connected)
    (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite) {n : ℕ}
    {E : Finset (Sym2 ℕ × ℕ)} (hinc : (multiIncidentVerts M E).Nonempty)
    (heq : compApproxMulti M n E = M.comp E) :
    Function.Surjective (infCompToQuot hconn hloc hinc n) := by
  classical
  have _ : Finite (delM M E).ConnectedComponent :=
    hconn.finite_connectedComponent_deleteEdges E.finite_toSet
  exact ((Nat.bijective_iff_injective_and_card (infCompToQuot hconn hloc hinc n)).mpr
    ⟨injective_infCompToQuot hconn hloc hinc n, by
      rw [← multi_comp_eq_natCard_infComp M E, ← heq, compApproxMulti,
        ite_eq_left_iff.mpr fun h ↦ absurd hinc h]⟩).2

/-- `M.comp E ≤ compApproxMulti M n E` for connected locally finite `M` (Prop 3.1). -/
theorem comp_le_compApproxMulti {M : NatMultiGraph} (hconn : M.toGraph.Connected)
    (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite)
    (n : ℕ) (E : Finset (Sym2 ℕ × ℕ)) : M.comp E ≤ compApproxMulti M n E := by
  classical
  by_cases hinc : (multiIncidentVerts M E).Nonempty
  · have _ : Finite (delM M E).ConnectedComponent :=
      hconn.finite_connectedComponent_deleteEdges E.finite_toSet
    rw [multi_comp_eq_natCard_infComp M E, compApproxMulti,
      ite_eq_left_iff.mpr fun h ↦ absurd hinc h]
    exact multi_card_le_of_injective_finite _ (injective_infCompToQuot hconn hloc hinc n)
  · obtain ⟨hinter, hfin0, hinf1⟩ := inf_comp_disjoint_multiIncident hconn hinc
    by_cases hEfin : E(M.toGraph).Finite
    · rw [hfin0 hEfin]; omega
    · rw [hinf1 hEfin, compApproxMulti_eq_one_of_disjoint_infinite hconn hloc hinc hinter hEfin n]

private theorem active_mem_infinite_component_of_compApproxMulti_eq {M : NatMultiGraph}
    (hconn : M.toGraph.Connected) (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite)
    {n : ℕ} {E : Finset (Sym2 ℕ × ℕ)} (heq : compApproxMulti M n E = M.comp E)
    {u : ℕ} (hu_act : u ∈ compApproxActiveMulti M n E) (hu : u ∈ V(delM M E)) :
    E(((delM M E).connectedComponentOf u hu).1).Infinite := by
  have hinc : (multiIncidentVerts M E).Nonempty := ⟨u, (Finset.mem_filter.mp hu_act).1⟩
  obtain ⟨C, hC⟩ := surjective_infCompToQuot hconn hloc hinc heq ⟦⟨u, hu_act⟩⟧
  exact Graph.ConnectedComponent.eq_of_mem_of_mem
    ((delM M E).mem_vertexSet_connectedComponentOf_self hu)
    (C.1.2.isClosedSubgraph.mem_vertexSet_of_reachable
      (exists_active_in_infComp hconn hloc hinc n C).choose_spec.2
      (same_component_of_eqvGen_active (Quotient.exact hC))) ▸ C.2

/-- Extra observation (Remark 3.2): when `compApproxMulti M n E = M.comp E`, an incident vertex
`u ∈ multiIncidentVerts M E` lies in an infinite component of `M \ E` iff some vertex in `M \ E`
has distance `n + 1` from `u`. -/
theorem infinite_component_iff_exists_edist_eq_of_compApproxMulti_eq {M : NatMultiGraph}
    (hconn : M.toGraph.Connected) (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite)
    {n : ℕ} {E : Finset (Sym2 ℕ × ℕ)} (heq : compApproxMulti M n E = M.comp E)
    {u : ℕ} (hu_inc : u ∈ multiIncidentVerts M E)
    (hu : u ∈ V(M.toGraph.deleteEdges (E : Set _))) :
    E(((M.toGraph.deleteEdges (E : Set _)).connectedComponentOf u hu).1).Infinite ↔
      ∃ (w : ℕ) (hw : w ∈ V(M.toGraph.deleteEdges (E : Set _))),
        (M.toGraph.deleteEdges (E : Set _)).toSimpleGraph.edist ⟨u, hu⟩ ⟨w, hw⟩ = n + 1 :=
  ⟨fun hinf ↦ multi_exists_edist_eq_of_infinite_component hloc E hu hinf (n + 1),
    fun ⟨_, _, hdw⟩ ↦ active_mem_infinite_component_of_compApproxMulti_eq hconn hloc heq
      (Finset.mem_filter.mpr ⟨hu_inc, fun h ↦ let ⟨_, e1, e0⟩ :=
        exists_mem_multiWalkEdgeSet_sdiff_of_edist hu hdw; e0 (h ▸ e1)⟩) hu⟩

/-- Extra observation (Remark 3.2): when `compApproxMulti M n E = M.comp E`, two active
vertices lie in the same component of `M \ E` iff they are related by `compApproxRelMulti` inside
`compApproxActiveMulti M n E`. -/
theorem eqvGen_compApproxRelMulti_iff_reachable_of_compApproxMulti_eq {M : NatMultiGraph}
    (hconn : M.toGraph.Connected) (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite)
    {n : ℕ} {E : Finset (Sym2 ℕ × ℕ)} (heq : compApproxMulti M n E = M.comp E)
    {u v : {x : ℕ // x ∈ compApproxActiveMulti M n E}} :
    Relation.EqvGen
      (fun a b : {x // x ∈ compApproxActiveMulti M n E} ↦ compApproxRelMulti M n E a.1 b.1) u v ↔
      (M.toGraph.deleteEdges (E : Set _)).Reachable u.1 v.1 := by
  refine ⟨same_component_of_eqvGen_active, fun hreach ↦ ?_⟩
  have hinc : (multiIncidentVerts M E).Nonempty := ⟨u.1, (Finset.mem_filter.mp u.2).1⟩
  obtain ⟨C₁, hC₁⟩ := surjective_infCompToQuot hconn hloc hinc heq ⟦u⟧
  obtain ⟨C₂, hC₂⟩ := surjective_infCompToQuot hconn hloc hinc heq ⟦v⟧
  have h12 : C₁ = C₂ := Subtype.ext <| Graph.ConnectedComponent.eq_of_mem_of_mem
    (exists_active_in_infComp hconn hloc hinc n C₁).choose_spec.2
    (C₂.1.2.isClosedSubgraph.mem_vertexSet_of_reachable
      (exists_active_in_infComp hconn hloc hinc n C₂).choose_spec.2
      ((same_component_of_eqvGen_active (Quotient.exact hC₂)).trans
        (hreach.symm.trans (same_component_of_eqvGen_active (Quotient.exact hC₁)).symm)))
  exact Quotient.exact (hC₁.symm.trans (by rw [h12, hC₂]))

/-- Extra observation (Remark 3.2): when `compApproxMulti M n E = M.comp E`, two vertices
incident to `E` lie in the same component of `M \ E` iff they are joined by a walk staying at
distance `≤ n + 1` from `multiIncidentVerts M E`. -/
theorem reachable_iff_walk_near_of_compApproxMulti_eq {M : NatMultiGraph}
    (hconn : M.toGraph.Connected) (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite)
    {n : ℕ} {E : Finset (Sym2 ℕ × ℕ)} (heq : compApproxMulti M n E = M.comp E)
    {u v : ℕ} (hu_inc : u ∈ multiIncidentVerts M E) (hv_inc : v ∈ multiIncidentVerts M E) :
    (M.toGraph.deleteEdges (E : Set _)).Reachable u v ↔
      ∃ p : (M.toGraph.deleteEdges (E : Set _)).Walk u v, ∀ z ∈ p.support,
        ∃ w ∈ multiIncidentVerts M E, ∃ (hw : w ∈ V(M.toGraph.deleteEdges (E : Set _)))
          (hz : z ∈ V(M.toGraph.deleteEdges (E : Set _))),
          (M.toGraph.deleteEdges (E : Set _)).toSimpleGraph.edist ⟨w, hw⟩ ⟨z, hz⟩ ≤ n + 1 := by
  let H := delM M E
  let Near (z : V(H)) := ∃ w ∈ multiIncidentVerts M E, ∃ (hw : w ∈ V(H)),
    H.toSimpleGraph.edist ⟨w, hw⟩ z ≤ n + 1
  have hu : u ∈ V(H) := mem_delM_verts.mpr (multiIncidentVerts_subset_verts M E hu_inc)
  have hv : v ∈ V(H) := mem_delM_verts.mpr (multiIncidentVerts_subset_verts M E hv_inc)
  refine ⟨fun hreach ↦ ?_, fun ⟨p, _⟩ ↦ p.reachable hu⟩
  by_cases hu_act : u ∈ compApproxActiveMulti M n E
  · have hv_inf : E((H.connectedComponentOf v hv).1).Infinite :=
      ((H.connectedComponentOf_eq_connectedComponentOf_iff hu hv).mpr hreach) ▸
        active_mem_infinite_component_of_compApproxMulti_eq hconn hloc heq hu_act hu
    have hv_act : v ∈ compApproxActiveMulti M n E := Finset.mem_filter.mpr ⟨hv_inc, fun h ↦
      let ⟨_, e1, e0⟩ := exists_mem_multiWalkEdgeSet_sdiff_of_edist hv
        ((infinite_component_iff_exists_edist_eq_of_compApproxMulti_eq
          hconn hloc heq hv_inc hv).mp hv_inf).choose_spec.choose_spec
      e0 (h ▸ e1)⟩
    have hbd : ∀ {a₀ : ℕ} (ha₀ : a₀ ∈ multiIncidentVerts M E) (haV : a₀ ∈ V(H)) {w₀ : V(H)}
        (q : H.toSimpleGraph.Walk ⟨a₀, haV⟩ w₀), q.length ≤ n → ∀ z ∈ q.support, Near z :=
      fun ha₀ haV _ q hq z hz ↦ ⟨_, ha₀, haV, (H.toSimpleGraph.edist_le (q.takeUntil z hz)).trans
        (by exact_mod_cast (q.length_takeUntil_le_length hz).trans (hq.trans (Nat.le_succ n)))⟩
    have actV : ∀ x : {z // z ∈ compApproxActiveMulti M n E}, x.1 ∈ V(H) := fun x ↦
      mem_delM_verts.mpr (multiIncidentVerts_subset_verts M E (Finset.mem_filter.mp x.2).1)
    suffices hgen : ∀ a b : {x : ℕ // x ∈ compApproxActiveMulti M n E},
        Relation.EqvGen (fun p q : {x // x ∈ compApproxActiveMulti M n E} ↦
          compApproxRelMulti M n E p.1 q.1) a b →
        ∃ q : H.toSimpleGraph.Walk ⟨a.1, actV a⟩ ⟨b.1, actV b⟩, ∀ z ∈ q.support, Near z by
      obtain ⟨q, hq⟩ := hgen ⟨u, hu_act⟩ ⟨v, hv_act⟩
        ((eqvGen_compApproxRelMulti_iff_reachable_of_compApproxMulti_eq
          hconn hloc heq (u := ⟨u, hu_act⟩) (v := ⟨v, hv_act⟩)).mpr hreach)
      exact ⟨q.liftToGraph, fun z hz ↦ by
        rw [SimpleGraph.Walk.support_liftToGraph, List.mem_map] at hz; obtain ⟨z', hz', rfl⟩ := hz
        obtain ⟨w, hw, hwV, hdw⟩ := hq z' hz'; exact ⟨w, hw, hwV, z'.2, hdw⟩⟩
    intro a b hab; induction hab with
    | refl x => exact ⟨.nil, fun z hz ↦ by
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz
        exact ⟨x.1, (Finset.mem_filter.mp x.2).1, actV x, by simp⟩⟩
    | symm _ _ _ ih =>
      obtain ⟨q, hq⟩ := ih; exact ⟨q.reverse, fun z hz ↦ hq z (by simpa using hz)⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨q₁, hq₁⟩ := ih₁; obtain ⟨q₂, hq₂⟩ := ih₂; refine ⟨q₁.append q₂, fun z hz ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append] at hz
      exact (List.mem_append.mp hz).elim (hq₁ z) fun h ↦ hq₂ z (List.mem_of_mem_tail h)
    | rel a b hab =>
      obtain ⟨e, ⟨haV, w₁, hw₁, _, hl₁⟩, ⟨hbV, w₂, hw₂, _, hl₂⟩⟩ := hab
      obtain ⟨q₁, hq₁⟩ := H.toSimpleGraph.exists_walk_of_edist_ne_top
        (lt_of_le_of_lt hw₁ (ENat.natCast_lt_top n)).ne
      obtain ⟨q₂, hq₂⟩ := H.toSimpleGraph.exists_walk_of_edist_ne_top
        (lt_of_le_of_lt hw₂ (ENat.natCast_lt_top n)).ne
      have ha_inc := (Finset.mem_filter.mp a.2).1; have hb_inc := (Finset.mem_filter.mp b.2).1
      have hmid : ∃ qm : H.toSimpleGraph.Walk w₁ w₂, ∀ z ∈ qm.support, z = w₁ ∨ z = w₂ := by
        by_cases h12 : w₁ = w₂
        · subst h12; exact ⟨.nil, fun z hz ↦ by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact .inl hz⟩
        · exact ⟨.cons ⟨h12, e, (H.eq_or_eq_of_isLink_of_isLink hl₁ hl₂).elim
            (fun h ↦ absurd (Subtype.ext h) h12) (· ▸ hl₂.symm)⟩ .nil, fun z hz ↦ by
            change z ∈ [w₁, w₂] at hz; simpa using hz⟩
      obtain ⟨qm, hqm⟩ := hmid; refine ⟨(q₁.append qm).append q₂.reverse, fun z hz ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append] at hz
      rcases List.mem_append.mp hz with hz12 | hz2
      · rw [SimpleGraph.Walk.support_append] at hz12
        rcases List.mem_append.mp hz12 with hz1 | hzm
        · exact hbd ha_inc haV q₁ (by exact_mod_cast hq₁.symm ▸ hw₁) z hz1
        · rcases hqm z (List.mem_of_mem_tail hzm) with rfl | rfl
          · exact hbd ha_inc haV q₁ (by exact_mod_cast hq₁.symm ▸ hw₁) _ q₁.end_mem_support
          · exact hbd hb_inc hbV q₂ (by exact_mod_cast hq₂.symm ▸ hw₂) _ q₂.end_mem_support
      · exact hbd hb_inc hbV q₂ (by exact_mod_cast hq₂.symm ▸ hw₂) z
          (by simpa using List.mem_of_mem_tail hz2)
  · have hstab : multiWalkEdgeSet M E u (n + 1) = multiWalkEdgeSet M E u n :=
      by_contra fun hne ↦ hu_act (Finset.mem_filter.mpr ⟨hu_inc, hne⟩)
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
    exact ⟨p, fun z hz ↦ ⟨u, hu_inc, hu, p.support_subset_vertexSet hu z hz,
      ((multiWalkEdgeSet_stable_imp hu hstab).2.1 ⟨z, p.support_subset_vertexSet hu z hz⟩
        ((p.takeUntil z hz).reachable hu).toSimpleGraph_reachable).trans
        (by exact_mod_cast Nat.le_succ n)⟩⟩

private theorem finite_edist_bound {H : Graph ℕ (Sym2 ℕ × ℕ)} {u : ℕ} (hu : u ∈ V(H))
    {S : Set ℕ} (hS : S.Finite) : ∃ M0 : ℕ, ∀ w ∈ S, ∀ (hw : w ∈ V(H)), H.Reachable u w →
      H.toSimpleGraph.edist ⟨u, hu⟩ ⟨w, hw⟩ ≤ M0 := by
  classical
  let d (w : ℕ) := if h : ∃ (hw : w ∈ V(H)), H.Reachable u w then
    (H.toSimpleGraph.edist ⟨u, hu⟩ ⟨w, h.choose⟩).toNat else 0
  refine ⟨hS.toFinset.sup d, fun w hw hwV hru ↦ ?_⟩
  have hne := SimpleGraph.edist_ne_top_iff_reachable.mpr hru.toSimpleGraph_reachable
  have hd : d w = (H.toSimpleGraph.edist ⟨u, hu⟩ ⟨w, hwV⟩).toNat := by
    dsimp only [d]; split_ifs with h' <;> [rfl; exact absurd ⟨hwV, hru⟩ h']
  rw [← ENat.natCast_toNat hne, ← hd]; exact_mod_cast Finset.le_sup (hS.mem_toFinset.mpr hw)
private theorem multiWalkEdgeSet_stabilize_of_edist_le {M : NatMultiGraph}
    {F : Set (Sym2 ℕ × ℕ)} {u M0 : ℕ} (hu : u ∈ V(delM M F))
    (hM0 : ∀ w (hw : w ∈ V(delM M F)), (delM M F).Reachable u w →
      (delM M F).toSimpleGraph.edist ⟨u, hu⟩ ⟨w, hw⟩ ≤ M0)
    {n : ℕ} (hn : M0 + 1 ≤ n) :
    multiWalkEdgeSet M F u (n + 1) = multiWalkEdgeSet M F u n := by
  refine Set.Subset.antisymm (fun e he ↦ ?_) (multiWalkEdgeSet_mono M F u (Nat.le_succ n))
  rcases n with _ | n'; · omega
  obtain ⟨_, w, hw, hinc⟩ := he
  exact ⟨hu, w, (hM0 w.1 w.2 (Graph.toSimpleGraph_reachable_iff.mp
    (SimpleGraph.edist_ne_top_iff_reachable.mp
      (lt_of_le_of_lt hw (ENat.natCast_lt_top _)).ne))).trans
    (by exact_mod_cast Nat.le_of_succ_le_succ hn), hinc⟩

/-- For connected locally finite `M` and finite `E`, `compApproxMulti M n E` converges to
`M.comp E` for all sufficiently large `n` (Proposition 3.1). -/
theorem exists_compApproxMulti_eq_comp {M : NatMultiGraph} (hconn : M.toGraph.Connected)
    (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite) (E : Finset (Sym2 ℕ × ℕ)) :
    ∃ N : ℕ, ∀ n ≥ N, compApproxMulti M n E = M.comp E := by
  classical
  let H := delM M E
  by_cases hinc : (multiIncidentVerts M E).Nonempty
  · have hfin_bound : ∀ u : {x // x ∈ multiIncidentVerts M E}, ∃ Nu : ℕ, ∀ n ≥ Nu,
        ∀ (hu' : u.1 ∈ V(H)), ¬ E((H.connectedComponentOf u.1 hu').1).Infinite →
          u.1 ∉ compApproxActiveMulti M n E := fun ⟨u, hu_inc⟩ ↦ by
      have hu : u ∈ V(H) := mem_delM_verts.mpr (multiIncidentVerts_subset_verts M E hu_inc)
      by_cases hinf : E((H.connectedComponentOf u hu).1).Infinite
      · exact ⟨0, fun _ _ _ hfin ↦ absurd hinf hfin⟩
      · obtain ⟨M0, hM0⟩ := finite_edist_bound hu (by_contra fun hVinf ↦ hinf
          ((H.connectedComponentOf u hu).2.connected.infinite_edgeSet_of_infinite_vertexSet hVinf))
        exact ⟨M0 + 1, fun n hn _ _ hact ↦ (Finset.mem_filter.mp hact).2 <|
          multiWalkEdgeSet_stabilize_of_edist_le hu (fun w hw hr ↦ hM0 w
            ((H.mem_vertexSet_connectedComponentOf_iff hu).mpr hr) hw hr) hn⟩
    choose Nu hNu using hfin_bound
    have hpair_bound :
        ∀ p : {x // x ∈ multiIncidentVerts M E} × {x // x ∈ multiIncidentVerts M E},
        ∃ Np : ℕ, ∀ n ≥ Np, H.Reachable p.1.1 p.2.1 →
          p.1.1 ≠ p.2.1 → compApproxRelMulti M n E p.1.1 p.2.1 := fun ⟨u, v⟩ ↦ by
      by_cases hr : H.Reachable u.1 v.1
      · have hne := SimpleGraph.edist_ne_top_iff_reachable.mpr hr.toSimpleGraph_reachable
        let d := (H.toSimpleGraph.edist ⟨u.1, hr.left_mem⟩ ⟨v.1, hr.right_mem⟩).toNat
        exact ⟨d, fun n hn _ hne_uv ↦ compApproxRelMulti_of_edist_le hne_uv
          (by rw [← ENat.natCast_toNat hne]; exact_mod_cast (by omega : d ≤ 2 * n + 1))⟩
      · exact ⟨0, fun _ _ h _ ↦ absurd h hr⟩
    choose Np hNp using hpair_bound
    refine ⟨max (Finset.univ.sup Nu) (Finset.univ.sup Np), fun n hn ↦
      le_antisymm ?_ (comp_le_compApproxMulti hconn hloc n E)⟩
    have _ : Finite H.ConnectedComponent :=
      hconn.finite_connectedComponent_deleteEdges E.finite_toSet
    rw [multi_comp_eq_natCard_infComp M E, compApproxMulti,
      ite_eq_left_iff.mpr fun h ↦ absurd hinc h]
    refine multi_card_le_of_injective_finite (fun q : Quotient (compApproxSetoidMulti M n E) ↦
        (⟨H.connectedComponentOf q.out.1 (mem_delM_verts.mpr
          (multiIncidentVerts_subset_verts M E (Finset.mem_filter.mp q.out.2).1)), by
          by_contra hfin; exact hNu ⟨q.out.1, (Finset.mem_filter.mp q.out.2).1⟩ n
            ((Finset.le_sup (Finset.mem_univ _)).trans (le_trans (le_max_left _ _) hn))
            _ hfin q.out.2⟩ : {C : H.ConnectedComponent // E(C.1).Infinite})) fun q₁ q₂ heq ↦ ?_
    have hr : H.Reachable q₁.out.1 q₂.out.1 :=
      (H.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp (congrArg Subtype.val heq)
    rw [← q₁.out_eq, ← q₂.out_eq]; apply Quotient.sound
    by_cases huv : q₁.out.1 = q₂.out.1
    · exact Subtype.ext huv ▸ .refl _
    · exact .rel q₁.out q₂.out (hNp (⟨q₁.out.1, (Finset.mem_filter.mp q₁.out.2).1⟩,
        ⟨q₂.out.1, (Finset.mem_filter.mp q₂.out.2).1⟩) n
        ((Finset.le_sup (Finset.mem_univ _)).trans (le_trans (le_max_right _ _) hn)) hr huv)
  · obtain ⟨hinter, hfin0, hinf1⟩ := inf_comp_disjoint_multiIncident hconn hinc
    by_cases hEfin : E(M.toGraph).Finite
    · have hv : M.verts.Nonempty := M.vertexSet_toGraph ▸ hconn.nonempty
      have hv₀H : Nat.find hv ∈ V(H) := mem_delM_verts.mpr (Nat.find_spec hv)
      obtain ⟨M0, hM0⟩ := finite_edist_bound hv₀H (by_contra fun hVinf ↦
        hconn.infinite_edgeSet_of_infinite_vertexSet hVinf hEfin)
      refine ⟨M0 + 1, fun n hn ↦ ?_⟩
      have hstab := multiWalkEdgeSet_stabilize_of_edist_le hv₀H
        (fun w hw hr ↦ hM0 w (Graph.deleteEdges_le.vertexSet_mono hw) hw hr) hn
      rw [hfin0 hEfin, compApproxMulti, ite_eq_right_iff.mpr fun h ↦ absurd h hinc]
      split_ifs with hv'
      · exact absurd hstab hv'
      · rfl
    · exact ⟨0, fun n _ ↦ by rw [hinf1 hEfin,
        compApproxMulti_eq_one_of_disjoint_infinite hconn hloc hinc hinter hEfin n]⟩

end MultigraphMath

end Papers.arxiv_2409_03113
