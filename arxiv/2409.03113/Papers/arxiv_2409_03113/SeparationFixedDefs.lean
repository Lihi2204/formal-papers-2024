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

public import Papers.arxiv_2409_03113.GraphCoding

import PaperLib.Computability.Primrec.Code
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.RE

/-!
# Separation Basics, `compApprox`, and Bounded Evaluation Combinators

Provides basic properties of `sep` and `sepmax` (`L233–234`), the mathematical upper
approximation `compApprox G n E` via `walkEdgeSet`, and the bounded primitive-recursive step
evaluators culminating in `compApproxCode` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence & errata

`main.tex`: Section 3 (`L233–L234`), Section 3.1 (`L239–L262`).
Errata: None.
-/

public section

open Encodable Denumerable Set
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Basic Properties of `sep` and `sepmax`, and Decidability from `comp` -/

section SepBasics

theorem sepmax_subset_sep_of_one_lt_ends {G : SubNatSimpleGraph} (h : 1 < G.ends) :
    G.sepmax ⊆ G.sep :=
  G.sepmax_def ▸ G.sep_def ▸ Graph.sepmaxSet_subset_sepSet (G.ends_def ▸ h)

theorem Connected.sepmax_eq_empty_of_ends_eq_top {G : SubNatSimpleGraph}
    (hG : G.toGraph.Connected) (htop : G.ends = ⊤) : G.sepmax = ∅ :=
  G.sepmax_def ▸ hG.sepmaxSet_eq_empty_of_edgeEndCount_eq_top (G.ends_def ▸ htop)

theorem sep_eq_empty_of_ends_eq_one {G : SubNatSimpleGraph} (h1 : G.ends = 1) : G.sep = ∅ :=
  G.sep_def ▸ Graph.sepSet_eq_empty_of_edgeEndCount_eq_one (G.ends_def ▸ h1)

theorem Connected.sepmax_eq_of_ends_eq_one {G : SubNatSimpleGraph}
    (hG : G.toGraph.Connected) (h1 : G.ends = 1) :
    G.sepmax = {E | E ⊆ E(G.toGraph) ∧ E.Finite} ∧ ∅ ∈ G.sepmax :=
  G.sepmax_def ▸ hG.sepmaxSet_eq_of_edgeEndCount_eq_one (G.ends_def ▸ h1)

theorem computablePred_subset_edgeSet {G : SubNatSimpleGraph} (hG : IsComputableGraph G) :
    ComputablePred (fun E : Sym2NatFinset ↦ (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph)) := by
  classical
  obtain ⟨_, heG⟩ := (isComputableGraph_def G).mp hG
  have hadj : Computable (fun e : Sym2 ℕ ↦ decide (e ∈ E(G.toGraph))) :=
    (computablePred_iff_computable_decide.mp (heG.computable_of_manyOneReducible ⟨_,
      (Computable.fst.comp primrec_sym2NatEquiv.to_comp).pair (Primrec.nat_add.to_comp.comp
        (Computable.fst.comp primrec_sym2NatEquiv.to_comp)
        (Computable.snd.comp primrec_sym2NatEquiv.to_comp)), fun _ ↦ Iff.rfl⟩)).of_eq fun e ↦ by
      conv_rhs => rw [← sym2NatEquiv_eta e, G.edgeSet_toGraph, SimpleGraph.mem_edgeSet]
  have hrec := Computable.nat_rec (Computable.list_length.comp computable_finsetToList)
    (Computable.const true) (Computable.option_casesOn (Computable.list_getElem?.comp
      (computable_finsetToList.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd) (Primrec.and.to_comp.comp (Computable.snd.comp
        (Computable.snd.comp Computable.fst)) (hadj.comp Computable.snd)).to₂).to₂
  refine ((Primrec.eq.comp Primrec.id (Primrec.const true)).computablePred
    |>.computable_of_manyOneReducible ⟨_, hrec, fun _ ↦ Iff.rfl⟩).of_eq fun E ↦ ?_
  suffices h : ∀ k (hk : k ≤ (finsetToList E).length), (k.rec true fun y acc ↦ Option.casesOn
      (finsetToList E)[y]? acc fun e ↦ acc && decide (e ∈ E(G.toGraph))) = true ↔
      ∀ i (hi : i < k), (finsetToList E)[i]'(hi.trans_le hk) ∈ E(G.toGraph) by
    simpa [Set.subset_def, ← mem_finsetToList, List.forall_mem_iff_forall_getElem] using h _ le_rfl
  intro k hk; induction k with | zero => simp | succ k ih =>
    dsimp only; rw [List.getElem?_eq_getElem (by omega : k < _)]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ih (Nat.le_of_lt hk)]
    exact ⟨fun ⟨h1, h2⟩ i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h1 i) (· ▸ h2),
      fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩⟩

theorem computablePred_sep_of_computable_comp {G : SubNatSimpleGraph}
    (hGc : G.toGraph.Connected) (hG : IsComputableGraph G)
    (hcomp : Computable (fun E : Sym2NatFinset ↦ G.comp (E : Set (Sym2 ℕ)))) :
    ComputablePred (fun E : Sym2NatFinset ↦ (E : Set (Sym2 ℕ)) ∈ G.sep) := by
  have hge : ComputablePred (fun E : Sym2NatFinset ↦ 2 ≤ G.comp (E : Set (Sym2 ℕ))) :=
    (Primrec.nat_le.comp (Primrec.const 2)
      Primrec.id).computablePred.computable_of_manyOneReducible ⟨_, hcomp, fun _ ↦ Iff.rfl⟩
  refine ((computablePred_subset_edgeSet hG).and hge).of_eq fun E ↦ ?_
  rw [SubNatSimpleGraph.sep_def, Graph.mem_sepSet_iff, SubNatSimpleGraph.comp_def]
  have hcast := hGc.cast_compCountNat_eq E.finite_toSet
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, E.finite_toSet, hcast ▸ by exact_mod_cast h2⟩,
    fun ⟨h1, _, h2⟩ ↦ ⟨h1, by rw [← hcast] at h2; exact_mod_cast h2⟩⟩

theorem computablePred_sepmax_of_computable_comp {G : SubNatSimpleGraph}
    (hGc : G.toGraph.Connected) (hG : IsComputableGraph G) (hends : G.ends < ⊤)
    (hcomp : Computable (fun E : Sym2NatFinset ↦ G.comp (E : Set (Sym2 ℕ)))) :
    ComputablePred (fun E : Sym2NatFinset ↦ (E : Set (Sym2 ℕ)) ∈ G.sepmax) := by
  let k : ℕ := G.ends.toNat; have hk : (k : ℕ∞) = G.ends := ENat.natCast_toNat hends.ne
  have heq : ComputablePred (fun E : Sym2NatFinset ↦ G.comp (E : Set (Sym2 ℕ)) = k) :=
    (Primrec.eq.comp Primrec.id (Primrec.const k)).computablePred.computable_of_manyOneReducible
      ⟨_, hcomp, fun _ ↦ Iff.rfl⟩
  refine ((computablePred_subset_edgeSet hG).and heq).of_eq fun E ↦ ?_
  rw [SubNatSimpleGraph.sepmax_def, Graph.mem_sepmaxSet_iff, SubNatSimpleGraph.comp_def,
    ← SubNatSimpleGraph.ends_def]
  have hcast := hGc.cast_compCountNat_eq E.finite_toSet
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, E.finite_toSet, by rw [← hcast, h2, hk]⟩,
    fun ⟨h1, _, h2⟩ ↦ ⟨h1, by rw [← hcast, ← hk, Nat.cast_inj] at h2; exact h2⟩⟩

end SepBasics

/-! ### 2. Graph Deletion Metrics, `walkEdgeSet`, and `compApprox` -/

section ApproxMath

/-- Vertex set of `G.toGraph \ E`. -/
abbrev DelV (G : SubNatSimpleGraph) (E : Set (Sym2 ℕ)) : Set ℕ :=
  V(G.toGraph.deleteEdges E)

/-- Underlying `SimpleGraph` on `DelV G E` for `G.toGraph \ E`. -/
def delSG (G : SubNatSimpleGraph) (E : Set (Sym2 ℕ)) : SimpleGraph (DelV G E) :=
  (G.toGraph.deleteEdges E).toSimpleGraph

theorem mem_delVerts {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)} {v : ℕ} :
    v ∈ DelV G E ↔ v ∈ G.verts := by
  dsimp [DelV]; rw [Graph.vertexSet_deleteEdges, G.vertexSet_toGraph]

theorem delSG_adj {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)} {u v : DelV G E} :
    (delSG G E).Adj u v ↔ G.graph.Adj u.1 v.1 ∧ s(u.1, v.1) ∉ E := by
  have : (G.toGraph.deleteEdges E).Loopless :=
    (⟨fun _ _ h ↦ G.graph.ne_of_adj ((G.toGraph_isLink).mp h).2.2.1 rfl⟩ :
      G.toGraph.Loopless).anti Graph.deleteEdges_le
  rw [delSG, Graph.toSimpleGraph_adj_iff]
  refine ⟨fun ⟨_, he⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨s(u.1, v.1), (Graph.deleteEdges_isLink ..).mpr
    ⟨(G.toGraph_isLink).mpr ⟨mem_delVerts.mp u.2, mem_delVerts.mp v.2, h1, rfl⟩, h2⟩⟩⟩
  rw [Graph.deleteEdges_isLink] at he; obtain ⟨_, _, h, rfl⟩ := (G.toGraph_isLink).mp he.1
  exact ⟨h, he.2⟩

theorem delSG_link {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)} {u v : DelV G E}
    (h : (delSG G E).Adj u v) : (G.toGraph.deleteEdges E).IsLink s(u.1, v.1) u.1 v.1 :=
  (Graph.deleteEdges_isLink ..).mpr ⟨(G.toGraph_isLink).mpr ⟨mem_delVerts.mp u.2,
    mem_delVerts.mp v.2, (delSG_adj.mp h).1, rfl⟩, (delSG_adj.mp h).2⟩

theorem delSG_reachable_iff {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)} {u v : DelV G E} :
    (delSG G E).Reachable u v ↔ (G.toGraph.deleteEdges E).Reachable u.1 v.1 :=
  Graph.toSimpleGraph_reachable_iff

theorem exists_split_walk {V : Type*} {H : SimpleGraph V} {u w : V} (p : H.Walk u w)
    {k : ℕ} (hk : k ≤ p.length) :
    ∃ z, ∃ q₁ : H.Walk u z, ∃ q₂ : H.Walk z w, q₁.length = k ∧ q₂.length + k = p.length := by
  induction p generalizing k with
  | nil => cases k with | zero => exact ⟨_, .nil, .nil, rfl, rfl⟩ | succ _ => simp at hk
  | cons h p ih => cases k with
    | zero => exact ⟨_, .nil, .cons h p, rfl, by simp⟩
    | succ k => obtain ⟨z, q₁, q₂, h1, _⟩ := ih (Nat.le_of_succ_le_succ hk)
                exact ⟨z, .cons h q₁, q₂, by simp [h1], by simp; omega⟩

theorem exists_edist_eq_of_le {V : Type*} {H : SimpleGraph V} {u w : V} {k : ℕ}
    (hk : (k : ℕ∞) ≤ H.edist u w) (hne : H.edist u w ≠ ⊤) : ∃ z, H.edist u z = k := by
  obtain ⟨p, hp⟩ := H.exists_walk_of_edist_ne_top hne
  obtain ⟨z, q₁, q₂, h1, h2⟩ := exists_split_walk p (k := k) (by rw [← hp] at hk; exact_mod_cast hk)
  refine ⟨z, le_antisymm (h1 ▸ H.edist_le q₁) (le_of_not_gt fun hlt ↦ ?_)⟩
  have hlen : (k : ℕ∞) + (q₂.length : ℕ∞) = H.edist u w := by
    rw [← hp]; exact_mod_cast (Nat.add_comm q₂.length k ▸ h2)
  have hlt2 : H.edist u z + H.edist z w < H.edist u w := hlen ▸
    ENat.add_lt_add_of_lt_of_le ((H.edist_le q₂).trans_lt (ENat.natCast_lt_top _)).ne
      hlt (H.edist_le q₂)
  exact lt_irrefl _ ((H.edist_triangle (v := z)).trans_lt hlt2)

/-- Vertices of `G` incident to at least one edge of `E ∩ E(G.toGraph)`. -/
def incidentVerts (G : SubNatSimpleGraph) (E : Set (Sym2 ℕ)) : Set ℕ :=
  {v : ℕ | ∃ e ∈ E ∩ E(G.toGraph), G.toGraph.Inc e v}

@[simp] theorem mem_incidentVerts_iff {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)} {v : ℕ} :
    v ∈ incidentVerts G E ↔ ∃ e ∈ E ∩ E(G.toGraph), G.toGraph.Inc e v := Iff.rfl

theorem incidentVerts_subset_verts {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)} :
    incidentVerts G E ⊆ G.verts := fun _ ⟨_, _, h⟩ ↦ G.vertexSet_toGraph ▸ h.vertex_mem

theorem finite_incidentVerts {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)} (hE : E.Finite) :
    (incidentVerts G E).Finite :=
  ((hE.subset inter_subset_left).biUnion (t := fun e ↦ {v | v ∈ e}) fun e _ ↦ Sym2.ind (fun a b ↦
    ((finite_singleton a).insert b).subset fun v hv ↦ by
      simp only [mem_ofPred_eq, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp) e).subset
    fun _ ⟨_, he, _, hw⟩ ↦ mem_biUnion he (by rw [((G.toGraph_isLink).mp hw).2.2.2]
                                              exact Sym2.mem_mk_left _ _)

/-- Edges reachable from `v` within walks of length `≤ m` in `G \ E` (`E_{v, m}` shifted). -/
def walkEdgeSet (G : SubNatSimpleGraph) (E : Set (Sym2 ℕ)) (v : ℕ) : ℕ → Set (Sym2 ℕ)
  | 0 => ∅
  | n + 1 => {e | ∃ (hv : v ∈ DelV G E) (u : DelV G E),
      (delSG G E).edist ⟨v, hv⟩ u ≤ n ∧ (G.toGraph.deleteEdges E).Inc e u.1}

@[simp] theorem walkEdgeSet_zero (G : SubNatSimpleGraph) (E : Set (Sym2 ℕ)) (v : ℕ) :
    walkEdgeSet G E v 0 = ∅ := walkEdgeSet.eq_1 G E v

@[simp] theorem walkEdgeSet_succ (G : SubNatSimpleGraph) (E : Set (Sym2 ℕ)) (v n : ℕ) :
    walkEdgeSet G E v (n + 1) = {e | ∃ (hv : v ∈ DelV G E) (u : DelV G E),
      (delSG G E).edist ⟨v, hv⟩ u ≤ n ∧ (G.toGraph.deleteEdges E).Inc e u.1} :=
  walkEdgeSet.eq_2 G E v n

theorem walkEdgeSet_mono {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)} {v m n : ℕ}
    (hmn : m ≤ n) : walkEdgeSet G E v m ⊆ walkEdgeSet G E v n := by
  cases m with | zero => exact empty_subset _ | succ m => cases n with | zero => omega | succ n =>
    exact fun _ ⟨hv, u, h, hi⟩ ↦ ⟨hv, u, h.trans (by exact_mod_cast Nat.le_of_succ_le_succ hmn), hi⟩

theorem walkEdgeSet_eq_inter_edgeSet {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)} {v m : ℕ} :
    walkEdgeSet G (E ∩ E(G.toGraph)) v m = walkEdgeSet G E v m := by
  have heq : G.toGraph.deleteEdges (E ∩ E(G.toGraph)) = G.toGraph.deleteEdges E :=
    Graph.ext (by simp [Graph.vertexSet_deleteEdges]) fun e x y ↦ by
      simp only [Graph.deleteEdges_isLink, Set.mem_inter_iff]
      exact ⟨fun ⟨h, hn⟩ ↦ ⟨h, fun he ↦ hn ⟨he, h.edge_mem⟩⟩, fun ⟨h, hn⟩ ↦ ⟨h, (hn ·.1)⟩⟩
  have h : ∀ H₁ H₂ : Graph ℕ (Sym2 ℕ), H₁ = H₂ → ∀ n : ℕ, {e | ∃ (hv : v ∈ V(H₁)) (u : V(H₁)),
      H₁.toSimpleGraph.edist ⟨v, hv⟩ u ≤ n ∧ H₁.Inc e u.1} = {e | ∃ (hv : v ∈ V(H₂)) (u : V(H₂)),
      H₂.toSimpleGraph.edist ⟨v, hv⟩ u ≤ n ∧ H₂.Inc e u.1} := by rintro H _ rfl _; rfl
  cases m with
  | zero => simp
  | succ n => rw [walkEdgeSet_succ, walkEdgeSet_succ]; exact h _ _ heq n

theorem walkEdgeSet_inter_nonempty_reachable {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)}
    {u v m : ℕ} (h : (walkEdgeSet G E u m ∩ walkEdgeSet G E v m).Nonempty) :
    (G.toGraph.deleteEdges E).Reachable u v := by
  cases m with | zero => simp [walkEdgeSet] at h | succ m =>
    obtain ⟨e, ⟨_, x, hx, a, ha⟩, ⟨_, y, hy, b, hb⟩⟩ := h
    have r1 := delSG_reachable_iff.mp (SimpleGraph.edist_ne_top_iff_reachable.mp
      (lt_of_le_of_lt hx (ENat.natCast_lt_top m)).ne)
    have r3 := (delSG_reachable_iff.mp (SimpleGraph.edist_ne_top_iff_reachable.mp
      (lt_of_le_of_lt hy (ENat.natCast_lt_top m)).ne)).symm
    have ha' : (G.toGraph.deleteEdges E).IsLink e x.1 a := ha
    rw [Graph.deleteEdges_isLink] at ha hb
    obtain ⟨_, _, _, h1⟩ := (G.toGraph_isLink).mp ha.1
    obtain ⟨_, _, _, h2⟩ := (G.toGraph_isLink).mp hb.1; refine (r1.trans ?_).trans r3
    rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨hxy, _⟩ | ⟨_, hxy⟩
    exacts [hxy ▸ Graph.Reachable.refl ha'.left_mem, hxy ▸ ha'.reachable]

theorem walkEdgeSet_inter_nonempty_of_walk {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)}
    {u v : DelV G E} (p : (delSG G E).Walk u v) (hpos : 1 ≤ p.length) {m : ℕ}
    (hlen : p.length ≤ 2 * m + 1) :
    (walkEdgeSet G E u.1 (m + 1) ∩ walkEdgeSet G E v.1 (m + 1)).Nonempty := by
  obtain ⟨z, q₁, q₂, hq1, hq2⟩ := exists_split_walk p (k := min m (p.length - 1)) (by omega)
  cases q₂ with | nil => simp at hq2; omega | @cons _ w _ hadj q₂' =>
    simp only [SimpleGraph.Walk.length_cons] at hq2
    have hq2m : q₂'.length ≤ m := by
      rcases min_choice m (p.length - 1) with hm | hm <;> rw [hm] at hq2 <;> omega
    have hl := delSG_link hadj
    exact ⟨s(z.1, w.1), ⟨u.2, z, ((delSG G E).edist_le q₁).trans (by exact_mod_cast
      (hq1 ▸ min_le_left _ _ : q₁.length ≤ m)), hl.inc_left⟩, ⟨v.2, w, by
      rw [SimpleGraph.edist_comm]; exact ((delSG G E).edist_le q₂').trans (by exact_mod_cast hq2m),
      hl.inc_right⟩⟩

theorem exists_mem_walkEdgeSet_sdiff_of_edist {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)}
    {v : ℕ} (hv : v ∈ DelV G E) {w : DelV G E} {n : ℕ}
    (hed : (delSG G E).edist ⟨v, hv⟩ w = (n + 1 : ℕ)) :
    ∃ e ∈ walkEdgeSet G E v (n + 1), e ∉ walkEdgeSet G E v n := by
  obtain ⟨p, hp⟩ := (delSG G E).exists_walk_of_edist_ne_top (by rw [hed]; simp)
  have hplen : p.length = n + 1 := by exact_mod_cast hp.symm ▸ hed
  obtain ⟨u, q₁, q₂, hq1, hq2⟩ := exists_split_walk p (k := n) (by omega)
  cases q₂ with | nil => simp at hq2; omega | @cons _ _ _ hadj q₂' =>
    have hq20 : q₂'.length = 0 := by simp only [SimpleGraph.Walk.length_cons] at hq2; omega
    have hadj' : (delSG G E).Adj u w := (SimpleGraph.Walk.eq_of_length_eq_zero hq20) ▸ hadj
    refine ⟨s(u.1, w.1), ⟨hv, u, ((delSG G E).edist_le q₁).trans (by exact_mod_cast hq1.le),
      (delSG_link hadj').inc_left⟩, fun hmem ↦ ?_⟩
    cases n with | zero => simp [walkEdgeSet] at hmem | succ n' =>
      obtain ⟨_, z, hz, _, hx⟩ := hmem; rw [Graph.deleteEdges_isLink] at hx
      obtain ⟨_, _, _, heq⟩ := (G.toGraph_isLink).mp hx.1
      have htri : (delSG G E).edist ⟨v, hv⟩ w ≤ (delSG G E).edist ⟨v, hv⟩ z + 1 := by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [show z = u from Subtype.ext h1.symm]; exact (@SimpleGraph.edist_triangle _
            (delSG G E) ⟨v, hv⟩ u w).trans (add_le_add le_rfl ((delSG G E).edist_le hadj'.toWalk))
        · rw [show z = w from Subtype.ext h2.symm]; exact le_self_add
      have hbad : ((n' + 2 : ℕ) : ℕ∞) ≤ ((n' + 1 : ℕ) : ℕ∞) :=
        hed ▸ htri.trans ((add_le_add hz (le_refl 1)).trans_eq (Nat.cast_succ n').symm)
      exact absurd (by exact_mod_cast hbad : n' + 2 ≤ n' + 1) (by omega)

theorem walkEdgeSet_stable_imp {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)} {v : ℕ}
    (hv : v ∈ DelV G E) {n : ℕ} (heq : walkEdgeSet G E v n = walkEdgeSet G E v (n + 1)) :
    (∀ w : DelV G E, (delSG G E).edist ⟨v, hv⟩ w ≠ (n + 1 : ℕ)) ∧
    (∀ w : DelV G E, (delSG G E).Reachable ⟨v, hv⟩ w → (delSG G E).edist ⟨v, hv⟩ w ≤ n) ∧
    walkEdgeSet G E v (n + 1) = walkEdgeSet G E v (n + 2) := by
  have hno : ∀ w, (delSG G E).edist ⟨v, hv⟩ w ≠ (n + 1 : ℕ) := fun w hed ↦
    let ⟨_, he1, he0⟩ := exists_mem_walkEdgeSet_sdiff_of_edist hv hed; he0 (heq ▸ he1)
  have hle : ∀ w, (delSG G E).Reachable ⟨v, hv⟩ w → (delSG G E).edist ⟨v, hv⟩ w ≤ n := fun w h ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨z, hz⟩ := exists_edist_eq_of_le (Order.add_one_le_of_lt hgt)
      (SimpleGraph.edist_ne_top_iff_reachable.mpr h)
    exact hno z hz
  exact ⟨hno, hle, Subset.antisymm (walkEdgeSet_mono (Nat.le_succ _)) fun e ⟨_, u, hu, hi⟩ ↦
    ⟨hv, u, hle u (SimpleGraph.edist_ne_top_iff_reachable.mp
      (lt_of_le_of_lt hu (ENat.natCast_lt_top _)).ne), hi⟩⟩

/-- Ball-overlap equivalence relation on active incident vertices at stage `n`. -/
noncomputable def approxSetoid (G : SubNatSimpleGraph) (n : ℕ) (E : Set (Sym2 ℕ)) :
    Setoid {v : ℕ // v ∈ incidentVerts G E ∧ walkEdgeSet G E v n ≠ walkEdgeSet G E v (n + 1)} :=
  ⟨fun u v ↦ Relation.EqvGen (fun a b ↦
    (walkEdgeSet G E a.1 (n + 1) ∩ walkEdgeSet G E b.1 (n + 1)).Nonempty) u v,
    Relation.EqvGen.is_equivalence _⟩

@[simp] theorem approxSetoid_r (G : SubNatSimpleGraph) (n : ℕ) (E : Set (Sym2 ℕ))
    (u v : {v : ℕ // v ∈ incidentVerts G E ∧ walkEdgeSet G E v n ≠ walkEdgeSet G E v (n + 1)}) :
    (approxSetoid G n E).r u v ↔ Relation.EqvGen (fun a b ↦
      (walkEdgeSet G E a.1 (n + 1) ∩ walkEdgeSet G E b.1 (n + 1)).Nonempty) u v := Iff.rfl

/-- Pure mathematical upper approximation `comp_{G,n}(E)` matching `compApproxCode`. -/
noncomputable def compApprox (G : SubNatSimpleGraph) (n : ℕ) (E : Sym2NatFinset) : ℕ := by
  classical
  exact if (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) = ∅ then
    if G.verts.Nonempty then
      if walkEdgeSet G E (sInf G.verts) n = walkEdgeSet G E (sInf G.verts) (n + 1) then 0 else 1
    else 0
  else Nat.card (Quotient (approxSetoid G n (E : Set (Sym2 ℕ))))

end ApproxMath

/-! ### 3. Bounded Step Evaluators and `compApproxCode` -/

section BoundedEval
open Primrec (fst snd const pair eq ite cond option_bind option_map option_some list_cons
  list_append list_length list_head? list_range list_map list_flatMap nat_add nat_rec' pred
  unpair)

/-- Pair of graph code and step bound. -/
abbrev CS := NatGraphCode × ℕ
/-- Graph code, step bound, and decoded edge list. -/
abbrev CSE := CS × List (Sym2 ℕ)
/-- Graph code, step bound, decoded edge list, and exploration radius. -/
abbrev CSEQ := CSE × ℕ
/-- Stability record `(vertex, stabilized?, ballEdgeList)`. -/
abbrev SRec := ℕ × Bool × List (Sym2 ℕ)

private theorem primrec_ofNatCode : Primrec Nat.Partrec.Code.ofNatCode :=
  (Primrec.ofNat Nat.Partrec.Code).of_eq fun _ ↦ by rw [← Nat.Partrec.Code.ofNatCode_eq]
private theorem primrec_evalCode {α : Type*} [Primcodable α] {f : NatGraphCode → ℕ}
    (hf : Primrec f) {g : α → CS} (hg : Primrec g) {h : α → ℕ} (hh : Primrec h) :
    Primrec fun a ↦
      Nat.Partrec.Code.evaln (g a).2 (Nat.Partrec.Code.ofNatCode (f (g a).1)) (h a) :=
  Nat.Partrec.Code.primrec_evaln.comp
    (((snd.comp hg).pair (primrec_ofNatCode.comp (hf.comp (fst.comp hg)))).pair hh)
private theorem primrec_ngc : Primrec natGraphCodeEquiv :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl)
private theorem primrec_vCode : Primrec (fun c : NatGraphCode ↦ c.vCode) :=
  (fst.comp primrec_ngc).of_eq fun _ ↦ by rw [natGraphCodeEquiv_apply]
private theorem primrec_eCode : Primrec (fun c : NatGraphCode ↦ c.eCode) :=
  (fst.comp (snd.comp primrec_ngc)).of_eq fun _ ↦ by rw [natGraphCodeEquiv_apply]
private theorem primrec_degCode : Primrec (fun c : NatGraphCode ↦ c.degCode) :=
  (snd.comp (snd.comp primrec_ngc)).of_eq fun _ ↦ by rw [natGraphCodeEquiv_apply]

/-- Bounded query for edge adjacency `(u, v)` at step bound `cs.2`. -/
def tryEdge (cs : CS) (u v : ℕ) : Option Bool :=
  (Nat.Partrec.Code.evaln cs.2 (Nat.Partrec.Code.ofNatCode cs.1.eCode) (Nat.pair u v)).map
    fun y ↦ decide (y = 1)
theorem primrec_tryEdge : Primrec fun p : CS × ℕ × ℕ ↦ tryEdge p.1 p.2.1 p.2.2 :=
  option_map (primrec_evalCode primrec_eCode fst (Primrec₂.natPair.comp (fst.comp snd)
    (snd.comp snd))) ((eq.comp snd (const 1)).decide).to₂

/-- Bounded query for vertex membership `v ∈ V(G)` at step bound `cs.2`. -/
def tryVert (cs : CS) (v : ℕ) : Option Bool :=
  (Nat.Partrec.Code.evaln cs.2 (Nat.Partrec.Code.ofNatCode cs.1.vCode) v).map
    fun y ↦ decide (y = 1)
theorem primrec₂_tryVert : Primrec₂ tryVert :=
  (option_map (primrec_evalCode primrec_vCode fst snd) ((eq.comp snd (const 1)).decide).to₂).to₂

/-- Bounded query for the minimum vertex `sInf V(G)` certified by stage `cs.2`. -/
def tryMinVert (cs : CS) : Option ℕ :=
  (((List.range cs.2).filter fun v ↦ decide (tryVert cs v = some true)).head?).bind fun v₀ ↦
    if ∀ u < v₀, tryVert cs u = some false then some v₀ else none
theorem primrec_tryMinVert : Primrec tryMinVert :=
  have hlt : PrimrecRel (fun (v₀ : ℕ) (cs : CS) ↦ ∀ u < v₀, tryVert cs u = some false) :=
    (eq.comp (primrec_listAll_bool (list_range.comp fst)
      ((eq.comp (primrec₂_tryVert.comp (snd.comp fst) snd) (const (some false))).decide).to₂)
      (const true)).of_eq (by simp)
  option_bind (list_head?.comp (primrec_listFilter_bool (list_range.comp snd)
    ((eq.comp primrec₂_tryVert (const (some true))).decide).to₂))
    (ite (hlt.comp snd fst) (option_some.comp snd) (const none)).to₂

/-- Bounded enumeration of the neighbor list of `v`, certified against `degCode`. -/
def tryNeighbors (cs : CS) (v : ℕ) : Option (List ℕ) :=
  (Nat.Partrec.Code.evaln cs.2 (Nat.Partrec.Code.ofNatCode cs.1.degCode) v).bind fun d ↦
    let ws := (List.range cs.2).filter fun w ↦ decide (tryEdge cs v w = some true)
    if ws.length = d then some ws else none
theorem primrec₂_tryNeighbors : Primrec₂ tryNeighbors :=
  have hws := primrec_listFilter_bool (list_range.comp (snd.comp fst)) ((eq.comp
    (primrec_tryEdge.comp ((fst.comp fst).pair ((snd.comp fst).pair snd)))
    (const (some true))).decide.to₂)
  (option_bind (primrec_evalCode primrec_degCode fst snd) (ite (eq.comp (list_length.comp
    (hws.comp fst)) snd) (option_some.comp (hws.comp fst)) (const none)).to₂).to₂

/-- Bounded filter of edges in `E` belonging to `E(G)`. -/
def tryFilterEdges (cs : CS) (E : Sym2NatFinset) : Option (List (Sym2 ℕ)) :=
  listFlatMapOpt (fun (cs' : CS) (e : Sym2 ℕ) ↦ let p := sym2NatEquiv e
    (tryEdge cs' p.1 (p.1 + p.2)).map fun b ↦ if b then [e] else []) cs (finsetToList E)
theorem primrec₂_tryFilterEdges : Primrec₂ tryFilterEdges :=
  have hte := primrec_tryEdge.comp (fst.pair ((fst.comp (primrec_sym2NatEquiv.comp snd)).pair
    (nat_add.comp (fst.comp (primrec_sym2NatEquiv.comp snd))
      (snd.comp (primrec_sym2NatEquiv.comp snd)))))
  have hcons : Primrec₂ fun (q : CS × Sym2 ℕ) (b : Bool) ↦ if b then [q.2] else [] :=
    (cond snd (list_cons.comp (snd.comp fst) (const [])) (const [])).to₂.of_eq fun _ b ↦ by
      cases b <;> rfl
  (primrec_listFlatMapOpt (option_map hte hcons).to₂ fst
    (primrec_finsetToList.comp snd)).to₂.of_eq fun _ _ ↦ rfl

/-- Single bounded BFS expansion step in `G \ q.2`. -/
def tryBfsStep (q : CSE) (vis : List ℕ) : Option (List ℕ) :=
  (listFlatMapOpt (fun (q' : CSE) (u : ℕ) ↦ (tryNeighbors q'.1 u).map fun ws ↦
    ws.filter fun w ↦ !decide (s(u, w) ∈ q'.2)) q vis).map fun newVs ↦ listDedup (vis ++ newVs)
theorem primrec₂_tryBfsStep : Primrec₂ tryBfsStep :=
  have h2 : Primrec₂ fun (p : CSE × ℕ) (ws : List ℕ) ↦
      ws.filter fun w ↦ !decide (s(p.2, w) ∈ p.1.2) := primrec_listFilter_bool snd
    (Primrec.not.comp ((primrecRel_listMem.comp (primrec_sym2Mk.comp (snd.comp (fst.comp fst))
      snd) (snd.comp (fst.comp (fst.comp fst)))).decide)).to₂
  (option_map (primrec_listFlatMapOpt (option_map (primrec₂_tryNeighbors.comp (fst.comp fst) snd)
    h2).to₂ fst snd) (primrec_listDedup.comp (list_append.comp (snd.comp fst) snd)).to₂).to₂.of_eq
    fun _ _ ↦ rfl

/-- Bounded BFS listing all vertices within distance `k` of `v₀` in `G \ q.2`. -/
def tryBfsVerts (q : CSE) (v₀ k : ℕ) : Option (List ℕ) :=
  Nat.rec (motive := fun _ ↦ Option (List ℕ)) (some [v₀]) (fun _ IH ↦ IH.bind (tryBfsStep q)) k
theorem tryBfsVerts_zero (q : CSE) (v₀ : ℕ) : tryBfsVerts q v₀ 0 = some [v₀] := by
  rw [tryBfsVerts]; rfl
theorem tryBfsVerts_succ (q : CSE) (v₀ k : ℕ) :
    tryBfsVerts q v₀ (k + 1) = (tryBfsVerts q v₀ k).bind (tryBfsStep q) := by
  rw [tryBfsVerts, tryBfsVerts]
theorem primrec_tryBfsVerts :
    Primrec fun p : CSE × ℕ × ℕ ↦ tryBfsVerts p.1 p.2.1 p.2.2 :=
  (nat_rec' (snd.comp snd) (option_some.comp (list_cons.comp (fst.comp snd) (const [])))
    (option_bind (snd.comp snd) (primrec₂_tryBfsStep.comp (fst.comp (fst.comp fst))
      snd).to₂).to₂).of_eq fun _ ↦ rfl

/-- Bounded enumeration of filtered edges incident to `verts`. -/
def tryIncidentEdgesBy {α : Type*} (pred : α → ℕ → ℕ → Bool) (q : CS × α)
    (verts : List ℕ) : Option (List (Sym2 ℕ)) :=
  (listFlatMapOpt (fun (q' : CS × α) (u : ℕ) ↦ (tryNeighbors q'.1 u).map fun ws ↦
    (ws.filter (pred q'.2 u)).map fun w ↦ s(u, w)) q verts).map listDedup
theorem primrec₂_tryIncidentEdgesBy {α : Type*} [Primcodable α]
    {pred : α → ℕ → ℕ → Bool} (hpred : Primrec fun p : α × ℕ × ℕ ↦ pred p.1 p.2.1 p.2.2) :
    Primrec₂ (tryIncidentEdgesBy pred) :=
  have hflt : Primrec₂ fun (p : (CS × α) × ℕ) (ws : List ℕ) ↦
      (ws.filter (pred p.1.2 p.2)).map fun w ↦ s(p.2, w) :=
    (list_map (primrec_listFilter_bool snd (hpred.comp ((snd.comp (fst.comp (fst.comp fst))).pair
      ((snd.comp (fst.comp fst)).pair snd))).to₂)
      (primrec_sym2Mk.comp (snd.comp (fst.comp fst)) snd).to₂).to₂
  (option_map (primrec_listFlatMapOpt (option_map (primrec₂_tryNeighbors.comp (fst.comp fst) snd)
    hflt).to₂ fst snd) (primrec_listDedup.comp snd).to₂).to₂.of_eq fun _ _ ↦ rfl

/-- Bounded computation of `walkEdgeSet` at radius `m`. -/
def tryBallEdges (q : CSE) (v₀ m : ℕ) : Option (List (Sym2 ℕ)) :=
  if m = 0 then some [] else (tryBfsVerts q v₀ (m - 1)).bind fun verts ↦
    tryIncidentEdgesBy (fun E u w ↦ !decide (s(u, w) ∈ E)) q verts
theorem primrec_tryBallEdges :
    Primrec fun p : CSE × ℕ × ℕ ↦ tryBallEdges p.1 p.2.1 p.2.2 := by
  have hp : Primrec fun p : List (Sym2 ℕ) × ℕ × ℕ ↦ !decide (s(p.2.1, p.2.2) ∈ p.1) :=
    Primrec.not.comp ((primrecRel_listMem.comp
      (primrec_sym2Mk.comp (fst.comp snd) (snd.comp snd)) fst).decide)
  have hinc : Primrec₂ fun (p : CSE × ℕ × ℕ) (vs : List ℕ) ↦
      tryIncidentEdgesBy (fun E u w ↦ !decide (s(u, w) ∈ E)) p.1 vs :=
    ((primrec₂_tryIncidentEdgesBy hp).comp (fst.comp fst) snd).to₂
  have hrec : Primrec fun p : CSE × ℕ × ℕ ↦ if p.2.2 = 0 then some [] else
      (tryBfsVerts p.1 p.2.1 p.2.2.pred).bind
        (tryIncidentEdgesBy (fun E u w ↦ !decide (s(u, w) ∈ E)) p.1) :=
    ite (eq.comp (snd.comp snd) (const 0)) (const (some []))
      (option_bind (primrec_tryBfsVerts.comp
        (fst.pair ((fst.comp snd).pair (pred.comp (snd.comp snd))))) hinc)
  exact hrec.of_eq fun p ↦ by rw [tryBallEdges, Nat.pred_eq_sub_one]

/-- Boolean check that every element of `l₁` lies in `l₂`. -/
def edgeListSubsetBool (l₁ l₂ : List (Sym2 ℕ)) : Bool := l₁.all fun e ↦ decide (e ∈ l₂)
theorem edgeListSubsetBool_eq_true {l₁ l₂ : List (Sym2 ℕ)} :
    edgeListSubsetBool l₁ l₂ = true ↔ ∀ e ∈ l₁, e ∈ l₂ := by simp [edgeListSubsetBool]
theorem primrec₂_edgeListSubsetBool : Primrec₂ edgeListSubsetBool :=
  ((PrimrecRel.forall_mem_list (primrecRel_listMem (α := Sym2 ℕ))).decide.comp fst snd).to₂.of_eq
    fun _ _ ↦ Bool.eq_iff_iff.mpr (by simp [edgeListSubsetBool])

/-- Deduplicated list of endpoints of edges in `l`. -/
def incidentVertsList (l : List (Sym2 ℕ)) : List ℕ :=
  listDedup (l.flatMap fun e ↦ [(sym2NatEquiv e).1, (sym2NatEquiv e).1 + (sym2NatEquiv e).2])
theorem mem_incidentVertsList {l : List (Sym2 ℕ)} {v : ℕ} :
    v ∈ incidentVertsList l ↔ ∃ e ∈ l, v ∈ e := by
  simp only [incidentVertsList, (listDedup_props _).2, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  exact ⟨fun ⟨e, he, hv⟩ ↦ ⟨e, he, by rw [← sym2NatEquiv_eta e, Sym2.mem_iff]; exact hv⟩,
    fun ⟨e, he, hv⟩ ↦ ⟨e, he, by rw [← sym2NatEquiv_eta e, Sym2.mem_iff] at hv; exact hv⟩⟩
theorem primrec_incidentVertsList : Primrec incidentVertsList :=
  primrec_listDedup.comp <| list_flatMap Primrec.id <| (list_cons.comp (fst.comp
    (primrec_sym2NatEquiv.comp snd)) (list_cons.comp (nat_add.comp (fst.comp
    (primrec_sym2NatEquiv.comp snd)) (snd.comp (primrec_sym2NatEquiv.comp snd))) (const []))).to₂

/-- Boolean equality check between two edge lists as sets. -/
def edgeListEqBool (b₀ b₁ : List (Sym2 ℕ)) : Bool :=
  edgeListSubsetBool b₀ b₁ && edgeListSubsetBool b₁ b₀
theorem primrec₂_edgeListEqBool : Primrec₂ edgeListEqBool :=
  (Primrec.and.comp (primrec₂_edgeListSubsetBool.comp fst snd)
    (primrec₂_edgeListSubsetBool.comp snd fst)).to₂.of_eq fun _ _ ↦ rfl
theorem edgeListEqBool_eq_true {b₀ b₁ : List (Sym2 ℕ)} :
    edgeListEqBool b₀ b₁ = true ↔ ∀ e, e ∈ b₀ ↔ e ∈ b₁ := by
  simp only [edgeListEqBool, edgeListSubsetBool_eq_true, Bool.and_eq_true]
  exact ⟨fun ⟨a, b⟩ e ↦ ⟨a e, b e⟩, fun h ↦ ⟨(h · |>.1), (h · |>.2)⟩⟩

/-- Bounded check whether `walkEdgeSet` around `v` stabilized between `q.2` and `q.2 + 1`. -/
def tryBallStable (q : CSEQ) (v : ℕ) : Option (Bool × List (Sym2 ℕ)) :=
  (tryBallEdges q.1 v q.2).bind fun b₀ ↦ (tryBallEdges q.1 v (q.2 + 1)).map fun b₁ ↦
    (edgeListEqBool b₀ b₁, b₁)
theorem primrec₂_tryBallStable : Primrec₂ tryBallStable :=
  have b0 := primrec_tryBallEdges.comp ((fst.comp fst).pair (snd.pair (snd.comp fst)))
  have b1 := primrec_tryBallEdges.comp ((fst.comp (fst.comp fst)).pair
    ((snd.comp fst).pair (nat_add.comp (snd.comp (fst.comp fst)) (const 1))))
  have pr : Primrec₂ fun (p : (CSEQ × ℕ) × List (Sym2 ℕ)) (b₁ : List (Sym2 ℕ)) ↦
      (edgeListEqBool p.2 b₁, b₁) :=
    ((primrec₂_edgeListEqBool.comp (snd.comp fst) snd).pair snd).to₂
  (option_bind b0 (option_map b1 pr).to₂).to₂.of_eq fun _ _ ↦ rfl

/-- Bounded stability record evaluation across a list of incident vertices. -/
def tryBallStableList (q : CSEQ) (vs : List ℕ) : Option (List SRec) :=
  listFlatMapOpt (fun (q' : CSEQ) (v : ℕ) ↦ (tryBallStable q' v).map fun r ↦ [(v, r)]) q vs
theorem primrec₂_tryBallStableList : Primrec₂ tryBallStableList :=
  (primrec_listFlatMapOpt (option_map primrec₂_tryBallStable (list_cons.comp
    ((snd.comp fst).pair snd) (const [])).to₂).to₂ fst snd).to₂.of_eq fun _ _ ↦ rfl

/-- Overlap predicate between two stability edge-ball records. -/
def pairEdgeOverlap (_ : Unit) (p q : SRec) : Bool := decide (∃ e ∈ p.2.2, e ∈ q.2.2)
theorem primrec_pairEdgeOverlap :
    Primrec fun t : Unit × SRec × SRec ↦ pairEdgeOverlap t.1 t.2.1 t.2.2 :=
  (((PrimrecRel.exists_mem_list (primrecRel_listMem (α := Sym2 ℕ))).comp (snd.comp (snd.comp
    (fst.comp snd))) (snd.comp (snd.comp (snd.comp snd)))).decide).of_eq fun _ ↦ rfl

/-- Bounded computation of `compApprox` from a pre-filtered edge list `q.1.2`. -/
def tryCompApproxList (q : CSEQ) : Option ℕ :=
  if q.1.2 = [] then (tryMinVert q.1.1).bind fun v₀ ↦ (tryBallStable ((q.1.1, []), q.2) v₀).map
    fun r ↦ if r.1 then 0 else 1
  else (tryBallStableList q (incidentVertsList q.1.2)).map fun all ↦
    countClasses pairEdgeOverlap () (listDedup (all.filter fun r ↦ !r.2.1))
theorem primrec_tryCompApproxList : Primrec tryCompApproxList :=
  have hst : Primrec fun p : CSEQ × ℕ ↦ tryBallStable ((p.1.1.1, []), p.1.2) p.2 :=
    primrec₂_tryBallStable.comp (((fst.comp (fst.comp fst)).pair (const [])).pair
      (snd.comp fst)) snd
  have h01 : Primrec₂ fun (_ : CSEQ × ℕ) (r : Bool × List (Sym2 ℕ)) ↦ if r.1 then 0 else 1 :=
    (cond (fst.comp snd) (const 0) (const 1)).to₂.of_eq fun _ r ↦ by cases r.1 <;> rfl
  have hcnt : Primrec₂ fun (_ : CSEQ) (all : List SRec) ↦
      countClasses pairEdgeOverlap () (listDedup (all.filter fun r ↦ !r.2.1)) :=
    (((primrec₂_countClasses primrec_pairEdgeOverlap).comp (const ()) (primrec_listDedup.comp
      (primrec_listFilter_bool snd (Primrec.not.comp (fst.comp (snd.comp snd))).to₂)))).to₂.of_eq
      fun _ _ ↦ rfl
  (ite (eq.comp (snd.comp fst) (const [])) (option_bind (primrec_tryMinVert.comp (fst.comp fst))
    (option_map hst h01).to₂) (option_map (primrec₂_tryBallStableList.comp
    Primrec.id (primrec_incidentVertsList.comp (snd.comp fst))) hcnt)).of_eq fun _ ↦ rfl

/-- Stage-`s` bounded evaluator for `compApproxCode`. -/
def tryCompApprox (p : NatGraphCode × Sym2NatFinset × ℕ) (s : ℕ) : Option ℕ :=
  (tryFilterEdges (p.1, s) p.2.1).bind fun eL ↦ tryCompApproxList (((p.1, s), eL), p.2.2)
theorem primrec₂_tryCompApprox : Primrec₂ tryCompApprox :=
  (option_bind (primrec₂_tryFilterEdges.comp ((fst.comp fst).pair snd) (fst.comp (snd.comp fst)))
    (primrec_tryCompApproxList.comp ((((fst.comp (fst.comp fst)).pair (snd.comp fst)).pair
      snd).pair (snd.comp (snd.comp (fst.comp fst))))).to₂).to₂.of_eq fun _ _ ↦ rfl

/-- Uniform partial computable upper approximation `compApproxCode (c, E, n)` matching
`compApprox`. -/
def compApproxCode (p : NatGraphCode × Sym2NatFinset × ℕ) : Part ℕ :=
  Nat.rfindOpt (tryCompApprox p)
theorem partrec_compApproxCode : Partrec compApproxCode :=
  Partrec.rfindOpt primrec₂_tryCompApprox.to_comp

/-- Bounded enumeration of induced edges in the metric ball of radius `r` around `v₀`. -/
def tryInducedBallEdges (cs : CS) (v₀ r : ℕ) : Option (List (Sym2 ℕ)) :=
  (tryBfsVerts (cs, []) v₀ r).bind fun vs ↦
    tryIncidentEdgesBy (fun vs' _ w ↦ decide (w ∈ vs')) (cs, vs) vs
theorem primrec_tryInducedBallEdges :
    Primrec fun p : CS × ℕ × ℕ ↦ tryInducedBallEdges p.1 p.2.1 p.2.2 :=
  have hinc := primrec₂_tryIncidentEdgesBy (pred := fun vs' _ w ↦ decide (w ∈ vs'))
    ((primrecRel_listMem.comp (snd.comp snd) fst).decide)
  (option_bind (primrec_tryBfsVerts.comp ((fst.pair (const [])).pair snd))
    (hinc.comp ((fst.comp fst).pair snd) snd).to₂).of_eq fun _ ↦ rfl

theorem tryEdge_def (cs : CS) (u v : ℕ) :
    tryEdge cs u v =
      (Nat.Partrec.Code.evaln cs.2 (Nat.Partrec.Code.ofNatCode cs.1.eCode) (Nat.pair u v)).map
        fun y ↦ decide (y = 1) := by rw [tryEdge]
theorem tryVert_def (cs : CS) (v : ℕ) :
    tryVert cs v =
      (Nat.Partrec.Code.evaln cs.2 (Nat.Partrec.Code.ofNatCode cs.1.vCode) v).map
        fun y ↦ decide (y = 1) := by rw [tryVert]
theorem tryMinVert_def (cs : CS) :
    tryMinVert cs =
      (((List.range cs.2).filter fun v ↦ decide (tryVert cs v = some true)).head?).bind fun v₀ ↦
        if ∀ u < v₀, tryVert cs u = some false then some v₀ else none := by rw [tryMinVert]
theorem tryNeighbors_def (cs : CS) (v : ℕ) :
    tryNeighbors cs v =
      (Nat.Partrec.Code.evaln cs.2 (Nat.Partrec.Code.ofNatCode cs.1.degCode) v).bind fun d ↦
        let ws := (List.range cs.2).filter fun w ↦ decide (tryEdge cs v w = some true)
        if ws.length = d then some ws else none := by rw [tryNeighbors]
theorem tryFilterEdges_def (cs : CS) (E : Sym2NatFinset) :
    tryFilterEdges cs E =
      listFlatMapOpt (fun (cs' : CS) (e : Sym2 ℕ) ↦ let p := sym2NatEquiv e
        (tryEdge cs' p.1 (p.1 + p.2)).map fun b ↦ if b then [e] else []) cs (finsetToList E) := by
  rw [tryFilterEdges]
theorem tryBfsStep_def (q : CSE) (vis : List ℕ) :
    tryBfsStep q vis =
      (listFlatMapOpt (fun (q' : CSE) (u : ℕ) ↦ (tryNeighbors q'.1 u).map fun ws ↦
        ws.filter fun w ↦ !decide (s(u, w) ∈ q'.2)) q vis).map fun newVs ↦
        listDedup (vis ++ newVs) := by rw [tryBfsStep]
theorem tryIncidentEdgesBy_def {α : Type*} (pred : α → ℕ → ℕ → Bool) (q : CS × α)
    (verts : List ℕ) :
    tryIncidentEdgesBy pred q verts =
      (listFlatMapOpt (fun (q' : CS × α) (u : ℕ) ↦ (tryNeighbors q'.1 u).map fun ws ↦
        (ws.filter (pred q'.2 u)).map fun w ↦ s(u, w)) q verts).map listDedup := by
  rw [tryIncidentEdgesBy]
theorem tryBallEdges_def (q : CSE) (v₀ m : ℕ) :
    tryBallEdges q v₀ m =
      if m = 0 then some [] else (tryBfsVerts q v₀ (m - 1)).bind fun verts ↦
        tryIncidentEdgesBy (fun E u w ↦ !decide (s(u, w) ∈ E)) q verts := by
  rw [tryBallEdges]
theorem tryBallStable_def (q : CSEQ) (v : ℕ) :
    tryBallStable q v = (tryBallEdges q.1 v q.2).bind fun b₀ ↦
      (tryBallEdges q.1 v (q.2 + 1)).map fun b₁ ↦ (edgeListEqBool b₀ b₁, b₁) := by
  rw [tryBallStable]
theorem tryBallStableList_def (q : CSEQ) (vs : List ℕ) :
    tryBallStableList q vs =
      listFlatMapOpt (fun (q' : CSEQ) (v : ℕ) ↦ (tryBallStable q' v).map fun r ↦ [(v, r)]) q
        vs := by rw [tryBallStableList]
theorem tryCompApproxList_def (q : CSEQ) :
    tryCompApproxList q =
      if q.1.2 = [] then (tryMinVert q.1.1).bind fun v₀ ↦ (tryBallStable ((q.1.1, []), q.2) v₀).map
        fun r ↦ if r.1 then 0 else 1
      else (tryBallStableList q (incidentVertsList q.1.2)).map fun all ↦
        countClasses pairEdgeOverlap () (listDedup (all.filter fun r ↦ !r.2.1)) := by
  rw [tryCompApproxList]
theorem tryCompApprox_def (p : NatGraphCode × Sym2NatFinset × ℕ) (s : ℕ) :
    tryCompApprox p s =
      (tryFilterEdges (p.1, s) p.2.1).bind fun eL ↦
        tryCompApproxList (((p.1, s), eL), p.2.2) := by rw [tryCompApprox]
theorem compApproxCode_def (p : NatGraphCode × Sym2NatFinset × ℕ) :
    compApproxCode p = Nat.rfindOpt (tryCompApprox p) := by rw [compApproxCode]
theorem tryInducedBallEdges_def (cs : CS) (v₀ r : ℕ) :
    tryInducedBallEdges cs v₀ r =
      (tryBfsVerts (cs, []) v₀ r).bind fun vs ↦
        tryIncidentEdgesBy (fun vs' _ w ↦ decide (w ∈ vs')) (cs, vs) vs := by
  rw [tryInducedBallEdges]
theorem compApprox_eq_zero_of_empty_verts {G : SubNatSimpleGraph} (n : ℕ) {E : Sym2NatFinset}
    (hE : (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) = ∅) (hV : ¬ G.verts.Nonempty) :
    compApprox G n E = 0 := by
  classical
  simp only [compApprox, hE, hV, ↓reduceIte]
theorem compApprox_eq_zero_of_stable {G : SubNatSimpleGraph} (n : ℕ) {E : Sym2NatFinset}
    (hE : (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) = ∅) (hV : G.verts.Nonempty)
    (hst : walkEdgeSet G E (sInf G.verts) n = walkEdgeSet G E (sInf G.verts) (n + 1)) :
    compApprox G n E = 0 := by
  classical
  simp only [compApprox, hE, hV, hst, ↓reduceIte]
theorem compApprox_eq_one_of_unstable {G : SubNatSimpleGraph} (n : ℕ) {E : Sym2NatFinset}
    (hE : (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) = ∅) (hV : G.verts.Nonempty)
    (hst : walkEdgeSet G E (sInf G.verts) n ≠ walkEdgeSet G E (sInf G.verts) (n + 1)) :
    compApprox G n E = 1 := by
  classical
  simp only [compApprox, hE, hV, hst, ↓reduceIte]
theorem compApprox_eq_of_inter_nonempty {G : SubNatSimpleGraph} (n : ℕ) {E : Sym2NatFinset}
    (hE : (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) ≠ ∅) :
    compApprox G n E = Nat.card (Quotient (approxSetoid G n (E : Set (Sym2 ℕ)))) := by
  classical
  simp only [compApprox, hE, ↓reduceIte]
theorem pairEdgeOverlap_def (u : Unit) (p q : SRec) :
    pairEdgeOverlap u p q = decide (∃ e ∈ p.2.2, e ∈ q.2.2) := by rw [pairEdgeOverlap]

end BoundedEval

end Papers.arxiv_2409_03113
