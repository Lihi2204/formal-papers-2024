/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03113.InfinitePaths

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Computability.Primrec.Code
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Interval
import TauCeti.Computability.RecursiveIn

/-!
# Unrestricted Lemma 4.3 (`sep-y-vecinos`)

Formalizes the unrestricted statement of Lemma 4.3 (`\label{sep-y-vecinos}`,
`main.tex` L642–644) on top of
`Papers/arxiv_2409_03113/InfinitePaths.lean` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
* `incidentPairCodeSet`: encoded natural-number set representing `incidentPairSet G`.
* `mem_incidentPairSet_iff_exists_ball_cut`: combinatorial enlargement equivalence reducing
  `(E, v) ∈ incidentPairSet G` to boundary vertices `u` outside a connected finite vertex set
  `S ⊇ incidentVerts G E` containing `v`.
* `exists_incidentPairCode`, `incidentPairCode`, `incidentPairAlgo`, `recursiveIn_incidentPairAlgo`,
  `incidentPairAlgo_eq`, `turingReducible_incidentPair_sep`, `lemma_4_3`: uniform single-oracle
  algorithm and Turing reduction `(incidentPairCodeSet G).oracle ≤ᵀ (sepSetCode G).oracle` for all
  connected infinite highly computable graphs `G`.
-/

public section

open Encodable Denumerable Set
open TauCeti.Oracle.Single (Code)
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

private lemma pbind_some (a : ℕ) (f : ℕ →. ℕ) :
    (Part.some a >>= f) = f a := Part.bind_some a f

private lemma ppair_some (a b : ℕ) :
    (Nat.pair <$> Part.some a <*> Part.some b) = Part.some (Nat.pair a b) := by
  rw [Part.map_eq_map, Part.map_some]
  change Part.bind (Part.some (Nat.pair a)) (fun f ↦ Part.map f (Part.some b)) = _
  rw [Part.bind_some, Part.map_some]

private lemma recursiveIn_bind {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f : α →. β} {g : β →. σ}
    (hf : RecursiveIn O f) (hg : RecursiveIn O g) :
    RecursiveIn O (fun a ↦ (f a).bind g) := by
  refine (Nat.RecursiveIn.comp hg hf).of_eq fun n ↦ ?_
  cases decode (α := α) n with
  | none => simp
  | some a =>
    ext y
    simp only [Part.coe_some, Part.bind_some, Part.bind_eq_bind, Part.bind_map, encodek,
      Part.mem_bind_iff, Part.mem_map_iff]
    exact ⟨fun ⟨b, hb, c, hc, h⟩ ↦ ⟨c, Part.mem_bind_iff.mpr ⟨b, hb, hc⟩, h⟩,
      fun ⟨c, hbc, h⟩ ↦ let ⟨b, hb, hc⟩ := Part.mem_bind_iff.mp hbc; ⟨b, hb, c, hc, h⟩⟩

private lemma recursiveIn_eval_bool {α : Type} [Primcodable α] (O : ℕ →. ℕ) (e : Code) :
    RecursiveIn {O} (fun a : α ↦ (Code.eval O e (primEncode a)).map fun y ↦ decide (y = 1)) := by
  have hcomp : RecursiveIn {O} (fun a : α ↦ Code.eval O e (primEncode a)) :=
    (recursiveIn_bind (Computable.encode (α := α)).computableIn.recursiveIn
      (RecursiveIn.iff_nat.mpr (Code.recursiveIn_eval O e))).of_eq fun a ↦
        Part.bind_some (primEncode a) (Code.eval O e)
  have hdec : RecursiveIn {O} (fun y : ℕ ↦ Part.some (decide (y = 1))) :=
    ((Primrec.eq.comp Primrec.id (Primrec.const 1)).decide).computableIn.recursiveIn
  exact (recursiveIn_bind hcomp hdec).of_eq fun a ↦ by ext b; simp [Part.mem_bind_iff,
    Part.mem_map_iff, eq_comm]

private lemma partrec_boolToNat {α : Type} [Primcodable α] {f : α →. Bool} (hf : Partrec f) :
    Partrec (fun a ↦ (f a).map fun b ↦ if b then (1 : ℕ) else 0) :=
  have hc : Computable (fun q : α × Bool ↦ if q.2 then (1 : ℕ) else 0) :=
    (Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0)).to_comp.of_eq
      fun ⟨_, b⟩ ↦ by cases b <;> rfl
  hf.map hc.to₂

/-! ### 1. Encoded Set and Combinatorial Enlargement Lemma -/

section CombinatorialEnlargement

/-- Encoded set in `ℕ` representing `incidentPairSet G` via `primEncode`. -/
def incidentPairCodeSet (G : SubNatSimpleGraph) : Set ℕ :=
  {n | ∃ p : Sym2NatFinset × ℕ, primEncode p = n ∧ p ∈ incidentPairSet G}

theorem incidentPairCodeSet_def (G : SubNatSimpleGraph) :
    incidentPairCodeSet G =
      {n | ∃ p : Sym2NatFinset × ℕ, primEncode p = n ∧ p ∈ incidentPairSet G} := by
  rw [incidentPairCodeSet]

@[simp]
theorem mem_incidentPairCodeSet_iff {G : SubNatSimpleGraph} {n : ℕ} :
    n ∈ incidentPairCodeSet G ↔
      ∃ p : Sym2NatFinset × ℕ, primEncode p = n ∧ p ∈ incidentPairSet G := by
  rw [incidentPairCodeSet_def]; rfl

private lemma walk_last_in_finset_aux {G : Graph ℕ (Sym2 ℕ)} {S : Finset ℕ} {a b : ℕ}
    (q : G.Walk a b) (hbS : b ∉ S) :
    (a ∉ S ∧ ∀ z ∈ q.support, z ∉ S) ∨
    ∃ (s u : ℕ) (e : Sym2 ℕ) (_ : G.Walk a s) (_ : G.IsLink e s u) (q₂ : G.Walk u b),
      s ∈ S ∧ u ∉ S ∧ (∀ z ∈ q₂.support, z ∉ S) := by
  induction q with
  | nil =>
    exact .inl ⟨hbS, fun z hz ↦ by
      rw [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hbS⟩
  | @cons a y b e hl r ih =>
    rcases ih hbS with ⟨hyS, hsupp⟩ | ⟨s, u, e', q₁, hl', q₂, hsS, huS, hsupp⟩
    · by_cases haS : a ∈ S
      · exact .inr ⟨a, y, e, .nil, hl, r, haS, hyS, hsupp⟩
      · exact .inl ⟨haS, fun z hz ↦ by
          rw [Graph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz; exacts [haS, hsupp z hz]⟩
    · exact .inr ⟨s, u, e', Graph.Walk.cons e hl q₁, hl', q₂, hsS, huS, hsupp⟩

private lemma walk_last_in_finset {G : Graph ℕ (Sym2 ℕ)} {S : Finset ℕ} {v w : ℕ}
    (p : G.Walk v w) (hvS : v ∈ S) (hwS : w ∉ S) :
    ∃ (s u : ℕ) (e : Sym2 ℕ) (_ : G.Walk v s) (_ : G.IsLink e s u) (p₂ : G.Walk u w),
      s ∈ S ∧ u ∉ S ∧ (∀ z ∈ p₂.support, z ∉ S) := by
  rcases walk_last_in_finset_aux p hwS with ⟨hv_not, _⟩ | hfound
  · exact absurd hvS hv_not
  · exact hfound

private lemma walk_not_mem_finset_to_deleteEdges {G : SubNatSimpleGraph} {S : Finset ℕ}
    {E_S : Set (Sym2 ℕ)}
    (hE_S : E_S = {e ∈ E(G.toGraph) | ∃ w ∈ S, G.toGraph.Inc e w})
    {u w : ℕ} (huG : u ∈ G.verts) (p : G.toGraph.Walk u w)
    (hsupp : ∀ z ∈ p.support, z ∉ S) :
    (G.toGraph.deleteEdges E_S).Reachable u w := by
  induction p with
  | @nil u => exact Graph.Reachable.refl (mem_delVerts.mpr huG)
  | @cons a y b e hl q ih =>
    have haS : a ∉ S := hsupp a (Graph.Walk.start_mem_support _)
    have hyS : y ∉ S := hsupp y (by
      rw [Graph.Walk.support_cons, List.mem_cons]
      exact .inr (Graph.Walk.start_mem_support q))
    have hnot : e ∉ E_S := by
      rw [hE_S]
      rintro ⟨_, z, hzS, hinc⟩
      rcases hinc.eq_or_eq_of_isLink hl with rfl | rfl
      · exact haS hzS
      · exact hyS hzS
    exact ((Graph.deleteEdges_isLink ..).mpr ⟨hl, hnot⟩).reachable.trans
      (ih (G.vertexSet_toGraph ▸ hl.right_mem) fun z hz ↦
        hsupp z (by rw [Graph.Walk.support_cons, List.mem_cons]; exact .inr hz))

private lemma walk_lift_le {G H : Graph ℕ (Sym2 ℕ)} (hle : G ≤ H) {u v : ℕ}
    (p : G.Walk u v) : ∃ q : H.Walk u v, q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons a y b e hl r ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨Graph.Walk.cons e (Graph.IsLink.mono hle hl) q, by
      simp only [Graph.Walk.support_cons, hq]⟩

/-- **Combinatorial Enlargement Lemma**: if `S : Finset ℕ` contains `v` and all vertices
incident to `E`, and `E_S` is the edge cut incident to `S`, then `(E, v)` lies in
`incidentPairSet G` if and only if some boundary neighbor `u ∈ G.verts \ S` adjacent to `S` is
reachable from `v` in `G \ E` and satisfies `(E_S, u) ∈ incidentPairSet G`. -/
theorem mem_incidentPairSet_iff_exists_ball_cut {G : SubNatSimpleGraph}
    (hloc : ∀ w ∈ V(G.toGraph), (G.toGraph.incidenceSet w).Finite)
    {E : Sym2NatFinset} (hEsub : (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph))
    {v : ℕ} (hv_inc : v ∈ incidentVerts G E)
    {S : Finset ℕ} (hvS : v ∈ S) (hSV : (S : Set ℕ) ⊆ G.verts)
    {E_S : Sym2NatFinset}
    (hE_S : (E_S : Set (Sym2 ℕ)) = {e ∈ E(G.toGraph) | ∃ w ∈ S, G.toGraph.Inc e w})
    (hIncSub : incidentVerts G E ⊆ (S : Set ℕ)) :
    (E, v) ∈ incidentPairSet G ↔
      ∃ u ∈ G.verts, u ∉ S ∧ (∃ s ∈ S, G.graph.Adj s u) ∧
        (G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).Reachable v u ∧
        (E_S, u) ∈ incidentPairSet G := by
  classical
  have hE_sub_ES : (E : Set (Sym2 ℕ)) ⊆ (E_S : Set (Sym2 ℕ)) := fun e he ↦ by
    obtain ⟨a, b, hl⟩ := G.toGraph.exists_isLink_of_mem_edgeSet (hEsub he)
    have ha : a ∈ incidentVerts G E := mem_incidentVerts_iff.mpr ⟨e, ⟨he, hEsub he⟩, hl.inc_left⟩
    rw [hE_S]; exact ⟨hEsub he, a, hIncSub ha, hl.inc_left⟩
  have hES_sub_G : (E_S : Set (Sym2 ℕ)) ⊆ E(G.toGraph) := fun e he ↦ by
    rw [hE_S] at he; exact he.1
  have hdel_le : G.toGraph.deleteEdges (E_S : Set (Sym2 ℕ)) ≤
      G.toGraph.deleteEdges (E : Set (Sym2 ℕ)) :=
    ⟨fun _ hx ↦ mem_delVerts.mpr (mem_delVerts.mp hx), fun e x y hl ↦ by
      rw [Graph.deleteEdges_isLink] at hl ⊢
      exact ⟨hl.1, fun he ↦ hl.2 (hE_sub_ES he)⟩⟩
  have hv_del : v ∈ DelV G E := mem_delVerts.mpr (incidentVerts_subset_verts hv_inc)
  constructor
  · intro hv_pair
    have hCv_inf := (mem_incidentPairSet_iff.mp hv_pair).2.2.2
    let HE := G.toGraph.deleteEdges (E : Set (Sym2 ℕ))
    let HES := G.toGraph.deleteEdges (E_S : Set (Sym2 ℕ))
    let Cv := HE.connectedComponentOf v hv_del
    have hlocC : ∀ x ∈ V(Cv.1), (Cv.1.incidenceSet x).Finite := fun x hx ↦
      (hloc x (G.vertexSet_toGraph ▸ mem_delVerts.mp (Cv.2.le.vertexSet_mono hx))).subset
        fun _ he ↦ ((Graph.deleteEdges_inc ..).mp (he.mono Cv.2.le)).1
    have hVinf : V(Cv.1).Infinite :=
      Graph.infinite_vertexSet_of_infinite_edgeSet_of_locallyFinite hlocC hCv_inf
    have hVdiff_inf : (V(Cv.1) \ (S : Set ℕ)).Infinite := hVinf.sdiff S.finite_toSet
    let U : Set ℕ := {u ∈ G.verts | u ∉ S ∧ (∃ s ∈ S, G.graph.Adj s u) ∧ HE.Reachable v u}
    have hU_fin : U.Finite := by
      have hsub : U ⊆ ⋃ s ∈ S, {u : ℕ | G.graph.Adj s u} := fun u ⟨_, _, ⟨s, hsS, hadj⟩, _⟩ ↦
        Set.mem_biUnion hsS hadj
      exact (S.finite_toSet.biUnion fun s _ ↦ (finite_adjSet hloc s).1).subset hsub
    have hcov : V(Cv.1) \ (S : Set ℕ) ⊆
        ⋃ u ∈ U, ⋃ (hu : u ∈ DelV G E_S), V((HES.connectedComponentOf u hu).1) := by
      rintro w ⟨hwCv, hwS⟩
      have hreach_vw : HE.Reachable v w :=
        (HE.mem_vertexSet_connectedComponentOf_iff hv_del).mp hwCv
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hreach_vw
      obtain ⟨s, u, e, p₁, hl, p₂, hsS, huS, hsupp⟩ := walk_last_in_finset p hvS hwS
      have hl' := hl
      rw [Graph.deleteEdges_isLink, G.toGraph_isLink] at hl'
      obtain ⟨⟨hsG, huG, hadj_su, rfl⟩, _⟩ := hl'
      have hreach_vu : HE.Reachable v u :=
        (p₁.reachable (mem_delVerts.mpr (hSV hvS))).trans hl.reachable
      have huU : u ∈ U := ⟨huG, huS, ⟨s, hsS, hadj_su⟩, hreach_vu⟩
      have hu_del : u ∈ DelV G E_S := mem_delVerts.mpr huG
      obtain ⟨p₂', hp₂'⟩ := walk_lift_le Graph.deleteEdges_le p₂
      have hreach_uw : HES.Reachable u w :=
        walk_not_mem_finset_to_deleteEdges hE_S huG p₂' (hp₂' ▸ hsupp)
      exact Set.mem_biUnion huU (Set.mem_iUnion.mpr ⟨hu_del,
        (HES.mem_vertexSet_connectedComponentOf_iff hu_del).mpr hreach_uw⟩)
    by_contra hno
    push Not at hno
    have hfin_uni : (⋃ u ∈ U, ⋃ (hu : u ∈ DelV G E_S),
        V((HES.connectedComponentOf u hu).1)).Finite := by
      refine hU_fin.biUnion fun u huU ↦ ?_
      by_cases hu_del : u ∈ DelV G E_S
      · have hfin_comp : V((HES.connectedComponentOf u hu_del).1).Finite := by
          by_contra hVinf_u
          have hEinf_u : E((HES.connectedComponentOf u hu_del).1).Infinite :=
            (HES.connectedComponentOf u hu_del).2.connected.infinite_edgeSet_of_infinite_vertexSet
              hVinf_u
          obtain ⟨huG, huS, hs_adj, hreach_vu⟩ := huU
          obtain ⟨s, hsS, hadj⟩ := hs_adj
          have hlink : G.toGraph.IsLink s(s, u) s u :=
            G.toGraph_isLink.mpr ⟨hSV hsS, huG, hadj, rfl⟩
          have hu_inc : u ∈ incidentVerts G E_S :=
            mem_incidentVerts_iff.mpr
              ⟨s(s, u), ⟨by rw [hE_S]; exact ⟨hlink.edge_mem, s, hsS, hlink.inc_left⟩,
                hlink.edge_mem⟩, hlink.inc_right⟩
          exact hno u huG huS ⟨s, hsS, hadj⟩ hreach_vu
            (mem_incidentPairSet_iff.mpr ⟨hES_sub_G, hu_inc, hu_del, hEinf_u⟩)
        exact Set.finite_iUnion fun _ ↦ hfin_comp
      · exact Set.finite_iUnion fun h ↦ absurd h hu_del
    exact hVdiff_inf (hfin_uni.subset hcov)
  · rintro ⟨u, huG, huS, ⟨s, hsS, hadj⟩, hreach_vu, hu_pair⟩
    have hu_inc_ES : u ∈ incidentVerts G E_S := (mem_incidentPairSet_iff.mp hu_pair).2.1
    obtain ⟨hu_del_ES, hDu_inf⟩ := (mem_incidentPairSet_iff.mp hu_pair).2.2
    have hu_del_E : u ∈ DelV G E := mem_delVerts.mpr huG
    let Du := (G.toGraph.deleteEdges (E_S : Set (Sym2 ℕ))).connectedComponentOf u hu_del_ES
    let Cv := (G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf v hv_del
    have hDu_sub_Cv : V(Du.1) ⊆ V(Cv.1) := fun x hx ↦ by
      have hux : (G.toGraph.deleteEdges (E_S : Set (Sym2 ℕ))).Reachable u x :=
        ((G.toGraph.deleteEdges (E_S : Set (Sym2 ℕ))).mem_vertexSet_connectedComponentOf_iff
          hu_del_ES).mp hx
      exact ((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).mem_vertexSet_connectedComponentOf_iff
        hv_del).mpr (hreach_vu.trans (Graph.Reachable.mono hdel_le hux))
    have hCv_inf : E(Cv.1).Infinite := hDu_inf.mono fun e he ↦ by
      obtain ⟨x, y, hl⟩ := Du.1.exists_isLink_of_mem_edgeSet he
      have hlE : (G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).IsLink e x y :=
        Graph.IsLink.mono (Du.2.le.trans hdel_le) hl
      exact mem_edgeSet_connectedComponent_of_isLink hlE (hDu_sub_Cv hl.left_mem)
        (hDu_sub_Cv hl.right_mem)
    exact mem_incidentPairSet_iff.mpr ⟨hEsub, hv_inc, hv_del, hCv_inf⟩

private lemma connected_induce_delSG_empty_ball {G : SubNatSimpleGraph} {v : ℕ}
    (hvG : v ∈ G.verts) (R : ℕ) :
    (G.graph.induce {w : ℕ | ∃ hw : w ∈ DelV G ∅,
      (delSG G ∅).edist ⟨v, mem_delVerts.mpr hvG⟩ ⟨w, hw⟩ ≤ R}).Connected := by
  classical
  let hv₀ : v ∈ DelV G ∅ := mem_delVerts.mpr hvG
  let S : Set ℕ := {w : ℕ | ∃ hw : w ∈ DelV G ∅, (delSG G ∅).edist ⟨v, hv₀⟩ ⟨w, hw⟩ ≤ R}
  have hvS : v ∈ S := ⟨hv₀, by simp⟩
  have hlift : ∀ {a b : DelV G ∅} (q : (delSG G ∅).Walk a b)
      (ha : (delSG G ∅).edist ⟨v, hv₀⟩ a ≤ R)
      (hb : (delSG G ∅).edist ⟨v, hv₀⟩ b ≤ R),
      (∀ z ∈ q.support, (delSG G ∅).edist ⟨v, hv₀⟩ z ≤ R) →
      (G.graph.induce S).Reachable ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, hb⟩ := by
    intro a b q; induction q with
    | nil => intro ha hb _; obtain rfl : ha = hb := Subsingleton.elim _ _; exact .refl _
    | @cons a x b hadj r ih =>
      intro ha hb hq
      have hx : (delSG G ∅).edist ⟨v, hv₀⟩ x ≤ R := by
        refine hq x ?_
        rw [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact .inr (SimpleGraph.Walk.start_mem_support r)
      have hadjS : (G.graph.induce S).Adj ⟨a.1, a.2, ha⟩ ⟨x.1, x.2, hx⟩ :=
        (delSG_adj.mp hadj).1
      exact hadjS.reachable.trans (ih hx hb fun z hz ↦
        hq z (by rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact .inr hz))
  have hreach : ∀ w : S, (G.graph.induce S).Reachable ⟨v, hvS⟩ w := by
    rintro ⟨w, ⟨hw, hdw⟩⟩
    obtain ⟨p, hp⟩ := (delSG G ∅).exists_walk_of_edist_ne_top
      (lt_of_le_of_lt hdw (ENat.natCast_lt_top R)).ne
    have hlen : p.length ≤ R := by exact_mod_cast hp.symm ▸ hdw
    exact hlift p hvS.2 hdw (walk_support_edist_le p (by simp [hlen]))
  exact (SimpleGraph.connected_iff _).mpr
    ⟨fun x y ↦ (hreach x).symm.trans (hreach y), ⟨⟨v, hvS⟩⟩⟩

end CombinatorialEnlargement

/-! ### 2. Uniform Single-Oracle Algorithm and Unrestricted Lemma 4.3 -/

section UniformAlgorithm

open Primrec (fst snd const pair eq ite cond option_some option_bind option_map
  list_length nat_add nat_sub unpair)

private def listSubsetBool (l₁ l₂ : List ℕ) : Bool := l₁.all fun x ↦ decide (x ∈ l₂)

private lemma primrec₂_listSubsetBool : Primrec₂ listSubsetBool :=
  ((PrimrecRel.forall_mem_list (primrecRel_listMem (α := ℕ))).decide.comp fst snd).to₂.of_eq
    fun _ _ ↦ Bool.eq_iff_iff.mpr (by simp [listSubsetBool])

private lemma listSubsetBool_eq_true {l₁ l₂ : List ℕ} :
    listSubsetBool l₁ l₂ = true ↔ ∀ x ∈ l₁, x ∈ l₂ := by simp [listSubsetBool]

private def tryValidIncident (cs : CS) (E : Sym2NatFinset) (v : ℕ) : Option Bool :=
  (tryFilterEdges cs E).map fun eL ↦
    edgeListSubsetBool (finsetToList E) eL && decide (v ∈ incidentVertsList eL)

private lemma primrec_tryValidIncident :
    Primrec fun p : CS × Sym2NatFinset × ℕ ↦ tryValidIncident p.1 p.2.1 p.2.2 := by
  have h1 := primrec₂_tryFilterEdges.comp (fst (α := CS) (β := Sym2NatFinset × ℕ)) (fst.comp snd)
  have hsub := primrec₂_edgeListSubsetBool.comp
    (primrec_finsetToList.comp (fst.comp (snd.comp (fst (α := CS × Sym2NatFinset × ℕ)
      (β := List (Sym2 ℕ)))))) snd
  have hv := (primrecRel_listMem.comp (snd.comp (snd.comp (fst (α := CS × Sym2NatFinset × ℕ)
    (β := List (Sym2 ℕ))))) (primrec_incidentVertsList.comp snd)).decide
  exact option_map h1 (Primrec.and.comp hsub hv).to₂

private def validIncidentCode (p : NatGraphCode × Sym2NatFinset × ℕ) : Part Bool :=
  Nat.rfindOpt fun s ↦ tryValidIncident (p.1, s) p.2.1 p.2.2

private lemma partrec_validIncidentCode : Partrec validIncidentCode :=
  Partrec.rfindOpt (primrec_tryValidIncident.comp
    (((fst (α := NatGraphCode) (β := Sym2NatFinset × ℕ)).comp fst).pair snd |>.pair
      (snd.comp (fst (α := NatGraphCode × Sym2NatFinset × ℕ) (β := ℕ))))).to₂.to_comp

private lemma validIncidentCode_eq {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (E : Sym2NatFinset) (v : ℕ)
    [Decidable ((E : Set (Sym2 ℕ)) ⊆ E(G.toGraph) ∧ v ∈ incidentVerts G E)] :
    validIncidentCode (c, E, v) =
      Part.some (decide ((E : Set (Sym2 ℕ)) ⊆ E(G.toGraph) ∧ v ∈ incidentVerts G E)) := by
  obtain ⟨_, s₀, hcr, _, hEB⟩ := exists_codeReady_covering hc ∅ Set.finite_empty E
  obtain ⟨eL₀, heL₀⟩ := tryFilterEdges_ready hcr hEB
  refine rfindOpt_eq_some_of ⟨s₀, _, by rw [tryValidIncident, heL₀, Option.map_some]⟩
    fun s b hb ↦ ?_
  rw [tryValidIncident] at hb
  obtain ⟨eL, heL, rfl⟩ := Option.map_eq_some_iff.mp hb
  have heL_iff := tryFilterEdges_eq_some hc heL
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true, edgeListSubsetBool_eq_true,
    decide_eq_true_eq, incidentVertsList_iff heL_iff]
  simp only [mem_finsetToList, heL_iff, Set.mem_inter_iff, Finset.mem_coe, Set.subset_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun e he ↦ (h1 e he).2, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun e he ↦ ⟨he, h1 e he⟩, h2⟩⟩

private def tryFindCoverBall (p : NatGraphCode × Sym2NatFinset × ℕ) (k : ℕ) :
    Option (List ℕ) :=
  (tryBfsVerts ((p.1, k.unpair.2), []) p.2.2 k.unpair.1).bind fun vs ↦
    if listSubsetBool (incidentVertsList (finsetToList p.2.1)) vs then some vs else none

private lemma primrec₂_tryFindCoverBall : Primrec₂ tryFindCoverBall := by
  have hbfs := primrec_tryBfsVerts.comp
    ((((fst (α := NatGraphCode) (β := Sym2NatFinset × ℕ)).comp fst).pair
        (snd.comp (unpair.comp snd))).pair (const []) |>.pair
      ((snd.comp (snd.comp (fst (α := NatGraphCode × Sym2NatFinset × ℕ) (β := ℕ)))).pair
        (fst.comp (unpair.comp snd))))
  have hinc : Primrec fun q : (NatGraphCode × Sym2NatFinset × ℕ) × ℕ ↦
      incidentVertsList (finsetToList q.1.2.1) :=
    primrec_incidentVertsList.comp (primrec_finsetToList.comp (fst.comp (snd.comp fst)))
  have hchk : Primrec₂ fun (q : (NatGraphCode × Sym2NatFinset × ℕ) × ℕ) (vs : List ℕ) ↦
      if listSubsetBool (incidentVertsList (finsetToList q.1.2.1)) vs then some vs else none :=
    (ite (eq.comp (primrec₂_listSubsetBool.comp (hinc.comp fst) snd) (const true))
      (option_some.comp snd) (const none)).to₂
  exact (option_bind hbfs hchk).to₂.of_eq fun _ _ ↦ rfl

private def findCoverBallCode (p : NatGraphCode × Sym2NatFinset × ℕ) : Part (List ℕ) :=
  Nat.rfindOpt (tryFindCoverBall p)

private lemma partrec_findCoverBallCode : Partrec findCoverBallCode :=
  Partrec.rfindOpt primrec₂_tryFindCoverBall.to_comp

private lemma findCoverBallCode_eq {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hconn : G.toGraph.Connected)
    (hloc : ∀ w ∈ V(G.toGraph), (G.toGraph.incidenceSet w).Finite)
    {E : Sym2NatFinset} (hEsub : (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph))
    {v : ℕ} (hv_inc : v ∈ incidentVerts G E) :
    ∃ (S : Finset ℕ) (vs : List ℕ),
      findCoverBallCode (c, E, v) = Part.some vs ∧
      vs.toFinset = S ∧ v ∈ S ∧ (S : Set ℕ) ⊆ G.verts ∧
      (G.graph.induce (S : Set ℕ)).Connected ∧
      incidentVerts G E ⊆ (S : Set ℕ) := by
  classical
  have hvG : v ∈ G.verts := incidentVerts_subset_verts hv_inc
  have hv₀ : v ∈ DelV G ∅ := mem_delVerts.mpr hvG
  have heL_iff : ∀ e, e ∈ finsetToList E ↔ e ∈ (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) := fun e ↦ by
    rw [mem_finsetToList, Set.inter_eq_left.mpr hEsub]
    rfl
  have hinc_iff := incidentVertsList_iff heL_iff
  let distInc : ℕ → ℕ := fun w ↦
    if hw : w ∈ DelV G ∅ then ((delSG G ∅).edist ⟨v, hv₀⟩ ⟨w, hw⟩).toNat else 0
  let R₀ : ℕ := (incidentVertsList (finsetToList E)).toFinset.sup distInc
  let _ : (delSG G ∅).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc ∅ u).fintype
  let U : Set ℕ := Subtype.val '' (delSG G ∅).metricBall ⟨v, hv₀⟩ R₀
  have hU : U.Finite := ((delSG G ∅).finite_metricBall ⟨v, hv₀⟩ R₀).image _
  obtain ⟨_, s₀, hcr, hcov, _⟩ := exists_codeReady_covering hc U hU ∅
  obtain ⟨vs₀, hvs₀⟩ := tryBfsVerts_ready hc hvG (F := ∅) (eL := []) (by simp) fun u hu ↦
    have huU := hcov u.1 ⟨u, SimpleGraph.mem_metricBall_iff.mpr hu, rfl⟩
    tryNeighbors_ready hc hcr huU.1 huU.2
  have hvs₀_iff := tryBfsVerts_eq_some hc hvG (F := ∅) (by simp) hvs₀
  have hsub₀ : listSubsetBool (incidentVertsList (finsetToList E)) vs₀ = true := by
    rw [listSubsetBool_eq_true]
    intro w hw
    have hw_inc : w ∈ incidentVerts G E := (hinc_iff w).mp hw
    have hwG : w ∈ G.verts := incidentVerts_subset_verts hw_inc
    have hw_del : w ∈ DelV G ∅ := mem_delVerts.mpr hwG
    have hreach : (delSG G ∅).Reachable ⟨v, hv₀⟩ ⟨w, hw_del⟩ := delSG_reachable_iff.mpr <| by
      rw [Graph.deleteEdges_empty]
      exact hconn.reachable (G.vertexSet_toGraph ▸ hvG) (G.vertexSet_toGraph ▸ hwG)
    have hne : (delSG G ∅).edist ⟨v, hv₀⟩ ⟨w, hw_del⟩ ≠ ⊤ :=
      SimpleGraph.edist_ne_top_iff_reachable.mpr hreach
    have hle : ((delSG G ∅).edist ⟨v, hv₀⟩ ⟨w, hw_del⟩).toNat ≤ R₀ := by
      have hsup := Finset.le_sup (f := distInc) (List.mem_toFinset.mpr hw)
      dsimp only [distInc] at hsup
      simp only [hw_del, ↓reduceDIte] at hsup
      exact hsup
    rw [hvs₀_iff]
    refine ⟨hw_del, ?_⟩
    rw [← ENat.natCast_toNat hne]
    exact_mod_cast hle
  have hex : ∃ k vs, tryFindCoverBall (c, E, v) k = some vs :=
    ⟨Nat.pair R₀ s₀, vs₀, by
      dsimp only [tryFindCoverBall]
      rw [Nat.unpair_pair, hvs₀, Option.bind_some, ite_eq_left_iff.mpr fun h ↦ absurd hsub₀ h]⟩
  obtain ⟨k, hk⟩ := Part.dom_iff_mem.mp (let ⟨k, vs, h⟩ := hex; Nat.rfindOpt_dom.mpr ⟨k, vs, h⟩)
  obtain ⟨k', hk'⟩ := Nat.rfindOpt_spec hk
  dsimp only [tryFindCoverBall] at hk'
  obtain ⟨vs, hvs, hchk⟩ := Option.bind_eq_some_iff.mp hk'
  split_ifs at hchk with hsub
  obtain rfl := Option.some.inj hchk
  have hvs_iff := tryBfsVerts_eq_some hc hvG (F := ∅) (by simp) hvs
  let R := k'.unpair.1
  let Bset : Set ℕ := {w : ℕ | ∃ hw : w ∈ DelV G ∅, (delSG G ∅).edist ⟨v, hv₀⟩ ⟨w, hw⟩ ≤ R}
  have hS_coe : (vs.toFinset : Set ℕ) = Bset := by
    ext w; simp only [Finset.mem_coe, List.mem_toFinset, hvs_iff]; rfl
  refine ⟨vs.toFinset, vs, Part.eq_some_iff.mpr hk, rfl, ?_, ?_, ?_, ?_⟩
  · exact List.mem_toFinset.mpr ((hvs_iff v).mpr ⟨hv₀, by simp⟩)
  · intro w hw
    obtain ⟨hw_del, _⟩ := (hvs_iff w).mp (List.mem_toFinset.mp hw)
    exact mem_delVerts.mp hw_del
  · rw [hS_coe]
    exact connected_induce_delSG_empty_ball hvG R
  · intro w hw
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (listSubsetBool_eq_true.mp hsub w
      ((hinc_iff w).mpr hw)))

private def tryNeighborList (cs : CS) (w : ℕ) : Option (List ℕ) := tryNeighbors cs w

private lemma primrec₂_tryNeighborList : Primrec₂ tryNeighborList := primrec₂_tryNeighbors

/-- Bounded enumeration of all neighbors of vertices in `S` not belonging to `S`. -/
private def tryBoundaryNeighbors (cs : CS) (S : List ℕ) : Option (List ℕ) :=
  (listFlatMapOpt tryNeighborList cs S).map fun ws ↦ listDedup (ws.filter fun u ↦ !decide (u ∈ S))

private lemma primrec₂_tryBoundaryNeighbors : Primrec₂ tryBoundaryNeighbors := by
  have hpred : Primrec₂ fun (S : List ℕ) (u : ℕ) ↦ !decide (u ∈ S) :=
    (Primrec.not.comp (primrecRel_listMem.comp snd fst).decide).to₂
  have hflt : Primrec₂ fun (S ws : List ℕ) ↦ ws.filter fun u ↦ !decide (u ∈ S) :=
    (primrec_listFilter_bool snd (hpred.comp (fst.comp fst) snd).to₂).to₂
  have hded : Primrec₂ fun (S ws : List ℕ) ↦ listDedup (ws.filter fun u ↦ !decide (u ∈ S)) :=
    (primrec_listDedup.comp hflt).to₂
  have hmap : Primrec₂ fun (S : List ℕ) (ows : Option (List ℕ)) ↦
      ows.map fun ws ↦ listDedup (ws.filter fun u ↦ !decide (u ∈ S)) :=
    (option_map snd (hded.comp (fst.comp fst) snd).to₂).to₂
  have h1 : Primrec fun p : CS × List ℕ ↦ listFlatMapOpt tryNeighborList p.1 p.2 :=
    primrec_listFlatMapOpt primrec₂_tryNeighborList fst snd
  exact (hmap.comp snd h1).to₂.of_eq fun _ _ ↦ rfl

private def boundaryNeighborsCode (p : NatGraphCode × List ℕ) : Part (List ℕ) :=
  Nat.rfindOpt fun s ↦ tryBoundaryNeighbors (p.1, s) p.2

private lemma partrec_boundaryNeighborsCode : Partrec boundaryNeighborsCode :=
  Partrec.rfindOpt (primrec₂_tryBoundaryNeighbors.comp
    ((fst (α := NatGraphCode) (β := List ℕ)).comp fst |>.pair snd)
    (snd.comp (fst (α := NatGraphCode × List ℕ) (β := ℕ)))).to₂.to_comp

private lemma boundaryNeighborsCode_eq {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (S : Finset ℕ) (vs : List ℕ) (hvs : ∀ w, w ∈ vs ↔ w ∈ S) :
    ∃ U : List ℕ, boundaryNeighborsCode (c, vs) = Part.some U ∧
      U.Nodup ∧ ∀ u, u ∈ U ↔ u ∉ S ∧ ∃ s ∈ S, G.graph.Adj s u := by
  obtain ⟨_, s₀, hcr, hcov, _⟩ := exists_codeReady_covering hc (S : Set ℕ) S.finite_toSet ∅
  obtain ⟨raw₀, hraw₀⟩ := isSome_listFlatMapOpt (f := tryNeighborList) (a := (c, s₀)) (l := vs)
    fun w hw ↦
      have hwS : w ∈ (S : Set ℕ) := (hvs w).mp hw
      tryNeighbors_ready hc hcr (hcov w hwS).1 (hcov w hwS).2
  have hex : ∃ s U, tryBoundaryNeighbors (c, s) vs = some U :=
    ⟨s₀, _, by rw [tryBoundaryNeighbors, hraw₀, Option.map_some]⟩
  obtain ⟨U, hU⟩ := Part.dom_iff_mem.mp (let ⟨s, U, h⟩ := hex; Nat.rfindOpt_dom.mpr ⟨s, U, h⟩)
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec hU
  rw [tryBoundaryNeighbors] at hs'
  obtain ⟨raw, hraw, rfl⟩ := Option.map_eq_some_iff.mp hs'
  obtain ⟨hall, hm⟩ := mem_listFlatMapOpt hraw
  refine ⟨listDedup (raw.filter fun u ↦ !decide (u ∈ vs)), Part.eq_some_iff.mpr hU,
    (listDedup_props _).1, fun u ↦ ?_⟩
  rw [(listDedup_props _).2, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, hvs u, hm]
  constructor
  · rintro ⟨⟨w, hw, ws, hws, hu_ws⟩, huS⟩
    exact ⟨huS, w, (hvs w).mp hw, (tryNeighbors_eq_some hc hws).2 u |>.mp hu_ws⟩
  · rintro ⟨huS, w, hwS, hadj⟩
    have hw : w ∈ vs := (hvs w).mpr hwS
    obtain ⟨ws, hws⟩ := hall w hw
    exact ⟨⟨w, hw, ws, hws, (tryNeighbors_eq_some hc hws).2 u |>.mpr hadj⟩, huS⟩

private def prepCutCode (p : NatGraphCode × Sym2NatFinset × ℕ) : Part ℕ :=
  (findCoverBallCode p).bind fun vs ↦
    (incidentEdgesOfFinsetCode (p.1, vs.toFinset)).bind fun E_S ↦
      (boundaryNeighborsCode (p.1, vs)).map fun U ↦ primEncode (E_S, U)

private lemma partrec_prepCutCode : Partrec prepCutCode := by
  have h1 : Partrec (fun q : (NatGraphCode × Sym2NatFinset × ℕ) × List ℕ ↦
      incidentEdgesOfFinsetCode (q.1.1, q.2.toFinset)) :=
    partrec_incidentEdgesOfFinsetCode.comp
      ((Computable.fst.comp Computable.fst).pair (primrec_listToFinset.to_comp.comp Computable.snd))
  have h2 : Partrec (fun t : ((NatGraphCode × Sym2NatFinset × ℕ) × List ℕ) × Sym2NatFinset ↦
      boundaryNeighborsCode (t.1.1.1, t.1.2)) :=
    partrec_boundaryNeighborsCode.comp
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.fst))
  have h3 : Computable (fun r : (((NatGraphCode × Sym2NatFinset × ℕ) × List ℕ) ×
      Sym2NatFinset) × List ℕ ↦ primEncode (r.1.2, r.2)) :=
    Computable.encode.comp ((Computable.snd.comp Computable.fst).pair Computable.snd)
  exact partrec_findCoverBallCode.bind (h1.bind (h2.map h3.to₂).to₂).to₂

private abbrev StageInput := (NatGraphCode × Sym2NatFinset × ℕ) × (Sym2NatFinset × List ℕ)

private def filterInList (U br : List ℕ) : List ℕ := U.filter fun u ↦ decide (u ∈ br)

private lemma primrec₂_filterInList : Primrec₂ filterInList :=
  (primrec_listFilter_bool fst (primrecRel_listMem.comp snd (snd.comp fst)).decide.to₂).to₂.of_eq
    fun _ _ ↦ rfl

private def stageResCode (U : List ℕ) (p : (Bool × List (Sym2 ℕ)) × List ℕ) : ℕ :=
  if p.1.1 then 1 else 2 + primEncode (filterInList U p.2)

private lemma primrec₂_stageResCode : Primrec₂ stageResCode :=
  (ite (eq.comp (fst.comp (fst.comp snd)) (const true)) (const 1)
    (nat_add.comp (const 2)
      (Primrec.encode.comp (primrec₂_filterInList.comp fst (snd.comp snd))))).to₂.of_eq
    fun _ ⟨⟨b, _⟩, _⟩ ↦ by cases b <;> rfl

private def stageAfterEdges (p : (CS × List (Sym2 ℕ)) × ((ℕ × ℕ) × List ℕ)) : ℕ :=
  ((tryBallStable (p.1, p.2.1.2) p.2.1.1).bind fun res ↦
    (tryBfsVerts p.1 p.2.1.1 p.2.1.2).map fun br ↦
      stageResCode p.2.2 (res, br)).getD 0

private lemma primrec_stageAfterEdges : Primrec stageAfterEdges :=
  have hstab : Primrec fun p : (CS × List (Sym2 ℕ)) × ((ℕ × ℕ) × List ℕ) ↦
      tryBallStable (p.1, p.2.1.2) p.2.1.1 :=
    primrec₂_tryBallStable.comp (fst.pair (snd.comp (fst.comp snd))) (fst.comp (fst.comp snd))
  have hbfs : Primrec fun p : (CS × List (Sym2 ℕ)) × ((ℕ × ℕ) × List ℕ) ↦
      tryBfsVerts p.1 p.2.1.1 p.2.1.2 :=
    primrec_tryBfsVerts.comp (fst.pair (fst.comp snd))
  have hmap : Primrec₂ fun p : (CS × List (Sym2 ℕ)) × ((ℕ × ℕ) × List ℕ) ↦
      fun res : Bool × List (Sym2 ℕ) ↦
        (tryBfsVerts p.1 p.2.1.1 p.2.1.2).map fun br ↦ stageResCode p.2.2 (res, br) :=
    (Primrec.option_map (hbfs.comp fst)
      (primrec₂_stageResCode.comp (snd.comp (snd.comp (fst.comp fst)))
        ((snd.comp fst).pair snd)).to₂).to₂
  Primrec.option_getD.comp (Primrec.option_bind hstab hmap) (const 0)

/-- Total primitive-recursive stage evaluator returning `0` on insufficient fuel, `1` if the
ball stabilized (finite component), or `2 + primEncode cands` otherwise. -/
private def tryStageBall (p : StageInput) (k : ℕ) : ℕ :=
  ((tryFilterEdges (p.1.1, k.unpair.2) p.1.2.1).map fun eL ↦
    stageAfterEdges (((p.1.1, k.unpair.2), eL), ((p.1.2.2, k.unpair.1), p.2.2))).getD 0

private lemma primrec₂_tryStageBall : Primrec₂ tryStageBall :=
  have hcs : Primrec fun q : StageInput × ℕ ↦ (q.1.1.1, q.2.unpair.2) :=
    (fst.comp (fst.comp fst)).pair (snd.comp (unpair.comp snd))
  have hvrU : Primrec fun q : StageInput × ℕ ↦ ((q.1.1.2.2, q.2.unpair.1), q.1.2.2) :=
    ((snd.comp (snd.comp (fst.comp fst))).pair (fst.comp (unpair.comp snd))).pair
      (snd.comp (snd.comp fst))
  have hflt : Primrec fun q : StageInput × ℕ ↦
      tryFilterEdges (q.1.1.1, q.2.unpair.2) q.1.1.2.1 :=
    primrec₂_tryFilterEdges.comp hcs (fst.comp (snd.comp (fst.comp fst)))
  have hsome : Primrec₂ fun (q : StageInput × ℕ) (eL : List (Sym2 ℕ)) ↦
      stageAfterEdges (((q.1.1.1, q.2.unpair.2), eL), ((q.1.1.2.2, q.2.unpair.1), q.1.2.2)) :=
    (primrec_stageAfterEdges.comp (((hcs.comp fst).pair snd).pair (hvrU.comp fst))).to₂
  (Primrec.option_getD.comp (Primrec.option_map hflt hsome) (const 0)).to₂.of_eq fun _ _ ↦ rfl

private lemma primrec_stageExtract :
    Primrec fun q : (NatGraphCode × Sym2NatFinset × List ℕ) × ℕ ↦
      primEncode (q.1.1, q.1.2.1, (q.1.2.2[q.2]?).getD 0) :=
  Primrec.encode.comp ((fst (α := NatGraphCode) (β := Sym2NatFinset × List ℕ)).comp fst |>.pair
    ((fst.comp (snd.comp (fst (α := NatGraphCode × Sym2NatFinset × List ℕ) (β := ℕ)))).pair
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp
        (snd.comp (snd.comp (fst (α := NatGraphCode × Sym2NatFinset × List ℕ) (β := ℕ)))) snd)
        (const 0))))

private lemma tryStageBall_ready {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hloc : ∀ w ∈ V(G.toGraph), (G.toGraph.incidenceSet w).Finite)
    (E : Sym2NatFinset) {v : ℕ} (hvG : v ∈ G.verts) (E_S : Sym2NatFinset)
    (U_list : List ℕ) (r : ℕ) :
    ∃ (fuel : ℕ) (res : Bool × List (Sym2 ℕ)) (bfs : List ℕ),
      tryStageBall ((c, E, v), (E_S, U_list)) (Nat.pair r fuel) =
        (if res.1 then 1 else 2 + primEncode (filterInList U_list bfs)) ∧
      (res.1 = true ↔ walkEdgeSet G E v r = walkEdgeSet G E v (r + 1)) ∧
      (∀ u, u ∈ bfs ↔ ∃ hu : u ∈ DelV G ((E : Set (Sym2 ℕ)) ∩ E(G.toGraph)),
        (delSG G ((E : Set (Sym2 ℕ)) ∩ E(G.toGraph))).edist
          ⟨v, mem_delVerts.mpr hvG⟩ ⟨u, hu⟩ ≤ r) := by
  let F := (E : Set (Sym2 ℕ)) ∩ E(G.toGraph)
  let _ : (delSG G F).LocallyFinite := fun x ↦ (delSG_finite_neighborSet hloc F x).fintype
  have hvF : v ∈ DelV G F := mem_delVerts.mpr hvG
  let Vcov : Set ℕ := Subtype.val '' (delSG G F).metricBall ⟨v, hvF⟩ (r + 1)
  obtain ⟨_, fuel, hcr, hcov, hEB⟩ :=
    exists_codeReady_covering hc Vcov (((delSG G F).finite_metricBall ⟨v, hvF⟩ (r + 1)).image _) E
  obtain ⟨eL, heL⟩ := tryFilterEdges_ready hcr hEB
  have heL_iff := tryFilterEdges_eq_some hc heL
  obtain ⟨res, hres⟩ := tryBallStable_ready hc hvG heL_iff (n := r) fun w hw ↦
    have hwU := hcov w.1 ⟨w, SimpleGraph.mem_metricBall_iff.mpr hw, rfl⟩
    tryNeighbors_ready hc hcr hwU.1 hwU.2
  obtain ⟨bfs, hbfs⟩ := tryBfsVerts_ready hc hvG heL_iff (k := r) fun w hw ↦
    have hwU := hcov w.1
      ⟨w, SimpleGraph.mem_metricBall_iff.mpr (hw.trans (by exact_mod_cast Nat.le_succ r)), rfl⟩
    tryNeighbors_ready hc hcr hwU.1 hwU.2
  have hst := (tryBallStable_eq_some hc hvG heL_iff hres).1
  simp only [walkEdgeSet_eq_inter_edgeSet] at hst
  refine ⟨fuel, res, bfs, ?_, hst, tryBfsVerts_eq_some hc hvG heL_iff hbfs⟩
  rw [tryStageBall]; simp only [Nat.unpair_pair]; rw [heL, Option.map_some]
  dsimp only [stageAfterEdges]; rw [hres, Option.bind_some, hbfs, Option.map_some, Option.getD_some]
  rfl

private lemma tryStageBall_cases (p : StageInput) (k : ℕ) :
    tryStageBall p k = 0 ∨
    ∃ (eL : List (Sym2 ℕ)) (res : Bool × List (Sym2 ℕ)) (bfs : List ℕ),
      tryFilterEdges (p.1.1, k.unpair.2) p.1.2.1 = some eL ∧
      tryBallStable (((p.1.1, k.unpair.2), eL), k.unpair.1) p.1.2.2 = some res ∧
      tryBfsVerts ((p.1.1, k.unpair.2), eL) p.1.2.2 k.unpair.1 = some bfs ∧
      tryStageBall p k = if res.1 then 1 else 2 + primEncode (filterInList p.2.2 bfs) := by
  have h1 : tryFilterEdges (p.1.1, k.unpair.2) p.1.2.1 = none ∨
      ∃ eL, tryFilterEdges (p.1.1, k.unpair.2) p.1.2.1 = some eL := by
    cases tryFilterEdges (p.1.1, k.unpair.2) p.1.2.1 <;> simp
  rcases h1 with hsf | ⟨eL, hsf⟩
  · left; rw [tryStageBall, hsf]; rfl
  · have h2 : tryBallStable (((p.1.1, k.unpair.2), eL), k.unpair.1) p.1.2.2 = none ∨
        ∃ res, tryBallStable (((p.1.1, k.unpair.2), eL), k.unpair.1) p.1.2.2 = some res := by
      cases tryBallStable (((p.1.1, k.unpair.2), eL), k.unpair.1) p.1.2.2 <;> simp
    rcases h2 with hss | ⟨res, hss⟩
    · left; rw [tryStageBall, hsf, Option.map_some, Option.getD_some]
      dsimp [stageAfterEdges]; rw [hss]; rfl
    · have h3 : tryBfsVerts ((p.1.1, k.unpair.2), eL) p.1.2.2 k.unpair.1 = none ∨
          ∃ bfs, tryBfsVerts ((p.1.1, k.unpair.2), eL) p.1.2.2 k.unpair.1 = some bfs := by
        cases tryBfsVerts ((p.1.1, k.unpair.2), eL) p.1.2.2 k.unpair.1 <;> simp
      rcases h3 with hsb | ⟨bfs, hsb⟩
      · left; rw [tryStageBall, hsf, Option.map_some, Option.getD_some]
        dsimp [stageAfterEdges]; rw [hss, Option.bind_some, hsb]; rfl
      · right; refine ⟨eL, res, bfs, hsf, hss, hsb, ?_⟩
        rw [tryStageBall, hsf, Option.map_some, Option.getD_some]
        dsimp [stageAfterEdges]; rw [hss, Option.bind_some, hsb, Option.map_some, Option.getD_some]
        rfl

private lemma tryStageBall_eq_one_iff (p : StageInput) (k : ℕ) :
    tryStageBall p k = 1 ↔
      ∃ (eL : List (Sym2 ℕ)) (res : Bool × List (Sym2 ℕ)) (bfs : List ℕ),
        tryFilterEdges (p.1.1, k.unpair.2) p.1.2.1 = some eL ∧
        tryBallStable (((p.1.1, k.unpair.2), eL), k.unpair.1) p.1.2.2 = some res ∧
        tryBfsVerts ((p.1.1, k.unpair.2), eL) p.1.2.2 k.unpair.1 = some bfs ∧
        res.1 = true := by
  refine ⟨fun h ↦ ?_, fun ⟨eL, res, bfs, hsf, hss, hsb, hres1⟩ ↦ ?_⟩
  · rcases tryStageBall_cases p k with h0 | ⟨eL, res, bfs, hsf, hss, hsb, hval⟩
    · omega
    · rw [h] at hval
      cases h1 : res.1
      · simp [h1] at hval; omega
      · exact ⟨eL, res, bfs, hsf, hss, hsb, h1⟩
  · rw [tryStageBall, hsf, Option.map_some]
    dsimp only [stageAfterEdges]
    rw [hss, Option.bind_some, hsb, Option.map_some, Option.getD_some, stageResCode, hres1]
    rfl

private lemma tryStageBall_eq_add_iff (p : StageInput) (k n : ℕ) :
    tryStageBall p k = 2 + n ↔
      ∃ (eL : List (Sym2 ℕ)) (res : Bool × List (Sym2 ℕ)) (bfs : List ℕ),
        tryFilterEdges (p.1.1, k.unpair.2) p.1.2.1 = some eL ∧
        tryBallStable (((p.1.1, k.unpair.2), eL), k.unpair.1) p.1.2.2 = some res ∧
        tryBfsVerts ((p.1.1, k.unpair.2), eL) p.1.2.2 k.unpair.1 = some bfs ∧
        res.1 = false ∧ primEncode (filterInList p.2.2 bfs) = n := by
  refine ⟨fun h ↦ ?_, fun ⟨eL, res, bfs, hsf, hss, hsb, hres1, hm⟩ ↦ ?_⟩
  · rcases tryStageBall_cases p k with h0 | ⟨eL, res, bfs, hsf, hss, hsb, hval⟩
    · omega
    · rw [h] at hval
      cases h1 : res.1
      · simp [h1] at hval
        exact ⟨eL, res, bfs, hsf, hss, hsb, h1, by omega⟩
      · simp [h1] at hval; omega
  · rw [tryStageBall, hsf, Option.map_some]
    dsimp only [stageAfterEdges]
    rw [hss, Option.bind_some, hsb, Option.map_some, Option.getD_some, stageResCode, hres1]
    simp [hm]

private lemma not_infinite_comp_of_walkEdgeSet_eq {G : SubNatSimpleGraph}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {E : Set (Sym2 ℕ)} {v : ℕ} (hv : v ∈ DelV G E) {r : ℕ}
    (heq : walkEdgeSet G E v r = walkEdgeSet G E v (r + 1)) :
    ¬ E(((G.toGraph.deleteEdges E).connectedComponentOf v hv).1).Infinite := by
  let H := G.toGraph.deleteEdges E
  let Cv := H.connectedComponentOf v hv
  have hle := (walkEdgeSet_stable_imp hv heq).2.1
  let _ : (delSG G E).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc E u).fintype
  have hVfin : V(Cv.1).Finite := by
    refine (((delSG G E).finite_metricBall ⟨v, hv⟩ r).image Subtype.val).subset fun w hw ↦ ?_
    have hreach := (H.mem_vertexSet_connectedComponentOf_iff hv).mp hw
    exact ⟨⟨w, hreach.right_mem⟩, SimpleGraph.mem_metricBall_iff.mpr
      (hle ⟨w, hreach.right_mem⟩ (delSG_reachable_iff.mpr hreach)), rfl⟩
  exact Set.not_infinite.mpr ((hVfin.biUnion fun u hu ↦ hloc u
    (Graph.deleteEdges_le.vertexSet_mono (Cv.2.le.vertexSet_mono hu))).subset fun e he ↦ by
    obtain ⟨x, _, hl⟩ := Cv.1.exists_isLink_of_mem_edgeSet he
    exact Set.mem_biUnion hl.left_mem ((G.toGraph.mem_incidenceSet x e).mpr
      (hl.inc_left.mono (Cv.2.le.trans Graph.deleteEdges_le))))

private lemma exists_walkEdgeSet_stable_of_not_infinite {G : SubNatSimpleGraph}
    {E : Set (Sym2 ℕ)} {v : ℕ} (hv : v ∈ DelV G E)
    (hfin : ¬ E(((G.toGraph.deleteEdges E).connectedComponentOf v hv).1).Infinite) :
    ∃ r : ℕ, walkEdgeSet G E v r = walkEdgeSet G E v (r + 1) := by
  classical
  have hfin' : E(((G.toGraph.deleteEdges E).connectedComponentOf v hv).1).Finite :=
    Set.not_infinite.mp hfin
  let B : Finset (Sym2 ℕ) := hfin'.toFinset
  have hsub : ∀ n, walkEdgeSet G E v n ⊆
      E(((G.toGraph.deleteEdges E).connectedComponentOf v hv).1) := fun n e he ↦ by
    cases n with
    | zero => rw [walkEdgeSet_zero] at he; exact he.elim
    | succ k =>
      rw [walkEdgeSet_succ] at he
      obtain ⟨_, u, hud, _, hl⟩ := he
      have huR : (G.toGraph.deleteEdges E).Reachable v u.1 :=
        delSG_reachable_iff.mp (SimpleGraph.edist_ne_top_iff_reachable.mp
          (lt_of_le_of_lt hud (ENat.natCast_lt_top k)).ne)
      exact mem_edgeSet_connectedComponent_of_isLink hl
        (((G.toGraph.deleteEdges E).mem_vertexSet_connectedComponentOf_iff hv).mpr huR)
        (((G.toGraph.deleteEdges E).mem_vertexSet_connectedComponentOf_iff hv).mpr
          (huR.trans hl.reachable))
  by_contra hno; push Not at hno
  have hcard : ∀ n, n ≤ (hfin'.subset (hsub n)).toFinset.card := fun n ↦ by
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hss : (hfin'.subset (hsub k)).toFinset ⊂ (hfin'.subset (hsub (k + 1))).toFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he ↦ (Set.Finite.mem_toFinset _).mpr (walkEdgeSet_mono (Nat.le_succ k)
          ((Set.Finite.mem_toFinset _).mp he)), fun heq ↦ hno k ?_⟩
        ext e; simpa only [Set.Finite.mem_toFinset] using Finset.ext_iff.mp heq e
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Finset.card_lt_card hss))
  have hle1 := hcard (B.card + 1)
  have hle2 : (hfin'.subset (hsub (B.card + 1))).toFinset.card ≤ B.card :=
    Finset.card_le_card fun e he ↦ hfin'.mem_toFinset.mpr
      (hsub (B.card + 1) ((Set.Finite.mem_toFinset _).mp he))
  omega

private lemma delSG_edist_congr {G : SubNatSimpleGraph} {F₁ F₂ : Set (Sym2 ℕ)} (h : F₁ = F₂)
    {v u : ℕ} (hv₁ : v ∈ DelV G F₁) (hu₁ : u ∈ DelV G F₁)
    (hv₂ : v ∈ DelV G F₂) (hu₂ : u ∈ DelV G F₂) :
    (delSG G F₁).edist ⟨v, hv₁⟩ ⟨u, hu₁⟩ = (delSG G F₂).edist ⟨v, hv₂⟩ ⟨u, hu₂⟩ := by
  subst h; rfl

/-- **Lemma 4.3 (`\label{sep-y-vecinos}`, unrestricted uniform code)**: there is a single
oracle code `e : TauCeti.Oracle.Single.Code` which, given oracle `(sepSetCode G).oracle` and
input `primEncode (c, E, v)` where `c` realizes a connected infinite locally finite graph `G`,
outputs `Part.some 1` iff `(E, v) ∈ incidentPairSet G`. -/
theorem exists_incidentPairCode :
    ∃ e : TauCeti.Oracle.Single.Code,
      ∀ {G : SubNatSimpleGraph} {c : NatGraphCode},
        RealizesCode c G → G.toGraph.Connected → V(G.toGraph).Infinite →
        (∀ w ∈ V(G.toGraph), (G.toGraph.incidenceSet w).Finite) →
        ∀ (E : Sym2NatFinset) (v : ℕ),
          ∃ b : Bool,
            Code.eval (sepSetCode G).oracle e (primEncode (c, E, v)) =
              Part.some (if b then 1 else 0) ∧
            (b = true ↔ (E, v) ∈ incidentPairSet G) := by
  classical
  obtain ⟨cCut, hcCut⟩ := exists_incidentPairCutCode
  obtain ⟨cId, hId⟩ := scode_of_computable (Computable.id (α := ℕ))
  obtain ⟨cValid, hValid⟩ := scode_of_partrec (partrec_boolToNat partrec_validIncidentCode)
  obtain ⟨cPrep, hPrep⟩ := scode_of_partrec partrec_prepCutCode
  obtain ⟨cStageBall, hStageBall⟩ := scode_of_computable
    (f := fun q : StageInput × ℕ ↦ tryStageBall q.1 q.2) primrec₂_tryStageBall.to_comp
  obtain ⟨cExtract, hExtract⟩ := scode_of_computable primrec_stageExtract.to_comp
  obtain ⟨cLoop, hLoop⟩ := scode_anyLoop_exists (Code.comp cCut cExtract)
  obtain ⟨cPackLoop, hPackLoop⟩ := scode_of_computable
    (f := fun q : StageInput × ℕ ↦
      let cands := (decode (α := List ℕ) (q.2 - 2)).getD []
      Nat.pair (primEncode (q.1.1.1, q.1.2.1, cands)) cands.length)
    (Primrec.encode.comp
      ((Primrec.encode.comp
        ((fst.comp (fst.comp (fst (α := StageInput) (β := ℕ)))).pair
        ((fst.comp (snd.comp (fst (α := StageInput) (β := ℕ)))).pair
        (Primrec.option_getD.comp (Primrec.decode.comp (nat_sub.comp snd (const 2)))
          (const []))))).pair
        (list_length.comp (Primrec.option_getD.comp
          (Primrec.decode.comp (nat_sub.comp snd (const 2))) (const []))))).to_comp
  obtain ⟨cEq0, hEq0⟩ := scode_of_computable
    (Primrec.ite (eq.comp Primrec.id (const 0)) (const 1) (const 0)).to_comp
  obtain ⟨cEq1, hEq1⟩ := scode_of_computable
    (Primrec.ite (eq.comp Primrec.id (const 1)) (const 1) (const 0)).to_comp
  obtain ⟨cEq2, hEq2⟩ := scode_of_computable
    (Primrec.ite (eq.comp Primrec.id (const 2)) (const 1) (const 0)).to_comp
  let cOne := Code.comp Code.succ Code.zero
  let cTwo := Code.comp Code.succ cOne
  let cRunLoop := Code.comp cLoop (Code.comp cPackLoop (Code.pair Code.left cStageBall))
  obtain ⟨cLoopOut, hLoopOut1, hLoopOut0⟩ := scode_cond_exists cRunLoop cTwo Code.zero
  obtain ⟨cAfterStab, hAfterStab1, hAfterStab0⟩ :=
    scode_cond_exists (Code.comp cEq1 cStageBall) cOne cLoopOut
  obtain ⟨cStageNZ, hStageNZ1, hStageNZ0⟩ :=
    scode_cond_exists (Code.comp cEq0 cStageBall) Code.zero cAfterStab
  let cStep := Code.comp cEq0 cStageNZ
  let cFind := Code.comp (Code.rfind' cStep) (Code.pair cId Code.zero)
  let cValidBranch := Code.comp cEq2 (Code.comp cStageNZ (Code.pair cId cFind))
  obtain ⟨cMain, hMain1, hMain0⟩ :=
    scode_cond_exists cValid (Code.comp cValidBranch (Code.pair cId cPrep)) Code.zero
  refine ⟨cMain, fun {G c} hc hconn hinf hloc E v ↦ ?_⟩
  let O := (sepSetCode G).oracle
  have hId' : ∀ n : ℕ, Code.eval O cId n = Part.some n := fun n ↦ hId O n
  have hEq0' : ∀ n : ℕ, Code.eval O cEq0 n = Part.some (if n = 0 then 1 else 0) :=
    fun n ↦ hEq0 O n
  have hEq1' : ∀ n : ℕ, Code.eval O cEq1 n = Part.some (if n = 1 then 1 else 0) :=
    fun n ↦ hEq1 O n
  have hEq2' : ∀ n : ℕ, Code.eval O cEq2 n = Part.some (if n = 2 then 1 else 0) :=
    fun n ↦ hEq2 O n
  have hValidEval : Code.eval O cValid (primEncode (c, E, v)) =
      Part.some (if decide ((E : Set (Sym2 ℕ)) ⊆ E(G.toGraph) ∧ v ∈ incidentVerts G E)
        then 1 else 0) := by
    rw [hValid, validIncidentCode_eq hc E v, Part.map_some]
  by_cases hValidCond : (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph) ∧ v ∈ incidentVerts G E
  · simp only [hValidCond] at hValidEval
    obtain ⟨hEsub, hv_inc⟩ := hValidCond
    have hvG : v ∈ G.verts := incidentVerts_subset_verts hv_inc
    have hv_del : v ∈ DelV G E := mem_delVerts.mpr hvG
    obtain ⟨S, vs, hBall_eq, rfl, hvS, hSV, hSconn, hIncSub⟩ :=
      findCoverBallCode_eq hc hconn hloc hEsub hv_inc
    obtain ⟨E_S, hES_eq, hES_set⟩ := incidentEdgesOfFinsetCode_eq hc hSV
    obtain ⟨U_list, hU_eq, _, hU_mem⟩ :=
      boundaryNeighborsCode_eq hc vs.toFinset vs (fun _ ↦ List.mem_toFinset.symm)
    have hPrepEval : Code.eval O cPrep (primEncode (c, E, v)) =
        Part.some (primEncode (E_S, U_list)) := by
      rw [hPrep]; dsimp only [prepCutCode]
      rw [hBall_eq, Part.bind_some, hES_eq, Part.bind_some, hU_eq, Part.map_some]
    let A : StageInput := ((c, E, v), (E_S, U_list))
    have hSne : vs.toFinset.Nonempty := ⟨v, hvS⟩
    have hStageNZ_eval : ∀ k : ℕ, ∃ y : ℕ,
        Code.eval O cStageNZ (Nat.pair (primEncode A) k) = Part.some y ∧
        (y = 1 ↔ tryStageBall A k = 1) ∧
        (y = 2 ↔ ∃ cands : List ℕ, tryStageBall A k = 2 + primEncode cands ∧
          ∃ u ∈ cands, (E_S, u) ∈ incidentPairSet G) ∧
        (y = 0 ∨ y = 1 ∨ y = 2) := by
      intro k
      have hpair : Nat.pair (primEncode A) k = primEncode (A, k) := rfl
      have hsb : Code.eval O cStageBall (Nat.pair (primEncode A) k) =
          Part.some (tryStageBall A k) := by rw [hpair]; exact hStageBall O (A, k)
      by_cases htb0 : tryStageBall A k = 0
      · have hz : Code.eval O (Code.comp cEq0 cStageBall) (Nat.pair (primEncode A) k) =
            Part.some 1 := by
          rw [Code.eval_comp, hsb, pbind_some, hEq0', htb0]; rfl
        refine ⟨0, ?_, by simp [htb0],
          by simp only [OfNat.zero_ne_ofNat, false_iff, not_exists, not_and]; intro _ h; omega,
          .inl rfl⟩
        rw [hStageNZ1 O _ hz]; simp only [Code.eval_zero]
      · rw [hStageNZ0 O _ (by rw [Code.eval_comp, hsb, pbind_some, hEq0']; simp [htb0])]
        by_cases htb1 : tryStageBall A k = 1
        · refine ⟨1, ?_, by simp [htb1],
            by simp only [OfNat.one_ne_ofNat, false_iff, not_exists, not_and]; intro _ h; omega,
            .inr (.inl rfl)⟩
          rw [hAfterStab1 O _ (by rw [Code.eval_comp, hsb, pbind_some, hEq1', htb1]; rfl)]
          simp [cOne, Code.eval_comp, Code.eval_succ, Code.eval_zero, pbind_some]
        · rw [hAfterStab0 O _ (by rw [Code.eval_comp, hsb, pbind_some, hEq1']; simp [htb1])]
          let m := tryStageBall A k - 2
          have htb : tryStageBall A k = 2 + m := by omega
          obtain ⟨_, _, bfs, _, _, _, _, hm_eq⟩ :=
            (tryStageBall_eq_add_iff A k m).mp htb
          let cands : List ℕ := (decode (α := List ℕ) m).getD []
          have hcands_eq : cands = filterInList U_list bfs := by
            dsimp only [cands]; rw [← hm_eq, encodek, Option.getD_some]
          have hstep_ok : ∀ i < cands.length,
              Code.eval O (Code.comp cCut cExtract)
                (Nat.pair (primEncode (c, E_S, cands)) i) =
                Part.some (if (E_S, cands[i]!) ∈ incidentPairSet G then 1 else 0) := by
            intro i hi
            have hget : (cands[i]?).getD 0 = cands[i] := by
              rw [List.getElem?_eq_getElem hi, Option.getD_some]
            have hmem_c : cands[i] ∈ filterInList U_list bfs := hcands_eq ▸ List.getElem_mem hi
            rw [filterInList, List.mem_filter, decide_eq_true_eq] at hmem_c
            have hu := (hU_mem cands[i]).mp hmem_c.1
            obtain ⟨s, hsS, hadj_s⟩ := hu.2
            obtain ⟨bi, hbi_eq, hbi_iff⟩ :=
              hcCut hc hconn hinf hloc hSne hSV hSconn
                hES_set (G.mem_of_adj hadj_s).2 hu.1 ⟨s, hsS, hadj_s⟩
            rw [Code.eval_comp, show Nat.pair (primEncode (c, E_S, cands)) i =
              primEncode ((c, E_S, cands), i) from rfl, hExtract, pbind_some, hget,
              show cands[i]! = cands[i] by simp [hi], hbi_eq]
            cases bi with
            | false => simp [mt hbi_iff.mpr (by decide)]
            | true => simp [hbi_iff.mp rfl]
          obtain ⟨bLoop, hbLoop_eq, hbLoop_iff⟩ :=
            hLoop O (primEncode (c, E_S, cands)) cands.length fun i hi ↦
              ⟨decide ((E_S, cands[i]!) ∈ incidentPairSet G), by
                rw [hstep_ok i hi]; by_cases h : (E_S, cands[i]!) ∈ incidentPairSet G <;> simp⟩
          have hRunLoop_eval : Code.eval O cRunLoop (Nat.pair (primEncode A) k) =
              Part.some (if bLoop then 1 else 0) := by
            have hpack : Code.eval O (Code.comp cPackLoop (Code.pair Code.left cStageBall))
                (Nat.pair (primEncode A) k) =
                Part.some (Nat.pair (primEncode (c, E_S, cands)) cands.length) := by
              rw [Code.eval_comp, Code.eval_pair, Code.eval_left, Nat.unpair_pair, hpair,
                hStageBall O (A, k), ppair_some, pbind_some,
                show Nat.pair (primEncode A) (tryStageBall A k) =
                  primEncode (A, tryStageBall A k) from rfl, hPackLoop, htb]
              simp [A, cands]
            rw [Code.eval_comp, hpack, pbind_some, hbLoop_eq]
          have hbLoop_mem : bLoop = true ↔ ∃ u ∈ cands, (E_S, u) ∈ incidentPairSet G := by
            rw [hbLoop_iff]
            refine ⟨fun ⟨i, hi, hi1⟩ ↦ ?_, fun ⟨u, hu_cands, hu_pair⟩ ↦ ?_⟩
            · rw [hstep_ok i hi, Part.some_inj] at hi1
              have hm : (E_S, cands[i]!) ∈ incidentPairSet G := by
                by_contra hno; simp only [hno, ↓reduceIte] at hi1; exact absurd hi1 (by decide)
              exact ⟨cands[i], List.getElem_mem hi, by simpa [hi] using hm⟩
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu_cands
              exact ⟨i, hi, by rw [hstep_ok i hi]; simp [hi, hu_pair]⟩
          rcases Bool.dichotomy bLoop with rfl | rfl
          · have h0 : Code.eval O cLoopOut (Nat.pair (primEncode A) k) = Part.some 0 := by
              rw [hLoopOut0 O _ (by simpa using hRunLoop_eval), Code.eval_zero]
            refine ⟨0, h0, by simp [htb1], ?_, .inl rfl⟩
            simp only [OfNat.zero_ne_ofNat, false_iff, not_exists, not_and]
            intro cands' htb' u hu hpair'
            have hm_eq' : m = primEncode cands' := by omega
            have hcands_eq' : cands = cands' := by
              dsimp only [cands]; rw [hm_eq', encodek, Option.getD_some]
            exact absurd (hbLoop_mem.mpr ⟨u, hcands_eq' ▸ hu, hpair'⟩) (by decide)
          · have h2 : Code.eval O cLoopOut (Nat.pair (primEncode A) k) = Part.some 2 := by
              rw [hLoopOut1 O _ (by simpa using hRunLoop_eval)]
              simp [cTwo, cOne, Code.eval_comp, Code.eval_succ, Code.eval_zero, pbind_some]
            refine ⟨2, h2, by simp [htb1], ?_, .inr (.inr rfl)⟩
            simp only [true_iff]
            obtain ⟨u, hu, hpair'⟩ := hbLoop_mem.mp rfl
            have htb_cands : tryStageBall A k = 2 + primEncode cands := by
              rw [htb, show primEncode cands = m from by rw [hcands_eq, hm_eq]]
            exact ⟨cands, htb_cands, u, hu, hpair'⟩
    have hex_zero : ∃ k : ℕ, Code.eval O cStep (Nat.pair (primEncode A) k) = Part.some 0 := by
      by_cases hmem : (E, v) ∈ incidentPairSet G
      · rw [mem_incidentPairSet_iff_exists_ball_cut hloc hEsub hv_inc hvS hSV hES_set hIncSub]
          at hmem
        obtain ⟨u, huG, huS, ⟨s, hsS, hadj⟩, hreach_vu, hu_pair⟩ := hmem
        have hreach_del : (delSG G (E : Set (Sym2 ℕ))).Reachable
            ⟨v, hv_del⟩ ⟨u, mem_delVerts.mpr huG⟩ := delSG_reachable_iff.mpr hreach_vu
        obtain ⟨p, _⟩ := (delSG G (E : Set (Sym2 ℕ))).exists_walk_of_edist_ne_top
          (SimpleGraph.edist_ne_top_iff_reachable.mpr hreach_del)
        obtain ⟨fuel, res, bfs, htb, hstab, hbfs_iff⟩ :=
          tryStageBall_ready hc hloc E hvG E_S U_list p.length
        have hres_false : res.1 = false := by
          by_contra h
          have hCv_inf : E(((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf
              v hv_del).1).Infinite := by
            have hE_sub_ES : (E : Set (Sym2 ℕ)) ⊆ (E_S : Set (Sym2 ℕ)) := fun e he ↦ by
              obtain ⟨a, _, hl⟩ := G.toGraph.exists_isLink_of_mem_edgeSet (hEsub he)
              rw [hES_set]; exact ⟨hEsub he, a, hIncSub (mem_incidentVerts_iff.mpr
                ⟨e, ⟨he, hEsub he⟩, hl.inc_left⟩), hl.inc_left⟩
            have hdel_le : G.toGraph.deleteEdges (E_S : Set (Sym2 ℕ)) ≤
                G.toGraph.deleteEdges (E : Set (Sym2 ℕ)) :=
              ⟨fun _ hx ↦ mem_delVerts.mpr (mem_delVerts.mp hx), fun e x y hl ↦ by
                rw [Graph.deleteEdges_isLink] at hl ⊢; exact ⟨hl.1, fun he ↦ hl.2 (hE_sub_ES he)⟩⟩
            obtain ⟨hu_del_ES, hDu_inf⟩ := (mem_incidentPairSet_iff.mp hu_pair).2.2
            let HES := G.toGraph.deleteEdges (E_S : Set (Sym2 ℕ))
            let Du := HES.connectedComponentOf u hu_del_ES
            let Cv := (G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf v hv_del
            have hDu_sub_Cv : V(Du.1) ⊆ V(Cv.1) := fun x hx ↦
              ((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).mem_vertexSet_connectedComponentOf_iff
                hv_del).mpr (hreach_vu.trans (Graph.Reachable.mono hdel_le
                  ((HES.mem_vertexSet_connectedComponentOf_iff hu_del_ES).mp hx)))
            exact hDu_inf.mono fun e he ↦ by
              obtain ⟨x, y, hl⟩ := Du.1.exists_isLink_of_mem_edgeSet he
              exact mem_edgeSet_connectedComponent_of_isLink
                (Graph.IsLink.mono (Du.2.le.trans hdel_le) hl) (hDu_sub_Cv hl.left_mem)
                (hDu_sub_Cv hl.right_mem)
          exact not_infinite_comp_of_walkEdgeSet_eq hloc hv_del
            (hstab.mp (Bool.eq_true_of_not_eq_false h)) hCv_inf
        have hu_bfs : u ∈ bfs := by
          have hFeq : (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) = (E : Set (Sym2 ℕ)) :=
            Set.inter_eq_left.mpr hEsub
          have hu_del_F : u ∈ DelV G ((E : Set (Sym2 ℕ)) ∩ E(G.toGraph)) := mem_delVerts.mpr huG
          refine (hbfs_iff u).mpr ⟨hu_del_F, ?_⟩
          have hdu : (delSG G (E : Set (Sym2 ℕ))).edist ⟨v, hv_del⟩ ⟨u, mem_delVerts.mpr huG⟩ ≤
              p.length := (delSG G (E : Set (Sym2 ℕ))).edist_le p
          exact (delSG_edist_congr hFeq _ _ hv_del (mem_delVerts.mpr huG)).trans_le hdu
        simp only [hres_false, Bool.false_eq_true, ↓reduceIte] at htb
        obtain ⟨y, hy_eq, _, hy2, _⟩ := hStageNZ_eval (Nat.pair p.length fuel)
        have hy_val : y = 2 := hy2.mpr ⟨filterInList U_list bfs, htb, u,
          List.mem_filter.mpr ⟨(hU_mem u).mpr ⟨huS, s, hsS, hadj⟩, decide_eq_true hu_bfs⟩,
          hu_pair⟩
        exact ⟨Nat.pair p.length fuel,
          by rw [Code.eval_comp, hy_eq, pbind_some, hEq0', hy_val]; rfl⟩
      · have hCv_fin : ¬ E(((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf
            v hv_del).1).Infinite := fun hinf ↦
          hmem (mem_incidentPairSet_iff.mpr ⟨hEsub, hv_inc, hv_del, hinf⟩)
        obtain ⟨r, hr_eq⟩ := exists_walkEdgeSet_stable_of_not_infinite hv_del hCv_fin
        obtain ⟨fuel, res, _, htb, hstab, _⟩ := tryStageBall_ready hc hloc E hvG E_S U_list r
        simp only [hstab.mpr hr_eq, ↓reduceIte] at htb
        obtain ⟨y, hy_eq, hy1, _, _⟩ := hStageNZ_eval (Nat.pair r fuel)
        have hy_val : y = 1 := hy1.mpr htb
        exact ⟨Nat.pair r fuel, by rw [Code.eval_comp, hy_eq, pbind_some, hEq0', hy_val]; rfl⟩
    have hstep_tot : ∀ k : ℕ, ∃ b : Bool,
        Code.eval O cStep (Nat.pair (primEncode A) k) = Part.some (if b then 0 else 1) := fun k ↦ by
      obtain ⟨y, hy_eq, _, _, hy012⟩ := hStageNZ_eval k
      rcases hy012 with rfl | rfl | rfl
      · exact ⟨false, by rw [Code.eval_comp, hy_eq, pbind_some, hEq0']; simp⟩
      · exact ⟨true, by rw [Code.eval_comp, hy_eq, pbind_some, hEq0']; simp⟩
      · exact ⟨true, by rw [Code.eval_comp, hy_eq, pbind_some, hEq0']; simp⟩
    have hfind_dom : (Code.eval O cFind (primEncode A)).Dom := by
      dsimp only [cFind]
      rw [Code.eval_comp, Code.eval_pair, hId', Code.eval_zero, ppair_some, pbind_some,
        Code.eval_rfind']
      let p : ℕ →. Bool := fun n ↦
        (fun m ↦ decide (m = 0)) <$> Code.eval O cStep (Nat.pair (primEncode A) (n + 0))
      have hd : (Nat.rfind p).Dom := by
        refine (@Nat.rfind_dom p).mpr ?_
        obtain ⟨k, hk⟩ := hex_zero
        exact ⟨k, by dsimp only [p]; rw [Nat.add_zero, hk]; simp, fun {m} _ ↦ by
          dsimp only [p]; rw [Nat.add_zero]; obtain ⟨b, hb⟩ := hstep_tot m; rw [hb]; simp⟩
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hd
      exact Part.dom_iff_mem.mpr ⟨y + 0, Part.mem_map _ hy⟩
    obtain ⟨k₀, hk₀⟩ := Part.dom_iff_mem.mp hfind_dom
    have hk₀_eq := Part.eq_some_iff.mpr hk₀
    have hk₀_zero : Code.eval O cStep (Nat.pair (primEncode A) k₀) = Part.some 0 := by
      simp only [cFind, Code.eval_comp, Code.eval_pair, hId', Code.eval_zero, ppair_some,
        pbind_some, Code.eval_rfind', Nat.add_zero, Part.mem_map_iff] at hk₀
      obtain ⟨k', hk', rfl⟩ := hk₀
      have hspec := Nat.rfind_spec hk'
      obtain ⟨b, hb⟩ := hstep_tot k'
      rw [hb] at hspec ⊢
      cases b <;> simp at hspec ⊢
    obtain ⟨y₀, hy₀_eq, hy₀_1, hy₀_2, hy₀_cases⟩ := hStageNZ_eval k₀
    have hy₀_ne0 : y₀ ≠ 0 := fun h0 ↦ by
      rw [Code.eval_comp, hy₀_eq, pbind_some, hEq0', h0] at hk₀_zero
      exact absurd (Part.some_inj.mp hk₀_zero) (by decide)
    have hMain_eval : Code.eval O cMain (primEncode (c, E, v)) =
        Part.some (if y₀ = 2 then 1 else 0) := by
      rw [hMain1 O _ hValidEval]
      dsimp only [cValidBranch]
      rw [Code.eval_comp, Code.eval_pair, hId', hPrepEval, ppair_some, pbind_some,
        Code.eval_comp, Code.eval_comp, Code.eval_pair, hId',
        show Nat.pair (primEncode (c, E, v)) (primEncode (E_S, U_list)) =
          primEncode A from rfl,
        hk₀_eq, ppair_some, pbind_some, hy₀_eq, pbind_some, hEq2']
    rcases hy₀_cases with rfl | rfl | rfl
    · exact absurd rfl hy₀_ne0
    · obtain ⟨eL, res, bfs, hsf, hss, _, hres1⟩ :=
        (tryStageBall_eq_one_iff A k₀).mp (hy₀_1.mp rfl)
      have hstab := (tryBallStable_eq_some hc hvG
        (tryFilterEdges_eq_some hc hsf) hss).1.mp hres1
      dsimp only [A] at hstab
      simp only [walkEdgeSet_eq_inter_edgeSet] at hstab
      have hnot : (E, v) ∉ incidentPairSet G := fun hm ↦
        not_infinite_comp_of_walkEdgeSet_eq hloc hv_del hstab
          (mem_incidentPairSet_iff.mp hm).2.2.2
      exact ⟨false, by simpa using hMain_eval, by simp [hnot]⟩
    · obtain ⟨cands, htb, u, hu_cands, hu_pair⟩ := hy₀_2.mp rfl
      obtain ⟨eL, res, bfs, hsf, hss, hbfs, _, hm_eq⟩ :=
        (tryStageBall_eq_add_iff A k₀ (primEncode cands)).mp htb
      have hc_eq : cands = filterInList U_list bfs := encode_injective hm_eq.symm
      have hu_br : u ∈ filterInList U_list bfs := hc_eq ▸ hu_cands
      rw [filterInList, List.mem_filter, decide_eq_true_eq] at hu_br
      have hu := (hU_mem u).mp hu_br.1
      obtain ⟨s, hsS, hadj_s⟩ := hu.2
      obtain ⟨hu_del_F, hdu⟩ := (tryBfsVerts_eq_some hc hvG
        (tryFilterEdges_eq_some hc hsf) hbfs u).mp hu_br.2
      have hFeq : (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) = (E : Set (Sym2 ℕ)) :=
        Set.inter_eq_left.mpr hEsub
      have hreach_vu : (G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).Reachable v u := by
        have hdelF : (delSG G ((E : Set (Sym2 ℕ)) ∩ E(G.toGraph))).Reachable
            ⟨v, mem_delVerts.mpr hvG⟩ ⟨u, hu_del_F⟩ :=
          SimpleGraph.edist_ne_top_iff_reachable.mp
            (lt_of_le_of_lt hdu (ENat.natCast_lt_top k₀.unpair.1)).ne
        have h := delSG_reachable_iff.mp hdelF
        rwa [hFeq] at h
      have hmem : (E, v) ∈ incidentPairSet G :=
        (mem_incidentPairSet_iff_exists_ball_cut hloc hEsub hv_inc hvS hSV hES_set
          hIncSub).mpr ⟨u, (G.mem_of_adj hadj_s).2, hu.1, ⟨s, hsS, hadj_s⟩,
            hreach_vu, hu_pair⟩
      exact ⟨true, by simpa using hMain_eval, by simp [hmem]⟩
  · simp only [hValidCond, decide_false] at hValidEval
    refine ⟨false, by rw [hMain0 O _ hValidEval, Code.eval_zero]; rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    intro hmem
    exact hValidCond ⟨(mem_incidentPairSet_iff.mp hmem).1, (mem_incidentPairSet_iff.mp hmem).2.1⟩

/-- Single oracle code implementing the unrestricted Lemma 4.3 decision procedure. -/
noncomputable def incidentPairCode : TauCeti.Oracle.Single.Code :=
  exists_incidentPairCode.choose

/-- Uniform oracle algorithm for unrestricted Lemma 4.3. -/
noncomputable def incidentPairAlgo (O : ℕ →. ℕ) (p : NatGraphCode × Sym2NatFinset × ℕ) :
    Part Bool :=
  (Code.eval O incidentPairCode (primEncode p)).map fun y ↦ decide (y = 1)

theorem recursiveIn_incidentPairAlgo (O : ℕ →. ℕ) :
    RecursiveIn {O} (incidentPairAlgo O) :=
  recursiveIn_eval_bool O incidentPairCode

/-- **Lemma 4.3 (`\label{sep-y-vecinos}`, unrestricted uniform correctness)**: `incidentPairAlgo`
decides `(E, v) ∈ incidentPairSet G` uniformly in `c` with oracle `(sepSetCode G).oracle` for any
connected infinite locally finite graph `G`. -/
theorem incidentPairAlgo_eq {G : SubNatSimpleGraph} {c : NatGraphCode}
    (hc : RealizesCode c G) (hconn : G.toGraph.Connected) (hinf : V(G.toGraph).Infinite)
    (hloc : ∀ w ∈ V(G.toGraph), (G.toGraph.incidenceSet w).Finite)
    (E : Sym2NatFinset) (v : ℕ) [Decidable ((E, v) ∈ incidentPairSet G)] :
    incidentPairAlgo (sepSetCode G).oracle (c, E, v) =
      Part.some (decide ((E, v) ∈ incidentPairSet G)) := by
  obtain ⟨b, hb_eq, hb_iff⟩ :=
    exists_incidentPairCode.choose_spec hc hconn hinf hloc E v
  rw [incidentPairAlgo, incidentPairCode, hb_eq, Part.map_some, Part.some_inj]
  cases b with
  | false => exact (decide_eq_false (mt hb_iff.mpr (by decide))).symm
  | true => exact (decide_eq_true (hb_iff.mp rfl)).symm

theorem turingReducible_incidentPair_sep {G : SubNatSimpleGraph} (hG : IsHighlyComputable G)
    (hconn : G.toGraph.Connected) (hinf : V(G.toGraph).Infinite) :
    (incidentPairCodeSet G).oracle ≤ᵀ (sepSetCode G).oracle := by
  classical
  have hloc := ((isHighlyComputable_def G).mp hG).2.1
  obtain ⟨c₀, hc₀⟩ := hG.exists_realizesCode
  have hdec : ComputableIn {(sepSetCode G).oracle}
      (fun p : Sym2NatFinset × ℕ ↦ decide (p ∈ incidentPairSet G)) :=
    (recursiveIn_bind ((Computable.const c₀).pair Computable.id).computableIn.recursiveIn
      (recursiveIn_incidentPairAlgo (sepSetCode G).oracle)).of_eq fun p ↦
      (Part.bind_some (c₀, p) (incidentPairAlgo (sepSetCode G).oracle)).trans
        (incidentPairAlgo_eq hc₀ hconn hinf hloc p.1 p.2)
  have hraw := @turingReducible_encodable_of_computableIn_bool (Sym2NatFinset × ℕ)
    (Primcodable.prod) (fun p ↦ p ∈ incidentPairSet G)
    (fun p ↦ decide (p ∈ incidentPairSet G)) (sepSetCode G) hdec
    (fun _ ↦ decide_eq_true_iff)
  rwa [← incidentPairCodeSet_def] at hraw

/-- **Lemma 4.3** (`\label{sep-y-vecinos}`, `main.tex` L642–644):
for every highly computable connected infinite graph `G`, `incidentPairSet G ≤ᵀ sep(G)` uniformly
in a code `c` for `G`. -/
theorem lemma_4_3 {G : SubNatSimpleGraph} (hG : IsHighlyComputable G)
    (hconn : G.toGraph.Connected) (hinf : V(G.toGraph).Infinite)
    [∀ p : Sym2NatFinset × ℕ, Decidable (p ∈ incidentPairSet G)] :
    (∀ O : ℕ →. ℕ, RecursiveIn {O} (incidentPairAlgo O)) ∧
    (∀ c : NatGraphCode, RealizesCode c G → ∀ E : Sym2NatFinset, ∀ v : ℕ,
      incidentPairAlgo (sepSetCode G).oracle (c, E, v) =
        Part.some (decide ((E, v) ∈ incidentPairSet G))) ∧
    (incidentPairCodeSet G).oracle ≤ᵀ (sepSetCode G).oracle :=
  ⟨recursiveIn_incidentPairAlgo, fun _ hc E v ↦
    incidentPairAlgo_eq hc hconn hinf ((isHighlyComputable_def G).mp hG).2.1 E v,
    turingReducible_incidentPair_sep hG hconn hinf⟩

end UniformAlgorithm

end Papers.arxiv_2409_03113
