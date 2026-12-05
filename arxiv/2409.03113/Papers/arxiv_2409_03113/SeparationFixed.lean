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

public import PaperLib.Computability.TuringDegree.ErshovCompleteness
public import Papers.arxiv_2409_03113.SeparationFixedEval

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Computability.Halting.Completeness
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.Hierarchy.Basic
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.RE

/-!
# The Separation Problem for Fixed Graphs (Propositions 3.1–3.4)

Formalizes Proposition 3.1, Remark 3.2, Proposition 3.3, and
Proposition 3.4 of
*Paths, Ends and The Separation Problem for Infinite Graphs* (`arXiv:2409.03113`,
`main.tex`, L242–L315) on `SubNatSimpleGraph` and `Graph` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence & errata

`main.tex`: Section 3.1 (Prop. 3.1, Rmk. 3.2, Prop. 3.3, Prop. 3.4,
L242–L315). Errata: None (`compApprox` shifts exploration by `n + 1`; Prop. 3.4 reduces via
`{s((e, 0), (e, 1))}`).
-/

public section

open Encodable Denumerable Set PaperLib
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Proposition 3.1 and Remark 3.2: Upper Approximation Convergence & Exploration -/

section PropAndRemark

private abbrev ActiveV (G : SubNatSimpleGraph) (n : ℕ) (E : Set (Sym2 ℕ)) : Type :=
  {v : ℕ // v ∈ incidentVerts G E ∧ walkEdgeSet G E v n ≠ walkEdgeSet G E v (n + 1)}
private abbrev LocFin (G : SubNatSimpleGraph) : Prop :=
  ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite
private abbrev InfComp (G : SubNatSimpleGraph) (E : Set (Sym2 ℕ)) : Type :=
  {C : (G.toGraph.deleteEdges E).ConnectedComponent // E(C.1).Infinite}

private lemma finite_activeV {G : SubNatSimpleGraph} (n : ℕ) {E : Set (Sym2 ℕ)} (hE : E.Finite) :
    Finite (ActiveV G n E) :=
  @Finite.of_injective _ (incidentVerts G E) (finite_incidentVerts hE).to_subtype
    (fun v ↦ ⟨v.1, v.2.1⟩) fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : incidentVerts G E → ℕ) h)
private lemma inc_delV {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)} {v : ℕ}
    (hv : v ∈ incidentVerts G E) : v ∈ DelV G E := mem_delVerts.mpr (incidentVerts_subset_verts hv)
private lemma reachable_of_approxSetoid {G : SubNatSimpleGraph} {n : ℕ} {E : Set (Sym2 ℕ)}
    {u v : ActiveV G n E} (h : (approxSetoid G n E).r u v) :
    (G.toGraph.deleteEdges E).Reachable u.1 v.1 := by
  rw [approxSetoid_r] at h; induction h with
  | refl x => exact .refl (inc_delV x.2.1)
  | rel _ _ hab => exact walkEdgeSet_inter_nonempty_reachable hab
  | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
private lemma approxSetoid_rel_of_edist_le {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)} {k : ℕ}
    {u v : ActiveV G k E} (hne : u.1 ≠ v.1)
    (hed : (delSG G E).edist ⟨u.1, inc_delV u.2.1⟩ ⟨v.1, inc_delV v.2.1⟩ ≤ 2 * k + 1) :
    (approxSetoid G k E).r u v := by
  obtain ⟨p, hp⟩ := (delSG G E).exists_walk_of_edist_ne_top
    (lt_of_le_of_lt hed (ENat.natCast_lt_top _)).ne
  exact (approxSetoid_r G k E u v).mpr (.rel u v (walkEdgeSet_inter_nonempty_of_walk p
    (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦
      hne (congrArg (Subtype.val : DelV G E → ℕ) (SimpleGraph.Walk.eq_of_length_eq_zero h0))))
    (by exact_mod_cast hp.symm ▸ hed)))
private lemma card_le_of_injective_finite {α β : Type*} [Finite β] (f : α → β)
    (hf : Function.Injective f) : Nat.card α ≤ Nat.card β := by
  classical
  have _ := Finite.of_injective f hf; let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hf

/-- `compApprox G n E` is antitone (non-increasing) in `n`. -/
theorem compApprox_antitone (G : SubNatSimpleGraph) (E : Sym2NatFinset) :
    Antitone (fun n ↦ compApprox G n E) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  by_cases hE0 : (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) = ∅
  · by_cases hV : G.verts.Nonempty
    · let v₀ := sInf G.verts; by_cases hst : walkEdgeSet G E v₀ n = walkEdgeSet G E v₀ (n + 1)
      · rw [compApprox_eq_zero_of_stable n hE0 hV hst, compApprox_eq_zero_of_stable _ hE0 hV
          (walkEdgeSet_stable_imp (mem_delVerts.mpr (Nat.sInf_mem hV)) hst).2.2]
      · rw [compApprox_eq_one_of_unstable n hE0 hV hst]
        by_cases h' : walkEdgeSet G E v₀ (n + 1) = walkEdgeSet G E v₀ (n + 2)
        · rw [compApprox_eq_zero_of_stable _ hE0 hV h']; omega
        · rw [compApprox_eq_one_of_unstable _ hE0 hV h']
    · rw [compApprox_eq_zero_of_empty_verts n hE0 hV, compApprox_eq_zero_of_empty_verts _ hE0 hV]
  · rw [compApprox_eq_of_inter_nonempty n hE0, compApprox_eq_of_inter_nonempty (n + 1) hE0]
    have _ := finite_activeV (G := G) n E.finite_toSet
    have _ := finite_activeV (G := G) (n + 1) E.finite_toSet
    let S := approxSetoid G n E; let S' := approxSetoid G (n + 1) E
    let lift (v : ActiveV G (n + 1) E) : ActiveV G n E :=
      ⟨v.1, v.2.1, fun h ↦ v.2.2 (walkEdgeSet_stable_imp (inc_delV v.2.1) h).2.2⟩
    refine card_le_of_injective_finite (fun q ↦ ⟦lift q.out⟧) fun q₁ q₂ heq ↦ ?_
    have hrn := Quotient.exact heq; rw [← q₁.out_eq, ← q₂.out_eq]; apply Quotient.sound
    by_cases hall : ∀ w : ActiveV G n E, S.r (lift q₁.out) w →
        w.1 ∈ incidentVerts G E ∧ walkEdgeSet G E w.1 (n + 1) ≠ walkEdgeSet G E w.1 (n + 2)
    · suffices hrec : ∀ a b : ActiveV G n E, S.r a b → S.r (lift q₁.out) a → ∀ ha hb,
          S'.r ⟨a.1, ha⟩ ⟨b.1, hb⟩ from hrec _ _ hrn (S.refl _) q₁.out.2 q₂.out.2
      intro a b hab hqa ha hb; rw [approxSetoid_r] at hab; induction hab with
      | refl _ => exact S'.refl _
      | rel _ _ h => exact (approxSetoid_r _ _ _ _ _).mpr (.rel _ _ ⟨h.choose, walkEdgeSet_mono
          (Nat.le_succ _) h.choose_spec.1, walkEdgeSet_mono (Nat.le_succ _) h.choose_spec.2⟩)
      | symm _ _ h ih => exact S'.symm (ih (S.trans hqa (S.symm ((approxSetoid_r ..).mpr h))) hb ha)
      | trans _ y _ h _ i1 i2 =>
        have hqy := S.trans hqa ((approxSetoid_r ..).mpr h)
        exact S'.trans (i1 hqa ha (hall y hqy)) (i2 hqy (hall y hqy) hb)
    · push Not at hall; obtain ⟨w, hqw, hw_not⟩ := hall
      by_cases huv : q₁.out.1 = q₂.out.1; · exact Subtype.ext huv ▸ S'.refl _
      have hst := (walkEdgeSet_stable_imp (inc_delV w.2.1) (hw_not w.2.1)).2.1
      exact approxSetoid_rel_of_edist_le huv <| (delSG G E).edist_triangle.trans <|
        (add_le_add (SimpleGraph.edist_comm (G := delSG G E) ▸ hst _ (delSG_reachable_iff.mpr
          (reachable_of_approxSetoid hqw).symm)) (hst _ (delSG_reachable_iff.mpr
          (reachable_of_approxSetoid (S.trans (S.symm hqw) hrn))))).trans (by norm_cast; omega)

private lemma infinite_vertexSet_of_locFin_comp {G : SubNatSimpleGraph} (hloc : LocFin G)
    {F : Set (Sym2 ℕ)} (C : (G.toGraph.deleteEdges F).ConnectedComponent)
    (hinf : E(C.1).Infinite) : V(C.1).Infinite :=
  Graph.infinite_vertexSet_of_infinite_edgeSet_of_locallyFinite (fun x hx ↦
    (hloc x (G.vertexSet_toGraph ▸ mem_delVerts.mp (C.2.le.vertexSet_mono hx))).subset
      fun _ he ↦ ((Graph.deleteEdges_inc ..).mp (he.mono C.2.le)).1) hinf
private lemma exists_edist_eq_of_infinite_component {G : SubNatSimpleGraph} (hloc : LocFin G)
    (F : Set (Sym2 ℕ)) {u : ℕ} (hu : u ∈ DelV G F)
    (hinf : E(((G.toGraph.deleteEdges F).connectedComponentOf u hu).1).Infinite) (k : ℕ) :
    ∃ w : DelV G F, (delSG G F).edist ⟨u, hu⟩ w = k := by
  let _ : (delSG G F).LocallyFinite := fun x ↦ (delSG_finite_neighborSet hloc F x).fintype
  let C := (G.toGraph.deleteEdges F).connectedComponentOf u hu
  obtain ⟨w, hwd⟩ := ((infinite_vertexSet_of_locFin_comp hloc C hinf).sdiff
    (((delSG G F).finite_metricBall ⟨u, hu⟩ k).image Subtype.val)).nonempty
  exact exists_edist_eq_of_le (le_of_not_gt fun hlt ↦ hwd.2 ⟨⟨w, C.2.le.vertexSet_mono hwd.1⟩,
    (delSG G F).mem_metricBall_iff.mpr hlt.le, rfl⟩) (SimpleGraph.edist_ne_top_iff_reachable.mpr
      (delSG_reachable_iff.mpr ((Graph.mem_vertexSet_connectedComponentOf_iff hu).mp hwd.1)))
private lemma walkEdgeSet_ne_of_infinite_component {G : SubNatSimpleGraph} (hloc : LocFin G)
    (F : Set (Sym2 ℕ)) {u : ℕ} (hu : u ∈ DelV G F)
    (hinf : E(((G.toGraph.deleteEdges F).connectedComponentOf u hu).1).Infinite) (n : ℕ) :
    walkEdgeSet G F u n ≠ walkEdgeSet G F u (n + 1) :=
  let ⟨_, hdw⟩ := exists_edist_eq_of_infinite_component hloc F hu hinf (n + 1)
  fun heq ↦ let ⟨_, e1, e0⟩ := exists_mem_walkEdgeSet_sdiff_of_edist hu hdw; e0 (heq ▸ e1)
private lemma exists_active_in_infComp {G : SubNatSimpleGraph} (hconn : G.toGraph.Connected)
    (hloc : LocFin G) {E : Set (Sym2 ℕ)} (hEne : (E ∩ E(G.toGraph)).Nonempty) (n : ℕ)
    (C : InfComp G E) : ∃ u : ActiveV G n E, u.1 ∈ V(C.1.1) := by
  obtain ⟨u₀, hu₀C⟩ := C.1.2.nonempty; obtain ⟨e₀, he₀E, he₀G⟩ := hEne
  obtain ⟨vE, _, hvE⟩ := G.toGraph.exists_isLink_of_mem_edgeSet he₀G
  have hvE_inc := mem_incidentVerts_iff.mpr ⟨e₀, ⟨he₀E, he₀G⟩, hvE.inc_left⟩
  have aux {a b : ℕ} (p : G.toGraph.Walk a b) : a ∈ V(C.1.1) → b ∈ incidentVerts G E →
      ∃ u ∈ V(C.1.1), u ∈ incidentVerts G E := by
    induction p with
    | nil => exact fun ha hb ↦ ⟨_, ha, hb⟩
    | @cons a _ _ e hax _ ih =>
      intro ha hb; by_cases heE : e ∈ E
      · exact ⟨a, ha, mem_incidentVerts_iff.mpr ⟨e, ⟨heE, hax.edge_mem⟩, hax.inc_left⟩⟩
      · exact ih (C.1.2.isClosedSubgraph.mem_vertexSet_of_reachable ha
          ((Graph.deleteEdges_isLink ..).mpr ⟨hax, heE⟩).reachable) hb
  obtain ⟨u, huC, huinc⟩ := (hconn.reachable (Graph.deleteEdges_le.vertexSet_mono
    (C.1.2.le.vertexSet_mono hu₀C)) (G.vertexSet_toGraph ▸ incidentVerts_subset_verts hvE_inc)).elim
    fun p ↦ aux p hu₀C hvE_inc
  exact ⟨⟨u, huinc, walkEdgeSet_ne_of_infinite_component hloc E (C.1.2.le.vertexSet_mono huC)
    (C.1.eq_connectedComponentOf huC ▸ C.2) n⟩, huC⟩
private lemma inf_comp_disjoint_edgeSet {G : SubNatSimpleGraph} (hconn : G.toGraph.Connected)
    {E : Set (Sym2 ℕ)} (hE0 : E ∩ E(G.toGraph) = ∅) :
    (E(G.toGraph).Finite → G.comp E = 0) ∧ (E(G.toGraph).Infinite → G.comp E = 1) := by
  rw [SubNatSimpleGraph.comp_def, Graph.compCountNat_def, ← Graph.infCompCount_inter_edgeSet, hE0]
  refine ⟨fun hfin ↦ ?_, fun hinf ↦ ?_⟩
  · have _ : IsEmpty {C : G.toGraph.ConnectedComponent // E(C.1).Infinite} :=
      ⟨fun ⟨C, hC⟩ ↦ hC (hfin.subset C.2.le.edgeSet_mono)⟩; simp [Graph.infCompCount_empty]
  · rw [← Graph.compCountNat_def]
    have _ : Subsingleton {C : G.toGraph.ConnectedComponent // E(C.1).Infinite} :=
      ⟨fun ⟨C₁, _⟩ ⟨C₂, _⟩ ↦ Subtype.ext <| let ⟨_, hx₁⟩ := C₁.2.nonempty
        let ⟨_, hy₂⟩ := C₂.2.nonempty; Graph.ConnectedComponent.eq_of_mem_of_mem hx₁
          (C₂.2.isClosedSubgraph.mem_vertexSet_of_reachable hy₂
            (hconn.reachable (C₂.2.le.vertexSet_mono hy₂) (C₁.2.le.vertexSet_mono hx₁)))⟩
    have hle : (G.toGraph.compCountNat ∅ : ℕ∞) ≤ 1 := by
      rw [hconn.cast_compCountNat_eq Set.finite_empty, Graph.infCompCount_empty]
      exact ENat.card_le_one
    exact le_antisymm (by exact_mod_cast hle) (hconn.one_le_compCountNat hinf Set.finite_empty)
private lemma compApprox_eq_one_of_disjoint_infinite {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected) (hloc : LocFin G) {E : Sym2NatFinset}
    (hE0 : (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) = ∅) (hEinf : E(G.toGraph).Infinite) (n : ℕ) :
    compApprox G n E = 1 := by
  have hV := G.vertexSet_toGraph ▸ hconn.nonempty
  have hv0 : sInf G.verts ∈ DelV G E := mem_delVerts.mpr (Nat.sInf_mem hV)
  let C := (G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf (sInf G.verts) hv0
  have heqH : C.1 = G.toGraph := Graph.Connected.ext_of_isClosedSubgraph
    (Graph.IsClosedSubgraph.mk' (C.2.le.trans Graph.deleteEdges_le) fun e _ hinc hxC ↦
      C.2.isClosedSubgraph.closed (Graph.deleteEdges_inc.mpr ⟨hinc, fun h ↦
        (Set.ext_iff.mp hE0 e).mp ⟨h, hinc.edge_mem⟩⟩) hxC) C.2.nonempty hconn
  exact compApprox_eq_one_of_unstable n hE0 hV
    (walkEdgeSet_ne_of_infinite_component hloc E hv0 (heqH.symm ▸ hEinf) n)
private noncomputable def infCompToQuot {G : SubNatSimpleGraph} (hconn : G.toGraph.Connected)
    (hloc : LocFin G) {E : Set (Sym2 ℕ)} (hEne : (E ∩ E(G.toGraph)).Nonempty) (n : ℕ)
    (C : InfComp G E) : Quotient (approxSetoid G n E) :=
  ⟦(exists_active_in_infComp hconn hloc hEne n C).choose⟧
private lemma injective_infCompToQuot {G : SubNatSimpleGraph} (hconn : G.toGraph.Connected)
    (hloc : LocFin G) {E : Set (Sym2 ℕ)} (hEne : (E ∩ E(G.toGraph)).Nonempty) (n : ℕ) :
    Function.Injective (infCompToQuot hconn hloc hEne n) := fun C₁ C₂ heq ↦
  Subtype.ext <| Graph.ConnectedComponent.eq_of_mem_of_mem
    (exists_active_in_infComp hconn hloc hEne n C₁).choose_spec
    (C₂.1.2.isClosedSubgraph.mem_vertexSet_of_reachable (exists_active_in_infComp hconn hloc hEne n
      C₂).choose_spec (reachable_of_approxSetoid (Quotient.exact heq)).symm)
private lemma comp_eq_natCard_infComp (G : SubNatSimpleGraph) (E : Set (Sym2 ℕ))
    [Finite (InfComp G E)] : G.comp E = Nat.card (InfComp G E) := by
  let _ := Fintype.ofFinite (InfComp G E)
  rw [SubNatSimpleGraph.comp_def, Graph.compCountNat_def, Graph.infCompCount_def,
    ENat.card_eq_coe_fintype_card, ENat.toNat_natCast, Nat.card_eq_fintype_card]
private lemma exists_infComp_approx {G : SubNatSimpleGraph} (hconn : G.toGraph.Connected)
    (hloc : LocFin G) {n : ℕ} {E : Sym2NatFinset} (heq : compApprox G n E = G.comp E)
    {hEne : ((E : Set (Sym2 ℕ)) ∩ E(G.toGraph)).Nonempty} (a : ActiveV G n (E : Set (Sym2 ℕ))) :
    ∃ C : InfComp G (E : Set (Sym2 ℕ)),
      a.1 ∈ V(C.1.1) ∧ infCompToQuot hconn hloc hEne n C = ⟦a⟧ := by
  have _ := finite_activeV (G := G) n E.finite_toSet
  have _ := hconn.finite_connectedComponent_deleteEdges E.finite_toSet
  obtain ⟨C, hC⟩ := ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨injective_infCompToQuot hconn hloc hEne n, by rw [← comp_eq_natCard_infComp G E, ← heq,
      compApprox_eq_of_inter_nonempty n (Set.nonempty_iff_ne_empty.mp hEne)]⟩).2 ⟦a⟧
  exact ⟨C, C.1.2.isClosedSubgraph.mem_vertexSet_of_reachable (exists_active_in_infComp hconn hloc
    hEne n C).choose_spec (reachable_of_approxSetoid (Quotient.exact hC)), hC⟩

/-- Lower bound: `G.comp E ≤ compApprox G n E` for every `n`. -/
theorem comp_le_compApprox {G : SubNatSimpleGraph} (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) (n : ℕ) (E : Sym2NatFinset) :
    G.comp E ≤ compApprox G n E := by
  by_cases hE0 : (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) = ∅
  · obtain ⟨hfin0, hinf1⟩ := inf_comp_disjoint_edgeSet hconn hE0
    by_cases hEfin : E(G.toGraph).Finite; · rw [hfin0 hEfin]; omega
    rw [hinf1 hEfin, compApprox_eq_one_of_disjoint_infinite hconn hloc hE0 hEfin n]
  · have _ := finite_activeV (G := G) n E.finite_toSet
    have _ := hconn.finite_connectedComponent_deleteEdges E.finite_toSet
    rw [comp_eq_natCard_infComp G E, compApprox_eq_of_inter_nonempty n hE0]
    exact card_le_of_injective_finite _
      (injective_infCompToQuot hconn hloc (Set.nonempty_iff_ne_empty.mpr hE0) n)

private lemma walkEdgeSet_stabilize_of_finite_comp {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)}
    {u : ℕ} (hu : u ∈ DelV G E) (hfin : {w : ℕ | (G.toGraph.deleteEdges E).Reachable u w}.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, walkEdgeSet G E u n = walkEdgeSet G E u (n + 1) := by
  have hS : {w : DelV G E | (delSG G E).Reachable ⟨u, hu⟩ w}.Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun _ hw ↦ delSG_reachable_iff.mp hw
  let M := hS.toFinset.sup fun w ↦ ((delSG G E).edist ⟨u, hu⟩ w).toNat
  refine ⟨M + 1, fun n hn ↦ Subset.antisymm (walkEdgeSet_mono (Nat.le_succ n)) fun e he ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [walkEdgeSet_succ] at he ⊢; obtain ⟨_, w, hw, hinc⟩ := he
  have hne := SimpleGraph.edist_ne_top_iff_reachable.mp
    (lt_of_le_of_lt hw (ENat.natCast_lt_top _)).ne
  exact ⟨hu, w, by
    rw [← ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr hne)]
    exact_mod_cast (Finset.le_sup (hS.mem_toFinset.mpr hne)).trans (by omega : M ≤ m), hinc⟩

/-- Stabilization: `compApprox G n E = G.comp E` for all sufficiently large `n`. -/
theorem exists_compApprox_eq_comp {G : SubNatSimpleGraph} (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) (E : Sym2NatFinset) :
    ∃ N : ℕ, ∀ n ≥ N, compApprox G n E = G.comp E := by
  by_cases hE0 : (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) = ∅
  · obtain ⟨hfin0, hinf1⟩ := inf_comp_disjoint_edgeSet hconn hE0
    by_cases hEfin : E(G.toGraph).Finite
    · have hV := G.vertexSet_toGraph ▸ hconn.nonempty
      obtain ⟨N, hN⟩ := walkEdgeSet_stabilize_of_finite_comp (mem_delVerts.mpr (Nat.sInf_mem hV))
        ((show V(G.toGraph).Finite from by_contra fun hVi ↦
          hconn.infinite_edgeSet_of_infinite_vertexSet hVi hEfin).subset
          fun _ hw ↦ Graph.deleteEdges_le.vertexSet_mono hw.right_mem)
      exact ⟨N, fun n hn ↦ by rw [hfin0 hEfin, compApprox_eq_zero_of_stable n hE0 hV (hN n hn)]⟩
    · exact ⟨0, fun n _ ↦ by
        rw [hinf1 hEfin, compApprox_eq_one_of_disjoint_infinite hconn hloc hE0 hEfin n]⟩
  · let F : Set (Sym2 ℕ) := E
    have hfin_b (u : incidentVerts G F) : ∃ Nu : ℕ,
        E(((G.toGraph.deleteEdges F).connectedComponentOf u.1 (inc_delV u.2)).1).Infinite ∨
        ∀ n ≥ Nu, walkEdgeSet G F u.1 n = walkEdgeSet G F u.1 (n + 1) := by
      let C := (G.toGraph.deleteEdges F).connectedComponentOf u.1 (inc_delV u.2)
      by_cases hinf : E(C.1).Infinite; · exact ⟨0, .inl hinf⟩
      exact let ⟨Nu, hNu⟩ := walkEdgeSet_stabilize_of_finite_comp (inc_delV u.2) (by_contra
        fun hV ↦ hinf (C.2.connected.infinite_edgeSet_of_infinite_vertexSet fun hfin ↦ hV
          (hfin.subset fun _ hw ↦ (Graph.mem_vertexSet_connectedComponentOf_iff _).mpr hw)))
        ⟨Nu, .inr hNu⟩
    choose Nu hNu using hfin_b
    let d (p : incidentVerts G F × incidentVerts G F) : ℕ :=
      ((delSG G F).edist ⟨p.1.1, inc_delV p.1.2⟩ ⟨p.2.1, inc_delV p.2.2⟩).toNat
    let _ := (finite_incidentVerts (G := G) E.finite_toSet).fintype
    refine ⟨max (Finset.univ.sup Nu) (Finset.univ.sup d), fun n hn ↦
      le_antisymm ?_ (comp_le_compApprox hconn hloc n E)⟩
    have _ := hconn.finite_connectedComponent_deleteEdges E.finite_toSet
    rw [comp_eq_natCard_infComp G F, compApprox_eq_of_inter_nonempty n hE0]
    refine card_le_of_injective_finite (fun q : Quotient (approxSetoid G n F) ↦
        (⟨(G.toGraph.deleteEdges F).connectedComponentOf q.out.1 (inc_delV q.out.2.1),
          (hNu ⟨q.out.1, q.out.2.1⟩).elim id fun hst ↦ absurd (hst n ((Finset.le_sup
            (Finset.mem_univ _)).trans (le_trans (le_max_left _ _) hn))) q.out.2.2⟩ :
          InfComp G F)) fun q₁ q₂ heq ↦ ?_
    rw [← q₁.out_eq, ← q₂.out_eq]; apply Quotient.sound
    by_cases huv : q₁.out.1 = q₂.out.1; · exact Subtype.ext huv ▸ (approxSetoid G n _).refl _
    have hne := SimpleGraph.edist_ne_top_iff_reachable.mpr <| (delSG_reachable_iff (G := G)
      (E := F) (u := ⟨q₁.out.1, inc_delV q₁.out.2.1⟩) (v := ⟨q₂.out.1, inc_delV q₂.out.2.1⟩)).mpr
      ((Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp (congrArg Subtype.val heq))
    have hle : d (⟨q₁.out.1, q₁.out.2.1⟩, ⟨q₂.out.1, q₂.out.2.1⟩) ≤ n :=
      (Finset.le_sup (Finset.mem_univ _)).trans (le_trans (le_max_right _ _) hn)
    exact approxSetoid_rel_of_edist_le huv (by
      rw [← ENat.natCast_toNat hne]; exact_mod_cast hle.trans (by omega : n ≤ 2 * n + 1))

/-- Once `compApprox G n E` attains `G.comp E`, it remains equal to `G.comp E` for `m ≥ n`. -/
theorem compApprox_stabilizes_minimum {G : SubNatSimpleGraph} (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) {E : Sym2NatFinset} {n : ℕ}
    (heq : compApprox G n E = G.comp E) : ∀ m ≥ n, compApprox G m E = G.comp E :=
  fun _ hm ↦ le_antisymm (heq ▸ compApprox_antitone G E hm) (comp_le_compApprox hconn hloc _ E)

private lemma active_mem_infinite_component_of_compApprox_eq {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected) (hloc : LocFin G) {n : ℕ} {E : Sym2NatFinset}
    (heq : compApprox G n E = G.comp E) {u : ActiveV G n (E : Set (Sym2 ℕ))} :
    E(((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf
      u.1 (inc_delV u.2.1)).1).Infinite := by
  obtain ⟨e, he, _⟩ := mem_incidentVerts_iff.mp u.2.1
  obtain ⟨C, huC, _⟩ := exists_infComp_approx hconn hloc heq
    (hEne := (⟨e, he⟩ : ((E : Set (Sym2 ℕ)) ∩ E(G.toGraph)).Nonempty)) u
  exact C.1.eq_connectedComponentOf huC ▸ C.2

/-- When `compApprox G n E = G.comp E`, an incident vertex `u` lies in an infinite component of
`G \ E` iff some vertex in `delSG G E` has distance `n + 1` from `u`. -/
theorem infinite_component_iff_exists_edist_eq_of_compApprox_eq {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected) (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {n : ℕ} {E : Sym2NatFinset} (heq : compApprox G n E = G.comp E)
    {u : ℕ} (hu_inc : u ∈ incidentVerts G E) (hu : u ∈ DelV G E) :
    E(((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf u hu).1).Infinite ↔
      ∃ w : DelV G E, (delSG G E).edist ⟨u, hu⟩ w = (n + 1 : ℕ) :=
  ⟨fun hinf ↦ exists_edist_eq_of_infinite_component hloc E hu hinf (n + 1), fun ⟨_, hdw⟩ ↦
    active_mem_infinite_component_of_compApprox_eq hconn hloc heq (u := ⟨u, hu_inc, fun h ↦
      let ⟨_, e1, e0⟩ := exists_mem_walkEdgeSet_sdiff_of_edist hu hdw; e0 (h ▸ e1)⟩)⟩

/-- When `compApprox G n E = G.comp E`, an incident vertex lies in an infinite component iff its
`walkEdgeSet` changes between steps `n` and `n + 1`. -/
theorem walkEdgeSet_ne_iff_infinite_component_of_compApprox_eq {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected) (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {n : ℕ} {E : Sym2NatFinset} (heq : compApprox G n E = G.comp E)
    {u : ℕ} (hu_inc : u ∈ incidentVerts G E) (hu : u ∈ DelV G E) :
    walkEdgeSet G E u n ≠ walkEdgeSet G E u (n + 1) ↔
      E(((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf u hu).1).Infinite :=
  ⟨fun hne ↦ active_mem_infinite_component_of_compApprox_eq hconn hloc heq (u := ⟨u, hu_inc, hne⟩),
    fun hinf ↦ walkEdgeSet_ne_of_infinite_component hloc E hu hinf n⟩

/-- When `compApprox G n E = G.comp E`, two active incident vertices lie in the same connected
component of `G \ E` iff they are equivalent under `approxSetoid G n E`. -/
theorem eqvGen_approxSetoid_iff_reachable_of_compApprox_eq {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected) (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {n : ℕ} {E : Sym2NatFinset} (heq : compApprox G n E = G.comp E)
    {a b : {v : ℕ // v ∈ incidentVerts G E ∧ walkEdgeSet G E v n ≠ walkEdgeSet G E v (n + 1)}} :
    (approxSetoid G n (E : Set (Sym2 ℕ))).r a b ↔
      (G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).Reachable a.1 b.1 := by
  refine ⟨reachable_of_approxSetoid, fun hreach ↦ ?_⟩
  obtain ⟨e, he, _⟩ := mem_incidentVerts_iff.mp a.2.1
  have hEne : ((E : Set (Sym2 ℕ)) ∩ E(G.toGraph)).Nonempty := ⟨e, he⟩
  obtain ⟨C₁, h1, hC₁⟩ := exists_infComp_approx hconn hloc heq (hEne := hEne) a
  obtain ⟨C₂, h2, hC₂⟩ := exists_infComp_approx hconn hloc heq (hEne := hEne) b
  exact Quotient.exact (hC₁.symm.trans ((Subtype.ext <| Graph.ConnectedComponent.eq_of_mem_of_mem h1
    (C₂.1.2.isClosedSubgraph.mem_vertexSet_of_reachable h2 hreach.symm)) ▸ hC₂))

/-- When `compApprox G n E = G.comp E`, two vertices incident to `E` lie in the same connected
component of `G \ E` iff there is a walk in `delSG G E` between them staying within distance
`≤ n` of `incidentVerts G E`. -/
theorem reachable_iff_walk_near_of_compApprox_eq {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected) (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {n : ℕ} {E : Sym2NatFinset} (heq : compApprox G n E = G.comp E)
    {u v : ℕ} (hu_inc : u ∈ incidentVerts G E) (hv_inc : v ∈ incidentVerts G E) :
    (G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).Reachable u v ↔
      ∃ p : (delSG G E).Walk ⟨u, mem_delVerts.mpr (incidentVerts_subset_verts hu_inc)⟩
          ⟨v, mem_delVerts.mpr (incidentVerts_subset_verts hv_inc)⟩,
        ∀ z ∈ p.support, ∃ w ∈ incidentVerts G E, ∃ (hw : w ∈ DelV G E),
          (delSG G E).edist ⟨w, hw⟩ z ≤ n := by
  let F : Set (Sym2 ℕ) := E; have hu := inc_delV hu_inc; have hv := inc_delV hv_inc
  let Near (z : DelV G F) := ∃ w ∈ incidentVerts G F, ∃ hw, (delSG G F).edist ⟨w, hw⟩ z ≤ n
  refine ⟨fun hreach ↦ ?_, fun ⟨p, _⟩ ↦ delSG_reachable_iff.mp p.reachable⟩
  by_cases hu_act : walkEdgeSet G F u n ≠ walkEdgeSet G F u (n + 1)
  · have hv_act := (walkEdgeSet_ne_iff_infinite_component_of_compApprox_eq hconn hloc heq hv_inc
      hv).mpr (((Graph.connectedComponentOf_eq_connectedComponentOf_iff hu hv).mpr hreach) ▸
        active_mem_infinite_component_of_compApprox_eq hconn hloc heq (u := ⟨u, hu_inc, hu_act⟩))
    have hwalk {a₀ : ℕ} (ha₀ : a₀ ∈ incidentVerts G F) {haV w₀}
        (hw : (delSG G F).edist ⟨a₀, haV⟩ w₀ ≤ n) :
        ∃ q : (delSG G F).Walk ⟨a₀, haV⟩ w₀, ∀ z ∈ q.support, Near z := by
      obtain ⟨q, hq⟩ := (delSG G F).exists_walk_of_edist_ne_top
        (lt_of_le_of_lt hw (ENat.natCast_lt_top n)).ne
      have hqle : q.length ≤ n := by exact_mod_cast hq.symm ▸ hw
      exact ⟨q, fun z hz ↦ ⟨_, ha₀, haV, ((delSG G F).edist_le (q.takeUntil z hz)).trans
        (by exact_mod_cast (q.length_takeUntil_le_length hz).trans hqle)⟩⟩
    suffices hgen : ∀ a b : ActiveV G n F, (approxSetoid G n F).r a b →
        ∃ q : (delSG G F).Walk ⟨a.1, inc_delV a.2.1⟩ ⟨b.1, inc_delV b.2.1⟩,
          ∀ z ∈ q.support, Near z from hgen ⟨u, hu_inc, hu_act⟩ ⟨v, hv_inc, hv_act⟩
      ((eqvGen_approxSetoid_iff_reachable_of_compApprox_eq hconn hloc heq).mpr hreach)
    intro a b hab; rw [approxSetoid_r] at hab; induction hab with
    | refl x => exact ⟨.nil, fun z hz ↦ (List.mem_singleton.mp hz) ▸
        ⟨x.1, x.2.1, inc_delV x.2.1, by simp⟩⟩
    | symm _ _ _ ih => exact let ⟨q, hq⟩ := ih; ⟨q.reverse, fun z hz ↦ hq z (by simpa using hz)⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      exact let ⟨q₁, hq₁⟩ := ih₁; let ⟨q₂, hq₂⟩ := ih₂; ⟨q₁.append q₂, fun z hz ↦
        (List.mem_append.mp (q₁.support_append q₂ ▸ hz)).elim (hq₁ z)
          fun h ↦ hq₂ z (List.mem_of_mem_tail h)⟩
    | rel a b hab =>
      obtain ⟨e, he1, he2⟩ := hab; rw [walkEdgeSet_succ] at he1 he2
      obtain ⟨_, w₁, hw₁, _, hl₁⟩ := he1; obtain ⟨_, w₂, hw₂, _, hl₂⟩ := he2
      obtain ⟨q₁, hb₁⟩ := hwalk a.2.1 hw₁; obtain ⟨q₂, hb₂⟩ := hwalk b.2.1 hw₂
      have ⟨r, hr⟩ : ∃ r : (delSG G F).Walk w₁ w₂, ∀ z ∈ r.support, z = w₁ ∨ z = w₂ := by
        by_cases h12 : w₁ = w₂; · subst h12; exact ⟨.nil, by simp⟩
        rw [Graph.deleteEdges_isLink, G.toGraph_isLink] at hl₁ hl₂
        obtain ⟨⟨_, _, hadj1, h1⟩, hne1⟩ := hl₁; obtain ⟨⟨_, _, _, h2⟩, _⟩ := hl₂
        have hadj : (delSG G F).Adj w₁ w₂ := delSG_adj.mpr <|
          (Sym2.eq_iff.mp (h1.symm.trans h2)).elim (fun h ↦ absurd (Subtype.ext h.1) h12)
            fun h ↦ ⟨h.2 ▸ hadj1, fun heF ↦ hne1 (h1 ▸ h.2 ▸ heF)⟩
        exact ⟨hadj.toWalk, fun z hz ↦ by simpa [SimpleGraph.Walk.support_cons] using hz⟩
      refine ⟨(q₁.append r).append q₂.reverse, fun z hz ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_append, List.mem_append] at hz
      rcases hz with (hz1 | hzr) | hz2
      exacts [hb₁ z hz1, (hr z (List.mem_of_mem_tail hzr)).elim
        (· ▸ hb₁ w₁ q₁.end_mem_support) (· ▸ hb₂ w₂ q₂.end_mem_support),
        hb₂ z (by simpa using List.mem_of_mem_tail hz2)]
  · obtain ⟨p⟩ := (delSG_reachable_iff (G := G) (E := F) (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)).mpr hreach
    exact ⟨p, fun z hz ↦ ⟨u, hu_inc, hu,
      (walkEdgeSet_stable_imp hu (not_not.mp hu_act)).2.1 z (p.takeUntil z hz).reachable⟩⟩

end PropAndRemark

/-! ### 2. Proposition 3.3: $\Pi_1^0$ Complexity of $\mathbf{Sep}(G)$ (Fixed and Uniform) -/

section SepPiOne

open TauCeti.ArithmeticalHierarchy (IsPi isPi_succ_iff isSigma_zero_iff)

/-- Uniform separation predicate on `(c, E)`: every edge in `E` is accepted by `c.eCode` and
every terminating `tryCompApprox` stage outputs at least `2`. -/
def sepUniformPred (p : NatGraphCode × Sym2NatFinset) : Prop := (∀ e ∈ p.2, ∀ s b,
    tryEdge (p.1, s) (sym2NatEquiv e).1 ((sym2NatEquiv e).1 + (sym2NatEquiv e).2) = some b →
      b = true) ∧ (∀ n s k, tryCompApprox (p.1, p.2, n) s = some k → 2 ≤ k)

theorem sepUniformPred_def (p : NatGraphCode × Sym2NatFinset) :
    sepUniformPred p ↔ (∀ e ∈ p.2, ∀ s b, tryEdge (p.1, s) (sym2NatEquiv e).1
        ((sym2NatEquiv e).1 + (sym2NatEquiv e).2) = some b → b = true) ∧
      (∀ n s k, tryCompApprox (p.1, p.2, n) s = some k → 2 ≤ k) := Iff.rfl

private def sepEdgeBool (q : (NatGraphCode × Sym2NatFinset) × ℕ) : Bool :=
  (finsetToList q.1.2).all fun e ↦
    (tryEdge (q.1.1, q.2) (sym2NatEquiv e).1 ((sym2NatEquiv e).1 + (sym2NatEquiv e).2)).getD true
private lemma primrec_sepEdgeBool : Primrec sepEdgeBool := by
  open Primrec in
  · have hp : Primrec fun x : ((NatGraphCode × Sym2NatFinset) × ℕ) × Sym2 ℕ ↦ sym2NatEquiv x.2 :=
      primrec_sym2NatEquiv.comp snd
    exact primrec_listAll_bool (primrec_finsetToList.comp (snd.comp fst))
      (option_getD.comp (primrec_tryEdge.comp (((fst.comp (fst.comp fst)).pair
        (snd.comp fst)).pair ((fst.comp hp).pair (nat_add.comp (fst.comp hp) (snd.comp hp)))))
        (const true)).to₂
private def sepCompBool (q : (NatGraphCode × Sym2NatFinset) × ℕ) : Bool :=
  decide (2 ≤ (tryCompApprox (q.1.1, q.1.2, q.2.unpair.1) q.2.unpair.2).getD 2)
private lemma primrec_sepCompBool : Primrec sepCompBool := by
  open Primrec in exact (nat_le.comp (const 2) (option_getD.comp (primrec₂_tryCompApprox.comp
    ((fst.comp fst).pair ((snd.comp fst).pair (fst.comp (unpair.comp snd))))
    (snd.comp (unpair.comp snd))) (const 2))).decide

/-- `sepUniformPred` belongs to `Π₁⁰`. -/
theorem isPi_empty_one_sepUniform : IsPi ∅ 1 sepUniformPred := by
  let f (q : (NatGraphCode × Sym2NatFinset) × ℕ) := sepEdgeBool q && sepCompBool q
  refine isPi_succ_iff.mpr ⟨fun q ↦ f q = true, isSigma_zero_iff.mpr ⟨f,
    (Primrec.and.comp primrec_sepEdgeBool primrec_sepCompBool).computableIn, fun _ ↦ Iff.rfl⟩,
    fun p ↦ ?_⟩
  simp only [f, sepEdgeBool, sepCompBool, Bool.and_eq_true, List.all_eq_true, mem_finsetToList,
    decide_eq_true_eq, sepUniformPred_def]
  refine ⟨fun ⟨h1, h2⟩ t ↦ ⟨fun e he ↦ ?_, ?_⟩,
    fun h ↦ ⟨fun e he s b hb ↦ by simpa [hb] using (h s).1 e he,
      fun n s k hk ↦ by simpa [hk] using (h (Nat.pair n s)).2⟩⟩
  · cases hb : tryEdge (p.1, t) (sym2NatEquiv e).1 ((sym2NatEquiv e).1 + (sym2NatEquiv e).2)
    exacts [rfl, h1 e he t _ hb]
  · cases ht : tryCompApprox (p.1, p.2, t.unpair.1) t.unpair.2 with
    | none => simp | some k => simpa [ht] using h2 _ _ _ ht

/-- For any connected graph `G` realized by `c`, `sepUniformPred (c, E)` coincides with
`(E : Set (Sym2 ℕ)) ∈ G.sep`. -/
theorem sepUniformPred_iff_mem_sep {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hconn : G.toGraph.Connected) (E : Sym2NatFinset) :
    sepUniformPred (c, E) ↔ (E : Set (Sym2 ℕ)) ∈ G.sep := by
  have hloc := ((realizesCode_def c G).mp hc).2.2.2
  rw [sepUniformPred_def, SubNatSimpleGraph.sep_def, Graph.mem_sepSet_iff,
    ← hconn.cast_compCountNat_eq E.finite_toSet, ← G.comp_def E]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun e he ↦ ?_, E.finite_toSet, ?_⟩, fun ⟨h1, _, h2⟩ ↦ ⟨fun e he _ _ hb ↦
    (tryEdge_eq_some hc hb).mpr (by
      rw [← SimpleGraph.mem_edgeSet, ← G.edgeSet_toGraph, sym2NatEquiv_eta e]; exact h1 he),
    fun n _ _ hk ↦ tryCompApprox_eq_some hc hk ▸
      (show 2 ≤ G.comp E by exact_mod_cast h2).trans (comp_le_compApprox hconn hloc n E)⟩⟩
  · obtain ⟨_, hy, hiff⟩ := ((realizesCode_def c G).mp hc).2.1
      (sym2NatEquiv e).1 ((sym2NatEquiv e).1 + (sym2NatEquiv e).2)
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    rw [← sym2NatEquiv_eta e, G.edgeSet_toGraph, SimpleGraph.mem_edgeSet]
    exact hiff.mp (decide_eq_true_eq.mp (h1 e he s _ (by rw [tryEdge_def, hs]; rfl)))
  · obtain ⟨N, hN⟩ := exists_compApprox_eq_comp hconn hloc E
    obtain ⟨s, k, hk⟩ := tryCompApprox_exists hc (G.vertexSet_toGraph ▸ hconn.nonempty) E N
    exact_mod_cast (hN N le_rfl ▸ tryCompApprox_eq_some hc hk ▸ h2 N s k hk)

/-- For any connected highly computable graph `G`, `G.sep` is `Π₁⁰`. -/
theorem isPi_empty_one_sep {G : SubNatSimpleGraph} (hconn : G.toGraph.Connected)
    (hG : IsHighlyComputable G) : IsPi ∅ 1 (fun E : Sym2NatFinset ↦ (E : Set (Sym2 ℕ)) ∈ G.sep) :=
  let ⟨c, hc⟩ := hG.exists_realizesCode
  (isPi_empty_one_sepUniform.preimage ((Computable.const c).pair Computable.id).computableIn
    ).of_eq fun E ↦ sepUniformPred_iff_mem_sep hc hconn E

end SepPiOne

/-! ### 3. Proposition 3.4: Halting-Complete Separation Problem (`combGraph`) -/

section CombGraph

private abbrev combVertP (v : ℕ) : Prop := v.unpair.2 ≤ 1 ∨
    ((Nat.Partrec.Code.ofNatCode v.unpair.1).evaln (v.unpair.2 - 1) v.unpair.1).isNone
private abbrev combEdgeP (u v : ℕ) : Prop :=
  (u.unpair.2 = 0 ∧ v.unpair.2 = 0 ∧ (u.unpair.1 + 1 = v.unpair.1 ∨ v.unpair.1 + 1 = u.unpair.1)) ∨
    (u.unpair.1 = v.unpair.1 ∧ (u.unpair.2 + 1 = v.unpair.2 ∨ v.unpair.2 + 1 = u.unpair.2))

/-- Comb-shaped connected highly computable tree with infinitely many ends whose separation set
`combGraph.sep` is `Π₁⁰`-complete. -/
def combGraph : SubNatSimpleGraph where
  verts := {v : ℕ | combVertP v}
  graph := {
    Adj u v := combVertP u ∧ combVertP v ∧ combEdgeP u v
    symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.elim
      (fun ⟨h1, h2, h3⟩ ↦ .inl ⟨h2, h1, h3.symm⟩) (fun ⟨h1, h2⟩ ↦ .inr ⟨h1.symm, h2.symm⟩)⟩⟩
    loopless := ⟨fun _ ⟨_, _, h⟩ ↦ by rcases h with ⟨_, _, h1 | h1⟩ | ⟨_, h1 | h1⟩ <;> omega⟩ }
  mem_of_adj h := ⟨h.1, h.2.1⟩

theorem mem_combGraph_verts {v : ℕ} : v ∈ combGraph.verts ↔ v.unpair.2 ≤ 1 ∨
    ((Nat.Partrec.Code.ofNatCode v.unpair.1).evaln (v.unpair.2 - 1) v.unpair.1).isNone := Iff.rfl

theorem combGraph_adj {u v : ℕ} : combGraph.graph.Adj u v ↔ u ∈ combGraph.verts ∧
    v ∈ combGraph.verts ∧ ((u.unpair.2 = 0 ∧ v.unpair.2 = 0 ∧ (u.unpair.1 + 1 = v.unpair.1 ∨
      v.unpair.1 + 1 = u.unpair.1)) ∨ (u.unpair.1 = v.unpair.1 ∧ (u.unpair.2 + 1 = v.unpair.2 ∨
      v.unpair.2 + 1 = u.unpair.2))) := Iff.rfl

private lemma combVert₀ (k : ℕ) : Nat.pair k 0 ∈ combGraph.verts := by simp [mem_combGraph_verts]
private lemma combVert₁ (k : ℕ) : Nat.pair k 1 ∈ combGraph.verts := by simp [mem_combGraph_verts]
private lemma combGraph_verts_downward {e s : ℕ} (h : Nat.pair e (s + 1) ∈ combGraph.verts) :
    Nat.pair e s ∈ combGraph.verts := by
  rw [mem_combGraph_verts, Nat.unpair_pair] at h ⊢
  rcases h with hs | hnone; · exact .inl (by omega)
  by_cases hs1 : s ≤ 1; · exact .inl hs1
  refine .inr (Option.isNone_iff_eq_none.mpr (by_contra fun hs_ne ↦ ?_))
  obtain ⟨_, hy⟩ := Option.ne_none_iff_exists'.mp hs_ne
  rw [Nat.add_sub_cancel, Option.isNone_iff_eq_none] at hnone
  exact Option.some_ne_none _ ((Nat.Partrec.Code.evaln_mono (by omega : s - 1 ≤ s) hy).symm.trans
    hnone)
private lemma combGraph_link_del {E : Set (Sym2 ℕ)} {u v : ℕ} (hu : u ∈ combGraph.verts)
    (hv : v ∈ combGraph.verts) (h : combEdgeP u v) (hne : s(u, v) ∉ E) :
    (combGraph.toGraph.deleteEdges E).Reachable u v :=
  Graph.IsLink.reachable <| (Graph.deleteEdges_isLink ..).mpr
    ⟨combGraph.toGraph_isLink.mpr ⟨hu, hv, ⟨hu, hv, h⟩, rfl⟩, hne⟩
private lemma combGraph_spine_reachable_deleteEdges {E : Set (Sym2 ℕ)}
    (hE : ∀ k, s(Nat.pair k 0, Nat.pair (k + 1) 0) ∉ E) (k : ℕ) :
    (combGraph.toGraph.deleteEdges E).Reachable (Nat.pair 0 0) (Nat.pair k 0) := by
  induction k with
  | zero => exact .refl (mem_delVerts.mpr (combVert₀ 0))
  | succ k ih => exact ih.trans (combGraph_link_del (combVert₀ k) (combVert₀ _)
      (.inl (by simp)) (hE k))
private lemma combGraph_branch_reachable_deleteEdges {E : Set (Sym2 ℕ)} {b k s : ℕ}
    (hcut : ∀ s, b ≤ s → s(Nat.pair k s, Nat.pair k (s + 1)) ∉ E) (hs : b ≤ s)
    (hvs : Nat.pair k s ∈ combGraph.verts) (hvb : Nat.pair k b ∈ combGraph.verts) :
    (combGraph.toGraph.deleteEdges E).Reachable (Nat.pair k b) (Nat.pair k s) := by
  induction s, hs using Nat.le_induction with
  | base => exact .refl (mem_delVerts.mpr hvb)
  | succ s hs ih => exact (ih (combGraph_verts_downward hvs)).trans (combGraph_link_del
      (combGraph_verts_downward hvs) hvs (.inr ⟨by simp, .inl (by simp)⟩) (hcut s hs))

/-- `combGraph` is connected. -/
theorem connected_combGraph : combGraph.toGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨Nat.pair 0 0, combGraph.vertexSet_toGraph ▸ combVert₀ 0⟩, fun u v hu hv ↦ ?_⟩
  have r0 x (hx : x ∈ V(combGraph.toGraph)) : combGraph.toGraph.Reachable (Nat.pair 0 0) x :=
    Nat.pair_unpair x ▸ ((combGraph_spine_reachable_deleteEdges (E := ∅) (fun _ ↦ id) _).trans
      (combGraph_branch_reachable_deleteEdges (E := ∅) (fun _ _ ↦ id) (Nat.zero_le _)
        (Nat.pair_unpair x |>.symm ▸ combGraph.vertexSet_toGraph ▸ hx) (combVert₀ _))).mono
      Graph.deleteEdges_le
  exact (r0 u hu).symm.trans (r0 v hv)

private def combCand (v : ℕ) : List ℕ :=
  [Nat.pair (v.unpair.1 - 1) 0, Nat.pair (v.unpair.1 + 1) 0,
    Nat.pair v.unpair.1 (v.unpair.2 - 1), Nat.pair v.unpair.1 (v.unpair.2 + 1)]
private lemma mem_combCand_of_adj {v w : ℕ} (h : combGraph.graph.Adj v w) : w ∈ combCand v := by
  rw [combGraph_adj] at h; rw [← Nat.pair_unpair w]
  rcases h.2.2 with ⟨_, hw0, h1 | h1⟩ | ⟨he, h1 | h1⟩ <;>
    simp only [combCand, List.mem_cons, List.not_mem_nil, or_false, Nat.pair_eq_pair] <;> omega
private lemma combGraph_locFin : LocFin combGraph := fun v _ ↦
  ((combCand v).finite_toSet.image (fun w ↦ s(v, w))).subset fun _ ⟨w, hw⟩ ↦
    let ⟨_, _, hadj, h⟩ := combGraph.toGraph_isLink.mp hw; ⟨w, mem_combCand_of_adj hadj, h.symm⟩
private def combVertBool (v : ℕ) : Bool := decide (v.unpair.2 ≤ 1) ||
    ((Nat.Partrec.Code.ofNatCode v.unpair.1).evaln (v.unpair.2 - 1) v.unpair.1).isNone
private lemma primrec_u1 : Primrec (fun v : ℕ ↦ v.unpair.1) := Primrec.fst.comp Primrec.unpair
private lemma primrec_u2 : Primrec (fun v : ℕ ↦ v.unpair.2) := Primrec.snd.comp Primrec.unpair
private lemma primrec_combVertBool : Primrec combVertBool := by
  open Primrec in
  · have hcode : Primrec Nat.Partrec.Code.ofNatCode :=
      (Primrec.ofNat Nat.Partrec.Code).of_eq (congrFun Nat.Partrec.Code.ofNatCode_eq)
    have hev := Nat.Partrec.Code.primrec_evaln.comp (((nat_sub.comp primrec_u2 (const 1)).pair
      (hcode.comp primrec_u1)).pair primrec_u1)
    exact (Primrec.or.comp (nat_le.comp primrec_u2 (const 1)).decide
      (Primrec.not.comp (option_isSome.comp hev))).of_eq fun v ↦ by
      dsimp only [combVertBool]
      cases (Nat.Partrec.Code.ofNatCode v.unpair.1).evaln (v.unpair.2 - 1) v.unpair.1 <;> rfl
private lemma primrec_combAdj_bool : Primrec (fun p : ℕ × ℕ ↦
    @decide (combGraph.graph.Adj p.1 p.2) (Classical.propDecidable _)) := by
  open Primrec in
  · have adjEq {a b : ℕ × ℕ → ℕ} (ha : Primrec a) (hb : Primrec b) :
        Primrec fun p ↦ decide (a p + 1 = b p) || decide (b p + 1 = a p) :=
      Primrec.or.comp (Primrec.eq.comp (nat_add.comp ha (const 1)) hb).decide
        (Primrec.eq.comp (nat_add.comp hb (const 1)) ha).decide
    have u1f := primrec_u1.comp (Primrec.fst : Primrec fun p : ℕ × ℕ ↦ p.1)
    have u1s := primrec_u1.comp (Primrec.snd : Primrec fun p : ℕ × ℕ ↦ p.2)
    have u2f := primrec_u2.comp (Primrec.fst : Primrec fun p : ℕ × ℕ ↦ p.1)
    have u2s := primrec_u2.comp (Primrec.snd : Primrec fun p : ℕ × ℕ ↦ p.2)
    refine (Primrec.and.comp (Primrec.and.comp (primrec_combVertBool.comp Primrec.fst)
      (primrec_combVertBool.comp Primrec.snd)) (Primrec.or.comp (Primrec.and.comp (Primrec.and.comp
        (Primrec.eq.comp u2f (.const 0)).decide (Primrec.eq.comp u2s (.const 0)).decide)
        (adjEq u1f u1s)) (Primrec.and.comp (Primrec.eq.comp u1f u1s).decide
          (adjEq u2f u2s)))).of_eq
      fun p ↦ Bool.eq_iff_iff.mpr (by simp only [combVertBool, combGraph_adj, mem_combGraph_verts,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, and_assoc])

/-- `combGraph` is highly computable. -/
theorem isHighlyComputable_combGraph : IsHighlyComputable combGraph := by
  classical
  have hcand_pr : Primrec combCand := by
    open Primrec in
    · exact list_cons.comp (Primrec₂.natPair.comp (nat_sub.comp primrec_u1 (const 1)) (const 0)) <|
        list_cons.comp (Primrec₂.natPair.comp (nat_add.comp primrec_u1 (const 1)) (const 0)) <|
        list_cons.comp (Primrec₂.natPair.comp primrec_u1 (nat_sub.comp primrec_u2 (const 1))) <|
        list_cons.comp (Primrec₂.natPair.comp primrec_u1 (nat_add.comp primrec_u2 (const 1)))
          (const [])
  have hadjB : Primrec₂ (fun u v : ℕ ↦ decide (combGraph.graph.Adj u v)) :=
    Primrec₂.mk <| primrec_combAdj_bool
  refine (isHighlyComputable_def combGraph).mpr ⟨(isComputableGraph_def combGraph).mpr
    ⟨computablePred_iff_computable_decide.mpr (primrec_combVertBool.to_comp.of_eq fun v ↦
      Bool.eq_iff_iff.mpr (by simp [combVertBool, mem_combGraph_verts, Option.isNone_iff_eq_none])),
     computablePred_iff_computable_decide.mpr hadjB.to_comp⟩, combGraph_locFin,
    (Primrec.list_length.comp (primrec_listFilter_bool (primrec_listDedup.comp hcand_pr)
      hadjB)).to_comp.of_eq fun v ↦ ?_⟩
  by_cases hv : v ∈ combGraph.verts
  · obtain ⟨hfin, hcard⟩ := finite_adjSet combGraph_locFin v
    have heqf : ((listDedup (combCand v)).filter
        fun w ↦ decide (combGraph.graph.Adj v w)).toFinset = hfin.toFinset := by
      ext w
      simp only [List.mem_toFinset, List.mem_filter, (listDedup_props _).2,
        decide_eq_true_eq, hfin.mem_toFinset]
      exact ⟨(·.2), fun hw ↦ ⟨mem_combCand_of_adj hw, hw⟩⟩
    rw [← List.toFinset_card_of_nodup ((listDedup_props _).1.filter _), heqf,
      ← Set.ncard_eq_toFinset_card _ hfin, hcard hv]
  · rw [List.eq_nil_iff_forall_not_mem.mpr fun w hw ↦
        hv (combGraph.mem_of_adj (decide_eq_true_eq.mp (List.mem_filter.mp hw).2)).1,
      List.length_nil, Graph.degree_eq_zero_of_notMem (combGraph.vertexSet_toGraph ▸ hv)]

private lemma mem_combGraph_verts_of_nonhalt {e : ℕ}
    (hne : ¬ ((Nat.Partrec.Code.ofNatCode e).eval e).Dom) (s : ℕ) :
    Nat.pair e s ∈ combGraph.verts := by
  rw [mem_combGraph_verts, Nat.unpair_pair, Option.isNone_iff_eq_none]; right
  by_contra hne'; obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne'
  exact hne (Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩)
private lemma combGraph_branch_isolated {e : ℕ} {E : Set (Sym2 ℕ)}
    (hE : s(Nat.pair e 0, Nat.pair e 1) ∈ E) {x : ℕ}
    (hx : (combGraph.toGraph.deleteEdges E).Reachable (Nat.pair e 1) x) :
    x.unpair.1 = e ∧ 1 ≤ x.unpair.2 := by
  suffices h : ∀ a b, (combGraph.toGraph.deleteEdges E).Walk a b →
      a.unpair.1 = e ∧ 1 ≤ a.unpair.2 → b.unpair.1 = e ∧ 1 ≤ b.unpair.2 from
    let ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hx; h _ _ p (by simp)
  intro a b p; induction p with
  | nil => exact id
  | @cons a b _ _ hadj _ ih =>
    intro ⟨ha1, ha2⟩; apply ih
    rw [Graph.deleteEdges_isLink, combGraph.toGraph_isLink, combGraph_adj] at hadj
    rcases hadj.1.2.2.1.2.2 with ⟨_, _⟩ | ⟨heab, _ | _⟩
    · omega
    · exact ⟨ha1 ▸ heab.symm, by omega⟩
    · by_cases ha1' : a.unpair.2 = 1
      · have h1 : a = Nat.pair e 1 := by rw [← Nat.pair_unpair a, ha1, ha1']
        have h0 : b = Nat.pair e 0 := by
          rw [← Nat.pair_unpair b, ← heab, ha1, show b.unpair.2 = 0 by omega]
        subst h1; subst h0; exact absurd (hadj.1.2.2.2 ▸ Sym2.eq_swap ▸ hE) hadj.2
      · exact ⟨ha1 ▸ heab.symm, by omega⟩
private lemma comb_edge_ne_cut {a b c d e : ℕ}
    (h : (1 ≤ b ∧ 1 ≤ d) ∨ (b = 0 ∧ d = 0) ∨ (a ≠ e ∧ c ≠ e)) :
    s(Nat.pair a b, Nat.pair c d) ≠ s(Nat.pair e 0, Nat.pair e 1) := fun heq ↦ by
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · have ha := congrArg Nat.unpair h1; have hb := congrArg Nat.unpair h2
    simp only [Nat.unpair_pair, Prod.mk.injEq] at ha hb; omega
private lemma combGraph_branch_inf {e : ℕ} {E : Set (Sym2 ℕ)}
    (hnon : ¬ ((Nat.Partrec.Code.ofNatCode e).eval e).Dom)
    (hcut : ∀ s, 1 ≤ s → s(Nat.pair e s, Nat.pair e (s + 1)) ∉ E) :
    E(((combGraph.toGraph.deleteEdges E).connectedComponentOf (Nat.pair e 1)
      (mem_delVerts.mpr (combVert₁ e))).1).Infinite :=
  ((combGraph.toGraph.deleteEdges E).connectedComponentOf _ _).2.connected
    |>.infinite_edgeSet_of_infinite_vertexSet <| Set.infinite_of_injective_forall_mem
      (fun _ _ h ↦ by simpa using congrArg (fun t ↦ t.unpair.2) h) fun s ↦
        (Graph.mem_vertexSet_connectedComponentOf_iff _).mpr <|
          combGraph_branch_reachable_deleteEdges hcut (by omega)
            (mem_combGraph_verts_of_nonhalt hnon (s + 1)) (combVert₁ e)

/-- `combGraph` has infinitely many ends (`combGraph.ends = ⊤`). -/
theorem ends_combGraph_eq_top : combGraph.ends = ⊤ := by
  by_contra hne; obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  let divE (i : ℕ) := encode ((Nat.Partrec.Code.rfind' (.const 1)).pad i)
  have hdivE_non (i : ℕ) : ¬ ((Nat.Partrec.Code.ofNatCode (divE i)).eval (divE i)).Dom := fun h ↦ by
    rw [← Nat.Partrec.Code.ofNatCode_eq, ofNat_encode, Nat.Partrec.Code.eval_pad,
      Part.dom_iff_mem] at h; obtain ⟨_, hy⟩ := h
    change _ ∈ ((Nat.rfind fun _ ↦ (fun m ↦ decide (m = 0)) <$>
      (Nat.Partrec.Code.const 1).eval _).map (· + (divE i).unpair.2)) at hy
    simp only [Nat.Partrec.Code.eval_const, Part.mem_map_iff] at hy
    obtain ⟨_, hn, _⟩ := hy; have hs := (Nat.mem_rfind.mp hn).1; simp at hs
  let F : Set (Sym2 ℕ) :=
    (fun i : Fin (m + 1) ↦ s(Nat.pair (divE i.1) 0, Nat.pair (divE i.1) 1)) '' Set.univ
  have hcut : ∀ k s, 1 ≤ s → s(Nat.pair k s, Nat.pair k (s + 1)) ∉ F :=
    fun _ _ hs ⟨_, _, heq⟩ ↦ comb_edge_ne_cut (.inl ⟨hs, by omega⟩) heq.symm
  have hinj : Function.Injective (fun i : Fin (m + 1) ↦ (⟨(combGraph.toGraph.deleteEdges F
      ).connectedComponentOf (Nat.pair (divE i.1) 1) (mem_delVerts.mpr (combVert₁ _)),
      combGraph_branch_inf (hdivE_non i.1) (hcut (divE i.1))⟩ : InfComp combGraph F)) :=
    fun i j hij ↦ by
      have hinv := combGraph_branch_isolated (E := F) ⟨i, Set.mem_univ _, rfl⟩
        (((combGraph.toGraph.deleteEdges F).connectedComponentOf_eq_connectedComponentOf_iff
          (mem_delVerts.mpr (combVert₁ _)) (mem_delVerts.mpr (combVert₁ _))).mp
          (congrArg Subtype.val hij))
      have heq : divE i.1 = divE j.1 := by simpa [divE] using hinv.1.symm
      exact Fin.ext (Nat.Partrec.Code.pad_inj.mp (encode_injective heq)).2
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ m := hm.symm ▸ (by simp : ((m + 1 : ℕ) : ℕ∞) =
    ENat.card (Fin (m + 1))).trans_le ((Graph.infCompCount_def (G := combGraph.toGraph)
      (F := F) ▸ ENat.card_le_card_of_injective hinj).trans (combGraph.ends_def ▸
        combGraph.toGraph.infCompCount_le_edgeEndCount (Set.finite_univ.image _)))
  exact absurd hle (by norm_cast; omega)

/-- `combGraph.sep` is `Π₁⁰`-complete under many-one reducibility. -/
theorem isPiManyOneComplete_combGraph_sep : Computability.IsPiManyOneComplete ∅ 1
    (fun E : Sym2NatFinset ↦ (E : Set (Sym2 ℕ)) ∈ combGraph.sep) := by
  refine Computability.isPiManyOneComplete_compl_diagonalHaltingSet.of_manyOneReducible
    (isPi_empty_one_sep connected_combGraph isHighlyComputable_combGraph) ?_
  let f : ℕ → Sym2NatFinset := fun e ↦ {s(Nat.pair e 0, Nat.pair e 1)}
  refine ⟨f, computable_singletonFinset.comp (computable_sym2Mk.comp (Primrec₂.natPair.to_comp.comp
    Computable.id (Computable.const 0)) (Primrec₂.natPair.to_comp.comp Computable.id
      (Computable.const 1))), fun e ↦ ?_⟩
  let E_e : Set (Sym2 ℕ) := f e; let H := combGraph.toGraph.deleteEdges E_e
  let C₀ := H.connectedComponentOf (Nat.pair 0 0) (mem_delVerts.mpr (combVert₀ 0))
  let C₁ := H.connectedComponentOf (Nat.pair e 1) (mem_delVerts.mpr (combVert₁ e))
  have hsp := combGraph_spine_reachable_deleteEdges (E := E_e)
    fun _ h ↦ comb_edge_ne_cut (.inr (.inl ⟨rfl, rfl⟩)) (Finset.mem_singleton.mp h)
  have hcut : ∀ k s, 1 ≤ s → s(Nat.pair k s, Nat.pair k (s + 1)) ∉ E_e := fun _ _ hs h ↦
    comb_edge_ne_cut (.inl ⟨hs, by omega⟩) (Finset.mem_singleton.mp h)
  have hcover (C : H.ConnectedComponent) : C = C₀ ∨ C = C₁ := by
    obtain ⟨w, hwC⟩ := C.2.nonempty
    have hwV := mem_delVerts.mp (C.2.le.vertexSet_mono hwC); have hwp := Nat.pair_unpair w
    have hcc {v} (hv : v ∈ V(H)) (hr : H.Reachable v w) : C = H.connectedComponentOf v hv :=
      (C.eq_connectedComponentOf hwC).trans
        ((H.connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr hr.symm)
    rcases Nat.eq_zero_or_pos w.unpair.2 with hz | hpos
    · exact .inl (hcc _ (by rw [← hwp, hz]; exact hsp w.unpair.1))
    · have hbr := hwp ▸ combGraph_branch_reachable_deleteEdges (hcut w.unpair.1) hpos
        (hwp.symm ▸ hwV) (combVert₁ _)
      by_cases hwe : w.unpair.1 = e; · exact .inr (hcc _ (hwe ▸ hbr))
      exact .inl (hcc _ (((hsp w.unpair.1).trans (combGraph_link_del (combVert₀ _) (combVert₁ _)
        (.inr ⟨by simp, .inl (by simp)⟩) fun h ↦
          comb_edge_ne_cut (.inr (.inr ⟨hwe, hwe⟩)) (Finset.mem_singleton.mp h))).trans hbr))
  dsimp only; rw [Set.mem_compl_iff, Nat.Partrec.mem_diagonalHaltingSet, combGraph.sep_def,
    Graph.mem_sepSet_iff]
  refine ⟨fun hnon ↦ ⟨fun x hx ↦ ?_, (f e).finite_toSet, ?_⟩, fun ⟨_, _, h2⟩ hdom ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_singleton] at hx; subst hx
    rw [combGraph.edgeSet_toGraph, SimpleGraph.mem_edgeSet, combGraph_adj]
    exact ⟨combVert₀ e, combVert₁ e, .inr ⟨by simp, .inl (by simp)⟩⟩
  · have _ := connected_combGraph.finite_connectedComponent_deleteEdges (f e).finite_toSet
    let _ := Fintype.ofFinite (InfComp combGraph E_e)
    have hC₀_inf : E(C₀.1).Infinite := C₀.2.connected.infinite_edgeSet_of_infinite_vertexSet <|
      Set.infinite_of_injective_forall_mem (fun _ _ h ↦ by simpa using congrArg Nat.unpair h)
        fun k ↦ (H.mem_vertexSet_connectedComponentOf_iff _).mpr (hsp k)
    rw [Graph.infCompCount_def, ENat.card_eq_coe_fintype_card]
    exact_mod_cast Nat.succ_le_of_lt ((Fintype.one_lt_card_iff (α := InfComp combGraph E_e)).mpr
      ⟨⟨C₀, hC₀_inf⟩, ⟨C₁, combGraph_branch_inf hnon (hcut e)⟩, fun h ↦ by
        simpa using combGraph_branch_isolated (by simp [E_e, f])
          ((H.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp
            (congrArg Subtype.val h)).symm⟩)
  · obtain ⟨_, hy⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨s₀, hs₀⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    have hEfin : E(C₁.1).Finite := by_contra fun hEinf ↦
      (((Finset.range (s₀ + 2)).image (Nat.pair e)).finite_toSet.subset fun x hx ↦ by
        have hinv := combGraph_branch_isolated (by simp [E_e, f])
          ((H.mem_vertexSet_connectedComponentOf_iff _).mp hx)
        have hxV := mem_delVerts.mp (C₁.2.le.vertexSet_mono hx)
        rw [mem_combGraph_verts, hinv.1] at hxV
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x.unpair.2, Finset.mem_range.mpr (by
          rcases hxV with hle | hnone; · omega
          by_contra hge; push Not at hge
          rw [Option.isNone_iff_eq_none, ← Nat.Partrec.Code.ofNatCode_eq] at hnone
          exact Option.some_ne_none _ ((Nat.Partrec.Code.evaln_mono
            (by omega : s₀ ≤ x.unpair.2 - 1) hs₀).symm.trans hnone)),
          by rw [← hinv.1, Nat.pair_unpair]⟩)).not_infinite
        (infinite_vertexSet_of_locFin_comp combGraph_locFin C₁ hEinf)
    have _ : Subsingleton (InfComp combGraph E_e) := ⟨fun ⟨D₁, _⟩ ⟨D₂, _⟩ ↦ Subtype.ext <| by
      rcases hcover D₁ with rfl | rfl <;> rcases hcover D₂ with rfl | rfl <;>
        first | rfl | exact absurd ‹E(C₁.1).Infinite› hEfin.not_infinite⟩
    rw [Graph.infCompCount_def] at h2; exact absurd (h2.trans ENat.card_le_one) (by decide)

end CombGraph

end Papers.arxiv_2409_03113
