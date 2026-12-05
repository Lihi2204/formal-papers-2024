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

public import Papers.arxiv_2409_03113.SeparationMagicCode

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import TauCeti.Computability.Enumeration.Code

/-!
# Decidability of Separation for Graphs with Finitely Many Ends (Theorem 3.5 & Corollary 3.6)

Formalizes Theorem 3.5 and Corollary 3.6 of
*Paths, Ends and The Separation Problem for Infinite Graphs* (`arXiv:2409.03113`,
`main.tex`, L316–L358) on `SubNatSimpleGraph` and `Graph` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2409_03113.magicCompCode_eq`: uniform evaluation of `magicCompCode` computing
  `G.comp E` from `(c, W, k, E)` whenever `RealizesCode c G`, `G.toGraph.Connected`,
  `W ∈ G.sepmax`, and `(k : ℕ∞) = G.ends` (Theorem 3.5).
* `Papers.arxiv_2409_03113.computable_comp_of_finite_ends`: computability of `E ↦ G.comp E`
  for any connected highly computable graph `G` with finitely many ends (Theorem 3.5).
* `Papers.arxiv_2409_03113.computablePred_sep_of_finite_ends`,
  `Papers.arxiv_2409_03113.computablePred_sepmax_of_finite_ends`: decidability of `G.sep` and
  `G.sepmax` for any connected highly computable graph `G` with finitely many ends (Corollary 3.6).

## Source correspondence & errata

`main.tex`: Section 3.1 (Theorem 3.5,
L317–L347; Corollary 3.6,
L351–L358). Errata: None (`tryFilterEdges` intersects `E` with `E(G)` when `E : Sym2NatFinset`
contains non-edges; `bdry` restricts to vertices incident to both `U` and `E(G) \ U`).
-/

public section

open Encodable Denumerable Set
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Soundness, Readiness, and `magicCompCode_eq` -/

section MagicCompSoundness

private lemma delSG_edist_eq_of_eq {G : SubNatSimpleGraph} {F₁ F₂ : Set (Sym2 ℕ)} (h : F₁ = F₂)
    {u v : ℕ} (hu₁ : u ∈ DelV G F₁) (hv₁ : v ∈ DelV G F₁)
    (hu₂ : u ∈ DelV G F₂) (hv₂ : v ∈ DelV G F₂) :
    (delSG G F₁).edist ⟨u, hu₁⟩ ⟨v, hv₁⟩ = (delSG G F₂).edist ⟨u, hu₂⟩ ⟨v, hv₂⟩ := by
  subst h; rfl

private lemma uL_iff_mem_union_finiteCompEdgeSet {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {fuel k₀ : ℕ} {b₁ : List (Sym2 ℕ)} {U₁ : Set (Sym2 ℕ)}
    (hU₁_coe : (b₁.toFinset : Set (Sym2 ℕ)) = U₁)
    (hU₁_sub_G : U₁ ⊆ E(G.toGraph))
    (hU₁_ne : (U₁ ∩ E(G.toGraph)).Nonempty)
    (hb1_iff : ∀ e, e ∈ b₁ ↔ e ∈ U₁)
    (heq_ca1 : compApprox G k₀ b₁.toFinset = G.comp b₁.toFinset)
    {all : List SRec} (hall : tryBallStableList (((c, fuel), b₁), k₀) (incidentVertsList b₁) =
      some all) :
    let uF := all.flatMap fun rec ↦ if rec.2.1 then rec.2.2 else []
    let uL := listDedup (b₁ ++ uF)
    ∀ e, e ∈ uL ↔ e ∈ (U₁ ∪ finiteCompEdgeSet G U₁) ∩ E(G.toGraph) := by
  subst hU₁_coe
  have hb1_inter : ∀ e, e ∈ b₁ ↔ e ∈ (b₁.toFinset : Set (Sym2 ℕ)) ∩ E(G.toGraph) := fun e ↦ by
    rw [Set.inter_eq_left.mpr hU₁_sub_G]; exact hb1_iff e
  obtain ⟨hmem_all, hp_all⟩ := tryBallStableList_eq_some hc hb1_iff
    (fun v hv ↦ incidentVerts_subset_verts ((incidentVertsList_iff hb1_inter v).mp hv)) hall
  intro uF uL e
  have huF_iff : e ∈ uF ↔ e ∈ finiteCompEdgeSet G (b₁.toFinset : Set (Sym2 ℕ)) := by
    simp only [uF, List.mem_flatMap, mem_finiteCompEdgeSet_iff]
    constructor
    · rintro ⟨rec, hrec, he_rec⟩
      split_ifs at he_rec with hrec1
      swap; · simp at he_rec
      obtain ⟨hv_in, _, hst, hball⟩ := hp_all rec hrec
      have hv_inc : rec.1 ∈ incidentVerts G (b₁.toFinset : Set (Sym2 ℕ)) :=
        (incidentVertsList_iff hb1_inter rec.1).mp hv_in
      have hv_del : rec.1 ∈ DelV G (b₁.toFinset : Set (Sym2 ℕ)) :=
        mem_delVerts.mpr (incidentVerts_subset_verts hv_inc)
      have hst' : walkEdgeSet G (b₁.toFinset : Set (Sym2 ℕ)) rec.1 k₀ =
          walkEdgeSet G (b₁.toFinset : Set (Sym2 ℕ)) rec.1 (k₀ + 1) := hst.mp hrec1
      have hfin : ¬ E(((G.toGraph.deleteEdges (b₁.toFinset : Set (Sym2 ℕ))).connectedComponentOf
          rec.1 hv_del).1).Infinite := by
        have hiff := walkEdgeSet_ne_iff_infinite_component_of_compApprox_eq hconn hloc heq_ca1
          hv_inc hv_del
        exact fun hinf ↦ (hiff.mpr hinf) hst'
      refine ⟨rec.1, hv_del, hfin, ?_⟩
      exact (walkEdgeSet_eq_edgeSet_comp_of_stable hv_del hst').subset ((hball e).mp he_rec)
    · rintro ⟨v, hv_del, hfin, heC⟩
      let C := (G.toGraph.deleteEdges (b₁.toFinset : Set (Sym2 ℕ))).connectedComponentOf v hv_del
      obtain ⟨u, huC, hu_inc⟩ := exists_incidentVert_of_nonempty_comp hconn hU₁_ne C
      have hu_del : u ∈ DelV G (b₁.toFinset : Set (Sym2 ℕ)) := C.2.le.vertexSet_mono huC
      have hC_eq : C = (G.toGraph.deleteEdges (b₁.toFinset : Set (Sym2 ℕ))).connectedComponentOf
          u hu_del := C.eq_connectedComponentOf huC
      obtain ⟨r, hr_all, _⟩ := hmem_all u ((incidentVertsList_iff hb1_inter u).mpr hu_inc)
      obtain ⟨_, _, hst, hball⟩ := hp_all (u, r) hr_all
      have hiff := walkEdgeSet_ne_iff_infinite_component_of_compApprox_eq hconn hloc heq_ca1
        hu_inc hu_del
      have hfin_u : ¬ E(((G.toGraph.deleteEdges (b₁.toFinset : Set (Sym2 ℕ))).connectedComponentOf
          u hu_del).1).Infinite := hC_eq ▸ hfin
      have hst' : walkEdgeSet G (b₁.toFinset : Set (Sym2 ℕ)) u k₀ =
          walkEdgeSet G (b₁.toFinset : Set (Sym2 ℕ)) u (k₀ + 1) :=
        by_contra fun hne ↦ hfin_u (hiff.mp hne)
      have hr1 : r.1 = true := hst.mpr hst'
      refine ⟨(u, r), hr_all, ?_⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr1 h]
      have heC' : e ∈ E(((G.toGraph.deleteEdges (b₁.toFinset : Set (Sym2 ℕ))).connectedComponentOf
          u hu_del).1) := hC_eq ▸ heC
      exact (hball e).mpr ((walkEdgeSet_eq_edgeSet_comp_of_stable hu_del hst').symm.subset heC')
  have hU_sub_G : (b₁.toFinset : Set (Sym2 ℕ)) ∪ finiteCompEdgeSet G (b₁.toFinset : Set (Sym2 ℕ)) ⊆
      E(G.toGraph) :=
    Set.union_subset hU₁_sub_G (finiteCompEdgeSet_subset_edgeSet G _)
  simp only [uL, (listDedup_props _).2, List.mem_append, hb1_iff, huF_iff,
    Set.inter_eq_left.mpr hU_sub_G, Set.mem_union]

private lemma comp_eq_of_sepmax_subset {G : SubNatSimpleGraph} (hconn : G.toGraph.Connected)
    {W U : Set (Sym2 ℕ)} (hW : W ∈ G.sepmax) {k : ℕ} (hk : (k : ℕ∞) = G.ends)
    (hWU : W ⊆ U) (hUfin : U.Finite) : G.comp U = k := by
  have hW_eq := (Graph.mem_sepmaxSet_iff.mp (G.sepmax_def ▸ hW)).2.2
  have h1 := G.toGraph.infCompCount_mono hWU hUfin
  have h2 := G.toGraph.infCompCount_le_edgeEndCount hUfin
  rw [hW_eq] at h1
  rw [← G.ends_def, ← hk] at h1 h2
  have heq := le_antisymm h2 h1
  rwa [← hconn.cast_compCountNat_eq hUfin, ← G.comp_def, Nat.cast_inj] at heq

private lemma finite_union_finiteCompEdgeSet {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected) {U₁ : Set (Sym2 ℕ)} (hU₁_fin : U₁.Finite) :
    (U₁ ∪ finiteCompEdgeSet G U₁).Finite := by
  have _ := hconn.finite_connectedComponent_deleteEdges hU₁_fin
  refine hU₁_fin.union ((Set.finite_iUnion fun C : (G.toGraph.deleteEdges U₁).ConnectedComponent ↦
    Set.finite_iUnion (f := fun _ : E(C.1).Finite ↦ E(C.1)) fun hfin ↦ hfin).subset
      fun e heF ↦ by
        obtain ⟨v, hv, hnotinf, heC⟩ := mem_finiteCompEdgeSet_iff.mp heF
        exact Set.mem_iUnion.mpr ⟨(G.toGraph.deleteEdges U₁).connectedComponentOf v hv,
          Set.mem_iUnion.mpr ⟨Set.not_infinite.mp hnotinf, heC⟩⟩)

private lemma inf_comp_deleteEdges_mono {G : SubNatSimpleGraph} {F₁ F₂ : Set (Sym2 ℕ)} {v : ℕ}
    {hv₁ : v ∈ DelV G F₁} {hv₂ : v ∈ DelV G F₂}
    (hle : ((G.toGraph.deleteEdges F₁).connectedComponentOf v hv₁).1 ≤ G.toGraph.deleteEdges F₂)
    (hinf : E(((G.toGraph.deleteEdges F₁).connectedComponentOf v hv₁).1).Infinite) :
    E(((G.toGraph.deleteEdges F₂).connectedComponentOf v hv₂).1).Infinite := by
  let C₁ := (G.toGraph.deleteEdges F₁).connectedComponentOf v hv₁
  let C₂ := (G.toGraph.deleteEdges F₂).connectedComponentOf v hv₂
  have hvC₁ : v ∈ V(C₁.1) := (G.toGraph.deleteEdges F₁).mem_vertexSet_connectedComponentOf_self hv₁
  have hV_mono : ∀ x ∈ V(C₁.1), x ∈ V(C₂.1) := fun x hx ↦
    (Graph.mem_vertexSet_connectedComponentOf_iff hv₂).mpr
      (Graph.Reachable.mono hle (C₁.2.connected.reachable hvC₁ hx))
  exact hinf.mono (Graph.IsSubgraph.edgeSet_mono ⟨hV_mono, fun _ _ _ hl ↦
    (C₂.2.isClosedSubgraph.isLink_congr (hV_mono _ hl.left_mem)).mpr (Graph.IsLink.mono hle hl)⟩)

private lemma bdry_same_comp_U_eqvGen {G : SubNatSimpleGraph} (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {v₀ r₀ n₀ : ℕ} (hv₀G : v₀ ∈ G.verts)
    {b₀ : List (Sym2 ℕ)} {U₀ U₁ U : Set (Sym2 ℕ)}
    (hU₀_eq : U₀ = inducedBallEdges G v₀ r₀)
    (hU₁_eq : U₁ = inducedBallEdges G v₀ (r₀ + n₀))
    (hU₀_coe : (b₀.toFinset : Set (Sym2 ℕ)) = U₀)
    (hU₀_sub_U₁ : U₀ ⊆ U₁) (hU₁_sub_U : U₁ ⊆ U)
    (hv₀_inc_U₀ : v₀ ∈ incidentVerts G U₀)
    (heq_ca0 : compApprox G n₀ b₀.toFinset = G.comp b₀.toFinset)
    {u v : ℕ} (hu1 : u ∈ incidentVerts G U₁) (hv1 : v ∈ incidentVerts G U₁)
    (hreach : (G.toGraph.deleteEdges U).Reachable u v) :
    Relation.EqvGen (fun a b ↦ s(a, b) ∈ U \ U₀) u v := by
  have hv₀_del : v₀ ∈ DelV G ∅ := mem_delVerts.mpr hv₀G
  have hreach_U₀ : (G.toGraph.deleteEdges U₀).Reachable u v :=
    deleteEdges_reachable_mono (hU₀_sub_U₁.trans hU₁_sub_U) hreach
  have hstep : ∀ x, x ∈ incidentVerts G U₁ →
      ∃ (x' : DelV G U₀), x'.1 ∈ incidentVerts G U₀ ∧
        (G.toGraph.deleteEdges U₀).Reachable x x'.1 ∧
        Relation.EqvGen (fun a b ↦ s(a, b) ∈ U \ U₀) x x'.1 := by
    intro x hx1
    obtain ⟨hv₀', hxV, hx_ed⟩ := edist_le_of_mem_incidentVerts_inducedBallEdges (hU₁_eq ▸ hx1)
    obtain ⟨q, hq_len⟩ := (delSG G ∅).exists_walk_of_edist_ne_top
      (lt_of_le_of_lt hx_ed (ENat.natCast_lt_top _)).ne
    have hq_supp : ∀ z ∈ q.support, (delSG G ∅).edist ⟨v₀, hv₀'⟩ z ≤ r₀ + n₀ :=
      walk_support_edist_le q (by rw [SimpleGraph.edist_self, zero_add, hq_len]; exact hx_ed)
    rcases walk_trim_last_in (U₀ := U₀) q with hno | ⟨u', q_suf, hu', _, hsupp_sub, hno⟩
    · refine ⟨⟨v₀, mem_delVerts.mpr hv₀G⟩, hv₀_inc_U₀,
        (delSG_reachable_of_walk_not_mem q hno).symm,
        (eqvGen_of_walk_edges q fun a b hab he ↦ ?_).symm⟩
      obtain ⟨e', he'_mem, he'_eq⟩ := List.mem_map.mp he
      exact ⟨hU₁_sub_U (hU₁_eq ▸ he'_eq ▸ walk_edges_mem_inducedBallEdges q hq_supp e' he'_mem),
        hno a b hab he⟩
    · refine ⟨⟨u'.1, mem_delVerts.mpr (mem_delVerts.mp u'.2)⟩, hu',
        (delSG_reachable_of_walk_not_mem q_suf hno).symm,
        (eqvGen_of_walk_edges q_suf fun a b hab he ↦ ?_).symm⟩
      obtain ⟨e', he'_mem, he'_eq⟩ := List.mem_map.mp he
      exact ⟨hU₁_sub_U (hU₁_eq ▸ he'_eq ▸ walk_edges_mem_inducedBallEdges q_suf
        (fun z hz ↦ hq_supp z (hsupp_sub z hz)) e' he'_mem), hno a b hab he⟩
  obtain ⟨u', hu'_inc, hreach_uu', heqv_uu'⟩ := hstep u hu1
  obtain ⟨v', hv'_inc, hreach_vv', heqv_vv'⟩ := hstep v hv1
  have hreach_u'v' : (G.toGraph.deleteEdges U₀).Reachable u'.1 v'.1 :=
    hreach_uu'.symm.trans (hreach_U₀.trans hreach_vv')
  obtain ⟨p, hp_near⟩ := (reachable_iff_walk_near_of_compApprox_eq hconn hloc heq_ca0
    (hU₀_coe.symm ▸ hu'_inc) (hU₀_coe.symm ▸ hv'_inc)).mp (hU₀_coe.symm ▸ hreach_u'v')
  obtain ⟨q, hq_edges, hq_supp⟩ := walk_delSG_empty_of_delSG p
  have hq_ball : ∀ z ∈ q.support, (delSG G ∅).edist ⟨v₀, hv₀_del⟩ z ≤ r₀ + n₀ := by
    intro z hz
    have hz' : z.1 ∈ p.support.map Subtype.val := hq_supp ▸ List.mem_map.mpr ⟨z, hz, rfl⟩
    obtain ⟨z', hz'_mem, hz'_eq⟩ := List.mem_map.mp hz'
    obtain ⟨w, hw_inc, hw_del, hw_ed⟩ := hp_near z' hz'_mem
    obtain ⟨hv₀'', hw_del0, hw_r₀⟩ :=
      edist_le_of_mem_incidentVerts_inducedBallEdges (hU₀_eq ▸ hU₀_coe ▸ hw_inc)
    have hzd : z = ⟨z'.1, mem_delVerts.mpr (mem_delVerts.mp z'.2)⟩ := Subtype.ext hz'_eq.symm
    have hw_ed0 : (delSG G ∅).edist ⟨w, hw_del0⟩ z ≤ n₀ :=
      hzd ▸ (delSG_edist_le_of_subset (Set.empty_subset _) ⟨w, hw_del⟩ z').trans hw_ed
    exact ((delSG G ∅).edist_triangle (v := ⟨w, hw_del0⟩)).trans
      ((add_le_add hw_r₀ hw_ed0).trans_eq (by norm_cast))
  have heqv_u'v' : Relation.EqvGen (fun a b ↦ s(a, b) ∈ U \ U₀) u'.1 v'.1 := by
    refine eqvGen_of_walk_edges q fun a b _ he ↦ ?_
    obtain ⟨e', he'_mem, he'_eq⟩ := List.mem_map.mp he
    have he_not : e'.map Subtype.val ∉ U₀ := by
      have h := walk_edges_not_mem p (e'.map Subtype.val)
        (hq_edges ▸ List.mem_map.mpr ⟨e', he'_mem, rfl⟩)
      rwa [hU₀_coe] at h
    exact ⟨hU₁_sub_U (hU₁_eq ▸ he'_eq ▸ walk_edges_mem_inducedBallEdges q hq_ball e' he'_mem),
      he'_eq ▸ he_not⟩
  exact Relation.EqvGen.trans u u'.1 v heqv_uu'
    (Relation.EqvGen.trans u'.1 v'.1 v heqv_u'v' heqv_vv'.symm)

private lemma tryMagicComp_sound {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hconn : G.toGraph.Connected) {W : Sym2NatFinset}
    (hW : (W : Set (Sym2 ℕ)) ∈ G.sepmax) {k : ℕ} (hk : (k : ℕ∞) = G.ends)
    (E : Sym2NatFinset) (s b : ℕ) (hb : tryMagicComp (c, W, k, E) s = some b) :
    b = G.comp (E : Set (Sym2 ℕ)) := by
  classical
  have hloc := ((realizesCode_def c G).mp hc).2.2.2
  have hV : G.verts.Nonempty := G.vertexSet_toGraph ▸ hconn.nonempty
  have hW_props := Graph.mem_sepmaxSet_iff.mp (G.sepmax_def ▸ hW)
  have hcomp_le : G.comp (E : Set (Sym2 ℕ)) ≤ k := by
    have hle := G.toGraph.infCompCount_le_edgeEndCount E.finite_toSet
    rw [← hconn.cast_compCountNat_eq E.finite_toSet, ← G.comp_def E, ← G.ends_def, ← hk] at hle
    exact_mod_cast hle
  rw [tryMagicComp_def] at hb
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, Option.some.injEq] at hb; omega
  · simp only [hk0, ↓reduceIte] at hb
    let r₀ := s.unpair.1
    let n₀ := s.unpair.2.unpair.1
    let k₀ := s.unpair.2.unpair.2.unpair.1
    by_cases hr0 : r₀ = 0
    · simp only [r₀] at hr0; simp [hr0] at hb
    have hr0' : s.unpair.1 ≠ 0 := hr0
    simp only [hr0', ↓reduceIte] at hb
    obtain ⟨v₀, hv₀, hrest⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨eL, heL, hrest⟩ := Option.bind_eq_some_iff.mp hrest
    obtain ⟨wL, hwL, hrest⟩ := Option.bind_eq_some_iff.mp hrest
    obtain ⟨b₀, hb0, hrest⟩ := Option.bind_eq_some_iff.mp hrest
    split_ifs at hrest with hsub0
    obtain ⟨c₀, hc0, hrest⟩ := Option.bind_eq_some_iff.mp hrest
    split_ifs at hrest with hc0k
    obtain ⟨b₁, hb1, hrest⟩ := Option.bind_eq_some_iff.mp hrest
    obtain ⟨c₁, hc1, hrest⟩ := Option.bind_eq_some_iff.mp hrest
    split_ifs at hrest with hc1k
    obtain ⟨all, hall, hbdry_opt⟩ := Option.bind_eq_some_iff.mp hrest
    obtain ⟨bdryRaw, hbdry, rfl⟩ := Option.map_eq_some_iff.mp hbdry_opt
    have hr₀_pos : 1 ≤ r₀ := Nat.pos_of_ne_zero hr0
    obtain ⟨rfl, _⟩ := tryMinVert_eq_some hc hv₀
    have hv₀G : sInf G.verts ∈ G.verts := Nat.sInf_mem hV
    have hv₀_del : sInf G.verts ∈ DelV G ∅ := mem_delVerts.mpr hv₀G
    have heL_iff := tryFilterEdges_eq_some hc heL
    have hwL_iff : ∀ e, e ∈ wL ↔ e ∈ (W : Set (Sym2 ℕ)) := fun e ↦ by
      rw [tryFilterEdges_eq_some hc hwL e, Set.inter_eq_left.mpr hW_props.1]
    have hb0_iff : ∀ e, e ∈ b₀ ↔ e ∈ inducedBallEdges G (sInf G.verts) r₀ := fun e ↦ by
      rw [(tryInducedBallEdges_eq_some hc hv₀G hb0).2 e, ballEdges_eq_inducedBallEdges hc hv₀G r₀]
    have hb1_iff : ∀ e, e ∈ b₁ ↔ e ∈ inducedBallEdges G (sInf G.verts) (r₀ + n₀) := fun e ↦ by
      rw [(tryInducedBallEdges_eq_some hc hv₀G hb1).2 e,
        ballEdges_eq_inducedBallEdges hc hv₀G (r₀ + n₀)]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      not_or, Bool.not_eq_false] at hsub0
    let U₀ : Set (Sym2 ℕ) := inducedBallEdges G (sInf G.verts) r₀
    let U₁ : Set (Sym2 ℕ) := inducedBallEdges G (sInf G.verts) (r₀ + n₀)
    have heL_sub : (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) ⊆ U₀ := fun e he ↦
      (hb0_iff e).mp (edgeListSubsetBool_eq_true.mp hsub0.2.1 e ((heL_iff e).mpr he))
    have hW_sub : (W : Set (Sym2 ℕ)) ⊆ U₀ := fun e he ↦
      (hb0_iff e).mp (edgeListSubsetBool_eq_true.mp hsub0.2.2 e ((hwL_iff e).mpr he))
    have hU₀_coe : (b₀.toFinset : Set (Sym2 ℕ)) = U₀ := by ext e; simp [hb0_iff, U₀]
    have hU₁_coe : (b₁.toFinset : Set (Sym2 ℕ)) = U₁ := by ext e; simp [hb1_iff, U₁]
    have hU₀_sub_U₁ : U₀ ⊆ U₁ := inducedBallEdges_mono G (sInf G.verts) (Nat.le_add_right r₀ n₀)
    have hU₁_sub_G : U₁ ⊆ E(G.toGraph) := inducedBallEdges_subset_edgeSet G (sInf G.verts) (r₀ + n₀)
    have hU₀_sub_G : U₀ ⊆ E(G.toGraph) := hU₀_sub_U₁.trans hU₁_sub_G
    have hU₀_ne : (U₀ ∩ E(G.toGraph)).Nonempty := by
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil b₀ hsub0.1
      have he₀' : e₀ ∈ U₀ := (hb0_iff e₀).mp he₀
      exact ⟨e₀, he₀', hU₀_sub_G he₀'⟩
    have hU₁_ne : (U₁ ∩ E(G.toGraph)).Nonempty :=
      let ⟨e₀, he₀, heG⟩ := hU₀_ne; ⟨e₀, hU₀_sub_U₁ he₀, heG⟩
    have hU₀_fin : U₀.Finite := by
      rw [show U₀ = inducedBallEdges G (sInf G.verts) r₀ from rfl,
        ← ballEdges_eq_inducedBallEdges hc hv₀G r₀]
      exact ballEdges_finite hloc (sInf G.verts) r₀
    have hU₁_fin : U₁.Finite := by
      rw [show U₁ = inducedBallEdges G (sInf G.verts) (r₀ + n₀) from rfl,
        ← ballEdges_eq_inducedBallEdges hc hv₀G (r₀ + n₀)]
      exact ballEdges_finite hloc (sInf G.verts) (r₀ + n₀)
    have heq_ca0 : compApprox G n₀ b₀.toFinset = G.comp b₀.toFinset := by
      have h := (tryCompApprox_eq_some hc hc0).symm
      rw [not_ne_iff.mp hc0k] at h
      rw [h, hU₀_coe, comp_eq_of_sepmax_subset hconn hW hk hW_sub hU₀_fin]
    have heq_ca1 : compApprox G k₀ b₁.toFinset = G.comp b₁.toFinset := by
      have h := (tryCompApprox_eq_some hc hc1).symm
      rw [not_ne_iff.mp hc1k] at h
      rw [h, hU₁_coe, comp_eq_of_sepmax_subset hconn hW hk (hW_sub.trans hU₀_sub_U₁) hU₁_fin]
    let uF := all.flatMap fun rec ↦ if rec.2.1 then rec.2.2 else []
    let uL := listDedup (b₁ ++ uF)
    let U : Set (Sym2 ℕ) := U₁ ∪ finiteCompEdgeSet G U₁
    have hU_sub_G : U ⊆ E(G.toGraph) :=
      Set.union_subset hU₁_sub_G (finiteCompEdgeSet_subset_edgeSet G U₁)
    have huL_iff : ∀ e, e ∈ uL ↔ e ∈ U ∩ E(G.toGraph) :=
      uL_iff_mem_union_finiteCompEdgeSet hc hconn hloc hU₁_coe hU₁_sub_G hU₁_ne hb1_iff
        heq_ca1 hall
    obtain ⟨hbdry_all, hbdry_mem⟩ := mem_listFlatMapOpt hbdry
    let bdry := listDedup bdryRaw
    have hbdry_iff : ∀ v, v ∈ bdry ↔
        v ∈ incidentVerts G U ∧ ∃ w, G.graph.Adj v w ∧ s(v, w) ∉ U := fun v ↦ by
      simp only [bdry, (listDedup_props bdryRaw).2, hbdry_mem v]
      refine ⟨fun ⟨x, hx, _, hzs, hv_in⟩ ↦ ?_, fun ⟨hv, w, hadj, hnot⟩ ↦ ?_⟩
      · obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.mp hzs
        split_ifs at hv_in with hany
        · rw [List.mem_singleton] at hv_in; subst hv_in
          obtain ⟨w, hw_mem, hw_not⟩ := List.any_eq_true.mp hany
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hw_not
          change s(v, w) ∉ uL at hw_not
          rw [huL_iff, Set.inter_eq_left.mpr hU_sub_G] at hw_not
          change v ∈ incidentVertsList uL at hx
          rw [incidentVertsList_iff huL_iff] at hx
          exact ⟨hx, w, (tryNeighbors_eq_some hc hws).2 w |>.mp hw_mem, hw_not⟩
        · simp at hv_in
      · have hv' : v ∈ incidentVertsList uL := (incidentVertsList_iff huL_iff v).mpr hv
        obtain ⟨_, hzs⟩ := hbdry_all v hv'
        obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.mp hzs
        have hany : ws.any (fun w ↦ !decide (s(v, w) ∈ uL)) = true :=
          List.any_eq_true.mpr ⟨w, (tryNeighbors_eq_some hc hws).2 w |>.mpr hadj, by
            simp only [Bool.not_eq_true', decide_eq_false_iff_not, huL_iff,
              Set.inter_eq_left.mpr hU_sub_G]
            exact hnot⟩
        refine ⟨v, hv', _, Option.map_eq_some_iff.mpr ⟨ws, hws, rfl⟩, ?_⟩
        change v ∈ if (ws.any fun w ↦ !decide (s(v, w) ∈ uL)) = true then [v] else []
        simp [hany]
    have hbdry_inc_U₁ : ∀ v ∈ bdry, v ∈ incidentVerts G U₁ := fun v hv ↦ by
      obtain ⟨hvU, w, hadj, hnot⟩ := (hbdry_iff v).mp hv
      obtain ⟨e, ⟨heU, heG⟩, hinc⟩ := mem_incidentVerts_iff.mp hvU
      rcases heU with he1 | heF
      · exact mem_incidentVerts_iff.mpr ⟨e, ⟨he1, heG⟩, hinc⟩
      · obtain ⟨a, ha_del, hfin, heC⟩ := mem_finiteCompEdgeSet_iff.mp heF
        let C := (G.toGraph.deleteEdges U₁).connectedComponentOf a ha_del
        have hvC : v ∈ V(C.1) := by
          obtain ⟨z, hz⟩ := hinc
          have hzC : (G.toGraph.deleteEdges U₁).IsLink e v z :=
            (Graph.deleteEdges_isLink ..).mpr ⟨hz, fun h1 ↦
              absurd (C.2.le.edgeSet_mono heC)
                (fun hdel ↦ (Graph.edgeSet_deleteEdges .. ▸ hdel).2 h1)⟩
          obtain ⟨x', y', hlC⟩ := C.1.exists_isLink_of_mem_edgeSet heC
          have hlC' : (G.toGraph.deleteEdges U₁).IsLink e x' y' := Graph.IsLink.mono C.2.le hlC
          rcases hzC.left_eq_or_eq hlC' with h | h
          · exact h ▸ hlC.left_mem
          · exact h ▸ hlC.right_mem
        have hv_del : v ∈ DelV G U₁ := C.2.le.vertexSet_mono hvC
        have hC_eq : C = (G.toGraph.deleteEdges U₁).connectedComponentOf v hv_del :=
          C.eq_connectedComponentOf hvC
        exact absurd (incident_not_mem_imp_inf_comp hv_del hadj hnot) (hC_eq ▸ hfin)
    have hbdry_inf_U : ∀ v ∈ bdry, ∀ hv : v ∈ DelV G U,
        E(((G.toGraph.deleteEdges U).connectedComponentOf v hv).1).Infinite := fun v hv hvU ↦ by
      obtain ⟨_, w, hadj, hnot⟩ := (hbdry_iff v).mp hv
      have hv1 : v ∈ DelV G U₁ := mem_delVerts.mpr (mem_delVerts.mp hvU)
      have hinf1 := incident_not_mem_imp_inf_comp hv1 hadj hnot
      exact inf_comp_deleteEdges_mono (inf_comp_le_deleteEdges_union hinf1) hinf1
    have hinf_comp_bdry : ∀ C : (G.toGraph.deleteEdges U).ConnectedComponent,
        E(C.1).Infinite → ∃ v ∈ bdry, v ∈ V(C.1) := by
      intro C hinfC
      have hU_ne : (U ∩ E(G.toGraph)).Nonempty :=
        let ⟨e, he1, heG⟩ := hU₁_ne; ⟨e, .inl he1, heG⟩
      obtain ⟨v₀', hv₀C, hv₀U⟩ := exists_incidentVert_of_nonempty_comp hconn hU_ne C
      obtain ⟨e, heC⟩ := hinfC.nonempty
      obtain ⟨x, y, hl⟩ := C.1.exists_isLink_of_mem_edgeSet heC
      have hl' : (G.toGraph.deleteEdges U).IsLink e x y := Graph.IsLink.mono C.2.le hl
      rw [Graph.deleteEdges_isLink, G.toGraph_isLink] at hl'
      obtain ⟨⟨_, _, hadj_xy, rfl⟩, hnotU⟩ := hl'
      have hxC : x ∈ V(C.1) := hl.left_mem
      have hreach : (G.toGraph.deleteEdges U).Reachable x v₀' :=
        Graph.Reachable.mono C.2.le (C.2.connected.reachable hxC hv₀C)
      have aux : ∀ a b, (G.toGraph.deleteEdges U).Walk a b →
          a ∈ V(C.1) → (∃ w, G.graph.Adj a w ∧ s(a, w) ∉ U) → b ∈ incidentVerts G U →
          ∃ v ∈ bdry, v ∈ V(C.1) := by
        intro a b p; induction p with
        | nil => exact fun ha hadj hb ↦ ⟨_, (hbdry_iff _).mpr ⟨hb, hadj⟩, ha⟩
        | @cons a z b e hlink q ih =>
          intro ha _ hb
          rw [Graph.deleteEdges_isLink, G.toGraph_isLink] at hlink
          obtain ⟨⟨_, _, haz, rfl⟩, hnot⟩ := hlink
          have hzC : z ∈ V(C.1) := C.2.isClosedSubgraph.mem_vertexSet_of_reachable ha
            ((Graph.deleteEdges_isLink ..).mpr ⟨G.toGraph_isLink.mpr
              ⟨mem_delVerts.mp (C.2.le.vertexSet_mono ha),
               (G.mem_of_adj haz).2, haz, rfl⟩, hnot⟩).reachable
          exact ih hzC ⟨a, haz.symm, Sym2.eq_swap ▸ hnot⟩ hb
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
      exact aux x v₀' p hxC ⟨y, hadj_xy, hnotU⟩ hv₀U
    have hv₀_inc_U₀ : sInf G.verts ∈ incidentVerts G U₀ := by
      obtain ⟨e₀, _, he₀G⟩ := hU₀_ne
      obtain ⟨a, b, hl⟩ := G.toGraph.exists_isLink_of_mem_edgeSet he₀G
      have hv₀_V : sInf G.verts ∈ V(G.toGraph) := by rwa [G.vertexSet_toGraph]
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp
        (hconn.reachable hv₀_V hl.left_mem)
      have hw₀ : ∃ w₀, G.graph.Adj (sInf G.verts) w₀ := by
        cases p with
        | nil => obtain ⟨_, _, hadj, _⟩ := G.toGraph_isLink.mp hl; exact ⟨b, hadj⟩
        | cons _ hl1 _ => obtain ⟨_, _, hadj, _⟩ := G.toGraph_isLink.mp hl1; exact ⟨_, hadj⟩
      obtain ⟨w₀, hw₀⟩ := hw₀
      have hw₀_del : w₀ ∈ DelV G ∅ := mem_delVerts.mpr (G.mem_of_adj hw₀).2
      have h1 : (delSG G ∅).edist ⟨sInf G.verts, hv₀_del⟩ ⟨w₀, hw₀_del⟩ ≤ r₀ :=
        ((delSG G ∅).edist_le (delSG_adj.mpr ⟨hw₀, Set.notMem_empty _⟩).toWalk).trans
          (by exact_mod_cast hr₀_pos)
      have he_in : s(sInf G.verts, w₀) ∈ U₀ :=
        mem_inducedBallEdges_iff.mpr
          ⟨hv₀_del, ⟨sInf G.verts, hv₀_del⟩, ⟨w₀, hw₀_del⟩, by simp, h1, hw₀, rfl⟩
      exact mem_incidentVerts_iff.mpr ⟨s(sInf G.verts, w₀), ⟨he_in, hU₀_sub_G he_in⟩,
        (G.toGraph_isLink.mpr ⟨hv₀G, (G.mem_of_adj hw₀).2, hw₀, rfl⟩).inc_left⟩
    have hU₀_sub_U : U₀ ⊆ U := hU₀_sub_U₁.trans Set.subset_union_left
    let F_E : Set (Sym2 ℕ) := (E : Set (Sym2 ℕ))
    let R_E : ℕ → ℕ → Prop := fun a b ↦ s(a, b) ∈ U \ F_E
    have hbdry_same_comp_E : ∀ {u v : ℕ}, u ∈ bdry → v ∈ bdry →
        (G.toGraph.deleteEdges U).Reachable u v → Relation.EqvGen R_E u v := by
      intro u v hu hv hreach
      exact Relation.EqvGen.mono
        (fun a b ⟨h1, h2⟩ ↦ ⟨h1, fun he ↦ h2 (heL_sub ⟨he, hU_sub_G h1⟩)⟩) u v
        (bdry_same_comp_U_eqvGen hconn hloc hv₀G rfl rfl hU₀_coe hU₀_sub_U₁ Set.subset_union_left
          hv₀_inc_U₀ heq_ca0 (hbdry_inc_U₁ u hu) (hbdry_inc_U₁ v hv) hreach)
    have huE_iff : ∀ e, e ∈ (uL.filter fun e ↦ !decide (e ∈ eL)) ↔ e ∈ U \ F_E := fun e ↦ by
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, huL_iff, heL_iff,
        Set.inter_eq_left.mpr hU_sub_G, Set.mem_sdiff, Set.mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun he ↦ h2 ⟨he, hU_sub_G h1⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, (h2 ·.1)⟩⟩
    let S_bdry : Setoid {v : ℕ // v ∈ bdry} :=
      ⟨fun u v ↦ Relation.EqvGen R_E u.1 v.1,
       ⟨fun u ↦ .refl u.1, fun h ↦ h.symm, fun h1 h2 ↦ Relation.EqvGen.trans _ _ _ h1 h2⟩⟩
    have hcnt_eq : countClasses (fun es u v ↦ listEdgeReachBool es u v)
        (uL.filter fun e ↦ !decide (e ∈ eL)) bdry = Nat.card (Quotient S_bdry) :=
      countClasses_eq_card_quotient _ _ bdry (listDedup_props bdryRaw).1 S_bdry fun u v ↦ by
        simp only [listEdgeReachBool_eq_true, huE_iff]
        constructor
        · intro h; exact Relation.EqvGen.rel u v (Or.inl h)
        · intro h
          suffices hs : ∀ a b : {v : ℕ // v ∈ bdry},
              Relation.EqvGen (fun p q : {v : ℕ // v ∈ bdry} ↦
                Relation.EqvGen R_E p.1 q.1 ∨ Relation.EqvGen R_E q.1 p.1) a b →
              Relation.EqvGen R_E a.1 b.1 from hs u v h
          intro a b hab; induction hab with
          | rel p q hpq => rcases hpq with h1 | h1; exacts [h1, h1.symm]
          | refl p => exact Relation.EqvGen.refl p.1
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hdel_le : G.toGraph.deleteEdges U ≤ G.toGraph.deleteEdges F_E :=
      ⟨fun _ hx ↦ mem_delVerts.mpr (mem_delVerts.mp hx), fun e x y hl ↦ by
        rw [Graph.deleteEdges_isLink] at hl ⊢
        exact ⟨hl.1, fun heE ↦ hl.2 (hU₀_sub_U (heL_sub ⟨heE, hl.1.edge_mem⟩))⟩⟩
    let compE (v : {v : ℕ // v ∈ bdry}) :
        {C : (G.toGraph.deleteEdges F_E).ConnectedComponent // E(C.1).Infinite} :=
      let hvU : v.1 ∈ DelV G U :=
        mem_delVerts.mpr (incidentVerts_subset_verts ((hbdry_iff v.1).mp v.2).1)
      let hvE : v.1 ∈ DelV G F_E := mem_delVerts.mpr (mem_delVerts.mp hvU)
      ⟨(G.toGraph.deleteEdges F_E).connectedComponentOf v.1 hvE,
        inf_comp_deleteEdges_mono
          (((G.toGraph.deleteEdges U).connectedComponentOf v.1 hvU).2.le.trans hdel_le)
          (hbdry_inf_U v.1 v.2 hvU)⟩
    have hcompE_wd : ∀ u v : {v : ℕ // v ∈ bdry}, S_bdry.r u v → compE u = compE v := by
      intro u v huv
      suffices hreach_uv : (G.toGraph.deleteEdges F_E).Reachable u.1 v.1 from
        Subtype.ext ((Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr hreach_uv)
      exact eqvGen_imp_reachable (fun {a b} hab ↦ by
        have hadj : G.graph.Adj a b := by
          rw [← SimpleGraph.mem_edgeSet, ← G.edgeSet_toGraph]; exact hU_sub_G hab.1
        exact ((Graph.deleteEdges_isLink ..).mpr ⟨G.toGraph_isLink.mpr
          ⟨(G.mem_of_adj hadj).1, (G.mem_of_adj hadj).2, hadj, rfl⟩, hab.2⟩).reachable)
        (mem_delVerts.mpr (incidentVerts_subset_verts ((hbdry_iff u.1).mp u.2).1)) huv
    let f : Quotient S_bdry →
        {C : (G.toGraph.deleteEdges F_E).ConnectedComponent // E(C.1).Infinite} :=
      Quotient.lift compE hcompE_wd
    have hU_fin : U.Finite := finite_union_finiteCompEdgeSet hconn hU₁_fin
    have hbij : Function.Bijective f := by
      refine ⟨fun q₁ q₂ heq ↦ ?_, fun D ↦ ?_⟩
      · obtain ⟨u, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨v, rfl⟩ := Quotient.exists_rep q₂
        have hreach_uv : (G.toGraph.deleteEdges F_E).Reachable u.1 v.1 :=
          (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp (congrArg Subtype.val heq)
        exact Quotient.sound (eqvGen_sdiff_of_walk_deleteEdges (bdry := {w | w ∈ bdry})
          (fun w hw ↦ ((hbdry_iff w).mp hw).1) (fun w hw1 hw2 ↦ (hbdry_iff w).mpr ⟨hw1, hw2⟩)
          hbdry_same_comp_E u.2 v.2 hreach_uv)
      · obtain ⟨e, heD, heU⟩ := (D.2.sdiff hU_fin).nonempty
        obtain ⟨x, y, hl⟩ := D.1.1.exists_isLink_of_mem_edgeSet heD
        have hl' : (G.toGraph.deleteEdges F_E).IsLink e x y := Graph.IsLink.mono D.1.2.le hl
        have hxU : x ∈ DelV G U := mem_delVerts.mpr (mem_delVerts.mp hl'.left_mem)
        let C := (G.toGraph.deleteEdges U).connectedComponentOf x hxU
        have hinfC : E(C.1).Infinite := by
          have hx1 : x ∈ DelV G U₁ := mem_delVerts.mpr (mem_delVerts.mp hxU)
          let C₁ := (G.toGraph.deleteEdges U₁).connectedComponentOf x hx1
          have hinf1 : E(C₁.1).Infinite := by
            by_cases hfin1 : ¬ E(C₁.1).Infinite
            · exfalso; apply heU; right
              refine mem_finiteCompEdgeSet_iff.mpr ⟨x, hx1, hfin1, ?_⟩
              have hl1 : (G.toGraph.deleteEdges U₁).IsLink e x y :=
                (Graph.deleteEdges_isLink ..).mpr
                  ⟨Graph.IsLink.mono Graph.deleteEdges_le hl', fun h1 ↦ heU (.inl h1)⟩
              exact mem_edgeSet_connectedComponent_of_isLink hl1
                (Graph.mem_vertexSet_connectedComponentOf_self hx1)
                ((Graph.mem_vertexSet_connectedComponentOf_iff hx1).mpr hl1.reachable)
            · exact not_not.mp hfin1
          exact inf_comp_deleteEdges_mono (inf_comp_le_deleteEdges_union hinf1) hinf1
        obtain ⟨v, hv_bdry, hvC⟩ := hinf_comp_bdry C hinfC
        refine ⟨⟦⟨v, hv_bdry⟩⟧, Subtype.ext ?_⟩
        have hreach_xv : (G.toGraph.deleteEdges F_E).Reachable x v :=
          Graph.Reachable.mono hdel_le ((Graph.mem_vertexSet_connectedComponentOf_iff hxU).mp hvC)
        have hvD : v ∈ V(D.1.1) :=
          D.1.2.isClosedSubgraph.mem_vertexSet_of_reachable hl.left_mem hreach_xv
        exact (D.1.eq_connectedComponentOf hvD).symm
    have _ := hconn.finite_connectedComponent_deleteEdges E.finite_toSet
    let _ :=
      Fintype.ofFinite {C : (G.toGraph.deleteEdges F_E).ConnectedComponent // E(C.1).Infinite}
    rw [hcnt_eq, Nat.card_congr (Equiv.ofBijective f hbij), SubNatSimpleGraph.comp_def,
      Graph.compCountNat_def, Graph.infCompCount_def, ENat.card_eq_coe_fintype_card,
      ENat.toNat_natCast, Nat.card_eq_fintype_card]

private lemma exists_tryMagicComp_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hconn : G.toGraph.Connected) {W : Sym2NatFinset}
    (hW : (W : Set (Sym2 ℕ)) ∈ G.sepmax) {k : ℕ} (hk : (k : ℕ∞) = G.ends)
    (E : Sym2NatFinset) : ∃ s b, tryMagicComp (c, W, k, E) s = some b := by
  classical
  by_cases hk0 : k = 0
  · exact ⟨0, 0, by rw [tryMagicComp_def]; simp [hk0]⟩
  · have hloc := ((realizesCode_def c G).mp hc).2.2.2
    have hV : G.verts.Nonempty := G.vertexSet_toGraph ▸ hconn.nonempty
    let v₀ := sInf G.verts
    have hv₀G : v₀ ∈ G.verts := Nat.sInf_mem hV
    have hv₀_del : v₀ ∈ DelV G ∅ := mem_delVerts.mpr hv₀G
    have hW_props := Graph.mem_sepmaxSet_iff.mp (G.sepmax_def ▸ hW)
    have hEG_ne : E(G.toGraph).Nonempty := by_contra fun hemp ↦ by
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h0 : G.ends = 0 :=
        G.ends_def ▸ Graph.edgeEndCount_eq_zero_of_finite_edgeSet (hemp ▸ Set.finite_empty)
      rw [← hk] at h0; exact hk0 (Nat.cast_eq_zero.mp h0)
    obtain ⟨e₀, he₀⟩ := hEG_ne
    obtain ⟨a, b, hl⟩ := G.toGraph.exists_isLink_of_mem_edgeSet he₀
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp
      (hconn.reachable (G.vertexSet_toGraph ▸ hv₀G) hl.left_mem)
    have hw₀ : ∃ w₀, G.graph.Adj v₀ w₀ := by
      cases p with
      | nil => obtain ⟨_, _, hadj, _⟩ := G.toGraph_isLink.mp hl; exact ⟨b, hadj⟩
      | cons _ hl1 _ => obtain ⟨_, _, hadj, _⟩ := G.toGraph_isLink.mp hl1; exact ⟨_, hadj⟩
    obtain ⟨w₀, hw₀⟩ := hw₀
    let rad (e : Sym2 ℕ) : ℕ :=
      if he : e ∈ E(G.toGraph) then
        have hadj : G.graph.Adj (sym2NatEquiv e).1 ((sym2NatEquiv e).1 + (sym2NatEquiv e).2) := by
          rw [← sym2NatEquiv_eta e, G.edgeSet_toGraph, SimpleGraph.mem_edgeSet] at he; exact he
        max ((delSG G ∅).edist ⟨v₀, hv₀_del⟩ ⟨_, mem_delVerts.mpr (G.mem_of_adj hadj).1⟩).toNat
          ((delSG G ∅).edist ⟨v₀, hv₀_del⟩ ⟨_, mem_delVerts.mpr (G.mem_of_adj hadj).2⟩).toNat
      else 0
    let r₀ := max 1 ((E ∪ W).sup rad)
    have hr₀_ne : r₀ ≠ 0 := by omega
    have hmem_ball_r₀ : ∀ e ∈ E ∪ W, e ∈ E(G.toGraph) → e ∈ inducedBallEdges G v₀ r₀ := by
      intro e heEW heG
      have hadj : G.graph.Adj (sym2NatEquiv e).1 ((sym2NatEquiv e).1 + (sym2NatEquiv e).2) := by
        rw [← sym2NatEquiv_eta e, G.edgeSet_toGraph, SimpleGraph.mem_edgeSet] at heG; exact heG
      let u₁ : DelV G ∅ := ⟨(sym2NatEquiv e).1, mem_delVerts.mpr (G.mem_of_adj hadj).1⟩
      let u₂ : DelV G ∅ :=
        ⟨(sym2NatEquiv e).1 + (sym2NatEquiv e).2, mem_delVerts.mpr (G.mem_of_adj hadj).2⟩
      have hv₀_V : v₀ ∈ V(G.toGraph) := by rwa [G.vertexSet_toGraph]
      have hreach1 : (delSG G ∅).Reachable ⟨v₀, hv₀_del⟩ u₁ := delSG_reachable_iff.mpr <| by
        rw [Graph.deleteEdges_empty]
        exact hconn.reachable hv₀_V (by rw [G.vertexSet_toGraph]; exact (G.mem_of_adj hadj).1)
      have hreach2 : (delSG G ∅).Reachable ⟨v₀, hv₀_del⟩ u₂ := delSG_reachable_iff.mpr <| by
        rw [Graph.deleteEdges_empty]
        exact hconn.reachable hv₀_V (by rw [G.vertexSet_toGraph]; exact (G.mem_of_adj hadj).2)
      have hrad_le : rad e ≤ r₀ := (Finset.le_sup heEW).trans (le_max_right _ _)
      have hd1 : (delSG G ∅).edist ⟨v₀, hv₀_del⟩ u₁ ≤ r₀ := by
        rw [← ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr hreach1)]
        have hle1 : ((delSG G ∅).edist ⟨v₀, hv₀_del⟩ u₁).toNat ≤ rad e := by
          dsimp only [rad]; split_ifs; exact le_max_left _ _
        exact_mod_cast hle1.trans hrad_le
      have hd2 : (delSG G ∅).edist ⟨v₀, hv₀_del⟩ u₂ ≤ r₀ := by
        rw [← ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr hreach2)]
        have hle2 : ((delSG G ∅).edist ⟨v₀, hv₀_del⟩ u₂).toNat ≤ rad e := by
          dsimp only [rad]; split_ifs; exact le_max_right _ _
        exact_mod_cast hle2.trans hrad_le
      exact mem_inducedBallEdges_iff.mpr ⟨hv₀_del, u₁, u₂, hd1, hd2, hadj,
        (sym2NatEquiv_eta e).symm⟩
    let U₀ := inducedBallEdges G v₀ r₀
    have hU₀_fin : U₀.Finite := by
      rw [show U₀ = inducedBallEdges G v₀ r₀ from rfl, ← ballEdges_eq_inducedBallEdges hc hv₀G r₀]
      exact ballEdges_finite hloc v₀ r₀
    let U₀_fin : Sym2NatFinset := hU₀_fin.toFinset
    have hW_sub_U₀ : (W : Set (Sym2 ℕ)) ⊆ U₀ := fun e he ↦
      hmem_ball_r₀ e (Finset.mem_union_right _ he) (hW_props.1 he)
    obtain ⟨n₀, hn₀⟩ := exists_compApprox_eq_comp hconn hloc U₀_fin
    have hca0 : compApprox G n₀ U₀_fin = k := (hn₀ n₀ le_rfl).trans
      (comp_eq_of_sepmax_subset hconn hW hk (hU₀_fin.coe_toFinset ▸ hW_sub_U₀) U₀_fin.finite_toSet)
    let U₁ := inducedBallEdges G v₀ (r₀ + n₀)
    have hU₁_fin : U₁.Finite := by
      rw [show U₁ = inducedBallEdges G v₀ (r₀ + n₀) from rfl,
        ← ballEdges_eq_inducedBallEdges hc hv₀G (r₀ + n₀)]
      exact ballEdges_finite hloc v₀ (r₀ + n₀)
    let U₁_fin : Sym2NatFinset := hU₁_fin.toFinset
    have hU₀_sub_U₁ : U₀ ⊆ U₁ := inducedBallEdges_mono G v₀ (Nat.le_add_right r₀ n₀)
    obtain ⟨k₀, hk₀'⟩ := exists_compApprox_eq_comp hconn hloc U₁_fin
    have hca1_comp : compApprox G k₀ U₁_fin = G.comp U₁_fin := hk₀' k₀ le_rfl
    have hca1 : compApprox G k₀ U₁_fin = k := hca1_comp.trans
      (comp_eq_of_sepmax_subset hconn hW hk
        (hU₁_fin.coe_toFinset ▸ hW_sub_U₀.trans hU₀_sub_U₁) U₁_fin.finite_toSet)
    let U := U₁ ∪ finiteCompEdgeSet G U₁
    have hU_fin : U.Finite := finite_union_finiteCompEdgeSet hconn hU₁_fin
    let _ : (delSG G ∅).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc ∅ u).fintype
    let _ : (delSG G (U₀ ∩ E(G.toGraph))).LocallyFinite :=
      fun u ↦ (delSG_finite_neighborSet hloc (U₀ ∩ E(G.toGraph)) u).fintype
    let _ : (delSG G (U₁ ∩ E(G.toGraph))).LocallyFinite :=
      fun u ↦ (delSG_finite_neighborSet hloc (U₁ ∩ E(G.toGraph)) u).fintype
    let R_big := max (r₀ + n₀) (max (n₀ + 1) (k₀ + 1))
    let V_cov : Set ℕ :=
      (Subtype.val '' (delSG G ∅).metricBall ⟨v₀, hv₀_del⟩ R_big) ∪
      (⋃ v ∈ incidentVerts G U₀, ⋃ (hv : v ∈ DelV G (U₀ ∩ E(G.toGraph))),
        Subtype.val '' (delSG G (U₀ ∩ E(G.toGraph))).metricBall ⟨v, hv⟩ (n₀ + 1)) ∪
      (⋃ v ∈ incidentVerts G U₁, ⋃ (hv : v ∈ DelV G (U₁ ∩ E(G.toGraph))),
        Subtype.val '' (delSG G (U₁ ∩ E(G.toGraph))).metricBall ⟨v, hv⟩ (k₀ + 1)) ∪
      incidentVerts G U
    have hV_cov : V_cov.Finite :=
      ((((delSG G ∅).finite_metricBall _ _).image _).union
        ((finite_incidentVerts hU₀_fin).biUnion fun _ _ ↦ Set.finite_iUnion fun hv ↦
          ((delSG G _).finite_metricBall ⟨_, hv⟩ _).image _)).union
        ((finite_incidentVerts hU₁_fin).biUnion fun _ _ ↦ Set.finite_iUnion fun hv ↦
          ((delSG G _).finite_metricBall ⟨_, hv⟩ _).image _) |>.union
        (finite_incidentVerts hU_fin)
    let E_cov : Sym2NatFinset := E ∪ W ∪ U₀_fin ∪ U₁_fin
    obtain ⟨B, fuel, hcr, hcov, hEB⟩ := exists_codeReady_covering hc V_cov hV_cov E_cov
    have hv₀_in_Vcov : v₀ ∈ V_cov := .inl (.inl (.inl
      ⟨⟨v₀, hv₀_del⟩, (delSG G ∅).self_mem_metricBall _ _, rfl⟩))
    obtain ⟨eL, heL⟩ := tryFilterEdges_ready hcr fun e he ↦
      hEB e (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ he)))
    obtain ⟨wL, hwL⟩ := tryFilterEdges_ready hcr fun e he ↦
      hEB e (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ he)))
    have hnb0 : ∀ u : DelV G ∅, (delSG G ∅).edist ⟨v₀, hv₀_del⟩ u ≤ r₀ →
        ∃ ws, tryNeighbors (c, fuel) u.1 = some ws := by
      intro u hu
      have hu_cov : u.1 ∈ V_cov := .inl (.inl (.inl ⟨u, (delSG G ∅).mem_metricBall_iff.mpr
        (hu.trans (by exact_mod_cast (Nat.le_add_right r₀ n₀).trans (le_max_left _ _))), rfl⟩))
      exact tryNeighbors_ready hc hcr (hcov u.1 hu_cov).1 (hcov u.1 hu_cov).2
    obtain ⟨b₀, hb0⟩ := tryInducedBallEdges_ready hc hv₀G hnb0
    have hb0_iff : ∀ e, e ∈ b₀ ↔ e ∈ U₀ := fun e ↦ by
      rw [(tryInducedBallEdges_eq_some hc hv₀G hb0).2 e, ballEdges_eq_inducedBallEdges hc hv₀G r₀]
    have hb0_fin_eq : b₀.toFinset = U₀_fin := by
      ext e; simp [U₀_fin, hU₀_fin.mem_toFinset, hb0_iff]
    have hb0_coe : (b₀.toFinset : Set (Sym2 ℕ)) = U₀ := by
      rw [hb0_fin_eq]; exact hU₀_fin.coe_toFinset
    have hb0_ne : b₀ ≠ [] := by
      intro hemp
      have hs1 : s(v₀, w₀) ∈ U₀ := mem_inducedBallEdges_iff.mpr
        ⟨hv₀_del, ⟨v₀, hv₀_del⟩, ⟨w₀, mem_delVerts.mpr (G.mem_of_adj hw₀).2⟩,
        by simp, ((delSG G ∅).edist_le (delSG_adj.mpr ⟨hw₀, Set.notMem_empty _⟩).toWalk).trans
          (by exact_mod_cast (le_max_left 1 ((E ∪ W).sup rad) : 1 ≤ r₀)), hw₀, rfl⟩
      simpa [hemp] using (hb0_iff s(v₀, w₀)).mpr hs1
    have hsub_eL : edgeListSubsetBool eL b₀ = true := edgeListSubsetBool_eq_true.mpr fun e he ↦ by
      obtain ⟨heE, heG⟩ := (tryFilterEdges_eq_some hc heL e).mp he
      exact (hb0_iff e).mpr (hmem_ball_r₀ e (Finset.mem_union_left _ heE) heG)
    have hsub_wL : edgeListSubsetBool wL b₀ = true := edgeListSubsetBool_eq_true.mpr fun e he ↦ by
      obtain ⟨heW, heG⟩ := (tryFilterEdges_eq_some hc hwL e).mp he
      exact (hb0_iff e).mpr (hmem_ball_r₀ e (Finset.mem_union_right _ heW) heG)
    obtain ⟨eL0, heL0⟩ := tryFilterEdges_ready (E := b₀.toFinset) hcr fun e he ↦
      hEB e (Finset.mem_union_left _ (Finset.mem_union_right _ (hb0_fin_eq ▸ he)))
    obtain ⟨c₀, hc0'⟩ := tryCompApproxList_ready hc hV hcr (tryFilterEdges_eq_some hc heL0)
      (hcov v₀ hv₀_in_Vcov).1
      (fun u hu ↦ hcov u.1 (.inl (.inl (.inl ⟨u, (delSG G ∅).mem_metricBall_iff.mpr
        (hu.trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))), rfl⟩))))
      (fun v hv u hu ↦ by
        have hv' : v ∈ incidentVerts G U₀ := hb0_coe ▸ hv
        have hu' : u.1 ∈ DelV G (U₀ ∩ E(G.toGraph)) := mem_delVerts.mpr (mem_delVerts.mp u.2)
        have hEq : (b₀.toFinset : Set (Sym2 ℕ)) ∩ E(G.toGraph) = U₀ ∩ E(G.toGraph) := by
          rw [hb0_coe]
        have hed : (delSG G (U₀ ∩ E(G.toGraph))).edist
            ⟨v, mem_delVerts.mpr (incidentVerts_subset_verts hv')⟩ ⟨u.1, hu'⟩ ≤ n₀ + 1 :=
          (delSG_edist_eq_of_eq hEq _ u.2 _ hu').symm.trans_le hu
        exact hcov u.1 (.inl (.inl (.inr (mem_biUnion hv'
          (mem_iUnion.mpr ⟨_, ⟨⟨u.1, hu'⟩, hed, rfl⟩⟩))))))
    have hc0 : tryCompApprox (c, b₀.toFinset, n₀) fuel = some c₀ := by
      rw [tryCompApprox_def, heL0, Option.bind_some, hc0']
    have hc0_eq : c₀ = k := (tryCompApprox_eq_some hc hc0).trans (hb0_fin_eq ▸ hca0)
    have hnb1 : ∀ u : DelV G ∅, (delSG G ∅).edist ⟨v₀, hv₀_del⟩ u ≤ r₀ + n₀ →
        ∃ ws, tryNeighbors (c, fuel) u.1 = some ws := by
      intro u hu
      have hu_cov : u.1 ∈ V_cov := .inl (.inl (.inl ⟨u, (delSG G ∅).mem_metricBall_iff.mpr
        (hu.trans (by exact_mod_cast le_max_left _ _)), rfl⟩))
      exact tryNeighbors_ready hc hcr (hcov u.1 hu_cov).1 (hcov u.1 hu_cov).2
    obtain ⟨b₁, hb1⟩ := tryInducedBallEdges_ready hc hv₀G hnb1
    have hb1_iff : ∀ e, e ∈ b₁ ↔ e ∈ U₁ := fun e ↦ by
      rw [(tryInducedBallEdges_eq_some hc hv₀G hb1).2 e,
        ballEdges_eq_inducedBallEdges hc hv₀G (r₀ + n₀)]
    have hb1_fin_eq : b₁.toFinset = U₁_fin := by
      ext e; simp [U₁_fin, hU₁_fin.mem_toFinset, hb1_iff]
    have hb1_coe : (b₁.toFinset : Set (Sym2 ℕ)) = U₁ := by
      rw [hb1_fin_eq]; exact hU₁_fin.coe_toFinset
    obtain ⟨eL1, heL1⟩ := tryFilterEdges_ready (E := b₁.toFinset) hcr fun e he ↦
      hEB e (Finset.mem_union_right _ (hb1_fin_eq ▸ he))
    obtain ⟨c₁, hc1'⟩ := tryCompApproxList_ready hc hV hcr (tryFilterEdges_eq_some hc heL1)
      (hcov v₀ hv₀_in_Vcov).1
      (fun u hu ↦ hcov u.1 (.inl (.inl (.inl ⟨u, (delSG G ∅).mem_metricBall_iff.mpr
        (hu.trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))), rfl⟩))))
      (fun v hv u hu ↦ by
        have hv' : v ∈ incidentVerts G U₁ := hb1_coe ▸ hv
        have hu' : u.1 ∈ DelV G (U₁ ∩ E(G.toGraph)) := mem_delVerts.mpr (mem_delVerts.mp u.2)
        have hEq : (b₁.toFinset : Set (Sym2 ℕ)) ∩ E(G.toGraph) = U₁ ∩ E(G.toGraph) := by
          rw [hb1_coe]
        have hed : (delSG G (U₁ ∩ E(G.toGraph))).edist
            ⟨v, mem_delVerts.mpr (incidentVerts_subset_verts hv')⟩ ⟨u.1, hu'⟩ ≤ k₀ + 1 :=
          (delSG_edist_eq_of_eq hEq _ u.2 _ hu').symm.trans_le hu
        exact hcov u.1 (.inl (.inr (mem_biUnion hv'
          (mem_iUnion.mpr ⟨_, ⟨⟨u.1, hu'⟩, hed, rfl⟩⟩)))))
    have hc1 : tryCompApprox (c, b₁.toFinset, k₀) fuel = some c₁ := by
      rw [tryCompApprox_def, heL1, Option.bind_some, hc1']
    have hc1_eq : c₁ = k := (tryCompApprox_eq_some hc hc1).trans (hb1_fin_eq ▸ hca1)
    have hU₁_sub_G : U₁ ⊆ E(G.toGraph) := inducedBallEdges_subset_edgeSet G v₀ (r₀ + n₀)
    have hb1_inter : ∀ e, e ∈ b₁ ↔ e ∈ U₁ ∩ E(G.toGraph) := fun e ↦ by
      rw [Set.inter_eq_left.mpr hU₁_sub_G]; exact hb1_iff e
    obtain ⟨all, hall⟩ := tryBallStableList_ready hc hb1_inter (vs :=
      incidentVertsList b₁) fun v hv ↦ by
      have hvI : v ∈ incidentVerts G U₁ := (incidentVertsList_iff hb1_inter v).mp hv
      refine ⟨incidentVerts_subset_verts hvI, fun u hu ↦ ?_⟩
      have hu_cov : u.1 ∈ V_cov :=
        .inl (.inr (mem_biUnion hvI (mem_iUnion.mpr ⟨_, ⟨u, hu, rfl⟩⟩)))
      exact tryNeighbors_ready hc hcr (hcov u.1 hu_cov).1 (hcov u.1 hu_cov).2
    have hU₁_ne : (U₁ ∩ E(G.toGraph)).Nonempty := by
      obtain ⟨e₁, he₁⟩ := List.exists_mem_of_ne_nil b₀ hb0_ne
      have he₁' : e₁ ∈ U₀ := (hb0_iff e₁).mp he₁
      exact ⟨e₁, hU₀_sub_U₁ he₁', hU₁_sub_G (hU₀_sub_U₁ he₁')⟩
    let uF := all.flatMap fun rec ↦ if rec.2.1 then rec.2.2 else []
    let uL := listDedup (b₁ ++ uF)
    have huL_iff : ∀ e, e ∈ uL ↔ e ∈ U ∩ E(G.toGraph) :=
      uL_iff_mem_union_finiteCompEdgeSet hc hconn hloc hb1_coe hU₁_sub_G hU₁_ne hb1_iff
        (hb1_fin_eq.symm ▸ hca1_comp) hall
    obtain ⟨bdryRaw, hbdry⟩ := isSome_listFlatMapOpt (f := fun (q' : CS × List (Sym2 ℕ)) (v : ℕ) ↦
      (tryNeighbors q'.1 v).map fun ws ↦
        if ws.any (fun w ↦ !decide (s(v, w) ∈ q'.2)) then [v] else [])
      (a := ((c, fuel), uL)) (l := incidentVertsList uL) fun v hv ↦ by
        have hvU : v ∈ incidentVerts G U := (incidentVertsList_iff huL_iff v).mp hv
        obtain ⟨ws, hws⟩ := tryNeighbors_ready hc hcr
          (hcov v (.inr hvU)).1 (hcov v (.inr hvU)).2
        exact ⟨if ws.any (fun w ↦ !decide (s(v, w) ∈ uL)) then [v] else [], by rw [hws]; rfl⟩
    let s := Nat.pair r₀ (Nat.pair n₀ (Nat.pair k₀ fuel))
    have hmin : tryMinVert (c, fuel) = some v₀ := tryMinVert_ready hc hcr hV (hcov v₀ hv₀_in_Vcov).1
    have hsub_false :
        (b₀ = [] || !(edgeListSubsetBool eL b₀ && edgeListSubsetBool wL b₀)) = false := by
      simp [hb0_ne, hsub_eL, hsub_wL]
    refine ⟨s, countClasses (fun es u v ↦ listEdgeReachBool es u v)
      (uL.filter fun e ↦ !decide (e ∈ eL)) (listDedup bdryRaw), ?_⟩
    rw [tryMagicComp_def]
    simp only [hk0, ↓reduceIte, s, Nat.unpair_pair, hr₀_ne, hmin, Option.bind_some, heL, hwL,
      hb0, hsub_false, Bool.false_eq_true, hc0, hc0_eq, ne_eq, not_true_eq_false, hb1, hc1,
      hc1_eq, hall]
    rw [show listDedup (b₁ ++ List.flatMap (fun rec ↦ if rec.2.1 = true then rec.2.2 else []) all) =
      uL from rfl, hbdry, Option.map_some]

/-- Uniform evaluation of `magicCompCode` on any connected realized `SubNatSimpleGraph` with
finitely many ends (Theorem 3.5). -/
theorem magicCompCode_eq {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hconn : G.toGraph.Connected) {W : Sym2NatFinset}
    (hW : (W : Set (Sym2 ℕ)) ∈ G.sepmax) {k : ℕ} (hk : (k : ℕ∞) = G.ends)
    (E : Sym2NatFinset) :
    magicCompCode (c, W, k, E) = Part.some (G.comp (E : Set (Sym2 ℕ))) := by
  rw [magicCompCode_def]
  exact rfindOpt_eq_some_of (exists_tryMagicComp_eq_some hc hconn hW hk E) fun s b hb ↦
    tryMagicComp_sound hc hconn hW hk E s b hb

end MagicCompSoundness

/-! ### 2. Main Computability and Decidability Results (Theorem 3.5 & Corollary 3.6) -/

section MainResults

/-- For every connected highly computable `SubNatSimpleGraph` `G` with finitely many ends, the
function `E ↦ G.comp E` is computable (Theorem 3.5). -/
theorem computable_comp_of_finite_ends {G : SubNatSimpleGraph} (hG : IsHighlyComputable G)
    (hconn : G.toGraph.Connected) (hends : G.ends < ⊤) :
    Computable (fun E : Sym2NatFinset ↦ G.comp (E : Set (Sym2 ℕ))) := by
  obtain ⟨c, hc⟩ := hG.exists_realizesCode
  obtain ⟨W, hW⟩ := exists_mem_sepmax_of_ends_lt_top hconn hends
  have hWfin : W.Finite := (Graph.mem_sepmaxSet_iff.mp (G.sepmax_def ▸ hW)).2.1
  let Wf : Sym2NatFinset := hWfin.toFinset
  have hWf : (Wf : Set (Sym2 ℕ)) ∈ G.sepmax := by
    simpa [Wf, hWfin.coe_toFinset] using hW
  let k : ℕ := G.ends.toNat
  have hk : (k : ℕ∞) = G.ends := ENat.natCast_toNat hends.ne
  exact (partrec_magicCompCode.comp ((Computable.const c).pair ((Computable.const Wf).pair
    ((Computable.const k).pair Computable.id)))).of_eq fun E ↦
      magicCompCode_eq hc hconn hWf hk E

/-- For every connected highly computable `SubNatSimpleGraph` `G` with finitely many ends, the
separation predicate `(E : Set (Sym2 ℕ)) ∈ G.sep` is computable (Corollary 3.6, part 1). -/
theorem computablePred_sep_of_finite_ends {G : SubNatSimpleGraph} (hG : IsHighlyComputable G)
    (hconn : G.toGraph.Connected) (hends : G.ends < ⊤) :
    ComputablePred (fun E : Sym2NatFinset ↦ (E : Set (Sym2 ℕ)) ∈ G.sep) :=
  computablePred_sep_of_computable_comp hconn ((isHighlyComputable_def G).mp hG).1
    (computable_comp_of_finite_ends hG hconn hends)

/-- For every connected highly computable `SubNatSimpleGraph` `G` with finitely many ends, the
maximum-separation predicate `(E : Set (Sym2 ℕ)) ∈ G.sepmax` is computable (Corollary 3.6,
part 2). -/
theorem computablePred_sepmax_of_finite_ends {G : SubNatSimpleGraph}
    (hG : IsHighlyComputable G) (hconn : G.toGraph.Connected) (hends : G.ends < ⊤) :
    ComputablePred (fun E : Sym2NatFinset ↦ (E : Set (Sym2 ℕ)) ∈ G.sepmax) :=
  computablePred_sepmax_of_computable_comp hconn ((isHighlyComputable_def G).mp hG).1 hends
    (computable_comp_of_finite_ends hG hconn hends)

end MainResults

end Papers.arxiv_2409_03113
