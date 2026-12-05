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

public import Papers.arxiv_2409_03113.SeparationFixedDefs

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import TauCeti.Computability.Enumeration.Code

/-!
# Soundness and Totality of Bounded Graph Evaluation and `compApproxCode`

Proves step-bounded evaluation soundness and readiness for all bounded simple-graph queries in
`SeparationFixedDefs`, yielding `compApproxCode_eq` on all connected realizations under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence & errata

`main.tex`: Section 3.1 (`\label{prop:comp-is-upper-computable}`,
L242–L256). Errata: None.
-/

public section

open Encodable Denumerable Set
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

section EvalSoundness

theorem rfindOpt_eq_some_of {α : Type*} {f : ℕ → Option α} {a : α}
    (hex : ∃ s b, f s = some b) (hsound : ∀ s b, f s = some b → b = a) :
    Nat.rfindOpt f = Part.some a := by
  have hd : (Nat.rfindOpt f).Dom := let ⟨s, b, hb⟩ := hex; Nat.rfindOpt_dom.mpr ⟨s, b, hb⟩
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec (Part.get_mem hd)
  rw [← Part.some_get hd, hsound s' _ hs']

theorem tryEdge_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph} (hc : RealizesCode c G)
    {s u v : ℕ} {b : Bool} (h : tryEdge (c, s) u v = some b) : b = true ↔ G.graph.Adj u v := by
  rw [tryEdge_def] at h; obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨y₀, hy₀, hiff⟩ := ((realizesCode_def c G).mp hc).2.1 u v
  rw [Part.mem_unique (Nat.Partrec.Code.evaln_sound hy) hy₀, decide_eq_true_eq, hiff]

theorem tryVert_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph} (hc : RealizesCode c G)
    {s v : ℕ} {b : Bool} (h : tryVert (c, s) v = some b) : b = true ↔ v ∈ G.verts := by
  rw [tryVert_def] at h; obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨y₀, hy₀, hiff⟩ := ((realizesCode_def c G).mp hc).1 v
  rw [Part.mem_unique (Nat.Partrec.Code.evaln_sound hy) hy₀, decide_eq_true_eq, hiff]

theorem tryMinVert_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s v₀ : ℕ} (h : tryMinVert (c, s) = some v₀) :
    v₀ = sInf G.verts ∧ G.verts.Nonempty := by
  rw [tryMinVert_def] at h; obtain ⟨v, hv, hite⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at hite with hlt; obtain rfl := Option.some.inj hite
  have hm := List.mem_of_mem_head? hv; rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
  have hvG : v ∈ G.verts := (tryVert_eq_some hc hm.2).mp rfl
  refine ⟨le_antisymm (le_csInf ⟨v, hvG⟩ fun u hu ↦ ?_) (Nat.sInf_le hvG), ⟨v, hvG⟩⟩
  by_contra hlt'; exact absurd ((tryVert_eq_some hc (hlt u (not_le.mp hlt'))).mpr hu) (by simp)

theorem finite_adjSet {G : SubNatSimpleGraph}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) (v : ℕ) :
    {w : ℕ | G.graph.Adj v w}.Finite ∧
      (v ∈ G.verts → {w : ℕ | G.graph.Adj v w}.ncard = G.toGraph.degree v) := by
  by_cases hv : v ∈ G.verts
  · let f : {w : ℕ // G.graph.Adj v w} → G.toGraph.incidenceSet v := fun w ↦
      ⟨s(v, w.1), w.1, (G.toGraph_isLink).mpr ⟨hv, (G.mem_of_adj w.2).2, w.2, rfl⟩⟩
    have hbij : Function.Bijective f := ⟨fun _ w₂ heq ↦ Subtype.ext (by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨h, _⟩
      exacts [h, False.elim ((G.graph.ne_of_adj w₂.2) h)]), fun ⟨_, w, hw⟩ ↦ by
        obtain ⟨_, _, hvw', rfl⟩ := (G.toGraph_isLink).mp hw; exact ⟨⟨w, hvw'⟩, rfl⟩⟩
    have _ : Finite {w : ℕ // G.graph.Adj v w} :=
      @Finite.of_injective _ _ (hloc v (G.vertexSet_toGraph ▸ hv)).to_subtype f hbij.1
    have : G.toGraph.Loopless :=
      ⟨fun _ _ h ↦ G.graph.ne_of_adj ((G.toGraph_isLink).mp h).2.2.1 rfl⟩
    refine ⟨Set.toFinite _, fun _ ↦ ?_⟩
    simp only [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective f hbij)
  · exact ⟨(Set.finite_empty.subset fun w (h : G.graph.Adj v w) ↦
      False.elim (hv (G.mem_of_adj h).1)), fun h ↦ absurd h hv⟩

theorem delSG_finite_neighborSet {G : SubNatSimpleGraph}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) (E : Set (Sym2 ℕ))
    (u : DelV G E) : ((delSG G E).neighborSet u).Finite :=
  ((finite_adjSet hloc u.1).1.preimage Subtype.val_injective.injOn).subset
    fun _ h ↦ (delSG_adj.mp h).1

theorem tryNeighbors_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s v : ℕ} {ws : List ℕ} (h : tryNeighbors (c, s) v = some ws) :
    ws.Nodup ∧ ∀ w, w ∈ ws ↔ G.graph.Adj v w := by
  obtain ⟨_, _, hdeg, hloc⟩ := (realizesCode_def c G).mp hc
  rw [tryNeighbors_def] at h; obtain ⟨d, hd, hite⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hite; split_ifs at hite with hlen; obtain rfl := Option.some.inj hite
  have hd_eq := Part.mem_unique (Nat.Partrec.Code.evaln_sound hd) (hdeg v)
  have hnd : ((List.range s).filter fun w ↦ decide (tryEdge (c, s) v w = some true)).Nodup :=
    List.nodup_range.filter _
  have hadj : ∀ w ∈ (List.range s).filter fun w ↦ decide (tryEdge (c, s) v w = some true),
      G.graph.Adj v w := fun w hw ↦
    (tryEdge_eq_some hc (decide_eq_true_eq.mp (List.mem_filter.mp hw).2)).mp rfl
  refine ⟨hnd, fun w ↦ ⟨hadj w, fun hvw ↦ ?_⟩⟩; have ⟨hfin, hcard⟩ := finite_adjSet hloc v
  have hsub : ((List.range s).filter fun w ↦ decide (tryEdge (c, s) v w = some true)).toFinset ⊆
      hfin.toFinset := fun x hx ↦ hfin.mem_toFinset.mpr (hadj x (List.mem_toFinset.mp hx))
  have hle : hfin.toFinset.card ≤ ((List.range s).filter fun w ↦
      decide (tryEdge (c, s) v w = some true)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, hlen, hd_eq, ← hcard (G.mem_of_adj hvw).1,
      Set.ncard_eq_toFinset_card _ hfin]
  exact List.mem_toFinset.mp ((Finset.eq_of_subset_of_card_le hsub hle) ▸ hfin.mem_toFinset.mpr hvw)

/-- Step-bound readiness predicate certifying all `evaln` queries `< B` halt by step `s`. -/
def CodeReady (c : NatGraphCode) (s B : ℕ) : Prop :=
  B ≤ s ∧ (∀ v < B, (Nat.Partrec.Code.evaln s (Nat.Partrec.Code.ofNatCode c.vCode) v).isSome) ∧
  (∀ v < B, (Nat.Partrec.Code.evaln s (Nat.Partrec.Code.ofNatCode c.degCode) v).isSome) ∧
  (∀ u < B, ∀ v < B,
    (Nat.Partrec.Code.evaln s (Nat.Partrec.Code.ofNatCode c.eCode) (Nat.pair u v)).isSome)

theorem evaln_exists_bound (c : Nat.Partrec.Code) (S : Finset ℕ)
    (h : ∀ x ∈ S, (c.eval x).Dom) : ∃ s, ∀ x ∈ S, (Nat.Partrec.Code.evaln s c x).isSome := by
  classical
  choose f hf using fun x hx ↦ Nat.Partrec.Code.evaln_complete.mp (Part.get_mem (h x hx))
  exact ⟨S.attach.sup fun x ↦ f x.1 x.2, fun x hx ↦ Option.isSome_iff_exists.mpr
    ⟨_, Nat.Partrec.Code.evaln_mono (Finset.le_sup (Finset.mem_attach S ⟨x, hx⟩)) (hf x hx)⟩⟩

theorem tryFilterEdges_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s : ℕ} {E : Sym2NatFinset} {eL : List (Sym2 ℕ)}
    (h : tryFilterEdges (c, s) E = some eL) :
    ∀ e, e ∈ eL ↔ e ∈ (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) := by
  rw [tryFilterEdges_def] at h; obtain ⟨hall, hmem⟩ := mem_listFlatMapOpt h; intro e
  refine ⟨fun he ↦ ?_, fun ⟨hE, hG⟩ ↦ ?_⟩
  · obtain ⟨_, hx, _, hzs, hez⟩ := (hmem e).mp he
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hzs; cases b
    · simp at hez
    · simp only [↓reduceIte, List.mem_singleton] at hez; subst hez
      refine ⟨mem_finsetToList.mp hx, ?_⟩
      rw [← sym2NatEquiv_eta e, G.edgeSet_toGraph, SimpleGraph.mem_edgeSet]
      exact (tryEdge_eq_some hc hb).mp rfl
  · obtain ⟨_, hzs⟩ := hall e (mem_finsetToList.mpr hE)
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hzs
    have hbt : b = true := (tryEdge_eq_some hc hb).mpr
      (by rw [← SimpleGraph.mem_edgeSet, ← G.edgeSet_toGraph, sym2NatEquiv_eta e]; exact hG)
    subst hbt; exact (hmem e).mpr ⟨e, mem_finsetToList.mpr hE, [e],
      Option.map_eq_some_iff.mpr ⟨true, hb, rfl⟩, List.mem_singleton.mpr rfl⟩

theorem tryBfsVerts_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s v₀ k : ℕ} (hv₀ : v₀ ∈ G.verts) {eL : List (Sym2 ℕ)}
    {F : Set (Sym2 ℕ)} (hE : ∀ e, e ∈ eL ↔ e ∈ F) {vs : List ℕ}
    (h : tryBfsVerts ((c, s), eL) v₀ k = some vs) : ∀ u, u ∈ vs ↔
      ∃ hu : u ∈ DelV G F, (delSG G F).edist ⟨v₀, mem_delVerts.mpr hv₀⟩ ⟨u, hu⟩ ≤ k := by
  induction k generalizing vs with
  | zero =>
    rw [tryBfsVerts_zero] at h; obtain rfl := Option.some.inj h; intro u; rw [List.mem_singleton]
    exact ⟨fun h ↦ h.symm ▸ ⟨mem_delVerts.mpr hv₀, by simp⟩, fun ⟨_, h⟩ ↦ by
      simp only [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff,
        Subtype.mk.injEq] at h; exact h.symm⟩
  | succ k ih =>
    rw [tryBfsVerts_succ] at h; obtain ⟨vis, hvis, hstep⟩ := Option.bind_eq_some_iff.mp h
    rw [tryBfsStep_def] at hstep; obtain ⟨newVs, hfm, rfl⟩ := Option.map_eq_some_iff.mp hstep
    obtain ⟨hall, hfm_mem⟩ := mem_listFlatMapOpt hfm; intro u
    rw [(listDedup_props _).2, List.mem_append, ih hvis u]
    refine ⟨fun hu ↦ hu.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (by exact_mod_cast Nat.le_succ k)⟩)
      fun hn ↦ ?_, fun ⟨hu, hle⟩ ↦ ?_⟩
    · obtain ⟨x, hxvis, _, hzs, huz⟩ := (hfm_mem u).mp hn
      obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.mp hzs
      rw [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at huz
      have hadj := (tryNeighbors_eq_some hc hws).2 u |>.mp huz.1
      obtain ⟨hx, hxk⟩ := (ih hvis x).mp hxvis
      have hF : (delSG G F).Adj ⟨x, hx⟩ ⟨u, mem_delVerts.mpr (G.mem_of_adj hadj).2⟩ :=
        delSG_adj.mpr ⟨hadj, fun hf ↦ huz.2 ((hE s(x, u)).mpr hf)⟩
      exact ⟨_, ((delSG G F).edist_triangle (v := ⟨x, hx⟩)).trans
        ((add_le_add hxk ((delSG G F).edist_le hF.toWalk)).trans_eq (by norm_cast))⟩
    · obtain ⟨p, hp⟩ := (delSG G F).exists_walk_of_edist_ne_top
        (lt_of_le_of_lt hle (ENat.natCast_lt_top _)).ne
      have hplen : p.length ≤ k + 1 := by exact_mod_cast hp.symm ▸ hle
      rcases Nat.le_or_eq_of_le_succ hplen with hk | _
      · exact .inl ⟨hu, ((delSG G F).edist_le p).trans (by exact_mod_cast hk)⟩
      · obtain ⟨x, q₁, q₂, hq1, hq2⟩ := exists_split_walk p (k := k) (by omega)
        cases q₂ with | nil => simp at hq2; omega | @cons _ _ _ hadj q₂' =>
          have hq20 : q₂'.length = 0 := by simp only [SimpleGraph.Walk.length_cons] at hq2; omega
          have hadj' := (SimpleGraph.Walk.eq_of_length_eq_zero hq20) ▸ hadj
          have hxvis : x.1 ∈ vis := (ih hvis x.1).mpr
            ⟨x.2, ((delSG G F).edist_le q₁).trans (by exact_mod_cast hq1.le)⟩
          obtain ⟨_, hzs⟩ := hall x.1 hxvis
          obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.mp hzs
          exact .inr ((hfm_mem u).mpr ⟨x.1, hxvis, _, Option.map_eq_some_iff.mpr ⟨ws, hws, rfl⟩,
            List.mem_filter.mpr ⟨(tryNeighbors_eq_some hc hws).2 u |>.mpr (delSG_adj.mp hadj').1,
              by simpa [hE] using (delSG_adj.mp hadj').2⟩⟩)

theorem tryIncidentEdgesBy_eq_some {α : Type*} {pred : α → ℕ → ℕ → Bool}
    {c : NatGraphCode} {G : SubNatSimpleGraph} (hc : RealizesCode c G) {s : ℕ} {a : α}
    {verts : List ℕ} {out : List (Sym2 ℕ)}
    (h : tryIncidentEdgesBy pred ((c, s), a) verts = some out) : out.Nodup ∧ ∀ e, e ∈ out ↔
      ∃ u ∈ verts, ∃ w, G.graph.Adj u w ∧ pred a u w = true ∧ e = s(u, w) := by
  rw [tryIncidentEdgesBy_def] at h; obtain ⟨raw, hraw, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hall, hmem⟩ := mem_listFlatMapOpt hraw
  refine ⟨(listDedup_props raw).1, fun e ↦ ?_⟩; rw [(listDedup_props raw).2]; constructor
  · intro he; obtain ⟨u, hu, _, hzs, hez⟩ := (hmem e).mp he
    obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.mp hzs
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hez; rw [List.mem_filter] at hw
    exact ⟨u, hu, w, (tryNeighbors_eq_some hc hws).2 w |>.mp hw.1, hw.2, rfl⟩
  · rintro ⟨u, hu, w, hadj, hp, rfl⟩; obtain ⟨_, hzs⟩ := hall u hu
    obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.mp hzs
    exact (hmem _).mpr ⟨u, hu, _, Option.map_eq_some_iff.mpr ⟨ws, hws, rfl⟩, List.mem_map.mpr
      ⟨w, List.mem_filter.mpr ⟨(tryNeighbors_eq_some hc hws).2 w |>.mpr hadj, hp⟩, rfl⟩⟩

theorem tryBallEdges_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s v₀ m : ℕ} (hv₀ : v₀ ∈ G.verts) {eL : List (Sym2 ℕ)}
    {F : Set (Sym2 ℕ)} (hE : ∀ e, e ∈ eL ↔ e ∈ F) {bs : List (Sym2 ℕ)}
    (h : tryBallEdges ((c, s), eL) v₀ m = some bs) :
    bs.Nodup ∧ ∀ e, e ∈ bs ↔ e ∈ walkEdgeSet G F v₀ m := by
  rw [tryBallEdges_def] at h; cases m with
  | zero => simp only [↓reduceIte, Option.some.injEq] at h; subst h; simp [walkEdgeSet_zero]
  | succ m' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h
    obtain ⟨verts, hv, hinc⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hnd, hmem⟩ := tryIncidentEdgesBy_eq_some hc hinc
    have hv_eq := tryBfsVerts_eq_some hc hv₀ hE hv
    refine ⟨hnd, fun e ↦ ?_⟩; rw [walkEdgeSet_succ]
    refine ⟨fun he ↦ ?_, fun ⟨_, u, hd, w, hl⟩ ↦ ?_⟩
    · obtain ⟨u, hu, w, hadj, hp, rfl⟩ := (hmem e).mp he; obtain ⟨huV, hd⟩ := (hv_eq u).mp hu
      exact ⟨mem_delVerts.mpr hv₀, ⟨u, huV⟩, hd, ⟨w, (Graph.deleteEdges_isLink ..).mpr
        ⟨(G.toGraph_isLink).mpr ⟨mem_delVerts.mp huV, (G.mem_of_adj hadj).2, hadj, rfl⟩,
          fun hf ↦ by simp [hE, hf] at hp⟩⟩⟩
    · rw [Graph.deleteEdges_isLink] at hl; obtain ⟨_, _, hadj, rfl⟩ := (G.toGraph_isLink).mp hl.1
      exact (hmem _).mpr ⟨u.1, (hv_eq u.1).mpr ⟨u.2, hd⟩, w, hadj, by simpa [hE] using hl.2, rfl⟩

theorem tryBallStable_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s n v : ℕ} (hv : v ∈ G.verts) {eL : List (Sym2 ℕ)}
    {F : Set (Sym2 ℕ)} (hE : ∀ e, e ∈ eL ↔ e ∈ F) {r : Bool × List (Sym2 ℕ)}
    (h : tryBallStable (((c, s), eL), n) v = some r) :
    (r.1 = true ↔ walkEdgeSet G F v n = walkEdgeSet G F v (n + 1)) ∧
    (∀ e, e ∈ r.2 ↔ e ∈ walkEdgeSet G F v (n + 1)) := by
  rw [tryBallStable_def] at h; simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨b₀, hb0, b₁, hb1, rfl⟩ := h; have h0 := (tryBallEdges_eq_some hc hv hE hb0).2
  have h1 := (tryBallEdges_eq_some hc hv hE hb1).2; refine ⟨?_, h1⟩
  simp only [edgeListEqBool_eq_true, Set.ext_iff, ← h0, ← h1]

theorem tryBallStableList_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s n : ℕ} {eL : List (Sym2 ℕ)} {F : Set (Sym2 ℕ)}
    (hE : ∀ e, e ∈ eL ↔ e ∈ F) {vs : List ℕ} (hvs : ∀ v ∈ vs, v ∈ G.verts) {all : List SRec}
    (h : tryBallStableList (((c, s), eL), n) vs = some all) :
    (∀ v ∈ vs, ∃ r, (v, r) ∈ all ∧ tryBallStable (((c, s), eL), n) v = some r) ∧
    (∀ p ∈ all, p.1 ∈ vs ∧ tryBallStable (((c, s), eL), n) p.1 = some p.2 ∧
      (p.2.1 = true ↔ walkEdgeSet G F p.1 n = walkEdgeSet G F p.1 (n + 1)) ∧
      (∀ e, e ∈ p.2.2 ↔ e ∈ walkEdgeSet G F p.1 (n + 1))) := by
  rw [tryBallStableList_def] at h; obtain ⟨hs, hm⟩ := mem_listFlatMapOpt h
  refine ⟨fun v hv ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨_, hzs⟩ := hs v hv; obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hzs
    exact ⟨r, (hm _).mpr ⟨v, hv, [(v, r)], Option.map_eq_some_iff.mpr ⟨r, hr, rfl⟩,
      List.mem_singleton.mpr rfl⟩, hr⟩
  · obtain ⟨v, hv, _, hzs, hpz⟩ := (hm p).mp hp
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hzs
    rw [List.mem_singleton] at hpz; subst hpz
    have hst := tryBallStable_eq_some hc (hvs v hv) hE hr
    exact ⟨hv, hr, hst.1, hst.2⟩

theorem incidentVertsList_iff {G : SubNatSimpleGraph} {eL : List (Sym2 ℕ)}
    {F : Set (Sym2 ℕ)} (hE : ∀ e, e ∈ eL ↔ e ∈ F ∩ E(G.toGraph)) (v : ℕ) :
    v ∈ incidentVertsList eL ↔ v ∈ incidentVerts G F := by
  simp only [mem_incidentVertsList, hE, mem_incidentVerts_iff]; constructor
  · rintro ⟨e, he, hv⟩; obtain ⟨_, _, h⟩ := G.toGraph.exists_isLink_of_mem_edgeSet he.2
    refine ⟨e, he, ?_⟩
    rcases Sym2.mem_iff.mp (by rwa [((G.toGraph_isLink).mp h).2.2.2] at hv) with rfl | rfl
    · exact h.inc_left
    · exact h.inc_right
  · rintro ⟨e, he, _, hw⟩
    exact ⟨e, he, by rw [((G.toGraph_isLink).mp hw).2.2.2]; exact Sym2.mem_mk_left _ _⟩

theorem tryCompApproxList_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s n : ℕ} {eL : List (Sym2 ℕ)} {E : Sym2NatFinset}
    (hE : ∀ e, e ∈ eL ↔ e ∈ (E : Set (Sym2 ℕ)) ∩ E(G.toGraph)) {k : ℕ}
    (h : tryCompApproxList (((c, s), eL), n) = some k) : k = compApprox G n E := by
  classical
  rw [tryCompApproxList_def] at h; by_cases hemp : eL = []
  · have hE0 : (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by simpa [hemp] using (hE e).mpr he
    simp only [hemp, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v₀, hv₀, r, hr, rfl⟩ := h; obtain ⟨rfl, hne⟩ := tryMinVert_eq_some hc hv₀
    have hst := (tryBallStable_eq_some hc (Nat.sInf_mem hne) (F := ∅) (by simp) hr).1
    have hc0 : ∀ m, walkEdgeSet G (∅ : Set (Sym2 ℕ)) (sInf G.verts) m =
        walkEdgeSet G (E : Set (Sym2 ℕ)) (sInf G.verts) m :=
      fun m ↦ by rw [← walkEdgeSet_eq_inter_edgeSet (E := (E : Set (Sym2 ℕ))), hE0]
    cases hr1 : r.1
    · simp only [hr1, Bool.false_eq_true, false_iff, hc0] at hst
      simpa [hr1] using (compApprox_eq_one_of_unstable n hE0 hne hst).symm
    · simp only [hr1, true_iff, hc0] at hst
      simpa [hr1] using (compApprox_eq_zero_of_stable n hE0 hne hst).symm
  · have hEne : (E : Set (Sym2 ℕ)) ∩ E(G.toGraph) ≠ ∅ := fun h0 ↦
      hemp (List.eq_nil_iff_forall_not_mem.mpr fun e he ↦ h0.subset ((hE e).mp he))
    simp only [hemp, ↓reduceIte, Option.map_eq_some_iff] at h; obtain ⟨all, hall, rfl⟩ := h
    have hvs := incidentVertsList_iff hE
    obtain ⟨hmem_all, hp_all⟩ := tryBallStableList_eq_some hc hE
      (fun v hv ↦ incidentVerts_subset_verts ((hvs v).mp hv)) hall
    let xs := listDedup (all.filter fun r ↦ !r.2.1)
    have hxp : ∀ p : SRec, p ∈ xs ↔ p.1 ∈ incidentVerts G E ∧
        tryBallStable (((c, s), eL), n) p.1 = some p.2 ∧ p.2.1 = false := fun p ↦ by
      simp only [xs, (listDedup_props _).2, List.mem_filter, Bool.not_eq_true']
      exact ⟨fun ⟨hp, hp1⟩ ↦ let ⟨hv, hr, _⟩ := hp_all p hp; ⟨(hvs p.1).mp hv, hr, hp1⟩,
        fun ⟨hv, hr, hp1⟩ ↦ by
          obtain ⟨r, hr', hst⟩ := hmem_all p.1 ((hvs p.1).mpr hv)
          have hpr : (p.1, r) = p := Prod.ext rfl (Option.some.inj (hst.symm.trans hr))
          exact ⟨hpr ▸ hr', hp1⟩⟩
    have hxe : ∀ p ∈ xs, walkEdgeSet G E p.1 n ≠ walkEdgeSet G E p.1 (n + 1) ∧
        (∀ e, e ∈ p.2.2 ↔ e ∈ walkEdgeSet G E p.1 (n + 1)) := fun p hp ↦ by
      obtain ⟨hv, hr, hp1⟩ := (hxp p).mp hp
      have hst := tryBallStable_eq_some hc (incidentVerts_subset_verts hv) hE hr
      simp only [walkEdgeSet_eq_inter_edgeSet] at hst; exact ⟨by simpa [hp1] using hst.1, hst.2⟩
    let S : Setoid {p : SRec // p ∈ xs} := ⟨fun u v ↦ Relation.EqvGen (fun a b :
      {p : SRec // p ∈ xs} ↦ pairEdgeOverlap () a.1 b.1 = true ∨
        pairEdgeOverlap () b.1 a.1 = true) u v, Relation.EqvGen.is_equivalence _⟩
    let f : {p : SRec // p ∈ xs} → {v : ℕ // v ∈ incidentVerts G E ∧
        walkEdgeSet G E v n ≠ walkEdgeSet G E v (n + 1)} :=
      fun p ↦ ⟨p.1.1, ((hxp p.1).mp p.2).1, (hxe p.1 p.2).1⟩
    have hfb : Function.Bijective f := ⟨fun p₁ p₂ heq ↦ Subtype.ext (Prod.ext (congrArg
      Subtype.val heq) (Option.some.inj (((show p₁.1.1 = p₂.1.1 from congrArg Subtype.val heq) ▸
        ((hxp p₁.1).mp p₁.2).2.1).symm.trans ((hxp p₂.1).mp p₂.2).2.1))),
      fun v ↦ by obtain ⟨r, _, hr⟩ := hmem_all v.1 ((hvs v.1).mpr v.2.1)
                 have hst := (tryBallStable_eq_some hc (incidentVerts_subset_verts v.2.1) hE hr).1
                 simp only [walkEdgeSet_eq_inter_edgeSet] at hst
                 exact ⟨⟨(v.1, r), (hxp _).mpr ⟨v.2.1, hr, Bool.eq_false_iff.mpr
                   fun ht ↦ v.2.2 (hst.mp ht)⟩⟩, rfl⟩⟩
    let eQ : Quotient S ≃ Quotient (approxSetoid G n (E : Set (Sym2 ℕ))) :=
      Quotient.congr (Equiv.ofBijective f hfb) fun _ _ ↦
        (eqvGen_equiv_iff (Equiv.ofBijective f hfb) fun a b ↦ by
          have ha := (hxe a.1 a.2).2; have hb := (hxe b.1 b.2).2
          dsimp only [Equiv.ofBijective_apply, f]
          simp only [pairEdgeOverlap_def, decide_eq_true_eq]
          exact ⟨fun h1 ↦ h1.elim (fun ⟨e, x, y⟩ ↦ ⟨e, (ha e).mp x, (hb e).mp y⟩)
            (fun ⟨e, x, y⟩ ↦ ⟨e, (ha e).mp y, (hb e).mp x⟩),
            fun ⟨e, x, y⟩ ↦ .inl ⟨e, (ha e).mpr x, (hb e).mpr y⟩⟩).trans
          (approxSetoid_r G n (E : Set (Sym2 ℕ)) _ _).symm
    rw [compApprox_eq_of_inter_nonempty n hEne,
      countClasses_eq_card_quotient pairEdgeOverlap () xs (listDedup_props _).1 S
        (fun _ _ ↦ Iff.rfl), Nat.card_congr eQ]

theorem tryCompApprox_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {E : Sym2NatFinset} {n s k : ℕ}
    (h : tryCompApprox (c, E, n) s = some k) : k = compApprox G n E := by
  rw [tryCompApprox_def] at h; obtain ⟨eL, heL, hca⟩ := Option.bind_eq_some_iff.mp h
  exact tryCompApproxList_eq_some hc (tryFilterEdges_eq_some hc heL) hca

/-- Set of edges of `G` with both endpoints at distance `≤ r` from `v₀`. -/
def ballEdges (G : SubNatSimpleGraph) (v₀ r : ℕ) : Set (Sym2 ℕ) :=
  {e | ∃ (hv : v₀ ∈ DelV G ∅) (u w : DelV G ∅), (delSG G ∅).edist ⟨v₀, hv⟩ u ≤ r ∧
    (delSG G ∅).edist ⟨v₀, hv⟩ w ≤ r ∧ G.graph.Adj u.1 w.1 ∧ e = s(u.1, w.1)}

theorem ballEdges_finite {G : SubNatSimpleGraph}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) (v₀ r : ℕ) :
    (ballEdges G v₀ r).Finite := by
  by_cases hv₀ : v₀ ∈ DelV G ∅
  · let _ : (delSG G ∅).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc ∅ u).fintype
    refine (((delSG G ∅).finite_metricBall ⟨v₀, hv₀⟩ r).biUnion (t := fun u ↦
      G.toGraph.incidenceSet u.1) fun u _ ↦ hloc u.1 (G.vertexSet_toGraph ▸ mem_delVerts.mp u.2)
      ).subset fun e ⟨_, u, w, hu, _, hadj, he⟩ ↦ he ▸ mem_biUnion
        (SimpleGraph.mem_metricBall_iff.mpr hu)
        ⟨w.1, (G.toGraph_isLink).mpr ⟨mem_delVerts.mp u.2, mem_delVerts.mp w.2, hadj, rfl⟩⟩
  · exact Set.finite_empty.subset fun _ ⟨hv, _⟩ ↦ hv₀ hv

theorem tryInducedBallEdges_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s v₀ r : ℕ} (hv₀ : v₀ ∈ G.verts) {bs : List (Sym2 ℕ)}
    (h : tryInducedBallEdges (c, s) v₀ r = some bs) :
    bs.Nodup ∧ ∀ e, e ∈ bs ↔ e ∈ ballEdges G v₀ r := by
  rw [tryInducedBallEdges_def] at h; obtain ⟨vs, hvs, hinc⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hnd, hmem⟩ := tryIncidentEdgesBy_eq_some hc hinc
  have hve := tryBfsVerts_eq_some hc hv₀ (F := ∅) (by simp) hvs
  refine ⟨hnd, fun e ↦ ⟨fun he ↦ ?_, fun ⟨_, u, w, hdu, hdw, hadj, heq⟩ ↦ ?_⟩⟩
  · obtain ⟨u, hu, w, hadj, hw, rfl⟩ := (hmem e).mp he
    obtain ⟨huV, hdu⟩ := (hve u).mp hu; obtain ⟨hwV, hdw⟩ := (hve w).mp (decide_eq_true_eq.mp hw)
    exact ⟨mem_delVerts.mpr hv₀, ⟨u, huV⟩, ⟨w, hwV⟩, hdu, hdw, hadj, rfl⟩
  · exact heq ▸ (hmem _).mpr ⟨u.1, (hve u.1).mpr ⟨u.2, hdu⟩, w.1, hadj,
      decide_eq_true ((hve w.1).mpr ⟨w.2, hdw⟩), rfl⟩

theorem exists_codeReady_covering {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (U : Set ℕ) (hU : U.Finite) (E₀ : Sym2NatFinset) :
    ∃ B s, CodeReady c s B ∧ (∀ u ∈ U, u < B ∧ ∀ w, G.graph.Adj u w → w < B) ∧
      (∀ e ∈ E₀, ∀ v ∈ e, v < B) := by
  obtain ⟨hvG, heG, hdegG, hloc⟩ := (realizesCode_def c G).mp hc
  have hfin : (U ∪ {w : ℕ | ∃ u ∈ U, G.graph.Adj u w}).Finite := hU.union
    ((hU.biUnion fun u _ ↦ (finite_adjSet hloc u).1).subset fun _ ⟨u, hu, h⟩ ↦ mem_biUnion hu h)
  let S : Finset ℕ := hfin.toFinset ∪ E₀.biUnion fun e ↦
    {(sym2NatEquiv e).1, (sym2NatEquiv e).1 + (sym2NatEquiv e).2}
  let B := S.sup id + 1
  obtain ⟨sv, hsv⟩ := evaln_exists_bound (Nat.Partrec.Code.ofNatCode c.vCode) (Finset.range B)
    fun v _ ↦ Part.dom_iff_mem.mpr ⟨_, (hvG v).choose_spec.1⟩
  obtain ⟨sd, hsd⟩ := evaln_exists_bound (Nat.Partrec.Code.ofNatCode c.degCode) (Finset.range B)
    fun v _ ↦ Part.dom_iff_mem.mpr ⟨_, hdegG v⟩
  obtain ⟨se, hse⟩ := evaln_exists_bound (Nat.Partrec.Code.ofNatCode c.eCode)
    ((Finset.range B ×ˢ Finset.range B).image fun p ↦ Nat.pair p.1 p.2) fun n hn ↦ by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hn
      exact Part.dom_iff_mem.mpr ⟨_, (heG p.1 p.2).choose_spec.1⟩
  let s := max B (max sv (max sd se))
  have mono : ∀ {c' x s₀}, s₀ ≤ s → (Nat.Partrec.Code.evaln s₀ c' x).isSome →
      (Nat.Partrec.Code.evaln s c' x).isSome := fun hle h ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
    exact Option.isSome_iff_exists.mpr ⟨y, Nat.Partrec.Code.evaln_mono hle hy⟩
  have hlt : ∀ x ∈ S, x < B := fun x hx ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  refine ⟨B, s, ⟨le_max_left _ _, fun v hv ↦ mono (le_max_of_le_right (le_max_left _ _))
    (hsv v (Finset.mem_range.mpr hv)), fun v hv ↦ mono (le_max_of_le_right (le_max_of_le_right
    (le_max_left _ _))) (hsd v (Finset.mem_range.mpr hv)), fun u hu v hv ↦ mono
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) (hse _ (Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hu, Finset.mem_range.mpr hv⟩, rfl⟩))⟩,
    fun u hu ↦ ⟨hlt u (Finset.mem_union_left _ (hfin.mem_toFinset.mpr (.inl hu))),
      fun w hwu ↦ hlt w (Finset.mem_union_left _ (hfin.mem_toFinset.mpr (.inr ⟨u, hu, hwu⟩)))⟩,
    fun e he v hv ↦ hlt v (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, ?_⟩))⟩
  rw [← sym2NatEquiv_eta e, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp

theorem tryMinVert_ready {c : NatGraphCode} {G : SubNatSimpleGraph} (hc : RealizesCode c G)
    {s B : ℕ} (hcr : CodeReady c s B) (hne : G.verts.Nonempty) (hinf : sInf G.verts < B) :
    tryMinVert (c, s) = some (sInf G.verts) := by
  have htv : ∀ v < B, ∃ b, tryVert (c, s) v = some b := fun v hv ↦
    let ⟨_, hy⟩ := Option.isSome_iff_exists.mp (hcr.2.1 v hv); ⟨_, by rw [tryVert_def, hy]; rfl⟩
  have hlt : ∀ u < sInf G.verts, tryVert (c, s) u = some false := fun u hu ↦ by
    obtain ⟨b, hb⟩ := htv u (hu.trans hinf)
    cases b; exacts [hb, absurd ((tryVert_eq_some hc hb).mp rfl) (Nat.notMem_of_lt_sInf hu)]
  obtain ⟨b, hb⟩ := htv _ hinf; have hbT : b = true := by
    cases b; exacts [absurd (Nat.sInf_mem hne) ((tryVert_eq_some hc hb).not.mp (by simp)), rfl]
  let L := (List.range s).filter fun v ↦ decide (tryVert (c, s) v = some true)
  have hm : sInf G.verts ∈ L := List.mem_filter.mpr
    ⟨List.mem_range.mpr (hinf.trans_le hcr.1), decide_eq_true (hbT ▸ hb)⟩
  have hhead : L.head? = some (sInf G.verts) := by
    cases hL : L with | nil => simp [hL] at hm | cons hd _ =>
      have hmem_hd : hd ∈ L := hL ▸ List.mem_cons_self
      have hle := Nat.sInf_le
        ((tryVert_eq_some hc (decide_eq_true_eq.mp (List.mem_filter.mp hmem_hd).2)).mp rfl)
      have hge := (List.mem_cons.mp (hL ▸ hm)).elim (le_of_eq ∘ Eq.symm) fun h ↦ absurd
        ((List.pairwise_cons.mp (hL ▸ List.pairwise_lt_range.filter _)).1 _ h) (not_lt_of_ge hle)
      simp [le_antisymm hge hle]
  rw [tryMinVert_def, show ((List.range s).filter fun v ↦ decide (tryVert (c, s) v = some true)
    ).head? = some (sInf G.verts) from hhead]
  exact Option.bind_some _ _ ▸ ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn

theorem tryFilterEdges_ready {c : NatGraphCode} {s B : ℕ} (hcr : CodeReady c s B)
    {E : Sym2NatFinset} (hE : ∀ e ∈ E, ∀ v ∈ e, v < B) :
    ∃ eL, tryFilterEdges (c, s) E = some eL := by
  rw [tryFilterEdges_def]; refine isSome_listFlatMapOpt fun e he ↦ ?_
  have h1 := mem_finsetToList.mp he; obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
    (hcr.2.2.2 _ (hE e h1 _ (sym2NatEquiv_mem e).1) _ (hE e h1 _ (sym2NatEquiv_mem e).2))
  exact ⟨if decide (y = 1) then [e] else [], by dsimp only; rw [tryEdge_def, hy]; rfl⟩

theorem tryNeighbors_ready {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s B v : ℕ} (hcr : CodeReady c s B) (hv : v < B)
    (hw : ∀ w, G.graph.Adj v w → w < B) : ∃ ws, tryNeighbors (c, s) v = some ws := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hcr.2.2.1 v hv)
  have hrc := (realizesCode_def c G).mp hc
  have hd_eq := Part.mem_unique (Nat.Partrec.Code.evaln_sound hd) (hrc.2.2.1 v)
  let ws := (List.range s).filter fun w ↦ decide (tryEdge (c, s) v w = some true)
  have hmem : ∀ w, w ∈ ws ↔ G.graph.Adj v w := fun w ↦ ⟨fun h ↦
      (tryEdge_eq_some hc (decide_eq_true_eq.mp (List.mem_filter.mp h).2)).mp rfl, fun hvw ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hcr.2.2.2 v hv w (hw w hvw))
    have hb : tryEdge (c, s) v w = some (decide (y = 1)) := by rw [tryEdge_def, hy]; rfl
    refine List.mem_filter.mpr ⟨List.mem_range.mpr ((hw w hvw).trans_le hcr.1), decide_eq_true ?_⟩
    cases hy1 : decide (y = 1)
    · rw [hy1] at hb; exact absurd hvw ((tryEdge_eq_some hc hb).not.mp (by simp))
    · rwa [hy1] at hb⟩
  have hlen : ws.length = d := by
    by_cases hvG : v ∈ G.verts
    · obtain ⟨hfin, hcard⟩ := finite_adjSet hrc.2.2.2 v
      have heqf : ws.toFinset = hfin.toFinset := by ext x; simp [hmem, hfin.mem_toFinset]
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), heqf,
        ← Set.ncard_eq_toFinset_card _ hfin, hcard hvG, hd_eq]
    · have hemp : ws = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun w h ↦ hvG (G.mem_of_adj ((hmem w).mp h)).1
      rw [hemp, List.length_nil, hd_eq, Graph.degree_eq_zero_of_notMem (G.vertexSet_toGraph ▸ hvG)]
  exact ⟨ws, by rw [tryNeighbors_def]; simp [hd, ws, hlen]⟩

theorem tryBfsVerts_ready {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s v₀ k : ℕ} (hv₀ : v₀ ∈ G.verts) {eL : List (Sym2 ℕ)}
    {F : Set (Sym2 ℕ)} (hE : ∀ e, e ∈ eL ↔ e ∈ F) (hnb : ∀ u : DelV G F,
      (delSG G F).edist ⟨v₀, mem_delVerts.mpr hv₀⟩ u ≤ k →
        ∃ ws, tryNeighbors (c, s) u.1 = some ws) :
    ∃ vs, tryBfsVerts ((c, s), eL) v₀ k = some vs := by
  induction k with
  | zero => exact ⟨[v₀], tryBfsVerts_zero _ _⟩
  | succ k ih =>
    obtain ⟨vis, hvis⟩ := ih fun u hu ↦ hnb u (hu.trans (by exact_mod_cast Nat.le_succ k))
    obtain ⟨newVs, hfm⟩ := isSome_listFlatMapOpt (f := fun (q' : CSE) u ↦
        (tryNeighbors q'.1 u).map fun ws ↦ ws.filter fun w ↦ !decide (s(u, w) ∈ q'.2))
        (a := ((c, s), eL)) (l := vis) fun u hu ↦ by
      obtain ⟨huV, hdu⟩ := (tryBfsVerts_eq_some hc hv₀ hE hvis u).mp hu
      obtain ⟨ws, hws⟩ := hnb ⟨u, huV⟩ (hdu.trans (by exact_mod_cast Nat.le_succ k))
      exact ⟨ws.filter fun w ↦ !decide (s(u, w) ∈ eL), by rw [hws]; rfl⟩
    exact ⟨listDedup (vis ++ newVs), by
      rw [tryBfsVerts_succ, hvis, Option.bind_some, tryBfsStep_def, hfm]; rfl⟩

theorem tryIncidentEdgesBy_ready {α : Type*} (pred : α → ℕ → ℕ → Bool) {cs : CS}
    {a : α} {vs : List ℕ} (hnb : ∀ u ∈ vs, ∃ ws, tryNeighbors cs u = some ws) :
    ∃ out, tryIncidentEdgesBy pred (cs, a) vs = some out := by
  obtain ⟨raw, hraw⟩ := isSome_listFlatMapOpt (f := fun (q' : CS × α) u ↦
      (tryNeighbors q'.1 u).map fun ws ↦ (ws.filter (pred q'.2 u)).map fun w ↦ s(u, w))
      (a := (cs, a)) (l := vs) fun u hu ↦
    let ⟨ws, hws⟩ := hnb u hu; ⟨(ws.filter (pred a u)).map fun w ↦ s(u, w), by rw [hws]; rfl⟩
  exact ⟨listDedup raw, by rw [tryIncidentEdgesBy_def, hraw]; rfl⟩

theorem tryBallEdges_ready {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s v m : ℕ} (hv : v ∈ G.verts) {eL : List (Sym2 ℕ)}
    {F : Set (Sym2 ℕ)} (hE : ∀ e, e ∈ eL ↔ e ∈ F) (hnb : ∀ u : DelV G F,
      (delSG G F).edist ⟨v, mem_delVerts.mpr hv⟩ u ≤ m →
        ∃ ws, tryNeighbors (c, s) u.1 = some ws) :
    ∃ bs, tryBallEdges ((c, s), eL) v m = some bs := by
  cases m with
  | zero => exact ⟨[], by rw [tryBallEdges_def]; simp⟩
  | succ m' =>
    obtain ⟨vs, hvs⟩ := tryBfsVerts_ready hc hv hE fun u hu ↦
      hnb u (hu.trans (by exact_mod_cast Nat.le_succ m'))
    obtain ⟨bs, hbs⟩ := tryIncidentEdgesBy_ready (fun E u w ↦ !decide (s(u, w) ∈ E))
      (cs := (c, s)) (a := eL) (vs := vs) fun u hu ↦
        let ⟨huV, hdu⟩ := (tryBfsVerts_eq_some hc hv hE hvs u).mp hu
        hnb ⟨u, huV⟩ (hdu.trans (by exact_mod_cast Nat.le_succ m'))
    exact ⟨bs, by rw [tryBallEdges_def]; simp only [Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel, hvs, Option.bind_some, hbs]⟩

theorem tryBallStable_ready {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s v n : ℕ} (hv : v ∈ G.verts) {eL : List (Sym2 ℕ)}
    {F : Set (Sym2 ℕ)} (hE : ∀ e, e ∈ eL ↔ e ∈ F) (hnb : ∀ u : DelV G F,
      (delSG G F).edist ⟨v, mem_delVerts.mpr hv⟩ u ≤ n + 1 →
      ∃ ws, tryNeighbors (c, s) u.1 = some ws) :
    ∃ r, tryBallStable (((c, s), eL), n) v = some r := by
  obtain ⟨b0, hb0⟩ := tryBallEdges_ready hc hv hE (m := n)
    fun u hu ↦ hnb u (hu.trans (by exact_mod_cast Nat.le_succ n))
  obtain ⟨b1, hb1⟩ := tryBallEdges_ready hc hv hE hnb
  exact ⟨_, by rw [tryBallStable_def, hb0, Option.bind_some, hb1]; rfl⟩

theorem tryBallStableList_ready {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s n : ℕ} {eL : List (Sym2 ℕ)} {F : Set (Sym2 ℕ)}
    (hE : ∀ e, e ∈ eL ↔ e ∈ F) {vs : List ℕ} (hvs : ∀ v ∈ vs, ∃ hv : v ∈ G.verts,
      ∀ u : DelV G F, (delSG G F).edist ⟨v, mem_delVerts.mpr hv⟩ u ≤ n + 1 →
        ∃ ws, tryNeighbors (c, s) u.1 = some ws) :
    ∃ all, tryBallStableList (((c, s), eL), n) vs = some all := by
  rw [tryBallStableList_def]; refine isSome_listFlatMapOpt fun v hv ↦ ?_
  obtain ⟨hvG, hnb⟩ := hvs v hv; obtain ⟨r, hr⟩ := tryBallStable_ready hc hvG hE hnb
  exact ⟨[(v, r)], by rw [hr]; rfl⟩

theorem tryInducedBallEdges_ready {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s v₀ r : ℕ} (hv₀ : v₀ ∈ G.verts) (hnb : ∀ u : DelV G ∅,
      (delSG G ∅).edist ⟨v₀, mem_delVerts.mpr hv₀⟩ u ≤ r →
      ∃ ws, tryNeighbors (c, s) u.1 = some ws) :
    ∃ bs, tryInducedBallEdges (c, s) v₀ r = some bs := by
  obtain ⟨vs, hvs⟩ := tryBfsVerts_ready hc hv₀ (F := ∅) (eL := []) (by simp) hnb
  obtain ⟨bs, hbs⟩ := tryIncidentEdgesBy_ready (fun vs' _ w ↦ decide (w ∈ vs')) (cs := (c, s))
    (a := vs) (vs := vs) fun u hu ↦
      let ⟨huV, hdu⟩ := (tryBfsVerts_eq_some hc hv₀ (F := ∅) (by simp) hvs u).mp hu
      hnb ⟨u, huV⟩ hdu
  exact ⟨bs, by rw [tryInducedBallEdges_def, hvs, Option.bind_some, hbs]⟩

theorem tryCompApproxList_ready {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hne : G.verts.Nonempty) {s B n : ℕ} (hcr : CodeReady c s B)
    {eL : List (Sym2 ℕ)} {F : Set (Sym2 ℕ)} (hE : ∀ e, e ∈ eL ↔ e ∈ F ∩ E(G.toGraph))
    (hinf : sInf G.verts < B)
    (hcov0 : ∀ u : DelV G ∅, (delSG G ∅).edist ⟨sInf G.verts,
      mem_delVerts.mpr (Nat.sInf_mem hne)⟩ u ≤ n + 1 → u.1 < B ∧ ∀ w, G.graph.Adj u.1 w → w < B)
    (hcovF : ∀ (v : ℕ) (hv : v ∈ incidentVerts G F) (u : DelV G (F ∩ E(G.toGraph))),
      (delSG G (F ∩ E(G.toGraph))).edist ⟨v, mem_delVerts.mpr (incidentVerts_subset_verts hv)⟩ u ≤
        n + 1 → u.1 < B ∧ ∀ w, G.graph.Adj u.1 w → w < B) :
    ∃ k, tryCompApproxList (((c, s), eL), n) = some k := by
  rw [tryCompApproxList_def]; by_cases hemp : eL = []
  · obtain ⟨r, hr⟩ := tryBallStable_ready hc (Nat.sInf_mem hne) (F := ∅) (eL := []) (by simp)
      fun u hu ↦ tryNeighbors_ready hc hcr (hcov0 u hu).1 (hcov0 u hu).2
    exact ⟨if r.1 then 0 else 1, by
      simp only [hemp, ↓reduceIte, tryMinVert_ready hc hcr hne hinf, Option.bind_some, hr,
        Option.map_some]⟩
  · obtain ⟨all, hall⟩ := tryBallStableList_ready hc hE (vs := incidentVertsList eL) fun v hv ↦
      let hvI := (incidentVertsList_iff hE v).mp hv
      ⟨incidentVerts_subset_verts hvI, fun u hu ↦
        tryNeighbors_ready hc hcr (hcovF v hvI u hu).1 (hcovF v hvI u hu).2⟩
    exact ⟨countClasses pairEdgeOverlap () (listDedup (all.filter fun r ↦ !r.2.1)), by
      simp only [hemp, ↓reduceIte, hall, Option.map_some]⟩

theorem tryCompApprox_exists {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hne : G.verts.Nonempty) (E : Sym2NatFinset) (n : ℕ) :
    ∃ s k, tryCompApprox (c, E, n) s = some k := by
  have hloc := ((realizesCode_def c G).mp hc).2.2.2; let F := (E : Set (Sym2 ℕ)) ∩ E(G.toGraph)
  let _ : (delSG G ∅).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc ∅ u).fintype
  let _ : (delSG G F).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc F u).fintype
  let U : Set ℕ := (⋃ (hv : sInf G.verts ∈ DelV G ∅),
      Subtype.val '' (delSG G ∅).metricBall ⟨sInf G.verts, hv⟩ (n + 1)) ∪
    ⋃ v ∈ incidentVerts G E, ⋃ (hv : v ∈ DelV G F),
      Subtype.val '' (delSG G F).metricBall ⟨v, hv⟩ (n + 1)
  have hU : U.Finite := (Set.finite_iUnion fun _ ↦
      ((delSG G ∅).finite_metricBall _ _).image _).union
    ((finite_incidentVerts E.finite_toSet).biUnion fun _ _ ↦ Set.finite_iUnion fun hv ↦
      ((delSG G F).finite_metricBall ⟨_, hv⟩ _).image _)
  obtain ⟨B, s, hcr, hcov, hEB⟩ := exists_codeReady_covering hc U hU E
  obtain ⟨eL, heL⟩ := tryFilterEdges_ready hcr hEB
  obtain ⟨k, hk⟩ := tryCompApproxList_ready hc hne hcr (tryFilterEdges_eq_some hc heL)
    (hcov _ (.inl (mem_iUnion.mpr ⟨mem_delVerts.mpr (Nat.sInf_mem hne),
      ⟨_, (delSG G ∅).self_mem_metricBall _ _, rfl⟩⟩))).1
    (fun u hu ↦ hcov u.1 (.inl (mem_iUnion.mpr ⟨_, ⟨u, hu, rfl⟩⟩)))
    fun v hv u hu ↦ hcov u.1 (.inr (mem_biUnion hv (mem_iUnion.mpr ⟨_, ⟨u, hu, rfl⟩⟩)))
  exact ⟨s, k, by rw [tryCompApprox_def, heL, Option.bind_some, hk]⟩

/-- Uniform soundness of `compApproxCode` on every non-empty realized `SubNatSimpleGraph`
(Proposition 3.1). -/
theorem compApproxCode_eq {c : NatGraphCode} {G : SubNatSimpleGraph} (hc : RealizesCode c G)
    (hne : G.verts.Nonempty) (E : Sym2NatFinset) (n : ℕ) :
    compApproxCode (c, E, n) = Part.some (compApprox G n E) := by
  rw [compApproxCode_def]
  exact rfindOpt_eq_some_of (tryCompApprox_exists hc hne E n) fun _ _ h ↦
    tryCompApprox_eq_some hc h

end EvalSoundness

end Papers.arxiv_2409_03113
