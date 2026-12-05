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

public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Computability.Halting.Completeness
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2409_03113.GraphCoding

import PaperLib.Combinatorics.Graph.Degree
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Set.Finite.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Simple
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.RE

/-!
# Shared Graph-Family Helpers for `arXiv:2409.03113`

Shared primitive recursive combinators, bounded-degree graph encodings on `ℕ`, tree transport
lemmas, and end-count / infinite-component-count bounds used across the concrete computable graph
families in Sections 3.2, 3.3, and 4 of
*Paths, Ends and The Separation Problem for Infinite Graphs* (`arXiv:2409.03113`,
`main.tex`).
-/

public section

open Encodable Denumerable Set
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

lemma pEq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ decide (f a = g a) :=
  (Primrec.eq.comp hf hg).decide

lemma pAnd {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a && g a := Primrec.and.comp hf hg

lemma pOr {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a || g a := Primrec.or.comp hf hg

lemma pList3 {α β : Type*} [Primcodable α] [Primcodable β] {f g h : α → β}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) : Primrec fun a ↦ [f a, g a, h a] :=
  Primrec.list_cons.comp hf (Primrec.list_cons.comp hg (Primrec.list_cons.comp hh
    (Primrec.const [])))

lemma pList4 {α β : Type*} [Primcodable α] [Primcodable β] {f₁ f₂ f₃ f₄ : α → β}
    (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a ↦ [f₁ a, f₂ a, f₃ a, f₄ a] := Primrec.list_cons.comp h₁ (pList3 h₂ h₃ h₄)

lemma primrec_int_toNat : Primrec Int.toNat :=
  (Primrec.sumCasesOn Computability.primrec_intEquivNatSumNat Primrec.snd.to₂
    (Primrec.const 0).to₂).of_eq fun z ↦ by cases z <;> rfl

lemma primrec_int_le_bool : Primrec₂ (fun x y : ℤ ↦ decide (x ≤ y)) :=
  Primrec₂.mk <| (Primrec.sumCasesOn (Computability.primrec_intEquivNatSumNat.comp
    (Computability.primrec_int_sub.comp Primrec.snd Primrec.fst))
    (Primrec.const true).to₂ (Primrec.const false).to₂).of_eq fun p ↦ by
      rcases hd : p.2 - p.1 with n | n
      · have hle : p.1 ≤ p.2 := by have := hd; rw [Int.ofNat_eq_natCast] at this; omega
        simp only [hle, decide_true]; rfl
      · have hle : ¬ p.1 ≤ p.2 := by have : p.2 - p.1 < 0 := hd ▸ Int.negSucc_lt_zero n; omega
        simp only [hle, decide_false]; rfl

lemma primrec_evaln_isSome :
    Primrec fun p : ℕ × ℕ × ℕ ↦ ((Nat.Partrec.Code.ofNatCode p.1).evaln p.2.1 p.2.2).isSome :=
  Primrec.option_isSome.comp <| (Nat.Partrec.Code.primrec_evaln.comp <|
    ((Primrec.fst.comp Primrec.snd).pair ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)).pair
      (Primrec.snd.comp Primrec.snd)).of_eq fun p ↦ by simp [Nat.Partrec.Code.ofNatCode_eq]

lemma primrec_sum1 {γ α β σ : Type*} [Primcodable γ] [Primcodable α] [Primcodable β]
    [Primcodable σ] (fL : γ → α → σ) (fR : γ → β → σ) (hL : Primrec₂ fL) (hR : Primrec₂ fR) :
    Primrec fun p : γ × (α ⊕ β) ↦ Sum.elim (fL p.1) (fR p.1) p.2 :=
  (Primrec.sumCasesOn Primrec.snd (hL.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    (hR.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun ⟨_, x⟩ ↦ by cases x <;> rfl

private lemma primrec_sum2_aux {γ τ α β σ : Type*} [Primcodable γ] [Primcodable τ]
    [Primcodable α] [Primcodable β] [Primcodable σ]
    (g1 : γ → τ → α → σ) (g2 : γ → τ → β → σ)
    (hg1 : Primrec fun q : γ × τ × α ↦ g1 q.1 q.2.1 q.2.2)
    (hg2 : Primrec fun q : γ × τ × β ↦ g2 q.1 q.2.1 q.2.2) :
    Primrec fun q : (γ × (α ⊕ β) × (α ⊕ β)) × τ ↦
      Sum.elim (g1 q.1.1 q.2) (g2 q.1.1 q.2) q.1.2.2 :=
  (Primrec.sumCasesOn (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    (hg1.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂
    (hg2.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂).of_eq
    fun ⟨⟨_, _, y⟩, _⟩ ↦ by cases y <;> rfl

lemma primrec_sum2 {γ α β σ : Type*} [Primcodable γ] [Primcodable α] [Primcodable β]
    [Primcodable σ] (f11 : γ → α → α → σ) (f12 : γ → α → β → σ)
    (f21 : γ → β → α → σ) (f22 : γ → β → β → σ)
    (h11 : Primrec fun q : γ × α × α ↦ f11 q.1 q.2.1 q.2.2)
    (h12 : Primrec fun q : γ × α × β ↦ f12 q.1 q.2.1 q.2.2)
    (h21 : Primrec fun q : γ × β × α ↦ f21 q.1 q.2.1 q.2.2)
    (h22 : Primrec fun q : γ × β × β ↦ f22 q.1 q.2.1 q.2.2) :
    Primrec fun p : γ × (α ⊕ β) × (α ⊕ β) ↦ match p.2.1, p.2.2 with
      | .inl a, .inl a' => f11 p.1 a a' | .inl a, .inr b' => f12 p.1 a b'
      | .inr b, .inl a' => f21 p.1 b a' | .inr b, .inr b' => f22 p.1 b b' :=
  (Primrec.sumCasesOn (Primrec.fst.comp Primrec.snd) (primrec_sum2_aux f11 f12 h11 h12).to₂
    (primrec_sum2_aux f21 f22 h21 h22).to₂).of_eq fun ⟨_, x, y⟩ ↦ by cases x <;> cases y <;> rfl

/-- `SimpleGraph` defined by a symmetric irreflexive Boolean adjacency predicate. -/
@[expose] def boolGraph {α : Type*} (adjB : α → α → Bool)
    (hsym : ∀ x y, adjB x y = adjB y x) (hirr : ∀ x, adjB x x = false) : SimpleGraph α where
  Adj x y := adjB x y = true
  symm := ⟨fun x y h ↦ by rw [hsym, h]⟩
  loopless := ⟨fun x h ↦ by simp [hirr x] at h⟩

@[simp] theorem boolGraph_adj {α : Type*} (adjB : α → α → Bool)
    (hsym : ∀ x y, adjB x y = adjB y x) (hirr : ∀ x, adjB x x = false) (x y : α) :
    (boolGraph adjB hsym hirr).Adj x y ↔ adjB x y = true := Iff.rfl

/-- Parametric family of `SubNatSimpleGraph`s induced via `eqv : α ≃ ℕ`. -/
@[expose] def subNatOfBounded {α : Type} (eqv : α ≃ ℕ) (memV : ℕ → α → Bool)
    (adjB : ℕ → α → α → Bool) (hsym : ∀ e x y, adjB e x y = adjB e y x)
    (hirr : ∀ e x, adjB e x x = false)
    (hmemAdj : ∀ e x y, adjB e x y = true → memV e x = true ∧ memV e y = true)
    (e : ℕ) : SubNatSimpleGraph where
  verts := {v : ℕ | memV e (eqv.symm v) = true}
  graph := (boolGraph (adjB e) (hsym e) (hirr e)).comap eqv.symm
  mem_of_adj {u v} h := hmemAdj e (eqv.symm u) (eqv.symm v) h

@[simp] theorem subNatOfBounded_verts {α : Type} (eqv : α ≃ ℕ) (memV : ℕ → α → Bool)
    (adjB : ℕ → α → α → Bool) (hsym : ∀ e x y, adjB e x y = adjB e y x)
    (hirr : ∀ e x, adjB e x x = false)
    (hmemAdj : ∀ e x y, adjB e x y = true → memV e x = true ∧ memV e y = true) (e : ℕ) :
    (subNatOfBounded eqv memV adjB hsym hirr hmemAdj e).verts =
      {v : ℕ | memV e (eqv.symm v) = true} := rfl

@[simp] theorem subNatOfBounded_graph_adj {α : Type} (eqv : α ≃ ℕ) (memV : ℕ → α → Bool)
    (adjB : ℕ → α → α → Bool) (hsym : ∀ e x y, adjB e x y = adjB e y x)
    (hirr : ∀ e x, adjB e x x = false)
    (hmemAdj : ∀ e x y, adjB e x y = true → memV e x = true ∧ memV e y = true)
    (e u v : ℕ) :
    (subNatOfBounded eqv memV adjB hsym hirr hmemAdj e).graph.Adj u v ↔
      adjB e (eqv.symm u) (eqv.symm v) = true := Iff.rfl

lemma isUniformlyHighlyComputable_subNatOfBounded {α : Type} [Primcodable α]
    (eqv : α ≃ ℕ) (heqv_symm : Primrec eqv.symm)
    (memV : ℕ → α → Bool) (hmem : Primrec₂ memV)
    (adjB : ℕ → α → α → Bool) (hadj : Primrec fun p : ℕ × α × α ↦ adjB p.1 p.2.1 p.2.2)
    (hsym : ∀ e x y, adjB e x y = adjB e y x) (hirr : ∀ e x, adjB e x x = false)
    (hmemAdj : ∀ e x y, adjB e x y = true → memV e x = true ∧ memV e y = true)
    (cands : α → List α) (hcands : Primrec cands)
    (hcov : ∀ e x y, adjB e x y = true → y ∈ cands x) :
    IsUniformlyHighlyComputable (subNatOfBounded eqv memV adjB hsym hirr hmemAdj) := by
  classical
  let F := subNatOfBounded eqv memV adjB hsym hirr hmemAdj
  have hV : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ (F p.1).verts :=
    ComputablePred.computable_iff.mpr
      ⟨_, (hmem.comp Primrec.fst (heqv_symm.comp Primrec.snd)).to_comp, rfl⟩
  have hE : ComputablePred fun p : ℕ × ℕ × ℕ ↦ (F p.1).graph.Adj p.2.1 p.2.2 :=
    ComputablePred.computable_iff.mpr ⟨_, (hadj.comp (Primrec.fst.pair (Primrec.pair
      (heqv_symm.comp (Primrec.fst.comp Primrec.snd))
      (heqv_symm.comp (Primrec.snd.comp Primrec.snd))))).to_comp, rfl⟩
  have hinc_bij : ∀ e v, v ∈ (F e).verts →
      Nonempty ({y : α // adjB e (eqv.symm v) y = true} ≃ (F e).toGraph.incidenceSet v) := by
    intro e v hv
    let g : {y : α // adjB e (eqv.symm v) y = true} → (F e).toGraph.incidenceSet v := fun y ↦
      ⟨s(v, eqv y.1), eqv y.1, (SubNatSimpleGraph.toGraph_isLink _).mpr ⟨hv, by
        simpa [F, subNatOfBounded] using (hmemAdj e (eqv.symm v) y.1 y.2).2,
        by change adjB e (eqv.symm v) (eqv.symm (eqv y.1)) = true
           rw [eqv.symm_apply_apply]; exact y.2, rfl⟩⟩
    refine ⟨Equiv.ofBijective g ⟨fun y₁ y₂ heq ↦ Subtype.ext (eqv.injective ?_),
      fun ⟨_, w, hw⟩ ↦ ?_⟩⟩
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · have hy₂ := y₂.2; rw [← eqv.symm_apply_eq.mpr h, hirr] at hy₂; cases hy₂
    · obtain ⟨_, _, hadjw, rfl⟩ := (SubNatSimpleGraph.toGraph_isLink _).mp hw
      exact ⟨⟨eqv.symm w, hadjw⟩, Subtype.ext (by simp [g])⟩
  have hloc : ∀ e v, v ∈ V((F e).toGraph) → ((F e).toGraph.incidenceSet v).Finite := by
    intro e v hv; rw [SubNatSimpleGraph.vertexSet_toGraph] at hv; obtain ⟨f⟩ := hinc_bij e v hv
    have hfinY : ({y : α | adjB e (eqv.symm v) y = true} : Set α).Finite :=
      (cands (eqv.symm v)).finite_toSet.subset fun _ hy ↦ hcov e _ _ hy
    have _ : Finite {y : α // adjB e (eqv.symm v) y = true} := hfinY.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ f)
  have hdeg_eq : ∀ e v, (F e).toGraph.degree v = cond (memV e (eqv.symm v))
      (listDedup ((cands (eqv.symm v)).filter (adjB e (eqv.symm v)))).length 0 := fun e v ↦ by
    by_cases hv : memV e (eqv.symm v) = true
    · simp only [hv, Bool.cond_true]
      have _ : (F e).toGraph.Loopless :=
        ⟨fun _ _ h ↦ (F e).graph.ne_of_adj ((SubNatSimpleGraph.toGraph_isLink _).mp h).2.2.1 rfl⟩
      obtain ⟨f⟩ := hinc_bij e v hv
      rw [(F e).toGraph.degree_eq_incidenceCount, (F e).toGraph.incidenceCount_def,
        ← Nat.card_coe_set_eq, ← Nat.card_congr f]
      change Nat.card ({y : α | adjB e (eqv.symm v) y = true} : Set α) = _
      rw [Nat.card_coe_set_eq]
      let ls := listDedup ((cands (eqv.symm v)).filter (adjB e (eqv.symm v)))
      obtain ⟨hnd, hmemD⟩ := listDedup_props ((cands (eqv.symm v)).filter (adjB e (eqv.symm v)))
      have heq : {y : α | adjB e (eqv.symm v) y = true} = (ls.toFinset : Set α) := by
        ext y; simp only [Finset.mem_coe, List.mem_toFinset, Set.mem_ofPred_eq, ls, hmemD,
          List.mem_filter]; exact ⟨fun hy ↦ ⟨hcov e _ y hy, hy⟩, (·.2)⟩
      rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
    · simp only [Bool.not_eq_true] at hv
      simp [hv, Graph.degree_eq_zero_of_notMem (by simp [F, subNatOfBounded, hv] :
        v ∉ V((F e).toGraph))]
  have hdf := primrec_listDedup.comp (primrec_listFilter_bool (hcands.comp Primrec.snd)
    (hadj.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂)
  have hdeg : Computable fun p : ℕ × ℕ ↦ (F p.1).toGraph.degree p.2 :=
    (Primrec.cond (hmem.comp Primrec.fst (heqv_symm.comp Primrec.snd))
      (Primrec.list_length.comp (hdf.comp (Primrec.fst.pair (heqv_symm.comp Primrec.snd))))
      (Primrec.const 0)).to_comp.of_eq fun p ↦ (hdeg_eq p.1 p.2).symm
  exact (isUniformlyHighlyComputable_def _).mpr ⟨hV, hE, hdeg, hloc⟩

private def toGraphToSimpleGraphIsoInduced (G : SubNatSimpleGraph) :
    G.toGraph.toSimpleGraph ≃g G.inducedSimpleGraph where
  toEquiv := ⟨fun u ↦ ⟨u.1, G.vertexSet_toGraph ▸ u.2⟩,
    fun u ↦ ⟨u.1, G.vertexSet_toGraph.symm ▸ u.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  map_rel_iff' {u v} := by
    simp only [SubNatSimpleGraph.inducedSimpleGraph_adj, Graph.toSimpleGraph_adj, Equiv.coe_fn_mk,
      Graph.Adj, SubNatSimpleGraph.toGraph_isLink]
    exact ⟨fun h ↦ ⟨fun he ↦ G.graph.ne_of_adj h (congrArg Subtype.val he), s(u.1, v.1),
      G.vertexSet_toGraph ▸ u.2, G.vertexSet_toGraph ▸ v.2, h, rfl⟩, fun ⟨_, _, _, _, h, _⟩ ↦ h⟩

lemma subNat_connected_of_iso {G : SubNatSimpleGraph} {V : Type*} {H : SimpleGraph V}
    (e : G.inducedSimpleGraph ≃g H) (hH : H.Connected) : G.toGraph.Connected :=
  Graph.connected_iff_toSimpleGraph_connected.mpr
    ((SimpleGraph.Iso.connected_iff ((toGraphToSimpleGraphIsoInduced G).trans e : _ ≃g _)).mpr hH)

lemma subNat_ends_of_iso {G : SubNatSimpleGraph} {V : Type*} {H : SimpleGraph V}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    (e : G.inducedSimpleGraph ≃g H) : G.ends = H.endCount := by
  rw [SubNatSimpleGraph.ends_def, Graph.edgeEndCount_eq_endCount_of_locallyFinite hloc,
    Graph.endCount_def]
  exact SimpleGraph.Iso.endCount_eq ((toGraphToSimpleGraphIsoInduced G).trans e : _ ≃g _)

/-- Graph isomorphism between `G.inducedSimpleGraph` and `H` when `G.verts = Set.univ`. -/
@[expose] def totalInducedIso {G : SubNatSimpleGraph} (hV : G.verts = Set.univ)
    {V : Type*} {H : SimpleGraph V} (e : G.graph ≃g H) : G.inducedSimpleGraph ≃g H where
  toEquiv := ⟨fun u ↦ e u.1, fun v ↦ ⟨e.symm v, hV ▸ Set.mem_univ _⟩,
    fun ⟨u, _⟩ ↦ Subtype.ext (e.symm_apply_apply u), e.apply_symm_apply⟩
  map_rel_iff' := by simp [SubNatSimpleGraph.inducedSimpleGraph_adj, e.map_rel_iff]

lemma walk_of_deleteEdges_reach {G : SubNatSimpleGraph} {F : Set (Sym2 ℕ)}
    {u v : ℕ} (hr : (G.toGraph.deleteEdges F).Reachable u v) :
    ∃ w : G.graph.Walk u v, ∀ e ∈ w.edges, e ∉ F := by
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons a b c e he q ih =>
    rw [Graph.deleteEdges_isLink] at he
    obtain ⟨_, _, hadj, rfl⟩ := (SubNatSimpleGraph.toGraph_isLink _).mp he.1
    obtain ⟨w, hw⟩ := ih he.1.right_mem
    exact ⟨.cons hadj w, fun f hf ↦ (List.mem_cons.mp hf).elim (· ▸ he.2) (hw f)⟩

lemma graph_isTree_of_induced_isTree {G : SubNatSimpleGraph}
    (h : G.inducedSimpleGraph.IsTree) : G.toGraph.IsTree := by
  have _ : G.toGraph.Simple :=
    { not_isLoopAt := fun _ _ hl ↦
        G.graph.ne_of_adj ((SubNatSimpleGraph.toGraph_isLink G).mp hl).2.2.1 rfl
      eq_of_isLink := fun _ _ _ _ h1 h2 ↦ ((SubNatSimpleGraph.toGraph_isLink G).mp h1).2.2.2.trans
        ((SubNatSimpleGraph.toGraph_isLink G).mp h2).2.2.2.symm }
  have hA : G.toGraph.toSimpleGraph.IsAcyclic := fun _ c hc ↦
    h.2 (c.map (toGraphToSimpleGraphIsoInduced G).toHom)
      (hc.map (toGraphToSimpleGraphIsoInduced G).injective)
  have hC : (Graph.ofSimpleGraph G.toGraph.toSimpleGraph).Connected :=
    Graph.connected_iff_toSimpleGraph_connected.mpr
      ((SimpleGraph.Iso.connected_iff (Graph.toSimpleGraphOfSimpleGraphIso _).symm).mp
        ((SimpleGraph.Iso.connected_iff (toGraphToSimpleGraphIsoInduced G)).mpr h.1))
  exact (Graph.ofSimpleGraphToSimpleGraphIso G.toGraph).isTree_iff.mp
    ((Graph.isTree_def _).mpr ⟨hC, Graph.isForest_ofSimpleGraph_iff.mpr hA⟩)

lemma infCompCount_le_card_add_one {G : Graph ℕ (Sym2 ℕ)} (hG : G.Connected)
    {F : Set (Sym2 ℕ)} (hF : F.Finite) : G.infCompCount F ≤ (F ∩ E(G)).ncard + 1 := by
  have _ := hG.finite_connectedComponent_deleteEdges hF; rw [Graph.infCompCount_def]
  calc ENat.card _ ≤ ENat.card (G.deleteEdges F).ConnectedComponent :=
        ENat.card_le_card_of_injective Subtype.val_injective
    _ = (Nat.card (G.deleteEdges F).ConnectedComponent : ℕ∞) := ENat.card_eq_coe_natCard _
    _ ≤ ((F ∩ E(G)).ncard + 1 : ℕ) := by
        exact_mod_cast hG.natCard_connectedComponent_deleteEdges_le hF

private lemma two_le_infCompCount_of_ne {G : Graph ℕ (Sym2 ℕ)} {F : Set (Sym2 ℕ)}
    {C₁ C₂ : (G.deleteEdges F).ConnectedComponent} (h₁ : E(C₁.1).Infinite)
    (h₂ : E(C₂.1).Infinite) (hne : C₁ ≠ C₂) : 2 ≤ G.infCompCount F := by
  let f : Bool → {C : (G.deleteEdges F).ConnectedComponent // E(C.1).Infinite} :=
    fun b ↦ if b then ⟨C₁, h₁⟩ else ⟨C₂, h₂⟩
  have hinj : Function.Injective f := fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂ <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      exact False.elim (hne (by first | exact (congrArg Subtype.val h).symm |
        exact congrArg Subtype.val h))
  rw [Graph.infCompCount_def]; simpa using ENat.card_le_card_of_injective hinj

lemma two_le_infCompCount_of_rays {G : SubNatSimpleGraph} {F : Set (Sym2 ℕ)}
    (r₁ r₂ : ℕ → ℕ) (hr₁_inj : Function.Injective r₁) (hr₂_inj : Function.Injective r₂)
    (hr₁_mem : ∀ n, r₁ n ∈ G.verts) (hr₂_mem : ∀ n, r₂ n ∈ G.verts)
    (hr₁_step : ∀ n, G.graph.Adj (r₁ n) (r₁ (n + 1)) ∧ s(r₁ n, r₁ (n + 1)) ∉ F)
    (hr₂_step : ∀ n, G.graph.Adj (r₂ n) (r₂ (n + 1)) ∧ s(r₂ n, r₂ (n + 1)) ∉ F)
    (hdisj : ¬ (G.toGraph.deleteEdges F).Reachable (r₁ 0) (r₂ 0)) :
    2 ≤ G.toGraph.infCompCount F := by
  let H := G.toGraph.deleteEdges F
  have h10 : r₁ 0 ∈ V(H) := by simpa [H] using hr₁_mem 0
  have h20 : r₂ 0 ∈ V(H) := by simpa [H] using hr₂_mem 0
  have hreach : ∀ r : ℕ → ℕ, (h0 : r 0 ∈ V(H)) → (∀ n, r n ∈ G.verts) →
      (∀ n, G.graph.Adj (r n) (r (n + 1)) ∧ s(r n, r (n + 1)) ∉ F) →
      ∀ n, H.Reachable (r 0) (r n) := fun r h0 hm hs n ↦ by
    induction n with
    | zero => exact Graph.Reachable.refl h0
    | succ k ih => exact ih.trans (Graph.IsLink.reachable ((Graph.deleteEdges_isLink ..).mpr
        ⟨(SubNatSimpleGraph.toGraph_isLink _).mpr ⟨hm k, hm (k + 1), (hs k).1, rfl⟩, (hs k).2⟩))
  let C₁ := H.connectedComponentOf (r₁ 0) h10; let C₂ := H.connectedComponentOf (r₂ 0) h20
  exact two_le_infCompCount_of_ne
    (C₁.2.connected.infinite_edgeSet_of_infinite_vertexSet (Set.infinite_of_injective_forall_mem
      hr₁_inj fun n ↦ (H.mem_vertexSet_connectedComponentOf_iff h10).mpr
        (hreach r₁ h10 hr₁_mem hr₁_step n)))
    (C₂.2.connected.infinite_edgeSet_of_infinite_vertexSet (Set.infinite_of_injective_forall_mem
      hr₂_inj fun n ↦ (H.mem_vertexSet_connectedComponentOf_iff h20).mpr
        (hreach r₂ h20 hr₂_mem hr₂_step n)))
    fun heq ↦ hdisj ((H.mem_vertexSet_connectedComponentOf_iff h10).mp
      ((congrArg (fun C : H.ConnectedComponent ↦ r₂ 0 ∈ V(C.1)) heq).mpr
        (H.mem_vertexSet_connectedComponentOf_self h20)))

lemma two_le_infCompCount_of_isTree_of_two_le_degree {G : Graph ℕ (Sym2 ℕ)}
    (hT : G.IsTree) (hloc : ∀ v ∈ V(G), (G.incidenceSet v).Finite)
    (hdeg : ∀ v ∈ V(G), 2 ≤ G.degree v) {E : Set (Sym2 ℕ)}
    (hsub : E ⊆ E(G)) (hfin : E.Finite) (hne : E.Nonempty) : 2 ≤ G.infCompCount E := by
  classical
  obtain ⟨e₀, he₀⟩ := hne; have he₀G : e₀ ∈ E(G) := hsub he₀
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he₀G
  let H := G.deleteEdges {e₀}; have _ := hT.loopless
  have hnr : ¬ H.Reachable u v := (hT.isForest.isBridge he₀G).not_reachable_deleteEdges huv
  have hinf : ∀ w w', (hw : w ∈ V(H)) → ¬ H.Reachable w w' → G.IsLink e₀ w w' →
      E((H.connectedComponentOf w hw).1).Infinite := fun w w' hw hnreach hlink hEfin ↦ by
    let C := H.connectedComponentOf w hw
    have hwC : w ∈ V(C.1) := H.mem_vertexSet_connectedComponentOf_self hw
    have hVfin : V(C.1).Finite := by
      by_contra hVinf; exact (C.2.connected.infinite_edgeSet_of_infinite_vertexSet hVinf) hEfin
    have _ : Finite V(C.1) := hVfin.to_subtype
    have hCT : C.1.IsTree := (Graph.isTree_def _).mpr
      ⟨C.2.connected, hT.isForest.anti (C.2.le.trans Graph.deleteEdges_le)⟩
    have _ := hCT.loopless
    have hInc_e₀ : ∀ z ∈ V(C.1), C.1.eDegree z ≤ 1 → G.Inc e₀ z := fun z hz hzd ↦ by
      have hzG : z ∈ V(G) := (C.2.le.trans Graph.deleteEdges_le).vertexSet_mono hz
      have h2G : (2 : ℕ∞) ≤ (G.incidenceSet z).encard := by
        rw [← G.eDegree_eq_encard_incidenceSet z, ← G.cast_degree_eq (hloc z hzG)]
        exact_mod_cast hdeg z hzG
      obtain ⟨f, hfG, hfC⟩ : ∃ f ∈ G.incidenceSet z, f ∉ C.1.incidenceSet z := by
        by_contra hall; push Not at hall; rw [C.1.eDegree_eq_encard_incidenceSet z] at hzd
        exact absurd (h2G.trans ((Set.encard_le_encard hall).trans hzd)) (by decide)
      have hfe : f = e₀ := by
        by_contra hne_f
        exact hfC ((C.1.mem_incidenceSet z f).mpr ((C.2.isClosedSubgraph.inc_congr hz).mpr
          ((Graph.deleteEdges_inc ..).mpr ⟨(G.mem_incidenceSet z f).mp hfG, hne_f⟩)))
      exact hfe ▸ (G.mem_incidenceSet z f).mp hfG
    by_cases hcard : 2 ≤ V(C.1).ncard
    · obtain ⟨x, y, hxy, hxL, hyL⟩ := hCT.exists_ne_isLeaf hcard
      have hxI := hInc_e₀ x hxL.vertex_mem (Graph.isLeaf_iff_eDegree_eq_one.mp hxL).le
      have hyI := hInc_e₀ y hyL.vertex_mem (Graph.isLeaf_iff_eDegree_eq_one.mp hyL).le
      have hw' : w' ∈ V(C.1) := by
        rcases hxI.eq_or_eq_of_isLink hlink with rfl | rfl
        · rcases hyI.eq_or_eq_of_isLink hlink with rfl | rfl
          · exact absurd rfl hxy
          · exact hyL.vertex_mem
        · exact hxL.vertex_mem
      exact hnreach ((H.mem_vertexSet_connectedComponentOf_iff hw).mp hw')
    · have hsub_w : V(C.1) ⊆ {w} := fun a ha ↦ by
        by_contra haw
        have hlt := Set.one_lt_ncard_iff_nontrivial_and_finite.mpr
          ⟨⟨w, hwC, a, ha, Ne.symm haw⟩, hVfin⟩; omega
      have hEC : E(C.1) = ∅ := Set.eq_empty_of_forall_notMem fun f hf ↦ by
        obtain ⟨a, b, hab⟩ := C.1.exists_isLink_of_mem_edgeSet hf
        rw [Set.mem_singleton_iff.mp (hsub_w hab.left_mem),
          Set.mem_singleton_iff.mp (hsub_w hab.right_mem)] at hab
        exact hCT.loopless.not_isLoopAt f w hab
      have hinc_sub : G.incidenceSet w ⊆ {e₀} := fun f hf ↦ by
        by_contra hne_f
        have hfC := ((C.2.isClosedSubgraph.inc_congr hwC).mpr
          ((Graph.deleteEdges_inc ..).mpr ⟨(G.mem_incidenceSet w f).mp hf, hne_f⟩)).edge_mem
        rw [hEC] at hfC; exact hfC
      have h1 : G.eDegree w ≤ 1 := by
        rw [G.eDegree_eq_encard_incidenceSet w]
        exact (Set.encard_le_encard hinc_sub).trans (by simp)
      have h2 : (2 : ℕ∞) ≤ G.eDegree w := by
        rw [← G.cast_degree_eq (hloc w ((C.2.le.trans Graph.deleteEdges_le).vertexSet_mono hwC))]
        exact_mod_cast hdeg w ((C.2.le.trans Graph.deleteEdges_le).vertexSet_mono hwC)
      exact absurd (h2.trans h1) (by decide)
  exact (two_le_infCompCount_of_ne (hinf u v huv.left_mem hnr huv)
    (hinf v u huv.right_mem (fun h ↦ hnr h.symm) huv.symm)
    fun heq ↦ hnr ((H.mem_vertexSet_connectedComponentOf_iff huv.left_mem).mp
      ((congrArg (fun C : H.ConnectedComponent ↦ v ∈ V(C.1)) heq).mpr
        (H.mem_vertexSet_connectedComponentOf_self huv.right_mem)))).trans
    (G.infCompCount_mono (Set.singleton_subset_iff.mpr he₀) hfin)

lemma infCompCount_le_one_of_cofinite_component {G : SubNatSimpleGraph}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) {F : Set (Sym2 ℕ)}
    {v₀ : ℕ} (hv₀ : v₀ ∈ V(G.toGraph.deleteEdges F))
    (hfin : (V(G.toGraph.deleteEdges F) \
      V(((G.toGraph.deleteEdges F).connectedComponentOf v₀ hv₀).1)).Finite) :
    G.toGraph.infCompCount F ≤ 1 := by
  let H := G.toGraph.deleteEdges F; let C₀ := H.connectedComponentOf v₀ hv₀
  have hlocH : ∀ x ∈ V(H), (H.incidenceSet x).Finite := fun x hx ↦
    (hloc x (Graph.vertexSet_deleteEdges _ _ ▸ hx)).subset fun _ he ↦
      (G.toGraph.mem_incidenceSet x _).mpr
        (((H.mem_incidenceSet x _).mp he).mono Graph.deleteEdges_le)
  have _ : Subsingleton {C : H.ConnectedComponent // E(C.1).Infinite} := by
    have heq : ∀ C : H.ConnectedComponent, E(C.1).Infinite → C = C₀ := fun C hCinf ↦ by
      by_contra hne
      exact Graph.infinite_vertexSet_of_infinite_edgeSet_of_locallyFinite (fun x hx ↦
        (hlocH x (C.2.le.vertexSet_mono hx)).subset fun _ he ↦
          (H.mem_incidenceSet x _).mpr (((C.1.mem_incidenceSet x _).mp he).mono C.2.le))
        hCinf (hfin.subset fun v hv ↦ ⟨C.2.le.vertexSet_mono hv,
          fun hv0 ↦ hne (Graph.ConnectedComponent.eq_of_mem_of_mem hv hv0)⟩)
    exact ⟨fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ Subtype.ext ((heq C₁ h₁).trans (heq C₂ h₂).symm)⟩
  rw [Graph.infCompCount_def]; exact ENat.card_le_one

lemma endCount_le_of_finset_components {V J : Type*} [Fintype J] (G : SimpleGraph V)
    (hcov : ∀ K : Finset V, ∃ C : J → G.ComponentCompl (K : Set V),
      ((K : Set V)ᶜ \ ⋃ j : J, (C j : Set V)).Finite) : G.endCount ≤ Fintype.card J := by
  classical
  rw [SimpleGraph.endCount_le_iff]; intro K; obtain ⟨C, hfin⟩ := hcov K
  have hmem : ∀ D : {D : G.ComponentCompl (K : Set V) // (D : Set V).Infinite},
      ∃ j : J, D.1 = C j := fun ⟨D, hDinf⟩ ↦ by
    obtain ⟨v, hvD, hvU⟩ : ∃ v, v ∈ (D : Set V) ∧ v ∈ ⋃ j : J, (C j : Set V) := by
      by_contra hnot; push Not at hnot
      exact hDinf (hfin.subset fun v hv ↦ ⟨D.notMem_of_mem hv, hnot v hv⟩)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hvU
    exact ⟨j, SimpleGraph.ComponentCompl.pairwise_disjoint.eq
      (Set.not_disjoint_iff.mpr ⟨v, hvD, hj⟩)⟩
  exact (ENat.card_le_card_of_injective (f := fun D ↦ (hmem D).choose) fun D₁ D₂ heq ↦ Subtype.ext
    ((hmem D₁).choose_spec.trans ((congrArg C heq).trans (hmem D₂).choose_spec.symm))).trans
    (by simp)

lemma endCount_eq_two_of_rays {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [Fact G.Preconnected] (K₀ : Finset V) (rP rN : G.Ray)
    (hdisj : Disjoint (Set.range rP.1) (Set.range rN.1))
    (hpart : (K₀ : Set V)ᶜ = Set.range rP.1 ∪ Set.range rN.1)
    (hnoedge : ∀ n m, ¬ G.Adj (rP.1 n) (rN.1 m)) : G.endCount = 2 := by
  let r : Bool → G.Ray := fun b ↦ if b then rP else rN
  have hd : Pairwise fun i j : Bool ↦ Disjoint (Set.range (r i).1) (Set.range (r j).1) := by
    intro i j hij; cases i <;> cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    · exact hdisj.symm
    · exact hdisj
  have hp : (K₀ : Set V)ᶜ = ⋃ i : Bool, Set.range (r i).1 := by
    rw [hpart]; ext v; simp [r, Bool.exists_bool, or_comm]
  have hne : ∀ i j : Bool, i ≠ j → ∀ u ∈ Set.range (r i).1, ∀ v ∈ Set.range (r j).1,
      ¬ G.Adj u v := by
    intro i j hij u ⟨n, hn⟩ v ⟨m, hm⟩; subst hn hm
    cases i <;> cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    · exact fun h ↦ hnoedge m n h.symm
    · exact hnoedge n m
  simpa using SimpleGraph.endCount_eq_of_ray_decomposition G K₀ r hd hp hne

end Papers.arxiv_2409_03113
