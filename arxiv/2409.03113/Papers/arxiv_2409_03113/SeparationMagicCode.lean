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

public import Papers.arxiv_2409_03113.SeparationFixed

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Computability.Primrec.Code
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import TauCeti.Computability.Enumeration.Code

/-!
# Partial Computable Solver `magicCompCode` and Graph Cut Helpers

Defines the uniform partial computable evaluator `magicCompCode` (with stage evaluator
`tryMagicComp` and primitive-recursiveness `primrec₂_tryMagicComp`), establishes non-emptiness of
`G.sepmax` for finitely-ended connected graphs (`exists_mem_sepmax_of_ends_lt_top`), and proves
the graph-cut and walk-replacement lemmas supporting Theorem 3.7
of *Paths, Ends and The Separation Problem for Infinite Graphs* (`arXiv:2409.03113`,
`main.tex`, L317–L347) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2409_03113.exists_mem_sepmax_of_ends_lt_top`: every connected `SubNatSimpleGraph`
  with finitely many ends admits a maximally separating finite edge set in `G.sepmax`.
* `Papers.arxiv_2409_03113.tryMagicComp`, `Papers.arxiv_2409_03113.tryMagicComp_def`,
  `Papers.arxiv_2409_03113.primrec₂_tryMagicComp`, `Papers.arxiv_2409_03113.magicCompCode`,
  `Papers.arxiv_2409_03113.magicCompCode_def`, `Papers.arxiv_2409_03113.partrec_magicCompCode`:
  uniform partial computable evaluator for `G.comp E` on finitely-ended graphs.
* `Papers.arxiv_2409_03113.inducedBallEdges`,
  `Papers.arxiv_2409_03113.ballEdges_eq_inducedBallEdges`,
  `Papers.arxiv_2409_03113.finiteCompEdgeSet`,
  `Papers.arxiv_2409_03113.eqvGen_sdiff_of_walk_deleteEdges`: induced-ball and walk-replacement
  invariants used in `magicCompCode_eq`.

## Source correspondence & errata

`main.tex`: Section 3.1 (Theorem 3.7,
L317–L347). Errata: None.
-/

public section

open Encodable Denumerable Set
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Non-emptiness of `sepmax` for Finitely-Ended Connected Graphs -/

section SepmaxNonempty

/-- Every connected `SubNatSimpleGraph` with finitely many ends has a maximally separating finite
edge set in `G.sepmax`. -/
theorem exists_mem_sepmax_of_ends_lt_top {G : SubNatSimpleGraph} (hconn : G.toGraph.Connected)
    (hends : G.ends < ⊤) : G.sepmax.Nonempty := by
  by_cases hEfin : E(G.toGraph).Finite
  · have h0 : G.ends = 0 := G.ends_def ▸ Graph.edgeEndCount_eq_zero_of_finite_edgeSet hEfin
    refine ⟨∅, G.sepmax_def ▸ Graph.mem_sepmaxSet_iff.mpr ⟨Set.empty_subset _, Set.finite_empty,
      ?_⟩⟩
    rw [← G.ends_def]
    exact le_antisymm (G.ends_def ▸ G.toGraph.infCompCount_le_edgeEndCount Set.finite_empty)
      (h0 ▸ bot_le)
  · have h1 : 1 ≤ G.ends := G.ends_def ▸ hconn.one_le_edgeEndCount hEfin
    let k : ℕ := G.ends.toNat
    have hk : (k : ℕ∞) = G.ends := ENat.natCast_toNat hends.ne
    have hk1 : 1 ≤ k := by rw [← hk] at h1; exact_mod_cast h1
    have hlt : ((k - 1 : ℕ) : ℕ∞) < G.ends := by
      rw [← hk]; exact_mod_cast Nat.sub_lt hk1 zero_lt_one
    rw [G.ends_def, Graph.edgeEndCount_def, lt_iSup_iff] at hlt
    obtain ⟨⟨F, hFE, hFfin⟩, hFlt⟩ := hlt
    have hFle : G.toGraph.infCompCount F ≤ G.ends :=
      G.ends_def ▸ G.toGraph.infCompCount_le_edgeEndCount hFfin
    have hFle' : G.toGraph.infCompCount F ≤ (k : ℕ∞) := hk ▸ hFle
    have hFne : G.toGraph.infCompCount F ≠ ⊤ := (hFle'.trans_lt (ENat.natCast_lt_top k)).ne
    have hFeq : G.toGraph.infCompCount F = G.ends := by
      have hFlt' : ((k - 1 : ℕ) : ℕ∞) < ((G.toGraph.infCompCount F).toNat : ℕ∞) := by
        rwa [ENat.natCast_toNat hFne]
      have hFle'' : ((G.toGraph.infCompCount F).toNat : ℕ∞) ≤ (k : ℕ∞) := by
        rwa [ENat.natCast_toNat hFne]
      have hlt' : k - 1 < (G.toGraph.infCompCount F).toNat := by exact_mod_cast hFlt'
      have hle' : (G.toGraph.infCompCount F).toNat ≤ k := by exact_mod_cast hFle''
      rw [← ENat.natCast_toNat hFne, ← hk]
      exact_mod_cast (by omega : (G.toGraph.infCompCount F).toNat = k)
    exact ⟨F, G.sepmax_def ▸ Graph.mem_sepmaxSet_iff.mpr ⟨hFE, hFfin, G.ends_def ▸ hFeq⟩⟩

end SepmaxNonempty

/-! ### 2. Primitive Recursive `List.toFinset` and Edge-List Reachability -/

section PrimrecHelpers

open Primrec (fst snd const pair eq ite option_some option_bind option_map list_cons
  list_append list_length list_foldr list_foldl list_map list_flatMap list_range list_reverse
  nat_add nat_sub nat_max unpair)

private def lowerList (l : List ℕ) (n : ℕ) : List ℕ :=
  (l.foldl (fun (p : ℕ × List ℕ) m ↦ (m + 1, (m - p.1) :: p.2)) (n, [])).2.reverse

private lemma primrec₂_lowerList : Primrec₂ lowerList :=
  have hstep : Primrec₂ fun (_ : List ℕ × ℕ) (p : (ℕ × List ℕ) × ℕ) ↦
      (p.2 + 1, (p.2 - p.1.1) :: p.1.2) :=
    ((nat_add.comp snd (const 1)).pair
      (list_cons.comp (nat_sub.comp snd (fst.comp fst)) (snd.comp fst))).comp snd |>.to₂
  (list_reverse.comp (snd.comp (list_foldl fst (pair snd (const [])) hstep))).to₂

private lemma lowerList_eq (l : List ℕ) (n : ℕ) : lowerList l n = Denumerable.lower' l n := by
  suffices h : ∀ (l : List ℕ) n acc,
      (l.foldl (fun (p : ℕ × List ℕ) m ↦ (m + 1, (m - p.1) :: p.2)) (n, acc)).2 =
        (Denumerable.lower' l n).reverseAux acc by
    have h0 := congrArg List.reverse (h l n [])
    simpa [lowerList, List.reverseAux_eq_append] using h0
  intro l; induction l with
  | nil => intro _ _; rfl
  | cons m l ih =>
    intro n acc; simp only [List.foldl_cons, Denumerable.lower', List.reverseAux]
    exact ih (m + 1) ((m - n) :: acc)

private def listMax (ns : List ℕ) : ℕ := ns.foldr max 0

private lemma primrec_listMax : Primrec listMax :=
  list_foldr Primrec.id (const 0) (nat_max.comp (fst.comp snd) (snd.comp snd)).to₂

private lemma le_listMax {ns : List ℕ} {n : ℕ} (hn : n ∈ ns) : n ≤ listMax ns := by
  induction ns with
  | nil => simp at hn
  | cons m ms ih =>
    rcases List.mem_cons.mp hn with rfl | hn
    · exact le_max_left _ _
    · exact (ih hn).trans (le_max_right _ _)

private def listToFinsetAux {α : Type*} [Denumerable α] (l : List α) : Finset α :=
  let ns := l.map encode
  let sorted := (List.range (listMax ns + 1)).filter fun n ↦ decide (n ∈ ns)
  Denumerable.ofNat (Finset α) (encode (lowerList sorted 0))

private lemma primrec_listToFinsetAux {α : Type*} [Denumerable α] :
    Primrec (listToFinsetAux (α := α)) :=
  have hns : Primrec fun l : List α ↦ l.map encode := list_map Primrec.id (Primrec.encode.comp snd)
  have hsorted : Primrec fun l : List α ↦
      (List.range (listMax (l.map encode) + 1)).filter fun n ↦ decide (n ∈ l.map encode) :=
    primrec_listFilter_bool (list_range.comp (nat_add.comp (primrec_listMax.comp hns)
      (const 1))) ((primrecRel_listMem.comp snd (hns.comp fst)).decide).to₂
  (Primrec.ofNat (Finset α)).comp (Primrec.encode.comp (primrec₂_lowerList.comp hsorted (const 0)))

private lemma listToFinsetAux_eq {α : Type*} [Denumerable α] [DecidableEq α] (l : List α) :
    listToFinsetAux l = l.toFinset := by
  let ns := l.map encode
  let sorted := (List.range (listMax ns + 1)).filter fun n ↦ decide (n ∈ ns)
  have hset : sorted.toFinset = l.toFinset.map (Denumerable.eqv α).toEmbedding := by
    ext n
    simp only [sorted, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_map, Function.Embedding.coeFn_mk, ns, List.mem_map]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Nat.lt_succ_of_le (le_listMax (List.mem_map.mpr h)), h⟩⟩
  have hsort : (l.toFinset.map (Denumerable.eqv α).toEmbedding).sort = sorted := by
    rw [← hset]
    exact (List.toFinset_sort (r := (· ≤ ·)) (List.nodup_range.filter _)).mpr
      ((List.pairwise_lt_range.filter _).imp Nat.le_of_lt)
  change Denumerable.ofNat (Finset α) (encode (lowerList sorted 0)) = l.toFinset
  rw [lowerList_eq sorted 0, ← hsort]
  exact Denumerable.ofNat_encode l.toFinset

/-- `List.toFinset` is primitive recursive on any `Denumerable` type. -/
theorem primrec_listToFinset {α : Type*} [Denumerable α] [DecidableEq α] :
    Primrec (List.toFinset (α := α)) :=
  primrec_listToFinsetAux.of_eq listToFinsetAux_eq

/-- Boolean reachability between vertices `u` and `v` using edges in `edges`. -/
def listEdgeReachBool (edges : List (Sym2 ℕ)) (u v : ℕ) : Bool :=
  decide (u = v) || (decide (u ∈ incidentVertsList edges) &&
    decide (v ∈ graphClosure (fun es a b ↦ decide (s(a, b) ∈ es)) edges
      (incidentVertsList edges) u))

/-- `listEdgeReachBool` is primitive recursive. -/
theorem primrec_listEdgeReachBool :
    Primrec fun p : List (Sym2 ℕ) × ℕ × ℕ ↦ listEdgeReachBool p.1 p.2.1 p.2.2 :=
  have hadj : Primrec fun t : List (Sym2 ℕ) × ℕ × ℕ ↦ decide (s(t.2.1, t.2.2) ∈ t.1) :=
    ((primrecRel_listMem (α := Sym2 ℕ)).comp
      (primrec_sym2Mk.comp (fst.comp snd) (snd.comp snd)) fst).decide
  have hgc : Primrec fun p : List (Sym2 ℕ) × ℕ × ℕ ↦
      graphClosure (fun es a b ↦ decide (s(a, b) ∈ es)) p.1 (incidentVertsList p.1) p.2.1 :=
    (primrec_graphClosure hadj).comp
      ((fst.pair (primrec_incidentVertsList.comp fst)).pair (fst.comp snd))
  Primrec.or.comp (Primrec.eq.comp (fst.comp snd) (snd.comp snd)).decide
    (Primrec.and.comp
      (primrecRel_listMem.comp (fst.comp snd) (primrec_incidentVertsList.comp fst)).decide
      (primrecRel_listMem.comp (snd.comp snd) hgc).decide)

/-- `listEdgeReachBool edges u v = true` iff `u` and `v` are connected via `edges`. -/
theorem listEdgeReachBool_eq_true (edges : List (Sym2 ℕ)) (u v : ℕ) :
    listEdgeReachBool edges u v = true ↔ Relation.EqvGen (fun a b ↦ s(a, b) ∈ edges) u v := by
  let xs := incidentVertsList edges
  let R : ℕ → ℕ → Prop := fun a b ↦ s(a, b) ∈ edges
  let Rsub : {z : ℕ // z ∈ xs} → {z : ℕ // z ∈ xs} → Prop :=
    fun p q ↦ decide (s(p.1, q.1) ∈ edges) = true ∨ decide (s(q.1, p.1) ∈ edges) = true
  constructor
  · simp only [listEdgeReachBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rintro (rfl | ⟨hu, hv_gc⟩)
    · exact Relation.EqvGen.refl u
    · have hv : v ∈ xs := (mem_graphClosure_iff _ edges xs ⟨u, hu⟩).1 hv_gc
      have hsub := ((mem_graphClosure_iff _ edges xs ⟨u, hu⟩).2 hv).mp hv_gc
      suffices hind : ∀ p q : {z : ℕ // z ∈ xs}, Relation.EqvGen Rsub p q →
          Relation.EqvGen R p.1 q.1 from hind ⟨u, hu⟩ ⟨v, hv⟩ hsub
      intro p q hpq; induction hpq with
      | rel p q h =>
        rcases h with h | h <;> simp only [decide_eq_true_eq] at h
        · exact Relation.EqvGen.rel p.1 q.1 h
        · exact (Relation.EqvGen.rel q.1 p.1 h).symm
      | refl p => exact Relation.EqvGen.refl p.1
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    suffices hs : ∀ a b, Relation.EqvGen R a b →
        a = b ∨ ∃ ha : a ∈ xs, ∃ hb : b ∈ xs, Relation.EqvGen Rsub ⟨a, ha⟩ ⟨b, hb⟩ by
      rcases hs u v h with rfl | ⟨hu, hv, hsub⟩
      · simp [listEdgeReachBool]
      · simp only [listEdgeReachBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨hu, ((mem_graphClosure_iff _ edges xs ⟨u, hu⟩).2 hv).mpr hsub⟩
    intro a b hab; induction hab with
    | rel a b hab =>
      have ha : a ∈ xs := mem_incidentVertsList.mpr ⟨s(a, b), hab, Sym2.mem_mk_left a b⟩
      have hb : b ∈ xs := mem_incidentVertsList.mpr ⟨s(a, b), hab, Sym2.mem_mk_right a b⟩
      exact Or.inr ⟨ha, hb, Relation.EqvGen.rel (r := Rsub) ⟨a, ha⟩ ⟨b, hb⟩
        (Or.inl (decide_eq_true hab))⟩
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨ha, hb, h1⟩; exacts [Or.inl rfl, Or.inr ⟨hb, ha, h1.symm⟩]
    | trans a m b _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨ha, hm, h1⟩; · exact ih2
      rcases ih2 with rfl | ⟨hm', hb, h2⟩; · exact Or.inr ⟨ha, hm, h1⟩
      exact Or.inr ⟨ha, hb, Relation.EqvGen.trans (r := Rsub) ⟨a, ha⟩ ⟨m, hm⟩ ⟨b, hb⟩ h1 h2⟩

end PrimrecHelpers

/-! ### 3. Partial Computable Evaluator `magicCompCode` -/

section MagicCompDef

open Primrec (fst snd const pair eq ite cond option_some option_bind option_map list_cons
  list_append list_flatMap nat_add unpair)

private abbrev MagicSt0 : Type := CS × ℕ × List (Sym2 ℕ) × List (Sym2 ℕ)
private abbrev MagicSt1 : Type := CS × ℕ × List (Sym2 ℕ)
private abbrev MagicSt2 : Type := CS × ℕ × List (Sym2 ℕ) × List (Sym2 ℕ)

private def tryMagicStage0a
    (p : (NatGraphCode × Sym2NatFinset × Sym2NatFinset) × ℕ × ℕ) : Option MagicSt0 :=
  if p.2.1 = 0 then none
  else
    (tryMinVert (p.1.1, p.2.2)).bind fun v₀ ↦
    (tryFilterEdges (p.1.1, p.2.2) p.1.2.2).bind fun eL ↦
    (tryFilterEdges (p.1.1, p.2.2) p.1.2.1).bind fun wL ↦
    (tryInducedBallEdges (p.1.1, p.2.2) v₀ p.2.1).bind fun b₀ ↦
    if b₀ = [] || !(edgeListSubsetBool eL b₀ && edgeListSubsetBool wL b₀) then none
    else some ((p.1.1, p.2.2), v₀, eL, b₀)

private def tryMagicStage0b (p : MagicSt0 × ℕ × ℕ) : Option MagicSt1 :=
  (tryCompApprox (p.1.1.1, p.1.2.2.2.toFinset, p.2.2) p.1.1.2).bind fun c₀ ↦
    if c₀ ≠ p.2.1 then none else some (p.1.1, p.1.2.1, p.1.2.2.1)

private def tryMagicStage1 (p : MagicSt1 × ℕ × ℕ × ℕ × ℕ) : Option MagicSt2 :=
  (tryInducedBallEdges p.1.1 p.1.2.1 (p.2.2.1 + p.2.2.2.1)).bind fun b₁ ↦
    (tryCompApprox (p.1.1.1, b₁.toFinset, p.2.2.2.2) p.1.1.2).bind fun c₁ ↦
      if c₁ ≠ p.2.1 then none else some (p.1.1, p.2.2.2.2, p.1.2.2, b₁)

private def magicUF (all : List SRec) : List (Sym2 ℕ) :=
  all.flatMap fun rec ↦ if rec.2.1 then rec.2.2 else []

private def magicUL (p : MagicSt2 × List SRec) : List (Sym2 ℕ) :=
  listDedup (p.1.2.2.2 ++ magicUF p.2)

private def hasOuterEdgeBool (uL : List (Sym2 ℕ)) (v : ℕ) (ws : List ℕ) : Bool :=
  ws.any fun w ↦ !decide (s(v, w) ∈ uL)

private def tryBdryVerts (q : CS × List (Sym2 ℕ)) (vs : List ℕ) : Option (List ℕ) :=
  listFlatMapOpt (fun (q' : CS × List (Sym2 ℕ)) (v : ℕ) ↦
    (tryNeighbors q'.1 v).map fun ws ↦
      if hasOuterEdgeBool q'.2 v ws then [v] else []) q vs

private def tryMagicStage2 (st : MagicSt2) : Option ℕ :=
  (tryBallStableList ((st.1, st.2.2.2), st.2.1) (incidentVertsList st.2.2.2)).bind fun all ↦
    (tryBdryVerts (st.1, magicUL (st, all)) (incidentVertsList (magicUL (st, all)))).map
      fun bdryRaw ↦
        countClasses (fun es u v ↦ listEdgeReachBool es u v)
          ((magicUL (st, all)).filter fun e ↦ !decide (e ∈ st.2.2.1)) (listDedup bdryRaw)

/-- Stage-`s` bounded evaluator for `magicCompCode`. -/
def tryMagicComp (q : NatGraphCode × Sym2NatFinset × ℕ × Sym2NatFinset) (s : ℕ) : Option ℕ :=
  if q.2.2.1 = 0 then some 0
  else
    (tryMagicStage0a ((q.1, q.2.1, q.2.2.2), s.unpair.1, s.unpair.2.unpair.2.unpair.2)).bind
      fun st0 ↦
        (tryMagicStage0b (st0, q.2.2.1, s.unpair.2.unpair.1)).bind fun st1 ↦
          (tryMagicStage1 (st1, q.2.2.1, s.unpair.1, s.unpair.2.unpair.1,
            s.unpair.2.unpair.2.unpair.1)).bind tryMagicStage2

/-- Definitional unfolding of `tryMagicComp`. -/
theorem tryMagicComp_def (q : NatGraphCode × Sym2NatFinset × ℕ × Sym2NatFinset) (s : ℕ) :
    tryMagicComp q s =
      if q.2.2.1 = 0 then some 0
      else
        let r₀ := s.unpair.1
        let n₀ := s.unpair.2.unpair.1
        let k₀ := s.unpair.2.unpair.2.unpair.1
        let fuel := s.unpair.2.unpair.2.unpair.2
        if r₀ = 0 then none
        else
          (tryMinVert (q.1, fuel)).bind fun v₀ ↦
          (tryFilterEdges (q.1, fuel) q.2.2.2).bind fun eL ↦
          (tryFilterEdges (q.1, fuel) q.2.1).bind fun wL ↦
          (tryInducedBallEdges (q.1, fuel) v₀ r₀).bind fun b₀ ↦
          if b₀ = [] || !(edgeListSubsetBool eL b₀ && edgeListSubsetBool wL b₀) then none
          else
            (tryCompApprox (q.1, b₀.toFinset, n₀) fuel).bind fun c₀ ↦
            if c₀ ≠ q.2.2.1 then none
            else
              (tryInducedBallEdges (q.1, fuel) v₀ (r₀ + n₀)).bind fun b₁ ↦
              (tryCompApprox (q.1, b₁.toFinset, k₀) fuel).bind fun c₁ ↦
              if c₁ ≠ q.2.2.1 then none
              else
                (tryBallStableList (((q.1, fuel), b₁), k₀) (incidentVertsList b₁)).bind fun all ↦
                let uF := all.flatMap fun rec ↦ if rec.2.1 then rec.2.2 else []
                let uL := listDedup (b₁ ++ uF)
                (listFlatMapOpt (fun (q' : CS × List (Sym2 ℕ)) (v : ℕ) ↦
                  (tryNeighbors q'.1 v).map fun ws ↦
                    if ws.any (fun w ↦ !decide (s(v, w) ∈ q'.2)) then [v] else [])
                  ((q.1, fuel), uL) (incidentVertsList uL)).map fun bdryRaw ↦
                  countClasses (fun es u v ↦ listEdgeReachBool es u v)
                    (uL.filter fun e ↦ !decide (e ∈ eL)) (listDedup bdryRaw) := by
  by_cases hk0 : q.2.2.1 = 0
  · simp [tryMagicComp, hk0]
  · simp only [tryMagicComp, hk0, ↓reduceIte, tryMagicStage0a]
    by_cases hr0 : s.unpair.1 = 0
    · simp [hr0]
    · simp only [hr0, ↓reduceIte]
      cases tryMinVert (q.1, s.unpair.2.unpair.2.unpair.2) with
      | none => rfl
      | some v₀ =>
        simp only [Option.bind_some]
        cases tryFilterEdges (q.1, s.unpair.2.unpair.2.unpair.2) q.2.2.2 with
        | none => rfl
        | some eL =>
          simp only [Option.bind_some]
          cases tryFilterEdges (q.1, s.unpair.2.unpair.2.unpair.2) q.2.1 with
          | none => rfl
          | some wL =>
            simp only [Option.bind_some]
            cases tryInducedBallEdges (q.1, s.unpair.2.unpair.2.unpair.2) v₀ s.unpair.1 with
            | none => rfl
            | some b₀ =>
              simp only [Option.bind_some]
              by_cases hsub :
                  (b₀ = [] || !(edgeListSubsetBool eL b₀ && edgeListSubsetBool wL b₀)) = true
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h, Option.bind_none,
                  ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
              · simp only [hsub, Bool.false_eq_true, ↓reduceIte, Option.bind_some, tryMagicStage0b]
                cases tryCompApprox (q.1, b₀.toFinset, s.unpair.2.unpair.1)
                    s.unpair.2.unpair.2.unpair.2 with
                | none => rfl
                | some c₀ =>
                  simp only [Option.bind_some]
                  by_cases hc0 : c₀ = q.2.2.1
                  · simp only [hc0, ne_eq, not_true_eq_false, ↓reduceIte, Option.bind_some,
                      tryMagicStage1]
                    cases tryInducedBallEdges (q.1, s.unpair.2.unpair.2.unpair.2) v₀
                        (s.unpair.1 + s.unpair.2.unpair.1) with
                    | none => rfl
                    | some b₁ =>
                      simp only [Option.bind_some]
                      cases tryCompApprox (q.1, b₁.toFinset, s.unpair.2.unpair.2.unpair.1)
                          s.unpair.2.unpair.2.unpair.2 with
                      | none => rfl
                      | some c₁ =>
                        simp only [Option.bind_some]
                        by_cases hc1 : c₁ = q.2.2.1
                        · simp only [hc1, not_true_eq_false, ↓reduceIte, Option.bind_some,
                            tryMagicStage2, tryBdryVerts, hasOuterEdgeBool, magicUL, magicUF]
                          rfl
                        · simp [hc1]
                  · simp [hc0]

private lemma primrec_tryMagicStage0a : Primrec tryMagicStage0a :=
  have hc : Primrec fun p : (NatGraphCode × Sym2NatFinset × Sym2NatFinset) × ℕ × ℕ ↦ p.1.1 :=
    fst.comp fst
  have hW : Primrec fun p : (NatGraphCode × Sym2NatFinset × Sym2NatFinset) × ℕ × ℕ ↦ p.1.2.1 :=
    fst.comp (snd.comp fst)
  have hE : Primrec fun p : (NatGraphCode × Sym2NatFinset × Sym2NatFinset) × ℕ × ℕ ↦ p.1.2.2 :=
    snd.comp (snd.comp fst)
  have hr₀ : Primrec fun p : (NatGraphCode × Sym2NatFinset × Sym2NatFinset) × ℕ × ℕ ↦ p.2.1 :=
    fst.comp snd
  have hfuel : Primrec fun p : (NatGraphCode × Sym2NatFinset × Sym2NatFinset) × ℕ × ℕ ↦ p.2.2 :=
    snd.comp snd
  have hcs := hc.pair hfuel
  (ite (eq.comp hr₀ (const 0)) (const none) <|
    option_bind (primrec_tryMinVert.comp hcs) <|
      (option_bind (primrec₂_tryFilterEdges.comp (hcs.comp fst) (hE.comp fst)) <|
        (option_bind (primrec₂_tryFilterEdges.comp (hcs.comp (fst.comp fst))
          (hW.comp (fst.comp fst))) <|
          (option_bind (primrec_tryInducedBallEdges.comp
            ((hcs.comp (fst.comp (fst.comp fst))).pair
              ((snd.comp (fst.comp fst)).pair (hr₀.comp (fst.comp (fst.comp fst)))))) <|
            (ite (eq.comp (Primrec.or.comp (eq.comp snd (const [])).decide
              (Primrec.not.comp (Primrec.and.comp
                (primrec₂_edgeListSubsetBool.comp (snd.comp (fst.comp fst)) snd)
                (primrec₂_edgeListSubsetBool.comp (snd.comp fst) snd)))) (const true))
              (const none)
              (option_some.comp ((hcs.comp (fst.comp (fst.comp (fst.comp fst)))).pair
                ((snd.comp (fst.comp (fst.comp fst))).pair
                  ((snd.comp (fst.comp fst)).pair snd))))).to₂).to₂).to₂).to₂).of_eq
    fun _ ↦ rfl

private def checkEq0b (p : MagicSt0 × ℕ × ℕ) (c₀ : ℕ) : Option MagicSt1 :=
  if c₀ = p.2.1 then some (p.1.1, p.1.2.1, p.1.2.2.1) else none

private lemma primrec₂_checkEq0b : Primrec₂ checkEq0b :=
  (ite (eq.comp snd (fst.comp (snd.comp fst)))
    (option_some.comp ((fst.comp (fst.comp fst)).pair ((fst.comp (snd.comp (fst.comp fst))).pair
      (fst.comp (snd.comp (snd.comp (fst.comp fst)))))))
    (const none)).to₂.of_eq fun _ _ ↦ rfl

private lemma primrec_tryMagicStage0b : Primrec tryMagicStage0b := by
  have hca : Primrec fun p : MagicSt0 × ℕ × ℕ ↦
      tryCompApprox (p.1.1.1, p.1.2.2.2.toFinset, p.2.2) p.1.1.2 :=
    primrec₂_tryCompApprox.comp
      ((fst.comp (fst.comp fst)).pair
        ((primrec_listToFinset.comp (snd.comp (snd.comp (snd.comp fst)))).pair (snd.comp snd)))
      (snd.comp (fst.comp fst))
  exact (option_bind hca primrec₂_checkEq0b).of_eq fun p ↦ by
    dsimp only [tryMagicStage0b]
    cases tryCompApprox (p.1.1.1, p.1.2.2.2.toFinset, p.2.2) p.1.1.2 with
    | none => rfl
    | some c₀ =>
      simp only [Option.bind_some, checkEq0b]
      by_cases hc : c₀ = p.2.1 <;> simp [hc]

private def checkEq1 (q : (MagicSt1 × ℕ × ℕ × ℕ × ℕ) × List (Sym2 ℕ)) (c₁ : ℕ) :
    Option MagicSt2 :=
  if c₁ = q.1.2.1 then some (q.1.1.1, q.1.2.2.2.2, q.1.1.2.2, q.2) else none

private lemma primrec₂_checkEq1 : Primrec₂ checkEq1 :=
  (ite (eq.comp snd (fst.comp (snd.comp (fst.comp fst))))
    (option_some.comp ((fst.comp (fst.comp (fst.comp fst))).pair
      ((snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))).pair
        ((snd.comp (snd.comp (fst.comp (fst.comp fst)))).pair (snd.comp fst)))))
    (const none)).to₂.of_eq fun _ _ ↦ rfl

private lemma primrec_tryMagicStage1 : Primrec tryMagicStage1 := by
  have hb1 : Primrec fun p : MagicSt1 × ℕ × ℕ × ℕ × ℕ ↦
      tryInducedBallEdges p.1.1 p.1.2.1 (p.2.2.1 + p.2.2.2.1) :=
    primrec_tryInducedBallEdges.comp
      ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
        (nat_add.comp (fst.comp (snd.comp snd)) (fst.comp (snd.comp (snd.comp snd))))))
  have hca : Primrec fun q : (MagicSt1 × ℕ × ℕ × ℕ × ℕ) × List (Sym2 ℕ) ↦
      tryCompApprox (q.1.1.1.1, q.2.toFinset, q.1.2.2.2.2) q.1.1.1.2 :=
    primrec₂_tryCompApprox.comp
      ((fst.comp (fst.comp (fst.comp fst))).pair ((primrec_listToFinset.comp snd).pair
        (snd.comp (snd.comp (snd.comp (snd.comp fst))))))
      (snd.comp (fst.comp (fst.comp fst)))
  exact (option_bind hb1 (option_bind hca primrec₂_checkEq1).to₂).of_eq fun p ↦ by
    dsimp only [tryMagicStage1]
    cases tryInducedBallEdges p.1.1 p.1.2.1 (p.2.2.1 + p.2.2.2.1) with
    | none => rfl
    | some b₁ =>
      simp only [Option.bind_some]
      cases tryCompApprox (p.1.1.1, b₁.toFinset, p.2.2.2.2) p.1.1.2 with
      | none => rfl
      | some c₁ =>
        simp only [Option.bind_some, checkEq1]
        by_cases hc : c₁ = p.2.1 <;> simp [hc]

private lemma primrec_magicUF : Primrec magicUF :=
  (list_flatMap Primrec.id (ite (eq.comp (fst.comp (snd.comp snd)) (const true))
    (snd.comp (snd.comp snd)) (const [])).to₂).of_eq fun _ ↦ rfl

private lemma primrec_magicUL : Primrec magicUL :=
  primrec_listDedup.comp
    (list_append.comp (snd.comp (snd.comp (snd.comp fst))) (primrec_magicUF.comp snd))

private lemma primrec_hasOuterEdgeBool :
    Primrec fun q : (List (Sym2 ℕ) × ℕ) × List ℕ ↦ hasOuterEdgeBool q.1.1 q.1.2 q.2 :=
  (primrec_listAny_bool snd (Primrec.not.comp ((primrecRel_listMem.comp
    (primrec_sym2Mk.comp (snd.comp (fst.comp fst)) snd)
    (fst.comp (fst.comp fst))).decide)).to₂).of_eq fun _ ↦ rfl

private lemma primrec₂_tryBdryVerts : Primrec₂ tryBdryVerts :=
  have hmap := option_map (primrec₂_tryNeighbors.comp (fst.comp fst) snd)
    (ite (eq.comp (primrec_hasOuterEdgeBool.comp
      (((snd.comp (fst.comp fst)).pair (snd.comp fst)).pair snd)) (const true))
      (list_cons.comp (snd.comp fst) (const [])) (const [])).to₂
  (primrec_listFlatMapOpt hmap.to₂ fst snd).to₂.of_eq fun _ _ ↦ rfl

private def magicStage2Count (p : MagicSt2 × List SRec) (bdryRaw : List ℕ) : ℕ :=
  countClasses (fun es u v ↦ listEdgeReachBool es u v)
    ((magicUL p).filter fun e ↦ !decide (e ∈ p.1.2.2.1)) (listDedup bdryRaw)

private lemma primrec₂_magicStage2Count : Primrec₂ magicStage2Count :=
  have hflt : Primrec fun p : MagicSt2 × List SRec ↦
      (magicUL p).filter fun e ↦ !decide (e ∈ p.1.2.2.1) :=
    primrec_listFilter_bool primrec_magicUL
      (Primrec.not.comp ((primrecRel_listMem.comp snd
        (fst.comp (snd.comp (snd.comp (fst.comp fst))))).decide)).to₂
  ((primrec₂_countClasses primrec_listEdgeReachBool).comp
    (hflt.comp fst) (primrec_listDedup.comp snd)).to₂.of_eq fun _ _ ↦ rfl

private lemma primrec_tryMagicStage2 : Primrec tryMagicStage2 :=
  have hst : Primrec fun st : MagicSt2 ↦
      tryBallStableList ((st.1, st.2.2.2), st.2.1) (incidentVertsList st.2.2.2) :=
    primrec₂_tryBallStableList.comp
      ((fst.pair (snd.comp (snd.comp snd))).pair (fst.comp snd))
      (primrec_incidentVertsList.comp (snd.comp (snd.comp snd)))
  have hbdry : Primrec fun p : MagicSt2 × List SRec ↦
      tryBdryVerts (p.1.1, magicUL p) (incidentVertsList (magicUL p)) :=
    primrec₂_tryBdryVerts.comp ((fst.comp fst).pair primrec_magicUL)
      (primrec_incidentVertsList.comp primrec_magicUL)
  (option_bind hst (option_map hbdry primrec₂_magicStage2Count).to₂).of_eq fun _ ↦ rfl

/-- `tryMagicComp` is primitive recursive in `(q, s)`. -/
theorem primrec₂_tryMagicComp : Primrec₂ tryMagicComp :=
  have hq : Primrec (fun p : (NatGraphCode × Sym2NatFinset × ℕ × Sym2NatFinset) × ℕ ↦ p.1) := fst
  have hs : Primrec (fun p : (NatGraphCode × Sym2NatFinset × ℕ × Sym2NatFinset) × ℕ ↦ p.2) := snd
  have hc := fst.comp hq
  have hW := fst.comp (snd.comp hq)
  have hk := fst.comp (snd.comp (snd.comp hq))
  have hE := snd.comp (snd.comp (snd.comp hq))
  have hr₀ := fst.comp (unpair.comp hs)
  have hs₁ := snd.comp (unpair.comp hs)
  have hn₀ := fst.comp (unpair.comp hs₁)
  have hs₂ := snd.comp (unpair.comp hs₁)
  have hk₀ := fst.comp (unpair.comp hs₂)
  have hfuel := snd.comp (unpair.comp hs₂)
  (ite (eq.comp hk (const 0)) (const (some 0)) <|
    option_bind (primrec_tryMagicStage0a.comp ((hc.pair (hW.pair hE)).pair (hr₀.pair hfuel))) <|
      (option_bind (primrec_tryMagicStage0b.comp (snd.pair ((hk.comp fst).pair (hn₀.comp fst)))) <|
        (option_bind (primrec_tryMagicStage1.comp (snd.pair ((hk.comp (fst.comp fst)).pair
          ((hr₀.comp (fst.comp fst)).pair ((hn₀.comp (fst.comp fst)).pair
            (hk₀.comp (fst.comp fst))))))) <|
          (primrec_tryMagicStage2.comp snd).to₂).to₂).to₂).to₂.of_eq fun _ _ ↦ rfl

/-- Uniform partial computable function computing `G.comp E` from `(c, W, k, E)` when `c`
realizes a connected graph `G`, `W ∈ G.sepmax`, and `(k : ℕ∞) = G.ends` (Theorem 3.7). -/
def magicCompCode (q : NatGraphCode × Sym2NatFinset × ℕ × Sym2NatFinset) : Part ℕ :=
  Nat.rfindOpt (tryMagicComp q)

/-- Definitional unfolding of `magicCompCode`. -/
theorem magicCompCode_def (q : NatGraphCode × Sym2NatFinset × ℕ × Sym2NatFinset) :
    magicCompCode q = Nat.rfindOpt (tryMagicComp q) := by rw [magicCompCode]

/-- `magicCompCode` is partial recursive uniformly in `(c, W, k, E)`. -/
theorem partrec_magicCompCode : Partrec magicCompCode :=
  Partrec.rfindOpt primrec₂_tryMagicComp.to_comp

end MagicCompDef

/-! ### 4. Induced Balls and Graph Cut Properties -/

section GraphCutProperties

/-- Set of edges of `G` with both endpoints at distance `≤ r` from `v₀` in `delSG G ∅`. -/
def inducedBallEdges (G : SubNatSimpleGraph) (v₀ r : ℕ) : Set (Sym2 ℕ) :=
  {e | ∃ (hv : v₀ ∈ DelV G ∅) (u w : DelV G ∅), (delSG G ∅).edist ⟨v₀, hv⟩ u ≤ r ∧
    (delSG G ∅).edist ⟨v₀, hv⟩ w ≤ r ∧ G.graph.Adj u.1 w.1 ∧ e = s(u.1, w.1)}

/-- Membership characterization for `inducedBallEdges`. -/
@[simp]
theorem mem_inducedBallEdges_iff {G : SubNatSimpleGraph} {v₀ r : ℕ} {e : Sym2 ℕ} :
    e ∈ inducedBallEdges G v₀ r ↔
      ∃ (hv : v₀ ∈ DelV G ∅) (u w : DelV G ∅), (delSG G ∅).edist ⟨v₀, hv⟩ u ≤ r ∧
        (delSG G ∅).edist ⟨v₀, hv⟩ w ≤ r ∧ G.graph.Adj u.1 w.1 ∧ e = s(u.1, w.1) := Iff.rfl

/-- `ballEdges` agrees with `inducedBallEdges` on every realized `SubNatSimpleGraph`. -/
theorem ballEdges_eq_inducedBallEdges {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {v₀ : ℕ} (hv₀ : v₀ ∈ G.verts) (r : ℕ) :
    ballEdges G v₀ r = inducedBallEdges G v₀ r := by
  have hloc := ((realizesCode_def c G).mp hc).2.2.2
  let _ : (delSG G ∅).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc ∅ u).fintype
  have hv₀_del : v₀ ∈ DelV G ∅ := mem_delVerts.mpr hv₀
  obtain ⟨B, s, hcr, hcov, _⟩ := exists_codeReady_covering hc
    (Subtype.val '' (delSG G ∅).metricBall ⟨v₀, hv₀_del⟩ r)
    (((delSG G ∅).finite_metricBall ⟨v₀, hv₀_del⟩ r).image _) ∅
  obtain ⟨bs, hbs⟩ := tryInducedBallEdges_ready hc hv₀ fun u hu ↦
    have hu_cov := hcov u.1 ⟨u, (delSG G ∅).mem_metricBall_iff.mpr hu, rfl⟩
    tryNeighbors_ready hc hcr hu_cov.1 hu_cov.2
  have h1 := (tryInducedBallEdges_eq_some hc hv₀ hbs).2
  have hbs' := hbs
  rw [tryInducedBallEdges_def] at hbs'
  obtain ⟨vs, hvs, hinc⟩ := Option.bind_eq_some_iff.mp hbs'
  obtain ⟨_, hmem⟩ := tryIncidentEdgesBy_eq_some hc hinc
  have hve := tryBfsVerts_eq_some hc hv₀ (F := ∅) (by simp) hvs
  ext e
  refine ⟨fun he ↦ ?_, fun ⟨_, u, w, hdu, hdw, hadj, heq⟩ ↦ ?_⟩
  · obtain ⟨u, hu, w, hadj, hw, rfl⟩ := (hmem e).mp ((h1 e).mpr he)
    obtain ⟨huV, hdu⟩ := (hve u).mp hu
    obtain ⟨hwV, hdw⟩ := (hve w).mp (decide_eq_true_eq.mp hw)
    exact ⟨hv₀_del, ⟨u, huV⟩, ⟨w, hwV⟩, hdu, hdw, hadj, rfl⟩
  · exact (h1 e).mp (heq ▸ (hmem _).mpr ⟨u.1, (hve u.1).mpr ⟨u.2, hdu⟩, w.1, hadj,
      decide_eq_true ((hve w.1).mpr ⟨w.2, hdw⟩), rfl⟩)

/-- Deleting fewer edges does not increase extended distance in `delSG`. -/
theorem delSG_edist_le_of_subset {G : SubNatSimpleGraph} {F₁ F₂ : Set (Sym2 ℕ)}
    (h : F₁ ⊆ F₂) (u v : DelV G F₂) :
    (delSG G F₁).edist ⟨u.1, mem_delVerts.mpr (mem_delVerts.mp u.2)⟩
      ⟨v.1, mem_delVerts.mpr (mem_delVerts.mp v.2)⟩ ≤ (delSG G F₂).edist u v := by
  by_cases htop : (delSG G F₂).edist u v = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨p, hp⟩ := (delSG G F₂).exists_walk_of_edist_ne_top htop
    suffices hwalk : ∀ {a b : DelV G F₂} (q : (delSG G F₂).Walk a b),
        ∃ q' : (delSG G F₁).Walk ⟨a.1, mem_delVerts.mpr (mem_delVerts.mp a.2)⟩
          ⟨b.1, mem_delVerts.mpr (mem_delVerts.mp b.2)⟩, q'.length = q.length by
      obtain ⟨p', hp'⟩ := hwalk p
      exact ((delSG G F₁).edist_le p').trans (by rw [hp', hp])
    intro a b q; induction q with
    | nil => exact ⟨.nil, rfl⟩
    | @cons a x b hadj _ ih =>
      obtain ⟨q', hq'⟩ := ih
      exact ⟨SimpleGraph.Walk.cons (delSG_adj.mpr ⟨(delSG_adj.mp hadj).1,
        fun h1 ↦ (delSG_adj.mp hadj).2 (h h1)⟩) q',
        congrArg (· + 1) hq'⟩

/-- Monotonicity of `deleteEdges` under edge-set inclusion. -/
theorem deleteEdges_le_of_subset {G : SubNatSimpleGraph} {F₁ F₂ : Set (Sym2 ℕ)} (h : F₁ ⊆ F₂) :
    G.toGraph.deleteEdges F₂ ≤ G.toGraph.deleteEdges F₁ :=
  ⟨fun _ hx ↦ mem_delVerts.mpr (mem_delVerts.mp hx), fun e x y hl ↦ by
    rw [Graph.deleteEdges_isLink] at hl ⊢
    exact ⟨hl.1, fun h1 ↦ hl.2 (h h1)⟩⟩

/-- Reachability in `G \ F₂` implies reachability in `G \ F₁` whenever `F₁ ⊆ F₂`. -/
theorem deleteEdges_reachable_mono {G : SubNatSimpleGraph} {F₁ F₂ : Set (Sym2 ℕ)}
    (h : F₁ ⊆ F₂) {u v : ℕ} (hreach : (G.toGraph.deleteEdges F₂).Reachable u v) :
    (G.toGraph.deleteEdges F₁).Reachable u v :=
  Graph.Reachable.mono (deleteEdges_le_of_subset h) hreach

/-- Every edge of `inducedBallEdges G v₀ r` belongs to `E(G.toGraph)`. -/
theorem inducedBallEdges_subset_edgeSet (G : SubNatSimpleGraph) (v₀ r : ℕ) :
    inducedBallEdges G v₀ r ⊆ E(G.toGraph) := by
  rintro e ⟨_, u, w, _, _, hadj, rfl⟩
  rw [G.edgeSet_toGraph, SimpleGraph.mem_edgeSet]; exact hadj

/-- `inducedBallEdges G v₀ r` is monotone in `r`. -/
theorem inducedBallEdges_mono (G : SubNatSimpleGraph) (v₀ : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    inducedBallEdges G v₀ r₁ ⊆ inducedBallEdges G v₀ r₂ := by
  rintro e ⟨hv, u, w, hu, hw, hadj, he⟩
  exact ⟨hv, u, w, hu.trans (by exact_mod_cast h), hw.trans (by exact_mod_cast h), hadj, he⟩

/-- Any vertex incident to `inducedBallEdges G v₀ r` lies at distance `≤ r` from `v₀`. -/
theorem edist_le_of_mem_incidentVerts_inducedBallEdges {G : SubNatSimpleGraph} {v₀ r u : ℕ}
    (hu : u ∈ incidentVerts G (inducedBallEdges G v₀ r)) :
    ∃ (hv₀ : v₀ ∈ DelV G ∅) (huV : u ∈ DelV G ∅), (delSG G ∅).edist ⟨v₀, hv₀⟩ ⟨u, huV⟩ ≤ r := by
  obtain ⟨e, ⟨heB, _⟩, w, hlink⟩ := mem_incidentVerts_iff.mp hu
  obtain ⟨hv₀, a, b, ha, hb, _, heq⟩ := heB
  obtain ⟨_, _, _, heq2⟩ := G.toGraph_isLink.mp hlink
  rcases Sym2.eq_iff.mp (heq.symm.trans heq2) with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact ⟨hv₀, h1 ▸ a.2, h1 ▸ ha⟩
  · exact ⟨hv₀, h2 ▸ b.2, h2 ▸ hb⟩

/-- All edges along a walk whose support stays within distance `r` of `v₀` lie in
`inducedBallEdges G v₀ r`. -/
theorem walk_edges_mem_inducedBallEdges {G : SubNatSimpleGraph} {v₀ r : ℕ} {hv₀ : v₀ ∈ DelV G ∅}
    {a b : DelV G ∅} (p : (delSG G ∅).Walk a b)
    (hsupp : ∀ z ∈ p.support, (delSG G ∅).edist ⟨v₀, hv₀⟩ z ≤ r) :
    ∀ e ∈ p.edges, e.map Subtype.val ∈ inducedBallEdges G v₀ r := by
  induction p with
  | nil => simp
  | @cons a x b hadj q ih =>
    intro e he; simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨hv₀, a, x, hsupp a (by simp), hsupp x (by simp), (delSG_adj.mp hadj).1, rfl⟩
    · exact ih (fun z hz ↦ hsupp z (by simp [hz])) e he

/-- Every vertex on a walk `p` from `a` to `b` has distance `≤ edist v₀ a + p.length` from `v₀`. -/
theorem walk_support_edist_le {V : Type*} {H : SimpleGraph V} {v₀ a b : V} {r : ℕ}
    (p : H.Walk a b) (hlen : H.edist v₀ a + p.length ≤ r) :
    ∀ z ∈ p.support, H.edist v₀ z ≤ r := by
  classical
  intro z hz
  have h1 : H.edist a z ≤ (p.takeUntil z hz).length := H.edist_le _
  have h2 : (p.takeUntil z hz).length ≤ p.length := p.length_takeUntil_le_length hz
  exact (H.edist_triangle (v :=
    a)).trans ((add_le_add_right (h1.trans (by exact_mod_cast h2)) _).trans hlen)

/-- In a connected graph, every connected component of `G \ F` (when `F ∩ E(G) ≠ ∅`) contains a
vertex incident to `F`. -/
theorem exists_incidentVert_of_nonempty_comp {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected) {F : Set (Sym2 ℕ)} (hFne : (F ∩ E(G.toGraph)).Nonempty)
    (C : (G.toGraph.deleteEdges F).ConnectedComponent) :
    ∃ u ∈ V(C.1), u ∈ incidentVerts G F := by
  obtain ⟨u₀, hu₀C⟩ := C.2.nonempty
  obtain ⟨e₀, he₀F, he₀G⟩ := hFne
  obtain ⟨vE, _, hvE⟩ := G.toGraph.exists_isLink_of_mem_edgeSet he₀G
  have hvE_inc := mem_incidentVerts_iff.mpr ⟨e₀, ⟨he₀F, he₀G⟩, hvE.inc_left⟩
  have aux {a b : ℕ} (p : G.toGraph.Walk a b) : a ∈ V(C.1) → b ∈ incidentVerts G F →
      ∃ u ∈ V(C.1), u ∈ incidentVerts G F := by
    induction p with
    | nil => exact fun ha hb ↦ ⟨_, ha, hb⟩
    | @cons a _ _ e hax _ ih =>
      intro ha hb; by_cases heF : e ∈ F
      · exact ⟨a, ha, mem_incidentVerts_iff.mpr ⟨e, ⟨heF, hax.edge_mem⟩, hax.inc_left⟩⟩
      · exact ih (C.2.isClosedSubgraph.mem_vertexSet_of_reachable ha
          ((Graph.deleteEdges_isLink ..).mpr ⟨hax, heF⟩).reachable) hb
  exact (hconn.reachable (Graph.deleteEdges_le.vertexSet_mono (C.2.le.vertexSet_mono hu₀C))
    (G.vertexSet_toGraph ▸ incidentVerts_subset_verts hvE_inc)).elim fun p ↦ aux p hu₀C hvE_inc

/-- An edge linking two vertices in a connected component `C` belongs to `E(C.1)`. -/
theorem mem_edgeSet_connectedComponent_of_isLink {H : Graph ℕ (Sym2 ℕ)}
    {C : H.ConnectedComponent} {e : Sym2 ℕ} {x y : ℕ} (hl : H.IsLink e x y)
    (hx : x ∈ V(C.1)) (hy : y ∈ V(C.1)) : e ∈ E(C.1) := by
  have heq : C = Graph.ConnectedComponent.ofSimple C.toSimple := C.ofSimple_toSimple.symm
  rw [heq, Graph.ConnectedComponent.coe_ofSimple]
  exact ((Graph.connectedComponentSubgraph_isLink C.toSimple e x y).mpr ⟨hl, by
    simpa [← Graph.vertexSet_connectedComponentSubgraph, ← Graph.ConnectedComponent.coe_ofSimple,
      C.ofSimple_toSimple] using ⟨hx, hy⟩⟩).edge_mem

/-- When `walkEdgeSet G F v` stabilizes at step `k`, `walkEdgeSet G F v (k + 1)` equals the edge
set of the connected component of `v` in `G \ F`. -/
theorem walkEdgeSet_eq_edgeSet_comp_of_stable {G : SubNatSimpleGraph} {F : Set (Sym2 ℕ)}
    {v k : ℕ} (hv : v ∈ DelV G F) (hst : walkEdgeSet G F v k = walkEdgeSet G F v (k + 1)) :
    walkEdgeSet G F v (k + 1) =
      E(((G.toGraph.deleteEdges F).connectedComponentOf v hv).1) := by
  let C := (G.toGraph.deleteEdges F).connectedComponentOf v hv
  ext e; rw [walkEdgeSet_succ]; constructor
  · rintro ⟨_, u, hu_ed, w, hl⟩
    have huC : u.1 ∈ V(C.1) := (Graph.mem_vertexSet_connectedComponentOf_iff hv).mpr
      (delSG_reachable_iff.mp (SimpleGraph.edist_ne_top_iff_reachable.mp
        (lt_of_le_of_lt hu_ed (ENat.natCast_lt_top k)).ne))
    have hwC : w ∈ V(C.1) := C.2.isClosedSubgraph.mem_vertexSet_of_reachable huC hl.reachable
    exact mem_edgeSet_connectedComponent_of_isLink hl huC hwC
  · intro he
    obtain ⟨x, y, hl⟩ := C.1.exists_isLink_of_mem_edgeSet he
    have hl' : (G.toGraph.deleteEdges F).IsLink e x y := Graph.IsLink.mono C.2.le hl
    have hxC : x ∈ V(C.1) := hl.left_mem
    have hreach : (delSG G F).Reachable ⟨v, hv⟩ ⟨x, hl'.left_mem⟩ :=
      delSG_reachable_iff.mpr ((Graph.mem_vertexSet_connectedComponentOf_iff hv).mp hxC)
    exact ⟨hv, ⟨x, hl'.left_mem⟩, (walkEdgeSet_stable_imp hv hst).2.1 _ hreach, y, hl'⟩

/-- Union of edges lying in finite connected components of `G \ U₁`. -/
def finiteCompEdgeSet (G : SubNatSimpleGraph) (U₁ : Set (Sym2 ℕ)) : Set (Sym2 ℕ) :=
  {e | ∃ (v : ℕ) (hv : v ∈ DelV G U₁),
    ¬ E(((G.toGraph.deleteEdges U₁).connectedComponentOf v hv).1).Infinite ∧
    e ∈ E(((G.toGraph.deleteEdges U₁).connectedComponentOf v hv).1)}

/-- Membership characterization for `finiteCompEdgeSet`. -/
@[simp]
theorem mem_finiteCompEdgeSet_iff {G : SubNatSimpleGraph} {U₁ : Set (Sym2 ℕ)} {e : Sym2 ℕ} :
    e ∈ finiteCompEdgeSet G U₁ ↔
      ∃ (v : ℕ) (hv : v ∈ DelV G U₁),
        ¬ E(((G.toGraph.deleteEdges U₁).connectedComponentOf v hv).1).Infinite ∧
        e ∈ E(((G.toGraph.deleteEdges U₁).connectedComponentOf v hv).1) := Iff.rfl

/-- Every edge of `finiteCompEdgeSet G U₁` belongs to `E(G.toGraph)`. -/
theorem finiteCompEdgeSet_subset_edgeSet (G : SubNatSimpleGraph) (U₁ : Set (Sym2 ℕ)) :
    finiteCompEdgeSet G U₁ ⊆ E(G.toGraph) := by
  rintro e ⟨v, hv, _, he⟩
  exact Graph.deleteEdges_le.edgeSet_mono
    (((G.toGraph.deleteEdges U₁).connectedComponentOf v hv).2.le.edgeSet_mono he)

/-- Every infinite component of `G \ U₁` survives intact in `G \ (U₁ ∪ finiteCompEdgeSet G U₁)`. -/
theorem inf_comp_le_deleteEdges_union {G : SubNatSimpleGraph} {U₁ : Set (Sym2 ℕ)}
    {D : (G.toGraph.deleteEdges U₁).ConnectedComponent} (hinf : E(D.1).Infinite) :
    D.1 ≤ G.toGraph.deleteEdges (U₁ ∪ finiteCompEdgeSet G U₁) := by
  refine ⟨fun _ hx ↦ mem_delVerts.mpr (mem_delVerts.mp (D.2.le.vertexSet_mono hx)),
    fun e x y hl ↦ ?_⟩
  have hl1 : (G.toGraph.deleteEdges U₁).IsLink e x y := Graph.IsLink.mono D.2.le hl
  rw [Graph.deleteEdges_isLink] at hl1 ⊢
  refine ⟨hl1.1, fun hu ↦ hu.elim hl1.2 ?_⟩
  rintro ⟨v, hv, hfin, heC⟩
  obtain ⟨x', y', hlC⟩ :=
    ((G.toGraph.deleteEdges U₁).connectedComponentOf v hv).1.exists_isLink_of_mem_edgeSet heC
  have hlC' : G.toGraph.IsLink e x' y' :=
    Graph.IsLink.mono Graph.deleteEdges_le
      (Graph.IsLink.mono (((G.toGraph.deleteEdges U₁).connectedComponentOf v hv).2.le) hlC)
  have hx_mem : x ∈ V(((G.toGraph.deleteEdges U₁).connectedComponentOf v hv).1) := by
    rcases hl1.1.left_eq_or_eq hlC' with h | h
    · exact h ▸ hlC.left_mem
    · exact h ▸ hlC.right_mem
  have hcomp_eq : D = (G.toGraph.deleteEdges U₁).connectedComponentOf v hv :=
    Graph.ConnectedComponent.eq_of_mem_of_mem hl.left_mem hx_mem
  exact hfin (hcomp_eq ▸ hinf)

/-- If `v ∈ DelV G U₁` has an adjacent edge outside `U₁ ∪ finiteCompEdgeSet G U₁`, its component in
`G \ U₁` has infinitely many edges. -/
theorem incident_not_mem_imp_inf_comp {G : SubNatSimpleGraph} {U₁ : Set (Sym2 ℕ)}
    {v w : ℕ} (hv : v ∈ DelV G U₁) (hadj : G.graph.Adj v w)
    (hnot : s(v, w) ∉ U₁ ∪ finiteCompEdgeSet G U₁) :
    E(((G.toGraph.deleteEdges U₁).connectedComponentOf v hv).1).Infinite := by
  by_cases hfin : ¬ E(((G.toGraph.deleteEdges U₁).connectedComponentOf v hv).1).Infinite
  · exfalso
    apply hnot; right
    refine ⟨v, hv, hfin, ?_⟩
    let C := (G.toGraph.deleteEdges U₁).connectedComponentOf v hv
    have hvC : v ∈ V(C.1) := Graph.mem_vertexSet_connectedComponentOf_self hv
    have hl : (G.toGraph.deleteEdges U₁).IsLink s(v, w) v w :=
      (Graph.deleteEdges_isLink ..).mpr ⟨G.toGraph_isLink.mpr
        ⟨mem_delVerts.mp hv, (G.mem_of_adj hadj).2, hadj, rfl⟩, fun h ↦ hnot (.inl h)⟩
    have hwC : w ∈ V(C.1) := C.2.isClosedSubgraph.mem_vertexSet_of_reachable hvC hl.reachable
    exact mem_edgeSet_connectedComponent_of_isLink hl hvC hwC
  · exact not_not.mp hfin

/-- Either a walk in `delSG G ∅` avoids `U₀` completely, or its last edge in `U₀` yields a shorter
suffix starting at `incidentVerts G U₀` that avoids `U₀`. -/
theorem walk_trim_last_in {G : SubNatSimpleGraph} {U₀ : Set (Sym2 ℕ)}
    {x y : DelV G ∅} (q : (delSG G ∅).Walk x y) :
    (∀ a b, (delSG G ∅).Adj a b → s(a.1, b.1) ∈ q.edges.map (Sym2.map Subtype.val) →
      s(a.1, b.1) ∉ U₀) ∨
    ∃ (u' : DelV G ∅) (q_suf : (delSG G ∅).Walk u' y),
      u'.1 ∈ incidentVerts G U₀ ∧
      q_suf.length < q.length ∧
      (∀ z ∈ q_suf.support, z ∈ q.support) ∧
      (∀ a b, (delSG G ∅).Adj a b → s(a.1, b.1) ∈ q_suf.edges.map (Sym2.map Subtype.val) →
        s(a.1, b.1) ∉ U₀) := by
  induction q with
  | nil => exact .inl (by simp)
  | @cons x z y hadj q' ih =>
    rcases ih with hno | ⟨u', q_suf, hu', hlen, hsupp, hno⟩
    · by_cases hxz : s(x.1, z.1) ∈ U₀
      · have hlink : G.toGraph.IsLink s(x.1, z.1) x.1 z.1 :=
          G.toGraph_isLink.mpr ⟨mem_delVerts.mp x.2, mem_delVerts.mp z.2,
            (delSG_adj.mp hadj).1, rfl⟩
        have hz_inc : z.1 ∈ incidentVerts G U₀ :=
          mem_incidentVerts_iff.mpr ⟨s(x.1, z.1), ⟨hxz, hlink.edge_mem⟩, hlink.inc_right⟩
        exact .inr ⟨z, q', hz_inc, by simp, fun w hw ↦ by simp [hw], hno⟩
      · refine .inl fun a b hab he ↦ ?_
        simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.mem_cons] at he
        rcases he with he | he
        · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hxz
          · rw [h1, h2, Sym2.eq_swap]; exact hxz
        · exact hno a b hab he
    · exact .inr ⟨u', q_suf, hu', by simp; omega, fun w hw ↦ by simp [hsupp w hw], hno⟩

/-- A walk in `delSG G ∅` whose mapped edges lie in `U'` witnesses `EqvGen` connectivity in `U'`. -/
theorem eqvGen_of_walk_edges {G : SubNatSimpleGraph} {U' : Set (Sym2 ℕ)}
    {a b : DelV G ∅} (p : (delSG G ∅).Walk a b)
    (h : ∀ u v, (delSG G ∅).Adj u v → s(u.1, v.1) ∈ p.edges.map (Sym2.map Subtype.val) →
      s(u.1, v.1) ∈ U') :
    Relation.EqvGen (fun x y ↦ s(x, y) ∈ U') a.1 b.1 := by
  let R : ℕ → ℕ → Prop := fun x y ↦ s(x, y) ∈ U'
  change Relation.EqvGen R a.1 b.1
  induction p with
  | nil => exact Relation.EqvGen.refl (r := R) _
  | @cons a z b hadj q ih =>
    exact Relation.EqvGen.trans a.1 z.1 b.1
      (Relation.EqvGen.rel (r := R) a.1 z.1 (h a z hadj (by simp)))
      (ih fun u v huv he ↦ h u v huv (by simp [he]))

/-- Lift a walk in `delSG G F` to `delSG G ∅` preserving mapped edges and support. -/
theorem walk_delSG_empty_of_delSG {G : SubNatSimpleGraph} {F : Set (Sym2 ℕ)}
    {a b : DelV G F} (p : (delSG G F).Walk a b) :
    ∃ q : (delSG G ∅).Walk ⟨a.1, mem_delVerts.mpr (mem_delVerts.mp a.2)⟩
      ⟨b.1, mem_delVerts.mpr (mem_delVerts.mp b.2)⟩,
      q.edges.map (Sym2.map Subtype.val) = p.edges.map (Sym2.map Subtype.val) ∧
      q.support.map Subtype.val = p.support.map Subtype.val := by
  induction p with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | @cons a z b hadj r ih =>
    obtain ⟨q, hq_edges, hq_supp⟩ := ih
    have hadj0 : (delSG G ∅).Adj ⟨a.1, mem_delVerts.mpr (mem_delVerts.mp a.2)⟩
        ⟨z.1, mem_delVerts.mpr (mem_delVerts.mp z.2)⟩ :=
      delSG_adj.mpr ⟨(delSG_adj.mp hadj).1, Set.notMem_empty _⟩
    exact ⟨.cons hadj0 q, by simp [hq_edges], by simp [hq_supp]⟩

/-- Every edge traversed by a walk in `delSG G F` avoids `F`. -/
theorem walk_edges_not_mem {G : SubNatSimpleGraph} {F : Set (Sym2 ℕ)}
    {a b : DelV G F} (p : (delSG G F).Walk a b) :
    ∀ e ∈ p.edges.map (Sym2.map Subtype.val), e ∉ F := by
  induction p with
  | nil => simp
  | @cons a z b hadj q ih =>
    intro e he; simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact (delSG_adj.mp hadj).2
    · exact ih e he

/-- A walk in `delSG G ∅` avoiding `F` gives reachability in `G \ F`. -/
theorem delSG_reachable_of_walk_not_mem {G : SubNatSimpleGraph} {F : Set (Sym2 ℕ)}
    {a b : DelV G ∅} (p : (delSG G ∅).Walk a b)
    (h : ∀ u v, (delSG G ∅).Adj u v → s(u.1, v.1) ∈ p.edges.map (Sym2.map Subtype.val) →
      s(u.1, v.1) ∉ F) :
    (G.toGraph.deleteEdges F).Reachable a.1 b.1 := by
  induction p with
  | nil => exact Graph.Reachable.refl (mem_delVerts.mpr (mem_delVerts.mp (Subtype.prop _)))
  | @cons a z b hadj q ih =>
    exact ((Graph.deleteEdges_isLink ..).mpr ⟨G.toGraph_isLink.mpr
      ⟨mem_delVerts.mp a.2, mem_delVerts.mp z.2, (delSG_adj.mp hadj).1, rfl⟩,
      h a z hadj (by simp)⟩).reachable.trans
      (ih fun u v huv he ↦ h u v huv (by simp [he]))

/-- Segment-replacement lemma (Theorem 3.7): if `u, v ∈ bdry` are reachable in `G \ F_E`, and
any two `bdry`-vertices reachable in `G \ U` are linked inside `U \ F_E`, then `u` and `v` are
linked inside `U \ F_E`. -/
theorem eqvGen_sdiff_of_walk_deleteEdges {G : SubNatSimpleGraph}
    {U F_E : Set (Sym2 ℕ)} {bdry : Set ℕ}
    (hbdry_sub : ∀ v ∈ bdry, v ∈ incidentVerts G U)
    (hbdry_mk : ∀ v, v ∈ incidentVerts G U →
      (∃ w, G.graph.Adj v w ∧ s(v, w) ∉ U) → v ∈ bdry)
    (hbridge : ∀ {u v : ℕ}, u ∈ bdry → v ∈ bdry →
      (G.toGraph.deleteEdges U).Reachable u v →
      Relation.EqvGen (fun a b ↦ s(a, b) ∈ U \ F_E) u v)
    {u v : ℕ} (hu : u ∈ bdry) (hv : v ∈ bdry)
    (hreach : (G.toGraph.deleteEdges F_E).Reachable u v) :
    Relation.EqvGen (fun a b ↦ s(a, b) ∈ U \ F_E) u v := by
  let R_E : ℕ → ℕ → Prop := fun a b ↦ s(a, b) ∈ U \ F_E
  have hsplit_in : ∀ {x y : ℕ} (q : (G.toGraph.deleteEdges F_E).Walk x y),
      x ∈ incidentVerts G U →
      ((∀ e ∈ q.edges, e ∈ U) ∧ Relation.EqvGen R_E x y) ∨
      ∃ (z w : ℕ) (e : Sym2 ℕ) (q₁ : (G.toGraph.deleteEdges F_E).Walk x z)
        (hl : (G.toGraph.deleteEdges F_E).IsLink e z w)
        (q₂ : (G.toGraph.deleteEdges F_E).Walk w y),
        Relation.EqvGen R_E x z ∧ z ∈ incidentVerts G U ∧ e ∉ U ∧
        q₁.length + 1 + q₂.length = q.length := by
    intro x y q; induction q with
    | nil => exact fun _ ↦ .inl ⟨by simp, Relation.EqvGen.refl (r := R_E) _⟩
    | @cons x z' y e hl q' ih =>
      intro hx
      by_cases heU : e ∈ U
      · have hl0 := hl
        rw [Graph.deleteEdges_isLink, G.toGraph_isLink] at hl0
        obtain ⟨⟨hxG, hzG, hxz, rfl⟩, heFE⟩ := hl0
        have hlink : G.toGraph.IsLink s(x, z') x z' :=
          G.toGraph_isLink.mpr ⟨hxG, hzG, hxz, rfl⟩
        have hz_inc : z' ∈ incidentVerts G U :=
          mem_incidentVerts_iff.mpr ⟨s(x, z'), ⟨heU, hlink.edge_mem⟩, hlink.inc_right⟩
        have hrel_xz : Relation.EqvGen R_E x z' :=
          Relation.EqvGen.rel (r := R_E) x z' ⟨heU, heFE⟩
        rcases ih hz_inc with ⟨hq'U, hrel_zy⟩ | ⟨z, w, e₀, q₁, hl₀, q₂, hrel_zz, hz0, he₀U, hlen⟩
        · refine .inl ⟨fun e' he' ↦ ?_, Relation.EqvGen.trans x z' y hrel_xz hrel_zy⟩
          rw [Graph.Walk.edges_cons, List.mem_cons] at he'
          exact he'.elim (· ▸ heU) (hq'U e')
        · exact .inr ⟨z, w, e₀, Graph.Walk.cons s(x, z') hl q₁, hl₀, q₂,
            Relation.EqvGen.trans x z' z hrel_xz hrel_zz, hz0, he₀U,
            by simp only [Graph.Walk.length_cons]; omega⟩
      · exact .inr ⟨x, z', e, .nil, hl, q', Relation.EqvGen.refl (r := R_E) _, hx, heU,
          by simp only [Graph.Walk.length_cons, Graph.Walk.length_nil]; omega⟩
  have hsplit_out : ∀ {x y : ℕ} (q : (G.toGraph.deleteEdges F_E).Walk x y),
      (∃ u₀, G.graph.Adj x u₀ ∧ s(x, u₀) ∉ U) →
      ((∀ e ∈ q.edges, e ∉ U) ∧ (G.toGraph.deleteEdges U).Reachable x y) ∨
      ∃ (z w : ℕ) (e : Sym2 ℕ) (q₁ : (G.toGraph.deleteEdges F_E).Walk x z)
        (hl : (G.toGraph.deleteEdges F_E).IsLink e z w)
        (q₂ : (G.toGraph.deleteEdges F_E).Walk w y),
        (G.toGraph.deleteEdges U).Reachable x z ∧
        (∃ u₀, G.graph.Adj z u₀ ∧ s(z, u₀) ∉ U) ∧
        e ∈ U ∧ q₁.length + 1 + q₂.length = q.length := by
    intro x y q; induction q with
    | nil =>
      rintro ⟨u₀, hxu₀, _⟩
      exact .inl ⟨by simp, Graph.Reachable.refl (mem_delVerts.mpr (G.mem_of_adj hxu₀).1)⟩
    | @cons x z' y e hl q' ih =>
      intro hprev
      by_cases heU : e ∈ U
      · exact .inr ⟨x, z', e, .nil, hl, q',
          Graph.Reachable.refl (mem_delVerts.mpr (mem_delVerts.mp hl.left_mem)),
          hprev, heU, by simp only [Graph.Walk.length_cons, Graph.Walk.length_nil]; omega⟩
      · have hlU : (G.toGraph.deleteEdges U).IsLink e x z' :=
          (Graph.deleteEdges_isLink ..).mpr ⟨Graph.IsLink.mono Graph.deleteEdges_le hl, heU⟩
        have hl0 := hl
        rw [Graph.deleteEdges_isLink, G.toGraph_isLink] at hl0
        obtain ⟨⟨_, _, hxz, rfl⟩, _⟩ := hl0
        have hprev' : ∃ u₀, G.graph.Adj z' u₀ ∧ s(z', u₀) ∉ U :=
          ⟨x, hxz.symm, Sym2.eq_swap ▸ heU⟩
        rcases ih hprev' with ⟨hq'U, hreach_zy⟩ | ⟨z, w, e₀, q₁, hl₀, q₂, hreach_zz, hprev_z, he₀U,
          hlen⟩
        · refine .inl ⟨fun e' he' ↦ ?_, hlU.reachable.trans hreach_zy⟩
          rw [Graph.Walk.edges_cons, List.mem_cons] at he'
          exact he'.elim (· ▸ heU) (hq'U e')
        · exact .inr ⟨z, w, e₀, Graph.Walk.cons s(x, z') hl q₁, hl₀, q₂,
            hlU.reachable.trans hreach_zz, hprev_z, he₀U,
            by simp only [Graph.Walk.length_cons]; omega⟩
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
  suffices hind : ∀ n (a b : ℕ) (q : (G.toGraph.deleteEdges F_E).Walk a b),
      q.length ≤ n → a ∈ incidentVerts G U → b ∈ bdry → Relation.EqvGen R_E a b from
    hind p.length u v p le_rfl (hbdry_sub u hu) hv
  intro n; induction n with
  | zero =>
    intro a b q hlen _ _
    obtain rfl := Graph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact Relation.EqvGen.refl (r := R_E) a
  | succ n ih =>
    intro a b q hlen ha hb
    rcases hsplit_in q ha with ⟨_, hrel⟩ | ⟨z, w, e, q₁, hl, q₂, hrel_az, hz_inc, heU, hlen1⟩
    · exact hrel
    · have hlU : (G.toGraph.deleteEdges U).IsLink e z w :=
        (Graph.deleteEdges_isLink ..).mpr ⟨Graph.IsLink.mono Graph.deleteEdges_le hl, heU⟩
      rw [Graph.deleteEdges_isLink, G.toGraph_isLink] at hl
      obtain ⟨⟨_, _, hzw, rfl⟩, _⟩ := hl
      have hz_bdry : z ∈ bdry := hbdry_mk z hz_inc ⟨w, hzw, heU⟩
      have hprev_w : ∃ u₀, G.graph.Adj w u₀ ∧ s(w, u₀) ∉ U :=
        ⟨z, hzw.symm, Sym2.eq_swap ▸ heU⟩
      rcases hsplit_out q₂ hprev_w with ⟨_, hreach_wb⟩ |
          ⟨z', w', e', r₁, hl', r₂, hreach_wz', hprev_z', he'U, hlen2⟩
      · exact Relation.EqvGen.trans a z b hrel_az
          (hbridge hz_bdry hb (hlU.reachable.trans hreach_wb))
      · rw [Graph.deleteEdges_isLink, G.toGraph_isLink] at hl'
        obtain ⟨⟨hz'G, hw'G, hz'w', rfl⟩, he'FE⟩ := hl'
        have hlink' : G.toGraph.IsLink s(z', w') z' w' :=
          G.toGraph_isLink.mpr ⟨hz'G, hw'G, hz'w', rfl⟩
        have hz'_inc : z' ∈ incidentVerts G U :=
          mem_incidentVerts_iff.mpr ⟨s(z', w'), ⟨he'U, hlink'.edge_mem⟩, hlink'.inc_left⟩
        have hw'_inc : w' ∈ incidentVerts G U :=
          mem_incidentVerts_iff.mpr ⟨s(z', w'), ⟨he'U, hlink'.edge_mem⟩, hlink'.inc_right⟩
        have hz'_bdry : z' ∈ bdry := hbdry_mk z' hz'_inc hprev_z'
        have hrel_zz' : Relation.EqvGen R_E z z' :=
          hbridge hz_bdry hz'_bdry (hlU.reachable.trans hreach_wz')
        have hrel_z'w' : Relation.EqvGen R_E z' w' :=
          Relation.EqvGen.rel (r := R_E) z' w' ⟨he'U, he'FE⟩
        exact Relation.EqvGen.trans a z b hrel_az
          (Relation.EqvGen.trans z z' b hrel_zz'
            (Relation.EqvGen.trans z' w' b hrel_z'w' (ih w' b r₂ (by omega) hw'_inc hb)))

end GraphCutProperties

end Papers.arxiv_2409_03113
