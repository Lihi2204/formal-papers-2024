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

public import Papers.arxiv_2409_03113.SeparationMultiEval

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Computability.Primrec.Code
import Mathlib.Computability.PartrecCode
import TauCeti.Computability.Enumeration.Code

/-!
# Partial Computable Solver `magicCompMultiCode` for Finite-Ended Multigraphs

Formalizes basic `sepmax` properties for finite-ended multigraphs and the uniform partial
computable solver `magicCompMultiCode` (Theorem 3.5 `\label{thm:magic_function}` via Section 5
Remark `L744–L746`) from *Paths, Ends and The Separation Problem for Infinite Graphs*
(`arXiv:2409.03113`, `main.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Encodable Denumerable Set
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Basic `sepmax` Properties for Multigraphs -/

section SepmaxMulti

/-- Every connected multigraph with finitely many ends admits a maximally separating finite
edge set (`M.sepmax.Nonempty`). -/
theorem exists_mem_sepmax_multi_of_ends_lt_top {M : NatMultiGraph}
    (hconn : M.toGraph.Connected) (hends : M.ends < ⊤) : M.sepmax.Nonempty := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hends.ne
  rw [NatMultiGraph.ends_def] at hm
  cases m with
  | zero =>
    exact ⟨∅, (NatMultiGraph.sepmax_def M ▸ Graph.mem_sepmaxSet_iff).mpr
      ⟨empty_subset _, finite_empty, le_antisymm
        (M.toGraph.infCompCount_le_edgeEndCount (F := ∅) finite_empty)
        (hm ▸ (zero_le : (0 : ℕ∞) ≤ _))⟩⟩
  | succ k =>
    by_contra hnot
    have hle : M.toGraph.edgeEndCount ≤ k := by
      rw [Graph.edgeEndCount_le_iff]; intro F hFE hFfin; by_contra hlt
      have hcast := hconn.cast_compCountNat_eq hFfin; rw [← hcast] at hlt
      have hge : ((k + 1 : ℕ) : ℕ∞) ≤ M.toGraph.infCompCount F := by
        rw [← hcast]; exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp (not_le.mp hlt))
      have hle' : M.toGraph.infCompCount F ≤ ((k + 1 : ℕ) : ℕ∞) := by
        simpa [hm] using M.toGraph.infCompCount_le_edgeEndCount hFfin
      exact hnot ⟨F, (NatMultiGraph.sepmax_def M ▸ Graph.mem_sepmaxSet_iff).mpr
        ⟨hFE, hFfin, by rw [← hm]; exact le_antisymm hle' hge⟩⟩
    rw [← hm] at hle; exact absurd (by exact_mod_cast hle : k + 1 ≤ k) (by omega)

/-- On any multigraph with `M.ends = 2`, `M.sepmax` coincides with `M.sep`. -/
theorem sepmax_multi_eq_sep_of_ends_eq_two {M : NatMultiGraph} (hends : M.ends = 2) :
    M.sepmax = M.sep := by
  ext F
  rw [NatMultiGraph.sepmax_def, NatMultiGraph.sep_def, Graph.mem_sepmaxSet_iff,
    Graph.mem_sepSet_iff, ← NatMultiGraph.ends_def, hends]
  refine and_congr_right fun _ ↦ and_congr_right fun hFfin ↦ ⟨fun h ↦ h ▸ le_rfl, fun h ↦ ?_⟩
  have hle := M.toGraph.infCompCount_le_edgeEndCount hFfin
  rw [← NatMultiGraph.ends_def, hends] at hle; exact le_antisymm hle h

end SepmaxMulti

/-! ### 2. Partial Computable Solver `magicCompMultiCode` (Theorem 3.5 for Multigraphs) -/

section MagicCompMulti

private def hasEdgeBetweenM (uE : List MultiEdge) (x y : ℕ) : Bool :=
  uE.any fun e ↦ decide (e.1 = s(x, y))
private def bdryAdjM (p : List MultiEdge × List ℕ) (x y : ℕ) : Bool :=
  decide (y ∈ graphClosure hasEdgeBetweenM p.1 p.2 x)
private def hasOuterEdgeBoolM (uL : List MultiEdge) (v : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  ps.any fun p ↦ (List.range p.2).any fun idx ↦ !decide ((s(v, p.1), idx) ∈ uL)
private def tryBdryVertsM (cs : CSM) (uL : List MultiEdge) (vs : List ℕ) : Option (List ℕ) :=
  listFlatMapOpt (fun (q : CSM × List MultiEdge) v ↦
    (tryIncMultsM q.1 v).map fun ps ↦ if hasOuterEdgeBoolM q.2 v ps then [v] else [])
    (cs, uL) vs
private abbrev MagicSt1 : Type := CSM × ℕ × List MultiEdge × List MultiEdge
private abbrev MagicSt2 : Type := CSM × List MultiEdge × List MultiEdge × List SRecM

private def tryMagicStage1
    (p : (NatMultiGraphCode × MultiFinset × MultiFinset) × ℕ × ℕ × ℕ) : Option MagicSt1 :=
  let c := p.1.1; let W := p.1.2.1; let E := p.1.2.2; let r₀ := p.2.1; let fuel := p.2.2.2
  if r₀ = 0 then none
  else (tryMinVertM (c, fuel)).bind fun v₀ ↦ (tryFilterEdgesM (c, fuel) E).bind fun eL ↦
    (tryFilterEdgesM (c, fuel) W).bind fun wL ↦ (tryInducedBallEdgesM (c, fuel) v₀ r₀).bind fun b₀ ↦
    if !(edgeListSubsetBoolM eL b₀ && edgeListSubsetBoolM wL b₀) then none
    else some ((c, fuel), v₀, eL, b₀)

private def tryMagicStage2a (st : MagicSt1 × ℕ × ℕ × ℕ) :
    Option (MagicSt1 × ℕ × List MultiEdge) :=
  let cs := st.1.1; let v₀ := st.1.2.1; let b₀ := st.1.2.2.2
  let k := st.2.1; let r₀ := st.2.2.1; let n₀ := st.2.2.2
  (tryCompApproxListM ((cs, b₀), n₀)).bind fun k₁ ↦ if k₁ ≠ k then none
    else (tryInducedBallEdgesM cs v₀ (r₀ + n₀ + 1)).map fun b₁ ↦ (st.1, k, b₁)

private def tryMagicStage2b (st : (MagicSt1 × ℕ × List MultiEdge) × ℕ) : Option MagicSt2 :=
  let cs := st.1.1.1; let eL := st.1.1.2.2.1; let k := st.1.2.1; let b₁ := st.1.2.2; let k₀ := st.2
  (tryCompApproxListM ((cs, b₁), k₀)).bind fun k₂ ↦ if k₂ ≠ k then none
    else (tryBallStableListM ((cs, b₁), k₀) (incidentVertsListM b₁)).map fun all ↦
      (cs, eL, b₁, all)

private def tryMagicStage2 (st : MagicSt1 × ℕ × ℕ × ℕ × ℕ) : Option MagicSt2 :=
  (tryMagicStage2a (st.1, st.2.1, st.2.2.1, st.2.2.2.1)).bind fun st' ↦
    tryMagicStage2b (st', st.2.2.2.2)

private def tryMagicStage3 (st : MagicSt2) : Option ℕ :=
  let cs := st.1; let eL := st.2.1; let b₁ := st.2.2.1; let all := st.2.2.2
  let uF := (all.filter fun r ↦ r.2.1).flatMap fun r ↦ r.2.2
  let uL := listDedup (b₁ ++ uF); let uVerts := incidentVertsListM uL
  let uE := uL.filter fun e ↦ !decide (e ∈ eL)
  (tryBdryVertsM cs uL uVerts).map fun bdry ↦ countClasses bdryAdjM (uE, uVerts) (listDedup bdry)

/-- Stage-`s` bounded evaluator for `magicCompMultiCode` on `(c, W, k, E)`. -/
def tryMagicCompMulti (q : NatMultiGraphCode × MultiFinset × ℕ × MultiFinset) (s : ℕ) :
    Option ℕ :=
  if q.2.2.1 = 0 then some 0
  else
    let r₀ := s.unpair.1; let s₁ := s.unpair.2; let n₀ := s₁.unpair.1
    let s₂ := s₁.unpair.2; let k₀ := s₂.unpair.1; let fuel := s₂.unpair.2
    (tryMagicStage1 ((q.1, q.2.1, q.2.2.2), r₀, n₀, fuel)).bind fun st1 ↦
      (tryMagicStage2 (st1, q.2.2.1, r₀, n₀, k₀)).bind fun st2 ↦ tryMagicStage3 st2

private theorem tryMagicCompMulti_eq_stages
    (q : NatMultiGraphCode × MultiFinset × ℕ × MultiFinset) (s : ℕ) :
    tryMagicCompMulti q s = if q.2.2.1 = 0 then some 0 else
      let r₀ := s.unpair.1; let s₁ := s.unpair.2; let n₀ := s₁.unpair.1
      let s₂ := s₁.unpair.2; let k₀ := s₂.unpair.1; let fuel := s₂.unpair.2
      (tryMagicStage1 ((q.1, q.2.1, q.2.2.2), r₀, n₀, fuel)).bind fun st1 ↦
        (tryMagicStage2 (st1, q.2.2.1, r₀, n₀, k₀)).bind fun st2 ↦ tryMagicStage3 st2 := rfl

section PrimrecMagicM
open Primrec (fst snd const pair eq ite option_bind option_map option_some list_cons
  list_append list_range list_flatMap nat_add unpair)

private theorem primrec_hasEdgeBetweenM :
    Primrec fun p : List MultiEdge × ℕ × ℕ ↦ hasEdgeBetweenM p.1 p.2.1 p.2.2 :=
  primrec_listAny_bool fst ((eq.comp (fst.comp snd)
    (primrec_sym2Mk.comp (fst.comp (snd.comp fst)) (snd.comp (snd.comp fst)))).decide).to₂
private theorem primrec_bdryAdjM :
    Primrec fun q : (List MultiEdge × List ℕ) × ℕ × ℕ ↦ bdryAdjM q.1 q.2.1 q.2.2 :=
  (primrecRel_listMem.comp (snd.comp snd)
    ((primrec_graphClosure primrec_hasEdgeBetweenM).comp (fst.pair (fst.comp snd)))).decide
private theorem primrec_hasOuterEdgeBoolM :
    Primrec fun q : (List MultiEdge × ℕ) × List (ℕ × ℕ) ↦ hasOuterEdgeBoolM q.1.1 q.1.2 q.2 :=
  have he : Primrec fun t : (((List MultiEdge × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ ↦
      (s(t.1.1.1.2, t.1.2.1), t.2) :=
    (primrec_sym2Mk.comp (snd.comp (fst.comp (fst.comp fst))) (fst.comp (snd.comp fst))).pair snd
  have hin : Primrec₂ fun (p : ((List MultiEdge × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) (idx : ℕ) ↦
      !decide ((s(p.1.1.2, p.2.1), idx) ∈ p.1.1.1) :=
    (Primrec.not.comp
      (primrecRel_listMem.comp he (fst.comp (fst.comp (fst.comp fst)))).decide).to₂
  primrec_listAny_bool snd (primrec_listAny_bool (list_range.comp (snd.comp snd)) hin).to₂
private theorem primrec₂_tryBdryVertsM :
    Primrec₂ fun (q : CSM × List MultiEdge) (vs : List ℕ) ↦ tryBdryVertsM q.1 q.2 vs :=
  (primrec_listFlatMapOpt (option_map (primrec₂_tryIncMultsM.comp (fst.comp fst) snd)
    (ite (eq.comp (primrec_hasOuterEdgeBoolM.comp
      (((snd.comp (fst.comp fst)).pair (snd.comp fst)).pair snd)) (const true))
      (list_cons.comp (snd.comp fst) (const [])) (const [])).to₂).to₂ fst snd).to₂
private theorem primrec_tryMagicStage1 : Primrec tryMagicStage1 :=
  have hc := fst.comp fst; have hW := fst.comp (snd.comp fst); have hE := snd.comp (snd.comp fst)
  have hr₀ := fst.comp snd; have hcs := hc.pair (snd.comp (snd.comp snd))
  (ite (eq.comp hr₀ (const 0)) (const none) <|
    option_bind (primrec_tryMinVertM.comp hcs) <|
      (option_bind (primrec₂_tryFilterEdgesM.comp (hcs.comp fst) (hE.comp fst)) <|
        (option_bind (primrec₂_tryFilterEdgesM.comp (hcs.comp (fst.comp fst))
          (hW.comp (fst.comp fst))) <|
          (option_bind (primrec_tryInducedBallEdgesM.comp
            ((hcs.comp (fst.comp (fst.comp fst))).pair
              ((snd.comp (fst.comp fst)).pair (hr₀.comp (fst.comp (fst.comp fst)))))) <|
            (ite (eq.comp (Primrec.not.comp (Primrec.and.comp
              (primrec₂_edgeListSubsetBoolM.comp (snd.comp (fst.comp fst)) snd)
              (primrec₂_edgeListSubsetBoolM.comp (snd.comp fst) snd))) (const true))
              (const none)
              (option_some.comp ((hcs.comp (fst.comp (fst.comp (fst.comp fst)))).pair
                ((snd.comp (fst.comp (fst.comp fst))).pair
                  ((snd.comp (fst.comp fst)).pair snd))))).to₂).to₂).to₂).to₂).of_eq fun _ ↦ rfl
private theorem primrec_tryMagicStage2a : Primrec tryMagicStage2a :=
  have hcs := fst.comp fst; have hv₀ := fst.comp (snd.comp fst)
  have hb₀ := snd.comp (snd.comp (snd.comp fst)); have hk := fst.comp snd
  have hr₀ := fst.comp (snd.comp snd); have hn₀ := snd.comp (snd.comp snd)
  (option_bind (primrec_tryCompApproxListM.comp ((hcs.pair hb₀).pair hn₀)) <|
    (ite (eq.comp (Primrec.not.comp (eq.comp snd (hk.comp fst)).decide) (const true))
      (const none) <|
      option_map (primrec_tryInducedBallEdgesM.comp ((hcs.comp fst).pair ((hv₀.comp fst).pair
        (Primrec.succ.comp (nat_add.comp (hr₀.comp fst) (hn₀.comp fst))))))
        ((fst.comp (fst.comp fst)).pair ((hk.comp (fst.comp fst)).pair snd)).to₂).to₂).of_eq
    fun st ↦ by dsimp only [tryMagicStage2a]; congr 1; funext k₁; by_cases h1 : k₁ =
      st.2.1 <;> simp [h1]
private theorem primrec_tryMagicStage2b : Primrec tryMagicStage2b :=
  have hcs := fst.comp (fst.comp fst); have heL := fst.comp (snd.comp (snd.comp (fst.comp fst)))
  have hk := fst.comp (snd.comp fst); have hb₁ := snd.comp (snd.comp fst); have hk₀ := snd
  (option_bind (primrec_tryCompApproxListM.comp ((hcs.pair hb₁).pair hk₀)) <|
    (ite (eq.comp (Primrec.not.comp (eq.comp snd (hk.comp fst)).decide) (const true))
      (const none) <|
      option_map (primrec₂_tryBallStableListM.comp
        (((hcs.comp fst).pair (hb₁.comp fst)).pair (hk₀.comp fst))
        (primrec_incidentVertsListM.comp (hb₁.comp fst)))
        ((hcs.comp (fst.comp fst)).pair ((heL.comp (fst.comp fst)).pair
          ((hb₁.comp (fst.comp fst)).pair snd))).to₂).to₂).of_eq
    fun st ↦ by
      dsimp only [tryMagicStage2b]; congr 1; funext k₂; by_cases h2 : k₂ = st.1.2.1 <;> simp [h2]
private theorem primrec_tryMagicStage2 : Primrec tryMagicStage2 :=
  (option_bind (primrec_tryMagicStage2a.comp (fst.pair ((fst.comp snd).pair
    ((fst.comp (snd.comp snd)).pair (fst.comp (snd.comp (snd.comp snd)))))))
    (primrec_tryMagicStage2b.comp (snd.pair (snd.comp (snd.comp (snd.comp (snd.comp fst)))))).to₂
    ).of_eq fun _ ↦ rfl
private theorem primrec_tryMagicStage3 : Primrec tryMagicStage3 :=
  have huF := list_flatMap
    (primrec_listFilter_bool (snd.comp (snd.comp snd)) (fst.comp (snd.comp snd)).to₂)
    (snd.comp (snd.comp snd)).to₂
  have huL := primrec_listDedup.comp (list_append.comp (fst.comp (snd.comp snd)) huF)
  have huVerts := primrec_incidentVertsListM.comp huL
  have huE := primrec_listFilter_bool huL
    (Primrec.not.comp (primrecRel_listMem.comp snd (fst.comp (snd.comp fst))).decide).to₂
  option_map (primrec₂_tryBdryVertsM.comp (fst.pair huL) huVerts)
    ((primrec₂_countClasses primrec_bdryAdjM).comp ((huE.pair huVerts).comp fst)
      (primrec_listDedup.comp snd)).to₂

/-- `tryMagicCompMulti` is primitive recursive in `(q, s)`. -/
theorem primrec₂_tryMagicCompMulti : Primrec₂ tryMagicCompMulti :=
  have hq := fst; have hs := snd
  have hc := fst.comp hq; have hW := fst.comp (snd.comp hq)
  have hk := fst.comp (snd.comp (snd.comp hq)); have hE := snd.comp (snd.comp (snd.comp hq))
  have hr₀ := fst.comp (unpair.comp hs); have hs₁ := snd.comp (unpair.comp hs)
  have hn₀ := fst.comp (unpair.comp hs₁); have hs₂ := snd.comp (unpair.comp hs₁)
  have hk₀ := fst.comp (unpair.comp hs₂); have hfuel := snd.comp (unpair.comp hs₂)
  (ite (eq.comp hk (const 0)) (const (some 0)) <|
    option_bind (primrec_tryMagicStage1.comp ((hc.pair (hW.pair hE)).pair
      (hr₀.pair (hn₀.pair hfuel)))) <|
      (option_bind (primrec_tryMagicStage2.comp (snd.pair ((hk.comp fst).pair
        ((hr₀.comp fst).pair ((hn₀.comp fst).pair (hk₀.comp fst)))))) <|
        (primrec_tryMagicStage3.comp snd).to₂).to₂).to₂.of_eq fun _ _ ↦ rfl

end PrimrecMagicM

/-- Partial computable solver computing `M.comp E` given `(c, W, k, E)` where `W ∈ M.sepmax`
and `k = M.ends`. -/
def magicCompMultiCode (q : NatMultiGraphCode × MultiFinset × ℕ × MultiFinset) : Part ℕ :=
  Nat.rfindOpt (tryMagicCompMulti q)

/-- Definitional unfolding of `magicCompMultiCode`. -/
theorem magicCompMultiCode_def (q : NatMultiGraphCode × MultiFinset × ℕ × MultiFinset) :
    magicCompMultiCode q = Nat.rfindOpt (tryMagicCompMulti q) := by
  rw [magicCompMultiCode]

/-- `magicCompMultiCode` is partial recursive uniformly in `(c, W, k, E)`. -/
theorem partrec_magicCompMultiCode : Partrec magicCompMultiCode :=
  Partrec.rfindOpt primrec₂_tryMagicCompMulti.to_comp

section SoundnessMagicM
open Option (bind_eq_some_iff map_eq_some_iff bind_some map_some)

private lemma exists_inc_ballEdgesM_of_infinite {M : NatMultiGraph} (hconn : M.toGraph.Connected)
    (hEinf : E(M.toGraph).Infinite) {v₀ r : ℕ} (hv₀ : v₀ ∈ M.verts) (hr : 1 ≤ r) :
    ∃ e, M.toGraph.Inc e v₀ ∧ e ∈ ballEdgesM M v₀ r := by
  have hv₀G : v₀ ∈ V(M.toGraph) := M.vertexSet_toGraph ▸ hv₀
  obtain ⟨e, w, hl⟩ := Graph.mem_activeVertexSet_iff.mp
    ((hconn.activeVertexSet_eq_vertexSet_of_nonempty_edgeSet hEinf.nonempty) ▸ hv₀G)
  have hdw : M.toGraph.toSimpleGraph.edist ⟨v₀, hv₀G⟩ ⟨w, hl.right_mem⟩ ≤ r := by
    by_cases hvw : v₀ = w
    · subst hvw; simp
    · exact (M.toGraph.toSimpleGraph.edist_le (SimpleGraph.Adj.toWalk
        ⟨fun h ↦ hvw (congrArg Subtype.val h), e, hl⟩)).trans (by exact_mod_cast hr)
  exact ⟨e, hl.inc_left, mem_ballEdgesM_iff.mpr
    ⟨hv₀G, ⟨v₀, hv₀G⟩, ⟨w, hl.right_mem⟩, by simp, hdw, hl⟩⟩

private lemma ballEdgesM_subset_edgeSet (M : NatMultiGraph) (v₀ r : ℕ) :
    ballEdgesM M v₀ r ⊆ E(M.toGraph) := fun _ h ↦
  let ⟨_, _, _, _, _, hl⟩ := mem_ballEdgesM_iff.mp h; hl.edge_mem

private lemma ballEdgesM_mono (M : NatMultiGraph) (v₀ : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ballEdgesM M v₀ r₁ ⊆ ballEdgesM M v₀ r₂ := fun _ he ↦ by
  obtain ⟨hv, x, y, hx, hy, hl⟩ := mem_ballEdgesM_iff.mp he
  exact mem_ballEdgesM_iff.mpr
    ⟨hv, x, y, hx.trans (by exact_mod_cast h), hy.trans (by exact_mod_cast h), hl⟩

private lemma edist_le_of_inc_ballEdgesM {M : NatMultiGraph} {v₀ r : ℕ} {e : MultiEdge} {u : ℕ}
    (he : e ∈ ballEdgesM M v₀ r) (hinc : M.toGraph.Inc e u) :
    ∃ (hv₀ : v₀ ∈ V(M.toGraph)) (hu : u ∈ V(M.toGraph)),
      M.toGraph.toSimpleGraph.edist ⟨v₀, hv₀⟩ ⟨u, hu⟩ ≤ r := by
  obtain ⟨hv₀, a, b, ha, hb, hl⟩ := mem_ballEdgesM_iff.mp he
  rcases hinc.eq_or_eq_of_isLink hl with rfl | rfl
  exacts [⟨hv₀, a.2, ha⟩, ⟨hv₀, b.2, hb⟩]

private lemma delM_edist_le_of_subset {M : NatMultiGraph} {F₁ F₂ : Set MultiEdge} (h : F₁ ⊆ F₂)
    (u v : V(delM M F₂)) :
    (delM M F₁).toSimpleGraph.edist ⟨u.1, mem_delM_verts.mpr (mem_delM_verts.mp u.2)⟩
      ⟨v.1, mem_delM_verts.mpr (mem_delM_verts.mp v.2)⟩ ≤ (delM M F₂).toSimpleGraph.edist u v := by
  by_cases htop : (delM M F₂).toSimpleGraph.edist u v = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨p, hp⟩ := (delM M F₂).toSimpleGraph.exists_walk_of_edist_ne_top htop
    suffices hw : ∀ {a b : V(delM M F₂)} (q : (delM M F₂).toSimpleGraph.Walk a b),
        ∃ q' : (delM M F₁).toSimpleGraph.Walk
          ⟨a.1, mem_delM_verts.mpr (mem_delM_verts.mp a.2)⟩
          ⟨b.1, mem_delM_verts.mpr (mem_delM_verts.mp b.2)⟩, q'.length = q.length by
      obtain ⟨p', hp'⟩ := hw p
      exact ((delM M F₁).toSimpleGraph.edist_le p').trans (by rw [hp', hp])
    intro a b q; induction q with
    | nil => exact ⟨.nil, rfl⟩
    | @cons a x b hadj _ ih =>
      obtain ⟨q', hq'⟩ := ih; obtain ⟨hne, e, hl⟩ := hadj
      obtain ⟨h1, h2, h3⟩ := (M.deleteEdges_isLink_iff F₂).mp hl
      have hadj1 : (delM M F₁).toSimpleGraph.Adj
          ⟨a.1, mem_delM_verts.mpr (mem_delM_verts.mp a.2)⟩
          ⟨x.1, mem_delM_verts.mpr (mem_delM_verts.mp x.2)⟩ :=
        ⟨fun heq ↦ hne (Subtype.ext (congrArg Subtype.val heq)), e,
          (M.deleteEdges_isLink_iff F₁).mpr ⟨h1, h2, fun hf ↦ h3 (h hf)⟩⟩
      exact ⟨SimpleGraph.Walk.cons hadj1 q', congrArg (· + 1) hq'⟩

private lemma edist_congr_graph {H₁ H₂ : Graph ℕ MultiEdge} (hH : H₁ = H₂) {a b : ℕ}
    (ha₁ : a ∈ V(H₁)) (hb₁ : b ∈ V(H₁)) (ha₂ : a ∈ V(H₂)) (hb₂ : b ∈ V(H₂)) :
    H₁.toSimpleGraph.edist ⟨a, ha₁⟩ ⟨b, hb₁⟩ = H₂.toSimpleGraph.edist ⟨a, ha₂⟩ ⟨b, hb₂⟩ := by
  subst hH; rfl

private lemma edist_delM_empty_eq (M : NatMultiGraph) (a b : V(M.toGraph)) :
    (delM M ∅).toSimpleGraph.edist ⟨a.1, mem_delM_verts.mpr (M.vertexSet_toGraph ▸ a.2)⟩
      ⟨b.1, mem_delM_verts.mpr (M.vertexSet_toGraph ▸ b.2)⟩ =
        M.toGraph.toSimpleGraph.edist a b :=
  edist_congr_graph M.toGraph.deleteEdges_empty _ _ a.2 b.2

private lemma delM_reachable_mono {M : NatMultiGraph} {F₁ F₂ : Set MultiEdge} (h : F₁ ⊆ F₂)
    {u v : ℕ} (hr : (delM M F₂).Reachable u v) : (delM M F₁).Reachable u v :=
  hr.mono ⟨fun _ hx ↦ mem_delM_verts.mpr (mem_delM_verts.mp hx), fun _ _ _ hl ↦ by
    obtain ⟨h1, h2, h3⟩ := (M.deleteEdges_isLink_iff F₂).mp hl
    exact (M.deleteEdges_isLink_iff F₁).mpr ⟨h1, h2, fun hf ↦ h3 (h hf)⟩⟩

private def WalkAllEdges {H : Graph ℕ MultiEdge} (P : MultiEdge → Prop) :
    {a b : ℕ} → H.Walk a b → Prop
  | _, _, .nil => True
  | _, _, .cons (e := e) _ q => P e ∧ WalkAllEdges P q

private lemma walk_edges_mem_ballEdgesM {M : NatMultiGraph} {v₀ r : ℕ} {hv₀ : v₀ ∈ V(M.toGraph)}
    {a b : ℕ} (p : M.toGraph.Walk a b)
    (hsupp : ∀ z ∈ p.support, ∃ hz : z ∈ V(M.toGraph),
      M.toGraph.toSimpleGraph.edist ⟨v₀, hv₀⟩ ⟨z, hz⟩ ≤ r) :
    WalkAllEdges (· ∈ ballEdgesM M v₀ r) p := by
  induction p with
  | nil => trivial
  | @cons a x b e hl q ih =>
    obtain ⟨ha, hda⟩ := hsupp a (by simp); obtain ⟨hx, hdx⟩ := hsupp x (by simp)
    exact ⟨mem_ballEdgesM_iff.mpr ⟨hv₀, ⟨a, ha⟩, ⟨x, hx⟩, hda, hdx, hl⟩,
      ih fun z hz ↦ hsupp z (by simp [hz])⟩

private lemma walk_trim_last_in_M {M : NatMultiGraph} {U₀ : Set MultiEdge}
    {a b : ℕ} (q : M.toGraph.Walk a b) :
    WalkAllEdges (· ∉ U₀) q ∨
    ∃ (u' : ℕ) (q_suf : M.toGraph.Walk u' b),
      (∃ e ∈ U₀, M.toGraph.Inc e u') ∧ WalkAllEdges (· ∉ U₀) q_suf ∧
      ∀ {U₁ : Set MultiEdge}, WalkAllEdges (· ∈ U₁) q → WalkAllEdges (· ∈ U₁) q_suf := by
  induction q with
  | nil => exact .inl trivial
  | @cons a z b e hl q' ih =>
    rcases ih with hno | ⟨u', q_suf, hu', hno, hsub⟩
    · by_cases heU : e ∈ U₀
      · exact .inr ⟨z, q', ⟨e, heU, hl.inc_right⟩, hno, fun hall ↦ hall.2⟩
      · exact .inl ⟨heU, hno⟩
    · exact .inr ⟨u', q_suf, hu', hno, fun hall ↦ hsub hall.2⟩

private lemma walkAllEdges_reachable_delM {M : NatMultiGraph} {F : Set MultiEdge}
    {a b : ℕ} (ha : a ∈ V(delM M F)) (p : M.toGraph.Walk a b) (hp : WalkAllEdges (· ∉ F) p) :
    (delM M F).Reachable a b := by
  induction p with
  | nil => exact Graph.Reachable.refl ha
  | @cons a z b e hl q ih =>
    obtain ⟨h1, h2⟩ := M.toGraph_isLink.mp hl
    have hl' : (delM M F).IsLink e a z := (M.deleteEdges_isLink_iff F).mpr ⟨h1, h2, hp.1⟩
    exact hl'.reachable.trans (ih hl'.right_mem hp.2)

private lemma walkAllEdges_eqvGen {M : NatMultiGraph} {S : Set MultiEdge}
    {a b : ℕ} (p : M.toGraph.Walk a b) (hp : WalkAllEdges (· ∈ S) p) :
    Relation.EqvGen (fun x y ↦ ∃ e ∈ S, e.1 = s(x, y)) a b := by
  induction p with
  | nil => exact Relation.EqvGen.refl _
  | @cons a z b e hl q ih =>
    exact Relation.EqvGen.trans a z b
      (Relation.EqvGen.rel a z ⟨e, hp.1, (M.toGraph_isLink.mp hl).1⟩) (ih hp.2)

private lemma exists_incidentVert_of_nonempty_compM {M : NatMultiGraph}
    (hconn : M.toGraph.Connected) {F : Set MultiEdge} (hFne : (F ∩ E(M.toGraph)).Nonempty)
    (C : (delM M F).ConnectedComponent) :
    ∃ u ∈ V(C.1), ∃ e ∈ F, M.toGraph.Inc e u := by
  obtain ⟨u₀, hu₀C⟩ := C.2.nonempty; obtain ⟨e₀, he₀F, he₀M⟩ := hFne
  obtain ⟨vE, _, hvE⟩ := M.toGraph.exists_isLink_of_mem_edgeSet he₀M
  have aux : ∀ {a b : ℕ}, M.toGraph.Walk a b → a ∈ V(C.1) →
      (∃ e ∈ F, M.toGraph.Inc e b) → ∃ u ∈ V(C.1), ∃ e ∈ F, M.toGraph.Inc e u := by
    intro a b p; induction p with
    | nil => exact fun ha hb ↦ ⟨_, ha, hb⟩
    | @cons a z b e hl _ ih =>
      intro ha hb; by_cases heF : e ∈ F
      · exact ⟨a, ha, e, heF, hl.inc_left⟩
      · obtain ⟨h1, h2⟩ := M.toGraph_isLink.mp hl
        exact ih (C.2.isClosedSubgraph.mem_vertexSet_of_reachable ha
          ((M.deleteEdges_isLink_iff F).mpr ⟨h1, h2, heF⟩).reachable) hb
  exact (hconn.reachable (Graph.deleteEdges_le.vertexSet_mono (C.2.le.vertexSet_mono hu₀C))
    hvE.left_mem).elim fun p ↦ aux p hu₀C ⟨e₀, he₀F, hvE.inc_left⟩

private lemma mem_edgeSet_connectedComponent_of_isLinkM {H : Graph ℕ MultiEdge}
    {C : H.ConnectedComponent} {e : MultiEdge} {x y : ℕ} (hl : H.IsLink e x y)
    (hx : x ∈ V(C.1)) (hy : y ∈ V(C.1)) : e ∈ E(C.1) := by
  rw [← C.ofSimple_toSimple, Graph.ConnectedComponent.coe_ofSimple]
  exact ((Graph.connectedComponentSubgraph_isLink C.toSimple e x y).mpr ⟨hl, by
    simpa [← Graph.vertexSet_connectedComponentSubgraph, ← Graph.ConnectedComponent.coe_ofSimple,
      C.ofSimple_toSimple] using ⟨hx, hy⟩⟩).edge_mem

private lemma multiWalkEdgeSet_eq_edgeSet_comp_of_stable {M : NatMultiGraph} {F : Set MultiEdge}
    {v k : ℕ} (hv : v ∈ V(delM M F))
    (hst : multiWalkEdgeSet M F v k = multiWalkEdgeSet M F v (k + 1)) :
    multiWalkEdgeSet M F v (k + 1) = E(((delM M F).connectedComponentOf v hv).1) := by
  let C := (delM M F).connectedComponentOf v hv
  ext e; rw [multiWalkEdgeSet_succ]; constructor
  · rintro ⟨_, u, hu_ed, hinc⟩
    have huC : u.1 ∈ V(C.1) := ((delM M F).mem_vertexSet_connectedComponentOf_iff hv).mpr
      (Graph.toSimpleGraph_reachable_iff.mp (SimpleGraph.edist_ne_top_iff_reachable.mp
        (lt_of_le_of_lt hu_ed (ENat.natCast_lt_top k)).ne))
    obtain ⟨w, hl⟩ := hinc
    exact mem_edgeSet_connectedComponent_of_isLinkM hl huC
      (C.2.isClosedSubgraph.mem_vertexSet_of_reachable huC hl.reachable)
  · intro he
    obtain ⟨x, y, hl⟩ := C.1.exists_isLink_of_mem_edgeSet he
    have hl' : (delM M F).IsLink e x y := Graph.IsLink.mono C.2.le hl
    have hreach : (delM M F).toSimpleGraph.Reachable ⟨v, hv⟩ ⟨x, hl'.left_mem⟩ :=
      Graph.toSimpleGraph_reachable_iff.mpr
        (((delM M F).mem_vertexSet_connectedComponentOf_iff hv).mp hl.left_mem)
    exact ⟨hv, ⟨x, hl'.left_mem⟩, (multiWalkEdgeSet_stable_imp hv hst.symm).2.1 _ hreach,
      hl'.inc_left⟩

private def finiteCompEdgeSetM (M : NatMultiGraph) (U₁ : Set MultiEdge) : Set MultiEdge :=
  {e | ∃ (v : ℕ) (hv : v ∈ V(delM M U₁)),
    ¬ E(((delM M U₁).connectedComponentOf v hv).1).Infinite ∧
    e ∈ E(((delM M U₁).connectedComponentOf v hv).1)}

private lemma finiteCompEdgeSetM_subset_edgeSet (M : NatMultiGraph) (U₁ : Set MultiEdge) :
    finiteCompEdgeSetM M U₁ ⊆ E(M.toGraph) := fun _ ⟨v, hv, _, he⟩ ↦
  Graph.deleteEdges_le.edgeSet_mono (((delM M U₁).connectedComponentOf v hv).2.le.edgeSet_mono he)

private lemma inf_comp_le_delM_union {M : NatMultiGraph} {U₁ : Set MultiEdge}
    {D : (delM M U₁).ConnectedComponent} (hinf : E(D.1).Infinite) :
    D.1 ≤ delM M (U₁ ∪ finiteCompEdgeSetM M U₁) := by
  refine ⟨fun _ hx ↦ mem_delM_verts.mpr (mem_delM_verts.mp (D.2.le.vertexSet_mono hx)),
    fun e x y hl ↦ ?_⟩
  have hl1 : (delM M U₁).IsLink e x y := Graph.IsLink.mono D.2.le hl
  obtain ⟨h1, h2, h3⟩ := (M.deleteEdges_isLink_iff U₁).mp hl1
  refine (M.deleteEdges_isLink_iff _).mpr ⟨h1, h2, fun hu ↦ hu.elim h3 ?_⟩
  rintro ⟨v, hv, hfin, heC⟩
  let C := (delM M U₁).connectedComponentOf v hv
  obtain ⟨x', y', hlC⟩ := C.1.exists_isLink_of_mem_edgeSet heC
  have hx_mem : x ∈ V(C.1) := by
    rcases hl1.left_eq_or_eq (Graph.IsLink.mono C.2.le hlC) with h | h
    · exact h ▸ hlC.left_mem
    · exact h ▸ hlC.right_mem
  rw [Graph.ConnectedComponent.eq_of_mem_of_mem hl.left_mem hx_mem] at hinf
  exact hfin hinf

private lemma incident_not_mem_imp_inf_compM {M : NatMultiGraph} {U₁ : Set MultiEdge}
    {e : MultiEdge} {v w : ℕ} (hv : v ∈ V(delM M U₁)) (hl : M.toGraph.IsLink e v w)
    (hnot : e ∉ U₁ ∪ finiteCompEdgeSetM M U₁) :
    E(((delM M U₁).connectedComponentOf v hv).1).Infinite := by
  intro hfin; apply hnot; right; refine ⟨v, hv, fun hinf ↦ hinf hfin, ?_⟩
  let C := (delM M U₁).connectedComponentOf v hv
  have hvC : v ∈ V(C.1) := (delM M U₁).mem_vertexSet_connectedComponentOf_self hv
  obtain ⟨h1, h2⟩ := M.toGraph_isLink.mp hl
  have hl' : (delM M U₁).IsLink e v w :=
    (M.deleteEdges_isLink_iff U₁).mpr ⟨h1, h2, fun h ↦ hnot (.inl h)⟩
  exact mem_edgeSet_connectedComponent_of_isLinkM hl' hvC
    (C.2.isClosedSubgraph.mem_vertexSet_of_reachable hvC hl'.reachable)

private lemma inf_comp_delM_mono {M : NatMultiGraph} {F₁ F₂ : Set MultiEdge} {v : ℕ}
    {hv₁ : v ∈ V(delM M F₁)} {hv₂ : v ∈ V(delM M F₂)}
    (hle : ((delM M F₁).connectedComponentOf v hv₁).1 ≤ delM M F₂)
    (hinf : E(((delM M F₁).connectedComponentOf v hv₁).1).Infinite) :
    E(((delM M F₂).connectedComponentOf v hv₂).1).Infinite := by
  let C₁ := (delM M F₁).connectedComponentOf v hv₁
  let C₂ := (delM M F₂).connectedComponentOf v hv₂
  have hvC₁ : v ∈ V(C₁.1) := (delM M F₁).mem_vertexSet_connectedComponentOf_self hv₁
  refine hinf.mono fun e he ↦ ?_
  obtain ⟨x, y, hl⟩ := C₁.1.exists_isLink_of_mem_edgeSet he
  exact mem_edgeSet_connectedComponent_of_isLinkM (C := C₂) (Graph.IsLink.mono hle hl)
    (((delM M F₂).mem_vertexSet_connectedComponentOf_iff hv₂).mpr
      (Graph.Reachable.mono hle (C₁.2.connected.reachable hvC₁ hl.left_mem)))
    (((delM M F₂).mem_vertexSet_connectedComponentOf_iff hv₂).mpr
      (Graph.Reachable.mono hle (C₁.2.connected.reachable hvC₁ hl.right_mem)))

private lemma comp_ballEdgesM_eq_k {M : NatMultiGraph} (hconn : M.toGraph.Connected)
    (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite) {W : Set MultiEdge}
    (hW : W ∈ M.sepmax) {k : ℕ} (hk : (k : ℕ∞) = M.ends) {v₀ r₀ r : ℕ}
    (hW_sub : W ⊆ ballEdgesM M v₀ r₀) (hr : r₀ ≤ r) :
    M.comp (ballEdgesM M v₀ r) = k := by
  have hW_props := Graph.mem_sepmaxSet_iff.mp (M.sepmax_def ▸ hW)
  have h1 := M.toGraph.infCompCount_mono (hW_sub.trans (ballEdgesM_mono M v₀ hr))
    (ballEdgesM_finite hloc v₀ r)
  have h2 := M.toGraph.infCompCount_le_edgeEndCount (ballEdgesM_finite hloc v₀ r)
  rw [hW_props.2.2] at h1; rw [← M.ends_def, ← hk] at h1 h2
  have heq := le_antisymm h2 h1
  rw [← hconn.cast_compCountNat_eq (ballEdgesM_finite hloc v₀ r), ← M.comp_def, Nat.cast_inj] at heq
  exact heq

private lemma delM_edist_eq_of_eq {M : NatMultiGraph} {F₁ F₂ : Set MultiEdge} (h : F₁ = F₂)
    {u v : ℕ} (hu₁ : u ∈ V(delM M F₁)) (hv₁ : v ∈ V(delM M F₁))
    (hu₂ : u ∈ V(delM M F₂)) (hv₂ : v ∈ V(delM M F₂)) :
    (delM M F₁).toSimpleGraph.edist ⟨u, hu₁⟩ ⟨v, hv₁⟩ =
      (delM M F₂).toSimpleGraph.edist ⟨u, hu₂⟩ ⟨v, hv₂⟩ := by
  subst h; rfl

private lemma active_mem_infinite_component_of_compApproxMulti_eq {M : NatMultiGraph}
    (hconn : M.toGraph.Connected) (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite)
    {n : ℕ} {E : MultiFinset} (heq : compApproxMulti M n E = M.comp E)
    {u : ℕ} (hu_act : u ∈ compApproxActiveMulti M n E) (hu : u ∈ V(delM M E)) :
    E(((delM M E).connectedComponentOf u hu).1).Infinite := by
  classical
  let H := delM M E
  have hu_inc : u ∈ multiIncidentVerts M E := (mem_compApproxActiveMulti.mp hu_act).1
  have hinc : (multiIncidentVerts M E).Nonempty := ⟨u, hu_inc⟩
  obtain ⟨e₀, he₀E, v₀, hv₀⟩ := mem_multiIncidentVerts_iff.mp hu_inc
  have hEne : ((E : Set MultiEdge) ∩ E(M.toGraph)).Nonempty := ⟨e₀, he₀E, hv₀.edge_mem⟩
  have hact : ∀ C : {C : H.ConnectedComponent // E(C.1).Infinite},
      ∃ v ∈ compApproxActiveMulti M n E, v ∈ V(C.1.1) := by
    intro C
    obtain ⟨v, hvC, e, heE, hv_inc_e⟩ := exists_incidentVert_of_nonempty_compM hconn hEne C.1
    have hv_inc : v ∈ multiIncidentVerts M E := mem_multiIncidentVerts_iff.mpr ⟨e, heE, hv_inc_e⟩
    have hvH : v ∈ V(H) := C.1.2.le.vertexSet_mono hvC
    obtain ⟨w, hw, hdw⟩ := (infinite_component_iff_exists_edist_eq_of_compApproxMulti_eq
      hconn hloc heq hv_inc hvH).mp (C.1.eq_connectedComponentOf hvC ▸ C.2)
    obtain ⟨e', he1, he0⟩ := exists_mem_multiWalkEdgeSet_sdiff_of_edist hvH hdw
    exact ⟨v, mem_compApproxActiveMulti.mpr ⟨hv_inc, fun h ↦ he0 (h ▸ he1)⟩, hvC⟩
  let f : {C : H.ConnectedComponent // E(C.1).Infinite} →
      Quotient (compApproxSetoidMulti M n E) :=
    fun C ↦ ⟦⟨(hact C).choose, (hact C).choose_spec.1⟩⟧
  have hf_inj : Function.Injective f := fun C₁ C₂ h12 ↦ by
    have hr : H.Reachable (hact C₁).choose (hact C₂).choose :=
      (eqvGen_compApproxRelMulti_iff_reachable_of_compApproxMulti_eq hconn hloc heq).mp
        ((compApproxSetoidMulti_r M n E _ _).mp (Quotient.exact h12))
    exact Subtype.ext (Graph.ConnectedComponent.eq_of_mem_of_mem (hact C₁).choose_spec.2
      (C₂.1.2.isClosedSubgraph.mem_vertexSet_of_reachable (hact C₂).choose_spec.2 hr.symm))
  have _ : Finite H.ConnectedComponent := hconn.finite_connectedComponent_deleteEdges E.finite_toSet
  have _ : Finite (Quotient (compApproxSetoidMulti M n E)) := Quotient.finite _
  have hcard : Nat.card {C : H.ConnectedComponent // E(C.1).Infinite} =
      Nat.card (Quotient (compApproxSetoidMulti M n E)) := by
    rw [← multi_comp_eq_natCard_infComp M E, ← heq, compApproxMulti_eq_of_nonempty n hinc]
  obtain ⟨C, hC⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩).2
    ⟦⟨u, hu_act⟩⟧
  have hr : H.Reachable (hact C).choose u :=
    (eqvGen_compApproxRelMulti_iff_reachable_of_compApproxMulti_eq hconn hloc heq).mp
      ((compApproxSetoidMulti_r M n E _ _).mp (Quotient.exact hC))
  have huC : u ∈ V(C.1.1) :=
    C.1.2.isClosedSubgraph.mem_vertexSet_of_reachable (hact C).choose_spec.2 hr
  exact (C.1.eq_connectedComponentOf huC).symm ▸ C.2

private lemma uF_mem_iff_finiteCompEdgeSetM {c : NatMultiGraphCode} {M : NatMultiGraph}
    (hc : RealizesMultiCode c M) (hconn : M.toGraph.Connected)
    (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite)
    {b₁ : List MultiEdge} {U₁ : Set MultiEdge} (hU₁_coe : (b₁.toFinset : Set MultiEdge) = U₁)
    (hU₁_ne : (U₁ ∩ E(M.toGraph)).Nonempty)
    (hb1_iff : ∀ e, e ∈ b₁ ↔ e ∈ U₁)
    (hb1_inter : ∀ e, e ∈ b₁ ↔ e ∈ (b₁.toFinset : Set MultiEdge) ∩ E(M.toGraph))
    {k₀ fuel : ℕ} (heq_ca1 : compApproxMulti M k₀ b₁.toFinset = M.comp b₁.toFinset)
    {all : List SRecM}
    (hall : tryBallStableListM (((c, fuel), b₁), k₀) (incidentVertsListM b₁) = some all)
    (e : MultiEdge) :
    e ∈ (all.filter fun r ↦ r.2.1).flatMap (fun r ↦ r.2.2) ↔ e ∈ finiteCompEdgeSetM M U₁ := by
  subst hU₁_coe
  have hb1_set : ∀ e, e ∈ b₁ ↔ e ∈ (b₁.toFinset : Set MultiEdge) := hb1_iff
  obtain ⟨hmem_all, hp_all⟩ := tryBallStableListM_eq_some hc hb1_set
    (fun v hv ↦ multiIncidentVerts_subset_verts M b₁.toFinset
      ((incidentVertsListM_iff hb1_inter v).mp hv))
    hall
  simp only [List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨rec, ⟨hrec, hrec1⟩, he_rec⟩
    obtain ⟨hv_in, _, hst, hball⟩ := hp_all rec hrec
    have hv_inc : rec.1 ∈ multiIncidentVerts M b₁.toFinset :=
      (incidentVertsListM_iff hb1_inter rec.1).mp hv_in
    have hv_del : rec.1 ∈ V(delM M (b₁.toFinset : Set MultiEdge)) :=
      mem_delM_verts.mpr (multiIncidentVerts_subset_verts M b₁.toFinset hv_inc)
    have hst' : multiWalkEdgeSet M (b₁.toFinset : Set MultiEdge) rec.1 k₀ =
        multiWalkEdgeSet M (b₁.toFinset : Set MultiEdge) rec.1 (k₀ + 1) := hst.mp hrec1
    have hfin : ¬ E(((delM M (b₁.toFinset : Set MultiEdge)).connectedComponentOf
        rec.1 hv_del).1).Infinite := by
      have hiff := infinite_component_iff_exists_edist_eq_of_compApproxMulti_eq
        hconn hloc heq_ca1 hv_inc hv_del
      exact fun hinf ↦ by
        obtain ⟨_, _, hdw⟩ := hiff.mp hinf
        obtain ⟨_, e1, e0⟩ := exists_mem_multiWalkEdgeSet_sdiff_of_edist hv_del hdw
        exact e0 (hst' ▸ e1)
    refine ⟨rec.1, hv_del, hfin, ?_⟩
    rw [← multiWalkEdgeSet_eq_edgeSet_comp_of_stable hv_del hst']
    exact (hball e).mp he_rec
  · rintro ⟨v, hv_del, hfin, heC⟩
    let C := (delM M (b₁.toFinset : Set MultiEdge)).connectedComponentOf v hv_del
    obtain ⟨u, huC, e_u, he_u1, hu_inc_e⟩ := exists_incidentVert_of_nonempty_compM hconn hU₁_ne C
    have hu_inc : u ∈ multiIncidentVerts M b₁.toFinset :=
      mem_multiIncidentVerts_iff.mpr ⟨e_u, List.mem_toFinset.mpr ((hb1_iff e_u).mpr he_u1),
        hu_inc_e⟩
    have hu_del : u ∈ V(delM M (b₁.toFinset : Set MultiEdge)) := C.2.le.vertexSet_mono huC
    have hC_eq : C = (delM M (b₁.toFinset : Set MultiEdge)).connectedComponentOf u hu_del :=
      C.eq_connectedComponentOf huC
    obtain ⟨r, hr_all, _⟩ := hmem_all u ((incidentVertsListM_iff hb1_inter u).mpr hu_inc)
    obtain ⟨_, _, hst, hball⟩ := hp_all (u, r) hr_all
    have hst' : multiWalkEdgeSet M (b₁.toFinset : Set MultiEdge) u k₀ =
        multiWalkEdgeSet M (b₁.toFinset : Set MultiEdge) u (k₀ + 1) := by
      by_contra hne
      have hfin_u : ¬ E(((delM M (b₁.toFinset : Set MultiEdge)).connectedComponentOf
          u hu_del).1).Infinite := by
        change ¬ E(C.1).Infinite at hfin; rwa [hC_eq] at hfin
      exact hfin_u (active_mem_infinite_component_of_compApproxMulti_eq hconn hloc heq_ca1
        (mem_compApproxActiveMulti.mpr ⟨hu_inc, Ne.symm hne⟩) hu_del)
    refine ⟨(u, r), ⟨hr_all, hst.mpr hst'⟩, ?_⟩
    have heC' : e ∈ E(((delM M (b₁.toFinset : Set MultiEdge)).connectedComponentOf u hu_del).1) :=
      hC_eq ▸ heC
    rw [← multiWalkEdgeSet_eq_edgeSet_comp_of_stable hu_del hst'] at heC'
    exact (hball e).mpr heC'

private lemma tryBdryVertsM_mem_iff {c : NatMultiGraphCode} {M : NatMultiGraph}
    (hc : RealizesMultiCode c M) {fuel : ℕ} {uL : List MultiEdge} {U : Set MultiEdge}
    (huL_iff : ∀ e, e ∈ uL ↔ e ∈ U) (hU_sub_M : U ⊆ E(M.toGraph)) {bdryRaw : List ℕ}
    (hbdry : tryBdryVertsM (c, fuel) uL (incidentVertsListM uL) = some bdryRaw) (v : ℕ) :
    v ∈ listDedup bdryRaw ↔
      (∃ e ∈ U, M.toGraph.Inc e v) ∧ (∃ e w, M.toGraph.IsLink e v w ∧ e ∉ U) := by
  obtain ⟨hbdry_all, hbdry_mem⟩ := mem_listFlatMapOpt hbdry
  have huVerts_iff : ∀ u, u ∈ incidentVertsListM uL ↔ ∃ e ∈ U, M.toGraph.Inc e u := fun u ↦ by
    simp only [mem_incidentVertsListM, huL_iff]
    exact ⟨fun ⟨e, heU, hu⟩ ↦ by
      obtain ⟨x, y, hl⟩ := M.toGraph.exists_isLink_of_mem_edgeSet (hU_sub_M heU)
      rw [(M.toGraph_isLink.mp hl).1, Sym2.mem_iff] at hu
      exact ⟨e, heU, hu.elim (· ▸ hl.inc_left) (· ▸ hl.inc_right)⟩,
      fun ⟨e, heU, w, hl⟩ ↦ ⟨e, heU, (M.toGraph_isLink.mp hl).1 ▸ Sym2.mem_mk_left u w⟩⟩
  simp only [(listDedup_props _).2, hbdry_mem v, huVerts_iff]
  refine ⟨fun ⟨x, hx, _, hmap, hv_in⟩ ↦ ?_, fun ⟨hv, e, w, hl, he_not⟩ ↦ ?_⟩
  · obtain ⟨ps, hps, rfl⟩ := map_eq_some_iff.mp hmap
    split_ifs at hv_in with hany
    · rw [List.mem_singleton] at hv_in; subst hv_in
      simp only [hasOuterEdgeBoolM, List.any_eq_true, List.mem_range, Bool.not_eq_true',
        decide_eq_false_iff_not, huL_iff] at hany
      obtain ⟨⟨w, m⟩, hwm, idx, hidx, hnot⟩ := hany
      obtain ⟨_, hmeq⟩ := ((tryIncMultsM_eq_some hc hps).2 w m).mp hwm
      exact ⟨hx, (s(v, w), idx), w, M.toGraph_isLink.mpr ⟨rfl, hmeq ▸ hidx⟩, hnot⟩
    · simp at hv_in
  · obtain ⟨_, hmap⟩ := hbdry_all v ((huVerts_iff v).mpr hv)
    obtain ⟨ps, hps, rfl⟩ := map_eq_some_iff.mp hmap
    obtain ⟨he1, he2⟩ := M.toGraph_isLink.mp hl
    have hany : hasOuterEdgeBoolM uL v ps = true := by
      simp only [hasOuterEdgeBoolM, List.any_eq_true, List.mem_range, Bool.not_eq_true',
        decide_eq_false_iff_not, huL_iff]
      refine ⟨(w, M.mult v w), ((tryIncMultsM_eq_some hc hps).2 w (M.mult v w)).mpr
        ⟨Nat.zero_lt_of_lt he2, rfl⟩, e.2, he2, ?_⟩
      rwa [show (s(v, w), e.2) = e from Prod.ext he1.symm rfl]
    exact ⟨v, hv, _, map_eq_some_iff.mpr ⟨ps, hps, rfl⟩, by simp [hany]⟩

private lemma bdry_delM_U_eqvGen {M : NatMultiGraph} (hconn : M.toGraph.Connected)
    (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite)
    {b₀ b₁ : List MultiEdge} {U₀ U₁ U : Set MultiEdge} {E : MultiFinset}
    (hU₀_coe : (b₀.toFinset : Set MultiEdge) = U₀)
    (hU₀_sub_U₁ : U₀ ⊆ U₁) (hU₁_sub_M : U₁ ⊆ E(M.toGraph)) (hU₁_sub_U : U₁ ⊆ U)
    (hE_sub_U₀ : (E : Set MultiEdge) ∩ E(M.toGraph) ⊆ U₀)
    (hb0_iff : ∀ e, e ∈ b₀ ↔ e ∈ U₀) (hb1_iff : ∀ e, e ∈ b₁ ↔ e ∈ U₁)
    {e_base : MultiEdge} (he_base_inc : M.toGraph.Inc e_base (sInf M.verts))
    (he_base_ball : e_base ∈ U₀)
    {n₀ : ℕ} (heq_ca0 : compApproxMulti M n₀ b₀.toFinset = M.comp b₀.toFinset)
    {r₀ : ℕ} (hU₀_eq : U₀ = ballEdgesM M (sInf M.verts) r₀)
    (hU₁_eq : U₁ = ballEdgesM M (sInf M.verts) (r₀ + n₀ + 1))
    {bdry : List ℕ} (hbdry_inc_U₁ : ∀ v ∈ bdry, v ∈ multiIncidentVerts M b₁.toFinset)
    {u v : ℕ} (hu : u ∈ bdry) (hv : v ∈ bdry) (hreach : (delM M U).Reachable u v) :
    Relation.EqvGen (fun x y ↦ ∃ e ∈ U \ (E : Set MultiEdge), e.1 = s(x, y)) u v := by
  let R_uE : ℕ → ℕ → Prop := fun x y ↦ ∃ e ∈ U \ (E : Set MultiEdge), e.1 = s(x, y)
  have hv₀G : sInf M.verts ∈ V(M.toGraph) := he_base_inc.vertex_mem
  have hU₁_sdiff_U₀ : U₁ \ U₀ ⊆ U \ (E : Set MultiEdge) := fun e ⟨he1, he0⟩ ↦
    ⟨hU₁_sub_U he1, fun heE ↦ he0 (hE_sub_U₀ ⟨heE, hU₁_sub_M he1⟩)⟩
  have hreach0 : (delM M U₀).Reachable u v :=
    delM_reachable_mono (hU₀_sub_U₁.trans hU₁_sub_U) hreach
  have hwalk_eqv : ∀ {src dst : ℕ} (p : M.toGraph.Walk src dst),
      WalkAllEdges (· ∈ U₁) p → WalkAllEdges (· ∉ U₀) p → Relation.EqvGen R_uE src dst := by
    intro src dst p; induction p with
    | nil => exact fun _ _ ↦ Relation.EqvGen.refl _
    | @cons a z b e hl r ih =>
      exact fun h1 h2 ↦ Relation.EqvGen.trans a z b
        (Relation.EqvGen.rel a z ⟨e, hU₁_sdiff_U₀ ⟨h1.1, h2.1⟩, (M.toGraph_isLink.mp hl).1⟩)
        (ih h1.2 h2.2)
  have hstep : ∀ x, x ∈ multiIncidentVerts M b₁.toFinset →
      ∃ x' ∈ multiIncidentVerts M b₀.toFinset,
        (delM M U₀).Reachable x x' ∧ Relation.EqvGen R_uE x x' := by
    intro x hx1
    obtain ⟨e₁, he₁B, hinc₁⟩ := mem_multiIncidentVerts_iff.mp hx1
    obtain ⟨_, _, hx_ed⟩ := edist_le_of_inc_ballEdgesM
      (hU₁_eq ▸ (hb1_iff e₁).mp (List.mem_toFinset.mp he₁B)) hinc₁
    obtain ⟨q, hq_len⟩ := M.toGraph.toSimpleGraph.exists_walk_of_edist_ne_top
      (lt_of_le_of_lt hx_ed (ENat.natCast_lt_top _)).ne
    let qG : M.toGraph.Walk (sInf M.verts) x := q.liftToGraph
    have hqG_edges : WalkAllEdges (· ∈ U₁) qG := by
      rw [hU₁_eq]; refine walk_edges_mem_ballEdgesM (hv₀ := hv₀G) qG fun z hz ↦ ?_
      rw [SimpleGraph.Walk.support_liftToGraph, List.mem_map] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      exact ⟨z'.2, (M.toGraph.toSimpleGraph.edist_le (q.takeUntil z' hz')).trans
        ((by exact_mod_cast q.length_takeUntil_le_length hz' :
          ((q.takeUntil z' hz').length : ℕ∞) ≤ q.length).trans (hq_len.symm ▸ hx_ed))⟩
    rcases walk_trim_last_in_M (U₀ := U₀) qG with
      hno | ⟨u', q_suf, ⟨e₀, he₀U, hu'_inc⟩, hno', hsub'⟩
    · refine ⟨sInf M.verts, mem_multiIncidentVerts_iff.mpr ⟨e_base,
        List.mem_toFinset.mpr ((hb0_iff e_base).mpr he_base_ball), he_base_inc⟩,
        (walkAllEdges_reachable_delM (mem_delM_verts.mpr (M.vertexSet_toGraph ▸ hv₀G)) qG hno).symm,
        (hwalk_eqv qG hqG_edges hno).symm⟩
    · refine ⟨u', mem_multiIncidentVerts_iff.mpr ⟨e₀,
        List.mem_toFinset.mpr ((hb0_iff e₀).mpr he₀U), hu'_inc⟩,
        (walkAllEdges_reachable_delM
          (mem_delM_verts.mpr (M.vertexSet_toGraph ▸ hu'_inc.vertex_mem)) q_suf hno').symm,
        (hwalk_eqv q_suf (hsub' hqG_edges) hno').symm⟩
  obtain ⟨u', hu'0, hru, hequ⟩ := hstep u (hbdry_inc_U₁ u hu)
  obtain ⟨v', hv'0, hrv, heqv⟩ := hstep v (hbdry_inc_U₁ v hv)
  have hreach_b0 : (M.toGraph.deleteEdges (b₀.toFinset : Set MultiEdge)).Reachable u' v' := by
    simpa [hU₀_coe] using hru.symm.trans (hreach0.trans hrv)
  obtain ⟨w, hw_near⟩ := (reachable_iff_walk_near_of_compApproxMulti_eq hconn hloc heq_ca0
    hu'0 hv'0).mp hreach_b0
  have hw_ed_v0 : ∀ z ∈ w.support, ∃ hz : z ∈ V(M.toGraph),
      M.toGraph.toSimpleGraph.edist ⟨sInf M.verts, hv₀G⟩ ⟨z, hz⟩ ≤ r₀ + n₀ + 1 := by
    intro z hz
    obtain ⟨x, hx0, hx_del, hz_del, hxz_ed⟩ := hw_near z hz
    obtain ⟨e_x, he_xB, hinc_x⟩ := mem_multiIncidentVerts_iff.mp hx0
    obtain ⟨_, hxM, hv0_x⟩ := edist_le_of_inc_ballEdgesM
      (hU₀_eq ▸ (hb0_iff e_x).mp (List.mem_toFinset.mp he_xB)) hinc_x
    have hle1 : M.toGraph.toSimpleGraph.edist ⟨x, hxM⟩ ⟨z,
      M.vertexSet_toGraph.symm ▸ mem_delM_verts.mp hz_del⟩ ≤
        (M.toGraph.deleteEdges (b₀.toFinset : Set MultiEdge)).toSimpleGraph.edist
          ⟨x, hx_del⟩ ⟨z, hz_del⟩ := by
      have h := delM_edist_le_of_subset (Set.empty_subset (b₀.toFinset : Set MultiEdge))
        ⟨x, hx_del⟩ ⟨z, hz_del⟩
      rwa [edist_delM_empty_eq M ⟨x, hxM⟩ ⟨z,
        M.vertexSet_toGraph.symm ▸ mem_delM_verts.mp hz_del⟩] at h
    exact ⟨M.vertexSet_toGraph.symm ▸ mem_delM_verts.mp hz_del,
      (M.toGraph.toSimpleGraph.edist_triangle (v := ⟨x, hxM⟩)).trans
        ((add_le_add hv0_x (hle1.trans hxz_ed)).trans (by norm_cast))⟩
  have hw_eqv : Relation.EqvGen R_uE u' v' := by
    suffices hs : ∀ {a b : ℕ}
      (p : (M.toGraph.deleteEdges (b₀.toFinset : Set MultiEdge)).Walk a b),
        (∀ z ∈ p.support, ∃ hz : z ∈ V(M.toGraph),
          M.toGraph.toSimpleGraph.edist ⟨sInf M.verts, hv₀G⟩ ⟨z, hz⟩ ≤ r₀ + n₀ + 1) →
        Relation.EqvGen R_uE a b from hs w hw_ed_v0
    intro a b p; induction p with
    | nil => exact fun _ ↦ Relation.EqvGen.refl _
    | @cons a z b e hl q ih =>
      intro hsupp
      obtain ⟨h1, h2, h3⟩ := (M.deleteEdges_isLink_iff (b₀.toFinset : Set MultiEdge)).mp hl
      obtain ⟨ha, hda⟩ := hsupp a (by simp); obtain ⟨hz, hdz⟩ := hsupp z (by simp)
      have heU1 : e ∈ U₁ := hU₁_eq ▸ mem_ballEdgesM_iff.mpr
        ⟨hv₀G, ⟨a, ha⟩, ⟨z, hz⟩, hda, hdz, M.toGraph_isLink.mpr ⟨h1, h2⟩⟩
      have henotU0 : e ∉ U₀ := fun h0 ↦ h3 (List.mem_toFinset.mpr ((hb0_iff e).mpr h0))
      have hrel : Relation.EqvGen R_uE a z :=
        Relation.EqvGen.rel a z ⟨e, hU₁_sdiff_U₀ ⟨heU1, henotU0⟩, h1⟩
      exact Relation.EqvGen.trans a z b hrel (ih fun y hy ↦ hsupp y (by simp [hy]))
  exact Relation.EqvGen.trans u u' v hequ (Relation.EqvGen.trans u' v' v hw_eqv heqv.symm)

private lemma bdry_same_comp_eqvGen {M : NatMultiGraph} {U : Set MultiEdge} {E : MultiFinset}
    {bdry : List ℕ}
    (hbdry_iff : ∀ v, v ∈ bdry ↔
      (∃ e ∈ U, M.toGraph.Inc e v) ∧ (∃ e w, M.toGraph.IsLink e v w ∧ e ∉ U))
    (hbdry_delM_U : ∀ {u v : ℕ}, u ∈ bdry → v ∈ bdry → (delM M U).Reachable u v →
      Relation.EqvGen (fun x y ↦ ∃ e ∈ U \ (E : Set MultiEdge), e.1 = s(x, y)) u v)
    {u v : ℕ} (hu : u ∈ bdry) (hv : v ∈ bdry) (hreach : (delM M E).Reachable u v) :
    Relation.EqvGen (fun x y ↦ ∃ e ∈ U \ (E : Set MultiEdge), e.1 = s(x, y)) u v := by
  let R_uE : ℕ → ℕ → Prop := fun x y ↦ ∃ e ∈ U \ (E : Set MultiEdge), e.1 = s(x, y)
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
  suffices hs : ∀ {a b : ℕ} (q : (delM M E).Walk a b), b ∈ bdry →
      (((∃ e ∈ U, M.toGraph.Inc e a) ∧ Relation.EqvGen R_uE u a) ∨
        ∃ a₀ ∈ bdry, Relation.EqvGen R_uE u a₀ ∧ (delM M U).Reachable a₀ a) →
      Relation.EqvGen R_uE u b from
    hs p hv (Or.inl ⟨((hbdry_iff u).mp hu).1, Relation.EqvGen.refl u⟩)
  intro a b q; induction q with
  | nil =>
    intro hb hinv
    rcases hinv with ⟨_, heq⟩ | ⟨a₀, ha₀, heq, hr⟩
    · exact heq
    · exact Relation.EqvGen.trans u a₀ _ heq (hbdry_delM_U ha₀ hb hr)
  | @cons a z dst e hlink q ih =>
    intro hdst hinv
    obtain ⟨h1, h2, h3⟩ := (M.deleteEdges_isLink_iff E).mp hlink
    have hlM : M.toGraph.IsLink e a z := M.toGraph_isLink.mpr ⟨h1, h2⟩
    by_cases heU : e ∈ U
    · have hua : Relation.EqvGen R_uE u a := by
        rcases hinv with ⟨_, heq⟩ | ⟨a₀, ha₀, heq, hr⟩
        · exact heq
        · have ha_bdry : a ∈ bdry := by
            by_cases ha0 : a = a₀
            · exact ha0 ▸ ha₀
            · obtain ⟨_, ⟨r⟩⟩ := Graph.reachable_def.mp hr
              have hlast : ∀ {x y : ℕ}, (delM M U).Walk x y → x ≠ y →
                  ∃ e' w', M.toGraph.IsLink e' y w' ∧ e' ∉ U := by
                intro x y r; induction r with
                | nil => intro hne; exact absurd rfl hne
                | @cons x m y e' hl' r' ihr =>
                  intro _; by_cases hmy : m = y
                  · subst hmy
                    obtain ⟨s1, s2, s3⟩ := (M.deleteEdges_isLink_iff U).mp hl'
                    exact ⟨e', x, M.toGraph_isLink.mpr ⟨s1.trans Sym2.eq_swap,
                      M.mult_symm x m ▸ s2⟩, s3⟩
                  · exact ihr hmy
              exact (hbdry_iff a).mpr ⟨⟨e, heU, hlM.inc_left⟩, hlast r (Ne.symm ha0)⟩
          exact Relation.EqvGen.trans u a₀ a heq (hbdry_delM_U ha₀ ha_bdry hr)
      have hstep_rel : Relation.EqvGen R_uE a z :=
        Relation.EqvGen.rel a z ⟨e, ⟨heU, h3⟩, h1⟩
      exact ih hdst (Or.inl ⟨⟨e, heU, hlM.inc_right⟩, Relation.EqvGen.trans u a z hua hstep_rel⟩)
    · have hlU : (delM M U).IsLink e a z := (M.deleteEdges_isLink_iff U).mpr ⟨h1, h2, heU⟩
      rcases hinv with ⟨hainc, heq⟩ | ⟨a₀, ha₀, heq, hr⟩
      · exact ih hdst (Or.inr ⟨a, (hbdry_iff a).mpr ⟨hainc, e, z, hlM, heU⟩, heq, hlU.reachable⟩)
      · exact ih hdst (Or.inr ⟨a₀, ha₀, heq, hr.trans hlU.reachable⟩)

/-- Soundness of `tryMagicCompMulti` whenever it terminates on `(c, W, k, E)`. -/
theorem tryMagicCompMulti_sound {c : NatMultiGraphCode} {M : NatMultiGraph}
    (hc : RealizesMultiCode c M) (hconn : M.toGraph.Connected) {W : MultiFinset}
    (hW : (W : Set MultiEdge) ∈ M.sepmax) {k : ℕ} (hk : (k : ℕ∞) = M.ends)
    (E : MultiFinset) (s b : ℕ) (hb : tryMagicCompMulti (c, W, k, E) s = some b) :
    b = M.comp (E : Set MultiEdge) := by
  classical
  have hloc := ((realizesMultiCode_def c M).mp hc).2.2.2
  have hV : M.verts.Nonempty := M.vertexSet_toGraph ▸ hconn.nonempty
  have hW_props := Graph.mem_sepmaxSet_iff.mp (M.sepmax_def ▸ hW)
  have hcomp_le : M.comp (E : Set MultiEdge) ≤ k := by
    have hle := M.toGraph.infCompCount_le_edgeEndCount E.finite_toSet
    rw [← hconn.cast_compCountNat_eq E.finite_toSet, ← M.comp_def E, ← M.ends_def, ← hk] at hle
    exact_mod_cast hle
  rw [tryMagicCompMulti_eq_stages] at hb
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, Option.some.injEq] at hb; omega
  · simp only [hk0, ↓reduceIte] at hb
    let r₀ := s.unpair.1; let n₀ := s.unpair.2.unpair.1; let k₀ := s.unpair.2.unpair.2.unpair.1
    obtain ⟨st1, hst1, hrest⟩ := bind_eq_some_iff.mp hb
    obtain ⟨st2, hst2, hst3⟩ := bind_eq_some_iff.mp hrest
    dsimp only [tryMagicStage1] at hst1
    by_cases hr0 : r₀ = 0
    · simp only [r₀] at hr0; simp [hr0] at hst1
    have hr0' : s.unpair.1 ≠ 0 := hr0
    simp only [hr0', ↓reduceIte] at hst1
    obtain ⟨v₀, hv₀, hrest1⟩ := bind_eq_some_iff.mp hst1
    obtain ⟨eL, heL, hrest1⟩ := bind_eq_some_iff.mp hrest1
    obtain ⟨wL, hwL, hrest1⟩ := bind_eq_some_iff.mp hrest1
    obtain ⟨b₀, hb0, hrest1⟩ := bind_eq_some_iff.mp hrest1
    split_ifs at hrest1 with hsub0
    obtain rfl := Option.some.inj hrest1
    obtain ⟨st', hst2a, hst2b⟩ := bind_eq_some_iff.mp hst2
    dsimp only [tryMagicStage2a] at hst2a
    obtain ⟨k₁, hk1, hrest2a⟩ := bind_eq_some_iff.mp hst2a
    split_ifs at hrest2a with hk1k
    obtain ⟨b₁, hb1, rfl⟩ := map_eq_some_iff.mp hrest2a
    dsimp only [tryMagicStage2b] at hst2b
    obtain ⟨k₂, hk2, hrest2b⟩ := bind_eq_some_iff.mp hst2b
    split_ifs at hrest2b with hk2k
    obtain ⟨all, hall, rfl⟩ := map_eq_some_iff.mp hrest2b
    dsimp only [tryMagicStage3] at hst3
    obtain ⟨bdryRaw, hbdry, rfl⟩ := map_eq_some_iff.mp hst3
    have hEinf : E(M.toGraph).Infinite := fun hfin ↦ by
      have h0 : M.ends = 0 := M.ends_def ▸ Graph.edgeEndCount_eq_zero_of_finite_edgeSet hfin
      rw [← hk] at h0; exact hk0 (Nat.cast_eq_zero.mp h0)
    obtain ⟨rfl, _⟩ := tryMinVertM_eq_some hc hv₀
    have hv₀M : sInf M.verts ∈ M.verts := Nat.sInf_mem hV
    let U₀ := ballEdgesM M (sInf M.verts) r₀
    let U₁ := ballEdgesM M (sInf M.verts) (r₀ + n₀ + 1)
    have heL_iff := tryFilterEdgesM_eq_some hc heL
    have hwL_iff : ∀ e, e ∈ wL ↔ e ∈ (W : Set MultiEdge) := fun e ↦ by
      rw [tryFilterEdgesM_eq_some hc hwL e, Set.inter_eq_left.mpr hW_props.1]
    have hb0_iff : ∀ e, e ∈ b₀ ↔ e ∈ U₀ := (tryInducedBallEdgesM_eq_some hc hv₀M hb0).2
    have hb1_iff : ∀ e, e ∈ b₁ ↔ e ∈ U₁ := (tryInducedBallEdgesM_eq_some hc hv₀M hb1).2
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hsub0
    have hE_sub_U₀ : (E : Set MultiEdge) ∩ E(M.toGraph) ⊆ U₀ := fun e he ↦
      (hb0_iff e).mp (edgeListSubsetBoolM_eq_true.mp hsub0.1 e ((heL_iff e).mpr he))
    have hW_sub_U₀ : (W : Set MultiEdge) ⊆ U₀ := fun e he ↦
      (hb0_iff e).mp (edgeListSubsetBoolM_eq_true.mp hsub0.2 e ((hwL_iff e).mpr he))
    have hU₀_coe : (b₀.toFinset : Set MultiEdge) = U₀ := by ext e; simp [hb0_iff]
    have hU₁_coe : (b₁.toFinset : Set MultiEdge) = U₁ := by ext e; simp [hb1_iff]
    have hU₀_sub_U₁ : U₀ ⊆ U₁ := ballEdgesM_mono M (sInf M.verts) (by omega)
    have hU₁_sub_M : U₁ ⊆ E(M.toGraph) := ballEdgesM_subset_edgeSet M (sInf M.verts) _
    have hU₀_sub_M : U₀ ⊆ E(M.toGraph) := hU₀_sub_U₁.trans hU₁_sub_M
    obtain ⟨e_base, he_base_inc, he_base_ball⟩ :=
      exists_inc_ballEdgesM_of_infinite hconn hEinf hv₀M (Nat.pos_of_ne_zero hr0)
    have hU₁_ne : (U₁ ∩ E(M.toGraph)).Nonempty :=
      ⟨e_base, hU₀_sub_U₁ he_base_ball, hU₀_sub_M he_base_ball⟩
    have hb0_inter : ∀ e, e ∈ b₀ ↔ e ∈ (b₀.toFinset : Set MultiEdge) ∩ E(M.toGraph) := fun e ↦ by
      rw [hU₀_coe, Set.inter_eq_left.mpr hU₀_sub_M]; exact hb0_iff e
    have hb1_inter : ∀ e, e ∈ b₁ ↔ e ∈ (b₁.toFinset : Set MultiEdge) ∩ E(M.toGraph) := fun e ↦ by
      rw [hU₁_coe, Set.inter_eq_left.mpr hU₁_sub_M]; exact hb1_iff e
    have heq_ca0 : compApproxMulti M n₀ b₀.toFinset = M.comp b₀.toFinset := by
      have h := (tryCompApproxListM_eq_some hc hb0_inter hk1).symm
      rw [not_ne_iff.mp hk1k] at h
      rw [h, hU₀_coe, comp_ballEdgesM_eq_k hconn hloc hW hk hW_sub_U₀ le_rfl]
    have heq_ca1 : compApproxMulti M k₀ b₁.toFinset = M.comp b₁.toFinset := by
      have h := (tryCompApproxListM_eq_some hc hb1_inter hk2).symm
      rw [not_ne_iff.mp hk2k] at h
      rw [h, hU₁_coe, comp_ballEdgesM_eq_k hconn hloc hW hk hW_sub_U₀ (by omega)]
    let uF := (all.filter fun r ↦ r.2.1).flatMap fun r ↦ r.2.2
    let uL := listDedup (b₁ ++ uF)
    let U : Set MultiEdge := U₁ ∪ finiteCompEdgeSetM M U₁
    have hU_sub_M : U ⊆ E(M.toGraph) :=
      Set.union_subset hU₁_sub_M (finiteCompEdgeSetM_subset_edgeSet M U₁)
    have huF_iff := uF_mem_iff_finiteCompEdgeSetM hc hconn hloc hU₁_coe hU₁_ne hb1_iff
      hb1_inter (fuel := s.unpair.2.unpair.2.unpair.2) heq_ca1 hall
    have huL_iff : ∀ e, e ∈ uL ↔ e ∈ U := fun e ↦
      ((listDedup_props _).2 e).trans
        (List.mem_append.trans (or_congr (hb1_iff e) (huF_iff e)))
    let uVerts := incidentVertsListM uL
    let uE := uL.filter fun e ↦ !decide (e ∈ eL)
    let bdry := listDedup bdryRaw
    have hbdry_iff := tryBdryVertsM_mem_iff hc huL_iff hU_sub_M hbdry
    have huVerts_iff : ∀ v, v ∈ uVerts ↔ ∃ e ∈ U, M.toGraph.Inc e v := fun v ↦ by
      simp only [uVerts, mem_incidentVertsListM, huL_iff]
      exact ⟨fun ⟨e, heU, hv⟩ ↦ by
        obtain ⟨x, y, hl⟩ := M.toGraph.exists_isLink_of_mem_edgeSet (hU_sub_M heU)
        rw [(M.toGraph_isLink.mp hl).1, Sym2.mem_iff] at hv
        exact ⟨e, heU, hv.elim (· ▸ hl.inc_left) (· ▸ hl.inc_right)⟩,
        fun ⟨e, heU, w, hl⟩ ↦ ⟨e, heU, (M.toGraph_isLink.mp hl).1 ▸ Sym2.mem_mk_left v w⟩⟩
    have huE_iff : ∀ e, e ∈ uE ↔ e ∈ U \ (E : Set MultiEdge) := fun e ↦ by
      simp only [uE, List.mem_filter, huL_iff, Bool.not_eq_true', decide_eq_false_iff_not,
        heL_iff, Set.mem_inter_iff, not_and, Set.mem_sdiff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun heE ↦ h2 heE (hU_sub_M h1)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun heE _ ↦ h2 heE⟩⟩
    have hbdry_inc_U₁ : ∀ v ∈ bdry, v ∈ multiIncidentVerts M b₁.toFinset := fun v hv ↦ by
      obtain ⟨⟨e, heU, hinc⟩, e', w', hl', hnot⟩ := (hbdry_iff v).mp hv
      rcases heU with he1 | ⟨a, ha_del, hfin, heC⟩
      · exact mem_multiIncidentVerts_iff.mpr ⟨e, List.mem_toFinset.mpr ((hb1_iff e).mpr he1),
          hinc⟩
      · let C := (delM M U₁).connectedComponentOf a ha_del
        have hvC : v ∈ V(C.1) := by
          obtain ⟨z, hz⟩ := hinc
          have hzC : (delM M U₁).IsLink e v z :=
            (M.deleteEdges_isLink_iff U₁).mpr ⟨(M.toGraph_isLink.mp hz).1,
              (M.toGraph_isLink.mp hz).2, fun h1 ↦
                absurd (C.2.le.edgeSet_mono heC)
                  (fun hdel ↦ (Graph.edgeSet_deleteEdges .. ▸ hdel).2 h1)⟩
          obtain ⟨x', y', hlC⟩ := C.1.exists_isLink_of_mem_edgeSet heC
          rcases hzC.left_eq_or_eq (C.2.le.2 hlC) with h | h
          · exact h ▸ hlC.left_mem
          · exact h ▸ hlC.right_mem
        have hv_del : v ∈ V(delM M U₁) := C.2.le.vertexSet_mono hvC
        exact absurd (incident_not_mem_imp_inf_compM hv_del hl' hnot)
          (C.eq_connectedComponentOf hvC ▸ hfin)
    have hbdry_delE : ∀ v ∈ bdry, v ∈ V(delM M E) := fun v hv ↦
      mem_delM_verts.mpr (multiIncidentVerts_subset_verts M b₁.toFinset (hbdry_inc_U₁ v hv))
    have hbdry_inf_E : ∀ v ∈ bdry, ∀ hv : v ∈ V(delM M E),
        E(((delM M E).connectedComponentOf v hv).1).Infinite := fun v hv hvE ↦ by
      obtain ⟨_, e, w, hl, hnot⟩ := (hbdry_iff v).mp hv
      have hinf1 := incident_not_mem_imp_inf_compM
        (mem_delM_verts.mpr (mem_delM_verts.mp hvE)) hl hnot
      have hvU : v ∈ V(delM M U) := mem_delM_verts.mpr (mem_delM_verts.mp hvE)
      have hFE_sub_U : (E : Set MultiEdge) ∩ E(M.toGraph) ⊆ U :=
        hE_sub_U₀.trans (hU₀_sub_U₁.trans Set.subset_union_left)
      have hU_le_E : ((delM M U).connectedComponentOf v hvU).1 ≤ delM M E := by
        rw [← delM_inter_edgeSet M E]
        exact ((delM M U).connectedComponentOf v hvU).2.le.trans
          ⟨fun _ hx ↦ mem_delM_verts.mpr (mem_delM_verts.mp hx), fun e' x y hl' ↦ by
            obtain ⟨h1, h2, h3⟩ := (M.deleteEdges_isLink_iff U).mp hl'
            exact (M.deleteEdges_isLink_iff _).mpr ⟨h1, h2, fun hf ↦ h3 (hFE_sub_U hf)⟩⟩
      exact inf_comp_delM_mono hU_le_E (inf_comp_delM_mono (inf_comp_le_delM_union hinf1) hinf1)
    have hinf_comp_bdry : ∀ C : (delM M E).ConnectedComponent,
        E(C.1).Infinite → ∃ v ∈ bdry, v ∈ V(C.1) := by
      intro C hinfC
      have hex_u : ∃ v₀' ∈ V(C.1), ∃ e_u ∈ U, M.toGraph.Inc e_u v₀' := by
        by_cases hE_ne : ((E : Set MultiEdge) ∩ E(M.toGraph)).Nonempty
        · obtain ⟨v₀', hv₀C, e_u, he_uE, hv₀_inc⟩ :=
            exists_incidentVert_of_nonempty_compM hconn hE_ne C
          exact ⟨v₀', hv₀C, e_u, .inl (hU₀_sub_U₁ (hE_sub_U₀ ⟨he_uE, hv₀_inc.edge_mem⟩)), hv₀_inc⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hE_ne
          have hdel_eq : delM M E = M.toGraph := by
            rw [← delM_inter_edgeSet M E, hE_ne]; exact M.toGraph.deleteEdges_empty
          obtain ⟨w₀, hw₀C⟩ := C.2.nonempty
          have hv₀C : sInf M.verts ∈ V(C.1) := C.2.isClosedSubgraph.mem_vertexSet_of_reachable hw₀C
            (hdel_eq ▸ hconn.reachable (hdel_eq ▸ C.2.le.vertexSet_mono hw₀C)
              (M.vertexSet_toGraph ▸ hv₀M))
          exact ⟨sInf M.verts, hv₀C, e_base, .inl (hU₀_sub_U₁ he_base_ball), he_base_inc⟩
      obtain ⟨v₀', hv₀C, e_u, he_uU, hv₀_inc⟩ := hex_u
      obtain ⟨e_inf, he_infC, he_notU⟩ :=
        (hinfC.sdiff (uL.finite_toSet.subset fun e he ↦ (huL_iff e).mpr he)).nonempty
      obtain ⟨x, y, hl⟩ := C.1.exists_isLink_of_mem_edgeSet he_infC
      obtain ⟨h1, h2, _⟩ := (M.deleteEdges_isLink_iff E).mp (C.2.le.2 hl)
      have aux : ∀ a b, (delM M E).Walk a b → a ∈ V(C.1) →
          (∃ e w, M.toGraph.IsLink e a w ∧ e ∉ U) → (∃ e ∈ U, M.toGraph.Inc e b) →
          ∃ v ∈ bdry, v ∈ V(C.1) := by
        intro a b p; induction p with
        | nil => exact fun ha ha_not hinc ↦ ⟨_, (hbdry_iff _).mpr ⟨hinc, ha_not⟩, ha⟩
        | @cons a z b' e hlink q ih =>
          intro ha ha_not hinc
          obtain ⟨h1', h2', _⟩ := (M.deleteEdges_isLink_iff E).mp hlink
          have hlM' : M.toGraph.IsLink e a z := M.toGraph_isLink.mpr ⟨h1', h2'⟩
          by_cases heU : e ∈ U
          · exact ⟨a, (hbdry_iff a).mpr ⟨⟨e, heU, hlM'.inc_left⟩, ha_not⟩, ha⟩
          · exact ih (C.2.isClosedSubgraph.mem_vertexSet_of_reachable ha hlink.reachable)
              ⟨e, a, hlM'.symm, heU⟩ hinc
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (C.2.connected.reachable hl.left_mem hv₀C)
      exact aux x v₀' (p.mapLe C.2.le) hl.left_mem
        ⟨e_inf, y, M.toGraph_isLink.mpr ⟨h1, h2⟩, he_notU⟩ ⟨e_u, he_uU, hv₀_inc⟩
    have hbdry_same_comp : ∀ {u v : ℕ}, u ∈ bdry → v ∈ bdry → (delM M E).Reachable u v →
        Relation.EqvGen (fun x y ↦ ∃ e ∈ U \ (E : Set MultiEdge), e.1 = s(x, y)) u v :=
      fun hu hv hreach ↦ bdry_same_comp_eqvGen hbdry_iff
        (fun hu' hv' hr' ↦ bdry_delM_U_eqvGen hconn hloc hU₀_coe hU₀_sub_U₁ hU₁_sub_M
          Set.subset_union_left hE_sub_U₀ hb0_iff hb1_iff he_base_inc he_base_ball heq_ca0 rfl rfl
          hbdry_inc_U₁ hu' hv' hr') hu hv hreach
    let R_uE : ℕ → ℕ → Prop := fun x y ↦ ∃ e ∈ U \ (E : Set MultiEdge), e.1 = s(x, y)
    have hR_uVerts : ∀ {x y : ℕ}, R_uE x y → x ∈ uVerts ∧ y ∈ uVerts := fun ⟨e, he, hs⟩ ↦ by
      obtain ⟨a, b, hl⟩ := M.toGraph.exists_isLink_of_mem_edgeSet (hU_sub_M he.1)
      rcases Sym2.eq_iff.mp ((M.toGraph_isLink.mp hl).1.symm.trans hs) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(huVerts_iff a).mpr ⟨e, he.1, hl.inc_left⟩,
          (huVerts_iff b).mpr ⟨e, he.1, hl.inc_right⟩⟩
      · exact ⟨(huVerts_iff b).mpr ⟨e, he.1, hl.inc_right⟩,
          (huVerts_iff a).mpr ⟨e, he.1, hl.inc_left⟩⟩
    have hbdry_uV : ∀ v ∈ bdry, v ∈ uVerts := fun v hv ↦
      (huVerts_iff v).mpr ((hbdry_iff v).mp hv).1
    let S_bdry : Setoid {v : ℕ // v ∈ bdry} :=
      ⟨fun u v ↦ Relation.EqvGen (fun p q : {v : ℕ // v ∈ bdry} ↦
        bdryAdjM (uE, uVerts) p.1 q.1 = true ∨ bdryAdjM (uE, uVerts) q.1 p.1 = true) u v,
       Relation.EqvGen.is_equivalence _⟩
    have hadj_iff_reach : ∀ u v : {v : ℕ // v ∈ bdry},
        S_bdry.r u v ↔ (delM M E).Reachable u.1 v.1 := fun u v ↦ by
      constructor
      · intro hr
        have hstep_adj : ∀ a b : {v : ℕ // v ∈ bdry},
            bdryAdjM (uE, uVerts) a.1 b.1 = true → (delM M E).Reachable a.1 b.1 := by
          intro a b hab
          have ha_uV : a.1 ∈ uVerts := hbdry_uV a.1 a.2
          have hb_uV : b.1 ∈ uVerts := hbdry_uV b.1 b.2
          have hgen := ((mem_graphClosure_iff hasEdgeBetweenM uE uVerts ⟨a.1, ha_uV⟩).2 hb_uV).mp
            (decide_eq_true_eq.mp hab)
          suffices hR : ∀ p q : {z : ℕ // z ∈ uVerts},
              Relation.EqvGen (fun x y : {z : ℕ // z ∈ uVerts} ↦
                hasEdgeBetweenM uE x.1 y.1 = true ∨ hasEdgeBetweenM uE y.1 x.1 = true) p q →
              (delM M E).Reachable p.1 q.1 from hR ⟨a.1, ha_uV⟩ ⟨b.1, hb_uV⟩ hgen
          intro p q hpq; induction hpq with
          | refl x =>
            obtain ⟨e, he, hx⟩ := mem_incidentVertsListM.mp x.2
            obtain ⟨_, _, hl⟩ :=
              M.toGraph.exists_isLink_of_mem_edgeSet (hU_sub_M ((huL_iff e).mp he))
            rw [(M.toGraph_isLink.mp hl).1, Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact Graph.Reachable.refl (mem_delM_verts.mpr (M.vertexSet_toGraph ▸ hl.left_mem))
            · exact Graph.Reachable.refl (mem_delM_verts.mpr (M.vertexSet_toGraph ▸ hl.right_mem))
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
          | rel x y hxy =>
            have hlink : ∀ {s t : ℕ}, hasEdgeBetweenM uE s t = true → (delM M E).Reachable s t := by
              intro s t hst
              obtain ⟨e, he_uE, he_s⟩ := List.any_eq_true.mp hst
              obtain ⟨heU, heE⟩ := (huE_iff e).mp he_uE
              obtain ⟨_, _, hl⟩ := M.toGraph.exists_isLink_of_mem_edgeSet (hU_sub_M heU)
              obtain ⟨h1, h2⟩ := M.toGraph_isLink.mp hl
              rcases Sym2.eq_iff.mp (h1.symm.trans (decide_eq_true_eq.mp he_s)) with
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ((M.deleteEdges_isLink_iff E).mpr ⟨h1, h2, heE⟩).reachable
              · exact ((M.deleteEdges_isLink_iff E).mpr ⟨h1, h2, heE⟩).reachable.symm
            exact hxy.elim hlink (fun h ↦ (hlink h).symm)
        change Relation.EqvGen _ u v at hr
        induction hr with
        | rel p q h => exact h.elim (hstep_adj p q) (fun h' ↦ (hstep_adj q p h').symm)
        | refl p => exact Graph.Reachable.refl (hbdry_delE p.1 p.2)
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
      · intro hreach
        let Rsub : {z : ℕ // z ∈ uVerts} → {z : ℕ // z ∈ uVerts} → Prop :=
          fun p q ↦ hasEdgeBetweenM uE p.1 q.1 = true ∨ hasEdgeBetweenM uE q.1 p.1 = true
        suffices hs : ∀ a b, Relation.EqvGen R_uE a b →
            a = b ∨ ∃ ha : a ∈ uVerts, ∃ hb : b ∈ uVerts, Relation.EqvGen Rsub ⟨a, ha⟩ ⟨b, hb⟩ by
          rcases hs u.1 v.1 (hbdry_same_comp u.2 v.2 hreach) with heq | ⟨_, _, hsub⟩
          · exact Subtype.ext heq ▸ .refl _
          · exact Relation.EqvGen.rel u v (Or.inl (decide_eq_true
              (((mem_graphClosure_iff hasEdgeBetweenM uE uVerts ⟨u.1, hbdry_uV u.1 u.2⟩).2
                (hbdry_uV v.1 v.2)).mpr hsub)))
        intro a b hab; induction hab with
        | rel a b hab =>
          obtain ⟨ha, hb⟩ := hR_uVerts hab; obtain ⟨e, he, hs⟩ := hab
          have hrel : Rsub ⟨a, ha⟩ ⟨b, hb⟩ :=
            Or.inl (List.any_eq_true.mpr ⟨e, (huE_iff e).mpr he, decide_eq_true hs⟩)
          exact Or.inr ⟨ha, hb, Relation.EqvGen.rel (r := Rsub) ⟨a, ha⟩ ⟨b, hb⟩ hrel⟩
        | refl _ => exact Or.inl rfl
        | symm _ _ _ ih =>
          rcases ih with rfl | ⟨ha, hb, h1⟩; exacts [Or.inl rfl, Or.inr ⟨hb, ha, h1.symm⟩]
        | trans a m b _ _ ih1 ih2 =>
          rcases ih1 with rfl | ⟨ha, hm, h1⟩; · exact ih2
          rcases ih2 with rfl | ⟨_, hb, h2⟩; · exact Or.inr ⟨ha, hm, h1⟩
          exact Or.inr ⟨ha, hb, Relation.EqvGen.trans (r := Rsub) ⟨a, ha⟩ ⟨m, hm⟩ ⟨b, hb⟩ h1 h2⟩
    have _ : Finite (delM M E).ConnectedComponent :=
      hconn.finite_connectedComponent_deleteEdges E.finite_toSet
    rw [countClasses_eq_card_quotient bdryAdjM (uE, uVerts) bdry (listDedup_props _).1 S_bdry
      (fun _ _ ↦ Iff.rfl), multi_comp_eq_natCard_infComp M E]
    let φ : {v : ℕ // v ∈ bdry} → {C : (delM M E).ConnectedComponent // E(C.1).Infinite} :=
      fun v ↦ ⟨(delM M E).connectedComponentOf v.1 (hbdry_delE v.1 v.2),
        hbdry_inf_E v.1 v.2 _⟩
    have hφ_ker : ∀ u v, S_bdry.r u v ↔ φ u = φ v := fun u v ↦ by
      rw [hadj_iff_reach u v, Subtype.ext_iff]
      exact ((delM M E).connectedComponentOf_eq_connectedComponentOf_iff
        (hbdry_delE u.1 u.2) (hbdry_delE v.1 v.2)).symm
    let ψ : Quotient S_bdry → {C : (delM M E).ConnectedComponent // E(C.1).Infinite} :=
      Quotient.lift φ fun u v h ↦ (hφ_ker u v).mp h
    exact Nat.card_congr (Equiv.ofBijective ψ ⟨fun q₁ q₂ heq ↦ by
      rw [← q₁.out_eq, ← q₂.out_eq] at heq ⊢; apply Quotient.sound
      exact (hφ_ker q₁.out q₂.out).mpr heq, fun C ↦ by
      obtain ⟨v, hv_bdry, hvC⟩ := hinf_comp_bdry C.1 C.2
      exact ⟨⟦⟨v, hv_bdry⟩⟧, Subtype.ext (C.1.eq_connectedComponentOf hvC).symm⟩⟩)

/-- Existence of a halting stage `s` for `tryMagicCompMulti` on `(c, W, k, E)`. -/
theorem tryMagicCompMulti_exists {c : NatMultiGraphCode} {M : NatMultiGraph}
    (hc : RealizesMultiCode c M) (hconn : M.toGraph.Connected) {W : MultiFinset}
    (hW : (W : Set MultiEdge) ∈ M.sepmax) {k : ℕ} (hk : (k : ℕ∞) = M.ends)
    (E : MultiFinset) : ∃ s b, tryMagicCompMulti (c, W, k, E) s = some b := by
  classical
  by_cases hk0 : k = 0
  · exact ⟨0, 0, by rw [tryMagicCompMulti_eq_stages]; simp [hk0]⟩
  · have hloc := ((realizesMultiCode_def c M).mp hc).2.2.2
    have hV : M.verts.Nonempty := M.vertexSet_toGraph ▸ hconn.nonempty
    have hW_props := Graph.mem_sepmaxSet_iff.mp (M.sepmax_def ▸ hW)
    let v₀ := sInf M.verts
    have hv₀M : v₀ ∈ M.verts := Nat.sInf_mem hV
    have hv₀G : v₀ ∈ V(M.toGraph) := M.vertexSet_toGraph ▸ hv₀M
    let E_all : MultiFinset := E ∪ W
    let dEdge (e : MultiEdge) : ℕ :=
      if h : e ∈ E(M.toGraph) then
        let xy := M.toGraph.exists_isLink_of_mem_edgeSet h
        max (M.toGraph.toSimpleGraph.edist ⟨v₀, hv₀G⟩
              ⟨xy.choose, xy.choose_spec.choose_spec.left_mem⟩).toNat
            (M.toGraph.toSimpleGraph.edist ⟨v₀, hv₀G⟩
              ⟨xy.choose_spec.choose, xy.choose_spec.choose_spec.right_mem⟩).toNat
      else 0
    let r₀ := E_all.sup dEdge + 1
    have hE_all_ball : ∀ e ∈ E_all, e ∈ E(M.toGraph) → e ∈ ballEdgesM M v₀ r₀ := by
      intro e he heM
      have hsup : dEdge e ≤ E_all.sup dEdge := Finset.le_sup he
      have hd : max (M.toGraph.toSimpleGraph.edist ⟨v₀, hv₀G⟩
            ⟨(M.toGraph.exists_isLink_of_mem_edgeSet heM).choose,
              (M.toGraph.exists_isLink_of_mem_edgeSet heM).choose_spec.choose_spec.left_mem⟩).toNat
          (M.toGraph.toSimpleGraph.edist ⟨v₀, hv₀G⟩
            ⟨(M.toGraph.exists_isLink_of_mem_edgeSet heM).choose_spec.choose,
              (M.toGraph.exists_isLink_of_mem_edgeSet heM).choose_spec.choose_spec.right_mem⟩
              ).toNat ≤
          E_all.sup dEdge := by
        change dite (e ∈ E(M.toGraph)) _ _ ≤ _ at hsup; rwa [dite_eq_left heM] at hsup
      let xy := M.toGraph.exists_isLink_of_mem_edgeSet heM
      have hl := xy.choose_spec.choose_spec
      have hr1 := SimpleGraph.edist_ne_top_iff_reachable.mpr
        (hconn.reachable hv₀G hl.left_mem).toSimpleGraph_reachable
      have hr2 := SimpleGraph.edist_ne_top_iff_reachable.mpr
        (hconn.reachable hv₀G hl.right_mem).toSimpleGraph_reachable
      refine mem_ballEdgesM_iff.mpr ⟨hv₀G, ⟨xy.choose, hl.left_mem⟩,
        ⟨xy.choose_spec.choose, hl.right_mem⟩, ?_, ?_, hl⟩
      · rw [← ENat.natCast_toNat hr1]; exact_mod_cast (by omega : _ ≤ r₀)
      · rw [← ENat.natCast_toNat hr2]; exact_mod_cast (by omega : _ ≤ r₀)
    let U₀ := ballEdgesM M v₀ r₀
    have hU₀_fin := ballEdgesM_finite hloc v₀ r₀
    let B₀ := hU₀_fin.toFinset
    have hE_sub_U₀ : (E : Set MultiEdge) ∩ E(M.toGraph) ⊆ U₀ := fun e ⟨heE, heM⟩ ↦
      hE_all_ball e (Finset.mem_union_left _ heE) heM
    have hW_sub_U₀ : (W : Set MultiEdge) ⊆ U₀ := fun e heW ↦
      hE_all_ball e (Finset.mem_union_right _ heW) (hW_props.1 heW)
    obtain ⟨n₀, hn₀⟩ := exists_compApproxMulti_eq_comp hconn hloc B₀
    have hn₀_eq : compApproxMulti M n₀ B₀ = k := by
      rw [hn₀ n₀ le_rfl, Set.Finite.coe_toFinset]
      exact comp_ballEdgesM_eq_k hconn hloc hW hk hW_sub_U₀ le_rfl
    let U₁ := ballEdgesM M v₀ (r₀ + n₀ + 1)
    have hU₁_fin := ballEdgesM_finite hloc v₀ (r₀ + n₀ + 1)
    let B₁ := hU₁_fin.toFinset
    obtain ⟨k₀, hk₀⟩ := exists_compApproxMulti_eq_comp hconn hloc B₁
    have hk₀_eq : compApproxMulti M k₀ B₁ = k := by
      rw [hk₀ k₀ le_rfl, Set.Finite.coe_toFinset]
      exact comp_ballEdgesM_eq_k hconn hloc hW hk hW_sub_U₀ (by omega)
    let lf (F' : Set MultiEdge) : (delM M F').toSimpleGraph.LocallyFinite := fun u ↦
      (multi_toSimpleGraph_neighborSet_finite
        (fun v _ ↦ delM_incidenceSet_finite hloc F' v) u).fintype
    let _ := lf ∅; let _ := lf U₀; let _ := lf U₁
    let R_max := max (r₀ + n₀ + 1) (max (n₀ + 1) (k₀ + 1))
    let S₁ : Set ℕ := ⋃ v ∈ multiIncidentVerts M B₁, ⋃ (hv : v ∈ V(delM M U₁)),
      Subtype.val '' (delM M U₁).toSimpleGraph.metricBall ⟨v, hv⟩ (k₀ + 1)
    have hS₁_fin : S₁.Finite := (multiIncidentVerts M B₁).finite_toSet.biUnion fun _ _ ↦
      Set.finite_iUnion fun hv ↦ ((delM M U₁).toSimpleGraph.finite_metricBall ⟨_, hv⟩ _).image _
    let S_verts : Set ℕ :=
      (⋃ (hv : v₀ ∈ V(delM M ∅)),
        Subtype.val '' (delM M ∅).toSimpleGraph.metricBall ⟨v₀, hv⟩ R_max) ∪
      (⋃ v ∈ multiIncidentVerts M B₀, ⋃ (hv : v ∈ V(delM M U₀)),
        Subtype.val '' (delM M U₀).toSimpleGraph.metricBall ⟨v, hv⟩ (n₀ + 1)) ∪
      S₁ ∪
      {v : ℕ | ∃ (u : ℕ) (hu : u ∈ V(delM M U₁)) (w : ℕ) (hw : w ∈ V(delM M U₁)),
        u ∈ multiIncidentVerts M B₁ ∧
        (delM M U₁).toSimpleGraph.edist ⟨u, hu⟩ ⟨w, hw⟩ ≤ k₀ + 1 ∧ M.toGraph.Inc (s(w, v), 0) w}
    have hS_fin : S_verts.Finite := by
      refine (((Set.finite_iUnion fun _ ↦
        ((delM M ∅).toSimpleGraph.finite_metricBall _ _).image _).union
        ((multiIncidentVerts M B₀).finite_toSet.biUnion fun _ _ ↦ Set.finite_iUnion fun hv ↦
          ((delM M U₀).toSimpleGraph.finite_metricBall ⟨_, hv⟩ _).image _)).union hS₁_fin).union ?_
      refine (hS₁_fin.biUnion fun w _ ↦
        (M.incidenceSet_finite hloc w).image fun e ↦ if (sym2NatEquiv e.1).1 = w then
          (sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2 else (sym2NatEquiv e.1).1).subset ?_
      rintro v ⟨u, hu, w, hw, huB, hdw, hinc⟩
      refine Set.mem_biUnion (mem_biUnion huB (mem_iUnion.mpr ⟨hu, ⟨⟨w, hw⟩,
        SimpleGraph.mem_metricBall_iff.mpr hdw, rfl⟩⟩)) ⟨(s(w, v), 0), hinc, ?_⟩
      dsimp only; rw [sym2NatEquiv_mk]
      rcases le_total w v with hwv | hvw
      · simp [hwv, Nat.add_sub_cancel' hwv]
      · by_cases heq : w = v
        · subst heq; simp
        · simp [Nat.min_eq_right hvw, Ne.symm heq]
    obtain ⟨B, fuel, hcr, hcov, hEB⟩ := exists_codeReadyM_covering hc S_verts hS_fin E_all
    have hcov_ball0 : ∀ u : V(delM M ∅),
        (delM M ∅).toSimpleGraph.edist ⟨v₀, mem_delM_verts.mpr hv₀M⟩ u ≤ R_max →
        u.1 < B ∧ ∀ w, 0 < M.mult u.1 w → w < B := fun u hu ↦
      hcov u.1 (.inl (.inl (.inl (mem_iUnion.mpr ⟨mem_delM_verts.mpr hv₀M, ⟨u, hu, rfl⟩⟩))))
    have hcov_M : ∀ u : V(M.toGraph),
        M.toGraph.toSimpleGraph.edist ⟨v₀, hv₀G⟩ u ≤ R_max →
        u.1 < B ∧ ∀ w, 0 < M.mult u.1 w → w < B := fun u hu ↦
      hcov_ball0 ⟨u.1, mem_delM_verts.mpr (M.vertexSet_toGraph ▸ u.2)⟩
        (by rwa [edist_delM_empty_eq M ⟨v₀, hv₀G⟩ u])
    obtain ⟨eL, heL⟩ := tryFilterEdgesM_ready hcr fun e he v hv ↦
      hEB e (Finset.mem_union_left _ he) v hv
    obtain ⟨wL, hwL⟩ := tryFilterEdgesM_ready hcr fun e he v hv ↦
      hEB e (Finset.mem_union_right _ he) v hv
    obtain ⟨b₀, hb0⟩ := tryInducedBallEdgesM_ready hc hv₀M fun u hu ↦
      tryIncMultsM_ready hc hcr
        (hcov_M u (hu.trans (by exact_mod_cast (by omega : r₀ ≤ R_max)))).1
        (hcov_M u (hu.trans (by exact_mod_cast (by omega : r₀ ≤ R_max)))).2
    have hb0_iff := (tryInducedBallEdgesM_eq_some hc hv₀M hb0).2
    have hsub1 : edgeListSubsetBoolM eL b₀ = true :=
      edgeListSubsetBoolM_eq_true.mpr fun e he ↦
        (hb0_iff e).mpr (hE_sub_U₀ ((tryFilterEdgesM_eq_some hc heL e).mp he))
    have hsub2 : edgeListSubsetBoolM wL b₀ = true :=
      edgeListSubsetBoolM_eq_true.mpr fun e he ↦
        (hb0_iff e).mpr (hW_sub_U₀ ((tryFilterEdgesM_eq_some hc hwL e).mp he).1)
    have hsub0 : edgeListSubsetBoolM eL b₀ && edgeListSubsetBoolM wL b₀ = true := by
      simp [hsub1, hsub2]
    have hv₀_lt : v₀ < B := (hcov_M ⟨v₀, hv₀G⟩ (by simp)).1
    have hB₀_inter : (B₀ : Set MultiEdge) ∩ E(M.toGraph) = U₀ := by
      rw [Set.Finite.coe_toFinset, Set.inter_eq_left.mpr (ballEdgesM_subset_edgeSet M v₀ r₀)]
    have hB₁_inter : (B₁ : Set MultiEdge) ∩ E(M.toGraph) = U₁ := by
      rw [Set.Finite.coe_toFinset,
        Set.inter_eq_left.mpr (ballEdgesM_subset_edgeSet M v₀ (r₀ + n₀ + 1))]
    have hb0_inter : ∀ e, e ∈ b₀ ↔ e ∈ (B₀ : Set MultiEdge) ∩ E(M.toGraph) := fun e ↦ by
      rw [hB₀_inter]; exact hb0_iff e
    obtain ⟨k₁, hk1⟩ := tryCompApproxListM_ready hc hV hcr hb0_inter hv₀_lt
      (fun u hu ↦
        hcov_ball0 u (hu.trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))))
      (fun v hv u hu ↦ by
        have hu' : u.1 ∈ V(delM M U₀) := hB₀_inter ▸ u.2
        have hed : (delM M U₀).toSimpleGraph.edist ⟨v, mem_delM_verts.mpr
            (multiIncidentVerts_subset_verts M B₀ hv)⟩ ⟨u.1, hu'⟩ ≤ n₀ + 1 :=
          (delM_edist_eq_of_eq hB₀_inter (mem_delM_verts.mpr
            (multiIncidentVerts_subset_verts M B₀ hv)) u.2 _ hu').symm.trans_le hu
        exact hcov u.1 (.inl (.inl (.inr (mem_biUnion hv (mem_iUnion.mpr ⟨_, ⟨⟨u.1, hu'⟩, hed,
          rfl⟩⟩))))))
    have hk1_eq : k₁ = k := (tryCompApproxListM_eq_some hc hb0_inter hk1).trans hn₀_eq
    obtain ⟨b₁, hb1⟩ := tryInducedBallEdgesM_ready hc hv₀M fun u hu ↦
      tryIncMultsM_ready hc hcr (hcov_M u (hu.trans (by exact_mod_cast le_max_left _ _))).1
        (hcov_M u (hu.trans (by exact_mod_cast le_max_left _ _))).2
    have hb1_iff := (tryInducedBallEdgesM_eq_some hc hv₀M hb1).2
    have hb1_inter : ∀ e, e ∈ b₁ ↔ e ∈ (B₁ : Set MultiEdge) ∩ E(M.toGraph) := fun e ↦ by
      rw [hB₁_inter]; exact hb1_iff e
    obtain ⟨k₂, hk2⟩ := tryCompApproxListM_ready hc hV hcr hb1_inter hv₀_lt
      (fun u hu ↦
        hcov_ball0 u (hu.trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))))
      (fun v hv u hu ↦ by
        have hu' : u.1 ∈ V(delM M U₁) := hB₁_inter ▸ u.2
        have hed : (delM M U₁).toSimpleGraph.edist ⟨v, mem_delM_verts.mpr
            (multiIncidentVerts_subset_verts M B₁ hv)⟩ ⟨u.1, hu'⟩ ≤ k₀ + 1 :=
          (delM_edist_eq_of_eq hB₁_inter (mem_delM_verts.mpr
            (multiIncidentVerts_subset_verts M B₁ hv)) u.2 _ hu').symm.trans_le hu
        exact hcov u.1 (.inl (.inr (mem_biUnion hv (mem_iUnion.mpr ⟨_, ⟨⟨u.1, hu'⟩, hed, rfl⟩⟩)))))
    have hk2_eq : k₂ = k := (tryCompApproxListM_eq_some hc hb1_inter hk2).trans hk₀_eq
    obtain ⟨all, hall⟩ := tryBallStableListM_ready hc (s := fuel) (n := k₀) hb1_inter
      (vs := incidentVertsListM b₁) fun v hv ↦ by
        have hvI : v ∈ multiIncidentVerts M B₁ := (incidentVertsListM_iff hb1_inter v).mp hv
        refine ⟨multiIncidentVerts_subset_verts M B₁ hvI, fun u hu ↦ ?_⟩
        have hu' : u.1 ∈ V(delM M U₁) := hB₁_inter ▸ u.2
        have hed : (delM M U₁).toSimpleGraph.edist ⟨v, mem_delM_verts.mpr
            (multiIncidentVerts_subset_verts M B₁ hvI)⟩ ⟨u.1, hu'⟩ ≤ k₀ + 1 :=
          (delM_edist_eq_of_eq hB₁_inter (mem_delM_verts.mpr
            (multiIncidentVerts_subset_verts M B₁ hvI)) u.2 _ hu').symm.trans_le hu
        have hcovu := hcov u.1 (.inl (.inr (mem_biUnion hvI (mem_iUnion.mpr ⟨_, ⟨⟨u.1, hu'⟩, hed,
          rfl⟩⟩))))
        exact tryIncMultsM_ready hc hcr hcovu.1 hcovu.2
    let uF := (all.filter fun r ↦ r.2.1).flatMap fun r ↦ r.2.2
    let uL := listDedup (b₁ ++ uF)
    let uVerts := incidentVertsListM uL
    obtain ⟨_, hp_all⟩ := tryBallStableListM_eq_some hc hb1_inter
      (fun v hv ↦ multiIncidentVerts_subset_verts M B₁ ((incidentVertsListM_iff hb1_inter v).mp hv))
      hall
    have huVerts_cov : ∀ v ∈ uVerts, v < B ∧ ∀ w, 0 < M.mult v w → w < B := by
      intro v hv
      obtain ⟨e, he, hve⟩ := mem_incidentVertsListM.mp hv
      rw [(listDedup_props _).2, List.mem_append] at he
      rcases he with he1 | heF
      · obtain ⟨_, a, b, hda, hdb, hl⟩ := mem_ballEdgesM_iff.mp ((hb1_iff e).mp he1)
        rw [(M.toGraph_isLink.mp hl).1, Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact hcov_M a (hda.trans (by exact_mod_cast le_max_left _ _))
        · exact hcov_M b (hdb.trans (by exact_mod_cast le_max_left _ _))
      · simp only [uF, List.mem_flatMap, List.mem_filter] at heF
        obtain ⟨rec, ⟨hrec, _⟩, herec⟩ := heF
        obtain ⟨hv_in, _, _, hball⟩ := hp_all rec hrec
        have hvI : rec.1 ∈ multiIncidentVerts M B₁ :=
          (incidentVertsListM_iff hb1_inter rec.1).mp hv_in
        have he_w := (hball e).mp herec
        rw [hB₁_inter, multiWalkEdgeSet_succ] at he_w
        obtain ⟨hu_del, w, hdw, hinc_w⟩ := he_w
        obtain ⟨z, hl_w⟩ := hinc_w
        obtain ⟨h1, h2, _⟩ := (M.deleteEdges_isLink_iff U₁).mp hl_w
        rw [h1, Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact hcov w.1 (.inl (.inr (mem_biUnion hvI (mem_iUnion.mpr ⟨_,
            ⟨w, SimpleGraph.mem_metricBall_iff.mpr (hdw.trans (by exact_mod_cast Nat.le_succ k₀)),
              rfl⟩⟩))))
        · refine hcov v (.inr ⟨rec.1, hu_del, w.1, w.2, hvI,
            hdw.trans (by exact_mod_cast Nat.le_succ k₀), ?_⟩)
          exact ⟨v, M.toGraph_isLink.mpr ⟨rfl, Nat.zero_lt_of_lt h2⟩⟩
    obtain ⟨bdryRaw, hbdry⟩ := isSome_listFlatMapOpt (f := fun (q : CSM × List MultiEdge) v ↦
      (tryIncMultsM q.1 v).map fun ps ↦ if hasOuterEdgeBoolM q.2 v ps then [v] else [])
      (a := ((c, fuel), uL)) (l := uVerts) fun v hv ↦ by
        obtain ⟨ps, hps⟩ := tryIncMultsM_ready hc hcr (huVerts_cov v hv).1 (huVerts_cov v hv).2
        exact ⟨_, by rw [hps, map_some]⟩
    let s := Nat.pair r₀ (Nat.pair n₀ (Nat.pair k₀ fuel))
    refine ⟨s, countClasses bdryAdjM (uL.filter fun e ↦ !decide (e ∈ eL),
      uVerts) (listDedup bdryRaw), ?_⟩
    rw [tryMagicCompMulti_eq_stages]
    have hs1 : s.unpair.1 = r₀ := by simp [s]
    have hs2 : s.unpair.2.unpair.1 = n₀ := by simp [s]
    have hs3 : s.unpair.2.unpair.2.unpair.1 = k₀ := by simp [s]
    have hs4 : s.unpair.2.unpair.2.unpair.2 = fuel := by simp [s]
    simp only [hk0, ↓reduceIte, hs1, hs2, hs3, hs4]
    dsimp only [tryMagicStage1, tryMagicStage2, tryMagicStage2a, tryMagicStage2b, tryMagicStage3,
      tryBdryVertsM, v₀] at hb0 hb1 ⊢
    have hr0_ne : r₀ ≠ 0 := by omega
    simp only [hr0_ne, ↓reduceIte, tryMinVertM_ready hc hcr hV hv₀_lt, heL, hwL, hb0, hsub1, hsub2,
      Bool.and_self, Bool.not_true, Bool.false_eq_true, bind_some, hk1, hk1_eq, ne_eq,
      not_true_eq_false, hb1, map_some, hk2, hk2_eq, hall]
    rw [hbdry, map_some]

end SoundnessMagicM
end MagicCompMulti

end Papers.arxiv_2409_03113
