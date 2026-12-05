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

public import Papers.arxiv_2409_03113.SeparationMulti
public import TauCeti.Computability.Hierarchy.Basic

import PaperLib.Combinatorics.Graph.Degree
import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Computability.Primrec.Code
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.RE

/-!
# Bounded Multigraph Evaluation, `compApproxMultiCode`, and Uniform `IsPi` Predicates

Primitive-recursive bounded multigraph evaluators (`tryVertM` through `tryCompApproxM`),
`compApproxMultiCode_eq`, and uniform `IsPi` complexity predicates for Section 5
(`main.tex` Remark `L744–L746`, Thm 5.1 `\label{thm:eulerian-path-general}` `L757–L779`,
Thm 5.5 `L2011–L2022`; Errata: None) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Encodable Denumerable Set Nat.Partrec.Code
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Bounded Multigraph Step Evaluators and `compApproxMultiCode` -/

section BoundedEvalM

/-- Canonical multiedge carrier `(s(u, v), k)` on `ℕ`. -/
abbrev MultiEdge : Type := Sym2 ℕ × ℕ
/-- Finite set of multiedges on `ℕ`. -/
abbrev MultiFinset : Type := Finset MultiEdge
/-- Pair of multigraph code and step bound. -/
abbrev CSM : Type := NatMultiGraphCode × ℕ
/-- Multigraph code, step bound, and decoded edge list. -/
abbrev CSEM : Type := CSM × List MultiEdge
/-- Multigraph code, step bound, decoded edge list, and exploration radius. -/
abbrev CSEQM : Type := CSEM × ℕ
/-- Bounded BFS state `(visitedVertices, collectedEdges)`. -/
abbrev BallSt : Type := List ℕ × List MultiEdge
/-- Stability record `(vertex, stabilized?, ballEdgeList)`. -/
abbrev SRecM : Type := ℕ × Bool × List MultiEdge

section BoundedPrimrecM
open Primrec (fst snd const pair eq ite cond option_bind option_map option_some list_cons
  list_append list_head? list_range list_map list_flatMap list_foldl listFilterMap nat_add nat_mul
  nat_le nat_rec' unpair succ)

private theorem primrec_natMultiGraphCodeEquiv : Primrec natMultiGraphCodeEquiv :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl)
private theorem primrec_ofNatCode : Primrec ofNatCode :=
  (Primrec.ofNat Nat.Partrec.Code).of_eq fun _ ↦ by rw [← ofNatCode_eq]
private theorem primrec_e1 : Primrec fun e : MultiEdge ↦ (sym2NatEquiv e.1).1 :=
  fst.comp (primrec_sym2NatEquiv.comp fst)
private theorem primrec_e2 :
    Primrec fun e : MultiEdge ↦ (sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2 :=
  nat_add.comp primrec_e1 (snd.comp (primrec_sym2NatEquiv.comp fst))
private theorem primrec_evalCodeM {α : Type*} [Primcodable α] {f : NatMultiGraphCode → ℕ}
    {sel : ℕ × ℕ × ℕ → ℕ} (hs : Primrec sel) (he : ∀ c, sel (natMultiGraphCodeEquiv c) = f c)
    {g : α → CSM} (hg : Primrec g) {h : α → ℕ} (hh : Primrec h) :
    Primrec fun a ↦ evaln (g a).2 (ofNatCode (f (g a).1)) (h a) :=
  primrec_evaln.comp (((snd.comp hg).pair (primrec_ofNatCode.comp
    (((hs.comp primrec_natMultiGraphCodeEquiv).of_eq he).comp (fst.comp hg)))).pair hh)

/-- Bounded query for vertex membership `v ∈ V(M)` at step bound `cs.2`. -/
def tryVertM (cs : CSM) (v : ℕ) : Option Bool :=
  (evaln cs.2 (ofNatCode cs.1.vCode) v).map fun y ↦ decide (y = 1)
theorem tryVertM_def (cs : CSM) (v : ℕ) : tryVertM cs v =
    (evaln cs.2 (ofNatCode cs.1.vCode) v).map fun y ↦ decide (y = 1) := by rw [tryVertM]
theorem primrec₂_tryVertM : Primrec₂ tryVertM := (option_map (primrec_evalCodeM fst
  (fun c ↦ (natMultiGraphCodeEquiv_apply c).symm ▸ rfl) fst snd)
  ((eq.comp snd (const 1)).decide).to₂).to₂
/-- Bounded query for edge multiplicity `M.mult u v` at step bound `cs.2`. -/
def tryMultM (cs : CSM) (u v : ℕ) : Option ℕ := evaln cs.2 (ofNatCode cs.1.multCode) (Nat.pair u v)
theorem tryMultM_def (cs : CSM) (u v : ℕ) :
    tryMultM cs u v = evaln cs.2 (ofNatCode cs.1.multCode) (Nat.pair u v) := by rw [tryMultM]
theorem primrec_tryMultM : Primrec fun p : CSM × ℕ × ℕ ↦ tryMultM p.1 p.2.1 p.2.2 :=
  primrec_evalCodeM (fst.comp snd) (fun c ↦ (natMultiGraphCodeEquiv_apply c).symm ▸ rfl) fst
    (Primrec₂.natPair.comp (fst.comp snd) (snd.comp snd))
/-- Bounded query for vertex degree `M.toGraph.degree v` at step bound `cs.2`. -/
def tryDegM (cs : CSM) (v : ℕ) : Option ℕ := evaln cs.2 (ofNatCode cs.1.degCode) v
theorem tryDegM_def (cs : CSM) (v : ℕ) :
    tryDegM cs v = evaln cs.2 (ofNatCode cs.1.degCode) v := by rw [tryDegM]
theorem primrec₂_tryDegM : Primrec₂ tryDegM := (primrec_evalCodeM (snd.comp snd)
  (fun c ↦ (natMultiGraphCodeEquiv_apply c).symm ▸ rfl) fst snd).to₂
/-- Bounded query for the minimum vertex `sInf M.verts` certified by stage `cs.2`. -/
def tryMinVertM (cs : CSM) : Option ℕ :=
  (((List.range cs.2).filter fun v ↦ decide (tryVertM cs v = some true)).head?).bind fun v₀ ↦
    if (List.range v₀).all fun u ↦ decide (tryVertM cs u = some false) then some v₀ else none
theorem tryMinVertM_def (cs : CSM) : tryMinVertM cs = (((List.range cs.2).filter fun v ↦
    decide (tryVertM cs v = some true)).head?).bind fun v₀ ↦ if (List.range v₀).all fun u ↦
      decide (tryVertM cs u = some false) then some v₀ else none := by rw [tryMinVertM]
theorem primrec_tryMinVertM : Primrec tryMinVertM :=
  option_bind (list_head?.comp (primrec_listFilter_bool (list_range.comp snd)
    ((eq.comp primrec₂_tryVertM (const (some true))).decide).to₂)) (ite (eq.comp
    (primrec_listAll_bool (list_range.comp snd) ((eq.comp (primrec₂_tryVertM.comp (fst.comp fst)
      snd) (const (some false))).decide).to₂) (const true)) (option_some.comp snd) (const none)).to₂
/-- Bounded `(neighbor, multiplicity)` list incident to `v`, certified by `degCode`. -/
def tryIncMultsM (cs : CSM) (v : ℕ) : Option (List (ℕ × ℕ)) := (tryDegM cs v).bind fun d ↦
  let ps := (List.range cs.2).filterMap fun w ↦
    (tryMultM cs v w).bind fun m ↦ if m = 0 then none else some (w, m)
  if ps.foldl (fun a p ↦ a + (if p.1 = v then 2 else 1) * p.2) 0 = d then some ps else none
theorem tryIncMultsM_def (cs : CSM) (v : ℕ) : tryIncMultsM cs v = (tryDegM cs v).bind fun d ↦
    let ps := (List.range cs.2).filterMap fun w ↦
      (tryMultM cs v w).bind fun m ↦ if m = 0 then none else some (w, m)
    if ps.foldl (fun a p ↦ a + (if p.1 = v then 2 else 1) * p.2) 0 = d then some ps else none := by
  rw [tryIncMultsM]
theorem primrec₂_tryIncMultsM : Primrec₂ tryIncMultsM :=
  have hps := listFilterMap (list_range.comp (snd.comp fst)) (option_bind (primrec_tryMultM.comp
    ((fst.comp fst).pair ((snd.comp fst).pair snd))) (ite (eq.comp snd (const 0)) (const none)
      (option_some.comp ((snd.comp fst).pair snd))).to₂).to₂
  (option_bind primrec₂_tryDegM (ite (eq.comp (list_foldl (hps.comp fst) (const 0)
    (nat_add.comp (fst.comp snd) (nat_mul.comp (ite (eq.comp (fst.comp (snd.comp snd))
      (snd.comp (fst.comp fst))) (const 2) (const 1)) (snd.comp (snd.comp snd)))).to₂) snd)
    (option_some.comp (hps.comp fst)) (const none)).to₂).to₂.of_eq fun _ _ ↦ rfl
/-- Bounded filter of multiedges in `E` belonging to `E(M.toGraph)`. -/
def tryFilterEdgesM (cs : CSM) (E : MultiFinset) : Option (List MultiEdge) :=
  listFlatMapOpt (fun cs' (e : MultiEdge) ↦ let p := sym2NatEquiv e.1
    (tryMultM cs' p.1 (p.1 + p.2)).map fun m ↦ if e.2 < m then [e] else []) cs (finsetToList E)
theorem tryFilterEdgesM_def (cs : CSM) (E : MultiFinset) : tryFilterEdgesM cs E =
    listFlatMapOpt (fun cs' (e : MultiEdge) ↦ let p := sym2NatEquiv e.1
      (tryMultM cs' p.1 (p.1 + p.2)).map fun m ↦ if e.2 < m then [e] else []) cs
      (finsetToList E) := by rw [tryFilterEdgesM]
theorem primrec₂_tryFilterEdgesM : Primrec₂ tryFilterEdgesM :=
  (primrec_listFlatMapOpt (option_map (primrec_tryMultM.comp (fst.pair ((primrec_e1.comp snd).pair
    (primrec_e2.comp snd)))) (ite (nat_le.comp (succ.comp (snd.comp (snd.comp fst))) snd)
    (list_cons.comp (snd.comp fst) (const [])) (const [])).to₂).to₂ fst
    (primrec_finsetToList.comp snd)).to₂
/-- Single bounded BFS expansion step in `M \ q.2`, collecting reached vertices and edges. -/
def tryBallStepM (q : CSEM) (st : BallSt) : Option BallSt :=
  (listFlatMapOpt (fun (q' : CSEM) u ↦ (tryIncMultsM q'.1 u).map fun ps ↦
    ps.flatMap fun p ↦ (List.range p.2).filterMap fun j ↦
      let e := (s(u, p.1), j); if e ∈ q'.2 then none else some (p.1, e)) q st.1).map
    fun pairs ↦ (listDedup (st.1 ++ pairs.map Prod.fst), listDedup (st.2 ++ pairs.map Prod.snd))
theorem tryBallStepM_def (q : CSEM) (st : BallSt) : tryBallStepM q st =
    (listFlatMapOpt (fun (q' : CSEM) u ↦ (tryIncMultsM q'.1 u).map fun ps ↦
      ps.flatMap fun p ↦ (List.range p.2).filterMap fun j ↦ let e := (s(u, p.1), j)
        if e ∈ q'.2 then none else some (p.1, e)) q st.1).map fun pairs ↦
      (listDedup (st.1 ++ pairs.map Prod.fst), listDedup (st.2 ++ pairs.map Prod.snd)) := by
  rw [tryBallStepM]
theorem primrec₂_tryBallStepM : Primrec₂ tryBallStepM :=
  have he : Primrec fun t : ((CSEM × ℕ) × ℕ × ℕ) × ℕ ↦ (s(t.1.1.2, t.1.2.1), t.2) :=
    (primrec_sym2Mk.comp (snd.comp (fst.comp fst)) (fst.comp (snd.comp fst))).pair snd
  have hf := (listFilterMap (list_range.comp (snd.comp snd)) (ite (primrecRel_listMem.comp he
    (snd.comp (fst.comp (fst.comp fst)))) (const none)
    (option_some.comp ((fst.comp (snd.comp fst)).pair he))).to₂).to₂
  (option_map (primrec_listFlatMapOpt (option_map (primrec₂_tryIncMultsM.comp (fst.comp fst) snd)
    (list_flatMap snd (hf.comp (fst.comp fst) snd).to₂).to₂).to₂ fst (fst.comp snd))
    ((primrec_listDedup.comp (list_append.comp (fst.comp (snd.comp fst)) (list_map snd
      (fst.comp snd).to₂))).pair (primrec_listDedup.comp (list_append.comp (snd.comp (snd.comp fst))
      (list_map snd (snd.comp snd).to₂)))).to₂).to₂.of_eq fun _ _ ↦ rfl
/-- Bounded BFS of depth `k` starting from `v₀` in `M \ q.2`. -/
def tryBallM (q : CSEM) (v₀ k : ℕ) : Option BallSt := Nat.rec
  (motive := fun _ ↦ Option BallSt) (some ([v₀], [])) (fun _ ih ↦ ih.bind (tryBallStepM q)) k
theorem tryBallM_def (q : CSEM) (v₀ k : ℕ) : tryBallM q v₀ k = Nat.rec (motive := fun _ ↦
    Option BallSt) (some ([v₀], [])) (fun _ ih ↦ ih.bind (tryBallStepM q)) k := by rw [tryBallM]
theorem tryBallM_zero (q : CSEM) (v₀) : tryBallM q v₀ 0 = some ([v₀], []) := by rw [tryBallM]; rfl
theorem tryBallM_succ (q : CSEM) (v₀ k : ℕ) :
    tryBallM q v₀ (k + 1) = (tryBallM q v₀ k).bind (tryBallStepM q) := by rw [tryBallM, tryBallM]
theorem primrec_tryBallM : Primrec fun p : CSEM × ℕ × ℕ ↦ tryBallM p.1 p.2.1 p.2.2 :=
  (nat_rec' (snd.comp snd) (option_some.comp ((list_cons.comp (fst.comp snd) (const [])).pair
    (const []))) (option_bind (snd.comp snd) (primrec₂_tryBallStepM.comp (fst.comp (fst.comp fst))
      snd).to₂).to₂).of_eq fun _ ↦ rfl
/-- Bounded enumeration of multiedges in `M` with both endpoints at distance `≤ r` from `v₀`. -/
def tryInducedBallEdgesM (cs : CSM) (v₀ r : ℕ) : Option (List MultiEdge) :=
  (tryBallM (cs, []) v₀ r).bind fun st₀ ↦ (tryBallStepM (cs, []) st₀).map fun st₁ ↦ st₁.2.filter
    fun e ↦ let p := sym2NatEquiv e.1; decide (p.1 ∈ st₀.1) && decide (p.1 + p.2 ∈ st₀.1)
theorem tryInducedBallEdgesM_def (cs : CSM) (v₀ r : ℕ) : tryInducedBallEdgesM cs v₀ r =
    (tryBallM (cs, []) v₀ r).bind fun st₀ ↦ (tryBallStepM (cs, []) st₀).map fun st₁ ↦ st₁.2.filter
      fun e ↦ let p := sym2NatEquiv e.1; decide (p.1 ∈ st₀.1) && decide (p.1 + p.2 ∈ st₀.1) := by
  rw [tryInducedBallEdgesM]
theorem primrec_tryInducedBallEdgesM :
    Primrec fun p : CSM × ℕ × ℕ ↦ tryInducedBallEdgesM p.1 p.2.1 p.2.2 :=
  have hv := fst.comp (snd.comp (fst.comp fst))
  (option_bind (primrec_tryBallM.comp ((fst.pair (const [])).pair snd)) (option_map
    (primrec₂_tryBallStepM.comp ((fst.comp fst).pair (const [])) snd) (primrec_listFilter_bool
      (snd.comp snd) (Primrec.and.comp (primrecRel_listMem.comp (primrec_e1.comp snd) hv).decide
        (primrecRel_listMem.comp (primrec_e2.comp snd) hv).decide).to₂).to₂).to₂).of_eq fun _ ↦ rfl
/-- Boolean check that every multiedge in `l₁` lies in `l₂`. -/
def edgeListSubsetBoolM (l₁ l₂ : List MultiEdge) : Bool := l₁.all fun e ↦ decide (e ∈ l₂)
theorem edgeListSubsetBoolM_def (l₁ l₂ : List MultiEdge) :
    edgeListSubsetBoolM l₁ l₂ = l₁.all fun e ↦ decide (e ∈ l₂) := by rw [edgeListSubsetBoolM]
theorem edgeListSubsetBoolM_eq_true {l₁ l₂ : List MultiEdge} :
    edgeListSubsetBoolM l₁ l₂ = true ↔ ∀ e ∈ l₁, e ∈ l₂ := by rw [edgeListSubsetBoolM]; simp
theorem primrec₂_edgeListSubsetBoolM : Primrec₂ edgeListSubsetBoolM :=
  (primrec_listAll_bool fst ((primrecRel_listMem.comp snd (snd.comp fst)).decide).to₂).to₂
/-- Deduplicated list of endpoints of multiedges in `l`. -/
def incidentVertsListM (l : List MultiEdge) : List ℕ := listDedup <| l.flatMap fun e ↦
  [(sym2NatEquiv e.1).1, (sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2]
theorem incidentVertsListM_def (l : List MultiEdge) : incidentVertsListM l = listDedup (l.flatMap
    fun e ↦ [(sym2NatEquiv e.1).1, (sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2]) := by
  rw [incidentVertsListM]
theorem mem_incidentVertsListM {l : List MultiEdge} {v : ℕ} :
    v ∈ incidentVertsListM l ↔ ∃ e ∈ l, v ∈ e.1 := by
  simp only [incidentVertsListM, (listDedup_props _).2, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  exact exists_congr fun e ↦ and_congr_right fun _ ↦ by
    conv_rhs => rw [← sym2NatEquiv_eta e.1, Sym2.mem_iff]
theorem primrec_incidentVertsListM : Primrec incidentVertsListM :=
  primrec_listDedup.comp <| list_flatMap Primrec.id
    (list_cons.comp (primrec_e1.comp snd) (list_cons.comp (primrec_e2.comp snd) (const []))).to₂
/-- Bounded check whether `multiWalkEdgeSet` around `v` stabilized between `q.2` and `q.2 + 1`. -/
def tryBallStableM (q : CSEQM) (v : ℕ) : Option (Bool × List MultiEdge) :=
  (tryBallM q.1 v q.2).bind fun s₀ ↦ (tryBallStepM q.1 s₀).map fun s₁ ↦
    (edgeListSubsetBoolM s₀.2 s₁.2 && edgeListSubsetBoolM s₁.2 s₀.2, s₁.2)
theorem tryBallStableM_def (q : CSEQM) (v : ℕ) : tryBallStableM q v = (tryBallM q.1 v q.2).bind
    fun s₀ ↦ (tryBallStepM q.1 s₀).map fun s₁ ↦
      (edgeListSubsetBoolM s₀.2 s₁.2 && edgeListSubsetBoolM s₁.2 s₀.2, s₁.2) := by
  rw [tryBallStableM]
theorem primrec₂_tryBallStableM : Primrec₂ tryBallStableM :=
  (option_bind (primrec_tryBallM.comp ((fst.comp fst).pair (snd.pair (snd.comp fst))))
    (option_map (primrec₂_tryBallStepM.comp (fst.comp (fst.comp fst)) snd) ((Primrec.and.comp
      (primrec₂_edgeListSubsetBoolM.comp (snd.comp (snd.comp fst)) (snd.comp snd))
      (primrec₂_edgeListSubsetBoolM.comp (snd.comp snd) (snd.comp (snd.comp fst)))).pair
      (snd.comp snd)).to₂).to₂).to₂.of_eq fun _ _ ↦ rfl
/-- Bounded stability record evaluation across a list of incident vertices. -/
def tryBallStableListM (q : CSEQM) (vs : List ℕ) : Option (List SRecM) :=
  listFlatMapOpt (fun (q' : CSEM × ℕ) v ↦ (tryBallStableM q' v).map fun r ↦ [(v, r)]) q vs
theorem tryBallStableListM_def (q : CSEQM) (vs : List ℕ) : tryBallStableListM q vs =
    listFlatMapOpt (fun (q' : CSEM × ℕ) v ↦ (tryBallStableM q' v).map fun r ↦ [(v, r)]) q vs := by
  rw [tryBallStableListM]
theorem primrec₂_tryBallStableListM : Primrec₂ tryBallStableListM :=
  (primrec_listFlatMapOpt (option_map primrec₂_tryBallStableM (list_cons.comp
    ((snd.comp fst).pair snd) (const [])).to₂).to₂ fst snd).to₂.of_eq fun _ _ ↦ rfl
/-- Overlap predicate between two multigraph stability edge-ball records. -/
def pairEdgeOverlapM (_ : Unit) (p q : SRecM) : Bool := p.2.2.any fun e ↦ decide (e ∈ q.2.2)
theorem pairEdgeOverlapM_def (u : Unit) (p q : SRecM) :
    pairEdgeOverlapM u p q = p.2.2.any fun e ↦ decide (e ∈ q.2.2) := by rw [pairEdgeOverlapM]
theorem primrec_pairEdgeOverlapM :
    Primrec fun t : Unit × SRecM × SRecM ↦ pairEdgeOverlapM t.1 t.2.1 t.2.2 :=
  primrec_listAny_bool (snd.comp (snd.comp (fst.comp snd)))
    ((primrecRel_listMem.comp snd (snd.comp (snd.comp (snd.comp (snd.comp fst))))).decide).to₂
/-- Bounded computation of `compApproxMulti` together with the full `SRecM` list from `q.1.2`. -/
def tryCompApproxWithAllM (q : CSEQM) : Option (ℕ × List SRecM) :=
  if q.1.2 = [] then (tryMinVertM q.1.1).bind fun v₀ ↦
    (tryBallStableM ((q.1.1, []), q.2) v₀).map fun r ↦ (if r.1 then 0 else 1, [])
  else (tryBallStableListM q (incidentVertsListM q.1.2)).map fun all ↦
    (countClasses pairEdgeOverlapM () (listDedup (all.filter fun r ↦ !r.2.1)), all)
theorem tryCompApproxWithAllM_def (q : CSEQM) : tryCompApproxWithAllM q = if q.1.2 = [] then
    (tryMinVertM q.1.1).bind fun v₀ ↦ (tryBallStableM ((q.1.1, []), q.2) v₀).map fun r ↦
      (if r.1 then 0 else 1, []) else (tryBallStableListM q (incidentVertsListM q.1.2)).map
    fun all ↦ (countClasses pairEdgeOverlapM () (listDedup (all.filter fun r ↦ !r.2.1)), all) := by
  rw [tryCompApproxWithAllM]
theorem primrec_tryCompApproxWithAllM : Primrec tryCompApproxWithAllM :=
  have hst := primrec₂_tryBallStableM.comp
    (((fst.comp (fst.comp fst)).pair (const [])).pair (snd.comp fst)) snd
  have h01 : Primrec₂ fun (_ : CSEQM × ℕ) (r : Bool × List MultiEdge) ↦
      (if r.1 then 0 else 1, ([] : List SRecM)) :=
    ((cond (fst.comp snd) (const 0) (const 1)).pair (const [])).to₂.of_eq fun _ r ↦ by
      cases r.1 <;> rfl
  have hcnt : Primrec₂ fun (_ : CSEQM) (all : List SRecM) ↦
      (countClasses pairEdgeOverlapM () (listDedup (all.filter fun r ↦ !r.2.1)), all) :=
    (((primrec₂_countClasses primrec_pairEdgeOverlapM).comp (const ()) (primrec_listDedup.comp
      (primrec_listFilter_bool snd (Primrec.not.comp (fst.comp (snd.comp snd))).to₂))).pair
      snd).to₂.of_eq fun _ _ ↦ rfl
  (ite (eq.comp (snd.comp fst) (const [])) (option_bind (primrec_tryMinVertM.comp (fst.comp fst))
    (option_map hst h01).to₂) (option_map (primrec₂_tryBallStableListM.comp Primrec.id
    (primrec_incidentVertsListM.comp (snd.comp fst))) hcnt)).of_eq fun _ ↦ rfl
/-- Bounded computation of `compApproxMulti` from a pre-filtered multiedge list `q.1.2`. -/
def tryCompApproxListM (q : CSEQM) : Option ℕ := (tryCompApproxWithAllM q).map Prod.fst
theorem tryCompApproxListM_def (q : CSEQM) :
    tryCompApproxListM q = (tryCompApproxWithAllM q).map Prod.fst := by rw [tryCompApproxListM]
theorem primrec_tryCompApproxListM : Primrec tryCompApproxListM :=
  option_map primrec_tryCompApproxWithAllM (fst.comp snd).to₂
/-- Stage-`s` bounded evaluator for `compApproxMultiCode`. -/
def tryCompApproxM (p : NatMultiGraphCode × MultiFinset × ℕ) (s : ℕ) : Option ℕ :=
  (tryFilterEdgesM (p.1, s) p.2.1).bind fun eL ↦ tryCompApproxListM (((p.1, s), eL), p.2.2)
theorem tryCompApproxM_def (p : NatMultiGraphCode × MultiFinset × ℕ) (s : ℕ) : tryCompApproxM p s =
    (tryFilterEdgesM (p.1, s) p.2.1).bind fun eL ↦ tryCompApproxListM (((p.1, s), eL), p.2.2) := by
  rw [tryCompApproxM]
theorem primrec₂_tryCompApproxM : Primrec₂ tryCompApproxM :=
  (option_bind (primrec₂_tryFilterEdgesM.comp ((fst.comp fst).pair snd) (fst.comp (snd.comp fst)))
    (primrec_tryCompApproxListM.comp ((((fst.comp (fst.comp fst)).pair (snd.comp fst)).pair
      snd).pair (snd.comp (snd.comp (fst.comp fst))))).to₂).to₂.of_eq fun _ _ ↦ rfl
end BoundedPrimrecM

/-- Uniform partial computable stage-`n` upper approximation `compApproxMultiCode (c, E, n)`. -/
def compApproxMultiCode (p : NatMultiGraphCode × Finset (Sym2 ℕ × ℕ) × ℕ) : Part ℕ :=
  Nat.rfindOpt (tryCompApproxM p)
theorem compApproxMultiCode_def (p : NatMultiGraphCode × Finset (Sym2 ℕ × ℕ) × ℕ) :
    compApproxMultiCode p = Nat.rfindOpt (tryCompApproxM p) := by rw [compApproxMultiCode]
/-- `compApproxMultiCode` is partial recursive uniformly in `(c, E, n)`. -/
theorem partrec_compApproxMultiCode : Partrec compApproxMultiCode :=
  Partrec.rfindOpt primrec₂_tryCompApproxM.to_comp
end BoundedEvalM

/-! ### 2. Soundness, Readiness, and `compApproxMultiCode_eq` -/

section EvalSoundnessM
open Option (bind_eq_some_iff map_eq_some_iff isSome_iff_exists bind_some map_some)
open List (mem_flatMap mem_filterMap mem_toFinset all_eq_true)

private theorem rfindOpt_eq_some_of {α : Type*} {f : ℕ → Option α} {a : α}
    (hex : ∃ s b, f s = some b) (hsound : ∀ s b, f s = some b → b = a) :
    Nat.rfindOpt f = Part.some a := by
  have hd : (Nat.rfindOpt f).Dom := let ⟨s, b, hb⟩ := hex; Nat.rfindOpt_dom.mpr ⟨s, b, hb⟩
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec (Part.get_mem hd); rw [← Part.some_get hd, hsound s' _ hs']
private theorem evaln_exists_bound (c : Nat.Partrec.Code) (S : Finset ℕ)
    (h : ∀ x ∈ S, (c.eval x).Dom) : ∃ s, ∀ x ∈ S, (evaln s c x).isSome := by
  classical
  choose f hf using fun x hx ↦ evaln_complete.mp (Part.get_mem (h x hx))
  exact ⟨S.attach.sup fun x ↦ f x.1 x.2, fun x hx ↦ isSome_iff_exists.mpr
    ⟨_, evaln_mono (Finset.le_sup (Finset.mem_attach S ⟨x, hx⟩)) (hf x hx)⟩⟩
private theorem mem_edge_iff_inc {M : NatMultiGraph} {e : MultiEdge} (he : e ∈ E(M.toGraph))
    {v : ℕ} : v ∈ e.1 ↔ M.toGraph.Inc e v := by
  refine ⟨fun hv ↦ ?_, fun ⟨w, hw⟩ ↦ (M.toGraph_isLink.mp hw).1 ▸ Sym2.mem_mk_left v w⟩
  obtain ⟨_, _, h⟩ := M.toGraph.exists_isLink_of_mem_edgeSet he
  rw [(M.toGraph_isLink.mp h).1, Sym2.mem_iff] at hv
  exact hv.elim (· ▸ h.inc_left) (· ▸ h.inc_right)
private theorem edist_congr_graph {H₁ H₂ : Graph ℕ MultiEdge} (hH : H₁ = H₂) {a b : ℕ}
    (ha₁ : a ∈ V(H₁)) (hb₁ : b ∈ V(H₁)) (ha₂ : a ∈ V(H₂)) (hb₂ : b ∈ V(H₂)) :
    H₁.toSimpleGraph.edist ⟨a, ha₁⟩ ⟨b, hb₁⟩ = H₂.toSimpleGraph.edist ⟨a, ha₂⟩ ⟨b, hb₂⟩ := by
  subst hH; rfl

/-- Step-bound readiness certifying all multigraph `evaln` queries `< B` halt by step `s`. -/
def CodeReadyM (c : NatMultiGraphCode) (s B : ℕ) : Prop :=
  B ≤ s ∧ (∀ v < B, (evaln s (ofNatCode c.vCode) v).isSome) ∧
  (∀ v < B, (evaln s (ofNatCode c.degCode) v).isSome) ∧
  (∀ u < B, ∀ v < B, (evaln s (ofNatCode c.multCode) (Nat.pair u v)).isSome)
theorem codeReadyM_def (c : NatMultiGraphCode) (s B : ℕ) : CodeReadyM c s B ↔
    B ≤ s ∧ (∀ v < B, (evaln s (ofNatCode c.vCode) v).isSome) ∧
    (∀ v < B, (evaln s (ofNatCode c.degCode) v).isSome) ∧
    (∀ u < B, ∀ v < B, (evaln s (ofNatCode c.multCode) (Nat.pair u v)).isSome) := Iff.rfl

variable {c : NatMultiGraphCode} {M : NatMultiGraph}

theorem tryVertM_eq_some (hc : RealizesMultiCode c M) {s v : ℕ} {b : Bool}
    (h : tryVertM (c, s) v = some b) : b = true ↔ v ∈ M.verts := by
  obtain ⟨y, hy, rfl⟩ := map_eq_some_iff.mp (tryVertM_def _ _ ▸ h)
  obtain ⟨_, hy₀, hiff⟩ := ((realizesMultiCode_def c M).mp hc).1 v
  rw [Part.mem_unique (evaln_sound hy) hy₀, decide_eq_true_eq, hiff]
theorem tryMultM_eq_some (hc : RealizesMultiCode c M) {s u v m : ℕ}
    (h : tryMultM (c, s) u v = some m) : m = M.mult u v :=
  Part.mem_unique (evaln_sound (tryMultM_def _ _ _ ▸ h))
    (((realizesMultiCode_def c M).mp hc).2.1 u v)
theorem tryDegM_eq_some (hc : RealizesMultiCode c M) {s v d : ℕ}
    (h : tryDegM (c, s) v = some d) : d = M.toGraph.degree v :=
  Part.mem_unique (evaln_sound (tryDegM_def _ _ ▸ h)) (((realizesMultiCode_def c M).mp hc).2.2.1 v)
theorem tryMinVertM_eq_some (hc : RealizesMultiCode c M) {s v₀ : ℕ}
    (h : tryMinVertM (c, s) = some v₀) : v₀ = sInf M.verts ∧ M.verts.Nonempty := by
  obtain ⟨v, hv, hite⟩ := bind_eq_some_iff.mp (tryMinVertM_def _ ▸ h)
  split_ifs at hite with hlt; obtain rfl := Option.some.inj hite
  have hm := List.mem_of_mem_head? hv; rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
  have hvM : v ∈ M.verts := (tryVertM_eq_some hc hm.2).mp rfl
  exact ⟨le_antisymm (le_csInf ⟨v, hvM⟩ fun u hu ↦ by_contra fun hlt' ↦ absurd ((tryVertM_eq_some hc
    (decide_eq_true_eq.mp (all_eq_true.mp hlt u (List.mem_range.mpr (not_le.mp hlt'))))).mpr hu)
    (by simp)) (Nat.sInf_le hvM), ⟨v, hvM⟩⟩
private theorem sublist_map_fst_filterMap {f : ℕ → Option (ℕ × ℕ)}
    (hf : ∀ w p, f w = some p → p.1 = w) :
    ∀ l : List ℕ, List.Sublist ((l.filterMap f).map Prod.fst) l
  | [] => by simp
  | x :: xs => by
    simp only [List.filterMap_cons]; cases hx : f x with
    | none => exact (sublist_map_fst_filterMap hf xs).trans (List.sublist_cons_self _ _)
    | some p => rw [List.map_cons, hf x p hx]; exact (sublist_map_fst_filterMap hf xs).cons_cons x
private theorem foldl_incMults_eq_sum {v : ℕ} {f : ℕ → ℕ} : ∀ (ps : List (ℕ × ℕ)) (acc : ℕ),
    (ps.map Prod.fst).Nodup → (∀ p ∈ ps, p.2 = f p.1) →
    ps.foldl (fun a p ↦ a + (if p.1 = v then 2 else 1) * p.2) acc =
      acc + ∑ w ∈ (ps.map Prod.fst).toFinset, (if w = v then 2 else 1) * f w
  | [], _, _, _ => by simp
  | p :: ps, acc, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons, foldl_incMults_eq_sum ps _ hnd.2 fun q hq ↦ hm q (by simp [hq]),
      List.map_cons, List.toFinset_cons, Finset.sum_insert (by simp [hnd.1]), hm p (by simp)]; omega
private theorem incMultsList_props (hc : RealizesMultiCode c M) (s v : ℕ) :
    let ps := (List.range s).filterMap fun w ↦
      (tryMultM (c, s) v w).bind fun m ↦ if m = 0 then none else some (w, m)
    (ps.map Prod.fst).Nodup ∧ ∀ p ∈ ps, p.1 < s ∧ 0 < M.mult v p.1 ∧ p.2 = M.mult v p.1 := by
  refine ⟨List.Nodup.sublist (sublist_map_fst_filterMap (fun w p hp ↦ by
    obtain ⟨m, _, hm⟩ := bind_eq_some_iff.mp hp
    split_ifs at hm; exact (Prod.mk.inj (Option.some.inj hm)).1.symm) _) List.nodup_range,
    fun p hp ↦ ?_⟩
  obtain ⟨w, hw, hm⟩ := mem_filterMap.mp hp; obtain ⟨m, hm1, hm2⟩ := bind_eq_some_iff.mp hm
  split_ifs at hm2 with hm0; obtain rfl := Option.some.inj hm2; have heq := tryMultM_eq_some hc hm1
  exact ⟨List.mem_range.mp hw, heq ▸ Nat.pos_of_ne_zero hm0, heq⟩
theorem tryIncMultsM_eq_some (hc : RealizesMultiCode c M) {s v : ℕ} {ps : List (ℕ × ℕ)}
    (h : tryIncMultsM (c, s) v = some ps) :
    (ps.map Prod.fst).Nodup ∧ ∀ w m, (w, m) ∈ ps ↔ 0 < M.mult v w ∧ m = M.mult v w := by
  obtain ⟨d, hd, hite⟩ := bind_eq_some_iff.mp (tryIncMultsM_def _ _ ▸ h)
  let ps' := (List.range s).filterMap fun w ↦
    (tryMultM (c, s) v w).bind fun m ↦ if m = 0 then none else some (w, m)
  dsimp only at hite; split_ifs at hite with hsum; obtain rfl := Option.some.inj hite
  obtain ⟨hsub, hmp⟩ := incMultsList_props hc s v
  obtain ⟨B₀, hB₀⟩ := M.exists_neighbor_bound
    (M.incidenceSet_finite ((realizesMultiCode_def c M).mp hc).2.2.2 v)
  let B := max s B₀; let g : ℕ → ℕ := fun w ↦ (if w = v then 2 else 1) * M.mult v w
  have hfold : ∑ w ∈ (ps'.map Prod.fst).toFinset, g w = ∑ w ∈ Finset.range B, g w := by
    have hz := foldl_incMults_eq_sum (v := v) (f := M.mult v) ps' 0 hsub fun p hp ↦ (hmp p hp).2.2
    rw [← zero_add (∑ w ∈ _, _), ← hz, hsum, tryDegM_eq_some hc hd,
      M.degree_toGraph_eq_sum v (B := B) fun w hw ↦ hB₀ w (le_trans (le_max_right s B₀) hw)]
  have hsub_fin : (ps'.map Prod.fst).toFinset ⊆ Finset.range B := fun w hw ↦
    let ⟨p, hp, hpe⟩ := List.mem_map.mp (mem_toFinset.mp hw)
    Finset.mem_range.mpr (hpe ▸ (hmp p hp).1.trans_le (le_max_left _ _))
  refine ⟨hsub, fun w m ↦ ⟨fun hw ↦ (hmp (w, m) hw).2, fun ⟨hpos, hm⟩ ↦ ?_⟩⟩
  subst hm; have hwB : w < B := by_contra fun hge ↦
    absurd (hB₀ w (le_trans (le_max_right s B₀) (not_lt.mp hge))) hpos.ne'
  have hwf : w ∈ (ps'.map Prod.fst).toFinset := by_contra fun hnin ↦ by
    have hle := Finset.sum_le_sum_of_subset (f := g) (Finset.subset_erase.mpr ⟨hsub_fin, hnin⟩)
    have had := Finset.add_sum_erase (Finset.range B) g (Finset.mem_range.mpr hwB)
    rw [hfold] at hle; dsimp only [g] at hle had; split_ifs at had <;> omega
  obtain ⟨⟨w', m'⟩, hp, hw'⟩ := List.mem_map.mp (mem_toFinset.mp hwf)
  dsimp only at hw'; subst hw'; exact (hmp (w', m') hp).2.2 ▸ hp
theorem tryFilterEdgesM_eq_some (hc : RealizesMultiCode c M) {s : ℕ} {E : MultiFinset}
    {eL : List MultiEdge} (h : tryFilterEdgesM (c, s) E = some eL) :
    ∀ e, e ∈ eL ↔ e ∈ (E : Set MultiEdge) ∩ E(M.toGraph) := by
  obtain ⟨hall, hmem⟩ := mem_listFlatMapOpt (tryFilterEdgesM_def _ _ ▸ h); intro e
  refine ⟨fun he ↦ ?_, fun ⟨hE, hM⟩ ↦ ?_⟩
  · obtain ⟨_, hx, _, hzs, hez⟩ := (hmem e).mp he; obtain ⟨m, hm, rfl⟩ := map_eq_some_iff.mp hzs
    split_ifs at hez with hlt
    · rw [List.mem_singleton] at hez; subst hez; refine ⟨mem_finsetToList.mp hx, ?_⟩
      rw [← Prod.eta e, ← sym2NatEquiv_eta e.1, M.mem_edgeSet_toGraph, ← tryMultM_eq_some hc hm]
      exact hlt
    · simp at hez
  · obtain ⟨_, hzs⟩ := hall e (mem_finsetToList.mpr hE)
    obtain ⟨m, hm, rfl⟩ := map_eq_some_iff.mp hzs
    have hlt : e.2 < m := by
      rw [tryMultM_eq_some hc hm]
      rwa [← Prod.eta e, ← sym2NatEquiv_eta e.1, M.mem_edgeSet_toGraph] at hM
    exact (hmem e).mpr ⟨e, mem_finsetToList.mpr hE, [e],
      map_eq_some_iff.mpr ⟨m, hm, ite_eq_left_iff.mpr (absurd hlt ·)⟩, by simp⟩
theorem tryBallStepM_eq_some (hc : RealizesMultiCode c M) {s : ℕ} {eL : List MultiEdge}
    {F : Set MultiEdge} (hE : ∀ e, e ∈ eL ↔ e ∈ F) {st st' : BallSt}
    (h : tryBallStepM ((c, s), eL) st = some st') : st'.1.Nodup ∧ st'.2.Nodup ∧
    (∀ w, w ∈ st'.1 ↔ w ∈ st.1 ∨ ∃ u ∈ st.1, ∃ e, (delM M F).IsLink e u w) ∧
    (∀ e, e ∈ st'.2 ↔ e ∈ st.2 ∨ ∃ u ∈ st.1, (delM M F).Inc e u) := by
  obtain ⟨pairs, hpairs, rfl⟩ := map_eq_some_iff.mp (tryBallStepM_def _ _ ▸ h)
  obtain ⟨hall, hm⟩ := mem_listFlatMapOpt hpairs
  have hpair : ∀ w e, (w, e) ∈ pairs ↔ ∃ u ∈ st.1, (delM M F).IsLink e u w := fun w e ↦ by
    rw [hm (w, e)]; constructor
    · rintro ⟨u, hu, _, hzs, hmem⟩; obtain ⟨ps, hps, rfl⟩ := map_eq_some_iff.mp hzs
      obtain ⟨⟨v, m⟩, hvm, hjm⟩ := mem_flatMap.mp hmem; obtain ⟨j, hj, hif⟩ := mem_filterMap.mp hjm
      dsimp only at hif; split_ifs at hif with heL
      obtain ⟨hvw, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      subst hvw; obtain ⟨_, hmeq⟩ := (tryIncMultsM_eq_some hc hps).2 v m |>.mp hvm
      exact ⟨u, hu, (M.deleteEdges_isLink_iff F).mpr
        ⟨rfl, hmeq ▸ List.mem_range.mp hj, fun hf ↦ heL ((hE _).mpr hf)⟩⟩
    · rintro ⟨u, hu, hl⟩; obtain ⟨he1, he2, heF⟩ := (M.deleteEdges_isLink_iff F).mp hl
      obtain ⟨_, hzs⟩ := hall u hu; obtain ⟨ps, hps, rfl⟩ := map_eq_some_iff.mp hzs
      refine ⟨u, hu, _, map_eq_some_iff.mpr ⟨ps, hps, rfl⟩, mem_flatMap.mpr ⟨(w, M.mult u w),
        (tryIncMultsM_eq_some hc hps).2 w (M.mult u w) |>.mpr ⟨Nat.zero_lt_of_lt he2, rfl⟩,
        mem_filterMap.mpr ⟨e.2, List.mem_range.mpr he2, ?_⟩⟩⟩
      rw [show (s(u, w), e.2) = e from Prod.ext he1.symm rfl]
      exact ite_eq_right_iff.mpr fun heL ↦ absurd ((hE e).mp heL) heF
  refine ⟨(listDedup_props _).1, (listDedup_props _).1, fun w ↦ ?_, fun e ↦ ?_⟩ <;>
    simp only [(listDedup_props _).2, List.mem_append, List.mem_map]
  · exact or_congr_right ⟨fun ⟨⟨_, e'⟩, hp, rfl⟩ ↦ let ⟨u, hu, hl⟩ := (hpair _ e').mp hp
      ⟨u, hu, e', hl⟩, fun ⟨u, hu, e', hl⟩ ↦ ⟨(w, e'), (hpair w e').mpr ⟨u, hu, hl⟩, rfl⟩⟩
  · exact or_congr_right ⟨fun ⟨⟨w, _⟩, hp, rfl⟩ ↦ let ⟨u, hu, hl⟩ := (hpair w _).mp hp
      ⟨u, hu, w, hl⟩, fun ⟨u, hu, w, hl⟩ ↦ ⟨(w, e), (hpair w e).mpr ⟨u, hu, hl⟩, rfl⟩⟩
theorem tryBallM_eq_some (hc : RealizesMultiCode c M) {s v₀ k : ℕ} (hv₀ : v₀ ∈ M.verts)
    {eL : List MultiEdge} {F : Set MultiEdge} (hE : ∀ e, e ∈ eL ↔ e ∈ F) {st : BallSt}
    (h : tryBallM ((c, s), eL) v₀ k = some st) : st.1.Nodup ∧ st.2.Nodup ∧
    (∀ u, u ∈ st.1 ↔ ∃ hu : u ∈ V(delM M F),
      (delM M F).toSimpleGraph.edist ⟨v₀, mem_delM_verts.mpr hv₀⟩ ⟨u, hu⟩ ≤ k) ∧
    (∀ e, e ∈ st.2 ↔ e ∈ multiWalkEdgeSet M F v₀ k) := by
  let H := (delM M F).toSimpleGraph; induction k generalizing st with
  | zero =>
    obtain rfl := Option.some.inj (tryBallM_zero _ _ ▸ h)
    refine ⟨List.nodup_singleton _, List.nodup_nil, fun u ↦ ?_, fun _ ↦ by simp⟩
    rw [List.mem_singleton]; exact ⟨fun hu ↦ hu.symm ▸ ⟨mem_delM_verts.mpr hv₀, by simp⟩,
      fun ⟨_, hed⟩ ↦ by simp only [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff,
        Subtype.mk.injEq] at hed; exact hed.symm⟩
  | succ k ih =>
    obtain ⟨st₀, hst0, hstep⟩ := bind_eq_some_iff.mp (tryBallM_succ _ _ _ ▸ h)
    obtain ⟨_, _, ih1, ih2⟩ := ih hst0
    obtain ⟨h1, h2, hs1, hs2⟩ := tryBallStepM_eq_some hc hE hstep
    refine ⟨h1, h2, fun u ↦ ?_, fun e ↦ ?_⟩
    · rw [hs1, ih1]; constructor
      · rintro (⟨hu, hd⟩ | ⟨x, hx, e, hl⟩)
        · exact ⟨hu, hd.trans (by exact_mod_cast Nat.le_succ k)⟩
        · obtain ⟨hxV, hdx⟩ := (ih1 x).mp hx; have huV := hl.right_mem; by_cases hxu : x = u
          · subst hxu; exact ⟨huV, hdx.trans (by exact_mod_cast Nat.le_succ k)⟩
          · exact ⟨huV, (H.edist_triangle (v := ⟨x, hxV⟩)).trans ((add_le_add hdx (H.edist_le
              (SimpleGraph.Adj.toWalk ⟨fun h ↦ hxu (congrArg Subtype.val h), e, hl⟩))).trans_eq
              (by norm_cast))⟩
      · rintro ⟨hu, hed⟩; obtain ⟨p, hp⟩ := H.exists_walk_of_edist_ne_top
          (lt_of_le_of_lt hed (ENat.natCast_lt_top _)).ne
        rcases Nat.le_or_eq_of_le_succ (show p.length ≤ k + 1 by exact_mod_cast hp.symm ▸ hed)
          with hk | _
        · exact .inl ⟨hu, (H.edist_le p).trans (by exact_mod_cast hk)⟩
        · obtain ⟨x, q₁, q₂, hq1, hq2⟩ := multi_split_walk p k (by omega)
          cases q₂ with | nil => simp at hq2; omega | @cons _ _ _ hadj q₂' =>
            have hq20 : q₂'.length = 0 := by simp only [SimpleGraph.Walk.length_cons] at hq2; omega
            have hadj' : H.Adj x ⟨u, hu⟩ := SimpleGraph.Walk.eq_of_length_eq_zero hq20 ▸ hadj
            obtain ⟨e, he⟩ := hadj'.2
            exact .inr ⟨x.1, (ih1 x.1).mpr ⟨x.2, (H.edist_le q₁).trans (by exact_mod_cast hq1.le)⟩,
              e, he⟩
    · rw [hs2, ih2]
      refine ⟨fun h ↦ h.elim (fun he ↦ multiWalkEdgeSet_mono M F v₀ (Nat.le_succ k) he)
        fun ⟨u, hu, hi⟩ ↦ let ⟨huV, hd⟩ := (ih1 u).mp hu
          by rw [multiWalkEdgeSet_succ]; exact ⟨mem_delM_verts.mpr hv₀, ⟨u, huV⟩, hd, hi⟩,
        fun h ↦ by rw [multiWalkEdgeSet_succ] at h; obtain ⟨_, u, hd, hi⟩ := h
                   exact .inr ⟨u.1, (ih1 u.1).mpr ⟨u.2, hd⟩, hi⟩⟩
theorem tryInducedBallEdgesM_eq_some (hc : RealizesMultiCode c M) {s v₀ r : ℕ} (hv₀ : v₀ ∈ M.verts)
    {bs : List MultiEdge} (h : tryInducedBallEdgesM (c, s) v₀ r = some bs) :
    bs.Nodup ∧ ∀ e, e ∈ bs ↔ e ∈ ballEdgesM M v₀ r := by
  obtain ⟨st₀, hst0, hm⟩ := bind_eq_some_iff.mp (tryInducedBallEdgesM_def _ _ _ ▸ h)
  obtain ⟨st₁, hst1, rfl⟩ := map_eq_some_iff.mp hm
  have hb0 := tryBallM_eq_some hc hv₀ (F := ∅) (eL := []) (by simp) hst0
  have hb1 := tryBallM_eq_some hc hv₀ (F := ∅) (eL := []) (by simp)
    (by rw [tryBallM_succ, hst0]; exact hst1)
  have hdel : delM M ∅ = M.toGraph := M.toGraph.deleteEdges_empty
  refine ⟨hb1.2.1.filter _, fun e ↦ ?_⟩
  rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hb1.2.2.2,
    mem_ballEdgesM_iff, multiWalkEdgeSet_succ]; constructor
  · rintro ⟨⟨_, x, _, w, hl⟩, hp1, hp2⟩
    have hl' : M.toGraph.IsLink e x.1 w :=
      let ⟨h1, h2, _⟩ := (M.deleteEdges_isLink_iff ∅).mp hl; M.toGraph_isLink.mpr ⟨h1, h2⟩
    have hp : ∀ z ∈ e.1, z ∈ st₀.1 := fun z hz ↦ by
      rw [← sym2NatEquiv_eta e.1, Sym2.mem_iff] at hz; exact hz.elim (· ▸ hp1) (· ▸ hp2)
    refine ⟨M.vertexSet_toGraph ▸ hv₀, ⟨x.1, hl'.left_mem⟩, ⟨w, hl'.right_mem⟩, ?_, ?_, hl'⟩ <;>
      · rw [← edist_congr_graph hdel _ _ _ _]
        exact ((hb0.2.2.1 _).mp (hp _ ((mem_edge_iff_inc hl'.edge_mem).mpr
          (by first | exact hl'.inc_left | exact hl'.inc_right)))).2
  · rintro ⟨_, x, y, hdx, hdy, hl⟩
    have hto (u : V(M.toGraph)) (hdu : M.toGraph.toSimpleGraph.edist ⟨v₀, M.vertexSet_toGraph ▸ hv₀⟩
        u ≤ r) : u.1 ∈ st₀.1 := (hb0.2.2.1 u.1).mpr
      ⟨mem_delM_verts.mpr (M.vertexSet_toGraph ▸ u.2), by rwa [edist_congr_graph hdel _ _ _ _]⟩
    have hm : ∀ z ∈ e.1, z ∈ st₀.1 := fun z hz ↦ by
      rw [(M.toGraph_isLink.mp hl).1, Sym2.mem_iff] at hz
      exact hz.elim (· ▸ hto x hdx) (· ▸ hto y hdy)
    exact ⟨⟨mem_delM_verts.mpr hv₀, ⟨x.1, mem_delM_verts.mpr (M.vertexSet_toGraph ▸ x.2)⟩,
      by rwa [edist_congr_graph hdel _ _ _ _], y.1, (M.deleteEdges_isLink_iff ∅).mpr
        ⟨(M.toGraph_isLink.mp hl).1, (M.toGraph_isLink.mp hl).2, Set.notMem_empty e⟩⟩,
      hm _ (sym2NatEquiv_mem e.1).1, hm _ (sym2NatEquiv_mem e.1).2⟩
theorem tryBallStableM_eq_some (hc : RealizesMultiCode c M) {s n v : ℕ} (hv : v ∈ M.verts)
    {eL : List MultiEdge} {F : Set MultiEdge} (hE : ∀ e, e ∈ eL ↔ e ∈ F)
    {r : Bool × List MultiEdge} (h : tryBallStableM (((c, s), eL), n) v = some r) :
    (r.1 = true ↔ multiWalkEdgeSet M F v n = multiWalkEdgeSet M F v (n + 1)) ∧
    (∀ e, e ∈ r.2 ↔ e ∈ multiWalkEdgeSet M F v (n + 1)) := by
  obtain ⟨s₀, hs0, hm⟩ := bind_eq_some_iff.mp (tryBallStableM_def _ _ ▸ h)
  obtain ⟨s₁, hs1, rfl⟩ := map_eq_some_iff.mp hm; have h0 := (tryBallM_eq_some hc hv hE hs0).2.2.2
  have h1 := (tryBallM_eq_some hc hv hE (by rw [tryBallM_succ, hs0]; exact hs1)).2.2.2
  refine ⟨?_, h1⟩
  simp only [Bool.and_eq_true, edgeListSubsetBoolM_eq_true, Set.ext_iff, ← h0, ← h1]
  exact ⟨fun ⟨a, b⟩ e ↦ ⟨a e, b e⟩, fun h' ↦ ⟨(h' · |>.1), (h' · |>.2)⟩⟩
theorem tryBallStableListM_eq_some (hc : RealizesMultiCode c M) {s n : ℕ} {eL : List MultiEdge}
    {F : Set MultiEdge} (hE : ∀ e, e ∈ eL ↔ e ∈ F) {vs : List ℕ} (hvs : ∀ v ∈ vs, v ∈ M.verts)
    {all : List SRecM} (h : tryBallStableListM (((c, s), eL), n) vs = some all) :
    (∀ v ∈ vs, ∃ r, (v, r) ∈ all ∧ tryBallStableM (((c, s), eL), n) v = some r) ∧
    (∀ p ∈ all, p.1 ∈ vs ∧ tryBallStableM (((c, s), eL), n) p.1 = some p.2 ∧
      (p.2.1 = true ↔ multiWalkEdgeSet M F p.1 n = multiWalkEdgeSet M F p.1 (n + 1)) ∧
      (∀ e, e ∈ p.2.2 ↔ e ∈ multiWalkEdgeSet M F p.1 (n + 1))) := by
  obtain ⟨hs, hm⟩ := mem_listFlatMapOpt (tryBallStableListM_def _ _ ▸ h)
  refine ⟨fun v hv ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨_, hzs⟩ := hs v hv; obtain ⟨r, hr, rfl⟩ := map_eq_some_iff.mp hzs
    exact ⟨r, (hm _).mpr ⟨v, hv, [(v, r)], map_eq_some_iff.mpr ⟨r, hr, rfl⟩, by simp⟩, hr⟩
  · obtain ⟨v, hv, _, hzs, hpz⟩ := (hm p).mp hp; obtain ⟨r, hr, rfl⟩ := map_eq_some_iff.mp hzs
    rw [List.mem_singleton] at hpz; subst hpz
    have hst := tryBallStableM_eq_some hc (hvs v hv) hE hr; exact ⟨hv, hr, hst.1, hst.2⟩
theorem incidentVertsListM_iff {eL : List MultiEdge} {E : MultiFinset}
    (hE : ∀ e, e ∈ eL ↔ e ∈ (E : Set MultiEdge) ∩ E(M.toGraph)) (v : ℕ) :
    v ∈ incidentVertsListM eL ↔ v ∈ multiIncidentVerts M E := by
  simp only [mem_incidentVertsListM, hE, mem_multiIncidentVerts_iff]
  exact ⟨fun ⟨e, he, hv⟩ ↦ ⟨e, he.1, (mem_edge_iff_inc he.2).mp hv⟩,
    fun ⟨e, he, hi⟩ ↦ ⟨e, ⟨he, hi.edge_mem⟩, (mem_edge_iff_inc hi.edge_mem).mpr hi⟩⟩
theorem tryCompApproxWithAllM_eq_some (hc : RealizesMultiCode c M) {s n : ℕ} {eL : List MultiEdge}
    {E : MultiFinset} (hE : ∀ e, e ∈ eL ↔ e ∈ (E : Set MultiEdge) ∩ E(M.toGraph))
    {res : ℕ × List SRecM} (h : tryCompApproxWithAllM (((c, s), eL), n) = some res) :
    res.1 = compApproxMulti M n E ∧ ((E : Set MultiEdge) ∩ E(M.toGraph) ≠ ∅ →
      (∀ v ∈ multiIncidentVerts M E,
        ∃ r, (v, r) ∈ res.2 ∧ tryBallStableM (((c, s), eL), n) v = some r) ∧
      (∀ p ∈ res.2, p.1 ∈ multiIncidentVerts M E ∧ tryBallStableM (((c, s), eL), n) p.1 = some p.2 ∧
        (p.2.1 = true ↔ multiWalkEdgeSet M E p.1 n = multiWalkEdgeSet M E p.1 (n + 1)) ∧
        (∀ e, e ∈ p.2.2 ↔ e ∈ multiWalkEdgeSet M E p.1 (n + 1)))) := by
  classical
  rw [tryCompApproxWithAllM_def] at h; by_cases hemp : eL = []
  · have hE0 : (E : Set MultiEdge) ∩ E(M.toGraph) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by simpa [hemp] using (hE e).mpr he
    have hinc : ¬ (multiIncidentVerts M E).Nonempty := fun ⟨_, hv⟩ ↦
      let ⟨e, heE, hi⟩ := mem_multiIncidentVerts_iff.mp hv
      Set.eq_empty_iff_forall_notMem.mp hE0 e ⟨heE, hi.edge_mem⟩
    simp only [hemp, ↓reduceIte, bind_eq_some_iff, map_eq_some_iff] at h
    obtain ⟨v₀, hv₀, r, hr, rfl⟩ := h; obtain ⟨rfl, hne⟩ := tryMinVertM_eq_some hc hv₀
    have hst := (tryBallStableM_eq_some hc (Nat.sInf_mem hne) (F := ∅) (by simp) hr).1
    have hc0 : ∀ m, multiWalkEdgeSet M ∅ (sInf M.verts) m = multiWalkEdgeSet M E (sInf M.verts) m :=
      fun m ↦ by rw [← multiWalkEdgeSet_inter_edgeSet M (E : Set MultiEdge) (sInf M.verts) m, hE0]
    refine ⟨?_, fun hne' ↦ absurd hE0 hne'⟩; cases hr1 : r.1 <;>
      simp only [hr1, Bool.false_eq_true, false_iff, true_iff, hc0] at hst
    exacts [(compApproxMulti_eq_one_of_unstable n hinc hne (Ne.symm hst)).symm,
      (compApproxMulti_eq_zero_of_stable n hinc hne hst.symm).symm]
  · have hinc : (multiIncidentVerts M E).Nonempty :=
      let ⟨e, he⟩ := List.exists_mem_of_ne_nil eL hemp
      let ⟨x, _, hxy⟩ := M.toGraph.exists_isLink_of_mem_edgeSet ((hE e).mp he).2
      ⟨x, mem_multiIncidentVerts_iff.mpr ⟨e, ((hE e).mp he).1, hxy.inc_left⟩⟩
    simp only [hemp, ↓reduceIte, map_eq_some_iff] at h; obtain ⟨all, hall, rfl⟩ := h
    have hvs := incidentVertsListM_iff hE
    obtain ⟨hmem_all, hp_all⟩ := tryBallStableListM_eq_some hc hE
      (fun v hv ↦ multiIncidentVerts_subset_verts M E ((hvs v).mp hv)) hall
    simp only [multiWalkEdgeSet_inter_edgeSet] at hp_all; let xs := listDedup (all.filter (!·.2.1))
    have hxp : ∀ p : SRecM, p ∈ xs ↔ p.1 ∈ multiIncidentVerts M E ∧
        tryBallStableM (((c, s), eL), n) p.1 = some p.2 ∧ p.2.1 = false := fun p ↦ by
      simp only [xs, (listDedup_props _).2, List.mem_filter, Bool.not_eq_true']
      refine ⟨fun ⟨hp, hp1⟩ ↦ let ⟨hv, hr, _⟩ := hp_all p hp; ⟨(hvs p.1).mp hv, hr, hp1⟩, ?_⟩
      rintro ⟨hv, hr, hp1⟩; obtain ⟨r, hr', hst⟩ := hmem_all p.1 ((hvs p.1).mpr hv)
      exact ⟨(Prod.ext rfl (Option.some.inj (hst.symm.trans hr)) : (p.1, r) = p) ▸ hr', hp1⟩
    have hxe : ∀ p ∈ xs, p.1 ∈ compApproxActiveMulti M n E ∧
        (∀ e, e ∈ p.2.2 ↔ e ∈ multiWalkEdgeSet M E p.1 (n + 1)) := fun p hp ↦ by
      obtain ⟨hp', hp1⟩ := List.mem_filter.mp ((listDedup_props _).2 p |>.mp hp)
      obtain ⟨hv, _, hst1, hst2⟩ := hp_all p hp'; have hp1f : p.2.1 = false := by simpa using hp1
      exact ⟨mem_compApproxActiveMulti.mpr ⟨(hvs p.1).mp hv, by simpa [hp1f, eq_comm] using hst1⟩,
        hst2⟩
    let S : Setoid {p : SRecM // p ∈ xs} := ⟨fun u v ↦ Relation.EqvGen (fun a b ↦
      pairEdgeOverlapM () a.1 b.1 = true ∨ pairEdgeOverlapM () b.1 a.1 = true) u v,
      Relation.EqvGen.is_equivalence _⟩
    let f : {p : SRecM // p ∈ xs} → {v : ℕ // v ∈ compApproxActiveMulti M n E} :=
      fun p ↦ ⟨p.1.1, (hxe p.1 p.2).1⟩
    have hfb : Function.Bijective f := ⟨fun p₁ p₂ heq ↦
      have h1 : p₁.1.1 = p₂.1.1 := congrArg Subtype.val heq
      Subtype.ext (Prod.ext h1 (Option.some.inj ((h1 ▸ ((hxp p₁.1).mp p₁.2).2.1).symm.trans
        ((hxp p₂.1).mp p₂.2).2.1))), fun v ↦ by
      obtain ⟨hvI, hvne⟩ := mem_compApproxActiveMulti.mp v.2
      obtain ⟨r, hr_all, hr⟩ := hmem_all v.1 ((hvs v.1).mpr hvI)
      exact ⟨⟨(v.1, r), (hxp _).mpr ⟨hvI, hr, Bool.eq_false_iff.mpr fun ht ↦
        hvne ((hp_all (v.1, r) hr_all).2.2.1.mp ht).symm⟩⟩, rfl⟩⟩
    let eQ : Quotient S ≃ Quotient (compApproxSetoidMulti M n E) :=
      Quotient.congr (Equiv.ofBijective f hfb) fun _ _ ↦ (eqvGen_equiv_iff _ fun a b ↦ by
        have ha := (hxe a.1 a.2).2; have hb := (hxe b.1 b.2).2
        simp only [Equiv.ofBijective_apply, f, pairEdgeOverlapM_def, List.any_eq_true,
          decide_eq_true_eq, compApproxRelMulti_iff]
        exact ⟨fun h1 ↦ h1.elim (fun ⟨e, x, y⟩ ↦ ⟨e, (ha e).mp x, (hb e).mp y⟩)
          (fun ⟨e, x, y⟩ ↦ ⟨e, (ha e).mp y, (hb e).mp x⟩),
          fun ⟨e, x, y⟩ ↦ .inl ⟨e, (ha e).mpr x, (hb e).mpr y⟩⟩).trans
        (compApproxSetoidMulti_r M n E _ _).symm
    refine ⟨?_, fun _ ↦ ⟨fun v hv ↦ hmem_all v ((hvs v).mpr hv), fun p hp ↦
      let ⟨hv, hrest⟩ := hp_all p hp; ⟨(hvs p.1).mp hv, hrest⟩⟩⟩
    rw [compApproxMulti_eq_of_nonempty n hinc, countClasses_eq_card_quotient pairEdgeOverlapM ()
      xs (listDedup_props _).1 S (fun _ _ ↦ Iff.rfl), Nat.card_congr eQ]
theorem tryCompApproxListM_eq_some (hc : RealizesMultiCode c M) {s n : ℕ} {eL : List MultiEdge}
    {E : MultiFinset} (hE : ∀ e, e ∈ eL ↔ e ∈ (E : Set MultiEdge) ∩ E(M.toGraph)) {k : ℕ}
    (h : tryCompApproxListM (((c, s), eL), n) = some k) : k = compApproxMulti M n E :=
  let ⟨_, hres, heq⟩ := map_eq_some_iff.mp (tryCompApproxListM_def _ ▸ h)
  heq ▸ (tryCompApproxWithAllM_eq_some hc hE hres).1
theorem tryCompApproxM_eq_some (hc : RealizesMultiCode c M) {E : MultiFinset} {n s k : ℕ}
    (h : tryCompApproxM (c, E, n) s = some k) : k = compApproxMulti M n E :=
  let ⟨_, heL, hca⟩ := bind_eq_some_iff.mp (tryCompApproxM_def _ _ ▸ h)
  tryCompApproxListM_eq_some hc (tryFilterEdgesM_eq_some hc heL) hca

theorem exists_codeReadyM_covering (hc : RealizesMultiCode c M) (U : Set ℕ) (hU : U.Finite)
    (E₀ : MultiFinset) : ∃ B s, CodeReadyM c s B ∧
      (∀ u ∈ U, u < B ∧ ∀ w, 0 < M.mult u w → w < B) ∧ (∀ e ∈ E₀, ∀ v ∈ e.1, v < B) := by
  obtain ⟨hvM, hmM, hdegM, hloc⟩ := (realizesMultiCode_def c M).mp hc
  have hfin : (U ∪ {w : ℕ | ∃ u ∈ U, 0 < M.mult u w}).Finite := hU.union
    ((hU.biUnion fun u _ ↦ let ⟨B₀, hB₀⟩ := M.exists_neighbor_bound (M.incidenceSet_finite hloc u)
      (Set.finite_lt_nat B₀).subset (t := {w | 0 < M.mult u w}) fun w hw ↦
        by_contra fun hge ↦ absurd (hB₀ w (not_lt.mp hge)) hw.ne').subset
      fun _ ⟨u, hu, h⟩ ↦ mem_biUnion hu h)
  let S : Finset ℕ := hfin.toFinset ∪ E₀.biUnion fun e ↦
    {(sym2NatEquiv e.1).1, (sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2}
  let B := S.sup id + 1
  obtain ⟨sv, hsv⟩ := evaln_exists_bound (ofNatCode c.vCode) (Finset.range B)
    fun v _ ↦ Part.dom_iff_mem.mpr ⟨_, (hvM v).choose_spec.1⟩
  obtain ⟨sd, hsd⟩ := evaln_exists_bound (ofNatCode c.degCode) (Finset.range B)
    fun v _ ↦ Part.dom_iff_mem.mpr ⟨_, hdegM v⟩
  obtain ⟨sm, hsm⟩ := evaln_exists_bound (ofNatCode c.multCode)
    ((Finset.range B ×ˢ Finset.range B).image fun p ↦ Nat.pair p.1 p.2) fun _ hn ↦
      let ⟨p, _, hp⟩ := Finset.mem_image.mp hn; hp ▸ Part.dom_iff_mem.mpr ⟨_, hmM p.1 p.2⟩
  let s := max B (max sv (max sd sm))
  have mono : ∀ {c' x s₀}, s₀ ≤ s → (evaln s₀ c' x).isSome → (evaln s c' x).isSome := fun hle h ↦
    let ⟨y, hy⟩ := isSome_iff_exists.mp h; isSome_iff_exists.mpr ⟨y, evaln_mono hle hy⟩
  have hlt : ∀ x ∈ S, x < B := fun x hx ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  refine ⟨B, s, ⟨by omega, fun v hv ↦ mono (by omega) (hsv _ (Finset.mem_range.mpr hv)),
    fun v hv ↦ mono (by omega) (hsd _ (Finset.mem_range.mpr hv)),
    fun u hu v hv ↦ mono (by omega) (hsm _ (Finset.mem_image.mpr ⟨(u, v),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hu, Finset.mem_range.mpr hv⟩, rfl⟩))⟩,
    fun u hu ↦ ⟨hlt u (Finset.mem_union_left _ (hfin.mem_toFinset.mpr (.inl hu))),
      fun w hwu ↦ hlt w (Finset.mem_union_left _ (hfin.mem_toFinset.mpr (.inr ⟨u, hu, hwu⟩)))⟩,
    fun e he v hv ↦ hlt v (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, ?_⟩))⟩
  rw [← sym2NatEquiv_eta e.1, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp
theorem tryMinVertM_ready (hc : RealizesMultiCode c M) {s B : ℕ} (hcr : CodeReadyM c s B)
    (hne : M.verts.Nonempty) (hinf : sInf M.verts < B) :
    tryMinVertM (c, s) = some (sInf M.verts) := by
  have htv : ∀ v < B, ∃ b, tryVertM (c, s) v = some b := fun v hv ↦
    let ⟨_, hy⟩ := isSome_iff_exists.mp (hcr.2.1 v hv); ⟨_, by rw [tryVertM_def, hy]; rfl⟩
  have hlt : ∀ u < sInf M.verts, tryVertM (c, s) u = some false := fun u hu ↦ by
    obtain ⟨b, hb⟩ := htv u (hu.trans hinf)
    cases b; exacts [hb, absurd ((tryVertM_eq_some hc hb).mp rfl) (Nat.notMem_of_lt_sInf hu)]
  obtain ⟨b, hb⟩ := htv _ hinf; have hbT : b = true := by
    cases b; exacts [absurd (Nat.sInf_mem hne) ((tryVertM_eq_some hc hb).not.mp (by simp)), rfl]
  let L := (List.range s).filter fun v ↦ decide (tryVertM (c, s) v = some true)
  have hm : sInf M.verts ∈ L := List.mem_filter.mpr
    ⟨List.mem_range.mpr (hinf.trans_le hcr.1), decide_eq_true (hbT ▸ hb)⟩
  have hhead : L.head? = some (sInf M.verts) := by
    cases hL : L with | nil => simp [hL] at hm | cons hd tl =>
      have hmem : hd ∈ L := hL ▸ List.mem_cons_self
      have hle := Nat.sInf_le ((tryVertM_eq_some hc
        (decide_eq_true_eq.mp (List.mem_filter.mp hmem).2)).mp rfl)
      have hge := (List.mem_cons.mp (hL ▸ hm)).elim (le_of_eq ∘ Eq.symm) fun h ↦ absurd
        ((List.pairwise_cons.mp (hL ▸ List.pairwise_lt_range.filter _)).1 _ h) (not_lt_of_ge hle)
      simp [le_antisymm hge hle]
  rw [tryMinVertM_def, show L.head? = some (sInf M.verts) from hhead, bind_some]
  exact ite_eq_left_iff.mpr fun hn ↦
    absurd (all_eq_true.mpr fun u hu ↦ decide_eq_true (hlt u (List.mem_range.mp hu))) hn
theorem tryFilterEdgesM_ready {s B : ℕ} (hcr : CodeReadyM c s B) {E : MultiFinset}
    (hE : ∀ e ∈ E, ∀ v ∈ e.1, v < B) : ∃ eL, tryFilterEdgesM (c, s) E = some eL := by
  rw [tryFilterEdgesM_def]; refine isSome_listFlatMapOpt fun e he ↦ ?_
  have h1 := mem_finsetToList.mp he; obtain ⟨m, hm⟩ := isSome_iff_exists.mp
    (hcr.2.2.2 _ (hE e h1 _ (sym2NatEquiv_mem e.1).1) _ (hE e h1 _ (sym2NatEquiv_mem e.1).2))
  exact ⟨if e.2 < m then [e] else [], by dsimp only; rw [tryMultM_def, hm]; rfl⟩
theorem tryIncMultsM_ready (hc : RealizesMultiCode c M) {s B v : ℕ} (hcr : CodeReadyM c s B)
    (hv : v < B) (hw : ∀ w, 0 < M.mult v w → w < B) : ∃ ps, tryIncMultsM (c, s) v = some ps := by
  obtain ⟨d, hd⟩ := isSome_iff_exists.mp (hcr.2.2.1 v hv)
  have hd_eq : d = M.toGraph.degree v := tryDegM_eq_some hc (by rw [tryDegM_def]; exact hd)
  let ps := (List.range s).filterMap fun w ↦
    (tryMultM (c, s) v w).bind fun m ↦ if m = 0 then none else some (w, m)
  obtain ⟨hnd, hmp⟩ := incMultsList_props hc s v
  have hmem_fst : ∀ w, w ∈ (ps.map Prod.fst).toFinset ↔ 0 < M.mult v w := fun w ↦ by
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨fun ⟨p, hp, hpe⟩ ↦ hpe ▸ (hmp p hp).2.1, fun hpos ↦ ?_⟩
    have hwB := hw w hpos; obtain ⟨m, hm⟩ := isSome_iff_exists.mp (hcr.2.2.2 v hv w hwB)
    have hm_eq := tryMultM_eq_some hc (by rw [tryMultM_def]; exact hm)
    refine ⟨(w, m), mem_filterMap.mpr ⟨w, List.mem_range.mpr (hwB.trans_le hcr.1), ?_⟩, rfl⟩
    rw [tryMultM_def, hm, bind_some]
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd (hm_eq ▸ h0) hpos.ne'
  have hsum : ps.foldl (fun a p ↦ a + (if p.1 = v then 2 else 1) * p.2) 0 = d := by
    rw [foldl_incMults_eq_sum (v := v) (f := M.mult v) ps 0 hnd fun p hp ↦ (hmp p hp).2.2,
      zero_add, hd_eq, M.degree_toGraph_eq_sum v fun w hge ↦ by_contra fun hne ↦
        absurd (hw w (Nat.pos_of_ne_zero hne)) (not_lt.mpr hge)]
    refine Finset.sum_subset (fun w hw' ↦ Finset.mem_range.mpr (hw w ((hmem_fst w).mp hw')))
      fun w _ hnin ↦ by simp [Nat.eq_zero_of_not_pos fun hpos ↦ hnin ((hmem_fst w).mpr hpos)]
  exact ⟨ps, by rw [tryIncMultsM_def, tryDegM_def, hd, bind_some]
                exact ite_eq_left_iff.mpr fun hn ↦ absurd hsum hn⟩
theorem tryBallStepM_ready {q : CSEM} {st : BallSt}
    (hinc : ∀ u ∈ st.1, ∃ ps, tryIncMultsM q.1 u = some ps) :
    ∃ st', tryBallStepM q st = some st' := by
  obtain ⟨_, hp⟩ := isSome_listFlatMapOpt (f := fun (q' : CSEM) (u : ℕ) ↦ (tryIncMultsM q'.1 u).map
    fun ps ↦ ps.flatMap fun p ↦ (List.range p.2).filterMap fun j ↦ let e := (s(u, p.1), j)
      if e ∈ q'.2 then none else some (p.1, e)) (a := q) (l := st.1) fun u hu ↦
        let ⟨_, hps⟩ := hinc u hu; ⟨_, by rw [hps]; rfl⟩
  exact ⟨_, by rw [tryBallStepM_def, hp]; rfl⟩
private theorem tryBallStepM_of_ball (hc : RealizesMultiCode c M) {s v k : ℕ} (hv : v ∈ M.verts)
    {eL : List MultiEdge} {F : Set MultiEdge} (hE : ∀ e, e ∈ eL ↔ e ∈ F) {st₀ : BallSt}
    (hst0 : tryBallM ((c, s), eL) v k = some st₀) (hinc : ∀ u : V(delM M F),
      (delM M F).toSimpleGraph.edist ⟨v, mem_delM_verts.mpr hv⟩ u ≤ k →
        ∃ ps, tryIncMultsM (c, s) u.1 = some ps) :
    ∃ st₁, tryBallStepM ((c, s), eL) st₀ = some st₁ :=
  tryBallStepM_ready fun u hu ↦ let ⟨huV, hdu⟩ := (tryBallM_eq_some hc hv hE hst0).2.2.1 u |>.mp hu
    hinc ⟨u, huV⟩ hdu
theorem tryBallM_ready (hc : RealizesMultiCode c M) {s v₀ k : ℕ} (hv₀ : v₀ ∈ M.verts)
    {eL : List MultiEdge} {F : Set MultiEdge} (hE : ∀ e, e ∈ eL ↔ e ∈ F)
    (hinc : ∀ u : V(delM M F), (delM M F).toSimpleGraph.edist ⟨v₀, mem_delM_verts.mpr hv₀⟩ u ≤ k →
      ∃ ps, tryIncMultsM (c, s) u.1 = some ps) : ∃ st, tryBallM ((c, s), eL) v₀ k = some st := by
  induction k with | zero => exact ⟨([v₀], []), tryBallM_zero _ _⟩ | succ k ih =>
    obtain ⟨st₀, hst0⟩ := ih fun u hu ↦ hinc u (hu.trans (by exact_mod_cast Nat.le_succ k))
    obtain ⟨st₁, hst1⟩ := tryBallStepM_of_ball hc hv₀ hE hst0 fun u hu ↦
      hinc u (hu.trans (by exact_mod_cast Nat.le_succ k))
    exact ⟨st₁, by rw [tryBallM_succ, hst0, bind_some, hst1]⟩
theorem tryInducedBallEdgesM_ready (hc : RealizesMultiCode c M) {s v₀ r : ℕ} (hv₀ : v₀ ∈ M.verts)
    (hinc : ∀ u : V(M.toGraph), M.toGraph.toSimpleGraph.edist ⟨v₀, M.vertexSet_toGraph ▸ hv₀⟩ u ≤
      r → ∃ ps, tryIncMultsM (c, s) u.1 = some ps) :
    ∃ bs, tryInducedBallEdgesM (c, s) v₀ r = some bs := by
  have hdel : delM M ∅ = M.toGraph := M.toGraph.deleteEdges_empty
  have hinc' : ∀ u : V(delM M ∅), (delM M ∅).toSimpleGraph.edist ⟨v₀, mem_delM_verts.mpr hv₀⟩ u ≤
      r → ∃ ps, tryIncMultsM (c, s) u.1 = some ps := fun u hu ↦
    hinc ⟨u.1, hdel ▸ u.2⟩ (by rw [← edist_congr_graph hdel _ _ _ _]; exact hu)
  obtain ⟨st₀, hst0⟩ := tryBallM_ready hc hv₀ (F := ∅) (eL := []) (by simp) hinc'
  obtain ⟨st₁, hst1⟩ := tryBallStepM_of_ball hc hv₀ (F := ∅) (by simp) hst0 hinc'
  exact ⟨_, by rw [tryInducedBallEdgesM_def, hst0, bind_some, hst1]; rfl⟩
theorem tryBallStableM_ready (hc : RealizesMultiCode c M) {s v n : ℕ} (hv : v ∈ M.verts)
    {eL : List MultiEdge} {F : Set MultiEdge} (hE : ∀ e, e ∈ eL ↔ e ∈ F)
    (hinc : ∀ u : V(delM M F),
      (delM M F).toSimpleGraph.edist ⟨v, mem_delM_verts.mpr hv⟩ u ≤ n + 1 →
        ∃ ps, tryIncMultsM (c, s) u.1 = some ps) :
    ∃ r, tryBallStableM (((c, s), eL), n) v = some r := by
  obtain ⟨s₀, hs0⟩ := tryBallM_ready hc hv hE fun u hu ↦
    hinc u (hu.trans (by exact_mod_cast Nat.le_succ n))
  obtain ⟨s₁, hs1⟩ := tryBallStepM_of_ball hc hv hE hs0 fun u hu ↦
    hinc u (hu.trans (by exact_mod_cast Nat.le_succ n))
  exact ⟨_, by rw [tryBallStableM_def, hs0, bind_some, hs1]; rfl⟩
theorem tryBallStableListM_ready (hc : RealizesMultiCode c M) {s n : ℕ} {eL : List MultiEdge}
    {F : Set MultiEdge} (hE : ∀ e, e ∈ eL ↔ e ∈ F) {vs : List ℕ}
    (hvs : ∀ v ∈ vs, ∃ hv : v ∈ M.verts, ∀ u : V(delM M F),
      (delM M F).toSimpleGraph.edist ⟨v, mem_delM_verts.mpr hv⟩ u ≤ n + 1 →
        ∃ ps, tryIncMultsM (c, s) u.1 = some ps) :
    ∃ all, tryBallStableListM (((c, s), eL), n) vs = some all := by
  rw [tryBallStableListM_def]; refine isSome_listFlatMapOpt fun v hv ↦ ?_
  obtain ⟨hvM, hinc⟩ := hvs v hv; obtain ⟨r, hr⟩ := tryBallStableM_ready hc hvM hE hinc
  exact ⟨[(v, r)], by rw [hr]; rfl⟩
theorem tryCompApproxListM_ready (hc : RealizesMultiCode c M) (hne : M.verts.Nonempty) {s B n : ℕ}
    (hcr : CodeReadyM c s B) {eL : List MultiEdge} {E : MultiFinset}
    (hE : ∀ e, e ∈ eL ↔ e ∈ (E : Set MultiEdge) ∩ E(M.toGraph)) (hinf : sInf M.verts < B)
    (hcov0 : ∀ u : V(delM M ∅), (delM M ∅).toSimpleGraph.edist ⟨sInf M.verts,
      mem_delM_verts.mpr (Nat.sInf_mem hne)⟩ u ≤ n + 1 → u.1 < B ∧ ∀ w, 0 < M.mult u.1 w → w < B)
    (hcovE : ∀ (v : ℕ) (hv : v ∈ multiIncidentVerts M E)
      (u : V(delM M ((E : Set MultiEdge) ∩ E(M.toGraph)))),
      (delM M ((E : Set MultiEdge) ∩ E(M.toGraph))).toSimpleGraph.edist
        ⟨v, mem_delM_verts.mpr (multiIncidentVerts_subset_verts M E hv)⟩ u ≤ n + 1 →
        u.1 < B ∧ ∀ w, 0 < M.mult u.1 w → w < B) :
    ∃ k, tryCompApproxListM (((c, s), eL), n) = some k := by
  rw [tryCompApproxListM_def, tryCompApproxWithAllM_def]; by_cases hemp : eL = []
  · obtain ⟨r, hr⟩ := tryBallStableM_ready hc (Nat.sInf_mem hne) (F := ∅) (eL := []) (by simp)
      fun u hu ↦ tryIncMultsM_ready hc hcr (hcov0 u hu).1 (hcov0 u hu).2
    exact ⟨if r.1 then 0 else 1, by
      simp only [hemp, ↓reduceIte, tryMinVertM_ready hc hcr hne hinf, bind_some, hr, map_some]⟩
  · obtain ⟨all, hall⟩ := tryBallStableListM_ready hc hE (vs := incidentVertsListM eL) fun v hv ↦
      let hvI := (incidentVertsListM_iff hE v).mp hv
      ⟨multiIncidentVerts_subset_verts M E hvI, fun u hu ↦
        tryIncMultsM_ready hc hcr (hcovE v hvI u hu).1 (hcovE v hvI u hu).2⟩
    exact ⟨countClasses pairEdgeOverlapM () (listDedup (all.filter (!·.2.1))), by
      simp only [hemp, ↓reduceIte, hall, map_some]⟩
theorem tryCompApproxM_exists (hc : RealizesMultiCode c M) (hne : M.verts.Nonempty)
    (E : MultiFinset) (n : ℕ) : ∃ s k, tryCompApproxM (c, E, n) s = some k := by
  have hloc := ((realizesMultiCode_def c M).mp hc).2.2.2
  let F := (E : Set MultiEdge) ∩ E(M.toGraph)
  let lf (F' : Set MultiEdge) : (delM M F').toSimpleGraph.LocallyFinite := fun u ↦
    (multi_toSimpleGraph_neighborSet_finite
      (fun v _ ↦ delM_incidenceSet_finite hloc F' v) u).fintype
  let _ := lf ∅; let _ := lf F
  let U : Set ℕ := (⋃ (hv : sInf M.verts ∈ V(delM M ∅)),
      Subtype.val '' (delM M ∅).toSimpleGraph.metricBall ⟨sInf M.verts, hv⟩ (n + 1)) ∪
    ⋃ v ∈ multiIncidentVerts M E, ⋃ (hv : v ∈ V(delM M F)),
      Subtype.val '' (delM M F).toSimpleGraph.metricBall ⟨v, hv⟩ (n + 1)
  have hU : U.Finite :=
    (Set.finite_iUnion fun _ ↦ ((delM M ∅).toSimpleGraph.finite_metricBall _ _).image _).union
      ((multiIncidentVerts M E).finite_toSet.biUnion fun _ _ ↦ Set.finite_iUnion fun hv ↦
        ((delM M F).toSimpleGraph.finite_metricBall ⟨_, hv⟩ _).image _)
  obtain ⟨B, s, hcr, hcov, hEB⟩ := exists_codeReadyM_covering hc U hU E
  obtain ⟨eL, heL⟩ := tryFilterEdgesM_ready hcr hEB
  obtain ⟨k, hk⟩ := tryCompApproxListM_ready hc hne hcr (tryFilterEdgesM_eq_some hc heL)
    (hcov _ (.inl (mem_iUnion.mpr ⟨mem_delM_verts.mpr (Nat.sInf_mem hne),
      ⟨_, (delM M ∅).toSimpleGraph.self_mem_metricBall _ _, rfl⟩⟩))).1
    (fun u hu ↦ hcov u.1 (.inl (mem_iUnion.mpr ⟨_, ⟨u, hu, rfl⟩⟩)))
    fun v hv u hu ↦ hcov u.1 (.inr (mem_biUnion hv (mem_iUnion.mpr ⟨_, ⟨u, hu, rfl⟩⟩)))
  exact ⟨s, k, by rw [tryCompApproxM_def, heL, bind_some, hk]⟩

/-- Uniform soundness of `compApproxMultiCode` on every non-empty realized `NatMultiGraph`. -/
theorem compApproxMultiCode_eq (hc : RealizesMultiCode c M) (hne : M.verts.Nonempty)
    (E : MultiFinset) (n : ℕ) :
    compApproxMultiCode (c, E, n) = Part.some (compApproxMulti M n E) :=
  compApproxMultiCode_def _ ▸ rfindOpt_eq_some_of (tryCompApproxM_exists hc hne E n)
    fun _ _ h ↦ tryCompApproxM_eq_some hc h
end EvalSoundnessM

/-! ### 3. Uniform Arithmetical Complexity Predicates for Multigraphs (Section 5) -/

section UniformMultiPreds
open Primrec (fst snd const pair option_getD option_map option_bind list_foldl nat_add nat_le
  succ unpair)
open TauCeti.ArithmeticalHierarchy (IsPi isPi_succ_iff isSigma_zero_iff isSigma_one_iff)

variable {c : NatMultiGraphCode} {M : NatMultiGraph}

private theorem isPi1_of_primrec {α : Type*} [Primcodable α] {b : α × ℕ → Bool} (hb : Primrec b) :
    IsPi ∅ 1 fun a ↦ ∀ s, b (a, s) = true := isPi_succ_iff.mpr
  ⟨_, isSigma_zero_iff.mpr ⟨b, hb.to_comp.computableIn, fun _ ↦ .rfl⟩, fun _ ↦ .rfl⟩
private theorem isPi2_multiFinset {P : NatMultiGraphCode → MultiFinset → Prop}
    {b : NatMultiGraphCode × MultiFinset × ℕ × ℕ → Bool} (hb : Primrec b)
    (hiff : ∀ c E, P c E ↔ ∃ n s, b (c, E, n, s) = true) :
    IsPi ∅ 2 fun c ↦ ∀ E : MultiFinset, P c E :=
  (isPi_succ_iff.mpr ⟨_, isSigma_one_iff.mpr ⟨_, (hb.comp ((fst.comp fst).pair
    (((Primrec.ofNat MultiFinset).comp (snd.comp fst)).pair ((fst.comp (unpair.comp snd)).pair
    (snd.comp (unpair.comp snd)))))).to_comp.computableIn, fun _ ↦ .rfl⟩, fun _ ↦ .rfl⟩).of_eq
    fun c ↦ ⟨fun h E ↦ (hiff c E).mpr (by
      obtain ⟨t, ht⟩ := h (@Encodable.encode MultiFinset Denumerable.toEncodable E)
      exact ⟨t.unpair.1, t.unpair.2,
        by dsimp only at ht; rwa [@Denumerable.ofNat_encode MultiFinset _ E] at ht⟩),
    fun h e ↦ let ⟨n, s, hns⟩ := (hiff c (Denumerable.ofNat MultiFinset e)).mp (h _)
      ⟨Nat.pair n s, by simpa only [Nat.unpair_pair] using hns⟩⟩
private def natIsEvenBool (d : ℕ) : Bool := d.rec true fun _ b ↦ !b
private theorem natIsEvenBool_eq_true : ∀ d, natIsEvenBool d = true ↔ Even d
  | 0 => by simp [natIsEvenBool]
  | d + 1 => by change !(natIsEvenBool d) = true ↔ _; simp [Nat.even_add_one, natIsEvenBool_eq_true]
private theorem primrec_natIsEvenBool : Primrec natIsEvenBool :=
  (Primrec.nat_rec' Primrec.id (const true) (Primrec.not.comp (snd.comp snd)).to₂).of_eq fun _ ↦ rfl
private def edgeListDegM (eL : List MultiEdge) (v : ℕ) : ℕ :=
  (listDedup eL).foldl (fun a e ↦ let p := sym2NatEquiv e.1
    a + (if v = p.1 then 1 else 0) + (if v = p.1 + p.2 then 1 else 0)) 0
private theorem primrec₂_edgeListDegM : Primrec₂ edgeListDegM :=
  (list_foldl (primrec_listDedup.comp fst) (const 0) (nat_add.comp (nat_add.comp (fst.comp snd)
    (Primrec.ite (Primrec.eq.comp (snd.comp fst) (primrec_e1.comp (snd.comp snd))) (const 1)
      (const 0))) (Primrec.ite (Primrec.eq.comp (snd.comp fst) (primrec_e2.comp (snd.comp snd)))
      (const 1) (const 0))).to₂).to₂.of_eq fun _ _ ↦ rfl
private theorem foldl_edgeListDeg_eq {v : ℕ} : ∀ (xs : List MultiEdge) (acc : ℕ), xs.Nodup →
    xs.foldl (fun a e ↦ let p := sym2NatEquiv e.1
      a + (if v = p.1 then 1 else 0) + (if v = p.1 + p.2 then 1 else 0)) acc =
      acc + (xs.toFinset.filter fun e ↦ v ∈ e.1).card +
        (xs.toFinset.filter fun e ↦ e.1 = s(v, v)).card
  | [], _, _ => by simp
  | e :: xs, acc, hnd => by
    obtain ⟨hn, hnd'⟩ := List.nodup_cons.mp hnd
    have hc : ∀ (P : MultiEdge → Prop) [DecidablePred P], (insert e xs.toFinset |>.filter P).card =
        (xs.toFinset.filter P).card + if P e then 1 else 0 := fun P _ ↦ by
      rw [Finset.filter_insert]; split_ifs <;> simp [Finset.card_insert_of_notMem, hn]
    have hm1 : v ∈ e.1 ↔ v = (sym2NatEquiv e.1).1 ∨
        v = (sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2 := by
      conv_lhs => rw [← sym2NatEquiv_eta e.1, Sym2.mem_iff]
    have hm2 : e.1 = s(v, v) ↔ v = (sym2NatEquiv e.1).1 ∧
        v = (sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2 := by
      conv_lhs => rw [← sym2NatEquiv_eta e.1, Sym2.eq_iff]
      grind
    rw [List.foldl_cons, foldl_edgeListDeg_eq xs _ hnd', List.toFinset_cons, hc, hc]
    simp only [hm1, hm2]; split_ifs <;> omega
private theorem edgeListDegM_eq_degree {F : Set MultiEdge} (hF : F ⊆ E(M.toGraph))
    {eL : List MultiEdge} (heL : ∀ e, e ∈ eL ↔ e ∈ F) (v : ℕ) :
    edgeListDegM eL v = (M.toGraph.edgeInduce F).degree v := by
  let xs := listDedup eL
  have hxs : ∀ e, e ∈ xs ↔ e ∈ F := fun e ↦ ((listDedup_props eL).2 e).trans (heL e)
  have _ : Finite E(M.toGraph.edgeInduce F) := (M.toGraph.finite_edgeSet_edgeInduce
    (xs.finite_toSet.subset fun e he ↦ (hxs e).mpr he)).to_subtype
  have hinc : (M.toGraph.edgeInduce F).incidenceSet v =
      ((xs.toFinset.filter fun e ↦ v ∈ e.1 : Finset MultiEdge) : Set MultiEdge) := by
    ext e; simp only [Graph.incidenceSet_edgeInduce_eq_inter, mem_inter_iff, Finset.mem_coe,
      Finset.mem_filter, List.mem_toFinset, hxs e]
    exact ⟨fun ⟨i, f⟩ ↦ ⟨f, (mem_edge_iff_inc (hF f)).mpr i⟩,
      fun ⟨f, h⟩ ↦ ⟨(mem_edge_iff_inc (hF f)).mp h, f⟩⟩
  have hloop : (M.toGraph.edgeInduce F).loopSet v =
      ((xs.toFinset.filter fun e ↦ e.1 = s(v, v) : Finset MultiEdge) : Set MultiEdge) := by
    ext e; simp only [Graph.loopSet_edgeInduce_eq_inter, mem_inter_iff, Finset.mem_coe,
      Finset.mem_filter, List.mem_toFinset, hxs e, Graph.mem_loopSet, ← Graph.isLink_self_iff]
    refine ⟨fun ⟨hl, f⟩ ↦ ⟨f, (M.toGraph_isLink.mp hl).1⟩, fun ⟨f, hvv⟩ ↦ ⟨?_, f⟩⟩
    obtain ⟨_, _, h⟩ := M.toGraph.exists_isLink_of_mem_edgeSet (hF f)
    rcases Sym2.eq_iff.mp ((M.toGraph_isLink.mp h).1.symm.trans hvv) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h
  rw [edgeListDegM, foldl_edgeListDeg_eq xs 0 (listDedup_props eL).1, zero_add,
    (M.toGraph.edgeInduce F).degree_eq_ncard_add_ncard_of_finite v, hinc, hloop,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
/-- Boolean check that every vertex incident to `eL` has even degree in `eL`. -/
def edgeListIsEvenBoolM (eL : List MultiEdge) : Bool :=
  (incidentVertsListM eL).all fun v ↦ natIsEvenBool (edgeListDegM eL v)
theorem primrec_edgeListIsEvenBoolM : Primrec edgeListIsEvenBoolM :=
  primrec_listAll_bool primrec_incidentVertsListM
    (primrec_natIsEvenBool.comp (primrec₂_edgeListDegM.comp fst snd)).to₂
theorem edgeListIsEvenBoolM_eq_true {F : Set MultiEdge} (hF : F ⊆ E(M.toGraph))
    {eL : List MultiEdge} (heL : ∀ e, e ∈ eL ↔ e ∈ F) :
    edgeListIsEvenBoolM eL = true ↔ (M.toGraph.edgeInduce F).IsEven := by
  have _ : Finite E(M.toGraph.edgeInduce F) := (M.toGraph.finite_edgeSet_edgeInduce
    (eL.finite_toSet.subset fun e he ↦ (heL e).mpr he)).to_subtype
  rw [Graph.isEven_iff_forall_even_degree, edgeListIsEvenBoolM, List.all_eq_true]
  have hV : ∀ v, v ∈ incidentVertsListM eL ↔ v ∈ V(M.toGraph.edgeInduce F) := fun v ↦ by
    rw [mem_incidentVertsListM, Graph.mem_vertexSet_edgeInduce_iff]
    exact ⟨fun ⟨e, he, hv⟩ ↦ ⟨e, (heL e).mp he, (mem_edge_iff_inc (hF ((heL e).mp he))).mp hv⟩,
      fun ⟨e, hf, hi⟩ ↦ ⟨e, (heL e).mpr hf, (mem_edge_iff_inc (hF hf)).mpr hi⟩⟩
  exact ⟨fun h v hv ↦ (edgeListDegM_eq_degree hF heL v) ▸
      (natIsEvenBool_eq_true _).mp (h v ((hV v).mpr hv)),
    fun h v hv ↦ (natIsEvenBool_eq_true _).mpr
      ((edgeListDegM_eq_degree hF heL v) ▸ h v ((hV v).mp hv))⟩
private def trySubsetEdgesBoolM (cs : CSM) (E : MultiFinset) : Bool :=
  (finsetToList E).all fun e ↦ let p := sym2NatEquiv e.1
    ((tryMultM cs p.1 (p.1 + p.2)).map fun m ↦ decide (e.2 < m)).getD true
private theorem primrec₂_trySubsetEdgesBoolM : Primrec₂ trySubsetEdgesBoolM :=
  (primrec_listAll_bool (primrec_finsetToList.comp snd) (option_getD.comp (option_map
    (primrec_tryMultM.comp ((fst.comp fst).pair ((primrec_e1.comp snd).pair (primrec_e2.comp snd))))
    (nat_le.comp (succ.comp (snd.comp (snd.comp fst))) snd).decide.to₂) (const true)).to₂).to₂.of_eq
    fun _ _ ↦ rfl
/-- Uniform `Π₁⁰` predicate deciding `(E : Set (Sym2 ℕ × ℕ)) ∈ M.sep` from `(c, E)`. -/
def sepMultiUniformPred (p : NatMultiGraphCode × MultiFinset) : Prop :=
  (∀ s : ℕ, ∀ e ∈ p.2, ∀ m : ℕ, tryMultM (p.1, s) (sym2NatEquiv e.1).1
    ((sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2) = some m → e.2 < m) ∧
  (∀ n s k : ℕ, tryCompApproxM (p.1, p.2, n) s = some k → 2 ≤ k)
theorem sepMultiUniformPred_def (p : NatMultiGraphCode × MultiFinset) :
    sepMultiUniformPred p ↔ (∀ s : ℕ, ∀ e ∈ p.2, ∀ m : ℕ, tryMultM (p.1, s) (sym2NatEquiv e.1).1
      ((sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2) = some m → e.2 < m) ∧
      (∀ n s k : ℕ, tryCompApproxM (p.1, p.2, n) s = some k → 2 ≤ k) := Iff.rfl
/-- `sepMultiUniformPred` lies in `Π₁⁰` (`IsPi ∅ 1`). -/
theorem isPi_empty_one_sepMultiUniform : IsPi ∅ 1 sepMultiUniformPred := by
  refine ((isPi1_of_primrec (primrec₂_trySubsetEdgesBoolM.comp ((fst.comp fst).pair snd)
    (snd.comp fst))).and (isPi1_of_primrec (option_getD.comp (option_map
      (primrec₂_tryCompApproxM.comp ((fst.comp (fst.comp fst)).pair
        ((snd.comp (fst.comp fst)).pair (snd.comp fst))) snd)
      (nat_le.comp (const 2) snd).decide.to₂) (const true))).forall_nat).of_eq fun p ↦ ?_
  rw [sepMultiUniformPred_def]; refine and_congr (forall_congr' fun s ↦ ?_)
    (forall_congr' fun n ↦ forall_congr' fun s ↦ ?_)
  · simp only [trySubsetEdgesBoolM, List.all_eq_true, mem_finsetToList]
    exact forall₂_congr fun e _ ↦ by cases tryMultM (p.1, s) _ _ <;> simp
  · cases tryCompApproxM (p.1, p.2, n) s <;> simp
/-- Soundness of `sepMultiUniformPred` on connected realized multigraphs. -/
theorem sepMultiUniformPred_iff_mem_sep (hc : RealizesMultiCode c M) (hconn : M.toGraph.Connected)
    (E : MultiFinset) : sepMultiUniformPred (c, E) ↔ (E : Set MultiEdge) ∈ M.sep := by
  have hne : M.verts.Nonempty := M.vertexSet_toGraph ▸ hconn.nonempty
  have hloc := ((realizesMultiCode_def c M).mp hc).2.2.2
  have hcast := hconn.cast_compCountNat_eq E.finite_toSet
  rw [sepMultiUniformPred_def, NatMultiGraph.sep_def, Graph.mem_sepSet_iff]; dsimp only
  have hsub : (∀ s, ∀ e ∈ E, ∀ m, tryMultM (c, s) (sym2NatEquiv e.1).1
      ((sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2) = some m → e.2 < m) ↔
      (E : Set MultiEdge) ⊆ E(M.toGraph) := ⟨fun h e he ↦ by
    obtain ⟨s, hs⟩ := evaln_complete.mp (((realizesMultiCode_def c M).mp hc).2.1
      (sym2NatEquiv e.1).1 ((sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2))
    let m₀ := M.mult (sym2NatEquiv e.1).1 ((sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2)
    have hm : tryMultM (c, s) (sym2NatEquiv e.1).1
        ((sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2) = some m₀ := by rw [tryMultM_def, hs]
    have hlt := h s e he m₀ hm; rw [tryMultM_eq_some hc hm] at hlt
    rwa [← Prod.eta e, ← sym2NatEquiv_eta e.1, M.mem_edgeSet_toGraph], fun hsub s e he m hm ↦ by
    have heM := hsub he; rw [← Prod.eta e, ← sym2NatEquiv_eta e.1, M.mem_edgeSet_toGraph] at heM
    rwa [tryMultM_eq_some hc hm]⟩
  have hcomp : (∀ n s k, tryCompApproxM (c, E, n) s = some k → 2 ≤ k) ↔ 2 ≤ M.comp E :=
    ⟨fun h ↦ by
      obtain ⟨N, hN⟩ := exists_compApproxMulti_eq_comp hconn hloc E
      obtain ⟨s, k, hsk⟩ := tryCompApproxM_exists hc hne E N
      rw [← hN N le_rfl, ← tryCompApproxM_eq_some hc hsk]; exact h N s k hsk,
      fun h2 n s k hsk ↦ (tryCompApproxM_eq_some hc hsk).symm ▸
        h2.trans (comp_le_compApproxMulti hconn hloc n E)⟩
  rw [NatMultiGraph.comp_def] at hcomp; rw [hsub, hcomp]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, E.finite_toSet, hcast ▸ by exact_mod_cast h2⟩,
    fun ⟨h1, _, h2⟩ ↦ ⟨h1, by rw [← hcast] at h2; exact_mod_cast h2⟩⟩
/-- Uniform `Π₂⁰` predicate deciding `M.ends ≤ k` from a `NatMultiGraphCode`. -/
def endsAtMostMultiUniformPred (k : ℕ) (c : NatMultiGraphCode) : Prop :=
  ∀ E : MultiFinset, ∃ n s m : ℕ, tryCompApproxM (c, E, n) s = some m ∧ m ≤ k
theorem endsAtMostMultiUniformPred_def (k : ℕ) (c : NatMultiGraphCode) :
    endsAtMostMultiUniformPred k c ↔
      ∀ E : MultiFinset, ∃ n s m : ℕ, tryCompApproxM (c, E, n) s = some m ∧ m ≤ k := Iff.rfl
/-- `endsAtMostMultiUniformPred k` lies in `Π₂⁰` (`IsPi ∅ 2`). -/
theorem isPi_empty_two_endsAtMostMultiUniform (k : ℕ) :
    IsPi ∅ 2 (endsAtMostMultiUniformPred k) :=
  (isPi2_multiFinset (option_getD.comp (option_map (primrec₂_tryCompApproxM.comp
    (fst.pair ((fst.comp snd).pair (fst.comp (snd.comp snd)))) (snd.comp (snd.comp snd)))
    (nat_le.comp snd (const k)).decide.to₂) (const false)) fun c E ↦
    ⟨fun ⟨n, s, m, hm, hmk⟩ ↦ ⟨n, s, by simp [hm, hmk]⟩, fun ⟨n, s, ht⟩ ↦ by
      cases hc : tryCompApproxM (c, E, n) s with
      | none => simp [hc] at ht | some m => exact ⟨n, s, m, hc, by simpa [hc] using ht⟩⟩).of_eq
    fun _ ↦ (endsAtMostMultiUniformPred_def _ _).symm
/-- Soundness of `endsAtMostMultiUniformPred k` on connected realized multigraphs. -/
theorem endsAtMostMultiUniformPred_iff (hc : RealizesMultiCode c M) (hconn : M.toGraph.Connected)
    (k : ℕ) : endsAtMostMultiUniformPred k c ↔ M.ends ≤ k := by
  have hne : M.verts.Nonempty := M.vertexSet_toGraph ▸ hconn.nonempty
  have hloc := ((realizesMultiCode_def c M).mp hc).2.2.2
  rw [endsAtMostMultiUniformPred_def, NatMultiGraph.ends_def, Graph.edgeEndCount_le_iff]
  refine ⟨fun h F _ hF ↦ ?_, fun h E ↦ ?_⟩
  · obtain ⟨n, s, m, hsm, hmk⟩ := h hF.toFinset
    have hc' := (comp_le_compApproxMulti hconn hloc n hF.toFinset).trans
      ((tryCompApproxM_eq_some hc hsm).symm.trans_le hmk)
    rw [NatMultiGraph.comp_def, Set.Finite.coe_toFinset] at hc'
    rw [← hconn.cast_compCountNat_eq hF]; exact_mod_cast hc'
  · have hF := h inter_subset_right (E.finite_toSet.subset inter_subset_left)
    rw [Graph.infCompCount_inter_edgeSet, ← hconn.cast_compCountNat_eq E.finite_toSet,
      Nat.cast_le, ← NatMultiGraph.comp_def] at hF
    obtain ⟨N, hN⟩ := exists_compApproxMulti_eq_comp hconn hloc E
    obtain ⟨s, m, hsm⟩ := tryCompApproxM_exists hc hne E N
    exact ⟨N, s, m, hsm, by rwa [tryCompApproxM_eq_some hc hsm, hN N le_rfl]⟩
/-- Uniform `Π₁⁰` predicate deciding `M.toGraph.IsEven` from a `NatMultiGraphCode`. -/
def evenDegreeMultiUniformPred (c : NatMultiGraphCode) : Prop :=
  ∀ v s : ℕ, tryVertM (c, s) v = some true → ∀ d : ℕ, tryDegM (c, s) v = some d → Even d
theorem evenDegreeMultiUniformPred_def (c : NatMultiGraphCode) : evenDegreeMultiUniformPred c ↔
    ∀ v s : ℕ, tryVertM (c, s) v = some true → ∀ d : ℕ, tryDegM (c, s) v = some d → Even d :=
  Iff.rfl
/-- `evenDegreeMultiUniformPred` lies in `Π₁⁰` (`IsPi ∅ 1`). -/
theorem isPi_empty_one_evenDegreeMultiUniform : IsPi ∅ 1 evenDegreeMultiUniformPred := by
  refine (isPi1_of_primrec (Primrec.or.comp (Primrec.not.comp (Primrec.eq.comp
    (primrec₂_tryVertM.comp ((fst.comp fst).pair snd) (snd.comp fst)) (const (some true))).decide)
    (option_getD.comp (option_map (primrec₂_tryDegM.comp ((fst.comp fst).pair snd) (snd.comp fst))
      (primrec_natIsEvenBool.comp snd).to₂) (const true)))).forall_nat.of_eq fun c ↦ ?_
  rw [evenDegreeMultiUniformPred_def]; refine forall_congr' fun v ↦ forall_congr' fun s ↦ ?_
  cases tryVertM (c, s) v with | none => simp | some b₀ =>
    cases b₀ <;> cases tryDegM (c, s) v <;> simp [natIsEvenBool_eq_true]
/-- Soundness of `evenDegreeMultiUniformPred` on realized multigraphs. -/
theorem evenDegreeMultiUniformPred_iff (hc : RealizesMultiCode c M) :
    evenDegreeMultiUniformPred c ↔ M.toGraph.IsEven := by
  obtain ⟨hvM, _, hdegM, hloc⟩ := (realizesMultiCode_def c M).mp hc
  rw [evenDegreeMultiUniformPred_def, Graph.isEven_def]; refine ⟨fun h v hv ↦ ⟨hloc v hv, ?_⟩,
    fun h v s htv d htd ↦ (tryDegM_eq_some hc htd).symm ▸
      (h v (M.vertexSet_toGraph ▸ (tryVertM_eq_some hc htv).mp rfl)).2⟩
  obtain ⟨_, hy, hy1⟩ := hvM v
  obtain ⟨s₁, hs1⟩ := evaln_complete.mp hy; obtain ⟨s₂, hs2⟩ := evaln_complete.mp (hdegM v)
  exact h v (max s₁ s₂) (by rw [tryVertM_def, evaln_mono (le_max_left _ _) hs1,
    hy1.mpr (M.vertexSet_toGraph ▸ hv)]; rfl) _
    (by rw [tryDegM_def, evaln_mono (le_max_right _ _) hs2])
/-- Uniform `Π₂⁰` predicate deciding that every finite even edge-induced subgraph of `M.toGraph`
leaves at most one infinite component in `M`. -/
def evenSubgraphCompOneMultiUniformPred (c : NatMultiGraphCode) : Prop :=
  ∀ E : MultiFinset, ∃ n s : ℕ, ∃ eL k, tryFilterEdgesM (c, s) E = some eL ∧
    tryCompApproxListM (((c, s), eL), n) = some k ∧ (edgeListIsEvenBoolM eL = false ∨ k ≤ 1)
theorem evenSubgraphCompOneMultiUniformPred_def (c : NatMultiGraphCode) :
    evenSubgraphCompOneMultiUniformPred c ↔ ∀ E : MultiFinset, ∃ n s : ℕ, ∃ eL k,
      tryFilterEdgesM (c, s) E = some eL ∧ tryCompApproxListM (((c, s), eL), n) = some k ∧
      (edgeListIsEvenBoolM eL = false ∨ k ≤ 1) := Iff.rfl
/-- `evenSubgraphCompOneMultiUniformPred` lies in `Π₂⁰` (`IsPi ∅ 2`). -/
theorem isPi_empty_two_evenSubgraphCompOneMultiUniform :
    IsPi ∅ 2 evenSubgraphCompOneMultiUniformPred := by
  have hb : Primrec fun q : NatMultiGraphCode × MultiFinset × ℕ × ℕ ↦
      ((tryFilterEdgesM (q.1, q.2.2.2) q.2.1).bind fun eL ↦
        (tryCompApproxListM (((q.1, q.2.2.2), eL), q.2.2.1)).map fun k ↦
          !edgeListIsEvenBoolM eL || decide (k ≤ 1)).getD false :=
    option_getD.comp (option_bind (primrec₂_tryFilterEdgesM.comp
      (fst.pair (snd.comp (snd.comp snd))) (fst.comp snd))
      (option_map (primrec_tryCompApproxListM.comp
        ((((fst.comp fst).pair (snd.comp (snd.comp (snd.comp fst)))).pair snd).pair
          (fst.comp (snd.comp (snd.comp fst)))))
        (Primrec.or.comp (Primrec.not.comp (primrec_edgeListIsEvenBoolM.comp (snd.comp fst)))
          (nat_le.comp snd (const 1)).decide).to₂).to₂) (const false)
  refine (isPi2_multiFinset hb fun c E ↦
    ⟨fun ⟨n, s, eL, k, hf, hc, hcond⟩ ↦ ⟨n, s, by simp [hf, hc, hcond]⟩, fun ⟨n, s, ht⟩ ↦ by
      rcases hf : tryFilterEdgesM (c, s) E with _ | eL; · simp [hf] at ht
      rcases hc : tryCompApproxListM (((c, s), eL), n) with _ | k; · simp [hf, hc] at ht
      exact ⟨n, s, eL, k, hf, hc, by simpa [hf, hc] using ht⟩⟩).of_eq
    fun _ ↦ (evenSubgraphCompOneMultiUniformPred_def _).symm
/-- Soundness of `evenSubgraphCompOneMultiUniformPred` on connected realized multigraphs. -/
theorem evenSubgraphCompOneMultiUniformPred_iff (hc : RealizesMultiCode c M)
    (hconn : M.toGraph.Connected) : evenSubgraphCompOneMultiUniformPred c ↔ ∀ F : Set MultiEdge,
      F ⊆ E(M.toGraph) → F.Finite → (M.toGraph.edgeInduce F).IsEven → M.comp F ≤ 1 := by
  have hne : M.verts.Nonempty := M.vertexSet_toGraph ▸ hconn.nonempty
  have hloc := ((realizesMultiCode_def c M).mp hc).2.2.2
  rw [evenSubgraphCompOneMultiUniformPred_def]; constructor
  · intro h F hFsub hFfin hFeven; obtain ⟨n, s, eL, k, hf, hca, hcond⟩ := h hFfin.toFinset
    have heL := tryFilterEdgesM_eq_some hc hf
    simp only [Set.Finite.coe_toFinset, inter_eq_self_of_subset_left hFsub] at heL
    rcases hcond with hfalse | hk1
    · exact absurd (((edgeListIsEvenBoolM_eq_true hFsub heL).mpr hFeven).symm.trans hfalse)
        (by decide)
    · have hk := tryCompApproxListM_eq_some hc (E := hFfin.toFinset)
        (fun e ↦ (heL e).trans (by simp [hFsub])) hca
      have hle := comp_le_compApproxMulti hconn hloc n hFfin.toFinset
      rw [Set.Finite.coe_toFinset] at hle; exact hle.trans (hk ▸ hk1)
  · intro h E; let F := (E : Set MultiEdge) ∩ E(M.toGraph)
    have hex (n : ℕ) : ∃ s eL k, tryFilterEdgesM (c, s) E = some eL ∧
        tryCompApproxListM (((c, s), eL), n) = some k := by
      obtain ⟨s, k, hsk⟩ := tryCompApproxM_exists hc hne E n
      rw [tryCompApproxM_def] at hsk
      obtain ⟨eL, hf, hca⟩ := Option.bind_eq_some_iff.mp hsk
      exact ⟨s, eL, k, hf, hca⟩
    by_cases hFeven : (M.toGraph.edgeInduce F).IsEven
    · have hF1 := h F inter_subset_right (E.finite_toSet.subset inter_subset_left) hFeven
      rw [NatMultiGraph.comp_def, Graph.compCountNat_def, Graph.infCompCount_inter_edgeSet,
        ← Graph.compCountNat_def, ← NatMultiGraph.comp_def] at hF1
      obtain ⟨N, hN⟩ := exists_compApproxMulti_eq_comp hconn hloc E
      obtain ⟨s, eL, k, hf, hca⟩ := hex N
      exact ⟨N, s, eL, k, hf, hca, .inr ((tryCompApproxListM_eq_some hc
        (tryFilterEdgesM_eq_some hc hf) hca) ▸ (hN N le_rfl).symm ▸ hF1)⟩
    · obtain ⟨s, eL, k, hf, hca⟩ := hex 0
      exact ⟨0, s, eL, k, hf, hca, .inl (Bool.eq_false_iff.mpr
        ((edgeListIsEvenBoolM_eq_true inter_subset_right
          (tryFilterEdgesM_eq_some hc hf)).not.mpr hFeven))⟩
end UniformMultiPreds

end Papers.arxiv_2409_03113
