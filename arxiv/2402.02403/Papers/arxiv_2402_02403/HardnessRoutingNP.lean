module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_2402_02403.Routing

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Routing Decision Problem: Definitions and NP Membership

This module defines the encoded routing decision problems used in Appendix A (Lemma 10,
`lem:routing_npc`, and Theorem 11, `thm:depthoverhead_npc`) of arXiv:2402.02403 and proves
their membership in `Cslib.Complexity.NP`:

* `RoutingInstance`, `encRoutingInstance`, `RoutingDecision`: deciding `rt(G, π) ≤ k` for a
  given connected graph `G`, vertex permutation `π`, and integer `k ≥ 3`.
* `RoutingFixedInstance`, `encRoutingFixedInstance`, `RoutingDecisionFixed`: the fixed-`k`
  routing decision problem `rt(G, π) ≤ k`.
* `isConnectedBool`, `computableInPolyTime_isConnectedBool`: polynomial-time connectivity test.
* `routingDecision_mem_NP`, `routingDecisionFixed_mem_NP`: membership in `NP` via explicit
  polynomial-length matching-sequence witnesses.
-/

public section

namespace Papers.arxiv_2402_02403

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SimpleGraph

/-! ### Instances, Encodings, and Permutation Semantics -/

/-- An instance of the routing decision problem `(G, π, k)` (Lemma 10, `lem:routing_npc`). -/
@[ext]
structure RoutingInstance where
  /-- The connectivity graph `G`. -/
  graph : Cslib.Complexity.Graph
  /-- Target images of `graph.distinctVertices` describing a vertex permutation `π`. -/
  perm : List ℕ
  /-- Round budget `k`. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `RoutingInstance` as `(G, (perm, k))`. -/
@[expose] def encRoutingInstance : RoutingInstance ↪ List Bool where
  toFun x := encPair encGraph (encPair (encList encNat) encNat) (x.graph, x.perm, x.k)
  inj' x y h := by
    have h' := (encPair encGraph (encPair (encList encNat) encNat)).injective h
    exact RoutingInstance.ext (congrArg Prod.fst h')
      (congrArg (fun p ↦ p.2.1) h') (congrArg (fun p ↦ p.2.2) h')

/-- Projecting a `RoutingInstance` to its encoded tuple is polynomial-time. -/
private theorem computableInPolyTime_routingInstance_tuple :
    ComputableInPolyTime (fun x : RoutingInstance ↦ (x.graph, x.perm, x.k))
      encRoutingInstance (encPair encGraph (encPair (encList encNat) encNat)) :=
  ComputableInPolyTime.of_eq (f := fun x : RoutingInstance ↦ (x.graph, x.perm, x.k))
    (encIn := encRoutingInstance)
    (encOut := encPair encGraph (encPair (encList encNat) encNat)) fun _ ↦ rfl

/-- Projecting the graph of a `RoutingInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_routingInstance_graph :
    ComputableInPolyTime RoutingInstance.graph encRoutingInstance encGraph :=
  (fst encGraph (encPair (encList encNat) encNat)).comp computableInPolyTime_routingInstance_tuple

/-- Projecting the permutation list of a `RoutingInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_routingInstance_perm :
    ComputableInPolyTime RoutingInstance.perm encRoutingInstance (encList encNat) :=
  ((fst (encList encNat) encNat).comp
    (snd encGraph (encPair (encList encNat) encNat))).comp
      computableInPolyTime_routingInstance_tuple

/-- Projecting the round budget `k` of a `RoutingInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_routingInstance_k :
    ComputableInPolyTime RoutingInstance.k encRoutingInstance encNat :=
  ((snd (encList encNat) encNat).comp
    (snd encGraph (encPair (encList encNat) encNat))).comp
      computableInPolyTime_routingInstance_tuple

/-- Constructing a `RoutingInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_routingInstance_mk {α : Type} {enc : α ↪ List Bool}
    {g : α → Cslib.Complexity.Graph} {p : α → List ℕ} {k : α → ℕ}
    (hg : ComputableInPolyTime g enc encGraph)
    (hp : ComputableInPolyTime p enc (encList encNat))
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun a ↦ RoutingInstance.mk (g a) (p a) (k a)) enc encRoutingInstance :=
  (hg.prod (hp.prod hk)).of_enc_eq (fun _ ↦ rfl)

/-- An instance of the fixed-round routing decision problem `(G, π)` for a fixed `k ≥ 3`. -/
@[ext]
structure RoutingFixedInstance where
  /-- The connectivity graph `G`. -/
  graph : Cslib.Complexity.Graph
  /-- Target images of `graph.distinctVertices` describing a vertex permutation `π`. -/
  perm : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `RoutingFixedInstance` as `(G, perm)`. -/
@[expose] def encRoutingFixedInstance : RoutingFixedInstance ↪ List Bool where
  toFun x := encPair encGraph (encList encNat) (x.graph, x.perm)
  inj' x y h := by
    have h' := (encPair encGraph (encList encNat)).injective h
    exact RoutingFixedInstance.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

private theorem computableInPolyTime_routingFixedInstance_tuple :
    ComputableInPolyTime (fun x : RoutingFixedInstance ↦ (x.graph, x.perm))
      encRoutingFixedInstance (encPair encGraph (encList encNat)) :=
  ComputableInPolyTime.of_eq (f := fun x : RoutingFixedInstance ↦ (x.graph, x.perm))
    (encIn := encRoutingFixedInstance)
    (encOut := encPair encGraph (encList encNat)) fun _ ↦ rfl

/-- Projecting the graph of a `RoutingFixedInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_routingFixedInstance_graph :
    ComputableInPolyTime RoutingFixedInstance.graph encRoutingFixedInstance encGraph :=
  (fst encGraph (encList encNat)).comp computableInPolyTime_routingFixedInstance_tuple

/-- Projecting the permutation list of a `RoutingFixedInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_routingFixedInstance_perm :
    ComputableInPolyTime RoutingFixedInstance.perm encRoutingFixedInstance (encList encNat) :=
  (snd encGraph (encList encNat)).comp computableInPolyTime_routingFixedInstance_tuple

/-- Constructing a `RoutingFixedInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_routingFixedInstance_mk {α : Type} {enc : α ↪ List Bool}
    {g : α → Cslib.Complexity.Graph} {p : α → List ℕ}
    (hg : ComputableInPolyTime g enc encGraph)
    (hp : ComputableInPolyTime p enc (encList encNat)) :
    ComputableInPolyTime (fun a ↦ RoutingFixedInstance.mk (g a) (p a))
      enc encRoutingFixedInstance :=
  (hg.prod hp).of_enc_eq (fun _ ↦ rfl)

/-- `perm` validly encodes a permutation of the declared vertices of `G` when it lists every
declared vertex of `G` without duplicates. -/
def IsPermOf (G : Cslib.Complexity.Graph) (perm : List ℕ) : Prop :=
  perm.Nodup ∧ ∀ v, v ∈ perm ↔ v ∈ G.vertices

/-- Characterization of `IsPermOf`. -/
theorem isPermOf_iff {G : Cslib.Complexity.Graph} {perm : List ℕ} :
    IsPermOf G perm ↔ perm.Nodup ∧ ∀ v, v ∈ perm ↔ v ∈ G.vertices := Iff.rfl

/-- Executable test for `IsPermOf G perm`. -/
def isPermOfBool (G : Cslib.Complexity.Graph) (perm : List ℕ) : Bool :=
  Cslib.Complexity.Graph.enumeratesBool G.distinctVertices perm

/-- `isPermOfBool G perm = true` iff `IsPermOf G perm`. -/
theorem isPermOfBool_eq_true_iff (G : Cslib.Complexity.Graph) (perm : List ℕ) :
    isPermOfBool G perm = true ↔ IsPermOf G perm := by
  rw [isPermOfBool, Cslib.Complexity.Graph.enumeratesBool_eq_true_iff, IsPermOf]
  exact and_congr_right fun _ ↦
    forall_congr' fun v ↦ Iff.trans Iff.rfl (by rw [Cslib.Complexity.Graph.mem_distinctVertices])

/-- `isPermOfBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isPermOfBool :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ ↦ isPermOfBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isPermOfBool
  fun_prop

/-- If `IsPermOf G perm`, then `perm.length = G.distinctVertices.length`. -/
theorem IsPermOf.length_eq {G : Cslib.Complexity.Graph} {perm : List ℕ}
    (hperm : IsPermOf G perm) : perm.length = G.distinctVertices.length :=
  ((List.perm_ext_iff_of_nodup hperm.1 G.nodup_distinctVertices).2 fun v ↦
    (hperm.2 v).trans Cslib.Complexity.Graph.mem_distinctVertices.symm).length_eq

/-- Convert a valid permutation list `perm` on `G` into an `Equiv.Perm {v // v ∈ G.vertices}`,
mapping the `i`-th distinct vertex `G.distinctVertices[i]` to `perm[i]`. -/
def permToEquiv (G : Cslib.Complexity.Graph) (perm : List ℕ) (hperm : IsPermOf G perm) :
    Equiv.Perm {v // v ∈ G.vertices} :=
  G.vertexEquiv.symm.trans <|
    (Fin.castOrderIso hperm.length_eq.symm).toEquiv.trans <|
      (hperm.1.getEquiv perm).trans (Equiv.subtypeEquivRight hperm.2)

/-- Value of `permToEquiv G perm hperm` on the `i`-th distinct vertex. -/
theorem permToEquiv_vertexEquiv {G : Cslib.Complexity.Graph} {perm : List ℕ}
    (hperm : IsPermOf G perm) (i : Fin G.distinctVertices.length) :
    (permToEquiv G perm hperm (G.vertexEquiv i) : ℕ) = perm.getD i.1 0 := by
  have hi : i.1 < perm.length := by rw [hperm.length_eq]; exact i.2
  simp [permToEquiv, List.Nodup.getEquiv, List.getD_eq_getElem?_getD, hi]

/-- The routing decision problem (Lemma 10, `lem:routing_npc`): connected graph `G`, valid vertex
permutation `π`, integer `k ≥ 3`, and `rt(G, π) ≤ k`. -/
def RoutingDecision : Set RoutingInstance :=
  {x | x.graph.induced.Connected ∧ ∃ hperm : IsPermOf x.graph x.perm,
    3 ≤ x.k ∧ routingDist x.graph.induced (permToEquiv x.graph x.perm hperm) ≤ x.k}

/-- Membership characterization for `RoutingDecision`. -/
theorem mem_routingDecision_iff {x : RoutingInstance} :
    x ∈ RoutingDecision ↔
      x.graph.induced.Connected ∧ ∃ hperm : IsPermOf x.graph x.perm,
        3 ≤ x.k ∧ routingDist x.graph.induced (permToEquiv x.graph x.perm hperm) ≤ x.k :=
  Iff.rfl

/-- The fixed-round routing decision problem for a fixed integer `k`: connected graph `G`, valid
vertex permutation `π`, and `rt(G, π) ≤ k`. -/
def RoutingDecisionFixed (k : ℕ) : Set RoutingFixedInstance :=
  {x | x.graph.induced.Connected ∧ ∃ hperm : IsPermOf x.graph x.perm,
    routingDist x.graph.induced (permToEquiv x.graph x.perm hperm) ≤ k}

/-- Membership characterization for `RoutingDecisionFixed k`. -/
theorem mem_routingDecisionFixed_iff {k : ℕ} {x : RoutingFixedInstance} :
    x ∈ RoutingDecisionFixed k ↔
      x.graph.induced.Connected ∧ ∃ hperm : IsPermOf x.graph x.perm,
        routingDist x.graph.induced (permToEquiv x.graph x.perm hperm) ≤ k :=
  Iff.rfl

/-! ### Polynomial-Time Graph Connectivity Test -/

/-- Initial reachability bit-mask marking only vertex index `0`. -/
private def initReachMask (G : Cslib.Complexity.Graph) : List Bool :=
  (List.range G.distinctVertices.length).map fun i ↦ decide (i = 0)

/-- One BFS relaxation step expanding the reachability bit-mask along edges of `G`. -/
private def stepReachMask (G : Cslib.Complexity.Graph) (mask : List Bool) : List Bool :=
  let vs := G.distinctVertices
  (List.range vs.length).map fun i ↦
    mask.getD i false ||
      (List.range vs.length).any fun j ↦
        mask.getD j false && G.adjBool (vs.getD j 0) (vs.getD i 0)

/-- Executable polynomial-time connectivity test for `G.induced`. -/
def isConnectedBool (G : Cslib.Complexity.Graph) : Bool :=
  !G.distinctVertices.isEmpty &&
    ((stepReachMask G)^[G.distinctVertices.length] (initReachMask G)).all id

private theorem length_initReachMask (G : Cslib.Complexity.Graph) :
    (initReachMask G).length = G.distinctVertices.length := by
  simp [initReachMask]

private theorem length_stepReachMask (G : Cslib.Complexity.Graph) (mask : List Bool) :
    (stepReachMask G mask).length = G.distinctVertices.length := by
  simp [stepReachMask]

private theorem length_iter_stepReachMask (G : Cslib.Complexity.Graph) (t : ℕ) :
    ((stepReachMask G)^[t] (initReachMask G)).length = G.distinctVertices.length := by
  induction t with
  | zero => exact length_initReachMask G
  | succ t _ => rw [Function.iterate_succ_apply']; exact length_stepReachMask G _

private theorem getD_iter_stepReachMask_eq_true_iff (G : Cslib.Complexity.Graph)
    (hpos : 0 < G.distinctVertices.length) (t : ℕ) (i : Fin G.distinctVertices.length) :
    ((stepReachMask G)^[t] (initReachMask G)).getD i.1 false = true ↔
      ∃ w : G.induced.Walk (G.vertexEquiv ⟨0, hpos⟩) (G.vertexEquiv i), w.length ≤ t := by
  induction t generalizing i with
  | zero =>
    simp only [Function.iterate_zero_apply, initReachMask, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range i.2, Option.map_some, Option.getD_some,
      decide_eq_true_eq]
    constructor
    · intro hi0
      have hi : i = ⟨0, hpos⟩ := Fin.ext hi0
      subst hi
      exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    · rintro ⟨w, hw⟩
      have hlen0 : w.length = 0 := Nat.eq_zero_of_le_zero hw
      have heq := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
      have := G.vertexEquiv.injective heq
      exact congrArg Fin.val this.symm
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp only [stepReachMask, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.2, Option.map_some, Option.getD_some, Bool.or_eq_true,
      List.any_eq_true, List.mem_range, Bool.and_eq_true,
      Cslib.Complexity.Graph.adjBool_eq_true_iff]
    constructor
    · rintro (hprev | ⟨j, hj, hreach, hadj⟩)
      · rw [← List.getD_eq_getElem?_getD] at hprev
        rcases (ih i).mp hprev with ⟨w, hw⟩
        exact ⟨w, hw.trans (Nat.le_succ t)⟩
      · rw [← List.getD_eq_getElem?_getD] at hreach
        rcases (ih ⟨j, hj⟩).mp hreach with ⟨w, hw⟩
        have hadj' : G.induced.Adj (G.vertexEquiv ⟨j, hj⟩) (G.vertexEquiv i) := by
          rw [Cslib.Complexity.Graph.induced_adj, G.vertexEquiv_apply, G.vertexEquiv_apply]
          exact hadj
        exact ⟨w.concat hadj', by rw [SimpleGraph.Walk.length_concat]; omega⟩
    · rintro ⟨w, hw⟩
      have haux : ∀ (u : {v // v ∈ G.vertices})
          (q : G.induced.Walk u (G.vertexEquiv ⟨0, hpos⟩)),
          q.length ≤ t + 1 →
          ((stepReachMask G)^[t] (initReachMask G)).getD (G.vertexEquiv.symm u).1 false = true ∨
            ∃ j < G.distinctVertices.length,
              ((stepReachMask G)^[t] (initReachMask G)).getD j false = true ∧
              G.toSimpleGraph.Adj (G.distinctVertices.getD j 0) (u : ℕ) := by
        intro u q hq
        cases q with
        | nil =>
          left
          rw [Equiv.symm_apply_apply]
          exact (ih ⟨0, hpos⟩).mpr ⟨SimpleGraph.Walk.nil, Nat.zero_le t⟩
        | @cons _ w' _ hadj_uw rest =>
          right
          let j : Fin G.distinctVertices.length := G.vertexEquiv.symm w'
          have hj_eq : G.vertexEquiv j = w' := G.vertexEquiv.apply_symm_apply w'
          have hrest_len : rest.reverse.length ≤ t := by
            simp only [SimpleGraph.Walk.length_reverse]
            simp only [SimpleGraph.Walk.length_cons] at hq
            omega
          refine ⟨j.1, j.2, ?_, ?_⟩
          · refine (ih j).mpr ⟨hj_eq ▸ rest.reverse, ?_⟩
            have hcast : ∀ {a b : {v // v ∈ G.vertices}} (heq : a = b)
                (p : G.induced.Walk (G.vertexEquiv ⟨0, hpos⟩) b),
                (heq ▸ p : G.induced.Walk (G.vertexEquiv ⟨0, hpos⟩) a).length = p.length := by
              intro a b heq p; subst heq; rfl
            rw [hcast hj_eq rest.reverse]
            exact hrest_len
          · have hadj' : G.induced.Adj (G.vertexEquiv j) u := hj_eq.symm ▸ hadj_uw.symm
            rw [Cslib.Complexity.Graph.induced_adj, G.vertexEquiv_apply] at hadj'
            exact hadj'
      have hres := haux (G.vertexEquiv i) w.reverse (by simpa using hw)
      rw [Equiv.symm_apply_apply, G.vertexEquiv_apply] at hres
      simpa [List.getD_eq_getElem?_getD] using hres

/-- `isConnectedBool G = true` iff `G.induced` is connected. -/
theorem isConnectedBool_eq_true_iff (G : Cslib.Complexity.Graph) :
    isConnectedBool G = true ↔ G.induced.Connected := by
  unfold isConnectedBool
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, id_eq]
  constructor
  · rintro ⟨hne, hall⟩
    have hpos : 0 < G.distinctVertices.length := List.length_pos_of_ne_nil hne
    have : Nonempty {v // v ∈ G.vertices} := ⟨G.vertexEquiv ⟨0, hpos⟩⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hreach0 : ∀ w : {v // v ∈ G.vertices},
        G.induced.Reachable (G.vertexEquiv ⟨0, hpos⟩) w := by
      intro w
      let i := G.vertexEquiv.symm w
      have hi_mem : ((stepReachMask G)^[G.distinctVertices.length] (initReachMask G))[i.1]'(by
          rw [length_iter_stepReachMask]; exact i.2) ∈
          (stepReachMask G)^[G.distinctVertices.length] (initReachMask G) :=
        List.getElem_mem _
      have htrue : ((stepReachMask G)^[G.distinctVertices.length]
          (initReachMask G)).getD i.1 false = true := by
        rw [List.getD_eq_getElem _ _ (by rw [length_iter_stepReachMask]; exact i.2)]
        exact hall _ hi_mem
      rcases (getD_iter_stepReachMask_eq_true_iff G hpos _ i).mp htrue with ⟨p, _⟩
      exact ⟨(G.vertexEquiv.apply_symm_apply w) ▸ p⟩
    exact (hreach0 u).symm.trans (hreach0 v)
  · intro hconn
    have ⟨v0⟩ := hconn.nonempty
    have hpos : 0 < G.distinctVertices.length := (G.vertexEquiv.symm v0).pos
    refine ⟨List.ne_nil_of_length_pos hpos, fun b hb ↦ ?_⟩
    rcases List.getElem_of_mem hb with ⟨i, hi, rfl⟩
    have hi' : i < G.distinctVertices.length := by rwa [length_iter_stepReachMask] at hi
    have hget : ((stepReachMask G)^[G.distinctVertices.length] (initReachMask G))[i]'hi =
        ((stepReachMask G)^[G.distinctVertices.length] (initReachMask G)).getD i false := by
      rw [List.getD_eq_getElem _ _ hi]
    rw [hget]
    apply (getD_iter_stepReachMask_eq_true_iff G hpos _ ⟨i, hi'⟩).mpr
    obtain ⟨w⟩ := hconn (G.vertexEquiv ⟨0, hpos⟩) (G.vertexEquiv ⟨i, hi'⟩)
    let p := w.toPath
    have hp_lt : p.1.length < Fintype.card {v // v ∈ G.vertices} := p.2.length_lt
    rw [Cslib.Complexity.Graph.card_vertexSubtype,
      ← Cslib.Complexity.Graph.length_distinctVertices] at hp_lt
    exact ⟨p.1, hp_lt.le⟩

private theorem length_encList_bool (l : List Bool) :
    (encList encBool l).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [encList_cons, List.length_append, length_frame, ih, List.length_cons]
    have hb : (encBool b).length = 1 := by cases b <;> rfl
    omega

/-- `isConnectedBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isConnectedBool :
    ComputableInPolyTime isConnectedBool encGraph encBool := by
  have hinit : ComputableInPolyTime initReachMask encGraph (encList encBool) := by
    unfold initReachMask
    fun_prop
  have hstep : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List Bool ↦ stepReachMask p.1 p.2)
      (encPair encGraph (encList encBool)) (encList encBool) := by
    unfold stepReachMask
    fun_prop
  have hcount : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by
    fun_prop
  have hbound : PolyBounded (fun G : Cslib.Complexity.Graph ↦ (encGraph G).length)
      (fun G ↦ 3 * (encGraph G).length) :=
    PolyBounded.of_forall_le 3 1 fun G ↦ by simp
  have hiter : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        (stepReachMask G)^[G.distinctVertices.length] (initReachMask G))
      encGraph (encList encBool) :=
    iterateWith (encState := encList encBool) id' hcount hinit hstep (bound := fun G ↦
      3 * (encGraph G).length) hbound fun G i _ ↦ by
        rw [length_encList_bool, length_iter_stepReachMask]
        exact Nat.mul_le_mul_left 3 G.length_distinctVertices_le
  have hall : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        ((stepReachMask G)^[G.distinctVertices.length] (initReachMask G)).all id)
      encGraph encBool :=
    allWithInput hiter (by fun_prop)
  unfold isConnectedBool
  fun_prop

/-! ### Polynomial-Time Routing Protocol Verifier & NP Membership -/

/-- Witness encoding: a sequence of rounds, each a list of unary index pairs `(a, b)`. -/
private abbrev encRoutingWitness : List (List (ℕ × ℕ)) ↪ List Bool :=
  encList (encList (encPair encUnary encUnary))

/-- Total decoder for `encRoutingWitness`. -/
private def routingWitnessDecoder : Decoder encRoutingWitness :=
  Decoder.list (Decoder.list (Decoder.pair Decoder.unary Decoder.unary))

/-- Check that a list of unary naturals has no duplicate elements. -/
private def nodupUnaryBool (l : List ℕ) : Bool :=
  l.zipIdx.all fun e ↦ decide (l.idxOf e.1 = e.2)

private theorem nodupUnaryBool_eq_true_iff (l : List ℕ) :
    nodupUnaryBool l = true ↔ l.Nodup := by
  simp only [nodupUnaryBool, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    rw [List.nodup_iff_injective_get]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [List.get_eq_getElem] at hij
    have hi' : l.idxOf l[i] = i := h (l[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp))
    have hj' : l.idxOf l[j] = j := h (l[j], j) (List.mem_zipIdx_iff_getElem?.2 (by simp))
    rw [hij] at hi'
    exact Fin.ext (hi'.symm.trans hj')
  · intro hnd e he
    obtain ⟨_, heq⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 he)
    rw [← heq, hnd.idxOf_getElem]

/-- Endpoints of a matching round `step`. -/
private def stepEndpoints (step : List (ℕ × ℕ)) : List ℕ :=
  step.flatMap fun e ↦ [e.1, e.2]

/-- Check that one round `step` is a valid matching on indices `< G.distinctVertices.length`. -/
private def stepValidBool (G : Cslib.Complexity.Graph) (step : List (ℕ × ℕ)) : Bool :=
  let vs := G.distinctVertices
  nodupUnaryBool (stepEndpoints step) &&
    step.all fun e ↦
      decide (e.1 < vs.length) && decide (e.2 < vs.length) &&
        G.adjBool (vs.getD e.1 0) (vs.getD e.2 0)

/-- Apply one matching round `step` to vertex index `x` (clamped to `< n` for unconditional
polynomial size bounds). -/
private def applyStepIdx (n : ℕ) (step : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  let y := (step.find? fun e ↦ decide (e.1 = x) || decide (e.2 = x)).elim x
    fun e ↦ if e.1 = x then e.2 else e.1
  if y < n then y else 0

/-- Apply a full routing witness `steps` to `List.range n`. -/
private def evalStepsIdx (n : ℕ) (steps : List (List (ℕ × ℕ))) : List ℕ :=
  steps.foldl (fun cur step ↦ cur.map (applyStepIdx n step)) (List.range n)

/-- Verify a routing protocol witness for `(G, perm, k)`. -/
private def checkRoutingWitness (x : RoutingInstance × List (List (ℕ × ℕ))) : Bool :=
  let G := x.1.graph
  let vs := G.distinctVertices
  isConnectedBool G && isPermOfBool G x.1.perm &&
    decide (3 ≤ x.1.k) && decide (x.2.length ≤ x.1.k) &&
    x.2.all (stepValidBool G) &&
    decide ((evalStepsIdx vs.length x.2).map (fun idx ↦ vs.getD idx 0) = x.1.perm)

private theorem length_foldl_applyStepIdx (n : ℕ) (l : List (List (ℕ × ℕ))) (cur : List ℕ) :
    (l.foldl (fun c s ↦ c.map (applyStepIdx n s)) cur).length = cur.length := by
  induction l generalizing cur with
  | nil => rfl
  | cons s l ih => simp [ih]

private theorem length_evalStepsIdx (n : ℕ) (steps : List (List (ℕ × ℕ))) :
    (evalStepsIdx n steps).length = n := by
  simpa [evalStepsIdx] using length_foldl_applyStepIdx n steps (List.range n)

private theorem applyStepIdx_lt {n : ℕ} (hn : 0 < n) (step : List (ℕ × ℕ)) (x : ℕ) :
    applyStepIdx n step x < n := by
  unfold applyStepIdx
  dsimp only
  split_ifs <;> omega

private theorem mem_foldl_applyStepIdx_lt {n : ℕ} (hn : 0 < n) (l : List (List (ℕ × ℕ)))
    (cur : List ℕ) (hcur : ∀ y ∈ cur, y < n) :
    ∀ y ∈ l.foldl (fun c s ↦ c.map (applyStepIdx n s)) cur, y < n := by
  induction l generalizing cur with
  | nil => exact hcur
  | cons s l ih =>
    intro y hy
    exact ih _ (fun z hz ↦ by
      rcases List.mem_map.mp hz with ⟨w, _, rfl⟩
      exact applyStepIdx_lt hn s w) y hy

private theorem mem_evalStepsIdx_lt {n : ℕ} (steps : List (List (ℕ × ℕ))) :
    ∀ y ∈ evalStepsIdx n steps, y < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hlen := length_evalStepsIdx 0 steps
    intro y hy
    rw [List.length_eq_zero_iff.mp hlen] at hy
    cases hy
  · exact mem_foldl_applyStepIdx_lt hn steps (List.range n) (fun y hy ↦ List.mem_range.mp hy)

private theorem length_encList_unary_le_of_lt {l : List ℕ} {n : ℕ} (h : ∀ y ∈ l, y < n) :
    (encList encUnary l).length ≤ l.length * (2 * n + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a < n := h a List.mem_cons_self
    have hl := ih fun y hy ↦ h y (List.mem_cons_of_mem a hy)
    simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate, List.length_cons]
    nlinarith

private theorem applyStepIdx_of_valid {G : Cslib.Complexity.Graph} {step : List (ℕ × ℕ)}
    (hv : stepValidBool G step = true) :
    (∀ x < G.distinctVertices.length,
      applyStepIdx G.distinctVertices.length step x < G.distinctVertices.length) ∧
    (∀ x < G.distinctVertices.length,
      applyStepIdx G.distinctVertices.length step
        (applyStepIdx G.distinctVertices.length step x) = x) ∧
    (∀ x (hx : x < G.distinctVertices.length),
      applyStepIdx G.distinctVertices.length step x ≠ x →
        G.induced.Adj (G.vertexEquiv ⟨x, hx⟩)
          (G.vertexEquiv ⟨applyStepIdx G.distinctVertices.length step x,
            applyStepIdx_lt (by omega) step x⟩)) := by
  simp only [stepValidBool, Bool.and_eq_true, nodupUnaryBool_eq_true_iff, List.all_eq_true,
    decide_eq_true_eq, Cslib.Complexity.Graph.adjBool_eq_true_iff] at hv
  rcases hv with ⟨hnd, hall⟩
  have huniq : ∀ {e₁ e₂ : ℕ × ℕ}, e₁ ∈ step → e₂ ∈ step →
      (e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2) → e₁ = e₂ := by
    intro e₁ e₂ he₁ he₂ hshare
    rcases List.getElem_of_mem he₁ with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem he₂ with ⟨j, hj, rfl⟩
    by_contra hne
    have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
    have hpair := (List.nodup_flatMap.mp hnd).2
    have hdisj : List.Disjoint [step[i].1, step[i].2] [step[j].1, step[j].2] := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpair i j hi hj hlt
      · exact (List.pairwise_iff_getElem.mp hpair j i hj hi hgt).symm
    rcases hshare with h | h | h | h
    · exact @hdisj step[i].1 (by simp) (by simp [h])
    · exact @hdisj step[i].1 (by simp) (by simp [h])
    · exact @hdisj step[i].2 (by simp) (by simp [h])
    · exact @hdisj step[i].2 (by simp) (by simp [h])
  have hne_pair : ∀ e ∈ step, e.1 ≠ e.2 := by
    intro e he
    have hnd2 := (List.nodup_flatMap.mp hnd).1 e he
    simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd2
    exact hnd2.1
  have hfind_eq : ∀ {e : ℕ × ℕ} {x : ℕ}, e ∈ step → (e.1 = x ∨ e.2 = x) →
      step.find? (fun p ↦ decide (p.1 = x) || decide (p.2 = x)) = some e := by
    intro e x he hx
    cases hf : step.find? (fun p ↦ decide (p.1 = x) || decide (p.2 = x)) with
    | none =>
      exfalso
      have hbad := List.find?_eq_none.mp hf e he
      rcases hx with rfl | rfl <;> simp at hbad
    | some e' =>
      have he' := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hpred
      congr 1
      apply huniq he' he
      rcases hpred with rfl | rfl <;> rcases hx with h | h <;> simp [h]
  refine ⟨fun x hx ↦ applyStepIdx_lt (by omega) step x, ?_, ?_⟩
  · intro x hx
    unfold applyStepIdx
    cases hf : step.find? (fun e ↦ decide (e.1 = x) || decide (e.2 = x)) with
    | none =>
      simp only [Option.elim_none, hx, ite_true, hf]
    | some e =>
      have he := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hpred
      have hbounds := hall e he
      simp only [Option.elim_some]
      by_cases h1 : e.1 = x
      · have h2lt : e.2 < G.distinctVertices.length := hbounds.1.2
        have hf2 := hfind_eq he (Or.inr rfl)
        have hne : x ≠ e.2 := by have := hne_pair e he; omega
        simp only [h1, ite_true, h2lt]
        rw [hf2]
        simp only [Option.elim_some, h1, hne, ite_false, hx, ite_true]
      · have h2 : e.2 = x := hpred.resolve_left h1
        have h1lt : e.1 < G.distinctVertices.length := hbounds.1.1
        have hf2 := hfind_eq he (Or.inl rfl)
        simp only [h1, ite_false, h1lt, ite_true]
        rw [hf2]
        simp only [Option.elim_some, ite_true, h2, hx]
  · intro x hx hne
    have hstep_val : ∀ y, applyStepIdx G.distinctVertices.length step y =
        let z := (step.find? fun e ↦ decide (e.1 = y) || decide (e.2 = y)).elim y
          fun e ↦ if e.1 = y then e.2 else e.1
        if z < G.distinctVertices.length then z else 0 := fun _ ↦ rfl
    cases hf : step.find? (fun e ↦ decide (e.1 = x) || decide (e.2 = x)) with
    | none =>
      exfalso
      apply hne
      rw [hstep_val, hf]; simp only [Option.elim_none, hx, ite_true]
    | some e =>
      have he := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hpred
      have ⟨⟨he1, he2⟩, hadj⟩ := hall e he
      rw [Cslib.Complexity.Graph.induced_adj, G.vertexEquiv_apply, G.vertexEquiv_apply]
      by_cases h1 : e.1 = x
      · have hy : applyStepIdx G.distinctVertices.length step x = e.2 := by
          rw [hstep_val, hf]; simp only [Option.elim_some, ite_eq_left h1, ite_eq_left he2]
        dsimp only
        rw [hy, ← h1]
        exact hadj
      · have h2 : e.2 = x := hpred.resolve_left h1
        have hy : applyStepIdx G.distinctVertices.length step x = e.1 := by
          rw [hstep_val, hf]; simp only [Option.elim_some, ite_eq_right h1, ite_eq_left he1]
        dsimp only
        rw [hy, ← h2]
        exact hadj.symm

/-- Convert a valid matching round `step` into a `MatchingStep G.induced`. -/
private def stepToMatching (G : Cslib.Complexity.Graph) (step : List (ℕ × ℕ))
    (hv : stepValidBool G step = true) : MatchingStep G.induced :=
  let h := applyStepIdx_of_valid hv
  let f : Fin G.distinctVertices.length → Fin G.distinctVertices.length :=
    fun i ↦ ⟨applyStepIdx G.distinctVertices.length step i.1, h.1 i.1 i.2⟩
  have hf_inv : Function.Involutive f := fun i ↦ Fin.ext (h.2.1 i.1 i.2)
  { perm := G.vertexEquiv.symm.trans ((hf_inv.toPerm f).trans G.vertexEquiv)
    mul_self := by
      refine Equiv.ext fun v ↦ ?_
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.trans_apply,
        Equiv.symm_apply_apply, Function.Involutive.coe_toPerm]
      rw [hf_inv, Equiv.apply_symm_apply]
    adj_of_ne := by
      intro v hne
      let i := G.vertexEquiv.symm v
      have hi : G.vertexEquiv i = v := G.vertexEquiv.apply_symm_apply v
      rw [← hi] at hne ⊢
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Function.Involutive.coe_toPerm] at hne ⊢
      have hne_val : applyStepIdx G.distinctVertices.length step i.1 ≠ i.1 := by
        intro heq
        apply hne
        exact congrArg G.vertexEquiv (Fin.ext heq)
      exact h.2.2 i.1 i.2 hne_val }

private theorem stepToMatching_vertexEquiv (G : Cslib.Complexity.Graph) (step : List (ℕ × ℕ))
    (hv : stepValidBool G step = true) (i : Fin G.distinctVertices.length) :
    (stepToMatching G step hv).perm (G.vertexEquiv i) =
      G.vertexEquiv ⟨applyStepIdx G.distinctVertices.length step i.1,
        (applyStepIdx_of_valid hv).1 i.1 i.2⟩ := by
  dsimp [stepToMatching]
  rw [Equiv.symm_apply_apply]
  rfl

/-- Convert a valid witness sequence `steps` into a `RoutingProtocol G.induced`. -/
private def stepsToProtocol (G : Cslib.Complexity.Graph) :
    (steps : List (List (ℕ × ℕ))) → (∀ s ∈ steps, stepValidBool G s = true) →
      RoutingProtocol G.induced
  | [], _ => []
  | s :: rest, h =>
    stepToMatching G s (h s List.mem_cons_self) ::
      stepsToProtocol G rest (fun t ht ↦ h t (List.mem_cons_of_mem s ht))

private theorem length_stepsToProtocol (G : Cslib.Complexity.Graph)
    (steps : List (List (ℕ × ℕ))) (h : ∀ s ∈ steps, stepValidBool G s = true) :
    (stepsToProtocol G steps h).length = steps.length := by
  induction steps with
  | nil => rfl
  | cons s rest ih => simp [stepsToProtocol, ih]

private theorem evalStepsIdx_getElem (G : Cslib.Complexity.Graph)
    (steps : List (List (ℕ × ℕ))) (h : ∀ s ∈ steps, stepValidBool G s = true) :
    ∀ (cur : List ℕ) (hlen : cur.length = G.distinctVertices.length)
      (hlt : ∀ y ∈ cur, y < G.distinctVertices.length) (i : Fin G.distinctVertices.length),
      G.vertexEquiv
        ⟨(steps.foldl (fun c s ↦ c.map (applyStepIdx G.distinctVertices.length s)) cur).getD
          i.1 0,
          by
            have hfl := (length_foldl_applyStepIdx G.distinctVertices.length steps cur).trans hlen
            rw [List.getD_eq_getElem _ _ (by rw [hfl]; exact i.2)]
            exact mem_foldl_applyStepIdx_lt (Nat.pos_of_ne_zero (by have := i.2; omega))
              steps cur hlt _ (List.getElem_mem _)⟩ =
        RoutingProtocol.perm (stepsToProtocol G steps h)
          (G.vertexEquiv ⟨cur.getD i.1 0, by
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact hlt _ (List.getElem_mem _)⟩) := by
  induction steps with
  | nil =>
    intro cur _ _ i
    simp [stepsToProtocol]
  | cons s rest ih =>
    intro cur hlen hlt i
    simp only [List.foldl_cons, stepsToProtocol, RoutingProtocol.perm_cons, Equiv.Perm.mul_apply]
    have hcur_len : (cur.map (applyStepIdx G.distinctVertices.length s)).length =
        G.distinctVertices.length := by simp [hlen]
    have hcur_lt : ∀ y ∈ cur.map (applyStepIdx G.distinctVertices.length s),
        y < G.distinctVertices.length := fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨w, _, rfl⟩
      exact applyStepIdx_lt (Nat.pos_of_ne_zero (by have := i.2; omega)) s w
    rw [ih (fun t ht ↦ h t (List.mem_cons_of_mem s ht)) _ hcur_len hcur_lt i]
    congr 1
    rw [stepToMatching_vertexEquiv]
    congr 1
    apply Fin.ext
    dsimp only
    rw [List.getD_eq_getElem _ _ (by rw [hcur_len]; exact i.2), List.getElem_map,
      List.getD_eq_getElem _ _ (by omega)]

/-- Encode one `MatchingStep G.induced` as a list of disjoint index pairs `(a, b)` with `a < b`. -/
private def stepOfMatching (G : Cslib.Complexity.Graph) (m : MatchingStep G.induced) :
    List (ℕ × ℕ) :=
  (List.range G.distinctVertices.length).filterMap fun i ↦
    if hi : i < G.distinctVertices.length then
      let j := (G.vertexEquiv.symm (m.perm (G.vertexEquiv ⟨i, hi⟩))).1
      if i < j then some (i, j) else none
    else none

private theorem mem_stepOfMatching_iff {G : Cslib.Complexity.Graph} {m : MatchingStep G.induced}
    {e : ℕ × ℕ} :
    e ∈ stepOfMatching G m ↔
      ∃ (h1 : e.1 < G.distinctVertices.length),
        e.2 = (G.vertexEquiv.symm (m.perm (G.vertexEquiv ⟨e.1, h1⟩))).1 ∧ e.1 < e.2 := by
  unfold stepOfMatching
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hsome⟩
    simp only [hi, dite_true] at hsome
    split_ifs at hsome with hlt
    rcases Option.some.inj hsome with rfl
    exact ⟨hi, rfl, hlt⟩
  · rintro ⟨h1, h2, hlt⟩
    refine ⟨e.1, h1, ?_⟩
    simp only [h1, dite_true]
    rw [ite_eq_left (by omega)]
    exact congrArg some (Prod.ext rfl h2.symm)

private theorem stepValidBool_stepOfMatching (G : Cslib.Complexity.Graph)
    (m : MatchingStep G.induced) :
    stepValidBool G (stepOfMatching G m) = true := by
  simp only [stepValidBool, Bool.and_eq_true, nodupUnaryBool_eq_true_iff, List.all_eq_true,
    decide_eq_true_eq, Cslib.Complexity.Graph.adjBool_eq_true_iff]
  have hmem_perm : ∀ e ∈ stepOfMatching G m,
      ∃ (h1 : e.1 < G.distinctVertices.length) (h2 : e.2 < G.distinctVertices.length),
        e.1 < e.2 ∧ m.perm (G.vertexEquiv ⟨e.1, h1⟩) = G.vertexEquiv ⟨e.2, h2⟩ := by
    intro e he
    rcases mem_stepOfMatching_iff.mp he with ⟨h1, h2eq, hlt⟩
    refine ⟨h1, ?_, hlt, ?_⟩
    · rw [h2eq]; exact (G.vertexEquiv.symm _).2
    · apply G.vertexEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Fin.ext h2eq.symm
  refine ⟨?_, ?_⟩
  · rw [stepEndpoints, List.nodup_flatMap]
    refine ⟨fun e he ↦ ?_, ?_⟩
    · rcases hmem_perm e he with ⟨_, _, hlt, _⟩
      simp [Nat.ne_of_lt hlt]
    · have hnd_step : (stepOfMatching G m).Nodup := by
        unfold stepOfMatching
        refine (List.nodup_range (n := G.distinctVertices.length)).filterMap fun a b c ha hb ↦ ?_
        simp only [Option.mem_def] at ha hb
        by_cases ha1 : a < G.distinctVertices.length
        · simp only [ha1, dite_true] at ha
          by_cases hb1 : b < G.distinctVertices.length
          · simp only [hb1, dite_true] at hb
            split_ifs at ha with ha2
            split_ifs at hb with hb2
            rcases Option.some.inj ha with rfl
            rcases Option.some.inj hb with hEq
            exact (Prod.mk.inj hEq).1.symm
          · simp only [hb1, dite_false] at hb; cases hb
        · simp only [ha1, dite_false] at ha; cases ha
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hlt x hx₁ hx₂
      have hne : (stepOfMatching G m)[i] ≠ (stepOfMatching G m)[j] :=
        fun h ↦ Nat.ne_of_lt hlt (Fin.mk.inj
          ((List.nodup_iff_injective_get.mp hnd_step) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h))
      rcases hmem_perm _ (List.getElem_mem hi) with ⟨a1, b1, hlt1, hp1⟩
      rcases hmem_perm _ (List.getElem_mem hj) with ⟨a2, b2, hlt2, hp2⟩
      set e₁ := (stepOfMatching G m)[i]
      set e₂ := (stepOfMatching G m)[j]
      have hlt1' : e₁.1 < e₁.2 := hlt1
      have hlt2' : e₂.1 < e₂.2 := hlt2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
      · have h12 : e₁.1 = e₂.1 := h
        have hb : e₁.2 = e₂.2 := by
          have heq1 : m.perm (G.vertexEquiv ⟨e₁.1, a1⟩) = m.perm (G.vertexEquiv ⟨e₂.1, a2⟩) := by
            congr 2; exact Fin.ext h12
          have := congrArg (fun v ↦ (G.vertexEquiv.symm v).1) ((hp1.symm.trans heq1).trans hp2)
          simpa using this
        exact hne (Prod.ext h12 hb)
      · have h12 : e₁.1 = e₂.2 := h
        have heq : G.vertexEquiv ⟨e₁.1, a1⟩ = G.vertexEquiv ⟨e₂.2, b2⟩ :=
          congrArg G.vertexEquiv (Fin.ext h12)
        have := congrArg m.perm heq
        rw [hp1, ← hp2, m.perm_perm] at this
        have hfin : e₁.2 = e₂.1 := congrArg Fin.val (G.vertexEquiv.injective this)
        omega
      · have h12 : e₁.2 = e₂.1 := h
        have heq : G.vertexEquiv ⟨e₁.2, b1⟩ = G.vertexEquiv ⟨e₂.1, a2⟩ :=
          congrArg G.vertexEquiv (Fin.ext h12)
        have := congrArg m.perm heq
        rw [← hp1, m.perm_perm, hp2] at this
        have hfin : e₁.1 = e₂.2 := congrArg Fin.val (G.vertexEquiv.injective this)
        omega
      · have h12 : e₁.2 = e₂.2 := h
        have ha : e₁.1 = e₂.1 := by
          have heq : G.vertexEquiv ⟨e₁.2, b1⟩ = G.vertexEquiv ⟨e₂.2, b2⟩ :=
            congrArg G.vertexEquiv (Fin.ext h12)
          have := congrArg m.perm heq
          rw [← hp1, ← hp2, m.perm_perm, m.perm_perm] at this
          exact congrArg Fin.val (G.vertexEquiv.injective this)
        exact hne (Prod.ext ha h12)
  · intro e he
    rcases hmem_perm e he with ⟨h1, h2, hlt, hp⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    have hne : m.perm (G.vertexEquiv ⟨e.1, h1⟩) ≠ G.vertexEquiv ⟨e.1, h1⟩ := by
      rw [hp]
      intro heq
      have := congrArg Fin.val (G.vertexEquiv.injective heq)
      dsimp at this; omega
    have hadj := m.adj_of_ne (G.vertexEquiv ⟨e.1, h1⟩) hne
    rw [hp, Cslib.Complexity.Graph.induced_adj, G.vertexEquiv_apply, G.vertexEquiv_apply] at hadj
    exact hadj

private theorem applyStepIdx_stepOfMatching (G : Cslib.Complexity.Graph)
    (m : MatchingStep G.induced) (i : Fin G.distinctVertices.length) :
    applyStepIdx G.distinctVertices.length (stepOfMatching G m) i.1 =
      (G.vertexEquiv.symm (m.perm (G.vertexEquiv i))).1 := by
  set j := G.vertexEquiv.symm (m.perm (G.vertexEquiv i))
  have hj_perm : m.perm (G.vertexEquiv i) = G.vertexEquiv j :=
    (G.vertexEquiv.apply_symm_apply _).symm
  unfold applyStepIdx
  cases hf : (stepOfMatching G m).find? fun e ↦ decide (e.1 = i.1) || decide (e.2 = i.1) with
  | none =>
    simp only [Option.elim_none, i.2, ite_true]
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exfalso
      have hmem : (i.1, j.1) ∈ stepOfMatching G m :=
        mem_stepOfMatching_iff.mpr ⟨i.2, rfl, hlt⟩
      have hbad := List.find?_eq_none.mp hf (i.1, j.1) hmem
      simp at hbad
    · exact heq
    · exfalso
      have hmem : (j.1, i.1) ∈ stepOfMatching G m := by
        refine mem_stepOfMatching_iff.mpr ⟨j.2, ?_, hgt⟩
        have : m.perm (G.vertexEquiv j) = G.vertexEquiv i := by rw [← hj_perm, m.perm_perm]
        rw [this, Equiv.symm_apply_apply]
      have hbad := List.find?_eq_none.mp hf (j.1, i.1) hmem
      simp at hbad
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hpred
    rcases mem_stepOfMatching_iff.mp he with ⟨h1, h2eq, hlt⟩
    simp only [Option.elim_some]
    rcases hpred with h1eq | h2eq'
    · have he2 : e.2 = j.1 := by
        have hfin : (⟨e.1, h1⟩ : Fin G.distinctVertices.length) = i := Fin.ext h1eq
        simpa [j, hfin] using h2eq
      simp only [h1eq, ite_true, he2, j.2]
    · have hne : e.1 ≠ i.1 := by omega
      have heq_m : m.perm (G.vertexEquiv ⟨e.1, h1⟩) = G.vertexEquiv i := by
        apply G.vertexEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        exact Fin.ext (h2eq.symm.trans h2eq')
      have hinv : m.perm (G.vertexEquiv i) = G.vertexEquiv ⟨e.1, h1⟩ := by
        rw [← heq_m, m.perm_perm]
      have hres := congrArg (fun v ↦ (G.vertexEquiv.symm v).1) (hj_perm.symm.trans hinv)
      simp only [hne, ite_false, h1, ite_true]
      simpa using hres.symm

private theorem length_enc_stepOfMatching_le (G : Cslib.Complexity.Graph)
    (m : MatchingStep G.induced) :
    (encList (encPair encUnary encUnary) (stepOfMatching G m)).length ≤
      G.distinctVertices.length * (6 * G.distinctVertices.length + 3) := by
  set n := G.distinctVertices.length
  have hsub : ∀ l : List (ℕ × ℕ), (∀ e ∈ l, e.1 < n ∧ e.2 < n) →
      (encList (encPair encUnary encUnary) l).length ≤ l.length * (6 * n + 3) := by
    intro l hl
    induction l with
    | nil => simp
    | cons e l ih =>
      have ⟨h1, h2⟩ := hl e List.mem_cons_self
      have hrest := ih fun x hx ↦ hl x (List.mem_cons_of_mem e hx)
      simp only [encList_cons, List.length_append, length_frame, length_encPair, encUnary_apply,
        List.length_replicate, List.length_cons]
      nlinarith
  have hlen : (stepOfMatching G m).length ≤ n := by
    unfold stepOfMatching
    exact (List.length_filterMap_le _ _).trans (by simp [n])
  have hmem : ∀ e ∈ stepOfMatching G m, e.1 < n ∧ e.2 < n := by
    intro e he
    rcases mem_stepOfMatching_iff.mp he with ⟨h1, h2eq, _⟩
    exact ⟨h1, by rw [h2eq]; exact (G.vertexEquiv.symm _).2⟩
  exact (hsub _ hmem).trans (Nat.mul_le_mul_right _ hlen)

private theorem length_encRoutingWitness_protocol_le (G : Cslib.Complexity.Graph)
    (p : RoutingProtocol G.induced) :
    (encRoutingWitness (p.map (stepOfMatching G))).length ≤
      p.length * (2 * (G.distinctVertices.length * (6 * G.distinctVertices.length + 3)) + 1) := by
  induction p with
  | nil => simp [encRoutingWitness]
  | cons m rest ih =>
    have hm := length_enc_stepOfMatching_le G m
    simp only [List.map_cons, encRoutingWitness, encList_cons, List.length_append, length_frame,
      List.length_cons] at ih ⊢
    nlinarith

private theorem computableInPolyTime_evalStepsIdx {α : Type} {enc : α ↪ List Bool}
    {g : α → Cslib.Complexity.Graph} {s : α → List (List (ℕ × ℕ))}
    (hg : ComputableInPolyTime g enc encGraph)
    (hs : ComputableInPolyTime s enc encRoutingWitness) :
    ComputableInPolyTime (fun a ↦ evalStepsIdx (g a).distinctVertices.length (s a))
      enc (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List (ℕ × ℕ) ↦ p.1.2.map (applyStepIdx p.1.1 p.2))
      (encPair (encPair encUnary (encList encUnary)) (encList (encPair encUnary encUnary)))
      (encList encUnary) := by
    have happly : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × List (ℕ × ℕ)) × ℕ ↦ applyStepIdx q.1.1.1 q.1.2 q.2)
        (encPair (encPair (encPair encUnary (encList encUnary))
          (encList (encPair encUnary encUnary))) encUnary) encUnary := by
      unfold applyStepIdx
      fun_prop
    exact mapWithInput (by fun_prop) happly
  have hgn : ComputableInPolyTime (fun a ↦ (g a).distinctVertices.length) enc encUnary := by
    fun_prop
  have hbound : PolyBounded (fun a ↦ (enc a).length)
      (fun a ↦ (g a).distinctVertices.length * (2 * (g a).distinctVertices.length + 1)) := by
    obtain ⟨c, d, hcd⟩ := hgn.polyBounded.exists_le
    refine PolyBounded.of_forall_le (3 * c * c + c) (2 * d) fun a ↦ ?_
    have hn := hcd a
    have h1 : 1 ≤ ((enc a).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hpow : ((enc a).length + 1) ^ (2 * d) =
        ((enc a).length + 1) ^ d * ((enc a).length + 1) ^ d := by
      rw [two_mul, pow_add]
    rw [hpow]
    nlinarith
  have hinit : ComputableInPolyTime (fun a ↦ List.range (g a).distinctVertices.length)
      enc (encList encUnary) := by
    fun_prop
  exact foldlWith (encA := encList (encPair encUnary encUnary)) (encB := encList encUnary)
    (step := fun n c s ↦ c.map (applyStepIdx n s)) hgn hs hinit hstep hbound fun a i _ ↦ by
    have hlen := length_evalStepsIdx (g a).distinctVertices.length ((s a).take i)
    have hlt := mem_evalStepsIdx_lt (n := (g a).distinctVertices.length) ((s a).take i)
    exact (length_encList_unary_le_of_lt hlt).trans (by rw [hlen])

private theorem computableInPolyTime_nodupUnaryBool :
    ComputableInPolyTime nodupUnaryBool (encList encUnary) encBool := by
  unfold nodupUnaryBool
  fun_prop

private theorem computableInPolyTime_stepEndpoints :
    ComputableInPolyTime stepEndpoints
      (encList (encPair encUnary encUnary)) (encList encUnary) := by
  unfold stepEndpoints
  fun_prop

private theorem computableInPolyTime_stepValidBool :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) ↦ stepValidBool p.1 p.2)
      (encPair encGraph (encList (encPair encUnary encUnary))) encBool := by
  have h1 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) ↦ nodupUnaryBool (stepEndpoints p.2))
      (encPair encGraph (encList (encPair encUnary encUnary))) encBool :=
    computableInPolyTime_nodupUnaryBool.comp (computableInPolyTime_stepEndpoints.comp (snd _ _))
  have h2 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) ↦
        p.2.all fun e ↦
          decide (e.1 < p.1.distinctVertices.length) &&
            decide (e.2 < p.1.distinctVertices.length) &&
            p.1.adjBool (p.1.distinctVertices.getD e.1 0) (p.1.distinctVertices.getD e.2 0))
      (encPair encGraph (encList (encPair encUnary encUnary))) encBool := by
    fun_prop
  exact bool_and' h1 h2

private theorem computableInPolyTime_checkRoutingWitness :
    ComputableInPolyTime checkRoutingWitness
      (encPair encRoutingInstance encRoutingWitness) encBool := by
  have hallSteps : ComputableInPolyTime
      (fun x : RoutingInstance × List (List (ℕ × ℕ)) ↦ x.2.all (stepValidBool x.1.graph))
      (encPair encRoutingInstance encRoutingWitness) encBool :=
    allWithInput (snd encRoutingInstance encRoutingWitness)
      (computableInPolyTime_stepValidBool.comp
        (((computableInPolyTime_routingInstance_graph.comp
          (fst encRoutingInstance encRoutingWitness)).comp
            (fst _ _)).prod (snd _ _)))
  have heval := computableInPolyTime_evalStepsIdx
    (computableInPolyTime_routingInstance_graph.comp (fst encRoutingInstance encRoutingWitness))
    (snd encRoutingInstance encRoutingWitness)
  have hmapped : ComputableInPolyTime
      (fun x : RoutingInstance × List (List (ℕ × ℕ)) ↦
        (evalStepsIdx x.1.graph.distinctVertices.length x.2).map
          (fun idx ↦ x.1.graph.distinctVertices.getD idx 0))
      (encPair encRoutingInstance encRoutingWitness) (encList encNat) :=
    mapWithInput heval (by fun_prop)
  have hlen_unary : ComputableInPolyTime
      (fun x : RoutingInstance × List (List (ℕ × ℕ)) ↦ x.2.length)
      (encPair encRoutingInstance encRoutingWitness) encUnary :=
    (length (encList (encPair encUnary encUnary))).comp (snd encRoutingInstance encRoutingWitness)
  have hlen_bin : ComputableInPolyTime
      (fun x : RoutingInstance × List (List (ℕ × ℕ)) ↦ x.2.length)
      (encPair encRoutingInstance encRoutingWitness) encNat :=
    unary_to_binary.comp hlen_unary
  have hcmp_k : ComputableInPolyTime
      (fun x : RoutingInstance × List (List (ℕ × ℕ)) ↦ decide (x.2.length ≤ x.1.k))
      (encPair encRoutingInstance encRoutingWitness) encBool := by
    fun_prop
  have heq_perm : ComputableInPolyTime
      (fun x : RoutingInstance × List (List (ℕ × ℕ)) ↦
        decide ((evalStepsIdx x.1.graph.distinctVertices.length x.2).map
          (fun idx ↦ x.1.graph.distinctVertices.getD idx 0) = x.1.perm))
      (encPair encRoutingInstance encRoutingWitness) encBool :=
    hmapped.decide_eq' (computableInPolyTime_routingInstance_perm.comp
      (fst encRoutingInstance encRoutingWitness))
  have hpre : ComputableInPolyTime
      (fun x : RoutingInstance × List (List (ℕ × ℕ)) ↦
        isConnectedBool x.1.graph && isPermOfBool x.1.graph x.1.perm && decide (3 ≤ x.1.k))
      (encPair encRoutingInstance encRoutingWitness) encBool := by
    fun_prop
  exact bool_and' (bool_and' (bool_and' hpre hcmp_k) hallSteps) heq_perm

private theorem checkRoutingWitness_sound (x : RoutingInstance) (steps : List (List (ℕ × ℕ)))
    (h : checkRoutingWitness (x, steps) = true) :
    x ∈ RoutingDecision := by
  simp only [checkRoutingWitness, Bool.and_eq_true, isConnectedBool_eq_true_iff,
    isPermOfBool_eq_true_iff, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hconn, hperm⟩, hk3⟩, hlen_k⟩, hstepsV⟩, hmapEq⟩
  refine ⟨hconn, hperm, hk3, ?_⟩
  let p := stepsToProtocol x.graph steps hstepsV
  have hperm_eq : RoutingProtocol.perm p = permToEquiv x.graph x.perm hperm := by
    refine Equiv.ext fun v ↦ Subtype.ext ?_
    let i := x.graph.vertexEquiv.symm v
    have hi : x.graph.vertexEquiv i = v := x.graph.vertexEquiv.apply_symm_apply v
    rw [← hi]
    have hev := evalStepsIdx_getElem x.graph steps hstepsV
      (List.range x.graph.distinctVertices.length)
      (List.length_range) (fun y hy ↦ List.mem_range.mp hy) i
    have hrange_i : (List.range x.graph.distinctVertices.length).getD i.1 0 = i.1 := by
      rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_range]
    have hval_eval : (RoutingProtocol.perm p (x.graph.vertexEquiv i) : ℕ) =
        x.graph.distinctVertices.getD
          ((evalStepsIdx x.graph.distinctVertices.length steps).getD i.1 0) 0 := by
      have hsub := congrArg Subtype.val hev.symm
      rw [x.graph.vertexEquiv_apply] at hsub
      simpa [p, evalStepsIdx, hrange_i] using hsub
    have hval_rhs : (permToEquiv x.graph x.perm hperm (x.graph.vertexEquiv i) : ℕ) =
        x.perm.getD i.1 0 := permToEquiv_vertexEquiv hperm i
    rw [hval_eval, hval_rhs, ← hmapEq]
    have hlen_e : (evalStepsIdx x.graph.distinctVertices.length steps).length =
        x.graph.distinctVertices.length := length_evalStepsIdx _ _
    have hi_e : i.1 < (evalStepsIdx x.graph.distinctVertices.length steps).length := by
      rw [hlen_e]; exact i.2
    have hinner : (evalStepsIdx x.graph.distinctVertices.length steps).getD i.1 0 =
        (evalStepsIdx x.graph.distinctVertices.length steps)[i.1]'hi_e :=
      List.getD_eq_getElem _ _ hi_e
    have hrhs : (List.map (fun idx ↦ x.graph.distinctVertices.getD idx 0)
          (evalStepsIdx x.graph.distinctVertices.length steps)).getD i.1 0 =
        x.graph.distinctVertices.getD
          ((evalStepsIdx x.graph.distinctVertices.length steps)[i.1]'hi_e) 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [hi_e]), List.getElem_map]
    rw [hrhs, hinner]
  exact (routingDist_le_of_protocol p hperm_eq).trans (by rw [length_stepsToProtocol]; exact hlen_k)

private theorem checkRoutingWitness_complete (x : RoutingInstance) (hx : x ∈ RoutingDecision) :
    ∃ steps : List (List (ℕ × ℕ)),
      checkRoutingWitness (x, steps) = true ∧
      (encRoutingWitness steps).length ≤
        (2 * (encRoutingInstance x).length ^ 2) *
          (2 * ((encRoutingInstance x).length * (6 * (encRoutingInstance x).length + 3)) + 1) := by
  rcases hx with ⟨hconn, hperm, hk3, hdist⟩
  obtain ⟨p, hp_len, hp_perm⟩ :=
    exists_protocol_eq_routingDist_of_connected hconn (permToEquiv x.graph x.perm hperm)
  have hp_card_le : p.length ≤ 2 * x.graph.distinctVertices.length ^ 2 := by
    obtain ⟨q, hq_perm, hq_len⟩ :=
      RoutingProtocol.exists_of_connected hconn (permToEquiv x.graph x.perm hperm)
    have hle := routingDist_le_of_protocol q hq_perm
    rw [Cslib.Complexity.Graph.card_vertexSubtype,
      ← Cslib.Complexity.Graph.length_distinctVertices] at hq_len
    nlinarith [sq x.graph.distinctVertices.length]
  refine ⟨p.map (stepOfMatching x.graph), ?_, ?_⟩
  · simp only [checkRoutingWitness, Bool.and_eq_true, isConnectedBool_eq_true_iff,
      isPermOfBool_eq_true_iff, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨hconn, hperm⟩, hk3⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [hp_len, hdist]
    · intro s hs
      rcases List.mem_map.mp hs with ⟨m, _, rfl⟩
      exact stepValidBool_stepOfMatching x.graph m
    · have hstepsV : ∀ s ∈ p.map (stepOfMatching x.graph), stepValidBool x.graph s = true := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨m, _, rfl⟩
        exact stepValidBool_stepOfMatching x.graph m
      have hprot_eq : RoutingProtocol.perm (stepsToProtocol x.graph
          (p.map (stepOfMatching x.graph)) hstepsV) = RoutingProtocol.perm p := by
        clear hp_len hp_perm hp_card_le hdist
        induction p with
        | nil => rfl
        | cons m rest ih =>
          simp only [List.map_cons, stepsToProtocol, RoutingProtocol.perm_cons]
          have hm_eq : (stepToMatching x.graph (stepOfMatching x.graph m)
              (hstepsV _ List.mem_cons_self)).perm = m.perm := by
            refine Equiv.ext fun v ↦ ?_
            let i := x.graph.vertexEquiv.symm v
            have hi : x.graph.vertexEquiv i = v := x.graph.vertexEquiv.apply_symm_apply v
            rw [← hi, stepToMatching_vertexEquiv]
            apply x.graph.vertexEquiv.symm.injective
            rw [Equiv.symm_apply_apply]
            exact Fin.ext (applyStepIdx_stepOfMatching x.graph m i)
          rw [hm_eq, ih (fun s hs ↦ hstepsV s (List.mem_cons_of_mem _ hs))]
      apply List.ext_getElem
      · rw [List.length_map, length_evalStepsIdx, hperm.length_eq]
      · intro idx hi1 hi2
        have hi : idx < x.graph.distinctVertices.length := by
          rwa [List.length_map, length_evalStepsIdx] at hi1
        rw [List.getElem_map]
        have hev := evalStepsIdx_getElem x.graph (p.map (stepOfMatching x.graph)) hstepsV
          (List.range x.graph.distinctVertices.length) (List.length_range)
          (fun y hy ↦ List.mem_range.mp hy) ⟨idx, hi⟩
        have hrange_i : (List.range x.graph.distinctVertices.length).getD idx 0 = idx := by
          rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_range]
        have hsub := congrArg Subtype.val hev
        rw [x.graph.vertexEquiv_apply] at hsub
        simp only [hprot_eq, hp_perm, hrange_i] at hsub
        have hrhs := permToEquiv_vertexEquiv hperm ⟨idx, hi⟩
        rw [List.getD_eq_getElem _ _ hi2] at hrhs
        have hget_eval : (evalStepsIdx x.graph.distinctVertices.length
            (p.map (stepOfMatching x.graph))).getD idx 0 =
            (evalStepsIdx x.graph.distinctVertices.length
              (p.map (stepOfMatching x.graph)))[idx]'(by rw [length_evalStepsIdx]; exact hi) :=
          List.getD_eq_getElem _ _ (by rw [length_evalStepsIdx]; exact hi)
        change x.graph.distinctVertices.getD
            ((evalStepsIdx x.graph.distinctVertices.length
              (p.map (stepOfMatching x.graph)))[idx]'(by rw [length_evalStepsIdx]; exact hi)) 0 =
            x.perm[idx]
        rw [← hget_eval]
        exact hsub.trans hrhs
  · have hG_le : x.graph.distinctVertices.length ≤ (encRoutingInstance x).length :=
      x.graph.length_distinctVertices_le.trans
        (length_le_encPair_left encGraph (encPair (encList encNat) encNat)
          (x.graph, x.perm, x.k))
    have hlenW := length_encRoutingWitness_protocol_le x.graph p
    set n := x.graph.distinctVertices.length
    set N := (encRoutingInstance x).length
    have h1 : p.length ≤ 2 * N ^ 2 := hp_card_le.trans (by nlinarith)
    have h2 : 2 * (n * (6 * n + 3)) + 1 ≤ 2 * (N * (6 * N + 3)) + 1 := by nlinarith
    exact hlenW.trans (Nat.mul_le_mul h1 h2)

/-- `RoutingDecision` belongs to `Cslib.Complexity.NP encRoutingInstance`. -/
theorem routingDecision_mem_NP :
    RoutingDecision ∈ NP encRoutingInstance := by
  let p : Polynomial ℕ :=
    2 * Polynomial.X ^ 2 * (2 * (Polynomial.X * (6 * Polynomial.X + 3)) + 1)
  refine mem_NP_of_check routingWitnessDecoder computableInPolyTime_checkRoutingWitness
    checkRoutingWitness_sound (p := p) fun x hx ↦ ?_
  obtain ⟨steps, hok, hlen⟩ := checkRoutingWitness_complete x hx
  refine ⟨steps, hok, ?_⟩
  simpa [p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one] using hlen

/-- For any fixed `k ≥ 3`, `RoutingDecisionFixed k` reduces in polynomial time to
`RoutingDecision`. -/
theorem polyTimeReducible_routingDecisionFixed_routingDecision {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeReducible encRoutingFixedInstance encRoutingInstance
      (RoutingDecisionFixed k) RoutingDecision := by
  refine ⟨fun x ↦ ⟨x.graph, x.perm, k⟩, by fun_prop, fun x ↦ ?_⟩
  simp only [RoutingDecisionFixed, RoutingDecision, Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦
    exists_congr fun _ ↦ ⟨fun h ↦ ⟨hk, h⟩, fun h ↦ h.2⟩

/-- For any fixed `k ≥ 3`, `RoutingDecisionFixed k` belongs to
`Cslib.Complexity.NP encRoutingFixedInstance`. -/
theorem routingDecisionFixed_mem_NP {k : ℕ} (hk : 3 ≤ k) :
    RoutingDecisionFixed k ∈ NP encRoutingFixedInstance :=
  (polyTimeReducible_routingDecisionFixed_routingDecision hk).mem_NP routingDecision_mem_NP

end Papers.arxiv_2402_02403

