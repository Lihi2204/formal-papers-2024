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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2402_02403.Involution

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Routing via Matchings and the Bottleneck Lemma

This module formalizes routing via matchings (Section 2, Eq. `eq:rt`) and the Bottleneck Lemma
(Section 3.1, Lemma `lem:bottleneck`) of arXiv:2402.02403:

* `MatchingStep G` models one round of pebble routing along a matching of `G`, proved equivalent
  to Mathlib's `SimpleGraph.Subgraph.IsMatching` (`MatchingStep.equivSubgraphMatching`).
* `RoutingProtocol G` models multi-round routing protocols, yielding `routingDist G π` (`rt(G, π)`)
  and `routingNumber G` (`rt(G)`).
* **Lemma 3 (`lem:bottleneck`)**: `bottleneck_half_bound`, `bottleneck_bound`, and
  `bottleneck_real_bound` establish `2 * |V₁| ≤ 3 * rt(G) * |V₂|` whenever `N(u) ⊆ V₂` for all
  `u ∈ V₁`.
-/

public section

namespace Papers.arxiv_2402_02403

open SimpleGraph Finset

/-! ### Matching Steps and Routing Protocols (Eq. `eq:rt`) -/

/-- One round of pebble routing on a graph `G`: a matching of `G` encoded as its swap involution
`perm`, swapping the two endpoints of each matched edge and fixing unmatched vertices. -/
@[ext]
structure MatchingStep {V : Type*} (G : SimpleGraph V) where
  /-- The permutation induced by swapping pebbles along the matching. -/
  perm : Equiv.Perm V
  /-- Every matching swap is an involution. -/
  mul_self : perm * perm = 1
  /-- Every moved vertex swaps along an edge of `G`. -/
  adj_of_ne : ∀ v, perm v ≠ v → G.Adj v (perm v)

namespace MatchingStep

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The permutation of a matching step is an involution. -/
theorem isInvolution (m : MatchingStep G) : IsInvolution m.perm :=
  isInvolution_iff_mul_self.mpr m.mul_self

/-- Applying a matching step twice returns every vertex to itself. -/
@[simp]
theorem perm_perm (m : MatchingStep G) (v : V) : m.perm (m.perm v) = v :=
  isInvolution_iff.mp m.isInvolution v

/-- Every matching step is its own inverse. -/
@[simp]
theorem perm_inv (m : MatchingStep G) : m.perm⁻¹ = m.perm :=
  m.isInvolution.inv_eq

/-- The empty matching (identity step). -/
def id (G : SimpleGraph V) : MatchingStep G where
  perm := 1
  mul_self := mul_one 1
  adj_of_ne _ h := absurd rfl h

/-- The identity step realizes the identity permutation. -/
@[simp]
theorem id_perm : (MatchingStep.id G).perm = 1 := by rfl

/-- A single-edge matching swapping two adjacent vertices `u` and `v`. -/
noncomputable def swap {u v : V} (h : G.Adj u v) : MatchingStep G := by
  classical
  exact
    { perm := Equiv.swap u v
      mul_self := by ext x; simp
      adj_of_ne := fun x hx ↦ by
        by_cases hxu : x = u
        · subst hxu; simpa using h
        · by_cases hxv : x = v
          · subst hxv; simpa using h.symm
          · exfalso; exact hx (Equiv.swap_apply_of_ne_of_ne hxu hxv) }

/-- A single-edge swap step realizes `Equiv.swap u v`. -/
@[simp]
theorem swap_perm [DecidableEq V] {u v : V} (h : G.Adj u v) :
    (MatchingStep.swap h).perm = Equiv.swap u v := by
  ext x
  simp only [swap]
  by_cases hxu : x = u
  · subst hxu; simp
  · by_cases hxv : x = v
    · subst hxv; simp
    · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
      exact @Equiv.swap_apply_of_ne_of_ne _ (Classical.decEq V) u v x hxu hxv

/-- Transport a matching step along a graph inclusion `G ≤ G'`. -/
def ofLE {G' : SimpleGraph V} (h : G ≤ G') (m : MatchingStep G) : MatchingStep G' where
  perm := m.perm
  mul_self := m.mul_self
  adj_of_ne v hv := h (m.adj_of_ne v hv)

/-- Transport along `G ≤ G'` preserves the permutation. -/
@[simp]
theorem ofLE_perm {G' : SimpleGraph V} (h : G ≤ G') (m : MatchingStep G) :
    (m.ofLE h).perm = m.perm := by rfl

/-- Transport a matching step along a graph isomorphism `e : G ≃g H`. -/
def mapIso (e : G ≃g H) (m : MatchingStep G) : MatchingStep H where
  perm := e.toEquiv.permCongr m.perm
  mul_self := isInvolution_iff_mul_self.mp (m.isInvolution.conj e.toEquiv)
  adj_of_ne w hw := by
    have hv : m.perm (e.symm w) ≠ e.symm w := fun h ↦ hw (by
      change e (m.perm (e.symm w)) = w
      rw [h, e.apply_symm_apply])
    have hadj := m.adj_of_ne (e.symm w) hv
    have hmap : H.Adj (e (e.symm w)) (e (m.perm (e.symm w))) := e.map_rel_iff.mpr hadj
    rwa [e.apply_symm_apply] at hmap

/-- Transport along a graph isomorphism conjugates the permutation. -/
@[simp]
theorem mapIso_perm (e : G ≃g H) (m : MatchingStep G) :
    (m.mapIso e).perm = e.toEquiv.permCongr m.perm := by rfl

/-- Lift a matching step on an induced subgraph `G.induce S` to `G`, fixing vertices outside `S`. -/
noncomputable def liftInduce {S : Set V} (m : MatchingStep (G.induce S)) : MatchingStep G where
  perm :=
    { toFun := fun v ↦ by
        classical
        exact if hv : v ∈ S then (m.perm ⟨v, hv⟩ : V) else v
      invFun := fun v ↦ by
        classical
        exact if hv : v ∈ S then (m.perm ⟨v, hv⟩ : V) else v
      left_inv := fun v ↦ by
        classical
        by_cases hv : v ∈ S
        · simp [hv, (m.perm ⟨v, hv⟩).2]
        · simp [hv]
      right_inv := fun v ↦ by
        classical
        by_cases hv : v ∈ S
        · simp [hv, (m.perm ⟨v, hv⟩).2]
        · simp [hv] }
  mul_self := by
    classical
    ext v
    by_cases hv : v ∈ S
    · simp [Equiv.Perm.mul_apply, hv, (m.perm ⟨v, hv⟩).2]
    · simp [Equiv.Perm.mul_apply, hv]
  adj_of_ne := by
    classical
    intro v hv
    by_cases hS : v ∈ S
    · simp only [Equiv.coe_fn_mk, hS, dite_true] at hv ⊢
      have hne : m.perm ⟨v, hS⟩ ≠ ⟨v, hS⟩ := fun h ↦ hv (congrArg Subtype.val h)
      exact m.adj_of_ne ⟨v, hS⟩ hne
    · simp [hS] at hv

/-- On `v ∈ S`, `liftInduce` agrees with the induced-subgraph matching step. -/
theorem liftInduce_apply_mem {S : Set V} (m : MatchingStep (G.induce S)) {v : V} (hv : v ∈ S) :
    (m.liftInduce).perm v = (m.perm ⟨v, hv⟩ : V) := by
  classical
  simp [liftInduce, hv]

/-- Outside `S`, `liftInduce` fixes every vertex. -/
theorem liftInduce_apply_notMem {S : Set V} (m : MatchingStep (G.induce S)) {v : V} (hv : v ∉ S) :
    (m.liftInduce).perm v = v := by
  classical
  simp [liftInduce, hv]

/-- The support of a matching step: vertices actively swapped in this round. -/
def support (m : MatchingStep G) : Set V :=
  {v | m.perm v ≠ v}

/-- The support of `liftInduce` is contained in `S`. -/
theorem liftInduce_support_subset {S : Set V} (m : MatchingStep (G.induce S)) :
    m.liftInduce.support ⊆ S := by
  intro v hv
  by_contra hnot
  exact hv (m.liftInduce_apply_notMem hnot)

/-- Combine two matching steps with disjoint supports into a single parallel matching step. -/
def merge (m₁ m₂ : MatchingStep G) (hdisj : Disjoint m₁.support m₂.support) :
    MatchingStep G where
  perm := m₁.perm * m₂.perm
  mul_self := by
    have hcomm : m₁.perm * m₂.perm = m₂.perm * m₁.perm := by
      ext v
      simp only [Equiv.Perm.mul_apply]
      by_cases h1 : m₁.perm v = v
      · by_cases h2 : m₂.perm v = v
        · simp [h1, h2]
        · have h2v : m₂.perm v ∈ m₂.support := by
            change m₂.perm (m₂.perm v) ≠ m₂.perm v
            rw [m₂.perm_perm]; exact Ne.symm h2
          have hm1 : m₁.perm (m₂.perm v) = m₂.perm v := by
            by_contra hc
            exact Set.disjoint_left.mp hdisj hc h2v
          rw [h1, hm1]
      · have hv1 : v ∈ m₁.support := h1
        have h1v : m₁.perm v ∈ m₁.support := by
          change m₁.perm (m₁.perm v) ≠ m₁.perm v
          rw [m₁.perm_perm]; exact Ne.symm h1
        have hm2v : m₂.perm v = v := by
          by_contra hc
          exact Set.disjoint_left.mp hdisj hv1 hc
        have hm2_1v : m₂.perm (m₁.perm v) = m₁.perm v := by
          by_contra hc
          exact Set.disjoint_left.mp hdisj h1v hc
        rw [hm2v, hm2_1v]
    calc (m₁.perm * m₂.perm) * (m₁.perm * m₂.perm)
        = m₁.perm * (m₂.perm * m₁.perm) * m₂.perm := by group
      _ = m₁.perm * (m₁.perm * m₂.perm) * m₂.perm := by rw [← hcomm]
      _ = (m₁.perm * m₁.perm) * (m₂.perm * m₂.perm) := by group
      _ = 1 := by rw [m₁.mul_self, m₂.mul_self, mul_one]
  adj_of_ne v hv := by
    simp only [Equiv.Perm.mul_apply] at hv ⊢
    by_cases h2 : m₂.perm v = v
    · rw [h2] at hv ⊢
      exact m₁.adj_of_ne v hv
    · have h2v : m₂.perm v ∈ m₂.support := by
        change m₂.perm (m₂.perm v) ≠ m₂.perm v
        rw [m₂.perm_perm]; exact Ne.symm h2
      have hm1 : m₁.perm (m₂.perm v) = m₂.perm v := by
        by_contra hc
        exact Set.disjoint_left.mp hdisj hc h2v
      rw [hm1]
      exact m₂.adj_of_ne v h2

/-- Merging two disjoint-support steps multiplies their permutations. -/
@[simp]
theorem merge_perm (m₁ m₂ : MatchingStep G) (hdisj : Disjoint m₁.support m₂.support) :
    (m₁.merge m₂ hdisj).perm = m₁.perm * m₂.perm := by rfl

/-- The support of a merged step lies in the union of the two supports. -/
theorem merge_support_subset (m₁ m₂ : MatchingStep G) (hdisj : Disjoint m₁.support m₂.support) :
    (m₁.merge m₂ hdisj).support ⊆ m₁.support ∪ m₂.support := by
  intro v hv
  by_contra h
  simp only [Set.mem_union, support, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hv (by simp [merge, Equiv.Perm.mul_apply, h.1, h.2])

/-- Convert a `MatchingStep G` to a `G.Subgraph` whose vertices are the matched vertices. -/
def toSubgraph (m : MatchingStep G) : G.Subgraph where
  verts := m.support
  Adj u v := u ≠ v ∧ m.perm u = v
  adj_sub h := h.2 ▸ m.adj_of_ne _ (Ne.symm (h.2.symm ▸ h.1))
  edge_vert h := fun hfix ↦ h.1 (hfix.symm.trans h.2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [← h.2, m.perm_perm]⟩⟩

/-- The subgraph of a `MatchingStep G` satisfies Mathlib's `SimpleGraph.Subgraph.IsMatching`. -/
theorem toSubgraph_isMatching (m : MatchingStep G) : m.toSubgraph.IsMatching := by
  intro v hv
  refine ⟨m.perm v, ⟨Ne.symm hv, rfl⟩, fun w hw ↦ hw.2.symm⟩

/-- The vertex set of `m.toSubgraph` is `m.support`. -/
@[simp]
theorem toSubgraph_verts (m : MatchingStep G) : m.toSubgraph.verts = m.support := by rfl

/-- Membership in `m.support`: `v ∈ m.support ↔ m.perm v ≠ v`. -/
theorem mem_support_iff (m : MatchingStep G) {v : V} : v ∈ m.support ↔ m.perm v ≠ v := by rfl

/-- Exact equivalence between `MatchingStep G` and Mathlib's `SimpleGraph.Subgraph.IsMatching`. -/
noncomputable def equivSubgraphMatching :
    MatchingStep G ≃ {M : G.Subgraph // M.IsMatching} where
  toFun m := ⟨m.toSubgraph, m.toSubgraph_isMatching⟩
  invFun M :=
    { perm :=
        { toFun := fun v ↦ by
            classical
            exact if hv : v ∈ M.1.verts then (M.2 hv).choose else v
          invFun := fun v ↦ by
            classical
            exact if hv : v ∈ M.1.verts then (M.2 hv).choose else v
          left_inv := fun v ↦ by
            classical
            by_cases hv : v ∈ M.1.verts
            · have hadj : M.1.Adj v (M.2 hv).choose := (M.2 hv).choose_spec.1
              have hw : (M.2 hv).choose ∈ M.1.verts := hadj.snd_mem
              simp only [hv, hw, dite_true]
              exact ((M.2 hw).choose_spec.2 v hadj.symm).symm
            · simp [hv]
          right_inv := fun v ↦ by
            classical
            by_cases hv : v ∈ M.1.verts
            · have hadj : M.1.Adj v (M.2 hv).choose := (M.2 hv).choose_spec.1
              have hw : (M.2 hv).choose ∈ M.1.verts := hadj.snd_mem
              simp only [hv, hw, dite_true]
              exact ((M.2 hw).choose_spec.2 v hadj.symm).symm
            · simp [hv] }
      mul_self := by
        classical
        ext v
        by_cases hv : v ∈ M.1.verts
        · have hadj : M.1.Adj v (M.2 hv).choose := (M.2 hv).choose_spec.1
          have hw : (M.2 hv).choose ∈ M.1.verts := hadj.snd_mem
          simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, hv, hw, dite_true]
          exact ((M.2 hw).choose_spec.2 v hadj.symm).symm
        · simp [Equiv.Perm.mul_apply, hv]
      adj_of_ne := by
        classical
        intro v hv
        by_cases hm : v ∈ M.1.verts
        · simp only [Equiv.coe_fn_mk, hm, dite_true]
          exact M.1.adj_sub (M.2 hm).choose_spec.1
        · simp [hm] at hv }
  left_inv m := by
    classical
    ext v
    by_cases hv : v ∈ m.support
    · change (if h : v ∈ m.support then (m.toSubgraph_isMatching h).choose else v) = m.perm v
      rw [dite_eq_left hv]
      exact (m.toSubgraph_isMatching hv).choose_spec.1.2.symm
    · change (if h : v ∈ m.support then (m.toSubgraph_isMatching h).choose else v) = m.perm v
      rw [dite_eq_right hv]
      exact (not_not.mp hv).symm
  right_inv M := by
    classical
    apply Subtype.ext
    ext v w
    · simp only [toSubgraph, support, Set.mem_ofPred_eq, Equiv.coe_fn_mk]
      by_cases hv : v ∈ M.1.verts
      · simp only [hv, dite_true, iff_true]
        exact (M.1.adj_sub (M.2 hv).choose_spec.1).ne.symm
      · simp [hv]
    · simp only [toSubgraph, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨hne, heq⟩
        by_cases hv : v ∈ M.1.verts
        · simp only [hv, dite_true] at heq
          exact heq ▸ (M.2 hv).choose_spec.1
        · simp only [hv, dite_false] at heq
          exact absurd heq hne
      · intro hadj
        have hv : v ∈ M.1.verts := hadj.fst_mem
        refine ⟨(M.1.adj_sub hadj).ne, ?_⟩
        simp only [hv, dite_true]
        exact ((M.2 hv).choose_spec.2 w hadj).symm

/-- The forward direction of `equivSubgraphMatching` maps `m` to `m.toSubgraph`. -/
@[simp]
theorem equivSubgraphMatching_apply_val (m : MatchingStep G) :
    (equivSubgraphMatching m).1 = m.toSubgraph := by rfl

end MatchingStep

/-- A multi-round routing protocol on `G`: a list of matching steps applied in order from head to
tail. -/
abbrev RoutingProtocol {V : Type*} (G : SimpleGraph V) := List (MatchingStep G)

namespace RoutingProtocol

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The permutation realized by a routing protocol (first step acts first: pebble `v` moves along
each matching step in sequence). -/
def perm : RoutingProtocol G → Equiv.Perm V
  | [] => 1
  | m :: ms => perm ms * m.perm

/-- The empty protocol realizes the identity permutation. -/
@[simp]
theorem perm_nil : perm ([] : RoutingProtocol G) = 1 := by rfl

/-- Executing `m` followed by `ms` realizes `perm ms * m.perm`. -/
@[simp]
theorem perm_cons (m : MatchingStep G) (ms : RoutingProtocol G) :
    perm (m :: ms) = perm ms * m.perm := by rfl

/-- Concatenating two protocols composes their permutations. -/
@[simp]
theorem perm_append (p q : RoutingProtocol G) : perm (p ++ q) = perm q * perm p := by
  induction p with
  | nil => simp
  | cons m ms ih => simp [ih, mul_assoc]

/-- Reversing a routing protocol realizes the inverse permutation in the same number of rounds. -/
theorem perm_reverse (p : RoutingProtocol G) : perm p.reverse = (perm p)⁻¹ := by
  induction p with
  | nil => simp
  | cons m ms ih => simp [ih, mul_inv_rev]

/-- Map a routing protocol along a graph inclusion `G ≤ G'`. -/
def ofLE {G' : SimpleGraph V} (h : G ≤ G') (p : RoutingProtocol G) : RoutingProtocol G' :=
  p.map (MatchingStep.ofLE h)

/-- Lifting along `G ≤ G'` preserves protocol length. -/
@[simp]
theorem length_ofLE {G' : SimpleGraph V} (h : G ≤ G') (p : RoutingProtocol G) :
    (ofLE h p).length = p.length :=
  List.length_map _

/-- Lifting along `G ≤ G'` preserves the realized permutation. -/
@[simp]
theorem perm_ofLE {G' : SimpleGraph V} (h : G ≤ G') (p : RoutingProtocol G) :
    perm (ofLE h p) = perm p := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    change perm (MatchingStep.ofLE h m :: ofLE h ms) = perm (m :: ms)
    rw [perm_cons, perm_cons, ih, MatchingStep.ofLE_perm]

/-- Map a routing protocol along a graph isomorphism `e : G ≃g H`. -/
def mapIso (e : G ≃g H) (p : RoutingProtocol G) : RoutingProtocol H :=
  p.map (MatchingStep.mapIso e)

/-- Transport along a graph isomorphism preserves protocol length. -/
@[simp]
theorem length_mapIso (e : G ≃g H) (p : RoutingProtocol G) :
    (mapIso e p).length = p.length :=
  List.length_map _

/-- Transport along a graph isomorphism conjugates the realized permutation. -/
@[simp]
theorem perm_mapIso (e : G ≃g H) (p : RoutingProtocol G) :
    perm (mapIso e p) = e.toEquiv.permCongr (perm p) := by
  induction p with
  | nil =>
    ext w
    simp [mapIso]
  | cons m ms ih =>
    change perm (MatchingStep.mapIso e m :: mapIso e ms) =
      e.toEquiv.permCongr (perm (m :: ms))
    rw [perm_cons, perm_cons, ih, MatchingStep.mapIso_perm]
    ext w
    simp [Equiv.Perm.mul_apply]

/-- Lift a routing protocol from an induced subgraph `G.induce S` to `G`. -/
noncomputable def liftInduce {S : Set V} (p : RoutingProtocol (G.induce S)) :
    RoutingProtocol G :=
  p.map MatchingStep.liftInduce

/-- Lifting from an induced subgraph preserves protocol length. -/
@[simp]
theorem length_liftInduce {S : Set V} (p : RoutingProtocol (G.induce S)) :
    (liftInduce p).length = p.length :=
  List.length_map _

/-- Every step of a lifted protocol has support inside `S`. -/
theorem support_liftInduce {S : Set V} (p : RoutingProtocol (G.induce S)) :
    ∀ m ∈ liftInduce p, m.support ⊆ S := by
  intro m hm
  rcases List.mem_map.mp hm with ⟨m', _, rfl⟩
  exact m'.liftInduce_support_subset

/-- On `v ∈ S`, a lifted protocol acts identically to the induced-subgraph protocol. -/
theorem perm_liftInduce_apply_mem {S : Set V} (p : RoutingProtocol (G.induce S))
    {v : V} (hv : v ∈ S) :
    perm (liftInduce p) v = ((perm p) ⟨v, hv⟩ : V) := by
  induction p generalizing v with
  | nil => rfl
  | cons m ms ih =>
    simp only [liftInduce, List.map_cons, perm_cons, Equiv.Perm.mul_apply]
    rw [MatchingStep.liftInduce_apply_mem m hv]
    exact ih (m.perm ⟨v, hv⟩).2

/-- Outside `S`, a lifted protocol fixes every vertex. -/
theorem perm_liftInduce_apply_notMem {S : Set V} (p : RoutingProtocol (G.induce S))
    {v : V} (hv : v ∉ S) :
    perm (liftInduce p) v = v := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    simp only [liftInduce, List.map_cons, perm_cons, Equiv.Perm.mul_apply]
    rw [MatchingStep.liftInduce_apply_notMem m hv]
    exact ih

/-- Pad a routing protocol with identity steps to reach length `d`. -/
def pad (p : RoutingProtocol G) (d : ℕ) : RoutingProtocol G :=
  p ++ List.replicate (d - p.length) (MatchingStep.id G)

/-- Padding a protocol of length `≤ d` gives a protocol of exact length `d`. -/
theorem length_pad {p : RoutingProtocol G} {d : ℕ} (h : p.length ≤ d) :
    (pad p d).length = d := by
  simp [pad, Nat.add_sub_of_le h]

/-- Padding with identity steps leaves the realized permutation unchanged. -/
theorem perm_pad (p : RoutingProtocol G) (d : ℕ) : perm (pad p d) = perm p := by
  have hrep : ∀ k, perm (List.replicate k (MatchingStep.id G)) = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  simp [pad, hrep]

/-- Merge two routing protocols whose steps live on disjoint vertex sets `S₁, S₂` into a single
parallel protocol of length `max p₁.length p₂.length`. -/
def mergeDisjoint {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂) :
    (p₁ : RoutingProtocol G) → (p₂ : RoutingProtocol G) →
    (∀ m ∈ p₁, m.support ⊆ S₁) → (∀ m ∈ p₂, m.support ⊆ S₂) →
    RoutingProtocol G
  | [], p₂, _, _ => p₂
  | p₁, [], _, _ => p₁
  | m₁ :: ms₁, m₂ :: ms₂, h₁, h₂ =>
    m₁.merge m₂ (hdisj.mono (h₁ m₁ List.mem_cons_self) (h₂ m₂ List.mem_cons_self)) ::
      mergeDisjoint hdisj ms₁ ms₂
        (fun m hm ↦ h₁ m (List.mem_cons_of_mem _ hm))
        (fun m hm ↦ h₂ m (List.mem_cons_of_mem _ hm))

/-- The length of two disjoint-support protocols run in parallel is `max p₁.length p₂.length`. -/
theorem length_mergeDisjoint {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂)
    (p₁ p₂ : RoutingProtocol G) (h₁ : ∀ m ∈ p₁, m.support ⊆ S₁)
    (h₂ : ∀ m ∈ p₂, m.support ⊆ S₂) :
    (mergeDisjoint hdisj p₁ p₂ h₁ h₂).length = max p₁.length p₂.length := by
  induction p₁ generalizing p₂ with
  | nil => simp [mergeDisjoint]
  | cons m₁ ms₁ ih =>
    cases p₂ with
    | nil => simp [mergeDisjoint]
    | cons m₂ ms₂ =>
      simp [mergeDisjoint, ih, Nat.succ_max_succ]

/-- Every step of `mergeDisjoint` has support inside `S₁ ∪ S₂`. -/
theorem support_mergeDisjoint {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂)
    (p₁ p₂ : RoutingProtocol G) (h₁ : ∀ m ∈ p₁, m.support ⊆ S₁)
    (h₂ : ∀ m ∈ p₂, m.support ⊆ S₂) :
    ∀ m ∈ mergeDisjoint hdisj p₁ p₂ h₁ h₂, m.support ⊆ S₁ ∪ S₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
    intro m hm
    exact (h₂ m hm).trans Set.subset_union_right
  | cons m₁ ms₁ ih =>
    cases p₂ with
    | nil =>
      intro m hm
      exact (h₁ m hm).trans Set.subset_union_left
    | cons m₂ ms₂ =>
      intro m hm
      rcases List.mem_cons.mp hm with rfl | htail
      · exact (MatchingStep.merge_support_subset _ _ _).trans
          (Set.union_subset_union (h₁ m₁ List.mem_cons_self) (h₂ m₂ List.mem_cons_self))
      · exact ih ms₂ _ _ m htail

private theorem perm_comm_of_disjoint_support {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂)
    {p₁ p₂ : Equiv.Perm V}
    (h₁ : ∀ v, p₁ v ≠ v → v ∈ S₁) (h₂ : ∀ v, p₂ v ≠ v → v ∈ S₂) :
    p₁ * p₂ = p₂ * p₁ := by
  ext v
  simp only [Equiv.Perm.mul_apply]
  by_cases hv1 : p₁ v = v
  · by_cases hv2 : p₂ v = v
    · simp [hv1, hv2]
    · have h2v : p₂ v ∈ S₂ := by
        apply h₂
        intro hc
        exact hv2 (p₂.injective hc)
      have h12 : p₁ (p₂ v) = p₂ v := by
        by_contra hc
        exact Set.disjoint_left.mp hdisj (h₁ _ hc) h2v
      rw [hv1, h12]
  · have h1v : p₁ v ∈ S₁ := by
      apply h₁
      intro hc
      exact hv1 (p₁.injective hc)
    have h2v : p₂ v = v := by
      by_contra hc
      exact Set.disjoint_left.mp hdisj (h₁ _ hv1) (h₂ _ hc)
    have h21 : p₂ (p₁ v) = p₁ v := by
      by_contra hc
      exact Set.disjoint_left.mp hdisj h1v (h₂ _ hc)
    rw [h2v, h21]

private theorem perm_support_subset_of_steps {S : Set V} (p : RoutingProtocol G)
    (h : ∀ m ∈ p, m.support ⊆ S) : ∀ v, perm p v ≠ v → v ∈ S := by
  induction p with
  | nil => intro v hv; exact absurd rfl hv
  | cons m ms ih =>
    intro v hv
    by_cases hmv : m.perm v = v
    · simp only [perm_cons, Equiv.Perm.mul_apply, hmv] at hv
      exact ih (fun m' hm' ↦ h m' (List.mem_cons_of_mem _ hm')) v hv
    · exact h m List.mem_cons_self hmv

/-- Running two disjoint-support protocols in parallel multiplies their permutations. -/
theorem perm_mergeDisjoint {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂)
    (p₁ p₂ : RoutingProtocol G) (h₁ : ∀ m ∈ p₁, m.support ⊆ S₁)
    (h₂ : ∀ m ∈ p₂, m.support ⊆ S₂) :
    perm (mergeDisjoint hdisj p₁ p₂ h₁ h₂) = perm p₁ * perm p₂ := by
  induction p₁ generalizing p₂ with
  | nil => simp [mergeDisjoint]
  | cons m₁ ms₁ ih =>
    cases p₂ with
    | nil => simp [mergeDisjoint]
    | cons m₂ ms₂ =>
      simp only [mergeDisjoint, perm_cons, MatchingStep.merge_perm]
      rw [ih ms₂ (fun m hm ↦ h₁ m (List.mem_cons_of_mem _ hm))
        (fun m hm ↦ h₂ m (List.mem_cons_of_mem _ hm))]
      have hcomm : perm ms₂ * m₁.perm = m₁.perm * perm ms₂ :=
        perm_comm_of_disjoint_support hdisj.symm
          (perm_support_subset_of_steps ms₂ (fun m hm ↦ h₂ m (List.mem_cons_of_mem _ hm)))
          (fun v hv ↦ h₁ m₁ List.mem_cons_self hv)
      calc perm ms₁ * perm ms₂ * (m₁.perm * m₂.perm)
          = perm ms₁ * (perm ms₂ * m₁.perm) * m₂.perm := by group
        _ = perm ms₁ * (m₁.perm * perm ms₂) * m₂.perm := by rw [hcomm]
        _ = (perm ms₁ * m₁.perm) * (perm ms₂ * m₂.perm) := by group

/-- Swap the two endpoints of a simple path `w` in `G` while fixing all other vertices, in at most
`2 * w.length` rounds. -/
theorem exists_swap_of_isPath [DecidableEq V] {u v : V} (w : G.Walk u v) (hw : w.IsPath) :
    ∃ p : RoutingProtocol G, perm p = Equiv.swap u v ∧ p.length ≤ 2 * w.length := by
  induction w with
  | nil =>
    exact ⟨[], by ext x; simp, by simp⟩
  | @cons a b c hab w' ih =>
    have hw' : w'.IsPath := hw.of_cons
    have ha_notMem : a ∉ w'.support := (SimpleGraph.Walk.cons_isPath_iff hab w').mp hw |>.2
    obtain ⟨p', hp', hlen'⟩ := ih hw'
    by_cases hbc : b = c
    · subst hbc
      refine ⟨[MatchingStep.swap hab], by simp, by simp; omega⟩
    · have hac : a ≠ c := fun h ↦ ha_notMem (h ▸ SimpleGraph.Walk.end_mem_support w')
      have hab_ne : a ≠ b := hab.ne
      refine ⟨[MatchingStep.swap hab] ++ p' ++ [MatchingStep.swap hab], ?_, ?_⟩
      · simp only [perm_append, perm_cons, perm_nil, one_mul, MatchingStep.swap_perm, hp']
        ext x
        simp only [Equiv.Perm.mul_apply]
        by_cases hxa : x = a
        · subst hxa
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hac.symm (Ne.symm hbc), Equiv.swap_apply_left]
        · by_cases hxc : x = c
          · subst hxc
            rw [Equiv.swap_apply_of_ne_of_ne hac.symm (Ne.symm hbc), Equiv.swap_apply_right,
              Equiv.swap_apply_right, Equiv.swap_apply_right]
          · by_cases hxb : x = b
            · subst hxb
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab_ne hac,
                Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab_ne.symm hbc]
            · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxb hxc,
                Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxc]
      · simp only [List.length_append, List.length_singleton, SimpleGraph.Walk.length_cons]
        omega

/-- Every permutation on a finite connected graph is realizable in at most `2 * n ^ 2` rounds. -/
theorem exists_of_connected [Fintype V] (hG : G.Connected) (π : Equiv.Perm V) :
    ∃ p : RoutingProtocol G, perm p = π ∧ p.length ≤ 2 * Fintype.card V * Fintype.card V := by
  classical
  suffices ∀ (k : ℕ) (σ : Equiv.Perm V), (Finset.univ.filter fun v ↦ σ v ≠ v).card ≤ k →
      ∃ p : RoutingProtocol G, perm p = σ ∧ p.length ≤ 2 * Fintype.card V * k by
    exact this (Fintype.card V) π (Finset.card_le_univ _)
  intro k
  induction k with
  | zero =>
    intro σ hσ
    have h1 : σ = 1 := by
      ext v
      by_contra hv
      have hmem : v ∈ Finset.univ.filter fun u ↦ σ u ≠ u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      have hpos : 0 < (Finset.univ.filter fun u ↦ σ u ≠ u).card := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    exact ⟨[], by simp [h1], by simp⟩
  | succ k ih =>
    intro σ hσ
    by_cases h1 : σ = 1
    · exact ⟨[], by simp [h1], Nat.zero_le _⟩
    · have hex : ∃ v, σ v ≠ v := by
        by_contra h
        push Not at h
        exact h1 (Equiv.ext h)
      obtain ⟨v, hv⟩ := hex
      set σ' : Equiv.Perm V := Equiv.swap v (σ v) * σ
      have hsub : (Finset.univ.filter fun u ↦ σ' u ≠ u) ⊆
          (Finset.univ.filter fun u ↦ σ u ≠ u).erase v := by
        intro u hu
        have hu' : σ' u ≠ u := (Finset.mem_filter.mp hu).2
        have huv : u ≠ v := by
          intro h
          subst h
          apply hu'
          simp [σ']
        refine Finset.mem_erase.mpr ⟨huv, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
        intro hfix
        apply hu'
        simp only [σ', Equiv.Perm.mul_apply, hfix]
        have hu_sv : u ≠ σ v := fun h ↦ hv (σ.injective (by rw [← h, hfix]))
        exact Equiv.swap_apply_of_ne_of_ne huv hu_sv
      have hcard' : (Finset.univ.filter fun u ↦ σ' u ≠ u).card ≤ k := by
        have hmemv : v ∈ Finset.univ.filter fun u ↦ σ u ≠ u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have herase := Finset.card_erase_of_mem hmemv
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨p', hp', hlen'⟩ := ih σ' hcard'
      obtain ⟨w⟩ := hG v (σ v)
      let pth := w.toPath
      obtain ⟨ps, hps, hlens⟩ := exists_swap_of_isPath pth.1 pth.2
      have hwl : pth.1.length ≤ Fintype.card V := by
        have hnodup := pth.2.support_nodup
        have hlen_sup : pth.1.support.length ≤ Fintype.card V :=
          hnodup.length_le_card
        rw [SimpleGraph.Walk.length_support] at hlen_sup
        omega
      refine ⟨p' ++ ps, ?_, ?_⟩
      · rw [perm_append, hps, hp']
        ext x
        simp [σ']
      · rw [List.length_append]
        calc p'.length + ps.length
            ≤ 2 * Fintype.card V * k + 2 * pth.1.length := Nat.add_le_add hlen' hlens
          _ ≤ 2 * Fintype.card V * k + 2 * Fintype.card V := by omega
          _ = 2 * Fintype.card V * (k + 1) := by ring

/-- Every routing step changes graph distance from a vertex's starting position by at most 1. -/
theorem dist_perm_le_length (p : RoutingProtocol G) (v : V) :
    G.edist v (perm p v) ≤ p.length := by
  induction p generalizing v with
  | nil => simp
  | cons m ms ih =>
    simp only [perm_cons, Equiv.Perm.mul_apply, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hstep : G.edist v (m.perm v) ≤ 1 := by
      by_cases h : m.perm v = v
      · simp [h]
      · exact (G.edist_le (SimpleGraph.Walk.cons (m.adj_of_ne v h) .nil)).trans (by simp)
    calc G.edist v (perm ms (m.perm v))
        ≤ G.edist v (m.perm v) + G.edist (m.perm v) (perm ms (m.perm v)) := G.edist_triangle
      _ ≤ 1 + ms.length := add_le_add hstep (ih (m.perm v))
      _ = ms.length + 1 := add_comm _ _

end RoutingProtocol

/-! ### Routing Distance `rt(G, π)` and Routing Number `rt(G)` (Eq. `eq:rt`) -/

/-- The routing distance `rt(G, π)`: the minimum number of matching rounds on `G` required to
realize the permutation `π`. -/
noncomputable def routingDist {V : Type*} (G : SimpleGraph V) (π : Equiv.Perm V) : ℕ :=
  sInf {d : ℕ | ∃ p : RoutingProtocol G, p.length = d ∧ RoutingProtocol.perm p = π}

/-- The routing number `rt(G) = max_{π ∈ S_V} rt(G, π)` (Eq. `eq:rt`). -/
noncomputable def routingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup (Set.range (routingDist G))

section RoutingAPI

variable {V W : Type*} {G G' : SimpleGraph V} {H : SimpleGraph W}

/-- Any routing protocol realizing `π` upper-bounds `routingDist G π`. -/
theorem routingDist_le_of_protocol {π : Equiv.Perm V} (p : RoutingProtocol G)
    (hp : RoutingProtocol.perm p = π) :
    routingDist G π ≤ p.length :=
  Nat.sInf_le ⟨p, rfl, hp⟩

/-- If no routing protocol on `G` realizes `π`, then the default `sInf` value `routingDist G π` is
`0`. -/
theorem routingDist_eq_zero_of_not_realizable {π : Equiv.Perm V}
    (h : ¬∃ p : RoutingProtocol G, RoutingProtocol.perm p = π) :
    routingDist G π = 0 := by
  have hempty :
      {d : ℕ | ∃ p : RoutingProtocol G, p.length = d ∧ RoutingProtocol.perm p = π} = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro p _ hp
    exact h ⟨p, hp⟩
  rw [routingDist, hempty, Nat.sInf_empty]

/-- Whenever `π` is realizable on `G`, some routing protocol attains `routingDist G π`. -/
theorem exists_protocol_eq_routingDist {π : Equiv.Perm V}
    (h : ∃ p : RoutingProtocol G, RoutingProtocol.perm p = π) :
    ∃ p : RoutingProtocol G, p.length = routingDist G π ∧ RoutingProtocol.perm p = π := by
  obtain ⟨p, hp⟩ := h
  have hne :
      {d : ℕ | ∃ p : RoutingProtocol G, p.length = d ∧ RoutingProtocol.perm p = π}.Nonempty :=
    ⟨p.length, p, rfl, hp⟩
  exact Nat.sInf_mem hne

/-- On a finite connected graph, every permutation admits an optimal routing protocol. -/
theorem exists_protocol_eq_routingDist_of_connected [Finite V] (hG : G.Connected)
    (π : Equiv.Perm V) :
    ∃ p : RoutingProtocol G, p.length = routingDist G π ∧ RoutingProtocol.perm p = π := by
  let _ := Fintype.ofFinite V
  exact exists_protocol_eq_routingDist <|
    let ⟨p, hp, _⟩ := RoutingProtocol.exists_of_connected hG π
    ⟨p, hp⟩

/-- Routing the identity permutation takes `0` rounds. -/
@[simp]
theorem routingDist_one (G : SimpleGraph V) : routingDist G 1 = 0 :=
  Nat.eq_zero_of_le_zero (routingDist_le_of_protocol ([] : RoutingProtocol G) rfl)

/-- Routing `π⁻¹` requires the same number of rounds as routing `π`. -/
theorem routingDist_inv {π : Equiv.Perm V}
    (h : ∃ p : RoutingProtocol G, RoutingProtocol.perm p = π) :
    routingDist G π⁻¹ = routingDist G π := by
  have hinv : ∃ p : RoutingProtocol G, RoutingProtocol.perm p = π⁻¹ := by
    obtain ⟨p, hp⟩ := h
    exact ⟨p.reverse, by rw [RoutingProtocol.perm_reverse, hp]⟩
  apply le_antisymm
  · obtain ⟨p, hlen, hp⟩ := exists_protocol_eq_routingDist h
    calc routingDist G π⁻¹ ≤ p.reverse.length :=
          routingDist_le_of_protocol p.reverse (by rw [RoutingProtocol.perm_reverse, hp])
      _ = routingDist G π := by simp [hlen]
  · obtain ⟨p, hlen, hp⟩ := exists_protocol_eq_routingDist hinv
    calc routingDist G π ≤ p.reverse.length :=
          routingDist_le_of_protocol p.reverse (by rw [RoutingProtocol.perm_reverse, hp, inv_inv])
      _ = routingDist G π⁻¹ := by simp [hlen]

/-- Subadditivity of routing distance under composition of permutations. -/
theorem routingDist_mul_le {π₁ π₂ : Equiv.Perm V}
    (h₁ : ∃ p : RoutingProtocol G, RoutingProtocol.perm p = π₁)
    (h₂ : ∃ p : RoutingProtocol G, RoutingProtocol.perm p = π₂) :
    routingDist G (π₂ * π₁) ≤ routingDist G π₁ + routingDist G π₂ := by
  obtain ⟨p₁, hl₁, hp₁⟩ := exists_protocol_eq_routingDist h₁
  obtain ⟨p₂, hl₂, hp₂⟩ := exists_protocol_eq_routingDist h₂
  calc routingDist G (π₂ * π₁)
      ≤ (p₁ ++ p₂).length :=
        routingDist_le_of_protocol (p₁ ++ p₂) (by rw [RoutingProtocol.perm_append, hp₁, hp₂])
    _ = routingDist G π₁ + routingDist G π₂ := by simp [hl₁, hl₂]

/-- Adding edges can only decrease routing distance. -/
theorem routingDist_le_of_le (hGG' : G ≤ G') {π : Equiv.Perm V}
    (h : ∃ p : RoutingProtocol G, RoutingProtocol.perm p = π) :
    routingDist G' π ≤ routingDist G π := by
  obtain ⟨p, hlen, hp⟩ := exists_protocol_eq_routingDist h
  calc routingDist G' π ≤ (RoutingProtocol.ofLE hGG' p).length :=
        routingDist_le_of_protocol (RoutingProtocol.ofLE hGG' p) (by simp [hp])
    _ = routingDist G π := by simp [hlen]

/-- Routing distance is invariant under graph isomorphism. -/
theorem routingDist_congr (e : G ≃g H) (π : Equiv.Perm V) :
    routingDist H (e.toEquiv.permCongr π) = routingDist G π := by
  unfold routingDist
  congr 1
  ext d
  constructor
  · rintro ⟨p, hlen, hp⟩
    refine ⟨RoutingProtocol.mapIso e.symm p, by simp [hlen], ?_⟩
    rw [RoutingProtocol.perm_mapIso, hp]
    ext v
    change e.symm (e (π (e.symm (e v)))) = π v
    simp
  · rintro ⟨p, hlen, hp⟩
    exact ⟨RoutingProtocol.mapIso e p, by simp [hlen], by rw [RoutingProtocol.perm_mapIso, hp]⟩

/-- Extended graph distance lower-bounds routing distance. -/
theorem edist_le_routingDist {π : Equiv.Perm V}
    (h : ∃ p : RoutingProtocol G, RoutingProtocol.perm p = π) (v : V) :
    G.edist v (π v) ≤ routingDist G π := by
  obtain ⟨p, hlen, hp⟩ := exists_protocol_eq_routingDist h
  rw [← hlen, ← hp]
  exact RoutingProtocol.dist_perm_le_length p v

/-- Graph distance lower-bounds routing distance on connected graphs. -/
theorem dist_le_routingDist [Finite V] (hG : G.Connected) (π : Equiv.Perm V) (v : V) :
    G.dist v (π v) ≤ routingDist G π := by
  obtain ⟨p, hlen, hp⟩ := exists_protocol_eq_routingDist_of_connected hG π
  have hed : G.edist v (π v) ≤ routingDist G π := by
    rw [← hlen, ← hp]
    exact RoutingProtocol.dist_perm_le_length p v
  exact ENat.toNat_le_of_le_natCast hed

/-- Every non-identity permutation takes at least `1` routing round. -/
theorem routingDist_pos_of_ne_one {π : Equiv.Perm V}
    (h : ∃ p : RoutingProtocol G, RoutingProtocol.perm p = π) (hne : π ≠ 1) :
    0 < routingDist G π := by
  obtain ⟨p, hlen, hp⟩ := exists_protocol_eq_routingDist h
  cases p with
  | nil => exact absurd hp.symm hne
  | cons _ _ => simp [← hlen]

/-- Every permutation's routing distance is at most the graph's routing number. -/
theorem routingDist_le_routingNumber [Finite V] (G : SimpleGraph V) (π : Equiv.Perm V) :
    routingDist G π ≤ routingNumber G :=
  le_csSup (Set.finite_range (routingDist G)).bddAbove ⟨π, rfl⟩

/-- `routingNumber G ≤ k` iff every permutation can be routed in at most `k` rounds. -/
theorem routingNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    routingNumber G ≤ k ↔ ∀ π : Equiv.Perm V, routingDist G π ≤ k := by
  constructor
  · intro h π
    exact (routingDist_le_routingNumber G π).trans h
  · intro h
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨π, rfl⟩
    exact h π

/-- On a finite graph, some worst-case permutation attains `routingNumber G`. -/
theorem exists_perm_routingDist_eq_routingNumber [Finite V] (G : SimpleGraph V) :
    ∃ π : Equiv.Perm V, routingDist G π = routingNumber G := by
  have hmem := Nat.sSup_mem (Set.range_nonempty (routingDist G))
    (Set.finite_range (routingDist G)).bddAbove
  rcases hmem with ⟨π, hπ⟩
  exact ⟨π, hπ⟩

/-- Adding edges can only decrease the routing number. -/
theorem routingNumber_le_of_le [Finite V] (hGG' : G ≤ G') (hG : G.Connected) :
    routingNumber G' ≤ routingNumber G := by
  rw [routingNumber_le_iff]
  intro π
  obtain ⟨p, _, hp⟩ := exists_protocol_eq_routingDist_of_connected hG π
  exact (routingDist_le_of_le hGG' ⟨p, hp⟩).trans (routingDist_le_routingNumber G π)

/-- Routing number is invariant under graph isomorphism. -/
theorem routingNumber_congr [Finite V] [Finite W] (e : G ≃g H) :
    routingNumber H = routingNumber G := by
  apply le_antisymm
  · rw [routingNumber_le_iff]
    intro π
    have h := routingDist_congr e (e.symm.toEquiv.permCongr π)
    have hcomp : e.toEquiv.permCongr (e.symm.toEquiv.permCongr π) = π := by
      ext w
      change e (e.symm (π (e (e.symm w)))) = π w
      simp
    rw [hcomp] at h
    rw [h]
    exact routingDist_le_routingNumber G _
  · rw [routingNumber_le_iff]
    intro π
    rw [← routingDist_congr e π]
    exact routingDist_le_routingNumber H _

/-- Every connected graph on at least `2` vertices has routing number at least `1`. -/
theorem routingNumber_pos_of_connected [Fintype V] (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    1 ≤ routingNumber G := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hne : Equiv.swap u v ≠ 1 := by
    intro h
    have := DFunLike.congr_fun h u
    simp at this
    exact huv this.symm
  have hpos := routingDist_pos_of_ne_one (G := G)
    (let ⟨p, hp, _⟩ := RoutingProtocol.exists_of_connected hG (Equiv.swap u v); ⟨p, hp⟩) hne
  exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos (routingDist_le_routingNumber G _))

/-- A graph on at most `1` vertex has routing number `0`. -/
theorem routingNumber_eq_zero_of_subsingleton [Finite V] [Subsingleton V] (G : SimpleGraph V) :
    routingNumber G = 0 := by
  rw [← Nat.le_zero, routingNumber_le_iff]
  intro π
  have : π = 1 := Subsingleton.elim π 1
  simp [this]

/-- Coarse polynomial upper bound `rt(G) ≤ 2 * |V|^2` for every finite connected graph. -/
theorem routingNumber_le_two_mul_sq [Fintype V] (hG : G.Connected) :
    routingNumber G ≤ 2 * Fintype.card V * Fintype.card V := by
  rw [routingNumber_le_iff]
  intro π
  obtain ⟨p, hp, hlen⟩ := RoutingProtocol.exists_of_connected hG π
  exact (routingDist_le_of_protocol p hp).trans hlen

end RoutingAPI

/-! ### Lemma 3 (`lem:bottleneck`): Bottleneck Lower Bound on `rt(G)` -/

section Bottleneck

variable {V : Type*}

/-- Construct a permutation supported on a subset `A ⊆ S` of size `2 * (S.card / 2)` that moves
every element of `A`. -/
private theorem exists_moving_perm_subset (S : Finset V) :
    ∃ (A : Finset V) (π : Equiv.Perm V),
      A ⊆ S ∧ A.card = 2 * (S.card / 2) ∧ (∀ v ∈ A, π v ≠ v) ∧ (∀ v ∉ A, π v = v) := by
  classical
  suffices ∀ (k : ℕ) (T : Finset V), 2 * k ≤ T.card →
      ∃ (A : Finset V) (π : Equiv.Perm V),
        A ⊆ T ∧ A.card = 2 * k ∧ (∀ v ∈ A, π v ≠ v) ∧ (∀ v ∉ A, π v = v) by
    exact this (S.card / 2) S (Nat.mul_div_le S.card 2)
  intro k
  induction k with
  | zero =>
    intro T _
    refine ⟨∅, 1, Finset.empty_subset _, by simp, ?_, ?_⟩
    · intro _ h; exact nomatch h
    · intro _ _; rfl
  | succ k ih =>
    intro T hT
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega :
      0 < (T.erase a).card)
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbT : b ∈ T := (Finset.mem_erase.mp hb).2
    let T' := (T.erase a).erase b
    have hT' : 2 * k ≤ T'.card := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
    obtain ⟨A', π', hA'sub, hA'card, hA'move, hA'fix⟩ := ih T' hT'
    have ha_not : a ∉ A' := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hA'sub h)).2).1 rfl
    have hb_not : b ∉ A' := fun h ↦ (Finset.mem_erase.mp (hA'sub h)).1 rfl
    let A := insert a (insert b A')
    let π := Equiv.swap a b * π'
    refine ⟨A, π, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hbT
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hA'sub hx)).2).2
    · rw [Finset.card_insert_of_notMem (by simp [hba.symm, ha_not]),
        Finset.card_insert_of_notMem hb_not, hA'card]
      omega
    · intro v hv
      simp only [π, Equiv.Perm.mul_apply]
      rcases Finset.mem_insert.mp hv with rfl | hv
      · rw [hA'fix v ha_not, Equiv.swap_apply_left]; exact hba
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · rw [hA'fix v hb_not, Equiv.swap_apply_right]; exact hba.symm
        · have hpv_ne_a : π' v ≠ a := fun h ↦ by
            have ha_eq : π' a = a := hA'fix a ha_not
            exact ha_not ((π'.injective (h.trans ha_eq.symm)) ▸ hv)
          have hpv_ne_b : π' v ≠ b := fun h ↦ by
            have hb_eq : π' b = b := hA'fix b hb_not
            exact hb_not ((π'.injective (h.trans hb_eq.symm)) ▸ hv)
          rw [Equiv.swap_apply_of_ne_of_ne hpv_ne_a hpv_ne_b]
          exact hA'move v hv
    · intro v hv
      have hva : v ≠ a := fun h ↦ hv (h ▸ Finset.mem_insert_self _ _)
      have hvb : v ≠ b := fun h ↦ hv (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hvA' : v ∉ A' := fun h ↦ hv (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      simp only [π, Equiv.Perm.mul_apply, hA'fix v hvA', Equiv.swap_apply_of_ne_of_ne hva hvb]

/-- In a single matching round `m`, at most `|V₂|` vertices of `V₁` can be moved when every
neighbor of `V₁` lies in `V₂`. -/
private theorem card_moved_in_step_le [DecidableEq V] {G : SimpleGraph V}
    {V₁ V₂ : Finset V} (hN : ∀ u ∈ V₁, ∀ w, G.Adj u w → w ∈ V₂) (m : MatchingStep G) :
    (V₁.filter fun u ↦ m.perm u ≠ u).card ≤ V₂.card := by
  have hsub : (V₁.filter fun u ↦ m.perm u ≠ u).image m.perm ⊆ V₂ := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    rcases Finset.mem_filter.mp hu with ⟨huV₁, hmove⟩
    exact hN u huV₁ (m.perm u) (m.adj_of_ne u hmove)
  calc (V₁.filter fun u ↦ m.perm u ≠ u).card
      = ((V₁.filter fun u ↦ m.perm u ≠ u).image m.perm).card :=
        (Finset.card_image_of_injective _ m.perm.injective).symm
    _ ≤ V₂.card := Finset.card_le_card hsub

/-- Across a routing protocol `p`, at most `p.length * |V₂|` vertices of `V₁` can ever leave their
starting position when `N(u) ⊆ V₂` for all `u ∈ V₁`. -/
private theorem card_moved_in_protocol_le [DecidableEq V] {G : SimpleGraph V}
    {V₁ V₂ : Finset V} (hN : ∀ u ∈ V₁, ∀ w, G.Adj u w → w ∈ V₂) (p : RoutingProtocol G) :
    (V₁.filter fun u ↦ RoutingProtocol.perm p u ≠ u).card ≤ p.length * V₂.card := by
  induction p with
  | nil => simp
  | cons m ms ih =>
    have hsub : (V₁.filter fun u ↦ RoutingProtocol.perm (m :: ms) u ≠ u) ⊆
        (V₁.filter fun u ↦ m.perm u ≠ u) ∪ (V₁.filter fun u ↦ RoutingProtocol.perm ms u ≠ u) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huV₁, hmove⟩
      simp only [RoutingProtocol.perm_cons, Equiv.Perm.mul_apply] at hmove
      by_cases hm : m.perm u = u
      · rw [hm] at hmove
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huV₁, hmove⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huV₁, hm⟩)
    calc (V₁.filter fun u ↦ RoutingProtocol.perm (m :: ms) u ≠ u).card
        ≤ ((V₁.filter fun u ↦ m.perm u ≠ u) ∪
            (V₁.filter fun u ↦ RoutingProtocol.perm ms u ≠ u)).card :=
          Finset.card_le_card hsub
      _ ≤ (V₁.filter fun u ↦ m.perm u ≠ u).card +
            (V₁.filter fun u ↦ RoutingProtocol.perm ms u ≠ u).card :=
          Finset.card_union_le _ _
      _ ≤ V₂.card + ms.length * V₂.card :=
          Nat.add_le_add (card_moved_in_step_le hN m) ih
      _ = (m :: ms).length * V₂.card := by
          simp only [List.length_cons]
          ring

/-- **Lemma 3 (sharp integer form)** (`lem:bottleneck`): if every neighbor of `V₁` lies in `V₂`,
then `2 * ⌊|V₁| / 2⌋ ≤ rt(G) * |V₂|` (generalizing the paper's `V₁ ∩ V₂ = ∅` assumption). -/
theorem bottleneck_half_bound [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {V₁ V₂ : Finset V}
    (hN : ∀ u ∈ V₁, ∀ w, G.Adj u w → w ∈ V₂) :
    2 * (V₁.card / 2) ≤ routingNumber G * V₂.card := by
  classical
  obtain ⟨A, π, hAsub, hAcard, hAmove, _⟩ := exists_moving_perm_subset V₁
  obtain ⟨p, hlen, hp⟩ := exists_protocol_eq_routingDist_of_connected hG π
  have hsub : A ⊆ V₁.filter fun u ↦ RoutingProtocol.perm p u ≠ u := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨hAsub hu, hp.symm ▸ hAmove u hu⟩
  calc 2 * (V₁.card / 2)
      = A.card := hAcard.symm
    _ ≤ (V₁.filter fun u ↦ RoutingProtocol.perm p u ≠ u).card := Finset.card_le_card hsub
    _ ≤ p.length * V₂.card := card_moved_in_protocol_le hN p
    _ = routingDist G π * V₂.card := by rw [hlen]
    _ ≤ routingNumber G * V₂.card := Nat.mul_le_mul_right _ (routingDist_le_routingNumber G π)

/-- **Lemma 3 (integer form)** (`lem:bottleneck`): for any connected graph `G` with `|V| ≥ 2` and
`V₁, V₂ ⊆ V` with `N(u) ⊆ V₂` for all `u ∈ V₁`, we have `2 * |V₁| ≤ 3 * rt(G) * |V₂|`
(generalizing `V₁ ∩ V₂ = ∅`). -/
theorem bottleneck_bound [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {V₁ V₂ : Finset V}
    (hN : ∀ u ∈ V₁, ∀ w, G.Adj u w → w ∈ V₂) :
    2 * V₁.card ≤ 3 * routingNumber G * V₂.card := by
  have hhalf := bottleneck_half_bound hG hN
  by_cases h0 : V₁.card = 0
  · simp [h0]
  · by_cases h1 : V₁.card = 1
    · have hrt : 1 ≤ routingNumber G := routingNumber_pos_of_connected hG hcard
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < V₁.card)
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, huv⟩ := exists_ne u
      obtain ⟨w⟩ := hG u v
      cases w with
      | nil => exact absurd rfl huv
      | @cons _ b _ hub _ =>
        have hbV₂ : b ∈ V₂ := hN u hu b hub
        have hV₂ : 1 ≤ V₂.card := Finset.card_pos.mpr ⟨b, hbV₂⟩
        have hmul : 1 ≤ routingNumber G * V₂.card := Nat.mul_pos hrt hV₂
        rw [h1]
        linarith
    · have hge2 : 2 ≤ V₁.card := by omega
      have h3 : V₁.card ≤ 3 * (V₁.card / 2) := by omega
      calc 2 * V₁.card
          ≤ 2 * (3 * (V₁.card / 2)) := Nat.mul_le_mul_left 2 h3
        _ = 3 * (2 * (V₁.card / 2)) := by ring
        _ ≤ 3 * (routingNumber G * V₂.card) := Nat.mul_le_mul_left 3 hhalf
        _ = 3 * routingNumber G * V₂.card := by ring

/-- **Lemma 3 (real asymptotic form)** (`lem:bottleneck`): for any connected graph `G` with
`|V| ≥ 2` and `V₁, V₂ ⊆ V` with `V₂` nonempty and `N(u) ⊆ V₂` for all `u ∈ V₁`,
`rt(G) ≥ (2 / 3) * (|V₁| / |V₂|)` (generalizing `V₁ ∩ V₂ = ∅`). -/
theorem bottleneck_real_bound [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {V₁ V₂ : Finset V}
    (hV₂ : V₂.Nonempty) (hN : ∀ u ∈ V₁, ∀ w, G.Adj u w → w ∈ V₂) :
    (2 / 3 : ℝ) * ((V₁.card : ℝ) / (V₂.card : ℝ)) ≤ (routingNumber G : ℝ) := by
  have hnat : (2 * V₁.card : ℝ) ≤ (3 * routingNumber G * V₂.card : ℝ) := by
    exact_mod_cast bottleneck_bound hG hcard hN
  have hpos : (0 : ℝ) < (V₂.card : ℝ) := Nat.cast_pos.mpr hV₂.card_pos
  rw [mul_div_assoc', div_le_iff₀ hpos]
  linarith

end Bottleneck

end Papers.arxiv_2402_02403
