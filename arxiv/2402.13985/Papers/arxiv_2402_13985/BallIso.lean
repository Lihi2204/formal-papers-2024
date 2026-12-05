module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.MetricBall

/-!
# Universal `LOCAL` Ball Gathering and `BallIso` Bridge

This module provides the `LOCAL` ball-gathering infrastructure for Section 3 (Theorem 2,
`theorem:OnePlusEpsInLOCAL`) of arXiv:2402.13985:

* `BallView`, `ballGatherProtocol`: universal `LOCAL` protocol in which each node collects its
  closed `r`-ball (vertices, incident edges, and local inputs) in `r` synchronous rounds.
* `distPower`: the `R`-th distance power graph `G^R`.
* `BallIso`: isomorphism of closed `r`-balls preserving center, adjacency, identifiers, and local
  inputs, together with symmetry (`BallIso.symm`), distance preservation
  (`BallIso.edist_center_eq`), restriction (`BallIso.restrict`), and lifting to distance powers
  (`BallIso.distPowerIso`).
* `localProtocol_of_ballIso`: converts any `BallIso T`-invariant graph function into a `T`-round
  `LocalProtocol`.
-/

public section

namespace Papers.arxiv_2402_13985

/-- Local view accumulated by a node in `ballGatherProtocol`: its own ID, its neighbor IDs,
discovered vertex IDs, discovered incident edges (as pairs of IDs), and discovered local inputs. -/
structure BallView (Input : Type) where
  /-- Identifier of the center node. -/
  center : ℕ
  /-- Identifiers of the center node's immediate neighbors. -/
  nbs : Finset ℕ
  /-- Identifiers of all vertices discovered so far. -/
  verts : Finset ℕ
  /-- Edges discovered so far, encoded as unordered pairs of vertex identifiers. -/
  edges : Finset (Sym2 ℕ)
  /-- Partial map of discovered local inputs keyed by vertex identifier. -/
  inputs : ℕ → Option Input

/-- Deterministically merge incoming neighbor `BallView` input tables into `cur`. -/
@[expose] def mergeBallInputs {Input : Type} (nbs : Finset ℕ) (cur : ℕ → Option Input)
    (inc : ℕ → Option (BallView Input)) (x : ℕ) : Option Input :=
  match cur x with
  | some a => some a
  | none => (nbs.sort (· ≤ ·)).findSome? fun w => (inc w).bind fun bv => bv.inputs x

/-- The universal `LOCAL` ball-gathering protocol: in each round, every node broadcasts its
current `BallView` to all neighbors and takes the union of received views. -/
@[expose] def ballGatherProtocol (Input : Type) :
    LocalProtocol ℕ Input (BallView Input) (BallView Input) (BallView Input) where
  init uId inp nbs :=
    { center := uId
      nbs := nbs
      verts := {uId}
      edges := nbs.image fun w => s(uId, w)
      inputs := fun x => if x = uId then some inp else none }
  send _ st _ := st
  recv _ st inc :=
    { center := st.center
      nbs := st.nbs
      verts := st.verts ∪ st.nbs.biUnion fun w =>
        match inc w with | some bv => bv.verts | none => ∅
      edges := st.edges ∪ st.nbs.biUnion fun w =>
        match inc w with | some bv => bv.edges | none => ∅
      inputs := mergeBallInputs st.nbs st.inputs inc }
  output st := st

/-- One-step decomposition of extended graph distance `edist u w ≤ r + 1`. -/
theorem edist_le_succ_iff {V : Type*} {G : SimpleGraph V} {u w : V} {r : ℕ} :
    G.edist u w ≤ ((r + 1 : ℕ) : ℕ∞) ↔
      G.edist u w ≤ (r : ℕ∞) ∨ ∃ y : V, G.Adj u y ∧ G.edist y w ≤ (r : ℕ∞) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := SimpleGraph.mem_metricBall_iff_exists_walk.mp h
    cases p with
    | nil => left; simp
    | @cons _ y _ huy q =>
      right
      refine ⟨y, huy, SimpleGraph.mem_metricBall_iff_exists_walk.mpr ⟨q, ?_⟩⟩
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega
  · rintro (h | ⟨y, huy, hyw⟩)
    · exact h.trans (by exact_mod_cast Nat.le_succ r)
    · calc G.edist u w ≤ G.edist u y + G.edist y w := G.edist_triangle
        _ = 1 + G.edist y w := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr huy]
        _ ≤ 1 + (r : ℕ∞) := add_le_add_right hyw 1
        _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- Exact specification of the `BallView` held by node `u` after `r` rounds of
`ballGatherProtocol` on `(G, id, inp)` with injective `id`. -/
theorem ballGather_state_spec {V : Type*} [Fintype V] {Input : Type}
    (G : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id)
    (inp : V → Input) (r : ℕ) (u : V) :
    let st := (ballGatherProtocol Input).state G id inp r u
    st.center = id u ∧
    (∀ x, x ∈ st.nbs ↔ ∃ y : V, G.Adj u y ∧ id y = x) ∧
    (∀ x, x ∈ st.verts ↔ ∃ w : V, G.edist u w ≤ (r : ℕ∞) ∧ id w = x) ∧
    (∀ e, e ∈ st.edges ↔ ∃ w z : V, G.edist u w ≤ (r : ℕ∞) ∧ G.Adj w z ∧ e = s(id w, id z)) ∧
    (∀ x a, st.inputs x = some a ↔ ∃ w : V, G.edist u w ≤ (r : ℕ∞) ∧ id w = x ∧ inp w = a) := by
  classical
  induction r generalizing u with
  | zero =>
    rw [LocalProtocol.state_zero]
    dsimp only [ballGatherProtocol]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    · intro x
      simp only [Finset.mem_singleton, Nat.cast_zero, nonpos_iff_eq_zero,
        SimpleGraph.edist_eq_zero_iff]
      exact ⟨fun h => ⟨u, rfl, h.symm⟩, fun ⟨w, hw, hx⟩ => hw ▸ hx.symm⟩
    · intro e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero,
        nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
      constructor
      · rintro ⟨x, ⟨z, huz, rfl⟩, rfl⟩
        exact ⟨u, z, rfl, huz, rfl⟩
      · rintro ⟨w, z, rfl, huz, rfl⟩
        exact ⟨id z, ⟨z, huz, rfl⟩, rfl⟩
    · intro x a
      simp only [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
      constructor
      · intro h
        split_ifs at h with hx
        · cases h; exact ⟨u, rfl, hx.symm, rfl⟩
      · rintro ⟨w, rfl, rfl, rfl⟩
        simp
  | succ r ih =>
    have hinc : ∀ (v y : V), G.Adj v y →
        (ballGatherProtocol Input).incoming G id r
          ((ballGatherProtocol Input).state G id inp r) v (id y) =
        some ((ballGatherProtocol Input).state G id inp r y) := fun v y hvy =>
      (ballGatherProtocol Input).incoming_eq_some_of_adj G hid r _ hvy
    let prev := (ballGatherProtocol Input).state G id inp r
    let inc := (ballGatherProtocol Input).incoming G id r prev u
    obtain ⟨hcu, hnbsu, hv_u, he_u, hi_u⟩ := ih u
    change (prev u).center = id u at hcu
    change ∀ x, x ∈ (prev u).nbs ↔ ∃ y : V, G.Adj u y ∧ id y = x at hnbsu
    change ∀ x, x ∈ (prev u).verts ↔ ∃ w : V, G.edist u w ≤ (r : ℕ∞) ∧ id w = x at hv_u
    change ∀ e, e ∈ (prev u).edges ↔
      ∃ w z : V, G.edist u w ≤ (r : ℕ∞) ∧ G.Adj w z ∧ e = s(id w, id z) at he_u
    change ∀ x a, (prev u).inputs x = some a ↔
      ∃ w : V, G.edist u w ≤ (r : ℕ∞) ∧ id w = x ∧ inp w = a at hi_u
    have hst_eq : (ballGatherProtocol Input).state G id inp (r + 1) u =
        { center := (prev u).center
          nbs := (prev u).nbs
          verts := (prev u).verts ∪ (prev u).nbs.biUnion fun w =>
            match inc w with | some bv => bv.verts | none => ∅
          edges := (prev u).edges ∪ (prev u).nbs.biUnion fun w =>
            match inc w with | some bv => bv.edges | none => ∅
          inputs := mergeBallInputs (prev u).nbs (prev u).inputs inc } := rfl
    rw [hst_eq]
    refine ⟨hcu, hnbsu, ?_, ?_, ?_⟩
    · intro x
      simp only [Finset.mem_union, Finset.mem_biUnion, hv_u]
      constructor
      · rintro (⟨w, hw, rfl⟩ | ⟨w_id, hw_id, hx⟩)
        · exact ⟨w, edist_le_succ_iff.mpr (Or.inl hw), rfl⟩
        · obtain ⟨y, huy, rfl⟩ := (hnbsu w_id).mp hw_id
          have hi : inc (id y) = some (prev y) := hinc u y huy
          rw [hi] at hx
          obtain ⟨w, hyw, rfl⟩ := ((ih y).2.2.1 x).mp hx
          exact ⟨w, edist_le_succ_iff.mpr (Or.inr ⟨y, huy, hyw⟩), rfl⟩
      · rintro ⟨w, hw, rfl⟩
        rcases edist_le_succ_iff.mp hw with h0 | ⟨y, huy, hyw⟩
        · exact Or.inl ⟨w, h0, rfl⟩
        · right
          refine ⟨id y, (hnbsu (id y)).mpr ⟨y, huy, rfl⟩, ?_⟩
          have hi : inc (id y) = some (prev y) := hinc u y huy
          rw [hi]
          exact ((ih y).2.2.1 (id w)).mpr ⟨w, hyw, rfl⟩
    · intro e
      simp only [Finset.mem_union, Finset.mem_biUnion, he_u]
      constructor
      · rintro (⟨w, z, hw, hwz, rfl⟩ | ⟨w_id, hw_id, he⟩)
        · exact ⟨w, z, edist_le_succ_iff.mpr (Or.inl hw), hwz, rfl⟩
        · obtain ⟨y, huy, rfl⟩ := (hnbsu w_id).mp hw_id
          have hi : inc (id y) = some (prev y) := hinc u y huy
          rw [hi] at he
          obtain ⟨w, z, hyw, hwz, rfl⟩ := ((ih y).2.2.2.1 e).mp he
          exact ⟨w, z, edist_le_succ_iff.mpr (Or.inr ⟨y, huy, hyw⟩), hwz, rfl⟩
      · rintro ⟨w, z, hw, hwz, rfl⟩
        rcases edist_le_succ_iff.mp hw with h0 | ⟨y, huy, hyw⟩
        · exact Or.inl ⟨w, z, h0, hwz, rfl⟩
        · right
          refine ⟨id y, (hnbsu (id y)).mpr ⟨y, huy, rfl⟩, ?_⟩
          have hi : inc (id y) = some (prev y) := hinc u y huy
          rw [hi]
          exact ((ih y).2.2.2.1 _).mpr ⟨w, z, hyw, hwz, rfl⟩
    · intro x a
      dsimp only [mergeBallInputs]
      cases hcur : (prev u).inputs x with
      | some b =>
        obtain ⟨w, hw, hwx, hwb⟩ := (hi_u x b).mp hcur
        constructor
        · intro h; cases h
          exact ⟨w, edist_le_succ_iff.mpr (Or.inl hw), hwx, hwb⟩
        · rintro ⟨w', _, hw'x, hw'a⟩
          have heq : w = w' := hid (hwx.trans hw'x.symm)
          rw [← hwb, heq, hw'a]
      | none =>
        constructor
        · intro hfs
          obtain ⟨w_id, hw_mem, hbind⟩ := List.exists_of_findSome?_eq_some hfs
          have hw_nbs : w_id ∈ (prev u).nbs := (Finset.mem_sort (· ≤ ·)).mp hw_mem
          obtain ⟨y, huy, rfl⟩ := (hnbsu w_id).mp hw_nbs
          have hi : inc (id y) = some (prev y) := hinc u y huy
          rw [hi, Option.bind_some] at hbind
          obtain ⟨w, hyw, hwx, hwa⟩ := ((ih y).2.2.2.2 x a).mp hbind
          exact ⟨w, edist_le_succ_iff.mpr (Or.inr ⟨y, huy, hyw⟩), hwx, hwa⟩
        · rintro ⟨w, hw, hwx, hwa⟩
          rcases edist_le_succ_iff.mp hw with h0 | ⟨y, huy, hyw⟩
          · have hsome := (hi_u x a).mpr ⟨w, h0, hwx, hwa⟩
            rw [hcur] at hsome; cases hsome
          · have hmem : id y ∈ ((prev u).nbs.sort (· ≤ ·)) :=
              (Finset.mem_sort (· ≤ ·)).mpr ((hnbsu (id y)).mpr ⟨y, huy, rfl⟩)
            have hval : (inc (id y)).bind (fun bv => bv.inputs x) = some a := by
              have hi : inc (id y) = some (prev y) := hinc u y huy
              rw [hi, Option.bind_some]
              exact ((ih y).2.2.2.2 x a).mpr ⟨w, hyw, hwx, hwa⟩
            have hne : ((prev u).nbs.sort (· ≤ ·)).findSome?
                (fun w_id => (inc w_id).bind (fun bv => bv.inputs x)) ≠ none := by
              intro hnone
              have := List.findSome?_eq_none_iff.mp hnone (id y) hmem
              rw [hval] at this; cases this
            cases hfs : ((prev u).nbs.sort (· ≤ ·)).findSome?
                (fun w_id => (inc w_id).bind (fun bv => bv.inputs x)) with
            | none => exact (hne hfs).elim
            | some b =>
              obtain ⟨w_id, hw_mem, hbind⟩ := List.exists_of_findSome?_eq_some hfs
              have hw_nbs : w_id ∈ (prev u).nbs := (Finset.mem_sort (· ≤ ·)).mp hw_mem
              obtain ⟨y', huy', rfl⟩ := (hnbsu w_id).mp hw_nbs
              have hi' : inc (id y') = some (prev y') := hinc u y' huy'
              rw [hi', Option.bind_some] at hbind
              obtain ⟨w', _, hw'x, hw'b⟩ := ((ih y').2.2.2.2 x b).mp hbind
              have heq : w' = w := hid (hw'x.trans hwx.symm)
              rw [← hw'b, heq, hwa]

/-- The `R`-th distance power graph `G^R`: two distinct vertices are adjacent iff their extended
distance in `G` is at most `R`. -/
@[expose] def distPower {V : Type*} (G : SimpleGraph V) (R : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ (R : ℕ∞)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [SimpleGraph.edist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization for `distPower`. -/
theorem distPower_adj {V : Type*} {G : SimpleGraph V} {R : ℕ} {u v : V} :
    (distPower G R).Adj u v ↔ u ≠ v ∧ G.edist u v ≤ (R : ℕ∞) := Iff.rfl

/-- Isomorphism between the closed `r`-balls around `u₁` in `(G₁, id₁, inp₁)` and around `u₂` in
`(G₂, id₂, inp₂)`, preserving center, adjacency, identifiers, and local inputs. -/
structure BallIso {V₁ V₂ : Type*} {Input : Type} (r : ℕ)
    (G₁ : SimpleGraph V₁) (id₁ : V₁ → ℕ) (inp₁ : V₁ → Input) (u₁ : V₁)
    (G₂ : SimpleGraph V₂) (id₂ : V₂ → ℕ) (inp₂ : V₂ → Input) (u₂ : V₂) where
  /-- Bijection between the closed `r`-balls. -/
  toEquiv : {w : V₁ // G₁.edist u₁ w ≤ (r : ℕ∞)} ≃ {w : V₂ // G₂.edist u₂ w ≤ (r : ℕ∞)}
  /-- Maps center `u₁` to center `u₂`. -/
  map_center : (toEquiv ⟨u₁, by simp⟩).1 = u₂
  /-- Preserves and reflects graph adjacency on the `r`-ball. -/
  map_adj : ∀ x y, G₁.Adj x.1 y.1 ↔ G₂.Adj (toEquiv x).1 (toEquiv y).1
  /-- Preserves vertex identifiers. -/
  map_id : ∀ x, id₁ x.1 = id₂ (toEquiv x).1
  /-- Preserves local inputs. -/
  map_inp : ∀ x, inp₁ x.1 = inp₂ (toEquiv x).1

namespace BallIso

/-- Symmetry of `BallIso`. -/
@[expose] def symm {V₁ V₂ : Type*} {Input : Type} {r : ℕ}
    {G₁ : SimpleGraph V₁} {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {G₂ : SimpleGraph V₂} {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {u₂ : V₂}
    (e : BallIso r G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂) :
    BallIso r G₂ id₂ inp₂ u₂ G₁ id₁ inp₁ u₁ where
  toEquiv := e.toEquiv.symm
  map_center := by
    have h : e.toEquiv ⟨u₁, by simp⟩ = ⟨u₂, by simp⟩ := Subtype.ext e.map_center
    have h2 := congrArg e.toEquiv.symm h
    rw [Equiv.symm_apply_apply] at h2
    exact congrArg Subtype.val h2.symm
  map_adj x y := by
    have h := e.map_adj (e.toEquiv.symm x) (e.toEquiv.symm y)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  map_id x := by
    have h := e.map_id (e.toEquiv.symm x)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  map_inp x := by
    have h := e.map_inp (e.toEquiv.symm x)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Underlying equivalence of `e.symm` is `e.toEquiv.symm`. -/
theorem symm_toEquiv {V₁ V₂ : Type*} {Input : Type} {r : ℕ}
    {G₁ : SimpleGraph V₁} {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {G₂ : SimpleGraph V₂} {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {u₂ : V₂}
    (e : BallIso r G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂) :
    e.symm.toEquiv = e.toEquiv.symm := rfl

/-- Any walk inside the `r`-ball around `u₁` transports via `e : BallIso r ...` to a walk of the
same length in `G₂`. -/
private lemma lift_walk {V₁ V₂ : Type*} {Input : Type} {r : ℕ}
    {G₁ : SimpleGraph V₁} {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {G₂ : SimpleGraph V₂} {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {u₂ : V₂}
    (e : BallIso r G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂) :
    ∀ {a b : V₁} (ha : G₁.edist u₁ a ≤ (r : ℕ∞)) (hb : G₁.edist u₁ b ≤ (r : ℕ∞))
      (p : G₁.Walk a b),
      (∀ z ∈ p.support, G₁.edist u₁ z ≤ (r : ℕ∞)) →
      ∃ q : G₂.Walk (e.toEquiv ⟨a, ha⟩).1 (e.toEquiv ⟨b, hb⟩).1, q.length = p.length := by
  intro a b ha hb p
  induction p with
  | nil =>
    intro _
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons x y z hxy q ih =>
    intro hsup
    have hy : G₁.edist u₁ y ≤ (r : ℕ∞) := hsup y (by simp)
    have hsup' : ∀ w ∈ q.support, G₁.edist u₁ w ≤ (r : ℕ∞) := fun w hw => hsup w (by simp [hw])
    obtain ⟨q', hq'⟩ := ih hy hb hsup'
    have hadj : G₂.Adj (e.toEquiv ⟨x, ha⟩).1 (e.toEquiv ⟨y, hy⟩).1 :=
      (e.map_adj ⟨x, ha⟩ ⟨y, hy⟩).mp hxy
    exact ⟨SimpleGraph.Walk.cons hadj q', by simp [hq']⟩

/-- Every vertex on a walk starting at `a` lies at distance `≤ edist u a + p.length` from `u`. -/
theorem edist_le_of_mem_walk_support {V : Type*} {G : SimpleGraph V} {u a b : V}
    {p : G.Walk a b} {z : V} (hz : z ∈ p.support) :
    G.edist u z ≤ G.edist u a + (p.length : ℕ∞) := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; simp
  | @cons x y w hxy q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact le_self_add
    · have h1 := ih hzq
      have htri : G.edist u y ≤ G.edist u x + 1 := by
        calc G.edist u y ≤ G.edist u x + G.edist x y := G.edist_triangle
          _ = G.edist u x + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxy]
      calc G.edist u z ≤ G.edist u y + (q.length : ℕ∞) := h1
        _ ≤ (G.edist u x + 1) + (q.length : ℕ∞) := add_le_add htri le_rfl
        _ = G.edist u x + ((SimpleGraph.Walk.cons hxy q).length : ℕ∞) := by
          simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
          ring

private lemma edist_center_le {V₁ V₂ : Type*} {Input : Type} {r : ℕ}
    {G₁ : SimpleGraph V₁} {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {G₂ : SimpleGraph V₂} {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {u₂ : V₂}
    (e : BallIso r G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂)
    (z : {w : V₁ // G₁.edist u₁ w ≤ (r : ℕ∞)}) :
    G₂.edist u₂ (e.toEquiv z).1 ≤ G₁.edist u₁ z.1 := by
  have hne : G₁.edist u₁ z.1 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) z.2
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  have hsup : ∀ w ∈ p.support, G₁.edist u₁ w ≤ (r : ℕ∞) := fun w hw => by
    have h1 := edist_le_of_mem_walk_support (u := u₁) hw
    rw [SimpleGraph.edist_self, zero_add, hp] at h1
    exact h1.trans z.2
  obtain ⟨q, hq⟩ := e.lift_walk (by simp) z.2 p hsup
  let q' : G₂.Walk u₂ (e.toEquiv z).1 := q.copy e.map_center rfl
  calc G₂.edist u₂ (e.toEquiv z).1 ≤ (q'.length : ℕ∞) := q'.edist_le
    _ = (p.length : ℕ∞) := by simp [q', hq]
    _ = G₁.edist u₁ z.1 := hp

/-- A `BallIso r` preserves distances from the center. -/
theorem edist_center_eq {V₁ V₂ : Type*} {Input : Type} {r : ℕ}
    {G₁ : SimpleGraph V₁} {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {G₂ : SimpleGraph V₂} {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {u₂ : V₂}
    (e : BallIso r G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂)
    (x : {w : V₁ // G₁.edist u₁ w ≤ (r : ℕ∞)}) :
    G₁.edist u₁ x.1 = G₂.edist u₂ (e.toEquiv x).1 := by
  apply le_antisymm
  · have h := e.symm.edist_center_le (e.toEquiv x)
    simp only [BallIso.symm, Equiv.symm_apply_apply] at h
    exact h
  · exact e.edist_center_le x

/-- Distance bound transfer inside an `R`-ball isomorphism whenever `d + r ≤ R`: for `v₁` at
distance `≤ d` from `u₁`, any vertex at distance `≤ r` from `v₁` maps to one at distance `≤ r`
from `e v₁`. -/
theorem edist_le_of_add {V₁ V₂ : Type*} {Input : Type} {R d r : ℕ}
    {G₁ : SimpleGraph V₁} {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {G₂ : SimpleGraph V₂} {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {u₂ : V₂}
    (e : BallIso R G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂) (hR : d + r ≤ R)
    {v₁ w₁ : V₁} (hv₁ : G₁.edist u₁ v₁ ≤ (d : ℕ∞)) (hvw : G₁.edist v₁ w₁ ≤ (r : ℕ∞)) :
    let hv : G₁.edist u₁ v₁ ≤ (R : ℕ∞) :=
      hv₁.trans (by exact_mod_cast (show d ≤ R by omega))
    let hw : G₁.edist u₁ w₁ ≤ (R : ℕ∞) := by
      calc G₁.edist u₁ w₁ ≤ G₁.edist u₁ v₁ + G₁.edist v₁ w₁ := G₁.edist_triangle
        _ ≤ (d : ℕ∞) + (r : ℕ∞) := add_le_add hv₁ hvw
        _ ≤ (R : ℕ∞) := by exact_mod_cast hR
    G₂.edist (e.toEquiv ⟨v₁, hv⟩).1 (e.toEquiv ⟨w₁, hw⟩).1 ≤ (r : ℕ∞) := by
  intro hv hw
  obtain ⟨p, hp⟩ := SimpleGraph.mem_metricBall_iff_exists_walk.mp hvw
  have hsup : ∀ z ∈ p.support, G₁.edist u₁ z ≤ (R : ℕ∞) := fun z hz => by
    calc G₁.edist u₁ z ≤ G₁.edist u₁ v₁ + (p.length : ℕ∞) := edist_le_of_mem_walk_support hz
      _ ≤ (d : ℕ∞) + (r : ℕ∞) := add_le_add hv₁ (Nat.cast_le.mpr hp)
      _ ≤ (R : ℕ∞) := by exact_mod_cast hR
  obtain ⟨q, hq⟩ := e.lift_walk hv hw p hsup
  exact q.edist_le.trans (by rw [hq]; exact Nat.cast_le.mpr hp)

/-- Restriction of a `(d + r)`-ball isomorphism to an `r`-ball isomorphism centered at any vertex
`v₁` at distance `≤ d` from `u₁`. -/
@[expose] def restrict {V₁ V₂ : Type*} {Input : Type} {d r : ℕ}
    {G₁ : SimpleGraph V₁} {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {G₂ : SimpleGraph V₂} {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {u₂ : V₂}
    (e : BallIso (d + r) G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂)
    (v₁ : V₁) (hv₁ : G₁.edist u₁ v₁ ≤ (d : ℕ∞)) :
    BallIso r G₁ id₁ inp₁ v₁ G₂ id₂ inp₂
      (e.toEquiv ⟨v₁, hv₁.trans (by exact_mod_cast Nat.le_add_right d r)⟩).1 := by
  let hv : G₁.edist u₁ v₁ ≤ ((d + r : ℕ) : ℕ∞) :=
    hv₁.trans (by exact_mod_cast Nat.le_add_right d r)
  let v₂ : V₂ := (e.toEquiv ⟨v₁, hv⟩).1
  have hv₂ : G₂.edist u₂ v₂ ≤ (d : ℕ∞) := by
    rw [← e.edist_center_eq ⟨v₁, hv⟩]; exact hv₁
  have hinv_v₂ :
      (e.symm.toEquiv ⟨v₂, hv₂.trans (by exact_mod_cast Nat.le_add_right d r)⟩).1 = v₁ := by
    have h : (⟨v₂, hv₂.trans (by exact_mod_cast Nat.le_add_right d r)⟩ :
        {w : V₂ // G₂.edist u₂ w ≤ ((d + r : ℕ) : ℕ∞)}) = e.toEquiv ⟨v₁, hv⟩ := Subtype.ext rfl
    dsimp only [BallIso.symm]
    rw [h, Equiv.symm_apply_apply]
  have hmem₁ : ∀ x : {w : V₁ // G₁.edist v₁ w ≤ (r : ℕ∞)},
      G₁.edist u₁ x.1 ≤ ((d + r : ℕ) : ℕ∞) := fun x => by
    calc G₁.edist u₁ x.1 ≤ G₁.edist u₁ v₁ + G₁.edist v₁ x.1 := G₁.edist_triangle
      _ ≤ (d : ℕ∞) + (r : ℕ∞) := add_le_add hv₁ x.2
      _ = ((d + r : ℕ) : ℕ∞) := by push_cast; rfl
  refine
    { toEquiv :=
        { toFun := fun x => ⟨(e.toEquiv ⟨x.1, hmem₁ x⟩).1, e.edist_le_of_add le_rfl hv₁ x.2⟩
          invFun := fun y =>
            ⟨(e.symm.toEquiv ⟨y.1, by
              calc G₂.edist u₂ y.1 ≤ G₂.edist u₂ v₂ + G₂.edist v₂ y.1 := G₂.edist_triangle
                _ ≤ (d : ℕ∞) + (r : ℕ∞) := add_le_add hv₂ y.2
                _ = ((d + r : ℕ) : ℕ∞) := by push_cast; rfl⟩).1, by
              have h := e.symm.edist_le_of_add le_rfl hv₂ y.2
              simpa [hinv_v₂] using h⟩
          left_inv := fun x => by
            apply Subtype.ext
            change (e.toEquiv.symm (e.toEquiv ⟨x.1, _⟩)).1 = x.1
            rw [Equiv.symm_apply_apply]
          right_inv := fun y => by
            apply Subtype.ext
            change (e.toEquiv (e.toEquiv.symm ⟨y.1, _⟩)).1 = y.1
            rw [Equiv.apply_symm_apply] }
      map_center := rfl
      map_adj := fun x y => e.map_adj ⟨x.1, hmem₁ x⟩ ⟨y.1, hmem₁ y⟩
      map_id := fun x => e.map_id ⟨x.1, hmem₁ x⟩
      map_inp := fun x => e.map_inp ⟨x.1, hmem₁ x⟩ }

/-- Distance bound in a distance power: `(distPower G R).edist u v ≤ k → G.edist u v ≤ R * k`. -/
theorem edist_le_mul_of_edist_distPower_le {V : Type*} {G : SimpleGraph V} {R k : ℕ} {u v : V}
    (h : (distPower G R).edist u v ≤ (k : ℕ∞)) :
    G.edist u v ≤ ((R * k : ℕ) : ℕ∞) := by
  obtain ⟨p, hp⟩ := SimpleGraph.mem_metricBall_iff_exists_walk.mp h
  have hwalk : ∀ {a b : V} (q : (distPower G R).Walk a b),
      G.edist a b ≤ ((R * q.length : ℕ) : ℕ∞) := by
    intro a b q
    induction q with
    | nil => simp
    | @cons x y z hxy q' ih =>
      have h1 : G.edist x y ≤ (R : ℕ∞) := (distPower_adj.mp hxy).2
      calc G.edist x z ≤ G.edist x y + G.edist y z := G.edist_triangle
        _ ≤ (R : ℕ∞) + ((R * q'.length : ℕ) : ℕ∞) := add_le_add h1 ih
        _ = ((R * (SimpleGraph.Walk.cons hxy q').length : ℕ) : ℕ∞) := by
          simp only [SimpleGraph.Walk.length_cons, Nat.mul_add, Nat.mul_one, Nat.cast_add]
          ring
  exact (hwalk p).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left R hp))

/-- Adjacency transport in `distPower G R` under a `BallIso (R * (T + 1))`. -/
theorem distPower_adj_of_ballIso {V₁ V₂ : Type*} {Input : Type} {R T : ℕ}
    {G₁ : SimpleGraph V₁} {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {G₂ : SimpleGraph V₂} {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {u₂ : V₂}
    (e : BallIso (R * (T + 1)) G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂)
    {x y : V₁}
    (hx : G₁.edist u₁ x ≤ ((R * T : ℕ) : ℕ∞))
    (hy : G₁.edist u₁ y ≤ ((R * T : ℕ) : ℕ∞))
    (hxy : (distPower G₁ R).Adj x y) :
    (distPower G₂ R).Adj
      (e.toEquiv ⟨x, hx.trans (by exact_mod_cast Nat.mul_le_mul_left R (Nat.le_succ T))⟩).1
      (e.toEquiv ⟨y, hy.trans (by exact_mod_cast Nat.mul_le_mul_left R (Nat.le_succ T))⟩).1 := by
  rw [distPower_adj] at hxy ⊢
  constructor
  · intro heq
    have hsub : e.toEquiv ⟨x, _⟩ = e.toEquiv ⟨y, _⟩ := Subtype.ext heq
    exact hxy.1 (congrArg Subtype.val (e.toEquiv.injective hsub))
  · exact e.edist_le_of_add (show R * T + R ≤ R * (T + 1) from le_of_eq (by ring)) hx hxy.2

/-- Distance transport in `distPower G R` under a `BallIso (R * (T + 1))`. -/
theorem distPower_edist_of_ballIso {V₁ V₂ : Type*} {Input : Type} {R T : ℕ}
    {G₁ : SimpleGraph V₁} {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {G₂ : SimpleGraph V₂} {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {u₂ : V₂}
    (e : BallIso (R * (T + 1)) G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂)
    {w : V₁} (hw : (distPower G₁ R).edist u₁ w ≤ (T : ℕ∞)) :
    let hw1 : G₁.edist u₁ w ≤ ((R * (T + 1) : ℕ) : ℕ∞) :=
      (edist_le_mul_of_edist_distPower_le hw).trans
        (by exact_mod_cast Nat.mul_le_mul_left R (Nat.le_succ T))
    (distPower G₂ R).edist u₂ (e.toEquiv ⟨w, hw1⟩).1 ≤ (T : ℕ∞) := by
  intro hw1
  obtain ⟨p, hp⟩ := SimpleGraph.mem_metricBall_iff_exists_walk.mp hw
  have hlift : ∀ {a b : V₁} (q : (distPower G₁ R).Walk a b)
      (ha : G₁.edist u₁ a ≤ ((R * T : ℕ) : ℕ∞))
      (hb : G₁.edist u₁ b ≤ ((R * T : ℕ) : ℕ∞)),
      (∀ z ∈ q.support, G₁.edist u₁ z ≤ ((R * T : ℕ) : ℕ∞)) →
      ∃ q' : (distPower G₂ R).Walk
        (e.toEquiv ⟨a, ha.trans (by exact_mod_cast Nat.mul_le_mul_left R (Nat.le_succ T))⟩).1
        (e.toEquiv ⟨b, hb.trans (by exact_mod_cast Nat.mul_le_mul_left R (Nat.le_succ T))⟩).1,
        q'.length = q.length := by
    intro a b q
    induction q with
    | nil => intro ha _ _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons x y z hxy q' ih =>
      intro ha hb hsup
      have hy : G₁.edist u₁ y ≤ ((R * T : ℕ) : ℕ∞) := hsup y (by simp)
      obtain ⟨q'', hq''⟩ := ih hy hb (fun v hv => hsup v (by simp [hv]))
      exact ⟨SimpleGraph.Walk.cons (e.distPower_adj_of_ballIso ha hy hxy) q'',
        by rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, hq'']⟩
  have hsup : ∀ z ∈ p.support, G₁.edist u₁ z ≤ ((R * T : ℕ) : ℕ∞) := fun z hz => by
    have h1 := edist_le_of_mem_walk_support (u := u₁) hz
    rw [SimpleGraph.edist_self, zero_add] at h1
    exact edist_le_mul_of_edist_distPower_le (h1.trans (Nat.cast_le.mpr hp))
  obtain ⟨q', hq'⟩ := hlift p (by simp) (edist_le_mul_of_edist_distPower_le hw) hsup
  let q'' : (distPower G₂ R).Walk u₂ (e.toEquiv ⟨w, hw1⟩).1 := q'.copy e.map_center rfl
  exact q''.edist_le.trans (by
    simp only [q'', SimpleGraph.Walk.length_copy, hq']
    exact Nat.cast_le.mpr hp)

/-- Lifting a `BallIso (R * (T + 1))` in `G` to a `BallIso T` in the `R`-th distance power
`distPower G R`. -/
@[expose] def distPowerIso {V₁ V₂ : Type*} {Input : Type} (R T : ℕ)
    {G₁ : SimpleGraph V₁} {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {G₂ : SimpleGraph V₂} {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {u₂ : V₂}
    (e : BallIso (R * (T + 1)) G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂) :
    BallIso T (distPower G₁ R) id₁ inp₁ u₁ (distPower G₂ R) id₂ inp₂ u₂ where
  toEquiv :=
    { toFun := fun x =>
        ⟨(e.toEquiv ⟨x.1, (edist_le_mul_of_edist_distPower_le x.2).trans
          (by exact_mod_cast Nat.mul_le_mul_left R (Nat.le_succ T))⟩).1,
          e.distPower_edist_of_ballIso x.2⟩
      invFun := fun y =>
        ⟨(e.symm.toEquiv ⟨y.1, (edist_le_mul_of_edist_distPower_le y.2).trans
          (by exact_mod_cast Nat.mul_le_mul_left R (Nat.le_succ T))⟩).1,
          e.symm.distPower_edist_of_ballIso y.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        change (e.toEquiv.symm (e.toEquiv ⟨x.1, _⟩)).1 = x.1
        rw [Equiv.symm_apply_apply]
      right_inv := fun y => by
        apply Subtype.ext
        change (e.toEquiv (e.toEquiv.symm ⟨y.1, _⟩)).1 = y.1
        rw [Equiv.apply_symm_apply] }
  map_center := e.map_center
  map_adj := fun x y => by
    constructor
    · exact e.distPower_adj_of_ballIso (edist_le_mul_of_edist_distPower_le x.2)
        (edist_le_mul_of_edist_distPower_le y.2)
    · intro hadj
      have h := e.symm.distPower_adj_of_ballIso
        (edist_le_mul_of_edist_distPower_le (e.distPower_edist_of_ballIso x.2))
        (edist_le_mul_of_edist_distPower_le (e.distPower_edist_of_ballIso y.2)) hadj
      simp only [BallIso.symm, Subtype.eta, Equiv.symm_apply_apply] at h
      exact h
  map_id := fun x => e.map_id ⟨x.1, (edist_le_mul_of_edist_distPower_le x.2).trans
    (by exact_mod_cast Nat.mul_le_mul_left R (Nat.le_succ T))⟩
  map_inp := fun x => e.map_inp ⟨x.1, (edist_le_mul_of_edist_distPower_le x.2).trans
    (by exact_mod_cast Nat.mul_le_mul_left R (Nat.le_succ T))⟩

end BallIso

/-- The finite simple graph reconstructed locally from a `BallView Input` on its vertex set
`bv.verts`. -/
@[expose] def BallView.toGraph {Input : Type} (bv : BallView Input) :
    SimpleGraph {x : ℕ // x ∈ bv.verts} where
  Adj x y := x.1 ≠ y.1 ∧ s(x.1, y.1) ∈ bv.edges
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Decidable adjacency for `BallView.toGraph`. -/
instance BallView.decidableRelToGraph {Input : Type} (bv : BallView Input) :
    DecidableRel bv.toGraph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- After `T` rounds of `ballGatherProtocol`, the local graph `bv.toGraph` reconstructed by node `u`
is `T`-ball isomorphic to `(G, id, inp)` around `u`. -/
noncomputable def ballGather_ballIso {V : Type*} [Fintype V] {Input : Type} [Inhabited Input]
    (G : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id)
    (inp : V → Input) (T : ℕ) (u : V) :
    let bv := (ballGatherProtocol Input).state G id inp T u
    let hu : bv.center ∈ bv.verts := by
      have hspec := ballGather_state_spec G hid inp T u
      rw [hspec.1, hspec.2.2.1]
      exact ⟨u, by simp, rfl⟩
    BallIso T G id inp u bv.toGraph Subtype.val
      (fun x => (bv.inputs x.1).getD default) ⟨bv.center, hu⟩ := by
  intro bv hu
  obtain ⟨hcu, _, hverts, hedges, hinputs⟩ := ballGather_state_spec G hid inp T u
  have hmem : ∀ w : V, G.edist u w ≤ (T : ℕ∞) → id w ∈ bv.verts := fun w hw =>
    (hverts (id w)).mpr ⟨w, hw, rfl⟩
  have hadj_iff : ∀ {w₁ w₂ : V}, (hw₁ : G.edist u w₁ ≤ (T : ℕ∞)) →
      (hw₂ : G.edist u w₂ ≤ (T : ℕ∞)) →
      (G.Adj w₁ w₂ ↔ bv.toGraph.Adj ⟨id w₁, hmem w₁ hw₁⟩ ⟨id w₂, hmem w₂ hw₂⟩) := by
    intro w₁ w₂ hw₁ hw₂
    constructor
    · intro h
      refine ⟨fun heq => G.ne_of_adj h (hid heq), (hedges _).mpr ⟨w₁, w₂, hw₁, h, rfl⟩⟩
    · rintro ⟨_, he⟩
      obtain ⟨a, b, _, hab, heq⟩ := (hedges _).mp he
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hid h1, hid h2]; exact hab
      · rw [hid h1, hid h2]; exact hab.symm
  have hwalk_to : ∀ {a b : V} (p : G.Walk a b)
      (ha : G.edist u a ≤ (T : ℕ∞)) (hb : G.edist u b ≤ (T : ℕ∞)),
      (∀ z ∈ p.support, G.edist u z ≤ (T : ℕ∞)) →
      ∃ q : bv.toGraph.Walk ⟨id a, hmem a ha⟩ ⟨id b, hmem b hb⟩, q.length = p.length := by
    intro a b p
    induction p with
    | nil => intro ha _ _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons x y z hxy q ih =>
      intro ha hb hsup
      have hy : G.edist u y ≤ (T : ℕ∞) := hsup y (by simp)
      obtain ⟨q', hq'⟩ := ih hy hb (fun v hv => hsup v (by simp [hv]))
      exact ⟨SimpleGraph.Walk.cons ((hadj_iff ha hy).mp hxy) q', by simp [hq']⟩
  have hed_le : ∀ w : V, (hw : G.edist u w ≤ (T : ℕ∞)) →
      bv.toGraph.edist ⟨bv.center, hu⟩ ⟨id w, hmem w hw⟩ ≤ (T : ℕ∞) := by
    intro w hw
    obtain ⟨p, hp⟩ := SimpleGraph.mem_metricBall_iff_exists_walk.mp hw
    have hsup : ∀ z ∈ p.support, G.edist u z ≤ (T : ℕ∞) := fun z hz => by
      have h1 := BallIso.edist_le_of_mem_walk_support (u := u) hz
      rw [SimpleGraph.edist_self, zero_add] at h1
      exact h1.trans (Nat.cast_le.mpr hp)
    obtain ⟨q, hq⟩ := hwalk_to p (by simp) hw hsup
    have hcenter : (⟨bv.center, hu⟩ : {x : ℕ // x ∈ bv.verts}) = ⟨id u, hmem u (by simp)⟩ :=
      Subtype.ext hcu
    rw [hcenter]
    exact q.edist_le.trans (by rw [hq]; exact Nat.cast_le.mpr hp)
  have hpre : ∀ x : {x : ℕ // x ∈ bv.verts}, ∃ w : V, G.edist u w ≤ (T : ℕ∞) ∧ id w = x.1 :=
    fun x => (hverts x.1).mp x.2
  refine
    { toEquiv :=
        { toFun := fun x => ⟨⟨id x.1, hmem x.1 x.2⟩, hed_le x.1 x.2⟩
          invFun := fun y =>
            ⟨Classical.choose (hpre y.1), (Classical.choose_spec (hpre y.1)).1⟩
          left_inv := fun x => by
            apply Subtype.ext
            exact hid (Classical.choose_spec (hpre ⟨id x.1, hmem x.1 x.2⟩)).2
          right_inv := fun y => by
            apply Subtype.ext; apply Subtype.ext
            exact (Classical.choose_spec (hpre y.1)).2 }
      map_center := Subtype.ext hcu.symm
      map_adj := fun x y => hadj_iff x.2 y.2
      map_id := fun _ => rfl
      map_inp := fun x => by
        have hs : bv.inputs (id x.1) = some (inp x.1) :=
          (hinputs (id x.1) (inp x.1)).mpr ⟨x.1, x.2, rfl, rfl⟩
        simp [hs] }

/-- Any graph function that is invariant under `BallIso T` is computed exactly in `T` rounds by a
genuine `LocalProtocol`. -/
theorem localProtocol_of_ballIso.{u} {Input Out : Type} [Inhabited Input] [Inhabited Out]
    (T : ℕ)
    (F : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (V → ℕ) → (V → Input) → V → Out)
    (F0 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (V → ℕ) → (V → Input) → V → Out)
    (hF : ∀ {V₁ : Type u} [Fintype V₁] [DecidableEq V₁] {V₂ : Type} [Fintype V₂] [DecidableEq V₂]
      (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (id₁ : V₁ → ℕ) (inp₁ : V₁ → Input) (u₁ : V₁)
      (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (id₂ : V₂ → ℕ) (inp₂ : V₂ → Input) (u₂ : V₂),
      Function.Injective id₁ → Function.Injective id₂ →
      BallIso T G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂ →
      F G₁ id₁ inp₁ u₁ = F0 G₂ id₂ inp₂ u₂) :
    ∃ (P : LocalProtocol ℕ Input (BallView Input) (BallView Input) Out),
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (id : V → ℕ) (_hid : Function.Injective id) (inp : V → Input) (u : V),
        P.run G id inp T u = F G id inp u := by
  let P : LocalProtocol ℕ Input (BallView Input) (BallView Input) Out :=
    { init := (ballGatherProtocol Input).init
      send := (ballGatherProtocol Input).send
      recv := (ballGatherProtocol Input).recv
      output := fun bv =>
        if h : bv.center ∈ bv.verts then
          F0 bv.toGraph Subtype.val (fun x => (bv.inputs x.1).getD default) ⟨bv.center, h⟩
        else
          default }
  refine ⟨P, ?_⟩
  intro V _ _ G _ id hid inp u
  have hst : ∀ r v, P.state G id inp r v = (ballGatherProtocol Input).state G id inp r v :=
    LocalProtocol.state_eq_of_eq_transitions P (ballGatherProtocol Input) G id inp inp
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  rw [LocalProtocol.run_eq, hst T u]
  let bv := (ballGatherProtocol Input).state G id inp T u
  have hu : bv.center ∈ bv.verts := by
    have hspec := ballGather_state_spec G hid inp T u
    rw [hspec.1, hspec.2.2.1]
    exact ⟨u, by simp, rfl⟩
  change (if h : bv.center ∈ bv.verts then
      F0 bv.toGraph Subtype.val (fun x => (bv.inputs x.1).getD default) ⟨bv.center, h⟩
    else default) = F G id inp u
  simp only [hu, ↓reduceDIte]
  exact (hF G id inp u bv.toGraph Subtype.val
    (fun x => (bv.inputs x.1).getD default) ⟨bv.center, hu⟩
    hid Subtype.val_injective (ballGather_ballIso G hid inp T u)).symm

end Papers.arxiv_2402_13985
