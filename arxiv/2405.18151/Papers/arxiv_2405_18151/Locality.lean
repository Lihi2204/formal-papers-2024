module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Frei, Matthias Gehnen, Dennis Komm,
   Rastislav Královič, Richard Královič, Peter Rossmanith, Moritz Stocker, "Tree Coloring:
   Random Order and Predictions", arXiv:2405.18151, https://arxiv.org/abs/2405.18151. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18151.Defs

import Mathlib.Data.Finset.Sort

/-!
# Induced Arrival Orderings and Component Locality

Shared component-locality infrastructure for `AdviceFirstFit`, `CBip`, and `AdviceCBip` in
*Tree Coloring: Random Order and Predictions* (`arXiv:2405.18151`).

## Main definitions

- `inducedOrdering`: order-preserving arrival bijection on any finite vertex subset `C : Finset V`.
- `IsPrefixClosedComponent`: predicate characterizing a subset `C` of vertices revealed by step `m`
  that is closed under edges inside `{v | σ.symm v ≤ m}`.

## Main results

- `adviceFirstFitColor_induce_eq`, `cbipColor_induce_eq`, `adviceCBipColor_induce_eq`: restricting
  a graph and arrival order to a prefix-closed component preserves all assigned colors.
-/

public section

namespace Papers.arxiv_2405_18151

open Finset

/-- Order-preserving arrival bijection on a subset `C : Finset V` induced by `σ`. -/
noncomputable def inducedOrdering {V : Type*} [Fintype V]
    (σ : Fin (Fintype.card V) ≃ V) (C : Finset V) :
    Fin (Fintype.card { v : V // v ∈ C }) ≃ { v : V // v ∈ C } := by
  classical
  let S : Finset (Fin (Fintype.card V)) := C.image σ.symm
  have hScard : S.card = Fintype.card { v : V // v ∈ C } := by
    rw [Finset.card_image_of_injective _ σ.symm.injective, Fintype.card_coe]
  let emb : Fin (Fintype.card { v : V // v ∈ C }) ↪o Fin (Fintype.card V) := S.orderEmbOfFin hScard
  let f : Fin (Fintype.card { v : V // v ∈ C }) → { v : V // v ∈ C } :=
    fun k => ⟨σ (emb k), by
      have hmem : emb k ∈ S := Finset.orderEmbOfFin_mem S hScard k
      rcases Finset.mem_image.mp hmem with ⟨v, hvC, hv⟩
      simpa [← hv] using hvC⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun i j hij => emb.injective (σ.injective (congrArg Subtype.val hij)), by simp⟩
  exact Equiv.ofBijective f hbij

/-- `inducedOrdering σ C` preserves strict arrival order. -/
theorem inducedOrdering_lt_iff {V : Type*} [Fintype V]
    (σ : Fin (Fintype.card V) ≃ V) (C : Finset V) (u v : { x : V // x ∈ C }) :
    (inducedOrdering σ C).symm u < (inducedOrdering σ C).symm v ↔
      σ.symm u.val < σ.symm v.val := by
  classical
  let S : Finset (Fin (Fintype.card V)) := C.image σ.symm
  have hScard : S.card = Fintype.card { v : V // v ∈ C } := by
    rw [Finset.card_image_of_injective _ σ.symm.injective, Fintype.card_coe]
  let emb : Fin (Fintype.card { v : V // v ∈ C }) ↪o Fin (Fintype.card V) := S.orderEmbOfFin hScard
  have happly : ∀ k, (inducedOrdering σ C k).val = σ (emb k) := by
    intro k
    simp [inducedOrdering, emb, S]
  have hu : σ.symm u.val = emb ((inducedOrdering σ C).symm u) := by
    have h1 := happly ((inducedOrdering σ C).symm u)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, σ.symm_apply_apply]
  have hv : σ.symm v.val = emb ((inducedOrdering σ C).symm v) := by
    have h1 := happly ((inducedOrdering σ C).symm v)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, σ.symm_apply_apply]
  rw [hu, hv]
  exact emb.lt_iff_lt.symm

/-- `inducedOrdering σ C` preserves weak arrival order. -/
theorem inducedOrdering_le_iff {V : Type*} [Fintype V]
    (σ : Fin (Fintype.card V) ≃ V) (C : Finset V) (u v : { x : V // x ∈ C }) :
    (inducedOrdering σ C).symm u ≤ (inducedOrdering σ C).symm v ↔
      σ.symm u.val ≤ σ.symm v.val := by
  rw [← not_lt, ← not_lt, inducedOrdering_lt_iff]

/-- A subset `C : Finset V` is closed under edges within prefix `≤ m` if every vertex of `C`
arrives by time `m` and every neighbor arriving by time `m` also lies in `C`. -/
structure IsPrefixClosedComponent {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (m : Fin (Fintype.card V)) (C : Finset V) : Prop where
  /-- Every vertex of `C` arrives at or before step `m`. -/
  le_bound : ∀ u ∈ C, σ.symm u ≤ m
  /-- Every neighbor arriving at or before step `m` of a vertex in `C` also belongs to `C`. -/
  adj_mem : ∀ u ∈ C, ∀ w : V, σ.symm w ≤ m → G.Adj w u → w ∈ C

/-- Any walk in `revealedGraph G σ i` (`i ≤ m`) ending in a prefix-closed component `C` stays
entirely inside `C`. -/
theorem walk_mem_of_isPrefixClosedComponent {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {m : Fin (Fintype.card V)} {C : Finset V}
    (hC : IsPrefixClosedComponent G σ m C) {i : Fin (Fintype.card V)} (hi : i ≤ m)
    {a b : { v : V // σ.symm v ≤ i }} (w : (revealedGraph G σ i).Walk a b)
    (hb : b.val ∈ C) : ∀ z ∈ w.support, z.val ∈ C := by
  induction w with
  | nil =>
    intro z hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact hb
  | @cons x y z hadj rest ih =>
    have hyC : y.val ∈ C := ih hb y (SimpleGraph.Walk.start_mem_support rest)
    have hxC : x.val ∈ C :=
      hC.adj_mem y.val hyC x.val (x.property.trans hi) (revealedGraph_adj.mp hadj)
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hrest
    · exact hxC
    · exact ih hb u hrest

/-- Every earlier neighbor of `u ∈ C` belongs to a prefix-closed component `C`. -/
theorem mem_of_mem_earlierNeighbors_of_isPrefixClosedComponent {V : Type*} [Fintype V]
    {G : SimpleGraph V} {σ : Fin (Fintype.card V) ≃ V} {m : Fin (Fintype.card V)} {C : Finset V}
    (hC : IsPrefixClosedComponent G σ m C) {u : V} (hu : u ∈ C) {w : V}
    (hw : w ∈ earlierNeighbors G σ (σ.symm u)) : w ∈ C := by
  rw [mem_earlierNeighbors, σ.apply_symm_apply] at hw
  exact hC.adj_mem u hu w ((le_of_lt hw.1).trans (hC.le_bound u hu)) hw.2

/-- Membership characterization for `earlierNeighbors` on a subset `C`. -/
theorem mem_earlierNeighbors_induce_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {C : Finset V} (u w : { v : V // v ∈ C }) :
    w ∈ earlierNeighbors (G.induce (C : Set V)) (inducedOrdering σ C)
        ((inducedOrdering σ C).symm u) ↔
      w.val ∈ earlierNeighbors G σ (σ.symm u.val) := by
  rw [mem_earlierNeighbors, mem_earlierNeighbors, Equiv.apply_symm_apply, σ.apply_symm_apply,
    inducedOrdering_lt_iff]
  rfl

/-- `earlierNeighbors` is empty in `G.induce C` iff it is empty in `G`. -/
theorem earlierNeighbors_induce_eq_empty_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {m : Fin (Fintype.card V)} {C : Finset V}
    (hC : IsPrefixClosedComponent G σ m C) (u : { v : V // v ∈ C }) :
    earlierNeighbors (G.induce (C : Set V)) (inducedOrdering σ C)
        ((inducedOrdering σ C).symm u) = ∅ ↔
      earlierNeighbors G σ (σ.symm u.val) = ∅ := by
  simp only [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h w hw
    have hwC : w ∈ C := mem_of_mem_earlierNeighbors_of_isPrefixClosedComponent hC u.property hw
    exact h ⟨w, hwC⟩ ((mem_earlierNeighbors_induce_iff u ⟨w, hwC⟩).mpr hw)
  · intro h w hw
    exact h w.val ((mem_earlierNeighbors_induce_iff u w).mp hw)

/-- Every vertex in `oppositeShore G σ (σ.symm u)` belongs to a prefix-closed component `C`. -/
theorem mem_of_mem_oppositeShore_of_isPrefixClosedComponent {V : Type*} [Fintype V]
    {G : SimpleGraph V} {σ : Fin (Fintype.card V) ≃ V} {m : Fin (Fintype.card V)} {C : Finset V}
    (hC : IsPrefixClosedComponent G σ m C) {u : V} (hu : u ∈ C) {w : V}
    (hw : w ∈ oppositeShore G σ (σ.symm u)) : w ∈ C := by
  rw [mem_oppositeShore] at hw
  rcases hw with ⟨_, hle, walkG, _⟩
  have hum : σ.symm u ≤ m := hC.le_bound u hu
  have hu' : (⟨σ (σ.symm u), by simp⟩ : { v : V // σ.symm v ≤ σ.symm u }).val ∈ C := by
    simpa using hu
  exact walk_mem_of_isPrefixClosedComponent hC hum walkG hu' ⟨w, hle⟩
    (SimpleGraph.Walk.start_mem_support walkG)

/-- Membership characterization for `oppositeShore` on a prefix-closed component `C`. -/
theorem mem_oppositeShore_induce_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {m : Fin (Fintype.card V)} {C : Finset V}
    (hC : IsPrefixClosedComponent G σ m C) (u w : { v : V // v ∈ C }) :
    w ∈ oppositeShore (G.induce (C : Set V)) (inducedOrdering σ C)
        ((inducedOrdering σ C).symm u) ↔
      w.val ∈ oppositeShore G σ (σ.symm u.val) := by
  let Gc := G.induce (C : Set V)
  let σc := inducedOrdering σ C
  rw [mem_oppositeShore, mem_oppositeShore, inducedOrdering_lt_iff]
  constructor
  · rintro ⟨hlt, hleC, walkC, hodd⟩
    refine ⟨hlt, (inducedOrdering_le_iff σ C w u).mp hleC, ?_⟩
    let f : revealedGraph Gc σc (σc.symm u) →g revealedGraph G σ (σ.symm u.val) :=
      { toFun := fun z => ⟨z.val.val, (inducedOrdering_le_iff σ C z.val u).mp z.property⟩
        map_rel' := fun hadj =>
          (revealedGraph_adj (G := G)).mpr ((revealedGraph_adj (G := Gc)).mp hadj) }
    have htarget : f ⟨σc (σc.symm u), by simp⟩ = ⟨σ (σ.symm u.val), by simp⟩ := by
      ext
      simp [f, σc]
    refine ⟨(walkC.map f).copy rfl htarget, ?_⟩
    simpa [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map] using hodd
  · rintro ⟨hlt, hleG, walkG, hodd⟩
    have hum : σ.symm u.val ≤ m := hC.le_bound u.val u.property
    have hu' : (⟨σ (σ.symm u.val), by simp⟩ : { v : V // σ.symm v ≤ σ.symm u.val }).val ∈ C := by
      simp
    have hall : ∀ z ∈ walkG.support, z.val ∈ C :=
      walk_mem_of_isPrefixClosedComponent hC hum walkG hu'
    refine ⟨hlt, (inducedOrdering_le_iff σ C w u).mpr hleG, ?_⟩
    suffices hlift : ∀ {a b : { v : V // σ.symm v ≤ σ.symm u.val }}
        (p : (revealedGraph G σ (σ.symm u.val)).Walk a b)
        (hp : ∀ z ∈ p.support, z.val ∈ C),
        ∃ q : (revealedGraph Gc σc (σc.symm u)).Walk
          ⟨⟨a.val, hp a (SimpleGraph.Walk.start_mem_support p)⟩,
            (inducedOrdering_le_iff σ C ⟨a.val, hp a (SimpleGraph.Walk.start_mem_support p)⟩ u).mpr
              a.property⟩
          ⟨⟨b.val, hp b (SimpleGraph.Walk.end_mem_support p)⟩,
            (inducedOrdering_le_iff σ C ⟨b.val, hp b (SimpleGraph.Walk.end_mem_support p)⟩ u).mpr
              b.property⟩,
          q.length = p.length by
      obtain ⟨q, hqlen⟩ := hlift walkG hall
      have hsrc : (⟨⟨w.val, hall ⟨w.val, hleG⟩ (SimpleGraph.Walk.start_mem_support walkG)⟩,
          (inducedOrdering_le_iff σ C _ u).mpr hleG⟩ :
            { v : { x : V // x ∈ C } // σc.symm v ≤ σc.symm u }) =
          ⟨w, (inducedOrdering_le_iff σ C w u).mpr hleG⟩ := by
        ext; rfl
      have hdst : (⟨⟨σ (σ.symm u.val), hall ⟨σ (σ.symm u.val), by simp⟩
          (SimpleGraph.Walk.end_mem_support walkG)⟩,
          (inducedOrdering_le_iff σ C _ u).mpr (by simp)⟩ :
            { v : { x : V // x ∈ C } // σc.symm v ≤ σc.symm u }) =
          ⟨σc (σc.symm u), by simp⟩ := by
        ext; simp [σc]
      exact ⟨q.copy hsrc hdst, by simpa [SimpleGraph.Walk.length_copy, hqlen] using hodd⟩
    intro a b p
    induction p with
    | nil =>
      intro _
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons x y z hadj rest ih =>
      intro hp
      have hrest : ∀ t ∈ rest.support, t.val ∈ C := fun t ht => hp t (List.mem_cons_of_mem _ ht)
      obtain ⟨q, hqlen⟩ := ih hrest
      have hadj' : (revealedGraph Gc σc (σc.symm u)).Adj
          ⟨⟨x.val, hp x (SimpleGraph.Walk.start_mem_support _)⟩,
            (inducedOrdering_le_iff σ C ⟨x.val, hp x (SimpleGraph.Walk.start_mem_support _)⟩ u).mpr
              x.property⟩
          ⟨⟨y.val, hrest y (SimpleGraph.Walk.start_mem_support rest)⟩,
            (inducedOrdering_le_iff σ C ⟨y.val, hrest y (SimpleGraph.Walk.start_mem_support rest)⟩
              u).mpr y.property⟩ :=
        (revealedGraph_adj (G := Gc)).mpr ((revealedGraph_adj (G := G)).mp hadj)
      exact ⟨SimpleGraph.Walk.cons hadj' q, by simp [hqlen]⟩

/-- Component locality for `AdviceFirstFit`: restricting to a prefix-closed component `C` yields
identical vertex colors. -/
theorem adviceFirstFitColor_induce_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {p : V → Fin 2} {m : Fin (Fintype.card V)} {C : Finset V}
    (hC : IsPrefixClosedComponent G σ m C) (u : { v : V // v ∈ C }) :
    adviceFirstFitColor (G.induce (C : Set V)) (inducedOrdering σ C) (fun x => p x.val) u =
      adviceFirstFitColor G σ p u.val := by
  classical
  let σc := inducedOrdering σ C
  suffices h : ∀ (k : ℕ) (x : { v : V // v ∈ C }), (σc.symm x).val = k →
      adviceFirstFitColor (G.induce (C : Set V)) σc (fun y => p y.val) x =
        adviceFirstFitColor G σ p x.val by
    exact h (σc.symm u).val u rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hxk
    have hx1 := adviceFirstFitColor_eq (G.induce (C : Set V)) σc (fun y => p y.val) (σc.symm x)
    rw [σc.apply_symm_apply] at hx1
    have hx2 := adviceFirstFitColor_eq G σ p (σ.symm x.val)
    rw [σ.apply_symm_apply] at hx2
    rw [hx1, hx2]
    have hempty := earlierNeighbors_induce_eq_empty_iff hC x
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hempty.mp h1)).elim
    · exact (h1 (hempty.mpr h2)).elim
    · congr 1
      ext c
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hylt : σc.symm y < σc.symm x := (mem_earlierNeighbors.mp hy).1
        exact ⟨y.val, (mem_earlierNeighbors_induce_iff x y).mp hy,
          (ih (σc.symm y).val (by rw [← hxk]; exact hylt) y rfl).symm⟩
      · rintro ⟨w, hw, rfl⟩
        have hwC : w ∈ C := mem_of_mem_earlierNeighbors_of_isPrefixClosedComponent hC x.property hw
        have hw' : ⟨w, hwC⟩ ∈ earlierNeighbors (G.induce (C : Set V)) σc (σc.symm x) :=
          (mem_earlierNeighbors_induce_iff x ⟨w, hwC⟩).mpr hw
        have hylt : σc.symm ⟨w, hwC⟩ < σc.symm x := (mem_earlierNeighbors.mp hw').1
        exact ⟨⟨w, hwC⟩, hw',
          ih (σc.symm ⟨w, hwC⟩).val (by rw [← hxk]; exact hylt) ⟨w, hwC⟩ rfl⟩

/-- Component locality for `CBip`: restricting to a prefix-closed component `C` yields identical
vertex colors. -/
theorem cbipColor_induce_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {m : Fin (Fintype.card V)} {C : Finset V}
    (hC : IsPrefixClosedComponent G σ m C) (u : { v : V // v ∈ C }) :
    cbipColor (G.induce (C : Set V)) (inducedOrdering σ C) u = cbipColor G σ u.val := by
  classical
  let σc := inducedOrdering σ C
  suffices h : ∀ (k : ℕ) (x : { v : V // v ∈ C }), (σc.symm x).val = k →
      cbipColor (G.induce (C : Set V)) σc x = cbipColor G σ x.val by
    exact h (σc.symm u).val u rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hxk
    have hx1 := cbipColor_eq (G.induce (C : Set V)) σc (σc.symm x)
    rw [σc.apply_symm_apply] at hx1
    have hx2 := cbipColor_eq G σ (σ.symm x.val)
    rw [σ.apply_symm_apply] at hx2
    rw [hx1, hx2]
    congr 1
    ext c
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hylt : σc.symm y < σc.symm x := (mem_oppositeShore.mp hy).1
      exact ⟨y.val, (mem_oppositeShore_induce_iff hC x y).mp hy,
        (ih (σc.symm y).val (by rw [← hxk]; exact hylt) y rfl).symm⟩
    · rintro ⟨w, hw, rfl⟩
      have hwC : w ∈ C := mem_of_mem_oppositeShore_of_isPrefixClosedComponent hC x.property hw
      have hw' : ⟨w, hwC⟩ ∈ oppositeShore (G.induce (C : Set V)) σc (σc.symm x) :=
        (mem_oppositeShore_induce_iff hC x ⟨w, hwC⟩).mpr hw
      have hylt : σc.symm ⟨w, hwC⟩ < σc.symm x := (mem_oppositeShore.mp hw').1
      exact ⟨⟨w, hwC⟩, hw',
        ih (σc.symm ⟨w, hwC⟩).val (by rw [← hxk]; exact hylt) ⟨w, hwC⟩ rfl⟩

/-- Component locality for `AdviceCBip`: restricting to a prefix-closed component `C` yields
identical vertex colors. -/
theorem adviceCBipColor_induce_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {p : V → Fin 2} {m : Fin (Fintype.card V)} {C : Finset V}
    (hC : IsPrefixClosedComponent G σ m C) (u : { v : V // v ∈ C }) :
    adviceCBipColor (G.induce (C : Set V)) (inducedOrdering σ C) (fun x => p x.val) u =
      adviceCBipColor G σ p u.val := by
  classical
  let σc := inducedOrdering σ C
  suffices h : ∀ (k : ℕ) (x : { v : V // v ∈ C }), (σc.symm x).val = k →
      adviceCBipColor (G.induce (C : Set V)) σc (fun y => p y.val) x =
        adviceCBipColor G σ p x.val by
    exact h (σc.symm u).val u rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hxk
    have hx1 := adviceCBipColor_eq (G.induce (C : Set V)) σc (fun y => p y.val) (σc.symm x)
    rw [σc.apply_symm_apply] at hx1
    have hx2 := adviceCBipColor_eq G σ p (σ.symm x.val)
    rw [σ.apply_symm_apply] at hx2
    rw [hx1, hx2]
    have hempty := earlierNeighbors_induce_eq_empty_iff hC x
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hempty.mp h1)).elim
    · exact (h1 (hempty.mpr h2)).elim
    · congr 1
      ext c
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hylt : σc.symm y < σc.symm x := (mem_oppositeShore.mp hy).1
        exact ⟨y.val, (mem_oppositeShore_induce_iff hC x y).mp hy,
          (ih (σc.symm y).val (by rw [← hxk]; exact hylt) y rfl).symm⟩
      · rintro ⟨w, hw, rfl⟩
        have hwC : w ∈ C := mem_of_mem_oppositeShore_of_isPrefixClosedComponent hC x.property hw
        have hw' : ⟨w, hwC⟩ ∈ oppositeShore (G.induce (C : Set V)) σc (σc.symm x) :=
          (mem_oppositeShore_induce_iff hC x ⟨w, hwC⟩).mpr hw
        have hylt : σc.symm ⟨w, hwC⟩ < σc.symm x := (mem_oppositeShore.mp hw').1
        exact ⟨⟨w, hwC⟩, hw',
          ih (σc.symm ⟨w, hwC⟩).val (by rw [← hxk]; exact hylt) ⟨w, hwC⟩ rfl⟩

/-- Connected component of `w` inside `revealedGraph G σ m`, collected as a `Finset V`. -/
noncomputable def prefixComponent {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (m : Fin (Fintype.card V)) (w : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u =>
    ∃ (hu : σ.symm u ≤ m) (hw : σ.symm w ≤ m),
      (revealedGraph G σ m).Reachable ⟨u, hu⟩ ⟨w, hw⟩)

/-- Membership characterization for `prefixComponent`. -/
theorem mem_prefixComponent {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {m : Fin (Fintype.card V)} {w u : V} :
    u ∈ prefixComponent G σ m w ↔
      ∃ (hu : σ.symm u ≤ m) (hw : σ.symm w ≤ m),
        (revealedGraph G σ m).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  classical
  unfold prefixComponent
  simp

/-- Any vertex arriving at or before step `m` belongs to its own `prefixComponent`. -/
theorem self_mem_prefixComponent {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {m : Fin (Fintype.card V)} {w : V} (hw : σ.symm w ≤ m) :
    w ∈ prefixComponent G σ m w :=
  mem_prefixComponent.mpr ⟨hw, hw, SimpleGraph.Reachable.refl _⟩

/-- `prefixComponent G σ m w` is a prefix-closed component at step `m`. -/
theorem isPrefixClosedComponent_prefixComponent {V : Type*} [Fintype V]
    (G : SimpleGraph V) (σ : Fin (Fintype.card V) ≃ V) (m : Fin (Fintype.card V)) (w : V) :
    IsPrefixClosedComponent G σ m (prefixComponent G σ m w) := by
  refine ⟨fun u hu => (mem_prefixComponent.mp hu).1, fun u hu x hx hadj => ?_⟩
  rcases mem_prefixComponent.mp hu with ⟨hu_le, hw_le, hreach⟩
  have hadj' : (revealedGraph G σ m).Adj ⟨x, hx⟩ ⟨u, hu_le⟩ := revealedGraph_adj.mpr hadj
  exact mem_prefixComponent.mpr ⟨hx, hw_le, hadj'.reachable.trans hreach⟩

end Papers.arxiv_2405_18151

end
