module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Mui, "Coalescence Probabilities of
   Cycle Products", arXiv:2409.01415, https://arxiv.org/abs/2409.01415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01415.Defs
public import PaperLib.Combinatorics.MatrixTree.Eulerian
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Cycle Bijection Steps 1 and 2

This module defines the intermediate digraph, Eulerian-tour pair, wired-exit-tree, and
sequence-and-cycle structures from Section 3 of Holden Mui,
*Coalescence Probabilities of Cycle Products* (`arXiv:2409.01415`), and formalizes Steps 1 and 2
of the bijection:

- `DegreeDigraph`: balanced directed multigraphs on `Fin r` with `∑ i, s i` edges in which vertex
  `i` has in-degree and out-degree `s i`.
- `EulerianTourPairOnDigraph`: edge-relabeling orbits of pairs `(T₁, T₂)` of rooted Eulerian
  tours on a `DegreeDigraph r s` sharing the same starting edge.
- `WiredExitTreeStructure`: edge-relabeling orbits of `(D, v, w, π)` where `w` is a single-cycle
  vertex wiring and the last exits of `π` away from `v` form a `v`-rooted spanning
  in-arborescence.
- `SeqAndCycle`: pairs `(seq, cyc)` consisting of an injective `(r - 1)`-tuple of elements from
  `S = (i : Fin r) × Fin (s i)` and a single `(n - r + 1)`-cycle on the complement of `seq`.
- `lemma_bijectionstep1`: bijection
  `SeqColoredCycle (∑ i, s i) r s ≃ EulerianTourPairOnDigraph r s`.
- `lemma_bijectionstep2`: bijection
  `EulerianTourPairOnDigraph r s ≃ WiredExitTreeStructure r s`.

## Main declarations

- `Papers.arxiv_2409_01415.DegreeDigraph`,
  `Papers.arxiv_2409_01415.EulerianTourPairOnDigraph`,
  `Papers.arxiv_2409_01415.WiredExitTreeStructure`,
  `Papers.arxiv_2409_01415.SeqAndCycle`: intermediate and target combinatorial structures.
- `Papers.arxiv_2409_01415.lemma_bijectionstep1`: Step 1 bijection.
- `Papers.arxiv_2409_01415.lemma_bijectionstep2`: Step 2 bijection.

## Source correspondence

- `main.tex`:
  - `\label{lemma:bijectionstep1}`: `lemma_bijectionstep1`.
  - `\label{lemma:bijectionstep2}`: `lemma_bijectionstep2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_01415

open Equiv Equiv.Perm Finset DirectedMultigraph

section Helpers

private def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

private lemma finCast_finRotate {a b : ℕ} (h : a = b) (x : Fin a) :
    Fin.cast h (finRotate a x) = finRotate b (Fin.cast h x) := by
  subst h; rfl

private lemma finRotate_pow_zero {n : ℕ} [NeZero n] (k : Fin n) : (finRotate n ^ k.1) 0 = k := by
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero => exact Fin.ext rfl
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, ih (Nat.lt_of_succ_lt hm), finRotate_apply]
    exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hm])

private lemma permCongr_pow_apply {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (k : ℕ) (x : β) :
    ((e.permCongr σ) ^ k) x = e ((σ ^ k) (e.symm x)) := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]; simp

private lemma sum_pos_of_pos {r : ℕ} {s : Fin r → ℕ} (hr : 1 ≤ r) (hs : ∀ i : Fin r, 1 ≤ s i) :
    0 < ∑ i : Fin r, s i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact Finset.sum_pos (fun i _ ↦ hs i) Finset.univ_nonempty

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ a, p a ↔ q (e a)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card :=
  Finset.card_bij (fun a _ ↦ e a)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpq a).mp (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hpq (e.symm b)).mpr (by simpa using (Finset.mem_filter.mp hb).2)⟩, e.apply_symm_apply b⟩)

end Helpers

section DigraphAndRelabeling

/-- A degree-`(s₁, ..., sᵣ)` digraph: a directed multigraph on `Fin r` with `∑ i, s i` edges in
which every vertex `i` has both in-degree and out-degree equal to `s i`. -/
@[ext]
structure DegreeDigraph (r : ℕ) (s : Fin r → ℕ) where
  /-- Underlying directed multigraph on `Fin r` with `∑ i, s i` edges. -/
  graph : DirectedMultigraph (Fin r) (Fin (∑ i, s i))
  /-- Each vertex `i : Fin r` has in-degree `s i`. -/
  indeg_eq : ∀ i : Fin r, graph.indeg i = s i
  /-- Each vertex `i : Fin r` has out-degree `s i`. -/
  outdeg_eq : ∀ i : Fin r, graph.outdeg i = s i

/-- Every `DegreeDigraph r s` is balanced. -/
theorem DegreeDigraph.isBalanced {r : ℕ} {s : Fin r → ℕ} (D : DegreeDigraph r s) :
    D.graph.IsBalanced :=
  (D.graph.isBalanced_iff).mpr fun i ↦ (D.indeg_eq i).trans (D.outdeg_eq i).symm

/-- Every vertex in `DegreeDigraph r s` has positive out-degree when `∀ i, 1 ≤ s i`. -/
theorem DegreeDigraph.outdeg_pos {r : ℕ} {s : Fin r → ℕ} (D : DegreeDigraph r s)
    (hs : ∀ i : Fin r, 1 ≤ s i) (i : Fin r) : 0 < D.graph.outdeg i := by
  rw [D.outdeg_eq i]; exact hs i

noncomputable instance instFintypeDegreeDigraph (r : ℕ) (s : Fin r → ℕ) :
    Fintype (DegreeDigraph r s) := by
  classical
  exact Fintype.ofInjective (fun D ↦ (D.graph.src, D.graph.tgt)) fun D₁ D₂ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact DegreeDigraph.ext (DirectedMultigraph.ext h1 h2)

/-- Relabel the edges of a directed multigraph along `g : Equiv.Perm E`. -/
def relabelGraph {V E : Type*} (g : Equiv.Perm E) (G : DirectedMultigraph V E) :
    DirectedMultigraph V E where
  src e := G.src (g.symm e)
  tgt e := G.tgt (g.symm e)

@[simp] theorem relabelGraph_one {V E : Type*} (G : DirectedMultigraph V E) :
    relabelGraph (1 : Equiv.Perm E) G = G := rfl

@[simp] theorem relabelGraph_mul {V E : Type*} (g₁ g₂ : Equiv.Perm E)
    (G : DirectedMultigraph V E) :
    relabelGraph (g₁ * g₂) G = relabelGraph g₁ (relabelGraph g₂ G) := rfl

theorem mem_inEdges_relabelGraph {V E : Type*} [Fintype E] [DecidableEq V]
    (g : Equiv.Perm E) (G : DirectedMultigraph V E) (u : V) (e : E) :
    e ∈ (relabelGraph g G).inEdges u ↔ g.symm e ∈ G.inEdges u := by simp [relabelGraph]

theorem mem_outEdges_relabelGraph {V E : Type*} [Fintype E] [DecidableEq V]
    (g : Equiv.Perm E) (G : DirectedMultigraph V E) (u : V) (e : E) :
    e ∈ (relabelGraph g G).outEdges u ↔ g.symm e ∈ G.outEdges u := by simp [relabelGraph]

@[simp] theorem indeg_relabelGraph {V E : Type*} [Fintype E] [DecidableEq V]
    (g : Equiv.Perm E) (G : DirectedMultigraph V E) (u : V) :
    (relabelGraph g G).indeg u = G.indeg u :=
  card_filter_equiv g.symm _ _ fun _ ↦ Iff.rfl

@[simp] theorem outdeg_relabelGraph {V E : Type*} [Fintype E] [DecidableEq V]
    (g : Equiv.Perm E) (G : DirectedMultigraph V E) (u : V) :
    (relabelGraph g G).outdeg u = G.outdeg u :=
  card_filter_equiv g.symm _ _ fun _ ↦ Iff.rfl

/-- Relabel the edges of a `DegreeDigraph r s` along `g : Equiv.Perm (Fin (∑ i, s i))`. -/
def relabelDigraph {r : ℕ} {s : Fin r → ℕ} (g : Equiv.Perm (Fin (∑ i, s i)))
    (D : DegreeDigraph r s) : DegreeDigraph r s where
  graph := relabelGraph g D.graph
  indeg_eq i := (indeg_relabelGraph g D.graph i).trans (D.indeg_eq i)
  outdeg_eq i := (outdeg_relabelGraph g D.graph i).trans (D.outdeg_eq i)

@[simp] theorem relabelDigraph_one {r : ℕ} {s : Fin r → ℕ} (D : DegreeDigraph r s) :
    relabelDigraph 1 D = D := DegreeDigraph.ext rfl

@[simp] theorem relabelDigraph_mul {r : ℕ} {s : Fin r → ℕ}
    (g₁ g₂ : Equiv.Perm (Fin (∑ i, s i))) (D : DegreeDigraph r s) :
    relabelDigraph (g₁ * g₂) D = relabelDigraph g₁ (relabelDigraph g₂ D) := DegreeDigraph.ext rfl

/-- Transport a rooted Eulerian tour of `G` along edge relabeling `g : Equiv.Perm E`. -/
def relabelTour {V E : Type*} {G : DirectedMultigraph V E} (g : Equiv.Perm E)
    (T : G.RootedEulerianTour) : (relabelGraph g G).RootedEulerianTour where
  start := g T.start
  perm := g.permCongr T.perm
  isEulerianCycle :=
    ⟨by rw [Equiv.orbitCount_permCongr]; exact T.isEulerianCycle.1,
     fun e ↦ by simpa [relabelGraph] using T.isEulerianCycle.2 (g.symm e)⟩

@[simp] theorem relabelTour_one {V E : Type*} {G : DirectedMultigraph V E}
    (T : G.RootedEulerianTour) : relabelTour 1 T = T := by
  apply RootedEulerianTour.ext <;> simp [relabelTour]

@[simp] theorem relabelTour_mul {V E : Type*} {G : DirectedMultigraph V E}
    (g₁ g₂ : Equiv.Perm E) (T : G.RootedEulerianTour) :
    relabelTour (g₁ * g₂) T = relabelTour g₁ (relabelTour g₂ T) := by
  apply RootedEulerianTour.ext
  · rfl
  · ext e; simp [relabelTour, Perm.mul_apply]

/-- Transport a vertex wiring of `G` along edge relabeling `g : Equiv.Perm E`. -/
def relabelWiring {V E : Type*} [Fintype E] [DecidableEq V] {G : DirectedMultigraph V E}
    (g : Equiv.Perm E) (w : G.Wiring) : (relabelGraph g G).Wiring := fun u ↦
  { toFun := fun e ↦ ⟨g (w u ⟨g.symm e.1, (mem_inEdges_relabelGraph g G u e.1).mp e.2⟩).1,
      (mem_outEdges_relabelGraph g G u _).mpr
        (by simp [(w u ⟨g.symm e.1, (mem_inEdges_relabelGraph g G u e.1).mp e.2⟩).2])⟩
    invFun := fun e' ↦
      ⟨g ((w u).symm ⟨g.symm e'.1, (mem_outEdges_relabelGraph g G u e'.1).mp e'.2⟩).1,
       (mem_inEdges_relabelGraph g G u _).mpr
         (by simp [((w u).symm ⟨g.symm e'.1, (mem_outEdges_relabelGraph g G u e'.1).mp e'.2⟩).2])⟩
    left_inv := fun e ↦ Subtype.ext <| by
      have h : (⟨g.symm (g (w u ⟨g.symm e.1,
          (mem_inEdges_relabelGraph g G u e.1).mp e.2⟩).1),
          by simp [(w u ⟨g.symm e.1, (mem_inEdges_relabelGraph g G u e.1).mp e.2⟩).2]⟩ :
          G.outEdges u) =
          w u ⟨g.symm e.1, (mem_inEdges_relabelGraph g G u e.1).mp e.2⟩ :=
        Subtype.ext (g.symm_apply_apply _)
      dsimp only; rw [h, (w u).symm_apply_apply, g.apply_symm_apply]
    right_inv := fun e' ↦ Subtype.ext <| by
      have h : (⟨g.symm (g ((w u).symm ⟨g.symm e'.1,
          (mem_outEdges_relabelGraph g G u e'.1).mp e'.2⟩).1),
          by simp [((w u).symm ⟨g.symm e'.1, (mem_outEdges_relabelGraph g G u e'.1).mp e'.2⟩).2]⟩ :
          G.inEdges u) =
          (w u).symm ⟨g.symm e'.1, (mem_outEdges_relabelGraph g G u e'.1).mp e'.2⟩ :=
        Subtype.ext (g.symm_apply_apply _)
      dsimp only; rw [h, (w u).apply_symm_apply, g.apply_symm_apply] }

theorem permOfWiring_relabelWiring {V E : Type*} [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (g : Equiv.Perm E) (w : G.Wiring) :
    (relabelGraph g G).permOfWiring (relabelWiring g w) = g.permCongr (G.permOfWiring w) := by
  ext e
  rw [permOfWiring_apply, Equiv.permCongr_apply, permOfWiring_apply]
  simp only [relabelWiring, relabelGraph]
  rfl

/-- Transport an exit ordering of `G` along edge relabeling `g : Equiv.Perm E`. -/
def relabelExitOrder {V E : Type*} [Fintype E] [DecidableEq V] {G : DirectedMultigraph V E}
    (g : Equiv.Perm E) (π : G.ExitOrdering) : (relabelGraph g G).ExitOrdering := fun u ↦
  let hdeg := outdeg_relabelGraph g G u
  { toFun := fun i ↦ ⟨g (π u (Fin.cast hdeg i)).1,
      (mem_outEdges_relabelGraph g G u _).mpr (by simp [(π u (Fin.cast hdeg i)).2])⟩
    invFun := fun e ↦
      Fin.cast hdeg.symm ((π u).symm ⟨g.symm e.1, (mem_outEdges_relabelGraph g G u e.1).mp e.2⟩)
    left_inv := fun i ↦ Fin.ext <| by
      have h : (⟨g.symm (g (π u (Fin.cast hdeg i)).1),
          by simp [(π u (Fin.cast hdeg i)).2]⟩ : G.outEdges u) =
          π u (Fin.cast hdeg i) := Subtype.ext (g.symm_apply_apply _)
      dsimp only; rw [h, (π u).symm_apply_apply]; rfl
    right_inv := fun e ↦ Subtype.ext <| by
      have h : Fin.cast hdeg (Fin.cast hdeg.symm
          ((π u).symm ⟨g.symm e.1, (mem_outEdges_relabelGraph g G u e.1).mp e.2⟩)) =
          (π u).symm ⟨g.symm e.1, (mem_outEdges_relabelGraph g G u e.1).mp e.2⟩ := Fin.ext rfl
      dsimp only; rw [h, (π u).apply_symm_apply, g.apply_symm_apply] }

theorem lastExits_relabelExitOrder {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : DirectedMultigraph V E} (g : Equiv.Perm E)
    (hpos : ∀ u : V, 0 < G.outdeg u) (hpos' : ∀ u : V, 0 < (relabelGraph g G).outdeg u)
    (π : G.ExitOrdering) (v : V) :
    (relabelGraph g G).lastExits hpos' (relabelExitOrder g π) v =
      (G.lastExits hpos π v).image g := by
  ext e
  simp only [mem_lastExits, relabelExitOrder, lastExit_def, Equiv.coe_fn_mk, Finset.mem_image]
  constructor
  · rintro ⟨u, huv, rfl⟩
    refine ⟨(π u ⟨G.outdeg u - 1, Nat.sub_lt (hpos u) Nat.one_pos⟩).1, ⟨u, huv, rfl⟩, ?_⟩
    have hidx : Fin.cast (outdeg_relabelGraph g G u)
        ⟨(relabelGraph g G).outdeg u - 1, Nat.sub_lt (hpos' u) Nat.one_pos⟩ =
        ⟨G.outdeg u - 1, Nat.sub_lt (hpos u) Nat.one_pos⟩ :=
      Fin.ext (by dsimp only [Fin.val_cast]; rw [outdeg_relabelGraph])
    exact congrArg (fun x ↦ g (π u x).1) hidx.symm
  · rintro ⟨e', ⟨u, huv, rfl⟩, rfl⟩
    refine ⟨u, huv, ?_⟩
    have hidx : Fin.cast (outdeg_relabelGraph g G u)
        ⟨(relabelGraph g G).outdeg u - 1, Nat.sub_lt (hpos' u) Nat.one_pos⟩ =
        ⟨G.outdeg u - 1, Nat.sub_lt (hpos u) Nat.one_pos⟩ :=
      Fin.ext (by dsimp only [Fin.val_cast]; rw [outdeg_relabelGraph])
    exact congrArg (fun x ↦ g (π u x).1) hidx

theorem isInArborescence_lastExits_relabel {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : DirectedMultigraph V E} (g : Equiv.Perm E)
    (hpos : ∀ u : V, 0 < G.outdeg u) (hpos' : ∀ u : V, 0 < (relabelGraph g G).outdeg u)
    (π : G.ExitOrdering) (v : V)
    (harb : G.IsInArborescence v (G.lastExits hpos π v)) :
    (relabelGraph g G).IsInArborescence v
      ((relabelGraph g G).lastExits hpos' (relabelExitOrder g π) v) := by
  rw [lastExits_relabelExitOrder g hpos hpos' π v]
  refine ⟨fun e he ↦ ?_, fun u hu ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    simpa [relabelGraph] using harb.1 e' he'
  · obtain ⟨e₀, ⟨he₀, hsrc₀⟩, huniq⟩ := harb.2.1 u hu
    refine ⟨g e₀, ⟨Finset.mem_image_of_mem g he₀, by simpa [relabelGraph] using hsrc₀⟩, ?_⟩
    rintro e ⟨he, hsrc⟩; obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    rw [huniq e' ⟨he', by simpa [relabelGraph] using hsrc⟩]
  · suffices ∀ a b, G.ReachesIn (G.lastExits hpos π v) a b →
        (relabelGraph g G).ReachesIn ((G.lastExits hpos π v).image g) a b from
      this u v (harb.2.2 u)
    intro a b hab
    induction hab with
    | refl => exact ReachesIn.refl _ _ _
    | @tail b c _ hbc ih =>
      obtain ⟨e, he, hs, ht⟩ := hbc
      exact ih.tail ⟨g e, Finset.mem_image_of_mem g he,
        by simpa [relabelGraph] using hs, by simpa [relabelGraph] using ht⟩

end DigraphAndRelabeling

section BijectionStructures

/-- Edge-labeled pair of rooted Eulerian tours with the same starting edge on `DegreeDigraph r s`.
-/
@[ext]
structure LabeledEulerianTourPair (r : ℕ) (s : Fin r → ℕ) where
  /-- Underlying degree-`(s₁, ..., sᵣ)` directed multigraph. -/
  digraph : DegreeDigraph r s
  /-- First rooted Eulerian tour. -/
  tour₁ : digraph.graph.RootedEulerianTour
  /-- Second rooted Eulerian tour. -/
  tour₂ : digraph.graph.RootedEulerianTour
  /-- Both tours share the same starting edge. -/
  start_eq : tour₁.start = tour₂.start

noncomputable instance instFintypeLabeledEulerianTourPair (r : ℕ) (s : Fin r → ℕ) :
    Fintype (LabeledEulerianTourPair r s) := by
  classical
  exact Fintype.ofInjective (fun P ↦ (⟨P.digraph, P.tour₁, P.tour₂⟩ :
    Σ D : DegreeDigraph r s, D.graph.RootedEulerianTour × D.graph.RootedEulerianTour))
    fun P₁ P₂ h ↦ by
      cases P₁; cases P₂; simp only [Sigma.mk.injEq] at h; obtain ⟨rfl, h12⟩ := h
      rw [heq_eq_eq] at h12; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12; rfl

private lemma labeledEulerianTourPair_eq_of_eq {r : ℕ} {s : Fin r → ℕ}
    {P₁ P₂ : LabeledEulerianTourPair r s} (hD : P₁.digraph = P₂.digraph)
    (hstart : P₁.tour₁.start = P₂.tour₁.start)
    (hperm₁ : P₁.tour₁.perm = P₂.tour₁.perm)
    (hperm₂ : P₁.tour₂.perm = P₂.tour₂.perm) : P₁ = P₂ := by
  cases P₁ with | mk D₁ T₁₁ T₁₂ hs₁ =>
  cases P₂ with | mk D₂ T₂₁ T₂₂ hs₂ =>
  dsimp only at hD hstart hperm₁ hperm₂; subst hD
  have h1 : T₁₁ = T₂₁ := RootedEulerianTour.ext hstart hperm₁
  have h2 : T₁₂ = T₂₂ := RootedEulerianTour.ext (hs₁.symm.trans (hstart.trans hs₂)) hperm₂
  subst h1; subst h2; rfl

/-- Edge-relabeling action of `Equiv.Perm (Fin (∑ i, s i))` on `LabeledEulerianTourPair r s`. -/
def relabelTourPair {r : ℕ} {s : Fin r → ℕ} (g : Equiv.Perm (Fin (∑ i, s i)))
    (P : LabeledEulerianTourPair r s) : LabeledEulerianTourPair r s where
  digraph := relabelDigraph g P.digraph
  tour₁ := relabelTour g P.tour₁
  tour₂ := relabelTour g P.tour₂
  start_eq := congrArg g P.start_eq

theorem relabelTourPair_one {r : ℕ} {s : Fin r → ℕ} (P : LabeledEulerianTourPair r s) :
    relabelTourPair 1 P = P :=
  labeledEulerianTourPair_eq_of_eq (relabelDigraph_one _) rfl rfl rfl

theorem relabelTourPair_mul {r : ℕ} {s : Fin r → ℕ} (g₁ g₂ : Equiv.Perm (Fin (∑ i, s i)))
    (P : LabeledEulerianTourPair r s) :
    relabelTourPair (g₁ * g₂) P = relabelTourPair g₁ (relabelTourPair g₂ P) :=
  labeledEulerianTourPair_eq_of_eq (relabelDigraph_mul _ _ _) rfl (by ext; rfl) (by ext; rfl)

/-- Orbit equivalence relation on `LabeledEulerianTourPair r s` under `Equiv.Perm (Fin (∑ i, s i))`.
-/
def tourPairSetoid (r : ℕ) (s : Fin r → ℕ) : Setoid (LabeledEulerianTourPair r s) where
  r P₁ P₂ := ∃ g : Equiv.Perm (Fin (∑ i, s i)), relabelTourPair g P₁ = P₂
  iseqv :=
    { refl := fun P ↦ ⟨1, relabelTourPair_one P⟩
      symm := by
        rintro P₁ P₂ ⟨g, rfl⟩
        exact ⟨g⁻¹, by simp [← relabelTourPair_mul, relabelTourPair_one]⟩
      trans := by
        rintro P₁ P₂ P₃ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
        exact ⟨g₂ * g₁, relabelTourPair_mul g₂ g₁ P₁⟩ }

/-- Ordered pairs of Eulerian tours with the same starting edge on degree-`(s₁, ..., sᵣ)` digraphs
(up to edge relabeling). -/
def EulerianTourPairOnDigraph (r : ℕ) (s : Fin r → ℕ) : Type :=
  Quotient (tourPairSetoid r s)

noncomputable instance instFintypeEulerianTourPairOnDigraph (r : ℕ) (s : Fin r → ℕ) :
    Fintype (EulerianTourPairOnDigraph r s) := by
  classical
  exact Quotient.fintype (tourPairSetoid r s)

/-- Edge-labeled structure consisting of a `DegreeDigraph r s`, root vertex `v`, single-cycle
wiring `w`, and exit ordering `π` whose last exits form a `v`-rooted spanning in-arborescence. -/
@[ext]
structure LabeledWiredExitTree (r : ℕ) (s : Fin r → ℕ) where
  /-- Underlying degree-`(s₁, ..., sᵣ)` directed multigraph. -/
  digraph : DegreeDigraph r s
  /-- Distinguished root vertex `v ∈ Fin r`. -/
  root : Fin r
  /-- Incoming-to-outgoing edge pairing at every vertex. -/
  wiring : digraph.graph.Wiring
  /-- Outgoing edge ordering at every vertex. -/
  exitOrder : digraph.graph.ExitOrdering
  /-- The wiring induces a single cycle on the edge set. -/
  isSingleCycle_wiring : TauCeti.orbitCount (digraph.graph.permOfWiring wiring) = 1
  /-- Every vertex has positive out-degree. -/
  outdeg_pos : ∀ i : Fin r, 0 < digraph.graph.outdeg i
  /-- The last exits away from `root` form a `root`-rooted spanning in-arborescence. -/
  isInArborescence_lastExits :
    digraph.graph.IsInArborescence root (digraph.graph.lastExits outdeg_pos exitOrder root)

theorem LabeledWiredExitTree.ext_of_eq {r : ℕ} {s : Fin r → ℕ}
    {W₁ W₂ : LabeledWiredExitTree r s} (hD : W₁.digraph = W₂.digraph) (hr : W₁.root = W₂.root)
    (hw : W₁.digraph.graph.permOfWiring W₁.wiring = W₂.digraph.graph.permOfWiring W₂.wiring)
    (hπ : ∀ u i, (W₁.exitOrder u i).1 = (W₂.exitOrder u (Fin.cast (by rw [hD]) i)).1) :
    W₁ = W₂ := by
  cases W₁ with | mk D₁ v₁ w₁ π₁ hcyc₁ hpos₁ harb₁ =>
  cases W₂ with | mk D₂ v₂ w₂ π₂ hcyc₂ hpos₂ harb₂ =>
  dsimp only at hD hr hw hπ; subst hD; subst hr
  have hw_eq : w₁ = w₂ := D₁.graph.wiringEquivPerm.injective (Subtype.ext hw)
  have hπ_eq : π₁ = π₂ := funext fun u ↦ Equiv.ext fun i ↦ Subtype.ext (hπ u i)
  subst hw_eq; subst hπ_eq; rfl

noncomputable instance instFintypeLabeledWiredExitTree (r : ℕ) (s : Fin r → ℕ) :
    Fintype (LabeledWiredExitTree r s) := by
  classical
  exact Fintype.ofInjective (fun W ↦ (⟨W.digraph, W.root, W.wiring, W.exitOrder⟩ :
    Σ D : DegreeDigraph r s, Fin r × D.graph.Wiring × D.graph.ExitOrdering))
    fun W₁ W₂ h ↦ by
      cases W₁; cases W₂; simp only [Sigma.mk.injEq] at h; obtain ⟨rfl, hrest⟩ := h
      rw [heq_eq_eq] at hrest; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hrest; rfl

/-- Edge-relabeling action of `Equiv.Perm (Fin (∑ i, s i))` on `LabeledWiredExitTree r s`. -/
def relabelWiredExitTree {r : ℕ} {s : Fin r → ℕ} (g : Equiv.Perm (Fin (∑ i, s i)))
    (W : LabeledWiredExitTree r s) : LabeledWiredExitTree r s where
  digraph := relabelDigraph g W.digraph
  root := W.root
  wiring := relabelWiring g W.wiring
  exitOrder := relabelExitOrder g W.exitOrder
  isSingleCycle_wiring := by
    change TauCeti.orbitCount ((relabelGraph g W.digraph.graph).permOfWiring
      (relabelWiring g W.wiring)) = 1
    rw [permOfWiring_relabelWiring, Equiv.orbitCount_permCongr]; exact W.isSingleCycle_wiring
  outdeg_pos i := by
    rw [(relabelDigraph g W.digraph).outdeg_eq i, ← W.digraph.outdeg_eq i]; exact W.outdeg_pos i
  isInArborescence_lastExits :=
    isInArborescence_lastExits_relabel g W.outdeg_pos _ W.exitOrder W.root
      W.isInArborescence_lastExits

theorem relabelWiredExitTree_one {r : ℕ} {s : Fin r → ℕ} (W : LabeledWiredExitTree r s) :
    relabelWiredExitTree 1 W = W := by
  cases W; rfl

theorem relabelWiredExitTree_mul {r : ℕ} {s : Fin r → ℕ} (g₁ g₂ : Equiv.Perm (Fin (∑ i, s i)))
    (W : LabeledWiredExitTree r s) :
    relabelWiredExitTree (g₁ * g₂) W = relabelWiredExitTree g₁ (relabelWiredExitTree g₂ W) := by
  cases W; rfl

/-- Orbit equivalence relation on `LabeledWiredExitTree r s` under `Equiv.Perm (Fin (∑ i, s i))`.
-/
def wiredExitTreeSetoid (r : ℕ) (s : Fin r → ℕ) : Setoid (LabeledWiredExitTree r s) where
  r W₁ W₂ := ∃ g : Equiv.Perm (Fin (∑ i, s i)), relabelWiredExitTree g W₁ = W₂
  iseqv :=
    { refl := fun W ↦ ⟨1, relabelWiredExitTree_one W⟩
      symm := by
        rintro W₁ W₂ ⟨g, rfl⟩
        exact ⟨g⁻¹, by simp [← relabelWiredExitTree_mul, relabelWiredExitTree_one]⟩
      trans := by
        rintro W₁ W₂ W₃ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
        exact ⟨g₂ * g₁, relabelWiredExitTree_mul g₂ g₁ W₁⟩ }

/-- Degree-`(s₁, ..., sᵣ)` digraphs equipped with a root vertex `v`, single-cycle vertex wiring,
and exit ordering whose last exits form a `v`-rooted spanning in-arborescence (up to edge
relabeling). -/
def WiredExitTreeStructure (r : ℕ) (s : Fin r → ℕ) : Type :=
  Quotient (wiredExitTreeSetoid r s)

noncomputable instance instFintypeWiredExitTreeStructure (r : ℕ) (s : Fin r → ℕ) :
    Fintype (WiredExitTreeStructure r s) := by
  classical
  exact Quotient.fintype (wiredExitTreeSetoid r s)

/-- Arrangements of `S = (i : Fin r) × Fin (s i)` into an injective `(r - 1)`-term sequence and a
single `(n - r + 1)`-element cycle on the remaining elements. -/
@[ext]
structure SeqAndCycle {r : ℕ} (s : Fin r → ℕ) where
  /-- Injective `(r - 1)`-tuple of distinct elements of `(i : Fin r) × Fin (s i)`. -/
  seq : Fin (r - 1) ↪ (i : Fin r) × Fin (s i)
  /-- Single-cycle permutation on the elements not appearing in `seq`. -/
  cyc : Equiv.Perm {x : (i : Fin r) × Fin (s i) // x ∉ Set.range seq}
  /-- Certificate that `cyc` consists of a single cycle. -/
  isSingleCycle : TauCeti.orbitCount cyc = 1

noncomputable instance instFintypeSeqAndCycle {r : ℕ} (s : Fin r → ℕ) :
    Fintype (SeqAndCycle s) := by
  classical
  exact Fintype.ofInjective
    (fun X ↦ (⟨X.seq, X.cyc⟩ :
      Σ seq : Fin (r - 1) ↪ (i : Fin r) × Fin (s i),
        Equiv.Perm {x : (i : Fin r) × Fin (s i) // x ∉ Set.range seq}))
    fun X₁ X₂ h ↦ by
      cases X₁; cases X₂; simp only [Sigma.mk.injEq] at h; obtain ⟨rfl, hcyc⟩ := h
      rw [heq_eq_eq] at hcyc; subst hcyc; rfl

end BijectionStructures

section Step1

private noncomputable def tourPermOfFin {V : Type*} {m : ℕ} {G : DirectedMultigraph V (Fin m)}
    {σ : Equiv.Perm (Fin m)} (hσ : G.IsEulerianCycle σ) (e₀ : Fin m) : Equiv.Perm (Fin m) :=
  (finCastEquiv (Fintype.card_fin m).symm).trans (tourEdgeEquiv hσ e₀)

private lemma tourPermOfFin_apply {V : Type*} {m : ℕ} {G : DirectedMultigraph V (Fin m)}
    {σ : Equiv.Perm (Fin m)} (hσ : G.IsEulerianCycle σ) (e₀ k : Fin m) :
    tourPermOfFin hσ e₀ k = (σ ^ k.1) e₀ := rfl

private lemma tourPermOfFin_zero {V : Type*} {m : ℕ} {G : DirectedMultigraph V (Fin m)}
    {σ : Equiv.Perm (Fin m)} (hσ : G.IsEulerianCycle σ) (e₀ : Fin m) (hm : 0 < m) :
    tourPermOfFin hσ e₀ ⟨0, hm⟩ = e₀ := tourEdgeEquiv_zero hσ e₀ (by simpa using hm)

private lemma tourPermOfFin_permCongr {V : Type*} {m : ℕ} {G : DirectedMultigraph V (Fin m)}
    {σ : Equiv.Perm (Fin m)} (hσ : G.IsEulerianCycle σ) (e₀ : Fin m) :
    (tourPermOfFin hσ e₀).permCongr (finRotate m) = σ := by
  ext e
  have h := congrFun (congrArg DFunLike.coe (tourEdgeEquiv_permCongr_finRotate hσ e₀)) e
  simp only [tourPermOfFin, finCastEquiv, Equiv.permCongr_apply, Equiv.trans_apply,
    Equiv.symm_trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at h ⊢
  have hcast :
      Fin.cast (Fintype.card_fin m).symm
          (Fin.cast (Fintype.card_fin m) ((tourEdgeEquiv hσ e₀).symm e)) =
        (tourEdgeEquiv hσ e₀).symm e :=
    Fin.ext rfl
  rw [finCast_finRotate (Fintype.card_fin m).symm, hcast]
  exact congrArg Fin.val h

private def CanonicalTourPair (r : ℕ) (s : Fin r → ℕ) [NeZero (∑ i, s i)] : Type :=
  {P : LabeledEulerianTourPair r s //
    P.tour₁.start = 0 ∧ P.tour₁.perm = finRotate (∑ i, s i)}

private noncomputable def canonicalTourPairEquivQuotient {r : ℕ} {s : Fin r → ℕ}
    [NeZero (∑ i, s i)] :
    CanonicalTourPair r s ≃ EulerianTourPairOnDigraph r s where
  toFun P := Quotient.mk (tourPairSetoid r s) P.1
  invFun := Quotient.lift
    (fun P : LabeledEulerianTourPair r s ↦
      let φ := tourPermOfFin P.tour₁.isEulerianCycle P.tour₁.start
      ⟨relabelTourPair φ.symm P,
        by
          change φ.symm P.tour₁.start = 0
          rw [← tourPermOfFin_zero P.tour₁.isEulerianCycle P.tour₁.start (NeZero.pos _),
            φ.symm_apply_apply]; rfl,
        by
          change φ.symm.permCongr P.tour₁.perm = finRotate (∑ i, s i)
          rw [← tourPermOfFin_permCongr P.tour₁.isEulerianCycle P.tour₁.start]
          dsimp only [φ]
          ext k; simp⟩)
    (by
      rintro P₁ P₂ ⟨g, rfl⟩; apply Subtype.ext
      let φ₁ := tourPermOfFin P₁.tour₁.isEulerianCycle P₁.tour₁.start
      let φ₂ := tourPermOfFin (relabelTourPair g P₁).tour₁.isEulerianCycle
        (relabelTourPair g P₁).tour₁.start
      have hφ₂ : φ₂ = g * φ₁ := by
        ext k; simp only [φ₁, φ₂, tourPermOfFin_apply, Perm.mul_apply, relabelTourPair, relabelTour]
        rw [permCongr_pow_apply, g.symm_apply_apply]
      have hinv : (g * φ₁).symm = φ₁.symm * g⁻¹ := by
        rw [← Perm.inv_def, mul_inv_rev]; rfl
      dsimp only
      change relabelTourPair φ₁.symm P₁ = relabelTourPair φ₂.symm (relabelTourPair g P₁)
      rw [hφ₂, hinv, relabelTourPair_mul, ← relabelTourPair_mul g⁻¹ g P₁,
        inv_mul_cancel, relabelTourPair_one])
  left_inv P := Subtype.ext <| by
    obtain ⟨P, hstart, hperm⟩ := P
    change relabelTourPair (tourPermOfFin P.tour₁.isEulerianCycle P.tour₁.start).symm P = P
    have hφ_id : tourPermOfFin P.tour₁.isEulerianCycle P.tour₁.start = 1 := by
      ext k; simp only [tourPermOfFin_apply, hstart, hperm, Perm.one_apply]
      exact congrArg Fin.val (finRotate_pow_zero k)
    rw [hφ_id, ← Perm.inv_def, inv_one, relabelTourPair_one]
  right_inv := Quotient.ind fun P ↦ Quotient.sound
    ⟨tourPermOfFin P.tour₁.isEulerianCycle P.tour₁.start, by
      change relabelTourPair (tourPermOfFin P.tour₁.isEulerianCycle P.tour₁.start)
        (relabelTourPair (tourPermOfFin P.tour₁.isEulerianCycle P.tour₁.start).symm P) = P
      rw [← relabelTourPair_mul, ← Perm.inv_def, mul_inv_cancel, relabelTourPair_one]⟩

private noncomputable def cycleToFinPerm {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    (hσ : TauCeti.orbitCount σ = 1) : Equiv.Perm (Fin n) :=
  let G0 : DirectedMultigraph (Fin 1) (Fin n) := ⟨fun _ ↦ 0, fun _ ↦ 0⟩
  tourPermOfFin (G := G0) ⟨hσ, fun _ ↦ rfl⟩ 0

private lemma cycleToFinPerm_zero {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    (hσ : TauCeti.orbitCount σ = 1) : cycleToFinPerm σ hσ 0 = 0 :=
  tourPermOfFin_zero _ 0 (NeZero.pos n)

private lemma cycleToFinPerm_permCongr {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    (hσ : TauCeti.orbitCount σ = 1) :
    (cycleToFinPerm σ hσ).permCongr (finRotate n) = σ :=
  tourPermOfFin_permCongr ⟨hσ, fun _ ↦ rfl⟩ 0

private lemma cycleToFinPerm_eq_of_permCongr {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    (hσ : TauCeti.orbitCount σ = 1) (ψ : Equiv.Perm (Fin n)) (hψ0 : ψ 0 = 0)
    (hrot : ψ.permCongr (finRotate n) = σ) : cycleToFinPerm σ hσ = ψ := by
  ext k; dsimp only [cycleToFinPerm]
  simp only [tourPermOfFin_apply, ← hrot, permCongr_pow_apply]
  have hs0 : ψ.symm 0 = 0 := ψ.symm_apply_eq.mpr hψ0.symm
  rw [hs0, finRotate_pow_zero]

private noncomputable def seqColoredCycleToCanonical {r : ℕ} {s : Fin r → ℕ} [NeZero (∑ i, s i)]
    (C : SeqColoredCycle (∑ i, s i) r s) :
    CanonicalTourPair r s := by
  let n := ∑ i, s i
  have hn_pos : 0 < n := NeZero.pos n
  let ψ := cycleToFinPerm C.cycle.perm C.cycle.isSingleCycle
  let G : DirectedMultigraph (Fin r) (Fin n) :=
    ⟨fun k ↦ C.cycle.color (ψ k), fun k ↦ C.cycle.color (C.cycle.perm (ψ k))⟩
  have hG_deg : ∀ i : Fin r, G.indeg i = s i ∧ G.outdeg i = s i := fun i ↦ by
    rw [← C.color_card i, indeg_def, outdeg_def]
    exact ⟨card_filter_equiv (ψ.trans C.cycle.perm) _ _ fun _ ↦ Iff.rfl,
      card_filter_equiv ψ _ _ fun _ ↦ Iff.rfl⟩
  let D : DegreeDigraph r s := ⟨G, fun i ↦ (hG_deg i).1, fun i ↦ (hG_deg i).2⟩
  have hT₁ : G.IsEulerianCycle (finRotate n) := by
    refine ⟨?_, fun k ↦ ?_⟩
    · rw [TauCeti.orbitCount_finRotate]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hn_pos.ne'
    · change C.cycle.color (C.cycle.perm (ψ k)) = C.cycle.color (ψ (finRotate n k))
      have hrot := congrFun (congrArg DFunLike.coe
        (cycleToFinPerm_permCongr C.cycle.perm C.cycle.isSingleCycle)) (ψ k)
      simp only [Equiv.permCongr_apply, ψ] at hrot
      rw [← hrot, ψ.symm_apply_apply]
  have hT₂ : G.IsEulerianCycle (ψ.symm.permCongr (finRotate n)) := by
    refine ⟨?_, fun k ↦ ?_⟩
    · rw [Equiv.orbitCount_permCongr, TauCeti.orbitCount_finRotate]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hn_pos.ne'
    · change C.cycle.color (C.cycle.perm (ψ k)) =
        C.cycle.color (ψ (ψ.symm.permCongr (finRotate n) k))
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      have hm := C.cycle.monochromatic_mul (finRotate n (ψ k))
      dsimp only [n] at hm ⊢
      simp only [stdCycle_def, Perm.mul_apply, Equiv.symm_apply_apply] at hm
      exact hm
  exact ⟨⟨D, ⟨0, finRotate n, hT₁⟩, ⟨0, ψ.symm.permCongr (finRotate n), hT₂⟩, rfl⟩, rfl, rfl⟩

private lemma seqColoredCycleToCanonical_src {r : ℕ} {s : Fin r → ℕ} [NeZero (∑ i, s i)]
    (C : SeqColoredCycle (∑ i, s i) r s) (k : Fin (∑ i, s i)) :
    (seqColoredCycleToCanonical C).1.digraph.graph.src k =
      C.cycle.color (cycleToFinPerm C.cycle.perm C.cycle.isSingleCycle k) := rfl

private lemma seqColoredCycleToCanonical_tgt {r : ℕ} {s : Fin r → ℕ} [NeZero (∑ i, s i)]
    (C : SeqColoredCycle (∑ i, s i) r s) (k : Fin (∑ i, s i)) :
    (seqColoredCycleToCanonical C).1.digraph.graph.tgt k =
      C.cycle.color (C.cycle.perm (cycleToFinPerm C.cycle.perm C.cycle.isSingleCycle k)) := rfl

private lemma seqColoredCycleToCanonical_tour₂_perm {r : ℕ} {s : Fin r → ℕ} [NeZero (∑ i, s i)]
    (C : SeqColoredCycle (∑ i, s i) r s) :
    (seqColoredCycleToCanonical C).1.tour₂.perm =
      (cycleToFinPerm C.cycle.perm C.cycle.isSingleCycle).symm.permCongr
        (finRotate (∑ i, s i)) := rfl

private noncomputable def canonicalToSeqColoredCycle {r : ℕ} {s : Fin r → ℕ} [NeZero (∑ i, s i)]
    (hs : ∀ i : Fin r, 1 ≤ s i) (P : CanonicalTourPair r s) :
    SeqColoredCycle (∑ i, s i) r s := by
  let n := ∑ i, s i
  have hn_pos : 0 < n := NeZero.pos n
  let ψ := (cycleToFinPerm P.1.tour₂.perm P.1.tour₂.isEulerianCycle.1).symm
  have hT₂_perm : P.1.tour₂.perm = ψ.symm.permCongr (finRotate n) := by
    simpa [ψ] using (cycleToFinPerm_permCongr P.1.tour₂.perm P.1.tour₂.isEulerianCycle.1).symm
  let σ := ψ.permCongr (finRotate n)
  have hσ_cyc : TauCeti.orbitCount σ = 1 := by
    rw [Equiv.orbitCount_permCongr, TauCeti.orbitCount_finRotate]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hn_pos.ne'
  let color : Fin n → Fin r := fun m ↦ P.1.digraph.graph.src (ψ.symm m)
  have hmono : ∀ x : Fin n, color ((σ * stdCycle n) x) = color x := fun x ↦ by
    let y := ψ.symm ((finRotate n).symm x)
    have h1 := P.1.tour₁.isEulerianCycle.2 y
    have h2 := P.1.tour₂.isEulerianCycle.2 y
    rw [P.2.2] at h1; rw [hT₂_perm] at h2
    simp only [color, σ, stdCycle_def, Perm.mul_apply, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply, y] at h1 h2 ⊢
    dsimp only [n] at h1 h2 ⊢
    exact h1.symm.trans h2
  have hcard : ∀ i : Fin r, (Finset.univ.filter fun x ↦ color x = i).card = s i := fun i ↦ by
    rw [← P.1.digraph.outdeg_eq i, outdeg_def]
    exact card_filter_equiv ψ.symm _ _ fun _ ↦ Iff.rfl
  have hsurj : Function.Surjective color := fun i ↦ by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard i]; exact hs i)
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  exact ⟨⟨σ, color, hσ_cyc, hsurj, hmono⟩, hcard⟩

private lemma canonicalToSeqColoredCycle_perm {r : ℕ} {s : Fin r → ℕ} [NeZero (∑ i, s i)]
    (hs : ∀ i : Fin r, 1 ≤ s i) (P : CanonicalTourPair r s) :
    (canonicalToSeqColoredCycle hs P).cycle.perm =
      (cycleToFinPerm P.1.tour₂.perm P.1.tour₂.isEulerianCycle.1).symm.permCongr
        (finRotate (∑ i, s i)) := rfl

private lemma canonicalToSeqColoredCycle_color {r : ℕ} {s : Fin r → ℕ} [NeZero (∑ i, s i)]
    (hs : ∀ i : Fin r, 1 ≤ s i) (P : CanonicalTourPair r s) (m : Fin (∑ i, s i)) :
    (canonicalToSeqColoredCycle hs P).cycle.color m =
      P.1.digraph.graph.src (cycleToFinPerm P.1.tour₂.perm P.1.tour₂.isEulerianCycle.1 m) := rfl

private lemma cycleToFinPerm_canonicalToSeqColoredCycle {r : ℕ} {s : Fin r → ℕ} [NeZero (∑ i, s i)]
    (hs : ∀ i : Fin r, 1 ≤ s i) (P : CanonicalTourPair r s) :
    cycleToFinPerm (canonicalToSeqColoredCycle hs P).cycle.perm
      (canonicalToSeqColoredCycle hs P).cycle.isSingleCycle =
      (cycleToFinPerm P.1.tour₂.perm P.1.tour₂.isEulerianCycle.1).symm :=
  cycleToFinPerm_eq_of_permCongr _ _ _
    ((cycleToFinPerm P.1.tour₂.perm P.1.tour₂.isEulerianCycle.1).symm_apply_eq.mpr
      (cycleToFinPerm_zero _ _).symm) rfl

private noncomputable def seqColoredCycleEquivCanonical {r : ℕ} {s : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : ∀ i : Fin r, 1 ≤ s i) :
    let _ : NeZero (∑ i, s i) := ⟨(sum_pos_of_pos hr hs).ne'⟩
    SeqColoredCycle (∑ i, s i) r s ≃ CanonicalTourPair r s := by
  intro hnz
  let n := ∑ i, s i
  have hn_pos : 0 < n := NeZero.pos n
  refine
    { toFun := seqColoredCycleToCanonical
      invFun := canonicalToSeqColoredCycle hs
      left_inv := fun C ↦ by
        dsimp only [seqColoredCycleToCanonical, canonicalToSeqColoredCycle]
        let ψ := cycleToFinPerm C.cycle.perm C.cycle.isSingleCycle
        have hψ0 : ψ 0 = 0 := cycleToFinPerm_zero _ _
        have horb : TauCeti.orbitCount (ψ.symm.permCongr (finRotate n)) = 1 := by
          rw [Equiv.orbitCount_permCongr, TauCeti.orbitCount_finRotate]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hn_pos.ne'
        have hψ'_eq : (cycleToFinPerm (ψ.symm.permCongr (finRotate n)) horb).symm = ψ :=
          Equiv.symm_bijective.injective
            (by
              rw [Equiv.symm_symm]
              exact cycleToFinPerm_eq_of_permCongr (ψ.symm.permCongr (finRotate n)) horb ψ.symm
                (ψ.symm_apply_eq.mpr hψ0.symm) rfl)
        apply SeqColoredCycle.ext; apply ColoredCycle.ext
        · dsimp only; rw [hψ'_eq]
          exact cycleToFinPerm_permCongr C.cycle.perm C.cycle.isSingleCycle
        · funext m; change C.cycle.color (ψ _) = C.cycle.color m
          rw [hψ'_eq, ψ.apply_symm_apply]
      right_inv := fun P ↦ Subtype.ext <| by
        obtain ⟨⟨D, T₁, T₂, hstart12⟩, hstart0, hperm1⟩ := P
        dsimp only at hstart0 hperm1 ⊢
        let P₀ : CanonicalTourPair r s := ⟨⟨D, T₁, T₂, hstart12⟩, hstart0, hperm1⟩
        let ψ := (cycleToFinPerm T₂.perm T₂.isEulerianCycle.1).symm
        have hT₂_perm : T₂.perm = ψ.symm.permCongr (finRotate n) := by
          simpa [ψ] using (cycleToFinPerm_permCongr T₂.perm T₂.isEulerianCycle.1).symm
        let σ := ψ.permCongr (finRotate n)
        have hψ'_eq :
            cycleToFinPerm (canonicalToSeqColoredCycle hs P₀).cycle.perm
              (canonicalToSeqColoredCycle hs P₀).cycle.isSingleCycle = ψ :=
          cycleToFinPerm_canonicalToSeqColoredCycle hs P₀
        exact labeledEulerianTourPair_eq_of_eq
          (by
            apply DegreeDigraph.ext; apply DirectedMultigraph.ext
            · funext k
              rw [seqColoredCycleToCanonical_src, canonicalToSeqColoredCycle_color hs P₀, hψ'_eq]
              exact congrArg D.graph.src (ψ.symm_apply_apply k)
            · funext k
              rw [seqColoredCycleToCanonical_tgt, canonicalToSeqColoredCycle_color hs P₀, hψ'_eq,
                canonicalToSeqColoredCycle_perm hs P₀]
              change D.graph.src (ψ.symm (σ (ψ k))) = D.graph.tgt k
              have h1 := T₁.isEulerianCycle.2 k; rw [hperm1] at h1
              simp only [σ, Equiv.permCongr_apply, Equiv.symm_apply_apply]; exact h1.symm)
          hstart0.symm hperm1.symm
          (by
            rw [seqColoredCycleToCanonical_tour₂_perm, hψ'_eq]
            exact hT₂_perm.symm) }

/-- **Step 1**: bijection between `(s₁, ..., sᵣ)`-colored
`n`-cycles and edge-relabeling orbits of ordered pairs of Eulerian tours sharing the same
starting edge on degree-`(s₁, ..., sᵣ)` digraphs. -/
@[no_expose] noncomputable def lemma_bijectionstep1 {r : ℕ} {s : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : ∀ i : Fin r, 1 ≤ s i) :
    SeqColoredCycle (∑ i, s i) r s ≃ EulerianTourPairOnDigraph r s :=
  let _ : NeZero (∑ i, s i) := ⟨(sum_pos_of_pos hr hs).ne'⟩
  (seqColoredCycleEquivCanonical hr hs).trans canonicalTourPairEquivQuotient

end Step1

section Step2

private noncomputable def labeledTourPairEquivWiredExitTree {r : ℕ} {s : Fin r → ℕ}
    (hs : ∀ i : Fin r, 1 ≤ s i) :
    LabeledEulerianTourPair r s ≃ LabeledWiredExitTree r s where
  toFun P :=
    let hpos := P.digraph.outdeg_pos hs
    let w := (P.digraph.graph.wiringEquivEulerianCycle).symm
      ⟨P.tour₁.perm, P.tour₁.isEulerianCycle⟩
    ⟨P.digraph, P.digraph.graph.src P.tour₂.start, w.1, exitOrderingOfTour P.tour₂,
      w.2, hpos, isInArborescence_lastExits_exitOrderingOfTour hpos P.tour₂⟩
  invFun W :=
    have _ : Nonempty (Fin r) := ⟨W.root⟩
    let T₂ := tourOfLastExitArborescence W.digraph.isBalanced W.outdeg_pos
      ⟨(W.root, W.exitOrder), W.isInArborescence_lastExits⟩
    let σ₁ := W.digraph.graph.wiringEquivEulerianCycle ⟨W.wiring, W.isSingleCycle_wiring⟩
    ⟨W.digraph, ⟨T₂.start, σ₁.1, σ₁.2⟩, T₂, rfl⟩
  left_inv P := by
    obtain ⟨D, T₁, T₂, hstart⟩ := P
    have _ : Nonempty (Fin r) := ⟨D.graph.src T₂.start⟩
    have hT₂ := bestTourEquivLastExitArborescence_left_inv D.isBalanced (D.outdeg_pos hs) T₂
    have hσ₁ := (D.graph.wiringEquivEulerianCycle).apply_symm_apply
      ⟨T₁.perm, T₁.isEulerianCycle⟩
    refine labeledEulerianTourPair_eq_of_eq rfl ?_ (congrArg Subtype.val hσ₁)
      (congrArg RootedEulerianTour.perm hT₂)
    dsimp only
    rw [hT₂]
    exact hstart.symm
  right_inv W := by
    obtain ⟨D, v, w, π, hw, hpos, harb⟩ := W
    have _ : Nonempty (Fin r) := ⟨v⟩
    have hp := bestTourEquivLastExitArborescence_right_inv D.isBalanced hpos ⟨(v, π), harb⟩
    refine LabeledWiredExitTree.ext_of_eq rfl (congrArg (fun q ↦ q.1.1) hp) ?_ ?_
    · dsimp only
      simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
    · intro u i
      exact congrArg (fun f : Fin (D.graph.outdeg u) ≃ D.graph.outEdges u ↦ (f i).1)
        (congrFun (congrArg (fun q ↦ q.1.2) hp) u)

private theorem exitOrderingOfTour_relabelTour {V E : Type*} [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (g : Equiv.Perm E) (T : G.RootedEulerianTour) (u : V)
    (i : Fin ((relabelGraph g G).outdeg u)) :
    (exitOrderingOfTour (relabelTour g T) u i).1 =
      g (exitOrderingOfTour T u (Fin.cast (outdeg_relabelGraph g G u) i)).1 := by
  let G' := relabelGraph g G
  let T' := relabelTour g T
  let φ := tourEdgeEquiv T.isEulerianCycle T.start
  let φ' := tourEdgeEquiv T'.isEulerianCycle T'.start
  have hφ' : φ' = φ.trans g := by
    ext k; simp only [φ, φ', T', relabelTour, tourEdgeEquiv_apply, Equiv.trans_apply]
    rw [permCongr_pow_apply, g.symm_apply_apply]
  let s : Finset (Fin (Fintype.card E)) := (G.outEdges u).image φ.symm
  let s' : Finset (Fin (Fintype.card E)) := (G'.outEdges u).image φ'.symm
  have hs_eq : s' = s := by
    ext k; simp only [s, s', Finset.mem_image, G', mem_outEdges_relabelGraph]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, he, rfl⟩; refine ⟨g.symm e, he, ?_⟩
      apply φ'.injective; rw [φ'.apply_symm_apply, hφ', Equiv.trans_apply, φ.apply_symm_apply,
        g.apply_symm_apply]
    · rintro ⟨e, he, rfl⟩; refine ⟨g e, by simpa using he, ?_⟩
      apply φ'.injective; rw [φ'.apply_symm_apply, hφ', Equiv.trans_apply, φ.apply_symm_apply]
  have hs : s.card = G.outdeg u := by
    rw [Finset.card_image_of_injective _ φ.symm.injective, G.outdeg_def]
  have hs' : s'.card = G'.outdeg u := by
    rw [Finset.card_image_of_injective _ φ'.symm.injective, G'.outdeg_def]
  have hord : ∀ {t₁ t₂ : Finset (Fin (Fintype.card E))} (ht : t₁ = t₂)
      {n₁ n₂ : ℕ} (hn₁ : t₁.card = n₁) (hn₂ : t₂.card = n₂) (hn : n₁ = n₂) (k : Fin n₁),
      (t₁.orderIsoOfFin hn₁ k).1 = (t₂.orderIsoOfFin hn₂ (Fin.cast hn k)).1 := by
    rintro t₁ _ rfl n₁ _ hn₁ hn₂ rfl k; rfl
  have hiso := hord hs_eq hs' hs (outdeg_relabelGraph g G u) i
  change φ' (s'.orderIsoOfFin hs' i).1 = g (φ (s.orderIsoOfFin hs (Fin.cast _ i)).1)
  rw [hiso, hφ', Equiv.trans_apply]

private theorem labeledTourPairEquivWiredExitTree_equivariant {r : ℕ} {s : Fin r → ℕ}
    (hs : ∀ i : Fin r, 1 ≤ s i) (g : Equiv.Perm (Fin (∑ i, s i)))
    (P : LabeledEulerianTourPair r s) :
    labeledTourPairEquivWiredExitTree hs (relabelTourPair g P) =
      relabelWiredExitTree g (labeledTourPairEquivWiredExitTree hs P) := by
  dsimp only [labeledTourPairEquivWiredExitTree, relabelWiredExitTree, relabelTourPair,
    relabelTour, relabelDigraph, Equiv.coe_fn_mk]
  refine LabeledWiredExitTree.ext_of_eq rfl ?_ ?_ ?_
  · simp [relabelGraph]
  · dsimp only
    rw [permOfWiring_relabelWiring]
    have h1 : P.digraph.graph.permOfWiring
        ((P.digraph.graph.wiringEquivEulerianCycle).symm
          ⟨P.tour₁.perm, P.tour₁.isEulerianCycle⟩).1 = P.tour₁.perm :=
      congrArg Subtype.val ((P.digraph.graph.wiringEquivEulerianCycle).apply_symm_apply _)
    have h2 : (relabelGraph g P.digraph.graph).permOfWiring
        (((relabelGraph g P.digraph.graph).wiringEquivEulerianCycle).symm
          ⟨g.permCongr P.tour₁.perm, (relabelTour g P.tour₁).isEulerianCycle⟩).1 =
        g.permCongr P.tour₁.perm :=
      congrArg Subtype.val
        (((relabelGraph g P.digraph.graph).wiringEquivEulerianCycle).apply_symm_apply
          ⟨g.permCongr P.tour₁.perm, (relabelTour g P.tour₁).isEulerianCycle⟩)
    rw [h1, h2]
  · intro u i
    exact exitOrderingOfTour_relabelTour g P.tour₂ u i

/-- **Step 2**: bijection between edge-relabeling orbits of
ordered pairs of Eulerian tours with the same starting edge and edge-relabeling orbits of
`(v, wiring, exitOrdering)` structures whose wirings induce a single cycle and whose last exits
form a `v`-rooted spanning in-arborescence. -/
@[no_expose] noncomputable def lemma_bijectionstep2 {r : ℕ} {s : Fin r → ℕ}
    (hs : ∀ i : Fin r, 1 ≤ s i) :
    EulerianTourPairOnDigraph r s ≃ WiredExitTreeStructure r s := by
  let f := labeledTourPairEquivWiredExitTree hs
  refine
    { toFun := Quotient.lift (fun P ↦ Quotient.mk (wiredExitTreeSetoid r s) (f P))
        (by
          rintro P₁ P₂ ⟨g, rfl⟩
          exact Quotient.sound ⟨g, (labeledTourPairEquivWiredExitTree_equivariant hs g P₁).symm⟩)
      invFun := Quotient.lift (fun W ↦ Quotient.mk (tourPairSetoid r s) (f.symm W))
        (by
          rintro W₁ W₂ ⟨g, rfl⟩
          refine Quotient.sound ⟨g, f.injective ?_⟩
          rw [f.apply_symm_apply, labeledTourPairEquivWiredExitTree_equivariant hs g (f.symm W₁),
            f.apply_symm_apply])
      left_inv := Quotient.ind fun P ↦ congrArg (Quotient.mk _) (f.left_inv P)
      right_inv := Quotient.ind fun W ↦ congrArg (Quotient.mk _) (f.right_inv W) }

end Step2

end Papers.arxiv_2409_01415
