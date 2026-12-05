module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, "Tight Approximation Bounds
   on a Simple Algorithm for Minimum Average Search Time in Trees", arXiv:2402.05560,
   https://arxiv.org/abs/2402.05560. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05560.TreeTools
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Partition Trees (EPTs) and EPT-sum

This module formalizes Edge Partition Trees (EPTs) for both general connected graphs (`GenEPT`)
and trees (`FullEPT`), proves that a finite connected graph is a tree if and only if its EPTs are
full binary trees (`main.tex:105`), defines vertex- and edge-weighted EPT-sum in both edge-sum
(`def:EPT1`, `main.tex:115-120`) and ancestor-weight / leaf-depth (`def:EPT2`, `main.tex:122-126`)
forms and proves their equivalence, and defines balanced EPTs and optimal EPT-sum.

## Main definitions

* `Papers.arxiv_2402_05560.GenEPT`, `IsGenEPTOn`, `IsGenEPT`: general EPTs of a connected graph.
* `Papers.arxiv_2402_05560.FullEPT`, `IsEPTOn`, `IsEPT`: full binary EPTs of a tree.
* `Papers.arxiv_2402_05560.FullEPT.eptSum`, `FullEPT.eptSumWeighted`,
  `FullEPT.eptSumUnweighted`, `FullEPT.eptSumAlt`: Definition 1 (`def:EPT1`) and Definition 2
  (`def:EPT2`).
* `Papers.arxiv_2402_05560.IsBalancedEPTOn`, `IsBalancedEPT`, `IsUnweightedBalancedEPT`:
  EPTs produced by the balanced cut algorithm.
* `Papers.arxiv_2402_05560.optEptSum`, `optEptSumUnweighted`: minimum EPT-sum of a tree.

## Main results

* `Papers.arxiv_2402_05560.GenEPT.eptSum_eq_eptSumAlt`,
  `Papers.arxiv_2402_05560.FullEPT.eptSum_eq_eptSumAlt`: equivalence of Definitions 1 and 2.
* `Papers.arxiv_2402_05560.isTree_iff_forall_isGenEPT_isFullBinary`: a finite connected graph is
  a tree iff every EPT of it is a full binary tree (`main.tex:105`).
* `Papers.arxiv_2402_05560.exists_optimal_isEPT`: existence of an optimal EPT achieving
  `optEptSum`.
-/

public section

namespace Papers.arxiv_2402_05560

open SimpleGraph

/-! ### General Edge Partition Trees (`main.tex:93-126`) -/

/-- A general edge partition tree (EPT) of a graph, whose leaves are labeled by vertices in `V`
and whose internal nodes are labeled by unordered pairs in `Sym2 V` (edges), having either one
child (non-bridge edge) or two children (bridge edge). -/
inductive GenEPT (V : Type*) where
  | leaf (v : V) : GenEPT V
  | unary (edge : Sym2 V) (child : GenEPT V) : GenEPT V
  | binary (edge : Sym2 V) (left right : GenEPT V) : GenEPT V
  deriving DecidableEq

namespace GenEPT

variable {V : Type*}

/-- A general EPT is a *full binary tree* if every internal node has two children. -/
def isFullBinary : GenEPT V → Prop
  | .leaf _ => True
  | .unary _ _ => False
  | .binary _ l r => l.isFullBinary ∧ r.isFullBinary

/-- Set of leaves of a general EPT. -/
def leaves : GenEPT V → Set V
  | .leaf v => {v}
  | .unary _ t => t.leaves
  | .binary _ l r => l.leaves ∪ r.leaves

/-- Number of leaves (with multiplicity) of a general EPT. -/
def leafCount : GenEPT V → ℕ
  | .leaf _ => 1
  | .unary _ t => t.leafCount
  | .binary _ l r => l.leafCount + r.leafCount

/-- Number of internal nodes of a general EPT. -/
def internalCount : GenEPT V → ℕ
  | .leaf _ => 0
  | .unary _ t => t.internalCount + 1
  | .binary _ l r => l.internalCount + r.internalCount + 1

/-- Sum of vertex weights `w` over the leaves of `T`. -/
def weight (w : V → ℝ) : GenEPT V → ℝ
  | .leaf v => w v
  | .unary _ t => t.weight w
  | .binary _ l r => l.weight w + r.weight w

/-- **Definition 1** (`def:EPT1`, `main.tex:115-120`):
Edge-sum definition of `EPT-sum(G, T)` with vertex weights `w` and edge weights `x`:
`∑_{e ∈ E(G)} x_e · (∑_{v ∈ L(T[e])} w_v)`. -/
def eptSum (w : V → ℝ) (x : Sym2 V → ℝ) : GenEPT V → ℝ
  | .leaf _ => 0
  | .unary e t => x e * t.weight w + t.eptSum w x
  | .binary e l r => x e * (l.weight w + r.weight w) + l.eptSum w x + r.eptSum w x

/-- Helper accumulating ancestor edge weights down to each leaf for Definition 2. -/
def eptSumAltAux (w : V → ℝ) (x : Sym2 V → ℝ) (acc : ℝ) : GenEPT V → ℝ
  | .leaf v => w v * acc
  | .unary e t => t.eptSumAltAux w x (acc + x e)
  | .binary e l r => l.eptSumAltAux w x (acc + x e) + r.eptSumAltAux w x (acc + x e)

/-- **Definition 2** (`def:EPT2`, `main.tex:122-126`):
Alternative vertex-ancestor definition of `EPT-sum(G, T)`:
`∑_{v ∈ V(G)} w_v · (∑_{e ancestor of v} x_e)`. -/
def eptSumAlt (w : V → ℝ) (x : Sym2 V → ℝ) (T : GenEPT V) : ℝ :=
  T.eptSumAltAux w x 0

theorem eptSumAltAux_eq (w : V → ℝ) (x : Sym2 V → ℝ) (acc : ℝ) (T : GenEPT V) :
    T.eptSumAltAux w x acc = T.eptSum w x + acc * T.weight w := by
  induction T generalizing acc with
  | leaf v =>
    simp [eptSumAltAux, eptSum, weight, mul_comm]
  | unary e t ih =>
    simp only [eptSumAltAux, eptSum, weight, ih]
    ring
  | binary e l r ihl ihr =>
    simp only [eptSumAltAux, eptSum, weight, ihl, ihr]
    ring

/-- **Equivalence of Definition 1 and Definition 2** (`def:EPT1` and `def:EPT2`,
`main.tex:115-126`): reordering terms yields the same `EPT-sum`. -/
theorem eptSum_eq_eptSumAlt (w : V → ℝ) (x : Sym2 V → ℝ) (T : GenEPT V) :
    T.eptSum w x = T.eptSumAlt w x := by
  simp [eptSumAlt, eptSumAltAux_eq]

/-- In a full binary tree, `internalCount + 1 = leafCount`. -/
theorem internalCount_add_one_eq_leafCount {T : GenEPT V} (h : T.isFullBinary) :
    T.internalCount + 1 = T.leafCount := by
  induction T with
  | leaf v => simp [internalCount, leafCount]
  | unary _ _ => exact False.elim h
  | binary _ l r ihl ihr =>
    rcases h with ⟨hl, hr⟩
    have h1 := ihl hl
    have h2 := ihr hr
    simp only [internalCount, leafCount]
    omega

end GenEPT

/-- Inductive validity predicate: `T : GenEPT V` is a general EPT of the induced subgraph `G[S]`
(Section 2.2, `main.tex:93-97`). -/
inductive IsGenEPTOn {V : Type*} : SimpleGraph V → Set V → GenEPT V → Prop where
  | leaf (G : SimpleGraph V) (v : V) : IsGenEPTOn G {v} (.leaf v)
  | unary {G : SimpleGraph V} {S : Set V} {e : Sym2 V} {t : GenEPT V}
      (he : IsEdgeIn G S e)
      (hconn : ((G.deleteEdges {e}).induce S).Connected)
      (ht : IsGenEPTOn (G.deleteEdges {e}) S t) :
      IsGenEPTOn G S (.unary e t)
  | binary {G : SimpleGraph V} {S : Set V} {u v : V} {l r : GenEPT V}
      (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v)
      (hbridge : ¬ ((G.deleteEdges {s(u, v)}).induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩)
      (hpart : ∀ x (hx : x ∈ S),
        ((G.deleteEdges {s(u, v)}).induce S).Reachable ⟨u, hu⟩ ⟨x, hx⟩ ∨
        ((G.deleteEdges {s(u, v)}).induce S).Reachable ⟨v, hv⟩ ⟨x, hx⟩)
      (hl : IsGenEPTOn (G.deleteEdges {s(u, v)})
        {x : V | ∃ hx : x ∈ S, ((G.deleteEdges {s(u, v)}).induce S).Reachable ⟨u, hu⟩ ⟨x, hx⟩} l)
      (hr : IsGenEPTOn (G.deleteEdges {s(u, v)})
        {x : V | ∃ hx : x ∈ S, ((G.deleteEdges {s(u, v)}).induce S).Reachable ⟨v, hv⟩ ⟨x, hx⟩} r) :
      IsGenEPTOn G S (.binary s(u, v) l r)

/-- A general EPT of a graph `G` on its full vertex set. -/
def IsGenEPT {V : Type*} (G : SimpleGraph V) (T : GenEPT V) : Prop :=
  IsGenEPTOn G Set.univ T

private lemma ncard_edgeSet_induce_deleteEdge {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {e : Sym2 V} (he : IsEdgeIn G S e) :
    ((G.deleteEdges {e}).induce S).edgeSet.ncard + 1 = (G.induce S).edgeSet.ncard := by
  classical
  obtain ⟨u, v, rfl, hu, hv, huv⟩ := isEdgeIn_iff.mp he
  let eS : Sym2 ↑S := s(⟨u, hu⟩, ⟨v, hv⟩)
  have heS_mem : eS ∈ (G.induce S).edgeSet := huv
  have heq : ((G.deleteEdges {s(u, v)}).induce S).edgeSet = (G.induce S).edgeSet \ {eS} := by
    ext x
    induction x with
    | h a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj,
        Set.mem_sdiff, Set.mem_singleton_iff, eS]
      constructor
      · rintro ⟨hab, hne⟩
        refine ⟨hab, fun h ↦ hne ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
      · rintro ⟨hab, hne⟩
        refine ⟨hab, fun h ↦ hne ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
  rw [heq, Set.ncard_sdiff_singleton_of_mem heS_mem]
  have hpos : 0 < (G.induce S).edgeSet.ncard :=
    Set.ncard_pos (Set.toFinite _) |>.mpr ⟨eS, heS_mem⟩
  omega

/-- Every finite connected graph admits at least one general EPT. -/
theorem exists_isGenEPTOn {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).Connected) : ∃ T : GenEPT V, IsGenEPTOn G S T := by
  classical
  suffices h : ∀ m : ℕ, ∀ (H : SimpleGraph V) (S : Set V),
      (H.induce S).Connected → (H.induce S).edgeSet.ncard = m → ∃ T, IsGenEPTOn H S T from
    h _ G S hS rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H S hS hm
    by_cases hedge : ∃ e, IsEdgeIn H S e
    · obtain ⟨e, he⟩ := hedge
      obtain ⟨u, v, rfl, hu, hv, huv⟩ := isEdgeIn_iff.mp he
      have hm_sub : ((H.deleteEdges {s(u, v)}).induce S).edgeSet.ncard < m := by
        have := ncard_edgeSet_induce_deleteEdge (G := H) (S := S)
          (isEdgeIn_mk_iff.mpr ⟨hu, hv, huv⟩)
        omega
      by_cases hreach : ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩
      · have hconn' : ((H.deleteEdges {s(u, v)}).induce S).Connected := by
          have hne : Nonempty ↑S := hS.nonempty
          refine ⟨fun a b ↦ ?_⟩
          obtain ⟨w⟩ := hS a b
          induction w with
          | nil => exact Reachable.refl _
          | @cons x y z hxy _ ihw =>
            have hstep : ((H.deleteEdges {s(u, v)}).induce S).Reachable x y := by
              by_cases heq : s(x.1, y.1) = s(u, v)
              · rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
                · have hx' : x = ⟨u, hu⟩ := Subtype.ext hx
                  have hy' : y = ⟨v, hv⟩ := Subtype.ext hy
                  simpa [hx', hy'] using hreach
                · have hx' : x = ⟨v, hv⟩ := Subtype.ext hx
                  have hy' : y = ⟨u, hu⟩ := Subtype.ext hy
                  simpa [hx', hy'] using hreach.symm
              · exact SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, heq⟩)
            exact hstep.trans ihw
        obtain ⟨t, ht⟩ := ih _ hm_sub (H.deleteEdges {s(u, v)}) S hconn' rfl
        exact ⟨.unary s(u, v) t, IsGenEPTOn.unary (isEdgeIn_mk_iff.mpr ⟨hu, hv, huv⟩) hconn' ht⟩
      · let S₁ : Set V :=
          {x : V | ∃ hx : x ∈ S, ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨u, hu⟩ ⟨x, hx⟩}
        let S₂ : Set V :=
          {x : V | ∃ hx : x ∈ S, ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨v, hv⟩ ⟨x, hx⟩}
        have hpart : ∀ x (hx : x ∈ S),
            ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨u, hu⟩ ⟨x, hx⟩ ∨
            ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨v, hv⟩ ⟨x, hx⟩ := by
          intro x hx
          have hstep_rev : ∀ (a b : ↑S), (H.induce S).Walk a b →
              (((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨u, hu⟩ a ∨
               ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨v, hv⟩ a) →
              (((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨u, hu⟩ b ∨
               ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨v, hv⟩ b) := by
            intro a b w
            induction w with
            | nil => exact id
            | @cons p q r hpq _ ihw =>
              intro hp
              apply ihw
              by_cases heq : s(p.1, q.1) = s(u, v)
              · rcases Sym2.eq_iff.mp heq with ⟨_, hq⟩ | ⟨_, hq⟩
                · have hq' : q = ⟨v, hv⟩ := Subtype.ext hq
                  exact Or.inr (hq' ▸ Reachable.refl _)
                · have hq' : q = ⟨u, hu⟩ := Subtype.ext hq
                  exact Or.inl (hq' ▸ Reachable.refl _)
              · have hq : ((H.deleteEdges {s(u, v)}).induce S).Reachable p q :=
                  SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hpq, heq⟩)
                exact hp.imp (·.trans hq) (·.trans hq)
          obtain ⟨w⟩ := hS ⟨u, hu⟩ ⟨x, hx⟩
          exact hstep_rev ⟨u, hu⟩ ⟨x, hx⟩ w (Or.inl (Reachable.refl _))
        have hconn_comp : ∀ (r0 : V) (hr0 : r0 ∈ S),
            ((H.deleteEdges {s(u, v)}).induce
              {x : V | ∃ hx : x ∈ S,
                ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨r0, hr0⟩ ⟨x, hx⟩}).Connected := by
          intro r0 hr0
          let A : Set V :=
            {x : V | ∃ hx : x ∈ S,
              ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨r0, hr0⟩ ⟨x, hx⟩}
          have hneA : Nonempty ↑A := ⟨⟨r0, hr0, Reachable.refl _⟩⟩
          refine ⟨fun ⟨x, hxS, hrx⟩ ⟨y, hyS, hry⟩ ↦ ?_⟩
          obtain ⟨w⟩ := hrx.symm.trans hry
          let wDel := w.map (SimpleGraph.Embedding.induce S).toHom
          have hw_A : ∀ z ∈ wDel.support, z ∈ A := by
            intro z hz
            rw [SimpleGraph.Walk.support_map] at hz
            obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
            have hxz' : ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨x, hxS⟩ z' :=
              w.reachable_of_mem_support (SimpleGraph.Walk.start_mem_support w) hz'
            exact ⟨z'.2, hrx.trans hxz'⟩
          exact ⟨wDel.induce A hw_A⟩
        have hle_edges : ∀ (A : Set V), A ⊆ S →
            ((H.deleteEdges {s(u, v)}).induce A).edgeSet.ncard ≤
              ((H.deleteEdges {s(u, v)}).induce S).edgeSet.ncard := by
          intro A hAS
          let f : (H.deleteEdges {s(u, v)}).induce A ↪g (H.deleteEdges {s(u, v)}).induce S :=
            ⟨⟨Set.inclusion hAS, Set.inclusion_injective hAS⟩, Iff.rfl⟩
          have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
          have himg : Sym2.map f '' ((H.deleteEdges {s(u, v)}).induce A).edgeSet ⊆
              ((H.deleteEdges {s(u, v)}).induce S).edgeSet := by
            rintro _ ⟨e', he', rfl⟩
            induction e' with
            | h a b => exact he'
          calc ((H.deleteEdges {s(u, v)}).induce A).edgeSet.ncard
              = (Sym2.map f '' ((H.deleteEdges {s(u, v)}).induce A).edgeSet).ncard :=
                (Set.ncard_image_of_injective _ hinj).symm
            _ ≤ ((H.deleteEdges {s(u, v)}).induce S).edgeSet.ncard :=
                Set.ncard_le_ncard himg (Set.toFinite _)
        have hm₁ : ((H.deleteEdges {s(u, v)}).induce S₁).edgeSet.ncard < m :=
          lt_of_le_of_lt (hle_edges S₁ (fun _ hx ↦ hx.1)) hm_sub
        have hm₂ : ((H.deleteEdges {s(u, v)}).induce S₂).edgeSet.ncard < m :=
          lt_of_le_of_lt (hle_edges S₂ (fun _ hx ↦ hx.1)) hm_sub
        obtain ⟨l, hl⟩ := ih _ hm₁ (H.deleteEdges {s(u, v)}) S₁ (hconn_comp u hu) rfl
        obtain ⟨r, hr⟩ := ih _ hm₂ (H.deleteEdges {s(u, v)}) S₂ (hconn_comp v hv) rfl
        exact ⟨.binary s(u, v) l r, IsGenEPTOn.binary hu hv huv hreach hpart hl hr⟩
    · obtain ⟨⟨v₀, hv₀⟩⟩ := hS.nonempty
      have hS_eq : S = {v₀} := by
        ext x
        constructor
        · intro hx
          obtain ⟨w⟩ := hS ⟨v₀, hv₀⟩ ⟨x, hx⟩
          cases w with
          | nil => exact rfl
          | @cons _ y _ hvy _ =>
            exact False.elim (hedge ⟨s(v₀, y.1), isEdgeIn_mk_iff.mpr ⟨hv₀, y.2, hvy⟩⟩)
        · rintro rfl
          exact hv₀
      rw [hS_eq]
      exact ⟨.leaf v₀, IsGenEPTOn.leaf H v₀⟩

/-- In any valid general EPT of `G[S]`, the leaf count equals `|S|` and the internal node count
equals `|E(G[S])|`. -/
theorem IsGenEPTOn.leafCount_and_internalCount {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {T : GenEPT V} (hT : IsGenEPTOn G S T) :
    T.leafCount = S.ncard ∧ T.internalCount = (G.induce S).edgeSet.ncard := by
  classical
  induction hT with
  | leaf G v =>
    refine ⟨by simp [GenEPT.leafCount], ?_⟩
    have hempty : (G.induce ({v} : Set V)).edgeSet = ∅ := by
      ext e
      induction e with
      | h a b =>
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, Set.mem_empty_iff_false,
          iff_false]
        have ha : a.1 = v := a.2
        have hb : b.1 = v := b.2
        intro hab
        exact hab.ne (ha.trans hb.symm)
    rw [hempty, Set.ncard_empty]
    rfl
  | @unary G S e t he _ _ ih =>
    have hcard := ncard_edgeSet_induce_deleteEdge he
    simp only [GenEPT.leafCount, GenEPT.internalCount]
    omega
  | @binary G S u v l r hu hv huv hbridge hpart hl hr ihl ihr =>
    let S₁ : Set V :=
      {x : V | ∃ hx : x ∈ S, ((G.deleteEdges {s(u, v)}).induce S).Reachable ⟨u, hu⟩ ⟨x, hx⟩}
    let S₂ : Set V :=
      {x : V | ∃ hx : x ∈ S, ((G.deleteEdges {s(u, v)}).induce S).Reachable ⟨v, hv⟩ ⟨x, hx⟩}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      rintro x ⟨hx, hux⟩ ⟨_, hvx⟩
      exact hbridge (hux.trans hvx.symm)
    have hunion : S₁ ∪ S₂ = S := by
      ext x
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases hpart x hx with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    have hncard_S : S₁.ncard + S₂.ncard = S.ncard := by
      rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    let G' := G.deleteEdges {s(u, v)}
    let f₁ : G'.induce S₁ ↪g G'.induce S :=
      ⟨⟨Set.inclusion (fun _ hx ↦ hx.1), Set.inclusion_injective _⟩, Iff.rfl⟩
    let f₂ : G'.induce S₂ ↪g G'.induce S :=
      ⟨⟨Set.inclusion (fun _ hx ↦ hx.1), Set.inclusion_injective _⟩, Iff.rfl⟩
    let E₁ : Set (Sym2 ↑S) := Sym2.map f₁ '' (G'.induce S₁).edgeSet
    let E₂ : Set (Sym2 ↑S) := Sym2.map f₂ '' (G'.induce S₂).edgeSet
    have hE_disj : Disjoint E₁ E₂ := by
      rw [Set.disjoint_left]
      rintro e ⟨e₁, _, rfl⟩ ⟨e₂, _, heq⟩
      induction e₁ with | h a₁ b₁ =>
      induction e₂ with | h a₂ b₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have : a₂.1 = a₁.1 := congrArg Subtype.val h1
        exact Set.disjoint_left.mp hdisj a₁.2 (this ▸ a₂.2)
      · have : a₂.1 = b₁.1 := congrArg Subtype.val h1
        exact Set.disjoint_left.mp hdisj b₁.2 (this ▸ a₂.2)
    have hE_union : E₁ ∪ E₂ = (G'.induce S).edgeSet := by
      ext e
      induction e with | h a b =>
      constructor
      · rintro (⟨e', he', heq⟩ | ⟨e', he', heq⟩)
        · induction e' with | h x y =>
          simp only [Sym2.map_mk] at heq
          rw [← heq]
          exact he'
        · induction e' with | h x y =>
          simp only [Sym2.map_mk] at heq
          rw [← heq]
          exact he'
      · intro hab
        rcases hpart a.1 a.2 with ha₁ | ha₂
        · left
          have hb₁ : (G'.induce S).Reachable ⟨u, hu⟩ b := ha₁.trans (SimpleGraph.Adj.reachable hab)
          refine ⟨s(⟨a.1, a.2, ha₁⟩, ⟨b.1, b.2, hb₁⟩), hab, ?_⟩
          rw [Sym2.map_mk]
          rfl
        · right
          have hb₂ : (G'.induce S).Reachable ⟨v, hv⟩ b := ha₂.trans (SimpleGraph.Adj.reachable hab)
          refine ⟨s(⟨a.1, a.2, ha₂⟩, ⟨b.1, b.2, hb₂⟩), hab, ?_⟩
          rw [Sym2.map_mk]
          rfl
    have hcard_E : (G'.induce S₁).edgeSet.ncard + (G'.induce S₂).edgeSet.ncard =
        (G'.induce S).edgeSet.ncard := by
      have h1 : E₁.ncard = (G'.induce S₁).edgeSet.ncard :=
        Set.ncard_image_of_injective _ (Sym2.map.injective f₁.injective)
      have h2 : E₂.ncard = (G'.induce S₂).edgeSet.ncard :=
        Set.ncard_image_of_injective _ (Sym2.map.injective f₂.injective)
      rw [← h1, ← h2, ← Set.ncard_union_eq hE_disj (Set.toFinite _) (Set.toFinite _), hE_union]
    have hcard_del := ncard_edgeSet_induce_deleteEdge (G := G) (S := S)
      (isEdgeIn_mk_iff.mpr ⟨hu, hv, huv⟩)
    dsimp only [S₁, S₂, G'] at hncard_S hcard_E
    simp only [GenEPT.leafCount, GenEPT.internalCount]
    omega

/-- **Characterization of trees via EPTs** (`main.tex:105`):
A finite connected graph `G` is a tree if and only if every general EPT of `G` is a full binary
tree (and equivalently, if any general EPT of `G` is a full binary tree). -/
theorem isTree_iff_forall_isGenEPT_isFullBinary {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.IsTree ↔ ∀ T : GenEPT V, IsGenEPT G T → T.isFullBinary := by
  classical
  have hedge_univ : (G.induce (Set.univ : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
    let e : G.induce (Set.univ : Set V) ≃g G :=
      ⟨⟨Subtype.val, fun x ↦ ⟨x, Set.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    have himg : Sym2.map e '' (G.induce (Set.univ : Set V)).edgeSet = G.edgeSet := by
      ext x
      induction x with | h a b =>
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' with | h p q =>
        simp only [Sym2.map_mk] at heq
        rw [← heq]
        exact he'
      · intro hab
        exact ⟨s(⟨a, Set.mem_univ a⟩, ⟨b, Set.mem_univ b⟩), hab, rfl⟩
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
  constructor
  · intro hG T hT
    have haux : ∀ (H : SimpleGraph V) (S : Set V) (T : GenEPT V),
        IsGenEPTOn H S T → H.IsAcyclic → T.isFullBinary := by
      intro H S T hT hacyc
      induction hT with
      | leaf _ _ => trivial
      | @unary H S e t he hconn' _ _ =>
        exfalso
        obtain ⟨u, v, rfl, hu, hv, huv⟩ := isEdgeIn_iff.mp he
        have hbridge : H.IsBridge s(u, v) :=
          SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hacyc huv
        have hreach : (H.deleteEdges {s(u, v)}).Reachable u v :=
          (hconn' ⟨u, hu⟩ ⟨v, hv⟩).map (SimpleGraph.Embedding.induce S).toHom
        exact SimpleGraph.isBridge_iff.mp hbridge hreach
      | @binary H _ u v _ _ _ _ _ _ _ _ _ ihl ihr =>
        have hacyc' : (H.deleteEdges {s(u, v)}).IsAcyclic :=
          hacyc.anti (SimpleGraph.deleteEdges_le _)
        exact ⟨ihl hacyc', ihr hacyc'⟩
    exact haux G Set.univ T hT hG.isAcyclic
  · intro hall
    have hne : Nonempty ↑(Set.univ : Set V) :=
      let ⟨v⟩ := hconn.nonempty; ⟨⟨v, Set.mem_univ v⟩⟩
    have hU : (G.induce (Set.univ : Set V)).Connected := by
      refine ⟨fun ⟨x, _⟩ ⟨y, _⟩ ↦ ?_⟩
      obtain ⟨w⟩ := hconn x y
      exact ⟨w.induce Set.univ fun _ _ ↦ trivial⟩
    obtain ⟨T, hT⟩ := exists_isGenEPTOn hU
    have hfull := hall T hT
    obtain ⟨hleaf, hint⟩ := hT.leafCount_and_internalCount
    have hrel := GenEPT.internalCount_add_one_eq_leafCount hfull
    rw [hleaf, hint, hedge_univ, Set.ncard_univ] at hrel
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [Nat.card_coe_set_eq]
    exact hrel

/-! ### Full Binary Edge Partition Trees on Trees (`main.tex:105-129`) -/

/-- A full binary edge partition tree whose leaves are vertices in `V` and whose internal nodes
are unordered vertex pairs in `Sym2 V` (edges of a tree). -/
inductive FullEPT (V : Type*) where
  | leaf (v : V) : FullEPT V
  | node (edge : Sym2 V) (left right : FullEPT V) : FullEPT V
  deriving DecidableEq

namespace FullEPT

variable {V : Type*}

/-- Embed a `FullEPT` as a full binary `GenEPT`. -/
def toGenEPT : FullEPT V → GenEPT V
  | .leaf v => .leaf v
  | .node e l r => .binary e l.toGenEPT r.toGenEPT

/-- Every embedded `FullEPT` is a full binary `GenEPT`. -/
theorem isFullBinary_toGenEPT (T : FullEPT V) : T.toGenEPT.isFullBinary := by
  induction T with
  | leaf _ => trivial
  | node _ _ _ ihl ihr => exact ⟨ihl, ihr⟩

/-- Set of leaves occurring in `T`. -/
def leaves : FullEPT V → Set V
  | .leaf v => {v}
  | .node _ l r => l.leaves ∪ r.leaves

/-- List of leaves of `T` in left-to-right order. -/
def leafList : FullEPT V → List V
  | .leaf v => [v]
  | .node _ l r => l.leafList ++ r.leafList

/-- Set of edges labeling internal nodes of `T`. -/
def edges : FullEPT V → Set (Sym2 V)
  | .leaf _ => ∅
  | .node e l r => {e} ∪ l.edges ∪ r.edges

/-- List of internal edges of `T`. -/
def edgeList : FullEPT V → List (Sym2 V)
  | .leaf _ => []
  | .node e l r => e :: (l.edgeList ++ r.edgeList)

/-- Number of leaves of `T`. -/
def leafCount : FullEPT V → ℕ
  | .leaf _ => 1
  | .node _ l r => l.leafCount + r.leafCount

/-- Sum of vertex weights `w` over the leaves of `T`. -/
def weight (w : V → ℝ) : FullEPT V → ℝ
  | .leaf v => w v
  | .node _ l r => l.weight w + r.weight w

/-- **Definition 1** (`def:EPT1`, `main.tex:115-120`) on a `FullEPT`:
vertex- and edge-weighted `EPT-sum(G, T)`. -/
def eptSum (w : V → ℝ) (x : Sym2 V → ℝ) : FullEPT V → ℝ
  | .leaf _ => 0
  | .node e l r => x e * (l.weight w + r.weight w) + l.eptSum w x + r.eptSum w x

/-- Vertex-weighted (unit-edge-weight) `EPT-sum(G, T)` (`main.tex:128`). -/
def eptSumWeighted (w : V → ℝ) (T : FullEPT V) : ℝ :=
  T.eptSum w (fun _ ↦ 1)

/-- Exact natural-number unweighted `EPT-sum(G, T)`. -/
def eptSumUnweighted : FullEPT V → ℕ
  | .leaf _ => 0
  | .node _ l r => l.leafCount + r.leafCount + l.eptSumUnweighted + r.eptSumUnweighted

/-- Helper accumulating ancestor edge weights down to each leaf for Definition 2. -/
def eptSumAltAux (w : V → ℝ) (x : Sym2 V → ℝ) (acc : ℝ) : FullEPT V → ℝ
  | .leaf v => w v * acc
  | .node e l r => l.eptSumAltAux w x (acc + x e) + r.eptSumAltAux w x (acc + x e)

/-- **Definition 2** (`def:EPT2`, `main.tex:122-126`) on a `FullEPT`. -/
def eptSumAlt (w : V → ℝ) (x : Sym2 V → ℝ) (T : FullEPT V) : ℝ :=
  T.eptSumAltAux w x 0

/-- Depth of a vertex `v` in `T` (counting internal nodes from the root to `leaf v`, returning `0`
if `v` is not a leaf of `T`). -/
def depthOf [DecidableEq V] (v : V) : FullEPT V → ℕ
  | .leaf _ => 0
  | .node _ l r =>
      if v ∈ l.leafList then l.depthOf v + 1
      else if v ∈ r.leafList then r.depthOf v + 1
      else 0

/-- Sum of `w v * depth(v)` over all leaves of `T` (`main.tex:125, 128`). -/
def depthSumAux (w : V → ℝ) (d : ℕ) : FullEPT V → ℝ
  | .leaf v => w v * (d : ℝ)
  | .node _ l r => l.depthSumAux w (d + 1) + r.depthSumAux w (d + 1)

/-- Sum of `w v * depth(v)` over all leaves of `T` starting at root depth `0`. -/
def depthSum (w : V → ℝ) (T : FullEPT V) : ℝ :=
  T.depthSumAux w 0

@[simp]
theorem leaves_leaf (v : V) : (FullEPT.leaf v).leaves = {v} := by
  simp [leaves]

@[simp]
theorem leaves_node (e : Sym2 V) (l r : FullEPT V) :
    (FullEPT.node e l r).leaves = l.leaves ∪ r.leaves := by
  simp [leaves]

@[simp]
theorem edges_leaf (v : V) : (FullEPT.leaf v).edges = ∅ := by
  simp [edges]

@[simp]
theorem edges_node (e : Sym2 V) (l r : FullEPT V) :
    (FullEPT.node e l r).edges = {e} ∪ l.edges ∪ r.edges := by
  simp [edges]

@[simp]
theorem leafCount_leaf (v : V) : (FullEPT.leaf v).leafCount = 1 := by
  simp [leafCount]

@[simp]
theorem leafCount_node (e : Sym2 V) (l r : FullEPT V) :
    (FullEPT.node e l r).leafCount = l.leafCount + r.leafCount := by
  simp [leafCount]

@[simp]
theorem weight_leaf (w : V → ℝ) (v : V) : (FullEPT.leaf v).weight w = w v := by
  simp [weight]

@[simp]
theorem weight_node (w : V → ℝ) (e : Sym2 V) (l r : FullEPT V) :
    (FullEPT.node e l r).weight w = l.weight w + r.weight w := by
  simp [weight]

@[simp]
theorem eptSumWeighted_leaf (w : V → ℝ) (v : V) :
    (FullEPT.leaf v).eptSumWeighted w = 0 := by
  simp [eptSumWeighted, eptSum]

@[simp]
theorem eptSumWeighted_node (w : V → ℝ) (e : Sym2 V) (l r : FullEPT V) :
    (FullEPT.node e l r).eptSumWeighted w =
      l.weight w + r.weight w + l.eptSumWeighted w + r.eptSumWeighted w := by
  simp [eptSumWeighted, eptSum]

@[simp]
theorem eptSumUnweighted_leaf (v : V) : (FullEPT.leaf v).eptSumUnweighted = 0 := by
  simp [eptSumUnweighted]

@[simp]
theorem eptSumUnweighted_node (e : Sym2 V) (l r : FullEPT V) :
    (FullEPT.node e l r).eptSumUnweighted =
      l.leafCount + r.leafCount + l.eptSumUnweighted + r.eptSumUnweighted := by
  simp [eptSumUnweighted]

theorem weight_ones (T : FullEPT V) : T.weight (fun _ ↦ 1) = (T.leafCount : ℝ) := by
  induction T with
  | leaf _ => simp [weight, leafCount]
  | node _ _ _ ihl ihr => simp [weight, leafCount, ihl, ihr]

theorem eptSumUnweighted_cast (T : FullEPT V) :
    (T.eptSumUnweighted : ℝ) = T.eptSumWeighted (fun _ ↦ 1) := by
  induction T with
  | leaf _ => simp
  | node _ l r ihl ihr =>
    simp only [eptSumUnweighted_node, eptSumWeighted_node, Nat.cast_add, ihl, ihr, weight_ones]

theorem eptSum_toGenEPT (w : V → ℝ) (x : Sym2 V → ℝ) (T : FullEPT V) :
    T.toGenEPT.eptSum w x = T.eptSum w x := by
  induction T with
  | leaf _ => rfl
  | node e l r ihl ihr =>
    have hw : ∀ t : FullEPT V, t.toGenEPT.weight w = t.weight w := by
      intro t
      induction t with
      | leaf _ => rfl
      | node _ _ _ ih1 ih2 => simp [toGenEPT, GenEPT.weight, weight, ih1, ih2]
    simp [toGenEPT, GenEPT.eptSum, eptSum, hw, ihl, ihr]

theorem eptSumAltAux_eq (w : V → ℝ) (x : Sym2 V → ℝ) (acc : ℝ) (T : FullEPT V) :
    T.eptSumAltAux w x acc = T.eptSum w x + acc * T.weight w := by
  induction T generalizing acc with
  | leaf v => simp [eptSumAltAux, eptSum, weight, mul_comm]
  | node e l r ihl ihr =>
    simp only [eptSumAltAux, eptSum, weight, ihl, ihr]
    ring

/-- **Equivalence of Definition 1 and Definition 2** (`def:EPT1`, `def:EPT2`) on `FullEPT`. -/
theorem eptSum_eq_eptSumAlt (w : V → ℝ) (x : Sym2 V → ℝ) (T : FullEPT V) :
    T.eptSum w x = T.eptSumAlt w x := by
  simp [eptSumAlt, eptSumAltAux_eq]

theorem depthSumAux_eq_eptSumAltAux (w : V → ℝ) (d : ℕ) (T : FullEPT V) :
    T.depthSumAux w d = T.eptSumAltAux w (fun _ ↦ 1) (d : ℝ) := by
  induction T generalizing d with
  | leaf v => rfl
  | node e l r ihl ihr =>
    simp only [depthSumAux, eptSumAltAux, ihl, ihr, Nat.cast_add, Nat.cast_one]

/-- Weighted EPT-sum equals the weighted sum of leaf depths (`main.tex:125, 128`). -/
theorem eptSumWeighted_eq_depthSum (w : V → ℝ) (T : FullEPT V) :
    T.eptSumWeighted w = T.depthSum w := by
  rw [eptSumWeighted, eptSum_eq_eptSumAlt, eptSumAlt, depthSum, depthSumAux_eq_eptSumAltAux]
  simp

theorem eptSumWeighted_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (T : FullEPT V) :
    0 ≤ T.eptSumWeighted w := by
  have hw_nonneg : ∀ t : FullEPT V, 0 ≤ t.weight w := by
    intro t
    induction t with
    | leaf v => exact hw v
    | node _ _ _ ihl ihr => exact add_nonneg ihl ihr
  induction T with
  | leaf _ => simp
  | node _ l r ihl ihr =>
    rw [eptSumWeighted_node]
    linarith [hw_nonneg l, hw_nonneg r]

/-- Depth of an edge `e` inside `T` (used for induction in Theorem 2). Returns `0` if `e` is the
root or absent. -/
def edgeDepth [DecidableEq V] (e : Sym2 V) : FullEPT V → ℕ
  | .leaf _ => 0
  | .node e' l r =>
      if e = e' then 0
      else if e ∈ l.edgeList then l.edgeDepth e + 1
      else if e ∈ r.edgeList then r.edgeDepth e + 1
      else 0

theorem mem_edgeList_iff {e : Sym2 V} {T : FullEPT V} :
    e ∈ T.edgeList ↔ e ∈ T.edges := by
  induction T with
  | leaf _ => simp [edgeList, edges]
  | node e' l r ihl ihr =>
    simp [edgeList, edges, ihl, ihr, or_assoc]

theorem mem_leafList_iff {v : V} {T : FullEPT V} :
    v ∈ T.leafList ↔ v ∈ T.leaves := by
  induction T with
  | leaf _ => simp [leafList, leaves]
  | node _ l r ihl ihr =>
    simp [leafList, leaves, ihl, ihr]

/-- Swapping the two children of the root leaves `edgeDepth` invariant when their edge sets are
disjoint. -/
theorem edgeDepth_swap_root [DecidableEq V] (e e' : Sym2 V) (l r : FullEPT V)
    (hdisj : Disjoint l.edges r.edges) :
    (FullEPT.node e' r l).edgeDepth e = (FullEPT.node e' l r).edgeDepth e := by
  simp only [edgeDepth]
  by_cases h0 : e = e'
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hl : e ∈ l.edgeList
    · have hr : e ∉ r.edgeList := fun hr' ↦
        Set.disjoint_left.mp hdisj (mem_edgeList_iff.mp hl) (mem_edgeList_iff.mp hr')
      simp [hl, hr]
    · by_cases hr : e ∈ r.edgeList <;> simp [hl, hr]

/-- If `e ≠ e'` and `e` lies in the left child `l`, then `edgeDepth` increases by `1` at the root.
-/
theorem edgeDepth_node_left [DecidableEq V] {e e' : Sym2 V} {l r : FullEPT V}
    (hne : e ≠ e') (hl : e ∈ l.edges) :
    (FullEPT.node e' l r).edgeDepth e = l.edgeDepth e + 1 := by
  simp [edgeDepth, hne, mem_edgeList_iff, hl]

end FullEPT

/-! ### Valid EPTs and Balanced EPTs on Trees -/

/-- Inductive validity predicate: `T : FullEPT V` is an EPT of the induced subtree `G[S]` of a
tree `G`. -/
inductive IsEPTOn {V : Type*} (G : SimpleGraph V) : Set V → FullEPT V → Prop where
  | leaf (v : V) : IsEPTOn G {v} (.leaf v)
  | node {S : Set V} {u v : V} {l r : FullEPT V}
      (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v)
      (hl : IsEPTOn G (S ∩ compSide G u v) l)
      (hr : IsEPTOn G (S ∩ compSide G v u) r) :
      IsEPTOn G S (.node s(u, v) l r)

/-- A full binary EPT of a tree `G` on its full vertex set. -/
def IsEPT {V : Type*} (G : SimpleGraph V) (T : FullEPT V) : Prop :=
  IsEPTOn G Set.univ T

/-- Explicit characterization of `IsEPT`. -/
theorem isEPT_iff {V : Type*} {G : SimpleGraph V} {T : FullEPT V} :
    IsEPT G T ↔ IsEPTOn G Set.univ T := Iff.rfl

/-- Inductive validity predicate: `T : FullEPT V` is an EPT of `G[S]` produced by recursively
choosing a `w`-balanced edge at every internal node. -/
inductive IsBalancedEPTOn {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    Set V → FullEPT V → Prop where
  | leaf (v : V) : IsBalancedEPTOn G w {v} (.leaf v)
  | node {S : Set V} {u v : V} {l r : FullEPT V}
      (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v)
      (hbal : IsBalancedEdgeOn G w S s(u, v))
      (hl : IsBalancedEPTOn G w (S ∩ compSide G u v) l)
      (hr : IsBalancedEPTOn G w (S ∩ compSide G v u) r) :
      IsBalancedEPTOn G w S (.node s(u, v) l r)

/-- A `w`-balanced EPT of a finite tree `G`. -/
def IsBalancedEPT {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (T : FullEPT V) : Prop :=
  IsBalancedEPTOn G w Set.univ T

/-- Explicit characterization of `IsBalancedEPT`. -/
theorem isBalancedEPT_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    {T : FullEPT V} : IsBalancedEPT G w T ↔ IsBalancedEPTOn G w Set.univ T := Iff.rfl

/-- An unweighted balanced EPT of a finite tree `G`. -/
def IsUnweightedBalancedEPT {V : Type*} [Fintype V] (G : SimpleGraph V) (T : FullEPT V) : Prop :=
  IsBalancedEPT G (fun _ ↦ 1) T

/-- Explicit characterization of `IsUnweightedBalancedEPT`. -/
theorem isUnweightedBalancedEPT_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {T : FullEPT V} :
    IsUnweightedBalancedEPT G T ↔ IsBalancedEPT G (fun _ ↦ 1) T := Iff.rfl

section EPTProperties

variable {V : Type*}

/-- Every balanced EPT is a valid EPT. -/
theorem IsBalancedEPTOn.isEPTOn [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Set V}
    {T : FullEPT V} (h : IsBalancedEPTOn G w S T) : IsEPTOn G S T := by
  induction h with
  | leaf v => exact IsEPTOn.leaf v
  | node hu hv hadj _ _ _ ihl ihr => exact IsEPTOn.node hu hv hadj ihl ihr

theorem IsBalancedEPT.isEPT [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {T : FullEPT V}
    (h : IsBalancedEPT G w T) : IsEPT G T :=
  h.isEPTOn

/-- The leaf set of a valid EPT on `S` equals `S`. -/
theorem IsEPTOn.leaves_eq {G : SimpleGraph V} (hG : G.IsTree) {S : Set V} {T : FullEPT V}
    (hT : IsEPTOn G S T) : T.leaves = S := by
  induction hT with
  | leaf v => rfl
  | @node S u v l r _ _ hadj _ _ ihl ihr =>
    simp only [FullEPT.leaves, ihl, ihr, ← Set.inter_union_distrib_left, union_compSide hG hadj,
      Set.inter_univ]

/-- Any subset `S` admitting an EPT induces a connected subgraph of `G`. -/
theorem IsEPTOn.connected {G : SimpleGraph V} {S : Set V} {T : FullEPT V}
    (hT : IsEPTOn G S T) (hG : G.IsTree) : (G.induce S).Connected := by
  induction hT with
  | leaf v =>
    have hne : Nonempty ↑({v} : Set V) := ⟨⟨v, rfl⟩⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    have ha' : a = v := ha
    have hb' : b = v := hb
    subst ha' hb'
    exact Reachable.refl _
  | @node S u v l r hu hv hadj _ _ ihl ihr =>
    have hunion : (S ∩ compSide G u v) ∪ (S ∩ compSide G v u) = S := by
      rw [← Set.inter_union_distrib_left, union_compSide hG hadj, Set.inter_univ]
    rw [← hunion]
    exact connected_induce_union_of_adj ihl ihr hadj ⟨hu, mem_compSide_self⟩ ⟨hv, mem_compSide_self⟩

/-- The leaf-weight sum of a valid EPT on `S` equals `setWeight w S`. -/
theorem IsEPTOn.weight_eq [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (w : V → ℝ) {S : Set V}
    {T : FullEPT V} (hT : IsEPTOn G S T) : T.weight w = setWeight w S := by
  induction hT with
  | leaf v => simp [FullEPT.weight]
  | @node S u v l r _ _ hadj _ _ ihl ihr =>
    simp only [FullEPT.weight, ihl, ihr, setWeight_inter_compSide_add hG w S hadj]

/-- The leaf count of a valid EPT on `S` equals `S.ncard`. -/
theorem IsEPTOn.leafCount_eq [Finite V] {G : SimpleGraph V} (hG : G.IsTree) {S : Set V}
    {T : FullEPT V} (hT : IsEPTOn G S T) : T.leafCount = S.ncard := by
  let _ : Fintype V := Fintype.ofFinite V
  have h1 := hT.weight_eq hG (fun _ ↦ 1)
  rw [FullEPT.weight_ones, setWeight_ones] at h1
  exact_mod_cast h1

/-- **Gluing lemma**: two valid EPTs on disjoint subsets `S₁` and `S₂` joined by an edge `s(u, v)`
glue into a valid EPT on `S₁ ∪ S₂`. -/
theorem IsEPTOn.glue {G : SimpleGraph V} (hG : G.IsTree) {S₁ S₂ : Set V} {u v : V}
    {l r : FullEPT V} (hl : IsEPTOn G S₁ l) (hr : IsEPTOn G S₂ r) (hdisj : Disjoint S₁ S₂)
    (hadj : G.Adj u v) (hu : u ∈ S₁) (hv : v ∈ S₂) :
    IsEPTOn G (S₁ ∪ S₂) (.node s(u, v) l r) := by
  obtain ⟨hsub₁, hsub₂⟩ := subset_compSide_of_disjoint_adj hG (hl.connected hG) (hr.connected hG)
    hdisj hadj hu hv
  have hL : (S₁ ∪ S₂) ∩ compSide G u v = S₁ := by
    ext x
    constructor
    · rintro ⟨hx₁ | hx₂, hxu⟩
      · exact hx₁
      · exact False.elim (Set.disjoint_left.mp (disjoint_compSide hG hadj) hxu (hsub₂ hx₂))
    · intro hx₁
      exact ⟨Or.inl hx₁, hsub₁ hx₁⟩
  have hR : (S₁ ∪ S₂) ∩ compSide G v u = S₂ := by
    ext x
    constructor
    · rintro ⟨hx₁ | hx₂, hxv⟩
      · exact False.elim (Set.disjoint_left.mp (disjoint_compSide hG hadj) (hsub₁ hx₁) hxv)
      · exact hx₂
    · intro hx₂
      exact ⟨Or.inr hx₂, hsub₂ hx₂⟩
  exact IsEPTOn.node (Or.inl hu) (Or.inr hv) hadj (hL.symm ▸ hl) (hR.symm ▸ hr)

/-- Swapping the two children of a root node preserves validity. -/
theorem IsEPTOn.swap_root {G : SimpleGraph V} {S : Set V} {e : Sym2 V} {l r : FullEPT V}
    (h : IsEPTOn G S (.node e l r)) : IsEPTOn G S (.node e r l) := by
  cases h with
  | node hu hv hadj hl hr =>
    rw [Sym2.eq_swap]
    exact IsEPTOn.node hv hu hadj.symm hr hl

/-- The internal edge set of a valid EPT on `S` equals `{e | IsEdgeIn G S e}`. -/
theorem IsEPTOn.edges_eq {G : SimpleGraph V} (hG : G.IsTree) {S : Set V} {T : FullEPT V}
    (hT : IsEPTOn G S T) : T.edges = {e : Sym2 V | IsEdgeIn G S e} := by
  induction hT with
  | leaf v =>
    ext e
    simp only [FullEPT.edges, Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
    intro he
    obtain ⟨a, b, _, ha, hb, hab⟩ := isEdgeIn_iff.mp he
    have ha' : a = v := ha
    have hb' : b = v := hb
    exact hab.ne (ha'.trans hb'.symm)
  | @node S u v l r hu hv hadj _ _ ihl ihr =>
    ext e
    simp only [FullEPT.edges, Set.mem_union, Set.mem_singleton_iff, ihl, ihr, Set.mem_ofPred_eq]
    constructor
    · rintro ((rfl | he₁) | he₂)
      · exact isEdgeIn_mk_iff.mpr ⟨hu, hv, hadj⟩
      · obtain ⟨a, b, rfl, ha, hb, hab⟩ := isEdgeIn_iff.mp he₁
        exact isEdgeIn_mk_iff.mpr ⟨ha.1, hb.1, hab⟩
      · obtain ⟨a, b, rfl, ha, hb, hab⟩ := isEdgeIn_iff.mp he₂
        exact isEdgeIn_mk_iff.mpr ⟨ha.1, hb.1, hab⟩
    · intro he
      obtain ⟨a, b, rfl, ha, hb, hab⟩ := isEdgeIn_iff.mp he
      rcases mem_compSide_or_swap hG hadj a with hau | hav <;>
        rcases mem_compSide_or_swap hG hadj b with hbu | hbv
      · exact Or.inl (Or.inr (isEdgeIn_mk_iff.mpr ⟨⟨ha, hau⟩, ⟨hb, hbu⟩, hab⟩))
      · exact Or.inl (Or.inl (edge_eq_of_adj_compSide hG hadj hab hau hbv))
      · rw [Sym2.eq_swap]
        exact Or.inl (Or.inl (edge_eq_of_adj_compSide hG hadj hab.symm hbu hav))
      · exact Or.inr (isEdgeIn_mk_iff.mpr ⟨⟨ha, hav⟩, ⟨hb, hbv⟩, hab⟩)

/-- Every connected subset `S` of a finite tree admits a balanced EPT (and hence an EPT). -/
theorem exists_isBalancedEPTOn [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (w : V → ℝ)
    {S : Set V} (hS : (G.induce S).Connected) : ∃ T : FullEPT V, IsBalancedEPTOn G w S T := by
  suffices h : ∀ n : ℕ, ∀ (S : Set V), (G.induce S).Connected → S.ncard = n →
      ∃ T, IsBalancedEPTOn G w S T from h _ S hS rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS hn
    by_cases hedge : ∃ e, IsEdgeIn G S e
    · obtain ⟨e, hbal⟩ := exists_isBalancedEdgeOn (G := G) (w := w) (S := S) hedge
      obtain ⟨u, v, rfl, hu, hv, hadj⟩ := isEdgeIn_iff.mp (isBalancedEdgeOn_iff.mp hbal).1
      have hconn₁ := connected_induce_inter_compSide hG hS (v := v) hu
      have hconn₂ := connected_induce_inter_compSide hG hS (v := u) hv
      have hdisj : Disjoint (S ∩ compSide G u v) (S ∩ compSide G v u) :=
        (disjoint_compSide hG hadj).mono Set.inter_subset_right Set.inter_subset_right
      have hunion : (S ∩ compSide G u v) ∪ (S ∩ compSide G v u) = S := by
        rw [← Set.inter_union_distrib_left, union_compSide hG hadj, Set.inter_univ]
      have hsum : (S ∩ compSide G u v).ncard + (S ∩ compSide G v u).ncard = n := by
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion, hn]
      have hpos₁ : 0 < (S ∩ compSide G u v).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu, mem_compSide_self⟩
      have hpos₂ : 0 < (S ∩ compSide G v u).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv, mem_compSide_self⟩
      obtain ⟨l, hl⟩ := ih _ (by omega) _ hconn₁ rfl
      obtain ⟨r, hr⟩ := ih _ (by omega) _ hconn₂ rfl
      exact ⟨.node s(u, v) l r, IsBalancedEPTOn.node hu hv hadj hbal hl hr⟩
    · obtain ⟨⟨v₀, hv₀⟩⟩ := hS.nonempty
      have hS_eq : S = {v₀} := by
        ext x
        constructor
        · intro hx
          obtain ⟨w⟩ := hS ⟨v₀, hv₀⟩ ⟨x, hx⟩
          cases w with
          | nil => exact rfl
          | @cons _ y _ hvy _ =>
            exact False.elim (hedge ⟨s(v₀, y.1), isEdgeIn_mk_iff.mpr ⟨hv₀, y.2, hvy⟩⟩)
        · rintro rfl
          exact hv₀
      rw [hS_eq]
      exact ⟨.leaf v₀, IsBalancedEPTOn.leaf v₀⟩

/-- Every finite tree admits a balanced EPT. -/
theorem exists_isBalancedEPT [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (w : V → ℝ) :
    ∃ T : FullEPT V, IsBalancedEPT G w T := by
  have hne : Nonempty ↑(Set.univ : Set V) :=
    let ⟨v⟩ := hG.connected.nonempty; ⟨⟨v, Set.mem_univ v⟩⟩
  have hU : (G.induce (Set.univ : Set V)).Connected := by
    refine ⟨fun ⟨x, _⟩ ⟨y, _⟩ ↦ ?_⟩
    obtain ⟨w⟩ := hG.connected x y
    exact ⟨w.induce Set.univ fun _ _ ↦ trivial⟩
  exact exists_isBalancedEPTOn hG w hU

/-- Every finite tree admits a valid EPT. -/
theorem exists_isEPT [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    ∃ T : FullEPT V, IsEPT G T := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨T, hT⟩ := exists_isBalancedEPT hG (fun _ ↦ 1)
  exact ⟨T, hT.isEPT⟩

/-- The set of EPT-sum values attained by valid EPTs of `G[S]` is finite. -/
theorem finite_eptSumWeighted_range [Finite V] {G : SimpleGraph V} (hG : G.IsTree) (w : V → ℝ)
    (S : Set V) :
    {c : ℝ | ∃ T : FullEPT V, IsEPTOn G S T ∧ T.eptSumWeighted w = c}.Finite := by
  let _ : Fintype V := Fintype.ofFinite V
  suffices h : ∀ n : ℕ, ∀ (S : Set V), S.ncard = n →
      {c : ℝ | ∃ T : FullEPT V, IsEPTOn G S T ∧ T.eptSumWeighted w = c}.Finite from h _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hn
    let F : V × V → Set ℝ := fun p ↦
      (fun q : ℝ × ℝ ↦ setWeight w S + q.1 + q.2) ''
        ({c : ℝ | ∃ l : FullEPT V, IsEPTOn G (S ∩ compSide G p.1 p.2) l ∧ l.eptSumWeighted w = c} ×ˢ
         {c : ℝ | ∃ r : FullEPT V, IsEPTOn G (S ∩ compSide G p.2 p.1) r ∧ r.eptSumWeighted w = c})
    have hsub : {c : ℝ | ∃ T : FullEPT V, IsEPTOn G S T ∧ T.eptSumWeighted w = c} ⊆
        {0} ∪ ⋃ p ∈ {p : V × V | p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2}, F p := by
      rintro c ⟨T, hT, rfl⟩
      cases hT with
      | leaf v => left; simp
      | @node _ u v l r hu hv hadj hl hr =>
        right
        refine Set.mem_biUnion (show (u, v) ∈ {p : V × V | p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2} from
          ⟨hu, hv, hadj⟩) ?_
        refine ⟨(l.eptSumWeighted w, r.eptSumWeighted w), ⟨⟨l, hl, rfl⟩, ⟨r, hr, rfl⟩⟩, ?_⟩
        rw [FullEPT.eptSumWeighted_node, hl.weight_eq hG w, hr.weight_eq hG w,
          setWeight_inter_compSide_add hG w S hadj]
    refine Set.Finite.subset ?_ hsub
    refine (Set.finite_singleton 0).union ((Set.toFinite _).biUnion fun p hp ↦ ?_)
    obtain ⟨hu, hv, hadj⟩ := hp
    have hdisj : Disjoint (S ∩ compSide G p.1 p.2) (S ∩ compSide G p.2 p.1) :=
      (disjoint_compSide hG hadj).mono Set.inter_subset_right Set.inter_subset_right
    have hunion : (S ∩ compSide G p.1 p.2) ∪ (S ∩ compSide G p.2 p.1) = S := by
      rw [← Set.inter_union_distrib_left, union_compSide hG hadj, Set.inter_univ]
    have hsum : (S ∩ compSide G p.1 p.2).ncard + (S ∩ compSide G p.2 p.1).ncard = n := by
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion, hn]
    have hpos₁ : 0 < (S ∩ compSide G p.1 p.2).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨p.1, hu, mem_compSide_self⟩
    have hpos₂ : 0 < (S ∩ compSide G p.2 p.1).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨p.2, hv, mem_compSide_self⟩
    exact ((ih _ (by omega) _ rfl).prod (ih _ (by omega) _ rfl)).image _

/-- **Optimal EPT-sum** (`def:EPT1`, `main.tex:119`):
the minimum weighted EPT-sum over all valid EPTs of `G`. -/
noncomputable def optEptSum (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ T : FullEPT V, IsEPT G T ∧ T.eptSumWeighted w = c}

/-- Optimal unweighted EPT-sum of a finite tree `G`. -/
noncomputable def optEptSumUnweighted (G : SimpleGraph V) : ℝ :=
  optEptSum G (fun _ ↦ 1)

/-- `optEptSumUnweighted G` equals `optEptSum G (fun _ ↦ 1)`. -/
theorem optEptSumUnweighted_eq (G : SimpleGraph V) :
    optEptSumUnweighted G = optEptSum G (fun _ ↦ 1) := by
  simp [optEptSumUnweighted]

/-- For any finite tree `G` and vertex weights `w`, there exists an optimal EPT achieving
`optEptSum G w`. -/
theorem exists_optimal_isEPT [Finite V] {G : SimpleGraph V} (hG : G.IsTree) (w : V → ℝ) :
    ∃ T : FullEPT V, IsEPT G T ∧ T.eptSumWeighted w = optEptSum G w := by
  classical
  let S : Set ℝ := {c : ℝ | ∃ T : FullEPT V, IsEPT G T ∧ T.eptSumWeighted w = c}
  have hfin : S.Finite := finite_eptSumWeighted_range hG w Set.univ
  have hne : S.Nonempty := by
    obtain ⟨T, hT⟩ := exists_isEPT hG
    exact ⟨T.eptSumWeighted w, T, hT, rfl⟩
  let _ : Fintype ↑S := hfin.fintype
  have hfs_ne : hfin.toFinset.Nonempty := by
    obtain ⟨c, hc⟩ := hne
    exact ⟨c, hfin.mem_toFinset.mpr hc⟩
  obtain ⟨m, hm_fs, hmin⟩ := Finset.exists_min_image hfin.toFinset id hfs_ne
  have hmS : m ∈ S := hfin.mem_toFinset.mp hm_fs
  have hle : ∀ c ∈ S, m ≤ c := fun c hc ↦ hmin c (hfin.mem_toFinset.mpr hc)
  have heq : sInf S = m := le_antisymm (csInf_le ⟨m, hle⟩ hmS) (le_csInf hne hle)
  rw [optEptSum, heq]
  exact hmS

/-- `optEptSum G w` is a lower bound on the EPT-sum of every valid EPT of `G`. -/
theorem optEptSum_le [Finite V] {G : SimpleGraph V} (hG : G.IsTree) (w : V → ℝ)
    {T : FullEPT V} (hT : IsEPT G T) : optEptSum G w ≤ T.eptSumWeighted w := by
  let S : Set ℝ := {c : ℝ | ∃ T' : FullEPT V, IsEPT G T' ∧ T'.eptSumWeighted w = c}
  have hbdd : BddBelow S := (finite_eptSumWeighted_range hG w Set.univ).bddBelow
  exact csInf_le hbdd ⟨T, hT, rfl⟩

/-- Every valid full binary EPT embeds into a valid general EPT of `G`. -/
theorem IsEPTOn.isGenEPTOn {G : SimpleGraph V} (hG : G.IsTree) {S : Set V} {T : FullEPT V}
    (hT : IsEPTOn G S T) : IsGenEPTOn G S T.toGenEPT := by
  suffices h : ∀ (H : SimpleGraph V), H ≤ G → (∀ a b, a ∈ S → b ∈ S → G.Adj a b → H.Adj a b) →
      IsGenEPTOn H S T.toGenEPT from h G le_rfl (fun _ _ _ _ hab ↦ hab)
  induction hT with
  | leaf v =>
    intro H _ _
    exact IsGenEPTOn.leaf H v
  | @node S u v l r hu hv hadj hl hr ihl ihr =>
    intro H hHG hagree
    have hadjH : H.Adj u v := hagree u v hu hv hadj
    have hH_le : H.deleteEdges {s(u, v)} ≤ G.deleteEdges {s(u, v)} :=
      SimpleGraph.deleteEdges_mono hHG
    have hbridge : ¬ ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro hreach
      have hG_reach : (G.deleteEdges {s(u, v)}).Reachable u v :=
        (hreach.map (SimpleGraph.Embedding.induce S).toHom).mono hH_le
      exact not_mem_compSide_other hG hadj (mem_compSide_iff.mpr hG_reach)
    have hconnS : (G.induce S).Connected := (IsEPTOn.node hu hv hadj hl hr).connected hG
    have hEq_ind : (H.deleteEdges {s(u, v)}).induce S = (G.deleteEdges {s(u, v)}).induce S := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hHG h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hagree a b ha hb h1, h2⟩⟩
    have hside_eq : ∀ (a b : V) (ha : a ∈ S) (_hb : b ∈ S), s(a, b) = s(u, v) →
        {x : V | ∃ hx : x ∈ S,
          ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨a, ha⟩ ⟨x, hx⟩} =
        S ∩ compSide G a b := by
      intro a b ha _ heq
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_compSide_iff, hEq_ind]
      constructor
      · rintro ⟨hx, hr'⟩
        refine ⟨hx, ?_⟩
        rw [heq]
        exact (reachable_deleteEdges_induce_iff hG hconnS ha hx).mp hr'
      · rintro ⟨hx, hr'⟩
        refine ⟨hx, ?_⟩
        rw [heq] at hr'
        exact (reachable_deleteEdges_induce_iff hG hconnS ha hx).mpr hr'
    have hpart : ∀ x (hx : x ∈ S),
        ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨u, hu⟩ ⟨x, hx⟩ ∨
        ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨v, hv⟩ ⟨x, hx⟩ := by
      intro x hx
      rw [hEq_ind, reachable_deleteEdges_induce_iff hG hconnS hu hx,
        reachable_deleteEdges_induce_iff hG hconnS hv hx]
      rcases mem_compSide_or_swap hG hadj x with h1 | h2
      · exact Or.inl (mem_compSide_iff.mp h1)
      · rw [mem_compSide_iff, Sym2.eq_swap] at h2
        exact Or.inr h2
    have hS₁ : {x : V | ∃ hx : x ∈ S,
        ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨u, hu⟩ ⟨x, hx⟩} = S ∩ compSide G u v :=
      hside_eq u v hu hv rfl
    have hS₂ : {x : V | ∃ hx : x ∈ S,
        ((H.deleteEdges {s(u, v)}).induce S).Reachable ⟨v, hv⟩ ⟨x, hx⟩} = S ∩ compSide G v u :=
      hside_eq v u hv hu Sym2.eq_swap
    refine IsGenEPTOn.binary hu hv hadjH hbridge hpart ?_ ?_
    · rw [hS₁]
      refine ihl (H.deleteEdges {s(u, v)}) (hH_le.trans (SimpleGraph.deleteEdges_le _)) ?_
      intro a b ha hb hab
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hagree a b ha.1 hb.1 hab, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_mem_compSide_other hG hadj hb.2
      · exact not_mem_compSide_other hG hadj ha.2
    · rw [hS₂]
      refine ihr (H.deleteEdges {s(u, v)}) (hH_le.trans (SimpleGraph.deleteEdges_le _)) ?_
      intro a b ha hb hab
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hagree a b ha.1 hb.1 hab, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_mem_compSide_other hG hadj.symm ha.2
      · exact not_mem_compSide_other hG hadj.symm hb.2

end EPTProperties

end Papers.arxiv_2402_05560
