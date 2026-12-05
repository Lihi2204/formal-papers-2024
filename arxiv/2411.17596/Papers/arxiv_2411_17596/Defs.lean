module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, Lukas Lee George, Fanny
   Hauser, Jesse Palarus, "Arcee: An OCM-Solver", arXiv:2411.17596,
   https://arxiv.org/abs/2411.17596. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for One-Sided Crossing Minimization and Weighted Feedback Arc Set

This module defines the fundamental mathematical objects of Boehmer, George, Hauser, and Palarus,
*"Arcee: An OCM-Solver"* (`arXiv:2411.17596`, Sections 1, 2, 3, 5, and 7):

## Main definitions

* `Papers.arxiv_2411_17596.OCMInstance`: bipartite graph $G = ((A \cup B), E)$ with fixed set $A$
  and free set $B$, together with its canonical `SimpleGraph (A ⊕ B)` view `toSimpleGraph` and
  open neighborhoods `freeNeighbors`, `fixedNeighbors`, and `setNeighborhood`.
* `Papers.arxiv_2411_17596.Order`: linear orderings $B \simeq \mathrm{Fin}\,|B|$ of a finite
  vertex set, with rank construction `orderOfStrictTotalOrder`, `orderOfInjective`, `orderOfList`,
  and `restrictOrder`.
* `Papers.arxiv_2411_17596.OCMInstance.crossingNum`, `crossingMatrix`, `crossingDiffMatrix`,
  `crossingCount`, `edgePairCrossings`, `trivialLowerBound`: pairwise crossing counts $c_{uv}$,
  skew-symmetric difference matrix $M' = M - M^\top$, total crossings, and trivial lower bound
  $L = \sum_{\{u,v\}} \min(c_{uv}, c_{vu})$.
* `Papers.arxiv_2411_17596.WeightedDigraph`, `OCMInstance.penaltyGraph`,
  `OCMInstance.penaltyWeightedDigraph`, `IsFeedbackArcSet`, `IsOptimalFAS`, `reversedArcs`,
  `IsTopologicalOrdering`: weighted directed graphs, the OCM penalty graph $G_p$, and Weighted
  Feedback Arc Set (FAS).
* `Papers.arxiv_2411_17596.IsSimpleCycle`, `cycleEdges`, `IsSimpleCycleEdgeSet`: simple directed
  cycles and their edge sets on a `Digraph`.

## Main results

* `Papers.arxiv_2411_17596.straightLineSegmentsCross_iff`: geometric characterization showing two
  straight-line edges drawn between parallel lines $y = 1$ and $y = 0$ cross in their open interior
  if and only if their endpoints invert order.
* `Papers.arxiv_2411_17596.OCMInstance.edgePairCrossings_eq_crossingCount`: total edge-pair
  crossings equal $\sum_{\pi(u) < \pi(v)} c_{uv}$.
* `Papers.arxiv_2411_17596.OCMInstance.trivialLowerBound_eq_sum_lt`: invariance of the trivial
  lower bound $L$ rewritten as a sum over pairs ordered by any linear ordering $\pi$.
* `Papers.arxiv_2411_17596.acyclic_iff_exists_isTopologicalOrdering`: finite digraph acyclicity
  is equivalent to admitting a topological ordering (via `Cslib.Algorithms.Lean.DFS`).
-/

public section

namespace Papers.arxiv_2411_17596

open scoped List Matrix

/-! ### Bipartite OCM Instances and Neighborhoods -/

/-- An instance of One-Sided Crossing Minimization (OCM) on fixed vertex set `A` and free vertex
set `B`, specified by the bipartite incidence relation `adj a b` between `a : A` and `b : B`
(`main.tex:164-166`, `main.tex:246-248`). The linear order on `A` is supplied via `[LinearOrder A]`
wherever crossings are evaluated. -/
@[ext]
structure OCMInstance (A B : Type*) where
  /-- Incidence relation between a fixed vertex `a : A` and a free vertex `b : B`. -/
  adj : A → B → Prop

namespace OCMInstance

variable {A B : Type*}

/-- Canonical bipartite `SimpleGraph (A ⊕ B)` associated with an `OCMInstance`. -/
def toSimpleGraph (G : OCMInstance A B) : SimpleGraph (A ⊕ B) where
  Adj
    | Sum.inl a, Sum.inr b => G.adj a b
    | Sum.inr b, Sum.inl a => G.adj a b
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

@[simp]
theorem toSimpleGraph_adj_inl_inr (G : OCMInstance A B) (a : A) (b : B) :
    G.toSimpleGraph.Adj (Sum.inl a) (Sum.inr b) ↔ G.adj a b := by
  rfl

@[simp]
theorem toSimpleGraph_adj_inr_inl (G : OCMInstance A B) (b : B) (a : A) :
    G.toSimpleGraph.Adj (Sum.inr b) (Sum.inl a) ↔ G.adj a b := by
  rfl

@[simp]
theorem not_toSimpleGraph_adj_inl_inl (G : OCMInstance A B) (a₁ a₂ : A) :
    ¬ G.toSimpleGraph.Adj (Sum.inl a₁) (Sum.inl a₂) := by
  exact id

@[simp]
theorem not_toSimpleGraph_adj_inr_inr (G : OCMInstance A B) (b₁ b₂ : B) :
    ¬ G.toSimpleGraph.Adj (Sum.inr b₁) (Sum.inr b₂) := by
  exact id

instance instDecidableRelToSimpleGraph (G : OCMInstance A B) [DecidableRel G.adj] :
    DecidableRel G.toSimpleGraph.Adj
  | Sum.inl a, Sum.inr b => decidable_of_iff (G.adj a b) (G.toSimpleGraph_adj_inl_inr a b).symm
  | Sum.inr b, Sum.inl a => decidable_of_iff (G.adj a b) (G.toSimpleGraph_adj_inr_inl b a).symm
  | Sum.inl a₁, Sum.inl a₂ => isFalse (G.not_toSimpleGraph_adj_inl_inl a₁ a₂)
  | Sum.inr b₁, Sum.inr b₂ => isFalse (G.not_toSimpleGraph_adj_inr_inr b₁ b₂)

/-- Induced subinstance obtained by restricting the free vertex set to a subset `S ⊆ B`
(`main.tex:361`). -/
def induceFree (G : OCMInstance A B) (S : Set B) : OCMInstance A S where
  adj a b := G.adj a b.1

@[simp]
theorem induceFree_adj (G : OCMInstance A B) (S : Set B) (a : A) (b : S) :
    (G.induceFree S).adj a b ↔ G.adj a b.1 := by
  rfl

/-- Decidability of adjacency in `G.induceFree S`. -/
instance instDecidableRelInduceFreeAdj (G : OCMInstance A B) [DecidableRel G.adj] (S : Set B) :
    DecidableRel (G.induceFree S).adj :=
  fun a b => inferInstanceAs (Decidable (G.adj a b.1))

/-- Open neighborhood $N(b) \subseteq A$ of a free vertex `b : B` (`main.tex:247`). -/
def freeNeighbors [Fintype A] (G : OCMInstance A B) [DecidableRel G.adj] (b : B) : Finset A :=
  Finset.univ.filter fun a => G.adj a b

@[simp]
theorem mem_freeNeighbors [Fintype A] (G : OCMInstance A B) [DecidableRel G.adj] {a : A} {b : B} :
    a ∈ G.freeNeighbors b ↔ G.adj a b := by
  simp [freeNeighbors]

/-- Open neighborhood $N(a) \subseteq B$ of a fixed vertex `a : A` (`main.tex:247`). -/
def fixedNeighbors [Fintype B] (G : OCMInstance A B) [DecidableRel G.adj] (a : A) : Finset B :=
  Finset.univ.filter fun b => G.adj a b

@[simp]
theorem mem_fixedNeighbors [Fintype B] (G : OCMInstance A B) [DecidableRel G.adj] {a : A} {b : B} :
    b ∈ G.fixedNeighbors a ↔ G.adj a b := by
  simp [fixedNeighbors]

/-- Neighborhood union $N(U) = \bigcup_{u \in U} N(u) \subseteq A$ of a set of free vertices
`U : Finset B` (`main.tex:247`). -/
def setNeighborhood [Fintype A] [DecidableEq A] (G : OCMInstance A B) [DecidableRel G.adj]
    (U : Finset B) : Finset A :=
  U.biUnion G.freeNeighbors

@[simp]
theorem mem_setNeighborhood [Fintype A] [DecidableEq A] (G : OCMInstance A B) [DecidableRel G.adj]
    {U : Finset B} {a : A} :
    a ∈ G.setNeighborhood U ↔ ∃ b ∈ U, G.adj a b := by
  simp [setNeighborhood]

end OCMInstance

/-! ### Linear Orderings of Finite Vertex Sets -/

/-- A linear ordering of a finite vertex set `V`, represented as a position bijection
`V ≃ Fin (Fintype.card V)` where `π u < π v` means `u` precedes `v` (`main.tex:166`,
`main.tex:483`). -/
abbrev Order (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

/-- Every finite type admits at least one linear ordering. -/
theorem nonempty_order (V : Type*) [Fintype V] : Nonempty (Order V) :=
  ⟨Fintype.equivFin V⟩

section RankEquiv

variable {V : Type*} [Fintype V]

/-- Position bijection induced by an arbitrary strict total order `r` on a finite type `V`,
mapping each `v : V` to the number of elements strictly preceding it. -/
noncomputable def orderOfStrictTotalOrder (r : V → V → Prop) [IsStrictTotalOrder V r] :
    Order V := by
  classical
  let rank : V → Fin (Fintype.card V) := fun v =>
    ⟨(Finset.univ.filter fun w => r w v).card, by
      have hsub : (Finset.univ.filter fun w => r w v) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have hv : v ∈ Finset.univ.filter fun w => r w v := by
          rw [h]
          exact Finset.mem_univ v
        exact irrefl_of r v (Finset.mem_filter.mp hv).2
      exact Finset.card_lt_card hsub⟩
  have hmono : ∀ {u v : V}, r u v → rank u < rank v := by
    intro u v huv
    change (Finset.univ.filter fun w => r w u).card < (Finset.univ.filter fun w => r w v).card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun w hw => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact trans_of r hw huv
    · have hu : u ∈ Finset.univ.filter fun w => r w v := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact huv
      rw [← h] at hu
      exact irrefl_of r u (Finset.mem_filter.mp hu).2
  have hinj : Function.Injective rank := by
    intro u v huv
    rcases trichotomous_of r u v with hlt | heq | hgt
    · exact absurd huv (ne_of_lt (hmono hlt))
    · exact heq
    · exact absurd huv (ne_of_gt (hmono hgt))
  exact Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card rank).mpr
    ⟨hinj, by simp⟩)

/-- `orderOfStrictTotalOrder r` strictly preserves and reflects the relation `r`. -/
theorem orderOfStrictTotalOrder_lt_iff (r : V → V → Prop) [IsStrictTotalOrder V r] (u v : V) :
    orderOfStrictTotalOrder r u < orderOfStrictTotalOrder r v ↔ r u v := by
  constructor
  · intro hlt
    rcases trichotomous_of r u v with huv | rfl | hvu
    · exact huv
    · exact absurd hlt (lt_irrefl _)
    · have hback : orderOfStrictTotalOrder r v < orderOfStrictTotalOrder r u := by
        classical
        change (Finset.univ.filter fun w => r w v).card <
          (Finset.univ.filter fun w => r w u).card
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => ?_, fun h => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact trans_of r hw hvu
        · have hv : v ∈ Finset.univ.filter fun w => r w u := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hvu
          rw [← h] at hv
          exact irrefl_of r v (Finset.mem_filter.mp hv).2
      exact absurd (lt_trans hlt hback) (lt_irrefl _)
  · intro huv
    classical
    change (Finset.univ.filter fun w => r w u).card <
      (Finset.univ.filter fun w => r w v).card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun w hw => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact trans_of r hw huv
    · have hu : u ∈ Finset.univ.filter fun w => r w v := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact huv
      rw [← h] at hu
      exact irrefl_of r u (Finset.mem_filter.mp hu).2

omit [Fintype V] in
private theorem strictTotalOrderOfInjective {α : Type*} [LinearOrder α] (f : V → α)
    (hf : Function.Injective f) : IsStrictTotalOrder V (fun u v => f u < f v) where
  irrefl v := lt_irrefl (f v)
  trans _ _ _ := lt_trans
  trichotomous _ _ h1 h2 := hf (le_antisymm (not_lt.mp h2) (not_lt.mp h1))

/-- Linear ordering of `V` induced by an injective key function `f : V → α` into any linearly
ordered type `α`. -/
noncomputable def orderOfInjective {α : Type*} [LinearOrder α] (f : V → α)
    (hf : Function.Injective f) : Order V :=
  @orderOfStrictTotalOrder V _ (fun u v => f u < f v) (strictTotalOrderOfInjective f hf)

/-- `orderOfInjective f hf` preserves and reflects `<` along `f`. -/
theorem orderOfInjective_lt_iff {α : Type*} [LinearOrder α] (f : V → α)
    (hf : Function.Injective f) (u v : V) :
    orderOfInjective f hf u < orderOfInjective f hf v ↔ f u < f v :=
  @orderOfStrictTotalOrder_lt_iff V _ (fun u v => f u < f v) (strictTotalOrderOfInjective f hf) u v

/-- Restriction of a linear ordering `π` on `V` to a subset `S : Set V`. -/
noncomputable def restrictOrder (π : Order V) (S : Set V) [Fintype S] : Order S :=
  orderOfInjective (fun s : S => π s.1) (π.injective.comp Subtype.val_injective)

/-- `restrictOrder π S` agrees with `π` on all pairs in `S`. -/
theorem restrictOrder_lt_iff (π : Order V) (S : Set V) [Fintype S] (u v : S) :
    restrictOrder π S u < restrictOrder π S v ↔ π u.1 < π v.1 :=
  orderOfInjective_lt_iff (fun s : S => π s.1) (π.injective.comp Subtype.val_injective) u v

/-- Linear ordering of `V` induced by a list `l : List V` containing every vertex. -/
noncomputable def orderOfList [DecidableEq V] (l : List V) (hmem : ∀ v, v ∈ l) : Order V :=
  orderOfInjective (fun v => l.idxOf v) fun u v huv => by
    have hu : l.idxOf u < l.length := List.idxOf_lt_length_iff.mpr (hmem u)
    have hv : l.idxOf v < l.length := List.idxOf_lt_length_iff.mpr (hmem v)
    have hget : l[l.idxOf u]'hu = l[l.idxOf v]'hv := by
      congr 1
    simpa [List.getElem_idxOf] using hget

/-- `orderOfList` orders vertices by their index in `l`. -/
theorem orderOfList_lt_iff [DecidableEq V] (l : List V) (hmem : ∀ v, v ∈ l) (u v : V) :
    orderOfList l hmem u < orderOfList l hmem v ↔ l.idxOf u < l.idxOf v :=
  orderOfInjective_lt_iff (fun v => l.idxOf v) _ u v

/-- Duplicate-free list of all vertices of `V` in the order specified by `π : Order V`. -/
def listOfOrder (π : Order V) : List V :=
  (List.finRange (Fintype.card V)).map π.symm

theorem nodup_listOfOrder (π : Order V) : (listOfOrder π).Nodup :=
  (List.nodup_finRange _).map π.symm.injective

theorem mem_listOfOrder (π : Order V) (v : V) : v ∈ listOfOrder π := by
  simp only [listOfOrder, List.mem_map, List.mem_finRange, true_and]
  exact ⟨π v, π.symm_apply_apply v⟩

omit [Fintype V] in
private theorem idxOf_lt_of_pair_sublist [DecidableEq V] :
    ∀ {l : List V} {u v : V}, l.Nodup → [u, v] <+ l → l.idxOf u < l.idxOf v
  | [], _, _, _, h => by simp at h
  | x :: xs, u, v, hl, h => by
    rw [List.nodup_cons] at hl
    rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, hrl⟩
    · have hxu : x ≠ u := fun h' => hl.1 (h' ▸ h.subset List.mem_cons_self)
      have hxv : x ≠ v := fun h' => hl.1 (h' ▸ h.subset (by simp))
      rw [List.idxOf_cons_ne _ hxu, List.idxOf_cons_ne _ hxv]
      exact Nat.succ_lt_succ (idxOf_lt_of_pair_sublist hl.2 h)
    · obtain ⟨hxu, rfl⟩ : x = u ∧ r = [v] := by simpa using hr.symm
      subst hxu
      have hxv : x ≠ v := fun h' => hl.1 (h' ▸ List.singleton_sublist.mp hrl)
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hxv]
      exact Nat.succ_pos _

theorem sublist_pair_listOfOrder_iff (π : Order V) (u v : V) :
    [u, v] <+ listOfOrder π ↔ π u < π v := by
  constructor
  · intro hsub
    classical
    have hnd := nodup_listOfOrder π
    have hidx : (listOfOrder π).idxOf u < (listOfOrder π).idxOf v :=
      idxOf_lt_of_pair_sublist hnd hsub
    have hval : ∀ w : V, (listOfOrder π).idxOf w = (π w).val := by
      intro w
      have hlen : (π w).val < (listOfOrder π).length := by
        simp [listOfOrder]
      have hlen' : (listOfOrder π).idxOf w < (listOfOrder π).length :=
        List.idxOf_lt_length_iff.mpr (mem_listOfOrder π w)
      have hget : (listOfOrder π)[(π w).val]'hlen = w := by
        simp [listOfOrder]
      have hget' : (listOfOrder π)[(listOfOrder π).idxOf w]'hlen' = w :=
        List.getElem_idxOf hlen'
      exact (List.Nodup.getElem_inj_iff hnd).mp (hget'.trans hget.symm)
    rw [hval u, hval v] at hidx
    exact hidx
  · intro hlt
    have hpair : ∀ (n i j : ℕ) (hij : i < j) (hj : j < n),
        [(⟨i, lt_trans hij hj⟩ : Fin n), ⟨j, hj⟩] <+ List.finRange n := by
      intro n
      induction n with
      | zero => intro _ _ _ hj; omega
      | succ n ih =>
        intro i j hij hj
        rw [List.finRange_succ]
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j =>
            apply List.Sublist.cons_cons
            rw [List.singleton_sublist]
            simp
        | succ i =>
          cases j with
          | zero => omega
          | succ j =>
            apply List.Sublist.cons
            have hsub := ih i j (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)
            simpa [Fin.succ] using hsub.map Fin.succ
    have hfin := hpair (Fintype.card V) (π u).val (π v).val hlt (π v).isLt
    simpa [listOfOrder] using hfin.map π.symm

end RankEquiv

/-! ### Geometric Straight-Line Crossing Characterization -/

section Geometry

/-- Two open straight-line edges connecting `(xA a₁, 1)` to `(xB b₁, 0)` and `(xA a₂, 1)` to
`(xB b₂, 0)` in `𝕜 × 𝕜` cross in the open strip `0 < y < 1` (`main.tex:160`, `main.tex:166`). -/
def StraightLineSegmentsCross {𝕜 A B : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    (xA : A → 𝕜) (xB : B → 𝕜) (a₁ a₂ : A) (b₁ b₂ : B) : Prop :=
  ∃ t : 𝕜, 0 < t ∧ t < 1 ∧
    t * xA a₁ + (1 - t) * xB b₁ = t * xA a₂ + (1 - t) * xB b₂

/-- **Straight-Line Crossing Characterization (`main.tex:160, 166, 251-252`)**: for any strictly
monotone placements `xA` of `A` on $y = 1$ and `xB` of `B` on $y = 0$ respecting `<` on `A` and
`π` on `B`, two edges `(a₁, b₁)` and `(a₂, b₂)` with distinct endpoints cross strictly inside the
open strip $0 < y < 1$ if and only if their endpoints appear in opposite relative order. -/
theorem straightLineSegmentsCross_iff {𝕜 A B : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [LinearOrder A] [Fintype B]
    {xA : A → 𝕜} {xB : B → 𝕜} {π : Order B}
    (hxA : StrictMono xA) (hxB : ∀ u v, π u < π v → xB u < xB v)
    {a₁ a₂ : A} {b₁ b₂ : B} (ha : a₁ ≠ a₂) :
    StraightLineSegmentsCross xA xB a₁ a₂ b₁ b₂ ↔
      (a₁ < a₂ ∧ π b₂ < π b₁) ∨ (a₂ < a₁ ∧ π b₁ < π b₂) := by
  have hxB_iff : ∀ u v, xB u < xB v ↔ π u < π v := by
    intro u v
    constructor
    · intro hlt
      rcases lt_trichotomy (π u) (π v) with h | h | h
      · exact h
      · have huv : u = v := π.injective h
        subst huv
        exact absurd hlt (lt_irrefl _)
      · exact absurd (lt_trans hlt (hxB v u h)) (lt_irrefl _)
    · exact hxB u v
  constructor
  · rintro ⟨t, ht0, ht1, heq⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hmul : t * (xA a₁ - xA a₂) = (1 - t) * (xB b₂ - xB b₁) := by linarith
    rcases lt_or_gt_of_ne ha with hltA | hgtA
    · left
      refine ⟨hltA, ?_⟩
      have hneg : t * (xA a₁ - xA a₂) < 0 :=
        mul_neg_of_pos_of_neg ht0 (sub_neg.mpr (hxA hltA))
      rw [hmul] at hneg
      have hb_neg : xB b₂ - xB b₁ < 0 := by
        by_contra hge
        push Not at hge
        linarith [mul_nonneg h1t.le hge]
      exact (hxB_iff b₂ b₁).mp (sub_neg.mp hb_neg)
    · right
      refine ⟨hgtA, ?_⟩
      have hpos : 0 < t * (xA a₁ - xA a₂) :=
        mul_pos ht0 (sub_pos.mpr (hxA hgtA))
      rw [hmul] at hpos
      have hb_pos : 0 < xB b₂ - xB b₁ := by
        by_contra hle
        push Not at hle
        linarith [mul_nonpos_of_nonneg_of_nonpos h1t.le hle]
      exact (hxB_iff b₁ b₂).mp (sub_pos.mp hb_pos)
  · rintro (⟨hltA, hltB⟩ | ⟨hgtA, hgtB⟩)
    · have hdA : 0 < xA a₂ - xA a₁ := sub_pos.mpr (hxA hltA)
      have hdB : 0 < xB b₁ - xB b₂ := sub_pos.mpr (hxB b₂ b₁ hltB)
      have hden : 0 < (xA a₂ - xA a₁) + (xB b₁ - xB b₂) := add_pos hdA hdB
      refine ⟨(xB b₁ - xB b₂) / ((xA a₂ - xA a₁) + (xB b₁ - xB b₂)),
        div_pos hdB hden, (div_lt_one hden).mpr (by linarith), ?_⟩
      have hne : (xA a₂ - xA a₁) + (xB b₁ - xB b₂) ≠ 0 := ne_of_gt hden
      field_simp [hne]
      ring
    · have hdA : 0 < xA a₁ - xA a₂ := sub_pos.mpr (hxA hgtA)
      have hdB : 0 < xB b₂ - xB b₁ := sub_pos.mpr (hxB b₁ b₂ hgtB)
      have hden : 0 < (xA a₁ - xA a₂) + (xB b₂ - xB b₁) := add_pos hdA hdB
      refine ⟨(xB b₂ - xB b₁) / ((xA a₁ - xA a₂) + (xB b₂ - xB b₁)),
        div_pos hdB hden, (div_lt_one hden).mpr (by linarith), ?_⟩
      have hne : (xA a₁ - xA a₂) + (xB b₂ - xB b₁) ≠ 0 := ne_of_gt hden
      field_simp [hne]
      ring

end Geometry

/-! ### Crossing Numbers, Crossing Matrices, Total Crossings, and Trivial Lower Bound -/

namespace OCMInstance

variable {A B : Type*} [Fintype A] [LinearOrder A]

/-- Pairwise crossing number $c_{uv}$: the number of pairs $(u', v') \in A \times A$ with
$u' < v'$, $u' \in N(v)$, and $v' \in N(u)$ (`main.tex:251-252`). -/
def crossingNum (G : OCMInstance A B) [DecidableRel G.adj] (u v : B) : ℕ :=
  (Finset.univ.filter fun p : A × A => p.1 < p.2 ∧ G.adj p.1 v ∧ G.adj p.2 u).card

/-- Characterization of `crossingNum` as a filtered cardinality. -/
theorem crossingNum_eq_card (G : OCMInstance A B) [DecidableRel G.adj] (u v : B) :
    G.crossingNum u v =
      (Finset.univ.filter fun p : A × A => p.1 < p.2 ∧ G.adj p.1 v ∧ G.adj p.2 u).card := by
  rfl

/-- Characterization of `crossingNum` via `freeNeighbors`. -/
theorem crossingNum_eq_card_product (G : OCMInstance A B) [DecidableRel G.adj] (u v : B) :
    G.crossingNum u v =
      ((G.freeNeighbors v ×ˢ G.freeNeighbors u).filter fun p => p.1 < p.2).card := by
  unfold crossingNum
  congr 1
  ext ⟨a₁, a₂⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, mem_freeNeighbors]
  tauto

/-- `crossingNum G u v` written as a sum over `A × A`. -/
theorem crossingNum_eq_sum (G : OCMInstance A B) [DecidableRel G.adj] (u v : B) :
    G.crossingNum u v =
      ∑ a₁ : A, ∑ a₂ : A, if a₁ < a₂ ∧ G.adj a₁ v ∧ G.adj a₂ u then 1 else 0 := by
  rw [crossingNum_eq_card, Finset.card_filter, Fintype.sum_prod_type]

/-- `crossingNum G u v = 0` iff every neighbor of `u` is `≤` every neighbor of `v`. -/
theorem crossingNum_eq_zero_iff (G : OCMInstance A B) [DecidableRel G.adj] (u v : B) :
    G.crossingNum u v = 0 ↔ ∀ a₁ a₂ : A, G.adj a₁ v → G.adj a₂ u → a₂ ≤ a₁ := by
  rw [crossingNum_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h a₁ a₂ h₁ h₂
    by_contra hlt
    push Not at hlt
    exact h (Finset.mem_univ (a₁, a₂)) ⟨hlt, h₁, h₂⟩
  · intro h ⟨a₁, a₂⟩ _ ⟨hlt, h₁, h₂⟩
    exact not_lt_of_ge (h a₁ a₂ h₁ h₂) hlt

/-- `0 < crossingNum G u v` iff there exist `a₁ < a₂` with `a₁ ∈ N(v)` and `a₂ ∈ N(u)`. -/
theorem crossingNum_pos_iff (G : OCMInstance A B) [DecidableRel G.adj] (u v : B) :
    0 < G.crossingNum u v ↔ ∃ a₁ a₂ : A, a₁ < a₂ ∧ G.adj a₁ v ∧ G.adj a₂ u := by
  rw [crossingNum_eq_card, Finset.card_pos]
  constructor
  · rintro ⟨⟨a₁, a₂⟩, h⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact ⟨a₁, a₂, h⟩
  · rintro ⟨a₁, a₂, h⟩
    exact ⟨(a₁, a₂), by simp [h]⟩

/-- An isolated free vertex contributes zero crossings before any vertex (`main.tex:364`). -/
theorem crossingNum_eq_zero_of_isolated_left (G : OCMInstance A B) [DecidableRel G.adj]
    {u : B} (hu : ∀ a : A, ¬ G.adj a u) (v : B) : G.crossingNum u v = 0 :=
  (G.crossingNum_eq_zero_iff u v).mpr fun _ a₂ _ h₂ => absurd h₂ (hu a₂)

/-- An isolated free vertex contributes zero crossings after any vertex (`main.tex:364`). -/
theorem crossingNum_eq_zero_of_isolated_right (G : OCMInstance A B) [DecidableRel G.adj]
    (u : B) {v : B} (hv : ∀ a : A, ¬ G.adj a v) : G.crossingNum u v = 0 :=
  (G.crossingNum_eq_zero_iff u v).mpr fun a₁ _ h₁ _ => absurd h₁ (hv a₁)

/-- Induced subinstances preserve pairwise crossing numbers. -/
theorem crossingNum_induceFree (G : OCMInstance A B) [DecidableRel G.adj] (S : Set B) (u v : S) :
    (G.induceFree S).crossingNum u v = G.crossingNum u.1 v.1 := by
  rfl

/-- Twin free vertices with identical neighborhoods have equal crossing numbers on the left
(`main.tex:466`). -/
theorem crossingNum_eq_of_neighbors_eq_left (G : OCMInstance A B) [DecidableRel G.adj]
    {u₁ u₂ : B} (h : ∀ a : A, G.adj a u₁ ↔ G.adj a u₂) (v : B) :
    G.crossingNum u₁ v = G.crossingNum u₂ v := by
  simp only [crossingNum_eq_card]
  congr 1
  ext ⟨a₁, a₂⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]

/-- Twin free vertices with identical neighborhoods have equal crossing numbers on the right. -/
theorem crossingNum_eq_of_neighbors_eq_right (G : OCMInstance A B) [DecidableRel G.adj]
    (u : B) {v₁ v₂ : B} (h : ∀ a : A, G.adj a v₁ ↔ G.adj a v₂) :
    G.crossingNum u v₁ = G.crossingNum u v₂ := by
  simp only [crossingNum_eq_card]
  congr 1
  ext ⟨a₁, a₂⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]

/-- Twin free vertices have symmetric crossing numbers `c_{ab} = c_{ba}` (`main.tex:466`). -/
theorem crossingNum_comm_of_neighbors_eq (G : OCMInstance A B) [DecidableRel G.adj]
    {u v : B} (h : ∀ a : A, G.adj a u ↔ G.adj a v) :
    G.crossingNum u v = G.crossingNum v u := by
  rw [G.crossingNum_eq_of_neighbors_eq_left h v, G.crossingNum_eq_of_neighbors_eq_right v h]

/-- The crossing matrix $M_{u,v} = c_{uv}$ (`main.tex:250`, `main.tex:597`). -/
def crossingMatrix (G : OCMInstance A B) [DecidableRel G.adj] : Matrix B B ℕ :=
  Matrix.of fun u v => G.crossingNum u v

/-- The skew-symmetric crossing difference matrix $M' = M - M^\top$ over `ℤ`, storing
$M'_{u,v} = c_{uv} - c_{vu}$ (`main.tex:597`). -/
def crossingDiffMatrix (G : OCMInstance A B) [DecidableRel G.adj] : Matrix B B ℤ :=
  Matrix.of fun u v => (G.crossingNum u v : ℤ) - (G.crossingNum v u : ℤ)

theorem crossingDiffMatrix_apply (G : OCMInstance A B) [DecidableRel G.adj] (u v : B) :
    G.crossingDiffMatrix u v = (G.crossingNum u v : ℤ) - (G.crossingNum v u : ℤ) := by
  rfl

theorem crossingDiffMatrix_eq_sub_transpose (G : OCMInstance A B) [DecidableRel G.adj] :
    G.crossingDiffMatrix =
      (G.crossingMatrix.map Nat.cast) - (G.crossingMatrix.map Nat.cast)ᵀ := by
  ext u v
  simp [crossingDiffMatrix, crossingMatrix]

theorem crossingDiffMatrix_skew (G : OCMInstance A B) [DecidableRel G.adj] (u v : B) :
    G.crossingDiffMatrix u v = -G.crossingDiffMatrix v u := by
  simp [crossingDiffMatrix]

section FiniteB

variable [Fintype B]

/-- Total number of edge crossings of a linear ordering `π : Order B`, computed as the sum of
pairwise crossing numbers $c_{uv}$ over all pairs with $\pi(u) < \pi(v)$ (`main.tex:250-252`). -/
def crossingCount (G : OCMInstance A B) [DecidableRel G.adj] (π : Order B) : ℕ :=
  ∑ u : B, ∑ v : B, if π u < π v then G.crossingNum u v else 0

theorem crossingCount_eq_sum (G : OCMInstance A B) [DecidableRel G.adj] (π : Order B) :
    G.crossingCount π = ∑ u : B, ∑ v : B, if π u < π v then G.crossingNum u v else 0 := by
  rfl

/-- Direct count of crossing unordered edge pairs `{(a₁, b₁), (a₂, b₂)}` oriented by `a₁ < a₂`
and `π b₂ < π b₁` (`main.tex:160`, `main.tex:166`). -/
def edgePairCrossings (G : OCMInstance A B) [DecidableRel G.adj] (π : Order B) : ℕ :=
  (Finset.univ.filter fun q : (A × B) × (A × B) =>
    G.adj q.1.1 q.1.2 ∧ G.adj q.2.1 q.2.2 ∧ q.1.1 < q.2.1 ∧ π q.2.2 < π q.1.2).card

theorem edgePairCrossings_eq_card (G : OCMInstance A B) [DecidableRel G.adj] (π : Order B) :
    G.edgePairCrossings π =
      (Finset.univ.filter fun q : (A × B) × (A × B) =>
        G.adj q.1.1 q.1.2 ∧ G.adj q.2.1 q.2.2 ∧ q.1.1 < q.2.1 ∧ π q.2.2 < π q.1.2).card := by
  rfl

/-- **Edge-Pair Crossing Decomposition (`main.tex:251-252`)**: counting unordered pairs of crossing
straight-line edges equals the pairwise crossing sum $\sum_{\pi(u) < \pi(v)} c_{uv}$. -/
theorem edgePairCrossings_eq_crossingCount (G : OCMInstance A B) [DecidableRel G.adj]
    (π : Order B) : G.edgePairCrossings π = G.crossingCount π := by
  rw [edgePairCrossings, crossingCount, Finset.card_filter]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 :
      (∑ a₁ : A, ∑ b₁ : B, ∑ q₂ : A × B,
          if G.adj a₁ b₁ ∧ G.adj q₂.1 q₂.2 ∧ a₁ < q₂.1 ∧ π q₂.2 < π b₁ then 1 else 0) =
        ∑ a₁ : A, ∑ b₁ : B, ∑ a₂ : A, ∑ b₂ : B,
          if G.adj a₁ b₁ ∧ G.adj a₂ b₂ ∧ a₁ < a₂ ∧ π b₂ < π b₁ then 1 else 0 := by
    simp_rw [Fintype.sum_prod_type]
  rw [h1]
  have h2 :
      (∑ a₁ : A, ∑ b₁ : B, ∑ a₂ : A, ∑ b₂ : B,
          if G.adj a₁ b₁ ∧ G.adj a₂ b₂ ∧ a₁ < a₂ ∧ π b₂ < π b₁ then 1 else 0) =
        ∑ b₂ : B, ∑ b₁ : B, ∑ a₁ : A, ∑ a₂ : A,
          if G.adj a₁ b₁ ∧ G.adj a₂ b₂ ∧ a₁ < a₂ ∧ π b₂ < π b₁ then 1 else 0 := by
    conv_lhs =>
      arg 2; ext a₁
      arg 2; ext b₁
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    congr 1; ext b₂
    rw [Finset.sum_comm]
  rw [h2]
  congr 1; ext u; congr 1; ext v
  by_cases huv : π u < π v
  · simp only [huv, ↓reduceIte, crossingNum_eq_sum]
    congr 1; ext a₁; congr 1; ext a₂
    have heq : (G.adj a₁ v ∧ G.adj a₂ u ∧ a₁ < a₂ ∧ True) ↔
        (a₁ < a₂ ∧ G.adj a₁ v ∧ G.adj a₂ u) := by
      simp [and_left_comm, and_comm]
    exact if_congr heq rfl rfl
  · simp [huv]

/-- An ordering `π : Order B` is optimal for OCM if no linear ordering achieves strictly fewer
crossings (`main.tex:166`). -/
def IsOptimalOrder (G : OCMInstance A B) [DecidableRel G.adj] (π : Order B) : Prop :=
  ∀ σ : Order B, G.crossingCount π ≤ G.crossingCount σ

/-- Semantic characterization of `IsOptimalOrder`. -/
theorem isOptimalOrder_iff (G : OCMInstance A B) [DecidableRel G.adj] (π : Order B) :
    G.IsOptimalOrder π ↔ ∀ σ : Order B, G.crossingCount π ≤ G.crossingCount σ := by
  rfl

/-- Every finite OCM instance admits an optimal linear ordering. -/
theorem exists_isOptimalOrder (G : OCMInstance A B) [DecidableRel G.adj] :
    ∃ π : Order B, G.IsOptimalOrder π := by
  let S : Set ℕ := Set.range (G.crossingCount : Order B → ℕ)
  have hne : S.Nonempty :=
    let ⟨π₀⟩ := nonempty_order B
    ⟨G.crossingCount π₀, π₀, rfl⟩
  have hm_mem : WellFounded.min Nat.lt_wfRel.wf S hne ∈ S :=
    WellFounded.min_mem Nat.lt_wfRel.wf S hne
  rcases hm_mem with ⟨π, hπ⟩
  refine ⟨π, fun σ => ?_⟩
  rw [hπ]
  exact Nat.le_of_not_lt (WellFounded.not_lt_min Nat.lt_wfRel.wf S ⟨σ, rfl⟩)

/-- The optimal (minimum) number of crossings of an OCM instance. -/
noncomputable def optCrossings (G : OCMInstance A B) [DecidableRel G.adj] : ℕ :=
  G.crossingCount (G.exists_isOptimalOrder.choose)

theorem optCrossings_le (G : OCMInstance A B) [DecidableRel G.adj] (π : Order B) :
    G.optCrossings ≤ G.crossingCount π :=
  G.exists_isOptimalOrder.choose_spec π

theorem exists_crossingCount_eq_optCrossings (G : OCMInstance A B) [DecidableRel G.adj] :
    ∃ π : Order B, G.crossingCount π = G.optCrossings :=
  ⟨G.exists_isOptimalOrder.choose, rfl⟩

theorem isOptimalOrder_iff_eq_optCrossings (G : OCMInstance A B) [DecidableRel G.adj]
    (π : Order B) : G.IsOptimalOrder π ↔ G.crossingCount π = G.optCrossings := by
  constructor
  · intro hopt
    exact le_antisymm (hopt _) (G.optCrossings_le π)
  · intro heq σ
    rw [heq]
    exact G.optCrossings_le σ

/-- The trivial lower bound $L = \sum_{\{u, v\} \subseteq B,\, u \neq v} \min(c_{uv}, c_{vu})$
on the crossing number of an OCM instance (`main.tex:470`). -/
def trivialLowerBound [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj] : ℕ :=
  (∑ u : B, ∑ v : B,
    if u = v then 0 else min (G.crossingNum u v) (G.crossingNum v u)) / 2

/-- For any symmetric function `f : B → B → ℕ` and any linear ordering `π : Order B`, the
off-diagonal sum equals twice the upper-triangular sum over `π u < π v`. -/
theorem sum_offDiag_eq_two_mul_sum_lt [DecidableEq B] {f : B → B → ℕ}
    (hsym : ∀ u v, f u v = f v u) (π : Order B) :
    (∑ u : B, ∑ v : B, if u = v then 0 else f u v) =
      2 * ∑ u : B, ∑ v : B, if π u < π v then f u v else 0 := by
  have hsplit : ∀ u v : B,
      (if u = v then 0 else f u v) =
        (if π u < π v then f u v else 0) + (if π v < π u then f u v else 0) := by
    intro u v
    rcases lt_trichotomy (π u) (π v) with hlt | heq | hgt
    · have hne : u ≠ v := fun h => by subst h; exact lt_irrefl _ hlt
      simp [hne, hlt, not_lt_of_gt hlt]
    · have huv : u = v := π.injective heq
      subst huv
      simp
    · have hne : u ≠ v := fun h => by subst h; exact lt_irrefl _ hgt
      simp [hne, hgt, not_lt_of_gt hgt]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ u : B, ∑ v : B, if π v < π u then f u v else 0) =
        ∑ u : B, ∑ v : B, if π u < π v then f u v else 0 := by
    rw [Finset.sum_comm]
    congr 1; ext u; congr 1; ext v
    rw [hsym v u]
  rw [hswap, two_mul]

/-- Exact rewriting of `trivialLowerBound G` over pairs ordered by any linear ordering `π`. -/
theorem trivialLowerBound_eq_sum_lt [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj]
    (π : Order B) :
    G.trivialLowerBound =
      ∑ u : B, ∑ v : B,
        if π u < π v then min (G.crossingNum u v) (G.crossingNum v u) else 0 := by
  unfold trivialLowerBound
  rw [sum_offDiag_eq_two_mul_sum_lt (fun u v => min_comm _ _) π]
  exact Nat.mul_div_cancel_left _ (by decide)

end FiniteB

end OCMInstance

/-! ### Weighted Digraphs, Penalty Graph, Feedback Arc Sets, and Simple Cycles -/

/-- A directed graph on vertex type `V` equipped with nonnegative integer arc weights
(`main.tex:335-339`). -/
@[ext]
structure WeightedDigraph (V : Type*) where
  /-- Underlying directed graph. -/
  graph : Digraph V
  /-- Weight $w(u, v) \in \mathbb{N}$ of an arc $(u, v)$. -/
  weight : V → V → ℕ

/-- The directed graph obtained by deleting a finite set of arcs `X` from `G` (`main.tex:339`). -/
def deleteArcs {V : Type*} (G : Digraph V) (X : Finset (V × V)) : Digraph V where
  Adj u v := G.Adj u v ∧ (u, v) ∉ X

@[simp]
theorem deleteArcs_adj {V : Type*} (G : Digraph V) (X : Finset (V × V)) (u v : V) :
    (deleteArcs G X).Adj u v ↔ G.Adj u v ∧ (u, v) ∉ X := by
  rfl

instance instDecidableRelDeleteArcs {V : Type*} [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (X : Finset (V × V)) :
    DecidableRel (deleteArcs G X).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ (u, v) ∉ X))

/-- Finite set of arcs of a `Digraph` on a finite vertex type. -/
def arcFinset {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter fun e => G.Adj e.1 e.2

@[simp]
theorem mem_arcFinset {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {e : V × V} : e ∈ arcFinset G ↔ G.Adj e.1 e.2 := by
  simp [arcFinset]

/-- A Feedback Arc Set (FAS) of a directed graph `G` is a finite subset `X` of arcs of `G` whose
removal renders `G` acyclic (`main.tex:337-339`). -/
def IsFeedbackArcSet {V : Type*} (G : Digraph V) (X : Finset (V × V)) : Prop :=
  (∀ e ∈ X, G.Adj e.1 e.2) ∧ Relation.Acyclic (deleteArcs G X).Adj

/-- Semantic characterization of `IsFeedbackArcSet`. -/
theorem isFeedbackArcSet_iff {V : Type*} (G : Digraph V) (X : Finset (V × V)) :
    IsFeedbackArcSet G X ↔ (∀ e ∈ X, G.Adj e.1 e.2) ∧ Relation.Acyclic (deleteArcs G X).Adj := by
  rfl

/-- Total weight $\sum_{e \in X} w(e)$ of an arc set `X` in a weighted digraph (`main.tex:339`). -/
def fasWeight {V : Type*} (D : WeightedDigraph V) (X : Finset (V × V)) : ℕ :=
  ∑ e ∈ X, D.weight e.1 e.2

theorem fasWeight_eq_sum {V : Type*} (D : WeightedDigraph V) (X : Finset (V × V)) :
    fasWeight D X = ∑ e ∈ X, D.weight e.1 e.2 := by
  rfl

theorem fasWeight_mono {V : Type*} (D : WeightedDigraph V) {X Y : Finset (V × V)} (h : X ⊆ Y) :
    fasWeight D X ≤ fasWeight D Y :=
  Finset.sum_le_sum_of_subset h

/-- `X` is an optimal (minimum-weight) Feedback Arc Set of a weighted digraph `D`
(`main.tex:337-339`). -/
def IsOptimalFAS {V : Type*} (D : WeightedDigraph V) (X : Finset (V × V)) : Prop :=
  IsFeedbackArcSet D.graph X ∧ ∀ Y, IsFeedbackArcSet D.graph Y → fasWeight D X ≤ fasWeight D Y

/-- Semantic characterization of `IsOptimalFAS`. -/
theorem isOptimalFAS_iff {V : Type*} (D : WeightedDigraph V) (X : Finset (V × V)) :
    IsOptimalFAS D X ↔
      IsFeedbackArcSet D.graph X ∧
        ∀ Y, IsFeedbackArcSet D.graph Y → fasWeight D X ≤ fasWeight D Y := by
  rfl

/-- Every finite weighted digraph admits an optimal Feedback Arc Set (since deleting all arcs
yields an acyclic digraph). -/
theorem exists_isOptimalFAS {V : Type*} [Finite V] (D : WeightedDigraph V) :
    ∃ X : Finset (V × V), IsOptimalFAS D X := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hall : IsFeedbackArcSet D.graph (arcFinset D.graph) := by
    refine ⟨fun e he => (mem_arcFinset D.graph).mp he, ⟨fun v hv => ?_⟩⟩
    cases hv with
    | single h =>
      exact h.2 ((mem_arcFinset D.graph).mpr h.1)
    | tail _ h =>
      exact h.2 ((mem_arcFinset D.graph).mpr h.1)
  let S : Set ℕ := {k | ∃ X : Finset (V × V), IsFeedbackArcSet D.graph X ∧ fasWeight D X = k}
  have hne : S.Nonempty := ⟨fasWeight D (arcFinset D.graph), arcFinset D.graph, hall, rfl⟩
  rcases WellFounded.min_mem Nat.lt_wfRel.wf S hne with ⟨X, hX, hXm⟩
  refine ⟨X, hX, fun Y hY => ?_⟩
  rw [hXm]
  exact Nat.le_of_not_lt (WellFounded.not_lt_min Nat.lt_wfRel.wf S ⟨Y, hY, rfl⟩)

/-- Optimal (minimum) weight of a Feedback Arc Set of a finite weighted digraph `D`. -/
noncomputable def optFASWeight {V : Type*} [Finite V] (D : WeightedDigraph V) : ℕ :=
  fasWeight D (exists_isOptimalFAS D).choose

theorem optFASWeight_le {V : Type*} [Finite V] (D : WeightedDigraph V) {X : Finset (V × V)}
    (hX : IsFeedbackArcSet D.graph X) : optFASWeight D ≤ fasWeight D X :=
  (exists_isOptimalFAS D).choose_spec.2 X hX

theorem isOptimalFAS_iff_eq_optFASWeight {V : Type*} [Finite V] (D : WeightedDigraph V)
    (X : Finset (V × V)) :
    IsOptimalFAS D X ↔ IsFeedbackArcSet D.graph X ∧ fasWeight D X = optFASWeight D := by
  constructor
  · intro ⟨hX, hmin⟩
    exact ⟨hX, le_antisymm (hmin _ (exists_isOptimalFAS D).choose_spec.1) (optFASWeight_le D hX)⟩
  · intro ⟨hX, heq⟩
    refine ⟨hX, fun Y hY => ?_⟩
    rw [heq]
    exact optFASWeight_le D hY

/-- A linear ordering `π : Order V` is a topological ordering of `G : Digraph V` when every
directed arc `(u, v)` satisfies `π u < π v` (`main.tex:335`, `main.tex:552`). -/
def IsTopologicalOrdering {V : Type*} [Fintype V] (G : Digraph V) (π : Order V) : Prop :=
  ∀ u v : V, G.Adj u v → π u < π v

/-- Semantic characterization of `IsTopologicalOrdering`. -/
theorem isTopologicalOrdering_iff {V : Type*} [Fintype V] (G : Digraph V) (π : Order V) :
    IsTopologicalOrdering G π ↔ ∀ u v : V, G.Adj u v → π u < π v := by
  rfl

/-- The set of arcs of `G` reversed (contradicted) by a linear ordering `π : Order V`
(`main.tex:335`, `main.tex:544`). -/
def reversedArcs {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (π : Order V) :
    Finset (V × V) :=
  Finset.univ.filter fun e => G.Adj e.1 e.2 ∧ π e.2 < π e.1

@[simp]
theorem mem_reversedArcs {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (π : Order V) {e : V × V} :
    e ∈ reversedArcs G π ↔ G.Adj e.1 e.2 ∧ π e.2 < π e.1 := by
  simp [reversedArcs]

/-- Summation over `reversedArcs G π` expanded as a double sum over `V`. -/
theorem sum_reversedArcs {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (π : Order V) (f : V × V → ℕ) :
    ∑ e ∈ reversedArcs G π, f e =
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ π v < π u then f (u, v) else 0 := by
  unfold reversedArcs
  rw [Finset.sum_filter, Fintype.sum_prod_type]

/-- Removing the arcs reversed by `π` from an irreflexive digraph makes `π` a topological ordering
(and hence makes `reversedArcs G π` a Feedback Arc Set). -/
theorem isTopologicalOrdering_deleteArcs_reversedArcs {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (hirr : ∀ v : V, ¬ G.Adj v v) (π : Order V) :
    IsTopologicalOrdering (deleteArcs G (reversedArcs G π)) π := by
  intro u v ⟨huv, hnot⟩
  rw [mem_reversedArcs] at hnot
  rcases lt_trichotomy (π u) (π v) with hlt | heq | hgt
  · exact hlt
  · have hEq : u = v := π.injective heq
    subst hEq
    exact absurd huv (hirr u)
  · exact absurd ⟨huv, hgt⟩ hnot

/-- Any `Digraph` admitting a topological ordering is acyclic. -/
theorem IsTopologicalOrdering.acyclic {V : Type*} [Fintype V] {G : Digraph V} {π : Order V}
    (hπ : IsTopologicalOrdering G π) : Relation.Acyclic G.Adj := by
  have hlt : ∀ u v : V, Relation.TransGen G.Adj u v → π u < π v := by
    intro u v h
    induction h with
    | single huv => exact hπ _ _ huv
    | tail _ hbc ih => exact lt_trans ih (hπ _ _ hbc)
  exact ⟨fun v hv => lt_irrefl _ (hlt v v hv)⟩

/-- For an irreflexive digraph `G`, `reversedArcs G π` is always a Feedback Arc Set of `G`. -/
theorem isFeedbackArcSet_reversedArcs {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (hirr : ∀ v : V, ¬ G.Adj v v) (π : Order V) :
    IsFeedbackArcSet G (reversedArcs G π) :=
  ⟨fun _ he => ((mem_reversedArcs G π).mp he).1,
    (isTopologicalOrdering_deleteArcs_reversedArcs G hirr π).acyclic⟩

/-- Adjacency-list representation of a finite `Digraph V`, bridging directly to
`Cslib.Algorithms.Lean.DFS`. -/
noncomputable def digraphAdjList {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (u : V) : List V :=
  (Finset.univ.filter fun v => G.Adj u v).toList

/-- The DFS edge relation on `digraphAdjList G` coincides with `G.Adj`. -/
theorem dfsEdge_digraphAdjList_iff {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (u v : V) :
    Cslib.Algorithms.Lean.DFS.Edge (digraphAdjList G) u v ↔ G.Adj u v := by
  simp [Cslib.Algorithms.Lean.DFS.Edge, digraphAdjList]

/-- A finite `Digraph` is acyclic if and only if it admits a topological ordering `π : Order V`,
proved via `Cslib.Algorithms.Lean.DFS.acyclic_iff_exists_isTopologicalOrder`. -/
theorem acyclic_iff_exists_isTopologicalOrdering {V : Type*} [Fintype V] (G : Digraph V) :
    Relation.Acyclic G.Adj ↔ ∃ π : Order V, IsTopologicalOrdering G π := by
  classical
  have hrel : Cslib.Algorithms.Lean.DFS.Edge (digraphAdjList G) = G.Adj := by
    funext u v
    exact propext (dfsEdge_digraphAdjList_iff G u v)
  constructor
  · intro hacyc
    have hacyc' : Relation.Acyclic (Cslib.Algorithms.Lean.DFS.Edge (digraphAdjList G)) := by
      rwa [hrel]
    rcases (Cslib.Algorithms.Lean.DFS.acyclic_iff_exists_isTopologicalOrder
      (adj := digraphAdjList G)).mp hacyc' with ⟨l, hl⟩
    refine ⟨orderOfList l hl.mem, fun u v huv => ?_⟩
    rw [orderOfList_lt_iff]
    exact idxOf_lt_of_pair_sublist hl.nodup (hl.sublist u v (by rwa [hrel]))
  · rintro ⟨π, hπ⟩
    exact hπ.acyclic

/-! ### Penalty Graph of an OCM Instance -/

namespace OCMInstance

variable {A B : Type*} [Fintype A] [LinearOrder A]

/-- The penalty graph $G_p = (B, E_p)$ of an OCM instance, with directed arc $(u, v) \in E_p$ iff
$c_{uv} < c_{vu}$ (`main.tex:335`). -/
def penaltyGraph (G : OCMInstance A B) [DecidableRel G.adj] : Digraph B where
  Adj u v := G.crossingNum u v < G.crossingNum v u

@[simp]
theorem penaltyGraph_adj (G : OCMInstance A B) [DecidableRel G.adj] (u v : B) :
    G.penaltyGraph.Adj u v ↔ G.crossingNum u v < G.crossingNum v u := by
  rfl

instance instDecidableRelPenaltyGraph (G : OCMInstance A B) [DecidableRel G.adj] :
    DecidableRel G.penaltyGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (G.crossingNum u v < G.crossingNum v u))

theorem penaltyGraph_irrefl (G : OCMInstance A B) [DecidableRel G.adj] (v : B) :
    ¬ G.penaltyGraph.Adj v v :=
  lt_irrefl _

theorem penaltyGraph_asymm (G : OCMInstance A B) [DecidableRel G.adj] {u v : B}
    (h : G.penaltyGraph.Adj u v) : ¬ G.penaltyGraph.Adj v u :=
  lt_asymm h

/-- The weighted penalty graph $(B, E_p, w)$ with arc weight $w(u, v) = c_{vu} - c_{uv}$
(`main.tex:335`). -/
def penaltyWeightedDigraph (G : OCMInstance A B) [DecidableRel G.adj] : WeightedDigraph B where
  graph := G.penaltyGraph
  weight u v := G.crossingNum v u - G.crossingNum u v

@[simp]
theorem penaltyWeightedDigraph_graph (G : OCMInstance A B) [DecidableRel G.adj] :
    G.penaltyWeightedDigraph.graph = G.penaltyGraph := by
  rfl

instance instDecidableRelPenaltyWeightedDigraph (G : OCMInstance A B) [DecidableRel G.adj] :
    DecidableRel G.penaltyWeightedDigraph.graph.Adj :=
  fun u v => inferInstanceAs (Decidable (G.crossingNum u v < G.crossingNum v u))

@[simp]
theorem penaltyWeightedDigraph_weight (G : OCMInstance A B) [DecidableRel G.adj] (u v : B) :
    G.penaltyWeightedDigraph.weight u v = G.crossingNum v u - G.crossingNum u v := by
  rfl

theorem penaltyWeightedDigraph_weight_pos (G : OCMInstance A B) [DecidableRel G.adj] {u v : B}
    (h : G.penaltyGraph.Adj u v) : 0 < G.penaltyWeightedDigraph.weight u v :=
  Nat.sub_pos_of_lt h

end OCMInstance

/-! ### Simple Directed Cycles -/

/-- A simple directed cycle in a `Digraph V`: a nonempty duplicate-free vertex sequence
`vs = [v₀, …, v_{k-1}]` with directed arcs `v_i → v_{(i+1) mod k}` (`main.tex:521-527`). -/
structure IsSimpleCycle {V : Type*} (G : Digraph V) (vs : List V) : Prop where
  /-- A cycle contains at least one vertex. -/
  ne_nil : vs ≠ []
  /-- No vertex is repeated on a simple cycle. -/
  nodup : vs.Nodup
  /-- Consecutive cyclic vertices are linked by directed arcs of `G`. -/
  adj_cyclic : ∀ i : Fin vs.length,
    G.Adj vs[i.val]
      (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr ne_nil)))

/-- Edge set of a nonempty vertex cycle list `vs`. -/
def cycleEdges {V : Type*} [DecidableEq V] (vs : List V) (hne : vs ≠ []) : Finset (V × V) :=
  let hpos : 0 < vs.length := List.length_pos_iff.mpr hne
  Finset.univ.image fun i : Fin vs.length =>
    (vs[i.val], vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ hpos))

theorem cycleEdges_nonempty {V : Type*} [DecidableEq V] {vs : List V} (hne : vs ≠ []) :
    (cycleEdges vs hne).Nonempty := by
  have hpos : 0 < vs.length := List.length_pos_iff.mpr hne
  exact ⟨(vs[0], vs[1 % vs.length]'(Nat.mod_lt _ hpos)),
    Finset.mem_image.mpr ⟨⟨0, hpos⟩, Finset.mem_univ _, rfl⟩⟩

theorem mem_cycleEdges_iff {V : Type*} [DecidableEq V] {vs : List V} (hne : vs ≠ [])
    {e : V × V} :
    e ∈ cycleEdges vs hne ↔
      ∃ i : Fin vs.length,
        e = (vs[i.val],
          vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))) := by
  simp [cycleEdges, eq_comm]

theorem IsSimpleCycle.edge_adj {V : Type*} [DecidableEq V] {G : Digraph V} {vs : List V}
    (hc : IsSimpleCycle G vs) {e : V × V} (he : e ∈ cycleEdges vs hc.ne_nil) :
    G.Adj e.1 e.2 := by
  rcases (mem_cycleEdges_iff hc.ne_nil).mp he with ⟨i, rfl⟩
  exact hc.adj_cyclic i

/-- Predicate characterizing finite arc sets that arise as the edge set of a simple directed cycle
of `G`. -/
def IsSimpleCycleEdgeSet {V : Type*} [DecidableEq V] (G : Digraph V) (C : Finset (V × V)) : Prop :=
  ∃ (vs : List V) (hc : IsSimpleCycle G vs), C = cycleEdges vs hc.ne_nil

/-- Semantic characterization of `IsSimpleCycleEdgeSet`. -/
theorem isSimpleCycleEdgeSet_iff {V : Type*} [DecidableEq V] (G : Digraph V)
    (C : Finset (V × V)) :
    IsSimpleCycleEdgeSet G C ↔
      ∃ (vs : List V) (hc : IsSimpleCycle G vs), C = cycleEdges vs hc.ne_nil := by
  rfl

theorem IsSimpleCycleEdgeSet.nonempty {V : Type*} [DecidableEq V] {G : Digraph V}
    {C : Finset (V × V)} (hC : IsSimpleCycleEdgeSet G C) : C.Nonempty := by
  rcases hC with ⟨vs, hc, rfl⟩
  exact cycleEdges_nonempty hc.ne_nil

theorem IsSimpleCycleEdgeSet.subset_arcs {V : Type*} [DecidableEq V] {G : Digraph V}
    {C : Finset (V × V)} (hC : IsSimpleCycleEdgeSet G C) {e : V × V} (he : e ∈ C) :
    G.Adj e.1 e.2 := by
  rcases hC with ⟨vs, hc, rfl⟩
  exact hc.edge_adj he

end Papers.arxiv_2411_17596

end
