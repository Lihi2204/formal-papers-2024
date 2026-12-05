module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, Reham Mansour, "The problem of
   computing a $2$-T-connected spanning subgraph with minimum number of edges in directed
   graphs", arXiv:2409.19773, https://arxiv.org/abs/2409.19773. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Digraph.Connectivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Core definitions for $2$-$T$-connectivity and M2TC

This module defines the directed-graph connectivity notions from Section 1 of Raed Jaberi and
Reham Mansour, *The problem of computing a $2$-T-connected spanning subgraph with minimum number
of edges in directed graphs* (`arXiv:2409.19773`), built directly on Mathlib's `Digraph`,
TauCeti's directed connectivity (`TauCeti.IsArcStrong`, `TauCeti.IsVertexStrong`, `Digraph.induce`,
`TauCeti.ArrowWalk`), and CslibFrontier's `Digraph.reverse` and `Digraph.IsOutArborescence`.

## Main definitions

* `Papers.arxiv_2409_19773.edgeDigraph`: the single-arc digraph on a vertex pair.
* `Papers.arxiv_2409_19773.arcCount`: number of directed edges in a digraph.
* `Papers.arxiv_2409_19773.IsStronglyConnected`: mutual directed reachability of all vertex pairs.
* `Papers.arxiv_2409_19773.IsStrongArticulationPoint`: vertex whose deletion breaks strong
  connectivity.
* `Papers.arxiv_2409_19773.IsStrongBridge`: directed edge whose deletion breaks strong
  connectivity.
* `Papers.arxiv_2409_19773.IsTwoEdgeConnected`, `IsTwoVertexConnected`, `IsTwoTConnected`:
  $2$-edge-, $2$-vertex-, and $2$-$T$-connectivity (Section 1).
* `Papers.arxiv_2409_19773.IsMinimalTwoEdgeConnected`, `IsMinimalTwoVertexConnected`,
  `IsMinimalTwoTConnected`: edge-minimal spanning-connectivity predicates.
* `Papers.arxiv_2409_19773.IsOptimalM2TC`: optimal minimum-edge $2$-$T$-connected spanning
  subgraph for M2TC.
* `Papers.arxiv_2409_19773.Dominates`, `IsNontrivialDominator`, `AreIndependentSpanningTrees`:
  flowgraph dominators and independent spanning trees rooted at a start vertex.

## Main results

* `isTwoEdgeConnected_iff_isArcStrong_two`: equivalence with `TauCeti.IsArcStrong G.AdjHom 2`.
* `isTwoVertexConnected_iff_isVertexStrong_two`: equivalence with
  `TauCeti.IsVertexStrong G.AdjHom 2`.
* `isTwoTConnected_empty_iff`, `isTwoTConnected_univ_iff`: $2$-$T$-connectivity generalizes both
  $2$-edge-connectivity ($T = \emptyset$) and $2$-vertex-connectivity ($T = V$, $|V| \ge 3$).
* `two_mul_card_le_arcCount_of_isTwoEdgeConnected`: every $2$-edge-connected (hence every
  $2$-$T$-connected) digraph on $n \ge 2$ vertices has at least $2n$ directed edges.
-/

public section

namespace Papers.arxiv_2409_19773

open Finset Relation Set TauCeti

variable {V : Type*}

/-! ### Single-arc digraphs and arc counts -/

/-- The digraph with a single directed edge from `u` to `v`. -/
@[expose] def edgeDigraph (u v : V) : Digraph V where
  Adj a b := a = u ∧ b = v

@[simp]
theorem edgeDigraph_adj {u v a b : V} : (edgeDigraph u v).Adj a b ↔ a = u ∧ b = v :=
  Iff.rfl

instance instDecidableRelEdgeDigraph [DecidableEq V] (u v : V) :
    DecidableRel (edgeDigraph u v).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

theorem edgeDigraph_le_iff {G : Digraph V} {u v : V} : edgeDigraph u v ≤ G ↔ G.Adj u v := by
  constructor
  · intro h
    exact h ⟨rfl, rfl⟩
  · rintro h a b ⟨rfl, rfl⟩
    exact h

@[simp]
theorem reverse_edgeDigraph (u v : V) : (edgeDigraph u v).reverse = edgeDigraph v u := by
  ext a b
  exact and_comm

theorem sdiff_edgeDigraph_le (G : Digraph V) (u v : V) : G \ edgeDigraph u v ≤ G :=
  sdiff_le

theorem sdiff_edgeDigraph_adj {G : Digraph V} {u v a b : V} :
    (G \ edgeDigraph u v).Adj a b ↔ G.Adj a b ∧ ¬(a = u ∧ b = v) :=
  Iff.rfl

theorem sdiff_edgeDigraph_lt {G : Digraph V} {u v : V} (huv : G.Adj u v) :
    G \ edgeDigraph u v < G := by
  refine lt_of_le_of_ne sdiff_le fun h ↦ ?_
  have h1 : (G \ edgeDigraph u v).Adj u v := by
    rw [h]
    exact huv
  exact h1.2 ⟨rfl, rfl⟩

/-- The number of directed edges in a digraph `G`. -/
noncomputable def arcCount (G : Digraph V) : ℕ :=
  Nat.card {p : V × V // G.Adj p.1 p.2}

/-- Characterization of `arcCount` as the `Nat.card` of the subtype of arcs. -/
theorem arcCount_eq_natCard (G : Digraph V) :
    arcCount G = Nat.card {p : V × V // G.Adj p.1 p.2} := by
  rfl

/-- In a finite digraph, `arcCount G` equals the cardinality of the filtered `Finset` of arcs. -/
theorem arcCount_eq_card_filter [Fintype V] (G : Digraph V) [DecidableRel G.Adj] :
    arcCount G = #{p : V × V | G.Adj p.1 p.2} := by
  unfold arcCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `arcCount G` equals the sum of in-degrees over all vertices. -/
theorem arcCount_eq_sum_inDegree [Fintype V] (G : Digraph V) [DecidableRel G.Adj] :
    arcCount G = ∑ v : V, #{u : V | G.Adj u v} := by
  rw [arcCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.card_filter]

/-- `arcCount G` equals the sum of out-degrees over all vertices. -/
theorem arcCount_eq_sum_outDegree [Fintype V] (G : Digraph V) [DecidableRel G.Adj] :
    arcCount G = ∑ u : V, #{v : V | G.Adj u v} := by
  rw [arcCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.card_filter]

/-- `arcCount` is monotone with respect to the subgraph order. -/
@[gcongr]
theorem arcCount_mono [Finite V] {G H : Digraph V} (h : G ≤ H) :
    arcCount G ≤ arcCount H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [arcCount_eq_card_filter, arcCount_eq_card_filter]
  exact Finset.card_le_card fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact h hp

/-- Strictly smaller subgraphs have strictly fewer arcs. -/
theorem arcCount_lt_of_lt [Finite V] {G H : Digraph V} (h : G < H) :
    arcCount G < arcCount H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [arcCount_eq_card_filter, arcCount_eq_card_filter]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact h.le hp
  · apply h.ne
    ext u v
    have hm := congrArg (fun s ↦ (u, v) ∈ s) heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact iff_of_eq hm

/-- Subadditivity of `arcCount` under digraph union. -/
theorem arcCount_sup_le [Finite V] (G H : Digraph V) :
    arcCount (G ⊔ H) ≤ arcCount G + arcCount H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [arcCount_eq_card_filter, arcCount_eq_card_filter, arcCount_eq_card_filter]
  have hsub : (Finset.univ.filter fun p : V × V ↦ (G ⊔ H).Adj p.1 p.2) ⊆
      (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2) ∪
      (Finset.univ.filter fun p : V × V ↦ H.Adj p.1 p.2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.sup_adj,
      Finset.mem_union] at hp ⊢
    exact hp
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Reversing all arcs preserves `arcCount`. -/
@[simp]
theorem arcCount_reverse (G : Digraph V) : arcCount G.reverse = arcCount G := by
  unfold arcCount
  refine Nat.card_congr
    { toFun := fun ⟨⟨u, v⟩, h⟩ ↦ ⟨(v, u), h⟩
      invFun := fun ⟨⟨u, v⟩, h⟩ ↦ ⟨(v, u), h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

/-- The empty digraph has zero arcs. -/
@[simp]
theorem arcCount_bot : arcCount (⊥ : Digraph V) = 0 := by
  unfold arcCount
  have : IsEmpty {p : V × V // (⊥ : Digraph V).Adj p.1 p.2} := ⟨fun ⟨_, h⟩ ↦ h⟩
  simp

/-- Deleting a present arc decreases `arcCount` by `1`. -/
theorem arcCount_sdiff_edgeDigraph [Finite V] {G : Digraph V} {u v : V} (huv : G.Adj u v) :
    arcCount (G \ edgeDigraph u v) + 1 = arcCount G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [arcCount_eq_card_filter, arcCount_eq_card_filter]
  have h : (Finset.univ.filter fun p : V × V ↦ (G \ edgeDigraph u v).Adj p.1 p.2) =
      (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).erase (u, v) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sdiff_edgeDigraph_adj,
      Finset.mem_erase, ne_eq, Prod.mk.injEq, and_comm]
  rw [h]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)

/-- Every spanning out-arborescence on a finite type has exactly `Fintype.card V - 1` arcs. -/
theorem arcCount_of_isOutArborescence [Fintype V] {T : Digraph V} {r : V}
    (hT : T.IsOutArborescence r) :
    arcCount T = Fintype.card V - 1 := by
  classical
  obtain ⟨hnotroot, huniq, _⟩ := Digraph.isOutArborescence_iff.mp hT
  rw [arcCount_eq_sum_inDegree]
  have hsum : ∑ v : V, #{u : V | T.Adj u v} = ∑ v : V, if v = r then 0 else 1 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · subst hv
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun u _ ↦ hnotroot u
    · obtain ⟨u₀, hu₀, huniq'⟩ := huniq v hv
      have hfilt : (Finset.univ.filter fun u : V ↦ T.Adj u v) = {u₀} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨huniq' u, fun h ↦ h ▸ hu₀⟩
      rw [hfilt, Finset.card_singleton]
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
  have hne : (Finset.univ.filter fun v : V ↦ v ≠ r) = Finset.univ.erase r := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
  rw [hne, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

/-! ### Strong connectivity, strong articulation points, and strong bridges -/

/-- A directed graph `G` is strongly connected if every vertex can reach every other vertex
by a directed walk. -/
def IsStronglyConnected (G : Digraph V) : Prop :=
  ∀ u v : V, ReflTransGen G.Adj u v

theorem isStronglyConnected_iff {G : Digraph V} :
    IsStronglyConnected G ↔ ∀ u v : V, ReflTransGen G.Adj u v :=
  Iff.rfl

theorem isStronglyConnected_iff_isArcStrong_one {G : Digraph V} :
    IsStronglyConnected G ↔ IsArcStrong G.AdjHom 1 :=
  Digraph.isArcStrong_one_iff.symm

theorem IsStronglyConnected.mono {G H : Digraph V} (hGH : G ≤ H) (hG : IsStronglyConnected G) :
    IsStronglyConnected H :=
  fun u v ↦ ReflTransGen.mono (fun _ _ h ↦ hGH h) u v (hG u v)

theorem IsStronglyConnected.reverse {G : Digraph V} (hG : IsStronglyConnected G) :
    IsStronglyConnected G.reverse :=
  fun u v ↦ Relation.reflTransGen_swap.mpr (hG v u)

theorem isStronglyConnected_reverse_iff {G : Digraph V} :
    IsStronglyConnected G.reverse ↔ IsStronglyConnected G :=
  ⟨fun h ↦ by simpa [Digraph.reverse_reverse] using h.reverse, IsStronglyConnected.reverse⟩

/-- A vertex `w` is a strong articulation point of `G` if `G` is strongly connected and
`G \ {w}` (modeled as `G.induce {w}ᶜ`) is not strongly connected. -/
def IsStrongArticulationPoint (G : Digraph V) (w : V) : Prop :=
  IsStronglyConnected G ∧ ¬ IsStronglyConnected (G.induce ({w}ᶜ : Set V))

theorem isStrongArticulationPoint_iff {G : Digraph V} {w : V} :
    IsStrongArticulationPoint G w ↔
      IsStronglyConnected G ∧ ¬ IsStronglyConnected (G.induce ({w}ᶜ : Set V)) :=
  Iff.rfl

theorem isStrongArticulationPoint_reverse_iff {G : Digraph V} {w : V} :
    IsStrongArticulationPoint G.reverse w ↔ IsStrongArticulationPoint G w := by
  have hind : (G.reverse.induce ({w}ᶜ : Set V)) = (G.induce ({w}ᶜ : Set V)).reverse := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Digraph.induce_adj, Digraph.reverse_adj]
  simp only [IsStrongArticulationPoint, isStronglyConnected_reverse_iff, hind]

theorem not_isStrongArticulationPoint_mono {G H : Digraph V} {w : V}
    (hGH : G ≤ H) (hG : IsStronglyConnected G) (hnot : ¬ IsStrongArticulationPoint G w) :
    ¬ IsStrongArticulationPoint H w := by
  intro hH
  apply hnot
  refine ⟨hG, fun hGw ↦ hH.2 (hGw.mono ?_)⟩
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  exact Digraph.induce_adj.mpr (hGH (Digraph.induce_adj.mp hab))

/-- A directed edge `(u, w)` is a strong bridge of `G` if `G` is strongly connected,
`G.Adj u w`, and deleting `(u, w)` destroys strong connectivity. -/
def IsStrongBridge (G : Digraph V) (u w : V) : Prop :=
  IsStronglyConnected G ∧ G.Adj u w ∧ ¬ IsStronglyConnected (G \ edgeDigraph u w)

theorem isStrongBridge_iff {G : Digraph V} {u w : V} :
    IsStrongBridge G u w ↔
      IsStronglyConnected G ∧ G.Adj u w ∧ ¬ IsStronglyConnected (G \ edgeDigraph u w) :=
  Iff.rfl

theorem isStrongBridge_reverse_iff {G : Digraph V} {u w : V} :
    IsStrongBridge G.reverse u w ↔ IsStrongBridge G w u := by
  have hsdiff : G.reverse \ edgeDigraph u w = (G \ edgeDigraph w u).reverse := by
    ext a b
    simp only [sdiff_edgeDigraph_adj, Digraph.reverse_adj, and_comm]
  simp only [IsStrongBridge, isStronglyConnected_reverse_iff, Digraph.reverse_adj, hsdiff]

/-! ### $2$-edge-, $2$-vertex-, and $2$-$T$-connectivity -/

/-- A digraph `G` is $2$-edge-connected if it is strongly connected and has no strong bridges. -/
def IsTwoEdgeConnected (G : Digraph V) : Prop :=
  IsStronglyConnected G ∧ ∀ u w : V, ¬ IsStrongBridge G u w

/-- A digraph `G` is $2$-vertex-connected if it is strongly connected, has at least `3` vertices,
and has no strong articulation points. -/
def IsTwoVertexConnected (G : Digraph V) : Prop :=
  IsStronglyConnected G ∧ (3 : ℕ∞) ≤ ENat.card V ∧ ∀ w : V, ¬ IsStrongArticulationPoint G w

theorem isTwoVertexConnected_iff {G : Digraph V} :
    IsTwoVertexConnected G ↔
      IsStronglyConnected G ∧ (3 : ℕ∞) ≤ ENat.card V ∧ ∀ w : V, ¬ IsStrongArticulationPoint G w :=
  Iff.rfl

/-- For `T ⊆ V`, a digraph `G` is $2$-$T$-connected if it is $2$-edge-connected and no vertex
in `T` is a strong articulation point (Durand de Gevigney–Szigeti 2018; Section 1). -/
def IsTwoTConnected (G : Digraph V) (T : Set V) : Prop :=
  IsTwoEdgeConnected G ∧ ∀ w ∈ T, ¬ IsStrongArticulationPoint G w

theorem isTwoTConnected_iff {G : Digraph V} {T : Set V} :
    IsTwoTConnected G T ↔ IsTwoEdgeConnected G ∧ ∀ w ∈ T, ¬ IsStrongArticulationPoint G w :=
  Iff.rfl

theorem isTwoEdgeConnected_iff {G : Digraph V} :
    IsTwoEdgeConnected G ↔
      IsStronglyConnected G ∧ ∀ u w : V, G.Adj u w → IsStronglyConnected (G \ edgeDigraph u w) := by
  constructor
  · rintro ⟨hSC, hnb⟩
    refine ⟨hSC, fun u w huv ↦ by_contra fun hnot ↦ hnb u w ⟨hSC, huv, hnot⟩⟩
  · rintro ⟨hSC, hdel⟩
    exact ⟨hSC, fun u w ⟨_, huv, hnot⟩ ↦ hnot (hdel u w huv)⟩

/-- `IsTwoEdgeConnected G` is equivalent to `TauCeti.IsArcStrong G.AdjHom 2`. -/
theorem isTwoEdgeConnected_iff_isArcStrong_two {G : Digraph V} :
    IsTwoEdgeConnected G ↔ IsArcStrong G.AdjHom 2 := by
  rw [isTwoEdgeConnected_iff, Digraph.isArcStrong_iff]
  constructor
  · rintro ⟨hSC, hdel⟩ F hF s t
    have hcard : #F = 0 ∨ #F = 1 := by omega
    rcases hcard with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      subst h0
      simpa only [Finset.coe_empty, Digraph.deleteArrows_empty] using hSC s t
    · obtain ⟨⟨u, w, ⟨huw⟩⟩, hFeq⟩ := Finset.card_eq_one.mp h1
      have hEq : G.deleteArrows (F : Set (Σ v w, G.AdjHom v w)) = G \ edgeDigraph u w := by
        ext a b
        simp only [Digraph.deleteArrows_adj, sdiff_edgeDigraph_adj, hFeq, Finset.coe_singleton,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hab⟩, hne⟩
          refine ⟨hab, ?_⟩
          rintro ⟨rfl, rfl⟩
          exact hne rfl
        · rintro ⟨hab, hne⟩
          refine ⟨⟨hab⟩, fun h ↦ hne ?_⟩
          have h1' : a = u := congrArg Sigma.fst h
          subst h1'
          have h2' : b = w := congrArg (fun z : Σ v w, G.AdjHom v w ↦ z.2.1) h
          exact ⟨rfl, h2'⟩
      rw [hEq]
      exact hdel u w huw s t
  · intro h
    refine ⟨?_, fun u w huw s t ↦ ?_⟩
    · intro s t
      have h0 := h ∅ (by simp) s t
      simpa only [Finset.coe_empty, Digraph.deleteArrows_empty] using h0
    · classical
      let F : Finset (Σ v w, G.AdjHom v w) := {⟨u, w, ⟨huw⟩⟩}
      have h1 := h F (by simp [F]) s t
      have hEq : G.deleteArrows (F : Set (Σ v w, G.AdjHom v w)) = G \ edgeDigraph u w := by
        ext a b
        simp only [F, Digraph.deleteArrows_adj, sdiff_edgeDigraph_adj, Finset.coe_singleton,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hab⟩, hne⟩
          refine ⟨hab, ?_⟩
          rintro ⟨rfl, rfl⟩
          exact hne rfl
        · rintro ⟨hab, hne⟩
          refine ⟨⟨hab⟩, fun h ↦ hne ?_⟩
          have h1' : a = u := congrArg Sigma.fst h
          subst h1'
          have h2' : b = w := congrArg (fun z : Σ v w, G.AdjHom v w ↦ z.2.1) h
          exact ⟨rfl, h2'⟩
      rwa [hEq] at h1

/-- `IsTwoVertexConnected G` is equivalent to `TauCeti.IsVertexStrong G.AdjHom 2`. -/
theorem isTwoVertexConnected_iff_isVertexStrong_two {G : Digraph V} :
    IsTwoVertexConnected G ↔ IsVertexStrong G.AdjHom 2 := by
  rw [TauCeti.isVertexStrong_def]
  have hcard3 : ((2 : ℕ) : ℕ∞) < ENat.card V ↔ (3 : ℕ∞) ≤ ENat.card V := by
    have : (3 : ℕ∞) = ((2 : ℕ) : ℕ∞) + 1 := by norm_num
    rw [this, ENat.add_one_le_iff (ENat.natCast_ne_top 2)]
  rw [hcard3]
  constructor
  · rintro ⟨hSC, hV, hno⟩
    refine ⟨hV, fun X hX s hs t ht ↦ ?_⟩
    have hcard : #X = 0 ∨ #X = 1 := by omega
    rcases hcard with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      subst h0
      have hreach : ReflTransGen G.Adj s t := hSC s t
      have hLift : ∀ {a b : V}, ReflTransGen G.Adj a b →
          ReflTransGen (G.induce ((∅ : Set V)ᶜ)).Adj ⟨a, by simp⟩ ⟨b, by simp⟩ := by
        intro a b hab
        induction hab with
        | refl => exact ReflTransGen.refl
        | @tail x y _ hxy ih => exact ih.tail (Digraph.induce_adj.mpr hxy)
      have hInd := hLift hreach
      have hAv := (Digraph.reflTransGen_induce_compl_iff (D := G) (X := (∅ : Set V))
        (s := ⟨s, by simp⟩) (t := ⟨t, by simp⟩)).mp hInd
      simpa only [Finset.coe_empty] using hAv
    · obtain ⟨w, hXeq⟩ := Finset.card_eq_one.mp h1
      subst hXeq
      have hSCw : IsStronglyConnected (G.induce ({w}ᶜ : Set V)) :=
        by_contra fun hnot ↦ hno w ⟨hSC, hnot⟩
      have hs' : s ∈ ({w}ᶜ : Set V) := by simpa using hs
      have ht' : t ∈ ({w}ᶜ : Set V) := by simpa using ht
      have hAv := (Digraph.reflTransGen_induce_compl_iff (D := G) (X := ({w} : Set V))
        (s := ⟨s, hs'⟩) (t := ⟨t, ht'⟩)).mp (hSCw ⟨s, hs'⟩ ⟨t, ht'⟩)
      simpa only [Finset.coe_singleton] using hAv
  · rintro ⟨hV, hdel⟩
    have hSC : IsStronglyConnected G := by
      intro s t
      have hAv := hdel ∅ (by simp) (by simp : s ∉ ((∅ : Finset V) : Set V))
        (by simp : t ∉ ((∅ : Finset V) : Set V))
      have hInd := (Digraph.reflTransGen_induce_compl_iff (D := G)
        (X := ((∅ : Finset V) : Set V)) (s := ⟨s, by simp⟩) (t := ⟨t, by simp⟩)).mpr hAv
      have hProj : ∀ {a b : ↑(((∅ : Finset V) : Set V)ᶜ)},
          ReflTransGen (G.induce ((∅ : Finset V) : Set V)ᶜ).Adj a b →
          ReflTransGen G.Adj a.1 b.1 := by
        intro a b hab
        induction hab with
        | refl => exact ReflTransGen.refl
        | tail _ hstep ih => exact ih.tail (Digraph.induce_adj.mp hstep)
      exact hProj hInd
    refine ⟨hSC, hV, fun w ⟨_, hnot⟩ ↦ hnot fun s t ↦ ?_⟩
    have hs : s.1 ∉ (({w} : Finset V) : Set V) := by
      rw [Finset.coe_singleton]
      exact s.2
    have ht : t.1 ∉ (({w} : Finset V) : Set V) := by
      rw [Finset.coe_singleton]
      exact t.2
    have hAv := hdel {w} (by simp) hs ht
    rw [Finset.coe_singleton] at hAv
    exact (Digraph.reflTransGen_induce_compl_iff (D := G) (X := ({w} : Set V))
      (s := s) (t := t)).mpr hAv

/-- Every $2$-vertex-connected digraph is $2$-edge-connected. -/
theorem IsTwoVertexConnected.isTwoEdgeConnected {G : Digraph V} (hG : IsTwoVertexConnected G) :
    IsTwoEdgeConnected G :=
  isTwoEdgeConnected_iff_isArcStrong_two.mpr
    (IsVertexStrong.isArcStrong (isTwoVertexConnected_iff_isVertexStrong_two.mp hG))

/-- $2$-edge-connectivity is preserved by adding directed edges. -/
theorem IsTwoEdgeConnected.mono {G H : Digraph V} (hGH : G ≤ H) (hG : IsTwoEdgeConnected G) :
    IsTwoEdgeConnected H := by
  rw [isTwoEdgeConnected_iff] at hG ⊢
  refine ⟨hG.1.mono hGH, fun u w huw ↦ ?_⟩
  by_cases hGuv : G.Adj u w
  · exact (hG.2 u w hGuv).mono (sdiff_le_sdiff_right hGH)
  · exact hG.1.mono (H := H \ edgeDigraph u w) fun a b hab ↦
      ⟨hGH hab, fun ⟨ha, hb⟩ ↦ hGuv (ha ▸ hb ▸ hab)⟩

/-- $2$-vertex-connectivity is preserved by adding directed edges. -/
theorem IsTwoVertexConnected.mono {G H : Digraph V} (hGH : G ≤ H) (hG : IsTwoVertexConnected G) :
    IsTwoVertexConnected H :=
  ⟨hG.1.mono hGH, hG.2.1, fun w ↦ not_isStrongArticulationPoint_mono hGH hG.1 (hG.2.2 w)⟩

/-- $2$-$T$-connectivity is preserved by adding directed edges. -/
theorem IsTwoTConnected.mono {G H : Digraph V} {T : Set V}
    (hGH : G ≤ H) (hG : IsTwoTConnected G T) :
    IsTwoTConnected H T :=
  ⟨hG.1.mono hGH, fun w hw ↦ not_isStrongArticulationPoint_mono hGH hG.1.1 (hG.2 w hw)⟩

/-- $2$-$T$-connectivity is antitone in the vertex subset `T`. -/
theorem IsTwoTConnected.anti_set {G : Digraph V} {T₁ T₂ : Set V}
    (hT : T₁ ⊆ T₂) (hG : IsTwoTConnected G T₂) :
    IsTwoTConnected G T₁ :=
  ⟨hG.1, fun w hw ↦ hG.2 w (hT hw)⟩

theorem IsTwoEdgeConnected.reverse {G : Digraph V} (hG : IsTwoEdgeConnected G) :
    IsTwoEdgeConnected G.reverse :=
  ⟨hG.1.reverse, fun u w h ↦ hG.2 w u (isStrongBridge_reverse_iff.mp h)⟩

theorem IsTwoVertexConnected.reverse {G : Digraph V} (hG : IsTwoVertexConnected G) :
    IsTwoVertexConnected G.reverse :=
  ⟨hG.1.reverse, hG.2.1, fun w h ↦ hG.2.2 w (isStrongArticulationPoint_reverse_iff.mp h)⟩

theorem IsTwoTConnected.reverse {G : Digraph V} {T : Set V} (hG : IsTwoTConnected G T) :
    IsTwoTConnected G.reverse T :=
  ⟨hG.1.reverse, fun w hw h ↦ hG.2 w hw (isStrongArticulationPoint_reverse_iff.mp h)⟩

/-- When `T = ∅`, $2$-$T$-connectivity coincides with $2$-edge-connectivity (Section 1). -/
theorem isTwoTConnected_empty_iff {G : Digraph V} :
    IsTwoTConnected G ∅ ↔ IsTwoEdgeConnected G :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hw ↦ False.elim hw⟩⟩

/-- When `T = Set.univ` and `3 ≤ |V|`, $2$-$T$-connectivity coincides with $2$-vertex-connectivity
(Section 1). -/
theorem isTwoTConnected_univ_iff {G : Digraph V} (hV : (3 : ℕ∞) ≤ ENat.card V) :
    IsTwoTConnected G Set.univ ↔ IsTwoVertexConnected G := by
  constructor
  · rintro ⟨h2e, hno⟩
    exact ⟨h2e.1, hV, fun w ↦ hno w trivial⟩
  · intro h2v
    exact ⟨h2v.isTwoEdgeConnected, fun w _ ↦ h2v.2.2 w⟩

/-- Every $2$-edge-connected finite digraph with at least two vertices has at least `3` vertices. -/
theorem three_le_card_of_isTwoEdgeConnected [Fintype V] [Nontrivial V] {G : Digraph V}
    (hG : IsTwoEdgeConnected G) :
    3 ≤ Fintype.card V := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have h2 := isTwoEdgeConnected_iff.mp hG
  have hpath : ReflTransGen (G \ edgeDigraph u v).Adj u v := by
    by_cases hadj : G.Adj u v
    · exact h2.2 u v hadj u v
    · exact h2.1.mono (H := G \ edgeDigraph u v)
        (fun a b hab ↦ ⟨hab, fun ⟨ha, hb⟩ ↦ hadj (ha ▸ hb ▸ hab)⟩) u v
  have hex : ∃ c : V, c ≠ u ∧ c ≠ v := by
    have hstep : ∀ x : V, ReflTransGen (G \ edgeDigraph u v).Adj x v → x = u →
        ∃ c : V, c ≠ u ∧ c ≠ v := by
      intro x hxv
      induction hxv using ReflTransGen.head_induction_on with
      | refl => intro h; exact (huv h.symm).elim
      | @head x y hxy _ ih =>
        intro hx
        by_cases hyu : y = u
        · exact ih hyu
        · by_cases hyv : y = v
          · exact (hxy.2 ⟨hx, hyv⟩).elim
          · exact ⟨y, hyu, hyv⟩
    exact hstep u hpath rfl
  obtain ⟨c, hcu, hcv⟩ := hex
  have h3 : ({u, v, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Ne.symm hcv]
    · simp [huv, hcu.symm]
  exact h3 ▸ Finset.card_le_univ ({u, v, c} : Finset V)

/-- Every vertex in a $2$-edge-connected finite digraph with at least two vertices has
in-degree at least `2` (via Menger's theorem / `TauCeti.Digraph.arcConnectivity_le_card_in`). -/
theorem two_le_inDegree_of_isTwoEdgeConnected [Fintype V] [Nontrivial V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : IsTwoEdgeConnected G) (v : V) :
    2 ≤ #{u : V | G.Adj u v} := by
  have harc : (2 : ℕ∞) ≤ arcConnectivity G.AdjHom :=
    (TauCeti.isArcStrong_iff_le_arcConnectivity 2).mp
      (isTwoEdgeConnected_iff_isArcStrong_two.mp hG)
  have hle : arcConnectivity G.AdjHom ≤ #{u : V | G.Adj u v} :=
    Digraph.arcConnectivity_le_card_in v
  exact_mod_cast harc.trans hle

/-- Every vertex in a $2$-edge-connected finite digraph with at least two vertices has
out-degree at least `2`. -/
theorem two_le_outDegree_of_isTwoEdgeConnected [Fintype V] [Nontrivial V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : IsTwoEdgeConnected G) (v : V) :
    2 ≤ #{u : V | G.Adj v u} := by
  have harc : (2 : ℕ∞) ≤ arcConnectivity G.AdjHom :=
    (TauCeti.isArcStrong_iff_le_arcConnectivity 2).mp
      (isTwoEdgeConnected_iff_isArcStrong_two.mp hG)
  have hle : arcConnectivity G.AdjHom ≤ #{u : V | G.Adj v u} :=
    Digraph.arcConnectivity_le_card_out v
  exact_mod_cast harc.trans hle

/-- Every $2$-edge-connected finite digraph with at least two vertices has at least `2n` arcs
(proof of Lemma 3.1, `main.tex:373`). -/
theorem two_mul_card_le_arcCount_of_isTwoEdgeConnected [Fintype V] [Nontrivial V] {G : Digraph V}
    (hG : IsTwoEdgeConnected G) :
    2 * Fintype.card V ≤ arcCount G := by
  classical
  rw [arcCount_eq_sum_inDegree]
  calc
    2 * Fintype.card V = ∑ _v : V, 2 := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ v : V, #{u : V | G.Adj u v} :=
      Finset.sum_le_sum fun v _ ↦ two_le_inDegree_of_isTwoEdgeConnected hG v

/-- Every $2$-$T$-connected finite digraph with at least two vertices has at least `2n` arcs. -/
theorem two_mul_card_le_arcCount_of_isTwoTConnected [Fintype V] [Nontrivial V] {G : Digraph V}
    {T : Set V} (hG : IsTwoTConnected G T) :
    2 * Fintype.card V ≤ arcCount G :=
  two_mul_card_le_arcCount_of_isTwoEdgeConnected hG.1

/-! ### Minimal connectivity and optimal M2TC solutions -/

/-- A digraph `G` is minimal $2$-edge-connected if it is $2$-edge-connected and deleting any
directed edge destroys $2$-edge-connectivity. -/
def IsMinimalTwoEdgeConnected (G : Digraph V) : Prop :=
  IsTwoEdgeConnected G ∧ ∀ u v : V, G.Adj u v → ¬ IsTwoEdgeConnected (G \ edgeDigraph u v)

theorem isMinimalTwoEdgeConnected_iff {G : Digraph V} :
    IsMinimalTwoEdgeConnected G ↔
      IsTwoEdgeConnected G ∧ ∀ u v : V, G.Adj u v → ¬ IsTwoEdgeConnected (G \ edgeDigraph u v) :=
  Iff.rfl

/-- A digraph `G` is minimal $2$-vertex-connected if it is $2$-vertex-connected and deleting any
directed edge destroys $2$-vertex-connectivity. -/
def IsMinimalTwoVertexConnected (G : Digraph V) : Prop :=
  IsTwoVertexConnected G ∧ ∀ u v : V, G.Adj u v → ¬ IsTwoVertexConnected (G \ edgeDigraph u v)

theorem isMinimalTwoVertexConnected_iff {G : Digraph V} :
    IsMinimalTwoVertexConnected G ↔
      IsTwoVertexConnected G ∧
        ∀ u v : V, G.Adj u v → ¬ IsTwoVertexConnected (G \ edgeDigraph u v) :=
  Iff.rfl

/-- A digraph `G` is minimal $2$-$T$-connected if it is $2$-$T$-connected and deleting any
directed edge destroys $2$-$T$-connectivity (Section 3, `main.tex:367`). -/
def IsMinimalTwoTConnected (G : Digraph V) (T : Set V) : Prop :=
  IsTwoTConnected G T ∧ ∀ u v : V, G.Adj u v → ¬ IsTwoTConnected (G \ edgeDigraph u v) T

theorem isMinimalTwoTConnected_iff {G : Digraph V} {T : Set V} :
    IsMinimalTwoTConnected G T ↔
      IsTwoTConnected G T ∧ ∀ u v : V, G.Adj u v → ¬ IsTwoTConnected (G \ edgeDigraph u v) T :=
  Iff.rfl

/-- A minimal $2$-$T$-connected digraph has no strict $2$-$T$-connected spanning subgraph. -/
theorem IsMinimalTwoTConnected.eq_of_le {G H : Digraph V} {T : Set V}
    (hG : IsMinimalTwoTConnected G T) (hHG : H ≤ G) (hH : IsTwoTConnected H T) :
    H = G := by
  by_contra hne
  have hex : ∃ u v, G.Adj u v ∧ ¬ H.Adj u v := by
    by_contra hall
    push Not at hall
    exact hne (le_antisymm hHG fun u v huv ↦ hall u v huv)
  obtain ⟨u, v, huv, hnot⟩ := hex
  have hle : H ≤ G \ edgeDigraph u v := by
    intro a b hab
    refine ⟨hHG hab, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact hnot hab
  exact hG.2 u v huv (hH.mono hle)

/-- Every finite $2$-edge-connected digraph contains a minimal $2$-edge-connected spanning
subgraph. -/
theorem exists_isMinimalTwoEdgeConnected_le [Finite V] {G : Digraph V}
    (hG : IsTwoEdgeConnected G) :
    ∃ H : Digraph V, H ≤ G ∧ IsMinimalTwoEdgeConnected H := by
  suffices ∀ k : ℕ, ∀ H : Digraph V, arcCount H = k → H ≤ G → IsTwoEdgeConnected H →
      ∃ M : Digraph V, M ≤ G ∧ IsMinimalTwoEdgeConnected M by
    exact this (arcCount G) G rfl le_rfl hG
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro H hk hHG hH
    by_cases hmin : ∀ u v, H.Adj u v → ¬ IsTwoEdgeConnected (H \ edgeDigraph u v)
    · exact ⟨H, hHG, hH, hmin⟩
    · push Not at hmin
      obtain ⟨u, v, huv, hH'⟩ := hmin
      have hlt : arcCount (H \ edgeDigraph u v) < k := by
        rw [← hk]
        exact arcCount_lt_of_lt (sdiff_edgeDigraph_lt huv)
      exact ih _ hlt (H \ edgeDigraph u v) rfl (sdiff_le.trans hHG) hH'

/-- Every finite $2$-vertex-connected digraph contains a minimal $2$-vertex-connected spanning
subgraph. -/
theorem exists_isMinimalTwoVertexConnected_le [Finite V] {G : Digraph V}
    (hG : IsTwoVertexConnected G) :
    ∃ H : Digraph V, H ≤ G ∧ IsMinimalTwoVertexConnected H := by
  suffices ∀ k : ℕ, ∀ H : Digraph V, arcCount H = k → H ≤ G → IsTwoVertexConnected H →
      ∃ M : Digraph V, M ≤ G ∧ IsMinimalTwoVertexConnected M by
    exact this (arcCount G) G rfl le_rfl hG
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro H hk hHG hH
    by_cases hmin : ∀ u v, H.Adj u v → ¬ IsTwoVertexConnected (H \ edgeDigraph u v)
    · exact ⟨H, hHG, hH, hmin⟩
    · push Not at hmin
      obtain ⟨u, v, huv, hH'⟩ := hmin
      have hlt : arcCount (H \ edgeDigraph u v) < k := by
        rw [← hk]
        exact arcCount_lt_of_lt (sdiff_edgeDigraph_lt huv)
      exact ih _ hlt (H \ edgeDigraph u v) rfl (sdiff_le.trans hHG) hH'

/-- Every finite $2$-$T$-connected digraph contains a minimal $2$-$T$-connected spanning
subgraph. -/
theorem exists_isMinimalTwoTConnected_le [Finite V] {G : Digraph V} {T : Set V}
    (hG : IsTwoTConnected G T) :
    ∃ H : Digraph V, H ≤ G ∧ IsMinimalTwoTConnected H T := by
  suffices ∀ k : ℕ, ∀ H : Digraph V, arcCount H = k → H ≤ G → IsTwoTConnected H T →
      ∃ M : Digraph V, M ≤ G ∧ IsMinimalTwoTConnected M T by
    exact this (arcCount G) G rfl le_rfl hG
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro H hk hHG hH
    by_cases hmin : ∀ u v, H.Adj u v → ¬ IsTwoTConnected (H \ edgeDigraph u v) T
    · exact ⟨H, hHG, hH, hmin⟩
    · push Not at hmin
      obtain ⟨u, v, huv, hH'⟩ := hmin
      have hlt : arcCount (H \ edgeDigraph u v) < k := by
        rw [← hk]
        exact arcCount_lt_of_lt (sdiff_edgeDigraph_lt huv)
      exact ih _ hlt (H \ edgeDigraph u v) rfl (sdiff_le.trans hHG) hH'

/-- `H` is an optimal solution for M2TC on `(G, T)` if `H ≤ G`, `H` is $2$-$T$-connected, and
every $2$-$T$-connected spanning subgraph `H' ≤ G` has at least as many arcs as `H`. -/
def IsOptimalM2TC (G H : Digraph V) (T : Set V) : Prop :=
  H ≤ G ∧ IsTwoTConnected H T ∧ ∀ H' : Digraph V, H' ≤ G → IsTwoTConnected H' T →
    arcCount H ≤ arcCount H'

theorem isOptimalM2TC_iff {G H : Digraph V} {T : Set V} :
    IsOptimalM2TC G H T ↔
      H ≤ G ∧ IsTwoTConnected H T ∧ ∀ H' : Digraph V, H' ≤ G → IsTwoTConnected H' T →
        arcCount H ≤ arcCount H' :=
  Iff.rfl

/-- Every finite $2$-$T$-connected digraph admits an optimal M2TC solution. -/
theorem exists_isOptimalM2TC [Finite V] {G : Digraph V} {T : Set V}
    (hG : IsTwoTConnected G T) :
    ∃ H : Digraph V, IsOptimalM2TC G H T := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset (Digraph V) :=
    Finset.univ.filter fun H : Digraph V ↦ H ≤ G ∧ IsTwoTConnected H T
  have hS : S.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hG⟩⟩
  obtain ⟨H, hHS, hmin⟩ := Finset.exists_min_image S arcCount hS
  obtain ⟨_, hHG, hH⟩ := Finset.mem_filter.mp hHS
  exact ⟨H, hHG, hH, fun H' hH'G hH' ↦
    hmin H' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'G, hH'⟩)⟩

/-! ### Flowgraph dominators and independent spanning trees -/

/-- In the flowgraph `G(u)`, vertex `x` dominates vertex `y` if `x` lies on every directed walk
from `u` to `y` in `G` (Section 1, `main.tex:69`). -/
def Dominates (G : Digraph V) (u x y : V) : Prop :=
  ∀ p : ArrowWalk G.AdjHom u y, x ∈ p.vertices

theorem dominates_iff {G : Digraph V} {u x y : V} :
    Dominates G u x y ↔ ∀ p : ArrowWalk G.AdjHom u y, x ∈ p.vertices :=
  Iff.rfl

/-- A vertex `x ≠ u` is a non-trivial dominator in `G(u)` if `x` dominates some vertex
`y ∈ V \ {u, x}` (Section 1, `main.tex:69`). -/
def IsNontrivialDominator (G : Digraph V) (u x : V) : Prop :=
  x ≠ u ∧ ∃ y : V, y ≠ u ∧ y ≠ x ∧ Dominates G u x y

theorem isNontrivialDominator_iff {G : Digraph V} {u x : V} :
    IsNontrivialDominator G u x ↔ x ≠ u ∧ ∃ y : V, y ≠ u ∧ y ≠ x ∧ Dominates G u x y :=
  Iff.rfl

/-- Two spanning out-arborescences `T₁, T₂ ≤ G` rooted at `u` are independent in `G(u)` if for
every `x ≠ u`, every vertex lying on both a `T₁`-walk and a `T₂`-walk from `u` to `x` is a
dominator of `x` in `G(u)` (Georgiadis–Tarjan 2005; Section 1, `main.tex:69`). -/
def AreIndependentSpanningTrees (G : Digraph V) (u : V) (T₁ T₂ : Digraph V) : Prop :=
  T₁ ≤ G ∧ T₂ ≤ G ∧ T₁.IsOutArborescence u ∧ T₂.IsOutArborescence u ∧
    ∀ x : V, x ≠ u → ∀ p₁ : ArrowWalk T₁.AdjHom u x, ∀ p₂ : ArrowWalk T₂.AdjHom u x,
      ∀ z : V, z ∈ p₁.vertices → z ∈ p₂.vertices → Dominates G u z x

theorem areIndependentSpanningTrees_iff {G : Digraph V} {u : V} {T₁ T₂ : Digraph V} :
    AreIndependentSpanningTrees G u T₁ T₂ ↔
      T₁ ≤ G ∧ T₂ ≤ G ∧ T₁.IsOutArborescence u ∧ T₂.IsOutArborescence u ∧
        ∀ x : V, x ≠ u → ∀ p₁ : ArrowWalk T₁.AdjHom u x, ∀ p₂ : ArrowWalk T₂.AdjHom u x,
          ∀ z : V, z ∈ p₁.vertices → z ∈ p₂.vertices → Dominates G u z x :=
  Iff.rfl

end Papers.arxiv_2409_19773
