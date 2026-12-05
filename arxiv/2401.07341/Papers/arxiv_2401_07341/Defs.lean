module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, "Binary weights spanning
   trees and the $k$-red spanning tree problem in linear time", arXiv:2401.07341,
   https://arxiv.org/abs/2401.07341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Binary-Weight and $k$-Red Spanning Trees

This module defines the basic graph-theoretic objects for Dorit S. Hochbaum, *Binary weights
spanning trees and the $k$-red spanning tree problem in linear time* (`arXiv:2401.07341`,
`main.tex`), on Mathlib's `SimpleGraph V` and `CslibFrontier`'s `SimpleGraph.IsSpanningTree`,
`SimpleGraph.edgeWeightSum`, and `SimpleGraph.IsMST`.

## Main definitions

* `redGraph`, `blueGraph`: the spanning red and blue subgraphs `G_r = (V, E_r)` and
  `G_b = (V, E_b)` induced by a red edge set `E_r : Set (Sym2 V)`.
* `redEdgeCount`, `blueEdgeCount`, `binaryWeight`: counts of red and blue edges in a subgraph and
  the `0`/`1` binary weight function assigning `0` to red edges and `1` to blue edges.
* `IsMaxST`: maximum-weight spanning tree of `(G, w)`.
* `IsKRedSpanningTree`, `ExistsKRedSpanningTree`: a spanning tree of `G` with exactly `k` red
  edges, and existence thereof.
* `redComponentCount`, `blueComponentCount`, `redForestSize`, `blueForestSize`,
  `inducedBlueGraph`, `internalBlueForestSize`, `totalInternalBlueForestSize`: the component counts
  and spanning-forest edge counts (`p`, `q`, `G_i`, `m_i(b)`, and global `p_b`, `q_b`) of
  Section 3 (`main.tex:106-108`).
* `Condition1`, `Condition2`, `RepairedCondition2`: the literal Conditions 1 and 2 of Section 3
  (`main.tex:107-108`) together with the global-blue-forest repair `RepairedCondition2`.

## Main results

* `redGraph_sup_blueGraph`, `disjoint_redGraph_blueGraph`, `redEdgeCount_add_blueEdgeCount`:
  partition properties of red and blue edges.
* `edgeWeightSum_binaryWeight`, `isMST_binaryWeight_iff`, `isMaxST_binaryWeight_iff`,
  `exists_isMaxST`: binary-weight MST and MaxST characterizations.
* `redForestSize_eq`, `blueForestSize_eq`, `internalBlueForestSize_eq`,
  `condition1_iff_le_redForestSize`, `condition1_and_condition2_iff_int`: exact cardinality
  identities connecting component sums to `n - p`.
-/

public section

namespace Papers.arxiv_2401_07341

open SimpleGraph

section Partition

variable {V : Type*}

/-- The spanning subgraph `G_r = (V, E_r ∩ E(G))` consisting of the red edges of `G`
(`main.tex:106`). -/
def redGraph (G : SimpleGraph V) (E_r : Set (Sym2 V)) : SimpleGraph V :=
  G ⊓ SimpleGraph.fromEdgeSet E_r

/-- The spanning subgraph `G_b = (V, E(G) \ E_r)` consisting of the blue edges of `G`
(`main.tex:77,108`). -/
def blueGraph (G : SimpleGraph V) (E_r : Set (Sym2 V)) : SimpleGraph V :=
  G.deleteEdges E_r

/-- Adjacency in `redGraph G E_r` means adjacency in `G` along an edge in `E_r`. -/
theorem redGraph_adj {G : SimpleGraph V} {E_r : Set (Sym2 V)} {u v : V} :
    (redGraph G E_r).Adj u v ↔ G.Adj u v ∧ s(u, v) ∈ E_r := by
  simp only [redGraph, inf_adj, fromEdgeSet_adj]
  exact ⟨fun ⟨h, hm, _⟩ ↦ ⟨h, hm⟩, fun ⟨h, hm⟩ ↦ ⟨h, hm, h.ne⟩⟩

/-- Adjacency in `blueGraph G E_r` means adjacency in `G` along an edge outside `E_r`. -/
theorem blueGraph_adj {G : SimpleGraph V} {E_r : Set (Sym2 V)} {u v : V} :
    (blueGraph G E_r).Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ E_r :=
  G.deleteEdges_adj

/-- The red subgraph `redGraph G E_r` is a spanning subgraph of `G`. -/
theorem redGraph_le (G : SimpleGraph V) (E_r : Set (Sym2 V)) :
    redGraph G E_r ≤ G :=
  inf_le_left

/-- The blue subgraph `blueGraph G E_r` is a spanning subgraph of `G`. -/
theorem blueGraph_le (G : SimpleGraph V) (E_r : Set (Sym2 V)) :
    blueGraph G E_r ≤ G :=
  G.deleteEdges_le E_r

/-- The edge set of `redGraph G E_r` is `G.edgeSet ∩ E_r`. -/
theorem edgeSet_redGraph (G : SimpleGraph V) (E_r : Set (Sym2 V)) :
    (redGraph G E_r).edgeSet = G.edgeSet ∩ E_r := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp only [mem_edgeSet, Set.mem_inter_iff, redGraph_adj]

/-- The edge set of `blueGraph G E_r` is `G.edgeSet \ E_r`. -/
theorem edgeSet_blueGraph (G : SimpleGraph V) (E_r : Set (Sym2 V)) :
    (blueGraph G E_r).edgeSet = G.edgeSet \ E_r :=
  G.edgeSet_deleteEdges E_r

/-- Monotonicity of `redGraph` in the ambient graph. -/
theorem redGraph_mono {H G : SimpleGraph V} (hHG : H ≤ G) (E_r : Set (Sym2 V)) :
    redGraph H E_r ≤ redGraph G E_r :=
  inf_le_inf_right _ hHG

/-- Monotonicity of `blueGraph` in the ambient graph. -/
theorem blueGraph_mono {H G : SimpleGraph V} (hHG : H ≤ G) (E_r : Set (Sym2 V)) :
    blueGraph H E_r ≤ blueGraph G E_r :=
  deleteEdges_mono hHG

/-- The red and blue subgraphs share no edges. -/
theorem disjoint_redGraph_blueGraph (G : SimpleGraph V) (E_r : Set (Sym2 V)) :
    Disjoint (redGraph G E_r) (blueGraph G E_r) := by
  rw [disjoint_iff]
  ext u v
  simp only [inf_adj, redGraph_adj, blueGraph_adj, bot_adj]
  tauto

/-- The supremum of the red and blue subgraphs recovers `G`. -/
theorem redGraph_sup_blueGraph (G : SimpleGraph V) (E_r : Set (Sym2 V)) :
    redGraph G E_r ⊔ blueGraph G E_r = G := by
  ext u v
  simp only [sup_adj, redGraph_adj, blueGraph_adj]
  tauto

/-- When `E_r ∪ E_b = G.edgeSet`, the red subgraph has edge set `E_r`. -/
theorem edgeSet_redGraph_of_partition {G : SimpleGraph V} {E_r E_b : Set (Sym2 V)}
    (h_union : E_r ∪ E_b = G.edgeSet) :
    (redGraph G E_r).edgeSet = E_r := by
  rw [edgeSet_redGraph, ← h_union]
  exact Set.inter_eq_right.mpr Set.subset_union_left

/-- When `E_r` and `E_b` partition `G.edgeSet`, the blue subgraph has edge set `E_b`. -/
theorem edgeSet_blueGraph_of_partition {G : SimpleGraph V} {E_r E_b : Set (Sym2 V)}
    (h_union : E_r ∪ E_b = G.edgeSet) (h_disj : Disjoint E_r E_b) :
    (blueGraph G E_r).edgeSet = E_b := by
  rw [edgeSet_blueGraph, ← h_union, Set.union_sdiff_left, h_disj.symm.sdiff_eq_left]

/-- Number of red edges `|E(H) ∩ E_r|` in a graph `H`. -/
noncomputable def redEdgeCount (H : SimpleGraph V) (E_r : Set (Sym2 V)) : ℕ :=
  (H.edgeSet ∩ E_r).ncard

/-- Number of blue edges `|E(H) \ E_r|` in a graph `H`. -/
noncomputable def blueEdgeCount (H : SimpleGraph V) (E_r : Set (Sym2 V)) : ℕ :=
  (H.edgeSet \ E_r).ncard

/-- `redEdgeCount H E_r` equals `(H.edgeSet ∩ E_r).ncard`. -/
theorem redEdgeCount_eq_ncard_inter (H : SimpleGraph V) (E_r : Set (Sym2 V)) :
    redEdgeCount H E_r = (H.edgeSet ∩ E_r).ncard := by
  rfl

/-- `blueEdgeCount H E_r` equals `(H.edgeSet \ E_r).ncard`. -/
theorem blueEdgeCount_eq_ncard_sdiff (H : SimpleGraph V) (E_r : Set (Sym2 V)) :
    blueEdgeCount H E_r = (H.edgeSet \ E_r).ncard := by
  rfl

/-- `redEdgeCount H E_r` equals the edge cardinality of `redGraph H E_r`. -/
theorem redEdgeCount_eq_ncard_edgeSet_redGraph (H : SimpleGraph V) (E_r : Set (Sym2 V)) :
    redEdgeCount H E_r = (redGraph H E_r).edgeSet.ncard := by
  rw [redEdgeCount, edgeSet_redGraph]

/-- `blueEdgeCount H E_r` equals the edge cardinality of `blueGraph H E_r`. -/
theorem blueEdgeCount_eq_ncard_edgeSet_blueGraph (H : SimpleGraph V) (E_r : Set (Sym2 V)) :
    blueEdgeCount H E_r = (blueGraph H E_r).edgeSet.ncard := by
  rw [blueEdgeCount, edgeSet_blueGraph]

/-- When `E_r` and `E_b` partition `G.edgeSet`, `blueEdgeCount H E_r = |E(H) ∩ E_b|` for any
subgraph `H ≤ G`. -/
theorem blueEdgeCount_eq_ncard_inter_of_partition {G H : SimpleGraph V} {E_r E_b : Set (Sym2 V)}
    (hHG : H ≤ G) (h_union : E_r ∪ E_b = G.edgeSet) (h_disj : Disjoint E_r E_b) :
    blueEdgeCount H E_r = (H.edgeSet ∩ E_b).ncard := by
  have hEq : H.edgeSet \ E_r = H.edgeSet ∩ E_b := by
    ext e
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    constructor
    · rintro ⟨heH, heR⟩
      have heG : e ∈ E_r ∪ E_b := h_union.symm ▸ edgeSet_mono hHG heH
      exact ⟨heH, heG.resolve_left heR⟩
    · rintro ⟨heH, heB⟩
      exact ⟨heH, fun heR ↦ Set.disjoint_left.mp h_disj heR heB⟩
  rw [blueEdgeCount, hEq]

/-- The red and blue edge counts of a finite graph sum to its total edge count. -/
theorem redEdgeCount_add_blueEdgeCount [Finite V] (H : SimpleGraph V) (E_r : Set (Sym2 V)) :
    redEdgeCount H E_r + blueEdgeCount H E_r = H.edgeSet.ncard := by
  rw [redEdgeCount, blueEdgeCount]
  have hfin : H.edgeSet.Finite := Set.toFinite _
  have hdisj : Disjoint (H.edgeSet ∩ E_r) (H.edgeSet \ E_r) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  rw [← Set.ncard_union_eq hdisj (hfin.subset Set.inter_subset_left)
    (hfin.subset Set.sdiff_subset), Set.inter_union_sdiff]

/-- Monotonicity of `redEdgeCount` under subgraph inclusion. -/
theorem redEdgeCount_mono [Finite V] {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    (E_r : Set (Sym2 V)) :
    redEdgeCount H₁ E_r ≤ redEdgeCount H₂ E_r := by
  exact Set.ncard_le_ncard (Set.inter_subset_inter_left E_r (edgeSet_mono hle)) (Set.toFinite _)

/-- Monotonicity of `blueEdgeCount` under subgraph inclusion. -/
theorem blueEdgeCount_mono [Finite V] {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    (E_r : Set (Sym2 V)) :
    blueEdgeCount H₁ E_r ≤ blueEdgeCount H₂ E_r := by
  exact Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left (edgeSet_mono hle)) (Set.toFinite _)

end Partition

section BinaryWeight

variable {V : Type*}

/-- Binary edge weight function assigning `0` to red edges (`e ∈ E_r`) and `1` to blue edges
(`e ∉ E_r`), following Section 2 (`main.tex:86`). -/
noncomputable def binaryWeight (E_r : Set (Sym2 V)) (e : Sym2 V) : ℕ := by
  classical exact if e ∈ E_r then 0 else 1

/-- Every red edge has binary weight `0`. -/
theorem binaryWeight_of_mem {E_r : Set (Sym2 V)} {e : Sym2 V} (he : e ∈ E_r) :
    binaryWeight E_r e = 0 := by
  classical simp only [binaryWeight, he, ↓reduceIte]

/-- Every non-red (blue) edge has binary weight `1`. -/
theorem binaryWeight_of_notMem {E_r : Set (Sym2 V)} {e : Sym2 V} (he : e ∉ E_r) :
    binaryWeight E_r e = 1 := by
  classical simp only [binaryWeight, he, ↓reduceIte]

/-- The total binary weight of a finite graph equals its number of blue edges. -/
theorem edgeWeightSum_binaryWeight [Finite V] (H : SimpleGraph V) (E_r : Set (Sym2 V)) :
    H.edgeWeightSum (binaryWeight E_r) = blueEdgeCount H E_r := by
  have := Fintype.ofFinite V
  classical
  rw [edgeWeightSum_eq_sum_edgeFinset]
  have hsum : ∑ e ∈ H.edgeFinset, binaryWeight E_r e =
      (H.edgeFinset.filter (fun e ↦ e ∉ E_r)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ E_r
    · simp only [binaryWeight_of_mem he, he, not_true_eq_false, ↓reduceIte]
    · simp only [binaryWeight_of_notMem he, he, not_false_eq_true, ↓reduceIte]
  rw [hsum, blueEdgeCount]
  have hcoe : (↑(H.edgeFinset.filter (fun e ↦ e ∉ E_r)) : Set (Sym2 V)) = H.edgeSet \ E_r := by
    ext e
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_edgeFinset, Set.mem_sdiff]
  rw [← hcoe, Set.ncard_coe_finset]

/-- For a finite tree `T`, its red edge count plus its binary weight sum equals `|V| - 1`. -/
theorem redEdgeCount_add_edgeWeightSum_of_isTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (E_r : Set (Sym2 V)) :
    redEdgeCount T E_r + T.edgeWeightSum (binaryWeight E_r) + 1 = Nat.card V := by
  rw [edgeWeightSum_binaryWeight, redEdgeCount_add_blueEdgeCount, hT.ncard_edgeSet_add_one]

/-- `T` is a maximum-weight spanning tree of `(G, w)` if `T` is a spanning tree of `G` whose total
edge weight is at least that of every spanning tree of `G` (`main.tex:86`). -/
def IsMaxST {V W : Type*} [AddCommMonoid W] [LE W]
    (G : SimpleGraph V) (w : Sym2 V → W) (T : SimpleGraph V) : Prop :=
  G.IsSpanningTree T ∧ ∀ T', G.IsSpanningTree T' → T'.edgeWeightSum w ≤ T.edgeWeightSum w

/-- A maximum spanning tree is in particular a spanning tree. -/
theorem IsMaxST.isSpanningTree {V W : Type*} [AddCommMonoid W] [LE W]
    {G : SimpleGraph V} {w : Sym2 V → W} {T : SimpleGraph V} (h : IsMaxST G w T) :
    G.IsSpanningTree T :=
  h.1

/-- Optimality projection of a maximum spanning tree. -/
theorem IsMaxST.le {V W : Type*} [AddCommMonoid W] [LE W]
    {G : SimpleGraph V} {w : Sym2 V → W} {T T' : SimpleGraph V}
    (h : IsMaxST G w T) (hT' : G.IsSpanningTree T') :
    T'.edgeWeightSum w ≤ T.edgeWeightSum w :=
  h.2 T' hT'

/-- Every finite connected graph admits a maximum-weight spanning tree. -/
theorem exists_isMaxST {V W : Type*} [Finite V] [AddCommMonoid W] [LinearOrder W]
    {G : SimpleGraph V} (hconn : G.Connected) (w : Sym2 V → W) :
    ∃ T, IsMaxST G w T := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨T₀, hle₀, hT₀⟩ := hconn.exists_isTree_le
  let trees : Finset (SimpleGraph V) := Finset.univ.filter (IsSpanningTree G)
  have hne : trees.Nonempty := ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle₀, hT₀⟩⟩
  obtain ⟨T, hTmem, hmax⟩ := Finset.exists_max_image trees (fun H ↦ H.edgeWeightSum w) hne
  exact ⟨T, (Finset.mem_filter.mp hTmem).2,
    fun T' hT' ↦ hmax T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)⟩

/-- Under binary `0`/`1` weights, a spanning tree minimizes total weight if and only if it
maximizes the number of red edges. -/
theorem isMST_binaryWeight_iff [Finite V] {G T : SimpleGraph V} {E_r : Set (Sym2 V)} :
    G.IsMST (binaryWeight E_r) T ↔
      G.IsSpanningTree T ∧
        ∀ T', G.IsSpanningTree T' → redEdgeCount T' E_r ≤ redEdgeCount T E_r := by
  constructor
  · rintro ⟨hT, hmin⟩
    refine ⟨hT, fun T' hT' ↦ ?_⟩
    have hle := hmin T' hT'
    have h1 := redEdgeCount_add_edgeWeightSum_of_isTree hT.2 E_r
    have h2 := redEdgeCount_add_edgeWeightSum_of_isTree hT'.2 E_r
    omega
  · rintro ⟨hT, hmax⟩
    refine ⟨hT, fun T' hT' ↦ ?_⟩
    have hle := hmax T' hT'
    have h1 := redEdgeCount_add_edgeWeightSum_of_isTree hT.2 E_r
    have h2 := redEdgeCount_add_edgeWeightSum_of_isTree hT'.2 E_r
    omega

/-- Under binary `0`/`1` weights, a spanning tree maximizes total weight if and only if it
maximizes the number of blue edges. -/
theorem isMaxST_binaryWeight_iff [Finite V] {G T : SimpleGraph V} {E_r : Set (Sym2 V)} :
    IsMaxST G (binaryWeight E_r) T ↔
      G.IsSpanningTree T ∧
        ∀ T', G.IsSpanningTree T' → blueEdgeCount T' E_r ≤ blueEdgeCount T E_r := by
  constructor
  · rintro ⟨hT, hmax⟩
    refine ⟨hT, fun T' hT' ↦ ?_⟩
    have hle := hmax T' hT'
    rw [edgeWeightSum_binaryWeight, edgeWeightSum_binaryWeight] at hle
    exact hle
  · rintro ⟨hT, hmax⟩
    refine ⟨hT, fun T' hT' ↦ ?_⟩
    rw [edgeWeightSum_binaryWeight, edgeWeightSum_binaryWeight]
    exact hmax T' hT'

/-- `T` is a `$k$-red spanning tree` of `G` when `T` is a spanning tree of `G` containing exactly
`k` red edges (`main.tex:77`). -/
def IsKRedSpanningTree (G : SimpleGraph V) (E_r : Set (Sym2 V)) (k : ℕ)
    (T : SimpleGraph V) : Prop :=
  G.IsSpanningTree T ∧ redEdgeCount T E_r = k

/-- Characterization of `IsKRedSpanningTree`. -/
theorem isKRedSpanningTree_iff {G T : SimpleGraph V} {E_r : Set (Sym2 V)} {k : ℕ} :
    IsKRedSpanningTree G E_r k T ↔ G.IsSpanningTree T ∧ redEdgeCount T E_r = k :=
  Iff.rfl

/-- A `k`-red spanning tree is a spanning tree. -/
theorem IsKRedSpanningTree.isSpanningTree {G T : SimpleGraph V} {E_r : Set (Sym2 V)} {k : ℕ}
    (h : IsKRedSpanningTree G E_r k T) : G.IsSpanningTree T :=
  h.1

/-- A `k`-red spanning tree has exactly `k` red edges. -/
theorem IsKRedSpanningTree.redEdgeCount_eq {G T : SimpleGraph V} {E_r : Set (Sym2 V)} {k : ℕ}
    (h : IsKRedSpanningTree G E_r k T) : redEdgeCount T E_r = k :=
  h.2

/-- A `k`-red spanning tree on a finite vertex set has `|V| - 1 - k` blue edges. -/
theorem IsKRedSpanningTree.blueEdgeCount_eq [Finite V] {G T : SimpleGraph V}
    {E_r : Set (Sym2 V)} {k : ℕ} (h : IsKRedSpanningTree G E_r k T) :
    blueEdgeCount T E_r = Nat.card V - 1 - k := by
  have h1 := redEdgeCount_add_blueEdgeCount T E_r
  have h2 := h.1.2.ncard_edgeSet_add_one
  have h3 := h.2
  omega

/-- There exists a `$k$-red spanning tree` in `G` (`main.tex:77`). -/
def ExistsKRedSpanningTree (G : SimpleGraph V) (E_r : Set (Sym2 V)) (k : ℕ) : Prop :=
  ∃ T, IsKRedSpanningTree G E_r k T

/-- Characterization of `ExistsKRedSpanningTree`. -/
theorem existsKRedSpanningTree_iff {G : SimpleGraph V} {E_r : Set (Sym2 V)} {k : ℕ} :
    ExistsKRedSpanningTree G E_r k ↔ ∃ T, IsKRedSpanningTree G E_r k T :=
  Iff.rfl

end BinaryWeight

section ComponentQuantities

variable {V : Type*}

/-- Number `p` of connected components of the red spanning subgraph `G_r = (V, E_r)`
(`main.tex:106`). -/
noncomputable def redComponentCount (G : SimpleGraph V) (E_r : Set (Sym2 V)) : ℕ :=
  Nat.card (redGraph G E_r).ConnectedComponent

/-- `redComponentCount` equals the cardinality of `(redGraph G E_r).ConnectedComponent`. -/
theorem redComponentCount_eq (G : SimpleGraph V) (E_r : Set (Sym2 V)) :
    redComponentCount G E_r = Nat.card (redGraph G E_r).ConnectedComponent := by
  rfl

/-- Number `p_b` of connected components of the full blue spanning subgraph `G_b = (V, E_b)`. -/
noncomputable def blueComponentCount (G : SimpleGraph V) (E_r : Set (Sym2 V)) : ℕ :=
  Nat.card (blueGraph G E_r).ConnectedComponent

/-- `blueComponentCount` equals the cardinality of `(blueGraph G E_r).ConnectedComponent`. -/
theorem blueComponentCount_eq (G : SimpleGraph V) (E_r : Set (Sym2 V)) :
    blueComponentCount G E_r = Nat.card (blueGraph G E_r).ConnectedComponent := by
  rfl

/-- Spanning-forest size `q = ∑_{i=1}^p (|V_i| - 1)` of the red subgraph `G_r` (`main.tex:107`). -/
noncomputable def redForestSize (G : SimpleGraph V) (E_r : Set (Sym2 V)) : ℕ :=
  ∑ᶠ C : (redGraph G E_r).ConnectedComponent, (C.supp.ncard - 1)

/-- Spanning-forest size `q_b = ∑_{j=1}^{p_b} (|W_j| - 1)` of the full blue subgraph `G_b`. -/
noncomputable def blueForestSize (G : SimpleGraph V) (E_r : Set (Sym2 V)) : ℕ :=
  ∑ᶠ C : (blueGraph G E_r).ConnectedComponent, (C.supp.ncard - 1)

/-- For any finite simple graph `H`, the sum `∑_C (|C| - 1)` over connected components `C` of `H`
plus the number of connected components equals `|V|`. -/
theorem sum_connectedComponent_ncard_sub_one_add [Finite V] (H : SimpleGraph V) :
    (∑ᶠ C : H.ConnectedComponent, (C.supp.ncard - 1)) + Nat.card H.ConnectedComponent =
      Nat.card V := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite H.ConnectedComponent
  rw [finsum_eq_sum_of_fintype, ← Fintype.card_eq_nat_card, Fintype.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  have hterm : ∀ C : H.ConnectedComponent, C.supp.ncard - 1 + 1 = C.supp.ncard := fun C ↦ by
    have hpos : 0 < C.supp.ncard := C.nonempty_supp.ncard_pos (Set.toFinite _)
    omega
  simp_rw [hterm]
  exact H.sum_connectedComponent_ncard_supp

/-- `q + p = |V|` for the red subgraph `G_r`. -/
theorem redForestSize_add_redComponentCount [Finite V] (G : SimpleGraph V) (E_r : Set (Sym2 V)) :
    redForestSize G E_r + redComponentCount G E_r = Nat.card V :=
  sum_connectedComponent_ncard_sub_one_add (redGraph G E_r)

/-- `q = |V| - p` for the red subgraph `G_r`. -/
theorem redForestSize_eq [Finite V] (G : SimpleGraph V) (E_r : Set (Sym2 V)) :
    redForestSize G E_r = Nat.card V - redComponentCount G E_r := by
  have h := redForestSize_add_redComponentCount G E_r
  omega

/-- `q_b + p_b = |V|` for the full blue subgraph `G_b`. -/
theorem blueForestSize_add_blueComponentCount [Finite V] (G : SimpleGraph V) (E_r : Set (Sym2 V)) :
    blueForestSize G E_r + blueComponentCount G E_r = Nat.card V :=
  sum_connectedComponent_ncard_sub_one_add (blueGraph G E_r)

/-- `q_b = |V| - p_b` for the full blue subgraph `G_b`. -/
theorem blueForestSize_eq [Finite V] (G : SimpleGraph V) (E_r : Set (Sym2 V)) :
    blueForestSize G E_r = Nat.card V - blueComponentCount G E_r := by
  have h := blueForestSize_add_blueComponentCount G E_r
  omega

/-- The blue subgraph `G_i = (V_i, E_b|_{V_i})` induced on a single red connected component `C`
(`main.tex:108`). -/
def inducedBlueGraph (G : SimpleGraph V) (E_r : Set (Sym2 V))
    (C : (redGraph G E_r).ConnectedComponent) : SimpleGraph C.supp :=
  (blueGraph G E_r).induce C.supp

/-- Adjacency in `inducedBlueGraph G E_r C` agrees with adjacency in `blueGraph G E_r`. -/
theorem inducedBlueGraph_adj {G : SimpleGraph V} {E_r : Set (Sym2 V)}
    {C : (redGraph G E_r).ConnectedComponent} {u v : C.supp} :
    (inducedBlueGraph G E_r C).Adj u v ↔ (blueGraph G E_r).Adj u.1 v.1 :=
  Iff.rfl

/-- The number `m_i(b) = ∑_{j=1}^{p(i)} (|V_{i,j}| - 1)` of blue edges in a largest spanning forest
of the induced blue graph `G_i` inside red component `C` (`main.tex:108`). -/
noncomputable def internalBlueForestSize (G : SimpleGraph V) (E_r : Set (Sym2 V))
    (C : (redGraph G E_r).ConnectedComponent) : ℕ :=
  ∑ᶠ D : (inducedBlueGraph G E_r C).ConnectedComponent, (D.supp.ncard - 1)

/-- `m_i(b) + p(i) = |V_i|` inside each red connected component `C`. -/
theorem internalBlueForestSize_add_card [Finite V] (G : SimpleGraph V) (E_r : Set (Sym2 V))
    (C : (redGraph G E_r).ConnectedComponent) :
    internalBlueForestSize G E_r C + Nat.card (inducedBlueGraph G E_r C).ConnectedComponent =
      C.supp.ncard := by
  have h := sum_connectedComponent_ncard_sub_one_add (inducedBlueGraph G E_r C)
  rwa [Nat.card_coe_set_eq] at h

/-- `m_i(b) = |V_i| - p(i)` inside each red connected component `C`. -/
theorem internalBlueForestSize_eq [Finite V] (G : SimpleGraph V) (E_r : Set (Sym2 V))
    (C : (redGraph G E_r).ConnectedComponent) :
    internalBlueForestSize G E_r C =
      C.supp.ncard - Nat.card (inducedBlueGraph G E_r C).ConnectedComponent := by
  have h := internalBlueForestSize_add_card G E_r C
  omega

/-- The sum `∑_{i=1}^p m_i(b)` of internal blue spanning-forest sizes across all red connected
components (`main.tex:108`). -/
noncomputable def totalInternalBlueForestSize (G : SimpleGraph V) (E_r : Set (Sym2 V)) : ℕ :=
  ∑ᶠ C : (redGraph G E_r).ConnectedComponent, internalBlueForestSize G E_r C

/-- `totalInternalBlueForestSize` as a finite sum over red connected components. -/
theorem totalInternalBlueForestSize_eq_sum (G : SimpleGraph V) (E_r : Set (Sym2 V))
    [Fintype (redGraph G E_r).ConnectedComponent] :
    totalInternalBlueForestSize G E_r =
      ∑ C : (redGraph G E_r).ConnectedComponent, internalBlueForestSize G E_r C :=
  finsum_eq_sum_of_fintype _

/-- **Condition 1** of Section 3 (`main.tex:107`): `∑_{i=1}^p |V_i| ≥ k + p`. -/
def Condition1 (G : SimpleGraph V) (E_r : Set (Sym2 V)) (k : ℕ) : Prop :=
  k + redComponentCount G E_r ≤ ∑ᶠ C : (redGraph G E_r).ConnectedComponent, C.supp.ncard

/-- Condition 1 (`∑ |V_i| ≥ k + p`) is equivalent to `k ≤ q = redForestSize G E_r`
(`main.tex:107`). -/
theorem condition1_iff_le_redForestSize [Finite V] (G : SimpleGraph V) (E_r : Set (Sym2 V))
    (k : ℕ) :
    Condition1 G E_r k ↔ k ≤ redForestSize G E_r := by
  have := Fintype.ofFinite (redGraph G E_r).ConnectedComponent
  have hsum : (∑ᶠ C : (redGraph G E_r).ConnectedComponent, C.supp.ncard) = Nat.card V := by
    rw [finsum_eq_sum_of_fintype]
    exact (redGraph G E_r).sum_connectedComponent_ncard_supp
  have hq := redForestSize_add_redComponentCount G E_r
  unfold Condition1
  rw [hsum]
  omega

/-- **Condition 2** of Section 3 (`main.tex:108`): `∑_{i=1}^p m_i(b) ≥ q - k`. -/
def Condition2 (G : SimpleGraph V) (E_r : Set (Sym2 V)) (k : ℕ) : Prop :=
  redForestSize G E_r - k ≤ totalInternalBlueForestSize G E_r

/-- Characterization of `Condition2`. -/
theorem condition2_iff (G : SimpleGraph V) (E_r : Set (Sym2 V)) (k : ℕ) :
    Condition2 G E_r k ↔ redForestSize G E_r - k ≤ totalInternalBlueForestSize G E_r :=
  Iff.rfl

/-- Equivalence between `Condition1 ∧ Condition2` and the integer double inequality
`∑_{i=1}^p m_i(b) ≥ q - k ≥ 0` from Lemma 3.1 (`main.tex:111`). -/
theorem condition1_and_condition2_iff_int [Finite V] (G : SimpleGraph V) (E_r : Set (Sym2 V))
    (k : ℕ) :
    (Condition1 G E_r k ∧ Condition2 G E_r k) ↔
      (0 : ℤ) ≤ (redForestSize G E_r : ℤ) - (k : ℤ) ∧
        (redForestSize G E_r : ℤ) - (k : ℤ) ≤ (totalInternalBlueForestSize G E_r : ℤ) := by
  rw [condition1_iff_le_redForestSize, Condition2]
  omega

/-- **Repaired Condition 2**: the global blue spanning-forest size `q_b = n - p_b` of the entire
blue graph `G_b = (V, E_b)` is at least `n - 1 - k`, replacing the internal-only bound
`∑_{i=1}^p m_i(b) ≥ q - k` of `main.tex:108`. -/
def RepairedCondition2 (G : SimpleGraph V) (E_r : Set (Sym2 V)) (k : ℕ) : Prop :=
  Nat.card V - 1 - k ≤ blueForestSize G E_r

/-- Characterization of `RepairedCondition2`. -/
theorem repairedCondition2_iff (G : SimpleGraph V) (E_r : Set (Sym2 V)) (k : ℕ) :
    RepairedCondition2 G E_r k ↔ Nat.card V - 1 - k ≤ blueForestSize G E_r :=
  Iff.rfl

/-- On a finite nonempty vertex set, `RepairedCondition2 G E_r k` is equivalent to `p_b - 1 ≤ k`. -/
theorem repairedCondition2_iff_blueComponentCount_pred_le [Finite V] [Nonempty V]
    (G : SimpleGraph V) (E_r : Set (Sym2 V)) (k : ℕ) :
    RepairedCondition2 G E_r k ↔ blueComponentCount G E_r - 1 ≤ k := by
  have hpos : 0 < Nat.card V := Nat.card_pos
  have hbpos : 0 < blueComponentCount G E_r := by
    have : Nonempty (blueGraph G E_r).ConnectedComponent :=
      ⟨(blueGraph G E_r).connectedComponentMk (Classical.arbitrary V)⟩
    exact Nat.card_pos
  have hqb := blueForestSize_add_blueComponentCount G E_r
  unfold RepairedCondition2
  omega

end ComponentQuantities

end Papers.arxiv_2401_07341
