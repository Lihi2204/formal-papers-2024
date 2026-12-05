module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Manoussakis, "New results for the
   detection of bicliques", arXiv:2412.11234, https://arxiv.org/abs/2412.11234. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "New results for the detection of bicliques" (`arXiv:2412.11234`)

This module formalizes the graph-theoretic notations and definitions from Section 4
(`main.tex`, `arXiv:2412.11234`) on Mathlib's `SimpleGraph`:

## Main definitions

* `Papers.arxiv_2412_11234.IsNonInducedBicliquePair` and
  `Papers.arxiv_2412_11234.IsNonInducedBiclique`: non-induced bicliques `{X, Y}` with nonempty
  parts `X`, `Y` such that every vertex in `X` is adjacent to every vertex in `Y`.
* `Papers.arxiv_2412_11234.IsMaximalNonInducedBiclique`: inclusion-maximal non-induced
  bicliques (Section 4.2).
* `Papers.arxiv_2412_11234.IsInducedBiclique`,
  `Papers.arxiv_2412_11234.IsMaximalInducedBiclique`, and
  `Papers.arxiv_2412_11234.IsMaximumInducedBiclique`: induced, maximal induced, and maximum
  induced bicliques (Section 4.3).
* `Papers.arxiv_2412_11234.suffixVerts`, `Papers.arxiv_2412_11234.suffixNeighbors`,
  and `Papers.arxiv_2412_11234.suffixDist`: the suffix vertex sets `V_i`, open neighborhoods
  `N_i(v)`, and distance-`k` suffix neighborhoods `N_i^k(v)` (Section 4.1).
* `Papers.arxiv_2412_11234.subVerts` / `Papers.arxiv_2412_11234.inducedGi`:
  Definition 2 (`\label{graph}`, `main.tex:112-115`), the induced subgraphs `G_i`.
* `Papers.arxiv_2412_11234.subVertsPair` / `Papers.arxiv_2412_11234.inducedGik`:
  Definition 3 (`main.tex:117-119`), the induced subgraphs `G_{i,k}`.

## Main results

* `Papers.arxiv_2412_11234.dist_eq_two_iff`: exact characterization of graph distance `2`.
* `Papers.arxiv_2412_11234.isMaximumInducedBiclique_iff_maximal`: equivalence between largest
  induced bicliques and largest maximal induced bicliques.
* `Papers.arxiv_2412_11234.card_subVerts_le`: `|V(G_i)| ≤ Δ(G)^2 + 1`.
* `Papers.arxiv_2412_11234.card_subVertsPair_le`: sharp bound `|V(G_{i,k})| ≤ 2 * Δ(G)`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2412_11234

universe u

section Bicliques

variable {V : Type u}

/-- An ordered pair `(X, Y)` of nonempty finite vertex sets is a non-induced biclique of `G`
if every vertex in `X` is adjacent to every vertex in `Y`. -/
def IsNonInducedBicliquePair (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ G.IsCompleteBetween (X : Set V) (Y : Set V)

/-- Characterization of `IsNonInducedBicliquePair`. -/
theorem isNonInducedBicliquePair_iff {G : SimpleGraph V} {X Y : Finset V} :
    IsNonInducedBicliquePair G X Y ↔
      X.Nonempty ∧ Y.Nonempty ∧ G.IsCompleteBetween (X : Set V) (Y : Set V) :=
  Iff.rfl

/-- The left part of a non-induced biclique pair is nonempty. -/
theorem IsNonInducedBicliquePair.left_nonempty {G : SimpleGraph V} {X Y : Finset V}
    (h : IsNonInducedBicliquePair G X Y) : X.Nonempty :=
  h.1

/-- The right part of a non-induced biclique pair is nonempty. -/
theorem IsNonInducedBicliquePair.right_nonempty {G : SimpleGraph V} {X Y : Finset V}
    (h : IsNonInducedBicliquePair G X Y) : Y.Nonempty :=
  h.2.1

/-- Every vertex in `X` is adjacent to every vertex in `Y`. -/
theorem IsNonInducedBicliquePair.complete {G : SimpleGraph V} {X Y : Finset V}
    (h : IsNonInducedBicliquePair G X Y) : G.IsCompleteBetween (X : Set V) (Y : Set V) :=
  h.2.2

/-- Symmetry of `IsNonInducedBicliquePair`. -/
theorem IsNonInducedBicliquePair.symm {G : SimpleGraph V} {X Y : Finset V}
    (h : IsNonInducedBicliquePair G X Y) : IsNonInducedBicliquePair G Y X :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- The two parts of a non-induced biclique are disjoint. -/
theorem IsNonInducedBicliquePair.disjoint {G : SimpleGraph V} {X Y : Finset V}
    (h : IsNonInducedBicliquePair G X Y) : Disjoint X Y :=
  Finset.disjoint_coe.mp h.2.2.disjoint

/-- The two parts of a non-induced biclique are distinct. -/
theorem IsNonInducedBicliquePair.ne {G : SimpleGraph V} {X Y : Finset V}
    (h : IsNonInducedBicliquePair G X Y) : X ≠ Y := by
  intro heq
  obtain ⟨x, hx⟩ := h.1
  exact Finset.disjoint_left.mp h.disjoint hx (heq ▸ hx)

/-- An unordered pair `{X, Y}` of vertex sets is a non-induced biclique of `G` when `X` and `Y`
are nonempty and complete to each other in `G`. -/
def IsNonInducedBiclique (G : SimpleGraph V) : Sym2 (Finset V) → Prop :=
  Sym2.lift ⟨fun X Y ↦ IsNonInducedBicliquePair G X Y,
    fun _ _ ↦ propext ⟨IsNonInducedBicliquePair.symm, IsNonInducedBicliquePair.symm⟩⟩

/-- Characterization of `IsNonInducedBiclique` on an unordered pair `s(X, Y)`. -/
theorem isNonInducedBiclique_mk_iff {G : SimpleGraph V} {X Y : Finset V} :
    IsNonInducedBiclique G s(X, Y) ↔ IsNonInducedBicliquePair G X Y :=
  Iff.rfl

/-- An ordered non-induced biclique `(X, Y)` is maximal if no strictly larger non-induced
biclique pair contains `(X, Y)` componentwise. -/
def IsMaximalNonInducedBicliquePair (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  IsNonInducedBicliquePair G X Y ∧
    (∀ X' Y' : Finset V, IsNonInducedBicliquePair G X' Y' →
      X ⊆ X' → Y ⊆ Y' → X' = X ∧ Y' = Y)

/-- Characterization of `IsMaximalNonInducedBicliquePair` by inclusion maximality. -/
theorem isMaximalNonInducedBicliquePair_iff_inclusion {G : SimpleGraph V} {X Y : Finset V} :
    IsMaximalNonInducedBicliquePair G X Y ↔
      IsNonInducedBicliquePair G X Y ∧
        (∀ X' Y' : Finset V, IsNonInducedBicliquePair G X' Y' →
          X ⊆ X' → Y ⊆ Y' → X' = X ∧ Y' = Y) :=
  Iff.rfl

/-- Underlying non-induced biclique pair of a maximal one. -/
theorem IsMaximalNonInducedBicliquePair.isNonInduced {G : SimpleGraph V} {X Y : Finset V}
    (h : IsMaximalNonInducedBicliquePair G X Y) : IsNonInducedBicliquePair G X Y :=
  h.1

/-- Symmetry of `IsMaximalNonInducedBicliquePair`. -/
theorem IsMaximalNonInducedBicliquePair.symm {G : SimpleGraph V} {X Y : Finset V}
    (h : IsMaximalNonInducedBicliquePair G X Y) : IsMaximalNonInducedBicliquePair G Y X :=
  ⟨h.1.symm, fun X' Y' h' hY hX ↦ (h.2 Y' X' h'.symm hX hY).symm⟩

/-- Pointwise neighborhood characterization of maximal non-induced biclique pairs. -/
theorem isMaximalNonInducedBicliquePair_iff {G : SimpleGraph V} {X Y : Finset V} :
    IsMaximalNonInducedBicliquePair G X Y ↔
      IsNonInducedBicliquePair G X Y ∧
        (∀ u : V, (∀ y ∈ Y, G.Adj u y) → u ∈ X) ∧
        (∀ v : V, (∀ x ∈ X, G.Adj x v) → v ∈ Y) := by
  classical
  constructor
  · intro ⟨hXY, hmax⟩
    refine ⟨hXY, ?_, ?_⟩
    · intro u hu
      have h' : IsNonInducedBicliquePair G (insert u X) Y := by
        refine ⟨Finset.insert_nonempty u X, hXY.2.1, fun a ha b hb ↦ ?_⟩
        rw [Finset.coe_insert, Set.mem_insert_iff] at ha
        rcases ha with rfl | ha
        · exact hu b hb
        · exact hXY.2.2 ha hb
      have heq := (hmax (insert u X) Y h' (Finset.subset_insert u X) Subset.rfl).1
      rw [← heq]
      exact Finset.mem_insert_self u X
    · intro v hv
      have h' : IsNonInducedBicliquePair G X (insert v Y) := by
        refine ⟨hXY.1, Finset.insert_nonempty v Y, fun a ha b hb ↦ ?_⟩
        rw [Finset.coe_insert, Set.mem_insert_iff] at hb
        rcases hb with rfl | hb
        · exact hv a ha
        · exact hXY.2.2 ha hb
      have heq := (hmax X (insert v Y) h' Subset.rfl (Finset.subset_insert v Y)).2
      rw [← heq]
      exact Finset.mem_insert_self v Y
  · intro ⟨hXY, hXmax, hYmax⟩
    refine ⟨hXY, fun X' Y' h' hXX' hYY' ↦ ⟨Finset.Subset.antisymm ?_ hXX',
      Finset.Subset.antisymm ?_ hYY'⟩⟩
    · intro u hu
      exact hXmax u fun y hy ↦ h'.2.2 hu (hYY' hy)
    · intro v hv
      exact hYmax v fun x hx ↦ h'.2.2 (hXX' hx) hv

/-- An unordered pair `{X, Y}` is a maximal non-induced biclique of `G`. -/
def IsMaximalNonInducedBiclique (G : SimpleGraph V) : Sym2 (Finset V) → Prop :=
  Sym2.lift ⟨fun X Y ↦ IsMaximalNonInducedBicliquePair G X Y,
    fun _ _ ↦ propext ⟨IsMaximalNonInducedBicliquePair.symm,
      IsMaximalNonInducedBicliquePair.symm⟩⟩

/-- Characterization of `IsMaximalNonInducedBiclique` on an unordered pair `s(X, Y)`. -/
theorem isMaximalNonInducedBiclique_mk_iff {G : SimpleGraph V} {X Y : Finset V} :
    IsMaximalNonInducedBiclique G s(X, Y) ↔ IsMaximalNonInducedBicliquePair G X Y :=
  Iff.rfl

/-- A vertex set `B` forms an induced biclique of `G` (an induced complete bipartite subgraph
with both parts nonempty) if `B = X ∪ Y` for nonempty independent sets `X`, `Y` with all edges
between `X` and `Y`. -/
def IsInducedBiclique (G : SimpleGraph V) (B : Finset V) : Prop :=
  ∃ X Y : Finset V, X.Nonempty ∧ Y.Nonempty ∧ (B : Set V) = (X : Set V) ∪ (Y : Set V) ∧
    G.IsIndepSet (X : Set V) ∧ G.IsIndepSet (Y : Set V) ∧
    G.IsCompleteBetween (X : Set V) (Y : Set V)

/-- Characterization of `IsInducedBiclique`. -/
theorem isInducedBiclique_iff {G : SimpleGraph V} {B : Finset V} :
    IsInducedBiclique G B ↔
      ∃ X Y : Finset V, X.Nonempty ∧ Y.Nonempty ∧ (B : Set V) = (X : Set V) ∪ (Y : Set V) ∧
        G.IsIndepSet (X : Set V) ∧ G.IsIndepSet (Y : Set V) ∧
        G.IsCompleteBetween (X : Set V) (Y : Set V) :=
  Iff.rfl

/-- Every induced biclique has at least `2` vertices. -/
theorem IsInducedBiclique.two_le_card {G : SimpleGraph V} {B : Finset V}
    (hB : IsInducedBiclique G B) : 2 ≤ B.card := by
  classical
  obtain ⟨X, Y, hX, hY, hBXY, _, _, hcomp⟩ := hB
  have hBeq : B = X ∪ Y := Finset.coe_injective (by simpa [Finset.coe_union] using hBXY)
  have hdisj : Disjoint X Y := Finset.disjoint_coe.mp hcomp.disjoint
  rw [hBeq, Finset.card_union_of_disjoint hdisj]
  exact Nat.add_le_add hX.card_pos hY.card_pos

/-- Every induced biclique is nonempty. -/
theorem IsInducedBiclique.nonempty {G : SimpleGraph V} {B : Finset V}
    (hB : IsInducedBiclique G B) : B.Nonempty :=
  Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) hB.two_le_card)

/-- Every induced biclique witnesses an edge of `G`. -/
theorem IsInducedBiclique.exists_adj {G : SimpleGraph V} {B : Finset V}
    (hB : IsInducedBiclique G B) : ∃ u ∈ B, ∃ v ∈ B, G.Adj u v := by
  obtain ⟨X, Y, ⟨x, hx⟩, ⟨y, hy⟩, hBXY, _, _, hcomp⟩ := hB
  have hxB : x ∈ B := by
    have : x ∈ (B : Set V) := by rw [hBXY]; exact Or.inl hx
    exact Finset.mem_coe.mp this
  have hyB : y ∈ B := by
    have : y ∈ (B : Set V) := by rw [hBXY]; exact Or.inr hy
    exact Finset.mem_coe.mp this
  exact ⟨x, hxB, y, hyB, hcomp hx hy⟩

/-- Every edge `{u, v}` spans a `2`-vertex induced biclique. -/
theorem isInducedBiclique_pair_of_adj [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : IsInducedBiclique G {u, v} := by
  refine ⟨{u}, {v}, Finset.singleton_nonempty u, Finset.singleton_nonempty v,
    by ext x; simp [or_comm], ?_, ?_, ?_⟩
  · simp [SimpleGraph.isIndepSet_iff]
  · simp [SimpleGraph.isIndepSet_iff]
  · intro a ha b hb
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    subst ha; subst hb; exact huv

/-- In a bipartite graph, any non-induced biclique `(X, Y)` has independent parts, so `X ∪ Y`
is an induced biclique (Section 2, `main.tex:63`). -/
theorem IsNonInducedBicliquePair.isInducedBiclique_of_isBipartite [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (hbip : G.IsBipartite)
    (hXY : IsNonInducedBicliquePair G X Y) : IsInducedBiclique G (X ∪ Y) := by
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  obtain ⟨x₀, hx₀⟩ := hXY.1
  obtain ⟨y₀, hy₀⟩ := hXY.2.1
  have hxy₀ : G.Adj x₀ y₀ := hXY.2.2 hx₀ hy₀
  have hmem := hst.mem_of_adj hxy₀
  have hindep_of_sub : ∀ {A : Finset V} {S : Set V}, (A : Set V) ⊆ S →
      (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → G.IsIndepSet (A : Set V) := by
    intro A S hAS hno u hu v hv _
    exact hno u (hAS hu) v (hAS hv)
  have hno_s : ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v := fun u hu v hv hadj ↦
    Set.disjoint_left.mp hst.disjoint hv (hst.mem_of_mem_adj hu hadj)
  have hno_t : ∀ u ∈ t, ∀ v ∈ t, ¬ G.Adj u v := fun u hu v hv hadj ↦
    Set.disjoint_right.mp hst.disjoint hu (hst.mem_of_mem_adj' hv hadj)
  rcases hmem with ⟨hx₀s, hy₀t⟩ | ⟨hx₀t, hy₀s⟩
  · refine ⟨X, Y, hXY.1, hXY.2.1, Finset.coe_union X Y, ?_, ?_, hXY.2.2⟩
    · exact hindep_of_sub (fun x hx ↦ hst.mem_of_mem_adj' hy₀t (hXY.2.2 hx hy₀)) hno_s
    · exact hindep_of_sub (fun y hy ↦ hst.mem_of_mem_adj hx₀s (hXY.2.2 hx₀ hy)) hno_t
  · refine ⟨X, Y, hXY.1, hXY.2.1, Finset.coe_union X Y, ?_, ?_, hXY.2.2⟩
    · exact hindep_of_sub (fun x hx ↦ hst.mem_of_mem_adj hy₀s (hXY.2.2 hx hy₀).symm) hno_t
    · exact hindep_of_sub (fun y hy ↦ hst.mem_of_mem_adj' hx₀t (hXY.2.2 hx₀ hy).symm) hno_s

/-- In a triangle-free graph, every non-induced biclique `(X, Y)` is automatically an induced
biclique on `X ∪ Y`. -/
theorem IsNonInducedBicliquePair.isInducedBiclique_of_cliqueFree_three [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (htf : G.CliqueFree 3)
    (hXY : IsNonInducedBicliquePair G X Y) : IsInducedBiclique G (X ∪ Y) := by
  refine ⟨X, Y, hXY.1, hXY.2.1, Finset.coe_union X Y, ?_, ?_, hXY.2.2⟩
  · intro u hu v hv huv hadj
    obtain ⟨y, hy⟩ := hXY.2.1
    have hcl : G.IsNClique 3 {u, v, y} := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact hadj
        · exact hXY.2.2 hu hy
        · exact hadj.symm
        · exact (hab rfl).elim
        · exact hXY.2.2 hv hy
        · exact (hXY.2.2 hu hy).symm
        · exact (hXY.2.2 hv hy).symm
        · exact (hab rfl).elim
      · have huy : u ≠ y := (hXY.2.2 hu hy).ne
        have hvy : v ≠ y := (hXY.2.2 hv hy).ne
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hvy
        · simp [huv, huy]
    exact htf {u, v, y} hcl
  · intro u hu v hv huv hadj
    obtain ⟨x, hx⟩ := hXY.1
    have hcl : G.IsNClique 3 {u, v, x} := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact hadj
        · exact (hXY.2.2 hx hu).symm
        · exact hadj.symm
        · exact (hab rfl).elim
        · exact (hXY.2.2 hx hv).symm
        · exact hXY.2.2 hx hu
        · exact hXY.2.2 hx hv
        · exact (hab rfl).elim
      · have hux : u ≠ x := (hXY.2.2 hx hu).ne'
        have hvx : v ≠ x := (hXY.2.2 hx hv).ne'
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hvx
        · simp [huv, hux]
    exact htf {u, v, x} hcl

/-- An induced biclique `B` is maximal if no strictly larger induced biclique contains `B`. -/
def IsMaximalInducedBiclique (G : SimpleGraph V) (B : Finset V) : Prop :=
  IsInducedBiclique G B ∧ ∀ B' : Finset V, IsInducedBiclique G B' → B ⊆ B' → B' = B

/-- Characterization of `IsMaximalInducedBiclique`. -/
theorem isMaximalInducedBiclique_iff {G : SimpleGraph V} {B : Finset V} :
    IsMaximalInducedBiclique G B ↔
      IsInducedBiclique G B ∧ ∀ B' : Finset V, IsInducedBiclique G B' → B ⊆ B' → B' = B :=
  Iff.rfl

/-- Underlying induced biclique of a maximal induced biclique. -/
theorem IsMaximalInducedBiclique.isInduced {G : SimpleGraph V} {B : Finset V}
    (hB : IsMaximalInducedBiclique G B) : IsInducedBiclique G B :=
  hB.1

/-- Inclusion maximality of a maximal induced biclique. -/
theorem IsMaximalInducedBiclique.eq_of_subset {G : SimpleGraph V} {B B' : Finset V}
    (hB : IsMaximalInducedBiclique G B) (hB' : IsInducedBiclique G B') (hsub : B ⊆ B') :
    B' = B :=
  hB.2 B' hB' hsub

/-- An induced biclique `B` is maximum if it has maximum vertex cardinality among all induced
bicliques of `G`. -/
def IsMaximumInducedBiclique (G : SimpleGraph V) (B : Finset V) : Prop :=
  IsInducedBiclique G B ∧ ∀ B' : Finset V, IsInducedBiclique G B' → B'.card ≤ B.card

/-- Characterization of `IsMaximumInducedBiclique`. -/
theorem isMaximumInducedBiclique_iff {G : SimpleGraph V} {B : Finset V} :
    IsMaximumInducedBiclique G B ↔
      IsInducedBiclique G B ∧ ∀ B' : Finset V, IsInducedBiclique G B' → B'.card ≤ B.card :=
  Iff.rfl

/-- Underlying induced biclique of a maximum induced biclique. -/
theorem IsMaximumInducedBiclique.isInduced {G : SimpleGraph V} {B : Finset V}
    (hB : IsMaximumInducedBiclique G B) : IsInducedBiclique G B :=
  hB.1

/-- Cardinality maximality of a maximum induced biclique. -/
theorem IsMaximumInducedBiclique.card_le {G : SimpleGraph V} {B B' : Finset V}
    (hB : IsMaximumInducedBiclique G B) (hB' : IsInducedBiclique G B') : B'.card ≤ B.card :=
  hB.2 B' hB'

/-- Every maximum induced biclique is maximal. -/
theorem IsMaximumInducedBiclique.isMaximal {G : SimpleGraph V} {B : Finset V}
    (hB : IsMaximumInducedBiclique G B) : IsMaximalInducedBiclique G B :=
  ⟨hB.1, fun B' hB' hsub ↦ (Finset.eq_of_subset_of_card_le hsub (hB.2 B' hB')).symm⟩

/-- On a finite vertex type, every induced biclique is contained in a maximal induced biclique. -/
theorem IsInducedBiclique.exists_maximal_superset [Finite V] {G : SimpleGraph V} {B : Finset V}
    (hB : IsInducedBiclique G B) :
    ∃ M : Finset V, B ⊆ M ∧ IsMaximalInducedBiclique G M := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let P : Finset V → Prop := fun S ↦ B ⊆ S ∧ IsInducedBiclique G S
  have hne : (Finset.univ.filter P).Nonempty := ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ B,
    Subset.rfl, hB⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card hne
  obtain ⟨_, hBM, hMbic⟩ := Finset.mem_filter.mp hMmem
  refine ⟨M, hBM, hMbic, fun B' hB' hMB' ↦ (Finset.eq_of_subset_of_card_le hMB' ?_).symm⟩
  exact hMmax B' (Finset.mem_filter.mpr ⟨Finset.mem_univ B', hBM.trans hMB', hB'⟩)

/-- Section 4.3 (`main.tex:108`): on a finite graph, a maximum induced biclique is equivalently
a largest maximal induced biclique. -/
theorem isMaximumInducedBiclique_iff_maximal [Finite V] {G : SimpleGraph V} {B : Finset V} :
    IsMaximumInducedBiclique G B ↔
      IsMaximalInducedBiclique G B ∧
        ∀ B' : Finset V, IsMaximalInducedBiclique G B' → B'.card ≤ B.card := by
  constructor
  · intro hB
    exact ⟨hB.isMaximal, fun B' hB' ↦ hB.2 B' hB'.1⟩
  · intro ⟨hBmax, hBlarge⟩
    refine ⟨hBmax.1, fun B' hB' ↦ ?_⟩
    obtain ⟨M, hB'M, hMmax⟩ := hB'.exists_maximal_superset
    exact (Finset.card_le_card hB'M).trans (hBlarge M hMmax)

/-- Any finite graph with at least one edge possesses a maximum induced biclique. -/
theorem exists_isMaximumInducedBiclique_of_exists_adj [Finite V] {G : SimpleGraph V}
    (hedge : ∃ u v : V, G.Adj u v) :
    ∃ B : Finset V, IsMaximumInducedBiclique G B := by
  have : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨u, v, huv⟩ := hedge
  have hne : (Finset.univ.filter (IsInducedBiclique G)).Nonempty :=
    ⟨{u, v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isInducedBiclique_pair_of_adj huv⟩⟩
  obtain ⟨B, hBmem, hBmax⟩ :=
    Finset.exists_max_image (Finset.univ.filter (IsInducedBiclique G)) Finset.card hne
  refine ⟨B, (Finset.mem_filter.mp hBmem).2, fun B' hB' ↦ ?_⟩
  exact hBmax B' (Finset.mem_filter.mpr ⟨Finset.mem_univ B', hB'⟩)

/-- An induced biclique of an induced subgraph `G.induce S` maps via `Subtype.val` to an induced
biclique of `G` contained in `S` of the same cardinality. -/
theorem IsInducedBiclique.map_subtype {G : SimpleGraph V} {S : Set V}
    {B : Finset S} (hB : IsInducedBiclique (G.induce S) B) :
    IsInducedBiclique G (B.map (Function.Embedding.subtype _)) := by
  obtain ⟨X, Y, hX, hY, hBXY, hXi, hYi, hcomp⟩ := hB
  refine ⟨X.map (Function.Embedding.subtype _), Y.map (Function.Embedding.subtype _),
    hX.map, hY.map, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.coe_map, hBXY, Set.image_union]
  · intro u hu v hv huv
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
      Finset.mem_coe] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    exact hXi hu' hv' (fun h ↦ huv (congrArg Subtype.val h))
  · intro u hu v hv huv
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
      Finset.mem_coe] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    exact hYi hu' hv' (fun h ↦ huv (congrArg Subtype.val h))
  · intro u hu v hv
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
      Finset.mem_coe] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    exact hcomp hu' hv'

/-- Conversely, an induced biclique `B` of `G` with `B ⊆ S` restricts to an induced biclique of
`G.induce S` of the same cardinality. -/
theorem IsInducedBiclique.subtype_of_subset [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {B : Finset V} (hB : IsInducedBiclique G B) (hBS : B ⊆ S) :
    IsInducedBiclique (G.induce (S : Set V)) (B.subtype (· ∈ S)) := by
  obtain ⟨X, Y, hX, hY, hBXY, hXi, hYi, hcomp⟩ := hB
  have hXS : X ⊆ S := by
    intro x hx
    have hxB : x ∈ B := Finset.mem_coe.mp (by rw [hBXY]; exact Or.inl hx)
    exact hBS hxB
  have hYS : Y ⊆ S := by
    intro y hy
    have hyB : y ∈ B := Finset.mem_coe.mp (by rw [hBXY]; exact Or.inr hy)
    exact hBS hyB
  refine ⟨X.subtype (· ∈ S), Y.subtype (· ∈ S), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hX
    exact ⟨⟨x, hXS hx⟩, Finset.mem_subtype.mpr hx⟩
  · obtain ⟨y, hy⟩ := hY
    exact ⟨⟨y, hYS hy⟩, Finset.mem_subtype.mpr hy⟩
  · ext ⟨v, hv⟩
    simp only [Finset.mem_coe, Finset.mem_subtype, Set.mem_union]
    have hmem : v ∈ (B : Set V) ↔ v ∈ (X : Set V) ∨ v ∈ (Y : Set V) := by
      rw [hBXY]; rfl
    exact hmem
  · intro u hu v hv huv
    exact hXi (Finset.mem_subtype.mp hu) (Finset.mem_subtype.mp hv) (fun h ↦ huv (Subtype.ext h))
  · intro u hu v hv huv
    exact hYi (Finset.mem_subtype.mp hu) (Finset.mem_subtype.mp hv) (fun h ↦ huv (Subtype.ext h))
  · intro u hu v hv
    exact hcomp (Finset.mem_subtype.mp hu) (Finset.mem_subtype.mp hv)

/-- Cardinality of `B.subtype (· ∈ S)` when `B ⊆ S`. -/
theorem card_subtype_of_subset [DecidableEq V] {S B : Finset V} (hBS : B ⊆ S) :
    (B.subtype (· ∈ S)).card = B.card := by
  have h : (B.subtype (· ∈ S)).map (Function.Embedding.subtype _) = B := by
    ext v
    simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hBS hv, hv⟩⟩
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ S)), h]

/-- If `B` is an induced biclique of `G` and `e : V ≃ W`, then `B.map e.toEmbedding` is an induced
biclique of `G.map e.toEmbedding`. -/
theorem IsInducedBiclique.map_equiv {W : Type*} {G : SimpleGraph V} {B : Finset V}
    (e : V ≃ W) (hB : IsInducedBiclique G B) :
    IsInducedBiclique (G.map e.toEmbedding) (B.map e.toEmbedding) := by
  obtain ⟨X, Y, hX, hY, hBXY, hXi, hYi, hcomp⟩ := hB
  refine ⟨X.map e.toEmbedding, Y.map e.toEmbedding, hX.map, hY.map, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.coe_map, hBXY, Set.image_union]
  · intro u hu v hv huv hadj
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    rw [SimpleGraph.map_adj] at hadj
    obtain ⟨a, b, hab, ha, hb⟩ := hadj
    have hau : a = u' := e.injective ha
    have hbv : b = v' := e.injective hb
    subst hau; subst hbv
    exact hXi hu' hv' (fun h ↦ huv (congrArg e h)) hab
  · intro u hu v hv huv hadj
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    rw [SimpleGraph.map_adj] at hadj
    obtain ⟨a, b, hab, ha, hb⟩ := hadj
    have hau : a = u' := e.injective ha
    have hbv : b = v' := e.injective hb
    subst hau; subst hbv
    exact hYi hu' hv' (fun h ↦ huv (congrArg e h)) hab
  · intro u hu v hv
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    rw [SimpleGraph.map_adj]
    exact ⟨u', v', hcomp hu' hv', rfl, rfl⟩

private lemma map_equiv_symm_eq {W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    (G.map e.toEmbedding).map e.symm.toEmbedding = G := by
  ext u v
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    rw [SimpleGraph.map_adj] at hab
    obtain ⟨c, d, hcd, rfl, rfl⟩ := hab
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at ha hb
    exact ha ▸ hb ▸ hcd
  · intro huv
    refine ⟨e u, e v, ?_, e.symm_apply_apply u, e.symm_apply_apply v⟩
    rw [SimpleGraph.map_adj]
    exact ⟨u, v, huv, rfl, rfl⟩

/-- Equivalence of `IsInducedBiclique` under graph relabelling `e : V ≃ W`. -/
theorem isInducedBiclique_map_equiv_iff {W : Type*} {G : SimpleGraph V} {B : Finset V}
    (e : V ≃ W) :
    IsInducedBiclique (G.map e.toEmbedding) (B.map e.toEmbedding) ↔ IsInducedBiclique G B := by
  constructor
  · intro h
    have h' := h.map_equiv e.symm
    have hB : (B.map e.toEmbedding).map e.symm.toEmbedding = B := by
      ext v
      simp
    rwa [map_equiv_symm_eq G e, hB] at h'
  · exact IsInducedBiclique.map_equiv e

/-- Equivalence of `IsMaximumInducedBiclique` under graph relabelling `e : V ≃ W`. -/
theorem isMaximumInducedBiclique_map_equiv_iff {W : Type*} {G : SimpleGraph V} {B : Finset V}
    (e : V ≃ W) :
    IsMaximumInducedBiclique (G.map e.toEmbedding) (B.map e.toEmbedding) ↔
      IsMaximumInducedBiclique G B := by
  constructor
  · intro ⟨hB, hmax⟩
    refine ⟨(isInducedBiclique_map_equiv_iff e).mp hB, fun B' hB' ↦ ?_⟩
    have hle := hmax (B'.map e.toEmbedding) (hB'.map_equiv e)
    simpa only [Finset.card_map] using hle
  · intro ⟨hB, hmax⟩
    refine ⟨hB.map_equiv e, fun B' hB' ↦ ?_⟩
    have hB'' : IsInducedBiclique G (B'.map e.symm.toEmbedding) := by
      have h' := hB'.map_equiv e.symm
      rwa [map_equiv_symm_eq G e] at h'
    have hle := hmax (B'.map e.symm.toEmbedding) hB''
    simpa only [Finset.card_map] using hle

end Bicliques

section DistanceAndSubgraphs

variable {V : Type u}

/-- Two vertices `v` and `w` are at graph distance `2` in `G` if and only if they are distinct,
non-adjacent, and share a common neighbor. -/
theorem dist_eq_two_iff {G : SimpleGraph V} {v w : V} :
    G.dist v w = 2 ↔ v ≠ w ∧ ¬ G.Adj v w ∧ ∃ u : V, G.Adj v u ∧ G.Adj u w := by
  constructor
  · intro hdist
    have hne : v ≠ w := by
      rintro rfl
      simp at hdist
    have hnadj : ¬ G.Adj v w := by
      intro hadj
      have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      omega
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_dist_ne_zero (by omega : G.dist v w ≠ 0)
    rw [hdist] at hp
    match p with
    | .nil => simp at hp
    | .cons h₁ (.cons h₂ .nil) =>
      exact ⟨hne, hnadj, _, h₁, h₂⟩
    | .cons _ (.cons _ (.cons _ _)) => simp at hp
  · rintro ⟨hne, hnadj, u, hvu, huw⟩
    let hwalk : G.Walk v w := .cons hvu (.cons huw .nil)
    have hle : G.dist v w ≤ 2 := SimpleGraph.dist_le hwalk
    have hgt : 1 < G.dist v w :=
      SimpleGraph.Reachable.one_lt_dist_of_ne_of_not_adj ⟨hwalk⟩ hne hnadj
    omega

variable [Fintype V]

/-- Section 4.1 (`main.tex:76`): given an ordering `σ : V ≃ Fin n`, `suffixVerts σ i` is the set
`V_i = {v_i, v_{i+1}, ..., v_n}` of vertices with rank at least `i`. -/
def suffixVerts {n : ℕ} (σ : V ≃ Fin n) (i : Fin n) : Finset V :=
  Finset.univ.filter (fun w ↦ i ≤ σ w)

/-- Membership characterization for `suffixVerts`. -/
@[simp]
theorem mem_suffixVerts_iff {n : ℕ} {σ : V ≃ Fin n} {i : Fin n} {w : V} :
    w ∈ suffixVerts σ i ↔ i ≤ σ w := by
  simp [suffixVerts]

/-- The vertex `v_i = σ.symm i` belongs to `V_i`. -/
theorem self_mem_suffixVerts {n : ℕ} (σ : V ≃ Fin n) (i : Fin n) :
    σ.symm i ∈ suffixVerts σ i := by
  simp

/-- Section 4.1 (`main.tex:77`): `suffixNeighbors G σ i v` is `N_i(v) = V_i ∩ N(v)`. -/
def suffixNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) (i : Fin n) (v : V) : Finset V :=
  (suffixVerts σ i).filter (fun w ↦ G.Adj v w)

/-- Membership characterization for `suffixNeighbors`. -/
theorem mem_suffixNeighbors_iff {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    {σ : V ≃ Fin n} {i : Fin n} {v w : V} :
    w ∈ suffixNeighbors G σ i v ↔ i ≤ σ w ∧ G.Adj v w := by
  simp [suffixNeighbors]

/-- `N_i(v)` is contained in `N(v)`. -/
theorem suffixNeighbors_subset_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) (i : Fin n) (v : V) :
    suffixNeighbors G σ i v ⊆ G.neighborFinset v := by
  intro w hw
  rw [SimpleGraph.mem_neighborFinset]
  exact (mem_suffixNeighbors_iff.mp hw).2

/-- Section 4.1 (`main.tex:77`): `suffixDist G σ i k v` is `N_i^k(v) = V_i ∩ N^k(v)`, the set of
vertices in `V_i` at distance `k` from `v` in `G`. -/
noncomputable def suffixDist (G : SimpleGraph V) {n : ℕ}
    (σ : V ≃ Fin n) (i : Fin n) (k : ℕ) (v : V) : Finset V := by
  classical
  exact (suffixVerts σ i).filter (fun w ↦ G.dist v w = k)

/-- Membership characterization for `suffixDist`. -/
theorem mem_suffixDist_iff {G : SimpleGraph V} {n : ℕ}
    {σ : V ≃ Fin n} {i : Fin n} {k : ℕ} {v w : V} :
    w ∈ suffixDist G σ i k v ↔ i ≤ σ w ∧ G.dist v w = k := by
  classical
  simp [suffixDist]

/-- Section 4.1 (`main.tex:77`): `N_i^1(v) = N_i(v)`. -/
theorem suffixDist_one_eq_suffixNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) (i : Fin n) (v : V) :
    suffixDist G σ i 1 v = suffixNeighbors G σ i v := by
  ext w
  rw [mem_suffixDist_iff, mem_suffixNeighbors_iff, SimpleGraph.dist_eq_one_iff_adj]

variable [DecidableEq V]

/-- Section 4.3, Definition 2 (`\label{graph}`, `main.tex:112-115`): vertex set of `G_i`,
namely `{v_i} ∪ N_i(v_i) ∪ N_i^2(v_i)`. -/
noncomputable def subVerts (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) (i : Fin n) : Finset V :=
  insert (σ.symm i) (suffixNeighbors G σ i (σ.symm i) ∪ suffixDist G σ i 2 (σ.symm i))

/-- Membership characterization for `subVerts`. -/
theorem mem_subVerts_iff {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    {σ : V ≃ Fin n} {i : Fin n} {w : V} :
    w ∈ subVerts G σ i ↔
      w = σ.symm i ∨ (i ≤ σ w ∧ G.Adj (σ.symm i) w) ∨ (i ≤ σ w ∧ G.dist (σ.symm i) w = 2) := by
  simp only [subVerts, Finset.mem_insert, Finset.mem_union, mem_suffixNeighbors_iff,
    mem_suffixDist_iff]

/-- Every vertex in `V(G_i)` lies in `V_i`. -/
theorem subVerts_subset_suffixVerts (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) (i : Fin n) :
    subVerts G σ i ⊆ suffixVerts σ i := by
  intro w hw
  rw [mem_suffixVerts_iff]
  rcases mem_subVerts_iff.mp hw with rfl | ⟨hi, _⟩ | ⟨hi, _⟩
  · simp
  · exact hi
  · exact hi

/-- The anchor vertex `v_i` always belongs to `V(G_i)`. -/
theorem self_mem_subVerts (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) (i : Fin n) :
    σ.symm i ∈ subVerts G σ i :=
  Finset.mem_insert_self _ _

/-- Section 4.3, Definition 2 (`\label{graph}`, `main.tex:112-115`): the induced subgraph `G_i`. -/
noncomputable abbrev inducedGi (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) (i : Fin n) : SimpleGraph (subVerts G σ i) :=
  G.induce (subVerts G σ i : Set V)

/-- Section 4.3, Definition 3 (`main.tex:117-119`): vertex set of `G_{i,k}` for `x ∈ N(v_i)`,
namely `{v_i} ∪ N_i(v_i) ∪ (N_i(x) ∩ N_i^2(v_i))`. -/
noncomputable def subVertsPair (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) (i : Fin n) (x : V) : Finset V :=
  insert (σ.symm i)
    (suffixNeighbors G σ i (σ.symm i) ∪
      (suffixNeighbors G σ i x ∩ suffixDist G σ i 2 (σ.symm i)))

/-- Membership characterization for `subVertsPair`. -/
theorem mem_subVertsPair_iff {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    {σ : V ≃ Fin n} {i : Fin n} {x w : V} :
    w ∈ subVertsPair G σ i x ↔
      w = σ.symm i ∨ (i ≤ σ w ∧ G.Adj (σ.symm i) w) ∨
        (i ≤ σ w ∧ G.Adj x w ∧ G.dist (σ.symm i) w = 2) := by
  simp only [subVertsPair, Finset.mem_insert, Finset.mem_union, Finset.mem_inter,
    mem_suffixNeighbors_iff, mem_suffixDist_iff]
  tauto

/-- `V(G_{i,x}) ⊆ V(G_i)`. -/
theorem subVertsPair_subset_subVerts (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) (i : Fin n) (x : V) :
    subVertsPair G σ i x ⊆ subVerts G σ i := by
  intro w hw
  rw [mem_subVerts_iff]
  rcases mem_subVertsPair_iff.mp hw with h | h | ⟨hi, _, hd⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hi, hd⟩)

/-- Section 4.3, Definition 3 (`main.tex:117-119`): the induced subgraph `G_{i,k}` for neighbor
`x ∈ N(v_i)`. -/
noncomputable abbrev inducedGik (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) (i : Fin n) (x : V) : SimpleGraph (subVertsPair G σ i x) :=
  G.induce (subVertsPair G σ i x : Set V)

/-- Order bound for `G_i`: `|V(G_i)| ≤ Δ(G)^2 + 1` (Section 4.3, `main.tex:233`). -/
theorem card_subVerts_le (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) (i : Fin n) :
    (subVerts G σ i).card ≤ G.maxDegree ^ 2 + 1 := by
  let v := σ.symm i
  have hsub2 : suffixDist G σ i 2 v ⊆
      (G.neighborFinset v).biUnion (fun u ↦ (G.neighborFinset u).erase v) := by
    intro w hw
    obtain ⟨_, hdist⟩ := mem_suffixDist_iff.mp hw
    obtain ⟨hne, _, u, hvu, huw⟩ := dist_eq_two_iff.mp hdist
    refine Finset.mem_biUnion.mpr ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr hvu, ?_⟩
    exact Finset.mem_erase.mpr ⟨hne.symm, (SimpleGraph.mem_neighborFinset G u w).mpr huw⟩
  have hcard2 : (suffixDist G σ i 2 v).card ≤ G.maxDegree * (G.maxDegree - 1) := by
    calc (suffixDist G σ i 2 v).card
        ≤ ((G.neighborFinset v).biUnion (fun u ↦ (G.neighborFinset u).erase v)).card :=
          Finset.card_le_card hsub2
      _ ≤ ∑ u ∈ G.neighborFinset v, ((G.neighborFinset u).erase v).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ G.neighborFinset v, (G.maxDegree - 1) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hvmem : v ∈ G.neighborFinset u :=
            (SimpleGraph.mem_neighborFinset G u v).mpr
              ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm
          rw [Finset.card_erase_of_mem hvmem, G.card_neighborFinset_eq_degree]
          exact Nat.sub_le_sub_right (G.degree_le_maxDegree u) 1
      _ = (G.neighborFinset v).card * (G.maxDegree - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ G.maxDegree * (G.maxDegree - 1) := by
          rw [G.card_neighborFinset_eq_degree]
          exact Nat.mul_le_mul_right _ (G.degree_le_maxDegree v)
  have hcard1 : (suffixNeighbors G σ i v).card ≤ G.maxDegree := by
    calc (suffixNeighbors G σ i v).card
        ≤ (G.neighborFinset v).card :=
          Finset.card_le_card (suffixNeighbors_subset_neighborFinset G σ i v)
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ ≤ G.maxDegree := G.degree_le_maxDegree v
  have htot : (subVerts G σ i).card ≤
      1 + (suffixNeighbors G σ i v).card + (suffixDist G σ i 2 v).card := by
    change (insert v (suffixNeighbors G σ i v ∪ suffixDist G σ i 2 v)).card ≤ _
    have h1 := Finset.card_insert_le v (suffixNeighbors G σ i v ∪ suffixDist G σ i 2 v)
    have h2 := Finset.card_union_le (suffixNeighbors G σ i v) (suffixDist G σ i 2 v)
    omega
  have halg : 1 + G.maxDegree + G.maxDegree * (G.maxDegree - 1) ≤ G.maxDegree ^ 2 + 1 := by
    cases hΔ : G.maxDegree with
    | zero => simp
    | succ d =>
      simp only [Nat.add_sub_cancel]
      nlinarith
  omega

/-- Sharp order bound for `G_{i,k}`: for any neighbor `x ∈ N(v_i)`,
`|V(G_{i,x})| ≤ 2 * Δ(G)` (sharp on `K_{Δ,Δ}`, where equality holds). -/
theorem card_subVertsPair_le (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) (i : Fin n) {x : V} (hx : G.Adj (σ.symm i) x) :
    (subVertsPair G σ i x).card ≤ 2 * G.maxDegree := by
  let v := σ.symm i
  have hcard1 : (suffixNeighbors G σ i v).card ≤ G.maxDegree := by
    calc (suffixNeighbors G σ i v).card
        ≤ (G.neighborFinset v).card :=
          Finset.card_le_card (suffixNeighbors_subset_neighborFinset G σ i v)
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ ≤ G.maxDegree := G.degree_le_maxDegree v
  have hsub2 : suffixNeighbors G σ i x ∩ suffixDist G σ i 2 v ⊆ (G.neighborFinset x).erase v := by
    intro w hw
    obtain ⟨hwN, hwD⟩ := Finset.mem_inter.mp hw
    have hne : w ≠ v := ((dist_eq_two_iff.mp (mem_suffixDist_iff.mp hwD).2).1).symm
    exact Finset.mem_erase.mpr ⟨hne, (SimpleGraph.mem_neighborFinset G x w).mpr
      (mem_suffixNeighbors_iff.mp hwN).2⟩
  have hvx : v ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x v).mpr hx.symm
  have hdeg_pos : 1 ≤ G.maxDegree := by
    have h1 : 1 ≤ (G.neighborFinset x).card := Finset.card_pos.mpr ⟨v, hvx⟩
    rw [G.card_neighborFinset_eq_degree] at h1
    exact h1.trans (G.degree_le_maxDegree x)
  have hcard2 : (suffixNeighbors G σ i x ∩ suffixDist G σ i 2 v).card ≤ G.maxDegree - 1 := by
    calc (suffixNeighbors G σ i x ∩ suffixDist G σ i 2 v).card
        ≤ ((G.neighborFinset x).erase v).card := Finset.card_le_card hsub2
      _ = (G.neighborFinset x).card - 1 := Finset.card_erase_of_mem hvx
      _ = G.degree x - 1 := by rw [G.card_neighborFinset_eq_degree]
      _ ≤ G.maxDegree - 1 := Nat.sub_le_sub_right (G.degree_le_maxDegree x) 1
  have htot : (subVertsPair G σ i x).card ≤
      1 + (suffixNeighbors G σ i v).card +
        (suffixNeighbors G σ i x ∩ suffixDist G σ i 2 v).card := by
    change (insert v (suffixNeighbors G σ i v ∪
      (suffixNeighbors G σ i x ∩ suffixDist G σ i 2 v))).card ≤ _
    have h1 := Finset.card_insert_le v
      (suffixNeighbors G σ i v ∪ (suffixNeighbors G σ i x ∩ suffixDist G σ i 2 v))
    have h2 := Finset.card_union_le (suffixNeighbors G σ i v)
      (suffixNeighbors G σ i x ∩ suffixDist G σ i 2 v)
    omega
  omega

end DistanceAndSubgraphs

end Papers.arxiv_2412_11234
