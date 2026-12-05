module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José L. Ramírez, Diego Villamizar,
   "Counting Colored Tilings on Grids and Graphs", arXiv:2406.16415 (v1),
   https://arxiv.org/abs/2406.16415v1 (EPTCS 403, 2024, pp. 164–168,
   doi:10.4204/EPTCS.403.33). Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Colored Partitions of Graphs and Bivariate Generating Functions

This module formalizes the core definitions from Section 2 of José L. Ramírez and Diego
Villamizar, *Counting Colored Tilings on Grids and Graphs* (`arXiv:2406.16415v1`):

- Graph Cartesian products (`SimpleGraph.boxProd`), path graphs (`SimpleGraph.pathGraph`), and
  grid graphs `L_{m,n} = P_m □ P_n` (`Papers.arxiv_2406_16415.gridGraph`).
- Neighboring vertex subsets (`AreNeighborSets`) and $k$-colored partitions of a
  finite simple graph (`ColoredPartition`), where each part induces a connected
  subgraph, all vertices in a part share a color in `Fin k`, and neighboring parts have distinct
  colors.
- The canonical equivalence `Papers.arxiv_2406_16415.coloredPartitionEquivColoring` between
  `ColoredPartition G k` and arbitrary vertex colorings `V → Fin k`, sending a
  coloring `c` to the partition into connected components of the monochromatic subgraph
  `Papers.arxiv_2406_16415.monoSubgraph G c`, together with the cardinality identity
  `Papers.arxiv_2406_16415.ColoredPartition.size_eq_card_monoComponents`.
- The bivariate generating function $C_G^{(k)}(x, y) = \sum_{n \ge 1} x^n \sum_{T} y^{\rho(T)}$
  in `PowerSeries (Polynomial ℤ)` (`Papers.arxiv_2406_16415.coloredTilingGenFun`) and its grid
  specialization `Papers.arxiv_2406_16415.gridColoredTilingGenFun`.

## Main declarations

- `Papers.arxiv_2406_16415.gridGraph`: the $m \times n$ grid graph `pathGraph m □ pathGraph n`.
- `AreNeighborSets`: relation stating that two disjoint nonempty subsets have a
  joining edge in `G`.
- `Papers.arxiv_2406_16415.ColoredPartition`: a $k$-colored partition of a finite simple graph `G`.
- `monoSubgraph`: the monochromatic spanning subgraph of `G` determined by a vertex
  coloring `c : V → α`.
- `Papers.arxiv_2406_16415.coloredPartitionEquivColoring`: canonical equivalence between
  `Papers.arxiv_2406_16415.ColoredPartition G k` and `V → Fin k`.
- `coloredTilingCount`: the number of $k$-colored partitions of `G □ pathGraph n`
  with exactly `i` parts (`coloredTilingCount_zero_of_nonempty` when `1 ≤ n` and `V`
  is nonempty).
- `coloredTilingPoly`: the slice polynomial $\sum_T y^{\rho(T)}$ in `Polynomial ℤ`.
- `coloredTilingGenFun`: the bivariate generating function $C_G^{(k)}(x, y)$ in
  `PowerSeries (Polynomial ℤ)`.
- `gridColoredTilingGenFun`: the grid specialization $C_m^{(k)}(x, y)$, proved equal
  to `Papers.arxiv_2406_16415.coloredTilingGenFun (pathGraph m) k`.

## Source correspondence

- `example.tex` (`arXiv:2406.16415v1`), Section 2:
  - Grid graph $L_{m,n} = P_m \times P_n$: `Papers.arxiv_2406_16415.gridGraph`.
  - Neighboring subsets and $k$-colored partitions of $G$: `AreNeighborSets`,
    `Papers.arxiv_2406_16415.ColoredPartition`, `Papers.arxiv_2406_16415.ColoredPartition.size`.
  - Bivariate generating function $C_G^{(k)}(x, y)$ and equation `\label{genfunc1}` for
    $C_m^{(k)}(x, y) = C_{P_m}^{(k)}(x, y)$: `Papers.arxiv_2406_16415.coloredTilingGenFun`,
    `gridColoredTilingGenFun`, `gridColoredTilingGenFun_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2406_16415

open SimpleGraph

section GridAndNeighbors

/-- The $m \times n$ grid graph $L_{m,n} = P_m \mathbin{\square} P_n$ on `Fin m × Fin n`. -/
def gridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  pathGraph m □ pathGraph n

/-- Definitional unfolding of `SimpleGraph.gridGraph`. -/
lemma gridGraph_def (m n : ℕ) : gridGraph m n = pathGraph m □ pathGraph n := rfl

/-- Adjacency in `SimpleGraph.gridGraph` is adjacency in `pathGraph m □ pathGraph n`. -/
@[simp, grind =] lemma gridGraph_adj {m n : ℕ} {u v : Fin m × Fin n} :
    (gridGraph m n).Adj u v ↔
      ((pathGraph m).Adj u.1 v.1 ∧ u.2 = v.2) ∨ ((pathGraph n).Adj u.2 v.2 ∧ u.1 = v.1) :=
  boxProd_adj

/-- Two subsets `S₁, S₂` of the vertex set of `G` are *neighbors* if they are nonempty, disjoint,
and joined by at least one edge of `G`. -/
def AreNeighborSets {V : Type*} (G : SimpleGraph V) (S₁ S₂ : Set V) : Prop :=
  S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧ ∃ v₁ ∈ S₁, ∃ v₂ ∈ S₂, G.Adj v₁ v₂

/-- Definitional unfolding of `Papers.arxiv_2406_16415.AreNeighborSets`. -/
lemma areNeighborSets_def {V : Type*} (G : SimpleGraph V) (S₁ S₂ : Set V) :
    AreNeighborSets G S₁ S₂ ↔
      S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧ ∃ v₁ ∈ S₁, ∃ v₂ ∈ S₂, G.Adj v₁ v₂ :=
  Iff.rfl

/-- `Papers.arxiv_2406_16415.AreNeighborSets` is symmetric in its two subset arguments. -/
lemma AreNeighborSets.symm {V : Type*} {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h : AreNeighborSets G S₁ S₂) : AreNeighborSets G S₂ S₁ := by
  obtain ⟨h₁, h₂, hdisj, v₁, hv₁, v₂, hv₂, hadj⟩ := h
  exact ⟨h₂, h₁, hdisj.symm, v₂, hv₂, v₁, hv₁, hadj.symm⟩

/-- No subset is a neighbor of itself. -/
lemma not_areNeighborSets_self {V : Type*} (G : SimpleGraph V) (S : Set V) :
    ¬AreNeighborSets G S S := by
  rintro ⟨⟨x, hx⟩, _, hdisj, _⟩
  exact Set.disjoint_left.mp hdisj hx hx

end GridAndNeighbors

section MonoSubgraph

variable {V α : Type*}

/-- The monochromatic spanning subgraph of `G` induced by a vertex coloring `c : V → α`, retaining
precisely those edges whose endpoints have the same color. -/
def monoSubgraph (G : SimpleGraph V) (c : V → α) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u = c v
  symm := ⟨fun _ _ ⟨h, hc⟩ ↦ ⟨h.symm, hc.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩

/-- Definitional unfolding of `Papers.arxiv_2406_16415.monoSubgraph`. -/
lemma monoSubgraph_def (G : SimpleGraph V) (c : V → α) :
    monoSubgraph G c =
      { Adj := fun u v ↦ G.Adj u v ∧ c u = c v
        symm := ⟨fun _ _ ⟨h, hc⟩ ↦ ⟨h.symm, hc.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩ } := rfl

/-- Adjacency in `Papers.arxiv_2406_16415.monoSubgraph` means adjacency in `G` with equal colors. -/
@[simp, grind =] lemma monoSubgraph_adj {G : SimpleGraph V} {c : V → α} {u v : V} :
    (monoSubgraph G c).Adj u v ↔ G.Adj u v ∧ c u = c v := Iff.rfl

/-- Every edge of `monoSubgraph G c` is an edge of `G`. -/
lemma monoSubgraph_le (G : SimpleGraph V) (c : V → α) : monoSubgraph G c ≤ G :=
  fun _ _ h ↦ h.1

/-- Reachable vertices in `monoSubgraph G c` have the same color. -/
lemma eq_of_monoSubgraph_reachable {G : SimpleGraph V} {c : V → α} {u v : V}
    (h : (monoSubgraph G c).Reachable u v) : c u = c v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | @cons a b d hab _ ih => exact hab.2.trans ih

/-- A walk in `G` whose support is monochromatic under `c` yields reachability in
`monoSubgraph G c`. -/
lemma monoSubgraph_reachable_of_walk {G : SimpleGraph V} {c : V → α} {u v : V}
    (w : G.Walk u v) (hw : ∀ x ∈ w.support, c x = c u) :
    (monoSubgraph G c).Reachable u v := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b d hab p ih =>
    have hcb : c b = c a := hw b (by simp)
    have hstep : (monoSubgraph G c).Adj a b := ⟨hab, hcb.symm⟩
    have hp : ∀ x ∈ p.support, c x = c b := fun x hx ↦ by
      rw [hcb]
      exact hw x (by simp [hx])
    exact hstep.reachable.trans (ih hp)

/-- The color of a connected component of `monoSubgraph G c`. -/
def monoComponentColor {G : SimpleGraph V} {c : V → α}
    (C : (monoSubgraph G c).ConnectedComponent) : α :=
  C.lift c (fun _ _ w _ ↦ eq_of_monoSubgraph_reachable ⟨w⟩)

/-- Evaluating `monoComponentColor` on the component of `v` returns `c v`. -/
@[simp, grind =] lemma monoComponentColor_mk {G : SimpleGraph V} {c : V → α} (v : V) :
    monoComponentColor ((monoSubgraph G c).connectedComponentMk v) = c v := rfl

end MonoSubgraph

section ColoredPartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A *$k$-colored partition* of a finite simple graph `G` is a partition of `V` into nonempty
parts `parts`, together with a color in `Fin k` for each part, such that every part induces a
connected subgraph of `G` and any two neighboring parts receive distinct colors. -/
@[ext]
structure ColoredPartition (G : SimpleGraph V) (k : ℕ) where
  /-- The underlying finite partition of the vertex set `V`. -/
  partition : Finpartition (Finset.univ : Finset V)
  /-- Color assignment on parts of the partition. -/
  partColor : {s : Finset V // s ∈ partition.parts} → Fin k
  /-- Each part induces a connected subgraph of `G`. -/
  connected : ∀ s ∈ partition.parts, (G.induce (s : Set V)).Connected
  /-- Any two neighboring parts receive different colors. -/
  proper : ∀ (s₁ : {s // s ∈ partition.parts}) (s₂ : {s // s ∈ partition.parts}),
    AreNeighborSets G (s₁.1 : Set V) (s₂.1 : Set V) → partColor s₁ ≠ partColor s₂

/-- The number of parts $\rho(T)$ in a $k$-colored partition $T$. -/
def ColoredPartition.size {G : SimpleGraph V} {k : ℕ} (T : ColoredPartition G k) : ℕ :=
  T.partition.parts.card

/-- Definitional unfolding of `Papers.arxiv_2406_16415.ColoredPartition.size`. -/
lemma ColoredPartition.size_def {G : SimpleGraph V} {k : ℕ} (T : ColoredPartition G k) :
    T.size = T.partition.parts.card := rfl

/-- The vertex coloring `V → Fin k` determined by a $k$-colored partition `T`: each vertex `v`
receives the color of its unique part in `T.partition`. -/
noncomputable def ColoredPartition.toColoring {G : SimpleGraph V} {k : ℕ}
    (T : ColoredPartition G k) (v : V) : Fin k :=
  T.partColor ⟨T.partition.part v, T.partition.part_mem.mpr (Finset.mem_univ v)⟩

/-- Definitional unfolding of `Papers.arxiv_2406_16415.ColoredPartition.toColoring`. -/
lemma ColoredPartition.toColoring_def {G : SimpleGraph V} {k : ℕ}
    (T : ColoredPartition G k) (v : V) :
    T.toColoring v =
      T.partColor ⟨T.partition.part v, T.partition.part_mem.mpr (Finset.mem_univ v)⟩ :=
  rfl

/-- Every vertex in a part `s ∈ T.partition.parts` receives the color `T.partColor ⟨s, hs⟩`. -/
lemma ColoredPartition.toColoring_eq_partColor {G : SimpleGraph V} {k : ℕ}
    (T : ColoredPartition G k) {s : Finset V} (hs : s ∈ T.partition.parts) {v : V} (hv : v ∈ s) :
    T.toColoring v = T.partColor ⟨s, hs⟩ := by
  have hpart : T.partition.part v = s := T.partition.part_eq_of_mem hs hv
  simp only [toColoring_def]
  congr 1
  exact Subtype.ext hpart

/-- If two vertices lie in the same part of `T`, they are reachable in
`monoSubgraph G T.toColoring`. -/
lemma ColoredPartition.monoSubgraph_reachable_of_mem_part {G : SimpleGraph V} {k : ℕ}
    (T : ColoredPartition G k) {s : Finset V} (hs : s ∈ T.partition.parts) {u v : V}
    (hu : u ∈ s) (hv : v ∈ s) :
    (monoSubgraph G T.toColoring).Reachable u v := by
  have hconn := T.connected s hs
  obtain ⟨w⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
  apply monoSubgraph_reachable_of_walk (w.map (Embedding.induce (s : Set V)).toHom)
  intro x hx
  rw [Walk.support_map] at hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  change T.toColoring y.1 = T.toColoring u
  rw [T.toColoring_eq_partColor hs y.2, T.toColoring_eq_partColor hs hu]

/-- Two vertices are reachable in `monoSubgraph G T.toColoring` if and only if they belong to the
same part of `T.partition`. -/
lemma ColoredPartition.monoSubgraph_reachable_iff_part_eq {G : SimpleGraph V} {k : ℕ}
    (T : ColoredPartition G k) {u v : V} :
    (monoSubgraph G T.toColoring).Reachable u v ↔ T.partition.part u = T.partition.part v := by
  constructor
  · intro h
    obtain ⟨w⟩ := h
    induction w with
    | nil => rfl
    | @cons a b d hab _ ih =>
      have hab_eq : T.partition.part a = T.partition.part b := by
        by_contra hne
        have ha_mem : T.partition.part a ∈ T.partition.parts :=
          T.partition.part_mem.mpr (Finset.mem_univ a)
        have hb_mem : T.partition.part b ∈ T.partition.parts :=
          T.partition.part_mem.mpr (Finset.mem_univ b)
        have hdisj : Disjoint (T.partition.part a : Set V) (T.partition.part b : Set V) := by
          rw [Finset.disjoint_coe]
          exact T.partition.disjoint ha_mem hb_mem hne
        have hnb : AreNeighborSets G (T.partition.part a : Set V) (T.partition.part b : Set V) :=
          ⟨⟨a, T.partition.mem_part (Finset.mem_univ a)⟩,
           ⟨b, T.partition.mem_part (Finset.mem_univ b)⟩,
           hdisj, a, T.partition.mem_part (Finset.mem_univ a),
           b, T.partition.mem_part (Finset.mem_univ b), hab.1⟩
        exact T.proper ⟨_, ha_mem⟩ ⟨_, hb_mem⟩ hnb hab.2
      exact hab_eq.trans ih
  · intro h
    have hu : u ∈ T.partition.part u := T.partition.mem_part (Finset.mem_univ u)
    have hv : v ∈ T.partition.part u := h ▸ T.partition.mem_part (Finset.mem_univ v)
    exact T.monoSubgraph_reachable_of_mem_part (T.partition.part_mem.mpr (Finset.mem_univ u)) hu hv

/-- Construct a $k$-colored partition of `G` from any vertex coloring `c : V → Fin k` by taking
the connected components of the monochromatic subgraph `monoSubgraph G c`. -/
noncomputable def ColoredPartition.ofColoring (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) :
    ColoredPartition G k := by
  classical
  let P : Finpartition (Finset.univ : Finset V) :=
    Finpartition.ofSetoid (monoSubgraph G c).reachableSetoid
  have hmem_part : ∀ s ∈ P.parts, ∃ v : V, s = P.part v := by
    intro s hs
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hs
    exact ⟨v, (P.part_eq_of_mem hs hv).symm⟩
  have hrel_part : ∀ {v w : V}, w ∈ P.part v ↔ (monoSubgraph G c).Reachable v w := by
    intro v w
    exact Finpartition.mem_part_ofSetoid_iff_rel
  have hcol_const : ∀ s ∈ P.parts, ∀ u ∈ s, ∀ v ∈ s, c u = c v := by
    intro s hs u hu v hv
    obtain ⟨w, rfl⟩ := hmem_part s hs
    exact eq_of_monoSubgraph_reachable ((hrel_part.mp hu).symm.trans (hrel_part.mp hv))
  refine
    { partition := P
      partColor := fun s ↦ c (P.nonempty_of_mem_parts s.2).choose
      connected := ?_
      proper := ?_ }
  · intro s hs
    obtain ⟨v₀, rfl⟩ := hmem_part s hs
    have hv₀ : v₀ ∈ P.part v₀ := hrel_part.mpr (Reachable.refl v₀)
    have : Nonempty (P.part v₀ : Set V) := ⟨⟨v₀, hv₀⟩⟩
    refine ⟨?_⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    have hu' : (monoSubgraph G c).Reachable v₀ u := hrel_part.mp hu
    have hv' : (monoSubgraph G c).Reachable v₀ v := hrel_part.mp hv
    obtain ⟨w⟩ := hu'.symm.trans hv'
    have hsub : ∀ x ∈ w.support, x ∈ P.part v₀ := by
      intro x hx
      exact hrel_part.mpr (hu'.trans (w.takeUntil x hx).reachable)
    have hlift : ∀ {a b : V} (p : (monoSubgraph G c).Walk a b),
        (ha : a ∈ P.part v₀) → (hb : b ∈ P.part v₀) →
        (∀ x ∈ p.support, x ∈ P.part v₀) →
        (G.induce (P.part v₀ : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b p
      induction p with
      | nil => intro ha hb _; exact Reachable.refl _
      | @cons x y z hxy q ih =>
        intro hx hz hsupp
        have hy : y ∈ P.part v₀ := hsupp y (by simp)
        have hstep : (G.induce (P.part v₀ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy.1
        exact hstep.reachable.trans (ih hy hz fun t ht ↦ hsupp t (by simp [ht]))
    exact hlift w hu hv hsub
  · intro s₁ s₂ hnb hcol
    obtain ⟨_, _, hdisj, v₁, hv₁, v₂, hv₂, hadj⟩ := hnb
    have hv₁' : v₁ ∈ s₁.1 := hv₁
    have hv₂' : v₂ ∈ s₂.1 := hv₂
    have hc₁ : c v₁ = c (P.nonempty_of_mem_parts s₁.2).choose :=
      hcol_const s₁.1 s₁.2 v₁ hv₁' _ (P.nonempty_of_mem_parts s₁.2).choose_spec
    have hc₂ : c v₂ = c (P.nonempty_of_mem_parts s₂.2).choose :=
      hcol_const s₂.1 s₂.2 v₂ hv₂' _ (P.nonempty_of_mem_parts s₂.2).choose_spec
    have hcv : c v₁ = c v₂ := hc₁.trans (hcol.trans hc₂.symm)
    have hreach : (monoSubgraph G c).Reachable v₁ v₂ :=
      (show (monoSubgraph G c).Adj v₁ v₂ from ⟨hadj, hcv⟩).reachable
    obtain ⟨w₁, hw₁⟩ := hmem_part s₁.1 s₁.2
    have hv₂_in_s₁ : v₂ ∈ s₁.1 := by
      rw [hw₁] at hv₁' ⊢
      exact hrel_part.mpr ((hrel_part.mp hv₁').trans hreach)
    exact Set.disjoint_left.mp hdisj hv₂_in_s₁ hv₂

/-- Converting a coloring `c` to a $k$-colored partition and back recovers `c`. -/
@[simp, grind =] lemma ColoredPartition.toColoring_ofColoring (G : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) : (ColoredPartition.ofColoring G c).toColoring = c := by
  classical
  funext v
  simp only [toColoring_def, ofColoring]
  set P := Finpartition.ofSetoid (monoSubgraph G c).reachableSetoid
  have hpart_mem : P.part v ∈ P.parts := P.part_mem.mpr (Finset.mem_univ v)
  have hch_mem : (P.nonempty_of_mem_parts hpart_mem).choose ∈ P.part v :=
    (P.nonempty_of_mem_parts hpart_mem).choose_spec
  have hreach : (monoSubgraph G c).Reachable v (P.nonempty_of_mem_parts hpart_mem).choose :=
    Finpartition.mem_part_ofSetoid_iff_rel.mp hch_mem
  exact (eq_of_monoSubgraph_reachable hreach).symm

/-- Converting a $k$-colored partition `T` to a coloring and back recovers `T`. -/
@[simp, grind =] lemma ColoredPartition.ofColoring_toColoring {G : SimpleGraph V} {k : ℕ}
    (T : ColoredPartition G k) : ColoredPartition.ofColoring G T.toColoring = T := by
  classical
  set P' := Finpartition.ofSetoid (monoSubgraph G T.toColoring).reachableSetoid
  have hpart_v : ∀ v : V, P'.part v = T.partition.part v := by
    intro v
    ext w
    rw [Finpartition.mem_part_ofSetoid_iff_rel]
    change (monoSubgraph G T.toColoring).Reachable v w ↔ w ∈ T.partition.part v
    rw [T.monoSubgraph_reachable_iff_part_eq]
    constructor
    · intro h; rw [h]; exact T.partition.mem_part (Finset.mem_univ w)
    · intro h
      exact (T.partition.part_eq_of_mem (T.partition.part_mem.mpr (Finset.mem_univ v)) h).symm
  have hpart_eq : (ColoredPartition.ofColoring G T.toColoring).partition = T.partition := by
    ext s
    change s ∈ P'.parts ↔ s ∈ T.partition.parts
    constructor
    · intro hs
      obtain ⟨v, hv⟩ := P'.nonempty_of_mem_parts hs
      have hsv : s = P'.part v := (P'.part_eq_of_mem hs hv).symm
      rw [hsv, hpart_v v]
      exact T.partition.part_mem.mpr (Finset.mem_univ v)
    · intro hs
      obtain ⟨v, hv⟩ := T.partition.nonempty_of_mem_parts hs
      have hsv : s = T.partition.part v := (T.partition.part_eq_of_mem hs hv).symm
      rw [hsv, ← hpart_v v]
      exact P'.part_mem.mpr (Finset.mem_univ v)
  have hfun_heq :
      HEq (ColoredPartition.ofColoring G T.toColoring).partColor T.partColor := by
    have hparts_eq : (ColoredPartition.ofColoring G T.toColoring).partition.parts =
        T.partition.parts := congrArg Finpartition.parts hpart_eq
    refine Function.hfunext (by rw [hparts_eq]) ?_
    rintro ⟨s, hs₁⟩ ⟨s', hs₂⟩ heq
    have hss' : s = s' := by
      have hcast :
          ∀ {A B : Finset (Finset V)} (hAB : A = B) {a : {x // x ∈ A}} {b : {x // x ∈ B}},
            HEq a b → a.1 = b.1 := by
        intro A B hAB
        subst hAB
        intro a b hab
        exact congrArg Subtype.val (eq_of_heq hab)
      exact hcast hparts_eq heq
    subst hss'
    apply heq_of_eq
    change T.toColoring _ = T.partColor ⟨s, hs₂⟩
    have hch : ((ColoredPartition.ofColoring G T.toColoring).partition.nonempty_of_mem_parts
        hs₁).choose ∈ s :=
      ((ColoredPartition.ofColoring G T.toColoring).partition.nonempty_of_mem_parts
        hs₁).choose_spec
    exact T.toColoring_eq_partColor hs₂ hch
  exact ColoredPartition.ext hpart_eq hfun_heq

/-- Canonical equivalence between $k$-colored partitions of `G` and vertex colorings `V → Fin k`.
-/
noncomputable def coloredPartitionEquivColoring (G : SimpleGraph V) (k : ℕ) :
    ColoredPartition G k ≃ (V → Fin k) where
  toFun := ColoredPartition.toColoring
  invFun := ColoredPartition.ofColoring G
  left_inv := ColoredPartition.ofColoring_toColoring
  right_inv := ColoredPartition.toColoring_ofColoring G

/-- Applying `Papers.arxiv_2406_16415.coloredPartitionEquivColoring` gives `toColoring`. -/
@[simp, grind =] lemma coloredPartitionEquivColoring_apply (G : SimpleGraph V) (k : ℕ)
    (T : ColoredPartition G k) : coloredPartitionEquivColoring G k T = T.toColoring := rfl

/-- Applying the inverse of `coloredPartitionEquivColoring` gives `ofColoring`. -/
@[simp, grind =] lemma coloredPartitionEquivColoring_symm_apply (G : SimpleGraph V) (k : ℕ)
    (c : V → Fin k) :
    (coloredPartitionEquivColoring G k).symm c = ColoredPartition.ofColoring G c := rfl

/-- The type of $k$-colored partitions of a finite graph is finite. -/
noncomputable instance instFintypeColoredPartition (G : SimpleGraph V) (k : ℕ) :
    Fintype (ColoredPartition G k) :=
  Fintype.ofEquiv (V → Fin k) (coloredPartitionEquivColoring G k).symm

/-- The total number of $k$-colored partitions of a finite graph `G` is $k^{|V|}$. -/
theorem card_coloredPartition (G : SimpleGraph V) (k : ℕ) :
    Fintype.card (ColoredPartition G k) = k ^ Fintype.card V := by
  rw [Fintype.card_congr (coloredPartitionEquivColoring G k), Fintype.card_fun, Fintype.card_fin]

/-- The size of the $k$-colored partition associated to a vertex coloring `c : V → Fin k` equals
the number of connected components of the monochromatic subgraph `monoSubgraph G c`. -/
theorem coloredPartition_ofColoring_size (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) :
    (ColoredPartition.ofColoring G c).size = Nat.card (monoSubgraph G c).ConnectedComponent := by
  classical
  simp only [ColoredPartition.size_def, ColoredPartition.ofColoring]
  set r := (monoSubgraph G c).reachableSetoid
  set P := Finpartition.ofSetoid r
  have : Fintype (monoSubgraph G c).ConnectedComponent := Fintype.ofFinite _
  have hpart_eq_iff : ∀ u v : V, P.part u = P.part v ↔ r.r u v := by
    intro u v
    constructor
    · intro h
      have hv : v ∈ P.part u := h ▸ P.mem_part (Finset.mem_univ v)
      exact Finpartition.mem_part_ofSetoid_iff_rel.mp hv
    · intro h
      ext w
      rw [Finpartition.mem_part_ofSetoid_iff_rel, Finpartition.mem_part_ofSetoid_iff_rel]
      exact ⟨fun huw ↦ r.trans (r.symm h) huw, fun hvw ↦ r.trans h hvw⟩
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij
    (fun s hs ↦ (monoSubgraph G c).connectedComponentMk (P.nonempty_of_mem_parts hs).choose)
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro s₁ hs₁ s₂ hs₂ hq
    have h₁ : s₁ = P.part (P.nonempty_of_mem_parts hs₁).choose :=
      (P.part_eq_of_mem hs₁ (P.nonempty_of_mem_parts hs₁).choose_spec).symm
    have h₂ : s₂ = P.part (P.nonempty_of_mem_parts hs₂).choose :=
      (P.part_eq_of_mem hs₂ (P.nonempty_of_mem_parts hs₂).choose_spec).symm
    rw [h₁, h₂, hpart_eq_iff]
    exact ConnectedComponent.exact hq
  · intro q _
    induction q using ConnectedComponent.ind with
    | h v =>
      refine ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v), ?_⟩
      apply ConnectedComponent.sound
      have hch :
          (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ v))).choose ∈ P.part v :=
        (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ v))).choose_spec
      exact (Finpartition.mem_part_ofSetoid_iff_rel.mp hch).symm

/-- The size $\rho(T)$ of any $k$-colored partition $T$ equals the number of connected components
of the monochromatic subgraph `monoSubgraph G T.toColoring`. -/
theorem ColoredPartition.size_eq_card_monoComponents {G : SimpleGraph V} {k : ℕ}
    (T : ColoredPartition G k) :
    T.size = Nat.card (monoSubgraph G T.toColoring).ConnectedComponent := by
  have h := coloredPartition_ofColoring_size G T.toColoring
  rwa [ColoredPartition.ofColoring_toColoring] at h

end ColoredPartition

section GeneratingFunctions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of $k$-colored partitions of $G \mathbin{\square} P_n$ with exactly `i` parts. -/
noncomputable def coloredTilingCount (G : SimpleGraph V) (k n i : ℕ) : ℕ :=
  Fintype.card {T : ColoredPartition (G □ pathGraph n) k // T.size = i}

/-- Definitional unfolding of `Papers.arxiv_2406_16415.coloredTilingCount`. -/
lemma coloredTilingCount_def (G : SimpleGraph V) (k n i : ℕ) :
    coloredTilingCount G k n i =
      Fintype.card {T : ColoredPartition (G □ pathGraph n) k // T.size = i} := rfl

/-- The slice polynomial $\sum_{T \in \mathcal{T}_n^{(k)}(G)} y^{\rho(T)}$ in `Polynomial ℤ`,
encoding the distribution of partition sizes on $G \mathbin{\square} P_n$. -/
noncomputable def coloredTilingPoly (G : SimpleGraph V) (k n : ℕ) : Polynomial ℤ :=
  ∑ T : ColoredPartition (G □ pathGraph n) k, Polynomial.X ^ T.size

/-- Definitional unfolding of `Papers.arxiv_2406_16415.coloredTilingPoly`. -/
lemma coloredTilingPoly_def (G : SimpleGraph V) (k n : ℕ) :
    coloredTilingPoly G k n = ∑ T : ColoredPartition (G □ pathGraph n) k, Polynomial.X ^ T.size :=
  rfl

/-- Alternative expression for `coloredTilingPoly` as a sum over vertex colorings
weighted by $y^{c(G \square P_n, f)}$. -/
theorem coloredTilingPoly_eq_sum_colorings (G : SimpleGraph V) (k n : ℕ) :
    coloredTilingPoly G k n =
      ∑ c : (V × Fin n) → Fin k,
        Polynomial.X ^ Nat.card (monoSubgraph (G □ pathGraph n) c).ConnectedComponent := by
  rw [coloredTilingPoly_def]
  refine Fintype.sum_equiv (coloredPartitionEquivColoring (G □ pathGraph n) k) _ _ ?_
  intro T
  rw [coloredPartitionEquivColoring_apply, T.size_eq_card_monoComponents]

/-- The coefficient of $y^i$ in `Papers.arxiv_2406_16415.coloredTilingPoly G k n` is
`Papers.arxiv_2406_16415.coloredTilingCount G k n i`. -/
theorem coeff_coloredTilingPoly (G : SimpleGraph V) (k n i : ℕ) :
    (coloredTilingPoly G k n).coeff i = (coloredTilingCount G k n i : ℤ) := by
  classical
  rw [coloredTilingPoly_def]
  change (Polynomial.lcoeff ℤ i) (∑ T : ColoredPartition (G □ pathGraph n) k,
      Polynomial.X ^ T.size) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole, coloredTilingCount_def, Fintype.card_subtype]
  congr 2
  ext T
  simp [eq_comm]

/-- Evaluating `Papers.arxiv_2406_16415.coloredTilingPoly G k n` at $y = 1$ gives $k^{n |V|}$. -/
theorem coloredTilingPoly_eval_one (G : SimpleGraph V) (k n : ℕ) :
    (coloredTilingPoly G k n).eval 1 = (k : ℤ) ^ (Fintype.card V * n) := by
  rw [coloredTilingPoly_def]
  change (Polynomial.evalRingHom (1 : ℤ))
    (∑ T : ColoredPartition (G □ pathGraph n) k, Polynomial.X ^ T.size) = _
  rw [map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_coloredPartition,
    Fintype.card_prod, Fintype.card_fin]
  push_cast
  rfl

/-- Every $k$-colored partition of `G □ pathGraph n` has positive size when `V` is nonempty and
$n \ge 1$. -/
lemma ColoredPartition.size_pos_of_nonempty {G : SimpleGraph V} [Nonempty V] {k n : ℕ}
    (hn : 1 ≤ n) (T : ColoredPartition (G □ pathGraph n) k) : 0 < T.size := by
  rw [ColoredPartition.size_def, Finset.card_pos]
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨_, T.partition.part_mem.mpr (Finset.mem_univ (v, ⟨0, hn⟩))⟩

/-- No $k$-colored partition of `G □ pathGraph n` has size $0$ when `V` is nonempty and
$n \ge 1$. -/
theorem coloredTilingCount_zero_of_nonempty (G : SimpleGraph V) [Nonempty V] (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) : coloredTilingCount G k n 0 = 0 := by
  rw [coloredTilingCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun T ↦ Nat.ne_of_gt (T.1.size_pos_of_nonempty hn) T.2⟩

/-- The constant coefficient in $y$ of `SimpleGraph.coloredTilingPoly G k n` is $0$ when `V` is
nonempty and $n \ge 1$. -/
theorem coeff_zero_coloredTilingPoly_of_nonempty (G : SimpleGraph V) [Nonempty V] (k : ℕ)
    {n : ℕ} (hn : 1 ≤ n) : (coloredTilingPoly G k n).coeff 0 = 0 := by
  rw [coeff_coloredTilingPoly, coloredTilingCount_zero_of_nonempty G k hn, Nat.cast_zero]

/-- The bivariate generating function
$C_G^{(k)}(x, y) = \sum_{n \ge 1} x^n \sum_{T \in \mathcal{T}_n^{(k)}(G)} y^{\rho(T)}$
in `PowerSeries (Polynomial ℤ)`, with zero constant term in $x$. -/
noncomputable def coloredTilingGenFun (G : SimpleGraph V) (k : ℕ) :
    PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else coloredTilingPoly G k n

/-- Definitional unfolding of `SimpleGraph.coloredTilingGenFun`. -/
lemma coloredTilingGenFun_def (G : SimpleGraph V) (k : ℕ) :
    coloredTilingGenFun G k = PowerSeries.mk fun n ↦ if n = 0 then 0 else coloredTilingPoly G k n :=
  rfl

/-- The constant term in $x$ of `SimpleGraph.coloredTilingGenFun` is $0$. -/
@[simp, grind =] lemma coeff_zero_coloredTilingGenFun (G : SimpleGraph V) (k : ℕ) :
    PowerSeries.coeff 0 (coloredTilingGenFun G k) = 0 := by
  simp [coloredTilingGenFun_def]

/-- For $n \ge 1$, the coefficient of $x^n$ in `SimpleGraph.coloredTilingGenFun G k` is
`SimpleGraph.coloredTilingPoly G k n`. -/
@[simp, grind =] lemma coeff_succ_coloredTilingGenFun (G : SimpleGraph V) (k n : ℕ) :
    PowerSeries.coeff (n + 1) (coloredTilingGenFun G k) = coloredTilingPoly G k (n + 1) := by
  simp [coloredTilingGenFun_def]

/-- For $n \ne 0$, the coefficient of $x^n$ in `SimpleGraph.coloredTilingGenFun G k` is
`SimpleGraph.coloredTilingPoly G k n`. -/
lemma coeff_coloredTilingGenFun_of_ne_zero (G : SimpleGraph V) (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n (coloredTilingGenFun G k) = coloredTilingPoly G k n := by
  simp [coloredTilingGenFun_def, hn]

/-- The grid bivariate generating function $C_m^{(k)}(x, y)$ for $k$-colored tilings of $m \times n$
grids $L_{m,n} = P_m \mathbin{\square} P_n$. -/
noncomputable def gridColoredTilingGenFun (m k : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else ∑ T : ColoredPartition (gridGraph m n) k, Polynomial.X ^ T.size

/-- Definitional unfolding of `Papers.arxiv_2406_16415.gridColoredTilingGenFun`. -/
lemma gridColoredTilingGenFun_def (m k : ℕ) :
    gridColoredTilingGenFun m k = PowerSeries.mk fun n ↦
      if n = 0 then 0 else ∑ T : ColoredPartition (gridGraph m n) k, Polynomial.X ^ T.size :=
  rfl

/-- The grid generating function $C_m^{(k)}(x, y)$ equals $C_{P_m}^{(k)}(x, y)$. -/
theorem gridColoredTilingGenFun_eq (m k : ℕ) :
    gridColoredTilingGenFun m k = coloredTilingGenFun (pathGraph m) k := by
  rfl

end GeneratingFunctions

end Papers.arxiv_2406_16415
