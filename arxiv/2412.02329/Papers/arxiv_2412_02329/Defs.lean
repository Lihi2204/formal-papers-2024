module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Azogagh, Zelma Aubin Birba, Josée
   Desharnais, Sébastien Gambs, Marc-Olivier Killijian, Nadia Tawbi, "GRAND : Graph
   Reconstruction from potential partial Adjacency and Neighborhood Data", arXiv:2412.02329,
   https://arxiv.org/abs/2412.02329. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.GeometricMean

/-!
# Core Definitions for GRAND Graph Reconstruction (`arXiv:2412.02329`)

This module formalizes the foundational objects of Section 2,
Section 3, and Section 4.1 of
Azogagh et al., *"GRAND : Graph Reconstruction from potential partial Adjacency and Neighborhood
Data"* (`arXiv:2412.02329`).

## Main definitions

* `Papers.arxiv_2412_02329.commonNeighborsMatrix`: the common neighbors matrix `G²` over `ℕ`,
  defined as `G.adjMatrix ℕ * G.adjMatrix ℕ`.
* `Papers.arxiv_2412_02329.commonNeighborGraph`: the simple graph on `V` whose edges connect
  distinct vertices sharing at least one common neighbor in `G` (`Γ²` in Table 1).
* `Papers.arxiv_2412_02329.EdgeStatus` and `Papers.arxiv_2412_02329.PartialGraph`: the
  three-valued partial reconstruction graph `G⋆` with entries `0` (`absent`), `1` (`present`), or
  `?` (`unknown`), symmetric and loopless.
* `Papers.arxiv_2412_02329.PartialGraph.Consistent` and `PartialGraph.Refines`: consistency of
  `G⋆` with a target graph `G` and monotone refinement of partial knowledge.
* `Papers.arxiv_2412_02329.IsReconstructionSolution`: Problem 1 — graphs
  whose common neighbors matrix equals `M` and which agree with known non-edges `E₀` and known
  edges `E₁`.
* `Papers.arxiv_2412_02329.AreCoSquare`: co-square equivalence (`G² = H²` without vertex
  relabeling).

## Main results

* `commonNeighborsMatrix_apply`: `G²(u, v) = |Γ(u) ∩ Γ(v)|`.
* `commonNeighborsMatrix_diag`: `G²(u, u) = |Γ(u)|`.
* `posSemidef_adjMatrix_sq` and `existsUnique_posSemidef_sqrt_adjMatrix_sq`: over `ℝ`, `G²` is
  symmetric positive semidefinite and admits a unique symmetric PSD square root (Section 3,
  Related Work).
* `adjMatrix_k2_not_posSemidef` and `psd_sqrt_path3_not_binary`: concrete witnesses that the
  target adjacency matrix `G` need not be PSD and that the unique PSD square root of `G²` need
  not be binary.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2412_02329

section CommonNeighborsMatrix

variable {V : Type*} [Fintype V]

/-- The common neighbors matrix `G²` of a finite simple graph `G`, defined as the square of its
`ℕ`-valued adjacency matrix. Its `(u, v)` entry counts the common neighbors `|Γ(u) ∩ Γ(v)|`. -/
@[expose] def commonNeighborsMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℕ :=
  G.adjMatrix ℕ * G.adjMatrix ℕ

/-- Over any semiring `R`, the `(u, v)` entry of `(G.adjMatrix R) * (G.adjMatrix R)` equals the
number of common neighbors of `u` and `v` cast into `R`. -/
theorem adjMatrix_mul_self_apply {R : Type*} [Semiring R] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (G.adjMatrix R * G.adjMatrix R) u v =
      ((G.neighborFinset u ∩ G.neighborFinset v).card : R) := by
  rw [SimpleGraph.adjMatrix_mul_apply]
  have hsum :
      ∑ w ∈ G.neighborFinset u, G.adjMatrix R w v =
        ∑ w ∈ G.neighborFinset u, if w ∈ G.neighborFinset v then (1 : R) else 0 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
  rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- Entrywise characterization of the common neighbors matrix:
`G²(u, v) = |Γ(u) ∩ Γ(v)|`. -/
theorem commonNeighborsMatrix_apply [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonNeighborsMatrix G u v = (G.neighborFinset u ∩ G.neighborFinset v).card := by
  simpa [commonNeighborsMatrix] using adjMatrix_mul_self_apply (R := ℕ) G u v

/-- The diagonal of `G²` gives the vertex degrees: `G²(u, u) = deg_G(u)`. -/
@[simp]
theorem commonNeighborsMatrix_diag (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    commonNeighborsMatrix G u u = G.degree u := by
  simpa [commonNeighborsMatrix] using SimpleGraph.adjMatrix_mul_self_apply_self (α := ℕ) G u

/-- The common neighbors matrix `G²` is symmetric. -/
theorem commonNeighborsMatrix_symm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonNeighborsMatrix G u v = commonNeighborsMatrix G v u := by
  classical
  rw [commonNeighborsMatrix_apply, commonNeighborsMatrix_apply, Finset.inter_comm]

/-- `commonNeighborsMatrix G` is symmetric as a matrix. -/
theorem isSymm_commonNeighborsMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (commonNeighborsMatrix G).IsSymm := by
  ext u v
  exact commonNeighborsMatrix_symm G v u

/-- Casting `commonNeighborsMatrix G` to any semiring `R` gives `G.adjMatrix R * G.adjMatrix R`. -/
theorem adjMatrix_mul_self_eq_map_commonNeighborsMatrix {R : Type*} [Semiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix R * G.adjMatrix R = (commonNeighborsMatrix G).map (Nat.cast : ℕ → R) := by
  classical
  ext u v
  rw [Matrix.map_apply, adjMatrix_mul_self_apply, commonNeighborsMatrix_apply]

/-- Over `ℝ`, the square of the adjacency matrix `A_G * A_G` is positive semidefinite
(Section 3, Related Work). -/
theorem posSemidef_adjMatrix_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ * G.adjMatrix ℝ).PosSemidef := by
  have hsymm : (G.adjMatrix ℝ)ᴴ = G.adjMatrix ℝ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact G.isSymm_adjMatrix
  simpa [hsymm] using Matrix.posSemidef_conjTranspose_mul_self (G.adjMatrix ℝ)

/-- Over `ℝ`, `G² = A_G * A_G` admits a unique symmetric positive semidefinite square root
(Section 3, Related Work, citing Horn & Johnson Theorem 7.2.6). -/
theorem existsUnique_posSemidef_sqrt_adjMatrix_sq
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃! S : Matrix V V ℝ, S.PosSemidef ∧ S * S = G.adjMatrix ℝ * G.adjMatrix ℝ := by
  classical
  have h1 : (1 : Matrix V V ℝ).PosDef := Matrix.PosDef.one
  have hsq : (G.adjMatrix ℝ * G.adjMatrix ℝ).PosSemidef := posSemidef_adjMatrix_sq G
  simpa [Matrix.mul_one] using h1.existsUnique_posSemidef_mul_mul hsq

end CommonNeighborsMatrix

section CommonNeighborGraph

variable {V : Type*}

/-- The simple graph induced by positive off-diagonal entries of `G²`: two distinct vertices are
adjacent in `commonNeighborGraph G` iff they share at least one common neighbor in `G`
(denoted `Γ²` in Table 1 and referenced in Proposition 6). -/
@[expose] def commonNeighborGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ w : V, G.Adj u w ∧ G.Adj w v
  symm := ⟨fun _ _ ⟨hne, w, huw, hwv⟩ ↦ ⟨hne.symm, w, hwv.symm, huw.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Characterization of adjacency in `commonNeighborGraph G`. -/
theorem commonNeighborGraph_adj_iff (G : SimpleGraph V) {u v : V} :
    (commonNeighborGraph G).Adj u v ↔ u ≠ v ∧ ∃ w : V, G.Adj u w ∧ G.Adj w v :=
  Iff.rfl

/-- For finite `V`, two vertices are adjacent in `commonNeighborGraph G` iff they are distinct and
`G²(u, v) > 0`. -/
theorem commonNeighborGraph_adj_iff_pos [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} :
    (commonNeighborGraph G).Adj u v ↔ u ≠ v ∧ 0 < commonNeighborsMatrix G u v := by
  classical
  rw [commonNeighborGraph_adj_iff, commonNeighborsMatrix_apply, Finset.card_pos]
  constructor
  · rintro ⟨hne, w, huw, hwv⟩
    exact ⟨hne, w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr huw,
      (G.mem_neighborFinset v w).mpr hwv.symm⟩⟩
  · rintro ⟨hne, w, hw⟩
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨hne, w, hw.1, hw.2.symm⟩

end CommonNeighborGraph

section PartialGraphDefs

/-- The three-valued label of a vertex pair in a partial reconstruction `G⋆`:
`absent` (`0`), `present` (`1`), or `unknown` (`?`). -/
inductive EdgeStatus : Type
  | absent
  | present
  | unknown
  deriving DecidableEq, Repr

/-- A partial reconstruction `G⋆` of a simple graph on vertex set `V` (Section 3, Figure 2):
a symmetric, loopless assignment of `EdgeStatus` (`0`, `1`, or `?`) to every pair of vertices. -/
@[ext] structure PartialGraph (V : Type*) where
  /-- Edge status assigned to the pair `(u, v)`. -/
  entry : V → V → EdgeStatus
  /-- Symmetry of the undirected partial adjacency matrix. -/
  symm : ∀ u v, entry u v = entry v u
  /-- Simple graphs have no self-loops, so diagonal entries are always `absent` (`0`). -/
  loopless : ∀ u, entry u u = .absent

namespace PartialGraph

variable {V : Type*}

/-- The known subgraph `G⋆₁` formed by edges labeled `present` (`1`) in `G⋆`. -/
@[expose] def knownGraph (Gstar : PartialGraph V) : SimpleGraph V where
  Adj u v := Gstar.entry u v = .present
  symm := ⟨fun u v h ↦ by rw [Gstar.symm, h]⟩
  loopless := ⟨fun u h ↦ by rw [Gstar.loopless] at h; cases h⟩

/-- Decidability of adjacency in `Gstar.knownGraph`. -/
instance instDecidableRelKnownGraphAdj (Gstar : PartialGraph V) :
    DecidableRel Gstar.knownGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (Gstar.entry u v = .present))

/-- Adjacency in `Gstar.knownGraph` holds iff the entry in `Gstar` is `EdgeStatus.present`. -/
theorem knownGraph_adj_iff (Gstar : PartialGraph V) (u v : V) :
    Gstar.knownGraph.Adj u v ↔ Gstar.entry u v = .present := Iff.rfl

/-- The known neighborhood `Γ⋆(u) = {v ∈ V | G⋆(u, v) = 1}`. -/
@[expose] def knownNeighbors [Fintype V] (Gstar : PartialGraph V) (u : V) : Finset V :=
  Finset.univ.filter fun v ↦ Gstar.entry u v = .present

/-- The set of vertices whose adjacency with `u` is currently unknown:
`{v ∈ V | G⋆(u, v) = ?}`. -/
@[expose] def unknownNeighbors [Fintype V] (Gstar : PartialGraph V) (u : V) : Finset V :=
  Finset.univ.filter fun v ↦ Gstar.entry u v = .unknown

/-- The set of vertices currently known to be non-adjacent to `u`:
`{v ∈ V | G⋆(u, v) = 0}`. -/
@[expose] def knownNonNeighbors [Fintype V] (Gstar : PartialGraph V) (u : V) : Finset V :=
  Finset.univ.filter fun v ↦ Gstar.entry u v = .absent

@[simp]
theorem mem_knownNeighbors [Fintype V] (Gstar : PartialGraph V) {u v : V} :
    v ∈ Gstar.knownNeighbors u ↔ Gstar.entry u v = .present := by
  simp [knownNeighbors]

@[simp]
theorem mem_unknownNeighbors [Fintype V] (Gstar : PartialGraph V) {u v : V} :
    v ∈ Gstar.unknownNeighbors u ↔ Gstar.entry u v = .unknown := by
  simp [unknownNeighbors]

@[simp]
theorem mem_knownNonNeighbors [Fintype V] (Gstar : PartialGraph V) {u v : V} :
    v ∈ Gstar.knownNonNeighbors u ↔ Gstar.entry u v = .absent := by
  simp [knownNonNeighbors]

/-- `knownNeighbors` and `unknownNeighbors` are disjoint. -/
theorem disjoint_knownNeighbors_unknownNeighbors [Fintype V]
    (Gstar : PartialGraph V) (u : V) :
    Disjoint (Gstar.knownNeighbors u) (Gstar.unknownNeighbors u) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_knownNeighbors] at hv₁
  rw [mem_unknownNeighbors] at hv₂
  rw [hv₁] at hv₂
  cases hv₂

/-- Consistency of a partial reconstruction `G⋆` with a true simple graph `G`:
every `present` entry is an edge of `G`, and every `absent` entry is a non-edge of `G`. -/
def Consistent (G : SimpleGraph V) (Gstar : PartialGraph V) : Prop :=
  (∀ u v, Gstar.entry u v = .present → G.Adj u v) ∧
  (∀ u v, Gstar.entry u v = .absent → ¬ G.Adj u v)

/-- Characterization of consistency of a partial reconstruction `G⋆` with `G`. -/
theorem consistent_iff (G : SimpleGraph V) (Gstar : PartialGraph V) :
    Gstar.Consistent G ↔
      (∀ u v, Gstar.entry u v = .present → G.Adj u v) ∧
      (∀ u v, Gstar.entry u v = .absent → ¬ G.Adj u v) :=
  Iff.rfl

/-- Under consistency, every `present` entry is an edge of `G`. -/
theorem Consistent.adj_of_present {G : SimpleGraph V} {Gstar : PartialGraph V}
    (h : Gstar.Consistent G) {u v : V} (hp : Gstar.entry u v = .present) : G.Adj u v :=
  h.1 u v hp

/-- Under consistency, every `absent` entry is a non-edge of `G`. -/
theorem Consistent.not_adj_of_absent {G : SimpleGraph V} {Gstar : PartialGraph V}
    (h : Gstar.Consistent G) {u v : V} (ha : Gstar.entry u v = .absent) : ¬ G.Adj u v :=
  h.2 u v ha

/-- Under consistency, `Γ⋆(u) ⊆ Γ(u)`. -/
theorem Consistent.knownNeighbors_subset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Gstar : PartialGraph V} (h : Gstar.Consistent G) (u : V) :
    Gstar.knownNeighbors u ⊆ G.neighborFinset u := by
  intro v hv
  rw [SimpleGraph.mem_neighborFinset]
  exact h.1 u v (mem_knownNeighbors Gstar |>.mp hv)

/-- Under consistency, every true neighbor of `u` is either known-present or unknown:
`Γ(u) ⊆ Γ⋆(u) ∪ U_?(u)`. -/
theorem Consistent.neighborFinset_subset_known_union_unknown [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (h : Gstar.Consistent G) (u : V) :
    G.neighborFinset u ⊆ Gstar.knownNeighbors u ∪ Gstar.unknownNeighbors u := by
  intro v hv
  rw [SimpleGraph.mem_neighborFinset] at hv
  rw [Finset.mem_union, mem_knownNeighbors, mem_unknownNeighbors]
  cases hst : Gstar.entry u v with
  | absent => exact absurd hv (h.2 u v hst)
  | present => exact Or.inl rfl
  | unknown => exact Or.inr rfl

/-- Under consistency, `|Γ⋆(u)| ≤ |Γ(u)|`. -/
theorem Consistent.card_knownNeighbors_le_degree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (h : Gstar.Consistent G) (u : V) :
    (Gstar.knownNeighbors u).card ≤ G.degree u := by
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using
    Finset.card_le_card (h.knownNeighbors_subset u)

/-- Under consistency, common known neighbors are a subset of true common neighbors. -/
theorem Consistent.commonKnownNeighbors_subset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (h : Gstar.Consistent G) (u v : V) :
    Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v ⊆
      G.neighborFinset u ∩ G.neighborFinset v :=
  Finset.inter_subset_inter (h.knownNeighbors_subset u) (h.knownNeighbors_subset v)

/-- Under consistency, `|Γ⋆(u) ∩ Γ⋆(v)| ≤ G²(u, v)`. -/
theorem Consistent.card_commonKnownNeighbors_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Gstar : PartialGraph V}
    (h : Gstar.Consistent G) (u v : V) :
    (Gstar.knownNeighbors u ∩ Gstar.knownNeighbors v).card ≤ commonNeighborsMatrix G u v := by
  rw [commonNeighborsMatrix_apply]
  exact Finset.card_le_card (h.commonKnownNeighbors_subset u v)

/-- Monotone refinement of partial reconstructions: `Gstar₁.Refines Gstar₂` means every entry
already decided (`0` or `1`) in `Gstar₁` keeps the same value in `Gstar₂`. -/
def Refines (Gstar₁ Gstar₂ : PartialGraph V) : Prop :=
  ∀ u v,
    (Gstar₁.entry u v = .present → Gstar₂.entry u v = .present) ∧
    (Gstar₁.entry u v = .absent → Gstar₂.entry u v = .absent)

/-- Under refinement, `present` entries are preserved. -/
theorem Refines.present_of_present {Gstar₁ Gstar₂ : PartialGraph V}
    (h : Gstar₁.Refines Gstar₂) {u v : V} (hp : Gstar₁.entry u v = .present) :
    Gstar₂.entry u v = .present :=
  (h u v).1 hp

/-- Under refinement, `absent` entries are preserved. -/
theorem Refines.absent_of_absent {Gstar₁ Gstar₂ : PartialGraph V}
    (h : Gstar₁.Refines Gstar₂) {u v : V} (ha : Gstar₁.entry u v = .absent) :
    Gstar₂.entry u v = .absent :=
  (h u v).2 ha

theorem Refines.refl (Gstar : PartialGraph V) : Gstar.Refines Gstar :=
  fun _ _ ↦ ⟨id, id⟩

theorem Refines.trans {Gstar₁ Gstar₂ Gstar₃ : PartialGraph V}
    (h₁₂ : Gstar₁.Refines Gstar₂) (h₂₃ : Gstar₂.Refines Gstar₃) :
    Gstar₁.Refines Gstar₃ :=
  fun u v ↦ ⟨fun h ↦ (h₂₃ u v).1 ((h₁₂ u v).1 h), fun h ↦ (h₂₃ u v).2 ((h₁₂ u v).2 h)⟩

theorem Refines.antisymm {Gstar₁ Gstar₂ : PartialGraph V}
    (h₁₂ : Gstar₁.Refines Gstar₂) (h₂₁ : Gstar₂.Refines Gstar₁) :
    Gstar₁ = Gstar₂ := by
  ext u v
  cases h₁ : Gstar₁.entry u v with
  | absent => exact ((h₁₂ u v).2 h₁).symm
  | present => exact ((h₁₂ u v).1 h₁).symm
  | unknown =>
    cases h₂ : Gstar₂.entry u v with
    | absent => exact absurd ((h₂₁ u v).2 h₂) (by rw [h₁]; decide)
    | present => exact absurd ((h₂₁ u v).1 h₂) (by rw [h₁]; decide)
    | unknown => rfl

/-- Total number of ordered pairs `(u, v)` currently labeled `unknown` (`?`) in `G⋆`. -/
@[expose] def unknownCount [Fintype V] (Gstar : PartialGraph V) : ℕ :=
  (Finset.univ.filter fun p : V × V ↦ Gstar.entry p.1 p.2 = .unknown).card

/-- Refinement never increases the number of unknown entries. -/
theorem Refines.unknownCount_le [Fintype V] {Gstar₁ Gstar₂ : PartialGraph V}
    (h : Gstar₁.Refines Gstar₂) : Gstar₂.unknownCount ≤ Gstar₁.unknownCount := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  cases h₁ : Gstar₁.entry p.1 p.2 with
  | absent => exact absurd ((h p.1 p.2).2 h₁) (by rw [hp]; decide)
  | present => exact absurd ((h p.1 p.2).1 h₁) (by rw [hp]; decide)
  | unknown => rfl

/-- Strict refinement strictly decreases the number of unknown entries. -/
theorem Refines.unknownCount_lt_of_ne [Fintype V] {Gstar₁ Gstar₂ : PartialGraph V}
    (h : Gstar₁.Refines Gstar₂) (hne : Gstar₁ ≠ Gstar₂) :
    Gstar₂.unknownCount < Gstar₁.unknownCount := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    cases h₁ : Gstar₁.entry p.1 p.2 with
    | absent => exact absurd ((h p.1 p.2).2 h₁) (by rw [hp]; decide)
    | present => exact absurd ((h p.1 p.2).1 h₁) (by rw [hp]; decide)
    | unknown => rfl
  · intro heq
    apply hne
    ext u v
    cases h₁ : Gstar₁.entry u v with
    | absent => exact ((h u v).2 h₁).symm
    | present => exact ((h u v).1 h₁).symm
    | unknown =>
      have hmem : (u, v) ∈ Finset.univ.filter fun p : V × V ↦ Gstar₁.entry p.1 p.2 = .unknown := by
        simp [h₁]
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem.symm

/-- A partial reconstruction `G⋆` is complete if no entry remains `unknown` (`?`). -/
def IsComplete (Gstar : PartialGraph V) : Prop :=
  ∀ u v, Gstar.entry u v ≠ .unknown

/-- Characterization of completeness of a partial reconstruction `G⋆`. -/
theorem isComplete_iff (Gstar : PartialGraph V) :
    Gstar.IsComplete ↔ ∀ u v, Gstar.entry u v ≠ .unknown :=
  Iff.rfl

/-- If a complete partial reconstruction `G⋆` is consistent with `G`, then its known graph
equals `G` exactly. -/
theorem Consistent.knownGraph_eq_of_isComplete {G : SimpleGraph V} {Gstar : PartialGraph V}
    (hcons : Gstar.Consistent G) (hcomp : Gstar.IsComplete) :
    Gstar.knownGraph = G := by
  ext u v
  constructor
  · exact hcons.1 u v
  · intro hadj
    cases hst : Gstar.entry u v with
    | present => exact hst
    | absent => exact absurd hadj (hcons.2 u v hst)
    | unknown => exact absurd hst (hcomp u v)

/-- Initialization of `G⋆` from prior knowledge `(E₀, E₁)` (Section 4.1, lines 425–430):
known edges `E₁` get `present`, known non-edges `E₀` and diagonal entries get `absent`, and all
remaining pairs get `unknown`. When `E₁` and `E₀` are disjoint (as required for consistency),
`E₁` takes precedence if ever overlapping. -/
@[expose] def init [DecidableEq V] (E₀ E₁ : SimpleGraph V)
    [DecidableRel E₀.Adj] [DecidableRel E₁.Adj] : PartialGraph V where
  entry u v :=
    if u = v then .absent
    else if E₁.Adj u v then .present
    else if E₀.Adj u v then .absent
    else .unknown
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp [huv, hvu, SimpleGraph.adj_comm]
  loopless u := by simp

/-- Initializing `G⋆` from sound prior knowledge (`E₁ ≤ G` and `Disjoint E₀ G`) yields a
consistent partial reconstruction. -/
theorem consistent_init [DecidableEq V] {G E₀ E₁ : SimpleGraph V}
    [DecidableRel E₀.Adj] [DecidableRel E₁.Adj]
    (h₁ : E₁ ≤ G) (h₀ : Disjoint E₀ G) :
    (init E₀ E₁).Consistent G := by
  constructor
  · intro u v h
    simp only [init] at h
    split_ifs at h with h1 h2 h3
    exact h₁ h2
  · intro u v h hadj
    simp only [init] at h
    split_ifs at h with h1 h2 h3
    · subst h1; exact G.loopless.irrefl u hadj
    · exact h₀.le_bot (show (E₀ ⊓ G).Adj u v from ⟨h3, hadj⟩)

/-- The real matrix representation of `G⋆` (`1` on known edges, `0` elsewhere), used on the known
entry set `E⋆` in `SpectralAttack` (Section 4.2). -/
@[expose] def toRealMatrix (Gstar : PartialGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if Gstar.entry u v = .present then 1 else 0

/-- The set of known entries `E⋆ = {(u, v) | G⋆(u, v) ∈ {0, 1}}` (Section 4.2, Algorithm 9). -/
@[expose] def knownEntries [Fintype V] (Gstar : PartialGraph V) : Finset (V × V) :=
  Finset.univ.filter fun p ↦ Gstar.entry p.1 p.2 ≠ .unknown

/-- Symmetric refinement update: given predicates `addPresent` and `addAbsent` on ordered pairs,
turns `unknown` entries into `present` (if `addPresent u v ∨ addPresent v u` with `u ≠ v`) or
`absent` (if `addAbsent u v ∨ addAbsent v u`), while preserving all previously known `0`/`1`
entries. -/
@[expose] def refineWith [DecidableEq V] (Gstar : PartialGraph V)
    (addPresent addAbsent : V → V → Bool) : PartialGraph V where
  entry u v :=
    match Gstar.entry u v with
    | .present => .present
    | .absent => .absent
    | .unknown =>
      if u = v then .absent
      else if addPresent u v || addPresent v u then .present
      else if addAbsent u v || addAbsent v u then .absent
      else .unknown
  symm u v := by
    rw [Gstar.symm u v]
    cases Gstar.entry v u with
    | present => rfl
    | absent => rfl
    | unknown =>
      by_cases huv : u = v
      · subst huv; simp
      · have hvu : v ≠ u := Ne.symm huv
        simp only [huv, hvu, ↓reduceIte, Bool.or_comm]
  loopless u := by simp [Gstar.loopless u]

/-- `refineWith` always produces a refinement of `Gstar`. -/
theorem refines_refineWith [DecidableEq V] (Gstar : PartialGraph V)
    (addPresent addAbsent : V → V → Bool) :
    Gstar.Refines (Gstar.refineWith addPresent addAbsent) := by
  intro u v
  constructor <;> intro h <;> simp [refineWith, h]

/-- On an `unknown` off-diagonal entry flagged by `addPresent`, `refineWith` sets the entry to
`present`. -/
theorem refineWith_entry_of_unknown_present [DecidableEq V] {Gstar : PartialGraph V}
    {addPresent addAbsent : V → V → Bool} {u v : V}
    (hunk : Gstar.entry u v = .unknown) (hne : u ≠ v)
    (hp : addPresent u v = true ∨ addPresent v u = true) :
    (Gstar.refineWith addPresent addAbsent).entry u v = .present := by
  simp only [refineWith, hunk, hne, ↓reduceIte]
  rcases hp with h | h <;> simp [h]

/-- On an `unknown` off-diagonal entry not flagged by `addPresent` and flagged by `addAbsent`,
`refineWith` sets the entry to `absent`. -/
theorem refineWith_entry_of_unknown_absent [DecidableEq V] {Gstar : PartialGraph V}
    {addPresent addAbsent : V → V → Bool} {u v : V}
    (hunk : Gstar.entry u v = .unknown) (hne : u ≠ v)
    (hnp : addPresent u v = false ∧ addPresent v u = false)
    (ha : addAbsent u v = true ∨ addAbsent v u = true) :
    (Gstar.refineWith addPresent addAbsent).entry u v = .absent := by
  simp only [refineWith, hunk, hne, hnp.1, hnp.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rcases ha with h | h <;> simp [h]

/-- Soundness of `refineWith`: if every pair flagged by `addPresent` is an edge of `G` and every
pair flagged by `addAbsent` is a non-edge of `G`, then `refineWith` preserves consistency. -/
theorem consistent_refineWith [DecidableEq V] {G : SimpleGraph V} {Gstar : PartialGraph V}
    {addPresent addAbsent : V → V → Bool}
    (hcons : Gstar.Consistent G)
    (hp : ∀ u v, addPresent u v = true → G.Adj u v)
    (ha : ∀ u v, addAbsent u v = true → ¬ G.Adj u v) :
    (Gstar.refineWith addPresent addAbsent).Consistent G := by
  constructor
  · intro u v h
    simp only [refineWith] at h
    cases hst : Gstar.entry u v with
    | present => exact hcons.1 u v hst
    | absent => rw [hst] at h; cases h
    | unknown =>
      rw [hst] at h
      split_ifs at h with h1 h2 h3
      rcases Bool.or_eq_true_iff.mp h2 with h2 | h2
      · exact hp u v h2
      · exact (hp v u h2).symm
  · intro u v h hadj
    simp only [refineWith] at h
    cases hst : Gstar.entry u v with
    | present => rw [hst] at h; cases h
    | absent => exact hcons.2 u v hst hadj
    | unknown =>
      rw [hst] at h
      split_ifs at h with h1 h2 h3
      · subst h1; exact G.loopless.irrefl u hadj
      · rcases Bool.or_eq_true_iff.mp h3 with h3 | h3
        · exact ha u v h3 hadj
        · exact ha v u h3 hadj.symm

end PartialGraph

end PartialGraphDefs

section ProblemAndCoSquare

variable {V : Type*} [Fintype V]

/-- Problem 1 (`\label{problem}`, Section 2): a simple graph `G` is a valid reconstruction from
common neighbors matrix `M`, known non-edges `E₀`, and known edges `E₁` iff `G² = M`, `E₁ ≤ G`,
and `Disjoint E₀ G`. -/
def IsReconstructionSolution (M : Matrix V V ℕ) (E₀ E₁ G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  commonNeighborsMatrix G = M ∧ E₁ ≤ G ∧ Disjoint E₀ G

/-- Characterization of `IsReconstructionSolution`. -/
theorem isReconstructionSolution_iff (M : Matrix V V ℕ) (E₀ E₁ G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsReconstructionSolution M E₀ E₁ G ↔
      commonNeighborsMatrix G = M ∧ E₁ ≤ G ∧ Disjoint E₀ G :=
  Iff.rfl

/-- Unknowledgeable adversary model (`E₀ = E₁ = ⊥`, Section 2, line 170): a solution is any graph
whose common neighbors matrix equals `M`. -/
theorem isReconstructionSolution_bot_iff (M : Matrix V V ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsReconstructionSolution M ⊥ ⊥ G ↔ commonNeighborsMatrix G = M := by
  simp [IsReconstructionSolution]

/-- Co-square equivalence (Section 3.2, line 269): two simple graphs `G` and `H` on the same
labeled vertex set `V` are **co-square** iff they have identical common neighbors matrices
`G² = H²` without permuting rows or columns. -/
def AreCoSquare (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  commonNeighborsMatrix G = commonNeighborsMatrix H

/-- Characterization of co-squareness as equality of common neighbors matrices. -/
theorem areCoSquare_iff (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    AreCoSquare G H ↔ commonNeighborsMatrix G = commonNeighborsMatrix H :=
  Iff.rfl

theorem AreCoSquare.refl (G : SimpleGraph V) [DecidableRel G.Adj] : AreCoSquare G G := by
  rw [AreCoSquare]

@[symm]
theorem AreCoSquare.symm {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : AreCoSquare G H) : AreCoSquare H G := by
  rw [AreCoSquare] at h ⊢
  exact h.symm

@[trans]
theorem AreCoSquare.trans {G H K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel K.Adj] (h₁ : AreCoSquare G H) (h₂ : AreCoSquare H K) :
    AreCoSquare G K := by
  rw [AreCoSquare] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- Co-square graphs have the same vertex degrees at every vertex. -/
theorem AreCoSquare.degree_eq {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : AreCoSquare G H) (u : V) : G.degree u = H.degree u := by
  rw [AreCoSquare] at h
  have hdiag := congrFun (congrFun h u) u
  simpa [commonNeighborsMatrix_diag] using hdiag

/-- Co-squareness is equivalent to equality of common-neighbor counts for all pairs `(u, v)`. -/
theorem areCoSquare_iff_card_commonNeighbors [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    AreCoSquare G H ↔
      ∀ u v : V, (G.neighborFinset u ∩ G.neighborFinset v).card =
        (H.neighborFinset u ∩ H.neighborFinset v).card := by
  rw [AreCoSquare]
  constructor
  · intro h u v
    have huv := congrFun (congrFun h u) v
    simpa [commonNeighborsMatrix_apply] using huv
  · intro h
    ext u v
    simpa [commonNeighborsMatrix_apply] using h u v

/-- Co-squareness is equivalent to equality of real squared adjacency matrices. -/
theorem areCoSquare_iff_real_adjMatrix_sq
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    AreCoSquare G H ↔ G.adjMatrix ℝ * G.adjMatrix ℝ = H.adjMatrix ℝ * H.adjMatrix ℝ := by
  rw [AreCoSquare, adjMatrix_mul_self_eq_map_commonNeighborsMatrix,
    adjMatrix_mul_self_eq_map_commonNeighborsMatrix]
  constructor
  · intro h; rw [h]
  · intro h
    ext u v
    have huv := congrFun (congrFun h u) v
    simp only [Matrix.map_apply] at huv
    exact Nat.cast_injective huv

/-- In the unknowledgeable model (`E₀ = E₁ = ⊥`), the set of solutions to Problem 1 for a target
graph `G` is precisely the co-square equivalence class of `G`. -/
theorem isReconstructionSolution_unknowledgeable_iff_areCoSquare
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    IsReconstructionSolution (commonNeighborsMatrix G) ⊥ ⊥ H ↔ AreCoSquare H G :=
  isReconstructionSolution_bot_iff (commonNeighborsMatrix G) H

end ProblemAndCoSquare

section RelatedWorkWitnesses

/-- The real adjacency matrix of `K₂` (`⊤ : SimpleGraph (Fin 2)`) is not positive semidefinite
(it has eigenvalue `-1`, and its unique symmetric PSD square root is `1 ≠ A_{K₂}`), illustrating
Section 3 (Related Work, lines 196–198). -/
theorem adjMatrix_k2_not_posSemidef :
    ¬ ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).PosSemidef ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 =
      (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ * (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ := by
  refine ⟨?_, Matrix.PosSemidef.one, ?_, ?_⟩
  · intro hpsd
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ![1, -1]
    have hval : star ![1, -1] ⬝ᵥ (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ *ᵥ ![1, -1] = (-2 : ℝ) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, SimpleGraph.adjMatrix_apply]
      norm_num
    linarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [SimpleGraph.adjMatrix_apply] at h00

/-- The path graph `P₃` (`0 - 1 - 2`) on `Fin 3`. -/
@[expose] def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidability of adjacency in `path3Graph`. -/
instance instDecidableRelPath3GraphAdj : DecidableRel path3Graph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

/-- Explicit adjacency characterization for `path3Graph` (`0 - 1 - 2`). -/
theorem path3Graph_adj_iff (u v : Fin 3) :
    path3Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := Iff.rfl

/-- For `P₃`, the unique symmetric PSD square root of `A_{P₃}²` is non-binary (its `(0, 0)` entry
is `√2 / 2 ∉ {0, 1}`), illustrating Section 3 (Related Work, line 198). -/
theorem psd_sqrt_path3_not_binary :
    ∃ S : Matrix (Fin 3) (Fin 3) ℝ,
      S.PosSemidef ∧
      S * S = path3Graph.adjMatrix ℝ * path3Graph.adjMatrix ℝ ∧
      S 0 0 ≠ 0 ∧ S 0 0 ≠ 1 := by
  let c : ℝ := Real.sqrt 2 / 2
  have hc2 : c * c = 1 / 2 := by
    simp only [c]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hc_pos : 0 < c := by positivity
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦
      if i = 1 ∧ j = 1 then Real.sqrt 2
      else if (i = 0 ∨ i = 2) ∧ (j = 0 ∨ j = 2) then c
      else 0
  have hS_symm : S.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have hS_psd : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hS_symm, fun x ↦ ?_⟩
    have hform :
        star x ⬝ᵥ S *ᵥ x = Real.sqrt 2 * (x 1) ^ 2 + c * (x 0 + x 2) ^ 2 := by
      simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hform]
    positivity
  have hS_sq : S * S = path3Graph.adjMatrix ℝ * path3Graph.adjMatrix ℝ := by
    have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hcc : c * c + c * c = 1 := by linarith
    have htwo : (1 : ℝ) + 1 = 2 := by norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply] <;>
      simp [S, path3Graph, hcc, hsqrt2, htwo]
  refine ⟨S, hS_psd, hS_sq, ?_, ?_⟩
  · change c ≠ 0
    exact ne_of_gt hc_pos
  · change c ≠ 1
    intro h1
    have : c * c = 1 := by rw [h1]; norm_num
    linarith [hc2]

end RelatedWorkWitnesses

end Papers.arxiv_2412_02329
