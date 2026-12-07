/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.EdgeEnds
public import PaperLib.Combinatorics.Graph.InfiniteEulerian.Basic
public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import PaperLib.Computability.TuringDegree.ErshovCompleteness
public import PaperLib.Computability.Automata.CountingQuantifiers
public import Mathlib.Combinatorics.Graph.Simple
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.TuringDegree

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Computability.TuringDegree.DeltaTwo
import PaperLib.Computability.Primrec.Code
import Mathlib.Computability.Reduce
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Card
import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.SingleOracle.Universal

/-!
# Core Definitions for "Paths, Ends and The Separation Problem for Infinite Graphs"

This module provides paper-specific computability and graph-theoretic predicates on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers for the formalization of
*Paths, Ends and The Separation Problem for Infinite Graphs* (`arXiv:2409.03113v2`,
`main.tex`, Section 2 and Section 3.1).

## Main declarations

* `Papers.arxiv_2409_03113.NatGraphCode`, `Papers.arxiv_2409_03113.NatMultiGraphCode`:
  effective program indices for simple graphs on `ℕ` and multigraphs on `ℕ`, together with their
  `Primcodable` / `DecidableEq` instances and `RealizesCode` / `RealizesMultiCode` predicates.
* `Papers.arxiv_2409_03113.SubNatSimpleGraph`, `Papers.arxiv_2409_03113.NatMultiGraph`:
  canonical `Graph ℕ (Sym2 ℕ)` and `Graph ℕ (Sym2 ℕ × ℕ)` carriers for countable simple graphs
  and multigraphs on subsets of `ℕ`, with `.comp`, `.sep`, `.ends`, and `.sepmax` wrapping
  `Graph.compCountNat`, `Graph.sepSet`, `Graph.edgeEndCount`, and `Graph.sepmaxSet`.
* `Papers.arxiv_2409_03113.IsComputableGraph`, `Papers.arxiv_2409_03113.IsHighlyComputable`,
  `Papers.arxiv_2409_03113.IsUniformlyHighlyComputable`,
  `Papers.arxiv_2409_03113.IsHighlyComputableMulti`,
  `Papers.arxiv_2409_03113.IsUniformlyHighlyComputableMulti`:
  computable, highly computable, and uniformly highly computable graphs and multigraphs.
* `Papers.arxiv_2409_03113.shoenfield_limit_lemma`,
  `Papers.arxiv_2409_03113.turingReducible_of_computableIn_indicator`,
  `Papers.arxiv_2409_03113.turingReducible_encodable_of_computableIn_bool`:
  Shoenfield's Limit Lemma and Turing-reducibility bridges to `Set.oracle`.
* `Papers.arxiv_2409_03113.ExtensiblePaths`, `Papers.arxiv_2409_03113.IsGeodesicRay`:
  finite simple paths extensible to an infinite simple path (`Path(G)`) and geodesic rays.

## Source correspondence

* `main.tex`:
  - Section 2 (Theorem 2.1): `shoenfield_limit_lemma`.
  - Section 2 (Definition 2.2): `SubNatSimpleGraph`, `IsComputableGraph`,
    `IsHighlyComputable`, `IsUniformlyHighlyComputable`, `NatGraphCode`, `RealizesCode`.
  - Section 3 (Definition 3.1): `.comp`, `.sep`, `.ends`, `.sepmax`.
  - Section 4: `ExtensiblePaths`, `IsGeodesicRay`.
  - Section 5: `NatMultiGraph`, `NatMultiGraphCode`, `RealizesMultiCode`,
    `IsHighlyComputableMulti`, `IsUniformlyHighlyComputableMulti`.
-/

public section

open Encodable Denumerable Set
open scoped Computability Graph SimpleGraph Sym2

namespace Papers.arxiv_2409_03113

/-! ### 1. Effective Graph and Multigraph Representations on `ℕ` -/

section GraphCodes

/-- Canonical finite-set-of-edges type for simple graphs on `ℕ`. -/
abbrev Sym2NatFinset : Type := Finset (Sym2 ℕ)

/-- Program code triple `(vCode, eCode, degCode)` representing a highly computable simple graph on
a subset of `ℕ`: `vCode` decides `V(G)`, `eCode` decides `Adj`, and `degCode` computes `deg_G`. -/
structure NatGraphCode where
  /-- Index of total computable `{0, 1}`-characteristic function for vertex membership. -/
  vCode : ℕ
  /-- Index of total computable `{0, 1}`-characteristic function for symmetric adjacency. -/
  eCode : ℕ
  /-- Index of total computable function for vertex degrees. -/
  degCode : ℕ
  deriving DecidableEq

/-- Definitional bijection between `NatGraphCode` and `ℕ × ℕ × ℕ`. -/
def natGraphCodeEquiv : NatGraphCode ≃ ℕ × ℕ × ℕ where
  toFun c := (c.vCode, c.eCode, c.degCode)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl

@[simp]
theorem natGraphCodeEquiv_apply (c : NatGraphCode) :
    natGraphCodeEquiv c = (c.vCode, c.eCode, c.degCode) := (rfl)

@[simp]
theorem natGraphCodeEquiv_symm_apply (p : ℕ × ℕ × ℕ) :
    natGraphCodeEquiv.symm p = ⟨p.1, p.2.1, p.2.2⟩ := (rfl)

instance instPrimcodableNatGraphCode : Primcodable NatGraphCode :=
  Primcodable.ofEquiv (ℕ × ℕ × ℕ) natGraphCodeEquiv

/-- Effective index triple `(vCode, multCode, degCode)` for a highly computable multigraph on `ℕ`
where `multCode` computes edge multiplicity between pairs `Nat.pair u v`. -/
structure NatMultiGraphCode where
  /-- Index of vertex-membership decider. -/
  vCode : ℕ
  /-- Index of edge-multiplicity function `Nat.pair u v ↦ E(G)(u, v)`. -/
  multCode : ℕ
  /-- Index of vertex-degree function `v ↦ deg_G(v)` (loops counted twice). -/
  degCode : ℕ
  deriving DecidableEq

/-- Bijection between `NatMultiGraphCode` and `ℕ × ℕ × ℕ`. -/
def natMultiGraphCodeEquiv : NatMultiGraphCode ≃ ℕ × ℕ × ℕ where
  toFun c := (c.vCode, c.multCode, c.degCode)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl

@[simp]
theorem natMultiGraphCodeEquiv_apply (c : NatMultiGraphCode) :
    natMultiGraphCodeEquiv c = (c.vCode, c.multCode, c.degCode) := (rfl)

@[simp]
theorem natMultiGraphCodeEquiv_symm_apply (p : ℕ × ℕ × ℕ) :
    natMultiGraphCodeEquiv.symm p = ⟨p.1, p.2.1, p.2.2⟩ := (rfl)

instance instPrimcodableNatMultiGraphCode : Primcodable NatMultiGraphCode :=
  Primcodable.ofEquiv (ℕ × ℕ × ℕ) natMultiGraphCodeEquiv

/-- A simple graph on a vertex subtype `V ⊆ ℕ` represented as a `SimpleGraph ℕ` supported on
`verts`. -/
structure SubNatSimpleGraph where
  /-- Vertex subset of `ℕ`. -/
  verts : Set ℕ
  /-- Adjacency relation supported on `verts`. -/
  graph : SimpleGraph ℕ
  /-- Edges only join vertices inside `verts`. -/
  mem_of_adj : ∀ {u v : ℕ}, graph.Adj u v → u ∈ verts ∧ v ∈ verts

/-- Coerce a `SimpleGraph ℕ` to a `SubNatSimpleGraph` with vertex set `Set.univ`. -/
def SubNatSimpleGraph.ofTotal (G : SimpleGraph ℕ) : SubNatSimpleGraph where
  verts := Set.univ
  graph := G
  mem_of_adj _ := ⟨Set.mem_univ _, Set.mem_univ _⟩

@[simp]
theorem SubNatSimpleGraph.ofTotal_verts (G : SimpleGraph ℕ) :
    (SubNatSimpleGraph.ofTotal G).verts = Set.univ := (rfl)

@[simp]
theorem SubNatSimpleGraph.ofTotal_graph (G : SimpleGraph ℕ) :
    (SubNatSimpleGraph.ofTotal G).graph = G := (rfl)

/-- Coerce a `SubNatSimpleGraph` to a `Graph ℕ (Sym2 ℕ)` with vertex set `G.verts` and edges
`Sym2 ℕ` linking adjacent pairs in `G.graph`. -/
def SubNatSimpleGraph.toGraph (G : SubNatSimpleGraph) : Graph ℕ (Sym2 ℕ) where
  vertexSet := G.verts
  edgeSet := G.graph.edgeSet
  IsLink e x y := x ∈ G.verts ∧ y ∈ G.verts ∧ G.graph.Adj x y ∧ e = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases Sym2.eq_iff.mp (h₁.2.2.2.symm.trans h₂.2.2.2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  edge_mem_iff_exists_isLink e := by
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet]
      refine ⟨fun hadj ↦ ?_, fun ⟨u, v, _, _, huv, heq⟩ ↦ ?_⟩
      · have hmem := G.mem_of_adj hadj
        exact ⟨x, y, hmem.1, hmem.2, hadj, rfl⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · exact huv.symm
  left_mem_of_isLink _ _ _ h := h.1

@[simp]
theorem SubNatSimpleGraph.vertexSet_toGraph (G : SubNatSimpleGraph) :
    V(G.toGraph) = G.verts := (rfl)

@[simp]
theorem SubNatSimpleGraph.edgeSet_toGraph (G : SubNatSimpleGraph) :
    E(G.toGraph) = G.graph.edgeSet := (rfl)

@[simp]
theorem SubNatSimpleGraph.toGraph_isLink (G : SubNatSimpleGraph) {e : Sym2 ℕ} {x y : ℕ} :
    G.toGraph.IsLink e x y ↔ x ∈ G.verts ∧ y ∈ G.verts ∧ G.graph.Adj x y ∧ e = s(x, y) :=
  Iff.rfl

@[simp]
theorem SubNatSimpleGraph.ofTotal_toGraph (G : SimpleGraph ℕ) :
    (SubNatSimpleGraph.ofTotal G).toGraph = Graph.ofSimpleGraph G := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [SubNatSimpleGraph.toGraph_isLink, SubNatSimpleGraph.ofTotal_verts,
    SubNatSimpleGraph.ofTotal_graph, Set.mem_univ, true_and, Graph.ofSimpleGraph_isLink]
  constructor
  · rintro ⟨hadj, rfl⟩; exact ⟨rfl, hadj⟩
  · rintro ⟨rfl, hadj⟩; exact ⟨hadj, rfl⟩

/-- `SubNatSimpleGraph` induced on `G.verts` as a `SimpleGraph G.verts`. -/
def SubNatSimpleGraph.inducedSimpleGraph (G : SubNatSimpleGraph) : SimpleGraph G.verts :=
  G.graph.induce G.verts

@[simp]
theorem SubNatSimpleGraph.inducedSimpleGraph_adj (G : SubNatSimpleGraph) (u v : G.verts) :
    G.inducedSimpleGraph.Adj u v ↔ G.graph.Adj u.1 v.1 := Iff.rfl

/-- Canonical multigraph on `ℕ` with vertex subset `V ⊆ ℕ` and edge multiplicities
`mult : ℕ → ℕ → ℕ` (symmetric in `u, v`), realized as `Graph ℕ (Sym2 ℕ × ℕ)` with edge label
`(s(u, v), k)` for `k < mult u v`. -/
structure NatMultiGraph where
  /-- Vertex subset of `ℕ`. -/
  verts : Set ℕ
  /-- Edge multiplicity between vertices `u` and `v`. -/
  mult : ℕ → ℕ → ℕ
  /-- Symmetry of multiplicities. -/
  mult_symm : ∀ u v, mult u v = mult v u
  /-- Edges only exist between vertices in `verts`. -/
  mem_of_mult_pos : ∀ {u v}, 0 < mult u v → u ∈ verts ∧ v ∈ verts

/-- Canonical `Graph ℕ (Sym2 ℕ × ℕ)` associated to a `NatMultiGraph`. -/
def NatMultiGraph.toGraph (M : NatMultiGraph) : Graph ℕ (Sym2 ℕ × ℕ) where
  vertexSet := M.verts
  edgeSet := {e : Sym2 ℕ × ℕ |
    Sym2.lift ⟨fun x y ↦ e.2 < M.mult x y,
      fun x y ↦ propext (by dsimp only; rw [M.mult_symm x y])⟩ e.1}
  IsLink e x y := e.1 = s(x, y) ∧ e.2 < M.mult x y
  isLink_symm e _ := ⟨fun _ _ h ↦ ⟨h.1.trans Sym2.eq_swap, by rw [M.mult_symm]; exact h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    have heq := h₁.1.symm.trans h₂.1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  edge_mem_iff_exists_isLink e := by
    rcases e with ⟨s, k⟩
    induction s using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_ofPred_eq, Sym2.lift_mk]
      constructor
      · intro hk
        exact ⟨x, y, rfl, hk⟩
      · rintro ⟨u, v, heq, hk⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hk
        · simpa [M.mult_symm] using hk
  left_mem_of_isLink _ _ _ h := (M.mem_of_mult_pos (Nat.zero_lt_of_lt h.2)).1

@[simp]
theorem NatMultiGraph.vertexSet_toGraph (M : NatMultiGraph) :
    V(M.toGraph) = M.verts := (rfl)

@[simp]
theorem NatMultiGraph.toGraph_isLink (M : NatMultiGraph) {e : Sym2 ℕ × ℕ} {x y : ℕ} :
    M.toGraph.IsLink e x y ↔ e.1 = s(x, y) ∧ e.2 < M.mult x y := Iff.rfl

@[simp]
theorem NatMultiGraph.mem_edgeSet_toGraph (M : NatMultiGraph) {u v k : ℕ} :
    (s(u, v), k) ∈ E(M.toGraph) ↔ k < M.mult u v := Iff.rfl

@[ext]
theorem SubNatSimpleGraph.ext {G₁ G₂ : SubNatSimpleGraph} (hv : G₁.verts = G₂.verts)
    (hg : G₁.graph = G₂.graph) : G₁ = G₂ := by
  cases G₁; cases G₂; cases hv; cases hg; rfl

@[ext]
theorem NatMultiGraph.ext {M₁ M₂ : NatMultiGraph} (hv : M₁.verts = M₂.verts)
    (hm : M₁.mult = M₂.mult) : M₁ = M₂ := by
  cases M₁; cases M₂; cases hv; cases hm; rfl

/-- Number of infinite connected components of `G.toGraph \ E`. -/
noncomputable def SubNatSimpleGraph.comp (G : SubNatSimpleGraph) (E : Set (Sym2 ℕ)) : ℕ :=
  G.toGraph.compCountNat E

/-- Separation set $\mathbf{Sep}(G)$ of a `SubNatSimpleGraph`. -/
def SubNatSimpleGraph.sep (G : SubNatSimpleGraph) : Set (Set (Sym2 ℕ)) :=
  G.toGraph.sepSet

/-- Edge-end count $\mathbf{Ends}(G)$ of a `SubNatSimpleGraph`. -/
noncomputable def SubNatSimpleGraph.ends (G : SubNatSimpleGraph) : ℕ∞ :=
  G.toGraph.edgeEndCount

/-- Maximum-separation set $\mathbf{Sepmax}(G)$ of a `SubNatSimpleGraph`. -/
def SubNatSimpleGraph.sepmax (G : SubNatSimpleGraph) : Set (Set (Sym2 ℕ)) :=
  G.toGraph.sepmaxSet

@[simp]
theorem SubNatSimpleGraph.comp_def (G : SubNatSimpleGraph) (E : Set (Sym2 ℕ)) :
    G.comp E = G.toGraph.compCountNat E := (rfl)

@[simp]
theorem SubNatSimpleGraph.sep_def (G : SubNatSimpleGraph) :
    G.sep = G.toGraph.sepSet := (rfl)

@[simp]
theorem SubNatSimpleGraph.ends_def (G : SubNatSimpleGraph) :
    G.ends = G.toGraph.edgeEndCount := (rfl)

@[simp]
theorem SubNatSimpleGraph.sepmax_def (G : SubNatSimpleGraph) :
    G.sepmax = G.toGraph.sepmaxSet := (rfl)

/-- Number of infinite connected components of `M.toGraph \ E`. -/
noncomputable def NatMultiGraph.comp (M : NatMultiGraph) (E : Set (Sym2 ℕ × ℕ)) : ℕ :=
  M.toGraph.compCountNat E

/-- Separation set $\mathbf{Sep}(M)$ of a `NatMultiGraph`. -/
def NatMultiGraph.sep (M : NatMultiGraph) : Set (Set (Sym2 ℕ × ℕ)) :=
  M.toGraph.sepSet

/-- Edge-end count $\mathbf{Ends}(M)$ of a `NatMultiGraph`. -/
noncomputable def NatMultiGraph.ends (M : NatMultiGraph) : ℕ∞ :=
  M.toGraph.edgeEndCount

/-- Maximum-separation set $\mathbf{Sepmax}(M)$ of a `NatMultiGraph`. -/
def NatMultiGraph.sepmax (M : NatMultiGraph) : Set (Set (Sym2 ℕ × ℕ)) :=
  M.toGraph.sepmaxSet

@[simp]
theorem NatMultiGraph.comp_def (M : NatMultiGraph) (E : Set (Sym2 ℕ × ℕ)) :
    M.comp E = M.toGraph.compCountNat E := (rfl)

@[simp]
theorem NatMultiGraph.sep_def (M : NatMultiGraph) :
    M.sep = M.toGraph.sepSet := (rfl)

@[simp]
theorem NatMultiGraph.ends_def (M : NatMultiGraph) :
    M.ends = M.toGraph.edgeEndCount := (rfl)

@[simp]
theorem NatMultiGraph.sepmax_def (M : NatMultiGraph) :
    M.sepmax = M.toGraph.sepmaxSet := (rfl)

end GraphCodes

/-! ### 2. Computable, Highly Computable, and Uniformly Highly Computable Graphs -/

section ComputableGraphs

/-- A graph `G : SubNatSimpleGraph` is **computable** when `V(G)` and `Adj` are decidable subsets
of `ℕ` and `ℕ × ℕ`. -/
def IsComputableGraph (G : SubNatSimpleGraph) : Prop :=
  ComputablePred (· ∈ G.verts) ∧
    ComputablePred (fun p : ℕ × ℕ ↦ G.graph.Adj p.1 p.2)

theorem isComputableGraph_def (G : SubNatSimpleGraph) :
    IsComputableGraph G ↔
      ComputablePred (· ∈ G.verts) ∧
        ComputablePred (fun p : ℕ × ℕ ↦ G.graph.Adj p.1 p.2) := Iff.rfl

/-- A `SubNatSimpleGraph` `G` is **highly computable** if it is computable, locally finite,
and admits a computable function computing vertex degrees (with `0` outside `V(G)`). -/
def IsHighlyComputable (G : SubNatSimpleGraph) : Prop :=
  IsComputableGraph G ∧
    (∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) ∧
    Computable (fun v : ℕ ↦ G.toGraph.degree v)

theorem isHighlyComputable_def (G : SubNatSimpleGraph) :
    IsHighlyComputable G ↔
      IsComputableGraph G ∧
        (∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) ∧
        Computable (fun v : ℕ ↦ G.toGraph.degree v) := Iff.rfl

/-- A `SimpleGraph ℕ` is **highly computable** (on all of `ℕ`) when its adjacency predicate is
computable, it is locally finite, and `G.degree` is computable. -/
def IsHighlyComputableSimple (G : SimpleGraph ℕ) : Prop :=
  ComputablePred (fun p : ℕ × ℕ ↦ G.Adj p.1 p.2) ∧
    (∃ d : ℕ → ℕ, Computable d ∧ ∀ v : ℕ,
      (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = d v)

theorem isHighlyComputableSimple_iff (G : SimpleGraph ℕ) :
    IsHighlyComputableSimple G ↔
      ComputablePred (fun p : ℕ × ℕ ↦ G.Adj p.1 p.2) ∧
        (∃ d : ℕ → ℕ, Computable d ∧ ∀ v : ℕ,
          (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = d v) := Iff.rfl

/-- A `NatGraphCode` `c` realizes a `SubNatSimpleGraph` `G` when `c.vCode`, `c.eCode`, `c.degCode`
are total `Nat.Partrec.Code` indices computing the indicator of `G.verts`, the adjacency indicator
`Nat.pair u v`, and `G.toGraph.degree`. -/
def RealizesCode (c : NatGraphCode) (G : SubNatSimpleGraph) : Prop :=
  (∀ v : ℕ, ∃ y, y ∈ (Nat.Partrec.Code.ofNatCode c.vCode).eval v ∧ (y = 1 ↔ v ∈ G.verts)) ∧
  (∀ u v : ℕ, ∃ y, y ∈ (Nat.Partrec.Code.ofNatCode c.eCode).eval (Nat.pair u v) ∧
    (y = 1 ↔ G.graph.Adj u v)) ∧
  (∀ v : ℕ, G.toGraph.degree v ∈ (Nat.Partrec.Code.ofNatCode c.degCode).eval v) ∧
  (∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)

theorem realizesCode_def (c : NatGraphCode) (G : SubNatSimpleGraph) :
    RealizesCode c G ↔
      (∀ v : ℕ, ∃ y, y ∈ (Nat.Partrec.Code.ofNatCode c.vCode).eval v ∧ (y = 1 ↔ v ∈ G.verts)) ∧
      (∀ u v : ℕ, ∃ y, y ∈ (Nat.Partrec.Code.ofNatCode c.eCode).eval (Nat.pair u v) ∧
        (y = 1 ↔ G.graph.Adj u v)) ∧
      (∀ v : ℕ, G.toGraph.degree v ∈ (Nat.Partrec.Code.ofNatCode c.degCode).eval v) ∧
      (∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) := Iff.rfl

/-- Every highly computable `SubNatSimpleGraph` has a `NatGraphCode` witness. -/
theorem IsHighlyComputable.exists_realizesCode {G : SubNatSimpleGraph}
    (hG : IsHighlyComputable G) : ∃ c : NatGraphCode, RealizesCode c G := by
  classical
  obtain ⟨⟨hv, he⟩, hloc, hdeg⟩ := hG
  rw [computablePred_iff_computable_decide] at hv he
  have hvi : Computable (fun v : ℕ ↦ cond (decide (v ∈ G.verts)) 1 0) :=
    Computable.cond hv (Computable.const 1) (Computable.const 0)
  have hei : Computable (fun n : ℕ ↦
      cond (decide (G.graph.Adj n.unpair.1 n.unpair.2)) 1 0) :=
    Computable.cond (he.comp ((Computable.fst.comp Computable.unpair).pair
      (Computable.snd.comp Computable.unpair))) (Computable.const 1) (Computable.const 0)
  obtain ⟨cv, hcv⟩ := Nat.Partrec.Code.exists_code.1 hvi.partrec
  obtain ⟨ce, hce⟩ := Nat.Partrec.Code.exists_code.1 hei.partrec
  obtain ⟨cd, hcd⟩ := Nat.Partrec.Code.exists_code.1 hdeg.partrec
  refine ⟨⟨encode cv, encode ce, encode cd⟩, fun v ↦ ?_, fun u v ↦ ?_, fun v ↦ ?_, hloc⟩
  · refine ⟨cond (decide (v ∈ G.verts)) 1 0, ?_, by by_cases h : v ∈ G.verts <;> simp [h]⟩
    rw [← Nat.Partrec.Code.ofNatCode_eq, ofNat_encode]
    simp [congrFun hcv v]
  · refine ⟨cond (decide (G.graph.Adj u v)) 1 0, ?_, by
      by_cases h : G.graph.Adj u v <;> simp [h]⟩
    rw [← Nat.Partrec.Code.ofNatCode_eq, ofNat_encode, congrFun hce (Nat.pair u v)]
    simp
  · rw [← Nat.Partrec.Code.ofNatCode_eq, ofNat_encode]
    simp [congrFun hcd v]

/-- Uniformly highly computable family `(G_e)_{e \in \mathbb{N}}` of `SubNatSimpleGraph`s:
uniformly computable vertex membership, adjacency, and degrees. -/
def IsUniformlyHighlyComputable (F : ℕ → SubNatSimpleGraph) : Prop :=
  ComputablePred (fun p : ℕ × ℕ ↦ p.2 ∈ (F p.1).verts) ∧
  ComputablePred (fun p : ℕ × ℕ × ℕ ↦ (F p.1).graph.Adj p.2.1 p.2.2) ∧
  Computable (fun p : ℕ × ℕ ↦ (F p.1).toGraph.degree p.2) ∧
  (∀ e v, v ∈ V((F e).toGraph) → ((F e).toGraph.incidenceSet v).Finite)

theorem isUniformlyHighlyComputable_def (F : ℕ → SubNatSimpleGraph) :
    IsUniformlyHighlyComputable F ↔
      ComputablePred (fun p : ℕ × ℕ ↦ p.2 ∈ (F p.1).verts) ∧
      ComputablePred (fun p : ℕ × ℕ × ℕ ↦ (F p.1).graph.Adj p.2.1 p.2.2) ∧
      Computable (fun p : ℕ × ℕ ↦ (F p.1).toGraph.degree p.2) ∧
      (∀ e v, v ∈ V((F e).toGraph) → ((F e).toGraph.incidenceSet v).Finite) := Iff.rfl

/-- Any uniformly highly computable family admits a computable sequence of `NatGraphCode`s. -/
theorem IsUniformlyHighlyComputable.exists_computable_code {F : ℕ → SubNatSimpleGraph}
    (hF : IsUniformlyHighlyComputable F) :
    ∃ code : ℕ → NatGraphCode, Computable code ∧ ∀ e, RealizesCode (code e) (F e) := by
  classical
  obtain ⟨hv, he, hd, hloc⟩ := hF
  rw [computablePred_iff_computable_decide] at hv he
  have hvfn : Computable₂ (fun e v : ℕ ↦ cond (decide (v ∈ (F e).verts)) 1 0) :=
    Computable.cond hv (Computable.const 1) (Computable.const 0)
  have hefn : Computable₂ (fun e n : ℕ ↦
      cond (decide ((F e).graph.Adj n.unpair.1 n.unpair.2)) 1 0) :=
    Computable.cond (he.comp (Computable.fst.pair
      ((Computable.fst.comp (Computable.unpair.comp Computable.snd)).pair
        (Computable.snd.comp (Computable.unpair.comp Computable.snd)))))
      (Computable.const 1) (Computable.const 0)
  obtain ⟨cv0, hcv0⟩ := Nat.Partrec.Code.exists_code.1 hvfn.partrec
  obtain ⟨ce0, hce0⟩ := Nat.Partrec.Code.exists_code.1 hefn.partrec
  obtain ⟨cd0, hcd0⟩ := Nat.Partrec.Code.exists_code.1 hd.partrec
  have hcur_v : Computable (fun e : ℕ ↦ Nat.Partrec.Code.curry cv0 e) :=
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cv0) Primrec.id).to_comp
  have hcur_e : Computable (fun e : ℕ ↦ Nat.Partrec.Code.curry ce0 e) :=
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const ce0) Primrec.id).to_comp
  have hcur_d : Computable (fun e : ℕ ↦ Nat.Partrec.Code.curry cd0 e) :=
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cd0) Primrec.id).to_comp
  refine ⟨fun e ↦ ⟨encode (Nat.Partrec.Code.curry cv0 e),
      encode (Nat.Partrec.Code.curry ce0 e),
      encode (Nat.Partrec.Code.curry cd0 e)⟩, ?_, fun e ↦ ?_⟩
  · have hpair : Computable (fun e : ℕ ↦
        (encode (Nat.Partrec.Code.curry cv0 e),
         encode (Nat.Partrec.Code.curry ce0 e),
         encode (Nat.Partrec.Code.curry cd0 e))) :=
      (Computable.encode.comp hcur_v).pair
        ((Computable.encode.comp hcur_e).pair (Computable.encode.comp hcur_d))
    exact Computable.encode_iff.mp (hpair.of_eq fun e ↦ rfl)
  · refine ⟨fun v ↦ ?_, fun u v ↦ ?_, fun v ↦ ?_, hloc e⟩
    · refine ⟨cond (decide (v ∈ (F e).verts)) 1 0, ?_, by
        by_cases h : v ∈ (F e).verts <;> simp [h]⟩
      rw [← Nat.Partrec.Code.ofNatCode_eq, ofNat_encode, Nat.Partrec.Code.eval_curry]
      simp [congrFun hcv0 (Nat.pair e v)]
    · refine ⟨cond (decide ((F e).graph.Adj u v)) 1 0, ?_, by
        by_cases h : (F e).graph.Adj u v <;> simp [h]⟩
      rw [← Nat.Partrec.Code.ofNatCode_eq, ofNat_encode, Nat.Partrec.Code.eval_curry,
        congrFun hce0 (Nat.pair e (Nat.pair u v))]
      simp
    · rw [← Nat.Partrec.Code.ofNatCode_eq, ofNat_encode, Nat.Partrec.Code.eval_curry]
      simp [congrFun hcd0 (Nat.pair e v)]

/-- A `NatMultiGraph` `M` is **highly computable** when `V(M)`, edge multiplicity `M.mult`, and
vertex degree `M.toGraph.degree` are computable and `M.toGraph` is locally finite. -/
def IsHighlyComputableMulti (M : NatMultiGraph) : Prop :=
  ComputablePred (· ∈ M.verts) ∧
  Computable (fun p : ℕ × ℕ ↦ M.mult p.1 p.2) ∧
  (∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite) ∧
  Computable (fun v : ℕ ↦ M.toGraph.degree v)

theorem isHighlyComputableMulti_def (M : NatMultiGraph) :
    IsHighlyComputableMulti M ↔
      ComputablePred (· ∈ M.verts) ∧
      Computable (fun p : ℕ × ℕ ↦ M.mult p.1 p.2) ∧
      (∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite) ∧
      Computable (fun v : ℕ ↦ M.toGraph.degree v) := Iff.rfl

/-- Uniformly highly computable sequence of multigraphs `(M_e)_{e \in \mathbb{N}}`. -/
def IsUniformlyHighlyComputableMulti (F : ℕ → NatMultiGraph) : Prop :=
  ComputablePred (fun p : ℕ × ℕ ↦ p.2 ∈ (F p.1).verts) ∧
  Computable (fun p : ℕ × ℕ × ℕ ↦ (F p.1).mult p.2.1 p.2.2) ∧
  Computable (fun p : ℕ × ℕ ↦ (F p.1).toGraph.degree p.2) ∧
  (∀ e v, v ∈ V((F e).toGraph) → ((F e).toGraph.incidenceSet v).Finite)

theorem isUniformlyHighlyComputableMulti_def (F : ℕ → NatMultiGraph) :
    IsUniformlyHighlyComputableMulti F ↔
      ComputablePred (fun p : ℕ × ℕ ↦ p.2 ∈ (F p.1).verts) ∧
      Computable (fun p : ℕ × ℕ × ℕ ↦ (F p.1).mult p.2.1 p.2.2) ∧
      Computable (fun p : ℕ × ℕ ↦ (F p.1).toGraph.degree p.2) ∧
      (∀ e v, v ∈ V((F e).toGraph) → ((F e).toGraph.incidenceSet v).Finite) := Iff.rfl

/-- Any `NatGraphCode` determines at most one `SubNatSimpleGraph`. -/
theorem RealizesCode.unique {c : NatGraphCode} {G₁ G₂ : SubNatSimpleGraph}
    (h₁ : RealizesCode c G₁) (h₂ : RealizesCode c G₂) : G₁ = G₂ := by
  refine SubNatSimpleGraph.ext (Set.ext fun v ↦ ?_) (SimpleGraph.ext (funext₂ fun u v ↦ propext ?_))
  · obtain ⟨y₁, hy₁, hiff₁⟩ := h₁.1 v
    obtain ⟨y₂, hy₂, hiff₂⟩ := h₂.1 v
    have hy : y₁ = y₂ := Part.mem_unique hy₁ hy₂
    exact hiff₁.symm.trans (by rw [hy]; exact hiff₂)
  · obtain ⟨y₁, hy₁, hiff₁⟩ := h₁.2.1 u v
    obtain ⟨y₂, hy₂, hiff₂⟩ := h₂.2.1 u v
    have hy : y₁ = y₂ := Part.mem_unique hy₁ hy₂
    exact hiff₁.symm.trans (by rw [hy]; exact hiff₂)

/-- A `NatMultiGraphCode` `c` realizes a `NatMultiGraph` `M` when `c.vCode`, `c.multCode`,
and `c.degCode` compute vertex membership, `M.mult`, and `M.toGraph.degree`. -/
def RealizesMultiCode (c : NatMultiGraphCode) (M : NatMultiGraph) : Prop :=
  (∀ v : ℕ, ∃ y, y ∈ (Nat.Partrec.Code.ofNatCode c.vCode).eval v ∧ (y = 1 ↔ v ∈ M.verts)) ∧
  (∀ u v : ℕ, M.mult u v ∈ (Nat.Partrec.Code.ofNatCode c.multCode).eval (Nat.pair u v)) ∧
  (∀ v : ℕ, M.toGraph.degree v ∈ (Nat.Partrec.Code.ofNatCode c.degCode).eval v) ∧
  (∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite)

theorem realizesMultiCode_def (c : NatMultiGraphCode) (M : NatMultiGraph) :
    RealizesMultiCode c M ↔
      (∀ v : ℕ, ∃ y, y ∈ (Nat.Partrec.Code.ofNatCode c.vCode).eval v ∧ (y = 1 ↔ v ∈ M.verts)) ∧
      (∀ u v : ℕ, M.mult u v ∈ (Nat.Partrec.Code.ofNatCode c.multCode).eval (Nat.pair u v)) ∧
      (∀ v : ℕ, M.toGraph.degree v ∈ (Nat.Partrec.Code.ofNatCode c.degCode).eval v) ∧
      (∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite) := Iff.rfl

/-- Any `NatMultiGraphCode` determines at most one `NatMultiGraph`. -/
theorem RealizesMultiCode.unique {c : NatMultiGraphCode} {M₁ M₂ : NatMultiGraph}
    (h₁ : RealizesMultiCode c M₁) (h₂ : RealizesMultiCode c M₂) : M₁ = M₂ := by
  refine NatMultiGraph.ext (Set.ext fun v ↦ ?_) (funext₂ fun u v ↦ ?_)
  · obtain ⟨y₁, hy₁, hiff₁⟩ := h₁.1 v
    obtain ⟨y₂, hy₂, hiff₂⟩ := h₂.1 v
    have hy : y₁ = y₂ := Part.mem_unique hy₁ hy₂
    exact hiff₁.symm.trans (by rw [hy]; exact hiff₂)
  · exact Part.mem_unique (h₁.2.1 u v) (h₂.2.1 u v)

/-- Every highly computable `NatMultiGraph` admits a `NatMultiGraphCode` witness. -/
theorem IsHighlyComputableMulti.exists_realizesMultiCode {M : NatMultiGraph}
    (hM : IsHighlyComputableMulti M) : ∃ c : NatMultiGraphCode, RealizesMultiCode c M := by
  classical
  obtain ⟨hv, hm, hloc, hdeg⟩ := hM
  rw [computablePred_iff_computable_decide] at hv
  have hvi : Computable (fun v : ℕ ↦ cond (decide (v ∈ M.verts)) 1 0) :=
    Computable.cond hv (Computable.const 1) (Computable.const 0)
  have hmi : Computable (fun n : ℕ ↦ M.mult n.unpair.1 n.unpair.2) :=
    hm.comp (Computable.unpair)
  obtain ⟨cv, hcv⟩ := Nat.Partrec.Code.exists_code.1 hvi.partrec
  obtain ⟨cm, hcm⟩ := Nat.Partrec.Code.exists_code.1 hmi.partrec
  obtain ⟨cd, hcd⟩ := Nat.Partrec.Code.exists_code.1 hdeg.partrec
  refine ⟨⟨encode cv, encode cm, encode cd⟩, fun v ↦ ?_, fun u v ↦ ?_, fun v ↦ ?_, hloc⟩
  · refine ⟨cond (decide (v ∈ M.verts)) 1 0, ?_, by by_cases h : v ∈ M.verts <;> simp [h]⟩
    rw [← Nat.Partrec.Code.ofNatCode_eq, ofNat_encode]
    simp [congrFun hcv v]
  · rw [← Nat.Partrec.Code.ofNatCode_eq, ofNat_encode, congrFun hcm (Nat.pair u v)]
    simp
  · rw [← Nat.Partrec.Code.ofNatCode_eq, ofNat_encode]
    simp [congrFun hcd v]

/-- Any uniformly highly computable family of multigraphs admits a computable sequence of codes. -/
theorem IsUniformlyHighlyComputableMulti.exists_computable_multiCode {F : ℕ → NatMultiGraph}
    (hF : IsUniformlyHighlyComputableMulti F) :
    ∃ code : ℕ → NatMultiGraphCode, Computable code ∧ ∀ e, RealizesMultiCode (code e) (F e) := by
  classical
  obtain ⟨hv, hm, hd, hloc⟩ := hF
  rw [computablePred_iff_computable_decide] at hv
  have hvfn : Computable₂ (fun e v : ℕ ↦ cond (decide (v ∈ (F e).verts)) 1 0) :=
    Computable.cond hv (Computable.const 1) (Computable.const 0)
  have hmfn : Computable₂ (fun e n : ℕ ↦ (F e).mult n.unpair.1 n.unpair.2) :=
    hm.comp (Computable.fst.pair
      ((Computable.fst.comp (Computable.unpair.comp Computable.snd)).pair
        (Computable.snd.comp (Computable.unpair.comp Computable.snd))))
  obtain ⟨cv0, hcv0⟩ := Nat.Partrec.Code.exists_code.1 hvfn.partrec
  obtain ⟨cm0, hcm0⟩ := Nat.Partrec.Code.exists_code.1 hmfn.partrec
  obtain ⟨cd0, hcd0⟩ := Nat.Partrec.Code.exists_code.1 hd.partrec
  have hcur_v : Computable (fun e : ℕ ↦ Nat.Partrec.Code.curry cv0 e) :=
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cv0) Primrec.id).to_comp
  have hcur_m : Computable (fun e : ℕ ↦ Nat.Partrec.Code.curry cm0 e) :=
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cm0) Primrec.id).to_comp
  have hcur_d : Computable (fun e : ℕ ↦ Nat.Partrec.Code.curry cd0 e) :=
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cd0) Primrec.id).to_comp
  refine ⟨fun e ↦ ⟨encode (Nat.Partrec.Code.curry cv0 e),
      encode (Nat.Partrec.Code.curry cm0 e),
      encode (Nat.Partrec.Code.curry cd0 e)⟩, ?_, fun e ↦ ?_⟩
  · have hpair : Computable (fun e : ℕ ↦
        (encode (Nat.Partrec.Code.curry cv0 e),
         encode (Nat.Partrec.Code.curry cm0 e),
         encode (Nat.Partrec.Code.curry cd0 e))) :=
      (Computable.encode.comp hcur_v).pair
        ((Computable.encode.comp hcur_m).pair (Computable.encode.comp hcur_d))
    exact Computable.encode_iff.mp (hpair.of_eq fun _ ↦ rfl)
  · refine ⟨fun v ↦ ?_, fun u v ↦ ?_, fun v ↦ ?_, hloc e⟩
    · refine ⟨cond (decide (v ∈ (F e).verts)) 1 0, ?_, by
        by_cases h : v ∈ (F e).verts <;> simp [h]⟩
      rw [← Nat.Partrec.Code.ofNatCode_eq, ofNat_encode, Nat.Partrec.Code.eval_curry]
      simp [congrFun hcv0 (Nat.pair e v)]
    · rw [← Nat.Partrec.Code.ofNatCode_eq, ofNat_encode, Nat.Partrec.Code.eval_curry,
        congrFun hcm0 (Nat.pair e (Nat.pair u v))]
      simp
    · rw [← Nat.Partrec.Code.ofNatCode_eq, ofNat_encode, Nat.Partrec.Code.eval_curry]
      simp [congrFun hcd0 (Nat.pair e v)]

end ComputableGraphs

/-! ### 3. Degree and Oracle Reducibility Bridges, Infinite Simple Paths -/

section ComputabilityBridges

/-- **Shoenfield's Limit Lemma** (Theorem 2.1): a set `A ⊆ ℕ` is
`Δ₂⁰` (`A ≤ᵀ ∅'`) if and only if it admits a `{0, 1}`-valued computable approximation
`f : ℕ → ℕ → ℕ` converging pointwise to `A.indicator 1` (with finitely many mind changes). -/
theorem shoenfield_limit_lemma (A : Set ℕ) :
    TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 (· ∈ A) ↔
      ∃ f : ℕ → ℕ → ℕ, Computable₂ (fun s n ↦ f n s) ∧ (∀ n s, f n s = 0 ∨ f n s = 1) ∧
        ∀ n, ({s | f n s ≠ f n (s + 1)}).Finite ∧
          ∃ S, ∀ s ≥ S, (f n s = 1 ↔ n ∈ A) := by
  rw [PaperLib.ArithmeticalHierarchy.isDelta_two_empty_mem_iff_exists_converges]
  constructor
  · rintro ⟨f, hfcomp, hconv⟩
    rw [TauCeti.Approximation.converges_iff_forall_exists] at hconv
    refine ⟨fun n s ↦ if f s n = 1 then 1 else 0, ?_, fun n s ↦ by dsimp only; split_ifs <;> simp,
      fun n ↦ ?_⟩
    · have hfn : Computable fun x : ℕ ↦ if x = 1 then (1 : ℕ) else 0 :=
        (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
          (Primrec.const 1) (Primrec.const 0)).to_comp
      exact hfn.comp hfcomp
    · obtain ⟨S, hS⟩ := hconv n
      refine ⟨Set.Finite.subset (Set.finite_lt_nat S) fun s hs ↦ ?_, S, fun s hs ↦ ?_⟩
      · by_contra hle
        have h1 : S ≤ s := Nat.le_of_not_lt hle
        have h2 : S ≤ s + 1 := Nat.le_succ_of_le h1
        change (if f s n = 1 then 1 else 0) ≠ (if f (s + 1) n = 1 then 1 else 0) at hs
        rw [hS s h1, hS (s + 1) h2] at hs
        exact hs rfl
      · dsimp only
        rw [hS s hs]
        by_cases hn : n ∈ A <;> simp [hn]
  · rintro ⟨f, hfcomp, h01, hlim⟩
    refine ⟨fun s n ↦ f n s, hfcomp, ?_⟩
    rw [TauCeti.Approximation.converges_iff_forall_exists]
    intro n
    obtain ⟨_, S, hS⟩ := hlim n
    refine ⟨S, fun s hs ↦ ?_⟩
    specialize hS s hs
    by_cases hn : n ∈ A
    · simp [hn, hS.mpr hn]
    · have hne : f n s ≠ 1 := fun h ↦ hn (hS.mp h)
      rcases h01 n s with h0 | h1
      · simp [hn, h0]
      · exact absurd h1 hne

/-- If `{x | p x}.indicator 1` is `ComputableIn {O.oracle}`, then the membership set `{x | p x}`
(when `α = ℕ`) is Turing reducible to `O`. -/
theorem turingReducible_of_computableIn_indicator {A O : Set ℕ}
    (h : ComputableIn {O.oracle} (A.indicator (1 : ℕ → ℕ))) :
    A.oracle ≤ᵀ O.oracle :=
  (Set.turingReducible_iff_computableIn_indicator A O.oracle).mpr h

/-- Predicate version: if `b : α → Bool` decides `p` and is computable relative to `O.oracle`,
then `(toNat {x | p x}).oracle ≤ᵀ O.oracle`. -/
theorem turingReducible_encodable_of_computableIn_bool {α : Type*} [Primcodable α]
    {p : α → Prop} {b : α → Bool} {O : Set ℕ}
    (hb : ComputableIn {O.oracle} b) (hpb : ∀ x, b x = true ↔ p x) :
    ({n : ℕ | ∃ x : α, encode x = n ∧ p x}).oracle ≤ᵀ O.oracle := by
  classical
  refine (Set.turingReducible_iff_computableIn_indicator _ O.oracle).mpr ?_
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    have hdec : ComputableIn {O.oracle} (fun n : ℕ ↦
        match decode₂ (α := α) n with
        | none => (0 : ℕ)
        | some x => cond (b x) 1 0) := by
      have hget : ComputableIn {O.oracle} (fun n : ℕ ↦
          cond (b ((decode₂ (α := α) n).getD a₀)) (1 : ℕ) 0) :=
        ((Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp
          (hb.comp (Primrec.option_getD.comp Primrec.decode₂
            (Primrec.const a₀)).computableIn))
      have hcond := Nat.RecursiveIn.cond
        (Primrec.option_isSome.comp Primrec.decode₂ : Primrec fun n : ℕ ↦
          (decode₂ (α := α) n).isSome).computableIn
        (RecursiveIn.iff_nat.1 hget)
        (Nat.Primrec.const 0).recursiveIn
      refine RecursiveIn.iff_nat.2 (hcond.of_eq fun n ↦ ?_)
      cases e : decode₂ (α := α) n <;> simp [e]
    refine hdec.of_eq fun n ↦ ?_
    cases h : decode₂ (α := α) n with
    | none =>
      simp only [h, Set.indicator, Set.mem_ofPred_eq]
      split_ifs with hex
      · obtain ⟨x, hx, _⟩ := hex
        have h' : decode₂ (α := α) n = some x := hx ▸ encodek₂ x
        rw [h] at h'; cases h'
      · rfl
    | some x =>
      have hxn : encode x = n := Encodable.decode₂_eq_some.mp h
      by_cases hbx : b x = true
      · have hpx : p x := (hpb x).mp hbx
        simp only [h, hbx, Bool.cond_true, Set.indicator, Set.mem_ofPred_eq]
        split_ifs with hex
        · rfl
        · exact absurd ⟨x, hxn, hpx⟩ hex
      · have hnpx : ¬ p x := fun hpx ↦ hbx ((hpb x).mpr hpx)
        simp only [h, hbx, Bool.cond_false, Set.indicator, Set.mem_ofPred_eq]
        split_ifs with hex
        · obtain ⟨y, hy, hpy⟩ := hex
          have : y = x := encode_injective (hy.trans hxn.symm)
          exact absurd (this ▸ hpy) hnpx
        · rfl
  · have hemp : {n : ℕ | ∃ x : α, encode x = n ∧ p x} = ∅ := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro x; exact False.elim (hα ⟨x⟩)
    rw [hemp]
    exact (Computable.const 0).computableIn.of_eq fun n ↦ by simp

/-- The set `Path(G)` of finite sequences of vertices `[v₀, ..., vₙ]` in a simple graph `G`
extending to an infinite simple path (`SimpleGraph.Ray`) in `G`. -/
def ExtensiblePaths {V : Type*} (G : SimpleGraph V) : Set (List V) :=
  {l : List V | ∃ r : G.Ray, l <+: (List.ofFn fun i : Fin l.length ↦ r.1 i.1) ∧ l ≠ []}

/-- Explicit characterization of `ExtensiblePaths G`: non-empty finite prefixes of rays. -/
theorem mem_extensiblePaths_iff {V : Type*} {G : SimpleGraph V} {l : List V} :
    l ∈ ExtensiblePaths G ↔ ∃ r : G.Ray, l ≠ [] ∧ ∀ i (hi : i < l.length), r.1 i = l[i] := by
  simp only [ExtensiblePaths, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hpre, hne⟩
    refine ⟨r, hne, fun i hi ↦ ?_⟩
    have htake := List.prefix_iff_eq_take.mp hpre
    have hlen : (List.ofFn fun i : Fin l.length ↦ r.1 i.1).length = l.length := by simp
    have htake2 : List.take l.length (List.ofFn fun i : Fin l.length ↦ r.1 i.1) =
        List.ofFn fun i : Fin l.length ↦ r.1 i.1 := by
      simp [hlen]
    have : l = List.ofFn fun i : Fin l.length ↦ r.1 i.1 := htake.trans htake2
    have hi' := congrArg (fun xs : List V ↦ xs[i]?) this
    simpa [hi] using hi'.symm
  · rintro ⟨r, hne, hall⟩
    refine ⟨r, List.prefix_iff_eq_take.mpr ?_, hne⟩
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp only [List.getElem_take, List.getElem_ofFn]
    exact (hall i hi₁).symm

/-- Predicate asserting that an infinite ray `r : G.Ray` is geodesic (shortest-path preserving). -/
def IsGeodesicRay {V : Type*} (G : SimpleGraph V) (r : G.Ray) : Prop :=
  ∀ m n : ℕ, m ≤ n → G.edist (r.1 m) (r.1 n) = (n - m : ℕ)

theorem isGeodesicRay_def {V : Type*} (G : SimpleGraph V) (r : G.Ray) :
    IsGeodesicRay G r ↔ ∀ m n : ℕ, m ≤ n → G.edist (r.1 m) (r.1 n) = (n - m : ℕ) := Iff.rfl

end ComputabilityBridges

end Papers.arxiv_2409_03113
