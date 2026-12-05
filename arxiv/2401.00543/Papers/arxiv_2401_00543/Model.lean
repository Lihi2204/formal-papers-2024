module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Pelekis, "A binomial random
   multigraph", arXiv:2401.00543 (v1), https://arxiv.org/abs/2401.00543. Original paper copyright
   (c) 2023 Christos Pelekis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Sym.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Binomial Random Multigraphs: Core Model and Multi-Hypergraphs

This module formalizes the foundational objects from Section 1.1–1.2 of Christos Pelekis,
*A binomial random multigraph* (`arXiv:2401.00543v1`):

- Finite loopless multigraphs on `Fin n` (`Multigraph n := EdgePair n → ℕ`, where
  `EdgePair n := {e : Sym2 (Fin n) // ¬ e.IsDiag}`), together with the underlying simple graph
  `Multigraph.toSimpleGraph`, vertex degrees, emptiness, edge existence, simplicity, completeness,
  isolation, connectivity, triangle counts, and monotone/non-trivial multigraph properties.
- Finite multi-hypergraphs on `Fin n` with hyperedge cardinalities `≥ 2` (`HypergraphM n`),
  together with multiplicity `m(H; ℋ)`, subset degree `deg_ℋ(A)`, `k`-uniformity, simplicity,
  `m`-fold repetition `ℋ^{(×m)}`, and the complete `k`-uniform hypergraph `binom([n], k)`.
- The binomial random multigraph law `G(n, p; ℋ)` as an honest probability measure on
  `Multigraph n`: for each hyperedge `H ∈ ℋ`, independently choose a doubleton
  `D ∈ binom(H, 2)` uniformly at random and include an edge between the two vertices of `D`
  with probability `p`.

## Main declarations

- `EdgePair`, `EdgePair.mk'`, `EdgePair.toFinset`, `Multigraph`, `Multigraph.empty`,
  `Multigraph.complete`, `Multigraph.singleEdge`, `Multigraph.addEdge`, `Multigraph.totalEdges`,
  `Multigraph.degree`, `Multigraph.toSimpleGraph`, `Multigraph.ofSimpleGraph`,
  `Multigraph.IsEmpty`, `Multigraph.HasEdge`, `Multigraph.IsSimple`, `Multigraph.IsComplete`,
  `Multigraph.IsIsolated`, `Multigraph.HasNoIsolated`, `Multigraph.IsConnected`,
  `Multigraph.HasTriangleAt`, `Multigraph.triangleCount`, `Multigraph.IsMonotoneIncreasing`,
  `Multigraph.IsMonotoneDecreasing`, `Multigraph.IsNonTrivial`.
- `HypergraphM`, `HypergraphM.card`, `HypergraphM.multiplicity`, `HypergraphM.subsetDeg`,
  `HypergraphM.vertexDeg`, `HypergraphM.IsSimple`, `HypergraphM.IsUniform`,
  `HypergraphM.empty`, `HypergraphM.add`, `HypergraphM.cons`, `HypergraphM.ofFinset`,
  `HypergraphM.repeatMul`, `HypergraphM.completeUniform`, `HypergraphM.doubletons`.
- `HypergraphM.hyperedgeTrialLaw`, `HypergraphM.pairTrialLaw`, `HypergraphM.multigraphConv`,
  `HypergraphM.binomialMultigraph`, `HypergraphM.binomialMultigraph_cons`,
  `HypergraphM.binomialMultigraph_add`, `HypergraphM.map_sum_pi_hyperedgeTrialLaw`.

## Source correspondence

- `main.tex` (`arXiv:2401.00543v1`):
  - Section 1.1–1.2: `Multigraph`, `HypergraphM`, `binomialMultigraph`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal unitInterval ProbabilityTheory

namespace Papers.arxiv_2401_00543

/-! ### 1. Non-diagonal unordered pairs and finite loopless multigraphs -/

/-- A non-diagonal unordered pair of vertices on `Fin n`, i.e., an element of `binom([n], 2)`. -/
abbrev EdgePair (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Construct an `EdgePair n` from two distinct vertices `u ≠ v`. -/
def EdgePair.mk' {n : ℕ} {u v : Fin n} (h : u ≠ v) : EdgePair n :=
  ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using h⟩

/-- Definitional unfolding of `EdgePair.mk'`. -/
lemma EdgePair.mk'_def {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    EdgePair.mk' h = ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using h⟩ := rfl

/-- The underlying unordered pair of `EdgePair.mk'`. -/
@[simp, grind =] lemma EdgePair.val_mk' {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    (EdgePair.mk' h).1 = s(u, v) := rfl

/-- Membership of a vertex in an `EdgePair`. -/
def EdgePair.mem {n : ℕ} (v : Fin n) (e : EdgePair n) : Prop := v ∈ e.1

/-- Definitional unfolding of `EdgePair.mem`. -/
lemma EdgePair.mem_def {n : ℕ} (v : Fin n) (e : EdgePair n) : e.mem v = (v ∈ e.1) := rfl

@[simp, grind =] lemma EdgePair.mem_iff {n : ℕ} (v : Fin n) (e : EdgePair n) :
    e.mem v ↔ v ∈ e.1 := Iff.rfl

/-- Decidability of vertex membership in an `EdgePair`. -/
instance {n : ℕ} (v : Fin n) (e : EdgePair n) : Decidable (e.mem v) :=
  inferInstanceAs (Decidable (v ∈ e.1))

/-- Convert an `EdgePair n` to its `2`-element `Finset (Fin n)`. -/
def EdgePair.toFinset {n : ℕ} (e : EdgePair n) : Finset (Fin n) :=
  Finset.univ.filter (fun v ↦ v ∈ e.1)

/-- Definitional unfolding of `EdgePair.toFinset`. -/
lemma EdgePair.toFinset_def {n : ℕ} (e : EdgePair n) :
    e.toFinset = Finset.univ.filter (fun v ↦ v ∈ e.1) := rfl

/-- Membership in `e.toFinset` is membership in `e.1`. -/
@[simp, grind =] lemma EdgePair.mem_toFinset {n : ℕ} (e : EdgePair n) (v : Fin n) :
    v ∈ e.toFinset ↔ v ∈ e.1 := by
  simp [EdgePair.toFinset]

/-- `EdgePair.toFinset` of `EdgePair.mk' h` is `{u, v}`. -/
@[simp] lemma EdgePair.toFinset_mk' {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    (EdgePair.mk' h).toFinset = {u, v} := by
  ext w
  simp [Sym2.mem_iff]

/-- The `Finset` of an `EdgePair` has cardinality `2`. -/
@[simp, grind =] lemma EdgePair.card_toFinset {n : ℕ} (e : EdgePair n) : e.toFinset.card = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
    have hset : EdgePair.toFinset ⟨s(u, v), he⟩ = {u, v} := by
      ext w
      simp [EdgePair.toFinset, Sym2.mem_iff]
    rw [hset, Finset.card_pair huv]

/-- `EdgePair.toFinset` is injective. -/
lemma EdgePair.toFinset_injective {n : ℕ} : Function.Injective (EdgePair.toFinset (n := n)) := by
  intro e₁ e₂ h
  apply Subtype.ext
  ext v
  have hv := Finset.ext_iff.mp h v
  simpa [EdgePair.mem_toFinset] using hv

/-- The number of non-diagonal pairs on `Fin n` is `n.choose 2`. -/
lemma card_edgePair (n : ℕ) : Fintype.card (EdgePair n) = n.choose 2 := by
  simpa [Fintype.card_fin] using (@Sym2.card_subtype_not_diag (Fin n) _ _)

/-- A finite loopless multigraph on `Fin n`, specified by the non-negative integer multiplicity
of edges between each unordered pair of distinct vertices. -/
abbrev Multigraph (n : ℕ) := EdgePair n → ℕ

namespace Multigraph

/-- The empty multigraph on `Fin n` (zero edges between every pair of vertices). -/
def empty (n : ℕ) : Multigraph n := fun _ ↦ 0

/-- Definitional unfolding of `Multigraph.empty`. -/
lemma empty_def (n : ℕ) : empty n = fun _ ↦ 0 := rfl

/-- The complete simple graph on `Fin n` viewed as a multigraph (one edge per pair). -/
def complete (n : ℕ) : Multigraph n := fun _ ↦ 1

/-- Definitional unfolding of `Multigraph.complete`. -/
lemma complete_def (n : ℕ) : complete n = fun _ ↦ 1 := rfl

/-- The multigraph consisting of a single edge on pair `e`. -/
def singleEdge {n : ℕ} (e : EdgePair n) : Multigraph n :=
  Pi.single e 1

/-- Definitional unfolding of `Multigraph.singleEdge`. -/
lemma singleEdge_def {n : ℕ} (e : EdgePair n) : singleEdge e = Pi.single e 1 := rfl

/-- Adding one edge on pair `e` to a multigraph `G`. -/
def addEdge {n : ℕ} (G : Multigraph n) (e : EdgePair n) : Multigraph n :=
  G + singleEdge e

/-- Definitional unfolding of `Multigraph.addEdge`. -/
lemma addEdge_def {n : ℕ} (G : Multigraph n) (e : EdgePair n) :
    addEdge G e = G + singleEdge e := rfl

/-- The multiplicity of an edge pair `e` in `empty n` is `0`. -/
@[simp, grind =] lemma empty_apply (n : ℕ) (e : EdgePair n) : empty n e = 0 := rfl

/-- The multiplicity of an edge pair `e` in `complete n` is `1`. -/
@[simp, grind =] lemma complete_apply (n : ℕ) (e : EdgePair n) : complete n e = 1 := rfl

/-- Evaluation of `singleEdge e` at `e'`. -/
@[simp, grind =] lemma singleEdge_apply {n : ℕ} (e e' : EdgePair n) :
    singleEdge e e' = if e' = e then 1 else 0 := by
  simp [singleEdge, Pi.single_apply]

/-- Evaluation of `addEdge G e` at `e'`. -/
@[simp, grind =] lemma addEdge_apply {n : ℕ} (G : Multigraph n) (e e' : EdgePair n) :
    addEdge G e e' = G e' + if e' = e then 1 else 0 := by
  simp [addEdge]

/-- The total number of edges (counted with multiplicity) in a multigraph `G`. -/
def totalEdges {n : ℕ} (G : Multigraph n) : ℕ := ∑ e : EdgePair n, G e

/-- Definitional unfolding of `Multigraph.totalEdges`. -/
lemma totalEdges_def {n : ℕ} (G : Multigraph n) : totalEdges G = ∑ e : EdgePair n, G e := rfl

/-- Total edges of `empty n` is `0`. -/
@[simp] lemma totalEdges_empty (n : ℕ) : totalEdges (empty n) = 0 := by
  simp [totalEdges]

/-- Total edges of `singleEdge e` is `1`. -/
@[simp] lemma totalEdges_singleEdge {n : ℕ} (e : EdgePair n) : totalEdges (singleEdge e) = 1 := by
  simp [totalEdges]

/-- Total edges is additive under pointwise addition of multigraphs. -/
@[simp] lemma totalEdges_add {n : ℕ} (G₁ G₂ : Multigraph n) :
    totalEdges (G₁ + G₂) = totalEdges G₁ + totalEdges G₂ := by
  simp [totalEdges, Finset.sum_add_distrib]

/-- The degree of a vertex `v` in a multigraph `G`: the sum of multiplicities of edges
incident to `v`. -/
def degree {n : ℕ} (G : Multigraph n) (v : Fin n) : ℕ :=
  ∑ e : EdgePair n with v ∈ e.1, G e

/-- Definitional unfolding of `Multigraph.degree`. -/
lemma degree_def {n : ℕ} (G : Multigraph n) (v : Fin n) :
    degree G v = ∑ e : EdgePair n with v ∈ e.1, G e := rfl

/-- Degree is additive under pointwise addition of multigraphs. -/
@[simp] lemma degree_add {n : ℕ} (G₁ G₂ : Multigraph n) (v : Fin n) :
    degree (G₁ + G₂) v = degree G₁ v + degree G₂ v := by
  simp [degree, Finset.sum_add_distrib]

/-- Degree of `singleEdge e` at vertex `v`. -/
@[simp] lemma degree_singleEdge {n : ℕ} (e : EdgePair n) (v : Fin n) :
    degree (singleEdge e) v = if v ∈ e.1 then 1 else 0 := by
  unfold degree
  rw [Finset.sum_filter]
  simp only [singleEdge_apply]
  split_ifs with hv
  · rw [Finset.sum_eq_single e]
    · simp [hv]
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero]
    intro b _
    split_ifs with hb hbe
    · exfalso; exact hv (hbe ▸ hb)
    · rfl
    · rfl

/-- Degree in `empty n` is `0`. -/
@[simp] lemma degree_empty (n : ℕ) (v : Fin n) : degree (empty n) v = 0 := by
  simp [degree]

/-- The underlying simple graph of a multigraph `G` (two distinct vertices are adjacent iff
there is at least one edge between them). -/
def toSimpleGraph {n : ℕ} (G : Multigraph n) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, 1 ≤ G (EdgePair.mk' h)
  symm := ⟨by
    intro u v ⟨h, hG⟩
    refine ⟨h.symm, ?_⟩
    have heq : EdgePair.mk' h.symm = EdgePair.mk' h := by
      apply Subtype.ext; exact Sym2.eq_swap
    rwa [heq]⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ h rfl⟩

/-- Adjacency in `G.toSimpleGraph` between distinct vertices `u ≠ v`. -/
@[simp] lemma toSimpleGraph_adj_iff {n : ℕ} (G : Multigraph n) {u v : Fin n} (h : u ≠ v) :
    G.toSimpleGraph.Adj u v ↔ 1 ≤ G (EdgePair.mk' h) := by
  simp [toSimpleGraph, h]

/-- `toSimpleGraph` of `empty n` is `⊥`. -/
@[simp] lemma toSimpleGraph_empty (n : ℕ) : (empty n).toSimpleGraph = ⊥ := by
  ext u v
  by_cases h : u = v
  · subst h; simp
  · simp [toSimpleGraph_adj_iff _ h]

/-- `toSimpleGraph` of `complete n` is `⊤`. -/
@[simp] lemma toSimpleGraph_complete (n : ℕ) : (complete n).toSimpleGraph = ⊤ := by
  ext u v
  by_cases h : u = v
  · subst h; simp
  · simp [h]

/-- `toSimpleGraph` is monotone with respect to pointwise order on multigraphs. -/
lemma toSimpleGraph_mono {n : ℕ} {G₁ G₂ : Multigraph n} (h : G₁ ≤ G₂) :
    G₁.toSimpleGraph ≤ G₂.toSimpleGraph := by
  rintro u v ⟨huv, h1⟩
  exact ⟨huv, h1.trans (h _)⟩

/-- Embed a simple graph `H : SimpleGraph (Fin n)` into `Multigraph n` as a `0`/`1`-valued
multigraph. -/
noncomputable def ofSimpleGraph {n : ℕ} (H : SimpleGraph (Fin n)) : Multigraph n :=
  fun e ↦ by
    classical
    exact if e.1 ∈ H.edgeSet then 1 else 0

/-- Evaluation of `Multigraph.ofSimpleGraph H` at an edge pair `e`. -/
@[simp, grind =] lemma ofSimpleGraph_apply {n : ℕ} (H : SimpleGraph (Fin n)) (e : EdgePair n)
    [Decidable (e.1 ∈ H.edgeSet)] :
    ofSimpleGraph H e = if e.1 ∈ H.edgeSet then 1 else 0 := by
  classical
  simp only [ofSimpleGraph]
  congr

/-- Round-trip: `(ofSimpleGraph H).toSimpleGraph = H`. -/
@[simp] lemma toSimpleGraph_ofSimpleGraph {n : ℕ} (H : SimpleGraph (Fin n)) :
    (ofSimpleGraph H).toSimpleGraph = H := by
  classical
  ext u v
  by_cases huv : u = v
  · subst huv; simp [toSimpleGraph]
  · rw [toSimpleGraph_adj_iff _ huv]
    simp only [ofSimpleGraph]
    split_ifs with h
    · simpa using h
    · simpa using h

/-- A multigraph `G` is empty iff it has no edges (`G = empty n`). -/
def IsEmpty {n : ℕ} (G : Multigraph n) : Prop := ∀ e : EdgePair n, G e = 0

/-- Definitional characterization of `Multigraph.IsEmpty`. -/
@[simp, grind =] lemma isEmpty_iff {n : ℕ} (G : Multigraph n) :
    G.IsEmpty ↔ ∀ e : EdgePair n, G e = 0 := Iff.rfl

/-- `G` is empty iff `G = empty n`. -/
lemma isEmpty_iff_eq_empty {n : ℕ} (G : Multigraph n) : G.IsEmpty ↔ G = empty n := by
  constructor
  · intro h; ext e; exact h e
  · rintro rfl e; rfl

/-- `G` is empty iff `totalEdges G = 0`. -/
lemma isEmpty_iff_totalEdges_eq_zero {n : ℕ} (G : Multigraph n) :
    G.IsEmpty ↔ G.totalEdges = 0 := by
  simp [IsEmpty, totalEdges, Finset.sum_eq_zero_iff]

/-- `G` is empty iff its underlying simple graph is `⊥`. -/
lemma isEmpty_iff_toSimpleGraph_eq_bot {n : ℕ} (G : Multigraph n) :
    G.IsEmpty ↔ G.toSimpleGraph = ⊥ := by
  constructor
  · intro h
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp [toSimpleGraph_adj_iff _ huv, h _]
  · intro h ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
      have hnadj : ¬ G.toSimpleGraph.Adj u v := by rw [h]; simp
      rw [toSimpleGraph_adj_iff _ huv] at hnadj
      have : G (EdgePair.mk' huv) = 0 := by omega
      exact this

/-- A multigraph `G` is non-empty (has at least one edge). -/
def HasEdge {n : ℕ} (G : Multigraph n) : Prop := ∃ e : EdgePair n, 1 ≤ G e

/-- Definitional characterization of `Multigraph.HasEdge`. -/
@[simp, grind =] lemma hasEdge_iff {n : ℕ} (G : Multigraph n) :
    G.HasEdge ↔ ∃ e : EdgePair n, 1 ≤ G e := Iff.rfl

/-- `HasEdge G` is the negation of `IsEmpty G`. -/
lemma hasEdge_iff_not_isEmpty {n : ℕ} (G : Multigraph n) : G.HasEdge ↔ ¬ G.IsEmpty := by
  simp only [HasEdge, IsEmpty, not_forall, Nat.one_le_iff_ne_zero]

/-- `HasEdge G` iff `G.toSimpleGraph ≠ ⊥`. -/
lemma hasEdge_iff_toSimpleGraph_ne_bot {n : ℕ} (G : Multigraph n) :
    G.HasEdge ↔ G.toSimpleGraph ≠ ⊥ := by
  rw [hasEdge_iff_not_isEmpty, isEmpty_iff_toSimpleGraph_eq_bot]

/-- A multigraph `G` is simple iff every pair of distinct vertices has at most one edge. -/
def IsSimple {n : ℕ} (G : Multigraph n) : Prop := ∀ e : EdgePair n, G e ≤ 1

/-- Definitional characterization of `Multigraph.IsSimple`. -/
@[simp, grind =] lemma isSimple_iff {n : ℕ} (G : Multigraph n) :
    G.IsSimple ↔ ∀ e : EdgePair n, G e ≤ 1 := Iff.rfl

/-- Every `ofSimpleGraph H` is a simple multigraph. -/
lemma isSimple_ofSimpleGraph {n : ℕ} (H : SimpleGraph (Fin n)) :
    (ofSimpleGraph H).IsSimple := by
  classical
  intro e
  by_cases he : e.1 ∈ H.edgeSet <;> simp [he]

/-- `G` is simple iff `ofSimpleGraph G.toSimpleGraph = G`. -/
lemma ofSimpleGraph_toSimpleGraph_of_isSimple {n : ℕ} {G : Multigraph n} (hG : G.IsSimple) :
    ofSimpleGraph G.toSimpleGraph = G := by
  classical
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
    have h1 := hG (EdgePair.mk' huv)
    change (if s(u, v) ∈ G.toSimpleGraph.edgeSet then 1 else 0) = G (EdgePair.mk' huv)
    by_cases hadj : s(u, v) ∈ G.toSimpleGraph.edgeSet
    · have hge : 1 ≤ G (EdgePair.mk' huv) :=
        (toSimpleGraph_adj_iff G huv).mp (by simpa using hadj)
      simp only [hadj, ↓reduceIte]; omega
    · have hlt : ¬ 1 ≤ G (EdgePair.mk' huv) := by
        intro hle
        exact hadj (by simpa using (toSimpleGraph_adj_iff G huv).mpr hle)
      simp only [hadj, ↓reduceIte]; omega

/-- A multigraph `G` is complete (all pairs of distinct vertices are joined by at least one
edge). -/
def IsComplete {n : ℕ} (G : Multigraph n) : Prop := ∀ e : EdgePair n, 1 ≤ G e

/-- Definitional characterization of `Multigraph.IsComplete`. -/
@[simp, grind =] lemma isComplete_iff {n : ℕ} (G : Multigraph n) :
    G.IsComplete ↔ ∀ e : EdgePair n, 1 ≤ G e := Iff.rfl

/-- `G` is complete iff its underlying simple graph is `⊤`. -/
lemma isComplete_iff_toSimpleGraph_eq_top {n : ℕ} (G : Multigraph n) :
    G.IsComplete ↔ G.toSimpleGraph = ⊤ := by
  constructor
  · intro h
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp [h _, huv]
  · intro h ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
      have hadj : G.toSimpleGraph.Adj u v := by rw [h]; exact huv
      exact (toSimpleGraph_adj_iff G huv).mp hadj

/-- A vertex `v` is isolated in `G` iff `degree G v = 0`. -/
def IsIsolated {n : ℕ} (G : Multigraph n) (v : Fin n) : Prop := G.degree v = 0

/-- Definitional characterization of `Multigraph.IsIsolated`. -/
@[simp, grind =] lemma isIsolated_iff {n : ℕ} (G : Multigraph n) (v : Fin n) :
    G.IsIsolated v ↔ G.degree v = 0 := Iff.rfl

/-- `G` has no isolated vertices. -/
def HasNoIsolated {n : ℕ} (G : Multigraph n) : Prop := ∀ v : Fin n, ¬ G.IsIsolated v

/-- Definitional characterization of `Multigraph.HasNoIsolated`. -/
@[simp, grind =] lemma hasNoIsolated_iff {n : ℕ} (G : Multigraph n) :
    G.HasNoIsolated ↔ ∀ v : Fin n, ¬ G.IsIsolated v := Iff.rfl

/-- `G` is connected iff its underlying simple graph is connected. -/
def IsConnected {n : ℕ} (G : Multigraph n) : Prop := G.toSimpleGraph.Connected

/-- Definitional characterization of `Multigraph.IsConnected`. -/
@[simp, grind =] lemma isConnected_iff {n : ℕ} (G : Multigraph n) :
    G.IsConnected ↔ G.toSimpleGraph.Connected := Iff.rfl

/-- A triplet `T : Finset (Fin n)` of cardinality `3` forms a triangle in `G` iff every
pair of distinct vertices in `T` is joined by at least one edge. -/
def HasTriangleAt {n : ℕ} (G : Multigraph n) (T : Finset (Fin n)) : Prop :=
  T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, ∀ h : u ≠ v, 1 ≤ G (EdgePair.mk' h)

/-- Definitional characterization of `Multigraph.HasTriangleAt`. -/
lemma hasTriangleAt_def {n : ℕ} (G : Multigraph n) (T : Finset (Fin n)) :
    G.HasTriangleAt T =
      (T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, ∀ h : u ≠ v, 1 ≤ G (EdgePair.mk' h)) := rfl

/-- Decidability of triangle membership `G.HasTriangleAt T`. -/
instance {n : ℕ} (G : Multigraph n) (T : Finset (Fin n)) : Decidable (G.HasTriangleAt T) := by
  unfold HasTriangleAt; infer_instance

/-- The number of triangles in a multigraph `G` on `Fin n`. -/
def triangleCount {n : ℕ} (G : Multigraph n) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun T ↦ G.HasTriangleAt T)).card

/-- Definitional unfolding of `Multigraph.triangleCount`. -/
lemma triangleCount_def {n : ℕ} (G : Multigraph n) :
    G.triangleCount =
      (((Finset.univ : Finset (Fin n)).powersetCard 3).filter
        (fun T ↦ G.HasTriangleAt T)).card := rfl

/-- A multigraph property `P : Set (Multigraph n)` is monotone increasing if adding an edge
preserves `P` (equivalently, `P` is upward-closed under pointwise `≤`). -/
def IsMonotoneIncreasing {n : ℕ} (P : Set (Multigraph n)) : Prop :=
  ∀ ⦃G₁ G₂ : Multigraph n⦄, G₁ ≤ G₂ → G₁ ∈ P → G₂ ∈ P

/-- Definitional characterization of `Multigraph.IsMonotoneIncreasing`. -/
@[simp, grind =] lemma isMonotoneIncreasing_iff {n : ℕ} (P : Set (Multigraph n)) :
    IsMonotoneIncreasing P ↔ ∀ ⦃G₁ G₂ : Multigraph n⦄, G₁ ≤ G₂ → G₁ ∈ P → G₂ ∈ P := Iff.rfl

/-- Equivalence between upward-closure and closure under single-edge addition. -/
lemma isMonotoneIncreasing_iff_addEdge {n : ℕ} (P : Set (Multigraph n)) :
    IsMonotoneIncreasing P ↔ ∀ ⦃G : Multigraph n⦄ (e : EdgePair n), G ∈ P → G.addEdge e ∈ P := by
  constructor
  · intro h G e hG
    apply h _ hG
    intro e'
    simp
  · intro h G₁ G₂ hle hG₁
    have hdiff : ∀ k : ℕ, ∀ G : Multigraph n, G₁ ≤ G → (G - G₁).totalEdges = k → G ∈ P := by
      intro k
      induction k with
      | zero =>
        intro G hle' h0
        have heq : G = G₁ := by
          ext e
          have hsub : (G - G₁) e = 0 := (isEmpty_iff_totalEdges_eq_zero _).mpr h0 e
          have h1 : G₁ e ≤ G e := hle' e
          simp only [Pi.sub_apply] at hsub
          omega
        rwa [heq]
      | succ k ih =>
        intro G hle' hk
        have hne : ¬ (G - G₁).IsEmpty := by
          rw [isEmpty_iff_totalEdges_eq_zero]; omega
        rw [← hasEdge_iff_not_isEmpty] at hne
        obtain ⟨e, he⟩ := hne
        let G' : Multigraph n := fun e' ↦ if e' = e then G e' - 1 else G e'
        have hG'le : G₁ ≤ G' := by
          intro e'
          simp only [G']
          split_ifs with h'
          · subst h'
            have h1 : 1 ≤ G e' - G₁ e' := he
            omega
          · exact hle' e'
        have hadd : G'.addEdge e = G := by
          ext e'
          simp only [addEdge_apply, G']
          split_ifs with h'
          · subst h'
            have h1 : 1 ≤ G e' - G₁ e' := he
            omega
          · simp
        have htot : (G' - G₁).totalEdges = k := by
          have hsum : (G' - G₁).totalEdges + 1 = (G - G₁).totalEdges := by
            have hstep : G - G₁ = (G' - G₁) + singleEdge e := by
              ext e'
              simp only [Pi.sub_apply, Pi.add_apply, singleEdge_apply, G']
              split_ifs with h'
              · subst h'
                have h1 : 1 ≤ G e' - G₁ e' := he
                have h2 : G₁ e' ≤ G e' := hle' e'
                omega
              · simp
            rw [hstep, totalEdges_add, totalEdges_singleEdge]
          omega
        rw [← hadd]
        exact h e (ih G' hG'le htot)
    exact hdiff (G₂ - G₁).totalEdges G₂ hle rfl

/-- A multigraph property `P` is monotone decreasing iff its complement is monotone increasing. -/
def IsMonotoneDecreasing {n : ℕ} (P : Set (Multigraph n)) : Prop :=
  ∀ ⦃G₁ G₂ : Multigraph n⦄, G₁ ≤ G₂ → G₂ ∈ P → G₁ ∈ P

/-- Definitional characterization of `Multigraph.IsMonotoneDecreasing`. -/
@[simp, grind =] lemma isMonotoneDecreasing_iff {n : ℕ} (P : Set (Multigraph n)) :
    IsMonotoneDecreasing P ↔ ∀ ⦃G₁ G₂ : Multigraph n⦄, G₁ ≤ G₂ → G₂ ∈ P → G₁ ∈ P := Iff.rfl

/-- `P` is monotone decreasing iff `Pᶜ` is monotone increasing. -/
lemma isMonotoneDecreasing_iff_compl {n : ℕ} (P : Set (Multigraph n)) :
    IsMonotoneDecreasing P ↔ IsMonotoneIncreasing Pᶜ :=
  ⟨fun h _ _ hle h1 h2 ↦ h1 (h hle h2),
   fun h _ _ hle h2 ↦ by_contra fun hn ↦ h hle hn h2⟩

/-- A multigraph property `P` is non-trivial if the empty graph does not possess `P` while the
complete graph does possess `P`. -/
def IsNonTrivial {n : ℕ} (P : Set (Multigraph n)) : Prop :=
  empty n ∉ P ∧ complete n ∈ P

/-- Definitional characterization of `Multigraph.IsNonTrivial`. -/
@[simp, grind =] lemma isNonTrivial_iff {n : ℕ} (P : Set (Multigraph n)) :
    IsNonTrivial P ↔ empty n ∉ P ∧ complete n ∈ P := Iff.rfl

end Multigraph

/-! ### 2. Finite multi-hypergraphs on `Fin n` with hyperedge size `≥ 2` -/

/-- A finite multi-hypergraph on `Fin n` whose every hyperedge has cardinality at least `2`,
represented by a `Multiset` of vertex subsets (`Finset (Fin n)`) so hyperedges may appear
with multiplicity. -/
@[ext]
structure HypergraphM (n : ℕ) where
  /-- The multiset of hyperedges. -/
  edges : Multiset (Finset (Fin n))
  /-- Every hyperedge has cardinality at least `2`. -/
  card_ge_two : ∀ H ∈ edges, 2 ≤ H.card

namespace HypergraphM

/-- Discrete measurable space on `HypergraphM n`. -/
instance instMeasurableSpace (n : ℕ) : MeasurableSpace (HypergraphM n) := ⊤

/-- Discrete measurable space instance for `HypergraphM n`. -/
instance instDiscreteMeasurableSpace (n : ℕ) : DiscreteMeasurableSpace (HypergraphM n) :=
  ⟨fun _ ↦ trivial⟩

/-- The number of hyperedges (counted with multiplicity) in `ℋ`. -/
def card {n : ℕ} (ℋ : HypergraphM n) : ℕ := ℋ.edges.card

/-- Definitional unfolding of `HypergraphM.card`. -/
lemma card_def {n : ℕ} (ℋ : HypergraphM n) : ℋ.card = ℋ.edges.card := rfl

/-- Multiplicity `m(H; ℋ)` of a subset `H` in `ℋ`. -/
def multiplicity {n : ℕ} (ℋ : HypergraphM n) (H : Finset (Fin n)) : ℕ :=
  ℋ.edges.count H

/-- Definitional unfolding of `HypergraphM.multiplicity`. -/
lemma multiplicity_def {n : ℕ} (ℋ : HypergraphM n) (H : Finset (Fin n)) :
    ℋ.multiplicity H = ℋ.edges.count H := rfl

/-- Degree `deg_ℋ(A)` of a vertex subset `A` in `ℋ`: number of hyperedges containing `A`. -/
def subsetDeg {n : ℕ} (ℋ : HypergraphM n) (A : Finset (Fin n)) : ℕ :=
  (ℋ.edges.filter (fun H ↦ A ⊆ H)).card

/-- Definitional unfolding of `HypergraphM.subsetDeg`. -/
lemma subsetDeg_def {n : ℕ} (ℋ : HypergraphM n) (A : Finset (Fin n)) :
    ℋ.subsetDeg A = (ℋ.edges.filter (fun H ↦ A ⊆ H)).card := rfl

/-- Degree `deg_ℋ(v)` of a single vertex `v` in `ℋ`. -/
def vertexDeg {n : ℕ} (ℋ : HypergraphM n) (v : Fin n) : ℕ :=
  (ℋ.edges.filter (fun H ↦ v ∈ H)).card

/-- Definitional unfolding of `HypergraphM.vertexDeg`. -/
lemma vertexDeg_def {n : ℕ} (ℋ : HypergraphM n) (v : Fin n) :
    ℋ.vertexDeg v = (ℋ.edges.filter (fun H ↦ v ∈ H)).card := rfl

/-- `vertexDeg ℋ v = subsetDeg ℋ {v}`. -/
lemma vertexDeg_eq_subsetDeg {n : ℕ} (ℋ : HypergraphM n) (v : Fin n) :
    ℋ.vertexDeg v = ℋ.subsetDeg {v} := by
  simp [vertexDeg, subsetDeg]

/-- A hypergraph `ℋ` is simple if every hyperedge has multiplicity `1`. -/
def IsSimple {n : ℕ} (ℋ : HypergraphM n) : Prop := ℋ.edges.Nodup

/-- Definitional characterization of `HypergraphM.IsSimple`. -/
@[simp, grind =] lemma isSimple_iff {n : ℕ} (ℋ : HypergraphM n) :
    ℋ.IsSimple ↔ ℋ.edges.Nodup := Iff.rfl

/-- A hypergraph `ℋ` is `k`-uniform if every hyperedge has cardinality `k`. -/
def IsUniform {n : ℕ} (ℋ : HypergraphM n) (k : ℕ) : Prop :=
  ∀ H ∈ ℋ.edges, H.card = k

/-- Definitional characterization of `HypergraphM.IsUniform`. -/
@[simp, grind =] lemma isUniform_iff {n : ℕ} (ℋ : HypergraphM n) (k : ℕ) :
    ℋ.IsUniform k ↔ ∀ H ∈ ℋ.edges, H.card = k := Iff.rfl

/-- Sub-hypergraph relation `ℋ₁ ⊆ ℋ₂` (multiset inclusion). -/
instance {n : ℕ} : HasSubset (HypergraphM n) := ⟨fun ℋ₁ ℋ₂ ↦ ℋ₁.edges ≤ ℋ₂.edges⟩

/-- Characterization of hypergraph inclusion `ℋ₁ ⊆ ℋ₂`. -/
@[simp, grind =] lemma subset_iff {n : ℕ} (ℋ₁ ℋ₂ : HypergraphM n) :
    ℋ₁ ⊆ ℋ₂ ↔ ℋ₁.edges ≤ ℋ₂.edges := Iff.rfl

/-- The empty hypergraph on `Fin n`. -/
def empty (n : ℕ) : HypergraphM n where
  edges := 0
  card_ge_two := by simp

/-- The edges of `empty n` are `0`. -/
@[simp] lemma empty_edges (n : ℕ) : (empty n).edges = 0 := rfl

/-- The cardinality of `empty n` is `0`. -/
@[simp] lemma card_empty (n : ℕ) : (empty n).card = 0 := rfl

/-- The union (multiset sum) of two hypergraphs on `Fin n`. -/
def add {n : ℕ} (ℋ₁ ℋ₂ : HypergraphM n) : HypergraphM n where
  edges := ℋ₁.edges + ℋ₂.edges
  card_ge_two := by
    intro H hH
    rcases Multiset.mem_add.mp hH with h1 | h2
    · exact ℋ₁.card_ge_two H h1
    · exact ℋ₂.card_ge_two H h2

/-- Edges of `ℋ₁.add ℋ₂`. -/
@[simp] lemma add_edges {n : ℕ} (ℋ₁ ℋ₂ : HypergraphM n) :
    (ℋ₁.add ℋ₂).edges = ℋ₁.edges + ℋ₂.edges := rfl

/-- Cardinality of `ℋ₁.add ℋ₂`. -/
@[simp] lemma card_add {n : ℕ} (ℋ₁ ℋ₂ : HypergraphM n) :
    (ℋ₁.add ℋ₂).card = ℋ₁.card + ℋ₂.card := by
  simp [card]

/-- Adjoining a single hyperedge `H` (with `2 ≤ H.card`) to `ℋ`. -/
def cons {n : ℕ} (H : Finset (Fin n)) (hH : 2 ≤ H.card) (ℋ : HypergraphM n) : HypergraphM n where
  edges := H ::ₘ ℋ.edges
  card_ge_two := by
    intro H' hH'
    rcases Multiset.mem_cons.mp hH' with rfl | h
    · exact hH
    · exact ℋ.card_ge_two H' h

/-- Edges of `ℋ.cons H hH`. -/
@[simp] lemma cons_edges {n : ℕ} (H : Finset (Fin n)) (hH : 2 ≤ H.card) (ℋ : HypergraphM n) :
    (ℋ.cons H hH).edges = H ::ₘ ℋ.edges := rfl

/-- Cardinality of `ℋ.cons H hH`. -/
@[simp] lemma card_cons {n : ℕ} (H : Finset (Fin n)) (hH : 2 ≤ H.card) (ℋ : HypergraphM n) :
    (ℋ.cons H hH).card = ℋ.card + 1 := by
  simp [card]

/-- Construct a simple hypergraph from a `Finset` of subsets of size `≥ 2`. -/
def ofFinset {n : ℕ} (S : Finset (Finset (Fin n))) (hS : ∀ H ∈ S, 2 ≤ H.card) :
    HypergraphM n where
  edges := S.val
  card_ge_two := fun H hH ↦ hS H hH

/-- Edges of `ofFinset S hS`. -/
@[simp] lemma ofFinset_edges {n : ℕ} (S : Finset (Finset (Fin n))) (hS : ∀ H ∈ S, 2 ≤ H.card) :
    (ofFinset S hS).edges = S.val := rfl

/-- Cardinality of `ofFinset S hS`. -/
@[simp] lemma card_ofFinset {n : ℕ} (S : Finset (Finset (Fin n))) (hS : ∀ H ∈ S, 2 ≤ H.card) :
    (ofFinset S hS).card = S.card := rfl

/-- `ℋ^{(×m)}`: the hypergraph obtained by repeating every hyperedge of `ℋ` `m` times. -/
def repeatMul {n : ℕ} (ℋ : HypergraphM n) (m : ℕ) : HypergraphM n where
  edges := m • ℋ.edges
  card_ge_two := by
    intro H hH
    exact ℋ.card_ge_two H (Multiset.mem_of_mem_nsmul hH)

/-- Edges of `ℋ.repeatMul m`. -/
@[simp] lemma repeatMul_edges {n : ℕ} (ℋ : HypergraphM n) (m : ℕ) :
    (ℋ.repeatMul m).edges = m • ℋ.edges := rfl

/-- Cardinality of `ℋ.repeatMul m`. -/
@[simp] lemma card_repeatMul {n : ℕ} (ℋ : HypergraphM n) (m : ℕ) :
    (ℋ.repeatMul m).card = m * ℋ.card := by
  simp [card]

/-- The complete `k`-uniform hypergraph `binom([n], k)` on `Fin n` (for `2 ≤ k`). -/
def completeUniform (n k : ℕ) (hk : 2 ≤ k) : HypergraphM n :=
  ofFinset ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun H hH ↦ by rw [(Finset.mem_powersetCard.mp hH).2]; exact hk)

/-- Definitional unfolding of `completeUniform`. -/
lemma completeUniform_def (n k : ℕ) (hk : 2 ≤ k) :
    completeUniform n k hk =
      ofFinset ((Finset.univ : Finset (Fin n)).powersetCard k)
        (fun H hH ↦ by rw [(Finset.mem_powersetCard.mp hH).2]; exact hk) := rfl

/-- Membership in `(completeUniform n k hk).edges`. -/
@[simp] lemma mem_completeUniform_edges {n k : ℕ} (hk : 2 ≤ k) (H : Finset (Fin n)) :
    H ∈ (completeUniform n k hk).edges ↔ H.card = k := by
  simp [completeUniform, ofFinset, Finset.mem_powersetCard]

/-- The complete `k`-uniform hypergraph has `n.choose k` hyperedges. -/
@[simp] lemma card_completeUniform (n k : ℕ) (hk : 2 ≤ k) :
    (completeUniform n k hk).card = n.choose k := by
  simp [completeUniform, ofFinset, card]

/-- The complete `k`-uniform hypergraph is `k`-uniform. -/
lemma isUniform_completeUniform (n k : ℕ) (hk : 2 ≤ k) :
    (completeUniform n k hk).IsUniform k := by
  intro H hH
  exact (mem_completeUniform_edges hk H).mp hH

/-- The complete `k`-uniform hypergraph is simple. -/
lemma isSimple_completeUniform (n k : ℕ) (hk : 2 ≤ k) :
    (completeUniform n k hk).IsSimple :=
  Finset.nodup _

/-- The `Finset` of `EdgePair n` contained in a vertex subset `H : Finset (Fin n)`. -/
def doubletons {n : ℕ} (H : Finset (Fin n)) : Finset (EdgePair n) :=
  Finset.univ.filter (fun e : EdgePair n ↦ e.toFinset ⊆ H)

/-- Membership in `doubletons H`. -/
@[simp] lemma mem_doubletons {n : ℕ} (H : Finset (Fin n)) (e : EdgePair n) :
    e ∈ doubletons H ↔ e.toFinset ⊆ H := by
  simp [doubletons]

/-- For distinct `u, v`, `EdgePair.mk' h ∈ doubletons H ↔ u ∈ H ∧ v ∈ H`. -/
lemma mk'_mem_doubletons {n : ℕ} (H : Finset (Fin n)) {u v : Fin n} (h : u ≠ v) :
    EdgePair.mk' h ∈ doubletons H ↔ u ∈ H ∧ v ∈ H := by
  rw [mem_doubletons, Finset.subset_iff]
  constructor
  · intro hsub
    exact ⟨hsub (by simp), hsub (by simp)⟩
  · rintro ⟨hu, hv⟩ w hw
    rw [EdgePair.mem_toFinset, EdgePair.val_mk', Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> assumption

/-- The number of doubletons in `H` is `H.card.choose 2`. -/
@[simp] lemma card_doubletons {n : ℕ} (H : Finset (Fin n)) :
    (doubletons H).card = H.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 H]
  refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_powersetCard]
    exact ⟨(mem_doubletons H e).mp he, e.card_toFinset⟩
  · intro e₁ _ e₂ _ h
    exact EdgePair.toFinset_injective h
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs.2
    refine ⟨EdgePair.mk' huv, ?_, ?_⟩
    · rw [mk'_mem_doubletons]
      exact ⟨hs.1 (by simp), hs.1 (by simp)⟩
    · ext w
      simp

/-- If `2 ≤ H.card`, then `doubletons H` is nonempty. -/
lemma doubletons_nonempty {n : ℕ} {H : Finset (Fin n)} (hH : 2 ≤ H.card) :
    (doubletons H).Nonempty := by
  rw [← Finset.card_pos, card_doubletons]
  exact Nat.choose_pos hH

/-- If `H.card = 2`, then `doubletons H` is a singleton. -/
lemma card_doubletons_eq_one {n : ℕ} {H : Finset (Fin n)} (hH : H.card = 2) :
    (doubletons H).card = 1 := by
  rw [card_doubletons, hH]; rfl

/-! ### 3. The binomial random multigraph law `G(n, p; ℋ)` -/

/-- The single-hyperedge trial law on `Multigraph n`: choose a doubleton `e ∈ doubletons H`
uniformly at random, and with probability `p` output `Multigraph.singleEdge e`, else
`Multigraph.empty n`. -/
noncomputable def hyperedgeTrialLaw {n : ℕ} (p : I) (H : Finset (Fin n)) :
    Measure (Multigraph n) :=
  (ENNReal.ofReal (1 - (p : ℝ))) • Measure.dirac (Multigraph.empty n) +
    (ENNReal.ofReal (p : ℝ) / ((doubletons H).card : ℝ≥0∞)) •
      ∑ e ∈ doubletons H, Measure.dirac (Multigraph.singleEdge e)

/-- The single-edge trial law for a fixed pair `e : EdgePair n` and probability `p : I`:
outputs `singleEdge e` with probability `p` and `empty n` with probability `1 - p`. -/
noncomputable def pairTrialLaw {n : ℕ} (p : I) (e : EdgePair n) : Measure (Multigraph n) :=
  (ENNReal.ofReal (1 - (p : ℝ))) • Measure.dirac (Multigraph.empty n) +
    (ENNReal.ofReal (p : ℝ)) • Measure.dirac (Multigraph.singleEdge e)

/-- Definitional unfolding of `pairTrialLaw`. -/
lemma pairTrialLaw_def {n : ℕ} (p : I) (e : EdgePair n) :
    pairTrialLaw p e =
      (ENNReal.ofReal (1 - (p : ℝ))) • Measure.dirac (Multigraph.empty n) +
        (ENNReal.ofReal (p : ℝ)) • Measure.dirac (Multigraph.singleEdge e) := rfl

/-- `pairTrialLaw p e` is a probability measure. -/
instance isProbabilityMeasure_pairTrialLaw {n : ℕ} (p : I) (e : EdgePair n) :
    IsProbabilityMeasure (pairTrialLaw p e) := by
  refine ⟨?_⟩
  simp only [pairTrialLaw, add_apply, smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr p.2.2) p.2.1]
  simp

/-- Every `hyperedgeTrialLaw p H` is a finite measure (even without `2 ≤ H.card`). -/
instance isFiniteMeasure_hyperedgeTrialLaw {n : ℕ} (p : I) (H : Finset (Fin n)) :
    IsFiniteMeasure (hyperedgeTrialLaw p H) := by
  refine ⟨?_⟩
  simp only [hyperedgeTrialLaw, add_apply, smul_apply, _root_.sum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
    Finset.sum_const, nsmul_eq_mul]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩
  by_cases h0 : (doubletons H).card = 0
  · simp [h0]
  · have hne0 : ((doubletons H).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0
    have hnetop : ((doubletons H).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, mul_one]
    exact ENNReal.ofReal_lt_top

/-- `hyperedgeTrialLaw p H` is the uniform mixture of `pairTrialLaw p e` over `e ∈ doubletons H`. -/
lemma hyperedgeTrialLaw_eq_avg_pairTrialLaw {n : ℕ} (p : I) {H : Finset (Fin n)}
    (hH : 2 ≤ H.card) :
    hyperedgeTrialLaw p H =
      ((doubletons H).card : ℝ≥0∞)⁻¹ • ∑ e ∈ doubletons H, pairTrialLaw p e := by
  have hpos : 0 < (doubletons H).card := by
    rw [card_doubletons]; exact Nat.choose_pos hH
  have hne0 : ((doubletons H).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
  have hnetop : ((doubletons H).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  ext s _
  simp only [hyperedgeTrialLaw, pairTrialLaw, add_apply, smul_apply, _root_.sum_apply,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, smul_eq_mul]
  rw [mul_add]
  congr 1
  · rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
  · rw [div_eq_mul_inv, mul_comm (ENNReal.ofReal (p : ℝ)), mul_assoc, Finset.mul_sum]

/-- `hyperedgeTrialLaw p H` is a probability measure whenever `2 ≤ H.card`. -/
lemma isProbabilityMeasure_hyperedgeTrialLaw {n : ℕ} (p : I) {H : Finset (Fin n)}
    (hH : 2 ≤ H.card) :
    IsProbabilityMeasure (hyperedgeTrialLaw p H) := by
  refine ⟨?_⟩
  rw [hyperedgeTrialLaw_eq_avg_pairTrialLaw p hH]
  have hpos : 0 < (doubletons H).card := by
    rw [card_doubletons]; exact Nat.choose_pos hH
  have hne0 : ((doubletons H).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
  have hnetop : ((doubletons H).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [smul_apply, _root_.sum_apply, measure_univ, Finset.sum_const, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne0 hnetop

/-- Convolution of two measures on `Multigraph n` under pointwise addition of multigraphs. -/
noncomputable def multigraphConv {n : ℕ} (μ ν : Measure (Multigraph n)) :
    Measure (Multigraph n) :=
  (μ.prod ν).map (fun x : Multigraph n × Multigraph n ↦ x.1 + x.2)

/-- Definitional unfolding of `multigraphConv`. -/
lemma multigraphConv_def {n : ℕ} (μ ν : Measure (Multigraph n)) :
    multigraphConv μ ν = (μ.prod ν).map (fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) := rfl

/-- `multigraphConv` is commutative for s-finite measures. -/
lemma multigraphConv_comm {n : ℕ} (μ ν : Measure (Multigraph n))
    [SFinite μ] [SFinite ν] :
    multigraphConv μ ν = multigraphConv ν μ := by
  unfold multigraphConv
  rw [← Measure.prod_swap, Measure.map_map (Measurable.of_discrete) (Measurable.of_discrete)]
  congr 1
  funext x
  exact add_comm x.2 x.1

/-- `multigraphConv` is associative for s-finite measures. -/
lemma multigraphConv_assoc {n : ℕ} (μ ν ρ : Measure (Multigraph n))
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    multigraphConv (multigraphConv μ ν) ρ = multigraphConv μ (multigraphConv ν ρ) := by
  unfold multigraphConv
  have hL :
      ((μ.prod ν).map (fun x : Multigraph n × Multigraph n ↦ x.1 + x.2)).prod ρ =
      ((μ.prod ν).prod ρ).map (Prod.map (fun x ↦ x.1 + x.2) id) := by
    rw [← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete, Measure.map_id]
  have hR :
      μ.prod ((ν.prod ρ).map (fun x : Multigraph n × Multigraph n ↦ x.1 + x.2)) =
      (μ.prod (ν.prod ρ)).map (Prod.map id (fun x ↦ x.1 + x.2)) := by
    rw [← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete, Measure.map_id]
  rw [hL, hR, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    ← Measure.prodAssoc_prod, Measure.map_map Measurable.of_discrete
      MeasurableEquiv.prodAssoc.measurable]
  congr 1
  funext ⟨⟨a, b⟩, c⟩
  exact add_assoc a b c

/-- `Measure.dirac (Multigraph.empty n)` is a left identity for `multigraphConv`. -/
@[simp] lemma multigraphConv_dirac_empty_left {n : ℕ} (μ : Measure (Multigraph n)) [SFinite μ] :
    multigraphConv (Measure.dirac (Multigraph.empty n)) μ = μ := by
  unfold multigraphConv
  rw [Measure.dirac_prod, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hfun : (fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) ∘
      Prod.mk (Multigraph.empty n) = id := by
    funext x; ext e; simp
  rw [hfun, Measure.map_id]

/-- `Measure.dirac (Multigraph.empty n)` is a right identity for `multigraphConv`. -/
@[simp] lemma multigraphConv_dirac_empty_right {n : ℕ} (μ : Measure (Multigraph n)) [SFinite μ] :
    multigraphConv μ (Measure.dirac (Multigraph.empty n)) = μ := by
  rw [multigraphConv_comm, multigraphConv_dirac_empty_left]

/-- `multigraphConv` of two probability measures is a probability measure. -/
instance isProbabilityMeasure_multigraphConv {n : ℕ} (μ ν : Measure (Multigraph n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (multigraphConv μ ν) := by
  unfold multigraphConv
  infer_instance

/-- `multigraphConv` of two finite measures is a finite measure. -/
instance isFiniteMeasure_multigraphConv {n : ℕ} (μ ν : Measure (Multigraph n))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (multigraphConv μ ν) := by
  unfold multigraphConv
  infer_instance

/-- `multigraphConv` is linear in the left argument on finite sums. -/
lemma multigraphConv_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (μ : ι → Measure (Multigraph n)) (ν : Measure (Multigraph n))
    [∀ i, SFinite (μ i)] [SFinite ν] :
    multigraphConv (∑ i ∈ s, μ i) ν = ∑ i ∈ s, multigraphConv (μ i) ν := by
  classical
  induction s using Finset.induction with
  | empty => simp [multigraphConv]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    unfold multigraphConv
    rw [Measure.add_prod, Measure.map_add _ _ Measurable.of_discrete]

/-- `multigraphConv` pulls out scalar multiples on the left. -/
lemma multigraphConv_smul_left {n : ℕ} (c : ℝ≥0∞)
    (μ ν : Measure (Multigraph n)) [SFinite ν] :
    multigraphConv (c • μ) ν = c • multigraphConv μ ν := by
  unfold multigraphConv
  rw [Measure.prod_smul_left, Measure.map_smul _ Measurable.of_discrete.aemeasurable]

/-- Fold `multigraphConv` over a list of hyperedges. -/
noncomputable def binomialMultigraphList {n : ℕ} (p : I) :
    List (Finset (Fin n)) → Measure (Multigraph n)
  | [] => Measure.dirac (Multigraph.empty n)
  | H :: L => multigraphConv (hyperedgeTrialLaw p H) (binomialMultigraphList p L)

/-- `binomialMultigraphList p [] = Measure.dirac (Multigraph.empty n)`. -/
@[simp] lemma binomialMultigraphList_nil {n : ℕ} (p : I) :
    binomialMultigraphList p ([] : List (Finset (Fin n))) = Measure.dirac (Multigraph.empty n) :=
  rfl

/-- `binomialMultigraphList p (H :: L) = multigraphConv (hyperedgeTrialLaw p H) ...`. -/
@[simp] lemma binomialMultigraphList_cons {n : ℕ} (p : I) (H : Finset (Fin n))
    (L : List (Finset (Fin n))) :
    binomialMultigraphList p (H :: L) =
      multigraphConv (hyperedgeTrialLaw p H) (binomialMultigraphList p L) := rfl

/-- Every `binomialMultigraphList p L` is a finite measure. -/
instance isFiniteMeasure_binomialMultigraphList {n : ℕ} (p : I) (L : List (Finset (Fin n))) :
    IsFiniteMeasure (binomialMultigraphList p L) := by
  induction L with
  | nil => unfold binomialMultigraphList; infer_instance
  | cons H L ih => unfold binomialMultigraphList; infer_instance

/-- Every `binomialMultigraphList p L` is a probability measure when all hyperedges in `L`
have cardinality `≥ 2`. -/
lemma isProbabilityMeasure_binomialMultigraphList {n : ℕ} (p : I) :
    ∀ L : List (Finset (Fin n)), (∀ H ∈ L, 2 ≤ H.card) →
      IsProbabilityMeasure (binomialMultigraphList p L)
  | [], _ => by unfold binomialMultigraphList; infer_instance
  | H :: L, hL => by
    unfold binomialMultigraphList
    have := isProbabilityMeasure_hyperedgeTrialLaw p (hL H (by simp))
    have := isProbabilityMeasure_binomialMultigraphList p L (fun H' hH' ↦ hL H' (by simp [hH']))
    infer_instance

/-- `binomialMultigraphList p L` is invariant under list permutations. -/
lemma binomialMultigraphList_perm {n : ℕ} (p : I) {L₁ L₂ : List (Finset (Fin n))}
    (hperm : L₁.Perm L₂) :
    binomialMultigraphList p L₁ = binomialMultigraphList p L₂ := by
  induction hperm with
  | nil => rfl
  | cons x _ ih => simp only [binomialMultigraphList, ih]
  | swap x y L =>
    simp only [binomialMultigraphList]
    rw [← multigraphConv_assoc, ← multigraphConv_assoc,
      multigraphConv_comm (hyperedgeTrialLaw p x) (hyperedgeTrialLaw p y)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The binomial random multigraph law `G(n, p; ℋ)` on `Multigraph n`: independent trials for
each hyperedge `H ∈ ℋ` (with multiplicity), choosing a uniform doubleton `D ∈ binom(H, 2)` and
including an edge on `D` with probability `p`. -/
noncomputable def binomialMultigraph {n : ℕ} (p : I) (ℋ : HypergraphM n) :
    Measure (Multigraph n) :=
  Quotient.liftOn ℋ.edges (binomialMultigraphList p) (fun _ _ hperm ↦
    binomialMultigraphList_perm p hperm)

/-- Evaluation of `binomialMultigraph` on a hypergraph whose edges are given by a list `L`. -/
lemma binomialMultigraph_of_list {n : ℕ} (p : I) (L : List (Finset (Fin n)))
    (hL : ∀ H ∈ L, 2 ≤ H.card) :
    binomialMultigraph p ⟨↑L, fun H hH ↦ hL H (Multiset.mem_coe.mp hH)⟩ =
      binomialMultigraphList p L := rfl

/-- `binomialMultigraph p ℋ` is a probability measure for every `ℋ : HypergraphM n`. -/
instance isProbabilityMeasure_binomialMultigraph {n : ℕ} (p : I) (ℋ : HypergraphM n) :
    IsProbabilityMeasure (binomialMultigraph p ℋ) := by
  rcases ℋ with ⟨E, hE⟩
  induction E using Quotient.ind with
  | _ L =>
    have hL : ∀ H ∈ L, 2 ≤ H.card := fun H hH ↦ hE H (Multiset.mem_coe.mp hH)
    exact isProbabilityMeasure_binomialMultigraphList p L hL

/-- `binomialMultigraph` on the empty hypergraph is the Dirac mass at `Multigraph.empty n`. -/
@[simp] lemma binomialMultigraph_empty {n : ℕ} (p : I) :
    binomialMultigraph p (HypergraphM.empty n) = Measure.dirac (Multigraph.empty n) := rfl

/-- `binomialMultigraph` on `cons H hH ℋ` convolves `hyperedgeTrialLaw p H` with
`binomialMultigraph p ℋ`. -/
lemma binomialMultigraph_cons {n : ℕ} (p : I) (H : Finset (Fin n)) (hH : 2 ≤ H.card)
    (ℋ : HypergraphM n) :
    binomialMultigraph p (ℋ.cons H hH) =
      multigraphConv (hyperedgeTrialLaw p H) (binomialMultigraph p ℋ) := by
  rcases ℋ with ⟨E, hE⟩
  induction E using Quotient.ind with
  | _ L => rfl

/-- `binomialMultigraph` is multiplicative (convolves) under hypergraph union `ℋ₁.add ℋ₂`. -/
lemma binomialMultigraph_add {n : ℕ} (p : I) (ℋ₁ ℋ₂ : HypergraphM n) :
    binomialMultigraph p (ℋ₁.add ℋ₂) =
      multigraphConv (binomialMultigraph p ℋ₁) (binomialMultigraph p ℋ₂) := by
  rcases ℋ₁ with ⟨E₁, hE₁⟩
  induction E₁ using Multiset.induction with
  | empty =>
    have heq : (⟨0, hE₁⟩ : HypergraphM n) = HypergraphM.empty n := rfl
    have hadd : (HypergraphM.empty n).add ℋ₂ = ℋ₂ := by
      ext; simp [HypergraphM.add, HypergraphM.empty]
    rw [heq, hadd, binomialMultigraph_empty, multigraphConv_dirac_empty_left]
  | cons H E₁ ih =>
    have hH : 2 ≤ H.card := hE₁ H (Multiset.mem_cons_self _ _)
    have hE₁' : ∀ H' ∈ E₁, 2 ≤ H'.card := fun H' hH' ↦ hE₁ H' (Multiset.mem_cons_of_mem hH')
    have h1 : (⟨H ::ₘ E₁, hE₁⟩ : HypergraphM n) = (⟨E₁, hE₁'⟩ : HypergraphM n).cons H hH := rfl
    have h2 : ((⟨E₁, hE₁'⟩ : HypergraphM n).cons H hH).add ℋ₂ =
        ((⟨E₁, hE₁'⟩ : HypergraphM n).add ℋ₂).cons H hH := by
      ext; simp [HypergraphM.add, HypergraphM.cons]
    rw [h1, h2, binomialMultigraph_cons, binomialMultigraph_cons, ih hE₁']
    have := isProbabilityMeasure_hyperedgeTrialLaw p hH
    rw [multigraphConv_assoc]

/-! ### 4. Product-space representation of `G(n, p; ℋ)` -/

/-- For a list `L` of hyperedges, the product of independent trial laws pushes forward under
sum to `binomialMultigraphList p L`. -/
lemma map_sum_pi_hyperedgeTrialLaw {n : ℕ} (p : I) (L : List (Finset (Fin n)))
    (hL : ∀ H ∈ L, 2 ≤ H.card) :
    (Measure.pi fun i : Fin L.length ↦ hyperedgeTrialLaw p (L.get i)).map
        (fun f : Fin L.length → Multigraph n ↦ ∑ i : Fin L.length, f i) =
      binomialMultigraphList p L := by
  induction L with
  | nil =>
    simp only [List.length_nil, binomialMultigraphList]
    let μ₀ : Measure (Fin 0 → Multigraph n) :=
      Measure.pi fun i : Fin 0 ↦ hyperedgeTrialLaw p (([] : List (Finset (Fin n))).get i)
    have : ∀ i : Fin 0,
        IsProbabilityMeasure (hyperedgeTrialLaw p (([] : List (Finset (Fin n))).get i)) :=
      fun i ↦ Fin.elim0 i
    have hsum : (fun f : Fin 0 → Multigraph n ↦ ∑ i : Fin 0, f i) =
        fun _ ↦ Multigraph.empty n := by
      funext f; ext e; simp
    change μ₀.map (fun f : Fin 0 → Multigraph n ↦ ∑ i : Fin 0, f i) = _
    rw [hsum, Measure.map_const, measure_univ, one_smul]
  | cons H L ih =>
    have hH : 2 ≤ H.card := hL H (by simp)
    have hL' : ∀ H' ∈ L, 2 ≤ H'.card := fun H' hH' ↦ hL H' (by simp [hH'])
    have := fun i : Fin (H :: L).length ↦
      isProbabilityMeasure_hyperedgeTrialLaw p (hL _ (List.get_mem _ i))
    have := fun i : Fin L.length ↦
      isProbabilityMeasure_hyperedgeTrialLaw p (hL' _ (List.get_mem _ i))
    have := isProbabilityMeasure_hyperedgeTrialLaw p hH
    let μ₀ : Measure (Multigraph n) := hyperedgeTrialLaw p H
    let μtail : Measure (Fin L.length → Multigraph n) :=
      Measure.pi fun i : Fin L.length ↦ hyperedgeTrialLaw p (L.get i)
    have hmp := measurePreserving_piFinSuccAbove
      (fun i : Fin (L.length + 1) ↦ hyperedgeTrialLaw p ((H :: L).get i)) 0
    have hpi : (Measure.pi fun i : Fin (H :: L).length ↦ hyperedgeTrialLaw p ((H :: L).get i)) =
        (μ₀.prod μtail).map
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L.length + 1) ↦ Multigraph n) 0).symm :=
      hmp.symm.map_eq.symm
    have hcomp :
        ((fun f : Fin (L.length + 1) → Multigraph n ↦ ∑ i : Fin (L.length + 1), f i) ∘
          ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L.length + 1) ↦ Multigraph n) 0).symm) =
        (fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) ∘
          Prod.map id (fun g : Fin L.length → Multigraph n ↦ ∑ i : Fin L.length, g i) := by
      funext ⟨a, g⟩
      simp only [Function.comp_apply, Prod.map_apply, id_eq]
      rw [Fin.sum_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove]
    have hstep :
        (Measure.pi fun i : Fin (H :: L).length ↦ hyperedgeTrialLaw p ((H :: L).get i)).map
            (fun f ↦ ∑ i, f i) =
        ((μ₀.prod μtail).map
            (MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (L.length + 1) ↦ Multigraph n) 0).symm).map
            (fun f ↦ ∑ i, f i) := congrArg (Measure.map _) hpi
    calc
      (Measure.pi fun i : Fin (H :: L).length ↦ hyperedgeTrialLaw p ((H :: L).get i)).map
          (fun f ↦ ∑ i, f i)
        = ((μ₀.prod μtail).map
            (MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (L.length + 1) ↦ Multigraph n) 0).symm).map
            (fun f ↦ ∑ i, f i) := hstep
      _ = (μ₀.prod μtail).map
            ((fun f ↦ ∑ i, f i) ∘
              ⇑(MeasurableEquiv.piFinSuccAbove
                (fun _ : Fin (L.length + 1) ↦ Multigraph n) 0).symm) := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      _ = (μ₀.prod μtail).map
            ((fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) ∘
              Prod.map id (fun g : Fin L.length → Multigraph n ↦ ∑ i : Fin L.length, g i)) := by
          rw [hcomp]
      _ = ((μ₀.prod μtail).map
            (Prod.map id (fun g : Fin L.length → Multigraph n ↦ ∑ i : Fin L.length, g i))).map
            (fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) := by
          rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      _ = (μ₀.prod (μtail.map (fun g : Fin L.length → Multigraph n ↦ ∑ i : Fin L.length, g i))).map
            (fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) := by
          rw [← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
            Measure.map_id]
      _ = binomialMultigraphList p (H :: L) := by
          rw [ih hL']; rfl

end HypergraphM

end Papers.arxiv_2401_00543
