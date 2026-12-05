module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Wagner, Daniel J. Egger, Frauke
   Liers, "Optimized Noise Suppression for Quantum Circuits", arXiv:2401.06423v2,
   https://arxiv.org/abs/2401.06423v2, DOI: https://doi.org/10.1287/ijoc.2024.0551. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Core Definitions for Crosstalk Interference Graphs, Heavy-Hex Lattices, and TAP Polytopes

Foundational definitions and unfolding APIs for the formalization of Friedrich Wagner,
Daniel J. Egger, and Frauke Liers, *Optimized Noise Suppression for Quantum Circuits*
(`arXiv:2401.06423v2`):

1. **Crosstalk interference graph and infinite heavy-hexagonal lattice** (`sec:coloring`):
   - `edgeClosedNeighborhood` and `interferenceGraph` modeling parallel CX-SQ crosstalk
     characterization schedules on a coupling graph `G`.
   - `HeavyHexVertex`, `heavyHexGraph`, `unitCellEdges`, and `AreConnectedUnitCells` modeling the
     infinite heavy-hexagonal lattice and its hexagonal unit cells.
   - `grid2DGraph` and `gridRadiusTwoEdges` for the 2D square grid benchmark.
2. **Bipartite Boolean quadric polytope with single-choice constraints** (`sec:polyhedral`):
   - `BQPPoint`, `bqpBinarySet`, `bqpBinarySetRaw`, `bqpPolytope`, and `bqpLinearRelaxation`
     for a bipartite graph `G` on `X ⊕ Y`.
3. **Token Allocation Problem (TAP) and noise-aware qubit routing objective** (`sec:polyhedral`
   and `sec:mitigation`):
   - `CircuitLayer`, `IsValidLayer`, `TAPVars`, `IsTAPFeasible`, `IsTAPMcCormickFeasible`,
     `IsTAPTightFeasible`, `arcNeighborhood`, `crosstalkCost`, `swapCost`, `noiseCost`, and
     `combinedObjective`.

## Source correspondence

- `content_v2.tex` (Section 2.2, Lemma 1): `edgeClosedNeighborhood`, `interferenceGraph`,
  `HeavyHexVertex`, `heavyHexGraph`, `unitCellEdges`, `AreConnectedUnitCells`, `grid2DGraph`.
- `content_v2.tex` (Section 3.1, Eqs. (1)–(11) and Lemma 2): `CircuitLayer`, `TAPVars`,
  `IsTAPFeasible`, `IsTAPMcCormickFeasible`, `IsTAPTightFeasible`, `BQPPoint`, `bqpBinarySet`,
  `bqpBinarySetRaw` (omitting `SatisfiesChoiceX` and `SatisfiesChoiceY`; see `README.md`),
  `bqpPolytope`, `bqpLinearRelaxation`.
- `content_v2.tex` (Section 3.2, Eqs. (14)–(17)): `arcNeighborhood`, `crosstalkCost`,
  `swapCost`, `noiseCost`, `combinedObjective`.
-/

public section

namespace Papers.arxiv_2401_06423

open scoped BigOperators

section InterferenceGraph

variable {V : Type*}

/-- The closed neighborhood `N[e]` of an edge `e` in a simple graph `G`, consisting of the
endpoints of `e` together with all vertices adjacent in `G` to an endpoint of `e`. In CXRB
crosstalk characterization, driving a two-qubit gate along `e` affects the qubits in `N[e]`. -/
def edgeClosedNeighborhood (G : SimpleGraph V) (e : Sym2 V) : Set V :=
  {w | ∃ u ∈ e, u = w ∨ G.Adj u w}

lemma mem_edgeClosedNeighborhood_iff {G : SimpleGraph V} {e : Sym2 V} {w : V} :
    w ∈ edgeClosedNeighborhood G e ↔ ∃ u ∈ e, u = w ∨ G.Adj u w :=
  Iff.rfl

lemma mem_edgeClosedNeighborhood_of_mem {G : SimpleGraph V} {e : Sym2 V} {u : V} (hu : u ∈ e) :
    u ∈ edgeClosedNeighborhood G e :=
  ⟨u, hu, Or.inl rfl⟩

lemma mem_edgeClosedNeighborhood_of_adj {G : SimpleGraph V} {e : Sym2 V} {u w : V}
    (hu : u ∈ e) (hadj : G.Adj u w) :
    w ∈ edgeClosedNeighborhood G e :=
  ⟨u, hu, Or.inr hadj⟩

lemma edgeClosedNeighborhood_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (e : Sym2 V) :
    edgeClosedNeighborhood G₁ e ⊆ edgeClosedNeighborhood G₂ e := by
  rintro w ⟨u, hu, rfl | hadj⟩
  · exact ⟨u, hu, Or.inl rfl⟩
  · exact ⟨u, hu, Or.inr (h hadj)⟩

/-- The CX-SQ crosstalk interference graph `L(G)` of a coupling graph `G`. Its vertices are the
edges of `G`, and two distinct edges `e₁ ≠ e₂` are adjacent iff their closed neighborhoods
`edgeClosedNeighborhood G e₁` and `edgeClosedNeighborhood G e₂` intersect (equivalently, `e₁` and
`e₂` are at distance at most `3` in the line graph of `G`). -/
def interferenceGraph (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj e₁ e₂ :=
    e₁ ≠ e₂ ∧ (edgeClosedNeighborhood G e₁.1 ∩ edgeClosedNeighborhood G e₂.1).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hw => ⟨hw.2, hw.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma interferenceGraph_adj_iff {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    (interferenceGraph G).Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ (edgeClosedNeighborhood G e₁.1 ∩ edgeClosedNeighborhood G e₂.1).Nonempty :=
  Iff.rfl

lemma interferenceGraph_adj_of_mem_common {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} {w : V}
    (hne : e₁ ≠ e₂) (hw₁ : w ∈ edgeClosedNeighborhood G e₁.1)
    (hw₂ : w ∈ edgeClosedNeighborhood G e₂.1) :
    (interferenceGraph G).Adj e₁ e₂ :=
  ⟨hne, ⟨w, hw₁, hw₂⟩⟩

/-- Every subgraph inclusion `G₁ ≤ G₂` induces a graph homomorphism between their interference
graphs `interferenceGraph G₁ →g interferenceGraph G₂`. -/
def interferenceGraphInclusionHom {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    interferenceGraph G₁ →g interferenceGraph G₂ where
  toFun e := ⟨e.1, SimpleGraph.edgeSet_mono h e.2⟩
  map_rel' {e₁ e₂} hadj := by
    refine ⟨fun heq => hadj.1 (Subtype.ext (congrArg (Subtype.val : G₂.edgeSet → Sym2 V) heq)), ?_⟩
    rcases hadj.2 with ⟨w, hw₁, hw₂⟩
    exact ⟨w, edgeClosedNeighborhood_mono h e₁.1 hw₁, edgeClosedNeighborhood_mono h e₂.1 hw₂⟩

@[simp]
theorem interferenceGraphInclusionHom_apply {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (e : G₁.edgeSet) :
    (interferenceGraphInclusionHom h e : Sym2 V) = e.1 := by
  unfold interferenceGraphInclusionHom; rfl

end InterferenceGraph

section HeavyHexLattice

/-- Vertices of the infinite heavy-hexagonal lattice represented in brick-wall coordinates:
`corner x y` are the degree-3 hexagonal corners `(x, y) ∈ ℤ × ℤ`, `horiz x y` subdivides the
horizontal edge between `corner x y` and `corner (x + 1) y`, and `vert x y` (for `(x + y) % 2 = 0`)
subdivides the vertical edge between `corner x y` and `corner x (y + 1)`. -/
inductive HeavyHexVertex : Type
  | corner (x y : ℤ) : HeavyHexVertex
  | horiz (x y : ℤ) : HeavyHexVertex
  | vert (x y : ℤ) : HeavyHexVertex
  deriving DecidableEq

/-- Symmetric adjacency relation on `HeavyHexVertex` defining the infinite heavy-hexagonal
lattice `G̃`. -/
def heavyHexAdj : HeavyHexVertex → HeavyHexVertex → Prop
  | .corner x y, .horiz x' y' => (x' = x ∨ x' = x - 1) ∧ y' = y
  | .horiz x' y', .corner x y => (x' = x ∨ x' = x - 1) ∧ y' = y
  | .corner x y, .vert x' y' =>
      x' = x ∧ ((y' = y ∧ (x + y) % 2 = 0) ∨ (y' = y - 1 ∧ (x + (y - 1)) % 2 = 0))
  | .vert x' y', .corner x y =>
      x' = x ∧ ((y' = y ∧ (x + y) % 2 = 0) ∨ (y' = y - 1 ∧ (x + (y - 1)) % 2 = 0))
  | _, _ => False

@[simp]
lemma heavyHexAdj_corner_horiz (x y x' y' : ℤ) :
    heavyHexAdj (.corner x y) (.horiz x' y') ↔ (x' = x ∨ x' = x - 1) ∧ y' = y :=
  Iff.rfl

@[simp]
lemma heavyHexAdj_horiz_corner (x' y' x y : ℤ) :
    heavyHexAdj (.horiz x' y') (.corner x y) ↔ (x' = x ∨ x' = x - 1) ∧ y' = y :=
  Iff.rfl

@[simp]
lemma heavyHexAdj_corner_vert (x y x' y' : ℤ) :
    heavyHexAdj (.corner x y) (.vert x' y') ↔
      x' = x ∧ ((y' = y ∧ (x + y) % 2 = 0) ∨ (y' = y - 1 ∧ (x + (y - 1)) % 2 = 0)) :=
  Iff.rfl

@[simp]
lemma heavyHexAdj_vert_corner (x' y' x y : ℤ) :
    heavyHexAdj (.vert x' y') (.corner x y) ↔
      x' = x ∧ ((y' = y ∧ (x + y) % 2 = 0) ∨ (y' = y - 1 ∧ (x + (y - 1)) % 2 = 0)) :=
  Iff.rfl

@[simp]
lemma heavyHexAdj_corner_corner (x y x' y' : ℤ) :
    heavyHexAdj (.corner x y) (.corner x' y') ↔ False :=
  Iff.rfl

@[simp]
lemma heavyHexAdj_horiz_horiz (x y x' y' : ℤ) :
    heavyHexAdj (.horiz x y) (.horiz x' y') ↔ False :=
  Iff.rfl

@[simp]
lemma heavyHexAdj_horiz_vert (x y x' y' : ℤ) :
    heavyHexAdj (.horiz x y) (.vert x' y') ↔ False :=
  Iff.rfl

@[simp]
lemma heavyHexAdj_vert_horiz (x y x' y' : ℤ) :
    heavyHexAdj (.vert x y) (.horiz x' y') ↔ False :=
  Iff.rfl

@[simp]
lemma heavyHexAdj_vert_vert (x y x' y' : ℤ) :
    heavyHexAdj (.vert x y) (.vert x' y') ↔ False :=
  Iff.rfl

/-- The infinite heavy-hexagonal lattice `G̃` as a `SimpleGraph HeavyHexVertex`. -/
def heavyHexGraph : SimpleGraph HeavyHexVertex where
  Adj := heavyHexAdj
  symm := ⟨fun u v => by cases u <;> cases v <;> simp [heavyHexAdj]⟩
  loopless := ⟨fun u => by cases u <;> simp [heavyHexAdj]⟩

lemma heavyHexAdj_def (u v : HeavyHexVertex) :
    heavyHexGraph.Adj u v ↔ heavyHexAdj u v :=
  Iff.rfl

/-- The 12 edges forming the hexagonal unit cell anchored at `(a, b) : ℤ × ℤ` (valid when
`(a + b) % 2 = 0`). -/
def unitCellEdges (a b : ℤ) : Finset (Sym2 HeavyHexVertex) :=
  { s(.corner a b, .horiz a b),
    s(.horiz a b, .corner (a + 1) b),
    s(.corner (a + 1) b, .horiz (a + 1) b),
    s(.horiz (a + 1) b, .corner (a + 2) b),
    s(.corner (a + 2) b, .vert (a + 2) b),
    s(.vert (a + 2) b, .corner (a + 2) (b + 1)),
    s(.corner (a + 2) (b + 1), .horiz (a + 1) (b + 1)),
    s(.horiz (a + 1) (b + 1), .corner (a + 1) (b + 1)),
    s(.corner (a + 1) (b + 1), .horiz a (b + 1)),
    s(.horiz a (b + 1), .corner a (b + 1)),
    s(.corner a (b + 1), .vert a b),
    s(.vert a b, .corner a b) }

theorem unitCellEdges_def (a b : ℤ) :
    unitCellEdges a b =
      { s(.corner a b, .horiz a b),
        s(.horiz a b, .corner (a + 1) b),
        s(.corner (a + 1) b, .horiz (a + 1) b),
        s(.horiz (a + 1) b, .corner (a + 2) b),
        s(.corner (a + 2) b, .vert (a + 2) b),
        s(.vert (a + 2) b, .corner (a + 2) (b + 1)),
        s(.corner (a + 2) (b + 1), .horiz (a + 1) (b + 1)),
        s(.horiz (a + 1) (b + 1), .corner (a + 1) (b + 1)),
        s(.corner (a + 1) (b + 1), .horiz a (b + 1)),
        s(.horiz a (b + 1), .corner a (b + 1)),
        s(.corner a (b + 1), .vert a b),
        s(.vert a b, .corner a b) } := by
  unfold unitCellEdges; rfl

/-- Predicate expressing that `(a₁, b₁)` and `(a₂, b₂)` index two adjacent hexagonal unit cells
(sharing a subdivided honeycomb edge) in `heavyHexGraph`. -/
def AreConnectedUnitCells (a₁ b₁ a₂ b₂ : ℤ) : Prop :=
  (a₁ + b₁) % 2 = 0 ∧ (a₂ + b₂) % 2 = 0 ∧
    ((a₂ = a₁ + 2 ∧ b₂ = b₁) ∨
     (a₂ = a₁ - 2 ∧ b₂ = b₁) ∨
     (a₂ = a₁ + 1 ∧ b₂ = b₁ + 1) ∨
     (a₂ = a₁ - 1 ∧ b₂ = b₁ + 1) ∨
     (a₂ = a₁ + 1 ∧ b₂ = b₁ - 1) ∨
     (a₂ = a₁ - 1 ∧ b₂ = b₁ - 1))

lemma areConnectedUnitCells_iff (a₁ b₁ a₂ b₂ : ℤ) :
    AreConnectedUnitCells a₁ b₁ a₂ b₂ ↔
      (a₁ + b₁) % 2 = 0 ∧ (a₂ + b₂) % 2 = 0 ∧
        ((a₂ = a₁ + 2 ∧ b₂ = b₁) ∨
         (a₂ = a₁ - 2 ∧ b₂ = b₁) ∨
         (a₂ = a₁ + 1 ∧ b₂ = b₁ + 1) ∨
         (a₂ = a₁ - 1 ∧ b₂ = b₁ + 1) ∨
         (a₂ = a₁ + 1 ∧ b₂ = b₁ - 1) ∨
         (a₂ = a₁ - 1 ∧ b₂ = b₁ - 1)) :=
  Iff.rfl

/-- The infinite two-dimensional square grid graph on `ℤ × ℤ`. -/
def grid2DGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q := (|p.1 - q.1| = 1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ |p.2 - q.2| = 1)
  symm := ⟨fun p q h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by rwa [abs_sub_comm], h2.symm⟩
    · right; exact ⟨h1.symm, by rwa [abs_sub_comm]⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · simp at h1
    · simp at h2⟩

lemma grid2DGraph_adj_iff (p q : ℤ × ℤ) :
    grid2DGraph.Adj p q ↔ (|p.1 - q.1| = 1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ |p.2 - q.2| = 1) :=
  Iff.rfl

/-- The 16 edges of `grid2DGraph` lying within edge-distance 2 of `(x₀, y₀)` (contained in the
`5 × 5` grid `[x₀ - 2, x₀ + 2] × [y₀ - 2, y₀ + 2]`). -/
def gridRadiusTwoEdges (x₀ y₀ : ℤ) : Finset (Sym2 (ℤ × ℤ)) :=
  { s((x₀, y₀), (x₀ + 1, y₀)), s((x₀, y₀), (x₀ - 1, y₀)),
    s((x₀, y₀), (x₀, y₀ + 1)), s((x₀, y₀), (x₀, y₀ - 1)),
    s((x₀ + 1, y₀), (x₀ + 2, y₀)), s((x₀ + 1, y₀), (x₀ + 1, y₀ + 1)),
    s((x₀ + 1, y₀), (x₀ + 1, y₀ - 1)),
    s((x₀ - 1, y₀), (x₀ - 2, y₀)), s((x₀ - 1, y₀), (x₀ - 1, y₀ + 1)),
    s((x₀ - 1, y₀), (x₀ - 1, y₀ - 1)),
    s((x₀, y₀ + 1), (x₀, y₀ + 2)), s((x₀, y₀ + 1), (x₀ + 1, y₀ + 1)),
    s((x₀, y₀ + 1), (x₀ - 1, y₀ + 1)),
    s((x₀, y₀ - 1), (x₀, y₀ - 2)), s((x₀, y₀ - 1), (x₀ + 1, y₀ - 1)),
    s((x₀, y₀ - 1), (x₀ - 1, y₀ - 1)) }

theorem gridRadiusTwoEdges_def (x₀ y₀ : ℤ) :
    gridRadiusTwoEdges x₀ y₀ =
      { s((x₀, y₀), (x₀ + 1, y₀)), s((x₀, y₀), (x₀ - 1, y₀)),
        s((x₀, y₀), (x₀, y₀ + 1)), s((x₀, y₀), (x₀, y₀ - 1)),
        s((x₀ + 1, y₀), (x₀ + 2, y₀)), s((x₀ + 1, y₀), (x₀ + 1, y₀ + 1)),
        s((x₀ + 1, y₀), (x₀ + 1, y₀ - 1)),
        s((x₀ - 1, y₀), (x₀ - 2, y₀)), s((x₀ - 1, y₀), (x₀ - 1, y₀ + 1)),
        s((x₀ - 1, y₀), (x₀ - 1, y₀ - 1)),
        s((x₀, y₀ + 1), (x₀, y₀ + 2)), s((x₀, y₀ + 1), (x₀ + 1, y₀ + 1)),
        s((x₀, y₀ + 1), (x₀ - 1, y₀ + 1)),
        s((x₀, y₀ - 1), (x₀, y₀ - 2)), s((x₀, y₀ - 1), (x₀ + 1, y₀ - 1)),
        s((x₀, y₀ - 1), (x₀ - 1, y₀ - 1)) } := by
  unfold gridRadiusTwoEdges; rfl

end HeavyHexLattice

section BipartiteBQP

variable {X : Type*} {Y : Type*}

/-- A bipartite simple graph on `X ⊕ Y` has edges only between `Sum.inl i` and `Sum.inr j`. -/
def IsBipartiteSplit (G : SimpleGraph (X ⊕ Y)) : Prop :=
  ∀ u v, G.Adj u v → (u.isLeft ↔ v.isRight)

lemma isBipartiteSplit_iff {G : SimpleGraph (X ⊕ Y)} :
    IsBipartiteSplit G ↔ ∀ u v, G.Adj u v → (u.isLeft ↔ v.isRight) :=
  Iff.rfl

/-- Ambient Euclidean space `ℝ^{|X| + |Y| + |E|}` for the Boolean quadric polytope of a
bipartite graph `G` on `X ⊕ Y`. -/
abbrev BQPPoint (G : SimpleGraph (X ⊕ Y)) : Type _ :=
  (X → ℝ) × (Y → ℝ) × (G.edgeSet → ℝ)

/-- Integrality (`{0, 1}`-valuedness) of all coordinates `(x, y, z)` of a `BQPPoint G`. -/
def IsBinaryBQP {G : SimpleGraph (X ⊕ Y)} (p : BQPPoint G) : Prop :=
  (∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) ∧
  (∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) ∧
  (∀ e, p.2.2 e ∈ ({0, 1} : Set ℝ))

lemma isBinaryBQP_iff {G : SimpleGraph (X ⊕ Y)} {p : BQPPoint G} :
    IsBinaryBQP p ↔
      (∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) ∧
      (∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) ∧
      (∀ e, p.2.2 e ∈ ({0, 1} : Set ℝ)) :=
  Iff.rfl

/-- Quadratic edge-product equations `z_{ij} = x_i · y_j` for all edges `{i, j}` of `G`. -/
def SatisfiesQuadZ {G : SimpleGraph (X ⊕ Y)} (p : BQPPoint G) : Prop :=
  ∀ (i : X) (j : Y) (h : G.Adj (Sum.inl i) (Sum.inr j)),
    p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ = p.1 i * p.2.1 j

lemma satisfiesQuadZ_iff {G : SimpleGraph (X ⊕ Y)} {p : BQPPoint G} :
    SatisfiesQuadZ p ↔
      ∀ (i : X) (j : Y) (h : G.Adj (Sum.inl i) (Sum.inr j)),
        p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ = p.1 i * p.2.1 j :=
  Iff.rfl

/-- Single-choice equation `∑_{i ∈ X} x_i = 1`. -/
def SatisfiesChoiceX [Fintype X] {G : SimpleGraph (X ⊕ Y)} (p : BQPPoint G) : Prop :=
  ∑ i : X, p.1 i = 1

lemma satisfiesChoiceX_iff [Fintype X] {G : SimpleGraph (X ⊕ Y)} {p : BQPPoint G} :
    SatisfiesChoiceX p ↔ ∑ i : X, p.1 i = 1 :=
  Iff.rfl

/-- Single-choice equation `∑_{j ∈ Y} y_j = 1`. -/
def SatisfiesChoiceY [Fintype Y] {G : SimpleGraph (X ⊕ Y)} (p : BQPPoint G) : Prop :=
  ∑ j : Y, p.2.1 j = 1

lemma satisfiesChoiceY_iff [Fintype Y] {G : SimpleGraph (X ⊕ Y)} {p : BQPPoint G} :
    SatisfiesChoiceY p ↔ ∑ j : Y, p.2.1 j = 1 :=
  Iff.rfl

/-- Single-choice equation `∑_{e ∈ E} z_e = 1`. -/
def SatisfiesChoiceZ {G : SimpleGraph (X ⊕ Y)} [Fintype G.edgeSet] (p : BQPPoint G) : Prop :=
  ∑ e : G.edgeSet, p.2.2 e = 1

lemma satisfiesChoiceZ_iff {G : SimpleGraph (X ⊕ Y)} [Fintype G.edgeSet] {p : BQPPoint G} :
    SatisfiesChoiceZ p ↔ ∑ e : G.edgeSet, p.2.2 e = 1 :=
  Iff.rfl

/-- The feasible binary set `S_{X,Y,Z}(G)` satisfying `{0, 1}` integrality, the quadratic
equations `z_{ij} = x_i y_j`, and all three single-choice constraints. -/
def bqpBinarySet [Fintype X] [Fintype Y] (G : SimpleGraph (X ⊕ Y)) [Fintype G.edgeSet] :
    Set (BQPPoint G) :=
  {p | IsBinaryBQP p ∧ SatisfiesQuadZ p ∧
    SatisfiesChoiceX p ∧ SatisfiesChoiceY p ∧ SatisfiesChoiceZ p}

lemma mem_bqpBinarySet_iff [Fintype X] [Fintype Y] {G : SimpleGraph (X ⊕ Y)}
    [Fintype G.edgeSet] {p : BQPPoint G} :
    p ∈ bqpBinarySet G ↔
      IsBinaryBQP p ∧ SatisfiesQuadZ p ∧
        SatisfiesChoiceX p ∧ SatisfiesChoiceY p ∧ SatisfiesChoiceZ p :=
  Iff.rfl

/-- The un-constrained binary set defined solely by `{0, 1}` integrality, `z_{ij} = x_i y_j`, and
`∑_{e ∈ E} z_e = 1` (without `SatisfiesChoiceX` or `SatisfiesChoiceY`), as written in
`content_v2.tex` lines 523–524. -/
def bqpBinarySetRaw (G : SimpleGraph (X ⊕ Y)) [Fintype G.edgeSet] : Set (BQPPoint G) :=
  {p | IsBinaryBQP p ∧ SatisfiesQuadZ p ∧ SatisfiesChoiceZ p}

lemma mem_bqpBinarySetRaw_iff {G : SimpleGraph (X ⊕ Y)} [Fintype G.edgeSet] {p : BQPPoint G} :
    p ∈ bqpBinarySetRaw G ↔ IsBinaryBQP p ∧ SatisfiesQuadZ p ∧ SatisfiesChoiceZ p :=
  Iff.rfl

/-- The Boolean quadric polytope `P_{X,Y,Z}(G) = conv(S_{X,Y,Z}(G))` with single-choice
constraints. -/
def bqpPolytope [Fintype X] [Fintype Y] (G : SimpleGraph (X ⊕ Y)) [Fintype G.edgeSet] :
    Set (BQPPoint G) :=
  convexHull ℝ (bqpBinarySet G)

theorem bqpPolytope_def [Fintype X] [Fintype Y] (G : SimpleGraph (X ⊕ Y)) [Fintype G.edgeSet] :
    bqpPolytope G = convexHull ℝ (bqpBinarySet G) := by
  unfold bqpPolytope; rfl

/-- The linear relaxation polytope `P̃` defined by `[0, 1]` box bounds, `∑_{i ∈ X} x_i = 1`,
`∑_{j ∈ N(i)} z_{ij} = x_i` for all `i ∈ X`, and `∑_{i ∈ N(j)} z_{ij} = y_j` for all
`j ∈ Y`. -/
def bqpLinearRelaxation [Fintype X] [Fintype Y] (G : SimpleGraph (X ⊕ Y))
    [DecidableRel G.Adj] : Set (BQPPoint G) :=
  {p | (∀ i, p.1 i ∈ Set.Icc (0 : ℝ) 1) ∧
       (∀ j, p.2.1 j ∈ Set.Icc (0 : ℝ) 1) ∧
       (∀ e, p.2.2 e ∈ Set.Icc (0 : ℝ) 1) ∧
       SatisfiesChoiceX p ∧
       (∀ i : X,
         ∑ j ∈ Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i) (Sum.inr j)),
           (if h : G.Adj (Sum.inl i) (Sum.inr j) then
             p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) = p.1 i) ∧
       (∀ j : Y,
         ∑ i ∈ Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j)),
           (if h : G.Adj (Sum.inl i) (Sum.inr j) then
             p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) = p.2.1 j)}

lemma mem_bqpLinearRelaxation_iff [Fintype X] [Fintype Y] {G : SimpleGraph (X ⊕ Y)}
    [DecidableRel G.Adj] {p : BQPPoint G} :
    p ∈ bqpLinearRelaxation G ↔
      (∀ i, p.1 i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j, p.2.1 j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ e, p.2.2 e ∈ Set.Icc (0 : ℝ) 1) ∧
      SatisfiesChoiceX p ∧
      (∀ i : X,
        ∑ j ∈ Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i) (Sum.inr j)),
          (if h : G.Adj (Sum.inl i) (Sum.inr j) then
            p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) = p.1 i) ∧
      (∀ j : Y,
        ∑ i ∈ Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j)),
          (if h : G.Adj (Sum.inl i) (Sum.inr j) then
            p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) = p.2.1 j) :=
  Iff.rfl

end BipartiteBQP

section RoutingModel

/-- A layer of two-qubit gates acting on circuit qubits `Q`. -/
abbrev CircuitLayer (Q : Type*) : Type _ :=
  Finset (Q × Q)

/-- A circuit layer `L` is valid when every gate `(p, q) ∈ L` acts on distinct qubits `p ≠ q`
and distinct gates in `L` act on pairwise disjoint qubit pairs. -/
def IsValidLayer {Q : Type*} (L : CircuitLayer Q) : Prop :=
  (∀ g ∈ L, g.1 ≠ g.2) ∧
  (∀ g₁ ∈ L, ∀ g₂ ∈ L, g₁ ≠ g₂ →
    g₁.1 ≠ g₂.1 ∧ g₁.1 ≠ g₂.2 ∧ g₁.2 ≠ g₂.1 ∧ g₁.2 ≠ g₂.2)

lemma isValidLayer_iff {Q : Type*} {L : CircuitLayer Q} :
    IsValidLayer L ↔
      (∀ g ∈ L, g.1 ≠ g.2) ∧
      (∀ g₁ ∈ L, ∀ g₂ ∈ L, g₁ ≠ g₂ →
        g₁.1 ≠ g₂.1 ∧ g₁.1 ≠ g₂.2 ∧ g₁.2 ≠ g₂.1 ∧ g₁.2 ≠ g₂.2) :=
  Iff.rfl

/-- Decision variables `(w, x, z)` of the Token Allocation Problem (TAP) on `N` circuit layers,
circuit qubits `Q`, and hardware vertices `V`. -/
structure TAPVars (Q V : Type*) (N : ℕ) where
  /-- Assignment indicator `w^t_{q, i}`: qubit `q` is mapped to hardware node `i` at layer `t`. -/
  w : Fin N → Q → V → ℝ
  /-- Transition indicator `x^t_{q, i, j}`: qubit `q` moves from `i` to `j` between `t` and
  `t + 1`. -/
  x : Fin (N - 1) → Q → V → V → ℝ
  /-- Gate-execution indicator `z^t_{(p, q), (i, j)}`: gate `(p, q)` runs along arc `(i, j)`
  at layer `t`. -/
  z : Fin N → (Q × Q) → V → V → ℝ

/-- Feasibility of a binary TAP variable assignment with respect to the quadratic gate-realization
constraints `z^t_{(p,q),(i,j)} = w^t_{p,i} · w^t_{q,j}`. -/
def IsTAPFeasible {Q V : Type*} [Fintype Q] [Fintype V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (v : TAPVars Q V N) : Prop :=
  (∀ (t : Fin (N - 1)) (i : V) (q : Q),
    v.w ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.sub_le N 1)⟩ q i = ∑ j : V, v.x t q i j) ∧
  (∀ (t : Fin (N - 1)) (i : V) (q : Q),
    v.w ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.2⟩ q i = ∑ j : V, v.x t q j i) ∧
  (∀ (t : Fin N) (q : Q), ∑ i : V, v.w t q i = 1) ∧
  (∀ (t : Fin N) (i : V), ∑ q : Q, v.w t q i ≤ 1) ∧
  (∀ (t : Fin N) (g : Q × Q), g ∈ L t →
    ∑ i : V, ∑ j : V, (if H.Adj i j then v.z t g i j else 0) = 1) ∧
  (∀ (t : Fin N) (g : Q × Q) (i j : V), g ∈ L t → H.Adj i j →
    v.z t g i j = v.w t g.1 i * v.w t g.2 j) ∧
  (∀ (t : Fin N) (i : V) (h0 : 0 < N),
    ∑ q : Q, v.w t q i = ∑ q : Q, v.w ⟨0, h0⟩ q i) ∧
  (∀ (t : Fin N) (q : Q) (i : V), v.w t q i ∈ ({0, 1} : Set ℝ)) ∧
  (∀ (t : Fin (N - 1)) (q : Q) (i j : V), v.x t q i j ∈ ({0, 1} : Set ℝ)) ∧
  (∀ (t : Fin N) (g : Q × Q) (i j : V), v.z t g i j ∈ ({0, 1} : Set ℝ))

lemma isTAPFeasible_iff {Q V : Type*} [Fintype Q] [Fintype V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (v : TAPVars Q V N) :
    IsTAPFeasible H L v ↔
      (∀ (t : Fin (N - 1)) (i : V) (q : Q),
        v.w ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.sub_le N 1)⟩ q i = ∑ j : V, v.x t q i j) ∧
      (∀ (t : Fin (N - 1)) (i : V) (q : Q),
        v.w ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.2⟩ q i = ∑ j : V, v.x t q j i) ∧
      (∀ (t : Fin N) (q : Q), ∑ i : V, v.w t q i = 1) ∧
      (∀ (t : Fin N) (i : V), ∑ q : Q, v.w t q i ≤ 1) ∧
      (∀ (t : Fin N) (g : Q × Q), g ∈ L t →
        ∑ i : V, ∑ j : V, (if H.Adj i j then v.z t g i j else 0) = 1) ∧
      (∀ (t : Fin N) (g : Q × Q) (i j : V), g ∈ L t → H.Adj i j →
        v.z t g i j = v.w t g.1 i * v.w t g.2 j) ∧
      (∀ (t : Fin N) (i : V) (h0 : 0 < N),
        ∑ q : Q, v.w t q i = ∑ q : Q, v.w ⟨0, h0⟩ q i) ∧
      (∀ (t : Fin N) (q : Q) (i : V), v.w t q i ∈ ({0, 1} : Set ℝ)) ∧
      (∀ (t : Fin (N - 1)) (q : Q) (i j : V), v.x t q i j ∈ ({0, 1} : Set ℝ)) ∧
      (∀ (t : Fin N) (g : Q × Q) (i j : V), v.z t g i j ∈ ({0, 1} : Set ℝ)) :=
  Iff.rfl

/-- McCormick linearization of the TAP model replacing `z^t_{(p,q),(i,j)} = w^t_{p,i} · w^t_{q,j}`
by the three standard McCormick inequalities. -/
def IsTAPMcCormickFeasible {Q V : Type*} [Fintype Q] [Fintype V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (v : TAPVars Q V N) : Prop :=
  (∀ (t : Fin (N - 1)) (i : V) (q : Q),
    v.w ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.sub_le N 1)⟩ q i = ∑ j : V, v.x t q i j) ∧
  (∀ (t : Fin (N - 1)) (i : V) (q : Q),
    v.w ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.2⟩ q i = ∑ j : V, v.x t q j i) ∧
  (∀ (t : Fin N) (q : Q), ∑ i : V, v.w t q i = 1) ∧
  (∀ (t : Fin N) (i : V), ∑ q : Q, v.w t q i ≤ 1) ∧
  (∀ (t : Fin N) (g : Q × Q), g ∈ L t →
    ∑ i : V, ∑ j : V, (if H.Adj i j then v.z t g i j else 0) = 1) ∧
  (∀ (t : Fin N) (g : Q × Q) (i j : V), g ∈ L t → H.Adj i j →
    v.z t g i j ≤ v.w t g.1 i ∧
    v.z t g i j ≤ v.w t g.2 j ∧
    v.w t g.1 i + v.w t g.2 j - 1 ≤ v.z t g i j) ∧
  (∀ (t : Fin N) (i : V) (h0 : 0 < N),
    ∑ q : Q, v.w t q i = ∑ q : Q, v.w ⟨0, h0⟩ q i) ∧
  (∀ (t : Fin N) (q : Q) (i : V), v.w t q i ∈ ({0, 1} : Set ℝ)) ∧
  (∀ (t : Fin (N - 1)) (q : Q) (i j : V), v.x t q i j ∈ ({0, 1} : Set ℝ)) ∧
  (∀ (t : Fin N) (g : Q × Q) (i j : V), v.z t g i j ∈ ({0, 1} : Set ℝ))

lemma isTAPMcCormickFeasible_iff {Q V : Type*} [Fintype Q] [Fintype V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (v : TAPVars Q V N) :
    IsTAPMcCormickFeasible H L v ↔
      (∀ (t : Fin (N - 1)) (i : V) (q : Q),
        v.w ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.sub_le N 1)⟩ q i = ∑ j : V, v.x t q i j) ∧
      (∀ (t : Fin (N - 1)) (i : V) (q : Q),
        v.w ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.2⟩ q i = ∑ j : V, v.x t q j i) ∧
      (∀ (t : Fin N) (q : Q), ∑ i : V, v.w t q i = 1) ∧
      (∀ (t : Fin N) (i : V), ∑ q : Q, v.w t q i ≤ 1) ∧
      (∀ (t : Fin N) (g : Q × Q), g ∈ L t →
        ∑ i : V, ∑ j : V, (if H.Adj i j then v.z t g i j else 0) = 1) ∧
      (∀ (t : Fin N) (g : Q × Q) (i j : V), g ∈ L t → H.Adj i j →
        v.z t g i j ≤ v.w t g.1 i ∧
        v.z t g i j ≤ v.w t g.2 j ∧
        v.w t g.1 i + v.w t g.2 j - 1 ≤ v.z t g i j) ∧
      (∀ (t : Fin N) (i : V) (h0 : 0 < N),
        ∑ q : Q, v.w t q i = ∑ q : Q, v.w ⟨0, h0⟩ q i) ∧
      (∀ (t : Fin N) (q : Q) (i : V), v.w t q i ∈ ({0, 1} : Set ℝ)) ∧
      (∀ (t : Fin (N - 1)) (q : Q) (i j : V), v.x t q i j ∈ ({0, 1} : Set ℝ)) ∧
      (∀ (t : Fin N) (g : Q × Q) (i j : V), v.z t g i j ∈ ({0, 1} : Set ℝ)) :=
  Iff.rfl

/-- Strengthened linear TAP formulation obtained from Lemma 2 by replacing the quadratic gate
equations with the degree-marginal equations `∑_{j ∈ N(i)} z = w_{p,i}` and
`∑_{i ∈ N(j)} z = w_{q,j}` while retaining single-choice `∑_{i ∈ V} w^t_{q,i} = 1` (covering
qubits not involved in any two-qubit gate at layer `t`). -/
def IsTAPTightFeasible {Q V : Type*} [Fintype Q] [Fintype V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (v : TAPVars Q V N) : Prop :=
  (∀ (t : Fin (N - 1)) (i : V) (q : Q),
    v.w ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.sub_le N 1)⟩ q i = ∑ j : V, v.x t q i j) ∧
  (∀ (t : Fin (N - 1)) (i : V) (q : Q),
    v.w ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.2⟩ q i = ∑ j : V, v.x t q j i) ∧
  (∀ (t : Fin N) (q : Q), ∑ i : V, v.w t q i = 1) ∧
  (∀ (t : Fin N) (i : V), ∑ q : Q, v.w t q i ≤ 1) ∧
  (∀ (t : Fin N) (g : Q × Q) (i : V), g ∈ L t →
    ∑ j : V, (if H.Adj i j then v.z t g i j else 0) = v.w t g.1 i) ∧
  (∀ (t : Fin N) (g : Q × Q) (j : V), g ∈ L t →
    ∑ i : V, (if H.Adj i j then v.z t g i j else 0) = v.w t g.2 j) ∧
  (∀ (t : Fin N) (i : V) (h0 : 0 < N),
    ∑ q : Q, v.w t q i = ∑ q : Q, v.w ⟨0, h0⟩ q i) ∧
  (∀ (t : Fin N) (q : Q) (i : V), v.w t q i ∈ ({0, 1} : Set ℝ)) ∧
  (∀ (t : Fin (N - 1)) (q : Q) (i j : V), v.x t q i j ∈ ({0, 1} : Set ℝ)) ∧
  (∀ (t : Fin N) (g : Q × Q) (i j : V), v.z t g i j ∈ ({0, 1} : Set ℝ))

lemma isTAPTightFeasible_iff {Q V : Type*} [Fintype Q] [Fintype V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (v : TAPVars Q V N) :
    IsTAPTightFeasible H L v ↔
      (∀ (t : Fin (N - 1)) (i : V) (q : Q),
        v.w ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.sub_le N 1)⟩ q i = ∑ j : V, v.x t q i j) ∧
      (∀ (t : Fin (N - 1)) (i : V) (q : Q),
        v.w ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.2⟩ q i = ∑ j : V, v.x t q j i) ∧
      (∀ (t : Fin N) (q : Q), ∑ i : V, v.w t q i = 1) ∧
      (∀ (t : Fin N) (i : V), ∑ q : Q, v.w t q i ≤ 1) ∧
      (∀ (t : Fin N) (g : Q × Q) (i : V), g ∈ L t →
        ∑ j : V, (if H.Adj i j then v.z t g i j else 0) = v.w t g.1 i) ∧
      (∀ (t : Fin N) (g : Q × Q) (j : V), g ∈ L t →
        ∑ i : V, (if H.Adj i j then v.z t g i j else 0) = v.w t g.2 j) ∧
      (∀ (t : Fin N) (i : V) (h0 : 0 < N),
        ∑ q : Q, v.w t q i = ∑ q : Q, v.w ⟨0, h0⟩ q i) ∧
      (∀ (t : Fin N) (q : Q) (i : V), v.w t q i ∈ ({0, 1} : Set ℝ)) ∧
      (∀ (t : Fin (N - 1)) (q : Q) (i j : V), v.x t q i j ∈ ({0, 1} : Set ℝ)) ∧
      (∀ (t : Fin N) (g : Q × Q) (i j : V), v.z t g i j ∈ ({0, 1} : Set ℝ)) :=
  Iff.rfl

/-- The hardware neighborhood `N((i, j)) = (N(i) \ {j}) ∪ (N(j) \ {i})` of an arc `(i, j)`. -/
def arcNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (i j : V) : Finset V :=
  Finset.univ.filter (fun k => (H.Adj i k ∧ k ≠ j) ∨ (H.Adj j k ∧ k ≠ i))

lemma arcNeighborhood_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (i j : V) :
    arcNeighborhood H i j =
      Finset.univ.filter (fun k => (H.Adj i k ∧ k ≠ j) ∨ (H.Adj j k ∧ k ≠ i)) := by
  unfold arcNeighborhood; rfl

@[simp]
lemma mem_arcNeighborhood_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {i j k : V} :
    k ∈ arcNeighborhood H i j ↔ (H.Adj i k ∧ k ≠ j) ∨ (H.Adj j k ∧ k ≠ i) := by
  simp [arcNeighborhood]

/-- CX-SQ crosstalk penalty `E_{(i,j), k} = max(0, (r^k_{(i,j)} - 1) E_k)`. -/
noncomputable def crosstalkCost {V : Type*} (errQubit : V → ℝ) (errRatio : V → V → V → ℝ)
    (i j k : V) : ℝ :=
  max 0 ((errRatio i j k - 1) * errQubit k)

lemma crosstalkCost_def {V : Type*} (errQubit : V → ℝ) (errRatio : V → V → V → ℝ)
    (i j k : V) :
    crosstalkCost errQubit errRatio i j k = max 0 ((errRatio i j k - 1) * errQubit k) := by
  unfold crosstalkCost; rfl

/-- Swap-distance cost term `c_swap = ∑_{t, q, i, j} d_H(i, j) x^t_{q, i, j}`. -/
noncomputable def swapCost {Q V : Type*} [Fintype Q] [Fintype V] {N : ℕ}
    (H : SimpleGraph V) (v : TAPVars Q V N) : ℝ :=
  ∑ t : Fin (N - 1), ∑ q : Q, ∑ i : V, ∑ j : V, (H.dist i j : ℝ) * v.x t q i j

lemma swapCost_def {Q V : Type*} [Fintype Q] [Fintype V] {N : ℕ}
    (H : SimpleGraph V) (v : TAPVars Q V N) :
    swapCost H v =
      ∑ t : Fin (N - 1), ∑ q : Q, ∑ i : V, ∑ j : V, (H.dist i j : ℝ) * v.x t q i j := by
  unfold swapCost; rfl

/-- Combined hardware noise cost `c_noise` comprising single-qubit, two-qubit CX, and CX-SQ
crosstalk penalties. -/
noncomputable def noiseCost {Q V : Type*} [Fintype Q] [Fintype V] [DecidableEq V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (errQubit : V → ℝ) (errCX : V → V → ℝ) (errRatio : V → V → V → ℝ)
    (v : TAPVars Q V N) : ℝ :=
  (∑ i : V, errQubit i * ∑ t : Fin N, ∑ q : Q, v.w t q i) +
  (∑ i : V, ∑ j : V, (if H.Adj i j then
    errCX i j * ∑ t : Fin N, ∑ g ∈ L t, v.z t g i j else 0)) +
  (∑ i : V, ∑ j : V, (if H.Adj i j then
    ∑ k ∈ arcNeighborhood H i j,
      crosstalkCost errQubit errRatio i j k *
        ∑ q : Q, ∑ t : Fin N, ∑ g ∈ L t, v.w t q k * v.z t g i j else 0))

lemma noiseCost_def {Q V : Type*} [Fintype Q] [Fintype V] [DecidableEq V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (errQubit : V → ℝ) (errCX : V → V → ℝ) (errRatio : V → V → V → ℝ)
    (v : TAPVars Q V N) :
    noiseCost H L errQubit errCX errRatio v =
      (∑ i : V, errQubit i * ∑ t : Fin N, ∑ q : Q, v.w t q i) +
      (∑ i : V, ∑ j : V, (if H.Adj i j then
        errCX i j * ∑ t : Fin N, ∑ g ∈ L t, v.z t g i j else 0)) +
      (∑ i : V, ∑ j : V, (if H.Adj i j then
        ∑ k ∈ arcNeighborhood H i j,
          crosstalkCost errQubit errRatio i j k *
            ∑ q : Q, ∑ t : Fin N, ∑ g ∈ L t, v.w t q k * v.z t g i j else 0)) := by
  unfold noiseCost; rfl

/-- Weighted multi-criteria objective `c = (1 - λ) · c_swap + λ · c_noise`. -/
noncomputable def combinedObjective {Q V : Type*} [Fintype Q] [Fintype V] [DecidableEq V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (errQubit : V → ℝ) (errCX : V → V → ℝ) (errRatio : V → V → V → ℝ)
    (lam : ℝ) (v : TAPVars Q V N) : ℝ :=
  (1 - lam) * swapCost H v + lam * noiseCost H L errQubit errCX errRatio v

lemma combinedObjective_def {Q V : Type*} [Fintype Q] [Fintype V] [DecidableEq V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (errQubit : V → ℝ) (errCX : V → V → ℝ) (errRatio : V → V → V → ℝ)
    (lam : ℝ) (v : TAPVars Q V N) :
    combinedObjective H L errQubit errCX errRatio lam v =
      (1 - lam) * swapCost H v + lam * noiseCost H L errQubit errCX errRatio v := by
  unfold combinedObjective; rfl

end RoutingModel

end Papers.arxiv_2401_06423
