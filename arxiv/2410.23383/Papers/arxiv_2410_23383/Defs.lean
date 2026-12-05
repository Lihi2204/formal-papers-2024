module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amr Elmasry, "Breaking the Bellman-Ford
   Shortest-Path Bound", arXiv:2410.23383, https://arxiv.org/abs/2410.23383. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Digraphs, Potentials, Reduced Weights, Admissible Subgraphs, and Snakes

Core definitions and Section 2.5–3.1 foundations for Amr Elmasry, *"Breaking the Bellman-Ford
Shortest-Path Bound"* (`arXiv:2410.23383`, compiled `main.tex`).

## Main definitions

- `Papers.arxiv_2410_23383.WeightedDigraph`: directed weighted graph `G = (V, A, ℓ)` built on
  Mathlib's `Digraph V` with real arc weights `ℓ : V → V → ℝ`.
- `Papers.arxiv_2410_23383.WeightedDigraph.reweight`: reduced-cost graph `G_d` with weights
  `ℓ_d(u, v) = ℓ(u, v) + d[u] - d[v]` (`main.tex:196–198`).
- `Papers.arxiv_2410_23383.WeightedDigraph.admissibleDigraph`,
  `Papers.arxiv_2410_23383.WeightedDigraph.nonnegDigraph`,
  `Papers.arxiv_2410_23383.WeightedDigraph.zeroDigraph`: subgraphs `G⁻` (nonpositive arcs),
  `G⁺` (nonnegative arcs), and zero-weight arcs (`main.tex:208, 366`).
- `Papers.arxiv_2410_23383.DirectedWalk` and
  `Papers.arxiv_2410_23383.WeightedDigraph.walkWeight`: directed walks and their total weights.
- `Papers.arxiv_2410_23383.WeightedDigraph.NoNegativeCycle`,
  `Papers.arxiv_2410_23383.WeightedDigraph.NoNonposCycle`, and
  `Papers.arxiv_2410_23383.IsAcyclic`: cycle-freeness hypotheses (`main.tex:59, 209–212`).
- `Papers.arxiv_2410_23383.Snake` and `Papers.arxiv_2410_23383.Snake.IsMaximal`: snakes
  (zero-weight tail followed by a negative head arc) and their lengths (`main.tex:219–223`).

## Main results

- `walkWeight_reweight`, `cycleWeight_reweight`, `walkWeight_reweight_le_iff`,
  `noNegativeCycle_reweight_iff`, `noNonposCycle_reweight_iff`: Section 2.5 potential reweighting
  invariance of shortest paths and negative cycles (`main.tex:199–204`).
- `admissibleDigraph_isAcyclic_of_noNonposCycle`, `admissibleDigraph_reweight_isAcyclic`,
  `reweight_lift_zero_cycles`: Section 2.6 acyclicity of `G⁻` and lifting of potentials from
  zero-cycle contractions (`main.tex:208–213`).
- `exists_nodup_walk_le_of_noNegativeCycle`: finite-graph cycle elimination preserving walk
  weight bounds.
-/

public section

namespace Papers.arxiv_2410_23383

section WeightedDigraphs

variable {V : Type*}

/-- A directed weighted graph `G = (V, A, ℓ)` consisting of a directed graph `digraph : Digraph V`
and an arc-weight function `weight : V → V → ℝ` (`main.tex:55–56`). -/
@[ext]
structure WeightedDigraph (V : Type*) where
  /-- Underlying directed graph of arcs `A`. -/
  digraph : Digraph V
  /-- Arc-weight function `ℓ(u, v) ∈ ℝ`. -/
  weight : V → V → ℝ

namespace WeightedDigraph

/-- The reduced-cost graph `G_d` with reduced arc weights `ℓ_d(u, v) = ℓ(u, v) + d u - d v`
(`main.tex:196–198`). -/
@[expose] def reweight (G : WeightedDigraph V) (d : V → ℝ) : WeightedDigraph V where
  digraph := G.digraph
  weight u v := G.weight u v + d u - d v

/-- Underlying digraph of `G.reweight d` is unchanged. -/
@[simp]
theorem reweight_digraph (G : WeightedDigraph V) (d : V → ℝ) :
    (G.reweight d).digraph = G.digraph :=
  rfl

/-- Arc weight of `G.reweight d`. -/
@[simp]
theorem reweight_weight (G : WeightedDigraph V) (d : V → ℝ) (u v : V) :
    (G.reweight d).weight u v = G.weight u v + d u - d v :=
  rfl

/-- Reweighting by the zero potential leaves `G` unchanged. -/
@[simp]
theorem reweight_zero (G : WeightedDigraph V) : G.reweight (fun _ ↦ 0) = G := by
  refine WeightedDigraph.ext rfl (funext fun _ ↦ funext fun _ ↦ ?_)
  simp only [reweight_weight, add_zero, sub_zero]

/-- Successive potential reweightings compose additively. -/
theorem reweight_reweight (G : WeightedDigraph V) (d₁ d₂ : V → ℝ) :
    (G.reweight d₁).reweight d₂ = G.reweight (fun x ↦ d₁ x + d₂ x) := by
  refine WeightedDigraph.ext rfl (funext fun _ ↦ funext fun _ ↦ ?_)
  simp only [reweight_weight]
  ring

/-- The admissible subgraph `G⁻` containing the arcs of `G` with nonpositive weight
(`main.tex:208`). -/
@[expose] def admissibleDigraph (G : WeightedDigraph V) : Digraph V where
  Adj u v := G.digraph.Adj u v ∧ G.weight u v ≤ 0

/-- Adjacency in `G.admissibleDigraph`. -/
theorem admissibleDigraph_adj (G : WeightedDigraph V) (u v : V) :
    G.admissibleDigraph.Adj u v ↔ G.digraph.Adj u v ∧ G.weight u v ≤ 0 :=
  Iff.rfl

/-- The nonnegative-arc subgraph `G⁺` containing the arcs of `G` with nonnegative weight
(`main.tex:366`). -/
@[expose] def nonnegDigraph (G : WeightedDigraph V) : Digraph V where
  Adj u v := G.digraph.Adj u v ∧ 0 ≤ G.weight u v

/-- Adjacency in `G.nonnegDigraph`. -/
theorem nonnegDigraph_adj (G : WeightedDigraph V) (u v : V) :
    G.nonnegDigraph.Adj u v ↔ G.digraph.Adj u v ∧ 0 ≤ G.weight u v :=
  Iff.rfl

/-- The zero-weight subgraph containing the arcs of `G` with weight `0` (used for snake tails,
`main.tex:219–220`). -/
@[expose] def zeroDigraph (G : WeightedDigraph V) : Digraph V where
  Adj u v := G.digraph.Adj u v ∧ G.weight u v = 0

/-- Adjacency in `G.zeroDigraph`. -/
theorem zeroDigraph_adj (G : WeightedDigraph V) (u v : V) :
    G.zeroDigraph.Adj u v ↔ G.digraph.Adj u v ∧ G.weight u v = 0 :=
  Iff.rfl

/-- `G` has at least one strictly negative arc. -/
def HasNegativeArc (G : WeightedDigraph V) : Prop :=
  ∃ u v : V, G.digraph.Adj u v ∧ G.weight u v < 0

/-- Characterization of `HasNegativeArc`. -/
theorem hasNegativeArc_iff (G : WeightedDigraph V) :
    G.HasNegativeArc ↔ ∃ u v : V, G.digraph.Adj u v ∧ G.weight u v < 0 :=
  Iff.rfl

/-- Every arc of `G` has nonnegative weight (`main.tex:204`). -/
def AllNonneg (G : WeightedDigraph V) : Prop :=
  ∀ u v : V, G.digraph.Adj u v → 0 ≤ G.weight u v

/-- Characterization of `AllNonneg`. -/
theorem allNonneg_iff (G : WeightedDigraph V) :
    G.AllNonneg ↔ ∀ u v : V, G.digraph.Adj u v → 0 ≤ G.weight u v :=
  Iff.rfl

/-- Having no negative arcs is equivalent to `AllNonneg`. -/
theorem not_hasNegativeArc_iff_allNonneg (G : WeightedDigraph V) :
    ¬ G.HasNegativeArc ↔ G.AllNonneg := by
  constructor
  · intro h u v hadj
    by_contra hlt
    push Not at hlt
    exact h ⟨u, v, hadj, hlt⟩
  · rintro hall ⟨u, v, hadj, hlt⟩
    linarith [hall u v hadj]

/-- A vertex `u` is the origin (source vertex) of a negative arc in `G` (`main.tex:236, 271`). -/
def IsNegOrigin (G : WeightedDigraph V) (u : V) : Prop :=
  ∃ v : V, G.digraph.Adj u v ∧ G.weight u v < 0

/-- Characterization of `IsNegOrigin`. -/
theorem isNegOrigin_iff (G : WeightedDigraph V) (u : V) :
    G.IsNegOrigin u ↔ ∃ v : V, G.digraph.Adj u v ∧ G.weight u v < 0 :=
  Iff.rfl

end WeightedDigraph

/-! ### Directed Walks, Weights, and Cycles -/

/-- A directed walk from `u` to `v` in a digraph `D`. -/
inductive DirectedWalk (D : Digraph V) : V → V → Type _
  /-- Empty walk of length `0` at a vertex `u`. -/
  | nil {u : V} : DirectedWalk D u u
  /-- Prepending a directed arc `u → v` to a walk from `v` to `w`. -/
  | cons {u v w : V} (h : D.Adj u v) (p : DirectedWalk D v w) : DirectedWalk D u w

namespace DirectedWalk

variable {D D₁ D₂ : Digraph V}

/-- The number of arcs in a directed walk. -/
def length : ∀ {u v : V}, DirectedWalk D u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

/-- Length of the empty walk is `0`. -/
@[simp]
theorem length_nil {u : V} : (DirectedWalk.nil (D := D) (u := u)).length = 0 := by
  rfl

/-- Length of `cons`. -/
@[simp]
theorem length_cons {u v w : V} (h : D.Adj u v) (p : DirectedWalk D v w) :
    (DirectedWalk.cons h p).length = p.length + 1 := by
  rfl

/-- Single-arc walk. -/
def single {u v : V} (h : D.Adj u v) : DirectedWalk D u v :=
  .cons h .nil

/-- Length of a single-arc walk is `1`. -/
@[simp]
theorem length_single {u v : V} (h : D.Adj u v) : (single h).length = 1 := by
  rfl

/-- Concatenation of directed walks. -/
def append : ∀ {u v w : V}, DirectedWalk D u v → DirectedWalk D v w → DirectedWalk D u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

/-- Appending to `nil`. -/
@[simp]
theorem nil_append {u v : V} (q : DirectedWalk D u v) : DirectedWalk.nil.append q = q := by
  rfl

/-- Appending `nil` on the right. -/
@[simp]
theorem append_nil : ∀ {u v : V} (p : DirectedWalk D u v), p.append .nil = p
  | _, _, .nil => rfl
  | _, _, .cons h p => congrArg (DirectedWalk.cons h) (append_nil p)

/-- Length of concatenated walks. -/
@[simp]
theorem length_append : ∀ {u v w : V} (p : DirectedWalk D u v) (q : DirectedWalk D v w),
    (p.append q).length = p.length + q.length
  | _, _, _, .nil, _ => (Nat.zero_add _).symm
  | _, _, _, .cons _ p, q => by
    simp only [append, length_cons, length_append p q]
    omega

/-- Push a walk along an inclusion of digraphs `∀ x y, D₁.Adj x y → D₂.Adj x y`. -/
def map : ∀ {u v : V}, DirectedWalk D₁ u v → (∀ {x y : V}, D₁.Adj x y → D₂.Adj x y) →
    DirectedWalk D₂ u v
  | _, _, .nil, _ => .nil
  | _, _, .cons h p, hsub => .cons (hsub h) (p.map hsub)

/-- Mapping `nil`. -/
@[simp]
theorem map_nil (hsub : ∀ {x y : V}, D₁.Adj x y → D₂.Adj x y) {u : V} :
    (DirectedWalk.nil (D := D₁) (u := u)).map hsub = .nil := by
  rfl

/-- Mapping `cons`. -/
@[simp]
theorem map_cons (hsub : ∀ {x y : V}, D₁.Adj x y → D₂.Adj x y) {u v w : V}
    (h : D₁.Adj u v) (p : DirectedWalk D₁ v w) :
    (DirectedWalk.cons h p).map hsub = .cons (hsub h) (p.map hsub) := by
  rfl

/-- Mapping a single-arc walk. -/
@[simp]
theorem map_single (hsub : ∀ {x y : V}, D₁.Adj x y → D₂.Adj x y) {u v : V} (h : D₁.Adj u v) :
    (single h).map hsub = single (hsub h) := by
  rfl

/-- Mapping preserves walk length. -/
@[simp]
theorem length_map (hsub : ∀ {x y : V}, D₁.Adj x y → D₂.Adj x y) :
    ∀ {u v : V} (p : DirectedWalk D₁ u v), (p.map hsub).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons _ p => by simp only [map_cons, length_cons, length_map hsub p]

/-- Mapping preserves walk concatenation. -/
theorem map_append (hsub : ∀ {x y : V}, D₁.Adj x y → D₂.Adj x y) :
    ∀ {u v w : V} (p : DirectedWalk D₁ u v) (q : DirectedWalk D₁ v w),
      (p.append q).map hsub = (p.map hsub).append (q.map hsub)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ p, q => by simp only [append, map_cons, map_append hsub p q]

/-- Mapping along the identity implication leaves a walk unchanged. -/
theorem map_id : ∀ {u v : V} (p : DirectedWalk D u v), p.map (fun h ↦ h) = p
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp only [map_cons, map_id q]

/-- Composition of `DirectedWalk.map`. -/
theorem map_map {D₃ : Digraph V}
    (f : ∀ {x y : V}, D₁.Adj x y → D₂.Adj x y)
    (g : ∀ {x y : V}, D₂.Adj x y → D₃.Adj x y) :
    ∀ {u v : V} (p : DirectedWalk D₁ u v), (p.map f).map g = p.map (fun h ↦ g (f h))
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp only [map_cons, map_map f g q]

/-- List of vertices visited by a directed walk. -/
def support : ∀ {u v : V}, DirectedWalk D u v → List V
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

/-- Support of `nil`. -/
@[simp]
theorem support_nil {u : V} : (DirectedWalk.nil (D := D) (u := u)).support = [u] := by
  rfl

/-- Support of `cons`. -/
@[simp]
theorem support_cons {u v w : V} (h : D.Adj u v) (p : DirectedWalk D v w) :
    (DirectedWalk.cons h p).support = u :: p.support := by
  rfl

/-- The support of a walk has length `p.length + 1`. -/
@[simp]
theorem length_support : ∀ {u v : V} (p : DirectedWalk D u v), p.support.length = p.length + 1
  | _, _, .nil => rfl
  | _, _, .cons _ p => by simp only [support_cons, List.length_cons, length_cons, length_support p]

/-- Mapping a walk preserves its vertex support. -/
@[simp]
theorem support_map (hsub : ∀ {x y : V}, D₁.Adj x y → D₂.Adj x y) :
    ∀ {u v : V} (p : DirectedWalk D₁ u v), (p.map hsub).support = p.support
  | _, _, .nil => rfl
  | _, _, .cons _ p => by simp only [map_cons, support_cons, support_map hsub p]

/-- The start vertex belongs to the walk support. -/
theorem start_mem_support : ∀ {u v : V} (p : DirectedWalk D u v), u ∈ p.support
  | _, _, .nil => List.mem_singleton_self _
  | _, _, .cons _ _ => List.mem_cons_self

/-- The end vertex belongs to the walk support. -/
theorem end_mem_support : ∀ {u v : V} (p : DirectedWalk D u v), v ∈ p.support
  | _, _, .nil => List.mem_singleton_self _
  | _, _, .cons _ p => List.mem_cons_of_mem _ (end_mem_support p)

/-- Total weight of a walk with respect to an arbitrary arc-weight function `w : V → V → ℝ`. -/
def weightAux (w : V → V → ℝ) : ∀ {u v : V}, DirectedWalk D u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v') _ p => w u v' + weightAux w p

/-- Auxiliary walk weight of `nil`. -/
@[simp]
theorem weightAux_nil (w : V → V → ℝ) {u : V} :
    (DirectedWalk.nil (D := D) (u := u)).weightAux w = 0 := by
  rfl

/-- Auxiliary walk weight of `cons`. -/
@[simp]
theorem weightAux_cons (w : V → V → ℝ) {u v x : V} (h : D.Adj u v) (p : DirectedWalk D v x) :
    (DirectedWalk.cons h p).weightAux w = w u v + p.weightAux w := by
  rfl

/-- Auxiliary walk weight is additive under concatenation. -/
theorem weightAux_append (w : V → V → ℝ) :
    ∀ {u v x : V} (p : DirectedWalk D u v) (q : DirectedWalk D v x),
      (p.append q).weightAux w = p.weightAux w + q.weightAux w
  | _, _, _, .nil, _ => by simp only [nil_append, weightAux_nil, zero_add]
  | _, _, _, .cons _ p, q => by
    simp only [append, weightAux_cons, weightAux_append w p q]
    ring

/-- Decomposing any nonempty directed walk into a prefix walk followed by its final arc. -/
theorem exists_snoc_of_pos {u v : V} :
    ∀ (p : DirectedWalk D u v), 0 < p.length →
      ∃ (x : V) (p' : DirectedWalk D u x), D.Adj x v ∧
        p'.length + 1 = p.length ∧
        ∀ w : V → V → ℝ, p.weightAux w = p'.weightAux w + w x v
  | .nil, hpos => absurd hpos (Nat.lt_irrefl 0)
  | .cons h .nil, _ =>
    ⟨_, .nil, h, rfl, fun w ↦ by simp only [weightAux_cons, weightAux_nil, add_zero, zero_add]⟩
  | .cons h₁ (.cons h₂ q), _ => by
    obtain ⟨x, q', hlast, hlen, hw⟩ := exists_snoc_of_pos (.cons h₂ q)
      (by simp only [length_cons]; omega)
    refine ⟨x, .cons h₁ q', hlast, by simp only [length_cons] at hlen ⊢; omega, fun w ↦ ?_⟩
    have hw' := hw w
    simp only [weightAux_cons] at hw' ⊢
    linarith

/-- Auxiliary walk weight is invariant under `DirectedWalk.map`. -/
@[simp]
theorem weightAux_map (w : V → V → ℝ) (hsub : ∀ {x y : V}, D₁.Adj x y → D₂.Adj x y) :
    ∀ {u v : V} (p : DirectedWalk D₁ u v), (p.map hsub).weightAux w = p.weightAux w
  | _, _, .nil => rfl
  | _, _, .cons _ p => by simp only [map_cons, weightAux_cons, weightAux_map w hsub p]

/-- Splitting a directed walk at any vertex appearing in its support. -/
theorem split_at_mem {u v x : V} :
    ∀ (p : DirectedWalk D u v), x ∈ p.support →
      ∃ (p₁ : DirectedWalk D u x) (p₂ : DirectedWalk D x v),
        p₁.length + p₂.length = p.length ∧
        ∀ w : V → V → ℝ, p₁.weightAux w + p₂.weightAux w = p.weightAux w
  | .nil, hx => by
    have hxu : x = u := List.mem_singleton.mp hx
    subst hxu
    exact ⟨.nil, .nil, rfl, fun _ ↦ by simp⟩
  | .cons h q, hx => by
    rcases List.mem_cons.mp hx with rfl | hxq
    · exact ⟨.nil, .cons h q, by simp, fun _ ↦ by simp⟩
    · obtain ⟨q₁, q₂, hlen, hw⟩ := split_at_mem q hxq
      refine ⟨.cons h q₁, q₂, by simp only [length_cons]; omega, fun w ↦ ?_⟩
      simp only [weightAux_cons]
      linarith [hw w]

/-- Any walk with a repeated vertex can be shortened by excising a nonempty directed cycle,
preserving additivity of all arc-weight sums. -/
theorem exists_shorten_of_not_nodup {u v : V} :
    ∀ (p : DirectedWalk D u v), ¬ p.support.Nodup →
      ∃ (z : V) (c : DirectedWalk D z z) (q : DirectedWalk D u v),
        0 < c.length ∧ q.length < p.length ∧
        ∀ w : V → V → ℝ, p.weightAux w = c.weightAux w + q.weightAux w
  | .nil, hnd => absurd (List.nodup_singleton _) hnd
  | .cons h p, hnd => by
    rw [support_cons, List.nodup_cons, not_and_or, not_not] at hnd
    rcases hnd with hu | hpnd
    · obtain ⟨p₁, p₂, hlen, hw⟩ := split_at_mem p hu
      refine ⟨_, .cons h p₁, p₂, by simp only [length_cons]; omega,
        by simp only [length_cons]; omega, fun w ↦ ?_⟩
      simp only [weightAux_cons]
      linarith [hw w]
    · obtain ⟨z, c, q, hclen, hqlen, hw⟩ := exists_shorten_of_not_nodup p hpnd
      refine ⟨z, c, .cons h q, hclen, by simp only [length_cons]; omega, fun w ↦ ?_⟩
      simp only [weightAux_cons]
      linarith [hw w]

/-- On a finite vertex type, every walk with distinct vertices has length strictly less than
`Fintype.card V`. -/
theorem length_lt_card_of_nodup [Fintype V] {u v : V} (p : DirectedWalk D u v)
    (hnd : p.support.Nodup) : p.length < Fintype.card V := by
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hcard : p.support.length ≤ Fintype.card V := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  rw [length_support] at hcard
  omega

end DirectedWalk

/-! ### Walk Weights, Cycle Conditions, and Section 2.5–2.6 Invariance -/

/-- A digraph `D` is acyclic if it contains no nonempty closed directed walk. -/
def IsAcyclic (D : Digraph V) : Prop :=
  ∀ (u : V) (c : DirectedWalk D u u), c.length = 0

/-- Characterization of `IsAcyclic`. -/
theorem isAcyclic_iff (D : Digraph V) :
    IsAcyclic D ↔ ∀ (u : V) (c : DirectedWalk D u u), c.length = 0 :=
  Iff.rfl

/-- An acyclic digraph is loopless. -/
theorem IsAcyclic.not_adj_self {D : Digraph V} (hD : IsAcyclic D) (u : V) : ¬ D.Adj u u := by
  intro hadj
  have h0 := hD u (.single hadj)
  simp at h0

/-- Any walk in an acyclic digraph has distinct vertices (`support.Nodup`). -/
theorem IsAcyclic.support_nodup {D : Digraph V} (hD : IsAcyclic D) {u v : V}
    (p : DirectedWalk D u v) : p.support.Nodup := by
  by_contra hnd
  obtain ⟨z, c, _, hpos, _, _⟩ := p.exists_shorten_of_not_nodup hnd
  have h0 := hD z c
  omega

/-- If a natural-number vertex order strictly increases along every arc, the digraph is acyclic. -/
theorem isAcyclic_of_order_lt {D : Digraph V} (f : V → ℕ)
    (hf : ∀ u v : V, D.Adj u v → f u < f v) : IsAcyclic D := by
  have hmono : ∀ {u v : V} (p : DirectedWalk D u v), 0 < p.length → f u < f v := by
    intro u v p
    induction p with
    | nil => intro h; simp only [DirectedWalk.length_nil] at h; omega
    | @cons x y _ hxy q ih =>
      intro _
      cases q with
      | nil => exact hf x y hxy
      | cons _ _ =>
        exact lt_trans (hf x y hxy) (ih (by simp only [DirectedWalk.length_cons]; omega))
  intro u c
  by_contra hne
  have hlt := hmono c (Nat.pos_of_ne_zero hne)
  exact lt_irrefl (f u) hlt

namespace WeightedDigraph

/-- Total weight `ℓ(P)` of a directed walk `P` in `G` (`main.tex:199`). -/
def walkWeight (G : WeightedDigraph V) {u v : V} (p : DirectedWalk G.digraph u v) : ℝ :=
  p.weightAux G.weight

/-- `walkWeight` equals `weightAux G.weight`. -/
theorem walkWeight_eq_weightAux (G : WeightedDigraph V) {u v : V}
    (p : DirectedWalk G.digraph u v) : G.walkWeight p = p.weightAux G.weight := by
  rfl

/-- `walkWeight` of a mapped walk equals its auxiliary weight sum `p.weightAux G.weight`. -/
theorem walkWeight_map_eq_weightAux (G : WeightedDigraph V) {D₁ : Digraph V}
    (hsub : ∀ {x y : V}, D₁.Adj x y → G.digraph.Adj x y)
    {u v : V} (p : DirectedWalk D₁ u v) :
    G.walkWeight (p.map hsub) = p.weightAux G.weight := by
  simp only [walkWeight, DirectedWalk.weightAux_map]

/-- Weight of the empty walk is `0`. -/
@[simp]
theorem walkWeight_nil (G : WeightedDigraph V) {u : V} :
    G.walkWeight (DirectedWalk.nil (D := G.digraph) (u := u)) = 0 := by
  rfl

/-- Weight of `cons`. -/
@[simp]
theorem walkWeight_cons (G : WeightedDigraph V) {u v w : V}
    (h : G.digraph.Adj u v) (p : DirectedWalk G.digraph v w) :
    G.walkWeight (DirectedWalk.cons h p) = G.weight u v + G.walkWeight p := by
  rfl

/-- Weight of a single-arc walk. -/
@[simp]
theorem walkWeight_single (G : WeightedDigraph V) {u v : V} (h : G.digraph.Adj u v) :
    G.walkWeight (DirectedWalk.single h) = G.weight u v := by
  simp only [DirectedWalk.single, walkWeight_cons, walkWeight_nil, add_zero]

/-- Walk weight is additive under walk concatenation. -/
theorem walkWeight_append (G : WeightedDigraph V) {u v w : V}
    (p : DirectedWalk G.digraph u v) (q : DirectedWalk G.digraph v w) :
    G.walkWeight (p.append q) = G.walkWeight p + G.walkWeight q :=
  p.weightAux_append G.weight q

/-- Every walk in `G⁺` has nonnegative weight. -/
theorem walkWeight_nonneg_of_nonnegDigraph (G : WeightedDigraph V) {u v : V} :
    ∀ (p : DirectedWalk G.nonnegDigraph u v),
      0 ≤ G.walkWeight (p.map (fun {_ _} (h : G.nonnegDigraph.Adj _ _) ↦ h.1))
  | .nil => by simp only [DirectedWalk.map_nil, walkWeight_nil, le_refl]
  | .cons h q => by
    simp only [DirectedWalk.map_cons, walkWeight_cons]
    linarith [h.2, walkWeight_nonneg_of_nonnegDigraph G q]

/-- Every walk in `G⁻` has nonpositive weight. -/
theorem walkWeight_nonpos_of_admissibleDigraph (G : WeightedDigraph V) {u v : V} :
    ∀ (p : DirectedWalk G.admissibleDigraph u v),
      G.walkWeight (p.map (fun {_ _} (h : G.admissibleDigraph.Adj _ _) ↦ h.1)) ≤ 0
  | .nil => by simp only [DirectedWalk.map_nil, walkWeight_nil, le_refl]
  | .cons h q => by
    simp only [DirectedWalk.map_cons, walkWeight_cons]
    linarith [h.2, walkWeight_nonpos_of_admissibleDigraph G q]

/-- Every walk in `G.zeroDigraph` has weight `0`. -/
theorem walkWeight_eq_zero_of_zeroDigraph (G : WeightedDigraph V) {u v : V} :
    ∀ (p : DirectedWalk G.zeroDigraph u v),
      G.walkWeight (p.map (fun {_ _} (h : G.zeroDigraph.Adj _ _) ↦ h.1)) = 0
  | .nil => by simp only [DirectedWalk.map_nil, walkWeight_nil]
  | .cons h q => by
    simp only [DirectedWalk.map_cons, walkWeight_cons, h.2, zero_add]
    exact walkWeight_eq_zero_of_zeroDigraph G q

/-- **Section 2.5 telescoping identity (`main.tex:200`)**: for any directed walk `P` from `u` to
`v`, `ℓ_d(P) = ℓ(P) + d[u] - d[v]`. -/
theorem walkWeight_reweight (G : WeightedDigraph V) (d : V → ℝ) :
    ∀ {u v : V} (p : DirectedWalk G.digraph u v),
      (G.reweight d).walkWeight p = G.walkWeight p + d u - d v
  | _, _, .nil => by simp only [walkWeight, DirectedWalk.weightAux, zero_add, sub_self]
  | _, _, .cons _ q => by
    have ih := walkWeight_reweight G d q
    simp only [walkWeight, DirectedWalk.weightAux, reweight_weight] at ih ⊢
    linarith

/-- **Section 2.5 cycle invariance (`main.tex:202`)**: for any closed walk `C`,
`ℓ_d(C) = ℓ(C)`. -/
theorem cycleWeight_reweight (G : WeightedDigraph V) (d : V → ℝ) {u : V}
    (c : DirectedWalk G.digraph u u) :
    (G.reweight d).walkWeight c = G.walkWeight c := by
  rw [walkWeight_reweight]
  ring

/-- **Section 2.5 shortest-path preservation (`main.tex:201`)**: potential reweighting preserves
all walk-weight comparisons between any fixed pair of endpoints `u, v`. -/
theorem walkWeight_reweight_le_iff (G : WeightedDigraph V) (d : V → ℝ) {u v : V}
    (p q : DirectedWalk G.digraph u v) :
    (G.reweight d).walkWeight p ≤ (G.reweight d).walkWeight q ↔
      G.walkWeight p ≤ G.walkWeight q := by
  rw [walkWeight_reweight, walkWeight_reweight]
  constructor <;> intro h <;> linarith

/-- `G` has no negative-weight directed cycle (`main.tex:59, 203`). -/
def NoNegativeCycle (G : WeightedDigraph V) : Prop :=
  ∀ (u : V) (c : DirectedWalk G.digraph u u), 0 < c.length → 0 ≤ G.walkWeight c

/-- Characterization of `NoNegativeCycle`. -/
theorem noNegativeCycle_iff (G : WeightedDigraph V) :
    G.NoNegativeCycle ↔
      ∀ (u : V) (c : DirectedWalk G.digraph u u), 0 < c.length → 0 ≤ G.walkWeight c :=
  Iff.rfl

/-- `G` has no nonpositive-weight directed cycle (neither negative cycles nor zero cycles,
the standing assumption after zero-cycle contraction in Section 2.6, `main.tex:209–212`). -/
def NoNonposCycle (G : WeightedDigraph V) : Prop :=
  ∀ (u : V) (c : DirectedWalk G.digraph u u), 0 < c.length → 0 < G.walkWeight c

/-- Characterization of `NoNonposCycle`. -/
theorem noNonposCycle_iff (G : WeightedDigraph V) :
    G.NoNonposCycle ↔
      ∀ (u : V) (c : DirectedWalk G.digraph u u), 0 < c.length → 0 < G.walkWeight c :=
  Iff.rfl

/-- Absence of nonpositive cycles implies absence of negative cycles. -/
theorem NoNonposCycle.noNegativeCycle {G : WeightedDigraph V} (h : G.NoNonposCycle) :
    G.NoNegativeCycle :=
  fun u c hc ↦ (h u c hc).le

/-- Every acyclic weighted digraph has no nonpositive cycles. -/
theorem noNonposCycle_of_isAcyclic {G : WeightedDigraph V} (h : IsAcyclic G.digraph) :
    G.NoNonposCycle := by
  intro u c hpos
  have h0 := h u c
  omega

/-- **Section 2.5 negative-cycle invariance (`main.tex:203`)**: `G_d` has no negative cycle if
and only if `G` has no negative cycle. -/
theorem noNegativeCycle_reweight_iff (G : WeightedDigraph V) (d : V → ℝ) :
    (G.reweight d).NoNegativeCycle ↔ G.NoNegativeCycle := by
  constructor <;> intro h u c hpos
  · have hc := h u c hpos
    rwa [cycleWeight_reweight G d c] at hc
  · rw [cycleWeight_reweight G d c]
    exact h u c hpos

/-- Absence of nonpositive cycles is invariant under potential reweighting. -/
theorem noNonposCycle_reweight_iff (G : WeightedDigraph V) (d : V → ℝ) :
    (G.reweight d).NoNonposCycle ↔ G.NoNonposCycle := by
  constructor <;> intro h u c hpos
  · have hc := h u c hpos
    rwa [cycleWeight_reweight G d c] at hc
  · rw [cycleWeight_reweight G d c]
    exact h u c hpos

/-- **Section 2.6 acyclicity of `G⁻` (`main.tex:209–212`)**: if `G` has no nonpositive cycles
(no negative cycles and no zero cycles), then the admissible subgraph `G⁻` is acyclic. -/
theorem admissibleDigraph_isAcyclic_of_noNonposCycle {G : WeightedDigraph V}
    (h : G.NoNonposCycle) : IsAcyclic G.admissibleDigraph := by
  intro u c
  by_contra hne
  have hpos : 0 < (c.map (fun {_ _} (e : G.admissibleDigraph.Adj _ _) ↦ e.1)).length := by
    rw [DirectedWalk.length_map]
    exact Nat.pos_of_ne_zero hne
  have hgt := h u (c.map (fun {_ _} (e : G.admissibleDigraph.Adj _ _) ↦ e.1)) hpos
  have hle := G.walkWeight_nonpos_of_admissibleDigraph c
  linarith

/-- After any potential reweighting of a graph without nonpositive cycles, the admissible
subgraph remains acyclic. -/
theorem admissibleDigraph_reweight_isAcyclic {G : WeightedDigraph V}
    (h : G.NoNonposCycle) (d : V → ℝ) : IsAcyclic (G.reweight d).admissibleDigraph :=
  admissibleDigraph_isAcyclic_of_noNonposCycle ((noNonposCycle_reweight_iff G d).mpr h)

/-- **Section 2.6 lifting potentials from zero-cycle contraction (`main.tex:213`)**: given a
contraction map `q : V → Q` sending every arc with `q u = q v` to a zero-weight arc and any
potential `dQ : Q → ℝ` making all cross-component arcs nonnegative, the lifted potential
`dQ ∘ q` makes all arcs of `G` nonnegative. -/
theorem reweight_lift_zero_cycles {Q : Type*} (G : WeightedDigraph V) (q : V → Q) (dQ : Q → ℝ)
    (hintra : ∀ u v : V, G.digraph.Adj u v → q u = q v → 0 ≤ G.weight u v)
    (hinter : ∀ u v : V, G.digraph.Adj u v → q u ≠ q v →
      0 ≤ G.weight u v + dQ (q u) - dQ (q v)) :
    (G.reweight (dQ ∘ q)).AllNonneg := by
  intro u v hadj
  simp only [reweight_weight, Function.comp_apply]
  by_cases hq : q u = q v
  · rw [hq, add_sub_cancel_right]
    exact hintra u v hadj hq
  · exact hinter u v hadj hq

/-- Finite-graph cycle elimination: on a finite vertex type, if every nonempty cycle in a
subdigraph `H ≤ G.digraph` has nonnegative weight in `G`, then every `H`-walk can be shortened to
a vertex-distinct `H`-walk (of length `< Fintype.card V`) with no larger weight. -/
theorem exists_nodup_walk_le_of_noNegativeCycle [Fintype V] (G : WeightedDigraph V)
    (H : Digraph V) (hH : ∀ {x y : V}, H.Adj x y → G.digraph.Adj x y)
    (hcyc : ∀ (z : V) (c : DirectedWalk H z z),
      0 < c.length → 0 ≤ G.walkWeight (c.map hH))
    {u v : V} (p : DirectedWalk H u v) :
    ∃ q : DirectedWalk H u v,
      q.support.Nodup ∧ q.length < Fintype.card V ∧
      G.walkWeight (q.map hH) ≤ G.walkWeight (p.map hH) := by
  suffices h : ∀ n : ℕ, ∀ (p : DirectedWalk H u v), p.length = n →
      ∃ q : DirectedWalk H u v,
        q.support.Nodup ∧ q.length < Fintype.card V ∧
        G.walkWeight (q.map hH) ≤ G.walkWeight (p.map hH) from
    h p.length p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    by_cases hnd : p.support.Nodup
    · exact ⟨p, hnd, p.length_lt_card_of_nodup hnd, le_rfl⟩
    · obtain ⟨z, c, p', hclen, hplt, hw⟩ := p.exists_shorten_of_not_nodup hnd
      obtain ⟨q, hqnd, hqlt, hqw⟩ := ih p'.length (hp ▸ hplt) p' rfl
      refine ⟨q, hqnd, hqlt, hqw.trans ?_⟩
      have hcw : 0 ≤ G.walkWeight (c.map hH) := hcyc z c hclen
      have hwp : G.walkWeight (p.map hH) =
          G.walkWeight (c.map hH) + G.walkWeight (p'.map hH) := by
        simpa [walkWeight, DirectedWalk.weightAux_map] using hw G.weight
      linarith

end WeightedDigraph

/-! ### Snakes (`main.tex:218–226`) -/

/-- A *snake* in `G`: a zero-weight directed walk (the *tail*) ending at `mid`, followed by a
strictly negative arc `(mid, stop)` (the *head*) (`main.tex:219–223`). -/
structure Snake (G : WeightedDigraph V) where
  /-- Starting vertex of the snake's zero-weight tail. -/
  start : V
  /-- Source vertex of the snake's negative head arc. -/
  mid : V
  /-- Target vertex of the snake's negative head arc. -/
  stop : V
  /-- Zero-weight tail from `start` to `mid`. -/
  tail : DirectedWalk G.zeroDigraph start mid
  /-- The negative head arc `(mid, stop)`. -/
  head : G.digraph.Adj mid stop
  /-- Strict negativity of the head arc. -/
  head_neg : G.weight mid stop < 0

namespace Snake

/-- The length (size) of a snake is the number of arcs it contains: `tail.length + 1`
(`main.tex:222`). -/
@[expose] def length {G : WeightedDigraph V} (s : Snake G) : ℕ :=
  s.tail.length + 1

/-- Length of a snake equals `tail.length + 1`. -/
theorem length_eq_tail_add_one {G : WeightedDigraph V} (s : Snake G) :
    s.length = s.tail.length + 1 :=
  rfl

/-- Every snake has length at least `1`. -/
theorem one_le_length {G : WeightedDigraph V} (s : Snake G) : 1 ≤ s.length :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- A snake is *maximal* (matching `main.tex:219`: "a maximal-length segment that has zero or more
consecutive arcs with zero weight followed by one arc with negative weight") if no zero-weight
arc enters its start vertex. -/
def IsMaximal {G : WeightedDigraph V} (s : Snake G) : Prop :=
  ∀ x : V, ¬ G.zeroDigraph.Adj x s.start

/-- Characterization of `Snake.IsMaximal`. -/
theorem isMaximal_iff {G : WeightedDigraph V} (s : Snake G) :
    s.IsMaximal ↔ ∀ x : V, ¬ G.zeroDigraph.Adj x s.start :=
  Iff.rfl

/-- Every negative arc forms a snake of length `1` (empty tail). -/
def ofNegArc {G : WeightedDigraph V} {u v : V} (hadj : G.digraph.Adj u v)
    (hneg : G.weight u v < 0) : Snake G where
  start := u
  mid := u
  stop := v
  tail := .nil
  head := hadj
  head_neg := hneg

/-- Length of `Snake.ofNegArc` is `1`. -/
@[simp]
theorem length_ofNegArc {G : WeightedDigraph V} {u v : V} (hadj : G.digraph.Adj u v)
    (hneg : G.weight u v < 0) : (ofNegArc hadj hneg).length = 1 := by
  rfl

/-- On a finite graph whose zero-weight subgraph is acyclic, every snake extends to a maximal
snake with the same head arc and at least as large length. -/
theorem exists_maximal_extension [Finite V] {G : WeightedDigraph V}
    (hzero : IsAcyclic G.zeroDigraph) (s : Snake G) :
    ∃ s' : Snake G, s'.mid = s.mid ∧ s'.stop = s.stop ∧ s.length ≤ s'.length ∧ s'.IsMaximal := by
  let _ : Fintype V := Fintype.ofFinite V
  suffices h : ∀ k : ℕ, ∀ s : Snake G, Fintype.card V - s.tail.length = k →
      ∃ s' : Snake G,
        s'.mid = s.mid ∧ s'.stop = s.stop ∧ s.length ≤ s'.length ∧ s'.IsMaximal from
    h (Fintype.card V - s.tail.length) s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hk
    by_cases hmax : s.IsMaximal
    · exact ⟨s, rfl, rfl, le_rfl, hmax⟩
    · rw [isMaximal_iff] at hmax
      push Not at hmax
      obtain ⟨x, hx⟩ := hmax
      let s₁ : Snake G :=
        { start := x
          mid := s.mid
          stop := s.stop
          tail := .cons hx s.tail
          head := s.head
          head_neg := s.head_neg }
      have hs₁_lt : s₁.tail.length < Fintype.card V :=
        s₁.tail.length_lt_card_of_nodup (hzero.support_nodup s₁.tail)
      have hk_lt : Fintype.card V - s₁.tail.length < k := by
        simp only [s₁, DirectedWalk.length_cons] at hs₁_lt ⊢
        omega
      obtain ⟨s', hmid, hstop, hlen, hmax'⟩ := ih _ hk_lt s₁ rfl
      refine ⟨s', hmid, hstop, ?_, hmax'⟩
      have hs_le : s.length ≤ s₁.length := by
        simp only [length, s₁, DirectedWalk.length_cons]
        omega
      exact hs_le.trans hlen

end Snake

end WeightedDigraphs

end Papers.arxiv_2410_23383
