module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Kowalik, "Edge-coloring sparse
   graphs with $\Delta$ colors in quasilinear time", arXiv:2401.13839,
   https://arxiv.org/abs/2401.13839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Edge-Coloring Sparse Graphs with $\Delta$ Colors

Core graph-theoretic definitions for the formalization of Łukasz Kowalik,
*Edge-coloring sparse graphs with $\Delta$ colors in quasilinear time* (`arXiv:2401.13839`):

- Degree-`d` neighbor counts `degCount` ($d^d(v)$), $(D, u)$-weak edges `IsWeakAt`,
  $D$-weak edges `IsWeakEdge`, strong edges `IsStrongEdge`, and weak/strong vertices
  (Section 1.4 and Section 2, `main.tex:212-271`).
- Partial $D$-edge-colorings `PartialEdgeColoring` on simple graphs, used colors `usedColors`
  ($\pi(v)$), free colors `freeColors` ($\bar{\pi}(v)$), single-edge updates, and bridges to
  `SimpleGraph.EdgeColoring` (Section 3, `main.tex:393-398`).
- Alternating-path color types `AltType` (unordered distinct color pairs or empty) and
  adjacency-list graph representations `IsAdjList` (`main.tex:398, 524, 629-633`).

Canonical upstream carriers are reused directly: `SimpleGraph`, `SimpleGraph.maxDegree`,
`SimpleGraph.averageDegree`, `SimpleGraph.maxAverageDegree`, `SimpleGraph.degeneracy`, and
`SimpleGraph.EdgeColoring`.
-/

public section

namespace Papers.arxiv_2401_13839

open SimpleGraph

section WeakEdges

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of neighbors of `v` in `G` having degree exactly `d` (denoted $d^d(v)$ in
`main.tex:263`). -/
def degCount (d : ℕ) (v : V) : ℕ :=
  ((G.neighborFinset v).filter fun u ↦ G.degree u = d).card

/-- Explicit cardinality formula for `degCount`. -/
theorem degCount_eq_card_filter (d : ℕ) (v : V) :
    degCount G d v = ((G.neighborFinset v).filter fun u ↦ G.degree u = d).card := by
  rfl

/-- Every degree-`d` neighbor count is bounded by the vertex degree. -/
theorem degCount_le_degree (d : ℕ) (v : V) : degCount G d v ≤ G.degree v := by
  rw [degCount, ← G.card_neighborFinset_eq_degree v]
  exact Finset.card_filter_le _ _

/-- If `v` is adjacent to `u` and `G.degree u ≠ d`, then `degCount G d v + 1 ≤ G.degree v`. -/
theorem degCount_add_one_le_degree_of_adj_ne {d : ℕ} {u v : V} (huv : G.Adj v u)
    (hne : G.degree u ≠ d) : degCount G d v + 1 ≤ G.degree v := by
  classical
  rw [degCount, ← G.card_neighborFinset_eq_degree v]
  have hsub : (G.neighborFinset v).filter (fun w ↦ G.degree w = d) ⊆
      (G.neighborFinset v).erase u := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
    exact ⟨fun hwu ↦ hne (hwu ▸ hw.2), hw.1⟩
  have hle := Finset.card_le_card hsub
  have hu : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv
  have herase : ((G.neighborFinset v).erase u).card + 1 = (G.neighborFinset v).card :=
    Finset.card_erase_add_one hu
  omega

/-- An edge `uv` is `(D, u)`-weak if `u` and `v` are adjacent and
`d^D(u) ≤ D - d(v) + [d(v) = D]`, written without truncated subtraction as
`d^D(u) + d(v) ≤ D + [d(v) = D]` (`main.tex:218, 265`). -/
@[expose]
def IsWeakAt (D : ℕ) (u v : V) : Prop :=
  G.Adj u v ∧ degCount G D u + G.degree v ≤ D + if G.degree v = D then 1 else 0

instance instDecidableIsWeakAt (D : ℕ) (u v : V) : Decidable (IsWeakAt G D u v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Equivalence with the subtraction form `d^D(u) ≤ D - d(v) + [d(v) = D]` when `d(v) ≤ D`. -/
theorem isWeakAt_iff_sub {D : ℕ} {u v : V} (hv : G.degree v ≤ D) :
    IsWeakAt G D u v ↔
      G.Adj u v ∧ degCount G D u ≤ D - G.degree v + if G.degree v = D then 1 else 0 := by
  unfold IsWeakAt
  constructor <;> rintro ⟨hadj, h⟩ <;> exact ⟨hadj, by omega⟩

/-- An edge `e = s(u, v)` is `D`-weak if it is `(D, u)`-weak or `(D, v)`-weak
(`main.tex:266`). -/
@[expose]
def IsWeakEdge (D : ℕ) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v ↦ IsWeakAt G D u v ∨ IsWeakAt G D v u, fun _ _ ↦ propext or_comm⟩ e

instance instDecidableIsWeakEdge (D : ℕ) (e : Sym2 V) : Decidable (IsWeakEdge G D e) :=
  Quot.recOnSubsingleton e fun p ↦
    inferInstanceAs (Decidable (IsWeakAt G D p.1 p.2 ∨ IsWeakAt G D p.2 p.1))

/-- Characterization of `IsWeakEdge` on a pair `s(u, v)`. -/
@[simp]
theorem isWeakEdge_mk_iff (D : ℕ) (u v : V) :
    IsWeakEdge G D s(u, v) ↔ IsWeakAt G D u v ∨ IsWeakAt G D v u :=
  Iff.rfl

/-- Every `D`-weak edge belongs to `G.edgeSet`. -/
theorem IsWeakEdge.mem_edgeSet {D : ℕ} {e : Sym2 V} (h : IsWeakEdge G D e) : e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases (isWeakEdge_mk_iff G D u v).mp h with ⟨hadj, _⟩ | ⟨hadj, _⟩
    · exact hadj
    · exact hadj.symm

/-- An edge is `D`-strong if it lies in `G.edgeSet` and is not `D`-weak (`main.tex:269`). -/
@[expose]
def IsStrongEdge (D : ℕ) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ¬ IsWeakEdge G D e

instance instDecidableIsStrongEdge (D : ℕ) (e : Sym2 V) : Decidable (IsStrongEdge G D e) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A vertex is `D`-weak if it is incident to at least one `D`-weak edge (`main.tex:270`). -/
@[expose]
def IsWeakVertex (D : ℕ) (v : V) : Prop :=
  ∃ w : V, IsWeakEdge G D s(v, w)

instance instDecidableIsWeakVertex (D : ℕ) (v : V) : Decidable (IsWeakVertex G D v) :=
  Fintype.decidableExistsFintype

/-- A vertex is `D`-strong if it is not `D`-weak (`main.tex:270`). -/
@[expose]
def IsStrongVertex (D : ℕ) (v : V) : Prop :=
  ¬ IsWeakVertex G D v

instance instDecidableIsStrongVertex (D : ℕ) (v : V) : Decidable (IsStrongVertex G D v) :=
  inferInstanceAs (Decidable (¬ _))

/-- A vertex is `D`-strong iff it is not `D`-weak. -/
theorem isStrongVertex_iff_not_weak (D : ℕ) (v : V) :
    IsStrongVertex G D v ↔ ¬ IsWeakVertex G D v :=
  Iff.rfl

/-- The finset of `D`-weak edges of `G`. -/
def weakEdgeFinset (D : ℕ) : Finset (Sym2 V) :=
  G.edgeFinset.filter (IsWeakEdge G D)

/-- Membership characterization for `weakEdgeFinset`. -/
theorem mem_weakEdgeFinset {D : ℕ} {e : Sym2 V} :
    e ∈ weakEdgeFinset G D ↔ IsWeakEdge G D e := by
  simp only [weakEdgeFinset, Finset.mem_filter, mem_edgeFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.mem_edgeSet, h⟩⟩

/-- Every edge of `G` is `D`-weak whenever `D ≥ Δ(G) + 1` (`main.tex:267`). -/
theorem isWeakAt_of_maxDegree_lt {D : ℕ} (hD : G.maxDegree < D) {u v : V} (huv : G.Adj u v) :
    IsWeakAt G D u v := by
  refine ⟨huv, ?_⟩
  have hzero : degCount G D u = 0 := by
    rw [degCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hw
    have hle := G.degree_le_maxDegree w
    omega
  have hv := G.degree_le_maxDegree v
  omega

/-- When `G.maxDegree < D`, every edge of `G` is `D`-weak. -/
theorem weakEdgeFinset_eq_edgeFinset_of_maxDegree_lt {D : ℕ} (hD : G.maxDegree < D) :
    weakEdgeFinset G D = G.edgeFinset := by
  ext e
  rw [mem_weakEdgeFinset, mem_edgeFinset]
  refine ⟨fun h ↦ h.mem_edgeSet, fun he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    exact Or.inl (isWeakAt_of_maxDegree_lt G hD he)

/-- If `s(x, y)` is a `D`-strong edge and `G.maxDegree ≤ D`, then
`d(x) + d(y) ≥ D + 2` (`main.tex:296`). -/
theorem degree_add_degree_ge_of_isStrongEdge {D : ℕ} (hD : G.maxDegree ≤ D) {x y : V}
    (hstrong : IsStrongEdge G D s(x, y)) : D + 2 ≤ G.degree x + G.degree y := by
  have hadj : G.Adj x y := hstrong.1
  have hnotx : ¬ IsWeakAt G D x y := fun h ↦ hstrong.2 (Or.inl h)
  have hgt : D + (if G.degree y = D then 1 else 0) < degCount G D x + G.degree y := by
    unfold IsWeakAt at hnotx
    push Not at hnotx
    exact hnotx hadj
  have hy_le : G.degree y ≤ D := (G.degree_le_maxDegree y).trans hD
  by_cases hyD : G.degree y = D
  · have hdx : degCount G D x ≤ G.degree x := degCount_le_degree G D x
    simp only [hyD, ↓reduceIte] at hgt
    omega
  · have hdx : degCount G D x + 1 ≤ G.degree x :=
      degCount_add_one_le_degree_of_adj_ne G hadj hyD
    simp only [hyD, ↓reduceIte] at hgt
    omega

/-- If `s(x, y)` is a `D`-strong edge and `G.maxDegree ≤ D`, then `2 ≤ d(y)`
(`main.tex:297`). -/
theorem two_le_degree_of_isStrongEdge {D : ℕ} (hD : G.maxDegree ≤ D) {x y : V}
    (hstrong : IsStrongEdge G D s(x, y)) : 2 ≤ G.degree y := by
  have hsum := degree_add_degree_ge_of_isStrongEdge G hD hstrong
  have hx_le : G.degree x ≤ D := (G.degree_le_maxDegree x).trans hD
  omega

/-- If `s(x, y)` is `D`-strong, then `d^D(x) ≥ D - d(y) + [d(y) = D] + 1`. -/
theorem degCount_ge_of_isStrongEdge {D : ℕ} {x y : V} (hstrong : IsStrongEdge G D s(x, y)) :
    D + (if G.degree y = D then 1 else 0) + 1 ≤ degCount G D x + G.degree y := by
  have hadj : G.Adj x y := hstrong.1
  have hnotx : ¬ IsWeakAt G D x y := fun h ↦ hstrong.2 (Or.inl h)
  unfold IsWeakAt at hnotx
  push Not at hnotx
  have hgt := hnotx hadj
  omega

end WeakEdges

section PartialColoring

variable {V : Type*} {G : SimpleGraph V} {D : ℕ}

/-- A partial `D`-edge-coloring of a simple graph `G`: assigns colors in `Fin D` to a subset of
`G.edgeSet` (and `none` to uncolored edges and non-edges) such that distinct incident edges
receive distinct colors (`main.tex:395`). -/
@[ext]
structure PartialEdgeColoring (G : SimpleGraph V) (D : ℕ) where
  /-- Color assigned to each unordered pair of vertices (`none` if uncolored or non-edge). -/
  color : Sym2 V → Option (Fin D)
  /-- Non-edges are never assigned a color. -/
  color_eq_none_of_notMem : ∀ e, e ∉ G.edgeSet → color e = none
  /-- Distinct edges sharing a vertex do not receive the same color. -/
  proper : ∀ ⦃e₁ e₂ : Sym2 V⦄ ⦃x : V⦄ ⦃c : Fin D⦄,
    e₁ ≠ e₂ → x ∈ e₁ → x ∈ e₂ → color e₁ = some c → color e₂ ≠ some c

namespace PartialEdgeColoring

/-- The empty partial `D`-edge-coloring leaving all edges uncolored. -/
def empty (G : SimpleGraph V) (D : ℕ) : PartialEdgeColoring G D where
  color := fun _ ↦ none
  color_eq_none_of_notMem := fun _ _ ↦ rfl
  proper := fun _ _ _ _ _ _ _ h ↦ by cases h

/-- If two edges incident to `x` receive the same color `c`, then they are equal. -/
theorem eq_of_color_eq (π : PartialEdgeColoring G D) {u v₁ v₂ : V} {c : Fin D}
    (h₁ : π.color s(u, v₁) = some c) (h₂ : π.color s(u, v₂) = some c) : v₁ = v₂ := by
  by_contra hne
  have heq : s(u, v₁) ≠ s(u, v₂) := by
    intro hs
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact hne rfl
  exact π.proper heq (Sym2.mem_mk_left u v₁) (Sym2.mem_mk_left u v₂) h₁ h₂

/-- A colored pair `s(u, v)` is an edge of `G`. -/
theorem adj_of_color_eq_some (π : PartialEdgeColoring G D) {u v : V} {c : Fin D}
    (h : π.color s(u, v) = some c) : G.Adj u v := by
  by_contra hna
  have hnone := π.color_eq_none_of_notMem s(u, v) hna
  rw [hnone] at h
  cases h

/-- Convert a total `SimpleGraph.EdgeColoring G (Fin D)` into a `PartialEdgeColoring G D`. -/
def ofEdgeColoring [DecidablePred (· ∈ G.edgeSet)] (c : G.EdgeColoring (Fin D)) :
    PartialEdgeColoring G D where
  color e := if h : e ∈ G.edgeSet then some (c ⟨e, h⟩) else none
  color_eq_none_of_notMem e he := by simp [he]
  proper e₁ e₂ x col hne hx₁ hx₂ h₁ h₂ := by
    by_cases he₁ : e₁ ∈ G.edgeSet <;> by_cases he₂ : e₂ ∈ G.edgeSet
    · simp only [he₁, ↓reduceDIte, Option.some.injEq] at h₁
      simp only [he₂, ↓reduceDIte, Option.some.injEq] at h₂
      have hsub : (⟨e₁, he₁⟩ : G.edgeSet) ≠ ⟨e₂, he₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
      exact c.ne_of_mem hsub hx₁ hx₂ (h₁.trans h₂.symm)
    · simp [he₂] at h₂
    · simp [he₁] at h₁
    · simp [he₁] at h₁

/-- Convert a `PartialEdgeColoring G D` coloring all edges of `G` into a canonical
`SimpleGraph.EdgeColoring G (Fin D)`. -/
def toEdgeColoring (π : PartialEdgeColoring G D)
    (hfull : ∀ e ∈ G.edgeSet, (π.color e).isSome) : G.EdgeColoring (Fin D) :=
  SimpleGraph.EdgeColoring.mk
    (fun e ↦ (π.color e.1).get (hfull e.1 e.2))
    (fun e₁ e₂ x hne hx₁ hx₂ heq ↦ by
      have h1 : π.color e₁.1 = some ((π.color e₁.1).get (hfull e₁.1 e₁.2)) :=
        (Option.some_get _).symm
      have h2 : π.color e₂.1 = some ((π.color e₂.1).get (hfull e₂.1 e₂.2)) :=
        (Option.some_get _).symm
      rw [← heq] at h2
      exact π.proper (fun h ↦ hne (Subtype.ext h)) hx₁ hx₂ h1 h2)

/-- Erase the color of a single edge `e`. -/
def eraseColor [DecidableEq V] (π : PartialEdgeColoring G D) (e : Sym2 V) :
    PartialEdgeColoring G D where
  color e' := if e' = e then none else π.color e'
  color_eq_none_of_notMem e' he' := by
    split_ifs
    · rfl
    · exact π.color_eq_none_of_notMem e' he'
  proper e₁ e₂ x c hne hx₁ hx₂ h₁ h₂ := by
    split_ifs at h₁ h₂
    exact π.proper hne hx₁ hx₂ h₁ h₂

variable [Fintype V] [DecidableRel G.Adj]

/-- The finset of edges of `G` currently colored by `π`. -/
def coloredEdges (π : PartialEdgeColoring G D) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ (π.color e).isSome

/-- The finset of edges of `G` currently uncolored by `π`. -/
def uncoloredEdges (π : PartialEdgeColoring G D) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ (π.color e).isNone

/-- Membership characterization for `coloredEdges`. -/
theorem mem_coloredEdges (π : PartialEdgeColoring G D) {e : Sym2 V} :
    e ∈ π.coloredEdges ↔ e ∈ G.edgeSet ∧ (π.color e).isSome := by
  simp [coloredEdges]

/-- Membership characterization for `uncoloredEdges`. -/
theorem mem_uncoloredEdges (π : PartialEdgeColoring G D) {e : Sym2 V} :
    e ∈ π.uncoloredEdges ↔ e ∈ G.edgeSet ∧ π.color e = none := by
  simp [uncoloredEdges]

/-- `coloredEdges` and `uncoloredEdges` partition `G.edgeFinset`. -/
theorem card_coloredEdges_add_uncoloredEdges (π : PartialEdgeColoring G D) :
    π.coloredEdges.card + π.uncoloredEdges.card = G.edgeFinset.card := by
  classical
  have hdisj : Disjoint π.coloredEdges π.uncoloredEdges := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [coloredEdges, uncoloredEdges, Finset.mem_filter] at h1 h2
    cases h : π.color e <;> simp [h] at h1 h2
  have hunion : π.coloredEdges ∪ π.uncoloredEdges = G.edgeFinset := by
    ext e
    simp only [Finset.mem_union, coloredEdges, uncoloredEdges, Finset.mem_filter]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      cases h : π.color e with
      | none => exact Or.inr ⟨he, rfl⟩
      | some _ => exact Or.inl ⟨he, rfl⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- The finset of colors used on edges incident to `v` (denoted $\pi(v)$ in `main.tex:396`). -/
def usedColors (π : PartialEdgeColoring G D) (v : V) : Finset (Fin D) :=
  (G.neighborFinset v).biUnion fun u ↦ (π.color s(v, u)).toFinset

/-- The finset of colors free at `v` (denoted $\bar{\pi}(v)$ in `main.tex:397`). -/
def freeColors (π : PartialEdgeColoring G D) (v : V) : Finset (Fin D) :=
  Finset.univ \ π.usedColors v

/-- Membership characterization of `usedColors`. -/
theorem mem_usedColors (π : PartialEdgeColoring G D) {v : V} {c : Fin D} :
    c ∈ π.usedColors v ↔ ∃ u : V, G.Adj v u ∧ π.color s(v, u) = some c := by
  simp [usedColors]

/-- Membership characterization of `freeColors`. -/
theorem mem_freeColors (π : PartialEdgeColoring G D) {v : V} {c : Fin D} :
    c ∈ π.freeColors v ↔ c ∉ π.usedColors v := by
  simp [freeColors]

/-- A color is free at `v` iff no incident edge has that color. -/
theorem mem_freeColors_iff_forall (π : PartialEdgeColoring G D) {v : V} {c : Fin D} :
    c ∈ π.freeColors v ↔ ∀ u : V, G.Adj v u → π.color s(v, u) ≠ some c := by
  rw [mem_freeColors, mem_usedColors]
  push Not
  rfl

/-- `|usedColors π v| + |freeColors π v| = D`. -/
theorem card_usedColors_add_freeColors (π : PartialEdgeColoring G D) (v : V) :
    (π.usedColors v).card + (π.freeColors v).card = D := by
  have hsub : π.usedColors v ⊆ Finset.univ := Finset.subset_univ _
  rw [freeColors, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hle : (π.usedColors v).card ≤ D := by
    calc (π.usedColors v).card ≤ (Finset.univ : Finset (Fin D)).card := Finset.card_le_card hsub
      _ = D := Fintype.card_fin D
  omega

/-- The number of uncolored edges incident to `v`. -/
def uncoloredDeg (π : PartialEdgeColoring G D) (v : V) : ℕ :=
  ((G.neighborFinset v).filter fun u ↦ π.color s(v, u) = none).card

/-- Two partial colorings with identical `usedColors` at `v` have identical `freeColors` at `v`. -/
theorem freeColors_eq_of_usedColors_eq {π₁ π₂ : PartialEdgeColoring G D} {v : V}
    (h : π₁.usedColors v = π₂.usedColors v) : π₁.freeColors v = π₂.freeColors v := by
  simp [freeColors, h]

/-- `usedColors` of the empty partial coloring is empty at every vertex. -/
theorem usedColors_empty (D : ℕ) (v : V) :
    (PartialEdgeColoring.empty G D).usedColors v = ∅ := by
  ext c; simp [mem_usedColors, empty]

/-- `uncoloredEdges` of the empty partial coloring is all of `G.edgeFinset`. -/
theorem uncoloredEdges_empty (D : ℕ) :
    (PartialEdgeColoring.empty G D).uncoloredEdges = G.edgeFinset := by
  ext e; simp [mem_uncoloredEdges, empty]

/-- Explicit cardinality formula for `uncoloredDeg`. -/
theorem uncoloredDeg_eq_card (π : PartialEdgeColoring G D) (v : V) :
    π.uncoloredDeg v = ((G.neighborFinset v).filter fun u ↦ π.color s(v, u) = none).card := by
  rfl

/-- `|usedColors π v| + uncoloredDeg π v = G.degree v`. -/
theorem card_usedColors_add_uncoloredDeg (π : PartialEdgeColoring G D) (v : V) :
    (π.usedColors v).card + π.uncoloredDeg v = G.degree v := by
  classical
  let coloredNbrs := (G.neighborFinset v).filter fun u ↦ (π.color s(v, u)).isSome
  have hbij : (π.usedColors v).card = coloredNbrs.card := by
    symm
    refine Finset.card_bij (fun u hu ↦ (π.color s(v, u)).get (Finset.mem_filter.mp hu).2)
      ?_ ?_ ?_
    · intro u hu
      rw [mem_usedColors]
      exact ⟨u, (G.mem_neighborFinset v u).mp (Finset.mem_filter.mp hu).1,
        (Option.some_get _).symm⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : π.color s(v, u₁) = some ((π.color s(v, u₁)).get (Finset.mem_filter.mp hu₁).2) :=
        (Option.some_get _).symm
      have h2 : π.color s(v, u₂) = some ((π.color s(v, u₂)).get (Finset.mem_filter.mp hu₂).2) :=
        (Option.some_get _).symm
      rw [← heq] at h2
      exact π.eq_of_color_eq h1 h2
    · intro c hc
      rw [mem_usedColors] at hc
      obtain ⟨u, huv, hcu⟩ := hc
      refine ⟨u, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr huv, by simp [hcu]⟩, ?_⟩
      simp [hcu]
  rw [hbij, uncoloredDeg, ← G.card_neighborFinset_eq_degree v]
  have hpart := Finset.card_filter_add_card_filter_not (s := G.neighborFinset v)
    (p := fun u ↦ (π.color s(v, u)).isSome)
  convert hpart using 2
  congr 1
  ext u
  cases π.color s(v, u) <;> simp

/-- `|usedColors π v| ≤ G.degree v`. -/
theorem card_usedColors_le_degree (π : PartialEdgeColoring G D) (v : V) :
    (π.usedColors v).card ≤ G.degree v := by
  have h := π.card_usedColors_add_uncoloredDeg v
  omega

/-- When `G.degree v ≤ D`, `|freeColors π v| ≥ uncoloredDeg π v` and
`|freeColors π v| = D - |usedColors π v| ≥ D - G.degree v + uncoloredDeg π v`. -/
theorem card_freeColors_ge_uncoloredDeg (π : PartialEdgeColoring G D) {v : V}
    (hv : G.degree v ≤ D) : π.uncoloredDeg v ≤ (π.freeColors v).card := by
  have h1 := π.card_usedColors_add_freeColors v
  have h2 := π.card_usedColors_add_uncoloredDeg v
  omega

/-- If `s(v, u)` is uncolored in `π` and `G.degree v ≤ D`, then `|freeColors π v| ≥ 1`. -/
theorem freeColors_nonempty_of_uncolored (π : PartialEdgeColoring G D) {v u : V}
    (huv : G.Adj v u) (hnone : π.color s(v, u) = none) (hv : G.degree v ≤ D) :
    (π.freeColors v).Nonempty := by
  rw [← Finset.card_pos]
  have hmem : u ∈ (G.neighborFinset v).filter fun w ↦ π.color s(v, w) = none :=
    Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr huv, hnone⟩
  have hpos : 0 < π.uncoloredDeg v := Finset.card_pos.mpr ⟨u, hmem⟩
  exact lt_of_lt_of_le hpos (π.card_freeColors_ge_uncoloredDeg hv)

/-- Set or overwrite the color of an edge `s(u, v)` to `c`, assuming `c` is free at both `u` and
`v` (after erasing `s(u, v)` if already colored, or directly when `c` is free at `u` and `v`). -/
def setColor [DecidableEq V] (π : PartialEdgeColoring G D) {u v : V} (huv : G.Adj u v)
    (c : Fin D) (hu : c ∈ π.freeColors u) (hv : c ∈ π.freeColors v) :
    PartialEdgeColoring G D where
  color e := if e = s(u, v) then some c else π.color e
  color_eq_none_of_notMem e he := by
    have hne : e ≠ s(u, v) := fun h ↦ he (h ▸ huv)
    simp [hne, π.color_eq_none_of_notMem e he]
  proper e₁ e₂ x col hne hx₁ hx₂ h₁ h₂ := by
    by_cases he₁ : e₁ = s(u, v)
    · subst he₁
      have he₂ : e₂ ≠ s(u, v) := hne.symm
      simp only [↓reduceIte, Option.some.injEq] at h₁
      simp only [he₂, ↓reduceIte] at h₂
      subst h₁
      have he₂_mem : e₂ ∈ G.edgeSet := by
        by_contra hna
        rw [π.color_eq_none_of_notMem e₂ hna] at h₂
        cases h₂
      induction e₂ using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hx₁ hx₂
        rcases hx₁ with rfl | rfl
        · rcases hx₂ with rfl | rfl
          · exact (π.mem_freeColors_iff_forall.mp hu) b he₂_mem h₂
          · rw [Sym2.eq_swap] at h₂
            exact (π.mem_freeColors_iff_forall.mp hu) a he₂_mem.symm h₂
        · rcases hx₂ with rfl | rfl
          · exact (π.mem_freeColors_iff_forall.mp hv) b he₂_mem h₂
          · rw [Sym2.eq_swap] at h₂
            exact (π.mem_freeColors_iff_forall.mp hv) a he₂_mem.symm h₂
    · by_cases he₂ : e₂ = s(u, v)
      · subst he₂
        simp only [he₁, ↓reduceIte] at h₁
        simp only [↓reduceIte, Option.some.injEq] at h₂
        subst h₂
        have he₁_mem : e₁ ∈ G.edgeSet := by
          by_contra hna
          rw [π.color_eq_none_of_notMem e₁ hna] at h₁
          cases h₁
        induction e₁ using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hx₁ hx₂
          rcases hx₂ with rfl | rfl
          · rcases hx₁ with rfl | rfl
            · exact (π.mem_freeColors_iff_forall.mp hu) b he₁_mem h₁
            · rw [Sym2.eq_swap] at h₁
              exact (π.mem_freeColors_iff_forall.mp hu) a he₁_mem.symm h₁
          · rcases hx₁ with rfl | rfl
            · exact (π.mem_freeColors_iff_forall.mp hv) b he₁_mem h₁
            · rw [Sym2.eq_swap] at h₁
              exact (π.mem_freeColors_iff_forall.mp hv) a he₁_mem.symm h₁
      · simp only [he₁, he₂, ↓reduceIte] at h₁ h₂
        exact π.proper hne hx₁ hx₂ h₁ h₂

/-- `setColor` colors `s(u, v)` with `c` and leaves all other edges unchanged. -/
theorem setColor_apply [DecidableEq V] (π : PartialEdgeColoring G D) {u v : V} (huv : G.Adj u v)
    (c : Fin D) (hu : c ∈ π.freeColors u) (hv : c ∈ π.freeColors v) (e : Sym2 V) :
    (π.setColor huv c hu hv).color e = if e = s(u, v) then some c else π.color e := by
  rfl

/-- `setColor` adds `s(u, v)` to `coloredEdges`. -/
theorem coloredEdges_setColor [DecidableEq V] (π : PartialEdgeColoring G D) {u v : V}
    (huv : G.Adj u v) (c : Fin D) (hu : c ∈ π.freeColors u) (hv : c ∈ π.freeColors v) :
    (π.setColor huv c hu hv).coloredEdges = insert s(u, v) π.coloredEdges := by
  ext e
  simp only [mem_coloredEdges, setColor_apply, Finset.mem_insert]
  by_cases he : e = s(u, v)
  · subst he; simp [huv]
  · simp [he]

/-- `setColor` does not change `usedColors` at any vertex `w ∉ {u, v}`. -/
theorem usedColors_setColor_of_ne [DecidableEq V] (π : PartialEdgeColoring G D) {u v w : V}
    (huv : G.Adj u v) (c : Fin D) (hu : c ∈ π.freeColors u) (hv : c ∈ π.freeColors v)
    (hwu : w ≠ u) (hwv : w ≠ v) :
    (π.setColor huv c hu hv).usedColors w = π.usedColors w := by
  ext col
  simp only [mem_usedColors, setColor_apply]
  constructor <;> rintro ⟨z, hwz, hcol⟩
  · have hne : s(w, z) ≠ s(u, v) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hwu rfl
      · exact hwv rfl
    simp only [hne, ↓reduceIte] at hcol
    exact ⟨z, hwz, hcol⟩
  · have hne : s(w, z) ≠ s(u, v) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hwu rfl
      · exact hwv rfl
    exact ⟨z, hwz, by simp [hne, hcol]⟩

/-- After `setColor` on a previously uncolored edge `s(u, v)`, `usedColors` at `u` inserts `c`. -/
theorem usedColors_setColor_left_of_none [DecidableEq V] (π : PartialEdgeColoring G D) {u v : V}
    (huv : G.Adj u v) (hnone : π.color s(u, v) = none) (c : Fin D) (hu : c ∈ π.freeColors u)
    (hv : c ∈ π.freeColors v) :
    (π.setColor huv c hu hv).usedColors u = insert c (π.usedColors u) := by
  ext col
  simp only [mem_usedColors, setColor_apply, Finset.mem_insert]
  constructor
  · rintro ⟨z, huz, hcol⟩
    by_cases hz : z = v
    · subst hz; simp only [↓reduceIte, Option.some.injEq] at hcol; exact Or.inl hcol.symm
    · have hne : s(u, z) ≠ s(u, v) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hz rfl
        · exact G.loopless.irrefl u huv
      simp only [hne, ↓reduceIte] at hcol
      exact Or.inr ⟨z, huz, hcol⟩
  · rintro (rfl | ⟨z, huz, hcol⟩)
    · exact ⟨v, huv, by simp⟩
    · have hz : z ≠ v := by
        rintro rfl; rw [hnone] at hcol; cases hcol
      have hne : s(u, z) ≠ s(u, v) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hz rfl
        · exact G.loopless.irrefl u huv
      exact ⟨z, huz, by simp [hne, hcol]⟩

/-- After `setColor` overwriting an existing color `c_old` on `s(u, v)` with `c`, `usedColors`
at `u` replaces `c_old` with `c`. -/
theorem usedColors_setColor_left_of_some [DecidableEq V] (π : PartialEdgeColoring G D) {u v : V}
    (huv : G.Adj u v) {cOld : Fin D} (hold : π.color s(u, v) = some cOld) (c : Fin D)
    (hu : c ∈ π.freeColors u) (hv : c ∈ π.freeColors v) :
    (π.setColor huv c hu hv).usedColors u = insert c ((π.usedColors u).erase cOld) := by
  ext col
  simp only [mem_usedColors, setColor_apply, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨z, huz, hcol⟩
    by_cases hz : z = v
    · subst hz; simp only [↓reduceIte, Option.some.injEq] at hcol; exact Or.inl hcol.symm
    · have hne : s(u, z) ≠ s(u, v) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hz rfl
        · exact G.loopless.irrefl u huv
      simp only [hne, ↓reduceIte] at hcol
      refine Or.inr ⟨?_, z, huz, hcol⟩
      rintro rfl
      exact hz (π.eq_of_color_eq hcol hold)
  · rintro (rfl | ⟨hne_col, z, huz, hcol⟩)
    · exact ⟨v, huv, by simp⟩
    · have hz : z ≠ v := by
        rintro rfl; rw [hold] at hcol; exact hne_col (Option.some.inj hcol).symm
      have hne : s(u, z) ≠ s(u, v) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hz rfl
        · exact G.loopless.irrefl u huv
      exact ⟨z, huz, by simp [hne, hcol]⟩

/-- After `setColor` overwriting `cOld` on `s(u, v)` with `c`, `cOld` becomes free at `u`. -/
theorem old_mem_freeColors_setColor_left [DecidableEq V] (π : PartialEdgeColoring G D) {u v : V}
    (huv : G.Adj u v) {cOld : Fin D} (hold : π.color s(u, v) = some cOld) (c : Fin D)
    (hu : c ∈ π.freeColors u) (hv : c ∈ π.freeColors v) :
    cOld ∈ (π.setColor huv c hu hv).freeColors u := by
  rw [mem_freeColors, usedColors_setColor_left_of_some π huv hold c hu hv]
  simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, or_false]
  rintro rfl
  exact (π.mem_freeColors_iff_forall.mp hu) v huv hold

end PartialEdgeColoring

end PartialColoring

section AltTypesAndAdjList

/-- The type of a maximal alternating path: either empty (`none`) or an unordered pair `{a, b}`
of distinct colors (`some ⟨s(a, b), _⟩`) (`main.tex:398, 629-633`). -/
abbrev AltType (D : ℕ) : Type :=
  Option { p : Sym2 (Fin D) // ¬ p.IsDiag }

/-- Construct a non-empty `AltType` from two distinct colors `a ≠ b`. -/
@[expose] def altTypePair {D : ℕ} {a b : Fin D} (hab : a ≠ b) : AltType D :=
  some ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩

/-- `altTypePair hab` is never `none`. -/
theorem altTypePair_ne_none {D : ℕ} {a b : Fin D} (hab : a ≠ b) : altTypePair hab ≠ none := by
  simp [altTypePair]

/-- `altTypePair` is symmetric in its two colors. -/
theorem altTypePair_comm {D : ℕ} {a b : Fin D} (hab : a ≠ b) :
    altTypePair hab = altTypePair hab.symm := by
  simp [altTypePair, Sym2.eq_swap]

/-- Equality characterization for `altTypePair`. -/
theorem altTypePair_eq_iff {D : ℕ} {a b c d : Fin D} (hab : a ≠ b) (hcd : c ≠ d) :
    altTypePair hab = altTypePair hcd ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp [altTypePair]

/-- The number of alternating-path types is `D.choose 2 + 1` (`main.tex:633`). -/
theorem card_altType (D : ℕ) : Fintype.card (AltType D) = D.choose 2 + 1 := by
  classical
  rw [Fintype.card_option]
  congr 1
  have hcard : Fintype.card { p : Sym2 (Fin D) // ¬ p.IsDiag } =
      (Finset.univ.filter fun p : Sym2 (Fin D) ↦ ¬ p.IsDiag).card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  have hcompl : (Finset.univ.filter fun p : Sym2 (Fin D) ↦ ¬ p.IsDiag).card +
      (Finset.univ.filter fun p : Sym2 (Fin D) ↦ p.IsDiag).card =
      Fintype.card (Sym2 (Fin D)) := by
    simpa [add_comm] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Sym2 (Fin D)))) (p := fun p ↦ p.IsDiag)
  have hdiag : (Finset.univ.filter fun p : Sym2 (Fin D) ↦ p.IsDiag).card = D := by
    have heq : (Finset.univ : Finset (Fin D)).card =
        (Finset.univ.filter fun p : Sym2 (Fin D) ↦ p.IsDiag).card := by
      refine Finset.card_bij (fun (i : Fin D) _ ↦ s(i, i)) (fun i _ ↦ by simp)
        (fun i₁ _ i₂ _ h ↦ (Sym2.eq_iff.mp h).elim (fun h ↦ h.1) (fun h ↦ h.1)) (fun p hp ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      induction p using Sym2.ind with
      | _ a b =>
        rw [Sym2.mk_isDiag_iff] at hp
        exact ⟨a, Finset.mem_univ a, by simp [hp]⟩
    simpa using heq.symm
  have hsym2 : Fintype.card (Sym2 (Fin D)) = (D + 1).choose 2 := by
    rw [Sym2.card, Fintype.card_fin]
  have hchoose : (D + 1).choose 2 = D.choose 2 + D := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  omega

/-- For `1 ≤ D`, the number of alternating-path types is at most `D ^ 2` (`main.tex:633`). -/
theorem card_altType_le_sq {D : ℕ} (hD : 1 ≤ D) : Fintype.card (AltType D) ≤ D ^ 2 := by
  rw [card_altType, Nat.choose_two_right]
  have h1 : D * (D - 1) ≤ 2 * (D ^ 2 - 1) := by
    cases D with
    | zero => omega
    | succ m =>
      have : (m + 1) ^ 2 - 1 = m * m + 2 * m := by
        have : (m + 1) ^ 2 = m * m + 2 * m + 1 := by rw [sq]; nlinarith
        omega
      rw [this, Nat.add_sub_cancel]
      nlinarith
  have h2 : D * (D - 1) / 2 ≤ D ^ 2 - 1 := Nat.div_le_of_le_mul h1
  have hsq : 1 ≤ D ^ 2 := one_le_pow₀ hD
  omega

/-- An adjacency-list representation `adj : Fin n → List (Fin n)` of a simple graph
`G : SimpleGraph (Fin n)` (`main.tex:524`). -/
def IsAdjList {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → List (Fin n)) : Prop :=
  (∀ u, (adj u).Nodup) ∧ ∀ u v, v ∈ adj u ↔ G.Adj u v

/-- The canonical adjacency list of a decidable graph on `Fin n`. -/
def adjListOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fin n → List (Fin n) :=
  fun u ↦ (List.finRange n).filter fun v ↦ decide (G.Adj u v)

/-- `adjListOfGraph G` is a valid adjacency-list representation of `G`. -/
theorem isAdjList_adjListOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsAdjList G (adjListOfGraph G) := by
  refine ⟨fun u ↦ (List.nodup_finRange n).filter _, fun u v ↦ ?_⟩
  simp [adjListOfGraph]

/-- In any valid adjacency list of `G`, `(adj u).length = G.degree u`. -/
theorem IsAdjList.length_eq_degree {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hadj : IsAdjList G adj) (u : Fin n) :
    (adj u).length = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree u, ← List.toFinset_card_of_nodup (hadj.1 u)]
  congr 1
  ext v
  simp [hadj.2 u v]

/-- In any valid adjacency list of `G`, the sum of list lengths equals `2 * |E(G)|`. -/
theorem IsAdjList.sum_length_eq_two_mul_card_edges {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {adj : Fin n → List (Fin n)} (hadj : IsAdjList G adj) :
    (∑ u : Fin n, (adj u).length) = 2 * G.edgeFinset.card := by
  simp_rw [hadj.length_eq_degree]
  exact G.sum_degrees_eq_twice_card_edges

end AltTypesAndAdjList

end Papers.arxiv_2401_13839
