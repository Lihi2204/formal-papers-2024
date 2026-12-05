module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
public import Papers.arxiv_2412_18595.OnePlanarDefs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TauCeti.Topology.ConnectedComponents

import PaperLib.Topology.Path.Arc

/-!
# Planarizations $G^\times$, Cells, the $4n - 8$ Bound, and Optimal $1$-Planar Graphs

This module formalizes the planarization $G^\times$ of a $1$-plane drawing, cells (crossed and
uncrossed), the sharp $4n - 8$ edge bound for $1$-planar graphs, and the extremal and connectivity
structure of optimal $1$-planar graphs for `arXiv:2412.18595v1` (*The basis number of 1-planar
graphs*, Section 4.1) under standard Lean axioms:

* **Planarization $G^\times$ and radial subgraph**: `planarizationGraph`,
  `radialPlanarizationGraph`, degree-$4$ dummy vertices
  (`ncard_neighborSet_planarizationGraph_inr`), edge counts
  (`IsOnePlaneDrawing.ncard_edgeSet_planarizationGraph`), and the genuine topological planar
  drawing `(planarizationVertex, planarizationArc)` preserving `planarDrawingSet`
  (`IsOnePlaneDrawing.isPlanarDrawing_planarization`,
  `IsOnePlaneDrawing.planarDrawingSet_planarization`).
* **Cells and local crossing sectors**: `Cell`, `cellSet`, `cellIncidentCrossings`,
  `IsUncrossedCell`, `IsCrossedCell`, `isUncrossedCell_iff_not_isCrossedCell`, local transverse
  crossing charts (`LocalCrossingChart`, `IsOnePlaneDrawing.exists_localCrossingChart`),
  `exists_isCrossedCell_of_crossing`, and `ncard_cells_incident_to_crossing_le_four`.
* **Sharp $4n - 8$ bound and optimal $1$-planar graphs**:
  `IsOnePlaneDrawing.ncard_crossingPairs_add_two_le_card`,
  `IsOnePlanar.ncard_edgeSet_add_eight_le_four_mul_card`, `IsOptimalOnePlanar`, tightness equations
  (`ncard_crossingPairs_add_two`, `ncard_edgeSet_skeleton_add_four`,
  `ncard_edgeSet_planarizationGraph_tight`, `seven_le_card`), and $2$-vertex-connectivity of both
  $G$ and $G^\times$ (`IsOptimalOnePlanar.isVertexConnected_two`,
  `IsOptimalOnePlanar.isVertexConnected_two_planarization`).

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 4.1
L733–734, L831–834).
-/

@[expose] public section

namespace Papers.arxiv_2412_18595

open Complex Function Metric Set SimpleGraph Topology
open scoped unitInterval

/-! ### 1. Planarization Graph $G^\times$ and Radial Bipartite Subgraph -/

section PlanarizationGraph

variable {V : Type*}

/-- Finite instance on `Crossing G ν γ` when `V` is finite. -/
instance instFiniteCrossing [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    Finite (Crossing G ν γ) :=
  Subtype.finite

/-- The **planarization** $G^\times$ of `(G, ν, γ)`: obtained by keeping all uncrossed edges
(`skeleton G ν γ`) on `Sum.inl V` and replacing each crossing `x : Crossing G ν γ` with a dummy
vertex `Sum.inr x` adjacent to the four endpoints `crossingEndpoints x.1`. -/
def planarizationGraph (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    SimpleGraph (V ⊕ Crossing G ν γ) where
  Adj
    | Sum.inl u, Sum.inl v => (skeleton G ν γ).Adj u v
    | Sum.inl u, Sum.inr x => u ∈ crossingEndpoints x.1
    | Sum.inr x, Sum.inl u => u ∈ crossingEndpoints x.1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (u | x) (v | y) h; exacts [h.symm, h, h, h]⟩
  loopless := ⟨by rintro (u | x) h; exacts [(skeleton G ν γ).loopless.irrefl u h, h]⟩

@[simp, grind =]
theorem planarizationGraph_adj_inl_inl {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {u v : V} :
    (planarizationGraph G ν γ).Adj (Sum.inl u) (Sum.inl v) ↔ (skeleton G ν γ).Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem planarizationGraph_adj_inl_inr {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {u : V} {x : Crossing G ν γ} :
    (planarizationGraph G ν γ).Adj (Sum.inl u) (Sum.inr x) ↔ u ∈ crossingEndpoints x.1 :=
  Iff.rfl

@[simp, grind =]
theorem planarizationGraph_adj_inr_inl {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {x : Crossing G ν γ} {u : V} :
    (planarizationGraph G ν γ).Adj (Sum.inr x) (Sum.inl u) ↔ u ∈ crossingEndpoints x.1 :=
  Iff.rfl

@[simp]
theorem planarizationGraph_adj_inr_inr {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {x y : Crossing G ν γ} :
    ¬ (planarizationGraph G ν γ).Adj (Sum.inr x) (Sum.inr y) :=
  id

/-- The **radial bipartite spanning subgraph** of $G^\times$, keeping only the edges between
original vertices `Sum.inl u` and dummy crossing vertices `Sum.inr x`. -/
def radialPlanarizationGraph (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    SimpleGraph (V ⊕ Crossing G ν γ) where
  Adj
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl u, Sum.inr x => u ∈ crossingEndpoints x.1
    | Sum.inr x, Sum.inl u => u ∈ crossingEndpoints x.1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (u | x) (v | y) h <;> exact h⟩
  loopless := ⟨by rintro (u | x) h <;> exact h⟩

@[simp]
theorem radialPlanarizationGraph_adj_inl_inl {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {u v : V} :
    ¬ (radialPlanarizationGraph G ν γ).Adj (Sum.inl u) (Sum.inl v) :=
  id

@[simp, grind =]
theorem radialPlanarizationGraph_adj_inl_inr {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {u : V} {x : Crossing G ν γ} :
    (radialPlanarizationGraph G ν γ).Adj (Sum.inl u) (Sum.inr x) ↔ u ∈ crossingEndpoints x.1 :=
  Iff.rfl

@[simp, grind =]
theorem radialPlanarizationGraph_adj_inr_inl {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {x : Crossing G ν γ} {u : V} :
    (radialPlanarizationGraph G ν γ).Adj (Sum.inr x) (Sum.inl u) ↔ u ∈ crossingEndpoints x.1 :=
  Iff.rfl

@[simp]
theorem radialPlanarizationGraph_adj_inr_inr {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {x y : Crossing G ν γ} :
    ¬ (radialPlanarizationGraph G ν γ).Adj (Sum.inr x) (Sum.inr y) :=
  id

/-- `radialPlanarizationGraph G ν γ` is a spanning subgraph of `planarizationGraph G ν γ`. -/
theorem radialPlanarizationGraph_le {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    radialPlanarizationGraph G ν γ ≤ planarizationGraph G ν γ := by
  rintro (u | x) (v | y) h; exacts [h.elim, h, h, h.elim]

/-- `radialPlanarizationGraph G ν γ` is bipartite across `Sum.inl` and `Sum.inr`, hence
triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_radialPlanarizationGraph {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    (radialPlanarizationGraph G ν γ).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs.2
  have h1 := hs.1 (hs_eq ▸ by simp) (hs_eq ▸ by simp) hab
  have h2 := hs.1 (hs_eq ▸ by simp) (hs_eq ▸ by simp) hac
  have h3 := hs.1 (hs_eq ▸ by simp) (hs_eq ▸ by simp) hbc
  rcases a with _ | _ <;> rcases b with _ | _ <;> rcases c with _ | _ <;> simp at h1 h2 h3

/-- The neighbor set in $G^\times$ of a dummy vertex `Sum.inr x` is `Sum.inl '' crossingEndpoints`.
-/
theorem neighborSet_planarizationGraph_inr {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (x : Crossing G ν γ) :
    (planarizationGraph G ν γ).neighborSet (Sum.inr x) = Sum.inl '' crossingEndpoints x.1 := by
  ext (u | y) <;> simp [neighborSet]

/-- Every dummy vertex `Sum.inr x` in $G^\times$ has degree $4$ in any good drawing. -/
theorem ncard_neighborSet_planarizationGraph_inr {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ)
    (x : Crossing G ν γ) :
    ((planarizationGraph G ν γ).neighborSet (Sum.inr x)).ncard = 4 := by
  rw [neighborSet_planarizationGraph_inr, Set.ncard_image_of_injective _ Sum.inl_injective]
  exact ncard_crossingEndpoints_eq_four hD x.2

/-- Edge count of `radialPlanarizationGraph`: `4 * |crossingPairs|`. -/
theorem ncard_edgeSet_radialPlanarizationGraph [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ) :
    (radialPlanarizationGraph G ν γ).edgeSet.ncard = 4 * (crossingPairs G ν γ).ncard := by
  classical
  let R := radialPlanarizationGraph G ν γ
  let eqv4 : ∀ x : Crossing G ν γ, ↥(crossingEndpoints x.1) ≃ Fin 4 := fun x ↦
    Finite.equivFinOfCardEq
      ((Nat.card_coe_set_eq _).trans (ncard_crossingEndpoints_eq_four hD x.2))
  let Φ : Crossing G ν γ × Fin 4 → R.edgeSet := fun ⟨x, i⟩ ↦
    ⟨s(Sum.inl ((eqv4 x).symm i).1, Sum.inr x), ((eqv4 x).symm i).2⟩
  have hΦ_bij : Bijective Φ := by
    refine ⟨fun ⟨x₁, i₁⟩ ⟨x₂, i₂⟩ hEq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hval := congrArg Subtype.val hEq
      change s(Sum.inl ((eqv4 x₁).symm i₁).1, Sum.inr x₁) =
        s(Sum.inl ((eqv4 x₂).symm i₂).1, Sum.inr x₂) at hval
      rcases Sym2.eq_iff.mp hval with ⟨hu, hx⟩ | ⟨hbad, _⟩
      · cases Sum.inr.inj hx
        exact Prod.ext rfl ((eqv4 x₁).symm.injective (Subtype.ext (Sum.inl.inj hu)))
      · exact (Sum.inl_ne_inr hbad).elim
    · induction e using Sym2.ind with | _ p q =>
      rcases p with u | x <;> rcases q with v | y
      · exact he.elim
      · exact ⟨(y, eqv4 y ⟨u, he⟩), Subtype.ext (by simp [Φ])⟩
      · exact ⟨(x, eqv4 x ⟨v, he⟩), Subtype.ext (by simp [Φ, Sym2.eq_swap])⟩
      · exact he.elim
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  have hcard := (Nat.card_congr (Equiv.ofBijective Φ hΦ_bij)).symm
  rwa [Nat.card_prod, Nat.card_fin, mul_comm] at hcard

/-- Edge-count decomposition of `planarizationGraph`:
`|E(G^×)| = |E(sk(G))| + 4 * |crossingPairs|`. -/
theorem ncard_edgeSet_planarizationGraph_eq_skeleton [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ) :
    (planarizationGraph G ν γ).edgeSet.ncard =
      (skeleton G ν γ).edgeSet.ncard + 4 * (crossingPairs G ν γ).ncard := by
  let Esk : Set (Sym2 (V ⊕ Crossing G ν γ)) := Sym2.map Sum.inl '' (skeleton G ν γ).edgeSet
  let Erad : Set (Sym2 (V ⊕ Crossing G ν γ)) := (radialPlanarizationGraph G ν γ).edgeSet
  have hunion : Esk ∪ Erad = (planarizationGraph G ν γ).edgeSet := by
    ext e
    induction e using Sym2.ind with | _ p q =>
    rcases p with u | x <;> rcases q with v | y
    · simp only [mem_union, Esk, Erad, mem_image, mem_edgeSet, radialPlanarizationGraph_adj_inl_inl,
        or_false, planarizationGraph_adj_inl_inl]
      refine ⟨?_, fun h ↦ ⟨s(u, v), h, rfl⟩⟩
      rintro ⟨e₀, he₀, hEq⟩
      induction e₀ using Sym2.ind with | _ a b =>
      have hab : s(a, b) = s(u, v) := Sym2.map.injective Sum.inl_injective hEq
      rw [← mem_edgeSet, ← hab]
      exact he₀
    · simp only [mem_union, Esk, Erad, mem_image, mem_edgeSet, radialPlanarizationGraph_adj_inl_inr,
        planarizationGraph_adj_inl_inr]
      refine ⟨fun h ↦ h.elim ?_ id, Or.inr⟩
      rintro ⟨e₀, _, hEq⟩
      induction e₀ using Sym2.ind with | _ a b =>
      rcases Sym2.eq_iff.mp hEq with ⟨_, hb⟩ | ⟨ha, _⟩ <;> exact (Sum.inl_ne_inr ‹_›).elim
    · simp only [mem_union, Esk, Erad, mem_image, mem_edgeSet, radialPlanarizationGraph_adj_inr_inl,
        planarizationGraph_adj_inr_inl]
      refine ⟨fun h ↦ h.elim ?_ id, Or.inr⟩
      rintro ⟨e₀, _, hEq⟩
      induction e₀ using Sym2.ind with | _ a b =>
      rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨_, hb⟩ <;> exact (Sum.inl_ne_inr ‹_›).elim
    · simp only [mem_union, Esk, Erad, mem_image, mem_edgeSet, radialPlanarizationGraph_adj_inr_inr,
        planarizationGraph_adj_inr_inr, or_false, iff_false]
      rintro ⟨e₀, _, hEq⟩
      induction e₀ using Sym2.ind with | _ a b =>
      rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact Sum.inl_ne_inr ha
  have hdisj : Disjoint Esk Erad := by
    refine Set.disjoint_left.mpr fun e h1 h2 ↦ ?_
    obtain ⟨e₀, _, rfl⟩ := h1
    induction e₀ using Sym2.ind with | _ a b => exact h2
  rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    ncard_edgeSet_radialPlanarizationGraph hD]

/-- Edge count of `planarizationGraph` in a finite $1$-plane drawing:
`|E(G^×)| = |E(G)| + 2 * |crossingPairs|`. -/
theorem IsOnePlaneDrawing.ncard_edgeSet_planarizationGraph [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsOnePlaneDrawing G ν γ) :
    (planarizationGraph G ν γ).edgeSet.ncard =
      G.edgeSet.ncard + 2 * (crossingPairs G ν γ).ncard := by
  have h1 := ncard_edgeSet_planarizationGraph_eq_skeleton hD.isGoodDrawing
  have h2 := hD.ncard_edgeSet_eq_skeleton_add_two_mul
  omega

end PlanarizationGraph

/-! ### 2. Topological Planar Drawing of $G^\times$ Preserving the Drawing Trace -/

section PlanarizationDrawing

variable {V : Type*}

/-- Vertex placement of $G^\times$ in `ℂ`, sending original vertices `Sum.inl v` to `ν v` and dummy
crossing vertices `Sum.inr x` to `crossingPoint hD x`. -/
noncomputable def planarizationVertex {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    V ⊕ Crossing G ν γ → ℂ :=
  Sum.elim ν (crossingPoint hD)

@[simp, grind =]
theorem planarizationVertex_inl {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (u : V) : planarizationVertex hD (Sum.inl u) = ν u :=
  rfl

@[simp, grind =]
theorem planarizationVertex_inr {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) : planarizationVertex hD (Sum.inr x) = crossingPoint hD x :=
  rfl

/-- `planarizationVertex hD` is injective on `V ⊕ Crossing G ν γ`. -/
theorem planarizationVertex_injective {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    Injective (planarizationVertex hD) := by
  rintro (u | x) (v | y) hEq
  · exact congrArg Sum.inl (hD.isGoodDrawing.injective_vertex hEq)
  · exact (crossingPoint_ne_vertex hD y u hEq.symm).elim
  · exact (crossingPoint_ne_vertex hD x v hEq).elim
  · exact congrArg Sum.inr (crossingPoint_injective hD hEq)

private lemma crossing_edge_unique_pair' {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {x y : Crossing G ν γ} {e : Sym2 V} (hex : e ∈ x.1) (hey : e ∈ y.1) : x = y := by
  obtain ⟨e₁, hx_eq⟩ := Sym2.mem_iff_exists.mp hex
  obtain ⟨e₂, hy_eq⟩ := Sym2.mem_iff_exists.mp hey
  have hc : IsCrossedEdge G ν γ e := ⟨e₁, hx_eq ▸ x.2⟩
  obtain ⟨z₁, hz₁, -⟩ := hD.existsUnique_crossingPoint x.2
  obtain ⟨z₂, hz₂, -⟩ := hD.existsUnique_crossingPoint y.2
  have hq₁ := (hD.existsUnique_partner_and_point hc).choose_spec.2 (e₁, z₁)
    ⟨hx_eq ▸ x.2, fun a b c d hab hcd he₁ he₂ ↦ by
      change z₁ ∈ (γ hab '' Ioo (0 : I) 1) ∩ (γ hcd '' Ioo (0 : I) 1)
      exact hz₁ hab hcd (by rw [hx_eq, he₁]; exact congrArg (s(s(a, b), ·)) he₂)⟩
  have hq₂ := (hD.existsUnique_partner_and_point hc).choose_spec.2 (e₂, z₂)
    ⟨hy_eq ▸ y.2, fun a b c d hab hcd he₁ he₂ ↦ by
      change z₂ ∈ (γ hab '' Ioo (0 : I) 1) ∩ (γ hcd '' Ioo (0 : I) 1)
      exact hz₂ hab hcd (by rw [hy_eq, he₁]; exact congrArg (s(s(a, b), ·)) he₂)⟩
  have he₁₂ : e₁ = e₂ := congrArg Prod.fst (hq₁.trans hq₂.symm)
  exact Subtype.ext (by rw [hx_eq, hy_eq, he₁₂])

/-- For every endpoint `u ∈ crossingEndpoints x.1` in a good drawing, there is a unique opposite
endpoint `v` such that `s(u, v) ∈ x.1`. -/
theorem existsUnique_crossing_partner_vertex {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ)
    (x : Crossing G ν γ) {u : V} (hu : u ∈ crossingEndpoints x.1) :
    ∃! v : V, G.Adj u v ∧ s(u, v) ∈ x.1 := by
  obtain ⟨e, hex, hue⟩ := hu
  obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hue
  obtain ⟨e', hx_eq⟩ := Sym2.mem_iff_exists.mp hex
  have huv : G.Adj u v := by
    obtain ⟨a, b, c, d, hab, hcd, hp, -, -⟩ := x.2
    rcases Sym2.eq_iff.mp (hx_eq.symm.trans hp) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [← mem_edgeSet, h1]; exact hab
    · rw [← mem_edgeSet, h1]; exact hcd
  refine ⟨v, ⟨huv, hex⟩, fun w ⟨huw, hew⟩ ↦ ?_⟩
  have hsame : s(u, w) = s(u, v) := by
    by_contra hne
    have hx_pair : G.EdgePairCrosses ν γ s(s(u, v), e') := hx_eq ▸ x.2
    rcases Sym2.mem_iff.mp (hx_eq ▸ hew : s(u, w) ∈ s(s(u, v), e')) with h1 | h2
    · exact hne h1
    · exact hD.disjoint_of_edgePairCrosses hx_pair u
        ⟨Sym2.mem_mk_left u v, h2 ▸ Sym2.mem_mk_left u w⟩
  rcases Sym2.eq_iff.mp hsame with ⟨_, rfl⟩ | ⟨_, hwu⟩
  · rfl
  · exact (huw.ne hwu.symm).elim

/-- Every crossed edge `s(u, v) ∈ x.1` passes through `crossingPoint hD x` at an interior parameter
`t ∈ Ioo (0 : I) 1`. -/
theorem IsOnePlaneDrawing.exists_crossing_param {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) {u v : V} (huv : G.Adj u v) (hmem : s(u, v) ∈ x.1) :
    ∃ t : I, t ∈ Ioo (0 : I) 1 ∧ γ huv t = crossingPoint hD x := by
  obtain ⟨e', hx_eq⟩ := Sym2.mem_iff_exists.mp hmem
  have he' : e' ∈ G.edgeSet := by
    obtain ⟨a, b, c, d, hab, hcd, hp, -, -⟩ := x.2
    rcases Sym2.eq_iff.mp (hx_eq.symm.trans hp) with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2 ▸ hcd
    · exact h2 ▸ hab
  induction e' using Sym2.ind with | _ u' v' =>
  exact (crossingPoint_mem_inter hD x huv he' hx_eq).1

private lemma subpath_zero_range {a b : ℂ} (p : _root_.Path a b) (t : I) :
    range (p.subpath 0 t) = p '' Icc (0 : I) t := by
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  ext z
  simp only [mem_range, _root_.Path.coe_subpath, comp_apply, mem_image, mem_Icc]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨Icc.convexComb 0 t s, ⟨unitInterval.nonneg _, ?_⟩, rfl⟩
    change (Icc.convexComb (0 : I) t s : ℝ) ≤ (t : ℝ)
    simp only [Icc.coe_convexComb, h0]
    nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]
  · rintro ⟨r, ⟨_, hrt⟩, rfl⟩
    by_cases ht0 : (t : ℝ) = 0
    · have hr_le : (r : ℝ) ≤ 0 := le_trans hrt (le_of_eq ht0)
      have hr0 : r = 0 := Subtype.ext (le_antisymm hr_le r.2.1)
      have ht0' : t = 0 := Subtype.ext ht0
      subst hr0 ht0'
      exact ⟨0, by simp⟩
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      let s : I := ⟨(r : ℝ) / (t : ℝ), div_nonneg r.2.1 ht_pos.le,
        (div_le_one ht_pos).mpr hrt⟩
      refine ⟨s, congrArg p (Subtype.ext ?_)⟩
      simp only [Icc.coe_convexComb, h0, s]
      have hdiv := div_mul_cancel₀ (r : ℝ) ht0
      linarith

private lemma subpath_zero_image_Ioo {a b : ℂ} {p : _root_.Path a b} (hp : Injective p)
    {t : I} (ht : t ∈ Ioo (0 : I) 1) :
    p.subpath 0 t '' Ioo (0 : I) 1 = p '' Ioo (0 : I) t := by
  have hinj : Injective (p.subpath 0 t) :=
    (p.injective_subpath_iff hp 0 t).mpr ht.1.ne
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hinj, subpath_zero_range]
  ext z
  simp only [mem_sdiff, mem_image, mem_Icc, mem_insert_iff, mem_singleton_iff, mem_Ioo]
  constructor
  · rintro ⟨⟨r, ⟨hr0, hrt⟩, rfl⟩, hne⟩
    push Not at hne
    exact ⟨r, ⟨lt_of_le_of_ne hr0 (fun h ↦ hne.1 (congrArg p h.symm)),
      lt_of_le_of_ne hrt (fun h ↦ hne.2 (congrArg p h))⟩, rfl⟩
  · rintro ⟨r, ⟨hr0, hrt⟩, rfl⟩
    exact ⟨⟨r, ⟨hr0.le, hrt.le⟩, rfl⟩,
      fun hm ↦ hm.elim (fun h ↦ hr0.ne' (hp h)) (fun h ↦ hrt.ne (hp h))⟩

/-- Half-arc of a crossed edge from endpoint `ν u` (`u ∈ crossingEndpoints x.1`) to
`crossingPoint hD x`. -/
noncomputable def crossingHalfArc {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (u : V) (x : Crossing G ν γ) (hu : u ∈ crossingEndpoints x.1) :
    _root_.Path (ν u) (crossingPoint hD x) :=
  let hv := (existsUnique_crossing_partner_vertex hD.isGoodDrawing x hu).choose_spec.1
  let hparam := hD.exists_crossing_param x hv.1 hv.2
  ((γ hv.1).subpath 0 hparam.choose).cast (by simp) hparam.choose_spec.2.symm

/-- Definitional expansion of `crossingHalfArc`. -/
theorem crossingHalfArc_def {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (u : V) (x : Crossing G ν γ) (hu : u ∈ crossingEndpoints x.1) :
    crossingHalfArc hD u x hu =
      let hv := (existsUnique_crossing_partner_vertex hD.isGoodDrawing x hu).choose_spec.1
      let hparam := hD.exists_crossing_param x hv.1 hv.2
      ((γ hv.1).subpath 0 hparam.choose).cast (by simp) hparam.choose_spec.2.symm := rfl

private lemma crossingHalfArc_spec {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {u : V} {x : Crossing G ν γ} (hu : u ∈ crossingEndpoints x.1) :
    ∃ (v : V) (huv : G.Adj u v) (t : I),
      s(u, v) ∈ x.1 ∧ t ∈ Ioo (0 : I) 1 ∧ γ huv t = crossingPoint hD x ∧
      Injective (crossingHalfArc hD u x hu) ∧
      range (crossingHalfArc hD u x hu) = γ huv '' Icc (0 : I) t ∧
      crossingHalfArc hD u x hu '' Ioo (0 : I) 1 = γ huv '' Ioo (0 : I) t := by
  let v := (existsUnique_crossing_partner_vertex hD.isGoodDrawing x hu).choose
  let hv := (existsUnique_crossing_partner_vertex hD.isGoodDrawing x hu).choose_spec.1
  let hparam := hD.exists_crossing_param x hv.1 hv.2
  let t := hparam.choose
  have ht : t ∈ Ioo (0 : I) 1 := hparam.choose_spec.1
  have hγt : γ hv.1 t = crossingPoint hD x := hparam.choose_spec.2
  have hinj_sub : Injective ((γ hv.1).subpath 0 t) :=
    ((γ hv.1).injective_subpath_iff (hD.isGoodDrawing.injective_arc hv.1) 0 t).mpr ht.1.ne
  refine ⟨v, hv.1, t, hv.2, ht, hγt, ?_, ?_, ?_⟩
  · dsimp only [crossingHalfArc]
    exact (_root_.Path.injective_cast_iff _ _ _).mpr hinj_sub
  · exact subpath_zero_range (γ hv.1) t
  · exact subpath_zero_image_Ioo (hD.isGoodDrawing.injective_arc hv.1) ht

/-- Edge-arc assignment for `planarizationGraph G ν γ`, reusing `γ` on skeleton edges and splitting
each crossed edge at `crossingPoint hD x` via `Path.subpath`. -/
noncomputable def planarizationArc {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    ∀ ⦃p q : V ⊕ Crossing G ν γ⦄, (planarizationGraph G ν γ).Adj p q →
      _root_.Path (planarizationVertex hD p) (planarizationVertex hD q)
  | Sum.inl _, Sum.inl _, h => γ h.1
  | Sum.inl u, Sum.inr x, h => crossingHalfArc hD u x h
  | Sum.inr x, Sum.inl u, h => (crossingHalfArc hD u x h).symm
  | Sum.inr _, Sum.inr _, h => h.elim

@[simp]
theorem planarizationArc_inl_inl {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {u v : V} (h : (planarizationGraph G ν γ).Adj (Sum.inl u) (Sum.inl v)) :
    planarizationArc hD h = γ h.1 :=
  rfl

private lemma crossingPoint_notMem_skeleton_image_Ioo {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {u v : V} (hsk : (skeleton G ν γ).Adj u v) (y : Crossing G ν γ) :
    crossingPoint hD y ∉ γ hsk.1 '' Ioo (0 : I) 1 := by
  intro hz
  obtain ⟨a, b, c, d, hab, hcd, hy_eq, _, _⟩ := y.2
  have hz_y := crossingPoint_mem_inter hD y hab hcd hy_eq
  have hne : s(u, v) ≠ s(a, b) := fun hEq ↦ hsk.2 ⟨s(c, d), hEq ▸ hy_eq ▸ y.2⟩
  exact hsk.2 ⟨s(a, b), u, v, a, b, hsk.1, hab, rfl, hne, ⟨crossingPoint hD y, hz, hz_y.1⟩⟩

private lemma crossingPoint_notMem_halfArc_Ioo {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {u v : V} (huv : G.Adj u v) {x : Crossing G ν γ} (hmem : s(u, v) ∈ x.1)
    {t : I} (ht : t ∈ Ioo (0 : I) 1) (hγt : γ huv t = crossingPoint hD x)
    (y : Crossing G ν γ) :
    crossingPoint hD y ∉ γ huv '' Ioo (0 : I) t := by
  rintro ⟨s, hs, hs_eq⟩
  by_cases hyx : y = x
  · subst hyx
    exact hs.2.ne (hD.isGoodDrawing.injective_arc huv (hs_eq.trans hγt.symm))
  · obtain ⟨a, b, c, d, hab, hcd, hy_eq, hne_cd, _⟩ := y.2
    have hz_y := hs_eq ▸ crossingPoint_mem_inter hD y hab hcd hy_eq
    have hne1 : s(u, v) ≠ s(a, b) := fun hEq ↦
      hyx (crossing_edge_unique_pair' hD hmem (hEq ▸ hy_eq ▸ Sym2.mem_mk_left _ _)).symm
    have hne2 : s(u, v) ≠ s(c, d) := fun hEq ↦
      hyx (crossing_edge_unique_pair' hD hmem (hEq ▸ hy_eq ▸ Sym2.mem_mk_right _ _)).symm
    exact Set.eq_empty_iff_forall_notMem.mp
      (hD.isSimpleDrawing.2.2 huv hab hcd hne1 hne2 hne_cd) (γ huv s)
      ⟨⟨⟨s, ⟨hs.1, hs.2.trans ht.2⟩, rfl⟩, hz_y.1⟩, hz_y.2⟩

private lemma disjoint_halfArc_Ioo {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {u₁ : V} {x₁ : Crossing G ν γ} (h₁ : u₁ ∈ crossingEndpoints x₁.1)
    {u₂ : V} {x₂ : Crossing G ν γ} (h₂ : u₂ ∈ crossingEndpoints x₂.1)
    (hne : ¬ (u₁ = u₂ ∧ x₁ = x₂)) :
    Disjoint (crossingHalfArc hD u₁ x₁ h₁ '' Ioo (0 : I) 1)
      (crossingHalfArc hD u₂ x₂ h₂ '' Ioo (0 : I) 1) := by
  obtain ⟨v₁, huv₁, t₁, hm₁, ht₁, hγt₁, -, -, hioo₁⟩ := crossingHalfArc_spec hD h₁
  obtain ⟨v₂, huv₂, t₂, hm₂, ht₂, hγt₂, -, -, hioo₂⟩ := crossingHalfArc_spec hD h₂
  rw [hioo₁, hioo₂]
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  by_cases heq_e : s(u₁, v₁) = s(u₂, v₂)
  · have hx_eq : x₁ = x₂ := crossing_edge_unique_pair' hD hm₁ (heq_e ▸ hm₂)
    subst hx_eq
    have hu_ne : u₁ ≠ u₂ := fun hu ↦ hne ⟨hu, rfl⟩
    rcases Sym2.eq_iff.mp heq_e with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact hu_ne rfl
    · have hsub₁ : γ huv₁ '' Ioo (0 : I) t₁ ⊆ γ huv₁ '' Iio t₁ := image_mono fun _ hs ↦ hs.2
      have hsub₂ : γ huv₂ '' Ioo (0 : I) t₂ ⊆ γ huv₂ '' Iio t₂ := image_mono fun _ hs ↦ hs.2
      have hcomp₂ := _root_.Path.connectedComponentIn_source_eq_image_Iio_of_mem_Ioo
        (hD.isGoodDrawing.injective_arc huv₂) ht₂
      have hrng : range (γ huv₂) = range (γ huv₁) :=
        (hD.isGoodDrawing.range_symm huv₁.symm).symm.trans (by simp)
      have hcomp₁ := _root_.Path.connectedComponentIn_target_eq_image_Ioi_of_mem_Ioo
        (hD.isGoodDrawing.injective_arc huv₁) ht₁
      have heq_comp : γ huv₂ '' Iio t₂ = γ huv₁ '' Ioi t₁ := by
        rw [← hcomp₂, ← hcomp₁, hγt₂, hγt₁, hrng]
      exact Set.disjoint_left.mp
        (_root_.Path.disjoint_image_Iio_image_Ioi (hD.isGoodDrawing.injective_arc huv₁) t₁)
        (hsub₁ hz₁) (heq_comp ▸ hsub₂ hz₂)
  · obtain ⟨s₁, hs₁, rfl⟩ := hz₁
    obtain ⟨s₂, hs₂, hs_eq⟩ := hz₂
    have hs₁_ioo : s₁ ∈ Ioo (0 : I) 1 := ⟨hs₁.1, hs₁.2.trans ht₁.2⟩
    have hs₂_ioo : s₂ ∈ Ioo (0 : I) 1 := ⟨hs₂.1, hs₂.2.trans ht₂.2⟩
    let y : Crossing G ν γ := ⟨s(s(u₁, v₁), s(u₂, v₂)),
      u₁, v₁, u₂, v₂, huv₁, huv₂, rfl, heq_e,
      ⟨γ huv₁ s₁, ⟨s₁, hs₁_ioo, rfl⟩, ⟨s₂, hs₂_ioo, hs_eq⟩⟩⟩
    have hx₁y : x₁ = y := crossing_edge_unique_pair' hD hm₁ (Sym2.mem_mk_left _ _)
    have hpt_eq : crossingPoint hD y = γ huv₁ s₁ :=
      ((hD.existsUnique_crossingPoint y.2).choose_spec.2 (γ huv₁ s₁) fun a b c d hab hcd hp ↦ by
        rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq huv₁ hab h1,
            ← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq huv₂ hcd h2]
          exact ⟨⟨s₁, hs₁_ioo, rfl⟩, ⟨s₂, hs₂_ioo, hs_eq⟩⟩
        · rw [← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq huv₁ hcd h1,
            ← hD.isGoodDrawing.image_Ioo_eq_of_mk_eq huv₂ hab h2, inter_comm]
          exact ⟨⟨s₁, hs₁_ioo, rfl⟩, ⟨s₂, hs₂_ioo, hs_eq⟩⟩).symm
    have hst : γ huv₁ s₁ = γ huv₁ t₁ := by rw [← hpt_eq, ← hx₁y, hγt₁]
    exact hs₁.2.ne (hD.isGoodDrawing.injective_arc huv₁ hst)

private lemma symm_image_Ioo_eq {a b : ℂ} {p : _root_.Path a b} (hp : Injective p) :
    p.symm '' Ioo (0 : I) 1 = p '' Ioo (0 : I) 1 := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo ((_root_.Path.injective_symm_iff p).mpr hp),
    ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hp, _root_.Path.symm_range, pair_comm]

/-- `(planarizationVertex hD, planarizationArc hD)` is a genuine topological planar drawing of
`planarizationGraph G ν γ` in `ℂ`. -/
theorem IsOnePlaneDrawing.isPlanarDrawing_planarization {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    (planarizationGraph G ν γ).IsPlanarDrawing (planarizationVertex hD) (planarizationArc hD) := by
  rw [isPlanarDrawing_iff]
  refine ⟨planarizationVertex_injective hD, ?_, ?_, ?_, ?_⟩
  · rintro (u | x) (v | y) h
    · exact hD.isGoodDrawing.injective_arc h.1
    · exact (crossingHalfArc_spec hD h).choose_spec.choose_spec.choose_spec.2.2.2.1
    · exact (_root_.Path.injective_symm_iff _).mpr
        (crossingHalfArc_spec hD h).choose_spec.choose_spec.choose_spec.2.2.2.1
    · exact h.elim
  · rintro (u | x) (v | y) h
    · exact hD.isGoodDrawing.range_symm h.1
    · exact _root_.Path.symm_range _
    · exact (_root_.Path.symm_range _).symm
    · exact h.elim
  · rintro (u | x) (v | y) h (w | z)
    · exact hD.isGoodDrawing.vertex_notMem_image_Ioo h.1 w
    · exact crossingPoint_notMem_skeleton_image_Ioo hD h z
    · obtain ⟨v', huv', t, _, ht, _, -, -, hioo⟩ := crossingHalfArc_spec hD h
      change ν w ∉ crossingHalfArc hD u y h '' Ioo (0 : I) 1
      rw [hioo]
      rintro ⟨s, hs, hws⟩
      exact hD.isGoodDrawing.vertex_notMem_image_Ioo huv' w ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, hws⟩
    · obtain ⟨v', huv', t, hmem, ht, hγt, -, -, hioo⟩ := crossingHalfArc_spec hD h
      change crossingPoint hD z ∉ crossingHalfArc hD u y h '' Ioo (0 : I) 1
      rw [hioo]
      exact crossingPoint_notMem_halfArc_Ioo hD huv' hmem ht hγt z
    · obtain ⟨v', huv', t, _, ht, _, hinj, -, hioo⟩ := crossingHalfArc_spec hD h
      change ν w ∉ (crossingHalfArc hD v x h).symm '' Ioo (0 : I) 1
      rw [symm_image_Ioo_eq hinj, hioo]
      rintro ⟨s, hs, hws⟩
      exact hD.isGoodDrawing.vertex_notMem_image_Ioo huv' w ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, hws⟩
    · obtain ⟨v', huv', t, hmem, ht, hγt, hinj, -, hioo⟩ := crossingHalfArc_spec hD h
      change crossingPoint hD z ∉ (crossingHalfArc hD v x h).symm '' Ioo (0 : I) 1
      rw [symm_image_Ioo_eq hinj, hioo]
      exact crossingPoint_notMem_halfArc_Ioo hD huv' hmem ht hγt z
    · exact h.elim
    · exact h.elim
  · have hnorm : ∀ {p q : V ⊕ Crossing G ν γ} (h : (planarizationGraph G ν γ).Adj p q),
        (∃ u v : V, ∃ hsk : (skeleton G ν γ).Adj u v,
          s(p, q) = s(Sum.inl u, Sum.inl v) ∧
          planarizationArc hD h '' Ioo (0 : I) 1 = γ hsk.1 '' Ioo (0 : I) 1) ∨
        (∃ (u : V) (x : Crossing G ν γ) (hx : u ∈ crossingEndpoints x.1),
          s(p, q) = s(Sum.inl u, Sum.inr x) ∧
          planarizationArc hD h '' Ioo (0 : I) 1 = crossingHalfArc hD u x hx '' Ioo (0 : I) 1) := by
      rintro (u | x) (v | y) h
      · exact Or.inl ⟨u, v, h, rfl, rfl⟩
      · exact Or.inr ⟨u, y, h, rfl, rfl⟩
      · refine Or.inr ⟨v, x, h, Sym2.eq_swap, ?_⟩
        exact symm_image_Ioo_eq
          (crossingHalfArc_spec hD h).choose_spec.choose_spec.choose_spec.2.2.2.1
      · exact h.elim
    have hdisj_sk_half : ∀ {u₁ v₁ u₂ : V} {x₂ : Crossing G ν γ}
        (hsk : (skeleton G ν γ).Adj u₁ v₁) (hx₂ : u₂ ∈ crossingEndpoints x₂.1),
        Disjoint (γ hsk.1 '' Ioo (0 : I) 1) (crossingHalfArc hD u₂ x₂ hx₂ '' Ioo (0 : I) 1) := by
      intro u₁ v₁ u₂ x₂ hsk hx₂
      obtain ⟨v₂, huv₂, t₂, hm₂, ht₂, -, -, -, hioo₂⟩ := crossingHalfArc_spec hD hx₂
      rw [hioo₂]
      refine Set.disjoint_left.mpr fun z hz₁ ⟨s₂, hs₂, hs_eq⟩ ↦ ?_
      obtain ⟨e', hx_eq⟩ := Sym2.mem_iff_exists.mp hm₂
      have hc₂ : IsCrossedEdge G ν γ s(u₂, v₂) := ⟨e', hx_eq ▸ x₂.2⟩
      have hne_e : s(u₁, v₁) ≠ s(u₂, v₂) := fun hEq ↦ hsk.2 (hEq ▸ hc₂)
      exact hsk.2 ⟨s(u₂, v₂), u₁, v₁, u₂, v₂, hsk.1, huv₂, rfl, hne_e,
        ⟨z, hz₁, ⟨s₂, ⟨hs₂.1, hs₂.2.trans ht₂.2⟩, hs_eq⟩⟩⟩
    intro p₁ q₁ p₂ q₂ h₁ h₂ hne
    rcases hnorm h₁ with ⟨u₁, v₁, hsk₁, he₁, hi₁⟩ | ⟨u₁, x₁, hx₁, he₁, hi₁⟩ <;>
      rcases hnorm h₂ with ⟨u₂, v₂, hsk₂, he₂, hi₂⟩ | ⟨u₂, x₂, hx₂, he₂, hi₂⟩
    · rw [hi₁, hi₂]
      refine hD.isPlanarDrawing_skeleton.disjoint_image_Ioo hsk₁ hsk₂ fun hEq ↦ hne ?_
      rw [he₁, he₂]
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · rw [hi₁, hi₂]; exact hdisj_sk_half hsk₁ hx₂
    · rw [hi₁, hi₂]; exact (hdisj_sk_half hsk₂ hx₁).symm
    · rw [hi₁, hi₂]
      exact disjoint_halfArc_Ioo hD hx₁ hx₂ fun ⟨hu, hx⟩ ↦
        hne (by subst hu hx; exact he₁.trans he₂.symm)

/-- The planarization `planarizationGraph G ν γ` of any $1$-plane drawing is topologically
planar. -/
theorem IsOnePlaneDrawing.isTopologicallyPlanar_planarization {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    (planarizationGraph G ν γ).IsTopologicallyPlanar :=
  hD.isPlanarDrawing_planarization.isTopologicallyPlanar

/-- The planar drawing trace of `(planarizationGraph G ν γ, planarizationVertex hD,
planarizationArc hD)` equals `G.planarDrawingSet ν γ`. -/
theorem IsOnePlaneDrawing.planarDrawingSet_planarization {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    (planarizationGraph G ν γ).planarDrawingSet (planarizationVertex hD) (planarizationArc hD) =
      G.planarDrawingSet ν γ := by
  ext z
  simp only [mem_planarDrawingSet_iff]
  constructor
  · rintro (⟨u | x, rfl⟩ | ⟨p, q, hpq, hz⟩)
    · exact Or.inl ⟨u, rfl⟩
    · obtain ⟨a, b, c, d, hab, hcd, hx_eq, -, -⟩ := x.2
      exact Or.inr ⟨a, b, hab,
        image_subset_range _ _ (crossingPoint_mem_inter hD x hab hcd hx_eq).1⟩
    · rcases p with u | x <;> rcases q with v | y
      · exact Or.inr ⟨u, v, hpq.1, hz⟩
      · obtain ⟨v', huv', _, _, _, _, -, hrng, -⟩ := crossingHalfArc_spec hD hpq
        change z ∈ range (crossingHalfArc hD u y hpq) at hz
        rw [hrng] at hz
        exact Or.inr ⟨u, v', huv', image_subset_range _ _ hz⟩
      · obtain ⟨u', hu'v, _, _, _, _, -, hrng, -⟩ := crossingHalfArc_spec hD hpq
        change z ∈ range (crossingHalfArc hD v x hpq).symm at hz
        rw [_root_.Path.symm_range, hrng] at hz
        exact Or.inr ⟨v, u', hu'v, image_subset_range _ _ hz⟩
      · exact hpq.elim
  · rintro (⟨u, rfl⟩ | ⟨u, v, huv, hz⟩)
    · exact Or.inl ⟨Sum.inl u, rfl⟩
    · by_cases hc : IsCrossedEdge G ν γ s(u, v)
      · obtain ⟨e', hp⟩ := hc
        let x : Crossing G ν γ := ⟨s(s(u, v), e'), hp⟩
        by_cases hzx : z = crossingPoint hD x
        · exact Or.inl ⟨Sum.inr x, hzx.symm⟩
        · have hu : u ∈ crossingEndpoints x.1 := ⟨s(u, v), Sym2.mem_mk_left _ _,
            Sym2.mem_mk_left u v⟩
          have hv : v ∈ crossingEndpoints x.1 := ⟨s(u, v), Sym2.mem_mk_left _ _,
            Sym2.mem_mk_right u v⟩
          obtain ⟨v₁, huv₁, t₁, hm₁, ht₁, hγt₁, -, hrng₁, -⟩ := crossingHalfArc_spec hD hu
          obtain ⟨u₂, hv₂, t₂, hm₂, ht₂, hγt₂, -, hrng₂, -⟩ := crossingHalfArc_spec hD hv
          have hv₁_eq : v₁ = v :=
            (existsUnique_crossing_partner_vertex hD.isGoodDrawing x hu).unique ⟨huv₁, hm₁⟩
              ⟨huv, Sym2.mem_mk_left _ _⟩
          subst v₁
          have hu₂_eq : u₂ = u :=
            (existsUnique_crossing_partner_vertex hD.isGoodDrawing x hv).unique ⟨hv₂, hm₂⟩
              ⟨huv.symm, Sym2.eq_swap ▸ Sym2.mem_mk_left _ _⟩
          subst u₂
          have hz_sdiff : z ∈ range (γ huv₁) \ {γ huv₁ t₁} := ⟨hz, fun h ↦ hzx (h.trans hγt₁)⟩
          rw [_root_.Path.range_sdiff_singleton_eq_union
            (hD.isGoodDrawing.injective_arc huv₁) t₁] at hz_sdiff
          rcases hz_sdiff with ⟨s, hs, rfl⟩ | hz_gt
          · refine Or.inr ⟨Sum.inl u, Sum.inr x, hu, ?_⟩
            change γ huv₁ s ∈ range (crossingHalfArc hD u x hu)
            rw [hrng₁]
            exact ⟨s, ⟨unitInterval.nonneg _, le_of_lt hs⟩, rfl⟩
          · have hcomp₁ := _root_.Path.connectedComponentIn_target_eq_image_Ioi_of_mem_Ioo
              (hD.isGoodDrawing.injective_arc huv₁) ht₁
            have hcomp₂ := _root_.Path.connectedComponentIn_source_eq_image_Iio_of_mem_Ioo
              (hD.isGoodDrawing.injective_arc hv₂) ht₂
            have hrng_eq : range (γ hv₂) = range (γ huv₁) := hD.isGoodDrawing.range_symm huv₁
            have heq_img : γ huv₁ '' Ioi t₁ = γ hv₂ '' Iio t₂ := by
              rw [← hcomp₁, ← hcomp₂, hγt₁, hγt₂, hrng_eq]
            rw [heq_img] at hz_gt
            obtain ⟨s, hs, rfl⟩ := hz_gt
            refine Or.inr ⟨Sum.inl v, Sum.inr x, hv, ?_⟩
            change γ hv₂ s ∈ range (crossingHalfArc hD v x hv)
            rw [hrng₂]
            exact ⟨s, ⟨unitInterval.nonneg _, le_of_lt hs⟩, rfl⟩
      · exact Or.inr ⟨Sum.inl u, Sum.inl v, ⟨huv, hc⟩, hz⟩

end PlanarizationDrawing

/-! ### 3. Cells, Uncrossed Cells, Crossed Cells, and Local Crossing Charts -/

section CellsAndLocalCharts

variable {V : Type*}

/-- Type of **cells** of a $1$-plane drawing `hD`: the faces (connected components of the
complement of the drawing trace) of the planarization $G^\times$. -/
abbrev Cell {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    Type :=
  ConnectedComponents
    ↥((planarizationGraph G ν γ).planarDrawingSet (planarizationVertex hD) (planarizationArc hD))ᶜ

/-- Open region in `ℂ` corresponding to a cell `c : Cell hD`. -/
noncomputable abbrev cellSet {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (c : Cell hD) : Set ℂ :=
  SimpleGraph.faceSet
    ((planarizationGraph G ν γ).planarDrawingSet (planarizationVertex hD) (planarizationArc hD)) c

/-- Set of crossings `x : Crossing G ν γ` incident to the boundary of a cell `c : Cell hD`. -/
def cellIncidentCrossings {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (c : Cell hD) : Set (Crossing G ν γ) :=
  {x : Crossing G ν γ | crossingPoint hD x ∈ closure (cellSet hD c)}

@[simp, grind =]
theorem mem_cellIncidentCrossings_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {c : Cell hD} {x : Crossing G ν γ} :
    x ∈ cellIncidentCrossings hD c ↔ crossingPoint hD x ∈ closure (cellSet hD c) :=
  Iff.rfl

/-- Since `crossingPoint hD x` belongs to the drawing trace, membership in `closure (cellSet hD c)`
is equivalent to membership in `frontier (cellSet hD c)`. -/
theorem mem_cellIncidentCrossings_iff_mem_frontier {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {c : Cell hD} {x : Crossing G ν γ} :
    x ∈ cellIncidentCrossings hD c ↔ crossingPoint hD x ∈ frontier (cellSet hD c) := by
  refine ⟨fun hcl ↦ ⟨hcl, fun hint ↦ ?_⟩, fun hfr ↦ hfr.1⟩
  have hmemD : crossingPoint hD x ∈
      (planarizationGraph G ν γ).planarDrawingSet (planarizationVertex hD) (planarizationArc hD) :=
    mem_planarDrawingSet_iff.mpr (Or.inl ⟨Sum.inr x, rfl⟩)
  exact faceSet_subset_compl c (interior_subset hint) hmemD

/-- A cell `c : Cell hD` is **uncrossed** if no crossing lies on its boundary. -/
def IsUncrossedCell {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (c : Cell hD) : Prop :=
  cellIncidentCrossings hD c = ∅

/-- A cell `c : Cell hD` is **crossed** if at least one crossing lies on its boundary. -/
def IsCrossedCell {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (c : Cell hD) : Prop :=
  (cellIncidentCrossings hD c).Nonempty

/-- Dichotomy between uncrossed and crossed cells. -/
theorem isUncrossedCell_iff_not_isCrossedCell {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {c : Cell hD} :
    IsUncrossedCell hD c ↔ ¬ IsCrossedCell hD c :=
  Set.not_nonempty_iff_eq_empty.symm

/-- Complementary dichotomy `IsCrossedCell ↔ ¬ IsUncrossedCell`. -/
theorem isCrossedCell_iff_not_isUncrossedCell {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {c : Cell hD} :
    IsCrossedCell hD c ↔ ¬ IsUncrossedCell hD c :=
  Set.nonempty_iff_ne_empty

/-- Local transverse chart around a crossing `x : Crossing G ν γ` isolated from all other vertices
and edges of `(G, ν, γ)`. -/
structure LocalCrossingChart {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) where
  /-- First endpoint of the first crossing edge `s(u₀, u₂)`. -/
  u₀ : V
  /-- Second endpoint of the first crossing edge `s(u₀, u₂)`. -/
  u₂ : V
  /-- First endpoint of the second crossing edge `s(u₁, u₃)`. -/
  u₁ : V
  /-- Second endpoint of the second crossing edge `s(u₁, u₃)`. -/
  u₃ : V
  adj_02 : G.Adj u₀ u₂
  adj_13 : G.Adj u₁ u₃
  crossing_eq : x.1 = s(s(u₀, u₂), s(u₁, u₃))
  /-- Open neighborhood of `crossingPoint hD x` meeting only the two crossing arcs. -/
  U : Set ℂ
  isOpen_U : IsOpen U
  mem_U : crossingPoint hD x ∈ U
  /-- Local homeomorphism carrying `crossingPoint hD x` to `0` and the two arcs to the axes. -/
  φ : U ≃ₜ Metric.ball (0 : ℂ) 1
  map_crossingPoint : (φ ⟨crossingPoint hD x, mem_U⟩ : ℂ) = 0
  mem_range_02_iff : ∀ z : U, (z : ℂ) ∈ range (γ adj_02) ↔ (φ z : ℂ).im = 0
  mem_range_13_iff : ∀ z : U, (z : ℂ) ∈ range (γ adj_13) ↔ (φ z : ℂ).re = 0
  mem_drawingSet_iff : ∀ z : U,
    (z : ℂ) ∈ (planarizationGraph G ν γ).planarDrawingSet
      (planarizationVertex hD) (planarizationArc hD) ↔
      (φ z : ℂ).im = 0 ∨ (φ z : ℂ).re = 0

/-- Every crossing `x` in a finite $1$-plane drawing admits an isolated `LocalCrossingChart`. -/
theorem IsOnePlaneDrawing.exists_localCrossingChart [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) : Nonempty (LocalCrossingChart hD x) := by
  obtain ⟨u₀, u₂, u₁, u₃, h02, h13, hx_eq, hne, _⟩ := x.2
  have hz_inter := crossingPoint_mem_inter hD x h02 h13 hx_eq
  have hcross : ArcsCrossAt (γ h02) (γ h13) (crossingPoint hD x) :=
    hD.arcsCrossAt h02 h13 hne hz_inter
  let K : Set ℂ := range ν ∪
    ⋃ (a : V) (b : V) (hab : G.Adj a b) (_ : s(a, b) ≠ s(u₀, u₂) ∧ s(a, b) ≠ s(u₁, u₃)),
      range (γ hab)
  have hK_cpt : IsCompact K :=
    (Set.finite_range ν).isCompact.union <|
      isCompact_iUnion fun a ↦ isCompact_iUnion fun b ↦
        isCompact_iUnion fun hab ↦ isCompact_iUnion fun _ ↦ isCompact_range (γ hab).continuous
  have hz_notK : crossingPoint hD x ∉ K := by
    rintro (⟨w, hw⟩ | hm)
    · exact crossingPoint_ne_vertex hD x w hw.symm
    · simp only [mem_iUnion] at hm
      obtain ⟨a, b, hab, ⟨hne1, hne2⟩, hzab⟩ := hm
      have hz_ioo : crossingPoint hD x ∈ γ hab '' Ioo (0 : I) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.isGoodDrawing.injective_arc hab)]
        exact ⟨hzab, fun hm' ↦ hm'.elim (crossingPoint_ne_vertex hD x a)
          (crossingPoint_ne_vertex hD x b)⟩
      exact Set.eq_empty_iff_forall_notMem.mp
        (hD.isSimpleDrawing.2.2 hab h02 h13 hne1 hne2 hne) (crossingPoint hD x)
        ⟨⟨hz_ioo, hz_inter.1⟩, hz_inter.2⟩
  obtain ⟨U, hU_open, hzU, φ, hU_sub, h0, him, hre⟩ :=
    hcross.shrunk hK_cpt.isClosed.isOpen_compl hz_notK
  refine ⟨⟨u₀, u₂, u₁, u₃, h02, h13, hx_eq, U, hU_open, hzU, φ, h0, him, hre, fun z ↦ ?_⟩⟩
  rw [hD.planarDrawingSet_planarization, mem_planarDrawingSet_iff, ← him z, ← hre z]
  refine ⟨?_, fun h ↦ h.elim (fun hz1 ↦ Or.inr ⟨u₀, u₂, h02, hz1⟩)
    (fun hz2 ↦ Or.inr ⟨u₁, u₃, h13, hz2⟩)⟩
  rintro (⟨w, hw⟩ | ⟨a, b, hab, hzab⟩)
  · exact (hU_sub z.2 (Or.inl ⟨w, hw⟩)).elim
  · by_cases he1 : s(a, b) = s(u₀, u₂)
    · left
      rcases Sym2.eq_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hzab
      · rwa [← hD.isGoodDrawing.range_symm h02]
    · by_cases he2 : s(a, b) = s(u₁, u₃)
      · right
        rcases Sym2.eq_iff.mp he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hzab
        · rwa [← hD.isGoodDrawing.range_symm h13]
      · exact (hU_sub z.2 (Or.inr <| mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b,
          mem_iUnion.mpr ⟨hab, mem_iUnion.mpr ⟨⟨he1, he2⟩, hzab⟩⟩⟩⟩)).elim

/-- The `i`-th open quadrant (`i : Fin 4`) of the unit ball `Metric.ball (0 : ℂ) 1`. -/
def crossingBallQuadrant (i : Fin 4) : Set (Metric.ball (0 : ℂ) 1) :=
  match i with
  | 0 => {w | 0 < (w : ℂ).re ∧ 0 < (w : ℂ).im}
  | 1 => {w | (w : ℂ).re < 0 ∧ 0 < (w : ℂ).im}
  | 2 => {w | (w : ℂ).re < 0 ∧ (w : ℂ).im < 0}
  | 3 => {w | 0 < (w : ℂ).re ∧ (w : ℂ).im < 0}

/-- Sample point `(± r / 2, ± r / 2)` inside `crossingBallQuadrant i` for `0 < r < 1`. -/
noncomputable def crossingBallQuadrantSample (i : Fin 4) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Metric.ball (0 : ℂ) 1 :=
  ⟨match i with
    | 0 => ⟨r / 2, r / 2⟩
    | 1 => ⟨-(r / 2), r / 2⟩
    | 2 => ⟨-(r / 2), -(r / 2)⟩
    | 3 => ⟨r / 2, -(r / 2)⟩, by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖(match i with
        | 0 => (⟨r / 2, r / 2⟩ : ℂ)
        | 1 => ⟨-(r / 2), r / 2⟩
        | 2 => ⟨-(r / 2), -(r / 2)⟩
        | 3 => ⟨r / 2, -(r / 2)⟩)‖ ^ 2 = r ^ 2 / 2 := by
      fin_cases i <;> simp [Complex.sq_norm, Complex.normSq_apply] <;> ring
    by_contra! hge
    nlinarith [norm_nonneg (match i with
      | 0 => (⟨r / 2, r / 2⟩ : ℂ)
      | 1 => ⟨-(r / 2), r / 2⟩
      | 2 => ⟨-(r / 2), -(r / 2)⟩
      | 3 => ⟨r / 2, -(r / 2)⟩)]⟩

/-- Every `crossingBallQuadrantSample i r hr0 hr1` belongs to `crossingBallQuadrant i`. -/
theorem crossingBallQuadrantSample_mem (i : Fin 4) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    crossingBallQuadrantSample i r hr0 hr1 ∈ crossingBallQuadrant i := by
  fin_cases i <;> simp [crossingBallQuadrant, crossingBallQuadrantSample] <;> linarith

/-- Squared norm of `crossingBallQuadrantSample i r hr0 hr1`. -/
theorem norm_sq_crossingBallQuadrantSample (i : Fin 4) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ‖(crossingBallQuadrantSample i r hr0 hr1 : ℂ)‖ ^ 2 = r ^ 2 / 2 := by
  fin_cases i <;> simp [crossingBallQuadrantSample, Complex.sq_norm, Complex.normSq_apply] <;> ring

private lemma isPreconnected_crossingBallQuadrant (i : Fin 4) :
    IsPreconnected (crossingBallQuadrant i) := by
  rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
  have hEq : ((↑) '' crossingBallQuadrant i : Set ℂ) =
      Metric.ball (0 : ℂ) 1 ∩
        match i with
        | 0 => {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
        | 1 => {z : ℂ | z.re < 0} ∩ {z : ℂ | 0 < z.im}
        | 2 => {z : ℂ | z.re < 0} ∩ {z : ℂ | z.im < 0}
        | 3 => {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0} := by
    ext z
    fin_cases i <;> simp [crossingBallQuadrant, and_assoc, and_comm]
  rw [hEq]
  refine ((convex_ball (0 : ℂ) 1).inter ?_).isPreconnected
  fin_cases i
  · exact (convex_halfSpace_gt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_gt Complex.imLm.isLinear 0)
  · exact (convex_halfSpace_lt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_gt Complex.imLm.isLinear 0)
  · exact (convex_halfSpace_lt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_lt Complex.imLm.isLinear 0)
  · exact (convex_halfSpace_gt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_lt Complex.imLm.isLinear 0)

/-- The cell of `hD` containing the `i`-th open quadrant (`i : Fin 4`) of a `LocalCrossingChart`
around `x`. -/
noncomputable def LocalCrossingChart.quadrantCell {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (C : LocalCrossingChart hD x) (i : Fin 4) : Cell hD :=
  let w0 := crossingBallQuadrantSample i (1 / 2) (by norm_num) (by norm_num)
  ConnectedComponents.mk ⟨(C.φ.symm w0 : ℂ), by
    intro hmem
    have hw := (C.mem_drawingSet_iff (C.φ.symm w0)).mp hmem
    rw [C.φ.apply_symm_apply] at hw
    have hq := crossingBallQuadrantSample_mem i (r := 1 / 2) (by norm_num) (by norm_num)
    dsimp only [w0] at hw
    fin_cases i <;> simp only [crossingBallQuadrant, mem_ofPred_eq] at hq <;>
      rcases hw with h1 | h2 <;> linarith⟩

/-- Every open quadrant image of `C : LocalCrossingChart hD x` lies inside
`cellSet hD (C.quadrantCell i)`, and `x` is incident to `C.quadrantCell i`. -/
theorem LocalCrossingChart.quadrant_subset_and_incident {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (C : LocalCrossingChart hD x) (i : Fin 4) :
    (Subtype.val ∘ C.φ.symm) '' crossingBallQuadrant i ⊆ cellSet hD (C.quadrantCell i) ∧
      x ∈ cellIncidentCrossings hD (C.quadrantCell i) := by
  let w0 := crossingBallQuadrantSample i (1 / 2) (by norm_num) (by norm_num)
  have hsub_compl : (Subtype.val ∘ C.φ.symm) '' crossingBallQuadrant i ⊆
      ((planarizationGraph G ν γ).planarDrawingSet
        (planarizationVertex hD) (planarizationArc hD))ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ hmem
    have haxes := (C.mem_drawingSet_iff (C.φ.symm w)).mp hmem
    rw [C.φ.apply_symm_apply] at haxes
    fin_cases i <;> simp only [crossingBallQuadrant, mem_ofPred_eq] at hw <;>
      rcases haxes with h1 | h2 <;> linarith
  have hw0_mem : (C.φ.symm w0 : ℂ) ∈ (Subtype.val ∘ C.φ.symm) '' crossingBallQuadrant i :=
    ⟨w0, crossingBallQuadrantSample_mem i (by norm_num) (by norm_num), rfl⟩
  have hpre : IsPreconnected ((Subtype.val ∘ C.φ.symm) '' crossingBallQuadrant i) :=
    (isPreconnected_crossingBallQuadrant i).image _
      (continuous_subtype_val.comp C.φ.symm.continuous).continuousOn
  have hface_eq : cellSet hD (C.quadrantCell i) =
      connectedComponentIn ((planarizationGraph G ν γ).planarDrawingSet
        (planarizationVertex hD) (planarizationArc hD))ᶜ (C.φ.symm w0 : ℂ) :=
    faceSet_mk (hsub_compl hw0_mem)
  have hsub_face : (Subtype.val ∘ C.φ.symm) '' crossingBallQuadrant i ⊆
      cellSet hD (C.quadrantCell i) := by
    rw [hface_eq]
    exact hpre.subset_connectedComponentIn hw0_mem hsub_compl
  refine ⟨hsub_face, ?_⟩
  rw [mem_cellIncidentCrossings_iff, _root_.mem_closure_iff]
  intro W hW hxW
  have hopen_ball : IsOpen {w : Metric.ball (0 : ℂ) 1 | (C.φ.symm w : ℂ) ∈ W} :=
    (hW.preimage continuous_subtype_val).preimage C.φ.symm.continuous
  have h0_mem : (⟨0, by simp⟩ : Metric.ball (0 : ℂ) 1) ∈
      {w : Metric.ball (0 : ℂ) 1 | (C.φ.symm w : ℂ) ∈ W} := by
    change (C.φ.symm ⟨0, by simp⟩ : ℂ) ∈ W
    have hsymm : C.φ.symm ⟨0, by simp⟩ = ⟨crossingPoint hD x, C.mem_U⟩ :=
      C.φ.injective (Subtype.ext (by simp [C.map_crossingPoint]))
    simpa [hsymm] using hxW
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_ball _ h0_mem
  let r := min (ε / 2) (1 / 2)
  have hr0 : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let wr := crossingBallQuadrantSample i r hr0 hr1
  have hwr_dist : dist wr ⟨0, by simp⟩ < ε := by
    rw [Subtype.dist_eq, dist_zero_right]
    have hsq : ‖(wr : ℂ)‖ ^ 2 = r ^ 2 / 2 := by
      dsimp [wr, crossingBallQuadrantSample]
      fin_cases i <;> simp [Complex.sq_norm, Complex.normSq_apply] <;> ring
    have hr_lt : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    by_contra! hge
    nlinarith [norm_nonneg (wr : ℂ)]
  exact ⟨(C.φ.symm wr : ℂ), hball hwr_dist,
    hsub_face ⟨wr, crossingBallQuadrantSample_mem i hr0 hr1, rfl⟩⟩

/-- Every cell `c : Cell hD` incident to `x` equals `C.quadrantCell i` for one of the `4` local
quadrants `i : Fin 4`. -/
theorem LocalCrossingChart.mem_cellIncidentCrossings_iff_exists_quadrant {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (C : LocalCrossingChart hD x)
    (c : Cell hD) :
    x ∈ cellIncidentCrossings hD c ↔ ∃ i : Fin 4, c = C.quadrantCell i := by
  refine ⟨fun hxc ↦ ?_, ?_⟩
  · obtain ⟨y, hyU, hyc⟩ := _root_.mem_closure_iff.mp hxc C.U C.isOpen_U C.mem_U
    have hy_notD : y ∉ (planarizationGraph G ν γ).planarDrawingSet
        (planarizationVertex hD) (planarizationArc hD) :=
      faceSet_subset_compl c hyc
    have haxes : ¬ ((C.φ ⟨y, hyU⟩ : ℂ).im = 0 ∨ (C.φ ⟨y, hyU⟩ : ℂ).re = 0) :=
      mt (C.mem_drawingSet_iff ⟨y, hyU⟩).mpr hy_notD
    push Not at haxes
    have hquad : ∃ i : Fin 4, C.φ ⟨y, hyU⟩ ∈ crossingBallQuadrant i := by
      rcases lt_or_gt_of_ne haxes.2 with hre | hre <;>
        rcases lt_or_gt_of_ne haxes.1 with him | him
      · exact ⟨2, hre, him⟩
      · exact ⟨1, hre, him⟩
      · exact ⟨3, hre, him⟩
      · exact ⟨0, hre, him⟩
    obtain ⟨i, hi⟩ := hquad
    have hy_qi : y ∈ cellSet hD (C.quadrantCell i) :=
      (C.quadrant_subset_and_incident i).1 ⟨C.φ ⟨y, hyU⟩, hi, by simp⟩
    obtain ⟨z₁, hz₁, rfl, hf₁⟩ := exists_faceSet_eq_connectedComponentIn c
    obtain ⟨z₂, hz₂, _, hf₂⟩ := exists_faceSet_eq_connectedComponentIn (C.quadrantCell i)
    refine ⟨i, faceSet_injective ?_⟩
    change y ∈ faceSet _ _ at hyc hy_qi
    rw [hf₁, hf₂]
    rw [hf₁] at hyc
    rw [hf₂] at hy_qi
    exact (connectedComponentIn_eq hyc).trans (connectedComponentIn_eq hy_qi).symm
  · rintro ⟨i, rfl⟩
    exact (C.quadrant_subset_and_incident i).2

/-- Every crossing `x` in a finite $1$-plane drawing lies on the boundary of at least one crossed
cell (`1 ≤ |{c | x ∈ cellIncidentCrossings hD c}|`). -/
theorem exists_isCrossedCell_of_crossing [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) :
    ∃ c : Cell hD, x ∈ cellIncidentCrossings hD c ∧ IsCrossedCell hD c := by
  obtain ⟨C⟩ := hD.exists_localCrossingChart x
  exact ⟨C.quadrantCell 0, (C.quadrant_subset_and_incident 0).2,
    ⟨x, (C.quadrant_subset_and_incident 0).2⟩⟩

/-- At most $4$ cells of `hD` are incident to any given crossing `x : Crossing G ν γ`. -/
theorem ncard_cells_incident_to_crossing_le_four [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (x : Crossing G ν γ) :
    {c : Cell hD | x ∈ cellIncidentCrossings hD c}.ncard ≤ 4 := by
  obtain ⟨C⟩ := hD.exists_localCrossingChart x
  have hsub : {c : Cell hD | x ∈ cellIncidentCrossings hD c} ⊆ C.quadrantCell '' univ := by
    intro c hc
    obtain ⟨i, rfl⟩ := (C.mem_cellIncidentCrossings_iff_exists_quadrant c).mp hc
    exact ⟨i, mem_univ i, rfl⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_image_le finite_univ).trans (by simp))

end CellsAndLocalCharts

/-! ### 4. Sharp $4n - 8$ Edge Bound and Optimal $1$-Planar Graphs -/

section OptimalOnePlanar

variable {V : Type*}

private lemma card_crossing_eq_ncard {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    Nat.card (Crossing G ν γ) = (crossingPairs G ν γ).ncard :=
  Nat.card_coe_set_eq (crossingPairs G ν γ)

/-- Every finite $1$-plane drawing on $|V| \ge 2$ vertices has at most $|V| - 2$ crossings:
`(crossingPairs G ν γ).ncard + 2 ≤ Nat.card V`. -/
theorem IsOnePlaneDrawing.ncard_crossingPairs_add_two_le_card [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsOnePlaneDrawing G ν γ) (hV : 2 ≤ Nat.card V) :
    (crossingPairs G ν γ).ncard + 2 ≤ Nat.card V := by
  by_cases hk : (crossingPairs G ν γ).ncard = 0
  · omega
  · have hrad_planar : (radialPlanarizationGraph G ν γ).IsTopologicallyPlanar :=
      hD.isTopologicallyPlanar_planarization.mono radialPlanarizationGraph_le
    have hcard_sum : Nat.card (V ⊕ Crossing G ν γ) =
        Nat.card V + (crossingPairs G ν γ).ncard := by
      rw [Nat.card_sum, card_crossing_eq_ncard]
    have hbound := hrad_planar.ncard_edgeSet_add_four_le_of_cliqueFree (by omega)
      cliqueFree_three_radialPlanarizationGraph
    rw [ncard_edgeSet_radialPlanarizationGraph hD.isGoodDrawing, hcard_sum] at hbound
    omega

/-- **Sharp $4n - 8$ Edge Bound for $1$-Planar Graphs**: every finite $1$-planar simple graph on
$|V| \ge 3$ vertices satisfies `|E(G)| + 8 ≤ 4 * |V|`. -/
theorem IsOnePlanar.ncard_edgeSet_add_eight_le_four_mul_card [Finite V] {G : SimpleGraph V}
    (hG : IsOnePlanar G) (hV : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 8 ≤ 4 * Nat.card V := by
  obtain ⟨ν, γ, hD⟩ := hG
  have hk := hD.ncard_crossingPairs_add_two_le_card (by omega)
  have hcard_sum : Nat.card (V ⊕ Crossing G ν γ) =
      Nat.card V + (crossingPairs G ν γ).ncard := by
    rw [Nat.card_sum, card_crossing_eq_ncard]
  have hplan := hD.isTopologicallyPlanar_planarization.ncard_edgeSet_add_six_le
    (by omega : 3 ≤ Nat.card (V ⊕ Crossing G ν γ))
  rw [hD.ncard_edgeSet_planarizationGraph, hcard_sum] at hplan
  omega

/-- Small-order $1$-planar edge bound: on $|V| \ge 2$ vertices, `|E(G)| + 7 ≤ 4 * |V|`. -/
private lemma ncard_edgeSet_add_seven_le_of_two_le [Finite V] {G : SimpleGraph V}
    (hG : IsOnePlanar G) (hV : 2 ≤ Nat.card V) :
    G.edgeSet.ncard + 7 ≤ 4 * Nat.card V := by
  classical
  by_cases h3 : 3 ≤ Nat.card V
  · have := hG.ncard_edgeSet_add_eight_le_four_mul_card h3; omega
  · have h2 : Nat.card V = 2 := by omega
    let _ : Fintype V := Fintype.ofFinite V
    have hle : G.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card :=
      Finset.card_le_card (edgeFinset_mono le_top)
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    have htop : (⊤ : SimpleGraph V).edgeFinset.card = 1 := by
      rw [card_edgeFinset_top_eq_card_choose_two, ← Nat.card_eq_fintype_card, h2]
      decide
    omega

/-- An **optimal $1$-planar graph**: a finite $1$-planar simple graph on $|V| \ge 3$ vertices
achieving equality `|E(G)| + 8 = 4 * |V|` in the $4n - 8$ bound (where `3 ≤ Nat.card V` is the
standing threshold of the $4n - 8$ bound, excluding the edgeless $2$-vertex graph, and
automatically forces `V` to be finite since `Nat.card V = 0` on infinite types). -/
def IsOptimalOnePlanar (G : SimpleGraph V) : Prop :=
  IsOnePlanar G ∧ 3 ≤ Nat.card V ∧ G.edgeSet.ncard + 8 = 4 * Nat.card V

/-- Definitional expansion of `IsOptimalOnePlanar`. -/
theorem isOptimalOnePlanar_def (G : SimpleGraph V) :
    IsOptimalOnePlanar G =
      (IsOnePlanar G ∧ 3 ≤ Nat.card V ∧ G.edgeSet.ncard + 8 = 4 * Nat.card V) :=
  rfl

@[simp, grind =]
theorem isOptimalOnePlanar_iff {G : SimpleGraph V} :
    IsOptimalOnePlanar G ↔
      IsOnePlanar G ∧ 3 ≤ Nat.card V ∧ G.edgeSet.ncard + 8 = 4 * Nat.card V :=
  Iff.rfl

/-- Underlying `IsOnePlanar` witness of an optimal $1$-planar graph. -/
theorem IsOptimalOnePlanar.isOnePlanar {G : SimpleGraph V} (h : IsOptimalOnePlanar G) :
    IsOnePlanar G :=
  h.1

/-- Every optimal $1$-planar graph has at least $7$ vertices (`4n - 8 ≤ n(n - 1)/2` for $n \ge 3$
forces $n \ge 7$). -/
theorem IsOptimalOnePlanar.seven_le_card [Finite V] {G : SimpleGraph V}
    (hOpt : IsOptimalOnePlanar G) : 7 ≤ Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hle : G.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, ← card_edgeFinset_top_eq_card_choose_two]
    exact Finset.card_le_card (edgeFinset_mono le_top)
  rw [← Nat.card_eq_fintype_card] at hle
  set n := Nat.card V
  have h3 : 3 ≤ n := hOpt.2.1
  have hm : G.edgeSet.ncard + 8 = 4 * n := hOpt.2.2
  by_contra! hlt
  rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with h | h | h | h <;>
    (rw [h] at hle hm; simp [Nat.choose] at hle; omega)

/-- In **every** $1$-plane drawing of an optimal $1$-planar graph, the number of crossings is
exactly `|V| - 2`. -/
theorem IsOptimalOnePlanar.ncard_crossingPairs_add_two [Finite V] {G : SimpleGraph V}
    (hOpt : IsOptimalOnePlanar G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    (crossingPairs G ν γ).ncard + 2 = Nat.card V := by
  have hk := hD.ncard_crossingPairs_add_two_le_card (by have := hOpt.2.1; omega)
  have hcard_sum : Nat.card (V ⊕ Crossing G ν γ) =
      Nat.card V + (crossingPairs G ν γ).ncard := by
    rw [Nat.card_sum, card_crossing_eq_ncard]
  have hplan := hD.isTopologicallyPlanar_planarization.ncard_edgeSet_add_six_le
    (by have := hOpt.2.1; omega : 3 ≤ Nat.card (V ⊕ Crossing G ν γ))
  rw [hD.ncard_edgeSet_planarizationGraph, hcard_sum] at hplan
  have hm := hOpt.2.2
  omega

/-- In **every** $1$-plane drawing of an optimal $1$-planar graph, the skeleton `sk(G)` has
`|E(sk(G))| = 2|V| - 4` edges. -/
theorem IsOptimalOnePlanar.ncard_edgeSet_skeleton_add_four [Finite V] {G : SimpleGraph V}
    (hOpt : IsOptimalOnePlanar G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    (skeleton G ν γ).edgeSet.ncard + 4 = 2 * Nat.card V := by
  have hk := hOpt.ncard_crossingPairs_add_two hD
  have hpart := hD.ncard_edgeSet_eq_skeleton_add_two_mul
  have hm := hOpt.2.2
  omega

/-- In **every** $1$-plane drawing of an optimal $1$-planar graph, the planarization $G^\times$
is a maximal planar graph achieving `|E(G^×)| + 6 = 3 * |V(G^×)|`. -/
theorem IsOptimalOnePlanar.ncard_edgeSet_planarizationGraph_tight [Finite V] {G : SimpleGraph V}
    (hOpt : IsOptimalOnePlanar G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    (planarizationGraph G ν γ).edgeSet.ncard + 6 =
      3 * Nat.card (V ⊕ Crossing G ν γ) := by
  have hk := hOpt.ncard_crossingPairs_add_two hD
  have hm := hOpt.2.2
  rw [hD.ncard_edgeSet_planarizationGraph, Nat.card_sum, card_crossing_eq_ncard]
  omega

private lemma ncard_edgeSet_induce_eq {G : SimpleGraph V} (T : Set V) :
    (G.induce T).edgeSet.ncard = ({e ∈ G.edgeSet | ∀ x ∈ e, x ∈ T} : Set (Sym2 V)).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  let f : (G.induce T).edgeSet → {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ T} := fun ⟨e, he⟩ ↦
    ⟨Sym2.map Subtype.val e, by
      induction e using Sym2.ind with | _ a b =>
      refine ⟨he, fun x hx ↦ ?_⟩
      obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hx
      exact y.2⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ hEq ↦ Subtype.ext ?_,
    fun ⟨e, heG, heT⟩ ↦ ?_⟩)
  · exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hEq)
  · induction e using Sym2.ind with | _ a b =>
    exact ⟨⟨s(⟨a, heT a (Sym2.mem_mk_left a b)⟩, ⟨b, heT b (Sym2.mem_mk_right a b)⟩), heG⟩, rfl⟩

private lemma ncard_edgeSet_eq_zero_of_card_le_one' [Finite V] {G : SimpleGraph V}
    (hV : Nat.card V ≤ 1) : G.edgeSet.ncard = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  have hsub : Subsingleton V :=
    Fintype.card_le_one_iff_subsingleton.mp (by rwa [← Nat.card_eq_fintype_card])
  have hempty : G.edgeSet = ∅ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    exact ⟨fun hadj ↦ hadj.ne (Subsingleton.elim u v), False.elim⟩
  simp [hempty]

private lemma ncard_edgeSet_onePlanar_cases [Finite V] {G : SimpleGraph V} (hG : IsOnePlanar G) :
    (3 ≤ Nat.card V ∧ G.edgeSet.ncard + 8 ≤ 4 * Nat.card V) ∨
      (Nat.card V = 2 ∧ G.edgeSet.ncard ≤ 1) ∨
      (Nat.card V ≤ 1 ∧ G.edgeSet.ncard = 0) := by
  by_cases h3 : 3 ≤ Nat.card V
  · exact Or.inl ⟨h3, hG.ncard_edgeSet_add_eight_le_four_mul_card h3⟩
  · by_cases h2 : 2 ≤ Nat.card V
    · have hle := ncard_edgeSet_add_seven_le_of_two_le hG h2
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, ncard_edgeSet_eq_zero_of_card_le_one' (by omega)⟩)

/-- Every optimal $1$-planar graph is $2$-vertex-connected (`G.IsVertexConnected 2`). -/
theorem IsOptimalOnePlanar.isVertexConnected_two [Finite V] {G : SimpleGraph V}
    (hOpt : IsOptimalOnePlanar G) : G.IsVertexConnected 2 := by
  classical
  have h7 := hOpt.seven_le_card
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_natCard]; exact_mod_cast (by omega : 3 ≤ Nat.card V),
    fun {S} hS ↦ ?_⟩
  have hS_le : S.ncard ≤ 1 := by
    have hle1 : S.encard ≤ 1 := Order.le_of_lt_add_one hS
    rw [← (Set.toFinite S).cast_ncard_eq] at hle1
    exact_mod_cast hle1
  intro u₀ v₀
  by_contra hnot_reach
  let C₁ : Set V := {w : V | ∃ hw : w ∈ Sᶜ, (G.induce Sᶜ).Reachable u₀ ⟨w, hw⟩}
  let C₂ : Set V := Sᶜ \ C₁
  have hu₀ : u₀.1 ∈ C₁ := ⟨u₀.2, .rfl⟩
  have hv₀ : v₀.1 ∈ C₂ := ⟨v₀.2, fun ⟨_, hr⟩ ↦ hnot_reach hr⟩
  have hno_cross : ∀ ⦃a b : V⦄, G.Adj a b → a ∈ C₁ → b ∉ C₂ := by
    rintro a b hab ⟨haS, hra⟩ ⟨hbS, hnb⟩
    exact hnb ⟨hbS, hra.trans (SimpleGraph.Adj.reachable hab)⟩
  let A : Set V := C₁ ∪ S
  let B : Set V := C₂ ∪ S
  have hcovE : G.edgeSet ⊆
      {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ A} ∪ {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ B} := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := he
    by_cases haC₁ : a ∈ C₁
    · exact Or.inl ⟨he, fun x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ Or.inl haC₁) fun hxb ↦ hxb ▸
        ((em (b ∈ S)).elim Or.inr fun hbS ↦
          Or.inl (by_contra fun hbC₁ ↦ hno_cross hab haC₁ ⟨hbS, hbC₁⟩))⟩
    · by_cases hbC₁ : b ∈ C₁
      · exact Or.inl ⟨he, fun x hx ↦ (Sym2.mem_iff.mp hx).elim
          (fun hxa ↦ hxa ▸ ((em (a ∈ S)).elim Or.inr fun haS ↦
            Or.inl (by_contra fun haC₁' ↦ hno_cross hab.symm hbC₁ ⟨haS, haC₁'⟩)))
          (· ▸ Or.inl hbC₁)⟩
      · exact Or.inr ⟨he, fun x hx ↦ (Sym2.mem_iff.mp hx).elim
          (fun hxa ↦ hxa ▸ ((em (a ∈ S)).elim Or.inr fun haS ↦ Or.inl ⟨haS, haC₁⟩))
          (fun hxb ↦ hxb ▸ ((em (b ∈ S)).elim Or.inr fun hbS ↦ Or.inl ⟨hbS, hbC₁⟩))⟩
  have hedge_le : G.edgeSet.ncard ≤ (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard := by
    rw [ncard_edgeSet_induce_eq A, ncard_edgeSet_induce_eq B]
    exact (Set.ncard_le_ncard hcovE (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have hdisj_C1S : Disjoint C₁ S := Set.disjoint_left.mpr fun _ ⟨hw, _⟩ hwS ↦ hw hwS
  have hdisj_C2S : Disjoint C₂ S := Set.disjoint_left.mpr fun _ ⟨hw, _⟩ hwS ↦ hw hwS
  have hdisj_C12 : Disjoint C₁ C₂ := Set.disjoint_left.mpr fun _ h1 ⟨_, h2⟩ ↦ h2 h1
  have huniv : C₁ ∪ C₂ ∪ S = (univ : Set V) := by
    ext x; simp only [mem_union, mem_univ, iff_true]
    exact (em (x ∈ S)).symm.imp (fun hxS ↦ (em (x ∈ C₁)).imp id fun hx1 ↦ ⟨hxS, hx1⟩) id
  have hsum_V : C₁.ncard + C₂.ncard + S.ncard = Nat.card V := by
    have h1 := Set.ncard_union_eq (hdisj_C1S.sup_left hdisj_C2S)
      (Set.toFinite (C₁ ∪ C₂)) (Set.toFinite S)
    have h2 := Set.ncard_union_eq hdisj_C12 (Set.toFinite C₁) (Set.toFinite C₂)
    rw [huniv, Set.ncard_univ] at h1; omega
  have hA_card : Nat.card A = C₁.ncard + S.ncard :=
    (Nat.card_coe_set_eq A).trans (Set.ncard_union_eq hdisj_C1S (Set.toFinite C₁) (Set.toFinite S))
  have hB_card : Nat.card B = C₂.ncard + S.ncard :=
    (Nat.card_coe_set_eq B).trans (Set.ncard_union_eq hdisj_C2S (Set.toFinite C₂) (Set.toFinite S))
  have hC₁_pos : 1 ≤ C₁.ncard := (Set.ncard_pos (Set.toFinite C₁)).mpr ⟨u₀.1, hu₀⟩
  have hC₂_pos : 1 ≤ C₂.ncard := (Set.ncard_pos (Set.toFinite C₂)).mpr ⟨v₀.1, hv₀⟩
  have hm := hOpt.2.2
  rcases ncard_edgeSet_onePlanar_cases (hOpt.isOnePlanar.induce A) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases ncard_edgeSet_onePlanar_cases (hOpt.isOnePlanar.induce B) with
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Deleting both edges of a single crossing `x` from an optimal $1$-planar graph leaves a
connected graph. -/
private lemma connected_delete_crossing_of_optimal [Finite V] {G : SimpleGraph V}
    (hOpt : IsOptimalOnePlanar G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (x : Crossing G ν γ) :
    (G.deleteEdges {e : Sym2 V | e ∈ x.1}).Connected := by
  classical
  have h7 := hOpt.seven_le_card
  let _ : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨u₀⟩ := ‹Nonempty V›
  let H := G.deleteEdges {e : Sym2 V | e ∈ x.1}
  by_contra hnot_conn
  let A : Set V := {w : V | H.Reachable u₀ w}
  let B : Set V := Aᶜ
  have hA_ne : A.Nonempty := ⟨u₀, .refl u₀⟩
  have hB_ne : B.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
    exact hnot_conn ⟨fun a b ↦ (show a ∈ A from hempty ▸ mem_univ a).symm.trans
      (show b ∈ A from hempty ▸ mem_univ b)⟩
  obtain ⟨v₀, hv₀⟩ := hB_ne
  have hH_closed : ∀ ⦃a b : V⦄, H.Adj a b → (a ∈ A ↔ b ∈ A) := fun a b hab ↦
    ⟨fun ha ↦ ha.trans hab.reachable, fun hb ↦ hb.trans hab.symm.reachable⟩
  obtain ⟨p_a, p_b, q_a, q_b, hp_adj, hq_adj, hx_eq, hne_pq, _⟩ := x.2
  let Ex : Set (Sym2 V) := {s(p_a, p_b), s(q_a, q_b)}
  let CutX := Ex ∩ {e ∈ G.edgeSet | ¬ (∀ w ∈ e, w ∈ A) ∧ ¬ (∀ w ∈ e, w ∈ B)}
  have hcovE : G.edgeSet ⊆
      {e ∈ G.edgeSet | ∀ w ∈ e, w ∈ A} ∪ {e ∈ G.edgeSet | ∀ w ∈ e, w ∈ B} ∪ CutX := by
    intro e he
    by_cases he_x : e ∈ x.1
    · by_cases hallA : ∀ w ∈ e, w ∈ A
      · exact Or.inl (Or.inl ⟨he, hallA⟩)
      · by_cases hallB : ∀ w ∈ e, w ∈ B
        · exact Or.inl (Or.inr ⟨he, hallB⟩)
        · exact Or.inr ⟨by simpa [Ex, hx_eq] using he_x, he, hallA, hallB⟩
    · induction e using Sym2.ind with | _ a b =>
      have habH : H.Adj a b := deleteEdges_adj.mpr ⟨he, he_x⟩
      by_cases ha : a ∈ A
      · exact Or.inl (Or.inl ⟨he, fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ ha)
          (· ▸ (hH_closed habH).mp ha)⟩)
      · exact Or.inl (Or.inr ⟨he, fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ ha)
          (fun h hbA ↦ ha ((hH_closed habH).mpr (h ▸ hbA)))⟩)
  have hCut_le2 : CutX.ncard ≤ 2 :=
    (Set.ncard_le_ncard inter_subset_left (Set.toFinite Ex)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  have hedge_le : G.edgeSet.ncard ≤
      (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard + CutX.ncard := by
    rw [ncard_edgeSet_induce_eq A, ncard_edgeSet_induce_eq B]
    exact (Set.ncard_le_ncard hcovE (Set.toFinite _)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
  have hsum_V : Nat.card A + Nat.card B = Nat.card V :=
    by rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]; exact Set.ncard_add_ncard_compl A
  have hA_pos : 1 ≤ Nat.card A := by
    rw [Nat.card_coe_set_eq]; exact (Set.ncard_pos (Set.toFinite A)).mpr hA_ne
  have hB_pos : 1 ≤ Nat.card B := by
    rw [Nat.card_coe_set_eq]; exact (Set.ncard_pos (Set.toFinite B)).mpr ⟨v₀, hv₀⟩
  have hm := hOpt.2.2
  rcases ncard_edgeSet_onePlanar_cases (hOpt.isOnePlanar.induce A) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases ncard_edgeSet_onePlanar_cases (hOpt.isOnePlanar.induce B) with
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- In **every** $1$-plane drawing `hD` of an optimal $1$-planar graph `G`, the planarization
`planarizationGraph G ν γ` is $2$-vertex-connected. -/
theorem IsOptimalOnePlanar.isVertexConnected_two_planarization [Finite V] {G : SimpleGraph V}
    (hOpt : IsOptimalOnePlanar G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    (planarizationGraph G ν γ).IsVertexConnected 2 := by
  have h2G := hOpt.isVertexConnected_two
  have h7 := hOpt.seven_le_card
  let P := planarizationGraph G ν γ
  have hstep_G_to_P : ∀ {a b : V} {S : Set (V ⊕ Crossing G ν γ)}
      (hab : G.Adj a b) (ha : Sum.inl a ∉ S) (hb : Sum.inl b ∉ S),
      (∀ x : Crossing G ν γ, s(a, b) ∈ x.1 → Sum.inr x ∉ S) →
      (P.induce Sᶜ).Reachable ⟨Sum.inl a, ha⟩ ⟨Sum.inl b, hb⟩ := by
    intro a b S hab ha hb hxS
    by_cases hc : IsCrossedEdge G ν γ s(a, b)
    · obtain ⟨e', hp⟩ := hc
      let x : Crossing G ν γ := ⟨s(s(a, b), e'), hp⟩
      have hx_not : Sum.inr x ∉ S := hxS x (Sym2.mem_mk_left _ _)
      have hax : P.Adj (Sum.inl a) (Sum.inr x) :=
        ⟨s(a, b), Sym2.mem_mk_left _ _, Sym2.mem_mk_left a b⟩
      have hxb : P.Adj (Sum.inr x) (Sum.inl b) :=
        ⟨s(a, b), Sym2.mem_mk_left _ _, Sym2.mem_mk_right a b⟩
      exact (SimpleGraph.Adj.reachable (G := P.induce Sᶜ)
        (u := ⟨Sum.inl a, ha⟩) (v := ⟨Sum.inr x, hx_not⟩) hax).trans
        (SimpleGraph.Adj.reachable (G := P.induce Sᶜ)
          (u := ⟨Sum.inr x, hx_not⟩) (v := ⟨Sum.inl b, hb⟩) hxb)
    · exact SimpleGraph.Adj.reachable (G := P.induce Sᶜ) ⟨hab, hc⟩
  have hwalk_G_to_P : ∀ {u v : V} (w : G.Walk u v) {S : Set (V ⊕ Crossing G ν γ)},
      (∀ z ∈ w.support, Sum.inl z ∉ S) →
      (∀ e ∈ w.edges, ∀ x : Crossing G ν γ, e ∈ x.1 → Sum.inr x ∉ S) →
      ∀ (hu : Sum.inl u ∉ S) (hv : Sum.inl v ∉ S),
        (P.induce Sᶜ).Reachable ⟨Sum.inl u, hu⟩ ⟨Sum.inl v, hv⟩ := by
    intro u v w
    induction w with
    | nil => intros; exact .rfl
    | @cons a b c hab q ih =>
      intro S hsupp hedges ha hc_not
      have hb : Sum.inl b ∉ S := hsupp b (List.mem_cons_of_mem a q.start_mem_support)
      exact (hstep_G_to_P hab ha hb fun x hx ↦ hedges s(a, b) (by simp) x hx).trans
        (ih (fun z hz ↦ hsupp z (List.mem_cons_of_mem a hz))
          (fun e he ↦ hedges e (List.mem_cons_of_mem _ he)) hb hc_not)
  have hdummy_nbr : ∀ (x : Crossing G ν γ) {S : Set (V ⊕ Crossing G ν γ)}
      (_ : S.Subsingleton) (hxS : Sum.inr x ∉ S),
      ∃ (u : V) (hu : Sum.inl u ∉ S),
        (P.induce Sᶜ).Adj ⟨Sum.inr x, hxS⟩ ⟨Sum.inl u, hu⟩ := by
    intro x S hsub hxS
    have h4 := ncard_crossingEndpoints_eq_four hD.isGoodDrawing x.2
    let T : Set V := {u : V | Sum.inl u ∈ S}
    have hle1 : T.ncard ≤ 1 := by
      rw [Set.ncard_le_one_iff_eq]
      by_cases hem : T = ∅
      · exact Or.inl hem
      · obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.mpr hem
        exact Or.inr ⟨u₀, Subset.antisymm
          (fun u hu ↦ mem_singleton_iff.mpr (Sum.inl.inj (hsub hu hu₀)))
          (singleton_subset_iff.mpr hu₀)⟩
    have hne_diff : (crossingEndpoints x.1 \ T).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      have hcov : crossingEndpoints x.1 ⊆ (crossingEndpoints x.1 \ T) ∪ T := fun z hz ↦
        (em (z ∈ T)).symm.imp (fun h ↦ ⟨hz, h⟩) id
      have hle_sum := (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      omega
    obtain ⟨u, hu_end, hu_not⟩ := hne_diff
    exact ⟨u, hu_not, hu_end⟩
  rw [isVertexConnected_iff]
  refine ⟨by
      rw [ENat.card_eq_coe_natCard, Nat.card_sum]
      exact_mod_cast (by omega : 3 ≤ Nat.card V + Nat.card (Crossing G ν γ)),
    fun {S} hS ↦ ?_⟩
  have hsub : S.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hS)
  suffices hV_reach : ∀ (u v : V) (hu : Sum.inl u ∉ S) (hv : Sum.inl v ∉ S),
      (P.induce Sᶜ).Reachable ⟨Sum.inl u, hu⟩ ⟨Sum.inl v, hv⟩ by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    rcases p with u | x <;> rcases q with v | y
    · exact hV_reach u v hp hq
    · obtain ⟨v', hv', hy_adj⟩ := hdummy_nbr y hsub hq
      exact (hV_reach u v' hp hv').trans (SimpleGraph.Adj.reachable hy_adj.symm)
    · obtain ⟨u', hu', hx_adj⟩ := hdummy_nbr x hsub hp
      exact (SimpleGraph.Adj.reachable hx_adj).trans (hV_reach u' v hu' hq)
    · obtain ⟨u', hu', hx_adj⟩ := hdummy_nbr x hsub hp
      obtain ⟨v', hv', hy_adj⟩ := hdummy_nbr y hsub hq
      exact (SimpleGraph.Adj.reachable hx_adj).trans
        ((hV_reach u' v' hu' hv').trans (SimpleGraph.Adj.reachable hy_adj.symm))
  intro u v hu hv
  by_cases hSinr : ∃ x₀ : Crossing G ν γ, Sum.inr x₀ ∈ S
  · obtain ⟨x₀, hx₀S⟩ := hSinr
    have hno_inl : ∀ z : V, Sum.inl z ∉ S := fun z hzS ↦
      Sum.inl_ne_inr (hsub hzS hx₀S)
    let fH : G.deleteEdges {e : Sym2 V | e ∈ x₀.1} →g G :=
      SimpleGraph.Hom.ofLE (deleteEdges_le _)
    obtain ⟨w⟩ := (connected_delete_crossing_of_optimal hOpt x₀).preconnected u v
    refine hwalk_G_to_P (w.map fH) (fun z _ ↦ hno_inl z)
      (fun e he x hx_mem hxS ↦ ?_) hu hv
    have hxx₀ : x = x₀ := Sum.inr.inj (hsub hxS hx₀S)
    subst hxx₀
    rw [Walk.edges_map, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    have he'_id : Sym2.map fH e' = e' := by simp [fH]
    rw [he'_id] at hx_mem
    have he'H := Walk.edges_subset_edgeSet w he'
    rw [edgeSet_deleteEdges] at he'H
    exact he'H.2 hx_mem
  · push Not at hSinr
    let SV : Set V := {z : V | Sum.inl z ∈ S}
    have hSV_lt : SV.encard < 2 :=
      (Set.encard_le_encard_of_injOn (f := Sum.inl) (fun _ hz ↦ hz)
        Sum.inl_injective.injOn).trans_lt hS
    obtain ⟨w, hw⟩ := isVertexReachable_iff_exists_walk.mp (h2G.isVertexReachable u v)
      hSV_lt hu hv
    exact hwalk_G_to_P w hw (fun _ _ x _ ↦ hSinr x) hu hv

end OptimalOnePlanar

end Papers.arxiv_2412_18595
