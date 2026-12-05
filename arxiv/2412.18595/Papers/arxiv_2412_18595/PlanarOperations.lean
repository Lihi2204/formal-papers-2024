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

public import PaperLib.Geometry.Sphere.KissingCap
public import Papers.arxiv_2412_18595.EdgeReplacement
public import Papers.arxiv_2412_18595.MacLanePlanarity
public import Papers.arxiv_2412_18595.OnePlanarDefs

import PaperLib.Topology.JordanCurve.Enclosure
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Graph Skewness, 1-Planar Crossing Bounds, and Planar 2-Terminal Edge Replacement

This module formalizes the planar-operation corollaries in Section 3 and the crossing-count upper
bound in Section 4 of `arXiv:2412.18595v1` (*The basis number of 1-planar graphs*) under standard
Lean axioms:

* **Graph skewness & Corollary 3.2 (`\label{cor:skewness}`, `ml1p.tex` L465–470)**:
  - `basisNumber_le_two_add_of_le_isTopologicallyPlanar` and
    `basisNumber_le_two_add_planarSkewness`: any finite simple graph of canonical
    `SimpleGraph.planarSkewness` `ℓ` satisfies `basisNumber G ≤ 2 + ℓ`.
* **1-planar crossing-count bound (`ml1p.tex` L694–695)**:
  - `IsOnePlaneDrawing.planarSkewness_le_crossingPairs`,
    `IsOnePlaneDrawing.basisNumber_le_two_add_crossingPairs`,
    `IsOnePlaneDrawing.basisNumber_le_two_add_of_ncard_crossingPairs_le`, and
    `IsOnePlaneDrawing.basisNumber_le_three_of_ncard_crossingPairs_le_one`.
* **Outer-face 2-connected planar `ℓ`-augmented basis numbers & Corollary 3.4 (`ml1p.tex`
  L488, L613–618)**:
  - `two_le_augmentedMultigraphBasisNumber_two` and `two_le_augmentedBasisNumber_two`:
    `2 ≤ augmentedBasisNumber H s t 2` whenever `H.Reachable s t` and `s ≠ t`.
  - `augmentedBasisNumber_le_of_isOuterCycleDrawing`,
    `augmentedBasisNumber_two_eq_two_of_isOuterCycleDrawing`,
    `augmentedBasisNumber_le_of_isVertexConnected_two`, and
    `augmentedBasisNumber_two_eq_two_of_isVertexConnected_two`.
  - `basisNumber_replaceSimpleEdge_le_max_two_of_isOuterCycleDrawing` and
    `basisNumber_replaceSimpleEdge_le_max_two_of_isVertexConnected_two` (universal upper bound
    `basisNumber G' ≤ max (basisNumber G) 2`).
  - `basisNumber_replaceSimpleEdge_eq_max_two_of_isOuterCycleDrawing` and
    `basisNumber_replaceSimpleEdge_eq_max_two_of_isVertexConnected_two` (sharp equality
    `basisNumber G' = max (basisNumber G) 2` when `basisNumber G ≤ 2` and `¬ G.IsBridge s(u, v)`).
  - `exists_bridge_counterexample_replaceSimpleEdge`: genuine `K_2`/`K_3` counterexample when the
    replaced edge `e` is a bridge (`basisNumber G' = 1 < 2 = max (basisNumber G) 2`).

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 3 L465–488,
L613–618, and Section 4 L694–695).
-/

public section

open Complex Function Set SimpleGraph Topology
open scoped Graph Sym2 unitInterval

namespace Papers.arxiv_2412_18595

/-! ### 1. Graph Skewness, Corollary 3.2, and 1-Planar Crossing-Count Bounds -/

section SkewnessAndCrossings

variable {V : Type*}

/-- Skewness upper bound on basis number (budget form): if `G₁ ≤ G` is topologically planar with
`(G.edgeSet \ G₁.edgeSet).ncard ≤ ℓ`, then `basisNumber G ≤ 2 + ℓ`. -/
theorem basisNumber_le_two_add_of_le_isTopologicallyPlanar [Finite V] {G G₁ : SimpleGraph V}
    {ℓ : ℕ} (hle : G₁ ≤ G) (hPlanar : G₁.IsTopologicallyPlanar)
    (hcard : (G.edgeSet \ G₁.edgeSet).ncard ≤ ℓ) : basisNumber G ≤ 2 + ℓ := by
  let E₀ : Set (Sym2 V) := G.edgeSet \ G₁.edgeSet
  have hsup : G₁ ⊔ SimpleGraph.fromEdgeSet E₀ = G := by
    ext u v
    simp only [E₀, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, mem_sdiff,
      SimpleGraph.mem_edgeSet]
    by_cases h1 : G₁.Adj u v
    · simp [h1, hle h1]
    · simp only [h1, false_or, not_false_eq_true, and_true]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.ne⟩⟩
  have hb₀ : basisNumber G₁ ≤ 2 := (isTopologicallyPlanar_iff_basisNumber_le_two G₁).mp hPlanar
  calc basisNumber G
      = basisNumber (G₁ ⊔ SimpleGraph.fromEdgeSet E₀) := by rw [hsup]
    _ ≤ basisNumber G₁ + E₀.ncard := basisNumber_sup_fromEdgeSet_le G₁ E₀
    _ ≤ 2 + ℓ := Nat.add_le_add hb₀ hcard

/-- Basis number bounded by planar skewness: for every finite simple graph `G`,
`basisNumber G ≤ 2 + G.planarSkewness`. -/
theorem basisNumber_le_two_add_planarSkewness [Finite V] (G : SimpleGraph V) :
    basisNumber G ≤ 2 + G.planarSkewness := by
  obtain ⟨G₁, hle, hPlanar, hcard⟩ := G.exists_isTopologicallyPlanar_le_of_planarSkewness_le le_rfl
  exact basisNumber_le_two_add_of_le_isTopologicallyPlanar hle hPlanar hcard

/-- Deleting one edge from each crossing pair in a 1-plane drawing `(G, ν, γ)` leaves a
topologically planar subgraph with at most `(crossingPairs G ν γ).ncard` edges removed, so
`G.planarSkewness ≤ (crossingPairs G ν γ).ncard`. -/
theorem IsOnePlaneDrawing.planarSkewness_le_crossingPairs [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsOnePlaneDrawing G ν γ) :
    G.planarSkewness ≤ (crossingPairs G ν γ).ncard := by
  classical
  have _ : Finite (Crossing G ν γ) := Set.toFinite (crossingPairs G ν γ)
  let _ : Fintype (Crossing G ν γ) := Fintype.ofFinite (Crossing G ν γ)
  have hchoose : ∀ x : Crossing G ν γ, ∃ e₁ e₂ : Sym2 V,
      x.1 = s(e₁, e₂) ∧ e₁ ≠ e₂ ∧ e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet := by
    rintro ⟨_, u, v, u', v', h, h', rfl, hne, _⟩
    exact ⟨s(u, v), s(u', v'), rfl, hne, h, h'⟩
  choose eL eR hpair _ _ _ using hchoose
  let S : Finset (Sym2 V) := Finset.univ.image eR
  let G₁ := G.deleteEdges (S : Set (Sym2 V))
  have hle : G₁ ≤ G := SimpleGraph.deleteEdges_le _
  have hPlanar : G₁.IsTopologicallyPlanar := by
    refine SimpleGraph.isTopologicallyPlanar_iff.mpr
      ⟨ν, fun _ _ h ↦ γ (SimpleGraph.deleteEdges_le _ h), ?_⟩
    rw [SimpleGraph.isPlanarDrawing_iff]
    refine ⟨hD.isGoodDrawing.injective_vertex,
      fun _ _ h ↦ hD.isGoodDrawing.injective_arc h.1,
      fun _ _ h ↦ hD.isGoodDrawing.range_symm h.1,
      fun _ _ h w ↦ hD.isGoodDrawing.vertex_notMem_image_Ioo h.1 w, ?_⟩
    intro u v u' v' h h' hne_e
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hint
    let x : Crossing G ν γ := ⟨s(s(u, v), s(u', v')), u, v, u', v', h.1, h'.1, rfl, hne_e, hint⟩
    have heR_mem : eR x ∈ (S : Set (Sym2 V)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem eR (Finset.mem_univ x))
    have hp : s(s(u, v), s(u', v')) = s(eL x, eR x) := hpair x
    rcases Sym2.eq_iff.mp hp with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact (SimpleGraph.deleteEdges_adj.mp h').2 (h2 ▸ heR_mem)
    · exact (SimpleGraph.deleteEdges_adj.mp h).2 (h1 ▸ heR_mem)
  have hsub : G.edgeSet \ G₁.edgeSet ⊆ (S : Set (Sym2 V)) := by
    intro e ⟨heG, heG₁⟩
    induction e using Sym2.ind with | _ a b =>
    by_contra hnot
    exact heG₁ (SimpleGraph.deleteEdges_adj.mpr ⟨heG, hnot⟩)
  have hcard : (G.edgeSet \ G₁.edgeSet).ncard ≤ (crossingPairs G ν γ).ncard := by
    have h1 : (G.edgeSet \ G₁.edgeSet).ncard ≤ (S : Set (Sym2 V)).ncard :=
      Set.ncard_le_ncard hsub S.finite_toSet
    rw [Set.ncard_coe_finset] at h1
    have h2 : S.card ≤ (Finset.univ : Finset (Crossing G ν γ)).card := Finset.card_image_le
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h2
    exact h1.trans (h2.trans (Nat.card_coe_set_eq (crossingPairs G ν γ)).le)
  exact G.planarSkewness_le_of_le_isTopologicallyPlanar hle hPlanar hcard

/-- 1-planar crossing-count bound: any finite 1-plane graph `(G, ν, γ)` satisfies
`basisNumber G ≤ 2 + (crossingPairs G ν γ).ncard`. -/
theorem IsOnePlaneDrawing.basisNumber_le_two_add_crossingPairs [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsOnePlaneDrawing G ν γ) :
    basisNumber G ≤ 2 + (crossingPairs G ν γ).ncard :=
  (basisNumber_le_two_add_planarSkewness G).trans
    (Nat.add_le_add_left hD.planarSkewness_le_crossingPairs 2)

/-- If a finite 1-plane drawing `(G, ν, γ)` has at most `ℓ` crossings, then
`basisNumber G ≤ 2 + ℓ`. -/
theorem IsOnePlaneDrawing.basisNumber_le_two_add_of_ncard_crossingPairs_le [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsOnePlaneDrawing G ν γ) {ℓ : ℕ} (hℓ : (crossingPairs G ν γ).ncard ≤ ℓ) :
    basisNumber G ≤ 2 + ℓ :=
  hD.basisNumber_le_two_add_crossingPairs.trans (Nat.add_le_add_left hℓ 2)

/-- Every finite 1-plane drawing with at most `1` crossing has `basisNumber G ≤ 3`. -/
theorem IsOnePlaneDrawing.basisNumber_le_three_of_ncard_crossingPairs_le_one [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsOnePlaneDrawing G ν γ) (h1 : (crossingPairs G ν γ).ncard ≤ 1) :
    basisNumber G ≤ 3 :=
  hD.basisNumber_le_two_add_of_ncard_crossingPairs_le h1

end SkewnessAndCrossings

/-! ### 2. Outer-Face Planar Augmented Basis Numbers and Corollary 3.4 -/

section PlanarEdgeReplacement

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma walk_nonempty_edges_of_ne {α β : Type*} {H : Graph α β} {s t : α}
    (p : H.Walk s t) (hst : s ≠ t) : ∃ e : E(H), e.1 ∈ p.edges := by
  cases p with
  | nil => exact (hst rfl).elim
  | @cons _ _ _ e h q =>
    refine ⟨⟨e, h.edge_mem⟩, ?_⟩
    rw [Graph.Walk.edges_cons]
    exact List.mem_cons_self

/-- For any finite multigraph `H` with distinct reachable terminals `s ≠ t`, the `2`-augmented
basis number satisfies `2 ≤ augmentedMultigraphBasisNumber H s t 2`. -/
theorem two_le_augmentedMultigraphBasisNumber_two {α β : Type*} {H : Graph α β}
    [Finite V(H)] [Finite E(H)] {s t : α} (hreach : H.Reachable s t) (hst : s ≠ t) :
    2 ≤ augmentedMultigraphBasisNumber H s t 2 := by
  classical
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  by_contra hlt
  have hle1 : augmentedMultigraphBasisNumber H s t 2 ≤ 1 := by omega
  obtain ⟨B, P, hB, hP, hch⟩ :=
    exists_isAugmentedMultigraphKBasis_augmentedMultigraphBasisNumber hreach 2
  have hch1 : ∀ e : E(H), multigraphCharge B e + multigraphPathFamilyCharge P e ≤ 1 :=
    fun e ↦ (hch e).trans hle1
  obtain ⟨e₀, he₀⟩ := walk_nonempty_edges_of_ne (P 0) hst
  have hp0 : multigraphWalkChain (P 0) e₀ = 1 := by
    rw [multigraphWalkChain_apply_of_isTrail (hP 0).isTrail]
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot he₀).elim
  by_cases hp1 : multigraphWalkChain (P 1) e₀ ≠ 0
  · have hP2 : multigraphPathFamilyCharge P e₀ = 2 := by
      rw [multigraphPathFamilyCharge_def]
      have huniv : (Finset.univ.filter fun i : Fin 2 ↦ multigraphWalkChain (P i) e₀ ≠ 0) =
          Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        fin_cases i
        · change multigraphWalkChain (P 0) e₀ ≠ 0; rw [hp0]; exact one_ne_zero
        · exact hp1
      rw [huniv]; rfl
    have := hch1 e₀; omega
  · push Not at hp1
    have hP1_ge : 1 ≤ multigraphPathFamilyCharge P e₀ := by
      rw [multigraphPathFamilyCharge_def]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ 0, by rw [hp0]; exact one_ne_zero⟩⟩
    have hB0 : multigraphCharge B e₀ = 0 := by have := hch1 e₀; omega
    have hall0 : ∀ b ∈ B, b.1 e₀ = 0 := by
      rw [multigraphCharge_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hB0
      intro b hb
      by_contra hne
      exact hB0 hb hne
    have hd_mem : multigraphWalkChain (P 0) + multigraphWalkChain (P 1) ∈
        multigraphCycleSpace H := by
      rw [mem_multigraphCycleSpace_iff, map_add]
      ext v
      simp [multigraphBoundary_multigraphWalkChain, CharTwo.add_self_eq_zero]
    let d : multigraphCycleSpace H := ⟨_, hd_mem⟩
    have hd_span : d ∈ Submodule.span (ZMod 2) (B : Set (multigraphCycleSpace H)) := by
      rw [hB.2]; trivial
    have hd_zero : d.1 e₀ = 0 :=
      Submodule.span_induction (p := fun c _ ↦ c.1 e₀ = 0)
        (fun b hb ↦ hall0 b hb) rfl
        (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
        (fun _ _ _ h1 ↦ by simp [h1]) hd_span
    have hd_one : d.1 e₀ = 1 := by
      change multigraphWalkChain (P 0) e₀ + multigraphWalkChain (P 1) e₀ = 1
      rw [hp0, hp1, add_zero]
    exact one_ne_zero (hd_one.symm.trans hd_zero)

/-- For any finite simple graph `H` with distinct reachable terminals `s ≠ t`,
`2 ≤ augmentedBasisNumber H s t 2`. -/
theorem two_le_augmentedBasisNumber_two {W : Type*} [Finite W] {H : SimpleGraph W} {s t : W}
    (hreach : H.Reachable s t) (hst : s ≠ t) :
    2 ≤ augmentedBasisNumber H s t 2 := by
  rw [augmentedBasisNumber_eq_augmentedMultigraphBasisNumber_ofSimpleGraph]
  exact two_le_augmentedMultigraphBasisNumber_two
    ((SimpleGraph.reachable_ofSimpleGraph_iff H s t).mpr hreach) hst

/-- Outer-cycle `ℓ`-augmented basis-number bound: if `(H, ν, γ)` has outer cycle `C`
containing distinct terminals `s ≠ t`, then for every `ℓ : ℕ`,
`augmentedBasisNumber H s t ℓ ≤ max 2 (1 + (ℓ + 1) / 2)`. -/
theorem augmentedBasisNumber_le_of_isOuterCycleDrawing {W : Type*} [Finite W] {H : SimpleGraph W}
    {ν : W → ℂ} {γ : ∀ ⦃u v : W⦄, H.Adj u v → _root_.Path (ν u) (ν v)} {C : List W}
    (hOut : ChenYuPlanar.IsOuterCycleDrawing H ν γ C) {s t : W}
    (hs : s ∈ C) (ht : t ∈ C) (hst : s ≠ t) (ℓ : ℕ) :
    augmentedBasisNumber H s t ℓ ≤ max 2 (1 + (ℓ + 1) / 2) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  rw [augmentedBasisNumber_eq_augmentedMultigraphBasisNumber_ofSimpleGraph]
  obtain ⟨P₁, P₂, hP₁, hP₂, _, _, hcovE, hdisjE⟩ := hOut.cycle.split_at hs ht hst
  let B := facialBasis hOut.drawing
  have hB2 : IsKBasis H 2 B := (isKBasis_two_facialBasis hOut.drawing).1
  have hB_outer : ∀ e : H.edgeFinset, e.1 ∈ ChenYuPlanar.cycleEdgeSet C → edgeCharge B e = 1 :=
    (edgeCharge_facialBasis_of_isOuterCycleDrawing hOut).2
  let B' := B.map (cycleSpaceOfSimpleGraphEquiv H).toEquiv.toEmbedding
  have hB'_basis : IsMultigraphCycleBasis (Graph.ofSimpleGraph H) B' :=
    ((isKBasis_iff_isMultigraphKBasis_ofSimpleGraph H 2 B).mp hB2).1
  let P : Fin ℓ → H.Walk s t := fun i ↦ if i.1 < ℓ / 2 then P₁ else P₂
  let P' : Fin ℓ → (Graph.ofSimpleGraph H).Walk s t := fun i ↦ (P i).toGraph
  have hP' : ∀ i : Fin ℓ, (P' i).IsPath := fun i ↦ by
    refine (SimpleGraph.Walk.isPath_toGraph_iff (P i)).mpr ?_
    dsimp only [P]
    split_ifs
    · exact hP₁
    · exact hP₂
  refine augmentedMultigraphBasisNumber_le_of_isAugmented ⟨hB'_basis, hP', fun f ↦ ?_⟩
  let e : H.edgeFinset := ⟨f.1, H.mem_edgeFinset.mpr f.2⟩
  have hchB : multigraphCharge B' f = edgeCharge B e :=
    multigraphCharge_map_cycleSpaceOfSimpleGraphEquiv H B e
  rw [hchB, multigraphPathFamilyCharge_eq_card_mem_edges hP' f]
  have hedges_eq : ∀ i : Fin ℓ, (P' i).edges = (P i).edges :=
    fun i ↦ SimpleGraph.Walk.edges_toGraph (P i)
  simp_rw [hedges_eq]
  by_cases hf1 : f.1 ∈ P₁.edges
  · have hf2 : f.1 ∉ P₂.edges := hdisjE f.1 hf1
    have hfC : e.1 ∈ ChenYuPlanar.cycleEdgeSet C := (hcovE f.1).mpr (Or.inl hf1)
    rw [hB_outer e hfC]
    have hfilt_le : (Finset.univ.filter fun i : Fin ℓ ↦ f.1 ∈ (P i).edges).card ≤ ℓ / 2 := by
      let S₁ : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ ↦ i.1 < ℓ / 2
      have hsub : (Finset.univ.filter fun i : Fin ℓ ↦ f.1 ∈ (P i).edges) ⊆ S₁ := by
        intro i hi
        have hmem := (Finset.mem_filter.mp hi).2
        dsimp only [P] at hmem
        split_ifs at hmem with hlt
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        · exact (hf2 hmem).elim
      have hS₁_le : S₁.card ≤ (Finset.range (ℓ / 2)).card := by
        refine Finset.card_le_card_of_injOn (fun i ↦ i.1) (fun i hi ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h)
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      rw [Finset.card_range] at hS₁_le
      exact (Finset.card_le_card hsub).trans hS₁_le
    omega
  · by_cases hf2 : f.1 ∈ P₂.edges
    · have hfC : e.1 ∈ ChenYuPlanar.cycleEdgeSet C := (hcovE f.1).mpr (Or.inr hf2)
      rw [hB_outer e hfC]
      have hfilt_le :
          (Finset.univ.filter fun i : Fin ℓ ↦ f.1 ∈ (P i).edges).card ≤ ℓ - ℓ / 2 := by
        let S₂ : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ ↦ ¬ i.1 < ℓ / 2
        have hsub : (Finset.univ.filter fun i : Fin ℓ ↦ f.1 ∈ (P i).edges) ⊆ S₂ := by
          intro i hi
          have hmem := (Finset.mem_filter.mp hi).2
          dsimp only [P] at hmem
          split_ifs at hmem with hlt
          · exact (hf1 hmem).elim
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        have hS₂_le : S₂.card ≤ (Finset.range (ℓ - ℓ / 2)).card := by
          refine Finset.card_le_card_of_injOn (fun i ↦ i.1 - ℓ / 2) (fun i hi ↦ ?_)
            (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
          · have hge : ¬ i.1 < ℓ / 2 := (Finset.mem_filter.mp hi).2
            have hi_lt : i.1 < ℓ := i.2
            dsimp only
            exact Finset.mem_range.mpr (by omega)
          · have hge₁ : ¬ i₁.1 < ℓ / 2 := (Finset.mem_filter.mp hi₁).2
            have hge₂ : ¬ i₂.1 < ℓ / 2 := (Finset.mem_filter.mp hi₂).2
            have hi₁_lt : i₁.1 < ℓ := i₁.2
            have hi₂_lt : i₂.1 < ℓ := i₂.2
            dsimp only at h
            exact Fin.ext (by omega)
        rw [Finset.card_range] at hS₂_le
        exact (Finset.card_le_card hsub).trans hS₂_le
      omega
    · have hemp : (Finset.univ.filter fun i : Fin ℓ ↦ f.1 ∈ (P i).edges) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hmem
        dsimp only [P] at hmem
        split_ifs at hmem
        · exact hf1 hmem
        · exact hf2 hmem
      rw [hemp, Finset.card_empty, add_zero]
      exact (hB2.2 e).trans (le_max_left 2 _)

/-- Exact `2`-augmented basis number on an outer-cycle drawing: if `(H, ν, γ)` has outer cycle
`C` containing distinct terminals `s ≠ t`, then `augmentedBasisNumber H s t 2 = 2`. -/
theorem augmentedBasisNumber_two_eq_two_of_isOuterCycleDrawing {W : Type*} [Finite W]
    {H : SimpleGraph W} {ν : W → ℂ} {γ : ∀ ⦃u v : W⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    {C : List W} (hOut : ChenYuPlanar.IsOuterCycleDrawing H ν γ C) {s t : W}
    (hs : s ∈ C) (ht : t ∈ C) (hst : s ≠ t) :
    augmentedBasisNumber H s t 2 = 2 := by
  have hle : augmentedBasisNumber H s t 2 ≤ 2 := by
    simpa using augmentedBasisNumber_le_of_isOuterCycleDrawing hOut hs ht hst 2
  obtain ⟨P₁, _, _, _, _, _, _, _⟩ := hOut.cycle.split_at hs ht hst
  exact le_antisymm hle (two_le_augmentedBasisNumber_two ⟨P₁⟩ hst)

private lemma exists_outerCycle_with_terminals {W : Type*} [Finite W] {H : SimpleGraph W}
    {ν : W → ℂ} {γ : ∀ ⦃u v : W⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (h2 : H.IsVertexConnected 2) (hD : H.IsPlanarDrawing ν γ) {s t : W}
    (hs : ν s ∈ frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hD)))
    (ht : ν t ∈ frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hD))) :
    ∃ C : List W, ChenYuPlanar.IsOuterCycleDrawing H ν γ C ∧ s ∈ C ∧ t ∈ C := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨C, hOut⟩ := ChenYuPlanar.exists_isOuterCycleDrawing h2 hD
  have hface : SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hD) =
      TauCeti.jordanOutside (ChenYuPlanar.cycleCurve ν γ C) :=
    (edgeCharge_facialBasis_of_isOuterCycleDrawing hOut).1
  have hfr : frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hD)) =
      ChenYuPlanar.cycleCurve ν γ C := by
    rw [hface, hOut.isJordanCurve.frontier_jordanOutside]
  rw [hfr, ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff hD hOut.cycle] at hs ht
  exact ⟨C, hOut, hs, ht⟩

/-- $\ell$-augmented basis-number bound for `2`-connected plane graphs: if `H` is
`2`-vertex-connected with planar drawing `hD` and distinct outer-face terminals `s ≠ t`, then
`augmentedBasisNumber H s t ℓ ≤ max 2 (1 + (ℓ + 1) / 2)`. -/
theorem augmentedBasisNumber_le_of_isVertexConnected_two {W : Type*} [Finite W]
    {H : SimpleGraph W} {ν : W → ℂ} {γ : ∀ ⦃u v : W⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (h2 : H.IsVertexConnected 2) (hD : H.IsPlanarDrawing ν γ) {s t : W}
    (hs : ν s ∈ frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hD)))
    (ht : ν t ∈ frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hD)))
    (hst : s ≠ t) (ℓ : ℕ) :
    augmentedBasisNumber H s t ℓ ≤ max 2 (1 + (ℓ + 1) / 2) := by
  obtain ⟨C, hOut, hsC, htC⟩ := exists_outerCycle_with_terminals h2 hD hs ht
  exact augmentedBasisNumber_le_of_isOuterCycleDrawing hOut hsC htC hst ℓ

/-- Exact `2`-augmented basis number for `2`-connected plane graphs: if `H` is
`2`-vertex-connected with planar drawing `hD` and distinct outer-face terminals `s ≠ t`, then
`augmentedBasisNumber H s t 2 = 2`. -/
theorem augmentedBasisNumber_two_eq_two_of_isVertexConnected_two {W : Type*} [Finite W]
    {H : SimpleGraph W} {ν : W → ℂ} {γ : ∀ ⦃u v : W⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (h2 : H.IsVertexConnected 2) (hD : H.IsPlanarDrawing ν γ) {s t : W}
    (hs : ν s ∈ frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hD)))
    (ht : ν t ∈ frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hD)))
    (hst : s ≠ t) :
    augmentedBasisNumber H s t 2 = 2 := by
  obtain ⟨C, hOut, hsC, htC⟩ := exists_outerCycle_with_terminals h2 hD hs ht
  exact augmentedBasisNumber_two_eq_two_of_isOuterCycleDrawing hOut hsC htC hst

/-- Replacing an edge `s(u, v)` of any finite simple graph `G` by an outer-cycle planar graph
`(H, ν, γ, C)` at distinct outer-cycle terminals `s ≠ t` satisfies
`basisNumber (replaceSimpleEdge G u v H s t) ≤ max (basisNumber G) 2`. -/
theorem basisNumber_replaceSimpleEdge_le_max_two_of_isOuterCycleDrawing {V W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    {H : SimpleGraph W} {ν : W → ℂ} {γ : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν a) (ν b)}
    {C : List W} (hOut : ChenYuPlanar.IsOuterCycleDrawing H ν γ C) {s t : W}
    (hs : s ∈ C) (ht : t ∈ C) (hst : s ≠ t) :
    basisNumber (replaceSimpleEdge G u v H s t) ≤ max (basisNumber G) 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨BG, hBG⟩ := exists_isKBasis_basisNumber G
  obtain ⟨P₁, _, _, _, _, _, _, _⟩ := hOut.cycle.split_at hs ht hst
  let eG : G.edgeFinset := ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
  have hrep := basisNumber_replaceSimpleEdge_le huv ⟨P₁⟩ hst hBG
  have hℓ_le : edgeCharge BG eG ≤ basisNumber G := hBG.2 eG
  have haug := augmentedBasisNumber_le_of_isOuterCycleDrawing hOut hs ht hst (edgeCharge BG eG)
  calc basisNumber (replaceSimpleEdge G u v H s t)
      ≤ max (basisNumber G) (augmentedBasisNumber H s t (edgeCharge BG eG)) := hrep
    _ ≤ max (basisNumber G) (max 2 (1 + (edgeCharge BG eG + 1) / 2)) := max_le_max_left _ haug
    _ ≤ max (basisNumber G) 2 := by omega

/-- Replacing an edge `s(u, v)` of `G` by a `2`-vertex-connected planar graph `H` at distinct
outer-face terminals `s ≠ t` satisfies
`basisNumber (replaceSimpleEdge G u v H s t) ≤ max (basisNumber G) 2`. -/
theorem basisNumber_replaceSimpleEdge_le_max_two_of_isVertexConnected_two {V W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    {H : SimpleGraph W} {ν : W → ℂ} {γ : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν a) (ν b)}
    (h2 : H.IsVertexConnected 2) (hD : H.IsPlanarDrawing ν γ) {s t : W}
    (hs : ν s ∈ frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hD)))
    (ht : ν t ∈ frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hD)))
    (hst : s ≠ t) :
    basisNumber (replaceSimpleEdge G u v H s t) ≤ max (basisNumber G) 2 := by
  obtain ⟨C, hOut, hsC, htC⟩ := exists_outerCycle_with_terminals h2 hD hs ht
  exact basisNumber_replaceSimpleEdge_le_max_two_of_isOuterCycleDrawing huv hOut hsC htC hst

private lemma walk_mem_support_of_inc {α β : Type*} {M : Graph α β} :
    ∀ {x y : α} (q : M.Walk x y) {e : β} {v : α},
      e ∈ q.edges → M.Inc e v → v ∈ q.support
  | _, _, .nil, _, _, he, _ => by simp at he
  | x, _, @Graph.Walk.cons _ _ _ _ z _ f h q, e, v, he, hinc => by
    rw [Graph.Walk.edges_cons] at he
    rw [Graph.Walk.support_cons]
    rcases List.mem_cons.mp he with rfl | heq
    · rcases hinc.eq_or_eq_of_isLink h with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x q.start_mem_support
    · exact List.mem_cons_of_mem x (walk_mem_support_of_inc q heq hinc)

private lemma cycle_eq_zero_of_subset_isPath {α β : Type*} {M : Graph α β} [Finite E(M)] :
    ∀ {x y : α} (p : M.Walk x y), p.IsPath →
      ∀ b : multigraphCycleSpace M, (∀ e : E(M), b.1 e ≠ 0 → e.1 ∈ p.edges) → b = 0
  | _, _, .nil, _, b, hsub => by
    ext e
    by_contra hne
    have hm := hsub e hne
    rw [Graph.Walk.edges_nil] at hm
    exact List.not_mem_nil hm
  | x, _, @Graph.Walk.cons _ _ _ _ z _ f h q, hp, b, hsub => by
    classical
    let _ : Fintype E(M) := Fintype.ofFinite E(M)
    obtain ⟨hq, hx_notMem⟩ := (Graph.Walk.isPath_cons f h q).mp hp
    have hxz : x ≠ z := fun hEq ↦ hx_notMem (hEq ▸ q.start_mem_support)
    have hnl_f : M.IsNonloopAt f x := ⟨z, hxz.symm, h⟩
    have hb_f : b.1 ⟨f, h.edge_mem⟩ = 0 := by
      have hbnd : multigraphBoundary M b.1 ⟨x, h.left_mem⟩ = 0 := by
        rw [(mem_multigraphCycleSpace_iff M b.1).mp b.2, Pi.zero_apply]
      rw [multigraphBoundary_apply] at hbnd
      have hsingle : (∑ e : E(M), if M.IsNonloopAt e.1 x then b.1 e else 0) =
          b.1 ⟨f, h.edge_mem⟩ := by
        rw [Finset.sum_eq_single ⟨f, h.edge_mem⟩]
        · exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hnl_f).elim
        · intro e _ hne_e
          by_cases hbe : b.1 e = 0
          · simp [hbe]
          · have heq_mem : e.1 ∈ q.edges := by
              have hm := hsub e hbe
              rw [Graph.Walk.edges_cons] at hm
              rcases List.mem_cons.mp hm with he_f | he_q
              · exact (hne_e (Subtype.ext he_f)).elim
              · exact he_q
            have hnot_nl : ¬ M.IsNonloopAt e.1 x := fun hnl ↦
              hx_notMem (walk_mem_support_of_inc q heq_mem hnl.inc)
            exact ite_eq_right_iff.mpr fun hnl ↦ (hnot_nl hnl).elim
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      exact hsingle.symm.trans hbnd
    refine cycle_eq_zero_of_subset_isPath q hq b fun e hbe ↦ ?_
    have hm := hsub e hbe
    rw [Graph.Walk.edges_cons] at hm
    rcases List.mem_cons.mp hm with he_f | he_q
    · exact (hbe ((Subtype.ext he_f : e = ⟨f, h.edge_mem⟩) ▸ hb_f)).elim
    · exact he_q

/-- **Theta-subgraph `2`-lower-bound**: if a finite multigraph `M` contains three pairwise
edge-disjoint paths between distinct vertices `x ≠ y`, then `2 ≤ multigraphBasisNumber M`. -/
theorem two_le_multigraphBasisNumber_of_three_edge_disjoint_paths {α β : Type*} {M : Graph α β}
    [Finite V(M)] [Finite E(M)] {x y : α} (hxy : x ≠ y) {p₁ p₂ p₃ : M.Walk x y}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath)
    (h12 : ∀ e, e ∈ p₁.edges → e ∉ p₂.edges)
    (h23 : ∀ e, e ∈ p₂.edges → e ∉ p₃.edges)
    (h13 : ∀ e, e ∈ p₁.edges → e ∉ p₃.edges) :
    2 ≤ multigraphBasisNumber M := by
  classical
  let _ : Fintype E(M) := Fintype.ofFinite E(M)
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hlt
  have hle1 : multigraphBasisNumber M ≤ 1 := by omega
  obtain ⟨B, hB, hch⟩ := multigraphBasisNumber_le_iff_exists_kBasis.mp hle1
  have huniq : ∀ {b₁ b₂ : B} {e : E(M)}, b₁.1.1 e ≠ 0 → b₂.1.1 e ≠ 0 → b₁ = b₂ := by
    intro b₁ b₂ e h1 h2
    by_contra hne
    have hcard : 2 ≤ multigraphCharge B e := by
      rw [multigraphCharge_def]
      have hpair : ({b₁.1, b₂.1} : Finset (multigraphCycleSpace M)) ⊆
          B.filter (fun c ↦ c.1 e ≠ 0) := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact Finset.mem_filter.mpr ⟨b₁.2, h1⟩
        · rw [Finset.mem_singleton.mp hc']
          exact Finset.mem_filter.mpr ⟨b₂.2, h2⟩
      have hne' : b₁.1 ≠ b₂.1 := fun h ↦ hne (Subtype.ext h)
      simpa [Finset.card_pair hne'] using Finset.card_le_card hpair
    have := hch e; omega
  have hsp_range :
      ⊤ ≤ Submodule.span (ZMod 2) (Set.range ((↑) : B → multigraphCycleSpace M)) := by
    rw [Subtype.range_coe, hB.2]
  let bBasis : Module.Basis B (ZMod 2) (multigraphCycleSpace M) :=
    Module.Basis.mk hB.1 hsp_range
  have hbBasis_apply : ∀ b : B, bBasis b = b.1 :=
    fun b ↦ congrFun (Module.Basis.coe_mk hB.1 hsp_range) b
  have hcoord : ∀ (c : multigraphCycleSpace M) (b₀ : B) (e : E(M)),
      b₀.1.1 e ≠ 0 → c.1 e = bBasis.repr c b₀ := by
    intro c b₀ e hb₀e
    have hrepr := congrArg (fun d : multigraphCycleSpace M ↦ d.1 e) (bBasis.sum_repr c).symm
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul] at hrepr
    rw [hrepr, Finset.sum_eq_single b₀]
    · rw [hbBasis_apply]
      rcases zmod2_eq_zero_or_one (b₀.1.1 e) with h0 | h1
      · exact (hb₀e h0).elim
      · rw [h1, mul_one]
    · intro b _ hne
      rw [hbBasis_apply]
      have hb0 : b.1.1 e = 0 := by
        by_contra hne0
        exact hne (huniq hne0 hb₀e)
      rw [hb0, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_univ b₀)).elim
  have hc12_mem : multigraphWalkChain p₁ + multigraphWalkChain p₂ ∈ multigraphCycleSpace M := by
    rw [mem_multigraphCycleSpace_iff, map_add]
    ext v; simp [multigraphBoundary_multigraphWalkChain, CharTwo.add_self_eq_zero]
  have hc23_mem : multigraphWalkChain p₂ + multigraphWalkChain p₃ ∈ multigraphCycleSpace M := by
    rw [mem_multigraphCycleSpace_iff, map_add]
    ext v; simp [multigraphBoundary_multigraphWalkChain, CharTwo.add_self_eq_zero]
  let c₁₂ : multigraphCycleSpace M := ⟨_, hc12_mem⟩
  let c₂₃ : multigraphCycleSpace M := ⟨_, hc23_mem⟩
  obtain ⟨e₂, he₂⟩ := walk_nonempty_edges_of_ne p₂ hxy
  have hc12_e₂ : c₁₂.1 e₂ = 1 := by
    change multigraphWalkChain p₁ e₂ + multigraphWalkChain p₂ e₂ = 1
    rw [multigraphWalkChain_apply_of_isTrail hp₁.isTrail,
      multigraphWalkChain_apply_of_isTrail hp₂.isTrail]
    have hnot1 : e₂.1 ∉ p₁.edges := fun h1 ↦ h12 e₂.1 h1 he₂
    simp [hnot1, he₂]
  have hc23_e₂ : c₂₃.1 e₂ = 1 := by
    change multigraphWalkChain p₂ e₂ + multigraphWalkChain p₃ e₂ = 1
    rw [multigraphWalkChain_apply_of_isTrail hp₂.isTrail,
      multigraphWalkChain_apply_of_isTrail hp₃.isTrail]
    have hnot3 : e₂.1 ∉ p₃.edges := h23 e₂.1 he₂
    simp [he₂, hnot3]
  have hex_b₀ : ∃ b₀ : B, b₀.1.1 e₂ ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hrepr := congrArg (fun d : multigraphCycleSpace M ↦ d.1 e₂) (bBasis.sum_repr c₁₂).symm
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul, hbBasis_apply] at hrepr
    have hsum0 : (∑ b : B, bBasis.repr c₁₂ b * b.1.1 e₂) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by rw [hall0 b, mul_zero]
    exact one_ne_zero (hc12_e₂.symm.trans (hrepr.trans hsum0))
  obtain ⟨b₀, hb₀_e₂⟩ := hex_b₀
  have hr12 : bBasis.repr c₁₂ b₀ = 1 := (hcoord c₁₂ b₀ e₂ hb₀_e₂).symm.trans hc12_e₂
  have hr23 : bBasis.repr c₂₃ b₀ = 1 := (hcoord c₂₃ b₀ e₂ hb₀_e₂).symm.trans hc23_e₂
  have hsub_p₂ : ∀ e : E(M), b₀.1.1 e ≠ 0 → e.1 ∈ p₂.edges := by
    intro e hbe
    have he12 : c₁₂.1 e = 1 := (hcoord c₁₂ b₀ e hbe).trans hr12
    have he23 : c₂₃.1 e = 1 := (hcoord c₂₃ b₀ e hbe).trans hr23
    change multigraphWalkChain p₁ e + multigraphWalkChain p₂ e = 1 at he12
    change multigraphWalkChain p₂ e + multigraphWalkChain p₃ e = 1 at he23
    rw [multigraphWalkChain_apply_of_isTrail hp₁.isTrail,
      multigraphWalkChain_apply_of_isTrail hp₂.isTrail] at he12
    rw [multigraphWalkChain_apply_of_isTrail hp₂.isTrail,
      multigraphWalkChain_apply_of_isTrail hp₃.isTrail] at he23
    by_contra hnot2
    have hm1 : e.1 ∈ p₁.edges := by
      by_contra hnot1; simp [hnot1, hnot2] at he12
    have hm3 : e.1 ∈ p₃.edges := by
      by_contra hnot3; simp [hnot2, hnot3] at he23
    exact h13 e.1 hm1 hm3
  have hb₀_zero : b₀.1 = 0 := cycle_eq_zero_of_subset_isPath p₂ hp₂ b₀.1 hsub_p₂
  exact hb₀_e₂ (by rw [hb₀_zero]; rfl)

private lemma two_le_basisNumber_replaceSimpleEdge_of_not_isBridge {V W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (hnb : ¬ G.IsBridge s(u, v)) {H : SimpleGraph W} {ν : W → ℂ}
    {γ : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν a) (ν b)} {C : List W}
    (hOut : ChenYuPlanar.IsOuterCycleDrawing H ν γ C) {s t : W}
    (hs : s ∈ C) (ht : t ∈ C) (hst : s ≠ t) :
    2 ≤ basisNumber (replaceSimpleEdge G u v H s t) := by
  let M := replaceSimpleEdge G u v H s t
  rw [basisNumber_eq_multigraphBasisNumber_ofSimpleGraph M]
  have hreach_del : (G.deleteEdges {s(u, v)}).Reachable u v :=
    not_not.mp ((SimpleGraph.isBridge_iff (G := G)).not.mp hnb)
  obtain ⟨Q₀, hQ₀⟩ := hreach_del.exists_isPath
  obtain ⟨P₁, P₂, hP₁, hP₂, _, _, _, hdisjE⟩ := hOut.cycle.split_at hs ht hst
  let homL : G.deleteEdges {s(u, v)} →g M :=
    { toFun := Sum.inl
      map_rel' := fun {a b} hab ↦ by
        rw [SimpleGraph.deleteEdges_adj, mem_singleton_iff] at hab
        exact ⟨fun h ↦ hab.1.ne (Sum.inl_injective h), Or.inl ⟨a, b, rfl, rfl, hab.2, hab.1⟩⟩ }
  let φR := replaceEmbedRight u v s t
  have hφR_inj : Injective φR := replaceEmbedRight_injective huv.ne hst
  let homR : H →g M :=
    { toFun := φR
      map_rel' := fun {a b} hab ↦
        ⟨fun h ↦ hab.ne (hφR_inj h), Or.inr ⟨a, b, rfl, rfl, hab⟩⟩ }
  let q₃ : M.Walk (Sum.inl u) (Sum.inl v) := Q₀.map homL
  have hφs : φR s = Sum.inl u := replaceEmbedRight_left u v s t
  have hφt : φR t = Sum.inl v := replaceEmbedRight_right u v hst
  let q₁ : M.Walk (Sum.inl u) (Sum.inl v) := (P₁.map homR).copy hφs hφt
  let q₂ : M.Walk (Sum.inl u) (Sum.inl v) := (P₂.map homR).copy hφs hφt
  have hq₁ : q₁.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy, Walk.support_map]
    exact hP₁.support_nodup.map hφR_inj
  have hq₂ : q₂.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy, Walk.support_map]
    exact hP₂.support_nodup.map hφR_inj
  have hq₃ : q₃.IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact hQ₀.support_nodup.map Sum.inl_injective
  have hdisj_lr : ∀ {P : H.Walk s t} {e : Sym2 (V ⊕ {z : W // z ≠ s ∧ z ≠ t})},
      e ∈ (P.map homR).edges → e ∉ q₃.edges := by
    intro P e heR heL
    rw [Walk.edges_map, List.mem_map] at heR heL
    obtain ⟨fH, hfH, rfl⟩ := heR
    obtain ⟨fG, hfG, hEq⟩ := heL
    have hfH_adj : fH ∈ H.edgeSet := P.edges_subset_edgeSet hfH
    have hfG_adj : fG ∈ (G.deleteEdges {s(u, v)}).edgeSet := Q₀.edges_subset_edgeSet hfG
    induction fH using Sym2.ind with | _ a₂ b₂ =>
    induction fG using Sym2.ind with | _ a₁ b₁ =>
    rw [SimpleGraph.edgeSet_deleteEdges, mem_sdiff, mem_singleton_iff] at hfG_adj
    have hab₂ : H.Adj a₂ b₂ := hfH_adj
    have hcase : ∀ {x y : V} {p q : W}, s(x, y) ≠ s(u, v) → H.Adj p q →
        Sum.inl x = φR p → Sum.inl y = φR q → False := by
      intro x y p q hne' hpq hp hq
      by_cases hps : p = s
      · rw [hps, hφs] at hp
        have hxu : x = u := Sum.inl_injective hp
        by_cases hqs : q = s
        · exact hpq.ne (hps.trans hqs.symm)
        · by_cases hqt : q = t
          · rw [hqt, hφt] at hq
            exact hne' (by rw [hxu, Sum.inl_injective hq])
          · dsimp only [φR] at hq
            rw [replaceEmbedRight_of_ne u v hqs hqt] at hq; exact nomatch hq
      · by_cases hpt : p = t
        · rw [hpt, hφt] at hp
          have hxv : x = v := Sum.inl_injective hp
          by_cases hqs : q = s
          · rw [hqs, hφs] at hq
            exact hne' (by rw [hxv, Sum.inl_injective hq, Sym2.eq_swap])
          · by_cases hqt : q = t
            · exact hpq.ne (hpt.trans hqt.symm)
            · dsimp only [φR] at hq
              rw [replaceEmbedRight_of_ne u v hqs hqt] at hq; exact nomatch hq
        · dsimp only [φR] at hp
          rw [replaceEmbedRight_of_ne u v hps hpt] at hp; exact nomatch hp
    change s(Sum.inl a₁, Sum.inl b₁) = s(φR a₂, φR b₂) at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcase hfG_adj.2 hab₂ h1 h2
    · exact hcase hfG_adj.2 hab₂.symm h1 h2
  have h12 : ∀ e, e ∈ q₁.toGraph.edges → e ∉ q₂.toGraph.edges := by
    intro e he1 he2
    rw [SimpleGraph.Walk.edges_toGraph, Walk.edges_copy, Walk.edges_map, List.mem_map] at he1 he2
    obtain ⟨f₁, hf₁, rfl⟩ := he1
    obtain ⟨f₂, hf₂, hEq⟩ := he2
    have hf_eq : f₁ = f₂ := Sym2.map.injective hφR_inj hEq.symm
    exact hdisjE f₁ hf₁ (hf_eq ▸ hf₂)
  have h23 : ∀ e, e ∈ q₂.toGraph.edges → e ∉ q₃.toGraph.edges := by
    intro e he2 he3
    rw [SimpleGraph.Walk.edges_toGraph, Walk.edges_copy] at he2
    rw [SimpleGraph.Walk.edges_toGraph] at he3
    exact hdisj_lr he2 he3
  have h13 : ∀ e, e ∈ q₁.toGraph.edges → e ∉ q₃.toGraph.edges := by
    intro e he1 he3
    rw [SimpleGraph.Walk.edges_toGraph, Walk.edges_copy] at he1
    rw [SimpleGraph.Walk.edges_toGraph] at he3
    exact hdisj_lr he1 he3
  exact two_le_multigraphBasisNumber_of_three_edge_disjoint_paths
    (fun h ↦ huv.ne (Sum.inl_injective h))
    ((SimpleGraph.Walk.isPath_toGraph_iff q₁).mpr hq₁)
    ((SimpleGraph.Walk.isPath_toGraph_iff q₂).mpr hq₂)
    ((SimpleGraph.Walk.isPath_toGraph_iff q₃).mpr hq₃) h12 h23 h13

/-- Sharp equality for replacing a non-bridge edge `s(u, v)` when `basisNumber G ≤ 2`
(outer-cycle form): if `basisNumber G ≤ 2` and `s(u, v)` is not a bridge of `G`, then replacing
`s(u, v)` by an outer-cycle planar graph `(H, ν, γ, C)` at distinct outer-cycle terminals `s ≠ t`
satisfies `basisNumber (replaceSimpleEdge G u v H s t) = max (basisNumber G) 2`. -/
theorem basisNumber_replaceSimpleEdge_eq_max_two_of_isOuterCycleDrawing {V W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (hnb : ¬ G.IsBridge s(u, v)) (hb : basisNumber G ≤ 2)
    {H : SimpleGraph W} {ν : W → ℂ} {γ : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν a) (ν b)}
    {C : List W} (hOut : ChenYuPlanar.IsOuterCycleDrawing H ν γ C) {s t : W}
    (hs : s ∈ C) (ht : t ∈ C) (hst : s ≠ t) :
    basisNumber (replaceSimpleEdge G u v H s t) = max (basisNumber G) 2 := by
  have hle := basisNumber_replaceSimpleEdge_le_max_two_of_isOuterCycleDrawing huv hOut hs ht hst
  have hge := two_le_basisNumber_replaceSimpleEdge_of_not_isBridge huv hnb hOut hs ht hst
  omega

/-- Sharp equality for replacing a non-bridge edge `s(u, v)` when `basisNumber G ≤ 2`
(`2`-connected outer-face form): if `basisNumber G ≤ 2` and `s(u, v)` is not a bridge of `G`, then
replacing `s(u, v)` by a `2`-vertex-connected planar graph `H` at distinct outer-face terminals
`s ≠ t` satisfies `basisNumber (replaceSimpleEdge G u v H s t) = max (basisNumber G) 2`. -/
theorem basisNumber_replaceSimpleEdge_eq_max_two_of_isVertexConnected_two {V W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (hnb : ¬ G.IsBridge s(u, v)) (hb : basisNumber G ≤ 2)
    {H : SimpleGraph W} {ν : W → ℂ} {γ : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν a) (ν b)}
    (h2 : H.IsVertexConnected 2) (hD : H.IsPlanarDrawing ν γ) {s t : W}
    (hs : ν s ∈ frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hD)))
    (ht : ν t ∈ frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hD)))
    (hst : s ≠ t) :
    basisNumber (replaceSimpleEdge G u v H s t) = max (basisNumber G) 2 := by
  obtain ⟨C, hOut, hsC, htC⟩ := exists_outerCycle_with_terminals h2 hD hs ht
  exact basisNumber_replaceSimpleEdge_eq_max_two_of_isOuterCycleDrawing huv hnb hb hOut hsC htC hst

/-- Bridge counterexample to universal equality in planar `2`-terminal edge replacement: for
`G = ⊤ : SimpleGraph (Fin 2)` (`K_2`, where `s(0, 1)` is a bridge and `basisNumber G = 0`) and
`H = ⊤ : SimpleGraph (Fin 3)` (`K_3`, `2`-vertex-connected and planar with terminals `0 ≠ 1` on its
outer cycle / outer face), replacing `s(0, 1)` by `H` yields a graph isomorphic to `K_3` of basis
number `1 < 2 = max (basisNumber G) 2`. -/
theorem exists_bridge_counterexample_replaceSimpleEdge :
    let G : SimpleGraph (Fin 2) := ⊤
    let H : SimpleGraph (Fin 3) := ⊤
    G.Adj 0 1 ∧ G.IsBridge s(0, 1) ∧ basisNumber G = 0 ∧ H.IsVertexConnected 2 ∧
      (∃ (ν : Fin 3 → ℂ) (γ : ∀ ⦃a b : Fin 3⦄, H.Adj a b → _root_.Path (ν a) (ν b))
          (C : List (Fin 3)) (hOut : ChenYuPlanar.IsOuterCycleDrawing H ν γ C),
        (0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C ∧
          ν 0 ∈ frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hOut.drawing)) ∧
          ν 1 ∈ frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hOut.drawing))) ∧
      basisNumber (replaceSimpleEdge G 0 1 H 0 1) = 1 ∧
      max (basisNumber G) 2 = 2 := by
  classical
  let G : SimpleGraph (Fin 2) := ⊤
  let H : SimpleGraph (Fin 3) := ⊤
  have hadjG : G.Adj 0 1 := by decide
  have hdel_bot : G.deleteEdges {s((0 : Fin 2), 1)} = ⊥ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [G, SimpleGraph.deleteEdges_adj]
  have hbrG : G.IsBridge s(0, 1) := by
    rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
    intro p
    by_contra hnot
    have hp_bot : (⊥ : SimpleGraph (Fin 2)).Reachable 0 1 := by
      rw [← hdel_bot]
      exact ⟨p.toDeleteEdges {s(0, 1)} fun e he hm ↦ by
        rw [mem_singleton_iff] at hm; exact hnot (hm ▸ he)⟩
    obtain ⟨q⟩ := hp_bot
    cases q with
    | cons h _ => exact False.elim h
  have hconnG : G.Connected :=
    SimpleGraph.Connected.mk fun a b ↦ by
      by_cases hab : a = b
      · subst hab; exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable hab
  have hedgeG_eq : G.edgeFinset = {s((0 : Fin 2), 1)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> simp [G]
  have hedgeG : G.edgeFinset.card = 1 := by
    rw [hedgeG_eq, Finset.card_singleton]
  have hcycG : G.cyclomaticNumber = 0 := by
    have h1 := hconnG.cyclomaticNumber_add_card_verts
    rw [hedgeG, Fintype.card_fin] at h1; omega
  have hbG : basisNumber G = 0 :=
    basisNumber_eq_zero_iff_isAcyclic.mpr (G.cyclomaticNumber_eq_zero_iff_isAcyclic.mp hcycG)
  have h2H : H.IsVertexConnected 2 := by
    rw [SimpleGraph.isVertexConnected_top_iff]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  have hcycH : H.cyclomaticNumber = 1 := SimpleGraph.cyclomaticNumber_completeGraph_fin_three
  have hbH_ne0 : basisNumber H ≠ 0 := by
    intro h0
    have hacyc := basisNumber_eq_zero_iff_isAcyclic.mp h0
    have h0' := H.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hacyc
    omega
  have hbH_le1 : basisNumber H ≤ 1 := by
    obtain ⟨BH, hBH⟩ := exists_isKBasis_basisNumber H
    have hcard1 : BH.card = 1 := hBH.1.card_eq.trans hcycH
    refine basisNumber_le_iff_exists_isKBasis.mpr ⟨BH, hBH.1, fun e ↦ ?_⟩
    rw [edgeCharge_def]
    exact (Finset.card_filter_le _ _).trans hcard1.le
  have hbH : basisNumber H = 1 := by omega
  have hPlanarH : H.IsTopologicallyPlanar :=
    (isTopologicallyPlanar_iff_basisNumber_le_two H).mpr (by omega)
  obtain ⟨ν, γ, hDH⟩ := SimpleGraph.isTopologicallyPlanar_iff.mp hPlanarH
  obtain ⟨C, hOut⟩ := ChenYuPlanar.exists_isOuterCycleDrawing h2H hDH
  have hallC : ∀ x : Fin 3, x ∈ C := by
    intro x
    by_contra hx
    have hnd : (x :: C).Nodup := List.nodup_cons.mpr ⟨hx, hOut.cycle.1⟩
    have hle := hnd.length_le_card
    have hge : 3 ≤ C.length := hOut.cycle.2.1
    rw [List.length_cons, Fintype.card_fin] at hle
    omega
  have hface : SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hOut.drawing) =
      TauCeti.jordanOutside (ChenYuPlanar.cycleCurve ν γ C) :=
    (edgeCharge_facialBasis_of_isOuterCycleDrawing hOut).1
  have hfr : frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hOut.drawing)) =
      ChenYuPlanar.cycleCurve ν γ C := by
    rw [hface, hOut.isJordanCurve.frontier_jordanOutside]
  have hfr0 : ν 0 ∈
      frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hOut.drawing)) := by
    rw [hfr, ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff hOut.drawing hOut.cycle]
    exact hallC 0
  have hfr1 : ν 1 ∈
      frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hOut.drawing)) := by
    rw [hfr, ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff hOut.drawing hOut.cycle]
    exact hallC 1
  let invV : (Fin 2 ⊕ {z : Fin 3 // z ≠ 0 ∧ z ≠ 1}) → Fin 3 := fun x ↦
    match x with
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr z => z.1
  let eqvV : Fin 3 ≃ (Fin 2 ⊕ {z : Fin 3 // z ≠ 0 ∧ z ≠ 1}) :=
    { toFun := replaceEmbedRight 0 1 0 1
      invFun := invV
      left_inv := fun a ↦ by
        fin_cases a
        · change invV (replaceEmbedRight 0 1 0 1 0) = 0
          rw [replaceEmbedRight_left]
        · change invV (replaceEmbedRight 0 1 0 1 1) = 1
          rw [replaceEmbedRight_right 0 1 (by decide : (0 : Fin 3) ≠ 1)]
        · change invV (replaceEmbedRight 0 1 0 1 2) = 2
          rw [replaceEmbedRight_of_ne 0 1 (by decide : (2 : Fin 3) ≠ 0)
            (by decide : (2 : Fin 3) ≠ 1)]
      right_inv := fun x ↦ by
        rcases x with a | ⟨z, hz0, hz1⟩
        · fin_cases a
          · exact replaceEmbedRight_left 0 1 0 1
          · exact replaceEmbedRight_right 0 1 (by decide : (0 : Fin 3) ≠ 1)
        · exact replaceEmbedRight_of_ne 0 1 hz0 hz1 }
  let isoGH : H ≃g replaceSimpleEdge G 0 1 H 0 1 :=
    { toEquiv := eqvV
      map_rel_iff' := fun {a b} ↦ by
        constructor
        · intro h
          exact eqvV.injective.ne_iff.mp h.1
        · intro hab
          exact ⟨eqvV.injective.ne hab, Or.inr ⟨a, b, rfl, rfl, hab⟩⟩ }
  have hbM : basisNumber (replaceSimpleEdge G 0 1 H 0 1) = 1 :=
    (basisNumber_congr isoGH.symm).trans hbH
  exact ⟨hadjG, hbrG, hbG, h2H, ⟨ν, γ, C, hOut, hallC 0, hallC 1, hfr0, hfr1⟩,
    hbM, by rw [hbG]; decide⟩

end PlanarEdgeReplacement

end Papers.arxiv_2412_18595
