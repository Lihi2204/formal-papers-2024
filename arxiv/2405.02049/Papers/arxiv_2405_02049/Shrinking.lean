/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Hylasová, Tomáš Kaiser, "Hypertree
   shrinking avoiding low degree vertices", arXiv:2405.02049v2,
   https://arxiv.org/abs/2405.02049v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02049.Tools

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypertree Shrinking Avoiding Low-Degree Vertices

Formalization of Section 4 (`\label{t:moje}`) and Section 1's Klimošová–Thomassé lemma
(`\label{l:KT}`) of Karolína Hylasová and Tomáš Kaiser, *Hypertree shrinking avoiding low degree
vertices* (`hypertrees.tex`), executing the paper's star-graph
monochromatic-replacement argument via
`Graph.exists_isRainbowSpanningTree_iff_of_connected_color_classes` (backed by
`Graph.exists_isRainbowSpanningTree_iff_of_monochromatic_reachable`) and
`Hypergraph.degree_div_orientation_forall`.

## Main declarations

- `Real.paper_div_two_le_intFloor_of_one_le`: elementary inequality `x / 2 ≤ ⌊x⌋` for `1 ≤ x`.
- `Graph.reachable_restrict_iff_of_connected_color_classes`,
  `Graph.componentCount_deleteEdges_eq_of_connected_color_classes`,
  `Graph.exists_isRainbowSpanningTree_iff_of_connected_color_classes`: replacing each monochromatic
  subgraph (e.g. a hyperedge clique in `G_H`) by any connected subgraph on the same vertex subset
  (e.g. an orientation star in `G(\vec H)`) preserves component counts after deleting any set of
  colors and hence preserves Suzuki's rainbow spanning tree criterion.
- `Hypergraph.Orientation.paper_starGraph_is_star`,
  `Hypergraph.Orientation.connected_induce_starGraph_restrict`,
  `Hypergraph.Orientation.paper_starGraph_exists_rainbowSpanningTree`,
  `Hypergraph.Orientation.paper_shrinking_tree_ge_indegree`: star-graph structure, existence of a
  rainbow spanning tree in `o.starGraph`, and extraction of a shrinking tree `T : Graph V (Sym2 V)`
  with `o.indegree v ≤ T.degree v` for all `v ∈ V(H)`.
- `Hypergraph.IsSparseHypertree.two_le_rank_of_two_le_order`: forcing `2 ≤ k` whenever a sparse
  hypertree has order at least `2` and all hyperedges of size at most `k`.
- `Hypergraph.hylasovaKaiser_shrinking`, `Hypergraph.hylasovaKaiser_shrinking_forall`,
  `Hypergraph.hylasovaKaiser_shrinking_maxRank`, `Hypergraph.hylasovaKaiser_shrinking_nat`:
  main theorem `\label{t:moje}` (`\label{eq:main}`, repaired with `2 ≤ H.order`).
- `Hypergraph.hylasovaKaiser_shrinking_all_orders`: unconditional all-order degree-preservation
  variant (`H.degree v / k ≤ T.degree v`, `⌊(H.degree v : ℝ) / k⌋ ≤ (T.degree v : ℤ)`, and
  `(H.degree v : ℝ) / (2 * k) ≤ (T.degree v : ℝ)` without `2 ≤ H.order`).
- `Hypergraph.klimosovaThomasse_shrinking`, `Hypergraph.klimosovaThomasse_shrinking_maxRank`,
  `Hypergraph.klimosovaThomasse_shrinking_forall`: Klimošová–Thomassé rank-`3` shrinking lemma
  `\label{l:KT}` (`d_H(v) / 100 ≤ d_T(v)` for all orders).

## Source correspondence

- `hypertrees.tex`:
  - Section 1 (`\label{l:KT}`, `lines 128–135`): `Hypergraph.klimosovaThomasse_shrinking`,
    `Hypergraph.klimosovaThomasse_shrinking_maxRank`,
    `Hypergraph.klimosovaThomasse_shrinking_forall`.
  - Section 1 & Section 4 (`\label{t:moje}`, `\label{eq:main}`, `lines 146–154`, `lines 352–356`):
    `Hypergraph.hylasovaKaiser_shrinking`, `Hypergraph.hylasovaKaiser_shrinking_forall`,
    `Hypergraph.hylasovaKaiser_shrinking_maxRank`, `Hypergraph.hylasovaKaiser_shrinking_nat`,
    `Hypergraph.hylasovaKaiser_shrinking_all_orders`, `Real.paper_div_two_le_intFloor_of_one_le`.
  - Section 4 (`lines 315–322`): `Hypergraph.Orientation.paper_starGraph_is_star`,
    `Hypergraph.Orientation.connected_induce_starGraph_restrict`.
  - Section 4 (`lines 323–339`): `Graph.reachable_restrict_iff_of_connected_color_classes`,
    `Graph.componentCount_deleteEdges_eq_of_connected_color_classes`,
    `Graph.exists_isRainbowSpanningTree_iff_of_connected_color_classes`.
  - Section 4 (`lines 340–350`):
    `Hypergraph.Orientation.paper_starGraph_exists_rainbowSpanningTree`,
    `Hypergraph.Orientation.paper_shrinking_tree_ge_indegree`.
-/

public section

namespace Papers.arxiv_2405_02049

namespace Real

/-- Elementary floor lower bound: for any real `x ≥ 1`, `x / 2 ≤ Int.floor x`. -/
theorem paper_div_two_le_intFloor_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    x / 2 ≤ (Int.floor x : ℝ) := by
  have h1 : (1 : ℝ) ≤ (Int.floor x : ℝ) := by
    exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hx)
  have hlt : x < (Int.floor x : ℝ) + 1 := Int.lt_floor_add_one x
  linarith

end Real

namespace Graph

open _root_.Graph

section ConnectedColorReplacement

private lemma reachable_restrict_of_connected_color_class {α β₁ β₂ ι : Type*}
    {G₁ : Graph α β₁} {G₂ : Graph α β₂} {c₁ : β₁ → ι} {c₂ : β₂ → ι}
    (hV : V(G₁) = V(G₂)) {S : Set α} {i : ι}
    (hsub₁ : ∀ (e : β₁) (x y : α), (G₁.restrict (c₁ ⁻¹' {i})).IsLink e x y → x ∈ S ∧ y ∈ S)
    (hconn₂ : S.Nonempty → ((G₂.restrict (c₂ ⁻¹' {i})).induce S).Connected)
    {x y : α} (hr : (G₁.restrict (c₁ ⁻¹' {i})).Reachable x y) :
    (G₂.restrict (c₂ ⁻¹' {i})).Reachable x y := by
  obtain ⟨hx₁, ⟨p⟩⟩ := Graph.reachable_def.mp hr
  have hV_eq : V(G₁.restrict (c₁ ⁻¹' {i})) = V(G₂.restrict (c₂ ⁻¹' {i})) := by
    simp [Graph.vertexSet_restrict, hV]
  by_cases hxy : x = y
  · subst hxy
    exact Graph.Reachable.refl (hV_eq ▸ hx₁)
  · have hp_ends : x ∈ S ∧ y ∈ S := by
      clear hr hV_eq hx₁
      induction p with
      | nil => exact (hxy rfl).elim
      | @cons u v z e h _ ih =>
        by_cases hvz : v = z
        · subst hvz
          exact hsub₁ e u v h
        · exact ⟨(hsub₁ e u v h).1, (ih hvz).2⟩
    have hS_conn := hconn₂ ⟨x, hp_ends.1⟩
    have hreach_ind : ((G₂.restrict (c₂ ⁻¹' {i})).induce S).Reachable x y :=
      hS_conn.reachable (by rw [Graph.vertexSet_induce]; exact hp_ends.1)
        (by rw [Graph.vertexSet_induce]; exact hp_ends.2)
    obtain ⟨q⟩ := (Graph.reachable_def.mp hreach_ind).2
    clear hreach_ind hS_conn hp_ends p hr hx₁ hV_eq
    induction q with
    | nil => exact (hxy rfl).elim
    | @cons u v z e h _ ih =>
      have he₂ : (G₂.restrict (c₂ ⁻¹' {i})).IsLink e u v := (Graph.induce_isLink ..).mp h |>.1
      by_cases hvz : v = z
      · subst hvz
        exact he₂.reachable
      · exact he₂.reachable.trans (ih hvz)

/-- **Connected color-class replacement preserves monochromatic reachability**: if `G₁` and `G₂`
have the same vertex set and for every color `i` all `i`-colored edges of both graphs have both
endpoints in `S i` and span connected induced subgraphs on `S i` (when nonempty), then `G₁` and
`G₂` induce identical reachability in every color class `i`. -/
theorem reachable_restrict_iff_of_connected_color_classes {α β₁ β₂ ι : Type*}
    {G₁ : Graph α β₁} {G₂ : Graph α β₂} {c₁ : β₁ → ι} {c₂ : β₂ → ι}
    (hV : V(G₁) = V(G₂)) (S : ι → Set α)
    (hsub₁ : ∀ i : ι, ∀ (e : β₁) (x y : α),
      (G₁.restrict (c₁ ⁻¹' {i})).IsLink e x y → x ∈ S i ∧ y ∈ S i)
    (hconn₁ : ∀ i : ι, (S i).Nonempty → ((G₁.restrict (c₁ ⁻¹' {i})).induce (S i)).Connected)
    (hsub₂ : ∀ i : ι, ∀ (e : β₂) (x y : α),
      (G₂.restrict (c₂ ⁻¹' {i})).IsLink e x y → x ∈ S i ∧ y ∈ S i)
    (hconn₂ : ∀ i : ι, (S i).Nonempty → ((G₂.restrict (c₂ ⁻¹' {i})).induce (S i)).Connected)
    (i : ι) (x y : α) :
    (G₁.restrict (c₁ ⁻¹' {i})).Reachable x y ↔ (G₂.restrict (c₂ ⁻¹' {i})).Reachable x y :=
  ⟨reachable_restrict_of_connected_color_class hV (hsub₁ i) (hconn₂ i),
    reachable_restrict_of_connected_color_class hV.symm (hsub₂ i) (hconn₁ i)⟩

/-- **Connected color-class replacement preserves component counts after deleting any color set
`K`**: replaces the complete subgraphs of `G_H` by connected subgraphs on the same vertex subsets
without changing `(G.deleteEdges (c ⁻¹' K)).componentCount`. -/
theorem componentCount_deleteEdges_eq_of_connected_color_classes {α β₁ β₂ ι : Type*}
    {G₁ : Graph α β₁} {G₂ : Graph α β₂} {c₁ : β₁ → ι} {c₂ : β₂ → ι}
    (hV : V(G₁) = V(G₂)) (S : ι → Set α)
    (hsub₁ : ∀ i : ι, ∀ (e : β₁) (x y : α),
      (G₁.restrict (c₁ ⁻¹' {i})).IsLink e x y → x ∈ S i ∧ y ∈ S i)
    (hconn₁ : ∀ i : ι, (S i).Nonempty → ((G₁.restrict (c₁ ⁻¹' {i})).induce (S i)).Connected)
    (hsub₂ : ∀ i : ι, ∀ (e : β₂) (x y : α),
      (G₂.restrict (c₂ ⁻¹' {i})).IsLink e x y → x ∈ S i ∧ y ∈ S i)
    (hconn₂ : ∀ i : ι, (S i).Nonempty → ((G₂.restrict (c₂ ⁻¹' {i})).induce (S i)).Connected)
    (K : Set ι) :
    (G₁.deleteEdges (c₁ ⁻¹' K)).componentCount =
      (G₂.deleteEdges (c₂ ⁻¹' K)).componentCount :=
  Graph.componentCount_deleteEdges_eq_of_monochromatic_reachable hV
    (reachable_restrict_iff_of_connected_color_classes hV S hsub₁ hconn₁ hsub₂ hconn₂) K

/-- **Connected color-class replacement preserves Suzuki's rainbow spanning tree condition**: if
`G₁` and `G₂` are finite edge-colored multigraphs on the same vertex set whose color classes span
connected induced subgraphs on the same vertex subsets `S i`, then `(G₁, c₁)` admits a rainbow
spanning tree if and only if `(G₂, c₂)` admits one. -/
theorem exists_isRainbowSpanningTree_iff_of_connected_color_classes {α β₁ β₂ ι : Type*}
    {G₁ : Graph α β₁} {G₂ : Graph α β₂} {c₁ : β₁ → ι} {c₂ : β₂ → ι}
    [Finite V(G₁)] [Finite E(G₁)] [Finite E(G₂)]
    (hV : V(G₁) = V(G₂)) (S : ι → Set α)
    (hsub₁ : ∀ i : ι, ∀ (e : β₁) (x y : α),
      (G₁.restrict (c₁ ⁻¹' {i})).IsLink e x y → x ∈ S i ∧ y ∈ S i)
    (hconn₁ : ∀ i : ι, (S i).Nonempty → ((G₁.restrict (c₁ ⁻¹' {i})).induce (S i)).Connected)
    (hsub₂ : ∀ i : ι, ∀ (e : β₂) (x y : α),
      (G₂.restrict (c₂ ⁻¹' {i})).IsLink e x y → x ∈ S i ∧ y ∈ S i)
    (hconn₂ : ∀ i : ι, (S i).Nonempty → ((G₂.restrict (c₂ ⁻¹' {i})).induce (S i)).Connected) :
    (∃ T₁ : Graph α β₁, T₁.IsRainbowSpanningTree G₁ c₁) ↔
      (∃ T₂ : Graph α β₂, T₂.IsRainbowSpanningTree G₂ c₂) :=
  Graph.exists_isRainbowSpanningTree_iff_of_monochromatic_reachable hV
    (reachable_restrict_iff_of_connected_color_classes hV S hsub₁ hconn₁ hsub₂ hconn₂)

end ConnectedColorReplacement

end Graph

namespace Hypergraph

open _root_.Hypergraph

namespace Orientation

open _root_.Hypergraph.Orientation

variable {V : Type*}

/-- **Star-graph structure (`G(\vec H)`)**: `o.starGraph` has vertex set `V(H)`, its `e`-colored
edges form a star centered at `o.head e` with one uniquely colored edge `(e, w)` per tail
`w ∈ (e : Set V) \ {o.head e}`, and distinct hyperarcs receive distinct colors. -/
theorem paper_starGraph_is_star {H : Hypergraph V} (o : H.Orientation) :
    o.starGraph.vertexSet = V(H) ∧
      (∀ (e : E(H)) (p : E(H) × V) (u v : V),
        (o.starGraph.restrict (o.starColor ⁻¹' {e})).IsLink p u v ↔
          p.1 = e ∧ p.2 ∈ (e : Set V) ∧ p.2 ≠ o.head e ∧
            ((u = o.head e ∧ v = p.2) ∨ (u = p.2 ∧ v = o.head e))) ∧
      (∀ (e : E(H)) (w : V), w ∈ (e : Set V) \ {o.head e} →
        ∃! p : E(H) × V,
          (o.starGraph.restrict (o.starColor ⁻¹' {e})).IsLink p (o.head e) w) ∧
      (∀ (p₁ p₂ : E(H) × V), p₁.1 ≠ p₂.1 → o.starColor p₁ ≠ o.starColor p₂) := by
  refine ⟨o.starGraph_vertexSet, fun e p u v ↦ ?_, fun e w hw ↦ ?_, fun p₁ p₂ hne ↦ ?_⟩
  · rw [Graph.restrict_isLink, Set.mem_preimage, starColor_apply, Set.mem_singleton_iff,
      starGraph_isLink]
    refine ⟨fun ⟨hp1, hp2, hne, huv⟩ ↦ ?_, fun ⟨hp1, hp2, hne, huv⟩ ↦ ?_⟩
    · subst hp1; exact ⟨rfl, hp2, hne, huv⟩
    · subst hp1; exact ⟨rfl, hp2, hne, huv⟩
  · refine ⟨(e, w), ?_, fun p hp ↦ ?_⟩
    · dsimp only
      rw [Graph.restrict_isLink, Set.mem_preimage, starColor_apply, Set.mem_singleton_iff,
        starGraph_isLink]
      exact ⟨rfl, hw.1, hw.2, Or.inl ⟨rfl, rfl⟩⟩
    · dsimp only at hp
      rw [Graph.restrict_isLink, Set.mem_preimage, starColor_apply, Set.mem_singleton_iff,
        starGraph_isLink] at hp
      obtain ⟨rfl, -, -, (⟨-, rfl⟩ | ⟨-, hw_eq⟩)⟩ := hp
      · rfl
      · exact absurd hw_eq hw.2
  · simp only [starColor_apply]
    exact hne

/-- In `o.starGraph`, the `e`-colored star induced on `(e : Set V)` is connected for every
hyperedge `e ∈ E(H)`. -/
theorem connected_induce_starGraph_restrict {H : Hypergraph V} (o : H.Orientation) (e : E(H)) :
    ((o.starGraph.restrict (o.starColor ⁻¹' {e})).induce (e : Set V)).Connected := by
  let G_e := (o.starGraph.restrict (o.starColor ⁻¹' {e})).induce (e : Set V)
  have hV_e : G_e.vertexSet = (e : Set V) := Graph.vertexSet_induce _ _
  have hhead : o.head e ∈ G_e.vertexSet := by
    rw [hV_e]
    exact o.head_mem e
  refine Graph.connected_iff_forall_reachable.mpr ⟨⟨o.head e, hhead⟩, fun u v hu hv ↦ ?_⟩
  have hue : u ∈ (e : Set V) := hV_e ▸ hu
  have hve : v ∈ (e : Set V) := hV_e ▸ hv
  have htoHead : ∀ w ∈ (e : Set V), G_e.Reachable w (o.head e) := fun w hw ↦ by
    by_cases hwh : w = o.head e
    · subst hwh; exact Graph.Reachable.refl hhead
    · have hlink : G_e.IsLink (e, w) w (o.head e) := by
        dsimp only [G_e]
        rw [Graph.induce_isLink, Graph.restrict_isLink]
        exact ⟨⟨by simp, (o.starGraph_isLink _ _ _).mpr ⟨hw, hwh, Or.inr ⟨rfl, rfl⟩⟩⟩, hw,
          o.head_mem e⟩
      exact hlink.reachable
  exact (htoHead u hue).trans (htoHead v hve).symm

private lemma finite_edgeSet_edgeCliqueGraph_aux {H : Hypergraph V} (hV : V(H).Finite) :
    H.edgeCliqueGraph.edgeSet.Finite := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have _ : Finite E(H) := hE.to_subtype
  let symPairs : Set (Sym2 V) := (fun uv : V × V ↦ s(uv.1, uv.2)) '' (V(H) ×ˢ V(H))
  have hsym_fin : symPairs.Finite := (hV.prod hV).image _
  have hsub : H.edgeCliqueGraph.edgeSet ⊆ (Set.univ : Set E(H)) ×ˢ symPairs := by
    rintro ⟨e, q⟩ ⟨u, v, -, hu, hv, hq⟩
    exact ⟨trivial, ⟨(u, v), ⟨H.mem_vertexSet_of_mem_edgeSet e.2 hu,
      H.mem_vertexSet_of_mem_edgeSet e.2 hv⟩, hq.symm⟩⟩
  exact ((Set.finite_univ).prod hsym_fin).subset hsub

private lemma finite_edgeSet_starGraph_aux {H : Hypergraph V} (hV : V(H).Finite)
    (o : H.Orientation) : o.starGraph.edgeSet.Finite := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have _ : Finite E(H) := hE.to_subtype
  have hsub : o.starGraph.edgeSet ⊆ (Set.univ : Set E(H)) ×ˢ V(H) := by
    rintro ⟨e, w⟩ ⟨u, v, hw, -⟩
    exact ⟨trivial, H.mem_vertexSet_of_mem_edgeSet e.2 hw⟩
  exact ((Set.finite_univ).prod hV).subset hsub

/-- **Rainbow spanning tree in `G(\vec H)`**: for any sparse hypertree `H` and any orientation
`o : H.Orientation`, the orientation-star multigraph `(o.starGraph, o.starColor)` admits a rainbow
spanning tree, proved by replacing each complete subgraph in `H.edgeCliqueGraph` with the connected
star on the same hyperedge vertex set. -/
theorem paper_starGraph_exists_rainbowSpanningTree {H : Hypergraph V}
    (hH : H.IsSparseHypertree) (o : H.Orientation) :
    ∃ T₀ : _root_.Graph V (E(H) × V), T₀.IsRainbowSpanningTree o.starGraph o.starColor := by
  classical
  have hV : V(H).Finite := hH.finite_vertexSet
  have _ : Finite H.edgeCliqueGraph.vertexSet := by
    rw [edgeCliqueGraph_vertexSet]; exact hV.to_subtype
  have _ : Finite H.edgeCliqueGraph.edgeSet :=
    (finite_edgeSet_edgeCliqueGraph_aux hV).to_subtype
  have _ : Finite o.starGraph.edgeSet := (finite_edgeSet_starGraph_aux hV o).to_subtype
  have hV_eq : H.edgeCliqueGraph.vertexSet = o.starGraph.vertexSet := by
    rw [edgeCliqueGraph_vertexSet, starGraph_vertexSet]
  refine (Graph.exists_isRainbowSpanningTree_iff_of_connected_color_classes hV_eq
    (fun e : E(H) ↦ (e : Set V)) ?_ ?_ ?_ ?_).mp
    hH.exists_rainbowSpanningTree_edgeCliqueGraph
  · intro e p u v hp
    rw [_root_.Graph.restrict_isLink, Set.mem_preimage, edgeCliqueColor_apply,
      Set.mem_singleton_iff, edgeCliqueGraph_isLink] at hp
    exact ⟨hp.1 ▸ hp.2.2.1, hp.1 ▸ hp.2.2.2.1⟩
  · intro e ⟨u₀, hu₀⟩
    let G_e := (H.edgeCliqueGraph.restrict (H.edgeCliqueColor ⁻¹' {e})).induce (e : Set V)
    have hV_e : G_e.vertexSet = (e : Set V) := _root_.Graph.vertexSet_induce _ _
    refine _root_.Graph.connected_iff_forall_reachable.mpr
      ⟨⟨u₀, hV_e ▸ hu₀⟩, fun u v hu hv ↦ ?_⟩
    have hue : u ∈ (e : Set V) := hV_e ▸ hu
    have hve : v ∈ (e : Set V) := hV_e ▸ hv
    by_cases huv : u = v
    · subst huv; exact _root_.Graph.Reachable.refl hu
    · have hlink : G_e.IsLink (e, s(u, v)) u v := by
        dsimp only [G_e]
        rw [_root_.Graph.induce_isLink, _root_.Graph.restrict_isLink]
        exact ⟨⟨by simp, (H.edgeCliqueGraph_isLink _ _ _).mpr ⟨huv, hue, hve, rfl⟩⟩, hue, hve⟩
      exact hlink.reachable
  · intro e p u v hp
    rw [_root_.Graph.restrict_isLink, Set.mem_preimage, starColor_apply, Set.mem_singleton_iff,
      starGraph_isLink] at hp
    rcases hp with ⟨hp1, hp2, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hp1 ▸ o.head_mem e, hp1 ▸ hp2⟩
    · exact ⟨hp1 ▸ hp2, hp1 ▸ o.head_mem e⟩
  · intro e _
    exact connected_induce_starGraph_restrict o e

/-- **Shrinking tree preserving orientation in-degrees**: for any sparse hypertree `H` and any
orientation `o : H.Orientation`, extracting the uncolored `Sym2 V`-normalized tree from a rainbow
spanning tree of `(o.starGraph, o.starColor)` yields a tree `T : Graph V (Sym2 V)` to which `H`
shrinks with `o.indegree v ≤ T.degree v` for all `v ∈ V(H)`. -/
theorem paper_shrinking_tree_ge_indegree {H : Hypergraph V} (hH : H.IsSparseHypertree)
    (o : H.Orientation) :
    ∃ T : _root_.Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T ∧
      ∀ v ∈ V(H), o.indegree v ≤ T.degree v := by
  classical
  obtain ⟨T₀, hT₀⟩ := paper_starGraph_exists_rainbowSpanningTree hH o
  have hV : V(H).Finite := hH.finite_vertexSet
  have hE : E(H).Finite := hH.finite_edgeSet
  have _ : Finite T₀.vertexSet := ((hT₀.vertexSet_eq.trans o.starGraph_vertexSet) ▸ hV).to_subtype
  have _ : Finite T₀.edgeSet := hT₀.isTree.finite_edgeSet.to_subtype
  have _ : Fintype T₀.edgeSet := Fintype.ofFinite T₀.edgeSet
  have _ : Fintype E(H) := hE.fintype
  let f : T₀.edgeSet → E(H) := fun p ↦ o.starColor p.1
  have hf_inj : Function.Injective f :=
    fun p₁ p₂ hEq ↦ Subtype.ext (hT₀.isRainbow.injOn p₁.2 p₂.2 hEq)
  have hVT₀_card : T₀.vertexSet.ncard = T₀.edgeSet.ncard + 1 :=
    hT₀.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  have hcard_eq : Fintype.card T₀.edgeSet = Fintype.card E(H) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    have hV_match : T₀.vertexSet.ncard = H.order := by
      rw [hT₀.vertexSet_eq, o.starGraph_vertexSet, order_def]
    have hE_match := hH.size_add_one_eq_order
    rw [size_def] at hE_match
    omega
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, hcard_eq⟩
  let φ : E(H) ≃ T₀.edgeSet := (Equiv.ofBijective f hf_bij).symm
  have hc_eq : ∀ e : E(H), (φ e).1.1 = e :=
    fun e ↦ (Equiv.ofBijective f hf_bij).apply_symm_apply e
  have hs₀ : H.ShrinksTo T₀ := by
    refine ⟨hT₀.vertexSet_eq.trans o.starGraph_vertexSet, φ, fun e u v huv ↦ ?_⟩
    have hstar : o.starGraph.IsLink (φ e).1 u v := huv.mono hT₀.le
    rw [starGraph_isLink, hc_eq e] at hstar
    rcases hstar with ⟨hw, hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hne.symm, o.head_mem e, hw⟩
    · exact ⟨hne, hw, o.head_mem e⟩
  have _ : T₀.Loopless := hs₀.loopless
  have hind_le₀ : ∀ v ∈ V(H), o.indegree v ≤ T₀.degree v := fun v _ ↦ by
    let incMap : {e : E(H) | o.head e = v} → T₀.incidenceSet v := fun e ↦
      ⟨(φ e.1).1, by
        obtain ⟨x, y, hxy⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet (φ e.1).2
        have hstar : o.starGraph.IsLink (φ e.1).1 x y := hxy.mono hT₀.le
        rw [starGraph_isLink, hc_eq e.1] at hstar
        rcases hstar.2.2 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact (e.2 ▸ hxy).inc_left
        · exact (e.2 ▸ hxy).inc_right⟩
    have hinc_inj : Function.Injective incMap := fun e₁ e₂ hEq ↦ by
      have hφ_eq : φ e₁.1 = φ e₂.1 :=
        Subtype.ext (congrArg (fun p : T₀.incidenceSet v ↦ p.1) hEq)
      exact Subtype.ext (φ.injective hφ_eq)
    have _ : Finite (T₀.incidenceSet v) := (T₀.finite_incidenceSet v).to_subtype
    have hle_inc : {e : E(H) | o.head e = v}.ncard ≤ (T₀.incidenceSet v).ncard := by
      rw [Set.ncard_def, Set.ncard_def]
      exact Nat.card_le_card_of_injective incMap hinc_inj
    rw [indegree_def, _root_.Graph.degree_eq_incidenceCount, _root_.Graph.incidenceCount_def]
    exact hle_inc
  obtain ⟨T, hT, hs, hdeg⟩ := hs₀.exists_sym2_tree hT₀.isTree
  exact ⟨T, hT, hs, fun v hv ↦ (hind_le₀ v hv).trans (hdeg v).ge⟩

end Orientation

section MainTheorems

variable {V : Type*}

private lemma one_le_degree_of_shrinksTo_two_le_order {H : Hypergraph V}
    {T : _root_.Graph V (Sym2 V)}
    (hs : H.ShrinksTo T) (hT : T.IsTree) (hV : V(H).Finite) (hord : 2 ≤ H.order)
    {v : V} (hv : v ∈ V(H)) :
    1 ≤ T.degree v := by
  have hVT : T.vertexSet = V(H) := hs.vertexSet_eq
  have _ : Finite T.vertexSet := (hVT ▸ hV).to_subtype
  have _ : Finite T.edgeSet := hT.finite_edgeSet.to_subtype
  have hVT_nontriv : T.vertexSet.Nontrivial :=
    Set.one_lt_ncard_iff_nontrivial.mp (by rw [hVT, ← order_def]; omega)
  obtain ⟨w, hw, hvw⟩ := hVT_nontriv.exists_ne v
  obtain ⟨p, -⟩ := (hT.connected.reachable (hVT ▸ hv) hw).exists_isPath
  cases p with
  | nil => exact (hvw rfl).elim
  | cons e h _ =>
    have _ : T.Loopless := hT.loopless
    rw [_root_.Graph.degree_eq_incidenceCount, _root_.Graph.incidenceCount_def]
    exact (Set.ncard_pos (T.finite_incidenceSet v)).mpr ⟨e, h.inc_left⟩

private lemma real_div_two_mul_le_of_floor_le {d k : ℕ} {t : ℤ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hfl : Int.floor ((d : ℝ) / (k : ℝ)) ≤ t) :
    (d : ℝ) / (2 * (k : ℝ)) ≤ (t : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdiv_eq : (d : ℝ) / (2 * (k : ℝ)) = ((d : ℝ) / (k : ℝ)) / 2 := by ring
  rw [hdiv_eq]
  by_cases h1 : (1 : ℝ) ≤ (d : ℝ) / (k : ℝ)
  · have hfl_r : (Int.floor ((d : ℝ) / (k : ℝ)) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hfl
    exact (Real.paper_div_two_le_intFloor_of_one_le h1).trans hfl_r
  · have hlt : (d : ℝ) / (k : ℝ) < 1 := lt_of_not_ge h1
    have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith

/-- Whenever a sparse hypertree `H` has `2 ≤ H.order` and every hyperedge has size at most `k`,
necessarily `E(H)` is nonempty and `2 ≤ k`. -/
theorem IsSparseHypertree.two_le_rank_of_two_le_order {H : Hypergraph V}
    (hH : H.IsSparseHypertree) (hord : 2 ≤ H.order) {k : ℕ}
    (hrank : ∀ e ∈ E(H), e.ncard ≤ k) : 2 ≤ k := by
  have hsz := hH.size_add_one_eq_order
  rw [size_def] at hsz
  obtain ⟨e, he⟩ := (Set.ncard_pos hH.finite_edgeSet).mp (by omega)
  exact (hH.two_le_ncard he).trans (hrank e he)

/-- **Hylasová–Kaiser Hypertree Shrinking Theorem** (`\label{t:moje}`, `\label{eq:main}`,
`∀ e ∈ E(H), e.ncard ≤ k` form, repaired with `2 ≤ H.order`): every sparse hypertree `H` of order
at least `2` whose hyperedges have size at most `k` shrinks to a tree `T : Graph V (Sym2 V)` such
that for every `v ∈ V(H)`, `max 1 ⌊d_H(v) / k⌋ ≤ d_T(v)` and `d_H(v) / (2k) ≤ d_T(v)`. -/
theorem hylasovaKaiser_shrinking_forall {H : Hypergraph V} (hH : H.IsSparseHypertree) {k : ℕ}
    (hrank : ∀ e ∈ E(H), e.ncard ≤ k) (hord : 2 ≤ H.order) :
    ∃ T : _root_.Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T ∧
      ∀ v ∈ V(H),
        max (1 : ℤ) (Int.floor ((H.degree v : ℝ) / (k : ℝ))) ≤ (T.degree v : ℤ) ∧
        (H.degree v : ℝ) / (2 * (k : ℝ)) ≤ (T.degree v : ℝ) := by
  have hk2 : 2 ≤ k := IsSparseHypertree.two_le_rank_of_two_le_order hH hord hrank
  obtain ⟨o, ho⟩ :=
    degree_div_orientation_forall hH.finite_vertexSet hH.hasNonemptyEdges hrank
  obtain ⟨T, hT, hs, hdeg⟩ := Orientation.paper_shrinking_tree_ge_indegree hH o
  refine ⟨T, hT, hs, fun v hv ↦ ?_⟩
  have h1 : 1 ≤ T.degree v :=
    one_le_degree_of_shrinksTo_two_le_order hs hT hH.finite_vertexSet hord hv
  have ho_fl : Int.floor ((H.degree v : ℝ) / (k : ℝ)) ≤ (o.indegree v : ℤ) := (ho v hv).2
  have hT_deg : (o.indegree v : ℤ) ≤ (T.degree v : ℤ) := by exact_mod_cast hdeg v hv
  have hfl : Int.floor ((H.degree v : ℝ) / (k : ℝ)) ≤ (T.degree v : ℤ) := ho_fl.trans hT_deg
  have h1z : (1 : ℤ) ≤ (T.degree v : ℤ) := by exact_mod_cast h1
  exact ⟨max_le h1z hfl, real_div_two_mul_le_of_floor_le (by omega) h1z hfl⟩

/-- **Hylasová–Kaiser Hypertree Shrinking Theorem** (`\label{t:moje}`, `\label{eq:main}`,
`H.IsBounded k` form, repaired with `2 ≤ H.order`): every `k`-bounded sparse hypertree `H` of
order at least `2` shrinks to a tree `T : Graph V (Sym2 V)` satisfying
`max 1 ⌊d_H(v) / k⌋ ≤ d_T(v)` and `d_H(v) / (2k) ≤ d_T(v)` for all `v ∈ V(H)`. -/
theorem hylasovaKaiser_shrinking {H : Hypergraph V} (hH : H.IsSparseHypertree) {k : ℕ}
    (hk : H.IsBounded k) (hord : 2 ≤ H.order) :
    ∃ T : _root_.Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T ∧
      ∀ v ∈ V(H),
        max (1 : ℤ) (Int.floor ((H.degree v : ℝ) / (k : ℝ))) ≤ (T.degree v : ℤ) ∧
        (H.degree v : ℝ) / (2 * (k : ℝ)) ≤ (T.degree v : ℝ) :=
  hylasovaKaiser_shrinking_forall hH (fun _ he ↦ hk.ncard_le he) hord

/-- **Hylasová–Kaiser Hypertree Shrinking Theorem** (`\label{t:moje}`, `\label{eq:main}`,
`H.maxRank ≤ k` form, repaired with `2 ≤ H.order`). -/
theorem hylasovaKaiser_shrinking_maxRank {H : Hypergraph V} (hH : H.IsSparseHypertree) {k : ℕ}
    (hrank : H.maxRank ≤ k) (hord : 2 ≤ H.order) :
    ∃ T : _root_.Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T ∧
      ∀ v ∈ V(H),
        max (1 : ℤ) (Int.floor ((H.degree v : ℝ) / (k : ℝ))) ≤ (T.degree v : ℤ) ∧
        (H.degree v : ℝ) / (2 * (k : ℝ)) ≤ (T.degree v : ℝ) :=
  hylasovaKaiser_shrinking_forall hH
    ((H.maxRank_le_iff_forall_ncard_le hH.finite_vertexSet).mp hrank) hord

/-- **Hylasová–Kaiser Hypertree Shrinking Theorem** (`\label{t:moje}`, natural division `ℕ` form
with `2 ≤ H.order`). -/
theorem hylasovaKaiser_shrinking_nat {H : Hypergraph V} (hH : H.IsSparseHypertree) {k : ℕ}
    (hk : H.IsBounded k) (hord : 2 ≤ H.order) :
    ∃ T : _root_.Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T ∧
      ∀ v ∈ V(H),
        max 1 (H.degree v / k) ≤ T.degree v ∧
        (H.degree v : ℝ) / (2 * (k : ℝ)) ≤ (T.degree v : ℝ) :=
  hH.exists_shrinking_tree_max_one_div_le_degree hk hord

/-- **All-order degree-preserving hypertree shrinking theorem** (unconditional without
`2 ≤ H.order`): dropping the lower bound `1 ≤ d_T(v)` makes the degree-ratio bounds valid for
every sparse hypertree `H` with `H.IsBounded k` (including `H.order = 1`, where `E(H) = ∅` and
`H.degree v = 0`). -/
theorem hylasovaKaiser_shrinking_all_orders {H : Hypergraph V} (hH : H.IsSparseHypertree)
    {k : ℕ} (hk : H.IsBounded k) :
    ∃ T : _root_.Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T ∧
      ∀ v ∈ V(H),
        H.degree v / k ≤ T.degree v ∧
        Int.floor ((H.degree v : ℝ) / (k : ℝ)) ≤ (T.degree v : ℤ) ∧
        (H.degree v : ℝ) / (2 * (k : ℝ)) ≤ (T.degree v : ℝ) := by
  by_cases hord : 2 ≤ H.order
  · obtain ⟨T, hT, hs, hbd⟩ := hylasovaKaiser_shrinking hH hk hord
    refine ⟨T, hT, hs, fun v hv ↦ ?_⟩
    have hk2 : 2 ≤ k :=
      IsSparseHypertree.two_le_rank_of_two_le_order hH hord fun _ he ↦ hk.ncard_le he
    have hfl_eq : Int.floor ((H.degree v : ℝ) / (k : ℝ)) = ((H.degree v / k : ℕ) : ℤ) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rw [Int.floor_eq_iff, le_div_iff₀ hkpos, div_lt_iff₀ hkpos]
      refine ⟨by exact_mod_cast Nat.div_mul_le_self (H.degree v) k, ?_⟩
      have hlt : H.degree v < (H.degree v / k + 1) * k := by
        have h := Nat.lt_div_mul_add (a := H.degree v) (by omega : 0 < k)
        linarith
      exact_mod_cast hlt
    have hmax := (hbd v hv).1
    have hfl_le : Int.floor ((H.degree v : ℝ) / (k : ℝ)) ≤ (T.degree v : ℤ) :=
      (le_max_right _ _).trans hmax
    have hnat : H.degree v / k ≤ T.degree v := by
      rw [hfl_eq] at hfl_le
      exact_mod_cast hfl_le
    exact ⟨hnat, hfl_le, (hbd v hv).2⟩
  · have hord_pos := hH.order_pos
    have hord1 : H.order = 1 := by omega
    have hsz : H.size = 0 := by have h := hH.size_add_one_eq_order; omega
    have hE0 : E(H) = ∅ := (Set.ncard_eq_zero hH.finite_edgeSet).mp (by rwa [size_def] at hsz)
    obtain ⟨T, hT, hs⟩ :=
      (paper_isSparseHypertree_iff_exists_shrinksTo hH.finite_vertexSet).mp hH
    refine ⟨T, hT, hs, fun v _ ↦ ?_⟩
    have hinc0 : H.incEdges v = ∅ := by ext e; simp [hE0]
    have hdeg0 : H.degree v = 0 := by rw [degree_def, hinc0, Set.ncard_empty]
    simp [hdeg0]

/-- **Klimošová–Thomassé rank-`3` hypertree shrinking lemma** (`\label{l:KT}`, `H.IsBounded 3`
form): every sparse hypertree `H` with hyperedges of size at most `3` shrinks to a tree
`T : Graph V (Sym2 V)` satisfying `(H.degree v : ℝ) / 100 ≤ (T.degree v : ℝ)` for every
`v ∈ V(H)`. -/
theorem klimosovaThomasse_shrinking {H : Hypergraph V} (hH : H.IsSparseHypertree)
    (hk : H.IsBounded 3) :
    ∃ T : _root_.Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T ∧
      ∀ v ∈ V(H), (H.degree v : ℝ) / 100 ≤ (T.degree v : ℝ) := by
  obtain ⟨T, hT, hs, hbd⟩ := hylasovaKaiser_shrinking_all_orders hH hk
  refine ⟨T, hT, hs, fun v hv ↦ ?_⟩
  have h6 : (H.degree v : ℝ) / (2 * (3 : ℝ)) ≤ (T.degree v : ℝ) := (hbd v hv).2.2
  have hnn : (0 : ℝ) ≤ (H.degree v : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Klimošová–Thomassé rank-`3` hypertree shrinking lemma** (`\label{l:KT}`,
`∀ e ∈ E(H), e.ncard ≤ 3` form). -/
theorem klimosovaThomasse_shrinking_forall {H : Hypergraph V} (hH : H.IsSparseHypertree)
    (hrank : ∀ e ∈ E(H), e.ncard ≤ 3) :
    ∃ T : _root_.Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T ∧
      ∀ v ∈ V(H), (H.degree v : ℝ) / 100 ≤ (T.degree v : ℝ) :=
  klimosovaThomasse_shrinking hH fun _ he ↦ ⟨hH.finite_of_mem he, hrank _ he⟩

/-- **Klimošová–Thomassé rank-`3` hypertree shrinking lemma** (`\label{l:KT}`,
`H.maxRank ≤ 3` form). -/
theorem klimosovaThomasse_shrinking_maxRank {H : Hypergraph V} (hH : H.IsSparseHypertree)
    (hrank : H.maxRank ≤ 3) :
    ∃ T : _root_.Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T ∧
      ∀ v ∈ V(H), (H.degree v : ℝ) / 100 ≤ (T.degree v : ℝ) :=
  klimosovaThomasse_shrinking_forall hH
    ((H.maxRank_le_iff_forall_ncard_le hH.finite_vertexSet).mp hrank)

end MainTheorems

end Hypergraph

end Papers.arxiv_2405_02049
