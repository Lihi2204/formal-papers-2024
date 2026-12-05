module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reimbay Reimbayev, "The Lower Bound for
   Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$",
   arXiv:2409.10620 (v1), https://arxiv.org/abs/2409.10620. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Structure of Strongly Regular Graphs with $\lambda = 1$ and $\mu = 2$

This module formalizes Section 2 (`\section{Preliminary Study}`) of Reimbay Reimbayev,
*"The Lower Bound for Number of Hexagons in Strongly Regular Graphs with Parameters
$\lambda=1$ and $\mu=2$"* (`arXiv:2409.10620v1`), up through Proposition 2 (`\label{prop2}`),
together with concrete non-degenerate witnesses $K_3$ and Paley $9$ ($K_3 \square K_3$).

## Main declarations

- `IsUniqueTriangleQuad`, `IsUpperTriQuad`: Conditions I and II (every edge lies in a unique
  triangle $C_3$, and every non-edge lies in a unique quadrilateral $C_4$) and the corresponding
  upper-bound condition inherited by induced subgraphs.
- `isUniqueTriangleQuad_iff_card_commonNeighbors`: equivalence between Conditions I--II and
  `(λ = 1, μ = 2)` on common neighbors.
- `IsUniqueTriangleQuad.uniqueTrianglePartner`, `IsUniqueTriangleQuad.uniqueQuadPartner`,
  `IsUniqueTriangleQuad.neighborEquivOfAdj`: canonical partners and the neighborhood matching
  bijection across any edge.
- `IsUniqueTriangleQuad.connected_of_nontrivial`,
  `IsUniqueTriangleQuad.isRegularOfDegree`, `IsUniqueTriangleQuad.even_degree`,
  `IsUniqueTriangleQuad.isSRGWith`, `IsUniqueTriangleQuad.exists_isSRGWith`,
  `isUniqueTriangleQuad_of_isSRGWith`, `isUniqueTriangleQuad_iff_exists_isSRGWith`: Proposition 1
  (regularity, connectedness, even valency, and equivalence with strongly regular graphs
  `G.IsSRGWith n k 1 2`).
- `IsUniqueTriangleQuad.two_mul_card_eq_sq_add_two`,
  `IsUniqueTriangleQuad.card_eq_sq_add_two_div_two`: Proposition 2 (`2n = k^2 + 2`).
- `isUniqueTriangleQuad_completeGraph_fin_three`, `isUniqueTriangleQuad_paley9`,
  `isSRGWith_paley9`, `isUniqueTriangleQuad_empty`, `not_prop2_empty`: $K_3$, Paley $9$, and
  empty-graph boundary checks.

## Source correspondence

- `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`):
  - Problem Conditions I--II (lines 80--82): `IsUniqueTriangleQuad`.
  - Proposition 1 (lines 95--102, 111): `IsUniqueTriangleQuad.isRegularOfDegree`,
    `IsUniqueTriangleQuad.isSRGWith`, `IsUniqueTriangleQuad.even_degree`,
    `isUniqueTriangleQuad_of_isSRGWith`, `isUniqueTriangleQuad_iff_exists_isSRGWith`.
  - Proposition 2 (`\label{prop2}`, lines 113--123):
    `IsUniqueTriangleQuad.two_mul_card_eq_sq_add_two`.
  - Figure 1 (`\label{fig1}`, lines 104--109): `paley9`, `isUniqueTriangleQuad_paley9`,
    `isSRGWith_paley9`.

## Formalization notes

- Proposition 2 requires `[Nonempty V]` (used in the source proof `"Let a \in V(G)"`):
  `isUniqueTriangleQuad_empty` and `not_prop2_empty` verify the empty graph fails `2n = k^2 + 2`.
-/

public section

namespace Papers.arxiv_2409_10620

open SimpleGraph

/-! ### 1. Conditions I and II and Local Upper Bounds -/

section Conditions

/-- A simple graph `G` satisfies Conditions I and II of the paper if:
(I) every edge belongs to a unique triangle (`C₃`), and
(II) every pair of distinct non-adjacent vertices belongs to a unique quadrilateral (`C₄`). -/
structure IsUniqueTriangleQuad {V : Type*} (G : SimpleGraph V) : Prop where
  /-- Condition I: every edge belongs to a unique triangle. -/
  unique_edge_triangle : ∀ ⦃u v : V⦄, G.Adj u v → ∃! w : V, G.Adj u w ∧ G.Adj v w
  /-- Condition II: every pair of distinct non-adjacent vertices lies on a unique `4`-cycle. -/
  unique_nonedge_quad : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
    ∃! γ : SimpleCycle G,
      γ.length = 4 ∧ (∃ e ∈ γ.edges, u ∈ e) ∧ (∃ e ∈ γ.edges, v ∈ e)

/-- Definitional characterization of `IsUniqueTriangleQuad`. -/
theorem isUniqueTriangleQuad_def {V : Type*} (G : SimpleGraph V) :
    IsUniqueTriangleQuad G =
      ((∀ ⦃u v : V⦄, G.Adj u v → ∃! w : V, G.Adj u w ∧ G.Adj v w) ∧
        (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
          ∃! γ : SimpleCycle G,
            γ.length = 4 ∧ (∃ e ∈ γ.edges, u ∈ e) ∧ (∃ e ∈ γ.edges, v ∈ e))) :=
  propext ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Characterization of `IsUniqueTriangleQuad`. -/
theorem isUniqueTriangleQuad_iff {V : Type*} {G : SimpleGraph V} :
    IsUniqueTriangleQuad G ↔
      (∀ ⦃u v : V⦄, G.Adj u v → ∃! w : V, G.Adj u w ∧ G.Adj v w) ∧
      (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
        ∃! γ : SimpleCycle G,
          γ.length = 4 ∧ (∃ e ∈ γ.edges, u ∈ e) ∧ (∃ e ∈ γ.edges, v ∈ e)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Local common-neighbor upper bounds (`λ ≤ 1` and `μ ≤ 2`), satisfied by `G` under
`IsUniqueTriangleQuad` and hereditary on every induced subgraph of `G`. -/
structure IsUpperTriQuad {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop where
  /-- Adjacent pairs share at most one common neighbor (no diamond). -/
  adj_common_le_one : ∀ ⦃u v : V⦄, G.Adj u v → Fintype.card (G.commonNeighbors u v) ≤ 1
  /-- Distinct non-adjacent pairs share at most two common neighbors (no `K_{2,3}`). -/
  nonadj_common_le_two : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
    Fintype.card (G.commonNeighbors u v) ≤ 2

/-- Definitional equivalence for `IsUpperTriQuad`. -/
@[simp]
theorem isUpperTriQuad_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsUpperTriQuad G ↔
      (∀ ⦃u v : V⦄, G.Adj u v → Fintype.card (G.commonNeighbors u v) ≤ 1) ∧
      (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → Fintype.card (G.commonNeighbors u v) ≤ 2) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

private lemma card_commonNeighbors_induce_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V) [Fintype s]
    [DecidableRel (G.induce s).Adj] (u v : s) :
    Fintype.card ((G.induce s).commonNeighbors u v) ≤
      Fintype.card (G.commonNeighbors u.1 v.1) := by
  refine Fintype.card_le_of_injective
    (fun w ↦ ⟨w.1.1, w.2.1, w.2.2⟩) ?_
  intro ⟨⟨w₁, hw₁s⟩, hw₁⟩ ⟨⟨w₂, hw₂s⟩, hw₂⟩ hEq
  dsimp only at hEq
  exact Subtype.ext (Subtype.ext (Subtype.mk.inj hEq))

/-- Induced subgraphs preserve `IsUpperTriQuad`. -/
theorem IsUpperTriQuad.induce {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsUpperTriQuad G) (s : Set V) [Fintype s] [DecidableRel (G.induce s).Adj] :
    IsUpperTriQuad (G.induce s) where
  adj_common_le_one _ _ huv :=
    (card_commonNeighbors_induce_le G s _ _).trans (hG.adj_common_le_one huv)
  nonadj_common_le_two _ _ hne hnadj :=
    (card_commonNeighbors_induce_le G s _ _).trans
      (hG.nonadj_common_le_two (Subtype.coe_injective.ne hne) hnadj)

/-- Graph isomorphisms preserve `IsUpperTriQuad`. -/
theorem Iso.isUpperTriQuad_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsUpperTriQuad G ↔ IsUpperTriQuad H := by
  have hc : ∀ x y : V,
      Fintype.card (H.commonNeighbors (e x) (e y)) =
        Fintype.card (G.commonNeighbors x y) := by
    intro x y
    refine (Fintype.card_congr ?_).symm
    exact
      { toFun := fun z ↦ ⟨e z.1, e.map_adj_iff.mpr z.2.1, e.map_adj_iff.mpr z.2.2⟩
        invFun := fun w ↦ ⟨e.symm w.1, by simpa using e.symm.map_adj_iff.mpr w.2.1,
          by simpa using e.symm.map_adj_iff.mpr w.2.2⟩
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ by simp }
  constructor
  · intro hG
    refine ⟨fun y₁ y₂ hy ↦ ?_, fun y₁ y₂ hne hna ↦ ?_⟩
    · obtain ⟨x₁, rfl⟩ := e.surjective y₁
      obtain ⟨x₂, rfl⟩ := e.surjective y₂
      rw [hc]
      exact hG.adj_common_le_one (e.map_adj_iff.mp hy)
    · obtain ⟨x₁, rfl⟩ := e.surjective y₁
      obtain ⟨x₂, rfl⟩ := e.surjective y₂
      rw [hc]
      exact hG.nonadj_common_le_two (fun h ↦ hne (congrArg e h)) (mt e.map_adj_iff.mpr hna)
  · intro hH
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun x₁ x₂ hne hna ↦ ?_⟩
    · rw [← hc]
      exact hH.adj_common_le_one (e.map_adj_iff.mpr hx)
    · rw [← hc]
      exact hH.nonadj_common_le_two (e.injective.ne hne) (mt e.map_adj_iff.mp hna)

end Conditions

/-! ### 2. Common-Neighbor Equivalences for Conditions I and II -/

section CommonNeighborEquiv

private lemma cycleFourWalk_isCycle {V : Type*} {G : SimpleGraph V} {u v w₁ w₂ : V}
    (hne_uv : u ≠ v) (hne_w : w₁ ≠ w₂)
    (hu1 : G.Adj u w₁) (hw1v : G.Adj w₁ v) (hv2 : G.Adj v w₂) (hw2u : G.Adj w₂ u) :
    (Walk.cons hu1 (Walk.cons hw1v (Walk.cons hv2 (Walk.cons hw2u .nil)))).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨Walk.IsPath.mk' ?_, ?_⟩
  · simp [hw1v.ne, hne_w, hu1.ne.symm, hv2.ne, hne_uv.symm, hw2u.ne]
  · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff]
    rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨_, h2⟩))
    · exact hu1.ne h1
    · exact hne_uv h1
    · exact hne_uv h1
    · exact hw1v.ne h2
    · exact hw2u.ne.symm h1
    · exact hne_w h2

private lemma exists_commonNeighbors_of_four_cycle {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hna : ¬ G.Adj u v) (γ : SimpleCycle G)
    (hlen : γ.length = 4) (hu : ∃ e ∈ γ.edges, u ∈ e) (hv : ∃ e ∈ γ.edges, v ∈ e) :
    ∃ (w₁ w₂ : V), w₁ ≠ w₂ ∧
      w₁ ∈ G.commonNeighbors u v ∧ w₂ ∈ G.commonNeighbors u v ∧
      ∀ e : Sym2 V, e ∈ γ.edges ↔
        e = s(u, w₁) ∨ e = s(w₁, v) ∨ e = s(v, w₂) ∨ e = s(w₂, u) := by
  classical
  obtain ⟨u₀, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hlen
  obtain ⟨e₁, he₁, hu_e₁⟩ := hu
  rw [SimpleCycle.mem_edges_ofWalk_iff] at he₁
  have hu_supp : u ∈ c.support := Walk.mem_support_of_mem_edges he₁ hu_e₁
  obtain ⟨c', hc_eq⟩ : ∃ c' : G.Walk u u, c' = c.rotate u hu_supp := ⟨_, rfl⟩
  have hc' : c'.IsCycle := hc_eq ▸ hc.rotate hu_supp
  have hlen' : c'.length = 4 := by rw [hc_eq, c.length_rotate u hu_supp, hlen]
  have hof : SimpleCycle.ofWalk c' hc' = SimpleCycle.ofWalk c hc := by
    convert SimpleCycle.ofWalk_rotate c hc hu_supp
  have hv_supp : v ∈ c'.support := by
    obtain ⟨e₂, he₂, hv_e₂⟩ := hv
    have he₂' : e₂ ∈ (SimpleCycle.ofWalk c' hc').edges := hof ▸ he₂
    rw [SimpleCycle.mem_edges_ofWalk_iff] at he₂'
    exact Walk.mem_support_of_mem_edges he₂' hv_e₂
  rcases c' with _ | ⟨ha, w₁⟩; · simp at hlen'
  rcases w₁ with _ | ⟨hb, w₂⟩; · simp at hlen'
  rcases w₂ with _ | ⟨hd, w₃⟩; · simp at hlen'
  rcases w₃ with _ | ⟨he, w₄⟩; · simp at hlen'
  rcases w₄ with _ | ⟨_, _⟩
  · rename_i a b d
    have hnd := hc'.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have had : a ≠ d := hnd.1.2.1
    have hv_mem : v = u ∨ v = a ∨ v = b ∨ v = d ∨ v = u := by
      simpa [Walk.support_cons] using hv_supp
    have hvb : v = b := by
      rcases hv_mem with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact absurd ha hna
      · rfl
      · exact absurd he.symm hna
      · exact absurd rfl hne
    subst hvb
    refine ⟨a, d, had, ⟨ha, hb.symm⟩, ⟨he.symm, hd⟩, fun e ↦ ?_⟩
    rw [← hof]
    simp only [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false]
  · simp at hlen'

private lemma mem_pair_of_unique_quad {V : Type*} {G : SimpleGraph V} {u v w₁ w₂ w : V}
    (hne : u ≠ v) (hw₁ : w₁ ∈ G.commonNeighbors u v) (hw₂ : w₂ ∈ G.commonNeighbors u v)
    (γ₀ : SimpleCycle G)
    (hedges : ∀ e : Sym2 V, e ∈ γ₀.edges ↔
      e = s(u, w₁) ∨ e = s(w₁, v) ∨ e = s(v, w₂) ∨ e = s(w₂, u))
    (hγ₀ : ∀ γ : SimpleCycle G,
      γ.length = 4 ∧ (∃ e ∈ γ.edges, u ∈ e) ∧ (∃ e ∈ γ.edges, v ∈ e) → γ = γ₀)
    (hw : w ∈ G.commonNeighbors u v) :
    w = w₁ ∨ w = w₂ := by
  by_contra hnot
  push Not at hnot
  let c' : G.Walk u u :=
    Walk.cons hw₁.1 (Walk.cons hw₁.2.symm (Walk.cons hw.2 (Walk.cons hw.1.symm .nil)))
  have hk : c'.IsCycle :=
    cycleFourWalk_isCycle hne hnot.1.symm hw₁.1 hw₁.2.symm hw.2 hw.1.symm
  let γ' := SimpleCycle.ofWalk c' hk
  have hc'_edges : c'.edges = [s(u, w₁), s(w₁, v), s(v, w), s(w, u)] := rfl
  have hγ'_edges : ∀ e : Sym2 V, e ∈ γ'.edges ↔
      e = s(u, w₁) ∨ e = s(w₁, v) ∨ e = s(v, w) ∨ e = s(w, u) := fun e ↦ by
    rw [SimpleCycle.mem_edges_ofWalk_iff, hc'_edges]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
  have hγ'_eq : γ' = γ₀ := hγ₀ γ' ⟨by rw [SimpleCycle.length_ofWalk]; rfl,
    ⟨s(u, w₁), (hγ'_edges _).mpr (Or.inl rfl), Sym2.mem_mk_left u w₁⟩,
    ⟨s(w₁, v), (hγ'_edges _).mpr (Or.inr (Or.inl rfl)), Sym2.mem_mk_right w₁ v⟩⟩
  have he_mem : s(v, w) ∈ γ₀.edges := by
    rw [← hγ'_eq]
    exact (hγ'_edges _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  rw [hedges] at he_mem
  simp only [Sym2.eq_iff] at he_mem
  have hwu_ne : w ≠ u := hw.1.ne.symm
  have hvw₁_ne : v ≠ w₁ := hw₁.2.ne
  have hvw₂_ne : v ≠ w₂ := hw₂.2.ne
  rcases he_mem with (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨_, h2⟩) |
      (⟨_, h2⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
  · exact hne h1.symm
  · exact hwu_ne h2
  · exact hvw₁_ne h1
  · exact hnot.1 h2
  · exact hnot.2 h2
  · exact hvw₂_ne h1
  · exact hvw₂_ne h1
  · exact hne h1.symm

private lemma card_commonNeighbors_eq_two_of_unique_quad {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (hna : ¬ G.Adj u v)
    (huniq : ∃! γ : SimpleCycle G,
      γ.length = 4 ∧ (∃ e ∈ γ.edges, u ∈ e) ∧ (∃ e ∈ γ.edges, v ∈ e)) :
    Fintype.card (G.commonNeighbors u v) = 2 := by
  classical
  obtain ⟨γ₀, ⟨hlen₀, hu₀, hv₀⟩, hγ₀⟩ := huniq
  obtain ⟨w₁, w₂, hne_w, hw₁, hw₂, hedges⟩ :=
    exists_commonNeighbors_of_four_cycle hne hna γ₀ hlen₀ hu₀ hv₀
  have hsub : (G.commonNeighbors u v).toFinset = {w₁, w₂} := by
    ext w
    simp only [Set.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨mem_pair_of_unique_quad hne hw₁ hw₂ γ₀ hedges hγ₀,
      fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
  rw [← Set.toFinset_card, hsub, Finset.card_pair hne_w]

private lemma unique_quad_of_card_commonNeighbors_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (hna : ¬ G.Adj u v)
    (hcard : Fintype.card (G.commonNeighbors u v) = 2) :
    ∃! γ : SimpleCycle G,
      γ.length = 4 ∧ (∃ e ∈ γ.edges, u ∈ e) ∧ (∃ e ∈ γ.edges, v ∈ e) := by
  classical
  have hfin : (G.commonNeighbors u v).toFinset.card = 2 := by
    rw [Set.toFinset_card]; exact hcard
  obtain ⟨w₁, w₂, hne_w, hpair⟩ := Finset.card_eq_two.mp hfin
  have hw₁ : w₁ ∈ G.commonNeighbors u v := by
    rw [← Set.mem_toFinset, hpair]; simp
  have hw₂ : w₂ ∈ G.commonNeighbors u v := by
    rw [← Set.mem_toFinset, hpair]; simp
  let c₀ : G.Walk u u :=
    Walk.cons hw₁.1 (Walk.cons hw₁.2.symm (Walk.cons hw₂.2 (Walk.cons hw₂.1.symm .nil)))
  have hcyc : c₀.IsCycle :=
    cycleFourWalk_isCycle hne hne_w hw₁.1 hw₁.2.symm hw₂.2 hw₂.1.symm
  let γ₀ := SimpleCycle.ofWalk c₀ hcyc
  have hc₀_edges : c₀.edges = [s(u, w₁), s(w₁, v), s(v, w₂), s(w₂, u)] := rfl
  have hγ₀_mem : ∀ e : Sym2 V, e ∈ γ₀.edges ↔
      e = s(u, w₁) ∨ e = s(w₁, v) ∨ e = s(v, w₂) ∨ e = s(w₂, u) := fun e ↦ by
    rw [SimpleCycle.mem_edges_ofWalk_iff, hc₀_edges]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨γ₀, ⟨by rw [SimpleCycle.length_ofWalk]; rfl,
    ⟨s(u, w₁), (hγ₀_mem _).mpr (Or.inl rfl), Sym2.mem_mk_left u w₁⟩,
    ⟨s(w₁, v), (hγ₀_mem _).mpr (Or.inr (Or.inl rfl)), Sym2.mem_mk_right w₁ v⟩⟩, ?_⟩
  rintro γ ⟨hlen, hu, hv⟩
  obtain ⟨a, b, hab_ne, ha, hb, hedges⟩ := exists_commonNeighbors_of_four_cycle hne hna γ hlen hu hv
  have ha' : a = w₁ ∨ a = w₂ := by
    have : a ∈ ({w₁, w₂} : Finset V) := hpair ▸ Set.mem_toFinset.mpr ha
    simpa using this
  have hb' : b = w₁ ∨ b = w₂ := by
    have : b ∈ ({w₁, w₂} : Finset V) := hpair ▸ Set.mem_toFinset.mpr hb
    simpa using this
  apply SimpleCycle.ext
  ext e
  rw [hedges, hγ₀_mem]
  rcases ha' with ha_eq | ha_eq <;> rcases hb' with hb_eq | hb_eq
  · exact absurd (ha_eq.trans hb_eq.symm) hab_ne
  · rw [ha_eq, hb_eq]
  · rw [ha_eq, hb_eq,
      Sym2.eq_swap (a := u) (b := w₂),
      Sym2.eq_swap (a := w₂) (b := v),
      Sym2.eq_swap (a := v) (b := w₁),
      Sym2.eq_swap (a := w₁) (b := u)]
    tauto
  · exact absurd (ha_eq.trans hb_eq.symm) hab_ne

/-- Equivalence between `IsUniqueTriangleQuad G` and having `λ = 1` and `μ = 2` on common
neighbors. -/
theorem isUniqueTriangleQuad_iff_card_commonNeighbors {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsUniqueTriangleQuad G ↔
      (∀ ⦃u v : V⦄, G.Adj u v → Fintype.card (G.commonNeighbors u v) = 1) ∧
      (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → Fintype.card (G.commonNeighbors u v) = 2) := by
  constructor
  · intro hG
    refine ⟨fun u v huv ↦ ?_, fun u v hne hna ↦ ?_⟩
    · rw [Fintype.card_eq_one_iff]
      obtain ⟨w, hw, hw_u⟩ := hG.unique_edge_triangle huv
      exact ⟨⟨w, hw⟩, fun ⟨w', hw'⟩ ↦ Subtype.ext (hw_u w' hw')⟩
    · exact card_commonNeighbors_eq_two_of_unique_quad hne hna (hG.unique_nonedge_quad hne hna)
  · intro ⟨h1, h2⟩
    refine ⟨fun u v huv ↦ ?_, fun u v hne hna ↦ ?_⟩
    · obtain ⟨⟨w, hw⟩, hw_u⟩ := Fintype.card_eq_one_iff.mp (h1 huv)
      exact ⟨w, hw, fun w' hw' ↦ congrArg Subtype.val (hw_u ⟨w', hw'⟩)⟩
    · exact unique_quad_of_card_commonNeighbors_eq_two hne hna (h2 hne hna)

/-- Common-neighbor cardinality `= 1` for adjacent vertices under `IsUniqueTriangleQuad`. -/
theorem IsUniqueTriangleQuad.card_commonNeighbors_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {u v : V}
    (huv : G.Adj u v) :
    Fintype.card (G.commonNeighbors u v) = 1 :=
  (isUniqueTriangleQuad_iff_card_commonNeighbors.mp hG).1 huv

/-- Common-neighbor cardinality `= 2` for distinct non-adjacent vertices under
`IsUniqueTriangleQuad`. -/
theorem IsUniqueTriangleQuad.card_commonNeighbors_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {u v : V}
    (hne : u ≠ v) (hna : ¬ G.Adj u v) :
    Fintype.card (G.commonNeighbors u v) = 2 :=
  (isUniqueTriangleQuad_iff_card_commonNeighbors.mp hG).2 hne hna

/-- `IsUniqueTriangleQuad` implies `IsUpperTriQuad`. -/
theorem IsUniqueTriangleQuad.isUpperTriQuad {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) :
    IsUpperTriQuad G where
  adj_common_le_one _ _ huv := (hG.card_commonNeighbors_eq_one huv).le
  nonadj_common_le_two _ _ hne hna := (hG.card_commonNeighbors_eq_two hne hna).le

private noncomputable def cycleThreeIsoInduce {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    cycleGraph 3 ≃g G.induce (({u, v, w} : Finset V) : Set V) := by
  let S₀ : Finset V := {u, v, w}
  have hne_uv : u ≠ v := huv.ne
  have hne_uw : u ≠ w := huw.ne
  have hne_vw : v ≠ w := hvw.ne
  let f : Fin 3 ≃ (S₀ : Set V) :=
    { toFun := ![⟨u, by simp [S₀]⟩, ⟨v, by simp [S₀]⟩, ⟨w, by simp [S₀]⟩]
      invFun := fun x ↦ if x.1 = u then 0 else if x.1 = v then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [hne_uv.symm, hne_uw.symm, hne_vw.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [S₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [hne_uv.symm, hne_uw.symm, hne_vw.symm] }
  change cycleGraph 3 ≃g G.induce (S₀ : Set V)
  refine ⟨f, fun {i j} ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    first
    | exact iff_of_true (by
        simp [f, comap_adj, huv, huv.symm, huw, huw.symm, hvw, hvw.symm]) (by decide)
    | exact iff_of_false (by simp [f]) (by decide)

private noncomputable def cycleFourIsoInduce {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u w₁ v w₂ : V} (hu1 : G.Adj u w₁) (hv1 : G.Adj v w₁) (hu2 : G.Adj u w₂) (hv2 : G.Adj v w₂)
    (hna_uv : ¬ G.Adj u v) (hne_uv : u ≠ v) (hna_12 : ¬ G.Adj w₁ w₂) (hne_12 : w₁ ≠ w₂) :
    cycleGraph 4 ≃g G.induce (({u, w₁, v, w₂} : Finset V) : Set V) := by
  let S₀ : Finset V := {u, w₁, v, w₂}
  have huw₁ : u ≠ w₁ := hu1.ne
  have huw₂ : u ≠ w₂ := hu2.ne
  have hvw₁ : v ≠ w₁ := hv1.ne
  have hvw₂ : v ≠ w₂ := hv2.ne
  let f : Fin 4 ≃ (S₀ : Set V) :=
    { toFun := ![⟨u, by simp [S₀]⟩, ⟨w₁, by simp [S₀]⟩,
        ⟨v, by simp [S₀]⟩, ⟨w₂, by simp [S₀]⟩]
      invFun := fun x ↦
        if x.1 = u then 0 else if x.1 = w₁ then 1 else if x.1 = v then 2 else 3
      left_inv := fun i ↦ by
        fin_cases i <;>
          simp [huw₁.symm, hne_uv.symm, huw₂.symm, hvw₁, hne_12.symm, hvw₂.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [S₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp [huw₁.symm, hne_uv.symm, huw₂.symm, hvw₁, hne_12.symm, hvw₂.symm] }
  change cycleGraph 4 ≃g G.induce (S₀ : Set V)
  refine ⟨f, fun {i j} ↦ ?_⟩
  have hna21 : ¬ G.Adj w₂ w₁ := fun h ↦ hna_12 h.symm
  have hnavu : ¬ G.Adj v u := fun h ↦ hna_uv h.symm
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    first
    | exact iff_of_true (by
        simp [f, comap_adj, hu1, hu1.symm, hv1, hv1.symm, hu2, hu2.symm, hv2, hv2.symm])
        (by decide)
    | exact iff_of_false (by
        simp [f, comap_adj, hna_uv, hnavu, hna_12, hna21]) (by decide)

/-- Equivalence between `IsUniqueTriangleQuad` and unique induced `C₃` on edges and unique
induced `C₄` on non-edges. -/
theorem isUniqueTriangleQuad_iff_unique_induced {V : Type*} {G : SimpleGraph V} :
    IsUniqueTriangleQuad G ↔
      (∀ ⦃u v : V⦄, G.Adj u v →
        ∃! S : Finset V, u ∈ S ∧ v ∈ S ∧ S.card = 3 ∧
          Nonempty (cycleGraph 3 ≃g G.induce (S : Set V))) ∧
      (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
        ∃! S : Finset V, u ∈ S ∧ v ∈ S ∧ S.card = 4 ∧
          Nonempty (cycleGraph 4 ≃g G.induce (S : Set V))) := by
  classical
  constructor
  · intro hG
    constructor
    · intro u v huv
      obtain ⟨w, ⟨huw, hvw⟩, hwu⟩ := hG.unique_edge_triangle huv
      let S₀ : Finset V := {u, v, w}
      have hne_uw : u ≠ w := huw.ne
      have hne_vw : v ≠ w := hvw.ne
      have hne_uv : u ≠ v := huv.ne
      have hcardS₀ : S₀.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_uv, hne_uw]),
          Finset.card_pair hne_vw]
      refine ⟨S₀, ⟨by simp [S₀], by simp [S₀], hcardS₀, ⟨cycleThreeIsoInduce huv huw hvw⟩⟩, ?_⟩
      rintro S ⟨huS, hvS, hcardS, ⟨φ⟩⟩
      have hcliq : G.IsClique (S : Set V) := by
        intro x hx y hy hxy
        have hij : φ.symm ⟨x, hx⟩ ≠ φ.symm ⟨y, hy⟩ :=
          fun h ↦ hxy (congrArg Subtype.val (φ.symm.injective h))
        have htop : (⊤ : SimpleGraph (Fin 3)).Adj (φ.symm ⟨x, hx⟩) (φ.symm ⟨y, hy⟩) := hij
        rw [← cycleGraph_three_eq_top] at htop
        simpa using φ.map_adj_iff.mpr htop
      have hS_sub_Erase : ((S.erase u).erase v).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_uv.symm, hvS⟩),
          Finset.card_erase_of_mem huS, hcardS]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hS_sub_Erase
      have hzS : z ∈ S := by
        have : z ∈ (S.erase u).erase v := by rw [hz]; exact Finset.mem_singleton_self z
        exact Finset.erase_subset _ _ (Finset.erase_subset _ _ this)
      have hzu : z ≠ u := by
        have : z ∈ (S.erase u).erase v := by rw [hz]; exact Finset.mem_singleton_self z
        exact (Finset.mem_erase.mp (Finset.erase_subset _ _ this)).1
      have hzv : z ≠ v := by
        have : z ∈ (S.erase u).erase v := by rw [hz]; exact Finset.mem_singleton_self z
        exact (Finset.mem_erase.mp this).1
      have hzw : z = w := hwu z ⟨hcliq huS hzS hzu.symm, hcliq hvS hzS hzv.symm⟩
      subst hzw
      ext x
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hxS
        by_cases hxu : x = u
        · exact Or.inl hxu
        · by_cases hxv : x = v
          · exact Or.inr (Or.inl hxv)
          · have : x ∈ (S.erase u).erase v := Finset.mem_erase.mpr
              ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hxS⟩⟩
            rw [hz, Finset.mem_singleton] at this
            exact Or.inr (Or.inr this)
      · rintro (rfl | rfl | rfl) <;> assumption
    · intro u v hne hna
      obtain ⟨γ₀, ⟨hlen₀, hu₀, hv₀⟩, hγ₀⟩ := hG.unique_nonedge_quad hne hna
      obtain ⟨w₁, w₂, hne_w, hw₁, hw₂, hedges⟩ :=
        exists_commonNeighbors_of_four_cycle hne hna γ₀ hlen₀ hu₀ hv₀
      have huw₁_adj : G.Adj u w₁ := hw₁.1
      have hvw₁_adj : G.Adj v w₁ := hw₁.2
      have huw₂_adj : G.Adj u w₂ := hw₂.1
      have hvw₂_adj : G.Adj v w₂ := hw₂.2
      have hn12 : ¬ G.Adj w₁ w₂ := fun hadj ↦ by
        obtain ⟨z, _, hzu⟩ := hG.unique_edge_triangle hadj
        exact hne ((hzu u ⟨hw₁.1.symm, hw₂.1.symm⟩).trans
          (hzu v ⟨hw₁.2.symm, hw₂.2.symm⟩).symm)
      have huw₁ : u ≠ w₁ := huw₁_adj.ne
      have huw₂ : u ≠ w₂ := huw₂_adj.ne
      have hvw₁ : v ≠ w₁ := hvw₁_adj.ne
      have hvw₂ : v ≠ w₂ := hvw₂_adj.ne
      let S₀ : Finset V := {u, w₁, v, w₂}
      have hcardS₀ : S₀.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [huw₁, hne, huw₂]),
          Finset.card_insert_of_notMem (by simp [hvw₁.symm, hne_w]),
          Finset.card_pair hvw₂]
      have hiso₀ : Nonempty (cycleGraph 4 ≃g G.induce (S₀ : Set V)) :=
        ⟨cycleFourIsoInduce huw₁_adj hvw₁_adj huw₂_adj hvw₂_adj hna hne hn12 hne_w⟩
      refine ⟨S₀, ⟨by simp [S₀], by simp [S₀], hcardS₀, hiso₀⟩, ?_⟩
      rintro S ⟨huS, hvS, hcardS, ⟨φ⟩⟩
      let iu := φ.symm ⟨u, huS⟩
      let iv := φ.symm ⟨v, hvS⟩
      have hiuv : iu ≠ iv := fun h ↦ hne (congrArg Subtype.val (φ.symm.injective h))
      have hna_i : ¬ (cycleGraph 4).Adj iu iv := fun hadj ↦
        hna (by simpa [iu, iv] using φ.map_adj_iff.mpr hadj)
      have hiv_eq : iv = iu + 2 :=
        (by decide : ∀ a b : Fin 4, a ≠ b → ¬(cycleGraph 4).Adj a b → b = a + 2)
          iu iv hiuv hna_i
      let x₁ := (φ (iu + 1)).1
      let x₂ := (φ (iu + 3)).1
      have hx₁S : x₁ ∈ S := (φ (iu + 1)).2
      have hx₂S : x₂ ∈ S := (φ (iu + 3)).2
      have hadj_u1 : (cycleGraph 4).Adj iu (iu + 1) :=
        (by decide : ∀ a : Fin 4, (cycleGraph 4).Adj a (a + 1)) iu
      have hadj_v1 : (cycleGraph 4).Adj iv (iu + 1) :=
        hiv_eq ▸ (by decide : ∀ a : Fin 4, (cycleGraph 4).Adj (a + 2) (a + 1)) iu
      have hadj_u2 : (cycleGraph 4).Adj iu (iu + 3) :=
        (by decide : ∀ a : Fin 4, (cycleGraph 4).Adj a (a + 3)) iu
      have hadj_v2 : (cycleGraph 4).Adj iv (iu + 3) :=
        hiv_eq ▸ (by decide : ∀ a : Fin 4, (cycleGraph 4).Adj (a + 2) (a + 3)) iu
      have hx₁_cm : x₁ ∈ G.commonNeighbors u v :=
        ⟨by simpa [iu, x₁] using φ.map_adj_iff.mpr hadj_u1,
         by simpa [iv, x₁] using φ.map_adj_iff.mpr hadj_v1⟩
      have hx₂_cm : x₂ ∈ G.commonNeighbors u v :=
        ⟨by simpa [iu, x₂] using φ.map_adj_iff.mpr hadj_u2,
         by simpa [iv, x₂] using φ.map_adj_iff.mpr hadj_v2⟩
      have hx₁₂ : x₁ ≠ x₂ := fun h ↦ by
        have hEq : iu + 1 = iu + 3 := φ.injective (Subtype.ext h)
        exact (by decide : ∀ a : Fin 4, a + 1 ≠ a + 3) iu hEq
      have hx₁' : x₁ = w₁ ∨ x₁ = w₂ :=
        mem_pair_of_unique_quad hne hw₁ hw₂ γ₀ hedges hγ₀ hx₁_cm
      have hx₂' : x₂ = w₁ ∨ x₂ = w₂ :=
        mem_pair_of_unique_quad hne hw₁ hw₂ γ₀ hedges hγ₀ hx₂_cm
      have hsub_S₀ : S₀ ⊆ S := by
        intro z hz
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact huS
        · rcases hx₁' with h | h <;> rcases hx₂' with h' | h'
          · exact absurd (h.trans h'.symm) hx₁₂
          · exact h ▸ hx₁S
          · exact h' ▸ hx₂S
          · exact absurd (h.trans h'.symm) hx₁₂
        · exact hvS
        · rcases hx₁' with h | h <;> rcases hx₂' with h' | h'
          · exact absurd (h.trans h'.symm) hx₁₂
          · exact h' ▸ hx₂S
          · exact h ▸ hx₁S
          · exact absurd (h.trans h'.symm) hx₁₂
      exact (Finset.eq_of_subset_of_card_le hsub_S₀ (by omega)).symm
  · intro ⟨h1, h2⟩
    have hc1 : ∀ ⦃u v : V⦄, G.Adj u v → ∃! w : V, G.Adj u w ∧ G.Adj v w := by
      intro u v huv
      obtain ⟨S₀, ⟨huS, hvS, hcardS, ⟨φ⟩⟩, hS_u⟩ := h1 huv
      have hcliq : G.IsClique (S₀ : Set V) := fun x hx y hy hxy ↦ by
        have htop : (⊤ : SimpleGraph (Fin 3)).Adj (φ.symm ⟨x, hx⟩) (φ.symm ⟨y, hy⟩) :=
          fun h ↦ hxy (congrArg Subtype.val (φ.symm.injective h))
        rw [← cycleGraph_three_eq_top] at htop
        simpa using φ.map_adj_iff.mpr htop
      have hsub1 : ((S₀.erase u).erase v).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.ne.symm, hvS⟩),
          Finset.card_erase_of_mem huS, hcardS]
      obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hsub1
      have hw₀S : w₀ ∈ S₀ := Finset.erase_subset _ _ (Finset.erase_subset _ _
        (hw₀ ▸ Finset.mem_singleton_self w₀))
      have hw₀u : w₀ ≠ u := (Finset.mem_erase.mp (Finset.erase_subset _ _
        (hw₀ ▸ Finset.mem_singleton_self w₀))).1
      have hw₀v : w₀ ≠ v := (Finset.mem_erase.mp (hw₀ ▸ Finset.mem_singleton_self w₀)).1
      refine ⟨w₀, ⟨hcliq huS hw₀S hw₀u.symm, hcliq hvS hw₀S hw₀v.symm⟩, fun w ⟨huw, hvw⟩ ↦ ?_⟩
      let S : Finset V := {u, v, w}
      have hcardS : S.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv.ne, huw.ne]), Finset.card_pair hvw.ne]
      have hS_eq : S = S₀ :=
        hS_u S ⟨by simp [S], by simp [S], hcardS, ⟨cycleThreeIsoInduce huv huw hvw⟩⟩
      have hw_mem : w ∈ S₀ := by rw [← hS_eq]; simp [S]
      have : w ∈ (S₀.erase u).erase v := Finset.mem_erase.mpr
        ⟨hvw.ne.symm, Finset.mem_erase.mpr ⟨huw.ne.symm, hw_mem⟩⟩
      rw [hw₀, Finset.mem_singleton] at this
      exact this
    refine ⟨hc1, fun u v hne hna ↦ ?_⟩
    obtain ⟨S₀, ⟨huS, hvS, hcardS, ⟨φ⟩⟩, hS_u⟩ := h2 hne hna
    let iu := φ.symm ⟨u, huS⟩
    let iv := φ.symm ⟨v, hvS⟩
    have hiuv : iu ≠ iv := fun h ↦ hne (congrArg Subtype.val (φ.symm.injective h))
    have hna_i : ¬ (cycleGraph 4).Adj iu iv := fun hadj ↦
      hna (by simpa [iu, iv] using φ.map_adj_iff.mpr hadj)
    have hiv_eq : iv = iu + 2 :=
      (by decide : ∀ a b : Fin 4, a ≠ b → ¬(cycleGraph 4).Adj a b → b = a + 2)
        iu iv hiuv hna_i
    let w₁ := (φ (iu + 1)).1
    let w₂ := (φ (iu + 3)).1
    have hadj_u1 : (cycleGraph 4).Adj iu (iu + 1) :=
      (by decide : ∀ a : Fin 4, (cycleGraph 4).Adj a (a + 1)) iu
    have hadj_v1 : (cycleGraph 4).Adj iv (iu + 1) :=
      hiv_eq ▸ (by decide : ∀ a : Fin 4, (cycleGraph 4).Adj (a + 2) (a + 1)) iu
    have hadj_u2 : (cycleGraph 4).Adj iu (iu + 3) :=
      (by decide : ∀ a : Fin 4, (cycleGraph 4).Adj a (a + 3)) iu
    have hadj_v2 : (cycleGraph 4).Adj iv (iu + 3) :=
      hiv_eq ▸ (by decide : ∀ a : Fin 4, (cycleGraph 4).Adj (a + 2) (a + 3)) iu
    have hw₁_cm : w₁ ∈ G.commonNeighbors u v :=
      ⟨by simpa [iu, w₁] using φ.map_adj_iff.mpr hadj_u1,
       by simpa [iv, w₁] using φ.map_adj_iff.mpr hadj_v1⟩
    have hw₂_cm : w₂ ∈ G.commonNeighbors u v :=
      ⟨by simpa [iu, w₂] using φ.map_adj_iff.mpr hadj_u2,
       by simpa [iv, w₂] using φ.map_adj_iff.mpr hadj_v2⟩
    have hw₁₂ : w₁ ≠ w₂ := fun h ↦ by
      have : iu + 1 = iu + 3 := φ.injective (Subtype.ext h)
      exact (by decide : ∀ a : Fin 4, a + 1 ≠ a + 3) iu this
    have hmem_pair : ∀ w ∈ G.commonNeighbors u v, w = w₁ ∨ w = w₂ := by
      intro w hw
      by_contra hnot
      push Not at hnot
      have huw : G.Adj u w := hw.1
      have hvw : G.Adj v w := hw.2
      have hnw1 : ¬ G.Adj w w₁ := fun hadj ↦ by
        obtain ⟨z, _, hzu⟩ := hc1 hadj
        exact hne ((hzu u ⟨hw.1.symm, hw₁_cm.1.symm⟩).trans
          (hzu v ⟨hw.2.symm, hw₁_cm.2.symm⟩).symm)
      let S : Finset V := {u, w₁, v, w}
      have hcardS : S.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hw₁_cm.1.ne, hne, huw.ne]),
          Finset.card_insert_of_notMem (by simp [hw₁_cm.2.ne.symm, hnot.1.symm]),
          Finset.card_pair hvw.ne]
      have hiso : Nonempty (cycleGraph 4 ≃g G.induce (S : Set V)) :=
        ⟨cycleFourIsoInduce hw₁_cm.1 hw₁_cm.2 huw hvw hna hne
          (fun h ↦ hnw1 h.symm) hnot.1.symm⟩
      have hS_eq : S = S₀ := hS_u S ⟨by simp [S], by simp [S], hcardS, hiso⟩
      have hw_mem_S₀ : w ∈ S₀ := by rw [← hS_eq]; simp [S]
      have him := φ.apply_symm_apply ⟨w, hw_mem_S₀⟩
      let iw := φ.symm ⟨w, hw_mem_S₀⟩
      have hiw_eq : (φ iw).1 = w := congrArg Subtype.val him
      have hcases : iw = iu ∨ iw = iu + 1 ∨ iw = iu + 2 ∨ iw = iu + 3 :=
        (by decide : ∀ a b : Fin 4, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3) iu iw
      rcases hcases with h | h | h | h
      · exact huw.ne.symm (by simpa [iw, h, iu] using hiw_eq.symm)
      · exact hnot.1 (by simpa [iw, h, w₁] using hiw_eq.symm)
      · exact hvw.ne.symm (by simpa [iw, h, ← hiv_eq, iv] using hiw_eq.symm)
      · exact hnot.2 (by simpa [iw, h, w₂] using hiw_eq.symm)
    let c₀ : G.Walk u u :=
      Walk.cons hw₁_cm.1 (Walk.cons hw₁_cm.2.symm
        (Walk.cons hw₂_cm.2 (Walk.cons hw₂_cm.1.symm .nil)))
    have hcyc : c₀.IsCycle :=
      cycleFourWalk_isCycle hne hw₁₂ hw₁_cm.1 hw₁_cm.2.symm hw₂_cm.2 hw₂_cm.1.symm
    let γ₀ := SimpleCycle.ofWalk c₀ hcyc
    have hc₀_edges : c₀.edges = [s(u, w₁), s(w₁, v), s(v, w₂), s(w₂, u)] := rfl
    have hγ₀_mem : ∀ e : Sym2 V, e ∈ γ₀.edges ↔
        e = s(u, w₁) ∨ e = s(w₁, v) ∨ e = s(v, w₂) ∨ e = s(w₂, u) := fun e ↦ by
      rw [SimpleCycle.mem_edges_ofWalk_iff, hc₀_edges]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨γ₀, ⟨by rw [SimpleCycle.length_ofWalk]; rfl,
      ⟨s(u, w₁), (hγ₀_mem _).mpr (Or.inl rfl), Sym2.mem_mk_left u w₁⟩,
      ⟨s(w₁, v), (hγ₀_mem _).mpr (Or.inr (Or.inl rfl)), Sym2.mem_mk_right w₁ v⟩⟩, ?_⟩
    rintro γ ⟨hlen, hu, hv⟩
    obtain ⟨a, b, hab_ne, ha, hb, hedges⟩ :=
      exists_commonNeighbors_of_four_cycle hne hna γ hlen hu hv
    have ha' := hmem_pair a ha
    have hb' := hmem_pair b hb
    apply SimpleCycle.ext
    ext e
    rw [hedges, hγ₀_mem]
    rcases ha' with ha_eq | ha_eq <;> rcases hb' with hb_eq | hb_eq
    · exact absurd (ha_eq.trans hb_eq.symm) hab_ne
    · rw [ha_eq, hb_eq]
    · rw [ha_eq, hb_eq,
        Sym2.eq_swap (a := u) (b := w₂),
        Sym2.eq_swap (a := w₂) (b := v),
        Sym2.eq_swap (a := v) (b := w₁),
        Sym2.eq_swap (a := w₁) (b := u)]
      tauto
    · exact absurd (ha_eq.trans hb_eq.symm) hab_ne

end CommonNeighborEquiv

/-! ### 3. Canonical Partners, Neighborhood Bijection, and Propositions 1 & 2 -/

section PartnersAndProp1

variable {V : Type*} {G : SimpleGraph V}

/-- The unique common neighbor of two adjacent vertices `a` and `b`. -/
noncomputable def IsUniqueTriangleQuad.uniqueTrianglePartner (hG : IsUniqueTriangleQuad G)
    {a b : V} (hab : G.Adj a b) : V :=
  (hG.unique_edge_triangle hab).choose

/-- Definitional unfolding of `uniqueTrianglePartner`. -/
theorem IsUniqueTriangleQuad.uniqueTrianglePartner_def (hG : IsUniqueTriangleQuad G)
    {a b : V} (hab : G.Adj a b) :
    hG.uniqueTrianglePartner hab = (hG.unique_edge_triangle hab).choose := by rfl

/-- Specification of `uniqueTrianglePartner`: it is adjacent to both endpoints and unique. -/
theorem IsUniqueTriangleQuad.uniqueTrianglePartner_spec (hG : IsUniqueTriangleQuad G)
    {a b : V} (hab : G.Adj a b) :
    (G.Adj a (hG.uniqueTrianglePartner hab) ∧ G.Adj b (hG.uniqueTrianglePartner hab)) ∧
      ∀ w : V, G.Adj a w ∧ G.Adj b w → w = hG.uniqueTrianglePartner hab :=
  (hG.unique_edge_triangle hab).choose_spec

theorem IsUniqueTriangleQuad.adj_left_uniqueTrianglePartner (hG : IsUniqueTriangleQuad G)
    {a b : V} (hab : G.Adj a b) : G.Adj a (hG.uniqueTrianglePartner hab) :=
  (hG.uniqueTrianglePartner_spec hab).1.1

theorem IsUniqueTriangleQuad.adj_right_uniqueTrianglePartner (hG : IsUniqueTriangleQuad G)
    {a b : V} (hab : G.Adj a b) : G.Adj b (hG.uniqueTrianglePartner hab) :=
  (hG.uniqueTrianglePartner_spec hab).1.2

theorem IsUniqueTriangleQuad.uniqueTrianglePartner_eq (hG : IsUniqueTriangleQuad G)
    {a b w : V} (hab : G.Adj a b) (haw : G.Adj a w) (hbw : G.Adj b w) :
    w = hG.uniqueTrianglePartner hab :=
  (hG.uniqueTrianglePartner_spec hab).2 w ⟨haw, hbw⟩

theorem IsUniqueTriangleQuad.uniqueTrianglePartner_symm (hG : IsUniqueTriangleQuad G)
    {a b : V} (hab : G.Adj a b) :
    hG.uniqueTrianglePartner hab.symm = hG.uniqueTrianglePartner hab :=
  hG.uniqueTrianglePartner_eq hab
    (hG.adj_right_uniqueTrianglePartner hab.symm)
    (hG.adj_left_uniqueTrianglePartner hab.symm)

theorem IsUniqueTriangleQuad.uniqueTrianglePartner_invol (hG : IsUniqueTriangleQuad G)
    {a b : V} (hab : G.Adj a b) :
    hG.uniqueTrianglePartner (hG.adj_left_uniqueTrianglePartner hab) = b :=
  (hG.uniqueTrianglePartner_eq (hG.adj_left_uniqueTrianglePartner hab)
    hab (hG.adj_right_uniqueTrianglePartner hab).symm).symm

private lemma exists_other_commonNeighbor {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b x : V}
    (hcard : Fintype.card (G.commonNeighbors a b) = 2) (hx : x ∈ G.commonNeighbors a b) :
    ∃ y : V, y ∈ G.commonNeighbors a b ∧ y ≠ x := by
  classical
  have hfin : (G.commonNeighbors a b).toFinset.card = 2 := by
    rw [Set.toFinset_card]; exact hcard
  obtain ⟨w₁, w₂, hne, hpair⟩ := Finset.card_eq_two.mp hfin
  have hx' : x = w₁ ∨ x = w₂ := by
    have : x ∈ ({w₁, w₂} : Finset V) := hpair ▸ Set.mem_toFinset.mpr hx
    simpa using this
  rcases hx' with rfl | rfl
  · exact ⟨w₂, by rw [← Set.mem_toFinset, hpair]; simp, hne.symm⟩
  · exact ⟨w₁, by rw [← Set.mem_toFinset, hpair]; simp, hne⟩

/-- For `[Fintype V]`, given distinct non-adjacent `a, b` and a common neighbor `x`, there is a
unique other common neighbor `uniqueQuadPartner`. -/
noncomputable def IsUniqueTriangleQuad.uniqueQuadPartner [Fintype V]
    (hG : IsUniqueTriangleQuad G) [DecidableRel G.Adj] {a b x : V}
    (hab : a ≠ b) (hnab : ¬ G.Adj a b) (hx : x ∈ G.commonNeighbors a b) : V :=
  (exists_other_commonNeighbor (hG.card_commonNeighbors_eq_two hab hnab) hx).choose

/-- Specification of `uniqueQuadPartner`: it is a common neighbor of `a, b` distinct from `x`,
and any common neighbor of `a, b` is either `x` or `uniqueQuadPartner`. -/
theorem IsUniqueTriangleQuad.uniqueQuadPartner_spec [Fintype V]
    (hG : IsUniqueTriangleQuad G) [DecidableRel G.Adj] {a b x : V}
    (hab : a ≠ b) (hnab : ¬ G.Adj a b) (hx : x ∈ G.commonNeighbors a b) :
    hG.uniqueQuadPartner hab hnab hx ∈ G.commonNeighbors a b ∧
      hG.uniqueQuadPartner hab hnab hx ≠ x ∧
      ∀ y ∈ G.commonNeighbors a b, y = x ∨ y = hG.uniqueQuadPartner hab hnab hx := by
  classical
  let y₀ := hG.uniqueQuadPartner hab hnab hx
  have hy₀ : y₀ ∈ G.commonNeighbors a b ∧ y₀ ≠ x :=
    (exists_other_commonNeighbor (hG.card_commonNeighbors_eq_two hab hnab) hx).choose_spec
  refine ⟨hy₀.1, hy₀.2, fun y hy ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hsub : ({x, y₀, y} : Finset V) ⊆ (G.commonNeighbors a b).toFinset := by
    intro z hz
    rw [Set.mem_toFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hx
    · exact hy₀.1
    · exact hy
  have h3 : 3 ≤ (G.commonNeighbors a b).toFinset.card := by
    have hc3 : ({x, y₀, y} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hy₀.2.symm, hnot.1.symm]),
        Finset.card_pair hnot.2.symm]
    exact hc3 ▸ Finset.card_le_card hsub
  rw [Set.toFinset_card, hG.card_commonNeighbors_eq_two hab hnab] at h3
  omega

/-- For any edge `ab` with unique triangle partner `c`, every `v ∈ N(a) \ {b, c}` has a unique
neighbor in `N(b) \ {a, c}`, yielding an explicit bijection across neighborhoods (Proposition 1).
-/
noncomputable def IsUniqueTriangleQuad.neighborEquivOfAdj [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {a b : V} (hab : G.Adj a b) :
    {v : V // v ∈ G.neighborFinset a \ {b, hG.uniqueTrianglePartner hab}} ≃
      {w : V // w ∈ G.neighborFinset b \ {a, hG.uniqueTrianglePartner hab}} := by
  let c := hG.uniqueTrianglePartner hab
  have h_not_adj_b : ∀ v ∈ G.neighborFinset a \ {b, c}, ¬ G.Adj v b := by
    intro v hv hvb
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hv
    push Not at hv
    exact hv.2.2 (hG.uniqueTrianglePartner_eq hab hv.1 hvb.symm)
  have h_not_adj_a : ∀ w ∈ G.neighborFinset b \ {a, c}, ¬ G.Adj w a := by
    intro w hw hwa
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hw
    push Not at hw
    exact hw.2.2 (hG.uniqueTrianglePartner_eq hab hwa.symm hw.1)
  have h_ne_b : ∀ v ∈ G.neighborFinset a \ {b, c}, v ≠ b := by
    intro v hv
    rw [Finset.mem_sdiff, Finset.mem_insert] at hv
    exact fun h ↦ hv.2 (Or.inl h)
  have h_ne_a : ∀ w ∈ G.neighborFinset b \ {a, c}, w ≠ a := by
    intro w hw
    rw [Finset.mem_sdiff, Finset.mem_insert] at hw
    exact fun h ↦ hw.2 (Or.inl h)
  have ha_mem : ∀ v ∈ G.neighborFinset a \ {b, c}, a ∈ G.commonNeighbors v b := fun v hv ↦
    ⟨((G.mem_neighborFinset a v).mp (Finset.mem_sdiff.mp hv).1).symm, hab.symm⟩
  have hb_mem : ∀ w ∈ G.neighborFinset b \ {a, c}, b ∈ G.commonNeighbors w a := fun w hw ↦
    ⟨((G.mem_neighborFinset b w).mp (Finset.mem_sdiff.mp hw).1).symm, hab⟩
  have h_map_a : ∀ (v : V) (hv : v ∈ G.neighborFinset a \ {b, c}),
      let w := hG.uniqueQuadPartner (h_ne_b v hv) (h_not_adj_b v hv) (ha_mem v hv)
      w ∈ G.neighborFinset b \ {a, c} ∧ G.Adj v w := by
    intro v hv
    have hav : G.Adj a v := (G.mem_neighborFinset a v).mp (Finset.mem_sdiff.mp hv).1
    have hspec := hG.uniqueQuadPartner_spec (h_ne_b v hv) (h_not_adj_b v hv) (ha_mem v hv)
    set w := hG.uniqueQuadPartner (h_ne_b v hv) (h_not_adj_b v hv) (ha_mem v hv)
    refine ⟨Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset b w).mpr hspec.1.2, ?_⟩, hspec.1.1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (hwa | hwc)
    · exact hspec.2.1 hwa
    · have hcv : G.Adj a v ∧ G.Adj c v := ⟨hav, hwc ▸ hspec.1.1.symm⟩
      have hvc : v = b :=
        hG.uniqueTrianglePartner_eq (hG.adj_left_uniqueTrianglePartner hab) hcv.1 hcv.2 |>.trans
          (hG.uniqueTrianglePartner_invol hab)
      exact (h_ne_b v hv) hvc
  have h_map_b : ∀ (w : V) (hw : w ∈ G.neighborFinset b \ {a, c}),
      let v := hG.uniqueQuadPartner (h_ne_a w hw) (h_not_adj_a w hw) (hb_mem w hw)
      v ∈ G.neighborFinset a \ {b, c} ∧ G.Adj w v := by
    intro w hw
    have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp (Finset.mem_sdiff.mp hw).1
    have hspec := hG.uniqueQuadPartner_spec (h_ne_a w hw) (h_not_adj_a w hw) (hb_mem w hw)
    set v := hG.uniqueQuadPartner (h_ne_a w hw) (h_not_adj_a w hw) (hb_mem w hw)
    refine ⟨Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a v).mpr hspec.1.2, ?_⟩, hspec.1.1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (hvb | hvc)
    · exact hspec.2.1 hvb
    · have hcw : G.Adj b w ∧ G.Adj c w := ⟨hbw, hvc ▸ hspec.1.1.symm⟩
      have hc_eq : hG.uniqueTrianglePartner (hG.adj_right_uniqueTrianglePartner hab) = a := by
        symm
        exact hG.uniqueTrianglePartner_eq (hG.adj_right_uniqueTrianglePartner hab)
          hab.symm (hG.adj_left_uniqueTrianglePartner hab).symm
      have hwa : w = a :=
        hG.uniqueTrianglePartner_eq (hG.adj_right_uniqueTrianglePartner hab) hcw.1 hcw.2 |>.trans
          hc_eq
      exact (h_ne_a w hw) hwa
  refine
    { toFun := fun ⟨v, hv⟩ ↦ ⟨_, (h_map_a v hv).1⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨_, (h_map_b w hw).1⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext ?_
      right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext ?_ }
  · have hwa := (h_map_a v hv).2
    set w := hG.uniqueQuadPartner (h_ne_b v hv) (h_not_adj_b v hv) (ha_mem v hv)
    have hw_mem : w ∈ G.neighborFinset b \ {a, c} := (h_map_a v hv).1
    have hav : G.Adj a v := (G.mem_neighborFinset a v).mp (Finset.mem_sdiff.mp hv).1
    have hspec :=
      hG.uniqueQuadPartner_spec (h_ne_a w hw_mem) (h_not_adj_a w hw_mem) (hb_mem w hw_mem)
    rcases hspec.2.2 v ⟨hwa.symm, hav⟩ with h | h
    · exact absurd h (h_ne_b v hv)
    · exact h.symm
  · have hvb := (h_map_b w hw).2
    set v := hG.uniqueQuadPartner (h_ne_a w hw) (h_not_adj_a w hw) (hb_mem w hw)
    have hv_mem : v ∈ G.neighborFinset a \ {b, c} := (h_map_b w hw).1
    have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp (Finset.mem_sdiff.mp hw).1
    have hspec :=
      hG.uniqueQuadPartner_spec (h_ne_b v hv_mem) (h_not_adj_b v hv_mem) (ha_mem v hv_mem)
    rcases hspec.2.2 w ⟨hvb.symm, hbw⟩ with h | h
    · exact absurd h (h_ne_a w hw)
    · exact h.symm

/-- Adjacency characterization of `neighborEquivOfAdj`: for `v ∈ N(a) \ {b, c}` and
`w ∈ N(b) \ {a, c}`, `(neighborEquivOfAdj hab ⟨v, hv⟩).1 = w ↔ G.Adj v w`. -/
theorem IsUniqueTriangleQuad.neighborEquivOfAdj_eq_iff [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {a b : V} (hab : G.Adj a b)
    {v : V} (hv : v ∈ G.neighborFinset a \ {b, hG.uniqueTrianglePartner hab})
    {w : V} (hw : w ∈ G.neighborFinset b \ {a, hG.uniqueTrianglePartner hab}) :
    (hG.neighborEquivOfAdj hab ⟨v, hv⟩).1 = w ↔ G.Adj v w := by
  let c := hG.uniqueTrianglePartner hab
  have hav : G.Adj a v := (G.mem_neighborFinset a v).mp (Finset.mem_sdiff.mp hv).1
  have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp (Finset.mem_sdiff.mp hw).1
  have hne_vb : v ≠ b := fun h ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert.mpr (Or.inl h))
  have hna_vb : ¬ G.Adj v b := fun hvb ↦
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
      (hG.uniqueTrianglePartner_eq hab hav hvb.symm)))
  have hwa : w ≠ a := fun h ↦ (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert.mpr (Or.inl h))
  have ha_mem : a ∈ G.commonNeighbors v b := ⟨hav.symm, hab.symm⟩
  have hspec := hG.uniqueQuadPartner_spec hne_vb hna_vb ha_mem
  constructor
  · intro hEq
    change hG.uniqueQuadPartner hne_vb hna_vb ha_mem = w at hEq
    rw [← hEq]
    exact hspec.1.1
  · intro hvw
    change hG.uniqueQuadPartner hne_vb hna_vb ha_mem = w
    rcases hspec.2.2 w ⟨hvw, hbw⟩ with rfl | h
    · exact absurd rfl hwa
    · exact h.symm

/-- Adjacent vertices in a graph satisfying Conditions I--II have equal degrees. -/
theorem IsUniqueTriangleQuad.degree_eq_of_adj [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {a b : V} (hab : G.Adj a b) :
    G.degree a = G.degree b := by
  classical
  let c := hG.uniqueTrianglePartner hab
  have hc_a : c ∈ G.neighborFinset a :=
    (G.mem_neighborFinset a c).mpr (hG.adj_left_uniqueTrianglePartner hab)
  have hc_b : c ∈ G.neighborFinset b :=
    (G.mem_neighborFinset b c).mpr (hG.adj_right_uniqueTrianglePartner hab)
  have hb_a : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
  have ha_b : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
  have hbc : b ≠ c := (hG.adj_right_uniqueTrianglePartner hab).ne
  have hac : a ≠ c := (hG.adj_left_uniqueTrianglePartner hab).ne
  have hsub_a : ({b, c} : Finset V) ⊆ G.neighborFinset a := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsub_b : ({a, c} : Finset V) ⊆ G.neighborFinset b := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard_eq : (G.neighborFinset a \ {b, c}).card = (G.neighborFinset b \ {a, c}).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (hG.neighborEquivOfAdj hab)
  have ha_add := Finset.card_sdiff_add_card_eq_card hsub_a
  have hb_add := Finset.card_sdiff_add_card_eq_card hsub_b
  rw [Finset.card_pair hbc, G.card_neighborFinset_eq_degree] at ha_add
  rw [Finset.card_pair hac, G.card_neighborFinset_eq_degree] at hb_add
  omega

/-- A nontrivial graph satisfying Conditions I--II is connected (Proposition 1). -/
theorem IsUniqueTriangleQuad.connected_of_nontrivial [Nontrivial V]
    {G : SimpleGraph V} (hG : IsUniqueTriangleQuad G) : G.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl u
  · by_cases hadj : G.Adj u v
    · exact hadj.reachable
    · obtain ⟨γ, ⟨hlen, hu, hv⟩, _⟩ := hG.unique_nonedge_quad huv hadj
      obtain ⟨w₁, _, _, hw₁, _, _⟩ :=
        exists_commonNeighbors_of_four_cycle huv hadj γ hlen hu hv
      exact hw₁.1.reachable.trans hw₁.2.symm.reachable

/-- **Proposition 1 (regularity)**: every nonempty finite graph satisfying Conditions I--II is
`k`-regular, where `k` is the degree of any vertex. -/
theorem IsUniqueTriangleQuad.isRegularOfDegree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) :
    ∃ k : ℕ, G.IsRegularOfDegree k := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨G.degree v₀, fun v ↦ ?_⟩
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · rw [Subsingleton.elim v v₀]
  · have hconn := hG.connected_of_nontrivial
    obtain ⟨p⟩ := hconn v₀ v
    suffices h : ∀ {a b : V} (q : G.Walk a b), G.degree a = G.degree b from (h p).symm
    intro a b q
    induction q with
    | nil => rfl
    | cons hadj _ ih => exact (hG.degree_eq_of_adj hadj).trans ih

/-- Every vertex degree is even in a graph satisfying Condition I. -/
theorem IsUniqueTriangleQuad.even_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsUniqueTriangleQuad G) (v : V) : Even (G.degree v) := by
  classical
  let N := G.neighborFinset v
  let f : {x : V // x ∈ N} → {x : V // x ∈ N} := fun x ↦
    ⟨hG.uniqueTrianglePartner ((G.mem_neighborFinset v x.1).mp x.2),
      (G.mem_neighborFinset v _).mpr
        (hG.adj_left_uniqueTrianglePartner ((G.mem_neighborFinset v x.1).mp x.2))⟩
  have hf_inv : Function.Involutive f := fun x ↦
    Subtype.ext (hG.uniqueTrianglePartner_invol ((G.mem_neighborFinset v x.1).mp x.2))
  have hf_nofix : ∀ x, f x ≠ x := fun x hEq ↦ by
    have hadj := hG.adj_right_uniqueTrianglePartner ((G.mem_neighborFinset v x.1).mp x.2)
    have hx : hG.uniqueTrianglePartner ((G.mem_neighborFinset v x.1).mp x.2) = x.1 :=
      congrArg Subtype.val hEq
    rw [hx] at hadj
    exact G.irrefl hadj
  have hev : Even (Fintype.card {x : V // x ∈ N}) := by
    have h2 : ∃ m, Fintype.card {x : V // x ∈ N} = 2 * m := by
      let P : Finset (Finset {x : V // x ∈ N}) :=
        Finset.univ.image fun x ↦ {x, f x}
      have hcard_p : ∀ s ∈ P, s.card = 2 := by
        intro s hs
        rw [Finset.mem_image] at hs
        obtain ⟨x, _, rfl⟩ := hs
        exact Finset.card_pair (hf_nofix x).symm
      have hdisj : (P : Set (Finset {x : V // x ∈ N})).PairwiseDisjoint id := by
        intro s₁ hs₁ s₂ hs₂ hne
        rw [Finset.mem_coe, Finset.mem_image] at hs₁ hs₂
        obtain ⟨x₁, _, rfl⟩ := hs₁
        obtain ⟨x₂, _, rfl⟩ := hs₂
        dsimp [Function.onFun, id]
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
        apply hne
        rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
        · rw [h]
        · rw [h, hf_inv x₂, Finset.pair_comm]
        · rw [← h, hf_inv x₁, Finset.pair_comm]
        · have hx12 : x₁ = x₂ := by rw [← hf_inv x₁, ← hf_inv x₂, h]
          rw [hx12]
      have hbi : P.biUnion id = Finset.univ := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, id_eq]
        refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨{x, f x}, ?_, Finset.mem_insert_self _ _⟩⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
      refine ⟨P.card, ?_⟩
      rw [← Finset.card_univ, ← hbi, Finset.card_biUnion hdisj]
      simp_rw [id_eq]
      rw [Finset.sum_congr rfl hcard_p, Finset.sum_const, smul_eq_mul, mul_comm]
    rcases h2 with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  change Even (Fintype.card {x : V // x ∈ G.neighborFinset v}) at hev
  simpa only [Fintype.card_coe, G.card_neighborFinset_eq_degree] using hev

/-- **Proposition 1 (strong regularity)**: any finite `k`-regular graph satisfying Conditions
I--II is strongly regular with parameters `(n, k, 1, 2)` (so `Even k`). -/
theorem IsUniqueTriangleQuad.isSRGWith [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsUniqueTriangleQuad G) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.IsSRGWith (Fintype.card V) k 1 2 where
  card := rfl
  regular := hreg
  of_adj _ _ huv := hG.card_commonNeighbors_eq_one huv
  of_not_adj _ _ hne hna := hG.card_commonNeighbors_eq_two hne hna

/-- Nonempty form of Proposition 1: returns `k` with `G.IsSRGWith (Fintype.card V) k 1 2` and
`Even k`. -/
theorem IsUniqueTriangleQuad.exists_isSRGWith [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) :
    ∃ k : ℕ, Even k ∧ G.IsSRGWith (Fintype.card V) k 1 2 := by
  obtain ⟨k, hreg⟩ := hG.isRegularOfDegree
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨k, hreg v₀ ▸ hG.even_degree v₀, hG.isSRGWith hreg⟩

/-- Any strongly regular graph with parameters `λ = 1` and `μ = 2` satisfies Conditions I and II. -/
theorem isUniqueTriangleQuad_of_isSRGWith [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k : ℕ} (hsrg : G.IsSRGWith n k 1 2) : IsUniqueTriangleQuad G :=
  isUniqueTriangleQuad_iff_card_commonNeighbors.mpr
    ⟨fun u v huv ↦ hsrg.of_adj u v huv, fun _ _ hne hna ↦ hsrg.of_not_adj hne hna⟩

/-- For finite nonempty graphs, Conditions I and II define precisely the class of strongly regular
graphs with parameters `λ = 1` and `μ = 2`. -/
theorem isUniqueTriangleQuad_iff_exists_isSRGWith [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    IsUniqueTriangleQuad G ↔ ∃ k : ℕ, G.IsSRGWith (Fintype.card V) k 1 2 :=
  ⟨fun hG ↦ let ⟨k, _, hsrg⟩ := hG.exists_isSRGWith; ⟨k, hsrg⟩,
    fun ⟨_, hsrg⟩ ↦ isUniqueTriangleQuad_of_isSRGWith hsrg⟩

/-- For a nonempty `k`-regular graph satisfying Conditions I--II, if `Nontrivial V` then
`2 ≤ k`. -/
theorem IsUniqueTriangleQuad.two_le_degree_of_nontrivial [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) : 2 ≤ k := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have hk_pos : 0 < k := by
    by_contra h0
    have h0' : k = 0 := by omega
    have hn : ¬ G.Adj a b := fun hadj ↦ by
      have ha : G.degree a = 0 := h0' ▸ hreg a
      have hpos : 0 < G.degree a := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hadj⟩
      omega
    obtain ⟨⟨w, hwa, _⟩⟩ := Fintype.card_pos_iff.mp
      (by rw [hG.card_commonNeighbors_eq_two hab hn]; decide)
    have hpos : 0 < G.degree a := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset a w).mpr hwa⟩
    rw [hreg a, h0'] at hpos; omega
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hev : Even k := hreg v₀ ▸ hG.even_degree v₀
  rcases hev with ⟨m, hm⟩
  omega

/-- **Proposition 2** (`\label{prop2}`): for a nonempty `k`-regular graph satisfying Conditions
I--II, `2 * |V(G)| = k ^ 2 + 2`. -/
theorem IsUniqueTriangleQuad.two_mul_card_eq_sq_add_two [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    2 * Fintype.card V = k ^ 2 + 2 := by
  have hsrg := hG.isSRGWith hreg
  have hpar := IsSRGWith.param_eq G hsrg Fintype.card_pos
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hsub : Subsingleton V := ⟨fun a b ↦ by
      by_contra hne
      have hna : ¬ G.Adj a b := fun hadj ↦ by
        have : 0 < G.degree a := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hadj⟩
        rw [hreg a] at this; omega
      obtain ⟨⟨w, hwa, _⟩⟩ := Fintype.card_pos_iff.mp
        (by rw [hG.card_commonNeighbors_eq_two hne hna]; decide)
      have : 0 < G.degree a := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset a w).mpr hwa⟩
      rw [hreg a] at this; omega⟩
    have hle := Fintype.card_le_one_iff_subsingleton.mpr hsub
    have hpos := Fintype.card_pos (α := V)
    have h1 : Fintype.card V = 1 := by omega
    rw [h1]; decide
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have hev : Even k := hreg v₀ ▸ hG.even_degree v₀
    have hk2 : 2 ≤ k := by rcases hev with ⟨m, hm⟩; omega
    have hkn : k + 1 ≤ Fintype.card V := by
      have := G.degree_lt_card_verts v₀
      rw [hreg v₀] at this; exact this
    zify [show 1 ≤ k by omega, show 1 ≤ k - 1 by omega,
      show 1 ≤ Fintype.card V - k by omega, show k ≤ Fintype.card V by omega] at hpar
    have hcard_z : (2 : ℤ) * (Fintype.card V : ℤ) = (k : ℤ) ^ 2 + 2 := by linarith
    exact_mod_cast hcard_z

/-- Proposition 2 in integer-division form: `|V(G)| = (k ^ 2 + 2) / 2` (and `2 ∣ k ^ 2 + 2`). -/
theorem IsUniqueTriangleQuad.card_eq_sq_add_two_div_two [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    Fintype.card V = (k ^ 2 + 2) / 2 := by
  have h := hG.two_mul_card_eq_sq_add_two hreg
  omega

/-- Proposition 2 over `ℝ`. -/
theorem IsUniqueTriangleQuad.card_eq_real [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (Fintype.card V : ℝ) = ((k : ℝ) ^ 2 + 2) / 2 := by
  have h : ((2 * Fintype.card V : ℕ) : ℝ) = ((k ^ 2 + 2 : ℕ) : ℝ) := by
    exact_mod_cast hG.two_mul_card_eq_sq_add_two hreg
  push_cast at h
  linarith

/-- For a nonempty `k`-regular graph satisfying Conditions I--II, `4 ≤ k ↔ k + 1 < |V|`. -/
theorem IsUniqueTriangleQuad.four_le_degree_iff_lt_card [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    4 ≤ k ↔ k + 1 < Fintype.card V := by
  have h2 := hG.two_mul_card_eq_sq_add_two hreg
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hev : Even k := hreg v₀ ▸ hG.even_degree v₀
  rcases hev with ⟨m, hm⟩
  constructor
  · intro hk4
    nlinarith
  · intro hkn
    by_contra hlt
    have hk_le : k ≤ 2 := by omega
    nlinarith

end PartnersAndProp1

/-! ### 4. Concrete Witnesses ($K_3$, Paley $9$, and Empty Boundary) -/

section Witnesses

/-- The complete graph on `Fin 3` (`K₃`) satisfies Conditions I and II. -/
theorem isUniqueTriangleQuad_completeGraph_fin_three :
    IsUniqueTriangleQuad (⊤ : SimpleGraph (Fin 3)) := by
  rw [isUniqueTriangleQuad_iff_card_commonNeighbors]
  refine ⟨fun u v huv ↦ ?_, fun u v hne hna ↦ ?_⟩
  · revert u v huv; decide
  · exact absurd ((top_adj u v).mpr hne) hna

/-- `K₃` is strongly regular with parameters `(3, 2, 1, 2)`. -/
theorem isSRGWith_completeGraph_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsSRGWith 3 2 1 2 :=
  isUniqueTriangleQuad_completeGraph_fin_three.isSRGWith IsRegularOfDegree.top

/-- The Paley graph on `9` vertices (`srg(9, 4, 1, 2)`), represented canonically via Mathlib's
box product `K₃ □ K₃` on `Fin 3 × Fin 3` (Figure 1, left drawing). -/
def paley9 : SimpleGraph (Fin 3 × Fin 3) :=
  (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))

/-- Definitional unfolding of `paley9`. -/
theorem paley9_def :
    paley9 = (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3)) := by rfl

/-- Adjacency characterization for `paley9`. -/
@[simp]
theorem paley9_adj_iff (u v : Fin 3 × Fin 3) :
    paley9.Adj u v ↔ (u.1 ≠ v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2) := by
  rw [paley9_def, boxProd_adj]
  simp only [top_adj]
  tauto

/-- Decidable adjacency instance for `paley9`. -/
instance instDecidableRelPaley9Adj : DecidableRel paley9.Adj :=
  fun u v ↦ decidable_of_iff
    ((u.1 ≠ v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)) (paley9_adj_iff u v).symm

/-- `paley9` satisfies Conditions I and II (`λ = 1` and `μ = 2`). -/
theorem isUniqueTriangleQuad_paley9 : IsUniqueTriangleQuad paley9 := by
  rw [isUniqueTriangleQuad_iff_card_commonNeighbors]
  refine ⟨fun u v huv ↦ ?_, fun u v hne hna ↦ ?_⟩
  · revert u v huv; decide
  · revert u v hne hna; decide

/-- `paley9` is `4`-regular. -/
theorem isRegularOfDegree_paley9 : paley9.IsRegularOfDegree 4 := by
  intro u; revert u; decide

/-- `paley9` is strongly regular with parameters `(9, 4, 1, 2)`. -/
theorem isSRGWith_paley9 : paley9.IsSRGWith 9 4 1 2 :=
  isUniqueTriangleQuad_paley9.isSRGWith isRegularOfDegree_paley9

/-- The empty graph on `Empty` vacuously satisfies Conditions I and II and is `0`-regular,
showing why Proposition 2 requires `[Nonempty V]`. -/
theorem isUniqueTriangleQuad_empty :
    IsUniqueTriangleQuad (⊥ : SimpleGraph Empty) :=
  ⟨fun u ↦ u.elim, fun u ↦ u.elim⟩

/-- The empty graph fails Proposition 2 (`2 * 0 ≠ 0 ^ 2 + 2`). -/
theorem not_prop2_empty :
    2 * Fintype.card Empty ≠ 0 ^ 2 + 2 := by
  decide

end Witnesses

end Papers.arxiv_2409_10620
