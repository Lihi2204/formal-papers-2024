/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas D. H. Coleman, Isaac K. Dilley,
   "Every group-embeddable monoid arises as the bimorphism monoid of some graph",
   arXiv:2401.02775, https://arxiv.org/abs/2401.02775, DOI: https://doi.org/10.5070/c64264240.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02775.RigidGadgets

/-!
# Modified Cayley Graphs of Groups and Bimorphism Realization

This module formalizes de Groot's modified Cayley graph of a group `G`, its bimorphism and
automorphism classification for `2 < #G`, sharpness at `#G = 2`, and the de Groot–Sabidussi group
realization theorem for arbitrary groups (`main.tex`, lines 165–182
and 535–699). For any `G : Type u` with `[Group G]`, `Papers.arxiv_2401_02775.modifiedCayleyGraph
G` lives in
`Type u` (zero universe bump, no cardinality hypothesis) and replaces each non-identity step
`g ↦ g * a` (`a ≠ 1`) by `g — (g, a) — (g, p_a) — (g * a)` with a copy `(g, R_a)` of
`Papers.arxiv_2401_02775.deGrootFamilyGraph (#G) {x : G // x ≠ 1} a` attached at `(g, p_a)`. When
`2 < #G`
(generalizing `|G| > 3` to `|G| ≥ 3`), every bimorphism comes from left multiplication by a unique
group element, giving `(modifiedCayleyGraph G ≃g modifiedCayleyGraph G) ≃* G` and
`(modifiedCayleyGraph G).Bimorphism ≃* G`. Combining with `(⊥ : SimpleGraph G)` for `#G ≤ 2` yields
the de Groot–Sabidussi theorem for all groups `G : Type u`.

## Main declarations

- **Cut-bridge acyclicity & cycle preservation**: `Papers.arxiv_2401_02775.BiHom.isCycle_map`,
  `Papers.arxiv_2401_02775.BiHom.mapWalk_isCycle`,
  `Papers.arxiv_2401_02775.Bimorphism.isCycle_map`,
  `Papers.arxiv_2401_02775.Bimorphism.mapWalk_isCycle`,
  `Papers.arxiv_2401_02775.not_isCycle_of_cut_bridge_isAcyclic`,
  `Papers.arxiv_2401_02775.not_isCycle_of_mem_support_of_cut_bridge_isAcyclic`.
- **Construction & gadget subgraphs**: `Papers.arxiv_2401_02775.ModifiedCayleyVert`,
  `Papers.arxiv_2401_02775.ModifiedCayleyAdj`, `Papers.arxiv_2401_02775.modifiedCayleyGraph`,
  `Papers.arxiv_2401_02775.modifiedCayleyGadgetSet`,
  `Papers.arxiv_2401_02775.modifiedCayleyGadgetEmbedding`,
  `Papers.arxiv_2401_02775.modifiedCayleyGadgetIso`,
  `Papers.arxiv_2401_02775.modifiedCayleyGadgetFamily`.
- **Degrees, `6`-cycles & punctured-gadget acyclicity**:
  `Papers.arxiv_2401_02775.card_neighborSet_modifiedCayley_edge`,
  `Papers.arxiv_2401_02775.card_neighborSet_modifiedCayley_gadget_leafP`,
  `Papers.arxiv_2401_02775.lt_card_neighborSet_modifiedCayley_gadget_of_ne_leafP`,
  `Papers.arxiv_2401_02775.neighborSetModifiedCayleyGrpEquiv`,
  `Papers.arxiv_2401_02775.card_neighborSet_modifiedCayley_grp_le`,
  `Papers.arxiv_2401_02775.nontrivial_ne_one_of_two_lt_card`,
  `Papers.arxiv_2401_02775.four_le_card_neighborSet_modifiedCayley_grp`,
  `Papers.arxiv_2401_02775.modifiedCayleySixCycle`,
  `Papers.arxiv_2401_02775.isCycle_modifiedCayleySixCycle`,
  `Papers.arxiv_2401_02775.not_isCycle_modifiedCayley_gadget_of_ne_leafP`.
- **Bimorphism rigidity on gadgets & Cayley triples (`2 < #G`)**:
  `Papers.arxiv_2401_02775.modifiedCayleyBimorphism_grp_mem_range`,
  `Papers.arxiv_2401_02775.modifiedCayleyGroupMap`,
  `Papers.arxiv_2401_02775.modifiedCayleyBimorphism_grp`,
  `Papers.arxiv_2401_02775.modifiedCayleyBimorphism_gadget`,
  `Papers.arxiv_2401_02775.modifiedCayleyBimorphism_image_gadgetSet`,
  `Papers.arxiv_2401_02775.modifiedCayleyBimorphism_image_gadgetFamily`,
  `Papers.arxiv_2401_02775.modifiedCayleyBimorphism_edge`,
  `Papers.arxiv_2401_02775.modifiedCayleyGroupMap_mul`,
  `Papers.arxiv_2401_02775.modifiedCayleyBimorphism_grp_mul`.
- **Left-multiplication action & monoid/automorphism isomorphisms**:
  `Papers.arxiv_2401_02775.modifiedCayleyLeftMulIso`,
  `Papers.arxiv_2401_02775.modifiedCayleyLeftMulHom`,
  `Papers.arxiv_2401_02775.modifiedCayleyLeftMulBimorphismHom`,
  `Papers.arxiv_2401_02775.modifiedCayleyGroupMap_eq_mul`,
  `Papers.arxiv_2401_02775.eq_modifiedCayleyLeftMulBimorphismHom`,
  `Papers.arxiv_2401_02775.existsUnique_modifiedCayleyBimorphism_grp_eq`,
  `Papers.arxiv_2401_02775.bijective_toBimorphismHom_modifiedCayleyGraph`,
  `Papers.arxiv_2401_02775.modifiedCayleyAutMulEquivBimorphism`,
  `Papers.arxiv_2401_02775.modifiedCayleyBimorphismMulEquivAut`,
  `Papers.arxiv_2401_02775.modifiedCayleyBimorphismMulEquiv`,
  `Papers.arxiv_2401_02775.modifiedCayleyAutMulEquiv`.
- **Sharpness at `#G = 2` & de Groot–Sabidussi theorem for all groups**:
  `Papers.arxiv_2401_02775.card_multiplicative_zmod_two`,
  `Papers.arxiv_2401_02775.zmodTwoNonone`,
  `Papers.arxiv_2401_02775.modifiedCayleyZModTwoSwapIso`,
  `Papers.arxiv_2401_02775.modifiedCayleyZModTwoSwapIso_grp_one`,
  `Papers.arxiv_2401_02775.not_surjective_modifiedCayleyLeftMulHom_zmod_two`,
  `Papers.arxiv_2401_02775.isEmpty_modifiedCayleyAut_mulEquiv_zmod_two`,
  `Papers.arxiv_2401_02775.isEmpty_modifiedCayleyBimorphism_mulEquiv_zmod_two`,
  `Papers.arxiv_2401_02775.exists_simpleGraph_bimorphism_and_aut_mulEquiv_group`.

## Source correspondence

Corresponds to `main.tex` (lines 165–182 and 535–699):
- `\label{cayley}` (lines 537–551) and `(g, R_a)`, `R(g)` (lines 557–559):
  `Papers.arxiv_2401_02775.ModifiedCayleyVert`, `Papers.arxiv_2401_02775.ModifiedCayleyAdj`,
  `Papers.arxiv_2401_02775.modifiedCayleyGraph`,
  `Papers.arxiv_2401_02775.modifiedCayleyGadgetSet`,
  `Papers.arxiv_2401_02775.modifiedCayleyGadgetEmbedding`,
  `Papers.arxiv_2401_02775.modifiedCayleyGadgetIso`,
  `Papers.arxiv_2401_02775.modifiedCayleyGadgetFamily`.
- `\label{holefiller}` (lines 648–662): `Papers.arxiv_2401_02775.modifiedCayleyBimorphism_gadget`,
  `Papers.arxiv_2401_02775.modifiedCayleyBimorphism_image_gadgetSet`,
  `Papers.arxiv_2401_02775.modifiedCayleyBimorphism_image_gadgetFamily`.
- `\label{betainside}` (lines 664–670): `Papers.arxiv_2401_02775.modifiedCayleyBimorphism_edge`,
  `Papers.arxiv_2401_02775.modifiedCayleyGroupMap_mul`,
  `Papers.arxiv_2401_02775.modifiedCayleyBimorphism_grp_mul`.
- `\label{biautG}` (lines 672–697): `Papers.arxiv_2401_02775.modifiedCayleyLeftMulIso`,
  `Papers.arxiv_2401_02775.modifiedCayleyLeftMulHom`,
  `Papers.arxiv_2401_02775.modifiedCayleyLeftMulBimorphismHom`,
  `Papers.arxiv_2401_02775.existsUnique_modifiedCayleyBimorphism_grp_eq`,
  `Papers.arxiv_2401_02775.bijective_toBimorphismHom_modifiedCayleyGraph`,
  `Papers.arxiv_2401_02775.modifiedCayleyAutMulEquivBimorphism`,
  `Papers.arxiv_2401_02775.modifiedCayleyBimorphismMulEquiv`,
  `Papers.arxiv_2401_02775.modifiedCayleyAutMulEquiv`.
- Cardinality remark (lines 553–555) and de Groot–Sabidussi group realization (lines 167–180):
  `Papers.arxiv_2401_02775.modifiedCayleyZModTwoSwapIso`,
  `Papers.arxiv_2401_02775.not_surjective_modifiedCayleyLeftMulHom_zmod_two`,
  `Papers.arxiv_2401_02775.isEmpty_modifiedCayleyAut_mulEquiv_zmod_two`,
  `Papers.arxiv_2401_02775.isEmpty_modifiedCayleyBimorphism_mulEquiv_zmod_two`,
  `Papers.arxiv_2401_02775.exists_simpleGraph_bimorphism_and_aut_mulEquiv_group`.

## Formalization Notes

None.-/

@[expose] public section

universe u

namespace Papers.arxiv_2401_02775

open SimpleGraph

open Cardinal

/-! ### 1. Cut-Bridge Acyclicity and Cycle Preservation -/

section CutBridgeAcyclicity

variable {V W : Type*}

/-- Mapping a closed walk along a bijective graph homomorphism preserves and reflects `IsCycle`. -/
@[simp, grind =] theorem BiHom.isCycle_map {Γ : SimpleGraph V} {H : SimpleGraph W}
    (α : Γ.BiHom H) {u : V} {c : Γ.Walk u u} : (c.map α.toHom).IsCycle ↔ c.IsCycle :=
  Walk.isCycle_map_iff_of_injective α.injective

/-- Every bijective graph homomorphism maps cycles to cycles. -/
theorem BiHom.mapWalk_isCycle {Γ : SimpleGraph V} {H : SimpleGraph W} (α : Γ.BiHom H) {u : V}
    {c : Γ.Walk u u} (hc : c.IsCycle) : (c.map α.toHom).IsCycle := hc.map α.injective

/-- Mapping a closed walk along a graph bimorphism preserves and reflects `IsCycle`. -/
@[simp, grind =] theorem Bimorphism.isCycle_map {Γ : SimpleGraph V} (β : Γ.Bimorphism) {u : V}
    {c : Γ.Walk u u} : (c.map β.toHom).IsCycle ↔ c.IsCycle := BiHom.isCycle_map β.toBiHom

/-- Every graph bimorphism maps cycles to cycles. -/
theorem Bimorphism.mapWalk_isCycle {Γ : SimpleGraph V} (β : Γ.Bimorphism) {u : V}
    {c : Γ.Walk u u} (hc : c.IsCycle) : (c.map β.toHom).IsCycle := hc.map β.injective

private lemma mem_support_of_cut_bridge {Γ : SimpleGraph V} {S : Set V} {u₀ : V}
    (hcut : ∀ s ∈ S, ∀ y, Γ.Adj s y → y ∈ S ∨ y = u₀) {a b : V} (w : Γ.Walk a b)
    (ha : a ∈ S) (hb : b ∉ S) : u₀ ∈ w.support := by
  induction w with
  | nil => exact (hb ha).elim
  | @cons a a' b hadj w' ih =>
    rw [Walk.support_cons, List.mem_cons]
    exact (hcut a ha a' hadj).elim (fun ha' ↦ Or.inr (ih ha' hb))
      (fun h ↦ h ▸ Or.inr w'.start_mem_support)

/-- **Cut-bridge acyclicity criterion**: if `S : Set V` and a bridge vertex `u₀ ∉ S` satisfy
`∀ s ∈ S, ∀ y, Γ.Adj s y → y ∈ S ∨ y = u₀` and `Γ.induce (S ∪ {u₀})` is acyclic, then no cycle in
`Γ` is based at any `x ∈ S`. -/
theorem not_isCycle_of_cut_bridge_isAcyclic {Γ : SimpleGraph V} {S : Set V} {u₀ : V}
    (hu₀ : u₀ ∉ S) (hcut : ∀ s ∈ S, ∀ y, Γ.Adj s y → y ∈ S ∨ y = u₀)
    (hacyc : (Γ.induce (S ∪ {u₀})).IsAcyclic) {x : V} (hx : x ∈ S) (c : Γ.Walk x x) :
    ¬ c.IsCycle := by
  intro hc
  by_cases hall : ∀ z ∈ c.support, z ∈ S ∪ {u₀}
  · have hmap : ((c.induce (S ∪ {u₀}) hall).map (Embedding.induce (S ∪ {u₀})).toHom).IsCycle := by
      rw [Walk.map_induce]; exact hc
    exact hacyc (c.induce (S ∪ {u₀}) hall) (Walk.IsCycle.of_map hmap)
  · push Not at hall
    obtain ⟨z, hz, hz_not⟩ := hall
    have hzS : z ∉ S := fun h ↦ hz_not (Set.mem_union_left _ h)
    obtain ⟨p₁, p₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hz
    have h₁ : u₀ ∈ p₁.support.tail := (p₁.mem_support_iff.mp
      (mem_support_of_cut_bridge hcut p₁ hx hzS)).resolve_left (fun h ↦ hu₀ (h ▸ hx))
    have h₂_rev : u₀ ∈ p₂.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using
        mem_support_of_cut_bridge hcut p₂.reverse hx hzS
    have h₂ : u₀ ∈ p₂.support.tail :=
      (p₂.mem_support_iff.mp h₂_rev).resolve_left (fun h ↦ hz_not (Set.mem_union_right _ h.symm))
    have hnodup := hc.support_nodup
    rw [Walk.tail_support_append, List.nodup_append] at hnodup
    exact hnodup.2.2 u₀ h₁ u₀ h₂ rfl

/-- Under `not_isCycle_of_cut_bridge_isAcyclic`, no cycle in `Γ` visits any vertex `x ∈ S`. -/
theorem not_isCycle_of_mem_support_of_cut_bridge_isAcyclic {Γ : SimpleGraph V} {S : Set V}
    {u₀ : V} (hu₀ : u₀ ∉ S) (hcut : ∀ s ∈ S, ∀ y, Γ.Adj s y → y ∈ S ∨ y = u₀)
    (hacyc : (Γ.induce (S ∪ {u₀})).IsAcyclic) {v x : V} (hx : x ∈ S) {c : Γ.Walk v v}
    (hxc : x ∈ c.support) : ¬ c.IsCycle := by
  classical
  exact fun hc ↦ not_isCycle_of_cut_bridge_isAcyclic hu₀ hcut hacyc hx (c.rotate x hxc)
    (hc.rotate hxc)

end CutBridgeAcyclicity

/-! ### 2. Modified Cayley Graph Construction and Gadget Subgraphs -/

section Construction

/-- Vertex carrier in `Type u` of the modified Cayley graph of a group `G : Type u`. -/
inductive ModifiedCayleyVert (G : Type u) [Group G] : Type u
  /-- Underlying group element vertex `g ∈ G`. -/
  | grp (g : G)
  /-- Subdivided edge vertex `(g, a)` for `g ∈ G` and `a ∈ G \ {1}`. -/
  | edge (g : G) (a : {a : G // a ≠ 1})
  /-- Vertex `(g, v)` in the copy `(g, R_a)` of the `a`-th de Groot gadget attached at `g`. -/
  | gadget (g : G) (a : {a : G // a ≠ 1}) (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a)

/-- Symmetric, loopless adjacency relation of `modifiedCayleyGraph G`. -/
inductive ModifiedCayleyAdj (G : Type u) [Group G] :
    ModifiedCayleyVert G → ModifiedCayleyVert G → Prop
  /-- Adjacency between `g` and `(g, a)`. -/
  | grp_edge (g : G) (a : {a : G // a ≠ 1}) : ModifiedCayleyAdj G (.grp g) (.edge g a)
  /-- Symmetric adjacency between `(g, a)` and `g`. -/
  | edge_grp (g : G) (a : {a : G // a ≠ 1}) : ModifiedCayleyAdj G (.edge g a) (.grp g)
  /-- Adjacency between `(g, a)` and `(g, p_a)`. -/
  | edge_leafP (g : G) (a : {a : G // a ≠ 1}) :
      ModifiedCayleyAdj G (.edge g a) (.gadget g a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a))
  /-- Symmetric adjacency between `(g, p_a)` and `(g, a)`. -/
  | leafP_edge (g : G) (a : {a : G // a ≠ 1}) :
      ModifiedCayleyAdj G (.gadget g a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a)) (.edge g a)
  /-- Adjacency between `(g, p_a)` and `g * a`. -/
  | leafP_grp (g : G) (a : {a : G // a ≠ 1}) :
      ModifiedCayleyAdj G (.gadget g a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a))
        (.grp (g * a.1))
  /-- Symmetric adjacency between `g * a` and `(g, p_a)`. -/
  | grp_leafP (g : G) (a : {a : G // a ≠ 1}) :
      ModifiedCayleyAdj G (.grp (g * a.1))
        (.gadget g a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a))
  /-- Internal gadget adjacency between `(g, v)` and `(g, w)` in `(g, R_a)`. -/
  | gadget_gadget (g : G) (a : {a : G // a ≠ 1})
      {v w : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a}
      (h : (deGrootFamilyGraph (#G) {x : G // x ≠ 1} a).Adj v w) :
      ModifiedCayleyAdj G (.gadget g a v) (.gadget g a w)

/-- The **modified Cayley graph** of a group `G` with respect to `A = G \ {1}`, replacing every
step `(g, g * a)` by `g — (g, a) — (g, p_a) — (g * a)` with `deGrootFamilyGraph (#G) _ a` attached
at `(g, p_a)`. -/
def modifiedCayleyGraph (G : Type u) [Group G] : SimpleGraph (ModifiedCayleyVert G) where
  Adj := ModifiedCayleyAdj G
  symm := ⟨fun _ _ h ↦ by
    cases h with
    | grp_edge g a => exact .edge_grp g a
    | edge_grp g a => exact .grp_edge g a
    | edge_leafP g a => exact .leafP_edge g a
    | leafP_edge g a => exact .edge_leafP g a
    | leafP_grp g a => exact .grp_leafP g a
    | grp_leafP g a => exact .leafP_grp g a
    | gadget_gadget g a hadj => exact .gadget_gadget g a hadj.symm⟩
  loopless := ⟨fun _ h ↦ by cases h with | gadget_gadget _ _ hadj => exact hadj.ne rfl⟩

section GraphAPI

variable {G : Type u} [Group G]

lemma modifiedCayleyGraph_adj_def (x y : ModifiedCayleyVert G) :
    (modifiedCayleyGraph G).Adj x y = ModifiedCayleyAdj G x y := rfl

@[simp] theorem modifiedCayleyGraph_adj_grp_grp (g h : G) :
    ¬ (modifiedCayleyGraph G).Adj (.grp g) (.grp h) := by rintro ⟨⟩

@[simp] theorem modifiedCayleyGraph_adj_edge_edge (g₁ g₂ : G) (a₁ a₂ : {a : G // a ≠ 1}) :
    ¬ (modifiedCayleyGraph G).Adj (.edge g₁ a₁) (.edge g₂ a₂) := by rintro ⟨⟩

@[simp, grind =] theorem modifiedCayleyGraph_adj_grp_edge (g h : G) (a : {a : G // a ≠ 1}) :
    (modifiedCayleyGraph G).Adj (.grp g) (.edge h a) ↔ g = h :=
  ⟨fun h' ↦ by cases h'; rfl, fun h' ↦ h' ▸ ModifiedCayleyAdj.grp_edge g a⟩

@[simp, grind =] theorem modifiedCayleyGraph_adj_edge_grp (g : G) (a : {a : G // a ≠ 1}) (h : G) :
    (modifiedCayleyGraph G).Adj (.edge g a) (.grp h) ↔ g = h :=
  ⟨fun h' ↦ by cases h'; rfl, fun h' ↦ h' ▸ ModifiedCayleyAdj.edge_grp g a⟩

@[simp, grind =] theorem modifiedCayleyGraph_adj_grp_gadget (g h : G) (a : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) :
    (modifiedCayleyGraph G).Adj (.grp g) (.gadget h a v) ↔
      g = h * a.1 ∧ v = deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a :=
  ⟨fun hadj ↦ by cases hadj; exact ⟨rfl, rfl⟩,
   fun ⟨hg, hv⟩ ↦ by subst hg hv; exact ModifiedCayleyAdj.grp_leafP h a⟩

@[simp, grind =] theorem modifiedCayleyGraph_adj_gadget_grp (h : G) (a : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) (g : G) :
    (modifiedCayleyGraph G).Adj (.gadget h a v) (.grp g) ↔
      g = h * a.1 ∧ v = deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a := by
  rw [adj_comm, modifiedCayleyGraph_adj_grp_gadget]

@[simp, grind =] theorem modifiedCayleyGraph_adj_edge_gadget (g₁ g₂ : G)
    (a₁ a₂ : {a : G // a ≠ 1}) (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a₂) :
    (modifiedCayleyGraph G).Adj (.edge g₁ a₁) (.gadget g₂ a₂ v) ↔
      g₁ = g₂ ∧ a₁ = a₂ ∧ v = deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a₂ :=
  ⟨fun hadj ↦ by cases hadj; exact ⟨rfl, rfl, rfl⟩,
   fun ⟨hg, ha, hv⟩ ↦ by subst hg ha hv; exact ModifiedCayleyAdj.edge_leafP g₁ a₁⟩

@[simp, grind =] theorem modifiedCayleyGraph_adj_gadget_edge (g₂ : G) (a₂ : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a₂) (g₁ : G) (a₁ : {a : G // a ≠ 1}) :
    (modifiedCayleyGraph G).Adj (.gadget g₂ a₂ v) (.edge g₁ a₁) ↔
      g₁ = g₂ ∧ a₁ = a₂ ∧ v = deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a₂ := by
  rw [adj_comm, modifiedCayleyGraph_adj_edge_gadget]

@[simp, grind =] theorem modifiedCayleyGraph_adj_gadget_gadget_same (g : G)
    (a : {a : G // a ≠ 1}) (v w : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) :
    (modifiedCayleyGraph G).Adj (.gadget g a v) (.gadget g a w) ↔
      (deGrootFamilyGraph (#G) {x : G // x ≠ 1} a).Adj v w :=
  ⟨fun hadj ↦ by cases hadj with | gadget_gadget _ _ h => exact h,
   ModifiedCayleyAdj.gadget_gadget g a⟩

/-- Two gadget vertices are adjacent iff they lie in the same `(g, R_a)` and are adjacent there. -/
theorem modifiedCayleyGraph_adj_gadget_gadget (g₁ g₂ : G) (a₁ a₂ : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a₁)
    (w : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a₂) :
    (modifiedCayleyGraph G).Adj (.gadget g₁ a₁ v) (.gadget g₂ a₂ w) ↔
      g₁ = g₂ ∧ ∃ ha : a₁ = a₂, (deGrootFamilyGraph (#G) {x : G // x ≠ 1} a₂).Adj (ha ▸ v) w :=
  ⟨fun hadj ↦ by cases hadj with | gadget_gadget _ _ h => exact ⟨rfl, rfl, h⟩,
   fun ⟨hg, ha, h⟩ ↦ by subst hg ha; exact ModifiedCayleyAdj.gadget_gadget g₁ a₁ h⟩

/-- Characterization of all neighbors of `.grp g` in `modifiedCayleyGraph G`. -/
theorem modifiedCayleyGraph_adj_grp_iff (g : G) (y : ModifiedCayleyVert G) :
    (modifiedCayleyGraph G).Adj (.grp g) y ↔
      (∃ a : {a : G // a ≠ 1}, y = .edge g a) ∨
        ∃ a : {a : G // a ≠ 1},
          y = .gadget (g * a.1⁻¹) a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a) := by
  cases y with
  | grp _ => simp
  | edge h a =>
    simp only [modifiedCayleyGraph_adj_grp_edge, ModifiedCayleyVert.edge.injEq, reduceCtorEq,
      exists_false, or_false]
    exact ⟨fun hg ↦ ⟨a, hg.symm, rfl⟩, fun ⟨_, hg, ha⟩ ↦ by subst hg ha; rfl⟩
  | gadget h a v =>
    simp only [modifiedCayleyGraph_adj_grp_gadget, reduceCtorEq, exists_false, false_or]
    exact ⟨fun ⟨hg, hv⟩ ↦ ⟨a, by subst hg hv; simp⟩,
      fun ⟨_, hy⟩ ↦ by cases hy; exact ⟨(inv_mul_cancel_right g a.1).symm, rfl⟩⟩

/-- Characterization of all neighbors of `.edge g a` in `modifiedCayleyGraph G`. -/
theorem modifiedCayleyGraph_adj_edge_iff (g : G) (a : {a : G // a ≠ 1})
    (y : ModifiedCayleyVert G) :
    (modifiedCayleyGraph G).Adj (.edge g a) y ↔
      y = .grp g ∨ y = .gadget g a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a) := by
  cases y with
  | grp _ => simp [eq_comm]
  | edge _ _ => simp
  | gadget _ _ _ =>
    simp only [modifiedCayleyGraph_adj_edge_gadget, reduceCtorEq, false_or]
    exact ⟨fun ⟨hg, hb, hv⟩ ↦ by subst hg hb hv; rfl, fun hy ↦ by cases hy; exact ⟨rfl, rfl, rfl⟩⟩

/-- Characterization of all neighbors of `.gadget g a p_a` in `modifiedCayleyGraph G`. -/
theorem modifiedCayleyGraph_adj_gadget_leafP_iff (g : G) (a : {a : G // a ≠ 1})
    (y : ModifiedCayleyVert G) :
    (modifiedCayleyGraph G).Adj
        (.gadget g a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a)) y ↔
      y = .edge g a ∨ y = .grp (g * a.1) ∨
        y = .gadget g a (deGrootFamilyRootQ (#G) {x : G // x ≠ 1} a) := by
  cases y with
  | grp _ => simp
  | edge _ _ => simp [eq_comm]
  | gadget _ _ _ =>
    rw [modifiedCayleyGraph_adj_gadget_gadget]
    simp only [reduceCtorEq, false_or]
    refine ⟨fun ⟨hg, hb, hadj⟩ ↦ ?_, fun hy ↦ by
      cases hy; exact ⟨rfl, rfl, deGrootFamilyGraph_adj_leafP_rootQ (#G) {x : G // x ≠ 1} a⟩⟩
    subst hg hb; rw [deGrootFamilyGraph_adj_leafP_iff] at hadj; exact hadj ▸ rfl

/-- Characterization of all neighbors of `.gadget g a v` (`v ≠ p_a`) in `modifiedCayleyGraph G`. -/
theorem modifiedCayleyGraph_adj_gadget_of_ne_leafP_iff {g : G} {a : {a : G // a ≠ 1}}
    {v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a}
    (hv : v ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a) (y : ModifiedCayleyVert G) :
    (modifiedCayleyGraph G).Adj (.gadget g a v) y ↔
      ∃ w : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a,
        (deGrootFamilyGraph (#G) {x : G // x ≠ 1} a).Adj v w ∧ y = .gadget g a w := by
  cases y with
  | grp _ => simp [hv]
  | edge _ _ => simp [hv]
  | gadget _ _ w =>
    rw [modifiedCayleyGraph_adj_gadget_gadget]
    exact ⟨fun ⟨hg, hb, hadj⟩ ↦ by subst hg hb; exact ⟨w, hadj, rfl⟩,
      fun ⟨_, hadj, hy⟩ ↦ by cases hy; exact ⟨rfl, rfl, hadj⟩⟩

/-- Vertex set `(g, R_a)` of the `a`-th gadget attached at `g` in `modifiedCayleyGraph G`. -/
def modifiedCayleyGadgetSet (g : G) (a : {a : G // a ≠ 1}) : Set (ModifiedCayleyVert G) :=
  Set.range (ModifiedCayleyVert.gadget g a)

lemma modifiedCayleyGadgetSet_def (g : G) (a : {a : G // a ≠ 1}) :
    modifiedCayleyGadgetSet g a = Set.range (ModifiedCayleyVert.gadget g a) := rfl

/-- Membership characterization for `modifiedCayleyGadgetSet g a`. -/
theorem mem_modifiedCayleyGadgetSet_iff (g : G) (a : {a : G // a ≠ 1})
    (x : ModifiedCayleyVert G) :
    x ∈ modifiedCayleyGadgetSet g a ↔
      ∃ v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a, x = .gadget g a v := by
  simp only [modifiedCayleyGadgetSet, Set.mem_range, eq_comm]

@[simp] lemma grp_notMem_modifiedCayleyGadgetSet (g h : G) (a : {a : G // a ≠ 1}) :
    ModifiedCayleyVert.grp h ∉ modifiedCayleyGadgetSet g a := by rintro ⟨_, ⟨⟩⟩
@[simp] lemma edge_notMem_modifiedCayleyGadgetSet (g h : G) (a b : {a : G // a ≠ 1}) :
    ModifiedCayleyVert.edge h b ∉ modifiedCayleyGadgetSet g a := by rintro ⟨_, ⟨⟩⟩

@[simp, grind =] lemma gadget_mem_modifiedCayleyGadgetSet_iff (g h : G) (a b : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} b) :
    ModifiedCayleyVert.gadget h b v ∈ modifiedCayleyGadgetSet g a ↔ h = g ∧ b = a := by
  rw [mem_modifiedCayleyGadgetSet_iff]
  exact ⟨fun ⟨_, hw⟩ ↦ by cases hw; exact ⟨rfl, rfl⟩,
    fun ⟨hh, hb⟩ ↦ by subst hh hb; exact ⟨v, rfl⟩⟩

/-- Graph embedding of the `a`-th de Groot gadget into `modifiedCayleyGraph G` at `g`. -/
noncomputable def modifiedCayleyGadgetEmbedding (g : G) (a : {a : G // a ≠ 1}) :
    deGrootFamilyGraph (#G) {x : G // x ≠ 1} a ↪g modifiedCayleyGraph G where
  toEmbedding := ⟨ModifiedCayleyVert.gadget g a, fun _ _ h ↦ by cases h; rfl⟩
  map_rel_iff' {v w} := modifiedCayleyGraph_adj_gadget_gadget_same g a v w

lemma modifiedCayleyGadgetEmbedding_def (g : G) (a : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) :
    modifiedCayleyGadgetEmbedding g a v = .gadget g a v := rfl
@[simp, grind =] lemma modifiedCayleyGadgetEmbedding_apply (g : G) (a : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) :
    modifiedCayleyGadgetEmbedding g a v = .gadget g a v := rfl

/-- Graph isomorphism between `deGrootFamilyGraph (#G) {x : G // x ≠ 1} a` and the induced
subgraph `(g, R_a)` of `modifiedCayleyGraph G` on `modifiedCayleyGadgetSet g a`. -/
noncomputable def modifiedCayleyGadgetIso (g : G) (a : {a : G // a ≠ 1}) :
    deGrootFamilyGraph (#G) {x : G // x ≠ 1} a ≃g
      (modifiedCayleyGraph G).induce (modifiedCayleyGadgetSet g a) where
  toEquiv := Equiv.ofInjective (ModifiedCayleyVert.gadget g a)
    (modifiedCayleyGadgetEmbedding g a).injective
  map_rel_iff' {v w} := by
    change (modifiedCayleyGraph G).Adj (.gadget g a v) (.gadget g a w) ↔ _
    exact modifiedCayleyGraph_adj_gadget_gadget_same g a v w

lemma modifiedCayleyGadgetIso_def (g : G) (a : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) :
    (modifiedCayleyGadgetIso g a v : ModifiedCayleyVert G) = .gadget g a v := rfl
@[simp, grind =] lemma modifiedCayleyGadgetIso_apply_coe (g : G) (a : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) :
    (modifiedCayleyGadgetIso g a v : ModifiedCayleyVert G) = .gadget g a v := rfl

/-- Family `R(g) = {(g, R_a) : a ∈ G \ {1}}` of gadget vertex sets attached to `g`. -/
def modifiedCayleyGadgetFamily (g : G) : Set (Set (ModifiedCayleyVert G)) :=
  Set.range (modifiedCayleyGadgetSet g)

lemma modifiedCayleyGadgetFamily_def (g : G) :
    modifiedCayleyGadgetFamily g = Set.range (modifiedCayleyGadgetSet g) := rfl

/-- Membership characterization for `modifiedCayleyGadgetFamily g`. -/
theorem mem_modifiedCayleyGadgetFamily_iff (g : G) (S : Set (ModifiedCayleyVert G)) :
    S ∈ modifiedCayleyGadgetFamily g ↔ ∃ a : {a : G // a ≠ 1}, modifiedCayleyGadgetSet g a = S :=
  Iff.rfl

end GraphAPI

end Construction

/-! ### 3. Neighborhood Cardinalities, `6`-Cycles, and Punctured-Gadget Acyclicity -/

section DegreesAndCycles

variable {G : Type u} [Group G]

/-- The neighborhood of `.edge g a` in `modifiedCayleyGraph G` is `{.grp g, .gadget g a p_a}`. -/
@[simp, grind =] theorem neighborSet_modifiedCayley_edge (g : G) (a : {a : G // a ≠ 1}) :
    (modifiedCayleyGraph G).neighborSet (.edge g a) =
      {.grp g, .gadget g a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a)} := by
  ext y; exact modifiedCayleyGraph_adj_edge_iff g a y

/-- Every edge vertex `.edge g a` has neighborhood cardinality `2`. -/
theorem card_neighborSet_modifiedCayley_edge (g : G) (a : {a : G // a ≠ 1}) :
    #((modifiedCayleyGraph G).neighborSet (.edge g a)) = 2 := by
  rw [neighborSet_modifiedCayley_edge, Cardinal.mk_insert (by simp), Cardinal.mk_singleton,
    one_add_one_eq_two]

/-- The neighborhood of `.gadget g a p_a` in `modifiedCayleyGraph G` is
`{.edge g a, .grp (g * a.1), .gadget g a q_a}`. -/
@[simp, grind =] theorem neighborSet_modifiedCayley_gadget_leafP (g : G) (a : {a : G // a ≠ 1}) :
    (modifiedCayleyGraph G).neighborSet
        (.gadget g a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a)) =
      {.edge g a, .grp (g * a.1), .gadget g a (deGrootFamilyRootQ (#G) {x : G // x ≠ 1} a)} := by
  ext y; exact modifiedCayleyGraph_adj_gadget_leafP_iff g a y

/-- Every gadget leaf `.gadget g a p_a` has neighborhood cardinality `3`. -/
theorem card_neighborSet_modifiedCayley_gadget_leafP (g : G) (a : {a : G // a ≠ 1}) :
    #((modifiedCayleyGraph G).neighborSet
      (.gadget g a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a))) = 3 := by
  rw [neighborSet_modifiedCayley_gadget_leafP, Cardinal.mk_insert (by simp),
    Cardinal.mk_insert (by simp), Cardinal.mk_singleton]; norm_num

/-- Every non-leaf gadget vertex `.gadget g a v` (`v ≠ p_a`) has neighborhood cardinality strictly
greater than `max (#G) ℵ₀`. -/
theorem lt_card_neighborSet_modifiedCayley_gadget_of_ne_leafP {g : G} {a : {a : G // a ≠ 1}}
    {v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a}
    (hv : v ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a) :
    max (#G) ℵ₀ < #((modifiedCayleyGraph G).neighborSet (.gadget g a v)) :=
  (lt_card_neighborSet_deGrootFamilyGraph_of_ne_leafP hv).trans_le
    ((modifiedCayleyGadgetEmbedding g a).toHom.card_neighborSet_le_of_injective
      (modifiedCayleyGadgetEmbedding g a).injective v)

/-- Bijection between `(modifiedCayleyGraph G).neighborSet (.grp g)` and two copies of
`{a : G // a ≠ 1}`. -/
noncomputable def neighborSetModifiedCayleyGrpEquiv (g : G) :
    (modifiedCayleyGraph G).neighborSet (.grp g) ≃ ({a : G // a ≠ 1} ⊕ {a : G // a ≠ 1}) :=
  (Equiv.ofBijective
    (Sum.elim
      (fun a : {a : G // a ≠ 1} ↦ (⟨.edge g a, by simp⟩ : _))
      (fun a : {a : G // a ≠ 1} ↦
        ⟨.gadget (g * a.1⁻¹) a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a), by simp⟩))
    ⟨by
      rintro (a₁ | a₁) (a₂ | a₂) h
      · injection congrArg Subtype.val h with _ ha; exact congrArg Sum.inl ha
      · injection congrArg Subtype.val h
      · injection congrArg Subtype.val h
      · injection congrArg Subtype.val h with _ ha; exact congrArg Sum.inr ha,
     by
      rintro ⟨y, hy⟩
      rcases (modifiedCayleyGraph_adj_grp_iff g y).mp hy with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨.inl a, rfl⟩
      · exact ⟨.inr a, rfl⟩⟩).symm

@[simp, grind =] lemma neighborSetModifiedCayleyGrpEquiv_symm_inl (g : G) (a : {a : G // a ≠ 1}) :
    ((neighborSetModifiedCayleyGrpEquiv g).symm (.inl a) : ModifiedCayleyVert G) = .edge g a := rfl
@[simp, grind =] lemma neighborSetModifiedCayleyGrpEquiv_symm_inr (g : G) (a : {a : G // a ≠ 1}) :
    ((neighborSetModifiedCayleyGrpEquiv g).symm (.inr a) : ModifiedCayleyVert G) =
      .gadget (g * a.1⁻¹) a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a) := rfl

/-- Every group vertex `.grp g` has neighborhood cardinality at most `max (#G) ℵ₀`. -/
theorem card_neighborSet_modifiedCayley_grp_le (g : G) :
    #((modifiedCayleyGraph G).neighborSet (.grp g)) ≤ max (#G) ℵ₀ := by
  rw [Cardinal.mk_congr (neighborSetModifiedCayleyGrpEquiv g), Cardinal.mk_sum, Cardinal.lift_id]
  have hsub : #({a : G // a ≠ 1}) ≤ max (#G) ℵ₀ :=
    (Cardinal.mk_subtype_le _).trans (le_max_left (#G) ℵ₀)
  exact Cardinal.add_le_of_le (le_max_right (#G) ℵ₀) hsub hsub

/-- Any group `G` with `2 < #G` has at least two distinct non-identity elements. -/
theorem nontrivial_ne_one_of_two_lt_card (hG : 2 < #G) : Nontrivial {a : G // a ≠ 1} := by
  classical
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  let e : G ≃ Option {a : G // a ≠ 1} :=
    { toFun := fun g ↦ if hg : g = 1 then none else some ⟨g, hg⟩
      invFun := fun o ↦ o.elim 1 Subtype.val
      left_inv := fun g ↦ by by_cases hg : g = 1 <;> simp [hg]
      right_inv := fun o ↦ by cases o with | none => simp | some a => simp [a.2] }
  refine hG.not_ge ?_
  rw [Cardinal.mk_congr e, Cardinal.mk_option]
  exact (add_le_add_left (Cardinal.le_one_iff_subsingleton.mpr hsub) 1).trans_eq one_add_one_eq_two

/-- When `2 < #G`, every group vertex `.grp g` has neighborhood cardinality at least `4`. -/
theorem four_le_card_neighborSet_modifiedCayley_grp (hG : 2 < #G) (g : G) :
    4 ≤ #((modifiedCayleyGraph G).neighborSet (.grp g)) := by
  obtain ⟨a₁, a₂, ha⟩ := nontrivial_ne_one_of_two_lt_card hG
  let f : Fin 4 → ({a : G // a ≠ 1} ⊕ {a : G // a ≠ 1})
    | 0 => .inl a₁ | 1 => .inl a₂ | 2 => .inr a₁ | 3 => .inr a₂
  have hf : Function.Injective (f ∘ ULift.down : ULift.{u} (Fin 4) → _) := by
    rintro ⟨i⟩ ⟨j⟩ hij; fin_cases i <;> fin_cases j <;> simp [f, ha, ha.symm] at hij ⊢
  rw [Cardinal.mk_congr (neighborSetModifiedCayleyGrpEquiv g)]
  simpa using Cardinal.mk_le_of_injective hf

/-- Closed walk of length `6` based at `.grp g` traversing `.grp g — .edge g a — .gadget g a p_a —
.grp (g * a) — .edge (g * a) a⁻¹ — .gadget (g * a) a⁻¹ p_{a⁻¹} — .grp g`. -/
noncomputable def modifiedCayleySixCycle (g : G) (a : {a : G // a ≠ 1}) :
    (modifiedCayleyGraph G).Walk (.grp g) (.grp g) :=
  let aInv : {x : G // x ≠ 1} := ⟨a.1⁻¹, inv_ne_one.mpr a.2⟩
  .cons ((modifiedCayleyGraph_adj_grp_edge g g a).mpr rfl)
    (.cons ((modifiedCayleyGraph_adj_edge_gadget g g a a _).mpr ⟨rfl, rfl, rfl⟩)
      (.cons ((modifiedCayleyGraph_adj_gadget_grp g a _ (g * a.1)).mpr ⟨rfl, rfl⟩)
        (.cons ((modifiedCayleyGraph_adj_grp_edge (g * a.1) (g * a.1) aInv).mpr rfl)
          (.cons ((modifiedCayleyGraph_adj_edge_gadget (g * a.1) (g * a.1) aInv aInv _).mpr
              ⟨rfl, rfl, rfl⟩)
            (.cons ((modifiedCayleyGraph_adj_gadget_grp (g * a.1) aInv _ g).mpr
                ⟨(mul_inv_cancel_right g a.1).symm, rfl⟩) .nil)))))

/-- For every `g : G` and `a : {a : G // a ≠ 1}`, `modifiedCayleySixCycle g a` is a simple cycle. -/
theorem isCycle_modifiedCayleySixCycle (g : G) (a : {a : G // a ≠ 1}) :
    (modifiedCayleySixCycle g a).IsCycle := by
  have hga : g * a.1 ≠ g := fun h ↦ a.2 (mul_left_cancel (h.trans (mul_one g).symm))
  unfold modifiedCayleySixCycle; dsimp only
  rw [Walk.cons_isCycle_iff]
  exact ⟨by rw [Walk.isPath_def]; simp [hga, hga.symm], by simp [hga.symm]⟩

/-- No cycle in `modifiedCayleyGraph G` is based at `.gadget h b w` when `w ≠ p_b`. -/
theorem not_isCycle_modifiedCayley_gadget_of_ne_leafP {h : G} {b : {a : G // a ≠ 1}}
    {w : DeGrootFamilyVert (#G) {x : G // x ≠ 1} b}
    (hw : w ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b)
    (c : (modifiedCayleyGraph G).Walk (.gadget h b w) (.gadget h b w)) : ¬ c.IsCycle := by
  let u₀ : ModifiedCayleyVert G := .gadget h b (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b)
  let S : Set (ModifiedCayleyVert G) := modifiedCayleyGadgetSet h b \ {u₀}
  have hcut : ∀ s ∈ S, ∀ y, (modifiedCayleyGraph G).Adj s y → y ∈ S ∨ y = u₀ := by
    rintro _ ⟨hs, hne⟩ y hadj
    obtain ⟨v, rfl⟩ := (mem_modifiedCayleyGadgetSet_iff h b _).mp hs
    have hv : v ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b := fun hv ↦ hne (hv ▸ rfl)
    obtain ⟨v', _, rfl⟩ := (modifiedCayleyGraph_adj_gadget_of_ne_leafP_iff hv y).mp hadj
    by_cases hy : ModifiedCayleyVert.gadget h b v' = u₀
    · exact Or.inr hy
    · exact Or.inl ⟨⟨v', rfl⟩, hy⟩
  have hacyc : ((modifiedCayleyGraph G).induce (S ∪ {u₀})).IsAcyclic := by
    rw [Set.sdiff_union_of_subset
      (Set.singleton_subset_iff.mpr ((mem_modifiedCayleyGadgetSet_iff h b u₀).mpr ⟨_, rfl⟩))]
    exact (isAcyclic_deGrootFamilyGraph (#G) {x : G // x ≠ 1} b).embedding
      (modifiedCayleyGadgetIso h b).symm.toEmbedding
  have hx : ModifiedCayleyVert.gadget h b w ∈ S :=
    ⟨⟨w, rfl⟩, fun (heq : ModifiedCayleyVert.gadget h b w = .gadget h b _) ↦ by
      cases heq; exact hw rfl⟩
  have hu₀ : u₀ ∉ S := fun hm ↦ hm.2 rfl
  exact not_isCycle_of_cut_bridge_isAcyclic hu₀ hcut hacyc hx c

end DegreesAndCycles

/-! ### 4. Group-Vertex Preservation, Gadget Stability, and Subdivided-Edge Action -/

section BimorphismStructure

variable {G : Type u} [Group G]

/-- When `2 < #G`, every bimorphism `β` maps `.grp g` to some `.grp h`. -/
theorem modifiedCayleyBimorphism_grp_mem_range (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) (g : G) : ∃ h : G, β (.grp g) = .grp h := by
  obtain ⟨a, _, _⟩ := nontrivial_ne_one_of_two_lt_card hG
  have hdeg : 4 ≤ #((modifiedCayleyGraph G).neighborSet (β (.grp g))) :=
    (four_le_card_neighborSet_modifiedCayley_grp hG g).trans (β.card_neighborSet_le (.grp g))
  have hcyc := Bimorphism.mapWalk_isCycle β (isCycle_modifiedCayleySixCycle g a)
  rcases hβ : β (.grp g) with h | ⟨h, b⟩ | ⟨h, b, w⟩
  · exact ⟨h, rfl⟩
  · rw [hβ, card_neighborSet_modifiedCayley_edge] at hdeg; norm_num at hdeg
  · by_cases hw : w = deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b
    · rw [hβ, hw, card_neighborSet_modifiedCayley_gadget_leafP] at hdeg; norm_num at hdeg
    · exact (not_isCycle_modifiedCayley_gadget_of_ne_leafP hw _
        ((Walk.isCycle_copy _ hβ).mpr hcyc)).elim

/-- Self-map on `G` induced by a bimorphism `β` of `modifiedCayleyGraph G` when `2 < #G`. -/
noncomputable def modifiedCayleyGroupMap (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) (g : G) : G :=
  (modifiedCayleyBimorphism_grp_mem_range hG β g).choose

lemma modifiedCayleyGroupMap_def (hG : 2 < #G) (β : (modifiedCayleyGraph G).Bimorphism) (g : G) :
    modifiedCayleyGroupMap hG β g = (modifiedCayleyBimorphism_grp_mem_range hG β g).choose := rfl
@[simp, grind =] theorem modifiedCayleyBimorphism_grp (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) (g : G) :
    β (.grp g) = .grp (modifiedCayleyGroupMap hG β g) :=
  (modifiedCayleyBimorphism_grp_mem_range hG β g).choose_spec

/-- `modifiedCayleyGroupMap hG β` is injective. -/
theorem modifiedCayleyGroupMap_injective (hG : 2 < #G) (β : (modifiedCayleyGraph G).Bimorphism) :
    Function.Injective (modifiedCayleyGroupMap hG β) := fun g₁ g₂ h ↦ by
  have hβ : β (.grp g₁) = β (.grp g₂) := by
    rw [modifiedCayleyBimorphism_grp hG, modifiedCayleyBimorphism_grp hG, h]
  cases β.injective hβ; rfl

private lemma bimorphism_gadget_ne_leafP (β : (modifiedCayleyGraph G).Bimorphism) (k : G)
    (c : {a : G // a ≠ 1}) {v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} c}
    (hv : v ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} c) :
    ∃ (h : G) (b : {a : G // a ≠ 1}) (w : DeGrootFamilyVert (#G) {x : G // x ≠ 1} b),
      w ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b ∧ β (.gadget k c v) = .gadget h b w := by
  have hlt : max (#G) ℵ₀ < #((modifiedCayleyGraph G).neighborSet (β (.gadget k c v))) :=
    (lt_card_neighborSet_modifiedCayley_gadget_of_ne_leafP hv).trans_le
      (β.card_neighborSet_le (.gadget k c v))
  rcases hβ : β (.gadget k c v) with h | ⟨h, b⟩ | ⟨h, b, w⟩
  · rw [hβ] at hlt; exact (hlt.not_ge (card_neighborSet_modifiedCayley_grp_le h)).elim
  · rw [hβ, card_neighborSet_modifiedCayley_edge] at hlt
    exact (hlt.not_ge (Cardinal.natCast_le_aleph0.trans (le_max_right (#G) ℵ₀))).elim
  · by_cases hw : w = deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b
    · rw [hβ, hw, card_neighborSet_modifiedCayley_gadget_leafP] at hlt
      exact (hlt.not_ge (Cardinal.natCast_le_aleph0.trans (le_max_right (#G) ℵ₀))).elim
    · exact ⟨h, b, w, hw, rfl⟩

private lemma bimorphism_gadget_into_single (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) (k : G) (c : {a : G // a ≠ 1}) :
    ∃ (h : G) (b : {a : G // a ≠ 1}),
      (∀ v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} c,
        ∃ w : DeGrootFamilyVert (#G) {x : G // x ≠ 1} b, β (.gadget k c v) = .gadget h b w) ∧
      β (.gadget k c (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} c)) =
        .gadget h b (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b) := by
  let p_c := deGrootFamilyLeafP (#G) {x : G // x ≠ 1} c
  let q_c := deGrootFamilyRootQ (#G) {x : G // x ≠ 1} c
  have hqc : q_c ≠ p_c := deGrootFamilyRootQ_ne_leafP (#G) {x : G // x ≠ 1} c
  obtain ⟨h, b, w₀, hw₀, hβq⟩ := bimorphism_gadget_ne_leafP β k c hqc
  have hstep : ∀ {u₁ u₂ : {v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} c | v ≠ p_c}},
      ((deGrootFamilyGraph (#G) {x : G // x ≠ 1} c).induce {v | v ≠ p_c}).Walk u₁ u₂ →
      (∃ w₁ ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b, β (.gadget k c u₁.1) = .gadget h b w₁) →
      ∃ w₂ ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b, β (.gadget k c u₂.1) = .gadget h b w₂ := by
    intro u₁ u₂ W
    induction W with
    | nil => exact id
    | @cons u₁ u' u₂ hadj _ ih =>
      rintro ⟨w₁, hw₁, hβ₁⟩; apply ih
      have hadj_img : (modifiedCayleyGraph G).Adj (.gadget h b w₁) (β (.gadget k c u'.1)) := by
        rw [← hβ₁]; exact β.map_adj (ModifiedCayleyAdj.gadget_gadget k c hadj)
      obtain ⟨w', _, hβ'⟩ :=
        (modifiedCayleyGraph_adj_gadget_of_ne_leafP_iff hw₁ (β (.gadget k c u'.1))).mp hadj_img
      obtain ⟨_, _, w'', hw'', hβ''⟩ := bimorphism_gadget_ne_leafP β k c u'.2
      cases hβ'.symm.trans hβ''; exact ⟨w', hw'', hβ'⟩
  have hp_adj_q : (modifiedCayleyGraph G).Adj (.gadget h b w₀) (β (.gadget k c p_c)) := by
    rw [← hβq]
    exact β.map_adj (ModifiedCayleyAdj.gadget_gadget k c
      (deGrootFamilyGraph_adj_leafP_rootQ (#G) {x : G // x ≠ 1} c).symm)
  obtain ⟨w_p, _, hβp⟩ :=
    (modifiedCayleyGraph_adj_gadget_of_ne_leafP_iff hw₀ (β (.gadget k c p_c))).mp hp_adj_q
  have hp_adj_grp : (modifiedCayleyGraph G).Adj (.gadget h b w_p)
      (.grp (modifiedCayleyGroupMap hG β (k * c.1))) := by
    rw [← hβp, ← modifiedCayleyBimorphism_grp hG β (k * c.1)]
    exact β.map_adj (ModifiedCayleyAdj.leafP_grp k c)
  have hwp_eq : w_p = deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b :=
    ((modifiedCayleyGraph_adj_gadget_grp h b w_p _).mp hp_adj_grp).2
  refine ⟨h, b, fun v ↦ ?_, hwp_eq ▸ hβp⟩
  by_cases hv : v = p_c
  · exact ⟨w_p, hv ▸ hβp⟩
  · obtain ⟨W⟩ := (connected_induce_compl_deGrootFamilyLeafP (#G) {x : G // x ≠ 1} c).preconnected
      ⟨q_c, hqc⟩ ⟨v, hv⟩
    obtain ⟨w, _, hw⟩ := hstep W ⟨w₀, hw₀, hβq⟩; exact ⟨w, hw⟩

private lemma bimorphism_gadget_preimage_ne_leafP (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) (h : G) (b : {a : G // a ≠ 1})
    {w : DeGrootFamilyVert (#G) {x : G // x ≠ 1} b}
    (hw : w ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b) :
    ∃ (k : G) (c : {a : G // a ≠ 1}) (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} c),
      v ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} c ∧ β (.gadget k c v) = .gadget h b w := by
  let y := β.toEquiv.symm (.gadget h b w)
  have hy : β y = .gadget h b w := β.apply_symm_apply _
  have hno_grp : ∀ g₀ : G, ¬ (modifiedCayleyGraph G).Adj y (.grp g₀) := fun g₀ hadj ↦ by
    have h' : (modifiedCayleyGraph G).Adj (.gadget h b w)
        (.grp (modifiedCayleyGroupMap hG β g₀)) := by
      rw [← hy, ← modifiedCayleyBimorphism_grp hG β g₀]; exact β.map_adj hadj
    exact hw ((modifiedCayleyGraph_adj_gadget_grp h b w _).mp h').2
  rcases hsymm : y with k | ⟨k, c⟩ | ⟨k, c, v⟩
  · rw [hsymm, modifiedCayleyBimorphism_grp hG] at hy; cases hy
  · exact (hno_grp k (hsymm ▸ ModifiedCayleyAdj.edge_grp k c)).elim
  · refine ⟨k, c, v, fun hv ↦ hno_grp (k * c.1) (hsymm ▸ hv ▸ ModifiedCayleyAdj.leafP_grp k c),
      hsymm ▸ hy⟩

private lemma bimorphism_gadget_and_edge_aux (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) (g : G) (a : {a : G // a ≠ 1}) :
    (∀ v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a,
      β (.gadget g a v) = .gadget (modifiedCayleyGroupMap hG β g) a v) ∧
      β (.edge g a) = .edge (modifiedCayleyGroupMap hG β g) a := by
  obtain ⟨h, b, hmap, hleaf⟩ := bimorphism_gadget_into_single hG β g a
  let f : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a →
      DeGrootFamilyVert (#G) {x : G // x ≠ 1} b := fun v ↦ (hmap v).choose
  have hf_spec : ∀ v, β (.gadget g a v) = .gadget h b (f v) := fun v ↦ (hmap v).choose_spec
  have hf_inj : Function.Injective f := fun v₁ v₂ heq ↦ by
    have hβ : β (.gadget g a v₁) = β (.gadget g a v₂) := by rw [hf_spec, hf_spec, heq]
    cases β.injective hβ; rfl
  have hf_surj : Function.Surjective f := fun w ↦ by
    by_cases hw : w = deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b
    · refine ⟨deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a, ?_⟩
      cases (hf_spec _).symm.trans (hw ▸ hleaf); rfl
    · obtain ⟨k', c', v', _, hβ'⟩ := bimorphism_gadget_preimage_ne_leafP hG β h b hw
      obtain ⟨h', b', hmap', hleaf'⟩ := bimorphism_gadget_into_single hG β k' c'
      obtain ⟨w', hw'⟩ := hmap' v'
      cases hβ'.symm.trans hw'
      cases β.injective (hleaf'.trans hleaf.symm)
      exact ⟨v', by cases (hf_spec v').symm.trans hβ'; rfl⟩
  let α : (deGrootFamilyGraph (#G) {x : G // x ≠ 1} a).BiHom
      (deGrootFamilyGraph (#G) {x : G // x ≠ 1} b) :=
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      map_adj' := fun {v₁ v₂} hadj ↦ by
        have hadj' : (modifiedCayleyGraph G).Adj (.gadget h b (f v₁)) (.gadget h b (f v₂)) := by
          rw [← hf_spec, ← hf_spec]; exact β.map_adj (ModifiedCayleyAdj.gadget_gadget g a hadj)
        exact (modifiedCayleyGraph_adj_gadget_gadget_same h b (f v₁) (f v₂)).mp hadj' }
  have hab : a = b := eq_of_biHom_deGrootFamilyGraph α
  subst hab
  have hf_id : ∀ v, β (.gadget g a v) = .gadget h a v := fun v ↦ (hf_spec v).trans
    (congrArg (ModifiedCayleyVert.gadget h a) (biHom_deGrootFamilyGraph_self_apply α v))
  have hedge_grp : (modifiedCayleyGraph G).Adj (β (.edge g a))
      (.grp (modifiedCayleyGroupMap hG β g)) := by
    rw [← modifiedCayleyBimorphism_grp hG β g]; exact β.map_adj (ModifiedCayleyAdj.edge_grp g a)
  have hedge_leaf : (modifiedCayleyGraph G).Adj
      (.gadget h a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a)) (β (.edge g a)) := by
    rw [← hf_id _]; exact β.map_adj (ModifiedCayleyAdj.leafP_edge g a)
  rcases (modifiedCayleyGraph_adj_gadget_leafP_iff h a (β (.edge g a))).mp hedge_leaf with
      hedge | hgrp | hroot
  · rw [hedge, modifiedCayleyGraph_adj_edge_grp] at hedge_grp
    subst hedge_grp; exact ⟨hf_id, hedge⟩
  · rw [hgrp] at hedge_grp; exact (modifiedCayleyGraph_adj_grp_grp _ _ hedge_grp).elim
  · rw [hroot, modifiedCayleyGraph_adj_gadget_grp] at hedge_grp
    exact (deGrootFamilyRootQ_ne_leafP (#G) {x : G // x ≠ 1} a hedge_grp.2).elim

/-- When `2 < #G` (strictly generalizing `3 < #G`), every bimorphism `β` of
`modifiedCayleyGraph G` acts on `.gadget g a v` via `modifiedCayleyGroupMap hG β` on `g`. -/
@[simp, grind =] theorem modifiedCayleyBimorphism_gadget (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) (g : G) (a : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) :
    β (.gadget g a v) = .gadget (modifiedCayleyGroupMap hG β g) a v :=
  (bimorphism_gadget_and_edge_aux hG β g a).1 v

/-- When `2 < #G` (strictly generalizing `3 < #G`), every bimorphism `β` maps `(g, R_a)` onto
`(gβ, R_a)`. -/
theorem modifiedCayleyBimorphism_image_gadgetSet (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) (g : G) (a : {a : G // a ≠ 1}) :
    β '' modifiedCayleyGadgetSet g a =
      modifiedCayleyGadgetSet (modifiedCayleyGroupMap hG β g) a := by
  ext x; simp only [Set.mem_image, mem_modifiedCayleyGadgetSet_iff]
  exact ⟨fun ⟨_, ⟨v, h₁⟩, h₂⟩ ↦
      ⟨v, h₂.symm.trans (h₁ ▸ modifiedCayleyBimorphism_gadget hG β g a v)⟩,
    fun ⟨v, hv⟩ ↦
      ⟨.gadget g a v, ⟨v, rfl⟩, (modifiedCayleyBimorphism_gadget hG β g a v).trans hv.symm⟩⟩

/-- When `2 < #G`, every bimorphism `β` maps the gadget family `R(g)` onto `R(gβ)`. -/
theorem modifiedCayleyBimorphism_image_gadgetFamily (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) (g : G) :
    Set.image β '' modifiedCayleyGadgetFamily g =
      modifiedCayleyGadgetFamily (modifiedCayleyGroupMap hG β g) := by
  ext S; simp only [Set.mem_image, mem_modifiedCayleyGadgetFamily_iff]
  exact ⟨fun ⟨_, ⟨a, h₁⟩, h₂⟩ ↦
      ⟨a, (modifiedCayleyBimorphism_image_gadgetSet hG β g a).symm.trans (h₁ ▸ h₂)⟩,
    fun ⟨a, ha⟩ ↦ ⟨modifiedCayleyGadgetSet g a, ⟨a, rfl⟩,
      (modifiedCayleyBimorphism_image_gadgetSet hG β g a).trans ha⟩⟩

/-- When `2 < #G` (strictly generalizing `3 < #G`), every bimorphism `β` maps `.edge g a` to
`.edge (gβ) a`. -/
@[simp, grind =] theorem modifiedCayleyBimorphism_edge (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) (g : G) (a : {a : G // a ≠ 1}) :
    β (.edge g a) = .edge (modifiedCayleyGroupMap hG β g) a :=
  (bimorphism_gadget_and_edge_aux hG β g a).2

/-- When `2 < #G` (strictly generalizing `3 < #G`), `(g * a)β = (gβ) * a` for all `g ∈ G` and
`a ∈ G \ {1}`. -/
theorem modifiedCayleyGroupMap_mul (hG : 2 < #G) (β : (modifiedCayleyGraph G).Bimorphism)
    (g : G) (a : {a : G // a ≠ 1}) :
    modifiedCayleyGroupMap hG β (g * a.1) = modifiedCayleyGroupMap hG β g * a.1 := by
  have hadj := β.map_adj (ModifiedCayleyAdj.leafP_grp g a)
  rw [modifiedCayleyBimorphism_gadget hG, modifiedCayleyBimorphism_grp hG,
    modifiedCayleyGraph_adj_gadget_grp] at hadj
  exact hadj.1

/-- Vertex-level form of `modifiedCayleyGroupMap_mul` on `.grp (g * a.1)`. -/
theorem modifiedCayleyBimorphism_grp_mul (hG : 2 < #G) (β : (modifiedCayleyGraph G).Bimorphism)
    (g : G) (a : {a : G // a ≠ 1}) :
    β (.grp (g * a.1)) = .grp (modifiedCayleyGroupMap hG β g * a.1) := by
  rw [modifiedCayleyBimorphism_grp hG, modifiedCayleyGroupMap_mul hG]

end BimorphismStructure

/-! ### 5. Left-Multiplication Action and Full Bimorphism/Automorphism Classification -/

section LeftMulAndClassification

section AllGroups

variable {G : Type u} [Group G]

/-- Vertex map on `ModifiedCayleyVert G` acting by left multiplication `g ↦ m * g`. -/
def modifiedCayleyLeftMulMap (m : G) : ModifiedCayleyVert G → ModifiedCayleyVert G
  | .grp g => .grp (m * g)
  | .edge g a => .edge (m * g) a
  | .gadget g a v => .gadget (m * g) a v

@[simp, grind =] lemma modifiedCayleyLeftMulMap_grp (m g : G) :
    modifiedCayleyLeftMulMap m (.grp g) = .grp (m * g) := rfl
@[simp, grind =] lemma modifiedCayleyLeftMulMap_edge (m g : G) (a : {a : G // a ≠ 1}) :
    modifiedCayleyLeftMulMap m (.edge g a) = .edge (m * g) a := rfl
@[simp, grind =] lemma modifiedCayleyLeftMulMap_gadget (m g : G) (a : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) :
    modifiedCayleyLeftMulMap m (.gadget g a v) = .gadget (m * g) a v := rfl

private lemma modifiedCayleyLeftMulMap_mul (m₁ m₂ : G) (x : ModifiedCayleyVert G) :
    modifiedCayleyLeftMulMap m₁ (modifiedCayleyLeftMulMap m₂ x) =
      modifiedCayleyLeftMulMap (m₁ * m₂) x := by
  cases x <;> simp [modifiedCayleyLeftMulMap, mul_assoc]

private lemma modifiedCayleyLeftMulMap_one (x : ModifiedCayleyVert G) :
    modifiedCayleyLeftMulMap (1 : G) x = x := by cases x <;> simp [modifiedCayleyLeftMulMap]

private lemma modifiedCayleyLeftMulMap_adj (m : G) {x y : ModifiedCayleyVert G}
    (h : (modifiedCayleyGraph G).Adj x y) :
    (modifiedCayleyGraph G).Adj (modifiedCayleyLeftMulMap m x) (modifiedCayleyLeftMulMap m y) := by
  cases h with
  | grp_edge g a => exact ModifiedCayleyAdj.grp_edge (m * g) a
  | edge_grp g a => exact ModifiedCayleyAdj.edge_grp (m * g) a
  | edge_leafP g a => exact ModifiedCayleyAdj.edge_leafP (m * g) a
  | leafP_edge g a => exact ModifiedCayleyAdj.leafP_edge (m * g) a
  | leafP_grp g a =>
    exact (modifiedCayleyGraph_adj_gadget_grp (m * g) a _ (m * (g * a.1))).mpr
      ⟨(mul_assoc m g a.1).symm, rfl⟩
  | grp_leafP g a =>
    exact (modifiedCayleyGraph_adj_grp_gadget (m * (g * a.1)) (m * g) a _).mpr
      ⟨(mul_assoc m g a.1).symm, rfl⟩
  | gadget_gadget g a hadj => exact ModifiedCayleyAdj.gadget_gadget (m * g) a hadj

/-- Automorphism of `modifiedCayleyGraph G` acting by left multiplication `g ↦ m * g`. -/
def modifiedCayleyLeftMulIso (m : G) : modifiedCayleyGraph G ≃g modifiedCayleyGraph G where
  toFun := modifiedCayleyLeftMulMap m
  invFun := modifiedCayleyLeftMulMap m⁻¹
  left_inv x := by rw [modifiedCayleyLeftMulMap_mul, inv_mul_cancel, modifiedCayleyLeftMulMap_one]
  right_inv x := by rw [modifiedCayleyLeftMulMap_mul, mul_inv_cancel, modifiedCayleyLeftMulMap_one]
  map_rel_iff' {x y} := by
    change (modifiedCayleyGraph G).Adj (modifiedCayleyLeftMulMap m x)
      (modifiedCayleyLeftMulMap m y) ↔ _
    refine ⟨fun h ↦ ?_, modifiedCayleyLeftMulMap_adj m⟩
    have h' := modifiedCayleyLeftMulMap_adj m⁻¹ h
    rwa [modifiedCayleyLeftMulMap_mul, modifiedCayleyLeftMulMap_mul, inv_mul_cancel,
      modifiedCayleyLeftMulMap_one, modifiedCayleyLeftMulMap_one] at h'

lemma modifiedCayleyLeftMulIso_def (m : G) (x : ModifiedCayleyVert G) :
    modifiedCayleyLeftMulIso m x = modifiedCayleyLeftMulMap m x := rfl
@[simp, grind =] lemma modifiedCayleyLeftMulIso_grp (m g : G) :
    modifiedCayleyLeftMulIso m (.grp g) = .grp (m * g) := rfl
@[simp, grind =] lemma modifiedCayleyLeftMulIso_edge (m g : G) (a : {a : G // a ≠ 1}) :
    modifiedCayleyLeftMulIso m (.edge g a) = .edge (m * g) a := rfl
@[simp, grind =] lemma modifiedCayleyLeftMulIso_gadget (m g : G) (a : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) :
    modifiedCayleyLeftMulIso m (.gadget g a v) = .gadget (m * g) a v := rfl
@[simp, grind =] lemma modifiedCayleyLeftMulIso_symm (m : G) :
    (modifiedCayleyLeftMulIso m).symm = modifiedCayleyLeftMulIso m⁻¹ := by ext x; rfl
@[simp, grind =] theorem modifiedCayleyLeftMulIso_one : modifiedCayleyLeftMulIso (1 : G) = 1 := by
  ext x; exact modifiedCayleyLeftMulMap_one x
@[simp, grind =] theorem modifiedCayleyLeftMulIso_mul (m₁ m₂ : G) :
    modifiedCayleyLeftMulIso (m₁ * m₂) =
      modifiedCayleyLeftMulIso m₁ * modifiedCayleyLeftMulIso m₂ := by
  ext x; exact (modifiedCayleyLeftMulMap_mul m₁ m₂ x).symm

/-- Monoid homomorphism `G →* (modifiedCayleyGraph G ≃g modifiedCayleyGraph G)` via left
multiplication. -/
def modifiedCayleyLeftMulHom : G →* (modifiedCayleyGraph G ≃g modifiedCayleyGraph G) where
  toFun := modifiedCayleyLeftMulIso
  map_one' := modifiedCayleyLeftMulIso_one
  map_mul' := modifiedCayleyLeftMulIso_mul

lemma modifiedCayleyLeftMulHom_def (m : G) :
    modifiedCayleyLeftMulHom m = modifiedCayleyLeftMulIso m := rfl
@[simp, grind =] lemma modifiedCayleyLeftMulHom_apply (m : G) (x : ModifiedCayleyVert G) :
    modifiedCayleyLeftMulHom m x = modifiedCayleyLeftMulIso m x := rfl

/-- `modifiedCayleyLeftMulHom` is injective for every group `G`. -/
theorem modifiedCayleyLeftMulHom_injective :
    Function.Injective (modifiedCayleyLeftMulHom (G := G)) := fun _ _ h ↦ by
  simpa using DFunLike.congr_fun h (.grp 1)

/-- Monoid homomorphism `G →* (modifiedCayleyGraph G).Bimorphism` via left multiplication. -/
def modifiedCayleyLeftMulBimorphismHom : G →* (modifiedCayleyGraph G).Bimorphism :=
  (Iso.toBimorphismHom (modifiedCayleyGraph G)).comp modifiedCayleyLeftMulHom

lemma modifiedCayleyLeftMulBimorphismHom_def :
    modifiedCayleyLeftMulBimorphismHom (G := G) =
      (Iso.toBimorphismHom (modifiedCayleyGraph G)).comp modifiedCayleyLeftMulHom := rfl
@[simp, grind =] lemma modifiedCayleyLeftMulBimorphismHom_apply (m : G)
    (x : ModifiedCayleyVert G) :
    modifiedCayleyLeftMulBimorphismHom m x = modifiedCayleyLeftMulIso m x := rfl

/-- `modifiedCayleyLeftMulBimorphismHom` is injective for every group `G`. -/
theorem modifiedCayleyLeftMulBimorphismHom_injective :
    Function.Injective (modifiedCayleyLeftMulBimorphismHom (G := G)) :=
  (Iso.toBimorphismHom_injective (modifiedCayleyGraph G)).comp modifiedCayleyLeftMulHom_injective

end AllGroups

section TwoLtCard

variable {G : Type u} [Group G]

@[simp, grind =] theorem modifiedCayleyGroupMap_leftMulBimorphismHom (hG : 2 < #G) (m g : G) :
    modifiedCayleyGroupMap hG (modifiedCayleyLeftMulBimorphismHom m) g = m * g := by
  have h : (modifiedCayleyLeftMulBimorphismHom m) (.grp g) = .grp (m * g) := rfl
  rw [modifiedCayleyBimorphism_grp hG] at h; injection h

/-- When `2 < #G`, `modifiedCayleyGroupMap hG β` acts as left multiplication by its value at `1`. -/
theorem modifiedCayleyGroupMap_eq_mul (hG : 2 < #G) (β : (modifiedCayleyGraph G).Bimorphism)
    (x : G) : modifiedCayleyGroupMap hG β x = modifiedCayleyGroupMap hG β 1 * x := by
  by_cases hx : x = 1
  · subst hx; rw [mul_one]
  · simpa only [one_mul] using modifiedCayleyGroupMap_mul hG β 1 ⟨x, hx⟩

/-- When `2 < #G` (strictly generalizing `3 < #G`), every bimorphism `β` equals left multiplication
by `modifiedCayleyGroupMap hG β 1`. -/
theorem eq_modifiedCayleyLeftMulBimorphismHom (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) :
    β = modifiedCayleyLeftMulBimorphismHom (modifiedCayleyGroupMap hG β 1) := by
  ext x; cases x with
  | grp g => simp [modifiedCayleyBimorphism_grp hG, modifiedCayleyGroupMap_eq_mul hG β g]
  | edge g a => simp [modifiedCayleyBimorphism_edge hG, modifiedCayleyGroupMap_eq_mul hG β g]
  | gadget g a v => simp [modifiedCayleyBimorphism_gadget hG, modifiedCayleyGroupMap_eq_mul hG β g]

/-- When `2 < #G` (strictly generalizing `3 < #G`), for any `g, h : G` there is a unique bimorphism
sending `.grp g` to `.grp h`, namely `modifiedCayleyLeftMulBimorphismHom (h * g⁻¹)`. -/
theorem existsUnique_modifiedCayleyBimorphism_grp_eq (hG : 2 < #G) (g h : G) :
    ∃! β : (modifiedCayleyGraph G).Bimorphism, β (.grp g) = .grp h := by
  refine ⟨modifiedCayleyLeftMulBimorphismHom (h * g⁻¹), by simp, ?_⟩
  intro β hβ
  rw [modifiedCayleyBimorphism_grp hG β g] at hβ; injection hβ with hmap
  rw [modifiedCayleyGroupMap_eq_mul hG β g] at hmap
  rw [eq_modifiedCayleyLeftMulBimorphismHom hG β, eq_mul_inv_of_mul_eq hmap]

/-- When `2 < #G`, `modifiedCayleyLeftMulBimorphismHom` is bijective. -/
theorem bijective_modifiedCayleyLeftMulBimorphismHom (hG : 2 < #G) :
    Function.Bijective (modifiedCayleyLeftMulBimorphismHom (G := G)) :=
  ⟨modifiedCayleyLeftMulBimorphismHom_injective, fun β ↦
    ⟨modifiedCayleyGroupMap hG β 1, (eq_modifiedCayleyLeftMulBimorphismHom hG β).symm⟩⟩

/-- When `2 < #G` (strictly generalizing `3 < #G`), every bimorphism of `modifiedCayleyGraph G`
arises from an automorphism. -/
theorem surjective_toBimorphismHom_modifiedCayleyGraph (hG : 2 < #G) :
    Function.Surjective (Iso.toBimorphismHom (modifiedCayleyGraph G)) := fun β ↦
  ⟨modifiedCayleyLeftMulHom (modifiedCayleyGroupMap hG β 1),
    (eq_modifiedCayleyLeftMulBimorphismHom hG β).symm⟩

/-- When `2 < #G` (strictly generalizing `3 < #G`), `Iso.toBimorphismHom (modifiedCayleyGraph G)`
is bijective. -/
theorem bijective_toBimorphismHom_modifiedCayleyGraph (hG : 2 < #G) :
    Function.Bijective (Iso.toBimorphismHom (modifiedCayleyGraph G)) :=
  ⟨Iso.toBimorphismHom_injective (modifiedCayleyGraph G),
    surjective_toBimorphismHom_modifiedCayleyGraph hG⟩

/-- When `2 < #G`, `modifiedCayleyLeftMulHom` is bijective. -/
theorem bijective_modifiedCayleyLeftMulHom (hG : 2 < #G) :
    Function.Bijective (modifiedCayleyLeftMulHom (G := G)) :=
  ⟨modifiedCayleyLeftMulHom_injective, fun φ ↦
    let β := Iso.toBimorphismHom (modifiedCayleyGraph G) φ
    ⟨modifiedCayleyGroupMap hG β 1, Iso.toBimorphismHom_injective (modifiedCayleyGraph G)
      (eq_modifiedCayleyLeftMulBimorphismHom hG β).symm⟩⟩

/-- Canonical monoid isomorphism `(modifiedCayleyGraph G ≃g modifiedCayleyGraph G) ≃*
(modifiedCayleyGraph G).Bimorphism` when `2 < #G` (strictly generalizing `3 < #G`). -/
noncomputable def modifiedCayleyAutMulEquivBimorphism (hG : 2 < #G) :
    (modifiedCayleyGraph G ≃g modifiedCayleyGraph G) ≃* (modifiedCayleyGraph G).Bimorphism where
  toFun := Iso.toBimorphismHom (modifiedCayleyGraph G)
  invFun β := modifiedCayleyLeftMulHom (modifiedCayleyGroupMap hG β 1)
  left_inv φ := Iso.toBimorphismHom_injective (modifiedCayleyGraph G)
    (eq_modifiedCayleyLeftMulBimorphismHom hG (Iso.toBimorphismHom (modifiedCayleyGraph G) φ)).symm
  right_inv β := (eq_modifiedCayleyLeftMulBimorphismHom hG β).symm
  map_mul' := (Iso.toBimorphismHom (modifiedCayleyGraph G)).map_mul'

lemma modifiedCayleyAutMulEquivBimorphism_def (hG : 2 < #G)
    (φ : modifiedCayleyGraph G ≃g modifiedCayleyGraph G) :
    modifiedCayleyAutMulEquivBimorphism hG φ = Iso.toBimorphismHom (modifiedCayleyGraph G) φ := rfl
@[simp, grind =] lemma modifiedCayleyAutMulEquivBimorphism_apply (hG : 2 < #G)
    (φ : modifiedCayleyGraph G ≃g modifiedCayleyGraph G) (x : ModifiedCayleyVert G) :
    modifiedCayleyAutMulEquivBimorphism hG φ x = φ x := rfl
@[simp, grind =] lemma modifiedCayleyAutMulEquivBimorphism_symm_apply (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) : (modifiedCayleyAutMulEquivBimorphism hG).symm β =
      modifiedCayleyLeftMulHom (modifiedCayleyGroupMap hG β 1) := rfl

/-- Symmetric monoid isomorphism `(modifiedCayleyGraph G).Bimorphism ≃*
(modifiedCayleyGraph G ≃g modifiedCayleyGraph G)` when `2 < #G` (strictly generalizing `3 < #G`). -/
noncomputable def modifiedCayleyBimorphismMulEquivAut (hG : 2 < #G) :
    (modifiedCayleyGraph G).Bimorphism ≃* (modifiedCayleyGraph G ≃g modifiedCayleyGraph G) :=
  (modifiedCayleyAutMulEquivBimorphism hG).symm

lemma modifiedCayleyBimorphismMulEquivAut_def (hG : 2 < #G) :
    modifiedCayleyBimorphismMulEquivAut hG = (modifiedCayleyAutMulEquivBimorphism hG).symm := rfl
@[simp, grind =] lemma modifiedCayleyBimorphismMulEquivAut_apply (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) : modifiedCayleyBimorphismMulEquivAut hG β =
      modifiedCayleyLeftMulHom (modifiedCayleyGroupMap hG β 1) := rfl
@[simp, grind =] lemma modifiedCayleyBimorphismMulEquivAut_symm_apply (hG : 2 < #G)
    (φ : modifiedCayleyGraph G ≃g modifiedCayleyGraph G) (x : ModifiedCayleyVert G) :
    (modifiedCayleyBimorphismMulEquivAut hG).symm φ x = φ x := rfl

/-- Monoid isomorphism `(modifiedCayleyGraph G).Bimorphism ≃* G` when `2 < #G` (strictly
generalizing `3 < #G`). -/
noncomputable def modifiedCayleyBimorphismMulEquiv (hG : 2 < #G) :
    (modifiedCayleyGraph G).Bimorphism ≃* G where
  toFun β := modifiedCayleyGroupMap hG β 1
  invFun := modifiedCayleyLeftMulBimorphismHom
  left_inv β := (eq_modifiedCayleyLeftMulBimorphismHom hG β).symm
  right_inv m := by simp [modifiedCayleyGroupMap_leftMulBimorphismHom hG]
  map_mul' β₁ β₂ := by
    have h : (β₁ * β₂) (.grp 1) = β₁ (β₂ (.grp 1)) := rfl
    rw [modifiedCayleyBimorphism_grp hG (β₁ * β₂) 1, modifiedCayleyBimorphism_grp hG β₂ 1,
      modifiedCayleyBimorphism_grp hG β₁, modifiedCayleyGroupMap_eq_mul hG β₁] at h
    injection h

lemma modifiedCayleyBimorphismMulEquiv_def (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) :
    modifiedCayleyBimorphismMulEquiv hG β = modifiedCayleyGroupMap hG β 1 := rfl
@[simp, grind =] lemma modifiedCayleyBimorphismMulEquiv_apply (hG : 2 < #G)
    (β : (modifiedCayleyGraph G).Bimorphism) :
    modifiedCayleyBimorphismMulEquiv hG β = modifiedCayleyGroupMap hG β 1 := rfl
@[simp, grind =] lemma modifiedCayleyBimorphismMulEquiv_symm_apply (hG : 2 < #G) (m : G) :
    (modifiedCayleyBimorphismMulEquiv hG).symm m = modifiedCayleyLeftMulBimorphismHom m := rfl

/-- Group isomorphism `(modifiedCayleyGraph G ≃g modifiedCayleyGraph G) ≃* G` when `2 < #G`
(strictly generalizing `3 < #G`). -/
noncomputable def modifiedCayleyAutMulEquiv (hG : 2 < #G) :
    (modifiedCayleyGraph G ≃g modifiedCayleyGraph G) ≃* G :=
  (modifiedCayleyAutMulEquivBimorphism hG).trans (modifiedCayleyBimorphismMulEquiv hG)

lemma modifiedCayleyAutMulEquiv_def (hG : 2 < #G) :
    modifiedCayleyAutMulEquiv hG =
      (modifiedCayleyAutMulEquivBimorphism hG).trans (modifiedCayleyBimorphismMulEquiv hG) := rfl
@[simp, grind =] lemma modifiedCayleyAutMulEquiv_apply (hG : 2 < #G)
    (φ : modifiedCayleyGraph G ≃g modifiedCayleyGraph G) : modifiedCayleyAutMulEquiv hG φ =
      modifiedCayleyGroupMap hG (Iso.toBimorphismHom (modifiedCayleyGraph G) φ) 1 := rfl
@[simp, grind =] lemma modifiedCayleyAutMulEquiv_symm_apply (hG : 2 < #G) (m : G) :
    (modifiedCayleyAutMulEquiv hG).symm m = modifiedCayleyLeftMulHom m := by
  simp [modifiedCayleyAutMulEquiv_def, modifiedCayleyGroupMap_leftMulBimorphismHom hG]

end TwoLtCard

end LeftMulAndClassification

/-! ### 6. Sharpness at `#G = 2` and De Groot–Sabidussi Realization for All Groups -/

section SharpnessAndDeGrootSabidussi

/-- `Multiplicative (ZMod 2)` has cardinality `2`, sitting strictly at the boundary of `2 < #G`. -/
theorem card_multiplicative_zmod_two : #(Multiplicative (ZMod 2)) = 2 := by simp

/-- The unique non-identity element `Multiplicative.ofAdd 1` of `Multiplicative (ZMod 2)`. -/
def zmodTwoNonone : {x : Multiplicative (ZMod 2) // x ≠ 1} :=
  ⟨Multiplicative.ofAdd (1 : ZMod 2), fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective h)⟩

lemma zmodTwoNonone_def : zmodTwoNonone.1 = Multiplicative.ofAdd (1 : ZMod 2) := rfl
@[simp, grind =] lemma zmodTwoNonone_coe :
    zmodTwoNonone.1 = Multiplicative.ofAdd (1 : ZMod 2) := rfl

private lemma zmodTwoNonone_unique (a : {x : Multiplicative (ZMod 2) // x ≠ 1}) :
    a = zmodTwoNonone := by
  rcases a with ⟨x, hx⟩
  rcases (Fin.cases (Or.inl rfl) (fun i ↦ Fin.cases (Or.inr rfl) (fun j ↦ nomatch j) i)
      (Multiplicative.toAdd x) : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1) with
    h0 | h1
  · exact (hx (Multiplicative.toAdd.injective h0)).elim
  · exact Subtype.ext (Multiplicative.toAdd.injective h1)

private lemma zmodTwoNonone_mul_self : zmodTwoNonone.1 * zmodTwoNonone.1 = 1 := by
  change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; rfl

/-- Vertex involution on `ModifiedCayleyVert (Multiplicative (ZMod 2))` fixing gadgets and swapping
`.grp g ↔ .edge (g * a₀) a₀` (`a₀ = zmodTwoNonone`). -/
def modifiedCayleyZModTwoSwapMap :
    ModifiedCayleyVert (Multiplicative (ZMod 2)) → ModifiedCayleyVert (Multiplicative (ZMod 2))
  | .grp g => .edge (g * zmodTwoNonone.1) zmodTwoNonone
  | .edge g _ => .grp (g * zmodTwoNonone.1)
  | .gadget g a v => .gadget g a v

@[simp, grind =] lemma modifiedCayleyZModTwoSwapMap_grp (g : Multiplicative (ZMod 2)) :
    modifiedCayleyZModTwoSwapMap (.grp g) = .edge (g * zmodTwoNonone.1) zmodTwoNonone := rfl
@[simp, grind =] lemma modifiedCayleyZModTwoSwapMap_edge (g : Multiplicative (ZMod 2))
    (a : {x : Multiplicative (ZMod 2) // x ≠ 1}) :
    modifiedCayleyZModTwoSwapMap (.edge g a) = .grp (g * zmodTwoNonone.1) := rfl
@[simp, grind =] lemma modifiedCayleyZModTwoSwapMap_gadget (g : Multiplicative (ZMod 2))
    (a : {x : Multiplicative (ZMod 2) // x ≠ 1})
    (v : DeGrootFamilyVert (#(Multiplicative (ZMod 2)))
      {x : Multiplicative (ZMod 2) // x ≠ 1} a) :
    modifiedCayleyZModTwoSwapMap (.gadget g a v) = .gadget g a v := rfl

private lemma modifiedCayleyZModTwoSwapMap_involutive :
    Function.Involutive modifiedCayleyZModTwoSwapMap := fun x ↦ by
  cases x with
  | grp g => simp only [modifiedCayleyZModTwoSwapMap, mul_assoc, zmodTwoNonone_mul_self, mul_one]
  | edge g a =>
    rw [zmodTwoNonone_unique a]
    simp only [modifiedCayleyZModTwoSwapMap, mul_assoc, zmodTwoNonone_mul_self, mul_one]
  | gadget _ _ _ => rfl

private lemma modifiedCayleyZModTwoSwapMap_adj
    {x y : ModifiedCayleyVert (Multiplicative (ZMod 2))}
    (h : (modifiedCayleyGraph (Multiplicative (ZMod 2))).Adj x y) :
    (modifiedCayleyGraph (Multiplicative (ZMod 2))).Adj
      (modifiedCayleyZModTwoSwapMap x) (modifiedCayleyZModTwoSwapMap y) := by
  cases h with
  | grp_edge g _ => exact ModifiedCayleyAdj.edge_grp (g * zmodTwoNonone.1) zmodTwoNonone
  | edge_grp g _ => exact ModifiedCayleyAdj.grp_edge (g * zmodTwoNonone.1) zmodTwoNonone
  | edge_leafP g a => rw [zmodTwoNonone_unique a]; exact ModifiedCayleyAdj.grp_leafP g zmodTwoNonone
  | leafP_edge g a => rw [zmodTwoNonone_unique a]; exact ModifiedCayleyAdj.leafP_grp g zmodTwoNonone
  | leafP_grp g a =>
    rw [zmodTwoNonone_unique a]
    change ModifiedCayleyAdj _ _ (.edge ((g * zmodTwoNonone.1) * zmodTwoNonone.1) zmodTwoNonone)
    rw [mul_assoc, zmodTwoNonone_mul_self, mul_one]
    exact ModifiedCayleyAdj.leafP_edge g zmodTwoNonone
  | grp_leafP g a =>
    rw [zmodTwoNonone_unique a]
    change ModifiedCayleyAdj _ (.edge ((g * zmodTwoNonone.1) * zmodTwoNonone.1) zmodTwoNonone) _
    rw [mul_assoc, zmodTwoNonone_mul_self, mul_one]
    exact ModifiedCayleyAdj.edge_leafP g zmodTwoNonone
  | gadget_gadget g a hadj => exact ModifiedCayleyAdj.gadget_gadget g a hadj

/-- Involutive automorphism of `modifiedCayleyGraph (Multiplicative (ZMod 2))` fixing gadgets and
swapping `.grp 1 ↔ .edge a₀ a₀` and `.grp a₀ ↔ .edge 1 a₀` (`a₀ = zmodTwoNonone`). -/
def modifiedCayleyZModTwoSwapIso :
    modifiedCayleyGraph (Multiplicative (ZMod 2)) ≃g
      modifiedCayleyGraph (Multiplicative (ZMod 2)) where
  toFun := modifiedCayleyZModTwoSwapMap
  invFun := modifiedCayleyZModTwoSwapMap
  left_inv x := by exact modifiedCayleyZModTwoSwapMap_involutive x
  right_inv x := by exact modifiedCayleyZModTwoSwapMap_involutive x
  map_rel_iff' {x y} := by
    change (modifiedCayleyGraph (Multiplicative (ZMod 2))).Adj
      (modifiedCayleyZModTwoSwapMap x) (modifiedCayleyZModTwoSwapMap y) ↔ _
    refine ⟨fun h ↦ ?_, modifiedCayleyZModTwoSwapMap_adj⟩
    simpa only [modifiedCayleyZModTwoSwapMap_involutive x,
      modifiedCayleyZModTwoSwapMap_involutive y] using modifiedCayleyZModTwoSwapMap_adj h

lemma modifiedCayleyZModTwoSwapIso_def (x : ModifiedCayleyVert (Multiplicative (ZMod 2))) :
    modifiedCayleyZModTwoSwapIso x = modifiedCayleyZModTwoSwapMap x := rfl
@[simp, grind =] lemma modifiedCayleyZModTwoSwapIso_grp (g : Multiplicative (ZMod 2)) :
    modifiedCayleyZModTwoSwapIso (.grp g) = .edge (g * zmodTwoNonone.1) zmodTwoNonone := rfl
@[simp, grind =] lemma modifiedCayleyZModTwoSwapIso_edge (g : Multiplicative (ZMod 2))
    (a : {x : Multiplicative (ZMod 2) // x ≠ 1}) :
    modifiedCayleyZModTwoSwapIso (.edge g a) = .grp (g * zmodTwoNonone.1) := rfl
@[simp, grind =] lemma modifiedCayleyZModTwoSwapIso_gadget (g : Multiplicative (ZMod 2))
    (a : {x : Multiplicative (ZMod 2) // x ≠ 1})
    (v : DeGrootFamilyVert (#(Multiplicative (ZMod 2)))
      {x : Multiplicative (ZMod 2) // x ≠ 1} a) :
    modifiedCayleyZModTwoSwapIso (.gadget g a v) = .gadget g a v := rfl
@[simp, grind =] lemma modifiedCayleyZModTwoSwapIso_symm :
    modifiedCayleyZModTwoSwapIso.symm = modifiedCayleyZModTwoSwapIso := by ext x; rfl

/-- At `#G = 2`, `modifiedCayleyZModTwoSwapIso` sends `.grp 1` to `.edge zmodTwoNonone.1
zmodTwoNonone`, refuting group-vertex preservation without `2 < #G`. -/
theorem modifiedCayleyZModTwoSwapIso_grp_one :
    modifiedCayleyZModTwoSwapIso (.grp 1) = .edge zmodTwoNonone.1 zmodTwoNonone := by simp

/-- At `G = Multiplicative (ZMod 2)`, `modifiedCayleyLeftMulHom` is not surjective. -/
theorem not_surjective_modifiedCayleyLeftMulHom_zmod_two :
    ¬ Function.Surjective (modifiedCayleyLeftMulHom (G := Multiplicative (ZMod 2))) := by
  intro hsurj; obtain ⟨m, hm⟩ := hsurj modifiedCayleyZModTwoSwapIso
  have h1 := DFunLike.congr_fun hm (.grp 1); simp at h1

private lemma three_aut_injective_zmod_two :
    ∃ f : Fin 3 → (modifiedCayleyGraph (Multiplicative (ZMod 2)) ≃g
        modifiedCayleyGraph (Multiplicative (ZMod 2))), Function.Injective f := by
  let f : Fin 3 → (modifiedCayleyGraph (Multiplicative (ZMod 2)) ≃g
      modifiedCayleyGraph (Multiplicative (ZMod 2)))
    | 0 => 1 | 1 => modifiedCayleyLeftMulHom zmodTwoNonone.1 | 2 => modifiedCayleyZModTwoSwapIso
  refine ⟨f, fun i j hij ↦ ?_⟩
  have hval : f i (.grp 1) = f j (.grp 1) := DFunLike.congr_fun hij (.grp 1)
  have hne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := zmodTwoNonone.2.symm
  fin_cases i <;> fin_cases j <;> simp [f, hne, hne.symm] at hval ⊢

/-- At `G = Multiplicative (ZMod 2)`, `(modifiedCayleyGraph G ≃g modifiedCayleyGraph G)` is not
isomorphic to `G`. -/
theorem isEmpty_modifiedCayleyAut_mulEquiv_zmod_two :
    IsEmpty ((modifiedCayleyGraph (Multiplicative (ZMod 2)) ≃g
      modifiedCayleyGraph (Multiplicative (ZMod 2))) ≃* Multiplicative (ZMod 2)) :=
  ⟨fun e ↦ by
    obtain ⟨f, hf⟩ := three_aut_injective_zmod_two
    have hcard := Fintype.card_le_of_injective (e ∘ f) (e.injective.comp hf)
    simp at hcard⟩

/-- At `G = Multiplicative (ZMod 2)`, `(modifiedCayleyGraph G).Bimorphism` is not isomorphic to
`G`. -/
theorem isEmpty_modifiedCayleyBimorphism_mulEquiv_zmod_two :
    IsEmpty ((modifiedCayleyGraph (Multiplicative (ZMod 2))).Bimorphism ≃*
      Multiplicative (ZMod 2)) :=
  ⟨fun e ↦ by
    obtain ⟨f, hf⟩ := three_aut_injective_zmod_two
    have hcard := Fintype.card_le_of_injective
      (e ∘ Iso.toBimorphismHom (modifiedCayleyGraph (Multiplicative (ZMod 2))) ∘ f)
      (e.injective.comp ((Iso.toBimorphismHom_injective _).comp hf))
    simp at hcard⟩

private lemma eq_of_card_le_two_of_ne {G : Type u} (hG : #G ≤ 2) {a b c : G}
    (hba : b ≠ a) (hca : c ≠ a) : b = c := by
  by_contra hbc
  let f : Fin 3 → G | 0 => a | 1 => b | 2 => c
  have hf : Function.Injective (f ∘ ULift.down : ULift.{u} (Fin 3) → G) := by
    rintro ⟨i⟩ ⟨j⟩ hij
    fin_cases i <;> fin_cases j <;>
      simp [f, hba, hba.symm, hca, hca.symm, hbc, Ne.symm hbc] at hij ⊢
  have h3 : (3 : Cardinal.{u}) ≤ #G := by simpa using Cardinal.mk_le_of_injective hf
  exact (h3.trans hG).not_gt (by norm_num)

private def permMulEquivOfCardLeTwo {G : Type u} [Group G] (hG : #G ≤ 2) :
    Equiv.Perm G ≃* G where
  toFun σ := σ 1
  invFun := Equiv.mulLeft
  left_inv σ := Equiv.ext fun x ↦ by
    change σ 1 * x = σ x
    by_cases hx : x = 1
    · subst hx; exact mul_one (σ 1)
    · exact eq_of_card_le_two_of_ne hG
        (fun h ↦ hx (mul_left_cancel (h.trans (mul_one (σ 1)).symm))) (fun h ↦ hx (σ.injective h))
  right_inv := mul_one
  map_mul' σ₁ σ₂ := by
    change σ₁ (σ₂ 1) = σ₁ 1 * σ₂ 1
    by_cases h₂ : σ₂ 1 = 1
    · rw [h₂, mul_one]
    · exact eq_of_card_le_two_of_ne hG (fun h ↦ h₂ (σ₁.injective h))
        (fun h ↦ h₂ (mul_left_cancel (h.trans (mul_one (σ₁ 1)).symm)))

/-- **De Groot–Sabidussi realization theorem for all groups**: for every group `G : Type u`, there
exists a simple graph `Γ` on `V : Type u` such that `Iso.toBimorphismHom Γ` is surjective and both
`Γ ≃g Γ` and `Γ.Bimorphism` are isomorphic to `G`. -/
theorem exists_simpleGraph_bimorphism_and_aut_mulEquiv_group (G : Type u) [Group G] :
    ∃ (V : Type u) (Γ : SimpleGraph V),
      Function.Surjective (Iso.toBimorphismHom Γ) ∧
        Nonempty ((Γ ≃g Γ) ≃* G) ∧ Nonempty (Γ.Bimorphism ≃* G) := by
  rcases le_or_gt (#G) 2 with hle | hgt
  · let eAut : ((⊥ : SimpleGraph G) ≃g (⊥ : SimpleGraph G)) ≃* Equiv.Perm G :=
      { toFun := fun φ ↦ φ.toEquiv, invFun := fun σ ↦ ⟨σ, Iff.rfl⟩,
        left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl,
        map_mul' := fun _ _ ↦ rfl }
    let eBi : (⊥ : SimpleGraph G).Bimorphism ≃* Equiv.Perm G :=
      { toFun := fun β ↦ β.toEquiv, invFun := fun σ ↦ ⟨⟨σ, False.elim⟩⟩,
        left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl,
        map_mul' := fun _ _ ↦ rfl }
    exact ⟨G, (⊥ : SimpleGraph G), fun β ↦ ⟨⟨β.toEquiv, Iff.rfl⟩, by ext; rfl⟩,
      ⟨eAut.trans (permMulEquivOfCardLeTwo hle)⟩, ⟨eBi.trans (permMulEquivOfCardLeTwo hle)⟩⟩
  · exact ⟨ModifiedCayleyVert G, modifiedCayleyGraph G,
      surjective_toBimorphismHom_modifiedCayleyGraph hgt,
      ⟨modifiedCayleyAutMulEquiv hgt⟩, ⟨modifiedCayleyBimorphismMulEquiv hgt⟩⟩

end SharpnessAndDeGrootSabidussi

end Papers.arxiv_2401_02775
