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

public import Papers.arxiv_2401_02775.ModifiedCayley
public import Papers.arxiv_2401_02775.MotivatingExamples

/-!
# Top-Layer Modified Cayley Graphs and Monoid Bimorphism Realization

This module formalizes the top-layer modified Cayley graph construction, its bimorphism and
automorphism classification, sharpness of nontriviality of the target submonoid, and the main
universal bimorphism realization theorem for group-embeddable monoids from Thomas D. H. Coleman
and Isaac K. Dilley, *Every group-embeddable monoid arises as the bimorphism monoid of some graph*
(`main.tex`, lines 165–182 and 699–882).

Given a group `G : Type u` and a submonoid `B : Submonoid G`,
`Papers.arxiv_2401_02775.modifiedCayleyBiGraph B`
adds a top-layer vertex `.top g` above each `.base (.grp g)` with vertical rung edges
`.base (.grp g) ~ .top g` for all `g : G` and a top clique connecting all distinct `.top a`,
`.top b` with `a, b ∈ B`. Whenever `2 < #G` (for an arbitrary submonoid `B`), every bimorphism
preserves the base layer, fixes gadget indices via
`Papers.arxiv_2401_02775.modifiedCayleyBiGroupMap`, acts by
left multiplication on both layers, and restricts to a bimorphism of `modifiedCayleyGraph G`. When
`[Nontrivial B]`, left multiplication preserves top-clique adjacency if and only if the multiplier
lies in `B`, yielding `(modifiedCayleyBiGraph B).Bimorphism ≃* B` and
`(modifiedCayleyBiGraph B ≃g modifiedCayleyBiGraph B) ≃* Bˣ` (whereas for `B = ⊥` the bimorphism
monoid is isomorphic to `G`). Combining `Subsingleton M` on `(⊥ : SimpleGraph PUnit)` with an
infinite group product `G₀ × ULift.{u} (Multiplicative ℤ)` in `Type u` establishes that a monoid
`M : Type u` is group-embeddable if and only if `M` arises as `Γ.Bimorphism` (and likewise under
left-to-right composition `Γ.Bimorphismᵐᵒᵖ`) for some simple graph `Γ` in `Type u`, witnessed
concretely on the infinite non-commutative non-group monoid `FreeMonoid (Fin 2)`.

## Main declarations

- **Top-layer graph & induced subgraphs**: `Papers.arxiv_2401_02775.ModifiedCayleyBiVert`,
  `Papers.arxiv_2401_02775.ModifiedCayleyBiAdj`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGraph`,
  `Papers.arxiv_2401_02775.modifiedCayleyBaseEmbedding`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGadgetSet`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGadgetEmbedding`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGadgetIso`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGadgetFamily`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiTopSet`.
- **Degrees, `6`-cycles & cut-bridge acyclicity**:
  `Papers.arxiv_2401_02775.card_neighborSet_modifiedCayleyBi_edge`,
  `Papers.arxiv_2401_02775.card_neighborSet_modifiedCayleyBi_gadget_leafP`,
  `Papers.arxiv_2401_02775.lt_card_neighborSet_modifiedCayleyBi_gadget_of_ne_leafP`,
  `Papers.arxiv_2401_02775.card_neighborSet_modifiedCayleyBi_grp_le`,
  `Papers.arxiv_2401_02775.five_le_card_neighborSet_modifiedCayleyBi_grp`,
  `Papers.arxiv_2401_02775.card_neighborSet_modifiedCayleyBi_top_of_notMem`,
  `Papers.arxiv_2401_02775.card_neighborSet_modifiedCayleyBi_top_le`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiSixCycle`,
  `Papers.arxiv_2401_02775.isCycle_modifiedCayleyBiSixCycle`,
  `Papers.arxiv_2401_02775.not_isCycle_modifiedCayleyBi_gadget_of_ne_leafP`.
- **Base-layer preservation, gadget stability & top-layer equivariance (`2 < #G`)**:
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_base_ne_top`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_grp_mem_range`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGroupMap`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_grp`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_gadget`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_image_gadgetSet`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_image_gadgetFamily`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_edge`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGroupMap_mul`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_grp_mul`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGroupMap_eq_mul`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_top`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiRestrictBase`.
- **Left-multiplication action, monoid/automorphism classification & sharpness of `Nontrivial B`**:
  `Papers.arxiv_2401_02775.modifiedCayleyBiLeftMulEquiv`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiLeftMul_preserve_adj_of_mem`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiLeftMul_preserve_adj_iff`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiLeftMulHom`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiLeftMulHom_injective`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGroupMap_one_mem`,
  `Papers.arxiv_2401_02775.eq_modifiedCayleyBiLeftMulHom`,
  `Papers.arxiv_2401_02775.existsUnique_modifiedCayleyBiBimorphism_grp_eq_iff`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphismMulEquiv`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphismMulEquivOfInjective`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiAutMulEquivUnits`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBotBimorphismMulEquiv`,
  `Papers.arxiv_2401_02775.isEmpty_modifiedCayleyBiBot_bimorphism_mulEquiv_bot_int`.
- **Universal realization theorem, opposite variant, characterization & `FreeMonoid (Fin 2)`**:
  `Papers.arxiv_2401_02775.exists_simpleGraph_bimorphism_mulEquiv`,
  `Papers.arxiv_2401_02775.Bimorphism.unop_mul_apply`,
  `Papers.arxiv_2401_02775.exists_simpleGraph_bimorphism_mulOpposite_mulEquiv`,
  `Papers.arxiv_2401_02775.isGroupEmbeddable_iff_exists_simpleGraph_bimorphism_mulEquiv`,
  `Papers.arxiv_2401_02775.freeMonoidFinTwoBiGraph`,
  `Papers.arxiv_2401_02775.freeMonoidFinTwoBiGraphBimorphismMulEquiv`,
  `Papers.arxiv_2401_02775.exists_mul_ne_mul_comm_freeMonoidFinTwoBiGraph_bimorphism`,
  `Papers.arxiv_2401_02775.not_forall_isUnit_freeMonoidFinTwoBiGraph_bimorphism`,
  `Papers.arxiv_2401_02775.not_surjective_toBimorphismHom_freeMonoidFinTwoBiGraph`.

## Source correspondence

Corresponds to `main.tex` (lines 165–182 and 699–882):
- `\label{bigraph}` (lines 703–716) and `(C, •)` (line 830):
  `Papers.arxiv_2401_02775.ModifiedCayleyBiVert`, `Papers.arxiv_2401_02775.ModifiedCayleyBiAdj`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGraph`,
  `Papers.arxiv_2401_02775.modifiedCayleyBaseEmbedding`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGadgetSet`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGadgetIso`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGadgetFamily`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiTopSet`.
- `\label{holefilleragain}` (lines 802–818):
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_gadget`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_image_gadgetSet`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_image_gadgetFamily`.
- `\label{betainsideagain}` (lines 822–824):
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_edge`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGroupMap_mul`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_grp_mul`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiGroupMap_eq_mul`.
- `\label{maintheorem}` (lines 175–177 and proof Steps (1)–(3) on lines 836–881):
  `Papers.arxiv_2401_02775.modifiedCayleyBiLeftMulEquiv`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiLeftMul_preserve_adj_iff`,
  `Papers.arxiv_2401_02775.existsUnique_modifiedCayleyBiBimorphism_grp_eq_iff`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_base_ne_top`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphism_top`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiRestrictBase`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphismMulEquiv`,
  `Papers.arxiv_2401_02775.modifiedCayleyBiBimorphismMulEquivOfInjective`,
  `Papers.arxiv_2401_02775.exists_simpleGraph_bimorphism_mulEquiv`,
  `Papers.arxiv_2401_02775.exists_simpleGraph_bimorphism_mulOpposite_mulEquiv`,
  `Papers.arxiv_2401_02775.isGroupEmbeddable_iff_exists_simpleGraph_bimorphism_mulEquiv`.

## Formalization Notes

None.-/

@[expose] public section

universe u

namespace Papers.arxiv_2401_02775

open SimpleGraph

open Cardinal

/-! ### 1. Top-Layer Modified Cayley Graph Construction and Induced Subgraphs -/

section Construction

/-- Vertex carrier in `Type u` of the top-layer modified Cayley graph of a group `G : Type u`. -/
inductive ModifiedCayleyBiVert (G : Type u) [Group G] : Type u
  /-- Vertex `x` lying in the base modified Cayley graph `modifiedCayleyGraph G`. -/
  | base (x : ModifiedCayleyVert G)
  /-- Top-layer vertex `(g, •)` lying above the group element `g ∈ G`. -/
  | top (g : G)

/-- Symmetric, loopless adjacency relation of `modifiedCayleyBiGraph B` for a submonoid
`B : Submonoid G`. -/
inductive ModifiedCayleyBiAdj {G : Type u} [Group G] (B : Submonoid G) :
    ModifiedCayleyBiVert G → ModifiedCayleyBiVert G → Prop
  /-- Base-layer adjacency inherited from `modifiedCayleyGraph G`. -/
  | base_base {x y : ModifiedCayleyVert G} (h : (modifiedCayleyGraph G).Adj x y) :
      ModifiedCayleyBiAdj B (.base x) (.base y)
  /-- Vertical rung adjacency between `.base (.grp g)` and `.top g`. -/
  | base_top (g : G) : ModifiedCayleyBiAdj B (.base (.grp g)) (.top g)
  /-- Symmetric vertical rung adjacency between `.top g` and `.base (.grp g)`. -/
  | top_base (g : G) : ModifiedCayleyBiAdj B (.top g) (.base (.grp g))
  /-- Top-clique adjacency between distinct `.top a` and `.top b` for `a, b ∈ B`. -/
  | top_top {a b : G} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
      ModifiedCayleyBiAdj B (.top a) (.top b)

/-- The **top-layer modified Cayley graph** associated to a submonoid `B : Submonoid G`, adding a
top vertex `.top g` adjacent to `.base (.grp g)` for every `g : G` and connecting all distinct
pairs `.top a`, `.top b` with `a, b ∈ B`. -/
def modifiedCayleyBiGraph {G : Type u} [Group G] (B : Submonoid G) :
    SimpleGraph (ModifiedCayleyBiVert G) where
  Adj := ModifiedCayleyBiAdj B
  symm := ⟨fun _ _ h ↦ by
    cases h with
    | base_base hadj => exact .base_base hadj.symm
    | base_top g => exact .top_base g
    | top_base g => exact .base_top g
    | top_top ha hb hab => exact .top_top hb ha hab.symm⟩
  loopless := ⟨fun _ h ↦ by
    cases h with
    | base_base hadj => exact hadj.ne rfl
    | top_top _ _ hab => exact hab rfl⟩

section GraphAPI

variable {G : Type u} [Group G]

lemma modifiedCayleyBiGraph_adj_def (B : Submonoid G) (u v : ModifiedCayleyBiVert G) :
    (modifiedCayleyBiGraph B).Adj u v = ModifiedCayleyBiAdj B u v := rfl

@[simp, grind =] theorem modifiedCayleyBiGraph_adj_base_base (B : Submonoid G)
    (x y : ModifiedCayleyVert G) :
    (modifiedCayleyBiGraph B).Adj (.base x) (.base y) ↔ (modifiedCayleyGraph G).Adj x y :=
  ⟨fun h ↦ by cases h with | base_base hadj => exact hadj, ModifiedCayleyBiAdj.base_base⟩

@[simp, grind =] theorem modifiedCayleyBiGraph_adj_base_top (B : Submonoid G)
    (x : ModifiedCayleyVert G) (g : G) :
    (modifiedCayleyBiGraph B).Adj (.base x) (.top g) ↔ x = .grp g :=
  ⟨fun h ↦ by cases h; rfl, fun hx ↦ hx ▸ ModifiedCayleyBiAdj.base_top g⟩

@[simp, grind =] theorem modifiedCayleyBiGraph_adj_top_base (B : Submonoid G)
    (g : G) (x : ModifiedCayleyVert G) :
    (modifiedCayleyBiGraph B).Adj (.top g) (.base x) ↔ x = .grp g :=
  ⟨fun h ↦ by cases h; rfl, fun hx ↦ hx ▸ ModifiedCayleyBiAdj.top_base g⟩

@[simp, grind =] theorem modifiedCayleyBiGraph_adj_top_top (B : Submonoid G) (a b : G) :
    (modifiedCayleyBiGraph B).Adj (.top a) (.top b) ↔ a ∈ B ∧ b ∈ B ∧ a ≠ b :=
  ⟨fun h ↦ by cases h with | top_top ha hb hab => exact ⟨ha, hb, hab⟩,
   fun ⟨ha, hb, hab⟩ ↦ ModifiedCayleyBiAdj.top_top ha hb hab⟩

/-- Characterization of all neighbors of `.top g` in `modifiedCayleyBiGraph B`. -/
theorem modifiedCayleyBiGraph_adj_top_iff (B : Submonoid G) (g : G) (y : ModifiedCayleyBiVert G) :
    (modifiedCayleyBiGraph B).Adj (.top g) y ↔
      y = .base (.grp g) ∨ (g ∈ B ∧ ∃ b ∈ B, g ≠ b ∧ y = .top b) := by
  cases y with
  | base x => simp
  | top b =>
    simp only [modifiedCayleyBiGraph_adj_top_top, reduceCtorEq, ModifiedCayleyBiVert.top.injEq,
      false_or]
    exact ⟨fun ⟨hg, hb, hne⟩ ↦ ⟨hg, b, hb, hne, rfl⟩,
      fun ⟨hg, _, hb, hne, hy⟩ ↦ by subst hy; exact ⟨hg, hb, hne⟩⟩

/-- When `g ∉ B`, `.base (.grp g)` is the unique neighbor of `.top g` in
`modifiedCayleyBiGraph B`. -/
theorem modifiedCayleyBiGraph_adj_top_of_notMem_iff {B : Submonoid G} {g : G} (hg : g ∉ B)
    (y : ModifiedCayleyBiVert G) :
    (modifiedCayleyBiGraph B).Adj (.top g) y ↔ y = .base (.grp g) := by
  rw [modifiedCayleyBiGraph_adj_top_iff]
  simp [hg]

/-- Characterization of all neighbors of `.base (.grp g)` in `modifiedCayleyBiGraph B`. -/
theorem modifiedCayleyBiGraph_adj_base_grp_iff (B : Submonoid G) (g : G)
    (y : ModifiedCayleyBiVert G) :
    (modifiedCayleyBiGraph B).Adj (.base (.grp g)) y ↔
      y = .top g ∨ ∃ x : ModifiedCayleyVert G, (modifiedCayleyGraph G).Adj (.grp g) x ∧
        y = .base x := by
  cases y with
  | base x =>
    simp only [modifiedCayleyBiGraph_adj_base_base, reduceCtorEq, ModifiedCayleyBiVert.base.injEq,
      false_or]
    exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨_, h, hx⟩ ↦ hx ▸ h⟩
  | top h => simp [eq_comm]

/-- Characterization of all neighbors of a non-group base vertex `.base x` (`∀ g, x ≠ .grp g`) in
`modifiedCayleyBiGraph B`. -/
theorem modifiedCayleyBiGraph_adj_base_of_ne_grp_iff (B : Submonoid G) {x : ModifiedCayleyVert G}
    (hx : ∀ g : G, x ≠ .grp g) (y : ModifiedCayleyBiVert G) :
    (modifiedCayleyBiGraph B).Adj (.base x) y ↔
      ∃ z : ModifiedCayleyVert G, (modifiedCayleyGraph G).Adj x z ∧ y = .base z := by
  cases y with
  | base z =>
    simp only [modifiedCayleyBiGraph_adj_base_base, ModifiedCayleyBiVert.base.injEq]
    exact ⟨fun h ↦ ⟨z, h, rfl⟩, fun ⟨_, h, hz⟩ ↦ hz ▸ h⟩
  | top g => simp [hx g]

/-- Characterization of all neighbors of `.base (.gadget g a v)` (`v ≠ p_a`) in
`modifiedCayleyBiGraph B`. -/
theorem modifiedCayleyBiGraph_adj_gadget_of_ne_leafP_iff (B : Submonoid G) {g : G}
    {a : {a : G // a ≠ 1}} {v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a}
    (hv : v ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a) (y : ModifiedCayleyBiVert G) :
    (modifiedCayleyBiGraph B).Adj (.base (.gadget g a v)) y ↔
      ∃ w : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a,
        (deGrootFamilyGraph (#G) {x : G // x ≠ 1} a).Adj v w ∧ y = .base (.gadget g a w) := by
  rw [modifiedCayleyBiGraph_adj_base_of_ne_grp_iff B (by intro _ h; cases h)]
  constructor
  · rintro ⟨z, hadj, rfl⟩
    obtain ⟨w, hvw, rfl⟩ := (modifiedCayleyGraph_adj_gadget_of_ne_leafP_iff hv z).mp hadj
    exact ⟨w, hvw, rfl⟩
  · rintro ⟨w, hvw, rfl⟩
    exact ⟨.gadget g a w, (modifiedCayleyGraph_adj_gadget_gadget_same g a v w).mpr hvw, rfl⟩

/-- Induced graph embedding of `modifiedCayleyGraph G` into `modifiedCayleyBiGraph B` as the base
layer. -/
def modifiedCayleyBaseEmbedding (B : Submonoid G) :
    modifiedCayleyGraph G ↪g modifiedCayleyBiGraph B where
  toEmbedding := ⟨ModifiedCayleyBiVert.base, fun _ _ h ↦ by cases h; rfl⟩
  map_rel_iff' := modifiedCayleyBiGraph_adj_base_base B _ _

lemma modifiedCayleyBaseEmbedding_def (B : Submonoid G) (x : ModifiedCayleyVert G) :
    modifiedCayleyBaseEmbedding B x = .base x := rfl
@[simp, grind =] lemma modifiedCayleyBaseEmbedding_apply (B : Submonoid G)
    (x : ModifiedCayleyVert G) :
    modifiedCayleyBaseEmbedding B x = .base x := rfl

/-- Vertex set `(g, R_a)` of the `a`-th gadget attached at `g` inside `ModifiedCayleyBiVert G`. -/
def modifiedCayleyBiGadgetSet (g : G) (a : {a : G // a ≠ 1}) : Set (ModifiedCayleyBiVert G) :=
  Set.range fun v ↦ .base (.gadget g a v)

lemma modifiedCayleyBiGadgetSet_def (g : G) (a : {a : G // a ≠ 1}) :
    modifiedCayleyBiGadgetSet g a = Set.range fun v ↦ .base (.gadget g a v) := rfl

/-- `modifiedCayleyBiGadgetSet g a` is the image of `modifiedCayleyGadgetSet g a` under
`ModifiedCayleyBiVert.base`. -/
theorem modifiedCayleyBiGadgetSet_eq_image_base (g : G) (a : {a : G // a ≠ 1}) :
    modifiedCayleyBiGadgetSet g a = ModifiedCayleyBiVert.base '' modifiedCayleyGadgetSet g a := by
  ext y
  simp only [modifiedCayleyBiGadgetSet_def, Set.mem_range, Set.mem_image,
    mem_modifiedCayleyGadgetSet_iff]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨.gadget g a v, ⟨v, rfl⟩, hv⟩,
    fun ⟨_, ⟨v, hx⟩, hy⟩ ↦ ⟨v, hy.symm.trans (congrArg ModifiedCayleyBiVert.base hx) |>.symm⟩⟩

/-- Membership characterization for `modifiedCayleyBiGadgetSet g a`. -/
theorem mem_modifiedCayleyBiGadgetSet_iff (g : G) (a : {a : G // a ≠ 1})
    (y : ModifiedCayleyBiVert G) :
    y ∈ modifiedCayleyBiGadgetSet g a ↔
      ∃ v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a, y = .base (.gadget g a v) := by
  simp only [modifiedCayleyBiGadgetSet_def, Set.mem_range, eq_comm]

@[simp] lemma top_notMem_modifiedCayleyBiGadgetSet (g h : G) (a : {a : G // a ≠ 1}) :
    ModifiedCayleyBiVert.top h ∉ modifiedCayleyBiGadgetSet g a := by rintro ⟨_, ⟨⟩⟩
@[simp] lemma base_grp_notMem_modifiedCayleyBiGadgetSet (g h : G) (a : {a : G // a ≠ 1}) :
    ModifiedCayleyBiVert.base (.grp h) ∉ modifiedCayleyBiGadgetSet g a := by rintro ⟨_, ⟨⟩⟩
@[simp] lemma base_edge_notMem_modifiedCayleyBiGadgetSet (g h : G) (a b : {a : G // a ≠ 1}) :
    ModifiedCayleyBiVert.base (.edge h b) ∉ modifiedCayleyBiGadgetSet g a := by rintro ⟨_, ⟨⟩⟩

@[simp, grind =] lemma base_gadget_mem_modifiedCayleyBiGadgetSet_iff (g h : G)
    (a b : {a : G // a ≠ 1}) (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} b) :
    ModifiedCayleyBiVert.base (.gadget h b v) ∈ modifiedCayleyBiGadgetSet g a ↔
      h = g ∧ b = a := by
  rw [mem_modifiedCayleyBiGadgetSet_iff]
  exact ⟨fun ⟨_, hw⟩ ↦ by cases hw; exact ⟨rfl, rfl⟩,
    fun ⟨hh, hb⟩ ↦ by subst hh hb; exact ⟨v, rfl⟩⟩

/-- Graph embedding of the `a`-th de Groot gadget into `modifiedCayleyBiGraph B` at `g`. -/
noncomputable def modifiedCayleyBiGadgetEmbedding (B : Submonoid G) (g : G)
    (a : {a : G // a ≠ 1}) :
    deGrootFamilyGraph (#G) {x : G // x ≠ 1} a ↪g modifiedCayleyBiGraph B :=
  (modifiedCayleyGadgetEmbedding g a).trans (modifiedCayleyBaseEmbedding B)

lemma modifiedCayleyBiGadgetEmbedding_def (B : Submonoid G) (g : G) (a : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) :
    modifiedCayleyBiGadgetEmbedding B g a v = .base (.gadget g a v) := rfl
@[simp, grind =] lemma modifiedCayleyBiGadgetEmbedding_apply (B : Submonoid G) (g : G)
    (a : {a : G // a ≠ 1}) (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) :
    modifiedCayleyBiGadgetEmbedding B g a v = .base (.gadget g a v) := rfl

/-- Graph isomorphism between `deGrootFamilyGraph (#G) {x : G // x ≠ 1} a` and the induced
subgraph `(g, R_a)` of `modifiedCayleyBiGraph B` on `modifiedCayleyBiGadgetSet g a`. -/
noncomputable def modifiedCayleyBiGadgetIso (B : Submonoid G) (g : G) (a : {a : G // a ≠ 1}) :
    deGrootFamilyGraph (#G) {x : G // x ≠ 1} a ≃g
      (modifiedCayleyBiGraph B).induce (modifiedCayleyBiGadgetSet g a) where
  toEquiv := Equiv.ofInjective (fun v ↦ ModifiedCayleyBiVert.base (.gadget g a v))
    (modifiedCayleyBiGadgetEmbedding B g a).injective
  map_rel_iff' {v w} := by
    change (modifiedCayleyBiGraph B).Adj (.base (.gadget g a v)) (.base (.gadget g a w)) ↔ _
    simp

lemma modifiedCayleyBiGadgetIso_def (B : Submonoid G) (g : G) (a : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) :
    (modifiedCayleyBiGadgetIso B g a v : ModifiedCayleyBiVert G) = .base (.gadget g a v) := rfl
@[simp, grind =] lemma modifiedCayleyBiGadgetIso_apply_coe (B : Submonoid G) (g : G)
    (a : {a : G // a ≠ 1}) (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) :
    (modifiedCayleyBiGadgetIso B g a v : ModifiedCayleyBiVert G) = .base (.gadget g a v) := rfl

/-- Family `R(g) = {(g, R_a) : a ∈ G \ {1}}` of gadget vertex sets attached at `g` inside
`ModifiedCayleyBiVert G`. -/
def modifiedCayleyBiGadgetFamily (g : G) : Set (Set (ModifiedCayleyBiVert G)) :=
  Set.range (modifiedCayleyBiGadgetSet g)

lemma modifiedCayleyBiGadgetFamily_def (g : G) :
    modifiedCayleyBiGadgetFamily g = Set.range (modifiedCayleyBiGadgetSet g) := rfl

/-- Membership characterization for `modifiedCayleyBiGadgetFamily g`. -/
theorem mem_modifiedCayleyBiGadgetFamily_iff (g : G) (S : Set (ModifiedCayleyBiVert G)) :
    S ∈ modifiedCayleyBiGadgetFamily g ↔
      ∃ a : {a : G // a ≠ 1}, modifiedCayleyBiGadgetSet g a = S := Iff.rfl

/-- Top-layer vertex set `(C, •) = ModifiedCayleyBiVert.top '' C` associated to `C : Set G`. -/
def modifiedCayleyBiTopSet (C : Set G) : Set (ModifiedCayleyBiVert G) :=
  ModifiedCayleyBiVert.top '' C

lemma modifiedCayleyBiTopSet_def (C : Set G) :
    modifiedCayleyBiTopSet C = ModifiedCayleyBiVert.top '' C := rfl

/-- Membership characterization for `modifiedCayleyBiTopSet C`. -/
theorem mem_modifiedCayleyBiTopSet_iff (C : Set G) (y : ModifiedCayleyBiVert G) :
    y ∈ modifiedCayleyBiTopSet C ↔ ∃ g ∈ C, y = .top g := by
  simp only [modifiedCayleyBiTopSet_def, Set.mem_image, eq_comm]

@[simp] lemma base_notMem_modifiedCayleyBiTopSet (C : Set G) (x : ModifiedCayleyVert G) :
    ModifiedCayleyBiVert.base x ∉ modifiedCayleyBiTopSet C := by
  rintro ⟨_, _, ⟨⟩⟩

@[simp, grind =] lemma top_mem_modifiedCayleyBiTopSet_iff (C : Set G) (g : G) :
    ModifiedCayleyBiVert.top g ∈ modifiedCayleyBiTopSet C ↔ g ∈ C := by
  simp [modifiedCayleyBiTopSet_def]

end GraphAPI

end Construction

/-! ### 2. Neighborhood Cardinalities, `6`-Cycles, and Cut-Bridge Acyclicity -/

section DegreesAndCycles

variable {G : Type u} [Group G]

/-- The neighborhood of `.base (.edge g a)` in `modifiedCayleyBiGraph B` is
`{.base (.grp g), .base (.gadget g a p_a)}`. -/
@[simp, grind =] theorem neighborSet_modifiedCayleyBi_edge (B : Submonoid G) (g : G)
    (a : {a : G // a ≠ 1}) :
    (modifiedCayleyBiGraph B).neighborSet (.base (.edge g a)) =
      {.base (.grp g), .base (.gadget g a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a))} := by
  ext y
  rw [mem_neighborSet, modifiedCayleyBiGraph_adj_base_of_ne_grp_iff B (by intro _ h; cases h)]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases (modifiedCayleyGraph_adj_edge_iff g a z).mp hz with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨.grp g, ModifiedCayleyAdj.edge_grp g a, rfl⟩
    · exact ⟨_, ModifiedCayleyAdj.edge_leafP g a, rfl⟩

/-- Every subdivided-edge vertex `.base (.edge g a)` has neighborhood cardinality `2` in
`modifiedCayleyBiGraph B`. -/
theorem card_neighborSet_modifiedCayleyBi_edge (B : Submonoid G) (g : G) (a : {a : G // a ≠ 1}) :
    #((modifiedCayleyBiGraph B).neighborSet (.base (.edge g a))) = 2 := by
  rw [neighborSet_modifiedCayleyBi_edge, Cardinal.mk_insert (by simp), Cardinal.mk_singleton,
    one_add_one_eq_two]

/-- The neighborhood of `.base (.gadget g a p_a)` in `modifiedCayleyBiGraph B` is
`{.base (.edge g a), .base (.grp (g * a.1)), .base (.gadget g a q_a)}`. -/
@[simp, grind =] theorem neighborSet_modifiedCayleyBi_gadget_leafP (B : Submonoid G) (g : G)
    (a : {a : G // a ≠ 1}) :
    (modifiedCayleyBiGraph B).neighborSet
        (.base (.gadget g a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a))) =
      {.base (.edge g a), .base (.grp (g * a.1)),
        .base (.gadget g a (deGrootFamilyRootQ (#G) {x : G // x ≠ 1} a))} := by
  ext y
  rw [mem_neighborSet, modifiedCayleyBiGraph_adj_base_of_ne_grp_iff B (by intro _ h; cases h)]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases (modifiedCayleyGraph_adj_gadget_leafP_iff g a z).mp hz with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨.edge g a, ModifiedCayleyAdj.leafP_edge g a, rfl⟩
    · exact ⟨.grp (g * a.1), ModifiedCayleyAdj.leafP_grp g a, rfl⟩
    · exact ⟨_, ModifiedCayleyAdj.gadget_gadget g a
        (deGrootFamilyGraph_adj_leafP_rootQ (#G) {x : G // x ≠ 1} a), rfl⟩

/-- Every gadget leaf `.base (.gadget g a p_a)` has neighborhood cardinality `3` in
`modifiedCayleyBiGraph B`. -/
theorem card_neighborSet_modifiedCayleyBi_gadget_leafP (B : Submonoid G) (g : G)
    (a : {a : G // a ≠ 1}) :
    #((modifiedCayleyBiGraph B).neighborSet
      (.base (.gadget g a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a)))) = 3 := by
  rw [neighborSet_modifiedCayleyBi_gadget_leafP, Cardinal.mk_insert (by simp),
    Cardinal.mk_insert (by simp), Cardinal.mk_singleton]
  norm_num

/-- Every non-leaf gadget vertex `.base (.gadget g a v)` (`v ≠ p_a`) has neighborhood cardinality
strictly greater than `max (#G) ℵ₀` in `modifiedCayleyBiGraph B`. -/
theorem lt_card_neighborSet_modifiedCayleyBi_gadget_of_ne_leafP (B : Submonoid G) {g : G}
    {a : {a : G // a ≠ 1}} {v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a}
    (hv : v ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a) :
    max (#G) ℵ₀ < #((modifiedCayleyBiGraph B).neighborSet (.base (.gadget g a v))) :=
  (lt_card_neighborSet_modifiedCayley_gadget_of_ne_leafP hv).trans_le
    ((modifiedCayleyBaseEmbedding B).toHom.card_neighborSet_le_of_injective
      (modifiedCayleyBaseEmbedding B).injective (.gadget g a v))

/-- The neighborhood of `.base (.grp g)` in `modifiedCayleyBiGraph B` consists of `.top g` together
with `ModifiedCayleyBiVert.base '' (modifiedCayleyGraph G).neighborSet (.grp g)`. -/
theorem neighborSet_modifiedCayleyBi_grp (B : Submonoid G) (g : G) :
    (modifiedCayleyBiGraph B).neighborSet (.base (.grp g)) =
      insert (.top g)
        (ModifiedCayleyBiVert.base '' (modifiedCayleyGraph G).neighborSet (.grp g)) := by
  ext y
  rw [mem_neighborSet, modifiedCayleyBiGraph_adj_base_grp_iff]
  simp only [Set.mem_insert_iff, Set.mem_image, mem_neighborSet, eq_comm]

/-- Exact cardinal relation `#((modifiedCayleyBiGraph B).neighborSet (.base (.grp g))) =
#((modifiedCayleyGraph G).neighborSet (.grp g)) + 1`. -/
theorem card_neighborSet_modifiedCayleyBi_grp_eq (B : Submonoid G) (g : G) :
    #((modifiedCayleyBiGraph B).neighborSet (.base (.grp g))) =
      #((modifiedCayleyGraph G).neighborSet (.grp g)) + 1 := by
  have hbase : Function.Injective (ModifiedCayleyBiVert.base (G := G)) := fun _ _ h ↦ by
    cases h; rfl
  rw [neighborSet_modifiedCayleyBi_grp, Cardinal.mk_insert (by rintro ⟨_, _, ⟨⟩⟩),
    Cardinal.mk_image_eq hbase]

/-- Every base group vertex `.base (.grp g)` has neighborhood cardinality at most `max (#G) ℵ₀` in
`modifiedCayleyBiGraph B`. -/
theorem card_neighborSet_modifiedCayleyBi_grp_le (B : Submonoid G) (g : G) :
    #((modifiedCayleyBiGraph B).neighborSet (.base (.grp g))) ≤ max (#G) ℵ₀ := by
  rw [card_neighborSet_modifiedCayleyBi_grp_eq]
  have hone : (1 : Cardinal.{u}) ≤ max (#G) ℵ₀ :=
    (Cardinal.natCast_le_aleph0 (n := 1)).trans (le_max_right (#G) ℵ₀)
  exact Cardinal.add_le_of_le (le_max_right (#G) ℵ₀)
    (card_neighborSet_modifiedCayley_grp_le g) hone

/-- When `2 < #G`, every base group vertex `.base (.grp g)` has neighborhood cardinality at least
`5` in `modifiedCayleyBiGraph B`. -/
theorem five_le_card_neighborSet_modifiedCayleyBi_grp (B : Submonoid G) (hG : 2 < #G) (g : G) :
    5 ≤ #((modifiedCayleyBiGraph B).neighborSet (.base (.grp g))) := by
  rw [card_neighborSet_modifiedCayleyBi_grp_eq]
  have h41 : (5 : Cardinal.{u}) = 4 + 1 := by norm_num
  rw [h41]
  exact add_le_add_left (four_le_card_neighborSet_modifiedCayley_grp hG g) 1

/-- When `g ∉ B`, the neighborhood of `.top g` in `modifiedCayleyBiGraph B` is the singleton
`{.base (.grp g)}`. -/
@[simp, grind =] theorem neighborSet_modifiedCayleyBi_top_of_notMem {B : Submonoid G} {g : G}
    (hg : g ∉ B) :
    (modifiedCayleyBiGraph B).neighborSet (.top g) = {.base (.grp g)} := by
  ext y
  exact modifiedCayleyBiGraph_adj_top_of_notMem_iff hg y

/-- When `g ∉ B`, `.top g` has neighborhood cardinality `1` in `modifiedCayleyBiGraph B`. -/
theorem card_neighborSet_modifiedCayleyBi_top_of_notMem {B : Submonoid G} {g : G} (hg : g ∉ B) :
    #((modifiedCayleyBiGraph B).neighborSet (.top g)) = 1 := by
  rw [neighborSet_modifiedCayleyBi_top_of_notMem hg, Cardinal.mk_singleton]

/-- Every top-layer vertex `.top g` has neighborhood cardinality at most `max (#G) ℵ₀` in
`modifiedCayleyBiGraph B` (unconditionally for every group `G` and submonoid `B`). -/
theorem card_neighborSet_modifiedCayleyBi_top_le (B : Submonoid G) (g : G) :
    #((modifiedCayleyBiGraph B).neighborSet (.top g)) ≤ max (#G) ℵ₀ := by
  have hsub : (modifiedCayleyBiGraph B).neighborSet (.top g) ⊆
      ({.base (.grp g)} : Set (ModifiedCayleyBiVert G)) ∪ Set.range ModifiedCayleyBiVert.top := by
    intro y hy
    rcases (modifiedCayleyBiGraph_adj_top_iff B g y).mp hy with rfl | ⟨_, b, _, _, rfl⟩
    · exact Set.mem_union_left _ (Set.mem_singleton _)
    · exact Set.mem_union_right _ ⟨b, rfl⟩
  refine (Cardinal.mk_le_mk_of_subset hsub).trans ((Cardinal.mk_union_le _ _).trans ?_)
  have h1 : #({ModifiedCayleyBiVert.base (.grp g)} : Set (ModifiedCayleyBiVert G)) ≤
      max (#G) ℵ₀ := by
    rw [Cardinal.mk_singleton]
    exact (Cardinal.natCast_le_aleph0 (n := 1)).trans (le_max_right (#G) ℵ₀)
  have h2 : #(Set.range (ModifiedCayleyBiVert.top (G := G))) ≤ max (#G) ℵ₀ :=
    Cardinal.mk_range_le.trans (le_max_left (#G) ℵ₀)
  exact Cardinal.add_le_of_le (le_max_right (#G) ℵ₀) h1 h2

/-- Closed walk of length `6` based at `.base (.grp g)` in `modifiedCayleyBiGraph B`, obtained by
mapping `modifiedCayleySixCycle g a` along `modifiedCayleyBaseEmbedding B`. -/
noncomputable def modifiedCayleyBiSixCycle (B : Submonoid G) (g : G) (a : {a : G // a ≠ 1}) :
    (modifiedCayleyBiGraph B).Walk (.base (.grp g)) (.base (.grp g)) :=
  (modifiedCayleySixCycle g a).map (modifiedCayleyBaseEmbedding B).toHom

/-- For every `g : G` and `a : {a : G // a ≠ 1}`, `modifiedCayleyBiSixCycle B g a` is a simple
cycle in `modifiedCayleyBiGraph B`. -/
theorem isCycle_modifiedCayleyBiSixCycle (B : Submonoid G) (g : G) (a : {a : G // a ≠ 1}) :
    (modifiedCayleyBiSixCycle B g a).IsCycle :=
  (isCycle_modifiedCayleySixCycle g a).map (modifiedCayleyBaseEmbedding B).injective

/-- No cycle in `modifiedCayleyBiGraph B` is based at `.base (.gadget h b w)` when `w ≠ p_b`. -/
theorem not_isCycle_modifiedCayleyBi_gadget_of_ne_leafP (B : Submonoid G) {h : G}
    {b : {a : G // a ≠ 1}} {w : DeGrootFamilyVert (#G) {x : G // x ≠ 1} b}
    (hw : w ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b)
    (c : (modifiedCayleyBiGraph B).Walk (.base (.gadget h b w)) (.base (.gadget h b w))) :
    ¬ c.IsCycle := by
  let u₀ : ModifiedCayleyBiVert G :=
    .base (.gadget h b (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b))
  let S : Set (ModifiedCayleyBiVert G) := modifiedCayleyBiGadgetSet h b \ {u₀}
  have hcut : ∀ s ∈ S, ∀ y, (modifiedCayleyBiGraph B).Adj s y → y ∈ S ∨ y = u₀ := by
    rintro _ ⟨hs, hne⟩ y hadj
    obtain ⟨v, rfl⟩ := (mem_modifiedCayleyBiGadgetSet_iff h b _).mp hs
    have hv : v ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b := fun hv ↦ hne (hv ▸ rfl)
    obtain ⟨v', _, rfl⟩ := (modifiedCayleyBiGraph_adj_gadget_of_ne_leafP_iff B hv y).mp hadj
    by_cases hy : ModifiedCayleyBiVert.base (.gadget h b v') = u₀
    · exact Or.inr hy
    · exact Or.inl ⟨⟨v', rfl⟩, hy⟩
  have hacyc : ((modifiedCayleyBiGraph B).induce (S ∪ {u₀})).IsAcyclic := by
    rw [Set.sdiff_union_of_subset
      (Set.singleton_subset_iff.mpr ((mem_modifiedCayleyBiGadgetSet_iff h b u₀).mpr ⟨_, rfl⟩))]
    exact (isAcyclic_deGrootFamilyGraph (#G) {x : G // x ≠ 1} b).embedding
      (modifiedCayleyBiGadgetIso B h b).symm.toEmbedding
  have hx : ModifiedCayleyBiVert.base (.gadget h b w) ∈ S :=
    ⟨⟨w, rfl⟩, fun (heq : ModifiedCayleyBiVert.base (.gadget h b w) = .base (.gadget h b _)) ↦ by
      cases heq; exact hw rfl⟩
  have hu₀ : u₀ ∉ S := fun hm ↦ hm.2 rfl
  exact not_isCycle_of_cut_bridge_isAcyclic hu₀ hcut hacyc hx c

end DegreesAndCycles

/-! ### 3. Base-Layer Preservation, Gadget Stability, and Top-Layer Equivariance (`2 < #G`) -/

section BimorphismStructure

variable {G : Type u} [Group G] {B : Submonoid G}

private lemma biBimorphism_gadget_ne_leafP (β : (modifiedCayleyBiGraph B).Bimorphism) (k : G)
    (c : {a : G // a ≠ 1}) {v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} c}
    (hv : v ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} c) :
    ∃ (h : G) (b : {a : G // a ≠ 1}) (w : DeGrootFamilyVert (#G) {x : G // x ≠ 1} b),
      w ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b ∧
        β (.base (.gadget k c v)) = .base (.gadget h b w) := by
  have hlt : max (#G) ℵ₀ <
      #((modifiedCayleyBiGraph B).neighborSet (β (.base (.gadget k c v)))) :=
    (lt_card_neighborSet_modifiedCayleyBi_gadget_of_ne_leafP B hv).trans_le
      (β.card_neighborSet_le (.base (.gadget k c v)))
  rcases hβ : β (.base (.gadget k c v)) with (h | ⟨h, b⟩ | ⟨h, b, w⟩) | f
  · rw [hβ] at hlt
    exact (hlt.not_ge (card_neighborSet_modifiedCayleyBi_grp_le B h)).elim
  · rw [hβ, card_neighborSet_modifiedCayleyBi_edge] at hlt
    exact (hlt.not_ge (Cardinal.natCast_le_aleph0.trans (le_max_right (#G) ℵ₀))).elim
  · by_cases hw : w = deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b
    · rw [hβ, hw, card_neighborSet_modifiedCayleyBi_gadget_leafP] at hlt
      exact (hlt.not_ge (Cardinal.natCast_le_aleph0.trans (le_max_right (#G) ℵ₀))).elim
    · exact ⟨h, b, w, hw, rfl⟩
  · rw [hβ] at hlt
    exact (hlt.not_ge (card_neighborSet_modifiedCayleyBi_top_le B f)).elim

private lemma biBimorphism_gadget_into_single_raw (β : (modifiedCayleyBiGraph B).Bimorphism)
    (k : G) (c : {a : G // a ≠ 1}) :
    ∃ (h : G) (b : {a : G // a ≠ 1}),
      ∀ v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} c,
        ∃ w : DeGrootFamilyVert (#G) {x : G // x ≠ 1} b,
          β (.base (.gadget k c v)) = .base (.gadget h b w) := by
  let p_c := deGrootFamilyLeafP (#G) {x : G // x ≠ 1} c
  let q_c := deGrootFamilyRootQ (#G) {x : G // x ≠ 1} c
  have hqc : q_c ≠ p_c := deGrootFamilyRootQ_ne_leafP (#G) {x : G // x ≠ 1} c
  obtain ⟨h, b, w₀, hw₀, hβq⟩ := biBimorphism_gadget_ne_leafP β k c hqc
  have hstep : ∀ {u₁ u₂ : {v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} c | v ≠ p_c}},
      ((deGrootFamilyGraph (#G) {x : G // x ≠ 1} c).induce {v | v ≠ p_c}).Walk u₁ u₂ →
      (∃ w₁ ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b,
        β (.base (.gadget k c u₁.1)) = .base (.gadget h b w₁)) →
      ∃ w₂ ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b,
        β (.base (.gadget k c u₂.1)) = .base (.gadget h b w₂) := by
    intro u₁ u₂ W
    induction W with
    | nil => exact id
    | @cons u₁ u' u₂ hadj _ ih =>
      rintro ⟨w₁, hw₁, hβ₁⟩
      apply ih
      have hadj_img : (modifiedCayleyBiGraph B).Adj (.base (.gadget h b w₁))
          (β (.base (.gadget k c u'.1))) := by
        rw [← hβ₁]
        exact β.map_adj (ModifiedCayleyBiAdj.base_base (ModifiedCayleyAdj.gadget_gadget k c hadj))
      obtain ⟨w', _, hβ'⟩ :=
        (modifiedCayleyBiGraph_adj_gadget_of_ne_leafP_iff B hw₁
          (β (.base (.gadget k c u'.1)))).mp hadj_img
      obtain ⟨_, _, w'', hw'', hβ''⟩ := biBimorphism_gadget_ne_leafP β k c u'.2
      cases hβ'.symm.trans hβ''
      exact ⟨w', hw'', hβ'⟩
  have hp_adj_q : (modifiedCayleyBiGraph B).Adj (.base (.gadget h b w₀))
      (β (.base (.gadget k c p_c))) := by
    rw [← hβq]
    exact β.map_adj (ModifiedCayleyBiAdj.base_base (ModifiedCayleyAdj.gadget_gadget k c
      (deGrootFamilyGraph_adj_leafP_rootQ (#G) {x : G // x ≠ 1} c).symm))
  obtain ⟨w_p, _, hβp⟩ :=
    (modifiedCayleyBiGraph_adj_gadget_of_ne_leafP_iff B hw₀
      (β (.base (.gadget k c p_c)))).mp hp_adj_q
  refine ⟨h, b, fun v ↦ ?_⟩
  by_cases hv : v = p_c
  · exact ⟨w_p, hv ▸ hβp⟩
  · obtain ⟨W⟩ := (connected_induce_compl_deGrootFamilyLeafP (#G) {x : G // x ≠ 1} c).preconnected
      ⟨q_c, hqc⟩ ⟨v, hv⟩
    obtain ⟨w, _, hw⟩ := hstep W ⟨w₀, hw₀, hβq⟩
    exact ⟨w, hw⟩

/-- When `2 < #G`, every base vertex `.base x` is adjacent to a gadget vertex whereas no `.top z`
is adjacent to any gadget vertex, so `β (.base x) ≠ .top z` for every bimorphism `β` of
`modifiedCayleyBiGraph B`. -/
theorem modifiedCayleyBiBimorphism_base_ne_top (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (x : ModifiedCayleyVert G) (z : G) :
    β (.base x) ≠ .top z := by
  intro htop
  cases x with
  | grp g =>
    obtain ⟨a, _, _⟩ := nontrivial_ne_one_of_two_lt_card hG
    let v := deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a
    have hadj : (modifiedCayleyBiGraph B).Adj (.base (.grp g))
        (.base (.gadget (g * a.1⁻¹) a v)) :=
      ModifiedCayleyBiAdj.base_base ((modifiedCayleyGraph_adj_grp_gadget g (g * a.1⁻¹) a v).mpr
        ⟨(inv_mul_cancel_right g a.1).symm, rfl⟩)
    obtain ⟨h, b, hmap⟩ := biBimorphism_gadget_into_single_raw β (g * a.1⁻¹) a
    obtain ⟨w, hw⟩ := hmap v
    have hadj' := β.map_adj hadj
    rw [htop, hw, modifiedCayleyBiGraph_adj_top_base] at hadj'
    cases hadj'
  | edge g a =>
    let v := deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a
    have hadj : (modifiedCayleyBiGraph B).Adj (.base (.edge g a)) (.base (.gadget g a v)) :=
      ModifiedCayleyBiAdj.base_base (ModifiedCayleyAdj.edge_leafP g a)
    obtain ⟨h, b, hmap⟩ := biBimorphism_gadget_into_single_raw β g a
    obtain ⟨w, hw⟩ := hmap v
    have hadj' := β.map_adj hadj
    rw [htop, hw, modifiedCayleyBiGraph_adj_top_base] at hadj'
    cases hadj'
  | gadget g a v =>
    obtain ⟨h, b, hmap⟩ := biBimorphism_gadget_into_single_raw β g a
    obtain ⟨w, hw⟩ := hmap v
    cases htop.symm.trans hw

/-- When `2 < #G`, every bimorphism `β` of `modifiedCayleyBiGraph B` maps every `.base x` into the
base layer. -/
theorem modifiedCayleyBiBimorphism_base_mem_range (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (x : ModifiedCayleyVert G) :
    ∃ y : ModifiedCayleyVert G, β (.base x) = .base y := by
  rcases h : β (.base x) with y | z
  · exact ⟨y, rfl⟩
  · exact (modifiedCayleyBiBimorphism_base_ne_top hG β x z h).elim

/-- When `2 < #G`, every bimorphism `β` of `modifiedCayleyBiGraph B` maps `.base (.grp g)` to some
`.base (.grp h)` (for an arbitrary submonoid `B : Submonoid G`). -/
theorem modifiedCayleyBiBimorphism_grp_mem_range (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (g : G) :
    ∃ h : G, β (.base (.grp g)) = .base (.grp h) := by
  obtain ⟨a, _, _⟩ := nontrivial_ne_one_of_two_lt_card hG
  have hdeg : 5 ≤ #((modifiedCayleyBiGraph B).neighborSet (β (.base (.grp g)))) :=
    (five_le_card_neighborSet_modifiedCayleyBi_grp B hG g).trans
      (β.card_neighborSet_le (.base (.grp g)))
  have hcyc := Bimorphism.mapWalk_isCycle β (isCycle_modifiedCayleyBiSixCycle B g a)
  obtain ⟨y, hβ⟩ := modifiedCayleyBiBimorphism_base_mem_range hG β (.grp g)
  rcases y with h | ⟨h, b⟩ | ⟨h, b, w⟩
  · exact ⟨h, hβ⟩
  · rw [hβ, card_neighborSet_modifiedCayleyBi_edge] at hdeg
    norm_num at hdeg
  · by_cases hw : w = deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b
    · rw [hβ, hw, card_neighborSet_modifiedCayleyBi_gadget_leafP] at hdeg
      norm_num at hdeg
    · exact (not_isCycle_modifiedCayleyBi_gadget_of_ne_leafP B hw _
        ((Walk.isCycle_copy _ hβ).mpr hcyc)).elim

/-- Self-map on `G` induced on base group vertices by a bimorphism `β` of
`modifiedCayleyBiGraph B` when `2 < #G`. -/
noncomputable def modifiedCayleyBiGroupMap (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (g : G) : G :=
  (modifiedCayleyBiBimorphism_grp_mem_range hG β g).choose

lemma modifiedCayleyBiGroupMap_def (hG : 2 < #G) (β : (modifiedCayleyBiGraph B).Bimorphism)
    (g : G) :
    modifiedCayleyBiGroupMap hG β g =
      (modifiedCayleyBiBimorphism_grp_mem_range hG β g).choose := rfl

@[simp, grind =] theorem modifiedCayleyBiBimorphism_grp (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (g : G) :
    β (.base (.grp g)) = .base (.grp (modifiedCayleyBiGroupMap hG β g)) :=
  (modifiedCayleyBiBimorphism_grp_mem_range hG β g).choose_spec

/-- `modifiedCayleyBiGroupMap hG β` is injective. -/
theorem modifiedCayleyBiGroupMap_injective (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) :
    Function.Injective (modifiedCayleyBiGroupMap hG β) := fun g₁ g₂ h ↦ by
  have hβ : β (.base (.grp g₁)) = β (.base (.grp g₂)) := by
    rw [modifiedCayleyBiBimorphism_grp hG, modifiedCayleyBiBimorphism_grp hG, h]
  cases β.injective hβ; rfl

private lemma biBimorphism_gadget_into_single (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (k : G) (c : {a : G // a ≠ 1}) :
    ∃ (h : G) (b : {a : G // a ≠ 1}),
      (∀ v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} c,
        ∃ w : DeGrootFamilyVert (#G) {x : G // x ≠ 1} b,
          β (.base (.gadget k c v)) = .base (.gadget h b w)) ∧
      β (.base (.gadget k c (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} c))) =
        .base (.gadget h b (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b)) := by
  obtain ⟨h, b, hmap⟩ := biBimorphism_gadget_into_single_raw β k c
  let p_c := deGrootFamilyLeafP (#G) {x : G // x ≠ 1} c
  obtain ⟨w_p, hβp⟩ := hmap p_c
  have hp_adj_grp : (modifiedCayleyBiGraph B).Adj (.base (.gadget h b w_p))
      (.base (.grp (modifiedCayleyBiGroupMap hG β (k * c.1)))) := by
    rw [← hβp, ← modifiedCayleyBiBimorphism_grp hG β (k * c.1)]
    exact β.map_adj (ModifiedCayleyBiAdj.base_base (ModifiedCayleyAdj.leafP_grp k c))
  rw [modifiedCayleyBiGraph_adj_base_base, modifiedCayleyGraph_adj_gadget_grp] at hp_adj_grp
  exact ⟨h, b, hmap, hp_adj_grp.2 ▸ hβp⟩

private lemma biBimorphism_gadget_preimage_ne_leafP (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (h : G) (b : {a : G // a ≠ 1})
    {w : DeGrootFamilyVert (#G) {x : G // x ≠ 1} b}
    (hw : w ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b) :
    ∃ (k : G) (c : {a : G // a ≠ 1}) (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} c),
      v ≠ deGrootFamilyLeafP (#G) {x : G // x ≠ 1} c ∧
        β (.base (.gadget k c v)) = .base (.gadget h b w) := by
  let y := β.toEquiv.symm (.base (.gadget h b w))
  have hy : β y = .base (.gadget h b w) := β.apply_symm_apply _
  have hno_grp : ∀ g₀ : G, ¬ (modifiedCayleyBiGraph B).Adj y (.base (.grp g₀)) := fun g₀ hadj ↦ by
    have h' : (modifiedCayleyBiGraph B).Adj (.base (.gadget h b w))
        (.base (.grp (modifiedCayleyBiGroupMap hG β g₀))) := by
      rw [← hy, ← modifiedCayleyBiBimorphism_grp hG β g₀]
      exact β.map_adj hadj
    rw [modifiedCayleyBiGraph_adj_base_base, modifiedCayleyGraph_adj_gadget_grp] at h'
    exact hw h'.2
  rcases hsymm : y with (k | ⟨k, c⟩ | ⟨k, c, v⟩) | f
  · rw [hsymm, modifiedCayleyBiBimorphism_grp hG] at hy
    cases hy
  · exact (hno_grp k (hsymm ▸ ModifiedCayleyBiAdj.base_base (ModifiedCayleyAdj.edge_grp k c))).elim
  · refine ⟨k, c, v, fun hv ↦ hno_grp (k * c.1)
      (hsymm ▸ hv ▸ ModifiedCayleyBiAdj.base_base (ModifiedCayleyAdj.leafP_grp k c)), hsymm ▸ hy⟩
  · exact (hno_grp f (hsymm ▸ ModifiedCayleyBiAdj.top_base f)).elim

private lemma biBimorphism_gadget_and_edge_aux (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (g : G) (a : {a : G // a ≠ 1}) :
    (∀ v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a,
      β (.base (.gadget g a v)) = .base (.gadget (modifiedCayleyBiGroupMap hG β g) a v)) ∧
      β (.base (.edge g a)) = .base (.edge (modifiedCayleyBiGroupMap hG β g) a) := by
  obtain ⟨h, b, hmap, hleaf⟩ := biBimorphism_gadget_into_single hG β g a
  let f : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a →
      DeGrootFamilyVert (#G) {x : G // x ≠ 1} b := fun v ↦ (hmap v).choose
  have hf_spec : ∀ v, β (.base (.gadget g a v)) = .base (.gadget h b (f v)) :=
    fun v ↦ (hmap v).choose_spec
  have hf_inj : Function.Injective f := fun v₁ v₂ heq ↦ by
    have hβ : β (.base (.gadget g a v₁)) = β (.base (.gadget g a v₂)) := by
      rw [hf_spec, hf_spec, heq]
    cases β.injective hβ; rfl
  have hf_surj : Function.Surjective f := fun w ↦ by
    by_cases hw : w = deGrootFamilyLeafP (#G) {x : G // x ≠ 1} b
    · refine ⟨deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a, ?_⟩
      cases (hf_spec _).symm.trans (hw ▸ hleaf); rfl
    · obtain ⟨k', c', v', _, hβ'⟩ := biBimorphism_gadget_preimage_ne_leafP hG β h b hw
      obtain ⟨h', b', hmap', hleaf'⟩ := biBimorphism_gadget_into_single hG β k' c'
      obtain ⟨w', hw'⟩ := hmap' v'
      cases hβ'.symm.trans hw'
      cases β.injective (hleaf'.trans hleaf.symm)
      exact ⟨v', by cases (hf_spec v').symm.trans hβ'; rfl⟩
  let α : (deGrootFamilyGraph (#G) {x : G // x ≠ 1} a).BiHom
      (deGrootFamilyGraph (#G) {x : G // x ≠ 1} b) :=
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      map_adj' := fun {v₁ v₂} hadj ↦ by
        have hadj' : (modifiedCayleyBiGraph B).Adj (.base (.gadget h b (f v₁)))
            (.base (.gadget h b (f v₂))) := by
          rw [← hf_spec, ← hf_spec]
          exact β.map_adj (ModifiedCayleyBiAdj.base_base (ModifiedCayleyAdj.gadget_gadget g a hadj))
        exact (modifiedCayleyGraph_adj_gadget_gadget_same h b (f v₁) (f v₂)).mp
          ((modifiedCayleyBiGraph_adj_base_base B _ _).mp hadj') }
  have hab : a = b := eq_of_biHom_deGrootFamilyGraph α
  subst hab
  have hf_id : ∀ v, β (.base (.gadget g a v)) = .base (.gadget h a v) := fun v ↦
    (hf_spec v).trans (congrArg (fun u ↦ ModifiedCayleyBiVert.base (.gadget h a u))
      (biHom_deGrootFamilyGraph_self_apply α v))
  obtain ⟨e', he'⟩ := modifiedCayleyBiBimorphism_base_mem_range hG β (.edge g a)
  have hedge_grp : (modifiedCayleyGraph G).Adj e' (.grp (modifiedCayleyBiGroupMap hG β g)) := by
    have hadj := β.map_adj (ModifiedCayleyBiAdj.base_base (ModifiedCayleyAdj.edge_grp g a))
    rwa [he', modifiedCayleyBiBimorphism_grp hG β g, modifiedCayleyBiGraph_adj_base_base] at hadj
  have hedge_leaf : (modifiedCayleyGraph G).Adj
      (.gadget h a (deGrootFamilyLeafP (#G) {x : G // x ≠ 1} a)) e' := by
    have hadj := β.map_adj (ModifiedCayleyBiAdj.base_base (ModifiedCayleyAdj.leafP_edge g a))
    rwa [hf_id _, he', modifiedCayleyBiGraph_adj_base_base] at hadj
  rcases (modifiedCayleyGraph_adj_gadget_leafP_iff h a e').mp hedge_leaf with hedge | hgrp | hroot
  · rw [hedge, modifiedCayleyGraph_adj_edge_grp] at hedge_grp
    subst hedge_grp
    exact ⟨hf_id, he'.trans (congrArg ModifiedCayleyBiVert.base hedge)⟩
  · rw [hgrp] at hedge_grp
    exact (modifiedCayleyGraph_adj_grp_grp _ _ hedge_grp).elim
  · rw [hroot, modifiedCayleyGraph_adj_gadget_grp] at hedge_grp
    exact (deGrootFamilyRootQ_ne_leafP (#G) {x : G // x ≠ 1} a hedge_grp.2).elim

/-- When `2 < #G`, every bimorphism `β` of `modifiedCayleyBiGraph B` acts on `.base (.gadget g a v)`
via `modifiedCayleyBiGroupMap hG β` on the group coordinate `g` while fixing `a` and `v`. -/
@[simp, grind =] theorem modifiedCayleyBiBimorphism_gadget (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (g : G) (a : {a : G // a ≠ 1})
    (v : DeGrootFamilyVert (#G) {x : G // x ≠ 1} a) :
    β (.base (.gadget g a v)) = .base (.gadget (modifiedCayleyBiGroupMap hG β g) a v) :=
  (biBimorphism_gadget_and_edge_aux hG β g a).1 v

/-- When `2 < #G`, every bimorphism `β` of `modifiedCayleyBiGraph B` maps the gadget set `(g, R_a)`
onto `(gβ, R_a)`. -/
theorem modifiedCayleyBiBimorphism_image_gadgetSet (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (g : G) (a : {a : G // a ≠ 1}) :
    β '' modifiedCayleyBiGadgetSet g a =
      modifiedCayleyBiGadgetSet (modifiedCayleyBiGroupMap hG β g) a := by
  ext y
  simp only [Set.mem_image, mem_modifiedCayleyBiGadgetSet_iff]
  exact ⟨fun ⟨_, ⟨v, h₁⟩, h₂⟩ ↦
      ⟨v, h₂.symm.trans (h₁ ▸ modifiedCayleyBiBimorphism_gadget hG β g a v)⟩,
    fun ⟨v, hv⟩ ↦ ⟨.base (.gadget g a v), ⟨v, rfl⟩,
      (modifiedCayleyBiBimorphism_gadget hG β g a v).trans hv.symm⟩⟩

/-- When `2 < #G`, every bimorphism `β` of `modifiedCayleyBiGraph B` maps the gadget family `R(g)`
onto `R(gβ)`. -/
theorem modifiedCayleyBiBimorphism_image_gadgetFamily (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (g : G) :
    Set.image β '' modifiedCayleyBiGadgetFamily g =
      modifiedCayleyBiGadgetFamily (modifiedCayleyBiGroupMap hG β g) := by
  ext S
  simp only [Set.mem_image, mem_modifiedCayleyBiGadgetFamily_iff]
  exact ⟨fun ⟨_, ⟨a, h₁⟩, h₂⟩ ↦
      ⟨a, (modifiedCayleyBiBimorphism_image_gadgetSet hG β g a).symm.trans (h₁ ▸ h₂)⟩,
    fun ⟨a, ha⟩ ↦ ⟨modifiedCayleyBiGadgetSet g a, ⟨a, rfl⟩,
      (modifiedCayleyBiBimorphism_image_gadgetSet hG β g a).trans ha⟩⟩

/-- When `2 < #G`, every bimorphism `β` of `modifiedCayleyBiGraph B` maps `.base (.edge g a)` to
`.base (.edge (gβ) a)`. -/
@[simp, grind =] theorem modifiedCayleyBiBimorphism_edge (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (g : G) (a : {a : G // a ≠ 1}) :
    β (.base (.edge g a)) = .base (.edge (modifiedCayleyBiGroupMap hG β g) a) :=
  (biBimorphism_gadget_and_edge_aux hG β g a).2

/-- When `2 < #G`, `(g * a)β = (gβ) * a` for all `g ∈ G` and `a ∈ G \ {1}`. -/
theorem modifiedCayleyBiGroupMap_mul (hG : 2 < #G) (β : (modifiedCayleyBiGraph B).Bimorphism)
    (g : G) (a : {a : G // a ≠ 1}) :
    modifiedCayleyBiGroupMap hG β (g * a.1) = modifiedCayleyBiGroupMap hG β g * a.1 := by
  have hadj := β.map_adj (ModifiedCayleyBiAdj.base_base (ModifiedCayleyAdj.leafP_grp g a))
  rw [modifiedCayleyBiBimorphism_gadget hG, modifiedCayleyBiBimorphism_grp hG,
    modifiedCayleyBiGraph_adj_base_base, modifiedCayleyGraph_adj_gadget_grp] at hadj
  exact hadj.1

/-- Vertex-level form of `modifiedCayleyBiGroupMap_mul` on `.base (.grp (g * a.1))`. -/
theorem modifiedCayleyBiBimorphism_grp_mul (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (g : G) (a : {a : G // a ≠ 1}) :
    β (.base (.grp (g * a.1))) = .base (.grp (modifiedCayleyBiGroupMap hG β g * a.1)) := by
  rw [modifiedCayleyBiBimorphism_grp hG, modifiedCayleyBiGroupMap_mul hG]

/-- When `2 < #G`, `modifiedCayleyBiGroupMap hG β` acts as left multiplication by its value at
`1`. -/
theorem modifiedCayleyBiGroupMap_eq_mul (hG : 2 < #G) (β : (modifiedCayleyBiGraph B).Bimorphism)
    (x : G) :
    modifiedCayleyBiGroupMap hG β x = modifiedCayleyBiGroupMap hG β 1 * x := by
  by_cases hx : x = 1
  · subst hx; rw [mul_one]
  · simpa only [one_mul] using modifiedCayleyBiGroupMap_mul hG β 1 ⟨x, hx⟩

/-- When `2 < #G`, every bimorphism `β` of `modifiedCayleyBiGraph B` acts on `.base x` as
`modifiedCayleyLeftMulIso (modifiedCayleyBiGroupMap hG β 1)`. -/
theorem modifiedCayleyBiBimorphism_base_eq_leftMulIso (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (x : ModifiedCayleyVert G) :
    β (.base x) = .base (modifiedCayleyLeftMulIso (modifiedCayleyBiGroupMap hG β 1) x) := by
  cases x with
  | grp g => simp [modifiedCayleyBiBimorphism_grp hG, modifiedCayleyBiGroupMap_eq_mul hG β g]
  | edge g a => simp [modifiedCayleyBiBimorphism_edge hG, modifiedCayleyBiGroupMap_eq_mul hG β g]
  | gadget g a v =>
    simp [modifiedCayleyBiBimorphism_gadget hG, modifiedCayleyBiGroupMap_eq_mul hG β g]

/-- When `2 < #G`, every bimorphism `β` of `modifiedCayleyBiGraph B` maps `.top y` to
`.top (modifiedCayleyBiGroupMap hG β y)` (for an arbitrary submonoid `B : Submonoid G`). -/
@[simp, grind =] theorem modifiedCayleyBiBimorphism_top (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (y : G) :
    β (.top y) = .top (modifiedCayleyBiGroupMap hG β y) := by
  rcases htop : β (.top y) with z | z
  · let m := modifiedCayleyBiGroupMap hG β 1
    let x := (modifiedCayleyLeftMulIso m).symm z
    have hx : β (.base x) = .base z := by
      rw [modifiedCayleyBiBimorphism_base_eq_leftMulIso hG β x, RelIso.apply_symm_apply]
    cases β.injective (hx.trans htop.symm)
  · have hadj := β.map_adj (ModifiedCayleyBiAdj.top_base y)
    rw [htop, modifiedCayleyBiBimorphism_grp hG β y, modifiedCayleyBiGraph_adj_top_base] at hadj
    injection hadj with hz
    rw [← hz]

/-- Induced base-layer bimorphism `(modifiedCayleyGraph G).Bimorphism` restricted from a bimorphism
`β` of `modifiedCayleyBiGraph B` when `2 < #G`. -/
noncomputable def modifiedCayleyBiRestrictBase (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) :
    (modifiedCayleyGraph G).Bimorphism :=
  modifiedCayleyLeftMulBimorphismHom (modifiedCayleyBiGroupMap hG β 1)

lemma modifiedCayleyBiRestrictBase_def (hG : 2 < #G) (β : (modifiedCayleyBiGraph B).Bimorphism) :
    modifiedCayleyBiRestrictBase hG β =
      modifiedCayleyLeftMulBimorphismHom (modifiedCayleyBiGroupMap hG β 1) := rfl

@[simp, grind =] theorem base_modifiedCayleyBiRestrictBase_apply (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (x : ModifiedCayleyVert G) :
    ModifiedCayleyBiVert.base (modifiedCayleyBiRestrictBase hG β x) = β (.base x) := by
  rw [modifiedCayleyBiBimorphism_base_eq_leftMulIso hG β x, modifiedCayleyBiRestrictBase_def,
    modifiedCayleyLeftMulBimorphismHom_apply]

end BimorphismStructure

/-! ### 4. Left-Multiplication Action, Classification, Automorphisms, and Sharpness -/

section LeftMulAndClassification

section GeneralSubmonoid

variable {G : Type u} [Group G]

/-- Vertex map on `ModifiedCayleyBiVert G` acting by left multiplication `g ↦ m * g` on both
layers. -/
def modifiedCayleyBiLeftMulMap (m : G) : ModifiedCayleyBiVert G → ModifiedCayleyBiVert G
  | .base x => .base (modifiedCayleyLeftMulIso m x)
  | .top g => .top (m * g)

@[simp, grind =] lemma modifiedCayleyBiLeftMulMap_base (m : G) (x : ModifiedCayleyVert G) :
    modifiedCayleyBiLeftMulMap m (.base x) = .base (modifiedCayleyLeftMulIso m x) := rfl
@[simp, grind =] lemma modifiedCayleyBiLeftMulMap_top (m g : G) :
    modifiedCayleyBiLeftMulMap m (.top g) = .top (m * g) := rfl

private lemma modifiedCayleyBiLeftMulMap_mul (m₁ m₂ : G) (u : ModifiedCayleyBiVert G) :
    modifiedCayleyBiLeftMulMap m₁ (modifiedCayleyBiLeftMulMap m₂ u) =
      modifiedCayleyBiLeftMulMap (m₁ * m₂) u := by
  cases u with
  | base x =>
    simp only [modifiedCayleyBiLeftMulMap_base, modifiedCayleyLeftMulIso_mul]
    rfl
  | top g => simp [mul_assoc]

private lemma modifiedCayleyBiLeftMulMap_one (u : ModifiedCayleyBiVert G) :
    modifiedCayleyBiLeftMulMap (1 : G) u = u := by
  cases u with
  | base x =>
    simp only [modifiedCayleyBiLeftMulMap_base, modifiedCayleyLeftMulIso_one]
    rfl
  | top g => simp

/-- Permutation of `ModifiedCayleyBiVert G` acting on `.base x` by `modifiedCayleyLeftMulIso m x`
and on `.top g` by `.top (m * g)`. -/
def modifiedCayleyBiLeftMulEquiv (m : G) : ModifiedCayleyBiVert G ≃ ModifiedCayleyBiVert G where
  toFun := modifiedCayleyBiLeftMulMap m
  invFun := modifiedCayleyBiLeftMulMap m⁻¹
  left_inv u := by
    rw [modifiedCayleyBiLeftMulMap_mul, inv_mul_cancel, modifiedCayleyBiLeftMulMap_one]
  right_inv u := by
    rw [modifiedCayleyBiLeftMulMap_mul, mul_inv_cancel, modifiedCayleyBiLeftMulMap_one]

lemma modifiedCayleyBiLeftMulEquiv_def (m : G) (u : ModifiedCayleyBiVert G) :
    modifiedCayleyBiLeftMulEquiv m u = modifiedCayleyBiLeftMulMap m u := rfl
@[simp, grind =] lemma modifiedCayleyBiLeftMulEquiv_base (m : G) (x : ModifiedCayleyVert G) :
    modifiedCayleyBiLeftMulEquiv m (.base x) = .base (modifiedCayleyLeftMulIso m x) := rfl
@[simp, grind =] lemma modifiedCayleyBiLeftMulEquiv_top (m g : G) :
    modifiedCayleyBiLeftMulEquiv m (.top g) = .top (m * g) := rfl
@[simp, grind =] lemma modifiedCayleyBiLeftMulEquiv_symm (m : G) :
    (modifiedCayleyBiLeftMulEquiv m).symm = modifiedCayleyBiLeftMulEquiv m⁻¹ := by ext u; rfl
@[simp, grind =] theorem modifiedCayleyBiLeftMulEquiv_one :
    modifiedCayleyBiLeftMulEquiv (1 : G) = Equiv.refl _ := by
  ext u; exact modifiedCayleyBiLeftMulMap_one u
@[simp, grind =] theorem modifiedCayleyBiLeftMulEquiv_mul_apply (m₁ m₂ : G)
    (u : ModifiedCayleyBiVert G) :
    modifiedCayleyBiLeftMulEquiv (m₁ * m₂) u =
      modifiedCayleyBiLeftMulEquiv m₁ (modifiedCayleyBiLeftMulEquiv m₂ u) :=
  (modifiedCayleyBiLeftMulMap_mul m₁ m₂ u).symm

/-- For every submonoid `B : Submonoid G` and `m ∈ B`, `modifiedCayleyBiLeftMulEquiv m` preserves
adjacency in `modifiedCayleyBiGraph B`. -/
theorem modifiedCayleyBiLeftMul_preserve_adj_of_mem {B : Submonoid G} {m : G} (hm : m ∈ B) :
    ∀ ⦃u v : ModifiedCayleyBiVert G⦄, (modifiedCayleyBiGraph B).Adj u v →
      (modifiedCayleyBiGraph B).Adj (modifiedCayleyBiLeftMulEquiv m u)
        (modifiedCayleyBiLeftMulEquiv m v) := by
  intro u v h
  cases h with
  | base_base hadj =>
    exact ModifiedCayleyBiAdj.base_base ((modifiedCayleyLeftMulIso m).map_adj_iff.mpr hadj)
  | base_top g => exact ModifiedCayleyBiAdj.base_top (m * g)
  | top_base g => exact ModifiedCayleyBiAdj.top_base (m * g)
  | top_top ha hb hab =>
    exact ModifiedCayleyBiAdj.top_top (B.mul_mem hm ha) (B.mul_mem hm hb)
      (fun heq ↦ hab (mul_left_cancel heq))

/-- When `[Nontrivial B]`, `modifiedCayleyBiLeftMulEquiv m` preserves adjacency in
`modifiedCayleyBiGraph B` if and only if `m ∈ B`. -/
theorem modifiedCayleyBiLeftMul_preserve_adj_iff (B : Submonoid G) [Nontrivial B] (m : G) :
    (∀ ⦃u v : ModifiedCayleyBiVert G⦄, (modifiedCayleyBiGraph B).Adj u v →
      (modifiedCayleyBiGraph B).Adj (modifiedCayleyBiLeftMulEquiv m u)
        (modifiedCayleyBiLeftMulEquiv m v)) ↔ m ∈ B := by
  refine ⟨fun hpres ↦ ?_, modifiedCayleyBiLeftMul_preserve_adj_of_mem⟩
  obtain ⟨y, hy1⟩ := exists_ne (1 : B)
  have hy_ne : (1 : G) ≠ y.1 := fun h ↦ hy1 (Subtype.ext h.symm)
  have hadj : (modifiedCayleyBiGraph B).Adj (.top 1) (.top y.1) :=
    ModifiedCayleyBiAdj.top_top B.one_mem y.2 hy_ne
  have hadj' := hpres hadj
  rw [modifiedCayleyBiLeftMulEquiv_top, modifiedCayleyBiLeftMulEquiv_top, mul_one,
    modifiedCayleyBiGraph_adj_top_top] at hadj'
  exact hadj'.1

/-- Monoid homomorphism `B →* (modifiedCayleyBiGraph B).Bimorphism` acting by left
multiplication. -/
def modifiedCayleyBiLeftMulHom (B : Submonoid G) :
    B →* (modifiedCayleyBiGraph B).Bimorphism where
  toFun b := ⟨⟨modifiedCayleyBiLeftMulEquiv b.1,
    fun h ↦ modifiedCayleyBiLeftMul_preserve_adj_of_mem b.2 h⟩⟩
  map_one' := by ext u; exact modifiedCayleyBiLeftMulMap_one u
  map_mul' b₁ b₂ := by ext u; exact (modifiedCayleyBiLeftMulMap_mul b₁.1 b₂.1 u).symm

lemma modifiedCayleyBiLeftMulHom_def (B : Submonoid G) (b : B) (u : ModifiedCayleyBiVert G) :
    modifiedCayleyBiLeftMulHom B b u = modifiedCayleyBiLeftMulEquiv b.1 u := rfl
@[simp, grind =] lemma modifiedCayleyBiLeftMulHom_apply (B : Submonoid G) (b : B)
    (u : ModifiedCayleyBiVert G) :
    modifiedCayleyBiLeftMulHom B b u = modifiedCayleyBiLeftMulEquiv b.1 u := rfl

/-- `modifiedCayleyBiLeftMulHom B` is injective for every group `G` and submonoid `B`. -/
theorem modifiedCayleyBiLeftMulHom_injective (B : Submonoid G) :
    Function.Injective (modifiedCayleyBiLeftMulHom B) := fun b₁ b₂ h ↦ by
  have htop := DFunLike.congr_fun h (.top 1)
  simp only [modifiedCayleyBiLeftMulHom_apply, modifiedCayleyBiLeftMulEquiv_top, mul_one,
    ModifiedCayleyBiVert.top.injEq] at htop
  exact Subtype.ext htop

@[simp, grind =] theorem modifiedCayleyBiGroupMap_leftMulHom {B : Submonoid G} (hG : 2 < #G)
    (b : B) (g : G) :
    modifiedCayleyBiGroupMap hG (modifiedCayleyBiLeftMulHom B b) g = b.1 * g := by
  have h : (modifiedCayleyBiLeftMulHom B b) (.base (.grp g)) = .base (.grp (b.1 * g)) := rfl
  rw [modifiedCayleyBiBimorphism_grp hG] at h
  injection h with h'
  injection h'

/-- When `2 < #G`, every bimorphism `β` of `modifiedCayleyBiGraph B` agrees pointwise with
`modifiedCayleyBiLeftMulEquiv (modifiedCayleyBiGroupMap hG β 1)` (for an arbitrary submonoid
`B : Submonoid G`). -/
theorem modifiedCayleyBiBimorphism_eq_leftMulEquiv {B : Submonoid G} (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph B).Bimorphism) (u : ModifiedCayleyBiVert G) :
    β u = modifiedCayleyBiLeftMulEquiv (modifiedCayleyBiGroupMap hG β 1) u := by
  cases u with
  | base x => exact modifiedCayleyBiBimorphism_base_eq_leftMulIso hG β x
  | top y =>
    rw [modifiedCayleyBiBimorphism_top hG, modifiedCayleyBiGroupMap_eq_mul hG β y,
      modifiedCayleyBiLeftMulEquiv_top]

end GeneralSubmonoid

section NontrivialSubmonoid

variable {G : Type u} [Group G] {B : Submonoid G}

/-- When `2 < #G` and `[Nontrivial B]`, the left multiplier `modifiedCayleyBiGroupMap hG β 1` of
every bimorphism `β` of `modifiedCayleyBiGraph B` belongs to `B`. -/
theorem modifiedCayleyBiGroupMap_one_mem (hG : 2 < #G) [Nontrivial B]
    (β : (modifiedCayleyBiGraph B).Bimorphism) :
    modifiedCayleyBiGroupMap hG β 1 ∈ B := by
  rw [← modifiedCayleyBiLeftMul_preserve_adj_iff B]
  intro u v hadj
  rw [← modifiedCayleyBiBimorphism_eq_leftMulEquiv hG β u,
    ← modifiedCayleyBiBimorphism_eq_leftMulEquiv hG β v]
  exact β.map_adj hadj

/-- When `2 < #G` and `[Nontrivial B]`, every bimorphism `β` of `modifiedCayleyBiGraph B` equals
left multiplication by `⟨modifiedCayleyBiGroupMap hG β 1, _⟩`. -/
theorem eq_modifiedCayleyBiLeftMulHom (hG : 2 < #G) [Nontrivial B]
    (β : (modifiedCayleyBiGraph B).Bimorphism) :
    β = modifiedCayleyBiLeftMulHom B
      ⟨modifiedCayleyBiGroupMap hG β 1, modifiedCayleyBiGroupMap_one_mem hG β⟩ := by
  ext u
  exact modifiedCayleyBiBimorphism_eq_leftMulEquiv hG β u

/-- When `2 < #G` and `[Nontrivial B]`, for any `g, h : G` (in particular for `g, h ∈ B`), there
exists a unique bimorphism `β` of `modifiedCayleyBiGraph B` sending `.base (.grp g)` to
`.base (.grp h)` if and only if `h * g⁻¹ ∈ B`. -/
theorem existsUnique_modifiedCayleyBiBimorphism_grp_eq_iff (hG : 2 < #G) [Nontrivial B]
    (g h : G) :
    (∃! β : (modifiedCayleyBiGraph B).Bimorphism,
      β (.base (.grp g)) = .base (.grp h)) ↔ h * g⁻¹ ∈ B := by
  constructor
  · rintro ⟨β, hβ, _⟩
    rw [modifiedCayleyBiBimorphism_grp hG β g] at hβ
    injection hβ with hβ'
    injection hβ' with hmap
    rw [modifiedCayleyBiGroupMap_eq_mul hG β g] at hmap
    rw [← eq_mul_inv_of_mul_eq hmap]
    exact modifiedCayleyBiGroupMap_one_mem hG β
  · intro hm
    refine ⟨modifiedCayleyBiLeftMulHom B ⟨h * g⁻¹, hm⟩, by simp, fun β hβ ↦ ?_⟩
    dsimp only at hβ
    rw [modifiedCayleyBiBimorphism_grp hG β g] at hβ
    injection hβ with hβ'
    injection hβ' with hmap
    rw [modifiedCayleyBiGroupMap_eq_mul hG β g] at hmap
    have hm_eq : modifiedCayleyBiGroupMap hG β 1 = h * g⁻¹ := eq_mul_inv_of_mul_eq hmap
    rw [eq_modifiedCayleyBiLeftMulHom hG β]
    congr 1
    exact Subtype.ext hm_eq

/-- When `2 < #G` and `[Nontrivial B]`, `modifiedCayleyBiLeftMulHom B` is bijective. -/
theorem bijective_modifiedCayleyBiLeftMulHom (hG : 2 < #G) [Nontrivial B] :
    Function.Bijective (modifiedCayleyBiLeftMulHom B) :=
  ⟨modifiedCayleyBiLeftMulHom_injective B, fun β ↦
    ⟨⟨modifiedCayleyBiGroupMap hG β 1, modifiedCayleyBiGroupMap_one_mem hG β⟩,
      (eq_modifiedCayleyBiLeftMulHom hG β).symm⟩⟩

/-- Monoid isomorphism `(modifiedCayleyBiGraph B).Bimorphism ≃* B` for any nontrivial submonoid
`B : Submonoid G` of a group `G` with `2 < #G`. -/
noncomputable def modifiedCayleyBiBimorphismMulEquiv (hG : 2 < #G) [Nontrivial B] :
    (modifiedCayleyBiGraph B).Bimorphism ≃* B where
  toFun β := ⟨modifiedCayleyBiGroupMap hG β 1, modifiedCayleyBiGroupMap_one_mem hG β⟩
  invFun := modifiedCayleyBiLeftMulHom B
  left_inv β := (eq_modifiedCayleyBiLeftMulHom hG β).symm
  right_inv b := Subtype.ext (by simp [modifiedCayleyBiGroupMap_leftMulHom hG])
  map_mul' β₁ β₂ := Subtype.ext <| by
    have h : (β₁ * β₂) (.base (.grp 1)) = β₁ (β₂ (.base (.grp 1))) := rfl
    rw [modifiedCayleyBiBimorphism_grp hG (β₁ * β₂) 1,
      modifiedCayleyBiBimorphism_grp hG β₂ 1,
      modifiedCayleyBiBimorphism_grp hG β₁,
      modifiedCayleyBiGroupMap_eq_mul hG β₁] at h
    injection h with h'
    injection h'

lemma modifiedCayleyBiBimorphismMulEquiv_def (hG : 2 < #G) [Nontrivial B]
    (β : (modifiedCayleyBiGraph B).Bimorphism) :
    modifiedCayleyBiBimorphismMulEquiv hG β =
      ⟨modifiedCayleyBiGroupMap hG β 1, modifiedCayleyBiGroupMap_one_mem hG β⟩ := rfl
@[simp, grind =] lemma modifiedCayleyBiBimorphismMulEquiv_apply (hG : 2 < #G) [Nontrivial B]
    (β : (modifiedCayleyBiGraph B).Bimorphism) :
    modifiedCayleyBiBimorphismMulEquiv hG β =
      ⟨modifiedCayleyBiGroupMap hG β 1, modifiedCayleyBiGroupMap_one_mem hG β⟩ := rfl
@[simp, grind =] lemma modifiedCayleyBiBimorphismMulEquiv_symm_apply (hG : 2 < #G) [Nontrivial B]
    (b : B) :
    (modifiedCayleyBiBimorphismMulEquiv hG).symm b = modifiedCayleyBiLeftMulHom B b := rfl

/-- Monoid isomorphism `(modifiedCayleyBiGraph (MonoidHom.mrange f)).Bimorphism ≃* M` for any
injective monoid homomorphism `f : M →* G` from a nontrivial monoid `M` into a group `G` with
`2 < #G`. -/
noncomputable def modifiedCayleyBiBimorphismMulEquivOfInjective {M : Type*} [Monoid M]
    [Nontrivial M] {f : M →* G} (hG : 2 < #G) (hf : Function.Injective f) :
    (modifiedCayleyBiGraph (MonoidHom.mrange f)).Bimorphism ≃* M :=
  let hinj : Function.Injective (MonoidHom.mrangeRestrict f) :=
    fun _ _ h ↦ hf (congrArg Subtype.val h)
  let _ : Nontrivial (MonoidHom.mrange f) := hinj.nontrivial
  (modifiedCayleyBiBimorphismMulEquiv (B := MonoidHom.mrange f) hG).trans
    (MulEquiv.ofBijective (MonoidHom.mrangeRestrict f)
      ⟨hinj, MonoidHom.mrangeRestrict_surjective f⟩).symm

@[simp, grind =] theorem modifiedCayleyBiBimorphismMulEquivOfInjective_symm_apply {M : Type*}
    [Monoid M] [Nontrivial M] {f : M →* G} (hG : 2 < #G) (hf : Function.Injective f) (m : M) :
    (modifiedCayleyBiBimorphismMulEquivOfInjective hG hf).symm m =
      modifiedCayleyBiLeftMulHom (MonoidHom.mrange f) (MonoidHom.mrangeRestrict f m) := rfl

@[simp, grind =] theorem map_modifiedCayleyBiBimorphismMulEquivOfInjective_apply {M : Type*}
    [Monoid M] [Nontrivial M] {f : M →* G} (hG : 2 < #G) (hf : Function.Injective f)
    (β : (modifiedCayleyBiGraph (MonoidHom.mrange f)).Bimorphism) :
    f (modifiedCayleyBiBimorphismMulEquivOfInjective hG hf β) =
      modifiedCayleyBiGroupMap hG β 1 := by
  let e := modifiedCayleyBiBimorphismMulEquivOfInjective hG hf
  have hsymm : e.symm (e β) = β := e.symm_apply_apply β
  have h1 := DFunLike.congr_fun hsymm (.base (.grp 1))
  rw [modifiedCayleyBiBimorphismMulEquivOfInjective_symm_apply, modifiedCayleyBiLeftMulHom_apply,
    modifiedCayleyBiLeftMulEquiv_base, modifiedCayleyLeftMulIso_grp, mul_one,
    modifiedCayleyBiBimorphism_grp hG β 1] at h1
  injection h1 with h2
  injection h2

/-- Group isomorphism `(modifiedCayleyBiGraph B ≃g modifiedCayleyBiGraph B) ≃* Bˣ` between the
automorphism group of `modifiedCayleyBiGraph B` and the unit group `Bˣ` when `2 < #G` and
`[Nontrivial B]`. -/
noncomputable def modifiedCayleyBiAutMulEquivUnits (hG : 2 < #G) [Nontrivial B] :
    (modifiedCayleyBiGraph B ≃g modifiedCayleyBiGraph B) ≃* Bˣ :=
  (Bimorphism.unitsMulEquivAut (modifiedCayleyBiGraph B)).symm.trans
    (Units.mapEquiv (modifiedCayleyBiBimorphismMulEquiv (B := B) hG))

lemma modifiedCayleyBiAutMulEquivUnits_def (hG : 2 < #G) [Nontrivial B] :
    modifiedCayleyBiAutMulEquivUnits (B := B) hG =
      (Bimorphism.unitsMulEquivAut (modifiedCayleyBiGraph B)).symm.trans
        (Units.mapEquiv (modifiedCayleyBiBimorphismMulEquiv (B := B) hG)) := rfl

@[simp, grind =] lemma coe_modifiedCayleyBiAutMulEquivUnits_apply (hG : 2 < #G) [Nontrivial B]
    (φ : modifiedCayleyBiGraph B ≃g modifiedCayleyBiGraph B) :
    ((modifiedCayleyBiAutMulEquivUnits hG φ : Bˣ) : B) =
      ⟨modifiedCayleyBiGroupMap hG (Iso.toBimorphismHom (modifiedCayleyBiGraph B) φ) 1,
        modifiedCayleyBiGroupMap_one_mem hG (Iso.toBimorphismHom (modifiedCayleyBiGraph B) φ)⟩ :=
  rfl

@[simp, grind =] lemma modifiedCayleyBiAutMulEquivUnits_symm_apply (hG : 2 < #G) [Nontrivial B]
    (u : Bˣ) (v : ModifiedCayleyBiVert G) :
    (modifiedCayleyBiAutMulEquivUnits hG).symm u v =
      modifiedCayleyBiLeftMulEquiv (u : B).1 v := rfl

end NontrivialSubmonoid

section SharpnessBotSubmonoid

variable {G : Type u} [Group G]

/-- For every `m : G`, `modifiedCayleyBiLeftMulEquiv m` preserves adjacency in
`modifiedCayleyBiGraph (⊥ : Submonoid G)`. -/
theorem modifiedCayleyBiBotLeftMul_preserve_adj (m : G) {u v : ModifiedCayleyBiVert G}
    (h : (modifiedCayleyBiGraph (⊥ : Submonoid G)).Adj u v) :
    (modifiedCayleyBiGraph (⊥ : Submonoid G)).Adj
      (modifiedCayleyBiLeftMulEquiv m u) (modifiedCayleyBiLeftMulEquiv m v) := by
  cases h with
  | base_base hadj =>
    exact ModifiedCayleyBiAdj.base_base ((modifiedCayleyLeftMulIso m).map_adj_iff.mpr hadj)
  | base_top g => exact ModifiedCayleyBiAdj.base_top (m * g)
  | top_base g => exact ModifiedCayleyBiAdj.top_base (m * g)
  | top_top ha hb hab =>
    rw [Submonoid.mem_bot] at ha hb
    exact (hab (ha.trans hb.symm)).elim

/-- Sharpness of `[Nontrivial B]`: when `B = ⊥`, the top clique of `modifiedCayleyBiGraph ⊥` has no
edges, so every left multiplication by `m : G` is a bimorphism and
`(modifiedCayleyBiGraph (⊥ : Submonoid G)).Bimorphism ≃* G` whenever `2 < #G`. -/
noncomputable def modifiedCayleyBiBotBimorphismMulEquiv (hG : 2 < #G) :
    (modifiedCayleyBiGraph (⊥ : Submonoid G)).Bimorphism ≃* G where
  toFun β := modifiedCayleyBiGroupMap hG β 1
  invFun m := ⟨⟨modifiedCayleyBiLeftMulEquiv m,
    fun h ↦ modifiedCayleyBiBotLeftMul_preserve_adj m h⟩⟩
  left_inv β := by
    ext u
    exact (modifiedCayleyBiBimorphism_eq_leftMulEquiv hG β u).symm
  right_inv m := by
    let β : (modifiedCayleyBiGraph (⊥ : Submonoid G)).Bimorphism :=
      ⟨⟨modifiedCayleyBiLeftMulEquiv m, fun h ↦ modifiedCayleyBiBotLeftMul_preserve_adj m h⟩⟩
    have h : β (.base (.grp 1)) = .base (.grp m) := by
      change modifiedCayleyBiLeftMulEquiv m (.base (.grp 1)) = .base (.grp m)
      simp
    rw [modifiedCayleyBiBimorphism_grp hG β 1] at h
    injection h with h'
    injection h'
  map_mul' β₁ β₂ := by
    have h : (β₁ * β₂) (.base (.grp 1)) = β₁ (β₂ (.base (.grp 1))) := rfl
    rw [modifiedCayleyBiBimorphism_grp hG (β₁ * β₂) 1,
      modifiedCayleyBiBimorphism_grp hG β₂ 1,
      modifiedCayleyBiBimorphism_grp hG β₁,
      modifiedCayleyBiGroupMap_eq_mul hG β₁] at h
    injection h with h'
    injection h'

lemma modifiedCayleyBiBotBimorphismMulEquiv_def (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph (⊥ : Submonoid G)).Bimorphism) :
    modifiedCayleyBiBotBimorphismMulEquiv hG β = modifiedCayleyBiGroupMap hG β 1 := rfl
@[simp, grind =] lemma modifiedCayleyBiBotBimorphismMulEquiv_apply (hG : 2 < #G)
    (β : (modifiedCayleyBiGraph (⊥ : Submonoid G)).Bimorphism) :
    modifiedCayleyBiBotBimorphismMulEquiv hG β = modifiedCayleyBiGroupMap hG β 1 := rfl
@[simp, grind =] lemma modifiedCayleyBiBotBimorphismMulEquiv_symm_apply (hG : 2 < #G) (m : G)
    (u : ModifiedCayleyBiVert G) :
    (modifiedCayleyBiBotBimorphismMulEquiv hG).symm m u = modifiedCayleyBiLeftMulEquiv m u := rfl

private lemma two_lt_card_of_infinite (X : Type u) [Infinite X] : 2 < #X :=
  (by norm_num : (2 : Cardinal.{u}) < ℵ₀).trans_le (Cardinal.aleph0_le_mk X)

/-- Concrete counterexample showing `[Nontrivial B]` cannot be omitted from
`modifiedCayleyBiBimorphismMulEquiv`: for `G = Multiplicative ℤ` and `B = ⊥`, the bimorphism
monoid of `modifiedCayleyBiGraph ⊥` is isomorphic to `Multiplicative ℤ` rather than `⊥`. -/
theorem isEmpty_modifiedCayleyBiBot_bimorphism_mulEquiv_bot_int :
    IsEmpty ((modifiedCayleyBiGraph (⊥ : Submonoid (Multiplicative ℤ))).Bimorphism ≃*
      (⊥ : Submonoid (Multiplicative ℤ))) :=
  ⟨fun e ↦ by
    have hG : 2 < #(Multiplicative ℤ) := two_lt_card_of_infinite (Multiplicative ℤ)
    let iso := (modifiedCayleyBiBotBimorphismMulEquiv hG).symm.trans e
    have hbot : (iso (Multiplicative.ofAdd 0) : Multiplicative ℤ) =
        (iso (Multiplicative.ofAdd 1) : Multiplicative ℤ) := by
      rw [Submonoid.mem_bot.mp (iso (Multiplicative.ofAdd 0)).2,
        Submonoid.mem_bot.mp (iso (Multiplicative.ofAdd 1)).2]
    have h01 : Multiplicative.ofAdd (0 : ℤ) = Multiplicative.ofAdd (1 : ℤ) :=
      iso.injective (Subtype.ext hbot)
    exact Int.zero_ne_one (Multiplicative.ofAdd.injective h01)⟩

end SharpnessBotSubmonoid

end LeftMulAndClassification

/-! ### 5. Universal Realization Theorem, Opposite Variant, Characterization, and Witness -/

section MainTheoremAndWitness

/-- **Universal bimorphism realization theorem for group-embeddable monoids**: every
group-embeddable monoid `M : Type u` is isomorphic as a monoid to `Γ.Bimorphism` for some simple
graph `Γ` on a vertex type `V : Type u` in the same universe. -/
theorem exists_simpleGraph_bimorphism_mulEquiv (M : Type u) [Monoid M]
    (hM : Monoid.IsGroupEmbeddable M) :
    ∃ (V : Type u) (Γ : SimpleGraph V), Nonempty (Γ.Bimorphism ≃* M) := by
  by_cases hnt : Nontrivial M
  · obtain ⟨G₀, hG₀, f₀, hf₀⟩ := Monoid.isGroupEmbeddable_iff.mp hM
    let _ : Group G₀ := hG₀
    let G : Type u := G₀ × ULift.{u} (Multiplicative ℤ)
    let f : M →* G := (MonoidHom.inl G₀ (ULift.{u} (Multiplicative ℤ))).comp f₀
    have hf : Function.Injective f := fun x y hxy ↦ hf₀ (congrArg Prod.fst hxy)
    have _ : Infinite (ULift.{u} (Multiplicative ℤ)) :=
      Infinite.of_injective ULift.up ULift.up_injective
    have hG : 2 < #G := two_lt_card_of_infinite G
    exact ⟨ModifiedCayleyBiVert G, modifiedCayleyBiGraph (MonoidHom.mrange f),
      ⟨modifiedCayleyBiBimorphismMulEquivOfInjective hG hf⟩⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨PUnit.{u + 1}, (⊥ : SimpleGraph PUnit.{u + 1}), ⟨{
      toFun := fun _ ↦ 1
      invFun := fun _ ↦ 1
      left_inv := fun α ↦ Bimorphism.ext fun _ ↦ Subsingleton.elim _ _
      right_inv := fun m ↦ Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ (mul_one 1).symm }⟩⟩

/-- Explicit bridge from `MulOpposite` multiplication on `Γ.Bimorphismᵐᵒᵖ` to left-to-right vertex
evaluation `g (f v)`. -/
@[simp, grind =] theorem Bimorphism.unop_mul_apply {V : Type*} {Γ : SimpleGraph V}
    (f g : Γ.Bimorphism) (v : V) :
    (MulOpposite.op f * MulOpposite.op g).unop v = g (f v) := rfl

/-- **Left-to-right composition bimorphism realization theorem**: every group-embeddable monoid
`M : Type u` is isomorphic as a monoid to `Γ.Bimorphismᵐᵒᵖ` (bimorphisms composed left-to-right)
for some simple graph `Γ` on a vertex type `V : Type u`. -/
theorem exists_simpleGraph_bimorphism_mulOpposite_mulEquiv (M : Type u) [Monoid M]
    (hM : Monoid.IsGroupEmbeddable M) :
    ∃ (V : Type u) (Γ : SimpleGraph V), Nonempty (Γ.Bimorphismᵐᵒᵖ ≃* M) := by
  obtain ⟨V, Γ, ⟨e⟩⟩ :=
    exists_simpleGraph_bimorphism_mulEquiv Mᵐᵒᵖ (Monoid.isGroupEmbeddable_mulOpposite_iff.mpr hM)
  let unopOpEquiv : (Mᵐᵒᵖ)ᵐᵒᵖ ≃* M :=
    { toFun := fun z ↦ z.unop.unop
      invFun := fun m ↦ MulOpposite.op (MulOpposite.op m)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨V, Γ, ⟨e.op.trans unopOpEquiv⟩⟩

/-- **Exact characterization of bimorphism monoids of graphs**: a monoid `M : Type u` is
group-embeddable if and only if `M` is isomorphic to `Γ.Bimorphism` for some simple graph `Γ` on a
vertex type `V : Type u`. -/
theorem isGroupEmbeddable_iff_exists_simpleGraph_bimorphism_mulEquiv (M : Type u) [Monoid M] :
    Monoid.IsGroupEmbeddable M ↔
      ∃ (V : Type u) (Γ : SimpleGraph V), Nonempty (Γ.Bimorphism ≃* M) :=
  ⟨exists_simpleGraph_bimorphism_mulEquiv M,
    fun ⟨_, Γ, ⟨e⟩⟩ ↦ (Monoid.isGroupEmbeddable_congr e).mp (isGroupEmbeddable_bimorphism Γ)⟩

/-- Explicit top-layer modified Cayley graph realizing the infinite non-commutative non-group
monoid `FreeMonoid (Fin 2)` inside `FreeGroup (Fin 2)`. -/
def freeMonoidFinTwoBiGraph : SimpleGraph (ModifiedCayleyBiVert (FreeGroup (Fin 2))) :=
  modifiedCayleyBiGraph (MonoidHom.mrange (FreeMonoid.lift (α := Fin 2) FreeGroup.of))

lemma freeMonoidFinTwoBiGraph_def :
    freeMonoidFinTwoBiGraph =
      modifiedCayleyBiGraph (MonoidHom.mrange (FreeMonoid.lift (α := Fin 2) FreeGroup.of)) := rfl

private lemma infinite_freeGroup_fin_two : Infinite (FreeGroup (Fin 2)) := by
  have hinj_nat : Function.Injective
      (fun n : ℕ ↦ FreeMonoid.ofList (List.replicate n (0 : Fin 2))) := fun m n h ↦ by
    have hlist : List.replicate m (0 : Fin 2) = List.replicate n (0 : Fin 2) :=
      congrArg FreeMonoid.toList h
    simpa using congrArg List.length hlist
  exact Infinite.of_injective _
    ((FreeMonoid.lift_freeGroup_of_injective (Fin 2)).comp hinj_nat)

/-- `FreeGroup (Fin 2)` has cardinality strictly greater than `2`. -/
theorem two_lt_card_freeGroup_fin_two : 2 < #(FreeGroup (Fin 2)) :=
  let _ := infinite_freeGroup_fin_two
  two_lt_card_of_infinite (FreeGroup (Fin 2))

/-- Canonical monoid isomorphism `freeMonoidFinTwoBiGraph.Bimorphism ≃* FreeMonoid (Fin 2)`. -/
noncomputable def freeMonoidFinTwoBiGraphBimorphismMulEquiv :
    freeMonoidFinTwoBiGraph.Bimorphism ≃* FreeMonoid (Fin 2) :=
  let _ : Nontrivial (FreeMonoid (Fin 2)) := ⟨⟨1, FreeMonoid.of 0, (FreeMonoid.of_ne_one 0).symm⟩⟩
  modifiedCayleyBiBimorphismMulEquivOfInjective two_lt_card_freeGroup_fin_two
    (FreeMonoid.lift_freeGroup_of_injective (Fin 2))

/-- `freeMonoidFinTwoBiGraph.Bimorphism` is isomorphic to `FreeMonoid (Fin 2)`. -/
theorem freeMonoidFinTwoBiGraph_bimorphism_mulEquiv :
    Nonempty (freeMonoidFinTwoBiGraph.Bimorphism ≃* FreeMonoid (Fin 2)) :=
  ⟨freeMonoidFinTwoBiGraphBimorphismMulEquiv⟩

/-- The bimorphism monoid of `freeMonoidFinTwoBiGraph` is non-commutative. -/
theorem exists_mul_ne_mul_comm_freeMonoidFinTwoBiGraph_bimorphism :
    ∃ α β : freeMonoidFinTwoBiGraph.Bimorphism, α * β ≠ β * α := by
  obtain ⟨x, y, hxy⟩ := Monoid.exists_mul_ne_mul_comm_freeMonoid_fin_two
  let e := freeMonoidFinTwoBiGraphBimorphismMulEquiv
  refine ⟨e.symm x, e.symm y, fun h ↦ hxy ?_⟩
  rw [← map_mul e.symm x y, ← map_mul e.symm y x] at h
  exact e.symm.injective h

/-- The bimorphism monoid of `freeMonoidFinTwoBiGraph` contains non-unit bimorphisms (strictly
larger than its automorphism group). -/
theorem not_forall_isUnit_freeMonoidFinTwoBiGraph_bimorphism :
    ¬ ∀ β : freeMonoidFinTwoBiGraph.Bimorphism, IsUnit β := by
  intro hall
  refine Monoid.not_forall_isUnit_freeMonoid_fin_two fun x ↦ ?_
  let e := freeMonoidFinTwoBiGraphBimorphismMulEquiv
  simpa using (hall (e.symm x)).map e

/-- Not every bimorphism of `freeMonoidFinTwoBiGraph` arises from a graph automorphism. -/
theorem not_surjective_toBimorphismHom_freeMonoidFinTwoBiGraph :
    ¬ Function.Surjective (Iso.toBimorphismHom freeMonoidFinTwoBiGraph) := by
  intro hsurj
  refine not_forall_isUnit_freeMonoidFinTwoBiGraph_bimorphism fun β ↦ ?_
  exact (Bimorphism.isUnit_iff_exists_aut β).mpr (hsurj β)

end MainTheoremAndWitness

end Papers.arxiv_2401_02775
