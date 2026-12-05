module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Emir Molina, "Generalized
   nonautonomous dynamics through groupoid morphisms", arXiv:2406.16887,
   https://arxiv.org/abs/2406.16887. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Homeomorph.CompactOpen
public import Mathlib.CategoryTheory.Action
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Basic

/-!
# Groupoids, Groupoid Morphisms, and Cotranslations

This module formalizes the arrows-only groupoid formalism (Williams, *Tool Kit for Groupoid
$C^*$-Algebras*, Definitions 1.2 and 1.8), action groupoids, left translations groupoids, and
cotranslations from Section 3 of Néstor Jara and Emir Molina, *Generalized nonautonomous
dynamics through groupoid morphisms* (`arXiv:2406.16887`).

## Main declarations

- `Papers.arxiv_2406_16887.ArrowsGroupoid`: arrows-only groupoid structure on a type `Ξ` with
  composable pairs `composable : Set (Ξ × Ξ)`, composition `comp`, and involution `inv`, together
  with its `unitsSpace` and `inv_self_mem_composable`.
- `Papers.arxiv_2406_16887.IsArrowsGroupoidHom`: predicate asserting that a map between
  `ArrowsGroupoid`s preserves composable pairs and composition, along with lemmas proving
  preservation of involutions and units spaces.
- `Papers.arxiv_2406_16887.groupArrowsGroupoid`,
  `Papers.arxiv_2406_16887.actionArrowsGroupoid`,
  `Papers.arxiv_2406_16887.leftTranslationGroupoid`: groupoid structures on a group `G`, on a
  left action `M × G`, and on `G × G` via left translations, together with compatibility lemmas
  for `CategoryTheory.ActionCategory.totalEquiv`.
- `Papers.arxiv_2406_16887.IsCotranslation`: cotranslations `Z : G → G → M` satisfying
  `Z g (k * h) = Z (h * g) k * Z g h`, proved equivalent to `ArrowsGroupoid` morphisms
  `leftTranslationGroupoid G → groupArrowsGroupoid M` and to functors
  `CategoryTheory.ActionCategory G G ⥤ CategoryTheory.SingleObj M`.
- `Papers.arxiv_2406_16887.rightActionToHomeomorphMonoidHom`,
  `Papers.arxiv_2406_16887.continuous_rightActionToHomeomorphMonoidHom`,
  `Papers.arxiv_2406_16887.isCotranslation_cotranslationOfRightAction`: group homomorphism
  `g ↦ (x ↦ β x g⁻¹)`, continuity in the compact-open topology, and induced cotranslation for a
  continuous right action `β : X → G → X` (Section 1.1).
- `Papers.arxiv_2406_16887.cotranslation_one_right`,
  `Papers.arxiv_2406_16887.cotranslation_inv`,
  `Papers.arxiv_2406_16887.IsCotranslation.mul_monoidHom`: unit, inversion, and central
  group-morphism perturbation properties of cotranslations.
- `Papers.arxiv_2406_16887.continuous_cotranslation_bilateral_iff_forward`: for any cotranslation
  `Z : G × G → (X ≃ₜ X)` on a topological group `G`, continuity into Arens's bilateral
  compact-open topology is equivalent to continuity into the forward compact-open topology.

## Source correspondence

- Section 1.1 (lines 113–116): `rightActionToHomeomorphMonoidHom`,
  `continuous_rightActionToHomeomorphMonoidHom`, `isCotranslation_cotranslationOfRightAction`.
- Section 3, Definition 3.1 (line 249): `ArrowsGroupoid`, `ArrowsGroupoid.unitsSpace`.
- Section 3, Example 3.2 (line 262): `groupArrowsGroupoid`, `actionArrowsGroupoid`,
  `leftTranslationGroupoid`, `actionCategory_totalEquiv_composable`,
  `actionCategory_totalEquiv_comp`.
- Section 3, Definition 3.3 & line 279 (line 275): `IsArrowsGroupoidHom`,
  `IsArrowsGroupoidHom.map_inv`, `IsArrowsGroupoidHom.mapsTo_unitsSpace`.
- Section 3, Example 3.4 (`\label{159}`, line 281): `cotranslationOfMonoidHom`.
- Section 3, Definition 3.6 (line 301): `IsCotranslation`,
  `isCotranslation_iff_isArrowsGroupoidHom`.
- Section 3, Lemma 3.9 (line 350): `cotranslation_one_right`, `cotranslation_inv`.
- Section 3, Proposition 3.10 (line 359): `IsCotranslation.mul_monoidHom`.

## Formalization notes

See `Papers/arxiv_2406_16887/README.md` (`## Formalization Notes`) for refinements in Theorem 3.7
and Examples 3.17, 3.19–3.20.
-/

@[expose] public section

namespace Papers.arxiv_2406_16887

open CategoryTheory Set Topology TopologicalSpace

/-! ### 1. Arrows-only groupoids and groupoid morphisms -/

/-- Arrows-only groupoid structure on a carrier type `Ξ` (Williams, *Tool Kit for Groupoid
$C^*$-Algebras*, Definition 1.2). -/
@[ext]
structure ArrowsGroupoid (Ξ : Type*) where
  /-- The subset `Ξ⁽²⁾ ⊆ Ξ × Ξ` of composable pairs `(η, ξ)`. -/
  composable : Set (Ξ × Ξ)
  /-- The composition law `η • ξ` on composable pairs. -/
  comp : Ξ → Ξ → Ξ
  /-- The groupoid involution `η ↦ η⁻¹`. -/
  inv : Ξ → Ξ
  /-- Associativity of composable pairs and composition. -/
  comp_assoc : ∀ {η ξ ζ : Ξ}, (η, ξ) ∈ composable → (ξ, ζ) ∈ composable →
    (comp η ξ, ζ) ∈ composable ∧ (η, comp ξ ζ) ∈ composable ∧
      comp (comp η ξ) ζ = comp η (comp ξ ζ)
  /-- The involution `inv` is involutive. -/
  inv_inv : ∀ η : Ξ, inv (inv η) = η
  /-- Every arrow is composable with its inverse on the right. -/
  self_inv_mem_composable : ∀ η : Ξ, (η, inv η) ∈ composable
  /-- Left inverse cancellation for composable pairs. -/
  inv_comp_cancel_left : ∀ {η ξ : Ξ}, (η, ξ) ∈ composable → comp (inv η) (comp η ξ) = ξ
  /-- Right inverse cancellation for composable pairs. -/
  comp_inv_cancel_right : ∀ {η ξ : Ξ}, (η, ξ) ∈ composable → comp (comp η ξ) (inv ξ) = η

namespace ArrowsGroupoid

variable {Ξ : Type*} (Γ : ArrowsGroupoid Ξ)

/-- The units space `Ξ⁽⁰⁾ = {η ∈ Ξ : η = inv η = comp η η}` of an arrows-only groupoid. -/
def unitsSpace : Set Ξ :=
  {η : Ξ | η = Γ.inv η ∧ η = Γ.comp η η}

/-- Membership characterization for `ArrowsGroupoid.unitsSpace`. -/
@[simp, grind =]
theorem mem_unitsSpace_iff {η : Ξ} :
    η ∈ Γ.unitsSpace ↔ η = Γ.inv η ∧ η = Γ.comp η η :=
  Iff.rfl

/-- Every arrow `η` is composable on the left with `Γ.inv η`. -/
theorem inv_self_mem_composable (η : Ξ) : (Γ.inv η, η) ∈ Γ.composable := by
  simpa [Γ.inv_inv η] using Γ.self_inv_mem_composable (Γ.inv η)

/-- For every `η : Ξ`, `Γ.comp η (Γ.inv η)` is a unit. -/
theorem self_comp_inv_mem_unitsSpace (η : Ξ) : Γ.comp η (Γ.inv η) ∈ Γ.unitsSpace := by
  have h1 : (η, Γ.inv η) ∈ Γ.composable := Γ.self_inv_mem_composable η
  have h2 : (Γ.inv η, η) ∈ Γ.composable := Γ.inv_self_mem_composable η
  obtain ⟨h12, _, _⟩ := Γ.comp_assoc h1 h2
  have hcancel : Γ.comp (Γ.comp η (Γ.inv η)) η = η := by
    simpa [Γ.inv_inv η] using Γ.comp_inv_cancel_right h1
  obtain ⟨_, hcomp, hassoc2⟩ := Γ.comp_assoc h12 h1
  have hsq : Γ.comp (Γ.comp η (Γ.inv η)) (Γ.comp η (Γ.inv η)) = Γ.comp η (Γ.inv η) := by
    rw [← hassoc2, hcancel]
  have hinv_left : Γ.comp (Γ.inv (Γ.comp η (Γ.inv η))) (Γ.comp η (Γ.inv η)) =
      Γ.comp η (Γ.inv η) := by
    have hL := Γ.inv_comp_cancel_left hcomp
    rwa [hsq] at hL
  have hinv_right : Γ.comp (Γ.comp η (Γ.inv η)) (Γ.inv (Γ.comp η (Γ.inv η))) =
      Γ.comp η (Γ.inv η) := by
    have hR := Γ.comp_inv_cancel_right hcomp
    rwa [hsq] at hR
  have hinv_eq : Γ.comp (Γ.comp η (Γ.inv η)) (Γ.inv (Γ.comp η (Γ.inv η))) =
      Γ.inv (Γ.comp η (Γ.inv η)) := by
    have hR2 := Γ.comp_inv_cancel_right (Γ.inv_self_mem_composable (Γ.comp η (Γ.inv η)))
    rwa [hinv_left] at hR2
  exact ⟨hinv_right.symm.trans hinv_eq, hsq.symm⟩

/-- Composing a unit on the left with a composable arrow `ξ` returns `ξ`. -/
theorem comp_of_mem_unitsSpace_left {u ξ : Ξ} (hu : u ∈ Γ.unitsSpace)
    (hux : (u, ξ) ∈ Γ.composable) : Γ.comp u ξ = ξ := by
  have huu : (u, u) ∈ Γ.composable := by
    simpa [← hu.1] using Γ.self_inv_mem_composable u
  obtain ⟨_, _, hassoc⟩ := Γ.comp_assoc huu hux
  calc
    Γ.comp u ξ = Γ.comp (Γ.comp u u) ξ := by rw [← hu.2]
    _ = Γ.comp u (Γ.comp u ξ) := hassoc
    _ = Γ.comp (Γ.inv u) (Γ.comp u ξ) := by rw [← hu.1]
    _ = ξ := Γ.inv_comp_cancel_left hux

/-- Composing a unit on the right with a composable arrow `η` returns `η`. -/
theorem comp_of_mem_unitsSpace_right {η u : Ξ} (hu : u ∈ Γ.unitsSpace)
    (hηu : (η, u) ∈ Γ.composable) : Γ.comp η u = η := by
  have huu : (u, u) ∈ Γ.composable := by
    simpa [← hu.1] using Γ.self_inv_mem_composable u
  obtain ⟨_, _, hassoc⟩ := Γ.comp_assoc hηu huu
  calc
    Γ.comp η u = Γ.comp η (Γ.comp u u) := by rw [← hu.2]
    _ = Γ.comp (Γ.comp η u) u := hassoc.symm
    _ = Γ.comp (Γ.comp η u) (Γ.inv u) := by rw [← hu.1]
    _ = η := Γ.comp_inv_cancel_right hηu

end ArrowsGroupoid

/-- A map `ϑ : Ξ → Υ` between arrows-only groupoids is a groupoid morphism when it preserves
composable pairs and composition (Williams, Definition 1.8). -/
structure IsArrowsGroupoidHom {Ξ Υ : Type*} (Γ : ArrowsGroupoid Ξ) (Δ : ArrowsGroupoid Υ)
    (ϑ : Ξ → Υ) : Prop where
  /-- Composable pairs map to composable pairs. -/
  map_composable : ∀ {η ξ : Ξ}, (η, ξ) ∈ Γ.composable → (ϑ η, ϑ ξ) ∈ Δ.composable
  /-- Composition is preserved on composable pairs. -/
  map_comp : ∀ {η ξ : Ξ}, (η, ξ) ∈ Γ.composable → ϑ (Γ.comp η ξ) = Δ.comp (ϑ η) (ϑ ξ)

namespace IsArrowsGroupoidHom

variable {Ξ Υ : Type*} {Γ : ArrowsGroupoid Ξ} {Δ : ArrowsGroupoid Υ} {ϑ : Ξ → Υ}

/-- Every groupoid morphism maps units of `Γ` to units of `Δ`. -/
theorem mapsTo_unitsSpace (hϑ : IsArrowsGroupoidHom Γ Δ ϑ) {u : Ξ}
    (hu : u ∈ Γ.unitsSpace) : ϑ u ∈ Δ.unitsSpace := by
  have hu_comp : (u, u) ∈ Γ.composable := by
    simpa [← hu.1] using Γ.self_inv_mem_composable u
  have hΔ_comp : (ϑ u, ϑ u) ∈ Δ.composable := hϑ.map_composable hu_comp
  have hsq : Δ.comp (ϑ u) (ϑ u) = ϑ u := by
    rw [← hϑ.map_comp hu_comp, ← hu.2]
  have hinv_left : Δ.comp (Δ.inv (ϑ u)) (ϑ u) = ϑ u := by
    have hL := Δ.inv_comp_cancel_left hΔ_comp
    rwa [hsq] at hL
  have hinv_right : Δ.comp (ϑ u) (Δ.inv (ϑ u)) = ϑ u := by
    have hR := Δ.comp_inv_cancel_right hΔ_comp
    rwa [hsq] at hR
  have hinv_eq : Δ.comp (ϑ u) (Δ.inv (ϑ u)) = Δ.inv (ϑ u) := by
    have hR2 := Δ.comp_inv_cancel_right (Δ.inv_self_mem_composable (ϑ u))
    rwa [hinv_left] at hR2
  exact ⟨hinv_right.symm.trans hinv_eq, hsq.symm⟩

/-- Every groupoid morphism commutes with the groupoid involution. -/
theorem map_inv (hϑ : IsArrowsGroupoidHom Γ Δ ϑ) (η : Ξ) :
    ϑ (Γ.inv η) = Δ.inv (ϑ η) := by
  have hcomp : (η, Γ.inv η) ∈ Γ.composable := Γ.self_inv_mem_composable η
  have hΔ_comp : (ϑ η, ϑ (Γ.inv η)) ∈ Δ.composable := hϑ.map_composable hcomp
  have hu : Δ.comp (ϑ η) (ϑ (Γ.inv η)) ∈ Δ.unitsSpace := by
    rw [← hϑ.map_comp hcomp]
    exact hϑ.mapsTo_unitsSpace (Γ.self_comp_inv_mem_unitsSpace η)
  have hinv_comp : (Δ.inv (ϑ η), Δ.comp (ϑ η) (ϑ (Γ.inv η))) ∈ Δ.composable :=
    (Δ.comp_assoc (Δ.inv_self_mem_composable (ϑ η)) hΔ_comp).2.1
  calc
    ϑ (Γ.inv η) = Δ.comp (Δ.inv (ϑ η)) (Δ.comp (ϑ η) (ϑ (Γ.inv η))) :=
      (Δ.inv_comp_cancel_left hΔ_comp).symm
    _ = Δ.inv (ϑ η) := Δ.comp_of_mem_unitsSpace_right hu hinv_comp

end IsArrowsGroupoidHom

/-! ### 2. Groups, action groupoids, and left translations groupoids -/

/-- Any group `G` is an arrows-only groupoid with `composable = Set.univ` and `unitsSpace = {1}`. -/
def groupArrowsGroupoid (G : Type*) [Group G] : ArrowsGroupoid G where
  composable := Set.univ
  comp := (· * ·)
  inv := Inv.inv
  comp_assoc _ _ := ⟨trivial, trivial, mul_assoc _ _ _⟩
  inv_inv := inv_inv
  self_inv_mem_composable _ := trivial
  inv_comp_cancel_left _ := inv_mul_cancel_left _ _
  comp_inv_cancel_right _ := mul_inv_cancel_right _ _

@[simp]
theorem groupArrowsGroupoid_unitsSpace (G : Type*) [Group G] :
    (groupArrowsGroupoid G).unitsSpace = {1} := by
  ext g
  simp only [ArrowsGroupoid.mem_unitsSpace_iff, groupArrowsGroupoid, mem_singleton_iff]
  refine ⟨fun ⟨_, h2⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  have hmul : g * g = 1 * g := by rw [← h2, one_mul]
  exact mul_right_cancel hmul

/-- Action groupoid `M × G` for a left group action `G` on `M` (Section 3, Example 3.2):
`((x, g), (y, h))` is composable iff `x = h • y`, with `(x, g) • (y, h) = (y, g * h)` and
`inv (x, g) = (g • x, g⁻¹)`. -/
def actionArrowsGroupoid (G : Type*) (M : Type*) [Group G] [MulAction G M] :
    ArrowsGroupoid (M × G) where
  composable := {p : (M × G) × (M × G) | p.1.1 = p.2.2 • p.2.1}
  comp a b := (b.1, a.2 * b.2)
  inv a := (a.2 • a.1, a.2⁻¹)
  comp_assoc {a b c} hab hbc := by
    simp only [mem_ofPred_eq] at hab hbc ⊢
    refine ⟨hbc, ?_, ?_⟩
    · rw [hab, hbc, mul_smul]
    · simp only [mul_assoc]
  inv_inv a := by
    ext <;> simp [inv_smul_smul]
  self_inv_mem_composable a := by
    simp only [mem_ofPred_eq, inv_smul_smul]
  inv_comp_cancel_left {a b} hab := by
    simp only [mem_ofPred_eq] at hab ⊢
    ext <;> simp
  comp_inv_cancel_right {a b} hab := by
    simp only [mem_ofPred_eq] at hab ⊢
    ext
    · exact hab.symm
    · simp

@[simp]
theorem actionArrowsGroupoid_unitsSpace (G : Type*) (M : Type*) [Group G] [MulAction G M] :
    (actionArrowsGroupoid G M).unitsSpace = {a : M × G | a.2 = 1} := by
  ext ⟨x, g⟩
  simp only [ArrowsGroupoid.mem_unitsSpace_iff, actionArrowsGroupoid, Prod.mk.injEq,
    mem_ofPred_eq]
  refine ⟨fun ⟨_, _, hg2⟩ ↦ ?_, fun hg ↦ by simp [hg]⟩
  have hmul : g * g = 1 * g := by rw [← hg2, one_mul]
  exact mul_right_cancel hmul

/-- Under `Prod.swap ∘ CategoryTheory.ActionCategory.totalEquiv G M`, composable arrows `f₁ : x ⟶ y`
and `f₂ : y ⟶ z` in `ActionCategory G M` map to composable pairs in `actionArrowsGroupoid G M`. -/
theorem actionCategory_totalEquiv_composable {G M : Type*} [Group G] [MulAction G M]
    {x y z : ActionCategory G M} (f₁ : x ⟶ y) (f₂ : y ⟶ z) :
    ((ActionCategory.totalEquiv G M ⟨y, z, f₂⟩).swap,
      (ActionCategory.totalEquiv G M ⟨x, y, f₁⟩).swap) ∈ (actionArrowsGroupoid G M).composable := by
  simp only [ActionCategory.totalEquiv_apply, Prod.swap_prod_mk, actionArrowsGroupoid,
    mem_ofPred_eq]
  exact f₁.2.symm

/-- `Prod.swap ∘ CategoryTheory.ActionCategory.totalEquiv G M` intertwines categorical composition
`f₁ ≫ f₂` in `ActionCategory G M` with composition in `actionArrowsGroupoid G M`. -/
theorem actionCategory_totalEquiv_comp {G M : Type*} [Group G] [MulAction G M]
    {x y z : ActionCategory G M} (f₁ : x ⟶ y) (f₂ : y ⟶ z) :
    (ActionCategory.totalEquiv G M ⟨x, z, f₁ ≫ f₂⟩).swap =
      (actionArrowsGroupoid G M).comp
        (ActionCategory.totalEquiv G M ⟨y, z, f₂⟩).swap
        (ActionCategory.totalEquiv G M ⟨x, y, f₁⟩).swap := by
  simp [actionArrowsGroupoid]

/-- The left translations groupoid `G × G` of a group `G` (Section 3, Example 3.2), obtained as
`actionArrowsGroupoid G G` for left multiplication of `G` on itself. -/
abbrev leftTranslationGroupoid (G : Type*) [Group G] : ArrowsGroupoid (G × G) :=
  actionArrowsGroupoid G G

/-! ### 3. Cotranslations and fundamental algebraic properties -/

/-- A map `Z : G → G → M` is a **cotranslation** if `Z g (k * h) = Z (h * g) k * Z g h` for all
`g, h, k : G` (Section 3, Definition 3.6). -/
def IsCotranslation {G M : Type*} [Group G] [Monoid M] (Z : G → G → M) : Prop :=
  ∀ g h k : G, Z g (k * h) = Z (h * g) k * Z g h

/-- Definitional unfolding of `IsCotranslation`. -/
theorem isCotranslation_def {G M : Type*} [Group G] [Monoid M] {Z : G → G → M} :
    IsCotranslation Z ↔ ∀ g h k : G, Z g (k * h) = Z (h * g) k * Z g h :=
  Iff.rfl

/-- `Z : G → G → M` is a cotranslation iff `Function.uncurry Z : G × G → M` is an arrows-only
groupoid morphism from `leftTranslationGroupoid G` to `groupArrowsGroupoid M` (Definition 3.6). -/
theorem isCotranslation_iff_isArrowsGroupoidHom {G M : Type*} [Group G] [Group M]
    {Z : G → G → M} :
    IsCotranslation Z ↔
      IsArrowsGroupoidHom (leftTranslationGroupoid G) (groupArrowsGroupoid M)
        (Function.uncurry Z) := by
  refine ⟨fun hZ ↦ ⟨fun _ ↦ trivial, ?_⟩, fun hHom g h k ↦ ?_⟩
  · rintro ⟨x, k⟩ ⟨g, h⟩ hcomp
    change x = h * g at hcomp
    subst hcomp
    exact hZ g h k
  · have hcomp : (((h * g, k), (g, h)) : (G × G) × (G × G)) ∈
        (leftTranslationGroupoid G).composable := rfl
    exact hHom.map_comp hcomp

/-- A cotranslation `Z : G → G → M` corresponds to a functor `ActionCategory G G ⥤ SingleObj M`
sending an arrow `(g, h) : g ⟶ h * g` to `Z g h`. -/
def IsCotranslation.toActionFunctor {G M : Type*} [Group G] [Group M] {Z : G → G → M}
    (hZ : IsCotranslation Z) : ActionCategory G G ⥤ SingleObj M where
  obj _ := SingleObj.star M
  map {a b} f := Z a.back f.hom
  map_id a := by
    change Z a.back 1 = (1 : M)
    have h1 : Z a.back (1 * 1) = Z (1 * a.back) 1 * Z a.back 1 := hZ a.back 1 1
    rw [one_mul, one_mul] at h1
    exact mul_right_cancel (h1.symm.trans (one_mul _).symm)
  map_comp {a b c} f₁ f₂ := by
    change Z a.back (f₂.hom * f₁.hom) = Z b.back f₂.hom * Z a.back f₁.hom
    have hcomm : f₁.hom * a.back = b.back := f₁.2
    rw [hZ a.back f₁.hom f₂.hom, hcomm]

/-- A group homomorphism `γ : G →* M` induces a cotranslation `Z g h = γ h` (Example 3.4 /
`\label{159}`), capturing classical autonomous dynamics. -/
def cotranslationOfMonoidHom {G M : Type*} [Group G] [Monoid M] (γ : G →* M) : G → G → M :=
  fun _ h ↦ γ h

@[simp]
theorem cotranslationOfMonoidHom_apply {G M : Type*} [Group G] [Monoid M] (γ : G →* M)
    (g h : G) : cotranslationOfMonoidHom γ g h = γ h :=
  rfl

theorem isCotranslation_cotranslationOfMonoidHom {G M : Type*} [Group G] [Monoid M]
    (γ : G →* M) : IsCotranslation (cotranslationOfMonoidHom γ) := by
  intro g h k
  simp

/-- Group homomorphism `G →* (X ≃ₜ X)` sending `g ↦ (x ↦ β x g⁻¹)` associated to a continuous
right action `β : X → G → X` (Section 1.1, lines 113–116). -/
def rightActionToHomeomorphMonoidHom {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] (β : X → G → X) (h1 : ∀ x : X, β x 1 = x)
    (hmul : ∀ (x : X) (g h : G), β (β x g) h = β x (g * h))
    (hcont : Continuous (Function.uncurry β)) : G →* (X ≃ₜ X) where
  toFun g :=
    { toFun := fun x ↦ β x g⁻¹
      invFun := fun y ↦ β y g
      left_inv := fun x ↦ by
        dsimp only
        rw [hmul, inv_mul_cancel, h1]
      right_inv := fun y ↦ by
        dsimp only
        rw [hmul, mul_inv_cancel, h1]
      continuous_toFun := hcont.comp (continuous_id.prodMk continuous_const)
      continuous_invFun := hcont.comp (continuous_id.prodMk continuous_const) }
  map_one' := by
    ext x
    change β x (1 : G)⁻¹ = x
    rw [inv_one]
    exact h1 x
  map_mul' g₁ g₂ := by
    ext x
    change β x (g₁ * g₂)⁻¹ = β (β x g₂⁻¹) g₁⁻¹
    rw [mul_inv_rev]
    exact (hmul x g₂⁻¹ g₁⁻¹).symm

@[simp, grind =]
theorem rightActionToHomeomorphMonoidHom_apply {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] (β : X → G → X) (h1 : ∀ x : X, β x 1 = x)
    (hmul : ∀ (x : X) (g h : G), β (β x g) h = β x (g * h))
    (hcont : Continuous (Function.uncurry β)) (g : G) (x : X) :
    rightActionToHomeomorphMonoidHom β h1 hmul hcont g x = β x g⁻¹ :=
  rfl

@[simp, grind =]
theorem rightActionToHomeomorphMonoidHom_symm_apply {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] (β : X → G → X) (h1 : ∀ x : X, β x 1 = x)
    (hmul : ∀ (x : X) (g h : G), β (β x g) h = β x (g * h))
    (hcont : Continuous (Function.uncurry β)) (g : G) (y : X) :
    (rightActionToHomeomorphMonoidHom β h1 hmul hcont g).symm y = β y g :=
  rfl

/-- Continuity of `rightActionToHomeomorphMonoidHom β h1 hmul hcont` into Arens's bilateral
compact-open topology when `G` is a topological group (Section 1.1, lines 113–116). -/
theorem continuous_rightActionToHomeomorphMonoidHom {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] (β : X → G → X) (h1 : ∀ x : X, β x 1 = x)
    (hmul : ∀ (x : X) (g h : G), β (β x g) h = β x (g * h))
    (hcont : Continuous (Function.uncurry β)) :
    Continuous (rightActionToHomeomorphMonoidHom β h1 hmul hcont) := by
  rw [Homeomorph.isInducing_bilateralEmbedding.continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hfst :
        Function.uncurry (fun g : G ↦
          (rightActionToHomeomorphMonoidHom β h1 hmul hcont g).bilateralEmbedding.1) =
        fun p : G × X ↦ β p.2 p.1⁻¹ := by
      ext ⟨g, x⟩
      simp [Homeomorph.bilateralEmbedding_fst]
    rw [hfst]
    exact hcont.comp (continuous_snd.prodMk continuous_fst.inv)
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hsnd :
        Function.uncurry (fun g : G ↦
          (rightActionToHomeomorphMonoidHom β h1 hmul hcont g).bilateralEmbedding.2) =
        fun p : G × X ↦ β p.2 p.1 := by
      ext ⟨g, x⟩
      simp [Homeomorph.bilateralEmbedding_snd]
    rw [hsnd]
    exact hcont.comp (continuous_snd.prodMk continuous_fst)

/-- The cotranslation `Z g h = rightActionToHomeomorphMonoidHom β h1 hmul hcont h` induced by a
continuous right action `β : X → G → X` (Section 1.1, lines 113–116). -/
theorem isCotranslation_cotranslationOfRightAction {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] (β : X → G → X) (h1 : ∀ x : X, β x 1 = x)
    (hmul : ∀ (x : X) (g h : G), β (β x g) h = β x (g * h))
    (hcont : Continuous (Function.uncurry β)) :
    IsCotranslation (cotranslationOfMonoidHom
      (rightActionToHomeomorphMonoidHom β h1 hmul hcont)) :=
  isCotranslation_cotranslationOfMonoidHom (rightActionToHomeomorphMonoidHom β h1 hmul hcont)

/-- Every cotranslation `Z : G → G → M` into a group satisfies `Z g 1 = 1`
(Section 3, Lemma 3.9). -/
theorem cotranslation_one_right {G M : Type*} [Group G] [Group M] {Z : G → G → M}
    (hZ : IsCotranslation Z) (g : G) : Z g 1 = 1 := by
  have h1 : Z g (1 * 1) = Z (1 * g) 1 * Z g 1 := hZ g 1 1
  rw [one_mul, one_mul] at h1
  exact mul_right_cancel (h1.symm.trans (one_mul _).symm)

/-- Every cotranslation `Z : G → G → M` into a group satisfies `(Z g h)⁻¹ = Z (h * g) h⁻¹`
(Section 3, Lemma 3.9). -/
theorem cotranslation_inv {G M : Type*} [Group G] [Group M] {Z : G → G → M}
    (hZ : IsCotranslation Z) (g h : G) : (Z g h)⁻¹ = Z (h * g) h⁻¹ := by
  have h1 : Z (h * g) h⁻¹ * Z g h = 1 := by
    rw [← hZ g h h⁻¹, inv_mul_cancel, cotranslation_one_right hZ]
  exact inv_eq_of_mul_eq_one_left h1

/-- Shifting `Z (h * g) k` via `Z (h * g) k = Z g (k * h) * (Z g h)⁻¹`. -/
theorem cotranslation_shift_left {G M : Type*} [Group G] [Group M] {Z : G → G → M}
    (hZ : IsCotranslation Z) (g h k : G) :
    Z (h * g) k = Z g (k * h) * (Z g h)⁻¹ := by
  rw [hZ g h k, mul_inv_cancel_right]

/-- Multiplying a cotranslation `Z` on the right by a commuting group homomorphism `γ : G →* M`
yields a cotranslation `W g h = Z g h * γ h` (Section 3, Proposition 3.10). -/
theorem IsCotranslation.mul_monoidHom {G M : Type*} [Group G] [Monoid M] {Z : G → G → M}
    (hZ : IsCotranslation Z) (γ : G →* M)
    (hcomm : ∀ g h k : G, γ k * Z g h = Z g h * γ k) :
    IsCotranslation (fun g h ↦ Z g h * γ h) := by
  intro g h k
  calc
    Z g (k * h) * γ (k * h) = (Z (h * g) k * Z g h) * (γ k * γ h) := by
      rw [hZ g h k, γ.map_mul]
    _ = Z (h * g) k * (Z g h * γ k) * γ h := by simp only [mul_assoc]
    _ = Z (h * g) k * (γ k * Z g h) * γ h := by rw [hcomm g h k]
    _ = (Z (h * g) k * γ k) * (Z g h * γ h) := by simp only [mul_assoc]

/-! ### 4. Forward vs. bilateral compact-open continuity for cotranslations -/

/-- For any cotranslation `Z : G → G → (X ≃ₜ X)` on a topological group `G`, continuity of
`Function.uncurry Z` into Arens's bilateral compact-open topology
(`Homeomorph.instTopologicalSpace`) is equivalent to continuity into
`Homeomorph.forwardCompactOpen`, because `(Z g h)⁻¹ = Z (h * g) h⁻¹`. -/
theorem continuous_cotranslation_bilateral_iff_forward {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] {Z : G → G → (X ≃ₜ X)}
    (hZ : IsCotranslation Z) :
    Continuous (Function.uncurry Z) ↔
      Continuous[instTopologicalSpaceProd, Homeomorph.forwardCompactOpen]
        (Function.uncurry Z) := by
  refine ⟨fun hcont ↦ @Continuous.comp _ _ _ _ Homeomorph.bilateralCompactOpen
      Homeomorph.forwardCompactOpen _ _ Homeomorph.continuous_id_bilateral_to_forward hcont,
    fun hfwd ↦ ?_⟩
  rw [Homeomorph.forwardCompactOpen_def] at hfwd
  rw [Homeomorph.isInducing_bilateralEmbedding.continuous_iff]
  have hcomp_fwd : Continuous (Homeomorph.toContinuousMap ∘ Function.uncurry Z) :=
    continuous_induced_rng.mp hfwd
  refine Continuous.prodMk ?_ ?_
  · have hfst : (fun p : G × G ↦ (Function.uncurry Z p).bilateralEmbedding.1) =
        Homeomorph.toContinuousMap ∘ Function.uncurry Z := by
      ext p x
      simp only [Homeomorph.bilateralEmbedding_fst, Homeomorph.toContinuousMap_apply,
        Function.comp_apply]
    rwa [hfst]
  · have hsnd : (fun p : G × G ↦ (Function.uncurry Z p).bilateralEmbedding.2) =
        (Homeomorph.toContinuousMap ∘ Function.uncurry Z) ∘
          (fun p : G × G ↦ (p.2 * p.1, p.2⁻¹)) := by
      ext ⟨g, h⟩ x
      simp only [Homeomorph.bilateralEmbedding_snd, Homeomorph.toContinuousMap_apply,
        Function.uncurry_apply_pair, Function.comp_apply]
      change ((Z g h)⁻¹ : X ≃ₜ X) x = Z (h * g) h⁻¹ x
      rw [cotranslation_inv hZ]
    rw [hsnd]
    exact hcomp_fwd.comp ((continuous_snd.mul continuous_fst).prodMk continuous_snd.inv)

end Papers.arxiv_2406_16887
