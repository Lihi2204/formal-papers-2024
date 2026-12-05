module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tamar Datuashvili, Osman Mucuk, Nazmiye Alemdar, Tunçar Şahan,
"From cssc-crossed modules to categorical groups", arXiv:2402.07286v1,
https://arxiv.org/abs/2402.07286v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Groupoid

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Categorical Groups (Coherent 2-Groups)

This module formalizes Section 2.1 of Datuashvili, Mucuk, Alemdar, and Şahan,
*From cssc-crossed modules to categorical groups* (`arXiv:2402.07286`).

A categorical group (coherent 2-group in the sense of Baez and Lauda) is a monoidal groupoid
`C` equipped with an object-level inverse `invObj : C → C` and isomorphisms
`leftInvIso x : invObj x ⊗ x ≅ 𝟙_ C` ($\varepsilon_x$) and
`rightInvIso x : x ⊗ invObj x ≅ 𝟙_ C` ($\delta_x$) satisfying the two zig-zag coherence
identities of Section 2.1.

We also develop:
- the opposite (tensor-inverse) morphism `invHom f : invObj x ⟶ invObj y` for `f : x ⟶ y`,
  satisfying `invHom (𝟙 x) = 𝟙 (invObj x)`, functoriality `invHom (f ≫ g) = invHom f ≫ invHom g`,
  and naturality with respect to `leftInvIso` and `rightInvIso`;
- special isomorphisms (`SpecialMorphism`), hom-set coherence (`IsCoherent`), weak special
  isomorphisms between morphisms (`IsWeakSpecialMorphIso`), and uniqueness of parallel
  weak special isomorphisms (`eq_of_special_comm`);
- strict morphisms of monoidal categories and categorical groups (`StrictMonoidalFunctor`,
  `StrictCatGroupFunctor`), preservation of opposite morphisms `T(-f) = -T(f)`, and the
  bundled category `CatGroupCat` of categorical groups;
- the morphism subsets `kerDom` ($\mathrm{Ker}\, d_0$) and `kerCod` ($\mathrm{Ker}\, d_1$),
  special-morphism kernels `kerDomSpecial` and `kerCodSpecial`, morphism isomorphism
  `IsMorphIso`, and Lemma 2.1 (`comm_of_mem_kerCodSpecial_of_mem_kerDomSpecial` and
  `comm_of_mem_kerCod_of_mem_kerDom`), showing that for $f \in \mathrm{Ker}\, d_1$ and
  $g \in \mathrm{Ker}\, d_0$ there is a weak special isomorphism $f \otimes g \approx g \otimes f$.

## Main declarations

- `Papers.arxiv_2402_07286.CategoricalGroup`: coherent categorical group structure on a monoidal
  groupoid.
- `Papers.arxiv_2402_07286.CategoricalGroup.invHom`: tensor-opposite morphism `-f : -x ⟶ -y`.
- `Papers.arxiv_2402_07286.CategoricalGroup.invHom_id`: `-1_x = 1_{-x}`.
- `Papers.arxiv_2402_07286.CategoricalGroup.invHom_comp`,
  `Papers.arxiv_2402_07286.CategoricalGroup.invHom_inv`.
- `Papers.arxiv_2402_07286.CategoricalGroup.leftInv_hom_naturality`,
  `Papers.arxiv_2402_07286.CategoricalGroup.rightInv_hom_naturality`: naturality
  `-f ⊗ₘ f ≈ 𝟙 (𝟙_ C)` and `f ⊗ₘ -f ≈ 𝟙 (𝟙_ C)`.
- `Papers.arxiv_2402_07286.CategoricalGroup.SpecialMorphism`,
  `Papers.arxiv_2402_07286.CategoricalGroup.IsCoherent`,
  `Papers.arxiv_2402_07286.CategoricalGroup.IsWeakSpecialMorphIso`,
  `Papers.arxiv_2402_07286.CategoricalGroup.eq_of_special_comm`: special isomorphisms, coherence,
  and uniqueness of parallel weak special isomorphisms.
- `Papers.arxiv_2402_07286.CategoricalGroup.StrictMonoidalFunctor`,
  `Papers.arxiv_2402_07286.CategoricalGroup.StrictCatGroupFunctor`,
  `Papers.arxiv_2402_07286.CategoricalGroup.StrictCatGroupFunctor.map_invHom`,
  `Papers.arxiv_2402_07286.CategoricalGroup.CatGroupCat`: strict morphisms and category of
  categorical groups.
- `Papers.arxiv_2402_07286.CategoricalGroup.ArrowObj`,
  `Papers.arxiv_2402_07286.CategoricalGroup.kerDom`,
  `Papers.arxiv_2402_07286.CategoricalGroup.kerCod`,
  `Papers.arxiv_2402_07286.CategoricalGroup.kerDomSpecial`,
  `Papers.arxiv_2402_07286.CategoricalGroup.kerCodSpecial`,
  `Papers.arxiv_2402_07286.CategoricalGroup.IsMorphIso`,
  `Papers.arxiv_2402_07286.CategoricalGroup.comm_of_mem_kerCodSpecial_of_mem_kerDomSpecial`,
  `Papers.arxiv_2402_07286.CategoricalGroup.comm_of_mem_kerCod_of_mem_kerDom`.

## Source correspondence

- `main.tex` Section 2.1:
  - Categorical group axioms, `invHom`, `-1_x = 1_{-x}`:
    `CategoricalGroup`, `invHom`, `invHom_id`, `leftInv_hom_naturality`,
    `rightInv_hom_naturality`.
  - Special morphisms, coherence, and uniqueness of weak special isomorphisms:
    `SpecialMorphism`, `IsCoherent`, `IsWeakSpecialMorphIso`, `eq_of_special_comm`.
  - Category of categorical groups with strict morphisms and $T(-f) = -T(f)$:
    `StrictMonoidalFunctor`, `StrictCatGroupFunctor`, `StrictCatGroupFunctor.map_invHom`,
    `CatGroupCat`.
  - Lemma 2.1:
    `comm_of_mem_kerCodSpecial_of_mem_kerDomSpecial`, `comm_of_mem_kerCod_of_mem_kerDom`.
-/

@[expose] public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

namespace Papers.arxiv_2402_07286

open CategoryTheory MonoidalCategory

/-- A coherent categorical group (coherent 2-group) on a monoidal groupoid `C` consists of
an object-level inverse `invObj x` ($-x$) for every `x : C` together with isomorphisms
`leftInvIso x : invObj x ⊗ x ≅ 𝟙_ C` ($\varepsilon_x$) and
`rightInvIso x : x ⊗ invObj x ≅ 𝟙_ C` ($\delta_x$) satisfying the two zig-zag triangle
identities. -/
class CategoricalGroup (C : Type u) [Groupoid.{v} C] [MonoidalCategory C] where
  /-- The inverse (opposite) object `-x` of an object `x`. -/
  invObj : C → C
  /-- Left inverse isomorphism $\varepsilon_x : (-x) \otimes x \cong \mathbb{1}$. -/
  leftInvIso : ∀ x : C, invObj x ⊗ x ≅ 𝟙_ C
  /-- Right inverse isomorphism $\delta_x : x \otimes (-x) \cong \mathbb{1}$. -/
  rightInvIso : ∀ x : C, x ⊗ invObj x ≅ 𝟙_ C
  /-- First zig-zag coherence diagram:
  `((rightInvIso x).inv ▷ x) ≫ (α_ x (invObj x) x).hom ≫ (x ◁ (leftInvIso x).hom) =
   (λ_ x).hom ≫ (ρ_ x).inv`. -/
  zigzag_left : ∀ x : C,
    ((rightInvIso x).inv ▷ x) ≫ (α_ x (invObj x) x).hom ≫ (x ◁ (leftInvIso x).hom) =
      (λ_ x).hom ≫ (ρ_ x).inv
  /-- Second zig-zag coherence diagram:
  `(invObj x ◁ (rightInvIso x).inv) ≫ (α_ (invObj x) x (invObj x)).inv ≫
    ((leftInvIso x).hom ▷ invObj x) = (ρ_ (invObj x)).hom ≫ (λ_ (invObj x)).inv`. -/
  zigzag_right : ∀ x : C,
    (invObj x ◁ (rightInvIso x).inv) ≫ (α_ (invObj x) x (invObj x)).inv ≫
      ((leftInvIso x).hom ▷ invObj x) = (ρ_ (invObj x)).hom ≫ (λ_ (invObj x)).inv

namespace CategoricalGroup

section Basic

variable {C : Type u} [Groupoid.{v} C] [MonoidalCategory C] [CategoricalGroup C]

/-- Right-whiskering cancellation in a categorical group: if `u ▷ y = v ▷ y`, then `u = v`. -/
private theorem eq_of_whiskerRight_eq {A B y : C} {u v : A ⟶ B} (huv : u ▷ y = v ▷ y) :
    u = v := by
  have h1 : (u ▷ y) ▷ invObj y = (v ▷ y) ▷ invObj y := congrArg (· ▷ invObj y) huv
  have h2 : u ▷ (y ⊗ invObj y) = v ▷ (y ⊗ invObj y) := by
    have hu := associator_naturality_left u y (invObj y)
    have hv := associator_naturality_left v y (invObj y)
    calc
      u ▷ (y ⊗ invObj y)
        = (α_ A y (invObj y)).inv ≫ (α_ A y (invObj y)).hom ≫ u ▷ (y ⊗ invObj y) := by
          rw [Iso.inv_hom_id_assoc]
      _ = (α_ A y (invObj y)).inv ≫ ((u ▷ y) ▷ invObj y) ≫ (α_ B y (invObj y)).hom := by
          rw [← hu]
      _ = (α_ A y (invObj y)).inv ≫ ((v ▷ y) ▷ invObj y) ≫ (α_ B y (invObj y)).hom := by
          rw [h1]
      _ = (α_ A y (invObj y)).inv ≫ (α_ A y (invObj y)).hom ≫ v ▷ (y ⊗ invObj y) := by
          rw [hv]
      _ = v ▷ (y ⊗ invObj y) := by
          rw [Iso.inv_hom_id_assoc]
  have h3 : u ▷ 𝟙_ C = v ▷ 𝟙_ C := by
    have hcomm : ∀ w : A ⟶ B,
        (A ◁ (rightInvIso y).inv) ≫ (w ▷ (y ⊗ invObj y)) ≫ (B ◁ (rightInvIso y).hom) =
          w ▷ 𝟙_ C := by
      intro w
      rw [← Category.assoc, whisker_exchange, Category.assoc, ← whiskerLeft_comp,
        Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
    rw [← hcomm u, h2, hcomm v]
  calc
    u = (ρ_ A).inv ≫ (u ▷ 𝟙_ C) ≫ (ρ_ B).hom := by
      rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
    _ = (ρ_ A).inv ≫ (v ▷ 𝟙_ C) ≫ (ρ_ B).hom := by rw [h3]
    _ = v := by rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The opposite (tensor-inverse) morphism `-f : invObj x ⟶ invObj y` of a morphism
`f : x ⟶ y` in a categorical group, defined via the zig-zag adjunction mate of `f⁻¹`. -/
def invHom {x y : C} (f : x ⟶ y) : invObj x ⟶ invObj y :=
  (ρ_ (invObj x)).inv ≫
  (invObj x ◁ (rightInvIso y).inv) ≫
  (α_ (invObj x) y (invObj y)).inv ≫
  ((invObj x ◁ Groupoid.inv f) ▷ invObj y) ≫
  ((leftInvIso x).hom ▷ invObj y) ≫
  (λ_ (invObj y)).hom

/-- Definitional unfolding of `invHom`. -/
theorem invHom_def {x y : C} (f : x ⟶ y) :
    invHom f =
      (ρ_ (invObj x)).inv ≫
      (invObj x ◁ (rightInvIso y).inv) ≫
      (α_ (invObj x) y (invObj y)).inv ≫
      ((invObj x ◁ Groupoid.inv f) ▷ invObj y) ≫
      ((leftInvIso x).hom ▷ invObj y) ≫
      (λ_ (invObj y)).hom :=
  rfl

/-- Functoriality on identities: `-1_x = 1_{-x}` for any object `x`. -/
@[simp]
theorem invHom_id (x : C) : invHom (𝟙 x) = 𝟙 (invObj x) := by
  rw [invHom_def, Groupoid.inv_eq_inv, IsIso.inv_id, whiskerLeft_id, id_whiskerRight,
    Category.id_comp]
  have h := zigzag_right x
  calc
    (ρ_ (invObj x)).inv ≫ (invObj x ◁ (rightInvIso x).inv) ≫
        (α_ (invObj x) x (invObj x)).inv ≫ ((leftInvIso x).hom ▷ invObj x) ≫
        (λ_ (invObj x)).hom
      = (ρ_ (invObj x)).inv ≫
        ((invObj x ◁ (rightInvIso x).inv) ≫ (α_ (invObj x) x (invObj x)).inv ≫
          ((leftInvIso x).hom ▷ invObj x)) ≫ (λ_ (invObj x)).hom := by
        simp only [Category.assoc]
    _ = (ρ_ (invObj x)).inv ≫ ((ρ_ (invObj x)).hom ≫ (λ_ (invObj x)).inv) ≫
          (λ_ (invObj x)).hom := by
        rw [h]
    _ = 𝟙 (invObj x) := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- Naturality of `leftInvIso` with respect to `invHom`:
`(invHom f ⊗ₘ f) ≫ (leftInvIso y).hom = (leftInvIso x).hom`. -/
theorem leftInv_hom_naturality {x y : C} (f : x ⟶ y) :
    (invHom f ⊗ₘ f) ≫ (leftInvIso y).hom = (leftInvIso x).hom := by
  have hinv : f ≫ Groupoid.inv f = 𝟙 x := Groupoid.comp_inv f
  have hzl := zigzag_left y
  have h2 : (invObj x ◁ f) ≫ (invHom f ▷ y) ≫ (leftInvIso y).hom =
      (leftInvIso x).hom := by
    rw [invHom_def]
    simp only [comp_whiskerRight, Category.assoc]
    have hlam : ((λ_ (invObj y)).hom ▷ y) ≫ (leftInvIso y).hom =
        (α_ (𝟙_ C) (invObj y) y).hom ≫ (𝟙_ C ◁ (leftInvIso y).hom) ≫ (λ_ (𝟙_ C)).hom := by
      have h1 : (λ_ (invObj y)).hom ▷ y =
          (α_ (𝟙_ C) (invObj y) y).hom ≫ (λ_ (invObj y ⊗ y)).hom := by
        monoidal_coherence
      rw [h1, Category.assoc, leftUnitor_naturality]
    rw [hlam]
    have hnat1 : (((leftInvIso x).hom ▷ invObj y) ▷ y) ≫ (α_ (𝟙_ C) (invObj y) y).hom =
        (α_ (invObj x ⊗ x) (invObj y) y).hom ≫ ((leftInvIso x).hom ▷ (invObj y ⊗ y)) :=
      associator_naturality_left (leftInvIso x).hom (invObj y) y
    rw [← Category.assoc _ (α_ _ _ _).hom, hnat1, Category.assoc]
    have hnat2 : ((leftInvIso x).hom ▷ (invObj y ⊗ y)) ≫ (𝟙_ C ◁ (leftInvIso y).hom) =
        ((invObj x ⊗ x) ◁ (leftInvIso y).hom) ≫ ((leftInvIso x).hom ▷ 𝟙_ C) :=
      (whisker_exchange (leftInvIso x).hom (leftInvIso y).hom).symm
    rw [← Category.assoc ((leftInvIso x).hom ▷ _), hnat2, Category.assoc]
    have hnat3 : (((invObj x ◁ Groupoid.inv f) ▷ invObj y) ▷ y) ≫
        (α_ (invObj x ⊗ x) (invObj y) y).hom =
        (α_ (invObj x ⊗ y) (invObj y) y).hom ≫
          ((invObj x ◁ Groupoid.inv f) ▷ (invObj y ⊗ y)) :=
      associator_naturality_left (invObj x ◁ Groupoid.inv f) (invObj y) y
    rw [← Category.assoc _ (α_ _ _ _).hom, hnat3, Category.assoc]
    have hnat4 : ((invObj x ◁ Groupoid.inv f) ▷ (invObj y ⊗ y)) ≫
        ((invObj x ⊗ x) ◁ (leftInvIso y).hom) =
        ((invObj x ⊗ y) ◁ (leftInvIso y).hom) ≫ ((invObj x ◁ Groupoid.inv f) ▷ 𝟙_ C) :=
      (whisker_exchange (invObj x ◁ Groupoid.inv f) (leftInvIso y).hom).symm
    rw [← Category.assoc ((invObj x ◁ Groupoid.inv f) ▷ _), hnat4, Category.assoc]
    have hpent : ((α_ (invObj x) y (invObj y)).inv ▷ y) ≫ (α_ (invObj x ⊗ y) (invObj y) y).hom =
        (α_ (invObj x) (y ⊗ invObj y) y).hom ≫
        (invObj x ◁ (α_ y (invObj y) y).hom) ≫
        (α_ (invObj x) y (invObj y ⊗ y)).inv := by
      monoidal_coherence
    rw [← Category.assoc _ (α_ (invObj x ⊗ y) _ _).hom, hpent]
    simp only [Category.assoc]
    have hnat5 : (α_ (invObj x) y (invObj y ⊗ y)).inv ≫ ((invObj x ⊗ y) ◁ (leftInvIso y).hom) =
        (invObj x ◁ (y ◁ (leftInvIso y).hom)) ≫ (α_ (invObj x) y (𝟙_ C)).inv :=
      (associator_inv_naturality_right (invObj x) y (leftInvIso y).hom).symm
    rw [← Category.assoc (α_ (invObj x) y _).inv, hnat5, Category.assoc]
    have hnat6 : ((invObj x ◁ (rightInvIso y).inv) ▷ y) ≫
        (α_ (invObj x) (y ⊗ invObj y) y).hom =
        (α_ (invObj x) (𝟙_ C) y).hom ≫ (invObj x ◁ ((rightInvIso y).inv ▷ y)) :=
      associator_naturality_middle (invObj x) (rightInvIso y).inv y
    rw [← Category.assoc ((invObj x ◁ (rightInvIso y).inv) ▷ y), hnat6, Category.assoc]
    have hzig : (invObj x ◁ ((rightInvIso y).inv ▷ y)) ≫
        (invObj x ◁ (α_ y (invObj y) y).hom) ≫
        (invObj x ◁ (y ◁ (leftInvIso y).hom)) =
        invObj x ◁ ((λ_ y).hom ≫ (ρ_ y).inv) := by
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, hzl]
    have hstep : ((ρ_ (invObj x)).inv ▷ y) ≫
        (α_ (invObj x) (𝟙_ C) y).hom ≫
        (invObj x ◁ ((rightInvIso y).inv ▷ y)) ≫
        (invObj x ◁ (α_ y (invObj y) y).hom) ≫
        (invObj x ◁ (y ◁ (leftInvIso y).hom)) ≫
        (α_ (invObj x) y (𝟙_ C)).inv =
        (ρ_ (invObj x ⊗ y)).inv := by
      calc
        ((ρ_ (invObj x)).inv ▷ y) ≫ (α_ (invObj x) (𝟙_ C) y).hom ≫
            (invObj x ◁ ((rightInvIso y).inv ▷ y)) ≫
            (invObj x ◁ (α_ y (invObj y) y).hom) ≫
            (invObj x ◁ (y ◁ (leftInvIso y).hom)) ≫ (α_ (invObj x) y (𝟙_ C)).inv
          = ((ρ_ (invObj x)).inv ▷ y) ≫ (α_ (invObj x) (𝟙_ C) y).hom ≫
            ((invObj x ◁ ((rightInvIso y).inv ▷ y)) ≫
              (invObj x ◁ (α_ y (invObj y) y).hom) ≫
              (invObj x ◁ (y ◁ (leftInvIso y).hom))) ≫ (α_ (invObj x) y (𝟙_ C)).inv := by
            simp only [Category.assoc]
        _ = ((ρ_ (invObj x)).inv ▷ y) ≫ (α_ (invObj x) (𝟙_ C) y).hom ≫
            (invObj x ◁ ((λ_ y).hom ≫ (ρ_ y).inv)) ≫ (α_ (invObj x) y (𝟙_ C)).inv := by
            rw [hzig]
        _ = (ρ_ (invObj x ⊗ y)).inv := by
            rw [whiskerLeft_comp]
            monoidal_coherence
    calc
      (invObj x ◁ f) ≫ ((ρ_ (invObj x)).inv ▷ y) ≫
          (α_ (invObj x) (𝟙_ C) y).hom ≫
          (invObj x ◁ ((rightInvIso y).inv ▷ y)) ≫
          (invObj x ◁ (α_ y (invObj y) y).hom) ≫
          (invObj x ◁ (y ◁ (leftInvIso y).hom)) ≫
          (α_ (invObj x) y (𝟙_ C)).inv ≫
          ((invObj x ◁ Groupoid.inv f) ▷ 𝟙_ C) ≫
          ((leftInvIso x).hom ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom
        = (invObj x ◁ f) ≫
          (((ρ_ (invObj x)).inv ▷ y) ≫
            (α_ (invObj x) (𝟙_ C) y).hom ≫
            (invObj x ◁ ((rightInvIso y).inv ▷ y)) ≫
            (invObj x ◁ (α_ y (invObj y) y).hom) ≫
            (invObj x ◁ (y ◁ (leftInvIso y).hom)) ≫
            (α_ (invObj x) y (𝟙_ C)).inv) ≫
          ((invObj x ◁ Groupoid.inv f) ▷ 𝟙_ C) ≫
          ((leftInvIso x).hom ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
          simp only [Category.assoc]
      _ = (invObj x ◁ f) ≫ (ρ_ (invObj x ⊗ y)).inv ≫
          ((invObj x ◁ Groupoid.inv f) ▷ 𝟙_ C) ≫
          ((leftInvIso x).hom ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
          rw [hstep]
      _ = (invObj x ◁ f) ≫ (invObj x ◁ Groupoid.inv f) ≫
          (leftInvIso x).hom ≫ (ρ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom := by
          rw [← rightUnitor_inv_naturality_assoc, ← rightUnitor_inv_naturality_assoc]
      _ = (leftInvIso x).hom := by
          rw [← whiskerLeft_comp_assoc, hinv, whiskerLeft_id, Category.id_comp]
          have hlr : (ρ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
            monoidal_coherence
          rw [hlr, Category.comp_id]
  simpa [tensorHom_def', Category.assoc] using h2

private theorem rightInvIso_whiskerRight (z : C) :
    (rightInvIso z).hom ▷ z =
      (α_ z (invObj z) z).hom ≫ (z ◁ (leftInvIso z).hom) ≫ (ρ_ z).hom ≫ (λ_ z).inv := by
  have h := zigzag_left z
  calc
    (rightInvIso z).hom ▷ z
      = ((rightInvIso z).hom ▷ z) ≫ ((λ_ z).hom ≫ (ρ_ z).inv) ≫ (ρ_ z).hom ≫ (λ_ z).inv := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
    _ = ((rightInvIso z).hom ▷ z) ≫
        (((rightInvIso z).inv ▷ z) ≫ (α_ z (invObj z) z).hom ≫ (z ◁ (leftInvIso z).hom)) ≫
        (ρ_ z).hom ≫ (λ_ z).inv := by
        rw [← h]
    _ = (((rightInvIso z).hom ▷ z) ≫ ((rightInvIso z).inv ▷ z)) ≫
        (α_ z (invObj z) z).hom ≫ (z ◁ (leftInvIso z).hom) ≫ (ρ_ z).hom ≫ (λ_ z).inv := by
        simp only [Category.assoc]
    _ = (α_ z (invObj z) z).hom ≫ (z ◁ (leftInvIso z).hom) ≫ (ρ_ z).hom ≫ (λ_ z).inv := by
        rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- Naturality of `rightInvIso` with respect to `invHom`:
`(f ⊗ₘ invHom f) ≫ (rightInvIso y).hom = (rightInvIso x).hom`. -/
theorem rightInv_hom_naturality {x y : C} (f : x ⟶ y) :
    (f ⊗ₘ invHom f) ≫ (rightInvIso y).hom = (rightInvIso x).hom := by
  apply eq_of_whiskerRight_eq (y := y)
  rw [← cancel_epi ((x ⊗ invObj x) ◁ f)]
  have hright : ((x ⊗ invObj x) ◁ f) ≫ ((rightInvIso x).hom ▷ y) =
      ((rightInvIso x).hom ▷ x) ≫ (𝟙_ C ◁ f) :=
    whisker_exchange (rightInvIso x).hom f
  rw [hright, rightInvIso_whiskerRight x, comp_whiskerRight, ← Category.assoc]
  have hleft : ((x ⊗ invObj x) ◁ f) ≫ ((f ⊗ₘ invHom f) ▷ y) = (f ⊗ₘ invHom f) ⊗ₘ f :=
    (tensorHom_def' (f ⊗ₘ invHom f) f).symm
  rw [hleft, rightInvIso_whiskerRight y]
  have hassoc : ((f ⊗ₘ invHom f) ⊗ₘ f) ≫ (α_ y (invObj y) y).hom =
      (α_ x (invObj x) x).hom ≫ (f ⊗ₘ (invHom f ⊗ₘ f)) :=
    associator_naturality f (invHom f) f
  rw [← Category.assoc _ (α_ y (invObj y) y).hom, hassoc, Category.assoc]
  have hmid : (f ⊗ₘ (invHom f ⊗ₘ f)) ≫ (y ◁ (leftInvIso y).hom) =
      (x ◁ (leftInvIso x).hom) ≫ (f ▷ 𝟙_ C) := by
    calc
      (f ⊗ₘ (invHom f ⊗ₘ f)) ≫ (y ◁ (leftInvIso y).hom)
        = (f ▷ (invObj x ⊗ x)) ≫ (y ◁ (invHom f ⊗ₘ f)) ≫ (y ◁ (leftInvIso y).hom) := by
          rw [tensorHom_def, Category.assoc]
      _ = (f ▷ (invObj x ⊗ x)) ≫ (y ◁ (leftInvIso x).hom) := by
          rw [← whiskerLeft_comp, leftInv_hom_naturality]
      _ = (x ◁ (leftInvIso x).hom) ≫ (f ▷ 𝟙_ C) :=
          (whisker_exchange f (leftInvIso x).hom).symm
  rw [← Category.assoc (f ⊗ₘ _), hmid, Category.assoc]
  simp only [Category.assoc]
  congr 1
  congr 1
  rw [rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality]

/-- Uniqueness of the morphism `g : invObj x ⟶ invObj y` satisfying the left-inverse naturality
`(g ⊗ₘ f) ≫ (leftInvIso y).hom = (leftInvIso x).hom`. -/
theorem eq_invHom_of_leftInv {x y : C} {f : x ⟶ y} {g : invObj x ⟶ invObj y}
    (hg : (g ⊗ₘ f) ≫ (leftInvIso y).hom = (leftInvIso x).hom) : g = invHom f := by
  have h1 : (g ⊗ₘ f) ≫ (leftInvIso y).hom = (invHom f ⊗ₘ f) ≫ (leftInvIso y).hom := by
    rw [hg, leftInv_hom_naturality]
  have h2 : g ⊗ₘ f = invHom f ⊗ₘ f := (cancel_mono (leftInvIso y).hom).mp h1
  have h3 : g ▷ x = invHom f ▷ x := by
    have hg' : (g ▷ x) ≫ (invObj y ◁ f) = (invHom f ▷ x) ≫ (invObj y ◁ f) := by
      simpa [tensorHom_def] using h2
    exact (cancel_mono (invObj y ◁ f)).mp hg'
  exact eq_of_whiskerRight_eq h3

/-- Functoriality of `invHom` on composition: `-(f ≫ g) = (-f) ≫ (-g)`. -/
@[simp]
theorem invHom_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    invHom (f ≫ g) = invHom f ≫ invHom g := by
  symm
  apply eq_invHom_of_leftInv
  rw [← tensorHom_comp_tensorHom, Category.assoc, leftInv_hom_naturality, leftInv_hom_naturality]

/-- `invHom` commutes with groupoid inversion: `invHom (inv f) = inv (invHom f)`. -/
@[simp]
theorem invHom_inv {x y : C} (f : x ⟶ y) :
    invHom (inv f) = inv (invHom f) := by
  have hcomp : invHom f ≫ invHom (inv f) = 𝟙 (invObj x) := by
    rw [← invHom_comp, IsIso.hom_inv_id, invHom_id]
  calc
    invHom (inv f)
      = 𝟙 (invObj y) ≫ invHom (inv f) := (Category.id_comp _).symm
    _ = (inv (invHom f) ≫ invHom f) ≫ invHom (inv f) := by
        rw [IsIso.inv_hom_id]
    _ = inv (invHom f) ≫ (invHom f ≫ invHom (inv f)) := Category.assoc _ _ _
    _ = inv (invHom f) := by rw [hcomp, Category.comp_id]

end Basic

section SpecialMorphisms

variable {C : Type u} [Groupoid.{v} C] [MonoidalCategory C] [CategoricalGroup C]

/-- Inductive family of **special isomorphisms** in a categorical group `C`:
generated by the structural isomorphisms $\alpha, \lambda, \rho, \varepsilon, \delta$,
identities, inverses, compositions, and tensor products. -/
inductive SpecialMorphism : {x y : C} → (x ⟶ y) → Prop
  | id (x : C) : SpecialMorphism (𝟙 x)
  | assoc (x y z : C) : SpecialMorphism (α_ x y z).hom
  | leftUnitor (x : C) : SpecialMorphism (λ_ x).hom
  | rightUnitor (x : C) : SpecialMorphism (ρ_ x).hom
  | leftInv (x : C) : SpecialMorphism (leftInvIso x).hom
  | rightInv (x : C) : SpecialMorphism (rightInvIso x).hom
  | inv {x y : C} {f : x ⟶ y} : SpecialMorphism f → SpecialMorphism (Groupoid.inv f)
  | comp {x y z : C} {f : x ⟶ y} {g : y ⟶ z} :
      SpecialMorphism f → SpecialMorphism g → SpecialMorphism (f ≫ g)
  | tensor {x₁ y₁ x₂ y₂ : C} {f : x₁ ⟶ y₁} {g : x₂ ⟶ y₂} :
      SpecialMorphism f → SpecialMorphism g → SpecialMorphism (f ⊗ₘ g)

/-- Inversion of an isomorphism whose forward map is a special morphism is a special morphism. -/
theorem specialMorphism_iso_inv {x y : C} (e : x ≅ y) (he : SpecialMorphism e.hom) :
    SpecialMorphism e.inv := by
  have h : e.inv = Groupoid.inv e.hom := by
    rw [Groupoid.inv_eq_inv]
    exact IsIso.eq_inv_of_hom_inv_id e.hom_inv_id
  rw [h]
  exact SpecialMorphism.inv he

end SpecialMorphisms

/-- Coherence for special isomorphisms in a categorical group:
every two parallel special isomorphisms are equal. -/
class IsCoherent (C : Type u) [Groupoid.{v} C] [MonoidalCategory C] [CategoricalGroup C] :
    Prop where
  /-- Parallel special morphisms coincide. -/
  special_eq : ∀ {x y : C} {f g : x ⟶ y},
    SpecialMorphism f → SpecialMorphism g → f = g

/-- Unfolding lemma for `IsCoherent`. -/
@[simp]
theorem isCoherent_iff (C : Type u) [Groupoid.{v} C] [MonoidalCategory C] [CategoricalGroup C] :
    IsCoherent C ↔ ∀ {x y : C} {f g : x ⟶ y}, SpecialMorphism f → SpecialMorphism g → f = g :=
  ⟨fun h => h.special_eq, fun h => ⟨h⟩⟩

/-- Uniqueness of parallel **weak special isomorphisms** in a coherent categorical group:
if `f, g : x ⟶ y` satisfy `f ≫ θ₁ = θ₀ ≫ g` for special endomorphisms `θ₀ : x ⟶ x` and
`θ₁ : y ⟶ y`, then `f = g`. -/
theorem eq_of_special_comm {C : Type u} [Groupoid.{v} C] [MonoidalCategory C] [CategoricalGroup C]
    [IsCoherent C] {x y : C} {f g : x ⟶ y} {θ₀ : x ⟶ x} {θ₁ : y ⟶ y}
    (h₀ : SpecialMorphism θ₀) (h₁ : SpecialMorphism θ₁) (hcomm : f ≫ θ₁ = θ₀ ≫ g) :
    f = g := by
  have hθ₀ : θ₀ = 𝟙 x := IsCoherent.special_eq h₀ (SpecialMorphism.id x)
  have hθ₁ : θ₁ = 𝟙 y := IsCoherent.special_eq h₁ (SpecialMorphism.id y)
  rw [hθ₀, hθ₁, Category.comp_id, Category.id_comp] at hcomm
  exact hcomm

/-- Strict monoidal functor between monoidal categories:
preserves tensor products, unit, associators, and unitors on the nose. -/
structure StrictMonoidalFunctor (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] where
  /-- Underlying functor. -/
  toFunctor : C ⥤ D
  /-- Strict preservation of the tensor product on objects. -/
  map_tensorObj : ∀ x y : C, toFunctor.obj (x ⊗ y) = toFunctor.obj x ⊗ toFunctor.obj y
  /-- Strict preservation of the unit object. -/
  map_tensorUnit : toFunctor.obj (𝟙_ C) = 𝟙_ D
  /-- Strict preservation of the tensor product on morphisms. -/
  map_tensorHom : ∀ {x₁ y₁ x₂ y₂ : C} (f : x₁ ⟶ y₁) (g : x₂ ⟶ y₂),
    toFunctor.map (f ⊗ₘ g) =
      eqToHom (map_tensorObj x₁ x₂) ≫ (toFunctor.map f ⊗ₘ toFunctor.map g) ≫
        eqToHom (map_tensorObj y₁ y₂).symm
  /-- Strict preservation of the associator. -/
  map_associator : ∀ x y z : C,
    toFunctor.map (α_ x y z).hom =
      eqToHom (by rw [map_tensorObj, map_tensorObj]) ≫
      (α_ (toFunctor.obj x) (toFunctor.obj y) (toFunctor.obj z)).hom ≫
      eqToHom (by rw [map_tensorObj, map_tensorObj])
  /-- Strict preservation of the left unitor. -/
  map_leftUnitor : ∀ x : C,
    toFunctor.map (λ_ x).hom =
      eqToHom (by rw [map_tensorObj, map_tensorUnit]) ≫ (λ_ (toFunctor.obj x)).hom
  /-- Strict preservation of the right unitor. -/
  map_rightUnitor : ∀ x : C,
    toFunctor.map (ρ_ x).hom =
      eqToHom (by rw [map_tensorObj, map_tensorUnit]) ≫ (ρ_ (toFunctor.obj x)).hom

@[ext]
theorem StrictMonoidalFunctor.ext {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    {F G : StrictMonoidalFunctor C D} (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F; cases G; cases h; rfl

/-- A strict morphism of categorical groups also strictly preserves the chosen inverses
`invObj`, `leftInvIso`, and `rightInvIso`. -/
structure StrictCatGroupFunctor (C : Type u₁) [Groupoid.{v₁} C] [MonoidalCategory C]
    [CategoricalGroup C] (D : Type u₂) [Groupoid.{v₂} D] [MonoidalCategory D]
    [CategoricalGroup D] extends StrictMonoidalFunctor C D where
  /-- Strict preservation of opposite objects. -/
  map_invObj : ∀ x : C, toFunctor.obj (invObj x) = invObj (toFunctor.obj x)
  /-- Strict preservation of the left inverse isomorphism. -/
  map_leftInv : ∀ x : C,
    toFunctor.map (leftInvIso x).hom =
      eqToHom (by rw [map_tensorObj, map_invObj]) ≫ (leftInvIso (toFunctor.obj x)).hom ≫
        eqToHom map_tensorUnit.symm
  /-- Strict preservation of the right inverse isomorphism. -/
  map_rightInv : ∀ x : C,
    toFunctor.map (rightInvIso x).hom =
      eqToHom (by rw [map_tensorObj, map_invObj]) ≫ (rightInvIso (toFunctor.obj x)).hom ≫
        eqToHom map_tensorUnit.symm

@[ext]
theorem StrictCatGroupFunctor.ext {C : Type u₁} [Groupoid.{v₁} C] [MonoidalCategory C]
    [CategoricalGroup C] {D : Type u₂} [Groupoid.{v₂} D] [MonoidalCategory D]
    [CategoricalGroup D] {F G : StrictCatGroupFunctor C D}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  rcases F with ⟨F₀, h1, h2, h3⟩
  rcases G with ⟨G₀, g1, g2, g3⟩
  have h₀ : F₀ = G₀ := StrictMonoidalFunctor.ext h
  cases h₀
  rfl

/-- Identity strict morphism of categorical groups. -/
def StrictCatGroupFunctor.id (C : Type u) [Groupoid.{v} C] [MonoidalCategory C]
    [CategoricalGroup C] : StrictCatGroupFunctor C C where
  toFunctor := 𝟭 C
  map_tensorObj _ _ := rfl
  map_tensorUnit := rfl
  map_tensorHom _ _ := by simp
  map_associator _ _ _ := by simp
  map_leftUnitor _ := by simp
  map_rightUnitor _ := by simp
  map_invObj _ := rfl
  map_leftInv _ := by simp
  map_rightInv _ := by simp

private theorem eqToHom_comp_eqToHom_cast {C : Type u} [Category.{v} C]
    {a b c : C} (h₁ : a = b) (h₂ : b = c) :
    eqToHom h₁ ≫ eqToHom h₂ = eqToHom (h₁.trans h₂) :=
  eqToHom_trans h₁ h₂

/-- Composition of strict morphisms of categorical groups. -/
def StrictCatGroupFunctor.comp {C : Type u₁} [Groupoid.{v₁} C] [MonoidalCategory C]
    [CategoricalGroup C] {D : Type u₂} [Groupoid.{v₂} D] [MonoidalCategory D]
    [CategoricalGroup D] {E : Type u₃} [Groupoid.{v₃} E] [MonoidalCategory E]
    [CategoricalGroup E] (G : StrictCatGroupFunctor D E) (F : StrictCatGroupFunctor C D) :
    StrictCatGroupFunctor C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  map_tensorObj x y := by
    change G.toFunctor.obj (F.toFunctor.obj (x ⊗ y)) =
      G.toFunctor.obj (F.toFunctor.obj x) ⊗ G.toFunctor.obj (F.toFunctor.obj y)
    rw [F.map_tensorObj, G.map_tensorObj]
  map_tensorUnit := by
    change G.toFunctor.obj (F.toFunctor.obj (𝟙_ C)) = 𝟙_ E
    rw [F.map_tensorUnit, G.map_tensorUnit]
  map_tensorHom {x₁ y₁ x₂ y₂} f g := by
    change G.toFunctor.map (F.toFunctor.map (f ⊗ₘ g)) = _
    rw [F.map_tensorHom, G.toFunctor.map_comp, G.toFunctor.map_comp, G.map_tensorHom]
    simp only [eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Functor.comp_map]
  map_associator x y z := by
    change G.toFunctor.map (F.toFunctor.map (α_ x y z).hom) = _
    rw [F.map_associator, G.toFunctor.map_comp, G.toFunctor.map_comp, G.map_associator]
    simp only [eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Functor.comp_obj]
  map_leftUnitor x := by
    change G.toFunctor.map (F.toFunctor.map (λ_ x).hom) = _
    rw [F.map_leftUnitor, G.toFunctor.map_comp, G.map_leftUnitor]
    simp only [eqToHom_map, eqToHom_trans_assoc, Functor.comp_obj]
  map_rightUnitor x := by
    change G.toFunctor.map (F.toFunctor.map (ρ_ x).hom) = _
    rw [F.map_rightUnitor, G.toFunctor.map_comp, G.map_rightUnitor]
    simp only [eqToHom_map, eqToHom_trans_assoc, Functor.comp_obj]
  map_invObj x := by
    change G.toFunctor.obj (F.toFunctor.obj (invObj x)) =
      invObj (G.toFunctor.obj (F.toFunctor.obj x))
    rw [F.map_invObj, G.map_invObj]
  map_leftInv x := by
    change G.toFunctor.map (F.toFunctor.map (leftInvIso x).hom) = _
    rw [F.map_leftInv, G.toFunctor.map_comp, G.toFunctor.map_comp, G.map_leftInv]
    simp only [eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Functor.comp_obj]
  map_rightInv x := by
    change G.toFunctor.map (F.toFunctor.map (rightInvIso x).hom) = _
    rw [F.map_rightInv, G.toFunctor.map_comp, G.toFunctor.map_comp, G.map_rightInv]
    simp only [eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Functor.comp_obj]

/-- Bundled category of categorical groups and strict morphisms of categorical groups. -/
structure CatGroupCat : Type (max u v + 1) where
  /-- Underlying categorical group carrier. -/
  carrier : Type u
  /-- Groupoid instance on carrier. -/
  [instGroupoid : Groupoid.{v} carrier]
  /-- Monoidal category instance on carrier. -/
  [instMonoidal : MonoidalCategory carrier]
  /-- Categorical group instance on carrier. -/
  [instCatGroup : CategoricalGroup carrier]

attribute [local instance] CatGroupCat.instGroupoid CatGroupCat.instMonoidal
  CatGroupCat.instCatGroup

instance : CategoryTheory.Category CatGroupCat.{v, u} where
  Hom C D := StrictCatGroupFunctor C.carrier D.carrier
  id C := StrictCatGroupFunctor.id C.carrier
  comp F G := G.comp F
  id_comp _ := StrictCatGroupFunctor.ext (Functor.id_comp _)
  comp_id _ := StrictCatGroupFunctor.ext (Functor.comp_id _)
  assoc _ _ _ := StrictCatGroupFunctor.ext (Functor.assoc _ _ _).symm

private theorem eqToHom_whiskerRight {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    {a b c : D} (h : a = b) :
    eqToHom h ▷ c = eqToHom (congrArg (· ⊗ c) h) := by
  subst h
  simp

/-- A strict morphism of categorical groups preserves `invHom` strictly up to `eqToHom`
along `map_invObj`: $T(-f) = -T(f)$. -/
theorem StrictCatGroupFunctor.map_invHom {C : Type u₁} {D : Type u₂}
    [Groupoid.{v₁} C] [MonoidalCategory C] [CategoricalGroup C]
    [Groupoid.{v₂} D] [MonoidalCategory D] [CategoricalGroup D]
    (T : StrictCatGroupFunctor C D) {x y : C} (f : x ⟶ y) :
    T.toFunctor.map (invHom f) =
      eqToHom (T.map_invObj x) ≫ invHom (T.toFunctor.map f) ≫ eqToHom (T.map_invObj y).symm := by
  let hx : T.toFunctor.obj (invObj x ⊗ x) = invObj (T.toFunctor.obj x) ⊗ T.toFunctor.obj x := by
    rw [T.map_tensorObj, T.map_invObj]
  let hy : T.toFunctor.obj (invObj y ⊗ y) = invObj (T.toFunctor.obj y) ⊗ T.toFunctor.obj y := by
    rw [T.map_tensorObj, T.map_invObj]
  let g : invObj (T.toFunctor.obj x) ⟶ invObj (T.toFunctor.obj y) :=
    eqToHom (T.map_invObj x).symm ≫ T.toFunctor.map (invHom f) ≫ eqToHom (T.map_invObj y)
  have hg : g = invHom (T.toFunctor.map f) := by
    apply eq_invHom_of_leftInv
    have htensor : g ⊗ₘ T.toFunctor.map f =
        eqToHom hx.symm ≫ T.toFunctor.map (invHom f ⊗ₘ f) ≫ eqToHom hy := by
      rw [T.map_tensorHom]
      have h1 : g ⊗ₘ T.toFunctor.map f =
          (eqToHom (T.map_invObj x).symm ▷ T.toFunctor.obj x) ≫
          (T.toFunctor.map (invHom f) ⊗ₘ T.toFunctor.map f) ≫
          (eqToHom (T.map_invObj y) ▷ T.toFunctor.obj y) := by
        simp only [g, tensorHom_def, comp_whiskerRight, Category.assoc]
        congr 2
        exact (whisker_exchange (eqToHom (T.map_invObj y)) (T.toFunctor.map f)).symm
      rw [h1, eqToHom_whiskerRight, eqToHom_whiskerRight]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rw [htensor]
    have hnat' : T.toFunctor.map (invHom f ⊗ₘ f) ≫ T.toFunctor.map (leftInvIso y).hom =
        T.toFunctor.map (leftInvIso x).hom := by
      rw [← Functor.map_comp, leftInv_hom_naturality]
    rw [T.map_leftInv, T.map_leftInv] at hnat'
    have hstep := congrArg (fun k => eqToHom hx.symm ≫ k ≫ eqToHom T.map_tensorUnit) hnat'
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.comp_id, Category.id_comp] using hstep
  calc
    T.toFunctor.map (invHom f)
      = eqToHom (T.map_invObj x) ≫ g ≫ eqToHom (T.map_invObj y).symm := by
        simp only [g, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    _ = eqToHom (T.map_invObj x) ≫ invHom (T.toFunctor.map f) ≫
          eqToHom (T.map_invObj y).symm := by
        rw [hg]

/-- Bundled arrow of a category `C`, representing an element of $C_1$. -/
@[ext]
structure ArrowObj (C : Type u) [Category.{v} C] where
  /-- Domain object $d_0(f)$. -/
  dom : C
  /-- Codomain object $d_1(f)$. -/
  cod : C
  /-- Underlying morphism $f : d_0(f) \to d_1(f)$. -/
  hom : dom ⟶ cod

section Kernels

variable {C : Type u} [Groupoid.{v} C] [MonoidalCategory C]

/-- The subset $\mathrm{Ker}\, d_0 = \{f \in C_1 \mid d_0(f) \cong \mathbb{1}\}$ of morphisms
whose domain is isomorphic to the monoidal unit. -/
def kerDom : Set (ArrowObj C) :=
  {f | Nonempty (f.dom ≅ 𝟙_ C)}

/-- The subset $\mathrm{Ker}\, d_1 = \{f \in C_1 \mid d_1(f) \cong \mathbb{1}\}$ of morphisms
whose codomain is isomorphic to the monoidal unit. -/
def kerCod : Set (ArrowObj C) :=
  {f | Nonempty (f.cod ≅ 𝟙_ C)}

/-- Definitional unfolding of `kerDom`. -/
@[simp]
theorem mem_kerDom_iff (f : ArrowObj C) :
    f ∈ kerDom (C := C) ↔ Nonempty (f.dom ≅ 𝟙_ C) :=
  Iff.rfl

/-- Definitional unfolding of `kerCod`. -/
@[simp]
theorem mem_kerCod_iff (f : ArrowObj C) :
    f ∈ kerCod (C := C) ↔ Nonempty (f.cod ≅ 𝟙_ C) :=
  Iff.rfl

/-- An isomorphism between two morphisms `f : x ⟶ x'` and `g : y ⟶ y'` in `C` consists of
isomorphisms `θ₀ : x ≅ y` and `θ₁ : x' ≅ y'` such that `f ≫ θ₁.hom = θ₀.hom ≫ g`. -/
def IsMorphIso {D : Type u} [Category.{v} D] {x x' y y' : D} (f : x ⟶ x') (g : y ⟶ y') : Prop :=
  ∃ (θ₀ : x ≅ y) (θ₁ : x' ≅ y'), f ≫ θ₁.hom = θ₀.hom ≫ g

/-- Definitional unfolding of `IsMorphIso`. -/
theorem isMorphIso_def {D : Type u} [Category.{v} D] {x x' y y' : D}
    (f : x ⟶ x') (g : y ⟶ y') :
    IsMorphIso f g ↔ ∃ (θ₀ : x ≅ y) (θ₁ : x' ≅ y'), f ≫ θ₁.hom = θ₀.hom ≫ g :=
  Iff.rfl

/-- Construction of the commuting isomorphism pair `θ₀, θ₁` from `e₁ : f.cod ≅ 𝟙_ C` and
`e₀ : g.dom ≅ 𝟙_ C`. -/
private theorem comm_iso_witness (f g : ArrowObj C) (e₁ : f.cod ≅ 𝟙_ C) (e₀ : g.dom ≅ 𝟙_ C) :
    ((f.hom ⊗ₘ g.hom) ≫
        ((e₁ ⊗ᵢ Iso.refl g.cod) ≪≫ λ_ g.cod ≪≫ (ρ_ g.cod).symm ≪≫
          (Iso.refl g.cod ⊗ᵢ e₁.symm)).hom) =
      ((Iso.refl f.dom ⊗ᵢ e₀) ≪≫ ρ_ f.dom ≪≫ (λ_ f.dom).symm ≪≫
        (e₀.symm ⊗ᵢ Iso.refl f.dom)).hom ≫ (g.hom ⊗ₘ f.hom) := by
  let θ₀ : f.dom ⊗ g.dom ≅ g.dom ⊗ f.dom :=
    (Iso.refl f.dom ⊗ᵢ e₀) ≪≫ ρ_ f.dom ≪≫ (λ_ f.dom).symm ≪≫ (e₀.symm ⊗ᵢ Iso.refl f.dom)
  let θ₁ : f.cod ⊗ g.cod ≅ g.cod ⊗ f.cod :=
    (e₁ ⊗ᵢ Iso.refl g.cod) ≪≫ λ_ g.cod ≪≫ (ρ_ g.cod).symm ≪≫ (Iso.refl g.cod ⊗ᵢ e₁.symm)
  change (f.hom ⊗ₘ g.hom) ≫ θ₁.hom = θ₀.hom ≫ (g.hom ⊗ₘ f.hom)
  let μ : f.cod ⊗ g.dom ≅ g.dom ⊗ f.cod := (e₁ ⊗ᵢ e₀) ≪≫ (e₀.symm ⊗ᵢ e₁.symm)
  have hμ₁ : (Iso.refl f.cod ⊗ᵢ e₀).hom ≫ (ρ_ f.cod).hom ≫ (λ_ f.cod).inv ≫
      (e₀.symm ⊗ᵢ Iso.refl f.cod).hom = μ.hom := by
    simp only [μ, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom]
    have hrho : (ρ_ f.cod).hom = (e₁.hom ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom ≫ e₁.inv := by
      have h := rightUnitor_naturality e₁.hom
      calc
        (ρ_ f.cod).hom = (ρ_ f.cod).hom ≫ e₁.hom ≫ e₁.inv := by
          rw [Iso.hom_inv_id, Category.comp_id]
        _ = ((ρ_ f.cod).hom ≫ e₁.hom) ≫ e₁.inv := (Category.assoc _ _ _).symm
        _ = (e₁.hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom) ≫ e₁.inv := by rw [← h]
        _ = (e₁.hom ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom ≫ e₁.inv := Category.assoc _ _ _
    have hlam : (λ_ f.cod).inv = e₁.hom ≫ (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ e₁.inv) := by
      have h := leftUnitor_inv_naturality e₁.hom
      calc
        (λ_ f.cod).inv = (λ_ f.cod).inv ≫ (𝟙_ C ◁ e₁.hom) ≫ (𝟙_ C ◁ e₁.inv) := by
          rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
        _ = ((λ_ f.cod).inv ≫ (𝟙_ C ◁ e₁.hom)) ≫ (𝟙_ C ◁ e₁.inv) := (Category.assoc _ _ _).symm
        _ = (e₁.hom ≫ (λ_ (𝟙_ C)).inv) ≫ (𝟙_ C ◁ e₁.inv) := by rw [← h]
        _ = e₁.hom ≫ (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ e₁.inv) := Category.assoc _ _ _
    rw [hrho, hlam]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hunit : (ρ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
      monoidal_coherence
    rw [← Category.assoc (ρ_ (𝟙_ C)).hom, hunit, Category.id_comp]
    rw [id_tensorHom, tensorHom_id, tensorHom_def', tensorHom_def', Category.assoc]
  have hμ₂ : (e₁ ⊗ᵢ Iso.refl g.dom).hom ≫ (λ_ g.dom).hom ≫ (ρ_ g.dom).inv ≫
      (Iso.refl g.dom ⊗ᵢ e₁.symm).hom = μ.hom := by
    simp only [μ, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom]
    have hlam : (λ_ g.dom).hom = (𝟙_ C ◁ e₀.hom) ≫ (λ_ (𝟙_ C)).hom ≫ e₀.inv := by
      have h := leftUnitor_naturality e₀.hom
      calc
        (λ_ g.dom).hom = (λ_ g.dom).hom ≫ e₀.hom ≫ e₀.inv := by
          rw [Iso.hom_inv_id, Category.comp_id]
        _ = ((λ_ g.dom).hom ≫ e₀.hom) ≫ e₀.inv := (Category.assoc _ _ _).symm
        _ = (𝟙_ C ◁ e₀.hom ≫ (λ_ (𝟙_ C)).hom) ≫ e₀.inv := by rw [← h]
        _ = (𝟙_ C ◁ e₀.hom) ≫ (λ_ (𝟙_ C)).hom ≫ e₀.inv := Category.assoc _ _ _
    have hrho : (ρ_ g.dom).inv = e₀.hom ≫ (ρ_ (𝟙_ C)).inv ≫ (e₀.inv ▷ 𝟙_ C) := by
      have h := rightUnitor_inv_naturality e₀.hom
      calc
        (ρ_ g.dom).inv = (ρ_ g.dom).inv ≫ (e₀.hom ▷ 𝟙_ C) ≫ (e₀.inv ▷ 𝟙_ C) := by
          rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
        _ = ((ρ_ g.dom).inv ≫ (e₀.hom ▷ 𝟙_ C)) ≫ (e₀.inv ▷ 𝟙_ C) := (Category.assoc _ _ _).symm
        _ = (e₀.hom ≫ (ρ_ (𝟙_ C)).inv) ≫ (e₀.inv ▷ 𝟙_ C) := by rw [← h]
        _ = e₀.hom ≫ (ρ_ (𝟙_ C)).inv ≫ (e₀.inv ▷ 𝟙_ C) := Category.assoc _ _ _
    rw [hlam, hrho]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hunit : (λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
      monoidal_coherence
    rw [← Category.assoc (λ_ (𝟙_ C)).hom, hunit, Category.id_comp]
    rw [tensorHom_id, id_tensorHom, ← tensorHom_def_assoc, ← tensorHom_def]
  have hleft : (f.hom ▷ g.dom) ≫ μ.hom = θ₀.hom ≫ (g.dom ◁ f.hom) := by
    rw [← hμ₁]
    simp only [θ₀, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom, id_tensorHom,
      tensorHom_id, Category.assoc]
    rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc, leftUnitor_inv_naturality_assoc,
      whisker_exchange]
  have hright : (f.cod ◁ g.hom) ≫ θ₁.hom = μ.hom ≫ (g.hom ▷ f.cod) := by
    rw [← hμ₂]
    simp only [θ₁, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom, id_tensorHom,
      tensorHom_id, Category.assoc]
    rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc,
      ← whisker_exchange]
  calc
    (f.hom ⊗ₘ g.hom) ≫ θ₁.hom
      = (f.hom ▷ g.dom) ≫ (f.cod ◁ g.hom) ≫ θ₁.hom := by
        rw [tensorHom_def, Category.assoc]
    _ = (f.hom ▷ g.dom) ≫ μ.hom ≫ (g.hom ▷ f.cod) := by
        rw [hright]
    _ = θ₀.hom ≫ (g.dom ◁ f.hom) ≫ (g.hom ▷ f.cod) := by
        rw [← Category.assoc, hleft, Category.assoc]
    _ = θ₀.hom ≫ (g.hom ⊗ₘ f.hom) := by
        rw [← tensorHom_def']

/-- For any monoidal groupoid `C` and morphisms $f \in \mathrm{Ker}\, d_1$ and
$g \in \mathrm{Ker}\, d_0$, the tensor products $f \otimes g$ and $g \otimes f$ are isomorphic
as morphisms in $C_1$. -/
theorem comm_of_mem_kerCod_of_mem_kerDom (f g : ArrowObj C)
    (hf : f ∈ kerCod (C := C)) (hg : g ∈ kerDom (C := C)) :
    IsMorphIso (f.hom ⊗ₘ g.hom) (g.hom ⊗ₘ f.hom) := by
  rcases hf with ⟨e₁⟩
  rcases hg with ⟨e₀⟩
  exact ⟨_, _, comm_iso_witness f g e₁ e₀⟩

end Kernels

section WeakSpecialKernels

variable {C : Type u} [Groupoid.{v} C] [MonoidalCategory C] [CategoricalGroup C]

/-- A **weak special isomorphism** between morphisms `f : x ⟶ x'` and `g : y ⟶ y'` in a
categorical group `C` is a morphism isomorphism `f ≫ θ₁.hom = θ₀.hom ≫ g` witnessed by
special isomorphisms `θ₀ : x ≅ y` and `θ₁ : x' ≅ y'`. -/
def IsWeakSpecialMorphIso {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y') : Prop :=
  ∃ (θ₀ : x ≅ y) (θ₁ : x' ≅ y'),
    SpecialMorphism θ₀.hom ∧ SpecialMorphism θ₁.hom ∧ f ≫ θ₁.hom = θ₀.hom ≫ g

/-- Definitional unfolding of `IsWeakSpecialMorphIso`. -/
theorem isWeakSpecialMorphIso_def {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y') :
    IsWeakSpecialMorphIso f g ↔
      ∃ (θ₀ : x ≅ y) (θ₁ : x' ≅ y'),
        SpecialMorphism θ₀.hom ∧ SpecialMorphism θ₁.hom ∧ f ≫ θ₁.hom = θ₀.hom ≫ g :=
  Iff.rfl

/-- Every weak special morphism isomorphism is a morphism isomorphism. -/
theorem IsWeakSpecialMorphIso.to_isMorphIso {x x' y y' : C} {f : x ⟶ x'} {g : y ⟶ y'}
    (h : IsWeakSpecialMorphIso f g) : IsMorphIso f g :=
  let ⟨θ₀, θ₁, _, _, hcomm⟩ := h
  ⟨θ₀, θ₁, hcomm⟩

/-- The subset of morphisms in $C_1$ whose domain is specially isomorphic to $\mathbb{1}_C$. -/
def kerDomSpecial : Set (ArrowObj C) :=
  {f | ∃ e : f.dom ≅ 𝟙_ C, SpecialMorphism e.hom}

/-- The subset of morphisms in $C_1$ whose codomain is specially isomorphic to $\mathbb{1}_C$. -/
def kerCodSpecial : Set (ArrowObj C) :=
  {f | ∃ e : f.cod ≅ 𝟙_ C, SpecialMorphism e.hom}

/-- Definitional unfolding of `kerDomSpecial`. -/
@[simp]
theorem mem_kerDomSpecial_iff (f : ArrowObj C) :
    f ∈ kerDomSpecial (C := C) ↔ ∃ e : f.dom ≅ 𝟙_ C, SpecialMorphism e.hom :=
  Iff.rfl

/-- Definitional unfolding of `kerCodSpecial`. -/
@[simp]
theorem mem_kerCodSpecial_iff (f : ArrowObj C) :
    f ∈ kerCodSpecial (C := C) ↔ ∃ e : f.cod ≅ 𝟙_ C, SpecialMorphism e.hom :=
  Iff.rfl

/-- In any categorical group `C`, for any $f$ with codomain specially isomorphic to $\mathbb{1}_C$
and $g$ with domain specially isomorphic to $\mathbb{1}_C$, there is a weak special isomorphism
$f \otimes g \approx g \otimes f$. -/
theorem comm_of_mem_kerCodSpecial_of_mem_kerDomSpecial (f g : ArrowObj C)
    (hf : f ∈ kerCodSpecial (C := C)) (hg : g ∈ kerDomSpecial (C := C)) :
    IsWeakSpecialMorphIso (f.hom ⊗ₘ g.hom) (g.hom ⊗ₘ f.hom) := by
  rcases hf with ⟨e₁, he₁⟩
  rcases hg with ⟨e₀, he₀⟩
  let θ₀ : f.dom ⊗ g.dom ≅ g.dom ⊗ f.dom :=
    (Iso.refl f.dom ⊗ᵢ e₀) ≪≫ ρ_ f.dom ≪≫ (λ_ f.dom).symm ≪≫ (e₀.symm ⊗ᵢ Iso.refl f.dom)
  let θ₁ : f.cod ⊗ g.cod ≅ g.cod ⊗ f.cod :=
    (e₁ ⊗ᵢ Iso.refl g.cod) ≪≫ λ_ g.cod ≪≫ (ρ_ g.cod).symm ≪≫ (Iso.refl g.cod ⊗ᵢ e₁.symm)
  refine ⟨θ₀, θ₁, ?_, ?_, comm_iso_witness f g e₁ e₀⟩
  · exact SpecialMorphism.comp (SpecialMorphism.tensor (SpecialMorphism.id _) he₀)
      (SpecialMorphism.comp (SpecialMorphism.rightUnitor _)
        (SpecialMorphism.comp (specialMorphism_iso_inv (λ_ _) (SpecialMorphism.leftUnitor _))
          (SpecialMorphism.tensor (specialMorphism_iso_inv e₀ he₀) (SpecialMorphism.id _))))
  · exact SpecialMorphism.comp (SpecialMorphism.tensor he₁ (SpecialMorphism.id _))
      (SpecialMorphism.comp (SpecialMorphism.leftUnitor _)
        (SpecialMorphism.comp (specialMorphism_iso_inv (ρ_ _) (SpecialMorphism.rightUnitor _))
          (SpecialMorphism.tensor (SpecialMorphism.id _) (specialMorphism_iso_inv e₁ he₁))))

end WeakSpecialKernels

end CategoricalGroup

end Papers.arxiv_2402_07286
