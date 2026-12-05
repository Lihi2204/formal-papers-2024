module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, "On Geometric
   Implications", arXiv:2405.04625 (arXiv:2405.04625v1), https://arxiv.org/abs/2405.04625, DOI:
   https://doi.org/10.1007/s11225-023-10094-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04625.StrongSpaces
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Geometric Categories of Strong Spaces, Local Subcategories, and Unbounded Hausdorff Families

Formalizes not-necessarily-full subcategories `Subcat`, geometric categories of strong spaces over
subcategories of `TopCat`, all seven canonical families of geometric categories, local
subcategories and full/terminal objects, and the infinite chain of geometric categories over
Hausdorff subcategories with injective maps of unbounded finite size (`arXiv:2405.04625v1`) under
standard Lean axioms.

## Main declarations
- `Subcat`, `Subcat.Obj`, `Subcat.ι`, `Subcat.full`, `Subcat.IsFullSubcat`, `Subcat.wide`,
  `Subcat.forgetToTop`, `Subcat.fullOver`, `Subcat.IsGeometricOver`, `Subcat.IsFullOver`.
- `Order.StrongAlgebra.orderImp`, `exists_isGeometricOver_obj_eq_and_ne`,
  `Subcat.IsGeometricOver.{eq_of_obj_eq_of_isFullOver, isFullOver_of_forall_isWeaklyBooleanSpace,
  eq_of_obj_eq_of_forall_isWeaklyBooleanSpace}`.
- `Subcat.{trivialGeom, booleanGeom, booleanTrivialGeom, allWBIGeom, IsLocal, IsFullObj}`,
  `openIrreducibleSubcat`, `openGeomCat`, `closedIrreducibleSubcat`, `closedGeomCat`,
  `surjectiveSubcat`, `surjectiveGeomCat`, `embeddingSubcat`,
  `not_exists_isTerminal_embeddingSubcat`, `Subcat.hausdorffBoundedCoreGeom`,
  `Subcat.infinite_isGeometricOver_of_t2Space_of_injective`.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2405.04625v1`), Section 4:
Definition 4.2, line 426, Example 4.3 (`\label{ExamplesOfGeometricCats}`, lines 400–433),
Definition 4.4 & remarks (lines 435–442), and Theorem 4.8 (lines 485–492).
## Formalization Notes
In `main.tex` (line 426, `arXiv:2405.04625v1`), after showing `U`
maps morphisms of a geometric category $\mathcal{C}$ surjectively onto $\mathcal{S}$
(`Subcat.IsGeometricOver.hom_iff`), the prose states that two geometric categories over
$\mathcal{S}$ with equal objects are equal. Over a non-local $\mathcal{S}$, two non-full geometric
categories containing a non-weakly-Boolean strong space can share objects and base maps while
differing on strong space morphisms (`exists_isGeometricOver_obj_eq_and_ne`). Equality holds when
both are full over $\mathcal{S}$ (`Subcat.IsGeometricOver.eq_of_obj_eq_of_isFullOver`), which is
automatic when all objects are weakly Boolean
(`Subcat.IsGeometricOver.isFullOver_of_forall_isWeaklyBooleanSpace`), including over every local
subcategory $\mathcal{S}$; all numbered results are unaffected.
-/
public section
namespace Papers.arxiv_2405_04625
open CategoryTheory _root_.TopologicalSpace _root_.Topology
open Papers.arxiv_2405_04625.TopologicalSpace Papers.arxiv_2405_04625.Topology
universe u v u' v'
/-- A (not necessarily full) subcategory of `D` closed under endpoints, identities, and comp. -/
@[ext] structure Subcat (D : Type u') [Category.{v'} D] where
  /-- Predicate selecting objects belonging to the subcategory. -/
  obj : ObjectProperty D
  /-- Predicate selecting morphisms belonging to the subcategory. -/
  hom : MorphismProperty D
  /-- Source object of any morphism in `hom` belongs to `obj`. -/
  src_mem : ∀ {X Y : D} {f : X ⟶ Y}, hom f → obj X
  /-- Target object of any morphism in `hom` belongs to `obj`. -/
  tgt_mem : ∀ {X Y : D} {f : X ⟶ Y}, hom f → obj Y
  /-- Identity morphism on any object in `obj` belongs to `hom`. -/
  id_mem : ∀ {X : D}, obj X → hom (𝟙 X)
  /-- Composition closure in `D`. -/
  comp_mem : ∀ {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z}, hom f → hom g → hom (f ≫ g)

namespace Subcat
section General
variable {D : Type u'} [Category.{v'} D]
/-- Extensionality for `Subcat` via pointwise equivalences on objects and morphisms. -/
theorem ext_of_iff {S₁ S₂ : Subcat D} (hobj : ∀ X, S₁.obj X ↔ S₂.obj X)
    (hhom : ∀ {X Y : D} (f : X ⟶ Y), S₁.hom f ↔ S₂.hom f) : S₁ = S₂ := by
  ext X Y f; exacts [hobj X, hhom f]
/-- The type of objects belonging to a subcategory `S : Subcat D`. -/
abbrev Obj (S : Subcat D) : Type u' := {X : D // S.obj X}
/-- Induced category structure on `S.Obj` whose morphisms are ambient morphisms in `S.hom`. -/
instance instCategoryObj (S : Subcat D) : Category.{v'} S.Obj where
  Hom X Y := {f : X.1 ⟶ Y.1 // S.hom f}
  id X := ⟨𝟙 X.1, S.id_mem X.2⟩; comp f g := ⟨f.1 ≫ g.1, S.comp_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1); comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)
/-- Morphisms in `S.Obj` are determined by their underlying morphisms in `D`. -/
@[ext] theorem Obj.hom_ext {S : Subcat D} {X Y : S.Obj} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h
/-- The faithful inclusion functor from `S.Obj` into the ambient category `D`. -/
@[expose] def ι (S : Subcat D) : S.Obj ⥤ D where obj X := X.1; map f := f.1
/-- `Subcat.ι` is a faithful functor. -/
instance instFaithfulι (S : Subcat D) : S.ι.Faithful where map_injective h := Subtype.ext h
/-- Inclusion partial order on subcategories of `D`. -/
instance instPartialOrder : PartialOrder (Subcat D) where
  le S₁ S₂ := (∀ X, S₁.obj X → S₂.obj X) ∧ ∀ {X Y : D} (f : X ⟶ Y), S₁.hom f → S₂.hom f
  le_refl _ := ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨fun X h ↦ h₂₃.1 X (h₁₂.1 X h), fun f h ↦ h₂₃.2 f (h₁₂.2 f h)⟩
  le_antisymm _ _ h₁₂ h₂₁ := ext_of_iff (fun X ↦ ⟨h₁₂.1 X, h₂₁.1 X⟩) (fun f ↦ ⟨h₁₂.2 f, h₂₁.2 f⟩)
/-- Pointwise characterization of subcategory inclusion `S₁ ≤ S₂`. -/
@[grind =] theorem le_def {S₁ S₂ : Subcat D} :
    S₁ ≤ S₂ ↔ (∀ X, S₁.obj X → S₂.obj X) ∧ ∀ {X Y : D} (f : X ⟶ Y), S₁.hom f → S₂.hom f := Iff.rfl
/-- Top subcategory `⊤` consisting of all objects and morphisms of `D`. -/
instance instOrderTop : OrderTop (Subcat D) where
  top := { obj := ⊤, hom := ⊤, src_mem := fun _ ↦ trivial, tgt_mem := fun _ ↦ trivial,
           id_mem := fun _ ↦ trivial, comp_mem := fun _ _ ↦ trivial }
  le_top _ := ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
/-- Every object belongs to `(⊤ : Subcat D)`. -/
@[simp] theorem top_obj (X : D) : (⊤ : Subcat D).obj X := trivial
/-- Every morphism belongs to `(⊤ : Subcat D)`. -/
@[simp] theorem top_hom {X Y : D} (f : X ⟶ Y) : (⊤ : Subcat D).hom f := trivial
/-- The full subcategory of `D` spanned by an `ObjectProperty D`. -/
def full (P : ObjectProperty D) : Subcat D where
  obj := P; hom {X Y} _ := P X ∧ P Y
  src_mem h := h.1; tgt_mem h := h.2; id_mem h := ⟨h, h⟩; comp_mem h₁ h₂ := ⟨h₁.1, h₂.2⟩
/-- Object membership in `Subcat.full P`. -/
@[simp, grind =] theorem full_obj (P : ObjectProperty D) (X : D) : (full P).obj X ↔ P X := Iff.rfl
/-- Morphism membership in `Subcat.full P`. -/
@[simp, grind =] theorem full_hom (P : ObjectProperty D) {X Y : D} (f : X ⟶ Y) :
    (full P).hom f ↔ P X ∧ P Y := Iff.rfl
/-- A subcategory `S` is full if it contains every ambient morphism between its objects. -/
def IsFullSubcat (S : Subcat D) : Prop := ∀ {X Y : D} (f : X ⟶ Y), S.obj X → S.obj Y → S.hom f
/-- Unfolding characterization of `Subcat.IsFullSubcat`. -/
@[grind =] theorem isFullSubcat_def {S : Subcat D} :
    S.IsFullSubcat ↔ ∀ {X Y : D} (f : X ⟶ Y), S.obj X → S.obj Y → S.hom f := Iff.rfl
/-- `Subcat.full P` is a full subcategory. -/
@[simp] theorem isFullSubcat_full (P : ObjectProperty D) : (full P).IsFullSubcat :=
  fun _ hX hY ↦ ⟨hX, hY⟩
/-- Every full subcategory equals `Subcat.full` applied to its object predicate. -/
theorem eq_full_of_isFullSubcat {S : Subcat D} (hS : S.IsFullSubcat) : S = full S.obj :=
  ext_of_iff (fun _ ↦ Iff.rfl)
    (fun f ↦ ⟨fun hf ↦ ⟨S.src_mem hf, S.tgt_mem hf⟩, fun ⟨hX, hY⟩ ↦ hS f hX hY⟩)
/-- The wide subcategory of `D` generated by a multiplicative `MorphismProperty D`. -/
def wide (W : MorphismProperty D) [W.IsMultiplicative] : Subcat D where
  obj := ⊤; hom := W; src_mem _ := trivial; tgt_mem _ := trivial
  id_mem _ := W.id_mem _; comp_mem hf hg := W.comp_mem _ _ hf hg
/-- Every object belongs to `Subcat.wide W`. -/
@[simp] theorem wide_obj (W : MorphismProperty D) [W.IsMultiplicative] (X : D) : (wide W).obj X :=
  trivial
/-- Morphism membership in `Subcat.wide W`. -/
@[simp, grind =] theorem wide_hom (W : MorphismProperty D) [W.IsMultiplicative] {X Y : D}
    (f : X ⟶ Y) : (wide W).hom f ↔ W f := Iff.rfl
end General

/-- The forgetful functor `C.Obj ⥤ TopCat` on a subcategory `C` of `StrongSpaceCat`. -/
@[expose] def forgetToTop (C : Subcat StrongSpaceCat.{u}) : C.Obj ⥤ TopCat.{u} :=
  C.ι ⋙ StrongSpaceCat.forgetToTop
/-- Action of `Subcat.forgetToTop` on objects. -/
@[simp, grind =] theorem forgetToTop_obj (C : Subcat StrongSpaceCat.{u}) (A : C.Obj) :
    C.forgetToTop.obj A = A.1.space := rfl
/-- Action of `Subcat.forgetToTop` on morphisms. -/
@[simp, grind =] theorem forgetToTop_map (C : Subcat StrongSpaceCat.{u}) {A B : C.Obj}
    (f : A ⟶ B) : C.forgetToTop.map f = f.1.base := rfl
/-- `C` is *geometric over* `S` if `U` maps `C` into `S`, is surjective on objects of `S`, and
pulls back every object of `C` along any morphism in `S` to a strong space morphism in `C`. -/
def IsGeometricOver (C : Subcat StrongSpaceCat.{u}) (S : Subcat TopCat.{u}) : Prop :=
  ((∀ A, C.obj A → S.obj A.space) ∧ (∀ {A B} (f : A ⟶ B), C.hom f → S.hom f.base) ∧
    (∀ X, S.obj X → ∃ A, C.obj A ∧ A.space = X)) ∧
  ∀ B, C.obj B → ∀ X, S.obj X → ∀ f : X ⟶ B.space, S.hom f →
    ∃ (SX : Order.StrongAlgebra (Opens X)) (hf : Topology.IsStrongSpaceMap SX B.alg f.hom),
      C.obj ⟨X, SX⟩ ∧ C.hom (⟨f, hf⟩ : ⟨X, SX⟩ ⟶ B)
/-- Unfolding characterization of `Subcat.IsGeometricOver`. -/
theorem isGeometricOver_def {C : Subcat StrongSpaceCat.{u}} {S : Subcat TopCat.{u}} :
    C.IsGeometricOver S ↔ ((∀ A, C.obj A → S.obj A.space) ∧
      (∀ {A B} (f : A ⟶ B), C.hom f → S.hom f.base) ∧
      (∀ X, S.obj X → ∃ A, C.obj A ∧ A.space = X)) ∧
    ∀ B, C.obj B → ∀ X, S.obj X → ∀ f : X ⟶ B.space, S.hom f →
      ∃ (SX : Order.StrongAlgebra (Opens X)) (hf : Topology.IsStrongSpaceMap SX B.alg f.hom),
        C.obj ⟨X, SX⟩ ∧ C.hom (⟨f, hf⟩ : ⟨X, SX⟩ ⟶ B) := Iff.rfl
/-- Fiberwise characterization of object surjectivity onto `S`. -/
@[simp] theorem forall_exists_obj_space_eq_iff (C : Subcat StrongSpaceCat.{u})
    (S : Subcat TopCat.{u}) : (∀ X, S.obj X → ∃ A, C.obj A ∧ A.space = X) ↔
      ∀ X, S.obj X → ∃ SX : Order.StrongAlgebra (Opens X), C.obj ⟨X, SX⟩ := by
  refine ⟨fun h X hX ↦ ?_, fun h X hX ↦ let ⟨SX, hC⟩ := h X hX; ⟨⟨X, SX⟩, hC, rfl⟩⟩
  obtain ⟨⟨X', SX⟩, hC, hsp⟩ := h X hX; dsimp only at hsp; subst hsp; exact ⟨SX, hC⟩
/-- Streamlined constructor and characterization of `Subcat.IsGeometricOver`. -/
theorem isGeometricOver_iff {C : Subcat StrongSpaceCat.{u}} {S : Subcat TopCat.{u}} :
    C.IsGeometricOver S ↔ (∀ A, C.obj A → S.obj A.space) ∧
      (∀ {A B} (f : A ⟶ B), C.hom f → S.hom f.base) ∧
      (∀ X, S.obj X → ∃ SX : Order.StrongAlgebra (Opens X), C.obj ⟨X, SX⟩) ∧
      ∀ {B}, C.obj B → ∀ {X} (f : X ⟶ B.space), S.hom f →
        ∃ (SX : Order.StrongAlgebra (Opens X)) (hf : Topology.IsStrongSpaceMap SX B.alg f.hom),
          C.hom (⟨f, hf⟩ : ⟨X, SX⟩ ⟶ B) := by
  rw [isGeometricOver_def, forall_exists_obj_space_eq_iff]
  refine ⟨fun ⟨⟨h₁, h₂, h₃⟩, h₄⟩ ↦ ⟨h₁, h₂, h₃, fun {B} hB {X} f hf ↦ ?_⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨⟨h₁, h₂, h₃⟩, fun B hB X _ f hf ↦ ?_⟩⟩
  · obtain ⟨SX, hf', _, hg⟩ := h₄ B hB X (S.src_mem hf) f hf; exact ⟨SX, hf', hg⟩
  · obtain ⟨SX, hf', hg⟩ := h₄ hB f hf; exact ⟨SX, hf', C.src_mem hg, hg⟩
/-- Categorical reformulation of `Subcat.IsGeometricOver` via `C.forgetToTop`. -/
theorem isGeometricOver_iff_forgetToTop {C : Subcat StrongSpaceCat.{u}} {S : Subcat TopCat.{u}} :
    C.IsGeometricOver S ↔ ((∀ A : C.Obj, S.obj (C.forgetToTop.obj A)) ∧
      (∀ {A B : C.Obj} (g : A ⟶ B), S.hom (C.forgetToTop.map g)) ∧
      (∀ X, S.obj X → ∃ A : C.Obj, C.forgetToTop.obj A = X)) ∧
    ∀ (B : C.Obj) (X : TopCat.{u}), S.obj X → ∀ (f : X ⟶ C.forgetToTop.obj B), S.hom f →
      ∃ (A : C.Obj) (g : A ⟶ B) (hX : C.forgetToTop.obj A = X),
        eqToHom hX.symm ≫ C.forgetToTop.map g = f := by
  rw [isGeometricOver_iff]
  refine ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨⟨fun A ↦ h₁ A.1 A.2, fun g ↦ h₂ g.1 g.2,
      fun X hX ↦ let ⟨SX, hSX⟩ := h₃ X hX; ⟨⟨⟨X, SX⟩, hSX⟩, rfl⟩⟩, fun B X _ f hf ↦ ?_⟩,
    fun ⟨⟨h₁, h₂, h₃⟩, h₄⟩ ↦ ⟨fun A hA ↦ h₁ ⟨A, hA⟩,
      fun {A B} f hf ↦ h₂ (⟨f, hf⟩ : (⟨A, C.src_mem hf⟩ : C.Obj) ⟶ ⟨B, C.tgt_mem hf⟩),
      fun X hX ↦ let ⟨A, hA⟩ := h₃ X hX; hA ▸ ⟨A.1.alg, A.2⟩, fun {B} hB {X} f hf ↦ ?_⟩⟩
  · obtain ⟨SX, hf', hg⟩ := h₄ B.2 f hf
    exact ⟨⟨⟨X, SX⟩, C.src_mem hg⟩, ⟨⟨f, hf'⟩, hg⟩, rfl, Category.id_comp f⟩
  · obtain ⟨A, g, rfl, hcomm⟩ := h₄ ⟨B, hB⟩ X (S.src_mem hf) f hf
    rw [eqToHom_refl, Category.id_comp] at hcomm; subst hcomm; exact ⟨A.1.alg, g.1.isStrong, g.2⟩

/-- `C` is *full over* `S` if every strong space morphism between objects of `C` over `S` is in `C`.
-/
def IsFullOver (C : Subcat StrongSpaceCat.{u}) (S : Subcat TopCat.{u}) : Prop :=
  ∀ {A B : StrongSpaceCat.{u}} (f : A ⟶ B), C.obj A → C.obj B → S.hom f.base → C.hom f
/-- Unfolding characterization of `Subcat.IsFullOver`. -/
@[grind =] theorem isFullOver_def {C : Subcat StrongSpaceCat.{u}} {S : Subcat TopCat.{u}} :
    C.IsFullOver S ↔
      ∀ {A B : StrongSpaceCat.{u}} (f : A ⟶ B), C.obj A → C.obj B → S.hom f.base → C.hom f :=
  Iff.rfl

section FullOver
variable (S : Subcat TopCat.{u}) (P : ObjectProperty StrongSpaceCat.{u})
  (hP : ∀ A, P A → S.obj A.space)
/-- The subcategory of `StrongSpaceCat` full over `S` spanned by an object predicate `P`. -/
def fullOver : Subcat StrongSpaceCat.{u} where
  obj := P; hom {A B} f := P A ∧ P B ∧ S.hom f.base; src_mem h := h.1; tgt_mem h := h.2.1
  id_mem h := ⟨h, h, S.id_mem (hP _ h)⟩; comp_mem h₁ h₂ := ⟨h₁.1, h₂.2.1, S.comp_mem h₁.2.2 h₂.2.2⟩
/-- Object membership in `Subcat.fullOver`. -/
@[simp, grind =] theorem fullOver_obj (A : StrongSpaceCat.{u}) :
    (S.fullOver P hP).obj A ↔ P A := Iff.rfl
/-- Morphism membership in `Subcat.fullOver`. -/
@[simp, grind =] theorem fullOver_hom {A B : StrongSpaceCat.{u}} (f : A ⟶ B) :
    (S.fullOver P hP).hom f ↔ P A ∧ P B ∧ S.hom f.base := Iff.rfl
/-- `Subcat.fullOver S P hP` is full over `S`. -/
theorem isFullOver_fullOver : (S.fullOver P hP).IsFullOver S := fun _ hA hB hf ↦ ⟨hA, hB, hf⟩
end FullOver

private lemma hom_of_alg_eq {C : Subcat StrongSpaceCat.{u}} {X : TopCat.{u}}
    {S₁ S₂ : Order.StrongAlgebra (Opens X)} {B : StrongSpaceCat.{u}} {f : X ⟶ B.space}
    {h₁ : Topology.IsStrongSpaceMap S₁ B.alg f.hom} {h₂ : Topology.IsStrongSpaceMap S₂ B.alg f.hom}
    (hEq : S₁ = S₂) (hg : C.hom (⟨f, h₁⟩ : ⟨X, S₁⟩ ⟶ B)) : C.hom (⟨f, h₂⟩ : ⟨X, S₂⟩ ⟶ B) := by
  subst hEq; exact hg

namespace IsGeometricOver
variable {C C₁ C₂ : Subcat StrongSpaceCat.{u}} {S : Subcat TopCat.{u}}
/-- Underlying spaces of objects in a geometric category over `S` belong to `S`. -/
theorem map_obj (h : C.IsGeometricOver S) {A : StrongSpaceCat.{u}} (hA : C.obj A) :
    S.obj A.space := h.1.1 A hA
/-- Underlying continuous maps of morphisms in a geometric category over `S` belong to `S`. -/
theorem map_hom (h : C.IsGeometricOver S) {A B : StrongSpaceCat.{u}} {f : A ⟶ B} (hf : C.hom f) :
    S.hom f.base := h.1.2.1 f hf
/-- Nonemptiness of the fiber of `C` over any space `X` in `S`. -/
theorem exists_alg (h : C.IsGeometricOver S) {X : TopCat.{u}} (hX : S.obj X) :
    ∃ SX : Order.StrongAlgebra (Opens X), C.obj ⟨X, SX⟩ :=
  (forall_exists_obj_space_eq_iff C S).mp h.1.2.2 X hX
/-- Stability of fibers under pullback along morphisms `f : X ⟶ B.space` in `S`. -/
theorem exists_lift (h : C.IsGeometricOver S) {B : StrongSpaceCat.{u}} (hB : C.obj B)
    {X : TopCat.{u}} {f : X ⟶ B.space} (hf : S.hom f) :
    ∃ (SX : Order.StrongAlgebra (Opens X)) (hf' : Topology.IsStrongSpaceMap SX B.alg f.hom),
      C.obj ⟨X, SX⟩ ∧ C.hom (⟨f, hf'⟩ : ⟨X, SX⟩ ⟶ B) := h.2 B hB X (S.src_mem hf) f hf
/-- Morphisms of `S` are precisely the underlying continuous maps of morphisms in `C`. -/
theorem hom_iff (h : C.IsGeometricOver S) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    S.hom f ↔ ∃ (SX : Order.StrongAlgebra (Opens X)) (SY : Order.StrongAlgebra (Opens Y))
      (hf : Topology.IsStrongSpaceMap SX SY f.hom),
      C.hom (StrongSpaceCat.Hom.mk f hf : ⟨X, SX⟩ ⟶ ⟨Y, SY⟩) := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, _, _, hg⟩ ↦ h.map_hom hg⟩
  obtain ⟨SY, hY⟩ := h.exists_alg (S.tgt_mem hf)
  obtain ⟨SX, hf', _, hg⟩ := h.exists_lift hY hf; exact ⟨SX, SY, hf', hg⟩
/-- Two geometric categories full over `S` are equal whenever they have the same objects. -/
theorem eq_of_obj_eq_of_isFullOver (h₁ : C₁.IsGeometricOver S) (h₂ : C₂.IsGeometricOver S)
    (hf₁ : C₁.IsFullOver S) (hf₂ : C₂.IsFullOver S) (hobj : C₁.obj = C₂.obj) : C₁ = C₂ :=
  ext_of_iff (fun A ↦ by rw [hobj]) (fun f ↦
    ⟨fun hf ↦ hf₂ f (hobj ▸ C₁.src_mem hf) (hobj ▸ C₁.tgt_mem hf) (h₁.map_hom hf),
     fun hf ↦ hf₁ f (hobj.symm ▸ C₂.src_mem hf) (hobj.symm ▸ C₂.tgt_mem hf) (h₂.map_hom hf)⟩)
/-- Any geometric category over `S` whose objects are weakly Boolean spaces is full over `S`. -/
theorem isFullOver_of_forall_isWeaklyBooleanSpace (hC : C.IsGeometricOver S)
    (hwbs : ∀ A : StrongSpaceCat.{u}, C.obj A → A.IsWeaklyBooleanSpace) : C.IsFullOver S := by
  intro A B f hA hB hf; obtain ⟨X, SA⟩ := A; obtain ⟨SX, hf', hA', hg⟩ := hC.exists_lift hB hf
  have hSA := hwbs ⟨X, SA⟩ hA; have hSX := hwbs ⟨X, SX⟩ hA'; have hBw := hwbs B hB
  have hcore₁ := (Topology.isStrongSpaceMap_iff_comap_neg_top_eq hSA hBw f.base.hom).mp f.isStrong
  have hcore₂ := (Topology.isStrongSpaceMap_iff_comap_neg_top_eq hSX hBw f.base.hom).mp hf'
  exact hom_of_alg_eq
    (Order.StrongAlgebra.eq_of_isWeaklyBoolean_of_neg_top_eq hSX hSA (hcore₂.symm.trans hcore₁)) hg
/-- Two geometric categories of weakly Boolean spaces over `S` with equal objects are equal. -/
theorem eq_of_obj_eq_of_forall_isWeaklyBooleanSpace (h₁ : C₁.IsGeometricOver S)
    (h₂ : C₂.IsGeometricOver S) (hwbs : ∀ A, C₁.obj A → A.IsWeaklyBooleanSpace)
    (hobj : C₁.obj = C₂.obj) : C₁ = C₂ :=
  eq_of_obj_eq_of_isFullOver h₁ h₂ (h₁.isFullOver_of_forall_isWeaklyBooleanSpace hwbs)
    (h₂.isFullOver_of_forall_isWeaklyBooleanSpace (hobj ▸ hwbs)) hobj
end IsGeometricOver
end Subcat

/-- The two-valued order implication on `L`, sending `(a, b)` to `⊤` if `a ≤ b` and `⊥` else. -/
@[expose] noncomputable def Order.StrongAlgebra.orderImp (L : Type*) [DistribLattice L]
    [BoundedOrder L] : Order.StrongAlgebra L where
  imp a b := @ite L (a ≤ b) (Classical.propDecidable _) ⊤ ⊥
  isImplication := by
    classical
    refine Order.isImplication_iff_eq_top_of_le_and_trans.mpr
      ⟨fun _ _ hab ↦ by simp [hab], fun a b c ↦ ?_⟩
    by_cases hab : a ≤ b
    · by_cases hbc : b ≤ c <;> simp [hab, hbc, hab.trans]
    · simp [hab]
/-- Evaluation formula for `Order.StrongAlgebra.orderImp`. -/
@[simp, grind =] theorem Order.StrongAlgebra.orderImp_imp (L : Type*) [DistribLattice L]
    [BoundedOrder L] [DecidableRel ((· ≤ ·) : L → L → Prop)] (a b : L) :
    (Order.StrongAlgebra.orderImp L).imp a b = if a ≤ b then (⊤ : L) else ⊥ := by
  simp only [Order.StrongAlgebra.orderImp]; split_ifs <;> rfl

private def bipartiteSubcat {D : Type u'} [Category.{v'} D] (Obj Left Right : ObjectProperty D)
    (hL : ∀ X, Left X → Obj X) (hR : ∀ X, Right X → Obj X)
    (hDisj : ∀ X, Left X → Right X → False) : Subcat D where
  obj := Obj; hom {X Y} f := (Obj X ∧ ∃ h : X = Y, f = eqToHom h) ∨ (Left X ∧ Right Y)
  src_mem := fun h ↦ h.elim (·.1) (fun h₂ ↦ hL _ h₂.1)
  tgt_mem := by rintro X Y f (⟨hX, rfl, -⟩ | ⟨-, hRY⟩); exacts [hX, hR _ hRY]
  id_mem {X} hX := Or.inl ⟨hX, rfl, (eqToHom_refl X rfl).symm⟩
  comp_mem := by
    rintro X Y Z f g (⟨hX, rfl, rfl⟩ | ⟨hLX, hRY⟩) (⟨_, rfl, rfl⟩ | ⟨hLY, hRZ⟩)
    exacts [Or.inl ⟨hX, rfl, by simp⟩, Or.inr ⟨hLY, hRZ⟩,
      by rw [eqToHom_refl, Category.comp_id]; exact Or.inr ⟨hLX, hRY⟩,
      False.elim (hDisj _ hLY hRY)]

/-- Over a non-local subcategory `S₀` of `TopCat`, there exist two distinct geometric categories
`C₁` and `C₂` sharing the exact same objects (`C₁.obj = C₂.obj`). -/
theorem exists_isGeometricOver_obj_eq_and_ne :
    ∃ (S₀ : Subcat TopCat.{u}) (C₁ C₂ : Subcat StrongSpaceCat.{u}),
      C₁.IsGeometricOver S₀ ∧ C₂.IsGeometricOver S₀ ∧ C₁.obj = C₂.obj ∧ C₁ ≠ C₂ := by
  let X₀ : TopCat.{u} := TopCat.of (ULift.{u} Bool)
  let Y₀ : TopCat.{u} := TopCat.of (ULift.{u} Unit)
  have hXY : X₀ ≠ Y₀ := fun h ↦ by
    let e := eqToIso h
    have h2 := congrArg e.inv.hom (Subsingleton.elim
      (e.hom.hom (ULift.up true)) (e.hom.hom (ULift.up false)))
    change (e.hom ≫ e.inv).hom _ = (e.hom ≫ e.inv).hom _ at h2
    rw [e.hom_inv_id] at h2; nomatch ULift.up.inj h2
  let S₀ : Subcat TopCat.{u} := bipartiteSubcat (fun Z ↦ Z = X₀ ∨ Z = Y₀) (· = X₀) (· = Y₀)
    (fun _ ↦ Or.inl) (fun _ ↦ Or.inr) (fun _ h₁ h₂ ↦ hXY (h₁.symm.trans h₂))
  let Ab : StrongSpaceCat.{u} := StrongSpaceCat.boolean X₀
  let Ao : StrongSpaceCat.{u} := ⟨X₀, Order.StrongAlgebra.orderImp (Opens X₀)⟩
  let Bb : StrongSpaceCat.{u} := StrongSpaceCat.boolean Y₀
  let P : ObjectProperty StrongSpaceCat.{u} := fun A ↦ A = Ab ∨ A = Ao ∨ A = Bb
  have hBb_ne_Ab : Bb ≠ Ab := fun h ↦ hXY (congrArg StrongSpaceCat.space h).symm
  have hBb_ne_Ao : Bb ≠ Ao := fun h ↦ hXY (congrArg StrongSpaceCat.space h).symm
  have hAo_ne_Ab : Ao ≠ Ab := fun h ↦ by
    let U₀ : Opens X₀ := ⟨{ULift.up true}, isOpen_discrete _⟩
    have hImp : Ao.alg.imp U₀ ⊥ = (StrongSpaceCat.boolean X₀).alg.imp U₀ ⊥ := congrFun
      (congrFun (congrArg Order.StrongAlgebra.imp (eq_of_heq (StrongSpaceCat.mk.inj h).2)) U₀) ⊥
    have hL : Ao.alg.imp U₀ ⊥ = ⊥ := by
      classical simp [Ao, show ¬ (U₀ ≤ ⊥) from fun hle ↦ hle (rfl : ULift.up true ∈ U₀.1)]
    have hmemR : (ULift.up false : (StrongSpaceCat.boolean X₀).space) ∈
        ((StrongSpaceCat.boolean X₀).alg.imp U₀ ⊥ : Set (StrongSpaceCat.boolean X₀).space) :=
      (StrongSpaceCat.coe_boolean_imp X₀ U₀ ⊥).symm ▸
        Or.inl (fun h' : ULift.up false = ULift.up true ↦ Bool.noConfusion (ULift.up.inj h'))
    exact (hL ▸ hImp.symm ▸ hmemR : (ULift.up false : X₀) ∈ (⊥ : Opens X₀))
  have hgeom : ∀ (Q : ObjectProperty StrongSpaceCat.{u}) (hQP : ∀ A, Q A → P A)
      (hQDisj : ∀ A, Q A → A = Bb → False), Q Ab → (∀ A, Q A → A.space = X₀) →
      (bipartiteSubcat P Q (· = Bb) hQP (fun _ h ↦ Or.inr (Or.inr h)) hQDisj).IsGeometricOver S₀ :=
    fun Q hQP hQDisj hQAb hQsp ↦ Subcat.isGeometricOver_iff.mpr
      ⟨by rintro A (rfl | rfl | rfl) <;> [exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl],
       by rintro A B f (⟨rfl | rfl | rfl, rfl, rfl⟩ | ⟨hQA, rfl⟩)
          exacts [Or.inl ⟨Or.inl rfl, rfl, rfl⟩, Or.inl ⟨Or.inl rfl, rfl, rfl⟩,
            Or.inl ⟨Or.inr rfl, rfl, rfl⟩, Or.inr ⟨hQsp A hQA, rfl⟩],
       by rintro Z (rfl | rfl); exacts [⟨Ab.alg, Or.inl rfl⟩, ⟨Bb.alg, Or.inr (Or.inr rfl)⟩],
       by rintro B hB X f (⟨_, rfl, rfl⟩ | ⟨rfl, hBY⟩)
          · exact ⟨B.alg, (𝟙 B : B ⟶ B).isStrong, Or.inl ⟨hB, rfl, by ext; simp⟩⟩
          · rcases hB with rfl | rfl | rfl
            exacts [False.elim (hXY hBY), False.elim (hXY hBY), ⟨Ab.alg,
              (@StrongSpaceCat.booleanHom X₀ Y₀ inferInstance inferInstance f).isStrong,
              Or.inr ⟨hQAb, rfl⟩⟩]⟩
  let C₁ := bipartiteSubcat P (· = Ab) (· = Bb) (fun _ ↦ Or.inl) (fun _ h ↦ Or.inr (Or.inr h))
    (fun _ h₁ h₂ ↦ hBb_ne_Ab (h₂.symm.trans h₁))
  let C₂ := bipartiteSubcat P (fun A ↦ A = Ab ∨ A = Ao) (· = Bb)
    (fun _ h ↦ h.elim Or.inl (Or.inr ∘ Or.inl)) (fun _ h ↦ Or.inr (Or.inr h))
    (fun _ h₁ h₂ ↦ h₁.elim (hBb_ne_Ab ∘ h₂.symm.trans) (hBb_ne_Ao ∘ h₂.symm.trans))
  refine ⟨S₀, C₁, C₂, hgeom _ _ _ rfl (fun _ h ↦ h ▸ rfl),
    hgeom _ _ _ (Or.inl rfl) (fun _ h ↦ h.elim (· ▸ rfl) (· ▸ rfl)), rfl, fun hEq ↦ ?_⟩
  let pt : X₀ ⟶ Y₀ := TopCat.ofHom ⟨fun _ ↦ ULift.up (), continuous_const⟩
  have hpt : Topology.IsStrongSpaceMap (Order.StrongAlgebra.orderImp (Opens X₀))
      (StrongSpaceCat.boolean Y₀).alg pt.hom := fun U V ↦ by
    by_cases hUV : U ≤ V
    · exact (congrArg (Opens.comap pt.hom) ((StrongSpaceCat.boolean Y₀).alg.imp_eq_top_of_le
        hUV)).trans ((map_top (Opens.comap pt.hom)).trans ((Order.StrongAlgebra.orderImp
          (Opens X₀)).imp_eq_top_of_le (OrderHomClass.mono (Opens.comap pt.hom) hUV)).symm)
    · have hU : U = ⊤ := Opens.ext (Set.ext fun ⟨⟨⟩⟩ ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
        by_contra hnot; exact hUV fun ⟨⟨⟩⟩ hy ↦ False.elim (hnot hy)⟩)
      have hV : V = ⊥ := Opens.ext (Set.ext fun ⟨⟨⟩⟩ ↦
        ⟨fun hy ↦ False.elim (hUV fun ⟨⟨⟩⟩ _ ↦ hy), False.elim⟩)
      subst hU hV; classical simp [show ¬ ((⊤ : Opens X₀) ≤ ⊥) from
        fun hle ↦ hle (Set.mem_univ (ULift.up true))]
  have hg₂ : C₂.hom (⟨pt, hpt⟩ : Ao ⟶ Bb) := Or.inr ⟨Or.inr rfl, rfl⟩
  rw [← hEq] at hg₂
  exact hg₂.elim (fun ⟨_, h, _⟩ ↦ hBb_ne_Ao h.symm) (fun ⟨h, _⟩ ↦ hAo_ne_Ab h)

namespace Subcat

/-- The *trivial geometric category* $\mathcal{S}_t$ over `S : Subcat TopCat`. -/
@[expose] def trivialGeom (S : Subcat TopCat.{u}) : Subcat StrongSpaceCat.{u} :=
  S.fullOver (fun A ↦ S.obj A.space ∧ A = StrongSpaceCat.trivial A.space) (fun _ h ↦ h.1)
/-- Object membership in `Subcat.trivialGeom`. -/
@[simp, grind =] theorem trivialGeom_obj (S : Subcat TopCat.{u}) (A : StrongSpaceCat.{u}) :
    S.trivialGeom.obj A ↔ S.obj A.space ∧ A = StrongSpaceCat.trivial A.space := Iff.rfl
/-- `Subcat.trivialGeom S` is full over `S`. -/
theorem isFullOver_trivialGeom (S : Subcat TopCat.{u}) : S.trivialGeom.IsFullOver S :=
  S.isFullOver_fullOver _ _
/-- `Subcat.trivialGeom S` is geometric over `S`. -/
theorem isGeometricOver_trivialGeom (S : Subcat TopCat.{u}) : S.trivialGeom.IsGeometricOver S := by
  refine isGeometricOver_iff.mpr ⟨fun _ h ↦ h.1, fun _ h ↦ h.2.2,
    fun X hX ↦ ⟨(StrongSpaceCat.trivial X).alg, hX, rfl⟩, fun {B} ⟨hB, hBeq⟩ {X} f hf ↦ ?_⟩
  obtain ⟨Y, SB⟩ := B; dsimp only at hB hBeq
  have hSB : SB = (StrongSpaceCat.trivial Y).alg := eq_of_heq (StrongSpaceCat.mk.inj hBeq).2
  subst hSB; exact ⟨(StrongSpaceCat.trivial X).alg, (StrongSpaceCat.trivialHom f).isStrong,
    ⟨S.src_mem hf, rfl⟩, ⟨hB, rfl⟩, hf⟩

section LocallyIndiscrete
variable (S : Subcat TopCat.{u})
  (hLI : ∀ X : TopCat.{u}, S.obj X → TopologicalSpace.IsLocallyIndiscrete X)
/-- The *Boolean geometric category* $\mathcal{S}_b$ over a locally indiscrete subcategory `S`. -/
@[expose] def booleanGeom : Subcat StrongSpaceCat.{u} :=
  S.fullOver (fun A ↦ ∃ hX : S.obj A.space, A = @StrongSpaceCat.boolean A.space (hLI A.space hX))
    (fun _ h ↦ h.choose)
/-- Object membership in `Subcat.booleanGeom`. -/
@[simp, grind =] theorem booleanGeom_obj (A : StrongSpaceCat.{u}) :
    (S.booleanGeom hLI).obj A ↔
      ∃ hX : S.obj A.space, A = @StrongSpaceCat.boolean A.space (hLI A.space hX) := Iff.rfl
/-- `Subcat.booleanGeom S hLI` is full over `S`. -/
theorem isFullOver_booleanGeom : (S.booleanGeom hLI).IsFullOver S := S.isFullOver_fullOver _ _
/-- `Subcat.booleanGeom S hLI` is geometric over `S`. -/
theorem isGeometricOver_booleanGeom : (S.booleanGeom hLI).IsGeometricOver S := by
  refine isGeometricOver_iff.mpr ⟨fun _ ⟨hX, _⟩ ↦ hX, fun _ h ↦ h.2.2,
    fun X hX ↦ ⟨(@StrongSpaceCat.boolean X (hLI X hX)).alg, hX, rfl⟩,
    fun {B} ⟨hB, hBeq⟩ {X} f hf ↦ ?_⟩
  obtain ⟨Y, SB⟩ := B; dsimp only at hB hBeq; have hX : S.obj X := S.src_mem hf
  let _ := hLI X hX; let _ := hLI Y hB
  have hSB : SB = (StrongSpaceCat.boolean Y).alg := eq_of_heq (StrongSpaceCat.mk.inj hBeq).2
  subst hSB; exact ⟨(StrongSpaceCat.boolean X).alg, (StrongSpaceCat.booleanHom f).isStrong,
    ⟨hX, rfl⟩, ⟨hB, rfl⟩, hf⟩

private lemma boolean_eq_trivial_of_bot_eq_top (X : TopCat.{u})
    [TopologicalSpace.IsLocallyIndiscrete X] (h : (⊥ : Opens X) = ⊤) :
    StrongSpaceCat.boolean X = StrongSpaceCat.trivial X := by
  have _ : Subsingleton (Opens X) := subsingleton_of_bot_eq_top h
  exact congrArg (StrongSpaceCat.mk X)
    (Order.StrongAlgebra.ext (funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _))
private lemma mem_boolean_or_trivial_hom_of_full {A B : StrongSpaceCat.{u}} (f : A ⟶ B)
    (hA : ((S.booleanGeom hLI).obj ⊔ S.trivialGeom.obj) A)
    (hB : ((S.booleanGeom hLI).obj ⊔ S.trivialGeom.obj) B) (hf : S.hom f.base) :
    ((S.booleanGeom hLI).hom ⊔ S.trivialGeom.hom) f := by
  rcases hA with ⟨hAX, hAeq⟩ | ⟨hAX, hAeq⟩ <;> rcases hB with ⟨hBX, hBeq⟩ | ⟨hBX, hBeq⟩
  · exact Or.inl ⟨⟨hAX, hAeq⟩, ⟨hBX, hBeq⟩, hf⟩
  · let _ := hLI A.space hAX; have hc := StrongSpaceCat.Hom.comap_core
      (hAeq ▸ StrongSpaceCat.isWeaklyBooleanSpace_boolean A.space)
      (hBeq ▸ StrongSpaceCat.isWeaklyBooleanSpace_trivial B.space) f
    rw [show B.core = ⊤ from hBeq ▸ StrongSpaceCat.core_trivial B.space, map_top,
      show A.core = ⊥ from hAeq ▸ StrongSpaceCat.core_boolean A.space] at hc
    exact Or.inr ⟨⟨hAX, hAeq.trans (boolean_eq_trivial_of_bot_eq_top _ hc.symm)⟩, ⟨hBX, hBeq⟩, hf⟩
  · let _ := hLI A.space hAX; let _ := hLI B.space hBX; have hc := StrongSpaceCat.Hom.comap_core
      (hAeq ▸ StrongSpaceCat.isWeaklyBooleanSpace_trivial A.space)
      (hBeq ▸ StrongSpaceCat.isWeaklyBooleanSpace_boolean B.space) f
    rw [show B.core = ⊥ from hBeq ▸ StrongSpaceCat.core_boolean B.space, map_bot,
      show A.core = ⊤ from hAeq ▸ StrongSpaceCat.core_trivial A.space] at hc
    exact Or.inl ⟨⟨hAX, hAeq.trans (boolean_eq_trivial_of_bot_eq_top _ hc).symm⟩, ⟨hBX, hBeq⟩, hf⟩
  · exact Or.inr ⟨⟨hAX, hAeq⟩, ⟨hBX, hBeq⟩, hf⟩
/-- The union geometric category $\mathcal{S}_{bt} = \mathcal{S}_b \cup \mathcal{S}_t$. -/
def booleanTrivialGeom : Subcat StrongSpaceCat.{u} where
  obj := (S.booleanGeom hLI).obj ⊔ S.trivialGeom.obj
  hom := (S.booleanGeom hLI).hom ⊔ S.trivialGeom.hom
  src_mem h := h.elim (Or.inl ·.1) (Or.inr ·.1); tgt_mem h := h.elim (Or.inl ·.2.1) (Or.inr ·.2.1)
  id_mem h := h.elim (Or.inl ∘ (S.booleanGeom hLI).id_mem) (Or.inr ∘ S.trivialGeom.id_mem)
  comp_mem {_ _ _ f g} hf hg := mem_boolean_or_trivial_hom_of_full S hLI (f ≫ g)
    (hf.elim (Or.inl ·.1) (Or.inr ·.1)) (hg.elim (Or.inl ·.2.1) (Or.inr ·.2.1))
    (S.comp_mem (hf.elim (·.2.2) (·.2.2)) (hg.elim (·.2.2) (·.2.2)))
/-- Object membership in `Subcat.booleanTrivialGeom`. -/
@[simp, grind =] theorem booleanTrivialGeom_obj (A : StrongSpaceCat.{u}) :
    (S.booleanTrivialGeom hLI).obj A ↔ (S.booleanGeom hLI).obj A ∨ S.trivialGeom.obj A := Iff.rfl
/-- Morphism membership in `Subcat.booleanTrivialGeom`. -/
@[simp, grind =] theorem booleanTrivialGeom_hom {A B : StrongSpaceCat.{u}} (f : A ⟶ B) :
    (S.booleanTrivialGeom hLI).hom f ↔ (S.booleanGeom hLI).hom f ∨ S.trivialGeom.hom f := Iff.rfl
/-- `Subcat.booleanTrivialGeom S hLI` is full over `S`. -/
theorem isFullOver_booleanTrivialGeom : (S.booleanTrivialGeom hLI).IsFullOver S :=
  fun f hA hB hf ↦ mem_boolean_or_trivial_hom_of_full S hLI f hA hB hf
/-- `Subcat.booleanTrivialGeom S hLI` is geometric over `S`. -/
theorem isGeometricOver_booleanTrivialGeom : (S.booleanTrivialGeom hLI).IsGeometricOver S := by
  refine isGeometricOver_iff.mpr ⟨fun _ h ↦ h.elim (·.choose) (·.1),
    fun _ h ↦ h.elim (·.2.2) (·.2.2),
    fun X hX ↦ ⟨(StrongSpaceCat.trivial X).alg, Or.inr ⟨hX, rfl⟩⟩, ?_⟩
  rintro B (hB | hB) X f hf
  · obtain ⟨SX, hf', _, hg⟩ := (S.isGeometricOver_booleanGeom hLI).exists_lift hB hf
    exact ⟨SX, hf', Or.inl hg⟩
  · obtain ⟨SX, hf', _, hg⟩ := S.isGeometricOver_trivialGeom.exists_lift hB hf
    exact ⟨SX, hf', Or.inr hg⟩
end LocallyIndiscrete
/-- The subcategory $\mathcal{S}_a$ of all weakly Boolean strong spaces over objects of `S`. -/
@[expose] def allWBIGeom (S : Subcat TopCat.{u}) : Subcat StrongSpaceCat.{u} :=
  S.fullOver (fun A ↦ S.obj A.space ∧ A.IsWeaklyBooleanSpace) (fun _ h ↦ h.1)
/-- Object membership in `Subcat.allWBIGeom`. -/
@[simp, grind =] theorem allWBIGeom_obj (S : Subcat TopCat.{u}) (A : StrongSpaceCat.{u}) :
    S.allWBIGeom.obj A ↔ S.obj A.space ∧ A.IsWeaklyBooleanSpace := Iff.rfl
/-- `Subcat.allWBIGeom S` is full over `S`. -/
theorem isFullOver_allWBIGeom (S : Subcat TopCat.{u}) : S.allWBIGeom.IsFullOver S :=
  S.isFullOver_fullOver _ _
/-- Over any subcategory `S` of locally indiscrete spaces, `S.allWBIGeom` is geometric over `S`. -/
theorem isGeometricOver_allWBIGeom (S : Subcat TopCat.{u})
    (hLI : ∀ X : TopCat.{u}, S.obj X → TopologicalSpace.IsLocallyIndiscrete X) :
    S.allWBIGeom.IsGeometricOver S := by
  refine isGeometricOver_iff.mpr ⟨fun _ h ↦ h.1, fun _ h ↦ h.2.2,
    fun X hX ↦ ⟨(StrongSpaceCat.trivial X).alg, hX, StrongSpaceCat.isWeaklyBooleanSpace_trivial X⟩,
    fun {B} ⟨hBY, hBw⟩ {X} f hf ↦ ?_⟩
  have hX : S.obj X := S.src_mem hf; let _ := hLI X hX
  let _ : BooleanAlgebra (Opens X) := TopologicalSpace.Opens.booleanAlgebraOfLocallyIndiscrete X
  let φ : BoundedLatticeHom (Opens B.space) (Opens X) :=
    { toFun := Opens.comap f.hom, map_sup' := map_sup _, map_inf' := map_inf _,
      map_top' := map_top _, map_bot' := map_bot _ }
  obtain ⟨SX, ⟨hSX, hmap⟩, -⟩ :=
    Order.StrongAlgebra.existsUnique_wbi_lift_of_booleanAlgebra B.alg hBw φ
  exact ⟨SX, hmap, ⟨hX, hSX⟩, ⟨hBY, hBw⟩, hf⟩
end Subcat

/-- The wide subcategory $\mathbf{OI}$ of `TopCat` of open-irreducible continuous maps. -/
@[expose] def openIrreducibleSubcat : Subcat TopCat.{u} where
  obj := ⊤; hom {_ _} f := Topology.IsOpenIrreducibleMap f.hom; src_mem _ := trivial
  tgt_mem _ := trivial; id_mem _ := Topology.IsOpenIrreducibleMap.id; comp_mem hf hg := hg.comp hf
/-- The category of strong spaces with open implications and open-irreducible strong space maps. -/
@[expose] def openGeomCat : Subcat StrongSpaceCat.{u} :=
  openIrreducibleSubcat.{u}.fullOver (fun A ↦ A.alg.IsOpen) (fun _ _ ↦ trivial)
/-- `openGeomCat` is geometric over `openIrreducibleSubcat`. -/
theorem isGeometricOver_openGeomCat :
    openGeomCat.{u}.IsGeometricOver openIrreducibleSubcat.{u} := by
  refine Subcat.isGeometricOver_iff.mpr ⟨fun _ _ ↦ trivial, fun _ h ↦ h.2.2,
    fun X _ ↦ ⟨(StrongSpaceCat.trivial X).alg,
      (Order.StrongAlgebra.isWeaklyBoolean_trivial (Opens X)).1⟩, fun {B} hB {X} f hf ↦ ?_⟩
  obtain ⟨SX, hSX, hmap⟩ := TopologicalSpace.Opens.isOpen_isStrongSpaceMap_transfer hB hf
  exact ⟨SX, (ContinuousMap.ext fun _ ↦ rfl : (⟨⇑f.hom, hf.continuous⟩ : C(X, B.space)) = f.hom) ▸
    hmap, hSX, hB, hf⟩
/-- `openGeomCat` is the greatest geometric category over `openIrreducibleSubcat`. -/
theorem le_openGeomCat_of_isGeometricOver {C : Subcat StrongSpaceCat.{u}}
    (hC : C.IsGeometricOver openIrreducibleSubcat.{u}) : C ≤ openGeomCat.{u} := by
  have hobj : ∀ B : StrongSpaceCat.{u}, C.obj B → B.alg.IsOpen := fun B hB ↦ by
    refine ((TopologicalSpace.Opens.open_preservation_tfae B.space B.alg).out 2 5).mp ?_
    intro X _ f hf; obtain ⟨SX, hf', _, _⟩ := hC.exists_lift hB
      (show openIrreducibleSubcat.hom (TopCat.ofHom ⟨f, hf.continuous⟩) from hf); exact ⟨SX, hf'⟩
  exact ⟨hobj, fun f hf ↦ ⟨hobj _ (C.src_mem hf), hobj _ (C.tgt_mem hf), hC.map_hom hf⟩⟩
/-- The wide subcategory $\mathbf{CI}$ of `TopCat` of closed-irreducible continuous maps. -/
@[expose] def closedIrreducibleSubcat : Subcat TopCat.{u} where
  obj := ⊤; hom {_ _} f := Topology.IsClosedIrreducibleMap f.hom; src_mem _ := trivial
  tgt_mem _ := trivial; id_mem _ := Topology.IsClosedIrreducibleMap.id; comp_mem hf hg := hg.comp hf
/-- The category of strong spaces with closed implications and closed-irreducible strong maps. -/
@[expose] def closedGeomCat : Subcat StrongSpaceCat.{u} :=
  closedIrreducibleSubcat.{u}.fullOver (fun A ↦ A.alg.IsClosed) (fun _ _ ↦ trivial)
/-- `closedGeomCat` is geometric over `closedIrreducibleSubcat`. -/
theorem isGeometricOver_closedGeomCat :
    closedGeomCat.{u}.IsGeometricOver closedIrreducibleSubcat.{u} := by
  refine Subcat.isGeometricOver_iff.mpr ⟨fun _ _ ↦ trivial, fun _ h ↦ h.2.2,
    fun X _ ↦ ⟨(StrongSpaceCat.trivial X).alg,
      (Order.StrongAlgebra.isWeaklyBoolean_trivial (Opens X)).2⟩, fun {B} hB {X} f hf ↦ ?_⟩
  obtain ⟨SX, hSX, hmap⟩ := TopologicalSpace.Opens.isClosed_isStrongSpaceMap_transfer hB hf
  exact ⟨SX, (ContinuousMap.ext fun _ ↦ rfl : (⟨⇑f.hom, hf.continuous⟩ : C(X, B.space)) = f.hom) ▸
    hmap, hSX, hB, hf⟩
/-- `closedGeomCat` is the greatest geometric category over `closedIrreducibleSubcat`. -/
theorem le_closedGeomCat_of_isGeometricOver {C : Subcat StrongSpaceCat.{u}}
    (hC : C.IsGeometricOver closedIrreducibleSubcat.{u}) : C ≤ closedGeomCat.{u} := by
  have hobj : ∀ B : StrongSpaceCat.{u}, C.obj B → B.alg.IsClosed := fun B hB ↦ by
    refine ((TopologicalSpace.Opens.closed_preservation_tfae B.space B.alg).out 2 5).mp ?_
    intro X _ f hf; obtain ⟨SX, hf', _, _⟩ := hC.exists_lift hB
      (show closedIrreducibleSubcat.hom (TopCat.ofHom ⟨f, hf.continuous⟩) from hf); exact ⟨SX, hf'⟩
  exact ⟨hobj, fun f hf ↦ ⟨hobj _ (C.src_mem hf), hobj _ (C.tgt_mem hf), hC.map_hom hf⟩⟩
/-- The wide subcategory $\mathbf{Srj}$ of `TopCat` of continuous surjections. -/
@[expose] def surjectiveSubcat : Subcat TopCat.{u} where
  obj := ⊤; hom {_ _} f := Function.Surjective f.hom; src_mem _ := trivial
  tgt_mem _ := trivial; id_mem _ := Function.surjective_id; comp_mem hf hg := hg.comp hf
/-- The wide subcategory of `StrongSpaceCat` of surjective strong space morphisms. -/
@[expose] def surjectiveGeomCat : Subcat StrongSpaceCat.{u} :=
  surjectiveSubcat.{u}.fullOver ⊤ (fun _ _ ↦ trivial)
/-- `surjectiveGeomCat` is geometric over `surjectiveSubcat`. -/
theorem isGeometricOver_surjectiveGeomCat :
    surjectiveGeomCat.{u}.IsGeometricOver surjectiveSubcat.{u} := by
  refine Subcat.isGeometricOver_iff.mpr ⟨fun _ _ ↦ trivial, fun _ h ↦ h.2.2,
    fun X _ ↦ ⟨(StrongSpaceCat.trivial X).alg, trivial⟩, fun {B} _ {X} f hf ↦ ?_⟩
  let g : Opens X →o Opens B.space :=
    { toFun := fun U ↦ sSup {V : Opens B.space | Opens.comap f.hom V ≤ U}
      monotone' := fun _ _ h₁₂ ↦ sSup_le_sSup fun _ hV ↦ hV.trans h₁₂ }
  have hgf : ∀ W : Opens B.space, g (Opens.comap f.hom W) = W := fun W ↦
    le_antisymm (sSup_le fun V hV y hyV ↦ by obtain ⟨x, rfl⟩ := hf y; exact hV hyV)
      (le_sSup (le_rfl : Opens.comap f.hom W ≤ Opens.comap f.hom W))
  let φ : BoundedLatticeHom (Opens B.space) (Opens X) :=
    { toFun := Opens.comap f.hom, map_sup' := map_sup _, map_inf' := map_inf _,
      map_top' := map_top _, map_bot' := map_bot _ }
  obtain ⟨SX, hmap⟩ := Order.StrongAlgebra.exists_lift_of_leftInverse B.alg φ hgf
  exact ⟨SX, hmap, trivial, trivial, hf⟩
/-- `surjectiveGeomCat` is the greatest geometric category over `surjectiveSubcat`. -/
theorem le_surjectiveGeomCat_of_isGeometricOver {C : Subcat StrongSpaceCat.{u}}
    (hC : C.IsGeometricOver surjectiveSubcat.{u}) : C ≤ surjectiveGeomCat.{u} :=
  ⟨fun _ _ ↦ trivial, fun _ hf ↦ ⟨trivial, trivial, hC.map_hom hf⟩⟩
private lemma isEmbedding_of_subsingleton {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [Subsingleton α] (f : α → β) : _root_.Topology.IsEmbedding f := by
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun U ↦ ?_⟩, fun a b _ ↦ Subsingleton.elim a b⟩
  by_cases hU : U.Nonempty
  · obtain ⟨a, ha⟩ := hU; have hEq : U = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x a ▸ ha
    rw [hEq]; exact ⟨fun _ ↦ isOpen_induced isOpen_univ, fun _ ↦ isOpen_univ⟩
  · have hEq : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hU
    rw [hEq]; exact ⟨fun _ ↦ isOpen_induced isOpen_empty, fun _ ↦ isOpen_empty⟩

namespace Subcat
/-- A subcategory `S` of `TopCat` is *local* if it contains a nonempty space and is closed under
arbitrary topological embeddings into objects of `S`. -/
def IsLocal (S : Subcat TopCat.{u}) : Prop :=
  (∃ X : TopCat.{u}, S.obj X ∧ Nonempty X) ∧ ∀ {X Y : TopCat.{u}} (f : Y ⟶ X),
    S.obj X → _root_.Topology.IsEmbedding f.hom → S.obj Y ∧ S.hom f
/-- Unfolding characterization of `Subcat.IsLocal`. -/
@[grind =] theorem isLocal_def {S : Subcat TopCat.{u}} :
    S.IsLocal ↔ (∃ X : TopCat.{u}, S.obj X ∧ Nonempty X) ∧ ∀ {X Y : TopCat.{u}} (f : Y ⟶ X),
      S.obj X → _root_.Topology.IsEmbedding f.hom → S.obj Y ∧ S.hom f := Iff.rfl
/-- An object `X` is *full* in `S` if `S.obj X` and every map `Y ⟶ X` from `Y` in `S` is in `S`. -/
def IsFullObj (S : Subcat TopCat.{u}) (X : TopCat.{u}) : Prop :=
  S.obj X ∧ ∀ {Y : TopCat.{u}} (f : Y ⟶ X), S.obj Y → S.hom f
/-- Unfolding characterization of `Subcat.IsFullObj`. -/
@[simp, grind =] theorem isFullObj_iff {S : Subcat TopCat.{u}} {X : TopCat.{u}} :
    S.IsFullObj X ↔ S.obj X ∧ ∀ {Y : TopCat.{u}} (f : Y ⟶ X), S.obj Y → S.hom f := Iff.rfl

namespace IsLocal
variable {S : Subcat TopCat.{u}}
/-- Any topological embedding into an object of a local subcategory belongs to `S`. -/
theorem of_isEmbedding (hLoc : S.IsLocal) {X Y : TopCat.{u}} {f : Y ⟶ X} (hX : S.obj X)
    (hf : _root_.Topology.IsEmbedding f.hom) : S.obj Y ∧ S.hom f := hLoc.2 f hX hf
/-- Every singleton space `P` (`[Unique P]`) is an object of any local subcategory `S`. -/
theorem obj_of_unique (hLoc : S.IsLocal) (P : TopCat.{u}) [Unique P] : S.obj P := by
  obtain ⟨X, hX, ⟨x⟩⟩ := hLoc.1
  exact (hLoc.of_isEmbedding hX
    (isEmbedding_of_subsingleton (TopCat.ofHom ⟨fun (_ : P) ↦ x, continuous_const⟩).hom)).1
/-- Any terminal object in a local subcategory `S` of `TopCat` is a singleton space. -/
theorem unique_of_isTerminal (hLoc : S.IsLocal) {T : S.Obj} (hT : Limits.IsTerminal T) :
    Nonempty (Unique T.1) := by
  let P : TopCat.{u} := TopCat.of (ULift.{u} Unit)
  let P' : S.Obj := ⟨P, hLoc.obj_of_unique P⟩; let g : P' ⟶ T := hT.from P'
  refine ⟨⟨⟨g.1.hom (ULift.up ())⟩, fun t ↦ ?_⟩⟩
  let e₁ : P ⟶ T.1 := TopCat.ofHom ⟨fun _ ↦ t, continuous_const⟩
  let e₂ : P ⟶ T.1 := TopCat.ofHom ⟨fun _ ↦ g.1.hom (ULift.up ()), continuous_const⟩
  exact congrArg (fun m : P' ⟶ T ↦ m.1.hom (ULift.up ()))
    (hT.hom_ext ⟨e₁, (hLoc.of_isEmbedding T.2 (isEmbedding_of_subsingleton e₁.hom)).2⟩
      ⟨e₂, (hLoc.of_isEmbedding T.2 (isEmbedding_of_subsingleton e₂.hom)).2⟩)
/-- In a local subcategory `S`, a singleton space `P` is terminal iff `P` is full in `S`. -/
theorem isTerminal_iff_isFullObj (hLoc : S.IsLocal) {P : TopCat.{u}} [Unique P] (hP : S.obj P) :
    Nonempty (Limits.IsTerminal (⟨P, hP⟩ : S.Obj)) ↔ S.IsFullObj P := by
  let _ := hLoc
  refine ⟨fun ⟨hT⟩ ↦ ⟨hP, fun {Y} f hY ↦ ?_⟩, fun hFull ↦ ⟨Limits.IsTerminal.ofUniqueHom
    (fun Y ↦ ⟨TopCat.ofHom ⟨fun _ ↦ default, continuous_const⟩, hFull.2 _ Y.2⟩)
    (fun _ _ ↦ Subtype.ext (TopCat.ext fun _ ↦ Subsingleton.elim _ _))⟩⟩
  let g : (⟨Y, hY⟩ : S.Obj) ⟶ ⟨P, hP⟩ := hT.from ⟨Y, hY⟩
  exact (TopCat.ext fun _ ↦ Subsingleton.elim _ _ : g.1 = f) ▸ g.2
private lemma isFullObj_of_unique_full (hLoc : S.IsLocal) {Q P : TopCat.{u}} [Unique Q]
    [Unique P] (hQ : S.IsFullObj Q) : S.IsFullObj P := by
  have hP : S.obj P := hLoc.obj_of_unique P; refine ⟨hP, fun {Y} f hY ↦ ?_⟩
  let c : Y ⟶ Q := TopCat.ofHom ⟨fun _ ↦ default, continuous_const⟩
  let e : Q ⟶ P := TopCat.ofHom ⟨fun _ ↦ default, continuous_const⟩
  exact (TopCat.ext fun _ ↦ Subsingleton.elim _ _ : c ≫ e = f) ▸
    S.comp_mem (hQ.2 c hY) (hLoc.of_isEmbedding hP (isEmbedding_of_subsingleton e.hom)).2
/-- A local subcategory `S` admits a terminal object iff every singleton space is full in `S`. -/
theorem exists_isTerminal_iff_forall_unique_isFullObj (hLoc : S.IsLocal) :
    (∃ T : S.Obj, Nonempty (Limits.IsTerminal T)) ↔ ∀ P : TopCat.{u}, Unique P → S.IsFullObj P := by
  refine ⟨fun ⟨T, ⟨hT⟩⟩ P hU ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hUT⟩ := hLoc.unique_of_isTerminal hT; let _ := hUT; let _ := hU
    exact hLoc.isFullObj_of_unique_full ((hLoc.isTerminal_iff_isFullObj T.2).mp ⟨hT⟩)
  · have hFull₀ := h (TopCat.of (ULift.{u} Unit)) inferInstance
    exact ⟨⟨_, hFull₀.1⟩, (hLoc.isTerminal_iff_isFullObj hFull₀.1).mpr hFull₀⟩
/-- A local subcategory `S` has a terminal object iff `TopCat.of (ULift Unit)` is full in `S`. -/
theorem exists_isTerminal_iff_isFullObj_unit (hLoc : S.IsLocal) :
    (∃ T : S.Obj, Nonempty (Limits.IsTerminal T)) ↔ S.IsFullObj (TopCat.of (ULift.{u} Unit)) :=
  (hLoc.exists_isTerminal_iff_forall_unique_isFullObj).trans
    ⟨fun h ↦ h _ inferInstance, fun hU P hP ↦ by
      let _ : Unique P := hP; exact hLoc.isFullObj_of_unique_full hU⟩
end IsLocal
end Subcat

/-- The wide subcategory of `TopCat` consisting of all spaces and topological embeddings. -/
@[expose] def embeddingSubcat : Subcat TopCat.{u} where
  obj := ⊤; hom {_ _} f := _root_.Topology.IsEmbedding f.hom; src_mem _ := trivial
  tgt_mem _ := trivial; id_mem _ := _root_.Topology.IsEmbedding.id; comp_mem hf hg := hg.comp hf
/-- `embeddingSubcat` is a local subcategory of `TopCat`. -/
theorem isLocal_embeddingSubcat : embeddingSubcat.{u}.IsLocal :=
  ⟨⟨TopCat.of (ULift.{u} Unit), trivial, ⟨ULift.up ()⟩⟩, fun _ _ hf ↦ ⟨trivial, hf⟩⟩
/-- Although `embeddingSubcat` is local and contains all singletons, it has no terminal object. -/
theorem not_exists_isTerminal_embeddingSubcat :
    ¬ ∃ T : embeddingSubcat.{u}.Obj, Nonempty (Limits.IsTerminal T) := by
  rintro ⟨T, ⟨hT⟩⟩; obtain ⟨hU⟩ := isLocal_embeddingSubcat.unique_of_isTerminal hT; let _ := hU
  let m : (⟨TopCat.of (ULift.{u} Bool), trivial⟩ : embeddingSubcat.{u}.Obj) ⟶ T := hT.from _
  exact Bool.noConfusion (ULift.up.inj
    (m.2.injective (Subsingleton.elim (m.1.hom (ULift.up true)) (m.1.hom (ULift.up false)))))

namespace Subcat
/-- The objects of `S` have unbounded finite cardinality iff every `Fin n` embeds into one. -/
theorem not_exists_finite_natCard_le_iff (S : Subcat TopCat.{u}) :
    (¬ ∃ B : ℕ, ∀ X : TopCat.{u}, S.obj X → Finite X ∧ Nat.card X ≤ B) ↔
      ∀ n : ℕ, ∃ X : TopCat.{u}, S.obj X ∧ Nonempty (Fin n ↪ X) := by
  refine ⟨fun h n ↦ ?_, fun h ⟨B, hB⟩ ↦ ?_⟩
  · obtain ⟨X, hX⟩ := not_forall.mp (not_exists.mp h n); rw [not_imp] at hX
    by_cases hFin : Finite X
    · exact ⟨X, hX.1, ⟨(Fin.castLEEmb (Nat.le_of_lt (Nat.lt_of_not_ge fun hle ↦ hX.2 ⟨hFin, hle⟩)))
        |>.trans (Finite.equivFin X).symm.toEmbedding⟩⟩
    · have _ : Infinite X := not_finite_iff_infinite.mp hFin
      exact ⟨X, hX.1, ⟨Fin.valEmbedding.trans (Infinite.natEmbedding X)⟩⟩
  · obtain ⟨X, hXobj, ⟨e⟩⟩ := h (B + 1); obtain ⟨hFin, hle⟩ := hB X hXobj
    have hcard : B + 1 ≤ Nat.card X := by
      simpa using @Nat.card_le_card_of_injective _ _ hFin e e.injective
    omega

section UnboundedHausdorff
variable (S : Subcat TopCat.{u}) (hHaus : ∀ X : TopCat.{u}, S.obj X → T2Space X)
/-- The geometric category $\mathcal{C}_n$ over a Hausdorff subcategory `S` of spaces `(X, →_M)`
with `|X \ M| ≤ n`. -/
@[expose] def hausdorffBoundedCoreGeom (n : ℕ) : Subcat StrongSpaceCat.{u} :=
  S.fullOver (fun A ↦ ∃ (hX : S.obj A.space) (N : Set A.space) (hN : N.Finite), N.ncard ≤ n ∧
    A = ⟨A.space, @TopologicalSpace.Opens.wbiOfFiniteCompl A.space _ (hHaus A.space hX) N hN⟩)
    (fun _ h ↦ h.choose)
/-- Core-complement characterization of object membership in `Subcat.hausdorffBoundedCoreGeom`. -/
@[simp, grind =] theorem hausdorffBoundedCoreGeom_obj (n : ℕ) (A : StrongSpaceCat.{u}) :
    (S.hausdorffBoundedCoreGeom hHaus n).obj A ↔ S.obj A.space ∧ A.IsWeaklyBooleanSpace ∧
      ((A.core : Set A.space)ᶜ).Finite ∧ ((A.core : Set A.space)ᶜ).ncard ≤ n := by
  obtain ⟨X, SA⟩ := A; refine ⟨?_, ?_⟩
  · rintro ⟨hX, N, hN, hle, hAeq⟩; dsimp only at hX N hN hAeq ⊢; let _ := hHaus X hX
    have hSA : SA = TopologicalSpace.Opens.wbiOfFiniteCompl hN :=
      eq_of_heq (StrongSpaceCat.mk.inj hAeq).2
    subst hSA; have hcompl := TopologicalSpace.Opens.compl_coe_wbiOfFiniteCompl_neg_top hN
    change (((⟨X, _⟩ : StrongSpaceCat.{u}).core : Set X)ᶜ) = N at hcompl
    exact ⟨hX, TopologicalSpace.Opens.isWeaklyBoolean_wbiOfFiniteCompl hN,
      hcompl.symm ▸ hN, hcompl.symm ▸ hle⟩
  · rintro ⟨hX, hWBS, hFin, hle⟩; let _ := hHaus X hX
    dsimp only [StrongSpaceCat.core_def,
      StrongSpaceCat.isWeaklyBooleanSpace_def] at hX hWBS hFin hle ⊢
    refine ⟨hX, (SA.neg ⊤ : Set X)ᶜ, hFin, hle, congrArg (StrongSpaceCat.mk X)
      (Order.StrongAlgebra.eq_of_isWeaklyBoolean_of_neg_top_eq hWBS
        (TopologicalSpace.Opens.isWeaklyBoolean_wbiOfFiniteCompl hFin) ?_)⟩
    rw [TopologicalSpace.Opens.wbiOfFiniteCompl_neg_top]; ext x; simp
/-- Over any Hausdorff subcategory `S` with injective morphisms, each `C_n` is geometric over `S`.
-/
theorem isGeometricOver_hausdorffBoundedCoreGeom
    (hInj : ∀ {X Y : TopCat.{u}} (f : X ⟶ Y), S.hom f → Function.Injective f.hom) (n : ℕ) :
    (S.hausdorffBoundedCoreGeom hHaus n).IsGeometricOver S := by
  refine isGeometricOver_iff.mpr ⟨fun _ h ↦ h.choose, fun _ h ↦ h.2.2,
    fun X hX ↦ ⟨(StrongSpaceCat.trivial X).alg, ?_⟩, fun {B} hB {X} f hf ↦ ?_⟩
  · change (S.hausdorffBoundedCoreGeom hHaus n).obj (StrongSpaceCat.trivial X)
    rw [hausdorffBoundedCoreGeom_obj, StrongSpaceCat.core_trivial]
    exact ⟨hX, StrongSpaceCat.isWeaklyBooleanSpace_trivial X, by simp, by simp⟩
  · obtain ⟨_, hBw, hBfin, hBle⟩ := (hausdorffBoundedCoreGeom_obj S hHaus n B).mp hB
    have hX : S.obj X := S.src_mem hf; let _ := hHaus X hX
    let NX : Set X := f.hom ⁻¹' (B.core : Set B.space)ᶜ
    have hNX_fin : NX.Finite := hBfin.preimage (hInj f hf).injOn
    have hNX_le : NX.ncard ≤ n := (Set.ncard_image_of_injective NX (hInj f hf) ▸
      Set.ncard_le_ncard (Set.image_preimage_subset f.hom _) hBfin).trans hBle
    let SX : Order.StrongAlgebra (Opens X) := TopologicalSpace.Opens.wbiOfFiniteCompl hNX_fin
    have hf_str : Topology.IsStrongSpaceMap SX B.alg f.hom := by
      rw [Topology.isStrongSpaceMap_iff_comap_neg_top_eq
        (TopologicalSpace.Opens.isWeaklyBoolean_wbiOfFiniteCompl hNX_fin) hBw f.hom,
        TopologicalSpace.Opens.wbiOfFiniteCompl_neg_top, ← StrongSpaceCat.core_def]
      ext x; simp [NX]
    have hcompl := TopologicalSpace.Opens.compl_coe_wbiOfFiniteCompl_neg_top hNX_fin
    change (((⟨X, SX⟩ : StrongSpaceCat.{u}).core : Set X)ᶜ) = NX at hcompl
    exact ⟨SX, hf_str, ⟨(hausdorffBoundedCoreGeom_obj S hHaus n ⟨X, SX⟩).mpr
      ⟨hX, TopologicalSpace.Opens.isWeaklyBoolean_wbiOfFiniteCompl hNX_fin,
        hcompl.symm ▸ hNX_fin, hcompl.symm ▸ hNX_le⟩, hB, hf⟩⟩
/-- When `S` has unbounded finite sizes, `S.hausdorffBoundedCoreGeom hHaus` is strictly increasing.
-/
theorem strictMono_hausdorffBoundedCoreGeom
    (hUnb : ¬ ∃ B : ℕ, ∀ X : TopCat.{u}, S.obj X → Finite X ∧ Nat.card X ≤ B) :
    StrictMono (S.hausdorffBoundedCoreGeom hHaus) := by
  have hmono : ∀ n A, (S.hausdorffBoundedCoreGeom hHaus n).obj A →
      (S.hausdorffBoundedCoreGeom hHaus (n + 1)).obj A := fun n A hA ↦ by
    rw [hausdorffBoundedCoreGeom_obj] at hA ⊢
    exact ⟨hA.1, hA.2.1, hA.2.2.1, Nat.le_succ_of_le hA.2.2.2⟩
  refine strictMono_nat_of_lt_succ fun n ↦ lt_of_le_not_ge
    ⟨hmono n, fun f hf ↦ ⟨hmono n _ hf.1, hmono n _ hf.2.1, hf.2.2⟩⟩ fun hle ↦ ?_
  obtain ⟨X, hX, ⟨e⟩⟩ := (S.not_exists_finite_natCard_le_iff.mp hUnb) (n + 1)
  let _ := hHaus X hX; have hN_fin : (Set.range e).Finite := Set.finite_range e
  have hN_card : (Set.range e).ncard = n + 1 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ e.injective,
      Set.ncard_univ, Nat.card_fin]
  let A : StrongSpaceCat.{u} := ⟨X, TopologicalSpace.Opens.wbiOfFiniteCompl hN_fin⟩
  have hcompl := TopologicalSpace.Opens.compl_coe_wbiOfFiniteCompl_neg_top hN_fin
  change ((A.core : Set X)ᶜ) = Set.range e at hcompl
  have hA_n := hle.1 A ((hausdorffBoundedCoreGeom_obj S hHaus (n + 1) A).mpr ⟨hX,
    TopologicalSpace.Opens.isWeaklyBoolean_wbiOfFiniteCompl hN_fin, hcompl.symm ▸ hN_fin,
    by rw [hcompl, hN_card]⟩)
  rw [hausdorffBoundedCoreGeom_obj, hcompl, hN_card] at hA_n
  exact Nat.not_succ_le_self n hA_n.2.2.2
end UnboundedHausdorff
/-- Over any Hausdorff subcategory `S` with injective morphisms of unbounded finite size, there are
infinitely many geometric categories over `S`. -/
theorem infinite_isGeometricOver_of_t2Space_of_injective (S : Subcat TopCat.{u})
    (hHaus : ∀ X : TopCat.{u}, S.obj X → T2Space X)
    (hInj : ∀ {X Y : TopCat.{u}} (f : X ⟶ Y), S.hom f → Function.Injective f.hom)
    (hUnb : ¬ ∃ B : ℕ, ∀ X : TopCat.{u}, S.obj X → Finite X ∧ Nat.card X ≤ B) :
    {C : Subcat StrongSpaceCat.{u} | C.IsGeometricOver S}.Infinite := by
  refine (Set.infinite_range_of_injective
    (S.strictMono_hausdorffBoundedCoreGeom hHaus hUnb).injective).mono ?_
  rintro C ⟨n, rfl⟩; exact S.isGeometricOver_hausdorffBoundedCoreGeom hHaus hInj n
end Subcat
end Papers.arxiv_2405_04625
