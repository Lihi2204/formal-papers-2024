module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswadeep Karmakar, Deepanshi Saraf,
   Mahender Singh, "Generalized (co)homology of symmetric quandles over homogeneous Beck
   modules", arXiv:2401.14143 (arXiv:2401.14143v1), https://arxiv.org/abs/2401.14143, DOI:
   https://doi.org/10.1016/j.jpaa.2025.107956. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Data.ZMod.Defs

/-!
# Trunks, Trunk Maps, and Natural Transformations

This module formalizes trunks, trunk maps, trunks associated to categories (in particular `Ab`),
and natural transformations of trunk maps into categories, following Fenn--Rourke--Sanderson and
Section 2.2 and Section 3 of Karmakar--Saraf--Singh (`arXiv:2401.14143v1`).

## Main declarations

* `Trunk`: a trunk consisting of objects, morphisms, and preferred squares.
* `TrunkMap`: a morphism of trunks preserving preferred squares, with `id`, `comp`, and
  extensionality, associativity, and unit laws.
* `Trunk.ofCategory`, `TrunkMap.ofFunctor`, `abTrunk`: the trunk associated to a category `C`,
  functoriality of `TrunkMap.ofFunctor`, and the trunk `abTrunk` of `AddCommGrpCat`.
* `TrunkNatTrans`, `TrunkNatTrans.instCategory`, `TrunkNatTrans.isoOfComponents`,
  `TrunkNatTrans.isIso_iff_isIso_app`: natural transformations between trunk maps into a category,
  their functor-style category structure, and componentwise isomorphism characterization.
* `TrunkNatTrans.instAddCommGroup`, `TrunkNatTrans.instPreadditive`: pointwise abelian group
  structure on natural transformations and preadditive structure on
  `TrunkMap S (Trunk.ofCategory C)` (and hence on `TrunkMap S abTrunk`) whenever `C` is
  preadditive.
* `twoObjTrunk`, `noSquareTrunk`, `twoObjToAbTrunk`, `twoObjEndo`: concrete examples showing
  trunks not induced by any category and a nontrivial trunk map and endomorphism over `ZMod 2` and
  `ZMod 4`.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  - Section 2.2 (`lines 182–207`): `Trunk`, `TrunkMap`, `Trunk.ofCategory`,
    `TrunkMap.ofFunctor`, `abTrunk`.
  - Section 3, Definition `\label{map}` and Remark (`lines 323–337`): `TrunkNatTrans`,
    `TrunkNatTrans.instCategory`, `TrunkNatTrans.isoOfComponents`,
    `TrunkNatTrans.isIso_iff_isIso_app`, `TrunkNatTrans.instAddCommGroup`,
    `TrunkNatTrans.instPreadditive`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_14143

open CategoryTheory

universe u v u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

/-! ### Trunks -/

/-- A trunk (Fenn--Rourke--Sanderson) consists of a type of objects `Obj`, morphism types
`Hom A B`, and a predicate `IsPreferredSquare f g h i` designating preferred squares with top `f`,
left `g`, right `h`, and bottom `i`. Unlike a category, a trunk does not require identities or
composition. -/
structure Trunk : Type (max (u + 1) (v + 1)) where
  /-- The type of objects of the trunk. -/
  Obj : Type u
  /-- The type of morphisms between two objects of the trunk. -/
  Hom : Obj → Obj → Type v
  /-- Preferred squares with top `f : Hom A B`, left `g : Hom A C`, right `h : Hom B D`, and
  bottom `i : Hom C D`. -/
  IsPreferredSquare : ∀ {A B C D : Obj}, Hom A B → Hom A C → Hom B D → Hom C D → Prop

/-! ### Trunk Maps -/

/-- A trunk map `F : TrunkMap S T` assigns an object `F.obj A : T.Obj` to each `A : S.Obj` and a
morphism `F.map f : T.Hom (F.obj A) (F.obj B)` to each `f : S.Hom A B`, sending preferred squares
in `S` to preferred squares in `T`. -/
structure TrunkMap (S : Trunk.{u₁, v₁}) (T : Trunk.{u₂, v₂}) :
    Type (max u₁ v₁ u₂ v₂) where
  /-- The action of a trunk map on objects. -/
  obj : S.Obj → T.Obj
  /-- The action of a trunk map on morphisms. -/
  map : ∀ {A B : S.Obj}, S.Hom A B → T.Hom (obj A) (obj B)
  /-- Trunk maps preserve preferred squares. -/
  map_square' : ∀ {A B C D : S.Obj} {f : S.Hom A B} {g : S.Hom A C}
    {h : S.Hom B D} {i : S.Hom C D},
    S.IsPreferredSquare f g h i → T.IsPreferredSquare (map f) (map g) (map h) (map i)

namespace TrunkMap

section Basic

variable {S : Trunk.{u₁, v₁}} {T : Trunk.{u₂, v₂}}

/-- Extensionality for trunk maps via objectwise equality and heterogeneous equality on
morphisms. -/
@[ext]
theorem ext {F G : TrunkMap S T} (hobj : ∀ A, F.obj A = G.obj A)
    (hmap : ∀ {A B : S.Obj} (f : S.Hom A B), F.map f ≍ G.map f) : F = G := by
  obtain ⟨Fobj, Fmap, _⟩ := F
  obtain ⟨Gobj, Gmap, _⟩ := G
  obtain rfl : Fobj = Gobj := funext hobj
  congr 1
  funext A B f
  exact eq_of_heq (hmap f)

/-- A trunk map preserves preferred squares. -/
theorem map_square (F : TrunkMap S T) {A B C D : S.Obj} {f : S.Hom A B} {g : S.Hom A C}
    {h : S.Hom B D} {i : S.Hom C D} (hsq : S.IsPreferredSquare f g h i) :
    T.IsPreferredSquare (F.map f) (F.map g) (F.map h) (F.map i) :=
  F.map_square' hsq

/-- Congruence on objects for equal trunk maps. -/
theorem congr_obj {F G : TrunkMap S T} (h : F = G) (A : S.Obj) : F.obj A = G.obj A := by
  rw [h]

/-- Congruence on morphisms for a single trunk map. -/
theorem congr_map (F : TrunkMap S T) {A B : S.Obj} {f g : S.Hom A B} (h : f = g) :
    F.map f = F.map g := by
  rw [h]

end Basic

section IdComp

/-- The identity trunk map on a trunk `S`. -/
def id (S : Trunk.{u, v}) : TrunkMap S S where
  obj A := A
  map f := f
  map_square' hsq := hsq

/-- Endomorphism trunk maps on `S` are inhabited by `TrunkMap.id S`. -/
instance instInhabited (S : Trunk.{u, v}) : Inhabited (TrunkMap S S) :=
  ⟨TrunkMap.id S⟩

@[simp, grind =]
theorem id_obj {S : Trunk.{u, v}} (A : S.Obj) : (TrunkMap.id S).obj A = A := rfl

@[simp, grind =]
theorem id_map {S : Trunk.{u, v}} {A B : S.Obj} (f : S.Hom A B) :
    (TrunkMap.id S).map f = f := rfl

/-- Composition of trunk maps `F : TrunkMap S T` and `G : TrunkMap T U`. -/
def comp {S : Trunk.{u₁, v₁}} {T : Trunk.{u₂, v₂}} {U : Trunk.{u₃, v₃}}
    (F : TrunkMap S T) (G : TrunkMap T U) : TrunkMap S U where
  obj A := G.obj (F.obj A)
  map f := G.map (F.map f)
  map_square' hsq := G.map_square' (F.map_square' hsq)

@[simp, grind =]
theorem comp_obj {S : Trunk.{u₁, v₁}} {T : Trunk.{u₂, v₂}} {U : Trunk.{u₃, v₃}}
    (F : TrunkMap S T) (G : TrunkMap T U) (A : S.Obj) :
    (F.comp G).obj A = G.obj (F.obj A) := rfl

@[simp, grind =]
theorem comp_map {S : Trunk.{u₁, v₁}} {T : Trunk.{u₂, v₂}} {U : Trunk.{u₃, v₃}}
    (F : TrunkMap S T) (G : TrunkMap T U) {A B : S.Obj} (f : S.Hom A B) :
    (F.comp G).map f = G.map (F.map f) := rfl

@[simp, grind =]
theorem comp_id {S : Trunk.{u₁, v₁}} {T : Trunk.{u₂, v₂}} (F : TrunkMap S T) :
    F.comp (TrunkMap.id T) = F := rfl

@[simp, grind =]
theorem id_comp {S : Trunk.{u₁, v₁}} {T : Trunk.{u₂, v₂}} (F : TrunkMap S T) :
    (TrunkMap.id S).comp F = F := rfl

@[simp, grind =]
theorem comp_assoc {S : Trunk.{u₁, v₁}} {T : Trunk.{u₂, v₂}} {U : Trunk.{u₃, v₃}}
    {V : Trunk.{u₄, v₄}} (F : TrunkMap S T) (G : TrunkMap T U) (H : TrunkMap U V) :
    (F.comp G).comp H = F.comp (G.comp H) := rfl

end IdComp

end TrunkMap

/-! ### Trunks Associated to Categories and Abelian Groups -/

section OfCategory

/-- The trunk `Trunk.ofCategory C` associated to a category `C`, with the same objects and
morphisms as `C`, and preferred squares given by commutative squares `f ≫ h = g ≫ i`. -/
abbrev Trunk.ofCategory (C : Type u) [Category.{v} C] : Trunk.{u, v} where
  Obj := C
  Hom X Y := X ⟶ Y
  IsPreferredSquare f g h i := f ≫ h = g ≫ i

@[simp]
theorem Trunk.ofCategory_obj (C : Type u) [Category.{v} C] :
    (Trunk.ofCategory C).Obj = C := rfl

@[simp]
theorem Trunk.ofCategory_hom (C : Type u) [Category.{v} C] (X Y : C) :
    (Trunk.ofCategory C).Hom X Y = (X ⟶ Y) := rfl

@[simp]
theorem Trunk.ofCategory_isPreferredSquare_iff (C : Type u) [Category.{v} C]
    {A B C' D : C} (f : A ⟶ B) (g : A ⟶ C') (h : B ⟶ D) (i : C' ⟶ D) :
    (Trunk.ofCategory C).IsPreferredSquare f g h i ↔ f ≫ h = g ≫ i := Iff.rfl

/-- A trunk map into `Trunk.ofCategory C` sends every preferred square to a commutative square in
`C`. -/
theorem TrunkMap.map_comm {S : Trunk.{u₁, v₁}} {C : Type u₂} [Category.{v₂} C]
    (F : TrunkMap S (Trunk.ofCategory C)) {A B C' D : S.Obj}
    {f : S.Hom A B} {g : S.Hom A C'} {h : S.Hom B D} {i : S.Hom C' D}
    (hsq : S.IsPreferredSquare f g h i) :
    F.map f ≫ F.map h = F.map g ≫ F.map i :=
  F.map_square hsq

/-- A functor `F : C ⥤ D` induces a trunk map `TrunkMap.ofFunctor F` between the associated
trunks. -/
def TrunkMap.ofFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : TrunkMap (Trunk.ofCategory C) (Trunk.ofCategory D) where
  obj := F.obj
  map := F.map
  map_square' {A B C' D'} {f g h i} hsq := by
    change F.map f ≫ F.map h = F.map g ≫ F.map i
    rw [← F.map_comp, ← F.map_comp, hsq]

@[simp, grind =]
theorem TrunkMap.ofFunctor_obj {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) (X : C) :
    (TrunkMap.ofFunctor F).obj X = F.obj X := rfl

@[simp, grind =]
theorem TrunkMap.ofFunctor_map {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    (TrunkMap.ofFunctor F).map f = F.map f := rfl

@[simp, grind =]
theorem TrunkMap.ofFunctor_id (C : Type u) [Category.{v} C] :
    TrunkMap.ofFunctor (𝟭 C) = TrunkMap.id (Trunk.ofCategory C) := rfl

@[simp, grind =]
theorem TrunkMap.ofFunctor_comp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] (F : C ⥤ D) (G : D ⥤ E) :
    TrunkMap.ofFunctor (F ⋙ G) = (TrunkMap.ofFunctor F).comp (TrunkMap.ofFunctor G) := rfl

/-- The trunk associated to the category `AddCommGrpCat` of abelian groups. -/
abbrev abTrunk : Trunk.{u + 1, u} := Trunk.ofCategory AddCommGrpCat.{u}

/-- Definitional unfolding of `abTrunk`. -/
theorem abTrunk_def : abTrunk.{u} = Trunk.ofCategory AddCommGrpCat.{u} := rfl

/-- Characterization of preferred squares in `abTrunk`. -/
@[simp]
theorem abTrunk_isPreferredSquare_iff {A B C' D : AddCommGrpCat.{u}}
    (f : A ⟶ B) (g : A ⟶ C') (h : B ⟶ D) (i : C' ⟶ D) :
    abTrunk.IsPreferredSquare f g h i ↔ f ≫ h = g ≫ i := Iff.rfl

end OfCategory

/-! ### Natural Transformations of Trunk Maps into a Category -/

/-- A natural transformation between trunk maps `F G : TrunkMap S (Trunk.ofCategory C)` from a
trunk `S` into a category `C` is a family of morphisms `app A : F.obj A ⟶ G.obj A` satisfying the
naturality square `F.map f ≫ app B = app A ≫ G.map f` for every morphism `f : S.Hom A B`. -/
structure TrunkNatTrans {S : Trunk.{u₁, v₁}} {C : Type u₂} [Category.{v₂} C]
    (F G : TrunkMap S (Trunk.ofCategory C)) : Type (max u₁ v₂) where
  /-- The component morphism at an object `A : S.Obj`. -/
  app : ∀ A : S.Obj, F.obj A ⟶ G.obj A
  /-- Naturality along every morphism `f : S.Hom A B`. -/
  naturality : ∀ {A B : S.Obj} (f : S.Hom A B), F.map f ≫ app B = app A ≫ G.map f := by
    cat_disch

attribute [reassoc (attr := simp)] TrunkNatTrans.naturality

namespace TrunkNatTrans

section Category

variable {S : Trunk.{u₁, v₁}} {C : Type u₂} [Category.{v₂} C]

/-- Two natural transformations of trunk maps are equal if their components agree at every object
of `S`. -/
theorem ext' {F G : TrunkMap S (Trunk.ofCategory C)} {α β : TrunkNatTrans F G}
    (h : ∀ A : S.Obj, α.app A = β.app A) : α = β := by
  obtain ⟨αapp, _⟩ := α
  obtain ⟨βapp, _⟩ := β
  congr 1
  exact funext h

/-- The identity natural transformation on a trunk map `F : TrunkMap S (Trunk.ofCategory C)`. -/
protected def id (F : TrunkMap S (Trunk.ofCategory C)) : TrunkNatTrans F F where
  app A := 𝟙 (F.obj A)
  naturality f := by simp

/-- Vertical composition of natural transformations of trunk maps into `C`. -/
protected def comp {F G H : TrunkMap S (Trunk.ofCategory C)}
    (α : TrunkNatTrans F G) (β : TrunkNatTrans G H) : TrunkNatTrans F H where
  app A := α.app A ≫ β.app A
  naturality f := by
    rw [← Category.assoc, α.naturality f, Category.assoc, β.naturality f, Category.assoc]

/-- Category structure on trunk maps `TrunkMap S (Trunk.ofCategory C)` with natural
transformations as morphisms. -/
instance instCategory : Category.{max u₁ v₂} (TrunkMap S (Trunk.ofCategory C)) where
  Hom F G := TrunkNatTrans F G
  id F := TrunkNatTrans.id F
  comp α β := TrunkNatTrans.comp α β
  id_comp α := ext' fun A ↦ Category.id_comp (α.app A)
  comp_id α := ext' fun A ↦ Category.comp_id (α.app A)
  assoc α β γ := ext' fun A ↦ Category.assoc (α.app A) (β.app A) (γ.app A)

/-- Extensionality for morphisms in `TrunkMap S (Trunk.ofCategory C)`. -/
@[ext]
theorem ext {F G : TrunkMap S (Trunk.ofCategory C)} {α β : F ⟶ G}
    (h : ∀ A : S.Obj, α.app A = β.app A) : α = β :=
  ext' h

/-- Injectivity of component evaluation `α ↦ α.app`. -/
theorem app_injective {F G : TrunkMap S (Trunk.ofCategory C)} :
    Function.Injective (fun α : F ⟶ G ↦ α.app) :=
  fun _ _ h ↦ ext fun A ↦ congrFun h A

/-- Congruence on components for equal natural transformations of trunk maps. -/
theorem congr_app {F G : TrunkMap S (Trunk.ofCategory C)} {α β : F ⟶ G}
    (h : α = β) (A : S.Obj) : α.app A = β.app A := by
  rw [h]

@[simp, grind =]
theorem id_app (F : TrunkMap S (Trunk.ofCategory C)) (A : S.Obj) :
    (𝟙 F : F ⟶ F).app A = 𝟙 (F.obj A) := rfl

@[simp, grind =]
theorem comp_app {F G H : TrunkMap S (Trunk.ofCategory C)} (α : F ⟶ G) (β : G ⟶ H)
    (A : S.Obj) :
    (α ≫ β).app A = α.app A ≫ β.app A := rfl

/-- Left whiskering of a natural transformation along a trunk map `H : TrunkMap S' S`. -/
def whiskerLeft {S' : Trunk.{u₃, v₃}} (H : TrunkMap S' S)
    {F G : TrunkMap S (Trunk.ofCategory C)} (α : F ⟶ G) : H.comp F ⟶ H.comp G where
  app A := α.app (H.obj A)
  naturality f := α.naturality (H.map f)

@[simp, grind =]
theorem whiskerLeft_app {S' : Trunk.{u₃, v₃}} (H : TrunkMap S' S)
    {F G : TrunkMap S (Trunk.ofCategory C)} (α : F ⟶ G) (A : S'.Obj) :
    (whiskerLeft H α).app A = α.app (H.obj A) := rfl

/-- Right whiskering of a natural transformation along a functor `K : C ⥤ D`. -/
def whiskerRight {D : Type u₃} [Category.{v₃} D]
    {F G : TrunkMap S (Trunk.ofCategory C)} (α : F ⟶ G) (K : C ⥤ D) :
    F.comp (TrunkMap.ofFunctor K) ⟶ G.comp (TrunkMap.ofFunctor K) where
  app A := K.map (α.app A)
  naturality f := by
    change K.map (F.map f) ≫ K.map (α.app _) = K.map (α.app _) ≫ K.map (G.map f)
    rw [← K.map_comp, ← K.map_comp, α.naturality f]

@[simp, grind =]
theorem whiskerRight_app {D : Type u₃} [Category.{v₃} D]
    {F G : TrunkMap S (Trunk.ofCategory C)} (α : F ⟶ G) (K : C ⥤ D) (A : S.Obj) :
    (whiskerRight α K).app A = K.map (α.app A) := rfl

/-- Precomposition with a trunk map `H : TrunkMap S' S` as a functor between categories of trunk
maps into `C`. -/
def precompFunctor {S' : Trunk.{u₃, v₃}} (H : TrunkMap S' S) (C : Type u₂) [Category.{v₂} C] :
    TrunkMap S (Trunk.ofCategory C) ⥤ TrunkMap S' (Trunk.ofCategory C) where
  obj F := H.comp F
  map α := whiskerLeft H α
  map_id F := by ext A; rfl
  map_comp α β := by ext A; rfl

@[simp]
theorem precompFunctor_obj {S' : Trunk.{u₃, v₃}} (H : TrunkMap S' S)
    (F : TrunkMap S (Trunk.ofCategory C)) :
    (precompFunctor H C).obj F = H.comp F := rfl

@[simp]
theorem precompFunctor_map {S' : Trunk.{u₃, v₃}} (H : TrunkMap S' S)
    {F G : TrunkMap S (Trunk.ofCategory C)} (α : F ⟶ G) :
    (precompFunctor H C).map α = whiskerLeft H α := rfl

end Category

section Isomorphism

variable {S : Trunk.{u₁, v₁}} {C : Type u₂} [Category.{v₂} C]

/-- Extract the component isomorphism `F.obj A ≅ G.obj A` from an isomorphism `e : F ≅ G` of
trunk maps into `C`. -/
def isoApp {F G : TrunkMap S (Trunk.ofCategory C)} (e : F ≅ G) (A : S.Obj) :
    F.obj A ≅ G.obj A where
  hom := e.hom.app A
  inv := e.inv.app A
  hom_inv_id := by rw [← comp_app, Iso.hom_inv_id, id_app]
  inv_hom_id := by rw [← comp_app, Iso.inv_hom_id, id_app]

@[simp, grind =]
theorem isoApp_hom {F G : TrunkMap S (Trunk.ofCategory C)} (e : F ≅ G) (A : S.Obj) :
    (isoApp e A).hom = e.hom.app A := rfl

@[simp, grind =]
theorem isoApp_inv {F G : TrunkMap S (Trunk.ofCategory C)} (e : F ≅ G) (A : S.Obj) :
    (isoApp e A).inv = e.inv.app A := rfl

/-- Construct an isomorphism `F ≅ G` of trunk maps into `C` from component isomorphisms
satisfying naturality in the forward direction. -/
def isoOfComponents {F G : TrunkMap S (Trunk.ofCategory C)}
    (app : ∀ A : S.Obj, F.obj A ≅ G.obj A)
    (naturality : ∀ {A B : S.Obj} (f : S.Hom A B),
      F.map f ≫ (app B).hom = (app A).hom ≫ G.map f := by cat_disch) :
    F ≅ G where
  hom :=
    { app := fun A ↦ (app A).hom
      naturality := naturality }
  inv :=
    { app := fun A ↦ (app A).inv
      naturality := fun {A B} f ↦ by
        have h : (app A).inv ≫ (F.map f ≫ (app B).hom) ≫ (app B).inv =
            (app A).inv ≫ ((app A).hom ≫ G.map f) ≫ (app B).inv := by
          rw [naturality f]
        exact (by simpa [Category.assoc] using h :
          (app A).inv ≫ F.map f = G.map f ≫ (app B).inv).symm }
  hom_inv_id := by ext A; simp
  inv_hom_id := by ext A; simp

@[simp, grind =]
theorem isoOfComponents_hom_app {F G : TrunkMap S (Trunk.ofCategory C)}
    (app : ∀ A : S.Obj, F.obj A ≅ G.obj A)
    (naturality : ∀ {A B : S.Obj} (f : S.Hom A B),
      F.map f ≫ (app B).hom = (app A).hom ≫ G.map f) (A : S.Obj) :
    (isoOfComponents app naturality).hom.app A = (app A).hom := rfl

@[simp, grind =]
theorem isoOfComponents_inv_app {F G : TrunkMap S (Trunk.ofCategory C)}
    (app : ∀ A : S.Obj, F.obj A ≅ G.obj A)
    (naturality : ∀ {A B : S.Obj} (f : S.Hom A B),
      F.map f ≫ (app B).hom = (app A).hom ≫ G.map f) (A : S.Obj) :
    (isoOfComponents app naturality).inv.app A = (app A).inv := rfl

@[simp]
theorem isoOfComponents_isoApp {F G : TrunkMap S (Trunk.ofCategory C)}
    (app : ∀ A : S.Obj, F.obj A ≅ G.obj A)
    (naturality : ∀ {A B : S.Obj} (f : S.Hom A B),
      F.map f ≫ (app B).hom = (app A).hom ≫ G.map f) (A : S.Obj) :
    isoApp (isoOfComponents app naturality) A = app A := by
  ext; rfl

/-- Every component of an isomorphism of trunk maps is an isomorphism in `C`. -/
instance instIsIsoApp {F G : TrunkMap S (Trunk.ofCategory C)} (α : F ⟶ G) [IsIso α]
    (A : S.Obj) : IsIso (α.app A) :=
  (isoApp (asIso α) A).isIso_hom

@[simp]
theorem isIso_inv_app {F G : TrunkMap S (Trunk.ofCategory C)} (α : F ⟶ G) [IsIso α]
    (A : S.Obj) : (inv α).app A = inv (α.app A) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← comp_app, IsIso.hom_inv_id, id_app]

/-- A natural transformation of trunk maps whose components are all isomorphisms is an
isomorphism. -/
theorem isIso_of_isIso_app {F G : TrunkMap S (Trunk.ofCategory C)} (α : F ⟶ G)
    [∀ A : S.Obj, IsIso (α.app A)] : IsIso α :=
  (isoOfComponents (fun A ↦ asIso (α.app A)) (fun {A B} f ↦ by simp)).isIso_hom

/-- A natural transformation of trunk maps into a category `C` is an isomorphism if and only if
every component morphism is an isomorphism in `C`. -/
theorem isIso_iff_isIso_app {F G : TrunkMap S (Trunk.ofCategory C)} (α : F ⟶ G) :
    IsIso α ↔ ∀ A : S.Obj, IsIso (α.app A) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ isIso_of_isIso_app α⟩

end Isomorphism

/-! ### Preadditive Structure on Trunk Maps into a Preadditive Category -/

section Preadditive

variable {S : Trunk.{u₁, v₁}} {C : Type u₂} [Category.{v₂} C] [Preadditive C]

/-- The zero natural transformation between trunk maps into a preadditive category. -/
instance instZero {F G : TrunkMap S (Trunk.ofCategory C)} : Zero (F ⟶ G) where
  zero := { app := fun _ ↦ 0 }

/-- Pointwise addition of natural transformations between trunk maps into a preadditive
category. -/
instance instAdd {F G : TrunkMap S (Trunk.ofCategory C)} : Add (F ⟶ G) where
  add α β :=
    { app := fun A ↦ α.app A + β.app A
      naturality := fun {A B} f ↦ by
        simp [Preadditive.comp_add, Preadditive.add_comp] }

/-- Pointwise negation of natural transformations between trunk maps into a preadditive
category. -/
instance instNeg {F G : TrunkMap S (Trunk.ofCategory C)} : Neg (F ⟶ G) where
  neg α :=
    { app := fun A ↦ -α.app A
      naturality := fun {A B} f ↦ by simp }

/-- Pointwise subtraction of natural transformations between trunk maps into a preadditive
category. -/
instance instSub {F G : TrunkMap S (Trunk.ofCategory C)} : Sub (F ⟶ G) where
  sub α β :=
    { app := fun A ↦ α.app A - β.app A
      naturality := fun {A B} f ↦ by
        simp [Preadditive.comp_sub, Preadditive.sub_comp] }

/-- Pointwise `ℕ`-scalar multiplication on natural transformations into a preadditive category. -/
instance instSMulNat {F G : TrunkMap S (Trunk.ofCategory C)} : SMul ℕ (F ⟶ G) where
  smul n α :=
    { app := fun A ↦ n • α.app A
      naturality := fun {A B} f ↦ by
        rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, α.naturality f] }

/-- Pointwise `ℤ`-scalar multiplication on natural transformations into a preadditive category. -/
instance instSMulInt {F G : TrunkMap S (Trunk.ofCategory C)} : SMul ℤ (F ⟶ G) where
  smul n α :=
    { app := fun A ↦ n • α.app A
      naturality := fun {A B} f ↦ by
        rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, α.naturality f] }

/-- Pointwise additive commutative group structure on natural transformations between trunk maps
into a preadditive category. -/
instance instAddCommGroup (F G : TrunkMap S (Trunk.ofCategory C)) : AddCommGroup (F ⟶ G) :=
  Function.Injective.addCommGroup (fun α : F ⟶ G ↦ α.app) app_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =]
theorem app_zero {F G : TrunkMap S (Trunk.ofCategory C)} (A : S.Obj) :
    (0 : F ⟶ G).app A = 0 := rfl

@[simp, grind =]
theorem app_add {F G : TrunkMap S (Trunk.ofCategory C)} (α β : F ⟶ G) (A : S.Obj) :
    (α + β).app A = α.app A + β.app A := rfl

@[simp, grind =]
theorem app_neg {F G : TrunkMap S (Trunk.ofCategory C)} (α : F ⟶ G) (A : S.Obj) :
    (-α).app A = -α.app A := rfl

@[simp, grind =]
theorem app_sub {F G : TrunkMap S (Trunk.ofCategory C)} (α β : F ⟶ G) (A : S.Obj) :
    (α - β).app A = α.app A - β.app A := rfl

@[simp, grind =]
theorem app_nsmul {F G : TrunkMap S (Trunk.ofCategory C)} (n : ℕ) (α : F ⟶ G) (A : S.Obj) :
    (n • α).app A = n • α.app A := rfl

@[simp, grind =]
theorem app_zsmul {F G : TrunkMap S (Trunk.ofCategory C)} (n : ℤ) (α : F ⟶ G) (A : S.Obj) :
    (n • α).app A = n • α.app A := rfl

/-- Component evaluation of natural transformations of trunk maps as an additive group
homomorphism. -/
@[simps]
def appHom (F G : TrunkMap S (Trunk.ofCategory C)) (A : S.Obj) :
    (F ⟶ G) →+ (F.obj A ⟶ G.obj A) where
  toFun α := α.app A
  map_zero' := rfl
  map_add' _ _ := rfl

/-- When `C` is a preadditive category, the category of trunk maps from any trunk `S` into
`Trunk.ofCategory C` is preadditive. In particular, `TrunkMap S abTrunk` is preadditive. -/
instance instPreadditive : Preadditive (TrunkMap S (Trunk.ofCategory C)) where
  add_comp _ _ _ α β γ := by
    ext A
    change (α.app A + β.app A) ≫ γ.app A = α.app A ≫ γ.app A + β.app A ≫ γ.app A
    exact Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ α β γ := by
    ext A
    change α.app A ≫ (β.app A + γ.app A) = α.app A ≫ β.app A + α.app A ≫ γ.app A
    exact Preadditive.comp_add _ _ _ _ _ _

end Preadditive

end TrunkNatTrans

/-! ### Concrete Examples -/

section Examples

/-- A two-object trunk on `Bool` with no morphisms into `false` (hence no identity morphism on
`false`), two morphisms `false → true`, and two endomorphisms `true → true`. -/
abbrev twoObjTrunk : Trunk.{0, 0} where
  Obj := Bool
  Hom
    | false, false => Empty
    | true, false => Empty
    | false, true => Fin 2
    | true, true => Fin 2
  IsPreferredSquare {A B C D} f g h i :=
    match A, B, C, D, f, g, h, i with
    | false, true, true, true, f, g, _, _ => f = g
    | true, true, true, true, f, g, h, i => f + h = g + i
    | false, false, _, _, f, _, _, _ => Empty.elim f
    | true, false, _, _, f, _, _, _ => Empty.elim f
    | false, true, false, _, _, g, _, _ => Empty.elim g
    | true, true, false, _, _, g, _, _ => Empty.elim g
    | false, true, true, false, _, _, h, _ => Empty.elim h
    | true, true, true, false, _, _, h, _ => Empty.elim h

/-- No trunk map from a category's associated trunk into `twoObjTrunk` can hit `false`, so
`twoObjTrunk` cannot be induced by (or equivalent to) any category. -/
theorem not_exists_trunkMap_ofCategory_to_twoObjTrunk_false (C : Type u) [Category.{v} C]
    (F : TrunkMap (Trunk.ofCategory C) twoObjTrunk) (X : C) : F.obj X ≠ false := by
  intro hX
  have hId : twoObjTrunk.Hom (F.obj X) (F.obj X) := F.map (𝟙 X)
  rw [hX] at hId
  exact hId.elim

/-- A two-object trunk on `Bool` whose morphism types are all singletons (hence admitting an
indiscrete quiver/category structure), but with no preferred squares at all. -/
def noSquareTrunk : Trunk.{0, 0} where
  Obj := Bool
  Hom _ _ := Unit
  IsPreferredSquare _ _ _ _ := False

/-- Even though `noSquareTrunk` has a morphism between every pair of objects, no trunk map from
`Trunk.ofCategory C` into `noSquareTrunk` exists for any nonempty category `C`. -/
theorem isEmpty_trunkMap_ofCategory_to_noSquareTrunk (C : Type u) [Category.{v} C]
    [Nonempty C] : IsEmpty (TrunkMap (Trunk.ofCategory C) noSquareTrunk) := by
  refine ⟨fun F ↦ ?_⟩
  obtain ⟨X⟩ := ‹Nonempty C›
  have hsq : (Trunk.ofCategory C).IsPreferredSquare (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) := by simp
  exact F.map_square hsq

/-- A preferred square in `twoObjTrunk` with top and left morphisms equal to `1 : Fin 2`. -/
theorem twoObjTrunk_isPreferredSquare_one_one_zero_one :
    twoObjTrunk.IsPreferredSquare (A := false) (B := true) (C := true) (D := true)
      (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) :=
  rfl

/-- A non-preferred square in `twoObjTrunk` with distinct top and left morphisms
`false → true`. -/
theorem twoObjTrunk_not_isPreferredSquare_one_zero_zero_zero :
    ¬ twoObjTrunk.IsPreferredSquare (A := false) (B := true) (C := true) (D := true)
      (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) := by
  decide

/-- A nontrivial trunk map `twoObjToAbTrunk : TrunkMap twoObjTrunk abTrunk.{0}` sending `false`
to `ZMod 2`, `true` to `ZMod 4`, `1 : Hom false true` to the embedding `1 ↦ 2`, and
`1 : Hom true true` to negation `-𝟙`. -/
def twoObjToAbTrunk : TrunkMap twoObjTrunk abTrunk.{0} where
  obj
    | false => AddCommGrpCat.of (ZMod 2)
    | true => AddCommGrpCat.of (ZMod 4)
  map {A B} f :=
    let ι : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 4) :=
      AddCommGrpCat.ofHom
        { toFun := fun x ↦ if x = 0 then 0 else 2
          map_zero' := rfl
          map_add' := by decide }
    match A, B, f with
    | false, false, f => Empty.elim f
    | true, false, f => Empty.elim f
    | false, true, 0 => 0
    | false, true, 1 => ι
    | true, true, 0 => 𝟙 _
    | true, true, 1 => -𝟙 _
  map_square' {A B C D} {f g h i} hsq := by
    cases A <;> cases B <;> cases C <;> cases D
    all_goals
      try exact Empty.elim f
      try exact Empty.elim g
      try exact Empty.elim h
    · change f = g at hsq
      subst hsq
      rcases (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) f with rfl | rfl
      · simp only [Trunk.ofCategory_obj, Limits.zero_comp]
      · rcases (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) h with rfl | rfl <;>
          rcases (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) i with rfl | rfl
        · rfl
        · simp only [Trunk.ofCategory_obj, Preadditive.comp_neg, Category.comp_id]
          ext x
          exact (by decide : ∀ y : ZMod 2,
            (if y = 0 then (0 : ZMod 4) else 2) = -(if y = 0 then (0 : ZMod 4) else 2)) x
        · simp only [Trunk.ofCategory_obj, Preadditive.comp_neg, Category.comp_id]
          ext x
          exact (by decide : ∀ y : ZMod 2,
            -(if y = 0 then (0 : ZMod 4) else 2) = if y = 0 then (0 : ZMod 4) else 2) x
        · rfl
    · change f + h = g + i at hsq
      rcases (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) f with rfl | rfl <;>
        rcases (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) g with rfl | rfl <;>
        rcases (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) h with rfl | rfl <;>
        rcases (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) i with rfl | rfl <;>
        simp at hsq ⊢

@[simp]
theorem twoObjToAbTrunk_obj_false :
    twoObjToAbTrunk.obj false = AddCommGrpCat.of (ZMod 2) := rfl

@[simp]
theorem twoObjToAbTrunk_obj_true :
    twoObjToAbTrunk.obj true = AddCommGrpCat.of (ZMod 4) := rfl

/-- The objects `twoObjToAbTrunk.obj false` (`ZMod 2`) and `twoObjToAbTrunk.obj true` (`ZMod 4`)
are not isomorphic in `AddCommGrpCat`. -/
theorem isEmpty_iso_twoObjToAbTrunk_obj :
    IsEmpty (twoObjToAbTrunk.obj false ≅ twoObjToAbTrunk.obj true) := by
  refine ⟨fun e ↦ ?_⟩
  rw [twoObjToAbTrunk_obj_false, twoObjToAbTrunk_obj_true] at e
  have heq : Fintype.card (AddCommGrpCat.of (ZMod 2)) =
      Fintype.card (AddCommGrpCat.of (ZMod 4)) :=
    Fintype.card_congr e.addCommGroupIsoToAddEquiv.toEquiv
  exact absurd heq (by decide)

/-- A nonzero, non-identity natural endomorphism of `twoObjToAbTrunk` acting as `0` on `ZMod 2`
and multiplication by `2` on `ZMod 4`. -/
def twoObjEndo : twoObjToAbTrunk ⟶ twoObjToAbTrunk where
  app
    | false => 0
    | true => (2 : ℕ) • 𝟙 (twoObjToAbTrunk.obj true)
  naturality {A B} f := by
    cases A <;> cases B
    · exact Empty.elim f
    · rcases (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) f with rfl | rfl
      · ext x; rfl
      · ext x
        exact (by decide : ∀ y : ZMod 2, (2 : ℕ) • (if y = 0 then (0 : ZMod 4) else 2) = 0) x
    · exact Empty.elim f
    · rcases (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) f with rfl | rfl
      · change 𝟙 (AddCommGrpCat.of (ZMod 4)) ≫ _ = _ ≫ 𝟙 (AddCommGrpCat.of (ZMod 4))
        simp
      · ext x
        exact (by decide : ∀ y : ZMod 4, (2 : ℕ) • (-y) = -((2 : ℕ) • y)) x

/-- The morphism `1 : twoObjTrunk.Hom false true` is mapped by `twoObjToAbTrunk` to a nonzero
homomorphism `ZMod 2 ⟶ ZMod 4`. -/
theorem twoObjToAbTrunk_map_false_true_one_ne_zero :
    twoObjToAbTrunk.map (A := false) (B := true) (1 : Fin 2) ≠ 0 := by
  intro h
  have h1 := ConcreteCategory.congr_hom h ((1 : ZMod 2) : _)
  change (2 : ZMod 4) = 0 at h1
  exact absurd h1 (by decide)

/-- `twoObjEndo` is nonzero, non-identity, and squares to zero inside
`TrunkMap twoObjTrunk abTrunk`. -/
theorem twoObjEndo_nontrivial :
    twoObjEndo ≠ 0 ∧ twoObjEndo ≠ 𝟙 twoObjToAbTrunk ∧ twoObjEndo ≫ twoObjEndo = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := ConcreteCategory.congr_hom (TrunkNatTrans.congr_app h true) ((1 : ZMod 4) : _)
    change (2 : ℕ) • (1 : ZMod 4) = 0 at h1
    exact absurd h1 (by decide)
  · intro h
    have h1 := ConcreteCategory.congr_hom (TrunkNatTrans.congr_app h true) ((1 : ZMod 4) : _)
    change (2 : ℕ) • (1 : ZMod 4) = (1 : ZMod 4) at h1
    exact absurd h1 (by decide)
  · ext A x
    cases A
    · rfl
    · exact (by decide : ∀ y : ZMod 4, (2 : ℕ) • ((2 : ℕ) • y) = 0) x

end Examples

end Papers.arxiv_2401_14143
