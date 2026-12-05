module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Abbott, Gioele Zardini, "Functor
   String Diagrams: A Novel Approach to Flexible Diagrams for Applied Category Theory",
   arXiv:2404.00249, https://arxiv.org/abs/2404.00249. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Order.Fin.Basic

/-!
# The Yoneda Lemma via Functor String Diagrams

This module formalizes the diagrammatic proof of the covariant Yoneda lemma in Lean with standard
axioms, following the functor string diagram calculus of Abbott and Zardini (`arXiv:2404.00249`).

In the category `Type v` of sets and functions, elements of a set `X` correspond to morphisms
`PUnit.{v + 1} ⟶ X` from the singleton set, morphisms `f : X ⟶ Y` are uniquely determined by
pre-composition with element morphisms, and arbitrary assignments on element morphisms assemble
into morphisms in `Type v`. For any locally `v`-small category `C` and object `x : C`, the
covariant hom-functor `coyoneda.obj (Opposite.op x) : C ⥤ Type v` acts on morphisms by
post-composition on element morphisms. Using these principles, every element `φ : Φ.obj x`
induces a natural transformation `yonedaStar x Φ φ : coyoneda.obj (Opposite.op x) ⟶ Φ`, every
natural transformation `η : coyoneda.obj (Opposite.op x) ⟶ Φ` extracts an element
`yonedaDagger x Φ η : Φ.obj x` at the identity morphism `𝟙 x`, and these two operations are
mutually inverse, yielding both the element bijection `yonedaBijection` and the diagrammatic
"jumping" equivalence `yonedaJumpEquiv`.

## Main declarations

* `Papers.arxiv_2404_00249.elementMor`, `Papers.arxiv_2404_00249.evalElement`,
  `Papers.arxiv_2404_00249.elementEquiv`: correspondence between elements `x : X` and morphisms
  `PUnit.{v + 1} ⟶ X` in `Type v`.
* `Papers.arxiv_2404_00249.hom_ext_elements`: extensionality of morphisms in `Type v` via
  pre-composition with singleton morphisms `PUnit.{v + 1} ⟶ X`.
* `Papers.arxiv_2404_00249.homEquivElementMap`: equivalence between morphisms `X ⟶ Y` in
  `Type v` and maps `(PUnit.{v + 1} ⟶ X) → (PUnit.{v + 1} ⟶ Y)` on singleton elements.
* `Papers.arxiv_2404_00249.coyonedaObj_map_element` and
  `Papers.arxiv_2404_00249.coyonedaObj_map_unique`: diagrammatic post-composition action of the
  covariant hom-functor `coyoneda.obj (Opposite.op x)`.
* `Papers.arxiv_2404_00249.yonedaStar`, `Papers.arxiv_2404_00249.yonedaDagger`,
  `Papers.arxiv_2404_00249.yonedaDagger_yonedaStar`,
  `Papers.arxiv_2404_00249.yonedaStar_yonedaDagger`: the two mutually inverse Yoneda maps `φ*`
  and `η†` constructed and verified via element testing and naturality along functor wires.
* `Papers.arxiv_2404_00249.yonedaBijection`,
  `Papers.arxiv_2404_00249.yonedaBijection_eq_coyonedaEquiv`,
  `Papers.arxiv_2404_00249.yonedaJumpEquiv`: the covariant Yoneda equivalence, its agreement with
  `CategoryTheory.coyonedaEquiv`, and the diagrammatic jumping equivalence between natural
  transformations and morphisms `PUnit.{v + 1} ⟶ Φ.obj x`.
* `Papers.arxiv_2404_00249.yonedaBijection_naturality_obj`,
  `Papers.arxiv_2404_00249.yonedaBijection_naturality_functor`,
  `Papers.arxiv_2404_00249.contravariantYonedaBijection`: naturality in both arguments and
  duality with `CategoryTheory.yonedaEquiv`.
* `Papers.arxiv_2404_00249.yonedaListFunctor`,
  `Papers.arxiv_2404_00249.yonedaFinChainFunctor`: concrete non-degenerate instantiations on
  `Type 0` and on the preorder category `Fin 3`.

## Source correspondence

* Section 3 (`\label{sec:Yoneda}`, lines 171–172; Appendix D `\label{fig:indexes1}`): elements as
  morphisms `1 ⟶ X` and functions constructed from element outputs — `elementMor`, `evalElement`,
  `elementEquiv`, `hom_ext_elements`, `homEquivElementMap`.
* Section 3 (`\label{sec:Yoneda}`, lines 173–182, Figure `\label{fig:hom-ee}`): covariant
  hom-functor action on elements — `coyonedaObj_map_element`, `coyonedaObj_map_unique`.
* Section 3 (`\label{sec:Yoneda}`, Theorem 1, lines 186–244, Figures Y1–Y13): covariant Yoneda
  lemma and two-map diagrammatic proof — `yonedaStar`, `elementMor_comp_yonedaStar_app`,
  `yonedaDagger`, `elementMor_yonedaDagger`, `yonedaDagger_yonedaStar`, `yonedaStar_yonedaDagger`,
  `yonedaBijection`, `yonedaBijection_eq_coyonedaEquiv`.
* Section 3 (`\label{sec:Yoneda}`, lines 247–254, Figure `\label{fig:yoneda}`): diagrammatic
  jumping rule between element morphisms and natural transformations — `yonedaJumpEquiv`,
  `elementMor_comp_yonedaJumpEquiv_symm_app`, `yonedaJumpEquiv_comp_map`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_00249

open CategoryTheory Opposite

universe v u

/-! ### Elements and Morphisms in `Type v` -/

section ElementsInType

/-- Represents an element `x : X` of a type `X : Type v` as a morphism `PUnit.{v + 1} ⟶ X` from
the singleton object in `Type v`. -/
def elementMor {X : Type v} (x : X) : PUnit.{v + 1} ⟶ X :=
  ↾fun _ ↦ x

/-- Unfolds `elementMor` to the constant morphism in `Type v`. -/
theorem elementMor_def {X : Type v} (x : X) :
    elementMor x = ↾fun _ ↦ x := by
  rfl

@[simp, grind =]
theorem elementMor_apply {X : Type v} (x : X) (u : PUnit.{v + 1}) :
    elementMor x u = x := by
  rfl

@[simp, grind =]
theorem elementMor_comp {X Y : Type v} (x : X) (f : X ⟶ Y) :
    elementMor x ≫ f = elementMor (f x) := by
  ext
  rfl

/-- Evaluates a morphism `φ : PUnit.{v + 1} ⟶ X` from the singleton object at `PUnit.unit` to
extract the corresponding element of `X`. -/
def evalElement {X : Type v} (φ : PUnit.{v + 1} ⟶ X) : X :=
  φ PUnit.unit

/-- Unfolds `evalElement` to evaluation at `PUnit.unit`. -/
theorem evalElement_def {X : Type v} (φ : PUnit.{v + 1} ⟶ X) :
    evalElement φ = φ PUnit.unit := by
  rfl

@[simp, grind =]
theorem evalElement_elementMor {X : Type v} (x : X) :
    evalElement (elementMor x) = x := by
  rfl

@[simp, grind =]
theorem elementMor_evalElement {X : Type v} (φ : PUnit.{v + 1} ⟶ X) :
    elementMor (evalElement φ) = φ := by
  ext ⟨⟩
  rfl

@[simp, grind =]
theorem evalElement_comp {X Y : Type v} (φ : PUnit.{v + 1} ⟶ X) (f : X ⟶ Y) :
    evalElement (φ ≫ f) = f (evalElement φ) := by
  rfl

/-- The canonical correspondence `elementMor` from elements to singleton morphisms is injective. -/
theorem elementMor_injective (X : Type v) :
    Function.Injective (elementMor (X := X)) := by
  intro x y h
  simpa using congr_arg evalElement h

@[simp, grind =]
theorem elementMor_inj {X : Type v} {x y : X} :
    elementMor x = elementMor y ↔ x = y :=
  (elementMor_injective X).eq_iff

/-- Equivalence between morphisms `PUnit.{v + 1} ⟶ X` from the singleton object in `Type v` and
elements of `X`. -/
def elementEquiv (X : Type v) : (PUnit.{v + 1} ⟶ X) ≃ X where
  toFun := evalElement
  invFun := elementMor
  left_inv := elementMor_evalElement
  right_inv := evalElement_elementMor

@[simp, grind =]
theorem elementEquiv_apply {X : Type v} (φ : PUnit.{v + 1} ⟶ X) :
    elementEquiv X φ = evalElement φ := by
  rfl

@[simp, grind =]
theorem elementEquiv_symm_apply {X : Type v} (x : X) :
    (elementEquiv X).symm x = elementMor x := by
  rfl

/-- `elementEquiv` agrees with the component equivalence of `CategoryTheory.Coyoneda.punitIso`. -/
theorem elementEquiv_eq_punitIso_toEquiv (X : Type v) :
    elementEquiv X = (Coyoneda.punitIso.app X).toEquiv := by
  ext φ
  rfl

/-- Two morphisms `f g : X ⟶ Y` in `Type v` are equal if and only if they produce the same output
element morphism `φ ≫ f = φ ≫ g` for every input element morphism `φ : PUnit.{v + 1} ⟶ X`. -/
theorem hom_ext_elements {X Y : Type v} {f g : X ⟶ Y} :
    f = g ↔ ∀ φ : PUnit.{v + 1} ⟶ X, φ ≫ f = φ ≫ g := by
  constructor
  · rintro rfl _
    rfl
  · intro h
    ext x
    simpa using congr_arg evalElement (h (elementMor x))

/-- Equivalence between morphisms `X ⟶ Y` in `Type v` and arbitrary functions sending each input
element morphism `PUnit.{v + 1} ⟶ X` to an output element morphism `PUnit.{v + 1} ⟶ Y`. -/
def homEquivElementMap (X Y : Type v) :
    (X ⟶ Y) ≃ ((PUnit.{v + 1} ⟶ X) → (PUnit.{v + 1} ⟶ Y)) where
  toFun f φ := φ ≫ f
  invFun F := ↾fun x ↦ evalElement (F (elementMor x))
  left_inv f := by
    ext x
    simp
  right_inv F := by
    funext φ
    ext ⟨⟩
    change evalElement (F (elementMor (evalElement φ))) = evalElement (F φ)
    rw [elementMor_evalElement]

@[simp, grind =]
theorem homEquivElementMap_apply {X Y : Type v} (f : X ⟶ Y) (φ : PUnit.{v + 1} ⟶ X) :
    homEquivElementMap X Y f φ = φ ≫ f := by
  rfl

@[simp, grind =]
theorem homEquivElementMap_symm_apply {X Y : Type v}
    (F : (PUnit.{v + 1} ⟶ X) → (PUnit.{v + 1} ⟶ Y)) (x : X) :
    (homEquivElementMap X Y).symm F x = evalElement (F (elementMor x)) := by
  rfl

@[simp, grind =]
theorem comp_homEquivElementMap_symm {X Y : Type v}
    (F : (PUnit.{v + 1} ⟶ X) → (PUnit.{v + 1} ⟶ Y)) (φ : PUnit.{v + 1} ⟶ X) :
    φ ≫ (homEquivElementMap X Y).symm F = F φ :=
  congr_fun ((homEquivElementMap X Y).apply_symm_apply F) φ

end ElementsInType

/-! ### Covariant Hom-Functor Action on Elements -/

section CovariantHomFunctor

variable {C : Type u} [Category.{v} C]

/-- Post-composition characterization of the covariant hom-functor `coyoneda.obj (Opposite.op x)`:
applying `(coyoneda.obj (Opposite.op x)).map g` to the element morphism `elementMor h` produces
`elementMor (h ≫ g)`. -/
theorem coyonedaObj_map_element {x y z : C} (g : y ⟶ z) (h : x ⟶ y) :
    elementMor h ≫ (coyoneda.obj (Opposite.op x)).map g = elementMor (h ≫ g) := by
  simp

/-- `(coyoneda.obj (Opposite.op x)).map g` is the unique morphism `(x ⟶ y) ⟶ (x ⟶ z)` in `Type v`
sending `elementMor h` to `elementMor (h ≫ g)` for every morphism `h : x ⟶ y`. -/
theorem coyonedaObj_map_unique {x y z : C} (g : y ⟶ z)
    (m : (coyoneda.obj (Opposite.op x)).obj y ⟶ (coyoneda.obj (Opposite.op x)).obj z)
    (hm : ∀ h : x ⟶ y, elementMor h ≫ m = elementMor (h ≫ g)) :
    m = (coyoneda.obj (Opposite.op x)).map g := by
  rw [hom_ext_elements]
  intro φ
  rw [← elementMor_evalElement φ, hm, coyonedaObj_map_element]

end CovariantHomFunctor

/-! ### Diagrammatic Proof of the Covariant Yoneda Lemma -/

section CovariantYoneda

variable {C : Type u} [Category.{v} C]

/-- Given an object `x : C`, a functor `Φ : C ⥤ Type v`, and an element `φ : Φ.obj x`, constructs
the natural transformation `φ* : coyoneda.obj (Opposite.op x) ⟶ Φ` with components
`f ↦ Φ.map f φ`, proving naturality step-by-step via element testing and functoriality of `Φ`. -/
def yonedaStar (x : C) (Φ : C ⥤ Type v) (φ : Φ.obj x) :
    coyoneda.obj (Opposite.op x) ⟶ Φ where
  app y := ↾fun (f : x ⟶ y) ↦ Φ.map f φ
  naturality {y z} g := by
    -- Test both composite morphisms in Type v on an arbitrary element morphism ψ : 1 ⟶ (x ⟶ y).
    rw [hom_ext_elements]
    intro ψ
    let f : x ⟶ y := evalElement ψ
    have hψ : ψ = elementMor f := (elementMor_evalElement ψ).symm
    let starApp (w : C) : (coyoneda.obj (Opposite.op x)).obj w ⟶ Φ.obj w :=
      ↾fun (h : x ⟶ w) ↦ Φ.map h φ
    change ψ ≫ ((coyoneda.obj (Opposite.op x)).map g ≫ starApp z) =
      ψ ≫ (starApp y ≫ Φ.map g)
    calc ψ ≫ ((coyoneda.obj (Opposite.op x)).map g ≫ starApp z)
        = (elementMor f ≫ (coyoneda.obj (Opposite.op x)).map g) ≫ starApp z := by
            rw [hψ, Category.assoc]
      _ = elementMor (f ≫ g) ≫ starApp z := by rw [coyonedaObj_map_element]
      _ = elementMor (Φ.map (f ≫ g) φ) := by simp [starApp]
      _ = elementMor ((Φ.map f ≫ Φ.map g) φ) := by rw [Φ.map_comp]
      _ = elementMor (Φ.map f φ) ≫ Φ.map g := by simp
      _ = (elementMor f ≫ starApp y) ≫ Φ.map g := by simp [starApp]
      _ = ψ ≫ (starApp y ≫ Φ.map g) := by rw [← hψ, Category.assoc]

/-- Component of `yonedaStar` at an object `y : C`. -/
theorem yonedaStar_app (x : C) (Φ : C ⥤ Type v) (φ : Φ.obj x) (y : C) :
    (yonedaStar x Φ φ).app y = ↾fun (f : x ⟶ y) ↦ Φ.map f φ := by
  rfl

@[simp, grind =]
theorem yonedaStar_app_apply (x : C) (Φ : C ⥤ Type v) (φ : Φ.obj x) (y : C) (f : x ⟶ y) :
    dsimp% (yonedaStar x Φ φ).app y f = Φ.map f φ := by
  rfl

/-- Diagrammatic hook identity for `yonedaStar`: evaluating the component `(yonedaStar x Φ φ).app y`
on `elementMor f` agrees with attaching `Φ.map f` to `elementMor φ`. -/
theorem elementMor_comp_yonedaStar_app (x : C) (Φ : C ⥤ Type v) (φ : Φ.obj x) {y : C}
    (f : x ⟶ y) :
    elementMor f ≫ (yonedaStar x Φ φ).app y = elementMor φ ≫ Φ.map f := by
  simp

/-- Given a natural transformation `η : coyoneda.obj (Opposite.op x) ⟶ Φ`, extracts the
corresponding element `η† : Φ.obj x` by evaluating `η.app x` at the identity morphism `𝟙 x`. -/
def yonedaDagger (x : C) (Φ : C ⥤ Type v) (η : coyoneda.obj (Opposite.op x) ⟶ Φ) : Φ.obj x :=
  η.app x (𝟙 x)

/-- Unfolds `yonedaDagger` to evaluation at the identity morphism `𝟙 x`. -/
theorem yonedaDagger_def (x : C) (Φ : C ⥤ Type v) (η : coyoneda.obj (Opposite.op x) ⟶ Φ) :
    yonedaDagger x Φ η = η.app x (𝟙 x) := by
  rfl

/-- Diagrammatic identity-wire representation of `yonedaDagger`: as a singleton morphism,
`elementMor (yonedaDagger x Φ η)` equals `elementMor (𝟙 x) ≫ η.app x`. -/
theorem elementMor_yonedaDagger (x : C) (Φ : C ⥤ Type v)
    (η : coyoneda.obj (Opposite.op x) ⟶ Φ) :
    elementMor (yonedaDagger x Φ η) = elementMor (𝟙 x) ≫ η.app x := by
  simp [yonedaDagger_def]

/-- Evaluating `yonedaStar x Φ φ` at the identity morphism via `yonedaDagger` recovers `φ`:
`(φ*)† = φ`. -/
@[simp, grind =]
theorem yonedaDagger_yonedaStar (x : C) (Φ : C ⥤ Type v) (φ : Φ.obj x) :
    yonedaDagger x Φ (yonedaStar x Φ φ) = φ := by
  calc yonedaDagger x Φ (yonedaStar x Φ φ)
      = Φ.map (𝟙 x) φ := rfl
    _ = (𝟙 (Φ.obj x)) φ := by rw [Φ.map_id]
    _ = φ := rfl

/-- Reconstructing a natural transformation from its `yonedaDagger` element via `yonedaStar`
recovers the original natural transformation: `(η†)* = η`. -/
@[simp, grind =]
theorem yonedaStar_yonedaDagger (x : C) (Φ : C ⥤ Type v)
    (η : coyoneda.obj (Opposite.op x) ⟶ Φ) :
    yonedaStar x Φ (yonedaDagger x Φ η) = η := by
  refine NatTrans.ext (funext fun y ↦ ?_)
  -- Test both components at y on an arbitrary element morphism ψ : 1 ⟶ (x ⟶ y).
  rw [hom_ext_elements]
  intro ψ
  let f : x ⟶ y := evalElement ψ
  have hψ : ψ = elementMor f := (elementMor_evalElement ψ).symm
  calc ψ ≫ (yonedaStar x Φ (yonedaDagger x Φ η)).app y
      = elementMor f ≫ (yonedaStar x Φ (yonedaDagger x Φ η)).app y := by rw [hψ]
    _ = elementMor (yonedaDagger x Φ η) ≫ Φ.map f :=
          elementMor_comp_yonedaStar_app x Φ (yonedaDagger x Φ η) f
    _ = (elementMor (𝟙 x) ≫ η.app x) ≫ Φ.map f := by
          rw [elementMor_yonedaDagger]
    _ = elementMor (𝟙 x) ≫ (η.app x ≫ Φ.map f) := by rw [Category.assoc]
    _ = elementMor (𝟙 x) ≫ ((coyoneda.obj (Opposite.op x)).map f ≫ η.app y) := by
          rw [← η.naturality f]
    _ = (elementMor (𝟙 x) ≫ (coyoneda.obj (Opposite.op x)).map f) ≫ η.app y := by
          rw [← Category.assoc]
    _ = elementMor (𝟙 x ≫ f) ≫ η.app y := by rw [coyonedaObj_map_element]
    _ = elementMor f ≫ η.app y := by rw [Category.id_comp]
    _ = ψ ≫ η.app y := by rw [← hψ]

/-- Every natural transformation `η : coyoneda.obj (Opposite.op x) ⟶ Φ` acts on a morphism
`f : x ⟶ y` by applying `Φ.map f` to `yonedaDagger x Φ η`. -/
theorem natTrans_app_eq_map_yonedaDagger {x y : C} (Φ : C ⥤ Type v)
    (η : coyoneda.obj (Opposite.op x) ⟶ Φ) (f : x ⟶ y) :
    η.app y f = Φ.map f (yonedaDagger x Φ η) := by
  conv_lhs => rw [← yonedaStar_yonedaDagger x Φ η]
  rfl

/-- The covariant Yoneda bijection `(coyoneda.obj (Opposite.op x) ⟶ Φ) ≃ Φ.obj x` packaged from
`yonedaDagger` and `yonedaStar`. -/
def yonedaBijection (x : C) (Φ : C ⥤ Type v) :
    (coyoneda.obj (Opposite.op x) ⟶ Φ) ≃ Φ.obj x where
  toFun := yonedaDagger x Φ
  invFun := yonedaStar x Φ
  left_inv := yonedaStar_yonedaDagger x Φ
  right_inv := yonedaDagger_yonedaStar x Φ

@[simp, grind =]
theorem yonedaBijection_apply (x : C) (Φ : C ⥤ Type v)
    (η : coyoneda.obj (Opposite.op x) ⟶ Φ) :
    yonedaBijection x Φ η = yonedaDagger x Φ η := by
  rfl

@[simp, grind =]
theorem yonedaBijection_symm_apply (x : C) (Φ : C ⥤ Type v) (φ : Φ.obj x) :
    (yonedaBijection x Φ).symm φ = yonedaStar x Φ φ := by
  rfl

/-- The diagrammatic Yoneda bijection `yonedaBijection x Φ` coincides with Mathlib's
`CategoryTheory.coyonedaEquiv`. -/
theorem yonedaBijection_eq_coyonedaEquiv (x : C) (Φ : C ⥤ Type v) :
    yonedaBijection x Φ = CategoryTheory.coyonedaEquiv := by
  ext η
  rfl

/-- The diagrammatic Yoneda "jumping" equivalence between natural transformations
`coyoneda.obj (Opposite.op x) ⟶ Φ` and singleton element morphisms `PUnit.{v + 1} ⟶ Φ.obj x`,
expressing that elements `1 ⟶ Φ.obj x` can jump onto the functor wire to become natural
transformations and back. -/
def yonedaJumpEquiv (x : C) (Φ : C ⥤ Type v) :
    (coyoneda.obj (Opposite.op x) ⟶ Φ) ≃ (PUnit.{v + 1} ⟶ Φ.obj x) :=
  (yonedaBijection x Φ).trans (elementEquiv (Φ.obj x)).symm

@[simp, grind =]
theorem yonedaJumpEquiv_apply (x : C) (Φ : C ⥤ Type v)
    (η : coyoneda.obj (Opposite.op x) ⟶ Φ) :
    yonedaJumpEquiv x Φ η = elementMor (yonedaDagger x Φ η) := by
  rfl

@[simp, grind =]
theorem yonedaJumpEquiv_symm_apply (x : C) (Φ : C ⥤ Type v)
    (φ : PUnit.{v + 1} ⟶ Φ.obj x) :
    (yonedaJumpEquiv x Φ).symm φ = yonedaStar x Φ (evalElement φ) := by
  rfl

/-- Diagrammatic "jumping up" identity: promoting an element morphism `φ : PUnit.{v + 1} ⟶ Φ.obj x`
to the natural transformation `(yonedaJumpEquiv x Φ).symm φ` and evaluating at `elementMor f`
equals `φ ≫ Φ.map f`. -/
theorem elementMor_comp_yonedaJumpEquiv_symm_app (x : C) (Φ : C ⥤ Type v)
    (φ : PUnit.{v + 1} ⟶ Φ.obj x) {y : C} (f : x ⟶ y) :
    elementMor f ≫ ((yonedaJumpEquiv x Φ).symm φ).app y = φ ≫ Φ.map f := by
  rw [yonedaJumpEquiv_symm_apply, elementMor_comp_yonedaStar_app, elementMor_evalElement]

/-- Diagrammatic "jumping down" identity: demoting `η : coyoneda.obj (Opposite.op x) ⟶ Φ` to an
element morphism `yonedaJumpEquiv x Φ η` and post-composing with `Φ.map f` equals
`elementMor f ≫ η.app y`. -/
theorem yonedaJumpEquiv_comp_map (x : C) (Φ : C ⥤ Type v)
    (η : coyoneda.obj (Opposite.op x) ⟶ Φ) {y : C} (f : x ⟶ y) :
    yonedaJumpEquiv x Φ η ≫ Φ.map f = elementMor f ≫ η.app y := by
  simp [← natTrans_app_eq_map_yonedaDagger]

/-! ### Naturality of the Yoneda Bijection and Contravariant Duality -/

/-- Naturality of `yonedaBijection` in the representing object `x : C`: pre-composing a natural
transformation `η : coyoneda.obj (Opposite.op x) ⟶ Φ` with `coyoneda.map g.op` corresponds to
applying `Φ.map g` to the extracted element. -/
theorem yonedaBijection_naturality_obj {x y : C} (g : x ⟶ y) (Φ : C ⥤ Type v)
    (η : coyoneda.obj (Opposite.op x) ⟶ Φ) :
    yonedaBijection y Φ (coyoneda.map g.op ≫ η) = Φ.map g (yonedaBijection x Φ η) := by
  rw [yonedaBijection_apply, yonedaBijection_apply, ← natTrans_app_eq_map_yonedaDagger]
  change η.app y (g ≫ 𝟙 y) = η.app y g
  rw [Category.comp_id]

/-- Naturality of `yonedaStar` in the representing object `x : C`. -/
theorem yonedaStar_naturality_obj {x y : C} (g : x ⟶ y) (Φ : C ⥤ Type v) (φ : Φ.obj x) :
    yonedaStar y Φ (Φ.map g φ) = coyoneda.map g.op ≫ yonedaStar x Φ φ := by
  apply (yonedaBijection y Φ).injective
  rw [yonedaBijection_naturality_obj]
  simp

/-- Naturality of `yonedaBijection` in the target functor `Φ : C ⥤ Type v`: post-composing
`η : coyoneda.obj (Opposite.op x) ⟶ Φ` with `α : Φ ⟶ Ψ` corresponds to applying `α.app x` to the
extracted element. -/
theorem yonedaBijection_naturality_functor (x : C) {Φ Ψ : C ⥤ Type v} (α : Φ ⟶ Ψ)
    (η : coyoneda.obj (Opposite.op x) ⟶ Φ) :
    yonedaBijection x Ψ (η ≫ α) = α.app x (yonedaBijection x Φ η) := by
  rfl

/-- Naturality of `yonedaStar` in the target functor `Φ : C ⥤ Type v`. -/
theorem yonedaStar_naturality_functor (x : C) {Φ Ψ : C ⥤ Type v} (α : Φ ⟶ Ψ) (φ : Φ.obj x) :
    yonedaStar x Φ φ ≫ α = yonedaStar x Ψ (α.app x φ) := by
  apply (yonedaBijection x Ψ).injective
  rw [yonedaBijection_naturality_functor]
  simp

/-- Specializing `yonedaBijection` to another hom-functor `coyoneda.obj (Opposite.op x)` recovers
the underlying morphism of `coyoneda.map g.op`. -/
theorem yonedaBijection_coyoneda_map {x y : C} (g : x ⟶ y) :
    yonedaBijection y (coyoneda.obj (Opposite.op x)) (coyoneda.map g.op) = g := by
  change g ≫ 𝟙 y = g
  exact Category.comp_id g

/-- Dual contravariant Yoneda bijection `(yoneda.obj x ⟶ F) ≃ F.obj (Opposite.op x)` obtained by
instantiating `yonedaBijection` on `Cᵒᵖ` along `CategoryTheory.Coyoneda.objOpOp x`. -/
def contravariantYonedaBijection (x : C) (F : Cᵒᵖ ⥤ Type v) :
    (yoneda.obj x ⟶ F) ≃ F.obj (Opposite.op x) :=
  (Coyoneda.objOpOp x).homFromEquiv.symm.trans (yonedaBijection (Opposite.op x) F)

@[simp, grind =]
theorem contravariantYonedaBijection_apply (x : C) (F : Cᵒᵖ ⥤ Type v)
    (η : yoneda.obj x ⟶ F) :
    contravariantYonedaBijection x F η = η.app (Opposite.op x) (𝟙 x) := by
  rfl

@[simp, grind =]
theorem contravariantYonedaBijection_symm_apply_app_apply (x : C) (F : Cᵒᵖ ⥤ Type v)
    (ξ : F.obj (Opposite.op x)) (y : Cᵒᵖ) (f : unop y ⟶ x) :
    dsimp% ((contravariantYonedaBijection x F).symm ξ).app y f = F.map f.op ξ := by
  rfl

/-- Applying `yonedaBijection (Opposite.op x) F` after pre-composing with
`(Coyoneda.objOpOp x).hom` recovers Mathlib's contravariant `CategoryTheory.yonedaEquiv`. -/
theorem yonedaBijection_objOpOp_comp (x : C) (F : Cᵒᵖ ⥤ Type v) (η : yoneda.obj x ⟶ F) :
    yonedaBijection (Opposite.op x) F ((Coyoneda.objOpOp x).hom ≫ η) =
      CategoryTheory.yonedaEquiv η := by
  rfl

/-- `contravariantYonedaBijection x F` coincides with `CategoryTheory.yonedaEquiv`. -/
theorem contravariantYonedaBijection_eq_yonedaEquiv (x : C) (F : Cᵒᵖ ⥤ Type v) :
    contravariantYonedaBijection x F = CategoryTheory.yonedaEquiv := by
  ext η
  rfl

end CovariantYoneda

/-! ### Concrete Non-Degenerate Instantiations -/

section ConcreteExamples

/-- The covariant list endofunctor `Type v ⥤ Type v` mapping a type `X` to `List X` and a morphism
`f : X ⟶ Y` to `List.map f`. -/
@[expose]
def yonedaListFunctor : Type v ⥤ Type v where
  obj X := List X
  map f := ↾fun xs ↦ xs.map f
  map_id X := by
    ext xs
    simp
  map_comp f g := by
    ext xs
    simp [List.map_map]

/-- Object action of `yonedaListFunctor`. -/
theorem yonedaListFunctor_obj (X : Type v) :
    yonedaListFunctor.obj X = List X := by
  rfl

/-- Morphism action of `yonedaListFunctor` evaluated on a list `xs : List X`. -/
theorem yonedaListFunctor_map_apply {X Y : Type v} (f : X ⟶ Y) (xs : List X) :
    yonedaListFunctor.map f xs = xs.map f := by
  rfl

/-- A concrete natural transformation `coyoneda.obj (Opposite.op Bool) ⟶ yonedaListFunctor` on
`Type 0` sending any morphism `f : Bool ⟶ Y` to the two-element list `[f false, f true]`. -/
def yonedaSwapListNatTrans : coyoneda.obj (Opposite.op Bool) ⟶ yonedaListFunctor.{0} where
  app Y := ↾fun (f : Bool ⟶ Y) ↦ [f false, f true]

/-- `yonedaDagger` extracts the universal boolean list `[false, true]` from
`yonedaSwapListNatTrans`. -/
theorem yonedaDagger_yonedaSwapListNatTrans :
    yonedaDagger Bool yonedaListFunctor.{0} yonedaSwapListNatTrans = [false, true] := by
  rfl

/-- Applying `yonedaStar` to `[false, true]` recovers `yonedaSwapListNatTrans` across all types. -/
theorem yonedaStar_yonedaSwapListNatTrans :
    yonedaStar Bool yonedaListFunctor.{0} [false, true] = yonedaSwapListNatTrans := by
  rw [← yonedaDagger_yonedaSwapListNatTrans, yonedaStar_yonedaDagger]

/-- Reconstructing from `[true, false, true] : List Bool` via `yonedaStar` evaluates a boolean
tagging morphism `Bool ⟶ Nat` to `[10, 20, 10]`. -/
theorem yonedaStar_yonedaListFunctor_bool_example :
    (yonedaStar Bool yonedaListFunctor.{0} [true, false, true]).app Nat
      (↾fun b : Bool ↦ if b then 10 else 20) = [10, 20, 10] := by
  rfl

/-- A concrete non-constant functor `Fin 3 ⥤ Type 0` on the three-object linear order category
`0 ⟶ 1 ⟶ 2` that increments natural numbers across the step out of `0` and acts as the identity
thereafter. -/
@[expose]
def yonedaFinChainFunctor : Fin 3 ⥤ Type 0 where
  obj _ := Nat
  map {i j} _ := ↾fun n ↦ if i = 0 ∧ j ≠ 0 then n + 1 else n
  map_id i := by
    ext n
    simp
  map_comp {i j k} f g := by
    have hij : i ≤ j := leOfHom f
    have hjk : j ≤ k := leOfHom g
    ext n
    dsimp
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj
        simp
      · have hk : k ≠ 0 := by
          intro hk0
          subst hk0
          exact hj (Fin.le_zero_iff.mp hjk)
        simp [hj, hk]
    · have hj : j ≠ 0 := by
        intro hj0
        subst hj0
        exact hi (Fin.le_zero_iff.mp hij)
      simp [hi, hj]

/-- Evaluating `yonedaStar` at object `0 : Fin 3` with initial state `5 : Nat` along the
non-identity morphism `0 ⟶ 2` in `Fin 3` yields `6`, whereas `yonedaDagger` recovers `5`. -/
theorem yonedaStar_yonedaFinChainFunctor_example :
    (yonedaStar (0 : Fin 3) yonedaFinChainFunctor (5 : Nat)).app 2 (homOfLE (by decide)) =
        (6 : Nat) ∧
      yonedaDagger (0 : Fin 3) yonedaFinChainFunctor
        (yonedaStar (0 : Fin 3) yonedaFinChainFunctor (5 : Nat)) = (5 : Nat) := by
  exact ⟨rfl, rfl⟩

end ConcreteExamples

end Papers.arxiv_2404_00249
