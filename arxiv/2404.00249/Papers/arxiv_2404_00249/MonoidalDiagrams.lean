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

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Whiskering

/-!
# Product Categories and Monoidal String Diagrams

This module formalizes under standard Lean axioms the categorical semantics of product categories,
bifunctor currying, and the faithful embedding of monoidal string diagrams into functor string
diagrams developed by Vincent Abbott and Gioele Zardini (`arXiv:2404.00249`).

In functor string diagrams, morphisms in a product category `C × D` are drawn as parallel strands
separated by a double-dashed line and obey vertical-section decomposition: every morphism
`f : x ⟶ y` in `C × D` factors into vertical sections acting on one coordinate at a time while
holding the complementary coordinate at an identity wire. Currying identifies bifunctors
`C × D ⥤ E` (drawn with a bold functor wire over a double-dashed product strand) with functor-wire
families `C ⥤ (D ⥤ E)`.

Specializing to a monoidal category `C`, the monoidal product `⊗ : C × C ⥤ C` assigns to each
object `x : C` the left-tensoring endofunctor `MonoidalCategory.tensorLeft x` (`x ⊗ _ : C ⥤ C`)
and to each morphism `f : x ⟶ y` the right-whiskering natural transformation
`(MonoidalCategory.tensoringLeft C).map f` (`f ▷ _`). Naturality along any morphism `h : z ⟶ w`
recovers the graphical sliding of boxes past one another in monoidal string diagrams and agrees with
the tensor product `f ⊗ₘ h`. Evaluating this natural transformation at the monoidal unit `𝟙_ C` and
conjugating by the right unitor recovers `f`, proving that `MonoidalCategory.tensoringLeft C` is
faithful and that monoidal string diagrams embed faithfully into functor string diagrams.

## Main declarations

* `Papers.arxiv_2404_00249.prod_fac_left`, `Papers.arxiv_2404_00249.prod_fac_right`,
  `Papers.arxiv_2404_00249.prod_section_exchange`: vertical-section factorizations of morphisms
  in `C × D` and exchange of left-first and right-first decompositions.
* `Papers.arxiv_2404_00249.prod_fst_snd_hom`, `Papers.arxiv_2404_00249.prod_hom_ext_fst_snd`,
  `Papers.arxiv_2404_00249.prod_fac_sectR_sectL`,
  `Papers.arxiv_2404_00249.prod_fac_sectL_sectR`: projection recovery and section-functor
  decompositions in `C × D`.
* `Papers.arxiv_2404_00249.bifunctor_map_fac_left`,
  `Papers.arxiv_2404_00249.bifunctor_map_fac_right`: vertical-section decomposition of bifunctor
  images in `E`.
* `Papers.arxiv_2404_00249.bifunctorCurrying`,
  `Papers.arxiv_2404_00249.curry_bifunctor_obj_obj`,
  `Papers.arxiv_2404_00249.curry_bifunctor_obj_map`,
  `Papers.arxiv_2404_00249.curry_bifunctor_map_app`,
  `Papers.arxiv_2404_00249.curry_bifunctor_naturality`,
  `Papers.arxiv_2404_00249.uncurry_wireFamily_obj`,
  `Papers.arxiv_2404_00249.uncurry_wireFamily_map`,
  `Papers.arxiv_2404_00249.uncurry_wireFamily_map'`: equivalence `(C ⥤ D ⥤ E) ≌ (C × D ⥤ E)`
  between curried functor-wire families and bifunctors, with explicit object and morphism
  evaluations.
* `Papers.arxiv_2404_00249.monoidalLeftWire`, `Papers.arxiv_2404_00249.monoidalLeftNatTrans`,
  `Papers.arxiv_2404_00249.monoidalWire_naturality`,
  `Papers.arxiv_2404_00249.monoidalNatTrans_naturality`,
  `Papers.arxiv_2404_00249.tensorHom_eq_monoidalWire_left`,
  `Papers.arxiv_2404_00249.tensorHom_eq_monoidalWire_right`: monoidal objects as endofunctor
  wires, morphisms as natural transformations, and the naturality square matching `f ⊗ₘ h`.
* `Papers.arxiv_2404_00249.recoverHomFromLeftWire`,
  `Papers.arxiv_2404_00249.hom_of_monoidalNatTrans`,
  `Papers.arxiv_2404_00249.tensoringLeft_faithful`: explicit unit-evaluation retraction and
  faithfulness of the functor-wire embedding `MonoidalCategory.tensoringLeft C`.
* `Papers.arxiv_2404_00249.uncurryTensoringLeftIso`,
  `Papers.arxiv_2404_00249.curryTensorIso`,
  `Papers.arxiv_2404_00249.uncurry_tensoringLeft_eq_tensor`,
  `Papers.arxiv_2404_00249.tensorLeftUnitIso`,
  `Papers.arxiv_2404_00249.tensorLeftCompIso`,
  `Papers.arxiv_2404_00249.tensorLeft_triangle`,
  `Papers.arxiv_2404_00249.tensorLeft_triangle_iso`,
  `Papers.arxiv_2404_00249.tensorLeft_leftUnitor_coherence`,
  `Papers.arxiv_2404_00249.tensorLeft_pentagon`,
  `Papers.arxiv_2404_00249.tensorLeft_pentagon_iso`: natural isomorphism and equality between the
  uncurried functor-wire embedding and `MonoidalCategory.tensor C`, structural functor-wire unit
  and composition natural isomorphisms, and triangle and pentagon coherence on functor wires.
* `Papers.arxiv_2404_00249.monoidalRightWire`, `Papers.arxiv_2404_00249.monoidalRightNatTrans`,
  `Papers.arxiv_2404_00249.monoidalRightWire_naturality`,
  `Papers.arxiv_2404_00249.hom_of_monoidalRightNatTrans`,
  `Papers.arxiv_2404_00249.tensoringRight_faithful`,
  `Papers.arxiv_2404_00249.uncurryTensoringRightIso`,
  `Papers.arxiv_2404_00249.tensorRightUnitIso`,
  `Papers.arxiv_2404_00249.tensorRightCompIso`,
  `Papers.arxiv_2404_00249.tensorRight_triangle`,
  `Papers.arxiv_2404_00249.tensorRight_pentagon`: symmetric right-wire embedding via
  `MonoidalCategory.tensoringRight C` and its structural coherence laws.
* `Papers.arxiv_2404_00249.finShiftEmbed`, `Papers.arxiv_2404_00249.finModCollapse`,
  `Papers.arxiv_2404_00249.finCastInclude`,
  `Papers.arxiv_2404_00249.types_finShiftEmbed_wire_naturality`,
  `Papers.arxiv_2404_00249.types_finShiftEmbed_hom_recovery`,
  `Papers.arxiv_2404_00249.types_fin_distinct_natTrans`,
  `Papers.arxiv_2404_00249.types_uncurryTensoringLeftIso_fin_apply`: concrete non-degenerate
  Cartesian monoidal instantiation in `Type` on `Fin 2`, `Fin 3`, and `Fin 4`.

## Source correspondence

* Section 4 (`\label{sec:products}`, Figure `\ref{fig:Product0}`): product categories `C × D`,
  vertical-section factorizations `prod_fac_left` and `prod_fac_right`, projection recovery
  `prod_fst_snd_hom`, and section-functor decompositions `prod_fac_sectR_sectL` and
  `prod_fac_sectL_sectR`.
* Section 4 (`\label{sec:products}`, Figure `\ref{fig:produce-monoidalstring}`): representation of
  each object `x` as `MonoidalCategory.tensorLeft x` and each morphism `f : x ⟶ y` as
  `(MonoidalCategory.tensoringLeft C).map f`, naturality square `monoidalWire_naturality` and
  `monoidalNatTrans_naturality` equating `(f ▷ z) ≫ (y ◁ h)`, `(x ◁ h) ≫ (f ▷ w)`, and `f ⊗ₘ h`,
  and faithful embedding `hom_of_monoidalNatTrans` and `tensoringLeft_faithful` (with dual right
  embedding `tensoringRight_faithful`).
* Appendix B (Figure `\ref{fig:Product-Options}`): equivalence `bifunctorCurrying` between bold
  bifunctor wires `C × D ⥤ E` and curried functor wires `C ⥤ (D ⥤ E)`, natural isomorphism
  `uncurryTensoringLeftIso` between `Functor.uncurry.obj (MonoidalCategory.tensoringLeft C)` and
  `MonoidalCategory.tensor C`, and functor-wire coherence isomorphisms `tensorLeftUnitIso`,
  `tensorLeftCompIso`, `tensorLeft_triangle`, and `tensorLeft_pentagon`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00249

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Prod

/-! ### 1. Product Categories, Vertical Sections, and Bifunctor Currying -/

section ProductCategories

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Vertical-section factorization in a product category `C × D` acting first on the second
coordinate while holding the first at the identity, then on the first coordinate while holding the
second at the identity. -/
theorem prod_fac_left {x y : C × D} (f : x ⟶ y) :
    f = (𝟙 x.1 ×ₘ f.2) ≫ (f.1 ×ₘ 𝟙 y.2) :=
  CategoryTheory.Prod.fac f

/-- Dual vertical-section factorization in a product category `C × D` acting first on the first
coordinate while holding the second at the identity, then on the second coordinate while holding
the first at the identity. -/
theorem prod_fac_right {x y : C × D} (f : x ⟶ y) :
    f = (f.1 ×ₘ 𝟙 x.2) ≫ (𝟙 y.1 ×ₘ f.2) :=
  CategoryTheory.Prod.fac' f

/-- Exchange law equating the two vertical-section factorizations of a product morphism
`f₁ ×ₘ f₂` in `C × D`. -/
theorem prod_section_exchange {x₁ y₁ : C} {x₂ y₂ : D} (f₁ : x₁ ⟶ y₁) (f₂ : x₂ ⟶ y₂) :
    (𝟙 x₁ ×ₘ f₂) ≫ (f₁ ×ₘ 𝟙 y₂) = (f₁ ×ₘ 𝟙 x₂) ≫ (𝟙 y₁ ×ₘ f₂) := by
  simp

/-- Every morphism `f : x ⟶ y` in `C × D` is recovered as the product morphism of its
`CategoryTheory.Prod.fst` and `CategoryTheory.Prod.snd` functor projections. -/
theorem prod_fst_snd_hom {x y : C × D} (f : x ⟶ y) :
    ((CategoryTheory.Prod.fst C D).map f ×ₘ (CategoryTheory.Prod.snd C D).map f) = f := by
  rfl

/-- Two morphisms in `C × D` are equal when their `CategoryTheory.Prod.fst` and
`CategoryTheory.Prod.snd` projections agree. -/
theorem prod_hom_ext_fst_snd {x y : C × D} {f g : x ⟶ y}
    (h₁ : (CategoryTheory.Prod.fst C D).map f = (CategoryTheory.Prod.fst C D).map g)
    (h₂ : (CategoryTheory.Prod.snd C D).map f = (CategoryTheory.Prod.snd C D).map g) : f = g :=
  CategoryTheory.Prod.hom_ext h₁ h₂

/-- Vertical-section factorization in `C × D` expressed via the section functors
`CategoryTheory.Prod.sectR` followed by `CategoryTheory.Prod.sectL`. -/
theorem prod_fac_sectR_sectL {x y : C × D} (f : x ⟶ y) :
    f = (CategoryTheory.Prod.sectR x.1 D).map f.2 ≫
      (CategoryTheory.Prod.sectL C y.2).map f.1 :=
  CategoryTheory.Prod.fac f

/-- Vertical-section factorization in `C × D` expressed via the section functors
`CategoryTheory.Prod.sectL` followed by `CategoryTheory.Prod.sectR`. -/
theorem prod_fac_sectL_sectR {x y : C × D} (f : x ⟶ y) :
    f = (CategoryTheory.Prod.sectL C x.2).map f.1 ≫
      (CategoryTheory.Prod.sectR y.1 D).map f.2 :=
  CategoryTheory.Prod.fac' f

/-- Any bifunctor `F : C × D ⥤ E` factors the image of `f : x ⟶ y` into two vertical sections in
`E`, applying `f.2` first and `f.1` second. -/
theorem bifunctor_map_fac_left (F : C × D ⥤ E) {x y : C × D} (f : x ⟶ y) :
    F.map f = F.map (𝟙 x.1 ×ₘ f.2) ≫ F.map (f.1 ×ₘ 𝟙 y.2) := by
  rw [← F.map_comp, ← prod_fac_left]

/-- Any bifunctor `F : C × D ⥤ E` factors the image of `f : x ⟶ y` into two vertical sections in
`E`, applying `f.1` first and `f.2` second. -/
theorem bifunctor_map_fac_right (F : C × D ⥤ E) {x y : C × D} (f : x ⟶ y) :
    F.map f = F.map (f.1 ×ₘ 𝟙 x.2) ≫ F.map (𝟙 y.1 ×ₘ f.2) := by
  rw [← F.map_comp, ← prod_fac_right]

/-- Object evaluation of a curried bifunctor `F : C × D ⥤ E`: fixing the upper wire `x : C` and
evaluating the resulting functor `D ⥤ E` on `y : D` yields `F.obj (x, y)`. -/
theorem curry_bifunctor_obj_obj (F : C × D ⥤ E) (x : C) (y : D) :
    ((Functor.curry.obj F).obj x).obj y = F.obj (x, y) := by
  rfl

/-- Morphism evaluation of a curried bifunctor `F : C × D ⥤ E` along the lower wire `g : y₁ ⟶ y₂`
with fixed upper wire `x : C`. -/
theorem curry_bifunctor_obj_map (F : C × D ⥤ E) (x : C) {y₁ y₂ : D} (g : y₁ ⟶ y₂) :
    ((Functor.curry.obj F).obj x).map g = F.map (𝟙 x ×ₘ g) := by
  rfl

/-- Component evaluation of the natural transformation induced by `f : x₁ ⟶ x₂` on the curried
functor wire `Functor.curry.obj F` at `y : D`. -/
theorem curry_bifunctor_map_app (F : C × D ⥤ E) {x₁ x₂ : C} (f : x₁ ⟶ x₂) (y : D) :
    ((Functor.curry.obj F).map f).app y = F.map (f ×ₘ 𝟙 y) := by
  rfl

/-- Naturality of the curried functor-wire morphism `(Functor.curry.obj F).map f` along any
morphism `g : y₁ ⟶ y₂` in `D`, and its equality with the bifunctor value `F.map (f ×ₘ g)`. -/
theorem curry_bifunctor_naturality (F : C × D ⥤ E) {x₁ x₂ : C} (f : x₁ ⟶ x₂)
    {y₁ y₂ : D} (g : y₁ ⟶ y₂) :
    ((Functor.curry.obj F).map f).app y₁ ≫ ((Functor.curry.obj F).obj x₂).map g =
      ((Functor.curry.obj F).obj x₁).map g ≫ ((Functor.curry.obj F).map f).app y₂ ∧
      ((Functor.curry.obj F).map f).app y₁ ≫ ((Functor.curry.obj F).obj x₂).map g =
        F.map (f ×ₘ g) := by
  refine ⟨?_, ?_⟩
  · exact (((Functor.curry.obj F).map f).naturality g).symm
  · simp [← F.map_comp]

/-- Object evaluation of the uncurried bifunctor associated to a functor-wire family
`G : C ⥤ D ⥤ E`. -/
theorem uncurry_wireFamily_obj (G : C ⥤ D ⥤ E) (p : C × D) :
    (Functor.uncurry.obj G).obj p = (G.obj p.1).obj p.2 := by
  rfl

/-- Morphism evaluation of `Functor.uncurry.obj G` decomposing `f : p ⟶ q` into a natural
transformation component on the functor wire followed by a mapped morphism underneath. -/
theorem uncurry_wireFamily_map (G : C ⥤ D ⥤ E) {p q : C × D} (f : p ⟶ q) :
    (Functor.uncurry.obj G).map f = (G.map f.1).app p.2 ≫ (G.obj q.1).map f.2 := by
  rfl

/-- Dual vertical-section evaluation of `Functor.uncurry.obj G` obtained by sliding the natural
transformation `G.map f.1` past `f.2` along the functor wire. -/
theorem uncurry_wireFamily_map' (G : C ⥤ D ⥤ E) {p q : C × D} (f : p ⟶ q) :
    (Functor.uncurry.obj G).map f = (G.obj p.1).map f.2 ≫ (G.map f.1).app q.2 :=
  ((G.map f.1).naturality f.2).symm

end ProductCategories

section ExplicitCurrying

universe v₁ v₂ v₃ u₁ u₂ u₃

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
  (E : Type u₃) [Category.{v₃} E]

/-- Equivalence of categories `(C ⥤ D ⥤ E) ≌ (C × D ⥤ E)` between curried functor-wire families
and bifunctors on the product category `C × D`. -/
def bifunctorCurrying : (C ⥤ D ⥤ E) ≌ (C × D ⥤ E) :=
  Functor.currying

/-- Unfolds `bifunctorCurrying` to `Functor.currying`. -/
theorem bifunctorCurrying_def :
    bifunctorCurrying C D E = Functor.currying := by
  rfl

@[simp, grind =]
theorem bifunctorCurrying_functor :
    (bifunctorCurrying C D E).functor = Functor.uncurry := by
  rfl

@[simp, grind =]
theorem bifunctorCurrying_inverse :
    (bifunctorCurrying C D E).inverse = Functor.curry := by
  rfl

end ExplicitCurrying

/-! ### 2. Monoidal Products as Functor Wires and Natural Transformations -/

section MonoidalWiresImplicit

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left-tensoring endofunctor wire `x ⊗ _ : C ⥤ C` assigned to an object `x : C`. -/
def monoidalLeftWire (x : C) : C ⥤ C :=
  MonoidalCategory.tensorLeft x

/-- Unfolds `monoidalLeftWire` to `MonoidalCategory.tensorLeft`. -/
theorem monoidalLeftWire_def (x : C) :
    monoidalLeftWire x = MonoidalCategory.tensorLeft x := by
  rfl

@[simp, grind =]
theorem monoidalLeftWire_obj (x z : C) :
    (monoidalLeftWire x).obj z = x ⊗ z := by
  rfl

@[simp, grind =]
theorem monoidalLeftWire_map (x : C) {z w : C} (h : z ⟶ w) :
    (monoidalLeftWire x).map h = x ◁ h := by
  rfl

/-- The right-whiskering natural transformation `f ▷ _ : tensorLeft x ⟶ tensorLeft y` assigned to
a morphism `f : x ⟶ y` in a monoidal category `C`. -/
def monoidalLeftNatTrans {x y : C} (f : x ⟶ y) :
    MonoidalCategory.tensorLeft x ⟶ MonoidalCategory.tensorLeft y :=
  (MonoidalCategory.tensoringLeft C).map f

/-- Unfolds `monoidalLeftNatTrans` to `(MonoidalCategory.tensoringLeft C).map f`. -/
theorem monoidalLeftNatTrans_def {x y : C} (f : x ⟶ y) :
    monoidalLeftNatTrans f = (MonoidalCategory.tensoringLeft C).map f := by
  rfl

@[simp, grind =]
theorem monoidalLeftNatTrans_app {x y : C} (f : x ⟶ y) (z : C) :
    (monoidalLeftNatTrans f).app z = f ▷ z := by
  rfl

@[simp, grind =]
theorem monoidalLeftNatTrans_id (x : C) :
    monoidalLeftNatTrans (𝟙 x) = 𝟙 (MonoidalCategory.tensorLeft x) :=
  (MonoidalCategory.tensoringLeft C).map_id x

@[simp, grind =]
theorem monoidalLeftNatTrans_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    monoidalLeftNatTrans (f ≫ g) = monoidalLeftNatTrans f ≫ monoidalLeftNatTrans g :=
  (MonoidalCategory.tensoringLeft C).map_comp f g

/-- Naturality square for monoidal functor wires: sliding a right-whiskered morphism `f : x ⟶ y`
past a left-whiskered morphism `h : z ⟶ w` commutes. -/
theorem monoidalWire_naturality {x y z w : C} (f : x ⟶ y) (h : z ⟶ w) :
    (f ▷ z) ≫ (y ◁ h) = (x ◁ h) ≫ (f ▷ w) :=
  (MonoidalCategory.whisker_exchange f h).symm

/-- Naturality of `(MonoidalCategory.tensoringLeft C).map f` with respect to any morphism
`h : z ⟶ w`, expressed directly via `tensorLeft` and `tensoringLeft`. -/
theorem monoidalNatTrans_naturality {x y z w : C} (f : x ⟶ y) (h : z ⟶ w) :
    ((MonoidalCategory.tensoringLeft C).map f).app z ≫
        (MonoidalCategory.tensorLeft y).map h =
      (MonoidalCategory.tensorLeft x).map h ≫
        ((MonoidalCategory.tensoringLeft C).map f).app w :=
  (((MonoidalCategory.tensoringLeft C).map f).naturality h).symm

/-- The tensor product of morphisms `f ⊗ₘ h` equals the left-first functor-wire composite
`(f ▷ z) ≫ (y ◁ h)` and its explicit identity-tensored form `(f ⊗ₘ 𝟙 z) ≫ (𝟙 y ⊗ₘ h)`. -/
theorem tensorHom_eq_monoidalWire_left {x y z w : C} (f : x ⟶ y) (h : z ⟶ w) :
    f ⊗ₘ h = (f ▷ z) ≫ (y ◁ h) ∧ f ⊗ₘ h = (f ⊗ₘ 𝟙 z) ≫ (𝟙 y ⊗ₘ h) :=
  ⟨MonoidalCategory.tensorHom_def f h, by simp [MonoidalCategory.tensorHom_def]⟩

/-- The tensor product of morphisms `f ⊗ₘ h` equals the right-first functor-wire composite
`(x ◁ h) ≫ (f ▷ w)` and its explicit identity-tensored form `(𝟙 x ⊗ₘ h) ≫ (f ⊗ₘ 𝟙 w)`. -/
theorem tensorHom_eq_monoidalWire_right {x y z w : C} (f : x ⟶ y) (h : z ⟶ w) :
    f ⊗ₘ h = (x ◁ h) ≫ (f ▷ w) ∧ f ⊗ₘ h = (𝟙 x ⊗ₘ h) ≫ (f ⊗ₘ 𝟙 w) :=
  ⟨MonoidalCategory.tensorHom_def' f h, by simp [MonoidalCategory.tensorHom_def']⟩

/-! ### 3. Faithful Embedding of Monoidal String Diagrams into Functor String Diagrams -/

/-- Retraction recovering a morphism `x ⟶ y` in `C` from any natural transformation
`α : tensorLeft x ⟶ tensorLeft y` by evaluating at `𝟙_ C` and conjugating by the right unitors. -/
def recoverHomFromLeftWire {x y : C}
    (α : MonoidalCategory.tensorLeft x ⟶ MonoidalCategory.tensorLeft y) : x ⟶ y :=
  (ρ_ x).inv ≫ α.app (𝟙_ C) ≫ (ρ_ y).hom

/-- Unfolds `recoverHomFromLeftWire` to evaluation at `𝟙_ C` conjugated by `ρ_`. -/
theorem recoverHomFromLeftWire_def {x y : C}
    (α : MonoidalCategory.tensorLeft x ⟶ MonoidalCategory.tensorLeft y) :
    recoverHomFromLeftWire α = (ρ_ x).inv ≫ α.app (𝟙_ C) ≫ (ρ_ y).hom := by
  rfl

@[simp, grind =]
theorem recoverHomFromLeftWire_id (x : C) :
    recoverHomFromLeftWire (𝟙 (MonoidalCategory.tensorLeft x)) = 𝟙 x := by
  simp [recoverHomFromLeftWire]

@[simp, grind =]
theorem recoverHomFromLeftWire_comp {x y z : C}
    (α : MonoidalCategory.tensorLeft x ⟶ MonoidalCategory.tensorLeft y)
    (β : MonoidalCategory.tensorLeft y ⟶ MonoidalCategory.tensorLeft z) :
    recoverHomFromLeftWire (α ≫ β) = recoverHomFromLeftWire α ≫ recoverHomFromLeftWire β := by
  simp [recoverHomFromLeftWire]

/-- Explicit recovery of any morphism `f : x ⟶ y` from its induced natural transformation on
left-tensoring functor wires by evaluating at the monoidal unit `𝟙_ C` and conjugating by `ρ_`. -/
theorem hom_of_monoidalNatTrans {x y : C} (f : x ⟶ y) :
    f = (ρ_ x).inv ≫ ((MonoidalCategory.tensoringLeft C).map f).app (𝟙_ C) ≫ (ρ_ y).hom := by
  simp

@[simp, grind =]
theorem recoverHomFromLeftWire_map {x y : C} (f : x ⟶ y) :
    recoverHomFromLeftWire ((MonoidalCategory.tensoringLeft C).map f) = f :=
  (hom_of_monoidalNatTrans f).symm

end MonoidalWiresImplicit

section MonoidalWiresExplicit

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- Faithfulness of `MonoidalCategory.tensoringLeft C : C ⥤ (C ⥤ C)`, witnessing that distinct
morphisms in `C` induce distinct natural transformations between functor wires. -/
theorem tensoringLeft_faithful :
    (MonoidalCategory.tensoringLeft C).Faithful where
  map_injective {x y} f g h := by
    rw [hom_of_monoidalNatTrans f, hom_of_monoidalNatTrans g, h]

/-! ### 4. Equivalence of Bifunctor and Curried Functor-Wire Views & Coherence -/

/-- Natural isomorphism identifying the uncurried left-tensoring functor-wire family
`Functor.uncurry.obj (MonoidalCategory.tensoringLeft C)` with the monoidal product bifunctor
`MonoidalCategory.tensor C : C × C ⥤ C`. -/
@[simps!]
def uncurryTensoringLeftIso :
    Functor.uncurry.obj (MonoidalCategory.tensoringLeft C) ≅ MonoidalCategory.tensor C :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {p q} f ↦ by
    simp [MonoidalCategory.tensorHom_def])

/-- Natural isomorphism identifying the curried monoidal product bifunctor
`Functor.curry.obj (MonoidalCategory.tensor C)` with `MonoidalCategory.tensoringLeft C`. -/
@[simps!]
def curryTensorIso :
    Functor.curry.obj (MonoidalCategory.tensor C) ≅ MonoidalCategory.tensoringLeft C :=
  NatIso.ofComponents (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) (by simp))
    (fun f ↦ by ext; simp)

/-- Equality of functors `Functor.uncurry.obj (MonoidalCategory.tensoringLeft C)` and
`MonoidalCategory.tensor C`. -/
theorem uncurry_tensoringLeft_eq_tensor :
    Functor.uncurry.obj (MonoidalCategory.tensoringLeft C) = MonoidalCategory.tensor C :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by simp [MonoidalCategory.tensorHom_def])

/-- Structural natural isomorphism identifying the monoidal unit functor wire
`MonoidalCategory.tensorLeft (𝟙_ C)` with the identity endofunctor `𝟭 C`. -/
def tensorLeftUnitIso :
    MonoidalCategory.tensorLeft (𝟙_ C) ≅ 𝟭 C :=
  MonoidalCategory.leftUnitorNatIso C

/-- Unfolds `tensorLeftUnitIso` to `MonoidalCategory.leftUnitorNatIso C`. -/
theorem tensorLeftUnitIso_def :
    tensorLeftUnitIso C = MonoidalCategory.leftUnitorNatIso C := by
  rfl

end MonoidalWiresExplicit

section MonoidalLeftCoherence

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

@[simp, grind =]
theorem tensorLeftUnitIso_hom_app (z : C) :
    (tensorLeftUnitIso C).hom.app z = (λ_ z).hom := by
  rfl

@[simp, grind =]
theorem tensorLeftUnitIso_inv_app (z : C) :
    (tensorLeftUnitIso C).inv.app z = (λ_ z).inv := by
  rfl

/-- Structural natural isomorphism decomposing a tensor-product functor wire
`MonoidalCategory.tensorLeft (x ⊗ y)` into the composite of functor wires
`MonoidalCategory.tensorLeft y ⋙ MonoidalCategory.tensorLeft x`. -/
def tensorLeftCompIso (x y : C) :
    MonoidalCategory.tensorLeft (x ⊗ y) ≅
      MonoidalCategory.tensorLeft y ⋙ MonoidalCategory.tensorLeft x :=
  MonoidalCategory.tensorLeftTensor x y

/-- Unfolds `tensorLeftCompIso` to `MonoidalCategory.tensorLeftTensor x y`. -/
theorem tensorLeftCompIso_def (x y : C) :
    tensorLeftCompIso x y = MonoidalCategory.tensorLeftTensor x y := by
  rfl

@[simp, grind =]
theorem tensorLeftCompIso_hom_app (x y z : C) :
    (tensorLeftCompIso x y).hom.app z = (α_ x y z).hom := by
  rfl

@[simp, grind =]
theorem tensorLeftCompIso_inv_app (x y z : C) :
    (tensorLeftCompIso x y).inv.app z = (α_ x y z).inv := by
  simp [tensorLeftCompIso]

/-- Triangle coherence on left functor wires: decomposing `tensorLeft (x ⊗ 𝟙_ C)` via
`tensorLeftCompIso` and eliminating the `𝟙_ C` wire via `tensorLeftUnitIso` equals the natural
transformation induced by `(ρ_ x).hom`. -/
theorem tensorLeft_triangle (x : C) :
    (tensorLeftCompIso x (𝟙_ C)).hom ≫
        Functor.whiskerRight (tensorLeftUnitIso C).hom (MonoidalCategory.tensorLeft x) ≫
        (Functor.leftUnitor (MonoidalCategory.tensorLeft x)).hom =
      (MonoidalCategory.tensoringLeft C).map (ρ_ x).hom := by
  ext y
  simp

/-- Natural isomorphism form of triangle coherence on left functor wires. -/
theorem tensorLeft_triangle_iso (x : C) :
    tensorLeftCompIso x (𝟙_ C) ≪≫
        Functor.isoWhiskerRight (tensorLeftUnitIso C) (MonoidalCategory.tensorLeft x) ≪≫
        Functor.leftUnitor (MonoidalCategory.tensorLeft x) =
      (MonoidalCategory.tensoringLeft C).mapIso (ρ_ x) :=
  Iso.ext (by simpa using tensorLeft_triangle x)

/-- Left-unit coherence on left functor wires: decomposing `tensorLeft (𝟙_ C ⊗ x)` via
`tensorLeftCompIso` and eliminating the outer `𝟙_ C` wire via `tensorLeftUnitIso` equals the
natural transformation induced by `(λ_ x).hom`. -/
theorem tensorLeft_leftUnitor_coherence (x : C) :
    (tensorLeftCompIso (𝟙_ C) x).hom ≫
        Functor.whiskerLeft (MonoidalCategory.tensorLeft x) (tensorLeftUnitIso C).hom ≫
        (Functor.rightUnitor (MonoidalCategory.tensorLeft x)).hom =
      (MonoidalCategory.tensoringLeft C).map (λ_ x).hom := by
  ext y
  simp

/-- Pentagon coherence on left functor wires: the two canonical decompositions of
`tensorLeft ((w ⊗ x) ⊗ y)` into the triple functor-wire composite
`tensorLeft y ⋙ tensorLeft x ⋙ tensorLeft w` agree as natural transformations. -/
theorem tensorLeft_pentagon (w x y : C) :
    (MonoidalCategory.tensoringLeft C).map (α_ w x y).hom ≫
        (tensorLeftCompIso w (x ⊗ y)).hom ≫
        Functor.whiskerRight (tensorLeftCompIso x y).hom (MonoidalCategory.tensorLeft w) ≫
        (Functor.associator (MonoidalCategory.tensorLeft y) (MonoidalCategory.tensorLeft x)
          (MonoidalCategory.tensorLeft w)).hom =
      (tensorLeftCompIso (w ⊗ x) y).hom ≫
        Functor.whiskerLeft (MonoidalCategory.tensorLeft y) (tensorLeftCompIso w x).hom := by
  ext z
  simp

/-- Natural isomorphism form of pentagon coherence on left functor wires. -/
theorem tensorLeft_pentagon_iso (w x y : C) :
    (MonoidalCategory.tensoringLeft C).mapIso (α_ w x y) ≪≫
        tensorLeftCompIso w (x ⊗ y) ≪≫
        Functor.isoWhiskerRight (tensorLeftCompIso x y) (MonoidalCategory.tensorLeft w) ≪≫
        Functor.associator (MonoidalCategory.tensorLeft y) (MonoidalCategory.tensorLeft x)
          (MonoidalCategory.tensorLeft w) =
      tensorLeftCompIso (w ⊗ x) y ≪≫
        Functor.isoWhiskerLeft (MonoidalCategory.tensorLeft y) (tensorLeftCompIso w x) :=
  Iso.ext (by simpa using tensorLeft_pentagon w x y)

/-! ### 5. Symmetric Right-Wire Embedding via `tensoringRight` -/

/-- The right-tensoring endofunctor wire `_ ⊗ x : C ⥤ C` assigned to an object `x : C`. -/
def monoidalRightWire (x : C) : C ⥤ C :=
  MonoidalCategory.tensorRight x

/-- Unfolds `monoidalRightWire` to `MonoidalCategory.tensorRight`. -/
theorem monoidalRightWire_def (x : C) :
    monoidalRightWire x = MonoidalCategory.tensorRight x := by
  rfl

@[simp, grind =]
theorem monoidalRightWire_obj (x z : C) :
    (monoidalRightWire x).obj z = z ⊗ x := by
  rfl

@[simp, grind =]
theorem monoidalRightWire_map (x : C) {z w : C} (h : z ⟶ w) :
    (monoidalRightWire x).map h = h ▷ x := by
  rfl

/-- The left-whiskering natural transformation `_ ◁ f : tensorRight x ⟶ tensorRight y` assigned to
a morphism `f : x ⟶ y` in `C`. -/
def monoidalRightNatTrans {x y : C} (f : x ⟶ y) :
    MonoidalCategory.tensorRight x ⟶ MonoidalCategory.tensorRight y :=
  (MonoidalCategory.tensoringRight C).map f

/-- Unfolds `monoidalRightNatTrans` to `(MonoidalCategory.tensoringRight C).map f`. -/
theorem monoidalRightNatTrans_def {x y : C} (f : x ⟶ y) :
    monoidalRightNatTrans f = (MonoidalCategory.tensoringRight C).map f := by
  rfl

@[simp, grind =]
theorem monoidalRightNatTrans_app {x y : C} (f : x ⟶ y) (z : C) :
    (monoidalRightNatTrans f).app z = z ◁ f := by
  rfl

/-- Naturality square for right-tensoring functor wires and equality with `h ⊗ₘ f`. -/
theorem monoidalRightWire_naturality {x y z w : C} (f : x ⟶ y) (h : z ⟶ w) :
    (h ▷ x) ≫ (w ◁ f) = (z ◁ f) ≫ (h ▷ y) ∧ (h ▷ x) ≫ (w ◁ f) = h ⊗ₘ f :=
  ⟨(MonoidalCategory.whisker_exchange h f).symm, (MonoidalCategory.tensorHom_def h f).symm⟩

/-- Explicit recovery of `f : x ⟶ y` from its induced natural transformation on right-tensoring
functor wires by evaluating at `𝟙_ C` and conjugating by the left unitors `λ_`. -/
theorem hom_of_monoidalRightNatTrans {x y : C} (f : x ⟶ y) :
    f = (λ_ x).inv ≫ ((MonoidalCategory.tensoringRight C).map f).app (𝟙_ C) ≫ (λ_ y).hom := by
  simp

end MonoidalLeftCoherence

section MonoidalRightExplicit

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- Faithfulness of the right-wire functor embedding `MonoidalCategory.tensoringRight C`. -/
theorem tensoringRight_faithful :
    (MonoidalCategory.tensoringRight C).Faithful where
  map_injective {x y} f g h := by
    rw [hom_of_monoidalRightNatTrans f, hom_of_monoidalRightNatTrans g, h]

/-- Natural isomorphism identifying the uncurried right-tensoring functor-wire family
`Functor.uncurry.obj (MonoidalCategory.tensoringRight C)` with the swapped tensor bifunctor
`CategoryTheory.Prod.swap C C ⋙ MonoidalCategory.tensor C`. -/
@[simps!]
def uncurryTensoringRightIso :
    Functor.uncurry.obj (MonoidalCategory.tensoringRight C) ≅
      CategoryTheory.Prod.swap C C ⋙ MonoidalCategory.tensor C :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {p q} f ↦ by
    simp [MonoidalCategory.tensorHom_def'])

/-- Structural natural isomorphism identifying `MonoidalCategory.tensorRight (𝟙_ C)` with `𝟭 C`. -/
def tensorRightUnitIso :
    MonoidalCategory.tensorRight (𝟙_ C) ≅ 𝟭 C :=
  MonoidalCategory.rightUnitorNatIso C

/-- Unfolds `tensorRightUnitIso` to `MonoidalCategory.rightUnitorNatIso C`. -/
theorem tensorRightUnitIso_def :
    tensorRightUnitIso C = MonoidalCategory.rightUnitorNatIso C := by
  rfl

end MonoidalRightExplicit

section MonoidalRightCoherence

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

@[simp, grind =]
theorem tensorRightUnitIso_hom_app (z : C) :
    (tensorRightUnitIso C).hom.app z = (ρ_ z).hom := by
  rfl

@[simp, grind =]
theorem tensorRightUnitIso_inv_app (z : C) :
    (tensorRightUnitIso C).inv.app z = (ρ_ z).inv := by
  rfl

/-- Structural natural isomorphism decomposing `MonoidalCategory.tensorRight (x ⊗ y)` into
`MonoidalCategory.tensorRight x ⋙ MonoidalCategory.tensorRight y`. -/
def tensorRightCompIso (x y : C) :
    MonoidalCategory.tensorRight (x ⊗ y) ≅
      MonoidalCategory.tensorRight x ⋙ MonoidalCategory.tensorRight y :=
  MonoidalCategory.tensorRightTensor x y

/-- Unfolds `tensorRightCompIso` to `MonoidalCategory.tensorRightTensor x y`. -/
theorem tensorRightCompIso_def (x y : C) :
    tensorRightCompIso x y = MonoidalCategory.tensorRightTensor x y := by
  rfl

@[simp, grind =]
theorem tensorRightCompIso_hom_app (x y z : C) :
    (tensorRightCompIso x y).hom.app z = (α_ z x y).inv := by
  rfl

@[simp, grind =]
theorem tensorRightCompIso_inv_app (x y z : C) :
    (tensorRightCompIso x y).inv.app z = (α_ z x y).hom := by
  simp [tensorRightCompIso]

/-- Triangle coherence on right functor wires: decomposing `tensorRight (𝟙_ C ⊗ y)` and eliminating
the `𝟙_ C` wire via `tensorRightUnitIso` equals the natural transformation induced by `(λ_ y).hom`.
-/
theorem tensorRight_triangle (y : C) :
    (tensorRightCompIso (𝟙_ C) y).hom ≫
        Functor.whiskerRight (tensorRightUnitIso C).hom (MonoidalCategory.tensorRight y) ≫
        (Functor.leftUnitor (MonoidalCategory.tensorRight y)).hom =
      (MonoidalCategory.tensoringRight C).map (λ_ y).hom := by
  ext x
  simp

/-- Pentagon coherence on right functor wires: the two canonical decompositions of
`tensorRight (x ⊗ (y ⊗ z))` into `tensorRight x ⋙ tensorRight y ⋙ tensorRight z` agree. -/
theorem tensorRight_pentagon (x y z : C) :
    (MonoidalCategory.tensoringRight C).map (α_ x y z).inv ≫
        (tensorRightCompIso (x ⊗ y) z).hom ≫
        Functor.whiskerRight (tensorRightCompIso x y).hom (MonoidalCategory.tensorRight z) ≫
        (Functor.associator (MonoidalCategory.tensorRight x) (MonoidalCategory.tensorRight y)
          (MonoidalCategory.tensorRight z)).hom =
      (tensorRightCompIso x (y ⊗ z)).hom ≫
        Functor.whiskerLeft (MonoidalCategory.tensorRight x) (tensorRightCompIso y z).hom := by
  ext w
  simp

end MonoidalRightCoherence

/-! ### 6. Concrete Non-Degenerate Cartesian Monoidal Instantiation in `Type` -/

section ConcreteTypesExample

/-- Non-constant injective morphism `(Fin 2 : Type) ⟶ (Fin 3 : Type)` sending `i ↦ i + 1` in the
Cartesian monoidal category `Type`. -/
def finShiftEmbed : (Fin 2 : Type) ⟶ (Fin 3 : Type) :=
  TypeCat.ofHom (fun i ↦ ⟨i.1 + 1, by omega⟩)

@[simp, grind =]
theorem finShiftEmbed_apply (i : Fin 2) :
    (finShiftEmbed i).1 = i.1 + 1 := by
  rfl

/-- Surjective morphism `(Fin 3 : Type) ⟶ (Fin 2 : Type)` reducing modulo `2` in `Type`. -/
def finModCollapse : (Fin 3 : Type) ⟶ (Fin 2 : Type) :=
  TypeCat.ofHom (fun j ↦ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩)

@[simp, grind =]
theorem finModCollapse_apply (j : Fin 3) :
    (finModCollapse j).1 = j.1 % 2 := by
  rfl

/-- Alternative morphism `(Fin 2 : Type) ⟶ (Fin 3 : Type)` sending `i ↦ i` to witness faithfulness
against `finShiftEmbed`. -/
def finCastInclude : (Fin 2 : Type) ⟶ (Fin 3 : Type) :=
  TypeCat.ofHom (fun i ↦ ⟨i.1, by omega⟩)

@[simp, grind =]
theorem finCastInclude_apply (i : Fin 2) :
    (finCastInclude i).1 = i.1 := by
  rfl

/-- Concrete verification on `Fin 2` and `Fin 3` in `Type` of naturality along monoidal functor
wires and agreement with the Cartesian tensor product `finShiftEmbed ⊗ₘ finModCollapse`. -/
theorem types_finShiftEmbed_wire_naturality (i : Fin 2) (j : Fin 3) :
    (((finShiftEmbed ▷ (Fin 3 : Type)) ≫ ((Fin 3 : Type) ◁ finModCollapse)) (i, j) =
      (((Fin 2 : Type) ◁ finModCollapse) ≫ (finShiftEmbed ▷ (Fin 2 : Type))) (i, j)) ∧
      ((finShiftEmbed ⊗ₘ finModCollapse) (i, j) = (finShiftEmbed i, finModCollapse j)) := by
  refine ⟨?_, rfl⟩
  rw [monoidalWire_naturality]

/-- Concrete verification of `hom_of_monoidalNatTrans` on `finShiftEmbed : Fin 2 ⟶ Fin 3` in the
Cartesian monoidal category `Type`, both as morphisms and pointwise on every element of `Fin 2`. -/
theorem types_finShiftEmbed_hom_recovery :
    finShiftEmbed =
      (ρ_ (Fin 2 : Type)).inv ≫
        ((MonoidalCategory.tensoringLeft Type).map finShiftEmbed).app (𝟙_ Type) ≫
        (ρ_ (Fin 3 : Type)).hom ∧
      ∀ i : Fin 2,
        ((ρ_ (Fin 2 : Type)).inv ≫
          ((MonoidalCategory.tensoringLeft Type).map finShiftEmbed).app (𝟙_ Type) ≫
          (ρ_ (Fin 3 : Type)).hom) i = finShiftEmbed i :=
  ⟨hom_of_monoidalNatTrans finShiftEmbed, fun _ ↦ rfl⟩

/-- Non-degeneracy witness in `Type`: the distinct morphisms `finShiftEmbed` and `finCastInclude`
from `Fin 2` to `Fin 3` induce distinct natural transformations on `tensorLeft` functor wires. -/
theorem types_fin_distinct_natTrans :
    finShiftEmbed ≠ finCastInclude ∧
      (MonoidalCategory.tensoringLeft Type).map finShiftEmbed ≠
        (MonoidalCategory.tensoringLeft Type).map finCastInclude := by
  have hne : finShiftEmbed ≠ finCastInclude := by
    intro h
    have h0 : (finShiftEmbed 0).1 = (finCastInclude 0).1 := by rw [h]
    change 1 = 0 at h0
    exact Nat.one_ne_zero h0
  exact ⟨hne, fun hmap ↦ hne ((tensoringLeft_faithful Type).map_injective hmap)⟩

/-- Concrete verification of `uncurryTensoringLeftIso Type` on the product morphism
`finShiftEmbed ×ₘ finModCollapse` in `Type × Type` evaluated on `(i, j) : Fin 2 × Fin 3`, together
with functor-wire reassociation on `Fin 2`, `Fin 3`, and `Fin 4`. -/
theorem types_uncurryTensoringLeftIso_fin_apply (i : Fin 2) (j : Fin 3) (k : Fin 4) :
    ((uncurryTensoringLeftIso Type).hom.app ((Fin 3 : Type), (Fin 2 : Type))
      (((Functor.uncurry.obj (MonoidalCategory.tensoringLeft Type)).map
        (finShiftEmbed ×ₘ finModCollapse)) (i, j)) =
      ((MonoidalCategory.tensor Type).map (finShiftEmbed ×ₘ finModCollapse)) (i, j)) ∧
      ((MonoidalCategory.tensor Type).map (finShiftEmbed ×ₘ finModCollapse)) (i, j) =
        (finShiftEmbed i, finModCollapse j) ∧
      (tensorLeftCompIso (Fin 2 : Type) (Fin 3 : Type)).hom.app (Fin 4 : Type) ((i, j), k) =
        (i, (j, k)) :=
  ⟨rfl, rfl, rfl⟩

end ConcreteTypesExample

end Papers.arxiv_2404_00249
