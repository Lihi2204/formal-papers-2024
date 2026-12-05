module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Barbarossa, "An excursion into
   Dialectica and Differentiation", arXiv:2410.22494, https://arxiv.org/abs/2410.22494. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Classical Differential Linear Logic Categories

This module formalizes the classical Differential Linear Logic (DiLL) categorical framework from
Section 2.2 of Barbarossa (`arXiv:2410.22494`), together with:

* `Papers.«arxiv-2410.22494».CMonEnriched` and `Papers.«arxiv-2410.22494».ClassicalDiLLCategory`:
  a commutative-monoid-enriched, symmetric monoidal closed, $\star$-autonomous Seely category
  with finite biproducts and differential storage modality (`!`, `d`, `p`, `ctr`, `wkn`, `coctr`,
  `cowkn`, `coder`, `derivingTrans`).
* Derived operations `prom`, `partialDeriv`, `pushforward`, `dualMap`, `dualHom`, and `transpose`,
  together with additivity, duality, comonad, and differential-storage identities.
* The coKleisli category `CoKl C := Cokleisli bang` and its finite Cartesian products
  (`coKlBinaryFan`, `instCoKlHasBinaryProducts`, `instCoKlHasTerminal`,
  `instCoKlHasFiniteProducts`, and `coKlProdIso`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22494

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.SymmetricCategory
open scoped ZeroObject

universe v u

/-! ### 1. Commutative-monoid enrichment and `ClassicalDiLLCategory` (Section 2.2) -/

/-- A category enriched over commutative monoids: each homset carries an `AddCommMonoid`
structure with bilinear composition. -/
class CMonEnriched (C : Type u) [Category.{v} C] where
  /-- Commutative monoid structure on each homset `A ⟶ B`. -/
  homAdd : ∀ A B : C, AddCommMonoid (A ⟶ B)
  /-- Left distributivity of composition over addition. -/
  add_comp : ∀ {A B D : C} (f f' : A ⟶ B) (g : B ⟶ D), (f + f') ≫ g = f ≫ g + f' ≫ g
  /-- Right distributivity of composition over addition. -/
  comp_add : ∀ {A B D : C} (f : A ⟶ B) (g g' : B ⟶ D), f ≫ (g + g') = f ≫ g + f ≫ g'
  /-- Left absorption of zero under composition. -/
  zero_comp : ∀ {A B D : C} (g : B ⟶ D), (0 : A ⟶ B) ≫ g = 0
  /-- Right absorption of zero under composition. -/
  comp_zero : ∀ {A B D : C} (f : A ⟶ B), f ≫ (0 : B ⟶ D) = 0

attribute [instance_reducible, scoped instance] CMonEnriched.homAdd
attribute [reassoc (attr := scoped simp)] CMonEnriched.add_comp CMonEnriched.comp_add

/-- A commutative-monoid-enriched category has zero morphisms given by its homset `0`, with
definitionally matching `Zero` instances. -/
scoped instance (priority := 100) instHasZeroMorphismsOfCMonEnriched (C : Type u) [Category.{v} C]
    [CMonEnriched C] : HasZeroMorphisms C where
  zero := fun A B => (CMonEnriched.homAdd A B).toZero
  comp_zero := fun f _ => CMonEnriched.comp_zero f
  zero_comp := fun _ _ _ g => CMonEnriched.zero_comp g

/-- A classical Differential Linear Logic (DiLL) category (Barbarossa `arXiv:2410.22494`,
Section 2.2 Notes; Melliès / Ehrhard / Blute--Cockett--Seely): a commutative-monoid-enriched,
symmetric monoidal closed, $\star$-autonomous Seely category with finite biproducts and a
differential storage comonad `!`. -/
class ClassicalDiLLCategory (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [SymmetricCategory C] [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C]
    [HasBinaryBiproducts C] where
  /-- Left zero absorption of tensor product on morphisms. -/
  zero_tensorHom : ∀ {A B D E : C} (g : D ⟶ E), (0 : A ⟶ B) ⊗ₘ g = 0
  /-- Right zero absorption of tensor product on morphisms. -/
  tensorHom_zero : ∀ {A B D E : C} (f : A ⟶ B), f ⊗ₘ (0 : D ⟶ E) = 0
  /-- Left additivity of tensor product on morphisms. -/
  add_tensorHom : ∀ {A B D E : C} (f f' : A ⟶ B) (g : D ⟶ E),
    (f + f') ⊗ₘ g = f ⊗ₘ g + f' ⊗ₘ g
  /-- Right additivity of tensor product on morphisms. -/
  tensorHom_add : ∀ {A B D E : C} (f : A ⟶ B) (g g' : D ⟶ E),
    f ⊗ₘ (g + g') = f ⊗ₘ g + f ⊗ₘ g'
  /-- The exponential comonad `(!, d, p)`. -/
  bang : Comonad C
  /-- Binary Seely isomorphism `!A ⊗ !B ≅ !(A ⊞ B)`. -/
  seelyIso : ∀ A B : C, bang.obj A ⊗ bang.obj B ≅ bang.obj (A ⊞ B)
  /-- Naturality of the binary Seely isomorphism. -/
  seelyIso_natural : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
    (bang.map f ⊗ₘ bang.map g) ≫ (seelyIso A' B').hom =
      (seelyIso A B).hom ≫ bang.map (biprod.map f g)
  /-- Nullary Seely isomorphism `𝟙_ C ≅ !0`. -/
  seelyUnit : 𝟙_ C ≅ bang.obj (0 : C)
  /-- Contraction natural transformation `ctr : !A ⟶ !A ⊗ !A`. -/
  ctr : ∀ A : C, bang.obj A ⟶ bang.obj A ⊗ bang.obj A
  /-- Weakening natural transformation `wkn : !A ⟶ 𝟙_ C`. -/
  wkn : ∀ A : C, bang.obj A ⟶ 𝟙_ C
  /-- Naturality of contraction. -/
  ctr_natural : ∀ {A B : C} (f : A ⟶ B),
    bang.map f ≫ ctr B = ctr A ≫ (bang.map f ⊗ₘ bang.map f)
  /-- Naturality of weakening. -/
  wkn_natural : ∀ {A B : C} (f : A ⟶ B), bang.map f ≫ wkn B = wkn A
  /-- Compatibility of digging `p = bang.δ` with contraction. -/
  p_ctr : ∀ A : C, bang.δ.app A ≫ ctr (bang.obj A) = ctr A ≫ (bang.δ.app A ⊗ₘ bang.δ.app A)
  /-- Compatibility of digging `p = bang.δ` with weakening. -/
  p_wkn : ∀ A : C, bang.δ.app A ≫ wkn (bang.obj A) = wkn A
  /-- Left counit law for `(ctr, wkn)`. -/
  ctr_wkn_left : ∀ A : C,
    ctr A ≫ (wkn A ⊗ₘ 𝟙 (bang.obj A)) ≫ (λ_ (bang.obj A)).hom = 𝟙 (bang.obj A)
  /-- Right counit law for `(ctr, wkn)`. -/
  ctr_wkn_right : ∀ A : C,
    ctr A ≫ (𝟙 (bang.obj A) ⊗ₘ wkn A) ≫ (ρ_ (bang.obj A)).hom = 𝟙 (bang.obj A)
  /-- Coassociativity of contraction. -/
  ctr_assoc : ∀ A : C,
    ctr A ≫ (ctr A ⊗ₘ 𝟙 (bang.obj A)) ≫ (α_ (bang.obj A) (bang.obj A) (bang.obj A)).hom =
      ctr A ≫ (𝟙 (bang.obj A) ⊗ₘ ctr A)
  /-- Cocommutativity of contraction. -/
  ctr_symm : ∀ A : C, ctr A ≫ (β_ (bang.obj A) (bang.obj A)).hom = ctr A
  /-- First projection compatibility of the binary Seely isomorphism. -/
  seelyIso_hom_bang_fst : ∀ A B : C,
    (seelyIso A B).hom ≫ bang.map biprod.fst =
      (𝟙 (bang.obj A) ⊗ₘ wkn B) ≫ (ρ_ (bang.obj A)).hom
  /-- Second projection compatibility of the binary Seely isomorphism. -/
  seelyIso_hom_bang_snd : ∀ A B : C,
    (seelyIso A B).hom ≫ bang.map biprod.snd =
      (wkn A ⊗ₘ 𝟙 (bang.obj B)) ≫ (λ_ (bang.obj B)).hom
  /-- Monoidal comonoid compatibility of `seelyIso` with `ctr`. -/
  seelyIso_ctr : ∀ A B : C,
    (seelyIso A B).hom ≫ ctr (A ⊞ B) =
      (ctr A ⊗ₘ ctr B) ≫
        (α_ (bang.obj A) (bang.obj A) (bang.obj B ⊗ bang.obj B)).hom ≫
        (𝟙 (bang.obj A) ⊗ₘ
          ((α_ (bang.obj A) (bang.obj B) (bang.obj B)).inv ≫
            ((β_ (bang.obj A) (bang.obj B)).hom ⊗ₘ 𝟙 (bang.obj B)) ≫
            (α_ (bang.obj B) (bang.obj A) (bang.obj B)).hom)) ≫
        (α_ (bang.obj A) (bang.obj B) (bang.obj A ⊗ bang.obj B)).inv ≫
        ((seelyIso A B).hom ⊗ₘ (seelyIso A B).hom)
  /-- Compatibility of `seelyUnit` with `ctr`. -/
  seelyUnit_ctr :
    seelyUnit.hom ≫ ctr (0 : C) = (λ_ (𝟙_ C)).inv ≫ (seelyUnit.hom ⊗ₘ seelyUnit.hom)
  /-- Compatibility of `seelyUnit` with `wkn`. -/
  seelyUnit_wkn : seelyUnit.hom ≫ wkn (0 : C) = 𝟙 (𝟙_ C)
  /-- Seely promotion of a binary biproduct lift. -/
  prom_biprod_lift : ∀ {X A B : C} (f : bang.obj X ⟶ A) (g : bang.obj X ⟶ B),
    ctr X ≫ ((bang.δ.app X ≫ bang.map f) ⊗ₘ (bang.δ.app X ≫ bang.map g)) ≫
      (seelyIso A B).hom = bang.δ.app X ≫ bang.map (biprod.lift f g)
  /-- Seely promotion of the zero-object arrow. -/
  prom_zero_obj : ∀ {X : C},
    wkn X ≫ seelyUnit.hom = bang.δ.app X ≫ bang.map (0 : bang.obj X ⟶ (0 : C))
  /-- Cocontraction natural transformation `coctr : !A ⊗ !A ⟶ !A`. -/
  coctr : ∀ A : C, bang.obj A ⊗ bang.obj A ⟶ bang.obj A
  /-- Coweakening natural transformation `cowkn : 𝟙_ C ⟶ !A`. -/
  cowkn : ∀ A : C, 𝟙_ C ⟶ bang.obj A
  /-- Codereliction natural transformation `coder : A ⟶ !A`. -/
  coder : ∀ A : C, A ⟶ bang.obj A
  /-- Naturality of cocontraction. -/
  coctr_natural : ∀ {A B : C} (f : A ⟶ B),
    (bang.map f ⊗ₘ bang.map f) ≫ coctr B = coctr A ≫ bang.map f
  /-- Naturality of coweakening. -/
  cowkn_natural : ∀ {A B : C} (f : A ⟶ B), cowkn A ≫ bang.map f = cowkn B
  /-- Naturality of codereliction. -/
  coder_natural : ∀ {A B : C} (f : A ⟶ B), f ≫ coder B = coder A ≫ bang.map f
  /-- Deriving followed by dereliction (`∂ ; d = (1 ⊗ wkn) ; ρ`). -/
  deriving_d : ∀ A : C,
    (coder A ⊗ₘ 𝟙 (bang.obj A)) ≫ coctr A ≫ bang.ε.app A =
      (𝟙 A ⊗ₘ wkn A) ≫ (ρ_ A).hom
  /-- Deriving followed by weakening vanishes (`∂ ; wkn = 0`). -/
  deriving_wkn : ∀ A : C,
    (coder A ⊗ₘ 𝟙 (bang.obj A)) ≫ coctr A ≫ wkn A = 0
  /-- Leibniz rule for deriving followed by contraction. -/
  deriving_ctr : ∀ A : C,
    (coder A ⊗ₘ 𝟙 (bang.obj A)) ≫ coctr A ≫ ctr A =
      (𝟙 A ⊗ₘ ctr A) ≫ (α_ A (bang.obj A) (bang.obj A)).inv ≫
        (((coder A ⊗ₘ 𝟙 (bang.obj A)) ≫ coctr A) ⊗ₘ 𝟙 (bang.obj A)) +
      (𝟙 A ⊗ₘ ctr A) ≫ (α_ A (bang.obj A) (bang.obj A)).inv ≫
        ((β_ A (bang.obj A)).hom ⊗ₘ 𝟙 (bang.obj A)) ≫
        (α_ (bang.obj A) A (bang.obj A)).hom ≫
        (𝟙 (bang.obj A) ⊗ₘ ((coder A ⊗ₘ 𝟙 (bang.obj A)) ≫ coctr A))
  /-- DiLL chain rule for deriving followed by promotion. -/
  deriving_prom : ∀ {A B : C} (f : bang.obj A ⟶ B),
    (coder A ⊗ₘ 𝟙 (bang.obj A)) ≫ coctr A ≫ bang.δ.app A ≫ bang.map f =
      (𝟙 A ⊗ₘ ctr A) ≫ (α_ A (bang.obj A) (bang.obj A)).inv ≫
        (((coder A ⊗ₘ 𝟙 (bang.obj A)) ≫ coctr A ≫ f) ⊗ₘ (bang.δ.app A ≫ bang.map f)) ≫
        (coder B ⊗ₘ 𝟙 (bang.obj B)) ≫ coctr B
  /-- Compatibility of deriving on `A ⊞ B` with `biprod.inl`. -/
  deriving_seely_inl : ∀ A B : C,
    (biprod.inl ⊗ₘ (seelyIso A B).hom) ≫
        (coder (A ⊞ B) ⊗ₘ 𝟙 (bang.obj (A ⊞ B))) ≫ coctr (A ⊞ B) =
      (α_ A (bang.obj A) (bang.obj B)).inv ≫
        (((coder A ⊗ₘ 𝟙 (bang.obj A)) ≫ coctr A) ⊗ₘ 𝟙 (bang.obj B)) ≫ (seelyIso A B).hom
  /-- Compatibility of deriving on `A ⊞ B` with `biprod.inr`. -/
  deriving_seely_inr : ∀ A B : C,
    (biprod.inr ⊗ₘ (seelyIso A B).hom) ≫
        (coder (A ⊞ B) ⊗ₘ 𝟙 (bang.obj (A ⊞ B))) ≫ coctr (A ⊞ B) =
      (α_ B (bang.obj A) (bang.obj B)).inv ≫
        ((β_ B (bang.obj A)).hom ⊗ₘ 𝟙 (bang.obj B)) ≫
        (α_ (bang.obj A) B (bang.obj B)).hom ≫
        (𝟙 (bang.obj A) ⊗ₘ ((coder B ⊗ₘ 𝟙 (bang.obj B)) ≫ coctr B)) ≫ (seelyIso A B).hom
  /-- The $\star$-autonomous duality contravariant functor `dual : Cᵒᵖ ⥤ C`. -/
  dual : Cᵒᵖ ⥤ C
  /-- Additivity of `dual` on zero morphisms. -/
  dual_zero : ∀ {A B : C}, dual.map (.op (0 : A ⟶ B)) = 0
  /-- Additivity of `dual` on sums of morphisms. -/
  dual_add : ∀ {A B : C} (f g : A ⟶ B),
    dual.map (.op (f + g)) = dual.map (.op f) + dual.map (.op g)
  /-- Involutive double-duality natural isomorphism `dual.rightOp ⋙ dual ≅ 𝟭 C`. -/
  dualDual : dual.rightOp ⋙ dual ≅ 𝟭 C
  /-- Involutive coherence of `dualDual`: `dual (dualDual_A) = (dualDual_{A⊥})⁻¹`. -/
  dual_dualDual : ∀ A : C,
    dual.map (.op (dualDual.hom.app A)) = (dualDual.inv.app (dual.obj (.op A)))
  /-- The $\star$-autonomous transpose bijection
  `χ : (D ⊗ E ⟶ F) ≃ (D ⟶ (F⊥ ⟶[C] E⊥))`. -/
  chi : ∀ {D E F : C},
    (D ⊗ E ⟶ F) ≃ (D ⟶ (dual.obj (.op F) ⟶[C] dual.obj (.op E)))
  /-- Additivity of `chi` on zero morphisms. -/
  chi_zero : ∀ {D E F : C}, chi (0 : D ⊗ E ⟶ F) = 0
  /-- Additivity of `chi` on sums. -/
  chi_add : ∀ {D E F : C} (f g : D ⊗ E ⟶ F), chi (f + g) = chi f + chi g
  /-- Naturality of `chi` in the parameter `D`. -/
  chi_natural_left : ∀ {D' D E F : C} (u : D' ⟶ D) (f : D ⊗ E ⟶ F),
    chi ((u ⊗ₘ 𝟙 E) ≫ f) = u ≫ chi f
  /-- Naturality of `chi` in the input `E`. -/
  chi_natural_mid : ∀ {D E' E F : C} (u : E' ⟶ E) (f : D ⊗ E ⟶ F),
    chi ((𝟙 D ⊗ₘ u) ≫ f) = chi f ≫ (ihom (dual.obj (.op F))).map (dual.map (.op u))
  /-- Naturality of `chi` in the output `F`. -/
  chi_natural_right : ∀ {D E F F' : C} (f : D ⊗ E ⟶ F) (v : F ⟶ F'),
    chi (f ≫ v) = chi f ≫ (MonoidalClosed.pre (dual.map (.op v))).app (dual.obj (.op E))
  /-- Action of `chi` on the left unitor `λ_ E : 𝟙_ C ⊗ E ⟶ E`. -/
  chi_leftUnitor : ∀ E : C,
    chi (λ_ E).hom = MonoidalClosed.curry (ρ_ (dual.obj (.op E))).hom
  /-- Contravariant composition law for the transpose induced by `chi`. -/
  chi_comp : ∀ {D₁ D₂ E F G : C} (f₁ : D₁ ⊗ E ⟶ F) (f₂ : D₂ ⊗ F ⟶ G),
    (β_ (D₁ ⊗ D₂) (dual.obj (.op G))).hom ≫
        MonoidalClosed.uncurry
          (chi (((β_ D₁ D₂).hom ⊗ₘ 𝟙 E) ≫ (α_ D₂ D₁ E).hom ≫ (𝟙 D₂ ⊗ₘ f₁) ≫ f₂)) =
      (α_ D₁ D₂ (dual.obj (.op G))).hom ≫
        (𝟙 D₁ ⊗ₘ ((β_ D₂ (dual.obj (.op G))).hom ≫ MonoidalClosed.uncurry (chi f₂))) ≫
        (β_ D₁ (dual.obj (.op F))).hom ≫ MonoidalClosed.uncurry (chi f₁)

/-! ### 2. Derived DiLL operations and basic identities -/

section BasicAPI

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
  [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C]

open ClassicalDiLLCategory

/-- Dereliction `d A : !A ⟶ A`. -/
abbrev d (A : C) : (bang (C := C)).obj A ⟶ A := (bang (C := C)).ε.app A

/-- Digging `p A : !A ⟶ !!A`. -/
abbrev p (A : C) : (bang (C := C)).obj A ⟶ (bang (C := C)).obj ((bang (C := C)).obj A) :=
  (bang (C := C)).δ.app A

/-- Promotion `prom f : !A ⟶ !B` of a coKleisli arrow `f : !A ⟶ B`. -/
def prom {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    (bang (C := C)).obj A ⟶ (bang (C := C)).obj B :=
  p A ≫ (bang (C := C)).map f

theorem prom_def {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    prom f = p A ≫ (bang (C := C)).map f := by
  unfold prom; rfl

/-- Deriving transformation `∂_A : A ⊗ !A ⟶ !A := (coder A ⊗ₘ 𝟙 !A) ≫ coctr A`. -/
def derivingTrans (A : C) : A ⊗ (bang (C := C)).obj A ⟶ (bang (C := C)).obj A :=
  (coder A ⊗ₘ 𝟙 ((bang (C := C)).obj A)) ≫ coctr A

theorem derivingTrans_def (A : C) :
    derivingTrans A = (coder A ⊗ₘ 𝟙 ((bang (C := C)).obj A)) ≫ coctr A := by
  unfold derivingTrans; rfl

/-- Differential of `f : !A ⟶ B` in `C`: `∂ f := ∂_A ≫ f : A ⊗ !A ⟶ B`. -/
def partialDeriv {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    A ⊗ (bang (C := C)).obj A ⟶ B :=
  derivingTrans A ≫ f

theorem partialDeriv_def {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    partialDeriv f = derivingTrans A ≫ f := by
  unfold partialDeriv; rfl

/-- Pushforward `f_* : !A ⟶ (A ⟶[C] B) := curry (∂ f)`. -/
def pushforward {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    (bang (C := C)).obj A ⟶ (A ⟶[C] B) :=
  MonoidalClosed.curry (partialDeriv f)

theorem pushforward_def {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    pushforward f = MonoidalClosed.curry (partialDeriv f) := by
  unfold pushforward; rfl

/-- Contravariant action of $\star$-autonomous duality on a morphism `f : A ⟶ B`. -/
def dualMap {A B : C} (f : A ⟶ B) :
    (dual (C := C)).obj (.op B) ⟶ (dual (C := C)).obj (.op A) :=
  (dual (C := C)).map (.op f)

theorem dualMap_def {A B : C} (f : A ⟶ B) :
    dualMap f = (dual (C := C)).map (.op f) := by
  unfold dualMap; rfl

/-- Recovery of a primal arrow `Y ⟶ X` from a dual arrow `X⊥ ⟶ Y⊥` via `dualDual`. -/
def dualHom {X Y : C} (g : (dual (C := C)).obj (.op X) ⟶ (dual (C := C)).obj (.op Y)) :
    Y ⟶ X :=
  ((dualDual (C := C)).inv.app Y) ≫ dualMap g ≫ ((dualDual (C := C)).hom.app X)

theorem dualHom_def {X Y : C}
    (g : (dual (C := C)).obj (.op X) ⟶ (dual (C := C)).obj (.op Y)) :
    dualHom g =
      ((dualDual (C := C)).inv.app Y) ≫ dualMap g ≫ ((dualDual (C := C)).hom.app X) := by
  unfold dualHom; rfl

/-- Uncurried transpose `D ⊗ F⊥ ⟶ E⊥` associated to `f : D ⊗ E ⟶ F` via `chi`. -/
def transpose {D E F : C} (f : D ⊗ E ⟶ F) :
    D ⊗ (dual (C := C)).obj (.op F) ⟶ (dual (C := C)).obj (.op E) :=
  (β_ D ((dual (C := C)).obj (.op F))).hom ≫ MonoidalClosed.uncurry (chi f)

theorem transpose_def {D E F : C} (f : D ⊗ E ⟶ F) :
    transpose f =
      (β_ D ((dual (C := C)).obj (.op F))).hom ≫ MonoidalClosed.uncurry (chi f) := by
  unfold transpose; rfl

/-! #### Additivity of whiskering, currying, and duality -/

@[scoped simp]
theorem whiskerLeft_zero (A : C) {B D : C} : A ◁ (0 : B ⟶ D) = 0 := by
  rw [← id_tensorHom, tensorHom_zero]

@[scoped simp]
theorem zero_whiskerRight {A B : C} (D : C) : (0 : A ⟶ B) ▷ D = 0 := by
  rw [← tensorHom_id, zero_tensorHom]

@[scoped simp]
theorem whiskerLeft_add (A : C) {B D : C} (g g' : B ⟶ D) :
    A ◁ (g + g') = A ◁ g + A ◁ g' := by
  rw [← id_tensorHom, tensorHom_add, id_tensorHom, id_tensorHom]

@[scoped simp]
theorem add_whiskerRight {A B : C} (f f' : A ⟶ B) (D : C) :
    (f + f') ▷ D = f ▷ D + f' ▷ D := by
  rw [← tensorHom_id, add_tensorHom, tensorHom_id, tensorHom_id]

@[scoped simp]
theorem uncurry_zero {A Y X : C} :
    MonoidalClosed.uncurry (0 : Y ⟶ A ⟶[C] X) = 0 := by
  rw [MonoidalClosed.uncurry_eq, whiskerLeft_zero, Limits.zero_comp]

@[scoped simp]
theorem uncurry_add {A Y X : C} (f g : Y ⟶ A ⟶[C] X) :
    MonoidalClosed.uncurry (f + g) =
      MonoidalClosed.uncurry f + MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_eq, whiskerLeft_add, CMonEnriched.add_comp,
    ← MonoidalClosed.uncurry_eq, ← MonoidalClosed.uncurry_eq]

@[scoped simp]
theorem curry_zero {A Y X : C} :
    MonoidalClosed.curry (0 : A ⊗ Y ⟶ X) = 0 := by
  apply MonoidalClosed.uncurry_injective
  simp

@[scoped simp]
theorem curry_add {A Y X : C} (f g : A ⊗ Y ⟶ X) :
    MonoidalClosed.curry (f + g) = MonoidalClosed.curry f + MonoidalClosed.curry g := by
  apply MonoidalClosed.uncurry_injective
  simp

@[simp]
theorem dualMap_id (A : C) : dualMap (𝟙 A) = 𝟙 ((dual (C := C)).obj (.op A)) := by
  simp [dualMap]

@[simp, reassoc]
theorem dualMap_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f := by
  simp [dualMap]

@[simp]
theorem dualMap_zero {A B : C} : dualMap (0 : A ⟶ B) = 0 :=
  dual_zero

@[simp]
theorem dualMap_add {A B : C} (f g : A ⟶ B) :
    dualMap (f + g) = dualMap f + dualMap g :=
  dual_add f g

@[simp]
theorem dualHom_dualMap {A B : C} (f : A ⟶ B) : dualHom (dualMap f) = f := by
  unfold dualHom dualMap
  have hnat := (dualDual (C := C)).hom.naturality f
  dsimp at hnat
  rw [hnat, ← Category.assoc, Iso.inv_hom_id_app]
  exact Category.id_comp f

@[simp]
theorem dualMap_dualHom {X Y : C}
    (g : (dual (C := C)).obj (.op X) ⟶ (dual (C := C)).obj (.op Y)) :
    dualMap (dualHom g) = g := by
  unfold dualHom
  rw [dualMap_comp, dualMap_comp]
  have h1X : dualMap ((dualDual (C := C)).hom.app X) =
      (dualDual (C := C)).inv.app ((dual (C := C)).obj (.op X)) :=
    dual_dualDual X
  have h1Y : dualMap ((dualDual (C := C)).hom.app Y) =
      (dualDual (C := C)).inv.app ((dual (C := C)).obj (.op Y)) :=
    dual_dualDual Y
  have h2 : dualMap ((dualDual (C := C)).inv.app Y) =
      (dualDual (C := C)).hom.app ((dual (C := C)).obj (.op Y)) := by
    apply (cancel_epi ((dualDual (C := C)).inv.app ((dual (C := C)).obj (.op Y)))).1
    rw [← h1Y, ← dualMap_comp, Iso.inv_hom_id_app, dualMap_id, h1Y, Iso.inv_hom_id_app]
    rfl
  rw [h1X, h2]
  have hnat := (dualDual (C := C)).hom.naturality g
  dsimp at hnat
  rw [Category.assoc, show dualMap (dualMap g) ≫ (dualDual (C := C)).hom.app _ =
      (dualDual (C := C)).hom.app _ ≫ g from hnat]
  rw [← Category.assoc, Iso.inv_hom_id_app]
  exact Category.id_comp g

@[simp]
theorem dualHom_id (A : C) :
    dualHom (𝟙 ((dual (C := C)).obj (.op A))) = 𝟙 A := by
  rw [← dualMap_id, dualHom_dualMap]

@[simp, reassoc]
theorem dualHom_comp {X Y Z : C}
    (s : (dual (C := C)).obj (.op X) ⟶ (dual (C := C)).obj (.op Y))
    (g : (dual (C := C)).obj (.op Y) ⟶ (dual (C := C)).obj (.op Z)) :
    dualHom (s ≫ g) = dualHom g ≫ dualHom s := by
  unfold dualHom
  rw [dualMap_comp]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

@[simp]
theorem dualHom_zero {X Y : C} :
    dualHom (0 : (dual (C := C)).obj (.op X) ⟶ (dual (C := C)).obj (.op Y)) = 0 := by
  simp [dualHom]

@[simp]
theorem dualHom_add {X Y : C}
    (f g : (dual (C := C)).obj (.op X) ⟶ (dual (C := C)).obj (.op Y)) :
    dualHom (f + g) = dualHom f + dualHom g := by
  simp [dualHom]

/-! #### Comonad and storage modality identities for `prom` -/

@[simp]
theorem prom_d (A : C) : prom (d A) = 𝟙 ((bang (C := C)).obj A) :=
  (bang (C := C)).right_counit A

@[reassoc (attr := simp)]
theorem prom_comp_d {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    prom f ≫ d B = f := by
  unfold prom d
  rw [Category.assoc, (bang (C := C)).ε.naturality, (bang (C := C)).left_counit_assoc]
  rfl

@[reassoc]
theorem prom_comp_p {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    prom f ≫ p B = p A ≫ (bang (C := C)).map (prom f) := by
  unfold prom p
  rw [Category.assoc, (bang (C := C)).δ.naturality, ← (bang (C := C)).coassoc_assoc]
  dsimp only [Functor.comp_map]
  rw [← Functor.map_comp]

@[reassoc (attr := simp)]
theorem prom_comp_prom {A B D : C}
    (f : (bang (C := C)).obj A ⟶ B) (g : (bang (C := C)).obj B ⟶ D) :
    prom f ≫ prom g = prom (prom f ≫ g) := by
  calc
    prom f ≫ prom g = prom f ≫ p B ≫ (bang (C := C)).map g := rfl
    _ = (prom f ≫ p B) ≫ (bang (C := C)).map g := (Category.assoc _ _ _).symm
    _ = (p A ≫ (bang (C := C)).map (prom f)) ≫ (bang (C := C)).map g := by rw [prom_comp_p]
    _ = p A ≫ (bang (C := C)).map (prom f ≫ g) := by rw [Category.assoc, ← Functor.map_comp]
    _ = prom (prom f ≫ g) := rfl

@[simp]
theorem prom_d_comp {A B : C} (u : A ⟶ B) :
    prom (d A ≫ u) = (bang (C := C)).map u := by
  unfold prom
  rw [Functor.map_comp, (bang (C := C)).right_counit_assoc]

@[reassoc (attr := simp)]
theorem prom_ctr {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    prom f ≫ ctr B = ctr A ≫ (prom f ⊗ₘ prom f) := by
  unfold prom
  rw [Category.assoc, ctr_natural, ← Category.assoc, p_ctr, Category.assoc,
    ← tensorHom_comp_tensorHom]

@[reassoc (attr := simp)]
theorem prom_wkn {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    prom f ≫ wkn B = wkn A := by
  unfold prom
  rw [Category.assoc, wkn_natural, p_wkn]

theorem prom_biprod_lift_eq {X A B : C}
    (f : (bang (C := C)).obj X ⟶ A) (g : (bang (C := C)).obj X ⟶ B) :
    ctr X ≫ (prom f ⊗ₘ prom g) ≫ (seelyIso A B).hom = prom (biprod.lift f g) :=
  prom_biprod_lift f g

theorem prom_zero_obj_eq {X : C} :
    wkn X ≫ (seelyUnit (C := C)).hom = prom (0 : (bang (C := C)).obj X ⟶ (0 : C)) :=
  prom_zero_obj

@[reassoc]
theorem deriving_d_eq (A : C) :
    derivingTrans A ≫ d A = (𝟙 A ⊗ₘ wkn A) ≫ (ρ_ A).hom := by
  simp only [derivingTrans, Category.assoc]
  exact deriving_d A

@[reassoc (attr := simp)]
theorem deriving_wkn_eq (A : C) :
    derivingTrans A ≫ wkn A = 0 := by
  simp only [derivingTrans, Category.assoc]
  exact deriving_wkn A

@[reassoc]
theorem deriving_ctr_eq (A : C) :
    derivingTrans A ≫ ctr A =
      (𝟙 A ⊗ₘ ctr A) ≫ (α_ A ((bang (C := C)).obj A) ((bang (C := C)).obj A)).inv ≫
        (derivingTrans A ⊗ₘ 𝟙 ((bang (C := C)).obj A)) +
      (𝟙 A ⊗ₘ ctr A) ≫ (α_ A ((bang (C := C)).obj A) ((bang (C := C)).obj A)).inv ≫
        ((β_ A ((bang (C := C)).obj A)).hom ⊗ₘ 𝟙 ((bang (C := C)).obj A)) ≫
        (α_ ((bang (C := C)).obj A) A ((bang (C := C)).obj A)).hom ≫
        (𝟙 ((bang (C := C)).obj A) ⊗ₘ derivingTrans A) := by
  simp only [derivingTrans, Category.assoc]
  exact deriving_ctr A

@[reassoc]
theorem deriving_prom_eq {A B : C} (f : (bang (C := C)).obj A ⟶ B) :
    derivingTrans A ≫ prom f =
      (𝟙 A ⊗ₘ ctr A) ≫ (α_ A ((bang (C := C)).obj A) ((bang (C := C)).obj A)).inv ≫
        ((derivingTrans A ≫ f) ⊗ₘ prom f) ≫ derivingTrans B := by
  simp only [derivingTrans, prom, Category.assoc]
  exact deriving_prom f

@[reassoc]
theorem deriving_seely_inl_eq (A B : C) :
    (biprod.inl ⊗ₘ (seelyIso A B).hom) ≫ derivingTrans (A ⊞ B) =
      (α_ A ((bang (C := C)).obj A) ((bang (C := C)).obj B)).inv ≫
        (derivingTrans A ⊗ₘ 𝟙 ((bang (C := C)).obj B)) ≫ (seelyIso A B).hom := by
  simp only [derivingTrans]
  exact deriving_seely_inl A B

@[reassoc]
theorem deriving_seely_inr_eq (A B : C) :
    (biprod.inr ⊗ₘ (seelyIso A B).hom) ≫ derivingTrans (A ⊞ B) =
      (α_ B ((bang (C := C)).obj A) ((bang (C := C)).obj B)).inv ≫
        ((β_ B ((bang (C := C)).obj A)).hom ⊗ₘ 𝟙 ((bang (C := C)).obj B)) ≫
        (α_ ((bang (C := C)).obj A) B ((bang (C := C)).obj B)).hom ≫
        (𝟙 ((bang (C := C)).obj A) ⊗ₘ derivingTrans B) ≫ (seelyIso A B).hom := by
  simp only [derivingTrans]
  exact deriving_seely_inr A B

/-! #### Transpose identities from `chi` -/

@[reassoc]
theorem transpose_natural_left {D' D E F : C} (u : D' ⟶ D) (f : D ⊗ E ⟶ F) :
    transpose ((u ⊗ₘ 𝟙 E) ≫ f) = (u ⊗ₘ 𝟙 ((dual (C := C)).obj (.op F))) ≫ transpose f := by
  unfold transpose
  rw [chi_natural_left, MonoidalClosed.uncurry_natural_left, ← id_tensorHom,
    ← braiding_naturality_assoc]

@[reassoc]
theorem transpose_natural_mid {D E' E F : C} (u : E' ⟶ E) (f : D ⊗ E ⟶ F) :
    transpose ((𝟙 D ⊗ₘ u) ≫ f) = transpose f ≫ dualMap u := by
  unfold transpose dualMap
  rw [chi_natural_mid, MonoidalClosed.uncurry_natural_right, Category.assoc]

@[reassoc]
theorem transpose_natural_right {D E F F' : C} (f : D ⊗ E ⟶ F) (v : F ⟶ F') :
    transpose (f ≫ v) = (𝟙 D ⊗ₘ dualMap v) ≫ transpose f := by
  unfold transpose dualMap
  rw [chi_natural_right, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq]
  rw [whisker_exchange_assoc, ← braiding_naturality_right_assoc]
  simp only [id_tensorHom]

theorem transpose_leftUnitor (E : C) :
    transpose (λ_ E).hom = (λ_ ((dual (C := C)).obj (.op E))).hom := by
  unfold transpose
  rw [chi_leftUnitor, MonoidalClosed.uncurry_curry, braiding_rightUnitor]

theorem transpose_comp {D₁ D₂ E F G : C} (f₁ : D₁ ⊗ E ⟶ F) (f₂ : D₂ ⊗ F ⟶ G) :
    transpose (((β_ D₁ D₂).hom ⊗ₘ 𝟙 E) ≫ (α_ D₂ D₁ E).hom ≫ (𝟙 D₂ ⊗ₘ f₁) ≫ f₂) =
      (α_ D₁ D₂ ((dual (C := C)).obj (.op G))).hom ≫
        (𝟙 D₁ ⊗ₘ transpose f₂) ≫ transpose f₁ :=
  chi_comp f₁ f₂

end BasicAPI

/-! ### 3. The coKleisli category `CoKl C` and its finite Cartesian products -/

section CoKleisliCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
  [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C]

open ClassicalDiLLCategory

/-- The coKleisli category $\mathcal{C}_! := \mathrm{Cokleisli}(!)$ of a classical DiLL
category `C`. -/
abbrev CoKl := Cokleisli (bang (C := C))

variable {C}

theorem coKl_id_of (X : CoKl C) : (𝟙 X : X ⟶ X).of = d X.of := rfl

theorem coKl_comp_of {X Y Z : CoKl C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).of = prom f.of ≫ g.of := by
  unfold prom
  rfl

/-- The binary product cone for `X, Y : CoKl C` given by `X.of ⊞ Y.of`. -/
def coKlBinaryFan (X Y : CoKl C) : BinaryFan X Y :=
  BinaryFan.mk (P := Cokleisli.mk (bang (C := C)) (X.of ⊞ Y.of))
    (Cokleisli.Hom.mk (d (X.of ⊞ Y.of) ≫ biprod.fst))
    (Cokleisli.Hom.mk (d (X.of ⊞ Y.of) ≫ biprod.snd))

/-- `coKlBinaryFan X Y` is a limit cone in `CoKl C`. -/
def coKlBinaryFanIsLimit (X Y : CoKl C) : IsLimit (coKlBinaryFan X Y) :=
  BinaryFan.IsLimit.mk _
    (fun {T} f g => Cokleisli.Hom.mk (biprod.lift f.of g.of))
    (fun {T} f g => by
      apply Cokleisli.hom_ext
      simp [coKlBinaryFan])
    (fun {T} f g => by
      apply Cokleisli.hom_ext
      simp [coKlBinaryFan])
    (fun {T} f g m hm₁ hm₂ => by
      apply Cokleisli.hom_ext
      apply biprod.hom_ext
      · have h1 := (coKl_comp_of m (coKlBinaryFan X Y).fst).symm.trans
          (congrArg Cokleisli.Hom.of hm₁)
        exact ((prom_comp_d_assoc (B := X.of ⊞ Y.of) m.of biprod.fst).symm.trans h1).trans
          (biprod.lift_fst f.of g.of).symm
      · have h2 := (coKl_comp_of m (coKlBinaryFan X Y).snd).symm.trans
          (congrArg Cokleisli.Hom.of hm₂)
        exact ((prom_comp_d_assoc (B := X.of ⊞ Y.of) m.of biprod.snd).symm.trans h2).trans
          (biprod.lift_snd f.of g.of).symm)

/-- `CoKl C` has binary products, given on objects by the biproduct `A ⊞ B`. -/
instance instCoKlHasBinaryProducts : HasBinaryProducts (CoKl C) :=
  @hasBinaryProducts_of_hasLimit_pair (CoKl C) _ (fun {X Y} =>
    HasLimit.mk ⟨coKlBinaryFan X Y, coKlBinaryFanIsLimit X Y⟩)

/-- The terminal object cone in `CoKl C` given by the zero object `0 : C`. -/
def coKlTerminalCone : Cone (Functor.empty.{0} (CoKl C)) :=
  asEmptyCone (Cokleisli.mk (bang (C := C)) (0 : C))

/-- `coKlTerminalCone` is a limit cone (terminal object) in `CoKl C`. -/
def coKlTerminalIsLimit : IsLimit (coKlTerminalCone (C := C)) :=
  IsTerminal.ofUniqueHom
    (fun _ => Cokleisli.Hom.mk (0 : _ ⟶ (0 : C)))
    (fun _ _ => by
      apply Cokleisli.hom_ext
      exact Limits.IsZero.eq_of_tgt (Limits.isZero_zero C) _ _)

/-- `CoKl C` has a terminal object given by `0 : C`. -/
instance instCoKlHasTerminal : HasTerminal (CoKl C) :=
  @hasTerminal_of_unique (CoKl C) _ (Cokleisli.mk (bang (C := C)) (0 : C))
    (fun _ => ⟨Cokleisli.Hom.mk (0 : _ ⟶ (0 : C))⟩)
    (fun _ => ⟨fun _ _ => Cokleisli.hom_ext (Limits.IsZero.eq_of_tgt (Limits.isZero_zero C) _ _)⟩)

/-- `CoKl C` has all finite products. -/
instance instCoKlHasFiniteProducts : HasFiniteProducts (CoKl C) :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- Canonical isomorphism `X ⨯ Y ≅ Cokleisli.mk bang (X.of ⊞ Y.of)` in `CoKl C`. -/
def coKlProdIso (X Y : CoKl C) :
    X ⨯ Y ≅ Cokleisli.mk (bang (C := C)) (X.of ⊞ Y.of) where
  hom := Cokleisli.Hom.mk (biprod.lift (prod.fst : X ⨯ Y ⟶ X).of (prod.snd : X ⨯ Y ⟶ Y).of)
  inv := prod.lift
    (Cokleisli.Hom.mk (d (X.of ⊞ Y.of) ≫ biprod.fst))
    (Cokleisli.Hom.mk (d (X.of ⊞ Y.of) ≫ biprod.snd))
  hom_inv_id := by
    apply prod.hom_ext
    · apply Cokleisli.hom_ext
      simp
    · apply Cokleisli.hom_ext
      simp
  inv_hom_id := by
    apply Cokleisli.hom_ext
    apply biprod.hom_ext
    · simp only [coKl_comp_of, coKl_id_of, Category.assoc]
      let k : Cokleisli.mk (bang (C := C)) (X.of ⊞ Y.of) ⟶ X ⨯ Y :=
        prod.lift (Cokleisli.Hom.mk (d (X.of ⊞ Y.of) ≫ biprod.fst))
          (Cokleisli.Hom.mk (d (X.of ⊞ Y.of) ≫ biprod.snd))
      have h1 : (k ≫ prod.fst).of = d (X.of ⊞ Y.of) ≫ biprod.fst := by
        simp [k]
      calc
        prom k.of ≫ biprod.lift (prod.fst : X ⨯ Y ⟶ X).of (prod.snd : X ⨯ Y ⟶ Y).of ≫ biprod.fst
          = prom k.of ≫ (prod.fst : X ⨯ Y ⟶ X).of := by simp
        _ = (k ≫ prod.fst).of := (coKl_comp_of k prod.fst).symm
        _ = d (X.of ⊞ Y.of) ≫ biprod.fst := h1
    · simp only [coKl_comp_of, coKl_id_of, Category.assoc]
      let k : Cokleisli.mk (bang (C := C)) (X.of ⊞ Y.of) ⟶ X ⨯ Y :=
        prod.lift (Cokleisli.Hom.mk (d (X.of ⊞ Y.of) ≫ biprod.fst))
          (Cokleisli.Hom.mk (d (X.of ⊞ Y.of) ≫ biprod.snd))
      have h2 : (k ≫ prod.snd).of = d (X.of ⊞ Y.of) ≫ biprod.snd := by
        simp [k]
      calc
        prom k.of ≫ biprod.lift (prod.fst : X ⨯ Y ⟶ X).of (prod.snd : X ⨯ Y ⟶ Y).of ≫ biprod.snd
          = prom k.of ≫ (prod.snd : X ⨯ Y ⟶ Y).of := by simp
        _ = (k ≫ prod.snd).of := (coKl_comp_of k prod.snd).symm
        _ = d (X.of ⊞ Y.of) ≫ biprod.snd := h2

@[simp]
theorem coKlProdIso_inv_fst (X Y : CoKl C) :
    (coKlProdIso X Y).inv ≫ (prod.fst : X ⨯ Y ⟶ X) =
      Cokleisli.Hom.mk (d (X.of ⊞ Y.of) ≫ biprod.fst) := by
  simp [coKlProdIso]

@[simp]
theorem coKlProdIso_inv_snd (X Y : CoKl C) :
    (coKlProdIso X Y).inv ≫ (prod.snd : X ⨯ Y ⟶ Y) =
      Cokleisli.Hom.mk (d (X.of ⊞ Y.of) ≫ biprod.snd) := by
  simp [coKlProdIso]

@[simp]
theorem coKlProdIso_hom_fst (X Y : CoKl C) :
    (coKlProdIso X Y).hom ≫ Cokleisli.Hom.mk (d (X.of ⊞ Y.of) ≫ biprod.fst) = prod.fst := by
  rw [← coKlProdIso_inv_fst, Iso.hom_inv_id_assoc]

@[simp]
theorem coKlProdIso_hom_snd (X Y : CoKl C) :
    (coKlProdIso X Y).hom ≫ Cokleisli.Hom.mk (d (X.of ⊞ Y.of) ≫ biprod.snd) = prod.snd := by
  rw [← coKlProdIso_inv_snd, Iso.hom_inv_id_assoc]

end CoKleisliCategory

end Papers.arxiv_2410_22494
