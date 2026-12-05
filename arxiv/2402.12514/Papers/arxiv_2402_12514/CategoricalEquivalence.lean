module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Luis Castiglioni, Rodolfo
   Ertola-Biraben, "Assume-guarantee contract algebras are dp-algebras", arXiv:2402.12514 (v1),
   https://arxiv.org/abs/2402.12514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Order.Category.BoolAlg
public import Papers.arxiv_2402_12514.DPAlgebras

/-!
# Categorical Equivalence Between Boolean Algebras and c3dp-Algebras

This module formalizes Section 4 (`\label{OSM-G}`) of Castiglioni and Ertola-Biraben,
*Assume-guarantee contract algebras are dp-algebras* (`arXiv:2402.12514v1`):

1. **Morphisms, equivalences, and category of c3dp-algebras (`C3DPHom`, `C3DPEquiv`, `C3DPAlg`)**:
   structure-preserving homomorphisms and isomorphisms of `(⊓, ⊔, ¬, D, ⊥, γ, ⊤)`-algebras and the
   bundled category `C3DPAlg`.
2. **The lower-ideal Boolean algebra `A⁻ = {x ∈ A | x ≤ γ}` (`LowerIdeal`)**: for any c3dp-algebra
   `A`, the principal ideal below `γ = C3DPAlgebra.center` is a Boolean algebra with top `γ` and
   complement `xᶜ = ¬x ⊓ γ`, together with `C3DPHom.lowerIdealMap` and `ContractAlgebra.mapHom`.
3. **Representation and categorical equivalence (`BoolAlg ≌ C3DPAlg`)**:
   `c3dpEquivContractAlgebraLowerIdeal` (`A ≃ C(A⁻)`), `exists_contractAlgebra_c3dpEquiv`,
   `c3dpEquiv_contractAlgebra_of_c3dpAlgebra`, `forall_c3dpAlgebra_iff_forall_contractAlgebra`,
    `booleanAlgebraOrderIsoLowerIdealContractAlgebra` (`B ≃o (C(B))⁻`),
   `contractAlgebraC3DPEquivOrthopair` (`C(B) ≃ O(B)`), `contractAlgFunctor`,
   `lowerIdealFunctor`, `boolAlgC3DPAlgUnitIso`, `boolAlgC3DPAlgCounitIso`, and
   `boolAlgEquivC3DPAlg`.

## Main declarations

- `Papers.«arxiv-2402.12514».C3DPHom`, `Papers.«arxiv-2402.12514».C3DPEquiv`,
  `Papers.«arxiv-2402.12514».C3DPAlg`: homomorphisms, isomorphisms, and category of c3dp-algebras.
- `Papers.«arxiv-2402.12514».contractAlgebraC3DPEquivOrthopair`: canonical c3dp-algebra
  isomorphism `C(B) ≃ O(B)` sending `(a, b) ↦ (aᶜ, bᶜ)`.
- `Papers.«arxiv-2402.12514».LowerIdeal`,
  `Papers.«arxiv-2402.12514».LowerIdeal.instBooleanAlgebra`: the Boolean algebra `A⁻` on `{x ≤ γ}`.
- `Papers.«arxiv-2402.12514».lowerIdeal_literal_meet_not_compl`: counterexample to the literal
  printed complement formula `x' := x ∧ γ` on `ContractAlgebra Bool`.
- `Papers.«arxiv-2402.12514».ContractAlgebra.mapHom`,
  `Papers.«arxiv-2402.12514».C3DPHom.lowerIdealMap`: action of `C` and `( )⁻` on morphisms.
- `Papers.«arxiv-2402.12514».c3dpEquivContractAlgebraLowerIdeal`,
  `Papers.«arxiv-2402.12514».exists_contractAlgebra_c3dpEquiv`,
  `Papers.«arxiv-2402.12514».c3dpEquiv_contractAlgebra_of_c3dpAlgebra`,
  `Papers.«arxiv-2402.12514».forall_c3dpAlgebra_iff_forall_contractAlgebra`: `A ≃ C(A⁻)` and
  generation of `C3DP` by contract algebras.
- `Papers.«arxiv-2402.12514».booleanAlgebraOrderIsoLowerIdealContractAlgebra`,
  `Papers.«arxiv-2402.12514».contractAlgFunctor`, `Papers.«arxiv-2402.12514».lowerIdealFunctor`,
  `Papers.«arxiv-2402.12514».boolAlgC3DPAlgUnitIso`,
  `Papers.«arxiv-2402.12514».boolAlgC3DPAlgCounitIso`,
  `Papers.«arxiv-2402.12514».boolAlgEquivC3DPAlg`: `B ≃o (C(B))⁻` and `BoolAlg ≌ C3DPAlg`.

## Source correspondence

- Remark 2.8 (`\label{RO}`, `AGCs_are_dps.tex:270`): `contractAlgebraC3DPEquivOrthopair`.
- Functors `C` and `( )⁻` (`AGCs_are_dps.tex:330-334`): `LowerIdeal`,
  `LowerIdeal.instBooleanAlgebra`, `ContractAlgebra.mapHom`, `C3DPHom.lowerIdealMap`,
  `contractAlgFunctor`, `lowerIdealFunctor`.
- Proposition 4.1 (`\label{iso1}`, `AGCs_are_dps.tex:337-402`):
  `c3dpEquivContractAlgebraLowerIdeal`.
- Corollary 4.2 (`\label{cor1}`, `AGCs_are_dps.tex:404`): `exists_contractAlgebra_c3dpEquiv`.
- Corollary 4.3 (`\label{cor2}`, `AGCs_are_dps.tex:408`):
  `c3dpEquiv_contractAlgebra_of_c3dpAlgebra`, `forall_c3dpAlgebra_iff_forall_contractAlgebra`.
- Proposition 4.4 (`\label{iso2}`, `AGCs_are_dps.tex:412-419`):
  `booleanAlgebraOrderIsoLowerIdealContractAlgebra`.
- Theorem 4.5 (`\label{cateq}`, `AGCs_are_dps.tex:423`): `boolAlgEquivC3DPAlg`.

## Formalization notes

- In `AGCs_are_dps.tex:332` (`arXiv:2402.12514v1`), the complement operation on `A⁻ = {x ≤ γ}` is
  printed as `x' := x ∧ γ`, omitting `¬`. For any `x ∈ A⁻`, `x ∧ γ = x`, which fails `x ∨ x' = γ`
  at `x = 0` whenever `γ ≠ 0` (`lowerIdeal_literal_meet_not_compl` on `ContractAlgebra Bool`). The
  intended formula `x' := ¬x ∧ γ` (`AGCs_are_dps.tex:367, 372, 663`) is formalized in
  `LowerIdeal.instCompl` and `LowerIdeal.instBooleanAlgebra`.
-/

@[expose] public section

namespace Papers.arxiv_2402_12514

open CategoryTheory

universe u v w

/-! ### Homomorphisms, Equivalences, and Category of c3dp-Algebras -/

/-- A homomorphism of c3dp-algebras preserves meet (`⊓`), join (`⊔`), meet-pseudocomplement
(`pcompl`), join-pseudocomplement (`dpcompl`), bottom (`⊥`), the central constant (`center`), and
top (`⊤`). -/
structure C3DPHom (A₁ : Type u) (A₂ : Type v) [C3DPAlgebra A₁] [C3DPAlgebra A₂] where
  /-- The underlying function of a c3dp-algebra homomorphism. -/
  toFun : A₁ → A₂
  /-- Preservation of meet (`⊓`). -/
  map_inf' : ∀ a b : A₁, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Preservation of join (`⊔`). -/
  map_sup' : ∀ a b : A₁, toFun (a ⊔ b) = toFun a ⊔ toFun b
  /-- Preservation of meet-pseudocomplement (`pcompl`). -/
  map_pneg' : ∀ a : A₁,
    toFun (DoubleStoneAlgebra.pcompl a) = DoubleStoneAlgebra.pcompl (toFun a)
  /-- Preservation of join-pseudocomplement (`dpcompl`). -/
  map_dneg' : ∀ a : A₁,
    toFun (DoubleStoneAlgebra.dpcompl a) = DoubleStoneAlgebra.dpcompl (toFun a)
  /-- Preservation of bottom (`⊥`). -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of the central constant (`center`). -/
  map_center' : toFun C3DPAlgebra.center = C3DPAlgebra.center
  /-- Preservation of top (`⊤`). -/
  map_top' : toFun ⊤ = ⊤

namespace C3DPHom

variable {A₁ : Type u} {A₂ : Type v} {A₃ : Type w}
variable [C3DPAlgebra A₁] [C3DPAlgebra A₂] [C3DPAlgebra A₃]

instance instFunLike : FunLike (C3DPHom A₁ A₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : C3DPHom A₁ A₂} (h : ∀ a : A₁, f a = g a) : f = g := DFunLike.ext f g h
@[simp, grind =] theorem toFun_eq_coe (f : C3DPHom A₁ A₂) : f.toFun = f := rfl
@[simp, grind =] theorem map_inf (f : C3DPHom A₁ A₂) (a b : A₁) : f (a ⊓ b) = f a ⊓ f b :=
  f.map_inf' a b
@[simp, grind =] theorem map_sup (f : C3DPHom A₁ A₂) (a b : A₁) : f (a ⊔ b) = f a ⊔ f b :=
  f.map_sup' a b
@[simp, grind =] theorem map_pneg (f : C3DPHom A₁ A₂) (a : A₁) :
    f (DoubleStoneAlgebra.pcompl a) = DoubleStoneAlgebra.pcompl (f a) := f.map_pneg' a
@[simp, grind =] theorem map_dneg (f : C3DPHom A₁ A₂) (a : A₁) :
    f (DoubleStoneAlgebra.dpcompl a) = DoubleStoneAlgebra.dpcompl (f a) := f.map_dneg' a
@[simp, grind =] theorem map_bot (f : C3DPHom A₁ A₂) : f ⊥ = ⊥ := f.map_bot'
@[simp, grind =] theorem map_center (f : C3DPHom A₁ A₂) :
    f C3DPAlgebra.center = C3DPAlgebra.center := f.map_center'
@[simp, grind =] theorem map_top (f : C3DPHom A₁ A₂) : f ⊤ = ⊤ := f.map_top'

/-- Every c3dp-algebra homomorphism is monotone. -/
theorem monotone (f : C3DPHom A₁ A₂) : Monotone f := by
  intro a b hab; rw [← sup_eq_right] at hab ⊢; rw [← f.map_sup, hab]

/-- View a `C3DPHom` as a `BoundedLatticeHom`. -/
def toBoundedLatticeHom (f : C3DPHom A₁ A₂) : BoundedLatticeHom A₁ A₂ :=
  ⟨⟨⟨f, f.map_sup⟩, f.map_inf⟩, f.map_top, f.map_bot⟩

/-- The identity c3dp-algebra homomorphism on `A`. -/
def id (A : Type u) [C3DPAlgebra A] : C3DPHom A A :=
  ⟨_root_.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, rfl⟩

@[simp, grind =] theorem id_apply (a : A₁) : C3DPHom.id A₁ a = a := rfl

/-- Composition of c3dp-algebra homomorphisms. -/
def comp (g : C3DPHom A₂ A₃) (f : C3DPHom A₁ A₂) : C3DPHom A₁ A₃ where
  toFun a := g (f a)
  map_inf' _ _ := by simp
  map_sup' _ _ := by simp
  map_pneg' _ := by simp
  map_dneg' _ := by simp
  map_bot' := by simp
  map_center' := by simp
  map_top' := by simp

@[simp, grind =] theorem comp_apply (g : C3DPHom A₂ A₃) (f : C3DPHom A₁ A₂) (a : A₁) :
    g.comp f a = g (f a) := rfl
@[simp, grind =] theorem id_comp (f : C3DPHom A₁ A₂) : (C3DPHom.id A₂).comp f = f := by ext; rfl
@[simp, grind =] theorem comp_id (f : C3DPHom A₁ A₂) : f.comp (C3DPHom.id A₁) = f := by ext; rfl

end C3DPHom

/-- An isomorphism (equivalence) of c3dp-algebras is a bijection preserving meet (`⊓`), join (`⊔`),
meet-pseudocomplement (`pcompl`), join-pseudocomplement (`dpcompl`), bottom (`⊥`), the central
constant (`center`), and top (`⊤`). -/
structure C3DPEquiv (A₁ : Type u) (A₂ : Type v) [C3DPAlgebra A₁] [C3DPAlgebra A₂]
    extends A₁ ≃ A₂ where
  /-- Preservation of meet (`⊓`). -/
  map_inf' : ∀ a b : A₁, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Preservation of join (`⊔`). -/
  map_sup' : ∀ a b : A₁, toFun (a ⊔ b) = toFun a ⊔ toFun b
  /-- Preservation of meet-pseudocomplement (`pcompl`). -/
  map_pneg' : ∀ a : A₁,
    toFun (DoubleStoneAlgebra.pcompl a) = DoubleStoneAlgebra.pcompl (toFun a)
  /-- Preservation of join-pseudocomplement (`dpcompl`). -/
  map_dneg' : ∀ a : A₁,
    toFun (DoubleStoneAlgebra.dpcompl a) = DoubleStoneAlgebra.dpcompl (toFun a)
  /-- Preservation of bottom (`⊥`). -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of the central constant (`center`). -/
  map_center' : toFun C3DPAlgebra.center = C3DPAlgebra.center
  /-- Preservation of top (`⊤`). -/
  map_top' : toFun ⊤ = ⊤

namespace C3DPEquiv

variable {A₁ : Type u} {A₂ : Type v} {A₃ : Type w}
variable [C3DPAlgebra A₁] [C3DPAlgebra A₂] [C3DPAlgebra A₃]

instance instFunLike : FunLike (C3DPEquiv A₁ A₂) A₁ A₂ where
  coe e := e.toFun
  coe_injective e₁ e₂ h := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

@[ext] theorem ext {e₁ e₂ : C3DPEquiv A₁ A₂} (h : ∀ a : A₁, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
@[simp, grind =] theorem toEquiv_apply (e : C3DPEquiv A₁ A₂) (a : A₁) : e.toEquiv a = e a := rfl
@[grind =] theorem toFun_eq_coe (e : C3DPEquiv A₁ A₂) : e.toFun = e := rfl

/-- Forget the inverse of a `C3DPEquiv` to obtain a `C3DPHom`. -/
def toC3DPHom (e : C3DPEquiv A₁ A₂) : C3DPHom A₁ A₂ :=
  ⟨e, e.map_inf', e.map_sup', e.map_pneg', e.map_dneg', e.map_bot', e.map_center', e.map_top'⟩

@[simp, grind =] theorem coe_toC3DPHom (e : C3DPEquiv A₁ A₂) : ⇑e.toC3DPHom = ⇑e := rfl
@[simp, grind =] theorem toC3DPHom_apply (e : C3DPEquiv A₁ A₂) (a : A₁) : e.toC3DPHom a = e a := rfl
@[simp, grind =] theorem map_inf (e : C3DPEquiv A₁ A₂) (a b : A₁) : e (a ⊓ b) = e a ⊓ e b :=
  e.map_inf' a b
@[simp, grind =] theorem map_sup (e : C3DPEquiv A₁ A₂) (a b : A₁) : e (a ⊔ b) = e a ⊔ e b :=
  e.map_sup' a b
@[simp, grind =] theorem map_pneg (e : C3DPEquiv A₁ A₂) (a : A₁) :
    e (DoubleStoneAlgebra.pcompl a) = DoubleStoneAlgebra.pcompl (e a) := e.map_pneg' a
@[simp, grind =] theorem map_dneg (e : C3DPEquiv A₁ A₂) (a : A₁) :
    e (DoubleStoneAlgebra.dpcompl a) = DoubleStoneAlgebra.dpcompl (e a) := e.map_dneg' a
@[simp, grind =] theorem map_bot (e : C3DPEquiv A₁ A₂) : e ⊥ = ⊥ := e.map_bot'
@[simp, grind =] theorem map_center (e : C3DPEquiv A₁ A₂) :
    e C3DPAlgebra.center = C3DPAlgebra.center := e.map_center'
@[simp, grind =] theorem map_top (e : C3DPEquiv A₁ A₂) : e ⊤ = ⊤ := e.map_top'

theorem injective (e : C3DPEquiv A₁ A₂) : Function.Injective e := e.toEquiv.injective
theorem surjective (e : C3DPEquiv A₁ A₂) : Function.Surjective e := e.toEquiv.surjective

/-- The identity c3dp-algebra equivalence on `A`. -/
@[refl]
def refl (A : Type u) [C3DPAlgebra A] : C3DPEquiv A A :=
  ⟨Equiv.refl A, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, rfl⟩

/-- The inverse of a c3dp-algebra equivalence. -/
@[symm]
def symm (e : C3DPEquiv A₁ A₂) : C3DPEquiv A₂ A₁ where
  toEquiv := e.toEquiv.symm
  map_inf' x y := e.injective <| by
    have hr (z : A₂) : e (e.toEquiv.symm.toFun z) = z := e.toEquiv.right_inv z
    rw [hr, e.map_inf, hr, hr]
  map_sup' x y := e.injective <| by
    have hr (z : A₂) : e (e.toEquiv.symm.toFun z) = z := e.toEquiv.right_inv z
    rw [hr, e.map_sup, hr, hr]
  map_pneg' x := e.injective <| by
    have hr (z : A₂) : e (e.toEquiv.symm.toFun z) = z := e.toEquiv.right_inv z
    rw [hr, e.map_pneg, hr]
  map_dneg' x := e.injective <| by
    have hr (z : A₂) : e (e.toEquiv.symm.toFun z) = z := e.toEquiv.right_inv z
    rw [hr, e.map_dneg, hr]
  map_bot' := e.injective ((e.toEquiv.right_inv ⊥).trans e.map_bot.symm)
  map_center' := e.injective ((e.toEquiv.right_inv C3DPAlgebra.center).trans e.map_center.symm)
  map_top' := e.injective ((e.toEquiv.right_inv ⊤).trans e.map_top.symm)

@[simp, grind =] theorem symm_apply_apply (e : C3DPEquiv A₁ A₂) (a : A₁) : e.symm (e a) = a :=
  e.toEquiv.symm_apply_apply a
@[simp, grind =] theorem apply_symm_apply (e : C3DPEquiv A₁ A₂) (b : A₂) : e (e.symm b) = b :=
  e.toEquiv.apply_symm_apply b

/-- Transitivity of c3dp-algebra equivalences. -/
@[trans]
def trans (e₁₂ : C3DPEquiv A₁ A₂) (e₂₃ : C3DPEquiv A₂ A₃) : C3DPEquiv A₁ A₃ where
  toEquiv := e₁₂.toEquiv.trans e₂₃.toEquiv
  map_inf' _ _ := by simp [Equiv.trans_apply]
  map_sup' _ _ := by simp [Equiv.trans_apply]
  map_pneg' _ := by simp [Equiv.trans_apply]
  map_dneg' _ := by simp [Equiv.trans_apply]
  map_bot' := by simp [Equiv.trans_apply]
  map_center' := by simp [Equiv.trans_apply]
  map_top' := by simp [Equiv.trans_apply]

/-- View a `C3DPEquiv` as an order isomorphism `A₁ ≃o A₂`. -/
def toOrderIso (e : C3DPEquiv A₁ A₂) : A₁ ≃o A₂ where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    change e a ≤ e b ↔ a ≤ b
    rw [← sup_eq_right, ← sup_eq_right, ← e.map_sup]
    exact e.injective.eq_iff

end C3DPEquiv

/-- The bundled category of centred three-valued double p-algebras (`c3dp`-algebras). -/
structure C3DPAlg : Type (u + 1) where
  /-- Construct a bundled `C3DPAlg` from a carrier type and `C3DPAlgebra` instance. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The `C3DPAlgebra` structure on `carrier`. -/
  [str : C3DPAlgebra carrier]

namespace C3DPAlg

instance instCoeSort : CoeSort C3DPAlg.{u} (Type u) := ⟨C3DPAlg.carrier⟩
instance instC3DPAlgebra (X : C3DPAlg.{u}) : C3DPAlgebra X := X.str
@[simp] theorem coe_of (A : Type u) [C3DPAlgebra A] : (C3DPAlg.of A : Type u) = A := rfl

instance instLargeCategory : LargeCategory C3DPAlg.{u} where
  Hom X Y := C3DPHom X Y
  id X := C3DPHom.id X
  comp f g := C3DPHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance instFunLikeHom (X Y : C3DPAlg.{u}) : FunLike (X ⟶ Y) X Y := C3DPHom.instFunLike

@[ext] lemma hom_ext {X Y : C3DPAlg.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  C3DPHom.ext h

/-- Typecheck a `C3DPHom` as a morphism in `C3DPAlg`. -/
abbrev ofHom {X Y : Type u} [C3DPAlgebra X] [C3DPAlgebra Y] (f : C3DPHom X Y) :
    of X ⟶ of Y := f

/-- Construct an isomorphism in `C3DPAlg` from a `C3DPEquiv`. -/
def Iso.mk {X Y : C3DPAlg.{u}} (e : C3DPEquiv X Y) : X ≅ Y where
  hom := e.toC3DPHom
  inv := e.symm.toC3DPHom
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

end C3DPAlg

/-- For any Boolean algebra `B`, the canonical map `(a, b) ↦ (aᶜ, bᶜ)` is an isomorphism of
c3dp-algebras `C(B) ≃ O(B)`. -/
def contractAlgebraC3DPEquivOrthopair (B : Type u) [BooleanAlgebra B] :
    C3DPEquiv (ContractAlgebra B) (Orthopair B) where
  toEquiv := (contractAlgebraOrderIsoOrthopair B).toEquiv
  map_inf' a b := (contractAlgebraOrderIsoOrthopair B).map_inf a b
  map_sup' a b := (contractAlgebraOrderIsoOrthopair B).map_sup a b
  map_pneg' a := contractAlgebraOrderIsoOrthopair_pneg a
  map_dneg' a := contractAlgebraOrderIsoOrthopair_dneg a
  map_bot' := (contractAlgebraOrderIsoOrthopair B).map_bot
  map_center' := contractAlgebraOrderIsoOrthopair_center B
  map_top' := (contractAlgebraOrderIsoOrthopair B).map_top

@[simp, grind =] theorem contractAlgebraC3DPEquivOrthopair_apply
    {B : Type u} [BooleanAlgebra B] (c : ContractAlgebra B) :
    contractAlgebraC3DPEquivOrthopair B c = contractAlgebraOrderIsoOrthopair B c := rfl

@[simp, grind =] theorem contractAlgebraC3DPEquivOrthopair_symm_apply
    {B : Type u} [BooleanAlgebra B] (p : Orthopair B) :
    (contractAlgebraC3DPEquivOrthopair B).symm p = (contractAlgebraOrderIsoOrthopair B).symm p :=
      rfl

/-! ### The Lower-Ideal Boolean Algebra `A⁻ = {x ∈ A | x ≤ γ}` -/

/-- For a c3dp-algebra `A`, the lower ideal `A⁻ = {x ∈ A | x ≤ center}` consists of all elements
below the central constant `γ = C3DPAlgebra.center`. -/
def LowerIdeal (A : Type u) [C3DPAlgebra A] : Type u :=
  {x : A // x ≤ C3DPAlgebra.center}

namespace LowerIdeal

variable {A : Type u} [C3DPAlgebra A]

@[ext] lemma ext {x y : LowerIdeal A} (h : x.1 = y.1) : x = y := Subtype.ext h

instance instPartialOrder : PartialOrder (LowerIdeal A) :=
  inferInstanceAs (PartialOrder {x : A // x ≤ C3DPAlgebra.center})

@[simp, grind =] lemma le_iff (x y : LowerIdeal A) : x ≤ y ↔ x.1 ≤ y.1 := Iff.rfl

instance instMax : Max (LowerIdeal A) where max x y := ⟨x.1 ⊔ y.1, sup_le x.2 y.2⟩
instance instMin : Min (LowerIdeal A) where min x y := ⟨x.1 ⊓ y.1, inf_le_left.trans x.2⟩
instance instBot : Bot (LowerIdeal A) where bot := ⟨⊥, bot_le⟩
instance instTop : Top (LowerIdeal A) where top := ⟨C3DPAlgebra.center, le_rfl⟩

/-- Boolean complement on `A⁻`: `xᶜ = ¬x ⊓ γ`. -/
instance instCompl : Compl (LowerIdeal A) where
  compl x := ⟨DoubleStoneAlgebra.pcompl x.1 ⊓ C3DPAlgebra.center, inf_le_right⟩

instance instDistribLattice : DistribLattice (LowerIdeal A) where
  sup := Max.max
  inf := Min.min
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf _ _ _ := le_sup_inf

instance instBoundedOrder : BoundedOrder (LowerIdeal A) where
  le_top x := x.2
  bot_le _ := bot_le

@[simp, grind =] lemma coe_sup (x y : LowerIdeal A) : (x ⊔ y : LowerIdeal A).1 = x.1 ⊔ y.1 := rfl
@[simp, grind =] lemma coe_inf (x y : LowerIdeal A) : (x ⊓ y : LowerIdeal A).1 = x.1 ⊓ y.1 := rfl
@[simp, grind =] lemma coe_bot : (⊥ : LowerIdeal A).1 = ⊥ := rfl
@[simp, grind =] lemma coe_top : (⊤ : LowerIdeal A).1 = C3DPAlgebra.center := rfl
@[simp, grind =] lemma coe_compl (x : LowerIdeal A) :
    (xᶜ : LowerIdeal A).1 = DoubleStoneAlgebra.pcompl x.1 ⊓ C3DPAlgebra.center := rfl

/-- For any c3dp-algebra `A`, the lower ideal `A⁻ = {x ∈ A | x ≤ γ}` is a Boolean algebra with
bottom `⊥`, top `γ`, and complement `xᶜ = ¬x ⊓ γ`. -/
instance instBooleanAlgebra : BooleanAlgebra (LowerIdeal A) where
  __ := instBoundedOrder
  inf_compl_le_bot x := by
    change x.1 ⊓ (DoubleStoneAlgebra.pcompl x.1 ⊓ C3DPAlgebra.center) ≤ ⊥
    rw [← inf_assoc, DoubleStoneAlgebra.inf_pcompl_eq_bot, bot_inf_eq]
  top_le_sup_compl x := by
    change (C3DPAlgebra.center : A) ≤
      x.1 ⊔ (DoubleStoneAlgebra.pcompl x.1 ⊓ C3DPAlgebra.center)
    rw [sup_inf_left, sup_eq_right.mpr x.2]
    exact le_inf (C3DPAlgebra.center_le_sup_pcompl x.1) le_rfl

end LowerIdeal

/-- Counterexample to the literal formula `x' := x ∧ γ` on `A⁻`: on the three-element c3dp-algebra
`ContractAlgebra Bool`, `x = ⊥ ∈ A⁻` satisfies `x ⊔ (x ⊓ γ) = ⊥ ≠ γ`. -/
theorem lowerIdeal_literal_meet_not_compl :
    (⊥ : LowerIdeal (ContractAlgebra Bool)).1 ⊔
      ((⊥ : LowerIdeal (ContractAlgebra Bool)).1 ⊓ C3DPAlgebra.center) ≠
      (C3DPAlgebra.center : ContractAlgebra Bool) := by
  intro h; have hg := congrArg ContractAlgebra.guarantee h; revert hg; decide

/-! ### Functorial Maps `C(f)` and `g⁻` -/

@[simp, grind =] theorem ContractAlgebra.dp_pneg_eq {B : Type u} [BooleanAlgebra B]
    (c : ContractAlgebra B) : DoubleStoneAlgebra.pcompl c = c.pneg := rfl
@[simp, grind =] theorem ContractAlgebra.dp_dneg_eq {B : Type u} [BooleanAlgebra B]
    (c : ContractAlgebra B) : DoubleStoneAlgebra.dpcompl c = c.dneg := rfl
@[simp, grind =] theorem ContractAlgebra.c3dp_center_eq {B : Type u} [BooleanAlgebra B] :
    (C3DPAlgebra.center : ContractAlgebra B) = ContractAlgebra.center := rfl

/-- A Boolean algebra homomorphism `f : B₁ → B₂` induces a c3dp-algebra homomorphism
`C(f) : C(B₁) → C(B₂)` defined componentwise by `C(f)(a, b) = (f a, f b)`. -/
def ContractAlgebra.mapHom {B₁ : Type u} {B₂ : Type v} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (f : BoundedLatticeHom B₁ B₂) : C3DPHom (ContractAlgebra B₁) (ContractAlgebra B₂) where
  toFun c := ⟨f c.assumption, f c.guarantee, by rw [← map_sup, c.sup_eq_top, map_top]⟩
  map_inf' _ _ := by ext <;> simp
  map_sup' _ _ := by ext <;> simp
  map_pneg' _ := by ext <;> simp
  map_dneg' _ := by ext <;> simp
  map_bot' := by ext <;> simp
  map_center' := by ext <;> simp
  map_top' := by ext <;> simp

@[simp, grind =] theorem ContractAlgebra.mapHom_assumption {B₁ : Type u} {B₂ : Type v}
    [BooleanAlgebra B₁] [BooleanAlgebra B₂] (f : BoundedLatticeHom B₁ B₂) (c : ContractAlgebra B₁) :
    (ContractAlgebra.mapHom f c).assumption = f c.assumption := rfl
@[simp, grind =] theorem ContractAlgebra.mapHom_guarantee {B₁ : Type u} {B₂ : Type v}
    [BooleanAlgebra B₁] [BooleanAlgebra B₂] (f : BoundedLatticeHom B₁ B₂) (c : ContractAlgebra B₁) :
    (ContractAlgebra.mapHom f c).guarantee = f c.guarantee := rfl

/-- A c3dp-algebra homomorphism `g : A₁ → A₂` restricts to a Boolean algebra homomorphism
`g⁻ : A₁⁻ → A₂⁻` between their lower ideals. -/
def C3DPHom.lowerIdealMap {A₁ A₂ : Type u} [C3DPAlgebra A₁] [C3DPAlgebra A₂]
    (g : C3DPHom A₁ A₂) : BoundedLatticeHom (LowerIdeal A₁) (LowerIdeal A₂) where
  toFun x := ⟨g x.1, (g.monotone x.2).trans g.map_center.le⟩
  map_sup' x y := Subtype.ext (g.map_sup x.1 y.1)
  map_inf' x y := Subtype.ext (g.map_inf x.1 y.1)
  map_top' := Subtype.ext g.map_center
  map_bot' := Subtype.ext g.map_bot

@[simp, grind =] theorem C3DPHom.coe_lowerIdealMap_apply {A₁ A₂ : Type u}
    [C3DPAlgebra A₁] [C3DPAlgebra A₂] (g : C3DPHom A₁ A₂) (x : LowerIdeal A₁) :
    (g.lowerIdealMap x).1 = g x.1 := rfl

/-! ### Representation of c3dp-Algebras as Contract Algebras `A ≃ C(A⁻)` -/

section Representation

variable (A : Type u) [C3DPAlgebra A]

open DoubleStoneAlgebra ThreeValuedDPAlgebra C3DPAlgebra

/-- Forward map `φ : A → C(A⁻)` defined by `φ(a) = (Da ⊓ γ, a ⊓ γ)`. -/
def toContractAlgebraLowerIdeal (a : A) : ContractAlgebra (LowerIdeal A) where
  assumption := ⟨dpcompl a ⊓ center, inf_le_right⟩
  guarantee := ⟨a ⊓ center, inf_le_right⟩
  sup_eq_top := Subtype.ext <| by
    change (dpcompl a ⊓ center) ⊔ (a ⊓ center) = center
    rw [← inf_sup_right, dpcompl_sup_eq_top, top_inf_eq]

/-- Inverse map `φ⁻¹ : C(A⁻) → A` defined by `φ⁻¹(a, b) = ¬a ⊔ b`. -/
def ofContractAlgebraLowerIdeal (c : ContractAlgebra (LowerIdeal A)) : A :=
  pcompl c.assumption.1 ⊔ c.guarantee.1

/-- Injectivity step of the representation `φ(a) = (Da ⊓ γ, a ⊓ γ)`: if `Da ⊓ γ = Db ⊓ γ` and
`a ⊓ γ = b ⊓ γ`, then `¬Da = ¬Db` and `¬a = ¬b`, hence `Da = Db`, and by Maltsev--Varlet
regularity `a = b`. -/
theorem eq_of_toContractAlgebraLowerIdeal_eq {a b : A}
    (h : toContractAlgebraLowerIdeal A a = toContractAlgebraLowerIdeal A b) : a = b := by
  have h1 : dpcompl a ⊓ center = dpcompl b ⊓ center := congrArg (fun c ↦ c.assumption.1) h
  have h2 : a ⊓ center = b ⊓ center := congrArg (fun c ↦ c.guarantee.1) h
  have hp_dpcompl : pcompl (dpcompl a) = pcompl (dpcompl b) := by
    rw [← pcompl_inf_center (dpcompl a), h1, pcompl_inf_center]
  have hp : pcompl a = pcompl b := by rw [← pcompl_inf_center a, h2, pcompl_inf_center]
  have hd : dpcompl a = dpcompl b := by
    rw [← dpcompl_dpcompl_dpcompl a, ← pneg_dneg a, hp_dpcompl, pneg_dneg,
      dpcompl_dpcompl_dpcompl]
  exact RegularDoubleStoneAlgebra.pcompl_eq_and_dpcompl_eq_imp_eq hp hd

/-- Surjectivity step of the representation `φ(a) = (Da ⊓ γ, a ⊓ γ)`: for every `(a, b) ∈ C(A⁻)`,
`φ(¬a ⊔ b) = (a, b)`. -/
theorem toContractAlgebraLowerIdeal_ofContractAlgebraLowerIdeal
    (c : ContractAlgebra (LowerIdeal A)) :
    toContractAlgebraLowerIdeal A (ofContractAlgebraLowerIdeal A c) = c := by
  have hab : c.assumption.1 ⊔ c.guarantee.1 = center := congrArg Subtype.val c.sup_eq_top
  have hDb : dpcompl c.guarantee.1 = ⊤ := dpcompl_eq_top_of_le_center c.guarantee.2
  have ha_inf : c.assumption.1 ⊓ center = c.assumption.1 := inf_eq_left.mpr c.assumption.2
  have hb_inf : c.guarantee.1 ⊓ center = c.guarantee.1 := inf_eq_left.mpr c.guarantee.2
  ext
  · change dpcompl (pcompl c.assumption.1 ⊔ c.guarantee.1) ⊓ center = c.assumption.1
    rw [dpcompl_sup, hDb, inf_top_eq, dneg_pneg, pcompl_pcompl_inf_center, ha_inf]
  · change (pcompl c.assumption.1 ⊔ c.guarantee.1) ⊓ center = c.guarantee.1
    have hle : pcompl c.assumption.1 ⊓ (c.assumption.1 ⊔ c.guarantee.1) ≤ c.guarantee.1 := by
      rw [inf_sup_left, pcompl_inf_eq_bot, bot_sup_eq]; exact inf_le_right
    calc
      (pcompl c.assumption.1 ⊔ c.guarantee.1) ⊓ center
        = (pcompl c.assumption.1 ⊓ center) ⊔ (c.guarantee.1 ⊓ center) := inf_sup_right _ _ _
      _ = (pcompl c.assumption.1 ⊓ (c.assumption.1 ⊔ c.guarantee.1)) ⊔ c.guarantee.1 := by
        rw [hab, hb_inf]
      _ = c.guarantee.1 := sup_eq_right.mpr hle

/-- Every c3dp-algebra `A` is isomorphic to the contract algebra `C(A⁻)` over its lower-ideal
Boolean algebra `A⁻ = {x ∈ A | x ≤ γ}` via `φ(a) = (Da ⊓ γ, a ⊓ γ)` with inverse
`(a, b) ↦ ¬a ⊔ b`. -/
def c3dpEquivContractAlgebraLowerIdeal :
    C3DPEquiv A (ContractAlgebra (LowerIdeal A)) where
  toFun := toContractAlgebraLowerIdeal A
  invFun := ofContractAlgebraLowerIdeal A
  left_inv a :=
    eq_of_toContractAlgebraLowerIdeal_eq A
      (toContractAlgebraLowerIdeal_ofContractAlgebraLowerIdeal A
        (toContractAlgebraLowerIdeal A a))
  right_inv := toContractAlgebraLowerIdeal_ofContractAlgebraLowerIdeal A
  map_inf' a b := ContractAlgebra.ext
    (Subtype.ext <| by
      change dpcompl (a ⊓ b) ⊓ center = (dpcompl a ⊓ center) ⊔ (dpcompl b ⊓ center)
      rw [dpcompl_inf, inf_sup_right])
    (Subtype.ext <| by change (a ⊓ b) ⊓ center = (a ⊓ center) ⊓ (b ⊓ center); ac_rfl)
  map_sup' a b := ContractAlgebra.ext
    (Subtype.ext <| by
      change dpcompl (a ⊔ b) ⊓ center = (dpcompl a ⊓ center) ⊓ (dpcompl b ⊓ center)
      rw [dpcompl_sup]; ac_rfl)
    (Subtype.ext <| by change (a ⊔ b) ⊓ center = (a ⊓ center) ⊔ (b ⊓ center); rw [inf_sup_right])
  map_pneg' a := ContractAlgebra.ext
    (Subtype.ext <| by change dpcompl (pcompl a) ⊓ center = a ⊓ center; rw [dneg_pneg,
      pcompl_pcompl_inf_center])
    (Subtype.ext <| by
      change pcompl a ⊓ center = pcompl (a ⊓ center) ⊓ center; rw [pcompl_inf_center])
  map_dneg' a := ContractAlgebra.ext
    (Subtype.ext <| by
      change dpcompl (dpcompl a) ⊓ center = pcompl (dpcompl a ⊓ center) ⊓ center
      rw [pcompl_inf_center, pneg_dneg])
    rfl
  map_bot' := ContractAlgebra.ext
    (Subtype.ext <| by change dpcompl (⊥ : A) ⊓ center = center; rw [dpcompl_bot, top_inf_eq])
    (Subtype.ext <| by change (⊥ : A) ⊓ center = ⊥; rw [bot_inf_eq])
  map_center' := ContractAlgebra.ext
    (Subtype.ext <| by
      change dpcompl (center : A) ⊓ center = center; rw [dpcompl_center, top_inf_eq])
    (Subtype.ext <| by change (center : A) ⊓ center = center; rw [inf_idem])
  map_top' := ContractAlgebra.ext
    (Subtype.ext <| by change dpcompl (⊤ : A) ⊓ center = ⊥; rw [dpcompl_top, bot_inf_eq])
    (Subtype.ext <| by change (⊤ : A) ⊓ center = center; rw [top_inf_eq])

@[simp, grind =] theorem c3dpEquivContractAlgebraLowerIdeal_assumption_coe (a : A) :
    ((c3dpEquivContractAlgebraLowerIdeal A a).assumption : LowerIdeal A).1 =
      dpcompl a ⊓ center := rfl
@[simp, grind =] theorem c3dpEquivContractAlgebraLowerIdeal_guarantee_coe (a : A) :
    ((c3dpEquivContractAlgebraLowerIdeal A a).guarantee : LowerIdeal A).1 = a ⊓ center := rfl
@[simp, grind =] theorem c3dpEquivContractAlgebraLowerIdeal_symm_apply
    (c : ContractAlgebra (LowerIdeal A)) :
    (c3dpEquivContractAlgebraLowerIdeal A).symm c = pcompl c.assumption.1 ⊔ c.guarantee.1 := rfl

/-- Every c3dp-algebra is isomorphic to a contract algebra over some Boolean algebra. -/
theorem exists_contractAlgebra_c3dpEquiv :
    ∃ (B : Type u) (_ : BooleanAlgebra B), Nonempty (C3DPEquiv A (ContractAlgebra B)) :=
  ⟨LowerIdeal A, inferInstance, ⟨c3dpEquivContractAlgebraLowerIdeal A⟩⟩

/-- Canonical nonempty witness that any c3dp-algebra `A` is isomorphic to `C(A⁻)`. -/
theorem c3dpEquiv_contractAlgebra_of_c3dpAlgebra :
    Nonempty (C3DPEquiv A (ContractAlgebra (LowerIdeal A))) :=
  ⟨c3dpEquivContractAlgebraLowerIdeal A⟩

end Representation

/-- The variety of c3dp-algebras is generated by the class of contract algebras: any
isomorphism-invariant property of c3dp-algebras holds for all c3dp-algebras if and only if it
holds for all contract algebras `ContractAlgebra B`. -/
theorem forall_c3dpAlgebra_iff_forall_contractAlgebra
    (P : ∀ (A : Type u) [C3DPAlgebra A], Prop)
    (hIso : ∀ {A₁ A₂ : Type u} [C3DPAlgebra A₁] [C3DPAlgebra A₂],
      C3DPEquiv A₁ A₂ → (P A₁ ↔ P A₂)) :
    (∀ (A : Type u) [C3DPAlgebra A], P A) ↔
      (∀ (B : Type u) [BooleanAlgebra B], P (ContractAlgebra B)) :=
  ⟨fun h B _ ↦ h (ContractAlgebra B),
    fun h A _ ↦ (hIso (c3dpEquivContractAlgebraLowerIdeal A)).mpr (h (LowerIdeal A))⟩

/-! ### Representation of Boolean Algebras as Lower Ideals `B ≃o (C(B))⁻` -/

/-- For any Boolean algebra `B`, the map `ψ(x) = (⊤, x)` is an order (and Boolean algebra)
isomorphism `B ≃o (C(B))⁻` with inverse `(a, b) ↦ b`. -/
def booleanAlgebraOrderIsoLowerIdealContractAlgebra (B : Type u) [BooleanAlgebra B] :
    B ≃o LowerIdeal (ContractAlgebra B) where
  toFun x := ⟨⟨⊤, x, top_sup_eq x⟩, ⟨le_rfl, le_top⟩⟩
  invFun c := c.1.guarantee
  left_inv _ := rfl
  right_inv c := Subtype.ext (ContractAlgebra.ext (top_unique c.2.1).symm rfl)
  map_rel_iff' {x y} := by change (⊤ ≤ (⊤ : B) ∧ x ≤ y) ↔ x ≤ y; simp

@[simp, grind =] theorem booleanAlgebraOrderIsoLowerIdealContractAlgebra_apply_assumption
    {B : Type u} [BooleanAlgebra B] (x : B) :
    (booleanAlgebraOrderIsoLowerIdealContractAlgebra B x).1.assumption = ⊤ := rfl
@[simp, grind =] theorem booleanAlgebraOrderIsoLowerIdealContractAlgebra_apply_guarantee
    {B : Type u} [BooleanAlgebra B] (x : B) :
    (booleanAlgebraOrderIsoLowerIdealContractAlgebra B x).1.guarantee = x := rfl
@[simp, grind =] theorem booleanAlgebraOrderIsoLowerIdealContractAlgebra_symm_apply
    {B : Type u} [BooleanAlgebra B] (c : LowerIdeal (ContractAlgebra B)) :
    (booleanAlgebraOrderIsoLowerIdealContractAlgebra B).symm c = c.1.guarantee := rfl
theorem booleanAlgebraOrderIsoLowerIdealContractAlgebra_map_compl
    {B : Type u} [BooleanAlgebra B] (x : B) :
    booleanAlgebraOrderIsoLowerIdealContractAlgebra B xᶜ =
      (booleanAlgebraOrderIsoLowerIdealContractAlgebra B x)ᶜ := by
  ext <;> simp [booleanAlgebraOrderIsoLowerIdealContractAlgebra]
theorem booleanAlgebraOrderIsoLowerIdealContractAlgebra_map_sup
    {B : Type u} [BooleanAlgebra B] (x y : B) :
    booleanAlgebraOrderIsoLowerIdealContractAlgebra B (x ⊔ y) =
      booleanAlgebraOrderIsoLowerIdealContractAlgebra B x ⊔
        booleanAlgebraOrderIsoLowerIdealContractAlgebra B y :=
  OrderIso.map_sup (booleanAlgebraOrderIsoLowerIdealContractAlgebra B) x y
theorem booleanAlgebraOrderIsoLowerIdealContractAlgebra_map_inf
    {B : Type u} [BooleanAlgebra B] (x y : B) :
    booleanAlgebraOrderIsoLowerIdealContractAlgebra B (x ⊓ y) =
      booleanAlgebraOrderIsoLowerIdealContractAlgebra B x ⊓
        booleanAlgebraOrderIsoLowerIdealContractAlgebra B y :=
  OrderIso.map_inf (booleanAlgebraOrderIsoLowerIdealContractAlgebra B) x y
theorem booleanAlgebraOrderIsoLowerIdealContractAlgebra_map_bot
    (B : Type u) [BooleanAlgebra B] :
    booleanAlgebraOrderIsoLowerIdealContractAlgebra B ⊥ = ⊥ :=
  OrderIso.map_bot (booleanAlgebraOrderIsoLowerIdealContractAlgebra B)
theorem booleanAlgebraOrderIsoLowerIdealContractAlgebra_map_top
    (B : Type u) [BooleanAlgebra B] :
    booleanAlgebraOrderIsoLowerIdealContractAlgebra B ⊤ = ⊤ :=
  OrderIso.map_top (booleanAlgebraOrderIsoLowerIdealContractAlgebra B)

/-! ### Functors `C` and `( )⁻` and Categorical Equivalence `BoolAlg ≌ C3DPAlg` -/

/-- The contract algebra functor `C : BoolAlg ⥤ C3DPAlg` sending a Boolean algebra `B` to `C(B)`
and a morphism `f : B₁ ⟶ B₂` to `C(f)(a, b) = (f a, f b)`. -/
def contractAlgFunctor : BoolAlg.{u} ⥤ C3DPAlg.{u} where
  obj B := C3DPAlg.of (ContractAlgebra B)
  map f := C3DPAlg.ofHom (ContractAlgebra.mapHom f.hom)
  map_id _ := by ext _ <;> rfl
  map_comp _ _ := by ext _ <;> rfl

/-- The lower-ideal functor `( )⁻ : C3DPAlg ⥤ BoolAlg` sending a c3dp-algebra `A` to
`A⁻ = {x ∈ A | x ≤ γ}` and a morphism `g : A₁ ⟶ A₂` to its restriction `g⁻`. -/
def lowerIdealFunctor : C3DPAlg.{u} ⥤ BoolAlg.{u} where
  obj A := BoolAlg.of (LowerIdeal A)
  map g := BoolAlg.ofHom g.lowerIdealMap
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

/-- The unit natural isomorphism `𝟭 BoolAlg ≅ C ⋙ ( )⁻` with components `ψ_B : B ≃o (C(B))⁻`. -/
def boolAlgC3DPAlgUnitIso : 𝟭 BoolAlg.{u} ≅ contractAlgFunctor ⋙ lowerIdealFunctor :=
  NatIso.ofComponents
    (fun B ↦ BoolAlg.Iso.mk (booleanAlgebraOrderIsoLowerIdealContractAlgebra B))
    (fun f ↦ by
      ext x
      exact Subtype.ext (ContractAlgebra.ext (map_top f.hom).symm rfl))

/-- The counit natural isomorphism `( )⁻ ⋙ C ≅ 𝟭 C3DPAlg` with components
`φ_A⁻¹ : C(A⁻) ≃ A` given by `(a, b) ↦ ¬a ⊔ b`. -/
def boolAlgC3DPAlgCounitIso : lowerIdealFunctor ⋙ contractAlgFunctor ≅ 𝟭 C3DPAlg.{u} :=
  NatIso.ofComponents
    (fun A ↦ C3DPAlg.Iso.mk (c3dpEquivContractAlgebraLowerIdeal A).symm)
    (fun g ↦ by
      ext c
      change DoubleStoneAlgebra.pcompl (g c.assumption.1) ⊔ g c.guarantee.1 =
        g (DoubleStoneAlgebra.pcompl c.assumption.1 ⊔ c.guarantee.1)
      rw [g.map_sup, g.map_pneg])

/-- The category of Boolean algebras `BoolAlg` and the category of centred three-valued double
p-algebras `C3DPAlg` are equivalent via the functors `C` and `( )⁻`. -/
def boolAlgEquivC3DPAlg : BoolAlg.{u} ≌ C3DPAlg.{u} :=
  CategoryTheory.Equivalence.mk
    contractAlgFunctor
    lowerIdealFunctor
    boolAlgC3DPAlgUnitIso
    boolAlgC3DPAlgCounitIso

end Papers.arxiv_2402_12514
