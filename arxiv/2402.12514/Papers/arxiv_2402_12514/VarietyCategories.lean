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

public import Mathlib.Order.PrimeIdeal
public import Papers.arxiv_2402_12514.TermEquivalence

/-!
# Categorical Equivalences Across `B3SM`, `C3DP`, `C3Ł`, `C3MV`, and `BoolAlg`

This module formalizes Section 3 (`AGCs_are_dps.tex:317`), Remark 4.6, Section 5.1 (Theorem 5.6,
`\label{threesugihara}`), and Section 5.5 (Corollary 5.11) of Castiglioni and Ertola-Biraben,
*Assume-guarantee contract algebras are dp-algebras* (`arXiv:2402.12514v1`):

1. **Representation of `B3SM` and generation by the three-element chain `S₃`**: morphisms and
   equivalences of bounded three-valued Sugihara monoids (`B3SMHom`, `B3SMEquiv`), the isomorphism
   `b3smEquivContractAlgebraLowerIdeal` between any bounded three-valued Sugihara monoid `A` and
   `C(A⁻)`, equational generation by contract algebras (`forall_b3sm_iff_forall_contractAlgebra`),
   the three-element Sugihara chain `SugiharaThreeChain := ContractAlgebra Bool` with its
   `LinearOrder` instance, the subdirect power embedding `b3smEmbedPowerSugiharaThreeChain` of any
   bounded three-valued Sugihara monoid into a power of `SugiharaThreeChain`, Theorem 5.6
   (`forall_b3sm_iff_sugiharaThreeChain`), and Section 3 generation of the variety `C3DP` by `S₃`
   (`forall_c3dp_iff_sugiharaThreeChain`).
2. **Categorical equivalences**: categories `B3SMAlg`, `C3LAlg`, and `C3MVAlg`, equivalences of
   homomorphism types across the term translations of Section 5.4, and the categorical
   equivalences `C3DPAlg ≌ B3SMAlg`, `C3DPAlg ≌ C3LAlg`, `C3DPAlg ≌ C3MVAlg`, `B3SMAlg ≌ BoolAlg`,
   `C3LAlg ≌ BoolAlg`, and `C3MVAlg ≌ BoolAlg`.

## Main declarations

- `Papers.«arxiv-2402.12514».B3SMHom`, `Papers.«arxiv-2402.12514».B3SMEquiv`,
  `Papers.«arxiv-2402.12514».b3smEquivContractAlgebraLowerIdeal`,
  `Papers.«arxiv-2402.12514».exists_contractAlgebra_b3smEquiv`,
  `Papers.«arxiv-2402.12514».forall_b3sm_iff_forall_contractAlgebra`: representation of bounded
  three-valued Sugihara monoids as contract algebras.
- `Papers.«arxiv-2402.12514».SugiharaThreeChain`,
  `Papers.«arxiv-2402.12514».instLinearOrderSugiharaThreeChain`,
  `Papers.«arxiv-2402.12514».card_sugiharaThreeChain`,
  `Papers.«arxiv-2402.12514».b3smEmbedPowerSugiharaThreeChain`,
  `Papers.«arxiv-2402.12514».b3smEmbedPowerSugiharaThreeChain_injective`,
  `Papers.«arxiv-2402.12514».exists_injective_b3smHom_power_sugiharaThreeChain`,
  `Papers.«arxiv-2402.12514».forall_b3sm_iff_sugiharaThreeChain`,
  `Papers.«arxiv-2402.12514».forall_c3dp_iff_sugiharaThreeChain`: the three-element chain `S₃`,
  Theorem 5.6 proving that `S₃` generates `B3SM`, and Section 3 generation of `C3DP` by `S₃`.
- `Papers.«arxiv-2402.12514».C3LHom`, `Papers.«arxiv-2402.12514».C3MVHom`,
  `Papers.«arxiv-2402.12514».B3SMAlg`, `Papers.«arxiv-2402.12514».C3LAlg`,
  `Papers.«arxiv-2402.12514».C3MVAlg`: homomorphisms and bundled categories for `B3SM`, `C3Ł`, and
  `C3MV`.
- `Papers.«arxiv-2402.12514».c3dpAlgEquivB3SMAlg`,
  `Papers.«arxiv-2402.12514».c3dpAlgEquivC3LAlg`,
  `Papers.«arxiv-2402.12514».c3dpAlgEquivC3MVAlg`,
  `Papers.«arxiv-2402.12514».b3smAlgEquivBoolAlg`,
  `Papers.«arxiv-2402.12514».c3lAlgEquivBoolAlg`,
  `Papers.«arxiv-2402.12514».c3mvAlgEquivBoolAlg`: categorical equivalences among `B3SM`, `C3DP`,
  `C3Ł`, `C3MV`, and `BA`.

## Source correspondence

- Section 3 (`AGCs_are_dps.tex:317`): `forall_c3dp_iff_sugiharaThreeChain`.
- Remark 4.6 (`AGCs_are_dps.tex:427-433`): `B3SMHom`, `B3SMEquiv`, `c3dpEquivEquivB3SMEquiv`,
  `b3smEquivContractAlgebraLowerIdeal`, `exists_contractAlgebra_b3smEquiv`,
  `forall_b3sm_iff_forall_contractAlgebra`.
- Theorem 5.6 (`\label{threesugihara}`, `AGCs_are_dps.tex:537-542`): `SugiharaThreeChain`,
  `card_sugiharaThreeChain`, `forall_b3sm_iff_sugiharaThreeChain`.
- Corollary 5.11 (`AGCs_are_dps.tex:646-648`): `c3dpAlgEquivB3SMAlg`, `c3dpAlgEquivC3LAlg`,
  `c3dpAlgEquivC3MVAlg`, `b3smAlgEquivBoolAlg`, `c3lAlgEquivBoolAlg`, `c3mvAlgEquivBoolAlg`.
-/

@[expose] public section

namespace Papers.arxiv_2402_12514

open CategoryTheory

universe u v w

/-! ### Remark 4.6 and Section 5.1: `B3SM` Morphisms, Representation, and `S₃` -/

/-- A homomorphism of bounded three-valued Sugihara monoids preserves meet (`⊓`), join (`⊔`),
multiplication (`*`), the involution (`sInv`), bottom (`⊥`), the multiplicative identity (`1`), and
top (`⊤`). -/
structure B3SMHom (A₁ : Type u) (A₂ : Type v)
    [BoundedThreeValuedSugiharaMonoid A₁] [BoundedThreeValuedSugiharaMonoid A₂] where
  /-- The underlying function of a bounded three-valued Sugihara monoid homomorphism. -/
  toFun : A₁ → A₂
  /-- Preservation of meet (`⊓`). -/
  map_inf' : ∀ a b : A₁, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Preservation of join (`⊔`). -/
  map_sup' : ∀ a b : A₁, toFun (a ⊔ b) = toFun a ⊔ toFun b
  /-- Preservation of multiplication (`*`). -/
  map_mul' : ∀ a b : A₁, toFun (a * b) = toFun a * toFun b
  /-- Preservation of De Morgan involution (`sInv`). -/
  map_sInv' : ∀ a : A₁, toFun (OddSugiharaMonoid.sInv a) = OddSugiharaMonoid.sInv (toFun a)
  /-- Preservation of bottom (`⊥`). -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of the multiplicative identity (`1`). -/
  map_one' : toFun 1 = 1
  /-- Preservation of top (`⊤`). -/
  map_top' : toFun ⊤ = ⊤

namespace B3SMHom

variable {A₁ : Type u} {A₂ : Type v} {A₃ : Type w}
variable [BoundedThreeValuedSugiharaMonoid A₁] [BoundedThreeValuedSugiharaMonoid A₂]
  [BoundedThreeValuedSugiharaMonoid A₃]

instance instFunLike : FunLike (B3SMHom A₁ A₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : B3SMHom A₁ A₂} (h : ∀ a : A₁, f a = g a) : f = g := DFunLike.ext f g h
@[simp, grind =] theorem toFun_eq_coe (f : B3SMHom A₁ A₂) : f.toFun = f := rfl
@[simp, grind =] theorem map_inf (f : B3SMHom A₁ A₂) (a b : A₁) : f (a ⊓ b) = f a ⊓ f b :=
  f.map_inf' a b
@[simp, grind =] theorem map_sup (f : B3SMHom A₁ A₂) (a b : A₁) : f (a ⊔ b) = f a ⊔ f b :=
  f.map_sup' a b
@[simp, grind =] theorem map_mul (f : B3SMHom A₁ A₂) (a b : A₁) : f (a * b) = f a * f b :=
  f.map_mul' a b
@[simp, grind =] theorem map_sInv (f : B3SMHom A₁ A₂) (a : A₁) :
    f (OddSugiharaMonoid.sInv a) = OddSugiharaMonoid.sInv (f a) := f.map_sInv' a
@[simp, grind =] theorem map_bot (f : B3SMHom A₁ A₂) : f ⊥ = ⊥ := f.map_bot'
@[simp, grind =] theorem map_one (f : B3SMHom A₁ A₂) : f 1 = 1 := f.map_one'
@[simp, grind =] theorem map_top (f : B3SMHom A₁ A₂) : f ⊤ = ⊤ := f.map_top'

/-- The identity homomorphism of a bounded three-valued Sugihara monoid. -/
def id (A : Type u) [BoundedThreeValuedSugiharaMonoid A] : B3SMHom A A :=
  ⟨_root_.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, rfl⟩

/-- Composition of bounded three-valued Sugihara monoid homomorphisms. -/
def comp (g : B3SMHom A₂ A₃) (f : B3SMHom A₁ A₂) : B3SMHom A₁ A₃ :=
  ⟨fun a ↦ g (f a), by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

end B3SMHom

/-- An isomorphism (equivalence) of bounded three-valued Sugihara monoids. -/
structure B3SMEquiv (A₁ : Type u) (A₂ : Type v)
    [BoundedThreeValuedSugiharaMonoid A₁] [BoundedThreeValuedSugiharaMonoid A₂]
    extends A₁ ≃ A₂ where
  /-- Preservation of meet (`⊓`). -/
  map_inf' : ∀ a b : A₁, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Preservation of join (`⊔`). -/
  map_sup' : ∀ a b : A₁, toFun (a ⊔ b) = toFun a ⊔ toFun b
  /-- Preservation of multiplication (`*`). -/
  map_mul' : ∀ a b : A₁, toFun (a * b) = toFun a * toFun b
  /-- Preservation of De Morgan involution (`sInv`). -/
  map_sInv' : ∀ a : A₁, toFun (OddSugiharaMonoid.sInv a) = OddSugiharaMonoid.sInv (toFun a)
  /-- Preservation of bottom (`⊥`). -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of the multiplicative identity (`1`). -/
  map_one' : toFun 1 = 1
  /-- Preservation of top (`⊤`). -/
  map_top' : toFun ⊤ = ⊤

namespace B3SMEquiv

variable {A₁ : Type u} {A₂ : Type v} {A₃ : Type w}
variable [BoundedThreeValuedSugiharaMonoid A₁] [BoundedThreeValuedSugiharaMonoid A₂]
  [BoundedThreeValuedSugiharaMonoid A₃]

instance instFunLike : FunLike (B3SMEquiv A₁ A₂) A₁ A₂ where
  coe e := e.toFun
  coe_injective e₁ e₂ h := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

@[ext] theorem ext {e₁ e₂ : B3SMEquiv A₁ A₂} (h : ∀ a : A₁, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
@[simp, grind =] theorem toEquiv_apply (e : B3SMEquiv A₁ A₂) (a : A₁) : e.toEquiv a = e a := rfl
@[grind =] theorem toFun_eq_coe (e : B3SMEquiv A₁ A₂) : e.toFun = e := rfl
@[simp, grind =] theorem map_inf (e : B3SMEquiv A₁ A₂) (a b : A₁) : e (a ⊓ b) = e a ⊓ e b :=
  e.map_inf' a b
@[simp, grind =] theorem map_sup (e : B3SMEquiv A₁ A₂) (a b : A₁) : e (a ⊔ b) = e a ⊔ e b :=
  e.map_sup' a b
@[simp, grind =] theorem map_mul (e : B3SMEquiv A₁ A₂) (a b : A₁) : e (a * b) = e a * e b :=
  e.map_mul' a b
@[simp, grind =] theorem map_sInv (e : B3SMEquiv A₁ A₂) (a : A₁) :
    e (OddSugiharaMonoid.sInv a) = OddSugiharaMonoid.sInv (e a) := e.map_sInv' a
@[simp, grind =] theorem map_bot (e : B3SMEquiv A₁ A₂) : e ⊥ = ⊥ := e.map_bot'
@[simp, grind =] theorem map_one (e : B3SMEquiv A₁ A₂) : e 1 = 1 := e.map_one'
@[simp, grind =] theorem map_top (e : B3SMEquiv A₁ A₂) : e ⊤ = ⊤ := e.map_top'

theorem injective (e : B3SMEquiv A₁ A₂) : Function.Injective e := e.toEquiv.injective
theorem surjective (e : B3SMEquiv A₁ A₂) : Function.Surjective e := e.toEquiv.surjective

/-- Forget the inverse of a `B3SMEquiv` to obtain a `B3SMHom`. -/
def toB3SMHom (e : B3SMEquiv A₁ A₂) : B3SMHom A₁ A₂ :=
  ⟨e, e.map_inf', e.map_sup', e.map_mul', e.map_sInv', e.map_bot', e.map_one', e.map_top'⟩

/-- The identity equivalence of a bounded three-valued Sugihara monoid. -/
@[refl] def refl (A : Type u) [BoundedThreeValuedSugiharaMonoid A] : B3SMEquiv A A :=
  ⟨Equiv.refl A, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, rfl⟩

/-- The inverse of a bounded three-valued Sugihara monoid equivalence. -/
@[symm] def symm (e : B3SMEquiv A₁ A₂) : B3SMEquiv A₂ A₁ where
  toEquiv := e.toEquiv.symm
  map_inf' x y := e.injective <| by
    have hr (z : A₂) : e (e.toEquiv.symm.toFun z) = z := e.toEquiv.right_inv z
    rw [hr, e.map_inf, hr, hr]
  map_sup' x y := e.injective <| by
    have hr (z : A₂) : e (e.toEquiv.symm.toFun z) = z := e.toEquiv.right_inv z
    rw [hr, e.map_sup, hr, hr]
  map_mul' x y := e.injective <| by
    have hr (z : A₂) : e (e.toEquiv.symm.toFun z) = z := e.toEquiv.right_inv z
    rw [hr, e.map_mul, hr, hr]
  map_sInv' x := e.injective <| by
    have hr (z : A₂) : e (e.toEquiv.symm.toFun z) = z := e.toEquiv.right_inv z
    rw [hr, e.map_sInv, hr]
  map_bot' := e.injective ((e.toEquiv.right_inv ⊥).trans e.map_bot.symm)
  map_one' := e.injective ((e.toEquiv.right_inv 1).trans e.map_one.symm)
  map_top' := e.injective ((e.toEquiv.right_inv ⊤).trans e.map_top.symm)

@[simp, grind =] theorem symm_apply_apply (e : B3SMEquiv A₁ A₂) (a : A₁) : e.symm (e a) = a :=
  e.toEquiv.symm_apply_apply a
@[simp, grind =] theorem apply_symm_apply (e : B3SMEquiv A₁ A₂) (b : A₂) : e (e.symm b) = b :=
  e.toEquiv.apply_symm_apply b

/-- Transitivity of bounded three-valued Sugihara monoid equivalences. -/
@[trans] def trans (e₁₂ : B3SMEquiv A₁ A₂) (e₂₃ : B3SMEquiv A₂ A₃) : B3SMEquiv A₁ A₃ :=
  ⟨e₁₂.toEquiv.trans e₂₃.toEquiv, by simp [Equiv.trans_apply], by simp [Equiv.trans_apply],
    by simp [Equiv.trans_apply], by simp [Equiv.trans_apply], by simp [Equiv.trans_apply],
    by simp [Equiv.trans_apply], by simp [Equiv.trans_apply]⟩

end B3SMEquiv

/-- Equivalence between `C3DPHom A₁ A₂` and `B3SMHom A₁ A₂` under the term equivalence
`C3DPAlgebra ↔ BoundedThreeValuedSugiharaMonoid`. -/
def c3dpHomEquivB3SMHom (A₁ : Type u) (A₂ : Type v) [C3DPAlgebra A₁] [C3DPAlgebra A₂] :
    let _ := C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A₁
    let _ := C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A₂
    C3DPHom A₁ A₂ ≃ B3SMHom A₁ A₂ :=
  let _ := C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A₁
  let _ := C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A₂
  { toFun := fun f ↦
      ⟨f, f.map_inf, f.map_sup, fun a b ↦ by
        change f ((a ⊓ DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl b)) ⊔
          (DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl a) ⊓ b)) =
          (f a ⊓ DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl (f b))) ⊔
          (DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl (f a)) ⊓ f b)
        simp, fun a ↦ by
        change f (DoubleStoneAlgebra.dpcompl a ⊓ (a ⊔ DoubleStoneAlgebra.pcompl a)) =
          DoubleStoneAlgebra.dpcompl (f a) ⊓ (f a ⊔ DoubleStoneAlgebra.pcompl (f a))
        simp, f.map_bot, f.map_center, f.map_top⟩
    invFun := fun g ↦
      ⟨g, g.map_inf, g.map_sup, fun a ↦ by
        have h1 : DoubleStoneAlgebra.pcompl a = OddSugiharaMonoid.sInv (a * ⊤) := by
          change DoubleStoneAlgebra.pcompl a = C3DPAlgebra.b3smInv (C3DPAlgebra.b3smMul a ⊤)
          simp
        have h2 : DoubleStoneAlgebra.pcompl (g a) = OddSugiharaMonoid.sInv (g a * ⊤) := by
          change DoubleStoneAlgebra.pcompl (g a) =
            C3DPAlgebra.b3smInv (C3DPAlgebra.b3smMul (g a) ⊤)
          simp
        rw [h1, h2, g.map_sInv, g.map_mul, g.map_top], fun a ↦ by
        have h1 : DoubleStoneAlgebra.dpcompl a = OddSugiharaMonoid.sInv a * ⊤ := by
          change DoubleStoneAlgebra.dpcompl a = C3DPAlgebra.b3smMul (C3DPAlgebra.b3smInv a) ⊤
          simp
        have h2 : DoubleStoneAlgebra.dpcompl (g a) = OddSugiharaMonoid.sInv (g a) * ⊤ := by
          change DoubleStoneAlgebra.dpcompl (g a) =
            C3DPAlgebra.b3smMul (C3DPAlgebra.b3smInv (g a)) ⊤
          simp
        rw [h1, h2, g.map_mul, g.map_sInv, g.map_top], g.map_bot, g.map_one, g.map_top⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- Equivalence between `C3DPEquiv A₁ A₂` and `B3SMEquiv A₁ A₂` under the term equivalence
`C3DPAlgebra ↔ BoundedThreeValuedSugiharaMonoid`. -/
def c3dpEquivEquivB3SMEquiv (A₁ : Type u) (A₂ : Type v) [C3DPAlgebra A₁] [C3DPAlgebra A₂] :
    let _ := C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A₁
    let _ := C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A₂
    C3DPEquiv A₁ A₂ ≃ B3SMEquiv A₁ A₂ :=
  let _ := C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A₁
  let _ := C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A₂
  { toFun := fun e ↦
      let f := c3dpHomEquivB3SMHom A₁ A₂ e.toC3DPHom
      ⟨e.toEquiv, f.map_inf', f.map_sup', f.map_mul', f.map_sInv', f.map_bot', f.map_one',
        f.map_top'⟩
    invFun := fun e ↦
      let f := (c3dpHomEquivB3SMHom A₁ A₂).symm e.toB3SMHom
      ⟨e.toEquiv, f.map_inf', f.map_sup', f.map_pneg', f.map_dneg', f.map_bot', f.map_center',
        f.map_top'⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- Every bounded three-valued Sugihara monoid `A` is isomorphic as a bounded three-valued
Sugihara monoid to the contract algebra `ContractAlgebra (LowerIdeal A)` over the lower-ideal
Boolean algebra `A⁻ = {x ∈ A | x ≤ 1}`. -/
def b3smEquivContractAlgebraLowerIdeal (A : Type u) [BoundedThreeValuedSugiharaMonoid A] :
    let _ : C3DPAlgebra A := BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A
    B3SMEquiv A (ContractAlgebra (LowerIdeal A)) :=
  let _ : C3DPAlgebra A := BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A
  { toEquiv := (c3dpEquivContractAlgebraLowerIdeal A).toEquiv
    map_inf' := (c3dpEquivContractAlgebraLowerIdeal A).map_inf
    map_sup' := (c3dpEquivContractAlgebraLowerIdeal A).map_sup
    map_mul' := fun a b ↦ by
      change c3dpEquivContractAlgebraLowerIdeal A (a * b) =
        c3dpEquivContractAlgebraLowerIdeal A a * c3dpEquivContractAlgebraLowerIdeal A b
      have h : a * b = C3DPAlgebra.b3smMul a b := by
        change a * b = (a ⊓ OddSugiharaMonoid.sInv (OddSugiharaMonoid.sInv (b * ⊤) * ⊤)) ⊔
          (OddSugiharaMonoid.sInv (OddSugiharaMonoid.sInv (a * ⊤) * ⊤) ⊓ b)
        rw [BoundedOddSugiharaMonoid.sInv_mul_top_mul_top,
          BoundedOddSugiharaMonoid.sInv_mul_top_mul_top, OddSugiharaMonoid.sInv_sInv,
          OddSugiharaMonoid.sInv_sInv, ← BoundedThreeValuedSugiharaMonoid.mul_eq_inf_mul_top_sup]
      rw [h, C3DPAlgebra.c3dpEquivContractAlgebraLowerIdeal_b3smMul]
    map_sInv' := fun a ↦ by
      change c3dpEquivContractAlgebraLowerIdeal A (OddSugiharaMonoid.sInv a) =
        OddSugiharaMonoid.sInv (c3dpEquivContractAlgebraLowerIdeal A a)
      have h : OddSugiharaMonoid.sInv a = C3DPAlgebra.b3smInv a :=
        (BoundedThreeValuedSugiharaMonoid.mul_top_sInv_inf_sup_sInv_mul_top a).symm
      rw [h, C3DPAlgebra.c3dpEquivContractAlgebraLowerIdeal_b3smInv]
    map_bot' := (c3dpEquivContractAlgebraLowerIdeal A).map_bot
    map_one' := (c3dpEquivContractAlgebraLowerIdeal A).map_center
    map_top' := (c3dpEquivContractAlgebraLowerIdeal A).map_top }

/-- Every bounded three-valued Sugihara monoid is isomorphic to a contract algebra over some
Boolean algebra. -/
theorem exists_contractAlgebra_b3smEquiv (A : Type u) [BoundedThreeValuedSugiharaMonoid A] :
    ∃ (B : Type u) (_ : BooleanAlgebra B), Nonempty (B3SMEquiv A (ContractAlgebra B)) :=
  let _ : C3DPAlgebra A := BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A
  ⟨LowerIdeal A, inferInstance, ⟨b3smEquivContractAlgebraLowerIdeal A⟩⟩

/-- The variety of bounded three-valued Sugihara monoids is generated by the class of contract
algebras: any isomorphism-invariant property of bounded three-valued Sugihara monoids holds for all
bounded three-valued Sugihara monoids if and only if it holds for all contract algebras
`ContractAlgebra B`. -/
theorem forall_b3sm_iff_forall_contractAlgebra
    (P : ∀ (A : Type u) [BoundedThreeValuedSugiharaMonoid A], Prop)
    (hIso : ∀ {A₁ A₂ : Type u} [BoundedThreeValuedSugiharaMonoid A₁]
      [BoundedThreeValuedSugiharaMonoid A₂], B3SMEquiv A₁ A₂ → (P A₁ ↔ P A₂)) :
    (∀ (A : Type u) [BoundedThreeValuedSugiharaMonoid A], P A) ↔
      (∀ (B : Type u) [BooleanAlgebra B], P (ContractAlgebra B)) :=
  ⟨fun h B _ ↦ h (ContractAlgebra B), fun h A _ ↦
    let _ : C3DPAlgebra A := BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A
    (hIso (b3smEquivContractAlgebraLowerIdeal A)).mpr (h (LowerIdeal A))⟩

/-- The three-element Sugihara chain `S₃ = ContractAlgebra Bool`. -/
abbrev SugiharaThreeChain : Type := ContractAlgebra Bool

/-- Enumeration of the three elements `{⊥, 1, ⊤}` of `SugiharaThreeChain = ContractAlgebra Bool`. -/
instance instFintypeSugiharaThreeChain : Fintype SugiharaThreeChain where
  elems := {⊥, 1, ⊤}
  complete := by rintro ⟨a, b, hab⟩; cases a <;> cases b <;> revert hab <;> decide

/-- The Sugihara chain `S₃ = ContractAlgebra Bool` has exactly `3` elements:
`⊥ = (true, false)`, `1 = (true, true)`, and `⊤ = (false, true)`. -/
theorem card_sugiharaThreeChain : Fintype.card SugiharaThreeChain = 3 := rfl

/-- Decidable ordering on `SugiharaThreeChain = ContractAlgebra Bool`. -/
instance instDecidableLESugiharaThreeChain : DecidableLE SugiharaThreeChain :=
  fun a b ↦ by
    rw [ContractAlgebra.le_iff]
    exact inferInstance

/-- `SugiharaThreeChain = ContractAlgebra Bool` is totally ordered (`⊥ < 1 < ⊤`), forming a
three-element chain. -/
instance instLinearOrderSugiharaThreeChain : LinearOrder SugiharaThreeChain where
  __ := (inferInstance : DistribLattice SugiharaThreeChain)
  le_total := by
    rintro ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> revert h₁ h₂ <;> decide
  toDecidableLE := instDecidableLESugiharaThreeChain
  min_def := by
    rintro ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> revert h₁ h₂ <;> decide
  max_def := by
    rintro ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> revert h₁ h₂ <;> decide

/-- Coordinatewise `OddSugiharaMonoid` structure on a function space `I → A`. -/
instance instPiOddSugiharaMonoid {I : Type u} {A : Type v} [OddSugiharaMonoid A] :
    OddSugiharaMonoid (I → A) where
  sInv f i := OddSugiharaMonoid.sInv (f i)
  le_mul_self f i := OddSugiharaMonoid.le_mul_self (f i)
  sInv_sInv f := funext fun i ↦ OddSugiharaMonoid.sInv_sInv (f i)
  mul_sInv_le_sInv h i := OddSugiharaMonoid.mul_sInv_le_sInv (h i)
  sInv_one := funext fun _ ↦ OddSugiharaMonoid.sInv_one

@[simp, grind =] theorem pi_sInv_apply {I : Type u} {A : Type v} [OddSugiharaMonoid A]
    (f : I → A) (i : I) : OddSugiharaMonoid.sInv f i = OddSugiharaMonoid.sInv (f i) := rfl

/-- Coordinatewise `BoundedOddSugiharaMonoid` structure on a function space `I → A`. -/
instance instPiBoundedOddSugiharaMonoid {I : Type u} {A : Type v}
    [BoundedOddSugiharaMonoid A] : BoundedOddSugiharaMonoid (I → A) where

/-- Coordinatewise `BoundedThreeValuedSugiharaMonoid` structure on a function space `I → A`. -/
instance instPiBoundedThreeValuedSugiharaMonoid {I : Type u} {A : Type v}
    [BoundedThreeValuedSugiharaMonoid A] : BoundedThreeValuedSugiharaMonoid (I → A) where
  one_le_sup_sInv_mul_top f i := BoundedThreeValuedSugiharaMonoid.one_le_sup_sInv_mul_top (f i)

/-- A prime order ideal `J` of a Boolean algebra `B` induces a `BoundedLatticeHom B Bool` sending
elements of `J` to `false` and elements outside `J` to `true`. -/
noncomputable def primeIdealToBoolHom {B : Type u} [BooleanAlgebra B] (J : Order.Ideal B)
    [hJ : J.IsPrime] : BoundedLatticeHom B Bool := by
  classical
  refine
    { toFun := fun x ↦ decide (x ∉ J)
      map_sup' := fun x y ↦ ?_
      map_inf' := fun x y ↦ ?_
      map_top' := ?_
      map_bot' := ?_ }
  · by_cases hx : x ∈ J <;> by_cases hy : y ∈ J
    · have hxy : x ⊔ y ∈ J := J.sup_mem hx hy
      simp [hx, hy, hxy]
    · have hxy : x ⊔ y ∉ J := fun h ↦ hy (J.lower le_sup_right h)
      simp [hx, hy, hxy]
    · have hxy : x ⊔ y ∉ J := fun h ↦ hx (J.lower le_sup_left h)
      simp [hx, hy, hxy]
    · have hxy : x ⊔ y ∉ J := fun h ↦ hx (J.lower le_sup_left h)
      simp [hx, hy, hxy]
  · by_cases hx : x ∈ J <;> by_cases hy : y ∈ J
    · have hxy : x ⊓ y ∈ J := J.lower inf_le_left hx
      simp [hx, hy, hxy]
    · have hxy : x ⊓ y ∈ J := J.lower inf_le_left hx
      simp [hx, hy, hxy]
    · have hxy : x ⊓ y ∈ J := J.lower inf_le_right hy
      simp [hx, hy, hxy]
    · have hxy : x ⊓ y ∉ J := fun h ↦ (hJ.mem_or_mem h).elim hx hy
      simp [hx, hy, hxy]
  · exact decide_eq_true hJ.toIsProper.top_notMem
  · exact decide_eq_false (not_not.mpr J.bot_mem)

/-- In any Boolean algebra `B`, if `¬ (x ≤ y)`, there is a bounded lattice homomorphism
`f : BoundedLatticeHom B Bool` with `f x = true` and `f y = false`. -/
private theorem exists_boundedLatticeHom_bool_of_not_le {B : Type u} [BooleanAlgebra B]
    {x y : B} (hxy : ¬ x ≤ y) :
    ∃ f : BoundedLatticeHom B Bool, f x = true ∧ f y = false := by
  classical
  have hne : xᶜ ⊔ y ≠ ⊤ := by
    intro htop
    apply hxy
    calc
      x = x ⊓ (xᶜ ⊔ y) := by rw [htop, inf_top_eq]
      _ = (x ⊓ xᶜ) ⊔ (x ⊓ y) := inf_sup_left x xᶜ y
      _ = x ⊓ y := by rw [inf_compl_eq_bot, bot_sup_eq]
      _ ≤ y := inf_le_right
  have hprop : (Order.Ideal.principal (xᶜ ⊔ y)).IsProper :=
    Order.Ideal.isProper_principal_iff.mpr hne
  obtain ⟨J, hle, hmax⟩ := hprop.exists_le_maximal
  have hprime : J.IsPrime := @Order.Ideal.IsMaximal.isPrime B _ J hmax
  have hmem : xᶜ ⊔ y ∈ J := hle (Order.Ideal.mem_principal.mpr le_rfl)
  have hxc : xᶜ ∈ J := J.lower le_sup_left hmem
  have hy : y ∈ J := J.lower le_sup_right hmem
  have hx : x ∉ J := fun hxJ ↦
    hprime.toIsProper.top_notMem (by simpa [sup_compl_eq_top] using J.sup_mem hxJ hxc)
  refine ⟨@primeIdealToBoolHom B _ J hprime, ?_, ?_⟩
  · change decide (x ∉ J) = true
    exact decide_eq_true hx
  · change decide (y ∉ J) = false
    exact decide_eq_false (not_not.mpr hy)

/-- Distinct elements of a Boolean algebra `B` are separated by a bounded lattice homomorphism
`B → Bool`. -/
theorem exists_boundedLatticeHom_bool_ne {B : Type u} [BooleanAlgebra B] {x y : B} (h : x ≠ y) :
    ∃ f : BoundedLatticeHom B Bool, f x ≠ f y := by
  by_cases hxy : x ≤ y
  · have hyx : ¬ y ≤ x := fun hyx ↦ h (le_antisymm hxy hyx)
    obtain ⟨f, hfy, hfx⟩ := exists_boundedLatticeHom_bool_of_not_le hyx
    exact ⟨f, by rw [hfx, hfy]; decide⟩
  · obtain ⟨f, hfx, hfy⟩ := exists_boundedLatticeHom_bool_of_not_le hxy
    exact ⟨f, by rw [hfx, hfy]; decide⟩

/-- A `BoundedLatticeHom B₁ B₂` between Boolean algebras induces a `B3SMHom` between their
contract algebras `ContractAlgebra B₁ → ContractAlgebra B₂`. -/
def ContractAlgebra.mapB3SMHom {B₁ : Type u} {B₂ : Type v} [BooleanAlgebra B₁]
    [BooleanAlgebra B₂] (f : BoundedLatticeHom B₁ B₂) :
    B3SMHom (ContractAlgebra B₁) (ContractAlgebra B₂) where
  toFun c := ⟨f c.assumption, f c.guarantee, by rw [← map_sup, c.sup_eq_top, map_top]⟩
  map_inf' _ _ := ContractAlgebra.ext (map_sup f _ _) (map_inf f _ _)
  map_sup' _ _ := ContractAlgebra.ext (map_inf f _ _) (map_sup f _ _)
  map_mul' c₁ c₂ := ContractAlgebra.ext
    (by
      change f ((c₁.assumption ⊓ c₂.assumption) ⊔ (c₁.guarantee ⊓ c₂.guarantee)ᶜ) =
        (f c₁.assumption ⊓ f c₂.assumption) ⊔ (f c₁.guarantee ⊓ f c₂.guarantee)ᶜ
      rw [map_sup, map_inf, map_compl', map_inf])
    (map_inf f _ _)
  map_sInv' _ := rfl
  map_bot' := ContractAlgebra.ext (map_top f) (map_bot f)
  map_one' := ContractAlgebra.ext (map_top f) (map_top f)
  map_top' := ContractAlgebra.ext (map_bot f) (map_top f)

@[simp, grind =] theorem ContractAlgebra.mapB3SMHom_assumption {B₁ : Type u} {B₂ : Type v}
    [BooleanAlgebra B₁] [BooleanAlgebra B₂] (f : BoundedLatticeHom B₁ B₂)
    (c : ContractAlgebra B₁) : (ContractAlgebra.mapB3SMHom f c).assumption = f c.assumption := rfl

@[simp, grind =] theorem ContractAlgebra.mapB3SMHom_guarantee {B₁ : Type u} {B₂ : Type v}
    [BooleanAlgebra B₁] [BooleanAlgebra B₂] (f : BoundedLatticeHom B₁ B₂)
    (c : ContractAlgebra B₁) : (ContractAlgebra.mapB3SMHom f c).guarantee = f c.guarantee := rfl

/-- Canonical `B3SMHom` embedding any bounded three-valued Sugihara monoid `A` into a power
`(BoundedLatticeHom (LowerIdeal A) Bool → SugiharaThreeChain)` of the three-element Sugihara chain
`S₃ = SugiharaThreeChain`. -/
def b3smEmbedPowerSugiharaThreeChain (A : Type u) [BoundedThreeValuedSugiharaMonoid A] :
    let _ : C3DPAlgebra A := BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A
    B3SMHom A (BoundedLatticeHom (LowerIdeal A) Bool → SugiharaThreeChain) :=
  let _ : C3DPAlgebra A := BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A
  { toFun := fun a f ↦
      ContractAlgebra.mapB3SMHom f (b3smEquivContractAlgebraLowerIdeal A a)
    map_inf' := fun a b ↦ funext fun f ↦ by
      simp [B3SMEquiv.map_inf, B3SMHom.map_inf]
    map_sup' := fun a b ↦ funext fun f ↦ by
      simp [B3SMEquiv.map_sup, B3SMHom.map_sup]
    map_mul' := fun a b ↦ funext fun f ↦ by
      simp [B3SMEquiv.map_mul, B3SMHom.map_mul]
    map_sInv' := fun a ↦ funext fun f ↦ by
      simp [B3SMEquiv.map_sInv, B3SMHom.map_sInv]
    map_bot' := funext fun f ↦ by
      simp [B3SMEquiv.map_bot, B3SMHom.map_bot]
    map_one' := funext fun f ↦ by
      simp [B3SMEquiv.map_one, B3SMHom.map_one]
    map_top' := funext fun f ↦ by
      simp [B3SMEquiv.map_top, B3SMHom.map_top] }

/-- The canonical homomorphism `b3smEmbedPowerSugiharaThreeChain A` from any bounded three-valued
Sugihara monoid `A` into a power of `SugiharaThreeChain` is injective. -/
theorem b3smEmbedPowerSugiharaThreeChain_injective (A : Type u)
    [BoundedThreeValuedSugiharaMonoid A] :
    Function.Injective (b3smEmbedPowerSugiharaThreeChain A) := by
  let _ : C3DPAlgebra A := BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A
  intro a₁ a₂ h
  apply (b3smEquivContractAlgebraLowerIdeal A).toEquiv.injective
  by_contra hne
  have hpair :
      (b3smEquivContractAlgebraLowerIdeal A a₁).assumption ≠
        (b3smEquivContractAlgebraLowerIdeal A a₂).assumption ∨
      (b3smEquivContractAlgebraLowerIdeal A a₁).guarantee ≠
        (b3smEquivContractAlgebraLowerIdeal A a₂).guarantee := by
    by_cases ha :
        (b3smEquivContractAlgebraLowerIdeal A a₁).assumption =
          (b3smEquivContractAlgebraLowerIdeal A a₂).assumption
    · exact Or.inr fun hg ↦ hne (ContractAlgebra.ext ha hg)
    · exact Or.inl ha
  rcases hpair with hassump | hguar
  · obtain ⟨f, hf⟩ := exists_boundedLatticeHom_bool_ne hassump
    have heval :
        ContractAlgebra.mapB3SMHom f (b3smEquivContractAlgebraLowerIdeal A a₁) =
          ContractAlgebra.mapB3SMHom f (b3smEquivContractAlgebraLowerIdeal A a₂) :=
      congrFun h f
    exact hf (congrArg ContractAlgebra.assumption heval)
  · obtain ⟨f, hf⟩ := exists_boundedLatticeHom_bool_ne hguar
    have heval :
        ContractAlgebra.mapB3SMHom f (b3smEquivContractAlgebraLowerIdeal A a₁) =
          ContractAlgebra.mapB3SMHom f (b3smEquivContractAlgebraLowerIdeal A a₂) :=
      congrFun h f
    exact hf (congrArg ContractAlgebra.guarantee heval)

/-- Every bounded three-valued Sugihara monoid `A` embeds via an injective `B3SMHom` into a power
`I → SugiharaThreeChain` of the three-element Sugihara chain `S₃` (Theorem 5.6,
`\label{threesugihara}`). -/
theorem exists_injective_b3smHom_power_sugiharaThreeChain (A : Type u)
    [BoundedThreeValuedSugiharaMonoid A] :
    ∃ (I : Type u) (f : B3SMHom A (I → SugiharaThreeChain)), Function.Injective f :=
  let _ : C3DPAlgebra A := BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A
  ⟨BoundedLatticeHom (LowerIdeal A) Bool, b3smEmbedPowerSugiharaThreeChain A,
    b3smEmbedPowerSugiharaThreeChain_injective A⟩

/-- Theorem 5.6 (`\label{threesugihara}`): the variety `B3SM` of bounded three-valued Sugihara
monoids is generated by the three-element Sugihara chain `S₃ = SugiharaThreeChain`. Any property
(in particular any equation) of bounded three-valued Sugihara monoids that is preserved under
direct powers `I → S₃` and injective `B3SMHom` embeddings holds for all bounded three-valued
Sugihara monoids if and only if it holds for `SugiharaThreeChain`. -/
theorem forall_b3sm_iff_sugiharaThreeChain
    (P : ∀ (A : Type) [BoundedThreeValuedSugiharaMonoid A], Prop)
    (hPow : ∀ (I : Type), P SugiharaThreeChain → P (I → SugiharaThreeChain))
    (hSub : ∀ {A₁ A₂ : Type} [BoundedThreeValuedSugiharaMonoid A₁]
      [BoundedThreeValuedSugiharaMonoid A₂] (f : B3SMHom A₁ A₂),
      Function.Injective f → P A₂ → P A₁) :
    (∀ (A : Type) [BoundedThreeValuedSugiharaMonoid A], P A) ↔ P SugiharaThreeChain :=
  ⟨fun h ↦ h SugiharaThreeChain, fun hS₃ A _ ↦
    hSub (b3smEmbedPowerSugiharaThreeChain A) (b3smEmbedPowerSugiharaThreeChain_injective A)
      (hPow _ hS₃)⟩

/-- Universe-polymorphic form of Theorem 5.6 (`\label{threesugihara}`): any property `P` of
`Type u` bounded three-valued Sugihara monoids that holds for powers `I → SugiharaThreeChain`
(`I : Type u`) and is inherited along injective `B3SMHom` embeddings holds for every
`(A : Type u) [BoundedThreeValuedSugiharaMonoid A]` if and only if it holds for the singleton power
`PUnit.{u + 1} → SugiharaThreeChain` (isomorphic to `SugiharaThreeChain`). -/
theorem forall_b3sm_univ_iff_sugiharaThreeChain
    (P : ∀ (A : Type u) [BoundedThreeValuedSugiharaMonoid A], Prop)
    (hPow : ∀ (I : Type u),
      P (PUnit.{u + 1} → SugiharaThreeChain) → P (I → SugiharaThreeChain))
    (hSub : ∀ {A₁ A₂ : Type u} [BoundedThreeValuedSugiharaMonoid A₁]
      [BoundedThreeValuedSugiharaMonoid A₂] (f : B3SMHom A₁ A₂),
      Function.Injective f → P A₂ → P A₁) :
    (∀ (A : Type u) [BoundedThreeValuedSugiharaMonoid A], P A) ↔
      P (PUnit.{u + 1} → SugiharaThreeChain) :=
  ⟨fun h ↦ h (PUnit.{u + 1} → SugiharaThreeChain), fun hS₃ A _ ↦
    hSub (b3smEmbedPowerSugiharaThreeChain A) (b3smEmbedPowerSugiharaThreeChain_injective A)
      (hPow _ hS₃)⟩

/-- Coordinatewise `C3DPAlgebra` structure on a function space `I → A`. -/
instance instPiC3DPAlgebra {I : Type u} {A : Type v} [C3DPAlgebra A] :
    C3DPAlgebra (I → A) where
  pcompl f i := DoubleStoneAlgebra.pcompl (f i)
  dpcompl f i := DoubleStoneAlgebra.dpcompl (f i)
  le_pcompl_iff f g := by
    refine ⟨fun h ↦ funext fun i ↦ (DoubleStoneAlgebra.le_pcompl_iff (f i) (g i)).mp (h i),
      fun h i ↦ (DoubleStoneAlgebra.le_pcompl_iff (f i) (g i)).mpr (congrFun h i)⟩
  dpcompl_le_iff f g := by
    refine ⟨fun h ↦ funext fun i ↦ (DoubleStoneAlgebra.dpcompl_le_iff (f i) (g i)).mp (h i),
      fun h i ↦ (DoubleStoneAlgebra.dpcompl_le_iff (f i) (g i)).mpr (congrFun h i)⟩
  pcompl_sup_pcompl_pcompl f :=
    funext fun i ↦ DoubleStoneAlgebra.pcompl_sup_pcompl_pcompl (f i)
  dpcompl_inf_dpcompl_dpcompl f :=
    funext fun i ↦ DoubleStoneAlgebra.dpcompl_inf_dpcompl_dpcompl (f i)
  pcompl_eq_and_dpcompl_eq_imp_eq hp hdp :=
    funext fun i ↦
      RegularDoubleStoneAlgebra.pcompl_eq_and_dpcompl_eq_imp_eq (congrFun hp i) (congrFun hdp i)
  center _ := C3DPAlgebra.center
  pcompl_center := funext fun _ ↦ C3DPAlgebra.pcompl_center
  dpcompl_center := funext fun _ ↦ C3DPAlgebra.dpcompl_center

theorem pi_center_apply {I : Type u} {A : Type v} [C3DPAlgebra A]
    (i : I) : (@C3DPAlgebra.center (I → A) instPiC3DPAlgebra) i = C3DPAlgebra.center := rfl

private def c3dpHomOfB3SMHomOfEq {A₁ A₂ : Type}
    (dp₁ : C3DPAlgebra A₁) (dp₂ : C3DPAlgebra A₂)
    (b₁ : BoundedThreeValuedSugiharaMonoid A₁) (b₂ : BoundedThreeValuedSugiharaMonoid A₂)
    (h₁ : @C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A₁ dp₁ = b₁)
    (h₂ : @C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A₂ dp₂ = b₂)
    (g : @B3SMHom A₁ A₂ b₁ b₂) :
    { f : @C3DPHom A₁ A₂ dp₁ dp₂ // Function.Injective f ↔ Function.Injective g } := by
  subst h₁ h₂
  refine ⟨(@c3dpHomEquivB3SMHom A₁ A₂ dp₁ dp₂).symm g, Iff.rfl⟩

/-- Section 3 (`AGCs_are_dps.tex:317`): the variety `C3DP` of centred three-valued dp-algebras is
generated by the three-element totally ordered c3dp-algebra `SugiharaThreeChain = ContractAlgebra
Bool`. Any property of c3dp-algebras that is preserved under direct powers `I → S₃` and injective
`C3DPHom` embeddings holds for all c3dp-algebras if and only if it holds for
`SugiharaThreeChain`. -/
theorem forall_c3dp_iff_sugiharaThreeChain
    (P : ∀ (A : Type) [C3DPAlgebra A], Prop)
    (hPow : ∀ (I : Type), P SugiharaThreeChain → P (I → SugiharaThreeChain))
    (hSub : ∀ {A₁ A₂ : Type} [C3DPAlgebra A₁] [C3DPAlgebra A₂] (f : C3DPHom A₁ A₂),
      Function.Injective f → P A₂ → P A₁) :
    (∀ (A : Type) [C3DPAlgebra A], P A) ↔ P SugiharaThreeChain := by
  have hS₃_dp :
      @BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra SugiharaThreeChain inferInstance =
        (inferInstance : C3DPAlgebra SugiharaThreeChain) := by
    refine C3DPAlgebra.ext rfl rfl rfl rfl rfl rfl ?_ ?_ rfl
    · funext x; cases x with | mk a b h => cases a <;> cases b <;> revert h <;> decide
    · funext x; cases x with | mk a b h => cases a <;> cases b <;> revert h <;> decide
  have hP_S₃_eq :
      @P SugiharaThreeChain
          (@BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra SugiharaThreeChain inferInstance) =
        P SugiharaThreeChain :=
    congrArg (@P SugiharaThreeChain) hS₃_dp
  have hpow_eq (I : Type) :
      @BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra (I → SugiharaThreeChain) inferInstance =
        instPiC3DPAlgebra := by
    refine C3DPAlgebra.ext rfl rfl rfl rfl rfl rfl ?_ ?_ rfl
    · funext f i
      exact congrFun (congrArg
        (fun inst : C3DPAlgebra SugiharaThreeChain ↦
          @DoubleStoneAlgebra.pcompl SugiharaThreeChain inst.toDoubleStoneAlgebra)
        hS₃_dp) (f i)
    · funext f i
      exact congrFun (congrArg
        (fun inst : C3DPAlgebra SugiharaThreeChain ↦
          @DoubleStoneAlgebra.dpcompl SugiharaThreeChain inst.toDoubleStoneAlgebra)
        hS₃_dp) (f i)
  have hb3sm := forall_b3sm_iff_sugiharaThreeChain
    (fun A b ↦ @P A (@BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A b))
    (fun I hS₃ ↦ by
      rw [hpow_eq I]
      exact hPow I (hP_S₃_eq ▸ hS₃))
    (fun {A₁ A₂} b₁ b₂ g hg hA₂ ↦ by
      let dp₁ := @BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A₁ b₁
      let dp₂ := @BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A₂ b₂
      obtain ⟨f, hf⟩ := c3dpHomOfB3SMHomOfEq dp₁ dp₂ b₁ b₂
        (@toC3DPAlgebra_toBoundedThreeValuedSugiharaMonoid A₁ b₁)
        (@toC3DPAlgebra_toBoundedThreeValuedSugiharaMonoid A₂ b₂) g
      exact @hSub A₁ A₂ dp₁ dp₂ f (hf.mpr hg) hA₂)
  constructor
  · intro hA
    exact hP_S₃_eq ▸
      (hb3sm.mp fun A b ↦ @hA A (@BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A b))
  · intro hS₃ A instA
    have hA_b :
        @P A (@BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A
          (@C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A instA)) :=
      @hb3sm.mpr (hP_S₃_eq.symm ▸ hS₃) A
        (@C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A instA)
    rwa [@toBoundedThreeValuedSugiharaMonoid_toC3DPAlgebra A instA] at hA_b

/-- Every c3dp-algebra `A` embeds via an injective `C3DPHom` into a direct power
`I → SugiharaThreeChain` of the three-element totally ordered c3dp-algebra `S₃`
(Section 3, `AGCs_are_dps.tex:317`). -/
theorem exists_injective_c3dpHom_power_sugiharaThreeChain (A : Type u) [C3DPAlgebra A] :
    ∃ (I : Type u) (f : C3DPHom A (I → SugiharaThreeChain)), Function.Injective f := by
  refine ⟨BoundedLatticeHom (LowerIdeal A) Bool,
    { toFun := fun a g ↦ ContractAlgebra.mapHom g (c3dpEquivContractAlgebraLowerIdeal A a)
      map_inf' := fun a b ↦ funext fun g ↦ by simp [C3DPEquiv.map_inf, C3DPHom.map_inf]
      map_sup' := fun a b ↦ funext fun g ↦ by simp [C3DPEquiv.map_sup, C3DPHom.map_sup]
      map_pneg' := fun a ↦ funext fun g ↦ by
        rw [C3DPEquiv.map_pneg, C3DPHom.map_pneg]; rfl
      map_dneg' := fun a ↦ funext fun g ↦ by
        rw [C3DPEquiv.map_dneg, C3DPHom.map_dneg]; rfl
      map_bot' := funext fun g ↦ by simp [C3DPEquiv.map_bot, C3DPHom.map_bot]
      map_center' := funext fun g ↦ by
        rw [C3DPEquiv.map_center, C3DPHom.map_center]; rfl
      map_top' := funext fun g ↦ by simp [C3DPEquiv.map_top, C3DPHom.map_top] }, ?_⟩
  intro a₁ a₂ h
  apply (c3dpEquivContractAlgebraLowerIdeal A).injective
  by_contra hne
  by_cases ha : (c3dpEquivContractAlgebraLowerIdeal A a₁).assumption =
      (c3dpEquivContractAlgebraLowerIdeal A a₂).assumption
  · have hg : (c3dpEquivContractAlgebraLowerIdeal A a₁).guarantee ≠
        (c3dpEquivContractAlgebraLowerIdeal A a₂).guarantee :=
      fun hg ↦ hne (ContractAlgebra.ext ha hg)
    obtain ⟨g, hgn⟩ := exists_boundedLatticeHom_bool_ne hg
    exact hgn (congrArg ContractAlgebra.guarantee (congrFun h g))
  · obtain ⟨g, han⟩ := exists_boundedLatticeHom_bool_ne ha
    exact han (congrArg ContractAlgebra.assumption (congrFun h g))

/-- Terms in the signature `{⊓, ⊔, ¬, D, ⊥, γ, ⊤}` of centred three-valued dp-algebras in `n`
variables. -/
inductive C3DPTerm (n : ℕ) : Type
  /-- Variable `x_i`. -/
  | var : Fin n → C3DPTerm n
  /-- Bottom constant `⊥`. -/
  | bot : C3DPTerm n
  /-- Central constant `γ`. -/
  | center : C3DPTerm n
  /-- Top constant `⊤`. -/
  | top : C3DPTerm n
  /-- Meet-pseudocomplement `¬t`. -/
  | pneg : C3DPTerm n → C3DPTerm n
  /-- Join-pseudocomplement `Dt`. -/
  | dneg : C3DPTerm n → C3DPTerm n
  /-- Lattice meet `t₁ ⊓ t₂`. -/
  | inf : C3DPTerm n → C3DPTerm n → C3DPTerm n
  /-- Lattice join `t₁ ⊔ t₂`. -/
  | sup : C3DPTerm n → C3DPTerm n → C3DPTerm n

namespace C3DPTerm

/-- Evaluate a `C3DPTerm n` in any centred three-valued dp-algebra `A`. -/
def eval {A : Type u} [C3DPAlgebra A] {n : ℕ} : C3DPTerm n → (Fin n → A) → A
  | .var i, v => v i
  | .bot, _ => ⊥
  | .center, _ => C3DPAlgebra.center
  | .top, _ => ⊤
  | .pneg t, v => DoubleStoneAlgebra.pcompl (t.eval v)
  | .dneg t, v => DoubleStoneAlgebra.dpcompl (t.eval v)
  | .inf t₁ t₂, v => t₁.eval v ⊓ t₂.eval v
  | .sup t₁ t₂, v => t₁.eval v ⊔ t₂.eval v

private def constTerm {n : ℕ} (c : SugiharaThreeChain) : C3DPTerm n :=
  if c = ⊥ then .bot else if c = ⊤ then .top else .center

private theorem eval_constTerm {n : ℕ} (c : SugiharaThreeChain) (v : Fin n → SugiharaThreeChain) :
    (constTerm c).eval v = c := by
  rcases c with ⟨a, b, h⟩
  cases a <;> cases b
  · exact absurd h (by decide)
  · rfl
  · rfl
  · rfl

private def eqTerm {n : ℕ} (i : Fin n) (c : SugiharaThreeChain) : C3DPTerm n :=
  if c = ⊥ then .pneg (.var i)
  else if c = ⊤ then .pneg (.dneg (.var i))
  else .inf (.pneg (.pneg (.var i))) (.dneg (.var i))

private theorem eval_eqTerm {n : ℕ} (i : Fin n) (c : SugiharaThreeChain)
    (v : Fin n → SugiharaThreeChain) :
    (eqTerm i c).eval v = if v i = c then ⊤ else ⊥ := by
  have haux : ∀ x y : SugiharaThreeChain,
      (if y = ⊥ then DoubleStoneAlgebra.pcompl x
       else if y = ⊤ then DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.dpcompl x)
       else DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) ⊓
         DoubleStoneAlgebra.dpcompl x) = if x = y then ⊤ else ⊥ := by
    rintro ⟨ax, bx, hx⟩ ⟨ay, by_, hy⟩
    cases ax <;> cases bx <;> cases ay <;> cases by_ <;> revert hx hy <;> decide
  have hval : (eqTerm i c).eval v =
      (if c = ⊥ then DoubleStoneAlgebra.pcompl (v i)
       else if c = ⊤ then DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.dpcompl (v i))
       else DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl (v i)) ⊓
         DoubleStoneAlgebra.dpcompl (v i)) := by
    unfold eqTerm; split_ifs <;> rfl
  exact hval.trans (haux (v i) c)

private def foldInf {n : ℕ} : List (C3DPTerm n) → C3DPTerm n
  | [] => .top
  | t :: ts => .inf t (foldInf ts)

private def foldSup {n : ℕ} : List (C3DPTerm n) → C3DPTerm n
  | [] => .bot
  | t :: ts => .sup t (foldSup ts)

private def tupleIndicator {n : ℕ} (w : Fin n → SugiharaThreeChain) : C3DPTerm n :=
  foldInf ((List.finRange n).map fun i ↦ eqTerm i (w i))

private theorem eval_foldInf_eqTerm {n : ℕ} (w v : Fin n → SugiharaThreeChain) (l : List (Fin n)) :
    (foldInf (l.map fun i ↦ eqTerm i (w i))).eval v = if ∀ i ∈ l, v i = w i then ⊤ else ⊥ := by
  induction l with
  | nil => simp [foldInf, eval]
  | cons i l ih =>
    simp only [List.map_cons, foldInf, eval, eval_eqTerm, ih, List.mem_cons, forall_eq_or_imp]
    by_cases hi : v i = w i <;> by_cases hl : ∀ j ∈ l, v j = w j <;> simp [hi, hl]

private theorem eval_tupleIndicator {n : ℕ} (w v : Fin n → SugiharaThreeChain) :
    (tupleIndicator w).eval v = if v = w then ⊤ else ⊥ := by
  rw [tupleIndicator, eval_foldInf_eqTerm]
  have hiff : (∀ i ∈ List.finRange n, v i = w i) ↔ v = w := by
    constructor
    · intro h; funext i; exact h i (List.mem_finRange i)
    · rintro rfl i _; rfl
  simp only [hiff]

private theorem eval_foldSup_table {n : ℕ} (f : (Fin n → SugiharaThreeChain) → SugiharaThreeChain)
    (v : Fin n → SugiharaThreeChain) (l : List (Fin n → SugiharaThreeChain)) :
    (foldSup (l.map fun w ↦ .inf (tupleIndicator w) (constTerm (f w)))).eval v =
      if v ∈ l then f v else ⊥ := by
  induction l with
  | nil => simp [foldSup, eval]
  | cons w l ih =>
    simp only [List.map_cons, foldSup, eval, eval_tupleIndicator, eval_constTerm, ih, List.mem_cons]
    by_cases hvw : v = w
    · subst hvw; by_cases hvl : v ∈ l <;> simp [hvl]
    · by_cases hvl : v ∈ l <;> simp [hvw, hvl]

private def allTuples : (n : ℕ) → List (Fin n → SugiharaThreeChain)
  | 0 => [Fin.elim0]
  | n + 1 =>
    ([⊥, C3DPAlgebra.center, ⊤] : List SugiharaThreeChain).flatMap fun c ↦
      (allTuples n).map fun w ↦ Fin.cons c w

private theorem mem_allTuples : ∀ {n : ℕ} (v : Fin n → SugiharaThreeChain), v ∈ allTuples n
  | 0, v => by simp [allTuples, Subsingleton.elim v Fin.elim0]
  | n + 1, v => by
    have h0 : v 0 ∈ ([⊥, C3DPAlgebra.center, ⊤] : List SugiharaThreeChain) := by
      rcases v 0 with ⟨a, b, h⟩
      cases a <;> cases b
      · exact absurd h (by decide)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    exact ⟨v 0, h0, fun i ↦ v i.succ, mem_allTuples _, Fin.cons_self_tail v⟩

end C3DPTerm

/-- Functional completeness (primality) of the three-element chain `S₃ = SugiharaThreeChain`
(Section 3, `AGCs_are_dps.tex:318`, and Remark 5.12, `AGCs_are_dps.tex:650-653`): every `n`-ary
operation on `SugiharaThreeChain` is represented by a `C3DPTerm n`. -/
theorem sugiharaThreeChain_functionally_complete {n : ℕ}
    (f : (Fin n → SugiharaThreeChain) → SugiharaThreeChain) :
    ∃ t : C3DPTerm n, ∀ v : Fin n → SugiharaThreeChain, t.eval v = f v := by
  refine ⟨C3DPTerm.foldSup
    ((C3DPTerm.allTuples n).map fun w ↦
      .inf (C3DPTerm.tupleIndicator w) (C3DPTerm.constTerm (f w))), fun v ↦ ?_⟩
  simp [C3DPTerm.eval_foldSup_table, C3DPTerm.mem_allTuples]

/-! ### Section 5.5: Categories `B3SMAlg`, `C3LAlg`, `C3MVAlg` and Categorical Equivalences -/

/-- A homomorphism of centred three-valued Łukasiewicz algebras is a three-valued Łukasiewicz
algebra homomorphism preserving the central constant `center`. -/
structure C3LHom (A₁ : Type u) (A₂ : Type v) [C3LAlgebra A₁] [C3LAlgebra A₂]
    extends Order.LukasiewiczThreeHom A₁ A₂ where
  /-- Preservation of the central constant (`center`). -/
  map_center' :
    toFun Order.CenteredThreeValuedLukasiewiczAlgebra.center =
      Order.CenteredThreeValuedLukasiewiczAlgebra.center

namespace C3LHom

variable {A₁ : Type u} {A₂ : Type v} {A₃ : Type w}
variable [C3LAlgebra A₁] [C3LAlgebra A₂] [C3LAlgebra A₃]

instance instFunLike : FunLike (C3LHom A₁ A₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[ext] theorem ext {f g : C3LHom A₁ A₂} (h : ∀ a : A₁, f a = g a) : f = g := DFunLike.ext f g h
theorem toFun_eq_coe (f : C3LHom A₁ A₂) : f.toFun = f := rfl
@[simp, grind =] theorem coe_toLukasiewiczThreeHom (f : C3LHom A₁ A₂) :
    ⇑f.toLukasiewiczThreeHom = ⇑f := rfl
@[simp, grind =] theorem map_inf (f : C3LHom A₁ A₂) (a b : A₁) : f (a ⊓ b) = f a ⊓ f b :=
  f.map_inf' a b
@[simp, grind =] theorem map_sup (f : C3LHom A₁ A₂) (a b : A₁) : f (a ⊔ b) = f a ⊔ f b :=
  f.map_sup' a b
@[simp, grind =] theorem map_inv (f : C3LHom A₁ A₂) (a : A₁) :
    f (InvolutionLattice.inv a) = InvolutionLattice.inv (f a) := f.map_inv' a
@[simp, grind =] theorem map_nabla (f : C3LHom A₁ A₂) (a : A₁) :
    f (Order.ThreeValuedLukasiewiczAlgebra.nabla a) =
      Order.ThreeValuedLukasiewiczAlgebra.nabla (f a) :=
  f.map_nabla' a
@[simp, grind =] theorem map_bot (f : C3LHom A₁ A₂) : f ⊥ = ⊥ := f.map_bot'
@[simp, grind =] theorem map_center (f : C3LHom A₁ A₂) :
    f Order.CenteredThreeValuedLukasiewiczAlgebra.center =
      Order.CenteredThreeValuedLukasiewiczAlgebra.center :=
  f.map_center'
@[simp, grind =] theorem map_top (f : C3LHom A₁ A₂) : f ⊤ = ⊤ := f.map_top'

/-- The identity homomorphism of a centred three-valued Łukasiewicz algebra. -/
def id (A : Type u) [C3LAlgebra A] : C3LHom A A :=
  ⟨Order.LukasiewiczThreeHom.id A, rfl⟩

/-- Composition of centred three-valued Łukasiewicz algebra homomorphisms. -/
def comp (g : C3LHom A₂ A₃) (f : C3LHom A₁ A₂) : C3LHom A₁ A₃ where
  toLukasiewiczThreeHom := g.toLukasiewiczThreeHom.comp f.toLukasiewiczThreeHom
  map_center' := by
    change g (f Order.CenteredThreeValuedLukasiewiczAlgebra.center) =
      Order.CenteredThreeValuedLukasiewiczAlgebra.center
    rw [f.map_center, g.map_center]

end C3LHom

/-- Equivalence between `C3DPHom A₁ A₂` and `C3LHom A₁ A₂` under the term equivalence
`C3DPAlgebra ↔ C3LAlgebra`. -/
def c3dpHomEquivC3LHom (A₁ : Type u) (A₂ : Type v) [C3DPAlgebra A₁] [C3DPAlgebra A₂] :
    let _ := C3DPAlgebra.toC3LAlgebra A₁
    let _ := C3DPAlgebra.toC3LAlgebra A₂
    C3DPHom A₁ A₂ ≃ C3LHom A₁ A₂ :=
  let _ := C3DPAlgebra.toC3LAlgebra A₁
  let _ := C3DPAlgebra.toC3LAlgebra A₂
  { toFun := fun f ↦
      { toBoundedLatticeHom := f.toBoundedLatticeHom
        map_inv' := fun a ↦ by
          change f (DoubleStoneAlgebra.dpcompl a ⊓ (a ⊔ DoubleStoneAlgebra.pcompl a)) =
            DoubleStoneAlgebra.dpcompl (f a) ⊓ (f a ⊔ DoubleStoneAlgebra.pcompl (f a))
          simp
        map_nabla' := fun a ↦ by
          change f (DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl a)) =
            DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl (f a))
          simp
        map_center' := f.map_center }
    invFun := fun g ↦
      ⟨g, g.map_inf, g.map_sup, fun a ↦ by
        rw [← C3DPAlgebra.b3smInv_pneg_pneg a, ← C3DPAlgebra.b3smInv_pneg_pneg (g a)]
        exact (g.map_inv _).trans (congrArg _ (g.map_nabla a)), fun a ↦ by
        rw [← C3DPAlgebra.pneg_pneg_b3smInv a, ← C3DPAlgebra.pneg_pneg_b3smInv (g a)]
        exact (g.map_nabla _).trans (congrArg _ (g.map_inv a)),
        g.map_bot, g.map_center, g.map_top⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- A homomorphism of centred three-valued MV-algebras is an MV-algebra homomorphism preserving
the central constant `center`. -/
structure C3MVHom (A₁ : Type u) (A₂ : Type v) [C3MVAlgebra A₁] [C3MVAlgebra A₂]
    extends MVHom A₁ A₂ where
  /-- Preservation of the central constant (`center`). -/
  map_center' : toFun C3MVAlgebra.center = C3MVAlgebra.center

namespace C3MVHom

variable {A₁ : Type u} {A₂ : Type v} {A₃ : Type w}
variable [C3MVAlgebra A₁] [C3MVAlgebra A₂] [C3MVAlgebra A₃]

instance instFunLike : FunLike (C3MVHom A₁ A₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[ext] theorem ext {f g : C3MVHom A₁ A₂} (h : ∀ a : A₁, f a = g a) : f = g := DFunLike.ext f g h
@[simp, grind =] theorem toFun_eq_coe (f : C3MVHom A₁ A₂) : f.toFun = f := rfl
@[simp, grind =] theorem coe_toMVHom (f : C3MVHom A₁ A₂) : ⇑f.toMVHom = ⇑f := rfl
@[simp, grind =] theorem map_mvZero (f : C3MVHom A₁ A₂) :
    f MVAlgebra.mvZero = MVAlgebra.mvZero := f.map_mvZero'
@[simp, grind =] theorem map_mvNeg (f : C3MVHom A₁ A₂) (a : A₁) :
    f (MVAlgebra.mvNeg a) = MVAlgebra.mvNeg (f a) := f.map_mvNeg' a
@[simp, grind =] theorem map_mvAdd (f : C3MVHom A₁ A₂) (a b : A₁) :
    f (MVAlgebra.mvAdd a b) = MVAlgebra.mvAdd (f a) (f b) := f.map_mvAdd' a b
@[simp, grind =] theorem map_center (f : C3MVHom A₁ A₂) :
    f C3MVAlgebra.center = C3MVAlgebra.center := f.map_center'

/-- The identity homomorphism of a centred three-valued MV-algebra. -/
def id (A : Type u) [C3MVAlgebra A] : C3MVHom A A := ⟨MVHom.id A, rfl⟩

/-- Composition of centred three-valued MV-algebra homomorphisms. -/
def comp (g : C3MVHom A₂ A₃) (f : C3MVHom A₁ A₂) : C3MVHom A₁ A₃ :=
  ⟨g.toMVHom.comp f.toMVHom, by simp⟩

end C3MVHom

/-- Equivalence between `C3DPHom A₁ A₂` and `C3MVHom A₁ A₂` under the term equivalence
`C3DPAlgebra ↔ C3MVAlgebra`. -/
def c3dpHomEquivC3MVHom (A₁ : Type u) (A₂ : Type v) [C3DPAlgebra A₁] [C3DPAlgebra A₂] :
    let _ := C3DPAlgebra.toC3MVAlgebra A₁
    let _ := C3DPAlgebra.toC3MVAlgebra A₂
    C3DPHom A₁ A₂ ≃ C3MVHom A₁ A₂ :=
  let _ := C3DPAlgebra.toC3MVAlgebra A₁
  let _ := C3DPAlgebra.toC3MVAlgebra A₂
  { toFun := fun f ↦
      { toFun := f
        map_mvZero' := f.map_bot
        map_mvNeg' := fun a ↦ by
          change f (DoubleStoneAlgebra.dpcompl a ⊓ (a ⊔ DoubleStoneAlgebra.pcompl a)) =
            DoubleStoneAlgebra.dpcompl (f a) ⊓ (f a ⊔ DoubleStoneAlgebra.pcompl (f a))
          simp
        map_mvAdd' := fun a b ↦ by
          change f ((a ⊔ DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl b)) ⊓
            (DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl a) ⊔ b)) =
            (f a ⊔ DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl (f b))) ⊓
            (DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl (f a)) ⊔ f b)
          simp
        map_center' := f.map_center }
    invFun := fun g ↦
      { toFun := g
        map_inf' := fun a b ↦ by
          rw [← C3DPAlgebra.b3smInv_c3mvAdd_b3smInv_b3smInv_c3mvAdd a b,
            ← C3DPAlgebra.b3smInv_c3mvAdd_b3smInv_b3smInv_c3mvAdd (g a) (g b)]
          change g (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg a)
            (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg a) b)))) =
            MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg (g a))
              (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg (g a)) (g b)))); simp
        map_sup' := fun a b ↦ by
          rw [← C3DPAlgebra.c3mvAdd_b3smInv_c3mvAdd_b3smInv a b,
            ← C3DPAlgebra.c3mvAdd_b3smInv_c3mvAdd_b3smInv (g a) (g b)]
          change g (MVAlgebra.mvAdd (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg a) b)) b) =
            MVAlgebra.mvAdd (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg (g a)) (g b))) (g b)
          simp
        map_pneg' := fun a ↦ by
          rw [← C3DPAlgebra.b3smInv_pneg_pneg a, ← C3DPAlgebra.c3mvAdd_self a,
            ← C3DPAlgebra.b3smInv_pneg_pneg (g a), ← C3DPAlgebra.c3mvAdd_self (g a)]
          exact (g.map_mvNeg _).trans (congrArg _ (g.map_mvAdd a a))
        map_dneg' := fun a ↦ by
          rw [← C3DPAlgebra.pneg_pneg_b3smInv a, ← C3DPAlgebra.c3mvAdd_self,
            ← C3DPAlgebra.pneg_pneg_b3smInv (g a), ← C3DPAlgebra.c3mvAdd_self]
          exact (g.map_mvAdd _ _).trans (congrArg₂ _ (g.map_mvNeg a) (g.map_mvNeg a))
        map_bot' := g.map_mvZero
        map_center' := g.map_center
        map_top' := by
          rw [← C3DPAlgebra.b3smInv_bot (A := A₁), ← C3DPAlgebra.b3smInv_bot (A := A₂)]
          exact (g.map_mvNeg _).trans (congrArg _ g.map_mvZero) }
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- The bundled category of bounded three-valued Sugihara monoids (`B3SMAlg`). -/
structure B3SMAlg : Type (u + 1) where
  /-- Construct a bundled `B3SMAlg` from a carrier and `BoundedThreeValuedSugiharaMonoid`. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The `BoundedThreeValuedSugiharaMonoid` structure on `carrier`. -/
  [str : BoundedThreeValuedSugiharaMonoid carrier]

namespace B3SMAlg
instance instCoeSort : CoeSort B3SMAlg.{u} (Type u) := ⟨B3SMAlg.carrier⟩
instance instBoundedThreeValuedSugiharaMonoid (X : B3SMAlg.{u}) :
    BoundedThreeValuedSugiharaMonoid X := X.str
@[simp] theorem coe_of (A : Type u) [BoundedThreeValuedSugiharaMonoid A] :
    (B3SMAlg.of A : Type u) = A := rfl
instance instLargeCategory : LargeCategory B3SMAlg.{u} where
  Hom X Y := B3SMHom X Y
  id X := B3SMHom.id X
  comp f g := B3SMHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
instance instFunLikeHom (X Y : B3SMAlg.{u}) : FunLike (X ⟶ Y) X Y := B3SMHom.instFunLike
@[ext] lemma hom_ext {X Y : B3SMAlg.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  B3SMHom.ext h
/-- Typecheck a `B3SMHom` as a morphism in `B3SMAlg`. -/
abbrev ofHom {X Y : Type u} [BoundedThreeValuedSugiharaMonoid X]
    [BoundedThreeValuedSugiharaMonoid Y] (f : B3SMHom X Y) : of X ⟶ of Y := f
end B3SMAlg

/-- The bundled category of centred three-valued Łukasiewicz algebras (`C3LAlg`). -/
structure C3LAlg : Type (u + 1) where
  /-- Construct a bundled `C3LAlg` from a carrier type and `C3LAlgebra` instance. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The `C3LAlgebra` structure on `carrier`. -/
  [str : C3LAlgebra carrier]

namespace C3LAlg
instance instCoeSort : CoeSort C3LAlg.{u} (Type u) := ⟨C3LAlg.carrier⟩
instance instC3LAlgebra (X : C3LAlg.{u}) : C3LAlgebra X := X.str
@[simp] theorem coe_of (A : Type u) [C3LAlgebra A] : (C3LAlg.of A : Type u) = A := rfl
instance instLargeCategory : LargeCategory C3LAlg.{u} where
  Hom X Y := C3LHom X Y
  id X := C3LHom.id X
  comp f g := C3LHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
instance instFunLikeHom (X Y : C3LAlg.{u}) : FunLike (X ⟶ Y) X Y := C3LHom.instFunLike
@[ext] lemma hom_ext {X Y : C3LAlg.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  C3LHom.ext h
/-- Typecheck a `C3LHom` as a morphism in `C3LAlg`. -/
abbrev ofHom {X Y : Type u} [C3LAlgebra X] [C3LAlgebra Y] (f : C3LHom X Y) : of X ⟶ of Y := f
end C3LAlg

/-- The bundled category of centred three-valued MV-algebras (`C3MVAlg`). -/
structure C3MVAlg : Type (u + 1) where
  /-- Construct a bundled `C3MVAlg` from a carrier type and `C3MVAlgebra` instance. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The `C3MVAlgebra` structure on `carrier`. -/
  [str : C3MVAlgebra carrier]

namespace C3MVAlg
instance instCoeSort : CoeSort C3MVAlg.{u} (Type u) := ⟨C3MVAlg.carrier⟩
instance instC3MVAlgebra (X : C3MVAlg.{u}) : C3MVAlgebra X := X.str
@[simp] theorem coe_of (A : Type u) [C3MVAlgebra A] : (C3MVAlg.of A : Type u) = A := rfl
instance instLargeCategory : LargeCategory C3MVAlg.{u} where
  Hom X Y := C3MVHom X Y
  id X := C3MVHom.id X
  comp f g := C3MVHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
instance instFunLikeHom (X Y : C3MVAlg.{u}) : FunLike (X ⟶ Y) X Y := C3MVHom.instFunLike
@[ext] lemma hom_ext {X Y : C3MVAlg.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  C3MVHom.ext h
/-- Typecheck a `C3MVHom` as a morphism in `C3MVAlg`. -/
abbrev ofHom {X Y : Type u} [C3MVAlgebra X] [C3MVAlgebra Y] (f : C3MVHom X Y) : of X ⟶ of Y := f
end C3MVAlg

/-- Isomorphism in `C3DPAlg` induced by equality of `C3DPAlgebra` instances on `A`. -/
def c3dpAlgIsoOfEq {A : Type u} {inst₁ inst₂ : C3DPAlgebra A} (h : inst₁ = inst₂) :
    @C3DPAlg.of A inst₁ ≅ @C3DPAlg.of A inst₂ where
  hom := @C3DPHom.mk A A inst₁ inst₂ _root_.id (by subst h; exact fun _ _ ↦ rfl)
    (by subst h; exact fun _ _ ↦ rfl) (by subst h; exact fun _ ↦ rfl)
    (by subst h; exact fun _ ↦ rfl) (by subst h; rfl) (by subst h; rfl) (by subst h; rfl)
  inv := @C3DPHom.mk A A inst₂ inst₁ _root_.id (by subst h; exact fun _ _ ↦ rfl)
    (by subst h; exact fun _ _ ↦ rfl) (by subst h; exact fun _ ↦ rfl)
    (by subst h; exact fun _ ↦ rfl) (by subst h; rfl) (by subst h; rfl) (by subst h; rfl)

/-- Isomorphism in `B3SMAlg` induced by equality of `BoundedThreeValuedSugiharaMonoid` instances. -/
def b3smAlgIsoOfEq {A : Type u} {inst₁ inst₂ : BoundedThreeValuedSugiharaMonoid A}
    (h : inst₁ = inst₂) : @B3SMAlg.of A inst₁ ≅ @B3SMAlg.of A inst₂ where
  hom := @B3SMHom.mk A A inst₁ inst₂ _root_.id (by subst h; exact fun _ _ ↦ rfl)
    (by subst h; exact fun _ _ ↦ rfl) (by subst h; exact fun _ _ ↦ rfl)
    (by subst h; exact fun _ ↦ rfl) (by subst h; rfl) (by subst h; rfl) (by subst h; rfl)
  inv := @B3SMHom.mk A A inst₂ inst₁ _root_.id (by subst h; exact fun _ _ ↦ rfl)
    (by subst h; exact fun _ _ ↦ rfl) (by subst h; exact fun _ _ ↦ rfl)
    (by subst h; exact fun _ ↦ rfl) (by subst h; rfl) (by subst h; rfl) (by subst h; rfl)

/-- Isomorphism in `C3LAlg` induced by equality of `C3LAlgebra` instances on `A`. -/
def c3lAlgIsoOfEq {A : Type u} {inst₁ inst₂ : C3LAlgebra A} (h : inst₁ = inst₂) :
    @C3LAlg.of A inst₁ ≅ @C3LAlg.of A inst₂ where
  hom := @C3LHom.mk A A inst₁ inst₂
    (@Order.LukasiewiczThreeHom.mk A A inst₁.toThreeValuedLukasiewiczAlgebra
      inst₂.toThreeValuedLukasiewiczAlgebra
      (@BoundedLatticeHom.mk A A inst₁.toLattice inst₂.toLattice
        inst₁.toBoundedOrder inst₂.toBoundedOrder
        (@LatticeHom.mk A A inst₁.toLattice inst₂.toLattice
          (@SupHom.mk A A inst₁.toMax inst₂.toMax _root_.id (by subst h; exact fun _ _ ↦ rfl))
          (by subst h; exact fun _ _ ↦ rfl))
        (by subst h; rfl) (by subst h; rfl))
      (by subst h; exact fun _ ↦ rfl) (by subst h; exact fun _ ↦ rfl))
    (by subst h; rfl)
  inv := @C3LHom.mk A A inst₂ inst₁
    (@Order.LukasiewiczThreeHom.mk A A inst₂.toThreeValuedLukasiewiczAlgebra
      inst₁.toThreeValuedLukasiewiczAlgebra
      (@BoundedLatticeHom.mk A A inst₂.toLattice inst₁.toLattice
        inst₂.toBoundedOrder inst₁.toBoundedOrder
        (@LatticeHom.mk A A inst₂.toLattice inst₁.toLattice
          (@SupHom.mk A A inst₂.toMax inst₁.toMax _root_.id (by subst h; exact fun _ _ ↦ rfl))
          (by subst h; exact fun _ _ ↦ rfl))
        (by subst h; rfl) (by subst h; rfl))
      (by subst h; exact fun _ ↦ rfl) (by subst h; exact fun _ ↦ rfl))
    (by subst h; rfl)

/-- Isomorphism in `C3MVAlg` induced by equality of `C3MVAlgebra` instances on `A`. -/
def c3mvAlgIsoOfEq {A : Type u} {inst₁ inst₂ : C3MVAlgebra A} (h : inst₁ = inst₂) :
    @C3MVAlg.of A inst₁ ≅ @C3MVAlg.of A inst₂ where
  hom := @C3MVHom.mk A A inst₁ inst₂ (@MVHom.mk A A inst₁.toMVAlgebra inst₂.toMVAlgebra _root_.id
    (by subst h; rfl) (by subst h; exact fun _ ↦ rfl) (by subst h; exact fun _ _ ↦ rfl))
    (by subst h; rfl)
  inv := @C3MVHom.mk A A inst₂ inst₁ (@MVHom.mk A A inst₂.toMVAlgebra inst₁.toMVAlgebra _root_.id
    (by subst h; rfl) (by subst h; exact fun _ ↦ rfl) (by subst h; exact fun _ _ ↦ rfl))
    (by subst h; rfl)

/-- Functor `C3DPAlg ⥤ B3SMAlg` induced by `C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid`. -/
def c3dpAlgToB3SMAlgFunctor : C3DPAlg.{u} ⥤ B3SMAlg.{u} where
  obj X := @B3SMAlg.of X (C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid X)
  map {X Y} f :=
    @B3SMAlg.ofHom X Y
      (C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid X)
      (C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid Y)
      (c3dpHomEquivB3SMHom X Y f)
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

/-- Functor `B3SMAlg ⥤ C3DPAlg` induced by `BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra`. -/
def b3smAlgToC3DPAlgFunctor : B3SMAlg.{u} ⥤ C3DPAlg.{u} where
  obj X := @C3DPAlg.of X (BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra X)
  map {X Y} g :=
    let instX : C3DPAlgebra X := BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra X
    let instY : C3DPAlgebra Y := BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra Y
    @C3DPAlg.ofHom X Y instX instY
      (@C3DPHom.mk X Y instX instY g g.map_inf g.map_sup
        (fun a ↦ by
          change g (OddSugiharaMonoid.sInv (a * ⊤)) = OddSugiharaMonoid.sInv (g a * ⊤)
          rw [g.map_sInv, g.map_mul, g.map_top])
        (fun a ↦ by
          change g (OddSugiharaMonoid.sInv a * ⊤) = OddSugiharaMonoid.sInv (g a) * ⊤
          rw [g.map_mul, g.map_sInv, g.map_top])
        g.map_bot g.map_one g.map_top)
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

/-- Categorical equivalence between `C3DPAlg` and `B3SMAlg`. -/
def c3dpAlgEquivB3SMAlg : C3DPAlg.{u} ≌ B3SMAlg.{u} :=
  CategoryTheory.Equivalence.mk c3dpAlgToB3SMAlgFunctor b3smAlgToC3DPAlgFunctor
    (NatIso.ofComponents (fun X ↦ c3dpAlgIsoOfEq
      (@toBoundedThreeValuedSugiharaMonoid_toC3DPAlgebra X.carrier X.str).symm)
      (fun _ ↦ by ext _; rfl))
    (NatIso.ofComponents (fun X ↦ b3smAlgIsoOfEq
      (@toC3DPAlgebra_toBoundedThreeValuedSugiharaMonoid X.carrier X.str))
      (fun _ ↦ by ext _; rfl))

/-- Functor `C3DPAlg ⥤ C3LAlg` induced by `C3DPAlgebra.toC3LAlgebra`. -/
def c3dpAlgToC3LAlgFunctor : C3DPAlg.{u} ⥤ C3LAlg.{u} where
  obj X := @C3LAlg.of X (C3DPAlgebra.toC3LAlgebra X)
  map {X Y} f :=
    @C3LAlg.ofHom X Y
      (C3DPAlgebra.toC3LAlgebra X)
      (C3DPAlgebra.toC3LAlgebra Y)
      (c3dpHomEquivC3LHom X Y f)
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

/-- Functor `C3LAlg ⥤ C3DPAlg` induced by `C3LAlgebra.toC3DPAlgebra`. -/
def c3lAlgToC3DPAlgFunctor : C3LAlg.{u} ⥤ C3DPAlg.{u} where
  obj X := @C3DPAlg.of X (C3LAlgebra.toC3DPAlgebra X)
  map {X Y} g :=
    let instX : C3DPAlgebra X := C3LAlgebra.toC3DPAlgebra X
    let instY : C3DPAlgebra Y := C3LAlgebra.toC3DPAlgebra Y
    @C3DPAlg.ofHom X Y instX instY
      (@C3DPHom.mk X Y instX instY g g.map_inf g.map_sup
        (fun a ↦ by
          change g (InvolutionLattice.inv (Order.ThreeValuedLukasiewiczAlgebra.nabla a)) =
            InvolutionLattice.inv (Order.ThreeValuedLukasiewiczAlgebra.nabla (g a))
          rw [g.map_inv, g.map_nabla])
        (fun a ↦ by
          change g (Order.ThreeValuedLukasiewiczAlgebra.nabla (InvolutionLattice.inv a)) =
            Order.ThreeValuedLukasiewiczAlgebra.nabla (InvolutionLattice.inv (g a))
          rw [g.map_nabla, g.map_inv])
        g.map_bot g.map_center g.map_top)
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

/-- Categorical equivalence between `C3DPAlg` and `C3LAlg`. -/
def c3dpAlgEquivC3LAlg : C3DPAlg.{u} ≌ C3LAlg.{u} :=
  CategoryTheory.Equivalence.mk c3dpAlgToC3LAlgFunctor c3lAlgToC3DPAlgFunctor
    (NatIso.ofComponents (fun X ↦ c3dpAlgIsoOfEq
      (@toC3LAlgebra_toC3DPAlgebra X.carrier X.str).symm) (fun _ ↦ by ext _; rfl))
    (NatIso.ofComponents (fun X ↦ c3lAlgIsoOfEq
      (@toC3DPAlgebra_toC3LAlgebra X.carrier X.str)) (fun _ ↦ by ext _; rfl))

/-- Functor `C3DPAlg ⥤ C3MVAlg` induced by `C3DPAlgebra.toC3MVAlgebra`. -/
def c3dpAlgToC3MVAlgFunctor : C3DPAlg.{u} ⥤ C3MVAlg.{u} where
  obj X := @C3MVAlg.of X (C3DPAlgebra.toC3MVAlgebra X)
  map {X Y} f :=
    @C3MVAlg.ofHom X Y
      (C3DPAlgebra.toC3MVAlgebra X)
      (C3DPAlgebra.toC3MVAlgebra Y)
      (c3dpHomEquivC3MVHom X Y f)
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

/-- Functor `C3MVAlg ⥤ C3DPAlg` induced by `C3MVAlgebra.toC3DPAlgebra`. -/
def c3mvAlgToC3DPAlgFunctor : C3MVAlg.{u} ⥤ C3DPAlg.{u} where
  obj X := @C3DPAlg.of X (C3MVAlgebra.toC3DPAlgebra X)
  map {X Y} (g : C3MVHom X Y) :=
    let instX : C3DPAlgebra X := C3MVAlgebra.toC3DPAlgebra X
    let instY : C3DPAlgebra Y := C3MVAlgebra.toC3DPAlgebra Y
    @C3DPAlg.ofHom X Y instX instY
      (@C3DPHom.mk X Y instX instY g
        (fun a b ↦ by
          change g (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg a)
            (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg a) b)))) =
            MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg (g a))
              (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg (g a)) (g b))))
          simp)
        (fun a b ↦ by
          change g (MVAlgebra.mvAdd (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg a) b)) b) =
            MVAlgebra.mvAdd (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg (g a)) (g b))) (g b)
          simp)
        (fun a ↦ by
          change g (MVAlgebra.mvNeg (MVAlgebra.mvAdd a a)) =
            MVAlgebra.mvNeg (MVAlgebra.mvAdd (g a) (g a))
          simp)
        (fun a ↦ by
          change g (MVAlgebra.mvAdd (MVAlgebra.mvNeg a) (MVAlgebra.mvNeg a)) =
            MVAlgebra.mvAdd (MVAlgebra.mvNeg (g a)) (MVAlgebra.mvNeg (g a))
          simp)
        g.map_mvZero g.map_center
        (by change g (MVAlgebra.mvNeg MVAlgebra.mvZero) = MVAlgebra.mvNeg MVAlgebra.mvZero; simp))
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

/-- Categorical equivalence between `C3DPAlg` and `C3MVAlg`. -/
def c3dpAlgEquivC3MVAlg : C3DPAlg.{u} ≌ C3MVAlg.{u} :=
  CategoryTheory.Equivalence.mk c3dpAlgToC3MVAlgFunctor c3mvAlgToC3DPAlgFunctor
    (NatIso.ofComponents (fun X ↦ c3dpAlgIsoOfEq
      (@toC3MVAlgebra_toC3DPAlgebra X.carrier X.str).symm) (fun _ ↦ by ext _; rfl))
    (NatIso.ofComponents (fun X ↦ c3mvAlgIsoOfEq
      (@toC3DPAlgebra_toC3MVAlgebra X.carrier X.str)) (fun _ ↦ by ext _; rfl))

/-- Categorical equivalence between `B3SMAlg` and `BoolAlg`. -/
def b3smAlgEquivBoolAlg : B3SMAlg.{u} ≌ BoolAlg.{u} :=
  c3dpAlgEquivB3SMAlg.symm.trans boolAlgEquivC3DPAlg.symm

/-- Categorical equivalence between `C3LAlg` and `BoolAlg`. -/
def c3lAlgEquivBoolAlg : C3LAlg.{u} ≌ BoolAlg.{u} :=
  c3dpAlgEquivC3LAlg.symm.trans boolAlgEquivC3DPAlg.symm

/-- Categorical equivalence between `C3MVAlg` and `BoolAlg`. -/
def c3mvAlgEquivBoolAlg : C3MVAlg.{u} ≌ BoolAlg.{u} :=
  c3dpAlgEquivC3MVAlg.symm.trans boolAlgEquivC3DPAlg.symm

end Papers.arxiv_2402_12514
