module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Martsinkovsky, "The defect, the
   Malgrange functor, and linear control systems", arXiv:2403.13520 (v1),
   https://arxiv.org/abs/2403.13520v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Functor.KellySmallness
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Papers.arxiv_2403_13520.FinitelyPresentedFunctors

import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# The Defect of Arbitrary Additive Covariant Functors

This module formalizes the first half of Section 4 of Alex Martsinkovsky,
*The defect, the Malgrange functor, and linear control systems* (`arXiv:2403.13520v1`), working
over an arbitrary associative ring `Λ`:

* the contravariant Yoneda embedding `A ↦ (A, -)` and the forgetful functor `(Λ, -)`;
* the defect `w(F) := Nat(F, (Λ, -))` of an arbitrary covariant functor `F : ModuleCat Λ ⥤ Ab`,
  unconditional `v`-smallness `Small.{v} (defect F)` deduced via Kelly's criterion (ii)
  (`PaperLib.CategoryTheory.Functor.KellySmallness`) from the coseparator `ℚ / ℤ` of
  `AddCommGrpCat.{v}` and the right adjoint `Hom_ℤ(Λ, -)` of the forgetful functor `(Λ, -)`,
  the canonical left `Λ`-module structure on `w(F)` from the `(Λ, Λ)`-bimodule structure on `Λ`,
  and its representability and left-exactness as a contravariant additive functor `defectFunctor`;
* products of functors `(F, ∏ Fᵢ) ≃ ∏ (F, Fᵢ)` and conversion of coproducts to products by
  contravariant Yoneda `(∐ Aᵢ, -) ≅ ∏ (Aᵢ, -)`;
* the right-adjointness isomorphism `(F, (A, -)) ≃ Hom_Λ(A, w(F))` natural in `F` and `A`,
  and the Fisher Palmquist--Newell dual `F^*(A) = (F, (A, -))`;
* agreement of `w(F)` with Auslander's kernel defect `\ker f` on finitely presented covariant
  functors.

## Main declarations

* `Papers.arxiv_2403_13520.contraYonedaEmbedding`,
  `Papers.arxiv_2403_13520.forgetfulCovFunctor`: the contravariant Yoneda embedding
  `A ↦ (A, -)` and the forgetful functor `(Λ, -)`.
* `Papers.arxiv_2403_13520.mulRightRegularHom`: right multiplication on the left regular module
  `Λ`.
* `Papers.arxiv_2403_13520.coindFunctor`, `Papers.arxiv_2403_13520.forgetfulCovAdjCoind`,
  `Papers.arxiv_2403_13520.isCoseparator_uliftAddCircleRat`,
  `Papers.arxiv_2403_13520.small_defect`: right adjointness of `(Λ, -) ⊣ Hom_ℤ(Λ, -)`,
  coseparator `ℚ / ℤ` in `AddCommGrpCat.{v}`, and Kelly smallness `Small.{v} (defect F)`.
* `Papers.arxiv_2403_13520.defect`, `Papers.arxiv_2403_13520.defectModule`,
  `Papers.arxiv_2403_13520.defectFunctor`: the defect `w(F)` of an arbitrary covariant additive
  functor as a left-exact contravariant functor into left `Λ`-modules.
* `Papers.arxiv_2403_13520.natTransPiAddEquiv`,
  `Papers.arxiv_2403_13520.covYonedaSigmaIso`: natural transformations into a product of functors
  and preservation of products by contravariant Yoneda.
* `Papers.arxiv_2403_13520.defectYonedaAdjEquiv`,
  `Papers.arxiv_2403_13520.defectYonedaAdjEquiv_natural_left`,
  `Papers.arxiv_2403_13520.defectYonedaAdjEquiv_natural_right`: the right-adjointness
  isomorphism `(F, (A, -)) ≃ Hom_Λ(A, w(F))`, natural in `F` and `A`.
* `Papers.arxiv_2403_13520.fpNewellDual`, `Papers.arxiv_2403_13520.fpNewellDualNatIso`: the
  Fisher Palmquist--Newell dual `F^*(A) = (F, (A, -))` and its representability by `w(F)`.
* `Papers.arxiv_2403_13520.fpCovDefectLinearEquivDefect`: agreement of `w(F)` with Auslander's
  kernel defect `fpCovDefect f = \ker f` on finitely presented covariant functors.
* `Papers.arxiv_2403_13520.not_kelly_clause_iv_with_generator`: counterexample showing the
  literal generator hypothesis in Theorem 4.2(iv) is insufficient without a cogenerator.

## Source correspondence

Formalizes Section 4 (, lines 429–518) of
`main.tex` (`arXiv:2403.13520v1`):
* Contravariant Yoneda embedding & forgetful functor (lines 433–435): `contraYonedaEmbedding`,
  `forgetfulCovFunctor`.
* Definition 4.1 (`line 437`): `defect`.
* Theorem 4.2 (, lines 445–458):
  `PaperLib.CategoryTheory.Functor.KellySmallness`, applied unconditionally in `small_defect`
  via `forgetfulCovAdjCoind` and `isCoseparator_uliftAddCircleRat` (plus counterexample
  `not_kelly_clause_iv_with_generator` for literal clause `(iv)`).
* Lemma 4.3 (, lines 462–469): `defectModule`, `defectFunctor`,
  `instAdditiveDefectFunctor`, `instPreservesLimitsDefectFunctor`,
  `defectFunctor_exact_of_rightExact`.
* Lemma 4.4 (lines 473–475): `natTransPiAddEquiv`.
* Lemma 4.5 (lines 478–480): `covYonedaSigmaIso`.
* Proposition 4.6 (, `\eqref{D:r-adj}`, lines 484–500):
  `defectYonedaAdjEquiv`, `defectYonedaAdjEquiv_natural_left`,
  `defectYonedaAdjEquiv_natural_right`.
* Remark 4.8 (lines 502–506): `fpNewellDual`, `fpNewellDualIso`, `fpNewellDualNatIso`.
* Proposition 4.9 (lines 511–517): `fpCovDefectLinearEquivDefect`.

## Formalization Notes

Theorem 4.2(iv) (, `main.tex:454`) states that `L` has a generator and `G` has
a left adjoint; this is false as stated (`not_kelly_clause_iv_with_generator`) and requires `L` to
have a cogenerator (`CategoryTheory.small_natTrans_of_isCoseparator_of_rightAdjunction`). See
`README.md#formalization-notes`.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Papers.arxiv_2403_13520

section YonedaAndForgetful

/-- The contravariant Yoneda embedding `A ↦ (A, -)` sending a left `Λ`-module `A` to the
covariant representable functor `Hom_Λ(A, -)`. -/
abbrev contraYonedaEmbedding (Λ : Type u) [Ring Λ] :
    (ModuleCat.{v} Λ)ᵒᵖ ⥤ (ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) :=
  preadditiveCoyoneda

/-- The forgetful functor `(Λ, -)` from left `Λ`-modules to abelian groups, corepresented by
the left regular module `Λ`. -/
abbrev forgetfulCovFunctor (Λ : Type v) [Ring Λ] : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v} :=
  preadditiveCoyoneda.obj (op (ModuleCat.of Λ Λ))

/-- Right multiplication by `r : Λ` as an endomorphism of the left regular module `Λ`. -/
def mulRightRegularHom {Λ : Type v} [Ring Λ] (r : Λ) :
    ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ Λ :=
  ModuleCat.ofHom (LinearMap.mulRight Λ r)

@[simp]
theorem mulRightRegularHom_hom_apply {Λ : Type v} [Ring Λ] (r x : Λ) :
    (mulRightRegularHom r).hom x = x * r := by
  rfl

theorem mulRightRegularHom_one (Λ : Type v) [Ring Λ] :
    mulRightRegularHom (1 : Λ) = 𝟙 (ModuleCat.of Λ Λ) :=
  ModuleCat.hom_ext (LinearMap.ext fun (x : Λ) ↦ by
    rw [mulRightRegularHom_hom_apply]
    exact mul_one x)

theorem mulRightRegularHom_mul {Λ : Type v} [Ring Λ] (r s : Λ) :
    mulRightRegularHom (r * s) = mulRightRegularHom r ≫ mulRightRegularHom s :=
  ModuleCat.hom_ext (LinearMap.ext fun (x : Λ) ↦ by
    change (mulRightRegularHom (r * s)).hom x =
      (mulRightRegularHom s).hom ((mulRightRegularHom r).hom x)
    rw [mulRightRegularHom_hom_apply, mulRightRegularHom_hom_apply, mulRightRegularHom_hom_apply,
      mul_assoc])

theorem mulRightRegularHom_add {Λ : Type v} [Ring Λ] (r s : Λ) :
    mulRightRegularHom (r + s) = mulRightRegularHom r + mulRightRegularHom s :=
  ModuleCat.hom_ext (LinearMap.ext fun (x : Λ) ↦ by
    change (mulRightRegularHom (r + s)).hom x =
      (mulRightRegularHom r).hom x + (mulRightRegularHom s).hom x
    rw [mulRightRegularHom_hom_apply, mulRightRegularHom_hom_apply, mulRightRegularHom_hom_apply,
      mul_add])

theorem mulRightRegularHom_zero (Λ : Type v) [Ring Λ] :
    mulRightRegularHom (0 : Λ) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun (x : Λ) ↦ by
    rw [mulRightRegularHom_hom_apply]
    exact mul_zero x)

end YonedaAndForgetful

section DefectSmallness

/-- The defect `w(F) := Nat(F, (Λ, -))` of an arbitrary covariant additive functor
`F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}`, wrapped as a structure so its abelian group and
left `Λ`-module structures avoid polluting `F ⟶ forgetfulCovFunctor Λ` globally. -/
@[ext]
structure defect {Λ : Type v} [Ring Λ] (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) :
    Type (v + 1) where
  /-- The underlying natural transformation `F ⟶ (Λ, -)`. -/
  toNatTrans : F ⟶ forgetfulCovFunctor Λ

/-- Equivalence between `defect F` and `F ⟶ forgetfulCovFunctor Λ`. -/
@[expose] def defectEquivNatTrans {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) :
    defect F ≃ (F ⟶ forgetfulCovFunctor Λ) where
  toFun := defect.toNatTrans
  invFun := defect.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `AddCommGroup` structure on `defect F`, inherited from `F ⟶ (Λ, -)` while
routing `ℕ`- and `ℤ`-scalar actions through `mulRightRegularHom` so `Module ℤ` agrees
definitionally with `instModuleDefect`. -/
instance instAddCommGroupDefect {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) : AddCommGroup (defect F) where
  add α β := ⟨α.toNatTrans + β.toNatTrans⟩
  add_assoc α β γ := defect.ext (add_assoc α.toNatTrans β.toNatTrans γ.toNatTrans)
  zero := ⟨0⟩
  zero_add α := defect.ext (zero_add α.toNatTrans)
  add_zero α := defect.ext (add_zero α.toNatTrans)
  nsmul n α := ⟨α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom (n : Λ)).op⟩
  nsmul_zero α := defect.ext <| by
    change α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom ((0 : ℕ) : Λ)).op = 0
    rw [Nat.cast_zero, mulRightRegularHom_zero, op_zero, preadditiveCoyoneda.map_zero, comp_zero]
  nsmul_succ n α := defect.ext <| by
    change α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom ((n + 1 : ℕ) : Λ)).op =
      α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom (n : Λ)).op + α.toNatTrans
    ext V x
    refine ModuleCat.hom_ext (LinearMap.ext fun (r : Λ) ↦ ?_)
    change (α.toNatTrans.app V x).hom (r * ((n + 1 : ℕ) : Λ)) =
      (α.toNatTrans.app V x).hom (r * (n : Λ)) + (α.toNatTrans.app V x).hom r
    rw [Nat.cast_succ, mul_add, mul_one, map_add]
  neg α := ⟨-α.toNatTrans⟩
  sub α β := ⟨α.toNatTrans - β.toNatTrans⟩
  sub_eq_add_neg α β := defect.ext (sub_eq_add_neg α.toNatTrans β.toNatTrans)
  zsmul z α := ⟨α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom (z : Λ)).op⟩
  zsmul_zero' α := defect.ext <| by
    change α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom ((0 : ℤ) : Λ)).op = 0
    rw [Int.cast_zero, mulRightRegularHom_zero, op_zero, preadditiveCoyoneda.map_zero, comp_zero]
  zsmul_succ' n α := defect.ext <| by
    change α.toNatTrans ≫
        preadditiveCoyoneda.map (mulRightRegularHom (((n.succ : ℕ) : ℤ) : Λ)).op =
      α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom ((n : ℤ) : Λ)).op +
        α.toNatTrans
    ext V x
    refine ModuleCat.hom_ext (LinearMap.ext fun (r : Λ) ↦ ?_)
    change (α.toNatTrans.app V x).hom (r * (((n.succ : ℕ) : ℤ) : Λ)) =
      (α.toNatTrans.app V x).hom (r * ((n : ℤ) : Λ)) + (α.toNatTrans.app V x).hom r
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_succ, mul_add, mul_one, map_add]
  zsmul_neg' n α := defect.ext <| by
    change α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom (Int.negSucc n : Λ)).op =
      -(α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom (((n.succ : ℕ) : ℤ) : Λ)).op)
    ext V x
    refine ModuleCat.hom_ext (LinearMap.ext fun (r : Λ) ↦ ?_)
    change (α.toNatTrans.app V x).hom (r * (Int.negSucc n : Λ)) =
      -((α.toNatTrans.app V x).hom (r * (((n.succ : ℕ) : ℤ) : Λ)))
    rw [Int.cast_negSucc, Int.cast_natCast, mul_neg, map_neg]
  neg_add_cancel α := defect.ext (neg_add_cancel α.toNatTrans)
  add_comm α β := defect.ext (add_comm α.toNatTrans β.toNatTrans)

@[simp]
theorem defect_zero_toNatTrans {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) :
    (0 : defect F).toNatTrans = 0 :=
  rfl

@[simp]
theorem defect_add_toNatTrans {Λ : Type v} [Ring Λ]
    {F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}} (α β : defect F) :
    (α + β).toNatTrans = α.toNatTrans + β.toNatTrans :=
  rfl

@[simp]
theorem defect_neg_toNatTrans {Λ : Type v} [Ring Λ]
    {F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}} (α : defect F) :
    (-α).toNatTrans = -α.toNatTrans :=
  rfl

@[simp]
theorem defect_sub_toNatTrans {Λ : Type v} [Ring Λ]
    {F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}} (α β : defect F) :
    (α - β).toNatTrans = α.toNatTrans - β.toNatTrans :=
  rfl

/-- Additive equivalence between `defect F` and `F ⟶ forgetfulCovFunctor Λ`. -/
@[expose] def defectAddEquivNatTrans {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) :
    defect F ≃+ (F ⟶ forgetfulCovFunctor Λ) where
  toEquiv := defectEquivNatTrans F
  map_add' _ _ := rfl

@[simp]
theorem defectAddEquivNatTrans_apply {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) (α : defect F) :
    defectAddEquivNatTrans F α = α.toNatTrans :=
  rfl

@[simp]
theorem defectAddEquivNatTrans_symm_apply {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) (α : F ⟶ forgetfulCovFunctor Λ) :
    (defectAddEquivNatTrans F).symm α = defect.mk α :=
  rfl

/-- Wrapper carrying the left `Λ`-module structure on `AddMonoidHom Λ A` defined by
`(r • φ) x = φ (x * r)`. -/
@[ext]
structure CoindModule (Λ : Type v) [Ring Λ] (A : Type v) [AddCommGroup A] where
  /-- The underlying additive homomorphism `Λ →+ A`. -/
  toAddMonoidHom : Λ →+ A

/-- Equivalence between `CoindModule Λ A` and `Λ →+ A`. -/
@[expose] def coindModuleEquiv (Λ : Type v) [Ring Λ] (A : Type v) [AddCommGroup A] :
    CoindModule Λ A ≃ (Λ →+ A) where
  toFun := CoindModule.toAddMonoidHom
  invFun := CoindModule.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroupCoindModule {Λ : Type v} [Ring Λ]
    {A : Type v} [AddCommGroup A] : AddCommGroup (CoindModule Λ A) :=
  (coindModuleEquiv Λ A).addCommGroup

@[simp]
theorem coindModule_zero_toAddMonoidHom {Λ : Type v} [Ring Λ] {A : Type v} [AddCommGroup A] :
    (0 : CoindModule Λ A).toAddMonoidHom = 0 := by
  rfl

@[simp]
theorem coindModule_add_toAddMonoidHom {Λ : Type v} [Ring Λ] {A : Type v} [AddCommGroup A]
    (f g : CoindModule Λ A) :
    (f + g).toAddMonoidHom = f.toAddMonoidHom + g.toAddMonoidHom := by
  rfl

instance instModuleCoindModule {Λ : Type v} [Ring Λ] {A : Type v} [AddCommGroup A] :
    Module Λ (CoindModule Λ A) where
  smul r f := ⟨{
    toFun := fun x ↦ f.toAddMonoidHom (x * r)
    map_zero' := by simp
    map_add' := fun x y ↦ by simp [add_mul] }⟩
  one_smul f := CoindModule.ext (AddMonoidHom.ext fun x ↦ by
    change f.toAddMonoidHom (x * 1) = f.toAddMonoidHom x
    rw [mul_one])
  mul_smul r s f := CoindModule.ext (AddMonoidHom.ext fun x ↦ by
    change f.toAddMonoidHom (x * (r * s)) = f.toAddMonoidHom (x * r * s)
    rw [mul_assoc])
  smul_zero r := CoindModule.ext (AddMonoidHom.ext fun x ↦ by
    change (0 : CoindModule Λ A).toAddMonoidHom (x * r) = (0 : CoindModule Λ A).toAddMonoidHom x
    simp [coindModule_zero_toAddMonoidHom])
  smul_add r f g := CoindModule.ext (AddMonoidHom.ext fun x ↦ by
    change (f + g).toAddMonoidHom (x * r) =
      (⟨{ toFun := fun y ↦ f.toAddMonoidHom (y * r), map_zero' := _, map_add' := _ }⟩ +
        ⟨{ toFun := fun y ↦ g.toAddMonoidHom (y * r), map_zero' := _, map_add' := _ }⟩ :
          CoindModule Λ A).toAddMonoidHom x
    simp [coindModule_add_toAddMonoidHom])
  add_smul r s f := CoindModule.ext (AddMonoidHom.ext fun x ↦ by
    change f.toAddMonoidHom (x * (r + s)) =
      (⟨{ toFun := fun y ↦ f.toAddMonoidHom (y * r), map_zero' := _, map_add' := _ }⟩ +
        ⟨{ toFun := fun y ↦ f.toAddMonoidHom (y * s), map_zero' := _, map_add' := _ }⟩ :
          CoindModule Λ A).toAddMonoidHom x
    simp [coindModule_add_toAddMonoidHom, mul_add])
  zero_smul f := CoindModule.ext (AddMonoidHom.ext fun x ↦ by
    change f.toAddMonoidHom (x * 0) = (0 : CoindModule Λ A).toAddMonoidHom x
    simp [coindModule_zero_toAddMonoidHom])

@[simp]
theorem coindModule_smul_apply {Λ : Type v} [Ring Λ] {A : Type v} [AddCommGroup A]
    (r : Λ) (f : CoindModule Λ A) (x : Λ) :
    (r • f).toAddMonoidHom x = f.toAddMonoidHom (x * r) := by
  rfl

/-- The coinduction functor `A ↦ Hom_ℤ(Λ, A)` from `AddCommGrpCat.{v}` to `ModuleCat.{v} Λ`,
right adjoint to the forgetful functor `(Λ, -)`. -/
@[expose] def coindFunctor (Λ : Type v) [Ring Λ] : AddCommGrpCat.{v} ⥤ ModuleCat.{v} Λ where
  obj A := ModuleCat.of Λ (CoindModule Λ A)
  map u := ModuleCat.ofHom
    { toFun := fun f ↦ ⟨u.hom.comp f.toAddMonoidHom⟩
      map_add' := fun f g ↦ CoindModule.ext (AddMonoidHom.ext fun x ↦ by
        simp [coindModule_add_toAddMonoidHom, map_add])
      map_smul' := fun r f ↦ CoindModule.ext (AddMonoidHom.ext fun x ↦ by
        simp [coindModule_smul_apply]) }
  map_id _ :=
    ModuleCat.hom_ext (LinearMap.ext fun _ ↦ CoindModule.ext (AddMonoidHom.ext fun _ ↦ rfl))
  map_comp _ _ :=
    ModuleCat.hom_ext (LinearMap.ext fun _ ↦ CoindModule.ext (AddMonoidHom.ext fun _ ↦ rfl))

@[simp]
theorem coindFunctor_obj {Λ : Type v} [Ring Λ] (A : AddCommGrpCat.{v}) :
    (coindFunctor Λ).obj A = ModuleCat.of Λ (CoindModule Λ A) :=
  rfl

private def spanElem {Λ : Type v} [Ring Λ] (M : ModuleCat.{v} Λ) (m : M) :
    (forgetfulCovFunctor Λ).obj M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m)

private theorem spanElem_zero {Λ : Type v} [Ring Λ] (M : ModuleCat.{v} Λ) :
    spanElem M 0 = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun (x : Λ) ↦ by
    change x • (0 : M) = 0
    exact smul_zero x)

private theorem spanElem_add {Λ : Type v} [Ring Λ] (M : ModuleCat.{v} Λ) (m₁ m₂ : M) :
    spanElem M (m₁ + m₂) = spanElem M m₁ + spanElem M m₂ :=
  ModuleCat.hom_ext (LinearMap.ext fun (x : Λ) ↦ by
    change x • (m₁ + m₂) = x • m₁ + x • m₂
    exact smul_add x m₁ m₂)

/-- The forgetful functor `(Λ, -)` is left adjoint to the coinduction functor `Hom_ℤ(Λ, -)`. -/
def forgetfulCovAdjCoind (Λ : Type v) [Ring Λ] :
    forgetfulCovFunctor Λ ⊣ coindFunctor Λ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M A ↦
        { toFun := fun φ ↦ ModuleCat.ofHom
            { toFun := fun m ↦ (⟨{
                toFun := fun r ↦ φ.hom (spanElem M (r • m))
                map_zero' := by rw [zero_smul, spanElem_zero, map_zero]
                map_add' := fun r s ↦ by rw [add_smul, spanElem_add, map_add] }⟩ :
                CoindModule Λ A)
              map_add' := fun m₁ m₂ ↦ CoindModule.ext (AddMonoidHom.ext fun r ↦ by
                rw [coindModule_add_toAddMonoidHom]
                change φ.hom (spanElem M (r • (m₁ + m₂))) =
                  φ.hom (spanElem M (r • m₁)) + φ.hom (spanElem M (r • m₂))
                rw [smul_add, spanElem_add, map_add])
              map_smul' := fun s m ↦ CoindModule.ext (AddMonoidHom.ext fun r ↦ by
                rw [RingHom.id_apply, coindModule_smul_apply]
                change φ.hom (spanElem M (r • (s • m))) = φ.hom (spanElem M ((r * s) • m))
                rw [mul_smul]) }
          invFun := fun ψ ↦ AddCommGrpCat.ofHom
            { toFun := fun g ↦ (ψ.hom (g.hom 1)).toAddMonoidHom 1
              map_zero' := by
                have h0 : (ψ.hom (0 : M) : CoindModule Λ A) = 0 := map_zero ψ.hom
                change (ψ.hom (0 : M) : CoindModule Λ A).toAddMonoidHom 1 = 0
                rw [h0]
                rfl
              map_add' := fun g₁ g₂ ↦ by
                let x₁ : CoindModule Λ A := ψ.hom (g₁.hom 1)
                let x₂ : CoindModule Λ A := ψ.hom (g₂.hom 1)
                change (ψ.hom ((g₁ + g₂).hom 1) : CoindModule Λ A).toAddMonoidHom 1 =
                  x₁.toAddMonoidHom 1 + x₂.toAddMonoidHom 1
                have hadd : (g₁ + g₂).hom 1 = g₁.hom 1 + g₂.hom 1 := rfl
                rw [hadd, map_add]
                change (x₁ + x₂).toAddMonoidHom 1 = x₁.toAddMonoidHom 1 + x₂.toAddMonoidHom 1
                rw [coindModule_add_toAddMonoidHom]
                rfl }
          left_inv := fun φ ↦ by
            ext g
            have hg : spanElem M ((1 : Λ) • g.hom 1) = g :=
              ModuleCat.hom_ext (LinearMap.ext fun r ↦ by
                simp only [one_smul, spanElem, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
                change r • g.hom 1 = g.hom r
                rw [← LinearMap.map_smul_of_tower, smul_eq_mul, mul_one])
            exact congrArg φ.hom hg
          right_inv := fun ψ ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦
            CoindModule.ext (AddMonoidHom.ext fun r ↦ by
              let f : M →ₗ[Λ] CoindModule Λ A := ψ.hom
              change (f ((1 : Λ) • (r • m))).toAddMonoidHom 1 = (f m).toAddMonoidHom r
              rw [one_smul, map_smul, coindModule_smul_apply, one_mul])) }
      homEquiv_naturality_left_symm := fun f g ↦ by
        ext h
        change (g.hom (f.hom (h.hom 1))).toAddMonoidHom 1 =
          (g.hom ((h ≫ f).hom 1)).toAddMonoidHom 1
        rfl
      homEquiv_naturality_right := fun f g ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦
        CoindModule.ext (AddMonoidHom.ext fun r ↦ rfl)) }

/-- The universe-lifted circle group `ULift.{v} (AddCircle (1 : ℚ))` is a coseparator in
`AddCommGrpCat.{v}`. -/
theorem isCoseparator_uliftAddCircleRat :
    IsCoseparator (AddCommGrpCat.of (ULift.{v} (AddCircle (1 : ℚ)))) := by
  refine (isCoseparator_def _).2 fun X Y f g hfg ↦ ?_
  ext x
  refine sub_eq_zero.mp (CharacterModule.eq_zero_of_character_apply fun c ↦ ?_)
  let h : Y ⟶ AddCommGrpCat.of (ULift.{v} (AddCircle (1 : ℚ))) :=
    AddCommGrpCat.ofHom
      { toFun := fun y ↦ ULift.up (c y)
        map_zero' := by rw [map_zero]; rfl
        map_add' := fun y₁ y₂ ↦ by rw [map_add]; rfl }
  have heq : (f ≫ h).hom x = (g ≫ h).hom x :=
    congrArg (fun k : X ⟶ _ ↦ k.hom x) (hfg h)
  have hc : c (f.hom x) = c (g.hom x) := congrArg ULift.down heq
  rw [map_sub, hc, sub_self]

/-- For every associative ring `Λ` and every covariant functor
`F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}`, the defect `w(F) = Nat(F, (Λ, -))` is `v`-small. -/
theorem small_defect {Λ : Type v} [Ring Λ] (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) :
    Small.{v} (defect F) := by
  have hsmall : Small.{v} (F ⟶ forgetfulCovFunctor Λ) :=
    CategoryTheory.small_natTrans_of_isCoseparator_of_adjunction
      isCoseparator_uliftAddCircleRat (forgetfulCovAdjCoind Λ)
  exact small_of_injective (f := defect.toNatTrans) (fun _ _ h ↦ defect.ext h)

end DefectSmallness

section DefectFunctor

private theorem preadditiveCoyoneda_map_add {Λ : Type v} [Ring Λ]
    {A B : (ModuleCat.{v} Λ)ᵒᵖ} (f g : A ⟶ B) :
    preadditiveCoyoneda.map (f + g) = preadditiveCoyoneda.map f + preadditiveCoyoneda.map g := by
  ext V u
  exact Preadditive.add_comp _ _ _ f.unop g.unop u

/-- The canonical left `Λ`-module structure on `defect F = Nat(F, (Λ, -))`, induced by right
multiplication on the left regular module `Λ`. -/
instance instModuleDefect {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) : Module Λ (defect F) where
  smul r α := ⟨α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom r).op⟩
  one_smul α := defect.ext <| by
    change α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom (1 : Λ)).op = α.toNatTrans
    rw [mulRightRegularHom_one, op_id, preadditiveCoyoneda.map_id, Category.comp_id]
  mul_smul r s α := defect.ext <| by
    change α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom (r * s)).op =
      (α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom s).op) ≫
        preadditiveCoyoneda.map (mulRightRegularHom r).op
    rw [mulRightRegularHom_mul, op_comp, preadditiveCoyoneda.map_comp, Category.assoc]
  smul_zero _ := defect.ext <| zero_comp
  smul_add _ α β := defect.ext <| by
    change (α.toNatTrans + β.toNatTrans) ≫ _ = _
    exact Preadditive.add_comp _ _ _ _ _ _
  add_smul r s α := defect.ext <| by
    change α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom (r + s)).op =
      α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom r).op +
        α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom s).op
    rw [mulRightRegularHom_add, op_add, preadditiveCoyoneda_map_add, Preadditive.comp_add]
  zero_smul α := defect.ext <| by
    change α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom (0 : Λ)).op = 0
    rw [mulRightRegularHom_zero, op_zero, preadditiveCoyoneda.map_zero, comp_zero]

theorem defect_smul_toNatTrans {Λ : Type v} [Ring Λ]
    {F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}} (r : Λ) (α : defect F) :
    (r • α).toNatTrans = α.toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom r).op :=
  rfl

@[simp]
theorem defect_smul_app_apply_hom {Λ : Type v} [Ring Λ]
    {F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}} (r : Λ) (α : defect F)
    (V : ModuleCat.{v} Λ) (x : F.obj V) (y : Λ) :
    (((r • α).toNatTrans.app V x).hom) y = ((α.toNatTrans.app V x).hom) (y * r) := by
  rfl

/-- The defect of a covariant functor `F`, bundled as a left `Λ`-module. -/
abbrev defectModule (Λ : Type v) [Ring Λ] (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) :
    ModuleCat.{v + 1} Λ := ModuleCat.of Λ (defect F)

/-- The defect as a contravariant functor from `(ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v})` to
left `Λ`-modules, represented by the forgetful functor `(Λ, -)`. -/
@[expose] def defectFunctor (Λ : Type v) [Ring Λ] :
    (ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v})ᵒᵖ ⥤ ModuleCat.{v + 1} Λ where
  obj F := defectModule Λ F.unop
  map η := ModuleCat.ofHom
    { toFun := fun α ↦ ⟨η.unop ≫ α.toNatTrans⟩
      map_add' := fun _ _ ↦ defect.ext <| Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun r α ↦ defect.ext <| Category.assoc η.unop α.toNatTrans
        (preadditiveCoyoneda.map (mulRightRegularHom r).op) }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun α ↦ defect.ext <| Category.id_comp α.toNatTrans)
  map_comp η θ := ModuleCat.hom_ext (LinearMap.ext fun α ↦
    defect.ext <| Category.assoc θ.unop η.unop α.toNatTrans)

theorem defectFunctor_obj {Λ : Type v} [Ring Λ]
    (F : (ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v})ᵒᵖ) :
    (defectFunctor Λ).obj F = defectModule Λ F.unop :=
  rfl

@[simp]
theorem defectFunctor_map_apply_toNatTrans {Λ : Type v} [Ring Λ]
    {F G : (ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v})ᵒᵖ} (η : F ⟶ G) (α : defect F.unop) :
    ((defectFunctor Λ).map η α).toNatTrans = η.unop ≫ α.toNatTrans :=
  rfl

instance instAdditiveDefectFunctor (Λ : Type v) [Ring Λ] : (defectFunctor Λ).Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun α ↦
    defect.ext <| Preadditive.add_comp _ _ _ _ _ α.toNatTrans)

/-- The contravariant defect functor preserves all limits (in particular, is left-exact), as its
underlying set-valued functor is represented by the forgetful functor. -/
instance instPreservesLimitsDefectFunctor (Λ : Type v) [Ring Λ] :
    PreservesLimits (defectFunctor Λ) := by
  have hiso : defectFunctor Λ ⋙ forget (ModuleCat.{v + 1} Λ) ≅
      yoneda.obj (forgetfulCovFunctor Λ) :=
    NatIso.ofComponents
      (fun F ↦ (defectEquivNatTrans F.unop).toIso)
      (fun _ ↦ rfl)
  have hpres : PreservesLimits (defectFunctor Λ ⋙ forget (ModuleCat.{v + 1} Λ)) :=
    preservesLimits_of_natIso hiso.symm
  exact preservesLimits_of_reflects_of_preserves (defectFunctor Λ)
    (forget (ModuleCat.{v + 1} Λ))

instance instPreservesFiniteLimitsDefectFunctor (Λ : Type v) [Ring Λ] :
    PreservesFiniteLimits (defectFunctor Λ) := inferInstance

/-- Exactness of `defectFunctor Λ` on right-exact sequences of functors: if
`F₁ ⟶[f] F₂ ⟶[g] F₃ ⟶ 0` is exact in `ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}`, then
`0 ⟶ defectModule Λ F₃ ⟶ defectModule Λ F₂ ⟶ defectModule Λ F₁` is exact in
`ModuleCat.{v + 1} Λ`. -/
theorem defectFunctor_exact_of_rightExact (Λ : Type v) [Ring Λ]
    {F₁ F₂ F₃ : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}}
    {f : F₁ ⟶ F₂} {g : F₂ ⟶ F₃} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).Exact) [Epi g] :
    Mono ((defectFunctor Λ).map g.op) ∧
      ((ShortComplex.mk ((defectFunctor Λ).map g.op) ((defectFunctor Λ).map f.op)
        (by rw [← Functor.map_comp, ← op_comp, hfg, op_zero, Functor.map_zero])).Exact) := by
  have hcok : IsColimit (CokernelCofork.ofπ g hfg) := hS.gIsCokernel
  refine ⟨?_, ?_⟩
  · rw [ModuleCat.mono_iff_injective]
    intro α β h
    have hnat : g ≫ α.toNatTrans = g ≫ β.toNatTrans :=
      congrArg defect.toNatTrans h
    exact defect.ext ((cancel_epi g).mp hnat)
  · have hfac : ∀ {W : ModuleCat.{v + 1} Λ} (u : W ⟶ defectModule Λ F₂)
        (hu : u ≫ (defectFunctor Λ).map f.op = 0) (x : W),
        g ≫ hcok.desc (CokernelCofork.ofπ (u.hom x).toNatTrans
          (congrArg defect.toNatTrans (ConcreteCategory.congr_hom hu x))) =
          (u.hom x).toNatTrans :=
      fun u hu x ↦ hcok.fac
        (CokernelCofork.ofπ (u.hom x).toNatTrans
          (congrArg defect.toNatTrans (ConcreteCategory.congr_hom hu x)))
        WalkingParallelPair.one
    let T : ShortComplex (ModuleCat.{v + 1} Λ) :=
      ShortComplex.mk ((defectFunctor Λ).map g.op) ((defectFunctor Λ).map f.op)
        (by rw [← Functor.map_comp, ← op_comp, hfg, op_zero, Functor.map_zero])
    exact ShortComplex.exact_of_f_is_kernel T (KernelFork.IsLimit.ofι T.f T.zero
      (fun {W} u hu ↦ ModuleCat.ofHom
        { toFun := fun x ↦
            ⟨hcok.desc (CokernelCofork.ofπ (u.hom x).toNatTrans
              (congrArg defect.toNatTrans (ConcreteCategory.congr_hom hu x)))⟩
          map_add' := fun x y ↦ defect.ext <| Cofork.IsColimit.hom_ext hcok (by
            let d : W → defect F₃ := fun z ↦
              ⟨hcok.desc (CokernelCofork.ofπ ((u.hom z : defect F₂)).toNatTrans
                (congrArg defect.toNatTrans (ConcreteCategory.congr_hom hu z)))⟩
            change g ≫ (d (x + y)).toNatTrans = g ≫ (d x + d y).toNatTrans
            rw [defect_add_toNatTrans, Preadditive.comp_add]
            have hx := hfac u hu x
            have hy := hfac u hu y
            have hxy := hfac u hu (x + y)
            change g ≫ (d x).toNatTrans = (u.hom x : defect F₂).toNatTrans at hx
            change g ≫ (d y).toNatTrans = (u.hom y : defect F₂).toNatTrans at hy
            change g ≫ (d (x + y)).toNatTrans = (u.hom (x + y) : defect F₂).toNatTrans at hxy
            rw [hxy, hx, hy]
            exact congrArg defect.toNatTrans (map_add u.hom x y))
          map_smul' := fun r x ↦ defect.ext <| Cofork.IsColimit.hom_ext hcok (by
            let d : W → defect F₃ := fun z ↦
              ⟨hcok.desc (CokernelCofork.ofπ ((u.hom z : defect F₂)).toNatTrans
                (congrArg defect.toNatTrans (ConcreteCategory.congr_hom hu z)))⟩
            change g ≫ (d (r • x)).toNatTrans = g ≫ (r • d x).toNatTrans
            have hx := hfac u hu x
            have hrx := hfac u hu (r • x)
            change g ≫ (d x).toNatTrans = (u.hom x : defect F₂).toNatTrans at hx
            change g ≫ (d (r • x)).toNatTrans = (u.hom (r • x) : defect F₂).toNatTrans at hrx
            have hsmul : g ≫ (r • d x).toNatTrans = (r • (u.hom x : defect F₂)).toNatTrans := by
              change g ≫ ((d x).toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom r).op) =
                (u.hom x : defect F₂).toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom r).op
              rw [← Category.assoc, hx]
            rw [hrx, hsmul]
            exact congrArg defect.toNatTrans (map_smul u.hom r x)) })
      (fun {W} u hu ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ defect.ext <| hfac u hu x))
      (fun {W} u hu m hm ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
        defect.ext <| Cofork.IsColimit.hom_ext hcok (by
          change g ≫ (m.hom x).toNatTrans =
            g ≫ hcok.desc (CokernelCofork.ofπ (u.hom x).toNatTrans
              (congrArg defect.toNatTrans (ConcreteCategory.congr_hom hu x)))
          exact (congrArg defect.toNatTrans (ConcreteCategory.congr_hom hm x)).trans
            (hfac u hu x).symm))))

end DefectFunctor

section ProductsAndCoproducts

/-- Natural transformations into a product of functors `∏ᶜ Fi` correspond additively to families
of natural transformations into each `Fi i`. -/
noncomputable def natTransPiAddEquiv {Λ : Type u} [Ring Λ] {ι : Type w}
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v})
    (Fi : ι → ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) [HasProduct Fi] :
    (F ⟶ ∏ᶜ Fi) ≃+ ∀ i, (F ⟶ Fi i) where
  toFun α i := α ≫ Pi.π Fi i
  invFun g := Pi.lift g
  left_inv α := Pi.hom_ext _ _ fun i ↦ limit.lift_π (Fan.mk _ fun j ↦ α ≫ Pi.π Fi j) ⟨i⟩
  right_inv g := funext fun i ↦ limit.lift_π (Fan.mk _ g) ⟨i⟩
  map_add' α β := funext fun i ↦ Preadditive.add_comp _ _ _ α β (Pi.π Fi i)

@[simp]
theorem natTransPiAddEquiv_apply {Λ : Type u} [Ring Λ] {ι : Type w}
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v})
    (Fi : ι → ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) [HasProduct Fi]
    (α : F ⟶ ∏ᶜ Fi) (i : ι) :
    natTransPiAddEquiv F Fi α i = α ≫ Pi.π Fi i := by
  rfl

theorem natTransPiAddEquiv_symm_apply {Λ : Type u} [Ring Λ] {ι : Type w}
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v})
    (Fi : ι → ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) [HasProduct Fi]
    (g : ∀ i, (F ⟶ Fi i)) :
    (natTransPiAddEquiv F Fi).symm g = Pi.lift g := by
  rfl

/-- The contravariant Yoneda embedding converts coproducts of modules into products in the
functor category: `Hom_Λ(∐ Aᵢ, -) ≅ ∏ᶜ Hom_Λ(Aᵢ, -)`. -/
noncomputable def covYonedaSigmaIso {Λ : Type u} [Ring Λ] {ι : Type w}
    (Ai : ι → ModuleCat.{v} Λ) [HasCoproduct Ai]
    [HasProduct fun i ↦ preadditiveCoyoneda.obj (op (Ai i))] :
    preadditiveCoyoneda.obj (op (∐ Ai)) ≅
      ∏ᶜ (fun i ↦ preadditiveCoyoneda.obj (op (Ai i))) where
  hom := Pi.lift fun i ↦ preadditiveCoyoneda.map (Sigma.ι Ai i).op
  inv :=
    { app := fun V ↦
        let proj (x : (∏ᶜ fun j ↦ preadditiveCoyoneda.obj (op (Ai j))).obj V) (i : ι) :
            Ai i ⟶ V :=
          (Pi.π (fun j ↦ preadditiveCoyoneda.obj (op (Ai j))) i).app V x
        AddCommGrpCat.ofHom
          { toFun := fun x ↦ (Sigma.desc (proj x) : ∐ Ai ⟶ V)
            map_zero' := Sigma.hom_ext _ _ fun i ↦ by
              have h0 : proj 0 i = 0 := map_zero _
              change Sigma.ι Ai i ≫ Sigma.desc (proj 0) = Sigma.ι Ai i ≫ (0 : ∐ Ai ⟶ V)
              rw [Sigma.ι_comp_desc, h0, comp_zero]
            map_add' := fun x y ↦ Sigma.hom_ext _ _ fun i ↦ by
              have hadd : proj (x + y) i = proj x i + proj y i := map_add _ x y
              change Sigma.ι Ai i ≫ Sigma.desc (proj (x + y)) =
                Sigma.ι Ai i ≫ (Sigma.desc (proj x) + Sigma.desc (proj y))
              rw [Sigma.ι_comp_desc, Preadditive.comp_add, Sigma.ι_comp_desc, Sigma.ι_comp_desc,
                hadd] }
      naturality := fun V W u ↦ by
        ext x
        refine Sigma.hom_ext _ _ fun i ↦ ?_
        have hnat := ConcreteCategory.congr_hom ((Pi.π (fun j ↦
          preadditiveCoyoneda.obj (op (Ai j))) i).naturality u) x
        let pW : ∀ j, Ai j ⟶ W := fun j ↦
          ((Pi.π (fun k ↦ preadditiveCoyoneda.obj (op (Ai k))) j).app W)
            ((∏ᶜ fun k ↦ preadditiveCoyoneda.obj (op (Ai k))).map u x)
        let pV : ∀ j, Ai j ⟶ V := fun j ↦
          ((Pi.π (fun k ↦ preadditiveCoyoneda.obj (op (Ai k))) j).app V) x
        change Sigma.ι Ai i ≫ Sigma.desc pW = Sigma.ι Ai i ≫ (Sigma.desc pV ≫ u)
        rw [Sigma.ι_comp_desc pW i, ← Category.assoc, Sigma.ι_comp_desc pV i]
        exact hnat }
  hom_inv_id := by
    ext V f
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    let p : ∀ j, Ai j ⟶ V := fun j ↦
      ((Pi.π (fun k ↦ preadditiveCoyoneda.obj (op (Ai k))) j).app V)
        ((Pi.lift fun k ↦ preadditiveCoyoneda.map (Sigma.ι Ai k).op).app V f)
    change Sigma.ι Ai i ≫ Sigma.desc p = Sigma.ι Ai i ≫ f
    rw [Sigma.ι_comp_desc p i]
    have hpi : ((Pi.lift fun j ↦ preadditiveCoyoneda.map (Sigma.ι Ai j).op) ≫
        Pi.π (fun j ↦ preadditiveCoyoneda.obj (op (Ai j))) i).app V f =
        Sigma.ι Ai i ≫ f := by
      rw [limit.lift_π]
      rfl
    exact hpi
  inv_hom_id := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    ext V x
    rw [Category.assoc, limit.lift_π]
    let p : ∀ j, Ai j ⟶ V := fun j ↦
      ((Pi.π (fun k ↦ preadditiveCoyoneda.obj (op (Ai k))) j).app V) x
    change Sigma.ι Ai i ≫ Sigma.desc p = p i
    exact Sigma.ι_comp_desc p i

end ProductsAndCoproducts

section Adjunction

/-- Right-adjointness of the defect and the contravariant Yoneda embedding:
`(F, (A, -)) ≃+ Hom_Λ(A, w(F))` for every covariant functor `F` and left `Λ`-module `A`. -/
def defectYonedaAdjEquiv {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) (A : ModuleCat.{v} Λ) :
    (F ⟶ preadditiveCoyoneda.obj (op A)) ≃+ (A →ₗ[Λ] defect F) where
  toFun η :=
    { toFun := fun a ↦
        ⟨η ≫ preadditiveCoyoneda.map (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A a)).op⟩
      map_add' := fun a₁ a₂ ↦ defect.ext <| by
        have h : (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (a₁ + a₂)) :
            ModuleCat.of Λ Λ ⟶ A) =
            ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A a₁) +
              ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A a₂) :=
          ModuleCat.hom_ext (LinearMap.ext fun r ↦ by simp [smul_add])
        change η ≫ preadditiveCoyoneda.map _ = η ≫ preadditiveCoyoneda.map _ +
          η ≫ preadditiveCoyoneda.map _
        rw [h, op_add, preadditiveCoyoneda_map_add, Preadditive.comp_add]
      map_smul' := fun c a ↦ defect.ext <| by
        ext V x
        refine ModuleCat.hom_ext (LinearMap.ext fun (r : Λ) ↦ ?_)
        change (η.app V x).hom (r • (c • a)) = (η.app V x).hom ((r * c) • a)
        rw [mul_smul] }
  invFun ψ :=
    { app := fun V ↦ AddCommGrpCat.ofHom
        { toFun := fun x ↦ ModuleCat.ofHom
            { toFun := fun a ↦ ((ψ a).toNatTrans.app V x).hom 1
              map_add' := fun a₁ a₂ ↦ by
                rw [map_add]
                rfl
              map_smul' := fun c a ↦ by
                have h1 : ((ψ (c • a)).toNatTrans.app V x).hom 1 =
                    ((ψ a).toNatTrans.app V x).hom (1 * c) := by
                  rw [map_smul]
                  rfl
                change ((ψ (c • a)).toNatTrans.app V x).hom 1 =
                  c • ((ψ a).toNatTrans.app V x).hom 1
                rw [h1, one_mul]
                have h2 : ((ψ a).toNatTrans.app V x).hom (c • (1 : Λ)) =
                    c • ((ψ a).toNatTrans.app V x).hom 1 :=
                  LinearMap.map_smul_of_tower ((ψ a).toNatTrans.app V x).hom c 1
                simpa [smul_eq_mul, mul_one] using h2 }
          map_zero' := ModuleCat.hom_ext (LinearMap.ext fun a ↦ by
            change ((ψ a).toNatTrans.app V 0).hom 1 = 0
            rw [map_zero]
            rfl)
          map_add' := fun x₁ x₂ ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦ by
            change ((ψ a).toNatTrans.app V (x₁ + x₂)).hom 1 =
              ((ψ a).toNatTrans.app V x₁).hom 1 + ((ψ a).toNatTrans.app V x₂).hom 1
            rw [map_add]
            rfl) }
      naturality := fun V W u ↦ by
        ext x
        refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
        have hnat := ConcreteCategory.congr_hom ((ψ a).toNatTrans.naturality u) x
        exact congrArg (fun g : ModuleCat.of Λ Λ ⟶ W ↦ g.hom 1) hnat }
  left_inv η := by
    ext V x
    refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
    change (η.app V x).hom ((1 : Λ) • a) = (η.app V x).hom a
    rw [one_smul]
  right_inv ψ := by
    refine LinearMap.ext fun a ↦ defect.ext <| ?_
    ext V x
    refine ModuleCat.hom_ext (LinearMap.ext fun (r : Λ) ↦ ?_)
    change ((ψ (r • a)).toNatTrans.app V x).hom 1 = ((ψ a).toNatTrans.app V x).hom r
    rw [map_smul]
    change ((ψ a).toNatTrans.app V x).hom (1 * r) = ((ψ a).toNatTrans.app V x).hom r
    rw [one_mul]
  map_add' _ _ := LinearMap.ext fun _ ↦ defect.ext rfl

@[simp]
theorem defectYonedaAdjEquiv_apply_app_apply_hom {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) (A : ModuleCat.{v} Λ)
    (η : F ⟶ preadditiveCoyoneda.obj (op A)) (a : A) (V : ModuleCat.{v} Λ)
    (x : F.obj V) (r : Λ) :
    ((defectYonedaAdjEquiv F A η a).toNatTrans.app V x).hom r = (η.app V x).hom (r • a) := by
  rfl

@[simp]
theorem defectYonedaAdjEquiv_symm_apply_app_apply_hom {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) (A : ModuleCat.{v} Λ)
    (ψ : A →ₗ[Λ] defect F) (V : ModuleCat.{v} Λ) (x : F.obj V) (a : A) :
    ((defectYonedaAdjEquiv F A).symm ψ |>.app V x).hom a =
      ((ψ a).toNatTrans.app V x).hom 1 := by
  rfl

/-- Naturality of `defectYonedaAdjEquiv` in the functor variable `F`. -/
theorem defectYonedaAdjEquiv_natural_left {Λ : Type v} [Ring Λ]
    {F' F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}} (τ : F' ⟶ F) (A : ModuleCat.{v} Λ)
    (η : F ⟶ preadditiveCoyoneda.obj (op A)) (a : A) :
    defectYonedaAdjEquiv F' A (τ ≫ η) a =
      ((defectFunctor Λ).map τ.op).hom (defectYonedaAdjEquiv F A η a) := by
  rfl

/-- Naturality of `defectYonedaAdjEquiv` in the module variable `A`. -/
theorem defectYonedaAdjEquiv_natural_right {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) {A' A : ModuleCat.{v} Λ} (f : A' ⟶ A)
    (η : F ⟶ preadditiveCoyoneda.obj (op A)) :
    defectYonedaAdjEquiv F A' (η ≫ preadditiveCoyoneda.map f.op) =
      (defectYonedaAdjEquiv F A η).comp f.hom := by
  refine LinearMap.ext fun a' ↦ defect.ext <| ?_
  ext V x
  refine ModuleCat.hom_ext (LinearMap.ext fun (r : Λ) ↦ ?_)
  change (η.app V x).hom (f.hom (r • a')) = (η.app V x).hom (r • f.hom a')
  rw [map_smul]

/-- The Fisher Palmquist--Newell dual `F^*(A) := (F, (A, -))` of a covariant functor `F`. -/
abbrev fpNewellDual {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) (A : ModuleCat.{v} Λ) :
    Type (v + 1) :=
  F ⟶ preadditiveCoyoneda.obj (op A)

/-- Identification of the Fisher Palmquist--Newell dual `F^*(A)` with `Hom_Λ(A, w(F))`. -/
def fpNewellDualIso {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) (A : ModuleCat.{v} Λ) :
    fpNewellDual F A ≃+ (A →ₗ[Λ] defect F) := defectYonedaAdjEquiv F A

/-- The Fisher Palmquist--Newell dual `F^*` as a contravariant functor on `ModuleCat.{v} Λ`. -/
abbrev fpNewellDualFunctor {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) :
    (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v + 1} where
  obj A := AddCommGrpCat.of (fpNewellDual F A.unop)
  map f := AddCommGrpCat.ofHom
    { toFun := fun η ↦ η ≫ preadditiveCoyoneda.map f
      map_zero' := zero_comp
      map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _ }
  map_id _ := AddCommGrpCat.ext fun η ↦ Category.comp_id η
  map_comp f g := AddCommGrpCat.ext fun η ↦ by
    change η ≫ preadditiveCoyoneda.map (f ≫ g) =
      (η ≫ preadditiveCoyoneda.map f) ≫ preadditiveCoyoneda.map g
    rw [preadditiveCoyoneda.map_comp, Category.assoc]

/-- The representable contravariant functor `A ↦ Hom_Λ(A, w(F))` on `ModuleCat.{v} Λ`. -/
abbrev fpNewellDualRepFunctor {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) :
    (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v + 1} where
  obj A := AddCommGrpCat.of (A.unop →ₗ[Λ] defect F)
  map f := AddCommGrpCat.ofHom
    { toFun := fun ψ ↦ ψ.comp f.unop.hom
      map_zero' := LinearMap.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  map_id _ := AddCommGrpCat.ext fun _ ↦ rfl
  map_comp _ _ := AddCommGrpCat.ext fun _ ↦ rfl

/-- Natural isomorphism `F^* ≅ (-, w(F))` showing that the defect `w(F)` represents the
Fisher Palmquist--Newell dual `F^*`. -/
def fpNewellDualNatIso {Λ : Type v} [Ring Λ]
    (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) :
    fpNewellDualFunctor F ≅ fpNewellDualRepFunctor F :=
  NatIso.ofComponents
    (fun A ↦
      { hom := AddCommGrpCat.ofHom
          (X := (fpNewellDualFunctor F).obj A) (Y := (fpNewellDualRepFunctor F).obj A)
          (fpNewellDualIso F A.unop).toAddMonoidHom
        inv := AddCommGrpCat.ofHom
          (X := (fpNewellDualRepFunctor F).obj A) (Y := (fpNewellDualFunctor F).obj A)
          (fpNewellDualIso F A.unop).symm.toAddMonoidHom
        hom_inv_id := AddCommGrpCat.ext fun η ↦ (fpNewellDualIso F A.unop).left_inv η
        inv_hom_id := AddCommGrpCat.ext fun ψ ↦ (fpNewellDualIso F A.unop).right_inv ψ })
    (fun f ↦ AddCommGrpCat.ext fun η ↦ defectYonedaAdjEquiv_natural_right F f.unop η)

end Adjunction

section FinitelyPresentedCovariant

/-- For any covariant functor `F` with exact presentation `(X, -) ⟶[(f, -)] (Y, -) ⟶[p] F ⟶ 0`,
the defect `w(F)` is canonically `Λ`-linearly isomorphic to Auslander's defect
`fpCovDefect f = \ker f`. -/
noncomputable def fpCovDefectLinearEquivDefect {Λ : Type v} [Ring Λ]
    {X Y : ModuleCat.{v} Λ} (f : Y ⟶ X)
    {F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}}
    (p : covYonedaObj Y ⟶ F)
    (hcomp : covYonedaMap f ≫ p = 0)
    (hS : (ShortComplex.mk (covYonedaMap f) p hcomp).Exact) [Epi p] :
    fpCovDefect f ≃ₗ[Λ] defect F := by
  let hcok : IsColimit (CokernelCofork.ofπ p hcomp) := hS.gIsCokernel
  let spanNat (y : Y) : covYonedaObj Y ⟶ forgetfulCovFunctor Λ :=
    preadditiveCoyoneda.map (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ Y y)).op
  have hspan_comp (y : Y) (hy : y ∈ fpCovDefect f) :
      covYonedaMap f ≫ spanNat y = 0 := by
    have hcomp_hom : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ Y y) ≫ f = 0 :=
      ModuleCat.hom_ext (LinearMap.ext fun r ↦ by
        change f.hom (r • y) = 0
        rw [map_smul, (mem_fpCovDefect_iff f).mp hy, smul_zero])
    change preadditiveCoyoneda.map f.op ≫
      preadditiveCoyoneda.map (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ Y y)).op = 0
    rw [← preadditiveCoyoneda.map_comp, ← op_comp, hcomp_hom, op_zero,
      preadditiveCoyoneda.map_zero]
  let idY : (covYonedaObj Y).obj Y := (𝟙 Y : Y ⟶ Y)
  let idX : (covYonedaObj X).obj X := (𝟙 X : X ⟶ X)
  let toFun : fpCovDefect f → defect F :=
    fun y ↦ ⟨hcok.desc (CokernelCofork.ofπ (spanNat y.1) (hspan_comp y.1 y.2))⟩
  have htoFun_fac : ∀ y : fpCovDefect f, p ≫ (toFun y).toNatTrans = spanNat y.1 := fun y ↦
    hcok.fac (CokernelCofork.ofπ (spanNat y.1) (hspan_comp y.1 y.2)) WalkingParallelPair.one
  let invFun : defect F → fpCovDefect f :=
    fun α ↦ ⟨((p ≫ α.toNatTrans).app Y idY).hom (1 : Λ), by
      rw [mem_fpCovDefect_iff]
      have hnat := ConcreteCategory.congr_hom ((p ≫ α.toNatTrans).naturality f) idY
      have hstep : f.hom (((p ≫ α.toNatTrans).app Y idY).hom (1 : Λ)) =
          ((p ≫ α.toNatTrans).app X (f : Y ⟶ X)).hom (1 : Λ) :=
        (congrArg (fun g : ModuleCat.of Λ Λ ⟶ X ↦ g.hom (1 : Λ)) hnat).symm
      have h0 : ((p ≫ α.toNatTrans).app X (f : Y ⟶ X)).hom (1 : Λ) = 0 := by
        have hcomp' : covYonedaMap f ≫ (p ≫ α.toNatTrans) = 0 := by
          rw [← Category.assoc, hcomp, zero_comp]
        exact congrArg (fun γ : covYonedaObj X ⟶ forgetfulCovFunctor Λ ↦
          (γ.app X idX).hom (1 : Λ)) hcomp'
      rw [hstep, h0]⟩
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun y ↦ by
        ext
        have hval := congrArg (fun β : covYonedaObj Y ⟶ forgetfulCovFunctor Λ ↦
          (β.app Y idY).hom (1 : Λ)) (htoFun_fac y)
        change ((p ≫ (toFun y).toNatTrans).app Y idY).hom 1 = y.1
        rw [hval]
        change (1 : Λ) • y.1 = y.1
        exact one_smul Λ y.1
      right_inv := fun α ↦ defect.ext <| by
        refine Cofork.IsColimit.hom_ext hcok ?_
        rw [Cofork.π_ofπ, htoFun_fac (invFun α)]
        ext V u
        let u' : Y ⟶ V := u
        refine ModuleCat.hom_ext (LinearMap.ext fun (r : Λ) ↦ ?_)
        have hnat := ConcreteCategory.congr_hom ((p ≫ α.toNatTrans).naturality u') idY
        have h1 : ((p ≫ α.toNatTrans).app V u).hom r =
            (((p ≫ α.toNatTrans).app Y idY) ≫ u').hom r := by
          have hnat' : ((p ≫ α.toNatTrans).app V) ((covYonedaObj Y).map u' idY) =
              ((p ≫ α.toNatTrans).app Y idY) ≫ u' := hnat
          have hid : (covYonedaObj Y).map u' idY = u := Category.id_comp u'
          rw [hid] at hnat'
          exact congrArg (fun g : ModuleCat.of Λ Λ ⟶ V ↦ g.hom r) hnat'
        change (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ Y
          (((p ≫ α.toNatTrans).app Y idY).hom (1 : Λ))) ≫ u').hom r =
          ((p ≫ α.toNatTrans).app V u).hom r
        rw [h1]
        change u'.hom (r • (((p ≫ α.toNatTrans).app Y idY).hom (1 : Λ))) =
          u'.hom (((p ≫ α.toNatTrans).app Y idY).hom r)
        have h2 : ((p ≫ α.toNatTrans).app Y idY).hom (r • (1 : Λ)) =
            r • (((p ≫ α.toNatTrans).app Y idY).hom (1 : Λ)) :=
          LinearMap.map_smul_of_tower ((p ≫ α.toNatTrans).app Y idY).hom r 1
        rw [← h2, smul_eq_mul, mul_one]
      map_add' := fun y₁ y₂ ↦ defect.ext <| by
        refine Cofork.IsColimit.hom_ext hcok ?_
        rw [Cofork.π_ofπ, defect_add_toNatTrans, Preadditive.comp_add, htoFun_fac (y₁ + y₂),
          htoFun_fac y₁, htoFun_fac y₂]
        ext V u
        let u' : Y ⟶ V := u
        refine ModuleCat.hom_ext (LinearMap.ext fun (r : Λ) ↦ ?_)
        change u'.hom (r • (y₁.1 + y₂.1)) = u'.hom (r • y₁.1) + u'.hom (r • y₂.1)
        rw [smul_add, map_add]
      map_smul' := fun c y ↦ defect.ext <| by
        refine Cofork.IsColimit.hom_ext hcok ?_
        rw [Cofork.π_ofπ, RingHom.id_apply, htoFun_fac (c • y)]
        have hsmul : p ≫ (c • toFun y).toNatTrans =
            spanNat y.1 ≫ preadditiveCoyoneda.map (mulRightRegularHom c).op := by
          change p ≫ ((toFun y).toNatTrans ≫ preadditiveCoyoneda.map (mulRightRegularHom c).op) =
            spanNat y.1 ≫ preadditiveCoyoneda.map (mulRightRegularHom c).op
          rw [← Category.assoc, htoFun_fac y]
        rw [hsmul]
        ext V u
        let u' : Y ⟶ V := u
        refine ModuleCat.hom_ext (LinearMap.ext fun (r : Λ) ↦ ?_)
        change u'.hom (r • (c • y.1)) = u'.hom ((r * c) • y.1)
        rw [mul_smul] }

end FinitelyPresentedCovariant

section KellyErratum

/-- Counterexample showing that requiring the source category `L` to have a generator while `G`
has a left adjoint does not force `Nat(F, G)` to be small: there exist locally small categories
`L, K`, a separator `S` in `L`, and functors `F, G : L ⥤ K` with `G` a right adjoint such that
`F ⟶ G` is not `Type 0`-small. Under the repaired hypothesis that `L` has a cogenerator
(`IsCoseparator`), `F ⟶ G` is `L`-small by
`CategoryTheory.small_natTrans_of_isCoseparator_of_rightAdjunction`. -/
theorem not_kelly_clause_iv_with_generator :
    ∃ (L : Type 2) (_ : Category.{0} L)
      (K : Type 2) (_ : Category.{0} K)
      (S : L) (F G : L ⥤ K),
      IsSeparator S ∧ G.IsRightAdjoint ∧ ¬ Small.{0} (F ⟶ G) :=
  CategoryTheory.not_small_natTrans_of_isSeparator_isRightAdjoint_target

end KellyErratum

end Papers.arxiv_2403_13520
