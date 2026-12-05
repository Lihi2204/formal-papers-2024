module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenbang Zuo, Gongxiang Liu, "Quotient
   Category of a Multiring Category", arXiv:2403.06244, https://arxiv.org/abs/2403.06244, DOI:
   https://doi.org/10.1080/00927872.2025.2595312. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.MultiringCategory
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Papers.arxiv_2403_06244.Preliminaries
public import TauCeti.CategoryTheory.GradedObject

import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Example 4.7: Finite Direct Sums of Matrix Categories `Mat_m(Vec)`

This module formalizes Example 4.7 of Zhenbang Zuo and Gongxiang Liu, *Quotient Category of a
Multiring Category* (`arXiv:2403.06244`), on canonical `Mathlib` and `PaperLib` carriers
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_06244.MatVec`: the rigid monoidal `k`-linear abelian category `Mat_m(Vec)`
  of `m × m` matrices of finite-dimensional `k`-vector spaces under matrix-multiplication tensor
  product and transpose-dual rigidity.
* `Papers.arxiv_2403_06244.DirectSumMatVec`: the finite direct sum multitensor category
  `⨁_{i ∈ I} Mat_{n i}(Vec)` with componentwise rigid monoidal structure.
* `Papers.arxiv_2403_06244.DirectSumMatVec.isMultitensorCategory`: `DirectSumMatVec k n` is a
  multitensor category.
* `Papers.arxiv_2403_06244.DirectSumMatVec.summandIdeal` and
  `Papers.arxiv_2403_06244.DirectSumMatVec.instIsTwoSidedSerreTensorIdeal_summandIdeal`: each
  summand `Mat_{n i₀}(Vec)` is a two-sided Serre tensor-ideal, and objects supported on distinct
  summands have zero tensor product (`isZero_tensor_of_distinct_summands`).
* `Papers.arxiv_2403_06244.DirectSumMatVec.projFunctor`,
  `Papers.arxiv_2403_06244.DirectSumMatVec.projFunctor_isLocalization`, and
  `Papers.arxiv_2403_06244.DirectSumMatVec.serreQuotEquiv`: the strict monoidal projection onto
  the complementary summands `I \ {i₀}` realizes the Gabriel quotient.
-/

public section

universe u v u' v'

namespace Papers.arxiv_2403_06244

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalPreadditive CategoryTheory.ObjectProperty ZeroObject

section Helpers

/-- A functor preserving monomorphisms and reflecting isomorphisms induces a strictly monotone map
on subobject lattices. -/
private lemma subobject_map_strictMono {A : Type u} [Category.{v} A] {B : Type u'}
    [Category.{v'} B] (F : A ⥤ B) [F.PreservesMonomorphisms] [F.ReflectsIsomorphisms] (X : A) :
    StrictMono (fun S : Subobject X ↦ Subobject.mk (F.map S.arrow)) := by
  intro S₁ S₂ hlt
  let u : (S₁ : A) ⟶ (S₂ : A) := Subobject.ofLE S₁ S₂ hlt.le
  have hu : u ≫ S₂.arrow = S₁.arrow := Subobject.ofLE_arrow hlt.le
  have hle : Subobject.mk (F.map S₁.arrow) ≤ Subobject.mk (F.map S₂.arrow) := by
    refine Subobject.mk_le_mk_of_comm (F.map u) ?_
    rw [← F.map_comp, hu]
  refine lt_of_le_of_ne hle fun heq ↦ hlt.ne ?_
  have hge : Subobject.mk (F.map S₂.arrow) ≤ Subobject.mk (F.map S₁.arrow) := heq.ge
  let g := Subobject.ofLE (Subobject.mk (F.map S₂.arrow)) (Subobject.mk (F.map S₁.arrow)) hge
  let v : F.obj (S₂ : A) ⟶ F.obj (S₁ : A) :=
    (Subobject.underlyingIso (F.map S₂.arrow)).inv ≫ g ≫
      (Subobject.underlyingIso (F.map S₁.arrow)).hom
  have hv : v ≫ F.map S₁.arrow = F.map S₂.arrow := by simp [v, g]
  have hFu : F.map u ≫ F.map S₂.arrow = F.map S₁.arrow := by rw [← F.map_comp, hu]
  have hiso_Fu : IsIso (F.map u) := by
    refine ⟨⟨v, ?_, ?_⟩⟩
    · apply (cancel_mono (F.map S₁.arrow)).mp
      rw [Category.assoc, hv, hFu, Category.id_comp]
    · apply (cancel_mono (F.map S₂.arrow)).mp
      rw [Category.assoc, hFu, hv, Category.id_comp]
  have hiso_u : IsIso u := isIso_of_reflects_iso u F
  exact le_antisymm hlt.le (Subobject.le_of_comm (inv u) (by rw [IsIso.inv_comp_eq, hu]))

/-- Pulling back `IsLengthAbelianCat` along a functor that preserves monomorphisms and reflects
isomorphisms. -/
theorem isLengthAbelianCat_of_preservesMono_reflectsIso
    {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B] [IsLengthAbelianCat B]
    (F : A ⥤ B) [F.PreservesMonomorphisms] [F.ReflectsIsomorphisms] :
    IsLengthAbelianCat A where
  isFiniteLengthObject X := by
    let f : Subobject X → Subobject (F.obj X) := fun S ↦ Subobject.mk (F.map S.arrow)
    have hsm : StrictMono f := subobject_map_strictMono F X
    have hfl : IsFiniteLengthObject (F.obj X) := IsLengthAbelianCat.isFiniteLengthObject (F.obj X)
    have hlt : WellFounded ((· < ·) : Subobject (F.obj X) → Subobject (F.obj X) → Prop) :=
      (isArtinianObject.is_iff (F.obj X)).mp hfl.isArtinianObject
    have hgt : WellFounded ((· > ·) : Subobject (F.obj X) → Subobject (F.obj X) → Prop) :=
      (isNoetherianObject.is_iff (F.obj X)).mp hfl.isNoetherianObject
    refine ⟨(isArtinianObject.is_iff X).mpr ?_, (isNoetherianObject.is_iff X).mpr ?_⟩
    · exact Subrelation.wf (r := InvImage (· < ·) f) (fun hab ↦ hsm hab) (InvImage.wf f hlt)
    · exact Subrelation.wf (r := InvImage (· > ·) f) (fun hab ↦ hsm hab) (InvImage.wf f hgt)

private lemma isZero_tensor_left {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] {X : C} (hX : IsZero X) (Y : C) :
    IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero] at hX ⊢
  rw [← id_whiskerRight, hX, zero_whiskerRight]

private lemma isZero_tensor_right {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] (X : C) {Y : C} (hY : IsZero Y) :
    IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero] at hY ⊢
  rw [← whiskerLeft_id, hY, whiskerLeft_zero]

end Helpers

section Example47

local instance instHasFiniteBiproductsFGModuleCat (k : Type u) [Field k] :
    HasFiniteBiproducts (FGModuleCat.{u} k) :=
  Abelian.hasFiniteBiproducts

section MatVecDef

variable (k : Type u) [Field k]

/-- An `m × m` matrix of finite-dimensional `k`-vector spaces, forming an object of
`Mat_m(Vec)`. -/
structure MatVec (m : ℕ) where
  /-- The `(a, b)`-entry finite-dimensional `k`-vector space. -/
  entry : Fin m → Fin m → FGModuleCat.{u} k

variable {k}

/-- Componentwise morphisms in `Mat_m(Vec)`. -/
@[ext]
structure MatVec.Hom {m : ℕ} (X Y : MatVec k m) where
  /-- Entrywise linear maps `X.entry a b ⟶ Y.entry a b`. -/
  toFun : ∀ a b : Fin m, X.entry a b ⟶ Y.entry a b

instance MatVec.instCategory (m : ℕ) : Category.{u} (MatVec k m) where
  Hom X Y := MatVec.Hom X Y
  id X := ⟨fun a b ↦ 𝟙 (X.entry a b)⟩
  comp f g := ⟨fun a b ↦ f.toFun a b ≫ g.toFun a b⟩

theorem MatVec.hom_ext {m : ℕ} {X Y : MatVec k m} {f g : X ⟶ Y}
    (h : ∀ a b : Fin m, f.toFun a b = g.toFun a b) : f = g :=
  MatVec.Hom.ext (funext fun a ↦ funext fun b ↦ h a b)

@[simp] theorem MatVec.id_toFun {m : ℕ} (X : MatVec k m) (a b : Fin m) :
    (𝟙 X : X ⟶ X).toFun a b = 𝟙 (X.entry a b) := rfl

@[simp] theorem MatVec.comp_toFun {m : ℕ} {X Y Z : MatVec k m} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a b : Fin m) : (f ≫ g).toFun a b = f.toFun a b ≫ g.toFun a b := rfl

instance MatVec.instPreadditive (m : ℕ) : Preadditive (MatVec k m) where
  homGroup _ _ :=
    { zero := ⟨fun _ _ ↦ 0⟩
      add f g := ⟨fun a b ↦ f.toFun a b + g.toFun a b⟩
      neg f := ⟨fun a b ↦ -f.toFun a b⟩
      sub f g := ⟨fun a b ↦ f.toFun a b - g.toFun a b⟩
      nsmul n f := ⟨fun a b ↦ n • f.toFun a b⟩
      zsmul z f := ⟨fun a b ↦ z • f.toFun a b⟩
      add_assoc _ _ _ := MatVec.hom_ext fun _ _ ↦ add_assoc _ _ _
      zero_add _ := MatVec.hom_ext fun _ _ ↦ zero_add _
      add_zero _ := MatVec.hom_ext fun _ _ ↦ add_zero _
      nsmul_zero _ := MatVec.hom_ext fun _ _ ↦ zero_nsmul _
      nsmul_succ _ _ := MatVec.hom_ext fun _ _ ↦ succ_nsmul _ _
      zsmul_zero' _ := MatVec.hom_ext fun _ _ ↦ zero_zsmul _
      zsmul_succ' n f := MatVec.hom_ext fun a b ↦ SubNegMonoid.zsmul_succ' n (f.toFun a b)
      zsmul_neg' n f := MatVec.hom_ext fun a b ↦ SubNegMonoid.zsmul_neg' n (f.toFun a b)
      sub_eq_add_neg _ _ := MatVec.hom_ext fun _ _ ↦ sub_eq_add_neg _ _
      neg_add_cancel _ := MatVec.hom_ext fun _ _ ↦ neg_add_cancel _
      add_comm _ _ := MatVec.hom_ext fun _ _ ↦ add_comm _ _ }
  add_comp _ _ _ _ _ _ := MatVec.hom_ext fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := MatVec.hom_ext fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _

@[simp] theorem MatVec.zero_toFun {m : ℕ} {X Y : MatVec k m} (a b : Fin m) :
    (0 : X ⟶ Y).toFun a b = 0 := rfl

@[simp] theorem MatVec.add_toFun {m : ℕ} {X Y : MatVec k m} (f g : X ⟶ Y) (a b : Fin m) :
    (f + g).toFun a b = f.toFun a b + g.toFun a b := rfl

@[simp] theorem MatVec.neg_toFun {m : ℕ} {X Y : MatVec k m} (f : X ⟶ Y) (a b : Fin m) :
    (-f).toFun a b = -f.toFun a b := rfl

@[simp] theorem MatVec.sub_toFun {m : ℕ} {X Y : MatVec k m} (f g : X ⟶ Y) (a b : Fin m) :
    (f - g).toFun a b = f.toFun a b - g.toFun a b := rfl

instance MatVec.instLinear (m : ℕ) : Linear k (MatVec k m) where
  homModule _ _ :=
    { smul c f := ⟨fun a b ↦ c • f.toFun a b⟩
      one_smul _ := MatVec.hom_ext fun _ _ ↦ one_smul k _
      mul_smul c₁ c₂ _ := MatVec.hom_ext fun _ _ ↦ mul_smul c₁ c₂ _
      smul_zero c := MatVec.hom_ext fun _ _ ↦ smul_zero c
      smul_add c _ _ := MatVec.hom_ext fun _ _ ↦ smul_add c _ _
      add_smul c₁ c₂ _ := MatVec.hom_ext fun _ _ ↦ add_smul c₁ c₂ _
      zero_smul _ := MatVec.hom_ext fun _ _ ↦ zero_smul k _ }
  smul_comp _ _ _ c _ _ := MatVec.hom_ext fun _ _ ↦ Linear.smul_comp _ _ _ c _ _
  comp_smul _ _ _ _ c _ := MatVec.hom_ext fun _ _ ↦ Linear.comp_smul _ _ _ _ c _

@[simp] theorem MatVec.smul_toFun {m : ℕ} {X Y : MatVec k m} (c : k) (f : X ⟶ Y) (a b : Fin m) :
    (c • f).toFun a b = c • f.toFun a b := rfl

/-- Equivalence between `MatVec k m` and `GradedObject (Fin m × Fin m) (FGModuleCat.{u} k)`. -/
@[expose]
def MatVec.equivGraded (m : ℕ) :
    MatVec k m ≌ GradedObject (Fin m × Fin m) (FGModuleCat.{u} k) where
  functor :=
    { obj X p := X.entry p.1 p.2
      map f p := f.toFun p.1 p.2 }
  inverse :=
    { obj X := ⟨fun a b ↦ X (a, b)⟩
      map f := ⟨fun a b ↦ f (a, b)⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance MatVec.equivGraded_functor_additive (m : ℕ) :
    (MatVec.equivGraded (k := k) m).functor.Additive where
  map_add := rfl

instance MatVec.instHasFiniteProducts (m : ℕ) : HasFiniteProducts (MatVec k m) :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (MatVec.equivGraded (k := k) m).functor⟩

noncomputable instance MatVec.instAbelian (m : ℕ) : Abelian (MatVec k m) :=
  abelianOfEquivalence (MatVec.equivGraded (k := k) m).functor

/-- An object `X : MatVec k m` is zero if and only if every matrix entry `X.entry a b` is zero. -/
theorem MatVec.isZero_iff {m : ℕ} (X : MatVec k m) :
    IsZero X ↔ ∀ a b : Fin m, IsZero (X.entry a b) := by
  constructor
  · intro hX a b
    rw [IsZero.iff_id_eq_zero] at hX ⊢
    exact congrArg (fun f : X ⟶ X ↦ f.toFun a b) hX
  · intro h
    rw [IsZero.iff_id_eq_zero]
    exact MatVec.hom_ext fun a b ↦ (IsZero.iff_id_eq_zero (X.entry a b)).mp (h a b)

/-- A morphism in `MatVec k m` is an isomorphism if and only if each entry is an isomorphism. -/
theorem MatVec.isIso_iff {m : ℕ} {X Y : MatVec k m} (f : X ⟶ Y) :
    IsIso f ↔ ∀ a b : Fin m, IsIso (f.toFun a b) := by
  constructor
  · intro hf a b
    exact ⟨⟨(inv f).toFun a b,
      congrArg (fun u : X ⟶ X ↦ u.toFun a b) (IsIso.hom_inv_id f),
      congrArg (fun u : Y ⟶ Y ↦ u.toFun a b) (IsIso.inv_hom_id f)⟩⟩
  · intro h
    refine ⟨⟨⟨fun a b ↦ inv (f.toFun a b)⟩, ?_, ?_⟩⟩
    · exact MatVec.hom_ext fun a b ↦ IsIso.hom_inv_id (f.toFun a b)
    · exact MatVec.hom_ext fun a b ↦ IsIso.inv_hom_id (f.toFun a b)

/-! ### Matrix-multiplication monoidal structure and transpose-dual rigidity on `MatVec k m` -/

variable (k) in
/-- Entry `(a, b)` of the identity matrix in `MatVec k m`. -/
noncomputable abbrev MatVec.unitEntry {m : ℕ} (a b : Fin m) :
    FGModuleCat.{u} k :=
  if a = b then 𝟙_ (FGModuleCat.{u} k) else 0

private lemma isZero_matUnitEntry_of_ne {m : ℕ} {a b : Fin m} (h : a ≠ b) :
    IsZero (MatVec.unitEntry k a b) := by
  simp only [MatVec.unitEntry, ite_eq_right_iff.mpr fun hab ↦ absurd hab h]
  exact isZero_zero _

/-- Extensionality for morphisms out of `⨁ fun c ↦ (⨁ fun b ↦ A b c) ⊗ Z c`. -/
private lemma biproduct_rightTensor_ext {m : ℕ} {A : Fin m → Fin m → FGModuleCat.{u} k}
    {Z : Fin m → FGModuleCat.{u} k} {W : FGModuleCat.{u} k}
    {f g : (⨁ fun c : Fin m ↦ (⨁ fun b : Fin m ↦ A b c) ⊗ Z c) ⟶ W}
    (h : ∀ b c : Fin m,
      (biproduct.ι (fun b' ↦ A b' c) b ▷ Z c) ≫
          biproduct.ι (fun c' ↦ (⨁ fun b' : Fin m ↦ A b' c') ⊗ Z c') c ≫ f =
        (biproduct.ι (fun b' ↦ A b' c) b ▷ Z c) ≫
          biproduct.ι (fun c' ↦ (⨁ fun b' : Fin m ↦ A b' c') ⊗ Z c') c ≫ g) :
    f = g := by
  apply biproduct.hom_ext'
  intro c
  apply (cancel_epi (rightDistributor (fun b ↦ A b c) (Z c)).inv).mp
  apply biproduct.hom_ext'
  intro b
  simpa only [biproduct_ι_comp_rightDistributor_inv_assoc, Category.assoc] using h b c

/-- Extensionality for morphisms out of `⨁ fun b ↦ X b ⊗ (⨁ fun c ↦ B b c)`. -/
private lemma biproduct_leftTensor_ext {m : ℕ} {X : Fin m → FGModuleCat.{u} k}
    {B : Fin m → Fin m → FGModuleCat.{u} k} {W : FGModuleCat.{u} k}
    {f g : (⨁ fun b : Fin m ↦ X b ⊗ (⨁ fun c : Fin m ↦ B b c)) ⟶ W}
    (h : ∀ b c : Fin m,
      (X b ◁ biproduct.ι (fun c' ↦ B b c') c) ≫
          biproduct.ι (fun b' ↦ X b' ⊗ (⨁ fun c' : Fin m ↦ B b' c')) b ≫ f =
        (X b ◁ biproduct.ι (fun c' ↦ B b c') c) ≫
          biproduct.ι (fun b' ↦ X b' ⊗ (⨁ fun c' : Fin m ↦ B b' c')) b ≫ g) :
    f = g := by
  apply biproduct.hom_ext'
  intro b
  apply (cancel_epi (leftDistributor (X b) (fun c ↦ B b c)).inv).mp
  apply biproduct.hom_ext'
  intro c
  simpa only [biproduct_ι_comp_leftDistributor_inv_assoc, Category.assoc] using h b c

/-- Matrix-multiplication tensor product of objects in `MatVec k m`. -/
noncomputable abbrev MatVec.tensorObj {m : ℕ} (X Y : MatVec k m) : MatVec k m where
  entry a c := ⨁ fun b : Fin m ↦ X.entry a b ⊗ Y.entry b c

/-- Matrix-multiplication tensor product of morphisms in `MatVec k m`. -/
@[expose]
noncomputable def MatVec.tensorHom {m : ℕ} {X₁ Y₁ X₂ Y₂ : MatVec k m}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : MatVec.tensorObj X₁ X₂ ⟶ MatVec.tensorObj Y₁ Y₂ where
  toFun a c := biproduct.map fun b ↦ f.toFun a b ⊗ₘ g.toFun b c

/-- Left whiskering in `MatVec k m`. -/
@[expose]
noncomputable def MatVec.whiskerLeft {m : ℕ} (X : MatVec k m) {Y₁ Y₂ : MatVec k m}
    (f : Y₁ ⟶ Y₂) : MatVec.tensorObj X Y₁ ⟶ MatVec.tensorObj X Y₂ where
  toFun a c := biproduct.map fun b ↦ X.entry a b ◁ f.toFun b c

/-- Right whiskering in `MatVec k m`. -/
@[expose]
noncomputable def MatVec.whiskerRight {m : ℕ} {X₁ X₂ : MatVec k m}
    (f : X₁ ⟶ X₂) (Y : MatVec k m) : MatVec.tensorObj X₁ Y ⟶ MatVec.tensorObj X₂ Y where
  toFun a c := biproduct.map fun b ↦ f.toFun a b ▷ Y.entry b c

variable (k) in
/-- Identity matrix tensor unit of `MatVec k m`. -/
noncomputable abbrev MatVec.tensorUnit (m : ℕ) : MatVec k m where
  entry a b := MatVec.unitEntry k a b

/-- Forward associator component for `MatVec k m`. -/
@[expose]
noncomputable def MatVec.assocHom {m : ℕ} (X Y Z : MatVec k m) (a d : Fin m) :
    (MatVec.tensorObj (MatVec.tensorObj X Y) Z).entry a d ⟶
      (MatVec.tensorObj X (MatVec.tensorObj Y Z)).entry a d :=
  biproduct.desc fun c ↦
    (rightDistributor (fun b ↦ X.entry a b ⊗ Y.entry b c) (Z.entry c d)).hom ≫
      biproduct.desc fun b ↦
        (α_ (X.entry a b) (Y.entry b c) (Z.entry c d)).hom ≫
          (X.entry a b ◁ biproduct.ι (fun c' ↦ Y.entry b c' ⊗ Z.entry c' d) c) ≫
          biproduct.ι (fun b' ↦ X.entry a b' ⊗ (MatVec.tensorObj Y Z).entry b' d) b

/-- Inverse associator component for `MatVec k m`. -/
@[expose]
noncomputable def MatVec.assocInv {m : ℕ} (X Y Z : MatVec k m) (a d : Fin m) :
    (MatVec.tensorObj X (MatVec.tensorObj Y Z)).entry a d ⟶
      (MatVec.tensorObj (MatVec.tensorObj X Y) Z).entry a d :=
  biproduct.desc fun b ↦
    (leftDistributor (X.entry a b) (fun c ↦ Y.entry b c ⊗ Z.entry c d)).hom ≫
      biproduct.desc fun c ↦
        (α_ (X.entry a b) (Y.entry b c) (Z.entry c d)).inv ≫
          (biproduct.ι (fun b' ↦ X.entry a b' ⊗ Y.entry b' c) b ▷ Z.entry c d) ≫
          biproduct.ι (fun c' ↦ (MatVec.tensorObj X Y).entry a c' ⊗ Z.entry c' d) c

@[reassoc]
private lemma matAssocHom_comp {m : ℕ} (X Y Z : MatVec k m) (a b c d : Fin m) :
    (biproduct.ι (fun b' ↦ X.entry a b' ⊗ Y.entry b' c) b ▷ Z.entry c d) ≫
        biproduct.ι (fun c' ↦ (MatVec.tensorObj X Y).entry a c' ⊗ Z.entry c' d) c ≫
        MatVec.assocHom X Y Z a d =
      (α_ (X.entry a b) (Y.entry b c) (Z.entry c d)).hom ≫
        (X.entry a b ◁ biproduct.ι (fun c' ↦ Y.entry b c' ⊗ Z.entry c' d) c) ≫
        biproduct.ι (fun b' ↦ X.entry a b' ⊗ (MatVec.tensorObj Y Z).entry b' d) b := by
  simp only [MatVec.assocHom, biproduct.ι_desc, biproduct_ι_comp_rightDistributor_hom_assoc]

@[reassoc]
private lemma matAssocInv_comp {m : ℕ} (X Y Z : MatVec k m) (a b c d : Fin m) :
    (X.entry a b ◁ biproduct.ι (fun c' ↦ Y.entry b c' ⊗ Z.entry c' d) c) ≫
        biproduct.ι (fun b' ↦ X.entry a b' ⊗ (MatVec.tensorObj Y Z).entry b' d) b ≫
        MatVec.assocInv X Y Z a d =
      (α_ (X.entry a b) (Y.entry b c) (Z.entry c d)).inv ≫
        (biproduct.ι (fun b' ↦ X.entry a b' ⊗ Y.entry b' c) b ▷ Z.entry c d) ≫
        biproduct.ι (fun c' ↦ (MatVec.tensorObj X Y).entry a c' ⊗ Z.entry c' d) c := by
  simp only [MatVec.assocInv, biproduct.ι_desc, biproduct_ι_comp_leftDistributor_hom_assoc]

/-- Associator isomorphism for `MatVec k m`. -/
@[expose]
noncomputable def MatVec.associator {m : ℕ} (X Y Z : MatVec k m) :
    MatVec.tensorObj (MatVec.tensorObj X Y) Z ≅ MatVec.tensorObj X (MatVec.tensorObj Y Z) where
  hom := ⟨fun a d ↦ MatVec.assocHom X Y Z a d⟩
  inv := ⟨fun a d ↦ MatVec.assocInv X Y Z a d⟩
  hom_inv_id := MatVec.hom_ext fun a d ↦ by
    apply biproduct_rightTensor_ext
    intro b c
    rw [MatVec.comp_toFun, MatVec.id_toFun, Category.comp_id, ← Category.assoc, ← Category.assoc,
      Category.assoc (biproduct.ι _ b ▷ _), matAssocHom_comp, Category.assoc, Category.assoc,
      matAssocInv_comp, Iso.hom_inv_id_assoc]
  inv_hom_id := MatVec.hom_ext fun a d ↦ by
    apply biproduct_leftTensor_ext
    intro b c
    rw [MatVec.comp_toFun, MatVec.id_toFun, Category.comp_id, ← Category.assoc, ← Category.assoc,
      Category.assoc (X.entry a b ◁ _), matAssocInv_comp, Category.assoc, Category.assoc,
      matAssocHom_comp, Iso.inv_hom_id_assoc]

/-- Left unitor isomorphism for `MatVec k m`. -/
@[expose]
noncomputable def MatVec.leftUnitor {m : ℕ} (X : MatVec k m) :
    MatVec.tensorObj (MatVec.tensorUnit k m) X ≅ X where
  hom :=
    ⟨fun a c ↦ biproduct.desc fun b ↦
      if h : a = b then
        (eqToHom (by subst h; simp only [MatVec.unitEntry, ite_true]) ▷ X.entry b c) ≫
          (λ_ (X.entry b c)).hom ≫ eqToHom (by subst h; rfl)
      else 0⟩
  inv :=
    ⟨fun a c ↦ (λ_ (X.entry a c)).inv ≫
      (eqToHom (by simp only [MatVec.unitEntry, ite_true]) ▷ X.entry a c) ≫
      biproduct.ι (fun b ↦ (MatVec.tensorUnit k m).entry a b ⊗ X.entry b c) a⟩
  hom_inv_id := MatVec.hom_ext fun a c ↦ by
    apply biproduct.hom_ext'
    intro b
    by_cases h : a = b
    · subst h
      simp only [MatVec.comp_toFun, MatVec.id_toFun, Category.comp_id,
        biproduct.ι_desc_assoc, dite_true, eqToHom_refl, Category.assoc,
        Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, eqToHom_trans,
        id_whiskerRight, Category.id_comp]
    · exact (isZero_tensor_left (isZero_matUnitEntry_of_ne h) _).eq_of_src _ _
  inv_hom_id := MatVec.hom_ext fun a c ↦ by
    simp only [MatVec.comp_toFun, MatVec.id_toFun, Category.assoc, biproduct.ι_desc, dite_true,
      ← comp_whiskerRight_assoc, eqToHom_trans, eqToHom_refl, id_whiskerRight,
      Category.id_comp, Category.comp_id, Iso.inv_hom_id]

/-- Right unitor isomorphism for `MatVec k m`. -/
@[expose]
noncomputable def MatVec.rightUnitor {m : ℕ} (X : MatVec k m) :
    MatVec.tensorObj X (MatVec.tensorUnit k m) ≅ X where
  hom :=
    ⟨fun a c ↦ biproduct.desc fun b ↦
      if h : b = c then
        (X.entry a b ◁ eqToHom (by subst h; simp only [MatVec.unitEntry, ite_true])) ≫
          (ρ_ (X.entry a b)).hom ≫ eqToHom (by subst h; rfl)
      else 0⟩
  inv :=
    ⟨fun a c ↦ (ρ_ (X.entry a c)).inv ≫
      (X.entry a c ◁ eqToHom (by simp only [MatVec.unitEntry, ite_true])) ≫
      biproduct.ι (fun b ↦ X.entry a b ⊗ (MatVec.tensorUnit k m).entry b c) c⟩
  hom_inv_id := MatVec.hom_ext fun a c ↦ by
    apply biproduct.hom_ext'
    intro b
    by_cases h : b = c
    · subst h
      simp only [MatVec.comp_toFun, MatVec.id_toFun, Category.comp_id,
        biproduct.ι_desc_assoc, dite_true, eqToHom_refl, Category.assoc,
        Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, eqToHom_trans,
        whiskerLeft_id, Category.id_comp]
    · exact (isZero_tensor_right _ (isZero_matUnitEntry_of_ne h)).eq_of_src _ _
  inv_hom_id := MatVec.hom_ext fun a c ↦ by
    simp only [MatVec.comp_toFun, MatVec.id_toFun, Category.assoc, biproduct.ι_desc, dite_true,
      ← whiskerLeft_comp_assoc, eqToHom_trans, eqToHom_refl, whiskerLeft_id,
      Category.id_comp, Category.comp_id, Iso.inv_hom_id]

noncomputable instance MatVec.instMonoidalCategory (m : ℕ) :
    MonoidalCategory (MatVec k m) where
  tensorObj := MatVec.tensorObj
  whiskerLeft := MatVec.whiskerLeft
  whiskerRight := MatVec.whiskerRight
  tensorHom := MatVec.tensorHom
  tensorUnit := MatVec.tensorUnit k m
  associator := MatVec.associator
  leftUnitor := MatVec.leftUnitor
  rightUnitor := MatVec.rightUnitor
  tensorHom_def f g := MatVec.hom_ext fun a c ↦ by
    apply biproduct.hom_ext'
    intro b
    simp only [MatVec.tensorHom, MatVec.whiskerRight, MatVec.whiskerLeft, MatVec.comp_toFun,
      biproduct.ι_map, biproduct.ι_map_assoc, MonoidalCategory.tensorHom_def, Category.assoc]
  id_tensorHom_id X Y := MatVec.hom_ext fun a c ↦ by
    apply biproduct.hom_ext'
    intro b
    simp only [MatVec.tensorHom, MatVec.id_toFun, biproduct.ι_map, id_tensorHom_id,
      Category.id_comp, Category.comp_id]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := MatVec.hom_ext fun a c ↦ by
    apply biproduct.hom_ext'
    intro b
    simp only [MatVec.tensorHom, MatVec.comp_toFun, biproduct.ι_map_assoc, biproduct.ι_map,
      tensorHom_comp_tensorHom_assoc]
  whiskerLeft_id X Y := MatVec.hom_ext fun a c ↦ by
    apply biproduct.hom_ext'
    intro b
    simp only [MatVec.whiskerLeft, MatVec.id_toFun, biproduct.ι_map, whiskerLeft_id,
      Category.id_comp, Category.comp_id]
  id_whiskerRight X Y := MatVec.hom_ext fun a c ↦ by
    apply biproduct.hom_ext'
    intro b
    simp only [MatVec.whiskerRight, MatVec.id_toFun, biproduct.ι_map, id_whiskerRight,
      Category.id_comp, Category.comp_id]
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := MatVec.hom_ext fun a d ↦ by
    apply biproduct_rightTensor_ext
    intro b c
    dsimp only [MatVec.comp_toFun, MatVec.associator, MatVec.tensorHom]
    have hL :
        (biproduct.ι (fun b' ↦ X₁.entry a b' ⊗ X₂.entry b' c) b ▷ X₃.entry c d) ≫
            biproduct.ι (fun c' ↦ (MatVec.tensorObj X₁ X₂).entry a c' ⊗ X₃.entry c' d) c ≫
            biproduct.map (fun c' ↦
              biproduct.map (fun b' ↦ f₁.toFun a b' ⊗ₘ f₂.toFun b' c') ⊗ₘ f₃.toFun c' d) ≫
            Y₁.assocHom Y₂ Y₃ a d =
          (α_ (X₁.entry a b) (X₂.entry b c) (X₃.entry c d)).hom ≫
            (f₁.toFun a b ⊗ₘ ((f₂.toFun b c ⊗ₘ f₃.toFun c d) ≫
              biproduct.ι (fun c' ↦ Y₂.entry b c' ⊗ Y₃.entry c' d) c)) ≫
            biproduct.ι (fun b' ↦ Y₁.entry a b' ⊗ (MatVec.tensorObj Y₂ Y₃).entry b' d) b := by
      rw [biproduct.ι_map_assoc, ← Category.assoc (biproduct.ι _ b ▷ _), ← tensorHom_id,
        tensorHom_comp_tensorHom, biproduct.ι_map, Category.id_comp,
        ← Category.comp_id (f₃.toFun c d), ← tensorHom_comp_tensorHom, tensorHom_id,
        Category.assoc, matAssocHom_comp, associator_naturality_assoc, ← id_tensorHom,
        ← Category.assoc (f₁.toFun a b ⊗ₘ _), tensorHom_comp_tensorHom, Category.comp_id,
        Category.comp_id]
    have hR :
        (biproduct.ι (fun b' ↦ X₁.entry a b' ⊗ X₂.entry b' c) b ▷ X₃.entry c d) ≫
            biproduct.ι (fun c' ↦ (MatVec.tensorObj X₁ X₂).entry a c' ⊗ X₃.entry c' d) c ≫
            X₁.assocHom X₂ X₃ a d ≫
            biproduct.map (fun b' ↦ f₁.toFun a b' ⊗ₘ
              biproduct.map (fun c' ↦ f₂.toFun b' c' ⊗ₘ f₃.toFun c' d)) =
          (α_ (X₁.entry a b) (X₂.entry b c) (X₃.entry c d)).hom ≫
            (f₁.toFun a b ⊗ₘ ((f₂.toFun b c ⊗ₘ f₃.toFun c d) ≫
              biproduct.ι (fun c' ↦ Y₂.entry b c' ⊗ Y₃.entry c' d) c)) ≫
            biproduct.ι (fun b' ↦ Y₁.entry a b' ⊗ (MatVec.tensorObj Y₂ Y₃).entry b' d) b := by
      rw [matAssocHom_comp_assoc, biproduct.ι_map, ← id_tensorHom,
        ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom, Category.id_comp, biproduct.ι_map]
    simpa only [Category.assoc] using hL.trans hR.symm
  leftUnitor_naturality f := MatVec.hom_ext fun a c ↦ by
    apply biproduct.hom_ext'
    intro b
    by_cases h : a = b
    · subst h
      simp only [MatVec.comp_toFun, MatVec.whiskerLeft, MatVec.leftUnitor, biproduct.ι_map_assoc,
        biproduct.ι_desc, biproduct.ι_desc_assoc, dite_true, eqToHom_refl, Category.comp_id,
        Category.assoc]
      rw [whisker_exchange_assoc, leftUnitor_naturality]
    · exact (isZero_tensor_left (isZero_matUnitEntry_of_ne h) _).eq_of_src _ _
  rightUnitor_naturality f := MatVec.hom_ext fun a c ↦ by
    apply biproduct.hom_ext'
    intro b
    by_cases h : b = c
    · subst h
      simp only [MatVec.comp_toFun, MatVec.whiskerRight, MatVec.rightUnitor, biproduct.ι_map_assoc,
        biproduct.ι_desc, biproduct.ι_desc_assoc, dite_true, eqToHom_refl, Category.comp_id,
        Category.assoc]
      rw [← whisker_exchange_assoc, rightUnitor_naturality]
    · exact (isZero_tensor_right _ (isZero_matUnitEntry_of_ne h)).eq_of_src _ _
  pentagon W X Y Z := MatVec.hom_ext fun a e ↦ by
    apply biproduct_rightTensor_ext
    intro c d
    apply (cancel_epi ((rightDistributor (fun b ↦ W.entry a b ⊗ X.entry b c) (Y.entry c d)).inv ▷
      Z.entry d e)).mp
    apply (cancel_epi (rightDistributor
      (fun b ↦ (W.entry a b ⊗ X.entry b c) ⊗ Y.entry c d) (Z.entry d e)).inv).mp
    apply biproduct.hom_ext'
    intro b
    have hι_left :
        (biproduct.ι (fun b' ↦ ((W.entry a b' ⊗ X.entry b' c) ⊗ Y.entry c d) ⊗ Z.entry d e) b ≫
          (rightDistributor (fun b' ↦ (W.entry a b' ⊗ X.entry b' c) ⊗ Y.entry c d)
            (Z.entry d e)).inv) ≫
          ((rightDistributor (fun b' ↦ W.entry a b' ⊗ X.entry b' c) (Y.entry c d)).inv ▷
            Z.entry d e) =
        ((biproduct.ι (fun b' ↦ W.entry a b' ⊗ X.entry b' c) b ▷ Y.entry c d) ▷ Z.entry d e) := by
      rw [Category.assoc, biproduct_ι_comp_rightDistributor_inv_assoc, ← comp_whiskerRight,
        biproduct_ι_comp_rightDistributor_inv]
    simp only [MatVec.comp_toFun, ← Category.assoc]
    rw [hι_left]
    have hL :
        (((biproduct.ι (fun b' ↦ W.entry a b' ⊗ X.entry b' c) b ▷ Y.entry c d) ▷ Z.entry d e) ≫
            (biproduct.ι (fun c' ↦ (MatVec.tensorObj W X).entry a c' ⊗ Y.entry c' d) c ▷
              Z.entry d e) ≫
            biproduct.ι (fun d' ↦ (MatVec.tensorObj (MatVec.tensorObj W X) Y).entry a d' ⊗
              Z.entry d' e) d) ≫
          (MatVec.whiskerRight (MatVec.associator W X Y).hom Z).toFun a e ≫
          (MatVec.associator W (MatVec.tensorObj X Y) Z).hom.toFun a e ≫
          (MatVec.whiskerLeft W (MatVec.associator X Y Z).hom).toFun a e =
        ((α_ (W.entry a b) (X.entry b c) (Y.entry c d)).hom ▷ Z.entry d e) ≫
          (α_ (W.entry a b) (X.entry b c ⊗ Y.entry c d) (Z.entry d e)).hom ≫
          (W.entry a b ◁ (α_ (X.entry b c) (Y.entry c d) (Z.entry d e)).hom) ≫
          (W.entry a b ◁ (X.entry b c ◁ biproduct.ι (fun d' ↦ Y.entry c d' ⊗ Z.entry d' e) d)) ≫
          (W.entry a b ◁ biproduct.ι (fun c' ↦ X.entry b c' ⊗
            (MatVec.tensorObj Y Z).entry c' e) c) ≫
          biproduct.ι (fun b' ↦ W.entry a b' ⊗
            (MatVec.tensorObj X (MatVec.tensorObj Y Z)).entry b' e) b := by
      dsimp only [MatVec.associator, MatVec.whiskerRight, MatVec.whiskerLeft]
      simp only [Category.assoc, biproduct.ι_map_assoc]
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        Category.assoc (biproduct.ι _ b ▷ _), matAssocHom_comp]
      simp only [comp_whiskerRight, Category.assoc]
      rw [matAssocHom_comp_assoc W (MatVec.tensorObj X Y) Z a b d e,
        associator_naturality_middle_assoc, biproduct.ι_map,
        ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
        Category.assoc (biproduct.ι _ c ▷ _), matAssocHom_comp]
      simp only [whiskerLeft_comp, Category.assoc]
    have hR :
        (((biproduct.ι (fun b' ↦ W.entry a b' ⊗ X.entry b' c) b ▷ Y.entry c d) ▷ Z.entry d e) ≫
            (biproduct.ι (fun c' ↦ (MatVec.tensorObj W X).entry a c' ⊗ Y.entry c' d) c ▷
              Z.entry d e) ≫
            biproduct.ι (fun d' ↦ (MatVec.tensorObj (MatVec.tensorObj W X) Y).entry a d' ⊗
              Z.entry d' e) d) ≫
          (MatVec.associator (MatVec.tensorObj W X) Y Z).hom.toFun a e ≫
          (MatVec.associator W X (MatVec.tensorObj Y Z)).hom.toFun a e =
        (α_ (W.entry a b ⊗ X.entry b c) (Y.entry c d) (Z.entry d e)).hom ≫
          (α_ (W.entry a b) (X.entry b c) (Y.entry c d ⊗ Z.entry d e)).hom ≫
          (W.entry a b ◁ (X.entry b c ◁ biproduct.ι (fun d' ↦ Y.entry c d' ⊗ Z.entry d' e) d)) ≫
          (W.entry a b ◁ biproduct.ι (fun c' ↦ X.entry b c' ⊗
            (MatVec.tensorObj Y Z).entry c' e) c) ≫
          biproduct.ι (fun b' ↦ W.entry a b' ⊗
            (MatVec.tensorObj X (MatVec.tensorObj Y Z)).entry b' e) b := by
      dsimp only [MatVec.associator]
      simp only [Category.assoc]
      rw [matAssocHom_comp_assoc (MatVec.tensorObj W X) Y Z a c d e,
        associator_naturality_left_assoc, ← whisker_exchange_assoc,
        matAssocHom_comp W X (MatVec.tensorObj Y Z) a b c e, ← associator_naturality_right_assoc]
    have hLR := hL.trans ((pentagon_assoc (W.entry a b) (X.entry b c) (Y.entry c d)
      (Z.entry d e) _).trans hR.symm)
    simpa only [Category.assoc] using hLR
  triangle X Y := MatVec.hom_ext fun a d ↦ by
    apply biproduct_rightTensor_ext
    intro b c
    by_cases h : b = c
    · subst h
      dsimp only [MatVec.comp_toFun, MatVec.associator, MatVec.whiskerLeft, MatVec.whiskerRight,
        MatVec.leftUnitor, MatVec.rightUnitor]
      rw [matAssocHom_comp_assoc X (MatVec.tensorUnit k m) Y a b b d,
        biproduct.ι_map, biproduct.ι_map]
      simp only [← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc, biproduct.ι_desc, dite_true,
        eqToHom_refl, Category.comp_id]
      rw [whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc, triangle_assoc,
        ← comp_whiskerRight_assoc]
    · exact (isZero_tensor_left (isZero_tensor_right _ (isZero_matUnitEntry_of_ne h)) _).eq_of_src
        _ _

@[simp] theorem MatVec.tensorObj_entry {m : ℕ} (X Y : MatVec k m) (a c : Fin m) :
    (X ⊗ Y).entry a c = ⨁ fun b : Fin m ↦ X.entry a b ⊗ Y.entry b c := rfl

@[simp] theorem MatVec.tensorUnit_entry {m : ℕ} (a b : Fin m) :
    (𝟙_ (MatVec k m)).entry a b = if a = b then 𝟙_ (FGModuleCat.{u} k) else 0 := rfl

@[simp] theorem MatVec.whiskerLeft_toFun {m : ℕ} (X : MatVec k m) {Y₁ Y₂ : MatVec k m}
    (f : Y₁ ⟶ Y₂) (a c : Fin m) :
    (X ◁ f).toFun a c = biproduct.map fun b ↦ X.entry a b ◁ f.toFun b c := rfl

@[simp] theorem MatVec.whiskerRight_toFun {m : ℕ} {X₁ X₂ : MatVec k m} (f : X₁ ⟶ X₂)
    (Y : MatVec k m) (a c : Fin m) :
    (f ▷ Y).toFun a c = biproduct.map fun b ↦ f.toFun a b ▷ Y.entry b c := rfl

instance MatVec.instMonoidalPreadditive (m : ℕ) : MonoidalPreadditive (MatVec k m) where
  whiskerLeft_zero := MatVec.hom_ext fun _ _ ↦ by
    apply biproduct.hom_ext'; intro _
    simp only [MatVec.whiskerLeft_toFun, MatVec.zero_toFun, biproduct.ι_map, whiskerLeft_zero,
      zero_comp, comp_zero]
  zero_whiskerRight := MatVec.hom_ext fun _ _ ↦ by
    apply biproduct.hom_ext'; intro _
    simp only [MatVec.whiskerRight_toFun, MatVec.zero_toFun, biproduct.ι_map, zero_whiskerRight,
      zero_comp, comp_zero]
  whiskerLeft_add _ _ := MatVec.hom_ext fun _ _ ↦ by
    apply biproduct.hom_ext'; intro _
    simp only [MatVec.whiskerLeft_toFun, MatVec.add_toFun, biproduct.ι_map, whiskerLeft_add,
      Preadditive.comp_add, Preadditive.add_comp]
  add_whiskerRight _ _ := MatVec.hom_ext fun _ _ ↦ by
    apply biproduct.hom_ext'; intro _
    simp only [MatVec.whiskerRight_toFun, MatVec.add_toFun, biproduct.ι_map, add_whiskerRight,
      Preadditive.comp_add, Preadditive.add_comp]

instance MatVec.instMonoidalLinear (m : ℕ) : MonoidalLinear k (MatVec k m) where
  whiskerLeft_smul _ _ _ _ _ := MatVec.hom_ext fun _ _ ↦ by
    apply biproduct.hom_ext'; intro _
    simp only [MatVec.whiskerLeft_toFun, MatVec.smul_toFun, biproduct.ι_map,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]
  smul_whiskerRight _ _ _ _ _ := MatVec.hom_ext fun _ _ ↦ by
    apply biproduct.hom_ext'; intro _
    simp only [MatVec.whiskerRight_toFun, MatVec.smul_toFun, biproduct.ι_map,
      MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]

/-- Transpose-dual exact pairing on `MatVec k m`: whenever each `(a, b)`-entry of `X` has an exact
pairing with the `(b, a)`-entry of `Y`, the matrices `X` and `Y` form an exact pairing. -/
@[instance_reducible, expose]
noncomputable def MatVec.exactPairing {m : ℕ} (X Y : MatVec k m)
    [∀ a b : Fin m, ExactPairing (X.entry a b) (Y.entry b a)] : ExactPairing X Y where
  coevaluation' :=
    ⟨fun a c ↦
      if h : a = c then
        eqToHom (by subst h; simp only [MatVec.tensorUnit_entry, ite_true]) ≫
          biproduct.lift fun b ↦
            η_ (X.entry a b) (Y.entry b a) ≫ eqToHom (by subst h; rfl)
      else 0⟩
  evaluation' :=
    ⟨fun a c ↦
      if h : a = c then
        (biproduct.desc fun b ↦
          eqToHom (by subst h; rfl) ≫ ε_ (X.entry b a) (Y.entry a b)) ≫
          eqToHom (by subst h; simp only [MatVec.tensorUnit_entry, ite_true])
      else 0⟩
  coevaluation_evaluation' := MatVec.hom_ext fun a d ↦ by
    apply biproduct.hom_ext'; intro c
    apply biproduct.hom_ext; intro b
    by_cases hcd : c = d
    · subst hcd
      by_cases hab : a = b
      · subst hab
        simp only [MatVec.comp_toFun, MatVec.whiskerLeft_toFun, MatVec.whiskerRight_toFun,
          Category.assoc, biproduct.ι_map_assoc, biproduct.map_π, dite_true,
          eqToHom_refl, Category.comp_id, Category.id_comp]
        change (Y.entry a c ◁ (eqToHom _ ≫ biproduct.lift fun e ↦
            η_ (X.entry c e) (Y.entry e c) ≫ eqToHom rfl)) ≫
            biproduct.ι (fun c' ↦ Y.entry a c' ⊗ (X ⊗ Y).entry c' c) c ≫
            MatVec.assocInv Y X Y a c ≫
            biproduct.π (fun b' ↦ (Y ⊗ X).entry a b' ⊗ Y.entry b' c) a ≫
            (((biproduct.desc fun b' ↦ eqToHom rfl ≫ ε_ (X.entry b' a) (Y.entry a b')) ≫
              eqToHom _) ▷ Y.entry a c) =
          biproduct.ι (fun b' ↦ Y.entry a b' ⊗ (𝟙_ (MatVec k m)).entry b' c) c ≫
            (MatVec.rightUnitor Y).hom.toFun a c ≫ (MatVec.leftUnitor Y).inv.toFun a c ≫
            biproduct.π (fun b' ↦ (𝟙_ (MatVec k m)).entry a b' ⊗ Y.entry b' c) a
        simp only [MatVec.rightUnitor, MatVec.leftUnitor, MatVec.tensorUnit_entry,
          MatVec.tensorObj_entry, biproduct.ι_desc_assoc, biproduct.ι_π_self, dite_true,
          eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc]
        have hlift :
            (biproduct.lift fun e : Fin m ↦ η_ (X.entry c e) (Y.entry e c)) =
              ∑ e : Fin m, η_ (X.entry c e) (Y.entry e c) ≫
                biproduct.ι (fun e' ↦ X.entry c e' ⊗ Y.entry e' c) e := by
          apply biproduct.hom_ext; intro e
          simp [Preadditive.sum_comp, biproduct.ι_π, comp_dite]
        rw [whiskerLeft_comp_assoc, hlift, whiskerLeft_sum, Preadditive.sum_comp,
          Finset.sum_eq_single a]
        · rw [whiskerLeft_comp_assoc, matAssocInv_comp_assoc Y X Y a c a c]
          simp only [biproduct.ι_π_self_assoc]
          rw [← comp_whiskerRight, biproduct.ι_desc_assoc, comp_whiskerRight]
          simp only [ExactPairing.coevaluation_evaluation_assoc]
        · intro e _ hea
          rw [whiskerLeft_comp_assoc, matAssocInv_comp_assoc Y X Y a c e c]
          rw [biproduct.ι_π_ne_assoc _ hea, zero_comp, comp_zero, comp_zero, comp_zero]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · exact (isZero_tensor_left (isZero_matUnitEntry_of_ne hab) _).eq_of_tgt _ _
    · exact (isZero_tensor_right _ (isZero_matUnitEntry_of_ne hcd)).eq_of_src _ _
  evaluation_coevaluation' := MatVec.hom_ext fun a d ↦ by
    apply biproduct.hom_ext'; intro b
    apply biproduct.hom_ext; intro c
    by_cases hab : a = b
    · subst hab
      by_cases hcd : c = d
      · subst hcd
        simp only [MatVec.comp_toFun, MatVec.whiskerLeft_toFun, MatVec.whiskerRight_toFun,
          Category.assoc, biproduct.ι_map_assoc, biproduct.map_π, dite_true,
          eqToHom_refl, Category.comp_id, Category.id_comp]
        change ((eqToHom _ ≫ biproduct.lift fun e ↦
            η_ (X.entry a e) (Y.entry e a) ≫ eqToHom rfl) ▷ X.entry a c) ≫
            biproduct.ι (fun b' ↦ (X ⊗ Y).entry a b' ⊗ X.entry b' c) a ≫
            MatVec.assocHom X Y X a c ≫
            biproduct.π (fun c' ↦ X.entry a c' ⊗ (Y ⊗ X).entry c' c) c ≫
            (X.entry a c ◁ ((biproduct.desc fun b' ↦
              eqToHom rfl ≫ ε_ (X.entry b' c) (Y.entry c b')) ≫ eqToHom _)) =
          biproduct.ι (fun b' ↦ (𝟙_ (MatVec k m)).entry a b' ⊗ X.entry b' c) a ≫
            (MatVec.leftUnitor X).hom.toFun a c ≫ (MatVec.rightUnitor X).inv.toFun a c ≫
            biproduct.π (fun b' ↦ X.entry a b' ⊗ (𝟙_ (MatVec k m)).entry b' c) c
        simp only [MatVec.leftUnitor, MatVec.rightUnitor, MatVec.tensorUnit_entry,
          MatVec.tensorObj_entry, biproduct.ι_desc_assoc, biproduct.ι_π_self, dite_true,
          eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc]
        have hlift :
            (biproduct.lift fun e : Fin m ↦ η_ (X.entry a e) (Y.entry e a)) =
              ∑ e : Fin m, η_ (X.entry a e) (Y.entry e a) ≫
                biproduct.ι (fun e' ↦ X.entry a e' ⊗ Y.entry e' a) e := by
          apply biproduct.hom_ext; intro e
          simp [Preadditive.sum_comp, biproduct.ι_π, comp_dite]
        rw [comp_whiskerRight_assoc, hlift, sum_whiskerRight, Preadditive.sum_comp,
          Finset.sum_eq_single c]
        · rw [comp_whiskerRight_assoc, matAssocHom_comp_assoc X Y X a c a c]
          simp only [biproduct.ι_π_self_assoc]
          rw [← whiskerLeft_comp, biproduct.ι_desc_assoc, whiskerLeft_comp]
          simp only [ExactPairing.evaluation_coevaluation_assoc]
        · intro e _ hec
          rw [comp_whiskerRight_assoc, matAssocHom_comp_assoc X Y X a e a c]
          rw [biproduct.ι_π_ne_assoc _ hec, zero_comp, comp_zero, comp_zero, comp_zero]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · exact (isZero_tensor_right _ (isZero_matUnitEntry_of_ne hcd)).eq_of_tgt _ _
    · exact (isZero_tensor_left (isZero_matUnitEntry_of_ne hab) _).eq_of_src _ _

/-- The transpose-dual of a matrix of vector spaces: `(X.transposeDual).entry a b = (X.entry b a)ᘁ`.
-/
noncomputable abbrev MatVec.transposeDual {m : ℕ} (X : MatVec k m) : MatVec k m where
  entry a b := (X.entry b a)ᘁ

noncomputable instance MatVec.instRightRigidCategory (m : ℕ) :
    RightRigidCategory (MatVec k m) where
  rightDual X :=
    { rightDual := X.transposeDual
      exact := @MatVec.exactPairing _ _ _ X X.transposeDual fun _ _ ↦ inferInstance }

noncomputable instance MatVec.instLeftRigidCategory (m : ℕ) :
    LeftRigidCategory (MatVec k m) where
  leftDual X :=
    let : RigidCategory (FGModuleCat.{u} k) :=
      BraidedCategory.rigidCategoryOfRightRigidCategory
    { leftDual := ⟨fun a b ↦ ᘁ(X.entry b a)⟩
      exact := @MatVec.exactPairing _ _ _ ⟨fun a b ↦ ᘁ(X.entry b a)⟩ X fun _ _ ↦ inferInstance }

noncomputable instance MatVec.instRigidCategory (m : ℕ) : RigidCategory (MatVec k m) where

/-- When `m > 0`, the unit object of `MatVec k m` is nonzero, confirming non-degeneracy of the
matrix-category summands. -/
theorem MatVec.not_isZero_unit {m : ℕ} (hm : 0 < m) : ¬ IsZero (𝟙_ (MatVec k m)) := by
  intro hz
  have h00 : IsZero ((𝟙_ (MatVec k m)).entry ⟨0, hm⟩ ⟨0, hm⟩) :=
    (MatVec.isZero_iff _).mp hz ⟨0, hm⟩ ⟨0, hm⟩
  simp only [MatVec.tensorUnit_entry, ite_true] at h00
  let : RigidCategory (FGModuleCat.{u} k) :=
    BraidedCategory.rigidCategoryOfRightRigidCategory
  have : IsTensorCategory k (FGModuleCat.{u} k) := FGModuleCat.isTensorCategory k
  exact IsRingCategory.not_isZero_unit (k := k) (A := FGModuleCat.{u} k) h00

end MatVecDef

section DirectSumMatVecDef

variable (k : Type u) [Field k]

/-- The finite direct sum category `⨁_{i ∈ I} Mat_{n i}(Vec)`, whose objects are families of
`n i × n i` matrices of finite-dimensional `k`-vector spaces. -/
structure DirectSumMatVec {I : Type u} (n : I → ℕ) where
  /-- The `i`-th summand in `Mat_{n i}(Vec)`. -/
  summand : ∀ i : I, MatVec k (n i)

variable {k} {I : Type u} {n : I → ℕ}

/-- Componentwise morphisms in `DirectSumMatVec k n`. -/
@[ext]
structure DirectSumMatVec.Hom (X Y : DirectSumMatVec k n) where
  /-- Morphism on each summand `Mat_{n i}(Vec)`. -/
  toFun : ∀ i : I, X.summand i ⟶ Y.summand i

instance DirectSumMatVec.instCategory : Category.{u} (DirectSumMatVec k n) where
  Hom X Y := DirectSumMatVec.Hom X Y
  id X := ⟨fun i ↦ 𝟙 (X.summand i)⟩
  comp f g := ⟨fun i ↦ f.toFun i ≫ g.toFun i⟩

theorem DirectSumMatVec.hom_ext {X Y : DirectSumMatVec k n} {f g : X ⟶ Y}
    (h : ∀ i : I, f.toFun i = g.toFun i) : f = g :=
  DirectSumMatVec.Hom.ext (funext h)

@[simp] theorem DirectSumMatVec.id_toFun (X : DirectSumMatVec k n) (i : I) :
    (𝟙 X : X ⟶ X).toFun i = 𝟙 (X.summand i) := rfl

@[simp] theorem DirectSumMatVec.comp_toFun {X Y Z : DirectSumMatVec k n}
    (f : X ⟶ Y) (g : Y ⟶ Z) (i : I) : (f ≫ g).toFun i = f.toFun i ≫ g.toFun i := rfl

instance DirectSumMatVec.instPreadditive : Preadditive (DirectSumMatVec k n) where
  homGroup _ _ :=
    { zero := ⟨fun _ ↦ 0⟩
      add f g := ⟨fun i ↦ f.toFun i + g.toFun i⟩
      neg f := ⟨fun i ↦ -f.toFun i⟩
      sub f g := ⟨fun i ↦ f.toFun i - g.toFun i⟩
      nsmul m f := ⟨fun i ↦ m • f.toFun i⟩
      zsmul z f := ⟨fun i ↦ z • f.toFun i⟩
      add_assoc _ _ _ := DirectSumMatVec.hom_ext fun _ ↦ add_assoc _ _ _
      zero_add _ := DirectSumMatVec.hom_ext fun _ ↦ zero_add _
      add_zero _ := DirectSumMatVec.hom_ext fun _ ↦ add_zero _
      nsmul_zero _ := DirectSumMatVec.hom_ext fun _ ↦ zero_nsmul _
      nsmul_succ _ _ := DirectSumMatVec.hom_ext fun _ ↦ succ_nsmul _ _
      zsmul_zero' _ := DirectSumMatVec.hom_ext fun _ ↦ zero_zsmul _
      zsmul_succ' m f := DirectSumMatVec.hom_ext fun i ↦ SubNegMonoid.zsmul_succ' m (f.toFun i)
      zsmul_neg' m f := DirectSumMatVec.hom_ext fun i ↦ SubNegMonoid.zsmul_neg' m (f.toFun i)
      sub_eq_add_neg _ _ := DirectSumMatVec.hom_ext fun _ ↦ sub_eq_add_neg _ _
      neg_add_cancel _ := DirectSumMatVec.hom_ext fun _ ↦ neg_add_cancel _
      add_comm _ _ := DirectSumMatVec.hom_ext fun _ ↦ add_comm _ _ }
  add_comp _ _ _ _ _ _ := DirectSumMatVec.hom_ext fun _ ↦ Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := DirectSumMatVec.hom_ext fun _ ↦ Preadditive.comp_add _ _ _ _ _ _

@[simp] theorem DirectSumMatVec.zero_toFun {X Y : DirectSumMatVec k n} (i : I) :
    (0 : X ⟶ Y).toFun i = 0 := rfl

@[simp] theorem DirectSumMatVec.add_toFun {X Y : DirectSumMatVec k n} (f g : X ⟶ Y) (i : I) :
    (f + g).toFun i = f.toFun i + g.toFun i := rfl

@[simp] theorem DirectSumMatVec.neg_toFun {X Y : DirectSumMatVec k n} (f : X ⟶ Y) (i : I) :
    (-f).toFun i = -f.toFun i := rfl

@[simp] theorem DirectSumMatVec.sub_toFun {X Y : DirectSumMatVec k n} (f g : X ⟶ Y) (i : I) :
    (f - g).toFun i = f.toFun i - g.toFun i := rfl

instance DirectSumMatVec.instLinear : Linear k (DirectSumMatVec k n) where
  homModule _ _ :=
    { smul c f := ⟨fun i ↦ c • f.toFun i⟩
      one_smul _ := DirectSumMatVec.hom_ext fun _ ↦ one_smul k _
      mul_smul c₁ c₂ _ := DirectSumMatVec.hom_ext fun _ ↦ mul_smul c₁ c₂ _
      smul_zero c := DirectSumMatVec.hom_ext fun _ ↦ smul_zero c
      smul_add c _ _ := DirectSumMatVec.hom_ext fun _ ↦ smul_add c _ _
      add_smul c₁ c₂ _ := DirectSumMatVec.hom_ext fun _ ↦ add_smul c₁ c₂ _
      zero_smul _ := DirectSumMatVec.hom_ext fun _ ↦ zero_smul k _ }
  smul_comp _ _ _ c _ _ := DirectSumMatVec.hom_ext fun _ ↦ Linear.smul_comp _ _ _ c _ _
  comp_smul _ _ _ _ c _ := DirectSumMatVec.hom_ext fun _ ↦ Linear.comp_smul _ _ _ _ c _

@[simp] theorem DirectSumMatVec.smul_toFun {X Y : DirectSumMatVec k n} (c : k) (f : X ⟶ Y)
    (i : I) : (c • f).toFun i = c • f.toFun i := rfl

/-- Equivalence between `DirectSumMatVec k n` and `GradedObject (Σ i, Fin (n i) × Fin (n i))`. -/
@[expose]
def DirectSumMatVec.equivGraded :
    DirectSumMatVec k n ≌
      GradedObject (Σ i : I, Fin (n i) × Fin (n i)) (FGModuleCat.{u} k) where
  functor :=
    { obj X p := (X.summand p.1).entry p.2.1 p.2.2
      map f p := (f.toFun p.1).toFun p.2.1 p.2.2 }
  inverse :=
    { obj X := ⟨fun i ↦ ⟨fun a b ↦ X ⟨i, a, b⟩⟩⟩
      map f := ⟨fun i ↦ ⟨fun a b ↦ f ⟨i, a, b⟩⟩⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance DirectSumMatVec.equivGraded_functor_additive :
    (DirectSumMatVec.equivGraded (k := k) (n := n)).functor.Additive where
  map_add := rfl

instance DirectSumMatVec.instHasFiniteProducts : HasFiniteProducts (DirectSumMatVec k n) :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence
    (DirectSumMatVec.equivGraded (k := k) (n := n)).functor⟩

noncomputable instance DirectSumMatVec.instAbelian : Abelian (DirectSumMatVec k n) :=
  abelianOfEquivalence (DirectSumMatVec.equivGraded (k := k) (n := n)).functor

/-- An object of `DirectSumMatVec k n` is zero if and only if every summand is zero. -/
theorem DirectSumMatVec.isZero_iff (X : DirectSumMatVec k n) :
    IsZero X ↔ ∀ i : I, IsZero (X.summand i) :=
  ⟨fun hX i ↦ (IsZero.iff_id_eq_zero _).mpr <|
      congrArg (fun f : X ⟶ X ↦ f.toFun i) ((IsZero.iff_id_eq_zero X).mp hX),
   fun h ↦ (IsZero.iff_id_eq_zero X).mpr <|
      DirectSumMatVec.hom_ext fun i ↦ (IsZero.iff_id_eq_zero (X.summand i)).mp (h i)⟩

/-- A morphism in `DirectSumMatVec k n` is an isomorphism iff each summand component is. -/
theorem DirectSumMatVec.isIso_iff {X Y : DirectSumMatVec k n} (f : X ⟶ Y) :
    IsIso f ↔ ∀ i : I, IsIso (f.toFun i) :=
  ⟨fun _ i ↦ ⟨⟨(inv f).toFun i, congrArg (fun u : X ⟶ X ↦ u.toFun i) (IsIso.hom_inv_id f),
      congrArg (fun u : Y ⟶ Y ↦ u.toFun i) (IsIso.inv_hom_id f)⟩⟩,
   fun _ ↦ ⟨⟨⟨fun i ↦ inv (f.toFun i)⟩,
      DirectSumMatVec.hom_ext fun i ↦ IsIso.hom_inv_id (f.toFun i),
      DirectSumMatVec.hom_ext fun i ↦ IsIso.inv_hom_id (f.toFun i)⟩⟩⟩

/-- Coordinate evaluation functor `DirectSumMatVec k n ⥤ MatVec k (n i)`. -/
@[expose]
def DirectSumMatVec.evalSummand (i : I) : DirectSumMatVec k n ⥤ MatVec k (n i) where
  obj X := X.summand i
  map f := f.toFun i

@[simp] theorem DirectSumMatVec.evalSummand_obj (i : I) (X : DirectSumMatVec k n) :
    (DirectSumMatVec.evalSummand i).obj X = X.summand i := rfl

@[simp] theorem DirectSumMatVec.evalSummand_map (i : I) {X Y : DirectSumMatVec k n} (f : X ⟶ Y) :
    (DirectSumMatVec.evalSummand i).map f = f.toFun i := rfl

instance DirectSumMatVec.evalSummand_preservesFiniteLimits (i : I) :
    PreservesFiniteLimits (DirectSumMatVec.evalSummand (k := k) (n := n) i) :=
  ⟨fun _ _ _ ↦ ⟨fun {_} ↦ ⟨fun hc ↦
    ⟨isLimitOfReflects (MatVec.equivGraded (k := k) (n i)).functor <|
      isLimitOfReflects (piEquivalenceFunctorDiscrete (Fin (n i) × Fin (n i))
        (FGModuleCat.{u} k)).functor <|
      evaluationJointlyReflectsLimits _ fun ⟨⟨a, b⟩⟩ ↦
        isLimitOfPreserves ((DirectSumMatVec.equivGraded (k := k) (n := n)).functor ⋙
          GradedObject.eval (C := FGModuleCat.{u} k) ⟨i, a, b⟩) hc⟩⟩⟩⟩

instance DirectSumMatVec.evalSummand_preservesFiniteColimits (i : I) :
    PreservesFiniteColimits (DirectSumMatVec.evalSummand (k := k) (n := n) i) :=
  ⟨fun _ _ _ ↦ ⟨fun {_} ↦ ⟨fun hc ↦
    ⟨isColimitOfReflects (MatVec.equivGraded (k := k) (n i)).functor <|
      isColimitOfReflects (piEquivalenceFunctorDiscrete (Fin (n i) × Fin (n i))
        (FGModuleCat.{u} k)).functor <|
      evaluationJointlyReflectsColimits _ fun ⟨⟨a, b⟩⟩ ↦
        isColimitOfPreserves ((DirectSumMatVec.equivGraded (k := k) (n := n)).functor ⋙
          GradedObject.eval (C := FGModuleCat.{u} k) ⟨i, a, b⟩) hc⟩⟩⟩⟩

noncomputable instance DirectSumMatVec.instMonoidalCategory :
    MonoidalCategory (DirectSumMatVec k n) where
  tensorObj X Y := ⟨fun i ↦ X.summand i ⊗ Y.summand i⟩
  whiskerLeft X _ _ f := ⟨fun i ↦ X.summand i ◁ f.toFun i⟩
  whiskerRight f Y := ⟨fun i ↦ f.toFun i ▷ Y.summand i⟩
  tensorHom f g := ⟨fun i ↦ f.toFun i ⊗ₘ g.toFun i⟩
  tensorUnit := ⟨fun i ↦ 𝟙_ (MatVec k (n i))⟩
  associator X Y Z :=
    { hom := ⟨fun i ↦ (α_ (X.summand i) (Y.summand i) (Z.summand i)).hom⟩
      inv := ⟨fun i ↦ (α_ (X.summand i) (Y.summand i) (Z.summand i)).inv⟩
      hom_inv_id := DirectSumMatVec.hom_ext fun _ ↦ Iso.hom_inv_id _
      inv_hom_id := DirectSumMatVec.hom_ext fun _ ↦ Iso.inv_hom_id _ }
  leftUnitor X :=
    { hom := ⟨fun i ↦ (λ_ (X.summand i)).hom⟩, inv := ⟨fun i ↦ (λ_ (X.summand i)).inv⟩
      hom_inv_id := DirectSumMatVec.hom_ext fun _ ↦ Iso.hom_inv_id _
      inv_hom_id := DirectSumMatVec.hom_ext fun _ ↦ Iso.inv_hom_id _ }
  rightUnitor X :=
    { hom := ⟨fun i ↦ (ρ_ (X.summand i)).hom⟩, inv := ⟨fun i ↦ (ρ_ (X.summand i)).inv⟩
      hom_inv_id := DirectSumMatVec.hom_ext fun _ ↦ Iso.hom_inv_id _
      inv_hom_id := DirectSumMatVec.hom_ext fun _ ↦ Iso.inv_hom_id _ }
  tensorHom_def f g := DirectSumMatVec.hom_ext fun i ↦
    MonoidalCategory.tensorHom_def (f.toFun i) (g.toFun i)
  id_tensorHom_id X Y := DirectSumMatVec.hom_ext fun i ↦
    id_tensorHom_id (X.summand i) (Y.summand i)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := DirectSumMatVec.hom_ext fun i ↦
    tensorHom_comp_tensorHom (f₁.toFun i) (f₂.toFun i) (g₁.toFun i) (g₂.toFun i)
  whiskerLeft_id X Y := DirectSumMatVec.hom_ext fun i ↦ whiskerLeft_id (X.summand i) (Y.summand i)
  id_whiskerRight X Y := DirectSumMatVec.hom_ext fun i ↦ id_whiskerRight (X.summand i) (Y.summand i)
  associator_naturality f₁ f₂ f₃ := DirectSumMatVec.hom_ext fun i ↦
    associator_naturality (f₁.toFun i) (f₂.toFun i) (f₃.toFun i)
  leftUnitor_naturality f := DirectSumMatVec.hom_ext fun i ↦ leftUnitor_naturality (f.toFun i)
  rightUnitor_naturality f := DirectSumMatVec.hom_ext fun i ↦ rightUnitor_naturality (f.toFun i)
  pentagon W X Y Z := DirectSumMatVec.hom_ext fun i ↦
    pentagon (W.summand i) (X.summand i) (Y.summand i) (Z.summand i)
  triangle X Y := DirectSumMatVec.hom_ext fun i ↦ triangle (X.summand i) (Y.summand i)

@[simp] theorem DirectSumMatVec.tensorObj_summand (X Y : DirectSumMatVec k n) (i : I) :
    (X ⊗ Y).summand i = X.summand i ⊗ Y.summand i := rfl

@[simp] theorem DirectSumMatVec.tensorUnit_summand (i : I) :
    (𝟙_ (DirectSumMatVec k n)).summand i = 𝟙_ (MatVec k (n i)) := rfl

@[simp] theorem DirectSumMatVec.whiskerLeft_toFun (X : DirectSumMatVec k n)
    {Y₁ Y₂ : DirectSumMatVec k n} (f : Y₁ ⟶ Y₂) (i : I) :
    (X ◁ f).toFun i = X.summand i ◁ f.toFun i := rfl

@[simp] theorem DirectSumMatVec.whiskerRight_toFun {X₁ X₂ : DirectSumMatVec k n} (f : X₁ ⟶ X₂)
    (Y : DirectSumMatVec k n) (i : I) : (f ▷ Y).toFun i = f.toFun i ▷ Y.summand i := rfl

@[simp] theorem DirectSumMatVec.associator_hom_toFun (X Y Z : DirectSumMatVec k n) (i : I) :
    (α_ X Y Z).hom.toFun i = (α_ (X.summand i) (Y.summand i) (Z.summand i)).hom := rfl

@[simp] theorem DirectSumMatVec.leftUnitor_hom_toFun (X : DirectSumMatVec k n) (i : I) :
    (λ_ X).hom.toFun i = (λ_ (X.summand i)).hom := rfl

@[simp] theorem DirectSumMatVec.rightUnitor_hom_toFun (X : DirectSumMatVec k n) (i : I) :
    (ρ_ X).hom.toFun i = (ρ_ (X.summand i)).hom := rfl

instance DirectSumMatVec.instMonoidalPreadditive : MonoidalPreadditive (DirectSumMatVec k n) where
  whiskerLeft_zero := DirectSumMatVec.hom_ext fun _ ↦ MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := DirectSumMatVec.hom_ext fun _ ↦ MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add f g := DirectSumMatVec.hom_ext fun i ↦
    MonoidalPreadditive.whiskerLeft_add (f.toFun i) (g.toFun i)
  add_whiskerRight f g := DirectSumMatVec.hom_ext fun i ↦
    MonoidalPreadditive.add_whiskerRight (f.toFun i) (g.toFun i)

instance DirectSumMatVec.instMonoidalLinear : MonoidalLinear k (DirectSumMatVec k n) where
  whiskerLeft_smul X _ _ r f := DirectSumMatVec.hom_ext fun i ↦
    MonoidalLinear.whiskerLeft_smul (X.summand i) r (f.toFun i)
  smul_whiskerRight r _ _ f Z := DirectSumMatVec.hom_ext fun i ↦
    MonoidalLinear.smul_whiskerRight r (f.toFun i) (Z.summand i)

noncomputable instance DirectSumMatVec.instRightRigidCategory :
    RightRigidCategory (DirectSumMatVec k n) where
  rightDual X :=
    { rightDual := ⟨fun i ↦ (X.summand i)ᘁ⟩
      exact :=
        { coevaluation' := ⟨fun i ↦ η_ (X.summand i) (X.summand i)ᘁ⟩
          evaluation' := ⟨fun i ↦ ε_ (X.summand i) (X.summand i)ᘁ⟩
          coevaluation_evaluation' := DirectSumMatVec.hom_ext fun i ↦
            ExactPairing.coevaluation_evaluation (X.summand i) (X.summand i)ᘁ
          evaluation_coevaluation' := DirectSumMatVec.hom_ext fun i ↦
            ExactPairing.evaluation_coevaluation (X.summand i) (X.summand i)ᘁ } }

noncomputable instance DirectSumMatVec.instLeftRigidCategory :
    LeftRigidCategory (DirectSumMatVec k n) where
  leftDual X :=
    { leftDual := ⟨fun i ↦ ᘁ(X.summand i)⟩
      exact :=
        { coevaluation' := ⟨fun i ↦ η_ ᘁ(X.summand i) (X.summand i)⟩
          evaluation' := ⟨fun i ↦ ε_ ᘁ(X.summand i) (X.summand i)⟩
          coevaluation_evaluation' := DirectSumMatVec.hom_ext fun i ↦
            ExactPairing.coevaluation_evaluation ᘁ(X.summand i) (X.summand i)
          evaluation_coevaluation' := DirectSumMatVec.hom_ext fun i ↦
            ExactPairing.evaluation_coevaluation ᘁ(X.summand i) (X.summand i) } }

noncomputable instance DirectSumMatVec.instRigidCategory : RigidCategory (DirectSumMatVec k n) where

/-- Forgetful functor from `DirectSumMatVec k n` to `FGModuleCat k` taking the finite product of
all matrix entries. -/
private noncomputable def DirectSumMatVec.totalForget [Fintype I] :
    DirectSumMatVec k n ⥤ FGModuleCat.{u} k where
  obj X := FGModuleCat.of k (∀ p : Σ i : I, Fin (n i) × Fin (n i),
    (X.summand p.1).entry p.2.1 p.2.2)
  map f := FGModuleCat.ofHom
    { toFun v p := ((f.toFun p.1).toFun p.2.1 p.2.2).hom.hom (v p)
      map_add' _ _ := by funext p; exact map_add _ _ _
      map_smul' _ _ := by funext p; exact map_smul _ _ _ }
  map_id _ := by ext v p; rfl
  map_comp _ _ := by ext v p; rfl

private instance DirectSumMatVec.totalForget_preservesMonomorphisms [Fintype I] :
    (DirectSumMatVec.totalForget (k := k) (n := n)).PreservesMonomorphisms where
  preserves f hf := by
    have hmod : Mono ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map
        ((DirectSumMatVec.totalForget (k := k) (n := n)).map f)) := by
      rw [ModuleCat.mono_iff_injective]
      intro v w hvw
      funext p
      have hmono_p : Mono (((DirectSumMatVec.equivGraded (k := k) (n := n)).functor ⋙
          GradedObject.eval (C := FGModuleCat.{u} k) p).map f) := inferInstance
      have hmono_p' : Mono ((f.toFun p.1).toFun p.2.1 p.2.2) := hmono_p
      have hmono_mod : Mono ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map
          ((f.toFun p.1).toFun p.2.1 p.2.2)) :=
        (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_mono ((f.toFun p.1).toFun p.2.1 p.2.2)
      rw [ModuleCat.mono_iff_injective] at hmono_mod
      exact hmono_mod (congrFun hvw p)
    exact Functor.mono_of_mono_map (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) hmod

private instance DirectSumMatVec.totalForget_reflectsIsomorphisms [Fintype I] :
    (DirectSumMatVec.totalForget (k := k) (n := n)).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    rw [DirectSumMatVec.isIso_iff]; intro i
    rw [MatVec.isIso_iff]; intro a b
    have hf_mod : IsIso ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map
        ((DirectSumMatVec.totalForget (k := k) (n := n)).map f)) := inferInstance
    have hbij : Function.Bijective
        ((DirectSumMatVec.totalForget (k := k) (n := n)).map f).hom.hom :=
      (ConcreteCategory.isIso_iff_bijective
        ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map
          ((DirectSumMatVec.totalForget (k := k) (n := n)).map f))).mp hf_mod
    have hbij_p : Function.Bijective ((f.toFun i).toFun a b).hom.hom := by
      classical
      let p₀ : Σ i : I, Fin (n i) × Fin (n i) := ⟨i, a, b⟩
      constructor
      · intro x y hxy
        let vx : ∀ p : Σ i : I, Fin (n i) × Fin (n i),
            (X.summand p.1).entry p.2.1 p.2.2 := fun p ↦ if hp : p = p₀ then hp ▸ x else 0
        let vy : ∀ p : Σ i : I, Fin (n i) × Fin (n i),
            (X.summand p.1).entry p.2.1 p.2.2 := fun p ↦ if hp : p = p₀ then hp ▸ y else 0
        have heq : (DirectSumMatVec.totalForget.map f).hom.hom vx =
            (DirectSumMatVec.totalForget.map f).hom.hom vy := by
          funext p
          change ((f.toFun p.1).toFun p.2.1 p.2.2).hom.hom (vx p) =
            ((f.toFun p.1).toFun p.2.1 p.2.2).hom.hom (vy p)
          by_cases hp : p = p₀
          · subst hp; simpa [vx, vy] using hxy
          · simp [vx, vy, hp]
        simpa [vx, vy] using congrFun (hbij.injective heq) p₀
      · intro y
        let vy : ∀ p : Σ i : I, Fin (n i) × Fin (n i),
            (Y.summand p.1).entry p.2.1 p.2.2 := fun p ↦ if hp : p = p₀ then hp ▸ y else 0
        obtain ⟨vx, hvx⟩ := hbij.surjective vy
        refine ⟨vx p₀, ?_⟩
        have h0 : ((f.toFun p₀.1).toFun p₀.2.1 p₀.2.2).hom.hom (vx p₀) = vy p₀ := congrFun hvx p₀
        simpa [vy, p₀] using h0
    have hiso_mod : IsIso ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map
        ((f.toFun i).toFun a b)) :=
      (ConcreteCategory.isIso_iff_bijective
        ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map ((f.toFun i).toFun a b))).mpr hbij_p
    exact isIso_of_reflects_iso ((f.toFun i).toFun a b)
      (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))

variable (k) (n) in
/-- For any finite index set `I`, the finite direct sum
`DirectSumMatVec k n = ⨁_{i ∈ I} Mat_{n i}(Vec)` is a multitensor category over `k`. -/
theorem DirectSumMatVec.isMultitensorCategory [Finite I] :
    IsMultitensorCategory k (DirectSumMatVec k n) := by
  have := Fintype.ofFinite I
  have : IsHomFiniteCategory k (DirectSumMatVec k n) :=
    { finiteDimensional_hom X Y := by
        let e : (X ⟶ Y) ≃ₗ[k]
            ∀ p : Σ i : I, Fin (n i) × Fin (n i),
              (X.summand p.1).entry p.2.1 p.2.2 ⟶ (Y.summand p.1).entry p.2.1 p.2.2 :=
          { toFun f p := (f.toFun p.1).toFun p.2.1 p.2.2
            map_add' _ _ := rfl
            map_smul' _ _ := rfl
            invFun g := ⟨fun i ↦ ⟨fun a b ↦ g ⟨i, a, b⟩⟩⟩
            left_inv _ := rfl
            right_inv _ := rfl }
        exact Module.Finite.equiv e.symm }
  have : IsLengthAbelianCat (DirectSumMatVec k n) :=
    isLengthAbelianCat_of_preservesMono_reflectsIso
      (DirectSumMatVec.totalForget (k := k) (n := n))
  exact {}

variable (k) (n) in
/-- The `i₀`-th direct summand `Mat_{n i₀}(Vec)` viewed as a full subcategory of
`DirectSumMatVec k n`, consisting of objects supported solely at `i₀`. -/
@[expose]
def DirectSumMatVec.summandIdeal (i₀ : I) : ObjectProperty (DirectSumMatVec k n) :=
  fun X ↦ ∀ j : I, j ≠ i₀ → IsZero (X.summand j)

variable (k) (n) in
theorem DirectSumMatVec.summandIdeal_def (i₀ : I) :
    DirectSumMatVec.summandIdeal k n i₀ =
      fun X ↦ ∀ j : I, j ≠ i₀ → IsZero (X.summand j) := rfl

variable (k) (n) in
@[simp]
theorem DirectSumMatVec.summandIdeal_iff (i₀ : I) (X : DirectSumMatVec k n) :
    DirectSumMatVec.summandIdeal k n i₀ X ↔ ∀ j : I, j ≠ i₀ → IsZero (X.summand j) := Iff.rfl

/-- The tensor product of two objects from distinct direct summands `i₁ ≠ i₂` of
`⨁_{i ∈ I} Mat_{n i}(Vec)` is zero. -/
theorem DirectSumMatVec.isZero_tensor_of_distinct_summands {i₁ i₂ : I} (hne : i₁ ≠ i₂)
    {X Y : DirectSumMatVec k n}
    (hX : DirectSumMatVec.summandIdeal k n i₁ X)
    (hY : DirectSumMatVec.summandIdeal k n i₂ Y) :
    IsZero (X ⊗ Y) := by
  rw [DirectSumMatVec.isZero_iff]; intro j
  rw [DirectSumMatVec.tensorObj_summand]
  by_cases hj : j = i₁
  · subst hj; exact isZero_tensor_right (X.summand j) (hY j hne)
  · exact isZero_tensor_left (hX j hj) (Y.summand j)

/-- Each direct summand `Mat_{n i₀}(Vec)` is a two-sided Serre tensor-ideal of
`DirectSumMatVec k n`. -/
instance DirectSumMatVec.instIsTwoSidedSerreTensorIdeal_summandIdeal (i₀ : I) :
    (DirectSumMatVec.summandIdeal k n i₀).IsTwoSidedSerreTensorIdeal := by
  have : (DirectSumMatVec.summandIdeal k n i₀).IsSerreClass := by
    rw [isSerreClass_iff_exact _ ⟨0, fun j _ ↦ (DirectSumMatVec.isZero_iff 0).mp (isZero_zero _) j⟩]
    intro S hS h₁ h₃ j hj
    have hSj : (S.map (DirectSumMatVec.evalSummand j)).Exact :=
      hS.map (DirectSumMatVec.evalSummand j)
    exact hSj.isZero_X₂ ((h₁ j hj).eq_of_src _ 0) ((h₃ j hj).eq_of_tgt _ 0)
  have : (DirectSumMatVec.summandIdeal k n i₀).IsTwoSidedTensorIdeal :=
    { tensor_left X _ hY j hj := isZero_tensor_right (X.summand j) (hY j hj)
      tensor_right Y hX j hj := isZero_tensor_left (hX j hj) (Y.summand j) }
  exact {}

variable (k) (n) in
/-- The projection functor `⨁_{i ∈ I} Mat_{n i}(Vec) ⥤ ⨁_{j ∈ I \ {i₀}} Mat_{n j}(Vec)`
dropping the `i₀`-th summand. -/
@[expose]
def DirectSumMatVec.projFunctor (i₀ : I) :
    DirectSumMatVec k n ⥤ DirectSumMatVec k (fun j : { j : I // j ≠ i₀ } ↦ n j.1) where
  obj X := ⟨fun j ↦ X.summand j.1⟩
  map f := ⟨fun j ↦ f.toFun j.1⟩

@[simp]
theorem DirectSumMatVec.projFunctor_obj_summand (i₀ : I) (X : DirectSumMatVec k n)
    (j : { j : I // j ≠ i₀ }) :
    ((DirectSumMatVec.projFunctor k n i₀).obj X).summand j = X.summand j.1 := rfl

@[simp]
theorem DirectSumMatVec.projFunctor_map_toFun (i₀ : I) {X Y : DirectSumMatVec k n}
    (f : X ⟶ Y) (j : { j : I // j ≠ i₀ }) :
    ((DirectSumMatVec.projFunctor k n i₀).map f).toFun j = f.toFun j.1 := rfl

instance DirectSumMatVec.instAdditive_projFunctor (i₀ : I) :
    (DirectSumMatVec.projFunctor k n i₀).Additive where
  map_add := rfl

instance DirectSumMatVec.instLinear_projFunctor (i₀ : I) :
    (DirectSumMatVec.projFunctor k n i₀).Linear k where
  map_smul _ _ := rfl

/-- The projection functor `projFunctor k n i₀` is a strict monoidal functor. -/
noncomputable instance DirectSumMatVec.instMonoidal_projFunctor (i₀ : I) :
    (DirectSumMatVec.projFunctor k n i₀).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        { hom := ⟨fun _ ↦ 𝟙 _⟩, inv := ⟨fun _ ↦ 𝟙 _⟩
          hom_inv_id := DirectSumMatVec.hom_ext fun _ ↦ Category.id_comp _
          inv_hom_id := DirectSumMatVec.hom_ext fun _ ↦ Category.id_comp _ }
      μIso _ _ :=
        { hom := ⟨fun _ ↦ 𝟙 _⟩, inv := ⟨fun _ ↦ 𝟙 _⟩
          hom_inv_id := DirectSumMatVec.hom_ext fun _ ↦ Category.id_comp _
          inv_hom_id := DirectSumMatVec.hom_ext fun _ ↦ Category.id_comp _ }
      μIso_hom_natural_left _ _ := DirectSumMatVec.hom_ext fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right _ _ := DirectSumMatVec.hom_ext fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm
      associativity _ _ _ := DirectSumMatVec.hom_ext fun _ ↦ by
        simp only [DirectSumMatVec.comp_toFun, DirectSumMatVec.whiskerRight_toFun,
          DirectSumMatVec.whiskerLeft_toFun, DirectSumMatVec.associator_hom_toFun,
          DirectSumMatVec.projFunctor_map_toFun, DirectSumMatVec.projFunctor_obj_summand,
          DirectSumMatVec.tensorObj_summand, id_whiskerRight, whiskerLeft_id,
          Category.id_comp, Category.comp_id]
      left_unitality _ := DirectSumMatVec.hom_ext fun _ ↦ by
        simp only [DirectSumMatVec.comp_toFun, DirectSumMatVec.whiskerRight_toFun,
          DirectSumMatVec.leftUnitor_hom_toFun, DirectSumMatVec.projFunctor_map_toFun,
          DirectSumMatVec.projFunctor_obj_summand, DirectSumMatVec.tensorObj_summand,
          DirectSumMatVec.tensorUnit_summand, id_whiskerRight, Category.id_comp]
      right_unitality _ := DirectSumMatVec.hom_ext fun _ ↦ by
        simp only [DirectSumMatVec.comp_toFun, DirectSumMatVec.whiskerLeft_toFun,
          DirectSumMatVec.rightUnitor_hom_toFun, DirectSumMatVec.projFunctor_map_toFun,
          DirectSumMatVec.projFunctor_obj_summand, DirectSumMatVec.tensorObj_summand,
          DirectSumMatVec.tensorUnit_summand, whiskerLeft_id, Category.id_comp] }

private noncomputable def DirectSumMatVec.inclObjAt (i₀ : I)
    (Y : DirectSumMatVec k (fun j : { j : I // j ≠ i₀ } ↦ n j.1)) (i : I) :
    Decidable (i = i₀) → MatVec k (n i)
  | isTrue _ => 0
  | isFalse h => Y.summand ⟨i, h⟩

private noncomputable def DirectSumMatVec.inclMapAt (i₀ : I)
    {X Y : DirectSumMatVec k (fun j : { j : I // j ≠ i₀ } ↦ n j.1)} (f : X ⟶ Y) (i : I) :
    (d : Decidable (i = i₀)) →
      DirectSumMatVec.inclObjAt i₀ X i d ⟶ DirectSumMatVec.inclObjAt i₀ Y i d
  | isTrue _ => 0
  | isFalse h => f.toFun ⟨i, h⟩

private noncomputable def DirectSumMatVec.unitAt (i₀ : I) (X : DirectSumMatVec k n) (i : I) :
    (d : Decidable (i = i₀)) →
      X.summand i ⟶ DirectSumMatVec.inclObjAt i₀ ((DirectSumMatVec.projFunctor k n i₀).obj X) i d
  | isTrue _ => 0
  | isFalse _ => 𝟙 (X.summand i)

private noncomputable def DirectSumMatVec.counitAt (i₀ : I)
    (Y : DirectSumMatVec k (fun j : { j : I // j ≠ i₀ } ↦ n j.1)) (j : { j : I // j ≠ i₀ }) :
    (d : Decidable (j.1 = i₀)) → DirectSumMatVec.inclObjAt i₀ Y j.1 d ⟶ Y.summand j
  | isTrue h => absurd h j.2
  | isFalse _ => 𝟙 (Y.summand j)

private noncomputable def DirectSumMatVec.inclFunctor [DecidableEq I] (i₀ : I) :
    DirectSumMatVec k (fun j : { j : I // j ≠ i₀ } ↦ n j.1) ⥤ DirectSumMatVec k n where
  obj Y := ⟨fun i ↦ DirectSumMatVec.inclObjAt i₀ Y i (decEq i i₀)⟩
  map f := ⟨fun i ↦ DirectSumMatVec.inclMapAt i₀ f i (decEq i i₀)⟩
  map_id _ := DirectSumMatVec.hom_ext fun i ↦ by
    dsimp only [DirectSumMatVec.id_toFun]
    cases decEq i i₀ with
    | isTrue _ => exact (isZero_zero (MatVec k (n i))).eq_of_src _ _
    | isFalse _ => rfl
  map_comp _ _ := DirectSumMatVec.hom_ext fun i ↦ by
    dsimp only [DirectSumMatVec.comp_toFun]
    cases decEq i i₀ with
    | isTrue _ => exact (isZero_zero (MatVec k (n i))).eq_of_src _ _
    | isFalse _ => rfl

private lemma DirectSumMatVec.unitAt_nat (i₀ : I) {X Y : DirectSumMatVec k n}
    (f : X ⟶ Y) (i : I) : ∀ d : Decidable (i = i₀),
      f.toFun i ≫ DirectSumMatVec.unitAt i₀ Y i d =
        DirectSumMatVec.unitAt i₀ X i d ≫
          DirectSumMatVec.inclMapAt i₀ ((DirectSumMatVec.projFunctor k n i₀).map f) i d
  | isTrue _ => (isZero_zero (MatVec k (n i))).eq_of_tgt _ _
  | isFalse _ => (Category.comp_id _).trans (Category.id_comp _).symm

private lemma DirectSumMatVec.counitAt_nat (i₀ : I)
    {X Y : DirectSumMatVec k (fun j : { j : I // j ≠ i₀ } ↦ n j.1)}
    (f : X ⟶ Y) (j : { j : I // j ≠ i₀ }) : ∀ d : Decidable (j.1 = i₀),
      DirectSumMatVec.inclMapAt i₀ f j.1 d ≫ DirectSumMatVec.counitAt i₀ Y j d =
        DirectSumMatVec.counitAt i₀ X j d ≫ f.toFun j
  | isTrue h => absurd h j.2
  | isFalse _ => (Category.comp_id _).trans (Category.id_comp _).symm

private lemma DirectSumMatVec.leftTriAt (i₀ : I) (X : DirectSumMatVec k n)
    (j : { j : I // j ≠ i₀ }) : ∀ d : Decidable (j.1 = i₀),
      DirectSumMatVec.unitAt i₀ X j.1 d ≫
          DirectSumMatVec.counitAt i₀ ((DirectSumMatVec.projFunctor k n i₀).obj X) j d =
        𝟙 (X.summand j.1)
  | isTrue h => absurd h j.2
  | isFalse _ => Category.id_comp _

private lemma DirectSumMatVec.unitAt_eq_id_heq (i₀ : I) (X : DirectSumMatVec k n) (i : I)
    (hne : i ≠ i₀) : ∀ d : Decidable (i = i₀),
      HEq (DirectSumMatVec.unitAt i₀ X i d) (𝟙 (X.summand i))
  | isTrue h => absurd h hne
  | isFalse _ => HEq.rfl

private lemma DirectSumMatVec.counitAt_eq_id_heq (i₀ : I)
    (Y : DirectSumMatVec k (fun j : { j : I // j ≠ i₀ } ↦ n j.1)) (j : { j : I // j ≠ i₀ }) :
    ∀ d : Decidable (j.1 = i₀), HEq (DirectSumMatVec.counitAt i₀ Y j d) (𝟙 (Y.summand j))
  | isTrue h => absurd h j.2
  | isFalse _ => HEq.rfl

private lemma DirectSumMatVec.inclMapAt_eq_heq (i₀ : I)
    {X Y : DirectSumMatVec k (fun j : { j : I // j ≠ i₀ } ↦ n j.1)} (f : X ⟶ Y) (i : I)
    (hne : i ≠ i₀) : ∀ d : Decidable (i = i₀),
      HEq (DirectSumMatVec.inclMapAt i₀ f i d) (f.toFun ⟨i, hne⟩)
  | isTrue h => absurd h hne
  | isFalse _ => HEq.rfl

private lemma comp_eq_id_of_heq {C : Type u} [Category.{v} C] {A B D : C}
    (f : A ⟶ B) (g : B ⟶ A) (hAB : A = B) (hAD : A = D) (hf : HEq f (𝟙 D)) (hg : HEq g (𝟙 D)) :
    f ≫ g = 𝟙 A := by subst hAB; subst hAD; rw [eq_of_heq hf, eq_of_heq hg, Category.id_comp]

private lemma DirectSumMatVec.rightTriAt [DecidableEq I] (i₀ : I)
    (Y : DirectSumMatVec k (fun j : { j : I // j ≠ i₀ } ↦ n j.1)) (i : I) :
    DirectSumMatVec.unitAt i₀ ((DirectSumMatVec.inclFunctor (k := k) (n := n) i₀).obj Y) i
          (decEq i i₀) ≫
        DirectSumMatVec.inclMapAt i₀
          ⟨fun j ↦ DirectSumMatVec.counitAt i₀ Y j (decEq j.1 i₀)⟩ i (decEq i i₀) =
      𝟙 (((DirectSumMatVec.inclFunctor (k := k) (n := n) i₀).obj Y).summand i) := by
  by_cases h : i = i₀
  · have hz : IsZero (((DirectSumMatVec.inclFunctor (k := k) (n := n) i₀).obj Y).summand i) := by
      change IsZero (DirectSumMatVec.inclObjAt i₀ Y i (decEq i i₀))
      rw [Subsingleton.elim (decEq i i₀) (isTrue h)]; exact isZero_zero (MatVec k (n i))
    exact hz.eq_of_src _ _
  · have hAD : ((DirectSumMatVec.inclFunctor (k := k) (n := n) i₀).obj Y).summand i =
        Y.summand ⟨i, h⟩ := by
      change DirectSumMatVec.inclObjAt i₀ Y i (decEq i i₀) = Y.summand ⟨i, h⟩
      rw [Subsingleton.elim (decEq i i₀) (isFalse h)]; rfl
    have hAB : ((DirectSumMatVec.inclFunctor (k := k) (n := n) i₀).obj Y).summand i =
        DirectSumMatVec.inclObjAt i₀ ((DirectSumMatVec.projFunctor k n i₀).obj
          ((DirectSumMatVec.inclFunctor (k := k) (n := n) i₀).obj Y)) i (decEq i i₀) := by
      rw [Subsingleton.elim (decEq i i₀) (isFalse h)]; rfl
    exact comp_eq_id_of_heq _ _ hAB hAD
      ((DirectSumMatVec.unitAt_eq_id_heq i₀ _ i h (decEq i i₀)).trans (by rw [hAD]))
      ((DirectSumMatVec.inclMapAt_eq_heq i₀ _ i h (decEq i i₀)).trans
        (DirectSumMatVec.counitAt_eq_id_heq i₀ Y ⟨i, h⟩ (decEq i i₀)))

private noncomputable def DirectSumMatVec.projAdjIncl [DecidableEq I] (i₀ : I) :
    DirectSumMatVec.projFunctor k n i₀ ⊣ DirectSumMatVec.inclFunctor (k := k) (n := n) i₀ :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app X := ⟨fun i ↦ DirectSumMatVec.unitAt i₀ X i (decEq i i₀)⟩
          naturality _ _ f := DirectSumMatVec.hom_ext fun i ↦
            DirectSumMatVec.unitAt_nat i₀ f i (decEq i i₀) }
      counit :=
        { app Y := ⟨fun j ↦ DirectSumMatVec.counitAt i₀ Y j (decEq j.1 i₀)⟩
          naturality _ _ f := DirectSumMatVec.hom_ext fun j ↦
            DirectSumMatVec.counitAt_nat i₀ f j (decEq j.1 i₀) }
      left_triangle := by
        ext X; refine DirectSumMatVec.hom_ext fun j ↦ ?_
        change DirectSumMatVec.unitAt i₀ X j.1 (decEq j.1 i₀) ≫ 𝟙 _ ≫
          DirectSumMatVec.counitAt i₀ ((DirectSumMatVec.projFunctor k n i₀).obj X) j
            (decEq j.1 i₀) = 𝟙 (X.summand j.1)
        rw [Category.id_comp]; exact DirectSumMatVec.leftTriAt i₀ X j (decEq j.1 i₀)
      right_triangle := by
        ext Y; refine DirectSumMatVec.hom_ext fun i ↦ ?_
        dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          Functor.associator_inv_app, NatTrans.id_app, Functor.comp_obj, Functor.id_obj,
          DirectSumMatVec.comp_toFun, DirectSumMatVec.id_toFun, DirectSumMatVec.inclFunctor]
        rw [Category.id_comp]; exact DirectSumMatVec.rightTriAt i₀ Y i }

private noncomputable def DirectSumMatVec.inclPreimageAt (i₀ : I)
    {X Y : DirectSumMatVec k (fun j : { j : I // j ≠ i₀ } ↦ n j.1)}
    (j : { j : I // j ≠ i₀ }) :
    (d : Decidable (j.1 = i₀)) →
      (DirectSumMatVec.inclObjAt i₀ X j.1 d ⟶ DirectSumMatVec.inclObjAt i₀ Y j.1 d) →
        (X.summand j ⟶ Y.summand j)
  | isTrue h, _ => absurd h j.2
  | isFalse _, g => g

private lemma DirectSumMatVec.inclPreimageAt_heq (i₀ : I)
    {X Y : DirectSumMatVec k (fun j : { j : I // j ≠ i₀ } ↦ n j.1)} (j : { j : I // j ≠ i₀ }) :
    ∀ (d : Decidable (j.1 = i₀))
      (u : DirectSumMatVec.inclObjAt i₀ X j.1 d ⟶ DirectSumMatVec.inclObjAt i₀ Y j.1 d),
      HEq (DirectSumMatVec.inclPreimageAt i₀ j d u) u
  | isTrue h, _ => absurd h j.2
  | isFalse _, _ => HEq.rfl

private instance DirectSumMatVec.inclFunctor_full [DecidableEq I] (i₀ : I) :
    (DirectSumMatVec.inclFunctor (k := k) (n := n) i₀).Full where
  map_surjective {X Y} g :=
    ⟨⟨fun j ↦ DirectSumMatVec.inclPreimageAt i₀ j (decEq j.1 i₀) (g.toFun j.1)⟩,
      DirectSumMatVec.hom_ext fun i ↦ by
        by_cases h : i = i₀
        · have hz : IsZero (((DirectSumMatVec.inclFunctor (k := k) (n := n) i₀).obj X).summand i) :=
            by
              change IsZero (DirectSumMatVec.inclObjAt i₀ X i (decEq i i₀))
              rw [Subsingleton.elim (decEq i i₀) (isTrue h)]; exact isZero_zero (MatVec k (n i))
          exact hz.eq_of_src _ _
        · exact eq_of_heq ((DirectSumMatVec.inclMapAt_eq_heq i₀ _ i h (decEq i i₀)).trans
            (DirectSumMatVec.inclPreimageAt_heq i₀ ⟨i, h⟩ (decEq i i₀) (g.toFun i)))⟩

private instance DirectSumMatVec.inclFunctor_faithful [DecidableEq I] (i₀ : I) :
    (DirectSumMatVec.inclFunctor (k := k) (n := n) i₀).Faithful where
  map_injective {X Y} f g hfg := DirectSumMatVec.hom_ext fun j ↦ by
    have h := congrArg (fun u : (DirectSumMatVec.inclFunctor (k := k) (n := n) i₀).obj X ⟶
        (DirectSumMatVec.inclFunctor (k := k) (n := n) i₀).obj Y ↦ u.toFun j.1) hfg
    change DirectSumMatVec.inclMapAt i₀ f j.1 (decEq j.1 i₀) =
      DirectSumMatVec.inclMapAt i₀ g j.1 (decEq j.1 i₀) at h
    cases hd : decEq j.1 i₀ with
    | isTrue he => exact absurd he j.2
    | isFalse _ => rw [hd] at h; exact h

/-- The projection `projFunctor k n i₀` is a Serre localization of `DirectSumMatVec k n` at
`(summandIdeal k n i₀).isoModSerre`. -/
theorem DirectSumMatVec.projFunctor_isLocalization (i₀ : I) :
    (DirectSumMatVec.projFunctor k n i₀).IsLocalization
      (DirectSumMatVec.summandIdeal k n i₀).isoModSerre := by
  classical
  have hloc := (DirectSumMatVec.projAdjIncl (k := k) (n := n) i₀).isLocalization
  have hW : (MorphismProperty.isomorphisms _).inverseImage (DirectSumMatVec.projFunctor k n i₀) =
      (DirectSumMatVec.summandIdeal k n i₀).isoModSerre := by
    ext X Y f
    change IsIso ((DirectSumMatVec.projFunctor k n i₀).map f) ↔
      (DirectSumMatVec.summandIdeal k n i₀).isoModSerre f
    rw [DirectSumMatVec.isIso_iff, (DirectSumMatVec.summandIdeal k n i₀).isoModSerre_iff,
      (DirectSumMatVec.summandIdeal k n i₀).monoModSerre_iff,
      (DirectSumMatVec.summandIdeal k n i₀).epiModSerre_iff]
    simp only [DirectSumMatVec.projFunctor_map_toFun, DirectSumMatVec.summandIdeal_iff,
      Subtype.forall]
    refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨hker, hcok⟩ j hj ↦ ?_⟩
    · have : IsIso (f.toFun j) := h j hj
      exact (isZero_kernel_of_mono (f.toFun j)).of_iso
        (PreservesKernel.iso (DirectSumMatVec.evalSummand j) f)
    · have : IsIso (f.toFun j) := h j hj
      exact (isZero_cokernel_of_epi (f.toFun j)).of_iso
        (PreservesCokernel.iso (DirectSumMatVec.evalSummand j) f)
    · have : Mono (f.toFun j) := Preadditive.mono_of_isZero_kernel _
        ((hker j hj).of_iso (PreservesKernel.iso (DirectSumMatVec.evalSummand j) f).symm)
      have : Epi (f.toFun j) := Preadditive.epi_of_isZero_cokernel _
        ((hcok j hj).of_iso (PreservesCokernel.iso (DirectSumMatVec.evalSummand j) f).symm)
      exact isIso_of_mono_of_epi (f.toFun j)
  rwa [← hW]

/-- The Gabriel quotient `(⨁_{i ∈ I} Mat_{n i}(Vec)) / Mat_{n i₀}(Vec)` is canonically equivalent
to `⨁_{j ∈ I \ {i₀}} Mat_{n j}(Vec)`. -/
noncomputable def DirectSumMatVec.serreQuotEquiv (i₀ : I) :
    SerreQuot (DirectSumMatVec.summandIdeal k n i₀) ≌
      DirectSumMatVec k (fun j : { j : I // j ≠ i₀ } ↦ n j.1) :=
  have : (DirectSumMatVec.projFunctor k n i₀).IsLocalization
      (DirectSumMatVec.summandIdeal k n i₀).isoModSerre :=
    DirectSumMatVec.projFunctor_isLocalization i₀
  Localization.uniq (canonFunctor (DirectSumMatVec.summandIdeal k n i₀))
    (DirectSumMatVec.projFunctor k n i₀)
    (DirectSumMatVec.summandIdeal k n i₀).isoModSerre

end DirectSumMatVecDef

end Example47

end Papers.arxiv_2403_06244
