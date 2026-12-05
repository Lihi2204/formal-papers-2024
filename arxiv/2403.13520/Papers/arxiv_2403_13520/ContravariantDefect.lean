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

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Papers.arxiv_2403_13520.BassTorsionAndAutonomy
public import Papers.arxiv_2403_13520.CovariantDefect
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.FactorThrough

import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.Data.ZMod.Basic
import TauCeti.CategoryTheory.Preadditive.Yoneda

/-!
# The Contravariant Defect and Cotorsion

This module formalizes the contravariant defect and cotorsion results in Section 4
(, lines 556–582) and Section 5 (line 606) of Alex Martsinkovsky, *The defect,
the Malgrange functor, and linear control systems* (`arXiv:2403.13520v1`):

* **Definition 4.12**: the defect `v(F) := F(Λ)` of an arbitrary additive contravariant functor
  `F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}`, equipped with its canonical left `Λ`-module
  structure induced by right multiplication on `Λ`;
* exactness of `v` as a covariant additive functor `contraDefectFunctor` (preserving finite limits
  and finite colimits) and the equivalence `IsZero (contraDefect F) ↔ IsZero (F.obj (op Λ))`;
* **Example 4.13**: `v(\underline{-, A}) ≃ 0` for the contravariant Hom modulo projectives;
* **Remark 4.14**: the Yoneda form `v(F) ≃+ Nat((-, Λ), F)`;
* **Example 4.15** & Section 5 (line 606): the injective trace `\mathrm{Tr}_{\mathcal{I}}(A)`,
  the cotorsion coradical `\mathfrak{q}(A) := A / \mathrm{Tr}_{\mathcal{I}}(A)`, and the canonical
  `Λ`-linear isomorphism `v(\overline{-, A}) ≃ₗ[Λ] \mathfrak{q}(A)` for the contravariant Hom
  modulo injectives, together with a nontriviality check on `ℤ`.

## Main declarations

* `Papers.arxiv_2403_13520.ContraDefectCarrier`, `Papers.arxiv_2403_13520.contraDefect`,
  `Papers.arxiv_2403_13520.contraDefectFunctor`: the contravariant defect `v(F) = F(Λ)` as an
  exact additive functor into `ModuleCat.{v} Λ`.
* `Papers.arxiv_2403_13520.isZero_contraDefect_iff`: `v(F) = 0` iff `F(Λ) = 0`.
* `Papers.arxiv_2403_13520.projStableContraHomObj`,
  `Papers.arxiv_2403_13520.isZero_contraDefect_projStableContraHomObj`: vanishing of
  `v(\underline{-, A})`.
* `Papers.arxiv_2403_13520.contraDefectYonedaAddEquiv`: Yoneda description
  `v(F) ≃+ Nat((-, Λ), F)`.
* `Papers.arxiv_2403_13520.injectiveTrace`, `Papers.arxiv_2403_13520.cotorsion`,
  `Papers.arxiv_2403_13520.injStableContraHomObj`,
  `Papers.arxiv_2403_13520.mem_injectiveTrace_iff_mem_injIdeal`,
  `Papers.arxiv_2403_13520.contraDefectInjStableContraHomLinearEquiv`,
  `Papers.arxiv_2403_13520.nontrivial_cotorsion_int`: the cotorsion coradical
  `\mathfrak{q}(A)` and the isomorphism `v(\overline{-, A}) ≃ₗ[Λ] \mathfrak{q}(A)`.

## Source correspondence

Formalizes Section 4 (, lines 556–582) and Section 5 (line 606) of
`main.tex` (`arXiv:2403.13520v1`):
* Definition 4.12 (lines 558–562): `ContraDefectCarrier`, `contraDefect`, `contraDefectFunctor`,
  `instPreservesFiniteLimitsContraDefectFunctor`,
  `instPreservesFiniteColimitsContraDefectFunctor`, `isZero_contraDefect_iff`.
* Example 4.13 (lines 563–565): `projStableContraHomObj`,
  `isZero_contraDefect_projStableContraHomObj`.
* Remark 4.14 (lines 567–573): `contraDefectYonedaAddEquiv`.
* Example 4.15 & Section 5 (lines 575–581, 606): `injectiveTrace`, `cotorsion`,
  `injStableContraHomObj`, `mem_injectiveTrace_iff_mem_injIdeal`,
  `contraDefectInjStableContraHomLinearEquiv`.

## Formalization Notes

None.
-/

public section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Papers.arxiv_2403_13520

section ContravariantDefect

/-- Wrapper equipping the abelian group `F(Λ)` of an additive contravariant functor
`F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}` with its canonical left `Λ`-module structure
induced by right multiplication on the regular module `Λ`. -/
@[ext]
structure ContraDefectCarrier {Λ : Type v} [Ring Λ]
    (F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}) [F.Additive] where
  /-- The underlying element of `F(Λ)`. -/
  val : F.obj (op (ModuleCat.of Λ Λ))

/-- Equivalence between `ContraDefectCarrier F` and `F(Λ)`. -/
@[expose] def contraDefectCarrierEquiv {Λ : Type v} [Ring Λ]
    (F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}) [F.Additive] :
    ContraDefectCarrier F ≃ F.obj (op (ModuleCat.of Λ Λ)) where
  toFun := ContraDefectCarrier.val
  invFun := ContraDefectCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

private theorem mulRightRegularHom_add_nat {Λ : Type v} [Ring Λ] (n : ℕ) :
    mulRightRegularHom ((n + 1 : ℕ) : Λ) =
      mulRightRegularHom (n : Λ) + mulRightRegularHom (1 : Λ) := by
  rw [Nat.cast_succ, mulRightRegularHom_add]

private theorem mulRightRegularHom_add_int {Λ : Type v} [Ring Λ] (n : ℕ) :
    mulRightRegularHom (((n.succ : ℕ) : ℤ) : Λ) =
      mulRightRegularHom ((n : ℤ) : Λ) + mulRightRegularHom (1 : Λ) := by
  rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_succ, mulRightRegularHom_add]

/-- Canonical `AddCommGroup` structure on `ContraDefectCarrier F`, inherited from `F(Λ)` while
routing `ℕ`- and `ℤ`-scalar actions through `mulRightRegularHom` so `Module ℤ` agrees
definitionally with `instModuleContraDefectCarrier`. -/
instance instAddCommGroupContraDefectCarrier {Λ : Type v} [Ring Λ]
    (F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}) [F.Additive] :
    AddCommGroup (ContraDefectCarrier F) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := ContraDefectCarrier.ext (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := ContraDefectCarrier.ext (zero_add x.val)
  add_zero x := ContraDefectCarrier.ext (add_zero x.val)
  nsmul n x := ⟨(F.map (mulRightRegularHom (n : Λ)).op).hom x.val⟩
  nsmul_zero x := ContraDefectCarrier.ext <| by
    change (F.map (mulRightRegularHom ((0 : ℕ) : Λ)).op).hom x.val = 0
    rw [Nat.cast_zero, mulRightRegularHom_zero, op_zero, F.map_zero]
    rfl
  nsmul_succ n x := ContraDefectCarrier.ext <| by
    change (F.map (mulRightRegularHom ((n + 1 : ℕ) : Λ)).op).hom x.val =
      (F.map (mulRightRegularHom (n : Λ)).op).hom x.val + x.val
    rw [mulRightRegularHom_add_nat, op_add, F.map_add]
    change (F.map (mulRightRegularHom (n : Λ)).op).hom x.val +
      (F.map (mulRightRegularHom (1 : Λ)).op).hom x.val = _
    rw [mulRightRegularHom_one, op_id, F.map_id]
    rfl
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := ContraDefectCarrier.ext (sub_eq_add_neg x.val y.val)
  zsmul z x := ⟨(F.map (mulRightRegularHom (z : Λ)).op).hom x.val⟩
  zsmul_zero' x := ContraDefectCarrier.ext <| by
    change (F.map (mulRightRegularHom ((0 : ℤ) : Λ)).op).hom x.val = 0
    rw [Int.cast_zero, mulRightRegularHom_zero, op_zero, F.map_zero]
    rfl
  zsmul_succ' n x := ContraDefectCarrier.ext <| by
    change (F.map (mulRightRegularHom (((n.succ : ℕ) : ℤ) : Λ)).op).hom x.val =
      (F.map (mulRightRegularHom ((n : ℤ) : Λ)).op).hom x.val + x.val
    rw [mulRightRegularHom_add_int, op_add, F.map_add]
    change (F.map (mulRightRegularHom ((n : ℤ) : Λ)).op).hom x.val +
      (F.map (mulRightRegularHom (1 : Λ)).op).hom x.val = _
    rw [mulRightRegularHom_one, op_id, F.map_id]
    rfl
  zsmul_neg' n x := ContraDefectCarrier.ext <| by
    change (F.map (mulRightRegularHom (Int.negSucc n : Λ)).op).hom x.val =
      -((F.map (mulRightRegularHom (((n.succ : ℕ) : ℤ) : Λ)).op).hom x.val)
    have hneg : mulRightRegularHom (Int.negSucc n : Λ) =
        -mulRightRegularHom (((n.succ : ℕ) : ℤ) : Λ) :=
      ModuleCat.hom_ext (LinearMap.ext fun y ↦ by
        change (mulRightRegularHom (Int.negSucc n : Λ)).hom y =
          -((mulRightRegularHom (((n.succ : ℕ) : ℤ) : Λ)).hom y)
        rw [mulRightRegularHom_hom_apply, mulRightRegularHom_hom_apply,
          Int.cast_negSucc, Int.cast_natCast, mul_neg])
    rw [hneg, op_neg, F.map_neg]
    rfl
  neg_add_cancel x := ContraDefectCarrier.ext (neg_add_cancel x.val)
  add_comm x y := ContraDefectCarrier.ext (add_comm x.val y.val)

@[simp]
theorem contraDefectCarrier_val_zero {Λ : Type v} [Ring Λ]
    (F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}) [F.Additive] :
    (0 : ContraDefectCarrier F).val = 0 := by
  rfl

@[simp]
theorem contraDefectCarrier_val_add {Λ : Type v} [Ring Λ]
    {F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}} [F.Additive]
    (x y : ContraDefectCarrier F) :
    (x + y).val = x.val + y.val := by
  rfl

/-- Canonical left `Λ`-module structure on `ContraDefectCarrier F` via
`r • x = F.map (mulRightRegularHom r).op x`. -/
instance instModuleContraDefectCarrier {Λ : Type v} [Ring Λ]
    (F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}) [F.Additive] :
    Module Λ (ContraDefectCarrier F) where
  smul r x := ⟨(F.map (mulRightRegularHom r).op).hom x.val⟩
  one_smul x := ContraDefectCarrier.ext <| by
    change (F.map (mulRightRegularHom (1 : Λ)).op).hom x.val = x.val
    rw [mulRightRegularHom_one, op_id, F.map_id]; rfl
  mul_smul r s x := ContraDefectCarrier.ext <| by
    change (F.map (mulRightRegularHom (r * s)).op).hom x.val =
      (F.map (mulRightRegularHom r).op).hom ((F.map (mulRightRegularHom s).op).hom x.val)
    rw [mulRightRegularHom_mul, op_comp, F.map_comp]; rfl
  smul_zero r := ContraDefectCarrier.ext <| by
    change (F.map (mulRightRegularHom r).op).hom (0 : ContraDefectCarrier F).val =
      (0 : ContraDefectCarrier F).val
    simp [contraDefectCarrier_val_zero]
  smul_add r x y := ContraDefectCarrier.ext <| by
    change (F.map (mulRightRegularHom r).op).hom (x + y).val =
      ((⟨(F.map (mulRightRegularHom r).op).hom x.val⟩ +
        ⟨(F.map (mulRightRegularHom r).op).hom y.val⟩ : ContraDefectCarrier F)).val
    simp [contraDefectCarrier_val_add]
  add_smul r s x := ContraDefectCarrier.ext <| by
    change (F.map (mulRightRegularHom (r + s)).op).hom x.val =
      ((⟨(F.map (mulRightRegularHom r).op).hom x.val⟩ +
        ⟨(F.map (mulRightRegularHom s).op).hom x.val⟩ : ContraDefectCarrier F)).val
    rw [contraDefectCarrier_val_add, mulRightRegularHom_add, op_add, F.map_add]; rfl
  zero_smul x := ContraDefectCarrier.ext <| by
    change (F.map (mulRightRegularHom (0 : Λ)).op).hom x.val = (0 : ContraDefectCarrier F).val
    rw [contraDefectCarrier_val_zero, mulRightRegularHom_zero, op_zero, F.map_zero]; rfl

@[simp]
theorem contraDefectCarrier_val_smul {Λ : Type v} [Ring Λ]
    {F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}} [F.Additive]
    (r : Λ) (x : ContraDefectCarrier F) :
    (r • x).val = (F.map (mulRightRegularHom r).op).hom x.val := by
  rfl

/-- The defect `v(F) := F(Λ)` of an additive contravariant functor
`F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}`, bundled as a left `Λ`-module. -/
abbrev contraDefect {Λ : Type v} [Ring Λ]
    (F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}) [F.Additive] :
    ModuleCat.{v} Λ :=
  ModuleCat.of Λ (ContraDefectCarrier F)

/-- The contravariant defect `v` as an exact covariant functor from additive contravariant
functors `((ModuleCat.{v} Λ)ᵒᵖ ⥤+ AddCommGrpCat.{v})` to left `Λ`-modules. -/
@[expose] noncomputable def contraDefectFunctor (Λ : Type v) [Ring Λ] :
    ((ModuleCat.{v} Λ)ᵒᵖ ⥤+ AddCommGrpCat.{v}) ⥤ ModuleCat.{v} Λ where
  obj F := contraDefect F.obj
  map η := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨(η.hom.app (op (ModuleCat.of Λ Λ))).hom x.val⟩
      map_add' := fun x y ↦ ContraDefectCarrier.ext <|
        map_add (η.hom.app (op (ModuleCat.of Λ Λ))).hom x.val y.val
      map_smul' := fun r x ↦ ContraDefectCarrier.ext <|
        ConcreteCategory.congr_hom (η.hom.naturality (mulRightRegularHom r).op) x.val }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ ContraDefectCarrier.ext rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ ContraDefectCarrier.ext rfl)

theorem contraDefectFunctor_obj {Λ : Type v} [Ring Λ]
    (F : (ModuleCat.{v} Λ)ᵒᵖ ⥤+ AddCommGrpCat.{v}) :
    (contraDefectFunctor Λ).obj F = contraDefect F.obj :=
  rfl

@[simp]
theorem contraDefectFunctor_map_apply_val {Λ : Type v} [Ring Λ]
    {F G : (ModuleCat.{v} Λ)ᵒᵖ ⥤+ AddCommGrpCat.{v}} (η : F ⟶ G)
    (x : ContraDefectCarrier F.obj) :
    ((contraDefectFunctor Λ).map η x).val = (η.hom.app (op (ModuleCat.of Λ Λ))).hom x.val :=
  rfl

instance instAdditiveContraDefectFunctor (Λ : Type v) [Ring Λ] :
    (contraDefectFunctor Λ).Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ ContraDefectCarrier.ext rfl)

private local instance instIsClosedUnderLimitsAdditiveFunctor
    (C : Type u) [Category.{v} C] [Preadditive C]
    (D : Type*) [Category.{v} D] [Preadditive D]
    (J : Type*) [Category* J] [HasLimitsOfShape J D] :
    (additiveFunctor C D).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro F ⟨p⟩
    refine ⟨fun {X Y f g} ↦ ?_⟩
    apply (isLimitOfPreserves ((evaluation C D).obj Y) p.isLimit).hom_ext
    intro j
    have had := (p.prop_diag_obj j).map_add (f := f) (g := g)
    have hnat := (p.cone.π.app j).naturality
    simp only [Functor.const_obj_obj] at hnat
    calc F.map (f + g) ≫ (p.cone.π.app j).app Y
      _ = (p.cone.π.app j).app X ≫ (p.diag.obj j).map (f + g) := hnat (f + g)
      _ = (p.cone.π.app j).app X ≫ ((p.diag.obj j).map f + (p.diag.obj j).map g) := by rw [had]
      _ = (p.cone.π.app j).app X ≫ (p.diag.obj j).map f +
            (p.cone.π.app j).app X ≫ (p.diag.obj j).map g := Preadditive.comp_add _ _ _ _ _ _
      _ = F.map f ≫ (p.cone.π.app j).app Y + F.map g ≫ (p.cone.π.app j).app Y := by
            rw [← hnat f, ← hnat g]
      _ = (F.map f + F.map g) ≫ (p.cone.π.app j).app Y :=
            (Preadditive.add_comp _ _ _ _ _ _).symm

private local instance instIsClosedUnderColimitsAdditiveFunctor
    (C : Type u) [Category.{v} C] [Preadditive C]
    (D : Type*) [Category.{v} D] [Preadditive D]
    (J : Type*) [Category* J] [HasColimitsOfShape J D] :
    (additiveFunctor C D).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro F ⟨p⟩
    refine ⟨fun {X Y f g} ↦ ?_⟩
    apply (isColimitOfPreserves ((evaluation C D).obj X) p.isColimit).hom_ext
    intro j
    have had := (p.prop_diag_obj j).map_add (f := f) (g := g)
    have hnat := (p.cocone.ι.app j).naturality
    simp only [Functor.const_obj_obj] at hnat
    calc (p.cocone.ι.app j).app X ≫ F.map (f + g)
      _ = (p.diag.obj j).map (f + g) ≫ (p.cocone.ι.app j).app Y := (hnat (f + g)).symm
      _ = ((p.diag.obj j).map f + (p.diag.obj j).map g) ≫ (p.cocone.ι.app j).app Y := by
            rw [had]
      _ = (p.diag.obj j).map f ≫ (p.cocone.ι.app j).app Y +
            (p.diag.obj j).map g ≫ (p.cocone.ι.app j).app Y := Preadditive.add_comp _ _ _ _ _ _
      _ = (p.cocone.ι.app j).app X ≫ F.map f + (p.cocone.ι.app j).app X ≫ F.map g := by
            rw [hnat f, hnat g]
      _ = (p.cocone.ι.app j).app X ≫ (F.map f + F.map g) :=
            (Preadditive.comp_add _ _ _ _ _ _).symm

private noncomputable def contraDefectForgetIso (Λ : Type v) [Ring Λ] :
    contraDefectFunctor Λ ⋙ forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v} ≅
      AdditiveFunctor.forget (ModuleCat.{v} Λ)ᵒᵖ AddCommGrpCat.{v} ⋙
        (evaluation (ModuleCat.{v} Λ)ᵒᵖ AddCommGrpCat.{v}).obj (op (ModuleCat.of Λ Λ)) :=
  NatIso.ofComponents
    (fun F ↦ AddEquiv.toAddCommGrpIso
      { toFun := fun (x : ContraDefectCarrier F.obj) ↦ x.val
        invFun := fun y ↦ ⟨y⟩
        left_inv := fun x ↦ by cases x; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl })
    (fun _ ↦ by ext; rfl)

/-- The contravariant defect functor `v` preserves finite limits (is left-exact). -/
instance instPreservesFiniteLimitsContraDefectFunctor (Λ : Type v) [Ring Λ] :
    PreservesFiniteLimits (contraDefectFunctor Λ) where
  preservesFiniteLimits J _ _ := by
    have : HasLimitsOfShape J ((ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}) := inferInstance
    have hpres : PreservesLimitsOfShape J
        (contraDefectFunctor Λ ⋙ forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v}) :=
      preservesLimitsOfShape_of_natIso (contraDefectForgetIso Λ).symm
    exact preservesLimitsOfShape_of_reflects_of_preserves (contraDefectFunctor Λ)
      (forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v})

/-- The contravariant defect functor `v` preserves finite colimits (is right-exact). -/
instance instPreservesFiniteColimitsContraDefectFunctor (Λ : Type v) [Ring Λ] :
    PreservesFiniteColimits (contraDefectFunctor Λ) where
  preservesFiniteColimits J _ _ := by
    have : HasColimitsOfShape J ((ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}) := inferInstance
    have hpres : PreservesColimitsOfShape J
        (contraDefectFunctor Λ ⋙ forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v}) :=
      preservesColimitsOfShape_of_natIso (contraDefectForgetIso Λ).symm
    exact preservesColimitsOfShape_of_reflects_of_preserves (contraDefectFunctor Λ)
      (forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v})

/-- The contravariant defect `v(F)` is zero if and only if `F` vanishes on the regular module
`Λ`. -/
theorem isZero_contraDefect_iff {Λ : Type v} [Ring Λ]
    (F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}) [F.Additive] :
    IsZero (contraDefect F) ↔ IsZero (F.obj (op (ModuleCat.of Λ Λ))) := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  constructor
  · intro h
    ext x
    have hx := ConcreteCategory.congr_hom h (⟨x⟩ : ContraDefectCarrier F)
    exact congrArg ContraDefectCarrier.val hx
  · intro h
    ext x
    exact ConcreteCategory.congr_hom h x.val

/-- The contravariant Hom functor modulo projectives `\underline{(-, A)}`. -/
noncomputable abbrev projStableContraHomObj {Λ : Type u} [Ring Λ] (A : ModuleCat.{v} Λ) :
    (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v} :=
  (projIdeal Λ).quotientFunctor.op ⋙
    preadditiveYoneda.obj ((projIdeal Λ).quotientFunctor.obj A)

/-- The defect of the contravariant Hom modulo projectives vanishes:
`v(\underline{-, A}) ≃ 0`. -/
theorem isZero_contraDefect_projStableContraHomObj {Λ : Type v} [Ring Λ] (A : ModuleCat.{v} Λ) :
    IsZero (contraDefect (projStableContraHomObj A)) := by
  rw [isZero_contraDefect_iff]
  have hproj : IsZero ((projIdeal Λ).quotientFunctor.obj (ModuleCat.of Λ Λ)) := by
    rw [(projIdeal Λ).isZero_quotientFunctor_obj_iff]
    have hmem : 𝟙 (ModuleCat.of Λ Λ) ≫ 𝟙 (ModuleCat.of Λ Λ) ∈
        (projIdeal Λ).hom (ModuleCat.of Λ Λ) (ModuleCat.of Λ Λ) :=
      ObjectProperty.comp_mem_factorIdeal
        (show CategoryTheory.isProjective (ModuleCat.{v} Λ) (ModuleCat.of Λ Λ) from inferInstance)
        (𝟙 _) (𝟙 _)
    rwa [Category.comp_id] at hmem
  rw [IsZero.iff_id_eq_zero]
  ext f
  exact hproj.eq_of_src f 0

/-- Yoneda description of the contravariant defect: `v(F) ≃+ Nat((-, Λ), F)`. -/
def contraDefectYonedaAddEquiv {Λ : Type v} [Ring Λ]
    (F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}) [F.Additive] :
    contraDefect F ≃+ (preadditiveYoneda.obj (ModuleCat.of Λ Λ) ⟶ F) where
  toFun x :=
    { app := fun Z ↦ AddCommGrpCat.ofHom
        { toFun := fun (g : Z.unop ⟶ ModuleCat.of Λ Λ) ↦ (F.map g.op).hom x.val
          map_zero' := by
            change (F.map (0 : Z.unop ⟶ ModuleCat.of Λ Λ).op).hom x.val = 0
            rw [op_zero, F.map_zero]; rfl
          map_add' := fun (g₁ g₂ : Z.unop ⟶ ModuleCat.of Λ Λ) ↦ by
            change (F.map (g₁ + g₂).op).hom x.val =
              (F.map g₁.op).hom x.val + (F.map g₂.op).hom x.val
            rw [op_add, F.map_add]; rfl }
      naturality := fun Z W u ↦ by
        ext (g : Z.unop ⟶ ModuleCat.of Λ Λ)
        exact ConcreteCategory.congr_hom (F.map_comp g.op u) x.val }
  invFun η := ⟨η.app (op (ModuleCat.of Λ Λ)) (𝟙 (ModuleCat.of Λ Λ))⟩
  left_inv x := ContraDefectCarrier.ext <| by
    change (F.map (𝟙 (ModuleCat.of Λ Λ)).op).hom x.val = x.val
    rw [op_id, F.map_id]; rfl
  right_inv η := by
    refine CategoryTheory.preadditiveYoneda_obj_hom_ext ?_
    change (F.map (𝟙 (ModuleCat.of Λ Λ)).op).hom
      (η.app (op (ModuleCat.of Λ Λ)) (𝟙 (ModuleCat.of Λ Λ))) =
      η.app (op (ModuleCat.of Λ Λ)) (𝟙 (ModuleCat.of Λ Λ))
    rw [op_id, F.map_id]; rfl
  map_add' x y := by
    ext Z (g : Z.unop ⟶ ModuleCat.of Λ Λ)
    exact map_add (F.map g.op).hom x.val y.val

end ContravariantDefect

section Cotorsion

/-- The injective trace `Tr_ℐ(A)` of a left `Λ`-module `A`, defined as the sum of the images of
all `Λ`-linear maps from injective left `Λ`-modules into `A`. -/
def injectiveTrace (Λ : Type u) [Ring Λ] (A : Type v) [AddCommGroup A] [Module Λ A] :
    Submodule Λ A :=
  sSup { S : Submodule Λ A | ∃ (I : ModuleCat.{v} Λ),
    CategoryTheory.Injective I ∧ ∃ (f : I →ₗ[Λ] A), S = LinearMap.range f }

/-- The cotorsion coradical `𝔮(A) := A / Tr_ℐ(A)` of a left `Λ`-module `A`. -/
abbrev cotorsion (Λ : Type u) [Ring Λ] (A : Type v) [AddCommGroup A] [Module Λ A] : Type v :=
  A ⧸ injectiveTrace Λ A

/-- The contravariant Hom functor modulo injectives `\overline{(-, A)}`. -/
noncomputable abbrev injStableContraHomObj {Λ : Type u} [Ring Λ] (A : ModuleCat.{v} Λ) :
    (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v} :=
  (injIdeal Λ).quotientFunctor.op ⋙
    preadditiveYoneda.obj ((injIdeal Λ).quotientFunctor.obj A)

private def injectiveTraceIdeal {Λ : Type v} [Ring Λ] :
    TauCeti.MorphismIdeal (ModuleCat.{v} Λ) where
  hom X Y :=
    { carrier := { g : X ⟶ Y | ∀ f : ModuleCat.of Λ Λ ⟶ X,
        (f ≫ g).hom 1 ∈ injectiveTrace Λ Y }
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun hg₁ hg₂ f ↦ by
        rw [Preadditive.comp_add]
        exact add_mem (hg₁ f) (hg₂ f)
      neg_mem' := fun hg f ↦ by
        rw [Preadditive.comp_neg]
        exact neg_mem (hg f) }
  comp_mem_left {X Y Z} u {g} hg := fun f ↦ by
    rw [← Category.assoc]
    exact hg (f ≫ u)
  comp_mem_right {X Y Z} {g} v hg := fun f ↦ by
    rw [← Category.assoc]
    have hfun : ∀ x ∈ injectiveTrace Λ Y, v.hom x ∈ injectiveTrace Λ Z := by
      intro x hx
      have hle : injectiveTrace Λ Y ≤ (injectiveTrace Λ Z).comap v.hom := by
        refine sSup_le ?_
        intro S hS
        rcases hS with ⟨I, hI, q, rfl⟩
        intro x' hx'
        rcases hx' with ⟨y, rfl⟩
        have hmem : LinearMap.range (v.hom.comp q) ≤ injectiveTrace Λ Z :=
          le_sSup ⟨I, hI, v.hom.comp q, rfl⟩
        exact hmem ⟨y, rfl⟩
      exact hle hx
    exact hfun _ (hg f)

/-- An element `a ∈ A` belongs to the injective trace `Tr_ℐ(A)` if and only if the corresponding
map `Λ → A` sending `1 ↦ a` factors through an injective `Λ`-module. -/
theorem mem_injectiveTrace_iff_mem_injIdeal {Λ : Type v} [Ring Λ]
    (A : ModuleCat.{v} Λ) (a : A) :
    a ∈ injectiveTrace Λ A ↔
      ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A a) ∈
        (injIdeal Λ).hom (ModuleCat.of Λ Λ) A := by
  constructor
  · intro ha
    let S' : Submodule Λ A :=
      { carrier := { x : A | ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A x) ∈
          (injIdeal Λ).hom (ModuleCat.of Λ Λ) A }
        zero_mem' := by
          change ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (0 : A)) ∈
            (injIdeal Λ).hom (ModuleCat.of Λ Λ) A
          have h0 : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (0 : A)) = 0 :=
            ModuleCat.hom_ext (LinearMap.ext fun _ ↦ by simp)
          rw [h0]; exact zero_mem _
        add_mem' := fun {x y} hx hy ↦ by
          change ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (x + y)) ∈
            (injIdeal Λ).hom (ModuleCat.of Λ Λ) A
          have hadd : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (x + y)) =
              ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A x) +
                ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A y) :=
            ModuleCat.hom_ext (LinearMap.ext fun _ ↦ by simp [smul_add])
          rw [hadd]; exact add_mem hx hy
        smul_mem' := fun r {x} hx ↦ by
          change ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (r • x)) ∈
            (injIdeal Λ).hom (ModuleCat.of Λ Λ) A
          have hsmul : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (r • x)) =
              mulRightRegularHom r ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A x) :=
            ModuleCat.hom_ext (LinearMap.ext fun s ↦ by
              change s • (r • x) =
                (LinearMap.toSpanSingleton Λ A x) ((mulRightRegularHom r).hom s)
              rw [mulRightRegularHom_hom_apply, LinearMap.toSpanSingleton_apply, mul_smul])
          rw [hsmul]; exact (injIdeal Λ).comp_mem_left (mulRightRegularHom r) hx }
    have hle : injectiveTrace Λ A ≤ S' := by
      refine sSup_le ?_
      intro S hS x hx
      rcases hS with ⟨I, hI, f, rfl⟩
      rcases hx with ⟨y, rfl⟩
      have hfac : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (f y)) =
          ModuleCat.ofHom (LinearMap.toSpanSingleton Λ I y) ≫ ModuleCat.ofHom f :=
        ModuleCat.hom_ext (LinearMap.ext fun r ↦ by change r • f y = f (r • y); rw [map_smul])
      change ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (f y)) ∈
        (injIdeal Λ).hom (ModuleCat.of Λ Λ) A
      rw [hfac]; exact ObjectProperty.comp_mem_factorIdeal hI _ _
    exact hle ha
  · intro hg
    have hle : injIdeal Λ ≤ injectiveTraceIdeal := by
      refine (ObjectProperty.factorIdeal_le_iff).mpr fun {X Y I} hI i q f ↦ ?_
      have hmem : LinearMap.range q.hom ≤ injectiveTrace Λ Y := le_sSup ⟨I, hI, q.hom, rfl⟩
      exact hmem ⟨(f ≫ i).hom 1, rfl⟩
    have hone : (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A a)).hom 1 = a := one_smul Λ a
    rw [← hone]
    exact hle (ModuleCat.of Λ Λ) A hg (𝟙 (ModuleCat.of Λ Λ))

/-- The defect of the contravariant Hom modulo injectives is canonically `Λ`-linearly isomorphic
to the cotorsion coradical of the fixed argument: `v(\overline{-, A}) ≃ₗ[Λ] 𝔮(A)`. -/
noncomputable def contraDefectInjStableContraHomLinearEquiv {Λ : Type v} [Ring Λ]
    (A : ModuleCat.{v} Λ) :
    contraDefect (injStableContraHomObj A) ≃ₗ[Λ] cotorsion Λ A := by
  let qMap : ((injIdeal Λ).quotientFunctor.obj (ModuleCat.of Λ Λ) ⟶
      (injIdeal Λ).quotientFunctor.obj A) →+ cotorsion Λ A :=
    (QuotientAddGroup.lift ((injIdeal Λ).hom (ModuleCat.of Λ Λ) A)
      { toFun := fun g ↦ Submodule.Quotient.mk (p := injectiveTrace Λ A) (g.hom 1)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [Submodule.Quotient.mk_add] }
      (fun g hg ↦ by
        change Submodule.Quotient.mk (p := injectiveTrace Λ A) (g.hom 1) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        have heq : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (g.hom 1)) = g :=
          ModuleCat.hom_ext (LinearMap.ext fun r ↦ by
            change r • g.hom 1 = g.hom r
            rw [← LinearMap.map_smul_of_tower, smul_eq_mul, mul_one])
        exact (mem_injectiveTrace_iff_mem_injIdeal A (g.hom 1)).mpr (by rw [heq]; exact hg))).comp
      ((injIdeal Λ).homAddEquiv (ModuleCat.of Λ Λ) A).symm.toAddMonoidHom
  have qMap_mk (g : ModuleCat.of Λ Λ ⟶ A) :
      qMap ((injIdeal Λ).quotientFunctor.map g) =
        Submodule.Quotient.mk (p := injectiveTrace Λ A) (g.hom 1) := by
    dsimp [qMap]
    have h1 : ((injIdeal Λ).homAddEquiv (ModuleCat.of Λ Λ) A).symm
        ((injIdeal Λ).quotientFunctor.map g) = QuotientAddGroup.mk g :=
      ((injIdeal Λ).homAddEquiv (ModuleCat.of Λ Λ) A).injective (by simp)
    rw [h1, QuotientAddGroup.lift_mk]
    rfl
  let toFun : ContraDefectCarrier (injStableContraHomObj A) → cotorsion Λ A :=
    fun ubar ↦ qMap ubar.val
  let invMap : A →ₗ[Λ] ContraDefectCarrier (injStableContraHomObj A) :=
    { toFun := fun a ↦ ⟨(injIdeal Λ).quotientFunctor.map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A a))⟩
      map_add' := fun a₁ a₂ ↦ ContraDefectCarrier.ext <| by
        have hadd : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (a₁ + a₂)) =
            ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A a₁) +
              ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A a₂) :=
          ModuleCat.hom_ext (LinearMap.ext fun _ ↦ by simp [smul_add])
        change (injIdeal Λ).quotientFunctor.map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (a₁ + a₂))) =
          (injIdeal Λ).quotientFunctor.map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A a₁)) +
          (injIdeal Λ).quotientFunctor.map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A a₂))
        rw [hadd, Functor.map_add]
      map_smul' := fun c a ↦ ContraDefectCarrier.ext <| by
        have hsmul : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (c • a)) =
            mulRightRegularHom c ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A a) :=
          ModuleCat.hom_ext (LinearMap.ext fun r ↦ by
            change r • (c • a) =
              (LinearMap.toSpanSingleton Λ A a) ((mulRightRegularHom c).hom r)
            rw [mulRightRegularHom_hom_apply, LinearMap.toSpanSingleton_apply, mul_smul])
        change (injIdeal Λ).quotientFunctor.map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (c • a))) =
          (injIdeal Λ).quotientFunctor.map (mulRightRegularHom c) ≫
            (injIdeal Λ).quotientFunctor.map
              (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A a))
        rw [hsmul, Functor.map_comp] }
  let invFun : cotorsion Λ A → ContraDefectCarrier (injStableContraHomObj A) :=
    Submodule.liftQ (injectiveTrace Λ A) invMap
      (fun a ha ↦ ContraDefectCarrier.ext <|
        ((injIdeal Λ).quotientFunctor_map_eq_zero_iff).mpr
          ((mem_injectiveTrace_iff_mem_injIdeal A a).mp ha))
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun ubar ↦ by
        rcases ubar with ⟨ubar⟩
        obtain ⟨g, rfl⟩ := (injIdeal Λ).quotientFunctor.map_surjective ubar
        refine ContraDefectCarrier.ext ?_
        change (invFun (qMap ((injIdeal Λ).quotientFunctor.map g))).val =
          (injIdeal Λ).quotientFunctor.map g
        rw [qMap_mk]
        change (injIdeal Λ).quotientFunctor.map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A (g.hom 1))) =
          (injIdeal Λ).quotientFunctor.map g
        congr 1
        refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
        change r • g.hom 1 = g.hom r
        rw [← LinearMap.map_smul_of_tower, smul_eq_mul, mul_one]
      right_inv := fun q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | _ a =>
          change qMap ((injIdeal Λ).quotientFunctor.map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ A a))) = Submodule.Quotient.mk a
          rw [qMap_mk]
          simp
      map_add' := fun x y ↦ by
        change qMap (x.val + y.val) = qMap x.val + qMap y.val
        exact qMap.map_add x.val y.val
      map_smul' := fun r ubar ↦ by
        rcases ubar with ⟨ubar⟩
        obtain ⟨g, rfl⟩ := (injIdeal Λ).quotientFunctor.map_surjective ubar
        have hsmul : (r • (⟨(injIdeal Λ).quotientFunctor.map g⟩ :
            ContraDefectCarrier (injStableContraHomObj A))).val =
            (injIdeal Λ).quotientFunctor.map (mulRightRegularHom r ≫ g) := by
          change (injIdeal Λ).quotientFunctor.map (mulRightRegularHom r) ≫
            (injIdeal Λ).quotientFunctor.map g =
            (injIdeal Λ).quotientFunctor.map (mulRightRegularHom r ≫ g)
          rw [Functor.map_comp]
        change qMap (r • (⟨(injIdeal Λ).quotientFunctor.map g⟩ :
            ContraDefectCarrier (injStableContraHomObj A))).val =
          r • qMap ((injIdeal Λ).quotientFunctor.map g)
        rw [hsmul, qMap_mk, qMap_mk, ← Submodule.Quotient.mk_smul]
        congr 1
        change g.hom ((mulRightRegularHom r).hom 1) = r • g.hom 1
        rw [mulRightRegularHom_hom_apply, one_mul, ← mul_one r, ← smul_eq_mul,
          LinearMap.map_smul, smul_eq_mul, mul_one] }

/-- Non-vacuity check: every map from an injective (divisible) `ℤ`-module to `ℤ` is zero, so
`injectiveTrace ℤ ℤ = ⊥` and `cotorsion ℤ ℤ` (hence `v(\overline{-, ℤ})`) is nontrivial. -/
theorem nontrivial_cotorsion_int :
    Nontrivial (cotorsion ℤ ℤ) ∧
      Nontrivial (contraDefect (injStableContraHomObj (ModuleCat.of ℤ ℤ))) := by
  have htr : injectiveTrace ℤ ℤ = ⊥ := by
    rw [eq_bot_iff]
    refine sSup_le ?_
    rintro S ⟨I, hI, f, rfl⟩ z ⟨y, rfl⟩
    rw [Submodule.mem_bot]
    by_contra hne
    have hdvd : ∀ n : ℕ, n ≠ 0 → (n : ℤ) ∣ f y := by
      intro n hn
      let m : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
        ModuleCat.ofHom (LinearMap.mulLeft ℤ (n : ℤ))
      have hm : Mono m := by
        rw [ModuleCat.mono_iff_injective]
        intro a b hab
        exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn) hab
      let g : ModuleCat.of ℤ ℤ ⟶ I := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ I y)
      obtain ⟨k, hk⟩ := hI.factors g m
      refine ⟨f (k.hom 1), ?_⟩
      have h1 : k.hom (n : ℤ) = y := by
        have h := congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ I ↦ φ.hom 1) hk
        have hl : (m ≫ k).hom 1 = k.hom (n : ℤ) := by
          change k.hom (m.hom 1) = k.hom (n : ℤ)
          simp [m]
        have hr : g.hom 1 = y := by
          simp only [g, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
          exact @MulAction.one_smul ℤ I _ I.isModule.toMulAction y
        exact hl.symm.trans (h.trans hr)
      have h2 : (n : ℤ) * f (k.hom 1) = f (k.hom (n : ℤ)) := by
        calc (n : ℤ) * f (k.hom 1)
          _ = (n : ℤ) • f (k.hom 1) := (zsmul_eq_mul _ _).symm
          _ = f ((n : ℤ) • k.hom 1) := (map_zsmul f (n : ℤ) (k.hom 1)).symm
          _ = f (k.hom ((n : ℤ) • (1 : ℤ))) := congrArg f (map_zsmul k.hom (n : ℤ) 1).symm
          _ = f (k.hom (n : ℤ)) := by simp
      rw [h1] at h2
      exact h2.symm
    have hbig := hdvd ((f y).natAbs + 1) (Nat.succ_ne_zero _)
    have hle : ((f y).natAbs + 1 : ℤ) ≤ ((f y).natAbs : ℤ) :=
      Int.le_of_dvd (Int.natCast_pos.mpr (Int.natAbs_pos.mpr hne)) (Int.dvd_natAbs.mpr hbig)
    omega
  have hnt : Nontrivial (cotorsion ℤ ℤ) := by
    refine ⟨Submodule.Quotient.mk 0, Submodule.Quotient.mk 1, fun h ↦ ?_⟩
    have h1 : (1 : ℤ) ∈ injectiveTrace ℤ ℤ := by
      have := (Submodule.Quotient.eq _).mp h.symm
      simpa using this
    rw [htr] at h1
    exact one_ne_zero h1
  exact ⟨hnt,
    Equiv.nontrivial (contraDefectInjStableContraHomLinearEquiv (ModuleCat.of ℤ ℤ)).toEquiv⟩

end Cotorsion

end Papers.arxiv_2403_13520
