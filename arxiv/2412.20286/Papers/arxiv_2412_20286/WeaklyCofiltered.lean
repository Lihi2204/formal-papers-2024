module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Menni, Walter Tholen, "Revisiting
   Hugo Volger's paper Uber die Existenz der freien Algebren", arXiv:2412.20286 (v2),
   https://arxiv.org/abs/2412.20286v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monad.Endofunctor.BarrLifting
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Colimits

import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Weakly Cofiltered Categories and Set-Valued Colimits

Formalizes Section 2 (`\label{SecWeaklyCofilteredCats}`, `Volger_March_2026.tex:216-462`) of
Matías Menni and Walter Tholen, *Revisiting Hugo Volger's paper Über die Existenz der freien
Algebren* (`arXiv:2412.20286v2`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **§2.1**:
  `hasColimitsOfSize_of_hasCoproducts_of_hasCoequalizers`, `colimitParallelLeftMap`,
  `colimitParallelRightMap`, `colimitCofork`, `isColimit_colimitCofork`,
  `isColimit_colimitCofork_colimit`, `ObjReachRel`, `exists_not_symm_objReachRel`,
  `colimitEquivReachQuotElements`, `colimitEquivReachQuot`, `colimitIsoReachQuotElements`,
  `colimitIsoReachQuot`.
- **§2.2**: `ObjSpanRel`,
  `exists_not_trans_objSpanRel`, `eqvGen_objReachRel_eq_eqvGen_objSpanRel`,
  `objSpanRel_elements_iff`, `objSpanRel_structuredArrow_iff`, `colimitEquivObjSpanQuotElements`,
  `colimitEquivObjSpanQuot`, `colimitIsoObjSpanQuotElements`, `colimitIsoObjSpanQuot`.
- **§2.3 (`\label{DefWeaklyCofiltered}`–`\label{Lemma5WPCnew}`)**: `IsWeaklyCofiltered`,
  `IsWeaklyCofiltered.objSpanRel_equivalence`, `commaHomFunctor`, `propLem3_2_elements`,
  `propLem3_2`, `HasWeakPullbackCondition`, `exists_hasWeakPullbackCondition_not_hasPullbacks`,
  `isWeaklyCofiltered_structuredArrow_of_wpc`, `isWeaklyCofiltered_under`, `SpanTripleRel`,
  `lemma5WPCnew_equivalence`, `lemma5WPCnew_colimitIso`, `lemma5WPCnew_colimitIsoSigmaQuot`.
-/

public section

namespace CategoryTheory.Functor
export PaperLib.CategoryTheory.Functor (PreservesWeakPullbacks)
end CategoryTheory.Functor

namespace Papers.arxiv_2412_20286

open CategoryTheory Category Limits Opposite ConcreteCategory

section Colimits

universe u v w v₂ u₂

/-- Any category with `w`-small coproducts and coequalizers has all `w`-small colimits. -/
theorem hasColimitsOfSize_of_hasCoproducts_of_hasCoequalizers
    {S : Type u₂} [Category.{v₂} S] [HasCoproducts.{w} S] [HasCoequalizers S] :
    HasColimitsOfSize.{w, w} S :=
  Limits.has_colimits_of_hasCoequalizers_and_coproducts

section CoforkPresentation

variable {C : Type w} [SmallCategory C] {S : Type u₂} [Category.{v₂} S] [HasCoproducts.{w} S]
  (H : C ⥤ S)

/-- Left map `[\inj_j | f]` in the coproduct-coequalizer presentation of `colimit H`. -/
noncomputable def colimitParallelLeftMap :
    (∐ fun f : Σ p : C × C, p.1 ⟶ p.2 ↦ H.obj f.1.1) ⟶ (∐ H.obj) :=
  Sigma.desc fun f ↦ Sigma.ι H.obj f.1.1

/-- Definitional unfolding of `colimitParallelLeftMap`. -/
theorem colimitParallelLeftMap_def : colimitParallelLeftMap H =
    Sigma.desc fun f : Σ p : C × C, p.1 ⟶ p.2 ↦ Sigma.ι H.obj f.1.1 := by rfl

/-- Right map `[\inj_k (H f) | f]` in the coproduct-coequalizer presentation of `colimit H`. -/
noncomputable def colimitParallelRightMap :
    (∐ fun f : Σ p : C × C, p.1 ⟶ p.2 ↦ H.obj f.1.1) ⟶ (∐ H.obj) :=
  Sigma.desc fun f ↦ H.map f.2 ≫ Sigma.ι H.obj f.1.2

/-- Definitional unfolding of `colimitParallelRightMap`. -/
theorem colimitParallelRightMap_def : colimitParallelRightMap H =
    Sigma.desc fun f : Σ p : C × C, p.1 ⟶ p.2 ↦ H.map f.2 ≫ Sigma.ι H.obj f.1.2 := by rfl

/-- Coequalizer identity for `Sigma.desc γ.ι.app : ∐ H.obj ⟶ γ.pt`. -/
theorem colimitCofork_condition (γ : Cocone H) :
    colimitParallelLeftMap H ≫ Sigma.desc γ.ι.app =
      colimitParallelRightMap H ≫ Sigma.desc γ.ι.app := by
  apply Sigma.hom_ext; intro f
  rw [colimitParallelLeftMap_def, colimitParallelRightMap_def, Sigma.ι_comp_desc_assoc,
    Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.assoc, Sigma.ι_comp_desc, γ.w f.2]

/-- Cofork over `colimitParallelLeftMap H` and `colimitParallelRightMap H` induced by `γ`. -/
@[expose] noncomputable def colimitCofork (γ : Cocone H) :
    Cofork (colimitParallelLeftMap H) (colimitParallelRightMap H) :=
  Cofork.ofπ (Sigma.desc γ.ι.app) (colimitCofork_condition H γ)

/-- Point of `colimitCofork H γ`. -/
@[simp] theorem colimitCofork_pt (γ : Cocone H) : (colimitCofork H γ).pt = γ.pt := rfl

/-- Projection morphism of `colimitCofork H γ`. -/
@[simp] theorem colimitCofork_π (γ : Cocone H) : (colimitCofork H γ).π = Sigma.desc γ.ι.app := rfl

/-- **Proposition 2.1**: Every colimit cocone `γ` of `H : C ⥤ S`
induces a colimiting coequalizer cofork `colimitCofork H γ`. -/
noncomputable def isColimit_colimitCofork [HasCoequalizers S] (γ : Cocone H) (hγ : IsColimit γ) :
    IsColimit (colimitCofork H γ) := by
  let c₁ : Cofan fun f : Σ p : C × C, p.1 ⟶ p.2 ↦ H.obj f.1.1 := Cofan.mk _ (Sigma.ι _)
  let c₂ : Cofan H.obj := Cofan.mk (∐ H.obj) (Sigma.ι H.obj)
  let s := colimitParallelRightMap H; let t := colimitParallelLeftMap H
  have hs : ∀ f : Σ p : C × C, p.1 ⟶ p.2,
      c₁.ι.app ⟨f⟩ ≫ s = H.map f.2 ≫ c₂.ι.app ⟨f.1.2⟩ := fun f ↦ by
    dsimp [c₁, c₂, s]; rw [colimitParallelRightMap_def, Sigma.ι_comp_desc]
  have ht : ∀ f : Σ p : C × C, p.1 ⟶ p.2, c₁.ι.app ⟨f⟩ ≫ t = c₂.ι.app ⟨f.1.1⟩ := fun f ↦ by
    dsimp [c₁, c₂, t]; rw [colimitParallelLeftMap_def, Sigma.ι_comp_desc]
  let hBuild := HasColimitOfHasCoproductsOfHasCoequalizers.buildIsColimit s t hs ht
    (coproductIsCoproduct _) (coproductIsCoproduct H.obj) (coequalizerIsCoequalizer s t)
  let e : γ.pt ≅ coequalizer s t := hγ.coconePointUniqueUpToIso hBuild
  have he : Sigma.desc γ.ι.app ≫ e.hom = coequalizer.π s t := by
    apply Sigma.hom_ext; intro c; rw [Sigma.ι_comp_desc_assoc]
    exact hγ.comp_coconePointUniqueUpToIso_hom hBuild c
  let hCofork : IsColimit (Cofork.ofπ (Sigma.desc γ.ι.app) (colimitCofork_condition H γ)) :=
    Cofork.IsColimit.mk _ (fun k ↦ e.hom ≫ coequalizer.desc k.π (Cofork.condition k).symm)
      (fun k ↦ by rw [Cofork.π_ofπ, ← Category.assoc, he, coequalizer.π_desc])
      (fun k m hm ↦ by
        rw [Cofork.π_ofπ] at hm; rw [← Iso.inv_comp_eq]; apply coequalizer.hom_ext
        rw [coequalizer.π_desc, ← he, Category.assoc, e.hom_inv_id_assoc, hm])
  exact hCofork

/-- **Proposition 2.1 (`\label{PropColimits}`, colimit instance)**: Specialization to
`colimit.cocone H`. -/
noncomputable def isColimit_colimitCofork_colimit [HasCoequalizers S] :
    have _ : HasColimitsOfSize.{w, w} S := hasColimitsOfSize_of_hasCoproducts_of_hasCoequalizers
    IsColimit (colimitCofork H (colimit.cocone H)) :=
  have _ : HasColimitsOfSize.{w, w} S := hasColimitsOfSize_of_hasCoproducts_of_hasCoequalizers
  isColimit_colimitCofork H (colimit.cocone H) (colimit.isColimit H)

end CoforkPresentation

/-- Object reachability relation `x ⇝ y` on `C`: `Nonempty (x ⟶ y)`. -/
def ObjReachRel (C : Type u) [Category.{v} C] (x y : C) : Prop := Nonempty (x ⟶ y)

/-- Definitional unfolding of `ObjReachRel`. -/
theorem objReachRel_def (C : Type u) [Category.{v} C] (x y : C) :
    ObjReachRel C x y = Nonempty (x ⟶ y) := by rfl

/-- `ObjReachRel C` is reflexive. -/
theorem objReachRel_refl (C : Type u) [Category.{v} C] (x : C) : ObjReachRel C x x := ⟨𝟙 x⟩

/-- `ObjReachRel C` is transitive. -/
theorem objReachRel_trans (C : Type u) [Category.{v} C] {x y z : C}
    (h₁ : ObjReachRel C x y) (h₂ : ObjReachRel C y z) : ObjReachRel C x z :=
  let ⟨f⟩ := h₁; let ⟨g⟩ := h₂; ⟨f ≫ g⟩

private def TwoArrowCat : Type u := ULift.{u} Bool

@[instance_reducible]
private def twoArrowCatInst.{u', v'} : Category.{v'} TwoArrowCat.{u'} where
  Hom a b := ULift.{v'} (PLift (a.down = false ∨ b.down = true))
  id a := ⟨⟨by cases a.down <;> simp⟩⟩
  comp {a b c} f g := by
    refine ⟨⟨?_⟩⟩
    rcases a with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact False.elim (by
        rcases b with ⟨_ | _⟩
        · exact Bool.noConfusion (f.down.down.resolve_left (by decide))
        · exact Bool.noConfusion (g.down.down.resolve_right (by decide)))
    · exact Or.inr rfl

/-- Sharpness witness: `ObjReachRel C` need not be symmetric. -/
theorem exists_not_symm_objReachRel :
    ∃ (C : Type u) (_ : Category.{v} C) (x y : C), ObjReachRel C x y ∧ ¬ ObjReachRel C y x := by
  let _ : Category.{v} TwoArrowCat.{u} := twoArrowCatInst.{u, v}
  refine ⟨TwoArrowCat.{u}, twoArrowCatInst.{u, v}, ULift.up false, ULift.up true,
    ⟨⟨⟨Or.inl rfl⟩⟩⟩, ?_⟩
  rintro ⟨⟨⟨h | h⟩⟩⟩ <;> cases h

private lemma eqvGen_objReachRel_map {C₁ : Type*} [Category* C₁] {C₂ : Type*} [Category* C₂]
    (F : C₁ ⥤ C₂) {x y : C₁} (h : Relation.EqvGen (ObjReachRel C₁) x y) :
    Relation.EqvGen (ObjReachRel C₂) (F.obj x) (F.obj y) := by
  induction h with
  | rel _ _ r => exact .rel _ _ ⟨F.map r.some⟩
  | refl _ => exact .refl _ | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

section ReachQuotients

variable {C : Type u} [Category.{v} C] (H : C ⥤ Type u)

private lemma objReachRel_elements_iff_colimitTypeRel (e₁ e₂ : H.Elements) :
    ObjReachRel H.Elements e₁ e₂ ↔ H.ColimitTypeRel ⟨e₁.obj, e₁.val⟩ ⟨e₂.obj, e₂.val⟩ :=
  ⟨fun ⟨f⟩ ↦ ⟨f.hom, f.map_val.symm⟩, fun ⟨f, hf⟩ ↦ ⟨Functor.Elements.homMk f hf.symm⟩⟩

private lemma eqvGen_objReachRel_elements_iff_colimitTypeRel (e₁ e₂ : H.Elements) :
    Relation.EqvGen (ObjReachRel H.Elements) e₁ e₂ ↔
      Relation.EqvGen H.ColimitTypeRel ⟨e₁.obj, e₁.val⟩ ⟨e₂.obj, e₂.val⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ r => exact .rel _ _ ((objReachRel_elements_iff_colimitTypeRel H _ _).mp r)
    | refl _ => exact .refl _ | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · have h' : ∀ p q : Σ c : C, H.obj c, Relation.EqvGen H.ColimitTypeRel p q →
        Relation.EqvGen (ObjReachRel H.Elements) (H.elementsMk p.1 p.2) (H.elementsMk q.1 q.2) := by
      intro p q hpq; induction hpq with
      | rel _ _ r => exact .rel _ _ ((objReachRel_elements_iff_colimitTypeRel H _ _).mpr r)
      | refl _ => exact .refl _ | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    exact h' ⟨e₁.obj, e₁.val⟩ ⟨e₂.obj, e₂.val⟩ h

/-- **Corollary 2.2 (`\label{CorForLem2.2}`, `Elements` form)**: Bijection between `colimit H`
and `Quot (Relation.EqvGen (ObjReachRel H.Elements))`. -/
noncomputable def colimitEquivReachQuotElements :
    (colimit H : Type u) ≃ Quot (Relation.EqvGen (ObjReachRel H.Elements)) :=
  (Limits.Types.colimitEquivColimitType H).trans
    { toFun := Quot.lift
        (fun p ↦ Quot.mk (Relation.EqvGen (ObjReachRel H.Elements)) (H.elementsMk p.1 p.2))
        (fun _ _ r ↦ Quot.sound (.rel _ _ ((objReachRel_elements_iff_colimitTypeRel H _ _).mpr r)))
      invFun := Quot.lift (fun e ↦ Quot.mk H.ColimitTypeRel ⟨e.obj, e.val⟩)
        (fun _ _ h ↦ Quot.eq.mpr ((eqvGen_objReachRel_elements_iff_colimitTypeRel H _ _).mp h))
      left_inv := by rintro ⟨_⟩; rfl
      right_inv := by rintro ⟨_⟩; rfl }

/-- Evaluation of `colimitEquivReachQuotElements` on a colimit injection. -/
@[simp] theorem colimitEquivReachQuotElements_apply (c : C) (x : H.obj c) :
    colimitEquivReachQuotElements H (colimit.ι H c x) =
      Quot.mk (Relation.EqvGen (ObjReachRel H.Elements)) (Functor.elementsMk H c x) := by
  simp only [colimitEquivReachQuotElements, Equiv.trans_apply,
    Limits.Types.colimitEquivColimitType_apply]; rfl

/-- Evaluation of `(colimitEquivReachQuotElements H).symm` on a quotient class. -/
@[simp] theorem colimitEquivReachQuotElements_symm_apply (e : H.Elements) :
    (colimitEquivReachQuotElements H).symm (Quot.mk _ e) = colimit.ι H e.obj e.val := by
  apply (colimitEquivReachQuotElements H).injective
  simp only [Equiv.apply_symm_apply, colimitEquivReachQuotElements_apply]

/-- Categorical isomorphism in `Type u` for `colimitEquivReachQuotElements`. -/
noncomputable def colimitIsoReachQuotElements :
    colimit H ≅ Quot (Relation.EqvGen (ObjReachRel H.Elements)) :=
  (colimitEquivReachQuotElements H).toIso

/-- **Corollary 2.2 (`\label{CorForLem2.2}`, `StructuredArrow` form)**: Bijection between
`colimit H` and `Quot (Relation.EqvGen (ObjReachRel (StructuredArrow PUnit.{u + 1} H)))`. -/
noncomputable def colimitEquivReachQuot :
    (colimit H : Type u) ≃ Quot (Relation.EqvGen (ObjReachRel (StructuredArrow PUnit.{u + 1} H))) :=
  let E := Functor.Elements.structuredArrowEquivalence H
  (colimitEquivReachQuotElements H).trans
    { toFun := Quot.lift (fun e ↦ Quot.mk _ (E.functor.obj e))
        (fun _ _ h ↦ Quot.sound (eqvGen_objReachRel_map E.functor h))
      invFun := Quot.lift (fun s ↦ Quot.mk _ (E.inverse.obj s))
        (fun _ _ h ↦ Quot.sound (eqvGen_objReachRel_map E.inverse h))
      left_inv := by rintro ⟨_⟩; rfl
      right_inv := by rintro ⟨_⟩; rfl }

/-- Evaluation of `colimitEquivReachQuot` on a colimit injection. -/
@[simp] theorem colimitEquivReachQuot_apply (c : C) (x : H.obj c) :
    colimitEquivReachQuot H (colimit.ι H c x) =
      Quot.mk (Relation.EqvGen (ObjReachRel (StructuredArrow PUnit.{u + 1} H)))
        (StructuredArrow.mk (Y := c) (↾fun _ ↦ x)) := by
  simp only [colimitEquivReachQuot, Equiv.trans_apply, colimitEquivReachQuotElements_apply]; rfl

/-- Evaluation of `(colimitEquivReachQuot H).symm` on a quotient class. -/
@[simp] theorem colimitEquivReachQuot_symm_apply (s : StructuredArrow PUnit.{u + 1} H) :
    (colimitEquivReachQuot H).symm (Quot.mk _ s) = colimit.ι H s.right (s.hom PUnit.unit) := by
  apply (colimitEquivReachQuot H).injective
  simp only [Equiv.apply_symm_apply, colimitEquivReachQuot_apply]; rfl

/-- Categorical isomorphism in `Type u` for `colimitEquivReachQuot`. -/
noncomputable def colimitIsoReachQuot :
    colimit H ≅ Quot (Relation.EqvGen (ObjReachRel (StructuredArrow PUnit.{u + 1} H))) :=
  (colimitEquivReachQuot H).toIso

end ReachQuotients

end Colimits

section SpanRelation

universe u v u₁ v₁

/-- The span relation `Λ_C` on `C`: `x Λ_C y` iff there is a span `x ← c → y` in `C`. -/
def ObjSpanRel (C : Type u) [Category.{v} C] (x y : C) : Prop :=
  ∃ c : C, Nonempty (c ⟶ x) ∧ Nonempty (c ⟶ y)

/-- Definitional unfolding of `ObjSpanRel`. -/
theorem objSpanRel_def (C : Type u) [Category.{v} C] (x y : C) :
    ObjSpanRel C x y = ∃ c : C, Nonempty (c ⟶ x) ∧ Nonempty (c ⟶ y) := by rfl

/-- `ObjSpanRel C` is reflexive. -/
theorem objSpanRel_refl (C : Type u) [Category.{v} C] (x : C) : ObjSpanRel C x x :=
    ⟨x, ⟨𝟙 x⟩, ⟨𝟙 x⟩⟩

/-- `ObjSpanRel C` is symmetric. -/
theorem objSpanRel_symm (C : Type u) [Category.{v} C] {x y : C} (h : ObjSpanRel C x y) :
    ObjSpanRel C y x := let ⟨c, hx, hy⟩ := h; ⟨c, hy, hx⟩

private def CospanCat : Type u := ULift.{u} (Fin 3)

@[instance_reducible]
private def cospanCatInst.{u', v'} : Category.{v'} CospanCat.{u'} where
  Hom a b := ULift.{v'} (PLift (a.down = b.down ∨ b.down = 1))
  id _ := ⟨⟨Or.inl rfl⟩⟩
  comp {a b c} f g := ⟨⟨by
    rcases f.down.down with h1 | h1
    · rw [h1]; exact g.down.down
    · rcases g.down.down with h2 | h2
      · rw [← h2]; exact Or.inr h1
      · exact Or.inr h2⟩⟩

/-- Sharpness witness: `ObjSpanRel C` need not be transitive. -/
theorem exists_not_trans_objSpanRel :
    ∃ (C : Type u) (_ : Category.{v} C) (x y z : C),
      ObjSpanRel C x y ∧ ObjSpanRel C y z ∧ ¬ ObjSpanRel C x z := by
  let _ : Category.{v} CospanCat.{u} := cospanCatInst.{u, v}
  refine ⟨CospanCat.{u}, cospanCatInst.{u, v}, ULift.up 0, ULift.up 1, ULift.up 2,
    ⟨ULift.up 0, ⟨⟨⟨Or.inl rfl⟩⟩⟩, ⟨⟨⟨Or.inr rfl⟩⟩⟩⟩,
    ⟨ULift.up 2, ⟨⟨⟨Or.inr rfl⟩⟩⟩, ⟨⟨⟨Or.inl rfl⟩⟩⟩⟩, ?_⟩
  rintro ⟨⟨c⟩, ⟨⟨⟨h₁ | h₁⟩⟩⟩, ⟨⟨⟨h₂ | h₂⟩⟩⟩⟩
  · have hc : c = 0 := h₁; subst hc; cases h₂
  · cases h₂
  · cases h₁
  · cases h₁

/-- **Lemma 2.3**: `ObjReachRel C` and `ObjSpanRel C` generate
the same equivalence relation on `C`. -/
theorem eqvGen_objReachRel_eq_eqvGen_objSpanRel (C : Type u) [Category.{v} C] :
    Relation.EqvGen (ObjReachRel C) = Relation.EqvGen (ObjSpanRel C) := by
  funext x y; apply propext; constructor
  · intro h; induction h with
    | rel a b r => obtain ⟨f⟩ := r; exact .rel a b ⟨a, ⟨𝟙 a⟩, ⟨f⟩⟩
    | refl _ => exact .refl _ | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · intro h; induction h with
    | rel a b r => obtain ⟨c, ⟨f⟩, ⟨g⟩⟩ := r
                   exact .trans a c b (.symm c a (.rel c a ⟨f⟩)) (.rel c b ⟨g⟩)
    | refl _ => exact .refl _ | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Pointwise equivalence version of `eqvGen_objReachRel_eq_eqvGen_objSpanRel`. -/
theorem eqvGen_objReachRel_iff_eqvGen_objSpanRel (C : Type u) [Category.{v} C] (x y : C) :
    Relation.EqvGen (ObjReachRel C) x y ↔ Relation.EqvGen (ObjSpanRel C) x y := by
  rw [eqvGen_objReachRel_eq_eqvGen_objSpanRel]

/-- Elementwise span characterization of `ObjSpanRel H.Elements`. -/
theorem objSpanRel_elements_iff {C : Type u₁} [Category.{v₁} C] (H : C ⥤ Type u)
    (p q : H.Elements) :
    ObjSpanRel H.Elements p q ↔
      ∃ (e : C) (z : H.obj e) (f : e ⟶ p.obj) (g : e ⟶ q.obj),
        H.map f z = p.val ∧ H.map g z = q.val :=
  ⟨fun ⟨e₀, ⟨f⟩, ⟨g⟩⟩ ↦ ⟨e₀.obj, e₀.val, f.hom, g.hom, f.map_val, g.map_val⟩,
   fun ⟨e, z, f, g, hf, hg⟩ ↦
     ⟨H.elementsMk e z, ⟨Functor.Elements.homMk f hf⟩, ⟨Functor.Elements.homMk g hg⟩⟩⟩

/-- Elementwise span characterization of `ObjSpanRel (StructuredArrow PUnit.{u + 1} H)`. -/
theorem objSpanRel_structuredArrow_iff {C : Type u₁} [Category.{v₁} C] (H : C ⥤ Type u)
    (p q : StructuredArrow PUnit.{u + 1} H) :
    ObjSpanRel (StructuredArrow PUnit.{u + 1} H) p q ↔
      ∃ (e : C) (z : H.obj e) (f : e ⟶ p.right) (g : e ⟶ q.right),
        H.map f z = p.hom PUnit.unit ∧ H.map g z = q.hom PUnit.unit :=
  ⟨fun ⟨e₀, ⟨f⟩, ⟨g⟩⟩ ↦ ⟨e₀.right, e₀.hom PUnit.unit, f.right, g.right,
      congr_hom (StructuredArrow.w f) PUnit.unit, congr_hom (StructuredArrow.w g) PUnit.unit⟩,
   fun ⟨_, z, f, g, hf, hg⟩ ↦ ⟨StructuredArrow.mk (↾fun _ ↦ z),
      ⟨StructuredArrow.homMk f (ConcreteCategory.hom_ext _ _ fun _ ↦ hf)⟩,
      ⟨StructuredArrow.homMk g (ConcreteCategory.hom_ext _ _ fun _ ↦ hg)⟩⟩⟩

section SpanColimitQuotients

variable {C : Type u} [Category.{v} C] (H : C ⥤ Type u)

/-- **Lemma 2.4 (`\label{Lem2.2}`, `Elements` form)**: Bijection between `colimit H` and
`Quot (Relation.EqvGen (ObjSpanRel H.Elements))`. -/
noncomputable def colimitEquivObjSpanQuotElements :
    (colimit H : Type u) ≃ Quot (Relation.EqvGen (ObjSpanRel H.Elements)) :=
  (colimitEquivReachQuotElements H).trans
    { toFun := Quot.lift (Quot.mk _)
        (fun _ _ h ↦ Quot.sound ((eqvGen_objReachRel_iff_eqvGen_objSpanRel _ _ _).mp h))
      invFun := Quot.lift (Quot.mk _)
        (fun _ _ h ↦ Quot.sound ((eqvGen_objReachRel_iff_eqvGen_objSpanRel _ _ _).mpr h))
      left_inv := by rintro ⟨_⟩; rfl
      right_inv := by rintro ⟨_⟩; rfl }

/-- Evaluation of `colimitEquivObjSpanQuotElements` on a colimit injection. -/
@[simp] theorem colimitEquivObjSpanQuotElements_apply (c : C) (x : H.obj c) :
    colimitEquivObjSpanQuotElements H (colimit.ι H c x) =
      Quot.mk (Relation.EqvGen (ObjSpanRel H.Elements)) (Functor.elementsMk H c x) := by
  simp only [colimitEquivObjSpanQuotElements, Equiv.trans_apply,
    colimitEquivReachQuotElements_apply]; rfl

/-- Evaluation of `(colimitEquivObjSpanQuotElements H).symm` on a quotient class. -/
@[simp] theorem colimitEquivObjSpanQuotElements_symm_apply (e : H.Elements) :
    (colimitEquivObjSpanQuotElements H).symm (Quot.mk _ e) = colimit.ι H e.obj e.val := by
  apply (colimitEquivObjSpanQuotElements H).injective
  simp only [Equiv.apply_symm_apply, colimitEquivObjSpanQuotElements_apply]

/-- Categorical isomorphism in `Type u` for `colimitEquivObjSpanQuotElements`. -/
noncomputable def colimitIsoObjSpanQuotElements :
    colimit H ≅ Quot (Relation.EqvGen (ObjSpanRel H.Elements)) :=
  (colimitEquivObjSpanQuotElements H).toIso

/-- **Lemma 2.4 (`\label{Lem2.2}`, `StructuredArrow` form)**: Bijection between `colimit H`
and `Quot (Relation.EqvGen (ObjSpanRel (StructuredArrow PUnit.{u + 1} H)))`. -/
noncomputable def colimitEquivObjSpanQuot :
    (colimit H : Type u) ≃ Quot (Relation.EqvGen (ObjSpanRel (StructuredArrow PUnit.{u + 1} H))) :=
  (colimitEquivReachQuot H).trans
    { toFun := Quot.lift (Quot.mk _)
        (fun _ _ h ↦ Quot.sound ((eqvGen_objReachRel_iff_eqvGen_objSpanRel _ _ _).mp h))
      invFun := Quot.lift (Quot.mk _)
        (fun _ _ h ↦ Quot.sound ((eqvGen_objReachRel_iff_eqvGen_objSpanRel _ _ _).mpr h))
      left_inv := by rintro ⟨_⟩; rfl
      right_inv := by rintro ⟨_⟩; rfl }

/-- Evaluation of `colimitEquivObjSpanQuot` on a colimit injection. -/
@[simp] theorem colimitEquivObjSpanQuot_apply (c : C) (x : H.obj c) :
    colimitEquivObjSpanQuot H (colimit.ι H c x) =
      Quot.mk (Relation.EqvGen (ObjSpanRel (StructuredArrow PUnit.{u + 1} H)))
        (StructuredArrow.mk (Y := c) (↾fun _ ↦ x)) := by
  simp only [colimitEquivObjSpanQuot, Equiv.trans_apply, colimitEquivReachQuot_apply]; rfl

/-- Evaluation of `(colimitEquivObjSpanQuot H).symm` on a quotient class. -/
@[simp] theorem colimitEquivObjSpanQuot_symm_apply (s : StructuredArrow PUnit.{u + 1} H) :
    (colimitEquivObjSpanQuot H).symm (Quot.mk _ s) = colimit.ι H s.right (s.hom PUnit.unit) := by
  apply (colimitEquivObjSpanQuot H).injective
  simp only [Equiv.apply_symm_apply, colimitEquivObjSpanQuot_apply]; rfl

/-- Categorical isomorphism in `Type u` for `colimitEquivObjSpanQuot`. -/
noncomputable def colimitIsoObjSpanQuot :
    colimit H ≅ Quot (Relation.EqvGen (ObjSpanRel (StructuredArrow PUnit.{u + 1} H))) :=
  (colimitEquivObjSpanQuot H).toIso

end SpanColimitQuotients

end SpanRelation

section WeaklyCofilteredCats

universe w v v₁ v₂ u u₁ u₂ u₃

/-- **Definition 2.5**: A category `C` is weakly cofiltered if
every cospan `b ⟶ d ← c` in `C` completes to a commutative square `p ≫ f = q ≫ g`. -/
def IsWeaklyCofiltered (C : Type u) [Category.{v} C] : Prop :=
  ∀ ⦃b c d : C⦄ (f : b ⟶ d) (g : c ⟶ d), ∃ (a : C) (p : a ⟶ b) (q : a ⟶ c), p ≫ f = q ≫ g

/-- Definitional unfolding of `IsWeaklyCofiltered`. -/
theorem isWeaklyCofiltered_def (C : Type u) [Category.{v} C] : IsWeaklyCofiltered C =
    ∀ ⦃b c d : C⦄ (f : b ⟶ d) (g : c ⟶ d), ∃ (a : C) (p : a ⟶ b) (q : a ⟶ c), p ≫ f = q ≫ g := by
  rfl

/-- Every category with pullbacks is weakly cofiltered. -/
theorem IsWeaklyCofiltered.of_hasPullbacks (C : Type u) [Category.{v} C] [HasPullbacks C] :
    IsWeaklyCofiltered C := fun _ _ _ f g ↦
  ⟨pullback f g, pullback.fst f g, pullback.snd f g, pullback.condition⟩

/-- Equivalence of categories preserves `IsWeaklyCofiltered`. -/
theorem IsWeaklyCofiltered.of_equivalence {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] (e : C₁ ≌ C₂) (h : IsWeaklyCofiltered C₁) :
    IsWeaklyCofiltered C₂ := by
  intro b c d f g
  obtain ⟨a, p, q, hpq⟩ := h (e.inverse.map f) (e.inverse.map g)
  refine ⟨e.functor.obj a, e.functor.map p ≫ e.counitIso.hom.app b,
    e.functor.map q ≫ e.counitIso.hom.app c, ?_⟩
  have hf := e.counitIso.hom.naturality f; have hg := e.counitIso.hom.naturality g
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hf hg
  rw [Category.assoc, ← hf, ← Category.assoc, ← e.functor.map_comp, hpq, e.functor.map_comp,
    Category.assoc, hg, ← Category.assoc]

/-- Sharpness witness: a weakly cofiltered category need not be cofiltered (`IsCofiltered`). -/
theorem exists_isWeaklyCofiltered_not_isCofiltered :
    ∃ (C : Type u) (_ : SmallCategory C), IsWeaklyCofiltered C ∧ ¬ IsCofiltered C := by
  refine ⟨Discrete (ULift.{u} Bool), inferInstance, ?_, ?_⟩
  · intro x y z f g; cases Discrete.ext f.eq; cases Discrete.ext g.eq; exact ⟨_, 𝟙 _, 𝟙 _, rfl⟩
  · intro h; obtain ⟨_, f, g, _⟩ := h.cone_objs ⟨ULift.up true⟩ ⟨ULift.up false⟩
    exact Bool.noConfusion (congrArg ULift.down (f.eq.symm.trans g.eq))

/-- **Remark 2.6**: If `C` is weakly cofiltered, then
`ObjSpanRel C` is transitive. -/
theorem IsWeaklyCofiltered.objSpanRel_transitive {C : Type u} [Category.{v} C]
    (hwc : IsWeaklyCofiltered C) {x y z : C}
    (h₁ : ObjSpanRel C x y) (h₂ : ObjSpanRel C y z) : ObjSpanRel C x z := by
  obtain ⟨a₁, ⟨f₁⟩, ⟨g₁⟩⟩ := h₁; obtain ⟨a₂, ⟨f₂⟩, ⟨g₂⟩⟩ := h₂
  obtain ⟨a₀, p, q, _⟩ := hwc g₁ f₂; exact ⟨a₀, ⟨p ≫ f₁⟩, ⟨q ≫ g₂⟩⟩

/-- **Remark 2.6**: If `C` is weakly cofiltered, then
`ObjSpanRel C` is an equivalence relation. -/
theorem IsWeaklyCofiltered.objSpanRel_equivalence {C : Type u} [Category.{v} C]
    (hwc : IsWeaklyCofiltered C) : Equivalence (ObjSpanRel C) where
  refl := objSpanRel_refl C
  symm h := objSpanRel_symm C h
  trans := hwc.objSpanRel_transitive

/-- Under weak cofilteredness of `C`, `Relation.EqvGen (ObjSpanRel C)` coincides with
`ObjSpanRel C`. -/
theorem eqvGen_objSpanRel_iff_of_isWeaklyCofiltered {C : Type u} [Category.{v} C]
    (hwc : IsWeaklyCofiltered C) (x y : C) :
    Relation.EqvGen (ObjSpanRel C) x y ↔ ObjSpanRel C x y :=
  hwc.objSpanRel_equivalence.eqvGen_iff

section CommaHomFunctor

variable {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]
  {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D)

/-- The functor `P_{c,d} := D(d, G(V_{F,c}(-))) : CostructuredArrow F c ⥤ Type w`. -/
@[expose] def commaHomFunctor : CostructuredArrow F c ⥤ Type w :=
  CostructuredArrow.proj F c ⋙ G ⋙ coyoneda.obj (op d)

/-- Definitional unfolding of `commaHomFunctor`. -/
theorem commaHomFunctor_def :
    commaHomFunctor F G c d = CostructuredArrow.proj F c ⋙ G ⋙ coyoneda.obj (op d) := rfl

/-- Object action of `commaHomFunctor`. -/
theorem commaHomFunctor_obj (p : CostructuredArrow F c) :
    (commaHomFunctor F G c d).obj p = (d ⟶ G.obj p.left) := rfl

/-- Morphism action of `commaHomFunctor`. -/
@[simp] theorem commaHomFunctor_map_apply {p q : CostructuredArrow F c} (u : p ⟶ q)
    (x : d ⟶ G.obj p.left) : (commaHomFunctor F G c d).map u x = x ≫ G.map u.left := rfl

end CommaHomFunctor

/-- **Proposition 2.7 (`\label{PropLem3.2}`, forward direction)**: If `StructuredArrow d G` is
weakly cofiltered, then `(commaHomFunctor F G c d).Elements` is weakly cofiltered. -/
theorem isWeaklyCofiltered_elements_commaHomFunctor_of_structuredArrow
    {B : Type u₁} [Category.{v₁} B] {D : Type u₃} [Category.{w} D] (G : B ⥤ D) (d : D)
    (hwc : IsWeaklyCofiltered (StructuredArrow d G))
    {C : Type u₂} [Category.{v₂} C] (F : B ⥤ C) (c : C) :
    IsWeaklyCofiltered (commaHomFunctor F G c d).Elements := by
  intro e₀ e₁ e h₀ h₁
  let u₀ : StructuredArrow.mk e₀.val ⟶ StructuredArrow.mk e.val :=
    StructuredArrow.homMk h₀.hom.left h₀.map_val
  let u₁ : StructuredArrow.mk e₁.val ⟶ StructuredArrow.mk e.val :=
    StructuredArrow.homMk h₁.hom.left h₁.map_val
  obtain ⟨s', k₀, k₁, hk⟩ := hwc u₀ u₁
  have hk_right : k₀.right ≫ h₀.hom.left = k₁.right ≫ h₁.hom.left :=
    congrArg StructuredArrow.Hom.right hk
  let z' : F.obj s'.right ⟶ c := F.map (k₀.right ≫ h₀.hom.left) ≫ e.obj.hom
  have hz₀ : F.map k₀.right ≫ e₀.obj.hom = z' := by
    dsimp [z']; rw [← CostructuredArrow.w h₀.hom, ← Category.assoc, ← F.map_comp]
  have hz₁ : F.map k₁.right ≫ e₁.obj.hom = z' := by
    dsimp [z']; rw [← CostructuredArrow.w h₁.hom, ← Category.assoc, ← F.map_comp, ← hk_right,
      F.map_comp, Category.assoc, CostructuredArrow.w h₀.hom]
  refine ⟨(commaHomFunctor F G c d).elementsMk (CostructuredArrow.mk z') s'.hom,
    Functor.Elements.homMk (CostructuredArrow.homMk k₀.right hz₀) (StructuredArrow.w k₀),
    Functor.Elements.homMk (CostructuredArrow.homMk k₁.right hz₁) (StructuredArrow.w k₁), ?_⟩
  exact Functor.Elements.hom_ext (CostructuredArrow.hom_ext _ _ hk_right)

/-- **Proposition 2.7 (`\label{PropLem3.2}`, `Elements` form)**: `StructuredArrow d G` is
weakly cofiltered iff `(commaHomFunctor F G c d).Elements` is weakly cofiltered for all locally
small `C : Type u₂`, `F : B ⥤ C`, and `c : C`. -/
theorem propLem3_2_elements
    {B : Type u₁} [Category.{v₁} B] {D : Type u₃} [Category.{w} D] (G : B ⥤ D) (d : D) :
    IsWeaklyCofiltered (StructuredArrow d G) ↔
      ∀ {C : Type u₂} [Category.{w} C] (F : B ⥤ C) (c : C),
        IsWeaklyCofiltered (commaHomFunctor F G c d).Elements := by
  refine ⟨fun hwc _ _ F c ↦
      isWeaklyCofiltered_elements_commaHomFunctor_of_structuredArrow G d hwc F c,
    fun h ↦ ?_⟩
  let instCat : Category.{w} PUnit.{u₂ + 1} :=
    { Hom _ _ := PUnit.{w + 1}, id _ := PUnit.unit, comp _ _ := PUnit.unit }
  let F : B ⥤ PUnit.{u₂ + 1} := { obj _ := PUnit.unit, map _ := PUnit.unit }
  have hwcElem := @h PUnit.{u₂ + 1} instCat F PUnit.unit
  intro s₀ s₁ s f g
  let mkE (x : StructuredArrow d G) := (commaHomFunctor F G PUnit.unit d).elementsMk
    (CostructuredArrow.mk (Y := x.right) PUnit.unit) x.hom
  let h₀ : mkE s₀ ⟶ mkE s := Functor.Elements.homMk
    (CostructuredArrow.homMk f.right rfl) (StructuredArrow.w f)
  let h₁ : mkE s₁ ⟶ mkE s := Functor.Elements.homMk
    (CostructuredArrow.homMk g.right rfl) (StructuredArrow.w g)
  obtain ⟨e', k₀, k₁, hk⟩ := hwcElem h₀ h₁
  refine ⟨StructuredArrow.mk e'.val, StructuredArrow.homMk k₀.hom.left k₀.map_val,
    StructuredArrow.homMk k₁.hom.left k₁.map_val, ?_⟩
  exact StructuredArrow.hom_ext _ _ (congrArg (fun u : e' ⟶ mkE s ↦ u.hom.left) hk)

/-- **Proposition 2.7 (`\label{PropLem3.2}`, `StructuredArrow` form)**: `StructuredArrow d G` is
weakly cofiltered iff `StructuredArrow PUnit.{w + 1} (commaHomFunctor F G c d)` is weakly
cofiltered for all locally small `C : Type u₂`, `F : B ⥤ C`, and `c : C`. -/
theorem propLem3_2
    {B : Type u₁} [Category.{v₁} B] {D : Type u₃} [Category.{w} D] (G : B ⥤ D) (d : D) :
    IsWeaklyCofiltered (StructuredArrow d G) ↔
      ∀ {C : Type u₂} [Category.{w} C] (F : B ⥤ C) (c : C),
        IsWeaklyCofiltered (StructuredArrow PUnit.{w + 1} (commaHomFunctor F G c d)) := by
  rw [propLem3_2_elements.{w, v₁, u₁, u₂, u₃} G d]
  exact ⟨fun h _ _ F c ↦ IsWeaklyCofiltered.of_equivalence
      (Functor.Elements.structuredArrowEquivalence (commaHomFunctor F G c d)) (h F c),
    fun h _ _ F c ↦ IsWeaklyCofiltered.of_equivalence
      (Functor.Elements.structuredArrowEquivalence (commaHomFunctor F G c d)).symm (h F c)⟩

section WPC

variable {B : Type u₁} [Category.{v₁} B] {D : Type u₂} [Category.{v₂} D] (G : B ⥤ D)

/-- **Definition 2.8**: `G : B ⥤ D` satisfies `(WPC)` if every cospan in `B`
completes to a commutative square whose `G`-image is a weak pullback cone in `D`. -/
def HasWeakPullbackCondition : Prop :=
  ∀ ⦃b₁ b₂ b' : B⦄ (f : b₁ ⟶ b') (g : b₂ ⟶ b'),
    ∃ (b₀ : B) (p : b₀ ⟶ b₁) (q : b₀ ⟶ b₂) (w : p ≫ f = q ≫ g),
      Nonempty (IsWeakLimit (G.mapCone (PullbackCone.mk p q w)))

/-- Definitional unfolding of `HasWeakPullbackCondition`. -/
theorem hasWeakPullbackCondition_def : HasWeakPullbackCondition G =
    ∀ ⦃b₁ b₂ b' : B⦄ (f : b₁ ⟶ b') (g : b₂ ⟶ b'),
      ∃ (b₀ : B) (p : b₀ ⟶ b₁) (q : b₀ ⟶ b₂) (w : p ≫ f = q ≫ g),
        Nonempty (IsWeakLimit (G.mapCone (PullbackCone.mk p q w))) := by rfl

/-- If `B` has pullbacks and `G` preserves weak pullbacks, then `G` satisfies `(WPC)`. -/
theorem hasWeakPullbackCondition_of_preservesWeakPullbacks [HasPullbacks B]
    [G.PreservesWeakPullbacks] : HasWeakPullbackCondition G := fun _ _ _ f g ↦
  ⟨pullback f g, pullback.fst f g, pullback.snd f g, pullback.condition,
    PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks.preservesWeakPullback
      (PullbackCone.mk (pullback.fst f g) (pullback.snd f g) pullback.condition)
      (pullbackIsPullback f g)⟩

/-- If `B` has pullbacks and `G` preserves pullbacks, then `G` satisfies `(WPC)`. -/
theorem hasWeakPullbackCondition_of_preservesPullbacks [HasPullbacks B]
    [PreservesLimitsOfShape WalkingCospan G] : HasWeakPullbackCondition G :=
  hasWeakPullbackCondition_of_preservesWeakPullbacks G

/-- **Lemma 2.9**: If `G : B ⥤ D` satisfies `(WPC)`, then
`StructuredArrow d G` is weakly cofiltered for every `d : D`. -/
theorem isWeaklyCofiltered_structuredArrow_of_wpc (hWPC : HasWeakPullbackCondition G) (d : D) :
    IsWeaklyCofiltered (StructuredArrow d G) := by
  intro s₁ s₂ s' f g
  obtain ⟨b₀, p, q, w, ⟨hw⟩⟩ := hWPC f.right g.right
  let s : PullbackCone (G.map f.right) (G.map g.right) :=
    PullbackCone.mk s₁.hom s₂.hom (by rw [StructuredArrow.w f, StructuredArrow.w g])
  let cone : Cone (cospan f.right g.right ⋙ G) :=
    (Cone.postcompose (cospanCompIso G f.right g.right).inv).obj s
  let x₀ : d ⟶ G.obj b₀ := hw.lift cone
  have hx₁ : x₀ ≫ G.map p = s₁.hom := by simpa [x₀, cone, s] using hw.fac cone .left
  have hx₂ : x₀ ≫ G.map q = s₂.hom := by simpa [x₀, cone, s] using hw.fac cone .right
  refine ⟨StructuredArrow.mk x₀, StructuredArrow.homMk p hx₁, StructuredArrow.homMk q hx₂, ?_⟩
  ext; exact w

end WPC

private def BoolAndMonoidObj : Type u₁ := PUnit.{u₁ + 1}
private def boolAndPt : BoolAndMonoidObj.{u₁} := PUnit.unit

@[instance_reducible]
private def boolAndCatInst.{u', v'} : Category.{v'} BoolAndMonoidObj.{u'} where
  Hom _ _ := ULift.{v'} Bool
  id _ := ⟨true⟩
  comp x y := ⟨x.down && y.down⟩
  id_comp x := by rcases x with ⟨_ | _⟩ <;> rfl
  comp_id x := by rcases x with ⟨_ | _⟩ <;> rfl
  assoc x y z := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rcases z with ⟨_ | _⟩ <;> rfl

private def OneObjTarget : Type u₂ := PUnit.{u₂ + 1}
private def oneObjPt : OneObjTarget.{u₂} := PUnit.unit

@[instance_reducible]
private def oneObjTargetCatInst.{u', v'} : Category.{v'} OneObjTarget.{u'} where
  Hom _ _ := PUnit.{v' + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- Sharpness witness: a functor `G : B ⥤ D` can satisfy `(WPC)` even when `B` lacks
pullbacks. -/
theorem exists_hasWeakPullbackCondition_not_hasPullbacks :
    ∃ (B : Type u₁) (_ : Category.{v₁} B) (D : Type u₂) (_ : Category.{v₂} D) (G : B ⥤ D),
      HasWeakPullbackCondition G ∧ ¬ HasPullbacks B := by
  let _ : Category.{v₁} BoolAndMonoidObj.{u₁} := boolAndCatInst.{u₁, v₁}
  let _ : Category.{v₂} OneObjTarget.{u₂} := oneObjTargetCatInst.{u₂, v₂}
  let G : BoolAndMonoidObj.{u₁} ⥤ OneObjTarget.{u₂} :=
    { obj _ := oneObjPt.{u₂}, map _ := PUnit.unit }
  refine ⟨BoolAndMonoidObj.{u₁}, boolAndCatInst.{u₁, v₁}, OneObjTarget.{u₂},
    oneObjTargetCatInst.{u₂, v₂}, G, ?_, ?_⟩
  · intro _ _ _ f g
    let z : boolAndPt.{u₁} ⟶ boolAndPt.{u₁} := ULift.up false
    exact ⟨boolAndPt.{u₁}, z, z, rfl, ⟨{ lift := fun _ ↦ PUnit.unit, fac := fun _ _ ↦ rfl }⟩⟩
  · intro _
    let f : boolAndPt.{u₁} ⟶ boolAndPt.{u₁} := ⟨false⟩
    let p := pullback.fst f f; let q := pullback.snd f f
    let t : boolAndPt.{u₁} ⟶ boolAndPt.{u₁} := ULift.up true
    let z : boolAndPt.{u₁} ⟶ boolAndPt.{u₁} := ULift.up false
    let u₁ := pullback.lift (f := f) (g := f) t z rfl
    let u₂ := pullback.lift (f := f) (g := f) z t rfl
    have hu₁ : (u₁.down && p.down) = true :=
      congrArg ULift.down (pullback.lift_fst (f := f) (g := f) t z rfl)
    have hq₁ : (u₁.down && q.down) = false :=
      congrArg ULift.down (pullback.lift_snd (f := f) (g := f) t z rfl)
    have hq₂ : (u₂.down && q.down) = true :=
      congrArg ULift.down (pullback.lift_snd (f := f) (g := f) z t rfl)
    cases hq : q.down
    · simp [hq] at hq₂
    · have hu₁t : u₁.down = true := by cases hu : u₁.down <;> simp [hu] at hu₁; rfl
      simp [hu₁t, hq] at hq₁

/-- **Lemma 2.9 (`\label{LemWPC}`, literal `d/D` form)**: `Under d` is unconditionally weakly
cofiltered for every category `D` and object `d : D`. -/
theorem isWeaklyCofiltered_under {D : Type u₂} [Category.{v₂} D] (d : D) :
    IsWeaklyCofiltered (Under d) := by
  intro s₁ s₂ s' f g
  refine ⟨Under.mk (𝟙 d), Under.homMk s₁.hom (by simp), Under.homMk s₂.hom (by simp), ?_⟩
  apply Under.UnderMorphism.ext; simp

/-- **Lemma 2.9 (`\label{LemWPC}`, literal `d/D` `StructuredArrow` form)**:
`StructuredArrow d (𝟭 D)` is unconditionally weakly cofiltered for every `d : D`. -/
theorem isWeaklyCofiltered_structuredArrow_id {D : Type u₂} [Category.{v₂} D] (d : D) :
    IsWeaklyCofiltered (StructuredArrow d (𝟭 D)) := by
  intro s₁ s₂ s' f g
  refine ⟨StructuredArrow.mk (𝟙 d), StructuredArrow.homMk s₁.hom (by simp),
    StructuredArrow.homMk s₂.hom (by simp), ?_⟩
  ext; simpa using (StructuredArrow.w f).trans (StructuredArrow.w g).symm

section Lemma5WPCnew

variable {B : Type w} {C : Type u₂} {D : Type u₃}

/-- The span relation `Λ_{c,d}` on `Σ b : B, (d ⟶ G.obj b) × (F.obj b ⟶ c)`. -/
def SpanTripleRel [Category.{v₁} B] [Category.{w} C] [Category.{w} D]
    (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D)
    (t₁ t₂ : Σ b : B, (d ⟶ G.obj b) × (F.obj b ⟶ c)) : Prop :=
  ∃ (b₀ : B) (f : b₀ ⟶ t₁.1) (g : b₀ ⟶ t₂.1) (v₀ : d ⟶ G.obj b₀),
    F.map f ≫ t₁.2.2 = F.map g ≫ t₂.2.2 ∧ v₀ ≫ G.map f = t₁.2.1 ∧ v₀ ≫ G.map g = t₂.2.1

/-- Definitional unfolding of `SpanTripleRel`. -/
theorem spanTripleRel_def [Category.{v₁} B] [Category.{w} C] [Category.{w} D]
    (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D)
    (t₁ t₂ : Σ b : B, (d ⟶ G.obj b) × (F.obj b ⟶ c)) :
    SpanTripleRel F G c d t₁ t₂ =
      ∃ (b₀ : B) (f : b₀ ⟶ t₁.1) (g : b₀ ⟶ t₂.1) (v₀ : d ⟶ G.obj b₀),
        F.map f ≫ t₁.2.2 = F.map g ≫ t₂.2.2 ∧
          v₀ ≫ G.map f = t₁.2.1 ∧ v₀ ≫ G.map g = t₂.2.1 := by rfl

private def elementsCommaEquivTriple [Category.{v₁} B] [Category.{w} C] [Category.{w} D]
    (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D) :
    (commaHomFunctor F G c d).Elements ≃ Σ b : B, (d ⟶ G.obj b) × (F.obj b ⟶ c) where
  toFun e := ⟨e.obj.left, (e.val, e.obj.hom)⟩
  invFun t := (commaHomFunctor F G c d).elementsMk (CostructuredArrow.mk t.2.2) t.2.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `SpanTripleRel F G c d` and
`ObjSpanRel (commaHomFunctor F G c d).Elements`. -/
theorem spanTripleRel_iff_objSpanRel_elements [Category.{v₁} B] [Category.{w} C] [Category.{w} D]
    (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D)
    (t₁ t₂ : Σ b : B, (d ⟶ G.obj b) × (F.obj b ⟶ c)) :
    SpanTripleRel F G c d t₁ t₂ ↔
      ObjSpanRel (commaHomFunctor F G c d).Elements
        ((commaHomFunctor F G c d).elementsMk (CostructuredArrow.mk t₁.2.2) t₁.2.1)
        ((commaHomFunctor F G c d).elementsMk (CostructuredArrow.mk t₂.2.2) t₂.2.1) := by
  rw [spanTripleRel_def, objSpanRel_elements_iff]
  refine ⟨fun ⟨b₀, f, g, v₀, hfg, hf, hg⟩ ↦ ?_, fun ⟨b₀, v₀, f, g, hf, hg⟩ ↦ ?_⟩
  · exact ⟨CostructuredArrow.mk (F.map f ≫ t₁.2.2), v₀,
      CostructuredArrow.homMk f rfl, CostructuredArrow.homMk g hfg.symm, hf, hg⟩
  · exact ⟨b₀.left, f.left, g.left, v₀,
      (CostructuredArrow.w f).trans (CostructuredArrow.w g).symm, hf, hg⟩

variable [SmallCategory B] [Category.{w} C] [Category.{w} D]
  (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D)

/-- **Lemma 2.10 (`\label{Lemma5WPCnew}`, equivalence relation)**: If `G` satisfies `(WPC)`,
then `ObjSpanRel (commaHomFunctor F G c d).Elements` is an equivalence relation. -/
theorem lemma5WPCnew_equivalence (hWPC : HasWeakPullbackCondition G) :
    Equivalence (ObjSpanRel (commaHomFunctor F G c d).Elements) :=
  (isWeaklyCofiltered_elements_commaHomFunctor_of_structuredArrow G d
    (isWeaklyCofiltered_structuredArrow_of_wpc G hWPC d) F c).objSpanRel_equivalence

/-- **Lemma 2.10 (`\label{Lemma5WPCnew}`, triple-relation equivalence)**: If `G` satisfies
`(WPC)`, then `SpanTripleRel F G c d` is an equivalence relation. -/
theorem spanTripleRel_equivalence (hWPC : HasWeakPullbackCondition G) :
    Equivalence (SpanTripleRel F G c d) :=
  have heq := lemma5WPCnew_equivalence F G c d hWPC
  ⟨fun t ↦ (spanTripleRel_iff_objSpanRel_elements F G c d t t).mpr
      (heq.refl ((elementsCommaEquivTriple F G c d).symm t)),
   fun h ↦ (spanTripleRel_iff_objSpanRel_elements F G c d _ _).mpr
      (heq.symm ((spanTripleRel_iff_objSpanRel_elements F G c d _ _).mp h)),
   fun h₁ h₂ ↦ (spanTripleRel_iff_objSpanRel_elements F G c d _ _).mpr
      (heq.trans ((spanTripleRel_iff_objSpanRel_elements F G c d _ _).mp h₁)
        ((spanTripleRel_iff_objSpanRel_elements F G c d _ _).mp h₂))⟩

/-- Explicit bijection between `colimit (commaHomFunctor F G c d)` and
`Quot (ObjSpanRel (commaHomFunctor F G c d).Elements)` under `(WPC)` on `G`. -/
noncomputable def lemma5WPCnew_colimitEquiv (hWPC : HasWeakPullbackCondition G) :
    (colimit (commaHomFunctor F G c d) : Type w) ≃
      Quot (ObjSpanRel (commaHomFunctor F G c d).Elements) :=
  let heqv := lemma5WPCnew_equivalence F G c d hWPC
  (colimitEquivObjSpanQuotElements (commaHomFunctor F G c d)).trans
    { toFun := Quot.lift (Quot.mk _) (fun _ _ h ↦ Quot.sound (heqv.eqvGen_iff.mp h))
      invFun := Quot.lift (Quot.mk _) (fun _ _ h ↦ Quot.sound (.rel _ _ h))
      left_inv := by rintro ⟨_⟩; rfl
      right_inv := by rintro ⟨_⟩; rfl }

/-- **Lemma 2.10 (`\label{Lemma5WPCnew}`, `Elements` quotient)**: Under `(WPC)` on `G`,
`colimit (commaHomFunctor F G c d)` is isomorphic to
`Quot (ObjSpanRel (commaHomFunctor F G c d).Elements)`. -/
noncomputable def lemma5WPCnew_colimitIso (hWPC : HasWeakPullbackCondition G) :
    colimit (commaHomFunctor F G c d) ≅ Quot (ObjSpanRel (commaHomFunctor F G c d).Elements) :=
  (lemma5WPCnew_colimitEquiv F G c d hWPC).toIso

/-- Explicit bijection between `colimit (commaHomFunctor F G c d)` and
`Quot (SpanTripleRel F G c d)` under `(WPC)` on `G`. -/
noncomputable def lemma5WPCnew_colimitEquivSigmaQuot (hWPC : HasWeakPullbackCondition G) :
    (colimit (commaHomFunctor F G c d) : Type w) ≃ Quot (SpanTripleRel F G c d) :=
  let eqv := elementsCommaEquivTriple F G c d
  (lemma5WPCnew_colimitEquiv F G c d hWPC).trans
    { toFun := Quot.lift (fun e ↦ Quot.mk (SpanTripleRel F G c d) (eqv e))
        (fun e₁ e₂ h ↦ Quot.sound
          ((spanTripleRel_iff_objSpanRel_elements F G c d (eqv e₁) (eqv e₂)).mpr h))
      invFun := Quot.lift (fun t ↦ Quot.mk _ (eqv.symm t))
        (fun t₁ t₂ h ↦ Quot.sound ((spanTripleRel_iff_objSpanRel_elements F G c d t₁ t₂).mp h))
      left_inv := by rintro ⟨_⟩; rfl
      right_inv := by rintro ⟨_⟩; rfl }

/-- Evaluation of `lemma5WPCnew_colimitEquivSigmaQuot` on a colimit injection. -/
@[simp] theorem lemma5WPCnew_colimitEquivSigmaQuot_apply (hWPC : HasWeakPullbackCondition G)
    (p : CostructuredArrow F c) (x : d ⟶ G.obj p.left) :
    lemma5WPCnew_colimitEquivSigmaQuot F G c d hWPC
        (colimit.ι (commaHomFunctor F G c d) p x) =
      Quot.mk (SpanTripleRel F G c d) ⟨p.left, (x, p.hom)⟩ := by
  have happ := colimitEquivObjSpanQuotElements_apply (commaHomFunctor F G c d) p x
  simp only [lemma5WPCnew_colimitEquivSigmaQuot, lemma5WPCnew_colimitEquiv, Equiv.trans_apply]
  rw [happ]; rfl

/-- Evaluation of `(lemma5WPCnew_colimitEquivSigmaQuot ...).symm` on a quotient class. -/
@[simp] theorem lemma5WPCnew_colimitEquivSigmaQuot_symm_apply (hWPC : HasWeakPullbackCondition G)
    (t : Σ b : B, (d ⟶ G.obj b) × (F.obj b ⟶ c)) :
    (lemma5WPCnew_colimitEquivSigmaQuot F G c d hWPC).symm (Quot.mk _ t) =
      colimit.ι (commaHomFunctor F G c d) (CostructuredArrow.mk t.2.2) t.2.1 := by
  apply (lemma5WPCnew_colimitEquivSigmaQuot F G c d hWPC).injective
  simp only [Equiv.apply_symm_apply, lemma5WPCnew_colimitEquivSigmaQuot_apply]; rfl

/-- **Lemma 2.10**: Under `(WPC)` on `G`,
`colimit (commaHomFunctor F G c d) ≅ Quot (SpanTripleRel F G c d)`. -/
noncomputable def lemma5WPCnew_colimitIsoSigmaQuot (hWPC : HasWeakPullbackCondition G) :
    colimit (commaHomFunctor F G c d) ≅ Quot (SpanTripleRel F G c d) :=
  (lemma5WPCnew_colimitEquivSigmaQuot F G c d hWPC).toIso

end Lemma5WPCnew

end WeaklyCofilteredCats

end Papers.arxiv_2412_20286
